module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Lacina, Grace Stadnyk,
   "Equivalences and Distinctions in Lexicographic Shellability of Posets", arXiv:2503.22110
   (v1), https://arxiv.org/abs/2503.22110v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22110.ExamplesBasic
public import PaperLib.Topology.CWComplex.RegularCW
public import PaperLib.Topology.CWComplex.BarycentricRealization

import PaperLib.Topology.CWComplex.SubcomplexLattice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Regular-CW Non-Face-Lattice Theorems and Figure 4 for `PGrad`

Formalization of the Section 3 topological arguments (`ct-hershstadnyk.tex:634-682`,
`ordercmplxaboveanatom`) showing that neither `PGrad` nor `PGradᵒᵈ` is the face lattice of any
regular CW complex:

- `Fig4Poset` and `pGrad_Ioo_atom_iso_fig4`: explicit 8-element poset of Figure 4
  (`ordercmplxaboveanatom`, `L636-682`) isomorphic to `Set.Ioo x (⊤ : PGrad)` for every atom `x`
  of `PGrad`.
- `not_nonempty_homeomorph_realization_fig4_sphere` and
  `not_nonempty_homeomorph_realization_pGrad_Ioo_atom_sphere`: `(orderComplex (Set.Ioo x ⊤))` has a
  cut vertex `b1` disconnecting its realization, so it is not homeomorphic to `S^n` for any `n`.
- `not_nonempty_homeomorph_realization_pGrad_Ioo_c1_sphere`: `(orderComplex (Set.Ioo ⊥ ⟨11⟩))`
  has 3 distinct vertices, remains path-connected upon removing two points, and contains an open
  `1`-dimensional edge, so it is not homeomorphic to `S^n` for any `n`.
- `frontierSubcomplex_homeomorph_sphere`, `pGrad_not_orderIso_faceLattice`, and
  `pGradDual_not_orderIso_faceLattice`: regular-CW cell-frontier consequence (Björner Prop. 3.1)
  proving neither `PGrad` nor `PGradᵒᵈ` is order-isomorphic to
  `WithTop (WithBot (Topology.RelCWComplex.FacePoset C))` for any Hausdorff regular CW complex `C`.

## Source correspondence

- `ct-hershstadnyk.tex`:
  - Section 3 regular-CW paragraph (L634) & Figure 4 (`ordercmplxaboveanatom`, L636-682):
    `Fig4Poset`, `fig4_covBy_iff`, `pGrad_Ioo_atom_iso_fig4`,
    `not_nonempty_homeomorph_realization_fig4_sphere`,
    `not_nonempty_homeomorph_realization_pGrad_Ioo_atom_sphere`,
    `not_nonempty_homeomorph_realization_pGrad_Ioo_c1_sphere`,
    `frontierSubcomplex_homeomorph_sphere`, `pGrad_not_orderIso_faceLattice`,
    `pGradDual_not_orderIso_faceLattice`.
-/

public section

namespace Papers.arxiv_2503_22110

open AbstractSimplicialComplex Metric Set Topology TauCeti.AbstractSimplicialComplex
  TauCeti.SetLike

/-! ### 1. Figure 4 poset `(x, 1̂)` above atoms of `PGrad` (`ct-hershstadnyk.tex:636-682`) -/

section Fig4Section

/-- The 8-element rank-2/rank-3 poset `(x, ⊤)` depicted in Figure 4 (`ordercmplxaboveanatom`,
`ct-hershstadnyk.tex:636-682`), with rank-2 vertices `a0..a3` and rank-3 vertices `b0..b3`. -/
inductive Fig4Poset where
  | a0 | a1 | a2 | a3 | b0 | b1 | b2 | b3
  deriving DecidableEq

/-- Canonical finset enumeration of the eight elements of `Fig4Poset`. -/
@[expose] def fig4Elems : Finset Fig4Poset :=
  ⟨Multiset.ofList [.a0, .a1, .a2, .a3, .b0, .b1, .b2, .b3], by simp⟩

instance : Fintype Fig4Poset where
  elems := fig4Elems
  complete x := by cases x <;> simp [fig4Elems]

/-- Order relation `≤` on `Fig4Poset` matching the 8 TikZ edges of `ordercmplxaboveanatom`. -/
@[expose] def fig4LeB (x y : Fig4Poset) : Bool :=
  decide (x = y) ||
    match x, y with
    | .a0, .b0 | .a0, .b1
    | .a1, .b1 | .a1, .b2
    | .a2, .b1 | .a2, .b3
    | .a3, .b1 | .a3, .b2 => true
    | _, _ => false

instance : PartialOrder Fig4Poset where
  le x y := fig4LeB x y = true
  lt x y := fig4LeB x y = true ∧ x ≠ y
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge := by decide
  le_antisymm := by decide

instance : DecidableRel ((· ≤ ·) : Fig4Poset → Fig4Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (fig4LeB x y = true))

instance : DecidableLT Fig4Poset :=
  fun x y ↦ inferInstanceAs (Decidable (fig4LeB x y = true ∧ x ≠ y))

/-- Exact characterization of the covering relations in `Fig4Poset` (`ct-hershstadnyk.tex:660-676`).
-/
theorem fig4_covBy_iff (x y : Fig4Poset) :
    x ⋖ y ↔
      (x = .a0 ∧ (y = .b0 ∨ y = .b1)) ∨
      (x = .a1 ∧ (y = .b1 ∨ y = .b2)) ∨
      (x = .a2 ∧ (y = .b1 ∨ y = .b3)) ∨
      (x = .a3 ∧ (y = .b1 ∨ y = .b2)) := by
  revert x y; decide

private def toFig4Atom1 (x : PGrad) : Fig4Poset :=
  match x.val.1 with
  | 4 => .a0 | 5 => .a1 | 7 => .a2 | 8 => .a3
  | 10 => .b0 | 11 => .b1 | 12 => .b2 | _ => .b3

private def ofFig4Atom1 : Fig4Poset → PGrad
  | .a0 => ⟨4⟩ | .a1 => ⟨5⟩ | .a2 => ⟨7⟩ | .a3 => ⟨8⟩
  | .b0 => ⟨10⟩ | .b1 => ⟨11⟩ | .b2 => ⟨12⟩ | .b3 => ⟨13⟩

private def toFig4Atom2 (x : PGrad) : Fig4Poset :=
  match x.val.1 with
  | 5 => .a0 | 4 => .a1 | 9 => .a2 | 6 => .a3
  | 12 => .b0 | 11 => .b1 | 10 => .b2 | _ => .b3

private def ofFig4Atom2 : Fig4Poset → PGrad
  | .a0 => ⟨5⟩ | .a1 => ⟨4⟩ | .a2 => ⟨9⟩ | .a3 => ⟨6⟩
  | .b0 => ⟨12⟩ | .b1 => ⟨11⟩ | .b2 => ⟨10⟩ | .b3 => ⟨13⟩

private def toFig4Atom3 (x : PGrad) : Fig4Poset :=
  match x.val.1 with
  | 6 => .a0 | 7 => .a1 | 8 => .a2 | 9 => .a3
  | 10 => .b0 | 11 => .b1 | 13 => .b2 | _ => .b3

private def ofFig4Atom3 : Fig4Poset → PGrad
  | .a0 => ⟨6⟩ | .a1 => ⟨7⟩ | .a2 => ⟨8⟩ | .a3 => ⟨9⟩
  | .b0 => ⟨10⟩ | .b1 => ⟨11⟩ | .b2 => ⟨13⟩ | .b3 => ⟨12⟩

private lemma pGrad_atom_mem_trichotomy {x : PGrad} (hx : (⊥ : PGrad) ⋖ x) :
    x = ⟨1⟩ ∨ x = ⟨2⟩ ∨ x = ⟨3⟩ := by
  have h : ∀ i : Fin 15, (⊥ : PGrad) ⋖ ⟨i⟩ →
      (⟨i⟩ : PGrad) = ⟨1⟩ ∨ (⟨i⟩ : PGrad) = ⟨2⟩ ∨ (⟨i⟩ : PGrad) = ⟨3⟩ := by
    intro i hi
    fin_cases i <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (exfalso; exact absurd hi (by decide))
  exact h x.val hx

/-- For every atom `x` of `PGrad`, the open interval `Set.Ioo x ⊤` is order-isomorphic to the
8-element poset `Fig4Poset` (`ordercmplxaboveanatom`, `ct-hershstadnyk.tex:634-682`). -/
theorem pGrad_Ioo_atom_iso_fig4 {x : PGrad} (hx : (⊥ : PGrad) ⋖ x) :
    Nonempty (Set.Ioo x (⊤ : PGrad) ≃o Fig4Poset) := by
  rcases pGrad_atom_mem_trichotomy hx with rfl | rfl | rfl
  · refine ⟨{
      toFun := fun y ↦ toFig4Atom1 y.1
      invFun := fun z ↦ ⟨ofFig4Atom1 z, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }⟩
    · have h : ∀ z : Fig4Poset, ofFig4Atom1 z ∈ Set.Ioo (⟨1⟩ : PGrad) ⊤ := by decide
      exact h z
    · rintro ⟨y, hy⟩
      have h : ∀ i : Fin 15, (⟨1⟩ : PGrad) < ⟨i⟩ → ⟨i⟩ < (⊤ : PGrad) →
          ofFig4Atom1 (toFig4Atom1 ⟨i⟩) = ⟨i⟩ := by decide
      exact Subtype.ext (h y.val hy.1 hy.2)
    · intro z
      have h : ∀ z : Fig4Poset, toFig4Atom1 (ofFig4Atom1 z) = z := by decide
      exact h z
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h : ∀ i j : Fin 15, (⟨1⟩ : PGrad) < ⟨i⟩ → ⟨i⟩ < (⊤ : PGrad) →
          (⟨1⟩ : PGrad) < ⟨j⟩ → ⟨j⟩ < (⊤ : PGrad) →
          (toFig4Atom1 ⟨i⟩ ≤ toFig4Atom1 ⟨j⟩ ↔ (⟨i⟩ : PGrad) ≤ ⟨j⟩) := by decide
      exact h a.val b.val ha.1 ha.2 hb.1 hb.2
  · refine ⟨{
      toFun := fun y ↦ toFig4Atom2 y.1
      invFun := fun z ↦ ⟨ofFig4Atom2 z, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }⟩
    · have h : ∀ z : Fig4Poset, ofFig4Atom2 z ∈ Set.Ioo (⟨2⟩ : PGrad) ⊤ := by decide
      exact h z
    · rintro ⟨y, hy⟩
      have h : ∀ i : Fin 15, (⟨2⟩ : PGrad) < ⟨i⟩ → ⟨i⟩ < (⊤ : PGrad) →
          ofFig4Atom2 (toFig4Atom2 ⟨i⟩) = ⟨i⟩ := by decide
      exact Subtype.ext (h y.val hy.1 hy.2)
    · intro z
      have h : ∀ z : Fig4Poset, toFig4Atom2 (ofFig4Atom2 z) = z := by decide
      exact h z
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h : ∀ i j : Fin 15, (⟨2⟩ : PGrad) < ⟨i⟩ → ⟨i⟩ < (⊤ : PGrad) →
          (⟨2⟩ : PGrad) < ⟨j⟩ → ⟨j⟩ < (⊤ : PGrad) →
          (toFig4Atom2 ⟨i⟩ ≤ toFig4Atom2 ⟨j⟩ ↔ (⟨i⟩ : PGrad) ≤ ⟨j⟩) := by decide
      exact h a.val b.val ha.1 ha.2 hb.1 hb.2
  · refine ⟨{
      toFun := fun y ↦ toFig4Atom3 y.1
      invFun := fun z ↦ ⟨ofFig4Atom3 z, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }⟩
    · have h : ∀ z : Fig4Poset, ofFig4Atom3 z ∈ Set.Ioo (⟨3⟩ : PGrad) ⊤ := by decide
      exact h z
    · rintro ⟨y, hy⟩
      have h : ∀ i : Fin 15, (⟨3⟩ : PGrad) < ⟨i⟩ → ⟨i⟩ < (⊤ : PGrad) →
          ofFig4Atom3 (toFig4Atom3 ⟨i⟩) = ⟨i⟩ := by decide
      exact Subtype.ext (h y.val hy.1 hy.2)
    · intro z
      have h : ∀ z : Fig4Poset, toFig4Atom3 (ofFig4Atom3 z) = z := by decide
      exact h z
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h : ∀ i j : Fin 15, (⟨3⟩ : PGrad) < ⟨i⟩ → ⟨i⟩ < (⊤ : PGrad) →
          (⟨3⟩ : PGrad) < ⟨j⟩ → ⟨j⟩ < (⊤ : PGrad) →
          (toFig4Atom3 ⟨i⟩ ≤ toFig4Atom3 ⟨j⟩ ↔ (⟨i⟩ : PGrad) ≤ ⟨j⟩) := by decide
      exact h a.val b.val ha.1 ha.2 hb.1 hb.2

end Fig4Section

/-! ### 2. Non-sphere proofs for `(x, 1̂)` and `(0̂, c₁)` of `PGrad` -/

noncomputable section TopologySection

private lemma sphere_compl_singleton_isConnected (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsConnected ({p}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have hv : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have himg : (stereographic hv).symm '' univ = ({p}ᶜ : Set _) := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨stereographic hv q, mem_univ _, (stereographic hv).left_inv hq⟩⟩
    rintro ⟨w, -, rfl⟩
    exact (stereographic hv).map_target (mem_univ w)
  rw [← himg]
  exact isConnected_univ.image _ (stereographic hv).continuousOn_invFun

private lemma fig4_incomp_sides (l r : Fig4Poset)
    (hl : l ∈ ([.a0, .b0] : List Fig4Poset))
    (hr : r ∈ ([.a1, .a2, .a3, .b2, .b3] : List Fig4Poset)) :
    ¬ (l ≤ r ∨ r ≤ l) := by
  revert l r hl hr; decide

private lemma fig4_sum_eq_one (y : (orderComplex Fig4Poset).Realization) :
    y.1 .a0 + y.1 .b0 + y.1 .a1 + y.1 .a2 + y.1 .a3 + y.1 .b1 + y.1 .b2 + y.1 .b3 = 1 := by
  have hsum := Realization.sum_eq_one (orderComplex Fig4Poset) y
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
  have huniv : (Finset.univ : Finset Fig4Poset) =
      {.a0, .b0, .a1, .a2, .a3, .b1, .b2, .b3} := by decide
  rw [huniv] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true] at hsum
  linarith

/-- The geometric realization of `orderComplex Fig4Poset` is not homeomorphic to any sphere
`Metric.sphere (0 : Fin n → ℝ) 1` (`ct-hershstadnyk.tex:634`). -/
theorem not_nonempty_homeomorph_realization_fig4_sphere (n : ℕ) :
    ¬ Nonempty ((orderComplex Fig4Poset).Realization ≃ₜ Metric.sphere (0 : Fin n → ℝ) 1) := by
  classical
  cases n with
  | zero =>
    rintro ⟨h⟩
    have h0 : (h (vertex (orderComplex Fig4Poset) .b1)).1 = 0 := Subsingleton.elim _ _
    have hmem := (h (vertex (orderComplex Fig4Poset) .b1)).2
    rw [Metric.mem_sphere, h0, dist_self] at hmem
    norm_num at hmem
  | succ k =>
    rintro ⟨h⟩
    let hE := h.trans (Topology.RelCWComplex.euclideanSphereHomeomorphSphere (k + 1)).symm
    let K := (orderComplex Fig4Poset).Realization
    let v₀ : K := vertex (orderComplex Fig4Poset) .b1
    let p := hE v₀
    have himg : hE.symm '' ({p}ᶜ : Set _) = ({v₀}ᶜ : Set K) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨hE y, fun hp ↦ hy (by
          simpa [p] using congrArg hE.symm hp), hE.symm_apply_apply y⟩⟩
      rintro ⟨q, hqp, rfl⟩ hy0
      exact hqp (by simpa [p] using congrArg hE hy0)
    have hpre : IsPreconnected ({v₀}ᶜ : Set K) := by
      rw [← himg]
      exact (sphere_compl_singleton_isConnected k p).isPreconnected.image
        hE.symm hE.symm.continuous.continuousOn
    let f : K → ℝ := fun y ↦
      (y.1 .a0 + y.1 .b0) - (y.1 .a1 + y.1 .a2 + y.1 .a3 + y.1 .b2 + y.1 .b3)
    have hf : Continuous f := by
      have hc : ∀ w : Fig4Poset, Continuous fun y : K ↦ y.1 w := fun w ↦
        (continuous_apply w).comp (continuous_realization_coe (orderComplex Fig4Poset))
      exact ((hc .a0).add (hc .b0)).sub
        (((((hc .a1).add (hc .a2)).add (hc .a3)).add (hc .b2)).add (hc .b3))
    let U : Set K := f ⁻¹' Ioi 0
    let V : Set K := f ⁻¹' Iio 0
    have hcov : ({v₀}ᶜ : Set K) ⊆ U ∪ V := fun y hy ↦ by
      refine lt_or_gt_of_ne (fun h0 ↦ ?_) |>.elim (fun hlt ↦ Or.inr hlt) (fun hgt ↦ Or.inl hgt)
      have hnn := Realization.nonneg (orderComplex Fig4Poset) y
      have hL_nn : 0 ≤ y.1 .a0 + y.1 .b0 := add_nonneg (hnn .a0) (hnn .b0)
      have hR_nn : 0 ≤ y.1 .a1 + y.1 .a2 + y.1 .a3 + y.1 .b2 + y.1 .b3 :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (hnn .a1) (hnn .a2)) (hnn .a3))
          (hnn .b2)) (hnn .b3)
      have heqLR : y.1 .a0 + y.1 .b0 = y.1 .a1 + y.1 .a2 + y.1 .a3 + y.1 .b2 + y.1 .b3 := by
        dsimp [f] at h0; linarith
      rcases hL_nn.eq_or_lt with hL0 | hLpos
      · have h0' : y.1 .a0 = 0 := by linarith [hnn .a0, hnn .b0]
        have h1' : y.1 .b0 = 0 := by linarith [hnn .a0, hnn .b0]
        have h2' : y.1 .a1 = 0 := by linarith [hnn .a1, hnn .a2, hnn .a3, hnn .b2, hnn .b3]
        have h3' : y.1 .a2 = 0 := by linarith [hnn .a1, hnn .a2, hnn .a3, hnn .b2, hnn .b3]
        have h4' : y.1 .a3 = 0 := by linarith [hnn .a1, hnn .a2, hnn .a3, hnn .b2, hnn .b3]
        have h5' : y.1 .b2 = 0 := by linarith [hnn .a1, hnn .a2, hnn .a3, hnn .b2, hnn .b3]
        have h6' : y.1 .b3 = 0 := by linarith [hnn .a1, hnn .a2, hnn .a3, hnn .b2, hnn .b3]
        have hsum1 := fig4_sum_eq_one y
        have hb1 : y.1 .b1 = 1 := by linarith
        exact hy ((Realization.eq_vertex_iff (orderComplex Fig4Poset) y .b1).mpr hb1)
      · have hRpos : 0 < y.1 .a1 + y.1 .a2 + y.1 .a3 + y.1 .b2 + y.1 .b3 := hLpos.trans_eq heqLR
        have hLmem : ∃ l ∈ ([.a0, .b0] : List Fig4Poset), l ∈ y.1.support := by
          by_contra hnone
          push Not at hnone
          have ha0 : y.1 .a0 = 0 := Finsupp.notMem_support_iff.mp (hnone .a0 (by simp))
          have hb0 : y.1 .b0 = 0 := Finsupp.notMem_support_iff.mp (hnone .b0 (by simp))
          linarith
        have hRmem : ∃ r ∈ ([.a1, .a2, .a3, .b2, .b3] : List Fig4Poset), r ∈ y.1.support := by
          by_contra hnone
          push Not at hnone
          have ha1 : y.1 .a1 = 0 := Finsupp.notMem_support_iff.mp (hnone .a1 (by simp))
          have ha2 : y.1 .a2 = 0 := Finsupp.notMem_support_iff.mp (hnone .a2 (by simp))
          have ha3 : y.1 .a3 = 0 := Finsupp.notMem_support_iff.mp (hnone .a3 (by simp))
          have hb2 : y.1 .b2 = 0 := Finsupp.notMem_support_iff.mp (hnone .b2 (by simp))
          have hb3 : y.1 .b3 = 0 := Finsupp.notMem_support_iff.mp (hnone .b3 (by simp))
          linarith
        obtain ⟨l, hl, hlS⟩ := hLmem
        obtain ⟨r, hr, hrS⟩ := hRmem
        exact fig4_incomp_sides l r hl hr
          (le_or_le_of_mem_orderComplex (support_mem (orderComplex Fig4Poset) y) hlS hrS)
    have hva0 : vertex (orderComplex Fig4Poset) .a0 ∈ ({v₀}ᶜ : Set K) ∩ U := by
      refine ⟨fun heq ↦ ?_, ?_⟩
      · exact absurd (vertex_injective (orderComplex Fig4Poset) heq) (by decide)
      · change 0 < f (vertex (orderComplex Fig4Poset) .a0)
        simp [f]
    have hva1 : vertex (orderComplex Fig4Poset) .a1 ∈ ({v₀}ᶜ : Set K) ∩ V := by
      refine ⟨fun heq ↦ ?_, ?_⟩
      · exact absurd (vertex_injective (orderComplex Fig4Poset) heq) (by decide)
      · change f (vertex (orderComplex Fig4Poset) .a1) < 0
        simp [f]
    obtain ⟨y, -, hyU, hyV⟩ :=
      hpre U V (isOpen_Ioi.preimage hf) (isOpen_Iio.preimage hf) hcov ⟨_, hva0⟩ ⟨_, hva1⟩
    change 0 < f y at hyU
    change f y < 0 at hyV
    linarith

/-- For every atom `x` of `PGrad`, the realization of `orderComplex (Set.Ioo x ⊤)` is not
homeomorphic to any sphere `Metric.sphere (0 : Fin n → ℝ) 1` (`ct-hershstadnyk.tex:634`). -/
theorem not_nonempty_homeomorph_realization_pGrad_Ioo_atom_sphere {x : PGrad}
    (hx : (⊥ : PGrad) ⋖ x) (n : ℕ) :
    ¬ Nonempty ((orderComplex (Set.Ioo x (⊤ : PGrad))).Realization ≃ₜ
      Metric.sphere (0 : Fin n → ℝ) 1) := by
  obtain ⟨e⟩ := pGrad_Ioo_atom_iso_fig4 hx
  rintro ⟨h⟩
  exact not_nonempty_homeomorph_realization_fig4_sphere n
    ⟨(Order.orderComplexHomeomorphOfOrderIso e).symm.trans h⟩

private abbrev Ioo11 : Type := Set.Ioo (⊥ : PGrad) ⟨11⟩

private def u1 : Ioo11 := ⟨⟨1⟩, by decide⟩
private def u2 : Ioo11 := ⟨⟨2⟩, by decide⟩
private def u3 : Ioo11 := ⟨⟨3⟩, by decide⟩
private def u4 : Ioo11 := ⟨⟨4⟩, by decide⟩
private def u5 : Ioo11 := ⟨⟨5⟩, by decide⟩
private def u6 : Ioo11 := ⟨⟨6⟩, by decide⟩
private def u7 : Ioo11 := ⟨⟨7⟩, by decide⟩
private def u8 : Ioo11 := ⟨⟨8⟩, by decide⟩
private def u9 : Ioo11 := ⟨⟨9⟩, by decide⟩

private lemma ioo11_ne_u4_u5_cases (u : Ioo11) (h4 : u ≠ u4) (h5 : u ≠ u5) :
    u = u1 ∨ u = u2 ∨ u = u3 ∨ u = u6 ∨ u = u7 ∨ u = u8 ∨ u = u9 := by
  rcases u with ⟨⟨i⟩, hi⟩
  have hmem : ∀ j : Fin 15, (⊥ : PGrad) < ⟨j⟩ → ⟨j⟩ < (⟨11⟩ : PGrad) →
      (⟨j⟩ : PGrad) ≠ ⟨4⟩ → (⟨j⟩ : PGrad) ≠ ⟨5⟩ →
      j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by decide
  have hc := hmem i hi.1 hi.2 (fun h ↦ h4 (Subtype.ext h)) (fun h ↦ h5 (Subtype.ext h))
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [u1, u2, u3, u6, u7, u8, u9]

private def vertexSimplex {ι : Type*} {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    StandardSimplex σ :=
  ⟨Finsupp.single v 1, by
    classical
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))⟩

private lemma continuous_standardSimplex_lineMap {ι : Type*} {σ : Finset ι}
    (b x : StandardSimplex σ) : Continuous (StandardSimplex.lineMap b x) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun v ↦ ?_
  have hfun : (fun t : unitInterval ↦ (StandardSimplex.lineMap b x t : ι →₀ ℝ) v) =
      fun t : unitInterval ↦ (1 - (t : ℝ)) * b.1 v + (t : ℝ) * x.1 v := by
    ext t
    simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  change Continuous (fun t : unitInterval ↦ (StandardSimplex.lineMap b x t : ι →₀ ℝ) v)
  rw [hfun]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private lemma lineMap_faceInclusion_mem_compl_pair {a b : Ioo11}
    (ha : a ≠ u4 ∧ a ≠ u5) (hb : b ≠ u4 ∧ b ≠ u5) (hab : a ≤ b) :
    JoinedIn ({vertex (orderComplex Ioo11) u4, vertex (orderComplex Ioo11) u5}ᶜ)
      (vertex (orderComplex Ioo11) a) (vertex (orderComplex Ioo11) b) := by
  classical
  let K₁ := (orderComplex Ioo11).Realization
  let σ : Face (orderComplex Ioo11) :=
    ⟨{a, b}, (pair_mem_orderComplex_iff a b).mpr (Or.inl hab)⟩
  let va : StandardSimplex σ.1 :=
    ⟨Finsupp.single a 1, (vertexSimplex (σ := σ.1) (Finset.mem_insert_self a _)).2⟩
  let vb : StandardSimplex σ.1 :=
    ⟨Finsupp.single b 1, (vertexSimplex (σ := σ.1)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2⟩
  let γfun : unitInterval → K₁ := fun t ↦ faceInclusion _ σ (StandardSimplex.lineMap va vb t)
  have hcont_line : Continuous (StandardSimplex.lineMap va vb) :=
    continuous_standardSimplex_lineMap va vb
  have hγ_cont : Continuous γfun := (continuous_faceInclusion _ σ).comp hcont_line
  have h0 : γfun 0 = vertex (orderComplex Ioo11) a := Subtype.ext (by
    simp [γfun, faceInclusion_val, StandardSimplex.lineMap_zero, va])
  have h1 : γfun 1 = vertex (orderComplex Ioo11) b := Subtype.ext (by
    simp [γfun, faceInclusion_val, StandardSimplex.lineMap_one, vb])
  refine ⟨⟨⟨γfun, hγ_cont⟩, h0, h1⟩, fun t ↦ ?_⟩
  have hsupp := StandardSimplex.support_subset (StandardSimplex.lineMap va vb t)
  have hval : (γfun t).1 = (StandardSimplex.lineMap va vb t : Ioo11 →₀ ℝ) :=
    faceInclusion_val _ σ _
  have hu4 : (γfun t).1 u4 = 0 := by
    refine Finsupp.notMem_support_iff.mp fun hm ↦ ?_
    rw [hval] at hm
    rcases Finset.mem_insert.mp (hsupp hm) with h | h
    · exact ha.1 h.symm
    · exact hb.1 (Finset.mem_singleton.mp h).symm
  have hu5 : (γfun t).1 u5 = 0 := by
    refine Finsupp.notMem_support_iff.mp fun hm ↦ ?_
    rw [hval] at hm
    rcases Finset.mem_insert.mp (hsupp hm) with h | h
    · exact ha.2 h.symm
    · exact hb.2 (Finset.mem_singleton.mp h).symm
  rintro (heq4 | heq5)
  · have := congrArg (fun z : K₁ ↦ z.1 u4) heq4
    change (γfun t).1 u4 = _ at this
    rw [hu4, vertex_val, Finsupp.single_eq_same] at this
    norm_num at this
  · have := congrArg (fun z : K₁ ↦ z.1 u5) heq5
    change (γfun t).1 u5 = _ at this
    rw [hu5, vertex_val, Finsupp.single_eq_same] at this
    norm_num at this

private lemma good_vertices_joinedIn_u3 :
    ∀ u : Ioo11, u ≠ u4 → u ≠ u5 →
      JoinedIn ({vertex (orderComplex Ioo11) u4, vertex (orderComplex Ioo11) u5}ᶜ)
        (vertex (orderComplex Ioo11) u3) (vertex (orderComplex Ioo11) u) := by
  intro u h4 h5
  have j36 := lineMap_faceInclusion_mem_compl_pair
    (a := u3) (b := u6) (by decide) (by decide) (by decide)
  have j26 := lineMap_faceInclusion_mem_compl_pair
    (a := u2) (b := u6) (by decide) (by decide) (by decide)
  have j37 := lineMap_faceInclusion_mem_compl_pair
    (a := u3) (b := u7) (by decide) (by decide) (by decide)
  have j17 := lineMap_faceInclusion_mem_compl_pair
    (a := u1) (b := u7) (by decide) (by decide) (by decide)
  have j38 := lineMap_faceInclusion_mem_compl_pair
    (a := u3) (b := u8) (by decide) (by decide) (by decide)
  have j39 := lineMap_faceInclusion_mem_compl_pair
    (a := u3) (b := u9) (by decide) (by decide) (by decide)
  rcases ioo11_ne_u4_u5_cases u h4 h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact j37.trans j17.symm
  · exact j36.trans j26.symm
  · exact JoinedIn.refl (by
      rintro (heq | heq) <;>
        exact absurd (vertex_injective (orderComplex Ioo11) heq) (by decide))
  · exact j36
  · exact j37
  · exact j38
  · exact j39

private lemma compl_u4_u5_isPathConnected :
    IsPathConnected ({vertex (orderComplex Ioo11) u4, vertex (orderComplex Ioo11) u5}ᶜ) := by
  classical
  let K₁ := (orderComplex Ioo11).Realization
  let v3 := vertex (orderComplex Ioo11) u3
  let v4 := vertex (orderComplex Ioo11) u4
  let v5 := vertex (orderComplex Ioo11) u5
  let S : Set K₁ := {v4, v5}ᶜ
  have hv3S : v3 ∈ S := by
    rintro (heq | heq) <;>
      exact absurd (vertex_injective (orderComplex Ioo11) heq) (by decide)
  refine ⟨v3, hv3S, fun y hyS ↦ ?_⟩
  have hgood : ∃ u ∈ y.1.support, u ≠ u4 ∧ u ≠ u5 := by
    by_contra hnone
    push Not at hnone
    have hsub : ∀ u ∈ y.1.support, u = u4 ∨ u = u5 := fun u hu ↦ by
      by_cases h4 : u = u4
      · exact Or.inl h4
      · exact Or.inr (hnone u hu h4)
    have hnotboth : ¬ (u4 ∈ y.1.support ∧ u5 ∈ y.1.support) := fun ⟨h4, h5⟩ ↦
      absurd (le_or_le_of_mem_orderComplex (support_mem _ y) h4 h5) (by decide)
    obtain ⟨w, hw⟩ := (mem_orderComplex_iff.mp (support_mem _ y)).1
    rcases hsub w hw with rfl | rfl
    · have hsupp : y.1.support = {u4} := Finset.Subset.antisymm
        (fun a ha ↦ Finset.mem_singleton.mpr ((hsub a ha).resolve_right
          fun ha5 ↦ hnotboth ⟨hw, ha5 ▸ ha⟩))
        (Finset.singleton_subset_iff.mpr hw)
      exact hyS (Or.inl (Realization.eq_vertex_of_support_eq _ y hsupp))
    · have hsupp : y.1.support = {u5} := Finset.Subset.antisymm
        (fun a ha ↦ Finset.mem_singleton.mpr ((hsub a ha).resolve_left
          fun ha4 ↦ hnotboth ⟨ha4 ▸ ha, hw⟩))
        (Finset.singleton_subset_iff.mpr hw)
      exact hyS (Or.inr (Realization.eq_vertex_of_support_eq _ y hsupp))
  obtain ⟨u, hu, hu4, hu5⟩ := hgood
  let σ : Face (orderComplex Ioo11) := carrier (orderComplex Ioo11) y
  let bu : StandardSimplex σ.1 :=
    ⟨Finsupp.single u 1, (vertexSimplex (σ := σ.1) (by rw [carrier_val]; exact hu)).2⟩
  let y' : StandardSimplex σ.1 := ⟨y.1, mem_convexHull_carrier _ y⟩
  let γfun : unitInterval → K₁ := fun t ↦ faceInclusion _ σ (StandardSimplex.lineMap bu y' t)
  have hcont_line : Continuous (StandardSimplex.lineMap bu y') :=
    continuous_standardSimplex_lineMap bu y'
  have h0 : γfun 0 = vertex (orderComplex Ioo11) u := Subtype.ext (by
    simp [γfun, faceInclusion_val, StandardSimplex.lineMap_zero, bu])
  have h1 : γfun 1 = y := Subtype.ext (by
    simp [γfun, faceInclusion_val, StandardSimplex.lineMap_one, y'])
  have hγ_S : ∀ t : unitInterval, γfun t ∈ S := fun t ↦ by
    have hpos : 0 < (γfun t).1 u := by
      have hcoord : (γfun t).1 u = (1 - (t : ℝ)) * 1 + (t : ℝ) * y.1 u := by
        simp [γfun, faceInclusion_val, StandardSimplex.coe_lineMap,
          AffineMap.lineMap_apply_module, bu, y']
      rw [hcoord]
      have hyu : 0 < y.1 u := Realization.pos_of_mem_support _ y hu
      rcases t.2.1.eq_or_lt with ht0 | htpos
      · rw [← ht0]; norm_num
      · nlinarith [t.2.2]
    rintro (heq4 | heq5)
    · have := congrArg (fun z : K₁ ↦ z.1 u) heq4
      rw [vertex_val, Finsupp.single_eq_of_ne hu4] at this
      linarith
    · have := congrArg (fun z : K₁ ↦ z.1 u) heq5
      rw [vertex_val, Finsupp.single_eq_of_ne hu5] at this
      linarith
  exact (good_vertices_joinedIn_u3 u hu4 hu5).trans ⟨⟨⟨γfun,
    (continuous_faceInclusion _ σ).comp hcont_line⟩, h0, h1⟩, hγ_S⟩

private lemma ioo11_comp_u1_u4 (w : Ioo11)
    (h1 : w ≤ u1 ∨ u1 ≤ w) (h4 : w ≤ u4 ∨ u4 ≤ w) : w = u1 ∨ w = u4 := by
  rcases w with ⟨⟨i⟩, hi⟩
  have h : ∀ j : Fin 15, (⊥ : PGrad) < ⟨j⟩ → ⟨j⟩ < (⟨11⟩ : PGrad) →
      (⟨j⟩ ≤ (⟨1⟩ : PGrad) ∨ (⟨1⟩ : PGrad) ≤ ⟨j⟩) →
      (⟨j⟩ ≤ (⟨4⟩ : PGrad) ∨ (⟨4⟩ : PGrad) ≤ ⟨j⟩) →
      j = 1 ∨ j = 4 := by decide
  rcases h i hi.1 hi.2 h1 h4 with rfl | rfl
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext rfl)

private lemma openPartialHomeomorph_sphere_compl_not_preconnected
    {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (φ : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace ℝ (Fin 1)))
    (hsrc : φ.source = ({p}ᶜ : Set _)) (htgt : φ.target = Set.univ) (hpq : p ≠ q) :
    ¬ IsPreconnected ({p, q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  intro hpre
  let r0 : ℝ := (φ q).ofLp 0
  let T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {p, q}ᶜ
  let g : ↥T → ℝ := fun z ↦ (φ z.1).ofLp 0
  have hT_sub : T ⊆ φ.source := fun z hz ↦ by
    rw [hsrc]
    exact fun hzp ↦ hz (Or.inl hzp)
  have hg_cont : Continuous g := by
    have hφT : Continuous fun z : ↥T ↦ φ z.1 :=
      φ.continuousOn.comp_continuous continuous_subtype_val (fun z : ↥T ↦ hT_sub z.2)
    exact (continuous_apply 0).comp
      ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp hφT)
  let zPos := φ.symm (WithLp.toLp 2 (fun _ ↦ r0 + 1))
  let zNeg := φ.symm (WithLp.toLp 2 (fun _ ↦ r0 - 1))
  have hzPos_src : zPos ∈ φ.source := φ.map_target (htgt ▸ mem_univ _)
  have hzNeg_src : zNeg ∈ φ.source := φ.map_target (htgt ▸ mem_univ _)
  have hrPos : (φ zPos).ofLp 0 = r0 + 1 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0)
      (φ.right_inv (htgt ▸ mem_univ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r0 + 1))))
    exact h
  have hrNeg : (φ zNeg).ofLp 0 = r0 - 1 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0)
      (φ.right_inv (htgt ▸ mem_univ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r0 - 1))))
    exact h
  have hzPos_T : zPos ∈ T := by
    rintro (hzp | hzq)
    · exact (hsrc ▸ hzPos_src) hzp
    · have hφ := congrArg (fun z ↦ (φ z).ofLp 0) hzq
      rw [hrPos] at hφ
      change r0 + 1 = r0 at hφ
      linarith
  have hzNeg_T : zNeg ∈ T := by
    rintro (hzp | hzq)
    · exact (hsrc ▸ hzNeg_src) hzp
    · have hφ := congrArg (fun z ↦ (φ z).ofLp 0) hzq
      rw [hrNeg] at hφ
      change r0 - 1 = r0 at hφ
      linarith
  have hgPos : r0 ≤ g ⟨zPos, hzPos_T⟩ := by
    change r0 ≤ (φ zPos).ofLp 0
    rw [hrPos]
    linarith
  have hgNeg : g ⟨zNeg, hzNeg_T⟩ ≤ r0 := by
    change (φ zNeg).ofLp 0 ≤ r0
    rw [hrNeg]
    linarith
  have hpre_range : IsPreconnected (Set.range g) :=
    @isPreconnected_range _ _ _ _ (isPreconnected_iff_preconnectedSpace.mp hpre) g hg_cont
  have hord : Set.OrdConnected (Set.range g) := isPreconnected_iff_ordConnected.mp hpre_range
  obtain ⟨z, hz⟩ := hord.out (mem_range_self ⟨zNeg, hzNeg_T⟩)
    (mem_range_self ⟨zPos, hzPos_T⟩) ⟨hgNeg, hgPos⟩
  have hφeq : φ z.1 = φ q := by
    ext i; fin_cases i; exact hz
  have hq_src : q ∈ φ.source := by
    rw [hsrc]
    exact fun hqp ↦ hpq hqp.symm
  exact z.2 (Or.inr (φ.injOn (hT_sub z.2) hq_src hφeq))

private lemma sphere2_compl_pair_not_preconnected
    {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (hpq : p ≠ q) :
    ¬ IsPreconnected ({p, q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  exact openPartialHomeomorph_sphere_compl_not_preconnected
    (stereographic' (E := EuclideanSpace ℝ (Fin 2)) 1 p)
    (stereographic'_source p) (stereographic'_target p) hpq

/-- For the rank-3 degree-7 element `⟨11⟩` of `PGrad`, the realization of
`orderComplex (Set.Ioo ⊥ ⟨11⟩)` is not homeomorphic to any sphere
`Metric.sphere (0 : Fin n → ℝ) 1` (`ct-hershstadnyk.tex:634`). -/
theorem not_nonempty_homeomorph_realization_pGrad_Ioo_c1_sphere (n : ℕ) :
    ¬ Nonempty ((orderComplex (Set.Ioo (⊥ : PGrad) ⟨11⟩)).Realization ≃ₜ
      Metric.sphere (0 : Fin n → ℝ) 1) := by
  classical
  let K₁ := (orderComplex Ioo11).Realization
  cases n with
  | zero =>
    rintro ⟨h⟩
    have h0 : (h (vertex (orderComplex Ioo11) u1)).1 = 0 := Subsingleton.elim _ _
    have hmem := (h (vertex (orderComplex Ioo11) u1)).2
    rw [Metric.mem_sphere, h0, dist_self] at hmem
    norm_num at hmem
  | succ m =>
    cases m with
    | zero =>
      rintro ⟨h⟩
      let q1 := h (vertex (orderComplex Ioo11) u1)
      let q2 := h (vertex (orderComplex Ioo11) u2)
      let q3 := h (vertex (orderComplex Ioo11) u3)
      have hpm : ∀ q : Metric.sphere (0 : Fin 1 → ℝ) 1, q.1 0 = 1 ∨ q.1 0 = -1 := fun q ↦ by
        have hnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        rw [Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton,
          coe_nnNorm, Real.norm_eq_abs] at hnorm
        exact abs_eq zero_le_one |>.mp hnorm
      have eqFin1 : ∀ {a b : Metric.sphere (0 : Fin 1 → ℝ) 1}, a.1 0 = b.1 0 → a = b :=
        fun h0 ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact h0)
      rcases hpm q1 with h1 | h1 <;> rcases hpm q2 with h2 | h2 <;> rcases hpm q3 with h3 | h3
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h1.trans h2.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h1.trans h2.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h1.trans h3.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h2.trans h3.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h2.trans h3.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h1.trans h3.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h1.trans h2.symm)))) (by decide)
      · exact absurd (vertex_injective _ (h.injective (eqFin1 (h1.trans h2.symm)))) (by decide)
    | succ m' =>
      cases m' with
      | zero =>
        rintro ⟨h⟩
        let hE := h.trans (Topology.RelCWComplex.euclideanSphereHomeomorphSphere 2).symm
        let v4 : K₁ := vertex (orderComplex Ioo11) u4
        let v5 : K₁ := vertex (orderComplex Ioo11) u5
        let p := hE v4
        let q := hE v5
        have himg : hE '' ({v4, v5}ᶜ : Set K₁) = ({p, q}ᶜ : Set _) := by
          ext z
          simp only [mem_image, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
          refine ⟨?_, fun hz ↦ ⟨hE.symm z, ?_, hE.apply_symm_apply z⟩⟩
          · rintro ⟨y, hy, rfl⟩ (hpy | hqy)
            · exact hy (Or.inl (hE.injective hpy))
            · exact hy (Or.inr (hE.injective hqy))
          · rintro (hy4 | hy5)
            · exact hz (Or.inl (by simpa [p, v4, hy4] using (hE.apply_symm_apply z).symm))
            · exact hz (Or.inr (by simpa [q, v5, hy5] using (hE.apply_symm_apply z).symm))
        have hpre : IsPreconnected ({p, q}ᶜ : Set _) := by
          rw [← himg]
          exact (IsPathConnected.isConnected compl_u4_u5_isPathConnected).isPreconnected.image hE
            hE.continuous.continuousOn
        exact sphere2_compl_pair_not_preconnected
          (fun hpq ↦ absurd (vertex_injective _ (hE.injective hpq)) (by decide)) hpre
      | succ k =>
        rintro ⟨h⟩
        let hE := h.trans (Topology.RelCWComplex.euclideanSphereHomeomorphSphere (k + 3)).symm
        let σ₀ : Face (orderComplex Ioo11) :=
          ⟨{u1, u4}, (pair_mem_orderComplex_iff u1 u4).mpr (Or.inl (by decide))⟩
        let v1' : StandardSimplex σ₀.1 :=
          ⟨Finsupp.single u1 1, (vertexSimplex (σ := σ₀.1) (Finset.mem_insert_self u1 _)).2⟩
        let v4' : StandardSimplex σ₀.1 :=
          ⟨Finsupp.single u4 1, (vertexSimplex (σ := σ₀.1)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self u4))).2⟩
        let U : Set K₁ := {y : K₁ | 0 < y.1 u1 ∧ 0 < y.1 u4}
        have hU_open : IsOpen U := by
          have hc1 : Continuous fun y : K₁ ↦ y.1 u1 :=
            (continuous_apply u1).comp (continuous_realization_coe _)
          have hc4 : Continuous fun y : K₁ ↦ y.1 u4 :=
            (continuous_apply u4).comp (continuous_realization_coe _)
          exact (isOpen_Ioi.preimage hc1).inter (isOpen_Ioi.preimage hc4)
        let mPt : K₁ := faceInclusion _ σ₀
          (StandardSimplex.lineMap v1' v4' ⟨1 / 2, by norm_num, by norm_num⟩)
        have hm_mem : mPt ∈ U := by
          have hu14 : u1 ≠ u4 := by decide
          refine ⟨?_, ?_⟩
          · change 0 < (faceInclusion _ σ₀ _).1 u1
            simp [faceInclusion_val, StandardSimplex.coe_lineMap,
              AffineMap.lineMap_apply_module, v1', v4', hu14.symm]
            norm_num
          · change 0 < (faceInclusion _ σ₀ _).1 u4
            simp [faceInclusion_val, StandardSimplex.coe_lineMap,
              AffineMap.lineMap_apply_module, v1', v4', hu14]
        have hsupp_sub : ∀ y ∈ U, y.1.support ⊆ {u1, u4} := fun y hy w hw ↦ by
          have h1S : u1 ∈ y.1.support := Finsupp.mem_support_iff.mpr hy.1.ne'
          have h4S : u4 ∈ y.1.support := Finsupp.mem_support_iff.mpr hy.2.ne'
          have h1 := le_or_le_of_mem_orderComplex (support_mem _ y) hw h1S
          have h4 := le_or_le_of_mem_orderComplex (support_mem _ y) hw h4S
          rcases ioo11_comp_u1_u4 w h1 h4 with rfl | rfl <;> simp
        have hsum_two : ∀ y ∈ U, y.1 u1 + y.1 u4 = 1 := fun y hy ↦ by
          have hsum := Realization.sum_eq_one (orderComplex Ioo11) y
          rw [Finsupp.sum_of_support_subset _ (hsupp_sub y hy) _ (fun _ _ ↦ rfl),
            Finset.sum_pair (by decide : u1 ≠ u4)] at hsum
          exact hsum
        let lineFun : Set.Ioo (0 : ℝ) 1 → K₁ := fun t ↦
          faceInclusion _ σ₀ (StandardSimplex.lineMap v1' v4' ⟨t.1, Ioo_subset_Icc_self t.2⟩)
        have hline_cont : Continuous lineFun := (continuous_faceInclusion _ σ₀).comp
          ((continuous_standardSimplex_lineMap v1' v4').comp (continuous_subtype_val.subtype_mk _))
        have hline_mem : ∀ t : Set.Ioo (0 : ℝ) 1, lineFun t ∈ U := fun t ↦ by
          have hu14 : u1 ≠ u4 := by decide
          refine ⟨?_, ?_⟩
          · simp only [lineFun, faceInclusion_val, StandardSimplex.coe_lineMap,
              AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, v1', v4', Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hu14, mul_one, mul_zero, add_zero]
            exact sub_pos.mpr t.2.2
          · simp only [lineFun, faceInclusion_val, StandardSimplex.coe_lineMap,
              AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, v1', v4', Finsupp.single_eq_of_ne hu14.symm,
              Finsupp.single_eq_same, mul_zero, zero_add, mul_one]
            exact t.2.1
        let eUI : ↥U ≃ₜ Set.Ioo (0 : ℝ) 1 :=
          { toFun := fun y ↦ ⟨y.1.1 u4, y.2.2, by linarith [y.2.1, hsum_two y.1 y.2]⟩
            invFun := fun t ↦ ⟨lineFun t, hline_mem t⟩
            left_inv := fun y ↦ by
              apply Subtype.ext; apply Subtype.ext; apply Finsupp.ext; intro w
              have hu14 : u1 ≠ u4 := by decide
              by_cases hw1 : w = u1
              · subst hw1
                simp only [lineFun, faceInclusion_val, StandardSimplex.coe_lineMap,
                  AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
                  Pi.smul_apply, smul_eq_mul, v1', v4', Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hu14, mul_one, mul_zero, add_zero]
                linarith [hsum_two y.1 y.2]
              · by_cases hw4 : w = u4
                · subst hw4
                  simp [lineFun, faceInclusion_val, StandardSimplex.coe_lineMap,
                    AffineMap.lineMap_apply_module, v1', v4', hu14.symm]
                · have hzero : y.1.1 w = 0 := Finsupp.notMem_support_iff.mp fun hwS ↦ by
                    rcases Finset.mem_insert.mp (hsupp_sub y.1 y.2 hwS) with h | h
                    · exact hw1 h
                    · exact hw4 (Finset.mem_singleton.mp h)
                  simp [lineFun, faceInclusion_val, StandardSimplex.coe_lineMap,
                    AffineMap.lineMap_apply_module, v1', v4',
                    Ne.symm hw1, Ne.symm hw4, hzero]
            right_inv := fun t ↦ by
              apply Subtype.ext
              have hu14 : u1 ≠ u4 := by decide
              simp [lineFun, faceInclusion_val, StandardSimplex.coe_lineMap,
                AffineMap.lineMap_apply_module, v1', v4', hu14.symm]
            continuous_toFun := Continuous.subtype_mk
              ((continuous_apply u4).comp ((continuous_realization_coe _).comp
                continuous_subtype_val)) _
            continuous_invFun := hline_cont.subtype_mk _ }
        let inclConst : ℝ → (Fin 1 → ℝ) := fun r _ ↦ r
        have hEmbConst : IsEmbedding inclConst :=
          IsEmbedding.of_comp (continuous_pi fun _ ↦ continuous_id)
            (continuous_apply 0) IsEmbedding.id
        let inclU : ↥U → EuclideanSpace ℝ (Fin 1) :=
          fun y ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (inclConst (eUI y).1)
        have hinclU_emb : IsEmbedding inclU :=
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.isEmbedding.comp hEmbConst).comp
            (IsEmbedding.subtypeVal.comp eUI.isEmbedding)
        have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 3))) = (k + 2) + 1) :=
          ⟨by simp⟩
        let w₀ := hE mPt
        let c := chartAt (EuclideanSpace ℝ (Fin (k + 2))) w₀
        let W' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) :=
          (hE '' U) ∩ c.source
        have hW'_open : IsOpen W' := (hE.isOpenMap U hU_open).inter c.open_source
        have : Nonempty ↥W' := ⟨⟨w₀, mem_image_of_mem hE hm_mem, mem_chart_source _ w₀⟩⟩
        have hc_openEmb : IsOpenEmbedding (W'.domRestrict c) :=
          hW'_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
            (E := EuclideanSpace ℝ (Fin (k + 2))) (F := EuclideanSpace ℝ (Fin (k + 2)))
            (c.continuousOn.mono inter_subset_right) (c.injOn.mono inter_subset_right) rfl
        let toU : ↥W' → ↥U := fun w ↦ ⟨hE.symm w.1, by
          obtain ⟨y, hy, heq⟩ := w.2.1
          rwa [← heq, hE.symm_apply_apply]⟩
        have htoU_emb : IsEmbedding toU :=
          IsEmbedding.of_comp
            (Continuous.subtype_mk (hE.symm.continuous.comp continuous_subtype_val) _)
            continuous_subtype_val (hE.symm.isEmbedding.comp IsEmbedding.subtypeVal)
        have hle := hc_openEmb.finrank_le_of_isEmbedding (hinclU_emb.comp htoU_emb)
        simp at hle

end TopologySection

/-! ### 3. Regular-CW non-face-lattice theorems (`ct-hershstadnyk.tex:634`) -/

noncomputable section RegularCWSection

/-- For any cell `e` of a Hausdorff regular CW complex `C`, the order complex of the strict
principal lower ideal `Set.Iio e` in `RelCWComplex.FacePoset C` is homeomorphic to
`Metric.sphere (0 : Fin e.dim → ℝ) 1` (Björner Prop. 3.1 consequence,
`ct-hershstadnyk.tex:634`). -/
theorem frontierSubcomplex_homeomorph_sphere {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] [CWComplex.IsRegular C] (e : Topology.RelCWComplex.FacePoset C) :
    Nonempty ((orderComplex (Set.Iio e)).Realization ≃ₜ Metric.sphere (0 : Fin e.dim → ℝ) 1) := by
  let I : ∀ n, Set (Topology.RelCWComplex.cell C n) :=
    fun n ↦ {j | (⟨n, j⟩ : Topology.RelCWComplex.FacePoset C) < e}
  have hI : Topology.CWComplex.IsCellularClosed C I :=
    Topology.CWComplex.isCellularClosed_iff.mpr fun n i hi x hxF ↦ by
      rw [← Topology.RelCWComplex.FacePoset.cellFrontier_def ⟨n, i⟩,
        Topology.CWComplex.IsRegular.cellFrontier_eq_iUnion_openCell] at hxF
      obtain ⟨f, hf_lt, hxf⟩ := mem_iUnion₂.mp hxF
      rw [Topology.RelCWComplex.FacePoset.openCell_def] at hxf
      exact mem_iUnion₂.mpr ⟨f.dim, Topology.RelCWComplex.FacePoset.dim_lt_of_lt hf_lt,
        mem_iUnion₂.mpr ⟨f.index, hf_lt.trans hi, hxf⟩⟩
  let F := Topology.CWComplex.Subcomplex.ofIsCellularClosed hI
  have hF_eq : (F : Set X) = e.cellFrontier := by
    rw [Topology.CWComplex.Subcomplex.coe_ofIsCellularClosed hI,
      Topology.CWComplex.IsRegular.cellFrontier_eq_iUnion_openCell e]
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨n, ⟨j, hj⟩, hx⟩
      exact ⟨⟨n, j⟩, hj, by rwa [Topology.RelCWComplex.FacePoset.openCell_def]⟩
    · rintro ⟨f, hf, hx⟩
      rw [Topology.RelCWComplex.FacePoset.openCell_def] at hx
      exact ⟨f.dim, ⟨f.index, hf⟩, hx⟩
  have hF_cpt : IsCompact (F : Set X) := by
    rw [hF_eq, Topology.RelCWComplex.FacePoset.cellFrontier_def]
    exact (Topology.RelCWComplex.isCompact_closedCell (C := C) (n := e.dim)
      (i := e.index)).of_isClosed_subset Topology.RelCWComplex.isClosed_cellFrontier
      (Topology.RelCWComplex.cellFrontier_subset_closedCell e.dim e.index)
  have _ : Topology.CWComplex.Finite (F : Set X) :=
    Topology.CWComplex.isCompact_iff_finite.mp hF_cpt
  let hF_iso : Topology.RelCWComplex.FacePoset (F : Set X) ≃o Set.Iio e :=
    { toFun := fun a ↦ ⟨F.facePosetEmbedding a, by
        rw [Topology.RelCWComplex.Subcomplex.facePosetEmbedding_apply]
        exact Eq.mp (congrArg (a.index.1 ∈ ·)
          (Topology.RelCWComplex.Subcomplex.ofIsCellularClosed_I hI a.dim)) a.index.2⟩
      invFun := fun b ↦ ⟨b.1.dim, ⟨b.1.index,
        Eq.mpr (congrArg (b.1.index ∈ ·)
          (Topology.RelCWComplex.Subcomplex.ofIsCellularClosed_I hI b.1.dim)) b.2⟩⟩
      left_inv := fun a ↦ F.facePosetEmbedding.injective (by
        rw [Topology.RelCWComplex.Subcomplex.facePosetEmbedding_apply])
      right_inv := fun b ↦ by
        cases b
        exact Subtype.ext (Topology.RelCWComplex.Subcomplex.facePosetEmbedding_apply _ _)
      map_rel_iff' := fun {_ _} ↦ F.facePosetEmbedding.le_iff_le }
  obtain ⟨φ⟩ := Topology.CWComplex.nonempty_homeomorph_realization_orderComplex (F : Set X)
  let hF_eq' : (F : Set X) = Topology.RelCWComplex.cellFrontier e.dim e.index :=
    hF_eq.trans (Topology.RelCWComplex.FacePoset.cellFrontier_def e)
  let ψ : Metric.sphere (0 : Fin e.dim → ℝ) 1 ≃ₜ (orderComplex (Set.Iio e)).Realization :=
    (Topology.RelCWComplex.cellFrontierHomeomorph (C := C) e.dim e.index).trans
      ((Homeomorph.setCongr hF_eq'.symm).trans
        (φ.trans (Order.orderComplexHomeomorphOfOrderIso hF_iso)))
  exact ⟨ψ.symm⟩

/-- Canonical homeomorphism `(orderComplex Pᵒᵈ).Realization ≃ₜ (orderComplex P).Realization`. -/
def orderComplexDualHomeomorph (P : Type*) [Preorder P] :
    (orderComplex Pᵒᵈ).Realization ≃ₜ (orderComplex P).Realization := by
  classical
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex :=
    { toFun := OrderDual.ofDual
      map_face' := fun {σ} hσ ↦ by
        rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_orderComplex_iff'] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        rcases hσ.2 a' ha' b' hb' with h | h
        · exact Or.inr (OrderDual.ofDual_le_ofDual.mpr h)
        · exact Or.inl (OrderDual.ofDual_le_ofDual.mpr h) }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex :=
    { toFun := OrderDual.toDual
      map_face' := fun {σ} hσ ↦ by
        rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_orderComplex_iff'] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        rcases hσ.2 a' ha' b' hb' with h | h
        · exact Or.inr (OrderDual.toDual_le_toDual.mpr h)
        · exact Or.inl (OrderDual.toDual_le_toDual.mpr h) }
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.coe_injective; ext x
    simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply,
      PreAbstractSimplicialComplex.SimplicialMap.coe_mk, f, g]
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.coe_injective; ext x
    simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply,
      PreAbstractSimplicialComplex.SimplicialMap.coe_mk, f, g]
  exact f.realizationHomeomorph g hgf hfg

private def iooBotOrderIsoIio {A B : Type*} [PartialOrder A] [BoundedOrder A] [PartialOrder B]
    (e : A ≃o WithTop (WithBot B)) {a : A} (ha_bot : ⊥ < a) (ha_top : a < ⊤) :
    Σ f : B, Set.Ioo (⊥ : A) a ≃o Set.Iio f := by
  have hea : e a ∈ Set.Ioo (⊥ : WithTop (WithBot B)) ⊤ :=
    ⟨e.map_bot ▸ e.lt_iff_lt.mpr ha_bot, e.map_top ▸ e.lt_iff_lt.mpr ha_top⟩
  let iso := Order.iooWithTopWithBotOrderIso B
  let f : B := iso ⟨e a, hea⟩
  refine ⟨f,
    { toFun := fun y ↦ ⟨iso ⟨e y.1,
          e.map_bot ▸ e.lt_iff_lt.mpr y.2.1,
          e.map_top ▸ e.lt_iff_lt.mpr (y.2.2.trans ha_top)⟩,
        by
          change iso ⟨e y.1, _⟩ < iso ⟨e a, hea⟩
          exact iso.lt_iff_lt.mpr (e.lt_iff_lt.mpr y.2.2)⟩
      invFun := fun g ↦ ⟨e.symm (iso.symm g.1).1, by
        have hlt : (iso.symm g.1).1 < (iso.symm f).1 := iso.symm.lt_iff_lt.mpr g.2
        have heq_a : (iso.symm f).1 = e a := congrArg Subtype.val (iso.symm_apply_apply ⟨e a, hea⟩)
        rw [heq_a] at hlt
        exact ⟨e.symm.map_bot ▸ e.symm.lt_iff_lt.mpr (iso.symm g.1).2.1,
          (e.symm_apply_apply a) ▸ e.symm.lt_iff_lt.mpr hlt⟩⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ Subtype.ext ((congrArg iso
        (Subtype.ext (e.apply_symm_apply (iso.symm g.1).1))).trans (iso.apply_symm_apply g.1))
      map_rel_iff' := fun {y₁ y₂} ↦ by
        change iso ⟨e y₁.1, _⟩ ≤ iso ⟨e y₂.1, _⟩ ↔ y₁ ≤ y₂
        rw [iso.le_iff_le]
        exact e.le_iff_le }⟩

/-- `PGrad` is not order-isomorphic to the face lattice `WithTop (WithBot (FacePoset C))` of any
regular CW complex `C` in a Hausdorff space (`ct-hershstadnyk.tex:634`). -/
theorem pGrad_not_orderIso_faceLattice {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] [CWComplex.IsRegular C] :
    ¬ Nonempty (PGrad ≃o WithTop (WithBot (Topology.RelCWComplex.FacePoset C))) := by
  rintro ⟨e⟩
  obtain ⟨f, iso⟩ := iooBotOrderIsoIio e (by decide : (⊥ : PGrad) < ⟨11⟩)
    (by decide : (⟨11⟩ : PGrad) < ⊤)
  obtain ⟨hS⟩ := frontierSubcomplex_homeomorph_sphere C f
  exact not_nonempty_homeomorph_realization_pGrad_Ioo_c1_sphere f.dim
    ⟨(Order.orderComplexHomeomorphOfOrderIso iso).trans hS⟩

/-- `PGradᵒᵈ` is not order-isomorphic to the face lattice `WithTop (WithBot (FacePoset C))` of any
regular CW complex `C` in a Hausdorff space (`ct-hershstadnyk.tex:634`). -/
theorem pGradDual_not_orderIso_faceLattice {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] [CWComplex.IsRegular C] :
    ¬ Nonempty (PGradᵒᵈ ≃o WithTop (WithBot (Topology.RelCWComplex.FacePoset C))) := by
  rintro ⟨e⟩
  have hbot : (⊥ : PGradᵒᵈ) < OrderDual.toDual ⟨1⟩ := by
    change (⟨1⟩ : PGrad) < ⊤; decide
  have htop : OrderDual.toDual (⟨1⟩ : PGrad) < ⊤ := by
    change (⊥ : PGrad) < ⟨1⟩; decide
  obtain ⟨f, iso1⟩ := iooBotOrderIsoIio e hbot htop
  let iso2 : Set.Ioo (⊥ : PGradᵒᵈ) (OrderDual.toDual ⟨1⟩) ≃o
      (Set.Ioo (⟨1⟩ : PGrad) ⊤)ᵒᵈ :=
    { toFun := fun y ↦ OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2.2, y.2.1⟩
      invFun := fun z ↦
        ⟨OrderDual.toDual (OrderDual.ofDual z).1,
          (OrderDual.ofDual z).2.2, (OrderDual.ofDual z).2.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  obtain ⟨hS⟩ := frontierSubcomplex_homeomorph_sphere C f
  let hHomeo := ((orderComplexDualHomeomorph (Set.Ioo (⟨1⟩ : PGrad) ⊤)).symm.trans
    (Order.orderComplexHomeomorphOfOrderIso iso2.symm)).trans
      ((Order.orderComplexHomeomorphOfOrderIso iso1).trans hS)
  exact not_nonempty_homeomorph_realization_pGrad_Ioo_atom_sphere
    (by decide : (⊥ : PGrad) ⋖ ⟨1⟩) f.dim ⟨hHomeo⟩

end RegularCWSection

end Papers.arxiv_2503_22110
