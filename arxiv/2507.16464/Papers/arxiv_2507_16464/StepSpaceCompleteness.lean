module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Vizvari, Gergely Kovacs, Benedek Nagy,
   Necet Deniz Turgay, "Hilbert basis in the face-centered cubic grid -- mathematical proofs",
   arXiv:2507.16464 (v1), https://arxiv.org/abs/2507.16464v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16464.FCCGrid
public import Papers.arxiv_2507_16464.FCCTable1
public import Papers.arxiv_2507_16464.HilbertBasisGeneral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_16464.StepSpaceProperties

/-!
# Section 5.2: Completeness of Table 1 via MIP Bounds and Type-11 Erratum

Formalizes in Lean with standard axioms Section 5.2 of Béla Vizvári, Gergely Kovács, Benedek
Nagy, and Neşet Deniz Turgay, *Hilbert basis in the face-centered cubic grid*
(`arXiv:2507.16464v1`), proving that Table 1 exhausts the unique minimal Hilbert basis
`fccMinimalHilbertBasis` of the FCC step-space cone.

## Main declarations

* `SatisfiesSection52Bounds`, `stepIndicator`, `SatisfiesIndicatorLinking`,
  `SatisfiesType179Inequalities`, `actStepSpace_satisfiesSection52Bounds_iff`,
  `satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis`,
  `satisfiesIndicatorLinking_of_mem_fccMinimalHilbertBasis`,
  `satisfiesType179Inequalities_of_mem_fccMinimalHilbertBasis`.
* Type 8, 10, 11 support uniqueness and infeasibility:
  `eq_fccType8Example_of_support_subset`, `eq_of_mem_fccType8Set_of_support_subset`,
  `eq_fccType10Example_of_support_subset`, `eq_of_mem_fccType10Set_of_support_subset`,
  `eq_fccType11Example_of_support_subset`, `eq_of_mem_fccType11Set_of_support_subset`,
  `not_feasible_type8_e508`, `not_feasible_type10_e509`,
  `type8_partner_satisfies_literal_type11_constraints`,
  `eq_fccType11TwinExample_or_type8_of_type11_single_constraint`,
  `eq_fccType11TwinExample_of_type11_single_constraint_and_type8_excl`,
  `not_feasible_type11_combined_of_type8_excl`,
  `not_feasible_type11_larger_support`.
* Completeness: `fccMinimalHilbertBasis_subset_fccTable1Set`,
  `fccMinimalHilbertBasis_eq_fccTable1Set`.

## Source correspondence & errata

* `FCCHilbert250514_arxiv.tex`: lines 616–772 (Section 5.2).
* Erratum at lines 756–761: adding `x_1 = 1, x_2 = 1, x_{13} + x_{18} ≤ 3, x_{14} + x_{17} ≤ 3`
  without excluding the Type-8 support leaves `a_1 + a_2 + 2d_4` feasible for every `M ≥ 2`
  (`type8_partner_satisfies_literal_type11_constraints`); adding `x_1 + x_2 + y_{10} ≤ 2`
  (`not_feasible_type11_combined_of_type8_excl`) or `1 ≤ x_{13}, 1 ≤ x_{18}`
  (`not_feasible_type11_larger_support`) yields infeasibility.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_16464

private lemma nn {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (j : Fin 18) : 0 ≤ w j :=
  (mem_fccMinimalHilbertBasis_iff.mp hw).2.1.1 j

private lemma sn {x : Fin 18 → ℤ} (hx : x ∈ fccStepSpace) (j : Fin 18) : 0 ≤ x j := hx.1 j

private lemma nn4 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (a b c d : Fin 18) :
    0 ≤ w a ∧ 0 ≤ w b ∧ 0 ≤ w c ∧ 0 ≤ w d := ⟨nn hw a, nn hw b, nn hw c, nn hw d⟩

private lemma sn4 {x : Fin 18 → ℤ} (hx : x ∈ fccStepSpace) (a b c d : Fin 18) :
    0 ≤ x a ∧ 0 ≤ x b ∧ 0 ≤ x c ∧ 0 ≤ x d := ⟨sn hx a, sn hx b, sn hx c, sn hx d⟩

private abbrev gx : CubeSymm := ⟨1, ![true, false, false]⟩
private abbrev gy : CubeSymm := ⟨1, ![false, true, false]⟩
private abbrev gz : CubeSymm := ⟨1, ![false, false, true]⟩
private abbrev g110 : CubeSymm := ⟨1, ![true, true, false]⟩
private abbrev g111 : CubeSymm := ⟨1, ![true, true, true]⟩
private abbrev s01 : CubeSymm := ⟨Equiv.swap 0 1, ![false, false, false]⟩
private abbrev s02 : CubeSymm := ⟨Equiv.swap 0 2, ![false, false, false]⟩
private abbrev s02z : CubeSymm := ⟨Equiv.swap 0 2, ![false, false, true]⟩
private abbrev s12 : CubeSymm := ⟨Equiv.swap 1 2, ![false, false, false]⟩

private lemma stepSpace_rows {x : Fin 18 → ℤ} (hx : x ∈ fccStepSpace) :
    (2 * x 0 - 2 * x 3 + x 6 + x 7 - x 8 - x 9 + x 10 + x 11 - x 12 - x 13 = 0) ∧
    (2 * x 1 - 2 * x 4 + x 6 - x 7 + x 8 - x 9 + x 14 + x 15 - x 16 - x 17 = 0) ∧
    (2 * x 2 - 2 * x 5 + x 10 - x 11 + x 12 - x 13 + x 14 - x 15 + x 16 - x 17 = 0) :=
  ⟨by have h := congrFun hx.2 0; rwa [fccMatrix_mulVec_zero, Pi.zero_apply] at h,
   by have h := congrFun hx.2 1; rwa [fccMatrix_mulVec_one, Pi.zero_apply] at h,
   by have h := congrFun hx.2 2; rwa [fccMatrix_mulVec_two, Pi.zero_apply] at h⟩

private lemma hb_rows {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    (2 * w 0 - 2 * w 3 + w 6 + w 7 - w 8 - w 9 + w 10 + w 11 - w 12 - w 13 = 0) ∧
    (2 * w 1 - 2 * w 4 + w 6 - w 7 + w 8 - w 9 + w 14 + w 15 - w 16 - w 17 = 0) ∧
    (2 * w 2 - 2 * w 5 + w 10 - w 11 + w 12 - w 13 + w 14 - w 15 + w 16 - w 17 = 0) :=
  stepSpace_rows (mem_fccMinimalHilbertBasis_iff.mp hw).2.1

private lemma r0 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    2 * w 0 - 2 * w 3 + w 6 + w 7 - w 8 - w 9 + w 10 + w 11 - w 12 - w 13 = 0 := (hb_rows hw).1

private lemma sum_four_natAdd (x : Fin 18 → ℤ) {a b c d : Fin 12}
    (hab : a ∉ ({b, c, d} : Finset (Fin 12))) (hbc : b ∉ ({c, d} : Finset (Fin 12)))
    (hcd : c ≠ d) :
    ∑ j ∈ ({a, b, c, d} : Finset (Fin 12)), x (Fin.natAdd 6 j) =
      x (Fin.natAdd 6 a) + x (Fin.natAdd 6 b) + x (Fin.natAdd 6 c) + x (Fin.natAdd 6 d) := by
  rw [Finset.sum_insert hab, Finset.sum_insert hbc,
    Finset.sum_insert (Finset.notMem_singleton.mpr hcd), Finset.sum_singleton]; ring

private lemma pos2 {x : Fin 18 → ℤ} (a b : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b) :
    ∀ j ∈ ({a, b} : Finset (Fin 18)), 1 ≤ x j := fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b) with rfl | rfl <;> assumption

private lemma pos3 {x : Fin 18 → ℤ} (a b c : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b)
    (hc : 1 ≤ x c) : ∀ j ∈ ({a, b, c} : Finset (Fin 18)), 1 ≤ x j := fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b ∨ j = c) with rfl | rfl | rfl <;> assumption

private lemma pos4 {x : Fin 18 → ℤ} (a b c d : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b)
    (hc : 1 ≤ x c) (hd : 1 ≤ x d) : ∀ j ∈ ({a, b, c, d} : Finset (Fin 18)), 1 ≤ x j :=
  fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d) with
    rfl | rfl | rfl | rfl <;> assumption

private lemma pos5 {x : Fin 18 → ℤ} (a b c d e : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b)
    (hc : 1 ≤ x c) (hd : 1 ≤ x d) (he : 1 ≤ x e) :
    ∀ j ∈ ({a, b, c, d, e} : Finset (Fin 18)), 1 ≤ x j := fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e) with
    rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma pos6 {x : Fin 18 → ℤ} (a b c d e f : Fin 18) (ha : 1 ≤ x a) (hb : 1 ≤ x b)
    (hc : 1 ≤ x c) (hd : 1 ≤ x d) (he : 1 ≤ x e) (hf : 1 ≤ x f) :
    ∀ j ∈ ({a, b, c, d, e, f} : Finset (Fin 18)), 1 ≤ x j := fun j hj ↦ by
  rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = f) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma act_eq (g : CubeSymm) {w : Fin 18 → ℤ} (i j : Fin 18)
    (h : g.stepPerm.symm i = j := by decide) : g.actStepSpace w i = w j := by
  simp [CubeSymm.actStepSpace_apply, h]

private lemma act_le (g : CubeSymm) {w : Fin 18 → ℤ} (i j : Fin 18) {m : ℤ}
    (hm : m ≤ w j) (h : g.stepPerm.symm i = j := by decide) : m ≤ g.actStepSpace w i := by
  rwa [act_eq g i j h]

private lemma act_hb (g : CubeSymm) {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    g.actStepSpace w ∈ fccMinimalHilbertBasis :=
  (actStepSpace_mem_fccMinimalHilbertBasis_iff g w).mpr hw

private lemma mem179_wit (k : Fin 11) (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10)
    (g : CubeSymm) : g.actStepSpace (fccTypeExample k) ∈ fccType179Set := by
  have hm : g.actStepSpace (fccTypeExample k) ∈ fccTypeSet k := mem_fccTypeSet_iff.mpr ⟨g, rfl⟩
  rw [mem_fccType179Set_iff]
  fin_cases k <;> dsimp only at hm ⊢ <;> first
    | exact absurd rfl hk.1 | exact absurd rfl hk.2.1 | exact absurd rfl hk.2.2 | tauto

private lemma kill179 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11)
    (g : CubeSymm) (S : Finset (Fin 18)) (hwS : ∀ j ∈ S, 1 ≤ w j) (d : Fin 18) (m : ℤ)
    (hd : m < w d) (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ S := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : False := by
  refine notMem_fccMinimalHilbertBasis_of_type179_support_subset (mem179_wit k hk g) ?_
    (fun j hj ↦ mem_posSupport_iff.mpr (by have := hwS j (hS hj); omega)) hw
  intro heq; have := congrFun heq d; omega

private lemma zk2 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11) (g : CubeSymm)
    (a b : Fin 18) (ha : 1 ≤ w a) (d : Fin 18) (m : ℤ) (hd : m < w d)
    (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ {a, b} := by decide)
    (hm : g.actStepSpace (fccTypeExample k) d = m := by decide) : w b = 0 := by
  have := nn hw b; by_contra hne
  exact kill179 hw k g {a, b} (pos2 a b ha (by omega)) d m hd hk hS hm

private lemma eq_of_le_act {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11)
    (g : CubeSymm) (S : Finset (Fin 18))
    (hS : ∀ j : Fin 18, j ∉ S → g.actStepSpace (fccTypeExample k) j ≤ 0)
    (hwS : ∀ j ∈ S, g.actStepSpace (fccTypeExample k) j ≤ w j) :
    g.actStepSpace (fccTypeExample k) = w := by
  have hwK := (mem_fccMinimalHilbertBasis_iff.mp hw).2.1
  have hv_mem := act_hb g (fccTypeExample_mem_fccMinimalHilbertBasis k)
  exact (mem_fccMinimalHilbertBasis_iff_minimal.mp hw).2.2 _
    (mem_fccMinimalHilbertBasis_iff.mp hv_mem).2.1 (mem_fccMinimalHilbertBasis_iff.mp hv_mem).1
    fun j ↦ if hj : j ∈ S then hwS j hj else (hS j hj).trans (hwK.1 j)

private lemma mem_type_of_le {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (k : Fin 11)
    (g : CubeSymm) (S : Finset (Fin 18))
    (hS : ∀ j : Fin 18, j ∉ S → g.actStepSpace (fccTypeExample k) j ≤ 0)
    (hwS : ∀ j ∈ S, g.actStepSpace (fccTypeExample k) j ≤ w j) : w ∈ fccTypeSet k := by
  rw [← eq_of_le_act hw k g S hS hwS]; exact mem_fccTypeSet_iff.mpr ⟨g, rfl⟩

private lemma dz_of_u {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) {i : Fin 6}
    (hi : 1 ≤ w (Fin.castAdd 12 i)) {j : Fin 12} {c : Fin 3}
    (hs : 0 < fccUnitStep i c * fccDiagStep j c := by decide) : w (Fin.natAdd 6 j) = 0 := by
  have := nn hw (Fin.natAdd 6 j); by_contra hne
  exact notMem_fccMinimalHilbertBasis_of_same_sign_unit_diag ⟨i, j, c, hi, by omega, hs⟩ hw

/-! ### Section 5.2: Completeness & Exactness MIP System -/

/-- Linear constraints for the FCC step-space bounds: step-space membership (`Ax = 0`, `0 ≤ x`),
non-zero step sum `1 ≤ ∑ j, x j`, and the six `≤ 2` positive and negative row-sum bounds. -/
def SatisfiesSection52Bounds (x : Fin 18 → ℤ) : Prop :=
  x ∈ fccStepSpace ∧ 1 ≤ ∑ j : Fin 18, x j ∧
  2 * x 0 + x 6 + x 7 + x 10 + x 11 ≤ 2 ∧ 2 * x 3 + x 8 + x 9 + x 12 + x 13 ≤ 2 ∧
  2 * x 1 + x 6 + x 8 + x 14 + x 15 ≤ 2 ∧ 2 * x 4 + x 7 + x 9 + x 16 + x 17 ≤ 2 ∧
  2 * x 2 + x 10 + x 12 + x 14 + x 16 ≤ 2 ∧ 2 * x 5 + x 11 + x 13 + x 15 + x 17 ≤ 2

lemma satisfiesSection52Bounds_def :
    SatisfiesSection52Bounds = fun x ↦ x ∈ fccStepSpace ∧ 1 ≤ ∑ j : Fin 18, x j ∧
      2 * x 0 + x 6 + x 7 + x 10 + x 11 ≤ 2 ∧ 2 * x 3 + x 8 + x 9 + x 12 + x 13 ≤ 2 ∧
      2 * x 1 + x 6 + x 8 + x 14 + x 15 ≤ 2 ∧ 2 * x 4 + x 7 + x 9 + x 16 + x 17 ≤ 2 ∧
      2 * x 2 + x 10 + x 12 + x 14 + x 16 ≤ 2 ∧ 2 * x 5 + x 11 + x 13 + x 15 + x 17 ≤ 2 := by
  rfl

@[simp]
theorem satisfiesSection52Bounds_iff {x : Fin 18 → ℤ} :
    SatisfiesSection52Bounds x ↔ x ∈ fccStepSpace ∧ 1 ≤ ∑ j : Fin 18, x j ∧
      2 * x 0 + x 6 + x 7 + x 10 + x 11 ≤ 2 ∧ 2 * x 3 + x 8 + x 9 + x 12 + x 13 ≤ 2 ∧
      2 * x 1 + x 6 + x 8 + x 14 + x 15 ≤ 2 ∧ 2 * x 4 + x 7 + x 9 + x 16 + x 17 ≤ 2 ∧
      2 * x 2 + x 10 + x 12 + x 14 + x 16 ≤ 2 ∧ 2 * x 5 + x 11 + x 13 + x 15 + x 17 ≤ 2 := by
  rfl

private def rowHalfSum (x : Fin 18 → ℤ) (i : Fin 6) : ℤ :=
  2 * x (Fin.castAdd 12 i) + ∑ j ∈ Finset.univ.filter
    (fun j : Fin 12 ↦ 0 < dotProduct (fccUnitStep i) (fccDiagStep j)), x (Fin.natAdd 6 j)

private lemma rowHalfSum_eq_of (x : Fin 18 → ℤ) (i : Fin 6) (a b c d : Fin 12)
    (hf : Finset.univ.filter (fun j : Fin 12 ↦ 0 < dotProduct (fccUnitStep i) (fccDiagStep j)) =
      {a, b, c, d} := by decide)
    (hab : a ∉ ({b, c, d} : Finset (Fin 12)) := by decide)
    (hbc : b ∉ ({c, d} : Finset (Fin 12)) := by decide) (hcd : c ≠ d := by decide) :
    rowHalfSum x i = 2 * x (Fin.castAdd 12 i) + x (Fin.natAdd 6 a) +
      x (Fin.natAdd 6 b) + x (Fin.natAdd 6 c) + x (Fin.natAdd 6 d) := by
  rw [rowHalfSum, hf, sum_four_natAdd x hab hbc hcd]; ring

private lemma rowHalfSum_eq (x : Fin 18 → ℤ) :
    (rowHalfSum x 0 = 2 * x 0 + x 6 + x 7 + x 10 + x 11) ∧
    (rowHalfSum x 3 = 2 * x 3 + x 8 + x 9 + x 12 + x 13) ∧
    (rowHalfSum x 1 = 2 * x 1 + x 6 + x 8 + x 14 + x 15) ∧
    (rowHalfSum x 4 = 2 * x 4 + x 7 + x 9 + x 16 + x 17) ∧
    (rowHalfSum x 2 = 2 * x 2 + x 10 + x 12 + x 14 + x 16) ∧
    (rowHalfSum x 5 = 2 * x 5 + x 11 + x 13 + x 15 + x 17) :=
  ⟨rowHalfSum_eq_of x 0 0 1 4 5, rowHalfSum_eq_of x 3 2 3 6 7, rowHalfSum_eq_of x 1 0 2 8 9,
   rowHalfSum_eq_of x 4 1 3 10 11, rowHalfSum_eq_of x 2 4 6 8 10, rowHalfSum_eq_of x 5 5 7 9 11⟩

private lemma rowHalfSum_actStepSpace (g : CubeSymm) (x : Fin 18 → ℤ) (i : Fin 6) :
    rowHalfSum (g.actStepSpace x) (g.unitPerm i) = rowHalfSum x i := by
  have h1 : g.actStepSpace x (Fin.castAdd 12 (g.unitPerm i)) = x (Fin.castAdd 12 i) := by
    rw [CubeSymm.actStepSpace_apply, show g.stepPerm.symm (Fin.castAdd 12 (g.unitPerm i)) =
      Fin.castAdd 12 i from g.stepPerm.injective (by
        rw [Equiv.apply_symm_apply, CubeSymm.stepPerm_castAdd_eq])]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 12 ↦
        0 < dotProduct (fccUnitStep (g.unitPerm i)) (fccDiagStep j)),
      g.actStepSpace x (Fin.natAdd 6 j) = ∑ j ∈ Finset.univ.filter (fun j : Fin 12 ↦
        0 < dotProduct (fccUnitStep i) (fccDiagStep j)), x (Fin.natAdd 6 j) := by
    refine Finset.sum_bij (fun j _ ↦ g.diagPerm.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ g.diagPerm.symm.injective h)
      (fun k hk ↦ ⟨g.diagPerm k, ?_, Equiv.symm_apply_apply _ _⟩) fun j _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hdp :=
        CubeSymm.dotProduct_actGrid g (fccUnitStep i) (fccDiagStep (g.diagPerm.symm j))
      rw [← CubeSymm.fccUnitStep_unitPerm, ← CubeSymm.fccDiagStep_diagPerm,
        Equiv.apply_symm_apply] at hdp; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [CubeSymm.fccUnitStep_unitPerm, CubeSymm.fccDiagStep_diagPerm,
        CubeSymm.dotProduct_actGrid]
    · rw [CubeSymm.actStepSpace_apply, show g.stepPerm.symm (Fin.natAdd 6 j) =
        Fin.natAdd 6 (g.diagPerm.symm j) from g.stepPerm.injective (by
          rw [Equiv.apply_symm_apply, CubeSymm.stepPerm_natAdd_eq, Equiv.apply_symm_apply])]
  simp only [rowHalfSum, h1, h2]

private lemma forall_rowHalfSum_le_two_iff (x : Fin 18 → ℤ) :
    (∀ i : Fin 6, rowHalfSum x i ≤ 2) ↔
      2 * x 0 + x 6 + x 7 + x 10 + x 11 ≤ 2 ∧ 2 * x 3 + x 8 + x 9 + x 12 + x 13 ≤ 2 ∧
      2 * x 1 + x 6 + x 8 + x 14 + x 15 ≤ 2 ∧ 2 * x 4 + x 7 + x 9 + x 16 + x 17 ≤ 2 ∧
      2 * x 2 + x 10 + x 12 + x 14 + x 16 ≤ 2 ∧ 2 * x 5 + x 11 + x 13 + x 15 + x 17 ≤ 2 := by
  obtain ⟨h0, h3, h1, h4, h2, h5⟩ := rowHalfSum_eq x
  rw [← h0, ← h3, ← h1, ← h4, ← h2, ← h5]
  exact ⟨fun h ↦ ⟨h 0, h 3, h 1, h 4, h 2, h 5⟩,
    fun ⟨_, _, _, _, _, _⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Octahedral invariance of `SatisfiesSection52Bounds`. -/
theorem actStepSpace_satisfiesSection52Bounds_iff (g : CubeSymm) (x : Fin 18 → ℤ) :
    SatisfiesSection52Bounds (g.actStepSpace x) ↔ SatisfiesSection52Bounds x := by
  simp only [satisfiesSection52Bounds_iff, actStepSpace_mem_fccStepSpace_iff,
    g.sum_actStepSpace, ← forall_rowHalfSum_le_two_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i ↦ by rw [← rowHalfSum_actStepSpace g x i]; exact h (g.unitPerm i),
     fun h i ↦ by rw [← Equiv.apply_symm_apply g.unitPerm i, rowHalfSum_actStepSpace]; exact h _⟩

/-- Every minimal Hilbert basis element satisfies `SatisfiesSection52Bounds`. -/
theorem satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis {w : Fin 18 → ℤ}
    (hw : w ∈ fccMinimalHilbertBasis) : SatisfiesSection52Bounds w := by
  obtain ⟨hw0, hwK, _⟩ := mem_fccMinimalHilbertBasis_iff.mp hw
  have hrow0 : ∀ {v : Fin 18 → ℤ}, v ∈ fccMinimalHilbertBasis → rowHalfSum v 0 ≤ 2 := by
    intro v hv; rw [(rowHalfSum_eq v).1]; have := nn hv 0
    have hv0_le : v 0 ≤ 1 := by
      by_contra! hgt; exact notMem_fccMinimalHilbertBasis_of_two_le_unitStep ⟨0, hgt⟩ hv
    by_cases hv0 : v 0 = 0
    · have hsum : v 6 + v 7 + v 10 + v 11 ≤ 2 := by
        by_contra! hge
        refine notMem_fccMinimalHilbertBasis_of_three_le_same_sign_diag_sum
          ⟨0, 1, Or.inl rfl, ?_⟩ hv
        rw [show Finset.univ.filter (fun j : Fin 12 ↦ 0 < (1 : ℤ) * fccDiagStep j 0) =
          {0, 1, 4, 5} by decide, sum_four_natAdd v (by decide) (by decide) (by decide)]
        change 3 ≤ v 6 + v 7 + v 10 + v 11; omega
      omega
    · have h1 : 1 ≤ v (Fin.castAdd 12 0) := by change 1 ≤ v 0; omega
      have h6z := dz_of_u hv h1 (c := 0) (j := 0)
      have h7z := dz_of_u hv h1 (c := 0) (j := 1)
      have h10z := dz_of_u hv h1 (c := 0) (j := 4)
      have h11z := dz_of_u hv h1 (c := 0) (j := 5)
      change v 6 = 0 at h6z; change v 7 = 0 at h7z
      change v 10 = 0 at h10z; change v 11 = 0 at h11z
      omega
  have hsum : 1 ≤ ∑ j : Fin 18, w j := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 18, 0 < w j := by
      by_contra! hle; exact hw0 (funext fun j ↦ le_antisymm (hle j) (hwK.1 j))
    have := Finset.single_le_sum (f := w) (fun k _ ↦ hwK.1 k) (Finset.mem_univ j); omega
  rw [satisfiesSection52Bounds_iff, ← forall_rowHalfSum_le_two_iff]
  refine ⟨hwK, hsum, fun i ↦ ?_⟩
  obtain ⟨g, hg⟩ := CubeSymm.exists_unitPerm_zero i
  rw [← hg, ← show g.actStepSpace (g⁻¹.actStepSpace w) = w by simp [← CubeSymm.mul_actStepSpace],
    rowHalfSum_actStepSpace]
  exact hrow0 (act_hb g⁻¹ hw)

/-- Combined support indicator vector `(x₁, …, x₆, y₇, …, y₁₈)` for Type-179 inequalities. -/
def stepIndicator (x : Fin 18 → ℤ) (y : Fin 12 → ℤ) (j : Fin 18) : ℤ :=
  if h : j.1 < 6 then x j else y ⟨j.1 - 6, by omega⟩

lemma stepIndicator_def :
    stepIndicator = fun x y j ↦ if h : j.1 < 6 then x j else y ⟨j.1 - 6, by omega⟩ := by rfl

@[simp] lemma stepIndicator_castAdd (x : Fin 18 → ℤ) (y : Fin 12 → ℤ) (i : Fin 6) :
    stepIndicator x y (Fin.castAdd 12 i) = x (Fin.castAdd 12 i) := by simp [stepIndicator, i.isLt]

@[simp] lemma stepIndicator_natAdd (x : Fin 18 → ℤ) (y : Fin 12 → ℤ) (j : Fin 12) :
    stepIndicator x y (Fin.natAdd 6 j) = y j := by simp [stepIndicator]

/-- Binary indicator linking constraints for `y : Fin 12 → ℤ` (`0 ≤ y j ≤ 1` and
`y j ≤ x (Fin.natAdd 6 j) ≤ M * y j`). -/
def SatisfiesIndicatorLinking (M : ℤ) (x : Fin 18 → ℤ) (y : Fin 12 → ℤ) : Prop :=
  (∀ j : Fin 12, 0 ≤ y j ∧ y j ≤ 1) ∧
  (∀ j : Fin 12, y j ≤ x (Fin.natAdd 6 j) ∧ x (Fin.natAdd 6 j) ≤ M * y j)

lemma satisfiesIndicatorLinking_def :
    SatisfiesIndicatorLinking = fun M x y ↦ (∀ j : Fin 12, 0 ≤ y j ∧ y j ≤ 1) ∧
      (∀ j : Fin 12, y j ≤ x (Fin.natAdd 6 j) ∧ x (Fin.natAdd 6 j) ≤ M * y j) := by rfl

@[simp] theorem satisfiesIndicatorLinking_iff {M : ℤ} {x : Fin 18 → ℤ} {y : Fin 12 → ℤ} :
    SatisfiesIndicatorLinking M x y ↔ (∀ j : Fin 12, 0 ≤ y j ∧ y j ≤ 1) ∧
      (∀ j : Fin 12, y j ≤ x (Fin.natAdd 6 j) ∧ x (Fin.natAdd 6 j) ≤ M * y j) := by rfl

/-- Type-179 support-exclusion inequalities: for every `v ∈ fccType179Set`, the sum
of `stepIndicator x y` over `posSupport v` is strictly less than `(posSupport v).card`. -/
def SatisfiesType179Inequalities (x : Fin 18 → ℤ) (y : Fin 12 → ℤ) : Prop :=
  ∀ v ∈ fccType179Set, ∑ j ∈ posSupport v, stepIndicator x y j < ((posSupport v).card : ℤ)

lemma satisfiesType179Inequalities_def :
    SatisfiesType179Inequalities = fun x y ↦ ∀ v ∈ fccType179Set,
      ∑ j ∈ posSupport v, stepIndicator x y j < ((posSupport v).card : ℤ) := by rfl

@[simp] theorem satisfiesType179Inequalities_iff {x : Fin 18 → ℤ} {y : Fin 12 → ℤ} :
    SatisfiesType179Inequalities x y ↔ ∀ v ∈ fccType179Set,
      ∑ j ∈ posSupport v, stepIndicator x y j < ((posSupport v).card : ℤ) := by rfl

private lemma row_bounds {a b c d e : ℤ} (h : 2 * a + b + c + d + e ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a ≤ 1 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 ∧ e ≤ 2 := by omega

private lemma bounds_coord_le {x : Fin 18 → ℤ} (hB : SatisfiesSection52Bounds x) :
    (∀ j : Fin 18, 0 ≤ x j) ∧
    (∀ i : Fin 6, x (Fin.castAdd 12 i) ≤ 1) ∧ (∀ j : Fin 12, x (Fin.natAdd 6 j) ≤ 2) := by
  rcases satisfiesSection52Bounds_iff.mp hB with ⟨hxK, _, h0, h3, h1, h4, h2, h5⟩
  have hn := hxK.1
  obtain ⟨u0, d6, d7, d10, d11⟩ := row_bounds h0 (hn 0) (hn 6) (hn 7) (hn 10) (hn 11)
  obtain ⟨u3, d8, d9, d12, d13⟩ := row_bounds h3 (hn 3) (hn 8) (hn 9) (hn 12) (hn 13)
  obtain ⟨u1, _, _, d14, d15⟩ := row_bounds h1 (hn 1) (hn 6) (hn 8) (hn 14) (hn 15)
  obtain ⟨u4, _, _, d16, d17⟩ := row_bounds h4 (hn 4) (hn 7) (hn 9) (hn 16) (hn 17)
  obtain ⟨u2, _⟩ := row_bounds h2 (hn 2) (hn 10) (hn 12) (hn 14) (hn 16)
  obtain ⟨u5, _⟩ := row_bounds h5 (hn 5) (hn 11) (hn 13) (hn 15) (hn 17)
  refine ⟨hn, fun i ↦ by fin_cases i <;> assumption, fun j ↦ by fin_cases j <;> assumption⟩

/-- Every minimal Hilbert basis element satisfies `SatisfiesIndicatorLinking 2` with its support
indicator `y j = if 0 < w (Fin.natAdd 6 j) then 1 else 0`. -/
theorem satisfiesIndicatorLinking_of_mem_fccMinimalHilbertBasis {w : Fin 18 → ℤ}
    (hw : w ∈ fccMinimalHilbertBasis) :
    SatisfiesIndicatorLinking 2 w (fun j ↦ if 0 < w (Fin.natAdd 6 j) then 1 else 0) := by
  obtain ⟨hnn, _, hle2⟩ :=
    bounds_coord_le (satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis hw)
  refine ⟨fun j ↦ by dsimp only; split_ifs <;> omega, fun j ↦ ?_⟩
  have := hnn (Fin.natAdd 6 j); have := hle2 j; dsimp only; split_ifs <;> omega

/-- Every minimal Hilbert basis element outside `fccType179Set` satisfies all Type-179
support-exclusion inequalities with `y j = if 0 < w (Fin.natAdd 6 j) then 1 else 0`. -/
theorem satisfiesType179Inequalities_of_mem_fccMinimalHilbertBasis {w : Fin 18 → ℤ}
    (hw : w ∈ fccMinimalHilbertBasis) (hnot : w ∉ fccType179Set) :
    SatisfiesType179Inequalities w (fun j ↦ if 0 < w (Fin.natAdd 6 j) then 1 else 0) := by
  let y : Fin 12 → ℤ := fun j ↦ if 0 < w (Fin.natAdd 6 j) then 1 else 0
  obtain ⟨_, hle1, _⟩ := bounds_coord_le (satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis hw)
  have hle_one : ∀ j : Fin 18, stepIndicator w y j ≤ 1 := fun j ↦ by
    by_cases hj : j.1 < 6
    · have h1 := hle1 ⟨j.1, hj⟩; rw [show Fin.castAdd 12 ⟨j.1, hj⟩ = j from Fin.ext rfl] at h1
      simp only [stepIndicator, hj, ↓reduceDIte]; exact h1
    · simp only [stepIndicator, hj, ↓reduceDIte, y]; split_ifs <;> omega
  intro v hv; by_contra! hge
  change ((posSupport v).card : ℤ) ≤ ∑ j ∈ posSupport v, stepIndicator w y j at hge
  have hsupp : posSupport v ⊆ posSupport w := fun j hj ↦ by
    have h1 : stepIndicator w y j = 1 := by_contra fun hne ↦ by
      have hlt := Finset.sum_lt_sum (fun k _ ↦ hle_one k) ⟨j, hj, lt_of_le_of_ne (hle_one j) hne⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
      exact absurd hlt (not_lt_of_ge hge)
    rw [mem_posSupport_iff]; by_cases hj6 : j.1 < 6
    · simp only [stepIndicator, hj6, ↓reduceDIte] at h1; omega
    · simp only [stepIndicator, hj6, ↓reduceDIte, y] at h1; split_ifs at h1 with hpos
      · rwa [show Fin.natAdd 6 ⟨j.1 - 6, by omega⟩ = j from Fin.ext (by simp; omega)] at hpos
      · omega
  exact notMem_fccMinimalHilbertBasis_of_type179_support_subset hv
    (fun heq ↦ hnot (by rw [heq]; exact hv)) hsupp hw

private lemma kill179_mip {M : ℤ} {x : Fin 18 → ℤ} {y : Fin 12 → ℤ}
    (hB : SatisfiesSection52Bounds x) (hL : SatisfiesIndicatorLinking M x y)
    (hT : SatisfiesType179Inequalities x y) (k : Fin 11) (g : CubeSymm) (S : Finset (Fin 18))
    (hxS : ∀ j ∈ S, 1 ≤ x j) (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ S := by decide) : False := by
  obtain ⟨_, hle1, _⟩ := bounds_coord_le hB; let v := g.actStepSpace (fccTypeExample k)
  have h1 : ∀ j ∈ posSupport v, stepIndicator x y j = 1 := fun j hj ↦ by
    have hx1 := hxS j (hS hj); by_cases hj6 : j.1 < 6
    · have hle := hle1 ⟨j.1, hj6⟩; rw [show Fin.castAdd 12 ⟨j.1, hj6⟩ = j from Fin.ext rfl] at hle
      simp only [stepIndicator, hj6, ↓reduceDIte]; omega
    · let j' : Fin 12 := ⟨j.1 - 6, by omega⟩; have hyb := hL.1 j'; have hyl := hL.2 j'
      rw [show Fin.natAdd 6 j' = j from Fin.ext (by dsimp [j']; omega)] at hyl
      have hy1 : y j' = 1 := by_contra fun _ ↦ by
        have hy0 : y j' = 0 := (by omega); rw [hy0, mul_zero] at hyl; omega
      simp only [stepIndicator, hj6, ↓reduceDIte]; exact hy1
  have hsum : ∑ j ∈ posSupport v, stepIndicator x y j = ((posSupport v).card : ℤ) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact absurd (hsum ▸ hT v (mem179_wit k hk g)) (lt_irrefl _)

/-! ### Type 8, 10, 11 Support Uniqueness and Larger-Support Infeasibility -/

private lemma z4_row_u {a b c d e : ℤ} (ha : a = 1) (h : 2 * a + b + c + d + e ≤ 2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by omega

private lemma z4_row_d {a b c d e : ℤ} (hb : b = 2) (h : 2 * a + b + c + d + e ≤ 2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by omega

private lemma hz_of_supp {x v : Fin 18 → ℤ} (hxK : x ∈ fccStepSpace)
    (hsupp : posSupport x ⊆ posSupport v) (S : Finset (Fin 18))
    (hSv : posSupport v ⊆ S := by decide) : ∀ j, j ∉ S → x j = 0 := fun j hj ↦
  le_antisymm (not_lt.mp fun hp ↦ hj (hSv (hsupp (mem_posSupport_iff.mpr hp)))) (hxK.1 j)

private lemma ne0_4 {x : Fin 18 → ℤ} {a b c d : Fin 18}
    (hz : ∀ j, j ∉ ({a, b, c, d} : Finset (Fin 18)) → x j = 0)
    (hx0 : x ≠ 0) (ha : x a = 0 → x b = 0 ∧ x c = 0 ∧ x d = 0) : x a ≠ 0 := fun ha0 ↦
  have ⟨_, _, _⟩ := ha ha0
  hx0 (funext fun j ↦ if hj : j ∈ ({a, b, c, d} : Finset (Fin 18)) then
    by rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d) with
      rfl | rfl | rfl | rfl <;> assumption else hz j hj)

private lemma eq_of_supp4 {x v : Fin 18 → ℤ} {a b c d : Fin 18}
    (hz : ∀ j, j ∉ ({a, b, c, d} : Finset (Fin 18)) → x j = 0)
    {va vb vc vd : ℤ} (ha : x a = va) (hb : x b = vb) (hc : x c = vc) (hd : x d = vd)
    (hva : v a = va := by decide) (hvb : v b = vb := by decide) (hvc : v c = vc := by decide)
    (hvd : v d = vd := by decide)
    (hv : ∀ j, j ∉ ({a, b, c, d} : Finset (Fin 18)) → v j = 0 := by decide) : x = v := by
  ext j; by_cases hj : j ∈ ({a, b, c, d} : Finset (Fin 18))
  · rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d) with rfl | rfl | rfl | rfl <;>
      first | exact ha.trans hva.symm | exact hb.trans hvb.symm | exact hc.trans hvc.symm |
        exact hd.trans hvd.symm
  · rw [hz j hj, hv j hj]

private lemma orbit_unique_of_rep_unique {k : Fin 11}
    (hrep : ∀ {x : Fin 18 → ℤ}, x ∈ fccStepSpace → x ≠ 0 → (∀ j, x j ≤ 2) →
      posSupport x ⊆ posSupport (fccTypeExample k) → x = fccTypeExample k)
    {v x : Fin 18 → ℤ} (hv : v ∈ fccTypeSet k) (hxK : x ∈ fccStepSpace) (hx0 : x ≠ 0)
    (hx2 : ∀ j, x j ≤ 2) (hsupp : posSupport x ⊆ posSupport v) : x = v := by
  rcases mem_fccTypeSet_iff.mp hv with ⟨g, rfl⟩
  have hsupp' : posSupport (g⁻¹.actStepSpace x) ⊆ posSupport (fccTypeExample k) := fun j hj ↦ by
    rw [mem_posSupport_iff] at hj ⊢
    have hidx : g⁻¹.stepPerm.symm j = g.stepPerm j := by
      rw [CubeSymm.inv_stepPerm, Equiv.Perm.inv_def, Equiv.symm_symm]
    have hxj : 0 < x (g.stepPerm j) := by rwa [CubeSymm.actStepSpace_apply, hidx] at hj
    simpa [CubeSymm.actStepSpace_apply] using
      mem_posSupport_iff.mp (hsupp (mem_posSupport_iff.mpr hxj))
  have hx' := hrep ((actStepSpace_mem_fccStepSpace_iff g⁻¹ x).mpr hxK)
    ((g⁻¹.actStepSpace_eq_zero_iff x).not.mpr hx0) (fun j ↦ hx2 (g⁻¹.stepPerm.symm j)) hsupp'
  calc x = g.actStepSpace (g⁻¹.actStepSpace x) := by
        simp only [← CubeSymm.mul_actStepSpace, mul_inv_cancel, CubeSymm.one_actStepSpace]
    _ = g.actStepSpace (fccTypeExample k) := by rw [hx']

/-- Uniqueness of `fccType8Example` (`a_4 + a_5 + 2d_1`) on its support among bounded step-space
solutions. -/
theorem eq_fccType8Example_of_support_subset {x : Fin 18 → ℤ} (hxK : x ∈ fccStepSpace)
    (hx0 : x ≠ 0) (hx2 : ∀ j, x j ≤ 2) (hsupp : posSupport x ⊆ posSupport fccType8Example) :
    x = fccType8Example := by
  have hz := hz_of_supp hxK hsupp {3, 4, 6, 6}
  let z (j : Fin 18) (hj : j ∉ ({3, 4, 6, 6} : Finset (Fin 18)) := by decide) : x j = 0 := hz j hj
  obtain ⟨hr0, hr1, _⟩ := stepSpace_rows hxK
  rw [z 0, z 7, z 8, z 9, z 10, z 11, z 12, z 13] at hr0
  rw [z 1, z 7, z 8, z 9, z 14, z 15, z 16, z 17] at hr1
  have := sn hxK 3; have := sn hxK 4; have := sn hxK 6; have := hx2 6
  have h3_ne : x 3 ≠ 0 := ne0_4 hz hx0 fun _ ↦ ⟨by omega, by omega, by omega⟩
  exact eq_of_supp4 hz (by omega : x 3 = 1) (by omega : x 4 = 1)
    (by omega : x 6 = 2) (by omega : x 6 = 2)

/-- Orbit uniqueness for `fccType8Set`: any bounded nonzero step-space solution supported in the
support of `v ∈ fccType8Set` equals `v`. -/
theorem eq_of_mem_fccType8Set_of_support_subset {v x : Fin 18 → ℤ} (hv : v ∈ fccType8Set)
    (hxK : x ∈ fccStepSpace) (hx0 : x ≠ 0) (hx2 : ∀ j, x j ≤ 2)
    (hsupp : posSupport x ⊆ posSupport v) : x = v :=
  orbit_unique_of_rep_unique (k := 7) eq_fccType8Example_of_support_subset
    (fccType8Set_def ▸ hv) hxK hx0 hx2 hsupp

/-- Uniqueness of `fccType10Example` (`a_1 + 2d_3 + d_{11} + d_{12}`) on its support among bounded
step-space solutions. -/
theorem eq_fccType10Example_of_support_subset {x : Fin 18 → ℤ} (hxK : x ∈ fccStepSpace)
    (hx0 : x ≠ 0) (hx2 : ∀ j, x j ≤ 2) (hsupp : posSupport x ⊆ posSupport fccType10Example) :
    x = fccType10Example := by
  have hz := hz_of_supp hxK hsupp {0, 8, 16, 17}
  let z (j : Fin 18) (hj : j ∉ ({0, 8, 16, 17} : Finset (Fin 18)) := by decide) : x j = 0 :=
    hz j hj
  obtain ⟨hr0, hr1, hr2⟩ := stepSpace_rows hxK
  rw [z 3, z 6, z 7, z 9, z 10, z 11, z 12, z 13] at hr0
  rw [z 1, z 4, z 6, z 7, z 9, z 14, z 15] at hr1
  rw [z 2, z 5, z 10, z 11, z 12, z 13, z 14, z 15] at hr2
  obtain ⟨_, _, _, _⟩ := sn4 hxK 0 8 16 17; have := hx2 8
  have h0_ne : x 0 ≠ 0 := ne0_4 hz hx0 fun _ ↦ ⟨by omega, by omega, by omega⟩
  exact eq_of_supp4 hz (by omega : x 0 = 1) (by omega : x 8 = 2)
    (by omega : x 16 = 1) (by omega : x 17 = 1)

/-- Orbit uniqueness for `fccType10Set`. -/
theorem eq_of_mem_fccType10Set_of_support_subset {v x : Fin 18 → ℤ} (hv : v ∈ fccType10Set)
    (hxK : x ∈ fccStepSpace) (hx0 : x ≠ 0) (hx2 : ∀ j, x j ≤ 2)
    (hsupp : posSupport x ⊆ posSupport v) : x = v :=
  orbit_unique_of_rep_unique (k := 9) eq_fccType10Example_of_support_subset
    (fccType10Set_def ▸ hv) hxK hx0 hx2 hsupp

/-- Uniqueness of `fccType11Example` (`a_1 + a_2 + 2d_7 + 2d_{12}`) on its support among bounded
step-space solutions. -/
theorem eq_fccType11Example_of_support_subset {x : Fin 18 → ℤ} (hxK : x ∈ fccStepSpace)
    (hx0 : x ≠ 0) (hx2 : ∀ j, x j ≤ 2) (hsupp : posSupport x ⊆ posSupport fccType11Example) :
    x = fccType11Example := by
  have hz := hz_of_supp hxK hsupp {0, 1, 12, 17}
  let z (j : Fin 18) (hj : j ∉ ({0, 1, 12, 17} : Finset (Fin 18)) := by decide) : x j = 0 :=
    hz j hj
  obtain ⟨hr0, hr1, hr2⟩ := stepSpace_rows hxK
  rw [z 3, z 6, z 7, z 8, z 9, z 10, z 11, z 13] at hr0
  rw [z 4, z 6, z 7, z 8, z 9, z 14, z 15, z 16] at hr1
  rw [z 2, z 5, z 10, z 11, z 13, z 14, z 15, z 16] at hr2
  obtain ⟨_, _, _, _⟩ := sn4 hxK 0 1 12 17; have := hx2 12
  have h0_ne : x 0 ≠ 0 := ne0_4 hz hx0 fun _ ↦ ⟨by omega, by omega, by omega⟩
  exact eq_of_supp4 hz (by omega : x 0 = 1) (by omega : x 1 = 1)
    (by omega : x 12 = 2) (by omega : x 17 = 2)

/-- Orbit uniqueness for `fccType11Set`. -/
theorem eq_of_mem_fccType11Set_of_support_subset {v x : Fin 18 → ℤ} (hv : v ∈ fccType11Set)
    (hxK : x ∈ fccStepSpace) (hx0 : x ≠ 0) (hx2 : ∀ j, x j ≤ 2)
    (hsupp : posSupport x ⊆ posSupport v) : x = v :=
  orbit_unique_of_rep_unique (k := 10) eq_fccType11Example_of_support_subset
    (fccType11Set_def ▸ hv) hxK hx0 hx2 hsupp

/-- Type 8 larger-support infeasibility: adding `x 3 = 1, x 4 = 1, x 6 = 1` to
`SatisfiesSection52Bounds`, `SatisfiesIndicatorLinking`, and `SatisfiesType179Inequalities` is
infeasible. -/
theorem not_feasible_type8_e508 {M : ℤ} {x : Fin 18 → ℤ} {y : Fin 12 → ℤ}
    (hB : SatisfiesSection52Bounds x) (hL : SatisfiesIndicatorLinking M x y)
    (hT : SatisfiesType179Inequalities x y) (hx3 : x 3 = 1) (hx4 : x 4 = 1) (hx6 : x 6 = 1) :
    False := by
  rcases satisfiesSection52Bounds_iff.mp hB with ⟨hxK, _, _, h3b, _, h4b, _, _⟩
  obtain ⟨hr0, hr1, hr2⟩ := stepSpace_rows hxK
  obtain ⟨h8, h9, h12, h13⟩ := z4_row_u hx3 h3b (sn hxK 8) (sn hxK 9) (sn hxK 12) (sn hxK 13)
  obtain ⟨h7, _, h16, h17⟩ := z4_row_u hx4 h4b (sn hxK 7) (sn hxK 9) (sn hxK 16) (sn hxK 17)
  rw [hx3, hx6, h7, h8, h9, h12, h13] at hr0; rw [hx4, hx6, h7, h8, h9, h16, h17] at hr1
  rw [h12, h13, h16, h17] at hr2
  obtain ⟨_, _, _, _⟩ := sn4 hxK 0 1 2 5; obtain ⟨_, _, _, _⟩ := sn4 hxK 10 11 14 15
  have h0 : x 0 = 0 := (by omega); have h1 : x 1 = 0 := (by omega)
  rw [h0] at hr0; rw [h1] at hr1
  by_cases h10 : x 10 = 1 <;> by_cases h14 : x 14 = 1
  · exact kill179_mip hB hL hT 8 g111 {3, 4, 5, 6, 10, 14}
      (pos6 3 4 5 6 10 14 hx3.ge hx4.ge (by omega) hx6.ge h10.ge h14.ge)
  · exact kill179_mip hB hL hT 6 1 {3, 4, 6, 10, 15}
      (pos5 3 4 6 10 15 hx3.ge hx4.ge hx6.ge h10.ge (by omega))
  · exact kill179_mip hB hL hT 6 gz {3, 4, 6, 11, 14}
      (pos5 3 4 6 11 14 hx3.ge hx4.ge hx6.ge (by omega) h14.ge)
  · exact kill179_mip hB hL hT 8 g110 {2, 3, 4, 6, 11, 15}
      (pos6 2 3 4 6 11 15 (by omega) hx3.ge hx4.ge hx6.ge (by omega) (by omega))

/-- Type 10 larger-support infeasibility: adding `x 0 = 1, x 8 = 1, 1 ≤ x 16, 1 ≤ x 17` to
`SatisfiesSection52Bounds`, `SatisfiesIndicatorLinking`, and `SatisfiesType179Inequalities` is
infeasible. -/
theorem not_feasible_type10_e509 {M : ℤ} {x : Fin 18 → ℤ} {y : Fin 12 → ℤ}
    (hB : SatisfiesSection52Bounds x) (hL : SatisfiesIndicatorLinking M x y)
    (hT : SatisfiesType179Inequalities x y)
    (hx0 : x 0 = 1) (hx8 : x 8 = 1) (hx16 : 1 ≤ x 16) (hx17 : 1 ≤ x 17) : False := by
  rcases satisfiesSection52Bounds_iff.mp hB with ⟨hxK, _, _⟩
  obtain ⟨hr0, _, _⟩ := stepSpace_rows hxK
  obtain ⟨_, _, _, _⟩ := sn4 hxK 3 4 6 7; obtain ⟨_, _, _, _⟩ := sn4 hxK 9 10 11 12
  have := sn hxK 13
  by_cases h12 : 1 ≤ x 12
  · exact kill179_mip hB hL hT 4 ⟨1, ![false, true, true]⟩ {0, 8, 12, 17}
      (pos4 0 8 12 17 hx0.ge hx8.ge h12 hx17)
  · exact kill179_mip hB hL hT 4 gy {0, 8, 13, 16} (pos4 0 8 13 16 hx0.ge hx8.ge (by omega) hx16)

/-- Counterexample to the literal Type-11 feasibility claim without Type-8 exclusion: for every
big-`M` bound `2 ≤ M`, the Type-8 symmetric element `a_1 + a_2 + 2d_4` satisfies
`SatisfiesSection52Bounds`, `SatisfiesIndicatorLinking`, `SatisfiesType179Inequalities`,
`x 0 = 1, x 1 = 1`, `x 12 + x 17 ≤ 3`, and `x 13 + x 16 ≤ 3`. -/
theorem type8_partner_satisfies_literal_type11_constraints {M : ℤ} (hM : 2 ≤ M) :
    let w8 : Fin 18 → ℤ := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
    let y8 : Fin 12 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    w8 ∈ fccType8Set ∧ SatisfiesSection52Bounds w8 ∧ SatisfiesIndicatorLinking M w8 y8 ∧
      SatisfiesType179Inequalities w8 y8 ∧ w8 0 = 1 ∧ w8 1 = 1 ∧
      w8 12 + w8 17 ≤ 3 ∧ w8 13 + w8 16 ≤ 3 := by
  intro w8 y8
  have hw8_mem : w8 ∈ fccType8Set := by
    rw [fccType8Set_def, mem_fccTypeSet_iff]
    exact ⟨g110, by decide⟩
  have hw8_hb : w8 ∈ fccMinimalHilbertBasis :=
    fccTypeSet_subset_fccMinimalHilbertBasis 7 (fccType8Set_def ▸ hw8_mem)
  have hy8 : y8 = fun j ↦ if 0 < w8 (Fin.natAdd 6 j) then 1 else 0 := by
    ext j; fin_cases j <;> decide
  have hlink2 := hy8 ▸ satisfiesIndicatorLinking_of_mem_fccMinimalHilbertBasis hw8_hb
  have hlink : SatisfiesIndicatorLinking M w8 y8 :=
    ⟨hlink2.1, fun j ↦ ⟨(hlink2.2 j).1, by
      have h2 := (hlink2.2 j).2
      have hy01 := hlink2.1 j
      nlinarith⟩⟩
  have hnot : w8 ∉ fccType179Set := fun h ↦ by
    have h9 := le_onesVec_of_mem_fccType179Set h 9
    change w8 9 ≤ onesVec 18 9 at h9; rw [onesVec_apply] at h9; exact absurd h9 (by decide)
  exact ⟨hw8_mem, satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis hw8_hb, hlink,
    hy8 ▸ satisfiesType179Inequalities_of_mem_fccMinimalHilbertBasis hw8_hb hnot,
    by decide, by decide, by decide, by decide⟩

/-- Under `SatisfiesSection52Bounds`, `SatisfiesIndicatorLinking`, `SatisfiesType179Inequalities`,
and `x 0 = 1, x 1 = 1, x 12 + x 17 ≤ 3`, the only feasible solutions are `fccType11TwinExample` and
the Type-8 partner `a_1 + a_2 + 2d_4`. -/
theorem eq_fccType11TwinExample_or_type8_of_type11_single_constraint {M : ℤ}
    {x : Fin 18 → ℤ} {y : Fin 12 → ℤ} (hB : SatisfiesSection52Bounds x)
    (hL : SatisfiesIndicatorLinking M x y) (hT : SatisfiesType179Inequalities x y)
    (hx0 : x 0 = 1) (hx1 : x 1 = 1) (hsum : x 12 + x 17 ≤ 3) :
    x = fccType11TwinExample ∨
      x = ![1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rcases satisfiesSection52Bounds_iff.mp hB with ⟨hxK, _, h0b, _, h1b, _, h2b, h5b⟩
  obtain ⟨hr0, hr1, hr2⟩ := stepSpace_rows hxK
  obtain ⟨h6, h7, h10, h11⟩ := z4_row_u hx0 h0b (sn hxK 6) (sn hxK 7) (sn hxK 10) (sn hxK 11)
  obtain ⟨_, h8, h14, h15⟩ := z4_row_u hx1 h1b (sn hxK 6) (sn hxK 8) (sn hxK 14) (sn hxK 15)
  rw [hx0, h6, h7, h8, h10, h11] at hr0; rw [hx1, h6, h7, h8, h14, h15] at hr1
  rw [h10, h11, h14, h15] at hr2; rw [h10, h14] at h2b; rw [h11, h15] at h5b
  obtain ⟨_, _, _, _⟩ := sn4 hxK 2 3 4 5; obtain ⟨_, _, _, _⟩ := sn4 hxK 12 13 16 17
  have := sn hxK 9
  have hx3 : x 3 = 0 := by_contra fun _ ↦
    kill179_mip hB hL hT 0 1 {0, 3} (pos2 0 3 hx0.ge (by omega))
  have hx4 : x 4 = 0 := by_contra fun _ ↦
    kill179_mip hB hL hT 0 s01 {1, 4} (pos2 1 4 hx1.ge (by omega))
  rw [hx3] at hr0; rw [hx4] at hr1
  have h12_13 : x 12 = 0 ∨ x 13 = 0 := by_contra fun _ ↦
    kill179_mip hB hL hT 2 s12 {0, 12, 13} (pos3 0 12 13 hx0.ge (by omega) (by omega))
  have h16_17 : x 16 = 0 ∨ x 17 = 0 := by_contra fun _ ↦
    kill179_mip hB hL hT 2 ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ![false, false, false]⟩ {1, 16, 17}
      (pos3 1 16 17 hx1.ge (by omega) (by omega))
  have hx25 : ¬ (1 ≤ x 2 ∧ 1 ≤ x 5) := fun ⟨h2, h5⟩ ↦
    kill179_mip hB hL hT 0 s02 {2, 5} (pos2 2 5 h2 h5)
  have hx9_ne1 : x 9 ≠ 1 := fun h9 ↦ by
    rw [h9] at hr0 hr1
    by_cases h12 : x 12 = 1 <;> by_cases h16 : x 16 = 1
    · exact kill179_mip hB hL hT 8 gz {0, 1, 5, 9, 12, 16}
        (pos6 0 1 5 9 12 16 hx0.ge hx1.ge (by omega) h9.ge h12.ge h16.ge)
    · exact kill179_mip hB hL hT 6 g110 {0, 1, 9, 12, 17}
        (pos5 0 1 9 12 17 hx0.ge hx1.ge h9.ge h12.ge (by omega))
    · exact kill179_mip hB hL hT 6 g111 {0, 1, 9, 13, 16}
        (pos5 0 1 9 13 16 hx0.ge hx1.ge h9.ge (by omega) h16.ge)
    · exact kill179_mip hB hL hT 8 1 {0, 1, 2, 9, 13, 17}
        (pos6 0 1 2 9 13 17 hx0.ge hx1.ge (by omega) h9.ge (by omega) (by omega))
  by_cases h9 : x 9 = 0
  · rw [h9] at hr0 hr1
    rcases h12_13 with h12 | h13 <;> rcases h16_17 with h16 | h17 <;> try omega
    rw [h12, h17] at hr2; rw [h12] at h2b; rw [h17] at h5b
    have hz : ∀ j : Fin 18, j ∉ ({0, 1, 13, 16} : Finset (Fin 18)) → x j = 0 := fun j hj ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
        first | exact absurd (by decide) hj | omega
    left; exact eq_of_supp4 hz hx0 hx1 (by omega : x 13 = 2) (by omega : x 16 = 2)
  · have h9_2 : x 9 = 2 := by omega
    rw [h9_2] at hr0 hr1
    have h12 : x 12 = 0 := (by omega); have h13 : x 13 = 0 := (by omega)
    have h16 : x 16 = 0 := (by omega); have h17 : x 17 = 0 := (by omega)
    rw [h12, h13, h16, h17] at hr2
    have hz : ∀ j : Fin 18, j ∉ ({0, 1, 9, 9} : Finset (Fin 18)) → x j = 0 := fun j hj ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
        first | exact absurd (by decide) hj | omega
    right; exact eq_of_supp4 hz hx0 hx1 h9_2 h9_2

/-- Repaired Type-11 single-constraint characterization: excluding the Type-8 support
`x 0 + x 1 + y 3 ≤ 2` leaves `fccType11TwinExample` as the unique solution. -/
theorem eq_fccType11TwinExample_of_type11_single_constraint_and_type8_excl {M : ℤ}
    {x : Fin 18 → ℤ} {y : Fin 12 → ℤ} (hB : SatisfiesSection52Bounds x)
    (hL : SatisfiesIndicatorLinking M x y) (hT : SatisfiesType179Inequalities x y)
    (hx0 : x 0 = 1) (hx1 : x 1 = 1) (hsum : x 12 + x 17 ≤ 3) (h8 : x 0 + x 1 + y 3 ≤ 2) :
    x = fccType11TwinExample := by
  rcases eq_fccType11TwinExample_or_type8_of_type11_single_constraint hB hL hT hx0 hx1 hsum with
    rfl | hw8
  · rfl
  · exfalso; have hyb := hL.1 3; have hyl := hL.2 3; have h9 : x 9 = 2 := by rw [hw8]; decide
    change y 3 ≤ x 9 ∧ x 9 ≤ M * y 3 at hyl
    have hy3 : y 3 = 1 := by_contra fun _ ↦ by
      have hy0 : y 3 = 0 := (by omega); rw [hy0, mul_zero] at hyl; omega
    omega

/-- Repaired Type-11 combined-constraint infeasibility: adding the twin constraint
`x 13 + x 16 ≤ 3` together with Type-8 exclusion `x 0 + x 1 + y 3 ≤ 2` yields `False`. -/
theorem not_feasible_type11_combined_of_type8_excl {M : ℤ} {x : Fin 18 → ℤ} {y : Fin 12 → ℤ}
    (hB : SatisfiesSection52Bounds x) (hL : SatisfiesIndicatorLinking M x y)
    (hT : SatisfiesType179Inequalities x y) (hx0 : x 0 = 1) (hx1 : x 1 = 1)
    (hsum1 : x 12 + x 17 ≤ 3) (hsum2 : x 13 + x 16 ≤ 3) (h8 : x 0 + x 1 + y 3 ≤ 2) :
    False := by
  have htwin := eq_fccType11TwinExample_of_type11_single_constraint_and_type8_excl
    hB hL hT hx0 hx1 hsum1 h8
  rw [htwin] at hsum2; exact absurd hsum2 (by decide)

/-- Larger-support Type-11 infeasibility on the representative support `{0, 1, 12, 17}`: adding
`1 ≤ x 12` and `1 ≤ x 17` directly excludes both `fccType11TwinExample` and `a_1 + a_2 + 2d_4`. -/
theorem not_feasible_type11_larger_support {M : ℤ} {x : Fin 18 → ℤ} {y : Fin 12 → ℤ}
    (hB : SatisfiesSection52Bounds x) (hL : SatisfiesIndicatorLinking M x y)
    (hT : SatisfiesType179Inequalities x y) (hx0 : x 0 = 1) (hx1 : x 1 = 1)
    (hx12 : 1 ≤ x 12) (hx17 : 1 ≤ x 17) (hsum : x 12 + x 17 ≤ 3) : False := by
  rcases eq_fccType11TwinExample_or_type8_of_type11_single_constraint hB hL hT hx0 hx1 hsum with
    rfl | hw8
  · exact absurd hx12 (by decide)
  · rw [hw8] at hx17; exact absurd hx17 (by decide)

/-! ### Completeness of Table 1 (`fccMinimalHilbertBasis = fccTable1Set`) -/

private lemma t1_179 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (k : Fin 11) (g : CubeSymm) (S : Finset (Fin 18)) (hwS : ∀ j ∈ S, 1 ≤ w j)
    (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 := by decide)
    (hS : posSupport (g.actStepSpace (fccTypeExample k)) ⊆ S := by decide) :
    w ∈ fccTable1Set :=
  mem_fccTable1Set_iff.mpr ⟨k, mem_type_of_le hw k g S (fun j hj' ↦ by
    by_contra! hpos; exact hj' (hS (mem_posSupport_iff.mpr hpos))) fun j hj ↦
    (fccTypeExample_le_onesVec hk (g.stepPerm.symm j)).trans (hwS j hj)⟩

private lemma t1_le4 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (k : Fin 11) (g : CubeSymm) (a b c d : Fin 18) (va : ℤ) (ha : va ≤ w a) (vb : ℤ)
    (hb : vb ≤ w b) (vc : ℤ) (hc : vc ≤ w c) (vd : ℤ) (hd : vd ≤ w d)
    (hS : ∀ j : Fin 18, j ∉ ({a, b, c, d} : Finset (Fin 18)) →
      g.actStepSpace (fccTypeExample k) j ≤ 0 := by decide)
    (ha_eq : g.actStepSpace (fccTypeExample k) a = va := by decide)
    (hb_eq : g.actStepSpace (fccTypeExample k) b = vb := by decide)
    (hc_eq : g.actStepSpace (fccTypeExample k) c = vc := by decide)
    (hd_eq : g.actStepSpace (fccTypeExample k) d = vd := by decide) : w ∈ fccTable1Set :=
  mem_fccTable1Set_iff.mpr ⟨k, mem_type_of_le hw k g {a, b, c, d} hS fun j hj ↦ by
    rcases (by simpa using hj : j = a ∨ j = b ∨ j = c ∨ j = d) with
      rfl | rfl | rfl | rfl <;> omega⟩

private lemma hb_b0314 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) :
    (2 * w 0 + w 6 + w 7 + w 10 + w 11 ≤ 2) ∧ (2 * w 3 + w 8 + w 9 + w 12 + w 13 ≤ 2) ∧
    (2 * w 1 + w 6 + w 8 + w 14 + w 15 ≤ 2) ∧ (2 * w 4 + w 7 + w 9 + w 16 + w 17 ≤ 2) := by
  rcases satisfiesSection52Bounds_iff.mp (satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis hw)
    with ⟨_, _, b0, b3, b1, b4, _, _⟩; exact ⟨b0, b3, b1, b4⟩

private lemma le1_4 {w : Fin 18 → ℤ} (hle : w ≤ onesVec 18) (a b c d : Fin 18) :
    w a ≤ 1 ∧ w b ≤ 1 ∧ w c ≤ 1 ∧ w d ≤ 1 :=
  have f (j : Fin 18) : w j ≤ 1 := by
    have h := hle j; change w j ≤ onesVec 18 j at h; rwa [onesVec_apply] at h
  ⟨f a, f b, f c, f d⟩

private lemma t1_d2_sub10 {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : v 6 = 2) (hv3 : v 3 = 1) (hv4 : v 4 = 0) : v ∈ fccTable1Set := by
  obtain ⟨hv0b, _, hv1b, _⟩ := hb_b0314 hv; obtain ⟨vr0, vr1, vr2⟩ := hb_rows hv
  have hv9 := zk2 hv 1 1 6 9 (by rw [hv6]; decide) 6 1 (by rw [hv6]; decide)
  obtain ⟨hv0, hv7, hv10, hv11⟩ := z4_row_d hv6 hv0b (nn hv 0) (nn hv 7) (nn hv 10) (nn hv 11)
  obtain ⟨hv1, hv8, hv14, hv15⟩ := z4_row_d hv6 hv1b (nn hv 1) (nn hv 8) (nn hv 14) (nn hv 15)
  rw [hv0, hv3, hv6, hv7, hv8, hv9, hv10, hv11] at vr0
  rw [hv1, hv4, hv6, hv7, hv8, hv9, hv14, hv15] at vr1; rw [hv10, hv11, hv14, hv15] at vr2
  obtain ⟨_, _, _, _⟩ := nn4 hv 2 5 12 13; have := nn hv 16; have := nn hv 17
  have hv12 : v 12 = 0 := (by omega); have hv13 : v 13 = 0 := (by omega)
  rw [hv12, hv13] at vr2
  by_cases h16 : v 16 = 1
  · exact t1_le4 hv 9 gx 3 6 16 17 1 hv3.ge 2 hv6.ge 1 h16.ge 1 (by omega)
  · by_cases h16_2 : v 16 = 2
    · exact t1_le4 hv 10 ⟨Equiv.swap 1 2, ![true, false, true]⟩ 3 5 6 16
        1 hv3.ge 1 (by omega) 2 hv6.ge 2 h16_2.ge
    · exact t1_le4 hv 10 ⟨Equiv.swap 1 2, ![true, false, false]⟩ 2 3 6 17
        1 (by omega) 1 hv3.ge 2 hv6.ge 2 (by omega)

private lemma t1_d2 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis) (h6 : w 6 = 2) :
    w ∈ fccTable1Set := by
  obtain ⟨h0b, _, h1b, _⟩ := hb_b0314 hw; obtain ⟨hr0, hr1, hr2⟩ := hb_rows hw
  have h9 := zk2 hw 1 1 6 9 (by rw [h6]; decide) 6 1 (by rw [h6]; decide)
  obtain ⟨h0, h7, h10, h11⟩ := z4_row_d h6 h0b (nn hw 0) (nn hw 7) (nn hw 10) (nn hw 11)
  obtain ⟨h1, h8, h14, h15⟩ := z4_row_d h6 h1b (nn hw 1) (nn hw 8) (nn hw 14) (nn hw 15)
  rw [h0, h6, h7, h8, h9, h10, h11] at hr0; rw [h1, h6, h7, h8, h9, h14, h15] at hr1
  rw [h10, h11, h14, h15] at hr2
  obtain ⟨_, _, _, _⟩ := nn4 hw 2 3 4 5; obtain ⟨_, _, _, _⟩ := nn4 hw 12 13 16 17
  by_cases h3 : w 3 = 1 <;> by_cases h4 : w 4 = 1
  · exact t1_le4 hw 7 1 3 4 6 6 1 h3.ge 1 h4.ge 2 h6.ge 2 h6.ge
  · exact t1_d2_sub10 hw h6 h3 (by omega)
  · rw [← actStepSpace_mem_fccTable1Set_iff s01 w]
    exact t1_d2_sub10 (act_hb s01 hw) ((act_eq s01 6 6).trans h6)
      ((act_eq s01 3 4).trans h4) (by rw [act_eq s01 4 3]; omega)
  · exfalso; have h3z : w 3 = 0 := (by omega); have h4z : w 4 = 0 := (by omega)
    rw [h3z] at hr0; rw [h4z] at hr1
    have hnot1217 : ¬ (1 ≤ w 12 ∧ 1 ≤ w 17) := fun ⟨h12, h17⟩ ↦
      kill179 hw 3 1 {6, 12, 17} (pos3 6 12 17 (by omega) h12 h17) 6 1 (by omega)
    have hnot1316 : ¬ (1 ≤ w 13 ∧ 1 ≤ w 16) := fun ⟨h13, h16⟩ ↦
      kill179 hw 3 gz {6, 13, 16} (pos3 6 13 16 (by omega) h13 h16) 6 1 (by omega)
    by_cases h12 : 1 ≤ w 12
    · exact notMem_fccMinimalHilbertBasis_of_two_le_unitStep ⟨5, show (2 : ℤ) ≤ w 5 by omega⟩ hw
    · exact notMem_fccMinimalHilbertBasis_of_two_le_unitStep ⟨2, show (2 : ℤ) ≤ w 2 by omega⟩ hw

private lemma t1_b1_sub10 {u : Fin 18 → ℤ} (hu : u ∈ fccMinimalHilbertBasis)
    (hu6 : u 6 = 1) (hu3 : u 3 = 1) (hu10 : u 10 = 1) (h145 : u 14 + u 15 ≤ 1)
    (h167 : 1 ≤ u 16 + u 17) : u ∈ fccTable1Set := by
  obtain ⟨_, hu3b, _, _⟩ := hb_b0314 hu; obtain ⟨ur0, _, ur2⟩ := hb_rows hu
  obtain ⟨_, _, _, _⟩ := nn4 hu 0 7 11 16; have := nn hu 17
  have hu0 : u 0 = 0 := (by omega); have hu7 : u 7 = 0 := (by omega)
  have hu11 : u 11 = 0 := (by omega)
  obtain ⟨hu8, hu9, hu12, hu13⟩ := z4_row_u hu3 hu3b (nn hu 8) (nn hu 9) (nn hu 12) (nn hu 13)
  rw [hu10, hu11, hu12, hu13] at ur2; obtain ⟨_, _, _, _⟩ := nn4 hu 2 5 14 15
  by_cases h17 : 1 ≤ u 17
  · exact t1_179 hu 4 g111 {3, 6, 10, 17} (pos4 3 6 10 17 hu3.ge hu6.ge hu10.ge h17)
  · exact t1_179 hu 6 s12 {3, 5, 6, 10, 16}
      (pos5 3 5 6 10 16 hu3.ge (by omega) hu6.ge hu10.ge (by omega))

private lemma t1_b1_sub34 {v : Fin 18 → ℤ} (hv : v ∈ fccMinimalHilbertBasis)
    (hv6 : v 6 = 1) (hv3 : v 3 = 1) (hv4 : v 4 = 0) (hv9 : v 9 = 0) (hvle : v ≤ onesVec 18) :
    v ∈ fccTable1Set := by
  obtain ⟨_, _, _, _⟩ := hb_b0314 hv; obtain ⟨vr0, vr1, _⟩ := hb_rows hv
  obtain ⟨_, _, _, _⟩ := le1_4 hvle 7 10 11 0; have := nn hv 7
  by_cases h7 : v 7 = 1
  · exact t1_179 hv 2 gx {3, 6, 7} (pos3 3 6 7 hv3.ge hv6.ge h7.ge)
  · have hv7 : v 7 = 0 := by omega
    obtain ⟨_, _, _, _⟩ := nn4 hv 0 1 8 10; obtain ⟨_, _, _, _⟩ := nn4 hv 11 12 13 14
    obtain ⟨_, _, _, _⟩ := nn4 hv 15 16 17 0
    have hv0 : v 0 = 0 := (by omega); have hv1 : v 1 = 0 := (by omega)
    rw [hv0, hv3, hv6, hv7, hv9] at vr0; rw [hv1, hv4, hv6, hv7, hv9] at vr1
    have hv8 : v 8 = 0 := by omega
    by_cases h10 : v 10 = 1
    · exact t1_b1_sub10 hv hv6 hv3 h10 (by omega) (by omega)
    · have h11 : v 11 = 1 := by omega
      rw [← actStepSpace_mem_fccTable1Set_iff gz v]
      refine t1_b1_sub10 (act_hb gz hv) ((act_eq gz 6 6).trans hv6) ((act_eq gz 3 3).trans hv3)
        ((act_eq gz 10 11).trans h11) ?_ ?_
      · rw [act_eq gz 14 15, act_eq gz 15 14]; omega
      · rw [act_eq gz 16 17, act_eq gz 17 16]; omega

private lemma t1_b1 {w : Fin 18 → ℤ} (hw : w ∈ fccMinimalHilbertBasis)
    (hle1 : w ≤ onesVec 18) (h6 : w 6 = 1) : w ∈ fccTable1Set := by
  by_cases h9 : 1 ≤ w 9
  · exact t1_179 hw 1 1 {6, 9} (pos2 6 9 h6.ge h9)
  · obtain ⟨h0b, h3b, h1b, h4b⟩ := hb_b0314 hw; obtain ⟨hr0, hr1, hr2⟩ := hb_rows hw
    have hw9 : w 9 = 0 := by have := nn hw 9; omega
    obtain ⟨_, _, _, _⟩ := le1_4 hle1 3 4 10 11; obtain ⟨_, _, _, _⟩ := le1_4 hle1 14 15 7 8
    have := nn hw 3; have := nn hw 4
    by_cases h3 : w 3 = 1 <;> by_cases h4 : w 4 = 1
    · obtain ⟨h8, _, h12, h13⟩ := z4_row_u h3 h3b (nn hw 8) (nn hw 9) (nn hw 12) (nn hw 13)
      obtain ⟨h7, _, h16, h17⟩ := z4_row_u h4 h4b (nn hw 7) (nn hw 9) (nn hw 16) (nn hw 17)
      obtain ⟨_, _, _, _⟩ := nn4 hw 0 1 2 5; obtain ⟨_, _, _, _⟩ := nn4 hw 10 11 14 15
      have h0 : w 0 = 0 := (by omega); have h1 : w 1 = 0 := (by omega)
      rw [h0, h3, h6, h7, h8, hw9, h12, h13] at hr0; rw [h1, h4, h6, h7, h8, hw9, h16, h17] at hr1
      rw [h12, h13, h16, h17] at hr2
      by_cases h10 : w 10 = 1 <;> by_cases h14 : w 14 = 1
      · exact t1_179 hw 8 g111 {3, 4, 5, 6, 10, 14}
          (pos6 3 4 5 6 10 14 h3.ge h4.ge (by omega) h6.ge h10.ge h14.ge)
      · exact t1_179 hw 6 1 {3, 4, 6, 10, 15}
          (pos5 3 4 6 10 15 h3.ge h4.ge h6.ge h10.ge (by omega))
      · exact t1_179 hw 6 gz {3, 4, 6, 11, 14}
          (pos5 3 4 6 11 14 h3.ge h4.ge h6.ge (by omega) h14.ge)
      · exact t1_179 hw 8 g110 {2, 3, 4, 6, 11, 15}
          (pos6 2 3 4 6 11 15 (by omega) h3.ge h4.ge h6.ge (by omega) (by omega))
    · exact t1_b1_sub34 hw h6 h3 (by omega) hw9 hle1
    · rw [← actStepSpace_mem_fccTable1Set_iff s01 w]
      exact t1_b1_sub34 (act_hb s01 hw) ((act_eq s01 6 6).trans h6)
        ((act_eq s01 3 4).trans h4) (by rw [act_eq s01 4 3]; omega)
        ((act_eq s01 9 9).trans hw9) (fun j ↦ hle1 (s01.stepPerm.symm j))
    · have h3z : w 3 = 0 := (by omega); have h4z : w 4 = 0 := (by omega)
      by_cases h4a : 1 ≤ w 12 ∧ 1 ≤ w 17
      · exact t1_179 hw 3 1 {6, 12, 17} (pos3 6 12 17 h6.ge h4a.1 h4a.2)
      · by_cases h4b : 1 ≤ w 13 ∧ 1 ≤ w 16
        · exact t1_179 hw 3 gz {6, 13, 16} (pos3 6 13 16 h6.ge h4b.1 h4b.2)
        · obtain ⟨_, _, _, _⟩ := nn4 hw 0 1 2 5; obtain ⟨_, _, _, _⟩ := nn4 hw 7 8 10 11
          obtain ⟨_, _, _, _⟩ := nn4 hw 12 13 14 15; obtain ⟨_, _, _, _⟩ := le1_4 hle1 12 13 16 17
          have := nn hw 16; have := nn hw 17
          rw [h6, hw9, h3z] at hr0; rw [h6, hw9, h4z] at hr1; rw [h6] at h0b h1b
          have h0 : w 0 = 0 := (by omega); have h1 : w 1 = 0 := (by omega)
          rw [h0] at hr0; rw [h1] at hr1
          have h10 : w 10 = 0 := (by omega); have h11 : w 11 = 0 := (by omega)
          have h14 : w 14 = 0 := (by omega); have h15 : w 15 = 0 := (by omega)
          rw [h10, h11] at hr0; rw [h14, h15] at hr1; rw [h10, h11, h14, h15] at hr2
          by_cases h12 : w 12 = 1 <;> by_cases h13 : w 13 = 1
          · exact t1_179 hw 5 1 {6, 7, 12, 13} (pos4 6 7 12 13 h6.ge (by omega) h12.ge h13.ge)
          · exact t1_179 hw 4 s02z {5, 6, 12, 16}
              (pos4 5 6 12 16 (by omega) h6.ge h12.ge (by omega))
          · exact t1_179 hw 4 s02 {2, 6, 13, 17} (pos4 2 6 13 17 (by omega) h6.ge h13.ge (by omega))
          · exact t1_179 hw 5 s01 {6, 8, 16, 17}
              (pos4 6 8 16 17 h6.ge (by omega) (by omega) (by omega))

private lemma exists_symm_d6 (j : Fin 12) : ∃ g : CubeSymm, g.stepPerm.symm 6 = Fin.natAdd 6 j := by
  obtain ⟨g, hg⟩ := CubeSymm.exists_diagPerm_zero j; refine ⟨g⁻¹, ?_⟩
  change g⁻¹.stepPerm.symm (Fin.natAdd 6 (0 : Fin 12)) = Fin.natAdd 6 j
  rw [CubeSymm.inv_stepPerm, Equiv.Perm.inv_def, Equiv.symm_symm, CubeSymm.stepPerm_natAdd_eq, hg]

/-- **Completeness of Table 1**: every vector in `fccMinimalHilbertBasis` belongs to
`fccTable1Set`. -/
theorem fccMinimalHilbertBasis_subset_fccTable1Set :
    fccMinimalHilbertBasis ⊆ (fccTable1Set : Set (Fin 18 → ℤ)) := by
  intro w hw; change w ∈ fccTable1Set
  obtain ⟨hnn, hle1, hle2⟩ :=
    bounds_coord_le (satisfiesSection52Bounds_of_mem_fccMinimalHilbertBasis hw)
  by_cases hd2 : ∃ j : Fin 12, w (Fin.natAdd 6 j) = 2
  · obtain ⟨j, hj⟩ := hd2; obtain ⟨g, hidx⟩ := exists_symm_d6 j
    rw [← actStepSpace_mem_fccTable1Set_iff g w]
    exact t1_d2 (act_hb g hw) ((act_eq g 6 (Fin.natAdd 6 j) hidx).trans hj)
  · push Not at hd2
    have hbin : w ≤ onesVec 18 := fun k ↦ by
      by_cases hk : k.1 < 6
      · have h1 := hle1 ⟨k.1, hk⟩; rwa [show Fin.castAdd 12 ⟨k.1, hk⟩ = k from Fin.ext rfl] at h1
      · let j : Fin 12 := ⟨k.1 - 6, by omega⟩; have := hle2 j; have := hd2 j
        rw [show Fin.natAdd 6 j = k from Fin.ext (by dsimp [j]; omega)] at *; change w k ≤ 1; omega
    by_cases hd1 : ∃ j : Fin 12, 1 ≤ w (Fin.natAdd 6 j)
    · obtain ⟨j, hj⟩ := hd1; obtain ⟨g, hidx⟩ := exists_symm_d6 j
      rw [← actStepSpace_mem_fccTable1Set_iff g w]
      refine t1_b1 (act_hb g hw) (fun k ↦ hbin (g.stepPerm.symm k)) ?_
      have := hle2 j; have := hd2 j; rw [act_eq g 6 (Fin.natAdd 6 j) hidx]; omega
    · push Not at hd1
      have hdz : ∀ j : Fin 12, w (Fin.natAdd 6 j) = 0 := fun j ↦
        le_antisymm (by have := hd1 j; omega) (hnn (Fin.natAdd 6 j))
      obtain ⟨i, hi⟩ : ∃ i : Fin 6, 1 ≤ w (Fin.castAdd 12 i) := by
        by_contra! huz; refine (mem_fccMinimalHilbertBasis_iff.mp hw).1 (funext fun k ↦ ?_)
        by_cases hk : k.1 < 6
        · have := huz ⟨k.1, hk⟩; have := hnn k
          rw [show Fin.castAdd 12 ⟨k.1, hk⟩ = k from Fin.ext rfl] at *; change w k = 0; omega
        · have hdzk := hdz ⟨k.1 - 6, by omega⟩
          rwa [show Fin.natAdd 6 ⟨k.1 - 6, by omega⟩ = k from Fin.ext (by simp; omega)] at hdzk
      obtain ⟨g, hg⟩ := CubeSymm.exists_unitPerm_zero i
      have hidx : g⁻¹.stepPerm.symm 0 = Fin.castAdd 12 i := by
        change g⁻¹.stepPerm.symm (Fin.castAdd 12 (0 : Fin 6)) = Fin.castAdd 12 i
        rw [CubeSymm.inv_stepPerm, Equiv.Perm.inv_def, Equiv.symm_symm,
          CubeSymm.stepPerm_castAdd_eq, hg]
      let v := g⁻¹.actStepSpace w
      have hv : v ∈ fccMinimalHilbertBasis := act_hb g⁻¹ hw
      have hv0 : 1 ≤ v 0 := act_le g⁻¹ 0 (Fin.castAdd 12 i) hi hidx
      have hvd : ∀ j : Fin 12, v (Fin.natAdd 6 j) = 0 := fun j ↦ by
        change w (g⁻¹.stepPerm.symm (Fin.natAdd 6 j)) = 0
        rw [CubeSymm.inv_stepPerm, Equiv.Perm.inv_def, Equiv.symm_symm, CubeSymm.stepPerm_natAdd_eq]
        exact hdz _
      have vr0 := r0 hv; have := nn hv 3
      have hv6 : v 6 = 0 := hvd 0; have hv7 : v 7 = 0 := hvd 1; have hv8 : v 8 = 0 := hvd 2
      have hv9 : v 9 = 0 := hvd 3; have hv10 : v 10 = 0 := hvd 4; have hv11 : v 11 = 0 := hvd 5
      have hv12 : v 12 = 0 := hvd 6; have hv13 : v 13 = 0 := hvd 7
      rw [← actStepSpace_mem_fccTable1Set_iff g⁻¹ w]
      exact t1_179 hv 0 1 {0, 3} (pos2 0 3 hv0 (by change 1 ≤ v 3; omega))

/-- **Completeness and Exactness of Table 1**: the unique minimal Hilbert basis
`fccMinimalHilbertBasis` of the FCC step-space cone equals the 151-element Table 1 set
`fccTable1Set`. -/
theorem fccMinimalHilbertBasis_eq_fccTable1Set :
    fccMinimalHilbertBasis = (fccTable1Set : Set (Fin 18 → ℤ)) :=
  Set.Subset.antisymm fccMinimalHilbertBasis_subset_fccTable1Set
    fccTable1Set_subset_fccMinimalHilbertBasis

end Papers.arxiv_2507_16464
