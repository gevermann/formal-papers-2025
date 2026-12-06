module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151v1,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16151.Defs
public import Papers.arxiv_2510_16151.RatioBound
public import Papers.arxiv_2510_16151.LovaszTheta
public import Papers.arxiv_2510_16151.HaemersRank

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Coxeter Graph Examples (`C`, `28` Vertices)

Exact construction of the `28`-vertex cubic distance-regular Coxeter graph on `Fin 7 × Fin 4`,
proof of its full spectrum `{3^1, 2^8, (√2 - 1)^6, (-1)^7, (-1 - √2)^6}` via `7`-fold Fourier
decomposition and `4 × 4` block eigenvectors, and formalization of the Coxeter minor and
Shannon polynomial examples.
-/

public section

open scoped Finset Matrix Polynomial InnerProductSpace

namespace Papers.arxiv_2510_16151

/-! ### 1. Definition and Combinatorial Properties of `coxeterGraph` -/

section CoxeterDefinition

/-- The `28`-vertex cubic distance-regular Coxeter graph on `Fin 7 × Fin 4`. -/
@[expose, nolint defsWithUnderscore] def coxeterGraph : SimpleGraph (Fin 7 × Fin 4) where
  Adj u v :=
    (u.2 = v.2 ∧ u.2 = 0 ∧ (u.1 - v.1 = 1 ∨ v.1 - u.1 = 1)) ∨
    (u.2 = v.2 ∧ u.2 = 1 ∧ (u.1 - v.1 = 2 ∨ v.1 - u.1 = 2)) ∨
    (u.2 = v.2 ∧ u.2 = 2 ∧ (u.1 - v.1 = 3 ∨ v.1 - u.1 = 3)) ∨
    (u.1 = v.1 ∧ ((u.2 = 3 ∧ v.2 ≠ 3) ∨ (v.2 = 3 ∧ u.2 ≠ 3)))
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h1 ▸ h2, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h1 ▸ h2, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h1 ▸ h2, h3.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, h1 | h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    all_goals simp_all⟩

/-- Decidability of adjacency in `coxeterGraph`. -/
@[nolint defsWithUnderscore]
instance : DecidableRel coxeterGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.2 = v.2 ∧ u.2 = 0 ∧ (u.1 - v.1 = 1 ∨ v.1 - u.1 = 1)) ∨
    (u.2 = v.2 ∧ u.2 = 1 ∧ (u.1 - v.1 = 2 ∨ v.1 - u.1 = 2)) ∨
    (u.2 = v.2 ∧ u.2 = 2 ∧ (u.1 - v.1 = 3 ∨ v.1 - u.1 = 3)) ∨
    (u.1 = v.1 ∧ ((u.2 = 3 ∧ v.2 ≠ 3) ∨ (v.2 = 3 ∧ u.2 ≠ 3)))))

/-- Definitional expansion of `coxeterGraph` adjacency. -/
theorem coxeterGraph_adj_iff (u v : Fin 7 × Fin 4) :
    coxeterGraph.Adj u v ↔
      (u.2 = v.2 ∧ u.2 = 0 ∧ (u.1 - v.1 = 1 ∨ v.1 - u.1 = 1)) ∨
      (u.2 = v.2 ∧ u.2 = 1 ∧ (u.1 - v.1 = 2 ∨ v.1 - u.1 = 2)) ∨
      (u.2 = v.2 ∧ u.2 = 2 ∧ (u.1 - v.1 = 3 ∨ v.1 - u.1 = 3)) ∨
      (u.1 = v.1 ∧ ((u.2 = 3 ∧ v.2 ≠ 3) ∨ (v.2 = 3 ∧ u.2 ≠ 3))) :=
  Iff.rfl

private def coxeterNeighbors (u : Fin 7 × Fin 4) : Finset (Fin 7 × Fin 4) :=
  match u.2 with
  | ⟨0, _⟩ => {(u.1 + 1, 0), (u.1 - 1, 0), (u.1, 3)}
  | ⟨1, _⟩ => {(u.1 + 2, 1), (u.1 - 2, 1), (u.1, 3)}
  | ⟨2, _⟩ => {(u.1 + 3, 2), (u.1 - 3, 2), (u.1, 3)}
  | ⟨3, _⟩ => {(u.1, 0), (u.1, 1), (u.1, 2)}

private lemma mem_coxeterNeighbors (u v : Fin 7 × Fin 4) :
    v ∈ coxeterNeighbors u ↔ coxeterGraph.Adj u v := by
  rcases u with ⟨i, r⟩; rcases v with ⟨j, s⟩
  rw [coxeterGraph_adj_iff]
  fin_cases r <;> fin_cases s <;>
    simp [coxeterNeighbors, sub_eq_iff_eq_add, eq_sub_iff_add_eq] <;>
    grind

private lemma coxeterGraph_neighborFinset_eq (u : Fin 7 × Fin 4) :
    coxeterGraph.neighborFinset u = coxeterNeighbors u := by
  ext v; rw [SimpleGraph.mem_neighborFinset, mem_coxeterNeighbors]

private lemma coxeterNeighbors_card (u : Fin 7 × Fin 4) : (coxeterNeighbors u).card = 3 := by
  rcases u with ⟨i, r⟩
  fin_cases r <;>
    simp only [coxeterNeighbors, Fin.isValue] <;>
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff] <;> omega

/-- The Coxeter graph is `3`-regular. -/
theorem coxeterGraph_isRegularOfDegree : coxeterGraph.IsRegularOfDegree 3 := fun v ↦ by
  rw [← coxeterGraph.card_neighborFinset_eq_degree, coxeterGraph_neighborFinset_eq]
  exact coxeterNeighbors_card v

/-- The Coxeter graph is connected. -/
theorem coxeterGraph_connected : coxeterGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hadj0 : ∀ a : Fin 7, coxeterGraph.Adj (a, 0) (a + 1, 0) := fun a ↦
    (coxeterGraph_adj_iff _ _).mpr (Or.inl ⟨rfl, rfl, Or.inr (add_sub_cancel_left a 1)⟩)
  have hzero : ∀ x : Fin 7 × Fin 4, coxeterGraph.Reachable (0, 0) x := by
    rintro ⟨i, r⟩
    have hi0 : coxeterGraph.Reachable (0, 0) (i, 0) := by
      fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact (hadj0 0).reachable
      · exact (hadj0 0).reachable.trans (hadj0 1).reachable
      · exact ((hadj0 0).reachable.trans (hadj0 1).reachable).trans (hadj0 2).reachable
      · exact (hadj0 6).symm.reachable.trans ((hadj0 5).symm.reachable.trans
          (hadj0 4).symm.reachable)
      · exact (hadj0 6).symm.reachable.trans (hadj0 5).symm.reachable
      · exact (hadj0 6).symm.reachable
    have hspoke : ∀ r0 : Fin 4, r0 ≠ 3 → coxeterGraph.Adj (i, r0) (i, 3) := fun r0 hr0 ↦
      (coxeterGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hr0⟩⟩)))
    have hlayer : coxeterGraph.Reachable (i, 0) (i, r) := by
      fin_cases r
      · exact SimpleGraph.Reachable.refl _
      · exact (hspoke 0 (by decide)).reachable.trans (hspoke 1 (by decide)).symm.reachable
      · exact (hspoke 0 (by decide)).reachable.trans (hspoke 2 (by decide)).symm.reachable
      · exact (hspoke 0 (by decide)).reachable
    exact hi0.trans hlayer
  exact (hzero u).symm.trans (hzero v)

private lemma coxeter_no_triangles_aux :
    ∀ v : Fin 7 × Fin 4, ∀ a ∈ coxeterNeighbors v, ∀ b ∈ coxeterNeighbors v,
      ¬ coxeterGraph.Adj a b := by
  decide

/-- The Coxeter graph is triangle-free (`n_t = 0`). -/
theorem coxeterGraph_trianglesAt_card (v : Fin 7 × Fin 4) :
    (coxeterGraph.trianglesAt v).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s h
  rw [SimpleGraph.mem_trianglesAt_iff_exists] at h
  rcases h with ⟨a, ha, b, hb, hab, -⟩
  rw [coxeterGraph_neighborFinset_eq] at ha hb
  exact coxeter_no_triangles_aux v a ha b hb hab

private def coxeterShiftIso (c : Fin 7) : coxeterGraph ≃g coxeterGraph where
  toFun x := (x.1 + c, x.2)
  invFun x := (x.1 - c, x.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_rel_iff' := by
    intro x y; simp only [Equiv.coe_fn_mk, coxeterGraph_adj_iff]
    simp [add_sub_add_right_eq_sub]

private lemma coxeter_shift_edist (c : Fin 7) (u v : Fin 7 × Fin 4) :
    coxeterGraph.edist (u.1 + c, u.2) (v.1 + c, v.2) = coxeterGraph.edist u v :=
  (coxeterShiftIso c).edist_eq u v

private lemma fin7_mul_four_two (a : Fin 7) : 4 * (2 * a) = a := by fin_cases a <;> rfl
private lemma fin7_mul_two_four (a : Fin 7) : 2 * (4 * a) = a := by fin_cases a <;> rfl

private lemma fin7_two_mul_layer0 (a b : Fin 7) :
    (2 * a - 2 * b = 2 ∨ 2 * b - 2 * a = 2) ↔ (a - b = 1 ∨ b - a = 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin7_two_mul_layer1 (a b : Fin 7) :
    (2 * a - 2 * b = 3 ∨ 2 * b - 2 * a = 3) ↔ (a - b = 2 ∨ b - a = 2) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin7_two_mul_layer2 (a b : Fin 7) :
    (2 * a - 2 * b = 1 ∨ 2 * b - 2 * a = 1) ↔ (a - b = 3 ∨ b - a = 3) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin7_two_mul_eq (a b : Fin 7) : 2 * a = 2 * b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private def coxeterMul2Fun (x : Fin 7 × Fin 4) : Fin 7 × Fin 4 :=
  (2 * x.1, match x.2.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3)

private def coxeterMul2Inv (x : Fin 7 × Fin 4) : Fin 7 × Fin 4 :=
  (4 * x.1, match x.2.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3)

private def coxeterMul2Iso : coxeterGraph ≃g coxeterGraph where
  toFun := coxeterMul2Fun
  invFun := coxeterMul2Inv
  left_inv := fun ⟨i, r⟩ ↦ by
    rcases r with ⟨r, hr⟩; interval_cases r <;>
      exact Prod.ext (fin7_mul_four_two i) rfl
  right_inv := fun ⟨i, r⟩ ↦ by
    rcases r with ⟨r, hr⟩; interval_cases r <;>
      exact Prod.ext (fin7_mul_two_four i) rfl
  map_rel_iff' := by
    intro ⟨ix, rx⟩ ⟨iy, ry⟩
    simp only [Equiv.coe_fn_mk, coxeterMul2Fun, coxeterGraph_adj_iff]
    rcases rx with ⟨rx, hrx⟩; rcases ry with ⟨ry, hry⟩
    interval_cases rx <;> interval_cases ry <;>
      simp [fin7_two_mul_layer0, fin7_two_mul_layer1, fin7_two_mul_layer2, fin7_two_mul_eq]

private lemma coxeter_mul2_edist (u v : Fin 7 × Fin 4) :
    coxeterGraph.edist (coxeterMul2Fun u) (coxeterMul2Fun v) = coxeterGraph.edist u v :=
  coxeterMul2Iso.edist_eq u v

private lemma cox_ed1 {a b : Fin 7 × Fin 4} (h : coxeterGraph.Adj a b) :
    coxeterGraph.edist a b ≤ 1 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

private lemma cox_ed2 {a x b : Fin 7 × Fin 4}
    (h1 : coxeterGraph.Adj a x) (h2 : coxeterGraph.Adj x b) : coxeterGraph.edist a b ≤ 2 :=
  (SimpleGraph.edist_triangle (G := coxeterGraph) (u := a) (v := x) (w := b)).trans
    (by simpa [one_add_one_eq_two] using add_le_add (cox_ed1 h1) (cox_ed1 h2))

private lemma cox_ed3 {a x y b : Fin 7 × Fin 4}
    (h1 : coxeterGraph.Adj a x) (h2 : coxeterGraph.Adj x y) (h3 : coxeterGraph.Adj y b) :
    coxeterGraph.edist a b ≤ 3 :=
  (SimpleGraph.edist_triangle (G := coxeterGraph) (u := a) (v := x) (w := b)).trans
    (by simpa [show (1 : ℕ∞) + 2 = 3 by norm_num] using add_le_add (cox_ed1 h1) (cox_ed2 h2 h3))

private lemma cox_ed4 {a x y z b : Fin 7 × Fin 4}
    (h1 : coxeterGraph.Adj a x) (h2 : coxeterGraph.Adj x y)
    (h3 : coxeterGraph.Adj y z) (h4 : coxeterGraph.Adj z b) : coxeterGraph.edist a b ≤ 4 :=
  (SimpleGraph.edist_triangle (G := coxeterGraph) (u := a) (v := x) (w := b)).trans
    (by simpa [show (1 : ℕ∞) + 3 = 4 by norm_num] using
      add_le_add (cox_ed1 h1) (cox_ed3 h2 h3 h4))

private lemma coxeterMul2Fun_inv (x : Fin 7 × Fin 4) :
    coxeterMul2Fun (coxeterMul2Inv x) = x :=
  coxeterMul2Iso.right_inv x

/-- Every pair of vertices in `coxeterGraph` has extended distance at most `4`. -/
theorem coxeterGraph_edist_le_four (u v : Fin 7 × Fin 4) : coxeterGraph.edist u v ≤ 4 := by
  have h03 : ∀ j : Fin 7, coxeterGraph.edist (0, 3) (j, 3) ≤ 3 := fun j ↦ by
    fin_cases j
    · simp
    · exact cox_ed3 (x := (0, 0)) (y := (1, 0)) (by decide) (by decide) (by decide)
    · exact cox_ed3 (x := (0, 1)) (y := (2, 1)) (by decide) (by decide) (by decide)
    · exact cox_ed3 (x := (0, 2)) (y := (3, 2)) (by decide) (by decide) (by decide)
    · exact cox_ed3 (x := (0, 2)) (y := (4, 2)) (by decide) (by decide) (by decide)
    · exact cox_ed3 (x := (0, 1)) (y := (5, 1)) (by decide) (by decide) (by decide)
    · exact cox_ed3 (x := (0, 0)) (y := (6, 0)) (by decide) (by decide) (by decide)
  have h03_all : ∀ x : Fin 7 × Fin 4, coxeterGraph.edist (0, 3) x ≤ 4 := fun ⟨j, s⟩ ↦ by
    have hs : ∀ r : Fin 4, r ≠ 3 → coxeterGraph.Adj (j, 3) (j, r) := fun r hr ↦
      (coxeterGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, hr⟩⟩)))
    fin_cases s
    · exact (SimpleGraph.edist_triangle (G := coxeterGraph) (u := (0, 3)) (v := (j, 3))
        (w := (j, 0))).trans (by
        simpa [show (3 : ℕ∞) + 1 = 4 by norm_num] using
          add_le_add (h03 j) (cox_ed1 (hs 0 (by decide))))
    · exact (SimpleGraph.edist_triangle (G := coxeterGraph) (u := (0, 3)) (v := (j, 3))
        (w := (j, 1))).trans (by
        simpa [show (3 : ℕ∞) + 1 = 4 by norm_num] using
          add_le_add (h03 j) (cox_ed1 (hs 1 (by decide))))
    · exact (SimpleGraph.edist_triangle (G := coxeterGraph) (u := (0, 3)) (v := (j, 3))
        (w := (j, 2))).trans (by
        simpa [show (3 : ℕ∞) + 1 = 4 by norm_num] using
          add_le_add (h03 j) (cox_ed1 (hs 2 (by decide))))
    · exact (h03 j).trans (by norm_num)
  have h00_all : ∀ x : Fin 7 × Fin 4, coxeterGraph.edist (0, 0) x ≤ 4 := fun ⟨j, s⟩ ↦ by
    fin_cases j <;> fin_cases s
    · simp
    · exact (cox_ed2 (x := (0, 3)) (by decide) (by decide)).trans (by norm_num)
    · exact (cox_ed2 (x := (0, 3)) (by decide) (by decide)).trans (by norm_num)
    · exact (cox_ed1 (by decide)).trans (by norm_num)
    · exact (cox_ed1 (by decide)).trans (by norm_num)
    · exact (cox_ed3 (x := (1, 0)) (y := (1, 3)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact (cox_ed3 (x := (1, 0)) (y := (1, 3)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact (cox_ed2 (x := (1, 0)) (by decide) (by decide)).trans (by norm_num)
    · exact (cox_ed2 (x := (1, 0)) (by decide) (by decide)).trans (by norm_num)
    · exact (cox_ed3 (x := (0, 3)) (y := (0, 1)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact cox_ed4 (x := (1, 0)) (y := (2, 0)) (z := (2, 3))
        (by decide) (by decide) (by decide) (by decide)
    · exact (cox_ed3 (x := (1, 0)) (y := (2, 0)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact (cox_ed3 (x := (1, 0)) (y := (2, 0)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact cox_ed4 (x := (0, 3)) (y := (0, 1)) (z := (5, 1))
        (by decide) (by decide) (by decide) (by decide)
    · exact (cox_ed3 (x := (0, 3)) (y := (0, 2)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact cox_ed4 (x := (0, 3)) (y := (0, 2)) (z := (3, 2))
        (by decide) (by decide) (by decide) (by decide)
    · exact (cox_ed3 (x := (6, 0)) (y := (5, 0)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact cox_ed4 (x := (0, 3)) (y := (0, 1)) (z := (2, 1))
        (by decide) (by decide) (by decide) (by decide)
    · exact (cox_ed3 (x := (0, 3)) (y := (0, 2)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact cox_ed4 (x := (0, 3)) (y := (0, 2)) (z := (4, 2))
        (by decide) (by decide) (by decide) (by decide)
    · exact (cox_ed2 (x := (6, 0)) (by decide) (by decide)).trans (by norm_num)
    · exact (cox_ed3 (x := (0, 3)) (y := (0, 1)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact cox_ed4 (x := (6, 0)) (y := (5, 0)) (z := (5, 3))
        (by decide) (by decide) (by decide) (by decide)
    · exact (cox_ed3 (x := (6, 0)) (y := (5, 0)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact (cox_ed1 (by decide)).trans (by norm_num)
    · exact (cox_ed3 (x := (6, 0)) (y := (6, 3)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact (cox_ed3 (x := (6, 0)) (y := (6, 3)) (by decide) (by decide) (by decide)).trans
        (by norm_num)
    · exact (cox_ed2 (x := (6, 0)) (by decide) (by decide)).trans (by norm_num)
  rw [← coxeter_shift_edist (-u.1) u v, add_neg_cancel]
  rcases u with ⟨iu, ⟨ru, hru⟩⟩; rcases v with ⟨iv, rv⟩; dsimp only
  generalize iv + -iu = j
  interval_cases ru
  · exact h00_all (j, rv)
  · have h0 : coxeterMul2Fun (0, 0) = (0, ⟨1, hru⟩) := rfl
    rw [← h0, ← coxeterMul2Fun_inv (j, rv), coxeter_mul2_edist]
    exact h00_all _
  · have h0 : coxeterMul2Fun (coxeterMul2Fun (0, 0)) = (0, ⟨2, hru⟩) := rfl
    rw [← h0, ← coxeterMul2Fun_inv (j, rv), ← coxeterMul2Fun_inv (coxeterMul2Inv (j, rv)),
      coxeter_mul2_edist, coxeter_mul2_edist]
    exact h00_all _
  · exact h03_all (j, rv)

/-- `coxeterGraph` has `4`-independence number `1`. -/
theorem coxeterGraph_distIndepNum_four : coxeterGraph.distIndepNum 4 = 1 := by
  have : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  apply le_antisymm
  · obtain ⟨S, hS⟩ := coxeterGraph.exists_isNDistIndepSet_distIndepNum 4
    rw [← hS.card_eq, Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    have hlt := SimpleGraph.isDistIndepSet_iff.mp hS.isDistIndepSet hu hv hne
    exact not_lt_of_ge (coxeterGraph_edist_le_four u v) hlt
  · exact SimpleGraph.distIndepNum_pos coxeterGraph 4

end CoxeterDefinition

/-! ### 2. Full Spectrum of `coxeterGraph` via `7`-Fold Fourier Blocks -/

section CoxeterSpectrum

private noncomputable def cFreq (j r : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / 7)

private lemma cFreq_zero (r : ℕ) : cFreq 0 r = 2 := by
  simp [cFreq]

private lemma cFreq_symm_identities {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    cFreq j 1 + cFreq j 2 + cFreq j 3 = -1 ∧
      cFreq j 1 * cFreq j 2 + cFreq j 2 * cFreq j 3 + cFreq j 3 * cFreq j 1 = -2 ∧
      cFreq j 1 * cFreq j 2 * cFreq j 3 = 1 := by
  let θ : ℝ := 2 * Real.pi * (j : ℝ) / 7
  let ζ : ℂ := Complex.exp (θ * Complex.I)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ (by norm_num)]
    have hjR : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
    nlinarith [Real.pi_pos]
  have hζ_im : 0 < ζ.im := by
    dsimp [ζ]; rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_im, Complex.I_re, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hζ_ne : ζ ≠ 1 := fun h ↦ by simp [h] at hζ_im
  have hζ7 : ζ ^ 7 = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have harg : (7 : ℕ) * (θ * Complex.I) = ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 7 - 1 := by
      ring
    rw [hζ7, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne)
  have hc : ∀ r : ℕ, r ≤ 7 → ((cFreq j r : ℝ) : ℂ) = ζ ^ r + ζ ^ (7 - r) := fun r hr ↦ by
    have hinv : ζ ^ (7 - r) = Complex.exp (-((r : ℂ) * θ * Complex.I)) := by
      have hmul : ζ ^ r * Complex.exp (-((r : ℂ) * θ * Complex.I)) = 1 := by
        dsimp [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        simp [mul_assoc]
      have heq1 : ζ ^ r * ζ ^ (7 - r) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hr, hζ7]
      exact mul_left_cancel₀ (pow_ne_zero r (Complex.exp_ne_zero _)) (heq1.trans hmul.symm)
    rw [hinv]; dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have ha : (r : ℕ) * (θ * Complex.I) = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : -((r : ℂ) * θ * Complex.I) = ((-((r : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg]
    have heq : (cFreq j r : ℂ) = 2 * Complex.cos (((r : ℝ) * θ : ℝ) : ℂ) := by
      dsimp [cFreq, θ]; push_cast; ring_nf
    rw [Complex.cos_neg, Complex.sin_neg, heq]; ring
  have h8 : ζ ^ 8 = ζ := by rw [show (8 : ℕ) = 7 + 1 by rfl, pow_add, hζ7, one_mul, pow_one]
  have h9 : ζ ^ 9 = ζ ^ 2 := by rw [show (9 : ℕ) = 7 + 2 by rfl, pow_add, hζ7, one_mul]
  have h10 : ζ ^ 10 = ζ ^ 3 := by rw [show (10 : ℕ) = 7 + 3 by rfl, pow_add, hζ7, one_mul]
  have h11 : ζ ^ 11 = ζ ^ 4 := by rw [show (11 : ℕ) = 7 + 4 by rfl, pow_add, hζ7, one_mul]
  have h12 : ζ ^ 12 = ζ ^ 5 := by rw [show (12 : ℕ) = 7 + 5 by rfl, pow_add, hζ7, one_mul]
  have h14 : ζ ^ 14 = 1 := by rw [show (14 : ℕ) = 7 * 2 by rfl, pow_mul, hζ7, one_pow]
  have h15 : ζ ^ 15 = ζ := by rw [show (15 : ℕ) = 14 + 1 by rfl, pow_add, h14, one_mul, pow_one]
  refine ⟨Complex.ofReal_injective ?_, Complex.ofReal_injective ?_, Complex.ofReal_injective ?_⟩
  · push_cast; rw [hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), pow_one]
    linear_combination hsum
  · push_cast; rw [hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), pow_one]
    have hsimp : (ζ + ζ ^ 6) * (ζ ^ 2 + ζ ^ 5) + (ζ ^ 2 + ζ ^ 5) * (ζ ^ 3 + ζ ^ 4) +
        (ζ ^ 3 + ζ ^ 4) * (ζ + ζ ^ 6) =
        2 * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) - 2 +
        2 * (ζ ^ 8 - ζ) + 2 * (ζ ^ 9 - ζ ^ 2) + (ζ ^ 10 - ζ ^ 3) + (ζ ^ 11 - ζ ^ 4) := by ring
    rw [hsimp, hsum, h8, h9, h10, h11]; norm_num
  · push_cast; rw [hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), pow_one]
    have hsimp : (ζ + ζ ^ 6) * (ζ ^ 2 + ζ ^ 5) * (ζ ^ 3 + ζ ^ 4) =
        1 + (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) +
        (ζ ^ 7 - 1) + (ζ ^ 9 - ζ ^ 2) + (ζ ^ 10 - ζ ^ 3) +
        (ζ ^ 11 - ζ ^ 4) + (ζ ^ 12 - ζ ^ 5) + (ζ ^ 14 - 1) + (ζ ^ 15 - ζ) := by ring
    rw [hsimp, hsum, hζ7, h9, h10, h11, h12, h14, h15]; norm_num

private lemma cos_sin_fin7_shift (k m : ℕ) (hm : m < 7) (u : Fin 7) :
    let α : ℝ := 2 * Real.pi * (k : ℝ) / 7
    let mF : Fin 7 := ⟨m, hm⟩
    Real.cos (α * ((u + mF).val : ℝ)) = Real.cos (α * (u.val : ℝ) + α * (m : ℝ)) ∧
    Real.cos (α * ((u - mF).val : ℝ)) = Real.cos (α * (u.val : ℝ) - α * (m : ℝ)) ∧
    Real.sin (α * ((u + mF).val : ℝ)) = Real.sin (α * (u.val : ℝ) + α * (m : ℝ)) ∧
    Real.sin (α * ((u - mF).val : ℝ)) = Real.sin (α * (u.val : ℝ) - α * (m : ℝ)) := by
  intro α mF
  have hα7 : α * 7 = (k : ℝ) * (2 * Real.pi) := by dsimp [α]; field_simp
  let zAdd : ℤ := if u.val + m < 7 then 0 else -(k : ℤ)
  have hadd_arg : α * ((u + mF).val : ℝ) =
      (α * (u.val : ℝ) + α * (m : ℝ)) + (zAdd : ℝ) * (2 * Real.pi) := by
    have hval : ((u + mF).val : ℝ) = if u.val + m < 7 then (u.val : ℝ) + m else
        (u.val : ℝ) + m - 7 := by
      rw [Fin.val_add]
      dsimp only [mF]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
      · have hum : (u.val + m) % 7 = u.val + m - 7 := by have := u.isLt; omega
        rw [hum, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hval]
    dsimp only [zAdd]
    split_ifs <;> push_cast <;> [ring; linear_combination -hα7]
  let zSub : ℤ := if m ≤ u.val then 0 else (k : ℤ)
  have hsub_arg : α * ((u - mF).val : ℝ) =
      (α * (u.val : ℝ) - α * (m : ℝ)) + (zSub : ℝ) * (2 * Real.pi) := by
    have hval : ((u - mF).val : ℝ) = if m ≤ u.val then (u.val : ℝ) - m else
        (u.val : ℝ) - m + 7 := by
      rw [Fin.val_sub]
      dsimp only [mF]
      split_ifs with hle
      · have hum : (7 - m + u.val) % 7 = u.val - m := by have := u.isLt; omega
        rw [hum, Nat.cast_sub hle]
      · have hum : (7 - m + u.val) % 7 = 7 - m + u.val := by have := u.isLt; omega
        rw [hum, Nat.cast_add, Nat.cast_sub hm.le]; push_cast; ring
    rw [hval]
    dsimp only [zSub]
    split_ifs <;> push_cast <;> [ring; linear_combination hα7]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hadd_arg]; exact Real.cos_add_int_mul_two_pi _ zAdd
  · rw [hsub_arg]; exact Real.cos_add_int_mul_two_pi _ zSub
  · rw [hadd_arg]; exact Real.sin_add_int_mul_two_pi _ zAdd
  · rw [hsub_arg]; exact Real.sin_add_int_mul_two_pi _ zSub

private lemma cycleCosVec_shift_sum (k m : ℕ) (hm : m < 7) (u : Fin 7) :
    SimpleGraph.cycleCosVec 7 k (u + ⟨m, hm⟩) +
        SimpleGraph.cycleCosVec 7 k (u - ⟨m, hm⟩) =
      cFreq k m * SimpleGraph.cycleCosVec 7 k u := by
  obtain ⟨hc_add, hc_sub, -, -⟩ := cos_sin_fin7_shift k m hm u
  simp only [SimpleGraph.cycleCosVec_apply, cFreq,
    ← div_mul_eq_mul_div (2 * Real.pi * (k : ℝ))] at hc_add hc_sub ⊢
  push_cast
  have heq : 2 * Real.pi * (m : ℝ) * (k : ℝ) / 7 =
      2 * Real.pi * (k : ℝ) / 7 * (m : ℝ) := by ring
  rw [hc_add, hc_sub, heq, Real.cos_add, Real.cos_sub]; ring

private lemma cycleSinVec_shift_sum (k m : ℕ) (hm : m < 7) (u : Fin 7) :
    SimpleGraph.cycleSinVec 7 k (u + ⟨m, hm⟩) +
        SimpleGraph.cycleSinVec 7 k (u - ⟨m, hm⟩) =
      cFreq k m * SimpleGraph.cycleSinVec 7 k u := by
  obtain ⟨-, -, hs_add, hs_sub⟩ := cos_sin_fin7_shift k m hm u
  simp only [SimpleGraph.cycleSinVec_apply, cFreq,
    ← div_mul_eq_mul_div (2 * Real.pi * (k : ℝ))] at hs_add hs_sub ⊢
  push_cast
  have heq : 2 * Real.pi * (m : ℝ) * (k : ℝ) / 7 =
      2 * Real.pi * (k : ℝ) / 7 * (m : ℝ) := by ring
  rw [hs_add, hs_sub, heq, Real.sin_add, Real.sin_sub]; ring

private lemma cycleFourierVec_shift_sum (j : Fin 7) {m : ℕ} (hm : m < 7) (u : Fin 7) :
    let k := SimpleGraph.cycleFourierFreq 7 j
    SimpleGraph.cycleFourierVec 7 j (u + ⟨m, hm⟩) +
        SimpleGraph.cycleFourierVec 7 j (u - ⟨m, hm⟩) =
      cFreq k m * SimpleGraph.cycleFourierVec 7 j u := by
  intro k
  by_cases hj : 2 * j.val ≤ 7
  · have hk : k = j.val := by simp [k, SimpleGraph.cycleFourierFreq_apply, hj]
    simpa [SimpleGraph.cycleFourierVec_apply, hj, hk] using cycleCosVec_shift_sum j.val m hm u
  · have hk : k = 7 - j.val := by simp [k, SimpleGraph.cycleFourierFreq_apply, hj]
    simpa [SimpleGraph.cycleFourierVec_apply, hj, hk] using
      cycleSinVec_shift_sum (7 - j.val) m hm u

private def coxeterBlockMul (c1 c2 c3 : ℝ) (v : Fin 4 → ℝ) (r : Fin 4) : ℝ :=
  match r.val with
  | 0 => c1 * v 0 + v 3
  | 1 => c2 * v 1 + v 3
  | 2 => c3 * v 2 + v 3
  | _ => v 0 + v 1 + v 2

private lemma adjMatrix_mulVec_coxeterTensor (f : Fin 7 → ℝ) (v : Fin 4 → ℝ) (c1 c2 c3 : ℝ)
    (hf1 : ∀ u : Fin 7, f (u + 1) + f (u - 1) = c1 * f u)
    (hf2 : ∀ u : Fin 7, f (u + 2) + f (u - 2) = c2 * f u)
    (hf3 : ∀ u : Fin 7, f (u + 3) + f (u - 3) = c3 * f u) :
    (coxeterGraph.adjMatrix ℝ *ᵥ fun x ↦ f x.1 * v x.2) =
      fun x ↦ f x.1 * coxeterBlockMul c1 c2 c3 v x.2 := by
  ext ⟨u, r⟩
  rw [Matrix.mulVec, dotProduct]
  have hrew : ∀ w : Fin 7 × Fin 4,
      coxeterGraph.adjMatrix ℝ (u, r) w * (f w.1 * v w.2) =
        if w ∈ coxeterGraph.neighborFinset (u, r) then f w.1 * v w.2 else 0 := fun w ↦ by
    by_cases hadj : coxeterGraph.Adj (u, r) w
    · simp [SimpleGraph.adjMatrix_apply, hadj, SimpleGraph.mem_neighborFinset]
    · simp [SimpleGraph.adjMatrix_apply, hadj, SimpleGraph.mem_neighborFinset]
  simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, coxeterGraph_neighborFinset_eq]
  have h1ne : u + 1 ≠ u - 1 := by fin_cases u <;> decide
  have h2ne : u + 2 ≠ u - 2 := by fin_cases u <;> decide
  have h3ne : u + 3 ≠ u - 3 := by fin_cases u <;> decide
  rcases r with ⟨r, hr⟩
  interval_cases r <;> dsimp [coxeterNeighbors, coxeterBlockMul]
  · rw [Finset.sum_insert (by simp [h1ne]), Finset.sum_insert (by simp), Finset.sum_singleton]
    have h0 := hf1 u
    have hs : f (u + 1) * v 0 + (f (u - 1) * v 0 + f u * v 3) =
        (f (u + 1) + f (u - 1)) * v 0 + f u * v 3 := by ring
    rw [hs, h0]; simp only [Fin.isValue]; ring
  · rw [Finset.sum_insert (by simp [h2ne]), Finset.sum_insert (by simp), Finset.sum_singleton]
    have h0 := hf2 u
    have hs : f (u + 2) * v 1 + (f (u - 2) * v 1 + f u * v 3) =
        (f (u + 2) + f (u - 2)) * v 1 + f u * v 3 := by ring
    rw [hs, h0]; simp only [Fin.isValue]; ring
  · rw [Finset.sum_insert (by simp [h3ne]), Finset.sum_insert (by simp), Finset.sum_singleton]
    have h0 := hf3 u
    have hs : f (u + 3) * v 2 + (f (u - 3) * v 2 + f u * v 3) =
        (f (u + 3) + f (u - 3)) * v 2 + f u * v 3 := by ring
    rw [hs, h0]; simp only [Fin.isValue]; ring
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [Fin.isValue]; ring

private noncomputable def blockEigVal (j : Fin 7) (t : Fin 4) : ℝ :=
  if j = 0 then
    match t.val with
    | 0 => 3
    | 1 => 2
    | 2 => 2
    | _ => -1
  else
    match t.val with
    | 0 => 2
    | 1 => Real.sqrt 2 - 1
    | 2 => -1
    | _ => -1 - Real.sqrt 2

private noncomputable def blockEigVec (j : Fin 7) (t : Fin 4) (r : Fin 4) : ℝ :=
  if j = 0 then
    match t.val, r.val with
    | 0, _ => 1
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, _ => 0
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => -2
    | 2, _ => 0
    | _, 3 => -3
    | _, _ => 1
  else
    let k := SimpleGraph.cycleFourierFreq 7 j
    let c1 := cFreq k 1
    let c2 := cFreq k 2
    let c3 := cFreq k 3
    let μ := blockEigVal j t
    match r.val with
    | 0 => (μ - c2) * (μ - c3)
    | 1 => (μ - c1) * (μ - c3)
    | 2 => (μ - c1) * (μ - c2)
    | _ => (μ - c1) * (μ - c2) * (μ - c3)

private lemma coxeterBlockMul_blockEigVec (j : Fin 7) (t : Fin 4) :
    let k := SimpleGraph.cycleFourierFreq 7 j
    coxeterBlockMul (cFreq k 1) (cFreq k 2) (cFreq k 3) (blockEigVec j t) =
      blockEigVal j t • blockEigVec j t := by
  intro k
  by_cases hj : j = 0
  · subst hj
    have hk : k = 0 := by simp [k, SimpleGraph.cycleFourierFreq_apply]
    rw [hk, cFreq_zero, cFreq_zero, cFreq_zero]
    ext ⟨r, hr⟩
    rcases t with ⟨t, ht⟩
    interval_cases t <;> interval_cases r <;>
      simp [coxeterBlockMul, blockEigVec, blockEigVal] <;> norm_num
  · have hj1 : 1 ≤ k := by
      change 1 ≤ if 2 * j.val ≤ 7 then j.val else 7 - j.val
      split_ifs with h <;> [exact Nat.pos_of_ne_zero (fun h0 ↦ hj (Fin.ext h0)); omega]
    have hj3 : k ≤ 3 := by
      change (if 2 * j.val ≤ 7 then j.val else 7 - j.val) ≤ 3
      split_ifs <;> omega
    obtain ⟨hs1, hs2, hs3⟩ := cFreq_symm_identities hj1 hj3
    let μ := blockEigVal j t
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpoly : μ ^ 4 + μ ^ 3 - 5 * μ ^ 2 - 3 * μ + 2 = 0 := by
      have hfac : μ ^ 4 + μ ^ 3 - 5 * μ ^ 2 - 3 * μ + 2 =
          (μ - 2) * (μ + 1) * (μ ^ 2 + 2 * μ - 1) := by ring
      rw [hfac]
      dsimp only [μ]
      rcases t with ⟨t, ht⟩
      interval_cases t <;> simp only [blockEigVal, hj, ↓reduceIte]
      · norm_num
      · have hq : (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) - 1 = 0 := by
          linear_combination hsq2
        rw [hq, mul_zero]
      · norm_num
      · have hq : (-1 - Real.sqrt 2) ^ 2 + 2 * (-1 - Real.sqrt 2) - 1 = 0 := by
          linear_combination hsq2
        rw [hq, mul_zero]
    ext ⟨r, hr⟩
    interval_cases r <;>
      simp only [coxeterBlockMul, blockEigVec, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        Fin.val_zero, Fin.val_one, Fin.val_two]
    · ring
    · ring
    · ring
    · linear_combination (blockEigVal j t ^ 3 - 2 * blockEigVal j t) * hs1 -
        (blockEigVal j t ^ 2 - 1) * hs2 + blockEigVal j t * hs3 - hpoly

private lemma blockEigVec_ne_zero (j : Fin 7) (t : Fin 4) : blockEigVec j t ≠ 0 := by
  by_cases hj : j = 0
  · subst hj
    intro h0
    have hzero : blockEigVec 0 t 0 = 0 := congrFun h0 0
    rcases t with ⟨t, ht⟩
    interval_cases t <;> simp [blockEigVec] at hzero
  · have hj1 : 1 ≤ SimpleGraph.cycleFourierFreq 7 j := by
      rw [SimpleGraph.cycleFourierFreq_apply]
      split_ifs <;> [exact Nat.pos_of_ne_zero (fun h0 ↦ hj (Fin.ext h0)); omega]
    have hj3 : SimpleGraph.cycleFourierFreq 7 j ≤ 3 := by
      rw [SimpleGraph.cycleFourierFreq_apply]
      split_ifs <;> omega
    obtain ⟨hs1, hs2, -⟩ := cFreq_symm_identities hj1 hj3
    have hsum : blockEigVec j t 0 + blockEigVec j t 1 + blockEigVec j t 2 =
        3 * blockEigVal j t ^ 2 + 2 * blockEigVal j t - 2 := by
      simp only [blockEigVec, hj, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
      linear_combination -2 * blockEigVal j t * hs1 + hs2
    intro h0
    have hquad : 3 * blockEigVal j t ^ 2 + 2 * blockEigVal j t - 2 = 0 := by
      rw [← hsum, h0]; simp
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rcases t with ⟨t, ht⟩
    interval_cases t <;> simp only [blockEigVal, hj, ↓reduceIte] at hquad
    · norm_num at hquad
    · have h4 : 4 * Real.sqrt 2 = 5 := by linear_combination 3 * hsq2 - hquad
      have hsq : (4 * Real.sqrt 2) ^ 2 = 5 ^ 2 := congrArg (· ^ 2) h4
      nlinarith
    · norm_num at hquad
    · nlinarith

private noncomputable def coxeterTensorVec (j : Fin 7) (t : Fin 4) : Fin 7 × Fin 4 → ℝ :=
  fun x ↦ SimpleGraph.cycleFourierVec 7 j x.1 * blockEigVec j t x.2

private lemma adjMatrix_mulVec_coxeterTensorVec (j : Fin 7) (t : Fin 4) :
    coxeterGraph.adjMatrix ℝ *ᵥ coxeterTensorVec j t =
      blockEigVal j t • coxeterTensorVec j t := by
  have h1 : ∀ u : Fin 7, SimpleGraph.cycleFourierVec 7 j (u + 1) +
      SimpleGraph.cycleFourierVec 7 j (u - 1) =
      cFreq (SimpleGraph.cycleFourierFreq 7 j) 1 * SimpleGraph.cycleFourierVec 7 j u :=
    fun u ↦ cycleFourierVec_shift_sum j (m := 1) (by decide) u
  have h2 : ∀ u : Fin 7, SimpleGraph.cycleFourierVec 7 j (u + 2) +
      SimpleGraph.cycleFourierVec 7 j (u - 2) =
      cFreq (SimpleGraph.cycleFourierFreq 7 j) 2 * SimpleGraph.cycleFourierVec 7 j u :=
    fun u ↦ cycleFourierVec_shift_sum j (m := 2) (by decide) u
  have h3 : ∀ u : Fin 7, SimpleGraph.cycleFourierVec 7 j (u + 3) +
      SimpleGraph.cycleFourierVec 7 j (u - 3) =
      cFreq (SimpleGraph.cycleFourierFreq 7 j) 3 * SimpleGraph.cycleFourierVec 7 j u :=
    fun u ↦ cycleFourierVec_shift_sum j (m := 3) (by decide) u
  change coxeterGraph.adjMatrix ℝ *ᵥ
      (fun x ↦ SimpleGraph.cycleFourierVec 7 j x.1 * blockEigVec j t x.2) = _
  rw [adjMatrix_mulVec_coxeterTensor _ _ _ _ _ h1 h2 h3, coxeterBlockMul_blockEigVec]
  ext ⟨u, r⟩
  simp only [coxeterTensorVec, Pi.smul_apply, smul_eq_mul]
  ring

private lemma blockEigVec_zero_dot_ne {t₁ t₂ : Fin 4} (ht : t₁ ≠ t₂) :
    blockEigVec 0 t₁ ⬝ᵥ blockEigVec 0 t₂ = 0 := by
  rcases t₁ with ⟨t₁, ht₁⟩; rcases t₂ with ⟨t₂, ht₂⟩
  have hne : t₁ ≠ t₂ := fun h ↦ ht (Fin.ext h)
  rw [dotProduct, Fin.sum_univ_four]
  interval_cases t₁ <;> interval_cases t₂ <;> first
    | exact absurd rfl hne
    | (simp [blockEigVec]; done)
    | (simp [blockEigVec]; norm_num)

private lemma blockEigVal_ne_of_ne_zero {j : Fin 7} (hj : j ≠ 0) {t₁ t₂ : Fin 4}
    (ht : t₁ ≠ t₂) : blockEigVal j t₁ ≠ blockEigVal j t₂ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  rcases t₁ with ⟨t₁, ht₁⟩; rcases t₂ with ⟨t₂, ht₂⟩
  have hne : t₁ ≠ t₂ := fun h ↦ ht (Fin.ext h)
  interval_cases t₁ <;> interval_cases t₂ <;> first
    | exact absurd rfl hne
    | (simp only [blockEigVal, hj, ↓reduceIte]; intro heq; nlinarith)

private lemma dotProduct_coxeterTensorVec_pos (j : Fin 7) (t : Fin 4) :
    0 < coxeterTensorVec j t ⬝ᵥ coxeterTensorVec j t := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hfact : ∑ a : Fin 7, ∑ b : Fin 4, coxeterTensorVec j t (a, b) * coxeterTensorVec j t (a, b) =
      (⇑(SimpleGraph.cycleFourierVec 7 j) ⬝ᵥ ⇑(SimpleGraph.cycleFourierVec 7 j)) *
        (blockEigVec j t ⬝ᵥ blockEigVec j t) := by
    simp only [coxeterTensorVec, dotProduct]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hfact, SimpleGraph.dotProduct_cycleFourierVec j j]
  simp only [↓reduceIte]
  have hf_pos : 0 < if j.val = 0 ∨ 2 * j.val = 7 then (7 : ℝ) else (7 : ℝ) / 2 := by
    split_ifs <;> norm_num
  have hb_pos : 0 < blockEigVec j t ⬝ᵥ blockEigVec j t := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (blockEigVec_ne_zero j t)
    exact Finset.sum_pos' (fun r _ ↦ mul_self_nonneg _)
      ⟨r₀, Finset.mem_univ r₀, mul_self_pos.mpr hr₀⟩
  exact mul_pos hf_pos hb_pos

private lemma dotProduct_coxeterTensorVec_eq_zero {j₁ j₂ : Fin 7} {t₁ t₂ : Fin 4}
    (hne : (j₁, t₁) ≠ (j₂, t₂)) :
    coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₂ t₂ = 0 := by
  have hfact : coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₂ t₂ =
      (⇑(SimpleGraph.cycleFourierVec 7 j₁) ⬝ᵥ ⇑(SimpleGraph.cycleFourierVec 7 j₂)) *
        (blockEigVec j₁ t₁ ⬝ᵥ blockEigVec j₂ t₂) := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [coxeterTensorVec, dotProduct]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  by_cases hj : j₁ = j₂
  · subst hj
    have ht : t₁ ≠ t₂ := fun h ↦ hne (congrArg (j₁, ·) h)
    by_cases hj0 : j₁ = 0
    · subst hj0; rw [hfact, blockEigVec_zero_dot_ne ht, mul_zero]
    · have heig1 := adjMatrix_mulVec_coxeterTensorVec j₁ t₁
      have heig2 := adjMatrix_mulVec_coxeterTensorVec j₁ t₂
      have hcomm : blockEigVal j₁ t₁ * (coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₁ t₂) =
          blockEigVal j₁ t₂ * (coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₁ t₂) := by
        calc blockEigVal j₁ t₁ * (coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₁ t₂)
            = (coxeterGraph.adjMatrix ℝ *ᵥ coxeterTensorVec j₁ t₁) ⬝ᵥ
                coxeterTensorVec j₁ t₂ := by rw [heig1, smul_dotProduct, smul_eq_mul]
          _ = coxeterTensorVec j₁ t₂ ⬝ᵥ
                (coxeterGraph.adjMatrix ℝ *ᵥ coxeterTensorVec j₁ t₁) := dotProduct_comm _ _
          _ = coxeterTensorVec j₁ t₁ ⬝ᵥ
                (coxeterGraph.adjMatrix ℝ *ᵥ coxeterTensorVec j₁ t₂) :=
              (coxeterGraph.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm
          _ = blockEigVal j₁ t₂ * (coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₁ t₂) := by
              rw [heig2, dotProduct_smul, smul_eq_mul]
      have hsub : (blockEigVal j₁ t₁ - blockEigVal j₁ t₂) *
          (coxeterTensorVec j₁ t₁ ⬝ᵥ coxeterTensorVec j₁ t₂) = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (blockEigVal_ne_of_ne_zero hj0 ht))
  · rw [hfact, SimpleGraph.dotProduct_cycleFourierVec j₁ j₂]
    simp [hj]

private noncomputable def coxeterEigBasis :
    OrthonormalBasis (Fin 7 × Fin 4) ℝ (EuclideanSpace ℝ (Fin 7 × Fin 4)) :=
  let sc : Fin 7 × Fin 4 → ℝ := fun p ↦
    1 / Real.sqrt (coxeterTensorVec p.1 p.2 ⬝ᵥ coxeterTensorVec p.1 p.2)
  let v : Fin 7 × Fin 4 → EuclideanSpace ℝ (Fin 7 × Fin 4) := fun p ↦
    sc p • WithLp.toLp 2 (coxeterTensorVec p.1 p.2)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro p q
    have hp_pos : 0 < coxeterTensorVec p.1 p.2 ⬝ᵥ coxeterTensorVec p.1 p.2 :=
      dotProduct_coxeterTensorVec_pos p.1 p.2
    dsimp [v]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    change sc p * (sc q * (coxeterTensorVec p.1 p.2 ⬝ᵥ coxeterTensorVec q.1 q.2)) =
      if p = q then 1 else 0
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, sc, ← mul_assoc, one_div_mul_one_div,
        Real.mul_self_sqrt hp_pos.le]
      field_simp [hp_pos.ne']
    · simp only [hpq, ↓reduceIte, dotProduct_coxeterTensorVec_eq_zero hpq, mul_zero]
  OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

private lemma coxeterEigBasis_apply (p : Fin 7 × Fin 4) :
    coxeterEigBasis p =
      (1 / Real.sqrt (coxeterTensorVec p.1 p.2 ⬝ᵥ coxeterTensorVec p.1 p.2)) •
        WithLp.toLp 2 (coxeterTensorVec p.1 p.2) := by
  dsimp [coxeterEigBasis]; rw [OrthonormalBasis.coe_mk]

private lemma adjMatrix_mulVec_coxeterEigBasis (p : Fin 7 × Fin 4) :
    coxeterGraph.adjMatrix ℝ *ᵥ ⇑(coxeterEigBasis p) =
      blockEigVal p.1 p.2 • ⇑(coxeterEigBasis p) := by
  rw [coxeterEigBasis_apply]
  change coxeterGraph.adjMatrix ℝ *ᵥ
      ((1 / Real.sqrt (coxeterTensorVec p.1 p.2 ⬝ᵥ coxeterTensorVec p.1 p.2)) •
        coxeterTensorVec p.1 p.2) =
    blockEigVal p.1 p.2 •
      ((1 / Real.sqrt (coxeterTensorVec p.1 p.2 ⬝ᵥ coxeterTensorVec p.1 p.2)) •
        coxeterTensorVec p.1 p.2)
  rw [Matrix.mulVec_smul, adjMatrix_mulVec_coxeterTensorVec, smul_comm]

private lemma coxeterGraph_eigenspace_eq_span (θ : ℝ) :
    coxeterGraph.eigenspace θ =
      Submodule.span ℝ {x : Fin 7 × Fin 4 → ℝ |
        ∃ p : Fin 7 × Fin 4, blockEigVal p.1 p.2 = θ ∧ ⇑(coxeterEigBasis p) = x} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · let y : EuclideanSpace ℝ (Fin 7 × Fin 4) := WithLp.toLp 2 x
    have hAx : coxeterGraph.adjMatrix ℝ *ᵥ x = θ • x :=
      (coxeterGraph.mem_eigenspace_iff θ x).mp hx
    have hcoeff : ∀ p : Fin 7 × Fin 4,
        blockEigVal p.1 p.2 ≠ θ → coxeterEigBasis.repr y p = 0 := fun p hne ↦ by
      have h1 : blockEigVal p.1 p.2 * coxeterEigBasis.repr y p =
          θ * coxeterEigBasis.repr y p := by
        rw [coxeterEigBasis.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, y]
        calc blockEigVal p.1 p.2 * (x ⬝ᵥ ⇑(coxeterEigBasis p))
            = (blockEigVal p.1 p.2 • ⇑(coxeterEigBasis p)) ⬝ᵥ x := by
                rw [dotProduct_comm, smul_dotProduct, smul_eq_mul]
          _ = (coxeterGraph.adjMatrix ℝ *ᵥ ⇑(coxeterEigBasis p)) ⬝ᵥ x := by
                rw [adjMatrix_mulVec_coxeterEigBasis]
          _ = x ⬝ᵥ (coxeterGraph.adjMatrix ℝ *ᵥ ⇑(coxeterEigBasis p)) := dotProduct_comm _ _
          _ = ⇑(coxeterEigBasis p) ⬝ᵥ (coxeterGraph.adjMatrix ℝ *ᵥ x) :=
              (coxeterGraph.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm
          _ = θ * (x ⬝ᵥ ⇑(coxeterEigBasis p)) := by
              rw [hAx, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      by_contra h0
      exact hne (mul_right_cancel₀ h0 h1)
    have hrep := congrArg WithLp.ofLp (coxeterEigBasis.sum_repr y).symm
    change x = ∑ p : Fin 7 × Fin 4, (coxeterEigBasis.repr y).ofLp p • ⇑(coxeterEigBasis p) at hrep
    rw [hrep]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp : blockEigVal p.1 p.2 = θ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    · have hc : (coxeterEigBasis.repr y).ofLp p = 0 := hcoeff p hp
      rw [hc, zero_smul]; exact Submodule.zero_mem _
  · rintro x ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, coxeterGraph.mem_eigenspace_iff, adjMatrix_mulVec_coxeterEigBasis, hp]

/-- Exact eigenvalue multiplicity formula for `coxeterGraph`:
`coxeterGraph.eigenvalueMultiplicity θ = #{p : Fin 7 × Fin 4 | blockEigVal p.1 p.2 = θ}`. -/
private theorem coxeterGraph_eigenvalueMultiplicity_eq_card (θ : ℝ) :
    coxeterGraph.eigenvalueMultiplicity θ =
      (Finset.univ.filter fun p : Fin 7 × Fin 4 ↦ blockEigVal p.1 p.2 = θ).card := by
  classical
  rw [← coxeterGraph.finrank_eigenspace_eq_eigenvalueMultiplicity,
    coxeterGraph_eigenspace_eq_span]
  have hv_ortho : Orthonormal ℝ (fun s : {p : Fin 7 × Fin 4 // blockEigVal p.1 p.2 = θ} ↦
      coxeterEigBasis s.1) := by
    rw [orthonormal_iff_ite]; intro a b
    by_cases hab : a = b
    · subst hab; simp [coxeterEigBasis.orthonormal.1 a.1]
    · simp [hab, coxeterEigBasis.orthonormal.2 (Subtype.coe_injective.ne hab)]
  have hv_lin : LinearIndependent ℝ (fun s : {p : Fin 7 × Fin 4 // blockEigVal p.1 p.2 = θ} ↦
      ⇑(coxeterEigBasis s.1)) :=
    (LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 7 × Fin 4 → ℝ)).toLinearMap
      (LinearEquiv.ker _)).mpr hv_ortho.linearIndependent
  have hset : {x : Fin 7 × Fin 4 → ℝ |
        ∃ p : Fin 7 × Fin 4, blockEigVal p.1 p.2 = θ ∧ ⇑(coxeterEigBasis p) = x} =
      Set.range (fun s : {p : Fin 7 × Fin 4 // blockEigVal p.1 p.2 = θ} ↦
        ⇑(coxeterEigBasis s.1)) := by
    ext x; simp
  rw [hset, finrank_span_eq_card hv_lin]
  exact Fintype.card_subtype _

private lemma sqrt2_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma coxeter_distinct_five :
    (3 : ℝ) > 2 ∧ (2 : ℝ) > Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 > -1 ∧
      (-1 : ℝ) > -1 - Real.sqrt 2 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  refine ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-- Multiplicity `m(3) = 1` in `coxeterGraph`. -/
theorem coxeterGraph_eigenvalueMultiplicity_three :
    coxeterGraph.eigenvalueMultiplicity 3 = 1 := by
  rw [coxeterGraph_eigenvalueMultiplicity_eq_card]
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have heq : (Finset.univ.filter fun p : Fin 7 × Fin 4 ↦ blockEigVal p.1 p.2 = 3) =
      {(0, 0)} := by
    ext ⟨j, ⟨t, ht⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
    by_cases hj : j = 0
    · subst hj
      interval_cases t <;> first
        | (simp [blockEigVal]; done)
        | (simp [blockEigVal]; norm_num)
    · interval_cases t <;> simp only [blockEigVal, hj, ↓reduceIte] <;>
        constructor <;> intro h <;> first | exact h.1.elim | linarith
  rw [heq, Finset.card_singleton]

/-- Multiplicity `m(2) = 8` in `coxeterGraph`. -/
theorem coxeterGraph_eigenvalueMultiplicity_two :
    coxeterGraph.eigenvalueMultiplicity 2 = 8 := by
  rw [coxeterGraph_eigenvalueMultiplicity_eq_card]
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have heq : (Finset.univ.filter fun p : Fin 7 × Fin 4 ↦ blockEigVal p.1 p.2 = 2) =
      {(0, 1), (0, 2)} ∪ (Finset.univ.filter (fun j : Fin 7 ↦ j ≠ 0)).image (fun j ↦ (j, 0)) := by
    ext ⟨j, ⟨t, ht⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Prod.ext_iff]
    by_cases hj : j = 0
    · subst hj
      interval_cases t <;> first
        | (simp [blockEigVal, Fin.ext_iff]; done)
        | (simp [blockEigVal, Fin.ext_iff]; norm_num)
    · interval_cases t <;> simp [blockEigVal, hj, Fin.ext_iff] <;> linarith
  have hdisj : Disjoint ({(0, 1), (0, 2)} : Finset (Fin 7 × Fin 4))
      ((Finset.univ.filter (fun j : Fin 7 ↦ j ≠ 0)).image (fun j ↦ (j, 0))) := by
    rw [Finset.disjoint_left]
    rintro ⟨j, t⟩ hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hp1
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hp2
    obtain ⟨j', hj', rfl, rfl⟩ := hp2
    rcases hp1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hj' rfl
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_pair (by decide),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
  have hc6 : (Finset.univ.filter fun j : Fin 7 ↦ j ≠ 0).card = 6 := by decide
  rw [hc6]

/-- Multiplicity `m(√2 - 1) = 6` in `coxeterGraph`. -/
theorem coxeterGraph_eigenvalueMultiplicity_sqrt2_sub_one :
    coxeterGraph.eigenvalueMultiplicity (Real.sqrt 2 - 1) = 6 := by
  rw [coxeterGraph_eigenvalueMultiplicity_eq_card]
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have heq : (Finset.univ.filter fun p : Fin 7 × Fin 4 ↦
        blockEigVal p.1 p.2 = Real.sqrt 2 - 1) =
      (Finset.univ.filter (fun j : Fin 7 ↦ j ≠ 0)).image (fun j ↦ (j, 1)) := by
    ext ⟨j, ⟨t, ht⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.ext_iff]
    by_cases hj : j = 0
    · subst hj
      interval_cases t <;> simp [blockEigVal] <;> linarith
    · interval_cases t <;> simp [blockEigVal, hj, Fin.ext_iff] <;> linarith
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
  decide

/-- Multiplicity `m(-1) = 7` in `coxeterGraph`. -/
theorem coxeterGraph_eigenvalueMultiplicity_neg_one :
    coxeterGraph.eigenvalueMultiplicity (-1) = 7 := by
  rw [coxeterGraph_eigenvalueMultiplicity_eq_card]
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have heq : (Finset.univ.filter fun p : Fin 7 × Fin 4 ↦ blockEigVal p.1 p.2 = -1) =
      insert (0, 3) ((Finset.univ.filter (fun j : Fin 7 ↦ j ≠ 0)).image (fun j ↦ (j, 2))) := by
    ext ⟨j, ⟨t, ht⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Prod.ext_iff]
    by_cases hj : j = 0
    · subst hj
      interval_cases t <;> first
        | (simp [blockEigVal, Fin.ext_iff]; done)
        | (simp [blockEigVal, Fin.ext_iff]; norm_num)
    · interval_cases t <;> simp [blockEigVal, hj, Fin.ext_iff]; linarith
  have hnot : (0, (3 : Fin 4)) ∉
      (Finset.univ.filter (fun j : Fin 7 ↦ j ≠ 0)).image (fun j ↦ (j, 2)) := by
    simp
  rw [heq, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
  have hc6 : (Finset.univ.filter fun j : Fin 7 ↦ j ≠ 0).card = 6 := by decide
  rw [hc6]

/-- Multiplicity `m(-1 - √2) = 6` in `coxeterGraph`. -/
theorem coxeterGraph_eigenvalueMultiplicity_neg_one_sub_sqrt2 :
    coxeterGraph.eigenvalueMultiplicity (-1 - Real.sqrt 2) = 6 := by
  rw [coxeterGraph_eigenvalueMultiplicity_eq_card]
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have heq : (Finset.univ.filter fun p : Fin 7 × Fin 4 ↦
        blockEigVal p.1 p.2 = -1 - Real.sqrt 2) =
      (Finset.univ.filter (fun j : Fin 7 ↦ j ≠ 0)).image (fun j ↦ (j, 3)) := by
    ext ⟨j, ⟨t, ht⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.ext_iff]
    by_cases hj : j = 0
    · subst hj
      interval_cases t <;> simp [blockEigVal] <;> linarith
    · interval_cases t <;> simp [blockEigVal, hj, Fin.ext_iff] <;> linarith
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
  decide

/-- Any scalar outside `{3, 2, √2 - 1, -1, -1 - √2}` has multiplicity `0` in `coxeterGraph`. -/
theorem coxeterGraph_eigenvalueMultiplicity_eq_zero {θ : ℝ}
    (h3 : θ ≠ 3) (h2 : θ ≠ 2) (hs : θ ≠ Real.sqrt 2 - 1) (hm1 : θ ≠ -1)
    (hms : θ ≠ -1 - Real.sqrt 2) :
    coxeterGraph.eigenvalueMultiplicity θ = 0 := by
  rw [coxeterGraph_eigenvalueMultiplicity_eq_card, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro ⟨j, ⟨t, ht⟩⟩ _ heq
  by_cases hj : j = 0
  · subst hj
    interval_cases t <;> simp [blockEigVal] at heq <;>
      exact absurd heq.symm (by first | exact h3 | exact h2 | exact hm1)
  · interval_cases t <;> simp [blockEigVal, hj] at heq <;>
      exact absurd heq.symm (by first | exact h2 | exact hs | exact hm1 | exact hms)

/-- The finite set of distinct eigenvalues of `coxeterGraph` is `{3, 2, √2 - 1, -1, -1 - √2}`. -/
theorem coxeterGraph_distinctEigenvalueFinset :
    distinctEigenvalueFinset coxeterGraph =
      {3, 2, Real.sqrt 2 - 1, -1, -1 - Real.sqrt 2} := by
  ext θ
  rw [mem_distinctEigenvalueFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    obtain ⟨h3, h2, hs, hm1, hms⟩ := hnot
    rw [coxeterGraph_eigenvalueMultiplicity_eq_zero h3 h2 hs hm1 hms] at hpos
    exact (lt_irrefl 0) hpos
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · rw [coxeterGraph_eigenvalueMultiplicity_three]; decide
    · rw [coxeterGraph_eigenvalueMultiplicity_two]; decide
    · rw [coxeterGraph_eigenvalueMultiplicity_sqrt2_sub_one]; decide
    · rw [coxeterGraph_eigenvalueMultiplicity_neg_one]; decide
    · rw [coxeterGraph_eigenvalueMultiplicity_neg_one_sub_sqrt2]; decide

/-- `coxeterGraph` has exactly `5` distinct eigenvalues. -/
theorem coxeterGraph_numDistinctEigenvalues : numDistinctEigenvalues coxeterGraph = 5 := by
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have h1 : (-1 : ℝ) ∉ ({-1 - Real.sqrt 2} : Finset ℝ) := by
    simp only [Finset.mem_singleton]; linarith
  have h2 : Real.sqrt 2 - 1 ∉ ({-1, -1 - Real.sqrt 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> linarith
  have h3 : (2 : ℝ) ∉ ({Real.sqrt 2 - 1, -1, -1 - Real.sqrt 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h4 : (3 : ℝ) ∉ ({2, Real.sqrt 2 - 1, -1, -1 - Real.sqrt 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [numDistinctEigenvalues_def, coxeterGraph_distinctEigenvalueFinset,
    Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h3,
    Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]

/-- Explicit ordered distinct eigenvalues of `coxeterGraph`:
`3 > 2 > √2 - 1 > -1 > -1 - √2`. -/
theorem coxeterGraph_distinctEigenvalues :
    ∀ i : Fin (numDistinctEigenvalues coxeterGraph),
      distinctEigenvalues coxeterGraph i =
        ![3, 2, Real.sqrt 2 - 1, -1, -1 - Real.sqrt 2]
          (i.cast coxeterGraph_numDistinctEigenvalues) := by
  have hd : numDistinctEigenvalues coxeterGraph = 5 := coxeterGraph_numDistinctEigenvalues
  let v : Fin 5 → ℝ := ![3, 2, Real.sqrt 2 - 1, -1, -1 - Real.sqrt 2]
  let w : Fin (numDistinctEigenvalues coxeterGraph) → ℝ := fun i ↦ v (i.cast hd)
  obtain ⟨h32, h2s, hs1, h1s⟩ := coxeter_distinct_five
  have hv_anti : StrictAnti v := Fin.strictAnti_iff_succ_lt.mpr fun ⟨k, hk⟩ ↦ by
    interval_cases k <;> simp [v] <;> linarith
  have hw_anti : StrictAnti w := fun a b hab ↦ hv_anti (Fin.mk_lt_mk.mpr hab)
  have hv_mem : ∀ k : Fin 5, v k ∈ distinctEigenvalueFinset coxeterGraph := fun ⟨k, hk⟩ ↦ by
    rw [coxeterGraph_distinctEigenvalueFinset]
    interval_cases k <;> simp [v]
  have hw_mem : ∀ i, w i ∈ distinctEigenvalueFinset coxeterGraph := fun i ↦ hv_mem (i.cast hd)
  let e : Fin (numDistinctEigenvalues coxeterGraph) ≃ Fin (numDistinctEigenvalues coxeterGraph) :=
    Equiv.ofBijective
      (fun i ↦ Classical.choose (mem_distinctEigenvalueFinset_iff_exists.mp (hw_mem i)))
      ((Finite.injective_iff_bijective).mp fun i j hij ↦ by
        have hi := Classical.choose_spec (mem_distinctEigenvalueFinset_iff_exists.mp (hw_mem i))
        have hj := Classical.choose_spec (mem_distinctEigenvalueFinset_iff_exists.mp (hw_mem j))
        have hwi : w i = w j := by rw [← hi, hij, hj]
        exact hw_anti.injective hwi)
  have he_eq : ∀ i, distinctEigenvalues coxeterGraph (e i) = w i := fun i ↦
    Classical.choose_spec (mem_distinctEigenvalueFinset_iff_exists.mp (hw_mem i))
  have he_mono : StrictMono e := fun i j hij ↦
    (distinctEigenvalues_strictAnti coxeterGraph).lt_iff_gt.mp (by
      rw [he_eq i, he_eq j]; exact hw_anti hij)
  have hid : e = Equiv.refl _ := by
    ext i
    have hset : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues coxeterGraph) ↦
        j < i).map e.toEmbedding =
        Finset.univ.filter fun k : Fin (numDistinctEigenvalues coxeterGraph) ↦ k < e i := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact he_mono hj
      · intro hk
        refine ⟨e.symm k, he_mono.lt_iff_lt.mp ?_, e.apply_symm_apply k⟩
        simpa [Equiv.apply_symm_apply] using hk
    have hcard := congrArg Finset.card hset
    rw [Finset.card_map] at hcard
    have hl : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues coxeterGraph) ↦
        j < i) = Finset.Iio i := by ext; simp
    have hr : (Finset.univ.filter fun k : Fin (numDistinctEigenvalues coxeterGraph) ↦
        k < e i) = Finset.Iio (e i) := by ext; simp
    rw [hl, hr, Fin.card_Iio, Fin.card_Iio] at hcard
    exact hcard.symm
  intro i
  have he := he_eq i
  rw [hid, Equiv.refl_apply] at he
  exact he

end CoxeterSpectrum

/-! ### 3. Vertex-Transitivity and Partial Walk-Regularity of `coxeterGraph` -/

section CoxeterWalkRegular

private def coxeterSwapFun (x : Fin 7 × Fin 4) : Fin 7 × Fin 4 :=
  match x.1.val, x.2.val with
  | 0, 0 => (0, 3) | 0, 1 => (1, 0) | 0, 2 => (6, 0) | 0, _ => (0, 0)
  | 1, 0 => (0, 1) | 1, 1 => (3, 1) | 1, 2 => (5, 3) | 1, _ => (5, 1)
  | 2, 0 => (2, 1) | 2, 1 => (2, 0) | 2, 2 => (2, 2) | 2, _ => (2, 3)
  | 3, 0 => (4, 1) | 3, 1 => (1, 1) | 3, 2 => (6, 3) | 3, _ => (6, 1)
  | 4, 0 => (4, 3) | 4, 1 => (3, 0) | 4, 2 => (5, 0) | 4, _ => (4, 0)
  | 5, 0 => (4, 2) | 5, 1 => (1, 3) | 5, 2 => (5, 2) | 5, _ => (1, 2)
  | _, 0 => (0, 2) | _, 1 => (3, 3) | _, 2 => (6, 2) | _, _ => (3, 2)

private lemma coxeterSwapFun_invol :
    ∀ x : Fin 7 × Fin 4, coxeterSwapFun (coxeterSwapFun x) = x := by
  decide

private lemma coxeterSwapFun_adj :
    ∀ u v : Fin 7 × Fin 4,
      coxeterGraph.Adj (coxeterSwapFun u) (coxeterSwapFun v) ↔ coxeterGraph.Adj u v := by
  decide

private def coxeterSwapIso : coxeterGraph ≃g coxeterGraph where
  toFun := coxeterSwapFun
  invFun := coxeterSwapFun
  left_inv := coxeterSwapFun_invol
  right_inv := coxeterSwapFun_invol
  map_rel_iff' := by intro u v; exact coxeterSwapFun_adj u v

private def coxeterToZero (u : Fin 7 × Fin 4) : coxeterGraph ≃g coxeterGraph :=
  let s := coxeterShiftIso (-u.1)
  match u.2.val with
  | 0 => s
  | 1 => s.trans coxeterMul2Iso.symm
  | 2 => s.trans coxeterMul2Iso
  | _ => s.trans coxeterSwapIso

private lemma coxeterToZero_apply (u : Fin 7 × Fin 4) : coxeterToZero u u = (0, 0) := by
  rcases u with ⟨i, ⟨r, hr⟩⟩
  interval_cases r <;> simp [coxeterToZero, coxeterShiftIso, coxeterMul2Iso, coxeterMul2Fun,
    coxeterMul2Inv, coxeterSwapIso, coxeterSwapFun]

/-- `coxeterGraph` is vertex-transitive. -/
theorem coxeterGraph_vertexTransitive (u v : Fin 7 × Fin 4) :
    ∃ e : coxeterGraph ≃g coxeterGraph, e u = v :=
  ⟨(coxeterToZero u).trans (coxeterToZero v).symm, by
    rw [RelIso.trans_apply, coxeterToZero_apply, ← coxeterToZero_apply v]
    exact (coxeterToZero v).symm_apply_apply v⟩

/-- `coxeterGraph` is `k`-partially walk-regular for every `k : ℕ`. -/
theorem coxeterGraph_isPartiallyWalkRegular (k : ℕ) :
    coxeterGraph.IsPartiallyWalkRegular k :=
  coxeterGraph.isPartiallyWalkRegular_of_forall_exists_iso coxeterGraph_vertexTransitive k

end CoxeterWalkRegular

end Papers.arxiv_2510_16151
