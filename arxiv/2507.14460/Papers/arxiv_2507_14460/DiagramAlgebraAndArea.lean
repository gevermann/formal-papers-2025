module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2507_14460.ContinuousDiagrams

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous Diagram Algebra and Geometric Partial Order

This module formalizes Propositions 11–13 (Section 5) of Rafael Díaz, *A Continuous Analogue for
Young Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`, lines 458–566) in Lean 4 with standard Lean
axioms:

- **Graded convex monoid & quotient monoid (Proposition 11)**: `directedPathConcat`,
  `GradedDiagram`, `instMonoidGradedDiagram`, `gradedDiagramGrade_mul` (Proposition 11a),
  `diagramArea_directedPathConcat` (Proposition 11b), `directedPathConcat_coord`
  (Proposition 11c), `directedPathConcat_convexComb` (Proposition 11d), quotient invariants
  (`continuousDiagramWidth`, `continuousDiagramHeight`, `continuousDiagramArea`),
  `instMonoidContinuousDiagram`, and the quotient area cocycle `continuousDiagramArea_mul`.
- **Geometric partial order (Proposition 12)**: `instPreorderGradedDiagram`,
  `instPartialOrderContinuousDiagram`, `instOrderBotContinuousDiagram` (Proposition 12a),
  `diagramLe_iff_corners` / `diagramLe_iff_exists_rect` (Proposition 12b),
  `diagramArea_mono_of_subset` / `gradedDiagramArea_mono` / `continuousDiagramArea_mono`
  (Proposition 12c).
- **Order-preserving concatenation & non-vacuity (Proposition 13)**:
  `diagramLe_iff_subset_of_height_eq`, `diagramLe_concat_right` / `diagramLe_concat_left`,
  `diagramLe_concat_right_graded` / `diagramLe_concat_left_graded`,
  `continuousDiagram_concat_mono_right` / `continuousDiagram_concat_mono_left` (Proposition 13),
  and `nonvacuity_continuousDiagram_monoid_and_area`.

## Formalization Notes

- Proposition 13 (`cafd.tex`, lines 552–559): the codomains of $(\ )\ast q$ and $r\ast(\ )$ on
  $\mathrm{D}_n(x, y)$ for $r \in \mathrm{D}_l(w, x)$ and $q \in \mathrm{D}_m(y, z)$ are listed
  as $\mathrm{D}_{n+m}(x, z)$ and $\mathrm{D}_{l+n}(w, y)$ instead of
  $\mathrm{D}_{n+m}(x + y, y + z)$ and $\mathrm{D}_{l+n}(w + x, x + y)$ (or, for
  $r \in \mathrm{D}_l(w, z')$, $\mathrm{D}_{l+n}(w + x, z' + y)$); see
  `erratum_prop13_codomain_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2507_14460

open Set
open scoped Pointwise

/-! ### Graded Convex Monoid and Geometric Partial Order -/

/-- Concatenation $p * q \in \mathrm{P}_{n+m}(x+w, y+z)$ of two east-north directed paths. -/
def directedPathConcat {n m : ℕ} {x y w z : ℝ} (p : DirectedPath n x y) (q : DirectedPath m w z) :
    DirectedPath (n + m) (x + w) (y + z) where
  pts k :=
    if hk : k.val ≤ 2 * n then p.pts ⟨k.val, by omega⟩
    else (x + (q.pts ⟨k.val - 2 * n, by omega⟩).1, y + (q.pts ⟨k.val - 2 * n, by omega⟩).2)
  pts_nonneg k := by
    have hxy := p.pts_nonneg (Fin.last (2 * n)); rw [p.pts_last] at hxy
    split_ifs with hk
    · exact p.pts_nonneg _
    · exact ⟨add_nonneg hxy.1 (q.pts_nonneg _).1, add_nonneg hxy.2 (q.pts_nonneg _).2⟩
  pts_zero := by simp [p.pts_zero]
  pts_last := by
    by_cases hm : m = 0
    · subst hm
      have hq0 : (w, z) = (0, 0) :=
        q.pts_last.symm.trans
          ((show Fin.last (2 * 0) = (0 : Fin (2 * 0 + 1)) from rfl) ▸ q.pts_zero)
      split_ifs with h
      · have hpl : (⟨(Fin.last (2 * (n + 0))).val, by omega⟩ : Fin (2 * n + 1)) =
            Fin.last (2 * n) := Fin.ext (by simp)
        rw [hpl, p.pts_last, (Prod.mk.inj hq0).1, (Prod.mk.inj hq0).2, add_zero, add_zero]
      · exfalso; simp at h
    · split_ifs with h
      · exfalso; simp at h; omega
      · have hql : (⟨(Fin.last (2 * (n + m))).val - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
            Fin.last (2 * m) := Fin.ext (by simp; omega)
        rw [hql, q.pts_last]
  east_step i := by
    have hi_lt : i.val < n + m := i.isLt
    dsimp only
    split_ifs with h1 h2
    · exact p.east_step ⟨i.val, by omega⟩
    · omega
    · let j : Fin m := ⟨i.val - n, by omega⟩
      have hq1 : (⟨2 * i.val + 1 - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
      have hp_last : (⟨2 * i.val, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
        Fin.ext (by simp; omega)
      rw [hq1, hp_last, p.pts_last]
      obtain ⟨he1, he2⟩ := q.east_step j
      rw [show (⟨2 * j.val, by omega⟩ : Fin (2 * m + 1)) = 0 from Fin.ext (by simp [j]; omega),
        q.pts_zero] at he1 he2
      exact ⟨by simp [he1], by dsimp at he2 ⊢; linarith⟩
    · let j : Fin m := ⟨i.val - n, by omega⟩
      have hq0 : (⟨2 * i.val - 2 * n, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j.val, by omega⟩ :=
        Fin.ext (by simp [j]; omega)
      have hq1 : (⟨2 * i.val + 1 - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hq0, hq1]
      obtain ⟨he1, he2⟩ := q.east_step j
      exact ⟨by simp [he1], by dsimp; linarith⟩
  north_step i := by
    have hi_lt : i.val < n + m := i.isLt
    dsimp only
    split_ifs with h1 h2
    · exact p.north_step ⟨i.val, by omega⟩
    · omega
    · omega
    · let j : Fin m := ⟨i.val - n, by omega⟩
      have hq1 : (⟨2 * i.val + 1 - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
      have hq2 : (⟨2 * i.val + 2 - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * j.val + 2, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hq1, hq2]
      obtain ⟨hn1, hn2⟩ := q.north_step j
      exact ⟨by simp [hn1], by dsimp; linarith⟩

private lemma directedPathX_concat_left {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) {k : ℕ} (hk : k ≤ n) :
    directedPathX (directedPathConcat p q) k = directedPathX p k := by
  by_cases hk0 : k = 0
  · simp [hk0, directedPathX_zero]
  · by_cases hkn : k < n
    · have hkm : k < n + m := by omega
      simp [directedPathX_apply, hkn, hkm, hk0, directedPathConcat, show 2 * k - 1 ≤ 2 * n by omega]
    · obtain rfl : k = n := by omega
      by_cases hm0 : m = 0
      · subst hm0
        have hw0 : w = 0 := (Prod.mk.inj (q.pts_last.symm.trans
          ((show Fin.last (2 * 0) = (0 : Fin (2 * 0 + 1)) from rfl) ▸ q.pts_zero))).1
        simp [hw0, directedPathX_ge p le_rfl, directedPathX_ge _ le_rfl]
      · have hkm : k < k + m := by omega
        have hodd := directedPath_odd_eq p ⟨k - 1, by omega⟩
        rw [show k - 1 + 1 = k by omega] at hodd
        simp [directedPathX_apply, hkm, hk0, directedPathConcat, show 2 * k - 1 ≤ 2 * k by omega,
          (show (⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (k - 1) + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)), hodd]

private lemma directedPathY_concat_left {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) {k : ℕ} (hk : k ≤ n) :
    directedPathY (directedPathConcat p q) k = directedPathY p k := by
  by_cases hk0 : k = 0
  · simp [hk0, directedPathY_zero]
  · by_cases hkn : k < n
    · have hkm : k < n + m := by omega
      simp [directedPathY_apply, hkn, hkm, hk0, directedPathConcat, show 2 * k ≤ 2 * n by omega]
    · obtain rfl : k = n := by omega
      by_cases hm0 : m = 0
      · subst hm0
        have hz0 : z = 0 := (Prod.mk.inj (q.pts_last.symm.trans
          ((show Fin.last (2 * 0) = (0 : Fin (2 * 0 + 1)) from rfl) ▸ q.pts_zero))).2
        simp [hz0, directedPathY_ge p le_rfl, directedPathY_ge _ le_rfl]
      · have hkm : k < k + m := by omega
        simp [directedPathY_apply, hkm, hk0, directedPathConcat,
          (show (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = Fin.last (2 * k) from rfl), p.pts_last]

private lemma directedPathX_concat_right {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) (j : Fin m) :
    directedPathX (directedPathConcat p q) (n + j.val + 1) = x + directedPathX q (j.val + 1) := by
  have hj_lt : j.val < m := j.isLt
  by_cases hjm : j.val + 1 < m
  · have hnm : n + j.val + 1 < n + m := by omega
    simp [directedPathX_apply, hjm, hnm, directedPathConcat,
      show ¬ (2 * (n + j.val + 1) - 1 ≤ 2 * n) by omega,
      (show (⟨2 * (n + j.val + 1) - 1 - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
        ⟨2 * (j.val + 1) - 1, by omega⟩ from Fin.ext (by dsimp; omega))]
  · simp [directedPathX_ge _ (by omega : n + m ≤ n + j.val + 1),
      directedPathX_ge q (by omega : m ≤ j.val + 1)]

private lemma directedPathY_concat_right {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) {j : ℕ} (hj : j ≤ m) :
    directedPathY (directedPathConcat p q) (n + j) = y + directedPathY q j := by
  by_cases hj0 : j = 0
  · simp [hj0, directedPathY_concat_left p q le_rfl, directedPathY_ge p le_rfl, directedPathY_zero]
  · by_cases hjm : j < m
    · have hnm : n + j < n + m := by omega
      simp [directedPathY_apply, hj0, hjm, hnm, directedPathConcat,
        show ¬ (2 * (n + j) ≤ 2 * n) by omega,
        (show (⟨2 * (n + j) - 2 * n, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j, by omega⟩ from
          Fin.ext (by dsimp; omega))]
    · obtain rfl : j = m := by omega
      simp [directedPathY_ge _ le_rfl]

/-- The $\mathbb{N}$-graded space of continuous directed paths / diagrams $\mathrm{P}$ with unit
$\diamond$ (`Sum.inl ()`). -/
abbrev GradedDiagram : Type :=
  Unit ⊕ (Σ (n : ℕ) (x y : ℝ), {_p : DirectedPath (n + 1) x y // 0 ≤ x ∧ 0 ≤ y})

/-- The empty length-zero diagram $\diamond \in \mathrm{D}_0(0, 0)$. -/
def diamond : GradedDiagram := Sum.inl ()

/-- Grade of an element of `GradedDiagram`. -/
def gradedDiagramGrade : GradedDiagram → ℕ
  | Sum.inl () => 0
  | Sum.inr ⟨n, _, _, _⟩ => n + 1

/-- Width of an element of `GradedDiagram`. -/
def gradedDiagramWidth : GradedDiagram → ℝ
  | Sum.inl () => 0
  | Sum.inr ⟨_, x, _, _⟩ => x

/-- Height of an element of `GradedDiagram`. -/
def gradedDiagramHeight : GradedDiagram → ℝ
  | Sum.inl () => 0
  | Sum.inr ⟨_, _, y, _⟩ => y

/-- Area of an element of `GradedDiagram`. -/
def gradedDiagramArea : GradedDiagram → ℝ
  | Sum.inl () => 0
  | Sum.inr ⟨_, _, _, p⟩ => diagramArea p.1

/-- Underlying planar region of an element of `GradedDiagram`. -/
def gradedDiagramRegion : GradedDiagram → Set (ℝ × ℝ)
  | Sum.inl () => {(0, 0)}
  | Sum.inr ⟨_, _, _, p⟩ => diagramRegion p.1

/-- Concatenation product on `GradedDiagram`. -/
def diagramConcat : GradedDiagram → GradedDiagram → GradedDiagram
  | Sum.inl (), d => d
  | d, Sum.inl () => d
  | Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩, Sum.inr ⟨m, w, z, ⟨q, hw, hz⟩⟩ =>
    Sum.inr ⟨n + m + 1, x + w, y + z,
      ⟨(show n + 1 + (m + 1) = n + m + 1 + 1 by omega) ▸ directedPathConcat p q,
        add_nonneg hx hw, add_nonneg hy hz⟩⟩

private lemma eqRec_directedPath_pts {n₁ n₂ : ℕ} (hn : n₁ = n₂) {x y : ℝ}
    (p : DirectedPath n₁ x y) (k : ℕ) (hk : k < 2 * n₂ + 1) :
    (hn ▸ p : DirectedPath n₂ x y).pts ⟨k, hk⟩ = p.pts ⟨k, hn ▸ hk⟩ := by
  subst hn; rfl

private lemma sigma_diagram_ext {n₁ n₂ : ℕ} (hn : n₁ = n₂) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p₁ : {_p : DirectedPath (n₁ + 1) x₁ y₁ // 0 ≤ x₁ ∧ 0 ≤ y₁})
    (p₂ : {_p : DirectedPath (n₂ + 1) x₂ y₂ // 0 ≤ x₂ ∧ 0 ≤ y₂})
    (hp : ∀ (k : ℕ) (hk : k < 2 * (n₁ + 1) + 1), p₁.1.pts ⟨k, hk⟩ = p₂.1.pts ⟨k, hn ▸ hk⟩) :
    (⟨n₁, x₁, y₁, p₁⟩ :
        Σ (n : ℕ) (x y : ℝ), {_p : DirectedPath (n + 1) x y // 0 ≤ x ∧ 0 ≤ y}) =
      ⟨n₂, x₂, y₂, p₂⟩ := by
  subst hn hx hy
  have hp_eq : p₁ = p₂ := Subtype.ext (DirectedPath.ext (funext fun ⟨k, hk⟩ ↦ hp k hk))
  subst hp_eq
  rfl

/-- `GradedDiagram` forms a monoid with unit `diamond` and product `diagramConcat`. -/
instance instMonoidGradedDiagram : Monoid GradedDiagram where
  one := diamond
  mul := diagramConcat
  one_mul d := by cases d <;> rfl
  mul_one d := by cases d <;> rfl
  mul_assoc a b c := by
    cases a with
    | inl u => cases u; rfl
    | inr a =>
      cases b with
      | inl u => cases u; rfl
      | inr b =>
        cases c with
        | inl u => cases u; rfl
        | inr c =>
          obtain ⟨n, x, y, p, hx, hy⟩ := a
          obtain ⟨m, w, z, q, hw, hz⟩ := b
          obtain ⟨l, u, v, r, hu, hv⟩ := c
          change Sum.inr _ = Sum.inr _
          congr 1
          refine sigma_diagram_ext (by omega : n + m + 1 + l + 1 = n + (m + l + 1) + 1)
            (add_assoc x w u) (add_assoc y z v) _ _ fun k hk ↦ ?_
          rw [eqRec_directedPath_pts, eqRec_directedPath_pts]
          dsimp only [directedPathConcat]
          split_ifs with h1 h2
          · rw [eqRec_directedPath_pts]
            dsimp only [directedPathConcat]
            rw [dite_eq_left (by omega)]
          · rw [eqRec_directedPath_pts]
            dsimp only [directedPathConcat]
            rw [dite_eq_right (by omega), eqRec_directedPath_pts]
            dsimp only [directedPathConcat]
            rw [dite_eq_left (by omega)]
          · exfalso; omega
          · rw [eqRec_directedPath_pts]
            dsimp only [directedPathConcat]
            rw [dite_eq_right (by omega)]
            have hidx : (⟨k - 2 * (n + 1) - 2 * (m + 1), by omega⟩ : Fin (2 * (l + 1) + 1)) =
                ⟨k - 2 * (n + m + 1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; ext <;> dsimp <;> ring

private lemma sum_fin_diff (f : ℕ → ℝ) (m : ℕ) :
    (∑ j : Fin m, (f (j.val + 1) - f j.val)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

/-- Area cocycle identity $\mathrm{area}(D_{p * q}) = \mathrm{area}(D_p) + \mathrm{area}(D_q) + xz$
for directed paths $p \in \mathrm{P}_n(x, y)$ and $q \in \mathrm{P}_m(w, z)$. -/
theorem diagramArea_directedPathConcat {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) :
    diagramArea (directedPathConcat p q) = diagramArea p + diagramArea q + x * z := by
  rw [diagramArea_def (directedPathConcat p q), diagramArea_def p, diagramArea_def q]
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  have h1 : (∑ i : Fin n, directedPathX (directedPathConcat p q) (i.val + 1) *
      (directedPathY (directedPathConcat p q) (i.val + 1) -
        directedPathY (directedPathConcat p q) i.val)) =
      ∑ i : Fin n, directedPathX p (i.val + 1) *
        (directedPathY p (i.val + 1) - directedPathY p i.val) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [directedPathX_concat_left p q i.isLt, directedPathY_concat_left p q i.isLt,
        directedPathY_concat_left p q i.isLt.le]
  have htel : (∑ j : Fin m, (directedPathY q (j.val + 1) - directedPathY q j.val)) = z := by
    rw [sum_fin_diff (directedPathY q) m, directedPathY_zero, directedPathY_ge q le_rfl, sub_zero]
  have h2 : (∑ j : Fin m, directedPathX (directedPathConcat p q) (n + j.val + 1) *
      (directedPathY (directedPathConcat p q) (n + j.val + 1) -
        directedPathY (directedPathConcat p q) (n + j.val))) =
      (∑ j : Fin m, directedPathX q (j.val + 1) *
        (directedPathY q (j.val + 1) - directedPathY q j.val)) + x * z := by
    calc
      _ = ∑ j : Fin m, (x + directedPathX q (j.val + 1)) *
            ((y + directedPathY q (j.val + 1)) - (y + directedPathY q j.val)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [directedPathX_concat_right p q j, show n + j.val + 1 = n + (j.val + 1) by omega,
            directedPathY_concat_right p q j.isLt,
            directedPathY_concat_right p q j.isLt.le]
      _ = (∑ j : Fin m, directedPathX q (j.val + 1) *
            (directedPathY q (j.val + 1) - directedPathY q j.val)) +
            x * ∑ j : Fin m, (directedPathY q (j.val + 1) - directedPathY q j.val) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [htel]
  rw [h1, h2]; ring

/-- Cartesian coordinates of the concatenation $p * q$. -/
theorem directedPathConcat_coord {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x y w z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (p : DirectedPath n x y) (q : DirectedPath m w z) :
    (directedPathCoordEquiv (by omega : 1 ≤ n + m) (add_nonneg hx hw) (add_nonneg hy hz)
      (directedPathConcat p q)).1 =
      (fun k ↦
        if hk1 : k.val < n - 1 then (directedPathCoordEquiv hn hx hy p).1.1 ⟨k.val, hk1⟩
        else if hk2 : k.val = n - 1 then x
        else x + (directedPathCoordEquiv hm hw hz q).1.1 ⟨k.val - n, by omega⟩,
       fun k ↦
        if hk1 : k.val < n - 1 then (directedPathCoordEquiv hn hx hy p).1.2 ⟨k.val, hk1⟩
        else if hk2 : k.val = n - 1 then y
        else y + (directedPathCoordEquiv hm hw hz q).1.2 ⟨k.val - n, by omega⟩) := by
  ext i
  · have hi_lt : i.val < n + m - 1 := i.isLt
    rw [directedPathCoordEquiv_apply]
    dsimp only
    split_ifs with hk1 hk2
    · dsimp only [directedPathConcat]; rw [dite_eq_left (by omega), directedPathCoordEquiv_apply]
    · dsimp only [directedPathConcat]; rw [dite_eq_left (by omega)]
      have hp_last : (⟨2 * (i.val + 1) - 1, by omega⟩ : Fin (2 * n + 1)) =
          ⟨2 * (n - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hodd := directedPath_odd_eq p ⟨n - 1, by omega⟩
      rw [show n - 1 + 1 = n by omega, directedPathX_ge p le_rfl] at hodd
      rw [hp_last, hodd]
    · dsimp only [directedPathConcat]; rw [dite_eq_right (by omega)]
      have hidx : (⟨2 * (i.val + 1) - 1 - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * (i.val - n + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, directedPathCoordEquiv_apply]
  · have hi_lt : i.val < n + m - 1 := i.isLt
    rw [directedPathCoordEquiv_apply]
    dsimp only
    split_ifs with hk1 hk2
    · dsimp only [directedPathConcat]; rw [dite_eq_left (by omega), directedPathCoordEquiv_apply]
    · dsimp only [directedPathConcat]; rw [dite_eq_left (by omega)]
      have hp_last : (⟨2 * (i.val + 1), by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) :=
        Fin.ext (by dsimp; omega)
      rw [hp_last, p.pts_last]
    · dsimp only [directedPathConcat]; rw [dite_eq_right (by omega)]
      have hidx : (⟨2 * (i.val + 1) - 2 * n, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * (i.val - n + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, directedPathCoordEquiv_apply]

/-- Convex combination $t p + (1 - t) p' \in \mathrm{P}_n(x, y)$ for $t \in [0, 1]$. -/
def directedPathConvexComb {n : ℕ} {x y : ℝ} (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (p p' : DirectedPath n x y) : DirectedPath n x y where
  pts k := (t * (p.pts k).1 + (1 - t) * (p'.pts k).1, t * (p.pts k).2 + (1 - t) * (p'.pts k).2)
  pts_nonneg k :=
    ⟨add_nonneg (mul_nonneg ht₀ (p.pts_nonneg k).1)
        (mul_nonneg (sub_nonneg.mpr ht₁) (p'.pts_nonneg k).1),
     add_nonneg (mul_nonneg ht₀ (p.pts_nonneg k).2)
        (mul_nonneg (sub_nonneg.mpr ht₁) (p'.pts_nonneg k).2)⟩
  pts_zero := by simp [p.pts_zero, p'.pts_zero]
  pts_last := by simp only [p.pts_last, p'.pts_last]; ext <;> dsimp <;> ring
  east_step i := by
    obtain ⟨he1, he2⟩ := p.east_step i; obtain ⟨he1', he2'⟩ := p'.east_step i
    exact ⟨by dsimp; rw [he1, he1'],
      add_le_add (mul_le_mul_of_nonneg_left he2 ht₀)
        (mul_le_mul_of_nonneg_left he2' (sub_nonneg.mpr ht₁))⟩
  north_step i := by
    obtain ⟨hn1, hn2⟩ := p.north_step i; obtain ⟨hn1', hn2'⟩ := p'.north_step i
    exact ⟨by dsimp; rw [hn1, hn1'],
      add_le_add (mul_le_mul_of_nonneg_left hn2 ht₀)
        (mul_le_mul_of_nonneg_left hn2' (sub_nonneg.mpr ht₁))⟩

/-- Concatenation of directed paths preserves convex combinations in each factor. -/
theorem directedPathConcat_convexComb {n m : ℕ} {x y w z : ℝ} (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (p p' : DirectedPath n x y) (q q' : DirectedPath m w z) :
    directedPathConcat (directedPathConvexComb t ht₀ ht₁ p p')
      (directedPathConvexComb t ht₀ ht₁ q q') =
      directedPathConvexComb t ht₀ ht₁ (directedPathConcat p q) (directedPathConcat p' q') := by
  ext k <;> dsimp only [directedPathConcat, directedPathConvexComb] <;> split_ifs <;> dsimp <;> ring

/-- Geometric partial order $D_p \le D_q$ on `GradedDiagram`. -/
def diagramLe : GradedDiagram → GradedDiagram → Prop
  | Sum.inl (), _ => True
  | Sum.inr _, Sum.inl () => False
  | Sum.inr ⟨_, _, y, ⟨p, _, _⟩⟩, Sum.inr ⟨_, _, z, ⟨q, _, _⟩⟩ =>
    y ≤ z ∧ ((0 : ℝ), z - y) +ᵥ diagramRegion p ⊆ diagramRegion q

lemma diagramLe_refl (d : GradedDiagram) : diagramLe d d := by
  cases d with
  | inl u => cases u; trivial
  | inr a =>
    obtain ⟨_, _, _, p, _, _⟩ := a
    refine ⟨le_rfl, ?_⟩
    rintro pt ⟨q, hq, rfl⟩
    dsimp only
    have h0 : ((0 : ℝ), (0 : ℝ)) +ᵥ q = q := Prod.ext (zero_add _) (zero_add _)
    rw [sub_self, h0]
    exact hq

lemma diagramLe_trans {d₁ d₂ d₃ : GradedDiagram}
    (h₁₂ : diagramLe d₁ d₂) (h₂₃ : diagramLe d₂ d₃) : diagramLe d₁ d₃ := by
  cases d₁ with
  | inl u => cases u; trivial
  | inr a =>
    cases d₂ with
    | inl _ => cases h₁₂
    | inr b =>
      cases d₃ with
      | inl _ => cases h₂₃
      | inr c =>
        obtain ⟨_, _, y, p, _, _⟩ := a; obtain ⟨_, _, z, q, _, _⟩ := b
        obtain ⟨_, _, w, r, _, _⟩ := c
        obtain ⟨hyz, hsub1⟩ := h₁₂; obtain ⟨hzw, hsub2⟩ := h₂₃
        refine ⟨hyz.trans hzw, ?_⟩
        rintro pt ⟨s, hs, rfl⟩
        dsimp only
        have h2 : ((0 : ℝ), w - z) +ᵥ (((0 : ℝ), z - y) +ᵥ s) ∈ diagramRegion r :=
          hsub2 ⟨_, hsub1 ⟨s, hs, rfl⟩, rfl⟩
        have heq : ((0 : ℝ), w - z) +ᵥ (((0 : ℝ), z - y) +ᵥ s) = ((0 : ℝ), w - y) +ᵥ s := by
          ext
          · simp
          · simp; ring
        rwa [heq] at h2

/-- Preorder on `GradedDiagram` induced by `diagramLe`. -/
instance instPreorderGradedDiagram : Preorder GradedDiagram where
  le := diagramLe
  le_refl := diagramLe_refl
  le_trans _ _ _ := diagramLe_trans

/-- Antisymmetry up to geometric diagram identity (`height` and `region`). -/
theorem diagramLe_antisymm_region {d₁ d₂ : GradedDiagram} (h₁₂ : d₁ ≤ d₂) (h₂₁ : d₂ ≤ d₁) :
    gradedDiagramHeight d₁ = gradedDiagramHeight d₂ ∧
      gradedDiagramRegion d₁ = gradedDiagramRegion d₂ := by
  cases d₁ with
  | inl u =>
    cases u; cases d₂ with | inl v => cases v; exact ⟨rfl, rfl⟩ | inr _ => cases h₂₁
  | inr a =>
    cases d₂ with
    | inl _ => cases h₁₂
    | inr b =>
      obtain ⟨_, _, y, p, _, _⟩ := a; obtain ⟨_, _, z, q, _, _⟩ := b
      obtain ⟨hyz, hsub1⟩ := h₁₂; obtain ⟨hzy, hsub2⟩ := h₂₁
      obtain rfl : y = z := le_antisymm hyz hzy
      simp only [sub_self, Prod.mk_zero_zero, zero_vadd] at hsub1 hsub2
      exact ⟨rfl, subset_antisymm hsub1 hsub2⟩

/-- Equivalence relation identifying `GradedDiagram` elements with the same underlying region. -/
def geometricDiagramSetoid : Setoid GradedDiagram where
  r d₁ d₂ := (d₁ = diamond ↔ d₂ = diamond) ∧
    gradedDiagramHeight d₁ = gradedDiagramHeight d₂ ∧
    gradedDiagramRegion d₁ = gradedDiagramRegion d₂
  iseqv := ⟨fun _ ↦ ⟨Iff.rfl, rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩⟩

/-- The space $\mathrm{D} = \{ D_p \mid p \in \mathrm{P} \}$ of geometric continuous diagrams. -/
abbrev ContinuousDiagram : Type := Quotient geometricDiagramSetoid

/-- Partial order on `ContinuousDiagram` lifted from `diagramLe`. -/
instance instPartialOrderContinuousDiagram : PartialOrder ContinuousDiagram where
  le := Quotient.lift₂ (s₁ := geometricDiagramSetoid) (s₂ := geometricDiagramSetoid) diagramLe
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      apply propext
      have ha_eq := ha.1; have hb_eq := hb.1
      cases a₁ with
      | inl u => cases u; rw [ha_eq.mp rfl]; simp [diagramLe, diamond]
      | inr a =>
        have ha₂ : a₂ ≠ diamond := fun h ↦ by cases ha_eq.mpr h
        cases a₂ with
        | inl u => cases u; exact absurd rfl ha₂
        | inr a' =>
          cases b₁ with
          | inl u => cases u; rw [hb_eq.mp rfl]; simp [diagramLe, diamond]
          | inr b =>
            have hb₂ : b₂ ≠ diamond := fun h ↦ by cases hb_eq.mpr h
            cases b₂ with
            | inl u => cases u; exact absurd rfl hb₂
            | inr b' =>
              obtain ⟨_, _, y₁, p₁, _, _⟩ := a; obtain ⟨_, _, y₂, p₂, _, _⟩ := a'
              obtain ⟨_, _, z₁, q₁, _, _⟩ := b; obtain ⟨_, _, z₂, q₂, _, _⟩ := b'
              have hy_eq : y₁ = y₂ := ha.2.1; have hz_eq : z₁ = z₂ := hb.2.1
              have hreg_a : diagramRegion p₁ = diagramRegion p₂ := ha.2.2
              have hreg_b : diagramRegion q₁ = diagramRegion q₂ := hb.2.2
              simp only [diagramLe, hy_eq, hz_eq, hreg_a, hreg_b]
  le_refl := Quotient.ind fun d ↦ diagramLe_refl d
  le_trans := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun c h₁₂ h₂₃ ↦
    diagramLe_trans h₁₂ h₂₃
  le_antisymm := Quotient.ind fun a ↦ Quotient.ind fun b h₁₂ h₂₁ ↦ by
    apply Quotient.sound
    have hdiam : a = diamond ↔ b = diamond := by
      constructor
      · intro ha; subst ha; cases b with | inl u => cases u; rfl | inr _ => cases h₂₁
      · intro hb; subst hb; cases a with | inl u => cases u; rfl | inr _ => cases h₁₂
    obtain ⟨hh, hr⟩ := diagramLe_antisymm_region h₁₂ h₂₁
    exact ⟨hdiam, hh, hr⟩

/-- Quotient characterization of `≤` on `ContinuousDiagram`. -/
@[simp]
theorem continuousDiagram_mk_le_mk (a b : GradedDiagram) :
    (Quotient.mk geometricDiagramSetoid a : ContinuousDiagram) ≤
      Quotient.mk geometricDiagramSetoid b ↔ diagramLe a b := by
  change Quotient.lift₂ diagramLe _ (Quotient.mk geometricDiagramSetoid a)
      (Quotient.mk geometricDiagramSetoid b) ↔ diagramLe a b
  rw [Quotient.lift₂_mk]

/-- Corner characterization of the vertical-translation inclusion
$D_p + (0, z - y) \subseteq D_q$: it holds iff every upper-right corner
$(x_i, y_{i-1} + z - y)$ lies in $D_q$. -/
theorem diagramLe_iff_corners {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) :
    (((0 : ℝ), z - y) +ᵥ diagramRegion p ⊆ diagramRegion q) ↔
      ∀ i : Fin n,
        (directedPathX p (i.val + 1), directedPathY p i.val + (z - y)) ∈ diagramRegion q := by
  constructor
  · intro hsub i
    refine hsub ⟨(directedPathX p (i.val + 1), directedPathY p i.val), ?_,
      Prod.ext (by simp) (by simp [add_comm])⟩
    simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff]
    exact ⟨i, directedPathX_zero p ▸ directedPathX_mono_le p (Nat.zero_le _), le_rfl, le_rfl,
      directedPathY_mono_le p (Nat.le_succ i.val)⟩
  · intro hcorners
    simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff] at hcorners
    rintro _ ⟨⟨s, t⟩, hp, rfl⟩
    dsimp only
    have hpt : ((0 : ℝ), z - y) +ᵥ (s, t) = (s, t + (z - y)) :=
      Prod.ext (by simp) (by simp [add_comm])
    rw [hpt]
    simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff] at hp ⊢
    obtain ⟨i, hs0, hsi, _, hti1⟩ := hp
    obtain ⟨j, _, hwj, hzj0, _⟩ := hcorners i
    have ht_le_z : t + (z - y) ≤ directedPathY q m := by
      rw [directedPathY_ge q le_rfl]
      have hty : t ≤ y := hti1.trans
        ((directedPathY_mono_le p i.isLt).trans (directedPathY_ge p le_rfl).le)
      linarith
    obtain ⟨j', hjj', hzj'0, hzj'1⟩ :=
      exists_interval_ge_of_monotone (directedPathY_mono_le q) j.isLt (by linarith) ht_le_z
    exact ⟨j', hs0, hsi.trans (hwj.trans (directedPathX_mono_le q (Nat.succ_le_succ hjj'))),
      hzj'0, hzj'1⟩

/-- Rectangle characterization of the vertical-translation inclusion
$D_p + (0, z - y) \subseteq D_q$. -/
theorem diagramLe_iff_exists_rect {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (q : DirectedPath m w z) :
    (((0 : ℝ), z - y) +ᵥ diagramRegion p ⊆ diagramRegion q) ↔
      ∀ i : Fin n, ∃ j : Fin m,
        directedPathY q j.val ≤ directedPathY p i.val + (z - y) ∧
          directedPathY p i.val + (z - y) ≤ directedPathY q (j.val + 1) ∧
          0 ≤ directedPathX p (i.val + 1) ∧
          directedPathX p (i.val + 1) ≤ directedPathX q (j.val + 1) := by
  rw [diagramLe_iff_corners p q]
  simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff]
  refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_; tauto

private lemma sum_overlap_left (b : ℕ → ℝ) (hb : Monotone b) (m : ℕ) {u v : ℝ}
    (hb0 : b 0 ≤ u) (huv : u ≤ v) (hbm : v ≤ b m) :
    (∑ j : Fin m, max (0 : ℝ) (min v (b (j.val + 1)) - max u (b j.val))) = v - u := by
  induction m generalizing u v with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; linarith
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hvk : v ≤ b k
    · have h1 := min_le_left v (b (k + 1)); have h2 := le_max_right u (b k)
      have hlast : max (0 : ℝ) (min v (b (k + 1)) - max u (b k)) = 0 := max_eq_left (by linarith)
      simp only [Fin.val_castSucc, Fin.val_last, hlast, add_zero]; exact ih hb0 huv hvk
    · push Not at hvk
      by_cases huk : u ≤ b k
      · have hpos : max (0 : ℝ) (min v (b (k + 1)) - max u (b k)) = v - b k := by
          rw [min_eq_left hbm, max_eq_right huk]; exact max_eq_right (by linarith)
        have hmin_eq : ∀ j : Fin k, min v (b (j.val + 1)) = min (b k) (b (j.val + 1)) := fun j ↦ by
          rw [min_eq_right ((hb j.isLt).trans hvk.le), min_eq_right (hb j.isLt)]
        simp only [Fin.val_castSucc, Fin.val_last, hpos, hmin_eq]
        rw [ih hb0 huk le_rfl]; ring
      · push Not at huk
        have h0 : (∑ j : Fin k, max (0 : ℝ) (min v (b (j.val + 1)) - max u (b j.val))) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ max_eq_left ?_
          have h1 := min_le_right v (b (j.val + 1)); have h2 := hb j.isLt
          have h3 := le_max_left u (b j.val); linarith
        have hpos : max (0 : ℝ) (min v (b (k + 1)) - max u (b k)) = v - u := by
          rw [min_eq_left hbm, max_eq_left huk.le]; exact max_eq_right (by linarith)
        simp only [Fin.val_castSucc, Fin.val_last, h0, hpos, zero_add]

private lemma sum_overlap_right (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ) (u v : ℝ) :
    (∑ i : Fin n, max (0 : ℝ) (min (a (i.val + 1)) v - max (a i.val) u)) =
      max (0 : ℝ) (min (a n) v - max (a 0) u) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]; symm
    have h1 := min_le_left (a 0) v; have h2 := le_max_left (a 0) u
    exact max_eq_left (by linarith)
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    by_cases hvk : v ≤ a k
    · have h1 := min_le_right (a (k + 1)) v; have h2 := le_max_left (a k) u
      have hlast : max (0 : ℝ) (min (a (k + 1)) v - max (a k) u) = 0 := max_eq_left (by linarith)
      rw [hlast, add_zero, min_eq_right hvk, min_eq_right (hvk.trans (ha (Nat.le_succ k)))]
    · push Not at hvk
      by_cases h1 : a (k + 1) ≤ u
      · have hm1 := min_le_left (a k) v; have hk1 := ha (Nat.le_succ k)
        have hu1 := le_max_right (a 0) u; have hm2 := min_le_left (a (k + 1)) v
        have hu2 := le_max_right (a k) u
        rw [max_eq_left (by linarith : min (a k) v - max (a 0) u ≤ 0),
          max_eq_left (by linarith : min (a (k + 1)) v - max (a k) u ≤ 0),
          max_eq_left (by linarith : min (a (k + 1)) v - max (a 0) u ≤ 0), add_zero]
      · push Not at h1
        have hmin_k : min (a k) v = a k := min_eq_left hvk.le
        by_cases huk : u ≤ a k
        · have hmax_0 : max (a 0) u ≤ a k := max_le (ha (Nat.zero_le k)) huk
          have hm : a k ≤ min (a (k + 1)) v := le_min (ha (Nat.le_succ k)) hvk.le
          rw [hmin_k, max_eq_left huk, max_eq_right (by linarith : 0 ≤ a k - max (a 0) u),
            max_eq_right (sub_nonneg.mpr hm),
            max_eq_right (by linarith : 0 ≤ min (a (k + 1)) v - max (a 0) u)]
          ring
        · push Not at huk
          have hmax_0 : max (a 0) u = u := max_eq_right ((ha (Nat.zero_le k)).trans huk.le)
          rw [hmin_k, hmax_0, max_eq_left (by linarith), max_eq_right huk.le, zero_add]

/-- Monotonicity of diagram area:
$D_p \le D_q$ implies $\mathrm{area}(D_p) \le \mathrm{area}(D_q)$. -/
theorem diagramArea_mono_of_subset {n m : ℕ} {x y w z : ℝ} (hyz : y ≤ z)
    (p : DirectedPath n x y) (q : DirectedPath m w z)
    (hsub : ((0 : ℝ), z - y) +ᵥ diagramRegion p ⊆ diagramRegion q) :
    diagramArea p ≤ diagramArea q := by
  let a : ℕ → ℝ := fun k ↦ directedPathY p k + (z - y)
  let b : ℕ → ℝ := directedPathY q
  have ha : Monotone a := fun _ _ hij ↦ by
    dsimp only [a]; linarith [directedPathY_mono_le p hij]
  have hb : Monotone b := directedPathY_mono_le q
  let len : Fin n → Fin m → ℝ := fun i j ↦
    max (0 : ℝ) (min (a (i.val + 1)) (b (j.val + 1)) - max (a i.val) (b j.val))
  have hrow : ∀ i : Fin n,
      (∑ j : Fin m, len i j) = directedPathY p (i.val + 1) - directedPathY p i.val := by
    intro i
    have hb0 : b 0 ≤ a i.val := by
      have := directedPathY_zero p ▸ directedPathY_mono_le p (Nat.zero_le i.val)
      simp only [b, a, directedPathY_zero]; linarith
    have hbm : a (i.val + 1) ≤ b m := by
      have := (directedPathY_mono_le p i.isLt).trans (directedPathY_ge p le_rfl).le
      simp only [b, a, directedPathY_ge q le_rfl]; linarith
    simpa [len, a] using sum_overlap_left b hb m hb0 (ha (Nat.le_succ i.val)) hbm
  have hcol : ∀ j : Fin m, (∑ i : Fin n, len i j) ≤ b (j.val + 1) - b j.val := by
    intro j
    rw [sum_overlap_right a ha n]
    have h1 := min_le_right (a n) (b (j.val + 1)); have h2 := le_max_right (a 0) (b j.val)
    exact max_le (sub_nonneg.mpr (hb (Nat.le_succ j.val))) (by linarith)
  have hpt : ∀ (i : Fin n) (j : Fin m),
      directedPathX p (i.val + 1) * len i j ≤ directedPathX q (j.val + 1) * len i j := by
    intro i j
    by_cases hlen0 : len i j ≤ 0
    · simp [le_antisymm hlen0 (le_max_left _ _)]
    · push Not at hlen0
      have hlt : max (a i.val) (b j.val) < min (a (i.val + 1)) (b (j.val + 1)) := by
        by_contra hle; push Not at hle; have : len i j = 0 := max_eq_left (by linarith); linarith
      set tm : ℝ := (max (a i.val) (b j.val) + min (a (i.val + 1)) (b (j.val + 1))) / 2
      have htm_lo : max (a i.val) (b j.val) < tm := by dsimp only [tm]; linarith
      have htm_hi : tm < min (a (i.val + 1)) (b (j.val + 1)) := by dsimp only [tm]; linarith
      have hmem_q : (directedPathX p (i.val + 1), tm) ∈ diagramRegion q := by
        refine hsub ⟨(directedPathX p (i.val + 1), tm - (z - y)), ?_,
          Prod.ext (by simp) (by simp)⟩
        simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff]
        have h1 : a i.val < tm := lt_of_le_of_lt (le_max_left (a i.val) (b j.val)) htm_lo
        have h2 : tm < a (i.val + 1) :=
          lt_of_lt_of_le htm_hi (min_le_left (a (i.val + 1)) (b (j.val + 1)))
        exact ⟨i, directedPathX_zero p ▸ directedPathX_mono_le p (Nat.zero_le _), le_rfl,
          by dsimp [a] at h1; linarith, by dsimp [a] at h2; linarith⟩
      simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff] at hmem_q
      obtain ⟨j', _, hx_le, hbj'0, hbj'1⟩ := hmem_q
      have hbj1 : b j.val < tm := lt_of_le_of_lt (le_max_right (a i.val) (b j.val)) htm_lo
      have hbj2 : tm < b (j.val + 1) :=
        lt_of_lt_of_le htm_hi (min_le_right (a (i.val + 1)) (b (j.val + 1)))
      have hj_eq : j' = j := by
        ext; by_contra hne
        rcases lt_trichotomy j'.val j.val with hlt' | heq' | hgt'
        · have := hb hlt'; linarith
        · exact hne heq'
        · have := hb hgt'; linarith
      subst hj_eq
      exact mul_le_mul_of_nonneg_right hx_le hlen0.le
  calc
    diagramArea p = ∑ i : Fin n, directedPathX p (i.val + 1) * (∑ j : Fin m, len i j) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]
    _ = ∑ i : Fin n, ∑ j : Fin m, directedPathX p (i.val + 1) * len i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin m, directedPathX q (j.val + 1) * len i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = ∑ j : Fin m, directedPathX q (j.val + 1) * (∑ i : Fin n, len i j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : Fin m, directedPathX q (j.val + 1) * (b (j.val + 1) - b j.val) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j)
        (directedPathX_zero q ▸ directedPathX_mono_le q (Nat.zero_le _))
    _ = diagramArea q := rfl

/-- Monotonicity of area with respect to `≤` on `GradedDiagram`. -/
theorem gradedDiagramArea_mono {d₁ d₂ : GradedDiagram} (hle : d₁ ≤ d₂) :
    gradedDiagramArea d₁ ≤ gradedDiagramArea d₂ := by
  cases d₁ with
  | inl u =>
    cases u; cases d₂ with
    | inl v => cases v; exact le_rfl
    | inr b =>
      obtain ⟨_, _, _, q, _, _⟩ := b
      dsimp only [gradedDiagramArea]; rw [diagramArea_def]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (directedPathX_zero q ▸ directedPathX_mono_le q (Nat.zero_le (i.val + 1)))
        (sub_nonneg.mpr (directedPathY_mono_le q (Nat.le_succ i.val)))
  | inr a =>
    cases d₂ with
    | inl _ => cases hle
    | inr b =>
      obtain ⟨_, _, _, p, _, _⟩ := a; obtain ⟨_, _, _, q, _, _⟩ := b
      exact diagramArea_mono_of_subset hle.1 p q hle.2

private lemma mem_diagramRegion_directedPathConcat {n m : ℕ} {x y w z : ℝ}
    (p : DirectedPath n x y) (r : DirectedPath m w z) (pt : ℝ × ℝ) :
    pt ∈ diagramRegion (directedPathConcat p r) ↔
      pt ∈ diagramRegion p ∨
        (0 < m ∧ 0 ≤ pt.1 ∧ pt.1 ≤ x ∧ y ≤ pt.2 ∧ pt.2 ≤ y + z) ∨
        ∃ u v : ℝ, (u, v) ∈ diagramRegion r ∧ pt = (x + u, y + v) := by
  simp only [mem_diagramRegion_iff, mem_diagramHorizRect_iff]
  constructor
  · rintro ⟨k, hs0, hsk, htk0, htk1⟩
    by_cases hkn : k.val < n
    · left
      refine ⟨⟨k.val, hkn⟩, hs0, ?_, ?_, ?_⟩
      · rwa [← directedPathX_concat_left p r hkn]
      · rwa [← directedPathY_concat_left p r hkn.le]
      · rwa [← directedPathY_concat_left p r hkn]
    · let j : Fin m := ⟨k.val - n, by omega⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
      have hk_eq : k.val = n + j.val := by dsimp [j]; omega
      rw [hk_eq] at hsk htk0 htk1
      rw [directedPathX_concat_right p r j] at hsk
      rw [directedPathY_concat_right p r j.isLt.le] at htk0
      rw [show n + j.val + 1 = n + (j.val + 1) by omega,
        directedPathY_concat_right p r j.isLt] at htk1
      by_cases hxs : pt.1 ≤ x
      · right; left
        have hz0 : 0 ≤ directedPathY r j.val :=
          directedPathY_zero r ▸ directedPathY_mono_le r (Nat.zero_le _)
        have hzm : directedPathY r (j.val + 1) ≤ z :=
          (directedPathY_mono_le r j.isLt).trans (directedPathY_ge r le_rfl).le
        exact ⟨hm_pos, hs0, hxs, by linarith, by linarith⟩
      · push Not at hxs
        right; right
        exact ⟨pt.1 - x, pt.2 - y, ⟨j, by linarith, by linarith, by linarith, by linarith⟩,
          Prod.ext (by ring) (by ring)⟩
  · rintro (⟨i, hs0, hsi, hti0, hti1⟩ | ⟨hm_pos, hs0, hsx, hty0, hty1⟩ |
      ⟨u, v, ⟨j, hu0, huj, hv0, hv1⟩, rfl⟩)
    · refine ⟨Fin.castAdd m i, hs0, ?_, ?_, ?_⟩
      · simp only [Fin.val_castAdd, directedPathX_concat_left p r i.isLt]; exact hsi
      · simp only [Fin.val_castAdd, directedPathY_concat_left p r i.isLt.le]; exact hti0
      · simp only [Fin.val_castAdd, directedPathY_concat_left p r i.isLt]; exact hti1
    · have hy0 : directedPathY r 0 ≤ pt.2 - y := by simp [directedPathY_zero]; linarith
      have hym : pt.2 - y ≤ directedPathY r m := by rw [directedPathY_ge r le_rfl]; linarith
      obtain ⟨j, hzj0, hzj1⟩ :=
        exists_interval_of_monotone (directedPathY_mono_le r) hm_pos hy0 hym
      refine ⟨Fin.natAdd n j, hs0, ?_, ?_, ?_⟩
      · simp only [Fin.val_natAdd, directedPathX_concat_right p r j]
        have := directedPathX_zero r ▸ directedPathX_mono_le r (Nat.zero_le (j.val + 1)); linarith
      · simp only [Fin.val_natAdd, directedPathY_concat_right p r j.isLt.le]; linarith
      · simp only [Fin.val_natAdd]
        rw [show n + j.val + 1 = n + (j.val + 1) by omega,
          directedPathY_concat_right p r j.isLt]
        linarith
    · have hx0 : 0 ≤ x := by
        have h := p.pts_nonneg (Fin.last (2 * n)); rw [p.pts_last] at h; exact h.1
      refine ⟨Fin.natAdd n j, add_nonneg hx0 hu0, ?_, ?_, ?_⟩
      · simp only [Fin.val_natAdd, directedPathX_concat_right p r j]; linarith
      · simp only [Fin.val_natAdd, directedPathY_concat_right p r j.isLt.le]; linarith
      · simp only [Fin.val_natAdd]
        rw [show n + j.val + 1 = n + (j.val + 1) by omega,
          directedPathY_concat_right p r j.isLt]
        linarith

/-- Right concatenation preserves region inclusion:
$D_p \subseteq D_q \implies D_{p * r} \subseteq D_{q * r}$. -/
theorem diagramLe_concat_right {n m : ℕ} {x y w z : ℝ}
    (p q : DirectedPath n x y) (r : DirectedPath m w z)
    (hpq : diagramRegion p ⊆ diagramRegion q) :
    diagramRegion (directedPathConcat p r) ⊆ diagramRegion (directedPathConcat q r) := by
  intro pt hpt; rw [mem_diagramRegion_directedPathConcat] at hpt ⊢
  rcases hpt with hp | hmid | hr
  · exact Or.inl (hpq hp)
  · exact Or.inr (Or.inl hmid)
  · exact Or.inr (Or.inr hr)

/-- Left concatenation preserves region inclusion:
$D_p \subseteq D_q \implies D_{r * p} \subseteq D_{r * q}$. -/
theorem diagramLe_concat_left {l n : ℕ} {w z x y : ℝ}
    (r : DirectedPath l w z) (p q : DirectedPath n x y)
    (hpq : diagramRegion p ⊆ diagramRegion q) :
    diagramRegion (directedPathConcat r p) ⊆ diagramRegion (directedPathConcat r q) := by
  intro pt hpt; rw [mem_diagramRegion_directedPathConcat] at hpt ⊢
  rcases hpt with hr | hmid | ⟨u, v, hp, rfl⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hmid)
  · exact Or.inr (Or.inr ⟨u, v, hpq hp, rfl⟩)

/-- $\mathbb{N}$-grading homomorphism: `gradedDiagramGrade (a * b) = gradedDiagramGrade a +
gradedDiagramGrade b` and `gradedDiagramGrade diamond = 0`. -/
theorem gradedDiagramGrade_mul (a b : GradedDiagram) :
    gradedDiagramGrade (a * b) = gradedDiagramGrade a + gradedDiagramGrade b := by
  cases a with
  | inl u => cases u; simp [gradedDiagramGrade, HMul.hMul, Mul.mul, diagramConcat]
  | inr a =>
    cases b with
    | inl v => cases v; simp [gradedDiagramGrade, HMul.hMul, Mul.mul, diagramConcat]
    | inr b =>
      obtain ⟨n, _, _, _, _, _⟩ := a
      obtain ⟨m, _, _, _, _, _⟩ := b
      simp [gradedDiagramGrade, HMul.hMul, Mul.mul, diagramConcat]
      omega

/-- Minimum element $\diamond$: `diamond` projects to the bottom element `⊥` of
`ContinuousDiagram`. -/
instance instOrderBotContinuousDiagram : OrderBot ContinuousDiagram where
  bot := Quotient.mk geometricDiagramSetoid diamond
  bot_le := Quotient.ind fun d ↦ by
    change diagramLe diamond d
    simp [diamond, diagramLe]

/-- Definitional form of `⊥` on `ContinuousDiagram`. -/
theorem continuousDiagram_bot_def :
    (⊥ : ContinuousDiagram) = Quotient.mk geometricDiagramSetoid diamond := rfl

/-- For a directed path $p \in \mathrm{P}_{n+1}(x, y)$ with $0 \le x$, the endpoint $(x, y)$ lies
in $D_p$. -/
theorem end_mem_diagramRegion {n : ℕ} {x y : ℝ} (hx : 0 ≤ x)
    (p : DirectedPath (n + 1) x y) : (x, y) ∈ diagramRegion p := by
  rw [mem_diagramRegion_iff]
  refine ⟨Fin.last n, ?_⟩
  rw [mem_diagramHorizRect_iff, Fin.val_last, directedPathX_ge p le_rfl,
    directedPathY_ge p le_rfl]
  exact ⟨hx, le_rfl,
    (directedPathY_mono_le p (Nat.le_succ n)).trans (directedPathY_ge p le_rfl).le, le_rfl⟩

/-- Every point $(s, t) \in D_p$ of a directed path $p \in \mathrm{P}_n(x, y)$ satisfies
$s \le x$. -/
theorem fst_le_of_mem_diagramRegion {n : ℕ} {x y : ℝ} (p : DirectedPath n x y)
    {pt : ℝ × ℝ} (hpt : pt ∈ diagramRegion p) : pt.1 ≤ x := by
  rw [mem_diagramRegion_iff] at hpt
  obtain ⟨i, hi⟩ := hpt
  rw [mem_diagramHorizRect_iff] at hi
  exact hi.2.1.trans ((directedPathX_mono_le p i.isLt).trans (directedPathX_ge p le_rfl).le)

/-- If two directed paths $p_1 \in \mathrm{P}_{n_1+1}(x_1, y_1)$ and
$p_2 \in \mathrm{P}_{n_2+1}(x_2, y_2)$ with $0 \le x_1, x_2$ share the same underlying region
$D_{p_1} = D_{p_2}$, then $x_1 = x_2$. -/
theorem width_eq_of_diagramRegion_eq {n₁ n₂ : ℕ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (p₁ : DirectedPath (n₁ + 1) x₁ y₁) (p₂ : DirectedPath (n₂ + 1) x₂ y₂)
    (hreg : diagramRegion p₁ = diagramRegion p₂) : x₁ = x₂ := by
  have h12 : x₁ ≤ x₂ :=
    fst_le_of_mem_diagramRegion p₂ (hreg ▸ end_mem_diagramRegion hx₁ p₁)
  have h21 : x₂ ≤ x₁ :=
    fst_le_of_mem_diagramRegion p₁ (hreg.symm ▸ end_mem_diagramRegion hx₂ p₂)
  exact le_antisymm h12 h21

private lemma directedPathRegion_eq_of_nat_cast {n k : ℕ} (h : k + 1 = n) {x y : ℝ}
    (p : DirectedPath n x y) :
    diagramRegion (h ▸ p : DirectedPath (k + 1) x y) = diagramRegion p := by
  cases h; rfl

private lemma directedPathRegion_eq_of_heq {n₁ n₂ : ℕ} {x y : ℝ}
    (hn : n₁ = n₂) (p : DirectedPath n₁ x y) (q : DirectedPath n₂ x y)
    (hpq : HEq p q) :
    diagramRegion q = diagramRegion p := by
  subst hn; cases hpq; rfl

private lemma directedPathArea_eq_of_nat_cast {n k : ℕ} (h : k + 1 = n) {x y : ℝ}
    (p : DirectedPath n x y) :
    diagramArea (h ▸ p : DirectedPath (k + 1) x y) = diagramArea p := by
  cases h; rfl

/-- Well-defined width of a geometric continuous diagram in `ContinuousDiagram`. -/
def continuousDiagramWidth : ContinuousDiagram → ℝ :=
  Quotient.lift gradedDiagramWidth fun d₁ d₂ h ↦ by
    cases d₁ with
    | inl u =>
      cases u
      have h2 : d₂ = diamond := h.1.mp rfl
      rw [h2]; rfl
    | inr a =>
      have ha₂ : d₂ ≠ diamond := fun hd ↦ by cases h.1.mpr hd
      cases d₂ with
      | inl u => cases u; exact absurd rfl ha₂
      | inr b =>
        obtain ⟨_, x₁, _, ⟨p₁, hx₁, _⟩⟩ := a
        obtain ⟨_, x₂, _, ⟨p₂, hx₂, _⟩⟩ := b
        exact width_eq_of_diagramRegion_eq hx₁ hx₂ p₁ p₂ h.2.2

/-- Quotient evaluation of `continuousDiagramWidth`. -/
@[simp]
theorem continuousDiagramWidth_mk (d : GradedDiagram) :
    continuousDiagramWidth (Quotient.mk geometricDiagramSetoid d) = gradedDiagramWidth d := rfl

/-- The bottom diagram `⊥` has width `0`. -/
@[simp]
theorem continuousDiagramWidth_bot : continuousDiagramWidth ⊥ = 0 := rfl

/-- Width of a continuous diagram is nonnegative. -/
theorem continuousDiagramWidth_nonneg (d : ContinuousDiagram) :
    0 ≤ continuousDiagramWidth d := by
  refine Quotient.inductionOn d fun a ↦ ?_
  cases a with
  | inl u => cases u; exact le_rfl
  | inr a =>
    simp only [continuousDiagramWidth_mk, gradedDiagramWidth]
    exact a.2.2.2.property.1

/-- Well-defined height of a geometric continuous diagram in `ContinuousDiagram`. -/
def continuousDiagramHeight : ContinuousDiagram → ℝ :=
  Quotient.lift gradedDiagramHeight fun _ _ h ↦ h.2.1

/-- Quotient evaluation of `continuousDiagramHeight`. -/
@[simp]
theorem continuousDiagramHeight_mk (d : GradedDiagram) :
    continuousDiagramHeight (Quotient.mk geometricDiagramSetoid d) = gradedDiagramHeight d := rfl

/-- The bottom diagram `⊥` has height `0`. -/
@[simp]
theorem continuousDiagramHeight_bot : continuousDiagramHeight ⊥ = 0 := rfl

/-- Height of a continuous diagram is nonnegative. -/
theorem continuousDiagramHeight_nonneg (d : ContinuousDiagram) :
    0 ≤ continuousDiagramHeight d := by
  refine Quotient.inductionOn d fun a ↦ ?_
  cases a with
  | inl u => cases u; exact le_rfl
  | inr a =>
    simp only [continuousDiagramHeight_mk, gradedDiagramHeight]
    exact a.2.2.2.property.2

/-- Well-defined area of a geometric continuous diagram in `ContinuousDiagram`. -/
def continuousDiagramArea : ContinuousDiagram → ℝ :=
  Quotient.lift gradedDiagramArea fun d₁ d₂ h ↦ by
    cases d₁ with
    | inl u =>
      cases u
      have h2 : d₂ = diamond := h.1.mp rfl
      rw [h2]; rfl
    | inr a =>
      have ha₂ : d₂ ≠ diamond := fun hd ↦ by cases h.1.mpr hd
      cases d₂ with
      | inl u => cases u; exact absurd rfl ha₂
      | inr b =>
        obtain ⟨_, _, y₁, ⟨p₁, _, _⟩⟩ := a
        obtain ⟨_, _, y₂, ⟨p₂, _, _⟩⟩ := b
        obtain rfl : y₁ = y₂ := h.2.1
        have hreg : diagramRegion p₁ = diagramRegion p₂ := h.2.2
        have h12 : diagramArea p₁ ≤ diagramArea p₂ := by
          refine diagramArea_mono_of_subset le_rfl p₁ p₂ ?_
          simp [sub_self, Prod.mk_zero_zero, zero_vadd, hreg]
        have h21 : diagramArea p₂ ≤ diagramArea p₁ := by
          refine diagramArea_mono_of_subset le_rfl p₂ p₁ ?_
          simp [sub_self, Prod.mk_zero_zero, zero_vadd, hreg]
        exact le_antisymm h12 h21

/-- Quotient evaluation of `continuousDiagramArea`. -/
@[simp]
theorem continuousDiagramArea_mk (d : GradedDiagram) :
    continuousDiagramArea (Quotient.mk geometricDiagramSetoid d) = gradedDiagramArea d := rfl

/-- The bottom diagram `⊥` has area `0`. -/
@[simp]
theorem continuousDiagramArea_bot : continuousDiagramArea ⊥ = 0 := rfl

/-- Area of a continuous diagram is nonnegative. -/
theorem continuousDiagramArea_nonneg (d : ContinuousDiagram) :
    0 ≤ continuousDiagramArea d := by
  refine Quotient.inductionOn d fun a ↦ ?_
  cases a with
  | inl u => cases u; exact le_rfl
  | inr a =>
    simp only [continuousDiagramArea_mk]
    exact gradedDiagramArea_mono (show diamond ≤ Sum.inr a by simp [LE.le, diagramLe, diamond])

/-- Monotonicity of area with respect to `≤` on `ContinuousDiagram`. -/
theorem continuousDiagramArea_mono {a b : ContinuousDiagram} (hle : a ≤ b) :
    continuousDiagramArea a ≤ continuousDiagramArea b := by
  refine Quotient.inductionOn₂ a b (fun d₁ d₂ h ↦ ?_) hle
  rw [continuousDiagram_mk_le_mk] at h
  exact gradedDiagramArea_mono h

/-- Compatibility of `diagramConcat` with `geometricDiagramSetoid`. -/
lemma diagramConcat_respects_setoid {a₁ a₂ b₁ b₂ : GradedDiagram}
    (ha : geometricDiagramSetoid.r a₁ a₂) (hb : geometricDiagramSetoid.r b₁ b₂) :
    geometricDiagramSetoid.r (diagramConcat a₁ b₁) (diagramConcat a₂ b₂) := by
  cases a₁ with
  | inl u =>
    cases u
    have ha₂ : a₂ = diamond := ha.1.mp rfl
    rw [ha₂]
    simpa [diagramConcat, diamond] using hb
  | inr a =>
    have ha₂ : a₂ ≠ diamond := fun hd ↦ by cases ha.1.mpr hd
    cases a₂ with
    | inl u => cases u; exact absurd rfl ha₂
    | inr a' =>
      cases b₁ with
      | inl v =>
        cases v
        have hb₂ : b₂ = diamond := hb.1.mp rfl
        rw [hb₂]
        simpa [diagramConcat, diamond] using ha
      | inr b =>
        have hb₂ : b₂ ≠ diamond := fun hd ↦ by cases hb.1.mpr hd
        cases b₂ with
        | inl v => cases v; exact absurd rfl hb₂
        | inr b' =>
          obtain ⟨n₁, x₁, y₁, ⟨p₁, hx₁, hy₁⟩⟩ := a
          obtain ⟨n₂, x₂, y₂, ⟨p₂, hx₂, hy₂⟩⟩ := a'
          obtain ⟨m₁, w₁, z₁, ⟨q₁, hw₁, hz₁⟩⟩ := b
          obtain ⟨m₂, w₂, z₂, ⟨q₂, hw₂, hz₂⟩⟩ := b'
          have hx : x₁ = x₂ := width_eq_of_diagramRegion_eq hx₁ hx₂ p₁ p₂ ha.2.2
          have hy : y₁ = y₂ := ha.2.1
          have hz : z₁ = z₂ := hb.2.1
          have hreg_a : diagramRegion p₁ = diagramRegion p₂ := ha.2.2
          have hreg_b : diagramRegion q₁ = diagramRegion q₂ := hb.2.2
          refine ⟨by simp [diagramConcat, diamond], ?_, ?_⟩
          · dsimp only [diagramConcat, gradedDiagramHeight]; rw [hy, hz]
          · dsimp only [diagramConcat, gradedDiagramRegion]
            rw [directedPathRegion_eq_of_nat_cast (by omega),
              directedPathRegion_eq_of_nat_cast (by omega)]
            ext pt
            rw [mem_diagramRegion_directedPathConcat, mem_diagramRegion_directedPathConcat]
            simp only [hreg_a, hreg_b, hx, hy, hz, Nat.zero_lt_succ, true_and]

/-- Monoid structure on `ContinuousDiagram` with unit `Quotient.mk _ diamond` and concatenation
product lifted from `diagramConcat`. -/
instance instMonoidContinuousDiagram : Monoid ContinuousDiagram where
  one := Quotient.mk geometricDiagramSetoid diamond
  mul := Quotient.lift₂ (s₁ := geometricDiagramSetoid) (s₂ := geometricDiagramSetoid)
    (fun a b ↦ Quotient.mk geometricDiagramSetoid (diagramConcat a b))
    fun _ _ _ _ ha hb ↦ Quotient.sound (diagramConcat_respects_setoid ha hb)
  one_mul := Quotient.ind fun a ↦ by
    change Quotient.mk geometricDiagramSetoid (diagramConcat diamond a) =
      Quotient.mk geometricDiagramSetoid a
    cases a <;> rfl
  mul_one := Quotient.ind fun a ↦ by
    change Quotient.mk geometricDiagramSetoid (diagramConcat a diamond) =
      Quotient.mk geometricDiagramSetoid a
    cases a <;> rfl
  mul_assoc := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun c ↦ by
    change Quotient.mk geometricDiagramSetoid (diagramConcat (diagramConcat a b) c) =
      Quotient.mk geometricDiagramSetoid (diagramConcat a (diagramConcat b c))
    exact congrArg (Quotient.mk geometricDiagramSetoid) (instMonoidGradedDiagram.mul_assoc a b c)

/-- Definitional form of `1` on `ContinuousDiagram`. -/
theorem continuousDiagram_one_def :
    (1 : ContinuousDiagram) = Quotient.mk geometricDiagramSetoid diamond := rfl

/-- The monoid unit `1` on `ContinuousDiagram` coincides with the bottom element `⊥`. -/
theorem continuousDiagram_one_eq_bot : (1 : ContinuousDiagram) = ⊥ := rfl

/-- Multiplication of quotient representatives on `ContinuousDiagram`. -/
@[simp]
theorem continuousDiagram_mk_mul_mk (a b : GradedDiagram) :
    (Quotient.mk geometricDiagramSetoid a : ContinuousDiagram) *
      Quotient.mk geometricDiagramSetoid b =
    Quotient.mk geometricDiagramSetoid (a * b) := rfl

/-- The identity diagram `1` has width `0`. -/
@[simp]
theorem continuousDiagramWidth_one : continuousDiagramWidth 1 = 0 := rfl

/-- The identity diagram `1` has height `0`. -/
@[simp]
theorem continuousDiagramHeight_one : continuousDiagramHeight 1 = 0 := rfl

/-- The identity diagram `1` has area `0`. -/
@[simp]
theorem continuousDiagramArea_one : continuousDiagramArea 1 = 0 := rfl

/-- Width is additive under concatenation on `ContinuousDiagram`. -/
theorem continuousDiagramWidth_mul (a b : ContinuousDiagram) :
    continuousDiagramWidth (a * b) = continuousDiagramWidth a + continuousDiagramWidth b := by
  refine Quotient.inductionOn₂ a b fun d₁ d₂ ↦ ?_
  cases d₁ with
  | inl u => cases u; simp [HMul.hMul, Mul.mul, diagramConcat, gradedDiagramWidth]
  | inr a' =>
    cases d₂ with
    | inl v => cases v; simp [HMul.hMul, Mul.mul, diagramConcat, gradedDiagramWidth]
    | inr b' => rfl

/-- Height is additive under concatenation on `ContinuousDiagram`. -/
theorem continuousDiagramHeight_mul (a b : ContinuousDiagram) :
    continuousDiagramHeight (a * b) = continuousDiagramHeight a + continuousDiagramHeight b := by
  refine Quotient.inductionOn₂ a b fun d₁ d₂ ↦ ?_
  cases d₁ with
  | inl u => cases u; simp [HMul.hMul, Mul.mul, diagramConcat, gradedDiagramHeight]
  | inr a' =>
    cases d₂ with
    | inl v => cases v; simp [HMul.hMul, Mul.mul, diagramConcat, gradedDiagramHeight]
    | inr b' => rfl

/-- Quotient area cocycle: $\mathrm{area}(a \ast b) = \mathrm{area}(a) + \mathrm{area}(b) +
\mathrm{width}(a) \cdot \mathrm{height}(b)$ on `ContinuousDiagram`. -/
theorem continuousDiagramArea_mul (a b : ContinuousDiagram) :
    continuousDiagramArea (a * b) =
      continuousDiagramArea a + continuousDiagramArea b +
        continuousDiagramWidth a * continuousDiagramHeight b := by
  refine Quotient.inductionOn₂ a b fun d₁ d₂ ↦ ?_
  cases d₁ with
  | inl u =>
    cases u
    rw [continuousDiagram_mk_mul_mk]
    change continuousDiagramArea (Quotient.mk geometricDiagramSetoid (diagramConcat diamond d₂)) =
      _
    simp [diagramConcat, diamond, gradedDiagramArea, gradedDiagramWidth]
  | inr a' =>
    cases d₂ with
    | inl v =>
      cases v
      rw [continuousDiagram_mk_mul_mk]
      change continuousDiagramArea
        (Quotient.mk geometricDiagramSetoid (diagramConcat (Sum.inr a') diamond)) = _
      simp [diagramConcat, diamond, gradedDiagramArea, gradedDiagramHeight]
    | inr b' =>
      obtain ⟨n, x, y, ⟨p, _, _⟩⟩ := a'
      obtain ⟨m, w, z, ⟨q, _, _⟩⟩ := b'
      rw [continuousDiagram_mk_mul_mk]
      simp only [continuousDiagramArea_mk, continuousDiagramWidth_mk, continuousDiagramHeight_mk]
      change gradedDiagramArea (diagramConcat _ _) = _
      simp only [diagramConcat, gradedDiagramArea, gradedDiagramWidth, gradedDiagramHeight]
      rw [directedPathArea_eq_of_nat_cast (by omega), diagramArea_directedPathConcat]

/-- Equal-height partial order equivalence: for diagrams of equal height $y$, $D_p \le D_q$ iff
$D_p \subseteq D_q$. -/
theorem diagramLe_iff_subset_of_height_eq {n m : ℕ} {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (p : DirectedPath n x y) (q : DirectedPath m w y)
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((Quotient.mk geometricDiagramSetoid
        (Sum.inr ⟨n - 1, x, y, ⟨(Nat.sub_add_cancel hn) ▸ p, hx, hy⟩⟩) :
        ContinuousDiagram) ≤
      Quotient.mk geometricDiagramSetoid
        (Sum.inr ⟨m - 1, w, y, ⟨(Nat.sub_add_cancel hm) ▸ q, hw, hy⟩⟩)) ↔
      diagramRegion p ⊆ diagramRegion q := by
  rw [continuousDiagram_mk_le_mk]
  simp only [diagramLe, le_rfl, sub_self, Prod.mk_zero_zero, zero_vadd, true_and]
  rw [directedPathRegion_eq_of_heq (Nat.sub_add_cancel hn).symm p _ (by simp),
    directedPathRegion_eq_of_heq (Nat.sub_add_cancel hm).symm q _ (by simp)]

/-- Right concatenation on `GradedDiagram`: for $p, q \in \mathrm{P}_{n+1}(x, y)$ and
$r \in \mathrm{P}_{m+1}(w, z)$, right concatenation preserves `≤` into
$\mathrm{D}_{n+m+2}(x+w, y+z)$. -/
theorem diagramLe_concat_right_graded {n m : ℕ} {x y w z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (p q : DirectedPath (n + 1) x y) (r : DirectedPath (m + 1) w z)
    (hpq : diagramRegion p ⊆ diagramRegion q) :
    ((Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩ : GradedDiagram) *
        Sum.inr ⟨m, w, z, ⟨r, hw, hz⟩⟩) ≤
      ((Sum.inr ⟨n, x, y, ⟨q, hx, hy⟩⟩ : GradedDiagram) *
        Sum.inr ⟨m, w, z, ⟨r, hw, hz⟩⟩) := by
  change diagramLe _ _
  simp only [HMul.hMul, Mul.mul, diagramConcat, diagramLe, le_rfl, sub_self,
    Prod.mk_zero_zero, zero_vadd, true_and]
  rw [directedPathRegion_eq_of_nat_cast (by omega), directedPathRegion_eq_of_nat_cast (by omega)]
  exact diagramLe_concat_right p q r hpq

/-- Left concatenation on `GradedDiagram`: for $p, q \in \mathrm{P}_{n+1}(x, y)$ and
$r \in \mathrm{P}_{l+1}(w, z)$, left concatenation preserves `≤` into
$\mathrm{D}_{l+n+2}(w+x, z+y)$. -/
theorem diagramLe_concat_left_graded {l n : ℕ} {w z x y : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (r : DirectedPath (l + 1) w z) (p q : DirectedPath (n + 1) x y)
    (hpq : diagramRegion p ⊆ diagramRegion q) :
    ((Sum.inr ⟨l, w, z, ⟨r, hw, hz⟩⟩ : GradedDiagram) *
        Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩) ≤
      ((Sum.inr ⟨l, w, z, ⟨r, hw, hz⟩⟩ : GradedDiagram) *
        Sum.inr ⟨n, x, y, ⟨q, hx, hy⟩⟩) := by
  change diagramLe _ _
  simp only [HMul.hMul, Mul.mul, diagramConcat, diagramLe, le_rfl, sub_self,
    Prod.mk_zero_zero, zero_vadd, true_and]
  rw [directedPathRegion_eq_of_nat_cast (by omega), directedPathRegion_eq_of_nat_cast (by omega)]
  exact diagramLe_concat_left r p q hpq

/-- Directed path from $(0, 0)$ to $(2, 1)$ used in the concatenation codomain counterexample. -/
def prop13ExP : DirectedPath 1 2 1 where
  pts := ![ (0, 0), (2, 0), (2, 1) ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i; norm_num
  north_step i := by fin_cases i; norm_num

/-- Directed path from $(0, 0)$ to $(1, 3)$ used in the concatenation codomain counterexample. -/
def prop13ExQ : DirectedPath 1 1 3 where
  pts := ![ (0, 0), (1, 0), (1, 3) ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i; norm_num
  north_step i := by fin_cases i; norm_num

/-- Directed path from $(0, 0)$ to $(1, 2)$ used in the concatenation codomain counterexample. -/
def prop13ExR : DirectedPath 1 1 2 where
  pts := ![ (0, 0), (1, 0), (1, 2) ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i; norm_num
  north_step i := by fin_cases i; norm_num

/-- Counterexample on directed paths and graded diagrams showing that for
$p \in \mathrm{P}_1(2, 1)$, $q \in \mathrm{P}_1(1, 3)$, and $r \in \mathrm{P}_1(1, 2)$,
$p * q$ has endpoint $(3, 4) \ne (2, 3)$ and $r * p$ has endpoint $(3, 3) \ne (1, 1)$. -/
theorem erratum_prop13_codomain_counterexample :
    let dp : GradedDiagram := Sum.inr ⟨0, 2, 1, ⟨prop13ExP, by norm_num, by norm_num⟩⟩
    let dq : GradedDiagram := Sum.inr ⟨0, 1, 3, ⟨prop13ExQ, by norm_num, by norm_num⟩⟩
    let dr : GradedDiagram := Sum.inr ⟨0, 1, 2, ⟨prop13ExR, by norm_num, by norm_num⟩⟩
    ((gradedDiagramWidth (dp * dq) ≠ 2 ∧ gradedDiagramHeight (dp * dq) ≠ 3) ∧
        (directedPathConcat prop13ExP prop13ExQ).pts (Fin.last 4) ≠ (2, 3)) ∧
      ((gradedDiagramWidth (dr * dp) ≠ 1 ∧ gradedDiagramHeight (dr * dp) ≠ 1) ∧
        (directedPathConcat prop13ExR prop13ExP).pts (Fin.last 4) ≠ (1, 1)) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [HMul.hMul, Mul.mul, diagramConcat, gradedDiagramWidth, gradedDiagramHeight]
  · rw [(directedPathConcat prop13ExP prop13ExQ).pts_last]
    intro h
    have h1 := (Prod.mk.inj h).1
    norm_num at h1
  · simp [HMul.hMul, Mul.mul, diagramConcat, gradedDiagramWidth, gradedDiagramHeight]
  · rw [(directedPathConcat prop13ExR prop13ExP).pts_last]
    intro h
    have h1 := (Prod.mk.inj h).1
    norm_num at h1

/-- Right concatenation by a fixed diagram preserves `≤` on `ContinuousDiagram` for equal-width,
equal-height diagrams. -/
theorem continuousDiagram_concat_mono_right {n m : ℕ} {x y w z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (p q : DirectedPath (n + 1) x y) (r : DirectedPath (m + 1) w z)
    (hpq : (Quotient.mk geometricDiagramSetoid (Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩) :
        ContinuousDiagram) ≤
      Quotient.mk geometricDiagramSetoid (Sum.inr ⟨n, x, y, ⟨q, hx, hy⟩⟩)) :
    (Quotient.mk geometricDiagramSetoid
        ((Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩ : GradedDiagram) *
          Sum.inr ⟨m, w, z, ⟨r, hw, hz⟩⟩) : ContinuousDiagram) ≤
      Quotient.mk geometricDiagramSetoid
        ((Sum.inr ⟨n, x, y, ⟨q, hx, hy⟩⟩ : GradedDiagram) *
          Sum.inr ⟨m, w, z, ⟨r, hw, hz⟩⟩) := by
  have hsub : diagramRegion p ⊆ diagramRegion q := by
    rw [continuousDiagram_mk_le_mk] at hpq
    simpa [diagramLe, Prod.mk_zero_zero, zero_vadd] using hpq
  rw [continuousDiagram_mk_le_mk]
  exact diagramLe_concat_right_graded hx hy hw hz p q r hsub

/-- Left concatenation by a fixed diagram preserves `≤` on `ContinuousDiagram` for equal-width,
equal-height diagrams. -/
theorem continuousDiagram_concat_mono_left {l n : ℕ} {w z x y : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (r : DirectedPath (l + 1) w z) (p q : DirectedPath (n + 1) x y)
    (hpq : (Quotient.mk geometricDiagramSetoid (Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩) :
        ContinuousDiagram) ≤
      Quotient.mk geometricDiagramSetoid (Sum.inr ⟨n, x, y, ⟨q, hx, hy⟩⟩)) :
    (Quotient.mk geometricDiagramSetoid
        ((Sum.inr ⟨l, w, z, ⟨r, hw, hz⟩⟩ : GradedDiagram) *
          Sum.inr ⟨n, x, y, ⟨p, hx, hy⟩⟩) : ContinuousDiagram) ≤
      Quotient.mk geometricDiagramSetoid
        ((Sum.inr ⟨l, w, z, ⟨r, hw, hz⟩⟩ : GradedDiagram) *
          Sum.inr ⟨n, x, y, ⟨q, hx, hy⟩⟩) := by
  have hsub : diagramRegion p ⊆ diagramRegion q := by
    rw [continuousDiagram_mk_le_mk] at hpq
    simpa [diagramLe, Prod.mk_zero_zero, zero_vadd] using hpq
  rw [continuousDiagram_mk_le_mk]
  exact diagramLe_concat_left_graded hw hz hx hy r p q hsub

/-- Non-degenerate $2$-block directed path $(0, 0) \to (1, 0) \to (1, 1) \to (2, 1) \to (2, 2)$ in
$\mathrm{P}_2(2, 2)$. -/
def nonvacDiagramPath2 : DirectedPath 2 2 2 where
  pts := ![ (0, 0), (1, 0), (1, 1), (2, 1), (2, 2) ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i <;> norm_num
  north_step i := by fin_cases i <;> norm_num

/-- Non-degenerate $3$-block directed path
$(0, 0) \to (1, 0) \to (1, 1) \to (2, 1) \to (2, 2) \to (3, 2) \to (3, 3)$ in
$\mathrm{P}_3(3, 3)$. -/
def nonvacDiagramPath3 : DirectedPath 3 3 3 where
  pts := ![ (0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 3) ]
  pts_nonneg k := by fin_cases k <;> norm_num
  pts_zero := rfl
  pts_last := rfl
  east_step i := by fin_cases i <;> norm_num
  north_step i := by fin_cases i <;> norm_num

/-- Non-vacuity witness on explicit non-degenerate $n = 2$ and $n = 3$ diagrams `d₁, d₂` in
`ContinuousDiagram`: `⊥ < d₁ < d₂`, strictly increasing area, and nontrivial product
`d₁ * d₂` with positive width, height, and cocycle area. -/
theorem nonvacuity_continuousDiagram_monoid_and_area :
    let d₁ : ContinuousDiagram :=
      Quotient.mk geometricDiagramSetoid
        (Sum.inr ⟨1, 2, 2, ⟨nonvacDiagramPath2, by norm_num, by norm_num⟩⟩)
    let d₂ : ContinuousDiagram :=
      Quotient.mk geometricDiagramSetoid
        (Sum.inr ⟨2, 3, 3, ⟨nonvacDiagramPath3, by norm_num, by norm_num⟩⟩)
    ⊥ < d₁ ∧ d₁ < d₂ ∧ continuousDiagramArea d₁ < continuousDiagramArea d₂ ∧
      continuousDiagramWidth (d₁ * d₂) = 5 ∧
      continuousDiagramHeight (d₁ * d₂) = 5 ∧
      continuousDiagramArea (d₁ * d₂) = 15 ∧
      d₁ < d₁ * d₂ ∧ d₂ < d₁ * d₂ := by
  dsimp only
  set d₁ : ContinuousDiagram :=
    Quotient.mk geometricDiagramSetoid
      (Sum.inr ⟨1, 2, 2, ⟨nonvacDiagramPath2, by norm_num, by norm_num⟩⟩)
  set d₂ : ContinuousDiagram :=
    Quotient.mk geometricDiagramSetoid
      (Sum.inr ⟨2, 3, 3, ⟨nonvacDiagramPath3, by norm_num, by norm_num⟩⟩)
  have hbot_lt : ⊥ < d₁ := by
    rw [lt_iff_le_not_ge]
    refine ⟨bot_le, ?_⟩
    rw [continuousDiagram_bot_def, continuousDiagram_mk_le_mk]
    simp [diagramLe, diamond]
  have hd1_le_d2 : d₁ ≤ d₂ := by
    rw [continuousDiagram_mk_le_mk]
    refine ⟨by norm_num, (diagramLe_iff_corners nonvacDiagramPath2 nonvacDiagramPath3).mpr ?_⟩
    intro i
    rw [mem_diagramRegion_iff]
    fin_cases i
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [mem_diagramHorizRect_iff, directedPathX_apply, directedPathY_apply,
        nonvacDiagramPath2, nonvacDiagramPath3]
      norm_num
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp [mem_diagramHorizRect_iff, directedPathX_apply, directedPathY_apply,
        nonvacDiagramPath2, nonvacDiagramPath3]
      norm_num
  have hd1_lt_d2 : d₁ < d₂ := by
    rw [lt_iff_le_not_ge]
    refine ⟨hd1_le_d2, ?_⟩
    rw [continuousDiagram_mk_le_mk]
    rintro ⟨h32, _⟩
    norm_num at h32
  have ha1 : continuousDiagramArea d₁ = 3 := by
    simp [d₁, gradedDiagramArea, diagramArea_def, Fin.sum_univ_two, directedPathX_apply,
      directedPathY_apply, nonvacDiagramPath2]
    norm_num
  have ha2 : continuousDiagramArea d₂ = 6 := by
    simp [d₂, gradedDiagramArea, diagramArea_def, Fin.sum_univ_three, directedPathX_apply,
      directedPathY_apply, nonvacDiagramPath3]
    norm_num
  have hw_mul : continuousDiagramWidth (d₁ * d₂) = 5 := by
    rw [continuousDiagramWidth_mul]
    simp [d₁, d₂, gradedDiagramWidth]
    norm_num
  have hh_mul : continuousDiagramHeight (d₁ * d₂) = 5 := by
    rw [continuousDiagramHeight_mul]
    simp [d₁, d₂, gradedDiagramHeight]
    norm_num
  have ha_mul : continuousDiagramArea (d₁ * d₂) = 15 := by
    rw [continuousDiagramArea_mul, ha1, ha2]
    simp [d₁, d₂, gradedDiagramWidth, gradedDiagramHeight]
    norm_num
  have hd1_lt_mul : d₁ < d₁ * d₂ := by
    rw [lt_iff_le_not_ge]
    refine ⟨?_, ?_⟩
    · dsimp only [d₁, d₂]
      rw [continuousDiagram_mk_mul_mk, continuousDiagram_mk_le_mk]
      change diagramLe _ (diagramConcat _ _)
      simp only [diagramConcat, diagramLe]
      refine ⟨by norm_num, ?_⟩
      rw [directedPathRegion_eq_of_heq rfl
          (directedPathConcat nonvacDiagramPath2 nonvacDiagramPath3) _ (by simp),
        diagramLe_iff_corners nonvacDiagramPath2 _]
      intro i
      rw [mem_diagramRegion_directedPathConcat]
      fin_cases i
      · right; left
        simp [directedPathX_apply, directedPathY_apply, nonvacDiagramPath2]
        norm_num
      · right; left
        simp [directedPathX_apply, directedPathY_apply, nonvacDiagramPath2]
        norm_num
    · dsimp only [d₁, d₂]
      rw [continuousDiagram_mk_mul_mk, continuousDiagram_mk_le_mk]
      change ¬ diagramLe (diagramConcat _ _) _
      simp only [diagramConcat, diagramLe]
      rintro ⟨h52, _⟩
      norm_num at h52
  have hd2_lt_mul : d₂ < d₁ * d₂ := by
    rw [lt_iff_le_not_ge]
    refine ⟨?_, ?_⟩
    · dsimp only [d₁, d₂]
      rw [continuousDiagram_mk_mul_mk, continuousDiagram_mk_le_mk]
      change diagramLe _ (diagramConcat _ _)
      simp only [diagramConcat, diagramLe]
      refine ⟨by norm_num, ?_⟩
      rw [directedPathRegion_eq_of_heq rfl
          (directedPathConcat nonvacDiagramPath2 nonvacDiagramPath3) _ (by simp),
        diagramLe_iff_corners nonvacDiagramPath3 _]
      intro i
      rw [mem_diagramRegion_directedPathConcat]
      fin_cases i
      · right; left
        simp [directedPathX_apply, directedPathY_apply, nonvacDiagramPath3]
      · right; left
        simp [directedPathX_apply, directedPathY_apply, nonvacDiagramPath3]
        norm_num
      · right; right
        refine ⟨1, 2, ?_, ?_⟩
        · rw [mem_diagramRegion_iff]
          refine ⟨⟨1, by omega⟩, ?_⟩
          simp [mem_diagramHorizRect_iff, directedPathX_apply, directedPathY_apply,
            nonvacDiagramPath3]
        · simp [directedPathX_apply, directedPathY_apply, nonvacDiagramPath3]
          norm_num
    · dsimp only [d₁, d₂]
      rw [continuousDiagram_mk_mul_mk, continuousDiagram_mk_le_mk]
      change ¬ diagramLe (diagramConcat _ _) _
      simp only [diagramConcat, diagramLe]
      rintro ⟨h53, _⟩
      norm_num at h53
  exact ⟨hbot_lt, hd1_lt_d2, by linarith [ha1, ha2], hw_mul, hh_mul, ha_mul,
    hd1_lt_mul, hd2_lt_mul⟩

end Papers.arxiv_2507_14460
