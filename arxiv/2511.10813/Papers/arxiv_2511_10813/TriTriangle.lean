module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.ColoringTools

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tri-Triangle Matrices and Chromatic Number Classification

Formalization of the tri-triangle matrix family and Lemma 4.9 for
`arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable graph*).

## Main declarations

* `triTriangleMatrix`: the $4 \times 2$ integer matrix with rows $(1, y_{12})$, $(1, y_{22})$,
  $(1, y_{32})$, and $(0, y_{42})$.
* `IsTriTriangleFour`: equivalence predicate for $4 \times 2$ matrices reducible to
  `triTriangleMatrix a b c 1` with $3 \mid a + b + c$ via signed permutation row operations and
  unimodular column operations.
* `triTriangle_not_colorable_three`, `triTriangle_colorable_four`, `triTriangle_colorable_three`,
  `triTriangle_chromaticNumber`: chromatic number classification for loopless tri-triangle
  matrices with $y_{42} \ne 0$.
* `chromaticNumber_eq_four_of_isTriTriangleFour`: every loopless `IsTriTriangleFour` matrix has
  chromatic number $4$.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-- The $4 \times 2$ integer matrix with rows $(1, y_{12})$, $(1, y_{22})$, $(1, y_{32})$, and
$(0, y_{42})$. -/
def triTriangleMatrix (y12 y22 y32 y42 : ℤ) : Matrix (Fin 4) (Fin 2) ℤ :=
  Matrix.of ![![1, y12], ![1, y22], ![1, y32], ![0, y42]]

theorem triTriangleMatrix_def (y12 y22 y32 y42 : ℤ) :
    triTriangleMatrix y12 y22 y32 y42 =
      Matrix.of ![![1, y12], ![1, y22], ![1, y32], ![0, y42]] := by
  rfl

@[simp]
theorem triTriangleMatrix_apply (y12 y22 y32 y42 : ℤ) (i : Fin 4) (j : Fin 2) :
    triTriangleMatrix y12 y22 y32 y42 i j =
      (![![1, y12], ![1, y22], ![1, y32], ![0, y42]] : Fin 4 → Fin 2 → ℤ) i j := by
  rfl

/-- A $4 \times 2$ integer matrix $M$ is *tri-triangle-4* if it can be brought to
`triTriangleMatrix a b c 1` with $3 \mid a + b + c$ by signed permutation row operations and
unimodular column operations. -/
def IsTriTriangleFour (M : Matrix (Fin 4) (Fin 2) ℤ) : Prop :=
  ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℤ),
    IsSignedPermMatrix P ∧ IsUnimodular U ∧ (3 : ℤ) ∣ a + b + c ∧
      P * M * U = triTriangleMatrix a b c 1

theorem isTriTriangleFour_iff (M : Matrix (Fin 4) (Fin 2) ℤ) :
    IsTriTriangleFour M ↔
      ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℤ),
        IsSignedPermMatrix P ∧ IsUnimodular U ∧ (3 : ℤ) ∣ a + b + c ∧
          P * M * U = triTriangleMatrix a b c 1 :=
  Iff.rfl

private theorem sacgMk_single_ne_zero {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hnoloop : ¬ HasLoops M) (i : Fin m) : sacgMk M (Pi.single i 1) ≠ 0 := fun h0 ↦ by
  apply hnoloop; rw [hasLoops_iff_mem]; rw [sacgMk_apply] at h0
  exact ⟨i, (QuotientAddGroup.eq_zero_iff _).mp h0⟩

private theorem sacgGraph_adj_add_single {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hnoloop : ¬ HasLoops M) (x : sacgGroup M) (i : Fin m) :
    (sacgGraph M).Adj x (x + sacgMk M (Pi.single i 1)) := by
  rw [sacgGraph_adj_iff]
  refine ⟨fun h ↦ sacgMk_single_ne_zero M hnoloop i ?_, i, Or.inl (by abel)⟩
  have h1 := congrArg (· - x) h.symm; rwa [add_sub_cancel_left, sub_self] at h1

private theorem sacgGraph_adj_sub_single {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hnoloop : ¬ HasLoops M) (x : sacgGroup M) (i : Fin m) :
    (sacgGraph M).Adj x (x - sacgMk M (Pi.single i 1)) := by
  rw [sacgGraph_adj_iff]
  refine ⟨fun h ↦ sacgMk_single_ne_zero M hnoloop i ?_, i, Or.inr (by rw [map_neg]; abel)⟩
  have h1 := congrArg (x - ·) h; rw [sub_self, sub_sub_cancel] at h1; exact h1.symm

private theorem sacgGraph_adj_of_sub_eq_single {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hnoloop : ¬ HasLoops M) {x y : sacgGroup M} (i : Fin m)
    (h : -x + y = sacgMk M (Pi.single i 1)) : (sacgGraph M).Adj x y := by
  rw [sacgGraph_adj_iff]
  refine ⟨fun heq ↦ sacgMk_single_ne_zero M hnoloop i ?_, i, Or.inl h⟩
  rw [← h, heq, neg_add_cancel]

private theorem fin3_eq_of_ne_pair {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (had : a ≠ d) (hcd : c ≠ d) : b = d := by
  ext; have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
  have := Fin.val_ne_of_ne had; have := Fin.val_ne_of_ne hcd; omega

private theorem coloring_zsmul_eq_of_step {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (κ : (sacgGraph M).Coloring (Fin 3)) (i j : Fin m)
    (hstep : ∀ y : sacgGroup M,
      κ (y + sacgMk M (Pi.single i 1)) = κ (y + sacgMk M (Pi.single j 1)))
    (x : sacgGroup M) (k : ℤ) :
    κ (x + k • sacgMk M (Pi.single i 1)) = κ (x + k • sacgMk M (Pi.single j 1)) := by
  let ei := sacgMk M (Pi.single i 1); let ej := sacgMk M (Pi.single j 1)
  change κ (x + k • ei) = κ (x + k • ej)
  have hsub (y : sacgGroup M) : κ (y - ei) = κ (y - ej) := by
    have h := hstep (y - ei - ej); change κ (y - ei - ej + ei) = κ (y - ei - ej + ej) at h
    rwa [show y - ei - ej + ei = y - ej by abel,
      show y - ei - ej + ej = y - ei by abel, eq_comm] at h
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x + ((n : ℤ) + 1) • ei = (x + (n : ℤ) • ei) + ei by
        rw [add_smul, one_smul, add_assoc], hstep, add_right_comm, ih (x + ej),
      show x + ej + (n : ℤ) • ej = x + ((n : ℤ) + 1) • ej by rw [add_smul, one_smul]; abel]
  | pred n ih =>
    rw [show x + (-(n : ℤ) - 1) • ei = (x + (-(n : ℤ)) • ei) - ei by
        rw [sub_smul, one_smul, add_sub_assoc], hsub,
      show x + (-(n : ℤ)) • ei - ej = (x - ej) + (-(n : ℤ)) • ei by abel, ih (x - ej),
      show x - ej + (-(n : ℤ)) • ej = x + (-(n : ℤ) - 1) • ej by rw [sub_smul, one_smul]; abel]

private theorem coloring_three_zsmul_eq {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (κ : (sacgGraph M).Coloring (Fin 3)) (j : Fin m)
    (h3 : ∀ y : sacgGroup M, κ (y + (3 : ℤ) • sacgMk M (Pi.single j 1)) = κ y)
    (x : sacgGroup M) (k : ℤ) :
    κ (x + (3 * k) • sacgMk M (Pi.single j 1)) = κ x := by
  let ej := sacgMk M (Pi.single j 1); change κ (x + (3 * k) • ej) = κ x
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x + (3 * ((n : ℤ) + 1)) • ej = (x + (3 : ℤ) • ej) + (3 * (n : ℤ)) • ej by
        rw [show 3 * ((n : ℤ) + 1) = 3 + 3 * (n : ℤ) by ring, add_smul, add_assoc],
      ih (x + (3 : ℤ) • ej), h3 x]
  | pred n ih =>
    rw [show x + (3 * (-(n : ℤ) - 1)) • ej = (x - (3 : ℤ) • ej) + (3 * (-(n : ℤ))) • ej by
        rw [show 3 * (-(n : ℤ) - 1) = -3 + 3 * (-(n : ℤ)) by ring, add_smul, neg_smul]; abel,
      ih (x - (3 : ℤ) • ej)]
    have hb := h3 (x - (3 : ℤ) • ej); rwa [sub_add_cancel, eq_comm] at hb

/-- When $|y_{42}| = 1$ and $3 \mid y_{12} + y_{22} + y_{32}$, the loopless tri-triangle SACG
is not $3$-colorable. -/
theorem triTriangle_not_colorable_three (y12 y22 y32 y42 : ℤ)
    (hnoloop : ¬ HasLoops (triTriangleMatrix y12 y22 y32 y42))
    (hy42 : |y42| = 1) (hdvd : (3 : ℤ) ∣ y12 + y22 + y32) :
    ¬ (sacgGraph (triTriangleMatrix y12 y22 y32 y42)).Colorable 3 := by
  let M := triTriangleMatrix y12 y22 y32 y42; change ¬ (sacgGraph M).Colorable 3
  rintro ⟨κ⟩
  let e : Fin 4 → sacgGroup M := fun i ↦ sacgMk M (Pi.single i 1)
  have hcol0 : e 0 + e 1 + e 2 = 0 := by
    change sacgMk M (Pi.single 0 1) + sacgMk M (Pi.single 1 1) + sacgMk M (Pi.single 2 1) = 0
    rw [← map_add, ← map_add, sacgMk_apply, QuotientAddGroup.eq_zero_iff,
      mem_heubergerSubgroup_iff]
    refine ⟨![1, 0], ?_⟩
    dsimp only [M]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he0 : sacgMk M (Pi.single 0 1) = -(e 1 + e 2) :=
    eq_neg_of_add_eq_zero_left (by change e 0 + (e 1 + e 2) = 0; rw [← hcol0]; abel)
  have he1 : sacgMk M (Pi.single 1 1) = -(e 0 + e 2) :=
    eq_neg_of_add_eq_zero_left (by change e 1 + (e 0 + e 2) = 0; rw [← hcol0]; abel)
  have he2 : sacgMk M (Pi.single 2 1) = -(e 1 + e 0) :=
    eq_neg_of_add_eq_zero_left (by change e 2 + (e 1 + e 0) = 0; rw [← hcol0]; abel)
  have h01 : ∀ x : sacgGroup M, κ (x + e 0) = κ (x + e 1) := fun x ↦
    fin3_eq_of_ne_pair (κ.valid (sacgGraph_adj_add_single M hnoloop x 0))
      (κ.valid (sacgGraph_adj_sub_single M hnoloop x 2))
      (κ.valid (sacgGraph_adj_of_sub_eq_single M hnoloop 1 (by rw [he1]; abel)))
      (κ.valid (sacgGraph_adj_add_single M hnoloop x 1))
      (κ.valid (sacgGraph_adj_of_sub_eq_single M hnoloop 0 (by rw [he0]; abel))).symm
  have h12 : ∀ x : sacgGroup M, κ (x + e 1) = κ (x + e 2) := fun x ↦
    fin3_eq_of_ne_pair (κ.valid (sacgGraph_adj_add_single M hnoloop x 1))
      (κ.valid (sacgGraph_adj_sub_single M hnoloop x 0))
      (κ.valid (sacgGraph_adj_of_sub_eq_single M hnoloop 2 (by rw [he2]; abel)))
      (κ.valid (sacgGraph_adj_add_single M hnoloop x 2))
      (κ.valid (sacgGraph_adj_of_sub_eq_single M hnoloop 1 (by rw [he1]; abel))).symm
  have h02 : ∀ x : sacgGroup M, κ (x + e 0) = κ (x + e 2) := fun x ↦ (h01 x).trans (h12 x)
  have hne_pm2 (x : sacgGroup M) : κ (x + e 2) ≠ κ (x - e 2) := by
    rw [← h02 x]; exact κ.valid (sacgGraph_adj_of_sub_eq_single M hnoloop 1 (by rw [he1]; abel))
  have h2m1 (x : sacgGroup M) : κ (x - e 2) = κ (x + (2 : ℤ) • e 2) := by
    have h2e : x + (2 : ℤ) • e 2 = (x + e 2) + e 2 := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul, add_assoc]
    have hne_x2 : κ x ≠ κ (x + (2 : ℤ) • e 2) := by
      have h := (hne_pm2 (x + e 2)).symm; rwa [add_sub_cancel_right, ← h2e] at h
    exact fin3_eq_of_ne_pair (hne_pm2 x) (κ.valid (sacgGraph_adj_add_single M hnoloop x 2)).symm
      (κ.valid (sacgGraph_adj_sub_single M hnoloop x 2)).symm
      (by rw [h2e]; exact κ.valid (sacgGraph_adj_add_single M hnoloop (x + e 2) 2)) hne_x2
  have h3 (x : sacgGroup M) : κ (x + (3 : ℤ) • e 2) = κ x := by
    rw [show x + (3 : ℤ) • e 2 = (x + e 2) + (2 : ℤ) • e 2 by
      rw [show (3 : ℤ) = 1 + 2 by norm_num, add_smul, one_smul, ← add_assoc],
      ← h2m1 (x + e 2), add_sub_cancel_right]
  have hcol1 : y12 • e 0 + y22 • e 1 + y32 • e 2 + y42 • e 3 = 0 := by
    have hsum : sacgMk M (y12 • Pi.single 0 1 + y22 • Pi.single 1 1 +
        y32 • Pi.single 2 1 + y42 • Pi.single 3 1) = 0 := by
      rw [sacgMk_apply, QuotientAddGroup.eq_zero_iff, mem_heubergerSubgroup_iff]
      refine ⟨![0, 1], ?_⟩
      dsimp only [M]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa only [map_add, map_zsmul] using hsum
  rcases hdvd with ⟨k, hk⟩
  have hkeq : κ (y42 • e 3) = κ 0 := by
    have hneg : y42 • e 3 = 0 + (-y12) • e 0 + (-y22) • e 1 + (-y32) • e 2 := by
      rw [eq_neg_of_add_eq_zero_right hcol1, neg_add, neg_add, ← neg_smul, ← neg_smul,
        ← neg_smul, zero_add]
    rw [hneg, show 0 + (-y12) • e 0 + (-y22) • e 1 + (-y32) • e 2 =
        (0 + (-y22) • e 1 + (-y32) • e 2) + (-y12) • e 0 by abel,
      coloring_zsmul_eq_of_step M κ 0 2 h02,
      show (0 + (-y22) • e 1 + (-y32) • e 2) + (-y12) • e 2 =
        (0 + (-y12 - y32) • e 2) + (-y22) • e 1 by
        rw [sub_eq_add_neg (-y12) y32, add_smul]; abel,
      coloring_zsmul_eq_of_step M κ 1 2 h12, add_assoc, ← add_smul,
      show (-y12 - y32) + (-y22) = 3 * (-k) by linarith,
      coloring_three_zsmul_eq M κ 2 h3 0 (-k)]
  have hne0 : κ 0 ≠ κ (y42 • e 3) := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy42 with hy | hy
    · rw [hy, one_smul, ← zero_add (e 3)]; exact κ.valid (sacgGraph_adj_add_single M hnoloop 0 3)
    · rw [hy, neg_one_smul, ← zero_sub (e 3)]
      exact κ.valid (sacgGraph_adj_sub_single M hnoloop 0 3)
  exact hne0 hkeq.symm

/-- When $|y_{42}| = 1$ and $3 \mid y_{12} + y_{22} + y_{32}$, the loopless tri-triangle SACG
is $4$-colorable. -/
theorem triTriangle_colorable_four (y12 y22 y32 y42 : ℤ)
    (hnoloop : ¬ HasLoops (triTriangleMatrix y12 y22 y32 y42))
    (hy42 : |y42| = 1) (hdvd : (3 : ℤ) ∣ y12 + y22 + y32) :
    (sacgGraph (triTriangleMatrix y12 y22 y32 y42)).Colorable 4 := by
  let M := triTriangleMatrix y12 y22 y32 y42; change (sacgGraph M).Colorable 4
  rcases hdvd with ⟨m, hm⟩
  have hy2 : y42 * y42 = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy42 with h | h <;> simp [h]
  have hex : ∃ i₀ : Fin 3, ![y12, y22, y32] i₀ ≠ m := by
    by_contra h
    have h0 : y12 = m := not_not.mp fun hn ↦ h ⟨0, hn⟩
    have h1 : y22 = m := not_not.mp fun hn ↦ h ⟨1, hn⟩
    have h2 : y32 = m := not_not.mp fun hn ↦ h ⟨2, hn⟩
    apply hnoloop; rw [hasLoops_iff]; refine ⟨3, ![-(y42 * m), y42], ?_⟩; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, h2, hy2, mul_comm]
  obtain ⟨i₀, hi₀⟩ := hex
  let D : ℤ := 3 * (m - ![y12, y22, y32] i₀); let t : ℤ := if 0 ≤ D then 1 else -1
  let s : ℤ := y42 * t
  let φ : Fin 4 → ℤ := fun k ↦ if k.1 < 3 then (if k.1 = i₀.1 then -2 else 1) else s
  have hD_ne : D ≠ 0 := fun hD0 ↦ hi₀ (by omega)
  have hcol0 : (∑ k : Fin 4, M k 0 * φ k) = 0 := by
    rw [Fin.sum_univ_four]; fin_cases i₀ <;> simp [M, φ]
  have hcol1 : (∑ k : Fin 4, M k 1 * φ k) = D + t := by
    rw [Fin.sum_univ_four]
    have hsum02 : y12 * φ 0 + y22 * φ 1 + y32 * φ 2 = D := by
      dsimp only [φ, D]; fin_cases i₀ <;> simp <;> linarith
    have hys : y42 * s = t := by dsimp [s]; rw [← mul_assoc, hy2, one_mul]
    have h012 : M 0 1 * φ 0 + M 1 1 * φ 1 + M 2 1 * φ 2 + M 3 1 * φ 3 =
        (y12 * φ 0 + y22 * φ 1 + y32 * φ 2) + y42 * s := by simp [M, φ, add_assoc]
    rw [h012, hsum02, hys]
  let N : ℕ := (D + t).natAbs
  have hN4 : 4 ≤ N := by dsimp [N, D, t]; split_ifs <;> omega
  have hN_mod : N % 3 = 1 := by dsimp [N, D, t]; split_ifs <;> omega
  have hN5 : N ≠ 5 := by omega
  have : NeZero N := ⟨by omega⟩
  let f : (Fin 4 → ℤ) →+ ZMod N :=
    { toFun := fun v ↦ ∑ k : Fin 4, (v k : ZMod N) * (φ k : ZMod N)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hker : heubergerSubgroup M ≤ f.ker := by
    rintro _ ⟨u, rfl⟩
    rw [AddMonoidHom.mem_ker]; change f (M *ᵥ u) = 0
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm, Fin.sum_univ_two]
    have hfac (j : Fin 2) :
        (∑ i : Fin 4, (M i j : ZMod N) * (u j : ZMod N) * (φ i : ZMod N)) =
          (u j : ZMod N) * ((∑ i : Fin 4, M i j * φ i : ℤ) : ZMod N) := by
      rw [Int.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    have hcastN : ((D + t : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (D + t) N).mpr (Int.natCast_dvd.mpr dvd_rfl)
    rw [hfac 0, hcol0, Int.cast_zero, mul_zero, hfac 1, hcol1, hcastN, mul_zero, add_zero]
  let g : sacgGroup M →+ ZMod N := QuotientAddGroup.lift (heubergerSubgroup M) f hker
  let S : Set (ZMod N) := {z : ZMod N | z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2}
  have hs : s = 1 ∨ s = -1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy42 with hy | hy <;>
      dsimp [s, t] <;> split_ifs <;> simp [hy]
  have hφ_mem (k : Fin 4) : (φ k : ZMod N) ∈ S := by
    rw [Set.mem_ofPred_eq]; dsimp only [φ]; split_ifs
    · exact Or.inr (Or.inr (Or.inr (by norm_num)))
    · exact Or.inl (by norm_num)
    · rcases hs with h1 | h1 <;> simp [h1]
  have hneg_mem {z : ZMod N} (hz : z ∈ S) : -z ∈ S := by
    rcases hz with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inl rfl), Or.inl (neg_neg 1),
      Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl (neg_neg 2)))]
  have h0_nmem : (0 : ZMod N) ∉ S := by
    have hne (c : ℕ) (hc1 : 0 < c) (hc2 : c < N) : (c : ZMod N) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hc2] at h1; omega
    have h1 : (1 : ZMod N) ≠ 0 := by rw [← Nat.cast_one]; exact hne 1 (by omega) (by omega)
    have h2 : (2 : ZMod N) ≠ 0 := by
      change ((2 : ℕ) : ZMod N) ≠ 0; exact hne 2 (by omega) (by omega)
    rintro (h | h | h | h)
    exacts [h1 h.symm, h1 (neg_eq_zero.mp h.symm), h2 h.symm, h2 (neg_eq_zero.mp h.symm)]
  have hhom : sacgGraph M →g SimpleGraph.addCayley S :=
    { toFun := g
      map_rel' := fun {x y} hadj ↦ by
        rw [sacgGraph_adj_iff] at hadj; rw [SimpleGraph.addCayley_adj]
        have hstep : -g x + g y ∈ S := by
          rcases hadj with ⟨_, i, hi | hi⟩
          · rw [← map_neg, ← map_add, hi]; change f (Pi.single i 1) ∈ S
            simpa [f, Pi.single_apply] using hφ_mem i
          · rw [← map_neg, ← map_add, hi]; change f (-Pi.single i 1) ∈ S
            simpa [f, Pi.single_apply] using hneg_mem (hφ_mem i)
        exact ⟨fun heq ↦ h0_nmem (by rwa [heq, neg_add_cancel] at hstep), Or.inl hstep⟩ }
  exact (zmod_one_two_colorable_four hN4 hN5).of_hom hhom

/-- When $y_{42} \ne 0$ and it is not the case that $|y_{42}| = 1$ and $3 \mid y_{12} + y_{22} +
y_{32}$, the tri-triangle SACG is $3$-colorable. -/
theorem triTriangle_colorable_three (y12 y22 y32 y42 : ℤ)
    (hy42_ne : y42 ≠ 0) (hnot : ¬ (|y42| = 1 ∧ (3 : ℤ) ∣ y12 + y22 + y32)) :
    (sacgGraph (triTriangleMatrix y12 y22 y32 y42)).Colorable 3 := by
  let M := triTriangleMatrix y12 y22 y32 y42
  change (sacgGraph M).Colorable 3
  let K : ℕ := y42.natAbs; have hK : 0 < K := Int.natAbs_pos.mpr hy42_ne
  let ε : ℤ := if 0 ≤ y42 then 1 else -1
  have hy42_eq : y42 = ε * (K : ℤ) := by
    dsimp [ε, K]; split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h), neg_neg]
  have ha_ex : ∃ a : ℕ, K ≤ a ∧ a ≤ 2 * K ∧ (3 : ℤ) ∣ y12 + y22 + y32 + ε * (a : ℤ) := by
    by_cases hK2 : 2 ≤ K
    · rcases (by dsimp [ε]; split_ifs <;> omega :
          (y12 + y22 + y32 + ε * (K : ℤ)) % 3 = 0 ∨
          (y12 + y22 + y32 + ε * ((K + 1 : ℕ) : ℤ)) % 3 = 0 ∨
          (y12 + y22 + y32 + ε * ((K + 2 : ℕ) : ℤ)) % 3 = 0) with h | h | h
      exacts [⟨K, le_rfl, by omega, Int.dvd_of_emod_eq_zero h⟩,
        ⟨K + 1, by omega, by omega, Int.dvd_of_emod_eq_zero h⟩,
        ⟨K + 2, by omega, by omega, Int.dvd_of_emod_eq_zero h⟩]
    · have hK1 : K = 1 := by omega
      have habs : |y42| = 1 := by rw [hy42_eq, hK1]; dsimp [ε]; split_ifs <;> norm_num
      have hne0 : (y12 + y22 + y32) % 3 ≠ 0 :=
        fun h0 ↦ hnot ⟨habs, Int.dvd_of_emod_eq_zero h0⟩
      rcases (by dsimp [ε]; split_ifs <;> omega :
          (y12 + y22 + y32 + ε * ((1 : ℕ) : ℤ)) % 3 = 0 ∨
          (y12 + y22 + y32 + ε * ((2 : ℕ) : ℤ)) % 3 = 0) with h | h
      exacts [⟨1, by omega, by omega, Int.dvd_of_emod_eq_zero h⟩,
        ⟨2, by omega, by omega, Int.dvd_of_emod_eq_zero h⟩]
  obtain ⟨a, ha_lo, ha_hi, hdvd⟩ := ha_ex
  have : NeZero (3 * K) := ⟨by omega⟩
  let w : Fin 4 → ZMod (3 * K) := fun i ↦ if i.1 < 3 then K else a
  have hw : w 0 = K ∧ w 1 = K ∧ w 2 = K ∧ w 3 = a := ⟨rfl, rfl, rfl, rfl⟩
  have hM0 : M 0 0 = 1 ∧ M 1 0 = 1 ∧ M 2 0 = 1 ∧ M 3 0 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hM1 : M 0 1 = y12 ∧ M 1 1 = y22 ∧ M 2 1 = y32 ∧ M 3 1 = y42 := ⟨rfl, rfl, rfl, rfl⟩
  rcases hw with ⟨hw0, hw1, hw2, hw3⟩
  refine colorable_three_of_mod_interval hK M w (fun i ↦ ?_) (fun j ↦ ?_)
  · dsimp only [w]; split_ifs
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact ⟨le_rfl, by omega⟩
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact ⟨ha_lo, ha_hi⟩
  · fin_cases j
    · rw [Fin.sum_univ_four]
      change (M 0 0 : ZMod (3 * K)) * w 0 + (M 1 0 : ZMod (3 * K)) * w 1 +
        (M 2 0 : ZMod (3 * K)) * w 2 + (M 3 0 : ZMod (3 * K)) * w 3 = 0
      rw [hM0.1, hM0.2.1, hM0.2.2.1, hM0.2.2.2, hw0, hw1, hw2, hw3]
      rw [show ((1 : ℤ) : ZMod (3 * K)) * K + ((1 : ℤ) : ZMod (3 * K)) * K +
          ((1 : ℤ) : ZMod (3 * K)) * K + ((0 : ℤ) : ZMod (3 * K)) * a =
          ((3 * K : ℕ) : ZMod (3 * K)) by push_cast; ring, ZMod.natCast_self]
    · rw [Fin.sum_univ_four]
      change (M 0 1 : ZMod (3 * K)) * w 0 + (M 1 1 : ZMod (3 * K)) * w 1 +
        (M 2 1 : ZMod (3 * K)) * w 2 + (M 3 1 : ZMod (3 * K)) * w 3 = 0
      rcases hdvd with ⟨q, hq⟩
      have hz : y12 * (K : ℤ) + y22 * (K : ℤ) + y32 * (K : ℤ) + y42 * (a : ℤ) =
          ((3 * K : ℕ) : ℤ) * q := by
        rw [hy42_eq, show y12 * (K : ℤ) + y22 * (K : ℤ) + y32 * (K : ℤ) +
          ε * (K : ℤ) * (a : ℤ) = (K : ℤ) * (y12 + y22 + y32 + ε * (a : ℤ)) by ring, hq]
        push_cast; ring
      rw [hM1.1, hM1.2.1, hM1.2.2.1, hM1.2.2.2, hw0, hw1, hw2, hw3]
      have hcast := congrArg (Int.cast (R := ZMod (3 * K))) hz
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcast.trans (by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])

/-- Lemma 4.9: for a loopless tri-triangle matrix with $y_{42} \ne 0$, the chromatic number of
its SACG is $4$ if $|y_{42}| = 1$ and $3 \mid y_{12} + y_{22} + y_{32}$, and $3$ otherwise. -/
theorem triTriangle_chromaticNumber (y12 y22 y32 y42 : ℤ)
    (hnoloop : ¬ HasLoops (triTriangleMatrix y12 y22 y32 y42))
    (hy42_ne : y42 ≠ 0) :
    (sacgGraph (triTriangleMatrix y12 y22 y32 y42)).chromaticNumber =
      if |y42| = 1 ∧ (3 : ℤ) ∣ y12 + y22 + y32 then 4 else 3 := by
  let M := triTriangleMatrix y12 y22 y32 y42; change (sacgGraph M).chromaticNumber = _
  have hnotbip : ¬ (sacgGraph M).IsBipartite := by
    rw [isBipartite_iff_even_colSum M hnoloop]; intro heven; have h0 := heven 0
    have hsum : (∑ i : Fin 4, M i 0) = 3 := by dsimp only [M]; rw [Fin.sum_univ_four]; simp
    rw [hsum] at h0; exact absurd h0 (by decide)
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnotbip
  have h3le : (3 : ℕ∞) ≤ (sacgGraph M).chromaticNumber := by
    by_contra hlt; rw [not_le, show (3 : ℕ∞) = 2 + 1 by norm_num] at hlt
    exact hnotbip (Order.le_of_lt_add_one hlt)
  split_ifs with h
  · have hle4 : (sacgGraph M).chromaticNumber ≤ 4 :=
      (triTriangle_colorable_four y12 y22 y32 y42 hnoloop h.1 h.2).chromaticNumber_le
    have hnot3 : ¬ (sacgGraph M).Colorable 3 :=
      triTriangle_not_colorable_three y12 y22 y32 y42 hnoloop h.1 h.2
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable] at hnot3
    have h4le : (4 : ℕ∞) ≤ (sacgGraph M).chromaticNumber := by
      by_contra hlt; rw [not_le, show (4 : ℕ∞) = 3 + 1 by norm_num] at hlt
      exact hnot3 (by simpa only [Nat.cast_ofNat] using Order.le_of_lt_add_one hlt)
    exact le_antisymm hle4 h4le
  · have hle3 : (sacgGraph M).chromaticNumber ≤ 3 :=
      (triTriangle_colorable_three y12 y22 y32 y42 hy42_ne h).chromaticNumber_le
    exact le_antisymm hle3 h3le

/-- Every loopless `IsTriTriangleFour` matrix generates a SACG with chromatic number $4$. -/
theorem chromaticNumber_eq_four_of_isTriTriangleFour (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnoloop : ¬ HasLoops M) (htri : IsTriTriangleFour M) :
    (sacgGraph M).chromaticNumber = 4 := by
  obtain ⟨P, U, a, b, c, hP, hU, hdvd, hPMU⟩ := (isTriTriangleFour_iff M).mp htri
  have hchi : (sacgGraph M).chromaticNumber = (sacgGraph (P * M * U)).chromaticNumber := by
    rw [chromaticNumber_mul_unimodular (P * M) hU, chromaticNumber_signedPerm_mul M hP]
  have hnoloop' : ¬ HasLoops (P * M * U) := by
    rw [hasLoops_mul_unimodular (P * M) hU, hasLoops_signedPerm_mul M hP]; exact hnoloop
  rw [hchi, hPMU]; rw [hPMU] at hnoloop'
  have hmain := triTriangle_chromaticNumber a b c 1 hnoloop' one_ne_zero
  have hcond : |(1 : ℤ)| = 1 ∧ (3 : ℤ) ∣ a + b + c := ⟨abs_one, hdvd⟩
  rwa [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc] at hmain

end Papers.arxiv_2511_10813
