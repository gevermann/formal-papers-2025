module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Base Case `n = 4`: Modified-Weight KKT Analysis

This module formalizes the `n = 4` Karush--Kuhn--Tucker (KKT) analysis of Gan Yao
(`arXiv:2512.03489v1`) inside `namespace Papers.«arxiv-2512.03489»`, proving that the
modified-weight KKT system on `ZMod 4` has no solutions.

## Main declarations

- `phi4`: the modified weight `(0, 1, 8/5, 1)` on `ZMod 4`, with API lemmas `phi4_apply`,
  `phi4_zero`, `phi4_one`, `phi4_two`, `phi4_three`, `phi4_even`, and `phi4_nonneg`.
- `phi4Mat`: the `4 × 4` real symmetric matrix `\Phi(4)`, with `phi4Mat_apply`, `isSymm_phi4Mat`,
  and `four_mul_phi4Mat_mulVec`.
- `IsFourKKTSol`: the `n = 4` KKT system with multiplier `nu`, with `isFourKKTSol_iff`.
- `not_exists_isFourKKTSol_opposite_eq`: nonexistence of solutions when all opposite pairs agree
  (`lam j = lam (j + 2)`).
- `not_exists_isFourKKTSol_opposite_ne`: nonexistence of solutions when some opposite pair differs
  (`lam j₀ ≠ lam (j₀ + 2)`).
- `not_exists_isFourKKTSol`: unconditional nonexistence of solutions to the `n = 4` KKT system.

## Source correspondence

- `LSI_on_a_tower_of_Z_n.tex` (`arXiv:2512.03489v1`),
  `\label{Thm: Log Sobolev inequality n=4}`: modified weight `phi4`.
- `\label{Eqns: Lagrange for n=4, (0,1,8/5,1)}`: matrix `phi4Mat` and KKT predicate
  `IsFourKKTSol`.
- `\label{Lem: pairwise-opposite-equality, n=4}`: `not_exists_isFourKKTSol_opposite_eq`.
- `\label{Lem: one opposite pair unequal, n=4}`: `not_exists_isFourKKTSol_opposite_ne` and
  `not_exists_isFourKKTSol`.
-/

@[expose] public section

namespace Papers.arxiv_2512_03489

open scoped Matrix

/-! ### Modified weight `phi4` and operator matrix `phi4Mat` -/

/-- Modified length weight on `ZMod 4`, taking values `(0, 1, 8 / 5, 1)`. -/
noncomputable def phi4 (j : ZMod 4) : ℝ :=
  if j = 2 then 8 / 5 else min (j.val : ℝ) (4 - j.val)

theorem phi4_apply (j : ZMod 4) :
    phi4 j = if j = 2 then 8 / 5 else min (j.val : ℝ) (4 - j.val) :=
  rfl

@[simp]
theorem phi4_zero : phi4 0 = 0 := by
  rw [phi4_apply]; split_ifs with h
  · exact absurd h (by decide)
  · rw [ZMod.val_zero]; norm_num

@[simp]
theorem phi4_one : phi4 1 = 1 := by
  rw [phi4_apply]; split_ifs with h
  · exact absurd h (by decide)
  · rw [show (1 : ZMod 4).val = 1 by decide]; norm_num

@[simp]
theorem phi4_two : phi4 2 = 8 / 5 := by
  rw [phi4_apply]; split_ifs with h
  · norm_num
  · exact absurd rfl h

@[simp]
theorem phi4_three : phi4 3 = 1 := by
  rw [phi4_apply]; split_ifs with h
  · exact absurd h (by decide)
  · rw [show (3 : ZMod 4).val = 3 by decide]; norm_num

private lemma zmod4_cases {P : ZMod 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (j : ZMod 4) : P j := by
  fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3

private lemma zmod4_add_two_add_two (j : ZMod 4) : j + 2 + 2 = j := by
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]

private lemma zmod4_add_two_add_one (j : ZMod 4) : j + 2 + 1 = j - 1 := by
  rw [add_assoc, show (2 : ZMod 4) + 1 = -1 by decide, sub_eq_add_neg]

private lemma zmod4_add_two_sub_one (j : ZMod 4) : j + 2 - 1 = j + 1 := by
  rw [sub_eq_add_neg, add_assoc, show (2 : ZMod 4) + -1 = 1 by decide]

/-- Symmetry of the modified weight `phi4` under negation on `ZMod 4`. -/
theorem phi4_even (j : ZMod 4) : phi4 (-j) = phi4 j := by
  refine zmod4_cases (P := fun x ↦ phi4 (-x) = phi4 x) ?_ ?_ ?_ ?_ j
  · rw [show -(0 : ZMod 4) = 0 by decide]
  · rw [show -(1 : ZMod 4) = 3 by decide, phi4_three, phi4_one]
  · rw [show -(2 : ZMod 4) = 2 by decide]
  · rw [show -(3 : ZMod 4) = 1 by decide, phi4_one, phi4_three]

/-- Nonnegativity of the modified weight `phi4`. -/
theorem phi4_nonneg (j : ZMod 4) : 0 ≤ phi4 j := by
  refine zmod4_cases (P := fun x ↦ 0 ≤ phi4 x) ?_ ?_ ?_ ?_ j <;> simp; norm_num

/-- The `4 × 4` symmetric Dirichlet-form matrix `\Phi(4)` associated with `phi4`. -/
noncomputable def phi4Mat : Matrix (ZMod 4) (ZMod 4) ℝ :=
  Matrix.of fun j k ↦
    if j = k then 9 / 40 else if k = j + 2 then -(1 / 40) else -(1 / 10)

theorem phi4Mat_apply (j k : ZMod 4) :
    phi4Mat j k = if j = k then 9 / 40 else if k = j + 2 then -(1 / 40) else -(1 / 10) :=
  rfl

/-- `phi4Mat` is symmetric. -/
theorem isSymm_phi4Mat : phi4Mat.IsSymm := by
  apply Matrix.IsSymm.ext
  intro j k
  simp only [phi4Mat_apply]
  have hjk : (k = j + 2) ↔ (j = k + 2) :=
    ⟨fun h ↦ by subst h; exact (zmod4_add_two_add_two j).symm,
     fun h ↦ by subst h; exact (zmod4_add_two_add_two k).symm⟩
  by_cases h1 : j = k
  · subst h1; simp
  · simp only [h1, Ne.symm h1, ↓reduceIte, hjk]

private lemma zmod4_sum_shift (j : ZMod 4) (f : ZMod 4 → ℝ) :
    ∑ k : ZMod 4, f k = f j + f (j + 1) + f (j + 2) + f (j - 1) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j) f]
  change ∑ k : ZMod 4, f (j + k) = _
  have hsum : ∑ k : ZMod 4, f (j + k) = f (j + 0) + f (j + 1) + f (j + 2) + f (j + 3) :=
    Fin.sum_univ_four (fun k : ZMod 4 ↦ f (j + k))
  rw [hsum, add_zero, show (3 : ZMod 4) = -1 by decide, ← sub_eq_add_neg]

/-- Explicit coordinate formula for `4 * (phi4Mat *ᵥ lam) j`. -/
theorem four_mul_phi4Mat_mulVec (lam : ZMod 4 → ℝ) (j : ZMod 4) :
    4 * (phi4Mat *ᵥ lam) j =
      (9 / 10 : ℝ) * lam j - (2 / 5) * (lam (j + 1) + lam (j - 1)) - (1 / 10) * lam (j + 2) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [zmod4_sum_shift j (fun k ↦ phi4Mat j k * lam k)]
  simp only [phi4Mat_apply]
  have hne (a b : ZMod 4) (hab : a ≠ b) : j + a ≠ j + b := fun h ↦ hab (add_left_cancel h)
  have h01 : j ≠ j + 1 := by simpa using hne 0 1 (by decide)
  have h02 : j ≠ j + 2 := by simpa using hne 0 2 (by decide)
  have h03 : j ≠ j - 1 := by simpa [sub_eq_add_neg] using hne 0 (-1) (by decide)
  have h12 : j + 1 ≠ j + 2 := hne 1 2 (by decide)
  have h32 : j - 1 ≠ j + 2 := by simpa [sub_eq_add_neg] using hne (-1) 2 (by decide)
  simp [h01, h02, h03, h12, h32]
  ring

/-! ### KKT system `IsFourKKTSol` and `ZMod 4` shift lemmas -/

/-- KKT stationarity, normalization, nonnegativity, and complementarity conditions for the `n = 4`
entropy-Dirichlet functional with modified weight `phi4`. -/
def IsFourKKTSol (lam nu : ZMod 4 → ℝ) : Prop :=
  (∀ j : ZMod 4,
    -(lam j * Real.log (lam j)) +
      ((9 / 10 : ℝ) * lam j - (2 / 5) * (lam (j + 1) + lam (j - 1)) - (1 / 10) * lam (j + 2)) -
      nu j = 0) ∧
  (0 < ∑ k : ZMod 4, lam k ^ 2 ∧ ∑ k : ZMod 4, lam k ^ 2 < 4) ∧
  (∀ j : ZMod 4, 0 ≤ lam j) ∧
  (∀ j : ZMod 4, lam j * nu j = 0) ∧
  (∀ j : ZMod 4, 0 ≤ nu j)

theorem isFourKKTSol_iff (lam nu : ZMod 4 → ℝ) :
    IsFourKKTSol lam nu ↔
      (∀ j : ZMod 4,
        -(lam j * Real.log (lam j)) +
          ((9 / 10 : ℝ) * lam j - (2 / 5) * (lam (j + 1) + lam (j - 1)) -
            (1 / 10) * lam (j + 2)) - nu j = 0) ∧
      (0 < ∑ k : ZMod 4, lam k ^ 2 ∧ ∑ k : ZMod 4, lam k ^ 2 < 4) ∧
      (∀ j : ZMod 4, 0 ≤ lam j) ∧
      (∀ j : ZMod 4, lam j * nu j = 0) ∧
      (∀ j : ZMod 4, 0 ≤ nu j) :=
  Iff.rfl

/-! ### Pairwise-opposite-equality case -/

private lemma neg_mul_log_add_eight_fifths_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ -(x * Real.log x) + (8 / 5 : ℝ) * x) (Set.Ioo 0 (Real.sqrt 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 (Real.sqrt 2))
    (f' := fun x : ℝ ↦ 3 / 5 - Real.log x)
    (fun x hx ↦ (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).neg.add
      ((hasDerivAt_id x).const_mul (8 / 5))).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx
      have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).neg.add
        ((hasDerivAt_id x).const_mul (8 / 5))
      exact (h.congr_deriv (by simp only [id_eq]; field_simp [hx.1.ne']; ring)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx
      have hlog_sq : Real.log (x ^ 2) < Real.log 2 :=
        Real.log_lt_log (pow_pos hx.1 2) ((Real.lt_sqrt hx.1.le).mp hx.2)
      rw [Real.log_pow] at hlog_sq
      norm_num at hlog_sq
      linarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 6 / 5)])

/-- Nonexistence of solutions to the `n = 4` KKT system when all opposite pairs agree
(`lam j = lam (j + 2)` for all `j : ZMod 4`). -/
theorem not_exists_isFourKKTSol_opposite_eq :
    ¬ ∃ lam nu : ZMod 4 → ℝ, IsFourKKTSol lam nu ∧ ∀ j : ZMod 4, lam j = lam (j + 2) := by
  rintro ⟨lam, nu, hsol, hopp⟩
  obtain ⟨hstat, ⟨hsum_pos, hsum_lt⟩, hnonneg, hcompl, hnu_nonneg⟩ :=
    (isFourKKTSol_iff lam nu).1 hsol
  have hopp0 : lam 0 = lam 2 := hopp 0
  have hopp1 : lam 1 = lam 3 := hopp 1
  have hpos : ∀ j : ZMod 4, 0 < lam j := by
    intro j
    by_contra hj
    have hj0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hnonneg j)
    have hj2 : lam (j + 2) = 0 := (hopp j).symm.trans hj0
    have hjm1 : lam (j - 1) = lam (j + 1) := by
      have h := hopp (j + 1); rwa [add_right_comm, zmod4_add_two_add_one, eq_comm] at h
    have hkj := hstat j; rw [hj0, hj2, hjm1] at hkj
    have hle : (4 / 5 : ℝ) * lam (j + 1) ≤ 0 := by linarith [hnu_nonneg j]
    have hj1 : lam (j + 1) = 0 := le_antisymm (by linarith) (hnonneg (j + 1))
    have hsum0 : ∑ k : ZMod 4, lam k ^ 2 = 0 := by
      rw [zmod4_sum_shift j (fun k ↦ lam k ^ 2), hj0, hj1, hj2, hjm1.trans hj1]; norm_num
    linarith
  have hnu0 : ∀ j : ZMod 4, nu j = 0 := fun j ↦
    (mul_eq_zero.mp (hcompl j)).resolve_left (hpos j).ne'
  have hsum_pair : lam 0 ^ 2 + lam 1 ^ 2 < 2 := by
    have hsum_eq : ∑ k : ZMod 4, lam k ^ 2 = 2 * (lam 0 ^ 2 + lam 1 ^ 2) := by
      rw [zmod4_sum_shift 0 (fun k ↦ lam k ^ 2)]
      change lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 + lam 3 ^ 2 = 2 * (lam 0 ^ 2 + lam 1 ^ 2)
      rw [← hopp0, ← hopp1]; ring
    linarith
  have hmem0 : lam 0 ∈ Set.Ioo 0 (Real.sqrt 2) :=
    ⟨hpos 0, Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg (lam 1)])⟩
  have hmem1 : lam 1 ∈ Set.Ioo 0 (Real.sqrt 2) :=
    ⟨hpos 1, Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg (lam 0)])⟩
  have heq0 : -(lam 0 * Real.log (lam 0)) + (8 / 5 : ℝ) * lam 0 =
      (4 / 5 : ℝ) * (lam 0 + lam 1) := by
    have h := hstat 0; rw [hnu0 0] at h; simp only [zero_add, zero_sub] at h
    rw [← hopp0, show lam (-1 : ZMod 4) = lam 1 from hopp1.symm] at h; linarith
  have heq1 : -(lam 1 * Real.log (lam 1)) + (8 / 5 : ℝ) * lam 1 =
      (4 / 5 : ℝ) * (lam 0 + lam 1) := by
    have h := hstat 1
    rw [hnu0 1, show lam (1 + 2 : ZMod 4) = lam 1 from hopp1.symm,
      show lam (1 - 1 : ZMod 4) = lam 0 by simp,
      show lam (1 + 1 : ZMod 4) = lam 0 from hopp0.symm] at h
    linarith
  have hlam01 : lam 0 = lam 1 :=
    neg_mul_log_add_eight_fifths_strictMonoOn.injOn hmem0 hmem1 (heq0.trans heq1.symm)
  have hlt1 : lam 0 < 1 := by
    have hsq : lam 0 ^ 2 < 1 := by rw [← hlam01] at hsum_pair; linarith
    nlinarith [hpos 0]
  linarith [mul_neg_of_pos_of_neg (hpos 0) (Real.log_neg (hpos 0) hlt1)]

/-! ### One opposite pair unequal: Steps 1–3 -/

private noncomputable def F4 (x : ℝ) : ℝ := -(x * Real.log x) + x

private lemma F4_eq_of_isFourKKTSol {lam nu : ZMod 4 → ℝ} (hsol : IsFourKKTSol lam nu)
    (j : ZMod 4) :
    F4 (lam j) - nu j =
      (2 / 5 : ℝ) * (lam (j + 1) + lam (j - 1)) + (1 / 10 : ℝ) * (lam j + lam (j + 2)) := by
  have h := ((isFourKKTSol_iff lam nu).1 hsol).1 j
  dsimp [F4]
  linarith

private lemma F4_opposite_eq_of_isFourKKTSol {lam nu : ZMod 4 → ℝ} (hsol : IsFourKKTSol lam nu)
    (j : ZMod 4) : F4 (lam j) - nu j = F4 (lam (j + 2)) - nu (j + 2) := by
  have hj := F4_eq_of_isFourKKTSol hsol j
  have hj2 := F4_eq_of_isFourKKTSol hsol (j + 2)
  rw [zmod4_add_two_add_one, zmod4_add_two_sub_one, zmod4_add_two_add_two] at hj2
  linarith

private lemma fourKKT_pos_and_nu_zero {lam nu : ZMod 4 → ℝ} (hsol : IsFourKKTSol lam nu) :
    (∀ j : ZMod 4, 0 < lam j) ∧ (∀ j : ZMod 4, nu j = 0) := by
  obtain ⟨_, ⟨hsum_pos, hsum_lt⟩, hnonneg, hcompl, hnu_nonneg⟩ := (isFourKKTSol_iff lam nu).1 hsol
  have hpos : ∀ j : ZMod 4, 0 < lam j := by
    intro j
    by_contra hj
    have hj0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hnonneg j)
    by_cases heq : lam j = lam (j + 2)
    · have hj2 : lam (j + 2) = 0 := heq.symm.trans hj0
      have hF := F4_eq_of_isFourKKTSol hsol j
      rw [show F4 (lam j) = 0 by simp [F4, hj0], hj0, hj2] at hF
      have hj1 : lam (j + 1) = 0 := le_antisymm (by linarith [hnu_nonneg j, hnonneg (j - 1)])
        (hnonneg (j + 1))
      have hjm1 : lam (j - 1) = 0 := le_antisymm (by linarith [hnu_nonneg j, hnonneg (j + 1)])
        (hnonneg (j - 1))
      have hsum0 : ∑ k : ZMod 4, lam k ^ 2 = 0 := by
        rw [zmod4_sum_shift j (fun k ↦ lam k ^ 2), hj0, hj1, hj2, hjm1]; norm_num
      linarith
    · have hj2_pos : 0 < lam (j + 2) :=
        lt_of_le_of_ne (hnonneg (j + 2)) (fun h ↦ heq (hj0.trans h))
      have hnu2 : nu (j + 2) = 0 := (mul_eq_zero.mp (hcompl (j + 2))).resolve_left hj2_pos.ne'
      have hF := F4_opposite_eq_of_isFourKKTSol hsol j
      rw [show F4 (lam j) = 0 by simp [F4, hj0], hnu2, sub_zero] at hF
      have hF_nonpos : F4 (lam (j + 2)) ≤ 0 := by linarith [hnu_nonneg j]
      have hlog_ge : 1 ≤ Real.log (lam (j + 2)) := by dsimp [F4] at hF_nonpos; nlinarith [hj2_pos]
      have hexp_le : Real.exp 1 ≤ lam (j + 2) :=
        (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hj2_pos)
      have hgt2 : 2 < lam (j + 2) :=
        lt_of_lt_of_le (lt_trans (by norm_num) Real.exp_one_gt_d9) hexp_le
      have hsq_gt4 : 4 < lam (j + 2) ^ 2 := by nlinarith
      have hsum_ge : lam (j + 2) ^ 2 ≤ ∑ k : ZMod 4, lam k ^ 2 := by
        rw [zmod4_sum_shift j (fun k ↦ lam k ^ 2)]
        linarith [sq_nonneg (lam j), sq_nonneg (lam (j + 1)), sq_nonneg (lam (j - 1))]
      linarith
  exact ⟨hpos, fun j ↦ (mul_eq_zero.mp (hcompl j)).resolve_left (hpos j).ne'⟩

private lemma hasDerivAt_F4 {x : ℝ} (hx : x ≠ 0) : HasDerivAt F4 (-Real.log x) x := by
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx)).neg.add (hasDerivAt_id x)
  exact h.congr_deriv (by simp only [id_eq]; field_simp [hx]; ring)

private lemma F4_strictMonoOn_Ioc : StrictMonoOn F4 (Set.Ioc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1) (f' := fun x ↦ -Real.log x)
    (fun x hx ↦ (hasDerivAt_F4 hx.1.ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hasDerivAt_F4 hx.1.ne').hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioc] at hx; linarith [Real.log_neg hx.1 hx.2])

private lemma F4_strictAntiOn_Ici : StrictAntiOn F4 (Set.Ici 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1) (f' := fun x ↦ -Real.log x)
    (fun x hx ↦ (hasDerivAt_F4 (lt_of_lt_of_le zero_lt_one hx).ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_F4 (lt_trans zero_lt_one hx).ne').hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; linarith [Real.log_pos hx])

private lemma F4_lt_two_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : F4 x < F4 (2 - x) := by
  let theta : ℝ → ℝ := fun t ↦ F4 t - F4 (2 - t)
  have hsm : StrictMonoOn theta (Set.Ioc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1)
      (f' := fun t ↦ -Real.log (t * (2 - t))) ?_ ?_ ?_
    · intro t ht
      have hc2 : ContinuousAt (fun u : ℝ ↦ F4 (2 - u)) t :=
        (hasDerivAt_F4 (by linarith [ht.2] : (2 - t) ≠ 0)).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      exact ((hasDerivAt_F4 ht.1.ne').continuousAt.sub hc2).continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have h2 := (hasDerivAt_F4 (by linarith [ht.2] : (2 - t) ≠ 0)).comp t
        ((hasDerivAt_id t).const_sub 2)
      refine ((hasDerivAt_F4 ht.1.ne').sub h2).congr_deriv ?_ |>.hasDerivWithinAt
      rw [Real.log_mul ht.1.ne' (by linarith [ht.2])]; ring
    · intro t ht
      rw [interior_Ioc] at ht
      have hprod : 0 < t * (2 - t) ∧ t * (2 - t) < 1 :=
        ⟨mul_pos ht.1 (by linarith [ht.2]), by nlinarith [ht.1, ht.2]⟩
      linarith [Real.log_neg hprod.1 hprod.2]
  have htheta1 : theta 1 = 0 := by dsimp [theta]; norm_num [F4]
  have hlt : theta x < theta 1 := hsm ⟨hx0, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  dsimp [theta] at hlt; linarith

private lemma opposite_pair_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (hF : F4 a = F4 b) : a < 1 ∧ 1 < b ∧ 2 < a + b ∧ 2 < a ^ 2 + b ^ 2 := by
  have hb1 : 1 < b := by
    by_contra hb_le; have hle1 : b ≤ 1 := not_lt.mp hb_le
    exact (F4_strictMonoOn_Ioc ⟨ha, hab.le.trans hle1⟩ ⟨hb, hle1⟩ hab).ne hF
  have ha1 : a < 1 := by
    by_contra ha_ge; exact (F4_strictAntiOn_Ici (not_lt.mp ha_ge) hb1.le hab).ne hF.symm
  have hFb_lt : F4 b < F4 (2 - a) := hF ▸ F4_lt_two_sub ha ha1
  have hsum : 2 < a + b := by
    by_contra hle
    have hmono := F4_strictAntiOn_Ici.antitoneOn hb1.le (by linarith : 1 ≤ 2 - a) (by linarith)
    linarith
  exact ⟨ha1, hb1, hsum, by nlinarith [sq_nonneg (a - b)]⟩

private lemma fourKKT_opposite_ne_reduce {lam nu : ZMod 4 → ℝ} (hsol : IsFourKKTSol lam nu)
    (hne : ∃ j₀ : ZMod 4, lam j₀ ≠ lam (j₀ + 2)) :
    ∃ j₁ : ZMod 4,
      0 < lam j₁ ∧ lam j₁ < 1 ∧ 1 < lam (j₁ + 2) ∧ lam (j₁ + 2) < 2 ∧
      0 < lam (j₁ + 1) ∧ lam (j₁ + 1) < 1 ∧ lam (j₁ - 1) = lam (j₁ + 1) ∧
      -(lam j₁ * Real.log (lam j₁)) + (9 / 10 : ℝ) * lam j₁ - (1 / 10) * lam (j₁ + 2) -
        (4 / 5) * lam (j₁ + 1) = 0 ∧
      -(lam (j₁ + 2) * Real.log (lam (j₁ + 2))) + (9 / 10 : ℝ) * lam (j₁ + 2) -
        (1 / 10) * lam j₁ - (4 / 5) * lam (j₁ + 1) = 0 ∧
      -(lam (j₁ + 1) * Real.log (lam (j₁ + 1))) + (4 / 5 : ℝ) * lam (j₁ + 1) -
        (2 / 5) * (lam j₁ + lam (j₁ + 2)) = 0 := by
  obtain ⟨hpos, hnu0⟩ := fourKKT_pos_and_nu_zero hsol
  obtain ⟨hstat, ⟨_, hsum_lt⟩, _, _, _⟩ := (isFourKKTSol_iff lam nu).1 hsol
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ZMod 4, lam j₁ < lam (j₁ + 2) := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact ⟨j₀, hlt⟩
    · exact ⟨j₀ + 2, by rwa [zmod4_add_two_add_two]⟩
  have hF1 : F4 (lam j₁) = F4 (lam (j₁ + 2)) := by
    have h := F4_opposite_eq_of_isFourKKTSol hsol j₁; rw [hnu0 j₁, hnu0 (j₁ + 2)] at h; linarith
  obtain ⟨ha1, hb1, _, hsq1⟩ := opposite_pair_bounds (hpos j₁) (hpos (j₁ + 2)) hj₁ hF1
  have heq_other : lam (j₁ + 1) = lam (j₁ + 1 + 2) := by
    by_contra hne_other
    have hsq2 : 2 < lam (j₁ + 1) ^ 2 + lam (j₁ + 1 + 2) ^ 2 := by
      have hF2 : F4 (lam (j₁ + 1)) = F4 (lam (j₁ + 1 + 2)) := by
        have h := F4_opposite_eq_of_isFourKKTSol hsol (j₁ + 1)
        rw [hnu0 (j₁ + 1), hnu0 (j₁ + 1 + 2)] at h; linarith
      rcases lt_or_gt_of_ne hne_other with hlt | hgt
      · exact (opposite_pair_bounds (hpos (j₁ + 1)) (hpos (j₁ + 1 + 2)) hlt hF2).2.2.2
      · linarith [(opposite_pair_bounds (hpos (j₁ + 1 + 2)) (hpos (j₁ + 1)) hgt hF2.symm).2.2.2]
    have hsum_eq : ∑ k : ZMod 4, lam k ^ 2 =
        (lam j₁ ^ 2 + lam (j₁ + 2) ^ 2) + (lam (j₁ + 1) ^ 2 + lam (j₁ + 1 + 2) ^ 2) := by
      rw [zmod4_sum_shift j₁ (fun k ↦ lam k ^ 2),
        show j₁ + 1 + 2 = j₁ - 1 by rw [add_right_comm, zmod4_add_two_add_one]]; ring
    linarith
  have heq_m1 : lam (j₁ - 1) = lam (j₁ + 1) := by
    rw [← zmod4_add_two_add_one j₁, add_right_comm]; exact heq_other.symm
  have hsum_eq : ∑ k : ZMod 4, lam k ^ 2 =
      lam j₁ ^ 2 + lam (j₁ + 2) ^ 2 + 2 * lam (j₁ + 1) ^ 2 := by
    rw [zmod4_sum_shift j₁ (fun k ↦ lam k ^ 2), heq_m1]; ring
  have hb2 : lam (j₁ + 2) < 2 := by
    have hsq_lt : lam (j₁ + 2) ^ 2 < 4 := by
      linarith [sq_nonneg (lam j₁), sq_nonneg (lam (j₁ + 1))]
    nlinarith [hpos (j₁ + 2)]
  have hc1 : lam (j₁ + 1) < 1 := by
    have hsq_lt : lam (j₁ + 1) ^ 2 < 1 := by linarith
    nlinarith [hpos (j₁ + 1)]
  refine ⟨j₁, hpos j₁, ha1, hb1, hb2, hpos (j₁ + 1), hc1, heq_m1, ?_, ?_, ?_⟩
  · have h := hstat j₁; rw [hnu0 j₁, heq_m1] at h; linarith
  · have h := hstat (j₁ + 2)
    rw [hnu0 (j₁ + 2), zmod4_add_two_add_one, zmod4_add_two_sub_one, zmod4_add_two_add_two,
      heq_m1] at h; linarith
  · have h := hstat (j₁ + 1)
    rw [hnu0 (j₁ + 1), show j₁ + 1 + 1 = j₁ + 2 by ring, show j₁ + 1 - 1 = j₁ by ring,
      ← heq_other] at h; linarith

/-! ### Step 4a: Ratio bound `r < 8`, positivity of `A`, and reduction to `h4(r) = 0` -/

private noncomputable def polyA (x : ℝ) : ℝ :=
  4 * x * Real.log x - (2 / 5 : ℝ) * (x ^ 2 - 1)

private noncomputable def polyB (x : ℝ) : ℝ :=
  x ^ 2 - 10 * x * Real.log x - 1

private noncomputable def polyN (x : ℝ) : ℝ :=
  -4 * x ^ 2 + 8 * x * Real.log x + 4

private noncomputable def h4Fun (x : ℝ) : ℝ :=
  Real.log (polyA x) + polyN x / polyB x - Real.log (16 * (x - 1) / 5) -
    x * Real.log x / (x - 1) + 1

private lemma polyB_eq (x : ℝ) : polyB x = -(5 / 2 : ℝ) * polyA x := by
  dsimp [polyA, polyB]
  ring

private lemma solve_log_ab_of_F4_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) (hF : F4 a = F4 b) :
    let r := b / a
    1 < r ∧
      Real.log a = 1 - r * Real.log r / (r - 1) ∧
      Real.log b = 1 - Real.log r / (r - 1) := by
  intro r
  have hr1 : 1 < r := (one_lt_div ha).mpr hab
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrm1 : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
  have hb_eq : b = r * a := by dsimp [r]; field_simp [ha.ne']
  have hlog_b : Real.log b = Real.log r + Real.log a := by
    rw [hb_eq, Real.log_mul hr0.ne' ha.ne']
  have hlin : -Real.log a + 1 = -r * (Real.log r + Real.log a) + r := by
    dsimp [F4] at hF
    rw [hb_eq, Real.log_mul hr0.ne' ha.ne'] at hF
    exact mul_left_cancel₀ ha.ne' (by linarith)
  have hlog_a : Real.log a = 1 - r * Real.log r / (r - 1) := by
    have h1 : (r - 1) * Real.log a = (r - 1) - r * Real.log r := by linarith
    field_simp [hrm1]
    linarith
  have hlog_b' : Real.log b = 1 - Real.log r / (r - 1) := by
    rw [hlog_b, hlog_a]
    field_simp [hrm1]
    ring
  exact ⟨hr1, hlog_a, hlog_b'⟩

private lemma log_div_sub_one_antitoneOn :
    AntitoneOn (fun x : ℝ ↦ Real.log x / (x - 1)) (Set.Ioi 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 1)
    (f' := fun x ↦ (x⁻¹ * (x - 1) - Real.log x) / (x - 1) ^ 2) ?_ ?_ ?_
  · intro x hx
    exact ((Real.continuousAt_log (lt_trans zero_lt_one hx).ne').div
      (continuous_id.sub continuous_const).continuousAt (sub_pos.mpr hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hd := (Real.hasDerivAt_log (lt_trans zero_lt_one hx).ne').div
      ((hasDerivAt_id x).sub_const 1) (sub_pos.mpr hx).ne'
    exact (hd.congr_deriv (by simp only [id_eq]; ring)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    have hmul : x⁻¹ * (x - 1) = 1 - x⁻¹ := by field_simp [hxpos.ne']
    have hnum : x⁻¹ * (x - 1) - Real.log x ≤ 0 := by
      linarith [Real.one_sub_inv_le_log_of_pos hxpos]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)

private lemma ratio_lt_eight {a b : ℝ} (ha : 0 < a) (hb2 : b < 2) (hab : a < b)
    (hF : F4 a = F4 b) : b / a < 8 := by
  obtain ⟨hr1, _, hlog_b⟩ := solve_log_ab_of_F4_eq ha hab hF
  have hlt_log2 : Real.log b < Real.log 2 := Real.log_lt_log (lt_trans ha hab) hb2
  have hlow : 1 - Real.log 2 < Real.log (b / a) / (b / a - 1) := by linarith
  by_contra hr8
  have hanti := log_div_sub_one_antitoneOn (by norm_num : (1 : ℝ) < 8) hr1 (not_lt.mp hr8)
  have hlog8 : Real.log (8 : ℝ) / (8 - 1) = (3 / 7 : ℝ) * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    ring
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith

private lemma hasDerivAt_polyA (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt polyA (4 * Real.log x + 4 - (4 / 5 : ℝ) * x) x := by
  have h1 := ((hasDerivAt_id x).const_mul 4).mul (Real.hasDerivAt_log hx)
  have h2 := ((hasDerivAt_pow 2 x).sub_const 1).const_mul (2 / 5 : ℝ)
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq]
  field_simp [hx]
  ring

private lemma polyA_pos_on_Ioc {x : ℝ} (hx1 : 1 < x) (hx8 : x ≤ 8) : 0 < polyA x := by
  have hsm : StrictMonoOn polyA (Set.Icc 1 8) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 8)
      (f' := fun t ↦ 4 * Real.log t + 4 - (4 / 5 : ℝ) * t)
      (fun t ht ↦
        (hasDerivAt_polyA t (lt_of_lt_of_le zero_lt_one ht.1).ne').continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hasDerivAt_polyA t (lt_trans zero_lt_one ht.1).ne').hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        by_cases ht4 : t ≤ 4
        · linarith [Real.log_nonneg ht.1.le]
        · have hlog4 : Real.log 4 ≤ Real.log t :=
            Real.log_le_log (by norm_num) (not_le.mp ht4).le
          have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith [lt_trans (by norm_num : (0.69 : ℝ) < _) Real.log_two_gt_d9, ht.2])
  have hA1 : polyA 1 = 0 := by simp [polyA]
  linarith [hsm ⟨le_rfl, by norm_num⟩ ⟨hx1.le, hx8⟩ hx1]

private lemma h4Fun_eq_zero_of_three_var {a b c : ℝ}
    (ha : 0 < a) (hb2 : b < 2) (hab : a < b)
    (heq1 : -(a * Real.log a) + (9 / 10 : ℝ) * a - (1 / 10) * b - (4 / 5) * c = 0)
    (heq2 : -(b * Real.log b) + (9 / 10 : ℝ) * b - (1 / 10) * a - (4 / 5) * c = 0)
    (heq3 : -(c * Real.log c) + (4 / 5 : ℝ) * c - (2 / 5) * (a + b) = 0) :
    h4Fun (b / a) = 0 := by
  let r := b / a
  have hF : F4 a = F4 b := by dsimp [F4]; linarith
  obtain ⟨hr1, hlog_a, hlog_b⟩ := solve_log_ab_of_F4_eq ha hab hF
  have hr8 : r < 8 := ratio_lt_eight ha hb2 hab hF
  have hA_pos : 0 < polyA r := polyA_pos_on_Ioc hr1 hr8.le
  have hB_neg : polyB r < 0 := by rw [polyB_eq]; linarith
  have hrm1_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hb_eq : b = r * a := by dsimp [r]; field_simp [ha.ne']
  have hc_eq : c = a * polyA r / (16 * (r - 1) / 5) := by
    have h45c : (4 / 5 : ℝ) * c = a * polyA r / (4 * (r - 1)) := by
      have hsub : (4 / 5 : ℝ) * c = -(a * Real.log a) + (9 / 10 : ℝ) * a - (1 / 10) * b := by
        linarith
      rw [hsub, hlog_a, hb_eq]; dsimp [polyA]; field_simp [hrm1_pos.ne']; ring
    have hmul : 4 * (r - 1) * ((4 / 5 : ℝ) * c) = a * polyA r := by
      rw [h45c]; field_simp [hrm1_pos.ne']
    field_simp [hrm1_pos.ne']; linarith
  have hlog_c1 : Real.log c =
      Real.log (polyA r) - Real.log (16 * (r - 1) / 5) - r * Real.log r / (r - 1) + 1 := by
    have hden_pos : 0 < 16 * (r - 1) / 5 := by positivity
    rw [hc_eq, Real.log_div (mul_pos ha hA_pos).ne' hden_pos.ne',
      Real.log_mul ha.ne' hA_pos.ne', hlog_a]; ring
  have h8c : 8 * c = 4 * (a + b) - 5 * (a * Real.log a + b * Real.log b) := by linarith
  have h8c_eq : 8 * c = -(a / (r - 1)) * polyB r := by
    rw [h8c, hlog_a, hlog_b, hb_eq]; dsimp [polyB]; field_simp [hrm1_pos.ne']; ring
  have h8c_log_eq : 8 * c * Real.log c = (a / (r - 1)) * polyN r := by
    have h4 : 8 * c * Real.log c = -4 * (a * Real.log a + b * Real.log b) := by linarith
    rw [h4, hlog_a, hlog_b, hb_eq]; dsimp [polyN]; field_simp [hrm1_pos.ne']; ring
  have hlog_c2 : Real.log c = -(polyN r / polyB r) := by
    have hmul : -(a / (r - 1)) * polyB r * Real.log c = (a / (r - 1)) * polyN r :=
      h8c_eq ▸ h8c_log_eq
    have hmul'' := mul_left_cancel₀ (div_pos ha hrm1_pos).ne' (by linarith :
      (a / (r - 1)) * (polyB r * Real.log c) = (a / (r - 1)) * (-polyN r))
    field_simp [hB_neg.ne]; linarith
  dsimp [h4Fun]
  change Real.log (polyA r) + polyN r / polyB r - Real.log (16 * (r - 1) / 5) -
    r * Real.log r / (r - 1) + 1 = 0
  linarith [hlog_c1, hlog_c2]

/-! ### Step 4b: Right-hand limit `h4Fun x → 0` as `x → 1⁺` -/

private lemma tendsto_h4Fun_nhdsGT_one :
    Filter.Tendsto h4Fun (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have slope_tend (f : ℝ → ℝ) (d : ℝ) (h1 : f 1 = 0) (hd : HasDerivAt f d 1) :
      Filter.Tendsto (fun x : ℝ ↦ f x / (x - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 1)).congr
      (fun x ↦ by simp [slope_def_field, h1])
  have hA_slope := slope_tend polyA (16 / 5) (by simp [polyA])
    ((hasDerivAt_polyA 1 one_ne_zero).congr_deriv (by norm_num))
  have hlogA_tend : Filter.Tendsto
      (fun x : ℝ ↦ Real.log ((polyA x / (x - 1)) / (16 / 5)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hdiv := hA_slope.div_const (16 / 5)
    rw [div_self (by norm_num : (16 / 5 : ℝ) ≠ 0)] at hdiv
    have hlog1 : Filter.Tendsto Real.log (nhds (1 : ℝ)) (nhds 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    exact hlog1.comp hdiv
  have hlog_term : Filter.Tendsto
      (fun x : ℝ ↦ Real.log (polyA x) - Real.log (16 * (x - 1) / 5))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    refine hlogA_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 8)] with x hx
    have hA_pos : 0 < polyA x := polyA_pos_on_Ioc hx.1 hx.2.le
    have h16_pos : 0 < 16 * (x - 1) / 5 := by linarith [hx.1]
    rw [show (polyA x / (x - 1)) / (16 / 5) = polyA x / (16 * (x - 1) / 5) by
        field_simp [(sub_pos.mpr hx.1).ne'],
      Real.log_div hA_pos.ne' h16_pos.ne']
  have hN_slope := slope_tend polyN 0 (by simp [polyN]) (by
    have h := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (-4 : ℝ)).add
      (((hasDerivAt_id 1).const_mul (8 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero))).add_const 4
    exact h.congr_deriv (by norm_num))
  have hB_slope := slope_tend polyB (-8) (by simp [polyB]) (by
    have h := (((hasDerivAt_pow 2 (1 : ℝ)).sub
      (((hasDerivAt_id 1).const_mul (10 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero))).sub_const 1)
    exact h.congr_deriv (by norm_num))
  have hNB_tend : Filter.Tendsto (fun x : ℝ ↦ polyN x / polyB x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hq := hN_slope.div hB_slope (by norm_num : (-8 : ℝ) ≠ 0)
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp only [Pi.div_apply]; field_simp [(sub_pos.mpr hx).ne']
  have hxlog_slope := slope_tend (fun x : ℝ ↦ x * Real.log x) 1 (by simp)
    (((hasDerivAt_id (1 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero)).congr_deriv (by norm_num))
  have hxlog_tend : Filter.Tendsto (fun x : ℝ ↦ -(x * Real.log x / (x - 1)) + 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by simpa using hxlog_slope.neg.add_const (1 : ℝ)
  have hsum := (hlog_term.add hNB_tend).add hxlog_tend
  rw [show (0 : ℝ) + 0 + 0 = 0 by norm_num] at hsum
  exact hsum.congr (fun x ↦ by dsimp [h4Fun]; ring)

/-! ### Step 4c: Monotonicity of `h4Fun` on `(1, 8)` via the auxiliary polynomial chain -/

private noncomputable def evalTerm (t : ℤ × ℕ × ℤ) (x : ℝ) : ℝ :=
  (t.2.2 : ℝ) * x ^ t.1 * Real.log x ^ t.2.1

private noncomputable def evalLogPoly : List (ℤ × ℕ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | t :: ts, x => evalTerm t x + evalLogPoly ts x

private def derivTerms : List (ℤ × ℕ × ℤ) → List (ℤ × ℕ × ℤ)
  | [] => []
  | (p, q, c) :: ts =>
    (p - 1, q, c * p) ::
      (match q with
      | 0 => derivTerms ts
      | q' + 1 => (p - 1, q', c * (q' + 1 : ℤ)) :: derivTerms ts)

private def mulX (k : ℤ) : List (ℤ × ℕ × ℤ) → List (ℤ × ℕ × ℤ)
  | [] => []
  | (p, q, c) :: ts => (p + k, q, c) :: mulX k ts

private def insertTerm (t : ℤ × ℕ × ℤ) : List (ℤ × ℕ × ℤ) → List (ℤ × ℕ × ℤ)
  | [] => if t.2.2 = 0 then [] else [t]
  | u :: ts =>
    if t.2.2 = 0 then u :: ts
    else if t.1 = u.1 ∧ t.2.1 = u.2.1 then
      if t.2.2 + u.2.2 = 0 then ts else (t.1, t.2.1, t.2.2 + u.2.2) :: ts
    else if t.1 < u.1 ∨ (t.1 = u.1 ∧ t.2.1 < u.2.1) then t :: u :: ts
    else u :: insertTerm t ts

private def normTerms : List (ℤ × ℕ × ℤ) → List (ℤ × ℕ × ℤ)
  | [] => []
  | t :: ts => insertTerm t (normTerms ts)

private def sumAtOne (ts : List (ℤ × ℕ × ℤ)) : ℤ :=
  ((ts.filter fun t ↦ t.2.1 == 0).map fun t ↦ t.2.2).sum

private lemma evalTerm_insertTerm (t : ℤ × ℕ × ℤ) (ts : List (ℤ × ℕ × ℤ)) (x : ℝ) :
    evalLogPoly (insertTerm t ts) x = evalTerm t x + evalLogPoly ts x := by
  rcases t with ⟨p, q, c⟩
  by_cases hc0 : c = 0
  · subst hc0
    cases ts <;> simp [insertTerm, evalLogPoly, evalTerm]
  · induction ts with
    | nil => simp [insertTerm, hc0, evalLogPoly]
    | cons u ts ih =>
      rcases u with ⟨p', q', c'⟩
      dsimp only [insertTerm]
      simp only [hc0, ↓reduceIte]
      split_ifs with h1 h2 h3
      · obtain ⟨hp, hq⟩ := h1
        subst hp hq
        have hc_add : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast h2
        simp only [evalLogPoly, evalTerm]
        have hfac : (c : ℝ) * x ^ p * Real.log x ^ q + (c' : ℝ) * x ^ p * Real.log x ^ q =
            ((c : ℝ) + (c' : ℝ)) * (x ^ p * Real.log x ^ q) := by ring
        rw [← add_assoc, hfac, hc_add, zero_mul, zero_add]
      · obtain ⟨hp, hq⟩ := h1
        subst hp hq
        simp only [evalLogPoly, evalTerm, Int.cast_add]
        ring
      · simp [evalLogPoly]
      · simp [evalLogPoly, ih]
        ring

private lemma evalLogPoly_normTerms (ts : List (ℤ × ℕ × ℤ)) (x : ℝ) :
    evalLogPoly (normTerms ts) x = evalLogPoly ts x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [normTerms, evalLogPoly]
    rw [evalTerm_insertTerm, ih]

private lemma evalLogPoly_mulX (k : ℤ) (ts : List (ℤ × ℕ × ℤ)) {x : ℝ} (hx : x ≠ 0) :
    evalLogPoly (mulX k ts) x = x ^ k * evalLogPoly ts x := by
  induction ts with
  | nil => simp [mulX, evalLogPoly]
  | cons t ts ih =>
    rcases t with ⟨p, q, c⟩
    simp only [mulX, evalLogPoly, evalTerm, ih]
    rw [zpow_add₀ hx]
    ring

private lemma hasDerivAt_evalTerm (t : ℤ × ℕ × ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalTerm t)
      (evalTerm (t.1 - 1, t.2.1, t.2.2 * t.1) x +
        match t.2.1 with
        | 0 => 0
        | q' + 1 => evalTerm (t.1 - 1, q', t.2.2 * (q' + 1 : ℤ)) x) x := by
  rcases t with ⟨p, q, c⟩
  have hx0 : x ≠ 0 := hx.ne'
  have hz := hasDerivAt_zpow p x (Or.inl hx0)
  cases q with
  | zero =>
    have h := (hz.const_mul (c : ℝ)).mul (hasDerivAt_const x (1 : ℝ))
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [evalTerm])).congr_deriv ?_
    simp only [evalTerm, pow_zero, mul_one, mul_zero, add_zero, Int.cast_mul]
    ring
  | succ q' =>
    have h := (hz.const_mul (c : ℝ)).mul ((Real.hasDerivAt_log hx0).pow (q' + 1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [evalTerm, mul_assoc])).congr_deriv ?_
    have hsub : x ^ p * x⁻¹ = x ^ (p - 1) := by
      rw [← zpow_neg_one, ← zpow_add₀ hx0, sub_eq_add_neg]
    simp only [evalTerm, Pi.pow_apply, Nat.add_sub_cancel, Int.cast_mul, Int.cast_add,
      Int.cast_one, Int.cast_natCast]
    have hmul : (c : ℝ) * x ^ p * (((q' : ℝ) + 1) * Real.log x ^ q' * x⁻¹) =
        (c : ℝ) * ((q' : ℝ) + 1) * (x ^ p * x⁻¹) * Real.log x ^ q' := by ring
    push_cast; rw [hmul, hsub]; ring

private lemma hasDerivAt_evalLogPoly (ts : List (ℤ × ℕ × ℤ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalLogPoly ts) (evalLogPoly (derivTerms ts) x) x := by
  induction ts with
  | nil => simpa [evalLogPoly, derivTerms] using hasDerivAt_const x (0 : ℝ)
  | cons t ts ih =>
    rcases t with ⟨p, q, c⟩
    refine ((hasDerivAt_evalTerm (p, q, c) hx).add ih).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [evalLogPoly]) |>.congr_deriv ?_
    cases q with
    | zero => simp [derivTerms, evalLogPoly]
    | succ q' => simp [derivTerms, evalLogPoly]; ring

private lemma evalLogPoly_at_one (ts : List (ℤ × ℕ × ℤ)) :
    evalLogPoly ts 1 = (sumAtOne ts : ℝ) := by
  induction ts with
  | nil => simp [evalLogPoly, sumAtOne]
  | cons t ts ih =>
    rcases t with ⟨p, q, c⟩
    cases q with
    | zero => simp [evalLogPoly, evalTerm, sumAtOne, ih]
    | succ q' =>
      simp [evalLogPoly, evalTerm, Real.log_one, zero_pow (Nat.succ_ne_zero q'), ih, sumAtOne]

private lemma pos_on_Ioi_one_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ x > 0, HasDerivAt f (f' x) x)
    (h1 : 0 ≤ f 1) (hpos : ∀ x > 1, 0 < f' x) {x : ℝ} (hx : 1 < x) : 0 < f x := by
  have hsm : StrictMonoOn f (Set.Ici 1) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (f' := f')
    (fun z hz ↦ (hderiv z (lt_of_lt_of_le zero_lt_one hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ by
      rw [interior_Ici] at hz; exact (hderiv z (lt_trans zero_lt_one hz)).hasDerivWithinAt)
    (fun z hz ↦ by rw [interior_Ici] at hz; exact hpos z hz)
  exact lt_of_le_of_lt h1 (hsm (Set.mem_Ici.mpr le_rfl) hx.le hx)

private lemma evalLogPoly_mulX_step (k : ℤ) (ts : List (ℤ × ℕ × ℤ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalLogPoly ts)
      (evalLogPoly (normTerms (mulX k (derivTerms ts))) x / x ^ k) x := by
  refine (hasDerivAt_evalLogPoly ts hx).congr_deriv ?_
  rw [evalLogPoly_normTerms, evalLogPoly_mulX k (derivTerms ts) hx.ne']
  have hzk : x ^ k ≠ 0 := (zpow_pos hx k).ne'
  field_simp [hzk]

private lemma evalLogPoly_climb1 (ts next : List (ℤ × ℕ × ℤ))
    (hnext : next = normTerms (mulX 1 (derivTerms ts))) (h1 : 0 ≤ sumAtOne ts)
    (hnext_pos : ∀ x > 1, 0 < evalLogPoly next x) {x : ℝ} (hx : 1 < x) :
    0 < evalLogPoly ts x :=
  pos_on_Ioi_one_of_hasDerivAt
    (fun y hy ↦ by simpa [hnext, zpow_one] using evalLogPoly_mulX_step 1 ts hy)
    (by rw [evalLogPoly_at_one]; exact_mod_cast h1)
    (fun y hy ↦ div_pos (hnext_pos y hy) (by linarith)) hx

private lemma evalLogPoly_climb2 (k : ℤ) (ts next : List (ℤ × ℕ × ℤ))
    (hnext : next = normTerms (mulX k (derivTerms (derivTerms ts))))
    (h1 : 0 ≤ sumAtOne ts) (hd1 : 0 ≤ sumAtOne (derivTerms ts))
    (hnext_pos : ∀ x > 1, 0 < evalLogPoly next x) {x : ℝ} (hx : 1 < x) :
    0 < evalLogPoly ts x := by
  have hd_pos : ∀ y > 1, 0 < evalLogPoly (derivTerms ts) y := fun y hy ↦
    pos_on_Ioi_one_of_hasDerivAt
      (fun z hz ↦ by simpa [hnext] using evalLogPoly_mulX_step k (derivTerms ts) hz)
      (by rw [evalLogPoly_at_one]; exact_mod_cast hd1)
      (fun z hz ↦ div_pos (hnext_pos z hz) (zpow_pos (by linarith) k)) hy
  exact pos_on_Ioi_one_of_hasDerivAt (fun y hy ↦ hasDerivAt_evalLogPoly ts hy)
    (by rw [evalLogPoly_at_one]; exact_mod_cast h1) hd_pos hx

private def polyH1 : List (ℤ × ℕ × ℤ) :=
  [(0, 0, 176), (0, 1, 172), (1, 0, -352), (1, 1, 224), (1, 2, 480),
   (2, 1, -792), (2, 3, 400), (3, 0, 352), (3, 1, 224), (3, 2, -480),
   (4, 0, -176), (4, 1, 172)]

private def polyH2 : List (ℤ × ℕ × ℤ) := normTerms (mulX 1 (derivTerms polyH1))
private def polyH3 : List (ℤ × ℕ × ℤ) := normTerms (mulX 1 (derivTerms (derivTerms polyH2)))
private def polyH4Aux : List (ℤ × ℕ × ℤ) := normTerms (mulX 1 (derivTerms polyH3))
private def polyH5 : List (ℤ × ℕ × ℤ) := normTerms (mulX 1 (derivTerms (derivTerms polyH4Aux)))
private def polyH6 : List (ℤ × ℕ × ℤ) := normTerms (mulX 1 (derivTerms polyH5))
private def polyH7 : List (ℤ × ℕ × ℤ) := normTerms (mulX 2 (derivTerms (derivTerms polyH6)))
private def polyH8 : List (ℤ × ℕ × ℤ) := normTerms (mulX 1 (derivTerms (derivTerms polyH7)))

private lemma polyH8_pos {x : ℝ} (hx : 1 < x) : 0 < evalLogPoly polyH8 x := by
  refine pos_on_Ioi_one_of_hasDerivAt
    (fun y hy ↦ by simpa [evalLogPoly_normTerms] using hasDerivAt_evalLogPoly polyH8 hy)
    (by rw [evalLogPoly_at_one]; exact_mod_cast (by decide : (0 : ℤ) ≤ sumAtOne polyH8))
    (fun y hy ↦ ?_) hx
  have heq : normTerms (derivTerms polyH8) = [(0, 0, 6511104), (0, 1, 1188864)] := by rfl
  rw [← evalLogPoly_normTerms (derivTerms polyH8) y, heq]
  simp only [evalLogPoly, evalTerm, zpow_zero, pow_zero, pow_one, mul_one, add_zero]
  have hlog : 0 ≤ (1188864 : ℝ) * Real.log y := mul_nonneg (by norm_num) (Real.log_nonneg hy.le)
  norm_num; linarith

private lemma polyH1_pos {x : ℝ} (hx : 1 < x) : 0 < evalLogPoly polyH1 x :=
  evalLogPoly_climb1 polyH1 polyH2 rfl (by decide) (fun _ hy ↦
    evalLogPoly_climb2 1 polyH2 polyH3 rfl (by decide) (by decide) (fun _ hy ↦
      evalLogPoly_climb1 polyH3 polyH4Aux rfl (by decide) (fun _ hy ↦
        evalLogPoly_climb2 1 polyH4Aux polyH5 rfl (by decide) (by decide) (fun _ hy ↦
          evalLogPoly_climb1 polyH5 polyH6 rfl (by decide) (fun _ hy ↦
            evalLogPoly_climb2 2 polyH6 polyH7 rfl (by decide) (by decide) (fun _ hy ↦
              evalLogPoly_climb2 1 polyH7 polyH8 rfl (by decide) (by decide)
                (fun _ hz ↦ polyH8_pos hz) hy) hy) hy) hy) hy) hy) hx

private lemma evalLogPoly_polyH1_eq (x : ℝ) :
    evalLogPoly polyH1 x =
      176 + 172 * Real.log x - 352 * x + 224 * x * Real.log x + 480 * x * Real.log x ^ 2 -
        792 * x ^ 2 * Real.log x + 400 * x ^ 2 * Real.log x ^ 3 + 352 * x ^ 3 +
        224 * x ^ 3 * Real.log x - 480 * x ^ 3 * Real.log x ^ 2 - 176 * x ^ 4 +
        172 * x ^ 4 * Real.log x := by
  simp only [polyH1, evalLogPoly, evalTerm, zpow_zero, zpow_one, pow_zero, pow_one, mul_one,
    add_zero]
  norm_num; ring

private lemma hasDerivAt_h4Fun {x : ℝ} (hx1 : 1 < x) (hx8 : x < 8) :
    HasDerivAt h4Fun (evalLogPoly polyH1 x / (25 * (x - 1) ^ 2 * polyA x ^ 2)) x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hxm1 : x - 1 ≠ 0 := (sub_pos.mpr hx1).ne'
  have hA_pos : 0 < polyA x := polyA_pos_on_Ioc hx1 hx8.le
  have hB_neg : polyB x < 0 := by rw [polyB_eq]; linarith
  have hdLogA : HasDerivAt (fun t ↦ Real.log (polyA t))
      ((4 * Real.log x + 4 - (4 / 5 : ℝ) * x) / polyA x) x :=
    (Real.hasDerivAt_log hA_pos.ne').comp x (hasDerivAt_polyA x hx0.ne') |>.congr_deriv (by ring)
  have hdN : HasDerivAt polyN (-8 * x + 8 * Real.log x + 8) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul (-4 : ℝ)).add
      (((hasDerivAt_id x).const_mul (8 : ℝ)).mul (Real.hasDerivAt_log hx0.ne'))).add_const 4
    exact h.congr_deriv (by simp only [id_eq]; field_simp [hx0.ne']; ring)
  have hdB : HasDerivAt polyB (2 * x - 10 * Real.log x - 10) x := by
    have h := ((hasDerivAt_pow 2 x).sub
      (((hasDerivAt_id x).const_mul (10 : ℝ)).mul (Real.hasDerivAt_log hx0.ne'))).sub_const 1
    exact h.congr_deriv (by simp only [id_eq]; field_simp [hx0.ne']; ring)
  have hd16 : HasDerivAt (fun t ↦ Real.log (16 * (t - 1) / 5)) (1 / (x - 1)) x := by
    have harg : HasDerivAt (fun t : ℝ ↦ 16 * (t - 1) / 5) (16 / 5) x :=
      ((((hasDerivAt_id x).sub_const 1).const_mul 16).div_const 5).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log (by positivity)).comp x harg).congr_deriv (by field_simp [hxm1])
  have hdxlog : HasDerivAt (fun t ↦ t * Real.log t / (t - 1))
      ((x - 1 - Real.log x) / (x - 1) ^ 2) x := by
    have hnum : HasDerivAt (fun t ↦ t * Real.log t) (Real.log x + 1) x := by
      refine ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
      simp only [id_eq]; field_simp [hx0.ne']
    refine (hnum.div ((hasDerivAt_id x).sub_const 1) hxm1).congr_deriv (by simp only [id_eq]; ring)
  have hd_all := ((hdLogA.add (hdN.div hdB hB_neg.ne)).sub hd16).sub hdxlog |>.add_const 1
  refine hd_all.congr_deriv ?_
  rw [polyB_eq]; field_simp [hxm1, hA_pos.ne']
  rw [evalLogPoly_polyH1_eq]; dsimp [polyA, polyN]; ring

private lemma h4Fun_pos_on_Ioo {r : ℝ} (hr1 : 1 < r) (hr8 : r < 8) : 0 < h4Fun r := by
  have hsm : StrictMonoOn h4Fun (Set.Ioo 1 8) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 1 8)
      (f' := fun x ↦ evalLogPoly polyH1 x / (25 * (x - 1) ^ 2 * polyA x ^ 2))
      (fun x hx ↦ (hasDerivAt_h4Fun hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ioo] at hx; exact (hasDerivAt_h4Fun hx.1 hx.2).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioo] at hx
        have hA_pos : 0 < polyA x := polyA_pos_on_Ioc hx.1 hx.2.le
        have hxm1 : 0 < (x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx.1)
        exact div_pos (polyH1_pos hx.1) (by positivity))
  by_contra hle
  let y := (1 + r) / 2
  have hy1 : 1 < y := by dsimp [y]; linarith
  have hyr : y < r := by dsimp [y]; linarith
  have hy8 : y < 8 := lt_trans hyr hr8
  have hy_neg : h4Fun y < 0 := lt_of_lt_of_le (hsm ⟨hy1, hy8⟩ ⟨hr1, hr8⟩ hyr) (not_lt.mp hle)
  have h1 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ioi 1), h4Fun y < h4Fun t :=
    tendsto_h4Fun_nhdsGT_one.eventually (Ioi_mem_nhds hy_neg)
  have h2 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ioi 1), t ∈ Set.Ioo 1 y := Ioo_mem_nhdsGT hy1
  obtain ⟨t, ht_lt, ht_mem⟩ := (h1.and h2).exists
  have hlt := hsm ⟨ht_mem.1, lt_trans ht_mem.2 hy8⟩ ⟨hy1, hy8⟩ ht_mem.2
  linarith

/-! ### Main nonexistence theorems for `n = 4` -/

/-- Nonexistence of solutions to the `n = 4` KKT system when some opposite pair differs
(`lam j₀ ≠ lam (j₀ + 2)` for some `j₀ : ZMod 4`). -/
theorem not_exists_isFourKKTSol_opposite_ne :
    ¬ ∃ lam nu : ZMod 4 → ℝ, IsFourKKTSol lam nu ∧ ∃ j₀ : ZMod 4, lam j₀ ≠ lam (j₀ + 2) := by
  rintro ⟨lam, nu, hsol, hne⟩
  obtain ⟨j₁, ha, _, hb1, hb2, _, _, _, heq1, heq2, heq3⟩ :=
    fourKKT_opposite_ne_reduce hsol hne
  have hF : F4 (lam j₁) = F4 (lam (j₁ + 2)) := by dsimp [F4]; linarith
  have hab : lam j₁ < lam (j₁ + 2) := by linarith
  have hzero : h4Fun (lam (j₁ + 2) / lam j₁) = 0 :=
    h4Fun_eq_zero_of_three_var ha hb2 hab heq1 heq2 heq3
  have hpos : 0 < h4Fun (lam (j₁ + 2) / lam j₁) :=
    h4Fun_pos_on_Ioo ((one_lt_div ha).mpr hab) (ratio_lt_eight ha hb2 hab hF)
  linarith

/-- The `n = 4` modified-weight KKT system has no solution. -/
theorem not_exists_isFourKKTSol :
    ¬ ∃ lam nu : ZMod 4 → ℝ, IsFourKKTSol lam nu := by
  rintro ⟨lam, nu, hsol⟩
  by_cases hopp : ∀ j : ZMod 4, lam j = lam (j + 2)
  · exact not_exists_isFourKKTSol_opposite_eq ⟨lam, nu, hsol, hopp⟩
  · push Not at hopp
    exact not_exists_isFourKKTSol_opposite_ne ⟨lam, nu, hsol, hopp⟩

end Papers.arxiv_2512_03489
