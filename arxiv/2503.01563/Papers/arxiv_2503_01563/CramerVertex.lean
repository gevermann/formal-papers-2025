module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_01563.Defs
public import PaperLib.Optimization.LinearProgramming.BasicFeasible

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Basic Dual Certificates and Cramer Vertex Size Bounds

Basic dual-multiplier certificates for inequality-form linear programs (via
`PaperLib.Optimization.LinearProgramming.BasicFeasible` and
`PaperLib.Optimization.LinearProgramming.UnrestrictedDual`) together with integer Cramer's rule
vertex size bounds over $\mathbb{R}$, providing the bit-complexity infrastructure for
polynomial-sized exact penalty parameters in `arXiv:2503.01563v3`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2503_01563.exists_basic_dual_certificate_of_ineq_bddBelow`.
- `Papers.arxiv_2503_01563.natAbs_det_le_factorial_mul_pow`,
  `Papers.arxiv_2503_01563.natAbs_det_le_two_pow_sq_mul_pow`,
  `Papers.arxiv_2503_01563.exists_int_ratio_of_isBasicFeasible_int`,
  `Papers.arxiv_2503_01563.exists_int_ratio_primal_optimal_of_ineq_bddBelow_int`.

## Source correspondence

Anchored to `opt-w-cc-to-opt-wo-cc.tex` and
`opt-wo-cc-to-pess-wo-cc.tex` (`arXiv:2503.01563v3`, 2026-05-07):
- Theorem 3.4 (`opt-w-cc-to-opt-wo-cc.tex:12-38`): `exists_basic_dual_certificate_of_ineq_bddBelow`,
  `natAbs_det_le_factorial_mul_pow`, `natAbs_det_le_two_pow_sq_mul_pow`,
  `exists_int_ratio_of_isBasicFeasible_int`,
  `exists_int_ratio_primal_optimal_of_ineq_bddBelow_int`.
- Lemma 3.6 (`opt-wo-cc-to-pess-wo-cc.tex:100-115`), Theorem 3.8
  (`opt-wo-cc-to-pess-wo-cc.tex:143-151`): basic dual certificates and Cramer bounds for exact
  coupling-constraint penalization.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix
open PaperLib

/-! ### 1. Basic dual certificates for inequality-form linear programs -/

section BasicDualCertificate

/-- For an inequality LP `min {c ⬝ᵥ z | r ≤ M *ᵥ z}` in free variables `z` that is feasible and
bounded below by `δ`, there exist a primal optimal `z_opt` and a basic dual optimal multiplier
`u_opt` satisfying `LinearProgramming.IsBasicFeasible Mᵀ c u_opt` and
`r ⬝ᵥ u_opt = c ⬝ᵥ z_opt`. -/
theorem exists_basic_dual_certificate_of_ineq_bddBelow
    {R_idx V_idx : Type*} [Fintype R_idx] [Fintype V_idx]
    {M : Matrix R_idx V_idx ℝ} {r : R_idx → ℝ} {c : V_idx → ℝ} {δ : ℝ}
    (hfeas : ∃ z : V_idx → ℝ, r ≤ M *ᵥ z)
    (hbdd : ∀ z : V_idx → ℝ, r ≤ M *ᵥ z → δ ≤ c ⬝ᵥ z) :
    ∃ (z_opt : V_idx → ℝ) (u_opt : R_idx → ℝ),
      r ≤ M *ᵥ z_opt ∧ (∀ z : V_idx → ℝ, r ≤ M *ᵥ z → c ⬝ᵥ z_opt ≤ c ⬝ᵥ z) ∧
        LinearProgramming.IsBasicFeasible Mᵀ c u_opt ∧ r ⬝ᵥ u_opt = c ⬝ᵥ z_opt := by
  obtain ⟨z_opt, u₀, hz_opt, hu₀, hEq₀⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hfeas ⟨δ, by rintro _ ⟨z, hz, rfl⟩; exact hbdd z hz⟩
  have hu₀_feas : LinearProgramming.IsPrimalFeasible Mᵀ c u₀ :=
    LinearProgramming.isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose.mp
      hu₀.isUnrestrictedIneqDualFeasible
  obtain ⟨u_opt, hu_basic, hu_opt⟩ :=
    LinearProgramming.exists_isBasicFeasible_and_isPrimalOptimal_of_bddBelow (c := -r)
      ⟨u₀, hu₀_feas⟩
      ⟨-(c ⬝ᵥ z_opt), fun u hu ↦ by
        rw [neg_dotProduct]
        exact neg_le_neg (LinearProgramming.unrestrictedIneq_weak_duality
          hz_opt.isUnrestrictedIneqPrimalFeasible
          (LinearProgramming.isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose.mpr
            hu))⟩
  have hle : r ⬝ᵥ u_opt ≤ c ⬝ᵥ z_opt :=
    LinearProgramming.unrestrictedIneq_weak_duality hz_opt.isUnrestrictedIneqPrimalFeasible
      (LinearProgramming.isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose.mpr
        hu_basic.isPrimalFeasible)
  have hge : c ⬝ᵥ z_opt ≤ r ⬝ᵥ u_opt := by
    have hneg := hu_opt.le_dotProduct hu₀_feas
    rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hneg
    exact hEq₀.trans_le hneg
  exact ⟨z_opt, u_opt, hz_opt.isUnrestrictedIneqPrimalFeasible,
    fun _ hz ↦ hz_opt.le_dotProduct hz, hu_basic, le_antisymm hle hge⟩

end BasicDualCertificate

/-! ### 2. Integer determinant bounds and Cramer vertex bounds -/

section CramerBounds

private lemma factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : n + 1 ≤ 2 ^ (2 * n + 1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hsq : (n + 1) ^ 2 = (2 * n + 1) + n ^ 2 := by ring
    rw [Nat.factorial_succ, hsq, pow_add]; exact Nat.mul_le_mul h1 ih

/-- Leibniz determinant bound for an integer square matrix with entries bounded by `B`. -/
theorem natAbs_det_le_factorial_mul_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℤ) {B : ℕ} (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ (Fintype.card κ).factorial * B ^ Fintype.card κ := by
  have h := Matrix.det_le (A := M) (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
    (x := (B : ℤ)) fun i j ↦ by
      change |(M i j)| ≤ (B : ℤ)
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (hM i j)
  change |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * (B : ℤ) ^ Fintype.card κ at h
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- Exponential-of-square integer determinant bound for `M : Matrix κ κ ℤ`. -/
theorem natAbs_det_le_two_pow_sq_mul_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℤ) {B : ℕ} (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ 2 ^ (Fintype.card κ ^ 2) * B ^ Fintype.card κ :=
  (natAbs_det_le_factorial_mul_pow M hM).trans
    (Nat.mul_le_mul_right _ (factorial_le_two_pow_sq (Fintype.card κ)))

private lemma exists_int_ratio_of_square_mulVec_int {m : Type*} [Fintype m] [DecidableEq m]
    {M_Z : Matrix m m ℤ} {w_Z : m → ℤ} {u_b : m → ℝ} {B : ℕ}
    (hdet : M_Z.det ≠ 0) (hM : ∀ i k, (M_Z i k).natAbs ≤ B) (hw : ∀ i, (w_Z i).natAbs ≤ B)
    (hmul : (Int.castRingHom ℝ).mapMatrix M_Z *ᵥ u_b = fun i ↦ (w_Z i : ℝ)) :
    ∃ (q : ℕ) (p_b : m → ℤ),
      1 ≤ q ∧ q ≤ 2 ^ (Fintype.card m ^ 2) * B ^ Fintype.card m ∧
        ∀ k : m, (p_b k : ℝ) = (q : ℝ) * u_b k ∧
          (p_b k).natAbs ≤ 2 ^ (Fintype.card m ^ 2) * B ^ Fintype.card m := by
  let M_R : Matrix m m ℝ := (Int.castRingHom ℝ).mapMatrix M_Z
  let w : m → ℝ := fun i ↦ (w_Z i : ℝ)
  have hdet_cast : (M_Z.det : ℝ) = M_R.det := by simpa [M_R] using (Int.castRingHom ℝ).map_det M_Z
  have hcramer_R : M_R.cramer w = M_R.det • u_b := by
    rw [Matrix.cramer_eq_adjugate_mulVec]; change M_R.adjugate *ᵥ (fun i ↦ (w_Z i : ℝ)) = _
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcramer_cast : ∀ k : m, ((M_Z.cramer w_Z k : ℤ) : ℝ) = M_R.cramer w k := fun k ↦ by
    have hupd : ((Int.castRingHom ℝ).mapMatrix (M_Z.updateCol k w_Z)).det =
        (M_Z.updateCol k w_Z).det := by
      simpa using ((Int.castRingHom ℝ).map_det (M_Z.updateCol k w_Z)).symm
    rw [Matrix.cramer_apply, Matrix.cramer_apply, ← hupd]
    congr 1; ext i k'; by_cases hk' : k' = k <;> simp [M_R, w, hk']
  let q : ℕ := M_Z.det.natAbs
  let sgn : ℤ := if 0 ≤ M_Z.det then 1 else -1
  have hsgn_abs : sgn.natAbs = 1 := by by_cases h : 0 ≤ M_Z.det <;> simp [sgn, h]
  have hsgn_det : sgn * M_Z.det = (q : ℤ) := by
    dsimp [sgn, q]; split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · push Not at h; linarith [Int.ofNat_natAbs_of_nonpos h.le]
  refine ⟨q, fun k ↦ sgn * M_Z.cramer w_Z k,
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet),
    natAbs_det_le_two_pow_sq_mul_pow M_Z hM, fun k ↦ ⟨?_, ?_⟩⟩
  · have hk := congrFun hcramer_R k
    simp only [Pi.smul_apply, smul_eq_mul, ← hdet_cast] at hk
    have hsgn_R : (sgn : ℝ) * (M_Z.det : ℝ) = (q : ℝ) := by exact_mod_cast hsgn_det
    rw [Int.cast_mul, hcramer_cast, hk, ← mul_assoc, hsgn_R]
  · rw [Int.natAbs_mul, hsgn_abs, one_mul, Matrix.cramer_apply]
    refine natAbs_det_le_two_pow_sq_mul_pow _ fun i k' ↦ ?_
    by_cases hk' : k' = k
    · subst hk'; simp [hw i]
    · simp [hk', hM i k']

/-- **Cramer vertex size bound for basic feasible solutions** of integer systems
`H_Z *ᵥ u = w_Z, u ≥ 0` with entry magnitudes at most `B ≥ 1`. -/
theorem exists_int_ratio_of_isBasicFeasible_int
    {m N : Type*} [Fintype m] [Fintype N] {H_Z : Matrix m N ℤ} {w_Z : m → ℤ} {B : ℕ} {u : N → ℝ}
    (hB : 1 ≤ B) (hH : ∀ i j, (H_Z i j).natAbs ≤ B) (hw : ∀ i, (w_Z i).natAbs ≤ B)
    (hu : LinearProgramming.IsBasicFeasible
      (H_Z.map (Int.cast : ℤ → ℝ)) (fun i ↦ (w_Z i : ℝ)) u) :
    ∃ (q : ℕ) (p : N → ℤ) (s : Finset N),
      1 ≤ q ∧ q ≤ 2 ^ (Fintype.card m ^ 2) * B ^ Fintype.card m ∧
        (∀ j : N, 0 ≤ p j ∧ (p j).natAbs ≤ 2 ^ (Fintype.card m ^ 2) * B ^ Fintype.card m) ∧
        (∀ j : N, u j = (p j : ℝ) / (q : ℝ)) ∧
        s.card ≤ Fintype.card m ∧ ∀ j : N, j ∉ s → p j = 0 := by
  classical
  let H : Matrix m N ℝ := H_Z.map (Int.cast : ℤ → ℝ)
  let A_Z : Matrix m (N ⊕ m) ℤ := Matrix.of fun i k ↦
    match k with | .inl j => H_Z i j | .inr i' => if i = i' then 1 else 0
  have hA_Z_bound : ∀ i k, (A_Z i k).natAbs ≤ B := fun i k ↦ by
    cases k with
    | inl j => exact hH i j
    | inr i' => by_cases h : i = i' <;> simp [A_Z, h, hB]
  let v : N ⊕ m → (m → ℝ) := fun k i ↦ (A_Z i k : ℝ)
  let s₀ : Set (N ⊕ m) := Sum.inl '' {j : N | u j ≠ 0}
  have hs₀_li : LinearIndepOn ℝ v s₀ := by
    let eqv : {j : N // u j ≠ 0} ≃ s₀ := Equiv.Set.image Sum.inl {j : N | u j ≠ 0} Sum.inl_injective
    have hv_eq : (fun x : s₀ ↦ v x.1) =
        (fun j : {j : N // u j ≠ 0} ↦ fun i : m ↦ H i j.1) ∘ eqv.symm := by
      ext ⟨_, ⟨j, hj, rfl⟩⟩ i
      simp [v, A_Z, H, show eqv.symm ⟨Sum.inl j, ⟨j, hj, rfl⟩⟩ = ⟨j, hj⟩ from
        eqv.symm_apply_apply ⟨j, hj⟩]
    rw [LinearIndepOn, hv_eq]
    have hu_sol := _root_.LinearProgramming.IsBasicFeasible.isBasicSolution hu
    exact hu_sol.linearIndependent.comp eqv.symm eqv.symm.injective
  obtain ⟨b, -, hs₀b, hspan_univ, hb_li⟩ :=
    exists_linearIndepOn_extension hs₀_li (Set.subset_univ s₀)
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range fun x : b ↦ v x.1) := by
    rw [Set.range_comp' v Subtype.val, Subtype.range_coe, ← (Pi.basisFun ℝ m).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i', rfl⟩; rw [Pi.basisFun_apply]; apply hspan_univ
    refine ⟨.inr i', Set.mem_univ _, ?_⟩; ext i; by_cases h : i = i' <;> simp [v, A_Z, h]
  let B_basis : Module.Basis b ℝ (m → ℝ) := Module.Basis.mk hb_li.linearIndependent hspan_top
  let e : m ≃ b := (Pi.basisFun ℝ m).indexEquiv B_basis
  let M_Z : Matrix m m ℤ := Matrix.of fun i k ↦ A_Z i (e k).1
  let M_R : Matrix m m ℝ := (Int.castRingHom ℝ).mapMatrix M_Z
  have hM_R_det_ne : M_R.det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero]
    refine Matrix.Nonsingular.of_linearIndependent_col ?_
    have hM_R_col : M_R.col = B_basis ∘ e := by
      ext k i; simp [M_R, M_Z, B_basis, v, Matrix.col_apply]
    rw [hM_R_col]; exact B_basis.linearIndependent.comp e e.injective
  have hdet_cast : (M_Z.det : ℝ) = M_R.det := by simpa [M_R] using (Int.castRingHom ℝ).map_det M_Z
  have hM_Z_det_ne : M_Z.det ≠ 0 := fun h0 ↦ hM_R_det_ne (by rw [← hdet_cast, h0, Int.cast_zero])
  let u_b : m → ℝ := fun k ↦ match (e k).1 with | .inl j => u j | .inr _ => 0
  have hM_mul_ub : M_R *ᵥ u_b = fun i ↦ (w_Z i : ℝ) := by
    ext i; simp only [Matrix.mulVec, dotProduct, M_R, RingHom.mapMatrix_apply, Matrix.map_apply,
      M_Z, Matrix.of_apply, Int.coe_castRingHom]
    let g_sum : N ⊕ m → ℝ := fun x ↦ (A_Z i x : ℝ) * match x with | .inl j => u j | .inr _ => 0
    rw [e.sum_comp (fun y : b ↦ g_sum y.1),
      (Finset.sum_subtype b.toFinset (fun _ ↦ Set.mem_toFinset) g_sum).symm,
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
        cases x with
        | inr _ => simp [g_sum]
        | inl j =>
          by_cases huj : u j = 0
          · simp [g_sum, huj]
          · exact False.elim (hx (Set.mem_toFinset.mpr (hs₀b ⟨j, huj, rfl⟩))),
      Fintype.sum_sum_type]
    simpa [g_sum, A_Z, H, Matrix.mulVec, dotProduct] using congrFun hu.isPrimalFeasible.mulVec_eq i
  obtain ⟨q, p_b, hq_pos, hq_bound, hp_b⟩ :=
    exists_int_ratio_of_square_mulVec_int hM_Z_det_ne (fun i k ↦ hA_Z_bound i (e k).1) hw hM_mul_ub
  let s : Finset N := Finset.univ.filter fun j : N ↦ u j ≠ 0
  have hj_in_b : ∀ j : N, j ∈ s → Sum.inl j ∈ b := fun j hj ↦
    hs₀b ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
  let p : N → ℤ := fun j ↦ if hj : j ∈ s then p_b (e.symm ⟨.inl j, hj_in_b j hj⟩) else 0
  have hp_cast : ∀ j : N, (p j : ℝ) = (q : ℝ) * u j := fun j ↦ by
    by_cases hj : j ∈ s
    · simpa [p, hj, u_b] using (hp_b (e.symm ⟨.inl j, hj_in_b j hj⟩)).1
    · have huj0 : u j = 0 := by_contra fun hne ↦ hj (by simp [s, hne])
      simp [p, hj, huj0]
  refine ⟨q, p, s, hq_pos, hq_bound,
    fun j ↦ ⟨?_, by by_cases hj : j ∈ s <;> simp [p, hj, (hp_b _).2]⟩,
    fun j ↦ by rw [hp_cast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))], ?_,
    fun j hj ↦ by simp [p, hj]⟩
  · have hnonneg_R : (0 : ℝ) ≤ (p j : ℝ) :=
      (hp_cast j).symm ▸ mul_nonneg (Nat.cast_nonneg q) (hu.isPrimalFeasible.nonneg j)
    exact_mod_cast hnonneg_R
  · let emb : {j : N // j ∈ s} → m := fun j ↦ e.symm ⟨.inl j.1, hj_in_b j.1 j.2⟩
    have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ Subtype.ext <| by
      simpa [emb] using congrArg (Subtype.val ∘ e) h
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hemb_inj

private def ineqStdMatrix {R_idx V_idx R : Type*} [Ring R] [DecidableEq R_idx]
    (M : Matrix R_idx V_idx R) : Matrix R_idx ((V_idx ⊕ V_idx) ⊕ R_idx) R :=
  Matrix.of fun i k ↦ match k with
    | .inl (.inl j) => M i j | .inl (.inr j) => -M i j | .inr i' => if i = i' then -1 else 0

private def unsplitIneq {R_idx V_idx : Type*} (w : (V_idx ⊕ V_idx) ⊕ R_idx → ℝ) : V_idx → ℝ :=
  fun j ↦ w (.inl (.inl j)) - w (.inl (.inr j))

private def liftIneq {R_idx V_idx : Type*} [Fintype V_idx] (M : Matrix R_idx V_idx ℝ)
    (r : R_idx → ℝ) (z : V_idx → ℝ) : (V_idx ⊕ V_idx) ⊕ R_idx → ℝ :=
  Sum.elim (Sum.elim (fun j ↦ max (z j) 0) (fun j ↦ max (-z j) 0)) (M *ᵥ z - r)

private lemma unsplitIneq_liftIneq {R_idx V_idx : Type*} [Fintype V_idx]
    (M : Matrix R_idx V_idx ℝ) (r : R_idx → ℝ) (z : V_idx → ℝ) :
    unsplitIneq (liftIneq M r z) = z := by
  ext j; simp only [unsplitIneq, liftIneq, Sum.elim_inl, Sum.elim_inr]
  rcases le_total 0 (z j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma ineqStdMatrix_mulVec {R_idx V_idx : Type*} [Fintype R_idx] [Fintype V_idx]
    [DecidableEq R_idx] (M : Matrix R_idx V_idx ℝ) (w : (V_idx ⊕ V_idx) ⊕ R_idx → ℝ) :
    ineqStdMatrix M *ᵥ w = (M *ᵥ unsplitIneq w) - fun i ↦ w (.inr i) := by
  ext i; simp only [ineqStdMatrix, unsplitIneq, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma isPrimalFeasible_liftIneq {R_idx V_idx : Type*} [Fintype R_idx] [Fintype V_idx]
    [DecidableEq R_idx] {M : Matrix R_idx V_idx ℝ} {r : R_idx → ℝ} {z : V_idx → ℝ}
    (hz : r ≤ M *ᵥ z) :
    LinearProgramming.IsPrimalFeasible (ineqStdMatrix M) r (liftIneq M r z) := by
  rw [LinearProgramming.isPrimalFeasible_iff, ineqStdMatrix_mulVec, unsplitIneq_liftIneq]
  refine ⟨by ext i; simp [liftIneq], ?_⟩
  rintro ((j | j) | i)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact sub_nonneg.mpr (hz i)

private lemma le_mulVec_unsplitIneq {R_idx V_idx : Type*} [Fintype R_idx] [Fintype V_idx]
    [DecidableEq R_idx] {M : Matrix R_idx V_idx ℝ} {r : R_idx → ℝ}
    {w : (V_idx ⊕ V_idx) ⊕ R_idx → ℝ}
    (hw : LinearProgramming.IsPrimalFeasible (ineqStdMatrix M) r w) : r ≤ M *ᵥ unsplitIneq w :=
  fun i ↦ by
    have hi := congrFun hw.mulVec_eq i
    rw [ineqStdMatrix_mulVec] at hi; simp only [Pi.sub_apply] at hi; linarith [hw.nonneg (.inr i)]

/-- **Cramer optimal solution bound for integer inequality linear programs**
`min {c ⬝ᵥ z | r_Z ≤ M_Z *ᵥ z}` with entry magnitudes at most `B ≥ 1`. -/
theorem exists_int_ratio_primal_optimal_of_ineq_bddBelow_int
    {R_idx V_idx : Type*} [Fintype R_idx] [Fintype V_idx]
    {M_Z : Matrix R_idx V_idx ℤ} {r_Z : R_idx → ℤ} {c : V_idx → ℝ} {δ : ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hM : ∀ i j, (M_Z i j).natAbs ≤ B) (hr : ∀ i, (r_Z i).natAbs ≤ B)
    (hfeas : ∃ z : V_idx → ℝ, (fun i ↦ (r_Z i : ℝ)) ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z)
    (hbdd : ∀ z : V_idx → ℝ,
      (fun i ↦ (r_Z i : ℝ)) ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z → δ ≤ c ⬝ᵥ z) :
    ∃ (z_opt : V_idx → ℝ) (q : ℕ) (p : V_idx → ℤ),
      (fun i ↦ (r_Z i : ℝ)) ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z_opt ∧
        (∀ z : V_idx → ℝ,
          (fun i ↦ (r_Z i : ℝ)) ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z → c ⬝ᵥ z_opt ≤ c ⬝ᵥ z) ∧
        1 ≤ q ∧ q ≤ 2 ^ (Fintype.card R_idx ^ 2) * B ^ Fintype.card R_idx ∧
        (∀ j : V_idx, (p j).natAbs ≤ 2 ^ (Fintype.card R_idx ^ 2) * B ^ Fintype.card R_idx) ∧
        ∀ j : V_idx, z_opt j = (p j : ℝ) / (q : ℝ) := by
  classical
  let M : Matrix R_idx V_idx ℝ := M_Z.map (Int.cast : ℤ → ℝ)
  let r : R_idx → ℝ := fun i ↦ (r_Z i : ℝ)
  let cStd : (V_idx ⊕ V_idx) ⊕ R_idx → ℝ := Sum.elim (Sum.elim c (-c)) 0
  have hcStd_dot (w : (V_idx ⊕ V_idx) ⊕ R_idx → ℝ) : cStd ⬝ᵥ w = c ⬝ᵥ unsplitIneq w := by
    simp only [cStd, unsplitIneq, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Pi.zero_apply, neg_mul, zero_mul, Finset.sum_neg_distrib,
      Finset.sum_const_zero, add_zero, mul_sub, Finset.sum_sub_distrib]
    ring
  have hH_cast : ineqStdMatrix M = (ineqStdMatrix M_Z).map (Int.cast : ℤ → ℝ) := by
    ext i k; rcases k with ((j | j) | i') <;> simp [ineqStdMatrix, M]
  have hH_Z_bound : ∀ i k, (ineqStdMatrix M_Z i k).natAbs ≤ B := fun i k ↦ by
    rcases k with ((j | j) | i')
    · exact hM i j
    · simp [ineqStdMatrix, hM i j]
    · by_cases h : i = i' <;> simp [ineqStdMatrix, h, hB]
  obtain ⟨z₀, hz₀⟩ := hfeas
  obtain ⟨w_opt, hw_basic, hw_opt⟩ :=
    LinearProgramming.exists_isBasicFeasible_and_isPrimalOptimal_of_bddBelow (c := cStd)
      ⟨liftIneq M r z₀, isPrimalFeasible_liftIneq hz₀⟩
      ⟨δ, fun w hw ↦ by
        rw [hcStd_dot]; exact hbdd (unsplitIneq w) (le_mulVec_unsplitIneq hw)⟩
  rw [hH_cast] at hw_basic
  obtain ⟨q, p_w, _, hq1, hqB, hp_w, hw_eq, -, -⟩ :=
    exists_int_ratio_of_isBasicFeasible_int hB hH_Z_bound hr hw_basic
  let p : V_idx → ℤ := fun j ↦ p_w (.inl (.inl j)) - p_w (.inl (.inr j))
  have hcompl : ∀ j : V_idx, p_w (.inl (.inl j)) = 0 ∨ p_w (.inl (.inr j)) = 0 := fun j ↦ by
    by_contra hboth; push Not at hboth
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let k₁ : {k // w_opt k ≠ 0} := ⟨.inl (.inl j),
      (div_ne_zero_iff.mpr ⟨Int.cast_ne_zero.mpr hboth.1, hq_ne⟩) ∘ (hw_eq _).symm.trans⟩
    let k₂ : {k // w_opt k ≠ 0} := ⟨.inl (.inr j),
      (div_ne_zero_iff.mpr ⟨Int.cast_ne_zero.mpr hboth.2, hq_ne⟩) ∘ (hw_eq _).symm.trans⟩
    have hk_ne : k₁ ≠ k₂ := fun h ↦ by cases congrArg Subtype.val h
    let coeff : {k // w_opt k ≠ 0} → ℝ := fun k ↦ if k = k₁ then 1 else if k = k₂ then 1 else 0
    have hsum0 : ∑ k : {k // w_opt k ≠ 0},
        coeff k • (fun i : R_idx ↦ (ineqStdMatrix M_Z).map (Int.cast : ℤ → ℝ) i k.1) = 0 := by
      ext i
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset _)) (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [coeff, hk.1, hk.2]), Finset.sum_pair hk_ne]
      simp [coeff, k₁, k₂, ineqStdMatrix]
    have hw_sol := _root_.LinearProgramming.IsBasicFeasible.isBasicSolution hw_basic
    have hc1 :=
      Fintype.linearIndependent_iff.mp hw_sol.linearIndependent coeff hsum0 k₁
    simp [coeff] at hc1
  rw [← hH_cast] at hw_basic
  refine ⟨unsplitIneq w_opt, q, p, le_mulVec_unsplitIneq hw_basic.isPrimalFeasible,
    fun z hz ↦ by simpa [hcStd_dot, unsplitIneq_liftIneq] using
      hw_opt.le_dotProduct (isPrimalFeasible_liftIneq hz),
    hq1, hqB, fun j ↦ ?_, fun j ↦ by simp only [unsplitIneq, p, hw_eq, Int.cast_sub, sub_div]⟩
  rcases hcompl j with h0 | h0
  · simp [p, h0, (hp_w (.inl (.inr j))).2]
  · simp [p, h0, (hp_w (.inl (.inl j))).2]

end CramerBounds

end Papers.arxiv_2503_01563
