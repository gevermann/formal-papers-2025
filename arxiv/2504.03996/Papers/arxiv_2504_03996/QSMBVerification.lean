module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.Defs
public import Papers.arxiv_2504_03996.QSMBRankTwo

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Spectral Factorization and Higher-Rank Tangent Rays for QSMB

This module establishes the SDP optimal face (`optFace`), two-sided objective constancy along
feasible tangent curves (`sdpObj_ray_const_of_twoSided`), equal-coordinate dimension reduction
(`qsmb_sdp_tight_of_equal_cols`), spectral rank-`r` factorization of PSD matrices
(`exists_psd_rank_factor`), and signed higher-rank ray-exit steps (`exists_rankTwo_ray_step_signed`)
for Burer, Natarajan, and Willemsen (`arXiv:2504.03996v3`).

## Main declarations

- `Papers.arxiv_2504_03996.optFace`: Optimal face of the RLT-strengthened QSMB SDP relaxation.
- `Papers.arxiv_2504_03996.exists_psd_rank_factor`: Spectral factorization `Y = U * Uᵀ` of a
  positive semidefinite matrix `Y` with injective `U` and surjective `Uᵀ`.
- `Papers.arxiv_2504_03996.exists_rankTwo_ray_step_signed`: Higher-rank ray-exit step preserving
  optimality and active RLT constraints.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section QSMBVerification

private lemma quadForm_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa using hM.dotProduct_mulVec_nonneg v

/-- Optimal face of the RLT-strengthened QSMB SDP relaxation. -/
def optFace {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ) (κ₀ : ℝ) :
    Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p ∈ qsmbSDPFeasible n | sdpObj Q₀ c₀ κ₀ p ≤ qsmbSDPOptVal Q₀ c₀ κ₀}

lemma mem_optFace_iff {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ} {c₀ : Fin n → ℝ}
    {κ₀ : ℝ} {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ optFace Q₀ c₀ κ₀ ↔ IsQSMBSDPOptimal Q₀ c₀ κ₀ p := by
  constructor
  · rintro ⟨hfeas, hle⟩
    refine ⟨hfeas, fun q hq ↦ le_trans hle ?_⟩
    exact csInf_le ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Q₀ c₀ κ₀)).bddBelow
      ⟨q, hq, rfl⟩
  · intro hopt
    refine ⟨hopt.1, le_csInf ?_ ?_⟩
    · exact ⟨sdpObj Q₀ c₀ κ₀ p, ⟨p, hopt.1, rfl⟩⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hopt.2 q hq

private lemma isCompact_optFace {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (κ₀ : ℝ) : IsCompact (optFace Q₀ c₀ κ₀) :=
  (isCompact_qsmbSDPFeasible n).inter_right
    (isClosed_le (continuous_sdpObj Q₀ c₀ κ₀) continuous_const)

lemma nonempty_optFace {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (κ₀ : ℝ) : (optFace Q₀ c₀ κ₀).Nonempty := by
  obtain ⟨p, hp⟩ := exists_isQSMBSDPOptimal Q₀ c₀ κ₀
  exact ⟨p, mem_optFace_iff.mpr hp⟩

/-- Any tangent curve `(x + t • d, (x + t • d)(x + t • d)ᵀ + Y + t • ΔY - t² • d dᵀ)` that stays
SDP-feasible on `[-δ, δ]` (`δ > 0`) starting from an optimal point `(x, x xᵀ + Y)` preserves the
SDP objective value identically for all `t : ℝ`. -/
private lemma sdpObj_ray_const_of_twoSided {n : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} {c₀ : Fin n → ℝ} {κ₀ : ℝ}
    {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y))
    (d : Fin n → ℝ) (ΔY : Matrix (Fin n) (Fin n) ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hfeas_seg : ∀ t ∈ Set.Icc (-δ) δ,
      (x + t • d, Matrix.vecMulVec (x + t • d) (x + t • d) +
        (Y + t • ΔY - (t ^ 2) • Matrix.vecMulVec d d)) ∈ qsmbSDPFeasible n) :
    ∀ t : ℝ,
      sdpObj Q₀ c₀ κ₀ (x + t • d, Matrix.vecMulVec (x + t • d) (x + t • d) +
        (Y + t • ΔY - (t ^ 2) • Matrix.vecMulVec d d)) =
      sdpObj Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y) := by
  let slope : ℝ :=
    (∑ i : Fin n, ∑ j : Fin n, Q₀ i j * (x i * d j + d i * x j + ΔY i j)) +
      ∑ i : Fin n, c₀ i * d i
  have haff : ∀ t : ℝ,
      sdpObj Q₀ c₀ κ₀ (x + t • d, Matrix.vecMulVec (x + t • d) (x + t • d) +
        (Y + t • ΔY - (t ^ 2) • Matrix.vecMulVec d d)) =
      sdpObj Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y) + t * slope := by
    intro t
    simp only [sdpObj_def, frobInner_eq_sum, dotProduct, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, slope]
    have hq : (∑ i : Fin n, ∑ j : Fin n,
        Q₀ i j * ((x i + t * d i) * (x j + t * d j) + (Y i j + t * ΔY i j - t ^ 2 * (d i * d j)))) =
        (∑ i : Fin n, ∑ j : Fin n, Q₀ i j * (x i * x j + Y i j)) +
          t * ∑ i : Fin n, ∑ j : Fin n, Q₀ i j * (x i * d j + d i * x j + ΔY i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hc : (∑ i : Fin n, c₀ i * (x i + t * d i)) =
        (∑ i : Fin n, c₀ i * x i) + t * ∑ i : Fin n, c₀ i * d i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq, hc]
    ring
  have hpos := hopt.2 _ (hfeas_seg δ ⟨by linarith, le_rfl⟩)
  have hneg := hopt.2 _ (hfeas_seg (-δ) ⟨le_rfl, by linarith⟩)
  rw [haff δ] at hpos
  rw [haff (-δ)] at hneg
  have hslope0 : slope = 0 := by nlinarith
  intro t
  rw [haff t, hslope0, mul_zero, add_zero]

/-- If an optimal SDP solution `(x, x xᵀ + Y)` in dimension `m + 1` has two distinct coordinates
`a ≠ b` with `x a = x b` and identical columns `Y *ᵥ Pi.single a 1 = Y *ᵥ Pi.single b 1`, then
merging `a` and `b` reduces the problem to dimension `m`, yielding tightness directly. -/
private lemma qsmb_sdp_tight_of_equal_cols {m : ℕ}
    (ih_tight : ∀ {Q' : Matrix (Fin m) (Fin m) ℝ}, Q'.IsSymm → IsSubmodularMatrix Q' →
      ∀ (c' : Fin m → ℝ) (κ' : ℝ), qsmbSDPOptVal Q' c' κ' = qsmbOptVal Q' c' κ')
    {Q₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hQ₀ : Q₀.IsSymm) (hsub : IsSubmodularMatrix Q₀)
    (c₀ : Fin (m + 1) → ℝ) (κ₀ : ℝ)
    {x : Fin (m + 1) → ℝ} {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hopt : IsQSMBSDPOptimal Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y))
    {a b : Fin (m + 1)} (hab : a ≠ b) (hxab : x a = x b)
    (hcol : Y *ᵥ Pi.single a 1 = Y *ᵥ Pi.single b 1) :
    qsmbSDPOptVal Q₀ c₀ κ₀ = qsmbOptVal Q₀ c₀ κ₀ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q₀ c₀ κ₀) ?_
  rw [hopt.qsmbSDPOptVal_eq]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin m, b.succAbove a₀ = a := by
    have hmem : a ∈ Set.range b.succAbove := by
      rw [Fin.range_succAbove]
      exact Set.mem_compl_singleton_iff.mpr hab
    exact hmem
  let ι : Fin (m + 1) → Fin m := fun k ↦
    if h : ∃ i : Fin m, b.succAbove i = k then h.choose else a₀
  have hι_b : ι b = a₀ := by
    dsimp [ι]
    exact dite_eq_right (by rintro ⟨i, hi⟩; exact Fin.succAbove_ne b i hi)
  have hι_succ : ∀ i : Fin m, ι (b.succAbove i) = i := fun i ↦ by
    have hex : ∃ j : Fin m, b.succAbove j = b.succAbove i := ⟨i, rfl⟩
    dsimp [ι]
    rw [dite_eq_left hex]
    exact Fin.succAbove_right_injective hex.choose_spec
  have hι_a : ι a = a₀ := by rw [← ha₀, hι_succ]
  let lift : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u k ↦ u (ι k)
  have hlift_b : ∀ u : Fin m → ℝ, lift u b = u a₀ := fun u ↦ by dsimp [lift]; rw [hι_b]
  have hlift_a : ∀ u : Fin m → ℝ, lift u a = u a₀ := fun u ↦ by dsimp [lift]; rw [hι_a]
  have hlift_succ : ∀ (u : Fin m → ℝ) (i : Fin m), lift u (b.succAbove i) = u i := fun u i ↦ by
    dsimp [lift]; rw [hι_succ]
  let Qhat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      if ι k = i ∧ ι l = j then Q₀ k l else 0)
  let chat : Fin m → ℝ := fun i ↦
    ∑ k : Fin (m + 1), if ι k = i then c₀ k else 0
  have hQhat_symm : Qhat.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Qhat, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : ι k = i ∧ ι l = j
    · simp [h1, hQ₀.apply k l]
    · have h2 : ¬ (ι l = j ∧ ι k = i) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  have hQhat_sub : IsSubmodularMatrix Qhat := by
    intro i j hij
    simp only [Qhat, Matrix.of_apply]
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
    split_ifs with hkl
    · have hne : k ≠ l := fun h ↦ hij (by subst h; exact hkl.1.symm.trans hkl.2)
      exact hsub k l hne
    · exact le_rfl
  have hquad_lift : ∀ u : Fin m → ℝ, quadFun Q₀ c₀ κ₀ (lift u) = quadFun Qhat chat κ₀ u := by
    intro u
    simp only [quadFun_apply_sum, Qhat, chat, Matrix.of_apply]
    have hlin : (∑ k : Fin (m + 1), c₀ k * lift u k) =
        ∑ i : Fin m, (∑ k : Fin (m + 1), if ι k = i then c₀ k else 0) * u i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : (∑ i : Fin m, (if ι k = i then c₀ k else 0) * u i) =
          ∑ i : Fin m, if i = ι k then c₀ k * u (ι k) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i = ι k
          · subst hi; simp
          · have hi' : ι k ≠ i := Ne.symm hi
            simp [hi, hi']
      rw [heq, Finset.sum_ite_eq']
      simp [lift]
    have hquad : (∑ k : Fin (m + 1), ∑ l : Fin (m + 1), Q₀ k l * lift u k * lift u l) =
        ∑ i : Fin m, ∑ j : Fin m,
          (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
            if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j := by
      simp_rw [Finset.sum_mul]
      conv_rhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hswap_il : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin (m + 1),
          (if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j) =
          ∑ l : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
            (if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j := by
        calc (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin (m + 1),
              (if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j)
            = ∑ i : Fin m, ∑ l : Fin (m + 1), ∑ j : Fin m,
                (if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
                (if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j :=
              Finset.sum_comm
      rw [hswap_il]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have heq : (∑ i : Fin m, ∑ j : Fin m,
          (if ι k = i ∧ ι l = j then Q₀ k l else 0) * u i * u j) =
          ∑ i : Fin m, if i = ι k then Q₀ k l * u (ι k) * u (ι l) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = ι k
        · rw [hi]
          have hj : (∑ j : Fin m,
              (if ι k = ι k ∧ ι l = j then Q₀ k l else 0) * u (ι k) * u j) =
              ∑ j : Fin m, if j = ι l then Q₀ k l * u (ι k) * u (ι l) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj' : j = ι l
              · subst hj'; simp
              · have hj'' : ι l ≠ j := Ne.symm hj'
                simp [hj', hj'']
          rw [hj, Finset.sum_ite_eq']; simp
        · have hi' : ι k ≠ i := Ne.symm hi
          simp [hi, hi']
      rw [heq, Finset.sum_ite_eq']
      simp [lift]
    rw [hlin, hquad]
  let X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.vecMulVec x x + Y
  have hY_symm : Y.IsSymm := by
    have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hopt.1.2
    rw [add_sub_cancel_left] at hschur
    exact hschur.isHermitian
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hopt.1.2.isHermitian
  have hY_col : ∀ k : Fin (m + 1), Y k a = Y k b := fun k ↦ by
    have hk := congrFun hcol k
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hk
    have ha_s : (∑ j, Y k j * (if j = a then (1 : ℝ) else 0)) =
        ∑ j, if j = a then Y k a else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hja : j = a <;> simp [hja]
    have hb_s : (∑ j, Y k j * (if j = b then (1 : ℝ) else 0)) =
        ∑ j, if j = b then Y k b else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hjb : j = b <;> simp [hjb]
    rw [ha_s, hb_s, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hk
    simpa using hk
  have hX_col : ∀ k : Fin (m + 1), X k a = X k b := fun k ↦ by
    simp only [X, Matrix.add_apply, Matrix.vecMulVec_apply, hxab, hY_col k]
  have hX_row : ∀ k : Fin (m + 1), X a k = X b k := fun k ↦ by
    rw [← hX_symm.apply a k, ← hX_symm.apply b k, hX_col k]
  let phat : (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ :=
    (fun i ↦ x (b.succAbove i), X.submatrix b.succAbove b.succAbove)
  have hphat_feas : phat ∈ qsmbSDPFeasible m := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have h1 := hopt.1.1 (b.succAbove i) (b.succAbove j)
      simpa only [phat, Matrix.submatrix_apply, X] using h1
    · have hsubm : borderedMatrix phat.1 phat.2 =
          (borderedMatrix x X).submatrix (Sum.map id b.succAbove) (Sum.map id b.succAbove) := by
        ext p q
        rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;>
          simp [phat, Matrix.submatrix_apply]
      rw [hsubm]
      exact hopt.1.2.submatrix (Sum.map id b.succAbove)
  have hx_eq_lift : x = lift phat.1 := by
    ext k
    refine Fin.succAboveCases b ?_ ?_ k
    · rw [hlift_b]; dsimp [phat]; rw [ha₀, hxab]
    · intro i; rw [hlift_succ]
  have hX_eq_lift : ∀ k l : Fin (m + 1), X k l = phat.2 (ι k) (ι l) := by
    intro k l
    refine Fin.succAboveCases b ?_ ?_ k
    · rw [hι_b]
      refine Fin.succAboveCases b ?_ ?_ l
      · rw [hι_b, ← hX_row b, ← hX_col a, ← ha₀]
        rfl
      · intro j; rw [hι_succ, ← hX_row (b.succAbove j), ← ha₀]
        rfl
    · intro i
      rw [hι_succ]
      refine Fin.succAboveCases b ?_ ?_ l
      · rw [hι_b, ← hX_col (b.succAbove i), ← ha₀]
        rfl
      · intro j; rw [hι_succ]
        rfl
  have hsdp_eq : sdpObj Q₀ c₀ κ₀ (x, X) = sdpObj Qhat chat κ₀ phat := by
    simp only [sdpObj_def, frobInner_eq_sum, dotProduct, Qhat, chat, Matrix.of_apply]
    have hlin : (∑ k : Fin (m + 1), c₀ k * x k) =
        ∑ i : Fin m, (∑ k : Fin (m + 1), if ι k = i then c₀ k else 0) * phat.1 i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : (∑ i : Fin m, (if ι k = i then c₀ k else 0) * phat.1 i) =
          ∑ i : Fin m, if i = ι k then c₀ k * phat.1 (ι k) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i = ι k
          · subst hi; simp
          · have hi' : ι k ≠ i := Ne.symm hi
            simp [hi, hi']
      rw [heq, Finset.sum_ite_eq']
      simp [hx_eq_lift, lift]
    have hquad : (∑ k : Fin (m + 1), ∑ l : Fin (m + 1), Q₀ k l * X k l) =
        ∑ i : Fin m, ∑ j : Fin m,
          (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
            if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j := by
      simp_rw [Finset.sum_mul]
      conv_rhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hswap_il : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin (m + 1),
          (if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j) =
          ∑ l : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
            (if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j := by
        calc (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin (m + 1),
              (if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j)
            = ∑ i : Fin m, ∑ l : Fin (m + 1), ∑ j : Fin m,
                (if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
                (if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j :=
              Finset.sum_comm
      rw [hswap_il]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have heq : (∑ i : Fin m, ∑ j : Fin m,
          (if ι k = i ∧ ι l = j then Q₀ k l else 0) * phat.2 i j) =
          ∑ i : Fin m, if i = ι k then Q₀ k l * phat.2 (ι k) (ι l) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = ι k
        · rw [hi]
          have hj : (∑ j : Fin m,
              (if ι k = ι k ∧ ι l = j then Q₀ k l else 0) * phat.2 (ι k) j) =
              ∑ j : Fin m, if j = ι l then Q₀ k l * phat.2 (ι k) (ι l) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj' : j = ι l
              · subst hj'; simp
              · have hj'' : ι l ≠ j := Ne.symm hj'
                simp [hj', hj'']
          rw [hj, Finset.sum_ite_eq']; simp
        · have hi' : ι k ≠ i := Ne.symm hi
          simp [hi, hi']
      rw [heq, Finset.sum_ite_eq']
      simp [hX_eq_lift]
    rw [hlin, hquad]
  obtain ⟨uhat, huhat_opt⟩ := exists_isQSMBOptimal Qhat chat κ₀
  have hle1 : quadFun Qhat chat κ₀ uhat ≤ sdpObj Qhat chat κ₀ phat := by
    rw [← huhat_opt.qsmbOptVal_eq, ← ih_tight hQhat_symm hQhat_sub chat κ₀]
    exact csInf_le ((isCompact_qsmbSDPFeasible m).image (continuous_sdpObj Qhat chat κ₀)).bddBelow
      ⟨phat, hphat_feas, rfl⟩
  have hlift_mem : lift uhat ∈ unitBox (m + 1) := by
    rw [mem_unitBox_iff]
    intro k
    exact mem_unitBox_iff.mp huhat_opt.1 (ι k)
  rw [← hquad_lift uhat, ← hsdp_eq] at hle1
  exact le_trans (qsmbOptVal_le_of_mem Q₀ c₀ κ₀ hlift_mem) hle1

/-- If `0 < x i < 1` are pairwise distinct and `Y` is symmetric with `Y a b = x a * (1 - x b)`
whenever `x a ≤ x b`, then `Y` is strictly positive definite (`LinearMap.ker Y.mulVecLin = ⊥`). -/
private lemma ker_eq_bot_of_all_upper_active {n : ℕ} {x : Fin n → ℝ}
    {Y : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) (hx_inj : Function.Injective x)
    (hY_symm : Y.IsSymm)
    (hall : ∀ a b : Fin n, x a ≤ x b → Y a b = x a * (1 - x b)) :
    LinearMap.ker Y.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  let σ : Fin n ≃ Fin n := Tuple.sort x
  let y : Fin n → ℝ := fun k ↦ x (σ k)
  have hmono : Monotone y := Tuple.monotone_sort x
  have hstrict : StrictMono y := hmono.strictMono_of_injective (hx_inj.comp σ.injective)
  have hy_pos : ∀ k : Fin n, 0 < y k := fun k ↦ (hx (σ k)).1
  have hy_lt1 : ∀ k : Fin n, y k < 1 := fun k ↦ (hx (σ k)).2
  let β : Fin n → ℝ := fun k ↦
    if h : k.1 + 1 < n then
      (1 - y k) / y k - (1 - y ⟨k.1 + 1, h⟩) / y ⟨k.1 + 1, h⟩
    else
      (1 - y k) / y k
  have hβ_pos : ∀ k : Fin n, 0 < β k := by
    intro k
    dsimp [β]
    split_ifs with h
    · have hlt : y k < y ⟨k.1 + 1, h⟩ := hstrict (Nat.lt_succ_self k.1)
      have h1 := hy_pos k
      have h2 := hy_pos ⟨k.1 + 1, h⟩
      rw [sub_pos, div_lt_div_iff₀ h2 h1]
      nlinarith
    · exact div_pos (sub_pos.mpr (hy_lt1 k)) (hy_pos k)
  have htele : ∀ j : Fin n,
      ∑ k : Fin n, β k * (if j ≤ k then (1 : ℝ) else 0) = (1 - y j) / y j := by
    suffices hgen : ∀ (d : ℕ) (j : Fin n), n - 1 - j.1 = d →
        ∑ k : Fin n, β k * (if j ≤ k then (1 : ℝ) else 0) = (1 - y j) / y j from
      fun j ↦ hgen (n - 1 - j.1) j rfl
    intro d
    induction d with
    | zero =>
      intro j hd
      have hj_last : ¬ j.1 + 1 < n := by have := j.2; omega
      have huniq : ∑ k : Fin n, β k * (if j ≤ k then (1 : ℝ) else 0) = β j := by
        have heq : (∑ k : Fin n, β k * (if j ≤ k then (1 : ℝ) else 0)) =
            ∑ k : Fin n, if k = j then β j else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkj : k = j
          · subst hkj; simp
          · have hnot : ¬ j ≤ k := fun hle ↦ hkj (Fin.ext (by have := k.2; have := j.2; omega))
            simp [hkj, hnot]
        rw [heq, Finset.sum_ite_eq']; simp
      rw [huniq]
      dsimp [β]
      exact dite_eq_right hj_last
    | succ d ih =>
      intro j hd
      have hj_lt : j.1 + 1 < n := by have := j.2; omega
      let j1 : Fin n := ⟨j.1 + 1, hj_lt⟩
      have hsplit : (∑ k : Fin n, β k * (if j ≤ k then (1 : ℝ) else 0)) =
          β j + ∑ k : Fin n, β k * (if j1 ≤ k then (1 : ℝ) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        · simp
        · symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hj0 : β j * (if j1 ≤ j then (1 : ℝ) else 0) = 0 := by
            have : ¬ j1 ≤ j := by simp [j1, Fin.le_def]
            simp [this]
          rw [hj0, zero_add]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : k ≠ j := (Finset.mem_erase.mp hk).1
          have hiff : j ≤ k ↔ j1 ≤ k := by
            simp only [j1, Fin.le_def]
            have hne' : k.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
            omega
          by_cases hjk : j ≤ k
          · have hj1k : j1 ≤ k := hiff.mp hjk
            simp [hjk, hj1k]
          · have hj1k : ¬ j1 ≤ k := fun h ↦ hjk (hiff.mpr h)
            simp [hjk, hj1k]
      rw [hsplit, ih j1 (by dsimp [j1]; omega)]
      dsimp [β]
      rw [dite_eq_left hj_lt]
      dsimp [j1]
      ring
  have hY_tele : ∀ i j : Fin n, Y (σ i) (σ j) =
      ∑ k : Fin n, β k * (if i ≤ k then y i else 0) * (if j ≤ k then y j else 0) := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [hall (σ i) (σ j) (hmono hij)]
      have hsum_eq : (∑ k : Fin n, β k * (if i ≤ k then y i else 0) * (if j ≤ k then y j else 0)) =
          y i * y j * ∑ k : Fin n, β k * (if j ≤ k then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : j ≤ k
        · have hik : i ≤ k := le_trans hij hjk
          simp [hik, hjk]; ring
        · simp [hjk]
      rw [hsum_eq, htele j]
      have hyj : y j ≠ 0 := (hy_pos j).ne'
      field_simp
      rfl
    · rw [← hY_symm.apply (σ i) (σ j), hall (σ j) (σ i) (hmono hji)]
      have hsum_eq : (∑ k : Fin n, β k * (if i ≤ k then y i else 0) * (if j ≤ k then y j else 0)) =
          y j * y i * ∑ k : Fin n, β k * (if i ≤ k then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hik : i ≤ k
        · have hjk : j ≤ k := le_trans hji hik
          simp [hik, hjk]; ring
        · simp [hik]
      rw [hsum_eq, htele i]
      have hyi : y i ≠ 0 := (hy_pos i).ne'
      field_simp
      rfl
  have hquad0 : w ⬝ᵥ (Y *ᵥ w) = 0 := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    rw [hw, dotProduct_zero]
  have hquad_sum : w ⬝ᵥ (Y *ᵥ w) =
      ∑ k : Fin n, β k * (∑ i : Fin n, if i ≤ k then y i * w (σ i) else 0) ^ 2 := by
    have hreindex : w ⬝ᵥ (Y *ᵥ w) =
        ∑ i : Fin n, ∑ j : Fin n, w (σ i) * (Y (σ i) (σ j) * w (σ j)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← σ.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← σ.sum_comp]
    rw [hreindex]
    simp_rw [hY_tele, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : (∑ i : Fin n, ∑ j : Fin n,
        w (σ i) * (β k * (if i ≤ k then y i else 0) * (if j ≤ k then y j else 0) * w (σ j))) =
        β k * ((∑ i : Fin n, if i ≤ k then y i * w (σ i) else 0) *
          (∑ j : Fin n, if j ≤ k then y j * w (σ j) else 0)) := by
      have hprod : (∑ i : Fin n, if i ≤ k then y i * w (σ i) else 0) *
          (∑ j : Fin n, if j ≤ k then y j * w (σ j) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            (if i ≤ k then y i * w (σ i) else 0) * (if j ≤ k then y j * w (σ j) else 0) :=
        Finset.sum_mul_sum Finset.univ Finset.univ _ _
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k <;> simp [hik, hjk]; ring
    rw [hcomm, sq]
  rw [hquad_sum] at hquad0
  have hpref_zero : ∀ k : Fin n, ∑ i : Fin n, (if i ≤ k then y i * w (σ i) else 0) = 0 := by
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hβ_pos k).le (sq_nonneg _)).mp hquad0
    intro k
    have hk := hall_zero k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left (hβ_pos k).ne')
  have hterm_zero : ∀ (m : ℕ) (hm : m < n), y ⟨m, hm⟩ * w (σ ⟨m, hm⟩) = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := hpref_zero ⟨0, hm⟩
      have heq : (∑ i : Fin n, if i ≤ (⟨0, hm⟩ : Fin n) then y i * w (σ i) else 0) =
          y ⟨0, hm⟩ * w (σ ⟨0, hm⟩) := by
        have h1 : (∑ i : Fin n, if i ≤ (⟨0, hm⟩ : Fin n) then y i * w (σ i) else 0) =
            ∑ i : Fin n, if i = ⟨0, hm⟩ then y ⟨0, hm⟩ * w (σ ⟨0, hm⟩) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = ⟨0, hm⟩
          · subst hi; simp
          · have hnot : ¬ i ≤ (⟨0, hm⟩ : Fin n) := fun hle ↦
              hi (Fin.ext (Nat.eq_zero_of_le_zero hle))
            simp [hi, hnot]
        rw [h1, Finset.sum_ite_eq']; simp
      rwa [heq] at h0
    | succ m ih =>
      intro hm
      have h1 := hpref_zero ⟨m + 1, hm⟩
      have h0 := hpref_zero ⟨m, by omega⟩
      have hdiff : (∑ i : Fin n, if i ≤ (⟨m + 1, hm⟩ : Fin n) then y i * w (σ i) else 0) -
          (∑ i : Fin n, if i ≤ (⟨m, by omega⟩ : Fin n) then y i * w (σ i) else 0) =
          y ⟨m + 1, hm⟩ * w (σ ⟨m + 1, hm⟩) := by
        rw [← Finset.sum_sub_distrib]
        have heq : (∑ i : Fin n,
            ((if i ≤ (⟨m + 1, hm⟩ : Fin n) then y i * w (σ i) else 0) -
              (if i ≤ (⟨m, by omega⟩ : Fin n) then y i * w (σ i) else 0))) =
            ∑ i : Fin n, if i = ⟨m + 1, hm⟩ then y ⟨m + 1, hm⟩ * w (σ ⟨m + 1, hm⟩) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = ⟨m + 1, hm⟩
          · subst hi; simp
          · have hne : i.1 ≠ m + 1 := fun h ↦ hi (Fin.ext h)
            have hiff : i ≤ (⟨m + 1, hm⟩ : Fin n) ↔ i ≤ (⟨m, by omega⟩ : Fin n) := by
              simp only [Fin.le_def]; omega
            by_cases hle : i ≤ (⟨m + 1, hm⟩ : Fin n)
            · have hle' := hiff.mp hle
              simp [hi, hle, hle']
            · have hle' : ¬ i ≤ (⟨m, by omega⟩ : Fin n) := fun h ↦ hle (hiff.mpr h)
              simp [hi, hle, hle']
        rw [heq, Finset.sum_ite_eq']; simp
      linarith
  ext a
  obtain ⟨k, rfl⟩ := σ.surjective a
  exact (mul_eq_zero.mp (hterm_zero k.1 k.2)).resolve_left (hy_pos k).ne'

/-- Spectral factorization `Y = U * Uᵀ` of a real symmetric PSD matrix `Y` of rank `r` with
`U : Matrix (Fin n) (Fin r) ℝ` having trivial kernel and surjective transpose. -/
lemma exists_psd_rank_factor {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) :
    let r : ℕ := Module.finrank ℝ (LinearMap.range Y.mulVecLin)
    ∃ U : Matrix (Fin n) (Fin r) ℝ,
      U * Uᵀ = Y ∧
      LinearMap.ker U.mulVecLin = ⊥ ∧
      LinearMap.ker Y.mulVecLin = LinearMap.ker Uᵀ.mulVecLin ∧
      ∀ z : Fin r → ℝ, ∃ v : Fin n → ℝ, Uᵀ *ᵥ v = z := by
  intro r
  have hH : Y.IsHermitian := hY.isHermitian
  have hrank : r = Fintype.card {k : Fin n // hH.eigenvalues k ≠ 0} := by
    simpa [r, Matrix.rank] using hH.rank_eq_card_non_zero_eigs
  let e : Fin r ≃ {k : Fin n // hH.eigenvalues k ≠ 0} := (Fintype.equivFinOfCardEq hrank.symm).symm
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hH.eigenvalues
  have hQ_orth : ∀ k₁ k₂ : Fin n,
      (∑ i : Fin n, Q i k₁ * Q i k₂) = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    have hunit : (star Q * Q) k₁ k₂ = (1 : Matrix (Fin n) (Fin n) ℝ) k₁ k₂ := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      exact congrFun (congrFun h k₁) k₂
    simpa [Q, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hunit
  have hspec : Y = Q * Matrix.diagonal d * Qᵀ := by
    have h := hH.spectral_theorem
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have hd_nn : ∀ k : Fin n, 0 ≤ d k := by
    intro k
    let q : Fin n → ℝ := fun i ↦ Q i k
    have hQtq : Qᵀ *ᵥ q = Pi.single k 1 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q, Pi.single_apply]
      rw [hQ_orth j k]
    have hdiag_k : Matrix.diagonal d *ᵥ Pi.single k (1 : ℝ) = Pi.single k (d k) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
      have heq : (∑ j : Fin n, (if i = j then d i else 0) * if j = k then (1 : ℝ) else 0) =
          ∑ j : Fin n, if j = k then (if i = k then d i else 0) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
      rw [heq, Finset.sum_ite_eq']
      by_cases hik : i = k <;> simp [hik]
    have hQ_k : Q *ᵥ Pi.single k (d k) = fun i ↦ Q i k * d k := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      have heq : (∑ j : Fin n, Q i j * if j = k then d k else 0) =
          ∑ j : Fin n, if j = k then Q i k * d k else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
      rw [heq, Finset.sum_ite_eq']; simp
    have hYq : star q ⬝ᵥ (Y *ᵥ q) = d k := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hQtq, hdiag_k, hQ_k]
      simp only [star_trivial, dotProduct, q]
      have hsum : (∑ x : Fin n, Q x k * (Q x k * d k)) = (∑ x : Fin n, Q x k * Q x k) * d k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, hQ_orth k k]; simp
    rw [← hYq]
    exact hY.dotProduct_mulVec_nonneg q
  have hd_pos : ∀ p : Fin r, 0 < d (e p).1 := fun p ↦
    lt_of_le_of_ne (hd_nn (e p).1) (Ne.symm (e p).2)
  let U : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun i p ↦ Real.sqrt (d (e p).1) * Q i (e p).1
  have hUU : U * Uᵀ = Y := by
    ext i j
    rw [hspec]
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hdiag_sum : (∑ k : Fin n, (∑ x : Fin n, Q i x * (if x = k then d x else 0)) * Q j k) =
        ∑ k : Fin n, Q i k * d k * Q j k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinner : (∑ x : Fin n, Q i x * (if x = k then d x else 0)) =
          ∑ x : Fin n, if x = k then Q i k * d k else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hxk : x = k <;> simp [hxk]
      rw [hinner, Finset.sum_ite_eq']; simp
    rw [hdiag_sum]
    have hprod : (∑ p : Fin r, (Real.sqrt (d (e p).1) * Q i (e p).1) *
        (Real.sqrt (d (e p).1) * Q j (e p).1)) =
        ∑ p : Fin r, Q i (e p).1 * d (e p).1 * Q j (e p).1 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc (Real.sqrt (d (e p).1) * Q i (e p).1) * (Real.sqrt (d (e p).1) * Q j (e p).1)
          = (Real.sqrt (d (e p).1) * Real.sqrt (d (e p).1)) * Q i (e p).1 * Q j (e p).1 := by ring
        _ = d (e p).1 * Q i (e p).1 * Q j (e p).1 := by rw [Real.mul_self_sqrt (hd_nn (e p).1)]
        _ = Q i (e p).1 * d (e p).1 * Q j (e p).1 := by ring
    rw [hprod, e.sum_comp (fun k : {k : Fin n // d k ≠ 0} ↦ Q i k.1 * d k.1 * Q j k.1)]
    rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ d k ≠ 0)
      (fun _ ↦ by simp [d]) (fun k ↦ Q i k * d k * Q j k)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not] at hk
    simp [hk]
  have hsurj : ∀ z : Fin r → ℝ, ∃ v : Fin n → ℝ, Uᵀ *ᵥ v = z := by
    intro z
    let v : Fin n → ℝ := fun i ↦
      ∑ p : Fin r, (z p / Real.sqrt (d (e p).1)) * Q i (e p).1
    refine ⟨v, ?_⟩
    ext q
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply, v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ p : Fin r,
        (∑ i : Fin n, Real.sqrt (d (e q).1) * Q i (e q).1 *
          ((z p / Real.sqrt (d (e p).1)) * Q i (e p).1)) =
        if p = q then z q else 0 := by
      intro p
      have hfactor : (∑ i : Fin n, Real.sqrt (d (e q).1) * Q i (e q).1 *
          ((z p / Real.sqrt (d (e p).1)) * Q i (e p).1)) =
          (Real.sqrt (d (e q).1) * (z p / Real.sqrt (d (e p).1))) *
            ∑ i : Fin n, Q i (e q).1 * Q i (e p).1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, hQ_orth (e q).1 (e p).1]
      by_cases hpq : p = q
      · subst hpq
        have hsq_ne : Real.sqrt (d (e p).1) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos p)).ne'
        simp only [ite_true, mul_one]
        field_simp [hsq_ne]
      · have he_ne : (e q).1 ≠ (e p).1 := fun h ↦ hpq (e.injective (Subtype.ext h)).symm
        simp [hpq, he_ne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']; simp
  have hkerU : LinearMap.ker U.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro α hα
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hα
    obtain ⟨v, hv⟩ := hsurj α
    have hdot : α ⬝ᵥ α = 0 := by
      calc α ⬝ᵥ α = (Uᵀ *ᵥ v) ⬝ᵥ α := by rw [hv]
        _ = v ⬝ᵥ (U *ᵥ α) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = 0 := by rw [hα, dotProduct_zero]
    ext p
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (α q)).mp
      hdot p (Finset.mem_univ p)
    exact mul_self_eq_zero.mp hsq
  have hkerY : LinearMap.ker Y.mulVecLin = LinearMap.ker Uᵀ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have h1 : v ⬝ᵥ ((U * Uᵀ) *ᵥ v) = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have h2 : v ᵥ* U = Uᵀ *ᵥ v := (Matrix.mulVec_transpose U v).symm
      rw [h2] at h1
      have hdot : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = 0 := by
        rw [← h1, hUU, hv, dotProduct_zero]
      ext p
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg ((Uᵀ *ᵥ v) q)).mp
        hdot p (Finset.mem_univ p)
      exact mul_self_eq_zero.mp hsq
    · intro hv
      rw [← hUU, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact ⟨U, hUU, hkerU, hkerY, hsurj⟩

/-- Signed higher-rank ray-exit step along `(w, ΔY) = (U *ᵥ α, U * S_r * Uᵀ)` when either `α ≠ 0`
or `S_r` has a strictly negative quadratic form value. -/
lemma exists_rankTwo_ray_step_signed {n r : ℕ} (hr1 : 1 ≤ r)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} {c₀ : Fin n → ℝ} {κ₀ : ℝ}
    {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y))
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    {U : Matrix (Fin n) (Fin r) ℝ} (hUU : U * Uᵀ = Y)
    (hkerU : LinearMap.ker U.mulVecLin = ⊥)
    (hkerY : LinearMap.ker Y.mulVecLin = LinearMap.ker Uᵀ.mulVecLin)
    (hsurj : ∀ z : Fin r → ℝ, ∃ v : Fin n → ℝ, Uᵀ *ᵥ v = z)
    (α : Fin r → ℝ) (S_r : Matrix (Fin r) (Fin r) ℝ) (hSr_symm : S_r.IsSymm)
    (hsigned : α ≠ 0 ∨ ∃ z : Fin r → ℝ, z ⬝ᵥ (S_r *ᵥ z) < 0)
    (hact : ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
      x a * (U *ᵥ α) b + (U *ᵥ α) a * x b + (U * S_r * Uᵀ) a b - (U *ᵥ α) a = 0) :
    ∃ (x₁ : Fin n → ℝ) (Y₁ : Matrix (Fin n) (Fin n) ℝ),
      IsQSMBSDPOptimal Q₀ c₀ κ₀ (x₁, Matrix.vecMulVec x₁ x₁ + Y₁) ∧
      (∀ a b : Fin n, (Matrix.vecMulVec x x + Y) a b = x a →
        (Matrix.vecMulVec x₁ x₁ + Y₁) a b = x₁ a) ∧
      LinearMap.ker Y.mulVecLin ≤ LinearMap.ker Y₁.mulVecLin ∧
      (Y₁ = 0 ∨ (∃ j : Fin n, x₁ j = 0 ∨ x₁ j = 1) ∨
        (activeRLTSet x Y).card < (activeRLTSet x₁ Y₁).card ∨
        Module.finrank ℝ (LinearMap.ker Y.mulVecLin) <
          Module.finrank ℝ (LinearMap.ker Y₁.mulVecLin)) := by
  let w : Fin n → ℝ := U *ᵥ α
  let ΔY : Matrix (Fin n) (Fin n) ℝ := U * S_r * Uᵀ
  let B_quad : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec w w
  let Mr : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦
    (1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r - (t ^ 2) • Matrix.vecMulVec α α
  let xRay : ℝ → (Fin n → ℝ) := fun t ↦ x + t • w
  let YRay : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ U * Mr t * Uᵀ
  let XRay : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Matrix.vecMulVec (xRay t) (xRay t) + YRay t
  have hYRay_eq : ∀ t : ℝ, YRay t = Y + t • ΔY - (t ^ 2) • B_quad := by
    intro t
    have hUαU : U * Matrix.vecMulVec α α * Uᵀ = B_quad := by
      ext a b
      simp only [B_quad, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    calc YRay t =
          U * ((1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r - (t ^ 2) • Matrix.vecMulVec α α) * Uᵀ :=
          rfl
      _ = U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᵀ + t • (U * S_r * Uᵀ) -
            (t ^ 2) • (U * Matrix.vecMulVec α α * Uᵀ) := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = Y + t • ΔY - (t ^ 2) • B_quad := by
          rw [Matrix.mul_one, hUU, hUαU]
  have hquad_conj : ∀ (M : Matrix (Fin r) (Fin r) ℝ) (v : Fin n → ℝ),
      v ⬝ᵥ ((U * M * Uᵀ) *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Uᵀ *ᵥ v)) := by
    intro M v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hlift_psd : ∀ {M : Matrix (Fin r) (Fin r) ℝ}, M.PosSemidef → (U * M * Uᵀ).PosSemidef := by
    intro M hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b
      have hMsym := hM.isHermitian
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [star_trivial, ← hMsym.apply p q]; ring
    · have hquad : v ⬝ᵥ ((U * M * Uᵀ) *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Uᵀ *ᵥ v)) := hquad_conj M v
      simpa [star_trivial, hquad] using hM.dotProduct_mulVec_nonneg (Uᵀ *ᵥ v)
  have h1_psd : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun z ↦ ?_⟩
    simp only [star_trivial, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (z p)
  have hαα_smul_psd : ∀ {c : ℝ}, 0 ≤ c → (c • Matrix.vecMulVec α α).PosSemidef := by
    intro c hc
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    · have hq : star z ⬝ᵥ ((c • Matrix.vecMulVec α α) *ᵥ z) = c * (α ⬝ᵥ z) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hq]
      exact mul_nonneg hc (sq_nonneg _)
  have hB1_symm : (S_r - Matrix.vecMulVec α α).IsSymm := by
    ext p q; simp [hSr_symm.apply p q, Matrix.vecMulVec_apply, mul_comm]
  have hB2_symm : (-S_r - Matrix.vecMulVec α α).IsSymm := by
    ext p q; simp [hSr_symm.apply p q, Matrix.vecMulVec_apply, mul_comm]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_psd⟩ := posSemidef_add_mul_symm_mul_of_small h1_psd hB1_symm
  obtain ⟨δ₂, hδ₂_pos, hδ₂_psd⟩ := posSemidef_add_mul_symm_mul_of_small h1_psd hB2_symm
  let δ_psd : ℝ := min (min δ₁ δ₂) 1
  have hδ_psd_pos : 0 < δ_psd := lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one
  have hMr_twoSided : ∀ t ∈ Set.Icc (-δ_psd) δ_psd, (Mr t).PosSemidef := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · have ht1 : t ≤ 1 := le_trans ht.2 (min_le_right _ _)
      have hdecomp : Mr t =
          ((1 : Matrix (Fin r) (Fin r) ℝ) +
            t • ((1 : Matrix (Fin r) (Fin r) ℝ) * (S_r - Matrix.vecMulVec α α) * 1)) +
          (t - t ^ 2) • Matrix.vecMulVec α α := by
        rw [Matrix.one_mul, Matrix.mul_one]
        ext p q
        simp only [Mr, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hdecomp]
      refine (hδ₁_psd t ?_).add (hαα_smul_psd (by nlinarith))
      rw [abs_of_nonneg ht0]
      exact le_trans ht.2 (le_trans (min_le_left _ _) (min_le_left _ _))
    · let s : ℝ := -t
      have hs0 : 0 ≤ s := neg_nonneg.mpr ht0
      have hs_le : s ≤ δ_psd := by dsimp [s]; linarith [ht.1]
      have hs1 : s ≤ 1 := le_trans hs_le (min_le_right _ _)
      have hdecomp : Mr t =
          ((1 : Matrix (Fin r) (Fin r) ℝ) +
            s • ((1 : Matrix (Fin r) (Fin r) ℝ) * (-S_r - Matrix.vecMulVec α α) * 1)) +
          (s - s ^ 2) • Matrix.vecMulVec α α := by
        rw [Matrix.one_mul, Matrix.mul_one]
        ext p q
        simp only [Mr, s, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hdecomp]
      refine (hδ₂_psd s ?_).add (hαα_smul_psd (by nlinarith))
      rw [abs_of_nonneg hs0]
      exact le_trans hs_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hXRay_aff : ∀ (t : ℝ) (a b : Fin n),
      XRay t a b - xRay t a =
        ((Matrix.vecMulVec x x + Y) a b - x a) +
          t * (x a * w b + w a * x b + ΔY a b - w a) := by
    intro t a b
    simp only [XRay, xRay, hYRay_eq, B_quad, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hact_ray : ∀ (t : ℝ) (a b : Fin n), (a, b) ∈ activeRLTSet x Y →
      XRay t a b = xRay t a := by
    intro t a b hab
    have h1 := hXRay_aff t a b
    have h2 : (Matrix.vecMulVec x x + Y) a b - x a = 0 := by
      rw [mem_activeRLTSet_iff] at hab
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
      linarith
    have h3 : x a * w b + w a * x b + ΔY a b - w a = 0 := hact a b hab
    rw [h2, h3, mul_zero, add_zero] at h1
    linarith
  let inact := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab ∉ activeRLTSet x Y
  let M_inact : ℝ := ∑ ab ∈ inact,
    (|x ab.1 * w ab.2 + w ab.1 * x ab.2 + ΔY ab.1 ab.2 - w ab.1| + 1) + 1
  have hM_inact_pos : 0 < M_inact := by
    have : 0 ≤ ∑ ab ∈ inact,
        (|x ab.1 * w ab.2 + w ab.1 * x ab.2 + ΔY ab.1 ab.2 - w ab.1| + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [M_inact]; linarith
  let g_inact : ℝ := if h : inact.Nonempty then
    inact.inf' h fun ab ↦ x ab.1 - (Matrix.vecMulVec x x + Y) ab.1 ab.2 else 1
  have hg_pos : 0 < g_inact := by
    dsimp [g_inact]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro ab hab
      simp only [inact, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rw [mem_activeRLTSet_iff] at hab
      exact sub_pos.mpr (lt_of_le_of_ne (hopt.1.1 ab.1 ab.2) hab)
    · exact zero_lt_one
  let δ_tot : ℝ := min δ_psd (g_inact / M_inact)
  have hδ_tot_pos : 0 < δ_tot := lt_min hδ_psd_pos (div_pos hg_pos hM_inact_pos)
  have hfeas_seg : ∀ t ∈ Set.Icc (-δ_tot) δ_tot,
      (xRay t, XRay t) ∈ qsmbSDPFeasible n := by
    intro t ht
    refine ⟨fun a b ↦ ?_, ?_⟩
    · by_cases hab : (a, b) ∈ activeRLTSet x Y
      · exact (hact_ray t a b hab).le
      · have hab_in : (a, b) ∈ inact := by simp [inact, hab]
        have hgap : g_inact ≤ x a - (Matrix.vecMulVec x x + Y) a b := by
          dsimp [g_inact]; rw [dite_eq_left ⟨(a, b), hab_in⟩]
          exact Finset.inf'_le _ hab_in
        have hslope : |x a * w b + w a * x b + ΔY a b - w a| ≤ M_inact := by
          have h2 := Finset.single_le_sum
            (f := fun p : Fin n × Fin n ↦
              |x p.1 * w p.2 + w p.1 * x p.2 + ΔY p.1 p.2 - w p.1| + 1)
            (fun p _ ↦ by positivity) hab_in
          dsimp [M_inact]; linarith
        have habs_t : |t| ≤ g_inact / M_inact :=
          le_trans (abs_le.mpr ⟨ht.1, ht.2⟩) (min_le_right _ _)
        have hmul : |t| * |x a * w b + w a * x b + ΔY a b - w a| ≤ g_inact := by
          calc |t| * |x a * w b + w a * x b + ΔY a b - w a|
              ≤ (g_inact / M_inact) * M_inact :=
                mul_le_mul habs_t hslope (abs_nonneg _) (div_nonneg hg_pos.le hM_inact_pos.le)
            _ = g_inact := by field_simp [hM_inact_pos.ne']
        have haff := hXRay_aff t a b
        have hle_g : t * (x a * w b + w a * x b + ΔY a b - w a) ≤ g_inact :=
          le_trans (le_abs_self _) (by rw [abs_mul]; exact hmul)
        linarith
    · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec]
      have heq_sub : XRay t - Matrix.vecMulVec (xRay t) (xRay t) = YRay t := by
        dsimp [XRay]; abel
      rw [heq_sub]
      exact hlift_psd (hMr_twoSided t ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1,
        le_trans ht.2 (min_le_left _ _)⟩)
  have hobj_const : ∀ t : ℝ, sdpObj Q₀ c₀ κ₀ (xRay t, XRay t) =
      sdpObj Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y) := by
    intro t
    have hcurve : (xRay t, XRay t) =
        (x + t • w, Matrix.vecMulVec (x + t • w) (x + t • w) +
          (Y + t • ΔY - (t ^ 2) • Matrix.vecMulVec w w)) := by
      ext <;> simp [XRay, xRay, hYRay_eq, B_quad]
    rw [hcurve]
    exact sdpObj_ray_const_of_twoSided hopt w ΔY hδ_tot_pos (fun s hs ↦ by
      have hcs : (x + s • w, Matrix.vecMulVec (x + s • w) (x + s • w) +
          (Y + s • ΔY - (s ^ 2) • Matrix.vecMulVec w w)) = (xRay s, XRay s) := by
        ext <;> simp [XRay, xRay, hYRay_eq, B_quad]
      rw [hcs]; exact hfeas_seg s hs) t
  have hneg_dir : w ≠ 0 ∨ ∃ v : Fin n → ℝ, v ⬝ᵥ (ΔY *ᵥ v) < 0 := by
    rcases hsigned with hα0 | ⟨z, hz⟩
    · left
      intro hw0
      have hmem : α ∈ LinearMap.ker U.mulVecLin := hw0
      rw [hkerU, Submodule.mem_bot] at hmem
      exact hα0 hmem
    · right
      obtain ⟨v, hv⟩ := hsurj z
      refine ⟨v, ?_⟩
      dsimp [ΔY]
      rw [hquad_conj S_r v, hv]
      exact hz
  obtain ⟨tmax, htmax_pos, htmax_out⟩ :
      ∃ tmax : ℝ, 0 < tmax ∧ (xRay tmax, XRay tmax) ∉ qsmbSDPFeasible n := by
    rcases hneg_dir with hw0 | ⟨v, hv⟩
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw0
      refine ⟨2 / |w j₀| + 1, by positivity, fun hmem ↦ ?_⟩
      have hbox := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hmem) j₀
      simp only [xRay, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbox
      have hlen : 2 < (2 / |w j₀| + 1) * |w j₀| := by
        have hpos : 0 < |w j₀| := abs_pos.mpr hj₀
        have : (2 / |w j₀| + 1) * |w j₀| = 2 + |w j₀| := by field_simp [hpos.ne']
        linarith
      rcases lt_or_gt_of_ne hj₀ with hneg | hpos
      · rw [abs_of_neg hneg] at hlen hbox
        linarith [(hx j₀).2, hbox.1]
      · rw [abs_of_pos hpos] at hlen hbox
        linarith [(hx j₀).1, hbox.2]
    · let t_val : ℝ := (v ⬝ᵥ (Y *ᵥ v) + 1) / (-(v ⬝ᵥ (ΔY *ᵥ v))) + 1
      have hneg_pos : 0 < -(v ⬝ᵥ (ΔY *ᵥ v)) := neg_pos.mpr hv
      have ht_val_pos : 0 < t_val :=
        add_pos_of_nonneg_of_pos (div_nonneg (by linarith [quadForm_nonneg_of_posSemidef hY v])
          hneg_pos.le) zero_lt_one
      refine ⟨t_val, ht_val_pos, fun hmem ↦ ?_⟩
      have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hmem.2
      have heq_sub : XRay t_val - Matrix.vecMulVec (xRay t_val) (xRay t_val) = YRay t_val := by
        dsimp [XRay]; abel
      rw [heq_sub] at hschur
      have hnn := quadForm_nonneg_of_posSemidef hschur v
      rw [hYRay_eq] at hnn
      have hsplit : v ⬝ᵥ ((Y + t_val • ΔY - (t_val ^ 2) • B_quad) *ᵥ v) =
          v ⬝ᵥ (Y *ᵥ v) - t_val * (-(v ⬝ᵥ (ΔY *ᵥ v))) - t_val ^ 2 * (w ⬝ᵥ v) ^ 2 := by
        have hBq_q : v ⬝ᵥ (B_quad *ᵥ v) = (w ⬝ᵥ v) ^ 2 := by
          simp only [B_quad, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_add, dotProduct_smul, smul_eq_mul, hBq_q]
        ring
      have hmul_eq : t_val * (-(v ⬝ᵥ (ΔY *ᵥ v))) =
          v ⬝ᵥ (Y *ᵥ v) + 1 + (-(v ⬝ᵥ (ΔY *ᵥ v))) := by
        dsimp [t_val]
        rw [add_mul, div_mul_cancel₀ _ hneg_pos.ne', one_mul]
      have hsq_nn : 0 ≤ t_val ^ 2 * (w ⬝ᵥ v) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
  let TSet : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ tmax ∧ (xRay t, XRay t) ∈ qsmbSDPFeasible n}
  have hTSet_ne : TSet.Nonempty := ⟨0, le_rfl, htmax_pos.le, by
    have hx0 : xRay 0 = x := by simp [xRay]
    have hX0 : XRay 0 = Matrix.vecMulVec x x + Y := by
      ext; simp [XRay, xRay, hYRay_eq]
    rw [hx0, hX0]
    exact hopt.1⟩
  have hTSet_comp : IsCompact TSet := by
    have heq : TSet = Set.Icc (0 : ℝ) tmax ∩
        (fun t : ℝ ↦ (xRay t, XRay t)) ⁻¹' qsmbSDPFeasible n := by
      ext t
      simp only [TSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
      tauto
    rw [heq]
    refine isCompact_Icc.inter_right ((isCompact_qsmbSDPFeasible n).isClosed.preimage ?_)
    have hx_cont : Continuous xRay := continuous_const.add (continuous_id.smul continuous_const)
    have hY_cont : Continuous YRay := by
      have hY_fn : YRay = fun t ↦ Y + t • ΔY - (t ^ 2) • B_quad := funext hYRay_eq
      rw [hY_fn]
      exact (continuous_const.add (continuous_id.smul continuous_const)).sub
        ((continuous_id.pow 2).smul continuous_const)
    refine hx_cont.prodMk (Continuous.add ?_ hY_cont)
    refine continuous_matrix fun a b ↦ ?_
    simp only [Matrix.vecMulVec_apply]
    exact (continuous_apply a).comp hx_cont |>.mul ((continuous_apply b).comp hx_cont)
  let tstar : ℝ := sSup TSet
  have htstar_mem : tstar ∈ TSet := hTSet_comp.sSup_mem hTSet_ne
  have htstar_lt_tmax : tstar < tmax :=
    lt_of_le_of_ne htstar_mem.2.1 fun heq ↦ htmax_out (heq ▸ htstar_mem.2.2)
  have hker_ray : ∀ t : ℝ, LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (YRay t).mulVecLin := by
    intro t v hv
    rw [hkerY] at hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    dsimp [YRay]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  refine ⟨xRay tstar, YRay tstar, ?_, fun a b hab ↦ ?_, hker_ray tstar, ?_⟩
  · refine ⟨htstar_mem.2.2, fun q hq ↦ ?_⟩
    have heq : (xRay tstar, Matrix.vecMulVec (xRay tstar) (xRay tstar) + YRay tstar) =
        (xRay tstar, XRay tstar) := rfl
    rw [heq, hobj_const tstar]
    exact hopt.2 q hq
  · exact hact_ray tstar a b (mem_activeRLTSet_iff.mpr hab)
  · by_cases hY1_zero : YRay tstar = 0
    · exact Or.inl hY1_zero
    · right
      by_cases hbd : ∃ j : Fin n, xRay tstar j = 0 ∨ xRay tstar j = 1
      · exact Or.inl hbd
      · right
        push Not at hbd
        have hx1_box := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox htstar_mem.2.2)
        have hx1_int : ∀ j : Fin n, 0 < xRay tstar j ∧ xRay tstar j < 1 := fun j ↦
          ⟨lt_of_le_of_ne (hx1_box j).1 (Ne.symm (hbd j).1),
           lt_of_le_of_ne (hx1_box j).2 (hbd j).2⟩
        by_cases hact_grow :
            (activeRLTSet x Y).card < (activeRLTSet (xRay tstar) (YRay tstar)).card
        · exact Or.inl hact_grow
        · right
          have hsub_act : activeRLTSet x Y ⊆ activeRLTSet (xRay tstar) (YRay tstar) := by
            intro ab hab
            rw [mem_activeRLTSet_iff]
            exact hact_ray tstar ab.1 ab.2 hab
          have heq_act : activeRLTSet x Y = activeRLTSet (xRay tstar) (YRay tstar) :=
            Finset.eq_of_subset_of_card_le hsub_act (Nat.le_of_not_lt hact_grow)
          by_contra hnot_fin
          have hfin_eq : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) =
              Module.finrank ℝ (LinearMap.ker (YRay tstar).mulVecLin) :=
            le_antisymm (Submodule.finrank_mono (hker_ray tstar)) (Nat.le_of_not_lt hnot_fin)
          have hker_eq_star : LinearMap.ker Y.mulVecLin = LinearMap.ker (YRay tstar).mulVecLin :=
            Submodule.eq_of_le_of_finrank_eq (hker_ray tstar) hfin_eq
          have hker_Mr : LinearMap.ker (Mr tstar).mulVecLin = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro z hz
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
            obtain ⟨v, hv⟩ := hsurj z
            have hv_ker : v ∈ LinearMap.ker (YRay tstar).mulVecLin := by
              simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
              dsimp [YRay]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                hv, hz, Matrix.mulVec_zero]
            rw [← hker_eq_star, hkerY] at hv_ker
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_ker
            rw [← hv, hv_ker]
          have hMr_psd : (Mr tstar).PosSemidef := by
            have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp htstar_mem.2.2.2
            have heq_sub :
                XRay tstar - Matrix.vecMulVec (xRay tstar) (xRay tstar) = YRay tstar := by
              dsimp [XRay]; abel
            rw [heq_sub] at hschur
            rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun z ↦ ?_⟩
            · ext p q
              simp only [Mr, Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
                Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
                smul_eq_mul, eq_comm]
              rw [hSr_symm.apply p q]
              ring
            · obtain ⟨v, hv⟩ := hsurj z
              have hq : v ⬝ᵥ (YRay tstar *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (Mr tstar *ᵥ (Uᵀ *ᵥ v)) :=
                hquad_conj (Mr tstar) v
              have hnn := quadForm_nonneg_of_posSemidef hschur v
              rw [hq, hv] at hnn
              simpa [star_trivial] using hnn
          let B_tot : Matrix (Fin r) (Fin r) ℝ :=
            S_r - (2 * tstar + 1) • Matrix.vecMulVec α α
          have hB_tot_symm : B_tot.IsSymm := by
            ext p q; simp [B_tot, hSr_symm.apply p q, Matrix.vecMulVec_apply, mul_comm]
          have h1_ne : (1 : Matrix (Fin r) (Fin r) ℝ) ≠ 0 := by
            intro h0
            have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr1
            obtain ⟨p₀⟩ := this
            have := congrFun (congrFun h0 p₀) p₀
            simp at this
          have hker_one : LinearMap.ker (1 : Matrix (Fin r) (Fin r) ℝ).mulVecLin = ⊥ := by
            ext z; simp
          have hnot_open : ∃ ε_psd : ℝ, 0 < ε_psd ∧
              ∀ s ∈ Set.Icc (0 : ℝ) ε_psd,
                (Mr tstar + s • ((1 : Matrix (Fin r) (Fin r) ℝ) * B_tot * 1)).PosSemidef := by
            by_contra hno
            have hlt := exists_kernel_increase_of_not_posDef_on_range
              h1_psd h1_ne hMr_psd hB_tot_symm
              (by rw [hker_one]; exact bot_le) hno
            rw [hker_one, hker_Mr] at hlt
            exact lt_irrefl _ hlt
          obtain ⟨ε_psd, hε_psd_pos, hε_psd⟩ := hnot_open
          let ε_r : ℝ := min ε_psd 1
          have hε_r_pos : 0 < ε_r := lt_min hε_psd_pos zero_lt_one
          have hMr_ext : ∀ s ∈ Set.Icc (0 : ℝ) ε_r, (Mr (tstar + s)).PosSemidef := by
            intro s hs
            have hs1 : s ≤ 1 := le_trans hs.2 (min_le_right _ _)
            have hdecomp : Mr (tstar + s) =
                (Mr tstar + s • ((1 : Matrix (Fin r) (Fin r) ℝ) * B_tot * 1)) +
                (s - s ^ 2) • Matrix.vecMulVec α α := by
              rw [Matrix.one_mul, Matrix.mul_one]
              ext p q
              simp only [Mr, B_tot, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                smul_eq_mul]
              ring
            rw [hdecomp]
            exact (hε_psd s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩).add
              (hαα_smul_psd (by nlinarith [hs.1]))
          let g_inact' : ℝ := if h : inact.Nonempty then
            inact.inf' h fun ab ↦ xRay tstar ab.1 - XRay tstar ab.1 ab.2 else 1
          have hg_pos' : 0 < g_inact' := by
            dsimp [g_inact']
            split_ifs with h
            · rw [Finset.lt_inf'_iff]
              intro ab hab
              simp only [inact, Finset.mem_filter, Finset.mem_univ, true_and] at hab
              rw [heq_act, mem_activeRLTSet_iff] at hab
              exact sub_pos.mpr (lt_of_le_of_ne (htstar_mem.2.2.1 ab.1 ab.2) hab)
            · exact zero_lt_one
          have hn_pos : 0 < n := by
            rcases Nat.eq_zero_or_pos n with rfl | hpos
            · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr1
              obtain ⟨p₀⟩ := this
              have hmem : Pi.single p₀ (1 : ℝ) ∈ LinearMap.ker U.mulVecLin := by
                ext i; exact Fin.elim0 i
              rw [hkerU, Submodule.mem_bot] at hmem
              simpa using congrFun hmem p₀
            · exact hpos
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
          let g_box : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦
            min (xRay tstar j) (1 - xRay tstar j)
          have hg_box_pos : 0 < g_box := by
            rw [Finset.lt_inf'_iff]
            intro j _
            exact lt_min (hx1_int j).1 (by linarith [(hx1_int j).2])
          let M_w : ℝ := ∑ j : Fin n, |w j| + 1
          have hM_w_pos : 0 < M_w := by
            have : 0 ≤ ∑ j : Fin n, |w j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            dsimp [M_w]; linarith
          let s : ℝ := min (min ε_r ((tmax - tstar) / 2)) (min (g_inact' / M_inact) (g_box / M_w))
          have hs_pos : 0 < s :=
            lt_min (lt_min hε_r_pos (half_pos (sub_pos.mpr htstar_lt_tmax)))
              (lt_min (div_pos hg_pos' hM_inact_pos) (div_pos hg_box_pos hM_w_pos))
          have hs_mem : tstar + s ∈ TSet := by
            refine ⟨by linarith [htstar_mem.1], ?_, ⟨fun a b ↦ ?_, ?_⟩⟩
            · have hs_le : s ≤ (tmax - tstar) / 2 :=
                le_trans (min_le_left _ _) (min_le_right _ _)
              linarith
            · by_cases hab : (a, b) ∈ activeRLTSet x Y
              · exact (hact_ray (tstar + s) a b hab).le
              · have hab_in : (a, b) ∈ inact := by simp [inact, hab]
                have hgap : g_inact' ≤ xRay tstar a - XRay tstar a b := by
                  dsimp [g_inact']; rw [dite_eq_left ⟨(a, b), hab_in⟩]
                  exact Finset.inf'_le _ hab_in
                have hslope : |x a * w b + w a * x b + ΔY a b - w a| ≤ M_inact := by
                  have h2 := Finset.single_le_sum
                    (f := fun p : Fin n × Fin n ↦
                      |x p.1 * w p.2 + w p.1 * x p.2 + ΔY p.1 p.2 - w p.1| + 1)
                    (fun p _ ↦ by positivity) hab_in
                  dsimp [M_inact]; linarith
                have hs_le : s ≤ g_inact' / M_inact :=
                  le_trans (min_le_right _ _) (min_le_left _ _)
                have hmul : s * |x a * w b + w a * x b + ΔY a b - w a| ≤ g_inact' := by
                  calc s * |x a * w b + w a * x b + ΔY a b - w a|
                      ≤ (g_inact' / M_inact) * M_inact :=
                        mul_le_mul hs_le hslope (abs_nonneg _)
                          (div_nonneg hg_pos'.le hM_inact_pos.le)
                    _ = g_inact' := by field_simp [hM_inact_pos.ne']
                have haff1 := hXRay_aff tstar a b
                have haff2 := hXRay_aff (tstar + s) a b
                have hdiff_aff : (XRay (tstar + s) a b - xRay (tstar + s) a) =
                    (XRay tstar a b - xRay tstar a) +
                      s * (x a * w b + w a * x b + ΔY a b - w a) := by
                  rw [haff1, haff2]; ring
                have hle_g : s * (x a * w b + w a * x b + ΔY a b - w a) ≤ g_inact' :=
                  le_trans (le_abs_self _) (by rw [abs_mul, abs_of_nonneg hs_pos.le]; exact hmul)
                linarith
            · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec]
              have heq_sub : XRay (tstar + s) -
                  Matrix.vecMulVec (xRay (tstar + s)) (xRay (tstar + s)) = YRay (tstar + s) := by
                dsimp [XRay]; abel
              rw [heq_sub]
              exact hlift_psd (hMr_ext s ⟨hs_pos.le, le_trans (min_le_left _ _) (min_le_left _ _)⟩)
          have hle_sup := le_csSup hTSet_comp.bddAbove hs_mem
          dsimp [tstar] at hle_sup
          linarith

end QSMBVerification

end Papers.arxiv_2504_03996
