module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.MulticolorSizeRamsey
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Papers.arxiv_2511_16656.ColoringReduction
import Papers.arxiv_2511_16656.UpperBound

/-!
# Proof of the Main Theorem (`thm:main`)

Formalization of the lower bound `sizeRamseyNumber_pathGraph_lower`, main theorem `theorem_main`
(`thm:main`, `main.tex:306-309`), and standing-hypothesis non-vacuity witness
`theorem_main_nonvacuity` from `arXiv:2511.16656` (v2), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2511_16656

public section

open Finset SimpleGraph

private lemma card_edgeFinset_ge_of_pathGraph_isContained {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {k : ℕ} (hk : 1 ≤ k) (h : pathGraph k ⊑ F) :
    k - 1 ≤ #F.edgeFinset := by
  obtain ⟨f⟩ := h
  let φ : Fin (k - 1) → F.edgeFinset := fun i ↦
    ⟨s(f ⟨i.val, by omega⟩, f ⟨i.val + 1, by omega⟩),
      mem_edgeFinset.mpr (f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl)))⟩
  have hφ : Function.Injective φ := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨hi, _⟩ | ⟨hi, hj⟩
    · exact Fin.ext (by simpa using congrArg Fin.val (f.injective hi))
    · have h1 := congrArg Fin.val (f.injective hi)
      have h2 := congrArg Fin.val (f.injective hj); dsimp at h1 h2; omega
  have hcard := Fintype.card_le_of_injective φ hφ
  rwa [Fintype.card_fin, Fintype.card_coe] at hcard

private lemma sizeRamseyNumber_pathGraph_ge_sub_one {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    k - 1 ≤ SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) := by
  refine SimpleGraph.le_sizeRamseyNumber_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
  let C : F.EdgeLabeling (Fin r) := EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, hr⟩) fun _ _ _ ↦ rfl
  obtain ⟨c, hc⟩ := (SimpleGraph.isEdgeRamsey_iff.mp hF) C
  exact card_edgeFinset_ge_of_pathGraph_isContained hk
    (hc.trans ⟨⟨⟨id, fun h ↦ C.labelGraph_le h⟩, fun _ _ h ↦ h⟩⟩)

-- Source correspondence: `sec:main-pf` (`main.tex:512-622`)
/-- Lower bound for the multicolour size Ramsey number of `pathGraph k` (`sec:main-pf`,
`main.tex:512-622`): `c * r^2 * log r * k ≤ r̂_r(P_k)` for all `r ≥ 2`, `k ≥ 200 log r`. -/
theorem sizeRamseyNumber_pathGraph_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
      c * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) ≤
        (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) : ℝ) := by
  obtain ⟨c₀, hc₀_pos, R_big, hR_big_200, hcol⟩ := exists_edgeLabeling_no_pathGraph_of_le
  have hR_big_log_pos : 0 < Real.log R_big :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2 ^ 200) hR_big_200)
  let c_lo : ℝ := min c₀ (1 / (2 * (R_big : ℝ) ^ 2 * Real.log R_big))
  refine ⟨c_lo, lt_min hc₀_pos (by positivity), fun r hr k hk ↦ ?_⟩
  by_cases hr_big : R_big ≤ r
  · have hr200 : 2 ^ 200 ≤ r := hR_big_200.trans hr_big
    have hlog1 : 1 ≤ Real.log r := one_le_log_of_two_pow_200 hr200
    have hlog_pos : 0 < Real.log r := by linarith
    have hk_pos : 0 < k := by
      have : (200 : ℝ) ≤ 200 * Real.log r := by linarith
      have hk200 : 200 ≤ k := by exact_mod_cast this.trans hk
      omega
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    suffices hcore : c₀ * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) ≤
        (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) : ℝ) from
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) hlog_pos.le)
        hk_r.le).trans hcore
    rw [← Nat.ceil_le]
    refine SimpleGraph.le_sizeRamseyNumber_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
    by_contra! hlt
    have hF_edges : (#F.edgeFinset : ℝ) ≤ c₀ * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) :=
      (Nat.lt_ceil.mp hlt).le
    obtain ⟨C, hC_free⟩ := hcol hr_big hk F hF_edges
    obtain ⟨c, hc⟩ := (SimpleGraph.isEdgeRamsey_iff.mp hF) C
    exact hC_free c hc
  · have hr_lt : r < R_big := Nat.lt_of_not_ge hr_big
    have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
    have hlog2 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr)
    have hk_ge2 : 2 ≤ k := by
      have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
        simpa [show (1 + 1 : ℝ) = 2 by norm_num, show (1 + 2 : ℝ) = 3 by norm_num] using
          Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
      by_contra hlt; have hk_le : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      linarith
    have hram := sizeRamseyNumber_pathGraph_ge_sub_one (r := r) (k := k) (by omega) (by omega)
    have hhalf_le : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have hreal : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
      linarith
    have hR_pos : (0 : ℝ) < (R_big : ℝ) := by exact_mod_cast (by omega : 0 < R_big)
    have hlog_le_R : Real.log r ≤ Real.log R_big :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hr_lt.le)
    have hc_le : c_lo ≤ 1 / (2 * (R_big : ℝ) ^ 2 * Real.log R_big) := min_le_right _ _
    have hk_pos : (0 : ℝ) < k := by positivity
    have hr_le : (r : ℝ) ≤ (R_big : ℝ) := by exact_mod_cast hr_lt.le
    calc c_lo * (r : ℝ) ^ 2 * Real.log r * (k : ℝ)
        ≤ (1 / (2 * (R_big : ℝ) ^ 2 * Real.log R_big)) *
            (R_big : ℝ) ^ 2 * Real.log R_big * (k : ℝ) := by gcongr
      _ = (k : ℝ) / 2 := by field_simp [hR_pos.ne', hR_big_log_pos.ne']
      _ ≤ ((k - 1 : ℕ) : ℝ) := hhalf_le
      _ ≤ (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) : ℝ) := by
          exact_mod_cast hram

-- Source correspondence: `\label{thm:main}` (`main.tex:306-309`)
/-- Main theorem (`thm:main`, `main.tex:306-309`): for all `r ≥ 2` and `k ≥ 200 log r`,
the `r`-colour size Ramsey number of `P_k` satisfies `r̂_r(P_k) = Θ((r^2 log r) k)`. -/
theorem theorem_main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
      c * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) ≤
          (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) : ℝ) ∧
        (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) : ℝ) ≤
          C * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) := by
  obtain ⟨c, hc, hlo⟩ := sizeRamseyNumber_pathGraph_lower
  obtain ⟨C, hC, hhi⟩ := sizeRamseyNumber_pathGraph_upper
  refine ⟨c, C, hc, hC, fun r hr k hk ↦ ⟨hlo r hr k hk, hhi r hr k ?_⟩⟩
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  linarith

/-- Non-vacuity witness for `theorem_main`: concrete parameters `r = 2`, `k = 139` satisfy all
standing hypotheses of `theorem_main` and yield a non-trivial size Ramsey bound. -/
theorem theorem_main_nonvacuity :
    (2 : ℕ) ≤ 2 ∧ 200 * Real.log ((2 : ℕ) : ℝ) ≤ ((139 : ℕ) : ℝ) ∧
      138 ≤ SimpleGraph.sizeRamseyNumber (fun _ : Fin 2 ↦ SimpleGraph.pathGraph 139) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · set a0 : ℝ := 51339 / 51200
    have h0 : (1.0027148 : ℝ) ≤ a0 := by dsimp [a0]; norm_num
    have h1 : (1.0054369 : ℝ) ≤ a0 ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h0 2)
    have h2 : (1.0109033 : ℝ) ≤ (a0 ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
    have h3 : (1.0219254 : ℝ) ≤ ((a0 ^ 2) ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 2)
    have h4 : (1.0443315 : ℝ) ≤ (((a0 ^ 2) ^ 2) ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h3 2)
    have h5 : (1.0906282 : ℝ) ≤ ((((a0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 2)
    have h6 : (1.1894698 : ℝ) ≤ (((((a0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 2)
    have h7 : (1.4148384 : ℝ) ≤ ((((((a0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h6 2)
    have h8 : (2 : ℝ) ≤ (((((((a0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h7 2)
    have hpow2 : (2 : ℝ) ≤ a0 ^ (256 : ℕ) := h8.trans_eq (by ring)
    have hstep : a0 ≤ Real.exp (139 / 51200) := by
      simpa [a0, show (139 / 51200 + 1 : ℝ) = 51339 / 51200 by norm_num] using
        Real.add_one_le_exp (139 / 51200 : ℝ)
    have hpow : a0 ^ (256 : ℕ) ≤ Real.exp (139 / 200) := by
      calc a0 ^ (256 : ℕ)
          ≤ (Real.exp (139 / 51200)) ^ (256 : ℕ) :=
            pow_le_pow_left₀ (by dsimp [a0]; norm_num) hstep 256
        _ = Real.exp ((256 : ℕ) * (139 / 51200 : ℝ)) := (Real.exp_nat_mul _ 256).symm
        _ = Real.exp (139 / 200) := by norm_num
    have hlog2 : Real.log 2 ≤ 139 / 200 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (hpow2.trans hpow)
    norm_num; linarith
  · exact sizeRamseyNumber_pathGraph_ge_sub_one (r := 2) (k := 139) (by decide) (by decide)

end

end Papers.arxiv_2511_16656
