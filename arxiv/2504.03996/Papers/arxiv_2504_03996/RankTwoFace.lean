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

public import Papers.arxiv_2504_03996.PatakiAndCP

import Mathlib.Algebra.Order.Star.Real

/-!
# Rank-Two Faces and Extreme-Point Dichotomy for QSMB SDP

This module formalizes Section 6.1 (`\label{lem:rank2cp}`, lines
2080–2305) and Proposition `\label{pro:rank2}` (lines 637–642) of Burer, Natarajan, and
Willemsen (`arXiv:2504.03996v3`):

- `Papers.arxiv_2504_03996.rank_two_mem_cpBoxCone`: If `(x, X)` is
  SDP-feasible with `borderedRank x X = 2` and `X ≥ x xᵀ`, then
  `borderedMatrix x X ∈ cpBoxCone n`.
- `Papers.arxiv_2504_03996.exists_rankTwo_or_rankThree_of_not_ge`: If
  `(x, X)` is SDP-feasible with `borderedRank x X = 2` and `¬ (X ≥ x xᵀ)` under a symmetric
  submodular matrix `Q`, there exists a feasible `(x', X')` with no worse objective value that
  preserves active RLT constraints and either has `borderedRank x' X' = 3` with strictly more
  active RLT constraints or has `borderedRank x' X' = 2` with `X' ≥ x' (x')ᵀ`.
- `Papers.arxiv_2504_03996.isCompact_optFace`, `Papers.arxiv_2504_03996.convex_optFace`,
  `Papers.arxiv_2504_03996.isExtreme_optFace`: Geometric properties of `optFace Q c κ`.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_or_properFace_rank_ge_three`:
  Every rank-2 optimal SDP solution either certifies SDP tightness or yields a nonempty compact
  convex proper face `F ⊂ optFace Q c κ` whose extreme points all have bordered rank at least `3`.

Every result is proved `sorry`-free under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section RankOneHelpers

private lemma exists_vecMulVec_eq_of_posSemidef_rank_one {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) (hrank : Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 1) :
    ∃ s : Fin n → ℝ, Y = Matrix.vecMulVec s s := by
  obtain ⟨U, hUU, _, _, _⟩ := exists_psd_rank_factor hY
  let p₀ : Fin (Module.finrank ℝ (LinearMap.range Y.mulVecLin)) := ⟨0, by omega⟩
  refine ⟨fun i ↦ U i p₀, ?_⟩
  ext i j
  rw [← hUU, Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_)
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ p₀)))
  exact False.elim (hp (Fin.ext (by have := p.2; have := p₀.2; omega)))

private lemma vecMulVec_posSemidef {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun z ↦ ?_⟩
  have hq : star z ⬝ᵥ (Matrix.vecMulVec v v *ᵥ z) = (v ⬝ᵥ z) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hq]
  exact sq_nonneg _

private lemma homogUnitBoxCone_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {y : Unit ⊕ Fin n → ℝ}
    (hy : y ∈ homogUnitBoxCone n) :
    c • y ∈ homogUnitBoxCone n := by
  rw [mem_homogUnitBoxCone_iff] at hy ⊢
  refine ⟨mul_nonneg hc hy.1, fun i ↦ ?_⟩
  exact ⟨mul_nonneg hc (hy.2 i).1, mul_le_mul_of_nonneg_left (hy.2 i).2 hc⟩

private lemma vecMulVec_smul {α : Type*} (c : ℝ) (y : α → ℝ) :
    Matrix.vecMulVec (c • y) (c • y) = (c ^ 2) • Matrix.vecMulVec y y := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma vecMulVec_mulVec {n : ℕ} (v u : Fin n → ℝ) :
    Matrix.vecMulVec v v *ᵥ u = (v ⬝ᵥ u) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rank_convexComb_vecMulVec_abs {n : ℕ} {w : Fin n → ℝ}
    (hp : ∃ p, 0 < w p) (hm : ∃ m, w m < 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Module.finrank ℝ (LinearMap.range
      ((1 - t) • Matrix.vecMulVec w w +
        t • Matrix.vecMulVec (fun i ↦ |w i|) (fun i ↦ |w i|)).mulVecLin) = 2 := by
  let wAbs : Fin n → ℝ := fun i ↦ |w i|
  let M : Matrix (Fin n) (Fin n) ℝ :=
    (1 - t) • Matrix.vecMulVec w w + t • Matrix.vecMulVec wAbs wAbs
  let wPos : Fin n → ℝ := fun i ↦ max (w i) 0
  let wNeg : Fin n → ℝ := fun i ↦ max (-w i) 0
  obtain ⟨p, hp_pos⟩ := hp
  obtain ⟨m, hm_neg⟩ := hm
  have hwPos_sq : 0 < wPos ⬝ᵥ wPos := by
    have hp' : 0 < wPos p := by simp [wPos, hp_pos]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (wPos i))
      ⟨p, Finset.mem_univ p, mul_pos hp' hp'⟩
  have hwNeg_sq : 0 < wNeg ⬝ᵥ wNeg := by
    have hm' : 0 < wNeg m := by simp [wNeg, hm_neg]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (wNeg i))
      ⟨m, Finset.mem_univ m, mul_pos hm' hm'⟩
  have hdot_w_pos : w ⬝ᵥ wPos = wPos ⬝ᵥ wPos := by
    simp only [dotProduct, wPos]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hi | hi
    · simp [max_eq_right hi]
    · simp [max_eq_left hi]
  have hdot_abs_pos : wAbs ⬝ᵥ wPos = wPos ⬝ᵥ wPos := by
    simp only [dotProduct, wAbs, wPos]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hi | hi
    · simp [max_eq_right hi]
    · simp [max_eq_left hi, abs_of_nonneg hi]
  have hdot_w_neg : w ⬝ᵥ wNeg = -(wNeg ⬝ᵥ wNeg) := by
    simp only [dotProduct, wNeg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hi | hi
    · simp [max_eq_left (neg_nonneg.mpr hi)]
    · simp [max_eq_right (neg_nonpos.mpr hi)]
  have hdot_abs_neg : wAbs ⬝ᵥ wNeg = wNeg ⬝ᵥ wNeg := by
    simp only [dotProduct, wAbs, wNeg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (w i) 0 with hi | hi
    · simp [max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi]
    · simp [max_eq_right (neg_nonpos.mpr hi)]
  have hM_mul : ∀ u : Fin n → ℝ,
      M *ᵥ u = ((1 - t) * (w ⬝ᵥ u)) • w + (t * (wAbs ⬝ᵥ u)) • wAbs := by
    intro u
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul]
  have hrange_eq : LinearMap.range M.mulVecLin = Submodule.span ℝ (Set.range ![w, wAbs]) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [Matrix.mulVecLin_apply, hM_mul u]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      let u₁ : Fin n → ℝ := (1 / (wPos ⬝ᵥ wPos)) • wPos
      let u₂ : Fin n → ℝ := (1 / (wNeg ⬝ᵥ wNeg)) • wNeg
      have hu₁ : M *ᵥ u₁ = (1 - t) • w + t • wAbs := by
        rw [hM_mul u₁]
        simp only [u₁, dotProduct_smul, smul_eq_mul, hdot_w_pos, hdot_abs_pos]
        rw [one_div, inv_mul_cancel₀ hwPos_sq.ne', mul_one, mul_one]
      have hu₂ : M *ᵥ u₂ = -(1 - t) • w + t • wAbs := by
        rw [hM_mul u₂]
        simp only [u₂, dotProduct_smul, smul_eq_mul, hdot_w_neg, hdot_abs_neg]
        have h1 : (1 / (wNeg ⬝ᵥ wNeg)) * -(wNeg ⬝ᵥ wNeg) = -1 := by
          field_simp [hwNeg_sq.ne']
        have h2 : (1 / (wNeg ⬝ᵥ wNeg)) * (wNeg ⬝ᵥ wNeg) = 1 := by
          field_simp [hwNeg_sq.ne']
        rw [h1, h2, mul_neg_one, mul_one, neg_smul]
      rintro _ ⟨idx, rfl⟩
      fin_cases idx
      · refine ⟨(1 / (2 * (1 - t))) • (u₁ - u₂), ?_⟩
        change M *ᵥ ((1 / (2 * (1 - t))) • (u₁ - u₂)) = w
        simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, hu₁, hu₂]
        have ht_ne : 2 * (1 - t) ≠ 0 := by linarith
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [ht_ne]
        ring
      · refine ⟨(1 / (2 * t)) • (u₁ + u₂), ?_⟩
        change M *ᵥ ((1 / (2 * t)) • (u₁ + u₂)) = wAbs
        simp only [Matrix.mulVec_smul, Matrix.mulVec_add, hu₁, hu₂]
        have ht_ne : 2 * t ≠ 0 := by linarith
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [ht_ne]
        ring
  have hlin : LinearIndependent ℝ ![w, wAbs] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • w + g 1 • wAbs = 0 := by simpa [Fin.sum_univ_two] using hg
    have hp0 : (g 0 + g 1) * w p = 0 := by
      have hp_eq := congrFun h0 p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, wAbs,
        abs_of_pos hp_pos] at hp_eq
      linarith
    have hm0 : (g 0 - g 1) * w m = 0 := by
      have hm_eq := congrFun h0 m
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, wAbs,
        abs_of_neg hm_neg] at hm_eq
      linarith
    have hsum0 : g 0 + g 1 = 0 := (mul_eq_zero.mp hp0).resolve_right hp_pos.ne'
    have hdiff0 : g 0 - g 1 = 0 := (mul_eq_zero.mp hm0).resolve_right hm_neg.ne
    intro idx
    fin_cases idx
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
  rw [hrange_eq, finrank_span_eq_card hlin, Fintype.card_fin]

private lemma rank_vecMulVec_abs {n : ℕ} {w : Fin n → ℝ} (hp : ∃ p, 0 < w p) :
    Module.finrank ℝ (LinearMap.range
      (Matrix.vecMulVec (fun i ↦ |w i|) (fun i ↦ |w i|)).mulVecLin) = 1 := by
  let wAbs : Fin n → ℝ := fun i ↦ |w i|
  obtain ⟨p, hp_pos⟩ := hp
  have hwAbs_sq : 0 < wAbs ⬝ᵥ wAbs := by
    have hp' : 0 < wAbs p := abs_pos.mpr hp_pos.ne'
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (wAbs i))
      ⟨p, Finset.mem_univ p, mul_pos hp' hp'⟩
  have hwAbs_ne : wAbs ≠ 0 := fun h0 ↦ by
    have := congrFun h0 p
    simp [wAbs, hp_pos.ne'] at this
  have hrange_eq : LinearMap.range (Matrix.vecMulVec wAbs wAbs).mulVecLin =
      Submodule.span ℝ ({wAbs} : Set (Fin n → ℝ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [Matrix.mulVecLin_apply, vecMulVec_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(1 / (wAbs ⬝ᵥ wAbs)) • wAbs, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, vecMulVec_mulVec, smul_smul]
      rw [one_div, inv_mul_cancel₀ hwAbs_sq.ne', one_smul]
  rw [hrange_eq, finrank_span_singleton hwAbs_ne]

end RankOneHelpers

section RankTwoCP

/-- **Lemma `\label{lem:rank2cp}` (`main1.tex:2087–2090`)**: If `(x, X)` is SDP-feasible with
`borderedRank x X = 2` and `X ≥ x xᵀ`, then `borderedMatrix x X ∈ cpBoxCone n`. -/
theorem rank_two_mem_cpBoxCone {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible n) (hrank : borderedRank x X = 2)
    (hge : ∀ i j, x i * x j ≤ X i j) :
    borderedMatrix x X ∈ cpBoxCone n := by
  have hY_psd : (X - Matrix.vecMulVec x x).PosSemidef :=
    borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hfeas.2
  have hr_eq := borderedRank_eq_one_add_finrank_range hfeas.2
  rw [hrank] at hr_eq
  dsimp only at hr_eq
  have hr1 : Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin) = 1 := by
    omega
  obtain ⟨s, hs⟩ := exists_vecMulVec_eq_of_posSemidef_rank_one hY_psd hr1
  let w : Fin n → ℝ := fun i ↦ |s i|
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ abs_nonneg (s i)
  have hX_eq : ∀ i j, X i j = x i * x j + w i * w j := by
    intro i j
    have hY_ij : (X - Matrix.vecMulVec x x) i j = s i * s j := by
      have h := congrFun (congrFun hs i) j
      simpa [Matrix.vecMulVec_apply] using h
    have hnn : 0 ≤ s i * s j := by
      rw [← hY_ij]
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg]
      exact hge i j
    have hw_ij : w i * w j = s i * s j := by
      dsimp [w]
      rw [← abs_mul, abs_of_nonneg hnn]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at hY_ij
    linarith
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hfeas.2.isHermitian
  have hx_box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas)
  have h_decomp_cp : ∀ {α β : ℝ}, α ^ 2 + β ^ 2 = 1 →
      let y₁ : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ α) (fun i ↦ α * x i - β * w i)
      let y₂ : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ β) (fun i ↦ β * x i + α * w i)
      y₁ ∈ homogUnitBoxCone n → y₂ ∈ homogUnitBoxCone n →
      borderedMatrix x X ∈ cpBoxCone n := by
    intro α β hsq y₁ y₂ hy₁ hy₂
    have hmat : borderedMatrix x X = Matrix.vecMulVec y₁ y₁ + Matrix.vecMulVec y₂ y₂ := by
      ext a b
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · simp only [borderedMatrix_apply₁₁, Matrix.add_apply, Matrix.vecMulVec_apply, y₁, y₂,
          Sum.elim_inl]
        nlinarith
      · simp only [borderedMatrix_apply₁₂, Matrix.add_apply, Matrix.vecMulVec_apply, y₁, y₂,
          Sum.elim_inl, Sum.elim_inr]
        calc x j = (α ^ 2 + β ^ 2) * x j := by rw [hsq, one_mul]
          _ = α * (α * x j - β * w j) + β * (β * x j + α * w j) := by ring
      · simp only [borderedMatrix_apply₂₁, Matrix.add_apply, Matrix.vecMulVec_apply, y₁, y₂,
          Sum.elim_inl, Sum.elim_inr]
        calc x i = (α ^ 2 + β ^ 2) * x i := by rw [hsq, one_mul]
          _ = (α * x i - β * w i) * α + (β * x i + α * w i) * β := by ring
      · simp only [borderedMatrix_apply₂₂, Matrix.add_apply, Matrix.vecMulVec_apply, y₁, y₂,
          Sum.elim_inr]
        rw [hX_eq i j]
        calc x i * x j + w i * w j
            = (α ^ 2 + β ^ 2) * (x i * x j + w i * w j) := by rw [hsq, one_mul]
          _ = (α * x i - β * w i) * (α * x j - β * w j) +
                (β * x i + α * w i) * (β * x j + α * w j) := by ring
    let z₁ : Unit ⊕ Fin n → ℝ := Real.sqrt 2 • y₁
    let z₂ : Unit ⊕ Fin n → ℝ := Real.sqrt 2 • y₂
    have hz₁ : z₁ ∈ homogUnitBoxCone n := homogUnitBoxCone_smul (Real.sqrt_nonneg 2) hy₁
    have hz₂ : z₂ ∈ homogUnitBoxCone n := homogUnitBoxCone_smul (Real.sqrt_nonneg 2) hy₂
    have hcomb : borderedMatrix x X =
        (1 / 2 : ℝ) • Matrix.vecMulVec z₁ z₁ + (1 / 2 : ℝ) • Matrix.vecMulVec z₂ z₂ := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hmat]
      simp only [z₁, z₂, vecMulVec_smul, smul_smul, hsq2]
      norm_num
    rw [hcomb]
    exact convex_cpBoxCone n (vecMulVec_mem_cpBoxCone hz₁) (vecMulVec_mem_cpBoxCone hz₂)
      (by norm_num) (by norm_num) (by norm_num)
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < w i
  by_cases hS : S.Nonempty
  · have hS_bounds : ∀ i ∈ S, 0 < w i ∧ 0 < x i ∧ x i < 1 := by
      intro i hi
      have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
      have hXii : X i i = x i * x i + w i * w i := hX_eq i i
      have hrlt_ii : X i i ≤ x i := hfeas.1 i i
      have hxi0 : 0 < x i := by
        by_contra hle
        have hxi_eq : x i = 0 := le_antisymm (not_lt.mp hle) (hx_box i).1
        rw [hxi_eq, zero_mul, zero_add] at hXii
        rw [hxi_eq] at hrlt_ii
        nlinarith [mul_self_pos.mpr hwi.ne']
      have hxi1 : x i < 1 := by
        by_contra hle
        have hxi_eq : x i = 1 := le_antisymm (hx_box i).2 (not_lt.mp hle)
        rw [hxi_eq, one_mul] at hXii
        rw [hxi_eq] at hrlt_ii
        nlinarith [mul_self_pos.mpr hwi.ne']
      exact ⟨hwi, hxi0, hxi1⟩
    let L : ℝ := S.sup' hS fun i ↦ w i / (1 - x i)
    let U : ℝ := S.inf' hS fun j ↦ x j / w j
    have hL_pos : 0 < L := by
      obtain ⟨i₀, hi₀⟩ := hS
      have hb := hS_bounds i₀ hi₀
      exact lt_of_lt_of_le (div_pos hb.1 (sub_pos.mpr hb.2.2))
        (Finset.le_sup' (fun i ↦ w i / (1 - x i)) hi₀)
    have hL_le_U : L ≤ U := by
      refine Finset.sup'_le hS _ fun i hi ↦ Finset.le_inf' hS _ fun j hj ↦ ?_
      have hbi := hS_bounds i hi
      have hbj := hS_bounds j hj
      rw [div_le_div_iff₀ (sub_pos.mpr hbi.2.2) hbj.1]
      have hX_le : X i j ≤ x j := by
        rw [← hX_symm.apply i j]
        exact hfeas.1 j i
      have hwi_wj : w i * w j = X i j - x i * x j := by linarith [hX_eq i j]
      nlinarith
    let t : ℝ := L
    have ht_pos : 0 < t := hL_pos
    have hden_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    let α : ℝ := 1 / Real.sqrt (1 + t ^ 2)
    let β : ℝ := t / Real.sqrt (1 + t ^ 2)
    have hα_pos : 0 < α := div_pos zero_lt_one hden_pos
    have hβ_pos : 0 < β := div_pos ht_pos hden_pos
    have hsq : α ^ 2 + β ^ 2 = 1 := by
      have hsqrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      dsimp [α, β]
      field_simp [hden_pos.ne']
      linarith
    have hy₁ : Sum.elim (fun _ ↦ α) (fun i ↦ α * x i - β * w i) ∈ homogUnitBoxCone n := by
      rw [mem_homogUnitBoxCone_iff]
      refine ⟨hα_pos.le, fun i ↦ ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine ⟨?_, ?_⟩
      · by_cases hi : i ∈ S
        · have hbi := hS_bounds i hi
          have ht_le : t ≤ x i / w i := le_trans hL_le_U (Finset.inf'_le (fun j ↦ x j / w j) hi)
          have htw : t * w i ≤ x i := (le_div_iff₀ hbi.1).mp ht_le
          have hβw : β * w i = α * (t * w i) := by dsimp [α, β]; ring
          rw [hβw]
          nlinarith
        · have hwi0 : w i = 0 := by
            have hnot : ¬ 0 < w i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            exact le_antisymm (not_lt.mp hnot) (hw_nn i)
          rw [hwi0, mul_zero, sub_zero]
          exact mul_nonneg hα_pos.le (hx_box i).1
      · have h1 : α * x i ≤ α := by
          calc α * x i ≤ α * 1 := mul_le_mul_of_nonneg_left (hx_box i).2 hα_pos.le
            _ = α := mul_one α
        linarith [mul_nonneg hβ_pos.le (hw_nn i)]
    have hy₂ : Sum.elim (fun _ ↦ β) (fun i ↦ β * x i + α * w i) ∈ homogUnitBoxCone n := by
      rw [mem_homogUnitBoxCone_iff]
      refine ⟨hβ_pos.le, fun i ↦ ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine ⟨add_nonneg (mul_nonneg hβ_pos.le (hx_box i).1) (mul_nonneg hα_pos.le (hw_nn i)), ?_⟩
      by_cases hi : i ∈ S
      · have hbi := hS_bounds i hi
        have h_le_t : w i / (1 - x i) ≤ t := Finset.le_sup' (fun k ↦ w k / (1 - x k)) hi
        have hw_le : w i ≤ t * (1 - x i) := (div_le_iff₀ (sub_pos.mpr hbi.2.2)).mp h_le_t
        have hαw : α * w i ≤ α * (t * (1 - x i)) := mul_le_mul_of_nonneg_left hw_le hα_pos.le
        have hβ_eq : α * t = β := by dsimp [α, β]; ring
        nlinarith
      · have hwi0 : w i = 0 := by
          have hnot : ¬ 0 < w i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact le_antisymm (not_lt.mp hnot) (hw_nn i)
        rw [hwi0, mul_zero, add_zero]
        calc β * x i ≤ β * 1 := mul_le_mul_of_nonneg_left (hx_box i).2 hβ_pos.le
          _ = β := mul_one β
    exact h_decomp_cp hsq hy₁ hy₂
  · have hw0 : ∀ i, w i = 0 := fun i ↦ by
      have hnot : ¬ 0 < w i := fun h ↦ hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
      exact le_antisymm (not_lt.mp hnot) (hw_nn i)
    let r : ℝ := Real.sqrt 2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    let α : ℝ := 1 / r
    have hα_pos : 0 < α := div_pos zero_lt_one hr_pos
    have hsq : α ^ 2 + α ^ 2 = 1 := by
      have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp [α]
      field_simp [hr_pos.ne']
      linarith
    have hy₁ : Sum.elim (fun _ ↦ α) (fun i ↦ α * x i - α * w i) ∈ homogUnitBoxCone n := by
      rw [mem_homogUnitBoxCone_iff]
      refine ⟨hα_pos.le, fun i ↦ ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, hw0 i, mul_zero, sub_zero]
      exact ⟨mul_nonneg hα_pos.le (hx_box i).1,
        by calc α * x i ≤ α * 1 := mul_le_mul_of_nonneg_left (hx_box i).2 hα_pos.le
             _ = α := mul_one α⟩
    have hy₂ : Sum.elim (fun _ ↦ α) (fun i ↦ α * x i + α * w i) ∈ homogUnitBoxCone n := by
      rw [mem_homogUnitBoxCone_iff]
      refine ⟨hα_pos.le, fun i ↦ ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, hw0 i, mul_zero, add_zero]
      exact ⟨mul_nonneg hα_pos.le (hx_box i).1,
        by calc α * x i ≤ α * 1 := mul_le_mul_of_nonneg_left (hx_box i).2 hα_pos.le
             _ = α := mul_one α⟩
    exact h_decomp_cp hsq hy₁ hy₂

end RankTwoCP

section RankTwoNotOpt

/-- **Lemma `\label{lem:rank2notopt}` (`main1.tex:2162–2174`)**: If `(x, X)` is SDP-feasible
with `borderedRank x X = 2` and `¬ ∀ i j, x i * x j ≤ X i j`, then under a symmetric submodular
matrix `Q`, there exists a feasible `(x', X')` with no worse objective value that preserves
active RLT inequalities and either has `borderedRank x' X' = 3` with strictly more active RLT
inequalities or has `borderedRank x' X' = 2` with `∀ i j, x' i * x' j ≤ X' i j`. -/
theorem exists_rankTwo_or_rankThree_of_not_ge {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible n) (hrank : borderedRank x X = 2)
    (hnot : ¬ ∀ i j, x i * x j ≤ X i j) :
    ∃ (x' : Fin n → ℝ) (X' : Matrix (Fin n) (Fin n) ℝ),
      (x', X') ∈ qsmbSDPFeasible n ∧
      sdpObj Q c κ (x', X') ≤ sdpObj Q c κ (x, X) ∧
      activeRLTSet x (X - Matrix.vecMulVec x x) ⊆
        activeRLTSet x' (X' - Matrix.vecMulVec x' x') ∧
      ((borderedRank x' X' = 3 ∧ activeRLTCount x X < activeRLTCount x' X') ∨
       (borderedRank x' X' = 2 ∧ ∀ i j, x' i * x' j ≤ X' i j)) := by
  have hY_psd : (X - Matrix.vecMulVec x x).PosSemidef :=
    borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hfeas.2
  have hr_eq := borderedRank_eq_one_add_finrank_range hfeas.2
  rw [hrank] at hr_eq
  dsimp only at hr_eq
  have hr1 : Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin) = 1 := by
    omega
  obtain ⟨w, hw⟩ := exists_vecMulVec_eq_of_posSemidef_rank_one hY_psd hr1
  have hX_eq : ∀ i j, X i j = x i * x j + w i * w j := by
    intro i j
    have h := congrFun (congrFun hw i) j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h
    linarith
  push Not at hnot
  obtain ⟨i₀, j₀, hij₀⟩ := hnot
  have hw_neg0 : w i₀ * w j₀ < 0 := by linarith [hX_eq i₀ j₀]
  have hp_hm : (∃ p, 0 < w p) ∧ (∃ m, w m < 0) := by
    rcases mul_neg_iff.mp hw_neg0 with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨⟨i₀, hi⟩, ⟨j₀, hj⟩⟩
    · exact ⟨⟨j₀, hj⟩, ⟨i₀, hi⟩⟩
  let wAbs : Fin n → ℝ := fun i ↦ |w i|
  let Δ : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec wAbs wAbs - Matrix.vecMulVec w w
  have hΔ_entry : ∀ i j, Δ i j = |w i| * |w j| - w i * w j := fun i j ↦ by
    simp [Δ, Matrix.vecMulVec_apply, wAbs]
  have hΔ_nn : ∀ i j, 0 ≤ Δ i j := fun i j ↦ by
    rw [hΔ_entry i j, ← abs_mul, sub_nonneg]
    exact le_abs_self _
  have hΔ_diag : ∀ i, Δ i i = 0 := fun i ↦ by
    rw [hΔ_entry i i, abs_mul_abs_self, sub_self]
  have hΔ_pos_iff : ∀ i j, 0 < Δ i j ↔ w i * w j < 0 := by
    intro i j
    rw [hΔ_entry i j, ← abs_mul]
    rcases lt_or_ge (w i * w j) 0 with hlt | hge
    · rw [abs_of_neg hlt]
      constructor <;> intro <;> linarith
    · rw [abs_of_nonneg hge, sub_self]
      constructor
      · intro h; linarith
      · intro h; linarith
  have hx_box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas)
  have hΔ_rlt_lt : ∀ i j, 0 < Δ i j → X i j < x i := by
    intro i j hpos
    have hwn := (hΔ_pos_iff i j).mp hpos
    have hxi_xj : x i * x j ≤ x i := by
      calc x i * x j ≤ x i * 1 := mul_le_mul_of_nonneg_left (hx_box j).2 (hx_box i).1
        _ = x i := mul_one (x i)
    linarith [hX_eq i j]
  let SΔ : Finset (Fin n × Fin n) := Finset.univ.filter fun ij ↦ 0 < Δ ij.1 ij.2
  have hSΔ : SΔ.Nonempty :=
    ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hΔ_pos_iff i₀ j₀).mpr hw_neg0⟩⟩
  let t0 : ℝ := SΔ.inf' hSΔ fun ij ↦ (x ij.1 - X ij.1 ij.2) / Δ ij.1 ij.2
  have ht0_pos : 0 < t0 := by
    rw [Finset.lt_inf'_iff]
    intro ij hij
    have hpos : 0 < Δ ij.1 ij.2 := (Finset.mem_filter.mp hij).2
    exact div_pos (sub_pos.mpr (hΔ_rlt_lt ij.1 ij.2 hpos)) hpos
  let tstar : ℝ := min 1 t0
  have htstar_pos : 0 < tstar := lt_min zero_lt_one ht0_pos
  have htstar_le1 : tstar ≤ 1 := min_le_left 1 t0
  let X' : Matrix (Fin n) (Fin n) ℝ := X + tstar • Δ
  have hY'_eq : X' - Matrix.vecMulVec x x =
      (1 - tstar) • Matrix.vecMulVec w w + tstar • Matrix.vecMulVec wAbs wAbs := by
    ext i j
    simp only [X', Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, wAbs, smul_eq_mul, hX_eq i j]
    ring
  have hX'_psd : (borderedMatrix x X').PosSemidef := by
    rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, hY'_eq]
    exact ((vecMulVec_posSemidef w).smul (sub_nonneg.mpr htstar_le1)).add
      ((vecMulVec_posSemidef wAbs).smul htstar_pos.le)
  have hX'_rlt : RLTUpperBound x X' := by
    intro i j
    simp only [X', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hpos : 0 < Δ i j
    · have hij : (i, j) ∈ SΔ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have ht_le : tstar ≤ (x i - X i j) / Δ i j :=
        le_trans (min_le_right 1 t0) (Finset.inf'_le _ hij)
      have hmul : tstar * Δ i j ≤ x i - X i j := (le_div_iff₀ hpos).mp ht_le
      linarith
    · have hΔ0 : Δ i j = 0 := le_antisymm (not_lt.mp hpos) (hΔ_nn i j)
      rw [hΔ0, mul_zero, add_zero]
      exact hfeas.1 i j
  have hX'_feas : (x, X') ∈ qsmbSDPFeasible n := ⟨hX'_rlt, hX'_psd⟩
  have hobj_le : sdpObj Q c κ (x, X') ≤ sdpObj Q c κ (x, X) := by
    have hdiff : sdpObj Q c κ (x, X') - sdpObj Q c κ (x, X) = tstar * frobInner Q Δ := by
      simp only [sdpObj_mk, frobInner_eq_sum, X', Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hsum : (∑ i, ∑ j, Q i j * (X i j + tstar * Δ i j)) -
          (∑ i, ∑ j, Q i j * X i j) = tstar * ∑ i, ∑ j, Q i j * Δ i j := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hfrob : frobInner Q Δ ≤ 0 := by
      rw [frobInner_symm_left hQ Δ]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hΔ_diag i, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hsub i j hij) (hΔ_nn j i)
    have hmul := mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hfrob
    linarith
  have hact_sub : activeRLTSet x (X - Matrix.vecMulVec x x) ⊆
      activeRLTSet x (X' - Matrix.vecMulVec x x) := by
    intro ij hij
    rw [mem_activeRLTSet_sub_iff] at hij ⊢
    have hnot_pos : ¬ 0 < Δ ij.1 ij.2 := fun hpos ↦ by
      linarith [hΔ_rlt_lt ij.1 ij.2 hpos]
    have hΔ0 : Δ ij.1 ij.2 = 0 := le_antisymm (not_lt.mp hnot_pos) (hΔ_nn ij.1 ij.2)
    simp only [X', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hΔ0, mul_zero, add_zero]
    exact hij
  refine ⟨x, X', hX'_feas, hobj_le, hact_sub, ?_⟩
  by_cases ht1 : tstar < 1
  · left
    have hrank3 : borderedRank x X' = 3 := by
      rw [borderedRank_eq_one_add_finrank_range hX'_psd, hY'_eq]
      rw [rank_convexComb_vecMulVec_abs hp_hm.1 hp_hm.2 htstar_pos ht1]
    have htstar_eq : tstar = t0 := min_eq_right (le_of_lt (by simpa [tstar] using ht1))
    obtain ⟨ab, hab_mem, hab_eq⟩ :=
      Finset.exists_mem_eq_inf' hSΔ (fun ij ↦ (x ij.1 - X ij.1 ij.2) / Δ ij.1 ij.2)
    have hΔ_ab_pos : 0 < Δ ab.1 ab.2 := (Finset.mem_filter.mp hab_mem).2
    have hab_act' : ab ∈ activeRLTSet x (X' - Matrix.vecMulVec x x) := by
      rw [mem_activeRLTSet_sub_iff]
      have ht_val : tstar = (x ab.1 - X ab.1 ab.2) / Δ ab.1 ab.2 := htstar_eq.trans hab_eq
      simp only [X', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ht_val]
      field_simp [hΔ_ab_pos.ne']
      ring
    have hab_not_act : ab ∉ activeRLTSet x (X - Matrix.vecMulVec x x) := by
      rw [mem_activeRLTSet_sub_iff]
      exact ne_of_lt (hΔ_rlt_lt ab.1 ab.2 hΔ_ab_pos)
    have hssub : activeRLTSet x (X - Matrix.vecMulVec x x) ⊂
        activeRLTSet x (X' - Matrix.vecMulVec x x) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hact_sub, fun heq ↦ hab_not_act (heq ▸ hab_act')⟩
    refine ⟨hrank3, ?_⟩
    rw [activeRLTCount_def, activeRLTCount_def]
    exact Finset.card_lt_card hssub
  · right
    have ht1_eq : tstar = 1 := le_antisymm htstar_le1 (not_lt.mp ht1)
    have hY'1 : X' - Matrix.vecMulVec x x = Matrix.vecMulVec wAbs wAbs := by
      rw [hY'_eq, ht1_eq, sub_self, zero_smul, zero_add, one_smul]
    have hrank2 : borderedRank x X' = 2 := by
      rw [borderedRank_eq_one_add_finrank_range hX'_psd, hY'1]
      rw [rank_vecMulVec_abs hp_hm.1]
    have hge' : ∀ i j, x i * x j ≤ X' i j := fun i j ↦ by
      have h := congrFun (congrFun hY'1 i) j
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, wAbs] at h
      have hnn : 0 ≤ |w i| * |w j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    exact ⟨hrank2, hge'⟩

end RankTwoNotOpt

section OptFaceGeometry

private lemma sdpObj_add_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ)
    {a b : ℝ} (hab : a + b = 1) (p q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    sdpObj Q c κ (a • p + b • q) = a * sdpObj Q c κ p + b * sdpObj Q c κ q := by
  simp only [sdpObj_def, frobInner_eq_sum, dotProduct, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, Q i j * (a * p.2 i j + b * q.2 i j)) =
      a * (∑ i : Fin n, ∑ j : Fin n, Q i j * p.2 i j) +
      b * (∑ i : Fin n, ∑ j : Fin n, Q i j * q.2 i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin n, c i * (a * p.1 i + b * q.1 i)) =
      a * (∑ i : Fin n, c i * p.1 i) + b * (∑ i : Fin n, c i * q.1 i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  have hk : κ = a * κ + b * κ := by
    calc κ = (a + b) * κ := by rw [hab, one_mul]
      _ = a * κ + b * κ := by ring
  linarith

/-- Convexity of the SDP feasible set `qsmbSDPFeasible n`. -/
theorem convex_qsmbSDPFeasible (n : ℕ) : Convex ℝ (qsmbSDPFeasible n) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp.1 i j) ha)
      (mul_le_mul_of_nonneg_left (hq.1 i j) hb)
  · have hbord : borderedMatrix (a • p + b • q).1 (a • p + b • q).2 =
        a • borderedMatrix p.1 p.2 + b • borderedMatrix q.1 q.2 := by
      ext u v
      rcases u with ⟨⟩ | i <;> rcases v with ⟨⟩ | j
      · simp [hab]
      · simp
      · simp
      · simp
    rw [hbord]
    exact (hp.2.smul ha).add (hq.2.smul hb)

/-- Compactness of the SDP optimal face `optFace Q c κ`. -/
theorem isCompact_optFace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    IsCompact (optFace Q c κ) :=
  (isCompact_qsmbSDPFeasible n).inter_right
    (isClosed_le (continuous_sdpObj Q c κ) continuous_const)

/-- Convexity of the SDP optimal face `optFace Q c κ`. -/
theorem convex_optFace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    Convex ℝ (optFace Q c κ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_qsmbSDPFeasible n hp.1 hq.1 ha hb hab, ?_⟩
  rw [sdpObj_add_smul Q c κ hab]
  calc a * sdpObj Q c κ p + b * sdpObj Q c κ q
      ≤ a * qsmbSDPOptVal Q c κ + b * qsmbSDPOptVal Q c κ :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
    _ = qsmbSDPOptVal Q c κ := by
        calc a * qsmbSDPOptVal Q c κ + b * qsmbSDPOptVal Q c κ
            = (a + b) * qsmbSDPOptVal Q c κ := by ring
          _ = qsmbSDPOptVal Q c κ := by rw [hab, one_mul]

/-- The optimal face `optFace Q c κ` is an extreme subset (face) of `qsmbSDPFeasible n`. -/
theorem isExtreme_optFace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    IsExtreme ℝ (qsmbSDPFeasible n) (optFace Q c κ) := by
  refine ⟨fun _ hp ↦ hp.1, ?_⟩
  intro p hp q hq z hz hz_seg
  rw [openSegment_eq_image] at hz_seg
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hcomb⟩ := hz_seg
  have hz_opt := mem_optFace_iff.mp hz
  have hp_ge : sdpObj Q c κ z ≤ sdpObj Q c κ p := hz_opt.2 p hp
  have hq_ge : sdpObj Q c κ z ≤ sdpObj Q c κ q := hz_opt.2 q hq
  have haff : sdpObj Q c κ z = (1 - θ) * sdpObj Q c κ p + θ * sdpObj Q c κ q := by
    rw [← hcomb]
    exact sdpObj_add_smul Q c κ (sub_add_cancel 1 θ) p q
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hp_eq : sdpObj Q c κ p = sdpObj Q c κ z := by nlinarith
  exact ⟨hp, le_trans (le_of_eq hp_eq) hz.2⟩

end OptFaceGeometry

section PropositionRankTwo

private lemma qsmb_sdp_tight_or_properFace_rank_ge_three_aux {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin n → ℝ) (κ : ℝ) :
    ∀ k : ℕ, ∀ {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ},
      n * n - activeRLTCount x X = k →
      IsQSMBSDPOptimal Q c κ (x, X) → borderedRank x X = 2 →
      qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ ∨
      ∃ F : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ),
        F.Nonempty ∧ IsCompact F ∧ Convex ℝ F ∧
        IsExtreme ℝ (optFace Q c κ) F ∧ F ⊂ optFace Q c κ ∧
        ∀ q ∈ F.extremePoints ℝ, 3 ≤ borderedRank q.1 q.2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x X hk hopt hrank
    by_cases hge : ∀ i j, x i * x j ≤ X i j
    · exact Or.inl (qsmb_sdp_tight_of_mem_cpBoxCone hopt (rank_two_mem_cpBoxCone hopt.1 hrank hge))
    · obtain ⟨x', X', hfeas', hobj', _, hcases⟩ :=
        exists_rankTwo_or_rankThree_of_not_ge hQ hsub c κ hopt.1 hrank hge
      have hopt' : IsQSMBSDPOptimal Q c κ (x', X') :=
        ⟨hfeas', fun q hq ↦ le_trans hobj' (hopt.2 q hq)⟩
      rcases hcases with ⟨_, hact_lt⟩ | ⟨hrank2, hge'⟩
      · let act' := activeRLTSet x' (X' - Matrix.vecMulVec x' x')
        let F : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
          {p ∈ optFace Q c κ | ∀ ij ∈ act', p.2 ij.1 ij.2 = p.1 ij.1}
        have hF_ne : F.Nonempty := by
          refine ⟨(x', X'), mem_optFace_iff.mpr hopt', fun ij hij ↦ ?_⟩
          exact mem_activeRLTSet_sub_iff.mp hij
        have hF_comp : IsCompact F := by
          have hF_eq : F = optFace Q c κ ∩
              ⋂ ij ∈ (act' : Set (Fin n × Fin n)), {p | p.2 ij.1 ij.2 = p.1 ij.1} := by
            ext p
            simp [F]
          rw [hF_eq]
          refine (isCompact_optFace Q c κ).inter_right (isClosed_biInter fun ij _ ↦ ?_)
          exact isClosed_eq (by fun_prop) (by fun_prop)
        have hF_conv : Convex ℝ F := by
          intro p hp q hq a b ha hb hab
          refine ⟨convex_optFace Q c κ hp.1 hq.1 ha hb hab, fun ij hij ↦ ?_⟩
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_apply,
            Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hp.2 ij hij, hq.2 ij hij]
        have hF_ext : IsExtreme ℝ (optFace Q c κ) F := by
          refine ⟨fun _ hp ↦ hp.1, ?_⟩
          intro p hp q hq z hz hz_seg
          rw [openSegment_eq_image] at hz_seg
          obtain ⟨θ, ⟨hθ0, hθ1⟩, hcomb⟩ := hz_seg
          refine ⟨hp, fun ij hij ↦ ?_⟩
          have hp_rlt : p.2 ij.1 ij.2 ≤ p.1 ij.1 := hp.1.1 ij.1 ij.2
          have hq_rlt : q.2 ij.1 ij.2 ≤ q.1 ij.1 := hq.1.1 ij.1 ij.2
          have hz_act : z.2 ij.1 ij.2 = z.1 ij.1 := hz.2 ij hij
          have h1 : (1 - θ) * p.1 ij.1 + θ * q.1 ij.1 = z.1 ij.1 := by
            have := congrArg (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ r.1 ij.1) hcomb
            simpa using this
          have h2 : (1 - θ) * p.2 ij.1 ij.2 + θ * q.2 ij.1 ij.2 = z.2 ij.1 ij.2 := by
            have :=
              congrArg (fun r : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ r.2 ij.1 ij.2) hcomb
            simpa using this
          have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
          nlinarith
        have hF_ssub : F ⊂ optFace Q c κ := by
          rw [Set.ssubset_def]
          refine ⟨fun _ hp ↦ hp.1, fun hsub_face ↦ ?_⟩
          have hmem : (x, X) ∈ F := hsub_face (mem_optFace_iff.mpr hopt)
          have hact_rev : act' ⊆ activeRLTSet x (X - Matrix.vecMulVec x x) := fun ij hij ↦
            mem_activeRLTSet_sub_iff.mpr (hmem.2 ij hij)
          have hcard : activeRLTCount x' X' ≤ activeRLTCount x X := by
            rw [activeRLTCount_def, activeRLTCount_def]
            exact Finset.card_le_card hact_rev
          omega
        by_cases hall : ∀ q ∈ F.extremePoints ℝ, 3 ≤ borderedRank q.1 q.2
        · exact Or.inr ⟨F, hF_ne, hF_comp, hF_conv, hF_ext, hF_ssub, hall⟩
        · push Not at hall
          obtain ⟨q, hq_ext, hq_lt3⟩ := hall
          have hq_F : q ∈ F := extremePoints_subset hq_ext
          have hq_opt : IsQSMBSDPOptimal Q c κ q := mem_optFace_iff.mp hq_F.1
          have hq_r1 : 1 ≤ borderedRank q.1 q.2 := one_le_borderedRank q.1 q.2
          have hq_cases : borderedRank q.1 q.2 = 1 ∨ borderedRank q.1 q.2 = 2 := by omega
          rcases hq_cases with hq1 | hq2
          · exact Or.inl (qsmb_sdp_tight_of_rank_one hq_opt hq1)
          · have hact_q : act' ⊆ activeRLTSet q.1 (q.2 - Matrix.vecMulVec q.1 q.1) :=
              fun ij hij ↦ mem_activeRLTSet_sub_iff.mpr (hq_F.2 ij hij)
            have hcard_q : activeRLTCount x' X' ≤ activeRLTCount q.1 q.2 := by
              rw [activeRLTCount_def, activeRLTCount_def]
              exact Finset.card_le_card hact_q
            have hle_sq : activeRLTCount q.1 q.2 ≤ n * n := activeRLTCount_le_sq q.1 q.2
            have hk_lt : n * n - activeRLTCount q.1 q.2 < k := by omega
            exact ih (n * n - activeRLTCount q.1 q.2) hk_lt rfl hq_opt hq2
      · exact Or.inl
          (qsmb_sdp_tight_of_mem_cpBoxCone hopt' (rank_two_mem_cpBoxCone hfeas' hrank2 hge'))

/-- **Proposition `\label{pro:rank2}` (`main1.tex:637–642`)**: If there exists an optimal solution
`(x, X)` of the QSMB SDP relaxation with `borderedRank x X = 2`, then either the SDP relaxation is
tight or there exists a nonempty compact convex proper face `F ⊂ optFace Q c κ` in which all
extreme points have bordered rank at least `3`. -/
theorem qsmb_sdp_tight_or_properFace_rank_ge_three {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hrank : borderedRank x X = 2) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ ∨
    ∃ F : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ),
      F.Nonempty ∧ IsCompact F ∧ Convex ℝ F ∧
      IsExtreme ℝ (optFace Q c κ) F ∧ F ⊂ optFace Q c κ ∧
      ∀ q ∈ F.extremePoints ℝ, 3 ≤ borderedRank q.1 q.2 :=
  qsmb_sdp_tight_or_properFace_rank_ge_three_aux hQ hsub c κ
    (n * n - activeRLTCount x X) rfl hopt hrank

end PropositionRankTwo

end Papers.arxiv_2504_03996
