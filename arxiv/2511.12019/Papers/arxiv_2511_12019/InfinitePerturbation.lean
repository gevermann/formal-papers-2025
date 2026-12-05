module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "On
   perturbation of Hilbert-Schmidt frames", arXiv:2511.12019 (v1),
   https://arxiv.org/abs/2511.12019v1, DOI: https://doi.org/10.1007/s40840-026-02104-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2511_12019.Defs

/-!
# Infinite-Perturbation Weaving Stability of Hilbert–Schmidt Frames

Infinite weaving stability under square-summable operator-norm decay weights, shifted rank-one
Hilbert–Schmidt frame examples on `ℓ²(ℕ+, 𝕜)` with polynomial (`i ^ p`, `p > 1 / 2`) and
exponential (`e ^ (c * i)`, `c > 0`) decay, and sharp disproofs for `c ≤ 0`, for
*On perturbation of Hilbert-Schmidt frames* (`arXiv:2511.12019v1`,
`JyotiVashisht.tex`), proved under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_12019`:

- Weighted infinite weaving and Bessel stability:
  `isGFrameWithBounds_hsWeaving_of_weighted_opNorm`, `isGBesselWithBound_add_of_weighted_opNorm`.
- Shifted rank-one frame and decay examples:
  `shiftedRankOneFrame`, `shiftedRankOneFrame_def`, `shiftedRankOneFrame_one`,
  `shiftedRankOneFrame_of_ne_one`, `shiftedRankOneFrame_succ`,
  `summable_norm_sq_shiftedRankOneFrame`, `tsum_norm_sq_shiftedRankOneFrame`,
  `isGFrameWithBounds_shiftedRankOneFrame`, `summable_one_div_pnat_rpow_sq`,
  `tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta`, `isGBesselWithBound_shiftedRankOneFrame_add_rpow`,
  `exists_pos_eps_rpow_decay`, `isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_rpow`,
  `exists_nonvacuous_hsWeaving_shiftedRankOneFrame_rpow`, `not_summable_one_div_exp_sq_of_nonpos`,
  `summable_one_div_exp_sq_iff`,
  `exists_exp_perturbation_not_isGBessel_and_not_isGFrame_of_nonpos`, `tsum_one_div_exp_sq`,
  `isGBesselWithBound_shiftedRankOneFrame_add_exp`, `exists_pos_eps_exp_decay`,
  `isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_exp`,
  `exists_nonvacuous_hsWeaving_shiftedRankOneFrame_exp`.

## Source correspondence

From Subsection 3.2 of `JyotiVashisht.tex`:

- `\label{thm3}`: `isGFrameWithBounds_hsWeaving_of_weighted_opNorm`.
- `\label{exa2}`: `shiftedRankOneFrame`, `tsum_norm_sq_shiftedRankOneFrame`,
  `isGFrameWithBounds_shiftedRankOneFrame`, `isGBesselWithBound_add_of_weighted_opNorm`;
  part `(a)` via `summable_one_div_pnat_rpow_sq`,
  `tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta`, `isGBesselWithBound_shiftedRankOneFrame_add_rpow`,
  `exists_pos_eps_rpow_decay`, `isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_rpow`,
  `exists_nonvacuous_hsWeaving_shiftedRankOneFrame_rpow`;
  part `(b)` via `tsum_one_div_exp_sq`, `isGBesselWithBound_shiftedRankOneFrame_add_exp`,
  `exists_pos_eps_exp_decay`, `isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_exp`,
  `exists_nonvacuous_hsWeaving_shiftedRankOneFrame_exp`.

## Formalization Notes

- `\label{exa2}`(b), line 366 of `JyotiVashisht.tex` states the exponential weights as
  $w_i = e^{c i}$ with $c \in \mathbb{R}$ rather than $c > 0$ (whereas the surrounding prose at
  line 324 assumes exponential decay $e^{-c i}$). For every $c \le 0$, the squared inverse weight
  series $\sum_{i \in \mathbb{N}_+} e^{-2 c i}$ diverges and the claimed Bessel and weaving frame
  stability fail. We establish the exact failure (`not_summable_one_div_exp_sq_of_nonpos`,
  `summable_one_div_exp_sq_iff`,
  `exists_exp_perturbation_not_isGBessel_and_not_isGFrame_of_nonpos`) and state the sharp repaired
  results under `0 < c` (`tsum_one_div_exp_sq`,
  `isGBesselWithBound_shiftedRankOneFrame_add_exp`, `exists_pos_eps_exp_decay`,
  `isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_exp`).
-/

public section

namespace Papers.arxiv_2511_12019

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped InnerProductSpace lp

private lemma tsum_subtype_mul_norm_le {𝕜 H E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {σ : Set ι} {a : σ → ℝ} (ha : Summable fun i ↦ (a i) ^ 2) {M : ℝ} (hM : 0 ≤ M)
    (ha_le : Real.sqrt (∑' i, (a i) ^ 2) ≤ M)
    {F : ι → H →L[𝕜] E} {B : ℝ} (hF : IsGBesselWithBound F B) (x : H) :
    (∑' i : σ, a i * ‖F i.1 x‖) ≤ M * (Real.sqrt B * ‖x‖) := by
  have hF_σ : Summable fun i : σ ↦ ‖F i.1 x‖ ^ 2 := summable_norm_sq_subtype σ (hF.summable x)
  have hle : (∑' i : σ, ‖F i.1 x‖ ^ 2) ≤ B * ‖x‖ ^ 2 :=
    (tsum_subtype_norm_sq_le σ (hF.summable x)).trans (hF.tsum_le x)
  have hsqrt : Real.sqrt (∑' i : σ, ‖F i.1 x‖ ^ 2) ≤ Real.sqrt B * ‖x‖ := by
    calc Real.sqrt (∑' i : σ, ‖F i.1 x‖ ^ 2)
        ≤ Real.sqrt (B * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt B * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul hF.nonneg _
      _ = Real.sqrt B * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  exact (tsum_mul_le_sqrt_mul_sqrt ha hF_σ).trans
    (mul_le_mul ha_le hsqrt (Real.sqrt_nonneg _) hM)

/-! ### Infinite weaving under square-summable decay weights -/

section WeightedInfiniteWeaving

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- If `G` is an `(A_G, B_G)`-g-frame, `F` is a `B_F`-g-Bessel family, and `‖F i - G i‖ ≤ ε / w i`
with positive weights `w` satisfying `∑' i, 1 / w i ^ 2 < ∞` and
`ε * √(∑' i, 1 / w i ^ 2) * (√B_F + √B_G) < A_G`, then every weaving `hsWeaving F G σ` is a
g-frame with explicit lower bound `A_G - ε * √(∑' i, 1 / w i ^ 2) * (√B_F + √B_G)` and upper
bound `B_F + B_G`. -/
theorem isGFrameWithBounds_hsWeaving_of_weighted_opNorm
    {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A_G B_G B_F : ℝ}
    (hG : IsGFrameWithBounds G A_G B_G) (hF : IsGBesselWithBound F B_F)
    {w : ι → ℝ} {ε : ℝ} (hw_pos : ∀ i, 0 < w i) (hε_pos : 0 < ε)
    (hFG : ∀ i, ‖F i - G i‖ ≤ ε / w i) (hw_sum : Summable fun i ↦ 1 / w i ^ 2)
    (hε : ε * Real.sqrt (∑' i, 1 / w i ^ 2) * (Real.sqrt B_F + Real.sqrt B_G) < A_G)
    (σ : Set ι) :
    IsGFrameWithBounds (hsWeaving F G σ)
      (A_G - ε * Real.sqrt (∑' i, 1 / w i ^ 2) * (Real.sqrt B_F + Real.sqrt B_G))
      (B_F + B_G) := by
  set S : ℝ := ∑' i, 1 / w i ^ 2
  set η : ℝ := ε * Real.sqrt S * (Real.sqrt B_F + Real.sqrt B_G)
  have hη_nonneg : 0 ≤ η := mul_nonneg (mul_nonneg hε_pos.le (Real.sqrt_nonneg S))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hAB : A_G - η ≤ B_F + B_G := by linarith [hG.le, hF.nonneg]
  refine isGFrameWithBounds_of_tsum_sub_le hG hε hAB
    (fun x ↦ summable_hsWeaving_of_summable σ (hF.summable x) (hG.summable x))
    (fun x ↦ ?_) (fun x ↦ ?_)
  · have hdiff_le : (∑' i, ‖G i x‖ ^ 2) - ∑' i, ‖hsWeaving F G σ i x‖ ^ 2 ≤
        ∑' i : σ, ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) := by
      have habs := abs_tsum_hsWeaving_sub_le σ (hF.summable x) (hG.summable x)
      rw [abs_sub_comm] at habs
      exact (le_abs_self _).trans habs
    have hwt_sq : Summable fun i : σ ↦ (ε / w i.1 * ‖x‖) ^ 2 := by
      have h1 : Summable fun i : σ ↦ (ε * ‖x‖) ^ 2 * (1 / w i.1 ^ 2) :=
        (hw_sum.comp_injective Subtype.coe_injective).mul_left ((ε * ‖x‖) ^ 2)
      refine h1.congr fun i ↦ ?_
      ring
    have hF_σ := summable_norm_sq_subtype σ (hF.summable x)
    have hG_σ := summable_norm_sq_subtype σ (hG.summable x)
    have hmul_F := summable_mul_of_summable_sq hwt_sq hF_σ
    have hmul_G := summable_mul_of_summable_sq hwt_sq hG_σ
    have hbd_sum : ∑' i : σ, ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) ≤
        (∑' i : σ, (ε / w i.1 * ‖x‖) * ‖F i.1 x‖) +
          ∑' i : σ, (ε / w i.1 * ‖x‖) * ‖G i.1 x‖ := by
      rw [← hmul_F.tsum_add hmul_G]
      refine (summable_hsWeaving_diff_bound σ (hF.summable x) (hG.summable x)).tsum_le_tsum
        (fun i ↦ ?_) (hmul_F.add hmul_G)
      have h1 : ‖(F i.1 - G i.1) x‖ ≤ ε / w i.1 * ‖x‖ :=
        ((F i.1 - G i.1).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hFG i.1) (norm_nonneg x))
      have h2 : 0 ≤ ‖F i.1 x‖ + ‖G i.1 x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      calc ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖)
          ≤ (ε / w i.1 * ‖x‖) * (‖F i.1 x‖ + ‖G i.1 x‖) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = (ε / w i.1 * ‖x‖) * ‖F i.1 x‖ + (ε / w i.1 * ‖x‖) * ‖G i.1 x‖ := by ring
    have hwt_tsum : (∑' i : σ, (ε / w i.1 * ‖x‖) ^ 2) ≤ (ε * ‖x‖) ^ 2 * S := by
      have hsub_le : (∑' i : σ, 1 / w i.1 ^ 2) ≤ S :=
        (hw_sum.comp_injective Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val
          Subtype.coe_injective (fun i _ ↦ one_div_nonneg.mpr (sq_pos_of_pos (hw_pos i)).le)
          (fun _ ↦ le_rfl) hw_sum
      calc ∑' i : σ, (ε / w i.1 * ‖x‖) ^ 2
          = ∑' i : σ, (ε * ‖x‖) ^ 2 * (1 / w i.1 ^ 2) :=
            tsum_congr fun i ↦ by ring
        _ = (ε * ‖x‖) ^ 2 * ∑' i : σ, 1 / w i.1 ^ 2 := tsum_mul_left
        _ ≤ (ε * ‖x‖) ^ 2 * S := mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _)
    have hsqrt_wt : Real.sqrt (∑' i : σ, (ε / w i.1 * ‖x‖) ^ 2) ≤
        ε * ‖x‖ * Real.sqrt S := by
      calc Real.sqrt (∑' i : σ, (ε / w i.1 * ‖x‖) ^ 2)
          ≤ Real.sqrt ((ε * ‖x‖) ^ 2 * S) := Real.sqrt_le_sqrt hwt_tsum
        _ = Real.sqrt ((ε * ‖x‖) ^ 2) * Real.sqrt S := Real.sqrt_mul (sq_nonneg _) S
        _ = ε * ‖x‖ * Real.sqrt S := by
            rw [Real.sqrt_sq (mul_nonneg hε_pos.le (norm_nonneg x))]
    have hcs_F : (∑' i : σ, (ε / w i.1 * ‖x‖) * ‖F i.1 x‖) ≤
        (ε * ‖x‖ * Real.sqrt S) * (Real.sqrt B_F * ‖x‖) :=
      tsum_subtype_mul_norm_le hwt_sq (by positivity) hsqrt_wt hF x
    have hcs_G : (∑' i : σ, (ε / w i.1 * ‖x‖) * ‖G i.1 x‖) ≤
        (ε * ‖x‖ * Real.sqrt S) * (Real.sqrt B_G * ‖x‖) :=
      tsum_subtype_mul_norm_le hwt_sq (by positivity) hsqrt_wt hG.isGBesselWithBound x
    have hlin : (ε * ‖x‖ * Real.sqrt S) * (Real.sqrt B_F * ‖x‖) +
        (ε * ‖x‖ * Real.sqrt S) * (Real.sqrt B_G * ‖x‖) = η * ‖x‖ ^ 2 := by
      simp only [η]
      ring
    exact (hdiff_le.trans (hbd_sum.trans (add_le_add hcs_F hcs_G))).trans_eq hlin
  · linarith [tsum_hsWeaving_le_add σ (hF.summable x) (hG.summable x),
      hF.tsum_le x, hG.le_upper x]

/-- Adding an operator-norm decaying perturbation `E` with `‖E i‖ ≤ ε / w i` (`w i > 0`,
`∑' i, 1 / w i ^ 2 < ∞`, `0 ≤ ε`) to a `B_G`-g-Bessel family `G` yields a
`2 * (B_G + ε ^ 2 * ∑' i, 1 / w i ^ 2)`-g-Bessel family `G + E`. -/
theorem isGBesselWithBound_add_of_weighted_opNorm
    {G E : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {B_G : ℝ}
    (hG : IsGBesselWithBound G B_G) {w : ι → ℝ} {ε : ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : Summable fun i ↦ 1 / w i ^ 2)
    (hε : 0 ≤ ε) (hE : ∀ i, ‖E i‖ ≤ ε / w i) :
    IsGBesselWithBound (G + E) (2 * (B_G + ε ^ 2 * ∑' i, 1 / w i ^ 2)) := by
  have hS_nonneg : 0 ≤ ∑' i, 1 / w i ^ 2 := tsum_nonneg fun i ↦ by positivity
  refine isGBesselWithBound_iff.mpr ⟨by linarith [hG.nonneg, mul_nonneg (sq_nonneg ε) hS_nonneg],
    fun x ↦ ?_⟩
  have hE_le : ∀ i, ‖E i x‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 * (1 / w i ^ 2) := fun i ↦ by
    have hnorm : ‖E i x‖ ≤ ε / w i * ‖x‖ :=
      ((E i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hE i) (norm_nonneg x))
    have hnonneg : 0 ≤ ε / w i * ‖x‖ :=
      mul_nonneg (div_nonneg hε (hw_pos i).le) (norm_nonneg x)
    calc ‖E i x‖ ^ 2
        ≤ (ε / w i * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (ε * ‖x‖) ^ 2 * (1 / w i ^ 2) := by ring
  have hE_sum : Summable fun i ↦ ‖E i x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hE_le (hw_sum.mul_left ((ε * ‖x‖) ^ 2))
  have hmaj : Summable fun i ↦ 2 * ‖G i x‖ ^ 2 + 2 * ‖E i x‖ ^ 2 :=
    ((hG.summable x).mul_left 2).add (hE_sum.mul_left 2)
  have hpt : ∀ i, ‖(G + E) i x‖ ^ 2 ≤ 2 * ‖G i x‖ ^ 2 + 2 * ‖E i x‖ ^ 2 := fun i ↦ by
    simpa [Pi.add_apply, add_apply] using norm_add_sq_le_two_mul (G i x) (E i x)
  have hGE_sum : Summable fun i ↦ ‖(G + E) i x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hmaj
  refine ⟨hGE_sum, ?_⟩
  have hE_tsum : (∑' i, ‖E i x‖ ^ 2) ≤ ε ^ 2 * ‖x‖ ^ 2 * ∑' i, 1 / w i ^ 2 := by
    calc ∑' i, ‖E i x‖ ^ 2
        ≤ ∑' i, (ε * ‖x‖) ^ 2 * (1 / w i ^ 2) :=
          hE_sum.tsum_le_tsum hE_le (hw_sum.mul_left ((ε * ‖x‖) ^ 2))
      _ = (ε * ‖x‖) ^ 2 * ∑' i, 1 / w i ^ 2 := tsum_mul_left
      _ = ε ^ 2 * ‖x‖ ^ 2 * ∑' i, 1 / w i ^ 2 := by ring
  calc ∑' i, ‖(G + E) i x‖ ^ 2
      ≤ ∑' i, (2 * ‖G i x‖ ^ 2 + 2 * ‖E i x‖ ^ 2) := hGE_sum.tsum_le_tsum hpt hmaj
    _ = 2 * (∑' i, ‖G i x‖ ^ 2) + 2 * ∑' i, ‖E i x‖ ^ 2 := by
        rw [((hG.summable x).mul_left 2).tsum_add (hE_sum.mul_left 2), tsum_mul_left,
          tsum_mul_left]
    _ ≤ 2 * (B_G * ‖x‖ ^ 2) + 2 * (ε ^ 2 * ‖x‖ ^ 2 * ∑' i, 1 / w i ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hG.tsum_le x) (by norm_num))
          (mul_le_mul_of_nonneg_left hE_tsum (by norm_num))
    _ = 2 * (B_G + ε ^ 2 * ∑' i, 1 / w i ^ 2) * ‖x‖ ^ 2 := by ring

end WeightedInfiniteWeaving

/-! ### Shifted rank-one HS-frame on `ℓ²(ℕ+, 𝕜)` with polynomial and exponential decay -/

section ShiftedRankOneExample

private lemma exists_pos_eps_decay {S : ℝ} (hS : 0 ≤ S) :
    ∃ ε > 0, ε * Real.sqrt S * (Real.sqrt (2 * (2 + ε ^ 2 * S)) + Real.sqrt 2) < 1 := by
  refine ⟨1 / (6 * (S + 1)), by positivity, ?_⟩
  have hS1 : 1 ≤ S + 1 := by linarith
  have heps_sq_S : (1 / (6 * (S + 1))) ^ 2 * S ≤ 2 := by
    have hnum : S ≤ 72 * (S + 1) ^ 2 := by nlinarith
    calc (1 / (6 * (S + 1))) ^ 2 * S
        = S / (36 * (S + 1) ^ 2) := by field_simp; ring
      _ ≤ (72 * (S + 1) ^ 2) / (36 * (S + 1) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 := by field_simp; norm_num
  have hsqrt1 : Real.sqrt (2 * (2 + (1 / (6 * (S + 1))) ^ 2 * S)) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrtS : Real.sqrt S ≤ S + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h1 : 1 / (6 * (S + 1)) * Real.sqrt S ≤ 1 / 6 := by
    calc 1 / (6 * (S + 1)) * Real.sqrt S
        ≤ 1 / (6 * (S + 1)) * (S + 1) := mul_le_mul_of_nonneg_left hsqrtS (by positivity)
      _ = 1 / 6 := by field_simp
  have h2 : 0 ≤ Real.sqrt (2 * (2 + (1 / (6 * (S + 1))) ^ 2 * S)) + Real.sqrt 2 :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : Real.sqrt (2 * (2 + (1 / (6 * (S + 1))) ^ 2 * S)) + Real.sqrt 2 < 5 := by linarith
  nlinarith

/-- The shifted rank-one Hilbert–Schmidt operator family on `ℓ²(ℕ+, 𝕜)`:
`G 1 x = ⟪e₁, x⟫ (e₁ ⊗ e₁)` and `G i x = ⟪e_{i-1}, x⟫ (e_i ⊗ e_i)` for `i ≠ 1`. -/
noncomputable def shiftedRankOneFrame (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
  if h : i = 1 then
    rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1)
  else
    rankOneCoordCLM
      (pnatL2Basis 𝕜 ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt
        (lt_of_le_of_ne i.pos fun h1 ↦ h (PNat.coe_inj.mp h1.symm))⟩)
      (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)

/-- Definitional equation for `shiftedRankOneFrame`. -/
theorem shiftedRankOneFrame_def (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    shiftedRankOneFrame 𝕜 i =
      if h : i = 1 then
        rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1)
      else
        rankOneCoordCLM
          (pnatL2Basis 𝕜 ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt
            (lt_of_le_of_ne i.pos fun h1 ↦ h (PNat.coe_inj.mp h1.symm))⟩)
          (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by rfl

/-- Evaluation of `shiftedRankOneFrame` at index `1`. -/
@[simp, grind =]
theorem shiftedRankOneFrame_one (𝕜 : Type*) [RCLike 𝕜] :
    shiftedRankOneFrame 𝕜 1 =
      rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1) := by
  rw [shiftedRankOneFrame_def]
  simp

/-- Evaluation of `shiftedRankOneFrame` at any index `i ≠ 1`. -/
theorem shiftedRankOneFrame_of_ne_one (𝕜 : Type*) [RCLike 𝕜] {i : ℕ+} (hi : i ≠ 1) :
    shiftedRankOneFrame 𝕜 i =
      rankOneCoordCLM (pnatL2Basis 𝕜 (i - 1)) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by
  rw [shiftedRankOneFrame_def]
  split_ifs with h
  · exact absurd h hi
  · congr 2
    apply PNat.coe_inj.mp
    have h1 : (1 : ℕ+) < i := lt_of_le_of_ne i.pos (Ne.symm (by exact_mod_cast hi))
    simp [PNat.sub_coe, h1]

/-- Evaluation of `shiftedRankOneFrame` at a successor index `i + 1`. -/
@[simp, grind =]
theorem shiftedRankOneFrame_succ (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    shiftedRankOneFrame 𝕜 (i + 1) =
      rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 (i + 1)) := by
  have hne : i + 1 ≠ 1 := by
    intro h
    have hval : (i : ℕ) + 1 = 1 := congrArg PNat.val h
    have hi : (i : ℕ) = 0 := Nat.succ_injective hval
    exact Nat.ne_of_gt i.pos hi
  rw [shiftedRankOneFrame_of_ne_one 𝕜 hne, PNat.add_sub]

private lemma summable_norm_sq_shiftedRankOneFrame_nat {𝕜 : Type*} [RCLike 𝕜]
    (x : ℓ²(ℕ+, 𝕜)) :
    Summable fun n : ℕ ↦ ‖shiftedRankOneFrame 𝕜 (Nat.succPNat n) x‖ ^ 2 := by
  have hsucc : Summable fun n : ℕ ↦ ‖shiftedRankOneFrame 𝕜 (Nat.succPNat (n + 1)) x‖ ^ 2 := by
    have h1 : Summable fun n : ℕ ↦ ‖⟪pnatL2Basis 𝕜 (Nat.succPNat n), x⟫_𝕜‖ ^ 2 :=
      (summable_norm_sq_pnatL2 x).comp_injective Nat.succPNat_injective
    refine h1.congr fun n ↦ ?_
    have hcoe : Nat.succPNat (n + 1) = Nat.succPNat n + 1 := rfl
    rw [hcoe, shiftedRankOneFrame_succ, norm_rankOneCoordCLM_apply, norm_pnatL2Basis, mul_one,
      mul_one]
  exact (summable_nat_add_iff 1).mp hsucc

/-- Square-summability of `i ↦ ‖shiftedRankOneFrame 𝕜 i x‖ ^ 2` on `ℓ²(ℕ+, 𝕜)`. -/
theorem summable_norm_sq_shiftedRankOneFrame {𝕜 : Type*} [RCLike 𝕜] (x : ℓ²(ℕ+, 𝕜)) :
    Summable fun i : ℕ+ ↦ ‖shiftedRankOneFrame 𝕜 i x‖ ^ 2 :=
  Equiv.pnatEquivNat.symm.summable_iff.mp (summable_norm_sq_shiftedRankOneFrame_nat x)

/-- Exact energy formula `(∑' i : ℕ+, ‖shiftedRankOneFrame 𝕜 i x‖ ^ 2) = ‖x 1‖ ^ 2 + ‖x‖ ^ 2`. -/
theorem tsum_norm_sq_shiftedRankOneFrame {𝕜 : Type*} [RCLike 𝕜] (x : ℓ²(ℕ+, 𝕜)) :
    (∑' i : ℕ+, ‖shiftedRankOneFrame 𝕜 i x‖ ^ 2) = ‖x 1‖ ^ 2 + ‖x‖ ^ 2 := by
  have hnat := summable_norm_sq_shiftedRankOneFrame_nat x
  have heq : (∑' i : ℕ+, ‖shiftedRankOneFrame 𝕜 i x‖ ^ 2) =
      ∑' n : ℕ, ‖shiftedRankOneFrame 𝕜 (Nat.succPNat n) x‖ ^ 2 :=
    (Equiv.pnatEquivNat.symm.tsum_eq
      (fun i : ℕ+ ↦ ‖shiftedRankOneFrame 𝕜 i x‖ ^ 2)).symm
  rw [heq, hnat.tsum_eq_zero_add]
  have h0 : ‖shiftedRankOneFrame 𝕜 (Nat.succPNat 0) x‖ ^ 2 = ‖x 1‖ ^ 2 := by
    have h1 : Nat.succPNat 0 = 1 := rfl
    rw [h1, shiftedRankOneFrame_one, norm_rankOneCoordCLM_apply, norm_pnatL2Basis,
      inner_pnatL2Basis_apply, mul_one, mul_one]
  have htail : (∑' n : ℕ, ‖shiftedRankOneFrame 𝕜 (Nat.succPNat (n + 1)) x‖ ^ 2) =
      ‖x‖ ^ 2 := by
    have hcongr : (∑' n : ℕ, ‖shiftedRankOneFrame 𝕜 (Nat.succPNat (n + 1)) x‖ ^ 2) =
        ∑' n : ℕ, ‖⟪pnatL2Basis 𝕜 (Nat.succPNat n), x⟫_𝕜‖ ^ 2 := by
      refine tsum_congr fun n ↦ ?_
      have hcoe : Nat.succPNat (n + 1) = Nat.succPNat n + 1 := rfl
      rw [hcoe, shiftedRankOneFrame_succ, norm_rankOneCoordCLM_apply, norm_pnatL2Basis, mul_one,
        mul_one]
    have hpnat : (∑' n : ℕ, ‖⟪pnatL2Basis 𝕜 (Nat.succPNat n), x⟫_𝕜‖ ^ 2) =
        ∑' i : ℕ+, ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 :=
      Equiv.pnatEquivNat.symm.tsum_eq (fun i : ℕ+ ↦ ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2)
    rw [hcongr, hpnat, tsum_norm_sq_pnatL2]
  rw [h0, htail]

/-- The shifted rank-one family `shiftedRankOneFrame 𝕜` is a `(1, 2)`-g-frame for `ℓ²(ℕ+, 𝕜)`. -/
theorem isGFrameWithBounds_shiftedRankOneFrame (𝕜 : Type*) [RCLike 𝕜] :
    IsGFrameWithBounds (shiftedRankOneFrame 𝕜) 1 2 := by
  refine isGFrameWithBounds_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  refine ⟨summable_norm_sq_shiftedRankOneFrame x, ?_, ?_⟩
  · rw [tsum_norm_sq_shiftedRankOneFrame, one_mul]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [tsum_norm_sq_shiftedRankOneFrame]
    linarith [norm_sq_apply_le_pnatL2 x 1]

/-- Square-summability of polynomial inverse weights `1 / ((i : ℝ) ^ p) ^ 2` over `ℕ+` when
`1 / 2 < p`. -/
theorem summable_one_div_pnat_rpow_sq {p : ℝ} (hp : 1 / 2 < p) :
    Summable fun i : ℕ+ ↦ 1 / ((i : ℝ) ^ p) ^ 2 := by
  have hnat : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * p) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hpnat : Summable fun i : ℕ+ ↦ 1 / ((i : ℕ) : ℝ) ^ (2 * p) :=
    summable_pnat_iff_summable_nat.mpr hnat
  refine hpnat.congr fun i ↦ ?_
  rw [← Real.rpow_natCast ((i : ℝ) ^ p) 2, ← Real.rpow_mul (Nat.cast_nonneg i), Nat.cast_ofNat,
    mul_comm]

/-- Identification of `∑' i : ℕ+, 1 / ((i : ℝ) ^ p) ^ 2` with `(riemannZeta (2 * p)).re` for
`1 / 2 < p`. -/
theorem tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta {p : ℝ} (hp : 1 / 2 < p) :
    (∑' i : ℕ+, 1 / ((i : ℝ) ^ p) ^ 2) = (riemannZeta ((2 * p : ℝ) : ℂ)).re := by
  have hre : 1 < ((2 * p : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hsum_real : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * p) := by
    have hpnat := (summable_one_div_pnat_rpow_sq hp).comp_injective Nat.succPNat_injective
    refine hpnat.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hcoe : ((Nat.succPNat n : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    rw [hcoe, ← Real.rpow_natCast (((n : ℝ) + 1) ^ p) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1), Nat.cast_ofNat, mul_comm]
  have hsum_coe : Summable fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) ^ (2 * p) : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable hsum_real
  have hterm : (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ ((2 * p : ℝ) : ℂ)) =
      fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) ^ (2 * p) : ℝ) : ℂ) := by
    ext n
    have hnn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hnn (2 * p), Complex.ofReal_div, Complex.ofReal_one]
  rw [hzeta, hterm, Complex.re_tsum hsum_coe]
  simp only [Complex.ofReal_re]
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ p) ^ 2)]
  refine tsum_congr fun n ↦ ?_
  have hnn : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast (((n : ℝ) + 1) ^ p) 2,
    ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm]

/-- For `1 / 2 < p`, `0 < ε`, and `‖E i‖ ≤ ε / (i : ℝ) ^ p`, `shiftedRankOneFrame 𝕜 + E` is a
g-Bessel family with bound `2 * (2 + ε ^ 2 * (riemannZeta ((2 * p : ℝ) : ℂ)).re)`. -/
theorem isGBesselWithBound_shiftedRankOneFrame_add_rpow {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ} (hp : 1 / 2 < p) {ε : ℝ} (hε_pos : 0 < ε)
    {E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜)}
    (hE : ∀ i : ℕ+, ‖E i‖ ≤ ε / (i : ℝ) ^ p) :
    IsGBesselWithBound (shiftedRankOneFrame 𝕜 + E)
      (2 * (2 + ε ^ 2 * (riemannZeta ((2 * p : ℝ) : ℂ)).re)) := by
  have hG := (isGFrameWithBounds_shiftedRankOneFrame 𝕜).isGBesselWithBound
  have hres := isGBesselWithBound_add_of_weighted_opNorm hG
    (w := fun i : ℕ+ ↦ (i : ℝ) ^ p)
    (fun i ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr i.pos) p)
    (summable_one_div_pnat_rpow_sq hp) hε_pos.le hE
  rwa [tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta hp] at hres

/-- Existence of a positive perturbation scale `ε > 0` satisfying the polynomial-decay stability
threshold for any `1 / 2 < p`. -/
theorem exists_pos_eps_rpow_decay {p : ℝ} (hp : 1 / 2 < p) :
    ∃ ε > 0, ε * Real.sqrt (riemannZeta ((2 * p : ℝ) : ℂ)).re *
      (Real.sqrt (2 * (2 + ε ^ 2 * (riemannZeta ((2 * p : ℝ) : ℂ)).re)) + Real.sqrt 2) < 1 := by
  have hS : 0 ≤ (riemannZeta ((2 * p : ℝ) : ℂ)).re := by
    rw [← tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta hp]
    exact tsum_nonneg fun i ↦ by positivity
  exact exists_pos_eps_decay hS

/-- Under polynomial decay `‖E i‖ ≤ ε / (i : ℝ) ^ p` (`1 / 2 < p`) with `ε > 0` below the
stability threshold, every weaving of `shiftedRankOneFrame 𝕜 + E` and `shiftedRankOneFrame 𝕜` is
a g-frame with explicit bounds. -/
theorem isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_rpow {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ} (hp : 1 / 2 < p) {ε : ℝ} (hε_pos : 0 < ε)
    (hε : ε * Real.sqrt (riemannZeta ((2 * p : ℝ) : ℂ)).re *
      (Real.sqrt (2 * (2 + ε ^ 2 * (riemannZeta ((2 * p : ℝ) : ℂ)).re)) + Real.sqrt 2) < 1)
    {E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜)}
    (hE : ∀ i : ℕ+, ‖E i‖ ≤ ε / (i : ℝ) ^ p) (σ : Set ℕ+) :
    IsGFrameWithBounds (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) σ)
      (1 - ε * Real.sqrt (riemannZeta ((2 * p : ℝ) : ℂ)).re *
        (Real.sqrt (2 * (2 + ε ^ 2 * (riemannZeta ((2 * p : ℝ) : ℂ)).re)) + Real.sqrt 2))
      (2 * (2 + ε ^ 2 * (riemannZeta ((2 * p : ℝ) : ℂ)).re) + 2) := by
  have hG := isGFrameWithBounds_shiftedRankOneFrame 𝕜
  have hF := isGBesselWithBound_shiftedRankOneFrame_add_rpow hp hε_pos hE
  have hFG : ∀ i : ℕ+, ‖(shiftedRankOneFrame 𝕜 + E) i - shiftedRankOneFrame 𝕜 i‖ ≤
      ε / (i : ℝ) ^ p := fun i ↦ by
    simpa [Pi.add_apply, add_sub_cancel_left] using hE i
  have hres := isGFrameWithBounds_hsWeaving_of_weighted_opNorm hG hF
    (w := fun i : ℕ+ ↦ (i : ℝ) ^ p)
    (fun i ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr i.pos) p)
    hε_pos hFG (summable_one_div_pnat_rpow_sq hp)
    (by rwa [tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta hp]) σ
  rwa [tsum_one_div_pnat_rpow_sq_eq_re_riemannZeta hp] at hres

private lemma evenSet_pnat_infinite : ({i : ℕ+ | Even (i : ℕ)} : Set ℕ+).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ⟨2 * (n + 1), by positivity⟩) (fun a b hab ↦ ?_) (fun n ↦ ?_)
  · have hval : 2 * (a + 1) = 2 * (b + 1) := congrArg PNat.val hab
    omega
  · change Even (2 * (n + 1))
    exact ⟨n + 1, by ring⟩

private lemma evenSet_pnat_compl_infinite : ({i : ℕ+ | Even (i : ℕ)} : Set ℕ+)ᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ⟨2 * n + 1, by positivity⟩) (fun a b hab ↦ ?_) (fun n ↦ ?_)
  · have hval : 2 * a + 1 = 2 * b + 1 := congrArg PNat.val hab
    omega
  · change ¬ Even (2 * n + 1)
    rw [Nat.not_even_iff_odd]
    exact ⟨n, rfl⟩

private lemma weightedRankOne_opNorm_le {𝕜 : Type*} [RCLike 𝕜] {ε : ℝ} {w : ℕ+ → ℝ}
    (hε : 0 < ε) (hw : ∀ i, 0 < w i) (i : ℕ+) :
    ‖((ε / w i : ℝ) : 𝕜) •
        rankOneCoordCLM (𝕜 := 𝕜) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)‖ ≤
      ε / w i := by
  have hnonneg : 0 ≤ ε / w i := div_nonneg hε.le (hw i).le
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hnonneg, opNorm_rankOneCoordCLM,
    norm_pnatL2Basis, norm_pnatL2Basis, mul_one, mul_one, mul_one]

private lemma weightedRankOne_ne_zero {𝕜 : Type*} [RCLike 𝕜] {ε : ℝ} {w : ℕ+ → ℝ}
    (hε : 0 < ε) (hw1 : 0 < w 1) :
    (fun i : ℕ+ ↦ ((ε / w i : ℝ) : 𝕜) •
      rankOneCoordCLM (𝕜 := 𝕜) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)) ≠ 0 := by
  intro h0
  have hnonneg : 0 ≤ ε / w 1 := div_nonneg hε.le hw1.le
  have h1 : ‖((ε / w 1 : ℝ) : 𝕜) •
      rankOneCoordCLM (𝕜 := 𝕜) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 1)‖ =
      ε / w 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hnonneg, opNorm_rankOneCoordCLM,
      norm_pnatL2Basis, mul_one, mul_one, mul_one]
  have hz := congrFun h0 1
  rw [Pi.zero_apply] at hz
  rw [hz, norm_zero] at h1
  have hpos : 0 < ε / w 1 := div_pos hε hw1
  linarith

/-- Non-vacuity witness on `ℓ²(ℕ+, 𝕜)`: for every `1 / 2 < p`, there exist `ε > 0`, a nonzero
perturbation `E` with `‖E i‖ ≤ ε / (i : ℝ) ^ p`, and an infinite subset `σ ⊆ ℕ+` with infinite
complement such that `hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) σ` is a
g-frame. -/
theorem exists_nonvacuous_hsWeaving_shiftedRankOneFrame_rpow (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ} (hp : 1 / 2 < p) :
    ∃ (ε : ℝ)
      (E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜))
      (σ : Set ℕ+),
      0 < ε ∧ (∀ i : ℕ+, ‖E i‖ ≤ ε / (i : ℝ) ^ p) ∧ E ≠ 0 ∧
        σ.Infinite ∧ σᶜ.Infinite ∧
        IsGFrame (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) σ) := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_eps_rpow_decay hp
  let w : ℕ+ → ℝ := fun i ↦ (i : ℝ) ^ p
  have hw : ∀ i, 0 < w i := fun i ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr i.pos) p
  let E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
    fun i ↦ ((ε / w i : ℝ) : 𝕜) •
      rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
  let σ : Set ℕ+ := {i : ℕ+ | Even (i : ℕ)}
  have hE : ∀ i : ℕ+, ‖E i‖ ≤ ε / (i : ℝ) ^ p := weightedRankOne_opNorm_le hε_pos hw
  exact ⟨ε, E, σ, hε_pos, hE, weightedRankOne_ne_zero hε_pos (hw 1), evenSet_pnat_infinite,
    evenSet_pnat_compl_infinite,
    (isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_rpow hp hε_pos hε hE σ).isGFrame⟩

/-- Source-erratum disproof: for every `c ≤ 0`, the exponential weight series
`∑' i : ℕ+, 1 / (Real.exp (c * (i : ℝ))) ^ 2` is not summable. -/
theorem not_summable_one_div_exp_sq_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    ¬ Summable fun i : ℕ+ ↦ 1 / (Real.exp (c * (i : ℝ))) ^ 2 := by
  intro hsum
  have hnat : Summable fun n : ℕ ↦ 1 / (Real.exp (c * (Nat.succPNat n : ℝ))) ^ 2 :=
    hsum.comp_injective Nat.succPNat_injective
  have htend := hnat.tendsto_atTop_zero
  have hge : ∀ n : ℕ, 1 ≤ 1 / (Real.exp (c * (Nat.succPNat n : ℝ))) ^ 2 := fun n ↦ by
    have hle : Real.exp (c * (Nat.succPNat n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _))
    have hsq_le : (Real.exp (c * (Nat.succPNat n : ℝ))) ^ 2 ≤ 1 := by
      have hpos : 0 < Real.exp (c * (Nat.succPNat n : ℝ)) := Real.exp_pos _
      nlinarith
    exact one_le_div (sq_pos_of_pos (Real.exp_pos _)) |>.mpr hsq_le
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge)
  linarith

/-- Exact summability of `1 / (Real.exp (c * (i : ℝ))) ^ 2` over `ℕ+`: summable if and only if
`0 < c`. -/
theorem summable_one_div_exp_sq_iff {c : ℝ} :
    Summable (fun i : ℕ+ ↦ 1 / (Real.exp (c * (i : ℝ))) ^ 2) ↔ 0 < c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · by_contra hc_not
    exact not_summable_one_div_exp_sq_of_nonpos (le_of_not_gt hc_not) h
  · have hlt : Real.exp (-2 * c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable fun n : ℕ ↦ Real.exp (-2 * c) * (Real.exp (-2 * c)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
    refine (Equiv.pnatEquivNat.symm.summable_iff).mp (hgeom.congr fun n ↦ ?_)
    change Real.exp (-2 * c) * (Real.exp (-2 * c)) ^ n =
      1 / (Real.exp (c * ((n.succPNat : ℕ) : ℝ))) ^ 2
    have hcoe : ((n.succPNat : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    rw [hcoe, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    ring

/-- Source-erratum counterexample: for every `c ≤ 0` and `ε > 0`, there exists a perturbation `E`
with `‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))` for all `i : ℕ+` such that `shiftedRankOneFrame 𝕜 + E`
is not a g-Bessel family and `hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜)
Set.univ` is not a g-frame. -/
theorem exists_exp_perturbation_not_isGBessel_and_not_isGFrame_of_nonpos
    (𝕜 : Type*) [RCLike 𝕜] {c ε : ℝ} (hc : c ≤ 0) (hε : 0 < ε) :
    ∃ E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜),
      (∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))) ∧
        ¬ IsGBessel (shiftedRankOneFrame 𝕜 + E) ∧
        ¬ IsGFrame (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) Set.univ) := by
  let E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
    fun i ↦ ((ε / Real.exp (c * (i : ℝ)) : ℝ) : 𝕜) •
      rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 (i + 1))
  have hE_bound : ∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ)) := fun i ↦ by
    have hnonneg : 0 ≤ ε / Real.exp (c * (i : ℝ)) :=
      div_nonneg hε.le (Real.exp_pos _).le
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hnonneg, opNorm_rankOneCoordCLM,
      norm_pnatL2Basis, norm_pnatL2Basis, mul_one, mul_one, mul_one]
  have hnot_bessel : ¬ IsGBessel (shiftedRankOneFrame 𝕜 + E) := by
    intro hb
    have hsum := hb.summable (pnatL2Basis 𝕜 1)
    let f : ℕ → ℕ+ := fun n ↦ ⟨n + 3, by positivity⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hval : a + 3 = b + 3 := congrArg PNat.val hab
      omega
    have hnat : Summable fun n : ℕ ↦ ‖(shiftedRankOneFrame 𝕜 + E) (f n) (pnatL2Basis 𝕜 1)‖ ^ 2 :=
      hsum.comp_injective hf_inj
    have htend := hnat.tendsto_atTop_zero
    have hge : ∀ n : ℕ, ε ^ 2 ≤ ‖(shiftedRankOneFrame 𝕜 + E) (f n) (pnatL2Basis 𝕜 1)‖ ^ 2 :=
      fun n ↦ by
      let k : ℕ+ := ⟨n + 2, by positivity⟩
      have hfk : f n = k + 1 := rfl
      have hshift_zero : shiftedRankOneFrame 𝕜 (f n) (pnatL2Basis 𝕜 1) = 0 := by
        have hk_ne : k ≠ 1 := by
          intro h
          have hval : n + 2 = 1 := congrArg PNat.val h
          omega
        rw [hfk, shiftedRankOneFrame_succ, rankOneCoordCLM_apply,
          inner_pnatL2Basis_of_ne hk_ne, zero_smul]
      have hval : ‖(shiftedRankOneFrame 𝕜 + E) (f n) (pnatL2Basis 𝕜 1)‖ =
          ε / Real.exp (c * ((f n : ℕ) : ℝ)) := by
        rw [Pi.add_apply, add_apply, hshift_zero, zero_add]
        have hnonneg : 0 ≤ ε / Real.exp (c * ((f n : ℕ) : ℝ)) :=
          div_nonneg hε.le (Real.exp_pos _).le
        change ‖((ε / Real.exp (c * ((f n : ℕ) : ℝ)) : ℝ) : 𝕜) •
            rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 (f n + 1))
              (pnatL2Basis 𝕜 (f n + 1)) (pnatL2Basis 𝕜 1)‖ =
          ε / Real.exp (c * ((f n : ℕ) : ℝ))
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hnonneg, rankOneCoordCLM_apply,
          inner_pnatL2Basis_self, one_smul, TauCeti.HilbertSchmidtOp.norm_rankOne,
          norm_pnatL2Basis, mul_one, mul_one]
      have hexp_le : Real.exp (c * ((f n : ℕ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _))
      have heps_le : ε ≤ ε / Real.exp (c * ((f n : ℕ) : ℝ)) :=
        le_div_iff₀ (Real.exp_pos _) |>.mpr (mul_le_of_le_one_right hε.le hexp_le)
      rw [hval]
      exact pow_le_pow_left₀ hε.le heps_le 2
    have hle0 : ε ^ 2 ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge)
    linarith [sq_pos_of_pos hε]
  have hnot_frame :
      ¬ IsGFrame (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) Set.univ) := by
    rw [hsWeaving_univ]
    exact fun hf ↦ hnot_bessel hf.isGBessel
  exact ⟨E, hE_bound, hnot_bessel, hnot_frame⟩

/-- Closed-form geometric series value for `∑' i : ℕ+, 1 / (Real.exp (c * (i : ℝ))) ^ 2` when
`0 < c`. -/
theorem tsum_one_div_exp_sq {c : ℝ} (hc : 0 < c) :
    (∑' i : ℕ+, 1 / (Real.exp (c * (i : ℝ))) ^ 2) =
      Real.exp (-2 * c) / (1 - Real.exp (-2 * c)) := by
  have hlt : Real.exp (-2 * c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / (Real.exp (c * (n : ℝ))) ^ 2)]
  have hcongr : (∑' n : ℕ, 1 / (Real.exp (c * ((n + 1 : ℕ) : ℝ))) ^ 2) =
      ∑' n : ℕ, Real.exp (-2 * c) * (Real.exp (-2 * c)) ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [← Real.exp_nat_mul (c * ((n + 1 : ℕ) : ℝ)) 2, one_div, ← Real.exp_neg,
      ← Real.exp_nat_mul (-2 * c) n, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt, div_eq_mul_inv]

/-- For `0 < c`, `0 < ε`, and `‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))`, `shiftedRankOneFrame 𝕜 + E`
is a g-Bessel family with bound `2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c)))`.
-/
theorem isGBesselWithBound_shiftedRankOneFrame_add_exp {𝕜 : Type*} [RCLike 𝕜]
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε_pos : 0 < ε)
    {E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜)}
    (hE : ∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))) :
    IsGBesselWithBound (shiftedRankOneFrame 𝕜 + E)
      (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c)))) := by
  have hG := (isGFrameWithBounds_shiftedRankOneFrame 𝕜).isGBesselWithBound
  have hres := isGBesselWithBound_add_of_weighted_opNorm hG
    (w := fun i : ℕ+ ↦ Real.exp (c * (i : ℝ))) (fun i ↦ Real.exp_pos _)
    (summable_one_div_exp_sq_iff.mpr hc) hε_pos.le hE
  rwa [tsum_one_div_exp_sq hc, ← mul_div_assoc] at hres

/-- Existence of a positive perturbation scale `ε > 0` satisfying the exponential-decay stability
threshold for any `0 < c`. -/
theorem exists_pos_eps_exp_decay {c : ℝ} (hc : 0 < c) :
    ∃ ε > 0, ε * Real.sqrt (Real.exp (-2 * c) / (1 - Real.exp (-2 * c))) *
      (Real.sqrt (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c)))) + Real.sqrt 2) <
        1 := by
  have hS : 0 ≤ Real.exp (-2 * c) / (1 - Real.exp (-2 * c)) := by
    rw [← tsum_one_div_exp_sq hc]
    exact tsum_nonneg fun i ↦ by positivity
  simpa only [mul_div_assoc] using exists_pos_eps_decay hS

/-- Under exponential decay `‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))` (`0 < c`) with `ε > 0` below
the stability threshold, every weaving of `shiftedRankOneFrame 𝕜 + E` and
`shiftedRankOneFrame 𝕜` is a g-frame with explicit bounds. -/
theorem isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_exp {𝕜 : Type*} [RCLike 𝕜]
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε_pos : 0 < ε)
    (hε : ε * Real.sqrt (Real.exp (-2 * c) / (1 - Real.exp (-2 * c))) *
      (Real.sqrt (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c)))) + Real.sqrt 2) <
        1)
    {E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜)}
    (hE : ∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))) (σ : Set ℕ+) :
    IsGFrameWithBounds (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) σ)
      (1 - ε * Real.sqrt (Real.exp (-2 * c) / (1 - Real.exp (-2 * c))) *
        (Real.sqrt (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c)))) + Real.sqrt 2))
      (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c))) + 2) := by
  have hG := isGFrameWithBounds_shiftedRankOneFrame 𝕜
  have hF := isGBesselWithBound_shiftedRankOneFrame_add_exp hc hε_pos hE
  have hFG : ∀ i : ℕ+, ‖(shiftedRankOneFrame 𝕜 + E) i - shiftedRankOneFrame 𝕜 i‖ ≤
      ε / Real.exp (c * (i : ℝ)) := fun i ↦ by
    simpa [Pi.add_apply, add_sub_cancel_left] using hE i
  have hε' : ε * Real.sqrt (∑' i : ℕ+, 1 / (Real.exp (c * (i : ℝ))) ^ 2) *
      (Real.sqrt (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c)))) + Real.sqrt 2) <
        1 := by
    rwa [tsum_one_div_exp_sq hc]
  have hres := isGFrameWithBounds_hsWeaving_of_weighted_opNorm hG hF
    (w := fun i : ℕ+ ↦ Real.exp (c * (i : ℝ))) (fun i ↦ Real.exp_pos _)
    hε_pos hFG (summable_one_div_exp_sq_iff.mpr hc) hε' σ
  rwa [tsum_one_div_exp_sq hc] at hres

/-- Non-vacuity witness on `ℓ²(ℕ+, 𝕜)`: for every `0 < c`, there exist `ε > 0`, a nonzero
perturbation `E` with `‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))`, and an infinite subset `σ ⊆ ℕ+` with
infinite complement such that `hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) σ`
is a g-frame. -/
theorem exists_nonvacuous_hsWeaving_shiftedRankOneFrame_exp (𝕜 : Type*) [RCLike 𝕜]
    {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℝ)
      (E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜))
      (σ : Set ℕ+),
      0 < ε ∧ (∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))) ∧ E ≠ 0 ∧
        σ.Infinite ∧ σᶜ.Infinite ∧
        IsGFrame (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) σ) := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_eps_exp_decay hc
  let w : ℕ+ → ℝ := fun i ↦ Real.exp (c * (i : ℝ))
  have hw : ∀ i, 0 < w i := fun i ↦ Real.exp_pos _
  let E : ℕ+ → ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
    fun i ↦ ((ε / w i : ℝ) : 𝕜) •
      rankOneCoordCLM (pnatL2Basis 𝕜 1) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
  let σ : Set ℕ+ := {i : ℕ+ | Even (i : ℕ)}
  have hE : ∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ)) := weightedRankOne_opNorm_le hε_pos hw
  exact ⟨ε, E, σ, hε_pos, hE, weightedRankOne_ne_zero hε_pos (hw 1), evenSet_pnat_infinite,
    evenSet_pnat_compl_infinite,
    (isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_exp hc hε_pos hε hE σ).isGFrame⟩

end ShiftedRankOneExample

end Papers.arxiv_2511_12019
