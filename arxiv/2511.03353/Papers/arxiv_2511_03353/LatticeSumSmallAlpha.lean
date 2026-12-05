module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.LatticeSumFirstShell

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Higher-Shell Small-`α` Estimates and Proposition 2.8 (`prop:minimality`)

This module completes the proof of Proposition 2.8 (`prop:minimality`) and its dual-lattice
counterpart (`psiDualSum_sub_zero_ge`) for `Ψ_{α,v}`: the second-shell norm lower bound off
`{0} ∪ firstHexShell`, Lemma C.5 (`lem:HigherShellsusmall`) for `(π / α) * ‖u‖ ≤ muHat` via
cubic exponential Taylor expansion and convexity of `exp`, the adjacent-vertex quadratic lower
bound and alignment lemma leading to Lemma C.6 (`lem:HigherShellsularge`) for
`muHat ≤ (π / α) * ‖u‖` via log-concavity, the combined small-`α` coercivity theorem for
`psiSum`, and Proposition 2.8 across all `0 < α ≤ α_max`.

## Main declarations

- **Higher-shell geometry**: `rStarSecond_le_norm_of_not_mem_firstHexShell`,
  `sum_adj_hex_inner_sq_ge`, `exists_adj_hex_inner_le`.
- **Higher-shell lower bounds (Appendix C.7)**: `sum_higherShell_ge_u_small`,
  `sum_higherShell_ge_u_large`, `sum_higherShell_ge_small_alpha`.
- **Small-`α` coercivity and Proposition 2.8**: `psiSum_sub_zero_ge_small_alpha`,
  `psiSum_sub_zero_ge`, `psiDualSum_sub_zero_ge`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- Appendix C.7 (`HighShellsBig`, `lem:HigherShellsusmall`, `lem:HigherShellsularge`, Claim at
  `eq:toprove_finally`): `rStarSecond_le_norm_of_not_mem_firstHexShell`,
  `sum_higherShell_ge_u_small`, `sum_adj_hex_inner_sq_ge`, `exists_adj_hex_inner_le`,
  `sum_higherShell_ge_u_large`, `sum_higherShell_ge_small_alpha`.
- Section 2.5 (`prop:minimality`, `eq:PsiaPsia0_statement`, Remark after `prop:minimality`):
  `psiSum_sub_zero_ge_small_alpha`, `psiSum_sub_zero_ge`, `psiDualSum_sub_zero_ge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_03353

open scoped InnerProductSpace

/-! ### Elementary calculus, rotation, and second-shell helpers -/

section Helpers

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t ht ↦ (hf t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
  have hnp : (f y - f x) / (y - x) ≤ 0 :=
    hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  rw [div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hnp; linarith

private lemma nonneg_of_concave_on_Icc {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Set.Icc a b, f'' x ≤ 0) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  have hanti : AntitoneOn f' (Set.Icc a b) :=
    antitoneOn_of_hasDerivAt_nonpos hf'' (fun t ht ↦ h2 t (Set.Ioo_subset_Icc_self ht))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax; · exact ha
  rcases eq_or_lt_of_le hx.2 with rfl | hxb; · exact hb
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hax
    (fun t ht ↦ (hf' t ⟨ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf' t ⟨ht.1.le, ht.2.le.trans hx.2⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hxb
    (fun t ht ↦ (hf' t ⟨hx.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf' t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
  have hle : f' c₂ ≤ f' c₁ :=
    hanti ⟨hc₁.1.le, hc₁.2.le.trans hx.2⟩ ⟨hx.1.trans hc₂.1.le, hc₂.2.le⟩ (lt_trans hc₁.2 hc₂.1).le
  rw [hs₁, hs₂, div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)] at hle
  nlinarith [sub_pos.mpr hax, sub_pos.mpr hxb]

private lemma planarRot60_iter_two (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[2]) x =
      WithLp.toLp 2 ![-x 0 / 2 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 - x 1 / 2] := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;>
    simp [Function.iterate_succ_apply', EuclideanGeometry.planarRot60_apply] <;>
    ring_nf <;> rw [h3] <;> ring

private lemma planarRot60_iter_three (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[3]) x = -x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change EuclideanGeometry.planarRot60 ((EuclideanGeometry.planarRot60^[2]) x) = -x
  rw [planarRot60_iter_two]
  ext i; fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply] <;>
    ring_nf <;> rw [h3] <;> ring

private lemma planarRot60_iter_six (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[6]) x = x := by
  change (EuclideanGeometry.planarRot60^[3 + 3]) x = x
  rw [Function.iterate_add_apply, planarRot60_iter_three, planarRot60_iter_three, neg_neg]

private lemma planarRot60_iter_norm (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(EuclideanGeometry.planarRot60^[n]) x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]

private lemma planarRot60_mem_hexSubmodule {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) : EuclideanGeometry.planarRot60 x ∈ hexSubmodule := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : EuclideanGeometry.planarRot60 hexSigma = hexTau := by
    ext i; fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply]; ring
  have hτ : EuclideanGeometry.planarRot60 hexTau = hexTau - hexSigma := by
    ext i; fin_cases i
    · simp [EuclideanGeometry.planarRot60_apply]; ring_nf; rw [h3]; ring
    · simp [EuclideanGeometry.planarRot60_apply]; ring
  rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
  rw [map_add, map_zsmul, map_zsmul, hσ, hτ, mem_hexSubmodule_iff]
  refine ⟨![-z 1, z 0 + z 1], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, add_smul, smul_sub]; abel

private lemma planarRot60_iter_mem_hexSubmodule (n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) : (EuclideanGeometry.planarRot60^[n]) x ∈ hexSubmodule := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact planarRot60_mem_hexSubmodule ih

private lemma planarRot60_ne_self {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    x ≠ EuclideanGeometry.planarRot60 x := by
  intro heq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : ((EuclideanGeometry.planarRot60 x) 0 - x 0) ^ 2 +
      ((EuclideanGeometry.planarRot60 x) 1 - x 1) ^ 2 = 0 := by rw [← heq]; ring
  have hid : ((EuclideanGeometry.planarRot60 x) 0 - x 0) ^ 2 +
      ((EuclideanGeometry.planarRot60 x) 1 - x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp only [EuclideanGeometry.planarRot60_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [h3]; ring
  have hnorm0 : ‖x‖ ^ 2 = 0 := by rw [norm_sq_fin_two]; linarith
  exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Every nonzero point of `hexSubmodule` outside `firstHexShell` has norm at least
`rStarSecond = rStar * √3`. -/
theorem rStarSecond_le_norm_of_not_mem_firstHexShell {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) (hx0 : x ≠ 0) (hfs : x ∉ firstHexShell) :
    rStarSecond ≤ ‖x‖ :=
  rStarSecond_le_norm_of_mem_hexSubmodule hx hx0 fun hnorm ↦
    hfs (mem_firstHexShell_iff.mpr ⟨hx, hnorm⟩)

end Helpers

/-! ### Lemma C.5 (`lem:HigherShellsusmall`): higher shells with `(π / α) * ‖u‖ ≤ muHat` -/

section LemmaC5

private lemma sum_regularHexagon_odd (s₀ : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ s, f (-s) = -f s) :
    ∑ s ∈ regularHexagon s₀, f s = 0 := by
  have himg : (regularHexagon s₀).image Neg.neg = regularHexagon s₀ := by
    ext s; rw [Finset.mem_image]
    exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ neg_mem_regularHexagon hx,
      fun hs ↦ ⟨-s, neg_mem_regularHexagon hs, neg_neg s⟩⟩
  have hneg : ∑ s ∈ regularHexagon s₀, f s = -(∑ s ∈ regularHexagon s₀, f s) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]; simp_rw [hf, Finset.sum_neg_distrib]
  linarith

private lemma regularHexagon_cubic_taylor_ge {K : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) {s₀ : EuclideanSpace ℝ (Fin 2)} (hs₀ : s₀ ≠ 0) :
    3 * ‖s₀‖ ^ 2 + (3 / 2) * K ^ 2 * ‖s₀‖ ^ 4 * ‖u‖ ^ 2 +
        ⟪u, v⟫_ℝ ^ 2 * (6 + 3 * K ^ 2 * ‖s₀‖ ^ 4 * (1 - 2 * K * ‖u‖ ^ 2) +
          6 * K * ‖s₀‖ ^ 2 * (K * ‖u‖ ^ 2 - 2)) ≤
      ∑ s ∈ regularHexagon s₀, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-2 * K * ⟪s, u⟫_ℝ) := by
  refine le_trans ?_ (Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (cubic_taylor_le_exp (-2 * K * ⟪s, u⟫_ℝ)) (sq_nonneg _))
  let ev : EuclideanSpace ℝ (Fin 2) → ℝ := fun s ↦
    ⟪u, v⟫_ℝ ^ 2 + ⟪s, v⟫_ℝ ^ 2 + (-4 * K * ⟪u, v⟫_ℝ) * (⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ) +
      (2 * K ^ 2 * ⟪u, v⟫_ℝ ^ 2) * ⟪s, u⟫_ℝ ^ 2 + (2 * K ^ 2) * (⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 2) +
      (-(8 / 3) * K ^ 3 * ⟪u, v⟫_ℝ) * (⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 3)
  let od : EuclideanSpace ℝ (Fin 2) → ℝ := fun s ↦
    2 * ⟪s, v⟫_ℝ * ⟪u, v⟫_ℝ - 2 * K * ⟪u, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ -
      2 * K * ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ + 4 * K ^ 2 * ⟪u, v⟫_ℝ * ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 2 -
      (4 / 3) * K ^ 3 * ⟪u, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 3 -
      (4 / 3) * K ^ 3 * ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 3
  have hdecomp : ∀ s, ⟪s + u, v⟫_ℝ ^ 2 * (1 + (-2 * K * ⟪s, u⟫_ℝ) + (-2 * K * ⟪s, u⟫_ℝ) ^ 2 / 2 +
      (-2 * K * ⟪s, u⟫_ℝ) ^ 3 / 6) = ev s + od s := fun s ↦ by
    rw [inner_add_left]; dsimp only [ev, od]; ring
  simp_rw [hdecomp, Finset.sum_add_distrib]
  rw [sum_regularHexagon_odd s₀ (f := od) fun s ↦ by dsimp only [od]; simp; ring, add_zero]
  dsimp only [ev]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, card_regularHexagon hs₀, nsmul_eq_mul,
    sum_regularHexagon_inner_sq, sum_regularHexagon_inner_mul_inner, sum_regularHexagon_inner_sq,
    sum_regularHexagon_inner_sq_mul_inner_sq, sum_regularHexagon_inner_mul_inner_cube, hv]
  norm_num; ring_nf; exact le_rfl

private lemma lemmaC5_bracket_nonneg {K r μ : ℝ} (hK : K0 ≤ K) (hr : rStarSecond ≤ r)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ muHat) :
    0 ≤ 6 + 3 * K ^ 2 * r ^ 4 - 6 * K * r ^ 4 * μ ^ 2 + 6 * μ ^ 2 * r ^ 2 - 12 * K * r ^ 2 := by
  let R : ℝ := r ^ 2
  let R₀ : ℝ := rStarSecond ^ 2
  have hR_ge : R₀ ≤ R := pow_le_pow_left₀ rStarSecond_pos.le hr 2
  have hR₀_pos : 0 < R₀ := sq_pos_of_pos rStarSecond_pos
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
  have hKR : 1 ≤ K * R := by nlinarith [K0_gt, rStarSecond_sq_gt]
  have hμ_sq : μ ^ 2 ≤ muHat ^ 2 := pow_le_pow_left₀ hμ0 hμ 2
  have hstep1 : 6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R -
        12 * K * R ≤
      6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * μ ^ 2 + 6 * μ ^ 2 * R - 12 * K * R := by
    have hdiff : (6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * μ ^ 2 + 6 * μ ^ 2 * R - 12 * K * R) -
        (6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R - 12 * K * R) =
        6 * R * (K * R - 1) * (muHat ^ 2 - μ ^ 2) := by ring
    nlinarith [mul_nonneg (show 0 ≤ 6 * R * (K * R - 1) by nlinarith) (sub_nonneg.mpr hμ_sq)]
  have hK_slope : 0 ≤ 3 * R ^ 2 * (K + K0) - 6 * R ^ 2 * muHat ^ 2 - 12 * R := by
    have hinv : 2 / R ≤ 2 / R₀ := div_le_div_of_nonneg_left (by norm_num) hR₀_pos hR_ge
    have hK0_crit : muHat ^ 2 + 2 / R ≤ K0 := le_trans (by linarith) lemmaC5_K0_ge
    have hmul : (muHat ^ 2 + 2 / R) * R ≤ K0 * R := mul_le_mul_of_nonneg_right hK0_crit hR_pos.le
    rw [add_mul, div_mul_cancel₀ _ hR_pos.ne'] at hmul
    nlinarith [mul_nonneg hR_pos.le (sub_nonneg.mpr hK)]
  have hstep2 : 6 + 3 * K0 ^ 2 * R ^ 2 - 6 * K0 * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R -
        12 * K0 * R ≤
      6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R - 12 * K * R := by
    have hdiff : (6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R -
          12 * K * R) -
        (6 + 3 * K0 ^ 2 * R ^ 2 - 6 * K0 * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R - 12 * K0 * R) =
        (K - K0) * (3 * R ^ 2 * (K + K0) - 6 * R ^ 2 * muHat ^ 2 - 12 * R) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hK_slope]
  have hR_slope : 0 ≤ 3 * K0 * (K0 - 2 * muHat ^ 2) * (R + R₀) + 6 * muHat ^ 2 - 12 * K0 := by
    have hK0_gt := K0_gt
    have hK0_lt := K0_lt
    have hR0_gt : (34641012 / 10000000 : ℝ) < R₀ := rStarSecond_sq_gt
    have hmu : muHat = 3 / 2 := muHat_def
    have hquad_lo : (20 : ℝ) ≤ 3 * K0 * (K0 - 2 * muHat ^ 2) := by rw [hmu]; nlinarith
    have hRR0 : 2 * R₀ ≤ R + R₀ := by linarith
    have hprod : (20 : ℝ) * (2 * R₀) ≤ 3 * K0 * (K0 - 2 * muHat ^ 2) * (R + R₀) :=
      mul_le_mul hquad_lo hRR0 (by linarith) (by linarith)
    rw [hmu] at hprod ⊢
    nlinarith
  have hstep3 : 6 + 3 * K0 ^ 2 * R₀ ^ 2 - 6 * K0 * R₀ ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R₀ -
        12 * K0 * R₀ ≤
      6 + 3 * K0 ^ 2 * R ^ 2 - 6 * K0 * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R - 12 * K0 * R := by
    have hdiff : (6 + 3 * K0 ^ 2 * R ^ 2 - 6 * K0 * R ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R -
          12 * K0 * R) -
        (6 + 3 * K0 ^ 2 * R₀ ^ 2 - 6 * K0 * R₀ ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R₀ -
          12 * K0 * R₀) =
        (R - R₀) * (3 * K0 * (K0 - 2 * muHat ^ 2) * (R + R₀) + 6 * muHat ^ 2 - 12 * K0) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hR_ge) hR_slope]
  have hbase : 0 ≤ 6 + 3 * K0 ^ 2 * R₀ ^ 2 - 6 * K0 * R₀ ^ 2 * muHat ^ 2 + 6 * muHat ^ 2 * R₀ -
      12 * K0 * R₀ := by
    dsimp only [R₀]
    have h := lemmaC5_poly_nonneg
    linarith [show rStarSecond ^ 4 = (rStarSecond ^ 2) ^ 2 by ring]
  have heq : 6 + 3 * K ^ 2 * r ^ 4 - 6 * K * r ^ 4 * μ ^ 2 + 6 * μ ^ 2 * r ^ 2 - 12 * K * r ^ 2 =
      6 + 3 * K ^ 2 * R ^ 2 - 6 * K * R ^ 2 * μ ^ 2 + 6 * μ ^ 2 * R - 12 * K * R := by
    dsimp only [R]; ring
  linarith

/-- Lemma C.5 (`lem:HigherShellsusmall`): for `0 < α ≤ alphaBar`, unit `v`, `(π / α) * ‖u‖ ≤ muHat`,
and any higher shell `regularHexagon s₀` with `rStarSecond ≤ ‖s₀‖`,
`3 * ‖s₀‖² * exp (-(π / α) * ‖s₀‖²) ≤ ∑ s ∈ regularHexagon s₀, ⟪s + u, v⟫² exp (-(π / α) ‖s + u‖²)`.
-/
theorem sum_higherShell_ge_u_small {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {u : EuclideanSpace ℝ (Fin 2)}
    (hu_small : (Real.pi / α) * ‖u‖ ≤ muHat)
    {s₀ : EuclideanSpace ℝ (Fin 2)} (hs₀ : rStarSecond ≤ ‖s₀‖) :
    3 * ‖s₀‖ ^ 2 * Real.exp (-(Real.pi / α) * ‖s₀‖ ^ 2) ≤
      ∑ s ∈ regularHexagon s₀,
        ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) := by
  let K : ℝ := Real.pi / α
  let r : ℝ := ‖s₀‖
  let μ : ℝ := K * ‖u‖
  have hK_ge : K0 ≤ K := by rw [K0_def]; exact div_le_div_of_nonneg_left Real.pi_pos.le hα0 hα
  have hK_pos : 0 < K := lt_of_lt_of_le K0_pos hK_ge
  have hr_pos : 0 < r := lt_of_lt_of_le rStarSecond_pos hs₀
  have hs₀_ne : s₀ ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hμ0 : 0 ≤ μ := mul_nonneg hK_pos.le (norm_nonneg u)
  have hsum_eq : ∑ s ∈ regularHexagon s₀,
        ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) =
      (∑ s ∈ regularHexagon s₀, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-2 * K * ⟪s, u⟫_ℝ)) *
        Real.exp (-K * r ^ 2 - K * ‖u‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hns : ‖s‖ = r := norm_of_mem_regularHexagon hs
    have hsq : ‖s + u‖ ^ 2 = r ^ 2 + 2 * ⟪s, u⟫_ℝ + ‖u‖ ^ 2 := by rw [norm_add_sq_real, hns]
    rw [hsq]; dsimp only [K]; ring
  have hlhs_eq : 3 * r ^ 2 * Real.exp (-(Real.pi / α) * r ^ 2) =
      (3 * r ^ 2 * Real.exp (K * ‖u‖ ^ 2)) * Real.exp (-K * r ^ 2 - K * ‖u‖ ^ 2) := by
    rw [mul_assoc (3 * r ^ 2), ← Real.exp_add]; congr 2; dsimp only [K]; ring
  rw [show 3 * ‖s₀‖ ^ 2 * Real.exp (-(Real.pi / α) * ‖s₀‖ ^ 2) =
      3 * r ^ 2 * Real.exp (-(Real.pi / α) * r ^ 2) by rfl, hlhs_eq, hsum_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine le_trans ?_ (regularHexagon_cubic_taylor_ge hv u hs₀_ne)
  have hbr_eq : 6 + 3 * K ^ 2 * r ^ 4 * (1 - 2 * K * ‖u‖ ^ 2) +
        6 * K * r ^ 2 * (K * ‖u‖ ^ 2 - 2) =
      6 + 3 * K ^ 2 * r ^ 4 - 6 * K * r ^ 4 * μ ^ 2 + 6 * μ ^ 2 * r ^ 2 - 12 * K * r ^ 2 := by
    dsimp only [μ]; ring
  have hbr_nn : 0 ≤ 6 + 3 * K ^ 2 * r ^ 4 * (1 - 2 * K * ‖u‖ ^ 2) +
      6 * K * r ^ 2 * (K * ‖u‖ ^ 2 - 2) := by
    rw [hbr_eq]; exact lemmaC5_bracket_nonneg hK_ge hs₀ hμ0 hu_small
  have hexp_le : Real.exp (K * ‖u‖ ^ 2) ≤ 1 + (1 / 2) * μ ^ 2 * r ^ 2 := by
    have hKmu : K * ‖u‖ ^ 2 = μ ^ 2 / K := by dsimp only [μ]; field_simp [hK_pos.ne']
    have hdiv_le : μ ^ 2 / K ≤ μ ^ 2 / K0 := div_le_div_of_nonneg_left (sq_nonneg μ) K0_pos hK_ge
    let lam : ℝ := μ ^ 2 / muHat ^ 2
    have hlam0 : 0 ≤ lam := div_nonneg (sq_nonneg μ) (sq_nonneg muHat)
    have hlam1 : lam ≤ 1 := (div_le_one (sq_pos_of_pos muHat_pos)).mpr
      (pow_le_pow_left₀ hμ0 hu_small 2)
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (muHat ^ 2 / K0))
      (sub_nonneg.mpr hlam1) hlam0 (by ring)
    have harg : (1 - lam) • (0 : ℝ) + lam • (muHat ^ 2 / K0) = μ ^ 2 / K0 := by
      simp only [smul_eq_mul, mul_zero, zero_add, lam]
      field_simp [muHat_pos.ne']
    rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
    have hlin : (1 - lam) + lam * Real.exp (muHat ^ 2 / K0) ≤
        1 + (1 / 2) * μ ^ 2 * rStarSecond ^ 2 := by
      have hend : Real.exp (muHat ^ 2 / K0) ≤ 1 + (1 / 2) * muHat ^ 2 * rStarSecond ^ 2 := by
        linarith [lemmaC5_exp_nonneg]
      have hmul := mul_le_mul_of_nonneg_left hend hlam0
      have hcancel : lam * ((1 / 2) * muHat ^ 2 * rStarSecond ^ 2) =
          (1 / 2) * μ ^ 2 * rStarSecond ^ 2 := by
        dsimp only [lam]; field_simp [muHat_pos.ne']
      linarith
    have hr_sq : rStarSecond ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ rStarSecond_pos.le hs₀ 2
    calc Real.exp (K * ‖u‖ ^ 2) = Real.exp (μ ^ 2 / K) := by rw [hKmu]
      _ ≤ Real.exp (μ ^ 2 / K0) := Real.exp_le_exp.mpr hdiv_le
      _ ≤ 1 + (1 / 2) * μ ^ 2 * rStarSecond ^ 2 := hconv.trans hlin
      _ ≤ 1 + (1 / 2) * μ ^ 2 * r ^ 2 := by nlinarith [sq_nonneg μ]
  have hmain : 3 * r ^ 2 * Real.exp (K * ‖u‖ ^ 2) ≤
      3 * r ^ 2 + (3 / 2) * K ^ 2 * r ^ 4 * ‖u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 3 * r ^ 2 by positivity)
    have hrhs : 3 * r ^ 2 * (1 + (1 / 2) * μ ^ 2 * r ^ 2) =
        3 * r ^ 2 + (3 / 2) * K ^ 2 * r ^ 4 * ‖u‖ ^ 2 := by dsimp only [μ]; ring
    linarith
  have huv_nn : 0 ≤ ⟪u, v⟫_ℝ ^ 2 * (6 + 3 * K ^ 2 * r ^ 4 * (1 - 2 * K * ‖u‖ ^ 2) +
      6 * K * r ^ 2 * (K * ‖u‖ ^ 2 - 2)) := mul_nonneg (sq_nonneg _) hbr_nn
  linarith

end LemmaC5

/-! ### Claim at `eq:toprove_finally`, adjacent-pair alignment, and Lemma C.6 -/

section LemmaC6

/-- Claim in the proof of Lemma C.6 (`lem:HigherShellsularge`): for any `s₄ ∈ ℝ²`, its `60°`
rotation `s₅ = planarRot60 s₄`, unit `v`, and any `u ∈ ℝ²`,
`(1 / 2) * ‖s₄‖² - 3 * ‖u‖² ≤ ⟪s₄ + u, v⟫² + ⟪s₅ + u, v⟫²`. -/
theorem sum_adj_hex_inner_sq_ge {s₄ : EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖s₄‖ ^ 2 * (1 / 2) - 3 * ‖u‖ ^ 2 ≤
      ⟪s₄ + u, v⟫_ℝ ^ 2 + ⟪EuclideanGeometry.planarRot60 s₄ + u, v⟫_ℝ ^ 2 := by
  let a : ℝ := ⟪s₄, v⟫_ℝ
  let b : ℝ := ⟪EuclideanGeometry.planarRot60 s₄, v⟫_ℝ
  let w : ℝ := ⟪u, v⟫_ℝ
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_fin_two, hv, one_pow]
  have hid : a ^ 2 + b ^ 2 = (1 / 2) * ‖s₄‖ ^ 2 + (1 / 3) * (a + b) ^ 2 := by
    have hcoord : 3 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 =
        (3 / 2) * (s₄ 0 ^ 2 + s₄ 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [a, b, inner_fin_two, EuclideanGeometry.planarRot60_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf; rw [h3]; ring
    rw [hv_sq, mul_one, ← norm_sq_fin_two] at hcoord
    linarith
  have hexp : ⟪s₄ + u, v⟫_ℝ ^ 2 + ⟪EuclideanGeometry.planarRot60 s₄ + u, v⟫_ℝ ^ 2 =
      (1 / 2) * ‖s₄‖ ^ 2 - w ^ 2 + (1 / 3) * (a + b + 3 * w) ^ 2 := by
    rw [inner_add_left, inner_add_left]
    change (a + w) ^ 2 + (b + w) ^ 2 = _
    linarith [hid, show (a + w) ^ 2 + (b + w) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a + b) * w + 2 * w ^ 2
      by ring, show (1 / 3) * (a + b + 3 * w) ^ 2 =
        (1 / 3) * (a + b) ^ 2 + 2 * (a + b) * w + 3 * w ^ 2 by ring]
  have hw_le : w ^ 2 ≤ ‖u‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm u v
    rw [hv, mul_one] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs] at hsq
  nlinarith [sq_nonneg (a + b + 3 * w), sq_nonneg ‖u‖]

private lemma pair_le_neg_half_of_ordered {a b c M : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a + b + c = 0) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = (3 / 2) * M ^ 2) (hM : 0 ≤ M) :
    a ≤ -(1 / 2) * M ∧ -c ≤ -(1 / 2) * M := by
  have ha : a ≤ 0 := by linarith
  have hc : 0 ≤ c := by linarith
  rcases le_total b 0 with hb | hb
  · have h6 : (3 / 2) * M ^ 2 ≤ 6 * a ^ 2 := by
      have hprod := mul_nonneg_of_nonpos_of_nonpos
        (show a - b ≤ 0 by linarith) (show 2 * a + b ≤ 0 by linarith)
      nlinarith
    have ha2 : (1 / 2) * M ≤ -a := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · have h6 : (3 / 2) * M ^ 2 ≤ 6 * c ^ 2 := by
      have hprod := mul_nonneg (show 0 ≤ c - b by linarith) (show 0 ≤ 2 * c + b by linarith)
      nlinarith
    have hc2 : (1 / 2) * M ≤ c := by nlinarith
    exact ⟨by linarith, by linarith⟩

private lemma exists_adj_pair_le_neg_half {x y z M : ℝ} (hsum : x + y + z = 0)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = (3 / 2) * M ^ 2) (hM : 0 ≤ M) :
    (x ≤ -(1 / 2) * M ∧ -y ≤ -(1 / 2) * M) ∨ (-y ≤ -(1 / 2) * M ∧ z ≤ -(1 / 2) * M) ∨
    (z ≤ -(1 / 2) * M ∧ -x ≤ -(1 / 2) * M) ∨ (-x ≤ -(1 / 2) * M ∧ y ≤ -(1 / 2) * M) ∨
    (y ≤ -(1 / 2) * M ∧ -z ≤ -(1 / 2) * M) ∨ (-z ≤ -(1 / 2) * M ∧ x ≤ -(1 / 2) * M) := by
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy
  · have h := pair_le_neg_half_of_ordered hxy hyz hsum hsq hM
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))
  · rcases le_total x z with hxz | hzx
    · have h := pair_le_neg_half_of_ordered hxz hzy (by linarith) (by linarith) hM
      exact Or.inl h
    · have h := pair_le_neg_half_of_ordered hzx hxy (by linarith) (by linarith) hM
      exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · rcases le_total x z with hxz | hzx
    · have h := pair_le_neg_half_of_ordered hyx hxz (by linarith) (by linarith) hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · have h := pair_le_neg_half_of_ordered hyz hzx (by linarith) (by linarith) hM
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
  · have h := pair_le_neg_half_of_ordered hzy hyx (by linarith) (by linarith) hM
    exact Or.inr (Or.inr (Or.inl h))

/-- Adjacent-vertex alignment in `regularHexagon s₀`: for any nonzero `s₀ ∈ ℝ²` and any `u ∈ ℝ²`,
there exist consecutive vertices `s₄, s₅ = planarRot60 s₄` of `regularHexagon s₀` with
`s₄ ≠ s₅` and `⟪s₄, u⟫ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖`, `⟪s₅, u⟫ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖`. -/
theorem exists_adj_hex_inner_le {s₀ : EuclideanSpace ℝ (Fin 2)} (hs₀ : s₀ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ s₄ ∈ regularHexagon s₀,
      EuclideanGeometry.planarRot60 s₄ ∈ regularHexagon s₀ ∧
      s₄ ≠ EuclideanGeometry.planarRot60 s₄ ∧
      ⟪s₄, u⟫_ℝ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖ ∧
      ⟪EuclideanGeometry.planarRot60 s₄, u⟫_ℝ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖ := by
  let p : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun j ↦ (EuclideanGeometry.planarRot60^[j.val]) s₀
  have hp_mem : ∀ j : Fin 6, p j ∈ regularHexagon s₀ := fun j ↦
    mem_regularHexagon_iff.mpr ⟨j, rfl⟩
  have hp_ne : ∀ j : Fin 6, p j ≠ 0 := fun j h0 ↦ by
    have hn := planarRot60_iter_norm j.val s₀
    rw [show (EuclideanGeometry.planarRot60^[j.val]) s₀ = 0 from h0, norm_zero] at hn
    exact hs₀ (norm_eq_zero.mp hn.symm)
  have hrot_step : ∀ j : Fin 6,
      EuclideanGeometry.planarRot60 (p j) = p ⟨(j.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ := by
    intro j
    dsimp only [p]
    have hsucc : EuclideanGeometry.planarRot60 ((EuclideanGeometry.planarRot60^[j.val]) s₀) =
        (EuclideanGeometry.planarRot60^[j.val + 1]) s₀ :=
      (Function.iterate_succ_apply' EuclideanGeometry.planarRot60 j.val s₀).symm
    rw [hsucc]
    by_cases h5 : j.val = 5
    · rw [h5]; exact planarRot60_iter_six s₀
    · have hlt : j.val + 1 < 6 := by omega
      rw [Nat.mod_eq_of_lt hlt]
  have hp02 : p 0 + p 2 = p 1 := by
    dsimp only [p]
    change s₀ + (EuclideanGeometry.planarRot60^[2]) s₀ = EuclideanGeometry.planarRot60 s₀
    rw [planarRot60_iter_two]
    ext i; fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply] <;> ring
  have hp3 : p 3 = -p 0 := planarRot60_iter_three s₀
  have hp4 : p 4 = -p 1 := by
    change (EuclideanGeometry.planarRot60^[3 + 1]) s₀ = -(EuclideanGeometry.planarRot60^[1]) s₀
    rw [Function.iterate_add_apply, planarRot60_iter_three]
  have hp5 : p 5 = -p 2 := by
    change (EuclideanGeometry.planarRot60^[3 + 2]) s₀ = -(EuclideanGeometry.planarRot60^[2]) s₀
    rw [Function.iterate_add_apply, planarRot60_iter_three]
  let x : ℝ := ⟪p 0, u⟫_ℝ
  let y : ℝ := -⟪p 1, u⟫_ℝ
  let z : ℝ := ⟪p 2, u⟫_ℝ
  have hsum : x + y + z = 0 := by
    dsimp only [x, y, z]
    have h := congrArg (fun w ↦ ⟪w, u⟫_ℝ) hp02
    rw [inner_add_left] at h; linarith
  have hsq : x ^ 2 + y ^ 2 + z ^ 2 = (3 / 2) * (‖s₀‖ * ‖u‖) ^ 2 := by
    have h6 := sum_regularHexagon_inner_sq s₀ u
    rw [sum_regularHexagon hs₀, Fin.sum_univ_six] at h6
    change ⟪p 0, u⟫_ℝ ^ 2 + ⟪p 1, u⟫_ℝ ^ 2 + ⟪p 2, u⟫_ℝ ^ 2 +
        ⟪p 3, u⟫_ℝ ^ 2 + ⟪p 4, u⟫_ℝ ^ 2 + ⟪p 5, u⟫_ℝ ^ 2 = 3 * ‖s₀‖ ^ 2 * ‖u‖ ^ 2 at h6
    rw [hp3, hp4, hp5, inner_neg_left, inner_neg_left, inner_neg_left] at h6
    dsimp only [x, y, z]; nlinarith
  have hchoice := exists_adj_pair_le_neg_half hsum hsq (mul_nonneg (norm_nonneg s₀) (norm_nonneg u))
  have mk : ∀ j : Fin 6, ⟪p j, u⟫_ℝ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖ →
      ⟪p ⟨(j.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩, u⟫_ℝ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖ →
      ∃ s₄ ∈ regularHexagon s₀, EuclideanGeometry.planarRot60 s₄ ∈ regularHexagon s₀ ∧
        s₄ ≠ EuclideanGeometry.planarRot60 s₄ ∧ ⟪s₄, u⟫_ℝ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖ ∧
        ⟪EuclideanGeometry.planarRot60 s₄, u⟫_ℝ ≤ -(1 / 2) * ‖s₀‖ * ‖u‖ :=
    fun j h1 h2 ↦ ⟨p j, hp_mem j, hrot_step j ▸ hp_mem _, planarRot60_ne_self (hp_ne j), h1,
      hrot_step j ▸ h2⟩
  have hM : -(1 / 2) * (‖s₀‖ * ‖u‖) = -(1 / 2) * ‖s₀‖ * ‖u‖ := by ring
  rcases hchoice with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mk 0 (by linarith [h1, hM])
      (by change ⟪p 1, u⟫_ℝ ≤ _; dsimp only [y] at h2; linarith [h2, hM])
  · exact mk 1 (by dsimp only [y] at h1; linarith [h1, hM])
      (by change ⟪p 2, u⟫_ℝ ≤ _; linarith [h2, hM])
  · exact mk 2 (by linarith [h1, hM]) (by change ⟪p 3, u⟫_ℝ ≤ _; rw [hp3, inner_neg_left]; linarith)
  · exact mk 3 (by rw [hp3, inner_neg_left]; linarith)
      (by change ⟪p 4, u⟫_ℝ ≤ _; rw [hp4, inner_neg_left]; dsimp only [y] at h2; linarith)
  · exact mk 4 (by rw [hp4, inner_neg_left]; dsimp only [y] at h1; linarith)
      (by change ⟪p 5, u⟫_ℝ ≤ _; rw [hp5, inner_neg_left]; linarith)
  · exact mk 5 (by rw [hp5, inner_neg_left]; linarith) (by change ⟪p 0, u⟫_ℝ ≤ _; linarith)

private lemma lemmaC6_log_bound {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    (hρ_lo : muHat * α / Real.pi ≤ ρ) (hρ_hi : ρ ≤ rStar / Real.sqrt 3) :
    3 ≤ (1 / 2 - ρ ^ 2 / rStar ^ 2) *
      Real.exp ((Real.pi / α) * (Real.sqrt 3 * rStar * ρ - ρ ^ 2)) := by
  let a : ℝ := muHat * α / Real.pi
  let b : ℝ := rStar / Real.sqrt 3
  let K : ℝ := Real.pi / α
  have hK_pos : 0 < K := div_pos Real.pi_pos hα0
  have hK_ge : K0 ≤ K := by rw [K0_def]; exact div_le_div_of_nonneg_left Real.pi_pos.le hα0 hα
  have ha_pos : 0 < a := div_pos (mul_pos muHat_pos hα0) Real.pi_pos
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_pos : 0 < rStar ^ 2 := sq_pos_of_pos rStar_pos
  have hden_pos : ∀ t ∈ Set.Icc a b, 0 < 1 / 2 - t ^ 2 / rStar ^ 2 := fun t ht ↦ by
    have ht_nn : 0 ≤ t := le_trans ha_pos.le ht.1
    have ht_sq : t ^ 2 ≤ rStar ^ 2 / 3 := by
      have h := pow_le_pow_left₀ ht_nn ht.2 2
      rwa [div_pow, Real.sq_sqrt (by norm_num)] at h
    have hdiv : t ^ 2 / rStar ^ 2 ≤ 1 / 3 := (div_le_iff₀ hr2_pos).mpr (by linarith)
    linarith
  let g : ℝ → ℝ := fun t ↦
    Real.log (1 / 2 - t ^ 2 / rStar ^ 2) + K * (Real.sqrt 3 * rStar * t - t ^ 2) - Real.log 3
  let g' : ℝ → ℝ := fun t ↦
    (-2 * t / rStar ^ 2) / (1 / 2 - t ^ 2 / rStar ^ 2) + K * (Real.sqrt 3 * rStar - 2 * t)
  let g'' : ℝ → ℝ := fun t ↦
    -((2 / rStar ^ 2) * (1 / 2 + t ^ 2 / rStar ^ 2)) / (1 / 2 - t ^ 2 / rStar ^ 2) ^ 2 - 2 * K
  have hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hq : HasDerivAt (fun x ↦ 1 / 2 - x ^ 2 / rStar ^ 2) (-2 * t / rStar ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).div_const (rStar ^ 2)).const_sub (1 / 2 : ℝ)
      exact h.congr_deriv (by ring)
    have hlog := hq.log (hden_pos t ht).ne'
    have hpoly : HasDerivAt (fun x ↦ K * (Real.sqrt 3 * rStar * x - x ^ 2))
        (K * (Real.sqrt 3 * rStar - 2 * t)) t := by
      have h := (((hasDerivAt_id t).const_mul (Real.sqrt 3 * rStar)).sub
        (hasDerivAt_pow 2 t)).const_mul K
      exact h.congr_deriv (by ring)
    exact ((hlog.add hpoly).sub_const (Real.log 3)).congr_deriv (by dsimp only [g'])
  have hg'' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hd_ne : 1 / 2 - t ^ 2 / rStar ^ 2 ≠ 0 := (hden_pos t ht).ne'
    have hnum : HasDerivAt (fun x ↦ -2 * x / rStar ^ 2) (-2 / rStar ^ 2) t := by
      have h := ((hasDerivAt_id t).const_mul (-2 : ℝ)).div_const (rStar ^ 2)
      exact h.congr_deriv (by ring)
    have hden : HasDerivAt (fun x ↦ 1 / 2 - x ^ 2 / rStar ^ 2) (-2 * t / rStar ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).div_const (rStar ^ 2)).const_sub (1 / 2 : ℝ)
      exact h.congr_deriv (by ring)
    have hdiv := hnum.div hden hd_ne
    have hlin : HasDerivAt (fun x ↦ K * (Real.sqrt 3 * rStar - 2 * x)) (-2 * K) t := by
      have h := (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (Real.sqrt 3 * rStar)).const_mul K
      exact h.congr_deriv (by ring)
    exact (hdiv.add hlin).congr_deriv (by
      dsimp only [g'']
      field_simp [hd_ne, rStar_ne_zero]
      ring)
  have hg''_np : ∀ t ∈ Set.Icc a b, g'' t ≤ 0 := fun t ht ↦ by
    dsimp only [g'']
    have h1 : 0 ≤ (2 / rStar ^ 2) * (1 / 2 + t ^ 2 / rStar ^ 2) /
        (1 / 2 - t ^ 2 / rStar ^ 2) ^ 2 := by positivity [hden_pos t ht]
    rw [neg_div]; linarith
  have hga : 0 ≤ g a := by
    have hlow := lemmaC6_endpoint_low
    have hcoef_pos_bar : 0 < 1 / 2 - muHat ^ 2 * alphaBar ^ 2 / (Real.pi ^ 2 * rStar ^ 2) := by
      by_contra hnp
      push Not at hnp
      have hle0 : (1 / 2 - muHat ^ 2 * alphaBar ^ 2 / (Real.pi ^ 2 * rStar ^ 2)) *
          Real.exp (Real.sqrt 3 * rStar * muHat - muHat ^ 2 * alphaBar / Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnp (Real.exp_pos _).le
      linarith
    have hcoef_le : 1 / 2 - muHat ^ 2 * alphaBar ^ 2 / (Real.pi ^ 2 * rStar ^ 2) ≤
        1 / 2 - a ^ 2 / rStar ^ 2 := by
      have ha_sq : a ^ 2 / rStar ^ 2 = muHat ^ 2 * α ^ 2 / (Real.pi ^ 2 * rStar ^ 2) := by
        dsimp only [a]; field_simp [Real.pi_pos.ne', rStar_ne_zero]
      rw [ha_sq]
      have hα_sq : α ^ 2 ≤ alphaBar ^ 2 := pow_le_pow_left₀ hα0.le hα 2
      have hdiv : muHat ^ 2 * α ^ 2 / (Real.pi ^ 2 * rStar ^ 2) ≤
          muHat ^ 2 * alphaBar ^ 2 / (Real.pi ^ 2 * rStar ^ 2) := by gcongr
      linarith
    have hexp_le : Real.sqrt 3 * rStar * muHat - muHat ^ 2 * alphaBar / Real.pi ≤
        K * (Real.sqrt 3 * rStar * a - a ^ 2) := by
      have heq : K * (Real.sqrt 3 * rStar * a - a ^ 2) =
          Real.sqrt 3 * rStar * muHat - muHat ^ 2 * α / Real.pi := by
        dsimp only [K, a]; field_simp [Real.pi_pos.ne', hα0.ne']
      rw [heq]
      have hdiv : muHat ^ 2 * α / Real.pi ≤ muHat ^ 2 * alphaBar / Real.pi := by gcongr
      linarith
    have hFa : 3 < (1 / 2 - a ^ 2 / rStar ^ 2) * Real.exp (K * (Real.sqrt 3 * rStar * a - a ^ 2)) :=
      lt_of_lt_of_le hlow (mul_le_mul hcoef_le (Real.exp_le_exp.mpr hexp_le)
        (Real.exp_pos _).le (le_trans hcoef_pos_bar.le hcoef_le))
    have hlog := Real.log_le_log (by norm_num) hFa.le
    rw [Real.log_mul (hden_pos a ⟨le_rfl, hρ_lo.trans hρ_hi⟩).ne' (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    dsimp only [g]; linarith
  have hgb : 0 ≤ g b := by
    have hhigh := lemmaC6_endpoint_high
    have hb_coef : 1 / 2 - b ^ 2 / rStar ^ 2 = 1 / 6 := by
      dsimp only [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]
      field_simp [rStar_ne_zero]; ring
    have hb_arg : Real.sqrt 3 * rStar * b - b ^ 2 = 4 / (3 * Real.sqrt 3) := by
      dsimp only [b]
      have h1 : Real.sqrt 3 * rStar * (rStar / Real.sqrt 3) = rStar ^ 2 := by
        field_simp [h3_pos.ne']
      have h2 : (rStar / Real.sqrt 3) ^ 2 = rStar ^ 2 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
      rw [h1, h2, show rStar ^ 2 - rStar ^ 2 / 3 = (2 / 3) * rStar ^ 2 by ring, rStar_sq]
      field_simp [h3_pos.ne']; ring
    have hFb : 3 < (1 / 2 - b ^ 2 / rStar ^ 2) *
        Real.exp (K * (Real.sqrt 3 * rStar * b - b ^ 2)) := by
      rw [hb_coef, hb_arg]
      refine lt_of_lt_of_le hhigh ?_
      have hmul : K0 * (4 / (3 * Real.sqrt 3)) ≤ K * (4 / (3 * Real.sqrt 3)) :=
        mul_le_mul_of_nonneg_right hK_ge (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (by norm_num)
    have hlog := Real.log_le_log (by norm_num) hFb.le
    rw [Real.log_mul (hden_pos b ⟨hρ_lo.trans hρ_hi, le_rfl⟩).ne' (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    dsimp only [g]; linarith
  have hmain := nonneg_of_concave_on_Icc hg' hg'' hg''_np hga hgb ρ ⟨hρ_lo, hρ_hi⟩
  have hlog3 : Real.log 3 ≤ Real.log ((1 / 2 - ρ ^ 2 / rStar ^ 2) *
      Real.exp (K * (Real.sqrt 3 * rStar * ρ - ρ ^ 2))) := by
    rw [Real.log_mul (hden_pos ρ ⟨hρ_lo, hρ_hi⟩).ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [g] at hmain; linarith
  have hexp := Real.exp_le_exp.mpr hlog3
  rwa [Real.exp_log (by norm_num), Real.exp_log
    (mul_pos (hden_pos ρ ⟨hρ_lo, hρ_hi⟩) (Real.exp_pos _))] at hexp

/-- Lemma C.6 (`lem:HigherShellsularge`): for `0 < α ≤ alphaBar`, unit `v`, `u ∈ hexVoronoiCell`,
`muHat ≤ (π / α) * ‖u‖`, and any higher shell `regularHexagon s₀` with `rStarSecond ≤ ‖s₀‖`,
`3 * ‖s₀‖² * exp (-(π / α) * ‖s₀‖²) ≤ ∑ s ∈ regularHexagon s₀, ⟪s + u, v⟫² exp (-(π / α) ‖s + u‖²)`.
-/
theorem sum_higherShell_ge_u_large {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hexVoronoiCell) (hu_large : muHat ≤ (Real.pi / α) * ‖u‖)
    {s₀ : EuclideanSpace ℝ (Fin 2)} (hs₀ : rStarSecond ≤ ‖s₀‖) :
    3 * ‖s₀‖ ^ 2 * Real.exp (-(Real.pi / α) * ‖s₀‖ ^ 2) ≤
      ∑ s ∈ regularHexagon s₀,
        ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) := by
  let r : ℝ := ‖s₀‖
  let ρ : ℝ := ‖u‖
  let K : ℝ := Real.pi / α
  have hr_pos : 0 < r := lt_of_lt_of_le rStarSecond_pos hs₀
  have hs₀_ne : s₀ ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hK_pos : 0 < K := div_pos Real.pi_pos hα0
  obtain ⟨s₄, hs₄_mem, hs₅_mem, hne, hdot₄, hdot₅⟩ := exists_adj_hex_inner_le hs₀_ne u
  let s₅ : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarRot60 s₄
  have hs₄_norm : ‖s₄‖ = r := norm_of_mem_regularHexagon hs₄_mem
  have hs₅_norm : ‖s₅‖ = r := norm_of_mem_regularHexagon hs₅_mem
  have hpair_le : ⟪s₄ + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s₄ + u‖ ^ 2) +
        ⟪s₅ + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s₅ + u‖ ^ 2) ≤
      ∑ s ∈ regularHexagon s₀, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s + u‖ ^ 2) := by
    have hsum2 : ∑ s ∈ ({s₄, s₅} : Finset (EuclideanSpace ℝ (Fin 2))),
          ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s + u‖ ^ 2) =
        ⟪s₄ + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s₄ + u‖ ^ 2) +
          ⟪s₅ + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s₅ + u‖ ^ 2) := Finset.sum_pair hne
    rw [← hsum2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun s _ _ ↦ by positivity)
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hs₄_mem
    · rw [Finset.mem_singleton.mp hs]; exact hs₅_mem
  have hexp_ge : ∀ {s : EuclideanSpace ℝ (Fin 2)}, ‖s‖ = r → ⟪s, u⟫_ℝ ≤ -(1 / 2) * r * ρ →
      Real.exp (-K * r ^ 2 + K * (r * ρ - ρ ^ 2)) ≤ Real.exp (-K * ‖s + u‖ ^ 2) := by
    intro s hsn hsd
    refine Real.exp_le_exp.mpr ?_
    have hsq : ‖s + u‖ ^ 2 = r ^ 2 + 2 * ⟪s, u⟫_ℝ + ρ ^ 2 := by rw [norm_add_sq_real, hsn]
    rw [hsq]; nlinarith
  have htwo_ge : (r ^ 2 * (1 / 2) - 3 * ρ ^ 2) * Real.exp (-K * r ^ 2 + K * (r * ρ - ρ ^ 2)) ≤
      ⟪s₄ + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s₄ + u‖ ^ 2) +
        ⟪s₅ + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s₅ + u‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left (hexp_ge hs₄_norm hdot₄) (sq_nonneg ⟪s₄ + u, v⟫_ℝ)
    have h2 := mul_le_mul_of_nonneg_left (hexp_ge hs₅_norm hdot₅) (sq_nonneg ⟪s₅ + u, v⟫_ℝ)
    have hquad := sum_adj_hex_inner_sq_ge (s₄ := s₄) hv u
    rw [hs₄_norm] at hquad
    have hmul := mul_le_mul_of_nonneg_right hquad
      (Real.exp_pos (-K * r ^ 2 + K * (r * ρ - ρ ^ 2))).le
    linarith
  have hρ_lo : muHat * α / Real.pi ≤ ρ := by
    rw [div_le_iff₀ Real.pi_pos]
    have h := mul_le_mul_of_nonneg_right hu_large hα0.le
    rw [mul_assoc, mul_comm ‖u‖ α, ← mul_assoc, div_mul_cancel₀ _ hα0.ne'] at h
    dsimp only [ρ]; linarith
  have hρ_hi : ρ ≤ rStar / Real.sqrt 3 := norm_le_of_mem_hexVoronoiCell hu
  have hr_sq : 3 * rStar ^ 2 ≤ r ^ 2 := by
    rw [← rStarSecond_sq]; exact pow_le_pow_left₀ rStarSecond_pos.le hs₀ 2
  have hcoef_ge : 1 / 2 - ρ ^ 2 / rStar ^ 2 ≤ 1 / 2 - 3 * ρ ^ 2 / r ^ 2 := by
    have hdiv : 3 * ρ ^ 2 / r ^ 2 ≤ ρ ^ 2 / rStar ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hr_pos) (sq_pos_of_pos rStar_pos)]
      nlinarith [sq_nonneg ρ]
    linarith
  have hcoef_nn : 0 ≤ 1 / 2 - ρ ^ 2 / rStar ^ 2 := by
    have hρ_sq : ρ ^ 2 ≤ rStar ^ 2 / 3 := by
      have h := pow_le_pow_left₀ (norm_nonneg u) hρ_hi 2
      rwa [div_pow, Real.sq_sqrt (by norm_num)] at h
    have hdiv : ρ ^ 2 / rStar ^ 2 ≤ 1 / 3 :=
      (div_le_iff₀ (sq_pos_of_pos rStar_pos)).mpr (by linarith)
    linarith
  have harg_ge : Real.sqrt 3 * rStar * ρ - ρ ^ 2 ≤ r * ρ - ρ ^ 2 := by
    have hr' : Real.sqrt 3 * rStar ≤ r := by rw [mul_comm, ← rStarSecond_def]; exact hs₀
    nlinarith [norm_nonneg u]
  have hF_ge : 3 ≤ (1 / 2 - 3 * ρ ^ 2 / r ^ 2) * Real.exp (K * (r * ρ - ρ ^ 2)) :=
    (lemmaC6_log_bound hα0 hα hρ_lo hρ_hi).trans
      (mul_le_mul hcoef_ge (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg_ge hK_pos.le))
        (Real.exp_pos _).le (le_trans hcoef_nn hcoef_ge))
  have hscale : 3 * r ^ 2 * Real.exp (-K * r ^ 2) ≤
      (r ^ 2 * (1 / 2) - 3 * ρ ^ 2) * Real.exp (-K * r ^ 2 + K * (r * ρ - ρ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hF_ge (show 0 ≤ r ^ 2 * Real.exp (-K * r ^ 2) by
      positivity)
    have hrhs : r ^ 2 * Real.exp (-K * r ^ 2) *
          ((1 / 2 - 3 * ρ ^ 2 / r ^ 2) * Real.exp (K * (r * ρ - ρ ^ 2))) =
        (r ^ 2 * (1 / 2) - 3 * ρ ^ 2) * Real.exp (-K * r ^ 2 + K * (r * ρ - ρ ^ 2)) := by
      rw [Real.exp_add]
      have heq : r ^ 2 * (1 / 2 - 3 * ρ ^ 2 / r ^ 2) = r ^ 2 * (1 / 2) - 3 * ρ ^ 2 := by
        field_simp [hr_pos.ne']
      calc r ^ 2 * Real.exp (-K * r ^ 2) *
            ((1 / 2 - 3 * ρ ^ 2 / r ^ 2) * Real.exp (K * (r * ρ - ρ ^ 2)))
          = r ^ 2 * (1 / 2 - 3 * ρ ^ 2 / r ^ 2) *
              (Real.exp (-K * r ^ 2) * Real.exp (K * (r * ρ - ρ ^ 2))) := by ring
        _ = (r ^ 2 * (1 / 2) - 3 * ρ ^ 2) *
              (Real.exp (-K * r ^ 2) * Real.exp (K * (r * ρ - ρ ^ 2))) := by rw [heq]
    linarith
  exact (hscale.trans htwo_ge).trans hpair_le

end LemmaC6

/-! ### Combined higher-shell bound, small-`α` coercivity, and Proposition 2.8 -/

section Proposition28

/-- Combined higher-shell lower bound (`HighShellsBig`) in the small-`α` regime `0 < α ≤ alphaBar`:
combines Lemma C.5 and Lemma C.6 for all unit `v`, `u ∈ hexVoronoiCell`, and `rStarSecond ≤ ‖s₀‖`.
-/
theorem sum_higherShell_ge_small_alpha {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hexVoronoiCell) {s₀ : EuclideanSpace ℝ (Fin 2)} (hs₀ : rStarSecond ≤ ‖s₀‖) :
    3 * ‖s₀‖ ^ 2 * Real.exp (-(Real.pi / α) * ‖s₀‖ ^ 2) ≤
      ∑ s ∈ regularHexagon s₀,
        ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) := by
  rcases le_total ((Real.pi / α) * ‖u‖) muHat with hus | hul
  · exact sum_higherShell_ge_u_small hα0 hα hv hus hs₀
  · exact sum_higherShell_ge_u_large hα0 hα hv hu hul hs₀

private noncomputable def firstHexShellSub : Finset hexSubmodule :=
  firstHexShell.attach.map
    ⟨fun s : {x // x ∈ firstHexShell} ↦ (⟨s.1, (mem_firstHexShell_iff.mp s.2).1⟩ : hexSubmodule),
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : hexSubmodule ↦ (x : EuclideanSpace ℝ (Fin 2))) h)⟩

private lemma mem_firstHexShellSub_iff (x : hexSubmodule) :
    x ∈ firstHexShellSub ↔ (x : EuclideanSpace ℝ (Fin 2)) ∈ firstHexShell := by
  simp only [firstHexShellSub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro hx; exact ⟨(x : EuclideanSpace ℝ (Fin 2)), hx, Subtype.ext rfl⟩

private lemma zero_not_mem_firstHexShellSub : (0 : hexSubmodule) ∉ firstHexShellSub := by
  rw [mem_firstHexShellSub_iff, mem_firstHexShell_iff]
  rintro ⟨_, hnorm⟩
  change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = rStar at hnorm
  rw [norm_zero] at hnorm
  exact rStar_ne_zero hnorm.symm

private noncomputable def coreHexSub : Finset hexSubmodule :=
  insert 0 firstHexShellSub

private lemma mem_coreHexSub_iff (x : hexSubmodule) :
    x ∈ coreHexSub ↔ x = 0 ∨ (x : EuclideanSpace ℝ (Fin 2)) ∈ firstHexShell := by
  simp only [coreHexSub, Finset.mem_insert, mem_firstHexShellSub_iff]

private lemma sum_coreHexSub (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∑ x ∈ coreHexSub, F (x : EuclideanSpace ℝ (Fin 2)) = F 0 + ∑ s ∈ firstHexShell, F s := by
  rw [coreHexSub, Finset.sum_insert zero_not_mem_firstHexShellSub, firstHexShellSub, Finset.sum_map]
  exact congrArg (F 0 + ·) (Finset.sum_attach firstHexShell F)

private noncomputable def highHexShellRotMap (n : ℕ)
    (x : {x : hexSubmodule // x ∉ coreHexSub}) : {x : hexSubmodule // x ∉ coreHexSub} :=
  let v' : EuclideanSpace ℝ (Fin 2) := (EuclideanGeometry.planarRot60^[n]) (x.1 : _)
  have hv'_mem : v' ∈ hexSubmodule := planarRot60_iter_mem_hexSubmodule n x.1.2
  have hv'_norm : ‖v'‖ = ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ := planarRot60_iter_norm n _
  ⟨⟨v', hv'_mem⟩, by
    rw [mem_coreHexSub_iff]
    rintro (h0 | hfs)
    · have hval0 : v' = 0 := congrArg Subtype.val h0
      rw [hval0, norm_zero] at hv'_norm
      exact x.2 ((mem_coreHexSub_iff x.1).mpr
        (Or.inl (Subtype.ext (norm_eq_zero.mp hv'_norm.symm))))
    · apply x.2
      rw [mem_coreHexSub_iff]
      exact Or.inr (mem_firstHexShell_iff.mpr ⟨x.1.2, hv'_norm ▸ (mem_firstHexShell_iff.mp hfs).2⟩)⟩

private noncomputable def highHexShellRotEquiv (j : Fin 6) :
    {x : hexSubmodule // x ∉ coreHexSub} ≃ {x : hexSubmodule // x ∉ coreHexSub} where
  toFun := highHexShellRotMap j.val
  invFun := highHexShellRotMap ((6 - j.val) % 6)
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    change (EuclideanGeometry.planarRot60^[(6 - j.val) % 6])
      ((EuclideanGeometry.planarRot60^[j.val]) (x.1 : _)) = (x.1 : _)
    rw [← Function.iterate_add_apply]
    have hj : j.val < 6 := j.2
    rcases (show (6 - j.val) % 6 + j.val = 0 ∨ (6 - j.val) % 6 + j.val = 6 by omega) with h0 | h6
    · rw [h0]; rfl
    · rw [h6]; exact planarRot60_iter_six _
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext
    change (EuclideanGeometry.planarRot60^[j.val])
      ((EuclideanGeometry.planarRot60^[(6 - j.val) % 6]) (x.1 : _)) = (x.1 : _)
    rw [← Function.iterate_add_apply]
    have hj : j.val < 6 := j.2
    rcases (show j.val + (6 - j.val) % 6 = 0 ∨ j.val + (6 - j.val) % 6 = 6 by omega) with h0 | h6
    · rw [h0]; rfl
    · rw [h6]; exact planarRot60_iter_six _

private lemma coe_highHexShellRotEquiv (j : Fin 6) (x : {x : hexSubmodule // x ∉ coreHexSub}) :
    ((highHexShellRotEquiv j x).1 : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanGeometry.planarRot60^[j.val]) (x.1 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Small-`α` coercivity of the full lattice sum `psiSum`: for all `0 < α ≤ alphaBar`, unit `v`,
and `u ∈ hexVoronoiCell`,
`(1 / 100) * ‖u‖² * exp (-(π / α) * r_*²) ≤ psiSum α v u - psiSum α v 0`. -/
theorem psiSum_sub_zero_ge_small_alpha {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hexVoronoiCell) :
    (1 / 100 : ℝ) * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiSum α v u - psiSum α v 0 := by
  let Fu : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪x + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖x + u‖ ^ 2)
  let F0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪x, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖x‖ ^ 2)
  let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Fu x - F0 x
  have hFu_summ : Summable fun x : hexSubmodule ↦ Fu (x : _) := summable_psiSum_term hα0 v u
  have hF0_summ : Summable fun x : hexSubmodule ↦ F0 (x : _) := by
    simpa only [F0, add_zero] using summable_psiSum_term hα0 v 0
  have hD_summ : Summable fun x : hexSubmodule ↦ D (x : _) := hFu_summ.sub hF0_summ
  have hdiff_eq : psiSum α v u - psiSum α v 0 = ∑' x : hexSubmodule, D (x : _) := by
    rw [psiSum_def, psiSum_def]
    simpa only [Fu, F0, D, add_zero] using (hFu_summ.tsum_sub hF0_summ).symm
  have hsplit := hD_summ.sum_add_tsum_subtype_compl coreHexSub
  have hcore : ∑ x ∈ coreHexSub, D (x : _) = psiFirstShell α v u - psiFirstShell α v 0 := by
    simp only [D, Finset.sum_sub_distrib, sum_coreHexSub, psiFirstShell_def]
    simp only [Fu, F0, zero_add, add_zero]
  let S := {x : hexSubmodule // x ∉ coreHexSub}
  have hS_summ : Summable fun x : S ↦ D (x.1 : _) := hD_summ.comp_injective Subtype.val_injective
  have h6 : 6 * ∑' x : S, D (x.1 : _) =
      ∑' x : S, ∑ s ∈ regularHexagon (x.1 : EuclideanSpace ℝ (Fin 2)), D s := by
    have hconst : ∀ j : Fin 6,
        ∑' x : S, D ((highHexShellRotEquiv j x).1 : _) = ∑' x : S, D (x.1 : _) :=
      fun j ↦ (highHexShellRotEquiv j).tsum_eq (fun x : S ↦ D (x.1 : _))
    have hsum_j : 6 * ∑' x : S, D (x.1 : _) =
        ∑ j : Fin 6, ∑' x : S, D ((highHexShellRotEquiv j x).1 : _) := by
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hsumm_j : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
        Summable fun x : S ↦ D ((highHexShellRotEquiv j x).1 : _) :=
      fun j _ ↦ hS_summ.comp_injective (highHexShellRotEquiv j).injective
    rw [hsum_j, ← Summable.tsum_finsetSum hsumm_j]
    congr 1; ext x
    simp_rw [coe_highHexShellRotEquiv]
    have hx_ne : (x.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦
      x.2 ((mem_coreHexSub_iff x.1).mpr (Or.inl (Subtype.ext h0)))
    exact (sum_regularHexagon hx_ne D).symm
  have htail_nn : 0 ≤ ∑' x : S, D (x.1 : _) := by
    have hnn6 : 0 ≤ 6 * ∑' x : S, D (x.1 : _) := by
      rw [h6]
      refine tsum_nonneg fun x ↦ ?_
      have hx_ne : (x.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦
        x.2 ((mem_coreHexSub_iff x.1).mpr (Or.inl (Subtype.ext h0)))
      have hx_nfs : (x.1 : EuclideanSpace ℝ (Fin 2)) ∉ firstHexShell := fun hfs ↦
        x.2 ((mem_coreHexSub_iff x.1).mpr (Or.inr hfs))
      have hnorm : rStarSecond ≤ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ :=
        rStarSecond_le_norm_of_not_mem_firstHexShell x.1.2 hx_ne hx_nfs
      have hF0_sum : ∑ s ∈ regularHexagon (x.1 : EuclideanSpace ℝ (Fin 2)), F0 s =
          3 * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
            Real.exp (-(Real.pi / α) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
        have hfac : ∑ s ∈ regularHexagon (x.1 : EuclideanSpace ℝ (Fin 2)), F0 s =
            (∑ s ∈ regularHexagon (x.1 : EuclideanSpace ℝ (Fin 2)), ⟪s, v⟫_ℝ ^ 2) *
              Real.exp (-(Real.pi / α) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s hs ↦ by
            dsimp only [F0]; rw [norm_of_mem_regularHexagon hs]
        rw [hfac, sum_regularHexagon_inner_sq, hv, one_pow, mul_one]
      have hge := sum_higherShell_ge_small_alpha hα0 hα hv hu hnorm
      simp only [D, Finset.sum_sub_distrib, hF0_sum]
      linarith
    linarith
  have hfirst := psiFirstShell_sub_zero_ge_small_alpha hα0 hα hv hu
  rw [hdiff_eq, ← hsplit, hcore]
  linarith

/-- Proposition 2.8 (`prop:minimality`): for any fixed cutoff `α_max`, there exists `c > 0` such
that for all `α ∈ (0, α_max]`, all unit `v ∈ ℝ²`, and all `u ∈ hexVoronoiCell`,
`c * ‖u‖² * exp (-(π / α) * r_*²) ≤ psiSum α v u - psiSum α v 0`. -/
theorem psiSum_sub_zero_ge (α_max : ℝ) :
    ∃ c > 0, ∀ α, 0 < α → α ≤ α_max →
      ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        ∀ u ∈ hexVoronoiCell,
          c * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
            psiSum α v u - psiSum α v 0 := by
  obtain ⟨c₂, hc₂, hlarge⟩ := psiSum_sub_zero_ge_large_alpha α_max
  refine ⟨min (1 / 100) c₂, lt_min (by norm_num) hc₂, fun α hα0 hα_hi v hv u hu ↦ ?_⟩
  have hnn : 0 ≤ ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) := by positivity
  rcases le_total α alphaBar with hsmall | hbig
  · calc min (1 / 100) c₂ * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2)
        ≤ (1 / 100) * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
          have := min_le_left (1 / 100 : ℝ) c₂; nlinarith
      _ ≤ psiSum α v u - psiSum α v 0 := psiSum_sub_zero_ge_small_alpha hα0 hsmall hv hu
  · calc min (1 / 100) c₂ * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2)
        ≤ c₂ * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
          have := min_le_right (1 / 100 : ℝ) c₂; nlinarith
      _ ≤ psiSum α v u - psiSum α v 0 := hlarge α hbig hα_hi v hv u hu

/-- Dual-lattice counterpart of Proposition 2.8 (Remark after `prop:minimality`): for any fixed
cutoff `α_max`, there exists `c > 0` such that for all `α ∈ (0, α_max]`, all unit `v ∈ ℝ²`, and
all `ω ∈ dualVoronoiCell`,
`c * ‖ω‖² * exp (-(π / α) * r_*²) ≤ psiDualSum α v ω - psiDualSum α v 0`. -/
theorem psiDualSum_sub_zero_ge (α_max : ℝ) :
    ∃ c > 0, ∀ α, 0 < α → α ≤ α_max →
      ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        ∀ ω ∈ dualVoronoiCell,
          c * ‖ω‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
            psiDualSum α v ω - psiDualSum α v 0 := by
  obtain ⟨c, hc, hbound⟩ := psiSum_sub_zero_ge α_max
  refine ⟨c, hc, fun α hα0 hα_hi v hv ω hω ↦ ?_⟩
  rw [psiDualSum_eq_psiSum, psiDualSum_eq_psiSum, map_zero]
  have hv' : ‖planarRot90.symm v‖ = 1 := by rw [planarRot90.symm.norm_map, hv]
  have hω' : planarRot90.symm ω ∈ hexVoronoiCell := mem_dualVoronoiCell_iff.mp hω
  have hres := hbound α hα0 hα_hi (planarRot90.symm v) hv' (planarRot90.symm ω) hω'
  rwa [planarRot90.symm.norm_map] at hres

end Proposition28

end Papers.arxiv_2511_03353
