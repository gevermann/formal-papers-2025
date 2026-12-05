module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ariel Elperin and Aryeh Kontorovich,
"Bounded variation separates weak and strong average Lipschitz", arXiv:2506.16930 (v1),
https://arxiv.org/abs/2506.16930v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2506_16930/README.md.
-/

public import Papers.arxiv_2506_16930.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Strict Separation Witnesses and Lemma 3 for Average Lipschitz Classes on $[0, 1]$

This module formalizes the strict separation witnesses for Theorem 1.1,
Lemma 3, and the Remark witness $g(x) = x \sin(1/x)$ from Section 2.2 of
Ariel Elperin and Aryeh Kontorovich, *"Bounded variation separates weak and strong average
Lipschitz"* (`arXiv:2506.16930v1`), under standard Lean axioms.

## Main declarations

* `localSlope_stepHalf_ge`, `strongAvgSmoothness_stepHalf`,
  `stepHalf_mem_boundedVariationClass_diff_strongAvgLipschitzClass`,
  `strongAvgLipschitzClass_ne_boundedVariationClass`: the step function
  $\mathbf{1}_{[x > 1/2]}$ lies in $\mathrm{BV} \setminus \overline{\mathrm{Lip}}^{\mathsf{s}}$.
* `altHarmonicSum`, `altHarmonicPiecewise`, `range_altHarmonicPiecewise_subset_Icc`,
  `variation_altHarmonicPiecewise`, `weakAvgSmoothness_altHarmonicPiecewise_le_two`,
  `lemma_strict`, `altHarmonicPiecewise_mem_weakAvgLipschitzClass_diff_boundedVariationClass`,
  `boundedVariationClass_ne_weakAvgLipschitzClass`, `strict_separation_witnesses`:
  Lemma 3 and the strict separation witnesses for Theorem 1.1
  ($\overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \mathrm{BV} \subsetneq
  \overline{\mathrm{Lip}}^{\mathsf{w}}$).
* `xSinInv`, `variation_xSinInv`, `weakAvgSmoothness_xSinInv_le_four`,
  `weakAvgSmoothness_xSinInv_lt_top`,
  `xSinInv_mem_weakAvgLipschitzClass_diff_boundedVariationClass`: the Remark witness
  $g(x) = x \sin(1/x)$ (extended by $g(0) = 0$), satisfying $V(g) = \infty$ and
  $\|g\|_{\mathrm{W}} < \infty$.

## Source correspondence

Corresponds to Section 1 (`\label{thm:main}`, lines 389–392) and Section 2.2 (lines 571–606) of
`Ariel-aa.tex` (`arXiv:2506.16930v1`):

* Lines 574–576 (first separation in `\label{thm:main}`): `strongAvgSmoothness_stepHalf`,
  `stepHalf_mem_boundedVariationClass_diff_strongAvgLipschitzClass`,
  `strongAvgLipschitzClass_ne_boundedVariationClass`.
* Lemma 3 (`\label{strict}`, lines 578–602): `altHarmonicPiecewise`,
  `range_altHarmonicPiecewise_subset_Icc`, `variation_altHarmonicPiecewise`,
  `weakAvgSmoothness_altHarmonicPiecewise_le_two`, `lemma_strict`,
  `altHarmonicPiecewise_mem_weakAvgLipschitzClass_diff_boundedVariationClass`,
  `boundedVariationClass_ne_weakAvgLipschitzClass`, `strict_separation_witnesses`.
* Remark (lines 604–605): `xSinInv`, `variation_xSinInv`, `weakAvgSmoothness_xSinInv_lt_top`,
  `xSinInv_mem_weakAvgLipschitzClass_diff_boundedVariationClass`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2506_16930

/-! ### Private Harmonic-Series Divergence Helpers -/

private lemma harmonic_two_pow_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ m),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (show 2 ^ m + j + 1 ≤ 2 ^ (m + 1) by rw [pow_succ']; omega)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hval : ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 / 2 := by
        have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
          push_cast [pow_succ']; ring
        rw [hpow]
        have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    push_cast at htail ⊢
    linarith

private lemma harmonic_sum_ge_of_pow_le {M N : ℕ} (hMN : 2 ^ M ≤ N) :
    1 + (M : ℝ) / 2 ≤ ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) :=
  (harmonic_two_pow_ge M).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
      fun _ _ _ ↦ by positivity)

private lemma variation_eq_top_of_strictAnti_oscillation {f : I → ℝ} (seq : ℕ → I) {c : ℝ}
    (hc : 0 < c) (hpos : ∀ k : ℕ, 0 < seq k) (hanti : StrictAnti seq)
    (hstep : ∀ k : ℕ, c / ((k : ℝ) + 2) ≤ |f (seq k) - f (seq (k + 1))|) :
    variation f = ⊤ := by
  rw [variation_eq_iSup_strictMono, eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun N ↦ ?_
  let M : ℕ := 2 * (Nat.ceil ((N : ℝ) / c) + 1) + 2
  let K : ℕ := 2 ^ M + 1
  have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  let pt : ℕ → I := fun i ↦ if i = 0 then 0 else seq (K - i)
  let x : Fin (K + 1) → I := fun i ↦ pt i.val
  have hx0 : x 0 = 0 := by simp [x, pt]
  have hpt_strict : ∀ i : ℕ, i < K → pt i < pt (i + 1) := by
    intro i hi
    dsimp [pt]
    split_ifs with h0
    · exact hpos _
    · exact hanti (by omega)
  have hx_strict : StrictMono x :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ hpt_strict i.val i.isLt
  have hpart :
      (∑ k ∈ Finset.range (2 ^ M), ENNReal.ofReal (c / ((k : ℝ) + 2))) ≤
        ∑ i : Fin K, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| := by
    have hsum_eq :
        (∑ i : Fin K, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)|) =
          ∑ i ∈ Finset.range K, ENNReal.ofReal |f (pt (i + 1)) - f (pt i)| := by
      rw [← Fin.sum_univ_eq_sum_range]; rfl
    have hsplit := Finset.sum_range_succ'
      (fun i ↦ ENNReal.ofReal |f (pt (i + 1)) - f (pt i)|) (2 ^ M)
    rw [hsum_eq, show K = 2 ^ M + 1 from rfl, hsplit]
    refine le_add_of_le_of_nonneg ?_ bot_le
    conv_rhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    let idx : ℕ := 2 ^ M - 1 - k
    have hk1 : K - (idx + 1) = k + 1 := by dsimp [K, idx]; omega
    have hk2 : K - (idx + 2) = k := by dsimp [K, idx]; omega
    have hpt1 : pt (idx + 1) = seq (k + 1) := by dsimp [pt]; simp only [hk1]
    have hpt2 : pt (idx + 2) = seq k := by dsimp [pt]; simp only [hk2]
    rw [hpt1, hpt2]
    exact ENNReal.ofReal_le_ofReal (hstep k)
  have hharm : (N : ℝ≥0∞) ≤
      ∑ k ∈ Finset.range (2 ^ M), ENNReal.ofReal (c / ((k : ℝ) + 2)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfactor :
        (∑ k ∈ Finset.range (2 ^ M), c / ((k : ℝ) + 2)) =
          c * ∑ k ∈ Finset.range (2 ^ M), (1 : ℝ) / ((k : ℝ) + 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hshift :
        (∑ j ∈ Finset.range (2 ^ M + 1), (1 : ℝ) / ((j : ℝ) + 1)) =
          1 + ∑ k ∈ Finset.range (2 ^ M), (1 : ℝ) / ((k : ℝ) + 2) := by
      rw [Finset.sum_range_succ']
      norm_num
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
    have hge := harmonic_sum_ge_of_pow_le (M := M) (N := 2 ^ M + 1) (by omega)
    have hM_ge : (N : ℝ) / c + 1 ≤ 1 + (M : ℝ) / 2 := by
      have hceil : (N : ℝ) / c ≤ (Nat.ceil ((N : ℝ) / c) : ℝ) := Nat.le_ceil _
      dsimp [M]; push_cast; linarith
    rw [hfactor]
    calc (N : ℝ) = c * ((N : ℝ) / c) := (mul_div_cancel₀ _ hc.ne').symm
      _ ≤ c * ∑ k ∈ Finset.range (2 ^ M), (1 : ℝ) / ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hc.le
  exact (hharm.trans hpart).trans
    (le_iSup_of_le K (le_iSup_of_le x (le_iSup_of_le ⟨hx0, hx_strict⟩ le_rfl)))

private lemma weakAvgSmoothness_le_of_tail_le_div {f : I → ℝ} {C : ℝ} (hC : 0 < C)
    (htail : ∀ t : ℝ, C < t → ∀ x : I, ENNReal.ofReal t ≤ localSlope f x → (x : ℝ) ≤ C / t) :
    weakAvgSmoothness f ≤ ENNReal.ofReal C := by
  rw [weakAvgSmoothness_le_iff]
  intro t ht
  rcases le_or_gt t C with htC | htC
  · have h1 : ENNReal.ofReal t ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal htC
    have h2 : (volume : Measure I) {x : I | ENNReal.ofReal t ≤ localSlope f x} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    exact (mul_le_mul' h1 h2).trans_eq (mul_one _)
  · let u : I := ⟨C / t, ⟨by positivity, (div_le_one ht).mpr htC.le⟩⟩
    have hsub : {x : I | ENNReal.ofReal t ≤ localSlope f x} ⊆ Set.Iic u :=
      fun x hx ↦ htail t htC x (Set.mem_ofPred_eq.mp hx)
    calc ENNReal.ofReal t *
          (volume : Measure I) {x : I | ENNReal.ofReal t ≤ localSlope f x}
      _ ≤ ENNReal.ofReal t * (volume : Measure I) (Set.Iic u) :=
        mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal C := by
        rw [unitInterval.volume_Iic, ← ENNReal.ofReal_mul ht.le]
        dsimp [u]; congr 1; field_simp

/-! ### 1. Step-Function Separation -/

section StepHalfSeparation

/-- At every $x \in [0, 1] \setminus \{1/2\}$, the local slope of `stepHalf` satisfies
$\Lambda_{\mathrm{stepHalf}}(x) \ge |x - 1/2|^{-1}$. -/
theorem localSlope_stepHalf_ge {x : I} (hx : (x : ℝ) ≠ 1 / 2) :
    ENNReal.ofReal (1 / |(x : ℝ) - 1 / 2|) ≤ localSlope stepHalf x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hpos : 0 < 1 / 2 - (x : ℝ) := sub_pos.mpr hlt
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let n : ℕ := Nat.ceil (1 / ((1 / 2 - (x : ℝ)) ^ 2 * (ε : ℝ)))
    let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let y : I := ⟨1 / 2 + δ, ⟨by positivity, by linarith⟩⟩
    have hx_val : stepHalf x = 0 := stepHalf_of_le hlt.le
    have hy_val : stepHalf y = 1 := stepHalf_of_gt (by dsimp [y]; linarith)
    have hquot : ENNReal.ofReal (1 / (1 / 2 - (x : ℝ) + δ)) ≤ localSlope stepHalf x := by
      have hdist : edist x y = ENNReal.ofReal (1 / 2 - (x : ℝ) + δ) := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
        dsimp [y]
        rw [show (x : ℝ) - (1 / 2 + δ) = -(1 / 2 - (x : ℝ) + δ) by ring, abs_neg,
          abs_of_pos (by linarith)]
      have hnum : edist (stepHalf x) (stepHalf y) = 1 := by
        rw [edist_dist, Real.dist_eq, hx_val, hy_val]; norm_num
      have hdiv : edist (stepHalf x) (stepHalf y) / edist x y =
          ENNReal.ofReal (1 / (1 / 2 - (x : ℝ) + δ)) := by
        rw [hnum, hdist, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by linarith)]
      exact hdiv ▸ edist_div_le_localSlope stepHalf x y
    have hdiff : 1 / (1 / 2 - (x : ℝ)) ≤ 1 / (1 / 2 - (x : ℝ) + δ) + (ε : ℝ) := by
      have h1 : 1 / (1 / 2 - (x : ℝ)) - 1 / (1 / 2 - (x : ℝ) + δ) =
          δ / ((1 / 2 - (x : ℝ)) * (1 / 2 - (x : ℝ) + δ)) := by
        rw [div_sub_div _ _ hpos.ne' (by linarith)]; congr 1; ring
      have h2 : δ / ((1 / 2 - (x : ℝ)) * (1 / 2 - (x : ℝ) + δ)) ≤
          δ / (1 / 2 - (x : ℝ)) ^ 2 := by
        rw [sq]
        exact div_le_div_of_nonneg_left hδ_pos.le (mul_pos hpos hpos)
          (mul_le_mul_of_nonneg_left (by linarith) hpos.le)
      have h3 : δ / (1 / 2 - (x : ℝ)) ^ 2 ≤ (ε : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        have hn_ge : 1 / ((1 / 2 - (x : ℝ)) ^ 2 * (ε : ℝ)) ≤ (n : ℝ) := Nat.le_ceil _
        have hδ_bound : δ ≤ (1 / 2 - (x : ℝ)) ^ 2 * (ε : ℝ) := by
          dsimp [δ]
          rw [one_div_le (by positivity) (mul_pos (sq_pos_of_pos hpos) hε')]
          have hinv : ((1 / 2 - (x : ℝ)) ^ 2 * (ε : ℝ))⁻¹ =
              1 / ((1 / 2 - (x : ℝ)) ^ 2 * (ε : ℝ)) := (one_div _).symm
          linarith
        linarith
      linarith
    calc ENNReal.ofReal (1 / (1 / 2 - (x : ℝ)))
      _ ≤ ENNReal.ofReal (1 / (1 / 2 - (x : ℝ) + δ) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hdiff
      _ = ENNReal.ofReal (1 / (1 / 2 - (x : ℝ) + δ)) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
      _ ≤ localSlope stepHalf x + (ε : ℝ≥0∞) := add_le_add_left hquot _
  · have hpos : 0 < (x : ℝ) - 1 / 2 := sub_pos.mpr hgt
    rw [abs_of_pos hpos]
    let mid : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hx_val : stepHalf x = 1 := stepHalf_of_gt hgt
    have hmid_val : stepHalf mid = 0 := stepHalf_of_le le_rfl
    have hdist : edist x mid = ENNReal.ofReal ((x : ℝ) - 1 / 2) := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      dsimp [mid]; rw [abs_of_pos hpos]
    have hnum : edist (stepHalf x) (stepHalf mid) = 1 := by
      rw [edist_dist, Real.dist_eq, hx_val, hmid_val]; norm_num
    have hdiv : edist (stepHalf x) (stepHalf mid) / edist x mid =
        ENNReal.ofReal (1 / ((x : ℝ) - 1 / 2)) := by
      rw [hnum, hdist, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hpos]
    exact hdiv ▸ edist_div_le_localSlope stepHalf x mid

/-- The indicator step function `stepHalf` has infinite strong average smoothness:
$\|\mathrm{stepHalf}\|_{\mathrm{S}} = \infty$. -/
@[simp] theorem strongAvgSmoothness_stepHalf :
    strongAvgSmoothness stepHalf = ⊤ := by
  rw [strongAvgSmoothness_def, eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun N ↦ ?_
  let M : ℕ := 2 * (N + 2)
  let g : ℝ → ℝ≥0∞ := fun t ↦ if t = 1 / 2 then 0 else ENNReal.ofReal (1 / |t - 1 / 2|)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  have hae : ∀ x : I, g (x : ℝ) ≤ localSlope stepHalf x := fun x ↦ by
    dsimp [g]; split_ifs with hx
    · exact bot_le
    · exact localSlope_stepHalf_ge hx
  have hlower :
      (∑ j ∈ Finset.range (2 ^ M), ENNReal.ofReal (1 / ((j + 3 : ℕ) : ℝ))) ≤
        ∫⁻ t in Set.Icc (0 : ℝ) 1, g t ∂volume := by
    let seg : ℕ → Set ℝ := fun j ↦
      Set.Ioo (1 / 2 + 1 / ((j + 3 : ℕ) : ℝ)) (1 / 2 + 1 / ((j + 2 : ℕ) : ℝ))
    have hdisj : PairwiseDisjoint (Finset.range (2 ^ M)) seg := by
      intro i hi j hj hij
      wlog hlt : i < j generalizing i j
      · exact (this hj hi hij.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hij.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      have h1 : 1 / ((j + 2 : ℕ) : ℝ) ≤ 1 / ((i + 3 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show i + 3 ≤ j + 2 by omega))
      linarith [hti.1, htj.2]
    have hsub : (⋃ j ∈ Finset.range (2 ^ M), seg j) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht; rw [Set.mem_iUnion₂] at ht; obtain ⟨j, _, htj⟩ := ht
      have hj1 : 0 < 1 / ((j + 3 : ℕ) : ℝ) := by positivity
      have hj2 : 1 / ((j + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast (show 2 ≤ j + 2 by omega))
      exact ⟨by linarith [htj.1], by linarith [htj.2]⟩
    calc (∑ j ∈ Finset.range (2 ^ M), ENNReal.ofReal (1 / ((j + 3 : ℕ) : ℝ)))
      _ ≤ ∑ j ∈ Finset.range (2 ^ M), ∫⁻ t in seg j, g t ∂volume := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hvol : volume (seg j) =
            ENNReal.ofReal (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ)) := by
          dsimp [seg]; rw [Real.volume_Ioo]; congr 1; ring
        have hconst : ∀ t ∈ seg j, ENNReal.ofReal ((j + 2 : ℕ) : ℝ) ≤ g t := by
          intro t ht
          have hgt : 1 / 2 < t := by
            linarith [ht.1, (show (0 : ℝ) < 1 / ((j + 3 : ℕ) : ℝ) by positivity)]
          dsimp [g]
          rw [ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim, abs_of_pos (sub_pos.mpr hgt)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_one_div (by positivity) (sub_pos.mpr hgt)]
          linarith [ht.2]
        calc ENNReal.ofReal (1 / ((j + 3 : ℕ) : ℝ))
          _ = ENNReal.ofReal ((j + 2 : ℕ) : ℝ) * volume (seg j) := by
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hne2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne3 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            have hdiff : ((j + 3 : ℕ) : ℝ) - ((j + 2 : ℕ) : ℝ) = 1 := by push_cast; ring
            field_simp; linarith
          _ = ∫⁻ _ in seg j, ENNReal.ofReal ((j + 2 : ℕ) : ℝ) ∂volume := by
            rw [setLIntegral_const]
          _ ≤ ∫⁻ t in seg j, g t ∂volume := setLIntegral_mono' measurableSet_Ioo hconst
      _ = ∫⁻ t in ⋃ j ∈ Finset.range (2 ^ M), seg j, g t ∂volume :=
        (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) g).symm
      _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1, g t ∂volume := lintegral_mono_set hsub
  have hharm : (N : ℝ≥0∞) ≤
      ∑ j ∈ Finset.range (2 ^ M), ENNReal.ofReal (1 / ((j + 3 : ℕ) : ℝ)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hshift :
        (∑ j ∈ Finset.range (2 ^ M + 2), (1 : ℝ) / ((j : ℝ) + 1)) =
          3 / 2 + ∑ j ∈ Finset.range (2 ^ M), (1 : ℝ) / ((j + 3 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hcongr :
          (∑ x ∈ Finset.range (2 ^ M), (1 : ℝ) / (((x + 1 + 1 : ℕ) : ℝ) + 1)) =
            ∑ x ∈ Finset.range (2 ^ M), (1 : ℝ) / ((x + 3 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ by congr 1; push_cast; ring
      rw [hcongr]; norm_num; ring
    have hge := harmonic_sum_ge_of_pow_le (M := M) (N := 2 ^ M + 2) (by omega)
    have hM : (N : ℝ) + 2 = (M : ℝ) / 2 := by dsimp [M]; push_cast; ring
    linarith
  calc (N : ℝ≥0∞)
    _ ≤ ∑ j ∈ Finset.range (2 ^ M), ENNReal.ofReal (1 / ((j + 3 : ℕ) : ℝ)) := hharm
    _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1, g t ∂volume := hlower
    _ = ∫⁻ x : I, g (x : ℝ) ∂volume :=
      (unitInterval.measurePreserving_coe.lintegral_comp hg_meas).symm
    _ ≤ ∫⁻ x : I, localSlope stepHalf x ∂volume := lintegral_mono hae

/-- `stepHalf` does not belong to $\overline{\mathrm{Lip}}^{\mathsf{s}}$. -/
theorem stepHalf_notMem_strongAvgLipschitzClass :
    stepHalf ∉ strongAvgLipschitzClass := by
  simp [mem_strongAvgLipschitzClass_iff]

/-- The step function `stepHalf` separates $\overline{\mathrm{Lip}}^{\mathsf{s}}$ from
$\mathrm{BV}$: it belongs to $\mathrm{BV} \setminus \overline{\mathrm{Lip}}^{\mathsf{s}}$. -/
theorem stepHalf_mem_boundedVariationClass_diff_strongAvgLipschitzClass :
    stepHalf ∈ boundedVariationClass \ strongAvgLipschitzClass :=
  ⟨by simp [mem_boundedVariationClass_iff], stepHalf_notMem_strongAvgLipschitzClass⟩

/-- Strict inequality of function classes
$\overline{\mathrm{Lip}}^{\mathsf{s}} \neq \mathrm{BV}$ on $[0, 1]$. -/
theorem strongAvgLipschitzClass_ne_boundedVariationClass :
    strongAvgLipschitzClass ≠ boundedVariationClass := by
  intro heq
  have hmem := stepHalf_mem_boundedVariationClass_diff_strongAvgLipschitzClass
  rw [heq] at hmem
  exact hmem.2 hmem.1

end StepHalfSeparation

/-! ### 2. Lemma 3: Alternating-Harmonic Piecewise-Linear Witness -/

section AlternatingHarmonicPiecewise

/-- Partial sum $\sum_{k=1}^n \frac{(-1)^{k+1}}{k} = \sum_{j=0}^{n-1} \frac{(-1)^j}{j+1}$ of the
alternating harmonic series. -/
def altHarmonicSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1)

/-- Explicit equational unfolding of `altHarmonicSum`. -/
lemma altHarmonicSum_def (n : ℕ) :
    altHarmonicSum n = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1) := rfl

@[simp] theorem altHarmonicSum_zero : altHarmonicSum 0 = 0 := by simp [altHarmonicSum_def]

theorem altHarmonicSum_succ (n : ℕ) :
    altHarmonicSum (n + 1) = altHarmonicSum n + (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
  simp [altHarmonicSum_def, Finset.sum_range_succ]

@[simp] theorem altHarmonicSum_one : altHarmonicSum 1 = 1 := by simp [altHarmonicSum_succ]

@[simp] theorem altHarmonicSum_two : altHarmonicSum 2 = 1 / 2 := by
  rw [altHarmonicSum_succ, altHarmonicSum_one]; norm_num

theorem altHarmonicSum_succ_sub (n : ℕ) :
    altHarmonicSum (n + 1) - altHarmonicSum n = (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
  rw [altHarmonicSum_succ]; ring

theorem altHarmonicSum_add_two_sub (n : ℕ) :
    altHarmonicSum (n + 2) - altHarmonicSum n =
      (-1 : ℝ) ^ n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [altHarmonicSum_succ, altHarmonicSum_succ, pow_succ]
  have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [show altHarmonicSum n + (-1 : ℝ) ^ n / ((n : ℝ) + 1) +
        (-1 : ℝ) ^ n * -1 / (((n + 1 : ℕ) : ℝ) + 1) - altHarmonicSum n =
      (-1 : ℝ) ^ n / ((n : ℝ) + 1) + (-((-1 : ℝ) ^ n)) / ((n : ℝ) + 2) by push_cast; ring,
    div_add_div _ _ hne1 hne2]
  congr 1; ring

/-- Every non-empty alternating harmonic partial sum $a_n$ ($n \ge 1$) lies in $[1/2, 1]$. -/
theorem altHarmonicSum_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    altHarmonicSum n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hpair : ∀ m : ℕ, 1 / 2 ≤ altHarmonicSum (2 * m + 2) ∧ altHarmonicSum (2 * m + 1) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      simp only [mul_zero, zero_add, altHarmonicSum_two, altHarmonicSum_one]
      exact ⟨le_rfl, le_rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · have hstep := altHarmonicSum_add_two_sub (2 * m + 2)
        rw [Even.neg_one_pow ⟨m + 1, by ring⟩] at hstep
        have hpos :
            0 ≤ (1 : ℝ) / ((((2 * m + 2 : ℕ) : ℝ) + 1) * (((2 * m + 2 : ℕ) : ℝ) + 2)) := by
          positivity
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring]
        linarith [ih.1]
      · have hstep := altHarmonicSum_add_two_sub (2 * m + 1)
        rw [Odd.neg_one_pow ⟨m, rfl⟩] at hstep
        have hneg : (-1 : ℝ) / ((((2 * m + 1 : ℕ) : ℝ) + 1) * (((2 * m + 1 : ℕ) : ℝ) + 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]
        linarith [ih.2]
  have hgap : ∀ k : ℕ, altHarmonicSum (2 * k + 2) ≤ altHarmonicSum (2 * k + 1) := by
    intro k
    have hdiff := altHarmonicSum_succ_sub (2 * k + 1)
    rw [Odd.neg_one_pow ⟨k, rfl⟩] at hdiff
    have hneg : (-1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show k + 1 + (k + 1) = 2 * k + 2 by ring]
    exact ⟨(hpair k).1, (hgap k).trans (hpair k).2⟩
  · exact ⟨(hpair m).1.trans (hgap m), (hpair m).2⟩

/-- The piecewise-linear function $f : [0, 1] \to [0, 1]$ from Lemma 3,
interpolating $f(1/n) = \sum_{k=1}^n (-1)^{k+1}/k$ linearly on each segment
$[1/(n+1), 1/n]$ ($n \ge 1$) and extended by $f(0) = 0$. -/
def altHarmonicPiecewise (x : I) : ℝ :=
  if (x : ℝ) = 0 then 0
  else
    let n : ℕ := Nat.floor (1 / (x : ℝ))
    altHarmonicSum (n + 1) + (-1 : ℝ) ^ (n + 1) * (n : ℝ) * ((x : ℝ) - 1 / ((n : ℝ) + 1))

/-- Explicit equational unfolding of `altHarmonicPiecewise`. -/
lemma altHarmonicPiecewise_def (x : I) :
    altHarmonicPiecewise x =
      if (x : ℝ) = 0 then 0
      else
        let n : ℕ := Nat.floor (1 / (x : ℝ))
        altHarmonicSum (n + 1) +
          (-1 : ℝ) ^ (n + 1) * (n : ℝ) * ((x : ℝ) - 1 / ((n : ℝ) + 1)) := rfl

@[simp] theorem altHarmonicPiecewise_zero : altHarmonicPiecewise 0 = 0 := by
  simp [altHarmonicPiecewise_def]

/-- Linear formula for `altHarmonicPiecewise` on each segment $[1/(n+1), 1/n]$ ($n \ge 1$). -/
theorem altHarmonicPiecewise_eq_on_segment {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx_lo : 1 / ((n : ℝ) + 1) ≤ (x : ℝ)) (hx_hi : (x : ℝ) ≤ 1 / (n : ℝ)) :
    altHarmonicPiecewise x =
      altHarmonicSum (n + 1) + (-1 : ℝ) ^ (n + 1) * (n : ℝ) * ((x : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have hx_pos : 0 < (x : ℝ) := lt_of_lt_of_le (by positivity) hx_lo
  rw [altHarmonicPiecewise_def, ite_eq_right_iff.mpr fun h ↦ (hx_pos.ne' h).elim]
  dsimp only
  rcases eq_or_lt_of_le hx_lo with hleft | hstrict
  · have hfl : Nat.floor (1 / (x : ℝ)) = n + 1 := by
      rw [← hleft, one_div_one_div]
      exact_mod_cast Nat.floor_natCast (n + 1)
    rw [hfl, ← hleft, sub_self, mul_zero, add_zero]
    have hstep := altHarmonicSum_succ_sub (n + 1)
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hdiff : 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [div_sub_div _ _ hne1 hne2]
      congr 1 <;> (push_cast; ring)
    rw [hdiff, pow_succ (-1 : ℝ) (n + 1)]
    push_cast
    have hprod : ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ = ((n : ℝ) + 2)⁻¹ := by
      field_simp
    calc altHarmonicSum (n + 1 + 1) +
          (-1 : ℝ) ^ (n + 1) * -1 * ((n : ℝ) + 1) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      _ = altHarmonicSum (n + 1 + 1) - (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) := by
        rw [one_div, mul_assoc ((-1 : ℝ) ^ (n + 1) * -1) ((n : ℝ) + 1), hprod, ← one_div]
        ring
      _ = altHarmonicSum (n + 1) := by
        have hstep' : altHarmonicSum (n + 1 + 1) - altHarmonicSum (n + 1) =
            (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) := by
          convert hstep using 2; push_cast; ring
        linarith
  · have hfl : Nat.floor (1 / (x : ℝ)) = n := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨(le_one_div (by positivity) hx_pos).mpr hx_hi,
        (one_div_lt hx_pos (by positivity)).mpr hstrict⟩
    rw [hfl]

/-- Endpoint evaluation $f(1/n) = \sum_{k=1}^n (-1)^{k+1}/k$ for all $n \ge 1$. -/
theorem altHarmonicPiecewise_inv_nat {n : ℕ} (hn : 1 ≤ n) :
    altHarmonicPiecewise ⟨1 / (n : ℝ), ⟨by positivity,
      (one_div_le (by positivity) zero_lt_one).mpr
        (by simpa using (Nat.cast_le (α := ℝ).mpr hn))⟩⟩ = altHarmonicSum n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [altHarmonicPiecewise_eq_on_segment hn
    (one_div_le_one_div_of_le hn_pos (by linarith)) le_rfl]
  have hstep := altHarmonicSum_succ_sub n
  have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hmul_step := (div_eq_iff hne2).mp hstep.symm
  rw [pow_succ]; field_simp; linarith

/-- `altHarmonicPiecewise` maps $[0, 1]$ into $[0, 1]$. -/
theorem range_altHarmonicPiecewise_subset_Icc (x : I) :
    altHarmonicPiecewise x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
  · have hx_eq : x = 0 := Subtype.ext hx0.symm
    rw [hx_eq, altHarmonicPiecewise_zero]; exact ⟨le_rfl, zero_le_one⟩
  · let n : ℕ := Nat.floor (1 / (x : ℝ))
    have hn_pos : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (one_le_one_div hx_pos x.2.2)
    have hfl : (n : ℝ) ≤ 1 / (x : ℝ) ∧ 1 / (x : ℝ) < (n : ℝ) + 1 :=
      (Nat.floor_eq_iff (by positivity)).mp rfl
    have hx_lo : 1 / ((n : ℝ) + 1) ≤ (x : ℝ) :=
      ((one_div_lt hx_pos (by positivity)).mp hfl.2).le
    have hx_hi : (x : ℝ) ≤ 1 / (n : ℝ) := (le_one_div (by positivity) hx_pos).mp hfl.1
    rw [altHarmonicPiecewise_eq_on_segment hn_pos hx_lo hx_hi]
    let θ : ℝ := (n : ℝ) * ((n : ℝ) + 1) * ((x : ℝ) - 1 / ((n : ℝ) + 1))
    have hθ_nonneg : 0 ≤ θ := mul_nonneg (by positivity) (sub_nonneg.mpr hx_lo)
    have hθ_le_one : θ ≤ 1 := by
      have hne1 : (n : ℝ) ≠ 0 := by positivity
      have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hsub : (x : ℝ) - 1 / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          field_simp; ring
        linarith
      calc θ ≤ (n : ℝ) * ((n : ℝ) + 1) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 1 := by field_simp
    have hconv :
        altHarmonicSum (n + 1) + (-1 : ℝ) ^ (n + 1) * (n : ℝ) * ((x : ℝ) - 1 / ((n : ℝ) + 1)) =
          (1 - θ) * altHarmonicSum (n + 1) + θ * altHarmonicSum n := by
      have hstep := altHarmonicSum_succ_sub n
      have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hprod : -((-1 : ℝ) ^ n) =
          ((n : ℝ) + 1) * (altHarmonicSum n - altHarmonicSum (n + 1)) := by
        have := (div_eq_iff hne2).mp hstep.symm
        linarith
      dsimp [θ]
      rw [pow_succ, show (-1 : ℝ) ^ n * -1 = -((-1 : ℝ) ^ n) by ring, hprod]
      ring
    rw [hconv]
    have ha1 := altHarmonicSum_mem_Icc (show 1 ≤ n + 1 by omega)
    have ha0 := altHarmonicSum_mem_Icc hn_pos
    exact ⟨by nlinarith [ha1.1, ha0.1], by nlinarith [ha1.2, ha0.2]⟩

/-- The piecewise-linear alternating-harmonic function `altHarmonicPiecewise` has infinite total
variation: $V(f) = \infty$. -/
@[simp] theorem variation_altHarmonicPiecewise :
    variation altHarmonicPiecewise = ⊤ := by
  let seq : ℕ → I := fun k ↦
    ⟨1 / ((k + 1 : ℕ) : ℝ), ⟨by positivity,
      (one_div_le (by positivity) zero_lt_one).mpr (by simp)⟩⟩
  refine variation_eq_top_of_strictAnti_oscillation seq zero_lt_one
    (fun k ↦ Subtype.mk_lt_mk.mpr (by positivity))
    (fun i j hij ↦ Subtype.mk_lt_mk.mpr (one_div_lt_one_div_of_lt (by positivity)
      (by exact_mod_cast (show i + 1 < j + 1 by omega)))) ?_
  intro k
  have hv1 : altHarmonicPiecewise (seq k) = altHarmonicSum (k + 1) :=
    altHarmonicPiecewise_inv_nat (by omega)
  have hv2 : altHarmonicPiecewise (seq (k + 1)) = altHarmonicSum (k + 2) :=
    altHarmonicPiecewise_inv_nat (by omega)
  rw [hv1, hv2, abs_sub_comm, show k + 2 = (k + 1) + 1 by ring,
    altHarmonicSum_succ_sub (k + 1), abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]
  push_cast
  exact le_of_eq (by ring)

/-- On $[1/N, 1]$ ($N \ge 1$), `altHarmonicPiecewise` is $(N - 1)$-Lipschitz. -/
theorem abs_altHarmonicPiecewise_sub_le {N : ℕ} (hN : 1 ≤ N) {u v : I}
    (hu : 1 / (N : ℝ) ≤ (u : ℝ)) (hv : 1 / (N : ℝ) ≤ (v : ℝ)) :
    |altHarmonicPiecewise u - altHarmonicPiecewise v| ≤ ((N : ℝ) - 1) * |(u : ℝ) - (v : ℝ)| := by
  suffices hord : ∀ (M : ℕ), 1 ≤ M → ∀ {a b : I},
      1 / (M : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ (b : ℝ) →
        |altHarmonicPiecewise a - altHarmonicPiecewise b| ≤ ((M : ℝ) - 1) * ((b : ℝ) - (a : ℝ)) by
    rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]; exact hord N hN hu huv
    · rw [abs_sub_comm (altHarmonicPiecewise u) (altHarmonicPiecewise v),
        abs_sub_comm (u : ℝ) (v : ℝ), abs_of_nonpos (sub_nonpos.mpr hvu), neg_sub]
      exact hord N hN hv hvu
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    intro a b ha hab
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · have ha1 : (a : ℝ) = 1 := le_antisymm a.2.2 (by simpa using ha)
      have hb1 : (b : ℝ) = 1 := le_antisymm b.2.2 (ha1 ▸ hab)
      simp [Subtype.ext (ha1.trans hb1.symm)]
    · rcases le_or_gt (1 / (M : ℝ)) (a : ℝ) with haM | haM
      · refine (ih hM_pos haM hab).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab))
        push_cast; linarith
      · have ha_seg : 1 / ((M : ℝ) + 1) ≤ (a : ℝ) := by simpa using ha
        have hseg_eq : ∀ {p q : I}, 1 / ((M : ℝ) + 1) ≤ (p : ℝ) → (q : ℝ) ≤ 1 / (M : ℝ) →
            (p : ℝ) ≤ (q : ℝ) →
              |altHarmonicPiecewise p - altHarmonicPiecewise q| =
                (M : ℝ) * ((q : ℝ) - (p : ℝ)) := by
          intro p q hp hq hpq
          rw [altHarmonicPiecewise_eq_on_segment hM_pos hp (hpq.trans hq),
            altHarmonicPiecewise_eq_on_segment hM_pos (hp.trans hpq) hq,
            show altHarmonicSum (M + 1) +
                  (-1 : ℝ) ^ (M + 1) * (M : ℝ) * ((p : ℝ) - 1 / ((M : ℝ) + 1)) -
                (altHarmonicSum (M + 1) +
                  (-1 : ℝ) ^ (M + 1) * (M : ℝ) * ((q : ℝ) - 1 / ((M : ℝ) + 1))) =
                (-1 : ℝ) ^ (M + 1) * (M : ℝ) * ((p : ℝ) - (q : ℝ)) by ring,
            abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg M), abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
        rcases le_or_gt (b : ℝ) (1 / (M : ℝ)) with hbM | hbM
        · rw [hseg_eq ha_seg hbM hab]
          push_cast; linarith
        · let w : I := ⟨1 / (M : ℝ), ⟨by positivity,
            (one_div_le (by positivity) zero_lt_one).mpr
              (by simpa using (Nat.cast_le (α := ℝ).mpr (show 1 ≤ M by omega)))⟩⟩
          have hleft : |altHarmonicPiecewise a - altHarmonicPiecewise w| =
              (M : ℝ) * ((w : ℝ) - (a : ℝ)) := hseg_eq ha_seg le_rfl haM.le
          have hright : |altHarmonicPiecewise w - altHarmonicPiecewise b| ≤
              (M : ℝ) * ((b : ℝ) - (w : ℝ)) :=
            (ih hM_pos le_rfl hbM.le).trans
              (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hbM.le))
          have htri := abs_sub_le (altHarmonicPiecewise a) (altHarmonicPiecewise w)
            (altHarmonicPiecewise b)
          have heq : (((M + 1 : ℕ) : ℝ) - 1) * ((b : ℝ) - (a : ℝ)) =
              (M : ℝ) * ((w : ℝ) - (a : ℝ)) + (M : ℝ) * ((b : ℝ) - (w : ℝ)) := by push_cast; ring
          linarith

/-- Weak average smoothness bound $\|f\|_{\mathrm{W}} \le 2$ for `altHarmonicPiecewise`. -/
theorem weakAvgSmoothness_altHarmonicPiecewise_le_two :
    weakAvgSmoothness altHarmonicPiecewise ≤ 2 := by
  simpa using weakAvgSmoothness_le_of_tail_le_div (by norm_num : (0 : ℝ) < 2) fun t ht2 x hx ↦ by
    have ht : 0 < t := by linarith
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    let s : ℝ := max (t / 2) (2 / r)
    have hr_pos : 0 < r := lt_trans (by positivity) hr
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht) (le_max_left _ _)
    have hs_lt_t : s < t := max_lt (half_lt_self ht)
      (by rwa [div_lt_iff₀ hr_pos, mul_comm, ← div_lt_iff₀ ht])
    have hlt_slope : ENNReal.ofReal s < localSlope altHarmonicPiecewise x :=
      ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs_lt_t).trans_le hx
    rw [localSlope_eq_iSup, lt_iSup_iff] at hlt_slope
    obtain ⟨x', hx'⟩ := hlt_slope
    rw [lt_iSup_iff] at hx'
    obtain ⟨hx'_ne, hquot_gt⟩ := hx'
    have hx'_ne' : (x : ℝ) ≠ (x' : ℝ) := fun h ↦ hx'_ne (Subtype.ext h.symm)
    have hdist_pos : 0 < |(x : ℝ) - (x' : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hx'_ne')
    have hquot_pos :
        0 < |altHarmonicPiecewise x - altHarmonicPiecewise x'| / |(x : ℝ) - (x' : ℝ)| :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hs_pos).trans hquot_gt)
    have hquot : s < |altHarmonicPiecewise x - altHarmonicPiecewise x'| / |(x : ℝ) - (x' : ℝ)| :=
      (ENNReal.ofReal_lt_ofReal_iff hquot_pos).mp hquot_gt
    have hdiff_le_one : |altHarmonicPiecewise x - altHarmonicPiecewise x'| ≤ 1 := by
      have hx01 := range_altHarmonicPiecewise_subset_Icc x
      have hx'01 := range_altHarmonicPiecewise_subset_Icc x'
      rw [abs_le]; exact ⟨by linarith [hx01.1, hx'01.2], by linarith [hx01.2, hx'01.1]⟩
    have hdist_lt : |(x : ℝ) - (x' : ℝ)| < 1 / s := by
      rw [lt_one_div hdist_pos hs_pos]
      have hmul : s * |(x : ℝ) - (x' : ℝ)| < 1 :=
        ((lt_div_iff₀ hdist_pos).mp hquot).trans_le hdiff_le_one
      exact (lt_div_iff₀ hdist_pos).mpr (by linarith [mul_comm s |(x : ℝ) - (x' : ℝ)|])
    let N : ℕ := Nat.floor s + 1
    have hs_lt_N : s < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one s
    have hN_sub_le : (N : ℝ) - 1 ≤ s := by
      dsimp [N]; push_cast; linarith [Nat.floor_le hs_pos.le]
    have hsmall : (x : ℝ) < 1 / (N : ℝ) ∨ (x' : ℝ) < 1 / (N : ℝ) := by
      by_contra hboth
      push Not at hboth
      have hlip := abs_altHarmonicPiecewise_sub_le (show 1 ≤ N by omega) hboth.1 hboth.2
      have hmul := (lt_div_iff₀ hdist_pos).mp hquot
      have hmul2 := mul_le_mul_of_nonneg_right hN_sub_le hdist_pos.le
      linarith
    have hinvN_lt : 1 / (N : ℝ) < 1 / s := one_div_lt_one_div_of_lt hs_pos hs_lt_N
    have h1s_le_2s : 1 / s ≤ 2 / s := div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    have hx_le_two_div_s : (x : ℝ) ≤ 2 / s := by
      rcases hsmall with hxN | hx'N
      · linarith
      · have hsub_lt : (x : ℝ) - (x' : ℝ) ≤ |(x : ℝ) - (x' : ℝ)| := le_abs_self _
        linarith [show 1 / s + 1 / s = 2 / s by ring]
    have htwo_div_s_le : 2 / s ≤ r := by
      have hs_ge : 2 / r ≤ s := le_max_right _ _
      rwa [div_le_iff₀ hs_pos, mul_comm, ← div_le_iff₀ hr_pos]
    exact hx_le_two_div_s.trans htwo_div_s_le

/-- **Lemma 3**: there exists $f : [0, 1] \to [0, 1]$ with $V(f) = \infty$ and
$\|f\|_{\mathrm{W}} \le 2$. -/
theorem lemma_strict :
    ∃ f : I → ℝ, (∀ x : I, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      variation f = ⊤ ∧ weakAvgSmoothness f ≤ 2 :=
  ⟨altHarmonicPiecewise, range_altHarmonicPiecewise_subset_Icc,
    variation_altHarmonicPiecewise, weakAvgSmoothness_altHarmonicPiecewise_le_two⟩

/-- `altHarmonicPiecewise` belongs to
$\overline{\mathrm{Lip}}^{\mathsf{w}} \setminus \mathrm{BV}$. -/
theorem altHarmonicPiecewise_mem_weakAvgLipschitzClass_diff_boundedVariationClass :
    altHarmonicPiecewise ∈ weakAvgLipschitzClass \ boundedVariationClass :=
  ⟨weakAvgSmoothness_altHarmonicPiecewise_le_two.trans_lt (by norm_num),
    by simp [mem_boundedVariationClass_iff]⟩

/-- Strict inequality of function classes
$\mathrm{BV} \neq \overline{\mathrm{Lip}}^{\mathsf{w}}$ on $[0, 1]$. -/
theorem boundedVariationClass_ne_weakAvgLipschitzClass :
    boundedVariationClass ≠ weakAvgLipschitzClass := by
  intro heq
  have hmem := altHarmonicPiecewise_mem_weakAvgLipschitzClass_diff_boundedVariationClass
  rw [← heq] at hmem
  exact hmem.2 hmem.1

/-- Explicit separation witnesses for Theorem 1.1:
$\mathrm{stepHalf} \in \mathrm{BV} \setminus \overline{\mathrm{Lip}}^{\mathsf{s}}$ and
$\mathrm{altHarmonicPiecewise} \in \overline{\mathrm{Lip}}^{\mathsf{w}} \setminus \mathrm{BV}$. -/
theorem strict_separation_witnesses :
    stepHalf ∈ boundedVariationClass \ strongAvgLipschitzClass ∧
      altHarmonicPiecewise ∈ weakAvgLipschitzClass \ boundedVariationClass :=
  ⟨stepHalf_mem_boundedVariationClass_diff_strongAvgLipschitzClass,
    altHarmonicPiecewise_mem_weakAvgLipschitzClass_diff_boundedVariationClass⟩

end AlternatingHarmonicPiecewise

/-! ### 3. Remark Witness $g(x) = x \sin(1/x)$ -/

section XSinInvWitness

/-- The oscillating function $g(x) = x \sin(1/x)$ on $(0, 1]$ extended by $g(0) = 0$. -/
def xSinInv (x : I) : ℝ := if (x : ℝ) = 0 then 0 else (x : ℝ) * Real.sin (1 / (x : ℝ))

/-- Explicit equational unfolding of `xSinInv`. -/
lemma xSinInv_def (x : I) :
    xSinInv x = if (x : ℝ) = 0 then 0 else (x : ℝ) * Real.sin (1 / (x : ℝ)) := rfl

@[simp] theorem xSinInv_zero : xSinInv 0 = 0 := by simp [xSinInv_def]

theorem xSinInv_of_ne_zero {x : I} (hx : (x : ℝ) ≠ 0) :
    xSinInv x = (x : ℝ) * Real.sin (1 / (x : ℝ)) :=
  ite_eq_right_iff.mpr fun h ↦ (hx h).elim

/-- Pointwise envelope bound $|x \sin(1/x)| \le x$ on $[0, 1]$. -/
theorem abs_xSinInv_le (x : I) : |xSinInv x| ≤ (x : ℝ) := by
  rcases eq_or_ne (x : ℝ) 0 with hx0 | hx_ne
  · simp [xSinInv_def, hx0]
  · rw [xSinInv_of_ne_zero hx_ne, abs_mul, abs_of_nonneg x.2.1]
    exact mul_le_of_le_one_right x.2.1 (Real.abs_sin_le_one _)

/-- Uniform bound $|x \sin(1/x)| \le 1$ on $[0, 1]$. -/
theorem abs_xSinInv_le_one (x : I) : |xSinInv x| ≤ 1 := (abs_xSinInv_le x).trans x.2.2

/-- Total variation of $g(x) = x \sin(1/x)$ on $[0, 1]$ is infinite: $V(g) = \infty$. -/
@[simp] theorem variation_xSinInv : variation xSinInv = ⊤ := by
  let peak : ℕ → ℝ := fun k ↦ 1 / (((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2)
  have hpeak_pos : ∀ k : ℕ, 0 < peak k := fun k ↦ by
    dsimp [peak]
    have hk : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
    positivity
  have hpeak_le_one : ∀ k : ℕ, peak k ≤ 1 := fun k ↦ by
    dsimp [peak]
    have hk : Real.pi ≤ ((k + 1 : ℕ) : ℝ) * Real.pi :=
      le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    exact (one_div_le (by positivity) zero_lt_one).mpr (by linarith)
  have hsin_peak : ∀ k : ℕ,
      Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) = (-1 : ℝ) ^ (k + 1) := by
    intro k; induction k with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, pow_one]
      rw [add_comm, Real.sin_add_pi, Real.sin_pi_div_two]
    | succ k ih =>
      have heq : (((k + 1 + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) =
          (((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) + Real.pi := by push_cast; ring
      rw [heq, Real.sin_add_pi, ih, pow_succ]; ring
  let seq : ℕ → I := fun k ↦ ⟨peak k, ⟨(hpeak_pos k).le, hpeak_le_one k⟩⟩
  have hpeak_val : ∀ k : ℕ, xSinInv (seq k) = (-1 : ℝ) ^ (k + 1) * peak k := fun k ↦ by
    dsimp [seq]; rw [xSinInv_of_ne_zero (hpeak_pos k).ne']
    dsimp [peak]; rw [one_div_one_div, hsin_peak]; ring
  refine variation_eq_top_of_strictAnti_oscillation seq (one_div_pos.mpr Real.pi_pos)
    (fun k ↦ Subtype.mk_lt_mk.mpr (hpeak_pos k)) ?_ ?_
  · intro i j hij
    refine Subtype.mk_lt_mk.mpr ?_
    dsimp [peak]
    refine one_div_lt_one_div_of_lt ?_ ?_
    · have : 0 ≤ ((i + 1 : ℕ) : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
      positivity
    · have hcast : (((i + 1 : ℕ) : ℝ)) < ((j + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]
  · intro k
    rw [hpeak_val k, hpeak_val (k + 1)]
    have hdiff : (-1 : ℝ) ^ (k + 1) * peak k - (-1 : ℝ) ^ (k + 1 + 1) * peak (k + 1) =
        (-1 : ℝ) ^ (k + 1) * (peak k + peak (k + 1)) := by rw [pow_succ]; ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (add_pos (hpeak_pos k) (hpeak_pos (k + 1)))]
    have hbound : 1 / Real.pi / ((k : ℝ) + 2) ≤ peak k := by
      rw [div_div]; dsimp [peak]
      refine one_div_le_one_div_of_le ?_ ?_
      · have : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
        positivity
      · push_cast; linarith [Real.pi_pos]
    linarith [hpeak_pos (k + 1)]

private lemma hasDerivAt_mul_sin_inv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sin (1 / t))
      (Real.sin (1 / u) - Real.cos (1 / u) / u) u := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / u ^ 2) u := by
    simpa [one_div, neg_div] using (hasDerivAt_inv hu)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t))
      (Real.cos (1 / u) * (-1 / u ^ 2)) u :=
    (Real.hasDerivAt_sin (1 / u)).comp u hinv
  have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.sin (1 / t))
      (1 * Real.sin (1 / u) + u * (Real.cos (1 / u) * (-1 / u ^ 2))) u :=
    (hasDerivAt_id u).mul hsin
  refine hprod.congr_deriv ?_
  field_simp; ring

private lemma abs_xSinInv_sub_le_of_pos {x y : I} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    |xSinInv x - xSinInv y| ≤ (1 + 1 / min (x : ℝ) (y : ℝ)) * |(x : ℝ) - (y : ℝ)| := by
  suffices hord : ∀ {a b : I}, 0 < (a : ℝ) → (a : ℝ) ≤ (b : ℝ) →
      |xSinInv a - xSinInv b| ≤ (1 + 1 / (a : ℝ)) * ((b : ℝ) - (a : ℝ)) by
    rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
    · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hord hx hxy
    · rw [min_eq_right hyx, abs_sub_comm (xSinInv x) (xSinInv y),
        abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      exact hord hy hyx
  intro a b ha hab
  rcases eq_or_lt_of_le hab with heq | hlt
  · simp [Subtype.ext heq]
  · let g₀ : ℝ → ℝ := fun t ↦ t * Real.sin (1 / t)
    have hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
        HasDerivWithinAt g₀ (Real.sin (1 / t) - Real.cos (1 / t) / t) (Set.Icc (a : ℝ) (b : ℝ)) t :=
      fun t ht ↦ (hasDerivAt_mul_sin_inv (lt_of_lt_of_le ha ht.1).ne').hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
        ‖Real.sin (1 / t) - Real.cos (1 / t) / t‖ ≤ 1 + 1 / (a : ℝ) := by
      intro t ht
      rw [Real.norm_eq_abs]; have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      calc |Real.sin (1 / t) - Real.cos (1 / t) / t|
        _ ≤ |Real.sin (1 / t)| + |Real.cos (1 / t) / t| := abs_sub _ _
        _ ≤ 1 + 1 / t := by
          rw [abs_div, abs_of_pos ht_pos]
          exact add_le_add (Real.abs_sin_le_one _)
            (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) ht_pos.le)
        _ ≤ 1 + 1 / (a : ℝ) := by linarith [one_div_le_one_div_of_le ha ht.1]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) hderiv hbound (convex_Icc (a : ℝ) (b : ℝ))
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm] at hmvt
    rwa [xSinInv_of_ne_zero ha.ne', xSinInv_of_ne_zero (lt_trans ha hlt).ne']

/-- Quantitative weak average smoothness bound $\|g\|_{\mathrm{W}} \le 4$ for
$g(x) = x \sin(1/x)$ on $[0, 1]$. -/
theorem weakAvgSmoothness_xSinInv_le_four : weakAvgSmoothness xSinInv ≤ 4 := by
  simpa using weakAvgSmoothness_le_of_tail_le_div (by norm_num : (0 : ℝ) < 4) fun t ht4 x hx ↦ by
    have ht : 0 < t := by linarith
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    let s : ℝ := max (t / 2) (4 / r)
    have hr_pos : 0 < r := lt_trans (by positivity) hr
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht) (le_max_left _ _)
    have hs_gt_two : 2 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_lt_t : s < t := max_lt (half_lt_self ht)
      (by rwa [div_lt_iff₀ hr_pos, mul_comm, ← div_lt_iff₀ ht])
    have hlt_slope : ENNReal.ofReal s < localSlope xSinInv x :=
      ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs_lt_t).trans_le hx
    rw [localSlope_eq_iSup, lt_iSup_iff] at hlt_slope
    obtain ⟨x', hx'⟩ := hlt_slope
    rw [lt_iSup_iff] at hx'
    obtain ⟨hx'_ne, hquot_gt⟩ := hx'
    have hx'_ne' : (x : ℝ) ≠ (x' : ℝ) := fun h ↦ hx'_ne (Subtype.ext h.symm)
    have hdist_pos : 0 < |(x : ℝ) - (x' : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hx'_ne')
    have hquot_pos : 0 < |xSinInv x - xSinInv x'| / |(x : ℝ) - (x' : ℝ)| :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hs_pos).trans hquot_gt)
    have hquot : s < |xSinInv x - xSinInv x'| / |(x : ℝ) - (x' : ℝ)| :=
      (ENNReal.ofReal_lt_ofReal_iff hquot_pos).mp hquot_gt
    have hdiff_le_two : |xSinInv x - xSinInv x'| ≤ 2 := by
      have htri : |xSinInv x - xSinInv x'| ≤ |xSinInv x| + |xSinInv x'| := abs_sub _ _
      linarith [abs_xSinInv_le_one x, abs_xSinInv_le_one x']
    have hdist_lt : |(x : ℝ) - (x' : ℝ)| < 2 / s := by
      have hmul : s * |(x : ℝ) - (x' : ℝ)| < 2 :=
        ((lt_div_iff₀ hdist_pos).mp hquot).trans_le hdiff_le_two
      exact (lt_div_iff₀ hs_pos).mpr (by linarith [mul_comm s |(x : ℝ) - (x' : ℝ)|])
    have h2s_le_4s : 2 / s ≤ 4 / s := div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    have hx_le_four_div_s : (x : ℝ) ≤ 4 / s := by
      rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
      · linarith [div_pos (by norm_num : (0 : ℝ) < 4) hs_pos]
      · rcases eq_or_lt_of_le x'.2.1 with hx'0 | hx'_pos
        · have hx'_eq : x' = 0 := Subtype.ext hx'0.symm
          rw [hx'_eq, xSinInv_zero, sub_zero, show ((0 : I) : ℝ) = 0 from rfl,
            sub_zero, abs_of_pos hx_pos] at hquot
          have hle1 : |xSinInv x| / (x : ℝ) ≤ 1 :=
            (div_le_one hx_pos).mpr (abs_xSinInv_le x)
          linarith
        · have hlip := abs_xSinInv_sub_le_of_pos hx_pos hx'_pos
          have hquot_le : |xSinInv x - xSinInv x'| / |(x : ℝ) - (x' : ℝ)| ≤
              1 + 1 / min (x : ℝ) (x' : ℝ) :=
            (div_le_iff₀ hdist_pos).mpr (by linarith)
          have hmin_pos : 0 < min (x : ℝ) (x' : ℝ) := lt_min hx_pos hx'_pos
          have hinv_gt : s / 2 < 1 / min (x : ℝ) (x' : ℝ) := by linarith
          have hmin_lt : min (x : ℝ) (x' : ℝ) < 2 / s := by
            have hmul : (s / 2) * min (x : ℝ) (x' : ℝ) < 1 :=
              (lt_div_iff₀ hmin_pos).mp hinv_gt
            exact (lt_div_iff₀ hs_pos).mpr
              (by linarith [mul_comm (s / 2) (min (x : ℝ) (x' : ℝ))])
          rcases le_total (x : ℝ) (x' : ℝ) with hxx' | hx'x
          · rw [min_eq_left hxx'] at hmin_lt; linarith
          · rw [min_eq_right hx'x] at hmin_lt
            have hsub_le : (x : ℝ) - (x' : ℝ) ≤ |(x : ℝ) - (x' : ℝ)| := le_abs_self _
            linarith [show 2 / s + 2 / s = 4 / s by ring]
    have hfour_div_s_le : 4 / s ≤ r := by
      have hs_ge : 4 / r ≤ s := le_max_right _ _
      rwa [div_le_iff₀ hs_pos, mul_comm, ← div_le_iff₀ hr_pos]
    exact hx_le_four_div_s.trans hfour_div_s_le

/-- Finiteness of the weak average smoothness of $g(x) = x \sin(1/x)$:
$\|g\|_{\mathrm{W}} < \infty$. -/
theorem weakAvgSmoothness_xSinInv_lt_top : weakAvgSmoothness xSinInv < ⊤ :=
  weakAvgSmoothness_xSinInv_le_four.trans_lt (by norm_num)

/-- The Remark witness $g(x) = x \sin(1/x)$ separates $\mathrm{BV}$ from
$\overline{\mathrm{Lip}}^{\mathsf{w}}$: $g \in \overline{\mathrm{Lip}}^{\mathsf{w}} \setminus
\mathrm{BV}$. -/
theorem xSinInv_mem_weakAvgLipschitzClass_diff_boundedVariationClass :
    xSinInv ∈ weakAvgLipschitzClass \ boundedVariationClass :=
  ⟨weakAvgSmoothness_xSinInv_lt_top, by simp [mem_boundedVariationClass_iff]⟩

end XSinInvWitness

end Papers.arxiv_2506_16930
