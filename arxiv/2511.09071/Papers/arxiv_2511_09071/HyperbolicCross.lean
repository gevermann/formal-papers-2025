module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mou Cai, Josef Dick, Takashi Goda, "A
   lattice algorithm with multiple shifts for function approximation in Korobov spaces",
   arXiv:2511.09071, https://arxiv.org/abs/2511.09071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09071.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Hyperbolic Cross Bounds, Radius Attainment, and Tail Sum Estimates

This module formalizes the hyperbolic cross cardinality bound (Lemma 1), properties of the
hyperbolic cross infimum and optimization radii, continuity and attainment of the optimal radius,
and the dyadic tail sum bound (Lemma 6) for `arXiv:2511.09071`.

## Main declarations

* `card_hypCross_le`, `tsum_inv_rWeight_rpow_eq_targetProd`: exact zeta-product sum and Lemma 1.
* `continuousOn_realZeta`, `tendsto_realZeta_atTop_nhdsWithin_one`, `continuousOn_optObjective`,
  `exists_mem_Ioc_chosenRadius_eq`, `card_hypCross_le_of_chosenRadius`: continuity and attainment
  of `chosenRadius`.
* `infRadius_pos`, `card_hypCross_infRadius_le`, `chosenRadius_le_infRadius`: infimum radius
  properties and comparison.
* `tsum_compl_hypCross_inv_sq_le`: dyadic shell tail bound (Lemma 6).

## Source correspondence

* `Lat_Approx2.tex`:
  * Lemma 1: `card_hypCross_le`.
  * Equations `\label{eq:def_M}`, `\label{eq:MN}`: `infRadius_pos`,
    `card_hypCross_infRadius_le`, `chosenRadius_le_infRadius`, `exists_mem_Ioc_chosenRadius_eq`.
  * Lemma 6: `tsum_compl_hypCross_inv_sq_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset Filter

namespace Papers.arxiv_2511_09071

/-! ### 1. Hyperbolic Cross Cardinality Bound and Zeta-Product Identities -/

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma realZeta_nonneg (s : ℝ) : 0 ≤ QMC.realZeta s := by
  rw [QMC.realZeta_def]
  exact tsum_nonneg fun k ↦ by positivity

private lemma ennreal_tsum_fin_pi_prod : ∀ {d : ℕ} (f : Fin d → ℤ → ℝ≥0∞),
    (∑' h : Fin d → ℤ, ∏ j : Fin d, f j (h j)) = ∏ j : Fin d, ∑' x : ℤ, f j x
  | 0, _ => by simp
  | d + 1, f => by
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ); rw [← e.tsum_eq]
    rw [show (fun p : ℤ × (Fin d → ℤ) ↦ ∏ j : Fin (d + 1), f j (e p j)) =
      fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) by
      ext ⟨x, h⟩; simp [e, Fin.prod_univ_succ], tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ennreal_tsum_fin_pi_prod,
      Fin.prod_univ_succ]

private def rWeightFactor {d : ℕ} (α lam : ℝ) (γ : Fin d → ℝ) (j : Fin d) (x : ℤ) : ℝ≥0∞ :=
  if x = 0 then 1 else ENNReal.ofReal ((γ j) ^ lam * (|(x : ℝ)| ^ (α * lam))⁻¹)

private lemma ennreal_inv_rWeight_rpow_eq_prod {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (k : Fin d → ℤ) :
    ENNReal.ofReal (((rWeight α γ k)⁻¹) ^ lam) = ∏ j : Fin d, rWeightFactor α lam γ j (k j) := by
  have hterm_pos : ∀ j ∈ QMC.intVecSupport k, 0 < |(k j : ℝ)| ^ α / γ j := fun j hj ↦
    div_pos (Real.rpow_pos_of_pos
      (abs_pos.mpr (Int.cast_ne_zero.mpr (QMC.mem_intVecSupport.mp hj))) α) (hγ j)
  rw [rWeight_def, ← Finset.prod_inv_distrib, ← Real.finsetProd_rpow _ _
    (fun j hj ↦ (inv_pos.mpr (hterm_pos j hj)).le),
    ENNReal.ofReal_prod_of_nonneg fun j hj ↦
      Real.rpow_nonneg (inv_pos.mpr (hterm_pos j hj)).le lam]
  rw [← Finset.prod_subset (Finset.subset_univ (QMC.intVecSupport k)) fun j _ hj ↦ by
    have hkj : k j = 0 := by simpa [QMC.mem_intVecSupport] using hj
    simp [rWeightFactor, hkj]]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hkj : k j ≠ 0 := QMC.mem_intVecSupport.mp hj
  simp only [rWeightFactor, hkj, ↓reduceIte]
  congr 1
  rw [inv_div, div_eq_mul_inv, Real.mul_rpow (hγ j).le (inv_nonneg.mpr (Real.rpow_nonneg
    (abs_nonneg _) _)), Real.inv_rpow (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]

private lemma tsum_rWeightFactor {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < α * lam) (j : Fin d) :
    (∑' x : ℤ, rWeightFactor α lam γ j x) =
      ENNReal.ofReal (1 + 2 * (γ j) ^ lam * QMC.realZeta (α * lam)) := by
  have hcongr : (fun x : ℤ ↦ rWeightFactor α lam γ j x) = fun x : ℤ ↦
      (if x = 0 then (1 : ℝ≥0∞) else 0) +
        ENNReal.ofReal ((γ j) ^ lam) *
          (if x = 0 then 0 else ENNReal.ofReal (|(x : ℝ)| ^ (α * lam))⁻¹) := by
    ext x
    by_cases hx : x = 0
    · simp [rWeightFactor, hx]
    · simp only [rWeightFactor, hx, ↓reduceIte, zero_add]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hγ j).le lam)]
  rw [hcongr, tsum_add, tsum_ite_eq, ENNReal.tsum_mul_left,
    QMC.ennreal_tsum_int_nonzero_abs_rpow_neg hβ,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hγ j).le lam), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.rpow_nonneg (hγ j).le lam)
      (mul_nonneg zero_le_two (QMC.realZeta_pos hβ).le))]
  congr 1; ring

/-- Lower bound `1 ≤ targetProd d α γ lam` whenever coordinate weights are nonnegative. -/
theorem one_le_targetProd {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    1 ≤ targetProd d α γ lam := by
  rw [targetProd_def]
  refine one_le_finset_prod Finset.univ _ fun j _ ↦ ?_
  have hterm : 0 ≤ 2 * (γ j) ^ lam * QMC.realZeta (α * lam) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j) lam)) (realZeta_nonneg _)
  linarith

/-- Positivity of `targetProd` whenever coordinate weights are nonnegative. -/
theorem targetProd_pos {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    0 < targetProd d α γ lam :=
  zero_lt_one.trans_le (one_le_targetProd hγ)

private lemma ennreal_tsum_inv_rWeight_rpow_eq {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < α * lam) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (((rWeight α γ k)⁻¹) ^ lam)) =
      ENNReal.ofReal (targetProd d α γ lam) := by
  simp_rw [ennreal_inv_rWeight_rpow_eq_prod hγ, ennreal_tsum_fin_pi_prod,
    tsum_rWeightFactor hγ hβ]
  rw [targetProd_def, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (hγ j).le lam)) (QMC.realZeta_pos hβ).le)]

/-- Summability of `(rWeight α γ k)⁻¹ ^ lam` over `ℤ^d` when `1 < α * lam`. -/
theorem summable_inv_rWeight_rpow {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < α * lam) :
    Summable fun k : Fin d → ℤ ↦ ((rWeight α γ k)⁻¹) ^ lam := by
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ennreal_tsum_inv_rWeight_rpow_eq hγ hβ).le)).congr fun k ↦ ?_
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr (rWeight_nonneg hγ k)) lam)

/-- Exact identity `∑' k, (rWeight α γ k)⁻¹ ^ lam = targetProd d α γ lam` for `1 < α * lam`. -/
theorem tsum_inv_rWeight_rpow_eq_targetProd {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < α * lam) :
    (∑' k : Fin d → ℤ, ((rWeight α γ k)⁻¹) ^ lam) = targetProd d α γ lam := by
  refine (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun k ↦ Real.rpow_nonneg (inv_nonneg.mpr (rWeight_nonneg hγ k)) lam)
    (targetProd_pos fun j ↦ (hγ j).le).le).mp ?_
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ Real.rpow_nonneg (inv_nonneg.mpr (rWeight_nonneg hγ k)) lam)
    (summable_inv_rWeight_rpow hγ hβ)]
  exact ennreal_tsum_inv_rWeight_rpow_eq hγ hβ

/-- Summability of `(korobovSqWeight α γ k)⁻¹ ^ lam` over `ℤ^d` when `1 < 2 * α * lam`. -/
theorem summable_inv_korobovSqWeight_rpow {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < 2 * α * lam) :
    Summable fun k : Fin d → ℤ ↦ ((korobovSqWeight α γ k)⁻¹) ^ lam := by
  have hrewrite : (fun k : Fin d → ℤ ↦ ((korobovSqWeight α γ k)⁻¹) ^ lam) =
      fun k ↦ ((rWeight α γ k)⁻¹) ^ (2 * lam) := by
    ext k
    rw [korobovSqWeight_eq_sq, ← inv_pow, ← Real.rpow_natCast ((rWeight α γ k)⁻¹) 2,
      ← Real.rpow_mul (inv_nonneg.mpr (rWeight_nonneg hγ k)), Nat.cast_ofNat]
  rw [hrewrite]
  exact summable_inv_rWeight_rpow hγ (by linarith)

/-- Exact identity `∑' k, (korobovSqWeight α γ k)⁻¹ ^ lam = targetProd d α γ (2 * lam)`. -/
theorem tsum_inv_korobovSqWeight_rpow_eq_targetProd {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < 2 * α * lam) :
    (∑' k : Fin d → ℤ, ((korobovSqWeight α γ k)⁻¹) ^ lam) = targetProd d α γ (2 * lam) := by
  have hrewrite : (fun k : Fin d → ℤ ↦ ((korobovSqWeight α γ k)⁻¹) ^ lam) =
      fun k ↦ ((rWeight α γ k)⁻¹) ^ (2 * lam) := by
    ext k
    rw [korobovSqWeight_eq_sq, ← inv_pow, ← Real.rpow_natCast ((rWeight α γ k)⁻¹) 2,
      ← Real.rpow_mul (inv_nonneg.mpr (rWeight_nonneg hγ k)), Nat.cast_ofNat]
  rw [hrewrite]
  exact tsum_inv_rWeight_rpow_eq_targetProd hγ (by linarith)

/-- Exact identity `∑' k, (korobovSqWeight α γ k)⁻¹ = targetProd d α γ 2` for `α > 1 / 2`. -/
theorem tsum_inv_korobovSqWeight_eq_targetProd {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) :
    (∑' k : Fin d → ℤ, (korobovSqWeight α γ k)⁻¹) = targetProd d α γ 2 := by
  simpa using tsum_inv_korobovSqWeight_rpow_eq_targetProd (lam := 1) hγ (by linarith)

/-- Monotonicity of `hypCross` in the radius parameter `M`. -/
theorem hypCross_mono {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 < α) (hγ : ∀ j, 0 < γ j)
    {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) : hypCross d α γ M₁ ⊆ hypCross d α γ M₂ := by
  intro k hk
  rw [mem_hypCross hα hγ] at hk ⊢
  exact lt_of_lt_of_le hk hM

/-- `hypCross d α γ M` is empty whenever `M ≤ 0`. -/
theorem hypCross_eq_empty_of_nonpos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 < α)
    (hγ : ∀ j, 0 < γ j) {M : ℝ} (hM : M ≤ 0) : hypCross d α γ M = ∅ := by
  ext k
  rw [mem_hypCross hα hγ]
  simp only [Finset.notMem_empty, iff_false, not_lt]
  exact hM.trans (rWeight_nonneg hγ k)

/-- Lemma 1 (`lem:hyp_cross_size`): hyperbolic cross cardinality bound
`|A_{α, γ, M}| ≤ M^λ ∏_j (1 + 2 γ_j^λ ζ(α λ))` for `λ > 1 / α`. -/
theorem card_hypCross_le {d : ℕ} {α lam : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) {M : ℝ} (hM : 0 < M) (hlam : 1 / α < lam) :
    ((hypCross d α γ M).card : ℝ) ≤ M ^ lam * targetProd d α γ lam := by
  have hβ : 1 < α * lam := by
    have h1 := (div_lt_iff₀ hα).mp hlam
    linarith
  have hlam0 : 0 < lam := lt_trans (one_div_pos.mpr hα) hlam
  calc
    ((hypCross d α γ M).card : ℝ)
        = ∑ _k ∈ hypCross d α γ M, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ hypCross d α γ M, M ^ lam * ((rWeight α γ k)⁻¹) ^ lam := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hlt : rWeight α γ k < M := (mem_hypCross hα hγ).mp hk
          have hrpos : 0 < rWeight α γ k := rWeight_pos hγ k
          rw [← Real.mul_rpow hM.le (inv_nonneg.mpr hrpos.le)]
          refine Real.one_le_rpow ?_ hlam0.le
          rw [le_mul_inv_iff₀ hrpos, one_mul]
          exact hlt.le
    _ = M ^ lam * ∑ k ∈ hypCross d α γ M, ((rWeight α γ k)⁻¹) ^ lam := by
          rw [← Finset.mul_sum]
    _ ≤ M ^ lam * targetProd d α γ lam := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM.le lam)
          calc
            ∑ k ∈ hypCross d α γ M, ((rWeight α γ k)⁻¹) ^ lam
                ≤ ∑' k : Fin d → ℤ, ((rWeight α γ k)⁻¹) ^ lam :=
                  (summable_inv_rWeight_rpow hγ hβ).sum_le_tsum _ fun k _ ↦
                    Real.rpow_nonneg (inv_nonneg.mpr (rWeight_nonneg hγ k)) lam
            _ = targetProd d α γ lam := tsum_inv_rWeight_rpow_eq_targetProd hγ hβ

/-! ### 2. Zeta Continuity, Divergence, Attainment of `chosenRadius`, and `infRadius` -/

/-- Continuity of `QMC.realZeta` on `(1, ∞)`. -/
theorem continuousOn_realZeta : ContinuousOn QMC.realZeta (Set.Ioi (1 : ℝ)) := by
  have hIci : ∀ a : ℝ, 1 < a → ContinuousOn QMC.realZeta (Set.Ici a) := fun a ha ↦ by
    have hdef : QMC.realZeta = fun s ↦ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
      ext s; exact QMC.realZeta_def s
    rw [hdef]
    refine continuousOn_tsum (u := fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ a)⁻¹)
      (fun k ↦ ?_) (QMC.summable_realZeta ha) (fun k s hs ↦ ?_)
    · exact ((Real.continuous_const_rpow (by positivity)).inv₀
        (fun s ↦ (Real.rpow_pos_of_pos (by positivity) s).ne')).continuousOn
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) a)
        (Real.rpow_le_rpow_of_exponent_le hk1 hs)
  intro s₀ hs₀
  have hs₀' : 1 < s₀ := hs₀
  have ha : 1 < (1 + s₀) / 2 := by linarith
  have hmem : Set.Ici ((1 + s₀) / 2) ∈ nhds s₀ := Ici_mem_nhds (by linarith)
  exact ((hIci ((1 + s₀) / 2) ha).continuousAt hmem).continuousWithinAt

/-- Divergence `QMC.realZeta s → +∞` as `s → 1⁺`. -/
theorem tendsto_realZeta_atTop_nhdsWithin_one :
    Tendsto QMC.realZeta (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop) (B + 1)
  let g : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ s)⁻¹
  have hg_cont : ContinuousAt g 1 := by
    refine Continuous.continuousAt ?_
    refine continuous_finsetSum _ fun k _ ↦ ?_
    exact (Real.continuous_const_rpow (by positivity)).inv₀
      (fun s ↦ (Real.rpow_pos_of_pos (by positivity) s).ne')
  have hg1 : B + 1 ≤ g 1 := by
    simpa [g, one_div, Nat.cast_add, Nat.cast_one] using hN N le_rfl
  have h_nhds : ∀ᶠ s in nhds 1, B < g s :=
    hg_cont.eventually (lt_mem_nhds (by linarith : B < g 1))
  have h_nhdsWithin : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), B < g s :=
    nhdsWithin_le_nhds h_nhds
  filter_upwards [h_nhdsWithin, self_mem_nhdsWithin] with s hBs hs1
  have hsum : g s ≤ QMC.realZeta s := by
    rw [QMC.realZeta_def]
    exact (QMC.summable_realZeta hs1).sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
  linarith

/-- Continuity of `targetProd d α γ` on `(1 / α, ∞)`. -/
theorem continuousOn_targetProd {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) :
    ContinuousOn (targetProd d α γ) (Set.Ioi (1 / α)) := by
  have hfun : targetProd d α γ =
      fun lam ↦ ∏ j : Fin d, (1 + 2 * (γ j) ^ lam * QMC.realZeta (α * lam)) := by
    ext lam; exact targetProd_def d α γ lam
  rw [hfun]
  refine continuousOn_finsetProd Finset.univ fun j _ ↦ ?_
  refine continuousOn_const.add ((continuousOn_const.mul
    (Real.continuous_const_rpow (hγ j).ne').continuousOn).mul ?_)
  refine continuousOn_realZeta.comp (continuous_const.mul continuous_id).continuousOn
    fun lam hlam ↦ ?_
  have hlam' : 1 / α < lam := hlam
  change 1 < α * lam
  have h1 := (div_lt_iff₀ hα).mp hlam'
  linarith

/-- Divergence `targetProd d α γ lam → +∞` as `lam → (1 / α)⁺` for `0 < d`. -/
theorem tendsto_targetProd_atTop_nhdsWithin {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) :
    Tendsto (targetProd d α γ) (nhdsWithin (1 / α) (Set.Ioi (1 / α))) atTop := by
  let j₀ : Fin d := ⟨0, hd⟩
  have ht_mul : Tendsto (fun lam : ℝ ↦ α * lam)
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) (nhdsWithin 1 (Set.Ioi 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun lam : ℝ ↦ α * lam) (nhds (1 / α)) (nhds (α * (1 / α))) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_one_div_cancel hα.ne'] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam' : 1 / α < lam := hlam
      change 1 < α * lam
      have h1 := (div_lt_iff₀ hα).mp hlam'
      linarith
  have hzeta : Tendsto (fun lam ↦ QMC.realZeta (α * lam))
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) atTop :=
    tendsto_realZeta_atTop_nhdsWithin_one.comp ht_mul
  have hpow : Tendsto (fun lam ↦ (γ j₀) ^ lam)
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) (nhds ((γ j₀) ^ (1 / α))) :=
    (Real.continuous_const_rpow (hγ j₀).ne').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcpos : 0 < 2 * (γ j₀) ^ (1 / α) := mul_pos zero_lt_two (Real.rpow_pos_of_pos (hγ j₀) _)
  have hfactor : Tendsto (fun lam ↦ 1 + 2 * (γ j₀) ^ lam * QMC.realZeta (α * lam))
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) atTop :=
    tendsto_atTop_add_const_left _ 1 ((hpow.const_mul 2).pos_mul_atTop hcpos hzeta)
  refine tendsto_atTop_mono (fun lam ↦ ?_) hfactor
  rw [targetProd_def]
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun j ↦ 1 + 2 * (γ j) ^ lam * QMC.realZeta (α * lam)) (Finset.mem_univ j₀)
  rw [← hsplit]
  refine le_mul_of_one_le_right ?_ (one_le_finset_prod _ _ fun j _ ↦ ?_)
  · linarith [mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j₀).le lam))
      (realZeta_nonneg (α * lam))]
  · linarith [mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).le lam))
      (realZeta_nonneg (α * lam))]

/-- `optObjective d α γ c lam = 0` when `lam ≤ 1 / α`. -/
theorem optObjective_of_le (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (c : ℝ) {lam : ℝ}
    (hlam : lam ≤ 1 / α) : optObjective d α γ c lam = 0 := by
  rw [optObjective_def, ite_eq_left_iff.mpr fun h ↦ absurd hlam h]

/-- `optObjective d α γ c lam = (c / targetProd d α γ lam) ^ (1 / lam)` when `1 / α < lam`. -/
theorem optObjective_of_gt (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (c : ℝ) {lam : ℝ}
    (hlam : 1 / α < lam) :
    optObjective d α γ c lam = (c / targetProd d α γ lam) ^ (1 / lam) := by
  rw [optObjective_def, ite_eq_right_iff.mpr fun h ↦ absurd hlam (not_lt.mpr h)]

/-- `optObjective` vanishes identically when `c = 0` and `0 ≤ α`. -/
theorem optObjective_zero_c (d : ℕ) {α : ℝ} (hα : 0 ≤ α) (γ : Fin d → ℝ) (lam : ℝ) :
    optObjective d α γ 0 lam = 0 := by
  rw [optObjective_def]
  split_ifs with h
  · rfl
  · have hlt : 1 / α < lam := not_le.mp h
    have hlam0 : lam ≠ 0 := (lt_of_le_of_lt (one_div_nonneg.mpr hα) hlt).ne'
    rw [zero_div, one_div, Real.zero_rpow (inv_ne_zero hlam0)]

/-- Nonnegativity of `optObjective` when `0 ≤ c` and `∀ j, 0 ≤ γ j`. -/
theorem optObjective_nonneg {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    {c : ℝ} (hc : 0 ≤ c) (lam : ℝ) : 0 ≤ optObjective d α γ c lam := by
  rw [optObjective_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (div_nonneg hc (targetProd_pos hγ).le) (1 / lam)

/-- Positivity of `optObjective` on `(1 / α, ∞)` when `0 < c` and `∀ j, 0 ≤ γ j`. -/
theorem optObjective_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    {c lam : ℝ} (hc : 0 < c) (hlam : 1 / α < lam) : 0 < optObjective d α γ c lam := by
  rw [optObjective_of_gt d α γ c hlam]
  exact Real.rpow_pos_of_pos (div_pos hc (targetProd_pos hγ)) (1 / lam)

private lemma tendsto_optObjective_zero_nhdsWithin {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) {c : ℝ} (hc : 0 < c) :
    Tendsto (optObjective d α γ c) (nhdsWithin (1 / α) (Set.Ioi (1 / α))) (nhds 0) := by
  have hdiv : Tendsto (fun lam ↦ c / targetProd d α γ lam)
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_targetProd_atTop_nhdsWithin hd hα hγ)
  have hdiv_le : ∀ᶠ lam in nhdsWithin (1 / α) (Set.Ioi (1 / α)),
      c / targetProd d α γ lam ≤ 1 :=
    hdiv.eventually (ge_mem_nhds zero_lt_one)
  have h_inv_lam : Tendsto (fun lam : ℝ ↦ 1 / lam)
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) (nhds α) := by
    have h1 : Tendsto (fun lam : ℝ ↦ 1 / lam) (nhds (1 / α)) (nhds (1 / (1 / α))) :=
      (continuousAt_const.div continuousAt_id (one_div_ne_zero hα.ne')).tendsto
    rw [one_div_one_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h_exp_ge : ∀ᶠ lam in nhdsWithin (1 / α) (Set.Ioi (1 / α)), α / 2 ≤ 1 / lam :=
    h_inv_lam.eventually (le_mem_nhds (by linarith : α / 2 < α))
  have hupper : Tendsto (fun lam ↦ (c / targetProd d α γ lam) ^ (α / 2))
      (nhdsWithin (1 / α) (Set.Ioi (1 / α))) (nhds 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α / 2)) 0 :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).continuousAt
    have h0 : (0 : ℝ) ^ (α / 2) = 0 := Real.zero_rpow (by linarith)
    rw [← h0]
    exact hcont.tendsto.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with lam
    exact optObjective_nonneg (fun j ↦ (hγ j).le) hc.le lam
  · filter_upwards [self_mem_nhdsWithin, hdiv_le, h_exp_ge] with lam hlam hle1 hlexp
    have hlam' : 1 / α < lam := hlam
    rw [optObjective_of_gt d α γ c hlam']
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hc (targetProd_pos fun j ↦ (hγ j).le))
      hle1 hlexp

/-- Continuity of `optObjective d α γ c` on `[1 / α, 2]` for `0 < d`, `α > 1 / 2`, `γ > 0`,
`c ≥ 0`. -/
theorem continuousOn_optObjective {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) {c : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (optObjective d α γ c) (Set.Icc (1 / α) 2) := by
  have hα0 : 0 < α := by linarith
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have hzero : optObjective d α γ 0 = fun _ ↦ 0 := by
      ext lam; exact optObjective_zero_c d hα0.le γ lam
    rw [hzero]
    exact continuousOn_const
  · have hContIoi : ContinuousOn (optObjective d α γ c) (Set.Ioi (1 / α)) := by
      have hContExpr : ContinuousOn (fun lam ↦ (c / targetProd d α γ lam) ^ (1 / lam))
          (Set.Ioi (1 / α)) := by
        refine ContinuousOn.rpow
          (continuousOn_const.div (continuousOn_targetProd hα0 hγ)
            fun lam _ ↦ (targetProd_pos fun j ↦ (hγ j).le).ne')
          (continuousOn_const.div continuousOn_id fun lam hlam ↦ by
            have hlam' : 1 / α < lam := hlam
            exact (lt_trans (one_div_pos.mpr hα0) hlam').ne') ?_
        intro lam _
        exact Or.inl (div_pos hcpos (targetProd_pos fun j ↦ (hγ j).le)).ne'
      exact hContExpr.congr fun lam hlam ↦ optObjective_of_gt d α γ c hlam
    intro lam₀ hlam₀
    rcases eq_or_lt_of_le hlam₀.1 with hEq | hLt
    · subst hEq
      have h0 : optObjective d α γ c (1 / α) = 0 := optObjective_of_le d α γ c le_rfl
      rw [ContinuousWithinAt, h0]
      have hSub : Set.Icc (1 / α) 2 ⊆ insert (1 / α) (Set.Ioi (1 / α)) := fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_lt
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hx_lt
      have hUnion : Tendsto (optObjective d α γ c)
          (nhdsWithin (1 / α) (insert (1 / α) (Set.Ioi (1 / α)))) (nhds 0) := by
        rw [← Set.singleton_union, nhdsWithin_union]
        refine Tendsto.sup ?_ (tendsto_optObjective_zero_nhdsWithin hd hα0 hγ hcpos)
        rw [nhdsWithin_singleton, ← h0]
        exact tendsto_pure_nhds _ _
      exact hUnion.mono_left (nhdsWithin_mono (1 / α) hSub)
    · have hmem : Set.Ioi (1 / α) ∈ nhds lam₀ := isOpen_Ioi.mem_nhds hLt
      exact (hContIoi.continuousAt hmem).continuousWithinAt

/-- Upper boundedness of the image `optObjective d α γ c '' Set.Ioc (1 / α) 2`. -/
theorem bddAbove_optObjective_image {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 ≤ γ j) {c : ℝ} (hc : 0 ≤ c) :
    BddAbove (optObjective d α γ c '' Set.Ioc (1 / α) 2) := by
  have hα0 : 0 < α := by linarith
  refine ⟨max 1 (c ^ α), ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  rw [optObjective_of_gt d α γ c hlam.1]
  have hlam0 : 0 < lam := lt_trans (one_div_pos.mpr hα0) hlam.1
  have hinv_le : 1 / lam ≤ α := by
    rw [one_div_le hlam0 hα0]
    exact hlam.1.le
  have hbase_le : c / targetProd d α γ lam ≤ c :=
    div_le_self hc (one_le_targetProd hγ)
  have hbase_nn : 0 ≤ c / targetProd d α γ lam := div_nonneg hc (targetProd_pos hγ).le
  rcases le_or_gt c 1 with hc1 | hc1
  · exact le_trans (Real.rpow_le_one hbase_nn (hbase_le.trans hc1) (by positivity))
      (le_max_left 1 (c ^ α))
  · refine le_trans ?_ (le_max_right 1 (c ^ α))
    calc
      (c / targetProd d α γ lam) ^ (1 / lam)
          ≤ c ^ (1 / lam) := Real.rpow_le_rpow hbase_nn hbase_le (by positivity)
      _ ≤ c ^ α := Real.rpow_le_rpow_of_exponent_le hc1.le hinv_le

/-- `optObjective d α γ c lam ≤ chosenRadius d α γ c` for any `lam ∈ Set.Ioc (1 / α) 2`. -/
theorem le_chosenRadius {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α) (hγ : ∀ j, 0 ≤ γ j)
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : lam ∈ Set.Ioc (1 / α) 2) :
    optObjective d α γ c lam ≤ chosenRadius d α γ c := by
  rw [chosenRadius_def]
  exact le_csSup (bddAbove_optObjective_image hα hγ hc) ⟨lam, hlam, rfl⟩

/-- Explicit lower bound `(c / targetProd d α γ lam)^(1 / lam) ≤ chosenRadius d α γ c`. -/
theorem rpow_div_le_chosenRadius {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 ≤ γ j) {c lam : ℝ} (hc : 0 ≤ c) (hlam : lam ∈ Set.Ioc (1 / α) 2) :
    (c / targetProd d α γ lam) ^ (1 / lam) ≤ chosenRadius d α γ c := by
  rw [← optObjective_of_gt d α γ c hlam.1]
  exact le_chosenRadius hα hγ hc hlam

/-- Nonnegativity of `chosenRadius` when `α > 1 / 2`, `γ ≥ 0`, `c ≥ 0`. -/
theorem chosenRadius_nonneg {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α) (hγ : ∀ j, 0 ≤ γ j)
    {c : ℝ} (hc : 0 ≤ c) : 0 ≤ chosenRadius d α γ c := by
  have hα0 : 0 < α := by linarith
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  exact (optObjective_nonneg hγ hc 2).trans (le_chosenRadius hα hγ hc h2)

/-- Positivity of `chosenRadius` when `α > 1 / 2`, `γ ≥ 0`, `c > 0`. -/
theorem chosenRadius_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α) (hγ : ∀ j, 0 ≤ γ j)
    {c : ℝ} (hc : 0 < c) : 0 < chosenRadius d α γ c := by
  have hα0 : 0 < α := by linarith
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  exact (optObjective_pos hγ hc h2.1).trans_le (le_chosenRadius hα hγ hc.le h2)

/-- `chosenRadius d α γ 0 = 0` when `α > 1 / 2`. -/
theorem chosenRadius_zero {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α) :
    chosenRadius d α γ 0 = 0 := by
  have hα0 : 0 < α := by linarith
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  have h0 : ∀ lam : ℝ, optObjective d α γ 0 lam = 0 := optObjective_zero_c d hα0.le γ
  have hne : (optObjective d α γ 0 '' Set.Ioc (1 / α) 2).Nonempty := ⟨0, 2, h2, h0 2⟩
  rw [chosenRadius_def]
  exact le_antisymm
    (csSup_le hne (by rintro _ ⟨lam, _, rfl⟩; rw [h0]))
    (le_csSup ⟨0, by rintro _ ⟨lam, _, rfl⟩; rw [h0]⟩ ⟨2, h2, h0 2⟩)

/-- Monotonicity of `chosenRadius` in `c ≥ 0`. -/
theorem chosenRadius_mono {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α) (hγ : ∀ j, 0 ≤ γ j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    chosenRadius d α γ c₁ ≤ chosenRadius d α γ c₂ := by
  have hα0 : 0 < α := by linarith
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  rw [chosenRadius_def]
  refine csSup_le ⟨_, 2, h2, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_trans ?_ (le_chosenRadius hα hγ (hc₁.trans hc) hlam)
  rw [optObjective_of_gt d α γ c₁ hlam.1, optObjective_of_gt d α γ c₂ hlam.1]
  have hlam0 : 0 < lam := lt_trans (one_div_pos.mpr hα0) hlam.1
  exact Real.rpow_le_rpow (div_nonneg hc₁ (targetProd_pos hγ).le)
    (div_le_div_of_nonneg_right hc (targetProd_pos hγ).le) (by positivity)

/-- Upper bound `chosenRadius d α γ c ≤ c ^ α` when `1 ≤ c`. -/
theorem chosenRadius_le_rpow {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 ≤ γ j) {c : ℝ} (hc : 1 ≤ c) : chosenRadius d α γ c ≤ c ^ α := by
  have hα0 : 0 < α := by linarith
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  rw [chosenRadius_def]
  refine csSup_le ⟨_, 2, h2, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rw [optObjective_of_gt d α γ c hlam.1]
  have hlam0 : 0 < lam := lt_trans (one_div_pos.mpr hα0) hlam.1
  have hinv_le : 1 / lam ≤ α := by rw [one_div_le hlam0 hα0]; exact hlam.1.le
  calc
    (c / targetProd d α γ lam) ^ (1 / lam)
        ≤ c ^ (1 / lam) := Real.rpow_le_rpow
          (div_nonneg (zero_le_one.trans hc) (targetProd_pos hγ).le)
          (div_le_self (zero_le_one.trans hc) (one_le_targetProd hγ)) (by positivity)
    _ ≤ c ^ α := Real.rpow_le_rpow_of_exponent_le hc hinv_le

/-- Attainment of `chosenRadius d α γ c` at some `lam ∈ Set.Ioc (1 / α) 2`. -/
theorem exists_mem_Ioc_chosenRadius_eq {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) {c : ℝ} (hc : 0 < c) :
    ∃ lam ∈ Set.Ioc (1 / α) 2, chosenRadius d α γ c = optObjective d α γ c lam := by
  have hα0 : 0 < α := by linarith
  have h12 : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
  have hne : (Set.Icc (1 / α) 2).Nonempty := ⟨2, ⟨h12.le, le_rfl⟩⟩
  obtain ⟨lam₀, hlam₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuousOn_optObjective hd hα hγ hc.le)
  have h2_mem : (2 : ℝ) ∈ Set.Icc (1 / α) 2 := ⟨h12.le, le_rfl⟩
  have hpos : 0 < optObjective d α γ c lam₀ :=
    lt_of_lt_of_le (optObjective_pos (fun j ↦ (hγ j).le) hc h12) (hmax h2_mem)
  have hne_end : lam₀ ≠ 1 / α := by
    intro h
    rw [h, optObjective_of_le d α γ c le_rfl] at hpos
    exact lt_irrefl 0 hpos
  have hIoc : lam₀ ∈ Set.Ioc (1 / α) 2 := ⟨lt_of_le_of_ne hlam₀.1 hne_end.symm, hlam₀.2⟩
  refine ⟨lam₀, hIoc, ?_⟩
  have hne_img : (optObjective d α γ c '' Set.Ioc (1 / α) 2).Nonempty :=
    ⟨optObjective d α γ c lam₀, lam₀, hIoc, rfl⟩
  rw [chosenRadius_def]
  refine le_antisymm ?_ (le_csSup (bddAbove_optObjective_image hα (fun j ↦ (hγ j).le) hc.le)
    ⟨lam₀, hIoc, rfl⟩)
  refine csSup_le hne_img ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hmax ⟨hlam.1.le, hlam.2⟩

/-- Hyperbolic cross cardinality bound at `M = chosenRadius d α γ c`: `|A_{α, γ, M}| ≤ c`. -/
theorem card_hypCross_le_of_chosenRadius {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) {c : ℝ} (hc : 0 ≤ c) :
    ((hypCross d α γ (chosenRadius d α γ c)).card : ℝ) ≤ c := by
  have hα0 : 0 < α := by linarith
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [chosenRadius_zero hα, hypCross_eq_empty_of_nonpos hα0 hγ le_rfl]
    simp
  · obtain ⟨lam, hlam, hEq⟩ := exists_mem_Ioc_chosenRadius_eq hd hα hγ hcpos
    have hMpos : 0 < chosenRadius d α γ c :=
      chosenRadius_pos hα (fun j ↦ (hγ j).le) hcpos
    have hlam0 : 0 < lam := lt_trans (one_div_pos.mpr hα0) hlam.1
    have hpow : (chosenRadius d α γ c) ^ lam = c / targetProd d α γ lam := by
      rw [hEq, optObjective_of_gt d α γ c hlam.1,
        ← Real.rpow_mul (div_nonneg hcpos.le (targetProd_pos fun j ↦ (hγ j).le).le),
        one_div_mul_cancel hlam0.ne', Real.rpow_one]
    calc
      ((hypCross d α γ (chosenRadius d α γ c)).card : ℝ)
          ≤ (chosenRadius d α γ c) ^ lam * targetProd d α γ lam :=
            card_hypCross_le hα0 hγ hMpos hlam.1
      _ = c := by
            rw [hpow, div_mul_cancel₀ _ (targetProd_pos fun j ↦ (hγ j).le).ne']

/-- For `0 < d`, `0 < α`, `γ > 0`, and any `N : ℕ`, `∃ M > 0, N < |A_{α, γ, M}|`. -/
theorem exists_card_hypCross_gt {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (N : ℕ) :
    ∃ M > 0, N < (hypCross d α γ M).card := by
  let j₀ : Fin d := ⟨0, hd⟩
  let M : ℝ := 1 + max 1 (((N : ℝ) ^ α) / γ j₀)
  have hM : 0 < M := by
    have : (0 : ℝ) < max 1 (((N : ℝ) ^ α) / γ j₀) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    linarith
  refine ⟨M, hM, ?_⟩
  let emb : ℕ → (Fin d → ℤ) := fun i ↦ Pi.single j₀ (i : ℤ)
  have hinj : Function.Injective emb := fun a b hab ↦ by
    have h := congr_fun hab j₀
    simp only [emb, Pi.single_eq_same] at h
    exact_mod_cast h
  have hsub : (Finset.range (N + 1)).image emb ⊆ hypCross d α γ M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [mem_hypCross hα hγ]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [emb, Nat.cast_zero, Pi.single_zero, rWeight_zero]
      have h1 : (1 : ℝ) ≤ max 1 (((N : ℝ) ^ α) / γ j₀) := le_max_left _ _
      linarith
    · have hi_pos : (0 : ℤ) ≠ (i : ℤ) := by omega
      rw [rWeight_def, QMC.intVecSupport_single j₀ hi_pos.symm, Finset.prod_singleton]
      simp only [emb, Pi.single_eq_same, Int.cast_natCast, Nat.abs_cast]
      have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hi
      have hpow : (i : ℝ) ^ α / γ j₀ ≤ (N : ℝ) ^ α / γ j₀ :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg i) hiN hα.le) (hγ j₀).le
      exact lt_of_le_of_lt (hpow.trans (le_max_right 1 (((N : ℝ) ^ α) / γ j₀))) (by linarith)
  calc
    N < N + 1 := Nat.lt_succ_self N
    _ = ((Finset.range (N + 1)).image emb).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ (hypCross d α γ M).card := Finset.card_le_card hsub

/-- Positivity of `infRadius` when `0 < d`, `0 < α`, `γ > 0`. -/
theorem infRadius_pos {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (N : ℕ) :
    0 < infRadius d α γ N := by
  let c₀ : ℝ := ∏ j : Fin d, min 1 (γ j)⁻¹
  have hc₀_pos : 0 < c₀ := Finset.prod_pos fun j _ ↦ lt_min zero_lt_one (inv_pos.mpr (hγ j))
  have hc₀_le : ∀ k : Fin d → ℤ, c₀ ≤ rWeight α γ k := fun k ↦ by
    rw [rWeight_def]
    have hsplit : c₀ = (∏ j ∈ QMC.intVecSupport k, min 1 (γ j)⁻¹) *
        ∏ j ∈ Finset.univ \ QMC.intVecSupport k, min 1 (γ j)⁻¹ := by
      dsimp only [c₀]
      rw [← Finset.prod_sdiff (Finset.subset_univ (QMC.intVecSupport k)), mul_comm]
    rw [hsplit]
    conv_rhs => rw [← mul_one (∏ j ∈ QMC.intVecSupport k, |(k j : ℝ)| ^ α / γ j)]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun j _ ↦ (lt_min zero_lt_one
      (inv_pos.mpr (hγ j))).le) (Finset.prod_nonneg fun j _ ↦ ?_)
    · refine prod_le_prod_nonneg _ _ _
        (fun j _ ↦ (lt_min zero_lt_one (inv_pos.mpr (hγ j))).le) fun j hj ↦ ?_
      have hkj1 : (1 : ℝ) ≤ |(k j : ℝ)| := by
        exact_mod_cast Int.one_le_abs (QMC.mem_intVecSupport.mp hj)
      have hpow1 : (1 : ℝ) ≤ |(k j : ℝ)| ^ α := Real.one_le_rpow hkj1 hα.le
      calc
        min 1 (γ j)⁻¹ ≤ (γ j)⁻¹ := min_le_right _ _
        _ = 1 / γ j := (one_div (γ j)).symm
        _ ≤ |(k j : ℝ)| ^ α / γ j := div_le_div_of_nonneg_right hpow1 (hγ j).le
    · conv_rhs => rw [← Finset.prod_const_one (s := Finset.univ \ QMC.intVecSupport k)]
      exact prod_le_prod_nonneg _ _ _
        (fun j _ ↦ (lt_min zero_lt_one (inv_pos.mpr (hγ j))).le) fun j _ ↦ min_le_left _ _
    · exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hγ _).le
  obtain ⟨M₁, hM₁, hcard₁⟩ := exists_card_hypCross_gt hd hα hγ N
  have hne : {M : ℝ | 0 < M ∧ N < (hypCross d α γ M).card}.Nonempty := ⟨M₁, hM₁, hcard₁⟩
  refine lt_of_lt_of_le hc₀_pos ?_
  rw [infRadius_def]
  refine le_csInf hne fun M hM ↦ ?_
  have hnonempty : (hypCross d α γ M).Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hM.2)
  rcases hnonempty with ⟨k, hk⟩
  rw [mem_hypCross hα hγ] at hk
  exact (hc₀_le k).trans hk.le

/-- Equation `eq:def_M`: `|A_{α, γ, infRadius}| ≤ N`. -/
theorem card_hypCross_infRadius_le {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (N : ℕ) :
    (hypCross d α γ (infRadius d α γ N)).card ≤ N := by
  by_contra hlt
  push Not at hlt
  let M₀ := infRadius d α γ N
  have hM₀_pos : 0 < M₀ := infRadius_pos hd hα hγ N
  have hAne : (hypCross d α γ M₀).Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  let rMax := (hypCross d α γ M₀).sup' hAne fun k ↦ rWeight α γ k
  have hrMax_lt : rMax < M₀ := (Finset.sup'_lt_iff hAne).mpr fun k hk ↦
    (mem_hypCross hα hγ).mp hk
  have hrMax_pos : 0 < rMax := by
    rcases hAne with ⟨k, hk⟩
    exact lt_of_lt_of_le (rWeight_pos hγ k) (Finset.le_sup' (fun k ↦ rWeight α γ k) hk)
  let M' : ℝ := (rMax + M₀) / 2
  have hM'_pos : 0 < M' := by dsimp only [M']; linarith
  have hrMax_lt_M' : rMax < M' := by dsimp only [M']; linarith
  have hM'_lt_M₀ : M' < M₀ := by dsimp only [M']; linarith
  have hsub : hypCross d α γ M₀ ⊆ hypCross d α γ M' := fun k hk ↦ by
    rw [mem_hypCross hα hγ]
    exact lt_of_le_of_lt (Finset.le_sup' (fun k ↦ rWeight α γ k) hk) hrMax_lt_M'
  have hM'_mem : M' ∈ {M : ℝ | 0 < M ∧ N < (hypCross d α γ M).card} :=
    ⟨hM'_pos, lt_of_lt_of_le hlt (Finset.card_le_card hsub)⟩
  have hle : M₀ ≤ M' := by
    change infRadius d α γ N ≤ M'
    rw [infRadius_def]
    exact csInf_le ⟨0, fun _ hM ↦ hM.1.le⟩ hM'_mem
  linarith

/-- Equation `eq:MN`: `chosenRadius d α γ N ≤ infRadius d α γ N`. -/
theorem chosenRadius_le_infRadius {d : ℕ} (hd : 0 < d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (N : ℕ) :
    chosenRadius d α γ (N : ℝ) ≤ infRadius d α γ N := by
  have hα0 : 0 < α := by linarith
  obtain ⟨M₁, hM₁, hcard₁⟩ := exists_card_hypCross_gt hd hα0 hγ N
  have hne_inf : {M : ℝ | 0 < M ∧ N < (hypCross d α γ M).card}.Nonempty := ⟨M₁, hM₁, hcard₁⟩
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  rw [infRadius_def]
  refine le_csInf hne_inf fun M hM ↦ ?_
  rw [chosenRadius_def]
  refine csSup_le ⟨_, 2, h2, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rw [optObjective_of_gt d α γ (N : ℝ) hlam.1]
  have hlam0 : 0 < lam := lt_trans (one_div_pos.mpr hα0) hlam.1
  have hcard_le : (N : ℝ) ≤ M ^ lam * targetProd d α γ lam := by
    have h1 : (N : ℝ) ≤ ((hypCross d α γ M).card : ℝ) := by exact_mod_cast hM.2.le
    exact h1.trans (card_hypCross_le hα0 hγ hM.1 hlam.1)
  have hdiv_le : (N : ℝ) / targetProd d α γ lam ≤ M ^ lam :=
    (div_le_iff₀ (targetProd_pos fun j ↦ (hγ j).le)).mpr hcard_le
  calc
    ((N : ℝ) / targetProd d α γ lam) ^ (1 / lam)
        ≤ (M ^ lam) ^ (1 / lam) := Real.rpow_le_rpow
          (div_nonneg (Nat.cast_nonneg N) (targetProd_pos fun j ↦ (hγ j).le).le)
          hdiv_le (by positivity)
    _ = M := by
          rw [← Real.rpow_mul hM.1.le, mul_one_div_cancel hlam0.ne', Real.rpow_one]

/-! ### 3. Dyadic Shell Tail Sum Bound (Lemma 6) -/

/-- Summability of `(korobovSqWeight α γ k)⁻¹` restricted to `ℤ^d \ A_{α, γ, M}`. -/
theorem summable_compl_hypCross_inv_sq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (M : ℝ) :
    Summable fun k : Fin d → ℤ ↦
      if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_inv_korobovSqWeight hα hγ)
  · split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (korobovSqWeight_pos hγ k).le
  · split_ifs
    · exact inv_nonneg.mpr (korobovSqWeight_pos hγ k).le
    · exact le_rfl

/-- Dyadic shell tail bound (generalized to all `M > 0`):
`∑_{k ∉ A_{α, γ, M}} r(k)^{-2} ≤ M^{-(2 - λ)} · 8(3 - λ)/(2 - λ) · ∏_j (1 + 2 γ_j^λ ζ(α λ))`. -/
theorem tsum_compl_hypCross_inv_sq_le_of_pos {d : ℕ} {α lam M : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (hM : 0 < M) (hlam : lam ∈ Set.Ioo (1 / α) 2) :
    (∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) ≤
      (M ^ (2 - lam))⁻¹ * (8 * (3 - lam) / (2 - lam)) * targetProd d α γ lam := by
  classical
  have hα0 : 0 < α := by linarith
  have hx_pos : 0 < 2 - lam := sub_pos.mpr hlam.2
  have hprod_pos : 0 < targetProd d α γ lam := targetProd_pos fun j ↦ (hγ j).le
  have h2x_gt1 : 1 < (2 : ℝ) ^ (2 - lam) := Real.one_lt_rpow one_lt_two hx_pos
  have h2x_sub_pos : 0 < (2 : ℝ) ^ (2 - lam) - 1 := sub_pos.mpr h2x_gt1
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ (lam - 2) := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : (2 : ℝ) ^ (lam - 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hlam.2)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h_exp_ineq : (2 - lam) / 2 < (2 : ℝ) ^ (2 - lam) - 1 := by
    have hadd := Real.add_one_le_exp ((2 - lam) * Real.log 2)
    have hexp : Real.exp ((2 - lam) * Real.log 2) = (2 : ℝ) ^ (2 - lam) := by
      rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two]
    have hmul : (2 - lam) / 2 < (2 - lam) * Real.log 2 := by nlinarith
    linarith
  have h_const_ineq : 4 / ((2 : ℝ) ^ (2 - lam) - 1) ≤ 8 * (3 - lam) / (2 - lam) := by
    have h1 : 4 / ((2 : ℝ) ^ (2 - lam) - 1) ≤ 4 / ((2 - lam) / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (div_pos hx_pos zero_lt_two) h_exp_ineq.le
    have h2 : 4 / ((2 - lam) / 2) = 8 / (2 - lam) := by field_simp; ring
    have h3 : 8 / (2 - lam) ≤ 8 * (3 - lam) / (2 - lam) := by
      refine div_le_div_of_nonneg_right ?_ hx_pos.le
      have h3lam : (1 : ℝ) ≤ 3 - lam := by linarith [hlam.2]
      linarith
    exact h1.trans (h2 ▸ h3)
  have hRHS_nn : 0 ≤ (M ^ (2 - lam))⁻¹ * (8 * (3 - lam) / (2 - lam)) * targetProd d α γ lam :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hM.le _))
      (div_nonneg (mul_nonneg (by norm_num) (by linarith [hlam.2])) hx_pos.le)) hprod_pos.le
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (korobovSqWeight_pos hγ k).le)
    (summable_compl_hypCross_inv_sq hα hγ M)]
  let f : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦
    if k ∈ hypCross d α γ M then 0 else ENNReal.ofReal ((korobovSqWeight α γ k)⁻¹)
  have hf_eq : (fun k ↦ ENNReal.ofReal
      (if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹)) = f := by
    ext k; dsimp only [f]
    split_ifs with h
    · simp
    · rfl
  rw [hf_eq]
  let shell : ℕ → Finset (Fin d → ℤ) := fun n ↦
    hypCross d α γ (2 ^ (n + 1) * M) \ hypCross d α γ (2 ^ n * M)
  have hcover : ∀ k : Fin d → ℤ, k ∉ hypCross d α γ M → ∃ n : ℕ, k ∈ shell n := fun k hk ↦ by
    have hk_ge : M ≤ rWeight α γ k := not_lt.mp ((mem_hypCross hα0 hγ).not.mp hk)
    have hex : ∃ n : ℕ, rWeight α γ k < 2 ^ (n + 1) * M := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (rWeight α γ k / M) (by norm_num : (1 : ℝ) < 2)
      refine ⟨m, ?_⟩
      have h1 : rWeight α γ k < (2 : ℝ) ^ m * M := (div_lt_iff₀ hM).mp hm
      have h2 : (2 : ℝ) ^ m * M ≤ (2 : ℝ) ^ (m + 1) * M :=
        mul_le_mul_of_nonneg_right
          (by rw [pow_succ]; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]) hM.le
      exact lt_of_lt_of_le h1 h2
    refine ⟨Nat.find hex, Finset.mem_sdiff.mpr
      ⟨(mem_hypCross hα0 hγ).mpr (Nat.find_spec hex), ?_⟩⟩
    rw [mem_hypCross hα0 hγ, not_lt]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hn0 | hn_pos
    · simpa [hn0] using hk_ge
    · have hlt_find : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt hn_pos Nat.one_pos
      have hmin := Nat.find_min hex hlt_find
      rw [Nat.sub_add_cancel hn_pos] at hmin
      exact not_lt.mp hmin
  have hpointwise : ∀ k : Fin d → ℤ,
      f k ≤ ∑' n : ℕ, if k ∈ shell n then f k else 0 := fun k ↦ by
    by_cases hk : k ∈ hypCross d α γ M
    · simp [f, hk]
    · obtain ⟨n, hn⟩ := hcover k hk
      calc
        f k = if k ∈ shell n then f k else 0 := by simp [hn]
        _ ≤ ∑' m : ℕ, if k ∈ shell m then f k else 0 :=
          le_tsum (fun m ↦ if k ∈ shell m then f k else 0) n
  have hshell_bound : ∀ n : ℕ, (∑ k ∈ shell n, f k) ≤
      ENNReal.ofReal ((M ^ (2 - lam))⁻¹ * (2 : ℝ) ^ lam * targetProd d α γ lam *
        ((2 : ℝ) ^ (lam - 2)) ^ n) := fun n ↦ by
    have hpow_pos : 0 < (2 : ℝ) ^ n * M := mul_pos (pow_pos zero_lt_two n) hM
    have hpow_pos1 : 0 < (2 : ℝ) ^ (n + 1) * M := mul_pos (pow_pos zero_lt_two (n + 1)) hM
    have hterm_le : ∀ k ∈ shell n, f k ≤ ENNReal.ofReal (((2 : ℝ) ^ n * M) ^ 2)⁻¹ :=
      fun k hk ↦ by
        rw [Finset.mem_sdiff] at hk
        have hnot : (2 : ℝ) ^ n * M ≤ rWeight α γ k :=
          not_lt.mp ((mem_hypCross hα0 hγ).not.mp hk.2)
        have hle_sq : (korobovSqWeight α γ k)⁻¹ ≤ (((2 : ℝ) ^ n * M) ^ 2)⁻¹ := by
          rw [korobovSqWeight_eq_sq]
          exact inv_anti₀ (sq_pos_of_pos hpow_pos)
            (pow_le_pow_left₀ hpow_pos.le hnot 2)
        by_cases hk0 : k ∈ hypCross d α γ M
        · simp only [f, hk0, ↓reduceIte, zero_le]
        · simp only [f, hk0, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal hle_sq
    calc
      ∑ k ∈ shell n, f k
          ≤ ∑ _k ∈ shell n, ENNReal.ofReal (((2 : ℝ) ^ n * M) ^ 2)⁻¹ :=
            Finset.sum_le_sum hterm_le
      _ = ((shell n).card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ n * M) ^ 2)⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((hypCross d α γ (2 ^ (n + 1) * M)).card : ℝ) *
            ENNReal.ofReal (((2 : ℝ) ^ n * M) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← ENNReal.ofReal_natCast]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [shell]
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      _ ≤ ENNReal.ofReal ((2 ^ (n + 1) * M) ^ lam * targetProd d α γ lam) *
            ENNReal.ofReal (((2 : ℝ) ^ n * M) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
            exact card_hypCross_le hα0 hγ hpow_pos1 hlam.1
      _ = ENNReal.ofReal ((M ^ (2 - lam))⁻¹ * (2 : ℝ) ^ lam * targetProd d α γ lam *
            ((2 : ℝ) ^ (lam - 2)) ^ n) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hpow_pos1.le lam)
              hprod_pos.le)]
            congr 1
            have hM2 : ((2 : ℝ) ^ n * M) ^ 2 = ((2 : ℝ) ^ n) ^ 2 * M ^ 2 := by ring
            have h1 : ((2 : ℝ) ^ (n + 1) * M) ^ lam =
                (2 : ℝ) ^ lam * ((2 : ℝ) ^ n) ^ lam * M ^ lam := by
              rw [pow_succ', mul_assoc, Real.mul_rpow zero_lt_two.le
                (mul_nonneg (pow_nonneg zero_lt_two.le n) hM.le),
                Real.mul_rpow (pow_nonneg zero_lt_two.le n) hM.le, mul_assoc]
            have hMlam : M ^ lam * (M ^ 2)⁻¹ = (M ^ (2 - lam))⁻¹ := by
              rw [← Real.rpow_natCast M 2, Nat.cast_ofNat, ← Real.rpow_neg hM.le,
                ← Real.rpow_add hM, ← Real.rpow_neg hM.le, neg_sub]
              ring_nf
            have h2pow : ((2 : ℝ) ^ n) ^ lam * (((2 : ℝ) ^ n) ^ 2)⁻¹ =
                ((2 : ℝ) ^ (lam - 2)) ^ n := by
              have h2n_pos : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two n
              rw [← Real.rpow_natCast ((2 : ℝ) ^ n) 2, Nat.cast_ofNat,
                ← Real.rpow_neg h2n_pos.le, ← Real.rpow_add h2n_pos,
                ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_lt_two.le,
                ← sub_eq_add_neg, mul_comm (n : ℝ) (lam - 2),
                Real.rpow_mul zero_lt_two.le, Real.rpow_natCast]
            calc
              (2 ^ (n + 1) * M) ^ lam * targetProd d α γ lam * (((2 : ℝ) ^ n * M) ^ 2)⁻¹
                  = ((2 : ℝ) ^ lam * ((2 : ℝ) ^ n) ^ lam * M ^ lam) * targetProd d α γ lam *
                      ((((2 : ℝ) ^ n) ^ 2)⁻¹ * (M ^ 2)⁻¹) := by
                        rw [h1, hM2, mul_inv]
              _ = (M ^ lam * (M ^ 2)⁻¹) * (2 : ℝ) ^ lam * targetProd d α γ lam *
                    (((2 : ℝ) ^ n) ^ lam * (((2 : ℝ) ^ n) ^ 2)⁻¹) := by ring
              _ = (M ^ (2 - lam))⁻¹ * (2 : ℝ) ^ lam * targetProd d α γ lam *
                    ((2 : ℝ) ^ (lam - 2)) ^ n := by rw [hMlam, h2pow]
  have hgeom : (∑' n : ℕ, ((2 : ℝ) ^ (lam - 2)) ^ n) =
      (2 : ℝ) ^ (2 - lam) / ((2 : ℝ) ^ (2 - lam) - 1) := by
    rw [tsum_geometric_of_lt_one hr_nonneg hr_lt1]
    have hmul_eq : (1 - (2 : ℝ) ^ (lam - 2)) * (2 : ℝ) ^ (2 - lam) = (2 : ℝ) ^ (2 - lam) - 1 := by
      rw [sub_mul, one_mul, ← Real.rpow_add zero_lt_two]
      simp
    rw [eq_div_iff h2x_sub_pos.ne', inv_mul_eq_iff_eq_mul₀
      (sub_ne_zero.mpr hr_lt1.ne')]
    linarith
  have h2mul : (2 : ℝ) ^ lam * ((2 : ℝ) ^ (2 - lam) / ((2 : ℝ) ^ (2 - lam) - 1)) =
      4 / ((2 : ℝ) ^ (2 - lam) - 1) := by
    rw [← mul_div_assoc, ← Real.rpow_add zero_lt_two, add_sub_cancel]
    norm_num
  calc
    ∑' k : Fin d → ℤ, f k
        ≤ ∑' k : Fin d → ℤ, ∑' n : ℕ, if k ∈ shell n then f k else 0 :=
          tsum_le_tsum hpointwise
    _ = ∑' n : ℕ, ∑' k : Fin d → ℤ, if k ∈ shell n then f k else 0 := tsum_comm
    _ = ∑' n : ℕ, ∑ k ∈ shell n, f k := tsum_congr fun n ↦
          (tsum_eq_sum (s := shell n) fun k hk ↦ by simp [hk]).trans
            (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((M ^ (2 - lam))⁻¹ * (2 : ℝ) ^ lam *
          targetProd d α γ lam * ((2 : ℝ) ^ (lam - 2)) ^ n) :=
          tsum_le_tsum hshell_bound
    _ = ENNReal.ofReal (∑' n : ℕ, ((M ^ (2 - lam))⁻¹ * (2 : ℝ) ^ lam *
          targetProd d α γ lam * ((2 : ℝ) ^ (lam - 2)) ^ n)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg]
          · intro n
            exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hM.le _))
              (Real.rpow_nonneg zero_le_two _)) hprod_pos.le) (pow_nonneg hr_nonneg n)
          · exact (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left _
    _ ≤ ENNReal.ofReal ((M ^ (2 - lam))⁻¹ * (8 * (3 - lam) / (2 - lam)) *
          targetProd d α γ lam) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left, hgeom]
          calc
            (M ^ (2 - lam))⁻¹ * (2 : ℝ) ^ lam * targetProd d α γ lam *
                ((2 : ℝ) ^ (2 - lam) / ((2 : ℝ) ^ (2 - lam) - 1))
                = (M ^ (2 - lam))⁻¹ * (4 / ((2 : ℝ) ^ (2 - lam) - 1)) *
                    targetProd d α γ lam := by
                      rw [← h2mul]; ring
            _ ≤ (M ^ (2 - lam))⁻¹ * (8 * (3 - lam) / (2 - lam)) *
                  targetProd d α γ lam := by
                    refine mul_le_mul_of_nonneg_right ?_ hprod_pos.le
                    exact mul_le_mul_of_nonneg_left h_const_ineq
                      (inv_nonneg.mpr (Real.rpow_nonneg hM.le _))

/-- Lemma 6 (`lem_sum`): tail sum bound for `(korobovSqWeight α γ k)⁻¹` outside
`hypCross d α γ M` when `1 ≤ M` and `lam ∈ (1 / α, 2)`. -/
theorem tsum_compl_hypCross_inv_sq_le {d : ℕ} {α lam M : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (hM : 1 ≤ M) (hlam : lam ∈ Set.Ioo (1 / α) 2) :
    (∑' k : Fin d → ℤ, if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) ≤
      (M ^ (2 - lam))⁻¹ * (8 * (3 - lam) / (2 - lam)) * targetProd d α γ lam :=
  tsum_compl_hypCross_inv_sq_le_of_pos hα hγ (zero_lt_one.trans_le hM) hlam

end Papers.arxiv_2511_09071
