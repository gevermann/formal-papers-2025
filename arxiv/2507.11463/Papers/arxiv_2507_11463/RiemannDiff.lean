module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajrudin Fejzić, "The
   Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes",
   arXiv:2507.11463v2, https://arxiv.org/abs/2507.11463. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11463.Defs

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Riemann Differences, Peano Differentiability, and the MZ Equivalence

Formalizes Section 1 and Section 2 of `arXiv:2507.11463v2` (`Th11.tex`,
lines 62–241): the Lagrange moment system, the implication from Peano differentiability to Riemann
differentiability, the equivalence between Peano-Riemann recovery and the Marcinkiewicz-Zygmund
(MZ) property, counterexamples showing necessity of continuity, measurability, and lower-order
Peano derivatives, and rescaling invariance of the difference order and MZ property.

## Main declarations

* `Papers.arxiv_2507_11463.riemannWeights_sum_eval_poly`,
  `Papers.arxiv_2507_11463.riemannWeights_sum_pow_lt`,
  `Papers.arxiv_2507_11463.riemannWeights_sum_pow_eq`,
  `Papers.arxiv_2507_11463.riemann_isRealDifferenceOfOrder`,
  `Papers.arxiv_2507_11463.riemann_isDifferenceOfOrder`:
  Lagrange weight evaluation and the moment identities of Eq. (1).
* `Papers.arxiv_2507_11463.hasRiemannDerivAt_of_hasPeanoDerivAt`,
  `Papers.arxiv_2507_11463.riemannDeriv_eq_of_hasPeanoDerivAt`,
  `Papers.arxiv_2507_11463.hasRiemannDerivAt_of_contDiffAt`:
  existence and value coincidence of the Riemann derivative under Peano or classical smoothness.
* `Papers.arxiv_2507_11463.peanoDifferentiableAt_of_riemannDifferentiableAt_of_hasRealMZProperty`,
  `Papers.arxiv_2507_11463.riemann_mz_iff`:
  equivalence of the Peano-from-Riemann implication with `HasRealMZProperty`.
* `Papers.arxiv_2507_11463.example_2_1`,
  `Papers.arxiv_2507_11463.example_2_2`:
  Section 2 counterexamples for Lebesgue non-measurable additive maps and measurable
  `o(h ^ (n - 2))` maps.
* `Papers.arxiv_2507_11463.diffOp_rescale_isDifferenceOfOrder_iff`,
  `Papers.arxiv_2507_11463.diffOp_rescale_hasMZProperty_iff`,
  `Papers.arxiv_2507_11463.realDiffOp_rescale_isRealDifferenceOfOrder_iff`,
  `Papers.arxiv_2507_11463.realDiffOp_rescale_hasRealMZProperty_iff`:
  invariance of order and the MZ property under coefficient and node rescaling.

## Source correspondence

Corresponds to Section 1 (Eq. (1), `Th11.tex:62-132`) and Section 2
(`Th11.tex:145-241`: Examples 1–2, Definition 3, Lemma 4) of `arXiv:2507.11463v2`.

## Formalization Notes

None in Sections 1–2.
-/

public section

namespace Papers.arxiv_2507_11463

open Asymptotics Filter Topology
open scoped Nat Polynomial

/-! ### 1. Lagrange Moment Identities (Eq. (1.1)) -/

section LagrangeMoments

/-- The Lagrange nodal weights `riemannWeights b` extract the degree-`n` coefficient `P.coeff n`
from any real polynomial `P` of degree strictly less than `n + 1` at distinct nodes `b`. -/
theorem riemannWeights_sum_eval_poly {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) (P : ℝ[X]) (hP : P.degree < ↑(n + 1)) :
    ∑ k : Fin (n + 1), riemannWeights b k * P.eval (b k) = P.coeff n := by
  have hlag := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin (n + 1))))
    hb.injOn (by simpa [Finset.card_univ] using hP)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hlag
  refine Eq.trans ?_ hlag.symm
  exact Finset.sum_congr rfl fun k _ ↦ by rw [riemannWeights_apply, div_eq_mul_inv, mul_comm]

/-- For distinct nodes `b : Fin (n + 1) → ℝ` and `j < n`, the weighted moment
`∑ k, riemannWeights b k * b k ^ j` vanishes. -/
theorem riemannWeights_sum_pow_lt {n j : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) (hj : j < n) :
    ∑ k : Fin (n + 1), riemannWeights b k * b k ^ j = 0 := by
  have hdeg : (Polynomial.X ^ j : ℝ[X]).degree < ↑(n + 1) := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (lt_trans hj (Nat.lt_succ_self n))
  simpa [hj.ne'] using riemannWeights_sum_eval_poly hb (Polynomial.X ^ j) hdeg

/-- For distinct nodes `b : Fin (n + 1) → ℝ`, the `n`-th weighted moment
`∑ k, riemannWeights b k * b k ^ n` equals `1`. -/
theorem riemannWeights_sum_pow_eq {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) :
    ∑ k : Fin (n + 1), riemannWeights b k * b k ^ n = 1 := by
  have hdeg : (Polynomial.X ^ n : ℝ[X]).degree < ↑(n + 1) := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  simpa using riemannWeights_sum_eval_poly hb (Polynomial.X ^ n) hdeg

/-- The Lagrange-weighted Riemann difference operator `realDiffOp Finset.univ (riemannWeights b) b`
is a real difference operator of order `n` whenever the nodes `b` are injective. -/
theorem riemann_isRealDifferenceOfOrder {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) :
    IsRealDifferenceOfOrder Finset.univ (riemannWeights b) b n := by
  rw [isRealDifferenceOfOrder_iff_sum]
  exact ⟨fun j hj ↦ riemannWeights_sum_pow_lt hb hj,
    by rw [riemannWeights_sum_pow_eq hb]; exact one_ne_zero⟩

/-- The complexified Lagrange-weighted Riemann difference operator is a complex difference
operator of order `n` whenever the nodes `b` are injective. -/
theorem riemann_isDifferenceOfOrder {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) :
    IsDifferenceOfOrder Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b n :=
  (isRealDifferenceOfOrder_iff_complex Finset.univ (riemannWeights b) b n).mp
    (riemann_isRealDifferenceOfOrder hb)

end LagrangeMoments

/-! ### 2. Peano Differentiability Implies Riemann Differentiability -/

section PeanoToRiemann

private lemma eq_zero_of_isLittleO_nhds_zero {g : ℝ → ℝ} {n : ℕ}
    (hg : g =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n) : g 0 = 0 := by
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  obtain ⟨s, hs, hbs⟩ := (hg.bound hε).exists_mem
  have h0 := hbs 0 (mem_of_mem_nhds hs)
  simp only [Real.norm_eq_abs, abs_pow, abs_zero] at h0
  have hpow0 : (0 : ℝ) ^ n ≤ 1 := by cases n <;> simp
  calc |g 0| ≤ ε * (0 : ℝ) ^ n := h0
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hpow0 hε.le
    _ = 0 + ε := by ring

private lemma riemannDiff_add_poly_decomp {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) (f : ℝ → ℝ) (c : ℝ) (v : Fin n → ℝ) (fn h : ℝ) :
    riemannDiff b f c h = fn / (n ! : ℝ) * h ^ n + realDiffOp Finset.univ (riemannWeights b) b
      (fun t : ℝ ↦
        f (c + t) - (∑ j : Fin n, v j / ((j : ℕ)! : ℝ) * t ^ (j : ℕ) + fn / (n ! : ℝ) * t ^ n))
      h := by
  let err : ℝ → ℝ := fun t ↦
    f (c + t) - (∑ j : Fin n, v j / ((j : ℕ)! : ℝ) * t ^ (j : ℕ) + fn / (n ! : ℝ) * t ^ n)
  have hf_eq : ∀ t : ℝ, f (c + t) =
      (∑ j : Fin n, v j / ((j : ℕ)! : ℝ) * t ^ (j : ℕ)) + fn / (n ! : ℝ) * t ^ n + err t :=
    fun t ↦ by dsimp only [err]; ring
  change riemannDiff b f c h = fn / (n ! : ℝ) * h ^ n +
    realDiffOp Finset.univ (riemannWeights b) b err h
  simp only [riemannDiff_apply, realDiffOp_apply, hf_eq, mul_add, Finset.sum_add_distrib]
  have hpoly : (∑ k : Fin (n + 1), riemannWeights b k *
      ∑ j : Fin n, v j / ((j : ℕ)! : ℝ) * (b k * h) ^ (j : ℕ)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (∑ k : Fin (n + 1), riemannWeights b k *
        (v j / ((j : ℕ)! : ℝ) * (b k * h) ^ (j : ℕ))) =
        (v j / ((j : ℕ)! : ℝ) * h ^ (j : ℕ)) *
          ∑ k : Fin (n + 1), riemannWeights b k * b k ^ (j : ℕ) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring]
    rw [riemannWeights_sum_pow_lt hb j.isLt, mul_zero]
  have htop : (∑ k : Fin (n + 1), riemannWeights b k * (fn / (n ! : ℝ) * (b k * h) ^ n)) =
      fn / (n ! : ℝ) * h ^ n := by
    rw [show (∑ k : Fin (n + 1), riemannWeights b k * (fn / (n ! : ℝ) * (b k * h) ^ n)) =
        (fn / (n ! : ℝ) * h ^ n) * ∑ k : Fin (n + 1), riemannWeights b k * b k ^ n from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring]
    rw [riemannWeights_sum_pow_eq hb, mul_one]
  rw [hpoly, zero_add, htop]

/-- Existence of an `n`-th order Peano derivative `fn` of `f` at `c` implies existence of the
`n`-th Riemann derivative at `c` with the same value `fn` for any injective node family `b`. -/
theorem hasRiemannDerivAt_of_hasPeanoDerivAt {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) {f : ℝ → ℝ} {c fn : ℝ}
    (hf : Real.HasPeanoDerivAt f c n fn) :
    HasRiemannDerivAt b f c fn := by
  rw [Real.hasPeanoDerivAt_iff] at hf
  obtain ⟨v, hv⟩ := hf
  let err : ℝ → ℝ := fun t ↦
    f (c + t) - (∑ j : Fin n, v j / ((j : ℕ)! : ℝ) * t ^ (j : ℕ) + fn / (n ! : ℝ) * t ^ n)
  have hDerr : realDiffOp Finset.univ (riemannWeights b) b err =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n :=
    realDiffOp_isLittleO_of_apply_zero Finset.univ (riemannWeights b) b
      (hv.mono nhdsWithin_le_nhds) (eq_zero_of_isLittleO_nhds_zero hv)
  rw [hasRiemannDerivAt_iff]
  have hlim : Tendsto
      (fun h : ℝ ↦ fn + (n ! : ℝ) * (realDiffOp Finset.univ (riemannWeights b) b err h / h ^ n))
      (𝓝[≠] 0) (𝓝 fn) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hDerr.tendsto_div_nhds_zero)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [riemannDiff_add_poly_decomp hb f c v fn h]
  change fn + (n ! : ℝ) * (realDiffOp Finset.univ (riemannWeights b) b err h / h ^ n) =
    (n ! : ℝ) * (fn / (n ! : ℝ) * h ^ n +
      realDiffOp Finset.univ (riemannWeights b) b err h) / h ^ n
  field_simp [pow_ne_zero n (hh : h ≠ 0), hfac]

/-- Whenever `f` has `n`-th order Peano derivative `fn` at `c`, the Riemann derivative
`riemannDeriv b f c` equals `fn`. -/
theorem riemannDeriv_eq_of_hasPeanoDerivAt {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) {f : ℝ → ℝ} {c fn : ℝ}
    (hf : Real.HasPeanoDerivAt f c n fn) :
    riemannDeriv b f c = fn :=
  (riemannDeriv_spec
    ((riemannDifferentiableAt_iff _ _ _).mpr ⟨fn, hasRiemannDerivAt_of_hasPeanoDerivAt hb hf⟩)).eq
    (hasRiemannDerivAt_of_hasPeanoDerivAt hb hf)

/-- Any function `f : ℝ → ℝ` that is `C ^ n` at `c` has `n`-th Riemann derivative equal to
`iteratedDeriv n f c` at `c`. -/
theorem hasRiemannDerivAt_of_contDiffAt {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) {f : ℝ → ℝ} {c : ℝ} (hf : ContDiffAt ℝ n f c) :
    HasRiemannDerivAt b f c (iteratedDeriv n f c) :=
  hasRiemannDerivAt_of_hasPeanoDerivAt hb hf.hasPeanoDerivAt

end PeanoToRiemann

/-! ### 3. Equivalence of Peano Recovery and the MZ Property -/

section MZEquivalence

private lemma isLittleO_nhds_zero_of_nhdsWithin_ne {f : ℝ → ℝ} {n : ℕ}
    (hf0 : f 0 = 0) (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) :
    f =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ n := by
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  filter_upwards [eventually_nhdsWithin_iff.mp (hf hε)] with h hh
  by_cases hh0 : h = 0
  · simp only [hh0, hf0, norm_zero]; exact mul_nonneg hε.le (norm_nonneg _)
  · exact hh hh0

private lemma isLittleO_pow_lt_nhds_zero {m k : ℕ} (hkm : k < m) :
    (fun h : ℝ ↦ h ^ m) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ k := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hε)] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  simp only [Real.norm_eq_abs, abs_pow]
  calc |h| ^ m ≤ |h| ^ (k + 1) := pow_le_pow_of_le_one (abs_nonneg h)
        (hh.le.trans (min_le_left _ _)) hkm
    _ = |h| * |h| ^ k := pow_succ' _ _
    _ ≤ ε * |h| ^ k := mul_le_mul_of_nonneg_right
        (hh.le.trans (min_le_right _ _)) (pow_nonneg (abs_nonneg h) k)

private lemma tendsto_mul_nhdsWithin_ne {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc0 : Tendsto (fun h : ℝ ↦ c * h) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at hc0
    exact hc0.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun h hh ↦ mul_ne_zero hc hh

/-- If `realDiffOp Finset.univ (riemannWeights b) b` has the real MZ property of order `n ≥ 1`,
then existence of all lower-order Peano derivatives `k < n` together with Riemann
differentiability at `c` implies `n`-th order Peano differentiability at `c`, with matching
derivative values. -/
theorem peanoDifferentiableAt_of_riemannDifferentiableAt_of_hasRealMZProperty {n : ℕ}
    (hn : 1 ≤ n) {b : Fin (n + 1) → ℝ} (hb : Function.Injective b)
    (hmz : HasRealMZProperty Finset.univ (riemannWeights b) b n) {f : ℝ → ℝ} {c : ℝ}
    (hlow : ∀ k < n, PeanoDifferentiableAt f c k)
    (hriem : RiemannDifferentiableAt b f c) :
    PeanoDifferentiableAt f c n ∧ peanoDeriv f c n = riemannDeriv b f c := by
  let L : ℝ := riemannDeriv b f c
  have hL : HasRiemannDerivAt b f c L := riemannDeriv_spec hriem
  let v : Fin n → ℝ := fun k ↦ peanoDeriv f c k.val
  let g : ℝ → ℝ := fun h ↦
    f (c + h) - (∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * h ^ (k : ℕ) + L / (n ! : ℝ) * h ^ n)
  have htay : (fun h : ℝ ↦
      f (c + h) - ∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * h ^ (k : ℕ)) =o[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h ^ (n - 1) :=
    peanoDeriv_taylor_isLittleO hn (hlow (n - 1) (Nat.sub_lt hn zero_lt_one))
  have hpow : (fun h : ℝ ↦ L / (n ! : ℝ) * h ^ n) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ (n - 1) :=
    (Asymptotics.isBigO_const_mul_self (L / (n ! : ℝ)) _ _).trans_isLittleO
      (isLittleO_pow_lt_nhds_zero (Nat.sub_lt hn zero_lt_one))
  have hg_prev : g =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1) :=
    ((htay.sub hpow).congr_left fun h ↦ by dsimp only [g]; ring).mono nhdsWithin_le_nhds
  have hg_diff_eq : ∀ h : ℝ, realDiffOp Finset.univ (riemannWeights b) b g h =
      riemannDiff b f c h - L / (n ! : ℝ) * h ^ n := fun h ↦ by
    have hd := riemannDiff_add_poly_decomp hb f c v L h
    change riemannDiff b f c h = L / (n ! : ℝ) * h ^ n +
      realDiffOp Finset.univ (riemannWeights b) b g h at hd
    linarith
  have hg_diff : realDiffOp Finset.univ (riemannWeights b) b g =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := by
    rw [isLittleO_nhdsWithin_ne_pow_iff_tendsto]
    rw [hasRiemannDerivAt_iff] at hL
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hlim : Tendsto (fun h : ℝ ↦ |(n ! : ℝ) * riemannDiff b f c h / h ^ n - L| / (n ! : ℝ))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_div] using
        ((hL.sub (tendsto_const_nhds (x := L))).abs).div_const (n ! : ℝ)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
    have hpow_pos : 0 < |h| ^ n := pow_pos (abs_pos.mpr hh0) n
    rw [hg_diff_eq h, Real.norm_eq_abs, show (n ! : ℝ) * riemannDiff b f c h / h ^ n - L =
      ((n ! : ℝ) * (riemannDiff b f c h - L / (n ! : ℝ) * h ^ n)) / h ^ n by
      field_simp [pow_ne_zero n hh0, hfac_pos.ne']]
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
    field_simp [hfac_pos.ne', hpow_pos.ne']
  have hg_ne : g =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n :=
    (hasRealMZProperty_iff Finset.univ (riemannWeights b) b n).mp hmz g hg_prev hg_diff
  have hg0 : g 0 = 0 := by
    have hv0 : v ⟨0, hn⟩ = f c :=
      ((hasPeanoDerivAt_zero_iff f c (v ⟨0, hn⟩)).mp (peanoDeriv_spec (hlow 0 hn))).1
    have hsum0 : ∑ k : Fin n, v k / ((k : ℕ)! : ℝ) * (0 : ℝ) ^ (k : ℕ) = f c := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [hv0]
      · intro k _ hk; simp [zero_pow (fun h0 ↦ hk (Fin.ext h0))]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    dsimp only [g]
    rw [add_zero, hsum0, zero_pow (by omega : n ≠ 0), mul_zero, add_zero, sub_self]
  have hpeano : Real.HasPeanoDerivAt f c n L :=
    (Real.hasPeanoDerivAt_iff f c n L).mpr ⟨v, isLittleO_nhds_zero_of_nhdsWithin_ne hg0 hg_ne⟩
  exact ⟨(peanoDifferentiableAt_iff _ _ _).mpr ⟨L, hpeano⟩, peanoDeriv_eq_of_hasPeanoDerivAt hpeano⟩

/-- The Peano-from-Riemann implication holds for nodes `b : Fin (n + 1) → ℝ` (`n ≥ 1`) at all
functions and points if and only if the difference operator `realDiffOp Finset.univ
(riemannWeights b) b` has the real Marcinkiewicz-Zygmund property of order `n`. -/
theorem riemann_mz_iff {n : ℕ} (hn : 1 ≤ n) {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) :
    (∀ (f : ℝ → ℝ) (c : ℝ),
      (∀ k < n, PeanoDifferentiableAt f c k) →
        RiemannDifferentiableAt b f c → PeanoDifferentiableAt f c n) ↔
      HasRealMZProperty Finset.univ (riemannWeights b) b n := by
  constructor
  · intro hpeano
    rw [hasRealMZProperty_iff]
    intro g hg hRg
    let g' : ℝ → ℝ := fun x ↦ if x = 0 then 0 else g x
    have hg0_of_node_zero : ∀ k : Fin (n + 1), b k = 0 → g 0 = 0 := by
      intro k hbk
      let Φ : ℝ → ℝ := fun h ↦
        realDiffOp Finset.univ (riemannWeights b) b g h -
          ∑ j ∈ Finset.univ.erase k, riemannWeights b j * g (b j * h)
      have hΦ_const : ∀ h : ℝ, Φ h = riemannWeights b k * g 0 := fun h ↦ by
        dsimp only [Φ]
        rw [realDiffOp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hbk, zero_mul]
        ring
      have hΦ_lim : Tendsto Φ (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (realDiffOp Finset.univ (riemannWeights b) b g) (𝓝[≠] 0) (𝓝 0) :=
          tendsto_zero_of_isLittleO_nhdsWithin_ne_pow hRg
        have hg_lim : Tendsto g (𝓝[≠] 0) (𝓝 0) :=
          tendsto_zero_of_isLittleO_nhdsWithin_ne_pow hg
        have hterm : ∀ j ∈ Finset.univ.erase k,
            Tendsto (fun h : ℝ ↦ riemannWeights b j * g (b j * h)) (𝓝[≠] 0) (𝓝 0) := fun j hj ↦ by
          have hbj0 : b j ≠ 0 := by rw [← hbk]; exact hb.ne (Finset.mem_erase.mp hj).1
          have hc : Tendsto (fun h : ℝ ↦ g (b j * h)) (𝓝[≠] 0) (𝓝 0) :=
            hg_lim.comp (tendsto_mul_nhdsWithin_ne hbj0)
          simpa only [mul_zero] using (tendsto_const_nhds (x := riemannWeights b j)).mul hc
        have h2 := tendsto_finsetSum (Finset.univ.erase k) hterm
        rw [Finset.sum_const_zero] at h2
        simpa only [sub_zero] using h1.sub h2
      have hΦ_eq : riemannWeights b k * g 0 = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun h ↦ (hΦ_const h).symm) hΦ_lim
      exact (mul_eq_zero.mp hΦ_eq).resolve_left (riemannWeights_ne_zero hb k)
    have hg'_eq : g' =ᶠ[𝓝[≠] 0] g :=
      eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ by simp [g', hh]
    have hg'_prev : g' =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1) :=
      hg.congr' hg'_eq.symm EventuallyEq.rfl
    have hg'_peano_zero : ∀ k < n, Real.HasPeanoDerivAt g' 0 k 0 := fun k hk ↦ by
      have hg'_nhds := isLittleO_nhds_zero_of_nhdsWithin_ne (by simp [g'])
        (isLittleO_nhdsWithin_ne_pow_of_le (Nat.le_sub_one_of_lt hk) hg'_prev)
      exact (Real.hasPeanoDerivAt_iff g' 0 k 0).mpr ⟨fun _ ↦ 0, by simpa using hg'_nhds⟩
    have hlow' : ∀ k < n, PeanoDifferentiableAt g' 0 k :=
      fun k hk ↦ (peanoDifferentiableAt_iff _ _ _).mpr ⟨0, hg'_peano_zero k hk⟩
    have hD_eq : ∀ h : ℝ, h ≠ 0 →
        riemannDiff b g' 0 h = realDiffOp Finset.univ (riemannWeights b) b g h := fun h hh ↦ by
      rw [riemannDiff_zero_eq_realDiffOp, realDiffOp_apply, realDiffOp_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hbk : b k = 0
      · simp [g', hbk, hg0_of_node_zero k hbk]
      · simp [g', mul_ne_zero hbk hh]
    have hriem' : HasRiemannDerivAt b g' 0 0 := by
      rw [hasRiemannDerivAt_iff]
      have hlim : Tendsto
          (fun h : ℝ ↦ (n ! : ℝ) * (realDiffOp Finset.univ (riemannWeights b) b g h / h ^ n))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hRg.tendsto_div_nhds_zero
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [hD_eq h hh, mul_div_assoc]
    obtain ⟨fn, hfn⟩ := (peanoDifferentiableAt_iff _ _ _).mp
      (hpeano g' 0 hlow' ((riemannDifferentiableAt_iff _ _ _).mpr ⟨0, hriem'⟩))
    have hfn_zero : fn = 0 := (hasRiemannDerivAt_of_hasPeanoDerivAt hb hfn).eq hriem'
    rw [Real.hasPeanoDerivAt_iff] at hfn
    obtain ⟨v, hv⟩ := hfn
    have hv_zero : ∀ j : Fin n, v j = 0 := fun j ↦
      (hasPeanoDerivAt_lt_of_witness j.isLt hv).eq (hg'_peano_zero j.val j.isLt)
    have hg'_nhds : g' =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ n :=
      hv.congr_left fun h ↦ by simp [hfn_zero, hv_zero]
    exact (hg'_nhds.mono nhdsWithin_le_nhds).congr' hg'_eq EventuallyEq.rfl
  · intro hmz f c hlow hriem
    exact (peanoDifferentiableAt_of_riemannDifferentiableAt_of_hasRealMZProperty
      hn hb hmz hlow hriem).1

end MZEquivalence

/-! ### 4. Necessary Conditions: Section 2 Counterexamples -/

section NecessaryConditions

private lemma countable_adjoin_rat_range {n : ℕ} (b : Fin (n + 1) → ℝ) :
    ((IntermediateField.adjoin ℚ (Set.range b) : IntermediateField ℚ ℝ) : Set ℝ).Countable := by
  let s : Set ℝ := Set.range (algebraMap ℚ ℝ) ∪ Set.range b
  have hs_le : Cardinal.mk s ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr
      ((Set.countable_range (algebraMap ℚ ℝ)).union (Set.finite_range b).countable)
  have hcl_count : (Subfield.closure s : Set ℝ).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp
      ((Subfield.cardinalMk_closure_le_max s).trans (max_le hs_le le_rfl))
  change ((IntermediateField.adjoin ℚ (Set.range b)).toSubfield : Set ℝ).Countable
  rwa [IntermediateField.adjoin_toSubfield]

/-- There exists an additive map `f : ℝ → ℝ` (constructed via a Hamel extension over
`ℚ(b_1, ..., b_{n+1})`) whose `n`-th Riemann derivative vanishes everywhere for `n ≥ 2`, yet `f`
is nowhere continuous, not Lebesgue measurable (`¬ AEMeasurable f volume` and
`¬ NullMeasurable f volume`), and nowhere `n`-times Peano differentiable. -/
theorem example_2_1 {n : ℕ} (hn : 2 ≤ n) {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) :
    ∃ f : ℝ → ℝ,
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧
      (∀ c : ℝ, HasRiemannDerivAt b f c 0) ∧
      (∀ c : ℝ, ¬ ContinuousAt f c) ∧
      ¬ AEMeasurable f MeasureTheory.volume ∧
      ¬ MeasureTheory.NullMeasurable f MeasureTheory.volume ∧
      (∀ c : ℝ, ¬ PeanoDifferentiableAt f c n) := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range b)
  have hF_vol : MeasureTheory.volume (F : Set ℝ) = 0 :=
    (countable_adjoin_rat_range b).measure_zero MeasureTheory.volume
  have hα_ex : ∃ α : ℝ, α ∉ (F : Set ℝ) := by
    by_contra h; push Not at h
    have htop : MeasureTheory.volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
    rw [(Set.eq_univ_of_forall h).symm, hF_vol] at htop
    exact ENNReal.zero_ne_top htop
  obtain ⟨α, hα⟩ := hα_ex
  let p : Submodule F ℝ := Submodule.span F {(1 : ℝ)}
  have hαp : α ∉ p := fun hmem ↦ by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    exact hα ((by simpa [Algebra.smul_def] using hq : (q : ℝ) = α) ▸ q.2)
  obtain ⟨psi, hpsip, hpsiα⟩ :=
    LinearMap.exists_extend_of_notMem (K := F) (V := ℝ) (V' := F) 0 hαp 1
  let f : ℝ → ℝ := fun x ↦ (psi x : ℝ)
  have hf_add : ∀ x y : ℝ, f (x + y) = f x + f y := fun x y ↦ by
    change ((psi (x + y) : F) : ℝ) = (psi x : ℝ) + (psi y : ℝ)
    rw [map_add]; rfl
  have hf_smul : ∀ (q : F) (x : ℝ), f ((q : ℝ) * x) = (q : ℝ) * f x := fun q x ↦ by
    have hsm : (q : ℝ) * x = q • x := by rw [Algebra.smul_def]; rfl
    change ((psi ((q : ℝ) * x) : F) : ℝ) = (q : ℝ) * (psi x : ℝ)
    rw [hsm, LinearMap.map_smul]; rfl
  have hf1 : f 1 = 0 := by
    have h0 := LinearMap.congr_fun hpsip ⟨1, Submodule.mem_span_singleton_self 1⟩
    change psi 1 = 0 at h0; simp [f, h0]
  have hfα : f α = 1 := by simp [f, hpsiα]
  let fHom : ℝ →+ ℝ := { toFun := f, map_zero' := by simp [f], map_add' := hf_add }
  have hnotlin : ¬ ∀ x : ℝ, f x = f 1 * x := fun hlin ↦ by
    have h := hlin α; rw [hfα, hf1, zero_mul] at h; exact one_ne_zero h
  have hnc : ∀ c : ℝ, ¬ ContinuousAt f c := fun c hc ↦
    hnotlin (Real.eq_mul_one_of_continuousAt (f := fHom) hc)
  have hnae : ¬ AEMeasurable f MeasureTheory.volume := fun hm ↦
    hnotlin (Real.eq_mul_one_of_aemeasurable (f := fHom) hm)
  have hnnm : ¬ MeasureTheory.NullMeasurable f MeasureTheory.volume := fun hm ↦ by
    let E : ℕ → Set ℝ := fun k ↦ f ⁻¹' Set.Iic (k : ℝ)
    have hE_meas : ∀ k : ℕ, MeasureTheory.NullMeasurableSet (E k) MeasureTheory.volume :=
      fun k ↦ hm measurableSet_Iic
    have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℕ, E k := fun x _ ↦
      Set.mem_iUnion.mpr (exists_nat_ge (f x))
    have hnot0 : ¬ ∀ k : ℕ, MeasureTheory.volume (E k) = 0 := fun h0 ↦ by
      have huniv : MeasureTheory.volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
      have hle : MeasureTheory.volume (Set.univ : Set ℝ) ≤ 0 :=
        (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_iUnion_null h0).le
      rw [huniv] at hle
      exact ENNReal.top_ne_zero (le_antisymm hle bot_le)
    push Not at hnot0
    obtain ⟨k, hk⟩ := hnot0
    exact hnotlin (Real.eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos (f := fHom)
      (hE_meas k) (pos_iff_ne_zero.mpr hk) fun _ hx ↦ hx)
  have hnp : ∀ c : ℝ, ¬ PeanoDifferentiableAt f c n := fun c hc ↦
    hnc c ((peanoDifferentiableAt_iff _ _ _).mp hc).choose_spec.continuousAt
  have hriem : ∀ c : ℝ, HasRiemannDerivAt b f c 0 := fun c ↦ by
    rw [hasRiemannDerivAt_iff]
    have hzero : ∀ h : ℝ, riemannDiff b f c h = 0 := fun h ↦ by
      rw [riemannDiff_apply]
      have hterm : ∀ k : Fin (n + 1), riemannWeights b k * f (c + b k * h) =
          f c * (riemannWeights b k * b k ^ 0) + f h * (riemannWeights b k * b k ^ 1) := fun k ↦ by
        let bk : F := ⟨b k, IntermediateField.subset_adjoin ℚ (Set.range b) ⟨k, rfl⟩⟩
        rw [hf_add c (b k * h), hf_smul bk h]; simp only [pow_zero, pow_one]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [riemannWeights_sum_pow_lt hb (by omega : 0 < n),
        riemannWeights_sum_pow_lt hb (by omega : 1 < n)]
      ring
    simp_rw [hzero, mul_zero, zero_div]
    exact tendsto_const_nhds
  exact ⟨f, hf_add, hriem, hnc, hnae, hnnm, hnp⟩

/-- For any injective node family `b : Fin (n + 1) → ℝ` (`n ≥ 2`) and point `c : ℝ`, there
exists a Borel measurable function `f : ℝ → ℝ` with `f (c + h) = o(h ^ (n - 2))` whose `n`-th
Riemann derivative at `c` vanishes, while `f` is neither `(n - 1)`-times nor `n`-times Peano
differentiable at `c`. -/
theorem example_2_2 {n : ℕ} (hn : 2 ≤ n) {b : Fin (n + 1) → ℝ}
    (hb : Function.Injective b) (c : ℝ) :
    ∃ f : ℝ → ℝ,
      Measurable f ∧
      ((fun h : ℝ ↦ f (c + h)) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ (n - 2)) ∧
      HasRiemannDerivAt b f c 0 ∧
      ¬ PeanoDifferentiableAt f c (n - 1) ∧
      ¬ PeanoDifferentiableAt f c n := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range b)
  have hF_count : (F : Set ℝ).Countable := countable_adjoin_rat_range b
  have hF_vol : MeasureTheory.volume (F : Set ℝ) = 0 :=
    hF_count.measure_zero MeasureTheory.volume
  classical
  let f : ℝ → ℝ := fun x ↦ if x - c ∈ F then (x - c) ^ (n - 1) else 0
  have hf_meas : Measurable f :=
    Measurable.ite ((measurable_id.sub measurable_const) hF_count.measurableSet)
      ((measurable_id.sub measurable_const).pow_const (n - 1)) measurable_const
  have hf_littleO : (fun h : ℝ ↦ f (c + h)) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ (n - 2) := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_
      (isLittleO_pow_lt_nhds_zero (by omega : n - 2 < n - 1))
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ ?_⟩
    simp only [Real.norm_eq_abs, f, add_sub_cancel_left, one_mul]
    split_ifs <;> simp [abs_pow]
  have hf_riem : HasRiemannDerivAt b f c 0 := by
    rw [hasRiemannDerivAt_iff]
    have hzero : ∀ h : ℝ, riemannDiff b f c h = 0 := fun h ↦ by
      rw [riemannDiff_apply]
      by_cases hhF : h ∈ F
      · have hterm : ∀ k : Fin (n + 1), riemannWeights b k * f (c + b k * h) =
            (riemannWeights b k * b k ^ (n - 1)) * h ^ (n - 1) := fun k ↦ by
          have hmul : b k * h ∈ F :=
            F.mul_mem (IntermediateField.subset_adjoin ℚ (Set.range b) ⟨k, rfl⟩) hhF
          simp only [f, add_sub_cancel_left, hmul, ↓reduceIte, mul_pow]; ring
        simp_rw [hterm, ← Finset.sum_mul]
        rw [riemannWeights_sum_pow_lt hb (Nat.sub_lt (by omega) zero_lt_one), zero_mul]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hbk0 : b k = 0
        · simp [f, hbk0, zero_pow (by omega : n - 1 ≠ 0)]
        · have hnot : b k * h ∉ F := fun hmem ↦ by
            have hinv := F.inv_mem (IntermediateField.subset_adjoin ℚ (Set.range b) ⟨k, rfl⟩)
            exact hhF ((by field_simp [hbk0] : (b k)⁻¹ * (b k * h) = h) ▸ F.mul_mem hinv hmem)
          simp [f, hnot]
    simp_rw [hzero, mul_zero, zero_div]
    exact tendsto_const_nhds
  have hf_not_prev : ¬ PeanoDifferentiableAt f c (n - 1) := by
    intro hpeano
    obtain ⟨L, hL⟩ := (peanoDifferentiableAt_iff _ _ _).mp hpeano
    rw [Real.hasPeanoDerivAt_iff] at hL
    obtain ⟨v, hv⟩ := hL
    have hv_zero : ∀ k : Fin (n - 1), Real.HasPeanoDerivAt f c k.val 0 := fun k ↦ by
      have hk_littleO : (fun h : ℝ ↦ f (c + h)) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ k.val := by
        refine hf_littleO.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        simpa only [Real.norm_eq_abs, abs_pow, one_mul] using
          pow_le_pow_of_le_one (abs_nonneg h) hh.le (by omega)
      exact (Real.hasPeanoDerivAt_iff f c k.val 0).mpr ⟨fun _ ↦ 0, by simpa using hk_littleO⟩
    have hv_eq : ∀ k : Fin (n - 1), v k = 0 := fun k ↦
      (hasPeanoDerivAt_lt_of_witness k.isLt hv).eq (hv_zero k)
    have hv_simp : (fun h : ℝ ↦ f (c + h) - L / (((n - 1)! : ℕ) : ℝ) * h ^ (n - 1)) =o[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ h ^ (n - 1) := hv.congr_left fun h ↦ by simp [hv_eq]
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hv_simp.bound (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
    have hqF : (q : ℝ) ∈ F := by simp
    have hq_bound := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hqδ)
    simp only [f, add_sub_cancel_left, hqF, ↓reduceIte, Real.norm_eq_abs, abs_pow] at hq_bound
    have h1_bound : |1 - L / (((n - 1)! : ℕ) : ℝ)| ≤ 1 / 4 := by
      have hfac : |(q : ℝ) ^ (n - 1) - L / (((n - 1)! : ℕ) : ℝ) * (q : ℝ) ^ (n - 1)| =
          |1 - L / (((n - 1)! : ℕ) : ℝ)| * |(q : ℝ)| ^ (n - 1) := by
        rw [← abs_pow, ← abs_mul]; congr 1; ring
      exact le_of_mul_le_mul_right (hfac ▸ hq_bound) (pow_pos (abs_pos.mpr hq0.ne') (n - 1))
    have hnonF : ∃ h ∈ Set.Ioo (-δ) δ, h ∉ F := by
      by_contra hsub; push Not at hsub
      have hvol_le := MeasureTheory.measure_mono (μ := MeasureTheory.volume)
        (hsub : Set.Ioo (-δ) δ ⊆ (F : Set ℝ))
      rw [Real.volume_Ioo, hF_vol] at hvol_le
      exact (ENNReal.ofReal_pos.mpr (by linarith)).not_ge hvol_le
    obtain ⟨h, hhIoo, hhF⟩ := hnonF
    have hh_bound := hball (y := h) (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hhIoo)
    simp only [f, add_sub_cancel_left, hhF, ↓reduceIte, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_mul, abs_pow] at hh_bound
    have h2_bound : |L / (((n - 1)! : ℕ) : ℝ)| ≤ 1 / 4 := le_of_mul_le_mul_right hh_bound
      (pow_pos (abs_pos.mpr (fun h0 : h = 0 ↦ hhF (h0 ▸ F.zero_mem))) (n - 1))
    have htri : (1 : ℝ) ≤ |1 - L / (((n - 1)! : ℕ) : ℝ)| + |L / (((n - 1)! : ℕ) : ℝ)| := by
      simpa using abs_add_le (1 - L / (((n - 1)! : ℕ) : ℝ)) (L / (((n - 1)! : ℕ) : ℝ))
    linarith
  exact ⟨f, hf_meas, hf_littleO, hf_riem, hf_not_prev,
    fun hn_diff ↦ hf_not_prev (hn_diff.of_le (Nat.sub_le n 1))⟩

end NecessaryConditions

/-! ### 5. Rescaling Normalization (Section 2 Lemma) -/

section Normalization

private lemma isLittleO_const_mul_nhdsWithin_ne_iff {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {r : 𝕜} (hr : r ≠ 0) (g : ℝ → 𝕜) (n : ℕ) :
    ((fun h : ℝ ↦ r * g h) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) ↔
      (g =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Asymptotics.isBigO_const_mul_self r _ _).trans_isLittleO h⟩
  rw [show g = fun h : ℝ ↦ r⁻¹ * (r * g h) from funext fun h ↦ by simp [inv_mul_cancel_left₀ hr]]
  exact (Asymptotics.isBigO_const_mul_self r⁻¹ _ _).trans_isLittleO h

/-- Rescaling the coefficients by `r ≠ 0` and nodes by `c⁻¹` (`c ≠ 0`) preserves
`IsDifferenceOfOrder`. -/
theorem diffOp_rescale_isDifferenceOfOrder_iff {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    IsDifferenceOfOrder s (fun k ↦ r * a k) (fun k ↦ b k / c) n ↔
      IsDifferenceOfOrder s a b n := by
  rw [isDifferenceOfOrder_iff_sum, isDifferenceOfOrder_iff_sum]
  have hsum : ∀ j : ℕ, (∑ k ∈ s, (r * a k) * ((b k / c : ℝ) : ℂ) ^ j) =
      (r * ((c⁻¹ : ℝ) : ℂ) ^ j) * ∑ k ∈ s, a k * (b k : ℂ) ^ j := fun j ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv]; push_cast; rw [mul_pow]; ring
  have hfac_ne : ∀ j : ℕ, r * ((c⁻¹ : ℝ) : ℂ) ^ j ≠ 0 := fun j ↦
    mul_ne_zero hr (pow_ne_zero j (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc)))
  simp_rw [hsum]
  exact ⟨fun ⟨h0, hn⟩ ↦ ⟨fun j hj ↦ (mul_eq_zero.mp (h0 j hj)).resolve_left (hfac_ne j),
      fun heq ↦ hn (by rw [heq, mul_zero])⟩,
    fun ⟨h0, hn⟩ ↦ ⟨fun j hj ↦ by rw [h0 j hj, mul_zero], mul_ne_zero (hfac_ne n) hn⟩⟩

/-- Rescaling the coefficients by `r ≠ 0` and nodes by `c⁻¹` (`c ≠ 0`) preserves
`HasMZProperty`. -/
theorem diffOp_rescale_hasMZProperty_iff {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (b : ι → ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    HasMZProperty s (fun k ↦ r * a k) (fun k ↦ b k / c) n ↔
      HasMZProperty s a b n := by
  simp_rw [hasMZProperty_iff]
  refine forall_congr' fun f ↦ imp_congr_right fun _ ↦ imp_congr ?_ Iff.rfl
  rw [show diffOp s (fun k ↦ r * a k) (fun k ↦ b k / c) f =
      fun h : ℝ ↦ r * diffOp s a b f (c⁻¹ * h) from funext fun h ↦ by
    simp only [diffOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring_nf]
  exact (isLittleO_const_mul_nhdsWithin_ne_iff hr _ n).trans
    (isLittleO_nhdsWithin_ne_pow_comp_mul_iff (diffOp s a b f) n (inv_ne_zero hc))

/-- Rescaling the real coefficients by `r ≠ 0` and nodes by `c⁻¹` (`c ≠ 0`) preserves
`IsRealDifferenceOfOrder`. -/
theorem realDiffOp_rescale_isRealDifferenceOfOrder_iff {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    IsRealDifferenceOfOrder s (fun k ↦ r * a k) (fun k ↦ b k / c) n ↔
      IsRealDifferenceOfOrder s a b n := by
  simp_rw [isRealDifferenceOfOrder_iff_complex]
  rw [show (fun k ↦ ((r * a k : ℝ) : ℂ)) = fun k ↦ (r : ℂ) * (a k : ℂ) from
    funext fun k ↦ Complex.ofReal_mul r (a k)]
  exact diffOp_rescale_isDifferenceOfOrder_iff s (fun k ↦ (a k : ℂ)) b n hc
    (Complex.ofReal_ne_zero.mpr hr)

/-- Rescaling the real coefficients by `r ≠ 0` and nodes by `c⁻¹` (`c ≠ 0`) preserves
`HasRealMZProperty`. -/
theorem realDiffOp_rescale_hasRealMZProperty_iff {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (b : ι → ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    HasRealMZProperty s (fun k ↦ r * a k) (fun k ↦ b k / c) n ↔
      HasRealMZProperty s a b n := by
  simp_rw [hasRealMZProperty_iff]
  refine forall_congr' fun f ↦ imp_congr_right fun _ ↦ imp_congr ?_ Iff.rfl
  rw [show realDiffOp s (fun k ↦ r * a k) (fun k ↦ b k / c) f =
      fun h : ℝ ↦ r * realDiffOp s a b f (c⁻¹ * h) from funext fun h ↦ by
    simp only [realDiffOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring_nf]
  exact (isLittleO_const_mul_nhdsWithin_ne_iff hr _ n).trans
    (isLittleO_nhdsWithin_ne_pow_comp_mul_iff (realDiffOp s a b f) n (inv_ne_zero hc))

end Normalization

end Papers.arxiv_2507_11463
