module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.CauchyLawAndIteration
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Pure-Pole Meromorphic Reduction (Conclusion, Equation (25))

Formalizes Glasser's pure-pole meromorphic reduction `u_1(x) = ∑_{k=0}^{n-1} a_k / (x - b_k)`
from the Conclusion (`EIMT.tex:107–108`, Equation (25)) of `arXiv:2512.11910v1`.
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology Real

public section

/-! ### 1. Pure-Pole Branch Structure (`n ≥ 1`, `a_k > 0`, `StrictMono b`) -/

/-- Derivative of `purePoleMap n a b` away from the poles `b_0, ..., b_{n-1}`. -/
theorem hasDerivAt_purePoleMap (n : ℕ) (a b : Fin n → ℝ) {x : ℝ} (hx : ∀ k : Fin n, x ≠ b k) :
    HasDerivAt (purePoleMap n a b) (-∑ k : Fin n, a k / (x - b k) ^ 2) x := by
  have ht : ∀ k : Fin n, HasDerivAt (fun t => a k / (t - b k)) (-(a k / (x - b k) ^ 2)) x :=
    fun k => by
      have hs : HasDerivAt (fun t : ℝ => t - b k) 1 x := (hasDerivAt_id x).sub_const (b k)
      convert (hasDerivAt_const x (a k)).div hs (sub_ne_zero.mpr (hx k)) using 1; ring
  convert HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ht k using 1
  · ext t; simp [purePoleMap_apply]
  · simp [Finset.sum_neg_distrib]

section

variable {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : StrictMono b)
include hn ha hb

theorem purePoleMap_neg_of_mem_zero {x : ℝ} (hx : x ∈ glasserInterval n b 0) :
    purePoleMap n a b x < 0 := by
  rw [glasserInterval_zero_of_pos hn] at hx; rw [purePoleMap_apply]
  refine Finset.sum_neg (fun k _ => div_neg_of_pos_of_neg (ha k) ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  linarith [hb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : (⟨0, hn⟩ : Fin n) ≤ k),
    mem_Iio.mp hx]

theorem purePoleMap_pos_of_mem_last {x : ℝ} (hx : x ∈ glasserInterval n b (Fin.last n)) :
    0 < purePoleMap n a b x := by
  rw [glasserInterval_last_of_pos hn] at hx; rw [purePoleMap_apply]
  refine Finset.sum_pos (fun k _ => div_pos (ha k) ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  linarith [hb.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt) :
    k ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩), mem_Ioi.mp hx]

private lemma existsUnique_of_bounds (j : Fin (n + 1)) {x₁ x₂ u : ℝ}
    (hx₁ : x₁ ∈ glasserInterval n b j) (hx₂ : x₂ ∈ glasserInterval n b j) (hle : x₁ ≤ x₂)
    (hu₁ : u ≤ purePoleMap n a b x₁) (hu₂ : purePoleMap n a b x₂ ≤ u) :
    ∃! x ∈ glasserInterval n b j, purePoleMap n a b x = u := by
  have hc : ContinuousOn (purePoleMap n a b) (glasserInterval n b j) := fun _ hx =>
    (hasDerivAt_purePoleMap n a b
      (notMem_range_of_mem_glasserInterval hb hx)).continuousAt.continuousWithinAt
  have hs := (convex_glasserInterval n b j).ordConnected.out hx₁ hx₂
  rcases intermediate_value_Icc' hle (hc.mono hs) ⟨hu₂, hu₁⟩ with ⟨x, hxi, hux⟩
  exact ⟨x, ⟨hs hxi, hux⟩, fun y ⟨hy, huy⟩ =>
    (purePoleMap_strictAntiOn_interval hn ha hb j).injOn hy (hs hxi) (huy.trans hux.symm)⟩

theorem existsUnique_purePoleBranch_zero_neg {u : ℝ} (hu : u < 0) :
    ∃! x ∈ glasserInterval n b 0, purePoleMap n a b x = u := by
  have hnu : 0 < -u := neg_pos.mpr hu; let A := ∑ k : Fin n, a k
  have hA : 0 < A := Finset.sum_pos (fun k _ => ha k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set b₀ := b ⟨0, hn⟩; set a₀ := a ⟨0, hn⟩; let δ := min 1 (a₀ / (-u + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (ha ⟨0, hn⟩) (by linarith))
  have hble : ∀ k : Fin n, b₀ ≤ b k := fun k => hb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine existsUnique_of_bounds hn ha hb 0 (x₁ := b₀ - (A / (-u) + 1)) (x₂ := b₀ - δ)
    (by rw [glasserInterval_zero_of_pos hn, mem_Iio]; linarith [div_pos hA hnu])
    (by rw [glasserInterval_zero_of_pos hn, mem_Iio]; linarith)
    (by linarith [min_le_left 1 (a₀ / (-u + 1)), div_nonneg hA.le hnu.le]) ?_ ?_
  · suffices -purePoleMap n a b (b₀ - (A / (-u) + 1)) ≤ -u by linarith
    rw [purePoleMap_apply, ← Finset.sum_neg_distrib]
    have hs : ∑ k : Fin n, -(a k / (b₀ - (A / (-u) + 1) - b k)) ≤
        ∑ k : Fin n, a k / (A / (-u) + 1) := Finset.sum_le_sum fun k _ => by
      rw [← div_neg, neg_sub]
      exact div_le_div_of_nonneg_left (ha k).le (by positivity) (by linarith [hble k])
    have h2 : A / (A / (-u) + 1) ≤ A / (A / (-u)) :=
      div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
    rw [← Finset.sum_div] at hs; exact hs.trans (h2.trans (by field_simp; rfl))
  · rw [purePoleMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
    have h1 := (le_div_iff₀ (by linarith : 0 < -u + 1)).mp (min_le_right 1 (a₀ / (-u + 1)))
    have h2 : -u + 1 ≤ a₀ / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hr : ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, a k / ((b₀ - δ) - b k) ≤ 0 :=
      Finset.sum_nonpos fun k _ => div_nonpos_of_nonneg_of_nonpos (ha k).le (by linarith [hble k])
    rw [show a₀ / ((b₀ - δ) - b₀) = -(a₀ / δ) by rw [← div_neg]; ring_nf]; linarith

theorem existsUnique_purePoleBranch_zero_pos {u : ℝ} (hu : 0 < u) :
    ∃! x ∈ glasserInterval n b (Fin.last n), purePoleMap n a b x = u := by
  let A := ∑ k : Fin n, a k; have hlast : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hA : 0 < A := Finset.sum_pos (fun k _ => ha k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set bL := b ⟨n - 1, hlast⟩; set aL := a ⟨n - 1, hlast⟩; let δ := min 1 (aL / (u + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (ha ⟨n - 1, hlast⟩) (by linarith))
  have hble : ∀ k : Fin n, b k ≤ bL := fun k =>
    hb.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))
  refine existsUnique_of_bounds hn ha hb (Fin.last n) (x₁ := bL + δ) (x₂ := bL + (A / u + 1))
    (by rw [glasserInterval_last_of_pos hn, mem_Ioi]; linarith)
    (by rw [glasserInterval_last_of_pos hn, mem_Ioi]; linarith [div_pos hA hu])
    (by linarith [min_le_left 1 (aL / (u + 1)), div_nonneg hA.le hu.le]) ?_ ?_
  · rw [purePoleMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n - 1, hlast⟩)]
    have h1 := (le_div_iff₀ (by linarith : 0 < u + 1)).mp (min_le_right 1 (aL / (u + 1)))
    have h2 : u + 1 ≤ aL / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hr : 0 ≤ ∑ k ∈ Finset.univ.erase ⟨n - 1, hlast⟩, a k / ((bL + δ) - b k) :=
      Finset.sum_nonneg fun k _ => div_nonneg (ha k).le (by linarith [hble k])
    rw [show (bL + δ) - bL = δ by ring]; linarith
  · rw [purePoleMap_apply]
    have hs : ∑ k : Fin n, a k / ((bL + (A / u + 1)) - b k) ≤ ∑ k : Fin n, a k / (A / u + 1) :=
      Finset.sum_le_sum fun k _ =>
        div_le_div_of_nonneg_left (ha k).le (by positivity) (by linarith [hble k])
    have h2 : A / (A / u + 1) ≤ A / (A / u) :=
      div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
    rw [← Finset.sum_div] at hs; exact hs.trans (h2.trans (by field_simp; rfl))

theorem existsUnique_purePoleBranch_inner (j : Fin (n + 1)) (hj0 : 0 < j.val)
    (hjn : j.val < n) (u : ℝ) : ∃! x ∈ glasserInterval n b j, purePoleMap n a b x = u := by
  let A := ∑ k : Fin n, a k; set iL : Fin n := ⟨j.val - 1, by omega⟩
  set iR : Fin n := ⟨j.val, hjn⟩; set L := b iL; set R := b iR
  have hRL : 0 < R - L := sub_pos.mpr (hb (Fin.mk_lt_mk.mpr (by omega)))
  have h2RL : 0 < 2 / (R - L) := div_pos two_pos hRL
  let M : ℝ := |u| + 1 + (2 / (R - L)) * A
  have hM : 0 < M := add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg h2RL.le (Finset.sum_nonneg fun k _ => (ha k).le))
  let δ₁ := min ((R - L) / 2) (a iL / M); let δ₂ := min ((R - L) / 2) (a iR / M)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (div_pos (ha iL) hM)
  have hδ₂ : 0 < δ₂ := lt_min (by linarith) (div_pos (ha iR) hM)
  have hδ₁_le : δ₁ ≤ (R - L) / 2 := min_le_left _ _
  have hδ₂_le : δ₂ ≤ (R - L) / 2 := min_le_left _ _
  have hI : glasserInterval n b j = Ioo L R := glasserInterval_inner b hj0 hjn
  refine existsUnique_of_bounds hn ha hb j (x₁ := L + δ₁) (x₂ := R - δ₂)
    (by rw [hI, mem_Ioo]; exact ⟨by linarith, by linarith⟩)
    (by rw [hI, mem_Ioo]; exact ⟨by linarith, by linarith⟩) (by linarith) ?_ ?_
  · rw [purePoleMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ iL)]
    have h1 := (le_div_iff₀ hM).mp (min_le_right ((R - L) / 2) (a iL / M))
    have htL : M ≤ a iL / ((L + δ₁) - L) := by
      rw [show (L + δ₁) - L = δ₁ by ring]; exact (le_div_iff₀ hδ₁).mpr (by linarith)
    have hsub : ∑ k ∈ Finset.univ.erase iL, (-(2 / (R - L)) * a k) ≤
        ∑ k ∈ Finset.univ.erase iL, a k / ((L + δ₁) - b k) := Finset.sum_le_sum fun k hk => by
      have hne : k.val ≠ j.val - 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      by_cases hlt : k.val < j.val - 1
      · have := hb.monotone (Fin.mk_le_mk.mpr (by omega) : k ≤ iL)
        linarith [div_nonneg (ha k).le (by linarith : 0 ≤ (L + δ₁) - b k),
          mul_nonpos_of_nonpos_of_nonneg (by linarith : -(2 / (R - L)) ≤ 0) (ha k).le]
      · have := hb.monotone (Fin.mk_le_mk.mpr (by omega) : iR ≤ k)
        have hd := div_le_div_of_nonneg_left (ha k).le (by linarith : 0 < (R - L) / 2)
          (by linarith : (R - L) / 2 ≤ b k - (L + δ₁))
        rw [show a k / ((L + δ₁) - b k) = -(a k / (b k - (L + δ₁))) by rw [← div_neg, neg_sub],
          show a k / ((R - L) / 2) = (2 / (R - L)) * a k by field_simp] at *; linarith
    have hA : ∑ k ∈ Finset.univ.erase iL, a k ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => (ha k).le
    rw [← Finset.mul_sum] at hsub; linarith [mul_le_mul_of_nonneg_left hA h2RL.le, le_abs_self u]
  · rw [purePoleMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ iR)]
    have h2 := (le_div_iff₀ hM).mp (min_le_right ((R - L) / 2) (a iR / M))
    have htR : M ≤ -(a iR / ((R - δ₂) - R)) := by
      rw [← div_neg, neg_sub, show R - (R - δ₂) = δ₂ by ring]
      exact (le_div_iff₀ hδ₂).mpr (by linarith)
    have hsub : ∑ k ∈ Finset.univ.erase iR, a k / ((R - δ₂) - b k) ≤
        ∑ k ∈ Finset.univ.erase iR, (2 / (R - L)) * a k := Finset.sum_le_sum fun k hk => by
      have hne : k.val ≠ j.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      by_cases hgt : j.val < k.val
      · have := hb.monotone (Fin.mk_le_mk.mpr (by omega) : iR ≤ k)
        linarith [div_nonpos_of_nonneg_of_nonpos (ha k).le (by linarith : (R - δ₂) - b k ≤ 0),
          mul_nonneg h2RL.le (ha k).le]
      · have := hb.monotone (Fin.mk_le_mk.mpr (by omega) : k ≤ iL)
        have hd := div_le_div_of_nonneg_left (ha k).le (by linarith : 0 < (R - L) / 2)
          (by linarith : (R - L) / 2 ≤ (R - δ₂) - b k)
        rw [show a k / ((R - L) / 2) = (2 / (R - L)) * a k by field_simp] at hd; linarith
    have hA : ∑ k ∈ Finset.univ.erase iR, a k ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => (ha k).le
    rw [← Finset.mul_sum] at hsub; linarith [mul_le_mul_of_nonneg_left hA h2RL.le, neg_le_abs u]

theorem purePoleMap_image_interval_zero : purePoleMap n a b '' glasserInterval n b 0 = Iio 0 :=
  Set.ext fun _ => ⟨fun ⟨_, hx, h⟩ => h ▸ purePoleMap_neg_of_mem_zero hn ha hb hx,
    fun hu => let ⟨x, hx, _⟩ := existsUnique_purePoleBranch_zero_neg hn ha hb hu; ⟨x, hx.1, hx.2⟩⟩

theorem purePoleMap_image_interval_last :
    purePoleMap n a b '' glasserInterval n b (Fin.last n) = Ioi 0 :=
  Set.ext fun _ => ⟨fun ⟨_, hx, h⟩ => h ▸ purePoleMap_pos_of_mem_last hn ha hb hx,
    fun hu => let ⟨x, hx, _⟩ := existsUnique_purePoleBranch_zero_pos hn ha hb hu; ⟨x, hx.1, hx.2⟩⟩

theorem purePoleMap_image_interval_inner (j : Fin (n + 1)) (hj0 : 0 < j.val) (hjn : j.val < n) :
    purePoleMap n a b '' glasserInterval n b j = Set.univ :=
  Set.ext fun u => ⟨fun _ => trivial, fun _ =>
    let ⟨x, hx, _⟩ := existsUnique_purePoleBranch_inner hn ha hb j hj0 hjn u; ⟨x, hx.1, hx.2⟩⟩

end

/-- The `n` inverse branches `x_j(u)` (`j : Fin n`) of `purePoleMap n a b` for `u ≠ 0`. -/
noncomputable def purePoleBranch {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin n) (u : ℝ) : ℝ :=
  if hj0 : j.val = 0 then
    if hu : u < 0 then (existsUnique_purePoleBranch_zero_neg hn ha hb hu).choose
    else if hu' : 0 < u then (existsUnique_purePoleBranch_zero_pos hn ha hb hu').choose else 0
  else (existsUnique_purePoleBranch_inner hn ha hb ⟨j.val, by omega⟩
    (Nat.pos_of_ne_zero hj0) j.isLt u).choose

private lemma continuousAt_of_strictAntiOn_open {f : ℝ → ℝ} {U S : Set ℝ} {u : ℝ}
    (hanti : StrictAntiOn f U) (hU : IsOpen U) (hu : u ∈ U) (hS : IsOpen S) (him : f '' U = S) :
    ContinuousAt f u := by
  have him' : (fun y => -f y) '' U = Neg.neg '' S := by rw [← him, Set.image_image]
  have hneg : IsOpen (Neg.neg '' S) := by
    rw [show Neg.neg '' S = Neg.neg ⁻¹' S from by ext x; simp]; exact hS.preimage continuous_neg
  simpa using (StrictMonoOn.continuousAt_of_image_mem_nhds
    (fun _ hx _ hy hxy => neg_lt_neg (hanti hx hy hxy)) (hU.mem_nhds hu)
    (him' ▸ hneg.mem_nhds (him' ▸ ⟨u, hu, rfl⟩))).neg

section BranchAPI

variable {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : StrictMono b)
include hn ha hb

theorem purePoleBranch_zero_mem_of_neg {u : ℝ} (hu : u < 0) :
    purePoleBranch hn a b ha hb ⟨0, hn⟩ u ∈ glasserInterval n b 0 := by
  simp only [purePoleBranch, ↓reduceDIte, hu]
  exact (existsUnique_purePoleBranch_zero_neg hn ha hb hu).choose_spec.1.1
theorem purePoleBranch_zero_mem_of_pos {u : ℝ} (hu : 0 < u) :
    purePoleBranch hn a b ha hb ⟨0, hn⟩ u ∈ glasserInterval n b (Fin.last n) := by
  simp only [purePoleBranch, ↓reduceDIte, not_lt.mpr hu.le, hu]
  exact (existsUnique_purePoleBranch_zero_pos hn ha hb hu).choose_spec.1.1
theorem purePoleBranch_inner_mem {j : Fin n} (hj0 : 0 < j.val) (u : ℝ) :
    purePoleBranch hn a b ha hb j u ∈ glasserInterval n b ⟨j.val, by omega⟩ := by
  simp only [purePoleBranch, Nat.ne_of_gt hj0, ↓reduceDIte]
  exact (existsUnique_purePoleBranch_inner hn ha hb ⟨j.val, by omega⟩ hj0 j.isLt u).choose_spec.1.1

theorem purePoleBranch_notMem_range (j : Fin n) {u : ℝ} (hu : u ≠ 0) (k : Fin n) :
    purePoleBranch hn a b ha hb j u ≠ b k := by
  by_cases hj0 : j.val = 0
  · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj0; rcases lt_or_gt_of_ne hu with h | h
    · exact notMem_range_of_mem_glasserInterval hb (purePoleBranch_zero_mem_of_neg hn ha hb h) k
    · exact notMem_range_of_mem_glasserInterval hb (purePoleBranch_zero_mem_of_pos hn ha hb h) k
  · exact notMem_range_of_mem_glasserInterval hb
      (purePoleBranch_inner_mem hn ha hb (Nat.pos_of_ne_zero hj0) u) k

theorem purePoleMap_purePoleBranch (j : Fin n) {u : ℝ} (hu : u ≠ 0) :
    purePoleMap n a b (purePoleBranch hn a b ha hb j u) = u := by
  by_cases hj0 : j.val = 0
  · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj0; rcases lt_or_gt_of_ne hu with hun | hup
    · simp only [purePoleBranch, ↓reduceDIte, hun]
      exact (existsUnique_purePoleBranch_zero_neg hn ha hb hun).choose_spec.1.2
    · simp only [purePoleBranch, ↓reduceDIte, not_lt.mpr hup.le, hup]
      exact (existsUnique_purePoleBranch_zero_pos hn ha hb hup).choose_spec.1.2
  · simp only [purePoleBranch, hj0, ↓reduceDIte]
    exact (existsUnique_purePoleBranch_inner hn ha hb ⟨j.val, by omega⟩
      (Nat.pos_of_ne_zero hj0) j.isLt u).choose_spec.1.2

theorem purePoleBranch_purePoleMap_zero_neg {x : ℝ} (hx : x ∈ glasserInterval n b 0) :
    purePoleBranch hn a b ha hb ⟨0, hn⟩ (purePoleMap n a b x) = x := by
  have hu := purePoleMap_neg_of_mem_zero hn ha hb hx; simp only [purePoleBranch, ↓reduceDIte, hu]
  exact ((existsUnique_purePoleBranch_zero_neg hn ha hb hu).choose_spec.2 x ⟨hx, rfl⟩).symm
theorem purePoleBranch_purePoleMap_zero_pos {x : ℝ} (hx : x ∈ glasserInterval n b (Fin.last n)) :
    purePoleBranch hn a b ha hb ⟨0, hn⟩ (purePoleMap n a b x) = x := by
  have hu := purePoleMap_pos_of_mem_last hn ha hb hx
  simp only [purePoleBranch, ↓reduceDIte, not_lt.mpr hu.le, hu]
  exact ((existsUnique_purePoleBranch_zero_pos hn ha hb hu).choose_spec.2 x ⟨hx, rfl⟩).symm
theorem purePoleBranch_purePoleMap_inner {j : Fin n} (hj0 : 0 < j.val) {x : ℝ}
    (hx : x ∈ glasserInterval n b ⟨j.val, by omega⟩) :
    purePoleBranch hn a b ha hb j (purePoleMap n a b x) = x := by
  simp only [purePoleBranch, Nat.ne_of_gt hj0, ↓reduceDIte]
  exact ((existsUnique_purePoleBranch_inner hn ha hb ⟨j.val, by omega⟩ hj0 j.isLt
    (purePoleMap n a b x)).choose_spec.2 x ⟨hx, rfl⟩).symm

private lemma strictAntiOn_branch_helper (f : ℝ → ℝ) (U : Set ℝ) (j : Fin (n + 1))
    (hm : ∀ u ∈ U, f u ∈ glasserInterval n b j) (hmap : ∀ u ∈ U, purePoleMap n a b (f u) = u) :
    StrictAntiOn f U := fun u₁ hu₁ u₂ hu₂ hu => by
  by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← hmap u₁ hu₁, ← hmap u₂ hu₂, heq] at hu; exact lt_irrefl _ hu
  · have := purePoleMap_strictAntiOn_interval hn ha hb j (hm u₁ hu₁) (hm u₂ hu₂) hlt
    rw [hmap u₁ hu₁, hmap u₂ hu₂] at this; linarith

theorem purePoleBranch_zero_strictAntiOn_Iio :
    StrictAntiOn (purePoleBranch hn a b ha hb ⟨0, hn⟩) (Iio 0) :=
  strictAntiOn_branch_helper hn ha hb _ (Iio 0) 0 (fun _ => purePoleBranch_zero_mem_of_neg hn ha hb)
    (fun _ h => purePoleMap_purePoleBranch hn ha hb ⟨0, hn⟩ (ne_of_lt h))
theorem purePoleBranch_zero_strictAntiOn_Ioi :
    StrictAntiOn (purePoleBranch hn a b ha hb ⟨0, hn⟩) (Ioi 0) :=
  strictAntiOn_branch_helper hn ha hb _ (Ioi 0) (Fin.last n)
    (fun _ => purePoleBranch_zero_mem_of_pos hn ha hb)
    (fun _ h => purePoleMap_purePoleBranch hn ha hb ⟨0, hn⟩ (ne_of_gt h))
theorem purePoleBranch_inner_strictAnti {j : Fin n} (hj0 : 0 < j.val) :
    StrictAnti (purePoleBranch hn a b ha hb j) := fun _ _ hu =>
  strictAntiOn_branch_helper hn ha hb _ Set.univ ⟨j.val, by omega⟩
    (fun u _ => purePoleBranch_inner_mem hn ha hb hj0 u)
    (fun u _ => by simp only [purePoleBranch, Nat.ne_of_gt hj0, ↓reduceDIte]; exact
      (existsUnique_purePoleBranch_inner hn ha hb ⟨j.val, by omega⟩ hj0 j.isLt u).choose_spec.1.2)
    trivial trivial hu

theorem purePoleBranch_zero_image_Iio :
    purePoleBranch hn a b ha hb ⟨0, hn⟩ '' Iio 0 = glasserInterval n b 0 :=
  Set.ext fun _ => ⟨fun ⟨_, hu, h⟩ => h ▸ purePoleBranch_zero_mem_of_neg hn ha hb hu, fun hx =>
    ⟨_, purePoleMap_neg_of_mem_zero hn ha hb hx, purePoleBranch_purePoleMap_zero_neg hn ha hb hx⟩⟩
theorem purePoleBranch_zero_image_Ioi :
    purePoleBranch hn a b ha hb ⟨0, hn⟩ '' Ioi 0 = glasserInterval n b (Fin.last n) :=
  Set.ext fun _ => ⟨fun ⟨_, hu, h⟩ => h ▸ purePoleBranch_zero_mem_of_pos hn ha hb hu, fun hx =>
    ⟨_, purePoleMap_pos_of_mem_last hn ha hb hx, purePoleBranch_purePoleMap_zero_pos hn ha hb hx⟩⟩
theorem purePoleBranch_inner_range {j : Fin n} (hj0 : 0 < j.val) :
    Set.range (purePoleBranch hn a b ha hb j) = glasserInterval n b ⟨j.val, by omega⟩ :=
  Set.ext fun _ => ⟨fun ⟨u, hu⟩ => hu ▸ purePoleBranch_inner_mem hn ha hb hj0 u, fun hx =>
    ⟨_, purePoleBranch_purePoleMap_inner hn ha hb hj0 hx⟩⟩

private lemma continuousAt_purePoleBranch (j : Fin n) {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (purePoleBranch hn a b ha hb j) u := by
  by_cases hj0 : j.val = 0
  · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj0; rcases lt_or_gt_of_ne hu with hun | hup
    · exact continuousAt_of_strictAntiOn_open (purePoleBranch_zero_strictAntiOn_Iio hn ha hb)
        isOpen_Iio hun isOpen_Iio
        ((purePoleBranch_zero_image_Iio hn ha hb).trans (glasserInterval_zero_of_pos hn b))
    · exact continuousAt_of_strictAntiOn_open (purePoleBranch_zero_strictAntiOn_Ioi hn ha hb)
        isOpen_Ioi hup isOpen_Ioi
        ((purePoleBranch_zero_image_Ioi hn ha hb).trans (glasserInterval_last_of_pos hn b))
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    exact continuousAt_of_strictAntiOn_open
      ((purePoleBranch_inner_strictAnti hn ha hb hjpos).strictAntiOn _) isOpen_univ trivial
      isOpen_Ioo (by rw [Set.image_univ, purePoleBranch_inner_range hn ha hb hjpos,
        glasserInterval_inner b hjpos j.isLt])

/-- Derivative of the `j`-th pure-pole inverse branch at any `u ≠ 0`. -/
theorem hasDerivAt_purePoleBranch (j : Fin n) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (purePoleBranch hn a b ha hb j)
      ((-∑ k : Fin n, a k / (purePoleBranch hn a b ha hb j u - b k) ^ 2)⁻¹) u := by
  have hx_ne := purePoleBranch_notMem_range hn ha hb j hu
  have hpos : 0 < ∑ k : Fin n, a k / (purePoleBranch hn a b ha hb j u - b k) ^ 2 :=
    Finset.sum_pos (fun k _ => div_pos (ha k) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx_ne k))))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact (hasDerivAt_purePoleMap n a b hx_ne).of_local_left_inverse
    (continuousAt_purePoleBranch hn ha hb j hu) (by linarith)
    (Filter.Eventually.mono (isOpen_ne.mem_nhds hu) fun _ hy =>
      purePoleMap_purePoleBranch hn ha hb j hy)

theorem deriv_purePoleBranch_neg (j : Fin n) {u : ℝ} (hu : u ≠ 0) :
    deriv (purePoleBranch hn a b ha hb j) u < 0 := by
  rw [(hasDerivAt_purePoleBranch hn ha hb j hu).deriv]
  have hx_ne := purePoleBranch_notMem_range hn ha hb j hu
  exact inv_lt_zero.mpr (neg_lt_zero.mpr (Finset.sum_pos (fun k _ =>
    div_pos (ha k) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx_ne k)))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩))

end BranchAPI

/-! ### 2. Pure-Pole Characteristic Polynomial, Power Sums, and Weight Polynomials -/

/-- Characteristic polynomial whose roots at `t = u⁻¹` (`u ≠ 0`) are the `n` inverse branches. -/
noncomputable def purePoleCharPoly (n : ℕ) (a b : Fin n → ℝ) (t : ℝ) : Polynomial ℝ :=
  (∏ k : Fin n, (X - C (b k))) -
    C t * ∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))

theorem purePoleCharPoly_def (n : ℕ) (a b : Fin n → ℝ) (t : ℝ) :
    purePoleCharPoly n a b t = (∏ k : Fin n, (X - C (b k))) -
      C t * ∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l)) := by
  unfold purePoleCharPoly; rfl

@[simp]
theorem purePoleCharPoly_eval (n : ℕ) (a b : Fin n → ℝ) (t x : ℝ) :
    (purePoleCharPoly n a b t).eval x = (∏ k : Fin n, (x - b k)) -
      t * ∑ k : Fin n, a k * ∏ l ∈ Finset.univ.erase k, (x - b l) := by
  simp only [purePoleCharPoly, eval_sub, eval_mul, eval_X, eval_C,
    ← Polynomial.coe_evalRingHom x, map_sum, map_prod, Polynomial.coe_evalRingHom]

theorem purePoleCharPoly_eval_eq (n : ℕ) (a b : Fin n → ℝ) (t : ℝ) {x : ℝ}
    (hx : ∀ k : Fin n, x ≠ b k) : (purePoleCharPoly n a b t).eval x =
      (1 - t * purePoleMap n a b x) * ∏ k : Fin n, (x - b k) := by
  rw [purePoleCharPoly_eval, purePoleMap_apply, sub_mul, one_mul, mul_assoc, Finset.sum_mul]
  congr 2; refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun l => x - b l) (Finset.mem_univ k), ← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hx k))]

private lemma monic_natDegree_prod_sub {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∏ l ∈ s, (X - C (b l))).Monic ∧ (∏ l ∈ s, (X - C (b l))).natDegree = s.card :=
  ⟨monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _, by
    rw [natDegree_prod_of_monic (s := s) (f := fun l => X - C (b l)) fun _ _ => monic_X_sub_C _]
    simp⟩

private lemma purePoleCharPoly_tail_deg_lt (n : ℕ) (a b : Fin n → ℝ) (t : ℝ) :
    (C t * ∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))).degree <
      (n : WithBot ℕ) := by
  refine (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_left degree_C_le).trans_lt
    ((degree_sum_le Finset.univ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      fun k _ => ?_)))
  obtain ⟨hm, hd⟩ := monic_natDegree_prod_sub (Finset.univ.erase k) b
  have h1 := (degree_mul_le (C (a k)) (∏ l ∈ Finset.univ.erase k, (X - C (b l)))).trans
    (add_le_of_nonpos_left degree_C_le)
  rw [degree_eq_natDegree hm.ne_zero, hd, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_fin] at h1
  exact h1.trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt k.pos Nat.one_pos))

theorem purePoleCharPoly_monic (n : ℕ) (a b : Fin n → ℝ) (t : ℝ) :
    (purePoleCharPoly n a b t).Monic := by
  obtain ⟨hm, hd⟩ := monic_natDegree_prod_sub (Finset.univ : Finset (Fin n)) b
  refine hm.sub_of_left ?_; rw [degree_eq_natDegree hm.ne_zero, hd, Finset.card_fin]
  exact purePoleCharPoly_tail_deg_lt n a b t

theorem purePoleCharPoly_natDegree (n : ℕ) (a b : Fin n → ℝ) (t : ℝ) :
    (purePoleCharPoly n a b t).natDegree = n := by
  obtain ⟨hm, hd⟩ := monic_natDegree_prod_sub (Finset.univ : Finset (Fin n)) b
  have hdeg : (∏ k : Fin n, (X - C (b k))).degree = (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hd, Finset.card_fin]
  have hsub := degree_sub_eq_left_of_degree_lt (hdeg ▸ purePoleCharPoly_tail_deg_lt n a b t)
  exact WithBot.coe_inj.mp
    ((degree_eq_natDegree (purePoleCharPoly_monic n a b t).ne_zero).symm.trans (hsub.trans hdeg))

private lemma purePoleBranch_pairwise_ne {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) {u : ℝ} (hu : u ≠ 0) :
    Function.Injective (fun j : Fin n => purePoleBranch hn a b ha hb j u) := by
  let idx : Fin n → Fin (n + 1) := fun j =>
    if j.val = 0 then (if u < 0 then 0 else Fin.last n) else ⟨j.val, by omega⟩
  have hmem : ∀ j, purePoleBranch hn a b ha hb j u ∈ glasserInterval n b (idx j) := fun j => by
    by_cases hj0 : j.val = 0
    · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj0; rcases lt_or_gt_of_ne hu with h | h
      · simp only [idx, ↓reduceIte, h]; exact purePoleBranch_zero_mem_of_neg hn ha hb h
      · simp only [idx, ↓reduceIte, not_lt.mpr h.le]
        exact purePoleBranch_zero_mem_of_pos hn ha hb h
    · simp only [idx, hj0, ↓reduceIte]
      exact purePoleBranch_inner_mem hn ha hb (Nat.pos_of_ne_zero hj0) u
  have hinj : Function.Injective idx := fun i j hij => Fin.ext <| by
    dsimp only [idx] at hij; split_ifs at hij <;> have hv := congrArg Fin.val hij <;>
      simp only [Fin.val_zero, Fin.val_last] at hv <;> omega
  intro i j hij; dsimp only at hij; by_contra hne
  have hi := hmem i; rw [hij] at hi
  exact Set.disjoint_left.mp (pairwise_disjoint_glasserInterval hb (hinj.ne hne)) hi (hmem j)

/-- Factorization of `purePoleCharPoly n a b u⁻¹` into linear factors for `u ≠ 0`. -/
theorem purePoleCharPoly_eq_prod_branches {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) {u : ℝ} (hu : u ≠ 0) :
    purePoleCharPoly n a b u⁻¹ = ∏ j : Fin n, (X - C (purePoleBranch hn a b ha hb j u)) := by
  obtain ⟨hQ_monic, hQ_deg⟩ := monic_natDegree_prod_sub (Finset.univ : Finset (Fin n))
    (fun j => purePoleBranch hn a b ha hb j u)
  have hdvd : (∏ j : Fin n, (X - C (purePoleBranch hn a b ha hb j u))) ∣
      purePoleCharPoly n a b u⁻¹ :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr ((purePoleBranch_pairwise_ne hn ha hb hu).ne hij)))) fun j _ => by
      rw [dvd_iff_isRoot, IsRoot.def, purePoleCharPoly_eval_eq n a b u⁻¹
        (purePoleBranch_notMem_range hn ha hb j hu), purePoleMap_purePoleBranch hn ha hb j hu,
        inv_mul_cancel₀ hu, sub_self, zero_mul]
  exact eq_of_monic_of_dvd_of_natDegree_le hQ_monic (purePoleCharPoly_monic n a b u⁻¹) hdvd
    (by rw [purePoleCharPoly_natDegree, hQ_deg, Finset.card_fin])

/-- Polynomial `σ_r(t) = β_r + (∑ k, a_k * esymm_{r-1}(b_{-k})) * t` at `t = u⁻¹`. -/
noncomputable def purePoleRootEsymmPoly (n : ℕ) (a b : Fin n → ℝ) (r : ℕ) : Polynomial ℝ :=
  if r = 0 then 1 else if r ≤ n then C (glasserCoeffBeta n b r) +
    C (∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm (r - 1)) * X else 0

theorem purePoleRootEsymmPoly_zero (n : ℕ) (a b : Fin n → ℝ) :
    purePoleRootEsymmPoly n a b 0 = 1 := by simp [purePoleRootEsymmPoly]

theorem purePoleRootEsymmPoly_of_mem_Icc (n : ℕ) (a b : Fin n → ℝ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) : purePoleRootEsymmPoly n a b r = C (glasserCoeffBeta n b r) +
      C (∑ k : Fin n, a k * ((Finset.univ.erase k).val.map b).esymm (r - 1)) * X := by
  simp [purePoleRootEsymmPoly, Nat.ne_of_gt hr1, hrn]

theorem purePoleRootEsymmPoly_of_gt (n : ℕ) (a b : Fin n → ℝ) {r : ℕ} (hr : n < r) :
    purePoleRootEsymmPoly n a b r = 0 := by
  simp [purePoleRootEsymmPoly, show r ≠ 0 by omega, Nat.not_le.mpr hr]

/-- Newton–Girard power-sum polynomial `T_k(t)` for the pure-pole branch inverses at `t = u⁻¹`. -/
noncomputable def purePolePowerSumPoly (n : ℕ) (a b : Fin n → ℝ) (k : ℕ) : Polynomial ℝ :=
  match k with
  | 0 => C (n : ℝ)
  | m + 1 => (∑ r ∈ (Finset.Icc 1 m).attach, C ((-1 : ℝ) ^ (r.1 - 1)) *
      purePoleRootEsymmPoly n a b r.1 * purePolePowerSumPoly n a b (m + 1 - r.1)) +
    C ((-1 : ℝ) ^ m * ((m : ℝ) + 1)) * purePoleRootEsymmPoly n a b (m + 1)
termination_by k
decreasing_by have hr1 : 1 ≤ r.1 := (Finset.mem_Icc.mp r.2).1; omega

@[simp]
theorem purePolePowerSumPoly_zero (n : ℕ) (a b : Fin n → ℝ) :
    purePolePowerSumPoly n a b 0 = C (n : ℝ) := by rw [purePolePowerSumPoly]

theorem purePolePowerSumPoly_succ (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    purePolePowerSumPoly n a b (m + 1) = (∑ r ∈ Finset.Icc 1 m, C ((-1 : ℝ) ^ (r - 1)) *
      purePoleRootEsymmPoly n a b r * purePolePowerSumPoly n a b (m + 1 - r)) +
      C ((-1 : ℝ) ^ m * ((m : ℝ) + 1)) * purePoleRootEsymmPoly n a b (m + 1) := by
  rw [purePolePowerSumPoly]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 m) (fun r =>
    C ((-1 : ℝ) ^ (r - 1)) * purePoleRootEsymmPoly n a b r * purePolePowerSumPoly n a b (m + 1 - r))

private lemma prod_X_sub_coeff {ι : Type*} (s : Finset ι) (b : ι → ℝ) {k : ℕ} (hk : k ≤ s.card) :
    (∏ i ∈ s, (X - C (b i))).coeff k =
      (-1 : ℝ) ^ (s.card - k) * (s.val.map b).esymm (s.card - k) := by
  have h := Multiset.prod_X_sub_C_coeff (s.val.map b) (k := k) (by simpa using hk)
  simpa [Multiset.map_map] using h

private lemma coeff_finset_sum_pp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma esymm_roots_purePole {n : ℕ} {a b : Fin n → ℝ} {t : ℝ} (s : Multiset ℝ)
    (hs_card : s.card = n) (hs_prod : (s.map (fun z => X - C z)).prod = purePoleCharPoly n a b t)
    (r : ℕ) : s.esymm r = (purePoleRootEsymmPoly n a b r).eval t := by
  by_cases hr0 : r = 0
  · subst hr0; simp [purePoleRootEsymmPoly_zero]
  · by_cases hr_le : r ≤ n
    · have h := Multiset.prod_X_sub_C_coeff s (k := n - r) (by rw [hs_card]; omega)
      rw [hs_prod, hs_card, show n - (n - r) = r by omega] at h
      have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hodd : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1) = -1 := by
        rw [← pow_add, show r + (r - 1) = 2 * (r - 1) + 1 by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, pow_one, one_mul]
      have hmul := congrArg (fun z : ℝ => (-1 : ℝ) ^ r * z) h
      rw [← mul_assoc, hsq, one_mul] at hmul
      have hbeta : (∏ i : Fin n, (X - C (b i))).coeff (n - r) =
          (-1 : ℝ) ^ r * glasserCoeffBeta n b r := by
        simpa [Finset.card_fin, show n - (n - r) = r by omega, glasserCoeffBeta_def] using
          prod_X_sub_coeff Finset.univ b (k := n - r) (by simp)
      have hcoeff : ∀ k : Fin n, (∏ l ∈ Finset.univ.erase k, (X - C (b l))).coeff (n - r) =
          (-1 : ℝ) ^ (r - 1) * ((Finset.univ.erase k).val.map b).esymm (r - 1) := fun k => by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ k),
          show n - 1 - (n - r) = r - 1 by omega] using prod_X_sub_coeff (Finset.univ.erase k) b
          (k := n - r) (by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]; omega)
      rw [← hmul, purePoleCharPoly_def, coeff_sub, coeff_C_mul, hbeta,
        purePoleRootEsymmPoly_of_mem_Icc n a b (by omega) hr_le, coeff_finset_sum_pp]
      simp_rw [coeff_C_mul, hcoeff]
      simp only [eval_add, eval_C, eval_mul, eval_X, sub_eq_add_neg, mul_add, ← mul_assoc, hsq,
        one_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
      congr 1; rw [← @Finset.sum_neg_distrib (Fin n) ℝ]; refine Finset.sum_congr rfl fun k _ => ?_
      have hring : -((-1 : ℝ) ^ r * t * a k * (-1 : ℝ) ^ (r - 1) *
            ((Finset.univ.erase k).val.map b).esymm (r - 1)) =
          -(((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1)) *
            (a k * ((Finset.univ.erase k).val.map b).esymm (r - 1) * t)) := by ring
      rw [hring, hodd]; ring
    · have hgt : n < r := Nat.not_le.mp hr_le
      rw [purePoleRootEsymmPoly_of_gt n a b hgt, eval_zero]
      exact Multiset.esymm_of_card_lt (by rw [hs_card]; exact hgt)

private lemma purePolePowerSumPoly_eval_of_splits {n : ℕ} {a b : Fin n → ℝ} {t : ℝ}
    (s : Multiset ℝ) (hs_card : s.card = n)
    (hs_prod : (s.map (fun z => X - C z)).prod = purePoleCharPoly n a b t) (k : ℕ) :
    (purePolePowerSumPoly n a b k).eval t = (s.map (· ^ k)).sum := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [hs_card]
    | succ m =>
      let σ := fun r => (purePoleRootEsymmPoly n a b r).eval t
      let p := fun j => (s.map (· ^ j)).sum
      rw [purePolePowerSumPoly_succ, eval_add, ← Polynomial.coe_evalRingHom t, map_sum]
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C]
      have hnewton := Multiset.mul_esymm_eq_sum s (m + 1)
      simp_rw [esymm_roots_purePole s hs_card hs_prod] at hnewton
      change ((m + 1 : ℕ) : ℝ) * σ (m + 1) = (-1 : ℝ) ^ (m + 1 + 1) *
        ∑ c ∈ Finset.antidiagonal (m + 1) with c.1 < m + 1, (-1 : ℝ) ^ c.1 * σ c.1 * p c.2
        at hnewton
      have hσ0 : σ 0 = 1 := by simp [σ, purePoleRootEsymmPoly_zero]
      have hrest : ∑ i ∈ Finset.range m,
          (if i + 1 < m + 1 then (-1 : ℝ) ^ (i + 1) * σ (i + 1) * p (m + 1 - (i + 1)) else 0) =
          ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r * σ r * p (m + 1 - r) :=
        Finset.sum_bij (fun i _ => i + 1)
          (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun r hr => ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
            by have := Finset.mem_Icc.mp hr; omega⟩)
          (fun i hi => by
            have := Finset.mem_range.mp hi; simp only [show i + 1 < m + 1 by omega, ↓reduceIte])
      rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          if i < m + 1 then (-1 : ℝ) ^ i * σ i * p j else 0), Finset.sum_range_succ,
        Finset.sum_range_succ'] at hnewton
      simp only [lt_irrefl, ↓reduceIte, Nat.zero_lt_succ, pow_zero, one_mul, hσ0, mul_one,
        Nat.sub_zero, add_zero] at hnewton
      rw [hrest] at hnewton
      have hmul : (-1 : ℝ) ^ m * ((m : ℝ) + 1) * σ (m + 1) =
          p (m + 1) + ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r * σ r * p (m + 1 - r) := by
        have h0 := congrArg (fun z : ℝ => (-1 : ℝ) ^ m * z) hnewton
        conv_rhs at h0 =>
          rw [← mul_assoc, ← pow_add, show m + (m + 1 + 1) = 2 * (m + 1) by omega,
            pow_mul, neg_one_sq, one_pow, one_mul]
        push_cast at h0; linarith
      have hsum : ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (r - 1) * σ r *
          (purePolePowerSumPoly n a b (m + 1 - r)).eval t =
          -∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r * σ r * p (m + 1 - r) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
        have hr_neg : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          ring
        rw [ih (m + 1 - r) (by omega), hr_neg]; dsimp only [p]; ring
      change (∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (r - 1) * σ r *
        (purePolePowerSumPoly n a b (m + 1 - r)).eval t) + (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
        σ (m + 1) = p (m + 1)
      linarith

/-- Evaluation of `purePolePowerSumPoly n a b k` at `u⁻¹` equals the `k`-th branch power sum. -/
theorem purePolePowerSumPoly_eval {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (k : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (purePolePowerSumPoly n a b k).eval u⁻¹ =
      ∑ j : Fin n, (purePoleBranch hn a b ha hb j u) ^ k := by
  let s : Multiset ℝ := Finset.univ.val.map (fun j : Fin n => purePoleBranch hn a b ha hb j u)
  have hp : (s.map (fun z => X - C z)).prod = purePoleCharPoly n a b u⁻¹ := by
    rw [purePoleCharPoly_eq_prod_branches hn ha hb hu]; dsimp [s]; rw [Multiset.map_map]; rfl
  rw [purePolePowerSumPoly_eval_of_splits s (by simp [s]) hp k]; dsimp [s]
  rw [Multiset.map_map]; rfl

theorem purePoleRootEsymmPoly_one_eq (n : ℕ) (a b : Fin n → ℝ) :
    purePoleRootEsymmPoly n a b 1 =
      C (glasserCoeffBeta n b 1) + C (glasserCoeffAlpha n a 1) * X := by
  by_cases hn : n = 0
  · subst hn; have hb1 : glasserCoeffBeta 0 b 1 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp)
    rw [purePoleRootEsymmPoly_of_gt 0 a b (by omega), hb1]; simp [glasserCoeffAlpha_one]
  · rw [purePoleRootEsymmPoly_of_mem_Icc n a b le_rfl (Nat.pos_of_ne_zero hn)]
    simp [glasserCoeffAlpha_one]

theorem purePoleRootEsymmPoly_two_eq (n : ℕ) (a b : Fin n → ℝ) :
    purePoleRootEsymmPoly n a b 2 = C (glasserCoeffBeta n b 2) +
      C (glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 1 - ∑ k : Fin n, a k * b k) * X := by
  by_cases hn : n ≤ 1
  · have hb2 : glasserCoeffBeta n b 2 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp; omega)
    have hsum : glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 1 - ∑ k : Fin n, a k * b k = 0 := by
      rw [glasserCoeffAlpha_one, glasserCoeffBeta_one]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp
    rw [purePoleRootEsymmPoly_of_gt n a b (by omega), hb2, hsum, map_zero, zero_mul, add_zero]
  · rw [purePoleRootEsymmPoly_of_mem_Icc n a b (by omega) (by omega)]
    have he : ∀ k : Fin n, ((Finset.univ.erase k).val.map b).esymm 1 =
        glasserCoeffBeta n b 1 - b k := fun k => by
      rw [Multiset.esymm_one]; change ∑ l ∈ Finset.univ.erase k, b l = _
      rw [glasserCoeffBeta_one, eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← glasserCoeffAlpha_one]

theorem purePoleRootEsymmPoly_one_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (purePoleRootEsymmPoly n a b 1).eval u⁻¹ =
      glasserCoeffBeta n b 1 + glasserCoeffAlpha n a 1 * u⁻¹ := by
  rw [purePoleRootEsymmPoly_one_eq, eval_add, eval_mul, eval_C, eval_C, eval_X]

theorem purePoleRootEsymmPoly_two_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (purePoleRootEsymmPoly n a b 2).eval u⁻¹ = glasserCoeffBeta n b 2 +
      (glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 1 - ∑ k : Fin n, a k * b k) * u⁻¹ := by
  rw [purePoleRootEsymmPoly_two_eq, eval_add, eval_mul, eval_C, eval_C, eval_X]

theorem purePolePowerSumPoly_two_eq (n : ℕ) (a b : Fin n → ℝ) :
    purePolePowerSumPoly n a b 2 = C (glasserCoeffBeta n b 1 ^ 2 - 2 * glasserCoeffBeta n b 2) +
      C (2 * ∑ k : Fin n, a k * b k) * X + C (glasserCoeffAlpha n a 1 ^ 2) * X ^ 2 := by
  apply Polynomial.funext; intro t
  rw [purePolePowerSumPoly_succ, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
    pow_one, neg_one_mul, purePolePowerSumPoly_succ, Finset.Icc_eq_empty_of_lt zero_lt_one,
    Finset.sum_empty, zero_add, pow_zero, one_mul, map_one, purePoleRootEsymmPoly_one_eq,
    purePoleRootEsymmPoly_two_eq]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]; ring

theorem purePolePowerSumPoly_two_eval (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    (purePolePowerSumPoly n a b 2).eval u⁻¹ =
      (glasserCoeffBeta n b 1 ^ 2 - 2 * glasserCoeffBeta n b 2) +
        2 * (∑ k : Fin n, a k * b k) * u⁻¹ + glasserCoeffAlpha n a 1 ^ 2 * u⁻¹ ^ 2 := by
  rw [purePolePowerSumPoly_two_eq]; simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow]

/-- The weight polynomial `q_m(t) = (1 / (m + 1)) * (d/dt) T_{m+1}(t)` in `t = u⁻¹`. -/
noncomputable def purePoleWeightPoly (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) : Polynomial ℝ :=
  C (1 / ((m : ℝ) + 1)) * (purePolePowerSumPoly n a b (m + 1)).derivative

theorem purePoleWeightPoly_def (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    purePoleWeightPoly n a b m =
      C (1 / ((m : ℝ) + 1)) * (purePolePowerSumPoly n a b (m + 1)).derivative := by
  unfold purePoleWeightPoly; rfl

@[simp]
theorem purePoleWeightPoly_eval (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) (t : ℝ) :
    (purePoleWeightPoly n a b m).eval t =
      (1 / ((m : ℝ) + 1)) * (purePolePowerSumPoly n a b (m + 1)).derivative.eval t := by
  simp [purePoleWeightPoly]

/-- The induced polynomial transform for the pure-pole reduction. -/
noncomputable def purePolePolyTransform (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) :
    Polynomial ℝ := p.sum (fun m c => C c * purePoleWeightPoly n a b m)

theorem purePolePolyTransform_def (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) :
    purePolePolyTransform n a b p = p.sum (fun m c => C c * purePoleWeightPoly n a b m) := by
  unfold purePolePolyTransform; rfl

@[simp]
theorem purePolePolyTransform_eval (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) (t : ℝ) :
    (purePolePolyTransform n a b p).eval t =
      p.sum (fun m c => c * (purePoleWeightPoly n a b m).eval t) := by
  simp [purePolePolyTransform, Polynomial.eval_sum]

theorem purePoleWeightPoly_zero_eq (n : ℕ) (a b : Fin n → ℝ) :
    purePoleWeightPoly n a b 0 = C (glasserCoeffAlpha n a 1) := by
  apply Polynomial.funext; intro t
  rw [purePoleWeightPoly_eval, show (0 : ℕ) + 1 = 1 from rfl, purePolePowerSumPoly_succ]
  simp [purePoleRootEsymmPoly_one_eq]

theorem purePoleWeightPoly_one_eq (n : ℕ) (a b : Fin n → ℝ) :
    purePoleWeightPoly n a b 1 =
      C (∑ k : Fin n, a k * b k) + C (glasserCoeffAlpha n a 1 ^ 2) * X := by
  apply Polynomial.funext; intro t
  rw [purePoleWeightPoly_eval, purePolePowerSumPoly_two_eq]
  simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, derivative_pow,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_add, mul_one, eval_add, eval_C, eval_mul, eval_X]
  ring

/-- Core differential identity for the pure-pole branches (`u ≠ 0`). -/
theorem sum_purePoleBranch_pow_mul_neg_deriv_eq_weightPoly {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (m : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (∑ j : Fin n, (purePoleBranch hn a b ha hb j u) ^ m *
      (-deriv (purePoleBranch hn a b ha hb j) u)) =
      u⁻¹ ^ 2 * (purePoleWeightPoly n a b m).eval u⁻¹ := by
  have hc := ((purePolePowerSumPoly n a b (m + 1)).hasDerivAt u⁻¹).comp u (hasDerivAt_inv hu)
  have hs : HasDerivAt (fun v => ∑ j : Fin n, (purePoleBranch hn a b ha hb j v) ^ (m + 1))
      (∑ j : Fin n, ((m : ℝ) + 1) * (purePoleBranch hn a b ha hb j u) ^ m *
        deriv (purePoleBranch hn a b ha hb j) u) u :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => by
      have hj := hasDerivAt_purePoleBranch hn ha hb j hu
      rw [hj.deriv]; convert hj.pow (m + 1) using 1; push_cast; ring
  have huniq := (hc.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_ne.mem_nhds hu)
    fun _ hv => (purePolePowerSumPoly_eval hn ha hb (m + 1) hv).symm)).unique hs
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [← inv_pow u 2] at huniq; simp_rw [mul_assoc, ← Finset.mul_sum] at huniq
  have hsol := (eq_inv_mul_iff_mul_eq₀ hm).mpr huniq.symm
  rw [purePoleWeightPoly_eval, show (∑ j : Fin n, (purePoleBranch hn a b ha hb j u) ^ m *
    (-deriv (purePoleBranch hn a b ha hb j) u)) = -(∑ j : Fin n,
    (purePoleBranch hn a b ha hb j u) ^ m * deriv (purePoleBranch hn a b ha hb j) u) by
    simp [Finset.sum_neg_distrib], hsol]; ring

/-! ### 3. Main Pure-Pole Integral Reduction Theorems -/

/-- Reduction of non-negative weights and arbitrary poles `(n, a, b)` to strictly positive
weights and strictly increasing poles `(M, a', b')`. -/
theorem purePoleWeightPoly_nonneg_eq_reduced (n : ℕ) (a b : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∃ (M : ℕ) (a' b' : Fin M → ℝ), (∀ i, 0 < a' i) ∧ StrictMono b' ∧
      purePoleMap n a b =ᵐ[volume] purePoleMap M a' b' ∧
      ∀ m : ℕ, purePoleWeightPoly n a b m = purePoleWeightPoly M a' b' m := by
  classical
  let B := Finset.image b Finset.univ
  let S := B.filter (fun c => ∑ k : Fin n with b k = c, a k ≠ 0)
  have hSB : S ⊆ B := Finset.filter_subset _ B
  let emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let b' : Fin S.card → ℝ := fun i => emb i
  let a' : Fin S.card → ℝ := fun i => ∑ k : Fin n with b k = b' i, a k
  have ha' : ∀ i, 0 < a' i := fun i => lt_of_le_of_ne (Finset.sum_nonneg fun k _ => ha k)
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2.symm
  have hmap_pt : ∀ x : ℝ, x ∉ B → purePoleMap n a b x = purePoleMap S.card a' b' x :=
    fun x _ => by
      simp only [purePoleMap_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := B) (g := b)
        (fun k _ => Finset.mem_image_of_mem b (Finset.mem_univ k))]
      have hfib : ∀ c ∈ B, (∑ k : Fin n with b k = c, a k / (x - b k)) =
          (∑ k : Fin n with b k = c, a k) / (x - c) := fun c _ => by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k hk => by
          rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hfib, ← Finset.sum_subset hSB fun c hcB hcS => by
        simp only [S, Finset.mem_filter, hcB, true_and, not_not] at hcS; rw [hcS, zero_div]]
      exact (Finset.sum_bij (s := Finset.univ) (t := S) (fun i _ => b' i)
        (fun i _ => Finset.orderEmbOfFin_mem S rfl i) (fun _ _ _ _ h => emb.injective h)
        (fun c hc => let ⟨i, hi⟩ := (Finset.range_orderEmbOfFin S rfl).symm ▸ Finset.mem_coe.mpr hc
          ⟨i, Finset.mem_univ i, hi⟩) (fun _ _ => rfl)).symm
  refine ⟨S.card, a', b', ha', emb.strictMono,
    (ae_iff.mpr (by simpa using B.measure_zero volume)).mono hmap_pt, fun m => ?_⟩
  let mb := Finset.univ.val.map b; let mb' := Finset.univ.val.map b'; let E := mb - mb'
  have hle : mb' ≤ mb := Multiset.le_iff_count.mpr fun c => by
    by_cases hc : c ∈ mb'
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hc
      have hc1 : mb'.count (b' i) ≤ 1 := Multiset.nodup_iff_count_le_one.mp
        ((Finset.univ : Finset (Fin S.card)).nodup.map emb.injective) (b' i)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hSB (Finset.orderEmbOfFin_mem S rfl i))
      have hc2 : 0 < mb.count (b' i) := Multiset.count_pos.mpr
        (Multiset.mem_map.mpr ⟨k, Finset.mem_val.mpr (Finset.mem_univ k), by simpa [b'] using hk⟩)
      omega
    · simp [Multiset.count_eq_zero.mpr hc]
  have hE_add : E + mb' = mb := Multiset.sub_add_cancel hle
  have hE_card : E.card + S.card = n := by simpa [mb, mb'] using congrArg Multiset.card hE_add
  let Q : Polynomial ℝ := (E.map (fun c => X - C c)).prod
  have hchar_eq : ∀ t : ℝ, purePoleCharPoly n a b t = Q * purePoleCharPoly S.card a' b' t := by
    intro t; by_contra hne
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
      (B ∪ (purePoleCharPoly n a b t - Q * purePoleCharPoly S.card a' b' t).roots.toFinset)
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots', ne_eq, sub_ne_zero.mpr hne,
      not_false_eq_true, IsRoot.def, true_and, not_or] at hx
    have hprod_b : (∏ k : Fin n, (x - b k)) = Q.eval x * ∏ i : Fin S.card, (x - b' i) := by
      rw [show (∏ k : Fin n, (x - b k)) = (mb.map (fun c => x - c)).prod from by
            rw [Multiset.map_map]; rfl,
        show (∏ i : Fin S.card, (x - b' i)) = (mb'.map (fun c => x - c)).prod from by
            rw [Multiset.map_map]; rfl, ← hE_add, Multiset.map_add, Multiset.prod_add]
      simp [Q, eval_multiset_prod, Multiset.map_map]
    apply hx.2; rw [eval_sub, eval_mul, purePoleCharPoly_eval_eq n a b t (fun k h =>
      hx.1 (by rw [h]; exact Finset.mem_image_of_mem b (Finset.mem_univ k))),
      purePoleCharPoly_eval_eq S.card a' b' t (fun i h =>
        hx.1 (by rw [h]; exact hSB (Finset.orderEmbOfFin_mem S rfl i))),
      hmap_pt x hx.1, hprod_b]; ring
  have hpow_eq : ∀ k : ℕ, purePolePowerSumPoly n a b k =
      purePolePowerSumPoly S.card a' b' k + C ((E.map (fun x : ℝ => x ^ k)).sum) := fun k => by
    apply Polynomial.funext; intro t
    have hsplit : ∃ s' : Multiset ℝ, s'.card = S.card ∧
        (s'.map (fun z => X - C z)).prod = purePoleCharPoly S.card a' b' t := by
      by_cases ht : t = 0
      · subst ht; exact ⟨mb', by simp [mb'], by
          rw [purePoleCharPoly_def, map_zero, zero_mul, sub_zero, Multiset.map_map]; rfl⟩
      · by_cases hS0 : S.card = 0
        · exact ⟨0, by simp [hS0], by simp [purePoleCharPoly_def, Finset.card_eq_zero.mp
            (by simp [hS0] : (Finset.univ : Finset (Fin S.card)).card = 0)]⟩
        · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
          refine ⟨Finset.univ.val.map (fun j => purePoleBranch hS1 a' b' ha' emb.strictMono j t⁻¹),
            by simp, ?_⟩
          conv_rhs => rw [← inv_inv t]
          rw [Multiset.map_map, purePoleCharPoly_eq_prod_branches hS1 ha' emb.strictMono
            (inv_ne_zero ht)]; rfl
    obtain ⟨s', hs'_card, hs'_prod⟩ := hsplit
    rw [eval_add, eval_C, purePolePowerSumPoly_eval_of_splits (E + s') (by simp [hs'_card, hE_card])
      (by rw [Multiset.map_add, Multiset.prod_add, hs'_prod, hchar_eq t]) k,
      purePolePowerSumPoly_eval_of_splits s' hs'_card hs'_prod k,
      Multiset.map_add, Multiset.sum_add, add_comm]
  rw [purePoleWeightPoly_def, purePoleWeightPoly_def, hpow_eq (m + 1), derivative_add,
    derivative_C, add_zero]

private lemma Iio_union_Ioi_eq_compl : Iio (0 : ℝ) ∪ Ioi 0 = {0}ᶜ := by
  ext u; rcases lt_trichotomy u 0 with h | rfl | h <;> simp_all [ne_of_lt, ne_of_gt]

private lemma integrable_finset_sum_pp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_pp s f μ hs), Finset.sum_insert ha, ih hs]

section ReducedBranches

variable {M : ℕ} (hM : 1 ≤ M) {a' b' : Fin M → ℝ} (ha' : ∀ i, 0 < a' i) (hb' : StrictMono b')

private lemma glasserInterval_inner_ae_split {j : Fin M} (hj0 : 0 < j.val) :
    (purePoleBranch hM a' b' ha' hb' j '' Iio 0 ∪
      purePoleBranch hM a' b' ha' hb' j '' Ioi 0) =ᵐ[volume] glasserInterval M b' j.castSucc := by
  set f := purePoleBranch hM a' b' ha' hb' j
  have heq : f '' Iio 0 ∪ f '' Ioi 0 = glasserInterval M b' j.castSucc \ {f 0} := by
    rw [← Set.image_union, Iio_union_Ioi_eq_compl]
    ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    refine ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨purePoleBranch_inner_mem hM ha' hb' hj0 u,
      fun h0 => hu ((purePoleBranch_inner_strictAnti hM ha' hb' hj0).injective h0)⟩,
      fun ⟨hx, hne⟩ => ?_⟩
    obtain ⟨u, rfl⟩ := (purePoleBranch_inner_range hM ha' hb' hj0).symm ▸ hx
    exact ⟨u, fun hu => hne (hu ▸ rfl), rfl⟩
  exact heq ▸ sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton _))

private lemma purePole_half_line_cov (j : Fin M) (U : Set ℝ) (hU : U = Iio 0 ∨ U = Ioi 0)
    (g F : ℝ → ℝ) : (IntegrableOn (fun x => g x * F (purePoleMap M a' b' x))
      (purePoleBranch hM a' b' ha' hb' j '' U) ↔ IntegrableOn (fun u =>
        (g (purePoleBranch hM a' b' ha' hb' j u) *
          (-deriv (purePoleBranch hM a' b' ha' hb' j) u)) * F u) U) ∧
    (∫ x in purePoleBranch hM a' b' ha' hb' j '' U, g x * F (purePoleMap M a' b' x)) =
      ∫ u in U, (g (purePoleBranch hM a' b' ha' hb' j u) *
        (-deriv (purePoleBranch hM a' b' ha' hb' j) u)) * F u := by
  set f := purePoleBranch hM a' b' ha' hb' j
  have hmeas : MeasurableSet U := hU.elim (· ▸ measurableSet_Iio) (· ▸ measurableSet_Ioi)
  have hne : ∀ u ∈ U, u ≠ 0 := hU.elim (fun h _ hu => ne_of_lt (mem_Iio.mp (h ▸ hu)))
    (fun h _ hu => ne_of_gt (mem_Ioi.mp (h ▸ hu)))
  have hderiv : ∀ u ∈ U, HasDerivWithinAt f (deriv f u) U u := fun u hu => by
    have hd := hasDerivAt_purePoleBranch hM ha' hb' j (hne u hu); rw [← hd.deriv] at hd
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn f U := by
    by_cases hj0 : j.val = 0
    · obtain rfl : j = ⟨0, hM⟩ := Fin.ext hj0; rcases hU with rfl | rfl
      · exact (purePoleBranch_zero_strictAntiOn_Iio hM ha' hb').antitoneOn
      · exact (purePoleBranch_zero_strictAntiOn_Ioi hM ha' hb').antitoneOn
    · exact (purePoleBranch_inner_strictAnti hM ha' hb'
        (Nat.pos_of_ne_zero hj0)).antitone.antitoneOn U
  have hcongr : ∀ u ∈ U, (-deriv f u) • (g (f u) * F (purePoleMap M a' b' (f u))) =
      (g (f u) * (-deriv f u)) * F u := fun u hu => by
    rw [smul_eq_mul, purePoleMap_purePoleBranch hM ha' hb' j (hne u hu)]; ring
  refine ⟨(integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn hmeas hderiv hanti _).trans
    ⟨fun h => h.congr_fun hcongr hmeas,
      fun h => h.congr_fun (fun u hu => (hcongr u hu).symm) hmeas⟩, ?_⟩
  rw [integral_image_eq_integral_deriv_smul_of_antitoneOn hmeas hderiv hanti]
  exact setIntegral_congr_fun hmeas hcongr

private lemma purePole_branch_integrableOn_iff (g F : ℝ → ℝ) :
    Integrable (fun x => g x * F (purePoleMap M a' b' x)) ↔ ∀ j : Fin M,
      IntegrableOn (fun u => (g (purePoleBranch hM a' b' ha' hb' j u) *
        (-deriv (purePoleBranch hM a' b' ha' hb' j) u)) * F u) (Iio 0) ∧
      IntegrableOn (fun u => (g (purePoleBranch hM a' b' ha' hb' j u) *
        (-deriv (purePoleBranch hM a' b' ha' hb' j) u)) * F u) (Ioi 0) := by
  rw [integrable_iff_integrableOn_glasserInterval hb']
  have hcov := purePole_half_line_cov hM ha' hb'
  constructor
  · intro h j; by_cases hj0 : j.val = 0
    · obtain rfl : j = ⟨0, hM⟩ := Fin.ext hj0
      exact ⟨(hcov ⟨0, hM⟩ (Iio 0) (Or.inl rfl) g F).1.mp
          ((purePoleBranch_zero_image_Iio hM ha' hb').symm ▸ h 0),
        (hcov ⟨0, hM⟩ (Ioi 0) (Or.inr rfl) g F).1.mp
          ((purePoleBranch_zero_image_Ioi hM ha' hb').symm ▸ h (Fin.last M))⟩
    · have hu := (integrableOn_congr_set_ae (glasserInterval_inner_ae_split hM ha' hb'
        (Nat.pos_of_ne_zero hj0))).mpr (h j.castSucc)
      rw [integrableOn_union] at hu
      exact ⟨(hcov j (Iio 0) (Or.inl rfl) g F).1.mp hu.1,
        (hcov j (Ioi 0) (Or.inr rfl) g F).1.mp hu.2⟩
  · intro h k; by_cases hk0 : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hk0; rw [← purePoleBranch_zero_image_Iio hM ha' hb']
      exact (hcov ⟨0, hM⟩ (Iio 0) (Or.inl rfl) g F).1.mpr (h ⟨0, hM⟩).1
    · by_cases hkn : k.val = M
      · obtain rfl : k = Fin.last M := Fin.ext hkn
        rw [← purePoleBranch_zero_image_Ioi hM ha' hb']
        exact (hcov ⟨0, hM⟩ (Ioi 0) (Or.inr rfl) g F).1.mpr (h ⟨0, hM⟩).2
      · let j : Fin M := ⟨k.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkn⟩
        rw [show k = j.castSucc from Fin.ext rfl, ← integrableOn_congr_set_ae
          (glasserInterval_inner_ae_split hM ha' hb' (Nat.pos_of_ne_zero hk0)), integrableOn_union]
        exact ⟨(hcov j (Iio 0) (Or.inl rfl) g F).1.mpr (h j).1,
          (hcov j (Ioi 0) (Or.inr rfl) g F).1.mpr (h j).2⟩

private lemma purePole_branch_integral_eq {g F : ℝ → ℝ}
    (hgF : Integrable (fun x : ℝ => g x * F (purePoleMap M a' b' x))) :
    ∫ x : ℝ, g x * F (purePoleMap M a' b' x) = ∫ u : ℝ, (∑ j : Fin M,
      g (purePoleBranch hM a' b' ha' hb' j u) * (-deriv (purePoleBranch hM a' b' ha' hb' j) u)) *
        F u := by
  let term : Fin M → ℝ → ℝ := fun j u =>
    (g (purePoleBranch hM a' b' ha' hb' j u) * (-deriv (purePoleBranch hM a' b' ha' hb' j) u)) * F u
  have hint_fn := (purePole_branch_integrableOn_iff hM ha' hb' g F).mp hgF
  have hcov := purePole_half_line_cov hM ha' hb'
  have hinner : ∀ j ∈ Finset.univ.erase (⟨0, hM⟩ : Fin M),
      ∫ x in glasserInterval M b' j.castSucc, g x * F (purePoleMap M a' b' x) =
        (∫ u in Iio 0, term j u) + (∫ u in Ioi 0, term j u) := fun j hj => by
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 =>
      (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa using h0))
    have hanti := purePoleBranch_inner_strictAnti hM ha' hb' hjpos
    have hdisj : Disjoint (purePoleBranch hM a' b' ha' hb' j '' Iio 0)
        (purePoleBranch hM a' b' ha' hb' j '' Ioi 0) := Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, h12⟩
      linarith [hanti.injective h12.symm, mem_Iio.mp hu₁, mem_Ioi.mp hu₂]
    rw [← setIntegral_congr_set (glasserInterval_inner_ae_split hM ha' hb' hjpos),
      setIntegral_union hdisj (measurableSet_Ioi.image_of_antitoneOn (hanti.antitone.antitoneOn _))
        ((hcov j (Iio 0) (Or.inl rfl) g F).1.mpr (hint_fn j).1)
        ((hcov j (Ioi 0) (Or.inr rfl) g F).1.mpr (hint_fn j).2),
      (hcov j (Iio 0) (Or.inl rfl) g F).2, (hcov j (Ioi 0) (Or.inr rfl) g F).2]
  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] Set.univ :=
    Filter.eventuallyEqSet_univ.mpr (by rw [Iio_union_Ioi_eq_compl, mem_ae_iff]; simp)
  rw [integral_eq_sum_glasserInterval hb' hgF, Fin.sum_univ_castSucc,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hM⟩ : Fin M)),
    show (⟨0, hM⟩ : Fin M).castSucc = (0 : Fin (M + 1)) from Fin.ext rfl,
    ← purePoleBranch_zero_image_Iio hM ha' hb', (hcov ⟨0, hM⟩ (Iio 0) (Or.inl rfl) g F).2,
    ← purePoleBranch_zero_image_Ioi hM ha' hb', (hcov ⟨0, hM⟩ (Ioi 0) (Or.inr rfl) g F).2,
    Finset.sum_congr rfl hinner]
  have hrearr : (∫ u in Iio 0, term ⟨0, hM⟩ u) +
      ∑ j ∈ Finset.univ.erase ⟨0, hM⟩, ((∫ u in Iio 0, term j u) + ∫ u in Ioi 0, term j u) +
      ∫ u in Ioi 0, term ⟨0, hM⟩ u =
      (∑ j : Fin M, ∫ u in Iio 0, term j u) + ∑ j : Fin M, ∫ u in Ioi 0, term j u := by
    rw [Finset.sum_add_distrib]
    linarith [Finset.add_sum_erase Finset.univ (fun j => ∫ u in Iio 0, term j u)
        (Finset.mem_univ ⟨0, hM⟩),
      Finset.add_sum_erase Finset.univ (fun j => ∫ u in Ioi 0, term j u)
        (Finset.mem_univ ⟨0, hM⟩)]
  change (∫ u in Iio 0, term ⟨0, hM⟩ u) +
      ∑ j ∈ Finset.univ.erase ⟨0, hM⟩, ((∫ u in Iio 0, term j u) + ∫ u in Ioi 0, term j u) +
      ∫ u in Ioi 0, term ⟨0, hM⟩ u = _
  rw [hrearr,
    ← integral_finset_sum_pp Finset.univ term (volume.restrict (Iio 0)) fun j _ => (hint_fn j).1,
    ← integral_finset_sum_pp Finset.univ term (volume.restrict (Ioi 0)) fun j _ => (hint_fn j).2,
    ← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 =>
        lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2)) measurableSet_Ioi
      (integrable_finset_sum_pp Finset.univ _ _ fun j _ => (hint_fn j).1)
      (integrable_finset_sum_pp Finset.univ _ _ fun j _ => (hint_fn j).2),
    setIntegral_congr_set hae, setIntegral_univ]
  congr 1 with u; simp [Finset.sum_mul]

end ReducedBranches

private lemma eq_zero_of_integrable_poly_mul {p : Polynomial ℝ} {c : ℝ} (hp : p ≠ 0)
    (h : Integrable (fun x : ℝ => p.eval x * c)) : c = 0 := by
  by_contra hc
  have hp_int : Integrable (fun x : ℝ => p.eval x) volume :=
    (h.div_const c).congr (Filter.Eventually.of_forall fun x => by dsimp only; simp [hc])
  by_cases hd : p.natDegree = 0
  · have hq := eq_C_of_natDegree_eq_zero hd
    rcases (integrableOn_const_iff (C := p.coeff 0)).mp (hp_int.integrableOn.congr_fun
      (fun x _ => by dsimp only; rw [hq, eval_C, coeff_C_zero]) MeasurableSet.univ) with h0 | hf
    · exact hp (by rw [hq, show p.coeff 0 = 0 by simpa using h0, map_zero])
    · exact hf.ne Real.volume_univ
  · obtain ⟨R, hR⟩ := eventually_atTop.mp ((Polynomial.tendsto_norm_atTop p
      (by rw [degree_eq_natDegree hp]; exact WithBot.coe_pos.mpr (Nat.pos_of_ne_zero hd))
      tendsto_norm_atTop_atTop).eventually_ge_atTop 1)
    rcases (integrableOn_const_iff (C := (1 : ℝ))).mp (hp_int.norm.integrableOn.mono'
      aestronglyMeasurable_const (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => by
        rw [Real.norm_of_nonneg zero_le_one]; exact hR x hx)) with h0 | hf
    · simp at h0
    · exact hf.ne Real.volume_Ici

/-- Main polynomial reduction theorem for `u_1` (Equation (25)). -/
theorem purePole_polynomial_reduction {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (p : Polynomial ℝ) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => p.eval x * F (purePoleMap n a b x))) :
    ∫ x : ℝ, p.eval x * F (purePoleMap n a b x) =
      ∫ u : ℝ, (u⁻¹ ^ 2 * (purePolePolyTransform n a b p).eval u⁻¹) * F u := by
  obtain ⟨M, a', b', ha', hb', hmap, hq⟩ := purePoleWeightPoly_nonneg_eq_reduced n a b ha
  have hF' : Integrable (fun x => p.eval x * F (purePoleMap M a' b' x)) volume :=
    hF.congr (hmap.mono fun x hx => by dsimp only; rw [hx])
  have hpoly : purePolePolyTransform n a b p = purePolePolyTransform M a' b' p := by
    simp only [purePolePolyTransform_def, hq]
  have hint_eq : ∫ x, p.eval x * F (purePoleMap n a b x) =
      ∫ x, p.eval x * F (purePoleMap M a' b' x) :=
    integral_congr_ae (hmap.mono fun x hx => by dsimp only; rw [hx])
  by_cases hM : M = 0
  · subst hM; have h0 : ∀ x, purePoleMap 0 a' b' x = 0 := fun _ => by simp [purePoleMap_apply]
    simp_rw [h0] at hF' hint_eq
    have hps : ∀ m, purePolePowerSumPoly 0 a' b' (m + 1) = 0 := fun m => by
      rw [purePolePowerSumPoly_succ, purePoleRootEsymmPoly_of_gt 0 a' b' (by omega), mul_zero,
        add_zero, Finset.sum_eq_zero]
      intro r hr; have := (Finset.mem_Icc.mp hr).1
      rw [purePoleRootEsymmPoly_of_gt 0 a' b' (by omega), mul_zero, zero_mul]
    have htr0 : purePolePolyTransform 0 a' b' p = 0 := by
      rw [purePolePolyTransform_def, Polynomial.sum_def]
      exact Finset.sum_eq_zero fun m _ => by simp [purePoleWeightPoly_def, hps m]
    rw [hint_eq, hpoly, htr0]; simp only [eval_zero, mul_zero, zero_mul, integral_zero]
    by_cases hp : p = 0
    · subst hp; simp
    · rw [eq_zero_of_integrable_poly_mul hp hF']; simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    rw [hint_eq, purePole_branch_integral_eq hM1 ha' hb' hF', hpoly]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    have hu0 : u ≠ 0 := by simpa using hu
    congr 1; rw [purePolePolyTransform_eval, Polynomial.sum_def, Finset.mul_sum]
    conv_lhs => arg 2; ext j; rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_purePoleBranch_pow_mul_neg_deriv_eq_weightPoly hM1 ha' hb' m hu0]; ring

/-- Main monomial reduction theorem for `u_1` (Equation (25)). -/
theorem purePole_monomial_reduction {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (m : ℕ) {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => x ^ m * F (purePoleMap n a b x))) :
    ∫ x : ℝ, x ^ m * F (purePoleMap n a b x) =
      ∫ u : ℝ, (u⁻¹ ^ 2 * (purePoleWeightPoly n a b m).eval u⁻¹) * F u := by
  have h := purePole_polynomial_reduction ha (X ^ m) (by simpa only [eval_X_pow] using hF)
  rw [show purePolePolyTransform n a b (X ^ m) = purePoleWeightPoly n a b m from Polynomial.funext
    fun _ => by rw [purePolePolyTransform_eval, Polynomial.sum_def, support_X_pow,
      Finset.sum_singleton, coeff_X_pow_self, one_mul]] at h
  simpa only [eval_X_pow] using h

/-- Boole's pure-pole identity (degree 0): `∫ x, F (u_1(x)) = (∑ k, a_k) * ∫ u, F u / u^2`. -/
theorem purePole_integral_deg_zero {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => F (purePoleMap n a b x))) :
    ∫ x : ℝ, F (purePoleMap n a b x) = (∑ k : Fin n, a k) * ∫ u : ℝ, F u / u ^ 2 := by
  have h := purePole_monomial_reduction ha 0 (by simpa only [pow_zero, one_mul] using hF)
  rw [purePoleWeightPoly_zero_eq, glasserCoeffAlpha_one] at h
  simp only [pow_zero, one_mul, eval_C] at h
  rw [h, ← integral_const_mul]; congr 1 with u; ring

/-- Equivalent single-pole form of Boole's identity when `0 < ∑ k, a_k`. -/
theorem purePole_integral_deg_zero_eq_single_pole {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hA : 0 < ∑ k : Fin n, a k) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => F (purePoleMap n a b x))) :
    ∫ x : ℝ, F (purePoleMap n a b x) = ∫ x : ℝ, F ((∑ k : Fin n, a k) / x) := by
  set A : ℝ := ∑ k : Fin n, a k
  obtain ⟨M, a', b', ha', hb', hmap, hq⟩ := purePoleWeightPoly_nonneg_eq_reduced n a b ha
  have hA_eq : A = ∑ i : Fin M, a' i := by
    simpa only [purePoleWeightPoly_zero_eq, eval_C, glasserCoeffAlpha_one] using
      congrArg (fun q : Polynomial ℝ => q.eval 0) (hq 0)
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hA_eq; linarith
  have hmem := (purePole_branch_integrableOn_iff hM1 ha' hb' (fun _ => 1) F).mp
    (hF.congr (hmap.mono fun x hx => by dsimp only; rw [one_mul, hx]))
  have ha1 : ∀ k : Fin 1, 0 < (![A] : Fin 1 → ℝ) k := fun k => by fin_cases k; exact hA
  have hb1 : StrictMono (![0] : Fin 1 → ℝ) := Fin.strictMono_iff_lt_succ.mpr fun i => Fin.elim0 i
  have hsingle : purePoleMap 1 ![A] ![0] = fun y => A / y :=
    funext fun _ => by simp [purePoleMap_apply]
  have hJ : ∀ U, U = Iio 0 ∨ U = Ioi 0 → IntegrableOn (fun u =>
      ((fun _ => (1 : ℝ)) (purePoleBranch (n := 1) le_rfl ![A] ![0] ha1 hb1 0 u) *
        (-deriv (purePoleBranch (n := 1) le_rfl ![A] ![0] ha1 hb1 0) u)) * F u) U :=
    fun U hU => IntegrableOn.congr_fun (integrable_finset_sum_pp Finset.univ _ (volume.restrict U)
      fun j _ => hU.elim (· ▸ (hmem j).1) (· ▸ (hmem j).2)) (fun u hu => by
        have hu0 : u ≠ 0 := hU.elim (fun h => ne_of_lt (mem_Iio.mp (h ▸ hu)))
          (fun h => ne_of_gt (mem_Ioi.mp (h ▸ hu)))
        have hdM := sum_purePoleBranch_pow_mul_neg_deriv_eq_weightPoly hM1 ha' hb' 0 hu0
        have hd1 := sum_purePoleBranch_pow_mul_neg_deriv_eq_weightPoly le_rfl ha1 hb1 0 hu0
        simp only [purePoleWeightPoly_zero_eq, glasserCoeffAlpha_one, eval_C, ← hA_eq,
          pow_zero, one_mul, Fin.sum_univ_one, Matrix.cons_val_zero] at hdM hd1
        simp only [one_mul, ← Finset.sum_mul, hdM, hd1])
      (hU.elim (· ▸ measurableSet_Iio) (· ▸ measurableSet_Ioi))
  have hJ_int : Integrable (fun y => F (A / y)) := by
    simpa only [hsingle, one_mul] using (purePole_branch_integrableOn_iff le_rfl ha1 hb1
      (fun _ => 1) F).mpr fun j => by
        fin_cases j; exact ⟨hJ (Iio 0) (Or.inl rfl), hJ (Ioi 0) (Or.inr rfl)⟩
  have hdeg := purePole_integral_deg_zero (n := 1) (a := ![A]) (b := ![0])
    (fun k => by fin_cases k; exact hA.le) (by rw [hsingle]; exact hJ_int)
  rw [hsingle, Fin.sum_univ_one] at hdeg; exact (purePole_integral_deg_zero ha hF).trans hdeg.symm

/-- Degree-1 pure-pole integral reduction:
`∫ x, x * F (u_1(x)) = ∫ u, ((∑ k, a_k b_k) / u^2 + (∑ k, a_k)^2 / u^3) * F u`. -/
theorem purePole_integral_deg_one {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => x * F (purePoleMap n a b x))) :
    ∫ x : ℝ, x * F (purePoleMap n a b x) =
      ∫ u : ℝ, ((∑ k : Fin n, a k * b k) / u ^ 2 + (∑ k : Fin n, a k) ^ 2 / u ^ 3) * F u := by
  have h := purePole_monomial_reduction ha 1 (by simpa only [pow_one] using hF)
  rw [purePoleWeightPoly_one_eq, glasserCoeffAlpha_one] at h
  simp only [pow_one, eval_add, eval_C, eval_mul, eval_X] at h
  rw [h]; congr 1 with u; simp only [div_eq_mul_inv, inv_pow]; ring

theorem integrable_comp_purePoleMap_of_integrable_div_sq {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : StrictMono b) {F : ℝ → ℝ}
    (hF : Integrable (fun u : ℝ => F u / u ^ 2)) :
    Integrable (fun x : ℝ => F (purePoleMap n a b x)) := by
  let A : ℝ := ∑ k : Fin n, a k
  have hA : 0 < A := Finset.sum_pos (fun k _ => ha k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hF_meas : AEStronglyMeasurable F volume := by
    refine ((continuous_pow 2).aestronglyMeasurable.mul hF.aestronglyMeasurable).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    simp only [Pi.mul_apply]; field_simp [show u ≠ 0 by simpa using hu]
  have hint : ∀ (j : Fin n) (U : Set ℝ), U = Iio 0 ∨ U = Ioi 0 → IntegrableOn (fun u =>
      ((fun _ => (1 : ℝ)) (purePoleBranch hn a b ha hb j u) *
        (-deriv (purePoleBranch hn a b ha hb j) u)) * F u) U := fun j U hU => by
    have hmeas_U : MeasurableSet U := hU.elim (· ▸ measurableSet_Iio) (· ▸ measurableSet_Ioi)
    refine (hF.const_mul A).norm.integrableOn.mono'
      (((measurable_deriv _).neg.const_mul (1 : ℝ)).aestronglyMeasurable.mul
        (hF_meas.mono_measure Measure.restrict_le_self))
      (ae_restrict_of_forall_mem hmeas_U fun u hu => ?_)
    have hu0 : u ≠ 0 := hU.elim (fun h => ne_of_lt (mem_Iio.mp (h ▸ hu)))
      (fun h => ne_of_gt (mem_Ioi.mp (h ▸ hu)))
    have hsum_eq := sum_purePoleBranch_pow_mul_neg_deriv_eq_weightPoly hn ha hb 0 hu0
    rw [purePoleWeightPoly_zero_eq, glasserCoeffAlpha_one, eval_C] at hsum_eq
    simp only [pow_zero, one_mul] at hsum_eq
    have hd_nn : 0 ≤ -deriv (purePoleBranch hn a b ha hb j) u :=
      neg_nonneg.mpr (deriv_purePoleBranch_neg hn ha hb j hu0).le
    have hle_A : -deriv (purePoleBranch hn a b ha hb j) u ≤ A / u ^ 2 :=
      (Finset.single_le_sum (fun i _ => neg_nonneg.mpr (deriv_purePoleBranch_neg hn ha hb i hu0).le)
        (Finset.mem_univ j)).trans_eq (by rw [hsum_eq, inv_pow, div_eq_mul_inv, mul_comm])
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn, Real.norm_eq_abs, abs_mul,
      abs_of_pos hA, abs_div, abs_of_nonneg (sq_nonneg u)]
    exact (mul_le_mul_of_nonneg_right hle_A (abs_nonneg _)).trans_eq (by ring)
  simpa only [one_mul] using (purePole_branch_integrableOn_iff hn ha hb (fun _ => 1) F).mpr fun j =>
    ⟨hint j (Iio 0) (Or.inl rfl), hint j (Ioi 0) (Or.inr rfl)⟩

/-- Joint non-vacuity witness for pure-pole reduction (`n = 2`, `a = ![1, 2]`, `b = ![-1, 1]`,
`F(u) = u^2 * exp(-u^2)`): `F(u) / u^2 = exp(-u^2)` is integrable and both sides equal `3 √π`. -/
theorem nonvacuity_purePole_reduction_witness :
    let a : Fin 2 → ℝ := ![1, 2]
    let b : Fin 2 → ℝ := ![-1, 1]
    let F : ℝ → ℝ := fun u => u ^ 2 * Real.exp (-u ^ 2)
    (∀ k, 0 < a k) ∧ StrictMono b ∧ Integrable (fun x : ℝ => F (purePoleMap 2 a b x)) ∧
      Integrable (fun u : ℝ => F u / u ^ 2) ∧
      ∫ x : ℝ, F (purePoleMap 2 a b x) = 3 * Real.sqrt Real.pi ∧
      (∑ k : Fin 2, a k) * ∫ u : ℝ, F u / u ^ 2 = 3 * Real.sqrt Real.pi := by
  intro a b F
  have ha : ∀ k, 0 < a k := fun k => by fin_cases k <;> norm_num [a]
  have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; norm_num [b]
  have hae : (fun u : ℝ => F u / u ^ 2) =ᵐ[volume] fun u : ℝ => Real.exp (-u ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    dsimp only [F]; field_simp [show u ≠ 0 by simpa using hu]
  have hF_div : Integrable (fun u : ℝ => F u / u ^ 2) :=
    ((integrable_exp_neg_mul_sq zero_lt_one).congr
      (Filter.Eventually.of_forall fun u => by simp)).congr hae.symm
  have hF_comp := integrable_comp_purePoleMap_of_integrable_div_sq (by omega) ha hb hF_div
  have hrhs : (∑ k : Fin 2, a k) * ∫ u : ℝ, F u / u ^ 2 = 3 * Real.sqrt Real.pi := by
    rw [show ∑ k : Fin 2, a k = 3 by simp [Fin.sum_univ_two, a]; norm_num,
      integral_congr_ae hae]; simpa using integral_gaussian 1
  exact ⟨ha, hb, hF_comp, hF_div,
    by rw [purePole_integral_deg_zero (fun k => (ha k).le) hF_comp, hrhs], hrhs⟩

end

end Papers.arxiv_2512_11910
