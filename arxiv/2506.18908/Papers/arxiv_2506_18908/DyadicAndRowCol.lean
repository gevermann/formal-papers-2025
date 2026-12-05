module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18908.Defs
public import Papers.arxiv_2506_18908.WeightFunctions
public import Papers.arxiv_2506_18908.LpAndAdmissibility

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Quasi-Submultiplicativity, Dyadic Annulus Tail, and Row/Column Bounds

Conjugate-exponent helper lemmas (`conjExponent_toReal_pos`, `inv_conjExponent_toReal_pos`),
quasi-submultiplicativity of polynomial weights (with $D = 1$ counterexamples for $s > 1$),
dyadic annulus tail summability outside metric balls, and uniform row/column $\ell^{p'}$ bounds
for Section 4 of Hao Yu's *"Proof of admissible weights"* (`arXiv:2506.18908v1`).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_18908

/-! ### Helper Lemmas on Conjugate Exponents -/

section Helpers

/-- If $1 \le p$, then its conjugate exponent $p'$ satisfies $1 \le p'$. -/
lemma one_le_conjExponent' {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ ENNReal.conjExponent p :=
  (ENNReal.HolderConjugate.conjExponent hp).symm.one_le

/-- The conjugate exponent of $1$ in $\mathbb{R}_{\ge 0}^\infty$ is $\infty$. -/
lemma conjExponent_one_eq_top : ENNReal.conjExponent (1 : ℝ≥0∞) = ∞ :=
  ((ENNReal.HolderConjugate.conjExponent (le_rfl : (1 : ℝ≥0∞) ≤ 1)).symm.eq_top_iff_eq_one).mpr rfl

/-- If $1 < p$, then its conjugate exponent $p'$ is finite. -/
lemma conjExponent_ne_top_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) : ENNReal.conjExponent p ≠ ∞ :=
  (ENNReal.HolderConjugate.conjExponent hp.le).symm.ne_top_iff_ne_one.mpr hp.ne'

/-- If $1 \le p$, then its conjugate exponent $p'$ is nonzero. -/
lemma conjExponent_ne_zero {p : ℝ≥0∞} (hp : 1 ≤ p) : ENNReal.conjExponent p ≠ 0 :=
  (zero_lt_one.trans_le (one_le_conjExponent' hp)).ne'

/-- If $1 < p$, then $(p').\mathrm{toReal} > 0$. -/
lemma conjExponent_toReal_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < (ENNReal.conjExponent p).toReal :=
  ENNReal.toReal_pos (conjExponent_ne_zero hp.le) (conjExponent_ne_top_of_one_lt hp)

/-- If $1 < p$, then $1 \le (p').\mathrm{toReal}$. -/
lemma one_le_conjExponent_toReal {p : ℝ≥0∞} (hp : 1 < p) : 1 ≤ (ENNReal.conjExponent p).toReal := by
  have hne : ENNReal.conjExponent p ≠ ∞ := conjExponent_ne_top_of_one_lt hp
  simpa using ENNReal.toReal_mono hne (one_le_conjExponent' hp.le)

/-- If $1 < p$, then $((p')^{-1}).\mathrm{toReal} > 0$. -/
lemma inv_conjExponent_toReal_pos {p : ℝ≥0∞} (hp : 1 < p) :
    0 < ((ENNReal.conjExponent p)⁻¹).toReal := by
  rw [ENNReal.toReal_inv]; exact inv_pos.mpr (conjExponent_toReal_pos hp)

/-- If $0 < d$ and $((p')^{-1}).\mathrm{toReal} \cdot d < s$, then $0 < s$. -/
lemma pos_of_inv_conjExponent_mul_lt {p : ℝ≥0∞} {d s : ℝ}
    (hd : 0 < d) (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) : 0 < s :=
  (mul_nonneg ENNReal.toReal_nonneg hd.le).trans_lt hs

end Helpers

/-! ### Quasi-Submultiplicativity and $D = 1$ Counterexamples -/

section QuasiSubmultiplicativity

/-- When $0 \le s \le 1$, `polynomialWeight s` satisfies the quasi-submultiplicativity inequality
with constant $D = 1$ and auxiliary weight `constKernelWeight X`. -/
theorem polynomialWeight_subadditive_of_le_one {X : Type*} [PseudoMetricSpace X] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x y z : X) :
    polynomialWeight s x y ≤
      polynomialWeight s x z * constKernelWeight X z y +
        constKernelWeight X x z * polynomialWeight s z y := by
  rw [polynomialWeight_apply, polynomialWeight_apply, polynomialWeight_apply,
    constKernelWeight_apply, constKernelWeight_apply, mul_one, one_mul]
  have hxz : 0 ≤ 1 + dist x z := by linarith [dist_nonneg (x := x) (y := z)]
  have hzy : 0 ≤ 1 + dist z y := by linarith [dist_nonneg (x := z) (y := y)]
  have hxy : 0 ≤ 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have htri : 1 + dist x y ≤ (1 + dist x z) + (1 + dist z y) := by linarith [dist_triangle x z y]
  exact (Real.rpow_le_rpow hxy htri hs0).trans (Real.rpow_add_le_add_rpow hxz hzy hs0 hs1)

/-- For every $s \ge 0$, `polynomialWeight s` satisfies the quasi-submultiplicativity inequality
with constant $D = \max(1, 2^{s-1})$ and auxiliary weight `constKernelWeight X`. -/
theorem polynomialWeight_quasiSubmul {X : Type*} [PseudoMetricSpace X] {s : ℝ}
    (hs : 0 ≤ s) (x y z : X) :
    polynomialWeight s x y ≤
      max 1 ((2 : ℝ) ^ (s - 1)) *
        (polynomialWeight s x z * constKernelWeight X z y +
          constKernelWeight X x z * polynomialWeight s z y) := by
  rcases le_or_gt s 1 with hs1 | hs1
  · have hpow : (2 : ℝ) ^ (s - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    rw [max_eq_left hpow, one_mul]
    exact polynomialWeight_subadditive_of_le_one hs hs1 x y z
  · have hpow : 1 ≤ (2 : ℝ) ^ (s - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    rw [max_eq_right hpow, polynomialWeight_apply, polynomialWeight_apply, polynomialWeight_apply,
      constKernelWeight_apply, constKernelWeight_apply, mul_one, one_mul]
    let u : ℝ≥0 := ⟨1 + dist x z, by linarith [dist_nonneg (x := x) (y := z)]⟩
    let v : ℝ≥0 := ⟨1 + dist z y, by linarith [dist_nonneg (x := z) (y := y)]⟩
    have hxy : 0 ≤ 1 + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
    have htri : 1 + dist x y ≤ ((u + v : ℝ≥0) : ℝ) := by
      change 1 + dist x y ≤ (1 + dist x z) + (1 + dist z y); linarith [dist_triangle x z y]
    have h1 : (1 + dist x y) ^ s ≤ (((u + v) ^ s : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_rpow]; exact Real.rpow_le_rpow hxy htri hs
    have h2 := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_mul_rpow_add_rpow u v hs1.le)
    rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_rpow,
      NNReal.coe_rpow, NNReal.coe_ofNat] at h2
    exact h1.trans h2

/-- Distance formula on `Multiplicative ℤ` in terms of integer casts. -/
lemma dist_multiplicative_int_cast (m n : ℤ) :
    dist (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) = |(m : ℝ) - (n : ℝ)| := by
  rw [← dist_toAdd]
  change dist m n = |(m : ℝ) - (n : ℝ)|
  rw [Int.dist_eq]

/-- Explicit counterexample evaluation on `Multiplicative ℤ` at $s = 2$:
$w_2(1, \mathrm{ofAdd}(2)) = 9$. -/
theorem polynomialWeight_two_multiplicative_int_one_two :
    polynomialWeight (X := Multiplicative ℤ) 2 1 (Multiplicative.ofAdd 2) = 9 := by
  rw [polynomialWeight_apply, show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
    dist_multiplicative_int_cast]
  norm_num [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Explicit counterexample evaluation on `Multiplicative ℤ` at $s = 2$:
for $x = 1$, $z = \mathrm{ofAdd}(1)$, $y = \mathrm{ofAdd}(2)$, the subadditive right-hand side
with $D = 1$ equals $8$. -/
theorem polynomialWeight_two_multiplicative_int_rhs_eq_eight :
    1 * (polynomialWeight (X := Multiplicative ℤ) 2 1 (Multiplicative.ofAdd 1) *
      constKernelWeight (Multiplicative ℤ) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) +
      constKernelWeight (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) *
      polynomialWeight (X := Multiplicative ℤ) 2 (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 2)) = 8 := by
  rw [polynomialWeight_apply, polynomialWeight_apply, constKernelWeight_apply,
    constKernelWeight_apply, show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
    dist_multiplicative_int_cast, dist_multiplicative_int_cast]
  norm_num [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Sharp counterexample on `Multiplicative ℤ`: at $s = 2$, the quasi-submultiplicativity
inequality with $D = 1$ and $v = \mathrm{constKernelWeight}$ fails ($9 \not\le 8$). -/
theorem not_polynomialWeight_two_subadditive_multiplicative_int :
    ¬ (∀ x y z : Multiplicative ℤ,
      polynomialWeight (X := Multiplicative ℤ) 2 x y ≤
        1 * (polynomialWeight (X := Multiplicative ℤ) 2 x z *
          constKernelWeight (Multiplicative ℤ) z y +
          constKernelWeight (Multiplicative ℤ) x z *
          polynomialWeight (X := Multiplicative ℤ) 2 z y)) := by
  intro h
  have h1 := h 1 (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1)
  rw [polynomialWeight_two_multiplicative_int_one_two,
    polynomialWeight_two_multiplicative_int_rhs_eq_eight] at h1
  linarith

/-- On `Multiplicative ℤ`, the $D = 1$ submultiplicativity inequality fails for every $s > 1$. -/
theorem not_polynomialWeight_subadditive_multiplicative_int_of_one_lt {s : ℝ} (hs : 1 < s) :
    ¬ (∀ x y z : Multiplicative ℤ,
      polynomialWeight (X := Multiplicative ℤ) s x y ≤
        1 * (polynomialWeight (X := Multiplicative ℤ) s x z *
          constKernelWeight (Multiplicative ℤ) z y +
          constKernelWeight (Multiplicative ℤ) x z *
          polynomialWeight (X := Multiplicative ℤ) s z y)) := by
  intro h
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 2 * (n : ℝ)) / (1 + (n : ℝ))) ^ s)
      atTop (𝓝 ((2 : ℝ) ^ s)) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 + 2 * (n : ℝ)) / (1 + (n : ℝ))) atTop (𝓝 2) := by
      have heq : (fun n : ℕ ↦ (1 + 2 * (n : ℝ)) / (1 + (n : ℝ))) =
          fun n : ℕ ↦ 2 - 1 / ((n : ℝ) + 1) := by
        ext n
        have hn : 1 + (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    exact Filter.Tendsto.rpow hbase (tendsto_const_nhds (x := s)) (Or.inl (by norm_num))
  have hlt : (2 : ℝ) < (2 : ℝ) ^ s := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hs
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists_forall_of_atTop
  have hspec := h 1 (Multiplicative.ofAdd (2 * (N : ℤ))) (Multiplicative.ofAdd (N : ℤ))
  have hd02 : dist (1 : Multiplicative ℤ) (Multiplicative.ofAdd (2 * (N : ℤ))) = 2 * (N : ℝ) := by
    rw [show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
      dist_multiplicative_int_cast]
    push_cast; rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hd01 : dist (1 : Multiplicative ℤ) (Multiplicative.ofAdd (N : ℤ)) = (N : ℝ) := by
    rw [show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
      dist_multiplicative_int_cast]
    push_cast; rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hd12 : dist (Multiplicative.ofAdd (N : ℤ)) (Multiplicative.ofAdd (2 * (N : ℤ))) =
      (N : ℝ) := by
    rw [dist_multiplicative_int_cast]
    push_cast
    rw [show (N : ℝ) - 2 * (N : ℝ) = -(N : ℝ) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [polynomialWeight_apply, polynomialWeight_apply, polynomialWeight_apply,
    constKernelWeight_apply, constKernelWeight_apply, hd02, hd01, hd12,
    mul_one, one_mul, one_mul, ← two_mul] at hspec
  have hpos : 0 < (1 + (N : ℝ)) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hdiv : ((1 + 2 * (N : ℝ)) / (1 + (N : ℝ))) ^ s ≤ 2 := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  exact (hN N le_rfl).not_ge hdiv

end QuasiSubmultiplicativity

/-! ### Dyadic Annulus Tail Estimate -/

section DyadicAnnulus

/-- Nonnegativity of any real power of `polynomialWeight s x z`. -/
lemma polynomialWeight_rpow_nonneg {X : Type*} [PseudoMetricSpace X]
    (s q : ℝ) (x z : X) : 0 ≤ polynomialWeight s x z ^ q := by
  rw [polynomialWeight_apply]
  exact Real.rpow_nonneg (Real.rpow_nonneg (by linarith [dist_nonneg (x := x) (y := z)]) _) _

private noncomputable def dyadicShell {X : Type*} [PseudoMetricSpace X]
    (τ : ℝ) (x y : X) : ℕ :=
  Nat.log 2 ⌊dist y x / τ⌋₊

private lemma dyadicShell_bounds {X : Type*} [PseudoMetricSpace X] {τ : ℝ} (hτ : 1 ≤ τ)
    {x y : X} (hy : y ∉ Metric.ball x τ) :
    (2 : ℝ) ^ dyadicShell τ x y * τ ≤ dist x y ∧
      y ∈ Metric.ball x ((2 : ℝ) ^ (dyadicShell τ x y + 1) * τ) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hdist : τ ≤ dist y x := not_lt.mp (by simpa [Metric.mem_ball] using hy)
  have hdiv_ge : 1 ≤ dist y x / τ := (one_le_div hτ_pos).mpr hdist
  have hn_pos : 1 ≤ ⌊dist y x / τ⌋₊ := Nat.le_floor (by simpa using hdiv_ge)
  have hn0 : ⌊dist y x / τ⌋₊ ≠ 0 := Nat.pos_iff_ne_zero.mp hn_pos
  have hpow_le : 2 ^ dyadicShell τ x y ≤ ⌊dist y x / τ⌋₊ := Nat.pow_log_le_self 2 hn0
  have hlt_pow : ⌊dist y x / τ⌋₊ < 2 ^ (dyadicShell τ x y + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊dist y x / τ⌋₊
  have hlow : (2 : ℝ) ^ dyadicShell τ x y * τ ≤ dist x y := by
    have h1 : (2 : ℝ) ^ dyadicShell τ x y ≤ (⌊dist y x / τ⌋₊ : ℝ) := by exact_mod_cast hpow_le
    have h2 : (⌊dist y x / τ⌋₊ : ℝ) ≤ dist y x / τ :=
      Nat.floor_le (div_nonneg dist_nonneg hτ_pos.le)
    rw [dist_comm]
    exact (le_div_iff₀ hτ_pos).mp (h1.trans h2)
  have hhigh : y ∈ Metric.ball x ((2 : ℝ) ^ (dyadicShell τ x y + 1) * τ) := by
    rw [Metric.mem_ball]
    have h1 : dist y x / τ < (⌊dist y x / τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊dist y x / τ⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (dyadicShell τ x y + 1) := by
      exact_mod_cast hlt_pow
    exact (div_lt_iff₀ hτ_pos).mp (h1.trans_le h2)
  exact ⟨hlow, hhigh⟩

private lemma dyadicShell_finset_sum_le {X : Type*} [PseudoMetricSpace X]
    {C d q s τ : ℝ} (hpoly : IsPolynomialGrowthBound X C d) (hq : 0 < q) (hdqs : d < q * s)
    (hτ : 1 ≤ τ) (x : X) (F : Finset X) :
    ∑ y ∈ F, (Metric.ball x τ)ᶜ.indicator (fun z ↦ polynomialWeight s x z ^ (-q)) y ≤
      C * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - q * s)) * τ ^ (-(q * s - d)) := by
  classical
  have hC : 0 < C := hpoly.C_pos
  have hd : 0 < d := hpoly.d_pos
  have hs0 : 0 < s := pos_of_mul_pos_right (hd.trans hdqs) hq.le
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  let F' : Finset X := F.filter (fun y ↦ y ∉ Metric.ball x τ)
  have hfilt :
      ∑ y ∈ F, (Metric.ball x τ)ᶜ.indicator (fun z ↦ polynomialWeight s x z ^ (-q)) y =
        ∑ y ∈ F', polynomialWeight s x y ^ (-q) := by
    simp only [Set.indicator_apply, Set.mem_compl_iff]
    change ∑ y ∈ F, (if y ∉ Metric.ball x τ then polynomialWeight s x y ^ (-q) else 0) =
      ∑ y ∈ F.filter (fun y ↦ y ∉ Metric.ball x τ), polynomialWeight s x y ^ (-q)
    rw [Finset.sum_filter]
  let K : Finset ℕ := F'.image (dyadicShell τ x)
  have hfib :
      ∑ y ∈ F', polynomialWeight s x y ^ (-q) =
        ∑ k ∈ K, ∑ y ∈ F' with dyadicShell τ x y = k, polynomialWeight s x y ^ (-q) :=
    (Finset.sum_fiberwise_of_maps_to (s := F') (t := K) (g := dyadicShell τ x)
      (fun y hy ↦ Finset.mem_image_of_mem _ hy) (fun y ↦ polynomialWeight s x y ^ (-q))).symm
  have hshell : ∀ k ∈ K,
      ∑ y ∈ F' with dyadicShell τ x y = k, polynomialWeight s x y ^ (-q) ≤
        (C * (2 : ℝ) ^ d * τ ^ (-(q * s - d))) * ((2 : ℝ) ^ (d - q * s)) ^ k := by
    intro k _
    let Fk : Finset X := {y ∈ F' | dyadicShell τ x y = k}
    have hterm : ∀ y ∈ Fk, polynomialWeight s x y ^ (-q) ≤ ((2 : ℝ) ^ k * τ) ^ (-(q * s)) := by
      intro y hy
      obtain ⟨hyF', hyk⟩ := Finset.mem_filter.mp hy
      obtain ⟨hlow, _⟩ := dyadicShell_bounds hτ (Finset.mem_filter.mp hyF').2
      rw [hyk] at hlow
      rw [polynomialWeight_apply, ← Real.rpow_mul (by linarith [dist_nonneg (x := x) (y := y)]),
        show s * -q = -(q * s) by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [mul_pos hq hs0])
    have hsum_card : ∑ y ∈ Fk, polynomialWeight s x y ^ (-q) ≤
        (Fk.card : ℝ) * ((2 : ℝ) ^ k * τ) ^ (-(q * s)) :=
      (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsub : (Fk : Set X) ⊆ Metric.ball x ((2 : ℝ) ^ (k + 1) * τ) := by
      intro y hy
      obtain ⟨hyF', hyk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      simpa [hyk] using (dyadicShell_bounds hτ (Finset.mem_filter.mp hyF').2).2
    have hrad : 1 ≤ (2 : ℝ) ^ (k + 1) * τ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hτ
    have hfin := hpoly.finite_ball x hrad
    have hball := hpoly.ncard_ball_le x hrad
    have hcard : (Fk.card : ℝ) ≤ C * ((2 : ℝ) ^ (k + 1) * τ) ^ d := by
      have hnc : Fk.card ≤ (Metric.ball x ((2 : ℝ) ^ (k + 1) * τ)).ncard := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin
      exact ((Nat.cast_le (α := ℝ)).mpr hnc).trans hball
    have halg : (C * ((2 : ℝ) ^ (k + 1) * τ) ^ d) * ((2 : ℝ) ^ k * τ) ^ (-(q * s)) =
        (C * (2 : ℝ) ^ d * τ ^ (-(q * s - d))) * ((2 : ℝ) ^ (d - q * s)) ^ k := by
      have h1 : ((2 : ℝ) ^ (k + 1) * τ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ ((k : ℝ) * d) * τ ^ d := by
        rw [Real.mul_rpow (by positivity) hτ_pos.le,
          show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ ((k : ℝ) + 1) by rw [← Real.rpow_natCast]; norm_cast,
          ← Real.rpow_mul (by norm_num),
          show ((k : ℝ) + 1) * d = d + (k : ℝ) * d by ring, Real.rpow_add (by norm_num)]
      have h2 : ((2 : ℝ) ^ k * τ) ^ (-(q * s)) =
          (2 : ℝ) ^ ((k : ℝ) * (-(q * s))) * τ ^ (-(q * s)) := by
        rw [Real.mul_rpow (by positivity) hτ_pos.le,
          show (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul (by norm_num)]
      have h3 : ((2 : ℝ) ^ (d - q * s)) ^ k = (2 : ℝ) ^ ((k : ℝ) * (d - q * s)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      have h4 : (2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ ((k : ℝ) * (-(q * s))) =
          (2 : ℝ) ^ ((k : ℝ) * (d - q * s)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h5 : τ ^ d * τ ^ (-(q * s)) = τ ^ (-(q * s - d)) := by
        rw [← Real.rpow_add hτ_pos]; congr 1; ring
      rw [h1, h2, h3]
      calc (C * ((2 : ℝ) ^ d * (2 : ℝ) ^ ((k : ℝ) * d) * τ ^ d)) *
              ((2 : ℝ) ^ ((k : ℝ) * (-(q * s))) * τ ^ (-(q * s)))
          = C * (2 : ℝ) ^ d * (τ ^ d * τ ^ (-(q * s))) *
              ((2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ ((k : ℝ) * (-(q * s)))) := by ring
        _ = (C * (2 : ℝ) ^ d * τ ^ (-(q * s - d))) *
              (2 : ℝ) ^ ((k : ℝ) * (d - q * s)) := by rw [h4, h5]
    have hnonneg : 0 ≤ ((2 : ℝ) ^ k * τ) ^ (-(q * s)) := Real.rpow_nonneg (by positivity) _
    exact hsum_card.trans ((mul_le_mul_of_nonneg_right hcard hnonneg).trans_eq halg)
  let r : ℝ := (2 : ℝ) ^ (d - q * s)
  let A : ℝ := C * (2 : ℝ) ^ d * τ ^ (-(q * s - d))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hdqs)
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_nonneg hτ_pos.le _)
  have hsum_geom : Summable (fun k : ℕ ↦ A * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left A
  have hfin_tsum : ∑ k ∈ K, A * r ^ k ≤ ∑' k : ℕ, A * r ^ k :=
    hsum_geom.sum_le_tsum K fun k _ ↦ mul_nonneg hA0 (pow_nonneg hr0 k)
  have htsum_eq : ∑' k : ℕ, A * r ^ k =
      C * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - q * s)) * τ ^ (-(q * s - d)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; dsimp [A, r]; ring
  rw [hfilt, hfib]
  exact (Finset.sum_le_sum hshell).trans (hfin_tsum.trans_eq htsum_eq)

/-- Summability of `(polynomialWeight s x ·) ^ (-q)` outside `Metric.ball x τ` when $d < q s$. -/
theorem summable_polynomialWeight_rpow_compl_ball {X : Type*} [PseudoMetricSpace X]
    {C d q s : ℝ} (hpoly : IsPolynomialGrowthBound X C d) (hq : 0 < q) (hdqs : d < q * s)
    (x : X) {τ : ℝ} (hτ : 1 ≤ τ) :
    Summable (fun y : X ↦ (Metric.ball x τ)ᶜ.indicator (fun z ↦ polynomialWeight s x z ^ (-q)) y) :=
  summable_of_sum_le
    (fun y ↦ Set.indicator_nonneg (fun z _ ↦ polynomialWeight_rpow_nonneg s (-q) x z) y)
    fun F ↦ dyadicShell_finset_sum_le hpoly hq hdqs hτ x F

/-- Quantitative dyadic annulus tail estimate for `(polynomialWeight s x ·) ^ (-q)` outside
`Metric.ball x τ` ($\tau \ge 1$) when $d < q s$. -/
theorem tsum_polynomialWeight_rpow_compl_ball_le {X : Type*} [PseudoMetricSpace X]
    {C d q s : ℝ} (hpoly : IsPolynomialGrowthBound X C d) (hq : 0 < q) (hdqs : d < q * s)
    (x : X) {τ : ℝ} (hτ : 1 ≤ τ) :
    ∑' y : X, (Metric.ball x τ)ᶜ.indicator (fun z ↦ polynomialWeight s x z ^ (-q)) y ≤
      C * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - q * s)) * τ ^ (-(q * s - d)) :=
  Real.tsum_le_of_sum_le
    (fun y ↦ Set.indicator_nonneg (fun z _ ↦ polynomialWeight_rpow_nonneg s (-q) x z) y)
    fun F ↦ dyadicShell_finset_sum_le hpoly hq hdqs hτ x F

end DyadicAnnulus

/-! ### Uniform Row and Column $\ell^{p'}$ Bounds -/

section UniformRowColBound

/-- Positivity of `polynomialRowColBound` when $C > 0$, $1 \le p$, and $(p')^{-1} d < s$. -/
theorem polynomialRowColBound_pos {C d s : ℝ} {p : ℝ≥0∞} (hC : 0 < C)
    (hp : 1 ≤ p) (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    0 < polynomialRowColBound C d s p := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [polynomialRowColBound_one]; norm_num
  · rw [polynomialRowColBound_of_one_lt C d s hp_lt]
    have hp'_pos : 0 < (ENNReal.conjExponent p).toReal := conjExponent_toReal_pos hp_lt
    have hdps : d < (ENNReal.conjExponent p).toReal * s := by
      rw [ENNReal.toReal_inv] at hs; exact (inv_mul_lt_iff₀ hp'_pos).mp hs
    have hden : 0 < 1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hdps))
    have hinner : 0 < C + C * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s)) := by positivity
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hinner _)

private lemma row_ellpNorm_polynomialWeight_le_half {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) (x : X) :
    ellpNorm (ENNReal.conjExponent p) (fun z ↦ (polynomialWeight s x z)⁻¹) ≤
      ENNReal.ofReal (polynomialRowColBound C d s p / 2) := by
  have hd : 0 < d := hpoly.d_pos
  have hs0 : 0 < s := pos_of_inv_conjExponent_mul_lt hd hs
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [polynomialRowColBound_one, conjExponent_one_eq_top, ellpNorm_infty,
      show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.ofReal_one]
    refine iSup_le fun z ↦ ?_
    have hkw := isKernelWeight_polynomialWeight (X := X) hs0.le
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hkw.inv_pos x z), ENNReal.ofReal_le_one]
    exact hkw.inv_le_one x z
  · rw [polynomialRowColBound_of_one_lt C d s hp_lt, mul_div_cancel_left₀ _ (by norm_num)]
    let p' : ℝ≥0∞ := ENNReal.conjExponent p
    have hp'_pos : 0 < p'.toReal := conjExponent_toReal_pos hp_lt
    have hdps : d < p'.toReal * s := by
      have hs' := hs; rw [ENNReal.toReal_inv] at hs'; exact (inv_mul_lt_iff₀ hp'_pos).mp hs'
    rw [ellpNorm_of_ne_zero_of_ne_top (conjExponent_ne_zero hp)
      (conjExponent_ne_top_of_one_lt hp_lt)]
    let f : X → ℝ := fun z ↦ polynomialWeight s x z ^ (-p'.toReal)
    have hf_nonneg : ∀ z : X, 0 ≤ f z := fun z ↦ polynomialWeight_rpow_nonneg s (-p'.toReal) x z
    have hball_sum :
        Summable ((Metric.ball x 1).indicator f) ∧
          ∑' z : X, (Metric.ball x 1).indicator f z ≤ C := by
      classical
      have hfin := hpoly.finite_ball x le_rfl
      have hnc := hpoly.ncard_ball_le x le_rfl
      have hdom : ∀ z : X,
          (Metric.ball x 1).indicator f z ≤ (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ)) z := by
        intro z; by_cases hz : z ∈ Metric.ball x 1
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            ((isKernelWeight_polynomialWeight hs0.le).one_le x z) (by linarith)
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      have hhas1 : HasSum ((Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ)))
          ((Metric.ball x 1).ncard : ℝ) := by
        have heq : (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ)) =
            fun z ↦ if z ∈ hfin.toFinset then (1 : ℝ) else 0 := by
          ext z; by_cases hz : z ∈ Metric.ball x 1
          · simp [Set.indicator_of_mem hz, hfin.mem_toFinset.mpr hz]
          · simp [Set.indicator_of_notMem hz, hfin.mem_toFinset.not.mpr hz]
        have hsumc : (∑ z ∈ hfin.toFinset, if z ∈ hfin.toFinset then (1 : ℝ) else 0) =
            ((Metric.ball x 1).ncard : ℝ) := by
          have h1 : (∑ z ∈ hfin.toFinset, if z ∈ hfin.toFinset then (1 : ℝ) else 0) =
              ∑ _ ∈ hfin.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun _ hz ↦ ite_eq_left hz
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
        rw [heq, ← hsumc]
        exact hasSum_sum_of_ne_finset_zero fun _ hz ↦ ite_eq_right hz
      have hsumf : Summable ((Metric.ball x 1).indicator f) :=
        Summable.of_nonneg_of_le (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nonneg _) z)
          hdom hhas1.summable
      refine ⟨hsumf, (hsumf.tsum_le_tsum hdom hhas1.summable).trans ?_⟩
      rw [hhas1.tsum_eq]; simpa using hnc
    have hcompl_sum : Summable ((Metric.ball x 1)ᶜ.indicator f) :=
      summable_polynomialWeight_rpow_compl_ball hpoly hp'_pos hdps x le_rfl
    have hcompl_le :
        ∑' z : X, (Metric.ball x 1)ᶜ.indicator f z ≤
          C * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - p'.toReal * s)) :=
      (tsum_polynomialWeight_rpow_compl_ball_le hpoly hp'_pos hdps x le_rfl).trans_eq (by
        rw [Real.one_rpow, mul_one])
    have hf_split : f = (Metric.ball x 1).indicator f + (Metric.ball x 1)ᶜ.indicator f :=
      (Set.indicator_self_add_compl (Metric.ball x 1) f).symm
    have hf_sum : Summable f := hf_split ▸ hball_sum.1.add hcompl_sum
    have htsum_le :
        ∑' z : X, f z ≤ C + C * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - p'.toReal * s)) := by
      have heq : ∑' z : X, f z =
          (∑' z : X, (Metric.ball x 1).indicator f z) +
            (∑' z : X, (Metric.ball x 1)ᶜ.indicator f z) :=
        (congrArg tsum hf_split).trans (hball_sum.1.tsum_add hcompl_sum)
      rw [heq]; exact add_le_add hball_sum.2 hcompl_le
    have henorm :
        (fun z : X ↦ ‖(polynomialWeight s x z)⁻¹‖ₑ ^ p'.toReal) =
          fun z : X ↦ ENNReal.ofReal (f z) := by
      ext z
      have hkw := isKernelWeight_polynomialWeight (X := X) hs0.le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hkw.inv_pos x z),
        ENNReal.ofReal_rpow_of_nonneg (hkw.inv_pos x z).le hp'_pos.le,
        Real.inv_rpow (hkw.nonneg x z), ← Real.rpow_neg (hkw.nonneg x z)]
    rw [henorm, ← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hf_nonneg) (one_div_pos.mpr hp'_pos).le,
      one_div, ← ENNReal.toReal_inv]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (tsum_nonneg hf_nonneg) htsum_le
      ENNReal.toReal_nonneg)

/-- Every row (and column) of $(w_s)^{-1}$ belongs to $\ell^{p'}(X)$ when $d < p' s$. -/
theorem memℓp_polynomialWeight_inv {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) (x : X) :
    Memℓp (fun z ↦ (polynomialWeight s x z)⁻¹) (ENNReal.conjExponent p) := by
  rw [← ellpNorm_lt_top_iff (one_le_conjExponent' hp)]
  exact (row_ellpNorm_polynomialWeight_le_half hpoly hp hs x).trans_lt ENNReal.ofReal_lt_top

/-- Uniform row and column $\ell^{p'}$ bound for `constKernelWeight * (polynomialWeight s)⁻¹`. -/
theorem row_col_ellpNorm_polynomialWeight_le {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    (⨆ x : X, ellpNorm (ENNReal.conjExponent p)
      (fun z ↦ constKernelWeight X x z * (polynomialWeight s x z)⁻¹)) +
      (⨆ y : X, ellpNorm (ENNReal.conjExponent p)
        (fun z ↦ constKernelWeight X z y * (polynomialWeight s z y)⁻¹)) ≤
      ENNReal.ofReal (polynomialRowColBound C d s p) := by
  have hs0 : 0 < s := pos_of_inv_conjExponent_mul_lt hpoly.d_pos hs
  have hpos := polynomialRowColBound_pos hpoly.C_pos hp hs
  have hhalf : 0 ≤ polynomialRowColBound C d s p / 2 := by positivity
  have hrow :
      ⨆ x : X, ellpNorm (ENNReal.conjExponent p)
        (fun z ↦ constKernelWeight X x z * (polynomialWeight s x z)⁻¹) ≤
        ENNReal.ofReal (polynomialRowColBound C d s p / 2) := by
    refine iSup_le fun x ↦ ?_
    simpa [constKernelWeight_apply] using row_ellpNorm_polynomialWeight_le_half hpoly hp hs x
  have hcol :
      ⨆ y : X, ellpNorm (ENNReal.conjExponent p)
        (fun z ↦ constKernelWeight X z y * (polynomialWeight s z y)⁻¹) ≤
        ENNReal.ofReal (polynomialRowColBound C d s p / 2) := by
    refine iSup_le fun y ↦ ?_
    have hsymm : (fun z ↦ constKernelWeight X z y * (polynomialWeight s z y)⁻¹) =
        fun z ↦ (polynomialWeight s y z)⁻¹ := by
      ext z
      rw [constKernelWeight_apply, one_mul, (isKernelWeight_polynomialWeight hs0.le).symm z y]
    rw [hsymm]
    exact row_ellpNorm_polynomialWeight_le_half hpoly hp hs y
  calc _ ≤ ENNReal.ofReal (polynomialRowColBound C d s p / 2) +
          ENNReal.ofReal (polynomialRowColBound C d s p / 2) := add_le_add hrow hcol
    _ = ENNReal.ofReal (polynomialRowColBound C d s p) := by
        rw [← ENNReal.ofReal_add hhalf hhalf, add_halves]

/-- Existential form of the uniform row and column $\ell^{p'}$ bound. -/
theorem exists_row_col_ellpNorm_polynomialWeight_le {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    ∃ D : ℝ, 0 < D ∧
      (⨆ x : X, ellpNorm (ENNReal.conjExponent p)
        (fun z ↦ constKernelWeight X x z * (polynomialWeight s x z)⁻¹)) +
        (⨆ y : X, ellpNorm (ENNReal.conjExponent p)
          (fun z ↦ constKernelWeight X z y * (polynomialWeight s z y)⁻¹)) ≤
        ENNReal.ofReal D :=
  ⟨polynomialRowColBound C d s p, polynomialRowColBound_pos hpoly.C_pos hp hs,
    row_col_ellpNorm_polynomialWeight_le hpoly hp hs⟩

end UniformRowColBound

end Papers.arxiv_2506_18908

end
