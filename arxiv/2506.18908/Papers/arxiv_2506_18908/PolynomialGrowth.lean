module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18908.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial Ball Growth and Minimal Growth Rate

Formalization of polynomial ball growth and the minimal polynomial growth rate
$d(X) = \inf \{d > 0 : \exists C > 0,\, \forall x \in X,\, \forall \tau \ge 1,\,
|B(x, \tau)| \le C \tau^d\}$ from Sections 2–3 of Hao Yu's *"Proof of admissible weights"*
(`arXiv:2506.18908v1`), together with countability, discreteness, isometry invariance,
left-invariant reductions on groups (`ncard_ball_eq_ncard_ball_one`,
`finite_ball_iff_finite_ball_one`), word-metric countability (`countable_withWordDist`), and
explicit growth rate computations for finite spaces, `Multiplicative ℤ`, the discrete integer
Heisenberg group (`HeisenbergWordGroup` and `Group.WithWordDist`), and arbitrary finitely
generated groups of polynomial growth (`Group.HasPolynomialGrowth`).
-/

public section

namespace Papers.arxiv_2506_18908

open Filter Set
open scoped ENNReal NNReal Pointwise Topology Papers.arxiv_2506_18908

/-! ### Polynomial Growth Bounds and Minimal Growth Rate -/

section PolynomialGrowth

/-- Equivalence between `IsPolynomialGrowthBound` and the extended cardinality bound
`((Metric.ball x τ).encard : ℝ≥0∞) ≤ ENNReal.ofReal (C * τ ^ d)`. -/
theorem isPolynomialGrowthBound_iff_encard {X : Type*} [PseudoMetricSpace X] {C d : ℝ} :
    IsPolynomialGrowthBound X C d ↔ 0 < C ∧ 0 < d ∧ ∀ x : X, ∀ τ : ℝ, 1 ≤ τ →
      ((Metric.ball x τ).encard : ℝ≥0∞) ≤ ENNReal.ofReal (C * τ ^ d) := by
  rw [isPolynomialGrowthBound_iff]
  refine ⟨fun ⟨hC, hd, h⟩ ↦ ⟨hC, hd, fun x τ hτ ↦ ?_⟩,
    fun ⟨hC, hd, h⟩ ↦ ⟨hC, hd, fun x τ hτ ↦ ?_⟩⟩
  · obtain ⟨hfin, hcard⟩ := h x τ hτ
    have hnonneg : 0 ≤ C * τ ^ d := mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hτ) d)
    rw [show ((Metric.ball x τ).encard : ℝ≥0∞) = ((Metric.ball x τ).ncard : ℝ≥0∞) by
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe]]
    exact (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _) hnonneg).mpr (by simpa)
  · have hle := h x τ hτ
    have hfin : (Metric.ball x τ).Finite := Set.encard_ne_top_iff.mp fun htop ↦ by
      rw [htop, ENat.toENNReal_top, top_le_iff] at hle; exact ENNReal.ofReal_ne_top hle
    have hnonneg : 0 ≤ C * τ ^ d := mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hτ) d)
    rw [show ((Metric.ball x τ).encard : ℝ≥0∞) = ((Metric.ball x τ).ncard : ℝ≥0∞) by
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe]] at hle
    exact ⟨hfin, by
      simpa using (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _) hnonneg).mp hle⟩

/-- Every polynomial growth exponent is positive, so `0` bounds `polyGrowthExponents X` below. -/
theorem bddBelow_polyGrowthExponents (X : Type*) [PseudoMetricSpace X] :
    BddBelow (polyGrowthExponents X) :=
  ⟨0, fun _ hd ↦ (isPolynomialGrowthBound_iff.mp
    (mem_polyGrowthExponents_iff.mp hd).choose_spec).2.1.le⟩

/-- The minimal polynomial growth rate `polynomialGrowthRate X` is nonnegative. -/
theorem polynomialGrowthRate_nonneg (X : Type*) [PseudoMetricSpace X] :
    0 ≤ polynomialGrowthRate X := by
  rw [polynomialGrowthRate_def]
  exact Real.sInf_nonneg fun _ hd ↦ (isPolynomialGrowthBound_iff.mp
    (mem_polyGrowthExponents_iff.mp hd).choose_spec).2.1.le

/-- Any polynomial growth bound with exponent $d$ upper-bounds `polynomialGrowthRate X`. -/
theorem polynomialGrowthRate_le_of_isPolynomialGrowthBound {X : Type*} [PseudoMetricSpace X]
    {C d : ℝ} (h : IsPolynomialGrowthBound X C d) : polynomialGrowthRate X ≤ d := by
  rw [polynomialGrowthRate_def]
  exact csInf_le (bddBelow_polyGrowthExponents X) (mem_polyGrowthExponents_iff.mpr ⟨C, h⟩)

/-- Upward closure of polynomial growth bounds in the exponent $d$. -/
theorem IsPolynomialGrowthBound.of_le {X : Type*} [PseudoMetricSpace X] {C d d' : ℝ}
    (h : IsPolynomialGrowthBound X C d) (hdd' : d ≤ d') : IsPolynomialGrowthBound X C d' := by
  rw [isPolynomialGrowthBound_iff] at h ⊢
  refine ⟨h.1, h.2.1.trans_le hdd', fun x τ hτ ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := h.2.2 x τ hτ
  exact ⟨hfin, hcard.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hτ hdd') h.1.le)⟩

/-- For any $M > d(X)$ in a space of polynomial growth, there exists a polynomial growth bound
with exponent $d < M$. -/
theorem HasPolynomialGrowth.exists_isPolynomialGrowthBound_lt {X : Type*} [PseudoMetricSpace X]
    (hX : HasPolynomialGrowth X) {M : ℝ} (hM : polynomialGrowthRate X < M) :
    ∃ C d : ℝ, IsPolynomialGrowthBound X C d ∧ d < M := by
  rw [hasPolynomialGrowth_def] at hX; rw [polynomialGrowthRate_def] at hM
  obtain ⟨d, hd, hdM⟩ := (csInf_lt_iff (bddBelow_polyGrowthExponents X) hX).mp hM
  obtain ⟨C, hCd⟩ := mem_polyGrowthExponents_iff.mp hd
  exact ⟨C, d, hCd, hdM⟩

/-- For any $M > d(X)$ in a space of polynomial growth, $M$ itself is an admissible exponent. -/
theorem HasPolynomialGrowth.exists_isPolynomialGrowthBound_of_lt {X : Type*} [PseudoMetricSpace X]
    (hX : HasPolynomialGrowth X) {M : ℝ} (hM : polynomialGrowthRate X < M) :
    ∃ C : ℝ, IsPolynomialGrowthBound X C M := by
  obtain ⟨C, _, hCd, hdM⟩ := hX.exists_isPolynomialGrowthBound_lt hM
  exact ⟨C, hCd.of_le hdM.le⟩

/-- Every pseudometric space with polynomial growth is countable. -/
theorem HasPolynomialGrowth.countable {X : Type*} [PseudoMetricSpace X]
    (hX : HasPolynomialGrowth X) : Countable X := by
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · rw [← Set.countable_univ_iff, Set.univ_eq_empty_iff.mpr hEmpty]; exact Set.countable_empty
  · obtain ⟨x₀⟩ := hne
    obtain ⟨_, _, hbd⟩ := isPolynomialGrowthBound_iff.mp
      (hasPolynomialGrowth_iff.mp hX).choose_spec.choose_spec
    have huniv : (Set.univ : Set X) = ⋃ n : ℕ, Metric.ball x₀ (n + 1 : ℝ) := by
      ext y; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀); exact ⟨n, hn.trans (by linarith)⟩
    rw [← Set.countable_univ_iff, huniv]
    exact Set.countable_iUnion fun n ↦ (hbd x₀ (n + 1 : ℝ) (by linarith)).1.countable

/-- Every metric space with polynomial growth carries the discrete topology. -/
theorem HasPolynomialGrowth.discreteTopology {X : Type*} [MetricSpace X]
    (hX : HasPolynomialGrowth X) : DiscreteTopology X := by
  obtain ⟨C, d, hCd⟩ := hasPolynomialGrowth_iff.mp hX
  obtain ⟨_, _, hbd⟩ := isPolynomialGrowthBound_iff.mp hCd
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hfin : (Metric.ball x 1).Finite := (hbd x 1 le_rfl).1
  have heq : ({x} : Set X) = Metric.ball x 1 \ (Metric.ball x 1 \ {x}) := by
    ext y; simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h ↦ ⟨h ▸ Metric.mem_ball_self zero_lt_one, fun _ ↦ h⟩, fun ⟨hy, h⟩ ↦ h hy⟩
  rw [heq]; exact Metric.isOpen_ball.sdiff hfin.sdiff.isClosed

end PolynomialGrowth

/-! ### Invariance Under Isometry Equivalences -/

section IsometryEquivInvariance

private lemma isometryEquiv_image_ball {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (x : X) (τ : ℝ) : e '' Metric.ball x τ = Metric.ball (e x) τ := by
  ext y; simp only [Set.mem_image, Metric.mem_ball]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨z, hz, rfl⟩; rwa [e.dist_eq]
  · rw [← e.dist_eq, e.apply_symm_apply]; exact hy

private lemma isPolynomialGrowthBound_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {C d : ℝ} (hbd : IsPolynomialGrowthBound X C d) :
    IsPolynomialGrowthBound Y C d := by
  rw [isPolynomialGrowthBound_iff] at hbd ⊢
  obtain ⟨hC, hd, hbd⟩ := hbd
  refine ⟨hC, hd, fun y τ hτ ↦ ?_⟩
  have himg := isometryEquiv_image_ball e (e.symm y) τ
  rw [e.apply_symm_apply] at himg
  obtain ⟨hfin, hnc⟩ := hbd (e.symm y) τ hτ
  rw [← himg]
  exact ⟨hfin.image e, by rwa [Set.ncard_image_of_injective _ e.injective]⟩

/-- Polynomial growth bounds are invariant under isometry equivalences. -/
theorem IsometryEquiv.isPolynomialGrowthBound_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {C d : ℝ} :
    IsPolynomialGrowthBound X C d ↔ IsPolynomialGrowthBound Y C d :=
  ⟨isPolynomialGrowthBound_of_isometryEquiv e, isPolynomialGrowthBound_of_isometryEquiv e.symm⟩

/-- `polyGrowthExponents` is invariant under isometry equivalences. -/
theorem IsometryEquiv.polyGrowthExponents_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    polyGrowthExponents X = polyGrowthExponents Y := by
  ext d; simp only [mem_polyGrowthExponents_iff, IsometryEquiv.isPolynomialGrowthBound_iff e]

/-- Polynomial growth is preserved under isometry equivalences. -/
theorem IsometryEquiv.hasPolynomialGrowth {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (hX : HasPolynomialGrowth X) :
    HasPolynomialGrowth Y := by
  rw [hasPolynomialGrowth_def, ← IsometryEquiv.polyGrowthExponents_eq e, ← hasPolynomialGrowth_def]
  exact hX

/-- Minimal polynomial growth rate is invariant under isometry equivalences. -/
theorem IsometryEquiv.polynomialGrowthRate_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    polynomialGrowthRate X = polynomialGrowthRate Y := by
  simp only [polynomialGrowthRate_def, IsometryEquiv.polyGrowthExponents_eq e]

end IsometryEquivInvariance

/-! ### Left-Invariant Reduction on Groups -/

section LeftInvariantBalls
variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsIsometricSMul G G]

private lemma image_mul_ball_one (x : G) (τ : ℝ) :
    (fun y : G ↦ x * y) '' Metric.ball (1 : G) τ = Metric.ball x τ := by
  calc (fun y : G ↦ x * y) '' Metric.ball (1 : G) τ
      = x • Metric.ball (1 : G) τ := rfl
    _ = Metric.ball x τ := by rw [Metric.smul_ball x 1 τ, smul_eq_mul, mul_one]

/-- In a group with a left-invariant pseudometric, `Metric.ball x τ` and `Metric.ball 1 τ` have
equal cardinality. -/
theorem ncard_ball_eq_ncard_ball_one (x : G) (τ : ℝ) :
    (Metric.ball x τ).ncard = (Metric.ball (1 : G) τ).ncard := by
  rw [← image_mul_ball_one x τ]; exact Set.ncard_image_of_injective _ (mul_right_injective x)

/-- In a group with a left-invariant pseudometric, finiteness of `Metric.ball x τ` reduces to
`Metric.ball 1 τ`. -/
theorem finite_ball_iff_finite_ball_one (x : G) (τ : ℝ) :
    (Metric.ball x τ).Finite ↔ (Metric.ball (1 : G) τ).Finite := by
  rw [← image_mul_ball_one x τ]; exact Set.finite_image_iff (mul_right_injective x).injOn

/-- Left-invariant polynomial growth reduction to identity-centered balls `Metric.ball 1 τ`. -/
theorem isPolynomialGrowthBound_iff_ball_one {C d : ℝ} :
    IsPolynomialGrowthBound G C d ↔ 0 < C ∧ 0 < d ∧ ∀ τ : ℝ, 1 ≤ τ →
      (Metric.ball (1 : G) τ).Finite ∧ ((Metric.ball (1 : G) τ).ncard : ℝ) ≤ C * τ ^ d := by
  rw [isPolynomialGrowthBound_iff]
  exact ⟨fun ⟨hC, hd, h⟩ ↦ ⟨hC, hd, fun τ hτ ↦ h 1 τ hτ⟩, fun ⟨hC, hd, h⟩ ↦ ⟨hC, hd,
    fun x τ hτ ↦ ⟨(finite_ball_iff_finite_ball_one x τ).mpr (h τ hτ).1,
      by rw [ncard_ball_eq_ncard_ball_one x τ]; exact (h τ hτ).2⟩⟩⟩

end LeftInvariantBalls

/-! ### Finite Spaces and `Multiplicative ℤ` -/

private lemma isPolynomialGrowthBound_of_finite (X : Type*) [PseudoMetricSpace X] [Finite X]
    {ε : ℝ} (hε : 0 < ε) : IsPolynomialGrowthBound X (max (Nat.card X : ℝ) 1) ε := by
  rw [isPolynomialGrowthBound_iff]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _), hε, fun x τ hτ ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hcard : ((Metric.ball x τ).ncard : ℝ) ≤ (Nat.card X : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)).trans_eq
      (Set.ncard_univ X)
  have hpow : max (Nat.card X : ℝ) 1 ≤ max (Nat.card X : ℝ) 1 * τ ^ ε := by
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hτ hε.le)
      (zero_le_one.trans (le_max_right (Nat.card X : ℝ) 1))
  exact (hcard.trans (le_max_left _ _)).trans hpow

/-- Every finite pseudometric space has polynomial growth. -/
theorem hasPolynomialGrowth_of_finite (X : Type*) [PseudoMetricSpace X] [Finite X] :
    HasPolynomialGrowth X :=
  hasPolynomialGrowth_iff.mpr ⟨_, 1, isPolynomialGrowthBound_of_finite X zero_lt_one⟩

/-- Every finite pseudometric space has minimal polynomial growth rate `0`. -/
theorem polynomialGrowthRate_of_finite (X : Type*) [PseudoMetricSpace X] [Finite X] :
    polynomialGrowthRate X = 0 := by
  refine le_antisymm ?_ (polynomialGrowthRate_nonneg X)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact polynomialGrowthRate_le_of_isPolynomialGrowthBound (isPolynomialGrowthBound_of_finite X hε)

private lemma isPolynomialGrowthBound_multiplicative_int_three_one :
    IsPolynomialGrowthBound (Multiplicative ℤ) 3 1 := by
  rw [isPolynomialGrowthBound_iff_ball_one]
  refine ⟨by norm_num, zero_lt_one, fun τ hτ ↦ ?_⟩
  let box : Finset ℤ := Finset.Icc (-⌊τ⌋) ⌊τ⌋
  have hsub : Metric.ball (1 : Multiplicative ℤ) τ ⊆ Multiplicative.ofAdd '' (box : Set ℤ) := by
    intro x hx; rw [Metric.mem_ball, ← dist_toAdd] at hx
    obtain ⟨h1, h2⟩ := abs_lt.mp (by simpa [Int.dist_eq] using hx : |(x.toAdd : ℝ)| < τ)
    exact ⟨x.toAdd, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨neg_le.mp (Int.le_floor.mpr (by exact_mod_cast (neg_lt.mp h1).le)),
        Int.le_floor.mpr h2.le⟩), rfl⟩
  refine ⟨(box.finite_toSet.image _).subset hsub, ?_⟩
  have hnc : ((Metric.ball (1 : Multiplicative ℤ) τ).ncard : ℝ) ≤ (box.card : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub (box.finite_toSet.image _)).trans_eq (by
      rw [Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, Set.ncard_coe_finset])
  have hfl_pos : (0 : ℤ) ≤ ⌊τ⌋ := Int.floor_nonneg.mpr (zero_le_one.trans hτ)
  have hcast : (box.card : ℝ) = (2 * ⌊τ⌋ + 1 : ℤ) := by
    rw [show box.card = (2 * ⌊τ⌋ + 1).toNat by simp only [box, Int.card_Icc]; omega]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast] at hnc; push_cast at hnc
  rw [Real.rpow_one]; linarith [Int.floor_le τ]

/-- The additive group of integers `Multiplicative ℤ` has polynomial growth. -/
theorem hasPolynomialGrowth_multiplicative_int : HasPolynomialGrowth (Multiplicative ℤ) :=
  hasPolynomialGrowth_iff.mpr ⟨3, 1, isPolynomialGrowthBound_multiplicative_int_three_one⟩

private lemma absurd_of_ball_lower_bound {X : Type*} [PseudoMetricSpace X] (x₀ : X)
    {c d₀ d C : ℝ} (hc : 1 ≤ c) (hd : d < d₀) (hC : 0 < C)
    (hbd : ∀ τ : ℝ, 1 ≤ τ → (Metric.ball x₀ τ).Finite ∧ ((Metric.ball x₀ τ).ncard : ℝ) ≤ C * τ ^ d)
    (hlow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ d₀ ≤ ((Metric.ball x₀ (c * n)).ncard : ℝ)) : False := by
  let K : ℝ := C * c ^ d
  obtain ⟨N, hN⟩ :=
    Filter.tendsto_atTop_atTop.mp (_root_.tendsto_rpow_atTop (sub_pos.mpr hd)) (K + 1)
  let n : ℕ := Nat.ceil (max N 1)
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_right N 1).trans (Nat.le_ceil _)
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN : N ≤ (n : ℝ) := (le_max_left N 1).trans (Nat.le_ceil _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrpow_bd : (c * (n : ℝ)) ^ d ≤ c ^ d * (n : ℝ) ^ d :=
    (Real.mul_rpow (zero_le_one.trans hc) hn_pos.le).le
  have hle_K : (n : ℝ) ^ d₀ ≤ K * (n : ℝ) ^ d :=
    (hlow n hn1).trans ((hbd (c * n) (by nlinarith)).2.trans (by
      dsimp [K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_bd hC.le))
  have hsplit : (n : ℝ) ^ (d₀ - d) * (n : ℝ) ^ d = (n : ℝ) ^ d₀ := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel]
  have hdiv : (n : ℝ) ^ (d₀ - d) ≤ K := by
    have := Real.rpow_pos_of_pos hn_pos d; nlinarith
  linarith [hN (n : ℝ) hnN]

/-- The minimal polynomial growth rate of `Multiplicative ℤ` equals `1`. -/
theorem polynomialGrowthRate_multiplicative_int : polynomialGrowthRate (Multiplicative ℤ) = 1 := by
  refine le_antisymm (polynomialGrowthRate_le_of_isPolynomialGrowthBound
    isPolynomialGrowthBound_multiplicative_int_three_one) ?_
  rw [polynomialGrowthRate_def]
  refine le_csInf
    (hasPolynomialGrowth_def (Multiplicative ℤ) ▸ hasPolynomialGrowth_multiplicative_int)
    fun d hd ↦ ?_
  obtain ⟨C, hCd⟩ := mem_polyGrowthExponents_iff.mp hd
  obtain ⟨hC, _, hbd⟩ := isPolynomialGrowthBound_iff.mp hCd
  by_contra! hd1
  refine absurd_of_ball_lower_bound (1 : Multiplicative ℤ) (c := 2) (d₀ := 1)
    (by norm_num) hd1 hC (fun τ hτ ↦ hbd 1 τ hτ) fun n hn ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let S : Finset (Multiplicative ℤ) := (Finset.Icc (-(n : ℤ)) n).image Multiplicative.ofAdd
  have hSsub : (S : Set (Multiplicative ℤ)) ⊆ Metric.ball (1 : Multiplicative ℤ) (2 * n) := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [Metric.mem_ball, ← dist_toAdd]; change dist (k : ℤ) (0 : ℤ) < 2 * (n : ℝ)
    rw [Int.dist_eq, Int.cast_zero, sub_zero]
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hkle : |(k : ℝ)| ≤ (n : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
    linarith
  have hScard : S.card = 2 * n + 1 := by
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Icc]; omega
  have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ ((Metric.ball (1 : Multiplicative ℤ) (2 * n)).ncard : ℝ) := by
    exact_mod_cast (hScard ▸ Set.ncard_coe_finset S ▸
      Set.ncard_le_ncard hSsub (hbd 1 (2 * n : ℝ) (by linarith)).1)
  push_cast at hle; rw [Real.rpow_one]; linarith

/-! ### Word-Metric Groups (`Group.WithWordDist`) and the Integer Heisenberg Group -/

section WithWordDistGrowth

private def leftMulEquivWithWordDist {G : Type*} [Group G] (A : Set G)
    [Fact (Subgroup.closure A = ⊤)] (g : G) :
    Group.WithWordDist A ≃ᵢ Group.WithWordDist A where
  toFun x := .ofGroup (g * x.toGroup)
  invFun x := .ofGroup (g⁻¹ * x.toGroup)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by simp [Group.dist_withWordDist]

private lemma image_leftMul_ball_one_withWordDist {G : Type*} [Group G] (A : Set G)
    [Fact (Subgroup.closure A = ⊤)] (x : Group.WithWordDist A) (τ : ℝ) :
    leftMulEquivWithWordDist A x.toGroup ''
      Metric.ball (Group.WithWordDist.ofGroup (A := A) 1) τ = Metric.ball x τ := by
  have heq := isometryEquiv_image_ball (leftMulEquivWithWordDist A x.toGroup)
    (Group.WithWordDist.ofGroup (A := A) 1) τ
  rwa [show leftMulEquivWithWordDist A x.toGroup (.ofGroup 1) = x by
    ext; simp [leftMulEquivWithWordDist]] at heq

/-- In `Group.WithWordDist A`, every metric ball `Metric.ball x τ` has the same cardinality as
`Metric.ball (.ofGroup 1) τ`. -/
theorem ncard_ball_withWordDist_eq {G : Type*} [Group G] (A : Set G)
    [Fact (Subgroup.closure A = ⊤)] (x : Group.WithWordDist A) (τ : ℝ) :
    (Metric.ball x τ).ncard =
      (Metric.ball (Group.WithWordDist.ofGroup (A := A) 1) τ).ncard := by
  rw [← image_leftMul_ball_one_withWordDist A x τ]
  exact Set.ncard_image_of_injective _ (leftMulEquivWithWordDist A x.toGroup).injective

/-- In `Group.WithWordDist A`, finiteness of `Metric.ball x τ` reduces to
`Metric.ball (.ofGroup 1) τ`. -/
theorem finite_ball_withWordDist_iff {G : Type*} [Group G] (A : Set G)
    [Fact (Subgroup.closure A = ⊤)] (x : Group.WithWordDist A) (τ : ℝ) :
    (Metric.ball x τ).Finite ↔
      (Metric.ball (Group.WithWordDist.ofGroup (A := A) 1) τ).Finite := by
  rw [← image_leftMul_ball_one_withWordDist A x τ]
  exact Set.finite_image_iff (leftMulEquivWithWordDist A x.toGroup).injective.injOn

/-- Left-invariant reduction of `IsPolynomialGrowthBound` on `Group.WithWordDist A` to
identity-centered balls `Metric.ball (.ofGroup 1) τ`. -/
theorem isPolynomialGrowthBound_withWordDist_iff {G : Type*} [Group G] (A : Set G)
    [Fact (Subgroup.closure A = ⊤)] {C d : ℝ} :
    IsPolynomialGrowthBound (Group.WithWordDist A) C d ↔ 0 < C ∧ 0 < d ∧ ∀ τ : ℝ, 1 ≤ τ →
      (Metric.ball (Group.WithWordDist.ofGroup (A := A) 1) τ).Finite ∧
        ((Metric.ball (Group.WithWordDist.ofGroup (A := A) 1) τ).ncard : ℝ) ≤ C * τ ^ d := by
  rw [isPolynomialGrowthBound_iff]
  refine ⟨fun ⟨hC, hd, h⟩ ↦ ⟨hC, hd, fun τ hτ ↦ h (.ofGroup 1) τ hτ⟩,
    fun ⟨hC, hd, h⟩ ↦ ⟨hC, hd, fun x τ hτ ↦ ⟨(finite_ball_withWordDist_iff A x τ).mpr (h τ hτ).1,
      by rw [ncard_ball_withWordDist_eq A x τ]; exact (h τ hτ).2⟩⟩⟩

/-- Every word-metric space `Group.WithWordDist A` inherits countability from `G`. -/
theorem countable_withWordDist {G : Type*} [Countable G] (A : Set G) :
    Countable (Group.WithWordDist A) :=
  Function.Injective.countable (f := Group.WithWordDist.toGroup) fun _ _ h ↦
    Group.WithWordDist.ext h

/-- For a finite generating set `S : Finset G`, the ball of radius `τ ≥ 1` around `.ofGroup 1` in
`Group.WithWordDist (S : Set G)` is finite and has cardinality `Group.wordGrowth S (⌈τ⌉₊ - 1)`. -/
theorem ncard_ball_one_withWordDist_eq_wordGrowth {G : Type*} [Group G] (S : Finset G)
    [hS : Fact (Subgroup.closure (S : Set G) = ⊤)] (τ : ℝ) (hτ : 1 ≤ τ) :
    (Metric.ball (Group.WithWordDist.ofGroup (A := (S : Set G)) 1) τ).Finite ∧
      (Metric.ball (Group.WithWordDist.ofGroup (A := (S : Set G)) 1) τ).ncard =
        Group.wordGrowth S (⌈τ⌉₊ - 1) := by
  classical
  have hceil : 1 ≤ ⌈τ⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hτ)
  have heq : Metric.ball (Group.WithWordDist.ofGroup (A := (S : Set G)) 1) τ =
      Group.WithWordDist.ofGroup '' (Group.wordBall S (⌈τ⌉₊ - 1) : Set G) := by
    ext x
    simp only [Metric.mem_ball, Group.dist_withWordDist, Group.wordDist_def, mul_one,
      Group.wordLength_inv, Set.mem_image, Finset.mem_coe, Group.mem_wordBall_iff]
    refine ⟨fun hx ↦ ⟨x.toGroup, ⟨hS.out ▸ Subgroup.mem_top _, by
      have hlt : Group.wordLength (S : Set G) x.toGroup < ⌈τ⌉₊ := Nat.lt_ceil.mpr hx
      omega⟩, rfl⟩, ?_⟩
    rintro ⟨g, ⟨_, hg⟩, rfl⟩
    rw [Group.WithWordDist.toGroup_ofGroup]; exact Nat.lt_ceil.mp (by omega)
  rw [heq]
  refine ⟨(Group.wordBall S (⌈τ⌉₊ - 1)).finite_toSet.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Group.WithWordDist.toGroup h),
    Set.ncard_coe_finset, Group.card_wordBall]

private lemma isPolynomialGrowthBound_wordGrowth_of_pow {G : Type*} [Group G] (S : Finset G)
    [Fact (Subgroup.closure (S : Set G) = ⊤)] {C d : ℕ} (hC : 1 ≤ C) (hd : 1 ≤ d)
    (hbd : ∀ n : ℕ, 1 ≤ n → Group.wordGrowth S n ≤ C * n ^ d) :
    IsPolynomialGrowthBound (Group.WithWordDist (S : Set G)) C d := by
  rw [isPolynomialGrowthBound_withWordDist_iff]
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hC)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hd)
  refine ⟨hC_pos, hd_pos, fun τ hτ ↦ ?_⟩
  obtain ⟨hfin, hnc⟩ := ncard_ball_one_withWordDist_eq_wordGrowth S τ hτ
  refine ⟨hfin, ?_⟩; rw [hnc]
  have hm_lt : ((⌈τ⌉₊ - 1 : ℕ) : ℝ) < τ :=
    Nat.lt_ceil.mp (by have := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hτ); omega)
  rcases Nat.eq_zero_or_pos (⌈τ⌉₊ - 1) with hm0 | hm_pos
  · rw [hm0, Group.wordGrowth_zero, Nat.cast_one]
    have hC_ge : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC
    have hrpow_ge : (1 : ℝ) ≤ τ ^ (d : ℝ) := Real.one_le_rpow hτ hd_pos.le
    nlinarith
  · have hreal : (Group.wordGrowth S (⌈τ⌉₊ - 1) : ℝ) ≤
        (C : ℝ) * ((⌈τ⌉₊ - 1 : ℕ) : ℝ) ^ (d : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hbd (⌈τ⌉₊ - 1) hm_pos
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_lt.le hd_pos.le) hC_pos.le)

/-- `TauCeti.HeisenbergGroup ℤ` is non-abelian. -/
theorem heisenbergGroup_int_nonabelian :
    ∃ g h : TauCeti.HeisenbergGroup ℤ, g * h ≠ h * g := by
  refine ⟨TauCeti.HeisenbergGroup.stdGenX, TauCeti.HeisenbergGroup.stdGenY, fun hcomm ↦ ?_⟩
  have hz := congrArg TauCeti.HeisenbergGroup.z hcomm
  simp [TauCeti.HeisenbergGroup.stdGenX_def, TauCeti.HeisenbergGroup.stdGenY_def] at hz

/-- `HeisenbergWordGroup` has underlying non-abelian multiplication in
`TauCeti.HeisenbergGroup ℤ`. -/
theorem heisenbergWordGroup_nonabelian :
    ∃ g h : HeisenbergWordGroup, g.toGroup * h.toGroup ≠ h.toGroup * g.toGroup := by
  obtain ⟨g, h, hne⟩ := heisenbergGroup_int_nonabelian
  exact ⟨.ofGroup g, .ofGroup h, hne⟩

private lemma isPolynomialGrowthBound_heisenberg_27_4 :
    IsPolynomialGrowthBound HeisenbergWordGroup 27 4 := by
  simpa using isPolynomialGrowthBound_wordGrowth_of_pow TauCeti.HeisenbergGroup.stdGenFinset
    (C := 27) (d := 4) (by norm_num) (by norm_num) fun m _ ↦ by
      have hwg := TauCeti.HeisenbergGroup.wordGrowth_stdGenFinset_le m
      have h1 : (2 * m + 1) ^ 2 ≤ 9 * m ^ 2 := by nlinarith
      have h2 : 2 * m ^ 2 + 1 ≤ 3 * m ^ 2 := by nlinarith
      exact hwg.trans ((Nat.mul_le_mul h1 h2).trans_eq (by ring))

/-- `HeisenbergWordGroup` has polynomial growth. -/
theorem hasPolynomialGrowth_heisenbergWordGroup : HasPolynomialGrowth HeisenbergWordGroup :=
  hasPolynomialGrowth_iff.mpr ⟨27, 4, isPolynomialGrowthBound_heisenberg_27_4⟩

/-- `HeisenbergWordGroup` is countable. -/
theorem countable_heisenbergWordGroup : Countable HeisenbergWordGroup :=
  hasPolynomialGrowth_heisenbergWordGroup.countable

/-- `HeisenbergWordGroup` carries the discrete topology. -/
theorem discreteTopology_heisenbergWordGroup : DiscreteTopology HeisenbergWordGroup :=
  hasPolynomialGrowth_heisenbergWordGroup.discreteTopology

/-- The minimal polynomial growth rate of the non-abelian integer Heisenberg group
`HeisenbergWordGroup` equals `4`. -/
theorem polynomialGrowthRate_heisenbergWordGroup :
    polynomialGrowthRate HeisenbergWordGroup = 4 := by
  refine le_antisymm (polynomialGrowthRate_le_of_isPolynomialGrowthBound
    isPolynomialGrowthBound_heisenberg_27_4) ?_
  rw [polynomialGrowthRate_def]
  refine le_csInf
    (hasPolynomialGrowth_def HeisenbergWordGroup ▸ hasPolynomialGrowth_heisenbergWordGroup)
    fun d hd ↦ ?_
  obtain ⟨C, hCd⟩ := mem_polyGrowthExponents_iff.mp hd
  obtain ⟨hC, _, hbd⟩ := isPolynomialGrowthBound_iff.mp hCd
  by_contra! hd4
  refine absurd_of_ball_lower_bound (Group.WithWordDist.ofGroup 1 : HeisenbergWordGroup)
    (c := 9) (d₀ := 4) (by norm_num) hd4 hC
    (fun τ hτ ↦ hbd (.ofGroup 1) τ hτ) fun n hn ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hτ : 1 ≤ (9 * n : ℝ) := by linarith
  have h8n_lt : 8 * n ≤ ⌈(9 * n : ℝ)⌉₊ - 1 := by
    have hlt : 8 * n < ⌈(9 * n : ℝ)⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    omega
  have hn4_le : n ^ 4 ≤ Group.wordGrowth TauCeti.HeisenbergGroup.stdGenFinset
      (⌈(9 * n : ℝ)⌉₊ - 1) :=
    ((by nlinarith : n ^ 4 ≤ (n + 1) ^ 2 * (n ^ 2 + 1)).trans
      (TauCeti.HeisenbergGroup.le_wordGrowth_stdGenFinset_eight_mul hn)).trans
      (Group.wordGrowth_mono h8n_lt)
  rw [(ncard_ball_one_withWordDist_eq_wordGrowth
    TauCeti.HeisenbergGroup.stdGenFinset (9 * n) hτ).2, Real.rpow_ofNat]
  exact_mod_cast hn4_le

/-- Any finitely generated group with `Group.HasPolynomialGrowth G` satisfies `HasPolynomialGrowth`
when equipped with the word metric `Group.WithWordDist (S : Set G)` for any finite generating
set `S`. -/
theorem hasPolynomialGrowth_withWordDist_of_hasPolynomialGrowth {G : Type*} [Group G]
    [Group.HasPolynomialGrowth G] (S : Finset G) [Fact (Subgroup.closure (S : Set G) = ⊤)] :
    HasPolynomialGrowth (Group.WithWordDist (S : Set G)) := by
  obtain ⟨d, hd⟩ := (Group.hasPolynomialGrowth_iff.mp ‹Group.HasPolynomialGrowth G›).2 S Fact.out
  obtain ⟨C, hC1, hCbd⟩ := Group.growthLe_pow_iff_exists_const_mul.mp hd
  exact hasPolynomialGrowth_iff.mpr ⟨(C : ℝ), ((max d 1 : ℕ) : ℝ),
    isPolynomialGrowthBound_wordGrowth_of_pow S hC1 (le_max_right d 1) fun m hm ↦
      (hCbd m hm).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hm (le_max_left d 1)))⟩

end WithWordDistGrowth

end Papers.arxiv_2506_18908

end
