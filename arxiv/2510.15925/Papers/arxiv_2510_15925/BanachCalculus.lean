module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Normed Algebras, Banach Modules, and Calculus (Chapter 4, Sections 4.1-4.2)

Formalization of Chapter 4, Sections 4.1-4.2 of Aleks Kleyn, *Continuous Group of Transformations*
(`arXiv:2510.15925v1`): normed rings, normed modules, normed and Banach algebras, norm
equivalence, the repaired unit-multiplication norm rescaling theorem (`0 < ‖mul‖`), spaces of
bounded linear and multilinear maps, and Fréchet differentiation over Banach algebras including
Gateaux-type directional characterization, the chain rule, evaluation of multilinear-valued
derivatives, bilinear maps, and non-commutative tensor/sandwich differentiation.

## Formalization notes

* In Section 4.1 (Theorem `there exists equivalent norm |*|=1`), the source asserts that if
  `‖*‖₁ ≠ 1` then `‖x‖₂ = ‖*‖₁ ‖x‖₁` is an equivalent norm with `‖*‖₂ = 1`. This fails when the
  bilinear multiplication is zero (`‖*‖₁ = 0`), since `‖x‖₂` vanishes identically; the repaired
  statement (`rescaledNorm_eq_zero_iff`, `rescaledNorm_mul_opNorm_eq_one`) requires `0 < ‖mul‖`,
  which holds automatically for any nontrivial unital normed algebra
  (`normedAlgebra_mul_opNorm_pos`).
* In Section 4.1 (`set of A -> B is D module`), the operator sup-norm is finite and makes the
  mapping space a Banach module on the space of continuous (bounded) linear maps `A →L[𝕜] B`
  rather than all set maps `B^A`.
* In Section 4.2 (`derivative, representation in algebra`), pointwise directional convergence
  along lines `t ↦ x + t • a` is implied by Fréchet differentiability
  (`tendsto_directional_of_hasFDerivAt`), and full equivalence
  (`hasFDerivAt_iff_uniform_directional`) holds when directional convergence is uniform on the
  unit ball `{a | ‖a‖ ≤ 1}`.

## Main declarations

* Section 4.1: `normedRing_axioms`, `normedAlgebra_axioms`, `seqTendsto_iff_eps`,
  `seqTendsto_iff_ball_gt`, `cauchySeq_iff_eps`, `cauchySeq_iff_ball_gt`,
  `continuousAt_iff_eps_delta`, `banach_iff_cauchySeq_tendsto`, `EquivalentNorms`,
  `equivalentNorms_equivalence`, `equivalentNorms_of_bounds`, `bounds_of_equivalentNorms`,
  `bounds_of_equivalentNorms_norm`, `rescaledNorm`, `rescaledNorm_nonneg`,
  `rescaledNorm_eq_zero_iff`, `rescaledNorm_zero_eq_zero`, `rescaledNorm_add_le`,
  `rescaledNorm_smul`, `equivalentNorms_rescaledNorm`, `rescaledNorm_mul_le`,
  `rescaledNorm_mul_opNorm_eq_one`, `exists_equivalent_unit_mul_norm`,
  `normedAlgebra_mul_opNorm_pos`, `clm_opNorm_char`, `clm_sSup_unitClosedBall_eq_norm`,
  `clm_cauchySeq_tendsto`, `multilinear_opNorm_char`, `tendsto_eval_zero_of_tendsto_norm`,
  `tendsto_seq_eval_zero_of_tendsto_norm`.
* Section 4.2: `hasFDerivAt_iff_littleO`, `hasFDerivAt_unique_and_continuousAt`,
  `tendsto_directional_of_hasFDerivAt`, `hasFDerivAt_iff_uniform_directional`,
  `chain_rule_hasFDerivAt`, `chain_rule_fderiv`, `hasFDerivAt_multilinear_apply`,
  `fderiv_multilinear_apply`, `hasFDerivAt_clm_apply`, `fderiv_clm_apply`,
  `hasFDerivAt_bilinear_comp`, `fderiv_bilinear_comp_apply`, `hasFDerivAt_alg_mul`,
  `fderiv_alg_mul_apply`, `sandwichOpCLM`, `sandwichOpCLM_apply`, `norm_sandwichOpCLM_apply_le`,
  `hasFDerivAt_sandwichOpCLM`, `fderiv_sandwichOpCLM_apply`, `hasFDerivAt_leftRightMul`,
  `hasFDerivAt_sq_noncomm`, `fderiv_sq_noncomm_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Filter Metric Set ContinuousLinearMap
open scoped Topology NNReal

universe u v w

/-! ### Section 4.1: Normed Algebras, Banach Modules, and Equivalent Norms -/

/-- The four axioms of a multiplicative norm on a ring (`|a| ≥ 0`, `|a| = 0 ↔ a = 0`,
`|ab| = |a| |b|`, `|a + b| ≤ |a| + |b|`). -/
theorem normedRing_axioms {D : Type u} [NormedRing D] [NormMulClass D] :
    (∀ a : D, 0 ≤ ‖a‖) ∧ (∀ a : D, ‖a‖ = 0 ↔ a = 0) ∧
    (∀ a b : D, ‖a * b‖ = ‖a‖ * ‖b‖) ∧ (∀ a b : D, ‖a + b‖ ≤ ‖a‖ + ‖b‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero, norm_mul, norm_add_le⟩

/-- Axioms of a normed `D`-algebra (`|a| ≥ 0`, `|a| = 0 ↔ a = 0`, `|a + b| ≤ |a| + |b|`,
`|c • a| = |c| |a|`, and submultiplicativity `|a * b| ≤ |a| |b|`). -/
theorem normedAlgebra_axioms {D : Type u} {A : Type v}
    [NormedField D] [NormedRing A] [NormedAlgebra D A] :
    (∀ a : A, 0 ≤ ‖a‖) ∧ (∀ a : A, ‖a‖ = 0 ↔ a = 0) ∧
    (∀ a b : A, ‖a + b‖ ≤ ‖a‖ + ‖b‖) ∧
    (∀ (c : D) (a : A), ‖c • a‖ = ‖c‖ * ‖a‖) ∧ (∀ a b : A, ‖a * b‖ ≤ ‖a‖ * ‖b‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero, norm_add_le, norm_smul, norm_mul_le⟩

/-- ε-`N` characterization of sequence convergence in a seminormed `D`-module. -/
theorem seqTendsto_iff_eps {M : Type u} [SeminormedAddCommGroup M] {a : ℕ → M} {l : M} :
    Tendsto a atTop (𝓝 l) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖a n - l‖ < ε := by
  simp only [Metric.tendsto_atTop, dist_eq_norm, gt_iff_lt, ge_iff_le]

/-- Open-ball characterization of sequence convergence (`n > n₀` formulation). -/
theorem seqTendsto_iff_ball_gt {M : Type u} [SeminormedAddCommGroup M] {a : ℕ → M} {l : M} :
    Tendsto a atTop (𝓝 l) ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ n > n₀, a n ∈ Metric.ball l ε := by
  rw [seqTendsto_iff_eps]
  exact ⟨fun h ε hε => let ⟨N, hN⟩ := h ε hε; ⟨N, fun n hn => by
      simpa [Metric.mem_ball, dist_eq_norm] using hN n hn.le⟩,
    fun h ε hε => let ⟨n₀, hn₀⟩ := h ε hε; ⟨n₀ + 1, fun n hn => by
      simpa [Metric.mem_ball, dist_eq_norm] using hn₀ n (Nat.lt_of_succ_le hn)⟩⟩

/-- ε-`N` characterization of Cauchy (fundamental) sequences in a seminormed `D`-module. -/
theorem cauchySeq_iff_eps {M : Type u} [SeminormedAddCommGroup M] {a : ℕ → M} :
    CauchySeq a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ‖a p - a q‖ < ε := by
  simp only [Metric.cauchySeq_iff, dist_eq_norm, gt_iff_lt, ge_iff_le]

/-- Open-ball characterization of Cauchy (fundamental) sequences (`p, q > n₀` formulation). -/
theorem cauchySeq_iff_ball_gt {M : Type u} [SeminormedAddCommGroup M] {a : ℕ → M} :
    CauchySeq a ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ p > n₀, ∀ q > n₀, a q ∈ Metric.ball (a p) ε := by
  rw [cauchySeq_iff_eps]
  exact ⟨fun h ε hε => let ⟨N, hN⟩ := h ε hε; ⟨N, fun p hp q hq => by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hN p hp.le q hq.le⟩,
    fun h ε hε => let ⟨n₀, hn₀⟩ := h ε hε; ⟨n₀ + 1, fun p hp q hq => by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using
        hn₀ p (Nat.lt_of_succ_le hp) q (Nat.lt_of_succ_le hq)⟩⟩

/-- ε-δ characterization of continuity at a point for maps between seminormed `D`-modules. -/
theorem continuousAt_iff_eps_delta {M₁ : Type u} {M₂ : Type v}
    [SeminormedAddCommGroup M₁] [SeminormedAddCommGroup M₂] {f : M₁ → M₂} {x : M₁} :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ x', ‖x' - x‖ < δ → ‖f x' - f x‖ < ε := by
  simp only [Metric.continuousAt_iff, dist_eq_norm, gt_iff_lt]

/-- A normed module is Banach (`CompleteSpace`) iff every Cauchy sequence converges in it. -/
theorem banach_iff_cauchySeq_tendsto {M : Type u} [SeminormedAddCommGroup M] :
    CompleteSpace M ↔ ∀ a : ℕ → M, CauchySeq a → ∃ l : M, Tendsto a atTop (𝓝 l) :=
  ⟨fun _ _ ha => cauchySeq_tendsto_of_complete ha, fun h => Metric.complete_of_cauchySeq_tendsto h⟩

/-- Two norms `n₁, n₂ : V → ℝ` are equivalent in Kleyn's sense (§4.1) if sequence convergence
is independent of the choice between `n₁` and `n₂`. -/
def EquivalentNorms {V : Type u} [Sub V] (n₁ n₂ : V → ℝ) : Prop :=
  ∀ (a : ℕ → V) (l : V),
    Tendsto (fun k => n₁ (a k - l)) atTop (𝓝 0) ↔
      Tendsto (fun k => n₂ (a k - l)) atTop (𝓝 0)

/-- `EquivalentNorms` is an equivalence relation on `V → ℝ`. -/
theorem equivalentNorms_equivalence {V : Type u} [Sub V] :
    Equivalence (EquivalentNorms (V := V)) where
  refl _ _ _ := Iff.rfl
  symm h a l := (h a l).symm
  trans h₁₂ h₂₃ a l := (h₁₂ a l).trans (h₂₃ a l)

/-- Mutually bounded nonnegative norms are equivalent. -/
theorem equivalentNorms_of_bounds {V : Type u} [Sub V] {n₁ n₂ : V → ℝ}
    (hn₁ : ∀ x, 0 ≤ n₁ x) (hn₂ : ∀ x, 0 ≤ n₂ x) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (hbound : ∀ x, c₁ * n₁ x ≤ n₂ x ∧ n₂ x ≤ c₂ * n₁ x) : EquivalentNorms n₁ n₂ := by
  intro a l
  refine ⟨fun h₁ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h₁.const_mul c₂) (fun _ => hn₂ _) (fun _ => (hbound _).2),
    fun h₂ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h₂.const_mul c₁⁻¹) (fun _ => hn₁ _) (fun k =>
        (le_inv_mul_iff₀ hc₁).2 (hbound (a k - l)).1)⟩

private theorem upper_bound_of_equivalentNorms {𝕜 : Type u} {V : Type v}
    [NontriviallyNormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {n₁ n₂ : V → ℝ}
    (hn₁_nonneg : ∀ x, 0 ≤ n₁ x) (hn₁_smul : ∀ (c : 𝕜) (x : V), n₁ (c • x) = ‖c‖ * n₁ x)
    (hn₂_nonneg : ∀ x, 0 ≤ n₂ x) (hn₂_smul : ∀ (c : 𝕜) (x : V), n₂ (c • x) = ‖c‖ * n₂ x)
    (heq : EquivalentNorms n₁ n₂) : ∃ c > 0, ∀ x, n₂ x ≤ c * n₁ x := by
  by_contra! hno
  obtain ⟨r, hr⟩ := NormedField.exists_one_lt_norm 𝕜
  have hr_pos : 0 < ‖r‖ := zero_lt_one.trans hr
  choose x hx using fun k : ℕ =>
    hno ((k + 1 : ℝ) * ‖r‖) (mul_pos (Nat.cast_add_one_pos k) hr_pos)
  have hx₂_pos : ∀ k : ℕ, 0 < n₂ (x k) := fun k =>
    lt_of_le_of_lt (mul_nonneg (mul_pos (Nat.cast_add_one_pos k) hr_pos).le (hn₁_nonneg _)) (hx k)
  choose m hm using fun k : ℕ => exists_mem_Ico_zpow (hx₂_pos k) hr
  let y : ℕ → V := fun k => (r ^ (-m k)) • x k
  have hy₂_ge : ∀ k : ℕ, 1 ≤ n₂ (y k) := fun k => by
    rw [hn₂_smul, norm_zpow, zpow_neg]
    exact (le_inv_mul_iff₀ (zpow_pos hr_pos _)).2 (by simpa using (hm k).1)
  have hy₂_lt : ∀ k : ℕ, n₂ (y k) < ‖r‖ := fun k => by
    have hm2 := (hm k).2
    rw [zpow_add₀ hr_pos.ne', zpow_one] at hm2
    rw [hn₂_smul, norm_zpow, zpow_neg, inv_mul_lt_iff₀ (zpow_pos hr_pos _)]
    simpa [mul_comm] using hm2
  have hy₁_lt : ∀ k : ℕ, n₁ (y k) < 1 / ((k : ℝ) + 1) := fun k => by
    have hpow_pos : 0 < ‖r‖ ^ (-m k) := zpow_pos hr_pos _
    have hcpos : 0 < ((k : ℝ) + 1) * ‖r‖ := mul_pos (Nat.cast_add_one_pos k) hr_pos
    calc
      n₁ (y k) = ‖r‖ ^ (-m k) * n₁ (x k) := by rw [hn₁_smul, norm_zpow]
      _ < ‖r‖ ^ (-m k) * (n₂ (x k) / (((k : ℝ) + 1) * ‖r‖)) :=
        mul_lt_mul_of_pos_left ((lt_div_iff₀' hcpos).2 (hx k)) hpow_pos
      _ = n₂ (y k) / (((k : ℝ) + 1) * ‖r‖) := by rw [hn₂_smul, norm_zpow, mul_div_assoc]
      _ < ‖r‖ / (((k : ℝ) + 1) * ‖r‖) := div_lt_div_of_pos_right (hy₂_lt k) hcpos
      _ = 1 / ((k : ℝ) + 1) := by
        rw [mul_comm ((k : ℝ) + 1) ‖r‖, div_mul_eq_div_div, div_self hr_pos.ne']
  have hy₁_tendsto : Tendsto (fun k => n₁ (y k - 0)) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => hn₁_nonneg _) (fun k => (hy₁_lt k).le)
  have hy₂_tendsto : Tendsto (fun k => n₂ (y k)) atTop (𝓝 0) := by
    simpa only [sub_zero] using (heq y 0).1 hy₁_tendsto
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hy₂_tendsto) 1 zero_lt_one
  have h2 : n₂ (y K) < 1 := by
    simpa [Real.dist_eq, abs_of_nonneg (hn₂_nonneg _)] using hK K le_rfl
  linarith [hy₂_ge K]

/-- Equivalent `𝕜`-homogeneous norms over a nontrivially normed field `𝕜` satisfy mutual
multiplicative bounds `c₁ * n₁ x ≤ n₂ x ∧ n₂ x ≤ c₂ * n₁ x` with `c₁, c₂ > 0`. -/
theorem bounds_of_equivalentNorms {𝕜 : Type u} {V : Type v}
    [NontriviallyNormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {n₁ n₂ : V → ℝ}
    (hn₁_nonneg : ∀ x, 0 ≤ n₁ x) (hn₁_smul : ∀ (c : 𝕜) (x : V), n₁ (c • x) = ‖c‖ * n₁ x)
    (hn₂_nonneg : ∀ x, 0 ≤ n₂ x) (hn₂_smul : ∀ (c : 𝕜) (x : V), n₂ (c • x) = ‖c‖ * n₂ x)
    (heq : EquivalentNorms n₁ n₂) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * n₁ x ≤ n₂ x ∧ n₂ x ≤ c₂ * n₁ x := by
  obtain ⟨c₂, hc₂, h₂⟩ :=
    upper_bound_of_equivalentNorms hn₁_nonneg hn₁_smul hn₂_nonneg hn₂_smul heq
  obtain ⟨d, hd, h₁⟩ := upper_bound_of_equivalentNorms hn₂_nonneg hn₂_smul hn₁_nonneg hn₁_smul
    (equivalentNorms_equivalence.symm heq)
  exact ⟨d⁻¹, inv_pos.2 hd, c₂, hc₂, fun x =>
    ⟨(inv_mul_le_iff₀ hd).2 (by simpa [mul_comm] using h₁ x), h₂ x⟩⟩

/-- Specialization comparing the canonical norm `‖·‖` with any equivalent `𝕜`-homogeneous norm. -/
theorem bounds_of_equivalentNorms_norm {𝕜 : Type u} {V : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : V → ℝ}
    (hn_nonneg : ∀ x, 0 ≤ n x) (hn_smul : ∀ (c : 𝕜) (x : V), n (c • x) = ‖c‖ * n x)
    (heq : EquivalentNorms (fun x => ‖x‖) n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ≤ n x ∧ n x ≤ c₂ * ‖x‖ :=
  bounds_of_equivalentNorms norm_nonneg norm_smul hn_nonneg hn_smul heq

section RescaledNorm

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Rescaled norm `‖x‖₂ = ‖mul‖ * ‖x‖` from Kleyn's Theorem `there exists equivalent norm |*|=1`
(§4.1), constructed for a bilinear multiplication `mul : A →L[ℝ] A →L[ℝ] A`. -/
noncomputable def rescaledNorm (mul : A →L[ℝ] A →L[ℝ] A) (x : A) : ℝ := ‖mul‖ * ‖x‖

/-- Nonnegativity of `rescaledNorm`. -/
theorem rescaledNorm_nonneg (mul : A →L[ℝ] A →L[ℝ] A) (x : A) : 0 ≤ rescaledNorm mul x :=
  mul_nonneg (norm_nonneg mul) (norm_nonneg x)

/-- Definiteness of `rescaledNorm` holds whenever `0 < ‖mul‖`. -/
theorem rescaledNorm_eq_zero_iff {mul : A →L[ℝ] A →L[ℝ] A} (hmul : 0 < ‖mul‖) (x : A) :
    rescaledNorm mul x = 0 ↔ x = 0 := by simp [rescaledNorm, hmul.ne']

/-- Degeneracy when `mul = 0`: `rescaledNorm 0` vanishes identically. -/
theorem rescaledNorm_zero_eq_zero (x : A) : rescaledNorm (0 : A →L[ℝ] A →L[ℝ] A) x = 0 := by
  simp [rescaledNorm]

/-- Triangle inequality for `rescaledNorm`. -/
theorem rescaledNorm_add_le (mul : A →L[ℝ] A →L[ℝ] A) (x y : A) :
    rescaledNorm mul (x + y) ≤ rescaledNorm mul x + rescaledNorm mul y :=
  (mul_le_mul_of_nonneg_left (norm_add_le x y) (norm_nonneg mul)).trans_eq (mul_add _ _ _)

/-- Scalar homogeneity for `rescaledNorm` over `ℝ`. -/
theorem rescaledNorm_smul (mul : A →L[ℝ] A →L[ℝ] A) (c : ℝ) (x : A) :
    rescaledNorm mul (c • x) = ‖c‖ * rescaledNorm mul x := by
  simp only [rescaledNorm, norm_smul]; ring

/-- When `0 < ‖mul‖`, `rescaledNorm mul` is equivalent to the original norm `‖·‖`. -/
theorem equivalentNorms_rescaledNorm {mul : A →L[ℝ] A →L[ℝ] A} (hmul : 0 < ‖mul‖) :
    EquivalentNorms (fun x => ‖x‖) (rescaledNorm mul) :=
  equivalentNorms_of_bounds norm_nonneg (rescaledNorm_nonneg mul) hmul hmul
    (fun _ => ⟨le_rfl, le_rfl⟩)

/-- Submultiplicativity of `mul` with respect to `rescaledNorm mul`. -/
theorem rescaledNorm_mul_le (mul : A →L[ℝ] A →L[ℝ] A) (x y : A) :
    rescaledNorm mul (mul x y) ≤ rescaledNorm mul x * rescaledNorm mul y :=
  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ mul x y)
    (norm_nonneg mul)).trans_eq (by simp only [rescaledNorm]; ring)

/-- Repaired Theorem `there exists equivalent norm |*|=1` (§4.1): for any nonzero continuous
bilinear multiplication `mul : A →L[ℝ] A →L[ℝ] A` (`0 < ‖mul‖`), the operator norm of `mul`
with respect to `rescaledNorm mul` equals `1`. -/
theorem rescaledNorm_mul_opNorm_eq_one {mul : A →L[ℝ] A →L[ℝ] A} (hmul : 0 < ‖mul‖) :
    sSup {r : ℝ | ∃ x y : A, rescaledNorm mul x ≤ 1 ∧ rescaledNorm mul y ≤ 1 ∧
      rescaledNorm mul (mul x y) = r} = 1 := by
  let S : Set ℝ := {r : ℝ | ∃ x y : A, rescaledNorm mul x ≤ 1 ∧ rescaledNorm mul y ≤ 1 ∧
    rescaledNorm mul (mul x y) = r}
  have h0S : (0 : ℝ) ∈ S :=
    ⟨0, 0, by simp [rescaledNorm], by simp [rescaledNorm], by simp [rescaledNorm]⟩
  have hS_ub : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨x, y, hx, hy, rfl⟩
    exact (rescaledNorm_mul_le mul x y).trans
      ((mul_le_mul hx hy (rescaledNorm_nonneg mul y) zero_le_one).trans_eq (one_mul 1))
  refine le_antisymm (csSup_le ⟨0, h0S⟩ hS_ub) (le_of_forall_lt fun t ht => ?_)
  have hS_bdd : BddAbove S := ⟨1, hS_ub⟩
  by_cases ht0 : t < 0
  · exact lt_of_lt_of_le ht0 (le_csSup hS_bdd h0S)
  · let s : ℝ := Real.sqrt ((t + 1) / 2)
    have hmid_pos : 0 < (t + 1) / 2 := by linarith [not_lt.1 ht0]
    have hs_pos : 0 < s := Real.sqrt_pos.2 hmid_pos
    have hs_lt : s < 1 := (Real.sqrt_lt_sqrt hmid_pos.le (by linarith)).trans_eq Real.sqrt_one
    obtain ⟨x₀, hx₀_norm, hx₀_op⟩ :=
      ContinuousLinearMap.exists_lt_apply_of_lt_opNorm mul (mul_lt_of_lt_one_left hmul hs_lt)
    obtain ⟨y₀, hy₀_norm, hy₀_op⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm (mul x₀)
      (mul_lt_of_lt_one_left (lt_trans (mul_pos hs_pos hmul) hx₀_op) hs_lt)
    have hscale_le : ∀ z : A, ‖z‖ < 1 → rescaledNorm mul (‖mul‖⁻¹ • z) ≤ 1 := fun z hz => by
      rw [rescaledNorm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg mul), rescaledNorm,
        ← mul_assoc, inv_mul_cancel₀ hmul.ne', one_mul]; exact hz.le
    have hval_gt : t < rescaledNorm mul (mul (‖mul‖⁻¹ • x₀) (‖mul‖⁻¹ • y₀)) := by
      have hmxy : mul (‖mul‖⁻¹ • x₀) (‖mul‖⁻¹ • y₀) = (‖mul‖⁻¹ * ‖mul‖⁻¹) • mul x₀ y₀ := by
        simp only [map_smul, smul_apply, smul_smul]
      rw [hmxy, rescaledNorm_smul, rescaledNorm, norm_mul, norm_inv,
        Real.norm_of_nonneg (norm_nonneg mul),
        show (‖mul‖⁻¹ * ‖mul‖⁻¹) * (‖mul‖ * ‖mul x₀ y₀‖) = ‖mul‖⁻¹ * ‖mul x₀ y₀‖ by
          rw [mul_assoc, ← mul_assoc ‖mul‖⁻¹ ‖mul‖, inv_mul_cancel₀ hmul.ne', one_mul, mul_comm]]
      have hbound : (t + 1) / 2 * ‖mul‖ < ‖mul x₀ y₀‖ := calc
        (t + 1) / 2 * ‖mul‖ = s * (s * ‖mul‖) := by rw [← mul_assoc, Real.mul_self_sqrt hmid_pos.le]
        _ < s * ‖mul x₀‖ := mul_lt_mul_of_pos_left hx₀_op hs_pos
        _ < ‖mul x₀ y₀‖ := hy₀_op
      calc
        t < (t + 1) / 2 := by linarith
        _ = ‖mul‖⁻¹ * ((t + 1) / 2 * ‖mul‖) := by
          rw [mul_left_comm, inv_mul_cancel₀ hmul.ne', mul_one]
        _ < ‖mul‖⁻¹ * ‖mul x₀ y₀‖ := mul_lt_mul_of_pos_left hbound (inv_pos.2 hmul)
    exact lt_of_lt_of_le hval_gt
      (le_csSup hS_bdd ⟨_, _, hscale_le x₀ hx₀_norm, hscale_le y₀ hy₀_norm, rfl⟩)

/-- Existential summary of the repaired unit-multiplication norm rescaling theorem (§4.1). -/
theorem exists_equivalent_unit_mul_norm {mul : A →L[ℝ] A →L[ℝ] A} (hmul : 0 < ‖mul‖) :
    ∃ n₂ : A → ℝ,
      (∀ x, 0 ≤ n₂ x) ∧ (∀ x, n₂ x = 0 ↔ x = 0) ∧
      (∀ x y, n₂ (x + y) ≤ n₂ x + n₂ y) ∧ (∀ (c : ℝ) (x : A), n₂ (c • x) = ‖c‖ * n₂ x) ∧
      EquivalentNorms (fun x => ‖x‖) n₂ ∧ (∀ x y, n₂ (mul x y) ≤ n₂ x * n₂ y) ∧
      sSup {r : ℝ | ∃ x y : A, n₂ x ≤ 1 ∧ n₂ y ≤ 1 ∧ n₂ (mul x y) = r} = 1 :=
  ⟨rescaledNorm mul, rescaledNorm_nonneg mul, rescaledNorm_eq_zero_iff hmul,
    rescaledNorm_add_le mul, rescaledNorm_smul mul, equivalentNorms_rescaledNorm hmul,
    rescaledNorm_mul_le mul, rescaledNorm_mul_opNorm_eq_one hmul⟩

end RescaledNorm

/-- Every nontrivial unital normed real algebra automatically has `0 < ‖mul ℝ A‖`. -/
theorem normedAlgebra_mul_opNorm_pos {A : Type u} [NormedRing A] [NormedAlgebra ℝ A]
    [Nontrivial A] : 0 < ‖ContinuousLinearMap.mul ℝ A‖ := by
  by_contra! hle
  have h0 : ‖ContinuousLinearMap.mul ℝ A‖ = 0 := le_antisymm hle (norm_nonneg _)
  have h1 : ‖(1 : A)‖ ≤ ‖ContinuousLinearMap.mul ℝ A‖ * ‖(1 : A)‖ * ‖(1 : A)‖ := by
    simpa using ContinuousLinearMap.le_opNorm₂ (ContinuousLinearMap.mul ℝ A) (1 : A) (1 : A)
  rw [h0, zero_mul, zero_mul] at h1
  exact one_ne_zero (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _)))

/-- Over a densely normed field (`ℝ` or `ℂ`), `‖f‖` equals the closed unit ball supremum. -/
theorem clm_sSup_unitClosedBall_eq_norm {𝕜 : Type u} {A : Type v} {B : Type w}
    [DenselyNormedField 𝕜] [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (f : A →L[𝕜] B) :
    sSup ((fun a => ‖f a‖) '' Metric.closedBall 0 1) = ‖f‖ :=
  f.sSup_unitClosedBall_eq_norm

section OperatorAndCalculus

variable {𝕜 : Type u} {A : Type v} {B : Type w} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- Operator norm characterization for bounded `𝕜`-linear maps `A →L[𝕜] B` (Kleyn §4.1). -/
theorem clm_opNorm_char (f : A →L[𝕜] B) :
    (∀ a : A, ‖f a‖ ≤ ‖f‖ * ‖a‖) ∧
    (∀ C : ℝ, 0 ≤ C → (‖f‖ ≤ C ↔ ∀ a : A, ‖f a‖ ≤ C * ‖a‖)) :=
  ⟨f.le_opNorm, fun _ hC => ContinuousLinearMap.opNorm_le_iff hC⟩

/-- Completeness of `A →L[𝕜] B`: when `B` is Banach, every Cauchy sequence in operator norm
converges in `A →L[𝕜] B` and therefore pointwise on `A`. -/
theorem clm_cauchySeq_tendsto [CompleteSpace B] {T : ℕ → A →L[𝕜] B} (hT : CauchySeq T) :
    ∃ L : A →L[𝕜] B,
      Tendsto T atTop (𝓝 L) ∧ ∀ a : A, Tendsto (fun n => T n a) atTop (𝓝 (L a)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hT
  exact ⟨L, hL, fun a => ((ContinuousLinearMap.apply 𝕜 B a).continuous.tendsto L).comp hL⟩

/-- Fundamental polylinear operator norm bound `‖f a‖ ≤ ‖f‖ * ∏ i, ‖a i‖` and characterization
of `‖f‖` for continuous `p`-linear maps (Kleyn §4.1 `|f(a)| ≤ |f||a_1|...|a_n|`). -/
theorem multilinear_opNorm_char {p : ℕ}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin p => A) B) :
    (∀ a : Fin p → A, ‖f a‖ ≤ ‖f‖ * ∏ i, ‖a i‖) ∧
    (∀ C : ℝ, 0 ≤ C → (‖f‖ ≤ C ↔ ∀ a : Fin p → A, ‖f a‖ ≤ C * ∏ i, ‖a i‖)) :=
  ⟨f.le_opNorm, fun _ hC => ContinuousMultilinearMap.opNorm_le_iff hC⟩

/-- General filter version of Kleyn's Theorem `|o_n| → 0 → o_n(a_1, ..., a_p) → 0` (§4.1):
if operator norms `‖o x‖` tend to `0` along `l`, then evaluations `o x a` tend to `0`. -/
theorem tendsto_eval_zero_of_tendsto_norm {α : Type*} {p : ℕ} {l : Filter α}
    {o : α → ContinuousMultilinearMap 𝕜 (fun _ : Fin p => A) B}
    (ho : Tendsto (fun n => ‖o n‖) l (𝓝 0)) (a : Fin p → A) :
    Tendsto (fun n => o n a) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ho.mul_const (∏ i, ‖a i‖)) (fun _ => norm_nonneg _)
    (fun n => (o n).le_opNorm a)

/-- Sequence specialization of `tendsto_eval_zero_of_tendsto_norm` (§4.1). -/
theorem tendsto_seq_eval_zero_of_tendsto_norm {p : ℕ}
    {o : ℕ → ContinuousMultilinearMap 𝕜 (fun _ : Fin p => A) B}
    (ho : Tendsto (fun n => ‖o n‖) atTop (𝓝 0)) (a : Fin p → A) :
    Tendsto (fun n => o n a) atTop (𝓝 0) :=
  tendsto_eval_zero_of_tendsto_norm ho a

/-! ### Section 4.2: Derivative of a Map of a Banach Algebra -/

/-- Little-`o` characterization of Fréchet differentiability matching Kleyn's Definition
`differentiable map` (§4.2): `f(x + h) - f(x) = f'(h) + o(h)` with `o` continuous at `0`,
`o(0) = 0`, and `‖o(h)‖ / ‖h‖ → 0` as `h → 0` (`h ≠ 0`). -/
theorem hasFDerivAt_iff_littleO {f : A → B} {f' : A →L[𝕜] B} {x : A} :
    HasFDerivAt f f' x ↔
      ∃ o : A → B, (∀ h, f (x + h) - f x = f' h + o h) ∧
        o 0 = 0 ∧ ContinuousAt o 0 ∧
        Tendsto (fun h => ‖o h‖ / ‖h‖) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  constructor
  · intro hf
    let o : A → B := fun h => f (x + h) - f x - f' h
    have ho : o =o[𝓝 0] (id : A → A) := hasFDerivAt_iff_isLittleO_nhds_zero.1 hf
    have ho0 : o 0 = 0 := by simp [o]
    have hoc : ContinuousAt o 0 := by
      change Tendsto o (𝓝 0) (𝓝 (o 0))
      rw [ho0, tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using continuous_norm.tendsto (0 : A))
        (Eventually.of_forall fun _ => norm_nonneg _)
        (by simpa using Asymptotics.isLittleO_iff.1 ho one_pos)
    have hlim : Tendsto (fun h => ‖o h‖ / ‖h‖) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [nhdsWithin_le_nhds (Asymptotics.isLittleO_iff.1 ho (half_pos hε)),
        self_mem_nhdsWithin] with h hh hne
      have hpos : 0 < ‖h‖ := norm_pos_iff.2 (by simpa using hne)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
      exact ((div_le_div_of_nonneg_right hh hpos.le).trans_eq
        (mul_div_cancel_right₀ _ hpos.ne')).trans_lt (half_lt_self hε)
    exact ⟨o, fun h => by dsimp [o]; abel, ho0, hoc, hlim⟩
  · rintro ⟨o, heq, ho0, _hoc, hlim⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨V, hV_nhds, hV⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (Metric.tendsto_nhds.1 hlim ε hε)
    filter_upwards [hV_nhds] with h hh
    rw [show f (x + h) - f x - f' h = o h by rw [heq h]; abel]
    by_cases h0 : h = 0
    · subst h0; simp [ho0]
    · have hlt : ‖o h‖ / ‖h‖ < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] using
          hV ⟨hh, h0⟩
      exact (div_lt_iff₀ (norm_pos_iff.2 h0)).1 hlt |>.le

/-- Uniqueness of the Fréchet derivative and continuity of a differentiable map at `x`
(Kleyn §4.2 `map is continuous, derivative`). -/
theorem hasFDerivAt_unique_and_continuousAt {f : A → B} {f' g' : A →L[𝕜] B} {x : A}
    (hf : HasFDerivAt f f' x) :
    ContinuousAt f x ∧ (HasFDerivAt f g' x → f' = g') :=
  ⟨hf.continuousAt, fun hg => hf.unique hg⟩

private theorem inv_smul_sub_fderiv {f : A → B} {f' : A →L[𝕜] B} {x : A}
    {t : 𝕜} (ht : t ≠ 0) (a : A) :
    t⁻¹ • (f (x + t • a) - f x) - f' a = t⁻¹ • (f (x + t • a) - f x - f' (t • a)) := by
  calc
    t⁻¹ • (f (x + t • a) - f x) - f' a
        = t⁻¹ • (f (x + t • a) - f x) - t⁻¹ • f' (t • a) := by
            rw [map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = t⁻¹ • (f (x + t • a) - f x - f' (t • a)) := (smul_sub _ _ _).symm

/-- Forward direction of Kleyn's Theorem `derivative, representation in algebra` (§4.2):
Fréchet differentiability implies Gateaux directional convergence along every ray `x + t • a`. -/
theorem tendsto_directional_of_hasFDerivAt {f : A → B} {f' : A →L[𝕜] B} {x : A}
    (hf : HasFDerivAt f f' x) (a : A) :
    Tendsto (fun t : 𝕜 => t⁻¹ • (f (x + t • a) - f x)) (nhdsWithin 0 {0}ᶜ) (𝓝 (f' a)) := by
  by_cases ha : a = 0
  · subst ha; exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => by simp)
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 <| Asymptotics.isLittleO_iff.1
      (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf) (div_pos hε (mul_pos two_pos ha_pos))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ / ‖a‖, div_pos hδ_pos ha_pos, fun {t} ht_dist ht_mem => ?_⟩
    have ht_ne : t ≠ 0 := by simpa using ht_mem
    have hta_mem : t • a ∈ Metric.ball (0 : A) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul]
      exact (lt_div_iff₀ ha_pos).1 (by simpa [dist_zero_right] using ht_dist)
    rw [dist_eq_norm, inv_smul_sub_fderiv ht_ne a, norm_smul, norm_inv]
    calc
      ‖t‖⁻¹ * ‖f (x + t • a) - f x - f' (t • a)‖
          ≤ ‖t‖⁻¹ * ((ε / (2 * ‖a‖)) * ‖t • a‖) :=
        mul_le_mul_of_nonneg_left (hδ hta_mem) (inv_nonneg.2 (norm_nonneg t))
      _ = ε / 2 := by rw [norm_smul]; have ht_n0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht_ne; field_simp
      _ < ε := half_lt_self hε

/-- Uniform Gateaux equivalence (Kleyn §4.2, Theorem `derivative, representation in algebra`):
`f` has Fréchet derivative `f'` at `x` iff `t⁻¹ • (f (x + t • a) - f x)` converges to `f' a`
uniformly over `{a | ‖a‖ ≤ 1}` as `t → 0` (`t ≠ 0`). -/
theorem hasFDerivAt_iff_uniform_directional {f : A → B} {f' : A →L[𝕜] B} {x : A} :
    HasFDerivAt f f' x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t : 𝕜, t ≠ 0 → ‖t‖ < δ → ∀ a : A, ‖a‖ ≤ 1 →
        ‖t⁻¹ • (f (x + t • a) - f x) - f' a‖ ≤ ε := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 <|
      Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf) hε
    refine ⟨δ, hδ_pos, fun t ht_ne ht_norm a ha => ?_⟩
    have hta_mem : t • a ∈ Metric.ball (0 : A) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg t) ha).trans_lt ht_norm
    rw [inv_smul_sub_fderiv ht_ne a, norm_smul, norm_inv]
    calc
      ‖t‖⁻¹ * ‖f (x + t • a) - f x - f' (t • a)‖
          ≤ ‖t‖⁻¹ * (ε * ‖t • a‖) :=
        mul_le_mul_of_nonneg_left (hδ hta_mem) (inv_nonneg.2 (norm_nonneg t))
      _ = ε * ‖a‖ := by
        rw [norm_smul]; have ht_n0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht_ne; field_simp
      _ ≤ ε := mul_le_of_le_one_right hε.le ha
  · intro hunif
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / ‖c‖) (div_pos hε hc_pos)
    refine Metric.mem_nhds_iff.2 ⟨δ / ‖c‖, div_pos hδ_pos hc_pos, fun h hh => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    by_cases h0 : h = 0
    · subst h0; simp
    · obtain ⟨d, hd_ne, hdh_lt, _, hd_inv⟩ := rescale_to_shell hc one_pos h0
      have ht_ne : d⁻¹ ≠ 0 := inv_ne_zero hd_ne
      have ht_norm : ‖d⁻¹‖ < δ := by
        rw [norm_inv]
        exact (hd_inv.trans_eq (by ring)).trans_lt
          ((mul_lt_mul_of_pos_left hh hc_pos).trans_eq (mul_div_cancel₀ _ hc_pos.ne'))
      have hrew : f (x + h) - f x - f' h = d⁻¹ • ((d⁻¹)⁻¹ • (f (x + d⁻¹ • (d • h)) - f x) -
          f' (d • h)) := by
        rw [smul_sub, smul_inv_smul₀ ht_ne, ← map_smul, inv_smul_smul₀ hd_ne]
      change ‖f (x + h) - f x - f' h‖ ≤ ε * ‖h‖
      rw [hrew, norm_smul]
      calc
        ‖d⁻¹‖ * ‖(d⁻¹)⁻¹ • (f (x + d⁻¹ • (d • h)) - f x) - f' (d • h)‖
            ≤ ‖d⁻¹‖ * (ε / ‖c‖) :=
          mul_le_mul_of_nonneg_left (hδ d⁻¹ ht_ne ht_norm (d • h) hdh_lt.le) (norm_nonneg _)
        _ ≤ (‖c‖ * ‖h‖) * (ε / ‖c‖) := mul_le_mul_of_nonneg_right
          (by simpa [norm_inv] using hd_inv) (div_nonneg hε.le hc_pos.le)
        _ = ε * ‖h‖ := by field_simp [hc_pos.ne']

/-- Chain rule for maps between Banach modules (Kleyn §4.2 `composite map, derivative, D algebra`),
pairing the composite derivative formula with the operator-norm bound `‖g' ∘L f'‖ ≤ ‖g'‖ * ‖f'‖`. -/
theorem chain_rule_hasFDerivAt {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    {f : A → B} {g : B → C} {f' : A →L[𝕜] B} {g' : B →L[𝕜] C} {x : A}
    (hg : HasFDerivAt g g' (f x)) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (g ∘ f) (g'.comp f') x ∧ ‖g'.comp f'‖ ≤ ‖g'‖ * ‖f'‖ :=
  ⟨hg.comp x hf, ContinuousLinearMap.opNorm_comp_le g' f'⟩

/-- Chain rule in terms of `fderiv` (Kleyn §4.2 `composite map, derivative, D algebra`). -/
theorem chain_rule_fderiv {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    {f : A → B} {g : B → C} {x : A}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    fderiv 𝕜 (g ∘ f) x = (fderiv 𝕜 g (f x)).comp (fderiv 𝕜 f x) ∧
      ∀ a : A, fderiv 𝕜 (g ∘ f) x a = fderiv 𝕜 g (f x) (fderiv 𝕜 f x a) :=
  let hc := fderiv_comp x hg hf; ⟨hc, fun a => by rw [hc, ContinuousLinearMap.comp_apply]⟩

/-- Kleyn's Theorem `dfa1p/dx=df/dx a1p` (§4.2): differentiating a multilinear-map-valued map
evaluated at a fixed `p`-tuple `a : Fin p → E` commutes with evaluation, proven via the
multilinear operator-norm remainder bound `tendsto_eval_zero_of_tendsto_norm`. -/
theorem hasFDerivAt_multilinear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℕ} {f : A → ContinuousMultilinearMap 𝕜 (fun _ : Fin p => E) B}
    {f' : A →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin p => E) B}
    {x : A} (hf : HasFDerivAt f f' x) (a : Fin p → E) :
    HasFDerivAt (fun y => f y a)
      ((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin p => E) B a).comp f') x := by
  obtain ⟨o, heq, ho0, hoc, hlim⟩ := hasFDerivAt_iff_littleO.1 hf
  rw [hasFDerivAt_iff_littleO]
  refine ⟨fun h => o h a, fun h => by
      simpa [ContinuousMultilinearMap.apply_apply] using congrArg (· a) (heq h),
    by simp [ho0], ?_, ?_⟩
  · change Tendsto (fun h => o h a) (𝓝 0) (𝓝 (o 0 a))
    rw [ho0, zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hbd := (tendsto_zero_iff_norm_tendsto_zero.1 (ho0 ▸ hoc.tendsto)).mul_const (∏ i, ‖a i‖)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hbd) (fun _ => norm_nonneg _) (fun h => (o h).le_opNorm a)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.mul_const (∏ i, ‖a i‖))
      (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun h => (div_le_div_of_nonneg_right ((o h).le_opNorm a) (norm_nonneg h)).trans_eq
        (mul_div_right_comm _ _ _))

/-- `fderiv` formulation of `hasFDerivAt_multilinear_apply` (`dfa1p/dx=df/dx a1p`). -/
theorem fderiv_multilinear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℕ} {f : A → ContinuousMultilinearMap 𝕜 (fun _ : Fin p => E) B}
    {x : A} (hf : DifferentiableAt 𝕜 f x) (a : Fin p → E) :
    fderiv 𝕜 (fun y => f y a) x =
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin p => E) B a).comp (fderiv 𝕜 f x) ∧
      ∀ a₀ : A, fderiv 𝕜 (fun y => f y a) x a₀ = fderiv 𝕜 f x a₀ a :=
  let hd := (hasFDerivAt_multilinear_apply hf.hasFDerivAt a).fderiv
  ⟨hd, fun a₀ => by simp [hd]⟩

/-- Continuous-linear-map evaluation version of `dfa1p/dx=df/dx a1p` (`p = 1`). -/
theorem hasFDerivAt_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : A → (E →L[𝕜] B)} {f' : A →L[𝕜] (E →L[𝕜] B)} {x : A}
    (hf : HasFDerivAt f f' x) (v : E) :
    HasFDerivAt (fun y => f y v) ((ContinuousLinearMap.apply 𝕜 B v).comp f') x :=
  (ContinuousLinearMap.apply 𝕜 B v).hasFDerivAt.comp x hf

/-- `fderiv` formulation of `hasFDerivAt_clm_apply`. -/
theorem fderiv_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : A → (E →L[𝕜] B)} {x : A} (hf : DifferentiableAt 𝕜 f x) (v : E) :
    fderiv 𝕜 (fun y => f y v) x =
      (ContinuousLinearMap.apply 𝕜 B v).comp (fderiv 𝕜 f x) ∧
      ∀ a₀ : A, fderiv 𝕜 (fun y => f y v) x a₀ = fderiv 𝕜 f x a₀ v :=
  let hd := (hasFDerivAt_clm_apply hf.hasFDerivAt v).fderiv; ⟨hd, fun a₀ => by simp [hd]⟩

/-- Kleyn's Theorem `bilinear map and differential` (§4.2): Fréchet derivative of
`y ↦ h (f y) (g y)` for a continuous bilinear map `h : B₁ →L[𝕜] B₂ →L[𝕜] B` (also covering
abstract continuous tensor pairings `B₁ →L[𝕜] B₂ →L[𝕜] B`). -/
theorem hasFDerivAt_bilinear_comp {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace 𝕜 B₁] [NormedAddCommGroup B₂] [NormedSpace 𝕜 B₂]
    (h : B₁ →L[𝕜] B₂ →L[𝕜] B)
    {f : A → B₁} {g : A → B₂} {f' : A →L[𝕜] B₁} {g' : A →L[𝕜] B₂} {x : A}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => h (f y) (g y)) (h.precompR A (f x) g' + h.precompL A f' (g x)) x :=
  h.hasFDerivAt_of_bilinear hf hg

/-- Pointwise evaluation of `fderiv` for a bilinear or tensor-pairing composition (Kleyn §4.2
`bilinear map and derivative, 3` and `derivative of tensor product`). -/
theorem fderiv_bilinear_comp_apply {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace 𝕜 B₁] [NormedAddCommGroup B₂] [NormedSpace 𝕜 B₂]
    (h : B₁ →L[𝕜] B₂ →L[𝕜] B) {f : A → B₁} {g : A → B₂} {x : A}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (a : A) :
    fderiv 𝕜 (fun y => h (f y) (g y)) x a =
      h (f x) (fderiv 𝕜 g x a) + h (fderiv 𝕜 f x a) (g x) := by
  simp [h.fderiv_of_bilinear hf hg]

end OperatorAndCalculus

/-- Kleyn's sandwich operator `(a ⊗ b) ∘ z = a * z * b` on a (possibly non-commutative) normed
`𝕜`-algebra `B`, realized canonically via `ContinuousLinearMap.mulLeftRight`. -/
noncomputable def sandwichOpCLM (𝕜 : Type u) (B : Type v) [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] :
    B →L[𝕜] B →L[𝕜] (B →L[𝕜] B) :=
  ContinuousLinearMap.mulLeftRight 𝕜 B

section AlgCalculus

variable {𝕜 : Type u} {A : Type v} {B : Type w} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

/-- Product rule in a (possibly non-commutative) normed `𝕜`-algebra `B`: Fréchet derivative of
`y ↦ f y * g y`. -/
theorem hasFDerivAt_alg_mul {f g : A → B} {f' g' : A →L[𝕜] B} {x : A}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y * g y)
      ((ContinuousLinearMap.mul 𝕜 B).precompR A (f x) g' +
        (ContinuousLinearMap.mul 𝕜 B).precompL A f' (g x)) x :=
  (ContinuousLinearMap.mul 𝕜 B).hasFDerivAt_of_bilinear hf hg

/-- Pointwise non-commutative Leibniz formula `f x * g' a + f' a * g x` for `fderiv`. -/
theorem fderiv_alg_mul_apply {f g : A → B} {x : A}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (a : A) :
    fderiv 𝕜 (fun y => f y * g y) x a = f x * fderiv 𝕜 g x a + fderiv 𝕜 f x a * g x := by
  simpa using fderiv_bilinear_comp_apply (ContinuousLinearMap.mul 𝕜 B) hf hg a

/-- Evaluation of `sandwichOpCLM` matches Kleyn's `(a ⊗ b) ∘ z = a * z * b`. -/
@[simp]
theorem sandwichOpCLM_apply (a b z : B) : sandwichOpCLM 𝕜 B a b z = a * z * b := rfl

/-- Operator norm bound `‖a ⊗ b‖ ≤ ‖a‖ * ‖b‖` for `sandwichOpCLM`. -/
theorem norm_sandwichOpCLM_apply_le (a b : B) : ‖sandwichOpCLM 𝕜 B a b‖ ≤ ‖a‖ * ‖b‖ :=
  ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le 𝕜 B a b

/-- Derivative of a sandwich-operator-valued map `y ↦ (f y ⊗ g y)` in a non-commutative
Banach algebra (Kleyn §4.2 `derivative of tensor product`). -/
theorem hasFDerivAt_sandwichOpCLM {f g : A → B} {f' g' : A →L[𝕜] B} {x : A}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => sandwichOpCLM 𝕜 B (f y) (g y))
      ((sandwichOpCLM 𝕜 B).precompR A (f x) g' + (sandwichOpCLM 𝕜 B).precompL A f' (g x)) x :=
  (sandwichOpCLM 𝕜 B).hasFDerivAt_of_bilinear hf hg

/-- Pointwise evaluation of the sandwich-operator derivative:
`d(f ⊗ g)/dx(dx)(z) = f x * z * (dg/dx)(dx) + (df/dx)(dx) * z * g x`. -/
theorem fderiv_sandwichOpCLM_apply {f g : A → B} {x : A}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (dx : A) (z : B) :
    fderiv 𝕜 (fun y => sandwichOpCLM 𝕜 B (f y) (g y)) x dx z =
      f x * z * fderiv 𝕜 g x dx + fderiv 𝕜 f x dx * z * g x := by
  simpa using congrArg (fun op : B →L[𝕜] B => op z)
    (fderiv_bilinear_comp_apply (sandwichOpCLM 𝕜 B) hf hg dx)

/-- Kleyn's Theorem `derivative of linear map` (§4.2): the continuous linear sandwich map
`x ↦ a * x * b` on a non-commutative normed `𝕜`-algebra has derivative `a ⊗ b`. -/
theorem hasFDerivAt_leftRightMul (a b x₀ : B) :
    HasFDerivAt (fun x : B => a * x * b) (sandwichOpCLM 𝕜 B a b) x₀ :=
  (sandwichOpCLM 𝕜 B a b).hasFDerivAt

end AlgCalculus

/-- Kleyn's non-commutative power rule `derivative x2` (§4.2): on any (possibly non-commutative)
unital normed `𝕜`-algebra `B`, the squaring map `x ↦ x * x` has derivative
`x₀ ⊗ 1 + 1 ⊗ x₀` at `x₀`. -/
theorem hasFDerivAt_sq_noncomm {𝕜 : Type u} {B : Type v}
    [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B] (x₀ : B) :
    HasFDerivAt (fun x : B => x * x)
      (sandwichOpCLM 𝕜 B x₀ 1 + sandwichOpCLM 𝕜 B 1 x₀) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : B) hε] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : (x₀ + h) * (x₀ + h) - x₀ * x₀ -
      (sandwichOpCLM 𝕜 B x₀ 1 + sandwichOpCLM 𝕜 B 1 x₀) h = h * h := by
    simp [mul_add, add_mul]; abel
  rw [hdiff]
  exact (norm_mul_le h h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- Pointwise differential of the squaring map `x ↦ x * x` in a non-commutative Banach algebra:
`(d(x²)/dx) ∘ dx = x₀ * dx + dx * x₀`. -/
theorem fderiv_sq_noncomm_apply {𝕜 : Type u} {B : Type v}
    [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B] (x₀ dx : B) :
    fderiv 𝕜 (fun x : B => x * x) x₀ dx = x₀ * dx + dx * x₀ := by
  simp [(hasFDerivAt_sq_noncomm (𝕜 := 𝕜) x₀).fderiv]

end Papers.arxiv_2510_15925
