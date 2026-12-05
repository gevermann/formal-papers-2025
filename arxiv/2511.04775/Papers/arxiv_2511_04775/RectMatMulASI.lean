module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Round
public import Papers.arxiv_2511_04775.RectMatMul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rectangular Tensor-Rank Exponents and Schönhage's Asymptotic Sum Inequality

Develops the tensor-rank rectangular matrix multiplication exponent `rectRankOmega F γ₁ γ₂ γ₃`,
bridges it to the circuit exponent `rectOmega F γ₁ γ₂ γ₃` and to
`Cslib.Tensor.exists_rank_mm_lt_rpow` (`ω ≤ 9 / 4`), establishes tensor-product subadditivity and
positive homogeneity, and proves the rectangular Schönhage asymptotic sum inequality.

## Main definitions

* `Papers.arxiv_2511_04775.AdmissibleRectRankExponent`, `rectRankOmega`: tensor-rank version of
  the rectangular matrix multiplication exponent.

## Main results

* `Papers.arxiv_2511_04775.admissibleRectRankExponent_of_rank`: finite tensor-rank recursion.
* `Papers.arxiv_2511_04775.rank_mm_ge_max_pair`, `max_pair_le_rectRankOmega`: lower bounds.
* `Papers.arxiv_2511_04775.rectOmega_le_rectRankOmega`: circuit exponent bounded by rank
  exponent.
* `Papers.arxiv_2511_04775.rectRankOmega_add_le`, `rectRankOmega_smul_le`: subadditivity and
  positive homogeneity.
* `Papers.arxiv_2511_04775.rectRankOmega_one_one_one_le_nine_quarters`:
  `rectRankOmega F 1 1 1 ≤ 9 / 4`.
* `Papers.arxiv_2511_04775.rectRankOmega_le_of_isDegen_dsum`: rectangular Schönhage asymptotic
  sum inequality (`m * D ^ rectRankOmega F γ₁ γ₂ γ₃ ≤ R`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Tensor Finset
open scoped Matrix

private theorem restrict_incl_apply {R X Y Z X' Y' Z' : Type*} [CommSemiring R]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] [DecidableEq Y'] [DecidableEq Z']
    (f₁ : X → X') (f₂ : Y → Y') (f₃ : Z → Z') (S : Tensor R X' Y' Z') (x : X) (y : Y) (z : Z) :
    Tensor.restrict (Tensor.incl f₁) (Tensor.incl f₂) (Tensor.incl f₃).transpose S x y z =
      S (f₁ x) (f₂ y) (f₃ z) := by
  simp [Tensor.restrict, Tensor.incl_apply]

section RankExponentTheory

variable (K : Type*) [CommSemiring K]

/-- Tensor-rank admissibility for rectangular matrix multiplication `(n^{γ₁}, n^{γ₂}, n^{γ₃})`. -/
@[expose] def AdmissibleRectRankExponent (γ₁ γ₂ γ₃ τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ r : ℕ, (r : ℝ) ≤ c * (n : ℝ) ^ (τ + ε) ∧
      Tensor.Rank r
        (Tensor.mm ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : Tensor K _ _ _)

/-- Infimum tensor-rank exponent for rectangular matrix multiplication
`(n^{γ₁}, n^{γ₂}, n^{γ₃})`. -/
@[expose] noncomputable def rectRankOmega (γ₁ γ₂ γ₃ : ℝ) : ℝ :=
  sInf { τ : ℝ | AdmissibleRectRankExponent K γ₁ γ₂ γ₃ τ }

variable {K}

/-- `AdmissibleRectRankExponent` is monotone in `τ`. -/
theorem AdmissibleRectRankExponent.mono {γ₁ γ₂ γ₃ τ τ' : ℝ}
    (h : AdmissibleRectRankExponent K γ₁ γ₂ γ₃ τ) (hτ : τ ≤ τ') :
    AdmissibleRectRankExponent K γ₁ γ₂ γ₃ τ' := by
  intro ε hε
  obtain ⟨c, hc, hR⟩ := h ε hε
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨r, hr, hrank⟩ := hR n hn
  refine ⟨r, hr.trans (mul_le_mul_of_nonneg_left ?_ hc.le), hrank⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

private theorem ceil_rpow_le_two_mul' {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ γ := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn) hγ
  have hlt : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) < (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

/-- Trivial rank admissibility `γ₁ + γ₂ + γ₃`. -/
theorem admissibleRectRankExponent_sum {γ₁ γ₂ γ₃ : ℝ} (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) :
    AdmissibleRectRankExponent K γ₁ γ₂ γ₃ (γ₁ + γ₂ + γ₃) := by
  intro ε hε
  refine ⟨8, by norm_num, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₂⌉₊ * ⌈(n : ℝ) ^ γ₃⌉₊, ?_, Tensor.rank_mm _ _ _⟩
  have hc1 := ceil_rpow_le_two_mul' h₁ hn
  have hc2 := ceil_rpow_le_two_mul' h₂ hn
  have hc3 := ceil_rpow_le_two_mul' h₃ hn
  have hprod : (n : ℝ) ^ γ₁ * (n : ℝ) ^ γ₂ * (n : ℝ) ^ γ₃ = (n : ℝ) ^ (γ₁ + γ₂ + γ₃) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
  have hle : (n : ℝ) ^ (γ₁ + γ₂ + γ₃) ≤ (n : ℝ) ^ (γ₁ + γ₂ + γ₃ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  push_cast
  have hmul : (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
      (2 * (n : ℝ) ^ γ₁) * (2 * (n : ℝ) ^ γ₂) * (2 * (n : ℝ) ^ γ₃) := by gcongr
  nlinarith [hmul, hprod, hle]

/-- Rectangular tensor-rank recursion: a single finite `Rank r (mm p₁ p₂ p₃)` implies
`AdmissibleRectRankExponent K γ₁ γ₂ γ₃ τ`. -/
theorem admissibleRectRankExponent_of_rank [Nontrivial K] {p₁ p₂ p₃ r : ℕ} {D γ₁ γ₂ γ₃ τ : ℝ}
    (hD : 1 < D) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃)
    (hp₁ : D ^ γ₁ ≤ p₁) (hp₂ : D ^ γ₂ ≤ p₂) (hp₃ : D ^ γ₃ ≤ p₃)
    (hr : Tensor.Rank r (Tensor.mm p₁ p₂ p₃ : Tensor K _ _ _))
    (hrD : (r : ℝ) ≤ D ^ τ) :
    AdmissibleRectRankExponent K γ₁ γ₂ γ₃ τ := by
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hp1_pos : 1 ≤ p₁ := by
    have : (1 : ℝ) ≤ p₁ := (Real.one_le_rpow hD.le hγ₁).trans hp₁
    exact_mod_cast this
  have hp2_pos : 1 ≤ p₂ := by
    have : (1 : ℝ) ≤ p₂ := (Real.one_le_rpow hD.le hγ₂).trans hp₂
    exact_mod_cast this
  have hp3_pos : 1 ≤ p₃ := by
    have : (1 : ℝ) ≤ p₃ := (Real.one_le_rpow hD.le hγ₃).trans hp₃
    exact_mod_cast this
  have hrpos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exfalso
      obtain ⟨α, β, γ, hid⟩ := hr
      have h0 := congrFun (congrFun (congrFun hid (⟨0, hp1_pos⟩, ⟨0, hp2_pos⟩))
        (⟨0, hp2_pos⟩, ⟨0, hp3_pos⟩)) (⟨0, hp1_pos⟩, ⟨0, hp3_pos⟩)
      simp only [Tensor.restrict, Tensor.mm_apply, Finset.univ_eq_empty, Finset.sum_empty,
        and_self, ite_true] at h0
      exact zero_ne_one h0
    · exact hpos
  have hτ0 : 0 ≤ τ := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
    have h2 : D ^ τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hD hlt
    linarith
  intro ε hε
  refine ⟨D ^ (τ + ε) + 1, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set j : ℕ := ⌈Real.log (n : ℝ) / Real.log D⌉₊
  have hnj : (n : ℝ) ≤ D ^ j := by
    have hlog_le : Real.log (n : ℝ) ≤ (j : ℝ) * Real.log D :=
      (div_le_iff₀ hlogD).mp (Nat.le_ceil _)
    rw [← Real.rpow_natCast, ← Real.log_le_log_iff hn0 (Real.rpow_pos_of_pos hD0 _),
      Real.log_rpow hD0]
    exact hlog_le
  have hjn : D ^ j ≤ D * (n : ℝ) := by
    have hlt : (j : ℝ) < Real.log (n : ℝ) / Real.log D + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hn1) hlogD.le)
    have hmul : (j : ℝ) * Real.log D < Real.log (n : ℝ) + Real.log D := by
      have := (mul_lt_mul_iff_left₀ hlogD).mpr hlt
      rw [add_mul, div_mul_cancel₀ _ hlogD.ne', one_mul] at this
      exact this
    rw [← Real.rpow_natCast, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hD0 _) (by positivity),
      Real.log_rpow hD0, Real.log_mul hD0.ne' hn0.ne']
    linarith
  have hle_p : ∀ {p : ℕ} {γ : ℝ}, 0 ≤ γ → D ^ γ ≤ p → ⌈(n : ℝ) ^ γ⌉₊ ≤ p ^ j := by
    intro p γ hγ hp
    refine Nat.ceil_le.mpr ?_
    calc (n : ℝ) ^ γ ≤ (D ^ j) ^ γ := Real.rpow_le_rpow hn0.le hnj hγ
      _ = (D ^ γ) ^ j := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
          Real.rpow_natCast]
      _ ≤ (p : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hp j
      _ = ((p ^ j : ℕ) : ℝ) := by push_cast; rfl
  have hrank_pow : ∀ k : ℕ, Tensor.Rank (r ^ k) (Tensor.mm (p₁ ^ k) (p₂ ^ k) (p₃ ^ k) :
      Tensor K _ _ _) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact Tensor.rank_mm 1 1 1
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, pow_succ]
      have htp := Tensor.Rank.tprod ih hr
      rw [Tensor.tprod_mm_mm] at htp
      exact Tensor.Rank.of_isRestriction (Tensor.isRestriction_of_reindex _ _ _ _) htp
  have hsub : IsRestriction
      (Tensor.mm ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : Tensor K _ _ _)
      (Tensor.mm (p₁ ^ j) (p₂ ^ j) (p₃ ^ j)) := by
    let f₁ : Fin ⌈(n : ℝ) ^ γ₁⌉₊ × Fin ⌈(n : ℝ) ^ γ₂⌉₊ → Fin (p₁ ^ j) × Fin (p₂ ^ j) :=
      Prod.map (Fin.castLE (hle_p hγ₁ hp₁)) (Fin.castLE (hle_p hγ₂ hp₂))
    let f₂ : Fin ⌈(n : ℝ) ^ γ₂⌉₊ × Fin ⌈(n : ℝ) ^ γ₃⌉₊ → Fin (p₂ ^ j) × Fin (p₃ ^ j) :=
      Prod.map (Fin.castLE (hle_p hγ₂ hp₂)) (Fin.castLE (hle_p hγ₃ hp₃))
    let f₃ : Fin ⌈(n : ℝ) ^ γ₁⌉₊ × Fin ⌈(n : ℝ) ^ γ₃⌉₊ → Fin (p₁ ^ j) × Fin (p₃ ^ j) :=
      Prod.map (Fin.castLE (hle_p hγ₁ hp₁)) (Fin.castLE (hle_p hγ₃ hp₃))
    refine ⟨Tensor.incl f₁, Tensor.incl f₂, (Tensor.incl f₃).transpose, ?_⟩
    funext ⟨a, b⟩ ⟨b', c⟩ ⟨a', c'⟩
    rw [restrict_incl_apply]
    simp [Tensor.mm_apply, f₁, f₂, f₃]
  refine ⟨r ^ j, ?_, Tensor.Rank.of_isRestriction hsub (hrank_pow j)⟩
  have hrj : ((r ^ j : ℕ) : ℝ) ≤ (D ^ τ) ^ j := by
    push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg r) hrD j
  have hDτ : (D ^ τ) ^ j ≤ (D * n) ^ (τ + ε) := by
    calc (D ^ τ) ^ j = (D ^ j) ^ τ := by
          rw [← Real.rpow_natCast D j, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
            Real.rpow_natCast]
      _ ≤ (D * n) ^ τ := Real.rpow_le_rpow (pow_nonneg hD0.le j) hjn hτ0
      _ ≤ (D * n) ^ (τ + ε) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  calc ((r ^ j : ℕ) : ℝ) ≤ (D * n) ^ (τ + ε) := hrj.trans hDτ
    _ = D ^ (τ + ε) * (n : ℝ) ^ (τ + ε) := Real.mul_rpow hD0.le hn0.le
    _ ≤ (D ^ (τ + ε) + 1) * (n : ℝ) ^ (τ + ε) := by
      have : 0 ≤ (n : ℝ) ^ (τ + ε) := by positivity
      nlinarith

/-- Over a field, any bilinear algorithm for `p₁ × p₂ × p₃` matrix multiplication with `1 ≤ p₂`
requires at least `p₁ * p₃` multiplications (the decoder matrix is surjective). -/
theorem rank_mm_ge_mul {F : Type*} [Field F] {p₁ p₂ p₃ r : ℕ} (h₂ : 1 ≤ p₂)
    (hr : Tensor.Rank r (Tensor.mm p₁ p₂ p₃ : Tensor F _ _ _)) :
    p₁ * p₃ ≤ r := by
  classical
  obtain ⟨α, β, γ, hid⟩ := hr
  have hunit : ∀ (u w : Fin r → F) (ν : Fin r),
      (unit r : Tensor F _ _ _).bil u w ν = u ν * w ν := fun u w ν => by
    simp [Tensor.bil, unit_apply, ite_and, ite_mul, Finset.sum_ite_eq']
  have hsurj : Function.Surjective γ.mulVecLin := by
    have hbasis : ∀ c : Fin p₁ × Fin p₃,
        Pi.single c (1 : F) ∈ LinearMap.range γ.mulVecLin := by
      intro c
      let j0 : Fin p₂ := ⟨0, h₂⟩
      let A : Fin p₁ × Fin p₂ → F := fun p => if p = (c.1, j0) then 1 else 0
      let B : Fin p₂ × Fin p₃ → F := fun q => if q = (j0, c.2) then 1 else 0
      refine ⟨fun ν => (α *ᵥ A) ν * (β *ᵥ B) ν, ?_⟩
      funext d
      have h := congrFun (congrArg (fun T : Tensor F _ _ _ => T.bil A B) hid) d
      simp only [bil_restrict, bil_mm] at h
      have hmulvec : γ.mulVecLin (fun ν => (α *ᵥ A) ν * (β *ᵥ B) ν) d =
          ∑ j : Fin p₂, A (d.1, j) * B (j, d.2) := by
        have hfun : (unit r : Tensor F _ _ _).bil (α *ᵥ A) (β *ᵥ B) =
            fun ν => (α *ᵥ A) ν * (β *ᵥ B) ν := funext (hunit _ _)
        rw [hfun] at h
        simpa only [Matrix.mulVecLin_apply] using h
      rw [hmulvec]
      by_cases hdc : d = c
      · subst hdc
        simp [A, B, Pi.single_eq_same]
      · simp only [Pi.single_eq_of_ne hdc, A, B]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : (d.1, j) = (c.1, j0)
        · have hd1 : d.1 = c.1 := (Prod.mk.inj h1).1
          have hd2 : d.2 ≠ c.2 := fun h2 => hdc (Prod.ext hd1 h2)
          have h2 : (j, d.2) ≠ (j0, c.2) := fun heq => hd2 (Prod.mk.inj heq).2
          simp [h1, h2]
        · simp [h1]
    intro y
    have hy : y = ∑ c : Fin p₁ × Fin p₃, y c • Pi.single c (1 : F) := by
      funext d
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hbasis c)
  have hfr := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hfr

/-- Symmetric lower bound: over a field, any bilinear rank for `mm p₁ p₂ p₃` (with `pᵢ ≥ 1`) is
at least `max (p₁ * p₂) (max (p₂ * p₃) (p₁ * p₃))`. -/
theorem rank_mm_ge_max_pair {F : Type*} [Field F] {p₁ p₂ p₃ r : ℕ}
    (h₁ : 1 ≤ p₁) (h₂ : 1 ≤ p₂) (h₃ : 1 ≤ p₃)
    (hr : Tensor.Rank r (Tensor.mm p₁ p₂ p₃ : Tensor F _ _ _)) :
    max (p₁ * p₂) (max (p₂ * p₃) (p₁ * p₃)) ≤ r := by
  have h13 : p₁ * p₃ ≤ r := rank_mm_ge_mul h₂ hr
  have hr12 : Tensor.Rank r (Tensor.mm p₃ p₂ p₁ : Tensor F _ _ _) := by
    have hs := hr.swap12
    rw [Tensor.swap12_mm] at hs
    exact Tensor.Rank.of_isRestriction (Tensor.isRestriction_of_reindex _ _ _ _) hs
  have hr13 : Tensor.Rank r (Tensor.mm p₁ p₃ p₂ : Tensor F _ _ _) := by
    have hs := hr.swap13
    rw [Tensor.swap13_mm] at hs
    exact Tensor.Rank.of_isRestriction (Tensor.isRestriction_of_reindex _ _ _ _) hs
  have h12 : p₁ * p₂ ≤ r := rank_mm_ge_mul h₃ hr13
  have hr23 : Tensor.Rank r (Tensor.mm p₃ p₁ p₂ : Tensor F _ _ _) := by
    have hs := hr12.swap13
    rw [Tensor.swap13_mm] at hs
    exact Tensor.Rank.of_isRestriction (Tensor.isRestriction_of_reindex _ _ _ _) hs
  have h23 : p₂ * p₃ ≤ r := by
    simpa [Nat.mul_comm] using rank_mm_ge_mul h₁ hr23
  exact max_le h12 (max_le h23 h13)

/-- Over a field, every admissible tensor-rank exponent for `(γ₁, γ₂, γ₃)` is at least
`max (γ₁ + γ₂) (max (γ₂ + γ₃) (γ₁ + γ₃))`. -/
theorem max_pair_le_of_admissibleRectRankExponent {F : Type*} [Field F] {γ₁ γ₂ γ₃ τ : ℝ}
    (h : AdmissibleRectRankExponent F γ₁ γ₂ γ₃ τ) :
    max (γ₁ + γ₂) (max (γ₂ + γ₃) (γ₁ + γ₃)) ≤ τ := by
  have hpair : ∀ (a b : ℝ), (∀ n : ℕ, 1 ≤ n → ∀ r : ℕ,
      Tensor.Rank r (Tensor.mm ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ :
        Tensor F _ _ _) → (n : ℝ) ^ (a + b) ≤ r) → a + b ≤ τ := by
    intro a b hlb
    by_contra hlt
    set ε : ℝ := (a + b - τ) / 2 with hε
    have hε0 : 0 < ε := by linarith
    obtain ⟨c, hc, hR⟩ := h ε hε0
    have hle : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ε ≤ c := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      obtain ⟨r, hr, hrank⟩ := hR n hn
      have hmul : (n : ℝ) ^ ε * (n : ℝ) ^ (τ + ε) ≤ c * (n : ℝ) ^ (τ + ε) := by
        rw [← Real.rpow_add hn0, show ε + (τ + ε) = a + b by rw [hε]; ring]
        exact (hlb n hn r hrank).trans hr
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn0 _)
    set n : ℕ := ⌈c ^ (1 / ε)⌉₊ + 1
    have hcn : c ^ (1 / ε) < (n : ℝ) := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hgt : c < (n : ℝ) ^ ε := by
      calc c = (c ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hc.le, one_div_mul_cancel hε0.ne', Real.rpow_one]
        _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (Real.rpow_nonneg hc.le _) hcn hε0
    exact absurd (hle n (by omega)) (not_le.mpr hgt)
  have hpos : ∀ {n : ℕ} (hn : 1 ≤ n) (γ : ℝ), 1 ≤ ⌈(n : ℝ) ^ γ⌉₊ := fun hn γ =>
    Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) γ)).ne'
  refine max_le ?_ (max_le ?_ ?_)
  · refine hpair γ₁ γ₂ fun n hn r hr => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hrm := (le_max_left _ _).trans (rank_mm_ge_max_pair (hpos hn γ₁) (hpos hn γ₂)
      (hpos hn γ₃) hr)
    calc (n : ℝ) ^ (γ₁ + γ₂) = (n : ℝ) ^ γ₁ * (n : ℝ) ^ γ₂ := Real.rpow_add hn0 _ _
      _ ≤ (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) := by
        exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
      _ ≤ r := by exact_mod_cast hrm
  · refine hpair γ₂ γ₃ fun n hn r hr => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hrm := ((le_max_left _ _).trans (le_max_right _ _)).trans
      (rank_mm_ge_max_pair (hpos hn γ₁) (hpos hn γ₂) (hpos hn γ₃) hr)
    calc (n : ℝ) ^ (γ₂ + γ₃) = (n : ℝ) ^ γ₂ * (n : ℝ) ^ γ₃ := Real.rpow_add hn0 _ _
      _ ≤ (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) := by
        exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
      _ ≤ r := by exact_mod_cast hrm
  · refine hpair γ₁ γ₃ fun n hn r hr => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hrm := ((le_max_right _ _).trans (le_max_right _ _)).trans
      (rank_mm_ge_max_pair (hpos hn γ₁) (hpos hn γ₂) (hpos hn γ₃) hr)
    calc (n : ℝ) ^ (γ₁ + γ₃) = (n : ℝ) ^ γ₁ * (n : ℝ) ^ γ₃ := Real.rpow_add hn0 _ _
      _ ≤ (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) := by
        exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
      _ ≤ r := by exact_mod_cast hrm

/-- Lower bound `max (γ₁ + γ₂) (max (γ₂ + γ₃) (γ₁ + γ₃)) ≤ rectRankOmega F γ₁ γ₂ γ₃`. -/
theorem max_pair_le_rectRankOmega {F : Type*} [Field F] {γ₁ γ₂ γ₃ : ℝ}
    (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) :
    max (γ₁ + γ₂) (max (γ₂ + γ₃) (γ₁ + γ₃)) ≤ rectRankOmega F γ₁ γ₂ γ₃ :=
  le_csInf ⟨γ₁ + γ₂ + γ₃, admissibleRectRankExponent_sum h₁ h₂ h₃⟩
    fun _ hτ => max_pair_le_of_admissibleRectRankExponent hτ

/-- `rectRankOmega` is at most any admissible tensor-rank exponent. -/
theorem rectRankOmega_le_of_admissible {F : Type*} [Field F] {γ₁ γ₂ γ₃ τ : ℝ}
    (h : AdmissibleRectRankExponent F γ₁ γ₂ γ₃ τ) :
    rectRankOmega F γ₁ γ₂ γ₃ ≤ τ :=
  csInf_le ⟨max (γ₁ + γ₂) (max (γ₂ + γ₃) (γ₁ + γ₃)),
    fun _ hτ => max_pair_le_of_admissibleRectRankExponent hτ⟩ h

/-- Over a field, circuit exponent `rectOmega` is bounded above by tensor-rank exponent
`rectRankOmega`. -/
theorem rectOmega_le_rectRankOmega {F : Type*} [Field F] {γ₁ γ₂ γ₃ : ℝ}
    (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) :
    rectOmega F γ₁ γ₂ γ₃ ≤ rectRankOmega F γ₁ γ₂ γ₃ := by
  refine le_csInf ⟨γ₁ + γ₂ + γ₃, admissibleRectRankExponent_sum h₁ h₂ h₃⟩ fun τ hτ => ?_
  have hlb := max_pair_le_of_admissibleRectRankExponent hτ
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hε : 0 < δ / 4 := by linarith
  obtain ⟨c, hc, hR⟩ := hτ (δ / 4) hε
  set B : ℝ := max 2 (max ((max c 4) ^ (4 / δ)) 1)
  set N : ℕ := ⌈B⌉₊ + 1
  have hNB : B < (N : ℝ) := (Nat.le_ceil B).trans_lt (by simp [N])
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hNB
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := by linarith
    exact_mod_cast this.le
  have hN0 : (0 : ℝ) < N := by linarith
  have hpow_ge : max c 4 < (N : ℝ) ^ (δ / 4) := by
    have hmc : 0 < max c 4 := lt_of_lt_of_le hc (le_max_left _ _)
    have hpow : (max c 4) ^ (4 / δ) < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hNB
    calc max c 4 = ((max c 4) ^ (4 / δ)) ^ (δ / 4) := by
          rw [← Real.rpow_mul hmc.le, show (4 / δ) * (δ / 4) = 1 by field_simp, Real.rpow_one]
      _ < (N : ℝ) ^ (δ / 4) := Real.rpow_lt_rpow (by positivity) hpow hε
  obtain ⟨r, hr, hrank⟩ := hR N hN1
  have hrc : (r : ℝ) ≤ (N : ℝ) ^ (τ + δ / 2) := by
    calc (r : ℝ) ≤ c * (N : ℝ) ^ (τ + δ / 4) := hr
      _ ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (τ + δ / 4) := by
        gcongr; exact (le_max_left c 4).trans hpow_ge.le
      _ = (N : ℝ) ^ (τ + δ / 2) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
  have hdom : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ τ →
      ((⌈(N : ℝ) ^ a⌉₊ : ℝ) * (⌈(N : ℝ) ^ b⌉₊ : ℝ)) ≤ (N : ℝ) ^ (τ + δ / 2) := by
    intro a b ha hb hab
    have hca := ceil_rpow_le_two_mul' ha hN1
    have hcb := ceil_rpow_le_two_mul' hb hN1
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
      have h4' : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := (le_max_right c 4).trans hpow_ge.le
      have h1' : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := Real.one_le_rpow (by linarith) hε.le
      calc (4 : ℝ) ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) := by nlinarith
        _ = (N : ℝ) ^ (δ / 2) := by rw [← Real.rpow_add hN0]; congr 1; ring
    calc (⌈(N : ℝ) ^ a⌉₊ : ℝ) * (⌈(N : ℝ) ^ b⌉₊ : ℝ)
        ≤ (2 * (N : ℝ) ^ a) * (2 * (N : ℝ) ^ b) := by gcongr
      _ = 4 * ((N : ℝ) ^ a * (N : ℝ) ^ b) := by ring
      _ = 4 * (N : ℝ) ^ (a + b) := by rw [← Real.rpow_add hN0]
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ τ :=
        mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le (by linarith) hab)
          (by positivity) (by positivity)
      _ = (N : ℝ) ^ (τ + δ / 2) := by rw [← Real.rpow_add hN0, add_comm]
  have hadm := admissibleRectExponent_of_rank (K := F) (D := (N : ℝ)) (τ := τ + δ / 2)
    (by linarith) h₁ h₂ h₃ (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _) hrank hrc
    (hdom h₁ h₂ (le_max_left _ _ |>.trans hlb))
    (hdom h₂ h₃ ((le_max_left _ _ |>.trans (le_max_right _ _)).trans hlb))
    (hdom h₁ h₃ ((le_max_right _ _ |>.trans (le_max_right _ _)).trans hlb))
  exact (rectOmega_le_of_admissible hadm).trans_lt (by linarith)

/-- Tensoring / subadditivity of `rectRankOmega`:
`rectRankOmega F (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)` is at most
`rectRankOmega F a₁ a₂ a₃ + rectRankOmega F b₁ b₂ b₃`. -/
theorem rectRankOmega_add_le {F : Type*} [Field F] {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) :
    rectRankOmega F (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) ≤
      rectRankOmega F a₁ a₂ a₃ + rectRankOmega F b₁ b₂ b₃ := by
  have hstep : ∀ τ₁ τ₂, AdmissibleRectRankExponent F a₁ a₂ a₃ τ₁ →
      AdmissibleRectRankExponent F b₁ b₂ b₃ τ₂ →
      rectRankOmega F (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) ≤ τ₁ + τ₂ := by
    intro τ₁ τ₂ hτ₁ hτ₂
    refine rectRankOmega_le_of_admissible ?_
    intro ε hε
    obtain ⟨c₁, hc₁, hR₁⟩ := hτ₁ (ε / 2) (by linarith)
    obtain ⟨c₂, hc₂, hR₂⟩ := hτ₂ (ε / 2) (by linarith)
    refine ⟨c₁ * c₂, by positivity, fun n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨r₁, hr₁, hrank₁⟩ := hR₁ n hn
    obtain ⟨r₂, hr₂, hrank₂⟩ := hR₂ n hn
    have htp := Tensor.Rank.tprod hrank₁ hrank₂
    rw [Tensor.tprod_mm_mm] at htp
    have hmul : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        ⌈(n : ℝ) ^ (x + y)⌉₊ ≤ ⌈(n : ℝ) ^ x⌉₊ * ⌈(n : ℝ) ^ y⌉₊ := fun hx hy => by
      refine Nat.ceil_le.mpr ?_
      rw [Real.rpow_add hn0, Nat.cast_mul]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    have hsub : IsRestriction
        (Tensor.mm ⌈(n : ℝ) ^ (a₁ + b₁)⌉₊ ⌈(n : ℝ) ^ (a₂ + b₂)⌉₊ ⌈(n : ℝ) ^ (a₃ + b₃)⌉₊ :
          Tensor F _ _ _)
        (Tensor.mm (⌈(n : ℝ) ^ a₁⌉₊ * ⌈(n : ℝ) ^ b₁⌉₊) (⌈(n : ℝ) ^ a₂⌉₊ * ⌈(n : ℝ) ^ b₂⌉₊)
          (⌈(n : ℝ) ^ a₃⌉₊ * ⌈(n : ℝ) ^ b₃⌉₊)) := by
      let f₁ := Prod.map (Fin.castLE (hmul ha₁ hb₁)) (Fin.castLE (hmul ha₂ hb₂))
      let f₂ := Prod.map (Fin.castLE (hmul ha₂ hb₂)) (Fin.castLE (hmul ha₃ hb₃))
      let f₃ := Prod.map (Fin.castLE (hmul ha₁ hb₁)) (Fin.castLE (hmul ha₃ hb₃))
      refine ⟨Tensor.incl f₁, Tensor.incl f₂, (Tensor.incl f₃).transpose, ?_⟩
      funext ⟨i, j⟩ ⟨j', k⟩ ⟨i', k'⟩
      rw [restrict_incl_apply]
      simp [Tensor.mm_apply, f₁, f₂, f₃]
    refine ⟨r₁ * r₂, ?_, Tensor.Rank.of_isRestriction
      (hsub.trans (Tensor.isRestriction_of_reindex _ _ _ _)) htp⟩
    calc ((r₁ * r₂ : ℕ) : ℝ) = (r₁ : ℝ) * (r₂ : ℝ) := by push_cast; rfl
      _ ≤ (c₁ * (n : ℝ) ^ (τ₁ + ε / 2)) * (c₂ * (n : ℝ) ^ (τ₂ + ε / 2)) := by gcongr
      _ = c₁ * c₂ * ((n : ℝ) ^ (τ₁ + ε / 2) * (n : ℝ) ^ (τ₂ + ε / 2)) := by ring
      _ = c₁ * c₂ * (n : ℝ) ^ (τ₁ + τ₂ + ε) := by
        rw [← Real.rpow_add hn0]; congr 2; ring
  have h1 : ∀ τ₁, AdmissibleRectRankExponent F a₁ a₂ a₃ τ₁ →
      rectRankOmega F (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) - τ₁ ≤ rectRankOmega F b₁ b₂ b₃ := fun τ₁ hτ₁ =>
    le_csInf ⟨b₁ + b₂ + b₃, admissibleRectRankExponent_sum hb₁ hb₂ hb₃⟩ fun τ₂ hτ₂ => by
      linarith [hstep τ₁ τ₂ hτ₁ hτ₂]
  have h2 : rectRankOmega F (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) - rectRankOmega F b₁ b₂ b₃ ≤
      rectRankOmega F a₁ a₂ a₃ :=
    le_csInf ⟨a₁ + a₂ + a₃, admissibleRectRankExponent_sum ha₁ ha₂ ha₃⟩ fun τ₁ hτ₁ => by
      linarith [h1 τ₁ hτ₁]
  linarith

/-- Positive homogeneity upper bound for `rectRankOmega`:
`rectRankOmega F (s * γ₁) (s * γ₂) (s * γ₃) ≤ s * rectRankOmega F γ₁ γ₂ γ₃` for `0 < s`. -/
theorem rectRankOmega_smul_le {F : Type*} [Field F] {s γ₁ γ₂ γ₃ : ℝ}
    (hs : 0 < s) (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) :
    rectRankOmega F (s * γ₁) (s * γ₂) (s * γ₃) ≤ s * rectRankOmega F γ₁ γ₂ γ₃ := by
  have hstep : ∀ τ, AdmissibleRectRankExponent F γ₁ γ₂ γ₃ τ →
      rectRankOmega F (s * γ₁) (s * γ₂) (s * γ₃) ≤ s * τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := by
      have := max_pair_le_of_admissibleRectRankExponent hτ
      have : γ₁ + γ₂ ≤ τ := (le_max_left _ _).trans this
      linarith
    refine rectRankOmega_le_of_admissible ?_
    intro ε hε
    obtain ⟨c, hc, hR⟩ := hτ (ε / s) (div_pos hε hs)
    refine ⟨c * (2 : ℝ) ^ (τ + ε / s), by positivity, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    set m : ℕ := ⌈(n : ℝ) ^ s⌉₊
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ s := ceil_rpow_le_two_mul' hs.le hn
    obtain ⟨r, hr, hrank⟩ := hR m hm1
    have hle_m : ∀ {γ : ℝ}, 0 ≤ γ → ⌈(n : ℝ) ^ (s * γ)⌉₊ ≤ ⌈(m : ℝ) ^ γ⌉₊ := fun hγ => by
      refine Nat.ceil_mono ?_
      rw [Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hγ
    have hsub : IsRestriction
        (Tensor.mm ⌈(n : ℝ) ^ (s * γ₁)⌉₊ ⌈(n : ℝ) ^ (s * γ₂)⌉₊ ⌈(n : ℝ) ^ (s * γ₃)⌉₊ :
          Tensor F _ _ _)
        (Tensor.mm ⌈(m : ℝ) ^ γ₁⌉₊ ⌈(m : ℝ) ^ γ₂⌉₊ ⌈(m : ℝ) ^ γ₃⌉₊) := by
      let f₁ := Prod.map (Fin.castLE (hle_m h₁)) (Fin.castLE (hle_m h₂))
      let f₂ := Prod.map (Fin.castLE (hle_m h₂)) (Fin.castLE (hle_m h₃))
      let f₃ := Prod.map (Fin.castLE (hle_m h₁)) (Fin.castLE (hle_m h₃))
      refine ⟨Tensor.incl f₁, Tensor.incl f₂, (Tensor.incl f₃).transpose, ?_⟩
      funext ⟨i, j⟩ ⟨j', k⟩ ⟨i', k'⟩
      rw [restrict_incl_apply]
      simp [Tensor.mm_apply, f₁, f₂, f₃]
    refine ⟨r, ?_, Tensor.Rank.of_isRestriction hsub hrank⟩
    calc (r : ℝ) ≤ c * (m : ℝ) ^ (τ + ε / s) := hr
      _ ≤ c * (2 * (n : ℝ) ^ s) ^ (τ + ε / s) := by gcongr
      _ = c * (2 : ℝ) ^ (τ + ε / s) * ((n : ℝ) ^ s) ^ (τ + ε / s) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ = c * (2 : ℝ) ^ (τ + ε / s) * (n : ℝ) ^ (s * τ + ε) := by
        rw [← Real.rpow_mul hn0.le, mul_add, mul_div_cancel₀ _ hs.ne']
  have hdiv : rectRankOmega F (s * γ₁) (s * γ₂) (s * γ₃) / s ≤ rectRankOmega F γ₁ γ₂ γ₃ :=
    le_csInf ⟨γ₁ + γ₂ + γ₃, admissibleRectRankExponent_sum h₁ h₂ h₃⟩ fun τ hτ =>
      (div_le_iff₀ hs).mpr (by simpa [mul_comm] using hstep τ hτ)
  exact (div_le_iff₀ hs).mp hdiv |> fun h => by linarith

/-- From `Cslib.Tensor.exists_rank_mm_lt_rpow` (`Pass2026` / `OpenAI2026`), over any field of
characteristic zero, `rectRankOmega F 1 1 1 ≤ 9 / 4`. -/
theorem rectRankOmega_one_one_one_le_nine_quarters {F : Type*} [Field F] [CharZero F] :
    rectRankOmega F 1 1 1 ≤ 9 / 4 := by
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨v, r, hv, hr, hrank⟩ :=
    Cslib.Tensor.exists_rank_mm_lt_rpow (K := F) (τ := 9 / 4 + δ / 2) (by linarith)
  have hadm := admissibleRectRankExponent_of_rank (K := F) (D := (v : ℝ)) (γ₁ := 1) (γ₂ := 1)
    (γ₃ := 1) (τ := 9 / 4 + δ / 2) (by exact_mod_cast (by omega : 1 < v))
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by simp) hrank hr.le
  exact (rectRankOmega_le_of_admissible hadm).trans_lt (by linarith)

/-- Helper: substituting `mm p₁ p₂ p₃` for every scalar multiplication in a rank-`r` algorithm
for `mm a₁ a₂ a₃` yields a restriction from `dsum (Fin r) (mm p₁ p₂ p₃)` to
`mm (a₁ * p₁) (a₂ * p₂) (a₃ * p₃)`. -/
private theorem isRestriction_mm_mul_dsum {F : Type*} [CommRing F]
    {a₁ a₂ a₃ p₁ p₂ p₃ r : ℕ}
    (hr : Tensor.Rank r (Tensor.mm a₁ a₂ a₃ : Tensor F _ _ _)) :
    IsRestriction (Tensor.mm (a₁ * p₁) (a₂ * p₂) (a₃ * p₃) : Tensor F _ _ _)
      (Tensor.dsum fun _ : Fin r => (Tensor.mm p₁ p₂ p₃ : Tensor F _ _ _)) := by
  have h1 : IsRestriction (Tensor.tprod (Tensor.mm a₁ a₂ a₃ : Tensor F _ _ _)
      (Tensor.mm p₁ p₂ p₃))
      (Tensor.tprod (Tensor.unit r : Tensor F _ _ _) (Tensor.mm p₁ p₂ p₃)) :=
    IsRestriction.tprod hr (IsRestriction.refl _)
  have h2 : IsRestriction (Tensor.mm (a₁ * p₁) (a₂ * p₂) (a₃ * p₃) : Tensor F _ _ _)
      (Tensor.tprod (Tensor.mm a₁ a₂ a₃ : Tensor F _ _ _) (Tensor.mm p₁ p₂ p₃)) := by
    rw [Tensor.tprod_mm_mm]
    exact Tensor.isRestriction_of_reindex _ _ _ _
  have h3 : IsRestriction
      (Tensor.tprod (Tensor.unit r : Tensor F _ _ _) (Tensor.mm p₁ p₂ p₃))
      (Tensor.dsum fun _ : Fin r => (Tensor.mm p₁ p₂ p₃ : Tensor F _ _ _)) := by
    refine ⟨Tensor.incl id, Tensor.incl id, (Tensor.incl id).transpose, ?_⟩
    funext ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    rw [restrict_incl_apply]
    classical
    simp only [id_eq, Tensor.tprod_apply, Tensor.unit_apply, Tensor.dsum_apply]
    split_ifs <;> simp_all
  exact (h2.trans h1).trans h3

/-- Helper: `tpow s (dsum (Fin m) T)` admits a restriction from `dsum (Fin (m^s)) (tpow s T)`. -/
private theorem isRestriction_dsum_pow_tpow {F : Type*} [CommRing F]
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (m : ℕ) (T : Tensor F X Y Z) (s : ℕ) :
    IsRestriction
      (Tensor.dsum fun _ : Fin (m ^ s) => Tensor.tpow s T)
      (Tensor.tpow s (Tensor.dsum fun _ : Fin m => T)) := by
  classical
  let e : Fin (m ^ s) ≃ (Fin s → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let fX : Fin (m ^ s) × (Fin s → X) → (Fin s → Fin m × X) := fun p i => (e p.1 i, p.2 i)
  let fY : Fin (m ^ s) × (Fin s → Y) → (Fin s → Fin m × Y) := fun p i => (e p.1 i, p.2 i)
  let fZ : Fin (m ^ s) × (Fin s → Z) → (Fin s → Fin m × Z) := fun p i => (e p.1 i, p.2 i)
  refine ⟨Tensor.incl fX, Tensor.incl fY, (Tensor.incl fZ).transpose, ?_⟩
  funext ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
  rw [restrict_incl_apply]
  simp only [Tensor.tpow, Tensor.tprodPi_apply, Tensor.dsum_apply, fX, fY, fZ]
  by_cases habc : a = b ∧ b = c
  · rcases habc with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right habc]
    have hex : ∃ i : Fin s, ¬ (e a i = e b i ∧ e b i = e c i) := by
      by_contra hall
      push Not at hall
      have hab : e a = e b := funext fun i => (hall i).1
      have hbc : e b = e c := funext fun i => (hall i).2
      exact habc ⟨e.injective hab, e.injective hbc⟩
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact ite_eq_right hi

/-- Helper: `mm (p₁^s) (p₂^s) (p₃^s)` is a restriction of `tpow s (mm p₁ p₂ p₃)`. -/
private theorem isRestriction_mm_pow_tpow_rect {F : Type*} [CommRing F]
    (p₁ p₂ p₃ s : ℕ) :
    IsRestriction (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _)
      (Tensor.tpow s (Tensor.mm p₁ p₂ p₃)) := by
  induction s with
  | zero =>
    let e : Fin (p₁ ^ 0) × Fin (p₂ ^ 0) ≃ (Fin 0 → Fin p₁ × Fin p₂) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => (⟨0, by simp⟩, ⟨0, by simp⟩)
        left_inv := fun ⟨a, b⟩ => by
          have ha : 0 = a.val := by have := a.isLt; simp at this; omega
          have hb : 0 = b.val := by have := b.isLt; simp at this; omega
          exact Prod.ext (Fin.ext ha) (Fin.ext hb)
        right_inv := fun f => funext fun i => i.elim0 }
    let e₂ : Fin (p₂ ^ 0) × Fin (p₃ ^ 0) ≃ (Fin 0 → Fin p₂ × Fin p₃) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => (⟨0, by simp⟩, ⟨0, by simp⟩)
        left_inv := fun ⟨a, b⟩ => by
          have ha : 0 = a.val := by have := a.isLt; simp at this; omega
          have hb : 0 = b.val := by have := b.isLt; simp at this; omega
          exact Prod.ext (Fin.ext ha) (Fin.ext hb)
        right_inv := fun f => funext fun i => i.elim0 }
    let e₃ : Fin (p₁ ^ 0) × Fin (p₃ ^ 0) ≃ (Fin 0 → Fin p₁ × Fin p₃) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => (⟨0, by simp⟩, ⟨0, by simp⟩)
        left_inv := fun ⟨a, b⟩ => by
          have ha : 0 = a.val := by have := a.isLt; simp at this; omega
          have hb : 0 = b.val := by have := b.isLt; simp at this; omega
          exact Prod.ext (Fin.ext ha) (Fin.ext hb)
        right_inv := fun f => funext fun i => i.elim0 }
    refine ⟨Tensor.incl e, Tensor.incl e₂, (Tensor.incl e₃).transpose, ?_⟩
    funext ⟨a, b⟩ ⟨b', c⟩ ⟨a', c'⟩
    rw [restrict_incl_apply]
    simp only [Tensor.mm_apply, Tensor.tpow, Tensor.tprodPi_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    have ha : a = a' := Fin.ext (by
      have h1 := a.isLt; have h2 := a'.isLt; simp at h1 h2; omega)
    have hb : b = b' := Fin.ext (by
      have h1 := b.isLt; have h2 := b'.isLt; simp at h1 h2; omega)
    have hc : c = c' := Fin.ext (by
      have h1 := c.isLt; have h2 := c'.isLt; simp at h1 h2; omega)
    rw [ite_eq_left ⟨ha, hb, hc⟩]
  | succ s ih =>
    have h1 : IsRestriction (Tensor.mm (p₁ ^ (s + 1)) (p₂ ^ (s + 1)) (p₃ ^ (s + 1)) :
        Tensor F _ _ _)
        (Tensor.tprod (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s)) (Tensor.mm p₁ p₂ p₃)) := by
      rw [pow_succ, pow_succ, pow_succ, Tensor.tprod_mm_mm]
      exact Tensor.isRestriction_of_reindex _ _ _ _
    have h2 : IsRestriction
        (Tensor.tprod (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _)
          (Tensor.mm p₁ p₂ p₃))
        (Tensor.tprod (Tensor.tpow s (Tensor.mm p₁ p₂ p₃)) (Tensor.mm p₁ p₂ p₃)) :=
      IsRestriction.tprod ih (IsRestriction.refl _)
    have h3 : IsRestriction
        (Tensor.tprod (Tensor.tpow s (Tensor.mm p₁ p₂ p₃) : Tensor F _ _ _)
          (Tensor.mm p₁ p₂ p₃))
        (Tensor.tpow (s + 1) (Tensor.mm p₁ p₂ p₃)) := by
      let split {α : Type} : (Fin s → α) × α ≃ (Fin (s + 1) → α) :=
        { toFun := fun ⟨f, a⟩ => Fin.snoc f a
          invFun := fun g => (Fin.init g, g (Fin.last s))
          left_inv := fun ⟨f, a⟩ => Prod.ext (by ext i; simp [Fin.init, Fin.snoc]) (by simp)
          right_inv := fun g => Fin.snoc_init_self g }
      refine ⟨Tensor.incl split, Tensor.incl split, (Tensor.incl split).transpose, ?_⟩
      funext ⟨fx, x⟩ ⟨fy, y⟩ ⟨fz, z⟩
      rw [restrict_incl_apply]
      simp only [Tensor.tprod_apply, Tensor.tpow, Tensor.tprodPi_apply, Fin.prod_univ_castSucc,
        split, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
    exact (h1.trans h2).trans h3

/-- **Rectangular Schönhage Asymptotic Sum Inequality**: if `m` independent copies of
`mm p₁ p₂ p₃` (with `D ^ γᵢ ≤ pᵢ`, `D > 1`) admit a degeneration of border rank `R` over a field
of characteristic zero, then `m * D ^ (rectRankOmega F γ₁ γ₂ γ₃) ≤ R`. -/
theorem rectRankOmega_le_of_isDegen_dsum {F : Type*} [Field F] [CharZero F]
    {h m R p₁ p₂ p₃ : ℕ} {D γ₁ γ₂ γ₃ : ℝ}
    (hm : 1 ≤ m) (hR : 1 ≤ R) (hD : 1 < D)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃)
    (hp₁ : D ^ γ₁ ≤ p₁) (hp₂ : D ^ γ₂ ≤ p₂) (hp₃ : D ^ γ₃ ≤ p₃)
    (hdeg : IsDegen h (Tensor.dsum fun _ : Fin m =>
      (Tensor.mm p₁ p₂ p₃ : Tensor F _ _ _)) (Tensor.unit R)) :
    (m : ℝ) * D ^ (rectRankOmega F γ₁ γ₂ γ₃) ≤ R := by
  set τ : ℝ := rectRankOmega F γ₁ γ₂ γ₃
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ_ge : max (γ₁ + γ₂) (max (γ₂ + γ₃) (γ₁ + γ₃)) ≤ τ :=
    max_pair_le_rectRankOmega hγ₁ hγ₂ hγ₃
  have hτ0 : 0 ≤ τ := le_trans (by linarith) ((le_max_left _ _).trans hτ_ge)
  obtain ⟨degB, hbini⟩ := hdeg.exists_rank_tpow
  have hrank_dsum : ∀ s : ℕ, Tensor.Rank ((degB * s + 1) * R ^ s)
      (Tensor.dsum fun _ : Fin (m ^ s) =>
        (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _)) := fun s =>
    Tensor.Rank.of_isRestriction
      ((IsRestriction.dsum fun _ => isRestriction_mm_pow_tpow_rect p₁ p₂ p₃ s).trans
        (isRestriction_dsum_pow_tpow m _ s)) (hbini s)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.cast_one, one_mul]
    by_contra hlt
    push Not at hlt
    have hlogR : Real.log (R : ℝ) / Real.log D < τ :=
      (div_lt_iff₀ hlogD).mpr (by
        have := Real.log_lt_log hR0 hlt
        rwa [Real.log_rpow hD0] at this)
    set σ : ℝ := (Real.log (R : ℝ) / Real.log D + τ) / 2
    have hσlt : σ < τ := by dsimp only [σ]; linarith
    have hRlt : (R : ℝ) < D ^ σ := by
      have : Real.log (R : ℝ) < σ * Real.log D :=
        (div_lt_iff₀ hlogD).mp (by dsimp only [σ]; linarith)
      rw [← Real.log_lt_log_iff hR0 (Real.rpow_pos_of_pos hD0 _), Real.log_rpow hD0]
      exact this
    have hratio : (R : ℝ) / D ^ σ < 1 := (div_lt_one (Real.rpow_pos_of_pos hD0 _)).mpr hRlt
    have htend : Filter.Tendsto (fun s : ℕ => ((degB * s + 1 : ℕ) : ℝ) * ((R : ℝ) / D ^ σ) ^ s)
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hR0.le (by positivity))
        hratio
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR0.le (by positivity)) hratio
      have h3 : (fun s : ℕ => ((degB * s + 1 : ℕ) : ℝ) * ((R : ℝ) / D ^ σ) ^ s) =
          (fun s : ℕ => (degB : ℝ) * ((s : ℝ) ^ 1 * ((R : ℝ) / D ^ σ) ^ s) +
            1 * ((R : ℝ) / D ^ σ) ^ s) := by
        ext s; push_cast; ring
      rw [h3]
      simpa using (h1.const_mul (degB : ℝ)).add (h2.const_mul (1 : ℝ))
    obtain ⟨s, hsle, hs1⟩ := ((htend.eventually (gt_mem_nhds one_pos)).and
      (Filter.eventually_ge_atTop 1)).exists
    have hrank1 : Tensor.Rank ((degB * s + 1) * R ^ s)
        (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _) := by
      have hsub : IsRestriction (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _)
          (Tensor.dsum fun _ : Fin (1 ^ s) =>
            (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _)) := by
        let i0 : Fin (1 ^ s) := ⟨0, by simp⟩
        refine ⟨Tensor.incl (fun x => (i0, x)), Tensor.incl (fun y => (i0, y)),
          (Tensor.incl (fun z => (i0, z))).transpose, ?_⟩
        funext x y z
        rw [restrict_incl_apply]
        simp [Tensor.dsum_apply]
      exact Tensor.Rank.of_isRestriction hsub (hrank_dsum s)
    have hrDs : (((degB * s + 1) * R ^ s : ℕ) : ℝ) ≤ (D ^ s) ^ σ := by
      have hDs : (D ^ s) ^ σ = (D ^ σ) ^ s := by
        rw [← Real.rpow_natCast D s, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
          Real.rpow_natCast]
      rw [hDs]
      have hpos : 0 < (D ^ σ) ^ s := pow_pos (Real.rpow_pos_of_pos hD0 _) s
      have hmul : ((degB * s + 1 : ℕ) : ℝ) * (R : ℝ) ^ s / (D ^ σ) ^ s ≤ 1 := by
        rw [mul_div_assoc, ← div_pow]
        exact hsle.le
      have hle' := (div_le_one hpos).mp hmul
      simpa only [Nat.cast_mul, Nat.cast_pow] using hle'
    have hadm := admissibleRectRankExponent_of_rank (K := F) (D := D ^ s) (τ := σ)
      (one_lt_pow₀ hD (by omega)) hγ₁ hγ₂ hγ₃
      (by
        rw [← Real.rpow_natCast D s, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
          Real.rpow_natCast]
        push_cast; exact pow_le_pow_left₀ (by positivity) hp₁ s)
      (by
        rw [← Real.rpow_natCast D s, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
          Real.rpow_natCast]
        push_cast; exact pow_le_pow_left₀ (by positivity) hp₂ s)
      (by
        rw [← Real.rpow_natCast D s, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
          Real.rpow_natCast]
        push_cast; exact pow_le_pow_left₀ (by positivity) hp₃ s)
      hrank1 hrDs
    exact absurd (rectRankOmega_le_of_admissible hadm) (not_le.mpr hσlt)
  · have hm1R : (1 : ℝ) < m := by exact_mod_cast hm2
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1R
    by_contra hlt
    push Not at hlt
    rcases lt_or_eq_of_le hτ0 with hτ_pos | hτ_zero
    · have hlog_lt : Real.log (R : ℝ) < Real.log (m : ℝ) + τ * Real.log D := by
        have := Real.log_lt_log hR0 hlt
        rwa [Real.log_mul hm0.ne' (Real.rpow_pos_of_pos hD0 _).ne', Real.log_rpow hD0] at this
      set gap : ℝ := Real.log (m : ℝ) + τ * Real.log D - Real.log (R : ℝ)
      have hgap : 0 < gap := by linarith
      set α : ℝ := τ + min 1 (τ * gap / (2 * (Real.log (R : ℝ) + τ * Real.log D + 1)))
      have hα_gt : τ < α := by
        have hnum : 0 < τ * gap := mul_pos hτ_pos hgap
        have hden : 0 < 2 * (Real.log (R : ℝ) + τ * Real.log D + 1) := by
          have : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
          linarith [mul_pos hτ_pos hlogD]
        have : 0 < min 1 (τ * gap / (2 * (Real.log (R : ℝ) + τ * Real.log D + 1))) :=
          lt_min one_pos (div_pos hnum hden)
        linarith
      have hα_pos : 0 < α := hτ_pos.trans hα_gt
      have hα_lt : Real.log (R : ℝ) / (Real.log (m : ℝ) / α + Real.log D) < τ := by
        have hden_pos : 0 < Real.log (m : ℝ) / α + Real.log D := by positivity
        rw [div_lt_iff₀ hden_pos]
        have hdiff : α - τ ≤ τ * gap / (2 * (Real.log (R : ℝ) + τ * Real.log D + 1)) := by
          simp only [α, add_sub_cancel_left]; exact min_le_right _ _
        have hRnonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
        have hden2 : 0 < Real.log (R : ℝ) + τ * Real.log D + 1 := by
          linarith [mul_pos hτ_pos hlogD]
        have hprod : (α - τ) * Real.log (R : ℝ) < τ * gap := by
          have h1 : (α - τ) * Real.log (R : ℝ) ≤
              (τ * gap / (2 * (Real.log (R : ℝ) + τ * Real.log D + 1))) * Real.log (R : ℝ) :=
            mul_le_mul_of_nonneg_right hdiff hRnonneg
          have h2 : Real.log (R : ℝ) < 2 * (Real.log (R : ℝ) + τ * Real.log D + 1) := by
            linarith [mul_pos hτ_pos hlogD]
          have h3 : (τ * gap / (2 * (Real.log (R : ℝ) + τ * Real.log D + 1))) *
              Real.log (R : ℝ) < τ * gap := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            nlinarith [mul_pos hτ_pos hgap]
          exact h1.trans_lt h3
        have hkey : α * Real.log (R : ℝ) < τ * Real.log (m : ℝ) + α * τ * Real.log D := by
          have hgap_eq : Real.log (m : ℝ) = gap + Real.log (R : ℝ) - τ * Real.log D := by
            simp only [gap]; ring
          nlinarith [hprod, hgap_eq, mul_pos (sub_pos.mpr hα_gt) (mul_pos hτ_pos hlogD)]
        calc Real.log (R : ℝ) < (τ * Real.log (m : ℝ) + τ * Real.log D * α) / α := by
              rw [lt_div_iff₀ hα_pos]; linarith
          _ = τ * (Real.log (m : ℝ) / α + Real.log D) := by field_simp
      have hne : { σ : ℝ | AdmissibleRectRankExponent F γ₁ γ₂ γ₃ σ }.Nonempty :=
        ⟨γ₁ + γ₂ + γ₃, admissibleRectRankExponent_sum hγ₁ hγ₂ hγ₃⟩
      obtain ⟨σ₀, hσ₀, hσ₀α⟩ := exists_lt_of_csInf_lt hne hα_gt
      obtain ⟨c, hc, hRc⟩ := hσ₀ (α - σ₀) (by linarith)
      have hRc' : ∀ N : ℕ, 1 ≤ N → ∃ r : ℕ, (r : ℝ) ≤ c * (N : ℝ) ^ α ∧
          Tensor.Rank r (Tensor.mm ⌈(N : ℝ) ^ γ₁⌉₊ ⌈(N : ℝ) ^ γ₂⌉₊ ⌈(N : ℝ) ^ γ₃⌉₊ :
            Tensor F _ _ _) := fun N hN => by
        simpa only [add_sub_cancel] using hRc N hN
      set τ' : ℝ := (Real.log (R : ℝ) / (Real.log (m : ℝ) / α + Real.log D) + τ) / 2
      have hτ'_lt : τ' < τ := by dsimp only [τ']; linarith
      have hτ'_gt : Real.log (R : ℝ) / (Real.log (m : ℝ) / α + Real.log D) < τ' := by
        dsimp only [τ']; linarith
      have hτ'_pos : 0 < τ' :=
        lt_of_le_of_lt (div_nonneg (Real.log_nonneg (by exact_mod_cast hR)) (by positivity)) hτ'_gt
      set base : ℝ := (m : ℝ) ^ (1 / α) * D
      have hbase1 : 1 < base := by
        have hm_pow : 1 < (m : ℝ) ^ (1 / α) := Real.one_lt_rpow hm1R (by positivity)
        nlinarith
      have hlog_base : Real.log base = Real.log (m : ℝ) / α + Real.log D := by
        rw [Real.log_mul (by positivity) hD0.ne', Real.log_rpow hm0, one_div, div_eq_inv_mul]
      have hR_lt_base : (R : ℝ) < base ^ τ' := by
        rw [← Real.log_lt_log_iff hR0 (Real.rpow_pos_of_pos (by linarith) _),
          Real.log_rpow (by linarith), hlog_base]
        exact (div_lt_iff₀ (by rw [← hlog_base]; exact Real.log_pos hbase1)).mp hτ'_gt
      set κ : ℝ := (R : ℝ) / base ^ τ'
      have hκ_lt : κ < 1 := (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mpr hR_lt_base
      have hκ_nn : 0 ≤ κ := div_nonneg hR0.le (by positivity)
      set C0 : ℝ := 2 * c ^ (1 / α)
      have hC0_pos : 0 < C0 := by positivity
      have htend_N : Filter.Tendsto (fun s : ℕ => ((m : ℝ) ^ (1 / α)) ^ s)
          Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hm1R (by positivity))
      have htend_ratio : Filter.Tendsto
          (fun s : ℕ => C0 ^ τ' * ((degB * s + 1 : ℕ) : ℝ) * κ ^ s) Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hκ_nn hκ_lt
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nn hκ_lt
        have heq : (fun s : ℕ => C0 ^ τ' * ((degB * s + 1 : ℕ) : ℝ) * κ ^ s) =
            (fun s : ℕ => (C0 ^ τ' * (degB : ℝ)) * ((s : ℝ) ^ 1 * κ ^ s) +
              C0 ^ τ' * κ ^ s) := by ext s; push_cast; ring
        rw [heq]
        simpa using (h1.const_mul _).add (h2.const_mul _)
      obtain ⟨s, ⟨hs1, hsN⟩, hsratio⟩ :=
        (((Filter.eventually_ge_atTop 1).and
          (htend_N.eventually (Filter.eventually_ge_atTop C0))).and
          (htend_ratio.eventually (gt_mem_nhds one_pos))).exists
      set X : ℝ := ((m : ℝ) ^ s / c) ^ (1 / α)
      have hX_eq : X = ((m : ℝ) ^ (1 / α)) ^ s / c ^ (1 / α) := by
        dsimp only [X]
        rw [Real.div_rpow (by positivity) hc.le, ← Real.rpow_natCast (m : ℝ) s,
          ← Real.rpow_mul hm0.le, mul_comm, Real.rpow_mul hm0.le, Real.rpow_natCast]
      have hX_ge2 : 2 ≤ X := by
        rw [hX_eq, le_div_iff₀ (by positivity)]
        linarith
      set N : ℕ := ⌊X⌋₊
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
      have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      have hN_ge : X / 2 ≤ (N : ℝ) := by
        have hltX : X - 1 < (N : ℝ) := Nat.sub_one_lt_floor X
        linarith
      obtain ⟨rN, hrN, hrankN⟩ := hRc' N hN1
      have hrN_le_ms : rN ≤ m ^ s := by
        have hRle : (rN : ℝ) ≤ (m : ℝ) ^ s := by
          calc (rN : ℝ) ≤ c * (N : ℝ) ^ α := hrN
            _ ≤ c * X ^ α := by gcongr
            _ = c * ((m : ℝ) ^ s / c) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
            _ = (m : ℝ) ^ s := mul_div_cancel₀ _ hc.ne'
        exact_mod_cast hRle
      have hrank_prod : Tensor.Rank ((degB * s + 1) * R ^ s)
          (Tensor.mm (⌈(N : ℝ) ^ γ₁⌉₊ * p₁ ^ s) (⌈(N : ℝ) ^ γ₂⌉₊ * p₂ ^ s)
            (⌈(N : ℝ) ^ γ₃⌉₊ * p₃ ^ s) : Tensor F _ _ _) :=
        Tensor.Rank.of_isRestriction
          ((isRestriction_mm_mul_dsum hrankN).trans
            (Tensor.isRestriction_dsum_const_of_card_le (by simpa using hrN_le_ms) _))
          (hrank_dsum s)
      set D' : ℝ := (N : ℝ) * D ^ s
      have hD'1 : 1 < D' := by
        have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have hDs1 : 1 < D ^ s := one_lt_pow₀ hD (by omega)
        nlinarith
      have hD'_ge : base ^ s / C0 ≤ D' := by
        have hbase_s : base ^ s = ((m : ℝ) ^ (1 / α)) ^ s * D ^ s := mul_pow _ _ s
        rw [hbase_s, show C0 = 2 * c ^ (1 / α) from rfl]
        have hN_ge' : ((m : ℝ) ^ (1 / α)) ^ s / (2 * c ^ (1 / α)) ≤ (N : ℝ) := by
          rw [hX_eq, div_div, mul_comm (c ^ (1 / α)) 2] at hN_ge
          exact hN_ge
        calc ((m : ℝ) ^ (1 / α)) ^ s * D ^ s / (2 * c ^ (1 / α))
            = (((m : ℝ) ^ (1 / α)) ^ s / (2 * c ^ (1 / α))) * D ^ s := by ring
          _ ≤ (N : ℝ) * D ^ s := by gcongr
      have hr_le_D' : (((degB * s + 1) * R ^ s : ℕ) : ℝ) ≤ D' ^ τ' := by
        have hbase_pos : 0 < (base ^ τ') ^ s := pow_pos (Real.rpow_pos_of_pos (by linarith) _) s
        have h1 : ((degB * s + 1 : ℕ) : ℝ) * (R : ℝ) ^ s ≤ (base ^ τ') ^ s / C0 ^ τ' := by
          rw [le_div_iff₀ (by positivity)]
          have h2 : C0 ^ τ' * ((degB * s + 1 : ℕ) : ℝ) * ((R : ℝ) / base ^ τ') ^ s ≤ 1 :=
            hsratio.le
          rw [div_pow, mul_div_assoc', div_le_one hbase_pos] at h2
          linarith
        have h2 : (base ^ τ') ^ s / C0 ^ τ' = (base ^ s / C0) ^ τ' := by
          rw [Real.div_rpow (by positivity) hC0_pos.le, ← Real.rpow_natCast base s,
            ← Real.rpow_mul (by linarith), mul_comm, Real.rpow_mul (by linarith),
            Real.rpow_natCast]
        have hfin := h1.trans (h2 ▸ Real.rpow_le_rpow (by positivity) hD'_ge hτ'_pos.le)
        simpa only [Nat.cast_mul, Nat.cast_pow] using hfin
      have hdim_ge : ∀ {p : ℕ} {γ : ℝ}, 0 ≤ γ → D ^ γ ≤ p →
          D' ^ γ ≤ ((⌈(N : ℝ) ^ γ⌉₊ * p ^ s : ℕ) : ℝ) := fun {p} {γ} hγ hp => by
        rw [show D' = (N : ℝ) * D ^ s from rfl, Real.mul_rpow (by positivity) (by positivity)]
        push_cast
        have hps : (D ^ s) ^ γ ≤ (p : ℝ) ^ s := by
          rw [← Real.rpow_natCast D s, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
            Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) hp s
        exact mul_le_mul (Nat.le_ceil _) hps (by positivity) (by positivity)
      have hadm := admissibleRectRankExponent_of_rank (K := F) (D := D') (τ := τ') hD'1
        hγ₁ hγ₂ hγ₃ (hdim_ge hγ₁ hp₁) (hdim_ge hγ₂ hp₂) (hdim_ge hγ₃ hp₃) hrank_prod hr_le_D'
      exact absurd (rectRankOmega_le_of_admissible hadm) (not_le.mpr hτ'_lt)
    · rw [← hτ_zero, Real.rpow_zero, mul_one] at hlt
      have hml : ∀ s : ℕ, m ^ s ≤ (degB * s + 1) * R ^ s := by
        intro s
        have hp1 : 1 ≤ p₁ := by
          have : (1 : ℝ) ≤ p₁ := (Real.one_le_rpow hD.le hγ₁).trans hp₁
          exact_mod_cast this
        have hp2 : 1 ≤ p₂ := by
          have : (1 : ℝ) ≤ p₂ := (Real.one_le_rpow hD.le hγ₂).trans hp₂
          exact_mod_cast this
        have hp3 : 1 ≤ p₃ := by
          have : (1 : ℝ) ≤ p₃ := (Real.one_le_rpow hD.le hγ₃).trans hp₃
          exact_mod_cast this
        have hu : Tensor.Rank ((degB * s + 1) * R ^ s) (Tensor.unit (m ^ s) : Tensor F _ _ _) := by
          have h1 : IsRestriction (Tensor.unit (m ^ s) : Tensor F _ _ _)
              (Tensor.dsum fun _ : Fin (m ^ s) =>
                (Tensor.mm (p₁ ^ s) (p₂ ^ s) (p₃ ^ s) : Tensor F _ _ _)) := by
            let x0 : Fin (p₁ ^ s) × Fin (p₂ ^ s) := (⟨0, pow_pos hp1 s⟩, ⟨0, pow_pos hp2 s⟩)
            let y0 : Fin (p₂ ^ s) × Fin (p₃ ^ s) := (⟨0, pow_pos hp2 s⟩, ⟨0, pow_pos hp3 s⟩)
            let z0 : Fin (p₁ ^ s) × Fin (p₃ ^ s) := (⟨0, pow_pos hp1 s⟩, ⟨0, pow_pos hp3 s⟩)
            refine ⟨Tensor.incl (fun i => (i, x0)), Tensor.incl (fun i => (i, y0)),
              (Tensor.incl (fun i => (i, z0))).transpose, ?_⟩
            funext a b c
            rw [restrict_incl_apply]
            simp [Tensor.unit_apply, Tensor.dsum_apply, Tensor.mm_apply, x0, y0, z0]
          exact Tensor.Rank.of_isRestriction h1 (hrank_dsum s)
        obtain ⟨α, β, γ, hid⟩ := hu
        have hsurj : Function.Surjective γ.mulVecLin := by
          have hbasis : ∀ i : Fin (m ^ s),
              Pi.single i (1 : F) ∈ LinearMap.range γ.mulVecLin := fun i => by
            let A : Fin (m ^ s) → F := Pi.single i 1
            refine ⟨fun ν => (α *ᵥ A) ν * (β *ᵥ A) ν, ?_⟩
            funext j
            have h := congrFun (congrArg (fun T : Tensor F _ _ _ => T.bil A A) hid) j
            simp only [bil_restrict] at h
            have hunit : ∀ {n : ℕ} (u w : Fin n → F) (ν : Fin n),
                (unit n : Tensor F _ _ _).bil u w ν = u ν * w ν := fun u w ν => by
              simp [Tensor.bil, unit_apply, ite_and, ite_mul, Finset.sum_ite_eq']
            have hfun : (unit ((degB * s + 1) * R ^ s) : Tensor F _ _ _).bil (α *ᵥ A) (β *ᵥ A) =
                fun ν => (α *ᵥ A) ν * (β *ᵥ A) ν := funext (hunit _ _)
            rw [hfun] at h
            rw [Matrix.mulVecLin_apply]
            have hjj : (γ *ᵥ fun ν => (α *ᵥ A) ν * (β *ᵥ A) ν) j = A j * A j := by
              simpa [hunit] using h
            rw [hjj]
            by_cases hji : j = i <;> simp [A, hji]
          intro y
          have hy : y = ∑ i : Fin (m ^ s), y i • Pi.single i (1 : F) := by
            funext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hy]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)
        simpa [Module.finrank_pi, Fintype.card_fin] using
          LinearMap.finrank_le_finrank_of_surjective hsurj
      have hrat : (R : ℝ) / m < 1 := (div_lt_one hm0).mpr hlt
      have htend : Filter.Tendsto (fun s : ℕ => ((degB * s + 1 : ℕ) : ℝ) * ((R : ℝ) / m) ^ s)
          Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hrat
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrat
        have heq : (fun s : ℕ => ((degB * s + 1 : ℕ) : ℝ) * ((R : ℝ) / m) ^ s) =
            (fun s : ℕ => (degB : ℝ) * ((s : ℝ) ^ 1 * ((R : ℝ) / m) ^ s) +
              ((R : ℝ) / m) ^ s) := by ext s; push_cast; ring
        rw [heq]
        simpa using (h1.const_mul (degB : ℝ)).add h2
      obtain ⟨s, hs⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
      have hms : ((m ^ s : ℕ) : ℝ) ≤ ((degB * s + 1 : ℕ) : ℝ) * (R : ℝ) ^ s := by
        exact_mod_cast hml s
      have hmsp : (0 : ℝ) < (m : ℝ) ^ s := pow_pos hm0 s
      have hdiv1 : (1 : ℝ) ≤ ((degB * s + 1 : ℕ) : ℝ) * ((R : ℝ) / m) ^ s := by
        rw [div_pow, mul_div_assoc', le_div_iff₀ hmsp, one_mul]
        simpa using hms
      linarith

end RankExponentTheory

end Papers.arxiv_2511_04775
