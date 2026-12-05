module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.GeneratingFunctions

import Mathlib.Tactic.Ring

/-!
# Bivariate Specialization at `z = 1` and Step-Series Reductions

This module develops the formal bivariate specialization `evalZOne` (`z = 1`) on bivariate power
series `G ∈ (R⟦X⟧)⟦X⟧` satisfying polynomial-in-`z` coefficient bounds (`HasPolyXCoeffs`), the
shifted univariate lift `shiftF`, and singleton/first-coordinate step-series reductions used to
apply Lagrange inversion to an auxiliary variable `z` in the proof of `\label{thm:main}` of Jun
Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`).

## Main declarations

- `Papers.arxiv_2501_01152.HasPolyXCoeffs`, `Papers.arxiv_2501_01152.evalZOne`: finitary `z`-sum
  condition and specialization at `z = 1` on `(R⟦X⟧)⟦X⟧`, together with ring/power/substitution
  homomorphism properties.
- `Papers.arxiv_2501_01152.shiftF`: bivariate lift $F(x^a z^s)$ (handling $s = 0$ and $s \ge 1$
  uniformly) and its evaluation under `evalZOne`.
- `Papers.arxiv_2501_01152.bivariateStepSeries_singleton`,
  `Papers.arxiv_2501_01152.univarStepSeries_singleton`,
  `Papers.arxiv_2501_01152.one_add_mul_evalOuter_of_fst_eq_one`: closed-form reductions of
  step-set generating series.

## Source correspondence

- `main.tex`, Section 2, proof of `\label{thm:main}` (lines
  152–190): auxiliary variable `z` lift $\overline{P}(x, z)$ and specialization $\widetilde{P}(x) =
  \overline{P}(x, 1)$.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Specialization at `z = 1` for bivariate formal power series -/

section EvalZOne

private lemma coeff_subst_eq_sum_range_local {R : Type*} [CommRing R] (F : R⟦X⟧) {y : R⟦X⟧}
    (hy0 : PowerSeries.constantCoeff y = 0) (m : ℕ) :
    PowerSeries.coeff m (F.subst y) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k F * PowerSeries.coeff m (y ^ k) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hy0)]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
  by_contra hge
  have hlt : (m : ℕ∞) < (y ^ k).order :=
    (Nat.cast_lt.mpr (by omega : m < k)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hy0)
  rw [PowerSeries.coeff_of_lt_order m hlt, smul_zero] at hk
  exact hk rfl

private lemma constantCoeff_subst_zero_eq {R : Type*} [CommRing R] (f : R⟦X⟧) {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (f.subst a) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range_local f ha 0,
    Finset.range_one, Finset.sum_singleton, pow_zero, PowerSeries.coeff_one,
    ite_eq_left (rfl : (0 : ℕ) = 0), mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Predicate on `G : (R⟦X⟧)⟦X⟧` asserting that for each inner `x`-degree `n`, only finitely many
outer `z`-degrees `m` have nonzero `[x^n][z^m] G`, so specialization at `z = 1` is summable. -/
def HasPolyXCoeffs {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) : Prop :=
  ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m G) = 0

/-- Explicit unfolding of `HasPolyXCoeffs`. -/
theorem HasPolyXCoeffs_def {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) :
    HasPolyXCoeffs G ↔
      ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m G) = 0 := by rfl

/-- Specialization of a bivariate power series `G ∈ (R⟦X⟧)⟦X⟧` at the outer variable `z = 1`. -/
noncomputable def evalZOne {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ᶠ m : ℕ, PowerSeries.coeff n (PowerSeries.coeff m G)

/-- Explicit unfolding of `evalZOne`. -/
theorem evalZOne_def {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) :
    evalZOne G = PowerSeries.mk fun n ↦ ∑ᶠ m : ℕ, PowerSeries.coeff n (PowerSeries.coeff m G) := by
  rfl

/-- Finite-range formula for `coeff n (evalZOne G)` when `[x^n][z^m] G = 0` for all `m ≥ M`. -/
theorem coeff_evalZOne_eq_sum {R : Type*} [CommRing R] {G : (R⟦X⟧)⟦X⟧}
    {n M : ℕ} (hM : ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m G) = 0) :
    PowerSeries.coeff n (evalZOne G) =
      ∑ m ∈ Finset.range M, PowerSeries.coeff n (PowerSeries.coeff m G) := by
  rw [evalZOne_def, PowerSeries.coeff_mk]
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hm ⊢
  by_contra hge
  exact hm (hM m (not_lt.mp hge))

/-- `HasPolyXCoeffs` and `evalZOne` for `1`. -/
theorem hasPolyXCoeffs_and_evalZOne_one {R : Type*} [CommRing R] :
    HasPolyXCoeffs (1 : (R⟦X⟧)⟦X⟧) ∧ evalZOne (1 : (R⟦X⟧)⟦X⟧) = 1 :=
  ⟨fun _ ↦ ⟨1, fun m hm ↦ by simp [PowerSeries.coeff_one, show m ≠ 0 by omega]⟩, by
    ext n; rw [coeff_evalZOne_eq_sum (M := 1) fun m hm ↦ by
      simp [PowerSeries.coeff_one, show m ≠ 0 by omega]]; simp⟩

/-- `HasPolyXCoeffs` and `evalZOne` for a constant series `PowerSeries.C f`. -/
theorem hasPolyXCoeffs_and_evalZOne_C {R : Type*} [CommRing R] (f : R⟦X⟧) :
    HasPolyXCoeffs (PowerSeries.C f) ∧ evalZOne (PowerSeries.C f) = f :=
  ⟨fun _ ↦ ⟨1, fun m hm ↦ by simp [PowerSeries.coeff_C, show m ≠ 0 by omega]⟩, by
    ext n; rw [coeff_evalZOne_eq_sum (M := 1) fun m hm ↦ by
      simp [PowerSeries.coeff_C, show m ≠ 0 by omega]]; simp⟩

/-- `HasPolyXCoeffs` and `evalZOne` for the outer indeterminate `X`. -/
theorem hasPolyXCoeffs_and_evalZOne_X {R : Type*} [CommRing R] :
    HasPolyXCoeffs (PowerSeries.X : (R⟦X⟧)⟦X⟧) ∧ evalZOne (PowerSeries.X : (R⟦X⟧)⟦X⟧) = 1 :=
  ⟨fun _ ↦ ⟨2, fun m hm ↦ by simp [PowerSeries.coeff_X, show m ≠ 1 by omega]⟩, by
    ext n; rw [coeff_evalZOne_eq_sum (M := 2) fun m hm ↦ by
      simp [PowerSeries.coeff_X, show m ≠ 1 by omega]]
    simp [Finset.sum_range_succ, PowerSeries.coeff_one]⟩

/-- `HasPolyXCoeffs` and `evalZOne` are preserved under addition. -/
theorem hasPolyXCoeffs_and_evalZOne_add {R : Type*} [CommRing R] {G H : (R⟦X⟧)⟦X⟧}
    (hG : HasPolyXCoeffs G) (hH : HasPolyXCoeffs H) :
    HasPolyXCoeffs (G + H) ∧ evalZOne (G + H) = evalZOne G + evalZOne H := by
  have hadd : HasPolyXCoeffs (G + H) := by
    intro n; obtain ⟨MG, hMG⟩ := hG n; obtain ⟨MH, hMH⟩ := hH n
    exact ⟨max MG MH, fun m hm ↦ by
      rw [map_add, map_add, hMG m (le_trans (le_max_left _ _) hm),
        hMH m (le_trans (le_max_right _ _) hm), add_zero]⟩
  refine ⟨hadd, PowerSeries.ext fun n ↦ ?_⟩
  obtain ⟨MG, hMG⟩ := hG n; obtain ⟨MH, hMH⟩ := hH n
  let M := max MG MH
  have hMG' : ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m G) = 0 :=
    fun m hm ↦ hMG m (le_trans (le_max_left _ _) hm)
  have hMH' : ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m H) = 0 :=
    fun m hm ↦ hMH m (le_trans (le_max_right _ _) hm)
  have hMGH' : ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m (G + H)) = 0 :=
    fun m hm ↦ by rw [map_add, map_add, hMG' m hm, hMH' m hm, add_zero]
  rw [map_add, coeff_evalZOne_eq_sum hMGH', coeff_evalZOne_eq_sum hMG',
    coeff_evalZOne_eq_sum hMH', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- `HasPolyXCoeffs` and `evalZOne` are preserved under multiplication. -/
theorem hasPolyXCoeffs_and_evalZOne_mul {R : Type*} [CommRing R] {G H : (R⟦X⟧)⟦X⟧}
    (hG : HasPolyXCoeffs G) (hH : HasPolyXCoeffs H) :
    HasPolyXCoeffs (G * H) ∧ evalZOne (G * H) = evalZOne G * evalZOne H := by
  classical
  choose MG hMG using hG; choose MH hMH using hH
  have hbound : ∀ n, ∃ M, (∀ k ≤ n, ∀ m ≥ M, PowerSeries.coeff k (PowerSeries.coeff m G) = 0) ∧
      (∀ k ≤ n, ∀ m ≥ M, PowerSeries.coeff k (PowerSeries.coeff m H) = 0) ∧
      (∀ m₁ m₂, ¬ (m₁ < M ∧ m₂ < M) →
        PowerSeries.coeff n (PowerSeries.coeff m₁ G * PowerSeries.coeff m₂ H) = 0) ∧
      (∀ m ≥ M + M, PowerSeries.coeff n (PowerSeries.coeff m (G * H)) = 0) := by
    intro n
    let M : ℕ := (Finset.range (n + 1)).sup fun k ↦ max (MG k) (MH k)
    have hGb : ∀ k ≤ n, ∀ m ≥ M, PowerSeries.coeff k (PowerSeries.coeff m G) = 0 := fun k hk m hm ↦
      hMG k m <| le_trans ((le_max_left (MG k) (MH k)).trans
        (Finset.le_sup (f := fun j ↦ max (MG j) (MH j)) (Finset.mem_range.mpr (by omega)))) hm
    have hHb : ∀ k ≤ n, ∀ m ≥ M, PowerSeries.coeff k (PowerSeries.coeff m H) = 0 := fun k hk m hm ↦
      hMH k m <| le_trans ((le_max_right (MG k) (MH k)).trans
        (Finset.le_sup (f := fun j ↦ max (MG j) (MH j)) (Finset.mem_range.mpr (by omega)))) hm
    have hpair : ∀ m₁ m₂, ¬ (m₁ < M ∧ m₂ < M) →
        PowerSeries.coeff n (PowerSeries.coeff m₁ G * PowerSeries.coeff m₂ H) = 0 := by
      intro m₁ m₂ hnot; rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun cd hcd ↦ ?_
      have hcd' : cd.1 + cd.2 = n := Finset.mem_antidiagonal.mp hcd
      rcases not_and_or.mp hnot with h1 | h2
      · rw [hGb cd.1 (by omega) m₁ (not_lt.mp h1), zero_mul]
      · rw [hHb cd.2 (by omega) m₂ (not_lt.mp h2), mul_zero]
    refine ⟨M, hGb, hHb, hpair, fun m hm ↦ ?_⟩
    rw [PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_eq_zero fun ab hab ↦
      hpair ab.1 ab.2 (by have := Finset.mem_antidiagonal.mp hab; omega)
  refine ⟨fun n ↦ let ⟨M, _, _, _, hGH⟩ := hbound n; ⟨M + M, hGH⟩, PowerSeries.ext fun n ↦ ?_⟩
  obtain ⟨M, hGb, hHb, hpair, hGH⟩ := hbound n
  rw [coeff_evalZOne_eq_sum hGH, PowerSeries.coeff_mul]
  have hL :
      (∑ m ∈ Finset.range (M + M), PowerSeries.coeff n (PowerSeries.coeff m (G * H))) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          PowerSeries.coeff n (PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 H) := by
    have hL1 :
        (∑ m ∈ Finset.range (M + M), PowerSeries.coeff n (PowerSeries.coeff m (G * H))) =
          ∑ x ∈ (Finset.range (M + M)).sigma Finset.antidiagonal,
            PowerSeries.coeff n (PowerSeries.coeff x.2.1 G * PowerSeries.coeff x.2.2 H) := by
      simp_rw [PowerSeries.coeff_mul (φ := G) (ψ := H), map_sum, Finset.sum_sigma']
    rw [hL1, ← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.range (M + M)).sigma Finset.antidiagonal)
      (p := fun x ↦ x.2.1 < M ∧ x.2.2 < M)]
    have hzero :
        (∑ x ∈ ((Finset.range (M + M)).sigma Finset.antidiagonal).filter
            (fun x ↦ ¬ (x.2.1 < M ∧ x.2.2 < M)),
          PowerSeries.coeff n (PowerSeries.coeff x.2.1 G * PowerSeries.coeff x.2.2 H)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hpair x.2.1 x.2.2 (Finset.mem_filter.mp hx).2
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun x _ ↦ x.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      exact hx.2
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      exact Sigma.ext (by rw [← hx₁.1.2, ← hx₂.1.2, h]) (heq_of_eq h)
    · simp only [Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.1 + p.2, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.add_lt_add hp.1 hp.2), Finset.mem_antidiagonal.mpr rfl⟩,
        hp⟩, rfl⟩
  have hR :
      (∑ cd ∈ Finset.antidiagonal n,
        PowerSeries.coeff cd.1 (evalZOne G) * PowerSeries.coeff cd.2 (evalZOne H)) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          PowerSeries.coeff n (PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 H) := by
    have hcoeff : ∀ cd ∈ Finset.antidiagonal n,
        PowerSeries.coeff cd.1 (evalZOne G) * PowerSeries.coeff cd.2 (evalZOne H) =
          ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
            PowerSeries.coeff cd.1 (PowerSeries.coeff a G) *
              PowerSeries.coeff cd.2 (PowerSeries.coeff b H) := by
      intro cd hcd; have hcd' : cd.1 + cd.2 = n := Finset.mem_antidiagonal.mp hcd
      rw [coeff_evalZOne_eq_sum (hGb cd.1 (by omega)), coeff_evalZOne_eq_sum (hHb cd.2 (by omega)),
        Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.antidiagonal n)]
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun ab _ ↦ (PowerSeries.coeff_mul _ _ _).symm
  exact hL.trans hR.symm

/-- `HasPolyXCoeffs` and `evalZOne` are preserved under natural-number powers. -/
theorem hasPolyXCoeffs_and_evalZOne_pow {R : Type*} [CommRing R] {G : (R⟦X⟧)⟦X⟧}
    (hG : HasPolyXCoeffs G) (k : ℕ) :
    HasPolyXCoeffs (G ^ k) ∧ evalZOne (G ^ k) = evalZOne G ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using hasPolyXCoeffs_and_evalZOne_one
  | succ k ih =>
    have hm := hasPolyXCoeffs_and_evalZOne_mul ih.1 hG
    rw [pow_succ, pow_succ, hm.2, ih.2]
    exact ⟨hm.1, rfl⟩

private lemma constantCoeff_evalZOne_eq_zero {R : Type*} [CommRing R] {G : (R⟦X⟧)⟦X⟧}
    (hGX : ∀ m, PowerSeries.constantCoeff (PowerSeries.coeff m G) = 0) :
    PowerSeries.constantCoeff (evalZOne G) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, evalZOne_def, PowerSeries.coeff_mk]
  have hzero : ∀ m : ℕ, PowerSeries.coeff 0 (PowerSeries.coeff m G) = 0 := fun m ↦ by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hGX m]
  simp_rw [hzero, finsum_zero]

private lemma coeff_coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {B : (R⟦X⟧)⟦X⟧}
    (hBX : ∀ m, PowerSeries.constantCoeff (PowerSeries.coeff m B) = 0) :
    ∀ d m n : ℕ, n < d → PowerSeries.coeff n (PowerSeries.coeff m (B ^ d)) = 0 := by
  intro d; induction d with
  | zero => intro _ _ hn; omega
  | succ d ih =>
    intro m n hn; rw [pow_succ, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun cd hcd ↦ ?_
    have hcd' : cd.1 + cd.2 = n := Finset.mem_antidiagonal.mp hcd
    rcases cd with ⟨c, e⟩; dsimp only
    rcases e with _ | e
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hBX ab.2, mul_zero]
    · rw [ih ab.1 c (by omega), zero_mul]

private lemma coeff_coeff_map_C_subst_eq_sum {R : Type*} [CommRing R] (f : R⟦X⟧)
    {B : (R⟦X⟧)⟦X⟧} (hB0 : PowerSeries.constantCoeff B = 0)
    (hBX : ∀ m, PowerSeries.constantCoeff (PowerSeries.coeff m B) = 0) (n m : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m ((f.map PowerSeries.C).subst B)) =
      ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d f * PowerSeries.coeff n (PowerSeries.coeff m (B ^ d)) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hB0),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (max (m + 1) (n + 1)))]
  · rw [map_sum]; simp_rw [PowerSeries.coeff_map, smul_eq_mul, PowerSeries.coeff_C_mul]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hdn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hdn
    rw [coeff_coeff_pow_eq_zero_of_lt hBX d m n hdn, mul_zero]
  · intro d hd
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
    by_contra hge
    have hlt : (m : ℕ∞) < (B ^ d).order :=
      (Nat.cast_lt.mpr (by omega : m < d)).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hB0)
    rw [PowerSeries.coeff_of_lt_order m hlt, smul_zero] at hd; exact hd rfl

/-- `HasPolyXCoeffs` and `evalZOne` commute with substitution into `f.map PowerSeries.C` when `B`
has zero outer and inner constant coefficients. -/
theorem hasPolyXCoeffs_and_evalZOne_map_C_subst {R : Type*} [CommRing R] (f : R⟦X⟧)
    {B : (R⟦X⟧)⟦X⟧} (hB0 : PowerSeries.constantCoeff B = 0)
    (hBX : ∀ m, PowerSeries.constantCoeff (PowerSeries.coeff m B) = 0)
    (hBpoly : HasPolyXCoeffs B) :
    HasPolyXCoeffs ((f.map PowerSeries.C).subst B) ∧
      evalZOne ((f.map PowerSeries.C).subst B) = f.subst (evalZOne B) := by
  classical
  have hpow : ∀ n d : ℕ, ∃ M : ℕ, ∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m (B ^ d)) = 0 :=
    fun n d ↦ (hasPolyXCoeffs_and_evalZOne_pow hBpoly d).1 n
  have hbound : ∀ n, ∃ M : ℕ, (∀ d ∈ Finset.range (n + 1), ∀ m ≥ M,
      PowerSeries.coeff n (PowerSeries.coeff m (B ^ d)) = 0) ∧
      (∀ m ≥ M, PowerSeries.coeff n (PowerSeries.coeff m ((f.map PowerSeries.C).subst B)) = 0) := by
    intro n
    choose Md hMd using hpow n
    let M := (Finset.range (n + 1)).sup Md
    have hMpow : ∀ d ∈ Finset.range (n + 1), ∀ m ≥ M,
        PowerSeries.coeff n (PowerSeries.coeff m (B ^ d)) = 0 :=
      fun d hd m hm ↦ hMd d m (le_trans (Finset.le_sup hd) hm)
    refine ⟨M, hMpow, fun m hm ↦ ?_⟩
    rw [coeff_coeff_map_C_subst_eq_sum f hB0 hBX n m]
    exact Finset.sum_eq_zero fun d hd ↦ by rw [hMpow d hd m hm, mul_zero]
  refine ⟨fun n ↦ let ⟨M, _, hM⟩ := hbound n; ⟨M, hM⟩, PowerSeries.ext fun n ↦ ?_⟩
  obtain ⟨M, hMpow, hMsub⟩ := hbound n
  rw [coeff_evalZOne_eq_sum hMsub]
  simp_rw [coeff_coeff_map_C_subst_eq_sum f hB0 hBX n]
  rw [Finset.sum_comm, coeff_subst_eq_sum_range_local f (constantCoeff_evalZOne_eq_zero hBX) n]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.mul_sum, ← coeff_evalZOne_eq_sum (hMpow d hd),
    (hasPolyXCoeffs_and_evalZOne_pow hBpoly d).2]

private lemma constantCoeff_C_mul_X_pow_eq_zero {R : Type*} [CommRing R]
    (f : R⟦X⟧) {s : ℕ} (hs : s ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.C f * (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ s) = 0 := by
  rw [map_mul, map_pow PowerSeries.constantCoeff, PowerSeries.constantCoeff_X, zero_pow hs,
    mul_zero]

private lemma constantCoeff_map_C_subst_zero {R : Type*} [CommRing R] (f : R⟦X⟧)
    {a : (R⟦X⟧)⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff ((f.map PowerSeries.C).subst a) =
      PowerSeries.C (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_single _ 0]
  · rw [PowerSeries.coeff_map, pow_zero, PowerSeries.coeff_one, ite_eq_left (rfl : (0 : ℕ) = 0),
      Algebra.smul_def, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  · intro d hd
    rw [PowerSeries.coeff_of_lt_order 0 ((Nat.cast_lt.mpr (Nat.pos_of_ne_zero hd)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d ha)), smul_zero]

/-- Outer `z^j`-coefficient of `(g.map C).subst (C (X ^ c) * X ^ s)` for `1 ≤ s`. -/
theorem coeff_map_C_subst_C_X_pow_mul_X_pow {R : Type*} [CommRing R]
    (g : R⟦X⟧) (c : ℕ) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    PowerSeries.coeff j ((g.map PowerSeries.C).subst
      (PowerSeries.C (PowerSeries.X ^ c : R⟦X⟧) * PowerSeries.X ^ s)) =
      if s ∣ j then
        PowerSeries.C (PowerSeries.coeff (j / s) g) * PowerSeries.X ^ (c * (j / s))
      else 0 := by
  have hsub : PowerSeries.constantCoeff
      (PowerSeries.C (PowerSeries.X ^ c : R⟦X⟧) * PowerSeries.X ^ s) = 0 :=
    constantCoeff_C_mul_X_pow_eq_zero _ (by omega)
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hsub)]
  have hpow (a : ℕ) :
      (PowerSeries.C (PowerSeries.X ^ c : R⟦X⟧) * (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ s) ^ a =
        PowerSeries.C (PowerSeries.X ^ (c * a) : R⟦X⟧) * PowerSeries.X ^ (s * a) := by
    rw [mul_pow, ← map_pow PowerSeries.C, ← pow_mul, ← pow_mul]
  split_ifs with hdvd
  · rw [finsum_eq_single _ (j / s)]
    · rw [PowerSeries.coeff_map, smul_eq_mul, hpow, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_left (Nat.mul_div_cancel' hdvd).symm]
    · intro a ha; rw [PowerSeries.coeff_map, smul_eq_mul, hpow, PowerSeries.coeff_C_mul_X_pow]
      split_ifs with heq
      · exfalso; exact ha (by rw [heq, Nat.mul_div_cancel_left a (by omega)])
      · rw [mul_zero]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro a; rw [PowerSeries.coeff_map, smul_eq_mul, hpow, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with heq
    · exfalso; exact hdvd ⟨a, heq⟩
    · rw [mul_zero]

/-- Bivariate shifted series representing $F(x^a z^s)$ in `(R⟦X⟧)⟦X⟧` (with `s = 0` handled as the
constant outer series `C (F(x^a))`). -/
noncomputable def shiftF {R : Type*} [CommRing R] (F : R⟦X⟧) (a s : ℕ) :
    (R⟦X⟧)⟦X⟧ :=
  if s = 0 then PowerSeries.C (F.subst (PowerSeries.X ^ a))
  else (F.map PowerSeries.C).subst (PowerSeries.C (PowerSeries.X ^ a) * PowerSeries.X ^ s)

/-- Explicit unfolding of `shiftF`. -/
theorem shiftF_def {R : Type*} [CommRing R] (F : R⟦X⟧) (a s : ℕ) :
    shiftF F a s =
      if s = 0 then PowerSeries.C (F.subst (PowerSeries.X ^ a))
      else (F.map PowerSeries.C).subst (PowerSeries.C (PowerSeries.X ^ a) * PowerSeries.X ^ s) := by
  rfl

/-- Evaluation of `shiftF F a 0`. -/
@[simp]
theorem shiftF_zero {R : Type*} [CommRing R] (F : R⟦X⟧) (a : ℕ) :
    shiftF F a 0 = PowerSeries.C (F.subst (PowerSeries.X ^ a)) := by
  simp [shiftF_def]

/-- Evaluation of `shiftF F a s` when `s ≠ 0`. -/
theorem shiftF_of_ne_zero {R : Type*} [CommRing R] (F : R⟦X⟧) (a : ℕ) {s : ℕ} (hs : s ≠ 0) :
    shiftF F a s =
      (F.map PowerSeries.C).subst (PowerSeries.C (PowerSeries.X ^ a) * PowerSeries.X ^ s) := by
  simp [shiftF_def, hs]

/-- Outer constant coefficient of `shiftF F a s` when `s ≠ 0`. -/
theorem constantCoeff_shiftF_of_ne_zero {R : Type*} [CommRing R] (F : R⟦X⟧) (a : ℕ) {s : ℕ}
    (hs : s ≠ 0) :
    PowerSeries.constantCoeff (shiftF F a s) = PowerSeries.C (PowerSeries.constantCoeff F) := by
  rw [shiftF_of_ne_zero F a hs]
  exact constantCoeff_map_C_subst_zero F (constantCoeff_C_mul_X_pow_eq_zero _ hs)

/-- If `constantCoeff F = 1` and `a ≠ 0`, then `constantCoeff (shiftF F a s)` is a unit in
`R⟦X⟧`. -/
theorem isUnit_constantCoeff_shiftF {R : Type*} [CommRing R] {F : R⟦X⟧}
    (hF : PowerSeries.constantCoeff F = 1) {a : ℕ} (ha : a ≠ 0) (s : ℕ) :
    IsUnit (PowerSeries.constantCoeff (shiftF F a s)) := by
  by_cases hs : s = 0
  · subst hs; rw [shiftF_zero, PowerSeries.constantCoeff_C]
    refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
    rw [constantCoeff_subst_zero_eq F (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow ha]),
      hF]
    exact isUnit_one
  · rw [constantCoeff_shiftF_of_ne_zero F a hs, hF, map_one]
    exact isUnit_one

/-- Specializing `(shiftF F a s).subst Pbar` at `z = 1` produces
`F.subst (X ^ a * evalZOne Pbar ^ s)`. -/
theorem evalZOne_shiftF_subst {R : Type*} [CommRing R] (F : R⟦X⟧) {a : ℕ} (ha : 1 ≤ a)
    (s : ℕ) {Pbar : (R⟦X⟧)⟦X⟧} (hP0 : PowerSeries.constantCoeff Pbar = 0)
    (hPpoly : HasPolyXCoeffs Pbar) :
    HasPolyXCoeffs ((shiftF F a s).subst Pbar) ∧
      evalZOne ((shiftF F a s).subst Pbar) =
        F.subst (PowerSeries.X ^ a * evalZOne Pbar ^ s) := by
  by_cases hs : s = 0
  · subst hs; rw [shiftF_zero, PowerSeries.subst_C, pow_zero, mul_one]
    exact hasPolyXCoeffs_and_evalZOne_C _
  · have hsub1 : PowerSeries.HasSubst
        (PowerSeries.C (PowerSeries.X ^ a : R⟦X⟧) * PowerSeries.X ^ s) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_C_mul_X_pow_eq_zero _ hs)
    have hsubP : PowerSeries.HasSubst Pbar := PowerSeries.HasSubst.of_constantCoeff_zero' hP0
    have hcomp : (shiftF F a s).subst Pbar =
        (F.map PowerSeries.C).subst (PowerSeries.C (PowerSeries.X ^ a) * Pbar ^ s) := by
      rw [shiftF_of_ne_zero F a hs, PowerSeries.subst_comp_subst_apply hsub1 hsubP,
        ← PowerSeries.coe_substAlgHom hsubP, map_mul (PowerSeries.substAlgHom hsubP),
        map_pow (PowerSeries.substAlgHom hsubP), PowerSeries.substAlgHom_X,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
      rfl
    have hB0 : PowerSeries.constantCoeff
        (PowerSeries.C (PowerSeries.X ^ a : R⟦X⟧) * Pbar ^ s) = 0 := by
      rw [map_mul, map_pow PowerSeries.constantCoeff, hP0, zero_pow hs, mul_zero]
    have hBX : ∀ m, PowerSeries.constantCoeff
        (PowerSeries.coeff m (PowerSeries.C (PowerSeries.X ^ a : R⟦X⟧) * Pbar ^ s)) =
        0 := fun m ↦ by
      rw [PowerSeries.coeff_C_mul, map_mul, map_pow PowerSeries.constantCoeff,
        PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
    have hBC := hasPolyXCoeffs_and_evalZOne_C (PowerSeries.X ^ a : R⟦X⟧)
    have hBp := hasPolyXCoeffs_and_evalZOne_pow hPpoly s
    have hBm := hasPolyXCoeffs_and_evalZOne_mul hBC.1 hBp.1
    have hBs := hasPolyXCoeffs_and_evalZOne_map_C_subst F hB0 hBX hBm.1
    rw [hcomp, hBs.2, hBm.2, hBC.2, hBp.2]
    exact ⟨hBs.1, rfl⟩

/-- `shiftF` commutes with natural-number powers. -/
theorem shiftF_pow {R : Type*} [CommRing R] (F : R⟦X⟧) {a : ℕ} (ha : 1 ≤ a)
    (s m : ℕ) : shiftF F a s ^ m = shiftF (F ^ m) a s := by
  by_cases hs : s = 0
  · subst hs; rw [shiftF_zero, shiftF_zero, ← map_pow PowerSeries.C]
    have hsub : PowerSeries.HasSubst (PowerSeries.X ^ a : R⟦X⟧) :=
      PowerSeries.HasSubst.X_pow (by omega)
    rw [← PowerSeries.coe_substAlgHom hsub, ← map_pow, PowerSeries.coe_substAlgHom]
  · rw [shiftF_of_ne_zero F a hs, shiftF_of_ne_zero (F ^ m) a hs]
    have hsub : PowerSeries.HasSubst
        (PowerSeries.C (PowerSeries.X ^ a : R⟦X⟧) * PowerSeries.X ^ s) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_C_mul_X_pow_eq_zero _ hs)
    rw [← PowerSeries.coe_substAlgHom hsub, ← map_pow, PowerSeries.coe_substAlgHom,
      ← map_pow (PowerSeries.map PowerSeries.C)]

end EvalZOne

/-! ### Step-series reductions -/

section StepReductions

/-- Closed form of `bivariateStepSeries r s` when `stepSetU r s` is a singleton `{(a, b)}` and
`(r, s)` is injective. -/
theorem bivariateStepSeries_singleton {I R : Type*} [CommRing R]
    (r : I → ℕ+) (s : I → ℕ) (hinj : Function.Injective fun i ↦ (r i, s i))
    (a : ℕ+) (b : ℕ) (hset : stepSetU r s = {((a : ℤ), (b : ℤ))}) :
    bivariateStepSeries (R := R) r s =
      PowerSeries.C (PowerSeries.X ^ (a : ℕ) : R⟦X⟧) * PowerSeries.X ^ b := by
  have hmem : ((a : ℤ), (b : ℤ)) ∈ stepSetU r s := by rw [hset]; simp
  obtain ⟨i₀, hi₀⟩ := mem_stepSetU_iff.mp hmem
  have hi₀' : (r i₀ : ℕ) = a ∧ s i₀ = b :=
    ⟨by have := congrArg Prod.fst hi₀; omega, by have := congrArg Prod.snd hi₀; omega⟩
  ext k d; rw [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hkb
  · subst hkb; rw [PowerSeries.coeff_X_pow]
    split_ifs with hda
    · subst hda; exact coeff_coeff_bivariateStepSeries_eq_one hinj hi₀'
    · refine coeff_coeff_bivariateStepSeries_eq_zero r s fun i _ ↦ hda ?_
      have himem : ((r i : ℤ), (s i : ℤ)) ∈ ({((a : ℤ), (k : ℤ))} : Set (ℤ × ℤ)) := by
        rw [← hset]; exact mem_stepSetU_iff.mpr ⟨i, rfl⟩
      have heq := congrArg Prod.fst (Set.mem_singleton_iff.mp himem)
      dsimp only at heq; omega
  · rw [map_zero]
    refine coeff_coeff_bivariateStepSeries_eq_zero r s fun i _ ↦ hkb ?_
    have himem : ((r i : ℤ), (s i : ℤ)) ∈ ({((a : ℤ), (b : ℤ))} : Set (ℤ × ℤ)) := by
      rw [← hset]; exact mem_stepSetU_iff.mpr ⟨i, rfl⟩
    have heq := congrArg Prod.snd (Set.mem_singleton_iff.mp himem)
    dsimp only at heq; omega

/-- Closed form of `univarStepSeries rW` when `stepSetW rW` is a singleton `{(w, -1)}` and `rW` is
injective. -/
theorem univarStepSeries_singleton {K R : Type*} [CommRing R]
    (rW : K → ℕ+) (hinj : Function.Injective rW)
    (w : ℕ+) (hset : stepSetW rW = {((w : ℤ), -1)}) :
    univarStepSeries (R := R) rW = PowerSeries.X ^ (w : ℕ) := by
  have hmem : ((w : ℤ), -1) ∈ stepSetW rW := by rw [hset]; simp
  obtain ⟨k₀, hk₀⟩ := mem_stepSetW_iff.mp hmem
  have hk₀' : (rW k₀ : ℕ) = w := by have := congrArg Prod.fst hk₀; omega
  ext d; rw [PowerSeries.coeff_X_pow]
  split_ifs with hdw
  · subst hdw; exact coeff_univarStepSeries_eq_one hinj hk₀'
  · refine coeff_univarStepSeries_eq_zero rW fun k _ ↦ hdw ?_
    have hkmem : ((rW k : ℤ), -1) ∈ ({((w : ℤ), -1)} : Set (ℤ × ℤ)) := by
      rw [← hset]; exact mem_stepSetW_iff.mpr ⟨k, rfl⟩
    have heq := congrArg Prod.fst (Set.mem_singleton_iff.mp hkmem)
    dsimp only at heq; omega

/-- Outer evaluation of a monomial `C (X ^ a) * X ^ b` at `y₀` with `constantCoeff y₀ = 0`. -/
theorem evalOuter_C_X_pow_mul_X_pow {R : Type*} [CommRing R] {y₀ : R⟦X⟧}
    (hy₀ : PowerSeries.constantCoeff y₀ = 0) (a b : ℕ) :
    evalOuter y₀ (PowerSeries.C (PowerSeries.X ^ a : R⟦X⟧) * (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ b) =
      PowerSeries.X ^ a * y₀ ^ b := by
  rw [← evalOuterHom_apply _ hy₀, map_mul (evalOuterHom y₀ hy₀), map_pow (evalOuterHom y₀ hy₀),
    evalOuterHom_apply, evalOuterHom_apply, evalOuter_C, evalOuter_X _ hy₀]

/-- When `rV ≡ 1` and `(rV, sV)` is injective on `J`, `1 + Q * V(x, x Q)` equals
`(1 + x V(1, x))` evaluated at `x Q`. -/
theorem one_add_mul_evalOuter_of_fst_eq_one {J R : Type*} [CommRing R]
    {rV : J → ℕ+} {sV : J → ℕ} (hrV : ∀ j, rV j = 1)
    (hinjV : Function.Injective fun j ↦ (rV j, sV j)) (Q : R⟦X⟧) :
    1 + Q * evalOuter (PowerSeries.X * Q) (bivariateStepSeries (R := R) rV sV) =
      (1 + PowerSeries.X * evalFstOne (bivariateStepSeries (R := R) rV sV)).subst
        (PowerSeries.X * Q) := by
  let V₁ := evalFstOne (bivariateStepSeries (R := R) rV sV)
  have hy0 : PowerSeries.constantCoeff (PowerSeries.X * Q) = 0 := by simp
  ext m
  have hL :
      PowerSeries.coeff m
          (1 + Q * evalOuter (PowerSeries.X * Q) (bivariateStepSeries (R := R) rV sV)) =
        PowerSeries.coeff m 1 +
          ∑ k ∈ Finset.range m,
            PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff k V₁) *
              (PowerSeries.X * Q) ^ (k + 1)) := by
    rw [map_add]; congr 1
    nth_rw 1 [← evalOuter_C (PowerSeries.X * Q) Q]
    rw [← evalOuterHom_apply (PowerSeries.X * Q) hy0,
      ← evalOuterHom_apply (PowerSeries.X * Q) hy0 (bivariateStepSeries (R := R) rV sV),
      ← map_mul (evalOuterHom (PowerSeries.X * Q) hy0), evalOuterHom_apply, coeff_evalOuter,
      Finset.sum_range_succ]
    have hlast :
        PowerSeries.coeff m (PowerSeries.coeff m (PowerSeries.C Q * bivariateStepSeries rV sV) *
          (PowerSeries.X * Q) ^ m) = 0 := by
      rw [PowerSeries.coeff_C_mul, bivariateStepSeries_coeff_eq_C_mul_X_of_fst_eq_one hrV hinjV m]
      have hfac : Q * (PowerSeries.C (PowerSeries.coeff m V₁) * PowerSeries.X) *
          (PowerSeries.X * Q) ^ m =
          PowerSeries.X ^ (m + 1) * (PowerSeries.C (PowerSeries.coeff m V₁) * Q ^ (m + 1)) := by
        rw [mul_pow, pow_succ']; ring
      rw [hfac, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, bivariateStepSeries_coeff_eq_C_mul_X_of_fst_eq_one hrV hinjV k]
    rw [show Q * (PowerSeries.C (PowerSeries.coeff k V₁) * PowerSeries.X) *
        (PowerSeries.X * Q) ^ k =
        PowerSeries.C (PowerSeries.coeff k V₁) * (PowerSeries.X * Q) ^ (k + 1) by
      rw [pow_succ']; ring]
  have hR :
      PowerSeries.coeff m ((1 + PowerSeries.X * V₁).subst (PowerSeries.X * Q)) =
        PowerSeries.coeff m 1 +
          ∑ k ∈ Finset.range m,
            PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff k V₁) *
              (PowerSeries.X * Q) ^ (k + 1)) := by
    rw [coeff_subst_eq_sum_range_local _ hy0 m, Finset.sum_range_succ', add_comm]
    congr 1
    · simp [PowerSeries.coeff_one]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
  exact hL.trans hR.symm

end StepReductions

end Papers.arxiv_2501_01152
