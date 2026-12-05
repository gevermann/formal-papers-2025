module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.OverpartitionIdentities
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Extremal-Part Decompositions for `F(n)` in Section 5

Formalizes the greatest-part and smallest-part decompositions of `\mathcal{F}(n)` and the
resulting `q`-series identities in Section 5 (`\eqref{F-gpt}`, `\eqref{F-spt}`, and
`\eqref{gen F2}`) for `arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- `constantCoeff_qPochhammer`, `isUnit_qPochhammer`, `qPochInf`,
  `qPochInf_eq_qPochhammer_mul_shift`: finite (`QAnalogue.qPochhammer`) and infinite (`qPochInf`)
  shifted `q`-Pochhammer products in `R⟦X⟧`, together with unit and shift API.
- `eq_ringInverse_of_mul_eq_one`, `ringInverse_eq_inv_of_isUnit`, `isUnit_one_sub_X_pow`,
  `isUnit_one_add_X_pow`, `ringInverse_mul_of_isUnit`, `coeff_tsum_range`,
  `tsum_add_tsum_of_coeff_zero`, `coeff_X_pow_mul_eq_zero_of_lt`,
  `coeff_tsum_X_pow_mul_range`: reusable `PowerSeries` and `Ring.inverse` helpers.
- `TwoColorPartition.parts_toFinset_nonempty`, `maxPart`, `minPart`, `FMaxSet`, `FMinSet`,
  `card_eq_sum_three_types`, `F_eq_sum_maxPart`, `F_eq_sum_minPart`: extremal-part decompositions
  of `\mathcal{F}(n)` under `ColoredPart` order (`\lambda_b > \lambda_r`).
- `fSeries_eq_gpt_sum`, `fSeries_eq_gpt_sum_inv`: greatest-part `q`-series identity
  `\eqref{F-gpt}` over commutative rings and fields.
- `fSeries_eq_one_add_spt_sum`, `fSeries_eq_one_add_spt_sum_inv`, `literal_F_spt_false`:
  repaired smallest-part identity `\eqref{F-spt}` with leading `1 +` and disproof of the literal
  omitted-`1` statement at `coeff 0`.
- `f_gpt_combined_eq_fSeries`, `one_add_f_spt_combined_eq_fSeries`, `f_genF2_identities` (and
  `*_inv` field versions): Section 5 combined identities `\eqref{gen F2}`.

## Source correspondence (`GEA-MEL_2-color_even1colr.tex`)

- §5 (`\eqref{F-gpt}`): `FMaxSet`, `F_eq_sum_maxPart`, `fSeries_eq_gpt_sum`.
- §5 (`\eqref{F-spt}`): `FMinSet`, `F_eq_sum_minPart`, `fSeries_eq_one_add_spt_sum`,
  `literal_F_spt_false`.
- §5 (`\eqref{gen F2}`): `f_gpt_combined_eq_fSeries`, `one_add_f_spt_combined_eq_fSeries`,
  `f_genF2_identities`.

## Formalization Notes

In `\eqref{F-spt}` (`GEA-MEL_2-color_even1colr.tex:450-455`), the three smallest-part sums cover
only nonempty partitions (`n ≥ 1`) and vanish at `q^0`, whereas `F(0) = 1`; the repaired
identity prepends `1 +`, matching `\eqref{gen F2}`.
-/

public section

namespace Papers.arxiv_2512_23391

open PowerSeries (X)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Finite and Infinite Shifted `q`-Pochhammer Helpers in `R⟦X⟧` -/

section QPochhammer

section FinQPoch
variable {R : Type*} [CommRing R]

/-- Constant coefficient of `QAnalogue.qPochhammer a q m` in `R⟦X⟧` when
`constantCoeff a = 0`. -/
theorem constantCoeff_qPochhammer {a q : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (m : ℕ) : PowerSeries.constantCoeff (QAnalogue.qPochhammer a q m) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun j _ ↦ by simp [ha]

/-- `QAnalogue.qPochhammer a q m` is a unit in `R⟦X⟧` whenever `constantCoeff a = 0`. -/
theorem isUnit_qPochhammer {a q : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (m : ℕ) :
    IsUnit (QAnalogue.qPochhammer a q m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammer ha m]; exact isUnit_one

end FinQPoch

/-- Infinite shifted `q`-Pochhammer product `(a; q)_\infty = ∏_{j ≥ 0} (1 - a q^j)` in `R⟦X⟧`. -/
noncomputable def qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    (a q : R⟦X⟧) : R⟦X⟧ :=
  ∏' j : ℕ, (1 - a * q ^ j)

/-- Definitional expansion of `qPochInf`. -/
theorem qPochInf_def {R : Type*} [CommRing R] [TopologicalSpace R] (a q : R⟦X⟧) :
    qPochInf a q = ∏' j : ℕ, (1 - a * q ^ j) := by dsimp [qPochInf]

section InfQPoch
variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Constant coefficient of `qPochInf a q` when `constantCoeff q = 0`. -/
theorem constantCoeff_qPochInf (a : R⟦X⟧) {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) :
    PowerSeries.constantCoeff (qPochInf a q) = 1 - PowerSeries.constantCoeff a := by
  rw [qPochInf_def]; exact PowerSeries.constantCoeff_tprod_one_sub_mul_pow a hq

/-- `qPochInf a q` is a unit in `R⟦X⟧` when `constantCoeff a = 0` and `constantCoeff q = 0`. -/
theorem isUnit_qPochInf {a q : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hq : PowerSeries.constantCoeff q = 0) : IsUnit (qPochInf a q) := by
  rw [qPochInf_def]; exact PowerSeries.isUnit_tprod_one_sub_mul_pow ha hq

private theorem X_pow_dvd_qPochInf_sub_qPochhammer (a : R⟦X⟧) {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (d M : ℕ) (hM : d + 1 ≤ M) :
    X ^ (d + 1) ∣ qPochInf a q - QAnalogue.qPochhammer a q M := by
  rw [qPochInf_def, QAnalogue.qPochhammer_def, PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, (PowerSeries.hasProd_one_sub_mul_pow a hq).tprod_eq, PowerSeries.coeff_mk,
    sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k + 1 ≤ M)) fun j hj ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (by omega)).trans
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hq) j)) a)

/-- Finite prefix factorization `(a; q)_\infty = (a; q)_m * (a q^m; q)_\infty` when
`constantCoeff q = 0`. -/
theorem qPochInf_eq_qPochhammer_mul_shift (a : R⟦X⟧) {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (m : ℕ) :
    qPochInf a q = QAnalogue.qPochhammer a q m * qPochInf (a * q ^ m) q := by
  ext d
  have hd1 := X_pow_dvd_qPochInf_sub_qPochhammer a hq d (m + (d + 1)) (by omega)
  have hd2 := dvd_mul_of_dvd_right
    (X_pow_dvd_qPochInf_sub_qPochhammer (a * q ^ m) hq d (d + 1) le_rfl)
    (QAnalogue.qPochhammer a q m)
  rw [mul_sub, ← QAnalogue.qPochhammer_add] at hd2
  have hc1 : (qPochInf a q - QAnalogue.qPochhammer a q (m + (d + 1))).coeff d = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hd1 d (Nat.lt_succ_self d)
  have hc2 : (QAnalogue.qPochhammer a q m * qPochInf (a * q ^ m) q -
      QAnalogue.qPochhammer a q (m + (d + 1))).coeff d = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hd2 d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero] at hc1 hc2; exact hc1.trans hc2.symm

/-- One-step shift identity `(1 - a) * (a q; q)_\infty = (a; q)_\infty` when
`constantCoeff q = 0`. -/
theorem qPochInf_eq_mul_shift (a : R⟦X⟧) {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) :
    (1 - a) * qPochInf (a * q) q = qPochInf a q := by
  have h := qPochInf_eq_qPochhammer_mul_shift a hq 1
  rw [QAnalogue.qPochhammer_one, pow_one] at h; exact h.symm

end InfQPoch

end QPochhammer

/-! ### `PowerSeries`, `Ring.inverse`, and Restricted-Partition Helpers -/

section PowerSeriesHelpers

/-- If `a * b = 1` in `R⟦X⟧`, then `a = Ring.inverse b`. -/
theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : a = Ring.inverse b := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  rw [← mul_one a, ← Ring.mul_inverse_cancel b hb, ← mul_assoc, h, one_mul]

/-- Over a field `K`, `Ring.inverse b = b⁻¹` for any unit `b : K⟦X⟧`. -/
theorem ringInverse_eq_inv_of_isUnit {K : Type*} [Field K] {b : K⟦X⟧}
    (hb : IsUnit b) : Ring.inverse b = b⁻¹ := by
  have hc : b.constantCoeff ≠ 0 := fun h0 ↦ by
    have hu := PowerSeries.isUnit_iff_constantCoeff.mp hb; simp [h0] at hu
  calc Ring.inverse b = Ring.inverse b * (b * b⁻¹) := by
        rw [PowerSeries.mul_inv_cancel b hc, mul_one]
    _ = (Ring.inverse b * b) * b⁻¹ := (mul_assoc _ _ _).symm
    _ = b⁻¹ := by rw [Ring.inverse_mul_cancel b hb, one_mul]

/-- `1 - X ^ k` is a unit in `R⟦X⟧` whenever `0 < k`. -/
theorem isUnit_one_sub_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) :
    IsUnit (1 - (X : R⟦X⟧) ^ k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hk.ne'])

/-- `1 + X ^ k` is a unit in `R⟦X⟧` whenever `0 < k`. -/
theorem isUnit_one_add_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) :
    IsUnit (1 + (X : R⟦X⟧) ^ k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hk.ne'])

/-- Multiplicativity of `Ring.inverse` on units in `R⟦X⟧`. -/
theorem ringInverse_mul_of_isUnit {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : IsUnit a) (_hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  rw [Ring.inverse_mul (Or.inl ha), mul_comm]

/-- Extract the `n`-th coefficient of an infinite sum in `R⟦X⟧` as a finite sum once terms
vanish beyond `B n`. -/
theorem coeff_tsum_range {R : Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (f : ℕ → R⟦X⟧) (B : ℕ → ℕ) (hB : ∀ n m, B n ≤ m → (f m).coeff n = 0) (n : ℕ) :
    (∑' m : ℕ, f m).coeff n = ∑ m ∈ Finset.range (B n), (f m).coeff n := by
  have hs : HasSum f (PowerSeries.mk fun d ↦ ∑ m ∈ Finset.range (B d), (f m).coeff d) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d; rw [PowerSeries.coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦
      hB d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
  rw [hs.tsum_eq, PowerSeries.coeff_mk]

/-- Termwise addition of two infinite sums in `R⟦X⟧` whose `n`-th coefficients vanish beyond
`B n`. -/
theorem tsum_add_tsum_of_coeff_zero {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] (f g : ℕ → R⟦X⟧) (B : ℕ → ℕ)
    (hf : ∀ n m, B n ≤ m → (f m).coeff n = 0) (hg : ∀ n m, B n ≤ m → (g m).coeff n = 0) :
    (∑' m : ℕ, f m) + (∑' m : ℕ, g m) = ∑' m : ℕ, (f m + g m) := by
  ext n
  rw [map_add, coeff_tsum_range f B hf n, coeff_tsum_range g B hg n,
    coeff_tsum_range (fun m ↦ f m + g m) B (fun d m hm ↦ by simp [hf d m hm, hg d m hm]) n,
    ← Finset.sum_add_distrib]
  simp

/-- For `n < k`, the `n`-th coefficient of `X ^ k * g` vanishes. -/
theorem coeff_X_pow_mul_eq_zero_of_lt {R : Type*} [CommSemiring R] {k n : ℕ}
    (hn : n < k) (g : R⟦X⟧) : (X ^ k * g).coeff n = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff]; intro hle; omega

/-- Truncate `(∑' m, X ^ (a * m + b) * f m).coeff n` to `Finset.range n` when `1 ≤ a` and
`1 ≤ b`. -/
theorem coeff_tsum_X_pow_mul_range {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (f : ℕ → R⟦X⟧) (n : ℕ) :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (a * m + b) * f m).coeff n =
      ∑ m ∈ Finset.range n, ((X : R⟦X⟧) ^ (a * m + b) * f m).coeff n :=
  coeff_tsum_range (fun m ↦ (X : R⟦X⟧) ^ (a * m + b) * f m) (fun d ↦ d) (fun d m hm ↦
    coeff_X_pow_mul_eq_zero_of_lt (by
      have h1 : m ≤ a * m := Nat.le_mul_of_pos_left m ha
      omega) _) n

private theorem restrictedSeries_mul_eq_one_of_equiv {R ι : Type*} [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (e : ι → ℕ) (he_pos : ∀ j, 0 < e j)
    (he_inj : Function.Injective e) (he_iff : ∀ k, 0 < k → (P k ↔ k ∈ Set.range e))
    {Q : R⟦X⟧}
    (hQ : ∀ [TopologicalSpace R] [DiscreteTopology R],
      HasProd (fun j : ι ↦ (1 - (X : R⟦X⟧) ^ (e j))) Q) :
    (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P).card : R)) * Q = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let e' : ι → ℕ := fun j ↦ e j - 1
  have he'_inj : Function.Injective e' := fun a b hab ↦ he_inj (by
    have ha := he_pos a; have hb := he_pos b; dsimp [e'] at hab; omega)
  have he'_succ : ∀ j, e' j + 1 = e j := fun j ↦ Nat.sub_add_cancel (he_pos j)
  have he'_iff : ∀ i : ℕ, P (i + 1) ↔ i ∈ Set.range e' := fun i ↦ by
    rw [he_iff (i + 1) (Nat.succ_pos i)]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, by dsimp [e']; omega⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, (he'_succ j).symm⟩
  have hprodQ : HasProd (fun i : ℕ ↦
      if P (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1) Q := by
    rw [← he'_inj.hasProd_iff fun i hi ↦ by simp [(he'_iff i).not.mpr hi]]
    refine hQ.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    have hp : P (e' j + 1) := (he'_iff (e' j)).mpr ⟨j, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), he'_succ j]
  refine ((Nat.Partition.hasProd_powerSeriesMk_card_restricted R P).mul hprodQ).unique
    (hasProd_one.congr_fun fun i ↦ ?_)
  by_cases hp : P (i + 1)
  · simp only [hp, ↓reduceIte]; simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simp [hp]

private theorem restrictedSeries_congr {R : Type*} [Semiring R] {P₁ P₂ : ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂] (h : ∀ k, 0 < k → (P₁ k ↔ P₂ k)) :
    (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P₁).card : R)) =
      PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P₂).card : R) := by
  have hset : ∀ n, Nat.Partition.restricted n P₁ = Nat.Partition.restricted n P₂ := fun n ↦ by
    ext p; simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp k hk ↦ (h k (p.parts_pos hk)).mp (hp k hk),
      fun hp k hk ↦ (h k (p.parts_pos hk)).mpr (hp k hk)⟩
  ext n; simp [hset n]

private theorem restricted_step2_range_mul_qPochhammer {R : Type*} [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] (a0 : R⟦X⟧) (a m : ℕ) (ha : 0 < a)
    (ha0 : a0 = (X : R⟦X⟧) ^ a)
    (hP : ∀ k, 0 < k → (P k ↔ ∃ j : Fin m, k = a + 2 * j.1)) :
    (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P).card : R)) *
      QAnalogue.qPochhammer a0 ((X : R⟦X⟧) ^ 2) m = 1 := by
  refine restrictedSeries_mul_eq_one_of_equiv (R := R) P (fun j : Fin m ↦ a + 2 * j.1)
    (fun _ ↦ by omega) (fun u v h ↦ Fin.ext (by dsimp at h; omega))
    (fun k hk ↦ (hP k hk).trans ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩) ?_
  intro _ _
  have hprod : (∏ j : Fin m, (1 - (X : R⟦X⟧) ^ (a + 2 * j.1))) =
      QAnalogue.qPochhammer a0 ((X : R⟦X⟧) ^ 2) m := by
    rw [QAnalogue.qPochhammer_def, ← Fin.prod_univ_eq_prod_range, ha0]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_add]
  rw [← hprod]; exact hasProd_fintype _

private theorem restricted_even_le_mul_qPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n fun k ↦ Even k ∧ k ≤ 2 * m).card : R)) *
      QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m = 1 :=
  restricted_step2_range_mul_qPochhammer _ _ 2 m (by omega) rfl fun _ hk ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨⟨t - 1, by omega⟩, by dsimp; omega⟩,
     fun ⟨j, _⟩ ↦ ⟨⟨j.1 + 1, by omega⟩, by omega⟩⟩

private theorem restricted_odd_lt_mul_qPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n fun k ↦ Odd k ∧ k < 2 * m).card : R)) *
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m = 1 :=
  restricted_step2_range_mul_qPochhammer _ _ 1 m (by omega) (pow_one _).symm fun _ _ ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨⟨t, by omega⟩, by dsimp; omega⟩,
     fun ⟨j, _⟩ ↦ ⟨⟨j.1, by omega⟩, by omega⟩⟩

private theorem restricted_step2_ge_mul_qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (P : ℕ → Prop) [DecidablePred P] (a : ℕ) (ha : 0 < a)
    (hP : ∀ k, 0 < k → (P k ↔ ∃ j : ℕ, k = a + 2 * j)) :
    (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n P).card : R)) *
      qPochInf ((X : R⟦X⟧) ^ a) (X ^ 2) = 1 := by
  set Q : R⟦X⟧ := PowerSeries.mk fun d ↦ PowerSeries.coeff d
    (∏ j ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ 2) ^ j))
  have hq : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  have hQ_eq : qPochInf ((X : R⟦X⟧) ^ a) (X ^ 2) = Q := by
    rw [qPochInf_def]; exact (PowerSeries.hasProd_one_sub_mul_pow _ hq).tprod_eq
  rw [hQ_eq]
  refine restrictedSeries_mul_eq_one_of_equiv (R := R) P (fun j : ℕ ↦ a + 2 * j)
    (fun _ ↦ by omega) (fun u v h ↦ by dsimp at h; omega)
    (fun k hk ↦ (hP k hk).trans ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩) ?_
  intro _ _
  exact (PowerSeries.hasProd_one_sub_mul_pow ((X : R⟦X⟧) ^ a) hq).congr_fun fun j ↦ by
    rw [← pow_mul, ← pow_add]

private theorem restricted_even_ge_mul_qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n fun k ↦ Even k ∧ 2 * m + 2 ≤ k).card : R)) *
      qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) = 1 :=
  restricted_step2_ge_mul_qPochInf _ (2 * m + 2) (by omega) fun _ _ ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨t - m - 1, by omega⟩, fun ⟨j, _⟩ ↦ ⟨⟨m + j + 1, by omega⟩, by omega⟩⟩

private theorem restricted_odd_ge_mul_qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦
        ((Nat.Partition.restricted n fun k ↦ Odd k ∧ 2 * m + 1 ≤ k).card : R)) *
      qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) = 1 :=
  restricted_step2_ge_mul_qPochInf _ (2 * m + 1) (by omega) fun _ _ ↦
    ⟨fun ⟨⟨t, _⟩, _⟩ ↦ ⟨t - m, by omega⟩, fun ⟨j, _⟩ ↦ ⟨⟨m + j, by omega⟩, by omega⟩⟩

end PowerSeriesHelpers

/-! ### Extremal-Part Combinatorial Decompositions of `FSet n` -/

section ExtremalCombinatorics

/-- For `0 < n`, every `π : TwoColorPartition n` has at least one part. -/
theorem TwoColorPartition.parts_toFinset_nonempty {n : ℕ} (hn : 0 < n)
    (π : TwoColorPartition n) : π.parts.toFinset.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hempty : π.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
    Finset.notMem_empty x (hne ▸ Multiset.mem_toFinset.mpr hx)
  have hsum := π.parts_sum
  rw [hempty, Multiset.map_zero, Multiset.sum_zero] at hsum; omega

/-- The greatest part of `π : TwoColorPartition n` (`0 < n`) under `ColoredPart` order
(`\lambda_b > \lambda_r`). -/
def maxPart {n : ℕ} (hn : 0 < n) (π : TwoColorPartition n) : ColoredPart :=
  π.parts.toFinset.max' (π.parts_toFinset_nonempty hn)

/-- Definitional expansion of `maxPart`. -/
theorem maxPart_def {n : ℕ} (hn : 0 < n) (π : TwoColorPartition n) :
    maxPart hn π = π.parts.toFinset.max' (π.parts_toFinset_nonempty hn) := by dsimp [maxPart]

theorem maxPart_mem {n : ℕ} (hn : 0 < n) (π : TwoColorPartition n) :
    maxPart hn π ∈ π.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

theorem le_maxPart {n : ℕ} (hn : 0 < n) {π : TwoColorPartition n} {y : ColoredPart}
    (hy : y ∈ π.parts) : y ≤ maxPart hn π := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hy)

theorem maxPart_eq_iff {n : ℕ} (hn : 0 < n) {π : TwoColorPartition n} {x : ColoredPart} :
    maxPart hn π = x ↔ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x := by
  refine ⟨fun h ↦ h ▸ ⟨maxPart_mem hn π, fun y hy ↦ le_maxPart hn hy⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
  exact le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ hle y (Multiset.mem_toFinset.mp hy))
    (le_maxPart hn hx)

/-- The smallest part of `π : TwoColorPartition n` (`0 < n`) under `ColoredPart` order
(`\lambda_b > \lambda_r`). -/
def minPart {n : ℕ} (hn : 0 < n) (π : TwoColorPartition n) : ColoredPart :=
  π.parts.toFinset.min' (π.parts_toFinset_nonempty hn)

/-- Definitional expansion of `minPart`. -/
theorem minPart_def {n : ℕ} (hn : 0 < n) (π : TwoColorPartition n) :
    minPart hn π = π.parts.toFinset.min' (π.parts_toFinset_nonempty hn) := by dsimp [minPart]

theorem minPart_mem {n : ℕ} (hn : 0 < n) (π : TwoColorPartition n) :
    minPart hn π ∈ π.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)

theorem minPart_le {n : ℕ} (hn : 0 < n) {π : TwoColorPartition n} {y : ColoredPart}
    (hy : y ∈ π.parts) : minPart hn π ≤ y := Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hy)

theorem minPart_eq_iff {n : ℕ} (hn : 0 < n) {π : TwoColorPartition n} {x : ColoredPart} :
    minPart hn π = x ↔ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y := by
  refine ⟨fun h ↦ h ▸ ⟨minPart_mem hn π, fun y hy ↦ minPart_le hn hy⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
  exact le_antisymm (minPart_le hn hx)
    (Finset.le_min' _ _ _ fun y hy ↦ hle y (Multiset.mem_toFinset.mp hy))

/-- Subset of `\mathcal{F}(n)` consisting of partitions having `x` as greatest part. -/
def FMaxSet (n : ℕ) (x : ColoredPart) : Finset (TwoColorPartition n) :=
  (FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x

/-- Definitional expansion of `FMaxSet`. -/
theorem FMaxSet_def (n : ℕ) (x : ColoredPart) :
    FMaxSet n x = (FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x := by dsimp [FMaxSet]

@[simp, grind =]
theorem mem_FMaxSet {n : ℕ} {x : ColoredPart} {π : TwoColorPartition n} :
    π ∈ FMaxSet n x ↔ IsEvenBlueOnly π ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, y ≤ x := by
  simp [FMaxSet_def]

theorem FMaxSet_eq_filter_maxPart {n : ℕ} (hn : 0 < n) (x : ColoredPart) :
    FMaxSet n x = (FSet n).filter fun π ↦ maxPart hn π = x := by
  ext π; simp [maxPart_eq_iff hn]

/-- Subset of `\mathcal{F}(n)` consisting of partitions having `x` as smallest part. -/
def FMinSet (n : ℕ) (x : ColoredPart) : Finset (TwoColorPartition n) :=
  (FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y

/-- Definitional expansion of `FMinSet`. -/
theorem FMinSet_def (n : ℕ) (x : ColoredPart) :
    FMinSet n x = (FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y := by dsimp [FMinSet]

@[simp, grind =]
theorem mem_FMinSet {n : ℕ} {x : ColoredPart} {π : TwoColorPartition n} :
    π ∈ FMinSet n x ↔ IsEvenBlueOnly π ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, x ≤ y := by
  simp [FMinSet_def]

theorem FMinSet_eq_filter_minPart {n : ℕ} (hn : 0 < n) (x : ColoredPart) :
    FMinSet n x = (FSet n).filter fun π ↦ minPart hn π = x := by
  ext π; simp [minPart_eq_iff hn]

private theorem mem_three_types_of_part {n : ℕ} (x : ColoredPart) (hx_pos : 0 < x.size)
    (hx_le : x.size ≤ n) (hx_col : Even x.size → x.color = .blue) :
    x ∈ ((Finset.range n).image fun m ↦ (⟨2 * (m + 1), .blue⟩ : ColoredPart)) ∪
        ((Finset.range n).image fun m ↦ (⟨2 * m + 1, .blue⟩ : ColoredPart)) ∪
        ((Finset.range n).image fun m ↦ (⟨2 * m + 1, .red⟩ : ColoredPart)) := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' x.size
  · left; left
    exact ⟨t - 1, by omega, ColoredPart.ext (by dsimp; omega) (hx_col ⟨t, by omega⟩).symm⟩
  · cases hc : x.color
    · right; exact ⟨t, by omega, ColoredPart.ext (by dsimp; omega) hc.symm⟩
    · left; right; exact ⟨t, by omega, ColoredPart.ext (by dsimp; omega) hc.symm⟩

private theorem three_types_pairwise_disjoint (n : ℕ) :
    Disjoint
      (((Finset.range n).image fun m ↦ (⟨2 * (m + 1), .blue⟩ : ColoredPart)) ∪
        ((Finset.range n).image fun m ↦ (⟨2 * m + 1, .blue⟩ : ColoredPart)))
      ((Finset.range n).image fun m ↦ (⟨2 * m + 1, .red⟩ : ColoredPart)) ∧
    Disjoint
      ((Finset.range n).image fun m ↦ (⟨2 * (m + 1), .blue⟩ : ColoredPart))
      ((Finset.range n).image fun m ↦ (⟨2 * m + 1, .blue⟩ : ColoredPart)) := by
  constructor
  · rw [Finset.disjoint_left]
    rintro ⟨sz, col⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_image] at h1 h2
    obtain ⟨_, _, h2'⟩ := h2
    have hcol : col = .red := by cases h2'; rfl
    rcases h1 with ⟨_, _, h1'⟩ | ⟨_, _, h1'⟩ <;> (cases h1'; cases hcol)
  · rw [Finset.disjoint_left]
    rintro ⟨sz, col⟩ h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, ha⟩ := h1; obtain ⟨b, _, hb⟩ := h2
    have hsz : 2 * (a + 1) = 2 * b + 1 :=
      (congrArg ColoredPart.size ha).trans (congrArg ColoredPart.size hb).symm
    omega

/-- Decompose the cardinality of any `IsEvenBlueOnly` subset `T ⊆ TwoColorPartition n`
according to a chosen part `f π ∈ π.parts` into even-blue, odd-blue, and odd-red classes. -/
theorem card_eq_sum_three_types {n : ℕ} (T : Finset (TwoColorPartition n))
    (hT : ∀ π ∈ T, IsEvenBlueOnly π)
    (f : TwoColorPartition n → ColoredPart) (hf_mem : ∀ π, f π ∈ π.parts)
    (S : ColoredPart → Finset (TwoColorPartition n))
    (hS : ∀ x, S x = T.filter fun π ↦ f π = x) :
    T.card =
      (∑ m ∈ Finset.range n, (S ⟨2 * (m + 1), .blue⟩).card) +
      (∑ m ∈ Finset.range n, (S ⟨2 * m + 1, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (S ⟨2 * m + 1, .red⟩).card) := by
  let S_e := (Finset.range n).image fun m ↦ (⟨2 * (m + 1), .blue⟩ : ColoredPart)
  let S_ob := (Finset.range n).image fun m ↦ (⟨2 * m + 1, .blue⟩ : ColoredPart)
  let S_or := (Finset.range n).image fun m ↦ (⟨2 * m + 1, .red⟩ : ColoredPart)
  have hmaps : ∀ π ∈ T, f π ∈ S_e ∪ S_ob ∪ S_or := fun π hπ ↦
    mem_three_types_of_part _ (π.parts_pos (hf_mem π))
      (TwoColorPartition.le_of_mem_parts (hf_mem π))
      (isEvenBlueOnly_iff.mp (hT π hπ) _ (hf_mem π))
  obtain ⟨hd1, hd2⟩ := three_types_pairwise_disjoint n
  rw [Finset.card_eq_sum_card_fiberwise (f := f) hmaps,
    Finset.sum_union hd1, Finset.sum_union hd2]
  rw [Finset.sum_image fun _ _ _ _ h ↦ by injection h with h; omega,
    Finset.sum_image fun _ _ _ _ h ↦ by injection h with h; omega,
    Finset.sum_image fun _ _ _ _ h ↦ by injection h with h; omega]
  simp_rw [← hS]

/-- Greatest-part decomposition of `F n` (`0 < n`) into even-blue, odd-blue, and odd-red
greatest-part classes. -/
theorem F_eq_sum_maxPart {n : ℕ} (hn : 0 < n) :
    F n =
      (∑ m ∈ Finset.range n, (FMaxSet n ⟨2 * (m + 1), .blue⟩).card) +
      (∑ m ∈ Finset.range n, (FMaxSet n ⟨2 * m + 1, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (FMaxSet n ⟨2 * m + 1, .red⟩).card) := by
  rw [F_def]
  exact card_eq_sum_three_types (FSet n) (fun _ hπ ↦ mem_FSet.mp hπ)
    (maxPart hn) (maxPart_mem hn) (FMaxSet n) (FMaxSet_eq_filter_maxPart hn)

/-- Smallest-part decomposition of `F n` (`0 < n`) into even-blue, odd-blue, and odd-red
smallest-part classes. -/
theorem F_eq_sum_minPart {n : ℕ} (hn : 0 < n) :
    F n =
      (∑ m ∈ Finset.range n, (FMinSet n ⟨2 * m + 2, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (FMinSet n ⟨2 * m + 1, .blue⟩).card) +
      (∑ m ∈ Finset.range n, (FMinSet n ⟨2 * m + 1, .red⟩).card) := by
  rw [F_def, card_eq_sum_three_types (FSet n) (fun _ hπ ↦ mem_FSet.mp hπ)
    (minPart hn) (minPart_mem hn) (FMinSet n) (FMinSet_eq_filter_minPart hn)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) rfl) rfl
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]

/-- Partition a multiset of colored parts into even parts, odd blue parts, and odd red parts. -/
theorem filter_even_add_odd_blue_red_f (s : Multiset ColoredPart) :
    s.filter (fun y ↦ Even y.size) +
        s.filter (fun y ↦ Odd y.size ∧ y.color = .blue) +
        s.filter (fun y ↦ Odd y.size ∧ y.color = .red) = s := by
  have h1 : s.filter (fun y ↦ ¬ Even y.size) =
      s.filter (fun y ↦ Odd y.size ∧ y.color = .blue) +
        s.filter (fun y ↦ Odd y.size ∧ y.color = .red) := by
    rw [Multiset.filter_congr fun y _ ↦ Nat.not_even_iff_odd]
    have hB : s.filter (fun y ↦ Odd y.size ∧ y.color = .blue) =
        (s.filter fun y ↦ Odd y.size).filter (fun y ↦ y.color = .blue) := by
      rw [Multiset.filter_filter]; exact Multiset.filter_congr fun y _ ↦ and_comm
    have hR : s.filter (fun y ↦ Odd y.size ∧ y.color = .red) =
        (s.filter fun y ↦ Odd y.size).filter (fun y ↦ y.color = .red) := by
      rw [Multiset.filter_filter]; exact Multiset.filter_congr fun y _ ↦ and_comm
    rw [hB, hR, filter_blue_add_red]
  rw [add_assoc, ← h1, Multiset.filter_add_not]

/-- Mapping `ColoredPart.size` cancels constructing `ColoredPart` with a fixed color `c`. -/
theorem map_size_map_mk (s : Multiset ℕ) (c : PartColor) :
    (s.map (fun k ↦ (⟨k, c⟩ : ColoredPart))).map ColoredPart.size = s := by
  rw [Multiset.map_map]; simp

/-- Reconstructing `ColoredPart` with color `c` from sizes when every part has color `c`. -/
theorem map_mk_map_size (s : Multiset ColoredPart) (c : PartColor)
    (hc : ∀ y ∈ s, y.color = c) :
    (s.map ColoredPart.size).map (fun k ↦ (⟨k, c⟩ : ColoredPart)) = s := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl fun y hy ↦ ColoredPart.ext rfl (hc y hy).symm

/-- Filter a three-part multiset sum `a + b + c` when `p` holds on `a` and fails on `b`, `c`. -/
theorem filter_three_add {α : Type*} (p : α → Prop) [DecidablePred p]
    (a b c : Multiset α) (ha : ∀ x ∈ a, p x) (hb : ∀ x ∈ b, ¬ p x) (hc : ∀ x ∈ c, ¬ p x) :
    (a + b + c).filter p = a := by
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr ha,
    Multiset.filter_eq_nil.mpr hb, Multiset.filter_eq_nil.mpr hc, add_zero, add_zero]

private theorem sigma_restricted_ext {m : ℕ} {P1 P2 P3 : ℕ → Prop} [DecidablePred P1]
    [DecidablePred P2] [DecidablePred P3]
    {x y : Σ a : Fin (m + 1), Σ b : Fin (m - a.1 + 1),
      {e : Nat.Partition a.1 // e ∈ Nat.Partition.restricted a.1 P1} ×
        {oB : Nat.Partition b.1 // oB ∈ Nat.Partition.restricted b.1 P2} ×
        {oR : Nat.Partition (m - a.1 - b.1) //
          oR ∈ Nat.Partition.restricted (m - a.1 - b.1) P3}}
    (ha : x.1 = y.1) (hb : x.2.1.1 = y.2.1.1)
    (he : x.2.2.1.1.parts = y.2.2.1.1.parts)
    (hoB : x.2.2.2.1.1.parts = y.2.2.2.1.1.parts)
    (hoR : x.2.2.2.2.1.parts = y.2.2.2.2.1.parts) : x = y := by
  obtain ⟨a₁, b₁, ⟨e₁, _⟩, ⟨oB₁, _⟩, ⟨oR₁, _⟩⟩ := x
  obtain ⟨a₂, b₂, ⟨e₂, _⟩, ⟨oB₂, _⟩, ⟨oR₂, _⟩⟩ := y
  dsimp at ha hb he hoB hoR; subst ha
  have hb' : b₁ = b₂ := Fin.ext hb; subst hb'
  exact congrArg (Sigma.mk a₁) (congrArg (Sigma.mk b₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext he))
      (Prod.ext (Subtype.ext (Nat.Partition.ext hoB))
        (Subtype.ext (Nat.Partition.ext hoR)))))

private def fBoundedEquiv (n : ℕ) (x : ColoredPart) (hx_pos : 0 < x.size) (hx_le : x.size ≤ n)
    (hx_col : Even x.size → x.color = .blue) (bd : ColoredPart → Prop) [DecidablePred bd]
    (hbd_x : bd x) :
    {π : TwoColorPartition n // π ∈ FSet n ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y} ≃
      Σ a : Fin (n - x.size + 1), Σ b : Fin (n - x.size - a.1 + 1),
        {e : Nat.Partition a.1 //
          e ∈ Nat.Partition.restricted a.1 fun k ↦ Even k ∧ bd ⟨k, .blue⟩} ×
        {oB : Nat.Partition b.1 //
          oB ∈ Nat.Partition.restricted b.1 fun k ↦ Odd k ∧ bd ⟨k, .blue⟩} ×
        {oR : Nat.Partition (n - x.size - a.1 - b.1) //
          oR ∈ Nat.Partition.restricted (n - x.size - a.1 - b.1)
            fun k ↦ Odd k ∧ bd ⟨k, .red⟩} where
  toFun π :=
    let s' := π.1.parts.erase x
    have hcons : x ::ₘ s' = π.1.parts := Multiset.cons_erase π.2.2.1
    have hs'_sum : (s'.map ColoredPart.size).sum = n - x.size := by
      have h1 := congrArg (fun u ↦ (u.map ColoredPart.size).sum) hcons
      rw [Multiset.map_cons, Multiset.sum_cons, π.1.parts_sum] at h1; omega
    have hs'_mem : ∀ y ∈ s', y ∈ π.1.parts := fun y hy ↦ Multiset.mem_of_mem_erase hy
    let eRaw := s'.filter fun y ↦ Even y.size
    let oBRaw := s'.filter fun y ↦ Odd y.size ∧ y.color = .blue
    let oRRaw := s'.filter fun y ↦ Odd y.size ∧ y.color = .red
    let eParts := eRaw.map ColoredPart.size
    let oBParts := oBRaw.map ColoredPart.size
    let oRParts := oRRaw.map ColoredPart.size
    have hsplit : eParts.sum + oBParts.sum + oRParts.sum = n - x.size := by
      change (eRaw.map ColoredPart.size).sum + (oBRaw.map ColoredPart.size).sum +
        (oRRaw.map ColoredPart.size).sum = n - x.size
      rw [← Multiset.sum_add, ← Multiset.sum_add, ← Multiset.map_add, ← Multiset.map_add,
        filter_even_add_odd_blue_red_f, hs'_sum]
    let a : Fin (n - x.size + 1) := ⟨eParts.sum, Nat.lt_succ_of_le (by omega)⟩
    let b : Fin (n - x.size - a.1 + 1) :=
      ⟨oBParts.sum, Nat.lt_succ_of_le (by change oBParts.sum ≤ n - x.size - eParts.sum; omega)⟩
    have hpos_of : ∀ {u : Multiset ColoredPart}, (∀ y ∈ u, y ∈ s') → ∀ {k},
        k ∈ u.map ColoredPart.size → 0 < k := fun hu _ hk ↦ by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk; exact π.1.parts_pos (hs'_mem y (hu y hy))
    ⟨a, b,
      ⟨⟨eParts, hpos_of (fun _ hy ↦ (Multiset.mem_filter.mp hy).1), rfl⟩, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
        have hyf := Multiset.mem_filter.mp hy
        have hcol : y.color = .blue :=
          isEvenBlueOnly_iff.mp (mem_FSet.mp π.2.1) y (hs'_mem y hyf.1) hyf.2
        exact ⟨hyf.2, by rw [show (⟨y.size, .blue⟩ : ColoredPart) = y from
          ColoredPart.ext rfl hcol.symm]; exact π.2.2.2 y (hs'_mem y hyf.1)⟩⟩,
      ⟨⟨oBParts, hpos_of (fun _ hy ↦ (Multiset.mem_filter.mp hy).1), rfl⟩, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
        have hyf := Multiset.mem_filter.mp hy
        exact ⟨hyf.2.1, by rw [show (⟨y.size, .blue⟩ : ColoredPart) = y from
          ColoredPart.ext rfl hyf.2.2.symm]; exact π.2.2.2 y (hs'_mem y hyf.1)⟩⟩,
      ⟨⟨oRParts, hpos_of (fun _ hy ↦ (Multiset.mem_filter.mp hy).1),
          by change oRParts.sum = n - x.size - eParts.sum - oBParts.sum; omega⟩, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
        have hyf := Multiset.mem_filter.mp hy
        exact ⟨hyf.2.1, by rw [show (⟨y.size, .red⟩ : ColoredPart) = y from
          ColoredPart.ext rfl hyf.2.2.symm]; exact π.2.2.2 y (hs'_mem y hyf.1)⟩⟩⟩
  invFun := fun ⟨a, b, ⟨e, he⟩, ⟨oB, hoB⟩, ⟨oR, hoR⟩⟩ ↦
    have ha_le : a.1 ≤ n - x.size := Nat.lt_succ_iff.mp a.2
    have hb_le : b.1 ≤ n - x.size - a.1 := Nat.lt_succ_iff.mp b.2
    have he_mem : ∀ k ∈ e.parts, Even k ∧ bd ⟨k, .blue⟩ := by
      simpa [Nat.Partition.restricted] using he
    have hoB_mem : ∀ k ∈ oB.parts, Odd k ∧ bd ⟨k, .blue⟩ := by
      simpa [Nat.Partition.restricted] using hoB
    have hoR_mem : ∀ k ∈ oR.parts, Odd k ∧ bd ⟨k, .red⟩ := by
      simpa [Nat.Partition.restricted] using hoR
    let tail := e.parts.map (fun k ↦ (⟨k, .blue⟩ : ColoredPart)) +
      oB.parts.map (fun k ↦ (⟨k, .blue⟩ : ColoredPart)) +
      oR.parts.map (fun k ↦ (⟨k, .red⟩ : ColoredPart))
    have htail_sum : (tail.map ColoredPart.size).sum = n - x.size := by
      rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
        map_size_map_mk, map_size_map_mk, map_size_map_mk, e.parts_sum, oB.parts_sum,
        oR.parts_sum]
      omega
    ⟨⟨x ::ₘ tail, fun {y} hy ↦ by
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hx_pos
        · rcases Multiset.mem_add.mp hy with hy | hy
          · rcases Multiset.mem_add.mp hy with hy | hy
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact e.parts_pos hk
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact oB.parts_pos hk
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact oR.parts_pos hk,
        by rw [Multiset.map_cons, Multiset.sum_cons, htail_sum]; omega⟩,
      mem_FSet.mpr (by
        rw [isEvenBlueOnly_iff]; intro y hy hev
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hx_col hev
        · rcases Multiset.mem_add.mp hy with hy | hy
          · rcases Multiset.mem_add.mp hy with hy | hy
            · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hy; rfl
            · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hy; rfl
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy
            exact absurd hev (Nat.not_even_iff_odd.mpr (hoR_mem k hk).1)),
      Multiset.mem_cons_self x tail, fun y hy ↦ by
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hbd_x
        · rcases Multiset.mem_add.mp hy with hy | hy
          · rcases Multiset.mem_add.mp hy with hy | hy
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact (he_mem k hk).2
            · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact (hoB_mem k hk).2
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy; exact (hoR_mem k hk).2⟩
  left_inv π := by
    refine Subtype.ext (TwoColorPartition.ext ?_); dsimp
    set s' := π.1.parts.erase x
    rw [map_mk_map_size _ .blue (fun y hy ↦
        isEvenBlueOnly_iff.mp (mem_FSet.mp π.2.1) y
          (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hy).1) (Multiset.mem_filter.mp hy).2),
      map_mk_map_size _ .blue (fun y hy ↦ (Multiset.mem_filter.mp hy).2.2),
      map_mk_map_size _ .red (fun y hy ↦ (Multiset.mem_filter.mp hy).2.2),
      filter_even_add_odd_blue_red_f, Multiset.cons_erase π.2.2.1]
  right_inv := fun ⟨a, b, ⟨e, he⟩, ⟨oB, hoB⟩, ⟨oR, hoR⟩⟩ ↦ by
    have he_ev : ∀ k ∈ e.parts, Even k := fun k hk ↦
      ((by simpa [Nat.Partition.restricted] using he : ∀ i ∈ e.parts, Even i ∧ _) k hk).1
    have hoB_odd : ∀ k ∈ oB.parts, Odd k := fun k hk ↦
      ((by simpa [Nat.Partition.restricted] using hoB : ∀ i ∈ oB.parts, Odd i ∧ _) k hk).1
    have hoR_odd : ∀ k ∈ oR.parts, Odd k := fun k hk ↦
      ((by simpa [Nat.Partition.restricted] using hoR : ∀ i ∈ oR.parts, Odd i ∧ _) k hk).1
    set E := e.parts.map (fun k ↦ (⟨k, .blue⟩ : ColoredPart))
    set OB := oB.parts.map (fun k ↦ (⟨k, .blue⟩ : ColoredPart))
    set OR := oR.parts.map (fun k ↦ (⟨k, .red⟩ : ColoredPart))
    have her : (x ::ₘ (E + OB + OR)).erase x = E + OB + OR := Multiset.erase_cons_head x _
    have hfe : (E + OB + OR).filter (fun z ↦ Even z.size) = E :=
      filter_three_add _ E OB OR
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz; exact he_ev k hk)
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz;
                        exact Nat.not_even_iff_odd.mpr (hoB_odd k hk))
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz;
                        exact Nat.not_even_iff_odd.mpr (hoR_odd k hk))
    have hfB : (E + OB + OR).filter (fun z ↦ Odd z.size ∧ z.color = .blue) = OB := by
      rw [add_comm E OB]
      exact filter_three_add _ OB E OR
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hoB_odd k hk, rfl⟩)
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz;
                        exact fun h ↦ Nat.not_even_iff_odd.mpr h.1 (he_ev k hk))
        (fun z hz ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp)
    have hfR : (E + OB + OR).filter (fun z ↦ Odd z.size ∧ z.color = .red) = OR := by
      rw [add_comm (E + OB) OR, ← add_assoc]
      exact filter_three_add _ OR E OB
        (fun z hz ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hoR_odd k hk, rfl⟩)
        (fun z hz ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp)
        (fun z hz ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp)
    refine sigma_restricted_ext (Fin.ext ?_) ?_ ?_ ?_ ?_
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Even z.size) |>.map
        ColoredPart.size).sum = a.1; rw [her, hfe, map_size_map_mk, e.parts_sum]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Odd z.size ∧ z.color = .blue)
        |>.map ColoredPart.size).sum = b.1; rw [her, hfB, map_size_map_mk, oB.parts_sum]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Even z.size) |>.map
        ColoredPart.size) = e.parts; rw [her, hfe, map_size_map_mk]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Odd z.size ∧ z.color = .blue)
        |>.map ColoredPart.size) = oB.parts; rw [her, hfB, map_size_map_mk]
    · change (((x ::ₘ (E + OB + OR)).erase x).filter (fun z ↦ Odd z.size ∧ z.color = .red)
        |>.map ColoredPart.size) = oR.parts; rw [her, hfR, map_size_map_mk]

private theorem mk_card_bounded_eq_mul {R : Type*} [CommRing R] (x : ColoredPart)
    (hx_pos : 0 < x.size) (hx_col : Even x.size → x.color = .blue) (bd : ColoredPart → Prop)
    [DecidablePred bd] (hbd_x : bd x) :
    (PowerSeries.mk fun n ↦
        (((FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y).card : R)) =
      (X : R⟦X⟧) ^ x.size *
        ((PowerSeries.mk fun a ↦
            ((Nat.Partition.restricted a fun k ↦ Even k ∧ bd ⟨k, .blue⟩).card : R)) *
         (PowerSeries.mk fun b ↦
            ((Nat.Partition.restricted b fun k ↦ Odd k ∧ bd ⟨k, .blue⟩).card : R)) *
         (PowerSeries.mk fun c ↦
            ((Nat.Partition.restricted c fun k ↦ Odd k ∧ bd ⟨k, .red⟩).card : R))) := by
  let fE : R⟦X⟧ :=
    PowerSeries.mk fun a ↦ ((Nat.Partition.restricted a fun k ↦ Even k ∧ bd ⟨k, .blue⟩).card : R)
  let fOB : R⟦X⟧ :=
    PowerSeries.mk fun b ↦ ((Nat.Partition.restricted b fun k ↦ Odd k ∧ bd ⟨k, .blue⟩).card : R)
  let fOR : R⟦X⟧ :=
    PowerSeries.mk fun c ↦ ((Nat.Partition.restricted c fun k ↦ Odd k ∧ bd ⟨k, .red⟩).card : R)
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · have hsub : {π : TwoColorPartition n // π ∈ FSet n ∧ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y} ≃
        ((FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y) :=
      ⟨fun π ↦ ⟨π.1, Finset.mem_filter.mpr ⟨π.2.1, π.2.2⟩⟩,
       fun π ↦ ⟨π.1, (Finset.mem_filter.mp π.2).1, (Finset.mem_filter.mp π.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard : ((FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y).card =
        ∑ a ∈ Finset.range (n - x.size + 1), ∑ b ∈ Finset.range (n - x.size - a + 1),
          (Nat.Partition.restricted a fun k ↦ Even k ∧ bd ⟨k, .blue⟩).card *
            ((Nat.Partition.restricted b fun k ↦ Odd k ∧ bd ⟨k, .blue⟩).card *
              (Nat.Partition.restricted (n - x.size - a - b)
                fun k ↦ Odd k ∧ bd ⟨k, .red⟩).card) := by
      rw [← Fintype.card_coe, ← Fintype.card_congr hsub,
        Fintype.card_congr (fBoundedEquiv n x hx_pos hle hx_col bd hbd_x), Fintype.card_sigma]
      simp_rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]
      rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Fin (n - x.size - a + 1),
        (Nat.Partition.restricted a fun k ↦ Even k ∧ bd ⟨k, .blue⟩).card *
          ((Nat.Partition.restricted b.1 fun k ↦ Odd k ∧ bd ⟨k, .blue⟩).card *
            (Nat.Partition.restricted (n - x.size - a - b.1)
              fun k ↦ Odd k ∧ bd ⟨k, .red⟩).card)) (n - x.size + 1)]
      refine Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_eq_sum_range (fun b ↦
        (Nat.Partition.restricted a fun k ↦ Even k ∧ bd ⟨k, .blue⟩).card *
          ((Nat.Partition.restricted b fun k ↦ Odd k ∧ bd ⟨k, .blue⟩).card *
            (Nat.Partition.restricted (n - x.size - a - b)
              fun k ↦ Odd k ∧ bd ⟨k, .red⟩).card)) _
    change _ = (fE * fOB * fOR).coeff (n - x.size)
    rw [hcard, Nat.cast_sum]; simp_rw [Nat.cast_sum, Nat.cast_mul]
    rw [mul_assoc, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a d ↦ fE.coeff a * (fOB * fOR).coeff d)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b c ↦ fOB.coeff b * fOR.coeff c),
      Finset.mul_sum]
    simp [fE, fOB, fOR]
  · have hzero : ((FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
      have hle' := TwoColorPartition.le_of_mem_parts (Finset.mem_filter.mp hπ).2.1; omega
    rw [hzero, Finset.card_empty, Nat.cast_zero]

private theorem mk_card_bounded_eq_X_pow_mul_ringInverse {R : Type*} [CommRing R]
    (x : ColoredPart) (hx_pos : 0 < x.size) (hx_col : Even x.size → x.color = .blue)
    (bd : ColoredPart → Prop) [DecidablePred bd] (hbd_x : bd x)
    {PE POB POR : ℕ → Prop} [DecidablePred PE] [DecidablePred POB] [DecidablePred POR]
    {QE QOB QOR D : R⟦X⟧}
    (hE_iff : ∀ k, 0 < k → (Even k ∧ bd ⟨k, .blue⟩ ↔ PE k))
    (hOB_iff : ∀ k, 0 < k → (Odd k ∧ bd ⟨k, .blue⟩ ↔ POB k))
    (hOR_iff : ∀ k, 0 < k → (Odd k ∧ bd ⟨k, .red⟩ ↔ POR k))
    (hE : (PowerSeries.mk fun a ↦ ((Nat.Partition.restricted a PE).card : R)) * QE = 1)
    (hOB : (PowerSeries.mk fun b ↦ ((Nat.Partition.restricted b POB).card : R)) * QOB = 1)
    (hOR : (PowerSeries.mk fun c ↦ ((Nat.Partition.restricted c POR).card : R)) * QOR = 1)
    (hD : QE * QOB * QOR = D) :
    (PowerSeries.mk fun n ↦
        (((FSet n).filter fun π ↦ x ∈ π.parts ∧ ∀ y ∈ π.parts, bd y).card : R)) =
      (X : R⟦X⟧) ^ x.size * Ring.inverse D := by
  rw [mk_card_bounded_eq_mul x hx_pos hx_col bd hbd_x,
    restrictedSeries_congr hE_iff, restrictedSeries_congr hOB_iff, restrictedSeries_congr hOR_iff]
  congr 1; refine eq_ringInverse_of_mul_eq_one ?_; rw [← hD]
  calc ((PowerSeries.mk fun a ↦ ((Nat.Partition.restricted a PE).card : R)) *
          (PowerSeries.mk fun b ↦ ((Nat.Partition.restricted b POB).card : R)) *
          (PowerSeries.mk fun c ↦ ((Nat.Partition.restricted c POR).card : R))) *
        (QE * QOB * QOR)
      = ((PowerSeries.mk fun a ↦ ((Nat.Partition.restricted a PE).card : R)) * QE) *
        ((PowerSeries.mk fun b ↦ ((Nat.Partition.restricted b POB).card : R)) * QOB) *
        ((PowerSeries.mk fun c ↦ ((Nat.Partition.restricted c POR).card : R)) * QOR) := by ring
    _ = 1 := by rw [hE, hOB, hOR, one_mul, one_mul]

end ExtremalCombinatorics

/-! ### Generating Series Decompositions: `\eqref{F-gpt}`, `\eqref{F-spt}`, and `\eqref{gen F2}` -/

section SeriesDecompositions

private theorem f_zero_eq : F 0 = 1 := by
  rw [F_eq_overpartitionCount, Nat.Partition.overpartitionCount_zero]

private theorem le_blue_iff (k N : ℕ) (c : PartColor) :
    (⟨k, c⟩ : ColoredPart) ≤ ⟨N, .blue⟩ ↔ k ≤ N := by
  simp [ColoredPart.le_iff]; omega

private theorem blue_le_red_iff (k N : ℕ) :
    (⟨k, .blue⟩ : ColoredPart) ≤ ⟨N, .red⟩ ↔ k < N := by
  simp [ColoredPart.le_iff]

private theorem red_le_red_iff (k N : ℕ) :
    (⟨k, .red⟩ : ColoredPart) ≤ ⟨N, .red⟩ ↔ k ≤ N := by
  simp [ColoredPart.le_iff]; omega

private theorem blue_le_blue_iff (N k : ℕ) :
    (⟨N, .blue⟩ : ColoredPart) ≤ ⟨k, .blue⟩ ↔ N ≤ k := by
  simp [ColoredPart.le_iff]; omega

private theorem blue_le_red_iff' (N k : ℕ) :
    (⟨N, .blue⟩ : ColoredPart) ≤ ⟨k, .red⟩ ↔ N < k := by
  simp [ColoredPart.le_iff]

private theorem red_le_iff (N k : ℕ) (c : PartColor) :
    (⟨N, .red⟩ : ColoredPart) ≤ ⟨k, c⟩ ↔ N ≤ k := by
  simp [ColoredPart.le_iff]; omega

private theorem mk_card_FMaxSet_even_blue {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((FMaxSet n ⟨2 * (m + 1), .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * (m + 1)) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2) := by
  simp_rw [FMaxSet_def]
  refine mk_card_bounded_eq_X_pow_mul_ringInverse _ (by dsimp; omega) (fun _ ↦ rfl)
    (· ≤ ⟨2 * (m + 1), .blue⟩) le_rfl (fun k _ ↦ by simp only [le_blue_iff])
    (fun k _ ↦ by simp only [le_blue_iff, Nat.odd_iff]; omega)
    (fun k _ ↦ by simp only [le_blue_iff, Nat.odd_iff]; omega)
    (restricted_even_le_mul_qPochhammer (m + 1))
    (restricted_odd_lt_mul_qPochhammer (m + 1))
    (restricted_odd_lt_mul_qPochhammer (m + 1)) (by ring)

private theorem mk_card_FMaxSet_odd_blue {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((FMaxSet n ⟨2 * m + 1, .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2) := by
  simp_rw [FMaxSet_def]
  refine mk_card_bounded_eq_X_pow_mul_ringInverse _ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (· ≤ ⟨2 * m + 1, .blue⟩) le_rfl
    (fun k _ ↦ by simp only [le_blue_iff, Nat.even_iff]; omega)
    (fun k _ ↦ by simp only [le_blue_iff, Nat.odd_iff]; omega)
    (fun k _ ↦ by simp only [le_blue_iff, Nat.odd_iff]; omega)
    (restricted_even_le_mul_qPochhammer m) (restricted_odd_lt_mul_qPochhammer (m + 1))
    (restricted_odd_lt_mul_qPochhammer (m + 1)) (by ring)

private theorem mk_card_FMaxSet_odd_red {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((FMaxSet n ⟨2 * m + 1, .red⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m) := by
  simp_rw [FMaxSet_def]
  refine mk_card_bounded_eq_X_pow_mul_ringInverse _ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (· ≤ ⟨2 * m + 1, .red⟩) le_rfl
    (fun k _ ↦ by simp only [blue_le_red_iff, Nat.even_iff]; omega)
    (fun k _ ↦ by simp only [blue_le_red_iff, Nat.odd_iff]; omega)
    (fun k _ ↦ by simp only [red_le_red_iff, Nat.odd_iff]; omega)
    (restricted_even_le_mul_qPochhammer m) (restricted_odd_lt_mul_qPochhammer m)
    (restricted_odd_lt_mul_qPochhammer (m + 1)) (by ring)

private theorem mk_card_FMinSet_even_blue {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((FMinSet n ⟨2 * m + 2, .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 2) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2) := by
  simp_rw [FMinSet_def]
  refine mk_card_bounded_eq_X_pow_mul_ringInverse _ (by dsimp; omega) (fun _ ↦ rfl)
    (⟨2 * m + 2, .blue⟩ ≤ ·) le_rfl
    (fun k _ ↦ by simp only [blue_le_blue_iff])
    (fun k _ ↦ by simp only [blue_le_blue_iff, Nat.odd_iff]; omega)
    (fun k _ ↦ by simp only [blue_le_red_iff', Nat.odd_iff]; omega)
    (restricted_even_ge_mul_qPochInf m) (restricted_odd_ge_mul_qPochInf (m + 1))
    (restricted_odd_ge_mul_qPochInf (m + 1))
    (by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; ring)

private theorem mk_card_FMinSet_odd_blue {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((FMinSet n ⟨2 * m + 1, .blue⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2)) := by
  simp_rw [FMinSet_def]
  refine mk_card_bounded_eq_X_pow_mul_ringInverse _ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (⟨2 * m + 1, .blue⟩ ≤ ·) le_rfl
    (fun k _ ↦ by simp only [blue_le_blue_iff, Nat.even_iff]; omega)
    (fun k _ ↦ by simp only [blue_le_blue_iff])
    (fun k _ ↦ by simp only [blue_le_red_iff', Nat.odd_iff]; omega)
    (restricted_even_ge_mul_qPochInf m) (restricted_odd_ge_mul_qPochInf m)
    (restricted_odd_ge_mul_qPochInf (m + 1))
    (by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega])

private theorem mk_card_FMinSet_odd_red {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    (PowerSeries.mk fun n ↦ ((FMinSet n ⟨2 * m + 1, .red⟩).card : R)) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2) := by
  simp_rw [FMinSet_def]
  refine mk_card_bounded_eq_X_pow_mul_ringInverse _ (by dsimp; omega)
    (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))
    (⟨2 * m + 1, .red⟩ ≤ ·) le_rfl
    (fun k _ ↦ by simp only [red_le_iff, Nat.even_iff]; omega)
    (fun k _ ↦ by simp only [red_le_iff])
    (fun k _ ↦ by simp only [red_le_iff])
    (restricted_even_ge_mul_qPochInf m) (restricted_odd_ge_mul_qPochInf m)
    (restricted_odd_ge_mul_qPochInf m) (by ring)

private theorem gpt_term_combine {R : Type*} [CommRing R] (m : ℕ) :
    (X : R⟦X⟧) ^ (2 * m) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m ^ 2) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
      (X : R⟦X⟧) ^ (2 * m) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m ^ 2) *
        (1 + (X : R⟦X⟧) * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
          (X : R⟦X⟧) * Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2)) := by
  set D : R⟦X⟧ :=
    QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m ^ 2
  set u : R⟦X⟧ := 1 - (X : R⟦X⟧) ^ (2 * m + 1)
  have hu : IsUnit u := isUnit_one_sub_X_pow (by omega)
  have hD : IsUnit D :=
    (isUnit_qPochhammer (by simp) m).mul ((isUnit_qPochhammer (by simp) m).pow 2)
  have hstep : QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) =
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m * u := by
    rw [QAnalogue.qPochhammer_succ_right, ← pow_mul, ← pow_succ']
  have h2 : QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2 = D * u ^ 2 := by
    rw [hstep]; dsimp [D]; ring
  have h3 : QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) *
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m = D * u := by
    rw [hstep]; dsimp [D]; ring
  rw [h2, h3, ringInverse_mul_of_isUnit hD (hu.pow 2), ringInverse_mul_of_isUnit hD hu,
    pow_succ (X : R⟦X⟧) (2 * m)]
  ring

private theorem spt_term_combine {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (m : ℕ) :
    (X : R⟦X⟧) ^ (2 * m + 2) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2)) +
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2) =
      (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2) *
        ((X : R⟦X⟧) + Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
          Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2)) := by
  set E : R⟦X⟧ := qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
    qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2
  set u : R⟦X⟧ := 1 - (X : R⟦X⟧) ^ (2 * m + 1)
  have hu : IsUnit u := isUnit_one_sub_X_pow (by omega)
  have hE : IsUnit E :=
    (isUnit_qPochInf (by simp) (by simp)).mul ((isUnit_qPochInf (by simp) (by simp)).pow 2)
  have hq : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  have hshift : qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) =
      u * qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) := by
    have hs := qPochInf_eq_mul_shift ((X : R⟦X⟧) ^ (2 * m + 1)) hq
    rw [← pow_add, show 2 * m + 1 + 2 = 2 * m + 3 by omega] at hs; exact hs.symm
  have h2 : qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
      qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
      qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) = E * u := by
    rw [hshift]; dsimp [E]; ring
  have h3 : qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
      qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2 = E * u ^ 2 := by
    rw [hshift]; dsimp [E]; ring
  rw [h2, h3, ringInverse_mul_of_isUnit hE hu, ringInverse_mul_of_isUnit hE (hu.pow 2),
    pow_succ (X : R⟦X⟧) (2 * m + 1)]
  ring

section CommRingSectionFive
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Greatest-part generating-series identity `\eqref{F-gpt}` in `R⟦X⟧`. -/
theorem fSeries_eq_gpt_sum :
    fSeries R =
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m ^ 2)) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2)) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m)) := by
  ext n
  rw [map_add, map_add, coeff_fSeries,
    coeff_tsum_range _ (fun d ↦ d + 1) (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega), Finset.sum_range_succ']
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f_zero_eq]
  · have hzero : (((X : R⟦X⟧) ^ (2 * 0) * Ring.inverse
        (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) 0 *
          QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) 0 ^ 2)).coeff n) = 0 := by simp [hn.ne']
    have h1 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * (m + 1)) *
          Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
            QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2)).coeff n =
          ((FMaxSet n ⟨2 * (m + 1), .blue⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_FMaxSet_even_blue, PowerSeries.coeff_mk]
    have h2 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) *
          Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) ^ 2)).coeff n =
          ((FMaxSet n ⟨2 * m + 1, .blue⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_FMaxSet_odd_blue, PowerSeries.coeff_mk]
    have h3 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) *
          Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) *
            QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m)).coeff n =
          ((FMaxSet n ⟨2 * m + 1, .red⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_FMaxSet_odd_red, PowerSeries.coeff_mk]
    rw [hzero, add_zero, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_congr rfl h3, F_eq_sum_maxPart hn]
    push_cast; rfl

/-- Repaired smallest-part generating-series identity `\eqref{F-spt}` in `R⟦X⟧`, including the
leading `1 +` for the empty partition. -/
theorem fSeries_eq_one_add_spt_sum :
    fSeries R = 1 +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 2) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2))) +
      (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2)) := by
  ext n
  rw [map_add, map_add, map_add, coeff_fSeries,
    coeff_tsum_X_pow_mul_range 2 2 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega),
    coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f_zero_eq]
  · have h1 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 2) * Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)).coeff n =
          ((FMinSet n ⟨2 * m + 2, .blue⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_FMinSet_even_blue, PowerSeries.coeff_mk]
    have h2 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) * Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2))).coeff n =
          ((FMinSet n ⟨2 * m + 1, .blue⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_FMinSet_odd_blue, PowerSeries.coeff_mk]
    have h3 : ∀ m ∈ Finset.range n,
        ((X : R⟦X⟧) ^ (2 * m + 1) * Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2)).coeff n =
          ((FMinSet n ⟨2 * m + 1, .red⟩).card : R) := fun m _ ↦ by
      rw [← mk_card_FMinSet_odd_red, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), zero_add,
      Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
      F_eq_sum_minPart hn]
    push_cast; rfl

/-- Infinite `q`-Pochhammer form of `\eqref{gen F}`:
`fSeries R = Ring.inverse (qPochInf (X^2) (X^2) * qPochInf X (X^2) ^ 2)`. -/
theorem fSeries_eq_qPochInf_ringInverse :
    fSeries R =
      Ring.inverse (qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X : R⟦X⟧) (X ^ 2) ^ 2) := by
  have he : qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) := by
    rw [qPochInf_def]; congr 1; funext n
    rw [← pow_mul, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by omega]
  have ho : qPochInf (X : R⟦X⟧) (X ^ 2) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) := by
    rw [qPochInf_def]; congr 1; funext n; rw [← pow_mul, ← pow_succ']
  rw [fSeries_eq_tprod_ringInverse, he, ho, mul_comm]

/-- Combined greatest-part form of `\eqref{gen F2}` in `R⟦X⟧`. -/
theorem f_gpt_combined_eq_fSeries :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m) *
      Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
        QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m ^ 2) *
      (1 + (X : R⟦X⟧) * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
        (X : R⟦X⟧) * Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) = fSeries R := by
  rw [fSeries_eq_gpt_sum,
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _),
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ by rw [map_add, coeff_X_pow_mul_eq_zero_of_lt (by omega),
        coeff_X_pow_mul_eq_zero_of_lt (by omega), add_zero])
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)]
  congr 1; funext m; exact (gpt_term_combine m).symm

/-- Combined smallest-part form of `\eqref{gen F2}` in `R⟦X⟧`. -/
theorem one_add_f_spt_combined_eq_fSeries :
    1 + (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
        qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2) *
      ((X : R⟦X⟧) + Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
        Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) = fSeries R := by
  rw [fSeries_eq_one_add_spt_sum, add_assoc (1 : R⟦X⟧), add_assoc (1 : R⟦X⟧)]
  congr 1
  rw [tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _),
    tsum_add_tsum_of_coeff_zero _ _ (fun d ↦ d + 1)
      (fun _ _ _ ↦ by rw [map_add, coeff_X_pow_mul_eq_zero_of_lt (by omega),
        coeff_X_pow_mul_eq_zero_of_lt (by omega), add_zero])
      (fun _ _ _ ↦ coeff_X_pow_mul_eq_zero_of_lt (by omega) _)]
  congr 1; funext m; exact (spt_term_combine m).symm

/-- Combined Section 5 `q`-series chain `\eqref{gen F2}` in `R⟦X⟧`. -/
theorem f_genF2_identities :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m) *
      Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
        QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) m ^ 2) *
      (1 + (X : R⟦X⟧) * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
        (X : R⟦X⟧) * Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) =
    1 + (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
        qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2) *
      ((X : R⟦X⟧) + Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
        Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) ∧
    1 + (∑' m : ℕ, (X : R⟦X⟧) ^ (2 * m + 1) *
      Ring.inverse (qPochInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
        qPochInf ((X : R⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2) *
      ((X : R⟦X⟧) + Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1)) +
        Ring.inverse ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) ^ 2))) =
    Ring.inverse (qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X : R⟦X⟧) (X ^ 2) ^ 2) :=
  ⟨(f_gpt_combined_eq_fSeries R).trans (one_add_f_spt_combined_eq_fSeries R).symm,
    (one_add_f_spt_combined_eq_fSeries R).trans (fSeries_eq_qPochInf_ringInverse R)⟩

end CommRingSectionFive

section FieldSectionFive
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Greatest-part generating-series identity `\eqref{F-gpt}` over a Hausdorff field `K`. -/
theorem fSeries_eq_gpt_sum_inv :
    fSeries K =
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m) *
        (QAnalogue.qPochhammer ((X : K⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) m ^ 2)⁻¹) +
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer ((X : K⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) (m + 1) ^ 2)⁻¹) +
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
        (QAnalogue.qPochhammer ((X : K⟦X⟧) ^ 2) (X ^ 2) m *
          QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) (m + 1) *
          QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) m)⁻¹) := by
  rw [fSeries_eq_gpt_sum]
  congr 2
  · congr 1; funext m; congr 1
    exact ringInverse_eq_inv_of_isUnit
      ((isUnit_qPochhammer (by simp) m).mul ((isUnit_qPochhammer (by simp) m).pow 2))
  · congr 1; funext m; congr 1
    exact ringInverse_eq_inv_of_isUnit
      ((isUnit_qPochhammer (by simp) m).mul ((isUnit_qPochhammer (by simp) (m + 1)).pow 2))
  · funext m; congr 1
    exact ringInverse_eq_inv_of_isUnit
      (((isUnit_qPochhammer (by simp) m).mul (isUnit_qPochhammer (by simp) (m + 1))).mul
        (isUnit_qPochhammer (by simp) m))

/-- Repaired smallest-part generating-series identity `\eqref{F-spt}` over a Hausdorff field `K`,
including the leading `1 +` for the empty partition. -/
theorem fSeries_eq_one_add_spt_sum_inv :
    fSeries K = 1 +
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 2) *
        (qPochInf ((X : K⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : K⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)⁻¹) +
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
        (qPochInf ((X : K⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : K⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
          qPochInf ((X : K⟦X⟧) ^ (2 * m + 3)) (X ^ 2))⁻¹) +
      (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
        (qPochInf ((X : K⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : K⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2)⁻¹) := by
  rw [fSeries_eq_one_add_spt_sum]
  congr 2
  · congr 1; congr 1; funext m; congr 1
    exact ringInverse_eq_inv_of_isUnit
      ((isUnit_qPochInf (by simp) (by simp)).mul ((isUnit_qPochInf (by simp) (by simp)).pow 2))
  · congr 1; funext m; congr 1
    exact ringInverse_eq_inv_of_isUnit
      (((isUnit_qPochInf (by simp) (by simp)).mul (isUnit_qPochInf (by simp) (by simp))).mul
        (isUnit_qPochInf (by simp) (by simp)))
  · funext m; congr 1
    exact ringInverse_eq_inv_of_isUnit
      ((isUnit_qPochInf (by simp) (by simp)).mul ((isUnit_qPochInf (by simp) (by simp)).pow 2))

/-- Infinite `q`-Pochhammer form of `\eqref{gen F}` over a Hausdorff field `K`. -/
theorem fSeries_eq_qPochInf_inv :
    fSeries K = (qPochInf ((X : K⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X : K⟦X⟧) (X ^ 2) ^ 2)⁻¹ := by
  rw [fSeries_eq_qPochInf_ringInverse]
  exact ringInverse_eq_inv_of_isUnit
    ((isUnit_qPochInf (by simp) (by simp)).mul ((isUnit_qPochInf (by simp) (by simp)).pow 2))

/-- Combined greatest-part form of `\eqref{gen F2}` over a Hausdorff field `K`. -/
theorem f_gpt_combined_eq_fSeries_inv :
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m) *
      (QAnalogue.qPochhammer ((X : K⟦X⟧) ^ 2) (X ^ 2) m *
        QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) m ^ 2)⁻¹ *
      (1 + (X : K⟦X⟧) * (1 - (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        (X : K⟦X⟧) * ((1 - (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) = fSeries K := by
  rw [← f_gpt_combined_eq_fSeries]
  congr 1; funext m
  rw [ringInverse_eq_inv_of_isUnit
      ((isUnit_qPochhammer (by simp) m).mul ((isUnit_qPochhammer (by simp) m).pow 2)),
    ringInverse_eq_inv_of_isUnit (isUnit_one_sub_X_pow (by omega)),
    ringInverse_eq_inv_of_isUnit ((isUnit_one_sub_X_pow (by omega)).pow 2)]

/-- Combined smallest-part form of `\eqref{gen F2}` over a Hausdorff field `K`. -/
theorem one_add_f_spt_combined_eq_fSeries_inv :
    1 + (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf ((X : K⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
        qPochInf ((X : K⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)⁻¹ *
      ((X : K⟦X⟧) + (1 - (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        ((1 - (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) = fSeries K := by
  rw [← one_add_f_spt_combined_eq_fSeries]
  congr 2; funext m
  rw [ringInverse_eq_inv_of_isUnit
      ((isUnit_qPochInf (by simp) (by simp)).mul ((isUnit_qPochInf (by simp) (by simp)).pow 2)),
    ringInverse_eq_inv_of_isUnit (isUnit_one_sub_X_pow (by omega)),
    ringInverse_eq_inv_of_isUnit ((isUnit_one_sub_X_pow (by omega)).pow 2)]

/-- Combined Section 5 `q`-series chain `\eqref{gen F2}` over a Hausdorff field `K`. -/
theorem f_genF2_identities_inv :
    (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m) *
      (QAnalogue.qPochhammer ((X : K⟦X⟧) ^ 2) (X ^ 2) m *
        QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) m ^ 2)⁻¹ *
      (1 + (X : K⟦X⟧) * (1 - (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        (X : K⟦X⟧) * ((1 - (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) =
    1 + (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf ((X : K⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
        qPochInf ((X : K⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)⁻¹ *
      ((X : K⟦X⟧) + (1 - (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        ((1 - (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) ∧
    1 + (∑' m : ℕ, (X : K⟦X⟧) ^ (2 * m + 1) *
      (qPochInf ((X : K⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
        qPochInf ((X : K⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)⁻¹ *
      ((X : K⟦X⟧) + (1 - (X : K⟦X⟧) ^ (2 * m + 1))⁻¹ +
        ((1 - (X : K⟦X⟧) ^ (2 * m + 1)) ^ 2)⁻¹)) =
    (qPochInf ((X : K⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X : K⟦X⟧) (X ^ 2) ^ 2)⁻¹ :=
  ⟨(f_gpt_combined_eq_fSeries_inv K).trans (one_add_f_spt_combined_eq_fSeries_inv K).symm,
    (one_add_f_spt_combined_eq_fSeries_inv K).trans (fSeries_eq_qPochInf_inv K)⟩

end FieldSectionFive

/-- Disproof of the literal statement of `\eqref{F-spt}` (`GEA-MEL_2-color_even1colr.tex:450-455`)
without the leading `1 +`: at `coeff 0`, the RHS vanishes (`0`), whereas `(fSeries ℤ).coeff 0 =
F 0 = 1`. -/
theorem literal_F_spt_false :
    fSeries ℤ ≠
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 2) *
        Ring.inverse (qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)) +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
          qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 3)) (X ^ 2))) +
      (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
        Ring.inverse (qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
          qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2)) := by
  intro h
  have hc := congrArg (PowerSeries.coeff 0) h
  have hr :
      ((∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 2) *
          Ring.inverse (qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
            qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 3)) (X ^ 2) ^ 2)) +
        (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
          Ring.inverse (qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
            qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 1)) (X ^ 2) *
            qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 3)) (X ^ 2))) +
        (∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * m + 1) *
          Ring.inverse (qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 2)) (X ^ 2) *
            qPochInf ((X : ℤ⟦X⟧) ^ (2 * m + 1)) (X ^ 2) ^ 2))).coeff 0 = 0 := by
    rw [map_add, map_add,
      coeff_tsum_X_pow_mul_range 2 2 (by omega) (by omega),
      coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega),
      coeff_tsum_X_pow_mul_range 2 1 (by omega) (by omega)]
    simp
  rw [coeff_fSeries, f_zero_eq, Nat.cast_one, hr] at hc
  omega

end SeriesDecompositions

end Papers.arxiv_2512_23391
