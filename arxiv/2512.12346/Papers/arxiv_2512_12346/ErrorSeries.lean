module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2512_12346.FormalQPochhammer
public import Papers.arxiv_2512_12346.Partitions
public import Papers.arxiv_2512_12346.PartitionCGeneratingFunction
public import Papers.arxiv_2512_12346.PartitionDGeneratingFunction
public import Papers.arxiv_2512_12346.AndrewsKumarYeeIdentity

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Repaired Error Series, Section 2 Identity, and General-m Theorems 1.4 and 1.7

This module formalizes the Section-2-faithful base-$q^m$ repair of eq. `(1.7)`
(`errorPowerSeries`, `glaisherE`, `errorSeries`), proving the general-$m$ Section 2
generating-function identity `(2.4)`, Theorem 1.4 for all
$m \ge 2$ and $n \in \mathbb{N}$, Theorem 1.7 for all
$m \ge 2$ and $n \ge 1$, the $m = 2$ telescoping evaluation `errorPowerSeries_two`, and
absolute summability `summable_errorSeries` on $\lVert q \rVert < 1$, from George E. Andrews
and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`, 2026).

## Main declarations

* `errorPowerSeries`, `glaisherE`, `errorSeries`, `glaisherE_eq_sum_range_coeff`.
* `powerSeries_glaisherC_eq_add_error`,
  `glaisherC_eq_add_glaisherE_div`,
  `mul_glaisherC_eq_glaisherD_add_glaisherE`, `glaisherE_eq_int`,
  `theorem_1_7`.
* `glaisherE_zero`, `glaisherE_one`, `glaisherE_two_zero`, `glaisherE_two_one`,
  `glaisherE_two_add_two`, `errorPowerSeries_two`, `summable_errorSeries`.

## Formalization notes

Replacing the misprinted base-$q$ factor `(q^{m(n+1)}; q)_\infty` in eq. `(1.7)` and line 202
of `arXiv:2512.12346v3` by `(q^{m(n+1)}; q^m)_\infty` (matching line 200 of Section 2) yields
Theorem 1.4 and Theorem 1.7 for every $m \ge 2$. See `ErrorSeriesLiteral.lean` for the literal
counterexamples and `Papers/arxiv_2512_12346/README.md`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 4. Repaired base-$q^m$ error series, Section 2, Theorems 1.4 and 1.7 -/

/-- Repaired formal error series $\varepsilon_m(X)$ from Section 2 (`(q^{m(n+1)}; q^m)_\infty`). -/
noncomputable def errorPowerSeries (m : ℕ) : ℂ⟦X⟧ :=
  ∑' n : ℕ, PowerSeries.X ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m *
    ∑ j ∈ Finset.Icc 1 (m - 1), PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1

/-- Definitional unfolding of `errorPowerSeries`. -/
theorem errorPowerSeries_def (m : ℕ) : errorPowerSeries m =
    ∑' n : ℕ, PowerSeries.X ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m *
      ∑ j ∈ Finset.Icc 1 (m - 1),
        PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1 := by
  rw [errorPowerSeries]

/-- Coefficient $E_m(n)$ of $X^n$ in `errorPowerSeries m`. -/
noncomputable def glaisherE (m n : ℕ) : ℂ := PowerSeries.coeff n (errorPowerSeries m)

/-- Definitional unfolding of `glaisherE`. -/
theorem glaisherE_def (m n : ℕ) : glaisherE m n = PowerSeries.coeff n (errorPowerSeries m) := by
  rw [glaisherE]

/-- Degree-`d` finite cutoff formula for `glaisherE m d` when $m \ge 1$. -/
theorem glaisherE_eq_sum_range_coeff {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    glaisherE m d = ∑ n ∈ Finset.range (d / m + 1), PowerSeries.coeff d
      (PowerSeries.X ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m *
        ∑ j ∈ Finset.Icc 1 (m - 1),
          PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1) := by
  rw [glaisherE_def, errorPowerSeries_def]
  exact coeff_tsum_of_X_pow_dvd hm _ (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) d

/-- Repaired analytic complex error series $\varepsilon_m(q)$ from Section 2. -/
noncomputable def errorSeries (m : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ m) *
    ∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹

/-- Definitional unfolding of `errorSeries`. -/
theorem errorSeries_def (m : ℕ) (q : ℂ) : errorSeries m q =
    ∑' n : ℕ, q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ m) *
      ∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹ := by
  rw [errorSeries]


private theorem map_qPochhammerInfPS_int_to_complex {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    PowerSeries.map (Int.castRingHom ℂ)
        (∏' i : ℕ, ((1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (s + step * i))) =
      qPochhammerInfPS (1 : ℂ) s step := by
  rw [show (∏' i : ℕ, ((1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (s + step * i))) =
      qPochhammerInfPS (1 : ℤ) s step by rw [qPochhammerInfPS_def]; simp only [map_one, one_mul]]
  ext d; rw [PowerSeries.coeff_map, coeff_qPochhammerInfPS (1 : ℤ) hs hstep d,
    coeff_qPochhammerInfPS (1 : ℂ) hs hstep d, ← PowerSeries.coeff_map]
  congr 1; rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp

private theorem powerSeries_glaisherC_eq_complex {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherC m n : ℂ)) =
      ∑' n : ℕ, TauCeti.qPochhammer ((PowerSeries.X : ℂ⟦X⟧) ^ m) (PowerSeries.X ^ m) n *
        (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X (m * n)) 1 := by
  have hm₁ : 1 ≤ m := by omega
  ext d; rw [PowerSeries.coeff_mk, coeff_tsum_of_X_pow_dvd hm₁ _
    (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_left _ _) _) d]
  have hZ := congrArg (Int.castRingHom ℂ) (glaisherC_eq_sum_range_coeff hm d)
  simp only [map_natCast, map_sum] at hZ; rw [hZ]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← PowerSeries.coeff_map]; congr 1
  rw [map_mul, map_mul, map_pow, PowerSeries.map_X, TauCeti.map_qPochhammer, map_pow,
    PowerSeries.map_X, map_invOfUnit _ _ (by
      simpa [pow_one] using constantCoeff_qPochhammer_X_pow (R := ℤ) le_rfl (m * n)),
    TauCeti.map_qPochhammer, PowerSeries.map_X]

private theorem powerSeries_glaisherD_eq_complex {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherD m n : ℂ)) =
      ∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) * qPochhammerInfPS (1 : ℂ) (m * (j + 1)) m *
        PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (j + 1) 1) 1 := by
  have hm₁ : 1 ≤ m := by omega
  ext d; rw [PowerSeries.coeff_mk, coeff_tsum_of_X_pow_dvd hm₁ _
    (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) d]
  have hZ := congrArg (Int.castRingHom ℂ) (glaisherD_eq_sum_range_coeff hm d)
  simp only [map_natCast, map_sum] at hZ; rw [hZ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← PowerSeries.coeff_map]; congr 1
  have hrew1 : (fun i : ℕ ↦ (1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i))) =
      fun i : ℕ ↦ (1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1) + m * i) := by
    ext1 i; congr 2; ring
  have hrew2 : (fun i : ℕ ↦ (1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i)) =
      fun i : ℕ ↦ (1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1) + 1 * i) := by
    ext1 i; congr 2; ring
  rw [map_mul, map_mul, map_pow, PowerSeries.map_X, hrew1, hrew2,
    map_qPochhammerInfPS_int_to_complex (Nat.mul_pos hm₁ (Nat.succ_pos j)) hm₁,
    map_invOfUnit _ _ (by
      rw [show (∏' i : ℕ, ((1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1) + 1 * i))) =
        qPochhammerInfPS (1 : ℤ) (j + 1) 1 by rw [qPochhammerInfPS_def]; simp only [map_one,
          one_mul]]; exact constantCoeff_qPochhammerInfPS (1 : ℤ) (Nat.succ_pos j) le_rfl),
    map_qPochhammerInfPS_int_to_complex (Nat.succ_pos j) le_rfl]

private theorem section2_double_sum_identity {m : ℕ} (hm : 2 ≤ m) :
    PowerSeries.C (m : ℂ) *
      (∑' n : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X (m * n)) 1 *
        PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m) 1) =
    ∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) *
      PowerSeries.invOfUnit
        (TauCeti.qPochhammer ((PowerSeries.X : ℂ⟦X⟧) ^ m) (PowerSeries.X ^ m) j) 1 *
      ∑ k ∈ Finset.range m, PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ k) (j + 1) 1) 1 := by
  have hm₁ : 1 ≤ m := by omega
  set invX : ℕ → ℂ⟦X⟧ := fun n ↦
    PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1
  set invXm : ℕ → ℂ⟦X⟧ := fun j ↦
    PowerSeries.invOfUnit (TauCeti.qPochhammer ((PowerSeries.X : ℂ⟦X⟧) ^ m) (PowerSeries.X ^ m) j) 1
  set T : ℕ → ℕ → ℂ⟦X⟧ := fun n j ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (n + n * j + m * j) * invX n * invXm j
  have hgt_mul : ∀ d r : ℕ, r ∉ Finset.range (d / m + 1) → d + 1 ≤ m * r := fun d r hr ↦ by
    rw [Finset.mem_range, not_lt] at hr; have := Nat.div_add_mod d m; have := Nat.mod_lt d hm₁
    have hmul := Nat.mul_le_mul_left m hr; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  ext d; rw [PowerSeries.coeff_C_mul]
  have hkill : ∀ p q : ℂ⟦X⟧, ∀ k : ℕ, d + 1 ≤ k →
      PowerSeries.coeff d ((PowerSeries.X : ℂ⟦X⟧) ^ k * p * q) = 0 := fun p q k hk ↦
    (PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _) _)) d (Nat.lt_succ_self d)
  have hsub : Finset.range (d / m + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self d m))
  have hL : PowerSeries.coeff d (∑' n : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) * invX (m * n) *
        PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m) 1) =
      ∑ n ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (T (m * n) j) := by
    rw [coeff_tsum_of_X_pow_dvd hm₁ _ (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) d,
      Finset.sum_subset hsub (fun n _ hn ↦ hkill _ _ _ (hgt_mul d n hn))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [invOfUnit_qPochhammerInfPS_eq (1 : ℂ) (Nat.mul_pos hm₁ (Nat.succ_pos n)) hm₁,
      mul_tsum_of_hasSum _ (hasSum_euler_inv_terms (1 : ℂ) (Nat.mul_pos hm₁ (Nat.succ_pos n))),
      show (fun j : ℕ ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) * invX (m * n) *
          ((PowerSeries.C (1 : ℂ) * PowerSeries.X ^ (m * (n + 1))) ^ j * invXm j)) =
        fun j : ℕ ↦ T (m * n) j from funext fun j ↦ by
          simp only [T, map_one, one_mul, ← pow_mul]
          rw [← show m * n + m * (n + 1) * j = m * n + m * n * j + m * j by ring, pow_add]; ring,
      coeff_tsum_of_X_pow_dvd hm₁ (fun j ↦ T (m * n) j) (fun j ↦
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _) d]
    exact Finset.sum_subset hsub fun j _ hj ↦ hkill _ _ _ (by have := hgt_mul d j hj; omega)
  have hR : PowerSeries.coeff d (∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) * invXm j *
        ∑ k ∈ Finset.range m, PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ k) (j + 1) 1) 1) =
      ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        (∑ k ∈ Finset.range m, zeta m ^ (k * n)) * PowerSeries.coeff d (T n j) := by
    rw [coeff_tsum_of_X_pow_dvd hm₁ _ (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) d,
      Finset.sum_subset hsub (fun j _ hj ↦ hkill _ _ _ (hgt_mul d j hj))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, map_sum]
    have hinner : ∀ k ∈ Finset.range m, PowerSeries.coeff d ((PowerSeries.X : ℂ⟦X⟧) ^ (m * j) *
          invXm j * PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ k) (j + 1) 1) 1) =
        ∑ n ∈ Finset.range (d + 1), zeta m ^ (k * n) * PowerSeries.coeff d (T n j) := fun k _ ↦ by
      rw [invOfUnit_qPochhammerInfPS_eq (zeta m ^ k) (Nat.succ_pos j) le_rfl,
        mul_tsum_of_hasSum _ (hasSum_euler_inv_terms (zeta m ^ k) (Nat.succ_pos j)),
        show (fun n : ℕ ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) * invXm j *
            ((PowerSeries.C (zeta m ^ k) * PowerSeries.X ^ (j + 1)) ^ n * PowerSeries.invOfUnit
              (TauCeti.qPochhammer ((PowerSeries.X : ℂ⟦X⟧) ^ 1) (PowerSeries.X ^ 1) n) 1)) =
          fun n : ℕ ↦ PowerSeries.C (zeta m ^ (k * n)) * T n j from funext fun n ↦ by
            simp only [T, invX, pow_one, mul_pow, ← map_pow, ← pow_mul]
            rw [← show m * j + (j + 1) * n = n + n * j + m * j by ring, pow_add]; ring,
        coeff_tsum_of_X_pow_dvd le_rfl (fun n ↦ PowerSeries.C (zeta m ^ (k * n)) * T n j)
          (fun n ↦ by
            rw [one_mul]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _) _) d, Nat.div_one]
      exact Finset.sum_congr rfl fun n _ ↦ PowerSeries.coeff_C_mul d (T n j) (zeta m ^ (k * n))
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hL, hR, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [sum_zeta_pow hm₁, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [← Finset.sum_subset hsub (fun r _ hr ↦ hkill _ _ _ (by have := hgt_mul d r hr; omega)),
    Finset.mul_sum]
  refine Finset.sum_nbij' (fun r ↦ m * r) (fun n ↦ n / m) ?_ ?_
    (fun r _ ↦ Nat.mul_div_cancel_left r hm₁)
    (fun n hn ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2) (fun _ _ ↦ rfl)
  · intro r hr; rw [Finset.mem_range] at hr
    have hle : m * r ≤ d := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm₁).mp (Nat.lt_succ_iff.mp hr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right m r⟩
  · intro n hn; obtain ⟨hn_lt, _⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at hn_lt ⊢
    exact Nat.lt_succ_iff.mpr (Nat.div_le_div_right (Nat.lt_succ_iff.mp hn_lt))

/-- **Section 2 general-$m$ generating-function identity** (eq. `(2.4)` with repaired base $q^m$):
for $m \ge 2$,
$$m \sum_{n=0}^{\infty} C_m(n) X^n = \sum_{n=0}^{\infty} D_m(n) X^n + \varepsilon_m(X).$$ -/
theorem powerSeries_glaisherC_eq_add_error {m : ℕ} (hm : 2 ≤ m) :
    PowerSeries.C (m : ℂ) * (PowerSeries.mk fun n ↦ (glaisherC m n : ℂ)) =
      (PowerSeries.mk fun n ↦ (glaisherD m n : ℂ)) + errorPowerSeries m := by
  have hm₁ : 1 ≤ m := by omega
  set Qm : ℕ → ℂ⟦X⟧ :=
    fun n ↦ TauCeti.qPochhammer ((PowerSeries.X : ℂ⟦X⟧) ^ m) (PowerSeries.X ^ m) n
  have hQm_mul : ∀ n : ℕ, Qm n * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m =
      qPochhammerInfPS (1 : ℂ) m m := fun n ↦ by
    simpa [Qm, show m + m * n = m * (n + 1) by ring] using
      qPochhammer_mul_qPochhammerInfPS (1 : ℂ) hm₁ hm₁ n
  have hq_factor : ∀ n : ℕ, Qm n = qPochhammerInfPS (1 : ℂ) m m *
      PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m) 1 := fun n ↦ by
    have hinv := PowerSeries.mul_invOfUnit (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m) 1
      (by simpa using constantCoeff_qPochhammerInfPS (1 : ℂ) (Nat.mul_pos hm₁ (Nat.succ_pos n)) hm₁)
    rw [← hQm_mul n, mul_assoc, hinv, mul_one]
  have hhs : ∀ f : ℕ → ℂ⟦X⟧, (∀ n, (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) ∣ f n) →
      HasSum f (∑' n, f n) := fun f hf ↦ (hasSum_of_X_pow_dvd hm₁ f hf).summable.hasSum
  have hC : (PowerSeries.mk fun n ↦ (glaisherC m n : ℂ)) = qPochhammerInfPS (1 : ℂ) m m *
      ∑' n : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) * PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X (m * n)) 1 *
        PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) m) 1 := by
    rw [powerSeries_glaisherC_eq_complex hm,
      mul_tsum_of_hasSum _ (hhs _ fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _)]
    refine tsum_congr fun n ↦ ?_; change Qm n * _ * _ = _; rw [hq_factor n]; ring
  have hS_D := hhs (fun j : ℕ ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) *
    qPochhammerInfPS (1 : ℂ) (m * (j + 1)) m *
    PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (j + 1) 1) 1)
    fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hS_E := hhs (fun j : ℕ ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) *
    qPochhammerInfPS (1 : ℂ) (m * (j + 1)) m * ∑ k ∈ Finset.Icc 1 (m - 1),
      PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ k) (j + 1) 1) 1)
    fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [hC, mul_left_comm, section2_double_sum_identity hm, mul_tsum_of_hasSum _ (hhs _ fun _ ↦
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _), powerSeries_glaisherD_eq_complex hm,
    errorPowerSeries_def, ← (hS_D.add hS_E).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have htail : qPochhammerInfPS (1 : ℂ) m m * PowerSeries.invOfUnit (Qm j) 1 =
      qPochhammerInfPS (1 : ℂ) (m * (j + 1)) m := by
    have hinv := PowerSeries.mul_invOfUnit (Qm j) 1
      (by simpa [Qm] using constantCoeff_qPochhammer_X_pow (R := ℂ) hm₁ j)
    rw [← hQm_mul j]; linear_combination qPochhammerInfPS (1 : ℂ) (m * (j + 1)) m * hinv
  have hsplit : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hterm : qPochhammerInfPS (1 : ℂ) m m *
      ((PowerSeries.X : ℂ⟦X⟧) ^ (m * j) * PowerSeries.invOfUnit (Qm j) 1) =
      (PowerSeries.X : ℂ⟦X⟧) ^ (m * j) * qPochhammerInfPS (1 : ℂ) (m * (j + 1)) m := by
    rw [mul_left_comm, htail]
  change qPochhammerInfPS (1 : ℂ) m m * ((PowerSeries.X : ℂ⟦X⟧) ^ (m * j) *
      PowerSeries.invOfUnit (Qm j) 1 *
    ∑ k ∈ Finset.range m, PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ k) (j + 1) 1) 1) = _
  rw [← mul_assoc (qPochhammerInfPS (1 : ℂ) m m), hterm, hsplit, Finset.sum_insert (by simp),
    pow_zero]; ring

/-- **Theorem 1.4**: for $m \ge 2$ and $n \in \mathbb{N}$,
$C_m(n) = (D_m(n) + E_m(n)) / m$. -/
theorem glaisherC_eq_add_glaisherE_div {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (glaisherC m n : ℂ) = ((glaisherD m n : ℂ) + glaisherE m n) / m := by
  have hc := congrArg (PowerSeries.coeff n) (powerSeries_glaisherC_eq_add_error hm)
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_add, ← glaisherE_def] at hc
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by rw [mul_comm, hc])

/-- Multiplicative form of Theorem 1.4: $m C_m(n) = D_m(n) + E_m(n)$. -/
theorem mul_glaisherC_eq_glaisherD_add_glaisherE {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (m : ℂ) * (glaisherC m n : ℂ) = (glaisherD m n : ℂ) + glaisherE m n := by
  have hc := congrArg (PowerSeries.coeff n) (powerSeries_glaisherC_eq_add_error hm)
  simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_add, ← glaisherE_def] using hc

/-- Integrality formula for $E_m(n)$: $E_m(n) = m C_m(n) - D_m(n) \in \mathbb{Z}$. -/
theorem glaisherE_eq_int {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    glaisherE m n = (((m * glaisherC m n : ℤ) - glaisherD m n : ℤ) : ℂ) := by
  have h := mul_glaisherC_eq_glaisherD_add_glaisherE hm n
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]; linear_combination -h

/-- **Theorem 1.7**: for all $m \ge 2$ and $n \ge 1$,
$A_m(n) = B_m(n) = \sum_{k=1}^{m-2} B_m^{(k)}(n) + C_m(n + 1) =
\sum_{k=1}^{m-2} B_m^{(k)}(n) + (D_m(n + 1) + E_m(n + 1)) / m$. -/
theorem theorem_1_7 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (glaisherA m n : ℂ) = (glaisherB m n : ℂ) ∧ (glaisherB m n : ℂ) =
      (∑ k ∈ Finset.Icc 1 (m - 2), (glaisherBMod m k n : ℂ)) + (glaisherC m (n + 1) : ℂ) ∧
      (∑ k ∈ Finset.Icc 1 (m - 2), (glaisherBMod m k n : ℂ)) + (glaisherC m (n + 1) : ℂ) =
        (∑ k ∈ Finset.Icc 1 (m - 2), (glaisherBMod m k n : ℂ)) +
          ((glaisherD m (n + 1) : ℂ) + glaisherE m (n + 1)) / m := by
  obtain ⟨h1, h2⟩ := glaisherA_eq_sum_glaisherBMod_add_glaisherC_succ hm hn
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
  rw [glaisherC_eq_add_glaisherE_div hm (n + 1)]

/-- At $n = 0$ and $m \ge 2$, $E_m(0) = m - 1$. -/
@[simp] theorem glaisherE_zero {m : ℕ} (hm : 2 ≤ m) : glaisherE m 0 = (m : ℂ) - 1 := by
  rw [glaisherE_eq_int hm 0, glaisherC_zero, glaisherD_zero_right (by omega)]
  push_cast; ring

/-- At $n = 1$ and $m \ge 2$, $E_m(1) = -1$. -/
@[simp] theorem glaisherE_one {m : ℕ} (hm : 2 ≤ m) : glaisherE m 1 = -1 := by
  rw [glaisherE_eq_int hm 1, glaisherC_eq_zero_of_lt le_rfl hm, glaisherD_one_right hm]
  push_cast; ring

/-- At $(m, n) = (2, 0)$, $E_2(0) = 1$. -/
theorem glaisherE_two_zero : glaisherE 2 0 = 1 := by rw [glaisherE_zero le_rfl]; norm_num

/-- At $(m, n) = (2, 1)$, $E_2(1) = -1$. -/
theorem glaisherE_two_one : glaisherE 2 1 = -1 := glaisherE_one le_rfl

/-- For all $n \in \mathbb{N}$, $E_2(n + 2) = 0$. -/
@[simp] theorem glaisherE_two_add_two (n : ℕ) : glaisherE 2 (n + 2) = 0 := by
  rw [glaisherE_eq_int le_rfl (n + 2)]
  have hCD : (2 : ℂ) * (glaisherC 2 (n + 2) : ℂ) = (glaisherD 2 (n + 2) : ℂ) := by
    exact_mod_cast two_mul_glaisherC_two_succ_eq_glaisherD_two_succ (n := n + 1) (by omega)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]; linear_combination hCD

/-- At $m = 2$, the repaired error power series telescopes to $\varepsilon_2(X) = 1 - X$. -/
theorem errorPowerSeries_two : errorPowerSeries 2 = 1 - PowerSeries.X := by
  ext d; rw [← glaisherE_def]; rcases d with _ | _ | k
  · simp only [glaisherE_two_zero, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
      ↓reduceIte, zero_ne_one, sub_zero]
  · rw [show (0 : ℕ) + 1 = 1 from rfl]
    simp only [glaisherE_two_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
      one_ne_zero, ↓reduceIte, zero_sub]
  · rw [show k + 1 + 1 = k + 2 from rfl]
    simp only [glaisherE_two_add_two, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
      show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte, sub_self]


/-- Absolute summability of `errorSeries m q` on $\lVert q \rVert < 1$ for every $m \ge 2$. -/
theorem summable_errorSeries {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ m) *
      ∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹ := by
  have hqm : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  let B₁ : ℝ := 2 * Real.exp (1 / (1 - ‖q ^ m‖))
  have hnum_le : ∀ n : ℕ, ‖TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ m)‖ ≤ B₁ := fun n ↦ by
    have hle1 : ‖q ^ (m * (n + 1))‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hsub : ‖1 - q ^ (m * (n + 1))‖ ≤ 2 := (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
    have hexp : ‖q ^ m‖ * ‖q ^ (m * (n + 1))‖ / (1 - ‖q ^ m‖) ≤ 1 / (1 - ‖q ^ m‖) := by
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hqm.le)
      simpa only [mul_one] using mul_le_mul hqm.le hle1 (norm_nonneg _) (by positivity)
    exact (TauCeti.norm_qPochhammerInf_le hqm _).trans
      (mul_le_mul hsub (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity))
  simp_rw [Finset.mul_sum]; refine summable_sum fun j _ ↦ ?_
  have hw0 : Tendsto (fun n : ℕ ↦ zeta m ^ j * q ^ (n + 1)) atTop (𝓝 0) := by
    have hqp := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
    simpa only [mul_zero] using hqp.const_mul (zeta m ^ j)
  let invTerm : ℕ → ℝ := fun n ↦ ‖(TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹‖
  have ht1 : Tendsto invTerm atTop (𝓝 1) := by
    simpa only [invTerm, inv_one, norm_one] using
      ((TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq hw0).inv₀ one_ne_zero).norm
  rw [Metric.tendsto_atTop] at ht1; obtain ⟨N₀, hN₀⟩ := ht1 1 zero_lt_one
  let M : ℝ := 2 + ∑ k ∈ Finset.range N₀, invTerm k
  have hM : ∀ n : ℕ, invTerm n ≤ M := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · have hlt := (abs_lt.mp (by simpa only [Real.dist_eq] using hN₀ n hn)).2
      have hS : 0 ≤ ∑ k ∈ Finset.range N₀, invTerm k := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    · have hle := Finset.single_le_sum (f := invTerm) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hn)); linarith
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ m)) hqm).mul_left (B₁ * M)) fun n ↦ ?_
  rw [pow_mul q m n, norm_mul, norm_mul, norm_pow]
  calc ‖q ^ m‖ ^ n * ‖TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ m)‖ * invTerm n
      ≤ ‖q ^ m‖ ^ n * B₁ * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hnum_le n) (pow_nonneg (norm_nonneg _) n))
          (hM n) (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) n) (by positivity))
    _ = B₁ * M * ‖q ^ m‖ ^ n := by ring

end Papers.arxiv_2512_12346
