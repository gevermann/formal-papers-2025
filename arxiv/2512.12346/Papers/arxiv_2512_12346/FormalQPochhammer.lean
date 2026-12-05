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


public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2512_12346.RootsOfUnity

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Formal Power Series q-Pochhammer Products and Euler's Identities

This module formalizes formal power series infinite $q$-Pochhammer products `qPochhammerInfPS`,
the cyclotomic product identities `prod_qPochhammerInfPS_zeta` and `prod_qPochhammerInf_zeta`,
and Euler's two identities `(2.2.5)` and `(2.2.6)` from George E. Andrews and Aritram Dhar, *On
Glaisher's Partition Theorem* (`arXiv:2512.12346v3`, 2026).

## Main declarations

* `qPochhammerInfPS`, `qPochhammerInfPS_def`, `hasProd_qPochhammerInfPS`,
  `coeff_qPochhammerInfPS`, `constantCoeff_qPochhammerInfPS`, `qPochhammerInfPS_shift`,
  `qPochhammer_mul_qPochhammerInfPS`, `prod_qPochhammerInfPS_zeta`, `prod_qPochhammerInf_zeta`.
* `hasSum_of_X_pow_dvd`, `coeff_tsum_of_X_pow_dvd`, `mul_tsum_of_hasSum`,
  `constantCoeff_qPochhammer_X_pow`, `invOfUnit_one_eq_one`, `hasSum_euler_inv_terms`,
  `euler_inv_qPochhammerInfPS`, `invOfUnit_qPochhammerInfPS_eq`, `hasSum_euler_prod_terms`,
  `euler_qPochhammerInfPS`, `map_invOfUnit`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 2. Formal power series q-Pochhammer infinite products and Euler's identities -/

/-- Formal power series infinite $q$-Pochhammer product
`(a X^s; X^{step})_∞ = ∏' i, (1 - C a * X^(s + step * i))`. -/
noncomputable def qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R) (s step : ℕ) : R⟦X⟧ :=
  ∏' i : ℕ, (1 - PowerSeries.C a * PowerSeries.X ^ (s + step * i))

/-- Definitional unfolding of `qPochhammerInfPS`. -/
theorem qPochhammerInfPS_def {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R) (s step : ℕ) :
    qPochhammerInfPS a s step =
      ∏' i : ℕ, (1 - PowerSeries.C a * PowerSeries.X ^ (s + step * i)) := by
  rw [qPochhammerInfPS]

private theorem hasProd_qPochhammerInfPS_mk {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    HasProd (fun i : ℕ ↦ (1 : R⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∏ i ∈ Finset.range (d + 1),
          ((1 : R⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i)))) := by
  refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [sub_sub_cancel_left, dvd_neg]
  have hle : i ≤ step * i := Nat.le_mul_of_pos_left i hstep
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

/-- Convergence of the infinite product defining `qPochhammerInfPS a s step` for `s, step ≥ 1`. -/
theorem hasProd_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    HasProd (fun i : ℕ ↦ (1 : R⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))
      (qPochhammerInfPS a s step) := by
  rw [qPochhammerInfPS_def]
  exact (hasProd_qPochhammerInfPS_mk a hs hstep).multipliable.hasProd

/-- Degree-`d` finite cutoff formula for the coefficients of `qPochhammerInfPS a s step`. -/
theorem coeff_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) (d : ℕ) :
    PowerSeries.coeff d (qPochhammerInfPS a s step) = PowerSeries.coeff d
      (∏ i ∈ Finset.range (d + 1),
        ((1 : R⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) := by
  simpa using congrArg (PowerSeries.coeff d)
    ((hasProd_qPochhammerInfPS a hs hstep).unique (hasProd_qPochhammerInfPS_mk a hs hstep))

/-- Constant coefficient of `qPochhammerInfPS a s step` is `1` when `s, step ≥ 1`. -/
@[simp]
theorem constantCoeff_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    PowerSeries.constantCoeff (qPochhammerInfPS a s step) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_qPochhammerInfPS a hs hstep 0,
    Finset.range_one, Finset.prod_singleton, mul_zero, add_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_mul, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, sub_zero]

private theorem tendsto_qPochhammer_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (PowerSeries.C a * PowerSeries.X ^ s)
        (PowerSeries.X ^ step) N)
      atTop (𝓝 (qPochhammerInfPS a s step)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := d + 1) fun N hN ↦ ?_
  rw [coeff_qPochhammerInfPS a hs hstep d, TauCeti.qPochhammer_def]
  have hrew : ∀ i : ℕ,
      (1 : R⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ s * (PowerSeries.X ^ step) ^ i =
        1 - PowerSeries.C a * PowerSeries.X ^ (s + step * i) := fun i ↦ by
    rw [← pow_mul, mul_assoc, ← pow_add]
  simp_rw [hrew]
  exact PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hN)
    fun i hi ↦ by
      have hge : d + 1 ≤ i := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      rw [sub_sub_cancel_left, dvd_neg]
      have hle : i ≤ step * i := Nat.le_mul_of_pos_left i hstep
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

/-- Shift identity: `(a X^s; X^{step})_∞ = (1 - a X^s) (a X^{s + step}; X^{step})_∞`. -/
theorem qPochhammerInfPS_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    qPochhammerInfPS a s step =
      (1 - PowerSeries.C a * PowerSeries.X ^ s) * qPochhammerInfPS a (s + step) step := by
  have ht1 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_qPochhammer_qPochhammerInfPS a hs hstep)
  have ht2 := (tendsto_qPochhammer_qPochhammerInfPS a (by omega : 1 ≤ s + step) hstep).const_mul
    (1 - PowerSeries.C a * PowerSeries.X ^ s)
  refine tendsto_nhds_unique ht1 (ht2.congr fun N ↦ ?_)
  rw [TauCeti.qPochhammer_succ_left, mul_assoc, ← pow_add]

/-- Prefix factorization:
`(a X^s; X^{step})_n (a X^{s + step * n}; X^{step})_∞ = (a X^s; X^{step})_∞`. -/
theorem qPochhammer_mul_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) (n : ℕ) :
    TauCeti.qPochhammer (PowerSeries.C a * PowerSeries.X ^ s) (PowerSeries.X ^ step) n *
        qPochhammerInfPS a (s + step * n) step =
      qPochhammerInfPS a s step := by
  induction n with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, mul_assoc, ← pow_mul, mul_assoc, ← pow_add,
      show s + step * (n + 1) = (s + step * n) + step by ring,
      ← qPochhammerInfPS_shift a (by omega : 1 ≤ s + step * n) hstep]
    exact ih

private theorem hasProd_finset_prod {R ι κ : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (s : Finset κ) {f : κ → ι → R⟦X⟧} {g : κ → R⟦X⟧}
    (h : ∀ k ∈ s, HasProd (f k) (g k)) :
    HasProd (fun i ↦ ∏ k ∈ s, f k i) (∏ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact hasProd_one
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- Cyclotomic product of infinite $q$-Pochhammer series:
$\prod_{k=0}^{m-1} (\zeta_m^k X^s; X)_\infty = (X^{m s}; X^m)_\infty$. -/
theorem prod_qPochhammerInfPS_zeta {m : ℕ} (hm : 1 ≤ m) {s : ℕ} (hs : 1 ≤ s) :
    ∏ k ∈ Finset.range m, qPochhammerInfPS (zeta m ^ k) s 1 =
      qPochhammerInfPS (1 : ℂ) (m * s) m := by
  have hp_prod := hasProd_finset_prod (Finset.range m) fun k _ ↦
    hasProd_qPochhammerInfPS (zeta m ^ k) hs le_rfl
  have hfun : (fun i : ℕ ↦ ∏ k ∈ Finset.range m,
        ((1 : ℂ⟦X⟧) - PowerSeries.C (zeta m ^ k) * PowerSeries.X ^ (s + 1 * i))) =
      fun i : ℕ ↦ (1 : ℂ⟦X⟧) - PowerSeries.C (1 : ℂ) * PowerSeries.X ^ (m * s + m * i) := by
    ext1 i
    rw [prod_one_sub_zeta_mul hm (PowerSeries.X ^ (s + 1 * i)), ← pow_mul, map_one, one_mul]
    congr 2
    ring
  rw [hfun] at hp_prod
  exact hp_prod.unique (hasProd_qPochhammerInfPS (1 : ℂ) (Nat.mul_pos hm hs) hm)

/-! #### General power-series summation and Euler's identities (2.2.5) and (2.2.6) -/

/-- Formal power series summation criterion for families `F n` divisible by `X ^ (m * n)`. -/
theorem hasSum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : 1 ≤ m) (F : ℕ → R⟦X⟧)
    (hdvd : ∀ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ (m * n) ∣ F n) :
    HasSum F (PowerSeries.mk fun d ↦
      ∑ n ∈ Finset.range (d / m + 1), PowerSeries.coeff d (F n)) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := Finset.range (d / m + 1)) fun s hs ↦ ?_
  rw [PowerSeries.coeff_mk, map_sum]
  refine (Finset.sum_subset hs fun n _ hn ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hn
  have hgt : d + 1 ≤ m * n := by
    have hdiv := Nat.div_add_mod d m
    have hmod := Nat.mod_lt d hm
    have hmul := Nat.mul_le_mul_left m hn
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  exact (PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow _ hgt).trans (hdvd n))) d (Nat.lt_succ_self d)

/-- Degree-`d` finite cutoff formula for `∑' n, F n` when `X ^ (m * n) ∣ F n`. -/
theorem coeff_tsum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {m : ℕ} (hm : 1 ≤ m) (F : ℕ → R⟦X⟧)
    (hdvd : ∀ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ (m * n) ∣ F n) (d : ℕ) :
    PowerSeries.coeff d (∑' n : ℕ, F n) =
      ∑ n ∈ Finset.range (d / m + 1), PowerSeries.coeff d (F n) := by
  simpa using congrArg (PowerSeries.coeff d) (hasSum_of_X_pow_dvd hm F hdvd).tsum_eq

/-- Left multiplication distributes over a convergent formal power series `tsum`. -/
theorem mul_tsum_of_hasSum {R ι : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {f : ι → R⟦X⟧} {L : R⟦X⟧} (c : R⟦X⟧) (hf : HasSum f L) :
    c * ∑' i, f i = ∑' i, c * f i := by
  rw [hf.tsum_eq, (hf.mul_left c).tsum_eq]

/-- Constant coefficient of `(X^{step}; X^{step})_n` is `1` when `step ≥ 1`. -/
theorem constantCoeff_qPochhammer_X_pow {R : Type*} [CommRing R] {step : ℕ}
    (hstep : 1 ≤ step) (n : ℕ) :
    PowerSeries.constantCoeff
      (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) = 1 := by
  rw [TauCeti.qPochhammer_def, map_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega : step ≠ 0), zero_mul, sub_zero]

/-- `PowerSeries.invOfUnit 1 1 = 1` in any formal power series ring. -/
theorem invOfUnit_one_eq_one {R : Type*} [CommRing R] :
    PowerSeries.invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  simpa using PowerSeries.mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)

private theorem one_sub_mul_invOfUnit_qPochhammer_succ {R : Type*} [CommRing R] {step : ℕ}
    (hstep : 1 ≤ step) (n : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1))) *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) (n + 1)) 1 =
      PowerSeries.invOfUnit
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1 := by
  set P := TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n
  set Q := TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) (n + 1)
  have hQ : Q = P * (1 - (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1))) := by
    dsimp only [P, Q]
    rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add]
    congr 3
    ring
  have hP1 : PowerSeries.invOfUnit P 1 * P = 1 :=
    PowerSeries.invOfUnit_mul P 1 (by simpa using constantCoeff_qPochhammer_X_pow hstep n)
  have hQ1 : Q * PowerSeries.invOfUnit Q 1 = 1 :=
    PowerSeries.mul_invOfUnit Q 1 (by simpa using constantCoeff_qPochhammer_X_pow hstep (n + 1))
  calc
    (1 - (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1))) * PowerSeries.invOfUnit Q 1
        = (PowerSeries.invOfUnit P 1 * P) *
            ((1 - (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1))) * PowerSeries.invOfUnit Q 1) := by
          rw [hP1, one_mul]
    _ = PowerSeries.invOfUnit P 1 * (Q * PowerSeries.invOfUnit Q 1) := by
          rw [hQ]
          ring
    _ = PowerSeries.invOfUnit P 1 := by rw [hQ1, mul_one]

/-- Convergence of Euler's inverse $q$-series summands `(a X^s)^n / (X^{step}; X^{step})_n`. -/
theorem hasSum_euler_inv_terms {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R) {s step : ℕ} (hs : 1 ≤ s) :
    HasSum (fun n : ℕ ↦ (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
      PowerSeries.invOfUnit
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1)
      (∑' n : ℕ, (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) :=
  (hasSum_of_X_pow_dvd hs _ fun n ↦
    ⟨PowerSeries.C a ^ n * PowerSeries.invOfUnit
      (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1, by
        rw [mul_pow, ← pow_mul]
        ring⟩).summable.hasSum

private theorem euler_inv_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    (1 - PowerSeries.C a * PowerSeries.X ^ s) *
        (∑' n : ℕ, (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) =
      ∑' n : ℕ, (PowerSeries.C a * PowerSeries.X ^ (s + step)) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1 := by
  set invQ : ℕ → R⟦X⟧ := fun n ↦ PowerSeries.invOfUnit
    (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1
  set F : ℕ → ℕ → R⟦X⟧ := fun t n ↦ (PowerSeries.C a * PowerSeries.X ^ t) ^ n * invQ n
  have hF1 : HasSum (F s) (∑' n, F s n) := hasSum_euler_inv_terms a hs
  have hF2 : HasSum (F (s + step)) (∑' n, F (s + step) n) := hasSum_euler_inv_terms a (by omega)
  have h0 : ∀ t, F t 0 = 1 := fun t ↦ by
    simp [F, invQ, TauCeti.qPochhammer_zero, invOfUnit_one_eq_one]
  have h1s : HasSum (fun n ↦ F s (n + 1)) ((∑' n, F s n) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hF1
    simpa [h0 s] using h
  have h2s : HasSum (fun n ↦ F (s + step) (n + 1)) ((∑' n, F (s + step) n) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hF2
    simpa [h0 (s + step)] using h
  have hsub := h1s.sub (hF1.mul_left (PowerSeries.C a * PowerSeries.X ^ s))
  have hterm : (fun n ↦ F s (n + 1) - PowerSeries.C a * PowerSeries.X ^ s * F s n) =
      fun n ↦ F (s + step) (n + 1) := by
    ext1 n
    dsimp only [F]
    have hinv : (1 - (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1))) * invQ (n + 1) = invQ n :=
      one_sub_mul_invOfUnit_qPochhammer_succ hstep n
    have hstep_pow : (PowerSeries.C a * PowerSeries.X ^ (s + step)) ^ (n + 1) =
        (PowerSeries.C a * PowerSeries.X ^ s) ^ (n + 1) *
          (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1)) := by
      rw [pow_add (PowerSeries.X : R⟦X⟧) s step, ← mul_assoc,
        mul_pow (PowerSeries.C a * PowerSeries.X ^ s), ← pow_mul]
    rw [hstep_pow, pow_succ']
    linear_combination (PowerSeries.C a * PowerSeries.X ^ s) ^ (n + 1) * hinv
  rw [hterm] at hsub
  have heq := hsub.unique h2s
  linear_combination heq

/-- **Euler's first formal power series identity** (Andrews (2.2.5)):
$$(a X^s; X^{\mathrm{step}})_\infty
\sum_{n=0}^{\infty} \frac{(a X^s)^n}{(X^{\mathrm{step}}; X^{\mathrm{step}})_n} = 1.$$ -/
theorem euler_inv_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    qPochhammerInfPS a s step *
        (∑' n : ℕ, (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) =
      1 := by
  set F : ℕ → R⟦X⟧ := fun t ↦ ∑' n : ℕ, (PowerSeries.C a * PowerSeries.X ^ t) ^ n *
    PowerSeries.invOfUnit
      (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1
  have hind : ∀ N : ℕ,
      TauCeti.qPochhammer (PowerSeries.C a * PowerSeries.X ^ s) (PowerSeries.X ^ step) N * F s =
        F (s + step * N) := by
    intro N
    induction N with
    | zero => simp [TauCeti.qPochhammer_zero]
    | succ N ih =>
      rw [TauCeti.qPochhammer_succ, mul_comm _ (1 - _), mul_assoc, ih, ← pow_mul, mul_assoc,
        ← pow_add, show s + step * (N + 1) = (s + step * N) + step by ring]
      exact euler_inv_shift a (by omega : 1 ≤ s + step * N) hstep
  have ht_lhs := ((tendsto_qPochhammer_qPochhammerInfPS a hs hstep).mul_const (F s)).congr hind
  have ht_rhs : Tendsto (fun N : ℕ ↦ F (s + step * N)) atTop (𝓝 1) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := d + 1) fun N hN ↦ ?_
    have hstepN : N ≤ step * N := Nat.le_mul_of_pos_left N hstep
    have hcoeff := coeff_tsum_of_X_pow_dvd (by omega : 1 ≤ s + step * N)
      (fun n : ℕ ↦ (PowerSeries.C a * PowerSeries.X ^ (s + step * N)) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1)
      (fun n ↦ ⟨PowerSeries.C a ^ n * PowerSeries.invOfUnit
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1, by
          rw [mul_pow, ← pow_mul]
          ring⟩) d
    rw [show F (s + step * N) = _ from rfl, hcoeff, Nat.div_eq_of_lt (by omega), zero_add,
      Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, TauCeti.qPochhammer_zero,
      invOfUnit_one_eq_one]
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-- Inverse form of Euler's first identity in `R⟦X⟧`. -/
theorem invOfUnit_qPochhammerInfPS_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1 =
      ∑' n : ℕ, (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1 := by
  have h1 := euler_inv_qPochhammerInfPS a hs hstep
  have h2 := PowerSeries.invOfUnit_mul (qPochhammerInfPS a s step) 1
    (by simpa using constantCoeff_qPochhammerInfPS a hs hstep)
  calc
    PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1
        = PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1 *
            (qPochhammerInfPS a s step * _) := by rw [h1, mul_one]
    _ = (PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1 *
          qPochhammerInfPS a s step) * _ := by rw [mul_assoc]
    _ = _ := by rw [h2, one_mul]

/-- Convergence of Euler's second $q$-series summands
`(-1)^n (X^{step})^{n.choose 2} (a X^s)^n / (X^{step}; X^{step})_n`. -/
theorem hasSum_euler_prod_terms {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R) {s step : ℕ} (hs : 1 ≤ s) :
    HasSum (fun n : ℕ ↦ (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
      (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
      PowerSeries.invOfUnit
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1)
      (∑' n : ℕ, (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
        (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) :=
  (hasSum_of_X_pow_dvd hs _ fun n ↦
    ⟨(-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) * PowerSeries.C a ^ n *
      PowerSeries.invOfUnit
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1, by
        rw [mul_pow, ← pow_mul]
        ring⟩).summable.hasSum

private theorem euler_prod_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    (∑' n : ℕ, (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
        (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) =
      (1 - PowerSeries.C a * PowerSeries.X ^ s) *
        (∑' n : ℕ, (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
          (PowerSeries.C a * PowerSeries.X ^ (s + step)) ^ n *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) := by
  set invQ : ℕ → R⟦X⟧ := fun n ↦ PowerSeries.invOfUnit
    (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1
  set G : ℕ → ℕ → R⟦X⟧ := fun t n ↦ (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
    (PowerSeries.C a * PowerSeries.X ^ t) ^ n * invQ n
  have hG1 : HasSum (G s) (∑' n, G s n) := hasSum_euler_prod_terms a hs
  have hG2 : HasSum (G (s + step)) (∑' n, G (s + step) n) := hasSum_euler_prod_terms a (by omega)
  have h0 : ∀ t, G t 0 = 1 := fun t ↦ by
    simp [G, invQ, TauCeti.qPochhammer_zero, invOfUnit_one_eq_one]
  have h1s : HasSum (fun n ↦ G s (n + 1)) ((∑' n, G s n) - 1) := by
    simpa [h0 s] using (hasSum_nat_add_iff' 1).mpr hG1
  have h2s : HasSum (fun n ↦ G (s + step) (n + 1)) ((∑' n, G (s + step) n) - 1) := by
    simpa [h0 (s + step)] using (hasSum_nat_add_iff' 1).mpr hG2
  have hsub := h1s.sub h2s
  have hterm : (fun n ↦ G s (n + 1) - G (s + step) (n + 1)) =
      fun n ↦ -(PowerSeries.C a * PowerSeries.X ^ s) * G (s + step) n := by
    ext1 n
    dsimp only [G]
    have hinv : (1 - (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1))) * invQ (n + 1) = invQ n :=
      one_sub_mul_invOfUnit_qPochhammer_succ hstep n
    have hch : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hpow_step : (PowerSeries.C a * PowerSeries.X ^ (s + step)) ^ (n + 1) =
        (PowerSeries.C a * PowerSeries.X ^ s) ^ (n + 1) *
          (PowerSeries.X : R⟦X⟧) ^ (step * (n + 1)) := by
      rw [pow_add (PowerSeries.X : R⟦X⟧) s step, ← mul_assoc,
        mul_pow (PowerSeries.C a * PowerSeries.X ^ s), ← pow_mul]
    have hpow_n : (PowerSeries.C a * PowerSeries.X ^ (s + step)) ^ n =
        (PowerSeries.C a * PowerSeries.X ^ s) ^ n * (PowerSeries.X ^ step) ^ n := by
      rw [pow_add (PowerSeries.X : R⟦X⟧) s step, ← mul_assoc,
        mul_pow (PowerSeries.C a * PowerSeries.X ^ s)]
    rw [hpow_step, hpow_n, hch, pow_add, pow_succ' (-1 : R⟦X⟧),
      pow_succ' (PowerSeries.C a * PowerSeries.X ^ s)]
    linear_combination
      (-1) * (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ n *
        (PowerSeries.X ^ step) ^ (n.choose 2) *
        (PowerSeries.C a * PowerSeries.X ^ s) *
        (PowerSeries.C a * PowerSeries.X ^ s) ^ n * hinv
  rw [hterm] at hsub
  have heq := hsub.unique (hG2.mul_left (-(PowerSeries.C a * PowerSeries.X ^ s)))
  linear_combination heq

/-- **Euler's second formal power series identity** (Andrews (2.2.6)):
$$\sum_{n=0}^{\infty}
\frac{(-1)^n (X^{\mathrm{step}})^{\binom{n}{2}} (a X^s)^n}{(X^{\mathrm{step}}; X^{\mathrm{step}})_n}
= (a X^s; X^{\mathrm{step}})_\infty.$$ -/
theorem euler_qPochhammerInfPS {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a : R) {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) :
    (∑' n : ℕ, (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
        (PowerSeries.C a * PowerSeries.X ^ s) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1) =
      qPochhammerInfPS a s step := by
  set G : ℕ → R⟦X⟧ := fun t ↦ ∑' n : ℕ, (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
    (PowerSeries.C a * PowerSeries.X ^ t) ^ n *
    PowerSeries.invOfUnit
      (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1
  have hind : ∀ N : ℕ,
      G s = TauCeti.qPochhammer (PowerSeries.C a * PowerSeries.X ^ s) (PowerSeries.X ^ step) N *
        G (s + step * N) := by
    intro N
    induction N with
    | zero => simp [TauCeti.qPochhammer_zero]
    | succ N ih =>
      rw [TauCeti.qPochhammer_succ, mul_assoc, ← pow_mul, mul_assoc, ← pow_add,
        show s + step * (N + 1) = (s + step * N) + step by ring,
        ← euler_prod_shift a (by omega : 1 ≤ s + step * N) hstep]
      exact ih
  have ht_tail : Tendsto (fun N : ℕ ↦ G (s + step * N)) atTop (𝓝 1) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := d + 1) fun N hN ↦ ?_
    have hstepN : N ≤ step * N := Nat.le_mul_of_pos_left N hstep
    have hcoeff := coeff_tsum_of_X_pow_dvd (by omega : 1 ≤ s + step * N)
      (fun n : ℕ ↦ (-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) *
        (PowerSeries.C a * PowerSeries.X ^ (s + step * N)) ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1)
      (fun n ↦ ⟨(-1 : R⟦X⟧) ^ n * (PowerSeries.X ^ step) ^ (n.choose 2) * PowerSeries.C a ^ n *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ step) (PowerSeries.X ^ step) n) 1, by
          rw [mul_pow, ← pow_mul]
          ring⟩) d
    rw [show G (s + step * N) = _ from rfl, hcoeff, Nat.div_eq_of_lt (by omega), zero_add,
      Finset.range_one, Finset.sum_singleton]
    simp [TauCeti.qPochhammer_zero, invOfUnit_one_eq_one]
  have ht_mul := (tendsto_qPochhammer_qPochhammerInfPS a hs hstep).mul ht_tail
  rw [mul_one] at ht_mul
  exact tendsto_nhds_unique tendsto_const_nhds (ht_mul.congr fun N ↦ (hind N).symm)


/-- Ring homomorphisms commute with `PowerSeries.invOfUnit _ 1`. -/
theorem map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : R⟦X⟧) (h : PowerSeries.constantCoeff φ = 1) :
    PowerSeries.map f (PowerSeries.invOfUnit φ 1) =
      PowerSeries.invOfUnit (PowerSeries.map f φ) 1 := by
  have h1 : PowerSeries.map f φ * PowerSeries.map f (PowerSeries.invOfUnit φ 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit φ 1 (by simpa using h), map_one]
  have h2 : PowerSeries.invOfUnit (PowerSeries.map f φ) 1 * PowerSeries.map f φ = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_one]; rfl)
  calc PowerSeries.map f (PowerSeries.invOfUnit φ 1)
      = PowerSeries.invOfUnit (PowerSeries.map f φ) 1 *
          (PowerSeries.map f φ * PowerSeries.map f (PowerSeries.invOfUnit φ 1)) := by
        rw [← mul_assoc, h2, one_mul]
    _ = PowerSeries.invOfUnit (PowerSeries.map f φ) 1 := by rw [h1, mul_one]


/-- Complex open-unit-disk ($\lVert q \rVert < 1$) cyclotomic product identity:
$\prod_{k=0}^{m-1} (\zeta_m^k q^s; q)_\infty = (q^{m s}; q^m)_\infty$. -/
theorem prod_qPochhammerInf_zeta {m : ℕ} (hm : 1 ≤ m) {s : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) :
    ∏ k ∈ Finset.range m, TauCeti.qPochhammerInf (zeta m ^ k * q ^ s) q =
      TauCeti.qPochhammerInf (q ^ (m * s)) (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have ht1 : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range m, TauCeti.qPochhammer (zeta m ^ k * q ^ s) q N) atTop
      (𝓝 (∏ k ∈ Finset.range m, TauCeti.qPochhammerInf (zeta m ^ k * q ^ s) q)) :=
    tendsto_finsetProd (Finset.range m) fun k _ ↦
      TauCeti.tendsto_qPochhammer hq (zeta m ^ k * q ^ s)
  refine tendsto_nhds_unique (ht1.congr fun N ↦ ?_) (TauCeti.tendsto_qPochhammer hqm (q ^ (m * s)))
  simp only [TauCeti.qPochhammer_def]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ k : ℕ, 1 - zeta m ^ k * q ^ s * q ^ i = 1 - zeta m ^ k * q ^ (s + i) from
    fun k ↦ by rw [mul_assoc, ← pow_add]]
  rw [prod_one_sub_zeta_mul_complex hm (q ^ (s + i)), ← pow_mul, ← pow_mul, ← pow_add]
  congr 2; ring



end Papers.arxiv_2512_12346
