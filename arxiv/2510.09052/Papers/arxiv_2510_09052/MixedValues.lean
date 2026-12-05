module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, "On the Proof of the Genčev-Rucki
   Conjecture for Multiple Apéry-Like Series", arXiv:2510.09052 (v1),
   https://arxiv.org/abs/2510.09052. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_09052.Defs

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_09052.DigammaEvaluations

/-!
# Closed Forms of Multiple Mixed Values and Arakawa--Kaneko Zeta Values

This module formalizes Section 3 of Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for
Multiple Apéry-Like Series"* (`arXiv:2510.09052v1`), proved under standard Lean axioms:

* differential and iterated-integral recurrences for the real multiple polylogarithm
  $\mathrm{Li}_{\{2\}_r}(t)$ on $[0, 1]$, yielding the finite-to-infinite iterated integral
  identity
  $$n \int_0^1 (1 - t)^{n - 1} \mathrm{Li}_{\{2\}_r}(t)\,dt =
    \sum_{j=0}^r (-1)^j \zeta_n^\star(\{2\}_j) \zeta(\{2\}_{r - j});$$
* **Theorem 3.1** (`theorem_3_1`): closed-form evaluation of the multiple mixed series
  $$\sum_{n=1}^\infty \frac{\bar{H}_{2n} \zeta_{n-1}(\{2\}_{r-1})}{n^2} =
    \sum_{j=1}^r (-1)^j (1 - 4^{-j}) \zeta(\{2\}_{r - j}) \zeta(2j + 1);$$
* **Odd harmonic series identity** (`sum_oddHarmonicNum_mul_unsignedHarmonic_div_sq`):
  $$\sum_{n=1}^\infty \frac{t_n \zeta_{n-1}(\{2\}_{r-1})}{n^2} =
    \sum_{n=1}^\infty \frac{H_n \zeta_{n-1}(\{2\}_{r-1})}{n^2} -
    2 \sum_{j=1}^r (-1)^j (1 - 4^{-j}) \zeta(\{2\}_{r - j}) \zeta(2j + 1);$$
* **Kuba's Arakawa--Kaneko zeta formula** (`arakawaKanekoMultiZeta_two_replicate_two`):
  $$\xi(2; \{2\}_r) = \sum_{n=1}^\infty \frac{\zeta_{n-1}(\{2\}_{r-1}) H_n}{n^3}.$$

## Main declarations

- `Papers.arxiv_2510_09052.theorem_3_1`
- `Papers.arxiv_2510_09052.sum_oddHarmonicNum_mul_unsignedHarmonic_div_sq`
- `Papers.arxiv_2510_09052.arakawaKanekoMultiZeta_two_replicate_two`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 3 (`Closed Forms of A Family of Multiple Mixed Values`):
- Theorem 3.1 (`\label{thm-MZVs-zeta}`, Eq. `\eqref{thm-equ-MZVs-zeta}`): `theorem_3_1`
- Odd harmonic series identity (line 532): `sum_oddHarmonicNum_mul_unsignedHarmonic_div_sq`
- Kuba's Arakawa--Kaneko zeta evaluation (`\label{Kuba-AKZV}`, Eq. `\eqref{Kuba-AKZV}`):
  `arakawaKanekoMultiZeta_two_replicate_two`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Real Repeated-Two Multiple Polylogarithm and Differential Recurrence -/

section LiTwoProperties

private noncomputable def liTwo (r : ℕ) (t : ℝ) : ℝ :=
  (MultipleZeta.multiplePolylog (List.replicate r 2) (t : ℂ)).re

private noncomputable def liTwoDeriv (r : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (unsignedHarmonic k (List.replicate r 2) / ((k : ℝ) + 1)) * t ^ k

private lemma liTwo_zero_left (t : ℝ) : liTwo 0 t = 1 := by simp [liTwo]

private lemma liTwo_succ_zero (m : ℕ) : liTwo (m + 1) 0 = 0 := by
  simp [liTwo, List.replicate_succ]

private lemma liTwo_one_right (r : ℕ) :
    liTwo r 1 = MultipleZeta.multipleZeta (List.replicate r 2) := by simp [liTwo]

private lemma unsignedHarmonic_replicate_two_eq (n m : ℕ) :
    unsignedHarmonic n (List.replicate m 2) =
      ∑ k : {k : Fin m → Fin n // StrictAnti k},
        ∏ i : Fin m, 1 / (((k.1 i : ℕ) + 1 : ℝ) ^ 2) := by
  rw [unsignedHarmonic_def]
  let e : {k : Fin (List.replicate m 2).length → Fin n // StrictAnti k} ≃
      {k : Fin m → Fin n // StrictAnti k} :=
    ⟨fun k ↦ ⟨fun i ↦ k.1 (i.cast List.length_replicate.symm), fun _ _ hij ↦ k.2 hij⟩,
     fun k ↦ ⟨fun i ↦ k.1 (i.cast List.length_replicate), fun _ _ hij ↦ k.2 hij⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (finCongr List.length_replicate.symm).prod_comp]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [e]

private def strictAntiSuccEquiv (m : ℕ) :
    {k : Fin (m + 1) → ℕ // StrictAnti k} ≃ Σ n : ℕ, {j : Fin m → Fin n // StrictAnti j} where
  toFun k := ⟨k.1 0, ⟨fun i ↦ ⟨k.1 i.succ, k.2 (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ k.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.1 i).val), fun i₁ i₂ ↦ by
    refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
    · exact (lt_irrefl _ hi).elim
    · simp
    · exact (not_lt_of_gt (Fin.succ_pos i₁') hi).elim
    · simp only [Fin.cons_succ]
      exact p.2.2 (Fin.succ_lt_succ_iff.mp hi)⟩
  left_inv _ := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n ↦ by
    simp [one_div]

private lemma summable_unsignedHarmonic_div_sq_mul_pow (m : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    Summable (fun n : ℕ ↦
      (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1)) := by
  let C := MultipleZeta.multipleZeta (List.replicate m 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
  refine Summable.of_norm ((summable_inv_nat_add_one_sq.mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (unsignedHarmonic_nonneg n _) (by positivity)), abs_pow]
  calc
    (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) * |t| ^ (n + 1)
      ≤ (C / ((n + 1 : ℕ) : ℝ) ^ 2) * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right (unsignedHarmonic_replicate_le_multipleZeta n m)
          (by positivity)) (pow_le_one₀ (abs_nonneg t) ht) (by positivity) (by positivity)
    _ = C * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by ring

private lemma liTwo_succ_eq_tsum (m : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    liTwo (m + 1) t =
      ∑' n : ℕ,
        (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1) := by
  let g : (Σ n : ℕ, {j : Fin m → Fin n // StrictAnti j}) → ℝ := fun p ↦
    (t ^ (p.1 + 1) / (((p.1 + 1 : ℕ) : ℝ) ^ 2)) *
      ∏ i : Fin m, (1 / (((p.2.1 i : ℕ) + 1 : ℝ) ^ 2))
  have hnorm_sum : Summable (fun p ↦ ‖g p‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine (summable_unsignedHarmonic_div_sq_mul_pow m (t := |t|)
      (by rwa [abs_abs])).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [tsum_fintype]
    have hcongr : (∑ j : {j : Fin m → Fin n // StrictAnti j}, ‖g ⟨n, j⟩‖) =
        (|t| ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ j : {j : Fin m → Fin n // StrictAnti j},
            ∏ i : Fin m, (1 / (((j.1 i : ℕ) + 1 : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp_nn : 0 ≤ ∏ i : Fin m, (1 / (((j.1 i : ℕ) + 1 : ℝ) ^ 2)) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2), abs_of_nonneg hp_nn]
    rw [hcongr, ← unsignedHarmonic_replicate_two_eq]
    exact le_of_eq (by ring)
  let l : List ℕ := 2 :: List.replicate m 2
  have hlen : l.length = m + 1 := by simp [l]
  let e1 : {k : Fin (m + 1) → ℕ // StrictAnti k} ≃
      {k : Fin l.length → ℕ // StrictAnti k} :=
    ⟨fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen), fun _ _ hij ↦ k.2 hij⟩,
     fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen.symm), fun _ _ hij ↦ k.2 hij⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmatch : ∀ p : Σ n : ℕ, {j : Fin m → Fin n // StrictAnti j},
      t ^ (((e1 ((strictAntiSuccEquiv m).symm p)).1 0) + 1) *
        ∏ i : Fin l.length,
          (1 / (((((e1 ((strictAntiSuccEquiv m).symm p)).1 i) + 1 : ℕ) : ℝ) ^ l[i])) = g p := by
    intro p
    have hsym0 : ((strictAntiSuccEquiv m).symm p).1 0 = p.1 := rfl
    have hsymsucc : ∀ x : Fin m, ((strictAntiSuccEquiv m).symm p).1 x.succ = (p.2.1 x).val :=
      fun _ ↦ rfl
    have hval : ∀ i : Fin (m + 1),
        (e1 ((strictAntiSuccEquiv m).symm p)).1 (finCongr hlen.symm i) =
          ((strictAntiSuccEquiv m).symm p).1 i :=
      fun i ↦ congrArg ((strictAntiSuccEquiv m).symm p).1 (Fin.ext rfl)
    have h0 : (e1 ((strictAntiSuccEquiv m).symm p)).1 0 = p.1 := (hval 0).trans hsym0
    rw [h0, ← (finCongr hlen.symm).prod_comp, Fin.prod_univ_succ, hval 0, hsym0]
    simp_rw [hval, hsymsucc]
    simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, Fin.val_zero, Fin.val_succ,
      l, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_replicate,
      div_eq_mul_inv, one_mul, mul_assoc, g]
    push_cast; rfl
  rw [liTwo, List.replicate_succ]
  change (∑' k : {k : Fin l.length → ℕ // StrictAnti k},
      (t : ℂ) ^ (k.1 0 + 1) *
        ∏ i : Fin l.length, (1 / ((k.1 i + 1 : ℂ) ^ l[i]))).re = _
  rw [show (∑' k : {k : Fin l.length → ℕ // StrictAnti k},
        (t : ℂ) ^ (k.1 0 + 1) *
          ∏ i : Fin l.length, (1 / ((k.1 i + 1 : ℂ) ^ l[i]))) =
      ∑' k : {k : Fin l.length → ℕ // StrictAnti k},
        ((t ^ (k.1 0 + 1) *
          ∏ i : Fin l.length, (1 / (((k.1 i + 1 : ℕ) : ℝ) ^ l[i])) : ℝ) : ℂ) from
      tsum_congr fun k ↦ by push_cast; rfl,
    ← Complex.ofReal_tsum, Complex.ofReal_re, ← e1.tsum_eq,
    ← (strictAntiSuccEquiv m).symm.tsum_eq]
  simp_rw [hmatch]
  rw [hnorm_sum.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  dsimp only [g]
  rw [← Finset.mul_sum, ← unsignedHarmonic_replicate_two_eq]
  ring

private lemma liTwo_nonneg (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ liTwo r t := by
  cases r with
  | zero => simp [liTwo_zero_left]
  | succ m =>
    rw [liTwo_succ_eq_tsum m (by rw [abs_of_nonneg ht0]; exact ht1)]
    exact tsum_nonneg fun n ↦ by positivity [unsignedHarmonic_nonneg n (List.replicate m 2)]

private lemma liTwo_le_multipleZeta (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    liTwo r t ≤ MultipleZeta.multipleZeta (List.replicate r 2) := by
  cases r with
  | zero => simp [liTwo_zero_left]
  | succ m =>
    have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
    rw [← liTwo_one_right (m + 1), liTwo_succ_eq_tsum m habs,
      liTwo_succ_eq_tsum m (by norm_num)]
    exact (summable_unsignedHarmonic_div_sq_mul_pow m habs).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left ((pow_le_one₀ ht0 ht1).trans_eq (one_pow _).symm)
        (div_nonneg (unsignedHarmonic_nonneg n _) (by positivity)))
      (summable_unsignedHarmonic_div_sq_mul_pow m (by norm_num))

private lemma continuousOn_liTwo (r : ℕ) : ContinuousOn (liTwo r) (Set.Icc 0 1) := by
  cases r with
  | zero => exact continuousOn_const.congr fun t _ ↦ liTwo_zero_left t
  | succ m =>
    let C := MultipleZeta.multipleZeta (List.replicate m 2)
    have hC : 0 ≤ C :=
      (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
    refine ContinuousOn.congr ?_ (fun t ht ↦
      liTwo_succ_eq_tsum m (by rw [abs_of_nonneg ht.1]; exact ht.2))
    refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
        (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) *
          t ^ (n + 1)).continuousOn)
      (summable_inv_nat_add_one_sq.mul_left C) fun n t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (unsignedHarmonic_nonneg n _) (by positivity)),
      abs_pow, abs_of_nonneg ht.1]
    calc
      (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1)
        ≤ (C / ((n + 1 : ℕ) : ℝ) ^ 2) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right (unsignedHarmonic_replicate_le_multipleZeta n m)
            (by positivity)) (pow_le_one₀ ht.1 ht.2) (pow_nonneg ht.1 (n + 1))
            (div_nonneg hC (by positivity))
      _ = C * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by ring

private lemma hasDerivAt_tsum_coeff_mul_pow_succ (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 0 ≤ a n ∧ a n ≤ C) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun u : ℝ ↦ ∑' n : ℕ, (a n / ((n : ℝ) + 1)) * u ^ (n + 1))
      (∑' n : ℕ, a n * t ^ n) t := by
  let R : ℝ := (|t| + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [abs_nonneg t]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R)
    (g := fun n u ↦ (a n / ((n : ℝ) + 1)) * u ^ (n + 1)) (g' := fun n u ↦ a n * u ^ n)
    ((summable_geometric_of_lt_one hR0.le hR1).mul_left C)
    isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n u _ ↦ ?_) (fun n u hu ↦ ?_) ⟨by linarith, hR0⟩ ?_
    (abs_lt.mp (by dsimp only [R]; linarith [abs_nonneg t]))
  · refine (((hasDerivAt_pow (n + 1) u).const_mul (a n / ((n : ℝ) + 1)))).congr_deriv ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hn]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n).1, abs_pow]
    exact mul_le_mul (ha n).2 (pow_le_pow_left₀ (abs_nonneg u)
      (abs_le.mpr ⟨hu.1.le, hu.2.le⟩) n) (by positivity) hC
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, summable_zero]

private lemma hasDerivAt_liTwo_succ (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (liTwo (m + 1)) (liTwoDeriv m t) t := by
  have hC : 0 ≤ MultipleZeta.multipleZeta (List.replicate m 2) :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
  have heq : liTwo (m + 1) =ᶠ[𝓝 t]
      fun u : ℝ ↦ ∑' n : ℕ,
        ((unsignedHarmonic n (List.replicate m 2) / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) *
          u ^ (n + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with u hu
    rw [liTwo_succ_eq_tsum m (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)]
    refine tsum_congr fun n ↦ ?_
    push_cast; rw [sq, div_div]
  refine (hasDerivAt_tsum_coeff_mul_pow_succ
    (fun n ↦ unsignedHarmonic n (List.replicate m 2) / ((n : ℝ) + 1)) _ hC
    (fun n ↦ ⟨by positivity [unsignedHarmonic_nonneg n (List.replicate m 2)],
      (div_le_self (unsignedHarmonic_nonneg n _)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
        (unsignedHarmonic_replicate_le_multipleZeta n m)⟩) ht).congr_of_eventuallyEq heq

private lemma hasDerivAt_mul_liTwoDeriv (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun u : ℝ ↦ u * liTwoDeriv m u) (liTwo m t / (1 - t)) t := by
  let C := MultipleZeta.multipleZeta (List.replicate m 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
  have heq : (fun u : ℝ ↦ u * liTwoDeriv m u) =
      fun u : ℝ ↦ ∑' n : ℕ,
        (unsignedHarmonic n (List.replicate m 2) / ((n : ℝ) + 1)) * u ^ (n + 1) := by
    ext u; dsimp only [liTwoDeriv]; rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [pow_succ']; ring
  rw [heq]
  refine (hasDerivAt_tsum_coeff_mul_pow_succ
    (fun n ↦ unsignedHarmonic n (List.replicate m 2)) C hC
    (fun n ↦ ⟨unsignedHarmonic_nonneg n _, unsignedHarmonic_replicate_le_multipleZeta n m⟩)
    ht).congr_deriv ?_
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
  refine (eq_div_iff h1t).mpr ?_
  have hsum : Summable (fun n : ℕ ↦ unsignedHarmonic n (List.replicate m 2) * t ^ n) := by
    refine Summable.of_norm (((summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left
      C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unsignedHarmonic_nonneg n _), abs_pow]
    exact mul_le_mul_of_nonneg_right (unsignedHarmonic_replicate_le_multipleZeta n m)
      (by positivity)
  have hsum_succ : Summable (fun n : ℕ ↦
      unsignedHarmonic (n + 1) (List.replicate m 2) * t ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum_prev : Summable (fun n : ℕ ↦
      unsignedHarmonic n (List.replicate m 2) * t ^ n * t) :=
    hsum.mul_right t
  have hsplit : (∑' n : ℕ, unsignedHarmonic n (List.replicate m 2) * t ^ n) =
      unsignedHarmonic 0 (List.replicate m 2) +
        ∑' n : ℕ, unsignedHarmonic (n + 1) (List.replicate m 2) * t ^ (n + 1) := by
    rw [hsum.tsum_eq_zero_add, pow_zero, mul_one]
  rw [mul_sub, mul_one, ← tsum_mul_right, hsplit, add_sub_assoc,
    ← hsum_succ.tsum_sub hsum_prev]
  have hcongr : (∑' n : ℕ, (unsignedHarmonic (n + 1) (List.replicate m 2) * t ^ (n + 1) -
        unsignedHarmonic n (List.replicate m 2) * t ^ n * t)) =
      ∑' n : ℕ, (unsignedHarmonic (n + 1) (List.replicate m 2) -
        unsignedHarmonic n (List.replicate m 2)) * t ^ (n + 1) :=
    tsum_congr fun n ↦ by rw [pow_succ']; ring
  rw [hcongr]
  cases m with
  | zero => simp [liTwo_zero_left]
  | succ m' =>
    rw [List.replicate_succ, unsignedHarmonic_zero_cons, zero_add,
      liTwo_succ_eq_tsum m' ht.le]
    refine tsum_congr fun n ↦ ?_
    have hrec := hurwitzHarmonic_succ_cons n 2 (List.replicate m' 2) 1
    simp only [hurwitzHarmonic_one_eq_unsignedHarmonic] at hrec
    rw [hrec]; push_cast; ring

private lemma hasSum_inv_mul_succ_eq_one :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have htel : ∀ N : ℕ, (∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    simp_rw [show ∀ k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) from fun k ↦ by
      push_cast; field_simp; ring]
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) N]; simp
  simp_rw [htel]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma tendsto_one_sub_mul_liTwoDeriv_nhdsLT_one (m : ℕ) :
    Tendsto (fun b : ℝ ↦ (1 - b) * b * liTwoDeriv m b) (𝓝[<] 1) (𝓝 0) := by
  let C := MultipleZeta.multipleZeta (List.replicate m 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
  let g : ℝ → ℝ := fun b ↦
    C * b * (1 - ∑' n : ℕ, b ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
  have hg_tendsto : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    have htsum_tendsto : Tendsto
        (fun b : ℝ ↦ ∑' n : ℕ, b ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
        (𝓝[<] 1) (𝓝 1) := by
      have hlim1 : (1 : ℝ) = ∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        hasSum_inv_mul_succ_eq_one.tsum_eq.symm
      rw [show 𝓝 (1 : ℝ) = 𝓝 (∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) from
        congrArg 𝓝 hlim1]
      refine tendsto_tsum_of_dominated_convergence hasSum_inv_mul_succ_eq_one.summable
        (fun n ↦ by
          have hc : Continuous (fun b : ℝ ↦ b ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
            fun_prop
          have hct : Tendsto (fun b : ℝ ↦ b ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
              (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) :=
            hc.continuousWithinAt
          simpa [one_pow] using hct) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb n
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hb.1,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2))]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hb.1.le hb.2.le) (by positivity)
    simpa [g] using ((tendsto_const_nhds (x := C)).mul continuousWithinAt_id).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htsum_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
    exact mul_nonneg (mul_nonneg (by linarith [hb.2]) hb.1.le)
      (tsum_nonneg fun n ↦
        mul_nonneg (by positivity [unsignedHarmonic_nonneg n (List.replicate m 2)])
          (pow_nonneg hb.1.le n))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
    have hsum_b : Summable (fun n : ℕ ↦ b ^ n / ((n : ℝ) + 1)) :=
      (summable_geometric_of_lt_one hb.1.le hb.2).of_nonneg_of_le
        (fun n ↦ div_nonneg (pow_nonneg hb.1.le n) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        fun n ↦ div_le_self (pow_nonneg hb.1.le n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hterm_le : ∀ n : ℕ,
        (unsignedHarmonic n (List.replicate m 2) / ((n : ℝ) + 1)) * b ^ n ≤
          C * (b ^ n / ((n : ℝ) + 1)) := fun n ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        (unsignedHarmonic n (List.replicate m 2) / ((n : ℝ) + 1)) * b ^ n
          ≤ (C / ((n : ℝ) + 1)) * b ^ n :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (unsignedHarmonic_replicate_le_multipleZeta n m) hn1.le) (pow_nonneg hb.1.le n)
        _ = C * (b ^ n / ((n : ℝ) + 1)) := by ring
    have hderiv_le : liTwoDeriv m b ≤ C * ∑' n : ℕ, b ^ n / ((n : ℝ) + 1) := by
      rw [liTwoDeriv, ← tsum_mul_left]
      exact ((hsum_b.mul_left C).of_nonneg_of_le
        (fun n ↦ mul_nonneg (div_nonneg (unsignedHarmonic_nonneg n _)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])) (pow_nonneg hb.1.le n))
        hterm_le).tsum_le_tsum hterm_le (hsum_b.mul_left C)
    have htel_b : (1 - b) * (∑' n : ℕ, b ^ n / ((n : ℝ) + 1)) =
        1 - ∑' n : ℕ, b ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      have hsplit : (∑' n : ℕ, b ^ n / ((n : ℝ) + 1)) =
          1 + ∑' n : ℕ, b ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [hsum_b.tsum_eq_zero_add, pow_zero, Nat.cast_zero, zero_add, div_one]
      rw [sub_mul, one_mul, ← tsum_mul_left, hsplit, add_sub_assoc,
        ← ((summable_nat_add_iff 1).mpr hsum_b).tsum_sub (hsum_b.mul_left b),
        sub_eq_add_neg, ← tsum_neg]
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast; rw [pow_succ']; field_simp [hn1, hn2]; ring
    dsimp only [g]
    have h1 := mul_le_mul_of_nonneg_left hderiv_le (by linarith [hb.2] : 0 ≤ 1 - b)
    calc
      (1 - b) * b * liTwoDeriv m b = b * ((1 - b) * liTwoDeriv m b) := by ring
      _ ≤ b * (C * ((1 - b) * ∑' n : ℕ, b ^ n / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.1.le
      _ = C * b * (1 - ∑' n : ℕ, b ^ (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        rw [htel_b]; ring

end LiTwoProperties

/-! ### 2. Iterated-Integral Recurrence -/

section IteratedIntegralRecurrence

private noncomputable def iterIntSeq (r n : ℕ) : ℝ :=
  if n = 0 then MultipleZeta.multipleZeta (List.replicate r 2)
  else (n : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * liTwo r t

private noncomputable def iterIntRhs (r n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : ℝ) ^ j * MultipleZeta.unsignedHarmonicStar n (List.replicate j 2) *
      MultipleZeta.multipleZeta (List.replicate (r - j) 2)

private lemma integrableOn_Ioo_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    MeasureTheory.IntegrableOn f (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf

private lemma continuousOn_liTwoDeriv (r : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContinuousOn (liTwoDeriv r) (Set.Icc 0 b) := by
  let C := MultipleZeta.multipleZeta (List.replicate r 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 r)
  refine continuousOn_tsum (fun k ↦ (by fun_prop : Continuous fun t : ℝ ↦
      (unsignedHarmonic k (List.replicate r 2) / ((k : ℝ) + 1)) * t ^ k).continuousOn)
    ((summable_geometric_of_lt_one hb0 hb1).mul_left C) fun k t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (unsignedHarmonic_nonneg k _) (by positivity)),
    abs_pow, abs_of_nonneg ht.1]
  have h1 : unsignedHarmonic k (List.replicate r 2) / ((k : ℝ) + 1) ≤ C :=
    (div_le_self (unsignedHarmonic_nonneg k _)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
      (unsignedHarmonic_replicate_le_multipleZeta k r)
  exact mul_le_mul h1 (pow_le_pow_left₀ ht.1 ht.2 k) (pow_nonneg ht.1 k) hC

private lemma intervalIntegrable_one_sub_pow_mul_liTwo (r k : ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ k * liTwo r t) volume 0 b :=
  (((continuous_const.sub continuous_id).pow k).continuousOn.mul
    ((continuousOn_liTwo r).mono (Set.Icc_subset_Icc_right hb1))).intervalIntegrable_of_Icc hb0

private lemma intervalIntegrable_one_sub_pow_mul_liTwoDeriv (r k : ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ k * liTwoDeriv r t) volume 0 b :=
  (((continuous_const.sub continuous_id).pow k).continuousOn.mul
    (continuousOn_liTwoDeriv r hb0 hb1)).intervalIntegrable_of_Icc hb0

private lemma tendsto_integral_pow_mul_liTwo (r k : ℕ) :
    Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, (1 - t) ^ k * liTwo r t)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..1, (1 - t) ^ k * liTwo r t)) := by
  have hC : 0 ≤ MultipleZeta.multipleZeta (List.replicate r 2) :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 r)
  have hint := integrableOn_Ioo_of_intervalIntegrable
    (intervalIntegrable_one_sub_pow_mul_liTwo r k zero_le_one le_rfl)
  have hdom : Tendsto
      (fun b : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (Set.Ioc 0 b).indicator (fun x : ℝ ↦ (1 - x) ^ k * liTwo r x) t)
      (𝓝[<] 1) (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ k * liTwo r t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ ↦ MultipleZeta.multipleZeta (List.replicate r 2)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b _
      exact hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b _
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hmem : t ∈ Set.Ioc 0 b
      · rw [Set.indicator_of_mem hmem,
          abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [ht.2]) k)
            (liTwo_nonneg r ht.1.le ht.2.le))]
        exact (mul_le_mul (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))
          (liTwo_le_multipleZeta r ht.1.le ht.2.le)
          (liTwo_nonneg r ht.1.le ht.2.le) zero_le_one).trans_eq (one_mul _)
      · rw [Set.indicator_of_notMem hmem, abs_zero]; exact hC
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have hev : ∀ᶠ b : ℝ in 𝓝[<] 1,
          (1 - t) ^ k * liTwo r t =
            (Set.Ioc 0 b).indicator (fun x : ℝ ↦ (1 - x) ^ k * liTwo r x) t := by
        filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb
        exact (Set.indicator_of_mem (show t ∈ Set.Ioc 0 b from ⟨ht.1, hb.1.le⟩)
          (fun x : ℝ ↦ (1 - x) ^ k * liTwo r x)).symm
      exact tendsto_const_nhds.congr' hev
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc 0 b = Set.Ioc 0 b := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, lt_of_le_of_lt h.2 hb.2⟩, h⟩⟩
  rw [intervalIntegral.integral_of_le hb.1.le,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter]

private lemma integral_one_sub_pow_mul_liTwoDeriv (r m : ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (∫ t in (0 : ℝ)..b, (1 - t) ^ m * liTwoDeriv r t) =
      (m : ℝ) * (∫ t in (0 : ℝ)..b, (1 - t) ^ (m - 1) * liTwo (r + 1) t) +
        (1 - b) ^ m * liTwo (r + 1) b := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun u : ℝ ↦ -(1 - u) ^ m * liTwo (r + 1) u)
        ((m : ℝ) * ((1 - t) ^ (m - 1) * liTwo (r + 1) t) -
          (1 - t) ^ m * liTwoDeriv r t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hb0] at ht
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(1 - u) ^ m) ((m : ℝ) * (1 - t) ^ (m - 1)) t :=
      (((hasDerivAt_id t).const_sub 1).pow m).neg.congr_deriv (by simp only [id_eq]; ring)
    exact (hd1.mul (hasDerivAt_liTwo_succ r
      (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))).congr_deriv (by ring)
  have hint1 :=
    (intervalIntegrable_one_sub_pow_mul_liTwo (r + 1) (m - 1) hb0 hb1.le).const_mul (m : ℝ)
  have hint2 := intervalIntegrable_one_sub_pow_mul_liTwoDeriv r m hb0 hb1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  simp only [sub_zero, one_pow, liTwo_succ_zero, mul_zero] at hftc
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma integral_liTwoDeriv (r : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (∫ t in (0 : ℝ)..b, liTwoDeriv r t) = liTwo (r + 1) b := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (liTwo (r + 1)) (liTwoDeriv r t) t :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le hb0] at ht
      exact hasDerivAt_liTwo_succ r (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  simpa [liTwo_succ_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_liTwoDeriv r hb0 hb1).intervalIntegrable_of_Icc hb0)

private lemma iterIntSeq_step (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iterIntSeq (r + 1) n - iterIntSeq (r + 1) (n - 1) = -(1 / (n : ℝ) ^ 2) * iterIntSeq r n := by
  have hrel_b : ∀ b : ℝ, 0 < b → b < 1 →
      (1 - b) ^ n * b * liTwoDeriv r b =
        -(n : ℝ) * (∫ t in (0 : ℝ)..b, (1 - t) ^ (n - 1) * liTwoDeriv r t) +
          (n : ℝ) * (∫ t in (0 : ℝ)..b, (1 - t) ^ n * liTwoDeriv r t) +
          ∫ t in (0 : ℝ)..b, (1 - t) ^ (n - 1) * liTwo r t := fun b hb0 hb1 ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun u : ℝ ↦ (1 - u) ^ n * (u * liTwoDeriv r u))
          (-(n : ℝ) * ((1 - t) ^ (n - 1) * liTwoDeriv r t) +
            (n : ℝ) * ((1 - t) ^ n * liTwoDeriv r t) +
            (1 - t) ^ (n - 1) * liTwo r t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hb0.le] at ht
      have h1t : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ n) (-(n : ℝ) * (1 - t) ^ (n - 1)) t :=
        (((hasDerivAt_id t).const_sub 1).pow n).congr_deriv (by simp only [id_eq]; ring)
      refine (hd1.mul (hasDerivAt_mul_liTwoDeriv r
        (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))).congr_deriv ?_
      have hpow : (1 - t) ^ n = (1 - t) ^ (n - 1) * (1 - t) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hpow]; field_simp [h1t]; ring
    have hint1 :=
      (intervalIntegrable_one_sub_pow_mul_liTwoDeriv r (n - 1) hb0.le hb1).const_mul (-(n : ℝ))
    have hint2 := (intervalIntegrable_one_sub_pow_mul_liTwoDeriv r n hb0.le hb1).const_mul (n : ℝ)
    have hint3 := intervalIntegrable_one_sub_pow_mul_liTwo r (n - 1) hb0.le hb1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hint1.add hint2).add hint3)
    simp only [zero_mul, mul_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    linarith
  have hli_lim : Tendsto (liTwo (r + 1)) (𝓝[<] 1) (𝓝 (liTwo (r + 1) 1)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact (continuousOn_liTwo (r + 1) 1 (Set.right_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  let J : ℕ → ℝ → ℝ := fun m b ↦
    if m = 0 then liTwo (r + 1) b
    else (m : ℝ) * ∫ t in (0 : ℝ)..b, (1 - t) ^ (m - 1) * liTwo (r + 1) t
  let B : ℝ → ℝ := fun b ↦
    if n = 1 then (1 - b) ^ n * liTwo (r + 1) b
    else ((1 - b) ^ n - (1 - b) ^ (n - 1)) * liTwo (r + 1) b
  have hJ_lim : ∀ m : ℕ, Tendsto (J m) (𝓝[<] 1) (𝓝 (iterIntSeq (r + 1) m)) := fun m ↦ by
    dsimp only [J, iterIntSeq]
    split_ifs with hm0
    · rwa [← liTwo_one_right]
    · exact (tendsto_integral_pow_mul_liTwo (r + 1) (m - 1)).const_mul (m : ℝ)
  have hpow_lim : ∀ m : ℕ, 1 ≤ m → Tendsto (fun b : ℝ ↦ (1 - b) ^ m) (𝓝[<] 1) (𝓝 0) :=
    fun m hm ↦ by
      have hc : Continuous (fun b : ℝ ↦ (1 - b) ^ m) := by fun_prop
      have hct : Tendsto (fun b : ℝ ↦ (1 - b) ^ m) (𝓝[<] 1) (𝓝 ((1 - (1 : ℝ)) ^ m)) :=
        hc.continuousWithinAt
      simpa [sub_self, zero_pow (by omega : m ≠ 0)] using hct
  have hB_lim : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    dsimp only [B]
    split_ifs with hn1
    · simpa using (hpow_lim n hn).mul hli_lim
    · simpa using ((hpow_lim n hn).sub (hpow_lim (n - 1) (by omega))).mul hli_lim
  have hrel_J : ∀ b : ℝ, 0 < b → b < 1 →
      (1 - b) ^ n * b * liTwoDeriv r b =
        (n : ℝ) * (J n b - J (n - 1) b) + (n : ℝ) * B b +
          ∫ t in (0 : ℝ)..b, (1 - t) ^ (n - 1) * liTwo r t := fun b hb0 hb1 ↦ by
    rw [hrel_b b hb0 hb1, integral_one_sub_pow_mul_liTwoDeriv r n hb0.le hb1]
    dsimp only [J, B]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.sub_self, Nat.cast_one, one_mul, pow_one, pow_zero, ↓reduceIte,
        integral_liTwoDeriv r hb0.le hb1]
      ring
    · have hn2 : n - 1 ≠ 0 := by omega
      simp only [hn1, hn2, ↓reduceIte,
        integral_one_sub_pow_mul_liTwoDeriv r (n - 1) hb0.le hb1, Nat.cast_sub hn]
      ring
  have hlim_zero : Tendsto (fun b : ℝ ↦ (1 - b) ^ n * b * liTwoDeriv r b) (𝓝[<] 1) (𝓝 0) := by
    have hpow : Tendsto (fun b : ℝ ↦ (1 - b) ^ (n - 1)) (𝓝[<] 1)
        (𝓝 ((1 - (1 : ℝ)) ^ (n - 1))) := by
      have hc : Continuous (fun b : ℝ ↦ (1 - b) ^ (n - 1)) := by fun_prop
      exact hc.continuousWithinAt (s := Set.Iio 1) (x := 1)
    refine ((hpow.mul (tendsto_one_sub_mul_liTwoDeriv_nhdsLT_one r)).congr' ?_).trans
      (by simp)
    filter_upwards with b
    have hexp : (1 - b) ^ n = (1 - b) ^ (n - 1) * (1 - b) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hexp]; ring
  have hlim_rhs : Tendsto (fun b : ℝ ↦
      (n : ℝ) * (J n b - J (n - 1) b) + (n : ℝ) * B b +
        ∫ t in (0 : ℝ)..b, (1 - t) ^ (n - 1) * liTwo r t)
      (𝓝[<] 1)
      (𝓝 ((n : ℝ) * (iterIntSeq (r + 1) n - iterIntSeq (r + 1) (n - 1)) +
        (n : ℝ) * 0 + ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * liTwo r t)) :=
    ((((hJ_lim n).sub (hJ_lim (n - 1))).const_mul (n : ℝ)).add (hB_lim.const_mul (n : ℝ))).add
      (tendsto_integral_pow_mul_liTwo r (n - 1))
  have hlim_lhs : Tendsto (fun b : ℝ ↦
      (n : ℝ) * (J n b - J (n - 1) b) + (n : ℝ) * B b +
        ∫ t in (0 : ℝ)..b, (1 - t) ^ (n - 1) * liTwo r t)
      (𝓝[<] 1) (𝓝 0) :=
    hlim_zero.congr'
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb; exact hrel_J b hb.1 hb.2)
  have heq_zero := tendsto_nhds_unique hlim_rhs hlim_lhs
  simp only [mul_zero, add_zero] at heq_zero
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hint_eq : (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * liTwo r t) =
      (1 / (n : ℝ)) * iterIntSeq r n := by
    dsimp only [iterIntSeq]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    field_simp [hn_ne]
  rw [hint_eq] at heq_zero
  have heq_mul : (n : ℝ) ^ 2 * (iterIntSeq (r + 1) n - iterIntSeq (r + 1) (n - 1)) +
      iterIntSeq r n = 0 := by
    have h1 := congrArg ((n : ℝ) * ·) heq_zero
    rw [mul_zero, mul_add, ← mul_assoc, ← sq, one_div, ← mul_assoc, mul_inv_cancel₀ hn_ne,
      one_mul] at h1
    exact h1
  have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  refine mul_left_cancel₀ hn2_ne ?_
  calc
    (n : ℝ) ^ 2 * (iterIntSeq (r + 1) n - iterIntSeq (r + 1) (n - 1))
      = -iterIntSeq r n := eq_neg_of_add_eq_zero_left heq_mul
    _ = (n : ℝ) ^ 2 * (-(1 / (n : ℝ) ^ 2) * iterIntSeq r n) := by
      rw [← mul_assoc, mul_neg, one_div, mul_inv_cancel₀ hn2_ne, neg_one_mul]

private lemma iterIntRhs_zero_right (r : ℕ) :
    iterIntRhs r 0 = MultipleZeta.multipleZeta (List.replicate r 2) := by
  dsimp only [iterIntRhs]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [List.replicate_succ, MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (by simp)]
    simp
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos r))).elim

private lemma iterIntRhs_step (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iterIntRhs (r + 1) n - iterIntRhs (r + 1) (n - 1) = -(1 / (n : ℝ) ^ 2) * iterIntRhs r n := by
  dsimp only [iterIntRhs]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil, pow_zero, one_mul,
    Nat.sub_zero, sub_self, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar := MultipleZeta.unsignedHarmonicStar_replicate_two hn (j + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, div_one, one_mul] at hstar
  have htail : (∑ k ∈ Finset.range (j + 1),
        (1 / (n : ℝ) ^ (2 * (j + 1 - k))) *
          MultipleZeta.unsignedHarmonicStar (n - 1) (List.replicate k 2)) =
      (1 / (n : ℝ) ^ 2) * MultipleZeta.unsignedHarmonicStar n (List.replicate j 2) := by
    rw [MultipleZeta.unsignedHarmonicStar_replicate_two hn j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : 2 + 2 * (j - k) = 2 * (j + 1 - k) := by omega
    rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
  rw [htail] at hstar
  have hsub_star : MultipleZeta.unsignedHarmonicStar n (List.replicate (j + 1) 2) -
      MultipleZeta.unsignedHarmonicStar (n - 1) (List.replicate (j + 1) 2) =
      (1 / (n : ℝ) ^ 2) * MultipleZeta.unsignedHarmonicStar n (List.replicate j 2) := by
    linarith
  have hsub_idx : r + 1 - (j + 1) = r - j := by omega
  rw [hsub_idx, ← sub_mul, pow_succ,
    show (-1 : ℝ) ^ j * (-1) * MultipleZeta.unsignedHarmonicStar n (List.replicate (j + 1) 2) -
        (-1 : ℝ) ^ j * (-1) * MultipleZeta.unsignedHarmonicStar (n - 1) (List.replicate (j + 1) 2) =
      (-1 : ℝ) ^ j * (-1) *
        (MultipleZeta.unsignedHarmonicStar n (List.replicate (j + 1) 2) -
          MultipleZeta.unsignedHarmonicStar (n - 1) (List.replicate (j + 1) 2)) by ring,
    hsub_star]
  ring

private lemma integral_one_sub_pow (k : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ k) = 1 / ((k + 1 : ℕ) : ℝ) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -(1 - u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((1 - t) ^ k) t :=
    fun t _ ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine ((((hasDerivAt_id t).const_sub 1).pow (k + 1)).neg.div_const
        ((k + 1 : ℕ) : ℝ)).congr_deriv ?_
      simp only [id_eq, Nat.add_sub_cancel]; field_simp [hk1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1)
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, sub_zero,
    one_pow, zero_sub, neg_div, neg_neg] at hftc
  exact hftc

private lemma iterIntSeq_eq_iterIntRhs (r n : ℕ) : iterIntSeq r n = iterIntRhs r n := by
  induction r generalizing n with
  | zero =>
    dsimp only [iterIntSeq, iterIntRhs]
    split_ifs with hn0
    · simp
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil, MultipleZeta.multipleZeta_nil,
        pow_zero, mul_one, liTwo_zero_left, integral_one_sub_pow,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
      have hn : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn]
  | succ r ihr =>
    induction n with
    | zero =>
      dsimp only [iterIntSeq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), iterIntRhs_zero_right]
    | succ m ihm =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have h1 := iterIntSeq_step r hm1
      have h2 := iterIntRhs_step r hm1
      rw [Nat.add_sub_cancel] at h1 h2
      rw [ihm, ihr (m + 1)] at h1
      linarith

end IteratedIntegralRecurrence

/-! ### 3. Theorem 3.1 and the Odd Harmonic Number Series Identity -/

section TheoremThreeOne

private lemma image_sq_Ioo : (fun s : ℝ ↦ s ^ 2) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩,
    fun ⟨ht0, ht1⟩ ↦ ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩⟩
  calc
    Real.sqrt t < Real.sqrt 1 := Real.sqrt_lt_sqrt ht0.le ht1
    _ = 1 := Real.sqrt_one

private lemma integral_Ioo_inv_sqrt_sub_one_mul_liTwo (r : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, (1 / Real.sqrt t - 1) / (1 - t) * liTwo r t) =
      2 * ∫ s in Set.Ioo (0 : ℝ) 1, liTwo r (s ^ 2) / (1 + s) := by
  have hcm : (2 : ℝ) * (∫ s in Set.Ioo (0 : ℝ) 1, liTwo r (s ^ 2) / (1 + s)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, 2 * (liTwo r (s ^ 2) / (1 + s)) :=
    (MeasureTheory.integral_const_mul (2 : ℝ) _).symm
  rw [hcm]
  conv_lhs =>
    rw [← image_sq_Ioo,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
        (g := fun t : ℝ ↦ (1 / Real.sqrt t - 1) / (1 - t) * liTwo r t) measurableSet_Ioo
        (fun s _ ↦ ((hasDerivAt_pow 2 s).congr_deriv (by simp)).hasDerivWithinAt)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by nlinarith [hs₁.1, hs₂.1])]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := hs.1; have h1ms : 1 - s ≠ 0 := by linarith [hs.2]
  have h1ps : 1 + s ≠ 0 := by linarith [hs.1]
  rw [smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), Real.sqrt_sq hs0.le,
    show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
  field_simp [hs0.ne', h1ms, h1ps]

private lemma integral_Ioo_one_div_one_add :
    (∫ s in Set.Ioo (0 : ℝ) 1, (1 : ℝ) / (1 + s)) = Real.log 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact ((hasDerivAt_id s).const_add 1).log (by dsimp; linarith [hs.1])
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 : ℝ) / (1 + s)) volume 0 1 :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ by dsimp; linarith [hs.1])).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [add_zero, Real.log_one, sub_zero] at hftc
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hftc
  exact hftc

private lemma summable_centralBinomHalf_div_succ :
    Summable (fun n : ℕ ↦ Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have hp := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1))
  refine hp.of_nonneg_of_le
    (fun n ↦ div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _)) fun n ↦ ?_
  have hwallis := Real.centralBinomHalf_le_inv_sqrt (n + 1)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsq_le : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  calc
    Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)
      ≤ (1 / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1)) / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ ≤ (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hn1.le,
        ← Real.rpow_neg_one, ← Real.rpow_add hn1]
      congr 1; ring

private lemma hasSum_centralBinomHalf_div_succ :
    HasSum (fun n : ℕ ↦ Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) (2 * Real.log 2) := by
  let f : ℕ → ℝ → ℝ := fun n t ↦ Real.centralBinomHalf (n + 1) * (1 - t) ^ n
  have hf_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (f n) (Set.Ioo 0 1) := fun n ↦
    integrableOn_Ioo_of_intervalIntegrable
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).intervalIntegrable 0 1)
  have hf_eval : ∀ n : ℕ, (∫ t in Set.Ioo (0 : ℝ) 1, f n t) =
      Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_one_sub_pow]
    ring
  have hf_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f n t‖) := by
    refine summable_centralBinomHalf_div_succ.congr fun n ↦ ?_
    rw [← hf_eval n]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.centralBinomHalf_pos _).le
      (pow_nonneg (by linarith [ht.2]) n))]
  have hf_tsum : Set.EqOn (fun t : ℝ ↦ ∑' n : ℕ, f n t)
      (fun t : ℝ ↦ (1 / Real.sqrt t - 1) / (1 - t) * liTwo 0 t) (Set.Ioo 0 1) := by
    intro t ht; dsimp only
    have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1t_ne : 1 - t ≠ 0 := by linarith [ht.2]
    have hbin := Real.hasSum_centralBinomHalf_mul_pow h1t_abs
    rw [← hasSum_nat_add_iff' 1] at hbin
    simp only [Finset.sum_range_one, Real.centralBinomHalf_zero, pow_zero, mul_one,
      sub_sub_cancel] at hbin
    rw [liTwo_zero_left, mul_one]
    refine (eq_div_iff h1t_ne).mpr ?_
    rw [← tsum_mul_right,
      show (∑' n : ℕ, f n t * (1 - t)) =
        ∑' n : ℕ, Real.centralBinomHalf (n + 1) * (1 - t) ^ (n + 1) from
      tsum_congr fun n ↦ by dsimp only [f]; rw [pow_succ]; ring,
      hbin.tsum_eq, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg ht.1.le,
      show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  have heq : (∑' n : ℕ, Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) = 2 * Real.log 2 := by
    simp_rw [← hf_eval]
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hf_sum,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hf_tsum,
      integral_Ioo_inv_sqrt_sub_one_mul_liTwo 0]
    simp_rw [liTwo_zero_left]
    rw [integral_Ioo_one_div_one_add]
  exact heq ▸ summable_centralBinomHalf_div_succ.hasSum

private lemma integral_Ioo_liTwo_sq_sub_one_div_one_add {r : ℕ} (hr : 1 ≤ r) :
    (∫ s in Set.Ioo (0 : ℝ) 1, (liTwo r (s ^ 2) - liTwo r 1) / (1 + s)) =
      ∑' n : ℕ, altHarmonicEven (n + 1) *
        unsignedHarmonic n (List.replicate (r - 1) 2) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  let C := MultipleZeta.multipleZeta (List.replicate m 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
  let G : ℕ → ℝ → ℝ := fun n s ↦
    (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) *
      ((s ^ (2 * (n + 1)) - 1) / (1 + s))
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ (liTwo (m + 1) (s ^ 2) - liTwo (m + 1) 1) / (1 + s))
      (fun s : ℝ ↦ ∑' n : ℕ, G n s) (Set.Ioo 0 1) := by
    intro s hs; dsimp only
    have hs2 : |s ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg s)]; nlinarith [hs.1, hs.2]
    rw [liTwo_succ_eq_tsum m hs2, liTwo_succ_eq_tsum m (by norm_num),
      ← (summable_unsignedHarmonic_div_sq_mul_pow m hs2).tsum_sub
        (summable_unsignedHarmonic_div_sq_mul_pow m (by norm_num)),
      ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    dsimp only [G]
    rw [one_pow, mul_one, ← pow_mul]; ring
  have hG_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (G n) (Set.Ioo 0 1) := fun n ↦ by
    have hc : ContinuousOn (G n) (Set.Icc 0 1) :=
      continuousOn_const.mul
        ((((continuous_id.pow (2 * (n + 1))).sub continuous_const).continuousOn).div
          (continuousOn_const.add continuousOn_id)
          (fun x hx ↦ by dsimp; linarith [hx.1]))
    exact integrableOn_Ioo_of_intervalIntegrable (hc.intervalIntegrable_of_Icc zero_le_one)
  have hG_sum : Summable (fun n : ℕ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, ‖G n s‖) := by
    refine (summable_inv_nat_add_one_sq.mul_left C).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle : ∫ s in Set.Ioo (0 : ℝ) 1, ‖G n s‖ ≤
        ∫ _s in Set.Ioo (0 : ℝ) 1, C * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_on (hG_int n).norm
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [G]
      have hnum : |s ^ (2 * (n + 1)) - 1| ≤ 1 := by
        have h0 : 0 ≤ s ^ (2 * (n + 1)) := pow_nonneg hs.1.le _
        have h1 : s ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
        rw [abs_of_nonpos (by linarith)]; linarith
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (unsignedHarmonic_nonneg n _) (by positivity)),
        abs_div, abs_of_pos (by linarith [hs.1] : 0 < 1 + s)]
      calc
        (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) *
            (|s ^ (2 * (n + 1)) - 1| / (1 + s))
          ≤ (C / ((n + 1 : ℕ) : ℝ) ^ 2) * (1 / 1) :=
            mul_le_mul (div_le_div_of_nonneg_right (unsignedHarmonic_replicate_le_multipleZeta n m)
              (by positivity)) (div_le_div₀ zero_le_one hnum zero_lt_one (by linarith [hs.1]))
              (div_nonneg (abs_nonneg _) (by linarith [hs.1])) (mul_nonneg hC (by positivity))
        _ = C * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by ring
    refine hle.trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [G]
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow_sub_one_div_one_add (n + 1)]
  ring

/-- **Theorem 3.1 (`\label{thm-MZVs-zeta}`, Eq. `\eqref{thm-equ-MZVs-zeta}`)**:
for every positive integer $r \ge 1$,
$$\sum_{n=1}^\infty \frac{\bar{H}_{2n} \zeta_{n-1}(\{2\}_{r-1})}{n^2} =
  \sum_{j=1}^r (-1)^j (1 - 4^{-j}) \zeta(\{2\}_{r - j}) \zeta(2j + 1).$$ -/
theorem theorem_3_1 {r : ℕ} (hr : 1 ≤ r) :
    (∑' n : ℕ,
      altHarmonicEven (n + 1) *
        unsignedHarmonic n (List.replicate (r - 1) 2) / ((n + 1 : ℕ) : ℝ) ^ 2) =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ j * (1 - (4 : ℝ)⁻¹ ^ j) *
          MultipleZeta.multipleZeta (List.replicate (r - j) 2) *
          (riemannZeta ((2 * j + 1 : ℕ) : ℂ)).re := by
  let C := MultipleZeta.multipleZeta (List.replicate r 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 r)
  let F : ℕ → ℝ → ℝ := fun n t ↦ Real.centralBinomHalf (n + 1) * ((1 - t) ^ n * liTwo r t)
  have hF_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (F n) (Set.Ioo 0 1) := fun n ↦
    integrableOn_Ioo_of_intervalIntegrable
      ((intervalIntegrable_one_sub_pow_mul_liTwo r n zero_le_one le_rfl).const_mul _)
  have hF_norm : ∀ n : ℕ, (∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) =
      Real.centralBinomHalf (n + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t := fun n ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.centralBinomHalf_pos _).le
      (mul_nonneg (pow_nonneg (by linarith [ht.2]) n) (liTwo_nonneg r ht.1.le ht.2.le)))]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) := by
    refine (summable_centralBinomHalf_div_succ.mul_left C).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hF_norm n]
    have hint_le : (∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t) ≤
        C * (1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h1 : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ n * liTwo r t) ≤
          ∫ t in Set.Ioo (0 : ℝ) 1, C * (1 - t) ^ n := by
        refine MeasureTheory.setIntegral_mono_on
          (integrableOn_Ioo_of_intervalIntegrable
            (intervalIntegrable_one_sub_pow_mul_liTwo r n zero_le_one le_rfl))
          (integrableOn_Ioo_of_intervalIntegrable
            ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).intervalIntegrable
              0 1))
          measurableSet_Ioo fun t ht ↦ ?_
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (liTwo_le_multipleZeta r ht.1.le ht.2.le)
          (pow_nonneg (by linarith [ht.2]) n)
      refine h1.trans_eq ?_
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_one_sub_pow]
    calc
      Real.centralBinomHalf (n + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t
        ≤ Real.centralBinomHalf (n + 1) * (C * (1 / ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_le (Real.centralBinomHalf_pos _).le
      _ = C * (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) := by ring
  have hF_tsum : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n t) = (1 / Real.sqrt t - 1) / (1 - t) * liTwo r t := fun t ht ↦ by
    have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1t_ne : 1 - t ≠ 0 := by linarith [ht.2]
    have hbin := Real.hasSum_centralBinomHalf_mul_pow h1t_abs
    rw [← hasSum_nat_add_iff' 1] at hbin
    simp only [Finset.sum_range_one, Real.centralBinomHalf_zero, pow_zero, mul_one,
      sub_sub_cancel] at hbin
    have hsum_cb : (∑' n : ℕ, Real.centralBinomHalf (n + 1) * (1 - t) ^ n) =
        (1 / Real.sqrt t - 1) / (1 - t) := by
      refine (eq_div_iff h1t_ne).mpr ?_
      rw [← tsum_mul_right,
        show (∑' n : ℕ, Real.centralBinomHalf (n + 1) * (1 - t) ^ n * (1 - t)) =
          ∑' n : ℕ, Real.centralBinomHalf (n + 1) * (1 - t) ^ (n + 1) from
        tsum_congr fun n ↦ by rw [pow_succ]; ring,
        hbin.tsum_eq, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg ht.1.le,
        show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
    dsimp only [F]; simp_rw [← mul_assoc]; rw [tsum_mul_right, hsum_cb]
  have hstep_n : ∀ n : ℕ,
      Real.centralBinomHalf (n + 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t) =
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j * MultipleZeta.multipleZeta (List.replicate (r - j) 2) *
            ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
              MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate j 2)) := fun n ↦ by
    have heq := iterIntSeq_eq_iterIntRhs r (n + 1)
    dsimp only [iterIntSeq, iterIntRhs] at heq
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), Nat.add_sub_cancel] at heq
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hint : (∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t) =
        (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ j * MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate j 2) *
              MultipleZeta.multipleZeta (List.replicate (r - j) 2) := by
      rw [← heq]; field_simp [hn1]
    rw [hint, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsummable_j : ∀ j ∈ Finset.range (r + 1),
      Summable (fun n : ℕ ↦
        (-1 : ℝ) ^ j * MultipleZeta.multipleZeta (List.replicate (r - j) 2) *
          ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate j 2))) := fun j _ ↦ by
    refine Summable.mul_left _ ?_
    cases j with
    | zero => simpa using summable_centralBinomHalf_div_succ
    | succ j' =>
      refine (summable_centralBinomHalf_div_succ.mul_left
        (MultipleZeta.multipleZetaStar (List.replicate (j' + 1) 2))).of_nonneg_of_le
        (fun n ↦ mul_nonneg (div_nonneg (Real.centralBinomHalf_pos _).le (by positivity))
          (MultipleZeta.unsignedHarmonicStar_nonneg _ _)) fun n ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (MultipleZeta.unsignedHarmonicStar_le_multipleZetaStar
          (fun c hc ↦ by rw [List.eq_of_mem_replicate hc]; omega) (fun _ ↦ by simp) (n + 1))
        (div_nonneg (Real.centralBinomHalf_pos _).le (by positivity))
  have hlhs_eq : (∑' n : ℕ,
      Real.centralBinomHalf (n + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t) =
      2 * ∫ s in Set.Ioo (0 : ℝ) 1, liTwo r (s ^ 2) / (1 + s) := by
    have h1 : (∑' n : ℕ,
        Real.centralBinomHalf (n + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t) =
        ∑' n : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, F n t := tsum_congr fun n ↦ by
      rw [← hF_norm n]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.centralBinomHalf_pos _).le
        (mul_nonneg (pow_nonneg (by linarith [ht.2]) n) (liTwo_nonneg r ht.1.le ht.2.le)))]
    rw [h1, MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hF_tsum,
      integral_Ioo_inv_sqrt_sub_one_mul_liTwo r]
  have hrhs_eq : (∑' n : ℕ,
      Real.centralBinomHalf (n + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * liTwo r t) =
      2 * C * Real.log 2 +
        2 * ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (1 - (4 : ℝ)⁻¹ ^ j) *
            MultipleZeta.multipleZeta (List.replicate (r - j) 2) *
            (riemannZeta ((2 * j + 1 : ℕ) : ℂ)).re := by
    simp_rw [hstep_n]
    rw [Summable.tsum_finsetSum hsummable_j, Finset.sum_range_succ']
    simp only [List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil, mul_one,
      pow_zero, one_mul, Nat.sub_zero, tsum_mul_left, hasSum_centralBinomHalf_div_succ.tsum_eq]
    rw [add_comm]
    congr 1
    · dsimp only [C]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
        (fun k _ ↦ ?_)
      rw [theorem_2_2 (Nat.succ_pos k),
        show 2 * (k + 1) + 1 = 1 + k.succ * 2 by rw [Nat.succ_eq_add_one]; ring,
        Nat.succ_eq_add_one]
      ring
  have hlog2_int : (∫ s in Set.Ioo (0 : ℝ) 1, liTwo r 1 / (1 + s)) = C * Real.log 2 := by
    have hfun : (fun s : ℝ ↦ liTwo r 1 / (1 + s)) =
        fun s : ℝ ↦ C * ((1 : ℝ) / (1 + s)) := by
      ext s; dsimp only [C]; rw [liTwo_one_right]; ring
    rw [hfun, MeasureTheory.integral_const_mul, integral_Ioo_one_div_one_add]
  have hint_sub : (∫ s in Set.Ioo (0 : ℝ) 1, (liTwo r (s ^ 2) - liTwo r 1) / (1 + s)) =
      (∫ s in Set.Ioo (0 : ℝ) 1, liTwo r (s ^ 2) / (1 + s)) -
        ∫ s in Set.Ioo (0 : ℝ) 1, liTwo r 1 / (1 + s) := by
    have hi1 :
        MeasureTheory.IntegrableOn (fun s : ℝ ↦ liTwo r (s ^ 2) / (1 + s)) (Set.Ioo 0 1) :=
      integrableOn_Ioo_of_intervalIntegrable
        ((((continuousOn_liTwo r).comp (continuous_id.pow 2).continuousOn fun s hs ↦ by
          dsimp; exact ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩).div
          (continuousOn_const.add continuousOn_id)
          (fun s hs ↦ by dsimp; linarith [hs.1])).intervalIntegrable_of_Icc zero_le_one)
    have hi2 : MeasureTheory.IntegrableOn (fun s : ℝ ↦ liTwo r 1 / (1 + s)) (Set.Ioo 0 1) :=
      integrableOn_Ioo_of_intervalIntegrable
        ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun s hs ↦ by dsimp; linarith [hs.1])).intervalIntegrable_of_Icc zero_le_one)
    rw [show (fun s : ℝ ↦ (liTwo r (s ^ 2) - liTwo r 1) / (1 + s)) =
        fun s : ℝ ↦ liTwo r (s ^ 2) / (1 + s) - liTwo r 1 / (1 + s) from funext fun s ↦ by ring,
      MeasureTheory.integral_sub hi1 hi2]
  have hcomb : 2 * (∑' n : ℕ, altHarmonicEven (n + 1) *
        unsignedHarmonic n (List.replicate (r - 1) 2) / ((n + 1 : ℕ) : ℝ) ^ 2) =
      2 * ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ j * (1 - (4 : ℝ)⁻¹ ^ j) *
          MultipleZeta.multipleZeta (List.replicate (r - j) 2) *
          (riemannZeta ((2 * j + 1 : ℕ) : ℂ)).re := by
    rw [← integral_Ioo_liTwo_sq_sub_one_div_one_add hr, hint_sub, hlog2_int]
    linarith [hlhs_eq, hrhs_eq]
  linarith

private lemma harmonicNum_le_six_mul_sqrt (n : ℕ) :
    harmonicNum (n + 1) ≤ 6 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr hn2
  have hlog_sqrt : Real.log (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (((n + 1 : ℕ) : ℝ) + 1) =
        2 * Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [Real.log_sqrt hn2.le]; ring
    linarith
  have hsqrt_le : Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have h1 : Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt (4 * ((n + 1 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (4 * ((n + 1 : ℕ) : ℝ)) = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    linarith
  have hharm := harmonicNum_le_one_add_log (n + 1)
  linarith

private lemma summable_harmonicNum_mul_unsignedHarmonic_div_sq (m : ℕ) :
    Summable (fun n : ℕ ↦
      harmonicNum (n + 1) *
        unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  let C := MultipleZeta.multipleZeta (List.replicate m 2)
  have hC : 0 ≤ C :=
    (unsignedHarmonic_nonneg 0 _).trans (unsignedHarmonic_replicate_le_multipleZeta 0 m)
  have hp : Summable (fun n : ℕ ↦ (6 * C) * ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1))).mul_left (6 * C)
  refine hp.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · have hh : 0 ≤ harmonicNum (n + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
    exact div_nonneg (mul_nonneg hh (unsignedHarmonic_nonneg n _)) (by positivity)
  · have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnum : harmonicNum (n + 1) * unsignedHarmonic n (List.replicate m 2) ≤
        (6 * Real.sqrt ((n + 1 : ℕ) : ℝ)) * C :=
      mul_le_mul (harmonicNum_le_six_mul_sqrt n) (unsignedHarmonic_replicate_le_multipleZeta n m)
        (unsignedHarmonic_nonneg n _) (by positivity)
    calc
      harmonicNum (n + 1) * unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ (6 * Real.sqrt ((n + 1 : ℕ) : ℝ) * C) / ((n + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = (6 * C) * ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ)) 2,
          ← Real.rpow_neg hn1.le,
          show (6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * C *
              ((n + 1 : ℕ) : ℝ) ^ (-((2 : ℕ) : ℝ)) =
            (6 * C) * (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              ((n + 1 : ℕ) : ℝ) ^ (-((2 : ℕ) : ℝ))) by ring,
          ← Real.rpow_add hn1]
        congr 2; norm_num

private lemma summable_oddHarmonicNum_mul_unsignedHarmonic_div_sq (m : ℕ) :
    Summable (fun n : ℕ ↦
      oddHarmonicNum (n + 1) *
        unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  refine ((summable_harmonicNum_mul_unsignedHarmonic_div_sq m).mul_left 2).of_nonneg_of_le
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [oddHarmonicNum_def]
    have ho : 0 ≤ ∑ k ∈ Finset.Icc 1 (n + 1), 1 / ((k : ℝ) - 1 / 2) :=
      Finset.sum_nonneg fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hden : 0 < (k : ℝ) - 1 / 2 := by linarith
        positivity
    exact div_nonneg (mul_nonneg ho (unsignedHarmonic_nonneg n _)) (by positivity)
  · have ho_le : oddHarmonicNum (n + 1) ≤ 2 * harmonicNum (n + 1) := by
      rw [oddHarmonicNum_def, harmonicNum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [mul_one_div]
      calc
        1 / ((k : ℝ) - 1 / 2) ≤ 1 / ((k : ℝ) / 2) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = 2 / (k : ℝ) := by ring
    calc
      oddHarmonicNum (n + 1) * unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ (2 * harmonicNum (n + 1)) * unsignedHarmonic n (List.replicate m 2) /
            ((n + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ho_le (unsignedHarmonic_nonneg n _)) (by positivity)
      _ = 2 * (harmonicNum (n + 1) * unsignedHarmonic n (List.replicate m 2) /
            ((n + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- **Odd harmonic number series identity (Section 3, line 532)**:
for every positive integer $r \ge 1$,
$$\sum_{n=1}^\infty \frac{t_n \zeta_{n-1}(\{2\}_{r-1})}{n^2} =
  \sum_{n=1}^\infty \frac{H_n \zeta_{n-1}(\{2\}_{r-1})}{n^2} -
  2 \sum_{j=1}^r (-1)^j (1 - 4^{-j}) \zeta(\{2\}_{r - j}) \zeta(2j + 1).$$ -/
theorem sum_oddHarmonicNum_mul_unsignedHarmonic_div_sq {r : ℕ} (hr : 1 ≤ r) :
    (∑' n : ℕ,
      oddHarmonicNum (n + 1) *
        unsignedHarmonic n (List.replicate (r - 1) 2) / ((n + 1 : ℕ) : ℝ) ^ 2) =
      (∑' n : ℕ,
        harmonicNum (n + 1) *
          unsignedHarmonic n (List.replicate (r - 1) 2) / ((n + 1 : ℕ) : ℝ) ^ 2) -
        2 * ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (1 - (4 : ℝ)⁻¹ ^ j) *
            MultipleZeta.multipleZeta (List.replicate (r - j) 2) *
            (riemannZeta ((2 * j + 1 : ℕ) : ℂ)).re := by
  have hh := summable_harmonicNum_mul_unsignedHarmonic_div_sq (r - 1)
  have ho := summable_oddHarmonicNum_mul_unsignedHarmonic_div_sq (r - 1)
  have hsub := hh.tsum_sub ho
  have hcongr : (∑' n : ℕ,
      (harmonicNum (n + 1) * unsignedHarmonic n (List.replicate (r - 1) 2) /
          ((n + 1 : ℕ) : ℝ) ^ 2 -
        oddHarmonicNum (n + 1) * unsignedHarmonic n (List.replicate (r - 1) 2) /
          ((n + 1 : ℕ) : ℝ) ^ 2)) =
      2 * ∑' n : ℕ,
        altHarmonicEven (n + 1) * unsignedHarmonic n (List.replicate (r - 1) 2) /
          ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [altHarmonicEven_eq_sub_div_two]; ring
  rw [hcongr, theorem_3_1 hr] at hsub; linarith

end TheoremThreeOne

/-! ### 4. Kuba's Arakawa--Kaneko Zeta Formula -/

section KubaArakawaKaneko

private lemma image_exp_neg_Ioi : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma one_sub_one_sub_pow_eq_mul_sum (n : ℕ) (u : ℝ) :
    1 - (1 - u) ^ (n + 1) = u * ∑ k ∈ Finset.range (n + 1), (1 - u) ^ k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

private lemma integral_Ioo_neg_log_mul_one_sub_pow (n : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (-Real.log u) * (1 - u) ^ n) (Set.Ioo 0 1) ∧
      (∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) * (1 - u) ^ n) =
        harmonicNum (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hint_log : MeasureTheory.IntegrableOn (fun u : ℝ ↦ -Real.log u) (Set.Ioo 0 1) := by
    have h01 : IntervalIntegrable (fun u : ℝ ↦ |Real.log u|) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, ← image_exp_neg_Ioi,
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          (f := fun t : ℝ ↦ Real.exp (-t)) (f' := fun t : ℝ ↦ -Real.exp (-t))
          (g := fun u : ℝ ↦ |Real.log u|) measurableSet_Ioi
          (fun t _ ↦ (((hasDerivAt_neg t).exp).congr_deriv (by simp)).hasDerivWithinAt)
          (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
      have hg : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t) (Set.Ioi 0) := by
        simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
          Real.GammaIntegral_convergent (s := 2) (by norm_num)
      exact hg.congr_fun (fun t ht ↦ by
        simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-t)), Real.log_exp,
          abs_of_nonneg (Set.mem_Ioi.mp ht).le]) measurableSet_Ioi
    exact (integrableOn_Ioo_of_intervalIntegrable h01).congr_fun (fun u hu ↦ by
      dsimp only; rw [abs_of_neg (Real.log_neg hu.1 hu.2)]) measurableSet_Ioo
  have hint_prod : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (-Real.log u) * (1 - u) ^ n) (Set.Ioo 0 1) := by
    refine hint_log.mono' ?_
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    · exact (((Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.ne').neg).mul
        ((continuous_const.sub continuous_id).pow n).continuousOn).aestronglyMeasurable
        measurableSet_Ioo
    · have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog_nn (pow_nonneg (by linarith [hu.2]) n))]
      exact mul_le_of_le_one_right hlog_nn (pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1]))
  refine ⟨hint_prod, ?_⟩
  let S : ℝ → ℝ := fun u ↦ (∑ k ∈ Finset.range (n + 1), (1 - u) ^ k) / ((n + 1 : ℕ) : ℝ)
  let F : ℝ → ℝ := fun u ↦ -(u * Real.log u) * S u
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hF_cont : Continuous F := (Real.continuous_mul_log.neg).mul hS_cont
  have hS_int : (∫ u in (0 : ℝ)..1, S u) = harmonicNum (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    dsimp only [S]
    rw [intervalIntegral.integral_div ((n + 1 : ℕ) : ℝ),
      intervalIntegral.integral_finsetSum (f := fun k (x : ℝ) ↦ (1 - x) ^ k)
        (fun k _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ k).intervalIntegrable 0 1)]
    simp_rw [integral_one_sub_pow]; rw [harmonicNum_def]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun k _ ↦ by push_cast; ring)
  have hF_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ u in ε..1, (-Real.log u) * (1 - u) ^ n) = (∫ u in ε..1, S u) - F ε := fun ε hε0 hε1 ↦ by
    have hF_eq : ∀ u : ℝ,
        F u = ((1 - (1 - u) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)) * (-Real.log u) := fun u ↦ by
      dsimp only [F, S]; rw [one_sub_one_sub_pow_eq_mul_sum]; ring
    have hd : ∀ u ∈ Set.uIcc ε 1, HasDerivAt F ((-Real.log u) * (1 - u) ^ n - S u) u :=
      fun u hu ↦ by
        rw [Set.uIcc_of_le hε1.le] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hε0 hu.1).ne'
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - (1 - x) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ))
            ((1 - u) ^ n) u := by
          refine (((((hasDerivAt_id u).const_sub 1).pow (n + 1)).const_sub 1).div_const
            ((n + 1 : ℕ) : ℝ)).congr_deriv ?_
          simp only [id_eq, Nat.add_sub_cancel]; field_simp [hn1]
        have hd2 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-(1 / u)) u :=
          (Real.hasDerivAt_log hu0).neg.congr_deriv (by ring)
        rw [show F = fun x : ℝ ↦
            ((1 - (1 - x) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)) * (-Real.log x) from funext hF_eq]
        refine (hd1.mul hd2).congr_deriv ?_
        dsimp only [S]; rw [one_sub_one_sub_pow_eq_mul_sum n u]; field_simp [hu0, hn1]; ring
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) * (1 - u) ^ n) volume ε 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_prod).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hε0.le, hε1.le⟩)))
    have hint2 : IntervalIntegrable S volume ε 1 := hS_cont.intervalIntegrable ε 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    simp only [F, Real.log_one, mul_zero, neg_zero, zero_mul, zero_sub] at hftc; linarith
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (∫ u in ε..1, S u) - F ε) (𝓝[>] 0)
      (𝓝 ((∫ u in (0 : ℝ)..1, S u) - F 0)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ u in ε..1, S u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, S u)) :=
      ((intervalIntegral.integral_hasStrictDerivAt_left (hS_cont.intervalIntegrable 0 1)
        (hS_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hS_cont.continuousAt).hasDerivAt.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact h1.sub (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ u in ε..1, (-Real.log u) * (1 - u) ^ n) (𝓝[>] 0)
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) * (1 - u) ^ n)) := by
    have hdom : Tendsto
        (fun ε : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
          (Set.Ioc ε 1).indicator (fun x : ℝ ↦ (-Real.log x) * (1 - x) ^ n) u)
        (𝓝[>] 0) (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) * (1 - u) ^ n)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u : ℝ ↦ -Real.log u) ?_ ?_ hint_log ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        exact hint_prod.aestronglyMeasurable.indicator measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
        have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
        by_cases hmem : u ∈ Set.Ioc ε 1
        · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hlog_nn (pow_nonneg (by linarith [hu.2]) n))]
          exact mul_le_of_le_one_right hlog_nn
            (pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1]))
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hlog_nn
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (-Real.log u) * (1 - u) ^ n =
            (Set.Ioc ε 1).indicator (fun x : ℝ ↦ (-Real.log x) * (1 - x) ^ n) u := by
          filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
          exact (Set.indicator_of_mem (show u ∈ Set.Ioc ε 1 from ⟨hε.2, hu.2.le⟩)
            (fun x : ℝ ↦ (-Real.log x) * (1 - x) ^ n)).symm
        exact tendsto_const_nhds.congr' hev
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc ε 1 = Set.Ioo ε 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨lt_trans hε.1 h.1, h.2⟩, ⟨h.1, h.2.le⟩⟩⟩
    rw [intervalIntegral.integral_of_le hε.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter]
  have hlim_rhs' : Tendsto (fun ε : ℝ ↦ ∫ u in ε..1, (-Real.log u) * (1 - u) ^ n) (𝓝[>] 0)
      (𝓝 ((∫ u in (0 : ℝ)..1, S u) - F 0)) :=
    hlim_rhs.congr'
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact (hF_eps ε hε.1 hε.2).symm)
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs'
  simp only [F, zero_mul, neg_zero] at heq; rw [hS_int] at heq; linarith

private lemma integral_Ioi_div_exp_sub_one_mul_one_sub_exp_neg_pow (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t / (Real.exp t - 1)) * (1 - Real.exp (-t)) ^ (n + 1)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), (t / (Real.exp t - 1)) * (1 - Real.exp (-t)) ^ (n + 1)) =
        harmonicNum (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) (Set.Ioi 0) t :=
    fun t _ ↦ (((hasDerivAt_neg t).exp).congr_deriv (by simp)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)
  obtain ⟨hint_u, heval_u⟩ := integral_Ioo_neg_log_mul_one_sub_pow n
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ (t / (Real.exp t - 1)) * (1 - Real.exp (-t)) ^ (n + 1))
      (fun t : ℝ ↦ |-Real.exp (-t)| • ((-Real.log (Real.exp (-t))) * (1 - Real.exp (-t)) ^ n))
      (Set.Ioi 0) := by
    intro t ht; dsimp only
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1u : 1 - Real.exp (-t) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
    have het : Real.exp t - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ht0]
    rw [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg, pow_succ',
      Real.exp_neg t]
    field_simp [het, h1u, (Real.exp_pos t).ne']
  have hint_t : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t / (Real.exp t - 1)) * (1 - Real.exp (-t)) ^ (n + 1)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_congr_fun hcongr measurableSet_Ioi,
      ← MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        (f := fun x : ℝ ↦ Real.exp (-x)) (g := fun u : ℝ ↦ (-Real.log u) * (1 - u) ^ n)
        measurableSet_Ioi hderiv hinj, image_exp_neg_Ioi]
    exact hint_u
  refine ⟨hint_t, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := fun x : ℝ ↦ Real.exp (-x)) (g := fun u : ℝ ↦ (-Real.log u) * (1 - u) ^ n)
      measurableSet_Ioi hderiv hinj, image_exp_neg_Ioi, heval_u]

/-- **Kuba's Arakawa--Kaneko zeta formula (`\label{Kuba-AKZV}`, Eq. `\eqref{Kuba-AKZV}`)**:
for every positive integer $r \ge 1$,
$$\xi(2; \{2\}_r) = \sum_{n=1}^\infty \frac{\zeta_{n-1}(\{2\}_{r-1}) H_n}{n^3}.$$ -/
theorem arakawaKanekoMultiZeta_two_replicate_two {r : ℕ} (hr : 1 ≤ r) :
    arakawaKanekoMultiZeta 2 (List.replicate r 2) =
      ∑' n : ℕ,
        unsignedHarmonic n (List.replicate (r - 1) 2) * harmonicNum (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, arakawaKanekoMultiZeta_def, Real.Gamma_two, inv_one, one_mul]
  let H : ℕ → ℝ → ℝ := fun n t ↦
    (unsignedHarmonic n (List.replicate m 2) / ((n + 1 : ℕ) : ℝ) ^ 2) *
      ((t / (Real.exp t - 1)) * (1 - Real.exp (-t)) ^ (n + 1))
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ (t ^ ((2 : ℝ) - 1) / (Real.exp t - 1)) *
        (MultipleZeta.multiplePolylog (List.replicate (m + 1) 2)
          ((1 - Real.exp (-t) : ℝ) : ℂ)).re)
      (fun t : ℝ ↦ ∑' n : ℕ, H n t) (Set.Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hu0 : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
    have habs : |1 - Real.exp (-t)| ≤ 1 := by rw [abs_of_pos hu0]; linarith [Real.exp_pos (-t)]
    change (t ^ ((2 : ℝ) - 1) / (Real.exp t - 1)) * liTwo (m + 1) (1 - Real.exp (-t)) = _
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      liTwo_succ_eq_tsum m habs, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [H]; ring
  have hH_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (H n) (Set.Ioi 0) := fun n ↦
    (integral_Ioi_div_exp_sub_one_mul_one_sub_exp_neg_pow n).1.const_mul _
  have hH_eval : ∀ n : ℕ, (∫ t in Set.Ioi (0 : ℝ), H n t) =
      unsignedHarmonic n (List.replicate m 2) * harmonicNum (n + 1) /
        ((n + 1 : ℕ) : ℝ) ^ 3 := fun n ↦ by
    dsimp only [H]
    rw [MeasureTheory.integral_const_mul,
      (integral_Ioi_div_exp_sub_one_mul_one_sub_exp_neg_pow n).2,
      show ((n + 1 : ℕ) : ℝ) ^ 3 = ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) by ring]
    ring
  have hH_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖H n t‖) := by
    have hsum3 : Summable (fun n : ℕ ↦
        unsignedHarmonic n (List.replicate m 2) * harmonicNum (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ 3) := by
      refine (summable_harmonicNum_mul_unsignedHarmonic_div_sq m).of_nonneg_of_le
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hh : 0 ≤ harmonicNum (n + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
        exact div_nonneg (mul_nonneg (unsignedHarmonic_nonneg n _) hh) (by positivity)
      · have hh : 0 ≤ harmonicNum (n + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        calc
          unsignedHarmonic n (List.replicate m 2) * harmonicNum (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3
            ≤ unsignedHarmonic n (List.replicate m 2) * harmonicNum (n + 1) /
                ((n + 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left
                (mul_nonneg (unsignedHarmonic_nonneg n _) hh) (by positivity)
                (pow_le_pow_right₀ hn1 (by omega))
          _ = harmonicNum (n + 1) * unsignedHarmonic n (List.replicate m 2) /
                ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
    refine hsum3.congr fun n ↦ ?_; rw [← hH_eval n]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have het : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht0]
    have hu0 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
    dsimp only [H]; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (div_nonneg (unsignedHarmonic_nonneg n _) (by positivity))
      (mul_nonneg (div_nonneg ht0.le het.le) (pow_nonneg hu0 _)))]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum]; exact tsum_congr hH_eval

end KubaArakawaKaneko

end Papers.arxiv_2510_09052
