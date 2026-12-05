module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable",
   arXiv:2507.20167, https://arxiv.org/abs/2507.20167. Original paper copyright (c) 2025 Taekyun Kim
   and Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or arXiv is implied. See README.md.
-/

public import Papers.arxiv_2507_20167.DegenerateShefferRV
public import Papers.arxiv_2507_20167.DegenerateShefferType
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Identities for Degenerate Sheffer Polynomials and i.i.d. Sums

Formalization of the second half of Section 3 and Section 4 of Taekyun Kim and Dae San Kim,
*Degenerate Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random
variable* (`TK_Kim_136.tex`, `arXiv:2507.20167`), covering:

- i.i.d. partial sums $Y^{(m)} = Y_0 + \cdots + Y_{m-1}$ (`rvPartialSum`),
- Theorem 3.5 (`degenerateShefferRV_sum_uniform`), Eq. (36)
  (`integral_degenerateShefferRV_sum_add` and `integral_degenerateShefferRV_sum_add_sub`), and
  repaired Theorem 3.6 (`integral_degenerateBernoulliOrder_sum_uniform`),
- Eq. (38) (`degenerateShefferRV_sum_bernoulliHalf`) and Theorem 3.7
  (`integral_degenerateShefferRV_sum_bernoulliHalf`),
- Eqs. (39)–(40) (`integral_degenerateShefferType_add_bernoulliHalf`) and
  Theorems 3.8–3.11 (`degenerateShefferType_sub_one_right`,
  `degenerateShefferType_eq_sub_one_right_sub`,
  `sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder`,
  `degenerateBernoulliOrder_add_eq_sum_degenerateEuler`,
  `degenerateEulerOrder_add_eq_sum_degenerateBernoulli`),
- Section 4 Volkenborn-integral remark (Eq. (51)) and $\lambda \to 0$ convergence to classical
  Bernoulli polynomials (`tendsto_degenerateShefferRV_uniform_zero`),
- Concrete probability-space witnesses on $U[0,1]$, $\mathrm{Ber}(1/2)$, and infinite product
  spaces `Measure.infinitePi`, plus compiling non-degenerate counterexamples satisfying all
  standing hypotheses (including $\lambda \neq 0$) for the three typographical index
  discrepancies.

## Formalization notes

1. Line 396 of `TK_Kim_136.tex` (second display of Theorem 3.2) prints $S_{1,\lambda}^{Y_1}(x)$
   instead of $S_{n,\lambda}^{Y_1}(x)$; see `erratum_theorem_3_2_second_display_counterexample`
   (with $Y_1 = \mathrm{id}$ on $\mathrm{Ber}(1/2)$, $\lambda = 1$, $x = 2$, $n = 0$: $3/2 \neq 1$).
2. Line 467 of `TK_Kim_136.tex` (left-hand side of Theorem 3.6) prints
   $E[\beta_{n,\lambda}^{(m)}(x + Y^{(l)})]$ instead of $E[\beta_{k,\lambda}^{(m)}(x + Y^{(l)})]$;
   see `integral_degenerateBernoulliOrder_sum_uniform` and `erratum_theorem_3_6_lhs_counterexample`
   (with $Y_j \stackrel{\text{i.i.d.}}{\sim} U[0,1]$, $n = 1, m = 1, l = 1, \lambda = 1, x = 1$:
   $3/4 \neq 1$).
3. Line 530 of `TK_Kim_136.tex` (Theorem 3.10, and Eq. (44) on line 536) prints
   $\beta_{n,\lambda}^{(a)}(x)$ instead of $\beta_{k,\lambda}^{(a)}(x)$ inside the sum; see
   `sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder` and
   `erratum_theorem_3_10_counterexample` (with $n = 1, a = 1, b = 1, \lambda = 1, x = 0, y = 0$:
   $0 \neq 1/2$).
-/

namespace Papers.arxiv_2507_20167

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Bernoulli
open scoped PowerSeries Topology ENNReal NNReal

private lemma ratCast_mul_factorial_inv_id {n k : ℕ} (hkn : k ≤ n) :
    (n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹) * (((n - k).factorial : ℝ)⁻¹) =
      (n.choose k : ℝ) := by
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk0, hnk0]; linarith

private lemma integrable_sum_range_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ k < n, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf n (Nat.lt_succ_self n))

private lemma integral_sum_range_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ k < n, Integrable (f k) P) :
    (∫ ω, ∑ k ∈ Finset.range n, f k ω ∂P) = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range_id fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
      (hf n (Nat.lt_succ_self n)), ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)]

/-! ### Partial sums of i.i.d. random variables $Y^{(m)}$ -/

/-- Partial sum $Y^{(m)} = \sum_{j=0}^{m-1} Y_j$ of a sequence of real random variables, with
$Y^{(0)} = 0$ (Section 3, line 356). -/
noncomputable def rvPartialSum {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.range m, Y j

@[simp, grind =]
theorem rvPartialSum_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) :
    rvPartialSum Y 0 = 0 := by
  simp [rvPartialSum]

@[simp]
theorem rvPartialSum_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) :
    rvPartialSum Y (m + 1) = rvPartialSum Y m + Y m := by
  simp [rvPartialSum, Finset.sum_range_succ]

theorem aemeasurable_rvPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ j : ℕ, AEMeasurable (Y j) P) (m : ℕ) :
    AEMeasurable (rvPartialSum Y m) P := by
  induction m with
  | zero => rw [rvPartialSum_zero]; exact aemeasurable_const
  | succ m ih => rw [rvPartialSum_succ]; exact ih.add (hY m)

/-- For an i.i.d. sequence `(Y j)` whose marginal MGF exists near `0`, `Y^{(m)}` has finite MGF
near `0` and
`degExpMomentSeries (rvPartialSum Y m) P lam = (degExpMomentSeries (Y 0) P lam) ^ m`. -/
theorem degExpMomentSeries_rvPartialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmgf0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y 0) P))
    (lam : ℝ) (m : ℕ) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (rvPartialSum Y m) P) ∧
      degExpMomentSeries (rvPartialSum Y m) P lam =
        (degExpMomentSeries (Y 0) P lam) ^ m := by
  induction m with
  | zero =>
    have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (rvPartialSum Y 0) P) := by
      rw [rvPartialSum_zero, zero_mem_interior_integrableExpSet_iff]
      exact ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
    exact ⟨h0, by simp⟩
  | succ m ih =>
    have hind_m : ProbabilityTheory.IndepFun (rvPartialSum Y m) (Y m) P := by
      simpa [rvPartialSum] using
        hind.indepFun_finsetSum_of_notMem₀ hY (Finset.notMem_range_self (n := m))
    have hmgf_m : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y m) P) := by
      obtain ⟨r, hr, hsub⟩ := (zero_mem_interior_integrableExpSet_iff (Y 0) P).mp hmgf0
      rw [zero_mem_interior_integrableExpSet_iff]
      refine ⟨r, hr, fun t ht ↦ ?_⟩
      exact ((hident m).comp (measurable_const_mul t).exp).integrable_iff.mpr (hsub t ht)
    have hstep := degExpMomentSeries_add_of_indepFun
      (aemeasurable_rvPartialSum hY m) (hY m) hind_m ih.1 hmgf_m lam
    have hm_eq : degExpMomentSeries (Y m) P lam = degExpMomentSeries (Y 0) P lam := by
      obtain ⟨_, htsm⟩ := analyticAt_integral_degenerateExp_zero (hY m) hmgf_m lam
      obtain ⟨_, hts0⟩ := analyticAt_integral_degenerateExp_zero (hY 0) hmgf0 lam
      have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + lam * t := by
        have hc : Continuous (fun t : ℝ ↦ 1 + lam * t) := by fun_prop
        exact (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
          (by simpa using hc.tendsto 0) zero_lt_one
      have hev_eq : (fun t ↦ ∫ ω, Real.degenerateExp lam (Y m ω) t ∂P) =ᶠ[𝓝 0]
          (fun t ↦ ∫ ω, Real.degenerateExp lam (Y 0 ω) t ∂P) := by
        filter_upwards [hev_pos] with t hpos
        simp_rw [degenerateExp_eq_exp_degenerateLog_mul _ _ hpos]
        exact ProbabilityTheory.mgf_congr_of_identDistrib (Y m) (Y 0) (hident m)
          (degenerateLog lam t)
      rw [← htsm, ← hts0, TauCeti.taylorSeries_congr hev_eq]
    rw [rvPartialSum_succ]
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, ih.2, hm_eq, pow_succ]

/-- **Eq. (36)**: For an i.i.d. sequence `(Y j)` whose marginal MGF exists near `0`,
and integers $m \ge l \ge 0$ (`l ≤ m`),
$E[S_{n,\lambda}^{Y^{(m)}}(x + Y^{(l)})] = S_{n,\lambda}^{Y^{(m - l)}}(x)$. -/
theorem integral_degenerateShefferRV_sum_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmgf0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y 0) P))
    (lam x : ℝ) {l m : ℕ} (hlm : l ≤ m) (n : ℕ) :
    (∫ ω, degenerateShefferRV (rvPartialSum Y m) P lam (x + rvPartialSum Y l ω) n ∂P) =
      degenerateShefferRV (rvPartialSum Y (m - l)) P lam x n := by
  have hm_ser := degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam m
  have hl_ser := degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam l
  have hml_ser := degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam (m - l)
  have hser_split : ∀ z : ℝ,
      degenerateShefferRVSeries (rvPartialSum Y m) P lam z =
        degenerateShefferRVSeries (rvPartialSum Y (m - l)) P lam 0 *
          degenerateShefferRVSeries (rvPartialSum Y l) P lam z := by
    intro z
    have hm_pow : degExpMomentSeries (rvPartialSum Y m) P lam =
        degExpMomentSeries (rvPartialSum Y (m - l)) P lam *
          degExpMomentSeries (rvPartialSum Y l) P lam := by
      rw [hm_ser.2, hml_ser.2, hl_ser.2, ← pow_add, Nat.sub_add_cancel hlm]
    have hu_ml : IsUnit (degExpMomentSeries (rvPartialSum Y (m - l)) P lam) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have hu_l : IsUnit (degExpMomentSeries (rvPartialSum Y l) P lam) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have hinv :
        PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y m) P lam) 1 =
          PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y (m - l)) P lam) 1 *
            PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y l) P lam) 1 := by
      apply hu_ml.mul_right_injective
      apply hu_l.mul_right_injective
      dsimp only
      calc
        degExpMomentSeries (rvPartialSum Y l) P lam *
            (degExpMomentSeries (rvPartialSum Y (m - l)) P lam *
              PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y m) P lam) 1)
            = degExpMomentSeries (rvPartialSum Y m) P lam *
                PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y m) P lam) 1 := by
              rw [hm_pow]; ring
        _ = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
        _ = (degExpMomentSeries (rvPartialSum Y (m - l)) P lam *
                PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y (m - l)) P lam) 1) *
              (degExpMomentSeries (rvPartialSum Y l) P lam *
                PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y l) P lam) 1) := by
              rw [PowerSeries.mul_invOfUnit _ 1 (by simp),
                PowerSeries.mul_invOfUnit _ 1 (by simp), one_mul]
        _ = degExpMomentSeries (rvPartialSum Y l) P lam *
              (degExpMomentSeries (rvPartialSum Y (m - l)) P lam *
                (PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y (m - l)) P lam) 1 *
                  PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y l) P lam) 1)) := by
              ring
    rw [degenerateShefferRVSeries_def, degenerateShefferRVSeries_def,
      degenerateShefferRVSeries_def, hinv, PowerSeries.degExp_zero_right, mul_one]
    ring
  have hpoint :
      (fun ω ↦ degenerateShefferRV (rvPartialSum Y m) P lam (x + rvPartialSum Y l ω) n) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * degenerateShefferRV (rvPartialSum Y (m - l)) P lam 0 k) *
            degenerateShefferRV (rvPartialSum Y l) P lam (x + rvPartialSum Y l ω) (n - k) := by
    ext ω
    rw [degenerateShefferRV_def, hser_split, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_degenerateShefferRVSeries, coeff_degenerateShefferRVSeries]
    have hch := ratCast_mul_factorial_inv_id hkn
    calc
      (n.factorial : ℝ) *
          (((k.factorial : ℝ)⁻¹ * degenerateShefferRV (rvPartialSum Y (m - l)) P lam 0 k) *
            (((n - k).factorial : ℝ)⁻¹ *
              degenerateShefferRV (rvPartialSum Y l) P lam (x + rvPartialSum Y l ω) (n - k)))
          = ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
              degenerateShefferRV (rvPartialSum Y (m - l)) P lam 0 k *
              degenerateShefferRV (rvPartialSum Y l) P lam (x + rvPartialSum Y l ω) (n - k) := by
            ring
      _ = ((n.choose k : ℝ) * degenerateShefferRV (rvPartialSum Y (m - l)) P lam 0 k) *
            degenerateShefferRV (rvPartialSum Y l) P lam (x + rvPartialSum Y l ω) (n - k) := by
          rw [hch]
  rw [hpoint, integral_sum_range_id fun k _ ↦
    (integrable_degenerateShefferRV_add (aemeasurable_rvPartialSum hY l) hl_ser.1 lam x
      (n - k)).const_mul _]
  simp_rw [integral_const_mul,
    integral_degenerateShefferRV_add (aemeasurable_rvPartialSum hY l) hl_ser.1 lam x]
  exact (degenerateShefferRV_eq_sum_choose (aemeasurable_rvPartialSum hY (m - l))
    hml_ser.1 lam x n).symm

private lemma degExpMomentSeries_sum_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmgf0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y 0) P))
    (lam : ℝ) (l k : ℕ) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
        (∑ j ∈ Finset.Ico l (l + k), Y j) P) ∧
      degExpMomentSeries (∑ j ∈ Finset.Ico l (l + k), Y j) P lam =
        (degExpMomentSeries (Y 0) P lam) ^ k := by
  induction k with
  | zero =>
    have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
        (∑ j ∈ Finset.Ico l (l + 0), Y j) P) := by
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
      rw [zero_mem_interior_integrableExpSet_iff]
      exact ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
    refine ⟨h0, ?_⟩
    simp
  | succ k ih =>
    have hle : l ≤ l + k := Nat.le_add_right l k
    have hsum_eq : (∑ j ∈ Finset.Ico l (l + (k + 1)), Y j) =
        (∑ j ∈ Finset.Ico l (l + k), Y j) + Y (l + k) := by
      rw [← add_assoc, Finset.sum_Ico_succ_top hle]
    have haemeas_ico : AEMeasurable (∑ j ∈ Finset.Ico l (l + k), Y j) P :=
      Finset.aemeasurable_sum _ fun j _ ↦ hY j
    have hnotmem : l + k ∉ Finset.Ico l (l + k) := by simp
    have hind_step :
        ProbabilityTheory.IndepFun (∑ j ∈ Finset.Ico l (l + k), Y j) (Y (l + k)) P :=
      hind.indepFun_finsetSum_of_notMem₀ hY hnotmem
    have hmgf_lk : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y (l + k)) P) := by
      obtain ⟨r, hr, hsub⟩ := (zero_mem_interior_integrableExpSet_iff (Y 0) P).mp hmgf0
      rw [zero_mem_interior_integrableExpSet_iff]
      refine ⟨r, hr, fun t ht ↦ ?_⟩
      exact ((hident (l + k)).comp (measurable_const_mul t).exp).integrable_iff.mpr (hsub t ht)
    have hstep := degExpMomentSeries_add_of_indepFun
      haemeas_ico (hY (l + k)) hind_step ih.1 hmgf_lk lam
    have hlk_eq : degExpMomentSeries (Y (l + k)) P lam =
        degExpMomentSeries (Y 0) P lam := by
      obtain ⟨_, htslk⟩ := analyticAt_integral_degenerateExp_zero (hY (l + k)) hmgf_lk lam
      obtain ⟨_, hts0⟩ := analyticAt_integral_degenerateExp_zero (hY 0) hmgf0 lam
      have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + lam * t := by
        have hc : Continuous (fun t : ℝ ↦ 1 + lam * t) := by fun_prop
        exact (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
          (by simpa using hc.tendsto 0) zero_lt_one
      have hev_eq : (fun t ↦ ∫ ω, Real.degenerateExp lam (Y (l + k) ω) t ∂P) =ᶠ[𝓝 0]
          (fun t ↦ ∫ ω, Real.degenerateExp lam (Y 0 ω) t ∂P) := by
        filter_upwards [hev_pos] with t hpos
        simp_rw [degenerateExp_eq_exp_degenerateLog_mul _ _ hpos]
        exact ProbabilityTheory.mgf_congr_of_identDistrib (Y (l + k)) (Y 0) (hident (l + k))
          (degenerateLog lam t)
      rw [← htslk, ← hts0, TauCeti.taylorSeries_congr hev_eq]
    rw [hsum_eq]
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, ih.2, hlk_eq, pow_succ]

/-- **Eq. (36) (difference form)**: For an i.i.d. sequence `(Y j)` whose marginal MGF
exists near `0`, and integers $m \ge l \ge 0$ (`l ≤ m`),
$E[S_{n,\lambda}^{Y^{(m)}}(x + Y^{(l)})] = S_{n,\lambda}^{Y^{(m)} - Y^{(l)}}(x)$. -/
theorem integral_degenerateShefferRV_sum_add_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmgf0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y 0) P))
    (lam x : ℝ) {l m : ℕ} (hlm : l ≤ m) (n : ℕ) :
    (∫ ω, degenerateShefferRV (rvPartialSum Y m) P lam (x + rvPartialSum Y l ω) n ∂P) =
      degenerateShefferRV (rvPartialSum Y m - rvPartialSum Y l) P lam x n := by
  have hsub_eq : rvPartialSum Y m - rvPartialSum Y l = ∑ j ∈ Finset.Ico l m, Y j := by
    have hadd : rvPartialSum Y l + ∑ j ∈ Finset.Ico l m, Y j = rvPartialSum Y m :=
      Finset.sum_range_add_sum_Ico Y hlm
    exact (eq_sub_of_add_eq' hadd).symm
  have hm_eq : Finset.Ico l m = Finset.Ico l (l + (m - l)) := by
    rw [Nat.add_sub_cancel' hlm]
  have hser_sub :
      degExpMomentSeries (rvPartialSum Y m - rvPartialSum Y l) P lam =
        degExpMomentSeries (rvPartialSum Y (m - l)) P lam := by
    rw [hsub_eq, hm_eq,
      (degExpMomentSeries_sum_Ico hY hind hident hmgf0 lam l (m - l)).2,
      (degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam (m - l)).2]
  rw [integral_degenerateShefferRV_sum_add hY hind hident hmgf0 lam x hlm n,
    degenerateShefferRV_eq_of_degExpMomentSeries_eq hser_sub x n]

/-! ### Theorems 3.5, 3.6, and 3.7 for i.i.d. uniform and symmetric Bernoulli sums -/

private lemma coeff_daehee_pow (lam : ℝ) (m j : ℕ) :
    PowerSeries.coeff j ((PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m) =
      (((j + m).choose m : ℝ)⁻¹) * (j.factorial : ℝ)⁻¹ * lam ^ j *
        (Nat.signedStirlingFirst (j + m) m : ℝ) := by
  by_cases hlam : lam = 0
  · subst hlam
    have hresc0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.daehee ℝ) = 1 := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp
    cases j with
    | zero =>
      simp [Nat.signedStirlingFirst_self]
    | succ j =>
      simp [PowerSeries.coeff_one]
  · have hm_eq :
        PowerSeries.C (lam ^ m) * PowerSeries.X ^ m *
            (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m =
          PowerSeries.rescale lam (PowerSeries.log ℝ ^ m) := by
      calc
        PowerSeries.C (lam ^ m) * PowerSeries.X ^ m *
            (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m
            = (PowerSeries.C lam *
                (PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee ℝ))) ^ m := by
              rw [map_pow]; ring
        _ = (PowerSeries.rescale lam (PowerSeries.log ℝ)) ^ m := by
              rw [← PowerSeries.degLog_def, PowerSeries.C_mul_degLog]
        _ = PowerSeries.rescale lam (PowerSeries.log ℝ ^ m) := by rw [map_pow]
    have hc := congr_arg (PowerSeries.coeff (j + m)) hm_eq
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_rescale, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow,
      smul_eq_mul, eq_ratCast, pow_add] at hc
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hc
    have hlam_m : lam ^ m ≠ 0 := pow_ne_zero m hlam
    have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hj_fac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hjm_fac : ((j + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m))
    have hch : (((j + m).choose m : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ)) =
        ((j + m).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat
    have hch0 : ((j + m).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m j)).ne'
    apply mul_left_cancel₀ hlam_m
    rw [hc]
    field_simp [hch0, hm_fac, hj_fac, hjm_fac]
    rw [← hch]
    ring

private lemma degenerateBernoulliOrderNumSeries_nat (lam : ℝ) (m : ℕ) :
    degenerateBernoulliOrderNumSeries lam (m : ℝ) =
      (PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add_one, degenerateBernoulliOrderNumSeries_add, ih,
      degenerateBernoulliOrderNumSeries_one, PowerSeries.degenerateBernoulliNumberSeries_def,
      pow_succ]

/-- **Theorem 3.5 (Eq. (34))**: For an i.i.d. sequence `(Y j)` with
$Y_0 \sim U[0,1]$ and integers $m, n \ge 0$,
$S_{n,\lambda}^{Y^{(m)}}(x) = \sum_{k=0}^n \frac{\binom{n}{k}}{\binom{n - k + m}{m}}
\lambda^{n - k} S_1(n - k + m, m) \beta_{k,\lambda}^{(m)}(x)$. -/
theorem degenerateShefferRV_sum_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hu : MeasureTheory.pdf.IsUniform (Y 0) (Set.Icc (0 : ℝ) 1) P volume)
    (lam x : ℝ) (m n : ℕ) :
    degenerateShefferRV (rvPartialSum Y m) P lam x n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((n - k + m).choose m : ℝ))) *
          lam ^ (n - k) * (Nat.signedStirlingFirst (n - k + m) m : ℝ) *
          degenerateBernoulliOrder lam (m : ℝ) x k := by
  have hc_daehee :
      PowerSeries.constantCoeff (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp
  have hmgf0 := zero_mem_interior_integrableExpSet_of_isUniform_Icc hu
  have hm_ser := (degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam m).2
  have h0_ser := degExpMomentSeries_uniform hu lam
  have hinv_m :
      PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y m) P lam) 1 =
        (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m *
          (PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1) ^ m := by
    have hu_m : IsUnit (degExpMomentSeries (rvPartialSum Y m) P lam) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    apply hu_m.mul_right_injective
    dsimp only
    rw [PowerSeries.mul_invOfUnit _ 1 (by simp)]
    symm
    rw [hm_ser, h0_ser, mul_pow]
    calc
      ((PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1) ^ m *
          (PowerSeries.degExpShift lam) ^ m) *
          ((PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m *
            (PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1) ^ m)
          = (PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 *
              PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m *
              (PowerSeries.degExpShift lam *
                PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1) ^ m := by
            rw [mul_pow, mul_pow]; ring
      _ = 1 := by
            rw [PowerSeries.invOfUnit_mul _ 1 hc_daehee,
              PowerSeries.mul_invOfUnit _ 1 (by simp)]
            simp
  have hsheffer_ser :
      degenerateShefferRVSeries (rvPartialSum Y m) P lam x =
        degenerateBernoulliOrderSeries lam (m : ℝ) x *
          (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) ^ m := by
    rw [degenerateShefferRVSeries_def, hinv_m, degenerateBernoulliOrderSeries_def,
      degenerateBernoulliOrderNumSeries_nat]
    ring
  rw [degenerateShefferRV_def, hsheffer_ser, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateBernoulliOrderSeries, coeff_daehee_pow, eq_ratCast]
  push_cast
  have hch := ratCast_mul_factorial_inv_id hkn
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_fac : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch_m : (((n - k + m).choose m : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m (n - k))).ne'
  have h1 :
      (n.factorial : ℝ) *
          (((k.factorial : ℝ)⁻¹ * degenerateBernoulliOrder lam (m : ℝ) x k) *
            ((((n - k + m).choose m : ℝ)⁻¹) * ((n - k).factorial : ℝ)⁻¹ * lam ^ (n - k) *
              (Nat.signedStirlingFirst (n - k + m) m : ℝ))) =
        ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
          ((((n - k + m).choose m : ℝ)⁻¹) * lam ^ (n - k) *
            (Nat.signedStirlingFirst (n - k + m) m : ℝ) *
            degenerateBernoulliOrder lam (m : ℝ) x k) := by
    field_simp [hk_fac, hnk_fac]
  rw [h1, hch]
  field_simp [hch_m]

/-- **Theorem 3.6 (repaired)**: For an i.i.d. sequence `(Y j)` with $Y_0 \sim U[0,1]$ and
integers $m \ge l \ge 0$, $n \ge 0$,
$\sum_{k=0}^n \frac{\binom{n}{k}}{\binom{n - k + m}{m}} \lambda^{n - k} S_1(n - k + m, m)
E[\beta_{k,\lambda}^{(m)}(x + Y^{(l)})] =
\sum_{k=0}^n \frac{\binom{n}{k}}{\binom{n - k + m - l}{m - l}} \lambda^{n - k}
S_1(n - k + m - l, m - l) \beta_{k,\lambda}^{(m - l)}(x)$. -/
theorem integral_degenerateBernoulliOrder_sum_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hu : MeasureTheory.pdf.IsUniform (Y 0) (Set.Icc (0 : ℝ) 1) P volume)
    (lam x : ℝ) {l m : ℕ} (hlm : l ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((n - k + m).choose m : ℝ))) *
          lam ^ (n - k) * (Nat.signedStirlingFirst (n - k + m) m : ℝ) *
          (∫ ω, degenerateBernoulliOrder lam (m : ℝ) (x + rvPartialSum Y l ω) k ∂P) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((n - k + (m - l)).choose (m - l) : ℝ))) *
          lam ^ (n - k) * (Nat.signedStirlingFirst (n - k + (m - l)) (m - l) : ℝ) *
          degenerateBernoulliOrder lam ((m - l : ℕ) : ℝ) x k := by
  have hmgf0 := zero_mem_interior_integrableExpSet_of_isUniform_Icc hu
  have hl_ser := degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam l
  have hint_b : ∀ k : ℕ,
      Integrable (fun ω ↦ degenerateBernoulliOrder lam (m : ℝ) (x + rvPartialSum Y l ω) k) P := by
    intro k
    have heq :
        (fun ω ↦ degenerateBernoulliOrder lam (m : ℝ) (x + rvPartialSum Y l ω) k) =
          fun ω ↦ ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * degenerateBernoulliOrder lam (m : ℝ) x j) *
              degenerateDescFactorial lam (rvPartialSum Y l ω) (k - j) := by
      ext ω; exact degenerateBernoulliOrder_add lam (m : ℝ) x (rvPartialSum Y l ω) k
    rw [heq]
    refine integrable_sum_range_id fun j _ ↦ ?_
    exact (integrable_degenerateDescFactorial_of_zero_mem_interior
      (aemeasurable_rvPartialSum hY l) hl_ser.1 lam (k - j)).const_mul _
  have h35 := integral_degenerateShefferRV_sum_add hY hind hident hmgf0 lam x hlm n
  rw [degenerateShefferRV_sum_uniform hY hind hident hu lam x (m - l) n] at h35
  have hlhs_int :
      (∫ ω, degenerateShefferRV (rvPartialSum Y m) P lam (x + rvPartialSum Y l ω) n ∂P) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / (((n - k + m).choose m : ℝ))) *
            lam ^ (n - k) * (Nat.signedStirlingFirst (n - k + m) m : ℝ) *
            (∫ ω, degenerateBernoulliOrder lam (m : ℝ) (x + rvPartialSum Y l ω) k ∂P) := by
    simp_rw [degenerateShefferRV_sum_uniform hY hind hident hu lam _ m n]
    rw [integral_sum_range_id fun k _ ↦ (hint_b k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
  rw [← hlhs_int, h35]

private lemma degenerateEulerOrderNumSeries_nat (lam : ℝ) (m : ℕ) :
    degenerateEulerOrderNumSeries lam (m : ℝ) =
      (PowerSeries.invOfUnit (degExpHalfShift lam) 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add_one, degenerateEulerOrderNumSeries_add, ih,
      degenerateEulerOrderNumSeries_one, degenerateEulerNumberSeries_def, pow_succ]

/-- **Eq. (38)**: For an i.i.d. sequence `(Y j)` with $Y_0 \sim \mathrm{Ber}(1/2)$ and
integers $m, n \ge 0$, $S_{n,\lambda}^{Y^{(m)}}(x) = \mathcal{E}_{n,\lambda}^{(m)}(x)$. -/
theorem degenerateShefferRV_sum_bernoulliHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hber : ProbabilityTheory.HasLaw (Y 0) bernoulliHalfMeasure P)
    (lam x : ℝ) (m n : ℕ) :
    degenerateShefferRV (rvPartialSum Y m) P lam x n =
      degenerateEulerOrder lam (m : ℝ) x n := by
  have hmgf0 := zero_mem_interior_integrableExpSet_of_hasLaw_bernoulliHalf hber
  have hm_ser := (degExpMomentSeries_rvPartialSum hY hind hident hmgf0 lam m).2
  have h0_ser := degExpMomentSeries_bernoulliHalf hber lam
  have hinv_m :
      PowerSeries.invOfUnit (degExpMomentSeries (rvPartialSum Y m) P lam) 1 =
        (PowerSeries.invOfUnit (degExpHalfShift lam) 1) ^ m := by
    have hu_m : IsUnit (degExpMomentSeries (rvPartialSum Y m) P lam) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    apply hu_m.mul_right_injective
    dsimp only
    rw [PowerSeries.mul_invOfUnit _ 1 (by simp), hm_ser, h0_ser, ← mul_pow,
      PowerSeries.mul_invOfUnit _ 1 (by simp), one_pow]
  rw [degenerateShefferRV_def, degenerateShefferRVSeries_def, hinv_m,
    ← degenerateEulerOrderNumSeries_nat, ← degenerateEulerOrderSeries_def,
    degenerateEulerOrder_def, eq_ratCast]
  push_cast
  rfl

/-- **Theorem 3.7**: For an i.i.d. sequence `(Y j)` with $Y_0 \sim \mathrm{Ber}(1/2)$ and
integers $m \ge l \ge 0$, $n \ge 0$,
$E[S_{n,\lambda}^{Y^{(m)}}(x + Y^{(l)})] = \mathcal{E}_{n,\lambda}^{(m - l)}(x)$. -/
theorem integral_degenerateShefferRV_sum_bernoulliHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j : ℕ, AEMeasurable (Y j) P)
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hber : ProbabilityTheory.HasLaw (Y 0) bernoulliHalfMeasure P)
    (lam x : ℝ) {l m : ℕ} (hlm : l ≤ m) (n : ℕ) :
    (∫ ω, degenerateShefferRV (rvPartialSum Y m) P lam (x + rvPartialSum Y l ω) n ∂P) =
      degenerateEulerOrder lam ((m - l : ℕ) : ℝ) x n := by
  have hmgf0 := zero_mem_interior_integrableExpSet_of_hasLaw_bernoulliHalf hber
  rw [integral_degenerateShefferRV_sum_add hY hind hident hmgf0 lam x hlm n,
    degenerateShefferRV_sum_bernoulliHalf hY hind hident hber lam x (m - l) n]

/-! ### Theorems 3.8, 3.9, 3.10, and 3.11 -/

/-- **Eqs. (39)–(40)**: For $Y \sim \mathrm{Ber}(1/2)$, $a, b, x \in \mathbb{R}$,
and $n \ge 0$,
$E[T_{n,\lambda}^{(a,b)}(x + Y)] = T_{n,\lambda}^{(a, b - 1)}(x)$ and
$E[T_{n,\lambda}^{(a,b)}(x + Y)] = \frac{1}{2}(T_{n,\lambda}^{(a,b)}(x + 1) +
T_{n,\lambda}^{(a,b)}(x))$. -/
theorem integral_degenerateShefferType_add_bernoulliHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hber : ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P)
    (lam a b x : ℝ) (n : ℕ) :
    (∫ ω, degenerateShefferType lam a b (x + Y ω) n ∂P) =
        degenerateShefferType lam a (b - 1) x n ∧
      (∫ ω, degenerateShefferType lam a b (x + Y ω) n ∂P) =
        (1 / 2 : ℝ) *
          (degenerateShefferType lam a b (x + 1) n + degenerateShefferType lam a b x n) := by
  have hint_map :
      Integrable (fun z : ℝ ↦ degenerateShefferType lam a b (x + z) n) (P.map Y) := by
    rw [hber.map_eq]
    exact integrable_bernoulliHalfMeasure _
  have hsecond :
      (∫ ω, degenerateShefferType lam a b (x + Y ω) n ∂P) =
        (1 / 2 : ℝ) *
          (degenerateShefferType lam a b (x + 1) n + degenerateShefferType lam a b x n) := by
    rw [← integral_map hber.aemeasurable hint_map.aestronglyMeasurable, hber.map_eq,
      integral_bernoulliHalfMeasure]
    simp only [smul_eq_mul, add_zero]
    ring
  have hfirst :
      (∫ ω, degenerateShefferType lam a b (x + Y ω) n ∂P) =
        degenerateShefferType lam a (b - 1) x n := by
    rw [hsecond, degenerateShefferType_add_one_add]
    ring
  exact ⟨hfirst, hsecond⟩

/-- **Theorem 3.8 (Eq. (41))**: For $a, b, x \in \mathbb{R}$ and $n \ge 0$,
$T_{n,\lambda}^{(a, b - 1)}(x) = \frac{1}{2}(T_{n,\lambda}^{(a,b)}(x + 1) +
T_{n,\lambda}^{(a,b)}(x))$. -/
theorem degenerateShefferType_sub_one_right (lam a b x : ℝ) (n : ℕ) :
    degenerateShefferType lam a (b - 1) x n =
      (1 / 2 : ℝ) *
        (degenerateShefferType lam a b (x + 1) n + degenerateShefferType lam a b x n) := by
  have hber : ProbabilityTheory.HasLaw (id : ℝ → ℝ) bernoulliHalfMeasure
      bernoulliHalfMeasure := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := integral_degenerateShefferType_add_bernoulliHalf hber lam a b x n
  exact h.1.symm.trans h.2

/-- **Theorem 3.9 (Eq. (42))**: For $a, b, x \in \mathbb{R}$ and $n \ge 0$,
$T_{n,\lambda}^{(a,b)}(x) = T_{n,\lambda}^{(a, b - 1)}(x) - \frac{n}{2}
T_{n - 1,\lambda}^{(a - 1, b)}(x)$ (with the second term vanishing at $n = 0$). -/
theorem degenerateShefferType_eq_sub_one_right_sub (lam a b x : ℝ) (n : ℕ) :
    degenerateShefferType lam a b x n =
      degenerateShefferType lam a (b - 1) x n -
        ((n : ℝ) / 2) * degenerateShefferType lam (a - 1) b x (n - 1) := by
  have h28 := degenerateShefferType_add_one_sub lam a b x n
  have h38 := degenerateShefferType_sub_one_right lam a b x n
  linarith

private lemma succ_mul_choose_eq_real (m j : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
      ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
  by_cases hjm : j ≤ m
  · have hnat : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hjm
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hjm)
      rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ m, Nat.factorial_succ j] at h2
      have hpos : 0 < j.factorial * (m - j).factorial :=
        Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (m - j))
      nlinarith
    exact_mod_cast hnat
  · have hlt : m < j := Nat.lt_of_not_ge hjm
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
    simp

/-- **Theorem 3.10 (Eq. (43), repaired)**: For $a, b, x, y \in \mathbb{R}$ and $n \ge 0$,
$\sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda}^{(a)}(x) \mathcal{E}_{n - k,\lambda}^{(b - 1)}(y) =
\sum_{k=0}^n \binom{n}{k} \left[\beta_{k,\lambda}^{(a)}(x) + \frac{k}{2}
\beta_{k - 1,\lambda}^{(a - 1)}(x)\right] \mathcal{E}_{n - k,\lambda}^{(b)}(y)$. -/
theorem sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder
    (lam a b x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulliOrder lam a x k *
          degenerateEulerOrder lam (b - 1) y (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (degenerateBernoulliOrder lam a x k +
            ((k : ℝ) / 2) * degenerateBernoulliOrder lam (a - 1) x (k - 1)) *
          degenerateEulerOrder lam b y (n - k) := by
  have h39 := degenerateShefferType_eq_sub_one_right_sub lam a b (x + y) n
  have h_ab : degenerateShefferType lam a b (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulliOrder lam a x k *
          degenerateEulerOrder lam b y (n - k) :=
    degenerateShefferType_add lam a b x y n
  have h_ab1 : degenerateShefferType lam a (b - 1) (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulliOrder lam a x k *
          degenerateEulerOrder lam (b - 1) y (n - k) :=
    degenerateShefferType_add lam a (b - 1) x y n
  have h_shift :
      ((n : ℝ) / 2) * degenerateShefferType lam (a - 1) b (x + y) (n - 1) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (((k : ℝ) / 2) * degenerateBernoulliOrder lam (a - 1) x (k - 1)) *
            degenerateEulerOrder lam b y (n - k) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, degenerateShefferType_add lam (a - 1) b x y m,
        Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero, Finset.mul_sum,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch := succ_mul_choose_eq_real m j
      calc
        (((m + 1 : ℕ) : ℝ) / 2) *
            ((m.choose j : ℝ) * degenerateBernoulliOrder lam (a - 1) x j *
              degenerateEulerOrder lam b y (m - j))
            = ((((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ)) / 2) *
                degenerateBernoulliOrder lam (a - 1) x j *
                degenerateEulerOrder lam b y (m - j) := by ring
        _ = ((m + 1).choose (j + 1) : ℝ) *
              ((((j + 1 : ℕ) : ℝ) / 2) * degenerateBernoulliOrder lam (a - 1) x j) *
              degenerateEulerOrder lam b y (m - j) := by rw [hch]; ring
  rw [h_ab, h_ab1, h_shift] at h39
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (degenerateBernoulliOrder lam a x k +
              ((k : ℝ) / 2) * degenerateBernoulliOrder lam (a - 1) x (k - 1)) *
            degenerateEulerOrder lam b y (n - k) =
        (∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * degenerateBernoulliOrder lam a x k *
              degenerateEulerOrder lam b y (n - k)) +
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (((k : ℝ) / 2) * degenerateBernoulliOrder lam (a - 1) x (k - 1)) *
              degenerateEulerOrder lam b y (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  linarith

/-- **Theorem 3.11 (first display, Eq. (45))**: For $a, x, y \in \mathbb{R}$ and $n \ge 0$,
$\beta_{n,\lambda}^{(a)}(x + y) = \sum_{k=0}^n \binom{n}{k} \left[\beta_{k,\lambda}^{(a)}(x) +
\frac{k}{2} \beta_{k - 1,\lambda}^{(a - 1)}(x)\right] \mathcal{E}_{n - k,\lambda}(y)$. -/
theorem degenerateBernoulliOrder_add_eq_sum_degenerateEuler
    (lam a x y : ℝ) (n : ℕ) :
    degenerateBernoulliOrder lam a (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (degenerateBernoulliOrder lam a x k +
            ((k : ℝ) / 2) * degenerateBernoulliOrder lam (a - 1) x (k - 1)) *
          degenerateEuler lam y (n - k) := by
  have h310 := sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder lam a 1 x y n
  rw [sub_self] at h310
  simp_rw [degenerateEulerOrder_zero_order, degenerateEulerOrder_one_order] at h310
  rw [← degenerateBernoulliOrder_add lam a x y n] at h310
  exact h310

/-- **Theorem 3.11 (second display, Eq. (50))**: For $b, x, y \in \mathbb{R}$ and $n \ge 0$,
$\mathcal{E}_{n,\lambda}^{(b)}(x + y) = \sum_{k=0}^n \binom{n}{k} \frac{2}{k + 1}
\beta_{n - k,\lambda}(x) \left(\mathcal{E}_{k + 1,\lambda}^{(b - 1)}(y) -
\mathcal{E}_{k + 1,\lambda}^{(b)}(y)\right)$. -/
theorem degenerateEulerOrder_add_eq_sum_degenerateBernoulli
    (lam b x y : ℝ) (n : ℕ) :
    degenerateEulerOrder lam b (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (2 / ((k + 1 : ℕ) : ℝ)) *
          degenerateBernoulli lam x (n - k) *
          (degenerateEulerOrder lam (b - 1) y (k + 1) -
            degenerateEulerOrder lam b y (k + 1)) := by
  have h310 := sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder lam 1 b x y (n + 1)
  rw [sub_self] at h310
  simp_rw [degenerateBernoulliOrder_one_order, degenerateBernoulliOrder_zero_order] at h310
  have hsplit :
      ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) *
            (degenerateBernoulli lam x k +
              ((k : ℝ) / 2) * degenerateDescFactorial lam x (k - 1)) *
            degenerateEulerOrder lam b y (n + 1 - k) =
        (∑ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : ℝ) * degenerateBernoulli lam x k *
              degenerateEulerOrder lam b y (n + 1 - k)) +
          ∑ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : ℝ) * (((k : ℝ) / 2) * degenerateDescFactorial lam x (k - 1)) *
              degenerateEulerOrder lam b y (n + 1 - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit] at h310
  have htail :
      ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (((k : ℝ) / 2) * degenerateDescFactorial lam x (k - 1)) *
            degenerateEulerOrder lam b y (n + 1 - k) =
        (((n + 1 : ℕ) : ℝ) / 2) * degenerateEulerOrder lam b (x + y) n := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [add_comm x y, degenerateEulerOrder_add lam b y x n, ← Finset.sum_range_reflect,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 1 - 1 - j = n - j := by omega
    have hsub2 : n - (n - j) = j := by omega
    rw [hsub1, hsub2]
    have hch : ((n + 1).choose (n - j + 1) : ℝ) * ((n - j + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
      have h1 := (succ_mul_choose_eq_real n (n - j)).symm
      rwa [Nat.choose_symm hjn] at h1
    calc
      ((n + 1).choose (n - j + 1) : ℝ) *
          ((((n - j + 1 : ℕ) : ℝ) / 2) * degenerateDescFactorial lam x (n - j)) *
          degenerateEulerOrder lam b y j
          = ((((n + 1).choose (n - j + 1) : ℝ) * ((n - j + 1 : ℕ) : ℝ)) / 2) *
              degenerateDescFactorial lam x (n - j) * degenerateEulerOrder lam b y j := by ring
      _ = (((n + 1 : ℕ) : ℝ) / 2) *
            ((n.choose j : ℝ) * degenerateEulerOrder lam b y j *
              degenerateDescFactorial lam x (n - j)) := by rw [hch]; ring
  rw [htail] at h310
  have h48 :
      (((n + 1 : ℕ) : ℝ) / 2) * degenerateEulerOrder lam b (x + y) n =
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * degenerateBernoulli lam x k *
            (degenerateEulerOrder lam (b - 1) y (n + 1 - k) -
              degenerateEulerOrder lam b y (n + 1 - k)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith
  rw [Finset.sum_range_succ] at h48
  have hzero_term :
      ((n + 1).choose (n + 1) : ℝ) * degenerateBernoulli lam x (n + 1) *
          (degenerateEulerOrder lam (b - 1) y (n + 1 - (n + 1)) -
            degenerateEulerOrder lam b y (n + 1 - (n + 1))) = 0 := by
    simp
  rw [hzero_term, add_zero, ← Finset.sum_range_reflect] at h48
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiv := congr_arg (fun z : ℝ ↦ (2 / ((n + 1 : ℕ) : ℝ)) * z) h48
  have hlhs : (2 / ((n + 1 : ℕ) : ℝ)) *
      ((((n + 1 : ℕ) : ℝ) / 2) * degenerateEulerOrder lam b (x + y) n) =
      degenerateEulerOrder lam b (x + y) n := by
    field_simp [hn1]
  rw [hlhs, Finset.mul_sum] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n + 1 - (n - k) = k + 1 := by omega
  rw [hsub1, hsub2]
  have hch : ((n + 1).choose (n - k) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    have hsymm : (n + 1).choose (n - k) = (n + 1).choose (k + 1) := by
      have heq : n + 1 - (n - k) = k + 1 := by omega
      rw [← Nat.choose_symm (by omega : n - k ≤ n + 1), heq]
    rw [hsymm]
    exact (succ_mul_choose_eq_real n k).symm
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    (2 / ((n + 1 : ℕ) : ℝ)) *
        (((n + 1).choose (n - k) : ℝ) * degenerateBernoulli lam x (n - k) *
          (degenerateEulerOrder lam (b - 1) y (k + 1) -
            degenerateEulerOrder lam b y (k + 1)))
        = (2 * (((n + 1).choose (n - k) : ℝ) * ((k + 1 : ℕ) : ℝ))) /
            (((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            degenerateBernoulli lam x (n - k) *
            (degenerateEulerOrder lam (b - 1) y (k + 1) -
              degenerateEulerOrder lam b y (k + 1)) := by
          field_simp [hn1, hk1]
    _ = (n.choose k : ℝ) * (2 / ((k + 1 : ℕ) : ℝ)) *
          degenerateBernoulli lam x (n - k) *
          (degenerateEulerOrder lam (b - 1) y (k + 1) -
            degenerateEulerOrder lam b y (k + 1)) := by
          rw [hch]; field_simp [hn1, hk1]

/-! ### Section 4 Conclusion: Volkenborn-integral specialization and $\lambda \to 0$ limit -/

/-- **Section 4 (Eq. (51))**: For $Y \sim U[0,1]$, $S_{n,\lambda}^Y(x)$ has exponential
generating function $\frac{\log(1 + \lambda t)}{\lambda (e_\lambda^1(t) - 1)} e_\lambda^x(t)$
(for $t \neq 0$ near $0$). -/
theorem eventually_hasSum_degenerateShefferRV_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume)
    (lam x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, t ≠ 0 → |t| < r →
      HasSum (fun n : ℕ ↦
        degenerateShefferRV Y P lam x n * t ^ n / (n.factorial : ℝ))
        ((degenerateLog lam t / (Real.degenerateExp lam 1 t - 1)) *
          Real.degenerateExp lam x t) := by
  have hvol0 : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp [Real.volume_Icc]
  have hvolTop : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure hvol0 hvolTop
  have hmgf := zero_mem_interior_integrableExpSet_of_isUniform_Icc hu
  obtain ⟨r1, hr1, hsum⟩ :=
    eventually_hasSum_degenerateShefferRV hu.aemeasurable hmgf lam x
  let r2 := min r1 ((|lam| + 1)⁻¹)
  have hr2 : 0 < r2 := lt_min hr1 (by positivity)
  refine ⟨r2, hr2, fun t ht0 ht ↦ ?_⟩
  have ht1 : |t| < r1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_lam : |t| < (|lam| + 1)⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
  have hpos : 0 < 1 + lam * t := by
    have hlt : |lam * t| < 1 := by
      have hp : 0 < |lam| + 1 := by positivity
      have hm : (|lam| + 1) * |t| < 1 := calc
        (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hp.ne'
      rw [abs_mul]; nlinarith [abs_nonneg t]
    linarith [(abs_lt.mp hlt).1]
  have hs := (hsum t ht1).2
  rw [integral_degenerateExp_uniform hu lam t hpos,
    intervalIntegral_degenerateExp_ne_zero ht0 hpos] at hs
  rwa [div_div_eq_mul_div, mul_comm (Real.degenerateExp lam x t), ← div_mul_eq_mul_div] at hs

private lemma tendsto_sum_range_id {α : Type*} {l : Filter α} (n : ℕ)
    {f : ℕ → α → ℝ} {c : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.range n, Filter.Tendsto (f k) l (𝓝 (c k))) :
    Filter.Tendsto (fun a ↦ ∑ k ∈ Finset.range n, f k a) l
      (𝓝 (∑ k ∈ Finset.range n, c k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).add
      (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- **Section 4 limit**: As $\lambda \to 0$, $S_{n,\lambda}^{U[0,1]}(x)$ tends to the classical
Bernoulli polynomial $\beta_{n,0}(x) = B_n(x)$. -/
theorem tendsto_degenerateShefferRV_uniform_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume)
    (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateShefferRV Y P lam x n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.bernoulli n))) := by
  have heq : (fun lam : ℝ ↦ degenerateShefferRV Y P lam x n) =
      fun lam : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulli lam x k *
          (((-lam) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ)) := by
    ext lam; exact degenerateShefferRV_uniform hu lam x n
  rw [heq]
  have hlim :
      Filter.Tendsto
        (fun lam : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * degenerateBernoulli lam x k *
            (((-lam) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ)))
        (𝓝 0)
        (𝓝 (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * degenerateBernoulli 0 x k *
            (((-(0 : ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ)))) := by
    refine tendsto_sum_range_id (n + 1) fun k _ ↦ ?_
    have hb : Filter.Tendsto (fun lam : ℝ ↦ degenerateBernoulli lam x k) (𝓝 0)
        (𝓝 (degenerateBernoulli 0 x k)) :=
      (Real.continuous_degenerateBernoulli x k).tendsto 0
    have hp : Filter.Tendsto
        (fun lam : ℝ ↦ ((-lam) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ))
        (𝓝 0)
        (𝓝 (((-(0 : ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ))) := by
      have hc : Continuous fun lam : ℝ ↦
          ((-lam) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ) :=
        (((continuous_neg.pow (n - k)).mul_const _).div_const _)
      exact hc.tendsto 0
    exact (tendsto_const_nhds.mul hb).mul hp
  have hval_zero :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulli 0 x k *
          (((-(0 : ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ))) =
        degenerateBernoulli 0 x n := by
    rw [Finset.sum_range_succ]
    have hzero_sum :
        ∑ k ∈ Finset.range n,
            (n.choose k : ℝ) * degenerateBernoulli 0 x k *
              (((-(0 : ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) /
                ((n - k + 1 : ℕ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp [Nat.sub_ne_zero_of_lt hkn]
    rw [hzero_sum, zero_add]
    simp
  rw [hval_zero, degenerateBernoulli_zero_left] at hlim
  exact hlim

/-! ### Non-vacuity witnesses on concrete probability spaces & discrepancy counterexamples -/

/-- Canonical uniform probability measure on `[0, 1] ⊂ ℝ`. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  have hvol0 : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp [Real.volume_Icc]
  have hvolTop : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  exact MeasureTheory.pdf.IsUniform.cond.isProbabilityMeasure hvol0 hvolTop

/-- Concrete non-vacuity witness for Theorems 3.3, 3.4, 3.5, 3.6, and 3.7 on genuine
probability spaces (`uniformUnitMeasure`, `bernoulliHalfMeasure`, and the infinite product
probability space `Measure.infinitePi`). -/
theorem exists_degenerateShefferRV_probability_witness :
    IsProbabilityMeasure uniformUnitMeasure ∧
    IsProbabilityMeasure bernoulliHalfMeasure ∧
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure) ∧
    degenerateShefferRV (id : ℝ → ℝ) uniformUnitMeasure 2 3 1 = 5 / 2 ∧
    degenerateShefferRV (id : ℝ → ℝ) uniformUnitMeasure 2 3 1 ≠
      degenerateBernoulli 2 3 1 ∧
    degenerateShefferRV (id : ℝ → ℝ) bernoulliHalfMeasure 2 3 1 = 5 / 2 ∧
    degenerateShefferRV
        (rvPartialSum (fun j (ω : ℕ → ℝ) ↦ ω j) 2)
        (Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure) 2 3 1 = 2 := by
  have hu_id : MeasureTheory.pdf.IsUniform (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1)
      uniformUnitMeasure volume := MeasureTheory.pdf.IsUniform.cond
  have hber_id : ProbabilityTheory.HasLaw (id : ℝ → ℝ) bernoulliHalfMeasure
      bernoulliHalfMeasure := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hu_eval : MeasureTheory.pdf.IsUniform (fun ω : ℕ → ℝ ↦ ω 0) (Set.Icc (0 : ℝ) 1)
      (Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure) volume := by
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [MeasureTheory.Measure.infinitePi_map_eval]
    rfl
  have hval_u : degenerateShefferRV (id : ℝ → ℝ) uniformUnitMeasure 2 3 1 = 5 / 2 := by
    rw [degenerateShefferRV_uniform hu_id, Finset.sum_range_succ, Finset.sum_range_one,
      degenerateBernoulli_zero, degenerateBernoulli_one]
    norm_num
  have hval_ber : degenerateShefferRV (id : ℝ → ℝ) bernoulliHalfMeasure 2 3 1 = 5 / 2 := by
    rw [degenerateShefferRV_bernoulliHalf hber_id, degenerateEuler_eq_sum_choose,
      Finset.sum_range_succ, Finset.sum_range_one,
      degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_zero, degenerateDescFactorial_one]
    norm_num
  have hval_sum2 :
      degenerateShefferRV
          (rvPartialSum (fun j (ω : ℕ → ℝ) ↦ ω j) 2)
          (Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure) 2 3 1 = 2 := by
    rw [degenerateShefferRV_sum_uniform
      (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
        (fun _ ↦ measurable_id))
      (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        rw [MeasureTheory.Measure.infinitePi_map_eval, MeasureTheory.Measure.infinitePi_map_eval]⟩)
      hu_eval 2 3 2 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hs1_3_2 : Nat.signedStirlingFirst 3 2 = -3 := by decide
    have hs1_2_2 : Nat.signedStirlingFirst 2 2 = 1 := by decide
    have hb0 : degenerateBernoulliOrder (2 : ℝ) 2 3 0 = 1 := degenerateBernoulliOrder_zero 2 2 3
    have hb1 : degenerateBernoulliOrder (2 : ℝ) 2 3 1 = 4 := by
      have h := degenerateBernoulliOrder_add_order (2 : ℝ) 1 1 3 0 1
      rw [show (1 : ℝ) + 1 = 2 by norm_num, add_zero, Finset.sum_range_succ,
        Finset.sum_range_one] at h
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
        one_mul, degenerateBernoulliOrder_one_order, degenerateBernoulliOrder_zero,
        degenerateBernoulli_one, eq_ratCast] at h
      norm_num at h
      linarith
    norm_num [hs1_3_2, hs1_2_2, hb0, hb1]
  refine ⟨inferInstance, inferInstance, inferInstance, hval_u, ?_, hval_ber, hval_sum2⟩
  rw [hval_u, degenerateBernoulli_one]
  norm_num

/-- **Formalization note 1 counterexample (`TK_Kim_136.tex:396`, Theorem 3.2 second display)**:
For the non-degenerate random variable $Y_1 = \mathrm{id}$ on $\mathrm{Ber}(1/2)$, at $\lambda = 1$,
$x = 2$, $n = 0$, all standing hypotheses hold and the printed left-hand side
$S_{1,1}^{Y_1}(2) = 3/2$ while the right-hand side
$\sum_{k=0}^0 \binom{0}{k} S_{k,1}^{Y_1}(0) (2)_{0-k,1} = 1$. -/
theorem erratum_theorem_3_2_second_display_counterexample :
    (1 : ℝ) ≠ 0 ∧
    IsProbabilityMeasure bernoulliHalfMeasure ∧
    AEMeasurable (id : ℝ → ℝ) bernoulliHalfMeasure ∧
    (0 : ℝ) ∈
      interior (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) bernoulliHalfMeasure) ∧
    degenerateShefferRV (id : ℝ → ℝ) bernoulliHalfMeasure 1 2 1 ≠
      ∑ k ∈ Finset.range (0 + 1),
        (Nat.choose 0 k : ℝ) *
          degenerateShefferRV (id : ℝ → ℝ) bernoulliHalfMeasure 1 0 k *
          degenerateDescFactorial 1 2 (0 - k) := by
  have hber : ProbabilityTheory.HasLaw (id : ℝ → ℝ) bernoulliHalfMeasure
      bernoulliHalfMeasure := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmgf : (0 : ℝ) ∈
      interior (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) bernoulliHalfMeasure) :=
    zero_mem_interior_integrableExpSet_of_hasLaw_bernoulliHalf hber
  refine ⟨one_ne_zero, inferInstance, measurable_id.aemeasurable, hmgf, ?_⟩
  have hlhs : degenerateShefferRV (id : ℝ → ℝ) bernoulliHalfMeasure 1 2 1 = 3 / 2 := by
    rw [degenerateShefferRV_bernoulliHalf hber, degenerateEuler_eq_sum_choose,
      Finset.sum_range_succ, Finset.sum_range_one,
      degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_zero, degenerateDescFactorial_one]
    norm_num
  have hrhs :
      (∑ k ∈ Finset.range (0 + 1),
          (Nat.choose 0 k : ℝ) *
            degenerateShefferRV (id : ℝ → ℝ) bernoulliHalfMeasure 1 0 k *
            degenerateDescFactorial 1 2 (0 - k)) = 1 := by
    simp
  rw [hlhs, hrhs]
  norm_num

/-- **Formalization note 2 counterexample (`TK_Kim_136.tex:467`, Theorem 3.6 left-hand side)**:
For $Y_j \stackrel{\text{i.i.d.}}{\sim} U[0,1]$ on the infinite product space, at
$n = 1, m = 1, l = 1, \lambda = 1, x = 1$, all standing hypotheses hold and the printed left-hand
side with $\beta_{n,\lambda}^{(m)}(x + Y^{(l)})$ evaluates to $3/4$, whereas the right-hand side
evaluates to $1$. -/
theorem erratum_theorem_3_6_lhs_counterexample :
    let P := Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    (1 : ℝ) ≠ 0 ∧
    IsProbabilityMeasure P ∧
    (∀ j : ℕ, AEMeasurable (Y j) P) ∧
    ProbabilityTheory.iIndepFun Y P ∧
    (∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P) ∧
    MeasureTheory.pdf.IsUniform (Y 0) (Set.Icc (0 : ℝ) 1) P volume ∧
    (∑ k ∈ Finset.range (1 + 1),
        ((Nat.choose 1 k : ℝ) / (((1 - k + 1).choose 1 : ℝ))) *
          (1 : ℝ) ^ (1 - k) * (Nat.signedStirlingFirst (1 - k + 1) 1 : ℝ) *
          (∫ ω, degenerateBernoulliOrder 1 1 (1 + rvPartialSum Y 1 ω) 1 ∂P)) ≠
      (∑ k ∈ Finset.range (1 + 1),
        ((Nat.choose 1 k : ℝ) / (((1 - k + (1 - 1)).choose (1 - 1) : ℝ))) *
          (1 : ℝ) ^ (1 - k) * (Nat.signedStirlingFirst (1 - k + (1 - 1)) (1 - 1) : ℝ) *
          degenerateBernoulliOrder 1 ((1 - 1 : ℕ) : ℝ) 1 k) := by
  dsimp only
  let P := Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have haemeas : ∀ j : ℕ, AEMeasurable (Y j) P := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hind : ProbabilityTheory.iIndepFun Y P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
  have hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P := by
    intro j
    refine ⟨haemeas j, haemeas 0, ?_⟩
    dsimp only [P, Y]
    rw [MeasureTheory.Measure.infinitePi_map_eval, MeasureTheory.Measure.infinitePi_map_eval]
  have hu0 : MeasureTheory.pdf.IsUniform (Y 0) (Set.Icc (0 : ℝ) 1) P volume := by
    refine ⟨haemeas 0, ?_⟩
    dsimp only [P, Y]
    rw [MeasureTheory.Measure.infinitePi_map_eval]
    rfl
  refine ⟨one_ne_zero, inferInstance, haemeas, hind, hident, hu0, ?_⟩
  have hint_eq : (∫ ω, degenerateBernoulliOrder 1 1 (1 + rvPartialSum Y 1 ω) 1 ∂P) = 3 / 2 := by
    have hfun : (fun ω ↦ degenerateBernoulliOrder 1 1 (1 + rvPartialSum Y 1 ω) 1) =
        fun ω ↦ 1 + Y 0 ω := by
      ext ω
      simp only [rvPartialSum, Finset.sum_range_one, degenerateBernoulliOrder_one_order,
        degenerateBernoulli_one]
      ring
    have hint_y : Integrable (Y 0) P := by
      simpa using integrable_pow_of_zero_mem_interior_integrableExpSet hu0.aemeasurable
        (zero_mem_interior_integrableExpSet_of_isUniform_Icc hu0) 1
    rw [hfun, integral_add (integrable_const _) hint_y]
    have hmean : (∫ ω, Y 0 ω ∂P) = 1 / 2 := by
      rw [hu0.integral_eq, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one,
        ENNReal.toReal_one, one_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    rw [hmean, integral_const, probReal_univ, one_smul]
    norm_num
  rw [hint_eq]
  simp only [Finset.sum_range_succ, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow, mul_one]
  have hs21 : Nat.signedStirlingFirst 2 1 = -1 := by decide
  have hs11 : Nat.signedStirlingFirst 1 1 = 1 := by decide
  have hs10 : Nat.signedStirlingFirst 1 0 = 0 := by decide
  have hs00 : Nat.signedStirlingFirst 0 0 = 1 := by decide
  rw [hs21, hs11, hs10, hs00]
  norm_num

/-- **Formalization note 3 counterexample (`TK_Kim_136.tex:530`, Theorem 3.10)**:
At $n = 1, a = 1, b = 1, \lambda = 1, x = 0, y = 0$ (satisfying $\lambda \neq 0$), the printed
left-hand side with $\beta_{n,\lambda}^{(a)}(x)$ evaluates to $0$, while the printed right-hand
side evaluates to $1/2$. -/
theorem erratum_theorem_3_10_counterexample :
    (1 : ℝ) ≠ 0 ∧
    (∑ k ∈ Finset.range (1 + 1),
        (Nat.choose 1 k : ℝ) * degenerateBernoulliOrder 1 1 0 1 *
          degenerateEulerOrder 1 (1 - 1) 0 (1 - k)) ≠
      (∑ k ∈ Finset.range (1 + 1),
        (Nat.choose 1 k : ℝ) *
          (degenerateBernoulliOrder 1 1 0 1 +
            ((k : ℝ) / 2) * degenerateBernoulliOrder 1 (1 - 1) 0 (k - 1)) *
          degenerateEulerOrder 1 1 0 (1 - k)) := by
  refine ⟨one_ne_zero, ?_⟩
  simp only [Finset.sum_range_succ, sub_self,
    Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
    Nat.cast_zero, Nat.cast_one, zero_div, zero_mul, add_zero, one_mul, mul_one,
    degenerateBernoulliOrder_one_order, degenerateBernoulliOrder_zero_order,
    degenerateEulerOrder_one_order, degenerateEulerOrder_zero_order,
    degenerateBernoulli_one, degenerateDescFactorial_zero, degenerateDescFactorial_one,
    degenerateEuler_zero]
  norm_num

end

end Papers.arxiv_2507_20167
