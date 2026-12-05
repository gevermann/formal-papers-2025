module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_23918.RegimeWitnesses
import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Erratum Counterexample: Conditional Queueing Time vs. Mean Service Time

Explicit standard-Lean-axiom heterogeneous counterexample (`N = 2`, `b = 5`, `μ = (3/2, 1/2)`,
`λ = 1/10`) refuting the claim `𝔼[T_Q] ≥ 𝔼[S]` at `lb_heter_arxiv226.tex:565, 642` under every
valid JFSQ routing policy `IsJFSQRouting μ prob` (`𝔼[T_Q] ≈ 0.79076 < 0.80808 ≈ 𝔼[S]`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

section ErratumCondWaitTime

private def e4Weight : ℕ → ℕ → ℕ
  | 0, 0 => 1861187704409952981264384477597656250
  | 0, 1 => 60657211570296469096304035470703125
  | 0, 2 => 524670887034486962163360766406250
  | 0, 3 => 3887422956397551086456741718750
  | 0, 4 => 28475031050356683720036375000
  | 0, 5 => 210986677503954529618612500
  | 1, 0 => 227939290064561574469816585189453125
  | 1, 1 => 28131808437126856590887429630859375
  | 1, 2 => 243550606297294731980749443750000
  | 1, 3 => 1804639035968738279106467343750
  | 1, 4 => 13218018930998467559477437500
  | 1, 5 => 98460449501845447155352500
  | 2, 0 => 795565339467101366911722991406250
  | 2, 1 => 2699268621039218947158564222656250
  | 2, 2 => 286649891286111099190282259531250
  | 2, 3 => 2124074852257476508642094062500
  | 2, 4 => 15556936808916246108843607500
  | 2, 5 => 116277102268846051878702000
  | 3, 0 => 1884511049641900113764649375000
  | 3, 1 => 6394176882956361729246423750000
  | 3, 2 => 27335918624008629424291460437500
  | 3, 3 => 2869505599578828360091261110000
  | 3, 4 => 21015679094854416601080732000
  | 3, 5 => 157411690060728149801382600
  | 4, 0 => 4386895275366219184461375000
  | 4, 1 => 14885080380867379628981437500
  | 4, 2 => 63636359477385579659897167500
  | 4, 3 => 273603856181849331542348784000
  | 4, 4 => 28696267201244068817138798400
  | 4, 5 => 215366865119888479458200880
  | 5, 0 => 10121185125921866062412500
  | 5, 1 => 34412029428134344612202500
  | 5, 2 => 147364455433422369868726000
  | 5, 3 => 634638792135804689577513400
  | 5, 4 => 2733464903224171686193568560
  | 5, 5 => 294883176834406016565176944
  | _, _ => 0

private def e4TotalWeight : ℕ := 2182512488203574632489815259727784159

private def sum6 (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private def all6 (p : ℕ → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5

private lemma sum_fin_six_val (f : ℕ → ℕ) :
    (∑ i : Fin 6, f i.val) = sum6 f := by
  rw [Fin.sum_univ_six]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = sum6 f
  rfl

private lemma all6_iff (p : ℕ → Bool) :
    all6 p = true ↔ ∀ i : Fin 6, p i.val = true := by
  dsimp only [all6]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

private def e4TargetNat (i j : ℕ) : ℕ × ℕ :=
  if i ≤ j then (min (i + 1) 5, j) else (i, min (j + 1) 5)

private def e4IntKernelNat (a₁ a₂ c₁ c₂ : ℕ) : ℕ :=
  if a₁ = c₁ ∧ a₂ = c₂ then 0
  else
    (if (c₁, c₂) = e4TargetNat a₁ a₂ then 2 else 0) +
      (if 1 ≤ a₁ ∧ c₁ = a₁ - 1 ∧ c₂ = a₂ then 15 else 0) +
      (if 1 ≤ a₂ ∧ c₁ = a₁ ∧ c₂ = a₂ - 1 then 5 else 0)

private def e4WaitNum : ℕ :=
  sum6 fun i ↦ sum6 fun j ↦ e4Weight i j * ((i - 1) + (j - 1))

private def e4BusyNum : ℕ :=
  sum6 fun i ↦ sum6 fun j ↦
    e4Weight i j * ((if 1 ≤ i then 1 else 0) + (if 1 ≤ j then 1 else 0))

private def e4NonFullNum : ℕ :=
  sum6 fun i ↦ sum6 fun j ↦ if min i j < 5 then e4Weight i j else 0

private def e4PWBarNum : ℕ :=
  sum6 fun i ↦ sum6 fun j ↦ if 1 ≤ min i j ∧ min i j < 5 then e4Weight i j else 0

private def e4BalanceCheck (i' j' : ℕ) : Bool :=
  (sum6 fun i ↦ sum6 fun j ↦ e4Weight i j * e4IntKernelNat i j i' j') ==
    e4Weight i' j' * (sum6 fun i'' ↦ sum6 fun j'' ↦ e4IntKernelNat i' j' i'' j'')

private def e4BalanceAll : Bool :=
  all6 fun i' ↦ all6 fun j' ↦ e4BalanceCheck i' j'

private theorem e4_weights_sum_nat :
    (sum6 fun i ↦ sum6 fun j ↦ e4Weight i j) = e4TotalWeight := by
  decide

private theorem e4_balance_all : e4BalanceAll = true := by
  decide

private theorem e4_wait_lt_serv :
    e4WaitNum * e4NonFullNum < e4BusyNum * e4PWBarNum := by
  decide

private theorem e4_nonFull_pos : 0 < e4NonFullNum := by decide

private theorem e4_pWBar_pos : 0 < e4PWBarNum := by decide

private lemma sum_fin_six_nat_prod (f : ℕ → ℕ → ℕ) :
    (∑ i : Fin 6, ∑ j : Fin 6, f i.val j.val) = sum6 fun i ↦ sum6 fun j ↦ f i j := by
  have hinner : ∀ i : Fin 6, (∑ j : Fin 6, f i.val j.val) = sum6 (f i.val) :=
    fun i ↦ sum_fin_six_val (f i.val)
  simp_rw [hinner]
  exact sum_fin_six_val (fun i ↦ sum6 (f i))

private theorem e4_weights_sum :
    (∑ i : Fin 6, ∑ j : Fin 6, e4Weight i.val j.val) = e4TotalWeight :=
  (sum_fin_six_nat_prod e4Weight).trans e4_weights_sum_nat

private theorem e4_balance :
    ∀ i' j' : Fin 6,
      (∑ i : Fin 6, ∑ j : Fin 6, e4Weight i.val j.val *
        e4IntKernelNat i.val j.val i'.val j'.val) =
      e4Weight i'.val j'.val *
        (∑ i'' : Fin 6, ∑ j'' : Fin 6, e4IntKernelNat i'.val j'.val i''.val j''.val) := by
  intro i' j'
  have h1 : all6 (fun k ↦ e4BalanceCheck i'.val k) = true :=
    (all6_iff (fun i ↦ all6 (fun k ↦ e4BalanceCheck i k))).mp e4_balance_all i'
  have h2 : e4BalanceCheck i'.val j'.val = true :=
    (all6_iff (fun k ↦ e4BalanceCheck i'.val k)).mp h1 j'
  have heq : (sum6 fun i ↦ sum6 fun j ↦ e4Weight i j * e4IntKernelNat i j i'.val j'.val) =
      e4Weight i'.val j'.val *
        (sum6 fun i'' ↦ sum6 fun j'' ↦ e4IntKernelNat i'.val j'.val i'' j'') :=
    beq_iff_eq.mp h2
  rw [sum_fin_six_nat_prod (fun i j ↦ e4Weight i j * e4IntKernelNat i j i'.val j'.val),
    sum_fin_six_nat_prod (e4IntKernelNat i'.val j'.val)]
  exact heq

private def queueTwoEquiv : QueueState 2 5 ≃ Fin 6 × Fin 6 where
  toFun q := (q 0, q 1)
  invFun p := ![p.1, p.2]
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma e4_sum_equiv (f : Fin 6 → Fin 6 → ℝ) :
    (∑ q : QueueState 2 5, f (q 0) (q 1)) = ∑ i : Fin 6, ∑ j : Fin 6, f i j := by
  have h := Fintype.sum_equiv queueTwoEquiv (fun q ↦ f (q 0) (q 1)) (fun p ↦ f p.1 p.2)
    (fun _ ↦ rfl)
  rw [h, Fintype.sum_prod_type]

private lemma e4_kernel_eq {prob : QueueState 2 5 → Fin 2 → ℝ}
    (hprob : IsJFSQRouting (![(3 / 2 : ℝ), (1 / 2 : ℝ)]) prob)
    {q q' : QueueState 2 5} (hqq' : q ≠ q') :
    (10 : ℝ) * jfsqRateKernel (1 / 10 : ℝ) (![(3 / 2 : ℝ), (1 / 2 : ℝ)]) prob q q' =
      (e4IntKernelNat (q 0 : ℕ) (q 1 : ℕ) (q' 0 : ℕ) (q' 1 : ℕ) : ℝ) := by
  classical
  let μ : Fin 2 → ℝ := ![3 / 2, 1 / 2]
  have hpair_ne : ¬ ((q 0 : ℕ) = (q' 0 : ℕ) ∧ (q 1 : ℕ) = (q' 1 : ℕ)) := by
    intro h
    apply hqq'
    exact queueTwoEquiv.injective (by ext <;> simp [queueTwoEquiv, h.1, h.2])
  have hsum1 : prob q 0 + prob q 1 = 1 := by
    simpa [Fin.sum_univ_two] using hprob.sum_eq_one q
  have hprob_eq :
      prob q 0 = (if (q 0 : ℕ) ≤ (q 1 : ℕ) then 1 else 0) ∧
        prob q 1 = (if (q 0 : ℕ) ≤ (q 1 : ℕ) then 0 else 1) := by
    by_cases hle : (q 0 : ℕ) ≤ (q 1 : ℕ)
    · have hp1 : prob q 1 = 0 := by
        by_contra hne
        have hpos : 0 < prob q 1 := lt_of_le_of_ne (hprob.nonneg q 1) (Ne.symm hne)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact absurd (hprob.shortest q 1 0 hpos) (not_le.mpr hlt)
        · have hfast := hprob.fastest q 1 0 hpos heq
          norm_num [μ] at hfast
      simp [hle, hp1]; linarith
    · have hp0 : prob q 0 = 0 := by
        by_contra hne
        have hpos : 0 < prob q 0 := lt_of_le_of_ne (hprob.nonneg q 0) (Ne.symm hne)
        exact absurd (hprob.shortest q 0 1 hpos) hle
      simp [hle, hp0]; linarith
  have heq_add0 : q' = addJob q 0 ↔
      ((q' 0 : ℕ), (q' 1 : ℕ)) = (min ((q 0 : ℕ) + 1) 5, (q 1 : ℕ)) := by
    rw [← queueTwoEquiv.apply_eq_iff_eq]
    simp [queueTwoEquiv, addJob, Prod.ext_iff, Fin.ext_iff]
  have heq_add1 : q' = addJob q 1 ↔
      ((q' 0 : ℕ), (q' 1 : ℕ)) = ((q 0 : ℕ), min ((q 1 : ℕ) + 1) 5) := by
    rw [← queueTwoEquiv.apply_eq_iff_eq]
    simp [queueTwoEquiv, addJob, Prod.ext_iff, Fin.ext_iff]
  have heq_sub0 : q' = subJob q 0 ↔
      (q' 0 : ℕ) = (q 0 : ℕ) - 1 ∧ (q' 1 : ℕ) = (q 1 : ℕ) := by
    rw [← queueTwoEquiv.apply_eq_iff_eq]
    simp [queueTwoEquiv, subJob, Prod.ext_iff, Fin.ext_iff]
  have heq_sub1 : q' = subJob q 1 ↔
      (q' 0 : ℕ) = (q 0 : ℕ) ∧ (q' 1 : ℕ) = (q 1 : ℕ) - 1 := by
    rw [← queueTwoEquiv.apply_eq_iff_eq]
    simp [queueTwoEquiv, subJob, Prod.ext_iff, Fin.ext_iff]
  have hadd_term : (10 : ℝ) * (∑ n : Fin 2,
        if q' = addJob q n then (1 / 10 : ℝ) * (2 : ℕ) * prob q n else 0) =
      ((if ((q' 0 : ℕ), (q' 1 : ℕ)) = e4TargetNat (q 0 : ℕ) (q 1 : ℕ) then 2 else 0 : ℕ) :
        ℝ) := by
    rw [Fin.sum_univ_two, hprob_eq.1, hprob_eq.2]
    dsimp only [e4TargetNat]
    by_cases hle : (q 0 : ℕ) ≤ (q 1 : ℕ)
    · simp only [hle, ↓reduceIte, mul_one, mul_zero, heq_add0]
      split_ifs <;> norm_num
    · simp only [hle, ↓reduceIte, mul_one, mul_zero, heq_add1]
      split_ifs <;> norm_num
  have hsub_term : (10 : ℝ) * (∑ n : Fin 2, if q' = subJob q n then μ n else 0) =
      ((if 1 ≤ (q 0 : ℕ) ∧ (q' 0 : ℕ) = (q 0 : ℕ) - 1 ∧ (q' 1 : ℕ) = (q 1 : ℕ)
          then 15 else 0 : ℕ) : ℝ) +
        ((if 1 ≤ (q 1 : ℕ) ∧ (q' 0 : ℕ) = (q 0 : ℕ) ∧ (q' 1 : ℕ) = (q 1 : ℕ) - 1
          then 5 else 0 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_two]
    have hs0 : (10 : ℝ) * (if q' = subJob q 0 then μ 0 else 0) =
        if 1 ≤ (q 0 : ℕ) ∧ (q' 0 : ℕ) = (q 0 : ℕ) - 1 ∧ (q' 1 : ℕ) = (q 1 : ℕ)
          then 15 else 0 := by
      by_cases hpos : 1 ≤ (q 0 : ℕ)
      · simp only [heq_sub0, hpos, true_and, μ, Matrix.cons_val_zero]
        split_ifs <;> norm_num
      · have h0 : (q 0 : ℕ) = 0 := by omega
        have hsub : subJob q 0 = q := (subJob_eq_self_iff q 0).mpr h0
        simp [hsub, Ne.symm hqq', hpos]
    have hs1 : (10 : ℝ) * (if q' = subJob q 1 then μ 1 else 0) =
        if 1 ≤ (q 1 : ℕ) ∧ (q' 0 : ℕ) = (q 0 : ℕ) ∧ (q' 1 : ℕ) = (q 1 : ℕ) - 1
          then 5 else 0 := by
      by_cases hpos : 1 ≤ (q 1 : ℕ)
      · simp only [heq_sub1, hpos, true_and, μ, Matrix.cons_val_one]
        split_ifs <;> norm_num
      · have h0 : (q 1 : ℕ) = 0 := by omega
        have hsub : subJob q 1 = q := (subJob_eq_self_iff q 1).mpr h0
        simp [hsub, Ne.symm hqq', hpos]
    push_cast; rw [mul_add, hs0, hs1]
  rw [jfsqRateKernel_apply_of_ne (1 / 10 : ℝ) μ prob hqq', mul_add, hadd_term, hsub_term]
  dsimp only [e4IntKernelNat]
  simp only [hpair_ne, ↓reduceIte]
  push_cast
  ring

/-- Explicit heterogeneous counterexample (`N = 2`, `b = 5`, `μ = (3/2, 1/2)`, `λ = 1/10`)
refuting `lb_heter_arxiv226.tex:565, 642` (`𝔼[T_Q] ≥ 𝔼[S]`) under every valid JFSQ routing
policy `IsJFSQRouting μ prob` (`𝔼[T_Q] ≈ 0.79076 < 0.80808 ≈ 𝔼[S]`). -/
theorem erratum_heterogeneous_condWaitTime_lt_serviceTime
    {prob : QueueState 2 5 → Fin 2 → ℝ}
    (hprob : IsJFSQRouting (![(3 / 2 : ℝ), (1 / 2 : ℝ)]) prob) :
    let μ : Fin 2 → ℝ := ![3 / 2, 1 / 2]
    let π := jfsqStationary (lam := (1 / 10 : ℝ)) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) hprob
    1 < 2 ∧ 5 ≤ 5 ∧ Antitone μ ∧ (∀ n, 0 < μ n) ∧ (∑ n : Fin 2, μ n = 2) ∧
      expectedCondWaitTime (1 / 10) π < expectedServiceTime (1 / 10) π := by
  intro μ π
  have hanti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [μ]; norm_num
  have hμ_pos : ∀ n, 0 < μ n := fun n ↦ by fin_cases n <;> norm_num [μ]
  have hμ_sum : ∑ n : Fin 2, μ n = 2 := by rw [Fin.sum_univ_two]; norm_num [μ]
  refine ⟨by norm_num, le_rfl, hanti, hμ_pos, hμ_sum, ?_⟩
  let pi : QueueState 2 5 → ℝ :=
    fun q ↦ (e4Weight (q 0 : ℕ) (q 1 : ℕ) : ℝ) / (e4TotalWeight : ℝ)
  have hpi_sum : ∑ q : QueueState 2 5, pi q = 1 := by
    dsimp only [pi]
    rw [e4_sum_equiv (fun i j ↦ (e4Weight i.val j.val : ℝ) / (e4TotalWeight : ℝ))]
    simp_rw [← Finset.sum_div]
    have hsum : (∑ i : Fin 6, ∑ j : Fin 6, (e4Weight i.val j.val : ℝ)) =
        (e4TotalWeight : ℝ) := by
      exact_mod_cast e4_weights_sum
    rw [hsum, div_self (by dsimp only [e4TotalWeight]; norm_num)]
  have hpi_prob : IsProbDist pi := isProbDist_iff.mpr
    ⟨fun q ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hpi_sum⟩
  let π₀ : Measure (QueueState 2 5) := hpi_prob.toPMF.toMeasure
  have hπ₀_prob : IsProbabilityMeasure π₀ := inferInstance
  have hπ₀_real : ∀ q : QueueState 2 5, π₀.real {q} = pi q := fun q ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q),
      hpi_prob.toReal_toPMF_apply]
  have hπ₀_inv : IsJumpInvariant π₀ (jfsqRateKernel (1 / 10 : ℝ) μ prob) := by
    rw [isJumpInvariant_iff_sum]
    intro g
    have h10 : (10 : ℝ) * ∑ q : QueueState 2 5,
        π₀.real {q} * jumpGenerator (jfsqRateKernel (1 / 10 : ℝ) μ prob) g q = 0 := by
      simp_rw [hπ₀_real, jumpGenerator_apply, Finset.mul_sum]
      have hrewrite : ∀ q q' : QueueState 2 5,
          (10 : ℝ) * (pi q * (jfsqRateKernel (1 / 10 : ℝ) μ prob q q' * (g q' - g q))) =
            pi q * (e4IntKernelNat (q 0 : ℕ) (q 1 : ℕ) (q' 0 : ℕ) (q' 1 : ℕ) : ℝ) * g q' -
              pi q * (e4IntKernelNat (q 0 : ℕ) (q 1 : ℕ) (q' 0 : ℕ) (q' 1 : ℕ) : ℝ) * g q :=
        fun q q' ↦ by
          by_cases hqq' : q = q'
          · subst hqq'; simp
          · have hk := e4_kernel_eq hprob hqq'
            calc (10 : ℝ) * (pi q * (jfsqRateKernel (1 / 10 : ℝ) μ prob q q' * (g q' - g q)))
                = pi q * ((10 : ℝ) * jfsqRateKernel (1 / 10 : ℝ) μ prob q q') * (g q' - g q) := by
                  ring
              _ = pi q * (e4IntKernelNat (q 0 : ℕ) (q 1 : ℕ) (q' 0 : ℕ) (q' 1 : ℕ) : ℝ) *
                    (g q' - g q) := by rw [hk]
              _ = _ := by ring
      simp_rw [hrewrite, Finset.sum_sub_distrib]
      have hcomm1 : (∑ x : QueueState 2 5, ∑ y : QueueState 2 5,
            pi x * (e4IntKernelNat (x 0 : ℕ) (x 1 : ℕ) (y 0 : ℕ) (y 1 : ℕ) : ℝ) * g y) =
          ∑ y : QueueState 2 5, (∑ x : QueueState 2 5,
            pi x * (e4IntKernelNat (x 0 : ℕ) (x 1 : ℕ) (y 0 : ℕ) (y 1 : ℕ) : ℝ)) * g y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
      have hcomm2 : (∑ x : QueueState 2 5, ∑ y : QueueState 2 5,
            pi x * (e4IntKernelNat (x 0 : ℕ) (x 1 : ℕ) (y 0 : ℕ) (y 1 : ℕ) : ℝ) * g x) =
          ∑ y : QueueState 2 5, (pi y * ∑ z : QueueState 2 5,
            (e4IntKernelNat (y 0 : ℕ) (y 1 : ℕ) (z 0 : ℕ) (z 1 : ℕ) : ℝ)) * g y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_mul, Finset.mul_sum]
      rw [hcomm1, hcomm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hbal_nat := e4_balance (y 0) (y 1)
      have hbal_real : (∑ i : Fin 6, ∑ j : Fin 6,
            (e4Weight i.val j.val : ℝ) *
              (e4IntKernelNat i.val j.val (y 0 : ℕ) (y 1 : ℕ) : ℝ)) =
          (e4Weight (y 0 : ℕ) (y 1 : ℕ) : ℝ) *
            ∑ i'' : Fin 6, ∑ j'' : Fin 6,
              (e4IntKernelNat (y 0 : ℕ) (y 1 : ℕ) i''.val j''.val : ℝ) := by
        exact_mod_cast hbal_nat
      have hlhs : (∑ x : QueueState 2 5,
            pi x * (e4IntKernelNat (x 0 : ℕ) (x 1 : ℕ) (y 0 : ℕ) (y 1 : ℕ) : ℝ)) =
          (∑ i : Fin 6, ∑ j : Fin 6, (e4Weight i.val j.val : ℝ) *
            (e4IntKernelNat i.val j.val (y 0 : ℕ) (y 1 : ℕ) : ℝ)) /
            (e4TotalWeight : ℝ) := by
        dsimp only [pi]
        rw [e4_sum_equiv (fun i j ↦ (e4Weight i.val j.val : ℝ) / (e4TotalWeight : ℝ) *
          (e4IntKernelNat i.val j.val (y 0 : ℕ) (y 1 : ℕ) : ℝ))]
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      have hrhs : pi y * (∑ z : QueueState 2 5,
            (e4IntKernelNat (y 0 : ℕ) (y 1 : ℕ) (z 0 : ℕ) (z 1 : ℕ) : ℝ)) =
          ((e4Weight (y 0 : ℕ) (y 1 : ℕ) : ℝ) *
            ∑ i'' : Fin 6, ∑ j'' : Fin 6,
              (e4IntKernelNat (y 0 : ℕ) (y 1 : ℕ) i''.val j''.val : ℝ)) /
            (e4TotalWeight : ℝ) := by
        rw [e4_sum_equiv (fun k l ↦
          (e4IntKernelNat (y 0 : ℕ) (y 1 : ℕ) k.val l.val : ℝ))]
        dsimp only [pi]
        ring
      rw [hlhs, hrhs, hbal_real]
      ring
    linarith
  have hπ_eq : π = π₀ :=
    (eq_jfsqStationary (by norm_num) hμ_pos hprob hπ₀_inv).symm
  rw [hπ_eq]
  have hW : waitingJobs π₀ = (e4WaitNum : ℝ) / (e4TotalWeight : ℝ) := by
    rw [waitingJobs_def]
    simp_rw [hπ₀_real, totalWaitingJobs_eq, Fin.sum_univ_two]
    dsimp only [pi]
    rw [e4_sum_equiv (fun i j ↦ (e4Weight i.val j.val : ℝ) / (e4TotalWeight : ℝ) *
      ((((i : ℕ) - 1 : ℕ) : ℝ) + (((j : ℕ) - 1 : ℕ) : ℝ)))]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    have hnat : (∑ i : Fin 6, ∑ j : Fin 6,
        e4Weight i.val j.val * ((i.val - 1) + (j.val - 1))) = e4WaitNum :=
      sum_fin_six_nat_prod (fun i j ↦ e4Weight i j * ((i - 1) + (j - 1)))
    exact_mod_cast hnat
  have hB : busyServers π₀ = (e4BusyNum : ℝ) / (e4TotalWeight : ℝ) := by
    rw [busyServers_def]
    simp_rw [hπ₀_real, totalBusyServers_eq, Fin.sum_univ_two]
    dsimp only [pi]
    rw [e4_sum_equiv (fun i j ↦ (e4Weight i.val j.val : ℝ) / (e4TotalWeight : ℝ) *
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) + (if 1 ≤ (j : ℕ) then (1 : ℝ) else 0)))]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    have hnat : (∑ i : Fin 6, ∑ j : Fin 6,
        e4Weight i.val j.val *
          ((if 1 ≤ i.val then 1 else 0) + (if 1 ≤ j.val then 1 else 0))) = e4BusyNum :=
      sum_fin_six_nat_prod
        (fun i j ↦ e4Weight i j * ((if 1 ≤ i then 1 else 0) + (if 1 ≤ j then 1 else 0)))
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    exact hcast
  have hmin_eq : ∀ q : QueueState 2 5, minQueueLen q = min (q 0 : ℕ) (q 1 : ℕ) := fun q ↦ by
    apply le_antisymm
    · exact le_min (minQueueLen_le q 0) (minQueueLen_le q 1)
    · obtain ⟨n, hn⟩ := exists_eq_minQueueLen (by norm_num : 0 < 2) q
      rw [← hn]
      fin_cases n <;> simp
  have hite_div : ∀ (P : Prop) [Decidable P] (a : ℝ),
      (if P then a / (e4TotalWeight : ℝ) else 0) =
        (if P then a else 0) / (e4TotalWeight : ℝ) := fun P _ a ↦ by
    split_ifs <;> simp
  have hnonFull : 1 - blockingProb π₀ = (e4NonFullNum : ℝ) / (e4TotalWeight : ℝ) := by
    have hcompl : 1 - blockingProb π₀ = π₀.real {q : QueueState 2 5 | minQueueLen q < 5} := by
      rw [blockingProb_def]
      have hset : {q : QueueState 2 5 | minQueueLen q < 5} =
          ({q : QueueState 2 5 | minQueueLen q = 5})ᶜ := by
        ext q; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        have hle := minQueueLen_le_b q
        omega
      rw [hset]
      simp_rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π₀ _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    rw [hcompl]
    have hset : {q : QueueState 2 5 | minQueueLen q < 5} =
        ⋃ q ∈ Finset.univ.filter (fun q : QueueState 2 5 ↦ minQueueLen q < 5),
          ({q} : Set (QueueState 2 5)) := by
      ext q; simp
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π₀ _), Finset.sum_filter]
    have hcongr : (∑ q : QueueState 2 5,
          if minQueueLen q < 5 then (π₀ {q}).toReal else 0) =
        ∑ q : QueueState 2 5, if min (q 0 : ℕ) (q 1 : ℕ) < 5 then pi q else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hmin_eq q, ← Measure.real_def, hπ₀_real q]
    rw [hcongr]
    dsimp only [pi]
    rw [e4_sum_equiv (fun i j ↦ if min (i : ℕ) (j : ℕ) < 5 then
      (e4Weight i.val j.val : ℝ) / (e4TotalWeight : ℝ) else 0)]
    simp_rw [hite_div, ← Finset.sum_div]
    congr 1
    have hnat : (∑ i : Fin 6, ∑ j : Fin 6,
        if min i.val j.val < 5 then e4Weight i.val j.val else 0) = e4NonFullNum :=
      sum_fin_six_nat_prod (fun i j ↦ if min i j < 5 then e4Weight i j else 0)
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    exact hcast
  have hpWBar : nonBlockedWaitProb π₀ = (e4PWBarNum : ℝ) / (e4TotalWeight : ℝ) := by
    rw [nonBlockedWaitProb_def]
    have hset : {q : QueueState 2 5 | 1 ≤ minQueueLen q ∧ minQueueLen q < 5} =
        ⋃ q ∈ Finset.univ.filter
          (fun q : QueueState 2 5 ↦ 1 ≤ minQueueLen q ∧ minQueueLen q < 5),
          ({q} : Set (QueueState 2 5)) := by
      ext q; simp
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π₀ _), Finset.sum_filter]
    have hcongr : (∑ q : QueueState 2 5,
          if 1 ≤ minQueueLen q ∧ minQueueLen q < 5 then (π₀ {q}).toReal else 0) =
        ∑ q : QueueState 2 5,
          if 1 ≤ min (q 0 : ℕ) (q 1 : ℕ) ∧ min (q 0 : ℕ) (q 1 : ℕ) < 5 then pi q else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hmin_eq q, ← Measure.real_def, hπ₀_real q]
    rw [hcongr]
    dsimp only [pi]
    rw [e4_sum_equiv (fun i j ↦
      if 1 ≤ min (i : ℕ) (j : ℕ) ∧ min (i : ℕ) (j : ℕ) < 5 then
        (e4Weight i.val j.val : ℝ) / (e4TotalWeight : ℝ) else 0)]
    simp_rw [hite_div, ← Finset.sum_div]
    congr 1
    have hnat : (∑ i : Fin 6, ∑ j : Fin 6,
        if 1 ≤ min i.val j.val ∧ min i.val j.val < 5 then
          e4Weight i.val j.val else 0) = e4PWBarNum :=
      sum_fin_six_nat_prod (fun i j ↦ if 1 ≤ min i j ∧ min i j < 5 then e4Weight i j else 0)
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    exact hcast
  have htot_pos : (0 : ℝ) < (e4TotalWeight : ℝ) := by dsimp only [e4TotalWeight]; norm_num
  have hpWBar_pos : 0 < nonBlockedWaitProb π₀ := by
    rw [hpWBar]; exact div_pos (by exact_mod_cast e4_pWBar_pos) htot_pos
  have hnonFull_pos : 0 < 1 - blockingProb π₀ := by
    rw [hnonFull]; exact div_pos (by exact_mod_cast e4_nonFull_pos) htot_pos
  have hineq_real : (e4WaitNum : ℝ) * (e4NonFullNum : ℝ) < (e4BusyNum : ℝ) * (e4PWBarNum : ℝ) := by
    exact_mod_cast e4_wait_lt_serv
  rw [expectedCondWaitTime_def, expectedServiceTime_def]
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) hpWBar_pos) (mul_pos (by norm_num) hnonFull_pos)]
  rw [hW, hB, hnonFull, hpWBar]
  calc (e4WaitNum : ℝ) / (e4TotalWeight : ℝ) *
        (1 / 10 * ((2 : ℕ) : ℝ) * ((e4NonFullNum : ℝ) / (e4TotalWeight : ℝ)))
      = ((e4WaitNum : ℝ) * (e4NonFullNum : ℝ)) *
          ((1 / 5 : ℝ) / ((e4TotalWeight : ℝ) * (e4TotalWeight : ℝ))) := by
        norm_num; ring
    _ < ((e4BusyNum : ℝ) * (e4PWBarNum : ℝ)) *
          ((1 / 5 : ℝ) / ((e4TotalWeight : ℝ) * (e4TotalWeight : ℝ))) :=
        mul_lt_mul_of_pos_right hineq_real (by positivity)
    _ = (e4BusyNum : ℝ) / (e4TotalWeight : ℝ) *
          (1 / 10 * ((2 : ℕ) : ℝ) * ((e4PWBarNum : ℝ) / (e4TotalWeight : ℝ))) := by
        norm_num; ring

end ErratumCondWaitTime

end Papers.arxiv_2509_23918

end
