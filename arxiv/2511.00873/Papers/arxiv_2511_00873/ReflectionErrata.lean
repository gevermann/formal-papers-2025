module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.TandemNetwork

/-!
# Reflection and Stationary-Supremum Discrepancies (`\eqref{eq:17}`, `\eqref{eq:15}`)

Concrete counterexamples on `tandemNet` under `tandemMeasure` and general repaired inequalities
for Section 3 (`\label{sec:aux-results}`) of A. Puhalskii, *"On tightness and exponential tightness
in generalised Jackson networks"* (`arXiv:2511.00873`):

1. **Counterexamples to `\eqref{eq:17}` and `\eqref{eq:15}`**: `counterexample_eq17` and
   `counterexample_eq15` (over `[0, 1]`), together with their two-sided real-line versions
   `counterexample_eq17_twoSided` and `counterexample_eq15_twoSided` (over `Set.Iic 1`), show that
   moving $\hat{P} = (I - P^\top)^{-1}$ inside the pathwise supremum fails on `tandemNet` at
   $t = 1$ with probability $9/10$.
2. **Counterexample to `\eqref{eq:23}`**: `tandemCenteredQTwoSided` constructs the stationary
   two-sided extension of `tandemNet`, and `counterexample_eq23` shows that at $u = (1, 3/2)$ the
   right-hand side of `\eqref{eq:23}` is at most $1/15$ while
   $\mathbf{P}(\hat{Q}(0) \ge u) \ge 1/8$.
3. **Repaired matrix--supremum bounds**: `idleness_le_resolvent_sup_repaired` and
   `hatQ_le_resolvent_sup_repaired` keep $\hat{P}$ outside the coordinatewise supremum to obtain
   valid pathwise upper bounds for every stationary subcritical GJN.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

private lemma QVec_apply_refl {K : ℕ} {Ω : Type*} (net : GeneralizedJacksonNetwork K Ω)
    (t : ℝ≥0) (ω : Ω) (k : Fin K) : net.QVec t ω k = (net.Q k t ω : ℝ) := rfl

private lemma reichWorkload1_tandem_zero_le {x₁ x₂ : ℝ} (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 28) :
    reichWorkload1 (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 x₁ x₂ 0 ≤ 3 / 8 := by
  rcases reichWorkload1_eq_zero_or_exists (d₀ := (3 / 4 : ℝ)) (d₁ := (3 / 8 : ℝ))
      (p₂ := (30 : ℝ)) (by norm_num) 2 x₁ x₂ 0 with h0 | ⟨u, hu0, hEq⟩
  · rw [h0]; norm_num
  · rw [hEq]
    by_cases h2 : 2 ≤ 0 - u
    · refine (workVal_nonpos_of_horizon_le (by norm_num) (by norm_num) (by norm_num) ?_).trans
        (by norm_num)
      linarith
    · push Not at h2
      have hfl : ⌊(0 - x₂) / 30⌋ = -1 :=
        floor_neg_div_eq_neg_one (by norm_num) ⟨hx₂.1, by linarith [hx₂.2]⟩
      have hce : 0 ≤ ⌈(u - x₂) / 30⌉ := by
        by_contra hlt
        have h1 : ⌈(u - x₂) / 30⌉ ≤ -1 := by omega
        have h2' : (u - x₂) / 30 ≤ ((-1 : ℤ) : ℝ) := Int.ceil_le.mp h1
        push_cast at h2'
        linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 30)).mp h2', hx₂.2]
      have hcl_neg : closedCount x₂ 30 u 0 ≤ 0 := by
        rw [closedCount_def, hfl]; omega
      have hcl_nn := closedCount_nonneg (c := x₂) (p := 30) (by norm_num) hu0
      have hcl30 : closedCount x₂ 30 u 0 = 0 := le_antisymm hcl_neg hcl_nn
      have hcl0 := closedCount_le_sub_div_add_one (c := x₁ + 3 / 4) (p := 1) (u := u) (t := 0)
        one_pos
      simp only [div_one] at hcl0
      rw [workVal_def, M1_def, hcl30]; push_cast; linarith

private lemma centeredQ_zero_eq_Q {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} (hnet : IsStationarySubcriticalGJN net P)
    (k : Fin K) (ω : Ω) : net.centeredQ P k 0 ω = (net.Q k 0 ω : ℝ) := by
  have hcons : (net.Q k 0 ω : ℝ) + (net.S k 0 ω : ℝ) =
      (net.Q k 0 ω : ℝ) + (net.A k 0 ω : ℝ) + ∑ l : Fin K, (net.Phi l k (net.S l 0 ω) ω : ℝ) := by
    simpa [GeneralizedJacksonNetwork.D_apply] using
      (by exact_mod_cast hnet.conservation k 0 ω : (net.Q k 0 ω : ℝ) + (net.D k 0 ω : ℝ) =
        (net.Q k 0 ω : ℝ) + (net.A k 0 ω : ℝ) + ∑ l : Fin K, (net.Phi l k (net.D l 0 ω) ω : ℝ))
  simp only [GeneralizedJacksonNetwork.centeredQ_def, GeneralizedJacksonNetwork.centeredArr_apply,
    GeneralizedJacksonNetwork.centeredRoute_apply, GeneralizedJacksonNetwork.centeredDep_apply,
    GeneralizedJacksonNetwork.centeredServ_apply, GeneralizedJacksonNetwork.busyTime_zero,
    GeneralizedJacksonNetwork.D_apply, NNReal.coe_zero, mul_zero, sub_zero, Finset.sum_sub_distrib]
  linarith

private lemma QVec_eq_centeredQ {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} (hnet : IsStationarySubcriticalGJN net P)
    (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    (net.Q k t ω : ℝ) = net.centeredQ P k t ω -
      jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k * (t : ℝ) +
      ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l t ω) k := by
  have h := congr_fun (hnet.QVec_sub_QVec_eq 0 t ω) k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, QVec_apply_refl,
    net.netInputIncrement_zero_eq, centeredQ_zero_eq_Q hnet, NNReal.coe_zero, sub_zero,
    net.idleness_zero] at h
  linarith

private lemma hatQ_eq_centeredQ {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.hatQ P t ω k = ((net.routingMatrix P).jacksonResolv *ᵥ fun j ↦ net.centeredQ P j t ω) k -
      jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k * (t : ℝ) +
      net.idleness P k t ω := by
  have h := congr_fun (hnet.hatQ_sub_hatQ_eq 0 t ω) k
  rw [show (net.routingMatrix P).jacksonResolv *ᵥ net.netInputIncrement P 0 t ω =
      (net.routingMatrix P).jacksonResolv *ᵥ (fun j ↦ net.centeredQ P j t ω) - net.hatQ P 0 ω by
    rw [GeneralizedJacksonNetwork.hatQ_def, ← Matrix.mulVec_sub]; congr 1; ext j
    simp [net.netInputIncrement_zero_eq, centeredQ_zero_eq_Q hnet, QVec_apply_refl]] at h
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_zero, sub_zero,
    net.idleness_zero] at h
  linarith

private lemma tandem_idleness_one_one_pos {ω : ℝ × ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 28) :
    0 < tandemNet.idleness tandemMeasure 1 1 ω := by
  have hx2' : ω.2 ∈ Set.Ioo (0 : ℝ) 30 := ⟨by linarith [hω.2.1], by linarith [hω.2.2]⟩
  have hN1 : N1 (3 / 4 : ℝ) (30 : ℝ) ω.1 ω.2 0 1 = 1 := by
    rw [N1_def, openClosedCount_def, openClosedCount_def]; simp only [div_one]
    rw [floor_neg_div_eq_neg_one (by norm_num) hx2',
      show ⌊(1 - ω.2) / 30⌋ = -1 from Int.floor_eq_iff.mpr (by
        push_cast; exact ⟨(le_div_iff₀ (by norm_num : (0 : ℝ) < 30)).mpr (by linarith [hω.2.2]),
          (div_lt_iff₀ (by norm_num : (0 : ℝ) < 30)).mpr (by linarith [hω.2.1])⟩),
      show 1 - (ω.1 + 3 / 4) = (0 - (ω.1 + 3 / 4)) + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]
    ring
  have hB1_eq : (tandemNet.busyTime 1 1 ω : ℝ) =
      reichWorkload1 (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 ω.1 ω.2 0 + (3 / 8 : ℝ) -
      reichWorkload1 (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 ω.1 ω.2 1 := by
    have hint1 : IntervalIntegrable (fun s : ℝ ↦
        if 0 < reichWorkload1 (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 ω.1 ω.2 s then (1 : ℝ) else 0)
        volume 0 1 := intervalIntegrable_ind
      (measurableSet_lt measurable_const (measurable_reichWorkload1_time _ _ _ _ _ _)) 0 1
    have _ := hint1
    rw [GeneralizedJacksonNetwork.coe_busyTime]
    rw [intervalIntegral.integral_congr (g := fun s : ℝ ↦
        if 0 < reichWorkload1 (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 ω.1 ω.2 s then (1 : ℝ) else 0)
      fun s hs ↦ by
        rw [NNReal.coe_one, Set.uIcc_of_le zero_le_one] at hs
        simp only [tandemNet_def, genTandemNet_Q_eq, genTandemQ_def, genTandemQReal_one,
          normPhase_eq_self hω.1, normPhase_eq_self hx2', NNReal.coe_div, NNReal.coe_ofNat,
          Real.coe_toNNReal s hs.1, Nat.ceil_pos,
          div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 3 / 8)]]
    have hsk := reichWorkload1_skorohod (d₀ := (3 / 4 : ℝ)) (d₁ := (3 / 8 : ℝ)) (p₂ := (30 : ℝ))
      (M := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω.1 ω.2 0 1
      zero_le_one
    rw [hN1, Int.cast_one, mul_one] at hsk
    simp only [NNReal.coe_one]
    linarith
  have hB1 : (tandemNet.busyTime 1 1 ω : ℝ) ≤ 3 / 4 := by
    linarith [reichWorkload1_tandem_zero_le (x₁ := ω.1) ⟨by linarith [hω.2.1], hω.2.2⟩,
      reichWorkload1_nonneg (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 ω.1 ω.2 1]
  rw [GeneralizedJacksonNetwork.idleness_apply,
    show tandemNet.servRate tandemMeasure 1 = 8 / 3 by
      rw [tandemNet_def, tandemMeasure_def, genTandem_servRate_eq (by norm_num)]; norm_num]
  simp only [NNReal.coe_one]
  linarith

/-- Counterexample on `[0, 1]` to commuting $\hat{P} = (I - P^\top)^{-1}$ inside the pathwise
supremum: on `tandemNet` at $t = 1$ and every $\omega \in (0, 1) \times (1, 28)$ (probability
$9/10$), the inside-supremum bound is strictly smaller than $\varphi_1(1)$. -/
theorem counterexample_eq17 {ω : ℝ × ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 28) :
    max (⨆ s : Set.Icc (0 : ℝ≥0) 1,
      jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
        (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (s.1 : ℝ) -
        ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
          fun k ↦ tandemNet.centeredQ tandemMeasure k s.1 ω) 1) 0 <
    tandemNet.idleness tandemMeasure 1 1 ω := by
  have hnet := isStationarySubcriticalGJN_tandem
  have hphi_pos := tandem_idleness_one_one_pos hω
  have hsup_le : (⨆ s : Set.Icc (0 : ℝ≥0) 1,
      jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
        (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (s.1 : ℝ) -
        ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
          fun k ↦ tandemNet.centeredQ tandemMeasure k s.1 ω) 1) ≤
      tandemNet.idleness tandemMeasure 1 1 ω - 1 := ciSup_le fun s ↦ by
    linarith [hatQ_eq_centeredQ hnet s.1 ω 1,
      tandemNet.idleness_mono tandemMeasure (hnet.servRate_pos 1).le
        (hnet.Q_path_measurable 1 ω) s.2.2, tandem_hatQ_one_ge_one s.1 ω]
  exact max_lt (by linarith) hphi_pos

/-- Counterexample on `[0, 1]` to the stationary-supremum queue upper bound with $\hat{P}$ inside
the supremum: on `tandemNet` at $t = 1$ and every $\omega \in (0, 1) \times (1, 28)$, the second
coordinate is strictly larger than the inside-supremum expression. -/
theorem counterexample_eq15 {ω : ℝ × ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 28) :
    ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
      fun k ↦ tandemNet.centeredQ tandemMeasure k 1 ω) 1 -
      jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
        (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (1 : ℝ) +
      max (⨆ s : Set.Icc (0 : ℝ≥0) 1,
        jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
          (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (s.1 : ℝ) -
          ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
            fun k ↦ tandemNet.centeredQ tandemMeasure k s.1 ω) 1) 0 <
    tandemNet.hatQ tandemMeasure 1 ω 1 := by
  have heq := hatQ_eq_centeredQ isStationarySubcriticalGJN_tandem 1 ω 1
  simp only [NNReal.coe_one] at heq
  linarith [counterexample_eq17 hω]

/-- Two-sided stationary centered queue process $\overline{Q}_k(t)$ ($t \in \mathbb{R}$) for
`tandemNet`, agreeing with `tandemNet.centeredQ tandemMeasure k t ω` for all $t \ge 0$. -/
def tandemCenteredQTwoSided (k : Fin 2) (t : ℝ) (ω : ℝ × ℝ) : ℝ :=
  let x₁ := normPhase 1 ω.1; let x₂ := normPhase 30 ω.2
  let B0 := ∫ s in (0 : ℝ)..t, if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 0 s ω then (1 : ℝ) else 0
  let B1 := ∫ s in (0 : ℝ)..t, if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 s ω then (1 : ℝ) else 0
  let A0 := (openClosedCount x₁ 1 0 t : ℝ); let A1 := (openClosedCount x₂ 30 0 t : ℝ)
  let D0 := (openClosedCount (x₁ + 3 / 4) 1 0 t : ℝ)
  let D1 := (genTandemQReal (3 / 4) (3 / 8) 30 2 1 0 ω : ℝ) + A1 + D0 -
    (genTandemQReal (3 / 4) (3 / 8) 30 2 1 t ω : ℝ)
  if k = 0 then (genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω : ℝ) + (A0 - t) - (D0 - (4 / 3 : ℝ) * B0)
  else (genTandemQReal (3 / 4) (3 / 8) 30 2 1 0 ω : ℝ) + (A1 - (1 / 30 : ℝ) * t) +
    (D0 - (4 / 3 : ℝ) * B0) - (D1 - (8 / 3 : ℝ) * B1)

/-- For all $t \ge 0$, `tandemCenteredQTwoSided` agrees pointwise with
`tandemNet.centeredQ tandemMeasure`. -/
theorem tandemCenteredQTwoSided_of_nonneg (k : Fin 2) (t : ℝ≥0) (ω : ℝ × ℝ) :
    tandemCenteredQTwoSided k (t : ℝ) ω = tandemNet.centeredQ tandemMeasure k t ω := by
  have hB : ∀ j : Fin 2,
      (∫ s in (0 : ℝ)..(t : ℝ),
        if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 j s ω then (1 : ℝ) else 0) =
      (tandemNet.busyTime j t ω : ℝ) := fun j ↦ by
    rw [tandemNet.coe_busyTime j ω t]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      simp only [tandemNet_def, genTandemNet_Q_eq, genTandemQ_def, Real.coe_toNNReal s hs.1,
        NNReal.coe_div, NNReal.coe_ofNat]
  have hA0 : (openClosedCount (normPhase 1 ω.1) 1 0 (t : ℝ) : ℝ) = (tandemNet.A 0 t ω : ℝ) := by
    have h := genTandem_A_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0)) (p₂ := (30 : ℝ≥0))
      (by norm_num) 2 0 t ω
    simp only [↓reduceIte] at h
    exact_mod_cast (by
      rw [openClosedCount_def, floor_neg_div_eq_neg_one one_pos (normPhase_mem one_pos ω.1),
        div_one]
      exact (by omega : ⌊((t : ℝ) - normPhase 1 ω.1)⌋ - (-1 : ℤ) =
        ((genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).A 0 t ω : ℤ)))
  have hA1 : (openClosedCount (normPhase 30 ω.2) 30 0 (t : ℝ) : ℝ) = (tandemNet.A 1 t ω : ℝ) := by
    have h := genTandem_A_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0)) (p₂ := (30 : ℝ≥0))
      (by norm_num) 2 1 t ω
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, NNReal.coe_ofNat] at h
    exact_mod_cast (by
      rw [openClosedCount_def,
        floor_neg_div_eq_neg_one (by norm_num) (normPhase_mem (by norm_num) ω.2)]
      exact (by omega : ⌊((t : ℝ) - normPhase 30 ω.2) / 30⌋ - (-1 : ℤ) =
        ((genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).A 1 t ω : ℤ)))
  have hD0 : (openClosedCount (normPhase 1 ω.1 + 3 / 4) 1 0 (t : ℝ) : ℝ) =
      (tandemNet.D 0 t ω : ℝ) := by
    have hfl := genTandem_fl_sub0 (d₀ := 3 / 4) (d₁ := 3 / 8) (p₂ := 30) (by norm_num) (by norm_num)
      2 (t : ℝ) ω
    have hfl0 := genTandem_fl_sub0 (d₀ := 3 / 4) (d₁ := 3 / 8) (p₂ := 30) (by norm_num)
      (by norm_num) 2 0 ω
    have hA0Z : (tandemNet.A 0 t ω : ℤ) = openClosedCount (normPhase 1 ω.1) 1 0 (t : ℝ) := by
      exact_mod_cast hA0.symm
    have hcons : (genTandemQReal (3 / 4) (3 / 8) 30 2 0 (t : ℝ) ω : ℤ) + (tandemNet.D 0 t ω : ℤ) =
        (genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω : ℤ) + (tandemNet.A 0 t ω : ℤ) := by
      have h := isStationarySubcriticalGJN_tandem.conservation 0 t ω
      have hp : ∑ l : Fin 2, tandemNet.Phi l 0 (tandemNet.D l t ω) ω = 0 := by
        simp [GeneralizedJacksonNetwork.Phi_apply, tandemNet_def, genTandemNet_route]
      rw [hp, add_zero] at h
      exact_mod_cast h
    exact_mod_cast (by
      rw [openClosedCount_def] at hA0Z; rw [openClosedCount_def]
      simp only [div_one] at hA0Z ⊢
      rw [hfl, hfl0]; omega :
      openClosedCount (normPhase 1 ω.1 + 3 / 4) 1 0 (t : ℝ) = (tandemNet.D 0 t ω : ℤ))
  have hD1 : (genTandemQReal (3 / 4) (3 / 8) 30 2 1 0 ω : ℝ) + (tandemNet.A 1 t ω : ℝ) +
      (tandemNet.D 0 t ω : ℝ) - (genTandemQReal (3 / 4) (3 / 8) 30 2 1 (t : ℝ) ω : ℝ) =
      (tandemNet.D 1 t ω : ℝ) := by
    have hR : (tandemNet.Q 1 t ω : ℝ) + (tandemNet.D 1 t ω : ℝ) =
        (tandemNet.Q 1 0 ω : ℝ) + (tandemNet.A 1 t ω : ℝ) + (tandemNet.D 0 t ω : ℝ) := by
      have h := isStationarySubcriticalGJN_tandem.conservation 1 t ω
      have hp : ∑ l : Fin 2, tandemNet.Phi l 1 (tandemNet.D l t ω) ω = tandemNet.D 0 t ω := by
        simp [GeneralizedJacksonNetwork.Phi_apply, tandemNet_def, genTandemNet_route]
      rw [hp] at h
      exact_mod_cast h
    have hQ1 : ∀ s : ℝ≥0, (tandemNet.Q 1 s ω : ℝ) =
        (genTandemQReal (3 / 4) (3 / 8) 30 2 1 (s : ℝ) ω : ℝ) := fun _ ↦ rfl
    rw [hQ1 t, hQ1 0, NNReal.coe_zero] at hR
    linarith
  have hrm := genTandem_routingMatrix_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2
  have har := genTandem_arrRate_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2
  have hsr := genTandem_servRate_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2
  unfold tandemCenteredQTwoSided; dsimp only
  rw [hB 0, hB 1, hA0, hA1, hD0, hD1, GeneralizedJacksonNetwork.centeredQ_def]
  simp only [GeneralizedJacksonNetwork.centeredArr_apply,
    GeneralizedJacksonNetwork.centeredRoute_apply, GeneralizedJacksonNetwork.centeredDep_apply,
    GeneralizedJacksonNetwork.centeredServ_apply,
    show tandemNet.routingMatrix tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).routingMatrix
        (prodEqMeasure 1 30) from rfl,
    show tandemNet.arrRate tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).arrRate (prodEqMeasure 1 30) from rfl,
    show tandemNet.servRate tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).servRate
        (prodEqMeasure 1 30) from rfl,
    hrm, har, hsr, Fin.sum_univ_two, GeneralizedJacksonNetwork.Phi_apply,
    GeneralizedJacksonNetwork.D_apply]
  fin_cases k <;>
    simp [tandemNet_def, genTandemNet_Q_eq, genTandemQ_def, genTandemNet_route,
      show (0 : Fin 2) ≠ 1 by decide]

private lemma tandemCenteredQTwoSided_sum (s : ℝ) (ω : ℝ × ℝ) :
    ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
      fun k ↦ tandemCenteredQTwoSided k s ω) 1 =
      (genTandemQReal (3 / 4) (3 / 8) 30 2 0 s ω : ℝ) +
        (genTandemQReal (3 / 4) (3 / 8) 30 2 1 s ω : ℝ) -
        (31 / 30 : ℝ) * s + (8 / 3 : ℝ) * ∫ r in (0 : ℝ)..s,
          if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω then (1 : ℝ) else 0 := by
  have hres := (genTandem_routing_props (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2).2
  rw [show tandemNet.routingMatrix tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).routingMatrix
        (prodEqMeasure 1 30) from rfl, hres]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    show (1 : Fin 2) ≠ 0 by decide, false_and, ↓reduceIte, one_mul]
  have hQ0_cons : (openClosedCount (normPhase 1 ω.1) 1 0 s : ℝ) -
      (openClosedCount (normPhase 1 ω.1 + 3 / 4) 1 0 s : ℝ) =
      (genTandemQReal (3 / 4) (3 / 8) 30 2 0 s ω : ℝ) -
        (genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω : ℝ) := by
    have h0 := genTandem_fl_sub0 (d₀ := 3 / 4) (d₁ := 3 / 8) (p₂ := 30) (by norm_num) (by norm_num)
      2 0 ω
    have hs := genTandem_fl_sub0 (d₀ := 3 / 4) (d₁ := 3 / 8) (p₂ := 30) (by norm_num) (by norm_num)
      2 s ω
    exact_mod_cast (by
      rw [openClosedCount_def, openClosedCount_def]; simp only [div_one]; omega :
      openClosedCount (normPhase 1 ω.1) 1 0 s -
        openClosedCount (normPhase 1 ω.1 + 3 / 4) 1 0 s =
      (genTandemQReal (3 / 4) (3 / 8) 30 2 0 s ω : ℤ) -
        (genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω : ℤ))
  dsimp only [tandemCenteredQTwoSided]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  linarith

private lemma tandem_hatNu1_eq :
    jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
      (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 = 49 / 30 := by
  have hrm := genTandem_routingMatrix_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2
  have hres := (genTandem_routing_props (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2).2
  have har := genTandem_arrRate_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2
  have hsr := genTandem_servRate_eq (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2
  rw [jacksonEffectiveDrift_def, jacksonDrift_def,
    show tandemNet.routingMatrix tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).routingMatrix
        (prodEqMeasure 1 30) from rfl,
    show tandemNet.arrRate tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).arrRate (prodEqMeasure 1 30) from rfl,
    show tandemNet.servRate tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).servRate
        (prodEqMeasure 1 30) from rfl,
    hres, hrm]
  simp [har, hsr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap]
  norm_num

/-- Two-sided counterexample over `s ≤ 1` (`Set.Iic 1`) to commuting $\hat{P}$ inside the
pathwise supremum: on the two-sided stationary extension `tandemCenteredQTwoSided` of `tandemNet`
at $t = 1$ and every $\omega \in (0, 1) \times (1, 28)$, the inside-supremum bound lies strictly
below $\varphi_1(1)$. -/
theorem counterexample_eq17_twoSided {ω : ℝ × ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 28) :
    max (⨆ s : Set.Iic (1 : ℝ),
      jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
        (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (s.1 : ℝ) -
        ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
          fun k ↦ tandemCenteredQTwoSided k s.1 ω) 1) 0 <
    tandemNet.idleness tandemMeasure 1 1 ω := by
  have hphi_pos := tandem_idleness_one_one_pos hω
  have hint_fn : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ ↦
      if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω then (1 : ℝ) else 0) volume a b :=
    fun a b ↦ intervalIntegrable_ind (by
      rw [show {r : ℝ | 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω} =
          {r : ℝ | 0 < reichWorkload1 (3 / 4) (3 / 8) 30 2
            (normPhase 1 ω.1) (normPhase 30 ω.2) r} by
        ext r; simp [genTandemQReal_one, Nat.ceil_pos,
          div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 3 / 8)]]
      exact measurableSet_lt measurable_const (measurable_reichWorkload1_time _ _ _ _ _ _)) a b
  have hB1_eq : (∫ r in (0 : ℝ)..(1 : ℝ),
      if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω then (1 : ℝ) else 0) =
      (tandemNet.busyTime 1 1 ω : ℝ) := by
    rw [tandemNet.coe_busyTime 1 ω 1]
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hr
      simp [tandemNet_def, genTandemNet_Q_eq, genTandemQ_def, Real.coe_toNNReal r hr.1]
  have hsup_le : (⨆ s : Set.Iic (1 : ℝ),
      jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
        (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (s.1 : ℝ) -
        ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
          fun k ↦ tandemCenteredQTwoSided k s.1 ω) 1) ≤
      tandemNet.idleness tandemMeasure 1 1 ω - 1 := ciSup_le fun ⟨s, hs⟩ ↦ by
    have hdiff_le : (∫ r in (0 : ℝ)..(1 : ℝ),
          if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω then (1 : ℝ) else 0) -
        (∫ r in (0 : ℝ)..s,
          if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω then (1 : ℝ) else 0) ≤ 1 - s := by
      rw [sub_eq_neg_add, ← intervalIntegral.integral_symm,
        intervalIntegral.integral_add_adjacent_intervals (hint_fn s 0) (hint_fn 0 1)]
      exact (intervalIntegral.integral_mono_on hs (hint_fn s 1)
        (intervalIntegrable_const (c := (1 : ℝ)))
        fun _ _ ↦ by split_ifs <;> norm_num).trans_eq (by simp)
    have hphi_eq : tandemNet.idleness tandemMeasure 1 1 ω =
        (8 / 3 : ℝ) * (1 - (tandemNet.busyTime 1 1 ω : ℝ)) := by
      rw [GeneralizedJacksonNetwork.idleness_apply,
        show tandemNet.servRate tandemMeasure 1 = 8 / 3 by
          rw [tandemNet_def, tandemMeasure_def, genTandem_servRate_eq (by norm_num)]; norm_num,
        NNReal.coe_one]
    rw [tandem_hatNu1_eq, tandemCenteredQTwoSided_sum s ω]
    linarith [tandem_Qsum_ge_one_real s ω]
  exact max_lt (by linarith) hphi_pos

/-- Two-sided counterexample over `s ≤ 1` (`Set.Iic 1`) to the stationary-supremum queue upper
bound with $\hat{P}$ inside the supremum: on `tandemNet` at $t = 1$ and every
$\omega \in (0, 1) \times (1, 28)$, the second coordinate strictly exceeds the two-sided
inside-supremum bound. -/
theorem counterexample_eq15_twoSided {ω : ℝ × ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 28) :
    ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
      fun k ↦ tandemCenteredQTwoSided k 1 ω) 1 -
      jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
        (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (1 : ℝ) +
      max (⨆ s : Set.Iic (1 : ℝ),
        jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
          (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure) 1 * (s.1 : ℝ) -
          ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
            fun k ↦ tandemCenteredQTwoSided k s.1 ω) 1) 0 <
    tandemNet.hatQ tandemMeasure 1 ω 1 := by
  have heq := hatQ_eq_centeredQ isStationarySubcriticalGJN_tandem 1 ω 1
  simp only [NNReal.coe_one] at heq
  have hagree : ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
      fun k ↦ tandemCenteredQTwoSided k 1 ω) 1 =
      ((tandemNet.routingMatrix tandemMeasure).jacksonResolv *ᵥ
        fun k ↦ tandemNet.centeredQ tandemMeasure k 1 ω) 1 := by
    congr 1; ext k; simpa using tandemCenteredQTwoSided_of_nonneg k 1 ω
  rw [hagree]
  linarith [counterexample_eq17_twoSided hω]

/-- Counterexample to the stationary infinite-horizon tail bound with $\hat{P}$ inside the
supremum: on the two-sided stationary extension of `tandemNet` at $u = (1, 3/2)$, the
inside-supremum tail probability is at most $1/15$, whereas $\mathbf{P}(\hat{Q}(0) \ge u) \ge 1/8$.
-/
theorem counterexample_eq23 :
    let u : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 3 / 2
    let hatP := (tandemNet.routingMatrix tandemMeasure).jacksonResolv
    let hatNu := jacksonEffectiveDrift (tandemNet.routingMatrix tandemMeasure)
      (tandemNet.arrRate tandemMeasure) (tandemNet.servRate tandemMeasure)
    tandemMeasure.real {ω | ∀ k : Fin 2, u k ≤
      ⨆ s : ℝ≥0, (hatP *ᵥ fun j ↦
        tandemCenteredQTwoSided j 0 ω - tandemCenteredQTwoSided j (-(s : ℝ)) ω) k -
          hatNu k * (s : ℝ)} <
    tandemMeasure.real {ω | ∀ k : Fin 2, u k ≤ tandemNet.hatQ tandemMeasure 0 ω k} := by
  intro u hatP hatNu
  have hsup_bd : ∀ ω : ℝ × ℝ, (⨆ s : ℝ≥0, (hatP *ᵥ fun j ↦
        tandemCenteredQTwoSided j 0 ω - tandemCenteredQTwoSided j (-(s : ℝ)) ω) 1 -
          hatNu 1 * (s : ℝ)) ≤
      (genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω : ℝ) +
        (genTandemQReal (3 / 4) (3 / 8) 30 2 1 0 ω : ℝ) - 1 :=
    fun ω ↦ ciSup_le fun s ↦ by
      have hB1_ge : -(s : ℝ) ≤
          ∫ r in (0 : ℝ)..(-(s : ℝ)),
            if 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω then (1 : ℝ) else 0 := by
        rw [intervalIntegral.integral_symm, neg_le_neg_iff]
        have hint := intervalIntegrable_ind (f := fun r : ℝ ↦
            0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω) (by
          rw [show {r : ℝ | 0 < genTandemQReal (3 / 4) (3 / 8) 30 2 1 r ω} =
              {r : ℝ | 0 < reichWorkload1 (3 / 4) (3 / 8) 30 2
                (normPhase 1 ω.1) (normPhase 30 ω.2) r} by
            ext r; simp [genTandemQReal_one, Nat.ceil_pos,
              div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 3 / 8)]]
          exact measurableSet_lt measurable_const (measurable_reichWorkload1_time _ _ _ _ _ _))
          (-(s : ℝ)) 0
        exact (intervalIntegral.integral_mono_on (by linarith [s.coe_nonneg]) hint
          (intervalIntegrable_const (c := (1 : ℝ))) fun _ _ ↦ by split_ifs <;> norm_num).trans
          (by simp)
      have hmv : (hatP *ᵥ fun j ↦
          tandemCenteredQTwoSided j 0 ω - tandemCenteredQTwoSided j (-(s : ℝ)) ω) 1 =
          (hatP *ᵥ fun j ↦ tandemCenteredQTwoSided j 0 ω) 1 -
            (hatP *ᵥ fun j ↦ tandemCenteredQTwoSided j (-(s : ℝ)) ω) 1 := by
        rw [show (fun j ↦ tandemCenteredQTwoSided j 0 ω -
              tandemCenteredQTwoSided j (-(s : ℝ)) ω) =
            (fun j ↦ tandemCenteredQTwoSided j 0 ω) -
              (fun j ↦ tandemCenteredQTwoSided j (-(s : ℝ)) ω) from rfl,
          Matrix.mulVec_sub]
        rfl
      have h0 := tandemCenteredQTwoSided_sum 0 ω
      have hs := tandemCenteredQTwoSided_sum (-(s : ℝ)) ω
      simp only [intervalIntegral.integral_same, mul_zero, sub_zero, add_zero] at h0
      rw [hmv, h0, hs, show hatNu 1 = 49 / 30 from tandem_hatNu1_eq]
      linarith [tandem_Qsum_ge_one_real (-(s : ℝ)) ω]
  have hsub_lhs : {ω | ∀ k : Fin 2, u k ≤
      ⨆ s : ℝ≥0, (hatP *ᵥ fun j ↦
        tandemCenteredQTwoSided j 0 ω - tandemCenteredQTwoSided j (-(s : ℝ)) ω) k -
          hatNu k * (s : ℝ)} ⊆ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 28)ᶜ := fun ω hmem hgood ↦ by
    have h1 := (hmem 1).trans (hsup_bd ω)
    simp only [u, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
    have h0 : (genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω : ℝ) ≤ 1 := by
      exact_mod_cast (by rw [genTandemQReal_zero]; split_ifs <;> omega :
        genTandemQReal (3 / 4) (3 / 8) 30 2 0 0 ω ≤ 1)
    have hq1 : (genTandemQReal (3 / 4) (3 / 8) 30 2 1 0 ω : ℝ) ≤ 1 := by
      exact_mod_cast (show genTandemQReal (3 / 4) (3 / 8) 30 2 1 0 ω ≤ 1 by
        rw [genTandemQReal_one, normPhase_eq_self hgood.1,
          normPhase_eq_self (show ω.2 ∈ Set.Ioo (0 : ℝ) 30 from
            ⟨hgood.2.1, by linarith [hgood.2.2]⟩)]
        exact Nat.ceil_le.mpr (by linarith [reichWorkload1_tandem_zero_le (x₁ := ω.1) hgood.2]))
    linarith
  have hlhs_le : tandemMeasure.real {ω | ∀ k : Fin 2, u k ≤
      ⨆ s : ℝ≥0, (hatP *ᵥ fun j ↦
        tandemCenteredQTwoSided j 0 ω - tandemCenteredQTwoSided j (-(s : ℝ)) ω) k -
          hatNu k * (s : ℝ)} ≤ 1 / 15 :=
    (measureReal_mono hsub_lhs).trans <| by
      rw [probReal_compl_eq_one_sub (measurableSet_Ioo.prod measurableSet_Ioo), measureReal_def,
        tandemMeasure_def, show (1 : ℝ) = ((1 : ℝ≥0) : ℝ) by norm_num,
        prodEqMeasure_Ioo_prod one_pos (by norm_num) le_rfl le_rfl le_rfl (by norm_num)]
      norm_num
  have hrhs_ge : (1 / 8 : ℝ) ≤
      tandemMeasure.real {ω | ∀ k : Fin 2, u k ≤ tandemNet.hatQ tandemMeasure 0 ω k} := by
    have hrect : (1 / 8 : ℝ) ≤
        tandemMeasure.real (Set.Ioo (7 / 8 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 30) := by
      rw [measureReal_def, tandemMeasure_def, show (1 : ℝ) = ((1 : ℝ≥0) : ℝ) by norm_num,
        show (30 : ℝ) = ((30 : ℝ≥0) : ℝ) by norm_num,
        prodEqMeasure_Ioo_prod one_pos (by norm_num) (by norm_num) le_rfl le_rfl le_rfl]
      norm_num
    refine hrect.trans (measureReal_mono fun ω hω k ↦ ?_)
    obtain ⟨hq0, hq1⟩ := tandem_both_pos_on_Ioo hω
    have h0R : (1 : ℝ) ≤ (tandemNet.Q 0 0 ω : ℝ) := by exact_mod_cast hq0
    have h1R : (1 : ℝ) ≤ (tandemNet.Q 1 0 ω : ℝ) := by exact_mod_cast hq1
    have hres := (genTandem_routing_props (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
      (p₂ := (30 : ℝ≥0)) (by norm_num) 2).2
    rw [GeneralizedJacksonNetwork.hatQ_def, show tandemNet.routingMatrix tandemMeasure =
      (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).routingMatrix
        (prodEqMeasure 1 30) from rfl, hres]
    fin_cases k <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, QVec_apply_refl] <;> linarith
  linarith

/-- Repaired matrix--supremum idleness bound: keeping the nonnegative resolvent
$\hat{P} = (I - P^\top)^{-1}$ outside the coordinatewise pathwise supremum yields a valid
pathwise upper bound on cumulative scaled idleness for every stationary subcritical GJN. -/
theorem idleness_le_resolvent_sup_repaired {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.idleness P k t ω ≤
      ((net.routingMatrix P).jacksonResolv *ᵥ fun j ↦
        max (⨆ s : Set.Icc (0 : ℝ≥0) t,
          jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) j * (s.1 : ℝ) -
            net.centeredQ P j s.1 ω) 0) k := by
  let ν := jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P)
  let M : Fin K → ℝ := fun j ↦
    max (⨆ s : Set.Icc (0 : ℝ≥0) t, ν j * (s.1 : ℝ) - net.centeredQ P j s.1 ω) 0
  have hphi_nn : ∀ l (s : ℝ≥0), 0 ≤ net.idleness P l s ω := fun l s ↦
    mul_nonneg (hnet.servRate_pos l).le
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (net.busyTime_le (hnet.Q_path_measurable l ω) s)))
  have hstep : ∀ j : Fin K,
      ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l t ω) j ≤ M j := fun j ↦ by
    have hcoord : ∀ s : ℝ≥0, ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l s ω) j =
        net.idleness P j s ω - ∑ l : Fin K, net.routingMatrix P l j * net.idleness P l s ω :=
      fun s ↦ by simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rcases eq_or_lt_of_le (hphi_nn j t) with h0 | hpos
    · rw [hcoord t, ← h0, zero_sub]
      exact (neg_nonpos.mpr (Finset.sum_nonneg fun l _ ↦
        mul_nonneg (hnet.isSubstochasticRouting.nonneg l j) (hphi_nn l t))).trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      have hbdd : BddAbove (Set.range fun s : Set.Icc (0 : ℝ≥0) t ↦
          ν j * (s.1 : ℝ) - net.centeredQ P j s.1 ω) := ⟨net.idleness P j t ω, by
        rintro _ ⟨s, rfl⟩; have hq := QVec_eq_centeredQ hnet s.1 ω j; rw [hcoord s.1] at hq
        have : 0 ≤ ∑ l : Fin K, net.routingMatrix P l j * net.idleness P l s.1 ω :=
          Finset.sum_nonneg fun l _ ↦
            mul_nonneg (hnet.isSubstochasticRouting.nonneg l j) (hphi_nn l s.1)
        linarith [Nat.cast_nonneg (α := ℝ) (net.Q j s.1 ω),
          net.idleness_mono P (hnet.servRate_pos j).le (hnet.Q_path_measurable j ω) s.2.2]⟩
      let Z : Set ℝ := {r : ℝ | r ∈ Set.Icc (0 : ℝ) (t : ℝ) ∧ net.Q j r.toNNReal ω = 0}
      have hno_z : ∀ a : ℝ≥0, a ≤ t → (∀ r ∈ Set.Ioc (a : ℝ) (t : ℝ), net.Q j r.toNNReal ω ≠ 0) →
          net.idleness P j t ω = net.idleness P j a ω := fun a hat hnz ↦ by
        have hsub := net.idleness_sub_eq_integral P (hnet.Q_path_measurable j ω) a t
        rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hat),
          setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [hnz r hr], mul_zero] at hsub
        linarith
      have hZ_ne : Z.Nonempty := by
        by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
        have := hno_z 0 zero_le fun r hr hq ↦ by
          have : r ∈ Z := ⟨⟨hr.1.le, hr.2⟩, hq⟩; rw [hne] at this; exact this
        rw [net.idleness_zero] at this; linarith
      have hZ_bdd : BddAbove Z := ⟨(t : ℝ), fun _ hr ↦ hr.1.2⟩
      set rStar : ℝ := sSup Z; set tStar : ℝ≥0 := rStar.toNNReal
      have hr0 : 0 ≤ rStar := by obtain ⟨r, hr⟩ := hZ_ne; exact hr.1.1.trans (le_csSup hZ_bdd hr)
      have htStar_coe : (tStar : ℝ) = rStar := Real.coe_toNNReal rStar hr0
      have htStar_le : tStar ≤ t :=
        NNReal.coe_le_coe.mp (htStar_coe ▸ csSup_le hZ_ne fun _ hr ↦ hr.1.2)
      have hphi_eq : net.idleness P j t ω = net.idleness P j tStar ω :=
        hno_z tStar htStar_le fun r hr hq ↦ by
          have : r ≤ rStar := le_csSup hZ_bdd ⟨⟨hr0.trans (htStar_coe ▸ hr.1.le), hr.2⟩, hq⟩
          linarith [hr.1, htStar_coe]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hmu_pos := hnet.servRate_pos j
      obtain ⟨r, hrZ, hlt⟩ := exists_lt_of_lt_csSup hZ_ne
        (show rStar - ε / net.servRate P j < rStar by linarith [div_pos hε hmu_pos])
      set s : ℝ≥0 := r.toNNReal; have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hrZ.1.1
      have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨zero_le, NNReal.coe_le_coe.mp (hs_coe ▸ hrZ.1.2)⟩
      have hq_s := QVec_eq_centeredQ hnet s ω j; rw [hrZ.2, Nat.cast_zero, hcoord s] at hq_s
      have hsum_le : ∑ l : Fin K, net.routingMatrix P l j * net.idleness P l s ω ≤
          ∑ l : Fin K, net.routingMatrix P l j * net.idleness P l t ω :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (net.idleness_mono P (hnet.servRate_pos l).le (hnet.Q_path_measurable l ω) hs_mem.2)
          (hnet.isSubstochasticRouting.nonneg l j)
      have hB_le : (net.busyTime j s ω : ℝ) ≤ (net.busyTime j tStar ω : ℝ) :=
        NNReal.coe_le_coe.mpr (net.busyTime_mono (hnet.Q_path_measurable j ω)
          (NNReal.coe_le_coe.mp (by rw [hs_coe, htStar_coe]; exact le_csSup hZ_bdd hrZ)))
      have hphi_lip : net.idleness P j tStar ω - net.idleness P j s ω ≤
          net.servRate P j * (rStar - r) := by
        simp only [GeneralizedJacksonNetwork.idleness_apply, hs_coe, htStar_coe]; nlinarith
      have : net.servRate P j * (rStar - r) ≤ ε := ((lt_div_iff₀' hmu_pos).mp (by linarith)).le
      have := le_ciSup hbdd ⟨s, hs_mem⟩; rw [hcoord t, hphi_eq]; linarith
  calc net.idleness P k t ω
      = ((net.routingMatrix P).jacksonResolv *ᵥ
          ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l t ω)) k := by
        rw [Matrix.mulVec_mulVec, hnet.isSubstochasticRouting.jacksonResolv_mul_one_sub_transpose,
          Matrix.one_mulVec]
    _ ≤ ((net.routingMatrix P).jacksonResolv *ᵥ M) k := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hstep j) (hnet.isSubstochasticRouting.jacksonResolv_nonneg k j)

/-- Repaired stationary-supremum resolvent queue bound: combining `hatQ_eq_centeredQ` with
`idleness_le_resolvent_sup_repaired` yields a valid pathwise upper bound on $\hat{Q}_k(t)$ with
$\hat{P}$ outside the coordinatewise supremum. -/
theorem hatQ_le_resolvent_sup_repaired {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.hatQ P t ω k ≤
      ((net.routingMatrix P).jacksonResolv *ᵥ fun j ↦ net.centeredQ P j t ω) k -
        jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k * (t : ℝ) +
        ((net.routingMatrix P).jacksonResolv *ᵥ fun j ↦
          max (⨆ s : Set.Icc (0 : ℝ≥0) t,
            jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) j * (s.1 : ℝ) -
              net.centeredQ P j s.1 ω) 0) k := by
  linarith [hatQ_eq_centeredQ hnet t ω k, idleness_le_resolvent_sup_repaired hnet k t ω]

end Papers.arxiv_2511_00873
