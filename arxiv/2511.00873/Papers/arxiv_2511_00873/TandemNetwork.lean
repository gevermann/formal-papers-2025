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

public import Papers.arxiv_2511_00873.Model
public import Papers.arxiv_2511_00873.TandemWorkload

/-!
# Concrete Stationary Subcritical Tandem Generalised Jackson Networks

This module constructs the parameterized $2$-station deterministic tandem network `genTandemNet`
and proves `isStationarySubcriticalGJN_genTandem`, establishing that every subcritical parameter
tuple `(d₀, d₁, p₂)` yields a genuine $2$-station `IsStationarySubcriticalGJN` instance on
`prodEqMeasure 1 p₂`. Specializing to `(d₀, d₁, p₂) = (3/4, 3/8, 30)` gives the non-degenerate
counterexample network `tandemNet` under `tandemMeasure` used in `ReflectionErrata`.

## Main declarations

* `genTandemQReal`, `genTandemQ`, `genTandemV`, `genTandemNet`: parameterized $2$-station
  deterministic tandem generalised Jackson network.
* `isStationarySubcriticalGJN_genTandem`: proof that `genTandemNet` is a stationary subcritical
  GJN on `prodEqMeasure 1 p₂`.
* `tandemMeasure`, `tandemNet`, `isStationarySubcriticalGJN_tandem`: specialization to
  $\xi_0 = 1$, $\xi_1 = 30$, $\eta_0 = 3/4$, $\eta_1 = 3/8$.
* `tandem_nondegenerate`, `tandem_hatQ_one_ge_one`: positive joint occupancy probability
  ($\ge 1/8$) and uniform lower bound $\hat{Q}_1(t) \ge 1$.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

private lemma QVec_apply_tandem {K : ℕ} {Ω : Type*} (net : GeneralizedJacksonNetwork K Ω)
    (t : ℝ≥0) (ω : Ω) (k : Fin K) : net.QVec t ω k = (net.Q k t ω : ℝ) := rfl

private lemma isSubstochastic_and_resolv_tandem {P U : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1) (hU : ∀ i j, 0 ≤ U i j)
    (hinv : (1 - P) * U = 1) : P.IsSubstochasticRouting ∧ P.jacksonResolv = Uᵀ := by
  refine ⟨⟨hP, hrow, realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hP hinv hU⟩, ?_⟩
  rw [Matrix.jacksonResolv_def]
  exact Matrix.inv_eq_left_inv <| by
    simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] using
      congr_arg Matrix.transpose hinv

private lemma iIndepFun_const_family {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ι → α) :
    iIndepFun (fun i (_ : Ω) ↦ c i) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, c i ∈ sets i
  · rw [show (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ by ext; simpa using h,
      measure_univ, Finset.prod_congr rfl fun i hi ↦ by
        rw [show (fun _ : Ω ↦ c i) ⁻¹' sets i = Set.univ by ext; simp [h i hi], measure_univ],
      Finset.prod_const_one]
  · push Not at h
    obtain ⟨i₀, hi₀, hc⟩ := h
    rw [show (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = ∅ by
        ext; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun hall ↦ hc (hall i₀ hi₀), measure_empty,
      (Finset.prod_eq_zero (f := fun i ↦ μ ((fun _ : Ω ↦ c i) ⁻¹' sets i)) hi₀ (by
        rw [show (fun _ : Ω ↦ c i₀) ⁻¹' sets i₀ = ∅ by ext; simp [hc], measure_empty])).symm]

private lemma arrival_delayed_const {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω} {v₀ d : ℝ≥0}
    (h0 : T 0 ω = v₀) (hs : ∀ i, T (i + 1) ω = d) :
    ∀ n : ℕ, arrival T (n + 1) ω = v₀ + (n : ℝ≥0) * d := fun n ↦ by
  induction n with
  | zero => simp [arrival_def, h0]
  | succ n ih => rw [arrival_succ, ih, hs n]; push_cast; ring

private lemma renewalCountNat_delayed_const {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    {v₀ d t : ℝ≥0} (h0 : T 0 ω = v₀) (hs : ∀ i, T (i + 1) ω = d) (hd : 0 < d) {k : ℕ}
    (hlo : ∀ j, k = j + 1 → (v₀ : ℝ) + (j : ℝ) * (d : ℝ) ≤ (t : ℝ))
    (hhi : (t : ℝ) < (v₀ : ℝ) + (k : ℝ) * (d : ℝ)) : renewalCountNat T t ω = k := by
  have hne : Tendsto (fun n ↦ arrival T n ω) atTop atTop := (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_atTop_mono (fun n ↦ by rw [arrival_delayed_const h0 hs n]; exact le_add_self)
      (Tendsto.atTop_mul_const hd (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  rw [renewalCountNat_eq_iff hne]
  refine ⟨?_, by rw [arrival_delayed_const h0 hs k, ← NNReal.coe_lt_coe]; push_cast; exact hhi⟩
  rcases k with _ | j
  · simp
  · rw [arrival_delayed_const h0 hs j, ← NNReal.coe_le_coe]; push_cast; exact hlo j rfl

private def qWork (d : ℝ) (q : ℕ) (v : ℝ≥0) : ℝ :=
  if 0 < q then (v : ℝ) + ((q : ℝ) - 1) * d else 0

private lemma gd1_conservation_and_residual {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    {d : ℝ≥0} (hd : 0 < d) {q0 qt N : ℕ} {v0 vt B : ℝ≥0}
    (hT0 : T 0 ω = if 0 < q0 then v0 else d) (hTs : ∀ i, T (i + 1) ω = d)
    (hv0 : 0 < q0 → 0 < (v0 : ℝ) ∧ (v0 : ℝ) ≤ (d : ℝ))
    (hvt : 0 < qt → 0 < (vt : ℝ) ∧ (vt : ℝ) ≤ (d : ℝ))
    (hB : (B : ℝ) = qWork (d : ℝ) q0 v0 + (d : ℝ) * (N : ℝ) - qWork (d : ℝ) qt vt) :
    qt + renewalCountNat T B ω = q0 + N ∧
    (0 < qt → (vt : ℝ) = (arrival T (renewalCountNat T B ω + 1) ω : ℝ) - (B : ℝ)) := by
  set w0 : ℝ := (T 0 ω : ℝ)
  set wt : ℝ := if 0 < qt then (vt : ℝ) else (d : ℝ)
  have hdR : (0 : ℝ) < (d : ℝ) := hd
  have hw0 : 0 < w0 ∧ w0 ≤ (d : ℝ) := by by_cases h : 0 < q0 <;> simp [w0, hT0, h, hdR, hv0]
  have hwt : 0 < wt ∧ wt ≤ (d : ℝ) := by by_cases h : 0 < qt <;> simp [wt, h, hdR, hvt]
  have hlin : ∀ (q : ℕ) (v : ℝ≥0), qWork (d : ℝ) q v =
      (if 0 < q then (v : ℝ) else (d : ℝ)) + ((q : ℝ) - 1) * (d : ℝ) := fun q v ↦ by
    unfold qWork; by_cases h : 0 < q <;> [simp [h]; simp [show q = 0 by omega]]
  set m : ℤ := (q0 : ℤ) + (N : ℤ) - (qt : ℤ)
  have hBm : (B : ℝ) = w0 + (m : ℝ) * (d : ℝ) - wt := by
    rw [hB, hlin q0 v0, hlin qt vt,
      show (if 0 < q0 then (v0 : ℝ) else (d : ℝ)) = w0 by by_cases h : 0 < q0 <;> simp [w0, hT0, h]]
    push_cast [m]; ring
  have hm_nn : 0 ≤ m := by
    by_contra hneg; have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    nlinarith [B.coe_nonneg, hw0.2, hwt.1]
  set k : ℕ := m.toNat
  have hk : (k : ℤ) = m := Int.toNat_of_nonneg hm_nn
  have hkR : (k : ℝ) = (m : ℝ) := by exact_mod_cast hk
  have hcnt : renewalCountNat T B ω = k :=
    renewalCountNat_delayed_const rfl hTs hd
      (fun j hj ↦ by rw [hBm, ← hkR, hj]; push_cast; linarith [hwt.2])
      (by rw [hBm, ← hkR]; linarith [hwt.1])
  refine ⟨by omega, fun hqt ↦ ?_⟩
  rw [hcnt, arrival_delayed_const rfl hTs k]; push_cast
  rw [show (T 0 ω : ℝ) = w0 from rfl, hBm, ← hkR]; simp [wt, hqt]

section ParameterizedTandem

/-- Real-time stationary queue-length trajectory for the parameterized $2$-station tandem
network with deterministic service times `(d₀, d₁)` and exogenous periods `(1, p₂)`. -/
def genTandemQReal (d₀ d₁ p₂ : ℝ) (M : ℕ) (k : Fin 2) (t : ℝ) (ω : ℝ × ℝ) : ℕ :=
  if k = 0 then if Int.fract (t - normPhase 1 ω.1) < d₀ then 1 else 0
  else ⌈reichWorkload1 d₀ d₁ p₂ M (normPhase 1 ω.1) (normPhase p₂ ω.2) t / d₁⌉₊

/-- Definitional equation for `genTandemQReal`. -/
lemma genTandemQReal_def (d₀ d₁ p₂ : ℝ) (M : ℕ) (k : Fin 2) (t : ℝ) (ω : ℝ × ℝ) :
    genTandemQReal d₀ d₁ p₂ M k t ω =
      if k = 0 then if Int.fract (t - normPhase 1 ω.1) < d₀ then 1 else 0
      else ⌈reichWorkload1 d₀ d₁ p₂ M (normPhase 1 ω.1) (normPhase p₂ ω.2) t / d₁⌉₊ := rfl

/-- Station-0 evaluation of `genTandemQReal`. -/
lemma genTandemQReal_zero (d₀ d₁ p₂ : ℝ) (M : ℕ) (t : ℝ) (ω : ℝ × ℝ) :
    genTandemQReal d₀ d₁ p₂ M 0 t ω =
      if Int.fract (t - normPhase 1 ω.1) < d₀ then 1 else 0 := rfl

/-- Station-1 evaluation of `genTandemQReal`. -/
lemma genTandemQReal_one (d₀ d₁ p₂ : ℝ) (M : ℕ) (t : ℝ) (ω : ℝ × ℝ) :
    genTandemQReal d₀ d₁ p₂ M 1 t ω =
      ⌈reichWorkload1 d₀ d₁ p₂ M (normPhase 1 ω.1) (normPhase p₂ ω.2) t / d₁⌉₊ := rfl

/-- Nonnegative-time queue-length trajectory for `genTandemNet`. -/
def genTandemQ (d₀ d₁ p₂ : ℝ) (M : ℕ) (k : Fin 2) (t : ℝ≥0) (ω : ℝ × ℝ) : ℕ :=
  genTandemQReal d₀ d₁ p₂ M k (t : ℝ) ω

/-- Definitional equation for `genTandemQ`. -/
lemma genTandemQ_def (d₀ d₁ p₂ : ℝ) (M : ℕ) (k : Fin 2) (t : ℝ≥0) (ω : ℝ × ℝ) :
    genTandemQ d₀ d₁ p₂ M k t ω = genTandemQReal d₀ d₁ p₂ M k (t : ℝ) ω := rfl

/-- Residual service-time trajectory for `genTandemNet`. -/
def genTandemV (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) (l : Fin 2) (t : ℝ≥0) (ω : ℝ × ℝ) : ℝ≥0 :=
  if l = 0 then
    if Int.fract ((t : ℝ) - normPhase 1 ω.1) < (d₀ : ℝ) then
      ((d₀ : ℝ) - Int.fract ((t : ℝ) - normPhase 1 ω.1)).toNNReal else 0
  else (reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
    (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (t : ℝ) -
      ((genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 t ω - 1 : ℕ) : ℝ) * (d₁ : ℝ)).toNNReal

/-- Definitional equation for `genTandemV`. -/
lemma genTandemV_def (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) (l : Fin 2) (t : ℝ≥0) (ω : ℝ × ℝ) :
    genTandemV d₀ d₁ p₂ M l t ω =
      if l = 0 then
        if Int.fract ((t : ℝ) - normPhase 1 ω.1) < (d₀ : ℝ) then
          ((d₀ : ℝ) - Int.fract ((t : ℝ) - normPhase 1 ω.1)).toNNReal else 0
      else (reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
        (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (t : ℝ) -
          ((genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 t ω - 1 : ℕ) : ℝ) * (d₁ : ℝ)).toNNReal :=
  rfl

/-- Parameterized $2$-station deterministic tandem generalised Jackson network on `ℝ × ℝ` with
exogenous interarrival gaps `(1, p₂)`, service times `(d₀, d₁)`, and routing `0 → 1 → exit`. -/
def genTandemNet (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) : GeneralizedJacksonNetwork 2 (ℝ × ℝ) where
  arrGap k i ω :=
    if k = 0 then (if i = 0 then (normPhase 1 ω.1).toNNReal else 1)
    else (if i = 0 then (normPhase (p₂ : ℝ) ω.2).toNNReal else p₂)
  servGap l i ω :=
    if i = 0 then (if 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l 0 ω
      then genTandemV d₀ d₁ p₂ M l 0 ω else if l = 0 then d₀ else d₁)
    else if l = 0 then d₀ else d₁
  freshEta l _ := if l = 0 then d₀ else d₁
  route l _ _ := if l = 0 then 2 else 0
  Q := genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
  V := genTandemV d₀ d₁ p₂ M

/-- Exogenous arrival gaps of `genTandemNet`. -/
lemma genTandemNet_arrGap (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) (k : Fin 2) (i : ℕ) (ω : ℝ × ℝ) :
    (genTandemNet d₀ d₁ p₂ M).arrGap k i ω =
      if k = 0 then (if i = 0 then (normPhase 1 ω.1).toNNReal else 1)
      else (if i = 0 then (normPhase (p₂ : ℝ) ω.2).toNNReal else p₂) := rfl

/-- Service gaps of `genTandemNet`. -/
lemma genTandemNet_servGap (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) (l : Fin 2) (i : ℕ) (ω : ℝ × ℝ) :
    (genTandemNet d₀ d₁ p₂ M).servGap l i ω =
      if i = 0 then (if 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l 0 ω
        then genTandemV d₀ d₁ p₂ M l 0 ω else if l = 0 then d₀ else d₁)
      else if l = 0 then d₀ else d₁ := rfl

/-- Routing indicators of `genTandemNet`. -/
lemma genTandemNet_route (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) (l : Fin 2) (i : ℕ) (ω : ℝ × ℝ) :
    (genTandemNet d₀ d₁ p₂ M).route l i ω = if l = 0 then 2 else 0 := rfl

/-- Queue-length process of `genTandemNet`. -/
lemma genTandemNet_Q_eq (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) :
    (genTandemNet d₀ d₁ p₂ M).Q = genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M := rfl

/-- Residual service-time process of `genTandemNet`. -/
lemma genTandemNet_V_eq (d₀ d₁ p₂ : ℝ≥0) (M : ℕ) :
    (genTandemNet d₀ d₁ p₂ M).V = genTandemV d₀ d₁ p₂ M := rfl

/-- Exact arrival count formulas for `genTandemNet` at station 0 and station 1. -/
lemma genTandem_A_eq {d₀ d₁ p₂ : ℝ≥0} (hp₂ : 0 < p₂) (M : ℕ)
    (k : Fin 2) (t : ℝ≥0) (ω : ℝ × ℝ) :
    ((genTandemNet d₀ d₁ p₂ M).A k t ω : ℤ) =
      if k = 0 then ⌊(t : ℝ) - normPhase 1 ω.1⌋ + 1
      else ⌊((t : ℝ) - normPhase (p₂ : ℝ) ω.2) / (p₂ : ℝ)⌋ + 1 := by
  have hgen : ∀ (x p : ℝ) (pN : ℝ≥0) (T : ℕ → ℝ × ℝ → ℝ≥0), (pN : ℝ) = p → 0 < pN →
      x ∈ Set.Ioo (0 : ℝ) p → T 0 ω = x.toNNReal → (∀ i, T (i + 1) ω = pN) →
      (renewalCountNat T t ω : ℤ) = ⌊((t : ℝ) - x) / p⌋ + 1 := fun x p pN T hp hp_pos hx h0 hs ↦ by
    have hpR : 0 < p := hp ▸ hp_pos
    have hfl : (-1 : ℤ) ≤ ⌊((t : ℝ) - x) / p⌋ := Int.le_floor.mpr <| by
      rw [Int.cast_neg, Int.cast_one]
      exact ((lt_div_iff₀ hpR).mpr (by linarith [t.coe_nonneg, hx.2])).le
    set m : ℕ := (⌊((t : ℝ) - x) / p⌋ + 1).toNat
    have hm : (m : ℤ) = ⌊((t : ℝ) - x) / p⌋ + 1 := Int.toNat_of_nonneg (by omega)
    rw [renewalCountNat_delayed_const h0 hs hp_pos (k := m) (fun j hj ↦ by
        rw [hp, Real.coe_toNNReal _ hx.1.le]
        have hj' : (j : ℝ) ≤ (⌊((t : ℝ) - x) / p⌋ : ℝ) := by
          exact_mod_cast (by omega : (j : ℤ) ≤ ⌊((t : ℝ) - x) / p⌋)
        linarith [(le_div_iff₀ hpR).mp (hj'.trans (Int.floor_le _))])
      (by rw [hp, Real.coe_toNNReal _ hx.1.le,
            show (m : ℝ) = (⌊((t : ℝ) - x) / p⌋ : ℝ) + 1 by exact_mod_cast hm]
          linarith [(div_lt_iff₀ hpR).mp (Int.lt_floor_add_one (((t : ℝ) - x) / p))]), hm]
  fin_cases k
  · simpa [GeneralizedJacksonNetwork.A_apply, div_one] using hgen (normPhase 1 ω.1) 1 1
      ((genTandemNet d₀ d₁ p₂ M).arrGap 0) (by norm_num) one_pos (normPhase_mem one_pos ω.1)
      rfl (fun _ ↦ rfl)
  · simpa [GeneralizedJacksonNetwork.A_apply] using hgen (normPhase (p₂ : ℝ) ω.2) (p₂ : ℝ) p₂
      ((genTandemNet d₀ d₁ p₂ M).arrGap 1) rfl hp₂ (normPhase_mem hp₂ ω.2) rfl (fun _ ↦ rfl)

/-- Lattice-floor conservation identity on deterministic station 0 for all `s : ℝ`. -/
lemma genTandem_fl_sub0 {d₀ d₁ p₂ : ℝ} (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ < 1) (M : ℕ) (s : ℝ)
    (ω : ℝ × ℝ) :
    ⌊s - (normPhase 1 ω.1 + d₀)⌋ =
      ⌊s - normPhase 1 ω.1⌋ - (genTandemQReal d₀ d₁ p₂ M 0 s ω : ℤ) := by
  unfold genTandemQReal; simp only [↓reduceIte]
  have hfr : s - normPhase 1 ω.1 = (⌊s - normPhase 1 ω.1⌋ : ℝ) + Int.fract (s - normPhase 1 ω.1) :=
    by rw [Int.fract]; ring
  by_cases hu : Int.fract (s - normPhase 1 ω.1) < d₀
  · simp only [hu, ↓reduceIte, Nat.cast_one, Int.floor_eq_iff]; push_cast
    exact ⟨by linarith [Int.fract_nonneg (s - normPhase 1 ω.1)], by linarith⟩
  · simp only [hu, ↓reduceIte, Nat.cast_zero, sub_zero, Int.floor_eq_iff]
    exact ⟨by linarith, by linarith [Int.fract_lt_one (s - normPhase 1 ω.1)]⟩

private lemma genTandem_station0_dynamics {d₀ d₁ p₂ : ℝ≥0} (hd₀0 : 0 < d₀) (hd₀1 : d₀ < 1)
    (hp₂0 : 0 < p₂) (M : ℕ) (t : ℝ≥0) (ω : ℝ × ℝ) :
    ((genTandemNet d₀ d₁ p₂ M).D 0 t ω : ℤ) =
      openClosedCount (normPhase 1 ω.1 + (d₀ : ℝ)) 1 0 (t : ℝ) ∧
    (genTandemNet d₀ d₁ p₂ M).Q 0 t ω + (genTandemNet d₀ d₁ p₂ M).D 0 t ω =
      (genTandemNet d₀ d₁ p₂ M).Q 0 0 ω + (genTandemNet d₀ d₁ p₂ M).A 0 t ω ∧
    (0 < (genTandemNet d₀ d₁ p₂ M).Q 0 t ω → ((genTandemNet d₀ d₁ p₂ M).V 0 t ω : ℝ) =
      (arrival ((genTandemNet d₀ d₁ p₂ M).servGap 0) ((genTandemNet d₀ d₁ p₂ M).D 0 t ω + 1) ω :
        ℝ) - ((genTandemNet d₀ d₁ p₂ M).busyTime 0 t ω : ℝ)) := by
  let net := genTandemNet d₀ d₁ p₂ M
  have hfl_neg : ⌊-normPhase 1 ω.1⌋ = -1 := by
    simpa [div_one] using floor_neg_div_eq_neg_one one_pos (normPhase_mem one_pos ω.1)
  have hB0 : (net.busyTime 0 t ω : ℝ) =
      prim0 (d₀ : ℝ) ((t : ℝ) - normPhase 1 ω.1) - prim0 (d₀ : ℝ) (-normPhase 1 ω.1) := by
    rw [net.coe_busyTime 0 ω t, intervalIntegral.integral_congr (g := fun s ↦
        if Int.fract (s - normPhase 1 ω.1) < (d₀ : ℝ) then (1 : ℝ) else 0) (fun s hs ↦ by
        rw [Set.uIcc_of_le t.coe_nonneg] at hs; rw [genTandemNet_Q_eq]
        by_cases h : Int.fract (s - normPhase 1 ω.1) < (d₀ : ℝ) <;>
          simp [genTandemQ, genTandemQReal, Real.coe_toNNReal s hs.1, h]),
      intervalIntegral.integral_comp_sub_right
        (f := fun y : ℝ ↦ if Int.fract y < (d₀ : ℝ) then (1 : ℝ) else 0) (normPhase 1 ω.1)]
    rw [zero_sub]
    exact (intervalIntegral_fract_lt d₀.2 (by exact_mod_cast hd₀1.le)
      (by linarith [t.coe_nonneg] : -normPhase 1 ω.1 ≤ (t : ℝ) - normPhase 1 ω.1))
  have hprim_rel : ∀ s : ℝ≥0, prim0 (d₀ : ℝ) ((s : ℝ) - normPhase 1 ω.1) =
      (d₀ : ℝ) * ((⌊(s : ℝ) - normPhase 1 ω.1⌋ : ℝ) + 1) -
      qWork (d₀ : ℝ) (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 s ω)
        (genTandemV d₀ d₁ p₂ M 0 s ω) := fun s ↦ by
    rw [prim0_def]
    unfold qWork genTandemQ genTandemQReal genTandemV
    by_cases hu : Int.fract ((s : ℝ) - normPhase 1 ω.1) < (d₀ : ℝ)
    · simp only [↓reduceIte, hu, Nat.zero_lt_one, Nat.cast_one, sub_self, zero_mul, add_zero,
        min_eq_left hu.le, Real.coe_toNNReal _ (by linarith :
          0 ≤ (d₀ : ℝ) - Int.fract ((s : ℝ) - normPhase 1 ω.1))]
      ring
    · simp only [↓reduceIte, hu, lt_self_iff_false, min_eq_right (not_lt.mp hu)]; ring
  have hA0Z : (net.A 0 t ω : ℤ) = ⌊(t : ℝ) - normPhase 1 ω.1⌋ + 1 := by
    simpa using genTandem_A_eq (d₀ := d₀) (d₁ := d₁) hp₂0 M 0 t ω
  have hB_eq : (net.busyTime 0 t ω : ℝ) =
      qWork (d₀ : ℝ) (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 0 ω)
        (genTandemV d₀ d₁ p₂ M 0 0 ω) +
      (d₀ : ℝ) * (net.A 0 t ω : ℝ) -
      qWork (d₀ : ℝ) (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 t ω)
        (genTandemV d₀ d₁ p₂ M 0 t ω) := by
    have h0 := hprim_rel 0; simp only [NNReal.coe_zero, zero_sub, hfl_neg] at h0
    rw [hB0, hprim_rel t, h0, show (net.A 0 t ω : ℝ) =
      (⌊(t : ℝ) - normPhase 1 ω.1⌋ : ℝ) + 1 by exact_mod_cast hA0Z]
    push_cast; ring
  have hv_bd : ∀ s : ℝ≥0, 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 s ω →
      0 < (genTandemV d₀ d₁ p₂ M 0 s ω : ℝ) ∧ (genTandemV d₀ d₁ p₂ M 0 s ω : ℝ) ≤ (d₀ : ℝ) :=
    fun s hs ↦ by
      unfold genTandemQ genTandemQReal at hs; simp only [↓reduceIte] at hs
      have hu : Int.fract ((s : ℝ) - normPhase 1 ω.1) < (d₀ : ℝ) := by
        by_contra h; simp [h] at hs
      unfold genTandemV; simp only [↓reduceIte, hu, Real.coe_toNNReal _ (by linarith :
        0 ≤ (d₀ : ℝ) - Int.fract ((s : ℝ) - normPhase 1 ω.1))]
      exact ⟨by linarith, by linarith [Int.fract_nonneg ((s : ℝ) - normPhase 1 ω.1)]⟩
  have hgd1 := gd1_conservation_and_residual (T := net.servGap 0) (d := d₀)
    hd₀0 (q0 := genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 0 ω)
    (qt := genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 t ω) (N := net.A 0 t ω)
    (v0 := genTandemV d₀ d₁ p₂ M 0 0 ω) (vt := genTandemV d₀ d₁ p₂ M 0 t ω)
    (B := net.busyTime 0 t ω) rfl (fun _ ↦ rfl) (hv_bd 0) (hv_bd t) hB_eq
  have hD0_eq : ((genTandemNet d₀ d₁ p₂ M).D 0 t ω : ℤ) =
      openClosedCount (normPhase 1 ω.1 + (d₀ : ℝ)) 1 0 (t : ℝ) := by
    dsimp only [net] at hA0Z
    have hconsZ : (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 t ω : ℤ) +
        ((genTandemNet d₀ d₁ p₂ M).D 0 t ω : ℤ) =
        (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 0 0 ω : ℤ) +
          ((genTandemNet d₀ d₁ p₂ M).A 0 t ω : ℤ) := by
      exact_mod_cast hgd1.1
    have h0f := genTandem_fl_sub0 (d₀ := (d₀ : ℝ)) (d₁ := (d₁ : ℝ)) (p₂ := (p₂ : ℝ))
      d₀.coe_nonneg hd₀1 M 0 ω
    have htf := genTandem_fl_sub0 (d₀ := (d₀ : ℝ)) (d₁ := (d₁ : ℝ)) (p₂ := (p₂ : ℝ))
      d₀.coe_nonneg hd₀1 M (t : ℝ) ω
    simp only [zero_sub, hfl_neg] at h0f
    rw [openClosedCount_def]; simp only [div_one, zero_sub]
    rw [htf, h0f]
    unfold genTandemQ at hconsZ; simp only [NNReal.coe_zero] at hconsZ; omega
  exact ⟨hD0_eq, hgd1.1, hgd1.2⟩

private lemma genTandem_station1_dynamics {d₀ d₁ p₂ : ℝ≥0} {M : ℕ}
    (hd₀0 : 0 < d₀) (hd₀1 : d₀ < 1) (hd₁0 : 0 < d₁) (hp₂0 : 0 < p₂)
    (hsub : (d₁ : ℝ) * (1 + (p₂ : ℝ)⁻¹) < 1)
    (hM0 : 2 * (d₁ : ℝ) / (1 - (d₁ : ℝ) * (1 + (p₂ : ℝ)⁻¹)) ≤ (M : ℝ))
    (hM1 : (2 * (d₁ : ℝ) / (1 - (d₁ : ℝ) * (1 + (p₂ : ℝ)⁻¹))) / (p₂ : ℝ) ≤ (M : ℝ))
    (t : ℝ≥0) (ω : ℝ × ℝ) :
    ((genTandemNet d₀ d₁ p₂ M).busyTime 1 t ω : ℝ) =
      reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 +
      (d₁ : ℝ) * (N1 (d₀ : ℝ) (p₂ : ℝ) (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) : ℝ) -
      reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2)
        (t : ℝ) ∧
    (genTandemNet d₀ d₁ p₂ M).Q 1 t ω + (genTandemNet d₀ d₁ p₂ M).D 1 t ω =
      (genTandemNet d₀ d₁ p₂ M).Q 1 0 ω + (genTandemNet d₀ d₁ p₂ M).A 1 t ω +
        (genTandemNet d₀ d₁ p₂ M).D 0 t ω ∧
    (0 < (genTandemNet d₀ d₁ p₂ M).Q 1 t ω → ((genTandemNet d₀ d₁ p₂ M).V 1 t ω : ℝ) =
      (arrival ((genTandemNet d₀ d₁ p₂ M).servGap 1) ((genTandemNet d₀ d₁ p₂ M).D 1 t ω + 1) ω :
        ℝ) - ((genTandemNet d₀ d₁ p₂ M).busyTime 1 t ω : ℝ)) := by
  let net := genTandemNet d₀ d₁ p₂ M
  have hQ1_pos : ∀ s : ℝ≥0, 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω ↔
      0 < reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2)
        (s : ℝ) := fun s ↦ by
    unfold genTandemQ genTandemQReal
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Nat.ceil_pos,
      div_pos_iff_of_pos_right (show (0 : ℝ) < (d₁ : ℝ) from hd₁0)]
  have hB : (net.busyTime 1 t ω : ℝ) =
      reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 +
      (d₁ : ℝ) * (N1 (d₀ : ℝ) (p₂ : ℝ) (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) : ℝ) -
      reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2)
        (t : ℝ) := by
    have hsk := reichWorkload1_skorohod (d₀ := (d₀ : ℝ)) (d₁ := (d₁ : ℝ)) (p₂ := (p₂ : ℝ))
      d₁.coe_nonneg (NNReal.coe_pos.mpr hp₂0) hsub hM0 hM1
      (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) t.coe_nonneg
    have hsk' : reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
          (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (t : ℝ) -
        reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
          (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 =
        (d₁ : ℝ) * (N1 (d₀ : ℝ) (p₂ : ℝ) (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) : ℝ) -
          ∫ s in (0 : ℝ)..(t : ℝ), if 0 < net.Q 1 s.toNNReal ω then (1 : ℝ) else 0 := by
      erw [hsk]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      dsimp only [net]
      rw [genTandemNet_Q_eq]
      by_cases h : 0 < reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
          (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) s
      · have hq : 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s.toNNReal ω :=
          (hQ1_pos s.toNNReal).mpr (by simpa [Real.coe_toNNReal s hs.1] using h)
        simp [h, hq]
      · have hq : ¬ 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s.toNNReal ω :=
          mt (hQ1_pos s.toNNReal).mp (by simpa [Real.coe_toNNReal s hs.1] using h)
        simp [h, hq]
    rw [net.coe_busyTime 1 ω t]
    linarith [hsk']
  have hN1_eq : N1 (d₀ : ℝ) (p₂ : ℝ) (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) =
      (net.D 0 t ω : ℤ) + (net.A 1 t ω : ℤ) := by
    have hfl0 : ⌊(0 - normPhase (p₂ : ℝ) ω.2) / (p₂ : ℝ)⌋ = -1 :=
      floor_neg_div_eq_neg_one (p := (p₂ : ℝ)) hp₂0 (normPhase_mem hp₂0 ω.2)
    have hA1 := genTandem_A_eq (d₀ := d₀) (d₁ := d₁) hp₂0 M 1 t ω
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hA1
    change N1 (d₀ : ℝ) (p₂ : ℝ) (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) =
      ((genTandemNet d₀ d₁ p₂ M).D 0 t ω : ℤ) + ((genTandemNet d₀ d₁ p₂ M).A 1 t ω : ℤ)
    rw [N1_def, (genTandem_station0_dynamics hd₀0 hd₀1 hp₂0 M t ω).1, hA1,
      openClosedCount_def, openClosedCount_def]
    erw [hfl0]; ring
  have hLV : ∀ s : ℝ≥0,
      reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
        (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (s : ℝ) =
        qWork (d₁ : ℝ) (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω)
          (genTandemV d₀ d₁ p₂ M 1 s ω) ∧
      (0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω →
        0 < (genTandemV d₀ d₁ p₂ M 1 s ω : ℝ) ∧
        (genTandemV d₀ d₁ p₂ M 1 s ω : ℝ) ≤ (d₁ : ℝ)) := fun s ↦ by
    unfold qWork; by_cases hs : 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω
    · have hq : genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω =
          ⌈reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
            (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (s : ℝ) / (d₁ : ℝ)⌉₊ := by
        unfold genTandemQ genTandemQReal; simp
      have h1 : ((genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω - 1 : ℕ) : ℝ) <
          reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
            (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (s : ℝ) / (d₁ : ℝ) :=
        Nat.lt_ceil.mp (by omega)
      have h2 := hq ▸ Nat.le_ceil (reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
        (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (s : ℝ) / (d₁ : ℝ))
      have hsub' : ((genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω - 1 : ℕ) : ℝ) =
          (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω : ℝ) - 1 := by
        rw [Nat.cast_sub hs, Nat.cast_one]
      have hd₁R : (0 : ℝ) < (d₁ : ℝ) := hd₁0
      have hVlo : 0 < reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
          (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (s : ℝ) -
          ((genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω - 1 : ℕ) : ℝ) * (d₁ : ℝ) := by
        nlinarith [(lt_div_iff₀ hd₁R).mp h1]
      have hVhi : reichWorkload1 (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M
          (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) (s : ℝ) -
          ((genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 s ω - 1 : ℕ) : ℝ) * (d₁ : ℝ) ≤ (d₁ : ℝ) := by
        have h2' := (div_le_iff₀ hd₁R).mp h2
        rw [hsub'] at *; linarith
      unfold genTandemV; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hs,
        Real.coe_toNNReal _ hVlo.le, true_implies]
      exact ⟨by rw [hsub']; ring, hVlo, hVhi⟩
    · simp only [hs, ↓reduceIte, false_implies, and_true]
      exact le_antisymm (not_lt.mp fun hpos ↦ hs ((hQ1_pos s).mpr hpos))
        (reichWorkload1_nonneg _ _ _ _ _ _ _)
  have hB_eq : (net.busyTime 1 t ω : ℝ) =
      qWork (d₁ : ℝ) (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 0 ω)
        (genTandemV d₀ d₁ p₂ M 1 0 ω) +
      (d₁ : ℝ) * ((net.A 1 t ω + net.D 0 t ω : ℕ) : ℝ) -
      qWork (d₁ : ℝ) (genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 t ω)
        (genTandemV d₀ d₁ p₂ M 1 t ω) := by
    have hNR : (N1 (d₀ : ℝ) (p₂ : ℝ) (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) : ℝ) =
        ((net.A 1 t ω + net.D 0 t ω : ℕ) : ℝ) := by
      exact_mod_cast (show N1 (d₀ : ℝ) (p₂ : ℝ)
          (normPhase 1 ω.1) (normPhase (p₂ : ℝ) ω.2) 0 (t : ℝ) =
        ((net.A 1 t ω + net.D 0 t ω : ℕ) : ℤ) by push_cast; omega)
    rw [hB, hNR, ← (hLV t).1, ← (hLV 0).1]; simp only [NNReal.coe_zero]
  have hgd1 := gd1_conservation_and_residual (T := net.servGap 1) (d := d₁)
    hd₁0 (q0 := genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 0 ω)
    (qt := genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M 1 t ω)
    (N := net.A 1 t ω + net.D 0 t ω)
    (v0 := genTandemV d₀ d₁ p₂ M 1 0 ω) (vt := genTandemV d₀ d₁ p₂ M 1 t ω)
    (B := net.busyTime 1 t ω) rfl (fun _ ↦ rfl) (hLV 0).2 (hLV t).2 hB_eq
  exact ⟨hB, by simpa [net, genTandemNet_Q_eq, GeneralizedJacksonNetwork.D_apply, Nat.add_assoc]
    using hgd1.1, hgd1.2⟩

/-- Exact tandem routing matrix $P = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ for
`genTandemNet`. -/
lemma genTandem_routingMatrix_eq {d₀ d₁ p₂ : ℝ≥0} (hp₂0 : 0 < p₂) (M : ℕ) :
    (genTandemNet d₀ d₁ p₂ M).routingMatrix (prodEqMeasure 1 p₂) =
      Matrix.of fun l k : Fin 2 ↦ if l = 0 ∧ k = 1 then (1 : ℝ) else 0 := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos hp₂0
  ext l k; fin_cases l <;> fin_cases k <;>
    simp [GeneralizedJacksonNetwork.routingMatrix_apply, genTandemNet, measureReal_def]

/-- `genTandemNet` routing matrix properties: substochastic routing and resolvent
$\hat{P} = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
lemma genTandem_routing_props {d₀ d₁ p₂ : ℝ≥0} (hp₂0 : 0 < p₂) (M : ℕ) :
    ((genTandemNet d₀ d₁ p₂ M).routingMatrix (prodEqMeasure 1 p₂)).IsSubstochasticRouting ∧
    ((genTandemNet d₀ d₁ p₂ M).routingMatrix (prodEqMeasure 1 p₂)).jacksonResolv =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (0 : ℝ) else 1 := by
  rw [genTandem_routingMatrix_eq hp₂0 M]
  have h := isSubstochastic_and_resolv_tandem
    (P := Matrix.of fun l k : Fin 2 ↦ if l = 0 ∧ k = 1 then (1 : ℝ) else 0)
    (U := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (0 : ℝ) else 1)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (fun i ↦ by fin_cases i <;> simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two])
  exact ⟨h.1, h.2.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- Arrival rates `(1, p₂⁻¹)` for `genTandemNet`. -/
lemma genTandem_arrRate_eq {d₀ d₁ p₂ : ℝ≥0} (hp₂0 : 0 < p₂) (M : ℕ) (k : Fin 2) :
    (genTandemNet d₀ d₁ p₂ M).arrRate (prodEqMeasure 1 p₂) k =
      if k = 0 then (1 : ℝ) else (p₂ : ℝ)⁻¹ := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos hp₂0
  fin_cases k <;> simp [GeneralizedJacksonNetwork.arrRate_def, genTandemNet]

/-- Service rates `(d₀⁻¹, d₁⁻¹)` for `genTandemNet`. -/
lemma genTandem_servRate_eq {d₀ d₁ p₂ : ℝ≥0} (hp₂0 : 0 < p₂) (M : ℕ) (l : Fin 2) :
    (genTandemNet d₀ d₁ p₂ M).servRate (prodEqMeasure 1 p₂) l =
      if l = 0 then (d₀ : ℝ)⁻¹ else (d₁ : ℝ)⁻¹ := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos hp₂0
  fin_cases l <;> simp [GeneralizedJacksonNetwork.servRate_def, genTandemNet]

private lemma ae_genTandem_shift_eq {d₀ d₁ p₂ : ℝ≥0} (hp₂0 : 0 < p₂) (M : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂prodEqMeasure 1 p₂,
      (∀ k, genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k t ω =
        genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k 0 (tandemShift 1 (p₂ : ℝ) (t : ℝ) ω)) ∧
      (∀ l, genTandemV d₀ d₁ p₂ M l t ω =
        genTandemV d₀ d₁ p₂ M l 0 (tandemShift 1 (p₂ : ℝ) (t : ℝ) ω)) := by
  filter_upwards [ae_prodEqMeasure_Ioo one_pos hp₂0,
    (measurePreserving_tandemShift one_pos hp₂0 (t : ℝ)).quasiMeasurePreserving.ae
      (ae_prodEqMeasure_Ioo one_pos hp₂0)] with ω ⟨hω1, hω2⟩ ⟨hω3, hω4⟩
  simp only [NNReal.coe_one] at hω1 hω3 hω4
  have hn1 : normPhase 1 ω.1 = ω.1 := normPhase_eq_self hω1
  have hn2 : normPhase (p₂ : ℝ) ω.2 = ω.2 := normPhase_eq_self hω2
  have hn3 : normPhase 1 (tandemShift 1 (p₂ : ℝ) (t : ℝ) ω).1 = shiftMod 1 (t : ℝ) ω.1 :=
    normPhase_eq_self hω3
  have hn4 : normPhase (p₂ : ℝ) (tandemShift 1 (p₂ : ℝ) (t : ℝ) ω).2 =
      shiftMod (p₂ : ℝ) (t : ℝ) ω.2 := normPhase_eq_self hω4
  have hfr : Int.fract ((t : ℝ) - ω.1) = Int.fract ((0 : ℝ) - shiftMod 1 (t : ℝ) ω.1) := by
    rw [shiftMod_def]; simp only [div_one, one_mul, Int.fract]
    rw [show (0 : ℝ) - (ω.1 - (t : ℝ) - (⌊ω.1 - (t : ℝ)⌋ : ℝ)) =
      ((t : ℝ) - ω.1) + (⌊ω.1 - (t : ℝ)⌋ : ℝ) by ring, Int.floor_add_intCast]
    push_cast; ring
  have hL := (reichWorkload1_shiftMod (d₀ := (d₀ : ℝ)) (d₁ := (d₁ : ℝ))
    (show (p₂ : ℝ) ≠ 0 from (show (0 : ℝ) < (p₂ : ℝ) from hp₂0).ne') M ω.1 ω.2 (t : ℝ)).symm
  exact ⟨fun | 0 => by simp only [genTandemQ, genTandemQReal, ↓reduceIte, hn1, hn3,
                         NNReal.coe_zero, hfr]
             | 1 => by simp only [genTandemQ, genTandemQReal, show (1 : Fin 2) ≠ 0 by decide,
                         ↓reduceIte, hn1, hn2, hn3, hn4, NNReal.coe_zero, hL],
         fun | 0 => by simp only [genTandemV, ↓reduceIte, hn1, hn3, NNReal.coe_zero, hfr]
             | 1 => by simp only [genTandemV, genTandemQ, genTandemQReal,
                         show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hn1, hn2, hn3, hn4,
                         NNReal.coe_zero, hL]⟩

private lemma measurable_genTandemQV_of {α : Type*} [MeasurableSpace α]
    {d₀ d₁ p₂ : ℝ≥0} {M : ℕ} {ft : α → ℝ≥0} {fω : α → ℝ × ℝ}
    (ht : Measurable ft) (hω : Measurable fω) :
    (∀ k, Measurable fun a ↦ genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k (ft a) (fω a)) ∧
    (∀ l, Measurable fun a ↦ genTandemV d₀ d₁ p₂ M l (ft a) (fω a)) := by
  have hL := measurable_reichWorkload1_of (d₀ := (d₀ : ℝ)) (d₁ := (d₁ : ℝ)) (p₂ := (p₂ : ℝ))
    (M := M) ((measurable_normPhase 1).comp (measurable_fst.comp hω))
    ((measurable_normPhase (p₂ : ℝ)).comp (measurable_snd.comp hω))
    (measurable_coe_nnreal_real.comp ht)
  have hfract : Measurable (Int.fract : ℝ → ℝ) :=
    measurable_id.sub ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp Int.measurable_floor)
  have hf := hfract.comp ((measurable_coe_nnreal_real.comp ht).sub
    ((measurable_normPhase 1).comp (measurable_fst.comp hω)))
  have hQ : ∀ k, Measurable fun a ↦
      genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k (ft a) (fω a) := fun
    | 0 => by dsimp only [genTandemQ, genTandemQReal]; simp only [↓reduceIte]
              exact Measurable.ite (measurableSet_lt hf measurable_const)
                measurable_const measurable_const
    | 1 => by dsimp only [genTandemQ, genTandemQReal]
              simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact (hL.div_const _).nat_ceil
  refine ⟨hQ, fun
    | 0 => by dsimp only [genTandemV]; simp only [↓reduceIte]
              exact Measurable.ite (measurableSet_lt hf measurable_const)
                (continuous_real_toNNReal.measurable.comp (measurable_const.sub hf))
                measurable_const
    | 1 => by dsimp only [genTandemV]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact continuous_real_toNNReal.measurable.comp (hL.sub
                (((measurable_from_top (f := fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ))).comp
                  (hQ 1)).mul_const _))⟩

/-- Any subcritical parameter tuple `(d₀, d₁, p₂)` with lookback horizon `M` gives a genuine
$2$-station stationary subcritical generalised Jackson network `genTandemNet d₀ d₁ p₂ M` under
`prodEqMeasure 1 p₂`. -/
theorem isStationarySubcriticalGJN_genTandem {d₀ d₁ p₂ : ℝ≥0} {M : ℕ}
    (hd₀0 : 0 < d₀) (hd₀1 : d₀ < 1) (hd₁0 : 0 < d₁) (hp₂0 : 0 < p₂)
    (hsub : (d₁ : ℝ) * (1 + (p₂ : ℝ)⁻¹) < 1)
    (hM0 : 2 * (d₁ : ℝ) / (1 - (d₁ : ℝ) * (1 + (p₂ : ℝ)⁻¹)) ≤ (M : ℝ))
    (hM1 : (2 * (d₁ : ℝ) / (1 - (d₁ : ℝ) * (1 + (p₂ : ℝ)⁻¹))) / (p₂ : ℝ) ≤ (M : ℝ)) :
    IsStationarySubcriticalGJN (genTandemNet d₀ d₁ p₂ M) (prodEqMeasure 1 p₂) := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos hp₂0
  have hQV := measurable_genTandemQV_of (α := ℝ≥0 × (ℝ × ℝ))
    (d₀ := d₀) (d₁ := d₁) (p₂ := p₂) (M := M) measurable_fst measurable_snd
  have hQV0 := measurable_genTandemQV_of (d₀ := d₀) (d₁ := d₁) (p₂ := p₂) (M := M)
    (ft := fun _ : ℝ × ℝ ↦ (0 : ℝ≥0)) measurable_const measurable_id
  refine
    { arrGap_meas := fun
        | 0, 0 => continuous_real_toNNReal.measurable.comp
            ((measurable_normPhase 1).comp measurable_fst)
        | 1, 0 => continuous_real_toNNReal.measurable.comp
            ((measurable_normPhase (p₂ : ℝ)).comp measurable_snd)
        | 0, _ + 1 | 1, _ + 1 => measurable_const
      servGap_meas := fun
        | l, 0 => by dsimp only [genTandemNet]; simp only [↓reduceIte]
                     exact Measurable.ite (measurableSet_lt measurable_const (hQV0.1 l))
                       (hQV0.2 l) measurable_const
        | _, _ + 1 => by dsimp only [genTandemNet]; simp only [Nat.add_eq_zero_iff, one_ne_zero,
                           and_false, ↓reduceIte]; exact measurable_const
      freshEta_meas := fun _ ↦ measurable_const, route_meas := fun _ _ ↦ measurable_const
      Q_meas := hQV.1, V_meas := hQV.2
      arrGap_indep := fun k ↦ by fin_cases k <;> exact iIndepFun_const_family _
      arrGap_ident := fun k _ ↦ by fin_cases k <;> exact IdentDistrib.refl aemeasurable_const
      arrGap_mean_pos := fun k ↦ by
        fin_cases k <;> simp [genTandemNet, show (0 : ℝ) < (p₂ : ℝ) from hp₂0]
      arrGap_mean_int := fun k ↦ by
        fin_cases k <;> dsimp only [genTandemNet] <;>
          simp only [↓reduceIte, one_ne_zero] <;> exact integrable_const _
      arrGap_zero_law := fun k ↦ by
        have _ := isProbabilityMeasure_dirac_eqExcess one_pos
        have _ := isProbabilityMeasure_dirac_eqExcess hp₂0
        have hmap : ∀ a : ℝ≥0, (prodEqMeasure 1 p₂).map (fun _ : ℝ × ℝ ↦ a) = Measure.dirac a :=
          fun a ↦ by rw [Measure.map_const, measure_univ, one_smul]
        match k with
        | 0 =>
          change HasLaw (fun ω : ℝ × ℝ ↦ ((normPhase 1 ω.1).toNNReal : ℝ))
            ((prodEqMeasure 1 p₂).map (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0))).equilibriumExcessLaw
            (prodEqMeasure 1 p₂)
          rw [hmap]; refine (⟨measurable_fst.aemeasurable, by simp [prodEqMeasure_def]⟩ :
            HasLaw Prod.fst _ (prodEqMeasure 1 p₂)).congr ?_
          filter_upwards [ae_prodEqMeasure_Ioo one_pos hp₂0] with ω ⟨h, _⟩
          rw [NNReal.coe_one] at h
          rw [normPhase_eq_self h, Real.coe_toNNReal _ h.1.le]
        | 1 =>
          change HasLaw (fun ω : ℝ × ℝ ↦ ((normPhase (p₂ : ℝ) ω.2).toNNReal : ℝ))
            ((prodEqMeasure 1 p₂).map (fun _ : ℝ × ℝ ↦ p₂)).equilibriumExcessLaw
            (prodEqMeasure 1 p₂)
          rw [hmap]; refine (⟨measurable_snd.aemeasurable, by simp [prodEqMeasure_def]⟩ :
            HasLaw Prod.snd _ (prodEqMeasure 1 p₂)).congr ?_
          filter_upwards [ae_prodEqMeasure_Ioo one_pos hp₂0] with ω ⟨_, h⟩
          rw [normPhase_eq_self h, Real.coe_toNNReal _ h.1.le]
      servGap_indep := fun l ↦ by fin_cases l <;> exact iIndepFun_const_family _
      servGap_ident := fun l _ ↦ by fin_cases l <;> exact IdentDistrib.refl aemeasurable_const
      servGap_mean_pos := fun l ↦ by
        fin_cases l <;> simp [genTandemNet, show (0 : ℝ) < (d₀ : ℝ) from hd₀0,
          show (0 : ℝ) < (d₁ : ℝ) from hd₁0]
      servGap_mean_int := fun l ↦ by
        fin_cases l <;> dsimp only [genTandemNet] <;>
          simp only [one_ne_zero, ↓reduceIte] <;> exact integrable_const _
      freshEta_ident := fun l ↦ by fin_cases l <;> exact IdentDistrib.refl aemeasurable_const
      servGap_zero_eq := fun _ _ ↦ rfl
      residual_service_eq := fun
        | 0, s, ω, hq, _ => (genTandem_station0_dynamics hd₀0 hd₀1 hp₂0 M s ω).2.2 hq
        | 1, s, ω, hq, _ =>
            (genTandem_station1_dynamics hd₀0 hd₀1 hd₁0 hp₂0 hsub hM0 hM1 s ω).2.2 hq
      route_indep := fun l ↦ by fin_cases l <;> exact iIndepFun_const_family _
      route_ident := fun l _ ↦ by fin_cases l <;> exact IdentDistrib.refl aemeasurable_const
      conservation := fun
        | 0, t, ω => by
            rw [show ∑ l : Fin 2, (genTandemNet d₀ d₁ p₂ M).Phi l 0
                ((genTandemNet d₀ d₁ p₂ M).D l t ω) ω = 0 by
              simp [GeneralizedJacksonNetwork.Phi_apply, genTandemNet], add_zero]
            exact (genTandem_station0_dynamics hd₀0 hd₀1 hp₂0 M t ω).2.1
        | 1, t, ω => by
            rw [show ∑ l : Fin 2, (genTandemNet d₀ d₁ p₂ M).Phi l 1
                ((genTandemNet d₀ d₁ p₂ M).D l t ω) ω = (genTandemNet d₀ d₁ p₂ M).D 0 t ω by
              simp [GeneralizedJacksonNetwork.Phi_apply, genTandemNet]]
            exact (genTandem_station1_dynamics hd₀0 hd₀1 hd₁0 hp₂0 hsub hM0 hM1 t ω).2.1
      Q_stationary := fun t ↦ by
        have hmp : MeasurePreserving (tandemShift 1 (p₂ : ℝ) (t : ℝ))
            (prodEqMeasure 1 p₂) (prodEqMeasure 1 p₂) := by
          simpa only [NNReal.coe_one] using measurePreserving_tandemShift one_pos hp₂0 (t : ℝ)
        have hm0 : Measurable fun ω (k : Fin 2) ↦
            genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k 0 ω := measurable_pi_iff.mpr hQV0.1
        have hmt : Measurable fun ω (k : Fin 2) ↦
            genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k t ω := measurable_pi_iff.mpr
          (measurable_genTandemQV_of (ft := fun _ ↦ t) measurable_const measurable_id).1
        refine ⟨hmt.aemeasurable, hm0.aemeasurable, ?_⟩
        have hae : (fun ω (k : Fin 2) ↦ genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k t ω)
            =ᵐ[prodEqMeasure 1 p₂]
            (fun ω (k : Fin 2) ↦ genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M k 0 ω) ∘
              tandemShift 1 (p₂ : ℝ) (t : ℝ) := by
          filter_upwards [ae_genTandem_shift_eq hp₂0 M t] with ω hω
          ext k; exact hω.1 k
        rw [genTandemNet_Q_eq, Measure.map_congr hae, ← Measure.map_map hm0 hmp.measurable,
          hmp.map_eq]
      QV_stationary := fun l t x ↦ by
        have hmp : MeasurePreserving (tandemShift 1 (p₂ : ℝ) (t : ℝ))
            (prodEqMeasure 1 p₂) (prodEqMeasure 1 p₂) := by
          simpa only [NNReal.coe_one] using measurePreserving_tandemShift one_pos hp₂0 (t : ℝ)
        have hS : MeasurableSet {ω | 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l 0 ω ∧
            x < (genTandemV d₀ d₁ p₂ M l 0 ω : ℝ)} :=
          (measurableSet_lt measurable_const (hQV0.1 l)).inter
            (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp (hQV0.2 l)))
        have hae : ({ω | 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l t ω ∧
            x < (genTandemV d₀ d₁ p₂ M l t ω : ℝ)} : Set (ℝ × ℝ)) =ᵐ[prodEqMeasure 1 p₂]
            tandemShift 1 (p₂ : ℝ) (t : ℝ) ⁻¹'
              {ω | 0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l 0 ω ∧
                x < (genTandemV d₀ d₁ p₂ M l 0 ω : ℝ)} := by
          filter_upwards [ae_genTandem_shift_eq (d₀ := d₀) (d₁ := d₁) hp₂0 M t] with ω hω
          change (0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l t ω ∧
              x < (genTandemV d₀ d₁ p₂ M l t ω : ℝ)) ↔
            (0 < genTandemQ (d₀ : ℝ) (d₁ : ℝ) (p₂ : ℝ) M l 0
                (tandemShift 1 (p₂ : ℝ) (t : ℝ) ω) ∧
              x < (genTandemV d₀ d₁ p₂ M l 0 (tandemShift 1 (p₂ : ℝ) (t : ℝ) ω) : ℝ))
          rw [hω.1 l, hω.2 l]
        rw [genTandemNet_Q_eq, genTandemNet_V_eq, measure_congr hae,
          hmp.measure_preimage hS.nullMeasurableSet]
      routing_spectral := (genTandem_routing_props hp₂0 M).1.spectralRadius_lt_one
      subcritical := by
        refine ⟨fun k ↦ by rw [genTandem_arrRate_eq hp₂0]; fin_cases k <;> positivity,
          fun k ↦ by rw [genTandem_servRate_eq hp₂0]; fin_cases k <;> positivity, fun k ↦ ?_⟩
        rw [(genTandem_routing_props hp₂0 M).2, genTandem_servRate_eq hp₂0]
        fin_cases k
        · suffices (1 : ℝ) < (d₀ : ℝ)⁻¹ by
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, genTandem_arrRate_eq hp₂0]
          exact one_lt_inv_iff₀.mpr ⟨hd₀0, hd₀1⟩
        · suffices (1 : ℝ) + (p₂ : ℝ)⁻¹ < (d₁ : ℝ)⁻¹ by
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, genTandem_arrRate_eq hp₂0]
          have hd₁R : (0 : ℝ) < (d₁ : ℝ) := hd₁0
          have hmul := mul_lt_mul_of_pos_right hsub (inv_pos.mpr hd₁R)
          rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hd₁R.ne', one_mul, one_mul] at hmul
          exact hmul }

end ParameterizedTandem

section TandemCounterexampleWitness

/-- Product probability measure `Unif(0, 1) × Unif(0, 30)` driving `tandemNet`. -/
def tandemMeasure : Measure (ℝ × ℝ) := prodEqMeasure 1 30

/-- Definitional equation for `tandemMeasure`. -/
lemma tandemMeasure_def : tandemMeasure = prodEqMeasure 1 30 := rfl

/-- `tandemMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureTandemMeasure : IsProbabilityMeasure tandemMeasure :=
  isProbabilityMeasure_prodEqMeasure one_pos (by norm_num)

/-- Concrete $2$-station stationary subcritical tandem generalised Jackson network on
$\mathbb{R} \times \mathbb{R}$ with deterministic interarrival gaps $(1, 30)$, deterministic
service times $(3/4, 3/8)$, and deterministic tandem routing $0 \to 1 \to \text{exit}$. -/
def tandemNet : GeneralizedJacksonNetwork 2 (ℝ × ℝ) :=
  genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2

/-- Definitional equation for `tandemNet`. -/
lemma tandemNet_def :
    tandemNet = genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2 := rfl

/-- `tandemNet` under `tandemMeasure` is a genuine $2$-station stationary subcritical generalised
Jackson network. -/
theorem isStationarySubcriticalGJN_tandem :
    IsStationarySubcriticalGJN tandemNet tandemMeasure := by
  refine isStationarySubcriticalGJN_genTandem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ <;> norm_num

private lemma reichWorkload1_tandem_pos_of_arr0 {x₁ x₂ u t : ℝ} (hut : u ≤ t) (hgap : t - u < 3 / 8)
    (hcl : closedCount (x₁ + 3 / 4) 1 u t = 1) :
    0 < reichWorkload1 (3 / 4 : ℝ) (3 / 8 : ℝ) 30 2 x₁ x₂ t := by
  have hcl1 := closedCount_nonneg (c := x₂) (p := 30) (by norm_num) hut
  have hM : (1 : ℝ) ≤ (M1 (3 / 4) 30 x₁ x₂ u t : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ M1 (3 / 4) 30 x₁ x₂ u t by rw [M1_def]; omega)
  exact (show 0 < workVal (3 / 4) (3 / 8) 30 x₁ x₂ t u by rw [workVal_def]; linarith).trans_le
    (workVal_le_reichWorkload1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      x₁ x₂ t u hut)

/-- Helper showing both stations of `tandemNet` are busy at `t = 0` on `(7/8, 1) × (0, 30)`. -/
lemma tandem_both_pos_on_Ioo {ω : ℝ × ℝ}
    (hω : ω ∈ Set.Ioo (7 / 8 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 30) :
    0 < tandemNet.Q 0 0 ω ∧ 0 < tandemNet.Q 1 0 ω := by
  rcases ω with ⟨x₁, x₂⟩; rcases hω with ⟨hx1, hx2⟩
  have hx1' : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx1.1], hx1.2⟩
  have hn1 : normPhase 1 x₁ = x₁ := normPhase_eq_self hx1'
  have hn2 : normPhase 30 x₂ = x₂ := normPhase_eq_self hx2
  have hfl0 : ⌊-x₁⌋ = -1 := by simpa [div_one] using floor_neg_div_eq_neg_one one_pos hx1'
  have hq0 : 0 < genTandemQ (3 / 4) (3 / 8) 30 2 0 0 (x₁, x₂) := by
    unfold genTandemQ genTandemQReal
    simp only [↓reduceIte, NNReal.coe_zero, zero_sub, hn1, Int.fract, hfl0,
      show -x₁ - ((-1 : ℤ) : ℝ) < 3 / 4 by push_cast; linarith [hx1.1]]
    omega
  have hL1_pos : 0 < reichWorkload1 (3 / 4) (3 / 8) 30 2 x₁ x₂ 0 :=
    reichWorkload1_tandem_pos_of_arr0 (u := x₁ - 5 / 4) (by linarith [hx1.2])
      (by linarith [hx1.1]) (by
        rw [closedCount_def]; simp only [div_one]
        rw [show ⌊(0 : ℝ) - (x₁ + 3 / 4)⌋ = -2 from Int.floor_eq_iff.mpr
            ⟨by push_cast; linarith [hx1.2], by push_cast; linarith [hx1.1]⟩,
          show (x₁ - 5 / 4) - (x₁ + 3 / 4) = ((-2 : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
        ring)
  refine ⟨hq0, ?_⟩
  unfold tandemNet genTandemNet genTandemQ genTandemQReal
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, NNReal.coe_zero, NNReal.coe_div,
    NNReal.coe_ofNat, hn1, hn2, Nat.ceil_pos]
  exact div_pos hL1_pos (by norm_num)

/-- On `tandemNet`, both stations are simultaneously nonempty at `t = 0` with strictly positive
probability ($\ge 1/8$), establishing joint intended-domain non-vacuity of
`IsStationarySubcriticalGJN`. -/
theorem tandem_nondegenerate :
    0 < tandemMeasure {ω | 0 < tandemNet.Q 0 0 ω ∧ 0 < tandemNet.Q 1 0 ω} := by
  have hpos : (0 : ℝ≥0∞) < tandemMeasure (Set.Ioo (7 / 8 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 30) := by
    rw [tandemMeasure, show (1 : ℝ) = ((1 : ℝ≥0) : ℝ) by norm_num,
      show (30 : ℝ) = ((30 : ℝ≥0) : ℝ) by norm_num,
      prodEqMeasure_Ioo_prod one_pos (by norm_num) (by norm_num) le_rfl le_rfl le_rfl]
    norm_num
  exact hpos.trans_le (measure_mono fun _ hω ↦ tandem_both_pos_on_Ioo hω)

/-- At every real time `t : ℝ` and every `ω`, the total queue length on `tandemNet` is at
least `1`. -/
lemma tandem_Qsum_ge_one_real (t : ℝ) (ω : ℝ × ℝ) :
    (1 : ℝ) ≤ (genTandemQReal (3 / 4) (3 / 8) 30 2 0 t ω : ℝ) +
      (genTandemQReal (3 / 4) (3 / 8) 30 2 1 t ω : ℝ) := by
  set x₁ := normPhase 1 ω.1; set x₂ := normPhase 30 ω.2
  rw [show genTandemQReal (3 / 4) (3 / 8) 30 2 0 t ω =
        if Int.fract (t - x₁) < 3 / 4 then 1 else 0 by unfold genTandemQReal; simp [x₁],
    show genTandemQReal (3 / 4) (3 / 8) 30 2 1 t ω =
        ⌈reichWorkload1 (3 / 4) (3 / 8) 30 2 x₁ x₂ t / (3 / 8 : ℝ)⌉₊ by
      unfold genTandemQReal; simp [x₁, x₂]]
  by_cases hu : Int.fract (t - x₁) < 3 / 4
  · simp only [hu, ↓reduceIte, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ)
      ⌈reichWorkload1 (3 / 4) (3 / 8) 30 2 x₁ x₂ t / (3 / 8 : ℝ)⌉₊]
  · set u := Int.fract (t - x₁); set k : ℤ := ⌊t - x₁⌋
    have hu_ge : 3 / 4 ≤ u := not_lt.mp hu; have hu_lt : u < 1 := Int.fract_lt_one _
    have htk : t - x₁ = (k : ℝ) + u := by dsimp [k, u]; rw [Int.fract]; ring
    have hL_pos : 0 < reichWorkload1 (3 / 4) (3 / 8) 30 2 x₁ x₂ t :=
      reichWorkload1_tandem_pos_of_arr0 (u := (k : ℝ) + x₁ + 3 / 4) (by linarith) (by linarith)
        (by
          rw [closedCount_def]; simp only [div_one]
          rw [show ⌊t - (x₁ + 3 / 4)⌋ = k from Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩,
            show ((k : ℝ) + x₁ + 3 / 4) - (x₁ + 3 / 4) = (k : ℝ) by ring, Int.ceil_intCast]
          ring)
    simp only [hu, ↓reduceIte, Nat.cast_zero, zero_add]
    exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos hL_pos (by norm_num)))

/-- On `tandemNet`, the resolvent-transformed second coordinate satisfies
$\hat{Q}_1(t) = Q_0(t) + Q_1(t) \ge 1$ for all $t \ge 0$ and all $\omega$ (since
$\eta_0 + \eta_1 = 9/8 > 1$). -/
theorem tandem_hatQ_one_ge_one (t : ℝ≥0) (ω : ℝ × ℝ) :
    1 ≤ tandemNet.hatQ tandemMeasure t ω 1 := by
  have hres := (genTandem_routing_props (d₀ := (3 / 4 : ℝ≥0)) (d₁ := (3 / 8 : ℝ≥0))
    (p₂ := (30 : ℝ≥0)) (by norm_num) 2).2
  rw [GeneralizedJacksonNetwork.hatQ_def, show tandemNet.routingMatrix tandemMeasure =
    (genTandemNet (3 / 4 : ℝ≥0) (3 / 8 : ℝ≥0) (30 : ℝ≥0) 2).routingMatrix (prodEqMeasure 1 30) from
    rfl, hres]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    show (1 : Fin 2) ≠ 0 by decide, false_and, ↓reduceIte, one_mul, QVec_apply_tandem]
  exact tandem_Qsum_ge_one_real (t : ℝ) ω

end TandemCounterexampleWitness

end Papers.arxiv_2511_00873
