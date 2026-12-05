module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.ExhaustiveWaiting

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Trimmed Delivery Branching Process and Conditional Time to Delivery

Extra delivery times `expectedSD`, `expectedSDR`, and `expectedTD` in the delivery-trimmed
branching process, their Volterra integral equations and contraction uniqueness, conditional batch
delivery time `condDelivery`, and unconditional delivery expectation `expectedDeliveryOfSpread`
under standard Lean axioms (`arXiv:2503.04448`, Appendix B, `main.tex` lines 1594–1628,
1819–1837, 1901–2115).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1
private lemma zero_mem_I01 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
private lemma one_mem_I01 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) : IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x :=
  integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm

private structure GlobalBM {α : Type*} [MeasurableSpace α] (g : α → ℝ) : Prop where
  meas : Measurable g
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, |g x| ≤ C

private lemma GlobalBM.const {α : Type*} [MeasurableSpace α] (c : ℝ) : GlobalBM (fun _ : α ↦ c) :=
  ⟨measurable_const, |c|, abs_nonneg c, fun _ ↦ le_rfl⟩
private lemma GlobalBM.add {α : Type*} [MeasurableSpace α] {g h : α → ℝ}
    (hg : GlobalBM g) (hh : GlobalBM h) : GlobalBM (fun x ↦ g x + h x) :=
  let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨hg.meas.add hh.meas, Cg + Ch, add_nonneg h0g h0h,
    fun x ↦ (abs_add_le _ _).trans (add_le_add (hCg x) (hCh x))⟩
private lemma GlobalBM.mul {α : Type*} [MeasurableSpace α] {g h : α → ℝ}
    (hg : GlobalBM g) (hh : GlobalBM h) : GlobalBM (fun x ↦ g x * h x) :=
  let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨hg.meas.mul hh.meas, Cg * Ch, mul_nonneg h0g h0h,
    fun x ↦ abs_mul (g x) (h x) ▸ mul_le_mul (hCg x) (hCh x) (abs_nonneg _) h0g⟩
private lemma GlobalBM.smul {α : Type*} [MeasurableSpace α] (c : ℝ) {g : α → ℝ}
    (hg : GlobalBM g) : GlobalBM (fun x ↦ c * g x) := (GlobalBM.const c).mul hg
private lemma GlobalBM.sub {α : Type*} [MeasurableSpace α] {g h : α → ℝ}
    (hg : GlobalBM g) (hh : GlobalBM h) : GlobalBM (fun x ↦ g x - h x) :=
  let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨hg.meas.sub hh.meas, Cg + Ch, add_nonneg h0g h0h,
    fun x ↦ (abs_sub _ _).trans (add_le_add (hCg x) (hCh x))⟩
private lemma GlobalBM.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : β → ℝ}
    (hg : GlobalBM g) {φ : α → β} (hφ : Measurable φ) : GlobalBM (fun x ↦ g (φ x)) :=
  let ⟨C, h0, hC⟩ := hg.bdd; ⟨hg.meas.comp hφ, C, h0, fun x ↦ hC (φ x)⟩
private lemma GlobalBM.ind {α : Type*} [MeasurableSpace α] {s : Set α} (_hs : MeasurableSet s)
    {g : α → ℝ} (hm : Measurable (s.indicator g)) {C : ℝ} (h0 : 0 ≤ C) (hC : ∀ x ∈ s, |g x| ≤ C) :
    GlobalBM (s.indicator g) := ⟨hm, C, h0, fun x ↦ by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]; exact hC x hx
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact h0⟩
private lemma GlobalBM.ite {α : Type*} [MeasurableSpace α] {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {A B : α → ℝ} (hA : GlobalBM A) (hB : GlobalBM B) :
    GlobalBM (fun x ↦ if p x then A x else B x) := by
  obtain ⟨CA, h0A, hCA⟩ := hA.bdd; obtain ⟨CB, h0B, hCB⟩ := hB.bdd
  refine ⟨Measurable.ite hp hA.meas hB.meas, CA + CB, add_nonneg h0A h0B, fun x ↦ ?_⟩
  split_ifs <;> linarith [abs_nonneg (A x), abs_nonneg (B x), hCA x, hCB x]
private lemma GlobalBM.intervalIntegrable {g : ℝ → ℝ} (hg : GlobalBM g) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable g volume a b := by
  obtain ⟨C, _, hC⟩ := hg.bdd; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  exact ⟨hg.meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))⟩
private lemma GlobalBM.integral_I01 {K : ℝ × ℝ → ℝ} (hK : GlobalBM K) :
    GlobalBM (fun u ↦ ∫ z in (0 : ℝ)..1, K (u, z)) := by
  obtain ⟨C, hC0, hC⟩ := hK.bdd
  have _ : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  have hsm : StronglyMeasurable (Function.uncurry fun u z ↦ K (u, z)) :=
    (hK.meas.comp (measurable_fst.prodMk measurable_snd)).stronglyMeasurable
  have heq : (fun u ↦ ∫ z in (0 : ℝ)..1, K (u, z)) = fun u ↦ ∫ z in I01, K (u, z) :=
    funext fun u ↦ (integral_Icc_eq_interval zero_le_one _).symm
  refine ⟨heq ▸ (hsm.integral_prod_right (ν := volume.restrict I01)).measurable, C, hC0, fun u ↦ ?_⟩
  calc |∫ z in (0 : ℝ)..1, K (u, z)| = ‖∫ z in (0 : ℝ)..1, K (u, z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ _ in (0 : ℝ)..1, C := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (ae_of_all _ fun z _ ↦ (Real.norm_eq_abs _).trans_le (hC (u, z))) intervalIntegrable_const
    _ = C := by simp
private lemma GlobalBM.integral_filter {p : ℝ × ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {q | p q}) {K : ℝ × ℝ → ℝ} (hK : GlobalBM K) :
    GlobalBM (fun u ↦ ∫ z in I01, if p (u, z) then K (u, z) else 0) :=
  (funext fun u ↦ integral_Icc_eq_interval zero_le_one (fun z ↦ if p (u, z) then K (u, z) else 0)) ▸
    (hK.ite hp (GlobalBM.const 0)).integral_I01

private lemma integral_u_one_eq {u : ℝ} (hu : u ∈ I01) {g g' : ℝ → ℝ}
    (h : ∀ z ∈ I01, g z = g' z) :
    (∫ z in I01, if u ≤ z then g z else 0) = ∫ z in u..1, g' z := by
  rw [← integral_Icc_eq_interval hu.2,
    show (fun z ↦ if u ≤ z then g z else 0) = (Set.Ici u).indicator g from
      funext fun z ↦ by by_cases hz : u ≤ z <;> simp [hz],
    setIntegral_indicator measurableSet_Ici, show I01 ∩ Set.Ici u = Set.Icc u 1 from
      Set.ext fun z ↦ ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩]
  exact setIntegral_congr_fun measurableSet_Icc fun z hz ↦ h z ⟨hu.1.trans hz.1, hz.2⟩

private lemma integral_zero_u_eq {u : ℝ} (hu : u ∈ I01) {g g' : ℝ → ℝ}
    (h : ∀ z ∈ I01, g z = g' z) :
    (∫ z in I01, if z ≤ u then g z else 0) = ∫ z in (0 : ℝ)..u, g' z := by
  rw [← integral_Icc_eq_interval hu.1,
    show (fun z ↦ if z ≤ u then g z else 0) = (Set.Iic u).indicator g from
      funext fun z ↦ by by_cases hz : z ≤ u <;> simp [hz],
    setIntegral_indicator measurableSet_Iic, show I01 ∩ Set.Iic u = Set.Icc 0 u from
      Set.ext fun z ↦ ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hu.2⟩, h2⟩⟩]
  exact setIntegral_congr_fun measurableSet_Icc fun z hz ↦ h z ⟨hz.1, hz.2.trans hu.2⟩

private def nextCycleKer (ρ t : ℝ) : ℝ := Real.exp (ρ + ρ * t) - ρ * t * Real.exp (ρ * t)

end Helpers

namespace PollingCircle

section TailPi

/-- Tail arrival-location probability mass $\int_x^1 \pi(\xi)\,\mathrm{d}\xi$. -/
def tailPi (pc : PollingCircle) (x : ℝ) : ℝ := ∫ ξ in x..1, pc.pi ξ

/-- Definitional formula for `PollingCircle.tailPi`. -/
theorem tailPi_def (pc : PollingCircle) (x : ℝ) : pc.tailPi x = ∫ ξ in x..1, pc.pi ξ := (rfl)

/-- Evaluating `tailPi` at `1` gives `0`. -/
@[simp] theorem tailPi_one (pc : PollingCircle) : pc.tailPi 1 = 0 := by simp [tailPi_def]

/-- Evaluating `tailPi` at `0` gives `1`. -/
@[simp] theorem tailPi_zero (pc : PollingCircle) : pc.tailPi 0 = 1 := by rw [tailPi_def, pc.hpi_int]

private lemma tailPi_eq_sub_arrivalCDF (pc : PollingCircle) {x : ℝ} (hx : x ∈ I01) :
    pc.tailPi x = 1 - pc.arrivalCDF x := by
  rw [tailPi_def, pc.arrivalCDF_eq_integral hx]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc zero_mem_I01 hx pc.pi_intervalIntegrable)
    (intervalIntegrable_of_mem_Icc hx one_mem_I01 pc.pi_intervalIntegrable), pc.hpi_int]

/-- On `[0, 1]`, the circular integral of `pi` from `x` to `1` equals `tailPi x`. -/
theorem circleIntegral_one_eq_tailPi (pc : PollingCircle) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : circleIntegral x 1 pc.pi = pc.tailPi x :=
  circleIntegral_of_le hx.2 pc.pi

/-- Nonnegativity of `tailPi` on `[0, 1]`. -/
theorem tailPi_nonneg (pc : PollingCircle) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pc.tailPi x := by
  rw [pc.tailPi_eq_sub_arrivalCDF hx]; exact sub_nonneg.mpr (pc.arrivalCDF_le_one x)

/-- Upper bound `tailPi x ≤ 1` on `[0, 1]`. -/
theorem tailPi_le_one (pc : PollingCircle) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pc.tailPi x ≤ 1 := by
  rw [pc.tailPi_eq_sub_arrivalCDF hx]; linarith [pc.arrivalCDF_nonneg x]

private lemma piCirc_le_one (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ≤ 1 :=
  (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
    pc.hpi_int

private lemma integral_pi_mul_exp_rho_tail (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (hab : a ≤ b) :
    ∫ z in a..b, pc.pi z * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)) =
      (Real.exp (pc.rho * (∫ ξ in a..1, pc.pi ξ)) -
        Real.exp (pc.rho * (∫ ξ in b..1, pc.pi ξ))) / pc.rho := by
  have hρ : pc.rho ≠ 0 := pc.rho_pos.ne'
  rw [pc.intervalIntegral_pi_mul_comp_tail ha hb hab (F := fun ζ ↦ Real.exp (pc.rho * ζ))
      (by fun_prop),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ζ ↦ Real.exp (pc.rho * ζ) / pc.rho)
      (f' := fun ζ ↦ Real.exp (pc.rho * ζ))
      (fun ζ _ ↦ by simpa [hρ] using (((hasDerivAt_id ζ).const_mul pc.rho).exp.div_const pc.rho))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  ring

private lemma integral_pi_mul_nextCycle_tail (pc : PollingCircle) {x : ℝ} (hx : x ∈ I01) :
    ∫ z in x..1, pc.pi z * nextCycleKer pc.rho (∫ ξ in z..1, pc.pi ξ) =
      (nextCycleKer pc.rho (∫ ξ in x..1, pc.pi ξ) +
        Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) - Real.exp pc.rho - 1) / pc.rho := by
  have hρ : pc.rho ≠ 0 := pc.rho_pos.ne'
  let G : ℝ → ℝ := fun ζ ↦
    (Real.exp (pc.rho + pc.rho * ζ) - (pc.rho * ζ - 1) * Real.exp (pc.rho * ζ)) / pc.rho
  have hderiv : ∀ ζ : ℝ, HasDerivAt G (nextCycleKer pc.rho ζ) ζ := fun ζ ↦ by
    refine ((((((hasDerivAt_id ζ).const_mul pc.rho).const_add pc.rho).exp).sub
      ((((hasDerivAt_id ζ).const_mul pc.rho).sub_const 1).mul
        (((hasDerivAt_id ζ).const_mul pc.rho).exp))).div_const pc.rho).congr_deriv ?_
    dsimp only [nextCycleKer]; simp only [id_eq]; field_simp [hρ]; ring
  have hcF : Continuous (nextCycleKer pc.rho) := by unfold nextCycleKer; fun_prop
  rw [pc.intervalIntegral_pi_mul_comp_tail hx one_mem_I01 hx.2 hcF.continuousOn,
    intervalIntegral.integral_same,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hderiv ζ)
      (hcF.intervalIntegrable _ _)]
  dsimp only [G, nextCycleKer]; simp only [mul_zero, add_zero, Real.exp_zero]; ring

private def expTail (pc : PollingCircle) (z : ℝ) : ℝ := Real.exp (pc.rho * (1 - pc.arrivalCDF z))
private def ncTail (pc : PollingCircle) (z : ℝ) : ℝ := nextCycleKer pc.rho (1 - pc.arrivalCDF z)

private lemma gbm_expTail (pc : PollingCircle) : GlobalBM pc.expTail :=
  ⟨((measurable_const.sub pc.monotone_arrivalCDF.measurable).const_mul pc.rho).exp,
    Real.exp pc.rho, (Real.exp_pos _).le, fun z ↦ (abs_of_pos (Real.exp_pos _)).symm ▸
      Real.exp_le_exp.mpr (mul_le_of_le_one_right pc.rho_pos.le
        (by linarith [pc.arrivalCDF_nonneg z]))⟩

private lemma gbm_nextCycle (pc : PollingCircle) : GlobalBM pc.ncTail := by
  have ht : GlobalBM (fun z ↦ 1 - pc.arrivalCDF z) :=
    ⟨measurable_const.sub pc.monotone_arrivalCDF.measurable, 1, zero_le_one, fun z ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (pc.arrivalCDF_le_one z))]
      linarith [pc.arrivalCDF_nonneg z]⟩
  have he2 : GlobalBM (fun z ↦ Real.exp (pc.rho + pc.rho * (1 - pc.arrivalCDF z))) := by
    simpa only [expTail, Real.exp_add] using pc.gbm_expTail.smul (Real.exp pc.rho)
  exact he2.sub ((ht.smul pc.rho).mul pc.gbm_expTail)

end TailPi

section DeliveryBranching

/-- Expected extra time to delivery $\mathbb{E}[S_D(x, y)]$ of a tagged customer at location `y`
generated by a customer service at location `x`. -/
def expectedSD (pc : PollingCircle) (x y : ℝ) : ℝ :=
  if x ≤ y then pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))
  else pc.meanService * (Real.exp (pc.rho + pc.rho * (∫ ξ in x..1, pc.pi ξ)) -
    pc.rho * (∫ ω in x..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)))

/-- Definitional formula for `PollingCircle.expectedSD`. -/
theorem expectedSD_def (pc : PollingCircle) (x y : ℝ) :
    pc.expectedSD x y =
      if x ≤ y then pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))
      else pc.meanService * (Real.exp (pc.rho + pc.rho * (∫ ξ in x..1, pc.pi ξ)) -
        pc.rho * (∫ ω in x..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) := (rfl)

/-- Same-cycle branch (`x ≤ y`) of `PollingCircle.expectedSD`. -/
theorem expectedSD_of_le (pc : PollingCircle) {x y : ℝ} (hxy : x ≤ y) :
    pc.expectedSD x y = pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) := by
  simp [expectedSD_def, hxy]

/-- Next-cycle branch (`y < x`) of `PollingCircle.expectedSD`. -/
theorem expectedSD_of_lt (pc : PollingCircle) {x y : ℝ} (hyx : y < x) :
    pc.expectedSD x y = pc.meanService * (Real.exp (pc.rho + pc.rho * (∫ ξ in x..1, pc.pi ξ)) -
      pc.rho * (∫ ω in x..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) := by
  simp [expectedSD_def, hyx.not_ge]

/-- Expected extra time to delivery $\mathbb{E}[S_D^R(x, y)]$ of a tagged customer at location `y`
generated by a residual service at location `x`. -/
def expectedSDR (pc : PollingCircle) (x y : ℝ) : ℝ :=
  if x ≤ y then pc.residualServiceMean * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))
  else pc.residualServiceMean * (Real.exp (pc.rho + pc.rho * (∫ ξ in x..1, pc.pi ξ)) -
    pc.rho * (∫ ω in x..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)))

/-- Definitional formula for `PollingCircle.expectedSDR`. -/
theorem expectedSDR_def (pc : PollingCircle) (x y : ℝ) :
    pc.expectedSDR x y =
      if x ≤ y then pc.residualServiceMean * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))
      else pc.residualServiceMean * (Real.exp (pc.rho + pc.rho * (∫ ξ in x..1, pc.pi ξ)) -
        pc.rho * (∫ ω in x..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) := (rfl)

/-- Same-cycle branch (`x ≤ y`) of `PollingCircle.expectedSDR`. -/
theorem expectedSDR_of_le (pc : PollingCircle) {x y : ℝ} (hxy : x ≤ y) :
    pc.expectedSDR x y = pc.residualServiceMean * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) := by
  simp [expectedSDR_def, hxy]

/-- Next-cycle branch (`y < x`) of `PollingCircle.expectedSDR`. -/
theorem expectedSDR_of_lt (pc : PollingCircle) {x y : ℝ} (hyx : y < x) :
    pc.expectedSDR x y = pc.residualServiceMean *
      (Real.exp (pc.rho + pc.rho * (∫ ξ in x..1, pc.pi ξ)) -
        pc.rho * (∫ ω in x..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) := by
  simp [expectedSDR_def, hyx.not_ge]

/-- Expected extra time to delivery $\mathbb{E}[T_D(x, y)]$ of a tagged customer at location `y`
generated by the server travelling from location `x`. -/
def expectedTD (pc : PollingCircle) (x y : ℝ) : ℝ :=
  if x ≤ y then pc.α * (∫ u in x..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))
  else pc.α * (∫ u in x..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
      pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))) +
    pc.α * (∫ u in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))

/-- Definitional formula for `PollingCircle.expectedTD`. -/
theorem expectedTD_def (pc : PollingCircle) (x y : ℝ) :
    pc.expectedTD x y =
      if x ≤ y then pc.α * (∫ u in x..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))
      else pc.α * (∫ u in x..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
          pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))) +
        pc.α * (∫ u in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) := (rfl)

/-- Same-cycle branch (`x ≤ y`) of `PollingCircle.expectedTD`. -/
theorem expectedTD_of_le (pc : PollingCircle) {x y : ℝ} (hxy : x ≤ y) :
    pc.expectedTD x y = pc.α * (∫ u in x..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) := by
  simp [expectedTD_def, hxy]

/-- Next-cycle branch (`y < x`) of `PollingCircle.expectedTD`. -/
theorem expectedTD_of_lt (pc : PollingCircle) {x y : ℝ} (hyx : y < x) :
    pc.expectedTD x y =
      pc.α * (∫ u in x..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
          pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))) +
        pc.α * (∫ u in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) := by
  simp [expectedTD_def, hyx.not_ge]

/-- When `x ≤ y` on `[0, 1]`, `expectedSD x y` coincides with `expectedS x 1` at the depot. -/
theorem expectedSD_of_le_eq_expectedS (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) : pc.expectedSD x y = pc.expectedS x 1 := by
  rw [pc.expectedSD_of_le hxy, pc.expectedS_def, circleIntegral_of_le hx.2]

/-- When `x ≤ y` on `[0, 1]`, `expectedSDR x y` coincides with `expectedSR x 1` at the depot. -/
theorem expectedSDR_of_le_eq_expectedSR (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) : pc.expectedSDR x y = pc.expectedSR x 1 := by
  rw [pc.expectedSDR_of_le hxy, pc.expectedSR_def, circleIntegral_of_le hx.2]

/-- When `x ≤ y` on `[0, 1]`, `expectedTD x y` coincides with `expectedT x 1` at the depot. -/
theorem expectedTD_of_le_eq_expectedT (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) : pc.expectedTD x y = pc.expectedT x 1 := by
  rw [pc.expectedTD_of_le hxy, pc.expectedT_def, circleIntegral_of_le hx.2]
  congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hx.2] at hu; rw [circleIntegral_of_le hu.2]

/-- At the depot `x = 1` for `y < 1`, `expectedSD 1 y` equals $\mathbb{E}[B]\exp(\rho)$. -/
theorem expectedSD_one_of_lt (pc : PollingCircle) {y : ℝ} (hy : y < 1) :
    pc.expectedSD 1 y = pc.meanService * Real.exp pc.rho := by rw [pc.expectedSD_of_lt hy]; simp

/-- At the depot `x = 1` for `y < 1`, `expectedSD 1 y` equals `expectedS 0 1`. -/
theorem expectedSD_one_eq_expectedS (pc : PollingCircle) {y : ℝ} (hy : y < 1) :
    pc.expectedSD 1 y = pc.expectedS 0 1 := by
  rw [pc.expectedSD_one_of_lt hy, pc.expectedS_def, circleIntegral_of_le zero_le_one,
    pc.hpi_int, mul_one]

private lemma nextCycle_volterra_aux (pc : PollingCircle) (m₀ : ℝ) {x : ℝ} (hx : x ∈ I01) :
    m₀ * nextCycleKer pc.rho (∫ ξ in x..1, pc.pi ξ) =
      m₀ + pc.rho * (∫ z in x..1, pc.pi z * (m₀ * nextCycleKer pc.rho (∫ ξ in z..1, pc.pi ξ))) +
        pc.rho * (∫ z in (0 : ℝ)..x, pc.pi z *
          (m₀ * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) := by
  have hρ : pc.rho ≠ 0 := pc.rho_pos.ne'
  have h1 : ∫ z in x..1, pc.pi z * (m₀ * nextCycleKer pc.rho (∫ ξ in z..1, pc.pi ξ)) =
      m₀ * ((nextCycleKer pc.rho (∫ ξ in x..1, pc.pi ξ) +
        Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) - Real.exp pc.rho - 1) / pc.rho) := by
    rw [← pc.integral_pi_mul_nextCycle_tail hx, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2 : ∫ z in (0 : ℝ)..x, pc.pi z * (m₀ * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) =
      m₀ * ((Real.exp pc.rho - Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) / pc.rho) := by
    rw [show Real.exp pc.rho = Real.exp (pc.rho * (∫ ξ in (0 : ℝ)..1, pc.pi ξ)) by
        rw [pc.hpi_int, mul_one],
      ← pc.integral_pi_mul_exp_rho_tail zero_mem_I01 hx hx.1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1, h2]; field_simp [hρ]; ring

/-- Next-cycle branching Volterra integral equation (`y < x`) for `PollingCircle.expectedSD`. -/
theorem expectedSD_volterra_gt (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hyx : y < x) :
    pc.expectedSD x y =
      pc.meanService + pc.rho * (∫ z in x..1, pc.pi z * pc.expectedSD z y) +
        pc.rho * (∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedS z 1) := by
  have hi1 : ∫ z in x..1, pc.pi z * pc.expectedSD z y =
      ∫ z in x..1, pc.pi z * (pc.meanService * nextCycleKer pc.rho (∫ ξ in z..1, pc.pi ξ)) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hx.2] at hz; rw [pc.expectedSD_of_lt (lt_of_lt_of_le hyx hz.1)]; rfl
  have hi2 : ∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedS z 1 =
      ∫ z in (0 : ℝ)..x, pc.pi z * (pc.meanService * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hx.1] at hz; rw [pc.expectedS_def, circleIntegral_of_le (hz.2.trans hx.2)]
  rw [pc.expectedSD_of_lt hyx, hi1, hi2]; exact pc.nextCycle_volterra_aux pc.meanService hx

/-- Next-cycle branching Volterra integral equation (`y < x`) for `PollingCircle.expectedSDR`. -/
theorem expectedSDR_volterra_gt (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hyx : y < x) :
    pc.expectedSDR x y =
      pc.residualServiceMean + pc.rho * (∫ z in x..1, pc.pi z * pc.expectedSDR z y) +
        pc.rho * (∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedSR z 1) := by
  have hi1 : ∫ z in x..1, pc.pi z * pc.expectedSDR z y = ∫ z in x..1, pc.pi z *
      (pc.residualServiceMean * nextCycleKer pc.rho (∫ ξ in z..1, pc.pi ξ)) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hx.2] at hz; rw [pc.expectedSDR_of_lt (lt_of_lt_of_le hyx hz.1)]; rfl
  have hi2 : ∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedSR z 1 = ∫ z in (0 : ℝ)..x, pc.pi z *
      (pc.residualServiceMean * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hx.1] at hz; rw [pc.expectedSR_def, circleIntegral_of_le (hz.2.trans hx.2)]
  rw [pc.expectedSDR_of_lt hyx, hi1, hi2]; exact pc.nextCycle_volterra_aux pc.residualServiceMean hx

/-- Contraction uniqueness for the next-cycle Volterra equation of `PollingCircle.expectedSD`
on `(y, 1]`. -/
theorem expectedSD_volterra_unique (pc : PollingCircle) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x ∈ Set.Ioc y 1, |g x| ≤ M)
    (hg_vol : ∀ x ∈ Set.Ioc y 1,
      g x = pc.meanService + pc.rho * (∫ z in x..1, pc.pi z * g z) +
        pc.rho * (∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedS z 1)) :
    ∀ x ∈ Set.Ioc y 1, g x = pc.expectedSD x y := by
  let h : ℝ → ℝ := fun z ↦ pc.meanService * pc.ncTail z
  obtain ⟨Mg, hMg⟩ := hg_bdd; obtain ⟨Mh, hMh0, hMh⟩ := (pc.gbm_nextCycle.smul pc.meanService).bdd
  obtain ⟨Mπ, hMπ0, hMπ⟩ := pc.abs_pi_bdd
  have hh_eq : ∀ z ∈ Set.Ioc y 1, pc.expectedSD z y = h z := fun z hz ↦ by
    rw [pc.expectedSD_of_lt hz.1]; dsimp only [h, ncTail, nextCycleKer]
    rw [← pc.tailPi_def, pc.tailPi_eq_sub_arrivalCDF ⟨(hy.1.trans_lt hz.1).le, hz.2⟩]
  let D : ℝ := max 0 Mg + Mh; let Δ : ℝ → ℝ := fun z ↦ g z - h z
  have hD0 : 0 ≤ D := add_nonneg (le_max_left _ _) hMh0
  have hint (fn : ℝ → ℝ) (hm : Measurable fn) (B : ℝ) (hB : ∀ z ∈ Set.Ioc y 1, |fn z| ≤ B)
      {x : ℝ} (hx : x ∈ Set.Ioc y 1) : IntervalIntegrable (fun z ↦ pc.pi z * fn z) volume x 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc x 1)) := ⟨by simp [Real.volume_Ioc]⟩
    refine ⟨(pc.hpi_meas.mul hm).aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := Mπ * max 0 B) ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMπ z ⟨(hy.1.trans_lt (hx.1.trans hz.1)).le, hz.2⟩)
      ((hB z ⟨hx.1.trans hz.1, hz.2⟩).trans (le_max_right _ _)) (abs_nonneg _) hMπ0
  have hΔ_vol : ∀ x ∈ Set.Ioc y 1, Δ x = pc.rho * (∫ z in x..1, pc.pi z * Δ z) := fun x hx ↦ by
    have hsd := pc.expectedSD_volterra_gt ⟨(hy.1.trans_lt hx.1).le, hx.2⟩ hx.1
    rw [hh_eq x hx, intervalIntegral.integral_congr (fun z hz ↦ by
        rw [Set.uIcc_of_le hx.2] at hz; rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · rw [hh_eq x hx]
        · rw [hh_eq z ⟨hx.1.trans hlt, hz.2⟩] :
        ∀ z ∈ Set.uIcc x 1, pc.pi z * pc.expectedSD z y = pc.pi z * h z)] at hsd
    dsimp only [Δ]; rw [show g x - h x =
        pc.rho * ((∫ z in x..1, pc.pi z * g z) - (∫ z in x..1, pc.pi z * h z)) by
      linarith [hg_vol x hx], ← intervalIntegral.integral_sub (hint g hg_meas Mg hMg hx)
        (hint h (pc.gbm_nextCycle.smul pc.meanService).meas Mh (fun z _ ↦ hMh z) hx)]
    exact congr_arg (pc.rho * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hpow : ∀ n : ℕ, ∀ x ∈ Set.Ioc y 1, |Δ x| ≤ pc.rho ^ n * D := Nat.rec
    (fun x hx ↦ by
      simpa using (abs_sub _ _).trans (add_le_add ((hMg x hx).trans (le_max_right _ _)) (hMh x)))
    fun n ih x hx ↦ by
      have hx01 : x ∈ I01 := ⟨(hy.1.trans_lt hx.1).le, hx.2⟩
      have hC : 0 ≤ pc.rho ^ n * D := mul_nonneg (pow_nonneg pc.rho_pos.le _) hD0
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hx.2
        (f := fun z ↦ pc.pi z * Δ z) (g := fun z ↦ (pc.rho ^ n * D) * pc.pi z)
        (ae_of_all _ fun z hz ↦ by
          have hz01 : z ∈ I01 := ⟨hx01.1.trans hz.1.le, hz.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pc.hpi_nonneg z hz01), mul_comm]
          exact mul_le_mul_of_nonneg_right (ih z ⟨hx.1.trans hz.1, hz.2⟩) (pc.hpi_nonneg z hz01))
        ((intervalIntegrable_of_mem_Icc hx01 one_mem_I01 pc.pi_intervalIntegrable).const_mul _)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
      rw [hΔ_vol x hx, abs_mul, abs_of_pos pc.rho_pos, pow_succ']
      exact (mul_le_mul_of_nonneg_left hnorm pc.rho_pos.le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pc.tailPi_le_one hx01) hC)
          pc.rho_pos.le).trans_eq (by ring))
  intro x hx
  have heq0 : Δ x = 0 := abs_nonpos_iff.mp <| ge_of_tendsto
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_const D)
    (Eventually.of_forall fun n ↦ hpow n x hx)
  rw [hh_eq x hx]; dsimp only [Δ] at heq0; linarith

/-- Next-cycle branching decomposition (`y < x`) for `PollingCircle.expectedTD`. -/
theorem expectedTD_branching_gt (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hyx : y < x) :
    pc.expectedTD x y =
      pc.expectedT 0 1 + pc.α * circleDist x 1 +
        pc.lam * pc.meanBatch * pc.α *
          (∫ u in x..1, ((∫ z in u..1, pc.pi z * pc.expectedSD z y) +
            (∫ z in (0 : ℝ)..u, pc.pi z * pc.expectedS z 1))) := by
  let H : ℝ → ℝ := fun u ↦ nextCycleKer pc.rho (∫ ξ in u..1, pc.pi ξ)
  have hH_int : IntervalIntegrable H volume x 1 :=
    (pc.gbm_nextCycle.intervalIntegrable hx.2).congr fun u hu ↦ by
      rw [Set.uIoc_of_le hx.2] at hu; dsimp only [H, ncTail]
      rw [← pc.tailPi_def, pc.tailPi_eq_sub_arrivalCDF ⟨hx.1.trans hu.1.le, hu.2⟩]
  have hcongr : pc.lam * pc.meanBatch * (∫ u in x..1,
      ((∫ z in u..1, pc.pi z * pc.expectedSD z y) +
        (∫ z in (0 : ℝ)..u, pc.pi z * pc.expectedS z 1))) = ∫ u in x..1, (H u - 1) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx.2] at hu; have hyu : y < u := lt_of_lt_of_le hyx hu.1
    have hvol := pc.expectedSD_volterra_gt ⟨hx.1.trans hu.1, hu.2⟩ hyu
    rw [pc.expectedSD_of_lt hyu] at hvol
    exact mul_left_cancel₀ pc.meanService_pos.ne' (by
      dsimp only [H, nextCycleKer]
      linear_combination ((∫ z in u..1, pc.pi z * pc.expectedSD z y) +
        (∫ z in (0 : ℝ)..u, pc.pi z * pc.expectedS z 1)) * pc.rho_def.symm - hvol)
  have hT01 : pc.expectedT 0 1 =
      pc.α * (∫ u in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) := by
    rw [← pc.expectedTD_of_le_eq_expectedT zero_mem_I01 zero_le_one,
      pc.expectedTD_of_le zero_le_one]
  rw [pc.expectedTD_of_lt hyx, hT01, circleDist_of_le hx.2,
    show pc.lam * pc.meanBatch * pc.α *
        (∫ u in x..1, ((∫ z in u..1, pc.pi z * pc.expectedSD z y) +
          (∫ z in (0 : ℝ)..u, pc.pi z * pc.expectedS z 1))) =
      pc.α * (pc.lam * pc.meanBatch *
        (∫ u in x..1, ((∫ z in u..1, pc.pi z * pc.expectedSD z y) +
          (∫ z in (0 : ℝ)..u, pc.pi z * pc.expectedS z 1)))) by ring,
    hcongr, intervalIntegral.integral_sub hH_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  dsimp only [H, nextCycleKer]; ring

end DeliveryBranching

section ConditionalDelivery

/-- Conditional expected time to delivery $\mathbb{E}[D \mid S = u, X^B = x, K = k]$ defined from
the four-part branching decomposition into server travel, residual service, other customers in the
arriving batch, and customers already present at arrival. -/
def condDelivery (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (u x : ℝ) (k : ℕ) : ℝ :=
  if u ≤ x then
    pc.expectedT u 1 + (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u 1 +
      pc.expectedS x 1 +
      (((k : ℝ) - 1) / circleIntegral u x pc.pi) * (∫ z in u..x, pc.pi z * pc.expectedS z 1) +
      (∫ z in u..1, f z u * pc.expectedS z 1)
  else
    pc.expectedTD u x + (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSDR u x +
      pc.expectedS x 1 +
      (((k : ℝ) - 1) / circleIntegral u x pc.pi) *
        ((∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedS z 1) +
          (∫ z in u..1, pc.pi z * pc.expectedSD z x)) +
      (∫ z in (0 : ℝ)..u, f z u * pc.expectedS z 1) + (∫ z in u..1, f z u * pc.expectedSD z x)

/-- Definitional formula for `PollingCircle.condDelivery`. -/
theorem condDelivery_def (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (u x : ℝ) (k : ℕ) :
    pc.condDelivery f u x k =
      if u ≤ x then
        pc.expectedT u 1 + (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u 1 +
          pc.expectedS x 1 +
          (((k : ℝ) - 1) / circleIntegral u x pc.pi) * (∫ z in u..x, pc.pi z * pc.expectedS z 1) +
          (∫ z in u..1, f z u * pc.expectedS z 1)
      else
        pc.expectedTD u x + (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSDR u x +
          pc.expectedS x 1 +
          (((k : ℝ) - 1) / circleIntegral u x pc.pi) *
            ((∫ z in (0 : ℝ)..x, pc.pi z * pc.expectedS z 1) +
              (∫ z in u..1, pc.pi z * pc.expectedSD z x)) +
          (∫ z in (0 : ℝ)..u, f z u * pc.expectedS z 1) +
          (∫ z in u..1, f z u * pc.expectedSD z x) := (rfl)

private lemma integral_pi_mul_expectedS (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (hab : a ≤ b) :
    ∫ z in a..b, pc.pi z * pc.expectedS z 1 = (1 / (pc.lam * pc.meanBatch)) *
      (Real.exp (pc.rho * (∫ ξ in a..1, pc.pi ξ)) -
        Real.exp (pc.rho * (∫ ξ in b..1, pc.pi ξ))) := by
  have hc : ∫ z in a..b, pc.pi z * pc.expectedS z 1 =
      pc.meanService * (∫ z in a..b, pc.pi z * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hab] at hz; rw [pc.expectedS_def, circleIntegral_of_le (hz.2.trans hb.2)]
    ring
  rw [hc, pc.integral_pi_mul_exp_rho_tail ha hb hab, pc.rho_def]
  field_simp [(mul_pos pc.hlam pc.meanBatch_pos).ne', pc.meanService_pos.ne']

/-- Closed-form evaluation of `PollingCircle.condDelivery` in the same-cycle regime `u ≤ x`. -/
theorem condDelivery_eq_of_le (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu_le_x : u ≤ x) (k : ℕ) :
    pc.condDelivery f u x k =
      pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
        pc.α * (∫ z in u..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
        (((k : ℝ) - 1) / circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) +
        (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
          Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) +
        (∫ z in u..1, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) := by
  have hT : pc.expectedT u 1 =
      pc.α * (∫ z in u..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) := by
    rw [← pc.expectedTD_of_le_eq_expectedT hu hu_le_x, pc.expectedTD_of_le hu_le_x]
  have hSR : pc.expectedSR u 1 =
      (pc.secondService / (2 * pc.meanService)) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) := by
    rw [pc.expectedSR_def, pc.residualServiceMean_def, circleIntegral_of_le hu.2]
  have hSx : pc.expectedS x 1 = pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) := by
    rw [pc.expectedS_def, circleIntegral_of_le hx.2]
  have hf_int : ∫ z in u..1, f z u * pc.expectedS z 1 =
      ∫ z in u..1, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hu.2] at hz; rw [pc.expectedS_def, circleIntegral_of_le hz.2]; ring
  rw [pc.condDelivery_def, ite_eq_left_iff.mpr fun h ↦ absurd hu_le_x h,
    hT, hSR, hSx, pc.integral_pi_mul_expectedS hu hx hu_le_x, hf_int]; ring

/-- Closed-form evaluation of `PollingCircle.condDelivery` in the next-cycle regime `x < u`. -/
theorem condDelivery_eq_of_lt (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_lt_u : x < u) (k : ℕ) :
    pc.condDelivery f u x k =
      pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
        pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
        pc.α * (∫ z in u..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
          pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
        (((k : ℝ) - 1) / circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) +
        (((k : ℝ) - 1) / circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - 1) +
        (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
          (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) +
        (∫ z in (0 : ℝ)..u, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
        (∫ z in u..1, pc.meanService * f z u *
          (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
            pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) := by
  have hSx : pc.expectedS x 1 = pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) := by
    rw [pc.expectedS_def, circleIntegral_of_le hx.2]
  have hbatch2 : ∫ z in u..1, pc.pi z * pc.expectedSD z x = (1 / (pc.lam * pc.meanBatch)) *
      (nextCycleKer pc.rho (∫ ξ in u..1, pc.pi ξ) +
        Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - Real.exp pc.rho - 1) := by
    have hc : ∫ z in u..1, pc.pi z * pc.expectedSD z x = pc.meanService *
        (∫ z in u..1, pc.pi z * nextCycleKer pc.rho (∫ ξ in z..1, pc.pi ξ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hu.2] at hz; rw [pc.expectedSD_of_lt (lt_of_lt_of_le hx_lt_u hz.1)]
      dsimp only [nextCycleKer]; ring
    rw [hc, pc.integral_pi_mul_nextCycle_tail hu, pc.rho_def]
    field_simp [(mul_pos pc.hlam pc.meanBatch_pos).ne', pc.meanService_pos.ne']
  have hf1 : ∫ z in (0 : ℝ)..u, f z u * pc.expectedS z 1 =
      ∫ z in (0 : ℝ)..u, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hu.1] at hz; rw [pc.expectedS_def, circleIntegral_of_le (hz.2.trans hu.2)]
      ring
  have hf2 : ∫ z in u..1, f z u * pc.expectedSD z x = ∫ z in u..1, pc.meanService * f z u *
      (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
        pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hu.2] at hz; rw [pc.expectedSD_of_lt (lt_of_lt_of_le hx_lt_u hz.1)]; ring
  have hb1 := pc.integral_pi_mul_expectedS zero_mem_I01 hx hx.1; rw [pc.hpi_int, mul_one] at hb1
  rw [pc.condDelivery_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx_lt_u.not_ge,
    pc.expectedTD_of_lt hx_lt_u, pc.expectedSDR_of_lt hx_lt_u, pc.residualServiceMean_def,
    hSx, hb1, hbatch2, hf1, hf2]; dsimp only [nextCycleKer]; ring

private lemma clear_denom_pow {w D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hw0 : w = 0 → D = 0) :
    w ^ (k - 1) * ((((k : ℝ) - 1) / w) * D) = ((k : ℝ) - 1) * w ^ (k - 2) * D := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
  rcases m with _ | n
  · simp
  · by_cases hw : w = 0
    · rw [hw0 hw, hw]; simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega, pow_succ]
      field_simp [hw]

/-- Denominator-cleared closed-form formula for `(circleIntegral u x pc.pi) ^ (k - 1) *
pc.condDelivery f u x k` in the same-cycle regime `u ≤ x` for all `1 ≤ k`. -/
theorem pow_mul_condDelivery_eq_of_le (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu_le_x : u ≤ x)
    {k : ℕ} (hk : 1 ≤ k) :
    (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k =
      (circleIntegral u x pc.pi) ^ (k - 1) *
        (pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
          pc.α * (∫ z in u..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
          (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
            Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) +
          (∫ z in u..1, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
      ((k : ℝ) - 1) * (circleIntegral u x pc.pi) ^ (k - 2) * (1 / (pc.lam * pc.meanBatch)) *
        (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
          Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) := by
  have hclear := clear_denom_pow (w := circleIntegral u x pc.pi)
    (D := (1 / (pc.lam * pc.meanBatch)) * (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
      Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)))) hk fun hw0 ↦ by
    rw [circleIntegral_of_le hu_le_x] at hw0
    have heq : ∫ ξ in u..1, pc.pi ξ = ∫ ξ in x..1, pc.pi ξ := by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc hu hx pc.pi_intervalIntegrable)
        (intervalIntegrable_of_mem_Icc hx one_mem_I01 pc.pi_intervalIntegrable)]
    rw [heq, sub_self, mul_zero]
  rw [pc.condDelivery_eq_of_le f hu hx hu_le_x k]; linear_combination hclear

/-- Denominator-cleared closed-form formula for `(circleIntegral u x pc.pi) ^ (k - 1) *
pc.condDelivery f u x k` in the next-cycle regime `x < u` for all `1 ≤ k`. -/
theorem pow_mul_condDelivery_eq_of_lt (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_lt_u : x < u)
    {k : ℕ} (hk : 1 ≤ k) :
    (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k =
      (circleIntegral u x pc.pi) ^ (k - 1) *
        (pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
          pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
          pc.α * (∫ z in u..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
            pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
          (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
            (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
              pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) +
          (∫ z in (0 : ℝ)..u,
            pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
          (∫ z in u..1, pc.meanService * f z u *
            (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
              pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))))) +
      ((k : ℝ) - 1) * (circleIntegral u x pc.pi) ^ (k - 2) * (1 / (pc.lam * pc.meanBatch)) *
        ((Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) +
          (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - 1)) := by
  have hclear := clear_denom_pow (w := circleIntegral u x pc.pi)
    (D := (1 / (pc.lam * pc.meanBatch)) *
      ((Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) +
        (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
          pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - 1)))
    hk fun hw0 ↦ by
      rw [circleIntegral_of_lt hx_lt_u] at hw0
      have hnn1 : 0 ≤ ∫ ξ in u..1, pc.pi ξ := intervalIntegral.integral_nonneg hu.2 fun z hz ↦
        pc.hpi_nonneg z ⟨hu.1.trans hz.1, hz.2⟩
      have hnn2 : 0 ≤ ∫ ξ in (0 : ℝ)..x, pc.pi ξ := intervalIntegral.integral_nonneg hx.1 fun z hz ↦
        pc.hpi_nonneg z ⟨hz.1, hz.2.trans hx.2⟩
      have hu0 : ∫ ξ in u..1, pc.pi ξ = 0 := by linarith
      have hx1 : ∫ ξ in x..1, pc.pi ξ = 1 := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_mem_Icc zero_mem_I01 hx pc.pi_intervalIntegrable)
          (intervalIntegrable_of_mem_Icc hx one_mem_I01 pc.pi_intervalIntegrable), pc.hpi_int]
      rw [hu0, hx1]; simp
  rw [pc.condDelivery_eq_of_lt f hu hx hx_lt_u k]; linear_combination hclear

/-- Unconditional expected time to delivery $\mathbb{E}[D]$ associated with a customer-spread
function `f`, integrating over stationary server location `u`, furthest customer location `x`, and
batch size `k ≥ 1`. -/
def expectedDeliveryOfSpread (pc : PollingCircle) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
    (∑' k : ℕ, if k = 0 then 0 else
      pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
        (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k)

/-- Definitional formula for `PollingCircle.expectedDeliveryOfSpread`. -/
theorem expectedDeliveryOfSpread_def (pc : PollingCircle) (f : ℝ → ℝ → ℝ) :
    pc.expectedDeliveryOfSpread f =
      ∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        (∑' k : ℕ, if k = 0 then 0 else
          pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
            (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k) := (rfl)

private lemma integrable_secondFact_pow (pc : PollingCircle) {w : ℝ} (hw : w ∈ I01) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2)) pc.batchLaw ∧
      ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  have hbd : ∀ k : ℕ, ‖(k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2)‖ ≤ (k : ℝ) * ((k : ℝ) - 1) ∧
      (k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2) ≤ (k : ℝ) * ((k : ℝ) - 1) := fun k ↦ by
    rcases k with _ | k
    · norm_num
    · have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      have hp := mul_le_of_le_one_right hk0 (pow_le_one₀ hw.1 hw.2 (n := k + 1 - 2))
      exact ⟨(Real.norm_of_nonneg (mul_nonneg hk0 (pow_nonneg hw.1 _))).symm ▸ hp, hp⟩
  exact ⟨pc.integrable_secondFact_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ (hbd k).1),
    fun k ↦ (hbd k).2⟩

private lemma tsum_pi_pow_cond (pc : PollingCircle) {u x A B C : ℝ} (hu : u ∈ I01) (hx : x ∈ I01)
    {c : ℕ → ℝ} (hc : ∀ k : ℕ, 1 ≤ k →
      (circleIntegral u x pc.pi) ^ (k - 1) * c k =
        (circleIntegral u x pc.pi) ^ (k - 1) * A +
          ((k : ℝ) - 1) * (circleIntegral u x pc.pi) ^ (k - 2) * B * C) :
    (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
        (circleIntegral u x pc.pi) ^ (k - 1) * c k) =
      pc.pi x * (pc.pgfKDeriv (circleIntegral u x pc.pi) * A +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * B * C) := by
  let w := circleIntegral u x pc.pi
  have hw : w ∈ I01 := ⟨circleIntegral_nonneg hu hx pc.hpi_nonneg, pc.piCirc_le_one hu hx⟩
  have hi1 : Integrable (fun k : ℕ ↦ (k : ℝ) * w ^ (k - 1)) pc.batchLaw :=
    pc.integrable_natCast_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_nonneg (pow_nonneg hw.1 _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ hw.1 hw.2))
  have hi2 := (pc.integrable_secondFact_pow hw).1
  let c1 := pc.pi x * A; let c2 := pc.pi x * (B * C)
  have hi_sum : Integrable (fun k : ℕ ↦
      c1 * ((k : ℝ) * w ^ (k - 1)) + c2 * ((k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2))) pc.batchLaw :=
    (hi1.const_mul c1).add (hi2.const_mul c2)
  have hcongr : (fun k : ℕ ↦ if k = 0 then 0 else
        pc.batchLaw.real {k} * (k : ℝ) * pc.pi x * w ^ (k - 1) * c k) =
      fun k : ℕ ↦ pc.batchLaw.real {k} •
        (c1 * ((k : ℝ) * w ^ (k - 1)) + c2 * ((k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2))) := by
    ext k; rcases k with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul]
      linear_combination pc.batchLaw.real {m + 1} * ((m + 1 : ℕ) : ℝ) * pc.pi x *
        hc (m + 1) (Nat.succ_pos m)
  dsimp only [w] at hcongr hi_sum hi1 hi2
  rw [hcongr, ← integral_countable hi_sum, integral_add (hi1.const_mul c1) (hi2.const_mul c2),
    integral_const_mul, integral_const_mul, ← pc.pgfKDeriv_def, ← pc.pgfKDeriv2_def]
  dsimp only [c1, c2]; ring

/-- Summation over batch size `k ≥ 1` of the conditional delivery series in the same-cycle regime
`u ≤ x`, expressed in terms of `pc.pgfKDeriv` and `pc.pgfKDeriv2`. -/
theorem tsum_condDelivery_of_le (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu_le_x : u ≤ x) :
    (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
        (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k) =
      pc.pi x *
        (pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
            pc.α * (∫ z in u..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
            (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
              Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) +
            (∫ z in u..1, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)))) :=
  pc.tsum_pi_pow_cond hu hx fun _ hk ↦ pc.pow_mul_condDelivery_eq_of_le f hu hx hu_le_x hk

/-- Summation over batch size `k ≥ 1` of the conditional delivery series in the next-cycle regime
`x < u`, expressed in terms of `pc.pgfKDeriv` and `pc.pgfKDeriv2`. -/
theorem tsum_condDelivery_of_lt (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_lt_u : x < u) :
    (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
        (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k) =
      pc.pi x *
        (pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
            pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
            pc.α * (∫ z in u..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
              pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
            (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
              (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
                pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) +
            (∫ z in (0 : ℝ)..u,
              pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
            (∫ z in u..1, pc.meanService * f z u *
              (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
                pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))))) +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          ((Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
              Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) +
            (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
              pc.rho * (∫ ω in u..1, pc.pi ω) *
                Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - 1))) :=
  pc.tsum_pi_pow_cond hu hx fun _ hk ↦ pc.pow_mul_condDelivery_eq_of_lt f hu hx hx_lt_u hk

private lemma gbm_pgfK_clamped (pc : PollingCircle) :
    GlobalBM (fun w : ℝ ↦ pc.pgfKDeriv (max 0 (min 1 w))) ∧
      GlobalBM (fun w : ℝ ↦ pc.pgfKDeriv2 (max 0 (min 1 w))) := by
  have hm_cl : Measurable (fun w : ℝ ↦ max (0 : ℝ) (min 1 w)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hcl : ∀ w : ℝ, max (0 : ℝ) (min 1 w) ∈ I01 :=
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsm1 : StronglyMeasurable (Function.uncurry fun z (k : ℕ) ↦ (k : ℝ) * z ^ (k - 1)) :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp measurable_snd).mul
      (measurable_fst.pow ((Measurable.of_discrete (f := fun k : ℕ ↦ k - 1)).comp measurable_snd))
      |>.stronglyMeasurable
  have hsm2 : StronglyMeasurable
      (Function.uncurry fun z (k : ℕ) ↦ (k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2)) :=
    (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1))).comp measurable_snd).mul
      (measurable_fst.pow ((Measurable.of_discrete (f := fun k : ℕ ↦ k - 2)).comp measurable_snd)))
      |>.stronglyMeasurable
  have hm1 : Measurable pc.pgfKDeriv := (funext pc.pgfKDeriv_def) ▸
    (hsm1.integral_prod_right (ν := pc.batchLaw)).measurable
  have hm2 : Measurable pc.pgfKDeriv2 := (funext pc.pgfKDeriv2_def) ▸
    (hsm2.integral_prod_right (ν := pc.batchLaw)).measurable
  refine ⟨⟨hm1.comp hm_cl, pc.meanBatch, pc.meanBatch_pos.le, fun w ↦
      (abs_of_nonneg (pc.pgfKDeriv_nonneg (hcl w).1)).symm ▸
        pc.pgfKDeriv_le_meanBatch (hcl w).1 (hcl w).2⟩,
    ⟨hm2.comp hm_cl, pc.secondFactBatch, pc.secondFactBatch_nonneg, fun w ↦ ?_⟩⟩
  rw [abs_of_nonneg (pc.pgfKDeriv2_nonneg (hcl w).1), pc.pgfKDeriv2_def, pc.secondFactBatch_def]
  exact integral_mono (pc.integrable_secondFact_pow (hcl w)).1
    pc.integrable_secondFact_batchLaw (pc.integrable_secondFact_pow (hcl w)).2

/-- Split-integral decomposition of `PollingCircle.expectedDeliveryOfSpread` separating the
same-cycle arc `x ∈ [u, 1]` and the next-cycle arc `x ∈ [0, u]` for any `f` in `InCPi pc`. -/
theorem expectedDeliveryOfSpread_eq_split (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf : InCPi pc f) :
    pc.expectedDeliveryOfSpread f =
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in u..1,
        (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
          (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k)) +
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..u,
        (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
          (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k)) := by
  obtain ⟨hm_f, hf_nn, C, hC0, hf_bd⟩ := (inCPi_iff pc f).mp hf
  obtain ⟨Mπ, hMπ0, hMπ⟩ := pc.abs_pi_bdd; obtain ⟨hg1, hg2⟩ := pc.gbm_pgfK_clamped
  have hpi0 := GlobalBM.ind measurableSet_Icc (pc.hpi_meas.indicator measurableSet_Icc) hMπ0 hMπ
  have hsd0 := GlobalBM.ind measurableSet_Icc
    (pc.measurable_serverDensity.indicator measurableSet_Icc)
    (add_nonneg (mul_nonneg pc.rho_pos.le hMπ0) zero_le_one) fun u hu ↦ by
      rw [abs_of_pos (pc.serverDensity_pos hu), pc.serverDensity_def]
      nlinarith [le_abs_self (pc.pi u), hMπ u hu, pc.rho_pos]
  have hr0 := GlobalBM.ind measurableSet_Icc
    (g := fun u ↦ pc.rho * pc.pi u / pc.serverDensity u)
    ((((measurable_const (a := pc.rho)).mul pc.hpi_meas).div
      pc.measurable_serverDensity).indicator measurableSet_Icc) zero_le_one fun u hu ↦ by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg u hu))
        (pc.serverDensity_pos hu).le)]
      exact (div_le_one (pc.serverDensity_pos hu)).mpr
        (by rw [pc.serverDensity_def]; linarith [pc.one_sub_rho_pos])
  have hf0 : GlobalBM (fun p : ℝ × ℝ ↦ (I01 ×ˢ I01).indicator (Function.uncurry f) (p.2, p.1)) :=
    (GlobalBM.ind (measurableSet_Icc.prod measurableSet_Icc) hm_f (mul_nonneg hC0 hMπ0)
      fun q hq ↦ by
        rw [Function.uncurry_apply_pair, abs_of_nonneg (hf_nn _ hq.1 _ hq.2)]
        exact (hf_bd _ hq.1 _ hq.2).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hMπ _ hq.1)) hC0)).comp
      (measurable_snd.prodMk measurable_fst)
  have hm_w := measurable_indicator_circleIntegral pc.pi_intervalIntegrable
  have hm_le : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hm_ge : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have he := pc.gbm_expTail; have hnc := pc.gbm_nextCycle
  let cR := pc.secondService / (2 * pc.meanService); let cLK := 1 / (pc.lam * pc.meanBatch)
  let cT := pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))
  have hM_le := (hpi0.comp measurable_snd).mul (((hg1.comp hm_w).mul
      ((((he.comp measurable_snd).smul pc.meanService).add
        (((he.comp measurable_snd).integral_filter hm_le |>.smul pc.α).comp measurable_fst)).add
        (((hr0.mul (he.smul cR)).comp measurable_fst).add
          (((hf0.smul pc.meanService).mul (he.comp measurable_snd)).integral_filter hm_le |>.comp
            measurable_fst)))).add
    ((hg2.comp hm_w).mul (((he.comp measurable_fst).sub (he.comp measurable_snd)).smul cLK)))
  have hM_lt := (hpi0.comp measurable_snd).mul (((hg1.comp hm_w).mul
      (((((he.comp measurable_snd).smul pc.meanService).add (GlobalBM.const cT)).add
        (((hnc.comp measurable_snd).integral_filter hm_le |>.smul pc.α).comp measurable_fst)).add
        (((hr0.mul (hnc.smul cR)).comp measurable_fst).add
          ((((hf0.smul pc.meanService).mul (he.comp measurable_snd)).integral_filter hm_ge |>.add
            ((hf0.smul pc.meanService).mul (hnc.comp measurable_snd) |>.integral_filter hm_le)).comp
            measurable_fst)))).add
    ((hg2.comp hm_w).mul ((((he.comp measurable_fst).sub (he.comp measurable_snd)).add
      ((hnc.sub (GlobalBM.const 1)).comp measurable_fst)).smul cLK)))
  obtain ⟨M_le, hBM_le, rfl_le⟩ : ∃ M_le, GlobalBM M_le ∧ M_le = _ := ⟨_, hM_le, rfl⟩
  obtain ⟨M_lt, hBM_lt, rfl_lt⟩ : ∃ M_lt, GlobalBM M_lt ∧ M_lt = _ := ⟨_, hM_lt, rfl⟩
  let inner : ℝ → ℝ → ℝ := fun u x ↦ ∑' k : ℕ, if k = 0 then 0 else
    pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
      (circleIntegral u x pc.pi) ^ (k - 1) * pc.condDelivery f u x k
  have ht_eq : ∀ z ∈ I01, 1 - pc.arrivalCDF z = ∫ ξ in z..1, pc.pi ξ :=
    fun _ hz ↦ (pc.tailPi_eq_sub_arrivalCDF hz).symm
  have heq_le : ∀ u ∈ I01, ∀ x ∈ I01, u ≤ x → inner u x = M_le (u, x) := fun u hu x hx hux ↦ by
    have hw : circleIntegral u x pc.pi ∈ I01 :=
      ⟨circleIntegral_nonneg hu hx pc.hpi_nonneg, pc.piCirc_le_one hu hx⟩
    rw [rfl_le]; dsimp only [inner, cR, cLK, expTail]
    rw [pc.tsum_condDelivery_of_le f hu hx hux, Set.indicator_of_mem hx, Set.indicator_of_mem hu,
      Set.indicator_of_mem (Set.mk_mem_prod hu hx), min_eq_right hw.2, max_eq_right hw.1,
      ht_eq u hu, ht_eq x hx,
      integral_u_one_eq hu (g' := fun z ↦ Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))
        fun z hz ↦ by rw [ht_eq z hz],
      integral_u_one_eq hu
        (g' := fun z ↦ pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))
        fun z hz ↦ by
          rw [Set.indicator_of_mem (Set.mk_mem_prod hz hu), Function.uncurry_apply_pair,
            ht_eq z hz]]
    ring
  have heq_lt : ∀ u ∈ I01, ∀ x ∈ I01, x < u → inner u x = M_lt (u, x) := fun u hu x hx hxu ↦ by
    have hw : circleIntegral u x pc.pi ∈ I01 :=
      ⟨circleIntegral_nonneg hu hx pc.hpi_nonneg, pc.piCirc_le_one hu hx⟩
    rw [rfl_lt]; dsimp only [inner, cR, cLK, cT, expTail, ncTail, nextCycleKer]
    rw [pc.tsum_condDelivery_of_lt f hu hx hxu, Set.indicator_of_mem hx, Set.indicator_of_mem hu,
      Set.indicator_of_mem (Set.mk_mem_prod hu hx), min_eq_right hw.2, max_eq_right hw.1,
      ht_eq u hu, ht_eq x hx,
      integral_u_one_eq hu (g' := fun z ↦ Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
          pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))
        fun z hz ↦ by rw [ht_eq z hz],
      integral_zero_u_eq hu
        (g' := fun z ↦ pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))
        fun z hz ↦ by
          rw [Set.indicator_of_mem (Set.mk_mem_prod hz hu), Function.uncurry_apply_pair,
            ht_eq z hz],
      integral_u_one_eq hu (g' := fun z ↦ pc.meanService * f z u *
          (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
            pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))))
        fun z hz ↦ by
          rw [Set.indicator_of_mem (Set.mk_mem_prod hz hu), Function.uncurry_apply_pair,
            ht_eq z hz]]
    ring
  have hi_u1 : IntervalIntegrable (fun u ↦ pc.serverDensity u * ∫ x in u..1, inner u x)
      volume 0 1 :=
    ((hsd0.mul (hBM_le.integral_filter hm_le)).intervalIntegrable zero_le_one).congr fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu; have hu01 : u ∈ I01 := ⟨hu.1.le, hu.2⟩
      rw [Set.indicator_of_mem hu01, integral_u_one_eq hu01 (g' := fun x ↦ M_le (u, x))
        fun _ _ ↦ rfl]
      exact congr_arg (pc.serverDensity u * ·) (intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hu01.2] at hx
        exact (heq_le u hu01 x ⟨hu01.1.trans hx.1, hx.2⟩ hx.1).symm)
  have hi_0u : IntervalIntegrable (fun u ↦ pc.serverDensity u * ∫ x in (0 : ℝ)..u, inner u x)
      volume 0 1 :=
    ((hsd0.mul (hBM_lt.integral_filter hm_ge)).intervalIntegrable zero_le_one).congr fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu; have hu01 : u ∈ I01 := ⟨hu.1.le, hu.2⟩
      rw [Set.indicator_of_mem hu01, integral_zero_u_eq hu01 (g' := fun x ↦ M_lt (u, x))
        fun _ _ ↦ rfl]
      refine congr_arg (pc.serverDensity u * ·) (intervalIntegral.integral_congr_ae
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton u)) fun x hne hx ↦ ?_))
      rw [Set.uIoc_of_le hu01.1] at hx
      exact (heq_lt u hu01 x ⟨hx.1.le, hx.2.trans hu01.2⟩ (lt_of_le_of_ne hx.2 hne)).symm
  rw [pc.expectedDeliveryOfSpread_def, ← intervalIntegral.integral_add hi_u1 hi_0u]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hs_0u : IntervalIntegrable (inner u) volume 0 u :=
    (((hBM_lt.comp ((measurable_const (a := u)).prodMk measurable_id)).intervalIntegrable
      hu.1).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton u)) fun x hne hx ↦ by
          rw [Set.uIoc_of_le hu.1] at hx
          exact (heq_lt u hu x ⟨hx.1.le, hx.2.trans hu.2⟩ (lt_of_le_of_ne hx.2 hne)).symm)))
  have hs_u1 : IntervalIntegrable (inner u) volume u 1 :=
    ((hBM_le.comp ((measurable_const (a := u)).prodMk measurable_id)).intervalIntegrable
      hu.2).congr fun x hx ↦ by
      rw [Set.uIoc_of_le hu.2] at hx
      exact (heq_le u hu x ⟨hu.1.trans hx.1.le, hx.2⟩ hx.1.le).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hs_0u hs_u1]
  dsimp only [inner]; ring

/-- Closed-form PGF-derivative split-integral representation of
`PollingCircle.expectedDeliveryOfSpread` for any `f` in `InCPi pc`, separating `x ∈ [u, 1]` and
`x ∈ [0, u]` and summing the batch-size series into `pc.pgfKDeriv` and `pc.pgfKDeriv2`. -/
theorem expectedDeliveryOfSpread_eq_pgf_split (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf : InCPi pc f) :
    pc.expectedDeliveryOfSpread f =
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in u..1, pc.pi x *
        (pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
            pc.α * (∫ z in u..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
            (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
              Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) +
            (∫ z in u..1, pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
            Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))))) +
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..u, pc.pi x *
        (pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.meanService * Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ)) +
            pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
            pc.α * (∫ z in u..1, (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
              pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) +
            (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
              (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
                pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) +
            (∫ z in (0 : ℝ)..u,
              pc.meanService * f z u * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
            (∫ z in u..1, pc.meanService * f z u *
              (Real.exp (pc.rho + pc.rho * (∫ ξ in z..1, pc.pi ξ)) -
                pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))))) +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          ((Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
              Real.exp (pc.rho * (∫ ξ in x..1, pc.pi ξ))) +
            (Real.exp (pc.rho + pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
              pc.rho * (∫ ω in u..1, pc.pi ω) *
                Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - 1)))) := by
  rw [pc.expectedDeliveryOfSpread_eq_split hf]; congr 1
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu; congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hu.2] at hx
    exact pc.tsum_condDelivery_of_le f hu ⟨hu.1.trans hx.1, hx.2⟩ hx.1
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu; congr 1
    refine intervalIntegral.integral_congr_ae
      (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton u)) fun x hne hx ↦ ?_)
    rw [Set.uIoc_of_le hu.1] at hx
    exact pc.tsum_condDelivery_of_lt f hu ⟨hx.1.le, hx.2.trans hu.2⟩ (lt_of_le_of_ne hx.2 hne)

end ConditionalDelivery

end PollingCircle

end Papers.arxiv_2503_04448
