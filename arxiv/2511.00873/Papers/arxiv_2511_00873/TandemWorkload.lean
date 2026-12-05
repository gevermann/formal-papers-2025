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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_00873.PhaseShift

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Tandem Busy-Time Antiderivative and Finite-Lookback Reich Workload

This module establishes the station-0 busy-time antiderivative (`prim0`,
`intervalIntegral_fract_lt`) and the station-1 finite-lookback Reich workload (`reichWorkload1`)
satisfying the Skorohod reflection identity on all real intervals (`reichWorkload1_skorohod`) and
exact phase-shift invariance (`reichWorkload1_shiftMod`).

## Main declarations

* `prim0`, `intervalIntegral_fract_lt`: busy-time antiderivative for deterministic station 0.
* `M1`, `N1`, `workVal`, `reichWorkload1`: explicit finite-lookback Reich workload for station 1.
* `workVal_le_reichWorkload1`, `reichWorkload1_skorohod`, `reichWorkload1_shiftMod`: variational
  characterization, real-line Skorohod identity, and circular phase-shift invariance.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section Station0Antiderivative

/-- Antiderivative $\int \mathbf{1}_{\{\mathrm{fract}(y) < d_0\}}\,\mathrm{d}y$ for the
periodic $D/D/1$ busy-time indicator on station 0 with service time $d_0 \in [0, 1]$. -/
def prim0 (d₀ y : ℝ) : ℝ := d₀ * (⌊y⌋ : ℝ) + min (Int.fract y) d₀

/-- Definitional equation for `prim0`. -/
lemma prim0_def (d₀ y : ℝ) : prim0 d₀ y = d₀ * (⌊y⌋ : ℝ) + min (Int.fract y) d₀ := rfl

private lemma measurable_intCast_real : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top

private lemma measurable_fract : Measurable (Int.fract : ℝ → ℝ) :=
  measurable_id.sub (measurable_intCast_real.comp Int.measurable_floor)

/-- Interval-integrability helper for boolean indicator functions on `ℝ`. -/
lemma intervalIntegrable_ind {f : ℝ → Prop} [DecidablePred f]
    (hf : MeasurableSet {s | f s}) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ if f s then (1 : ℝ) else 0) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (Measurable.ite hf measurable_const measurable_const).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by dsimp only; split_ifs <;> simp)

private lemma intervalIntegral_eq_const_mul {f : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hf : ∀ s ∈ Set.Ioo u v, f s = c) : ∫ s in u..v, f s = c * (v - u) := by
  have hc : ∫ s in u..v, f s = ∫ _ in u..v, c := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ v by rw [ae_iff]; simp] with s hs hm
    exact hf s ⟨hm.1, lt_of_le_of_ne hm.2 hs⟩
  rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma intervalIntegral_fract_lt_unit {d₀ : ℝ} (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1)
    (k : ℤ) {a b : ℝ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 1) :
    ∫ s in a..b, (if Int.fract s < d₀ then (1 : ℝ) else 0) = prim0 d₀ b - prim0 d₀ a := by
  have hprim : ∀ y : ℝ, (k : ℝ) ≤ y → y ≤ (k : ℝ) + 1 →
      prim0 d₀ y = d₀ * (k : ℝ) + min (y - (k : ℝ)) d₀ := fun y hy1 hy2 ↦ by
    unfold prim0
    rcases eq_or_lt_of_le hy2 with rfl | hlt
    · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by exact_mod_cast Int.floor_intCast (k + 1)
      rw [hfl, show Int.fract ((k : ℝ) + 1) = 0 by rw [Int.fract, hfl]; push_cast; ring,
        min_eq_left hd₀0, min_eq_right (by linarith)]
      push_cast; ring
    · have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy1, hlt⟩
      rw [hfl, Int.fract, hfl]
  rw [hprim b (ha.trans hab) hb, hprim a ha (hab.trans hb)]
  have hint := intervalIntegrable_ind (f := fun s : ℝ ↦ Int.fract s < d₀)
    (measurableSet_lt measurable_fract measurable_const)
  set m : ℝ := max a (min b ((k : ℝ) + d₀))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a m) (hint m b),
    intervalIntegral_eq_const_mul (c := (1 : ℝ)) (le_max_left _ _) fun s hs ↦ by
      have hm : m ≤ (k : ℝ) + d₀ := max_le
        (((lt_max_iff.mp (hs.1.trans hs.2)).resolve_left (lt_irrefl a)).le.trans (min_le_right _ _))
        (min_le_right _ _)
      have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨ha.trans hs.1.le, by linarith [hs.2]⟩
      simp [Int.fract, hfl, show s - (k : ℝ) < d₀ by linarith [hs.2]],
    intervalIntegral_eq_const_mul (c := (0 : ℝ)) (max_le hab (min_le_left _ _)) fun s hs ↦ by
      have hm : (k : ℝ) + d₀ ≤ m := le_trans (le_min
        ((min_lt_iff.mp ((le_max_right _ _).trans_lt (hs.1.trans hs.2))).resolve_left
          (lt_irrefl b)).le le_rfl) (le_max_right _ _)
      have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hs.1], hs.2.trans_le hb⟩
      simp [Int.fract, hfl, show ¬ s - (k : ℝ) < d₀ by linarith [hs.1]]]
  rcases le_total b ((k : ℝ) + d₀) with h1 | h1
  · rw [show max a (min b ((k : ℝ) + d₀)) = b by rw [min_eq_left h1, max_eq_right hab],
      min_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h1, min_eq_right (by linarith : d₀ ≤ b - (k : ℝ))]
    rcases le_total a ((k : ℝ) + d₀) with h2 | h2
    · rw [max_eq_right h2, min_eq_left (by linarith)]; ring
    · rw [max_eq_left h2, min_eq_right (by linarith)]; ring

/-- Exact busy-time integral on station 0 over any interval `[a, b]` with `a ≤ b` and
`d₀ ∈ [0, 1]`. -/
lemma intervalIntegral_fract_lt {d₀ : ℝ} (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, (if Int.fract s < d₀ then (1 : ℝ) else 0) = prim0 d₀ b - prim0 d₀ a := by
  have hint := intervalIntegrable_ind (f := fun s : ℝ ↦ Int.fract s < d₀)
    (measurableSet_lt measurable_fract measurable_const)
  generalize hn : (⌊b⌋ - ⌊a⌋).toNat = n
  have hn' : (n : ℤ) = ⌊b⌋ - ⌊a⌋ := hn ▸ Int.toNat_of_nonneg (by linarith [Int.floor_mono hab])
  induction n generalizing a b with
  | zero =>
    exact intervalIntegral_fract_lt_unit hd₀0 hd₀1 ⌊a⌋ (Int.floor_le a) hab
      (by rw [show ⌊a⌋ = ⌊b⌋ by omega]; exact (Int.lt_floor_add_one b).le)
  | succ n ih =>
    set c : ℝ := (⌊a⌋ : ℝ) + 1
    have hcb : c ≤ b := by
      have h1 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast (by omega : ⌊a⌋ + 1 ≤ ⌊b⌋)
      exact (show c = ((⌊a⌋ + 1 : ℤ) : ℝ) by dsimp [c]; push_cast; ring) ▸ h1.trans (Int.floor_le b)
    have hflc : ⌊c⌋ = ⌊a⌋ + 1 := by
      dsimp [c]; rw [show (⌊a⌋ : ℝ) + 1 = ((⌊a⌋ + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c b),
      intervalIntegral_fract_lt_unit hd₀0 hd₀1 ⌊a⌋ (Int.floor_le a)
        (Int.lt_floor_add_one a).le le_rfl,
      ih hcb (by omega) (by omega)]
    ring

end Station0Antiderivative

section ReichWorkload

/-- Superposed closed-interval arrival count at station 1 from station 0 departures (phase
`x₁ + d₀`, period `1`) and exogenous station-1 arrivals (phase `x₂`, period `p₂`). -/
def M1 (d₀ p₂ x₁ x₂ u t : ℝ) : ℤ := closedCount (x₁ + d₀) 1 u t + closedCount x₂ p₂ u t

/-- Definitional equation for `M1`. -/
lemma M1_def (d₀ p₂ x₁ x₂ u t : ℝ) :
    M1 d₀ p₂ x₁ x₂ u t = closedCount (x₁ + d₀) 1 u t + closedCount x₂ p₂ u t := rfl

/-- Superposed half-open-interval arrival count at station 1 over `(a, b]`. -/
def N1 (d₀ p₂ x₁ x₂ a b : ℝ) : ℤ := openClosedCount (x₁ + d₀) 1 a b + openClosedCount x₂ p₂ a b

/-- Definitional equation for `N1`. -/
lemma N1_def (d₀ p₂ x₁ x₂ a b : ℝ) :
    N1 d₀ p₂ x₁ x₂ a b = openClosedCount (x₁ + d₀) 1 a b + openClosedCount x₂ p₂ a b := rfl

/-- Reich workload candidate `d₁ * M1(u, t) - (t - u)`. -/
def workVal (d₀ d₁ p₂ x₁ x₂ t u : ℝ) : ℝ := d₁ * (M1 d₀ p₂ x₁ x₂ u t : ℝ) - (t - u)

/-- Definitional equation for `workVal`. -/
lemma workVal_def (d₀ d₁ p₂ x₁ x₂ t u : ℝ) :
    workVal d₀ d₁ p₂ x₁ x₂ t u = d₁ * (M1 d₀ p₂ x₁ x₂ u t : ℝ) - (t - u) := rfl

/-- Nonemptiness of `Finset.range (n + 1)`. -/
lemma range_succ_nonempty (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩

/-- Explicit finite-lookback Reich workload $\sup_{u \le t} (d_1 M_1(u, t) - (t - u)) \vee 0$
using `M + 1` backward lattice points from each arrival stream. -/
def reichWorkload1 (d₀ d₁ p₂ : ℝ) (M : ℕ) (x₁ x₂ t : ℝ) : ℝ :=
  max 0 (max
    ((Finset.range (M + 1)).sup' (range_succ_nonempty M) fun j : ℕ ↦
      workVal d₀ d₁ p₂ x₁ x₂ t (lastArr (x₁ + d₀) 1 t - (j : ℝ)))
    ((Finset.range (M + 1)).sup' (range_succ_nonempty M) fun j : ℕ ↦
      workVal d₀ d₁ p₂ x₁ x₂ t (lastArr x₂ p₂ t - p₂ * (j : ℝ))))

/-- Definitional equation for `reichWorkload1`. -/
lemma reichWorkload1_def (d₀ d₁ p₂ : ℝ) (M : ℕ) (x₁ x₂ t : ℝ) :
    reichWorkload1 d₀ d₁ p₂ M x₁ x₂ t =
      max 0 (max
        ((Finset.range (M + 1)).sup' (range_succ_nonempty M) fun j : ℕ ↦
          workVal d₀ d₁ p₂ x₁ x₂ t (lastArr (x₁ + d₀) 1 t - (j : ℝ)))
        ((Finset.range (M + 1)).sup' (range_succ_nonempty M) fun j : ℕ ↦
          workVal d₀ d₁ p₂ x₁ x₂ t (lastArr x₂ p₂ t - p₂ * (j : ℝ)))) := rfl

/-- Nonnegativity of `reichWorkload1`. -/
lemma reichWorkload1_nonneg (d₀ d₁ p₂ : ℝ) (M : ℕ) (x₁ x₂ t : ℝ) :
    0 ≤ reichWorkload1 d₀ d₁ p₂ M x₁ x₂ t := le_max_left _ _

private lemma measurable_sup'_range {α : Type*} [MeasurableSpace α] (N : ℕ)
    (f : ℕ → α → ℝ) (hf : ∀ j, Measurable (f j)) :
    Measurable fun a ↦ (Finset.range (N + 1)).sup' (range_succ_nonempty N) (f · a) := by
  induction N with
  | zero => simpa using hf 0
  | succ n ih =>
    have hEq : (fun a ↦ (Finset.range (n + 1 + 1)).sup' (range_succ_nonempty (n + 1)) (f · a)) =
        fun a ↦ max ((Finset.range (n + 1)).sup' (range_succ_nonempty n) (f · a))
          (f (n + 1) a) := by
      ext a
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j hj ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with h1 | rfl
        · exact (Finset.le_sup' (f · a) (Finset.mem_range.mpr h1)).trans (le_max_left _ _)
        · exact le_max_right _ _
      · exact max_le
          (Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' (f · a)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
          (Finset.le_sup' (f · a) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    rw [hEq]
    exact ih.max (hf (n + 1))

/-- Joint measurability of `reichWorkload1 d₀ d₁ p₂ M (f₁ a) (f₂ a) (ft a)`. -/
lemma measurable_reichWorkload1_of {α : Type*} [MeasurableSpace α] {d₀ d₁ p₂ : ℝ} {M : ℕ}
    {f₁ f₂ ft : α → ℝ} (h1 : Measurable f₁) (h2 : Measurable f₂) (ht : Measurable ft) :
    Measurable fun a ↦ reichWorkload1 d₀ d₁ p₂ M (f₁ a) (f₂ a) (ft a) := by
  have hfl : ∀ (f g : α → ℝ) (k : ℝ), Measurable f → Measurable g →
      Measurable fun a ↦ (⌊(f a - g a) / k⌋ : ℝ) := fun _ _ k hf hg ↦
    measurable_intCast_real.comp (Int.measurable_floor.comp ((hf.sub hg).div_const k))
  have hcl : ∀ (f g : α → ℝ) (k : ℝ), Measurable f → Measurable g →
      Measurable fun a ↦ (⌈(f a - g a) / k⌉ : ℝ) := fun _ _ k hf hg ↦
    measurable_intCast_real.comp (Int.measurable_ceil.comp ((hf.sub hg).div_const k))
  have hc0 := h1.add_const d₀
  have hwk : ∀ u : α → ℝ, Measurable u →
      Measurable fun a ↦ workVal d₀ d₁ p₂ (f₁ a) (f₂ a) (ft a) (u a) := fun u hu ↦ by
    have hM : Measurable fun a ↦ (M1 d₀ p₂ (f₁ a) (f₂ a) (u a) (ft a) : ℝ) := by
      rw [show (fun a ↦ (M1 d₀ p₂ (f₁ a) (f₂ a) (u a) (ft a) : ℝ)) = fun a ↦
          ((⌊(ft a - (f₁ a + d₀)) / 1⌋ : ℝ) + 1 - (⌈(u a - (f₁ a + d₀)) / 1⌉ : ℝ)) +
          ((⌊(ft a - f₂ a) / p₂⌋ : ℝ) + 1 - (⌈(u a - f₂ a) / p₂⌉ : ℝ)) by
        ext a; unfold M1; rw [closedCount_def, closedCount_def]; push_cast; ring]
      exact (((hfl _ _ 1 ht hc0).add_const 1).sub (hcl _ _ 1 hu hc0)).add
        (((hfl _ _ p₂ ht h2).add_const 1).sub (hcl _ _ p₂ hu h2))
    exact (hM.const_mul d₁).sub (ht.sub hu)
  exact measurable_const.max <|
    (measurable_sup'_range M _ fun j ↦
      hwk _ ((hc0.add ((hfl _ _ 1 ht hc0).const_mul 1)).sub_const (j : ℝ))).max
    (measurable_sup'_range M _ fun j ↦
      hwk _ ((h2.add ((hfl _ _ p₂ ht h2).const_mul p₂)).sub_const (p₂ * (j : ℝ))))

/-- Measurability of `s ↦ reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s`. -/
lemma measurable_reichWorkload1_time (d₀ d₁ p₂ : ℝ) (M : ℕ) (x₁ x₂ : ℝ) :
    Measurable fun s : ℝ ↦ reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s :=
  measurable_reichWorkload1_of measurable_const measurable_const measurable_id

/-- Beyond the subcritical horizon $2 d_1 / (1 - d_1(1 + p_2^{-1}))$, `workVal` is nonpositive. -/
lemma workVal_nonpos_of_horizon_le {d₀ d₁ p₂ x₁ x₂ t u : ℝ} (hd₁0 : 0 ≤ d₁) (hp₂0 : 0 < p₂)
    (hsub : d₁ * (1 + p₂⁻¹) < 1) (h2 : 2 * d₁ / (1 - d₁ * (1 + p₂⁻¹)) ≤ t - u) :
    workVal d₀ d₁ p₂ x₁ x₂ t u ≤ 0 := by
  have h1 := closedCount_le_sub_div_add_one (c := x₁ + d₀) (p := 1) (u := u) (t := t) one_pos
  have h3 := closedCount_le_sub_div_add_one (c := x₂) (p := p₂) (u := u) (t := t) hp₂0
  simp only [div_one] at h1
  have hM : (M1 d₀ p₂ x₁ x₂ u t : ℝ) ≤ (1 + p₂⁻¹) * (t - u) + 2 := by
    unfold M1; push_cast
    have hdiv : (t - u) / p₂ = p₂⁻¹ * (t - u) := div_eq_inv_mul _ _
    linarith
  have hlin := (div_le_iff₀ (sub_pos.mpr hsub)).mp h2
  have hmul : d₁ * (M1 d₀ p₂ x₁ x₂ u t : ℝ) ≤ d₁ * ((1 + p₂⁻¹) * (t - u) + 2) :=
    mul_le_mul_of_nonneg_left hM hd₁0
  unfold workVal
  linarith

/-- Variational characterization: `workVal ... t u ≤ reichWorkload1 ... t` for all `u ≤ t`. -/
lemma workVal_le_reichWorkload1 {d₀ d₁ p₂ : ℝ} {M : ℕ} (hd₁0 : 0 ≤ d₁) (hp₂0 : 0 < p₂)
    (hsub : d₁ * (1 + p₂⁻¹) < 1)
    (hM0 : 2 * d₁ / (1 - d₁ * (1 + p₂⁻¹)) ≤ (M : ℝ))
    (hM1 : (2 * d₁ / (1 - d₁ * (1 + p₂⁻¹))) / p₂ ≤ (M : ℝ))
    (x₁ x₂ t u : ℝ) (hut : u ≤ t) :
    workVal d₀ d₁ p₂ x₁ x₂ t u ≤ reichWorkload1 d₀ d₁ p₂ M x₁ x₂ t := by
  set H : ℝ := 2 * d₁ / (1 - d₁ * (1 + p₂⁻¹))
  by_cases h2 : H ≤ t - u
  · exact (workVal_nonpos_of_horizon_le hd₁0 hp₂0 hsub h2).trans
      (reichWorkload1_nonneg d₀ d₁ p₂ M x₁ x₂ t)
  · push Not at h2
    set c₀ := x₁ + d₀
    set q₀ : ℝ := c₀ + (⌈u - c₀⌉ : ℝ)
    set q₁ : ℝ := x₂ + p₂ * (⌈(u - x₂) / p₂⌉ : ℝ)
    set q : ℝ := min q₀ q₁
    have hq_ge : u ≤ q := le_min (by linarith [Int.le_ceil (u - c₀)])
      (by linarith [(div_le_iff₀ hp₂0).mp (Int.le_ceil ((u - x₂) / p₂))])
    have hcl_eq : ∀ (c p : ℝ), 0 < p → q ≤ c + p * (⌈(u - c) / p⌉ : ℝ) →
        closedCount c p u t = closedCount c p q t := fun c p hp hle ↦ by
      rw [closedCount_def, closedCount_def]
      rw [show ⌈(q - c) / p⌉ = ⌈(u - c) / p⌉ from
        le_antisymm (Int.ceil_le.mpr ((div_le_iff₀ hp).mpr (by linarith)))
          (Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hp.le))]
    have hwq : workVal d₀ d₁ p₂ x₁ x₂ t u ≤ workVal d₀ d₁ p₂ x₁ x₂ t q := by
      have hM : M1 d₀ p₂ x₁ x₂ u t = M1 d₀ p₂ x₁ x₂ q t := by
        unfold M1
        rw [hcl_eq c₀ 1 one_pos (by
            have := min_le_left q₀ q₁; simp only [div_one, one_mul]; exact this),
          hcl_eq x₂ p₂ hp₂0 (min_le_right q₀ q₁)]
      unfold workVal
      rw [hM]
      linarith
    by_cases hqt : q ≤ t
    · refine hwq.trans ?_
      rcases min_choice q₀ q₁ with hq_eq | hq_eq
      · have h0t : q₀ ≤ t := hq_eq ▸ hqt
        have hle1 : ⌈u - c₀⌉ ≤ ⌊t - c₀⌋ := Int.le_floor.mpr (by linarith)
        set k : ℤ := ⌊t - c₀⌋ - ⌈u - c₀⌉
        set j : ℕ := k.toNat
        have hjZ : (j : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hjR : (j : ℝ) ≤ t - u := by
          rw [show (j : ℝ) = (k : ℝ) by exact_mod_cast hjZ]
          push_cast [k]; linarith [Int.floor_le (t - c₀), Int.le_ceil (u - c₀)]
        have hj_mem : j ∈ Finset.range (M + 1) := by
          have hj_lt : (j : ℝ) < (M : ℝ) := hjR.trans_lt (h2.trans_le hM0)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.cast_lt.mp hj_lt))
        have hq0_eq : q₀ = lastArr c₀ 1 t - (j : ℝ) := by
          have hsub : ⌈u - c₀⌉ = ⌊t - c₀⌋ - (j : ℤ) := by dsimp [k] at hjZ; omega
          have hcast : (⌈u - c₀⌉ : ℝ) = (⌊t - c₀⌋ : ℝ) - (j : ℝ) := by exact_mod_cast hsub
          dsimp [q₀]; rw [lastArr_def]; simp only [div_one, one_mul]; rw [hcast]; ring
        rw [show q = q₀ from hq_eq, hq0_eq]
        exact (Finset.le_sup' (fun m : ℕ ↦
          workVal d₀ d₁ p₂ x₁ x₂ t (lastArr (x₁ + d₀) 1 t - (m : ℝ))) hj_mem).trans
            ((le_max_left _ _).trans (le_max_right _ _))
      · have h1t : q₁ ≤ t := hq_eq ▸ hqt
        have hle1 : ⌈(u - x₂) / p₂⌉ ≤ ⌊(t - x₂) / p₂⌋ :=
          Int.le_floor.mpr ((le_div_iff₀ hp₂0).mpr (by linarith))
        set k : ℤ := ⌊(t - x₂) / p₂⌋ - ⌈(u - x₂) / p₂⌉
        set j : ℕ := k.toNat
        have hjZ : (j : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hjR : (j : ℝ) ≤ (t - u) / p₂ := by
          rw [show (j : ℝ) = (k : ℝ) by exact_mod_cast hjZ]
          push_cast [k]
          have hsub : (t - x₂) / p₂ - (u - x₂) / p₂ = (t - u) / p₂ := by
            field_simp [hp₂0.ne']; ring
          linarith [Int.floor_le ((t - x₂) / p₂), Int.le_ceil ((u - x₂) / p₂)]
        have hj_mem : j ∈ Finset.range (M + 1) := by
          have hj_lt : (j : ℝ) < (M : ℝ) :=
            hjR.trans_lt ((div_lt_div_of_pos_right h2 hp₂0).trans_le hM1)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.cast_lt.mp hj_lt))
        have hq1_eq : q₁ = lastArr x₂ p₂ t - p₂ * (j : ℝ) := by
          have hsub : ⌈(u - x₂) / p₂⌉ = ⌊(t - x₂) / p₂⌋ - (j : ℤ) := by dsimp [k] at hjZ; omega
          have hcast : (⌈(u - x₂) / p₂⌉ : ℝ) = (⌊(t - x₂) / p₂⌋ : ℝ) - (j : ℝ) := by
            exact_mod_cast hsub
          dsimp [q₁]; rw [lastArr_def]; rw [hcast]; ring
        rw [show q = q₁ from hq_eq, hq1_eq]
        exact (Finset.le_sup' (fun m : ℕ ↦
          workVal d₀ d₁ p₂ x₁ x₂ t (lastArr x₂ p₂ t - p₂ * (m : ℝ))) hj_mem).trans
            ((le_max_right _ _).trans (le_max_right _ _))
    · push Not at hqt
      have hcz : ∀ (c p : ℝ), 0 < p → t < c + p * (⌈(u - c) / p⌉ : ℝ) →
          closedCount c p u t = 0 := fun c p hp hlt ↦ by
        have hge := closedCount_nonneg (c := c) (p := p) hp hut
        have : ⌊(t - c) / p⌋ < ⌈(u - c) / p⌉ := by
          exact_mod_cast (show (⌊(t - c) / p⌋ : ℝ) < (⌈(u - c) / p⌉ : ℝ) from
            (Int.floor_le _).trans_lt ((div_lt_iff₀ hp).mpr (by linarith)))
        rw [closedCount_def] at hge ⊢; omega
      have h0 := hcz c₀ 1 one_pos (by
        have := hqt.trans_le (min_le_left q₀ q₁); simp only [div_one, one_mul]; exact this)
      have h1 := hcz x₂ p₂ hp₂0 (hqt.trans_le (min_le_right q₀ q₁))
      exact (show workVal d₀ d₁ p₂ x₁ x₂ t u ≤ 0 by
          unfold workVal M1; rw [h0, h1]; simp; linarith).trans
        (reichWorkload1_nonneg d₀ d₁ p₂ M x₁ x₂ t)

/-- Either `reichWorkload1` equals `0` or it is attained at some `u ≤ t`. -/
lemma reichWorkload1_eq_zero_or_exists {d₀ d₁ p₂ : ℝ} (hp₂0 : 0 < p₂) (M : ℕ)
    (x₁ x₂ t : ℝ) :
    reichWorkload1 d₀ d₁ p₂ M x₁ x₂ t = 0 ∨
      ∃ u ≤ t, reichWorkload1 d₀ d₁ p₂ M x₁ x₂ t = workVal d₀ d₁ p₂ x₁ x₂ t u := by
  unfold reichWorkload1
  set S₀ := (Finset.range (M + 1)).sup' (range_succ_nonempty M) fun j : ℕ ↦
    workVal d₀ d₁ p₂ x₁ x₂ t (lastArr (x₁ + d₀) 1 t - (j : ℝ))
  set S₁ := (Finset.range (M + 1)).sup' (range_succ_nonempty M) fun j : ℕ ↦
    workVal d₀ d₁ p₂ x₁ x₂ t (lastArr x₂ p₂ t - p₂ * (j : ℝ))
  rcases max_choice (0 : ℝ) (max S₀ S₁) with h0 | h1
  · exact Or.inl h0
  · right; rw [h1]; rcases max_choice S₀ S₁ with ha | hb
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (range_succ_nonempty M)
        fun j : ℕ ↦ workVal d₀ d₁ p₂ x₁ x₂ t (lastArr (x₁ + d₀) 1 t - (j : ℝ))
      refine ⟨lastArr (x₁ + d₀) 1 t - (j : ℝ), ?_, ha.trans hj⟩
      linarith [lastArr_le (c := x₁ + d₀) (p := 1) (t := t) one_pos,
        Nat.cast_nonneg (α := ℝ) j]
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (range_succ_nonempty M)
        fun j : ℕ ↦ workVal d₀ d₁ p₂ x₁ x₂ t (lastArr x₂ p₂ t - p₂ * (j : ℝ))
      refine ⟨lastArr x₂ p₂ t - p₂ * (j : ℝ), ?_, hb.trans hj⟩
      linarith [lastArr_le (c := x₂) (p := p₂) (t := t) hp₂0,
        mul_nonneg hp₂0.le (Nat.cast_nonneg (α := ℝ) j)]

private lemma reichWorkload1_eq_max_add_of_no_arr {d₀ d₁ p₂ : ℝ} {M : ℕ}
    (hd₁0 : 0 ≤ d₁) (hp₂0 : 0 < p₂) (hsub : d₁ * (1 + p₂⁻¹) < 1)
    (hM0 : 2 * d₁ / (1 - d₁ * (1 + p₂⁻¹)) ≤ (M : ℝ))
    (hM1 : (2 * d₁ / (1 - d₁ * (1 + p₂⁻¹))) / p₂ ≤ (M : ℝ))
    {x₁ x₂ a r : ℝ} (har : a ≤ r) (hzero : ∀ s ∈ Set.Ico a r, N1 d₀ p₂ x₁ x₂ a s = 0) :
    reichWorkload1 d₀ d₁ p₂ M x₁ x₂ r =
      max (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (r - a)) 0 +
        d₁ * (N1 d₀ p₂ x₁ x₂ a r : ℝ) := by
  rcases eq_or_lt_of_le har with rfl | hlt
  · simp [N1, openClosedCount_def, max_eq_left (reichWorkload1_nonneg d₀ d₁ p₂ M x₁ x₂ a)]
  have hN_nn : 0 ≤ N1 d₀ p₂ x₁ x₂ a r :=
    add_nonneg (openClosedCount_nonneg one_pos har) (openClosedCount_nonneg hp₂0 har)
  have hMb : M1 d₀ p₂ x₁ x₂ r r = N1 d₀ p₂ x₁ x₂ a r := by
    have hzs : ∀ s ∈ Set.Ico a r,
        openClosedCount (x₁ + d₀) 1 a s = 0 ∧ openClosedCount x₂ p₂ a s = 0 := fun s hs ↦ by
      have := openClosedCount_nonneg (c := x₁ + d₀) (p := 1) one_pos hs.1
      have := openClosedCount_nonneg (c := x₂) (p := p₂) hp₂0 hs.1
      have := hzero s hs
      unfold N1 at this; omega
    unfold M1 N1
    rw [closedCount_self_eq_openClosedCount one_pos hlt (fun s hs ↦ (hzs s hs).1),
      closedCount_self_eq_openClosedCount hp₂0 hlt (fun s hs ↦ (hzs s hs).2)]
  have hMadd : ∀ u : ℝ, M1 d₀ p₂ x₁ x₂ u r = M1 d₀ p₂ x₁ x₂ u a + N1 d₀ p₂ x₁ x₂ a r :=
    fun _ ↦ by unfold M1 N1; rw [closedCount_def, closedCount_def, openClosedCount_def,
      closedCount_def, closedCount_def, openClosedCount_def]; omega
  have hwk_le := fun t u hut ↦ workVal_le_reichWorkload1 (d₀ := d₀) (d₁ := d₁) (p₂ := p₂)
    (M := M) hd₁0 hp₂0 hsub hM0 hM1 x₁ x₂ t u hut
  apply le_antisymm
  · rcases reichWorkload1_eq_zero_or_exists hp₂0 M x₁ x₂ r with h0 | ⟨u, _, hEq⟩
    · have : (0 : ℝ) ≤ (N1 d₀ p₂ x₁ x₂ a r : ℝ) := by exact_mod_cast hN_nn
      rw [h0]
      nlinarith [le_max_right (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (r - a)) 0]
    · rw [hEq]
      by_cases hua : u ≤ a
      · rw [show workVal d₀ d₁ p₂ x₁ x₂ r u =
            workVal d₀ d₁ p₂ x₁ x₂ a u - (r - a) + d₁ * (N1 d₀ p₂ x₁ x₂ a r : ℝ) by
          unfold workVal; rw [hMadd u]; push_cast; ring]
        linarith [hwk_le a u hua, le_max_left (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (r - a)) 0]
      · push Not at hua
        have hMR : (M1 d₀ p₂ x₁ x₂ u r : ℝ) ≤ (N1 d₀ p₂ x₁ x₂ a r : ℝ) := by
          exact_mod_cast add_le_add
            (closedCount_le_openClosedCount (c := x₁ + d₀) (p := 1) (t := r) one_pos hua)
            (closedCount_le_openClosedCount (c := x₂) (p := p₂) (t := r) hp₂0 hua)
        have : workVal d₀ d₁ p₂ x₁ x₂ r u ≤ d₁ * (N1 d₀ p₂ x₁ x₂ a r : ℝ) := by
          unfold workVal; nlinarith [mul_le_mul_of_nonneg_left hMR hd₁0]
        linarith [le_max_right (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (r - a)) 0]
  · have h1 : d₁ * (N1 d₀ p₂ x₁ x₂ a r : ℝ) ≤ reichWorkload1 d₀ d₁ p₂ M x₁ x₂ r := by
      have := hwk_le r r le_rfl; unfold workVal at this; rw [hMb] at this; linarith
    rcases max_choice (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (r - a)) 0 with hm | hm
    · rw [hm]
      rcases reichWorkload1_eq_zero_or_exists hp₂0 M x₁ x₂ a with h0 | ⟨u, hua, hEq⟩
      · rw [h0]; linarith
      · rw [show reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (r - a) + d₁ * (N1 d₀ p₂ x₁ x₂ a r : ℝ) =
            workVal d₀ d₁ p₂ x₁ x₂ r u by
          rw [hEq]; unfold workVal; rw [hMadd u]; push_cast; ring]
        exact hwk_le r u (hua.trans har)
    · rw [hm, zero_add]; exact h1

private lemma reichWorkload1_skorohod_step {d₀ d₁ p₂ : ℝ} {M : ℕ}
    (hd₁0 : 0 ≤ d₁) (hp₂0 : 0 < p₂) (hsub : d₁ * (1 + p₂⁻¹) < 1)
    (hM0 : 2 * d₁ / (1 - d₁ * (1 + p₂⁻¹)) ≤ (M : ℝ))
    (hM1 : (2 * d₁ / (1 - d₁ * (1 + p₂⁻¹))) / p₂ ≤ (M : ℝ))
    {x₁ x₂ a b : ℝ} (hab : a ≤ b) (hzero : ∀ r ∈ Set.Ico a b, N1 d₀ p₂ x₁ x₂ a r = 0) :
    reichWorkload1 d₀ d₁ p₂ M x₁ x₂ b - reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a =
      d₁ * (N1 d₀ p₂ x₁ x₂ a b : ℝ) -
        ∫ s in a..b, (if 0 < reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s then (1 : ℝ) else 0) := by
  have hL_ico : ∀ s ∈ Set.Ico a b, reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s =
      max (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (s - a)) 0 := fun s hs ↦ by
    simpa [hzero s hs] using reichWorkload1_eq_max_add_of_no_arr hd₁0 hp₂0 hsub hM0 hM1 hs.1
      fun r hr ↦ hzero r ⟨hr.1, hr.2.trans hs.2⟩
  set m : ℝ := min b (a + reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a)
  have ham : a ≤ m := le_min hab (by linarith [reichWorkload1_nonneg d₀ d₁ p₂ M x₁ x₂ a])
  have hint := intervalIntegrable_ind (f := fun s : ℝ ↦ 0 < reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s)
    (measurableSet_lt measurable_const (measurable_reichWorkload1_time d₀ d₁ p₂ M x₁ x₂))
  rw [reichWorkload1_eq_max_add_of_no_arr hd₁0 hp₂0 hsub hM0 hM1 hab hzero,
    ← intervalIntegral.integral_add_adjacent_intervals (hint a m) (hint m b),
    intervalIntegral_eq_const_mul (c := (1 : ℝ)) ham fun s hs ↦ by
      rw [hL_ico s ⟨hs.1.le, hs.2.trans_le (min_le_left _ _)⟩]
      simp [lt_max_of_lt_left (show 0 < reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (s - a) by
        linarith [hs.2.trans_le (min_le_right b (a + reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a))])],
    intervalIntegral_eq_const_mul (c := (0 : ℝ)) (min_le_left _ _) fun s hs ↦ by
      rw [hL_ico s ⟨ham.trans hs.1.le, hs.2⟩]
      have : m = a + reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a :=
        (min_choice b (a + reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a)).resolve_left fun h1 ↦
          by linarith [hs.1, hs.2]
      simp [show ¬ 0 < max (reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a - (s - a)) 0 by
        simp only [lt_max_iff, lt_self_iff_false, or_false]; linarith [hs.1]]]
  rcases le_total b (a + reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a) with hle | hle
  · rw [show m = b from min_eq_left hle, max_eq_left (by linarith)]; ring
  · rw [show m = a + reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a from min_eq_right hle,
      max_eq_right (by linarith)]
    ring

/-- Skorohod reflection identity for `reichWorkload1` on every real interval `[a, b]`
(`a ≤ b`). -/
lemma reichWorkload1_skorohod {d₀ d₁ p₂ : ℝ} {M : ℕ}
    (hd₁0 : 0 ≤ d₁) (hp₂0 : 0 < p₂) (hsub : d₁ * (1 + p₂⁻¹) < 1)
    (hM0 : 2 * d₁ / (1 - d₁ * (1 + p₂⁻¹)) ≤ (M : ℝ))
    (hM1 : (2 * d₁ / (1 - d₁ * (1 + p₂⁻¹))) / p₂ ≤ (M : ℝ))
    (x₁ x₂ a b : ℝ) (hab : a ≤ b) :
    reichWorkload1 d₀ d₁ p₂ M x₁ x₂ b - reichWorkload1 d₀ d₁ p₂ M x₁ x₂ a =
      d₁ * (N1 d₀ p₂ x₁ x₂ a b : ℝ) -
        ∫ s in a..b, (if 0 < reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s then (1 : ℝ) else 0) := by
  have hint := intervalIntegrable_ind (f := fun s : ℝ ↦ 0 < reichWorkload1 d₀ d₁ p₂ M x₁ x₂ s)
    (measurableSet_lt measurable_const (measurable_reichWorkload1_time d₀ d₁ p₂ M x₁ x₂))
  have hN_nn : ∀ u v : ℝ, u ≤ v → 0 ≤ N1 d₀ p₂ x₁ x₂ u v := fun u v huv ↦
    add_nonneg (openClosedCount_nonneg one_pos huv) (openClosedCount_nonneg hp₂0 huv)
  generalize hn : (N1 d₀ p₂ x₁ x₂ a b).toNat = n
  have hn' : (n : ℤ) = N1 d₀ p₂ x₁ x₂ a b := hn ▸ Int.toNat_of_nonneg (hN_nn a b hab)
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hn_pos
    · refine reichWorkload1_skorohod_step hd₁0 hp₂0 hsub hM0 hM1 hab fun r hr ↦ ?_
      have := hN_nn a r hr.1; have := hN_nn r b hr.2.le
      have : N1 d₀ p₂ x₁ x₂ a b = N1 d₀ p₂ x₁ x₂ a r + N1 d₀ p₂ x₁ x₂ r b := by
        unfold N1; rw [openClosedCount_def, openClosedCount_def, openClosedCount_def,
          openClosedCount_def, openClosedCount_def, openClosedCount_def]; ring
      omega
    · set p₀ := nextArr (x₁ + d₀) 1 a; set p₁ := nextArr x₂ p₂ a; set p := min p₀ p₁
      have hap : a < p := lt_min (lt_nextArr one_pos) (lt_nextArr hp₂0)
      have hpb : p ≤ b := by
        rcases (show 0 < openClosedCount (x₁ + d₀) 1 a b ∨ 0 < openClosedCount x₂ p₂ a b by
          unfold N1 at hn'; omega) with h0 | h1
        · exact (min_le_left _ _).trans (nextArr_le_of_openClosedCount_pos one_pos h0)
        · exact (min_le_right _ _).trans (nextArr_le_of_openClosedCount_pos hp₂0 h1)
      have hzero : ∀ r ∈ Set.Ico a p, N1 d₀ p₂ x₁ x₂ a r = 0 := fun r hr ↦ by
        unfold N1
        rw [openClosedCount_eq_zero_of_lt_nextArr one_pos hr.1 (hr.2.trans_le (min_le_left _ _)),
          openClosedCount_eq_zero_of_lt_nextArr hp₂0 hr.1 (hr.2.trans_le (min_le_right _ _))]
        norm_num
      have hNp : 1 ≤ N1 d₀ p₂ x₁ x₂ a p := by
        dsimp [p]; rcases min_choice p₀ p₁ with he | he <;> rw [he] <;> unfold N1
        · rw [openClosedCount_nextArr one_pos]
          linarith [openClosedCount_nonneg (c := x₂) (p := p₂) hp₂0
            (lt_nextArr (c := x₁ + d₀) (p := 1) (a := a) one_pos).le]
        · rw [openClosedCount_nextArr hp₂0]
          linarith [openClosedCount_nonneg (c := x₁ + d₀) (p := 1) one_pos
            (lt_nextArr (c := x₂) (p := p₂) (a := a) hp₂0).le]
      have hadd : N1 d₀ p₂ x₁ x₂ a b = N1 d₀ p₂ x₁ x₂ a p + N1 d₀ p₂ x₁ x₂ p b := by
        unfold N1; rw [openClosedCount_def, openClosedCount_def, openClosedCount_def,
          openClosedCount_def, openClosedCount_def, openClosedCount_def]; ring
      have haddR : (N1 d₀ p₂ x₁ x₂ a b : ℝ) = (N1 d₀ p₂ x₁ x₂ a p : ℝ) +
          (N1 d₀ p₂ x₁ x₂ p b : ℝ) := by exact_mod_cast hadd
      have hstep1 := reichWorkload1_skorohod_step hd₁0 hp₂0 hsub hM0 hM1 hap.le hzero
      have hstep2 := ih (N1 d₀ p₂ x₁ x₂ p b).toNat (by omega) p b hpb rfl
        (Int.toNat_of_nonneg (hN_nn p b hpb))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a p) (hint p b), haddR]
      linarith

/-- Exact shift invariance of `reichWorkload1` under `(shiftMod 1 t, shiftMod p₂ t)`. -/
lemma reichWorkload1_shiftMod {d₀ d₁ p₂ : ℝ} (hp₂ : p₂ ≠ 0) (M : ℕ) (x₁ x₂ t : ℝ) :
    reichWorkload1 d₀ d₁ p₂ M (shiftMod 1 t x₁) (shiftMod p₂ t x₂) 0 =
      reichWorkload1 d₀ d₁ p₂ M x₁ x₂ t := by
  have hcl : ∀ (c p : ℝ) (k : ℤ) (u : ℝ), p ≠ 0 →
      closedCount (c - t - p * (k : ℝ)) p u 0 = closedCount c p (u + t) t := fun c p k u hp ↦ by
    rw [closedCount_def, closedCount_def]
    rw [show (0 - (c - t - p * (k : ℝ))) / p = (t - c) / p + (k : ℝ) by field_simp [hp]; ring,
      show (u - (c - t - p * (k : ℝ))) / p = (u + t - c) / p + (k : ℝ) by field_simp [hp]; ring,
      Int.floor_add_intCast, Int.ceil_add_intCast]
    omega
  have hla : ∀ (c p : ℝ) (k : ℤ), p ≠ 0 →
      lastArr (c - t - p * (k : ℝ)) p 0 + t = lastArr c p t := fun c p k hp ↦ by
    rw [lastArr_def, lastArr_def]
    rw [show (0 - (c - t - p * (k : ℝ))) / p = (t - c) / p + (k : ℝ) by field_simp [hp]; ring,
      Int.floor_add_intCast]
    push_cast; ring
  have hs1 : shiftMod 1 t x₁ + d₀ = (x₁ + d₀) - t - 1 * (⌊x₁ - t⌋ : ℝ) := by
    rw [shiftMod_def]; simp only [div_one, one_mul, Int.fract]; ring
  have hs2 : shiftMod p₂ t x₂ = x₂ - t - p₂ * (⌊(x₂ - t) / p₂⌋ : ℝ) := by
    rw [shiftMod_def, Int.fract]; field_simp [hp₂]
  have hwk : ∀ u : ℝ, workVal d₀ d₁ p₂ (shiftMod 1 t x₁) (shiftMod p₂ t x₂) 0 u =
      workVal d₀ d₁ p₂ x₁ x₂ t (u + t) := fun u ↦ by
    unfold workVal M1
    rw [hs1, hs2, hcl _ 1 _ u one_ne_zero, hcl _ p₂ _ u hp₂]
    ring
  have hla1 := hs1 ▸ hla (x₁ + d₀) 1 ⌊x₁ - t⌋ one_ne_zero
  have hla2 := hs2 ▸ hla x₂ p₂ ⌊(x₂ - t) / p₂⌋ hp₂
  unfold reichWorkload1
  congr 1
  congr 1
  · refine Finset.sup'_congr (range_succ_nonempty M) rfl fun j _ ↦ ?_
    rw [hwk, show lastArr (shiftMod 1 t x₁ + d₀) 1 0 - (j : ℝ) + t =
      lastArr (x₁ + d₀) 1 t - (j : ℝ) by linarith]
  · refine Finset.sup'_congr (range_succ_nonempty M) rfl fun j _ ↦ ?_
    rw [hwk, show lastArr (shiftMod p₂ t x₂) p₂ 0 - p₂ * (j : ℝ) + t =
      lastArr x₂ p₂ t - p₂ * (j : ℝ) by linarith]

end ReichWorkload

end Papers.arxiv_2511_00873
