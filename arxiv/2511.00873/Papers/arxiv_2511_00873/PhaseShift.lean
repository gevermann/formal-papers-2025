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

public import PaperLib.Probability.Renewal.DelayedEquilibrium
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equilibrium Phase Shifts and Periodic Point-Process Counting

This module establishes the measure-theoretic phase-shift machinery and deterministic periodic
point-process counting helpers used in `TandemWorkload` and `TandemNetwork` for `arXiv:2511.00873`.

## Main declarations

* `prodEqMeasure`, `measurePreserving_shiftMod`, `measurePreserving_tandemShift`: product
  equilibrium excess law $\mathrm{Unif}(0, p_1) \times \mathrm{Unif}(0, p_2)$ on $\mathbb{R}^2$
  and measure-preserving circular phase shifts.
* `normPhase`, `closedCount`, `openClosedCount`, `lastArr`, `nextArr`: deterministic periodic
  lattice counting functions and jump-time bounds.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section EquilibriumPhaseShift

/-- Product equilibrium excess measure `(Measure.dirac p₁).equilibriumExcessLaw.prod
(Measure.dirac p₂).equilibriumExcessLaw` on `ℝ × ℝ`, giving independent $\mathrm{Unif}(0, p_1)$ and
$\mathrm{Unif}(0, p_2)$ initial arrival delays. -/
def prodEqMeasure (p₁ p₂ : ℝ≥0) : Measure (ℝ × ℝ) :=
  (Measure.dirac p₁).equilibriumExcessLaw.prod (Measure.dirac p₂).equilibriumExcessLaw

/-- Definitional equation for `prodEqMeasure`. -/
lemma prodEqMeasure_def (p₁ p₂ : ℝ≥0) :
    prodEqMeasure p₁ p₂ =
      (Measure.dirac p₁).equilibriumExcessLaw.prod (Measure.dirac p₂).equilibriumExcessLaw := rfl

/-- The equilibrium excess law of a Dirac distribution at `a > 0` is a probability measure. -/
lemma isProbabilityMeasure_dirac_eqExcess {a : ℝ≥0} (ha : 0 < a) :
    IsProbabilityMeasure (Measure.dirac a).equilibriumExcessLaw := by
  rw [Measure.isProbabilityMeasure_equilibriumExcessLaw_iff]
  simp [ha.ne']

/-- The product equilibrium measure `prodEqMeasure p₁ p₂` is a probability measure when
`0 < p₁` and `0 < p₂`. -/
lemma isProbabilityMeasure_prodEqMeasure {p₁ p₂ : ℝ≥0} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    IsProbabilityMeasure (prodEqMeasure p₁ p₂) := by
  have _ := isProbabilityMeasure_dirac_eqExcess hp₁
  have _ := isProbabilityMeasure_dirac_eqExcess hp₂
  unfold prodEqMeasure
  infer_instance

/-- Pointwise formula for `(Measure.dirac a).equilibriumExcessLaw` on measurable subsets of `ℝ`. -/
lemma dirac_eqExcess_apply {a : ℝ≥0} {s : Set ℝ} :
    (Measure.dirac a).equilibriumExcessLaw s =
      (a : ℝ≥0∞)⁻¹ * volume (s ∩ Set.Ioo (0 : ℝ) (a : ℝ)) := by
  rw [Measure.equilibriumExcessLaw_dirac, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioo]

/-- Almost every point under `(Measure.dirac a).equilibriumExcessLaw` lies in `(0, a)`. -/
lemma ae_dirac_eqExcess_Ioo {a : ℝ≥0} :
    ∀ᵐ x ∂(Measure.dirac a).equilibriumExcessLaw, x ∈ Set.Ioo (0 : ℝ) (a : ℝ) := by
  rw [ae_iff, dirac_eqExcess_apply,
    show {x | x ∉ Set.Ioo (0 : ℝ) (a : ℝ)} ∩ Set.Ioo (0 : ℝ) (a : ℝ) = ∅ by ext; simp,
    measure_empty, mul_zero]

/-- Positive measure of `(0, b)` under `(Measure.dirac a).equilibriumExcessLaw` when `0 < b ≤ a`. -/
lemma dirac_eqExcess_Ioo_pos {a : ℝ≥0} {b : ℝ} (hb0 : 0 < b) (hba : b ≤ (a : ℝ)) :
    (0 : ℝ≥0∞) < (Measure.dirac a).equilibriumExcessLaw (Set.Ioo 0 b) := by
  have ha_ne : (a : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [dirac_eqExcess_apply, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hba), Real.volume_Ioo,
    sub_zero]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ha_ne) (ENNReal.ofReal_pos.mpr hb0).ne'

/-- Rectangle formula for `prodEqMeasure p₁ p₂` on `(a, b) × (c, d) ⊆ (0, p₁) × (0, p₂)`. -/
lemma prodEqMeasure_Ioo_prod {p₁ p₂ : ℝ≥0} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ p₁) (hc : 0 ≤ c) (hd : d ≤ p₂) :
    prodEqMeasure p₁ p₂ (Set.Ioo a b ×ˢ Set.Ioo c d) =
      ((p₁ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (b - a)) * ((p₂ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (d - c)) := by
  have _ := isProbabilityMeasure_dirac_eqExcess hp₁
  have _ := isProbabilityMeasure_dirac_eqExcess hp₂
  rw [prodEqMeasure, Measure.prod_prod, dirac_eqExcess_apply, dirac_eqExcess_apply]
  simp only [Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb),
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hc hd), Real.volume_Ioo]

/-- Almost surely under `prodEqMeasure p₁ p₂`, both coordinates lie in `(0, p₁)` and `(0, p₂)`. -/
lemma ae_prodEqMeasure_Ioo {p₁ p₂ : ℝ≥0} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∀ᵐ ω ∂prodEqMeasure p₁ p₂,
      ω.1 ∈ Set.Ioo (0 : ℝ) (p₁ : ℝ) ∧ ω.2 ∈ Set.Ioo (0 : ℝ) (p₂ : ℝ) := by
  have _ := isProbabilityMeasure_dirac_eqExcess hp₁
  have _ := isProbabilityMeasure_dirac_eqExcess hp₂
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_dirac_eqExcess_Ioo (a := p₁))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_dirac_eqExcess_Ioo (a := p₂)))

/-- Circular modulo-`a` backward shift $x \mapsto a\,\mathrm{fract}((x - t)/a)$. -/
def shiftMod (a t x : ℝ) : ℝ := a * Int.fract ((x - t) / a)

/-- Definitional equation for `shiftMod`. -/
lemma shiftMod_def (a t x : ℝ) : shiftMod a t x = a * Int.fract ((x - t) / a) := rfl

private lemma measurable_intCast_real : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top

private lemma measurable_fract : Measurable (Int.fract : ℝ → ℝ) :=
  measurable_id.sub (measurable_intCast_real.comp Int.measurable_floor)

/-- Measurability of `shiftMod a t`. -/
lemma measurable_shiftMod (a t : ℝ) : Measurable (shiftMod a t) :=
  measurable_const.mul (measurable_fract.comp ((measurable_id.sub_const t).div_const a))

private lemma vol_inter_Ioo_split {s : Set ℝ} (hs : MeasurableSet s) {u m v : ℝ}
    (hum : u ≤ m) (hmv : m ≤ v) :
    volume (s ∩ Set.Ioo u v) = volume (s ∩ Set.Ioo u m) + volume (s ∩ Set.Ioo m v) := by
  rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.2.trans h2.2.1).false)
    (hs.inter measurableSet_Ioo)]
  refine measure_congr ?_
  filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ m by rw [ae_iff]; simp] with x hx
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ (lt_or_gt_of_ne hx).imp (⟨h, h1, ·⟩) (⟨h, ·, h2⟩),
    fun h ↦ h.elim (fun ⟨h, h1, h2⟩ ↦ ⟨h, h1, h2.trans_le hmv⟩)
      (fun ⟨h, h1, h2⟩ ↦ ⟨h, hum.trans_lt h1, h2⟩)⟩

/-- Circular phase shift `shiftMod a t` preserves `(Measure.dirac a).equilibriumExcessLaw`
whenever `0 < a`. -/
lemma measurePreserving_shiftMod {a : ℝ≥0} (ha : 0 < a) (t : ℝ) :
    MeasurePreserving (shiftMod (a : ℝ) t)
      (Measure.dirac a).equilibriumExcessLaw (Measure.dirac a).equilibriumExcessLaw := by
  have haR : (0 : ℝ) < (a : ℝ) := ha
  refine ⟨measurable_shiftMod (a : ℝ) t, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_shiftMod (a : ℝ) t) hs, dirac_eqExcess_apply,
    dirac_eqExcess_apply]
  congr 1
  set c : ℝ := (a : ℝ) * Int.fract (t / (a : ℝ))
  have hc0 : 0 ≤ c := mul_nonneg haR.le (Int.fract_nonneg _)
  have hca : c < (a : ℝ) := by
    simpa [c] using mul_lt_mul_of_pos_left (Int.fract_lt_one (t / (a : ℝ))) haR
  have htr : ∀ (u v : ℝ) (k : ℤ), (∀ x ∈ Set.Ioo u v, ⌊(x - c) / (a : ℝ)⌋ = k) →
      volume ((shiftMod (a : ℝ) t ⁻¹' s) ∩ Set.Ioo u v) =
        volume (s ∩ Set.Ioo (u - c - (a : ℝ) * (k : ℝ)) (v - c - (a : ℝ) * (k : ℝ))) := by
    intro u v k hk
    have hfn : ∀ x ∈ Set.Ioo u v, shiftMod (a : ℝ) t x = x + (-c - (a : ℝ) * (k : ℝ)) :=
      fun x hx ↦ by
        have hq : (x - t) / (a : ℝ) = (x - c) / (a : ℝ) - (⌊t / (a : ℝ)⌋ : ℝ) := by
          dsimp [c]; rw [Int.fract]; field_simp [haR.ne']; ring
        unfold shiftMod
        rw [hq, Int.fract_sub_intCast, Int.fract, hk x hx]; field_simp [haR.ne']; ring
    rw [show (shiftMod (a : ℝ) t ⁻¹' s) ∩ Set.Ioo u v =
        (fun x ↦ x + (-c - (a : ℝ) * (k : ℝ))) ⁻¹'
          (s ∩ Set.Ioo (u - c - (a : ℝ) * (k : ℝ)) (v - c - (a : ℝ) * (k : ℝ))) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨hfn x ⟨h1, h2⟩ ▸ h, by linarith, by linarith⟩,
        fun ⟨h, h1, h2⟩ ↦ ⟨(hfn x ⟨by linarith, by linarith⟩).symm ▸ h, by linarith, by linarith⟩⟩]
    exact (measurePreserving_add_right volume _).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet
  rw [vol_inter_Ioo_split ((measurable_shiftMod (a : ℝ) t) hs) hc0 hca.le,
    htr 0 c (-1) fun x hx ↦ Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨(le_div_iff₀ haR).mpr (by linarith [hx.1, hx.2]),
        (div_lt_iff₀ haR).mpr (by linarith [hx.2])⟩),
    htr c (a : ℝ) 0 fun x hx ↦ Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨(le_div_iff₀ haR).mpr (by linarith [hx.1]),
        (div_lt_iff₀ haR).mpr (by linarith [hx.2, hc0])⟩)]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero, sub_neg_eq_add,
    sub_zero, zero_sub, zero_add, sub_self]
  rw [show -c + (a : ℝ) = (a : ℝ) - c by ring, add_comm,
    ← vol_inter_Ioo_split hs (sub_nonneg.mpr hca.le) (sub_le_self _ hc0)]

/-- Joint phase shift `ω ↦ (shiftMod p₁ t ω.1, shiftMod p₂ t ω.2)` on `ℝ × ℝ`. -/
def tandemShift (p₁ p₂ t : ℝ) (ω : ℝ × ℝ) : ℝ × ℝ := (shiftMod p₁ t ω.1, shiftMod p₂ t ω.2)

/-- Definitional equation for `tandemShift`. -/
lemma tandemShift_def (p₁ p₂ t : ℝ) (ω : ℝ × ℝ) :
    tandemShift p₁ p₂ t ω = (shiftMod p₁ t ω.1, shiftMod p₂ t ω.2) := rfl

/-- `tandemShift (p₁ : ℝ) (p₂ : ℝ) t` preserves `prodEqMeasure p₁ p₂`. -/
lemma measurePreserving_tandemShift {p₁ p₂ : ℝ≥0} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (t : ℝ) :
    MeasurePreserving (tandemShift (p₁ : ℝ) (p₂ : ℝ) t)
      (prodEqMeasure p₁ p₂) (prodEqMeasure p₁ p₂) := by
  have _ := isProbabilityMeasure_dirac_eqExcess hp₁
  have _ := isProbabilityMeasure_dirac_eqExcess hp₂
  exact (measurePreserving_shiftMod hp₁ t).prod (measurePreserving_shiftMod hp₂ t)

end EquilibriumPhaseShift

section PeriodicCounting

/-- Clamps `x` into `(0, a)` so every sample path has valid strictly positive initial phase. -/
def normPhase (a x : ℝ) : ℝ := if x ∈ Set.Ioo (0 : ℝ) a then x else a / 2

/-- Definitional equation for `normPhase`. -/
lemma normPhase_def (a x : ℝ) :
    normPhase a x = if x ∈ Set.Ioo (0 : ℝ) a then x else a / 2 := rfl

/-- On `(0, a)`, `normPhase a x = x`. -/
lemma normPhase_eq_self {a x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) a) : normPhase a x = x :=
  ite_eq_left hx

/-- Normalized phase `normPhase a x` always lies in `(0, a)` when `0 < a`. -/
lemma normPhase_mem {a : ℝ} (ha : 0 < a) (x : ℝ) : normPhase a x ∈ Set.Ioo (0 : ℝ) a := by
  unfold normPhase
  split_ifs with h <;> [exact h; exact ⟨by linarith, by linarith⟩]

/-- Measurability of `normPhase a`. -/
lemma measurable_normPhase (a : ℝ) : Measurable (normPhase a) :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

/-- Floor identity `⌊(0 - x) / p⌋ = -1` for `x ∈ (0, p)`. -/
lemma floor_neg_div_eq_neg_one {x p : ℝ} (hp : 0 < p) (hx : x ∈ Set.Ioo (0 : ℝ) p) :
    ⌊(0 - x) / p⌋ = -1 := Int.floor_eq_iff.mpr <| by
  push_cast
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [hx.2]), (div_lt_iff₀ hp).mpr (by linarith [hx.1])⟩

/-- Number of points of the periodic lattice `c + pℤ` in the closed interval `[u, t]`. -/
def closedCount (c p u t : ℝ) : ℤ := ⌊(t - c) / p⌋ + 1 - ⌈(u - c) / p⌉

/-- Definitional equation for `closedCount`. -/
lemma closedCount_def (c p u t : ℝ) :
    closedCount c p u t = ⌊(t - c) / p⌋ + 1 - ⌈(u - c) / p⌉ := rfl

/-- Signed count of points of `c + pℤ` in the half-open interval `(a, b]`. -/
def openClosedCount (c p a b : ℝ) : ℤ := ⌊(b - c) / p⌋ - ⌊(a - c) / p⌋

/-- Definitional equation for `openClosedCount`. -/
lemma openClosedCount_def (c p a b : ℝ) :
    openClosedCount c p a b = ⌊(b - c) / p⌋ - ⌊(a - c) / p⌋ := rfl

/-- Most recent point of `c + pℤ` at or before `t`. -/
def lastArr (c p t : ℝ) : ℝ := c + p * (⌊(t - c) / p⌋ : ℝ)

/-- Definitional equation for `lastArr`. -/
lemma lastArr_def (c p t : ℝ) : lastArr c p t = c + p * (⌊(t - c) / p⌋ : ℝ) := rfl

/-- Next point of `c + pℤ` strictly after `a`. -/
def nextArr (c p a : ℝ) : ℝ := c + p * ((⌊(a - c) / p⌋ + 1 : ℤ) : ℝ)

/-- Definitional equation for `nextArr`. -/
lemma nextArr_def (c p a : ℝ) :
    nextArr c p a = c + p * ((⌊(a - c) / p⌋ + 1 : ℤ) : ℝ) := rfl

/-- `openClosedCount c p a b ≥ 0` when `a ≤ b` and `0 < p`. -/
lemma openClosedCount_nonneg {c p a b : ℝ} (hp : 0 < p) (hab : a ≤ b) :
    0 ≤ openClosedCount c p a b := sub_nonneg.mpr <|
  Int.floor_mono (div_le_div_of_nonneg_right (by linarith : a - c ≤ b - c) hp.le)

/-- `closedCount c p u t ≥ 0` when `u ≤ t` and `0 < p`. -/
lemma closedCount_nonneg {c p u t : ℝ} (hp : 0 < p) (hut : u ≤ t) :
    0 ≤ closedCount c p u t := sub_nonneg.mpr <| Int.ceil_le.mpr <| by
  push_cast
  exact (div_le_div_of_nonneg_right (by linarith) hp.le).trans (Int.lt_floor_add_one _).le

/-- Monotonicity comparison `closedCount c p u t ≤ openClosedCount c p a t` for `a < u`. -/
lemma closedCount_le_openClosedCount {c p a u t : ℝ} (hp : 0 < p) (hau : a < u) :
    closedCount c p u t ≤ openClosedCount c p a t := by
  have : ⌊(a - c) / p⌋ < ⌈(u - c) / p⌉ := by
    exact_mod_cast (Int.floor_le _).trans_lt <|
      (div_lt_div_of_pos_right (by linarith) hp).trans_le (Int.le_ceil _)
  unfold closedCount openClosedCount
  omega

/-- Linear upper bound `closedCount c p u t ≤ (t - u) / p + 1` for `0 < p`. -/
lemma closedCount_le_sub_div_add_one {c p u t : ℝ} (hp : 0 < p) :
    (closedCount c p u t : ℝ) ≤ (t - u) / p + 1 := by
  unfold closedCount
  push_cast
  have : (t - c) / p - (u - c) / p = (t - u) / p := by field_simp [hp.ne']; ring
  linarith [Int.floor_le ((t - c) / p), Int.le_ceil ((u - c) / p)]

/-- `lastArr c p t ≤ t` when `0 < p`. -/
lemma lastArr_le {c p t : ℝ} (hp : 0 < p) : lastArr c p t ≤ t := by
  unfold lastArr
  linarith [(le_div_iff₀ hp).mp (Int.floor_le ((t - c) / p))]

/-- `a < nextArr c p a` when `0 < p`. -/
lemma lt_nextArr {c p a : ℝ} (hp : 0 < p) : a < nextArr c p a := by
  unfold nextArr
  push_cast
  linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((a - c) / p))]

/-- No points of `c + pℤ` lie in `(a, s]` when `a ≤ s < nextArr c p a`. -/
lemma openClosedCount_eq_zero_of_lt_nextArr {c p a s : ℝ} (hp : 0 < p)
    (has : a ≤ s) (hsn : s < nextArr c p a) : openClosedCount c p a s = 0 := by
  unfold openClosedCount nextArr at *
  have := Int.floor_mono (div_le_div_of_nonneg_right (by linarith : a - c ≤ s - c) hp.le)
  have := Int.floor_lt.mpr (show (s - c) / p < ((⌊(a - c) / p⌋ + 1 : ℤ) : ℝ) by
    push_cast at hsn ⊢; exact (div_lt_iff₀ hp).mpr (by linarith))
  omega

/-- Exactly one point of `c + pℤ` lies in `(a, nextArr c p a]`. -/
lemma openClosedCount_nextArr {c p a : ℝ} (hp : 0 < p) :
    openClosedCount c p a (nextArr c p a) = 1 := by
  unfold openClosedCount nextArr
  rw [show (c + p * ((⌊(a - c) / p⌋ + 1 : ℤ) : ℝ) - c) / p = ((⌊(a - c) / p⌋ + 1 : ℤ) : ℝ) by
    field_simp [hp.ne']; ring, Int.floor_intCast]
  ring

/-- If `openClosedCount c p a b > 0`, then `nextArr c p a ≤ b`. -/
lemma nextArr_le_of_openClosedCount_pos {c p a b : ℝ} (hp : 0 < p)
    (hpos : 0 < openClosedCount c p a b) : nextArr c p a ≤ b := by
  unfold openClosedCount nextArr at *
  have hle : ((⌊(a - c) / p⌋ + 1 : ℤ) : ℝ) ≤ (⌊(b - c) / p⌋ : ℝ) := by exact_mod_cast (by omega)
  linarith [(le_div_iff₀ hp).mp (hle.trans (Int.floor_le _))]

/-- Pointwise jump equality: if `openClosedCount c p a s = 0` on `[a, b)`, then
`closedCount c p b b = openClosedCount c p a b`. -/
lemma closedCount_self_eq_openClosedCount {c p a b : ℝ} (hp : 0 < p) (hab : a < b)
    (hzero : ∀ s ∈ Set.Ico a b, openClosedCount c p a s = 0) :
    closedCount c p b b = openClosedCount c p a b := by
  set k : ℤ := ⌊(b - c) / p⌋
  have hk_lt := Int.lt_floor_add_one ((b - c) / p)
  rcases eq_or_lt_of_le (Int.floor_le ((b - c) / p)) with hEq | hLt
  · set s := max a (b - p / 2)
    have hs : s ∈ Set.Ico a b := ⟨le_max_left _ _, max_lt hab (by linarith)⟩
    have hbc : b - c = (k : ℝ) * p := by have := (eq_div_iff hp.ne').mp hEq; linarith
    have hfl_s : ⌊(s - c) / p⌋ = k - 1 := Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨(le_div_iff₀ hp).mpr (by linarith [le_max_right a (b - p / 2)]),
        (div_lt_iff₀ hp).mpr (by linarith [hs.2])⟩)
    have hsz := hzero s hs
    unfold closedCount openClosedCount at hsz ⊢
    rw [hfl_s] at hsz
    rw [show ⌈(b - c) / p⌉ = k by rw [← hEq, Int.ceil_intCast]]
    omega
  · set s := max a (c + p * (k : ℝ))
    have hs : s ∈ Set.Ico a b :=
      ⟨le_max_left _ _, max_lt hab (by linarith [(lt_div_iff₀ hp).mp hLt])⟩
    have hfl_s : ⌊(s - c) / p⌋ = k := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hp).mpr (by linarith [le_max_right a (c + p * (k : ℝ))]),
        (div_lt_div_of_pos_right (by linarith [hs.2]) hp).trans hk_lt⟩
    have hsz := hzero s hs
    unfold closedCount openClosedCount at hsz ⊢
    rw [hfl_s] at hsz
    rw [show ⌈(b - c) / p⌉ = k + 1 from
      Int.ceil_eq_iff.mpr (by push_cast; exact ⟨by linarith, hk_lt.le⟩)]
    omega

end PeriodicCounting

end Papers.arxiv_2511_00873
