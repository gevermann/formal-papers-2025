module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikky Avila, Hank He, Reza Rastegar, Jamie
   Tolan, Tobias Tiecke, and Brian White, "Catalyzing System-level Decarbonization: An Analysis
   of Carbon Matching As An Accounting Framework", arXiv:2511.19666 (v1),
   https://arxiv.org/abs/2511.19666v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19666.SystemBalance
public import Papers.arxiv_2511_19666.ThreeBusAnalysis

/-!
# Carbon Capture Intensity Sensitivity and Multi-Period Storage Carbon Balance

Carbon-capture generation intensity reduction sensitivity, single-period and multi-period energy
storage `MER` carbon footprints, Appendix A storage sign characterizations and discrepancy witness,
and multi-period temporal `MER` system balance on finite electric power grids and `baseThreeBusNet`,
formalizing Section 4.4 and Appendix A of `arXiv:2511.19666v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19666.merGenFootprint_lt_of_emissionRate_lt`,
  `Papers.arxiv_2511_19666.merGenFootprint_neg_iff_of_pos`: strict decrease of generator `MER`
  carbon footprints under carbon-capture intensity reduction and negative-footprint credit threshold
  `E i < mer i`.
- `Papers.arxiv_2511_19666.storageFootprintGeneral`,
  `Papers.arxiv_2511_19666.storageFootprintGeneral_def`,
  `Papers.arxiv_2511_19666.storageFootprint`,
  `Papers.arxiv_2511_19666.storageFootprint_def`,
  `Papers.arxiv_2511_19666.storageFootprintGeneral_zero_same_eq`,
  `Papers.arxiv_2511_19666.storageFootprint_eq_zero_of_eq`,
  `Papers.arxiv_2511_19666.storageNodeFootprint_neg_iff`,
  `Papers.arxiv_2511_19666.storageFootprint_neg_of_charge_lt_discharge`,
  `Papers.arxiv_2511_19666.erratum3_storageFootprint_pos_of_discharge_lt_charge`: general and
  lossless zero-operational-emissions storage footprint formulas, zero-footprint equality case,
  sharp negative-footprint characterizations (`merCharge < merDischarge`), and disproof of the
  reversed inequality in Appendix A.
- `Papers.arxiv_2511_19666.mer_temporal_system_balance`,
  `Papers.arxiv_2511_19666.temporalStorageFootprint`,
  `Papers.arxiv_2511_19666.temporalStorageFootprint_def`,
  `Papers.arxiv_2511_19666.mer_temporal_storage_system_balance`,
  `Papers.arxiv_2511_19666.temporalStorageFootprint_twoPeriod_eq`,
  `Papers.arxiv_2511_19666.mer_twoPeriod_storage_system_balance`,
  `Papers.arxiv_2511_19666.threeBus_twoPeriod_storage_witness`: multi-period temporal `MER`
  system balance without and with storage, lossless two-period specialization, and concrete
  two-period DC OPF plus battery-storage witness on `baseThreeBusNet`.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- Section 4.4.2 carbon-capture investment prose (line 518):
  `Papers.arxiv_2511_19666.merGenFootprint_lt_of_emissionRate_lt`,
  `Papers.arxiv_2511_19666.merGenFootprint_neg_iff_of_pos`.
- Appendix A `\label{sec:MER_storage}`, `\label{eqn:carbon_footprint_storage}` (lines 577--595):
  `Papers.arxiv_2511_19666.storageFootprintGeneral`,
  `Papers.arxiv_2511_19666.storageFootprintGeneral_def`,
  `Papers.arxiv_2511_19666.storageFootprint`,
  `Papers.arxiv_2511_19666.storageFootprint_def`,
  `Papers.arxiv_2511_19666.storageFootprintGeneral_zero_same_eq`,
  `Papers.arxiv_2511_19666.storageFootprint_eq_zero_of_eq`,
  `Papers.arxiv_2511_19666.storageNodeFootprint_neg_iff`,
  `Papers.arxiv_2511_19666.storageFootprint_neg_of_charge_lt_discharge`,
  `Papers.arxiv_2511_19666.erratum3_storageFootprint_pos_of_discharge_lt_charge`,
  `Papers.arxiv_2511_19666.mer_temporal_system_balance`,
  `Papers.arxiv_2511_19666.temporalStorageFootprint`,
  `Papers.arxiv_2511_19666.temporalStorageFootprint_def`,
  `Papers.arxiv_2511_19666.mer_temporal_storage_system_balance`,
  `Papers.arxiv_2511_19666.temporalStorageFootprint_twoPeriod_eq`,
  `Papers.arxiv_2511_19666.mer_twoPeriod_storage_system_balance`,
  `Papers.arxiv_2511_19666.threeBus_twoPeriod_storage_witness`.

## Formalization Notes

- Statement discrepancy in the sign condition following `\label{eqn:carbon_footprint_storage}` in
  Appendix A (`\label{sec:MER_storage}`, line 590): `\label{eqn:carbon_footprint_storage}` defines
  the lossless zero-operational-emissions storage footprint as
  `∑ i, (merCharge i - merDischarge i) * s i` (`Papers.arxiv_2511_19666.storageFootprint`), where
  `merCharge` (`MER_{i,c}`) is the marginal emissions rate at the time of charging and
  `merDischarge` (`MER_{i,g}`) is the marginal emissions rate at the time of discharging. The
  accompanying text writes that if `MER_{i,g} < MER_{i,c}`, the storage facility enjoys a negative
  emissions footprint. For strictly positive stored power `0 < s i`, however,
  `(merCharge i - merDischarge i) * s i < 0` holds if and only if `merCharge i < merDischarge i`
  (`Papers.arxiv_2511_19666.storageNodeFootprint_neg_iff`,
  `Papers.arxiv_2511_19666.storageFootprint_neg_of_charge_lt_discharge`), whereas under the
  literal inequality `merDischarge i < merCharge i` on active storage buses, `storageFootprint` is
  strictly positive rather than negative
  (`Papers.arxiv_2511_19666.erratum3_storageFootprint_pos_of_discharge_lt_charge`,
  `Papers.arxiv_2511_19666.threeBus_twoPeriod_storage_witness`).
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### 1. Carbon Capture Intensity Reduction Sensitivity -/

section CarbonCapture

/-- Lowering the Scope 1 emissions intensity rate at bus `i` (`E₁ i < E₂ i`, e.g., via carbon
capture) strictly reduces `merGenFootprint` whenever generation at bus `i` is strictly positive
(`0 < g i`). -/
theorem merGenFootprint_lt_of_emissionRate_lt {V : Type*} {E₁ E₂ mer g : V → ℝ} {i : V}
    (hE : E₁ i < E₂ i) (hg : 0 < g i) :
    merGenFootprint E₁ mer g i < merGenFootprint E₂ mer g i := by
  rw [merGenFootprint_def, merGenFootprint_def]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right hE (mer i)) hg

/-- For strictly positive generation `0 < g i`, a generator at bus `i` achieves a strictly negative
`MER` carbon footprint (earning carbon credits) if and only if its Scope 1 emissions rate `E i` is
strictly below the local marginal emissions rate `mer i`. -/
theorem merGenFootprint_neg_iff_of_pos {V : Type*} {E mer g : V → ℝ} {i : V} (hg : 0 < g i) :
    merGenFootprint E mer g i < 0 ↔ E i < mer i := by
  rw [merGenFootprint_def]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ (E i - mer i) * g i := mul_nonneg (sub_nonneg.mpr hle) hg.le
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hg

end CarbonCapture

/-! ### 2. Storage in Marginal Emissions System Balance and Appendix A Discrepancy Analysis -/

section StorageSingle

/-- General storage `MER` carbon footprint combining charging load footprint
`totalLoadFootprint merCharge lCharge` and discharging generation footprint
`totalGenFootprint EStorage merDischarge gDischarge`. -/
@[expose] def storageFootprintGeneral {V : Type*} [Fintype V]
    (merCharge EStorage merDischarge lCharge gDischarge : V → ℝ) : ℝ :=
  totalLoadFootprint merCharge lCharge + totalGenFootprint EStorage merDischarge gDischarge

theorem storageFootprintGeneral_def {V : Type*} [Fintype V]
    (merCharge EStorage merDischarge lCharge gDischarge : V → ℝ) :
    storageFootprintGeneral merCharge EStorage merDischarge lCharge gDischarge =
      totalLoadFootprint merCharge lCharge +
        totalGenFootprint EStorage merDischarge gDischarge := rfl

/-- Lossless (`100%` efficiency) zero-operational-emissions storage `MER` carbon footprint
`∑ i, (merCharge i - merDischarge i) * s i` across buses `i : V`. -/
@[expose] def storageFootprint {V : Type*} [Fintype V] (merCharge merDischarge s : V → ℝ) : ℝ :=
  ∑ i : V, (merCharge i - merDischarge i) * s i

theorem storageFootprint_def {V : Type*} [Fintype V] (merCharge merDischarge s : V → ℝ) :
    storageFootprint merCharge merDischarge s =
      ∑ i : V, (merCharge i - merDischarge i) * s i := rfl

/-- Under zero operational storage emissions (`EStorage = 0`) and `100%` round-trip efficiency
(`lCharge = gDischarge = s`), `storageFootprintGeneral` simplifies to `storageFootprint`. -/
@[simp, grind =]
theorem storageFootprintGeneral_zero_same_eq {V : Type*} [Fintype V]
    (merCharge merDischarge s : V → ℝ) :
    storageFootprintGeneral merCharge 0 merDischarge s s =
      storageFootprint merCharge merDischarge s := by
  rw [storageFootprintGeneral_def, totalLoadFootprint_def, totalGenFootprint_def,
    storageFootprint_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [merLoadFootprint_def, merGenFootprint_def, Pi.zero_apply]
  ring

/-- When charging and discharging marginal emissions rates agree at every bus
(`∀ i, merCharge i = merDischarge i`), `storageFootprint` vanishes. -/
theorem storageFootprint_eq_zero_of_eq {V : Type*} [Fintype V] {merCharge merDischarge s : V → ℝ}
    (heq : ∀ i : V, merCharge i = merDischarge i) :
    storageFootprint merCharge merDischarge s = 0 := by
  rw [storageFootprint_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [heq i, sub_self, zero_mul]

/-- Sharp single-node storage sign characterization: for strictly positive stored power `0 < s i`,
the nodal storage footprint `(merCharge i - merDischarge i) * s i` is strictly negative if and only
if the charging `MER` is strictly below the discharging `MER` (`merCharge i < merDischarge i`). -/
theorem storageNodeFootprint_neg_iff {V : Type*} {merCharge merDischarge s : V → ℝ} {i : V}
    (hs : 0 < s i) :
    (merCharge i - merDischarge i) * s i < 0 ↔ merCharge i < merDischarge i := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ (merCharge i - merDischarge i) * s i := mul_nonneg (sub_nonneg.mpr hle) hs.le
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hs

/-- Repaired system-wide negative storage footprint condition: when `s` is componentwise
nonnegative, strictly positive at some bus `i₀`, and every active storage bus (`0 < s i`) charges
at a strictly lower `MER` than it discharges (`merCharge i < merDischarge i`),
`storageFootprint merCharge merDischarge s < 0`. -/
theorem storageFootprint_neg_of_charge_lt_discharge {V : Type*} [Fintype V]
    {merCharge merDischarge s : V → ℝ} (hs_nn : ∀ i : V, 0 ≤ s i)
    (hs_pos : ∃ i₀ : V, 0 < s i₀)
    (hmer : ∀ i : V, 0 < s i → merCharge i < merDischarge i) :
    storageFootprint merCharge merDischarge s < 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs_pos
  rw [storageFootprint_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : (merCharge i₀ - merDischarge i₀) * s i₀ < 0 :=
    (storageNodeFootprint_neg_iff hi₀).mpr (hmer i₀ hi₀)
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (merCharge i - merDischarge i) * s i ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hs_nn i) with hi | hi
    · rw [← hi, mul_zero]
    · exact ((storageNodeFootprint_neg_iff hi).mpr (hmer i hi)).le
  linarith

/-- Disproof of the literal sign condition in Appendix A: when `s` is
componentwise nonnegative, strictly positive at some bus `i₀`, and every active storage bus
satisfies the literal inequality `merDischarge i < merCharge i` (`MER_{i,g} < MER_{i,c}`),
`storageFootprint` is strictly positive and therefore not negative. -/
theorem erratum3_storageFootprint_pos_of_discharge_lt_charge {V : Type*} [Fintype V]
    {merCharge merDischarge s : V → ℝ} (hs_nn : ∀ i : V, 0 ≤ s i)
    (hs_pos : ∃ i₀ : V, 0 < s i₀)
    (hmer : ∀ i : V, 0 < s i → merDischarge i < merCharge i) :
    0 < storageFootprint merCharge merDischarge s ∧
      ¬ storageFootprint merCharge merDischarge s < 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs_pos
  have hpos : 0 < storageFootprint merCharge merDischarge s := by
    rw [storageFootprint_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : 0 < (merCharge i₀ - merDischarge i₀) * s i₀ :=
      mul_pos (sub_pos.mpr (hmer i₀ hi₀)) hi₀
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (merCharge i - merDischarge i) * s i := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hs_nn i) with hi | hi
      · rw [← hi, mul_zero]
      · exact (mul_pos (sub_pos.mpr (hmer i hi)) hi).le
    linarith
  exact ⟨hpos, not_lt_of_gt hpos⟩

end StorageSingle

/-! ### 3. Multi-Period Temporal System Balance (Without and With Storage) -/

section TemporalStorage

/-- Multi-period `MER` system carbon balance without storage: if nodal Kirchhoff power conservation
holds at every time step `τ : T`, summing `totalMerFootprint` over `T` equals total multi-period
physical Scope 1 generation emissions `∑ τ, systemEmissions (E τ) (g τ)`. -/
theorem mer_temporal_system_balance {T V E_line : Type*} [Fintype T] [Fintype V] [DecidableEq V]
    [Fintype E_line] {fromNode toNode : E_line → V} (E mer : T → V → ℝ)
    {g l : T → V → ℝ} {t : T → E_line → ℝ}
    (hbal : ∀ τ : T, IsNodalPowerBalanced fromNode toNode (t τ) (g τ) (l τ)) :
    ∑ τ : T, totalMerFootprint fromNode toNode (E τ) (mer τ) (g τ) (l τ) (t τ) =
      ∑ τ : T, systemEmissions (E τ) (g τ) :=
  Finset.sum_congr rfl fun τ _ ↦ mer_varying_system_balance (E τ) (mer τ) (hbal τ)

/-- Multi-period storage `MER` carbon footprint across time horizon `T`, summing charging load
footprints `totalLoadFootprint (mer τ) (sCharge τ)` and zero-operational-emissions discharging
generation footprints `totalGenFootprint 0 (mer τ) (sDischarge τ)` over `τ : T`. -/
@[expose] def temporalStorageFootprint {T V : Type*} [Fintype T] [Fintype V]
    (mer sCharge sDischarge : T → V → ℝ) : ℝ :=
  ∑ τ : T, (totalLoadFootprint (mer τ) (sCharge τ) + totalGenFootprint 0 (mer τ) (sDischarge τ))

theorem temporalStorageFootprint_def {T V : Type*} [Fintype T] [Fintype V]
    (mer sCharge sDischarge : T → V → ℝ) :
    temporalStorageFootprint mer sCharge sDischarge =
      ∑ τ : T,
        (totalLoadFootprint (mer τ) (sCharge τ) +
          totalGenFootprint 0 (mer τ) (sDischarge τ)) := rfl

private lemma mer_storage_single_step_balance {V E_line : Type*} [Fintype V] [DecidableEq V]
    [Fintype E_line] {fromNode toNode : E_line → V} (E mer : V → ℝ)
    {g l sCharge sDischarge : V → ℝ} {t : E_line → ℝ}
    (hbal : IsNodalPowerBalanced fromNode toNode t (g + sDischarge) (l + sCharge)) :
    totalLoadFootprint mer l + totalGenFootprint E mer g +
      (totalLoadFootprint mer sCharge + totalGenFootprint 0 mer sDischarge) +
      totalTransFootprint fromNode toNode mer t = systemEmissions E g := by
  have hl_sum :
      totalLoadFootprint mer l + totalLoadFootprint mer sCharge =
        totalLoadFootprint mer (l + sCharge) := by
    rw [totalLoadFootprint_def, totalLoadFootprint_def, totalLoadFootprint_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [merLoadFootprint_def, merLoadFootprint_def, merLoadFootprint_def, Pi.add_apply, mul_add]
  have hcomb :
      totalLoadFootprint mer l + totalGenFootprint E mer g +
          (totalLoadFootprint mer sCharge + totalGenFootprint 0 mer sDischarge) =
        (∑ i : V, netTransmissionIn fromNode toNode t i * mer i) + systemEmissions E g := by
    have hrearr :
        totalLoadFootprint mer l + totalGenFootprint E mer g +
            (totalLoadFootprint mer sCharge + totalGenFootprint 0 mer sDischarge) =
          (totalLoadFootprint mer l + totalLoadFootprint mer sCharge) +
            (totalGenFootprint E mer g + totalGenFootprint 0 mer sDischarge) := by ring
    rw [hrearr, hl_sum, hbal.totalLoadFootprint_eq mer, totalGenFootprint_def,
      totalGenFootprint_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      systemEmissions_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [merGenFootprint_def, merGenFootprint_def, Pi.zero_apply, Pi.add_apply]
    ring
  rw [hcomb, add_right_comm, sum_netTransmissionIn_mul_mer_add_totalTransFootprint, zero_add]

/-- Multi-period `MER` system carbon balance including energy storage: whenever combined generation
`g τ + sDischarge τ` and combined demand `l τ + sCharge τ` satisfy nodal Kirchhoff power
conservation at every time step `τ : T`, conventional load footprints, conventional generation
footprints, `temporalStorageFootprint`, and transmission footprints sum across `T` to physical
Scope 1 emissions `∑ τ, systemEmissions (E τ) (g τ)`. -/
theorem mer_temporal_storage_system_balance {T V E_line : Type*} [Fintype T] [Fintype V]
    [DecidableEq V] [Fintype E_line] {fromNode toNode : E_line → V} (E mer : T → V → ℝ)
    {g l sCharge sDischarge : T → V → ℝ} {t : T → E_line → ℝ}
    (hbal : ∀ τ : T,
      IsNodalPowerBalanced fromNode toNode (t τ) (g τ + sDischarge τ) (l τ + sCharge τ)) :
    (∑ τ : T, totalLoadFootprint (mer τ) (l τ)) +
      (∑ τ : T, totalGenFootprint (E τ) (mer τ) (g τ)) +
      temporalStorageFootprint mer sCharge sDischarge +
      (∑ τ : T, totalTransFootprint fromNode toNode (mer τ) (t τ)) =
      ∑ τ : T, systemEmissions (E τ) (g τ) := by
  rw [temporalStorageFootprint_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun τ _ ↦ mer_storage_single_step_balance (E τ) (mer τ) (hbal τ)

/-- Over a two-period (`Fin 2`) lossless cycle that charges `s` in period `0` (`sCharge = ![s, 0]`)
and discharges `s` in period `1` (`sDischarge = ![0, s]`), `temporalStorageFootprint` reduces to
`storageFootprint (mer 0) (mer 1) s`. -/
@[simp, grind =]
theorem temporalStorageFootprint_twoPeriod_eq {V : Type*} [Fintype V] (mer : Fin 2 → V → ℝ)
    (s : V → ℝ) :
    temporalStorageFootprint mer ![s, 0] ![0, s] = storageFootprint (mer 0) (mer 1) s := by
  rw [temporalStorageFootprint_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz1 : totalGenFootprint (0 : V → ℝ) (mer 0) 0 = 0 := by
    simp [totalGenFootprint_def, merGenFootprint_def]
  have hz2 : totalLoadFootprint (mer 1) 0 = 0 := by
    simp [totalLoadFootprint_def, merLoadFootprint_def]
  rw [hz1, hz2, add_zero, zero_add, ← storageFootprintGeneral_def,
    storageFootprintGeneral_zero_same_eq]

/-- Two-period lossless storage system carbon balance: if period `0` satisfies nodal power balance
with charging load `l 0 + s` and period `1` satisfies nodal power balance with discharging
generation `g 1 + s`, then two-period conventional load, conventional generation,
`storageFootprint (mer 0) (mer 1) s`, and transmission footprints sum to two-period Scope 1
emissions. -/
theorem mer_twoPeriod_storage_system_balance {V E_line : Type*} [Fintype V] [DecidableEq V]
    [Fintype E_line] {fromNode toNode : E_line → V} (E mer : Fin 2 → V → ℝ)
    {g l : Fin 2 → V → ℝ} {s : V → ℝ} {t : Fin 2 → E_line → ℝ}
    (hbal0 : IsNodalPowerBalanced fromNode toNode (t 0) (g 0) (l 0 + s))
    (hbal1 : IsNodalPowerBalanced fromNode toNode (t 1) (g 1 + s) (l 1)) :
    (∑ τ : Fin 2, totalLoadFootprint (mer τ) (l τ)) +
      (∑ τ : Fin 2, totalGenFootprint (E τ) (mer τ) (g τ)) +
      storageFootprint (mer 0) (mer 1) s +
      (∑ τ : Fin 2, totalTransFootprint fromNode toNode (mer τ) (t τ)) =
      ∑ τ : Fin 2, systemEmissions (E τ) (g τ) := by
  rw [← temporalStorageFootprint_twoPeriod_eq mer s]
  refine mer_temporal_storage_system_balance E mer fun τ ↦ ?_
  fin_cases τ
  · simpa only [Fin.zero_eta, Matrix.cons_val_zero, add_zero] using hbal0
  · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, add_zero] using hbal1

/-- Concrete two-period DC OPF plus battery-storage witness on `baseThreeBusNet`:
off-peak period `0` (`l₀ = ![0, 0, 10]`, battery charge `s = ![0, 0, 5]`, uncongested net load
`![0, 0, 15]`, `mer₀ = 0`) and on-peak period `1` (`l₁ = ![0, 0, 50]`, battery discharge
`s = ![0, 0, 5]`, congested net load `baseThreeBusLoad = ![0, 0, 45]`, `mer₁ = baseThreeBusMER`)
jointly satisfy:
(1) DC OPF optimality in both periods;
(2) exact nodal `MER` values `mer₀` and `mer₁` from differentiating `dcopfOptimalEmissions`;
(3) `storageFootprint mer₀ mer₁ s = -9 < 0` when charging off-peak and discharging on-peak, versus
`storageFootprint mer₁ mer₀ s = 9 > 0` under the reversed inequality `mer₀ 2 < mer₁ 2`; and
(4) exact two-period system carbon balance `90 + 0 + (-9) + (-54) = 27` ton/h, reducing physical
two-period Scope 1 emissions by `9` ton/h relative to unshifted demand (`36` ton/h). -/
theorem threeBus_twoPeriod_storage_witness :
    let l₀ : Fin 3 → ℝ := ![0, 0, 10]
    let l₁ : Fin 3 → ℝ := ![0, 0, 50]
    let s : Fin 3 → ℝ := ![0, 0, 5]
    let d₀ := threeBusUncongestedDispatch (l₀ + s)
    let d₁ := threeBusCongestedDispatch 20 baseThreeBusLoad
    let mer₀ : Fin 3 → ℝ := ![0, 0, 0]
    let mer₁ : Fin 3 → ℝ := baseThreeBusMER
    let l : Fin 2 → Fin 3 → ℝ := ![l₀, l₁]
    let g : Fin 2 → Fin 3 → ℝ := ![d₀.gen, d₁.gen]
    let mer : Fin 2 → Fin 3 → ℝ := ![mer₀, mer₁]
    let t : Fin 2 → Fin 3 → ℝ := ![baseThreeBusNet.branchFlow d₀, baseThreeBusNet.branchFlow d₁]
    let E : Fin 2 → Fin 3 → ℝ := fun _ ↦ baseThreeBusNet.emissionRate
    baseThreeBusNet.IsDCOPFOptimal (l₀ + s) d₀ ∧
      baseThreeBusNet.IsDCOPFOptimal baseThreeBusLoad d₁ ∧
      (∀ i : Fin 3,
        marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) (l₀ + s) i = mer₀ i) ∧
      (∀ i : Fin 3,
        marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad i = mer₁ i) ∧
      storageFootprint mer₀ mer₁ s = -9 ∧
      storageFootprint mer₁ mer₀ s = 9 ∧
      (∑ τ : Fin 2, totalLoadFootprint (mer τ) (l τ)) = 90 ∧
      (∑ τ : Fin 2, totalGenFootprint (E τ) (mer τ) (g τ)) = 0 ∧
      (∑ τ : Fin 2,
        totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode (mer τ) (t τ)) = -54 ∧
      (∑ τ : Fin 2, systemEmissions (E τ) (g τ)) = 27 ∧
      (∑ τ : Fin 2, totalLoadFootprint (mer τ) (l τ)) +
        (∑ τ : Fin 2, totalGenFootprint (E τ) (mer τ) (g τ)) +
        storageFootprint (mer 0) (mer 1) s +
        (∑ τ : Fin 2,
          totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode (mer τ) (t τ)) =
        ∑ τ : Fin 2, systemEmissions (E τ) (g τ) ∧
      dcopfOptimalEmissions baseThreeBusNet l₀ + dcopfOptimalEmissions baseThreeBusNet l₁ = 36 := by
  intro l₀ l₁ s d₀ d₁ mer₀ mer₁ l g mer t E
  have hls : l₀ + s = ![0, 0, 15] := by
    funext i
    fin_cases i <;>
      simp only [Pi.add_apply, l₀, s, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have hlow0 :=
    threeBus_uncongested_lowLoad_optimal (capGen1 := 100) (capGen2 := 100) (cap12 := 100)
      (cap23 := 20) (cap13 := 100) (L := 15) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hopt0 : baseThreeBusNet.IsDCOPFOptimal (l₀ + s) d₀ := by
    simpa only [baseThreeBusNet_def, d₀, hls] using hlow0.1
  have hgen0 : d₀.gen = ![0, 15, 0] := by
    simpa only [d₀, hls] using hlow0.2.1
  have hsol1 := threeBus_base_optimal_solution
  have hopt1 : baseThreeBusNet.IsDCOPFOptimal baseThreeBusLoad d₁ := hsol1.1
  have hmer0 :
      ∀ i : Fin 3,
        marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) (l₀ + s) i = mer₀ i := by
    intro i
    rw [baseThreeBusNet_def, hls]
    have hm :=
      threeBus_uncongested_marginalEmissionsRate (capGen1 := 100) (capGen2 := 100) (cap12 := 100)
        (cap23 := 20) (cap13 := 100) (load := ![0, 0, 15]) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    fin_cases i <;> simpa [mer₀] using hm
  have hmer1 := threeBus_base_marginalEmissionsRate
  have hsf_neg : storageFootprint mer₀ mer₁ s = -9 := by
    rw [storageFootprint_def, Fin.sum_univ_three]
    simp only [mer₀, mer₁, baseThreeBusMER_def, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hsf_pos : storageFootprint mer₁ mer₀ s = 9 := by
    rw [storageFootprint_def, Fin.sum_univ_three]
    simp only [mer₀, mer₁, baseThreeBusMER_def, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hl_tot : (∑ τ : Fin 2, totalLoadFootprint (mer τ) (l τ)) = 90 := by
    rw [Fin.sum_univ_two, totalLoadFootprint_def, totalLoadFootprint_def, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [merLoadFootprint_def, mer, mer₀, mer₁, baseThreeBusMER_def, l, l₀, l₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hg_tot : (∑ τ : Fin 2, totalGenFootprint (E τ) (mer τ) (g τ)) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [E, mer, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [threeBus_base_footprints.2.2.1, add_zero, totalGenFootprint_def, hgen0, Fin.sum_univ_three]
    simp only [merGenFootprint_def, baseThreeBusNet_def, threeBusNet_def, mer₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have ht_tot :
      (∑ τ : Fin 2,
        totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode (mer τ) (t τ)) =
        -54 := by
    rw [Fin.sum_univ_two]
    simp only [mer, t, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 :
        totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode mer₀
          (baseThreeBusNet.branchFlow d₀) = 0 := by
      have h0 : mer₀ = fun _ : Fin 3 ↦ (0 : ℝ) := by funext i; fin_cases i <;> simp [mer₀]
      rw [h0, totalTransFootprint_const]
    rw [ht0, zero_add]
    exact threeBus_base_footprints.2.2.2.2.2.2.1
  have hem_tot : (∑ τ : Fin 2, systemEmissions (E τ) (g τ)) = 27 := by
    rw [Fin.sum_univ_two]
    simp only [E, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [systemEmissions_def, systemEmissions_def, hgen0, hsol1.2.1, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [baseThreeBusNet_def, threeBusNet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hbal0 :
      IsNodalPowerBalanced baseThreeBusNet.fromNode baseThreeBusNet.toNode (t 0) (g 0)
        (l 0 + s) := by
    simpa only [t, g, l, Matrix.cons_val_zero] using hopt0.1.isNodalPowerBalanced
  have hbal1 :
      IsNodalPowerBalanced baseThreeBusNet.fromNode baseThreeBusNet.toNode (t 1) (g 1 + s)
        (l 1) := by
    rw [isNodalPowerBalanced_iff]
    intro i
    have hi := (isNodalPowerBalanced_iff _ _ _ _ _).mp hopt1.1.isNodalPowerBalanced i
    have hl1_eq : l₁ i = baseThreeBusLoad i + s i := by
      fin_cases i <;>
        simp only [l₁, baseThreeBusLoad_def, s, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
    simp only [t, g, l, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply]
    linarith
  have hunshifted :
      dcopfOptimalEmissions baseThreeBusNet l₀ + dcopfOptimalEmissions baseThreeBusNet l₁ = 36 := by
    have hu0 : dcopfOptimalEmissions baseThreeBusNet l₀ = 0 := by
      rw [baseThreeBusNet_def]
      exact (threeBus_uncongested_lowLoad_optimal (capGen1 := 100) (capGen2 := 100) (cap12 := 100)
        (cap23 := 20) (cap13 := 100) (L := 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
    have hu1 : dcopfOptimalEmissions baseThreeBusNet l₁ = 36 := by
      have hexp := threeBus_proposed_expansion (capGen2 := 95) (by norm_num)
      simpa only [baseThreeBusNet_def, show (95 : ℝ) + 5 = 100 by norm_num] using hexp.2.2.2.1
    rw [hu0, hu1, zero_add]
  exact ⟨hopt0, hopt1, hmer0, hmer1, hsf_neg, hsf_pos, hl_tot, hg_tot, ht_tot, hem_tot,
    mer_twoPeriod_storage_system_balance E mer hbal0 hbal1, hunshifted⟩

end TemporalStorage

end Papers.arxiv_2511_19666
