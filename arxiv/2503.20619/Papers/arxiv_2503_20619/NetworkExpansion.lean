module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, "Implementing Dynamic Power
   Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion
   Planning", arXiv:2503.20619v1, https://arxiv.org/abs/2503.20619v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BranchFlow.Basic
public import Papers.arxiv_2503_20619.FeedInLimitation

/-!
# Distribution-Grid PV Expansion Regimes, Voltage Rigidity, and Thermal Bottleneck Laws

Network-level generation expansion theory for dynamic active-power feed-in limitations of
photovoltaic (PV) systems in radial medium-voltage (MV) and low-voltage (LV) distribution grids,
adapted from Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, *Implementing
Dynamic Power Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation
Expansion Planning* (`arXiv:2503.20619v1`), under standard Lean axioms: MV/LV squared per-unit
voltage bands (§1), Case (a) new-only vs. Case (b) all-PV curtailment regimes (§2), radial feeder
`LinDistFlow` sandwich dominance, Case (a) voltage rigidity, and Case (b) positive expansion (§3),
thermal-bottleneck capacity scaling and demand-sensitivity attenuation (§4), and concrete 3-bus MV
and LV radial network benchmarks (§5).

## Main declarations

- `Papers.arxiv_2503_20619.mvVoltageMin`, `Papers.arxiv_2503_20619.mvVoltageMax`,
  `Papers.arxiv_2503_20619.lvVoltageMin`, `Papers.arxiv_2503_20619.lvVoltageMax`,
  `Papers.arxiv_2503_20619.mvVoltageBand_ssubset_lvVoltageBand`.
- `Papers.arxiv_2503_20619.caseAPVGeneration`, `Papers.arxiv_2503_20619.caseANetInjection`,
  `Papers.arxiv_2503_20619.caseBPVGeneration`, `Papers.arxiv_2503_20619.caseBNetInjection`,
  `Papers.arxiv_2503_20619.neg_demand_le_caseBNetInjection`,
  `Papers.arxiv_2503_20619.caseBNetInjection_le_caseANetInjection`,
  `Papers.arxiv_2503_20619.caseBNetInjection_lt_caseANetInjection`.
- `Papers.arxiv_2503_20619.IsPassiveLoadRadialFeasible`,
  `Papers.arxiv_2503_20619.IsCaseARadialFeasible`,
  `Papers.arxiv_2503_20619.IsCaseBRadialFeasible`,
  `Papers.arxiv_2503_20619.IsCaseARadialFeasible.to_caseB`,
  `Papers.arxiv_2503_20619.IsCaseARadialFeasible.of_fl_le`,
  `Papers.arxiv_2503_20619.IsCaseBRadialFeasible.of_fl_le`,
  `Papers.arxiv_2503_20619.not_isCaseARadialFeasible_pos_of_voltage_saturated`,
  `Papers.arxiv_2503_20619.exists_pos_isCaseBRadialFeasible_of_curtailed_existing`.
- `Papers.arxiv_2503_20619.thermalMaxNewCap`, `Papers.arxiv_2503_20619.thermalMaxNewCapCaseA`,
  `Papers.arxiv_2503_20619.relativeDemandGain`,
  `Papers.arxiv_2503_20619.feederExport_caseB_le_iff_le_thermalMaxNewCap`,
  `Papers.arxiv_2503_20619.relativeDemandGain_eq`,
  `Papers.arxiv_2503_20619.relativeDemandGain_lt_of_fl_lt`.
- `Papers.arxiv_2503_20619.mv_voltage_saturated_threeBus_witness`,
  `Papers.arxiv_2503_20619.lv_thermal_bottleneck_threeBus_witness`.

## Source correspondence

Corresponds to
`_Implementing_Dynamic_Power_Feed-In_Limitations-um.tex`
(`arXiv:2503.20619v1`): Sections 3.1–3.2 (§1–§2); Sections 4.1.1, 4.1.3, and 5 (§3, §5);
Sections 4.1.2, 4.2.1, and 4.2.4 (§4, §5).
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2503_20619

/-! ### 1. Distribution-Grid Per-Unit Squared Voltage Bands -/

section VoltageBands

/-- Medium-voltage lower squared voltage limit `(0.95)^2 = 361 / 400` p.u. -/
noncomputable def mvVoltageMin : ℝ := (95 / 100) ^ 2
theorem mvVoltageMin_def : mvVoltageMin = (95 / 100) ^ 2 := rfl
@[simp, grind =] theorem mvVoltageMin_eq : mvVoltageMin = (95 / 100) ^ 2 := rfl

/-- Medium-voltage upper squared voltage limit `(1.03)^2 = 10609 / 10000` p.u. -/
noncomputable def mvVoltageMax : ℝ := (103 / 100) ^ 2
theorem mvVoltageMax_def : mvVoltageMax = (103 / 100) ^ 2 := rfl
@[simp, grind =] theorem mvVoltageMax_eq : mvVoltageMax = (103 / 100) ^ 2 := rfl

/-- Low-voltage lower squared voltage limit `(0.90)^2 = 81 / 100` p.u. -/
noncomputable def lvVoltageMin : ℝ := (90 / 100) ^ 2
theorem lvVoltageMin_def : lvVoltageMin = (90 / 100) ^ 2 := rfl
@[simp, grind =] theorem lvVoltageMin_eq : lvVoltageMin = (90 / 100) ^ 2 := rfl

/-- Low-voltage upper squared voltage limit `(1.10)^2 = 121 / 100` p.u. -/
noncomputable def lvVoltageMax : ℝ := (110 / 100) ^ 2
theorem lvVoltageMax_def : lvVoltageMax = (110 / 100) ^ 2 := rfl
@[simp, grind =] theorem lvVoltageMax_eq : lvVoltageMax = (110 / 100) ^ 2 := rfl

/-- Nominal substation squared voltage `1` p.u. lies inside `[mvVoltageMin, mvVoltageMax]`. -/
theorem one_mem_mvVoltageBand : (1 : ℝ) ∈ Set.Icc mvVoltageMin mvVoltageMax := by
  rw [Set.mem_Icc, mvVoltageMin_eq, mvVoltageMax_eq]; constructor <;> norm_num

/-- Nominal substation squared voltage `1` p.u. lies inside `[lvVoltageMin, lvVoltageMax]`. -/
theorem one_mem_lvVoltageBand : (1 : ℝ) ∈ Set.Icc lvVoltageMin lvVoltageMax := by
  rw [Set.mem_Icc, lvVoltageMin_eq, lvVoltageMax_eq]; constructor <;> norm_num

/-- The MV lower squared voltage bound `(0.95)^2` strictly exceeds the LV lower bound `(0.90)^2`. -/
theorem lvVoltageMin_lt_mvVoltageMin : lvVoltageMin < mvVoltageMin := by
  rw [lvVoltageMin_eq, mvVoltageMin_eq]; norm_num

/-- The MV upper squared voltage bound `(1.03)^2` is strictly below `(1.10)^2`. -/
theorem mvVoltageMax_lt_lvVoltageMax : mvVoltageMax < lvVoltageMax := by
  rw [mvVoltageMax_eq, lvVoltageMax_eq]; norm_num

/-- The MV operating squared-voltage interval is a strict subset of the LV interval. -/
theorem mvVoltageBand_ssubset_lvVoltageBand :
    Set.Icc mvVoltageMin mvVoltageMax ⊂ Set.Icc lvVoltageMin lvVoltageMax := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦
      ⟨lvVoltageMin_lt_mvVoltageMin.le.trans hv.1, hv.2.trans mvVoltageMax_lt_lvVoltageMax.le⟩,
    fun heq ↦ ?_⟩
  have hmem : lvVoltageMax ∈ Set.Icc mvVoltageMin mvVoltageMax := by
    rw [heq]; exact ⟨by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num, le_rfl⟩
  exact mvVoltageMax_lt_lvVoltageMax.not_ge hmem.2

/-- Every nodal voltage profile bounded within the MV band is bounded within the LV band. -/
theorem isVoltageBounded_lv_of_mv {V : Type*} {v : V → ℝ}
    (hv : IsVoltageBounded (fun _ ↦ mvVoltageMin) (fun _ ↦ mvVoltageMax) v) :
    IsVoltageBounded (fun _ ↦ lvVoltageMin) (fun _ ↦ lvVoltageMax) v :=
  hv.mono (fun _ ↦ lvVoltageMin_lt_mvVoltageMin.le) (fun _ ↦ mvVoltageMax_lt_lvVoltageMax.le)
end VoltageBands

/-! ### 2. Regulatory Curtailment Regimes: Case (a) vs. Case (b) -/

section RegulatoryRegimes

/-- **Case (a) PV generation**: existing PV `pExist` generates uncurtailed `pExist * cf`, while
newly scaled candidate PV `scal * pCand` is dynamically limited against residual local active
demand `max 0 (d - pExist * cf)`. -/
noncomputable def caseAPVGeneration (fl pExist pCand scal d cf : ℝ) : ℝ :=
  pExist * cf + dynamicGeneration fl (scal * pCand) (max 0 (d - pExist * cf)) (scal * pCand * cf)
theorem caseAPVGeneration_def (fl pExist pCand scal d cf : ℝ) :
    caseAPVGeneration fl pExist pCand scal d cf = pExist * cf +
      dynamicGeneration fl (scal * pCand) (max 0 (d - pExist * cf)) (scal * pCand * cf) := rfl
@[simp, grind =] theorem caseAPVGeneration_apply (fl pExist pCand scal d cf : ℝ) :
    caseAPVGeneration fl pExist pCand scal d cf = pExist * cf +
      dynamicGeneration fl (scal * pCand) (max 0 (d - pExist * cf)) (scal * pCand * cf) := rfl

/-- **Case (a) net nodal active power injection** `caseAPVGeneration - d` into the grid. -/
noncomputable def caseANetInjection (fl pExist pCand scal d cf : ℝ) : ℝ :=
  caseAPVGeneration fl pExist pCand scal d cf - d
theorem caseANetInjection_def (fl pExist pCand scal d cf : ℝ) :
    caseANetInjection fl pExist pCand scal d cf =
      caseAPVGeneration fl pExist pCand scal d cf - d := rfl
@[simp, grind =] theorem caseANetInjection_apply (fl pExist pCand scal d cf : ℝ) :
    caseANetInjection fl pExist pCand scal d cf =
      caseAPVGeneration fl pExist pCand scal d cf - d := rfl

/-- **Case (b) PV generation**: combined PV capacity `pExist + scal * pCand` is jointly subject to
dynamic feed-in limitation `fl` against local active demand `d`. -/
noncomputable def caseBPVGeneration (fl pExist pCand scal d cf : ℝ) : ℝ :=
  dynamicGeneration fl (pExist + scal * pCand) d ((pExist + scal * pCand) * cf)
theorem caseBPVGeneration_def (fl pExist pCand scal d cf : ℝ) :
    caseBPVGeneration fl pExist pCand scal d cf =
      dynamicGeneration fl (pExist + scal * pCand) d ((pExist + scal * pCand) * cf) := rfl
@[simp, grind =] theorem caseBPVGeneration_apply (fl pExist pCand scal d cf : ℝ) :
    caseBPVGeneration fl pExist pCand scal d cf =
      dynamicGeneration fl (pExist + scal * pCand) d ((pExist + scal * pCand) * cf) := rfl

/-- **Case (b) net nodal active power injection** `caseBPVGeneration - d` into the grid. -/
noncomputable def caseBNetInjection (fl pExist pCand scal d cf : ℝ) : ℝ :=
  caseBPVGeneration fl pExist pCand scal d cf - d
theorem caseBNetInjection_def (fl pExist pCand scal d cf : ℝ) :
    caseBNetInjection fl pExist pCand scal d cf =
      caseBPVGeneration fl pExist pCand scal d cf - d := rfl
@[simp, grind =] theorem caseBNetInjection_apply (fl pExist pCand scal d cf : ℝ) :
    caseBNetInjection fl pExist pCand scal d cf =
      caseBPVGeneration fl pExist pCand scal d cf - d := rfl

/-- Exact closed-form `min` representation of `caseAPVGeneration`, valid unconditionally. -/
theorem caseAPVGeneration_eq_min (fl pExist pCand scal d cf : ℝ) :
    caseAPVGeneration fl pExist pCand scal d cf =
      min ((pExist + scal * pCand) * cf) (fl * (scal * pCand) + max (pExist * cf) d) := by
  rw [caseAPVGeneration_def, dynamicGeneration_apply]
  have hmax : pExist * cf + max 0 (d - pExist * cf) = max (pExist * cf) d := by
    rcases le_total d (pExist * cf) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left h, add_zero]
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right h]; ring
  rcases le_total (scal * pCand * cf) (fl * (scal * pCand) + max 0 (d - pExist * cf)) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; linarith

/-- Exact closed-form `min` representation of `caseANetInjection`, valid unconditionally. -/
theorem caseANetInjection_eq_min (fl pExist pCand scal d cf : ℝ) :
    caseANetInjection fl pExist pCand scal d cf =
      min ((pExist + scal * pCand) * cf - d)
        (fl * (scal * pCand) + max (pExist * cf - d) 0) := by
  rw [caseANetInjection_def, caseAPVGeneration_eq_min]
  have hmax : max (pExist * cf) d - d = max (pExist * cf - d) 0 := by
    rcases le_total d (pExist * cf) with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
  rcases le_total ((pExist + scal * pCand) * cf) (fl * (scal * pCand) + max (pExist * cf) d) with
    h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]; linarith

/-- Exact closed-form `min` representation of `caseBNetInjection`, valid unconditionally. -/
theorem caseBNetInjection_eq_min (fl pExist pCand scal d cf : ℝ) :
    caseBNetInjection fl pExist pCand scal d cf =
      min ((pExist + scal * pCand) * cf - d) (fl * (pExist + scal * pCand)) := by
  rw [caseBNetInjection_def, caseBPVGeneration_def, dynamicGeneration_apply]
  rcases le_total ((pExist + scal * pCand) * cf) (fl * (pExist + scal * pCand) + d) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

/-- At a consumer node without existing PV (`pExist = 0`) and `0 ≤ d`, `caseAPVGeneration` reduces
to `dynamicGeneration fl (scal * pCand) d (scal * pCand * cf)`. -/
theorem caseAPVGeneration_zero_pExist {d : ℝ} (hd : 0 ≤ d) (fl pCand scal cf : ℝ) :
    caseAPVGeneration fl 0 pCand scal d cf =
      dynamicGeneration fl (scal * pCand) d (scal * pCand * cf) := by
  rw [caseAPVGeneration_def, zero_mul, zero_add, sub_zero, max_eq_right hd]

/-- At `pExist = 0` and `0 ≤ d`, Case (a) and Case (b) PV generations coincide. -/
theorem caseAPVGeneration_eq_caseBPVGeneration_zero_pExist {d : ℝ} (hd : 0 ≤ d)
    (fl pCand scal cf : ℝ) :
    caseAPVGeneration fl 0 pCand scal d cf = caseBPVGeneration fl 0 pCand scal d cf := by
  rw [caseAPVGeneration_zero_pExist hd, caseBPVGeneration_def, zero_add]

/-- At `pExist = 0` and `0 ≤ d`, Case (a) and Case (b) net nodal injections coincide. -/
theorem caseANetInjection_eq_caseBNetInjection_zero_pExist {d : ℝ} (hd : 0 ≤ d)
    (fl pCand scal cf : ℝ) :
    caseANetInjection fl 0 pCand scal d cf = caseBNetInjection fl 0 pCand scal d cf := by
  rw [caseANetInjection_def, caseBNetInjection_def,
    caseAPVGeneration_eq_caseBPVGeneration_zero_pExist hd]

/-- At `scal = 0`, Case (a) leaves existing PV uncurtailed (`pExist * cf`) for any `fl`. -/
theorem caseAPVGeneration_zero_scal (fl pExist pCand d cf : ℝ) :
    caseAPVGeneration fl pExist pCand 0 d cf = pExist * cf := by
  rw [caseAPVGeneration_eq_min, zero_mul, mul_zero, zero_add, add_zero]
  exact min_eq_left (le_max_left _ _)

/-- At `scal = 0`, Case (a) net injection equals `pExist * cf - d`. -/
theorem caseANetInjection_zero_scal (fl pExist pCand d cf : ℝ) :
    caseANetInjection fl pExist pCand 0 d cf = pExist * cf - d := by
  rw [caseANetInjection_def, caseAPVGeneration_zero_scal]

/-- At `fl = 1`, Case (a) generates `(pExist + scal * pCand) * cf` when `0 ≤ pCand, scal` and
`cf ≤ 1`. -/
theorem caseAPVGeneration_one {pExist pCand scal d cf : ℝ}
    (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal) (hcf₁ : cf ≤ 1) :
    caseAPVGeneration 1 pExist pCand scal d cf = (pExist + scal * pCand) * cf := by
  rw [caseAPVGeneration_eq_min, one_mul]
  have hle : scal * pCand * cf ≤ scal * pCand := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcf₁ (mul_nonneg hscal hpCand)
  exact min_eq_left (by linarith [le_max_left (pExist * cf) d])

/-- At `fl = 1`, Case (b) generates `(pExist + scal * pCand) * cf` when `0 ≤ pExist, pCand, scal, d`
and `cf ≤ 1`. -/
theorem caseBPVGeneration_one {pExist pCand scal d cf : ℝ}
    (hpEx : 0 ≤ pExist) (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal) (hd : 0 ≤ d) (hcf₁ : cf ≤ 1) :
    caseBPVGeneration 1 pExist pCand scal d cf = (pExist + scal * pCand) * cf := by
  rw [caseBPVGeneration_def]
  have htot : 0 ≤ pExist + scal * pCand := add_nonneg hpEx (mul_nonneg hscal hpCand)
  exact dynamicGeneration_one_of_le hd
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcf₁ htot)

/-- Nonnegativity of `caseBPVGeneration` under nonnegative physical parameters. -/
theorem caseBPVGeneration_nonneg {fl pExist pCand scal d cf : ℝ}
    (hfl : 0 ≤ fl) (hpEx : 0 ≤ pExist) (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal)
    (hd : 0 ≤ d) (hcf : 0 ≤ cf) : 0 ≤ caseBPVGeneration fl pExist pCand scal d cf :=
  have htot : 0 ≤ pExist + scal * pCand := add_nonneg hpEx (mul_nonneg hscal hpCand)
  dynamicGeneration_nonneg hfl htot hd (mul_nonneg htot hcf)

/-- Nonnegativity of `caseAPVGeneration` under nonnegative physical parameters. -/
theorem caseAPVGeneration_nonneg {fl pExist pCand scal d cf : ℝ}
    (hfl : 0 ≤ fl) (hpEx : 0 ≤ pExist) (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal) (hcf : 0 ≤ cf) :
    0 ≤ caseAPVGeneration fl pExist pCand scal d cf := by
  rw [caseAPVGeneration_def]; have hnew : 0 ≤ scal * pCand := mul_nonneg hscal hpCand
  exact add_nonneg (mul_nonneg hpEx hcf)
    (dynamicGeneration_nonneg hfl hnew (le_max_left 0 _) (mul_nonneg hnew hcf))

/-- Passive-load lower bound for Case (b): `-d ≤ caseBNetInjection` under nonnegative parameters. -/
theorem neg_demand_le_caseBNetInjection {fl pExist pCand scal d cf : ℝ}
    (hfl : 0 ≤ fl) (hpEx : 0 ≤ pExist) (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal)
    (hd : 0 ≤ d) (hcf : 0 ≤ cf) : -d ≤ caseBNetInjection fl pExist pCand scal d cf := by
  rw [caseBNetInjection_def]; linarith [caseBPVGeneration_nonneg hfl hpEx hpCand hscal hd hcf]

/-- Passive-load lower bound for Case (a): `-d ≤ caseANetInjection` under nonnegative parameters. -/
theorem neg_demand_le_caseANetInjection {fl pExist pCand scal d cf : ℝ}
    (hfl : 0 ≤ fl) (hpEx : 0 ≤ pExist) (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal) (hcf : 0 ≤ cf) :
    -d ≤ caseANetInjection fl pExist pCand scal d cf := by
  rw [caseANetInjection_def]; linarith [caseAPVGeneration_nonneg (d := d) hfl hpEx hpCand hscal hcf]

/-- Exact necessary and sufficient condition for `caseBNetInjection ≤ caseANetInjection`. -/
theorem caseBNetInjection_le_caseANetInjection_iff (fl pExist pCand scal d cf : ℝ) :
    caseBNetInjection fl pExist pCand scal d cf ≤
      caseANetInjection fl pExist pCand scal d cf ↔
      (pExist + scal * pCand) * cf ≤ fl * (scal * pCand) + max (pExist * cf) d ∨
        fl * pExist + d ≤ max (pExist * cf) d := by
  rw [caseBNetInjection_def, caseANetInjection_def, sub_le_sub_iff_right,
    caseBPVGeneration_def, dynamicGeneration_apply, caseAPVGeneration_eq_min]
  refine ⟨fun h ↦ ?_, fun h ↦ le_min (min_le_left _ _) ?_⟩
  · rcases min_le_iff.mp (le_min_iff.mp h).2 with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr (by linarith)
  · rcases h with h₁ | h₂
    · exact (min_le_left _ _).trans h₁
    · exact (min_le_right _ _).trans (by linarith)

/-- Pointwise dominance `caseBNetInjection ≤ caseANetInjection` under disjoint siting (`pExist = 0`
with `0 ≤ d`, `pCand = 0`, or `scal = 0`) or existing-PV surplus (`fl * pExist + d ≤ pExist * cf`).
-/
theorem caseBNetInjection_le_caseANetInjection {fl pExist pCand scal d cf : ℝ} (hd : 0 ≤ d)
    (hdom : pExist = 0 ∨ pCand = 0 ∨ scal = 0 ∨ fl * pExist + d ≤ pExist * cf) :
    caseBNetInjection fl pExist pCand scal d cf ≤
      caseANetInjection fl pExist pCand scal d cf := by
  rw [caseBNetInjection_le_caseANetInjection_iff]
  rcases hdom with rfl | rfl | rfl | hsurp
  · right; simp [max_eq_right hd]
  · left; simp
  · left; simp
  · right; exact hsurp.trans (le_max_left _ _)

/-- Pooled-headroom sharpness witness: when `pExist > 0` and `scal * pCand > 0` are co-located with
`pExist * cf < fl * pExist + d` and `fl < cf`, `caseANetInjection < caseBNetInjection`. -/
theorem caseANetInjection_lt_caseBNetInjection_pooled_witness :
    caseANetInjection (7 / 10) 10 100 1 9 (4 / 5) <
      caseBNetInjection (7 / 10) 10 100 1 9 (4 / 5) := by
  rw [caseANetInjection_eq_min, caseBNetInjection_eq_min]; norm_num

/-- **Strict separation `caseBNetInjection < caseANetInjection`** whenever existing PV output
`pExist * cf` strictly exceeds `fl * pExist + d` (for `0 ≤ pExist, pCand, scal, d`). -/
theorem caseBNetInjection_lt_caseANetInjection {fl pExist pCand scal d cf : ℝ}
    (hpEx : 0 ≤ pExist) (hpCand : 0 ≤ pCand) (hscal : 0 ≤ scal) (hd : 0 ≤ d)
    (hsurp : fl * pExist + d < pExist * cf) :
    caseBNetInjection fl pExist pCand scal d cf <
      caseANetInjection fl pExist pCand scal d cf := by
  have hpEx_pos : 0 < pExist := hpEx.eq_or_lt.resolve_left (by rintro rfl; linarith)
  have hfl_lt_cf : fl < cf := by nlinarith
  have hnew_le : fl * (scal * pCand) ≤ scal * pCand * cf := by
    nlinarith [mul_nonneg hscal hpCand]
  rw [caseBNetInjection_def, caseANetInjection_def, sub_lt_sub_iff_right,
    caseBPVGeneration_def, dynamicGeneration_apply, caseAPVGeneration_eq_min]
  have hcapB : fl * (pExist + scal * pCand) + d < (pExist + scal * pCand) * cf := by linarith
  rw [min_eq_right hcapB.le, lt_min_iff]
  exact ⟨hcapB, by linarith [le_max_left (pExist * cf) d]⟩

/-- Monotonicity of `caseANetInjection` in `fl` when `0 ≤ pC` and `0 ≤ s`. -/
theorem caseANetInjection_mono_fl {fl₁ fl₂ pEx pC s d cf : ℝ}
    (hpC : 0 ≤ pC) (hs : 0 ≤ s) (hfl : fl₁ ≤ fl₂) :
    caseANetInjection fl₁ pEx pC s d cf ≤ caseANetInjection fl₂ pEx pC s d cf := by
  rw [caseANetInjection_def, caseANetInjection_def, caseAPVGeneration_def, caseAPVGeneration_def]
  linarith [dynamicGeneration_mono_fl (demand := max 0 (d - pEx * cf))
    (pAvail := s * pC * cf) (mul_nonneg hs hpC) hfl]

/-- Monotonicity of `caseBNetInjection` in `fl` when `0 ≤ pEx`, `0 ≤ pC`, and `0 ≤ s`. -/
theorem caseBNetInjection_mono_fl {fl₁ fl₂ pEx pC s d cf : ℝ}
    (hpEx : 0 ≤ pEx) (hpC : 0 ≤ pC) (hs : 0 ≤ s) (hfl : fl₁ ≤ fl₂) :
    caseBNetInjection fl₁ pEx pC s d cf ≤ caseBNetInjection fl₂ pEx pC s d cf := by
  rw [caseBNetInjection_def, caseBNetInjection_def, caseBPVGeneration_def, caseBPVGeneration_def]
  linarith [dynamicGeneration_mono_fl (demand := d) (pAvail := (pEx + s * pC) * cf)
    (add_nonneg hpEx (mul_nonneg hs hpC)) hfl]

/-- Monotonicity of `caseANetInjection` in `scal` for `0 ≤ fl`, `0 ≤ pC`, `0 ≤ cf`. -/
theorem caseANetInjection_mono_scal {fl pEx pC s₁ s₂ d cf : ℝ}
    (hfl : 0 ≤ fl) (hpC : 0 ≤ pC) (hcf : 0 ≤ cf) (hs : s₁ ≤ s₂) :
    caseANetInjection fl pEx pC s₁ d cf ≤ caseANetInjection fl pEx pC s₂ d cf := by
  rw [caseANetInjection_eq_min, caseANetInjection_eq_min]
  have h₁ : s₁ * pC ≤ s₂ * pC := mul_le_mul_of_nonneg_right hs hpC
  exact min_le_min (by nlinarith) (by nlinarith)

/-- Monotonicity of `caseBNetInjection` in `scal` for `0 ≤ fl`, `0 ≤ pC`, `0 ≤ cf`. -/
theorem caseBNetInjection_mono_scal {fl pEx pC s₁ s₂ d cf : ℝ}
    (hfl : 0 ≤ fl) (hpC : 0 ≤ pC) (hcf : 0 ≤ cf) (hs : s₁ ≤ s₂) :
    caseBNetInjection fl pEx pC s₁ d cf ≤ caseBNetInjection fl pEx pC s₂ d cf := by
  rw [caseBNetInjection_eq_min, caseBNetInjection_eq_min]
  have h₁ : s₁ * pC ≤ s₂ * pC := mul_le_mul_of_nonneg_right hs hpC
  exact min_le_min (by nlinarith) (by nlinarith)

/-- Unconditional antitonicity of `caseANetInjection` with respect to local active demand `d`. -/
theorem caseANetInjection_antitone_demand {fl pEx pC s d₁ d₂ cf : ℝ} (hd : d₁ ≤ d₂) :
    caseANetInjection fl pEx pC s d₂ cf ≤ caseANetInjection fl pEx pC s d₁ cf := by
  rw [caseANetInjection_eq_min, caseANetInjection_eq_min]
  exact min_le_min (by linarith)
    (add_le_add (le_refl _) (max_le_max (by linarith) (le_refl (0 : ℝ))))

/-- Unconditional antitonicity of `caseBNetInjection` with respect to local active demand `d`. -/
theorem caseBNetInjection_antitone_demand {fl pEx pC s d₁ d₂ cf : ℝ} (hd : d₁ ≤ d₂) :
    caseBNetInjection fl pEx pC s d₂ cf ≤ caseBNetInjection fl pEx pC s d₁ cf := by
  rw [caseBNetInjection_eq_min, caseBNetInjection_eq_min]
  exact min_le_min_right _ (by linarith)
end RegulatoryRegimes

/-! ### 3. Radial Distribution Feeder Expansion Feasibility and Dominance Hierarchy -/

section RadialExpansion

private lemma radialBranchFlow_zero_eq {n : ℕ} :
    radialBranchFlow (0 : Fin (n + 1) → ℝ) = 0 := by
  ext k; rw [radialBranchFlow_apply]; simp

private lemma radialBranchFlow_antitone {n : ℕ} {p₁ p₂ : Fin (n + 1) → ℝ} (hp : p₁ ≤ p₂)
    (k : Fin n) : radialBranchFlow p₂ k ≤ radialBranchFlow p₁ k := by
  rw [radialBranchFlow_apply, radialBranchFlow_apply, neg_le_neg_iff]
  exact Finset.sum_le_sum fun j _ ↦ hp j

/-- **Master radial `LinDistFlow` sandwich theorem**: on an `n`-branch radial feeder with `0 ≤ r k`
and unit reactive power factor (`qInj = 0`, `Q = 0`), any active injection profile `pMid` bounded
pointwise between two feasible profiles `pLo ≤ pMid ≤ pHi` is itself feasible. -/
theorem exists_isLinDistFlowFeasible_radial_of_mem_Icc {n : ℕ} {v₀ : ℝ} {r x sMax : Fin n → ℝ}
    {vMin vMax pLo pMid pHi : Fin (n + 1) → ℝ} (hr : ∀ k, 0 ≤ r k)
    (hlo : pLo ≤ pMid) (hhi : pMid ≤ pHi)
    (hfeasLo : ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
      pLo 0 P 0 v)
    (hfeasHi : ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
      pHi 0 P 0 v) :
    ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
      pMid 0 P 0 v := by
  obtain ⟨PLo, vLo, hLo⟩ := hfeasLo; obtain ⟨PHi, vHi, hHi⟩ := hfeasHi
  rw [isLinDistFlowFeasible_radial_iff, radialBranchFlow_zero_eq] at hLo hHi
  rcases hLo with ⟨rfl, -, rfl, hvLo_nn, hvLo_bd, hthLo⟩
  rcases hHi with ⟨rfl, -, rfl, -, hvHi_bd, hthHi⟩
  refine ⟨radialBranchFlow pMid, radialVoltage v₀ r x (radialBranchFlow pMid) 0, ?_⟩
  rw [isLinDistFlowFeasible_radial_iff, radialBranchFlow_zero_eq]
  have hv_lo_mid : ∀ j, radialVoltage v₀ r x (radialBranchFlow pLo) 0 j ≤
      radialVoltage v₀ r x (radialBranchFlow pMid) 0 j := fun j ↦ by
    simpa only [radialBranchFlow_zero_eq] using radialVoltage_mono_pInj v₀ hr x hlo 0 j
  have hv_mid_hi : ∀ j, radialVoltage v₀ r x (radialBranchFlow pMid) 0 j ≤
      radialVoltage v₀ r x (radialBranchFlow pHi) 0 j := fun j ↦ by
    simpa only [radialBranchFlow_zero_eq] using radialVoltage_mono_pInj v₀ hr x hhi 0 j
  refine ⟨rfl, rfl, rfl, fun j ↦ (hvLo_nn j).trans (hv_lo_mid j),
    fun j ↦ ⟨(hvLo_bd j).1.trans (hv_lo_mid j), (hv_mid_hi j).trans (hvHi_bd j).2⟩, fun k ↦ ?_⟩
  have habs : |radialBranchFlow pMid k| ≤ sMax k := abs_le.mpr
    ⟨(abs_le.mp (hthHi.abs_active_le k)).1.trans (radialBranchFlow_antitone hhi k),
      (radialBranchFlow_antitone hlo k).trans (abs_le.mp (hthLo.abs_active_le k)).2⟩
  refine ⟨(hthLo k).1, ?_⟩
  rw [Pi.zero_apply, zero_pow two_ne_zero, add_zero, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Passive night-time baseline feasibility (`pInj = -d`, `qInj = 0`) on a radial feeder. -/
def IsPassiveLoadRadialFeasible {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax d : Fin (n + 1) → ℝ) : Prop :=
  ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax (-d) 0 P 0 v
theorem isPassiveLoadRadialFeasible_def {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax d : Fin (n + 1) → ℝ) : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d =
      ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
        (-d) 0 P 0 v := rfl
@[simp, grind =] theorem isPassiveLoadRadialFeasible_iff {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax d : Fin (n + 1) → ℝ) : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d ↔
      ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
        (-d) 0 P 0 v := .rfl

/-- **Case (a) radial feeder expansion feasibility** (`qInj = 0`, `Q = 0`). -/
def IsCaseARadialFeasible {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ) (fl scal : ℝ) : Prop :=
  ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
    (fun j ↦ caseANetInjection fl (pExist j) (pCand j) scal (d j) (cf j)) 0 P 0 v
theorem isCaseARadialFeasible_def {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ) (fl scal : ℝ) :
    IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal =
      ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
        (fun j ↦ caseANetInjection fl (pExist j) (pCand j) scal (d j) (cf j)) 0 P 0 v := rfl
@[simp, grind =] theorem isCaseARadialFeasible_iff {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ) (fl scal : ℝ) :
    IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal ↔
      ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
        (fun j ↦ caseANetInjection fl (pExist j) (pCand j) scal (d j) (cf j)) 0 P 0 v := .rfl

/-- **Case (b) radial feeder expansion feasibility** (`qInj = 0`, `Q = 0`). -/
def IsCaseBRadialFeasible {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ) (fl scal : ℝ) : Prop :=
  ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
    (fun j ↦ caseBNetInjection fl (pExist j) (pCand j) scal (d j) (cf j)) 0 P 0 v
theorem isCaseBRadialFeasible_def {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ) (fl scal : ℝ) :
    IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal =
      ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
        (fun j ↦ caseBNetInjection fl (pExist j) (pCand j) scal (d j) (cf j)) 0 P 0 v := rfl
@[simp, grind =] theorem isCaseBRadialFeasible_iff {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ) (fl scal : ℝ) :
    IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal ↔
      ∃ P v, IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax
        (fun j ↦ caseBNetInjection fl (pExist j) (pCand j) scal (d j) (cf j)) 0 P 0 v := .rfl

section RadialDominance
variable {n : ℕ} {v₀ : ℝ} {r x sMax : Fin n → ℝ} {vMin vMax pExist pCand d cf : Fin (n + 1) → ℝ}

/-- **Case (a) `⊆` Case (b) expansion dominance** on radial feeders. -/
theorem IsCaseARadialFeasible.to_caseB {fl scal : ℝ}
    (hr : ∀ k, 0 ≤ r k) (hfl : 0 ≤ fl) (hpEx : ∀ j, 0 ≤ pExist j) (hpCand : ∀ j, 0 ≤ pCand j)
    (hscal : 0 ≤ scal) (hd : ∀ j, 0 ≤ d j) (hcf : ∀ j, 0 ≤ cf j)
    (hdom : ∀ j, pExist j = 0 ∨ pCand j = 0 ∨ scal = 0 ∨ fl * pExist j + d j ≤ pExist j * cf j)
    (hpass : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d)
    (ha : IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal) :
    IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal :=
  exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
    (fun j ↦ neg_demand_le_caseBNetInjection hfl (hpEx j) (hpCand j) hscal (hd j) (hcf j))
    (fun j ↦ caseBNetInjection_le_caseANetInjection (hd j) (hdom j)) hpass ha

/-- **Feed-in tightening monotonicity in Case (a)** (`0 ≤ fl₁ ≤ fl₂`). -/
theorem IsCaseARadialFeasible.of_fl_le {fl₁ fl₂ scal : ℝ}
    (hr : ∀ k, 0 ≤ r k) (hfl₁ : 0 ≤ fl₁) (hfl : fl₁ ≤ fl₂)
    (hpEx : ∀ j, 0 ≤ pExist j) (hpCand : ∀ j, 0 ≤ pCand j) (hscal : 0 ≤ scal) (hcf : ∀ j, 0 ≤ cf j)
    (hpass : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d)
    (ha : IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl₂ scal) :
    IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl₁ scal :=
  exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
    (fun j ↦ neg_demand_le_caseANetInjection hfl₁ (hpEx j) (hpCand j) hscal (hcf j))
    (fun j ↦ caseANetInjection_mono_fl (hpCand j) hscal hfl) hpass ha

/-- **Feed-in tightening monotonicity in Case (b)** (`0 ≤ fl₁ ≤ fl₂`). -/
theorem IsCaseBRadialFeasible.of_fl_le {fl₁ fl₂ scal : ℝ}
    (hr : ∀ k, 0 ≤ r k) (hfl₁ : 0 ≤ fl₁) (hfl : fl₁ ≤ fl₂)
    (hpEx : ∀ j, 0 ≤ pExist j) (hpCand : ∀ j, 0 ≤ pCand j) (hscal : 0 ≤ scal)
    (hd : ∀ j, 0 ≤ d j) (hcf : ∀ j, 0 ≤ cf j)
    (hpass : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d)
    (hb : IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl₂ scal) :
    IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl₁ scal :=
  exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
    (fun j ↦ neg_demand_le_caseBNetInjection hfl₁ (hpEx j) (hpCand j) hscal (hd j) (hcf j))
    (fun j ↦ caseBNetInjection_mono_fl (hpEx j) (hpCand j) hscal hfl) hpass hb

/-- **Scaling-down monotonicity in Case (a)** (`0 ≤ scal₁ ≤ scal₂`). -/
theorem IsCaseARadialFeasible.of_scal_le {fl scal₁ scal₂ : ℝ}
    (hr : ∀ k, 0 ≤ r k) (hfl : 0 ≤ fl) (hpEx : ∀ j, 0 ≤ pExist j) (hpCand : ∀ j, 0 ≤ pCand j)
    (hcf : ∀ j, 0 ≤ cf j) (hscal₁ : 0 ≤ scal₁) (hscal : scal₁ ≤ scal₂)
    (hpass : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d)
    (ha : IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal₂) :
    IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal₁ :=
  exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
    (fun j ↦ neg_demand_le_caseANetInjection hfl (hpEx j) (hpCand j) hscal₁ (hcf j))
    (fun j ↦ caseANetInjection_mono_scal hfl (hpCand j) (hcf j) hscal) hpass ha

/-- **Scaling-down monotonicity in Case (b)** (`0 ≤ scal₁ ≤ scal₂`). -/
theorem IsCaseBRadialFeasible.of_scal_le {fl scal₁ scal₂ : ℝ}
    (hr : ∀ k, 0 ≤ r k) (hfl : 0 ≤ fl) (hpEx : ∀ j, 0 ≤ pExist j) (hpCand : ∀ j, 0 ≤ pCand j)
    (hd : ∀ j, 0 ≤ d j) (hcf : ∀ j, 0 ≤ cf j) (hscal₁ : 0 ≤ scal₁) (hscal : scal₁ ≤ scal₂)
    (hpass : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d)
    (hb : IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal₂) :
    IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal₁ :=
  exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
    (fun j ↦ neg_demand_le_caseBNetInjection hfl (hpEx j) (hpCand j) hscal₁ (hd j) (hcf j))
    (fun j ↦ caseBNetInjection_mono_scal hfl (hpCand j) (hcf j) hscal) hpass hb

/-- **Pre-saturated voltage cap rigidity in Case (a)**: if at `scal = 0` uncurtailed existing PV
already reaches `vMax j₀` at bus `j₀`, `0 ≤ r k`, and some branch `k₀` (`k₀.succ ≤ j₀`, `0 < r k₀`)
precedes a candidate bus `j₁` (`k₀.castSucc < j₁`, `0 < pCand j₁`, `0 < cf j₁`), then for **every**
`0 < fl` and **every** `0 < scal`, `¬ IsCaseARadialFeasible`. -/
theorem not_isCaseARadialFeasible_pos_of_voltage_saturated {j₀ j₁ : Fin (n + 1)} {k₀ : Fin n}
    (hr : ∀ k, 0 ≤ r k) (hpCand : ∀ j, 0 ≤ pCand j) (hcf : ∀ j, 0 ≤ cf j)
    (hsat : radialVoltage v₀ r x (radialBranchFlow (fun j ↦ pExist j * cf j - d j)) 0 j₀ =
      vMax j₀)
    (hkj₀ : k₀.succ ≤ j₀) (hkj₁ : k₀.castSucc < j₁) (hrk₀ : 0 < r k₀)
    (hpCand₁ : 0 < pCand j₁) (hcf₁ : 0 < cf j₁) {fl scal : ℝ} (hfl : 0 < fl) (hscal : 0 < scal) :
    ¬ IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal := by
  rintro ⟨P, v, hfeas⟩
  rw [isLinDistFlowFeasible_radial_iff, radialBranchFlow_zero_eq] at hfeas
  rcases hfeas with ⟨-, -, rfl, -, hvb, -⟩
  let p₀ : Fin (n + 1) → ℝ := fun j ↦ pExist j * cf j - d j
  let pA : Fin (n + 1) → ℝ := fun j ↦ caseANetInjection fl (pExist j) (pCand j) scal (d j) (cf j)
  have hp_le : p₀ ≤ pA := fun j ↦ by
    simpa only [p₀, pA, caseANetInjection_zero_scal] using
      caseANetInjection_mono_scal hfl.le (hpCand j) (hcf j) hscal.le
  have hp_lt : p₀ j₁ < pA j₁ := by
    dsimp only [p₀, pA]
    rw [caseANetInjection_apply, caseAPVGeneration_apply, dynamicGeneration_apply]
    have hpos : 0 < min (scal * pCand j₁ * cf j₁)
        (fl * (scal * pCand j₁) + max 0 (d j₁ - pExist j₁ * cf j₁)) :=
      lt_min (mul_pos (mul_pos hscal hpCand₁) hcf₁)
        (add_pos_of_pos_of_nonneg (mul_pos hfl (mul_pos hscal hpCand₁)) (le_max_left 0 _))
    linarith
  have hv_lt := radialVoltage_lt_of_pInj_lt v₀ hr x hp_le 0 hkj₀ hkj₁ hrk₀ hp_lt
  rw [radialBranchFlow_zero_eq] at hv_lt
  have hv_hi : radialVoltage v₀ r x (radialBranchFlow pA) 0 j₀ ≤ vMax j₀ := (hvb j₀).2
  linarith

/-- **Strict expansion unlocked in Case (b) by curtailing existing PV**: if passive load and
uncurtailed baseline `scal = 0` are feasible (even if voltage-saturated at `vMax`!), `0 ≤ r k`,
`0 < fl`, and every bus `j` with `0 < pCand j` has `fl * pExist j + d j < pExist j * cf j`, then
there exists `0 < scalMax` such that **every** `scal ∈ [0, scalMax]` is `IsCaseBRadialFeasible`. -/
theorem exists_pos_isCaseBRadialFeasible_of_curtailed_existing {fl : ℝ}
    (hr : ∀ k, 0 ≤ r k) (hfl : 0 < fl) (hpEx : ∀ j, 0 ≤ pExist j) (hpCand : ∀ j, 0 ≤ pCand j)
    (hd : ∀ j, 0 ≤ d j) (hcf : ∀ j, 0 ≤ cf j)
    (hpass : IsPassiveLoadRadialFeasible v₀ r x sMax vMin vMax d)
    (hbase : IsCaseARadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl 0)
    (hcurt : ∀ j, 0 < pCand j → fl * pExist j + d j < pExist j * cf j) :
    ∃ scalMax > 0, ∀ scal ∈ Set.Icc 0 scalMax,
      IsCaseBRadialFeasible v₀ r x sMax vMin vMax pExist pCand d cf fl scal := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 0 < pCand j
  let headroom : Fin (n + 1) → ℝ := fun j ↦ (pExist j * cf j - fl * pExist j - d j) / (fl * pCand j)
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS headroom, (Finset.lt_inf'_iff hS).mpr fun j hj ↦ ?_,
      fun scal ⟨hscal₀, hscal_hi⟩ ↦ ?_⟩
    · have hpos : 0 < pCand j := (Finset.mem_filter.mp hj).2
      exact div_pos (by linarith [hcurt j hpos]) (mul_pos hfl hpos)
    · refine exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
        (fun j ↦ neg_demand_le_caseBNetInjection hfl.le (hpEx j) (hpCand j) hscal₀ (hd j) (hcf j))
        (fun j ↦ ?_) hpass hbase
      rw [caseANetInjection_zero_scal, caseBNetInjection_apply, caseBPVGeneration_apply,
        dynamicGeneration_apply]
      rcases (hpCand j).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, add_zero]
        linarith [min_le_left (pExist j * cf j) (fl * pExist j + d j)]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
        have hmul : scal * (fl * pCand j) ≤ pExist j * cf j - fl * pExist j - d j :=
          (le_div_iff₀ (mul_pos hfl hpos)).mp (hscal_hi.trans (Finset.inf'_le headroom hjS))
        linarith [min_le_right ((pExist j + scal * pCand j) * cf j)
          (fl * (pExist j + scal * pCand j) + d j)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun scal ⟨hscal₀, _⟩ ↦
      exists_isLinDistFlowFeasible_radial_of_mem_Icc hr
        (fun j ↦ neg_demand_le_caseBNetInjection hfl.le (hpEx j) (hpCand j) hscal₀ (hd j) (hcf j))
        (fun j ↦ ?_) hpass hbase⟩
    have h0 : pCand j = 0 := le_antisymm (not_lt.mp fun hpos ↦ by
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩; simp [hS] at this) (hpCand j)
    rw [caseANetInjection_zero_scal, caseBNetInjection_apply, caseBPVGeneration_apply,
      dynamicGeneration_apply, h0, mul_zero, add_zero]
    linarith [min_le_left (pExist j * cf j) (fl * pExist j + d j)]
end RadialDominance
end RadialExpansion

/-! ### 4. Thermal-Bottleneck Capacity Laws and Demand-Scaling Sensitivity -/

section ThermalBottleneck
/-- **Case (b) thermal-bottleneck maximum new PV capacity** `(sBar + d - fl * pExist) / fl`. -/
noncomputable def thermalMaxNewCap (fl sBar pExist d : ℝ) : ℝ := (sBar + d - fl * pExist) / fl
theorem thermalMaxNewCap_def (fl sBar pExist d : ℝ) :
    thermalMaxNewCap fl sBar pExist d = (sBar + d - fl * pExist) / fl := rfl
@[simp, grind =] theorem thermalMaxNewCap_apply (fl sBar pExist d : ℝ) :
    thermalMaxNewCap fl sBar pExist d = (sBar + d - fl * pExist) / fl := rfl

/-- **Case (a) thermal-bottleneck maximum new PV capacity** `(sBar + d - pExist) / fl`. -/
noncomputable def thermalMaxNewCapCaseA (fl sBar pExist d : ℝ) : ℝ := (sBar + d - pExist) / fl
theorem thermalMaxNewCapCaseA_def (fl sBar pExist d : ℝ) :
    thermalMaxNewCapCaseA fl sBar pExist d = (sBar + d - pExist) / fl := rfl
@[simp, grind =] theorem thermalMaxNewCapCaseA_apply (fl sBar pExist d : ℝ) :
    thermalMaxNewCapCaseA fl sBar pExist d = (sBar + d - pExist) / fl := rfl

/-- **Relative installable-capacity gain** under proportional demand scaling `d ↦ (1 + δ) * d`. -/
noncomputable def relativeDemandGain (fl sBar pExist d δ : ℝ) : ℝ :=
  (thermalMaxNewCap fl sBar pExist ((1 + δ) * d) - thermalMaxNewCap fl sBar pExist d) /
    thermalMaxNewCap fl sBar pExist d
theorem relativeDemandGain_def (fl sBar pExist d δ : ℝ) :
    relativeDemandGain fl sBar pExist d δ =
      (thermalMaxNewCap fl sBar pExist ((1 + δ) * d) - thermalMaxNewCap fl sBar pExist d) /
        thermalMaxNewCap fl sBar pExist d := rfl
@[simp, grind =] theorem relativeDemandGain_apply (fl sBar pExist d δ : ℝ) :
    relativeDemandGain fl sBar pExist d δ =
      (thermalMaxNewCap fl sBar pExist ((1 + δ) * d) - thermalMaxNewCap fl sBar pExist d) /
        thermalMaxNewCap fl sBar pExist d := rfl

/-- Exact feeder thermal-bottleneck equivalence in Case (b) for `0 < fl ≤ 1`, `0 ≤ pExist`,
`0 ≤ pNew`. -/
theorem feederExport_caseB_le_iff_le_thermalMaxNewCap {fl sBar pExist pNew d : ℝ}
    (hfl₀ : 0 < fl) (hfl₁ : fl ≤ 1) (hpEx : 0 ≤ pExist) (hpNew : 0 ≤ pNew) :
    netGridFeedIn (dynamicGeneration fl (pExist + pNew) 0 (pExist + pNew)) d ≤ sBar ↔
      pNew ≤ thermalMaxNewCap fl sBar pExist d := by
  have hcap : fl * (pExist + pNew) + 0 ≤ pExist + pNew := by
    simpa only [add_zero, one_mul] using mul_le_mul_of_nonneg_right hfl₁ (add_nonneg hpEx hpNew)
  rw [netGridFeedIn_apply, dynamicGeneration_apply, min_eq_right hcap, add_zero,
    thermalMaxNewCap_apply, le_div_iff₀ hfl₀]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact feeder thermal-bottleneck equivalence in Case (a) for `0 < fl ≤ 1`, `0 ≤ pExist`,
`0 ≤ pNew`. -/
theorem feederExport_caseA_le_iff_le_thermalMaxNewCapCaseA {fl sBar pExist pNew d : ℝ}
    (hfl₀ : 0 < fl) (hfl₁ : fl ≤ 1) (hpEx : 0 ≤ pExist) (hpNew : 0 ≤ pNew) :
    netGridFeedIn (caseAPVGeneration fl pExist pNew 1 0 1) d ≤ sBar ↔
      pNew ≤ thermalMaxNewCapCaseA fl sBar pExist d := by
  have hmax : max 0 (0 - pExist * 1) = 0 := max_eq_left (by linarith)
  have hcap : fl * (1 * pNew) + 0 ≤ 1 * pNew * 1 := by
    simpa only [one_mul, mul_one, add_zero] using mul_le_mul_of_nonneg_right hfl₁ hpNew
  rw [netGridFeedIn_apply, caseAPVGeneration_apply, hmax, dynamicGeneration_apply,
    min_eq_right hcap, one_mul, add_zero, mul_one, thermalMaxNewCapCaseA_apply, le_div_iff₀ hfl₀]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact co-located thermal export characterization at peak solar (`cf = 1`) for `0 < fl`. -/
theorem coLocated_netGridFeedIn_le_iff {fl sBar pExist pNew d : ℝ} (hfl : 0 < fl) :
    netGridFeedIn (dynamicGeneration fl (pExist + pNew) d (pExist + pNew)) d ≤ sBar ↔
      pExist + pNew ≤ sBar + d ∨ pNew ≤ thermalMaxNewCap fl sBar pExist 0 := by
  rw [netGridFeedIn_apply, dynamicGeneration_apply, thermalMaxNewCap_apply, add_zero,
    le_div_iff₀ hfl]
  rcases le_total (pExist + pNew) (fl * (pExist + pNew) + d) with h | h
  · rw [min_eq_left h]
    exact ⟨fun hle ↦ Or.inl (by linarith),
      fun hor ↦ hor.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩
  · rw [min_eq_right h]
    exact ⟨fun hle ↦ Or.inr (by linarith),
      fun hor ↦ hor.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

/-- Reciprocal `1 / fl` scaling identity for `thermalMaxNewCapCaseA`. -/
theorem thermalMaxNewCapCaseA_eq_div_fl (fl sBar pExist d : ℝ) :
    thermalMaxNewCapCaseA fl sBar pExist d = thermalMaxNewCapCaseA 1 sBar pExist d / fl := by
  rw [thermalMaxNewCapCaseA_apply, thermalMaxNewCapCaseA_apply, div_one]

/-- Strict `1 / fl` growth of `thermalMaxNewCapCaseA` (`0 < fl₁ < fl₂`, `pExist < sBar + d`). -/
theorem thermalMaxNewCapCaseA_lt_of_fl_lt {fl₁ fl₂ sBar pExist d : ℝ}
    (hfl₁ : 0 < fl₁) (hfl₁₂ : fl₁ < fl₂) (hhead : pExist < sBar + d) :
    thermalMaxNewCapCaseA fl₂ sBar pExist d < thermalMaxNewCapCaseA fl₁ sBar pExist d := by
  rw [thermalMaxNewCapCaseA_apply, thermalMaxNewCapCaseA_apply]
  exact div_lt_div_of_pos_left (sub_pos.mpr hhead) hfl₁ hfl₁₂

/-- Decomposition `thermalMaxNewCap fl sBar pExist d = (sBar + d) / fl - pExist` for `fl ≠ 0`. -/
theorem thermalMaxNewCap_eq_div_sub {fl : ℝ} (hfl : fl ≠ 0) (sBar pExist d : ℝ) :
    thermalMaxNewCap fl sBar pExist d = (sBar + d) / fl - pExist := by
  rw [thermalMaxNewCap_apply, sub_div, mul_div_cancel_left₀ pExist hfl]

/-- Strict growth of Case (b) `thermalMaxNewCap` for `0 < fl₁ < fl₂` whenever `0 < sBar + d`. -/
theorem thermalMaxNewCap_lt_of_fl_lt {fl₁ fl₂ sBar pExist d : ℝ}
    (hfl₁ : 0 < fl₁) (hfl₁₂ : fl₁ < fl₂) (hsd : 0 < sBar + d) :
    thermalMaxNewCap fl₂ sBar pExist d < thermalMaxNewCap fl₁ sBar pExist d := by
  have hfl₂ : 0 < fl₂ := hfl₁.trans hfl₁₂
  rw [thermalMaxNewCap_eq_div_sub hfl₂.ne', thermalMaxNewCap_eq_div_sub hfl₁.ne']
  exact sub_lt_sub_right (div_lt_div_of_pos_left hsd hfl₁ hfl₁₂) pExist

/-- Exact capacity headroom gap `(1 - fl) * pExist / fl` gained by Case (b) over Case (a). -/
theorem thermalMaxNewCap_sub_thermalMaxNewCapCaseA (fl sBar pExist d : ℝ) :
    thermalMaxNewCap fl sBar pExist d - thermalMaxNewCapCaseA fl sBar pExist d =
      (1 - fl) * pExist / fl := by
  rw [thermalMaxNewCap_apply, thermalMaxNewCapCaseA_apply, ← sub_div]; congr 1; ring

/-- Strict Case (b) > Case (a) thermal capacity advantage whenever `0 < fl < 1` and `0 < pExist`. -/
theorem thermalMaxNewCapCaseA_lt_thermalMaxNewCap {fl sBar pExist d : ℝ}
    (hfl₀ : 0 < fl) (hfl₁ : fl < 1) (hpEx : 0 < pExist) :
    thermalMaxNewCapCaseA fl sBar pExist d < thermalMaxNewCap fl sBar pExist d := by
  rw [← sub_pos, thermalMaxNewCap_sub_thermalMaxNewCapCaseA]
  exact div_pos (mul_pos (sub_pos.mpr hfl₁) hpEx) hfl₀

/-- Strict monotonicity of `thermalMaxNewCap` in proportional demand scaling `δ` (`0 < fl, d`). -/
theorem thermalMaxNewCap_strictMono_demand_scale {fl sBar pExist d δ₁ δ₂ : ℝ}
    (hfl : 0 < fl) (hd : 0 < d) (hδ : δ₁ < δ₂) :
    thermalMaxNewCap fl sBar pExist ((1 + δ₁) * d) <
      thermalMaxNewCap fl sBar pExist ((1 + δ₂) * d) := by
  rw [thermalMaxNewCap_apply, thermalMaxNewCap_apply]
  exact div_lt_div_of_pos_right (by nlinarith) hfl

/-- **Exact closed-form identity for `relativeDemandGain`** (`0 < fl`,
`0 < sBar + d - fl * pExist`). -/
theorem relativeDemandGain_eq {fl sBar pExist d : ℝ} (hfl : 0 < fl)
    (hden : 0 < sBar + d - fl * pExist) (δ : ℝ) :
    relativeDemandGain fl sBar pExist d δ = (δ * d) / (sBar + d - fl * pExist) := by
  have hcap : 0 < thermalMaxNewCap fl sBar pExist d := by
    rw [thermalMaxNewCap_apply]; exact div_pos hden hfl
  rw [relativeDemandGain_apply, div_eq_iff hcap.ne', thermalMaxNewCap_apply, thermalMaxNewCap_apply]
  field_simp [hfl.ne', hden.ne']; ring

/-- **Strict antitonicity of relative demand-increase impact in curtailment effectiveness**. -/
theorem relativeDemandGain_lt_of_fl_lt {fl₁ fl₂ sBar pExist d δ : ℝ}
    (hfl₁ : 0 < fl₁) (hfl₁₂ : fl₁ < fl₂) (hpEx : 0 < pExist) (hd : 0 < d) (hδ : 0 < δ)
    (hden₂ : 0 < sBar + d - fl₂ * pExist) :
    relativeDemandGain fl₁ sBar pExist d δ < relativeDemandGain fl₂ sBar pExist d δ := by
  have hlt_den : sBar + d - fl₂ * pExist < sBar + d - fl₁ * pExist := by
    linarith [mul_lt_mul_of_pos_right hfl₁₂ hpEx]
  rw [relativeDemandGain_eq hfl₁ (hden₂.trans hlt_den) δ,
    relativeDemandGain_eq (hfl₁.trans hfl₁₂) hden₂ δ]
  exact div_lt_div_of_pos_left (mul_pos hδ hd) hden₂ hlt_den
end ThermalBottleneck

/-! ### 5. Concrete Multi-Bus Radial MV and LV Network Witnesses -/

section NetworkWitnesses

private lemma radialBranchFlow_threeBus_apply (p : Fin 3 → ℝ) :
    radialBranchFlow p = ![-(p 1 + p 2), -p 2] := by
  ext k; fin_cases k
  · change radialBranchFlow p 0 = -(p 1 + p 2); rw [radialBranchFlow_apply]
    have hf : (Finset.univ.filter fun j : Fin 3 ↦ (0 : Fin 2).castSucc < j) = {1, 2} := by
      ext j; fin_cases j <;> simp
    rw [hf, Finset.sum_pair (by decide)]
  · change radialBranchFlow p 1 = -p 2; rw [radialBranchFlow_apply]
    have hf : (Finset.univ.filter fun j : Fin 3 ↦ (1 : Fin 2).castSucc < j) = {2} := by
      ext j; fin_cases j <;> simp
    rw [hf, Finset.sum_singleton]

private lemma radialVoltage_threeBus_apply (v₀ : ℝ) (r x P Q : Fin 2 → ℝ) :
    radialVoltage v₀ r x P Q =
      ![v₀, v₀ - 2 * (r 0 * P 0 + x 0 * Q 0),
        v₀ - 2 * ((r 0 * P 0 + x 0 * Q 0) + (r 1 * P 1 + x 1 * Q 1))] := by
  ext j; fin_cases j
  · change radialVoltage v₀ r x P Q 0 = v₀; rw [radialVoltage_apply]
    have hf : (Finset.univ.filter fun k : Fin 2 ↦ k.succ ≤ (0 : Fin 3)) = ∅ := by
      ext k; fin_cases k <;> simp
    rw [hf, Finset.sum_empty]; ring
  · change radialVoltage v₀ r x P Q 1 = v₀ - 2 * (r 0 * P 0 + x 0 * Q 0); rw [radialVoltage_apply]
    have hf : (Finset.univ.filter fun k : Fin 2 ↦ k.succ ≤ (1 : Fin 3)) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hf, Finset.sum_singleton]
  · change radialVoltage v₀ r x P Q 2 =
      v₀ - 2 * ((r 0 * P 0 + x 0 * Q 0) + (r 1 * P 1 + x 1 * Q 1)); rw [radialVoltage_apply]
    have hf : (Finset.univ.filter fun k : Fin 2 ↦ k.succ ≤ (2 : Fin 3)) = {0, 1} := by
      ext k; fin_cases k <;> simp
    rw [hf, Finset.sum_pair (by decide)]

private lemma radialThreeBus_feasible_iff {v₀ : ℝ} {r x sMax : Fin 2 → ℝ}
    {vMin vMax p : Fin 3 → ℝ} :
    (∃ P v, IsLinDistFlowFeasible (radialFrom 2) (radialTo 2) 0 v₀ r x sMax vMin vMax p 0 P 0 v) ↔
      let P := ![-(p 1 + p 2), -p 2]
      let v : Fin 3 → ℝ := ![v₀, v₀ - 2 * (r 0 * P 0), v₀ - 2 * (r 0 * P 0 + r 1 * P 1)]
      (∀ j, 0 ≤ v j) ∧ (∀ j, vMin j ≤ v j ∧ v j ≤ vMax j) ∧
        ∀ k, 0 ≤ sMax k ∧ (P k) ^ 2 ≤ (sMax k) ^ 2 := by
  dsimp only
  have hz : radialBranchFlow (0 : Fin 3 → ℝ) = 0 := by
    rw [radialBranchFlow_threeBus_apply]; ext k; fin_cases k <;> norm_num
  have hv_eq_form : ∀ P : Fin 2 → ℝ, radialVoltage v₀ r x P 0 =
      ![v₀, v₀ - 2 * (r 0 * P 0), v₀ - 2 * (r 0 * P 0 + r 1 * P 1)] := fun P ↦ by
    rw [radialVoltage_threeBus_apply]; simp
  refine ⟨fun ⟨P, v, hf⟩ ↦ ?_, fun ⟨hv, hvb, hth⟩ ↦
    ⟨radialBranchFlow p, radialVoltage v₀ r x (radialBranchFlow p) 0, ?_⟩⟩
  · rw [isLinDistFlowFeasible_radial_iff, hz, isVoltageBounded_iff,
      isBranchThermalBounded_iff] at hf
    rcases hf with ⟨rfl, -, rfl, hv, hvb, hth⟩
    rw [hv_eq_form, radialBranchFlow_threeBus_apply] at hv hvb
    rw [radialBranchFlow_threeBus_apply] at hth
    exact ⟨hv, hvb, fun k ↦ ⟨(hth k).1, by simpa using (hth k).2⟩⟩
  · rw [isLinDistFlowFeasible_radial_iff, hz, isVoltageBounded_iff, isBranchThermalBounded_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rwa [hv_eq_form, radialBranchFlow_threeBus_apply]
    · rwa [hv_eq_form, radialBranchFlow_threeBus_apply]
    · intro k; rw [radialBranchFlow_threeBus_apply]
      exact ⟨(hth k).1, by simpa using (hth k).2⟩

private lemma radialThreeBus_check {r x sMax : Fin 2 → ℝ} {vLo vHi : ℝ} {p : Fin 3 → ℝ}
    (hv₀ : 0 ≤ (1 : ℝ) ∧ vLo ≤ 1 ∧ 1 ≤ vHi)
    (hv₁ : 0 ≤ 1 - 2 * (r 0 * -(p 1 + p 2)) ∧ vLo ≤ 1 - 2 * (r 0 * -(p 1 + p 2)) ∧
      1 - 2 * (r 0 * -(p 1 + p 2)) ≤ vHi)
    (hv₂ : 0 ≤ 1 - 2 * (r 0 * -(p 1 + p 2) + r 1 * -p 2) ∧
      vLo ≤ 1 - 2 * (r 0 * -(p 1 + p 2) + r 1 * -p 2) ∧
      1 - 2 * (r 0 * -(p 1 + p 2) + r 1 * -p 2) ≤ vHi)
    (hth₀ : 0 ≤ sMax 0 ∧ (-(p 1 + p 2)) ^ 2 ≤ (sMax 0) ^ 2)
    (hth₁ : 0 ≤ sMax 1 ∧ (-p 2) ^ 2 ≤ (sMax 1) ^ 2) :
    ∃ P v, IsLinDistFlowFeasible (radialFrom 2) (radialTo 2) 0 1 r x sMax
      (fun _ ↦ vLo) (fun _ ↦ vHi) p 0 P 0 v := by
  rw [radialThreeBus_feasible_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · fin_cases j <;> [exact hv₀.1; exact hv₁.1; exact hv₂.1]
  · fin_cases j <;> [exact hv₀.2; exact hv₁.2; exact hv₂.2]
  · fin_cases k <;> [exact hth₀; exact hth₁]

/-- **Three-bus radial MV voltage-saturated benchmark**: on `0 → 1 → 2` within
`[mvVoltageMin, mvVoltageMax] = [0.95^2, 1.03^2]`, passive load and `scal = 0` are feasible with
exact `1.03^2` bus `2` saturation, no `scal > 0` is Case (a) feasible for any `fl > 0`, while
Case (b) at `fl = 7 / 10` admits strictly positive `scal = 1 / 20 > 0`. -/
theorem mv_voltage_saturated_threeBus_witness :
    let r : Fin 2 → ℝ := ![1 / 100, 1 / 100]; let x : Fin 2 → ℝ := ![1 / 100, 1 / 100]
    let sMax : Fin 2 → ℝ := ![10, 10]
    let vMin : Fin 3 → ℝ := fun _ ↦ mvVoltageMin; let vMax : Fin 3 → ℝ := fun _ ↦ mvVoltageMax
    let pExist : Fin 3 → ℝ := ![0, 1 / 2, 2]; let pCand : Fin 3 → ℝ := ![0, 0, 2]
    let d : Fin 3 → ℝ := ![0, 1 / 2, 191 / 400]; let cf : Fin 3 → ℝ := ![0, 1, 1]
    IsPassiveLoadRadialFeasible 1 r x sMax vMin vMax d ∧
      radialVoltage 1 r x (radialBranchFlow (fun j ↦ pExist j * cf j - d j)) 0 2 = mvVoltageMax ∧
      (∀ fl : ℝ, IsCaseARadialFeasible 1 r x sMax vMin vMax pExist pCand d cf fl 0) ∧
      (∀ fl > 0, ∀ scal > 0,
        ¬ IsCaseARadialFeasible 1 r x sMax vMin vMax pExist pCand d cf fl scal) ∧
      IsCaseBRadialFeasible 1 r x sMax vMin vMax pExist pCand d cf (7 / 10) (1 / 20) := by
  dsimp only
  have hsat : radialVoltage 1 ![1 / 100, 1 / 100] ![1 / 100, 1 / 100]
      (radialBranchFlow fun j ↦ (![0, 1 / 2, 2] : Fin 3 → ℝ) j * (![0, 1, 1] : Fin 3 → ℝ) j -
        (![0, 1 / 2, 191 / 400] : Fin 3 → ℝ) j) 0 2 = mvVoltageMax := by
    rw [radialBranchFlow_threeBus_apply, radialVoltage_threeBus_apply, mvVoltageMax_eq]; norm_num
  refine ⟨?_, hsat, fun fl ↦ ?_, fun fl hfl scal hscal ↦ ?_, ?_⟩
  · rw [isPassiveLoadRadialFeasible_iff]
    exact radialThreeBus_check (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num)
      (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num)
      (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)
  · rw [isCaseARadialFeasible_iff]; simp only [caseANetInjection_zero_scal]
    exact radialThreeBus_check (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num)
      (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num)
      (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)
  · exact not_isCaseARadialFeasible_pos_of_voltage_saturated
      (fun k ↦ by fin_cases k <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
      (fun j ↦ by fin_cases j <;> norm_num) hsat (k₀ := 1) (j₁ := 2) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) hfl hscal
  · rw [isCaseBRadialFeasible_iff]
    have hinj : (fun j : Fin 3 ↦ caseBNetInjection (7 / 10) ((![0, 1 / 2, 2] : Fin 3 → ℝ) j)
        ((![0, 0, 2] : Fin 3 → ℝ) j) (1 / 20) ((![0, 1 / 2, 191 / 400] : Fin 3 → ℝ) j)
        ((![0, 1, 1] : Fin 3 → ℝ) j)) = ![0, 0, 147 / 100] := by
      ext j; fin_cases j <;>
        simp [caseBNetInjection_apply, caseBPVGeneration_apply, dynamicGeneration_apply] <;>
        norm_num
    rw [hinj]
    exact radialThreeBus_check (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num)
      (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num)
      (by rw [mvVoltageMin_eq, mvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)

/-- **Three-bus radial LV thermal-bottleneck & AC-exact benchmark**: on `0 → 1 → 2` within
`[lvVoltageMin, lvVoltageMax] = [0.90^2, 1.10^2]` with branch `0` thermal limit `sMax 0 = 21 / 2`,
witnessing `> 30%` Case (a) expansion gain (`94 / 100` at `fl = 1` to `124 / 100` at `fl = 7 / 10`),
strict Case (b) > Case (a) gain at `126 / 100`, and an AC-exact `IsSOCPDistFlowFeasible` point with
`l > 0`. -/
theorem lv_thermal_bottleneck_threeBus_witness :
    let r : Fin 2 → ℝ := ![1 / 500, 1 / 500]; let x : Fin 2 → ℝ := ![1 / 500, 1 / 500]
    let sMax : Fin 2 → ℝ := ![21 / 2, 20]
    let vMin : Fin 3 → ℝ := fun _ ↦ lvVoltageMin; let vMax : Fin 3 → ℝ := fun _ ↦ lvVoltageMax
    let pExist : Fin 3 → ℝ := ![0, 2, 0]; let pCand : Fin 3 → ℝ := ![0, 0, 10]
    let d : Fin 3 → ℝ := ![0, 1 / 5, 7 / 10]; let cf : Fin 3 → ℝ := ![0, 1, 1]
    IsPassiveLoadRadialFeasible 1 r x sMax vMin vMax d ∧
      IsCaseARadialFeasible 1 r x sMax vMin vMax pExist pCand d cf 1 (94 / 100) ∧
      (∀ scal > 94 / 100, ¬ IsCaseARadialFeasible 1 r x sMax vMin vMax pExist pCand d cf 1 scal) ∧
      ((124 / 100 - 94 / 100 : ℝ) / (94 / 100) > 30 / 100 ∧
        IsCaseARadialFeasible 1 r x sMax vMin vMax pExist pCand d cf (7 / 10) (124 / 100)) ∧
      (¬ IsCaseARadialFeasible 1 r x sMax vMin vMax pExist pCand d cf (7 / 10) (126 / 100) ∧
        IsCaseBRadialFeasible 1 r x sMax vMin vMax pExist pCand d cf (7 / 10) (126 / 100)) ∧
      (let pInjAC : Fin 3 → ℝ := ![-10, 11 / 5, 10568 / 1301]
       let qInjAC : Fin 3 → ℝ := ![0, 1 / 5, 160 / 1301]
       let PAC : Fin 2 → ℝ := ![-10, -8]; let QAC : Fin 2 → ℝ := ![0, 0]
       let vAC : Fin 3 → ℝ := ![1, 1301 / 1250, 1745441 / 1626250]
       let lAC : Fin 2 → ℝ := ![100, 80000 / 1301]
       (∀ e : Fin 2, 0 < lAC e) ∧ IsBranchACExact (radialFrom 2) PAC QAC vAC lAC ∧
         IsSOCPDistFlowFeasible (radialFrom 2) (radialTo 2) 0 1 r x sMax vMin vMax
           pInjAC qInjAC PAC QAC vAC lAC) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨by norm_num, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [isPassiveLoadRadialFeasible_iff]
    exact radialThreeBus_check (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)
  · rw [isCaseARadialFeasible_iff]
    have hinj : (fun j : Fin 3 ↦ caseANetInjection 1 ((![0, 2, 0] : Fin 3 → ℝ) j)
        ((![0, 0, 10] : Fin 3 → ℝ) j) (94 / 100) ((![0, 1 / 5, 7 / 10] : Fin 3 → ℝ) j)
        ((![0, 1, 1] : Fin 3 → ℝ) j)) = ![0, 9 / 5, 87 / 10] := by
      ext j; fin_cases j <;>
        simp [caseANetInjection_apply, caseAPVGeneration_apply, dynamicGeneration_apply] <;>
        norm_num
    rw [hinj]
    exact radialThreeBus_check (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)
  · intro scal hscal hfeas
    rw [isCaseARadialFeasible_iff, radialThreeBus_feasible_iff] at hfeas
    have hth0 := (hfeas.2.2 0).2
    have hinj1 : caseANetInjection 1 ((![0, 2, 0] : Fin 3 → ℝ) 1) ((![0, 0, 10] : Fin 3 → ℝ) 1)
        scal ((![0, 1 / 5, 7 / 10] : Fin 3 → ℝ) 1) ((![0, 1, 1] : Fin 3 → ℝ) 1) = 9 / 5 := by
      simp [caseANetInjection_apply, caseAPVGeneration_apply, dynamicGeneration_apply]; norm_num
    have hinj2 : caseANetInjection 1 ((![0, 2, 0] : Fin 3 → ℝ) 2) ((![0, 0, 10] : Fin 3 → ℝ) 2)
        scal ((![0, 1 / 5, 7 / 10] : Fin 3 → ℝ) 2) ((![0, 1, 1] : Fin 3 → ℝ) 2) =
        10 * scal - 7 / 10 := by
      rw [caseANetInjection_apply, caseAPVGeneration_one (by norm_num) (by linarith) (by norm_num)]
      norm_num; ring
    simp only [Matrix.cons_val_zero, hinj1, hinj2] at hth0
    nlinarith
  · rw [isCaseARadialFeasible_iff]
    have hinj : (fun j : Fin 3 ↦ caseANetInjection (7 / 10) ((![0, 2, 0] : Fin 3 → ℝ) j)
        ((![0, 0, 10] : Fin 3 → ℝ) j) (124 / 100) ((![0, 1 / 5, 7 / 10] : Fin 3 → ℝ) j)
        ((![0, 1, 1] : Fin 3 → ℝ) j)) = ![0, 9 / 5, 217 / 25] := by
      ext j; fin_cases j <;>
        simp [caseANetInjection_apply, caseAPVGeneration_apply, dynamicGeneration_apply] <;>
        norm_num
    rw [hinj]
    exact radialThreeBus_check (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)
  · intro hfeas
    rw [isCaseARadialFeasible_iff] at hfeas
    have hinj : (fun j : Fin 3 ↦ caseANetInjection (7 / 10) ((![0, 2, 0] : Fin 3 → ℝ) j)
        ((![0, 0, 10] : Fin 3 → ℝ) j) (126 / 100) ((![0, 1 / 5, 7 / 10] : Fin 3 → ℝ) j)
        ((![0, 1, 1] : Fin 3 → ℝ) j)) = ![0, 9 / 5, 441 / 50] := by
      ext j; fin_cases j <;>
        simp [caseANetInjection_apply, caseAPVGeneration_apply, dynamicGeneration_apply] <;>
        norm_num
    rw [hinj, radialThreeBus_feasible_iff] at hfeas
    have hth0 := (hfeas.2.2 0).2; norm_num at hth0
  · rw [isCaseBRadialFeasible_iff]
    have hinj : (fun j : Fin 3 ↦ caseBNetInjection (7 / 10) ((![0, 2, 0] : Fin 3 → ℝ) j)
        ((![0, 0, 10] : Fin 3 → ℝ) j) (126 / 100) ((![0, 1 / 5, 7 / 10] : Fin 3 → ℝ) j)
        ((![0, 1, 1] : Fin 3 → ℝ) j)) = ![0, 7 / 5, 441 / 50] := by
      ext j; fin_cases j <;>
        simp [caseBNetInjection_apply, caseBPVGeneration_apply, dynamicGeneration_apply] <;>
        norm_num
    rw [hinj]
    exact radialThreeBus_check (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num)
      (by rw [lvVoltageMin_eq, lvVoltageMax_eq]; norm_num) (by norm_num) (by norm_num)
  · have hac : IsBranchACExact (radialFrom 2) ![-10, -8] ![0, 0]
        ![1, 1301 / 1250, 1745441 / 1626250] ![100, 80000 / 1301] := by
      rw [isBranchACExact_iff]
      exact ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun e ↦ by fin_cases e <;> simp [radialFrom_apply] <;> norm_num⟩
    refine ⟨fun e ↦ by fin_cases e <;> norm_num, hac, ?_⟩
    rw [isSOCPDistFlowFeasible_iff]
    refine ⟨rfl, ?_, ?_, ?_, hac.isBranchSOCPRelaxed, ?_, ?_⟩
    · intro i hi; fin_cases i
      · exact absurd rfl hi
      · simp [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply, Fin.sum_univ_two]
        norm_num
      · simp [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply, Fin.sum_univ_two]
        norm_num
    · intro i hi; fin_cases i
      · exact absurd rfl hi
      · simp [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply, Fin.sum_univ_two]
        norm_num
      · simp [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply, Fin.sum_univ_two]
        norm_num
    · rw [isDistFlowOhm_iff]; intro e; fin_cases e <;>
        simp [radialFrom_apply, radialTo_apply] <;> norm_num
    · rw [isVoltageBounded_iff]; intro i; fin_cases i <;>
        simp [lvVoltageMin_eq, lvVoltageMax_eq] <;> norm_num
    · rw [isBranchThermalBounded_iff]; intro e; fin_cases e <;> norm_num
end NetworkWitnesses
end Papers.arxiv_2503_20619
