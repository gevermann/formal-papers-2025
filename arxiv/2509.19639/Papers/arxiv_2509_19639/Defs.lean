module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reverse-Logistics EPQ and Environmental Rate Definitions (`arXiv:2509.19639v2`)

Core rate structures, decision-vector encodings, endogenous production and remanufacturing rates,
depot inventory areas, average inventory cost, feasible sets, and environmental impact parameter
structures for Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse
Logistics* (`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`, Sections 3,
4.1, and 5).

## Main declarations

- `Papers.arxiv_2509_19639.InventoryRates`,
  `Papers.arxiv_2509_19639.InventoryRates.PosAssumptions`.
- `Papers.arxiv_2509_19639.decisionVec`, `Papers.arxiv_2509_19639.setQuality`,
  `Papers.arxiv_2509_19639.IsIntegralDecision`,
  `Papers.arxiv_2509_19639.IsContinuousDecision`.
- `Papers.arxiv_2509_19639.InventoryRates.tp`,
  `Papers.arxiv_2509_19639.InventoryRates.tr`,
  `Papers.arxiv_2509_19639.InventoryRates.cycleLength`,
  `Papers.arxiv_2509_19639.InventoryRates.prodRateDenom`,
  `Papers.arxiv_2509_19639.InventoryRates.remanRateDenom`,
  `Papers.arxiv_2509_19639.InventoryRates.prodRate`,
  `Papers.arxiv_2509_19639.InventoryRates.remanRate`,
  `Papers.arxiv_2509_19639.InventoryRates.repairableNewRate`,
  `Papers.arxiv_2509_19639.InventoryRates.repairableRepRate`,
  `Papers.arxiv_2509_19639.InventoryRates.PosRateDenoms`,
  `Papers.arxiv_2509_19639.InventoryRates.remanStockLHS`,
  `Papers.arxiv_2509_19639.InventoryRates.supplyDepotArea`,
  `Papers.arxiv_2509_19639.InventoryRates.repairDepotArea`,
  `Papers.arxiv_2509_19639.InventoryRates.inventoryCost`,
  `Papers.arxiv_2509_19639.InventoryRates.feasibleSet`,
  `Papers.arxiv_2509_19639.InventoryRates.continuousFeasibleSet`.
- `Papers.arxiv_2509_19639.EnvironmentalRates`,
  `Papers.arxiv_2509_19639.EnvironmentalRates.PosGHG`,
  `Papers.arxiv_2509_19639.EnvironmentalRates.PosEnergy`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 3 (, lines 187–246): `InventoryRates`, `decisionVec`,
    `InventoryRates.tp`, `InventoryRates.tr`, `InventoryRates.cycleLength`,
    `InventoryRates.prodRateDenom`, `InventoryRates.remanRateDenom`,
    `InventoryRates.prodRate`, `InventoryRates.remanRate`,
    `InventoryRates.repairableNewRate`, `InventoryRates.repairableRepRate`,
    `InventoryRates.PosRateDenoms`.
  - Section 4.1 (, `\eqref{con1}`, `\eqref{eqcost1a}`, `\eqref{eqmathemodel1}`,
    lines 247–345): `InventoryRates.remanStockLHS`, `InventoryRates.supplyDepotArea`,
    `InventoryRates.repairDepotArea`, `InventoryRates.inventoryCost`,
    `InventoryRates.feasibleSet`, `InventoryRates.PosAssumptions`.
  - Section 5.1–5.2 (lines 578–668): `EnvironmentalRates`, `EnvironmentalRates.PosGHG`,
    `EnvironmentalRates.PosEnergy`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Inventory Rates and Decision Vectors -/

/-- Demand, return-proportion, setup-cost, and holding-cost rates for the reverse-logistics EPQ
inventory model. -/
@[ext]
structure InventoryRates where
  /-- Demand rate for newly produced items in the primary market (`D_p`). -/
  Dp : ℝ
  /-- Demand rate for remanufactured (repaired) items in the secondary market (`D_r`). -/
  Dr : ℝ
  /-- Collection proportion of returned new items (`0 < p ≤ 1`). -/
  p : ℝ
  /-- Repairable quality proportion of collected new-item returns (`0 < q ≤ 1`). -/
  q : ℝ
  /-- Collection proportion of returned repaired items (`0 < r ≤ 1`). -/
  r : ℝ
  /-- Setup cost per manufacturing cycle at the supply depot (`S_p`). -/
  Sp : ℝ
  /-- Setup cost per remanufacturing cycle at the repair depot (`S_r`). -/
  Sr : ℝ
  /-- Holding cost per unit per unit time at the supply depot (`h_p`). -/
  hp : ℝ
  /-- Holding cost per unit per unit time at the repair depot (`h_r`). -/
  hr : ℝ

/-- Pack `(Qp, Qr, m, n, s)` into a five-dimensional real decision vector on `Fin 5 → ℝ`, with
coordinates `0 ↦ Qp`, `1 ↦ Qr`, `2 ↦ m`, `3 ↦ n`, and `4 ↦ s`. -/
def decisionVec (Qp Qr m n : ℕ) (s : ℝ) : Fin 5 → ℝ :=
  ![(Qp : ℝ), (Qr : ℝ), (m : ℝ), (n : ℝ), s]

/-- Definitional equality for `decisionVec`. -/
theorem decisionVec_def (Qp Qr m n : ℕ) (s : ℝ) :
    decisionVec Qp Qr m n s = ![(Qp : ℝ), (Qr : ℝ), (m : ℝ), (n : ℝ), s] := by rfl

@[simp, grind =]
theorem decisionVec_zero (Qp Qr m n : ℕ) (s : ℝ) : decisionVec Qp Qr m n s 0 = Qp := by rfl

@[simp, grind =]
theorem decisionVec_one (Qp Qr m n : ℕ) (s : ℝ) : decisionVec Qp Qr m n s 1 = Qr := by rfl

@[simp, grind =]
theorem decisionVec_two (Qp Qr m n : ℕ) (s : ℝ) : decisionVec Qp Qr m n s 2 = m := by rfl

@[simp, grind =]
theorem decisionVec_three (Qp Qr m n : ℕ) (s : ℝ) : decisionVec Qp Qr m n s 3 = n := by rfl

@[simp, grind =]
theorem decisionVec_four (Qp Qr m n : ℕ) (s : ℝ) : decisionVec Qp Qr m n s 4 = s := by rfl

/-- Update the secondary-market quality recovery coordinate `x 4` of a decision vector `x` to `s`,
leaving lot sizes and cycle counts `(x 0, x 1, x 2, x 3)` unchanged. -/
def setQuality (x : Fin 5 → ℝ) (s : ℝ) : Fin 5 → ℝ :=
  ![x 0, x 1, x 2, x 3, s]

/-- Definitional equality for `setQuality`. -/
theorem setQuality_def (x : Fin 5 → ℝ) (s : ℝ) :
    setQuality x s = ![x 0, x 1, x 2, x 3, s] := by rfl

@[simp, grind =]
theorem setQuality_zero (x : Fin 5 → ℝ) (s : ℝ) : setQuality x s 0 = x 0 := by rfl

@[simp, grind =]
theorem setQuality_one (x : Fin 5 → ℝ) (s : ℝ) : setQuality x s 1 = x 1 := by rfl

@[simp, grind =]
theorem setQuality_two (x : Fin 5 → ℝ) (s : ℝ) : setQuality x s 2 = x 2 := by rfl

@[simp, grind =]
theorem setQuality_three (x : Fin 5 → ℝ) (s : ℝ) : setQuality x s 3 = x 3 := by rfl

@[simp, grind =]
theorem setQuality_four (x : Fin 5 → ℝ) (s : ℝ) : setQuality x s 4 = s := by rfl

/-- Updating `x 4` to its existing value leaves `x` unchanged. -/
theorem setQuality_eq_self (x : Fin 5 → ℝ) : setQuality x (x 4) = x := by
  ext i
  fin_cases i <;> rfl

/-- Updating the quality coordinate of `decisionVec Qp Qr m n s₀` produces `decisionVec`. -/
@[simp, grind =]
theorem setQuality_decisionVec (Qp Qr m n : ℕ) (s₀ s : ℝ) :
    setQuality (decisionVec Qp Qr m n s₀) s = decisionVec Qp Qr m n s := by
  ext i
  fin_cases i <;> rfl

/-- For fixed `x`, `s ↦ setQuality x s` is continuous on `ℝ`. -/
theorem continuous_setQuality (x : Fin 5 → ℝ) : Continuous (setQuality x) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous fun _ ↦ x 0; exact continuous_const
  · change Continuous fun _ ↦ x 1; exact continuous_const
  · change Continuous fun _ ↦ x 2; exact continuous_const
  · change Continuous fun _ ↦ x 3; exact continuous_const
  · change Continuous id; exact continuous_id

/-- Mixed-integer domain constraints: `(x 0, x 1, x 2, x 3)` represent integers `≥ 1` and
`x 4 ∈ [0, 1]`. -/
def IsIntegralDecision (x : Fin 5 → ℝ) : Prop :=
  (∃ Qp : ℕ, 1 ≤ Qp ∧ x 0 = Qp) ∧
    (∃ Qr : ℕ, 1 ≤ Qr ∧ x 1 = Qr) ∧
    (∃ m : ℕ, 1 ≤ m ∧ x 2 = m) ∧
    (∃ n : ℕ, 1 ≤ n ∧ x 3 = n) ∧
    0 ≤ x 4 ∧ x 4 ≤ 1

/-- Definitional equality for `IsIntegralDecision`. -/
theorem isIntegralDecision_def (x : Fin 5 → ℝ) :
    IsIntegralDecision x =
      ((∃ Qp : ℕ, 1 ≤ Qp ∧ x 0 = Qp) ∧
        (∃ Qr : ℕ, 1 ≤ Qr ∧ x 1 = Qr) ∧
        (∃ m : ℕ, 1 ≤ m ∧ x 2 = m) ∧
        (∃ n : ℕ, 1 ≤ n ∧ x 3 = n) ∧
        0 ≤ x 4 ∧ x 4 ≤ 1) := by rfl

@[simp, grind =]
theorem isIntegralDecision_iff {x : Fin 5 → ℝ} :
    IsIntegralDecision x ↔
      (∃ Qp : ℕ, 1 ≤ Qp ∧ x 0 = Qp) ∧
        (∃ Qr : ℕ, 1 ≤ Qr ∧ x 1 = Qr) ∧
        (∃ m : ℕ, 1 ≤ m ∧ x 2 = m) ∧
        (∃ n : ℕ, 1 ≤ n ∧ x 3 = n) ∧
        0 ≤ x 4 ∧ x 4 ≤ 1 := by rfl

/-- Continuous-relaxation domain constraints: `x 0, x 1, x 2, x 3 ≥ 1` and `x 4 ∈ [0, 1]`. -/
def IsContinuousDecision (x : Fin 5 → ℝ) : Prop :=
  1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3 ∧ 0 ≤ x 4 ∧ x 4 ≤ 1

/-- Definitional equality for `IsContinuousDecision`. -/
theorem isContinuousDecision_def (x : Fin 5 → ℝ) :
    IsContinuousDecision x =
      (1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3 ∧ 0 ≤ x 4 ∧ x 4 ≤ 1) := by rfl

@[simp, grind =]
theorem isContinuousDecision_iff {x : Fin 5 → ℝ} :
    IsContinuousDecision x ↔
      1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3 ∧ 0 ≤ x 4 ∧ x 4 ≤ 1 := by rfl

/-- Characterization of `IsIntegralDecision` on `decisionVec Qp Qr m n s`. -/
theorem isIntegralDecision_decisionVec_iff {Qp Qr m n : ℕ} {s : ℝ} :
    IsIntegralDecision (decisionVec Qp Qr m n s) ↔
      1 ≤ Qp ∧ 1 ≤ Qr ∧ 1 ≤ m ∧ 1 ≤ n ∧ 0 ≤ s ∧ s ≤ 1 := by
  simp only [isIntegralDecision_iff, decisionVec_zero, decisionVec_one, decisionVec_two,
    decisionVec_three, decisionVec_four]
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩, hs0, hs1⟩
    exact ⟨Nat.cast_inj.mp ha'.symm ▸ ha, Nat.cast_inj.mp hb'.symm ▸ hb,
      Nat.cast_inj.mp hc'.symm ▸ hc, Nat.cast_inj.mp hd'.symm ▸ hd, hs0, hs1⟩
  · rintro ⟨hQp, hQr, hm, hn, hs0, hs1⟩
    exact ⟨⟨Qp, hQp, rfl⟩, ⟨Qr, hQr, rfl⟩, ⟨m, hm, rfl⟩, ⟨n, hn, rfl⟩, hs0, hs1⟩

/-- Every mixed-integer decision vector satisfies the continuous-relaxation bounds. -/
theorem IsIntegralDecision.isContinuousDecision {x : Fin 5 → ℝ} (hx : IsIntegralDecision x) :
    IsContinuousDecision x := by
  rcases hx with ⟨⟨Qp, hQp, h0⟩, ⟨Qr, hQr, h1⟩, ⟨m, hm, h2⟩, ⟨n, hn, h3⟩, hs0, hs1⟩
  refine ⟨?_, ?_, ?_, ?_, hs0, hs1⟩
  · rw [h0]; exact_mod_cast hQp
  · rw [h1]; exact_mod_cast hQr
  · rw [h2]; exact_mod_cast hm
  · rw [h3]; exact_mod_cast hn

/-- Characterization of `IsIntegralDecision` after updating coordinate `4` via `setQuality`. -/
theorem isIntegralDecision_setQuality_iff {x : Fin 5 → ℝ} {s : ℝ} :
    IsIntegralDecision (setQuality x s) ↔
      (∃ Qp : ℕ, 1 ≤ Qp ∧ x 0 = Qp) ∧
        (∃ Qr : ℕ, 1 ≤ Qr ∧ x 1 = Qr) ∧
        (∃ m : ℕ, 1 ≤ m ∧ x 2 = m) ∧
        (∃ n : ℕ, 1 ≤ n ∧ x 3 = n) ∧
        0 ≤ s ∧ s ≤ 1 := by
  simp only [isIntegralDecision_iff, setQuality_zero, setQuality_one, setQuality_two,
    setQuality_three, setQuality_four]

/-- Updating `x 4` preserves `IsIntegralDecision` iff `s ∈ [0, 1]`. -/
theorem IsIntegralDecision.setQuality_iff {x : Fin 5 → ℝ} (hx : IsIntegralDecision x) {s : ℝ} :
    IsIntegralDecision (setQuality x s) ↔ 0 ≤ s ∧ s ≤ 1 := by
  rw [isIntegralDecision_setQuality_iff]
  rcases hx with ⟨h0, h1, h2, h3, _, _⟩
  exact ⟨fun ⟨_, _, _, _, hs⟩ ↦ hs, fun hs ↦ ⟨h0, h1, h2, h3, hs⟩⟩

/-- Characterization of `IsContinuousDecision` after updating coordinate `4` via `setQuality`. -/
theorem isContinuousDecision_setQuality_iff {x : Fin 5 → ℝ} {s : ℝ} :
    IsContinuousDecision (setQuality x s) ↔
      1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3 ∧ 0 ≤ s ∧ s ≤ 1 := by
  simp only [isContinuousDecision_iff, setQuality_zero, setQuality_one, setQuality_two,
    setQuality_three, setQuality_four]

/-- Updating `x 4` preserves `IsContinuousDecision` iff `s ∈ [0, 1]`. -/
theorem IsContinuousDecision.setQuality_iff {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) {s : ℝ} :
    IsContinuousDecision (setQuality x s) ↔ 0 ≤ s ∧ s ≤ 1 := by
  rw [isContinuousDecision_setQuality_iff]
  rcases hx with ⟨h0, h1, h2, h3, _, _⟩
  exact ⟨fun ⟨_, _, _, _, hs⟩ ↦ hs, fun hs ↦ ⟨h0, h1, h2, h3, hs⟩⟩

/-- Lower bound `1 ≤ x 0` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.one_le_qp {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 1 ≤ x 0 :=
  hx.1

/-- Lower bound `1 ≤ x 1` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.one_le_qr {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 1 ≤ x 1 :=
  hx.2.1

/-- Lower bound `1 ≤ x 2` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.one_le_m {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 1 ≤ x 2 :=
  hx.2.2.1

/-- Lower bound `1 ≤ x 3` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.one_le_n {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 1 ≤ x 3 :=
  hx.2.2.2.1

/-- Strict positivity `0 < x 0` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.qp_pos {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 0 < x 0 :=
  by linarith [hx.1]

/-- Strict positivity `0 < x 1` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.qr_pos {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 0 < x 1 :=
  by linarith [hx.2.1]

/-- Strict positivity `0 < x 2` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.m_pos {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 0 < x 2 :=
  by linarith [hx.2.2.1]

/-- Strict positivity `0 < x 3` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.n_pos {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 0 < x 3 :=
  by linarith [hx.2.2.2.1]

/-- Lower bound `0 ≤ x 4` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.s_nonneg {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : 0 ≤ x 4 :=
  hx.2.2.2.2.1

/-- Upper bound `x 4 ≤ 1` from `IsContinuousDecision`. -/
theorem IsContinuousDecision.s_le_one {x : Fin 5 → ℝ} (hx : IsContinuousDecision x) : x 4 ≤ 1 :=
  hx.2.2.2.2.2

namespace InventoryRates

/-! ### Standing Positivity Assumptions -/

/-- Standing positivity and unit-interval assumptions on `InventoryRates`: positive demands,
setup costs, and holding costs, together with `0 < p, q, r ≤ 1`. -/
def PosAssumptions (par : InventoryRates) : Prop :=
  0 < par.Dp ∧ 0 < par.Dr ∧ 0 < par.Sp ∧ 0 < par.Sr ∧ 0 < par.hp ∧ 0 < par.hr ∧
    0 < par.p ∧ par.p ≤ 1 ∧ 0 < par.q ∧ par.q ≤ 1 ∧ 0 < par.r ∧ par.r ≤ 1

/-- Definitional equality for `InventoryRates.PosAssumptions`. -/
theorem posAssumptions_def (par : InventoryRates) :
    par.PosAssumptions =
      (0 < par.Dp ∧ 0 < par.Dr ∧ 0 < par.Sp ∧ 0 < par.Sr ∧ 0 < par.hp ∧ 0 < par.hr ∧
        0 < par.p ∧ par.p ≤ 1 ∧ 0 < par.q ∧ par.q ≤ 1 ∧ 0 < par.r ∧ par.r ≤ 1) := by rfl

@[simp, grind =]
theorem posAssumptions_iff (par : InventoryRates) :
    par.PosAssumptions ↔
      0 < par.Dp ∧ 0 < par.Dr ∧ 0 < par.Sp ∧ 0 < par.Sr ∧ 0 < par.hp ∧ 0 < par.hr ∧
        0 < par.p ∧ par.p ≤ 1 ∧ 0 < par.q ∧ par.q ≤ 1 ∧ 0 < par.r ∧ par.r ≤ 1 := by rfl

/-- Strict positivity `0 < par.Dp` from `PosAssumptions`. -/
theorem PosAssumptions.Dp_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.Dp := h.1

/-- Strict positivity `0 < par.Dr` from `PosAssumptions`. -/
theorem PosAssumptions.Dr_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.Dr := h.2.1

/-- Strict positivity `0 < par.Sp` from `PosAssumptions`. -/
theorem PosAssumptions.Sp_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.Sp :=
  h.2.2.1

/-- Strict positivity `0 < par.Sr` from `PosAssumptions`. -/
theorem PosAssumptions.Sr_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.Sr :=
  h.2.2.2.1

/-- Strict positivity `0 < par.hp` from `PosAssumptions`. -/
theorem PosAssumptions.hp_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.hp :=
  h.2.2.2.2.1

/-- Strict positivity `0 < par.hr` from `PosAssumptions`. -/
theorem PosAssumptions.hr_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.hr :=
  h.2.2.2.2.2.1

/-- Strict positivity `0 < par.p` from `PosAssumptions`. -/
theorem PosAssumptions.p_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.p :=
  h.2.2.2.2.2.2.1

/-- Upper bound `par.p ≤ 1` from `PosAssumptions`. -/
theorem PosAssumptions.p_le_one {par : InventoryRates} (h : par.PosAssumptions) : par.p ≤ 1 :=
  h.2.2.2.2.2.2.2.1

/-- Strict positivity `0 < par.q` from `PosAssumptions`. -/
theorem PosAssumptions.q_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.q :=
  h.2.2.2.2.2.2.2.2.1

/-- Upper bound `par.q ≤ 1` from `PosAssumptions`. -/
theorem PosAssumptions.q_le_one {par : InventoryRates} (h : par.PosAssumptions) : par.q ≤ 1 :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Strict positivity `0 < par.r` from `PosAssumptions`. -/
theorem PosAssumptions.r_pos {par : InventoryRates} (h : par.PosAssumptions) : 0 < par.r :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Upper bound `par.r ≤ 1` from `PosAssumptions`. -/
theorem PosAssumptions.r_le_one {par : InventoryRates} (h : par.PosAssumptions) : par.r ≤ 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2

/-! ### Cycle Lengths, Endogenous Rates, Depot Areas, and Inventory Cost -/

/-- Length `T_p = n Q_p / D_p` of the new-item manufacturing period. -/
noncomputable def tp (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  x 3 * x 0 / par.Dp

/-- Definitional equality for `InventoryRates.tp`. -/
theorem tp_def (par : InventoryRates) : par.tp = fun x ↦ x 3 * x 0 / par.Dp := by rfl

@[simp, grind =]
theorem tp_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.tp x = x 3 * x 0 / par.Dp := by rfl

/-- Length `T_r = m Q_r / D_r` of the remanufacturing period. -/
noncomputable def tr (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  x 2 * x 1 / par.Dr

/-- Definitional equality for `InventoryRates.tr`. -/
theorem tr_def (par : InventoryRates) : par.tr = fun x ↦ x 2 * x 1 / par.Dr := by rfl

@[simp, grind =]
theorem tr_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.tr x = x 2 * x 1 / par.Dr := by rfl

/-- Total cycle length `T = T_p + T_r`. -/
noncomputable def cycleLength (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  par.tp x + par.tr x

/-- Definitional equality for `InventoryRates.cycleLength`. -/
theorem cycleLength_def (par : InventoryRates) :
    par.cycleLength = fun x ↦ par.tp x + par.tr x := by rfl

@[simp, grind =]
theorem cycleLength_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.cycleLength x = par.tp x + par.tr x := by rfl

/-- Dimensionless denominator `1 - 2 S_p D_p / (h_p (n Q_p)^2)` of the production rate `P`. -/
noncomputable def prodRateDenom (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  1 - 2 * par.Sp * par.Dp / (par.hp * (x 3 * x 0) ^ 2)

/-- Definitional equality for `InventoryRates.prodRateDenom`. -/
theorem prodRateDenom_def (par : InventoryRates) :
    par.prodRateDenom = fun x ↦ 1 - 2 * par.Sp * par.Dp / (par.hp * (x 3 * x 0) ^ 2) := by rfl

@[simp, grind =]
theorem prodRateDenom_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.prodRateDenom x = 1 - 2 * par.Sp * par.Dp / (par.hp * (x 3 * x 0) ^ 2) := by rfl

/-- Dimensionless denominator `1 - 2 S_r D_r / (h_r (m Q_r)^2)` of the remanufacturing rate `λ`. -/
noncomputable def remanRateDenom (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2)

/-- Definitional equality for `InventoryRates.remanRateDenom`. -/
theorem remanRateDenom_def (par : InventoryRates) :
    par.remanRateDenom = fun x ↦ 1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2) := by rfl

@[simp, grind =]
theorem remanRateDenom_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.remanRateDenom x = 1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2) := by rfl

/-- Endogenous manufacturing production rate `P(Q_p, n) = D_p / prodRateDenom x`. -/
noncomputable def prodRate (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  par.Dp / par.prodRateDenom x

/-- Definitional equality for `InventoryRates.prodRate`. -/
theorem prodRate_def (par : InventoryRates) :
    par.prodRate = fun x ↦ par.Dp / par.prodRateDenom x := by rfl

@[simp, grind =]
theorem prodRate_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.prodRate x = par.Dp / par.prodRateDenom x := by rfl

/-- Endogenous remanufacturing rate `λ(Q_r, m) = D_r / remanRateDenom x`. -/
noncomputable def remanRate (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  par.Dr / par.remanRateDenom x

/-- Definitional equality for `InventoryRates.remanRate`. -/
theorem remanRate_def (par : InventoryRates) :
    par.remanRate = fun x ↦ par.Dr / par.remanRateDenom x := by rfl

@[simp, grind =]
theorem remanRate_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.remanRate x = par.Dr / par.remanRateDenom x := by rfl

/-- Repairable return inflow rate `R_1 = q p D_p` from primary-market new items. -/
def repairableNewRate (par : InventoryRates) : ℝ :=
  par.q * par.p * par.Dp

/-- Definitional equality for `InventoryRates.repairableNewRate`. -/
theorem repairableNewRate_def (par : InventoryRates) :
    par.repairableNewRate = par.q * par.p * par.Dp := by rfl

@[simp, grind =]
theorem repairableNewRate_eq (par : InventoryRates) :
    par.repairableNewRate = par.q * par.p * par.Dp := by rfl

/-- Repairable return inflow rate `R_2 = s r D_r` from secondary-market repaired items. -/
def repairableRepRate (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  x 4 * par.r * par.Dr

/-- Definitional equality for `InventoryRates.repairableRepRate`. -/
theorem repairableRepRate_def (par : InventoryRates) :
    par.repairableRepRate = fun x ↦ x 4 * par.r * par.Dr := by rfl

@[simp, grind =]
theorem repairableRepRate_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.repairableRepRate x = x 4 * par.r * par.Dr := by rfl

/-- Strict positivity of both endogenous rate denominators, ensuring finite rates `P > D_p` and
`λ > D_r`. -/
def PosRateDenoms (par : InventoryRates) (x : Fin 5 → ℝ) : Prop :=
  0 < par.prodRateDenom x ∧ 0 < par.remanRateDenom x

/-- Definitional equality for `InventoryRates.PosRateDenoms`. -/
theorem posRateDenoms_def (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.PosRateDenoms x = (0 < par.prodRateDenom x ∧ 0 < par.remanRateDenom x) := by rfl

@[simp, grind =]
theorem posRateDenoms_iff (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.PosRateDenoms x ↔ 0 < par.prodRateDenom x ∧ 0 < par.remanRateDenom x := by rfl

/-- Production rate denominator positivity extracted from `PosRateDenoms`. -/
theorem PosRateDenoms.prodRateDenom_pos {par : InventoryRates} {x : Fin 5 → ℝ}
    (h : par.PosRateDenoms x) : 0 < par.prodRateDenom x := h.1

/-- Remanufacturing rate denominator positivity extracted from `PosRateDenoms`. -/
theorem PosRateDenoms.remanRateDenom_pos {par : InventoryRates} {x : Fin 5 → ℝ}
    (h : par.PosRateDenoms x) : 0 < par.remanRateDenom x := h.2

/-- Left-hand side `m Q_r (1 - s r) + (Q_r / λ)(λ - D_r) s r` of the remanufacturing stock
availability constraint `\eqref{con1}`. -/
noncomputable def remanStockLHS (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  x 2 * x 1 * (1 - x 4 * par.r) +
    (x 1 / par.remanRate x) * (par.remanRate x - par.Dr) * x 4 * par.r

/-- Definitional equality for `InventoryRates.remanStockLHS`. -/
theorem remanStockLHS_def (par : InventoryRates) :
    par.remanStockLHS = fun x ↦
      x 2 * x 1 * (1 - x 4 * par.r) +
        (x 1 / par.remanRate x) * (par.remanRate x - par.Dr) * x 4 * par.r := by rfl

@[simp, grind =]
theorem remanStockLHS_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.remanStockLHS x =
      x 2 * x 1 * (1 - x 4 * par.r) +
        (x 1 / par.remanRate x) * (par.remanRate x - par.Dr) * x 4 * par.r := by rfl

/-- Total time-integrated inventory area at the supply depot over one cycle `T`. -/
noncomputable def supplyDepotArea (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  par.tp x * x 0 * (par.prodRate x - par.Dp) / (2 * par.prodRate x) +
    par.tr x * x 1 * (par.remanRate x - par.Dr) / (2 * par.remanRate x)

/-- Definitional equality for `InventoryRates.supplyDepotArea`. -/
theorem supplyDepotArea_def (par : InventoryRates) :
    par.supplyDepotArea = fun x ↦
      par.tp x * x 0 * (par.prodRate x - par.Dp) / (2 * par.prodRate x) +
        par.tr x * x 1 * (par.remanRate x - par.Dr) / (2 * par.remanRate x) := by rfl

@[simp, grind =]
theorem supplyDepotArea_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.supplyDepotArea x =
      par.tp x * x 0 * (par.prodRate x - par.Dp) / (2 * par.prodRate x) +
        par.tr x * x 1 * (par.remanRate x - par.Dr) / (2 * par.remanRate x) := by rfl

/-- Total time-integrated inventory area at the repair depot over one cycle `T`. -/
noncomputable def repairDepotArea (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  par.repairableNewRate * (par.tp x) ^ 2 / 2 +
    x 2 * (x 1) ^ 2 * (par.remanRate x - par.repairableRepRate x) /
      (2 * (par.remanRate x) ^ 2) +
    x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 / 2 +
    (1 - 1 / x 2) * par.tr x *
      (par.tp x * par.repairableNewRate -
        (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) -
        (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2)

/-- Definitional equality for `InventoryRates.repairDepotArea`. -/
theorem repairDepotArea_def (par : InventoryRates) :
    par.repairDepotArea = fun x ↦
      par.repairableNewRate * (par.tp x) ^ 2 / 2 +
        x 2 * (x 1) ^ 2 * (par.remanRate x - par.repairableRepRate x) /
          (2 * (par.remanRate x) ^ 2) +
        x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 / 2 +
        (1 - 1 / x 2) * par.tr x *
          (par.tp x * par.repairableNewRate -
            (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) -
            (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2) := by rfl

@[simp, grind =]
theorem repairDepotArea_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.repairDepotArea x =
      par.repairableNewRate * (par.tp x) ^ 2 / 2 +
        x 2 * (x 1) ^ 2 * (par.remanRate x - par.repairableRepRate x) /
          (2 * (par.remanRate x) ^ 2) +
        x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 / 2 +
        (1 - 1 / x 2) * par.tr x *
          (par.tp x * par.repairableNewRate -
            (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) -
            (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2) := by rfl

/-- Average total inventory cost per unit time `C(Q_p, Q_r, m, n, s)` (`\eqref{eqcost1a}`). -/
noncomputable def inventoryCost (par : InventoryRates) (x : Fin 5 → ℝ) : ℝ :=
  (x 2 * par.Sr + x 3 * par.Sp + par.supplyDepotArea x * par.hp +
    par.repairDepotArea x * par.hr) / par.cycleLength x

/-- Definitional equality for `InventoryRates.inventoryCost`. -/
theorem inventoryCost_def (par : InventoryRates) :
    par.inventoryCost = fun x ↦
      (x 2 * par.Sr + x 3 * par.Sp + par.supplyDepotArea x * par.hp +
        par.repairDepotArea x * par.hr) / par.cycleLength x := by rfl

@[simp, grind =]
theorem inventoryCost_apply (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.inventoryCost x =
      (x 2 * par.Sr + x 3 * par.Sp + par.supplyDepotArea x * par.hp +
        par.repairDepotArea x * par.hr) / par.cycleLength x := by rfl

/-- Mixed-integer feasible set `X` of the reverse-logistics EPQ model (`\eqref{eqmathemodel1}`). -/
def feasibleSet (par : InventoryRates) : Set (Fin 5 → ℝ) :=
  {x | IsIntegralDecision x ∧ par.PosRateDenoms x ∧
    par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0}

/-- Definitional equality for `InventoryRates.feasibleSet`. -/
theorem feasibleSet_def (par : InventoryRates) :
    par.feasibleSet =
      {x | IsIntegralDecision x ∧ par.PosRateDenoms x ∧
        par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff (par : InventoryRates) {x : Fin 5 → ℝ} :
    x ∈ par.feasibleSet ↔
      IsIntegralDecision x ∧ par.PosRateDenoms x ∧
        par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0 := by rfl

/-- Continuous-relaxation feasible set `X_cont` of the reverse-logistics EPQ model. -/
def continuousFeasibleSet (par : InventoryRates) : Set (Fin 5 → ℝ) :=
  {x | IsContinuousDecision x ∧ par.PosRateDenoms x ∧
    par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0}

/-- Definitional equality for `InventoryRates.continuousFeasibleSet`. -/
theorem continuousFeasibleSet_def (par : InventoryRates) :
    par.continuousFeasibleSet =
      {x | IsContinuousDecision x ∧ par.PosRateDenoms x ∧
        par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0} := by rfl

@[simp, grind =]
theorem mem_continuousFeasibleSet_iff (par : InventoryRates) {x : Fin 5 → ℝ} :
    x ∈ par.continuousFeasibleSet ↔
      IsContinuousDecision x ∧ par.PosRateDenoms x ∧
        par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0 := by rfl

/-- Every mixed-integer feasible point lies in the continuous-relaxation feasible set. -/
theorem feasibleSet_subset_continuousFeasibleSet (par : InventoryRates) :
    par.feasibleSet ⊆ par.continuousFeasibleSet := by
  intro x hx
  rcases hx with ⟨hInt, hDen, hCon⟩
  exact ⟨hInt.isContinuousDecision, hDen, hCon⟩

end InventoryRates

/-! ### Environmental Emission and Energy Rates -/

/-- Environmental impact coefficients for GHG emissions and machine energy consumption. -/
@[ext]
structure EnvironmentalRates where
  /-- Quadratic GHG emission coefficient for manufacturing production rate (`a_p`). -/
  ap : ℝ
  /-- Quadratic GHG emission coefficient for remanufacturing rate (`a_r`). -/
  ar : ℝ
  /-- Linear GHG emission coefficient for manufacturing production rate (`b_p`). -/
  bp : ℝ
  /-- Linear GHG emission coefficient for remanufacturing rate (`b_r`). -/
  br : ℝ
  /-- Constant GHG emission offset for manufacturing (`c_p`). -/
  cp : ℝ
  /-- Constant GHG emission offset for remanufacturing (`c_r`). -/
  cr : ℝ
  /-- Fixed energy required per produced unit (`K_p`, kWh/unit). -/
  Kp : ℝ
  /-- Fixed energy required per remanufactured unit (`K_r`, kWh/unit). -/
  Kr : ℝ
  /-- Idle power of the production machine (`W_p`, kW). -/
  Wp : ℝ
  /-- Idle power of the remanufacturing machine (`W_r`, kW). -/
  Wr : ℝ
  /-- Truck capacity per trip (`t_c`, units/trip). -/
  tc : ℝ
  /-- Diesel fuel consumed per round trip (`g_t`, gallons/trip). -/
  gt : ℝ
  /-- GHG emissions per gallon of diesel fuel (`e_t`). -/
  et : ℝ
  /-- Unit cost associated with GHG emissions (`C_{GHG}`). -/
  cGHG : ℝ
  /-- Unit cost associated with energy consumption (`C_{ENG}`). -/
  cENG : ℝ

namespace EnvironmentalRates

/-- Standing sign and positivity assumptions on `EnvironmentalRates` for GHG emissions: positive
quadratic coefficients `a_p, a_r`, positive emission price `C_{GHG}`, positive truck capacity
`t_c`, and nonnegative transport fuel and fuel-emission coefficients `g_t, e_t`. -/
def PosGHG (env : EnvironmentalRates) : Prop :=
  0 < env.ap ∧ 0 < env.ar ∧ 0 < env.cGHG ∧ 0 < env.tc ∧ 0 ≤ env.gt ∧ 0 ≤ env.et

/-- Definitional equality for `EnvironmentalRates.PosGHG`. -/
theorem posGHG_def (env : EnvironmentalRates) :
    env.PosGHG =
      (0 < env.ap ∧ 0 < env.ar ∧ 0 < env.cGHG ∧ 0 < env.tc ∧ 0 ≤ env.gt ∧ 0 ≤ env.et) := by rfl

@[simp, grind =]
theorem posGHG_iff (env : EnvironmentalRates) :
    env.PosGHG ↔
      0 < env.ap ∧ 0 < env.ar ∧ 0 < env.cGHG ∧ 0 < env.tc ∧ 0 ≤ env.gt ∧ 0 ≤ env.et := by rfl

/-- Strict positivity `0 < env.ap` from `PosGHG`. -/
theorem PosGHG.ap_pos {env : EnvironmentalRates} (h : env.PosGHG) : 0 < env.ap := h.1

/-- Strict positivity `0 < env.ar` from `PosGHG`. -/
theorem PosGHG.ar_pos {env : EnvironmentalRates} (h : env.PosGHG) : 0 < env.ar := h.2.1

/-- Strict positivity `0 < env.cGHG` from `PosGHG`. -/
theorem PosGHG.cGHG_pos {env : EnvironmentalRates} (h : env.PosGHG) : 0 < env.cGHG := h.2.2.1

/-- Strict positivity `0 < env.tc` from `PosGHG`. -/
theorem PosGHG.tc_pos {env : EnvironmentalRates} (h : env.PosGHG) : 0 < env.tc := h.2.2.2.1

/-- Nonnegativity `0 ≤ env.gt` from `PosGHG`. -/
theorem PosGHG.gt_nonneg {env : EnvironmentalRates} (h : env.PosGHG) : 0 ≤ env.gt := h.2.2.2.2.1

/-- Nonnegativity `0 ≤ env.et` from `PosGHG`. -/
theorem PosGHG.et_nonneg {env : EnvironmentalRates} (h : env.PosGHG) : 0 ≤ env.et := h.2.2.2.2.2

/-- Standing sign and positivity assumptions on `EnvironmentalRates` for energy consumption:
nonnegative fixed and idle energy parameters, strictly positive sums `K_p + W_p` and `K_r + W_r`,
and strictly positive energy price `C_{ENG}`. -/
def PosEnergy (env : EnvironmentalRates) : Prop :=
  0 ≤ env.Kp ∧ 0 ≤ env.Kr ∧ 0 ≤ env.Wp ∧ 0 ≤ env.Wr ∧
    0 < env.Kp + env.Wp ∧ 0 < env.Kr + env.Wr ∧ 0 < env.cENG

/-- Definitional equality for `EnvironmentalRates.PosEnergy`. -/
theorem posEnergy_def (env : EnvironmentalRates) :
    env.PosEnergy =
      (0 ≤ env.Kp ∧ 0 ≤ env.Kr ∧ 0 ≤ env.Wp ∧ 0 ≤ env.Wr ∧
        0 < env.Kp + env.Wp ∧ 0 < env.Kr + env.Wr ∧ 0 < env.cENG) := by rfl

@[simp, grind =]
theorem posEnergy_iff (env : EnvironmentalRates) :
    env.PosEnergy ↔
      0 ≤ env.Kp ∧ 0 ≤ env.Kr ∧ 0 ≤ env.Wp ∧ 0 ≤ env.Wr ∧
        0 < env.Kp + env.Wp ∧ 0 < env.Kr + env.Wr ∧ 0 < env.cENG := by rfl

/-- Nonnegativity `0 ≤ env.Kp` from `PosEnergy`. -/
theorem PosEnergy.Kp_nonneg {env : EnvironmentalRates} (h : env.PosEnergy) : 0 ≤ env.Kp := h.1

/-- Nonnegativity `0 ≤ env.Kr` from `PosEnergy`. -/
theorem PosEnergy.Kr_nonneg {env : EnvironmentalRates} (h : env.PosEnergy) : 0 ≤ env.Kr := h.2.1

/-- Nonnegativity `0 ≤ env.Wp` from `PosEnergy`. -/
theorem PosEnergy.Wp_nonneg {env : EnvironmentalRates} (h : env.PosEnergy) : 0 ≤ env.Wp := h.2.2.1

/-- Nonnegativity `0 ≤ env.Wr` from `PosEnergy`. -/
theorem PosEnergy.Wr_nonneg {env : EnvironmentalRates} (h : env.PosEnergy) : 0 ≤ env.Wr :=
  h.2.2.2.1

/-- Strict positivity `0 < env.Kp + env.Wp` from `PosEnergy`. -/
theorem PosEnergy.Kp_add_Wp_pos {env : EnvironmentalRates} (h : env.PosEnergy) :
    0 < env.Kp + env.Wp := h.2.2.2.2.1

/-- Strict positivity `0 < env.Kr + env.Wr` from `PosEnergy`. -/
theorem PosEnergy.Kr_add_Wr_pos {env : EnvironmentalRates} (h : env.PosEnergy) :
    0 < env.Kr + env.Wr := h.2.2.2.2.2.1

/-- Strict positivity `0 < env.cENG` from `PosEnergy`. -/
theorem PosEnergy.cENG_pos {env : EnvironmentalRates} (h : env.PosEnergy) : 0 < env.cENG :=
  h.2.2.2.2.2.2

end EnvironmentalRates

end Papers.arxiv_2509_19639
