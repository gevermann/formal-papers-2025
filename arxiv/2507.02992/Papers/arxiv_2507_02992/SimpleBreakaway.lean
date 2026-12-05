module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02992.GoverningEquations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Power Simple Breakaway Kinematics, Energy Inversion, and Finish-Time Advantage

This module formalizes under standard Lean axioms the constant-power simple breakaway kinematics
(§3) and the derivative kink analysis (Appendix B) of J. Chico-Vázquez and I. M. Griffiths,
*A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
risk* (`arXiv:2507.02992v1`):

1. **Simple piecewise-constant breakaway power and energy**: `simplePowerProfile`, its exact
   `dimlessEnergy` integral `E* = P_l t_a + P_a (t_f - t_a)`, solo velocity
   `v_a = (P_a / C_{d,1})^{1/3}`, exact satisfaction of `IsDimlessRiderTrajectory` at `ε = 0`,
   and escape condition `v_a > 1 ↔ C_{d,1} < P_a`.
2. **Earliest attack position and required power inversion**: `earliestAttackPos`, minimum viable
   attack position `minAttackPos` with `x_a^{min} < 1 ↔ C_{d,i} < E*`, `requiredAttackPower`,
   round-trip inversion identities, energy conservation, and threshold characterization.
3. **Finish-time advantage and derivative kink**: `deltaTByPower` (including threshold vanishing and
   large-power decay `Δt(P_a) → 0`), `deltaTByPos`, equivalence with `unitTimeAhead`, sign
   characterization on `[0, 1)`, clamped `effectiveDeltaT`, substitution variable `etaOfPos`, exact
   derivative `hasDerivAt_deltaTByPos`, evaluation at `x_a^{min}`
   (`(1 / 2) (1 - C_{d,i} / C_{d,1})`), and continuity plus one-sided derivative kink at
   `x_a^{min}`.

## Main declarations

* `Papers.arxiv_2507_02992.simplePowerProfile`, `Papers.arxiv_2507_02992.attackVelocity`,
  `Papers.arxiv_2507_02992.earliestAttackPos`, `Papers.arxiv_2507_02992.minAttackPos`,
  `Papers.arxiv_2507_02992.requiredAttackPower` — simple-breakaway kinematics and thresholds.
* `Papers.arxiv_2507_02992.deltaTByPower`, `Papers.arxiv_2507_02992.deltaTByPos`,
  `Papers.arxiv_2507_02992.effectiveDeltaT`, `Papers.arxiv_2507_02992.etaOfPos` —
  finish-time advantage, derivative kink, and `η`-substitution.

## Source correspondence

* `cycling_project.tex`, §3 (lines 331–388): `simplePowerProfile` and
  `dimlessEnergy_simplePowerProfile` (eq. (18)), `attackVelocity` and
  `one_lt_attackVelocity_iff` (line 347), `earliestAttackPos` (eq. (19)), `minAttackPos`,
  `minAttackPos_lt_one_iff`, and `minAttackPos_eq_zero_iff` (eq. (20), line 357),
  `requiredAttackPower` (eq. (21)), `deltaTByPower` and `tendsto_deltaTByPower_atTop` (eq. (22),
  line 385), `deltaTByPos` and `deltaTByPos_eq_unitTimeAhead_and_deltaTByPower` (eq. (23)), and
  `effectiveDeltaT_continuity_and_kink` (line 385).
* `cycling_project.tex`, Appendix B (lines 805–816): `etaOfPos`, `hasDerivAt_deltaTByPos`,
  `etaOfPos_minAttackPos` (eq. (46)), and `hasDerivAt_deltaTByPos_minAttackPos` (eq. (45)).
-/

public section

namespace Papers.arxiv_2507_02992

/-! ### Constant-Power Simple Breakaway Kinematics -/

/-- Piecewise constant dimensionless power profile: `pLurk` for `t ≤ t_a`, `pAttack` after. -/
noncomputable def simplePowerProfile (pLurk pAttack t_a t : ℝ) : ℝ :=
  if t ≤ t_a then pLurk else pAttack

/-- Definitional unfolding of `simplePowerProfile`. -/
theorem simplePowerProfile_def (pLurk pAttack t_a t : ℝ) :
    simplePowerProfile pLurk pAttack t_a t = if t ≤ t_a then pLurk else pAttack := by rfl

/-- Before or at attack time `t ≤ t_a`, `simplePowerProfile` equals `pLurk`. -/
theorem simplePowerProfile_of_le (pLurk pAttack : ℝ) {t_a t : ℝ} (ht : t ≤ t_a) :
    simplePowerProfile pLurk pAttack t_a t = pLurk := by rw [simplePowerProfile]; split_ifs; rfl

/-- Strictly after attack time `t_a < t`, `simplePowerProfile` equals `pAttack`. -/
theorem simplePowerProfile_of_gt (pLurk pAttack : ℝ) {t_a t : ℝ} (ht : t_a < t) :
    simplePowerProfile pLurk pAttack t_a t = pAttack := by
  rw [simplePowerProfile]; split_ifs <;> [linarith; rfl]

/-- Total dimensionless energy `E* = P_l t_a + P_a (t_f - t_a)` for `simplePowerProfile`. -/
theorem dimlessEnergy_simplePowerProfile (pLurk pAttack : ℝ) {t_a t_f : ℝ}
    (hta0 : 0 ≤ t_a) (htaf : t_a ≤ t_f) :
    dimlessEnergy (simplePowerProfile pLurk pAttack t_a) t_f =
      pLurk * t_a + pAttack * (t_f - t_a) := by
  let P := simplePowerProfile pLurk pAttack t_a
  have h1 : Set.EqOn (fun _ ↦ pLurk) P (Set.uIoo 0 t_a) := by
    rw [Set.uIoo_of_le hta0]; exact fun _ ht ↦ (simplePowerProfile_of_le _ _ ht.2.le).symm
  have h2 : Set.EqOn (fun _ ↦ pAttack) P (Set.uIoo t_a t_f) := by
    rw [Set.uIoo_of_le htaf]; exact fun _ ht ↦ (simplePowerProfile_of_gt _ _ ht.1).symm
  rw [dimlessEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const.congr_uIoo h1) (intervalIntegrable_const.congr_uIoo h2),
    intervalIntegral.integral_congr_Ioo_of_le hta0 (by simpa [Set.uIoo_of_le hta0] using h1.symm),
    intervalIntegral.integral_congr_Ioo_of_le htaf (by simpa [Set.uIoo_of_le htaf] using h2.symm)]
  simp [mul_comm]

/-- Quasi-steady solo breakaway velocity `v_a = (P_a / C_{d,1})^{1/3}`. -/
noncomputable def attackVelocity (cSolo pAttack : ℝ) : ℝ := (pAttack / cSolo) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `attackVelocity`. -/
theorem attackVelocity_def (cSolo pAttack : ℝ) :
    attackVelocity cSolo pAttack = (pAttack / cSolo) ^ ((1 : ℝ) / 3) := by rfl

/-- Strict positivity of `attackVelocity` for `0 < cSolo` and `0 < pAttack`. -/
theorem attackVelocity_pos {cSolo pAttack : ℝ} (hc : 0 < cSolo) (hp : 0 < pAttack) :
    0 < attackVelocity cSolo pAttack := by rw [attackVelocity]; positivity

/-- Cube identity `(attackVelocity cSolo pAttack) ^ 3 = pAttack / cSolo`. -/
theorem attackVelocity_cubed {cSolo pAttack : ℝ} (hc : 0 ≤ cSolo) (hp : 0 ≤ pAttack) :
    attackVelocity cSolo pAttack ^ 3 = pAttack / cSolo := by
  rw [attackVelocity, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hp hc)]; norm_num

/-- Quasi-steady solo balance `P_a v⁻¹ - C_{d,1} v^2 = 0 ↔ v = attackVelocity cSolo pAttack`. -/
theorem quasiSteady_attack_vel_iff {cSolo pAttack v : ℝ}
    (hc : 0 < cSolo) (hp : 0 < pAttack) (hv : 0 < v) :
    pAttack * v⁻¹ - cSolo * v ^ 2 = 0 ↔ v = attackVelocity cSolo pAttack := by
  have hva := attackVelocity_pos hc hp
  constructor
  · intro h
    exact (pow_left_inj₀ hv.le hva.le (by norm_num : 3 ≠ 0)).mp (by
      rw [attackVelocity_cubed hc.le hp.le]; field_simp [hv.ne', hc.ne'] at h ⊢; linarith)
  · rintro rfl
    have hcub := attackVelocity_cubed hc.le hp.le
    field_simp [hva.ne']
    rw [hcub, div_mul_cancel₀ _ hc.ne', sub_self, mul_zero]

/-- Constant-velocity solo trajectory solving `IsDimlessRiderTrajectory 0` on `(x_a, ∞)`. -/
theorem isDimlessRiderTrajectory_simpleAttack {cSolo pAttack : ℝ}
    (hc : 0 < cSolo) (hp : 0 < pAttack) (m x_a : ℝ) :
    IsDimlessRiderTrajectory 0 m cSolo (fun _ ↦ pAttack)
      (fun t ↦ x_a + attackVelocity cSolo pAttack * (t - x_a))
      (fun _ ↦ attackVelocity cSolo pAttack) (Set.Ioi x_a) := by
  rw [isDimlessRiderTrajectory_iff]; intro t _
  have hva := attackVelocity_pos hc hp
  refine ⟨hva, by simpa [mul_one] using (((hasDerivAt_id' t).sub_const x_a).const_mul
      (attackVelocity cSolo pAttack)).const_add x_a, 0, hasDerivAt_const t _, ?_⟩
  rw [zero_mul, zero_mul]; exact ((quasiSteady_attack_vel_iff hc hp hva).mpr rfl).symm

/-- Solo speed exceeds unit peloton speed (`1 < v_a`) iff `C_{d,1} < P_a`. -/
theorem one_lt_attackVelocity_iff {cSolo pAttack : ℝ} (hc : 0 < cSolo) (hp : 0 < pAttack) :
    1 < attackVelocity cSolo pAttack ↔ cSolo < pAttack := by
  have h1 : (1 : ℝ) < attackVelocity cSolo pAttack ↔
      (1 : ℝ) ^ 3 < attackVelocity cSolo pAttack ^ 3 :=
    (pow_lt_pow_iff_left₀ zero_le_one (attackVelocity_pos hc hp).le (by norm_num : 3 ≠ 0)).symm
  rw [h1, one_pow, attackVelocity_cubed hc.le hp.le, one_lt_div hc]

/-- Earliest attack position `x_a = max((C_{d,1}^{1/3} P_a^{2/3} - E*) / (C_{d,1}^{1/3} P_a^{2/3}
- C_{d,i}), 0)`. -/
noncomputable def earliestAttackPos (cSolo cLurk eBudget pAttack : ℝ) : ℝ :=
  max ((cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3) - eBudget) /
    (cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3) - cLurk)) 0

/-- Definitional unfolding of `earliestAttackPos`. -/
theorem earliestAttackPos_def (cSolo cLurk eBudget pAttack : ℝ) :
    earliestAttackPos cSolo cLurk eBudget pAttack =
      max ((cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3) - eBudget) /
        (cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3) - cLurk)) 0 := by rfl

/-- Minimum viable attack position `x_a^{min} = max((C_{d,1} - E*) / (C_{d,1} - C_{d,i}), 0)`. -/
noncomputable def minAttackPos (cSolo cLurk eBudget : ℝ) : ℝ :=
  max ((cSolo - eBudget) / (cSolo - cLurk)) 0

/-- Definitional unfolding of `minAttackPos`. -/
theorem minAttackPos_def (cSolo cLurk eBudget : ℝ) :
    minAttackPos cSolo cLurk eBudget = max ((cSolo - eBudget) / (cSolo - cLurk)) 0 := by rfl

/-- Nonnegativity of `minAttackPos`. -/
theorem minAttackPos_nonneg (cSolo cLurk eBudget : ℝ) :
    0 ≤ minAttackPos cSolo cLurk eBudget := by rw [minAttackPos]; exact le_max_right _ _

/-- `earliestAttackPos` at `P_a = C_{d,1}` equals `minAttackPos`. -/
theorem earliestAttackPos_self {cSolo : ℝ} (hc : 0 < cSolo) (cLurk eBudget : ℝ) :
    earliestAttackPos cSolo cLurk eBudget cSolo = minAttackPos cSolo cLurk eBudget := by
  rw [earliestAttackPos, minAttackPos, show cSolo ^ ((1 : ℝ) / 3) * cSolo ^ ((2 : ℝ) / 3) = cSolo by
    rw [← Real.rpow_add hc]; norm_num]

/-- `minAttackPos < 1` if and only if `C_{d,i} < E*`. -/
theorem minAttackPos_lt_one_iff {cSolo cLurk : ℝ} (hc : cLurk < cSolo) (eBudget : ℝ) :
    minAttackPos cSolo cLurk eBudget < 1 ↔ cLurk < eBudget := by
  have hdiff : 0 < cSolo - cLurk := sub_pos.mpr hc
  rw [minAttackPos, max_lt_iff]
  exact ⟨fun ⟨h1, _⟩ ↦ by rw [div_lt_one hdiff] at h1; linarith,
    fun he ↦ ⟨(div_lt_one hdiff).mpr (by linarith), zero_lt_one⟩⟩

/-- `minAttackPos = 0` if and only if `C_{d,1} ≤ E*`. -/
theorem minAttackPos_eq_zero_iff {cSolo cLurk : ℝ} (hc : cLurk < cSolo) (eBudget : ℝ) :
    minAttackPos cSolo cLurk eBudget = 0 ↔ cSolo ≤ eBudget := by
  have hdiff : 0 < cSolo - cLurk := sub_pos.mpr hc
  rw [minAttackPos, max_eq_right_iff, div_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
    fun he ↦ Or.inr ⟨by linarith, hdiff.le⟩⟩

/-- `minAttackPos ∈ (0, 1)` if and only if `E* ∈ (C_{d,i}, C_{d,1})`. -/
theorem minAttackPos_mem_Ioo_iff {cSolo cLurk : ℝ} (hc : cLurk < cSolo) (eBudget : ℝ) :
    minAttackPos cSolo cLurk eBudget ∈ Set.Ioo 0 1 ↔ eBudget ∈ Set.Ioo cLurk cSolo := by
  have hdiff : 0 < cSolo - cLurk := sub_pos.mpr hc
  rw [Set.mem_Ioo, Set.mem_Ioo, minAttackPos_lt_one_iff hc]
  refine ⟨fun ⟨h0, he1⟩ ↦ ?_, fun ⟨he1, he2⟩ ↦
    ⟨by rw [minAttackPos]; exact lt_max_of_lt_left (div_pos (sub_pos.mpr he2) hdiff), he1⟩⟩
  rw [minAttackPos, lt_max_iff] at h0; rcases h0 with hpos | hneg
  · rw [lt_div_iff₀ hdiff, zero_mul] at hpos; exact ⟨he1, by linarith⟩
  · linarith

/-- When `C_{d,i} < C_{d,1}` and `C_{d,i} < E*`, `minAttackPos ∈ [0, 1)`. -/
theorem minAttackPos_mem_Ico {cSolo cLurk eBudget : ℝ} (hc : cLurk < cSolo) (he : cLurk < eBudget) :
    minAttackPos cSolo cLurk eBudget ∈ Set.Ico 0 1 :=
  ⟨minAttackPos_nonneg cSolo cLurk eBudget, (minAttackPos_lt_one_iff hc eBudget).mpr he⟩

/-- When `C_{d,i} < C_{d,1}` and `E* ≤ C_{d,1}`, `minAttackPos` equals `(C_{d,1} - E*) /
(C_{d,1} - C_{d,i})`. -/
theorem minAttackPos_eq_of_le {cSolo cLurk eBudget : ℝ} (hc : cLurk < cSolo)
    (he : eBudget ≤ cSolo) :
    minAttackPos cSolo cLurk eBudget = (cSolo - eBudget) / (cSolo - cLurk) := by
  rw [minAttackPos, max_eq_left (div_nonneg (sub_nonneg.mpr he) (sub_pos.mpr hc).le)]

/-! ### Required Attack Power, Finish-Time Advantage, and Derivative Kink -/

/-- Required attack power `P_a = ((E* - C_{d,i} x_a) / (C_{d,1}^{1/3} (1 - x_a)))^{3/2}`. -/
noncomputable def requiredAttackPower (cSolo cLurk eBudget x_a : ℝ) : ℝ :=
  ((eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a))) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `requiredAttackPower`. -/
theorem requiredAttackPower_def (cSolo cLurk eBudget x_a : ℝ) :
    requiredAttackPower cSolo cLurk eBudget x_a =
      ((eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a))) ^ ((3 : ℝ) / 2) := by rfl

/-- Strict positivity of `requiredAttackPower`. -/
theorem requiredAttackPower_pos {cSolo cLurk eBudget x_a : ℝ} (hc : 0 < cSolo)
    (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    0 < requiredAttackPower cSolo cLurk eBudget x_a := by
  rw [requiredAttackPower]; exact Real.rpow_pos_of_pos
    (div_pos (sub_pos.mpr hE) (mul_pos (Real.rpow_pos_of_pos hc _) (sub_pos.mpr hx))) _

private lemma cSolo_pow_requiredAttackPower {cSolo cLurk eBudget x_a : ℝ}
    (hc : 0 < cSolo) (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    cSolo ^ ((1 : ℝ) / 3) * (requiredAttackPower cSolo cLurk eBudget x_a) ^ ((2 : ℝ) / 3) =
      (eBudget - cLurk * x_a) / (1 - x_a) := by
  have hc13 : 0 < cSolo ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  rw [requiredAttackPower, ← Real.rpow_mul (div_pos (sub_pos.mpr hE)
    (mul_pos hc13 (sub_pos.mpr hx))).le]; norm_num
  field_simp [hc13.ne', (sub_pos.mpr hx).ne']

/-- Evaluating `earliestAttackPos` at `requiredAttackPower` recovers `x_a ∈ [0, 1)`. -/
theorem earliestAttackPos_requiredAttackPower {cSolo cLurk eBudget x_a : ℝ}
    (hc : 0 < cSolo) (hx0 : 0 ≤ x_a) (hx1 : x_a < 1) (hE : cLurk * x_a < eBudget)
    (hne : eBudget ≠ cLurk) :
    earliestAttackPos cSolo cLurk eBudget (requiredAttackPower cSolo cLurk eBudget x_a) = x_a := by
  have h1x : 1 - x_a ≠ 0 := (sub_pos.mpr hx1).ne'
  rw [earliestAttackPos, cSolo_pow_requiredAttackPower hc hE hx1,
    show (eBudget - cLurk * x_a) / (1 - x_a) - eBudget =
      x_a * (eBudget - cLurk) / (1 - x_a) by field_simp [h1x]; ring,
    show (eBudget - cLurk * x_a) / (1 - x_a) - cLurk =
      (eBudget - cLurk) / (1 - x_a) by field_simp [h1x]; ring,
    div_div_div_cancel_right₀ h1x, mul_div_cancel_right₀ x_a (sub_ne_zero.mpr hne), max_eq_left hx0]

/-- In the non-clamped regime `cLurk < eBudget ≤ C_{d,1}^{1/3} P_a^{2/3}`, `requiredAttackPower`
recovers `P_a` from `earliestAttackPos`. -/
theorem requiredAttackPower_earliestAttackPos {cSolo cLurk eBudget pAttack : ℝ}
    (hc : 0 < cSolo) (hp : 0 ≤ pAttack) (hEc : cLurk < eBudget)
    (hEA : eBudget ≤ cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3)) :
    requiredAttackPower cSolo cLurk eBudget (earliestAttackPos cSolo cLurk eBudget pAttack) =
      pAttack := by
  set A := cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3)
  have hAc : 0 < A - cLurk := by linarith
  have hc13 : 0 < cSolo ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  rw [requiredAttackPower, earliestAttackPos, max_eq_left (div_nonneg (sub_nonneg.mpr hEA) hAc.le),
    show 1 - (A - eBudget) / (A - cLurk) = (eBudget - cLurk) / (A - cLurk) by
      field_simp [hAc.ne']; ring,
    show eBudget - cLurk * ((A - eBudget) / (A - cLurk)) = A * (eBudget - cLurk) / (A - cLurk) by
      field_simp [hAc.ne']; ring,
    show A * (eBudget - cLurk) / (A - cLurk) /
      (cSolo ^ ((1 : ℝ) / 3) * ((eBudget - cLurk) / (A - cLurk))) = A / cSolo ^ ((1 : ℝ) / 3) by
      field_simp [hAc.ne', (sub_pos.mpr hEc).ne', hc13.ne'],
    mul_div_cancel_left₀ _ hc13.ne', ← Real.rpow_mul hp]; norm_num

/-- Energy conservation at `P_a = requiredAttackPower`: lurking plus attack energy equals `E*`. -/
theorem energy_conservation_requiredAttackPower {cSolo cLurk eBudget x_a : ℝ}
    (hc : 0 < cSolo) (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    cLurk * x_a + requiredAttackPower cSolo cLurk eBudget x_a *
        ((1 - x_a) / attackVelocity cSolo (requiredAttackPower cSolo cLurk eBudget x_a)) =
      eBudget := by
  let P_a := requiredAttackPower cSolo cLurk eBudget x_a
  have hP : 0 < P_a := requiredAttackPower_pos hc hE hx
  have hfrac : P_a * ((1 - x_a) / attackVelocity cSolo P_a) =
      cSolo ^ ((1 : ℝ) / 3) * P_a ^ ((2 : ℝ) / 3) * (1 - x_a) := by
    change P_a * ((1 - x_a) / (P_a / cSolo) ^ ((1 : ℝ) / 3)) = _
    rw [Real.div_rpow hP.le hc.le, ← show P_a / P_a ^ ((1 : ℝ) / 3) = P_a ^ ((2 : ℝ) / 3) from
      div_eq_of_eq_mul (Real.rpow_pos_of_pos hP _).ne'
        (by rw [← Real.rpow_add hP]; norm_num)]
    field_simp [(Real.rpow_pos_of_pos hc _).ne', (Real.rpow_pos_of_pos hP _).ne']
  change cLurk * x_a + P_a * ((1 - x_a) / attackVelocity cSolo P_a) = eBudget
  rw [hfrac]; dsimp only [P_a]
  rw [cSolo_pow_requiredAttackPower hc hE hx, div_mul_cancel₀ _ (sub_pos.mpr hx).ne']; ring

/-- `C_{d,1} < requiredAttackPower cSolo cLurk eBudget x_a` iff `(C_{d,1} - E*) / (C_{d,1} -
C_{d,i}) < x_a`. -/
theorem cSolo_lt_requiredAttackPower_iff {cSolo cLurk eBudget x_a : ℝ}
    (hc0 : 0 < cSolo) (hc : cLurk < cSolo) (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    cSolo < requiredAttackPower cSolo cLurk eBudget x_a ↔
      (cSolo - eBudget) / (cSolo - cLurk) < x_a := by
  have h1x : 0 < 1 - x_a := sub_pos.mpr hx
  have hc13 : 0 < cSolo ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hbase : 0 < (eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a)) :=
    div_pos (sub_pos.mpr hE) (mul_pos hc13 h1x)
  have hpow : cSolo < requiredAttackPower cSolo cLurk eBudget x_a ↔
      cSolo ^ ((2 : ℝ) / 3) < (eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a)) := by
    rw [requiredAttackPower]; conv_lhs => arg 1; rw [show cSolo =
      (cSolo ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) by rw [← Real.rpow_mul hc0.le]; norm_num]
    exact Real.rpow_lt_rpow_iff (Real.rpow_nonneg hc0.le ((2 : ℝ) / 3)) hbase.le
      (by norm_num : (0 : ℝ) < 3 / 2)
  rw [hpow, lt_div_iff₀ (mul_pos hc13 h1x),
    show cSolo ^ ((2 : ℝ) / 3) * (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a)) = cSolo * (1 - x_a) by
      rw [← mul_assoc, ← Real.rpow_add hc0]; norm_num,
    div_lt_iff₀ (sub_pos.mpr hc)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `eBudget ≤ C_{d,1}`, `C_{d,1} < requiredAttackPower` holds on `[0, 1)` iff
`minAttackPos < x_a`. -/
theorem cSolo_lt_requiredAttackPower_iff_minAttackPos_lt {cSolo cLurk eBudget x_a : ℝ}
    (hc0 : 0 < cSolo) (hc : cLurk < cSolo) (hEc : eBudget ≤ cSolo)
    (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    cSolo < requiredAttackPower cSolo cLurk eBudget x_a ↔
      minAttackPos cSolo cLurk eBudget < x_a := by
  rw [cSolo_lt_requiredAttackPower_iff hc0 hc hE hx, minAttackPos_eq_of_le hc hEc]

/-- On `(0, 1)`, `C_{d,1} < requiredAttackPower` holds iff `minAttackPos < x_a`. -/
theorem cSolo_lt_requiredAttackPower_of_Ioo {cSolo cLurk eBudget x_a : ℝ}
    (hc0 : 0 < cSolo) (hc : cLurk < cSolo) (hE : cLurk * x_a < eBudget) (hx : x_a ∈ Set.Ioo 0 1) :
    cSolo < requiredAttackPower cSolo cLurk eBudget x_a ↔
      minAttackPos cSolo cLurk eBudget < x_a := by
  rw [cSolo_lt_requiredAttackPower_iff hc0 hc hE hx.2, minAttackPos, max_lt_iff]
  exact ⟨fun h ↦ ⟨h, hx.1⟩, fun h ↦ h.1⟩

/-- When `E* > C_{d,1}`, every `x_a ∈ [0, 1)` gives `requiredAttackPower > C_{d,1}`. -/
theorem cSolo_lt_requiredAttackPower_of_cSolo_lt {cSolo cLurk eBudget x_a : ℝ}
    (hc0 : 0 < cSolo) (hc : cLurk < cSolo) (hEc : cSolo < eBudget) (hE : cLurk * x_a < eBudget)
    (hx : x_a ∈ Set.Ico 0 1) :
    cSolo < requiredAttackPower cSolo cLurk eBudget x_a := by
  rw [cSolo_lt_requiredAttackPower_iff hc0 hc hE hx.2]
  exact (div_neg_of_neg_of_pos (sub_neg.mpr hEc) (sub_pos.mpr hc)).trans_le hx.1

/-- Finish-time advantage `Δt` ahead of the peloton as a function of attack power `P_a`. -/
noncomputable def deltaTByPower (cSolo cLurk eBudget pAttack : ℝ) : ℝ :=
  (cLurk - eBudget) / (cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3) - cLurk) *
    ((cSolo / pAttack) ^ ((1 : ℝ) / 3) - 1)

/-- Definitional unfolding of `deltaTByPower`. -/
theorem deltaTByPower_def (cSolo cLurk eBudget pAttack : ℝ) :
    deltaTByPower cSolo cLurk eBudget pAttack =
      (cLurk - eBudget) / (cSolo ^ ((1 : ℝ) / 3) * pAttack ^ ((2 : ℝ) / 3) - cLurk) *
        ((cSolo / pAttack) ^ ((1 : ℝ) / 3) - 1) := by rfl

/-- Attacking at the threshold power `P_a = C_{d,1}` yields zero finish-time advantage whenever
`0 < C_{d,1}`. -/
theorem deltaTByPower_self {cSolo : ℝ} (hc0 : 0 < cSolo) (cLurk eBudget : ℝ) :
    deltaTByPower cSolo cLurk eBudget cSolo = 0 := by
  rw [deltaTByPower, div_self hc0.ne', Real.one_rpow, sub_self, mul_zero]

/-- As breakaway attack power grows without bound (`P_a → +∞`), the finish-time advantage
`deltaTByPower` decays back to `0` whenever `0 < C_{d,1}`. -/
theorem tendsto_deltaTByPower_atTop {cSolo : ℝ} (hc0 : 0 < cSolo) (cLurk eBudget : ℝ) :
    Filter.Tendsto (deltaTByPower cSolo cLurk eBudget) Filter.atTop (nhds 0) := by
  have hp23 : Filter.Tendsto (fun p : ℝ ↦ p ^ ((2 : ℝ) / 3)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    refine Filter.eventually_atTop.mpr ⟨(max B 1) ^ 3, fun p hp ↦ ?_⟩
    have hm1 : 1 ≤ max B 1 := le_max_right _ _
    have hm_pos : 0 < max B 1 := zero_lt_one.trans_le hm1
    have hp1 : 1 ≤ p := (one_le_pow₀ hm1).trans hp
    have hr1 : max B 1 ≤ p ^ ((1 : ℝ) / 3) := by
      have h := Real.rpow_le_rpow (pow_nonneg hm_pos.le 3) hp (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h
    exact (le_max_left B 1).trans
      (hr1.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)))
  have hden : Filter.Tendsto
      (fun p : ℝ ↦ cSolo ^ ((1 : ℝ) / 3) * p ^ ((2 : ℝ) / 3) - cLurk)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hc0 ((1 : ℝ) / 3)) hp23)
      tendsto_const_nhds
  have hfirst : Filter.Tendsto
      (fun p : ℝ ↦ (cLurk - eBudget) / (cSolo ^ ((1 : ℝ) / 3) * p ^ ((2 : ℝ) / 3) - cLurk))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hpow_neg : Filter.Tendsto (fun p : ℝ ↦ cSolo / p) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hcr : Filter.Tendsto (fun p : ℝ ↦ (cSolo / p) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at hcont
    exact hcont.comp hpow_neg
  have hsecond : Filter.Tendsto (fun p : ℝ ↦ (cSolo / p) ^ ((1 : ℝ) / 3) - 1)
      Filter.atTop (nhds (-1)) := by
    simpa using hcr.sub tendsto_const_nhds
  rw [show deltaTByPower cSolo cLurk eBudget = fun p ↦ (cLurk - eBudget) /
      (cSolo ^ ((1 : ℝ) / 3) * p ^ ((2 : ℝ) / 3) - cLurk) * ((cSolo / p) ^ ((1 : ℝ) / 3) - 1) from
    funext fun p ↦ deltaTByPower_def _ _ _ _]
  simpa using hfirst.mul hsecond

/-- Finish-time advantage `Δt` ahead of the peloton as a function of attack position `x_a`. -/
noncomputable def deltaTByPos (cSolo cLurk eBudget x_a : ℝ) : ℝ :=
  1 - x_a - (1 - x_a) ^ ((3 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) /
    (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `deltaTByPos`. -/
theorem deltaTByPos_def (cSolo cLurk eBudget x_a : ℝ) :
    deltaTByPos cSolo cLurk eBudget x_a =
      1 - x_a - (1 - x_a) ^ ((3 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) /
        (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2) := by rfl

private lemma rpow_three_halves {u : ℝ} (hu : 0 < u) :
    u ^ ((3 : ℝ) / 2) = u * u ^ ((1 : ℝ) / 2) := by
  conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
  rw [Real.rpow_add hu, Real.rpow_one]

private lemma cSolo_div_requiredAttackPower_rpow {cSolo cLurk eBudget x_a : ℝ}
    (hc : 0 < cSolo) (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    (cSolo / requiredAttackPower cSolo cLurk eBudget x_a) ^ ((1 : ℝ) / 3) =
      (1 - x_a) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) /
        (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2) := by
  have h1x : 0 < 1 - x_a := sub_pos.mpr hx
  have hEm : 0 < eBudget - cLurk * x_a := sub_pos.mpr hE
  have hc13 : 0 < cSolo ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  rw [Real.div_rpow hc.le (requiredAttackPower_pos hc hE hx).le,
    show requiredAttackPower cSolo cLurk eBudget x_a ^ ((1 : ℝ) / 3) =
      ((eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a))) ^ ((1 : ℝ) / 2) by
      rw [requiredAttackPower, ← Real.rpow_mul (div_pos hEm (mul_pos hc13 h1x)).le]; norm_num,
    Real.div_rpow hEm.le (mul_pos hc13 h1x).le, Real.mul_rpow hc13.le h1x.le, ← Real.rpow_mul hc.le]
  norm_num
  rw [show cSolo ^ ((1 : ℝ) / 3) / ((eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2) /
      (cSolo ^ ((1 : ℝ) / 6) * (1 - x_a) ^ ((1 : ℝ) / 2))) =
      cSolo ^ ((1 : ℝ) / 3) * cSolo ^ ((1 : ℝ) / 6) * (1 - x_a) ^ ((1 : ℝ) / 2) /
        (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2) by
    field_simp [(Real.rpow_pos_of_pos hEm _).ne', hc13.ne',
      (Real.rpow_pos_of_pos hc _).ne', (Real.rpow_pos_of_pos h1x _).ne'],
    show cSolo ^ ((1 : ℝ) / 3) * cSolo ^ ((1 : ℝ) / 6) = cSolo ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_add hc]; norm_num]; ring

/-- On `[0, 1)` with `0 < C_{d,i} < C_{d,1}` and `C_{d,i} < E*`, `unitTimeAhead` at the
breakaway finish time and `deltaTByPower` at `requiredAttackPower` both equal `deltaTByPos`. -/
theorem deltaTByPos_eq_unitTimeAhead_and_deltaTByPower {cSolo cLurk eBudget x_a : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hx : x_a ∈ Set.Ico 0 1) :
    unitTimeAhead (x_a + (1 - x_a) / attackVelocity cSolo
        (requiredAttackPower cSolo cLurk eBudget x_a)) =
        deltaTByPos cSolo cLurk eBudget x_a ∧
      deltaTByPower cSolo cLurk eBudget (requiredAttackPower cSolo cLurk eBudget x_a) =
        deltaTByPos cSolo cLurk eBudget x_a := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hE : cLurk * x_a < eBudget := by nlinarith [hx.1, hx.2]
  have h1x : 0 < 1 - x_a := sub_pos.mpr hx.2
  have hP := requiredAttackPower_pos hc0 hE hx.2
  have hratio := cSolo_div_requiredAttackPower_rpow hc0 hE hx.2
  have hu1 := (rpow_three_halves h1x).symm
  refine ⟨?_, ?_⟩
  · rw [unitTimeAhead_eq, attackVelocity, Real.div_rpow hP.le hc0.le, div_eq_mul_inv,
      show (requiredAttackPower cSolo cLurk eBudget x_a ^ ((1 : ℝ) / 3) /
        cSolo ^ ((1 : ℝ) / 3))⁻¹ =
        (cSolo / requiredAttackPower cSolo cLurk eBudget x_a) ^ ((1 : ℝ) / 3) by
        rw [Real.div_rpow hc0.le hP.le, inv_div], hratio, deltaTByPos, ← hu1]; ring
  · have hlead : (cLurk - eBudget) / ((eBudget - cLurk * x_a) / (1 - x_a) - cLurk) =
        -(1 - x_a) := by
      rw [show (eBudget - cLurk * x_a) / (1 - x_a) - cLurk = (eBudget - cLurk) / (1 - x_a) by
        field_simp [h1x.ne']; ring]
      field_simp [h1x.ne', (sub_pos.mpr he).ne']; ring
    rw [deltaTByPower, cSolo_pow_requiredAttackPower hc0 hE hx.2, hlead, hratio, deltaTByPos, ← hu1]
    ring

/-- Attacking at the finish line (`x_a = 1`) yields zero finish-time advantage (`Δt(1) = 0`). -/
@[simp]
theorem deltaTByPos_one (cSolo cLurk eBudget : ℝ) : deltaTByPos cSolo cLurk eBudget 1 = 0 := by
  simp [deltaTByPos]

/-- When `cLurk < cSolo` and `cLurk < eBudget ≤ cSolo`, attacking at `x_a^{min}` yields `Δt = 0`. -/
theorem deltaTByPos_minAttackPos {cSolo cLurk eBudget : ℝ} (hc0 : 0 < cSolo)
    (hc : cLurk < cSolo) (hEc : cLurk < eBudget) (hEs : eBudget ≤ cSolo) :
    deltaTByPos cSolo cLurk eBudget (minAttackPos cSolo cLurk eBudget) = 0 := by
  have hdiff : 0 < cSolo - cLurk := sub_pos.mpr hc
  have hx_eq := minAttackPos_eq_of_le hc hEs
  have h1x : 1 - minAttackPos cSolo cLurk eBudget = (eBudget - cLurk) / (cSolo - cLurk) := by
    rw [hx_eq]; field_simp [hdiff.ne']; ring
  have h1x_pos : 0 < 1 - minAttackPos cSolo cLurk eBudget := by
    rw [h1x]; exact div_pos (sub_pos.mpr hEc) hdiff
  rw [deltaTByPos, show eBudget - cLurk * minAttackPos cSolo cLurk eBudget =
      cSolo * (1 - minAttackPos cSolo cLurk eBudget) by
      rw [h1x, hx_eq]; field_simp [hdiff.ne']; ring,
    Real.mul_rpow hc0.le h1x_pos.le, rpow_three_halves h1x_pos]
  field_simp [(Real.rpow_pos_of_pos hc0 _).ne', (Real.rpow_pos_of_pos h1x_pos _).ne']; ring

/-- Exact sign characterization on `[0, 1)`: `0 < deltaTByPos` iff `(C_{d,1} - E*) / (C_{d,1} -
C_{d,i}) < x_a`. -/
theorem deltaTByPos_pos_iff {cSolo cLurk eBudget x_a : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (he : cLurk < eBudget) (hx : x_a ∈ Set.Ico 0 1) :
    0 < deltaTByPos cSolo cLurk eBudget x_a ↔ (cSolo - eBudget) / (cSolo - cLurk) < x_a := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have h1x : 0 < 1 - x_a := sub_pos.mpr hx.2
  have hEm : 0 < eBudget - cLurk * x_a := by nlinarith [hx.1, hx.2]
  have hsub : 0 < deltaTByPos cSolo cLurk eBudget x_a ↔
      (1 - x_a) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) <
        (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2) := by
    rw [deltaTByPos, sub_pos, rpow_three_halves h1x,
      div_lt_iff₀ (Real.rpow_pos_of_pos hEm ((1 : ℝ) / 2)),
      show (1 - x_a) * (1 - x_a) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) =
        (1 - x_a) * ((1 - x_a) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2)) by ring,
      mul_lt_mul_iff_right₀ h1x]
  rw [hsub, ← Real.mul_rpow h1x.le hc0.le,
    Real.rpow_lt_rpow_iff (mul_nonneg h1x.le hc0.le) hEm.le (by norm_num : (0 : ℝ) < 1 / 2),
    div_lt_iff₀ (sub_pos.mpr hc)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `0 < C_{d,i} < C_{d,1} < E*`, every `x_a ∈ [0, 1)` yields `0 < deltaTByPos`. -/
theorem deltaTByPos_pos_of_cSolo_lt {cSolo cLurk eBudget x_a : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (hEs : cSolo < eBudget) (hx : x_a ∈ Set.Ico 0 1) :
    0 < deltaTByPos cSolo cLurk eBudget x_a := by
  rw [deltaTByPos_pos_iff hcL hc (hc.trans hEs) hx]
  exact (div_neg_of_neg_of_pos (sub_neg.mpr hEs) (sub_pos.mpr hc)).trans_le hx.1

/-- On `(x_a^{min}, 1)`, `deltaTByPos` is strictly positive whenever `0 < C_{d,i} < C_{d,1}` and
`C_{d,i} < E*`. -/
theorem deltaTByPos_pos_of_mem_Ioo {cSolo cLurk eBudget x_a : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hx : x_a ∈ Set.Ioo (minAttackPos cSolo cLurk eBudget) 1) :
    0 < deltaTByPos cSolo cLurk eBudget x_a := by
  rw [deltaTByPos_pos_iff hcL hc he ⟨(minAttackPos_nonneg _ _ _).trans hx.1.le, hx.2⟩]
  exact (by rw [minAttackPos]; exact le_max_left _ _ :
    (cSolo - eBudget) / (cSolo - cLurk) ≤ minAttackPos cSolo cLurk eBudget).trans_lt hx.1

/-- Clamped finish-time advantage `effectiveDeltaT`: `0` for `x_a ≤ x_a^{min}`, `deltaTByPos`
for `x_a > x_a^{min}`. -/
noncomputable def effectiveDeltaT (cSolo cLurk eBudget x_a : ℝ) : ℝ :=
  if x_a ≤ minAttackPos cSolo cLurk eBudget then 0 else deltaTByPos cSolo cLurk eBudget x_a

/-- Definitional unfolding of `effectiveDeltaT`. -/
theorem effectiveDeltaT_def (cSolo cLurk eBudget x_a : ℝ) :
    effectiveDeltaT cSolo cLurk eBudget x_a =
      if x_a ≤ minAttackPos cSolo cLurk eBudget then 0
      else deltaTByPos cSolo cLurk eBudget x_a := by rfl

/-- Auxiliary substitution variable `η = ((1 - x_a) / (E* - C_{d,i} x_a))^{1/2}`. -/
noncomputable def etaOfPos (cLurk eBudget x_a : ℝ) : ℝ :=
  ((1 - x_a) / (eBudget - cLurk * x_a)) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `etaOfPos`. -/
theorem etaOfPos_def (cLurk eBudget x_a : ℝ) :
    etaOfPos cLurk eBudget x_a = ((1 - x_a) / (eBudget - cLurk * x_a)) ^ ((1 : ℝ) / 2) := by rfl

/-- Continuity of `deltaTByPos` on `[a, b]` when `0 < C_{d,i} < E*` and `b ≤ 1`. -/
theorem continuousOn_deltaTByPos {cSolo cLurk eBudget a b : ℝ}
    (hcL : 0 < cLurk) (he : cLurk < eBudget) (hb : b ≤ 1) :
    ContinuousOn (deltaTByPos cSolo cLurk eBudget) (Set.Icc a b) := by
  have h1x : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Icc a b) :=
    continuousOn_const.fun_sub continuousOn_id
  exact h1x.fun_sub
    (((h1x.rpow_const fun _ _ ↦ Or.inr (by norm_num)).fun_mul continuousOn_const).div₀
      ((continuousOn_const.fun_sub (continuousOn_const.fun_mul continuousOn_id)).rpow_const
        fun _ _ ↦ Or.inr (by norm_num))
      fun x hx ↦ (Real.rpow_pos_of_pos (by nlinarith [hx.2, hb]) _).ne')

/-- Exact derivative of `deltaTByPos` with respect to `x_a < 1` when `C_{d,i} x_a < E*`. -/
theorem hasDerivAt_deltaTByPos (cSolo : ℝ) {cLurk eBudget x_a : ℝ}
    (hE : cLurk * x_a < eBudget) (hx : x_a < 1) :
    HasDerivAt (deltaTByPos cSolo cLurk eBudget)
      (-1 + (3 / 2) * etaOfPos cLurk eBudget x_a * cSolo ^ ((1 : ℝ) / 2) -
        (cLurk * cSolo ^ ((1 : ℝ) / 2) / 2) * etaOfPos cLurk eBudget x_a ^ 3) x_a := by
  have h1x : 0 < 1 - x_a := sub_pos.mpr hx
  have hEm : 0 < eBudget - cLurk * x_a := sub_pos.mpr hE
  have hu : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x_a := by
    simpa using (hasDerivAt_const x_a (1 : ℝ)).fun_sub (hasDerivAt_id' x_a)
  have hv : HasDerivAt (fun x : ℝ ↦ eBudget - cLurk * x) (-cLurk) x_a := by
    simpa [mul_one] using
      (hasDerivAt_const x_a eBudget).fun_sub ((hasDerivAt_id' x_a).const_mul cLurk)
  set u := (1 - x_a) ^ ((1 : ℝ) / 2); set v := (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2)
  have hv12_pos : 0 < v := Real.rpow_pos_of_pos hEm _
  have hfull := hu.fun_sub (((hu.rpow_const (p := (3 : ℝ) / 2) (Or.inl h1x.ne')).mul_const
    (cSolo ^ ((1 : ℝ) / 2))).fun_div (hv.rpow_const (p := (1 : ℝ) / 2) (Or.inl hEm.ne'))
    hv12_pos.ne')
  rw [show deltaTByPos cSolo cLurk eBudget = fun x ↦ 1 - x -
      (1 - x) ^ ((3 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) / (eBudget - cLurk * x) ^ ((1 : ℝ) / 2) by
    ext x; rw [deltaTByPos_def]]
  convert hfull using 1
  have hsq_u : u ^ 2 = 1 - x_a := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1x.le]; norm_num
  rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, rpow_three_halves h1x,
    show (eBudget - cLurk * x_a) ^ ((1 : ℝ) / 2 - 1) = v⁻¹ by
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hEm.le],
    show etaOfPos cLurk eBudget x_a = u / v by rw [etaOfPos, Real.div_rpow h1x.le hEm.le]]
  change -1 + 3 / 2 * (u / v) * cSolo ^ ((1 : ℝ) / 2) -
      cLurk * cSolo ^ ((1 : ℝ) / 2) / 2 * (u / v) ^ 3 =
    -1 - (-1 * (3 / 2) * u * cSolo ^ ((1 : ℝ) / 2) * v -
      (1 - x_a) * u * cSolo ^ ((1 : ℝ) / 2) * (-cLurk * (1 / 2) * v⁻¹)) / v ^ 2
  rw [← hsq_u]; field_simp [hv12_pos.ne']; ring

/-- Square of `etaOfPos` for `x_a ≤ 1` and `C_{d,i} x_a < E*`. -/
theorem etaOfPos_sq {cLurk eBudget x_a : ℝ} (hE : cLurk * x_a < eBudget) (hx : x_a ≤ 1) :
    etaOfPos cLurk eBudget x_a ^ 2 = (1 - x_a) / (eBudget - cLurk * x_a) := by
  rw [etaOfPos, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hE).le)]; norm_num

/-- At `x_a^{min}`, `(etaOfPos cLurk eBudget (minAttackPos ...)) ^ 2 = 1 / C_{d,1}` whenever
`E* ∈ (C_{d,i}, C_{d,1}]`. -/
theorem etaOfPos_minAttackPos_sq {cSolo cLurk eBudget : ℝ} (hc0 : 0 < cSolo)
    (hc : cLurk < cSolo) (he1 : cLurk < eBudget) (he2 : eBudget ≤ cSolo) :
    etaOfPos cLurk eBudget (minAttackPos cSolo cLurk eBudget) ^ 2 = 1 / cSolo := by
  have hdiff : 0 < cSolo - cLurk := sub_pos.mpr hc
  have hx_eq := minAttackPos_eq_of_le hc he2
  have h1x : 1 - minAttackPos cSolo cLurk eBudget = (eBudget - cLurk) / (cSolo - cLurk) := by
    rw [hx_eq]; field_simp [hdiff.ne']; ring
  have hEm : eBudget - cLurk * minAttackPos cSolo cLurk eBudget =
      cSolo * (eBudget - cLurk) / (cSolo - cLurk) := by rw [hx_eq]; field_simp [hdiff.ne']; ring
  rw [etaOfPos_sq (by rw [← sub_pos, hEm]; exact div_pos (mul_pos hc0 (sub_pos.mpr he1)) hdiff)
    ((minAttackPos_lt_one_iff hc eBudget).mpr he1).le, h1x, hEm]
  field_simp [hdiff.ne', (sub_pos.mpr he1).ne', hc0.ne']

/-- Evaluating `etaOfPos` at `minAttackPos` gives `C_{d,1}^{-1/2}` whenever
`E* ∈ (C_{d,i}, C_{d,1}]`. -/
theorem etaOfPos_minAttackPos {cSolo cLurk eBudget : ℝ} (hc0 : 0 < cSolo)
    (hc : cLurk < cSolo) (he1 : cLurk < eBudget) (he2 : eBudget ≤ cSolo) :
    etaOfPos cLurk eBudget (minAttackPos cSolo cLurk eBudget) = cSolo ^ (-(1 : ℝ) / 2) := by
  have heta_nn : 0 ≤ etaOfPos cLurk eBudget (minAttackPos cSolo cLurk eBudget) := by
    rw [etaOfPos]; exact Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr
      ((minAttackPos_lt_one_iff hc eBudget).mpr he1).le) (by
        rw [minAttackPos_eq_of_le hc he2, show eBudget - cLurk * ((cSolo - eBudget) /
            (cSolo - cLurk)) = cSolo * (eBudget - cLurk) / (cSolo - cLurk) by
          field_simp [(sub_pos.mpr hc).ne']; ring]
        exact (div_pos (mul_pos hc0 (sub_pos.mpr he1)) (sub_pos.mpr hc)).le)) _
  exact (pow_left_inj₀ heta_nn (Real.rpow_pos_of_pos hc0 _).le (by norm_num : 2 ≠ 0)).mp (by
    rw [etaOfPos_minAttackPos_sq hc0 hc he1 he2, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num [Real.rpow_neg hc0.le, one_div])

/-- Exact derivative of `deltaTByPos` at `x_a^{min}` when `E* ∈ (C_{d,i}, C_{d,1}]`:
`∂Δt / ∂x_a|_{x_a^{min}} = (1 / 2) (1 - C_{d,i} / C_{d,1})`. -/
theorem hasDerivAt_deltaTByPos_minAttackPos {cSolo cLurk eBudget : ℝ} (hc0 : 0 < cSolo)
    (hc : cLurk < cSolo) (he1 : cLurk < eBudget) (he2 : eBudget ≤ cSolo) :
    HasDerivAt (deltaTByPos cSolo cLurk eBudget) ((1 / 2) * (1 - cLurk / cSolo))
      (minAttackPos cSolo cLurk eBudget) := by
  have hEm : cLurk * minAttackPos cSolo cLurk eBudget < eBudget := by
    rw [minAttackPos_eq_of_le hc he2, ← sub_pos, show eBudget - cLurk * ((cSolo - eBudget) /
        (cSolo - cLurk)) = cSolo * (eBudget - cLurk) / (cSolo - cLurk) by
      field_simp [(sub_pos.mpr hc).ne']; ring]
    exact div_pos (mul_pos hc0 (sub_pos.mpr he1)) (sub_pos.mpr hc)
  have hd := hasDerivAt_deltaTByPos cSolo hEm ((minAttackPos_lt_one_iff hc eBudget).mpr he1)
  have heta := etaOfPos_minAttackPos hc0 hc he1 he2
  have h1 : cSolo ^ (-(1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have h3 : cSolo ^ ((1 : ℝ) / 2) * (cSolo ^ (-(1 : ℝ) / 2)) ^ 3 = cSolo⁻¹ := by
    rw [show (cSolo ^ (-(1 : ℝ) / 2)) ^ 3 = cSolo ^ (-(3 : ℝ) / 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num, ← Real.rpow_add hc0]
    norm_num [Real.rpow_neg_one]
  refine hd.congr_deriv ?_
  rw [heta, mul_assoc (3 / 2 : ℝ), h1,
    show cLurk * cSolo ^ ((1 : ℝ) / 2) / 2 * (cSolo ^ (-(1 : ℝ) / 2)) ^ 3 =
      (cLurk / 2) * (cSolo ^ ((1 : ℝ) / 2) * (cSolo ^ (-(1 : ℝ) / 2)) ^ 3) by ring, h3]
  field_simp [hc0.ne']; ring

/-- For `E* ∈ (C_{d,i}, C_{d,1})`, `effectiveDeltaT` is continuous on `[0, 1]`, has left
derivative `0` at `x_a^{min}`, and has strictly positive right derivative `(1 / 2) (1 - C_{d,i} /
C_{d,1})` at `x_a^{min}`. -/
theorem effectiveDeltaT_continuity_and_kink {cSolo cLurk eBudget : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : eBudget ∈ Set.Ioo cLurk cSolo) :
    ContinuousOn (effectiveDeltaT cSolo cLurk eBudget) (Set.Icc 0 1) ∧
      HasDerivWithinAt (effectiveDeltaT cSolo cLurk eBudget) 0
        (Set.Iic (minAttackPos cSolo cLurk eBudget)) (minAttackPos cSolo cLurk eBudget) ∧
      HasDerivWithinAt (effectiveDeltaT cSolo cLurk eBudget) ((1 / 2) * (1 - cLurk / cSolo))
        (Set.Ici (minAttackPos cSolo cLurk eBudget)) (minAttackPos cSolo cLurk eBudget) ∧
      0 < (1 / 2) * (1 - cLurk / cSolo) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  set x_min := minAttackPos cSolo cLurk eBudget
  have hx_mem : x_min ∈ Set.Ioo 0 1 := (minAttackPos_mem_Ioo_iff hc eBudget).mpr he
  have hdt_min := deltaTByPos_minAttackPos hc0 hc he.1 he.2.le
  have hagr : ∀ x ∈ Set.Ici x_min, effectiveDeltaT cSolo cLurk eBudget x =
      deltaTByPos cSolo cLurk eBudget x := fun x hx ↦
    (eq_or_lt_of_le (Set.mem_Ici.mp hx)).elim
      (fun h ↦ by rw [← h, effectiveDeltaT, ite_eq_left le_rfl, hdt_min])
      (fun hlt ↦ by rw [effectiveDeltaT, ite_eq_right (not_le.mpr hlt)])
  exact ⟨by
    rw [← Set.Icc_union_Icc_eq_Icc hx_mem.1.le hx_mem.2.le]
    exact ContinuousOn.union_of_isClosed
      (continuousOn_const.congr fun _ hx ↦ by rw [effectiveDeltaT, ite_eq_left hx.2])
      ((continuousOn_deltaTByPos hcL he.1 le_rfl).congr fun x hx ↦ hagr x hx.1)
      isClosed_Icc isClosed_Icc,
    (hasDerivWithinAt_const x_min (Set.Iic x_min) (0 : ℝ)).congr
      (fun x hx ↦ by rw [effectiveDeltaT, ite_eq_left (Set.mem_Iic.mp hx)])
      (by rw [effectiveDeltaT, ite_eq_left le_rfl]),
    (hasDerivAt_deltaTByPos_minAttackPos hc0 hc he.1 he.2.le).hasDerivWithinAt.congr hagr
      (by rw [effectiveDeltaT, ite_eq_left le_rfl, hdt_min]),
    mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one hc0).mpr hc))⟩

/-- `etaOfPos cLurk eBudget` is strictly decreasing on `Set.Iic 1` when `0 < C_{d,i} < E*`. -/
theorem etaOfPos_strictAntiOn_Iic {cLurk eBudget : ℝ} (hcL : 0 < cLurk) (he : cLurk < eBudget) :
    StrictAntiOn (etaOfPos cLurk eBudget) (Set.Iic 1) := by
  intro x hx y hy hxy
  have hEm_x : 0 < eBudget - cLurk * x := by nlinarith [Set.mem_Iic.mp hx]
  have hEm_y : 0 < eBudget - cLurk * y := by nlinarith [Set.mem_Iic.mp hy]
  rw [etaOfPos, etaOfPos,
    Real.rpow_lt_rpow_iff (div_nonneg (sub_nonneg.mpr (Set.mem_Iic.mp hy)) hEm_y.le)
      (div_nonneg (sub_nonneg.mpr (Set.mem_Iic.mp hx)) hEm_x.le) (by norm_num),
    div_lt_div_iff₀ hEm_y hEm_x]
  nlinarith

end Papers.arxiv_2507_02992
