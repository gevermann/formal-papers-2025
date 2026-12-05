module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2504_00301.StationaryBin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coupling of the Liquid Bin Model with the Car Model

This module formalizes the semi-infinite road car model on $\mathbb{Z} \to \mathbb{R}_{\ge 0}\infty$
and its exact intertwining bijection with the liquid bin model (`arXiv:2504.00301v2`), under
standard Lean axioms:

1. **Car configurations and tail-sum bijection**: `IsCarConfig`, `CarConfig` ($\mathcal{C}$),
   real-valued positions `CarConfig.pos`, front car `CarConfig.front`, and the coupling equivalence
   `binToCarEquiv` ($\Sigma : \mathcal{A} \simeq \mathcal{C}$).
2. **Car cursors, road-sign speeds, jump times, and full car dynamics**: `carCursor`, `carStep`,
   road-sign speed index `indexOfSpeedCar`, instantaneous velocity `carVelocity`, single-step flow
   `carDyn0` ($\Psi^{(0)}$) and `carDyn0_pos_eq_pref`, first jump time `nextJumpTimeCar1`
   ($\widehat{\tau}_1$), recursive jump states `carStateAtJump` and jump times `jumpTimeCar`
   ($\widehat{\tau}_l$) with `tendsto_jumpTimeCar_atTop`, full flow `carDyn` ($\Psi$), the
   intertwining identity `carDyn_binToCarEquiv` (`carDyn_comp_binToCarEquiv`), and the semigroup law
   `carDyn_carDyn`.
3. **Shift equivariance and first-$a_N$-liquid coupling**: car index shift `shiftCarRight`
   intertwining `shiftBinRight` (`binToCarEquiv_shiftBinRight`) and commuting with `carDyn`
   (`carDyn_shiftCarRight`), together with the car-position characterizations
   `firstLiquidEq_iff_min_pos_eq` and `isStationaryBinConfig_iff_carDyn`.
4. **Concrete illustrations (Figures 4 and 5)**: coupling example `fig4Param`, `fig4BinConfig`
   ($N = 3$, $d = (1, 2/3, 1)$), coupled car positions, cursors, and velocities
   (`fig4_carPositions_of`, `fig4_cursors_of`, `fig4_carVelocities_of`,
   `fig4BinConfig_carPositions`, `fig4BinConfig_carVelocities`), and the car-model dynamics example
   `fig5Param`, `fig5CarConfig0`, `fig5CarConfig1`, `fig5CarConfig2` ($N = 3$, $a = (1, 5/2, 3)$,
   $q = (1/2, 4/5, 1)$) with exact jump times $1/2$ and $3/4$, car positions, velocity transitions,
   and front advancement.

## Main declarations

- `Papers.arxiv_2504_00301.IsCarConfig`, `Papers.arxiv_2504_00301.CarConfig`,
  `Papers.arxiv_2504_00301.CarConfig.pos`, `Papers.arxiv_2504_00301.CarConfig.front`,
  `Papers.arxiv_2504_00301.binToCarEquiv`
- `Papers.arxiv_2504_00301.carCursor`, `Papers.arxiv_2504_00301.carStep`,
  `Papers.arxiv_2504_00301.indexOfSpeedCar`, `Papers.arxiv_2504_00301.carVelocity`,
  `Papers.arxiv_2504_00301.carDyn0`, `Papers.arxiv_2504_00301.carDyn0_pos_eq_pref`,
  `Papers.arxiv_2504_00301.nextJumpTimeCar1`, `Papers.arxiv_2504_00301.carStateAtJump`,
  `Papers.arxiv_2504_00301.jumpTimeCar`, `Papers.arxiv_2504_00301.tendsto_jumpTimeCar_atTop`,
  `Papers.arxiv_2504_00301.carDyn`, `Papers.arxiv_2504_00301.carDyn_binToCarEquiv`,
  `Papers.arxiv_2504_00301.carDyn_comp_binToCarEquiv`, `Papers.arxiv_2504_00301.carDyn_carDyn`
- `Papers.arxiv_2504_00301.shiftCarRight`,
  `Papers.arxiv_2504_00301.binToCarEquiv_shiftBinRight`,
  `Papers.arxiv_2504_00301.carDyn_shiftCarRight`,
  `Papers.arxiv_2504_00301.firstLiquidEq_iff_min_pos_eq`
- `Papers.arxiv_2504_00301.fig4Param`, `Papers.arxiv_2504_00301.fig4BinConfig`,
  `Papers.arxiv_2504_00301.fig4_carPositions_of`, `Papers.arxiv_2504_00301.fig4_cursors_of`,
  `Papers.arxiv_2504_00301.fig4_carVelocities_of`,
  `Papers.arxiv_2504_00301.fig4BinConfig_carPositions`,
  `Papers.arxiv_2504_00301.fig4BinConfig_carVelocities`
- `Papers.arxiv_2504_00301.fig5Param`, `Papers.arxiv_2504_00301.fig5CarConfig0`,
  `Papers.arxiv_2504_00301.fig5CarConfig1`, `Papers.arxiv_2504_00301.fig5CarConfig2`,
  `Papers.arxiv_2504_00301.fig5_init_cursors_and_velocities_of`,
  `Papers.arxiv_2504_00301.nextJumpTimeCar1_fig5_of`,
  `Papers.arxiv_2504_00301.fig5_step1_of`, `Papers.arxiv_2504_00301.fig5_step2_of`,
  `Papers.arxiv_2504_00301.nextJumpTimeCar1_fig5CarConfig0`,
  `Papers.arxiv_2504_00301.nextJumpTimeCar1_fig5CarConfig1`,
  `Papers.arxiv_2504_00301.fig5CarConfig1_positions_and_velocities`,
  `Papers.arxiv_2504_00301.fig5CarConfig2_positions_and_velocities`

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`):
  - `\label{subsec:LBMproperties}` (lines 204, 208): `shiftCarRight`,
    `firstLiquidEq_iff_min_pos_eq`, `isStationaryBinConfig_iff_carDyn`.
  - `\label{subsec:car}` (lines 391–497), `\label{eq:defDynCar0}` (line 433),
    `\label{eq:defDynCar0bis}` (line 440), `\label{eq:defTimeCar1}` (line 446),
    `\label{eq:defsigma}` (line 461), `\label{proposition:couplingLiquidCar}` (line 466),
    `\label{remark:timesToInftyCar}` (line 495): `CarConfig`, `binToCarEquiv`, `carCursor`,
    `indexOfSpeedCar`, `carVelocity`, `carDyn0`, `carDyn0_pos_eq_pref`, `nextJumpTimeCar1`,
    `jumpTimeCar`, `tendsto_jumpTimeCar_atTop`, `carDyn`, `carDyn_binToCarEquiv`.
  - `\label{fig:couplingLBMcar}` (`CouplingLBMcarReflected3.pdf`, lines 396–401): `fig4Param`,
    `fig4BinConfig`, `fig4_carPositions_of`, `fig4_cursors_of`, `fig4_carVelocities_of`,
    `fig4BinConfig_carPositions`, `fig4BinConfig_carVelocities`.
  - `\label{fig:carModel}` (`carModelFinalReflected.pdf`, lines 403–408): `fig5Param`,
    `fig5CarConfig0`, `fig5CarConfig1`, `fig5CarConfig2`, `fig5_init_cursors_and_velocities_of`,
    `nextJumpTimeCar1_fig5_of`, `fig5_step1_of`, `fig5_step2_of`,
    `nextJumpTimeCar1_fig5CarConfig0`, `nextJumpTimeCar1_fig5CarConfig1`,
    `fig5CarConfig1_positions_and_velocities`, `fig5CarConfig2_positions_and_velocities`.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set
open scoped ENNReal NNReal Topology

/-! ### Car model, coupling bijection, and intertwining of dynamics -/

section CarCoupling

/-- A car configuration $y \in \mathcal{C}$ on $\mathbb{Z} \to \mathbb{R}_{\ge 0}\infty$ has a
front car $f \in \mathbb{Z}$ with $y_k = 0$ for $k > f$, $0 < y_f < y_{f-1} < \dots$, and
$y_k \to +\infty$ as $k \to -\infty$. -/
def IsCarConfig (y : ℤ → ℝ≥0∞) : Prop :=
  ∃ f : ℤ, (∀ k : ℤ, f < k → y k = 0) ∧ 0 < y f ∧
    (∀ k : ℤ, k ≤ f → y k < y (k - 1)) ∧ Tendsto y atBot (nhds ⊤)

/-- Definitional formula for `IsCarConfig`. -/
theorem isCarConfig_def (y : ℤ → ℝ≥0∞) :
    IsCarConfig y = (∃ f : ℤ, (∀ k : ℤ, f < k → y k = 0) ∧ 0 < y f ∧
      (∀ k : ℤ, k ≤ f → y k < y (k - 1)) ∧ Tendsto y atBot (nhds ⊤)) := by rfl

@[simp, grind =]
theorem isCarConfig_iff {y : ℤ → ℝ≥0∞} :
    IsCarConfig y ↔ ∃ f : ℤ, (∀ k : ℤ, f < k → y k = 0) ∧ 0 < y f ∧
      (∀ k : ℤ, k ≤ f → y k < y (k - 1)) ∧ Tendsto y atBot (nhds ⊤) := by rfl

/-- Subtype carrier $\mathcal{C}$ of car configurations. -/
abbrev CarConfig : Type := {y : ℤ → ℝ≥0∞ // IsCarConfig y}

@[ext]
theorem CarConfig.ext {y₁ y₂ : CarConfig} (h : ∀ k : ℤ, y₁.val k = y₂.val k) : y₁ = y₂ :=
  Subtype.ext (funext h)

/-- Every car in $y \in \mathcal{C}$ has a finite position $y_k < +\infty$. -/
theorem CarConfig.val_lt_top (y : CarConfig) (k : ℤ) : y.val k < ⊤ := by
  obtain ⟨f, hzero, _, hlt, _⟩ := y.property
  by_cases hk : k ≤ f
  · exact (hlt k hk).trans_le le_top
  · rw [hzero k (not_le.mp hk)]; exact ENNReal.zero_lt_top

/-- Every car position in $y \in \mathcal{C}$ is not $\top$. -/
theorem CarConfig.val_ne_top (y : CarConfig) (k : ℤ) : y.val k ≠ ⊤ := (y.val_lt_top k).ne

/-- Real-valued position $y_k \in \mathbb{R}_{\ge 0}$ of car $k$ in $y \in \mathcal{C}$. -/
noncomputable def CarConfig.pos (y : CarConfig) (k : ℤ) : ℝ := (y.val k).toReal

/-- Definitional formula for `CarConfig.pos`. -/
theorem CarConfig.pos_def (y : CarConfig) (k : ℤ) : y.pos k = (y.val k).toReal := by rfl

@[simp, grind =]
theorem CarConfig.ofReal_pos (y : CarConfig) (k : ℤ) : ENNReal.ofReal (y.pos k) = y.val k :=
  ENNReal.ofReal_toReal (y.val_ne_top k)

/-- Nonnegativity $0 \le y.\mathrm{pos}\,k$ of car positions. -/
theorem CarConfig.pos_nonneg (y : CarConfig) (k : ℤ) : 0 ≤ y.pos k := ENNReal.toReal_nonneg

/-- Extensionality of car configurations via their real positions. -/
theorem CarConfig.ext_pos {y₁ y₂ : CarConfig} (h : ∀ k : ℤ, y₁.pos k = y₂.pos k) : y₁ = y₂ :=
  CarConfig.ext fun k ↦ by rw [← y₁.ofReal_pos k, ← y₂.ofReal_pos k, h k]

/-- Antitonicity of $y.\mathrm{val}$ on $\mathbb{Z}$. -/
theorem CarConfig.val_antitone (y : CarConfig) : Antitone y.val := by
  obtain ⟨f, hzero, _, hlt, _⟩ := y.property
  have hstep : ∀ k : ℤ, y.val (k + 1) ≤ y.val k := fun k ↦ by
    by_cases hk : k + 1 ≤ f
    · simpa using (hlt (k + 1) hk).le
    · rw [hzero (k + 1) (not_le.mp hk)]; exact zero_le
  intro m₁ m₂ hm
  obtain ⟨d, rfl⟩ := Int.le.dest hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact (hstep (m₁ + d)).trans (ih (by omega))

/-- Antitonicity of real car positions $k \mapsto y.\mathrm{pos}\,k$. -/
theorem CarConfig.pos_antitone (y : CarConfig) : Antitone y.pos := fun _ _ hm ↦
  ENNReal.toReal_mono (y.val_ne_top _) (y.val_antitone hm)

/-- Front car index $\widehat{f}(y) = \max\{k \in \mathbb{Z} \mid y_k > 0\}$ of
$y \in \mathcal{C}$. -/
noncomputable def CarConfig.front (y : CarConfig) : ℤ := sSup {k : ℤ | 0 < y.val k}

/-- Definitional formula for `CarConfig.front`. -/
theorem CarConfig.front_def (y : CarConfig) : y.front = sSup {k : ℤ | 0 < y.val k} := by rfl

private lemma CarConfig.front_eq_witness {y : CarConfig} {f : ℤ}
    (hzero : ∀ k : ℤ, f < k → y.val k = 0) (hf_pos : 0 < y.val f) : y.front = f := by
  have hiff : ∀ k : ℤ, 0 < y.val k ↔ k ≤ f := fun k ↦
    ⟨fun hk ↦ not_lt.mp fun hfk ↦ hk.ne' (hzero k hfk),
      fun hk ↦ hf_pos.trans_le (y.val_antitone hk)⟩
  rw [front_def, show {k : ℤ | 0 < y.val k} = Iic f from Set.ext hiff, csSup_Iic]

@[simp, grind =]
theorem CarConfig.val_pos_iff_le_front (y : CarConfig) (k : ℤ) : 0 < y.val k ↔ k ≤ y.front := by
  obtain ⟨f, hzero, hf_pos, _, _⟩ := y.property
  rw [y.front_eq_witness hzero hf_pos]
  exact ⟨fun hk ↦ not_lt.mp fun hfk ↦ hk.ne' (hzero k hfk),
    fun hk ↦ hf_pos.trans_le (y.val_antitone hk)⟩

@[simp, grind =]
theorem CarConfig.pos_pos_iff_le_front (y : CarConfig) (k : ℤ) : 0 < y.pos k ↔ k ≤ y.front := by
  rw [pos_def, ENNReal.toReal_pos_iff, y.val_pos_iff_le_front k]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, y.val_lt_top k⟩⟩

@[simp, grind =]
theorem CarConfig.pos_eq_zero_iff_front_lt (y : CarConfig) (k : ℤ) :
    y.pos k = 0 ↔ y.front < k := by
  rw [← not_le, ← y.pos_pos_iff_le_front]
  exact ⟨fun h0 ↦ by simp [h0], fun hnp ↦ le_antisymm (not_lt.mp hnp) (y.pos_nonneg k)⟩

/-- Cars with index strictly greater than $\widehat{f}(y)$ sit at position $0$. -/
theorem CarConfig.pos_eq_zero_of_front_lt (y : CarConfig) {k : ℤ} (hk : y.front < k) :
    y.pos k = 0 := (y.pos_eq_zero_iff_front_lt k).mpr hk

/-- Strict separation $y_k < y_{k-1}$ for all $k \le \widehat{f}(y)$. -/
theorem CarConfig.pos_lt_pos_pred_of_le_front (y : CarConfig) {k : ℤ} (hk : k ≤ y.front) :
    y.pos k < y.pos (k - 1) := by
  obtain ⟨f, hzero, hf_pos, hlt, _⟩ := y.property
  rw [y.front_eq_witness hzero hf_pos] at hk
  exact (ENNReal.toReal_lt_toReal (y.val_ne_top k) (y.val_ne_top (k - 1))).mpr (hlt k hk)

/-- Real car positions diverge to $+\infty$ as $k \to -\infty$. -/
theorem CarConfig.tendsto_pos_atBot_atTop (y : CarConfig) : Tendsto y.pos atBot atTop := by
  obtain ⟨_, _, _, _, htend⟩ := y.property
  rw [tendsto_atTop]; intro b
  let r : ℝ≥0 := ⟨max b 0, le_max_right b 0⟩
  filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.mp htend r] with k hk
  have hlt : (r : ℝ) < y.pos k := by
    simpa [CarConfig.pos_def] using
      (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (y.val_ne_top k)).mpr hk
  exact (le_max_left b 0).trans hlt.le

private lemma isCarConfig_ofReal_tailSum (x : BinConfig) :
    IsCarConfig (fun k : ℤ ↦ ENNReal.ofReal (tailSum x.val k)) := by
  refine ⟨x.front, fun k hk ↦ by simp [x.tailSum_eq_zero_of_front_lt hk],
    ENNReal.ofReal_pos.mpr ((x.tailSum_pos_iff_le_front x.front).mpr le_rfl), fun k hk ↦ ?_, ?_⟩
  · have hlt : tailSum x.val k < tailSum x.val (k - 1) := by
      simpa using x.tailSum_succ_lt (m := k - 1) (by omega)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (x.tailSum_nonneg k)).mpr hlt
  · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_
    filter_upwards [(tendsto_atTop.mp x.tendsto_tailSum_atBot_atTop) ((r : ℝ) + 1)] with k hk
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity) hk)).mpr (by linarith)

private lemma tailSum_pos_diff (y : CarConfig) (m : ℤ) :
    tailSum (fun k : ℤ ↦ y.pos k - y.pos (k + 1)) m = y.pos m := by
  let f := max y.front m
  have hf_ge : y.front ≤ f := le_max_left y.front m
  have hf : ∀ k : ℤ, f < k → y.pos k - y.pos (k + 1) = 0 := fun k hk ↦ by
    have hy1 : y.front < k := hf_ge.trans_lt hk
    rw [y.pos_eq_zero_of_front_lt hy1, y.pos_eq_zero_of_front_lt (by omega), sub_zero]
  rw [tailSum_eq_sum_Icc hf m]
  obtain ⟨d, hmf⟩ := Int.le.dest (show m ≤ f from le_max_right y.front m)
  have htelesc : ∀ n : ℕ, ∑ k ∈ Finset.Icc m (m + n), (y.pos k - y.pos (k + 1)) =
      y.pos m - y.pos (m + n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hset : Finset.Icc m (m + ↑(n + 1)) =
          insert (m + ↑(n + 1)) (Finset.Icc m (m + ↑n)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + ↑(n + 1) ∉ Finset.Icc m (m + ↑n) := by simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot, ih,
        show (m + ↑(n + 1) : ℤ) = m + ↑n + 1 by push_cast; ring]
      ring
  rw [← hmf, htelesc d, y.pos_eq_zero_of_front_lt (k := m + ↑d + 1) (by omega), sub_zero]

private lemma isAdmissibleBinConfig_pos_diff (y : CarConfig) :
    IsAdmissibleBinConfig (fun k : ℤ ↦ y.pos k - y.pos (k + 1)) := by
  have hnn : ∀ k : ℤ, 0 ≤ y.pos k - y.pos (k + 1) :=
    fun k ↦ sub_nonneg.mpr (y.pos_antitone (le_add_of_nonneg_right zero_le_one))
  rw [isAdmissibleBinConfig_iff]
  refine ⟨hnn, fun hs ↦ ?_, y.front, fun k ↦ ⟨fun hpos ↦ ?_, fun hk ↦ ?_⟩⟩
  · rcases eventually_atBot.mp
      ((tendsto_atTop.mp y.tendsto_pos_atBot_atTop) (∑' k : ℤ, (y.pos k - y.pos (k + 1)) + 1))
      with ⟨m, hm⟩
    have hgt := hm m le_rfl
    rw [← tailSum_pos_diff y m] at hgt
    have hf : ∀ k : ℤ, y.front < k → y.pos k - y.pos (k + 1) = 0 := fun k hk ↦ by
      rw [y.pos_eq_zero_of_front_lt hk, y.pos_eq_zero_of_front_lt (by omega), sub_zero]
    rw [tailSum_eq_sum_Icc hf m] at hgt
    linarith [hs.sum_le_tsum (Finset.Icc m y.front) fun k _ ↦ hnn k]
  · by_contra hgt
    have hfk : y.front < k := not_le.mp hgt
    rw [y.pos_eq_zero_of_front_lt hfk, y.pos_eq_zero_of_front_lt (by omega), sub_self] at hpos
    exact lt_irrefl 0 hpos
  · by_cases hk1 : k + 1 ≤ y.front
    · exact sub_pos.mpr (by simpa using y.pos_lt_pos_pred_of_le_front hk1)
    · have hfeq : k = y.front := by omega
      rw [hfeq, y.pos_eq_zero_of_front_lt (lt_add_one y.front), sub_zero]
      exact (y.pos_pos_iff_le_front y.front).mpr le_rfl

/-- Coupling bijection $\Sigma : \mathcal{A} \simeq \mathcal{C}$ mapping a bin configuration $x$
to its tail-sum car configuration $(\sum_{j \ge k} x_j)_{k \in \mathbb{Z}}$. -/
noncomputable def binToCarEquiv : BinConfig ≃ CarConfig where
  toFun x := ⟨fun k ↦ ENNReal.ofReal (tailSum x.val k), isCarConfig_ofReal_tailSum x⟩
  invFun y := ⟨fun k ↦ y.pos k - y.pos (k + 1), isAdmissibleBinConfig_pos_diff y⟩
  left_inv x := BinConfig.ext fun k ↦ by
    dsimp [CarConfig.pos]
    rw [ENNReal.toReal_ofReal (x.tailSum_nonneg k),
      ENNReal.toReal_ofReal (x.tailSum_nonneg (k + 1)), x.tailSum_eq_add_succ k]
    ring
  right_inv y := CarConfig.ext fun k ↦ by
    change ENNReal.ofReal (tailSum (fun j ↦ y.pos j - y.pos (j + 1)) k) = y.val k
    rw [tailSum_pos_diff, y.ofReal_pos]

@[simp, grind =]
theorem binToCarEquiv_val_apply (x : BinConfig) (k : ℤ) :
    (binToCarEquiv x).val k = ENNReal.ofReal (tailSum x.val k) := by rfl

@[simp, grind =]
theorem binToCarEquiv_pos_apply (x : BinConfig) (k : ℤ) :
    (binToCarEquiv x).pos k = tailSum x.val k := by
  rw [CarConfig.pos_def, binToCarEquiv_val_apply, ENNReal.toReal_ofReal (x.tailSum_nonneg k)]

@[simp, grind =]
theorem binToCarEquiv_symm_val_apply (y : CarConfig) (k : ℤ) :
    (binToCarEquiv.symm y).val k = y.pos k - y.pos (k + 1) := by rfl

@[simp, grind =]
theorem tailSum_binToCarEquiv_symm (y : CarConfig) (k : ℤ) :
    tailSum (binToCarEquiv.symm y).val k = y.pos k :=
  tailSum_pos_diff y k

@[simp, grind =]
theorem binToCarEquiv_front (x : BinConfig) : (binToCarEquiv x).front = x.front := by
  symm
  refine x.front_eq_of_forall fun k ↦ ?_
  rw [x.pos_iff_le_front, ← x.tailSum_pos_iff_le_front, ← binToCarEquiv_pos_apply,
    CarConfig.pos_pos_iff_le_front]

/-- Car cursor $\widehat{c}_i(y) = \max\{k \in \mathbb{Z} \mid y_k \ge a_i\}$. -/
noncomputable def carCursor {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) : ℤ :=
  sSup {k : ℤ | ENNReal.ofReal (w.loc i) ≤ y.val k}

/-- Definitional formula for `carCursor`. -/
theorem carCursor_def {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) :
    carCursor w y i = sSup {k : ℤ | ENNReal.ofReal (w.loc i) ≤ y.val k} := by rfl

@[simp, grind =]
theorem carCursor_binToCarEquiv {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    carCursor w (binToCarEquiv x) i = binCursor w x i := by
  rw [carCursor_def, binCursor_def]
  congr 1; ext k
  simp [ENNReal.ofReal_le_ofReal_iff (x.tailSum_nonneg k)]

/-- Inverse coupling identity for cursors: $c_i(\Sigma^{-1} y) = \widehat{c}_i(y)$. -/
theorem binCursor_binToCarEquiv_symm {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) :
    binCursor w (binToCarEquiv.symm y) i = carCursor w y i := by
  simpa using (carCursor_binToCarEquiv w (binToCarEquiv.symm y) i).symm

/-- Characterization $k \le \widehat{c}_i(y) \iff a_i \le y.\mathrm{pos}\,k$. -/
theorem le_carCursor_iff {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) {k : ℤ} :
    k ≤ carCursor w y i ↔ w.loc i ≤ y.pos k := by
  rw [← binCursor_binToCarEquiv_symm, le_binCursor_iff, tailSum_binToCarEquiv_symm]

/-- Characterization $\widehat{c}_i(y) < k \iff y.\mathrm{pos}\,k < a_i$. -/
theorem carCursor_lt_iff {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) {k : ℤ} :
    carCursor w y i < k ↔ y.pos k < w.loc i := by
  rw [← not_le, le_carCursor_iff, not_le]

/-- Step indicator $\widehat{e}(j)_k = \mathbf{1}_{k \le j}$ on $\mathbb{Z}$. -/
def carStep (j k : ℤ) : ℝ := if k ≤ j then 1 else 0

/-- Definitional formula for `carStep`. -/
theorem carStep_def (j : ℤ) : carStep j = fun k ↦ if k ≤ j then 1 else 0 := by rfl

@[simp, grind =]
theorem carStep_apply (j k : ℤ) : carStep j k = if k ≤ j then 1 else 0 := by rfl

@[simp, grind =]
theorem tailSum_binUnit_eq_carStep (j : ℤ) : tailSum (binUnit j) = carStep j :=
  funext (tailSum_binUnit j)

/-- Road-sign speed index $\widehat{i}_k(y) = \max\{i \in \llbracket 0, N \rrbracket \mid
a_i \le y_{k-1}\}$ (with $a_0 = 0$) governing the speed of car $k$. -/
noncomputable def indexOfSpeedCar {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) : ℕ := by
  classical
  exact ((Finset.univ.filter fun m : Fin (N + 1) ↦
    ∀ hm : 0 < m.val, w.loc ⟨m.val - 1, by omega⟩ ≤ y.pos (k - 1)).max' ⟨0, by simp⟩).val

/-- Bound $\widehat{i}_k(y) \le N$. -/
theorem indexOfSpeedCar_le {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) :
    indexOfSpeedCar w y k ≤ N := by
  dsimp [indexOfSpeedCar]; omega

/-- Characterization $i + 1 \le \widehat{i}_k(y) \iff a_{i+1} \le y_{k-1}$ for
$i \in \mathrm{Fin}\,N$. -/
theorem lt_indexOfSpeedCar_iff {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) (i : Fin N) :
    i.val < indexOfSpeedCar w y k ↔ w.loc i ≤ y.pos (k - 1) := by
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun m : Fin (N + 1) ↦
    ∀ hm : 0 < m.val, w.loc ⟨m.val - 1, by omega⟩ ≤ y.pos (k - 1)
  have h0 : (0 : Fin (N + 1)) ∈ S := by simp [S]
  change i.val < (S.max' ⟨0, h0⟩).val ↔ _
  constructor
  · intro hlt
    have hm_mem : S.max' ⟨0, h0⟩ ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hm_pos : 0 < (S.max' ⟨0, h0⟩).val := Nat.zero_lt_of_lt hlt
    have hloc := (Finset.mem_filter.mp hm_mem).2 hm_pos
    exact (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))).trans hloc
  · intro hle
    have hi_mem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ hle⟩
    have hmax := Finset.le_max' S i.succ hi_mem
    rw [Fin.le_def, Fin.val_succ] at hmax; omega

private lemma sum_rate_carStep_eq_binDyn0_tail {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t)
    (y : CarConfig) (k : ℤ) :
    y.val k + ENNReal.ofReal (t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k) =
      (binToCarEquiv (binDyn0 w t ht (binToCarEquiv.symm y))).val k := by
  have hsum_nn : 0 ≤ t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k :=
    mul_nonneg ht (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (w.rate_pos i).le (by rw [carStep_apply]; split_ifs <;> norm_num))
  rw [← y.ofReal_pos k, ← ENNReal.ofReal_add (y.pos_nonneg k) hsum_nn,
    binToCarEquiv_val_apply, tailSum_binDyn0, tailSum_binToCarEquiv_symm]
  congr 2
  simp only [binCursor_binToCarEquiv_symm, carStep_apply, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

private lemma isCarConfig_carDyn0_aux {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t)
    (y : CarConfig) :
    IsCarConfig (fun k ↦ y.val k +
      ENNReal.ofReal (t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k)) := by
  have heq : (fun k ↦ y.val k +
      ENNReal.ofReal (t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k)) =
      (binToCarEquiv (binDyn0 w t ht (binToCarEquiv.symm y))).val :=
    funext (sum_rate_carStep_eq_binDyn0_tail w t ht y)
  rw [heq]; exact (binToCarEquiv (binDyn0 w t ht (binToCarEquiv.symm y))).property

/-- Single-step car dynamics
$\Psi^{(0)}(t, y) = y + t \sum_{i=1}^N p_i \widehat{e}(\widehat{c}_i(y) + 1)$. -/
noncomputable def carDyn0 {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (y : CarConfig) :
    CarConfig :=
  ⟨fun k ↦ y.val k + ENNReal.ofReal (t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k),
    isCarConfig_carDyn0_aux w t ht y⟩

@[simp, grind =]
theorem carDyn0_val_apply {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (y : CarConfig)
    (k : ℤ) :
    (carDyn0 w t ht y).val k = y.val k +
      ENNReal.ofReal (t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k) := by rfl

/-- Single-step coupling identity $\Psi^{(0)}(t, \Sigma x) = \Sigma(\Phi^{(0)}(t, x))$. -/
@[simp, grind =]
theorem carDyn0_binToCarEquiv {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig) :
    carDyn0 w t ht (binToCarEquiv x) = binToCarEquiv (binDyn0 w t ht x) :=
  CarConfig.ext fun k ↦ by
    rw [carDyn0_val_apply, sum_rate_carStep_eq_binDyn0_tail w t ht (binToCarEquiv x) k,
      Equiv.symm_apply_apply]

@[simp, grind =]
theorem carDyn0_pos_apply {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (y : CarConfig)
    (k : ℤ) :
    (carDyn0 w t ht y).pos k =
      y.pos k + t * ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [carDyn0_binToCarEquiv, binToCarEquiv_pos_apply, binToCarEquiv_pos_apply, tailSum_binDyn0]
  simp only [carCursor_binToCarEquiv, carStep_apply, Finset.sum_filter]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

/-- Road-sign speed formula $\Psi^{(0)}_k(t, y) = y_k + t \cdot q_{\widehat{i}_k(y)}$. -/
theorem carDyn0_pos_eq_pref {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (y : CarConfig)
    (k : ℤ) :
    (carDyn0 w t ht y).pos k = y.pos k + t * w.pref (indexOfSpeedCar w y k) := by
  rw [carDyn0_pos_apply, w.pref_def, prefixRate_def]
  congr 2
  calc
    ∑ i : Fin N, w.rate i * carStep (carCursor w y i + 1) k
      = ∑ i : Fin N with k ≤ carCursor w y i + 1, w.rate i := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [carStep_apply]; split_ifs <;> ring
    _ = ∑ i : Fin N with i.val < indexOfSpeedCar w y k, w.rate i := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_indexOfSpeedCar_iff,
          ← le_carCursor_iff]; omega

@[simp, grind =]
theorem carDyn0_zero {N : ℕ} (w : ParamSpace N) (y : CarConfig) : carDyn0 w 0 le_rfl y = y := by
  ext k; simp

/-- First positive jump time $\widehat{\tau}_1(y)$ at which some car reaches a road sign under
$\Psi^{(0)}$. -/
noncomputable def nextJumpTimeCar1 {N : ℕ} (w : ParamSpace N) (_hN : 0 < N) (y : CarConfig) : ℝ :=
  sInf {t : ℝ | ∃ ht : 0 < t, ∃ (k : ℤ) (i : Fin N), (carDyn0 w t ht.le y).pos k = w.loc i}

/-- Definitional formula for `nextJumpTimeCar1`. -/
theorem nextJumpTimeCar1_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    nextJumpTimeCar1 w hN y =
      sInf {t : ℝ | ∃ ht : 0 < t, ∃ (k : ℤ) (i : Fin N),
        (carDyn0 w t ht.le y).pos k = w.loc i} := by rfl

/-- Reduction of $\widehat{\tau}_1(y)$ to the cars $\widehat{c}_i(y) + 1$ immediately behind each
road sign $i$. -/
theorem nextJumpTimeCar1_eq_sInf_cursor {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    nextJumpTimeCar1 w hN y =
      sInf {t : ℝ | ∃ ht : 0 < t, ∃ i : Fin N,
        (carDyn0 w t ht.le y).pos (carCursor w y i + 1) = w.loc i} := by
  rw [nextJumpTimeCar1_def]
  let S₁ := {t : ℝ | ∃ ht : 0 < t, ∃ (k : ℤ) (i : Fin N), (carDyn0 w t ht.le y).pos k = w.loc i}
  let S₂ := {t : ℝ | ∃ ht : 0 < t, ∃ i : Fin N,
    (carDyn0 w t ht.le y).pos (carCursor w y i + 1) = w.loc i}
  change sInf S₁ = sInf S₂
  have hsub : S₂ ⊆ S₁ := fun _ ⟨ht, i, hi⟩ ↦ ⟨ht, carCursor w y i + 1, i, hi⟩
  have hS₂_ne : S₂.Nonempty := by
    let x := binToCarEquiv.symm y
    have hy : y = binToCarEquiv x := (Equiv.apply_symm_apply _ y).symm
    refine ⟨cursorHitTimeBin w x ⟨0, hN⟩, cursorHitTimeBin_pos w x ⟨0, hN⟩, ⟨0, hN⟩, ?_⟩
    rw [hy, carDyn0_binToCarEquiv, carCursor_binToCarEquiv, binToCarEquiv_pos_apply]
    exact (tailSum_binDyn0_eq_loc_iff w (cursorHitTimeBin_pos w x ⟨0, hN⟩).le x ⟨0, hN⟩).mpr rfl
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ⟨ht, _⟩ ↦ ht.le⟩
  refine le_antisymm (csInf_le_csInf ⟨0, fun _ ⟨ht, _⟩ ↦ ht.le⟩ hS₂_ne hsub) ?_
  refine le_csInf (hS₂_ne.mono hsub) fun t ⟨ht, k, i, hki⟩ ↦ ?_
  have hstep_nn : ∀ (j : Fin N) (m : ℤ), 0 ≤ carStep (carCursor w y j + 1) m := fun j m ↦ by
    rw [carStep_apply]; split_ifs <;> norm_num
  have hgt_ci : carCursor w y i + 1 ≤ k := by
    by_contra hle
    have hk_le : k ≤ carCursor w y i := by omega
    have hloc_le : w.loc i ≤ y.pos k := (le_carCursor_iff w y i).mp hk_le
    have hrate_ge : w.rate i ≤ ∑ j : Fin N, w.rate j * carStep (carCursor w y j + 1) k := by
      have hi_term : w.rate i * carStep (carCursor w y i + 1) k = w.rate i := by
        rw [carStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ _) h, mul_one]
      rw [← hi_term]
      exact Finset.single_le_sum (f := fun j : Fin N ↦ w.rate j * carStep (carCursor w y j + 1) k)
        (fun j _ ↦ mul_nonneg (w.rate_pos j).le (hstep_nn j k)) (Finset.mem_univ i)
    have hpos_gt : w.loc i < (carDyn0 w t ht.le y).pos k := by
      rw [carDyn0_pos_apply]; nlinarith [w.rate_pos i]
    exact hpos_gt.ne' hki
  have hge_succ : w.loc i ≤ (carDyn0 w t ht.le y).pos (carCursor w y i + 1) :=
    hki ▸ (carDyn0 w t ht.le y).pos_antitone hgt_ci
  let R := ∑ j : Fin N, w.rate j * carStep (carCursor w y j + 1) (carCursor w y i + 1)
  have hR_pos : 0 < R := by
    refine lt_of_lt_of_le (w.rate_pos i) ?_
    have hi_term : w.rate i * carStep (carCursor w y i + 1) (carCursor w y i + 1) = w.rate i := by
      rw [carStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_one]
    rw [← hi_term]
    exact Finset.single_le_sum
      (f := fun j : Fin N ↦ w.rate j * carStep (carCursor w y j + 1) (carCursor w y i + 1))
      (fun j _ ↦ mul_nonneg (w.rate_pos j).le (hstep_nn j _)) (Finset.mem_univ i)
  let t' := (w.loc i - y.pos (carCursor w y i + 1)) / R
  have ht'_pos : 0 < t' :=
    div_pos (sub_pos.mpr ((carCursor_lt_iff w y i).mp (lt_add_one _))) hR_pos
  have ht'_mem : t' ∈ S₂ := ⟨ht'_pos, i, by
    rw [carDyn0_pos_apply]; change y.pos _ + t' * R = w.loc i
    dsimp [t']; rw [div_mul_cancel₀ _ hR_pos.ne']; ring⟩
  have ht'_le : t' ≤ t := by
    rw [carDyn0_pos_apply] at hge_succ
    change w.loc i ≤ y.pos _ + t * R at hge_succ
    dsimp [t']; rw [div_le_iff₀ hR_pos]; linarith
  exact (csInf_le hS₂_bdd ht'_mem).trans ht'_le

/-- Coupling identity $\widehat{\tau}_1(\Sigma x) = \tau_1(x)$ for first jump times. -/
@[simp, grind =]
theorem nextJumpTimeCar1_binToCarEquiv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    nextJumpTimeCar1 w hN (binToCarEquiv x) = nextJumpTimeBin1 w hN x := by
  rw [nextJumpTimeCar1_eq_sInf_cursor, nextJumpTimeBin1_def]
  congr 1; ext t
  simp [carDyn0_binToCarEquiv, carCursor_binToCarEquiv]

/-- Strict positivity $0 < \widehat{\tau}_1(y)$ of the first car jump time. -/
theorem nextJumpTimeCar1_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    0 < nextJumpTimeCar1 w hN y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [nextJumpTimeCar1_binToCarEquiv]; exact nextJumpTimeBin1_pos w hN x

/-- Car configuration state $y^{(l)} = \Psi(\widehat{\tau}_l(y), y)$ at the $l$-th jump reset. -/
noncomputable def carStateAtJump {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ℕ → CarConfig → CarConfig
  | 0, y => y
  | l + 1, y =>
    let yl := carStateAtJump w hN l y
    carDyn0 w (nextJumpTimeCar1 w hN yl) (nextJumpTimeCar1_pos w hN yl).le yl

@[simp, grind =]
theorem carStateAtJump_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    carStateAtJump w hN 0 y = y := by rfl

/-- Step recurrence for `carStateAtJump`. -/
theorem carStateAtJump_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (y : CarConfig) :
    carStateAtJump w hN (l + 1) y =
      carDyn0 w (nextJumpTimeCar1 w hN (carStateAtJump w hN l y))
        (nextJumpTimeCar1_pos w hN (carStateAtJump w hN l y)).le
        (carStateAtJump w hN l y) := by rfl

/-- Cumulative car jump times $\widehat{\tau}_l(y)$ ($\widehat{\tau}_0(y) = 0$,
$\widehat{\tau}_{l+1}(y) = \widehat{\tau}_l(y) + \widehat{\tau}_1(y^{(l)})$). -/
noncomputable def jumpTimeCar {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℕ → CarConfig → ℝ
  | 0, _ => 0
  | l + 1, y => jumpTimeCar w hN l y + nextJumpTimeCar1 w hN (carStateAtJump w hN l y)

@[simp, grind =]
theorem jumpTimeCar_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    jumpTimeCar w hN 0 y = 0 := by rfl

/-- Step recurrence for `jumpTimeCar`. -/
theorem jumpTimeCar_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (y : CarConfig) :
    jumpTimeCar w hN (l + 1) y =
      jumpTimeCar w hN l y + nextJumpTimeCar1 w hN (carStateAtJump w hN l y) := by rfl

@[simp, grind =]
theorem carStateAtJump_binToCarEquiv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (x : BinConfig) :
    carStateAtJump w hN l (binToCarEquiv x) = binToCarEquiv (binStateAtJump w hN l x) := by
  induction l with
  | zero => simp only [carStateAtJump_zero, binStateAtJump_zero]
  | succ l ih =>
    simp only [carStateAtJump_succ, binStateAtJump_succ, ih, nextJumpTimeCar1_binToCarEquiv,
      carDyn0_binToCarEquiv]

/-- Coupling identity $\widehat{\tau}_l(\Sigma x) = \tau_l(x)$ for all jump times. -/
@[simp, grind =]
theorem jumpTimeCar_binToCarEquiv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (x : BinConfig) :
    jumpTimeCar w hN l (binToCarEquiv x) = jumpTimeBin w hN l x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [jumpTimeCar_succ, jumpTimeBin_succ, ih, carStateAtJump_binToCarEquiv,
      nextJumpTimeCar1_binToCarEquiv]

/-- Nonnegativity $0 \le \widehat{\tau}_l(y)$ of car jump times. -/
theorem jumpTimeCar_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (y : CarConfig) :
    0 ≤ jumpTimeCar w hN l y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [jumpTimeCar_binToCarEquiv]; exact jumpTimeBin_nonneg w hN l x

/-- Strict monotonicity of `jumpTimeCar` in $l$. -/
theorem strictMono_jumpTimeCar {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    StrictMono (fun l : ℕ ↦ jumpTimeCar w hN l y) := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  simpa [jumpTimeCar_binToCarEquiv] using strictMono_jumpTimeBin w hN x

/-- Divergence $\widehat{\tau}_l(y) \to +\infty$ as $l \to \infty$ for all $y \in \mathcal{C}$. -/
theorem tendsto_jumpTimeCar_atTop {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    Tendsto (fun l : ℕ ↦ jumpTimeCar w hN l y) atTop atTop := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  simpa [jumpTimeCar_binToCarEquiv] using tendsto_jumpTimeBin_atTop w hN x

private lemma exists_lt_jumpTimeCar_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (y : CarConfig) : ∃ l : ℕ, t < jumpTimeCar w hN (l + 1) y := by
  rcases eventually_atTop.mp ((tendsto_atTop.mp (tendsto_jumpTimeCar_atTop w hN y)) (t + 1)) with
    ⟨l, hl⟩
  exact ⟨l, by linarith [hl (l + 1) (Nat.le_succ l)]⟩

private noncomputable def jumpIndexCar {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (y : CarConfig) : ℕ := by classical exact Nat.find (exists_lt_jumpTimeCar_succ w hN t y)

private lemma lt_jumpTimeCar_jumpIndexCar_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (y : CarConfig) : t < jumpTimeCar w hN (jumpIndexCar w hN t y + 1) y := by
  classical exact Nat.find_spec (exists_lt_jumpTimeCar_succ w hN t y)

private lemma jumpTimeCar_jumpIndexCar_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) (y : CarConfig) : jumpTimeCar w hN (jumpIndexCar w hN t y) y ≤ t := by
  classical
  rcases eq_ : jumpIndexCar w hN t y with _ | k
  · simp [ht]
  · have hk : k < jumpIndexCar w hN t y := by omega
    exact not_lt.mp (Nat.find_min (exists_lt_jumpTimeCar_succ w hN t y) hk)

/-- Full car dynamics $\Psi(t, y)$ for all $t \ge 0$, obtained by resetting $\Psi^{(0)}$ at every
car jump time $\widehat{\tau}_l(y)$. -/
noncomputable def carDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (y : CarConfig) : CarConfig :=
  let l := jumpIndexCar w hN t y
  carDyn0 w (t - jumpTimeCar w hN l y) (sub_nonneg.mpr (jumpTimeCar_jumpIndexCar_le w hN ht y))
    (carStateAtJump w hN l y)

/-- Coupling property $\Psi(t, \Sigma x) = \Sigma(\Phi(t, x))$ intertwining the liquid bin and car
dynamics for all $t \ge 0$. -/
@[simp, grind =]
theorem carDyn_binToCarEquiv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (x : BinConfig) :
    carDyn w hN t ht (binToCarEquiv x) = binToCarEquiv (binDyn w hN t ht x) := by
  let l := jumpIndexCar w hN t (binToCarEquiv x)
  have hlo : jumpTimeBin w hN l x ≤ t := by
    simpa [jumpTimeCar_binToCarEquiv] using jumpTimeCar_jumpIndexCar_le w hN ht (binToCarEquiv x)
  have hhi : t ≤ jumpTimeBin w hN (l + 1) x := by
    simpa [jumpTimeCar_binToCarEquiv] using
      (lt_jumpTimeCar_jumpIndexCar_succ w hN t (binToCarEquiv x)).le
  dsimp [carDyn]
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo hhi, carStateAtJump_binToCarEquiv,
    carDyn0_binToCarEquiv]
  congr 3
  exact jumpTimeCar_binToCarEquiv w hN l x

/-- Function-composition form $\Psi(t, \cdot) \circ \Sigma = \Sigma \circ \Phi(t, \cdot)$ of the
liquid-bin/car coupling. -/
theorem carDyn_comp_binToCarEquiv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (fun y ↦ carDyn w hN t ht y) ∘ binToCarEquiv =
      binToCarEquiv ∘ (fun x ↦ binDyn w hN t ht x) :=
  funext (carDyn_binToCarEquiv w hN t ht)

@[simp, grind =]
theorem carDyn_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    carDyn w hN 0 le_rfl y = y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [carDyn_binToCarEquiv, binDyn_zero]

/-- Closed-interval formula for `carDyn` on $[\widehat{\tau}_l(y), \widehat{\tau}_{l+1}(y)]$. -/
theorem carDyn_eq_carDyn0_of_mem_Icc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    {y : CarConfig} {l : ℕ} (hlo : jumpTimeCar w hN l y ≤ t)
    (hhi : t ≤ jumpTimeCar w hN (l + 1) y) :
    carDyn w hN t ht y =
      carDyn0 w (t - jumpTimeCar w hN l y) (sub_nonneg.mpr hlo) (carStateAtJump w hN l y) := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [jumpTimeCar_binToCarEquiv] at hlo hhi
  rw [carDyn_binToCarEquiv, binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo hhi,
    carStateAtJump_binToCarEquiv, carDyn0_binToCarEquiv]
  congr 2; rw [jumpTimeCar_binToCarEquiv]

/-- On $[0, \widehat{\tau}_1(y)]$, `carDyn` agrees with `carDyn0`. -/
theorem carDyn_eq_carDyn0_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    {y : CarConfig} (hle : t ≤ nextJumpTimeCar1 w hN y) :
    carDyn w hN t ht y = carDyn0 w t ht y := by
  have h := carDyn_eq_carDyn0_of_mem_Icc w hN ht (l := 0) (by simp [ht])
    (by rw [jumpTimeCar_succ, jumpTimeCar_zero, carStateAtJump_zero, zero_add]; exact hle)
  simpa using h

@[simp, grind =]
theorem carDyn_jumpTimeCar {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (y : CarConfig)
    (ht : 0 ≤ jumpTimeCar w hN l y := jumpTimeCar_nonneg w hN l y) :
    carDyn w hN (jumpTimeCar w hN l y) ht y = carStateAtJump w hN l y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  simp [carDyn_binToCarEquiv, jumpTimeCar_binToCarEquiv]

/-- Semigroup property $\Psi(s, \Psi(t, y)) = \Psi(t + s, y)$ for all $t, s \ge 0$. -/
theorem carDyn_carDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (y : CarConfig) :
    carDyn w hN s hs (carDyn w hN t ht y) = carDyn w hN (t + s) (add_nonneg ht hs) y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [carDyn_binToCarEquiv, carDyn_binToCarEquiv, binDyn_binDyn, carDyn_binToCarEquiv]

end CarCoupling

/-! ### Car index shift and coupling of first-$a_N$-liquid equivalence -/

section ShiftAndFirstLiquid

private lemma isCarConfig_shiftRight_aux (y : CarConfig) :
    IsCarConfig (fun k : ℤ ↦ y.val (k - 1)) := by
  have heq : (fun k : ℤ ↦ y.val (k - 1)) =
      (binToCarEquiv (shiftBinRight (binToCarEquiv.symm y))).val := by
    ext k
    rw [binToCarEquiv_val_apply, tailSum_shiftBinRight, tailSum_binToCarEquiv_symm, y.ofReal_pos]
  rw [heq]
  exact (binToCarEquiv (shiftBinRight (binToCarEquiv.symm y))).property

/-- Car-index shift assigning car $k$ the former position of car $k - 1$. -/
def shiftCarRight (y : CarConfig) : CarConfig :=
  ⟨fun k ↦ y.val (k - 1), isCarConfig_shiftRight_aux y⟩

/-- Definitional formula for `(shiftCarRight y).val`. -/
theorem shiftCarRight_val (y : CarConfig) : (shiftCarRight y).val = fun k ↦ y.val (k - 1) := by rfl

@[simp, grind =]
theorem shiftCarRight_val_apply (y : CarConfig) (k : ℤ) :
    (shiftCarRight y).val k = y.val (k - 1) := by rfl

@[simp, grind =]
theorem shiftCarRight_pos_apply (y : CarConfig) (k : ℤ) :
    (shiftCarRight y).pos k = y.pos (k - 1) := by rfl

@[simp, grind =]
theorem binToCarEquiv_shiftBinRight (x : BinConfig) :
    binToCarEquiv (shiftBinRight x) = shiftCarRight (binToCarEquiv x) := by
  ext k; simp

@[simp, grind =]
theorem binToCarEquiv_symm_shiftCarRight (y : CarConfig) :
    binToCarEquiv.symm (shiftCarRight y) = shiftBinRight (binToCarEquiv.symm y) := by
  apply binToCarEquiv.injective; simp

@[simp, grind =]
theorem shiftCarRight_front (y : CarConfig) : (shiftCarRight y).front = y.front + 1 := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, binToCarEquiv_front, binToCarEquiv_front, shiftBinRight_front]

@[simp, grind =]
theorem carCursor_shiftCarRight {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) :
    carCursor w (shiftCarRight y) i = carCursor w y i + 1 := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, carCursor_binToCarEquiv, carCursor_binToCarEquiv,
    binCursor_shiftBinRight]

@[simp, grind =]
theorem indexOfSpeedCar_shiftCarRight {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) :
    indexOfSpeedCar w (shiftCarRight y) k = indexOfSpeedCar w y (k - 1) := by
  dsimp [indexOfSpeedCar]; rfl

/-- Single-step car dynamics $\Psi^{(0)}$ commutes with `shiftCarRight`. -/
theorem carDyn0_shiftCarRight {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (y : CarConfig) :
    carDyn0 w t ht (shiftCarRight y) = shiftCarRight (carDyn0 w t ht y) := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, carDyn0_binToCarEquiv, binDyn0_shiftBinRight,
    binToCarEquiv_shiftBinRight, carDyn0_binToCarEquiv]

@[simp, grind =]
theorem nextJumpTimeCar1_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (y : CarConfig) :
    nextJumpTimeCar1 w hN (shiftCarRight y) = nextJumpTimeCar1 w hN y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, nextJumpTimeCar1_binToCarEquiv,
    nextJumpTimeCar1_binToCarEquiv, nextJumpTimeBin1_shiftBinRight]

/-- Car jump-reset states commute with `shiftCarRight`. -/
theorem carStateAtJump_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (y : CarConfig) :
    carStateAtJump w hN l (shiftCarRight y) = shiftCarRight (carStateAtJump w hN l y) := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, carStateAtJump_binToCarEquiv, binStateAtJump_shiftBinRight,
    binToCarEquiv_shiftBinRight, carStateAtJump_binToCarEquiv]

@[simp, grind =]
theorem jumpTimeCar_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (y : CarConfig) : jumpTimeCar w hN l (shiftCarRight y) = jumpTimeCar w hN l y := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, jumpTimeCar_binToCarEquiv, jumpTimeCar_binToCarEquiv,
    jumpTimeBin_shiftBinRight]

/-- Full car dynamics $\Psi$ commutes with `shiftCarRight`. -/
theorem carDyn_shiftCarRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (y : CarConfig) : carDyn w hN t ht (shiftCarRight y) = shiftCarRight (carDyn w hN t ht y) := by
  obtain ⟨x, rfl⟩ := binToCarEquiv.surjective y
  rw [← binToCarEquiv_shiftBinRight, carDyn_binToCarEquiv, binDyn_shiftBinRight,
    binToCarEquiv_shiftBinRight, carDyn_binToCarEquiv]

/-- Two bin configurations agree on their first $a_N$ units of liquid if and only if their coupled
car configurations have identical $a_N$-truncated car positions at every index $k \in \mathbb{Z}$.
-/
theorem firstLiquidEq_iff_min_pos_eq {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₁ x₂ : BinConfig} :
    FirstLiquidEq w hN x₁ x₂ ↔
      ∀ k : ℤ, min ((binToCarEquiv x₁).pos k) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) =
        min ((binToCarEquiv x₂).pos k) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) := by
  simp only [firstLiquidEq_iff_min_tailSum_eq, binToCarEquiv_pos_apply]

/-- Characterization of stationary bin configurations in terms of coupled car positions under
`carDyn`. -/
theorem isStationaryBinConfig_iff_carDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₀ : BinConfig} :
    IsStationaryBinConfig w hN x₀ ↔
      ∃ T : ℝ, ∃ hT : 0 < T, ∀ k : ℤ,
        min ((carDyn w hN T hT.le (binToCarEquiv x₀)).pos k)
            (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) =
          min ((binToCarEquiv x₀).pos (k - 1))
            (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) := by
  simp only [isStationaryBinConfig_iff, firstLiquidEq_iff_min_pos_eq, ← carDyn_binToCarEquiv,
    binToCarEquiv_shiftBinRight, shiftCarRight_pos_apply]

end ShiftAndFirstLiquid

/-! ### Instantaneous car velocities and concrete illustrations (Figures 4 and 5) -/

section CarVelocity

/-- Instantaneous velocity $v_k(y) = q_{\widehat{i}_k(y)}$ of car $k \in \mathbb{Z}$ in
configuration $y \in \mathcal{C}$ under parameters $w \in P^{2N}$. -/
noncomputable def carVelocity {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) : ℝ :=
  w.pref (indexOfSpeedCar w y k)

/-- Definitional formula for `carVelocity`. -/
theorem carVelocity_def {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) :
    carVelocity w y k = w.pref (indexOfSpeedCar w y k) := by rfl

@[simp, grind =]
theorem carVelocity_shiftCarRight {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ) :
    carVelocity w (shiftCarRight y) k = carVelocity w y (k - 1) := by
  simp [carVelocity]

end CarVelocity

section FigureHelpers

private lemma carCursor_eq_iff {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) {c : ℤ} :
    carCursor w y i = c ↔ y.pos (c + 1) < w.loc i ∧ w.loc i ≤ y.pos c := by
  rw [← carCursor_lt_iff, ← le_carCursor_iff]; omega

private lemma indexOfSpeedCar_eq_zero_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y : CarConfig) (k : ℤ) :
    indexOfSpeedCar w y k = 0 ↔ y.pos (k - 1) < w.loc ⟨0, hN⟩ := by
  rw [← not_le, ← lt_indexOfSpeedCar_iff w y k ⟨0, hN⟩]
  exact ⟨fun h0 ↦ by simp [h0], fun hnp ↦ Nat.eq_zero_of_not_pos fun hp ↦ hnp hp⟩

private lemma indexOfSpeedCar_eq_of_bounds {N : ℕ} (w : ParamSpace N) (y : CarConfig) (k : ℤ)
    (i : ℕ) (hi_succ : i + 1 < N)
    (hlo : w.loc ⟨i, Nat.lt_of_succ_lt hi_succ⟩ ≤ y.pos (k - 1))
    (hhi : y.pos (k - 1) < w.loc ⟨i + 1, hi_succ⟩) :
    indexOfSpeedCar w y k = i + 1 := by
  have h1 := (lt_indexOfSpeedCar_iff w y k ⟨i, Nat.lt_of_succ_lt hi_succ⟩).mpr hlo
  have h2 := (lt_indexOfSpeedCar_iff w y k ⟨i + 1, hi_succ⟩).not.mpr (not_le.mpr hhi)
  dsimp at h1 h2; omega

private lemma indexOfSpeedCar_eq_N_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (y : CarConfig) (k : ℤ)
    (hle : w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ≤ y.pos (k - 1)) :
    indexOfSpeedCar w y k = N := by
  have h1 := (lt_indexOfSpeedCar_iff w y k ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩).mpr hle
  have h2 := indexOfSpeedCar_le w y k
  dsimp at h1; omega

private lemma carConfig_front_eq_of {y : CarConfig} {f : ℤ}
    (hf_pos : 0 < y.pos f) (hf_zero : y.pos (f + 1) = 0) : y.front = f := by
  have h1 := (y.pos_pos_iff_le_front f).mp hf_pos
  have h2 := (y.pos_eq_zero_iff_front_lt (f + 1)).mp hf_zero
  omega

private lemma cursorHitTimeBin_symm_eq {N : ℕ} (w : ParamSpace N) (y : CarConfig) (i : Fin N) :
    cursorHitTimeBin w (binToCarEquiv.symm y) i =
      (w.loc i - y.pos (carCursor w y i + 1)) /
        ∑ j : Fin N with carCursor w y i ≤ carCursor w y j, w.rate j := by
  simp [cursorHitTimeBin_def, binCursor_binToCarEquiv_symm, tailSum_binToCarEquiv_symm]

end FigureHelpers

section Figure4Coupling

/-- Parameter point in $P^{6}$ for Figure 4 with step distances
$d = (1, 2/3, 1)$ ($a = (1, 5/3, 8/3)$) and arbitrary positive rates $p : \mathrm{Fin}\,3 \to
\mathbb{R}$. -/
noncomputable def fig4Param (p : Fin 3 → ℝ) (hp : ∀ i : Fin 3, 0 < p i) : ParamSpace 3 :=
  ParamSpace.ofStepRate ![1, 2 / 3, 1] p
    (fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | _ | i <;> [norm_num; norm_num; norm_num; omega]) hp

@[simp] theorem fig4Param_step (p : Fin 3 → ℝ) (hp : ∀ i : Fin 3, 0 < p i) :
    (fig4Param p hp).step = ![1, 2 / 3, 1] := ParamSpace.ofStepRate_step _ _ _ _

@[simp] theorem fig4Param_rate (p : Fin 3 → ℝ) (hp : ∀ i : Fin 3, 0 < p i) :
    (fig4Param p hp).rate = p := ParamSpace.ofStepRate_rate _ _ _ _

/-- Location vector $a = (1, 5/3, 8/3)$ for any `w : ParamSpace 3` with step vector
$d = (1, 2/3, 1)$. -/
theorem loc_eq_of_step_fig4 {w : ParamSpace 3} (hw : w.step = ![1, 2 / 3, 1]) :
    w.loc 0 = 1 ∧ w.loc 1 = 5 / 3 ∧ w.loc 2 = 8 / 3 := by
  have hs0 : w.step 0 = 1 := by simpa using congr_fun hw 0
  have hs1 : w.step 1 = 2 / 3 := by simpa using congr_fun hw 1
  have hs2 : w.step 2 = 1 := by simpa using congr_fun hw 2
  have h0 : w.loc 0 = 1 := by rw [← w.step_zero, hs0]
  have h1 : w.loc 1 = 5 / 3 := by
    have hstep := w.step_succ 0; change w.step 1 = w.loc 1 - w.loc 0 at hstep; linarith
  have h2 : w.loc 2 = 8 / 3 := by
    have hstep := w.step_succ 1; change w.step 2 = w.loc 2 - w.loc 1 at hstep; linarith
  exact ⟨h0, h1, h2⟩

/-- Bin liquid sequence for Figure 4: $x_0 = 2/3$, $x_k = 4/3$
for $k \le -1$, and $x_k = 0$ for $k > 0$. -/
noncomputable def fig4BinSeq (k : ℤ) : ℝ :=
  if 0 < k then 0 else if k = 0 then 2 / 3 else 4 / 3

@[simp] theorem fig4BinSeq_apply (k : ℤ) :
    fig4BinSeq k = if 0 < k then 0 else if k = 0 then 2 / 3 else 4 / 3 := by rfl

private lemma isAdmissibleBinConfig_fig4BinSeq : IsAdmissibleBinConfig fig4BinSeq := by
  have hnn : ∀ k : ℤ, 0 ≤ fig4BinSeq k := fun k ↦ by
    rw [fig4BinSeq_apply]; split_ifs <;> norm_num
  rw [isAdmissibleBinConfig_iff]
  refine ⟨hnn, fun hs ↦ ?_, 0, fun k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (∑' k : ℤ, fig4BinSeq k)
    have hle := hs.sum_le_tsum (Finset.Icc (-(n : ℤ)) (-1)) (fun k _ ↦ hnn k)
    have heq : (∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), fig4BinSeq k) = (n : ℝ) * (4 / 3) := by
      have hcongr : ∀ k ∈ Finset.Icc (-(n : ℤ)) (-1), fig4BinSeq k = 4 / 3 := fun k hk ↦ by
        have hk1 : k ≤ -1 := (Finset.mem_Icc.mp hk).2
        rw [fig4BinSeq_apply, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Int.card_Icc,
        show (-1 : ℤ) + 1 - -(n : ℤ) = (n : ℤ) by omega, Int.toNat_natCast, nsmul_eq_mul]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [fig4BinSeq_apply]; split_ifs <;> [exact ⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩;
      exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩;
      exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩]

/-- Admissible bin configuration $x \in \mathcal{A}$ for Figure 4. -/
noncomputable def fig4BinConfig : BinConfig :=
  ⟨fig4BinSeq, isAdmissibleBinConfig_fig4BinSeq⟩

@[simp] theorem fig4BinConfig_val_apply (k : ℤ) : fig4BinConfig.val k = fig4BinSeq k := by rfl

@[simp] theorem fig4BinConfig_front : fig4BinConfig.front = 0 := by
  refine fig4BinConfig.front_eq_of_forall fun k ↦ ?_
  simp only [fig4BinConfig_val_apply, fig4BinSeq_apply]
  split_ifs <;> [exact ⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩;
    exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩;
    exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩]

/-- Bin liquid values of `fig4BinConfig` matching Figure 4. -/
theorem fig4BinConfig_vals :
    (∀ k : ℤ, 0 < k → fig4BinConfig.val k = 0) ∧
      fig4BinConfig.val 0 = 2 / 3 ∧ fig4BinConfig.val (-1) = 4 / 3 ∧
      fig4BinConfig.val (-2) = 4 / 3 ∧ fig4BinConfig.val (-3) = 4 / 3 :=
  ⟨fun k hk ↦ by simp [fig4BinSeq_apply, hk], by simp [fig4BinSeq_apply],
    by simp [fig4BinSeq_apply], by simp [fig4BinSeq_apply], by simp [fig4BinSeq_apply]⟩

/-- Coupled car positions $y = \Sigma x$ for any bin configuration $x \in \mathcal{A}$ matching
Figure 4. -/
theorem fig4_carPositions_of {x : BinConfig} (hxfront : x.front = 0) (hx0 : x.val 0 = 2 / 3)
    (hx1 : x.val (-1) = 4 / 3) (hx2 : x.val (-2) = 4 / 3) (hx3 : x.val (-3) = 4 / 3) :
    (binToCarEquiv x).front = 0 ∧
      (∀ k : ℤ, 0 < k → (binToCarEquiv x).pos k = 0) ∧
      (binToCarEquiv x).pos 0 = 2 / 3 ∧ (binToCarEquiv x).pos (-1) = 2 ∧
      (binToCarEquiv x).pos (-2) = 10 / 3 ∧ (binToCarEquiv x).pos (-3) = 14 / 3 := by
  have ht1 : tailSum x.val 1 = 0 := x.tailSum_eq_zero_of_front_lt (by omega)
  have ht0 : tailSum x.val 0 = 2 / 3 := by
    rw [x.tailSum_eq_add_succ 0, show (0 : ℤ) + 1 = 1 by rfl, ht1, hx0]; norm_num
  have htm1 : tailSum x.val (-1) = 2 := by
    rw [x.tailSum_eq_add_succ (-1), show (-1 : ℤ) + 1 = 0 by rfl, ht0, hx1]; norm_num
  have htm2 : tailSum x.val (-2) = 10 / 3 := by
    rw [x.tailSum_eq_add_succ (-2), show (-2 : ℤ) + 1 = -1 by rfl, htm1, hx2]; norm_num
  have htm3 : tailSum x.val (-3) = 14 / 3 := by
    rw [x.tailSum_eq_add_succ (-3), show (-3 : ℤ) + 1 = -2 by rfl, htm2, hx3]; norm_num
  refine ⟨by rw [binToCarEquiv_front, hxfront],
    fun k hk ↦ by rw [binToCarEquiv_pos_apply, x.tailSum_eq_zero_of_front_lt (by omega)],
    by rw [binToCarEquiv_pos_apply, ht0], by rw [binToCarEquiv_pos_apply, htm1],
    by rw [binToCarEquiv_pos_apply, htm2], by rw [binToCarEquiv_pos_apply, htm3]⟩

/-- Bin and car cursor locations $c_1 = -1$, $c_2 = -1$, $c_3 = -2$ for Figure 4. -/
theorem fig4_cursors_of {w : ParamSpace 3} (hw : w.step = ![1, 2 / 3, 1]) {x : BinConfig}
    (hxfront : x.front = 0) (hx0 : x.val 0 = 2 / 3) (hx1 : x.val (-1) = 4 / 3)
    (hx2 : x.val (-2) = 4 / 3) (hx3 : x.val (-3) = 4 / 3) :
    (binCursor w x 0 = -1 ∧ binCursor w x 1 = -1 ∧ binCursor w x 2 = -2) ∧
      (carCursor w (binToCarEquiv x) 0 = -1 ∧
        carCursor w (binToCarEquiv x) 1 = -1 ∧ carCursor w (binToCarEquiv x) 2 = -2) := by
  obtain ⟨ha0, ha1, ha2⟩ := loc_eq_of_step_fig4 hw
  obtain ⟨_, _, hy0, hy1, hy2, _⟩ := fig4_carPositions_of hxfront hx0 hx1 hx2 hx3
  have hc0 : carCursor w (binToCarEquiv x) 0 = -1 := by
    rw [carCursor_eq_iff, show (-1 : ℤ) + 1 = 0 by rfl, hy0, hy1, ha0]; norm_num
  have hc1 : carCursor w (binToCarEquiv x) 1 = -1 := by
    rw [carCursor_eq_iff, show (-1 : ℤ) + 1 = 0 by rfl, hy0, hy1, ha1]; norm_num
  have hc2 : carCursor w (binToCarEquiv x) 2 = -2 := by
    rw [carCursor_eq_iff, show (-2 : ℤ) + 1 = -1 by rfl, hy1, hy2, ha2]; norm_num
  exact ⟨⟨by rwa [← carCursor_binToCarEquiv], by rwa [← carCursor_binToCarEquiv],
    by rwa [← carCursor_binToCarEquiv]⟩, hc0, hc1, hc2⟩

/-- Exact car speed indices and velocities ($v_k = 0$ for $k > 0$, $v_0 = q_2$, $v_k = q_3$ for
$k \le -1$, in particular $k \in \{-1, -2, -3\}$) in Figure 4. -/
theorem fig4_carVelocities_of {w : ParamSpace 3} (hw : w.step = ![1, 2 / 3, 1]) {x : BinConfig}
    (hxfront : x.front = 0) (hx0 : x.val 0 = 2 / 3) (hx1 : x.val (-1) = 4 / 3)
    (hx2 : x.val (-2) = 4 / 3) (hx3 : x.val (-3) = 4 / 3) :
    (∀ k : ℤ, 0 < k →
      indexOfSpeedCar w (binToCarEquiv x) k = 0 ∧ carVelocity w (binToCarEquiv x) k = 0) ∧
    (indexOfSpeedCar w (binToCarEquiv x) 0 = 2 ∧
      carVelocity w (binToCarEquiv x) 0 = w.pref 2) ∧
    (∀ k : ℤ, k ≤ -1 →
      indexOfSpeedCar w (binToCarEquiv x) k = 3 ∧
      carVelocity w (binToCarEquiv x) k = w.pref 3) := by
  obtain ⟨ha0, ha1, ha2⟩ := loc_eq_of_step_fig4 hw
  obtain ⟨_, _, hy0, hy1, hy2, _⟩ := fig4_carPositions_of hxfront hx0 hx1 hx2 hx3
  let y := binToCarEquiv x
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · have hlt : y.pos (k - 1) < w.loc ⟨0, Nat.succ_pos 2⟩ := by
      have := y.pos_antitone (show (0 : ℤ) ≤ k - 1 by omega)
      change y.pos (k - 1) < w.loc 0; linarith
    have hidx := (indexOfSpeedCar_eq_zero_iff w (Nat.succ_pos 2) y k).mpr hlt
    exact ⟨hidx, by rw [carVelocity_def, hidx, w.pref_zero]⟩
  · have hidx := indexOfSpeedCar_eq_of_bounds w y 0 1 (by norm_num)
      (by change w.loc 1 ≤ y.pos (-1); linarith) (by change y.pos (-1) < w.loc 2; linarith)
    exact ⟨hidx, by rw [carVelocity_def, hidx]⟩
  · have hle : w.loc ⟨3 - 1, by norm_num⟩ ≤ y.pos (k - 1) := by
      have := y.pos_antitone (show k - 1 ≤ -2 by omega)
      change w.loc 2 ≤ y.pos (k - 1); linarith
    have hidx := indexOfSpeedCar_eq_N_of_le w (Nat.succ_pos 2) y k hle
    exact ⟨hidx, by rw [carVelocity_def, hidx]⟩

/-- Concrete coupled car positions $y = \Sigma(\mathrm{fig4BinConfig})$ matching Figure 4. -/
theorem fig4BinConfig_carPositions :
    (binToCarEquiv fig4BinConfig).front = 0 ∧
      (∀ k : ℤ, 0 < k → (binToCarEquiv fig4BinConfig).pos k = 0) ∧
      (binToCarEquiv fig4BinConfig).pos 0 = 2 / 3 ∧
      (binToCarEquiv fig4BinConfig).pos (-1) = 2 ∧
      (binToCarEquiv fig4BinConfig).pos (-2) = 10 / 3 ∧
      (binToCarEquiv fig4BinConfig).pos (-3) = 14 / 3 :=
  have hv := fig4BinConfig_vals
  fig4_carPositions_of fig4BinConfig_front hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2

/-- Concrete coupled car velocities $v_0 = q_2$, $v_{-1} = v_{-2} = v_{-3} = q_3$ for `fig4Param`
and `fig4BinConfig` in Figure 4. -/
theorem fig4BinConfig_carVelocities (p : Fin 3 → ℝ) (hp : ∀ i : Fin 3, 0 < p i) :
    (∀ k : ℤ, 0 < k → carVelocity (fig4Param p hp) (binToCarEquiv fig4BinConfig) k = 0) ∧
    carVelocity (fig4Param p hp) (binToCarEquiv fig4BinConfig) 0 = (fig4Param p hp).cum 1 ∧
    carVelocity (fig4Param p hp) (binToCarEquiv fig4BinConfig) (-1) = (fig4Param p hp).cum 2 ∧
    carVelocity (fig4Param p hp) (binToCarEquiv fig4BinConfig) (-2) = (fig4Param p hp).cum 2 ∧
    carVelocity (fig4Param p hp) (binToCarEquiv fig4BinConfig) (-3) = (fig4Param p hp).cum 2 := by
  have hv := fig4BinConfig_vals
  obtain ⟨hpos, h0, hneg⟩ := fig4_carVelocities_of (fig4Param_step p hp)
    fig4BinConfig_front hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
  have hq2 := (fig4Param p hp).pref_succ_eq_cum 1
  have hq3 := (fig4Param p hp).pref_succ_eq_cum 2
  exact ⟨fun k hk ↦ (hpos k hk).2, h0.2.trans hq2, (hneg (-1) le_rfl).2.trans hq3,
    (hneg (-2) (by omega)).2.trans hq3, (hneg (-3) (by omega)).2.trans hq3⟩

end Figure4Coupling

section Figure5CarDynamics

/-- Parameter point in $P^{6}$ for Figure 5:
$a = (1, 5/2, 3)$ and $p = (1/2, 3/10, 1/5)$ (so $q = (1/2, 4/5, 1)$). -/
noncomputable def fig5Param : ParamSpace 3 :=
  ⟨(![1, 5 / 2, 3], ![1 / 2, 3 / 10, 1 / 5]),
    mem_paramSpace_iff.mpr
      ⟨fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | _ | i <;> [norm_num; norm_num; norm_num; omega],
        fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
          rw [Fin.lt_def] at hij; dsimp at hij
          rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
            first | omega | norm_num,
        fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | _ | i <;> [norm_num; norm_num; norm_num; omega]⟩⟩

@[simp] theorem fig5Param_loc_zero : fig5Param.loc 0 = 1 := by
  rw [fig5Param, ParamSpace.mk_loc]; norm_num
@[simp] theorem fig5Param_loc_one : fig5Param.loc 1 = 5 / 2 := by
  rw [fig5Param, ParamSpace.mk_loc]; norm_num
@[simp] theorem fig5Param_loc_two : fig5Param.loc 2 = 3 := by
  rw [fig5Param, ParamSpace.mk_loc]; norm_num
@[simp] theorem fig5Param_rate_zero : fig5Param.rate 0 = 1 / 2 := by
  rw [fig5Param, ParamSpace.mk_rate]; norm_num
@[simp] theorem fig5Param_rate_one : fig5Param.rate 1 = 3 / 10 := by
  rw [fig5Param, ParamSpace.mk_rate]; norm_num
@[simp] theorem fig5Param_rate_two : fig5Param.rate 2 = 1 / 5 := by
  rw [fig5Param, ParamSpace.mk_rate]; norm_num
theorem fig5Param_cum_zero : fig5Param.cum 0 = 1 / 2 := by
  rw [ParamSpace.cum_zero, fig5Param_rate_zero]
@[simp] theorem fig5Param_cum_one : fig5Param.cum 1 = 4 / 5 := by
  have h := ParamSpace.cum_mk_succ fig5Param 0 (by decide)
  change fig5Param.cum 1 = fig5Param.cum 0 + fig5Param.rate 1 at h
  rw [h, fig5Param_cum_zero, fig5Param_rate_one]; norm_num
@[simp] theorem fig5Param_cum_two : fig5Param.cum 2 = 1 := by
  have h := ParamSpace.cum_mk_succ fig5Param 1 (by decide)
  change fig5Param.cum 2 = fig5Param.cum 1 + fig5Param.rate 2 at h
  rw [h, fig5Param_cum_one, fig5Param_rate_two]; norm_num
theorem fig5Param_pref_zero : fig5Param.pref 0 = 0 := fig5Param.pref_zero
@[simp] theorem fig5Param_pref_one : fig5Param.pref 1 = 1 / 2 := by
  rw [← fig5Param_cum_zero]; exact fig5Param.pref_succ_eq_cum 0
@[simp] theorem fig5Param_pref_two : fig5Param.pref 2 = 4 / 5 := by
  rw [← fig5Param_cum_one]; exact fig5Param.pref_succ_eq_cum 1
@[simp] theorem fig5Param_pref_three : fig5Param.pref 3 = 1 := by
  rw [← fig5Param_cum_two]; exact fig5Param.pref_succ_eq_cum 2

/-- Initial car position sequence $y^{(0)}$ for Figure 5:
$y^{(0)}_k = 0$ for $k \ge 0$, $y^{(0)}_{-1} = 3/4$, $y^{(0)}_{-2} = 5/4$, $y^{(0)}_{-3} = 3$, and
$y^{(0)}_k = -k$ for $k \le -4$. -/
noncomputable def fig5CarSeq0 (k : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 ≤ k then 0 else if k = -1 then 3 / 4 else if k = -2 then 5 / 4
    else if k = -3 then 3 else (-k : ℝ))

@[simp] theorem fig5CarSeq0_apply (k : ℤ) :
    fig5CarSeq0 k = ENNReal.ofReal (if 0 ≤ k then 0 else if k = -1 then 3 / 4
      else if k = -2 then 5 / 4 else if k = -3 then 3 else (-k : ℝ)) := by rfl

private lemma isCarConfig_fig5CarSeq0 : IsCarConfig fig5CarSeq0 := by
  let r0 : ℤ → ℝ := fun k ↦ if 0 ≤ k then 0 else if k = -1 then 3 / 4
    else if k = -2 then 5 / 4 else if k = -3 then 3 else (-k : ℝ)
  have hr0_nn : ∀ k : ℤ, 0 ≤ r0 k := fun k ↦ by dsimp [r0]; (split_ifs <;> norm_num); omega
  have hr0_lt : ∀ k : ℤ, k ≤ -1 → r0 k < r0 (k - 1) := fun k hk ↦ by
    rcases eq_or_ne k (-1) with rfl | hk1; · norm_num [r0]
    rcases eq_or_ne k (-2) with rfl | hk2; · norm_num [r0]
    rcases eq_or_ne k (-3) with rfl | hk3; · dsimp [r0]; simp; norm_num
    have hkr : (k : ℝ) ≤ -4 := by exact_mod_cast (by omega : k ≤ -4)
    dsimp [r0]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    push_cast; linarith
  refine ⟨-1, fun k hk ↦ by simp [fig5CarSeq0_apply, show 0 ≤ k by omega],
    by simp [fig5CarSeq0_apply],
    fun k hk ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hr0_nn k)).mpr (hr0_lt k hk), ?_⟩
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦
    eventually_atBot.mpr ⟨min (-4) (-(Nat.ceil (r : ℝ) : ℤ) - 1), fun k hk ↦ ?_⟩
  have hk4 : k ≤ -4 := hk.trans (min_le_left _ _)
  have hk_int : (Nat.ceil (r : ℝ) : ℤ) + 1 ≤ -k := by have := hk.trans (min_le_right _ _); omega
  have hcast : ((Nat.ceil (r : ℝ) : ℤ) + 1 : ℝ) ≤ (-k : ℝ) := by exact_mod_cast hk_int
  have hkr : (r : ℝ) < (-k : ℝ) := by push_cast at hcast; linarith [Nat.le_ceil (r : ℝ)]
  rw [fig5CarSeq0_apply, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt r.coe_nonneg hkr)).mpr hkr

/-- Initial car configuration $y^{(0)} \in \mathcal{C}$ for Figure 5. -/
noncomputable def fig5CarConfig0 : CarConfig := ⟨fig5CarSeq0, isCarConfig_fig5CarSeq0⟩

@[simp] theorem fig5CarConfig0_val_apply (k : ℤ) : fig5CarConfig0.val k = fig5CarSeq0 k := by rfl
@[simp] theorem fig5CarConfig0_pos_of_nonneg {k : ℤ} (hk : 0 ≤ k) : fig5CarConfig0.pos k = 0 := by
  rw [CarConfig.pos_def, fig5CarConfig0_val_apply, fig5CarSeq0_apply]; simp [hk]
@[simp] theorem fig5CarConfig0_pos_neg_one : fig5CarConfig0.pos (-1) = 3 / 4 := by
  rw [CarConfig.pos_def, fig5CarConfig0_val_apply, fig5CarSeq0_apply]
  simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
@[simp] theorem fig5CarConfig0_pos_neg_two : fig5CarConfig0.pos (-2) = 5 / 4 := by
  rw [CarConfig.pos_def, fig5CarConfig0_val_apply, fig5CarSeq0_apply]
  simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 4)]
@[simp] theorem fig5CarConfig0_pos_neg_three : fig5CarConfig0.pos (-3) = 3 := by
  rw [CarConfig.pos_def, fig5CarConfig0_val_apply, fig5CarSeq0_apply]; simp
@[simp] theorem fig5CarConfig0_front : fig5CarConfig0.front = -1 :=
  carConfig_front_eq_of (by rw [fig5CarConfig0_pos_neg_one]; norm_num)
    (fig5CarConfig0_pos_of_nonneg le_rfl)

/-- Configuration $y^{(1)} = \Psi(1/2, y^{(0)})$ after $\delta t_1 = 1/2$ in Figure 5. -/
noncomputable def fig5CarConfig1 : CarConfig :=
  carDyn fig5Param (Nat.succ_pos 2) (1 / 2) (by norm_num) fig5CarConfig0

/-- Configuration $y^{(2)} = \Psi(3/4, y^{(1)}) = \Psi(5/4, y^{(0)})$ after $\delta t_2 = 3/4$
in Figure 5. -/
noncomputable def fig5CarConfig2 : CarConfig :=
  carDyn fig5Param (Nat.succ_pos 2) (3 / 4) (by norm_num) fig5CarConfig1

private lemma nextJumpTimeCar1_fig5_of_cursors {y : CarConfig} {c0 c1 : ℤ}
    (hc0 : carCursor fig5Param y 0 = c0) (hc1 : carCursor fig5Param y 1 = c1)
    (hc2 : carCursor fig5Param y 2 = c1) (hlt : c1 < c0) {m : ℝ}
    (hle0 : m ≤ (1 - y.pos (c0 + 1)) / (1 / 2))
    (hle1 : m ≤ 5 / 2 - y.pos (c1 + 1)) (hle2 : m ≤ 3 - y.pos (c1 + 1))
    (heq : m = (1 - y.pos (c0 + 1)) / (1 / 2) ∨ m = 5 / 2 - y.pos (c1 + 1) ∨
      m = 3 - y.pos (c1 + 1)) :
    nextJumpTimeCar1 fig5Param (Nat.succ_pos 2) y = m := by
  let x := binToCarEquiv.symm y
  have hy : y = binToCarEquiv x := (Equiv.apply_symm_apply binToCarEquiv y).symm
  have hsum : fig5Param.rate 0 + fig5Param.rate 1 + fig5Param.rate 2 = 1 := by
    rw [fig5Param_rate_zero, fig5Param_rate_one, fig5Param_rate_two]; norm_num
  have hlt1 : carCursor fig5Param y 1 < carCursor fig5Param y 0 := by rw [hc0, hc1]; exact hlt
  have hlt2 : carCursor fig5Param y 2 < carCursor fig5Param y 0 := by rw [hc0, hc2]; exact hlt
  have hf0 : ({j : Fin 3 | carCursor fig5Param y 0 ≤ carCursor fig5Param y j} :
      Finset (Fin 3)) = {0} := by
    ext ⟨j, hj⟩; rcases j with _ | _ | _ | j
    · change (0 : Fin 3) ∈ _ ↔ (0 : Fin 3) ∈ ({0} : Finset (Fin 3)); simp
    · change (1 : Fin 3) ∈ _ ↔ (1 : Fin 3) ∈ ({0} : Finset (Fin 3)); simp [not_le.mpr hlt1]
    · change (2 : Fin 3) ∈ _ ↔ (2 : Fin 3) ∈ ({0} : Finset (Fin 3)); simp [not_le.mpr hlt2]
    · omega
  have hf1 : ({j : Fin 3 | carCursor fig5Param y 1 ≤ carCursor fig5Param y j} :
      Finset (Fin 3)) = Finset.univ := Finset.filter_eq_self.mpr fun ⟨j, hj⟩ _ ↦ by
    rcases j with _ | _ | _ | j <;> first | exact hlt1.le | exact le_rfl |
      (change carCursor fig5Param y 1 ≤ carCursor fig5Param y 2; rw [hc1, hc2]) | omega
  have hf2 : ({j : Fin 3 | carCursor fig5Param y 2 ≤ carCursor fig5Param y j} :
      Finset (Fin 3)) = Finset.univ := Finset.filter_eq_self.mpr fun ⟨j, hj⟩ _ ↦ by
    rcases j with _ | _ | _ | j <;> first | exact hlt2.le | exact le_rfl |
      (change carCursor fig5Param y 2 ≤ carCursor fig5Param y 1; rw [hc1, hc2]) | omega
  have h0 : cursorHitTimeBin fig5Param x 0 = (1 - y.pos (c0 + 1)) / (1 / 2) := by
    rw [cursorHitTimeBin_symm_eq, hf0, Finset.sum_singleton, hc0, fig5Param_loc_zero,
      fig5Param_rate_zero]
  have h1 : cursorHitTimeBin fig5Param x 1 = 5 / 2 - y.pos (c1 + 1) := by
    rw [cursorHitTimeBin_symm_eq, hf1, hc1, fig5Param_loc_one, Fin.sum_univ_three, hsum, div_one]
  have h2 : cursorHitTimeBin fig5Param x 2 = 3 - y.pos (c1 + 1) := by
    rw [cursorHitTimeBin_symm_eq, hf2, hc2, fig5Param_loc_two, Fin.sum_univ_three, hsum, div_one]
  rw [hy, nextJumpTimeCar1_binToCarEquiv]
  refine le_antisymm ?_ ?_
  · rcases heq with rfl | rfl | rfl
    · exact (nextJumpTimeBin1_le_cursorHitTimeBin fig5Param (Nat.succ_pos 2) x 0).trans_eq h0
    · exact (nextJumpTimeBin1_le_cursorHitTimeBin fig5Param (Nat.succ_pos 2) x 1).trans_eq h1
    · exact (nextJumpTimeBin1_le_cursorHitTimeBin fig5Param (Nat.succ_pos 2) x 2).trans_eq h2
  · obtain ⟨⟨i, hi⟩, hi_eq⟩ :=
      exists_cursorHitTimeBin_eq_nextJumpTimeBin1 fig5Param (Nat.succ_pos 2) x
    rw [← hi_eq]; rcases i with _ | _ | _ | i <;> first
      | (change m ≤ cursorHitTimeBin fig5Param x 0; linarith)
      | (change m ≤ cursorHitTimeBin fig5Param x 1; linarith)
      | (change m ≤ cursorHitTimeBin fig5Param x 2; linarith)
      | omega

private lemma fig5_vel_zero {y : CarConfig} {k : ℤ} (h : y.pos (k - 1) < 1) :
    indexOfSpeedCar fig5Param y k = 0 ∧ carVelocity fig5Param y k = 0 := by
  have hlt : y.pos (k - 1) < fig5Param.loc ⟨0, Nat.succ_pos 2⟩ := by
    change y.pos (k - 1) < fig5Param.loc 0; linarith [fig5Param_loc_zero]
  have hidx := (indexOfSpeedCar_eq_zero_iff fig5Param (Nat.succ_pos 2) y k).mpr hlt
  exact ⟨hidx, by rw [carVelocity_def, hidx, fig5Param_pref_zero]⟩

private lemma fig5_vel_one {y : CarConfig} {k : ℤ}
    (hlo : 1 ≤ y.pos (k - 1)) (hhi : y.pos (k - 1) < 5 / 2) :
    indexOfSpeedCar fig5Param y k = 1 ∧ carVelocity fig5Param y k = 1 / 2 := by
  have hidx := indexOfSpeedCar_eq_of_bounds fig5Param y k 0 (by norm_num)
    (by change fig5Param.loc 0 ≤ y.pos (k - 1); linarith [fig5Param_loc_zero])
    (by change y.pos (k - 1) < fig5Param.loc 1; linarith [fig5Param_loc_one])
  exact ⟨hidx, by rw [carVelocity_def, hidx, fig5Param_pref_one]⟩

private lemma fig5_vel_two {y : CarConfig} {k : ℤ}
    (hlo : 5 / 2 ≤ y.pos (k - 1)) (hhi : y.pos (k - 1) < 3) :
    indexOfSpeedCar fig5Param y k = 2 ∧ carVelocity fig5Param y k = 4 / 5 := by
  have hidx := indexOfSpeedCar_eq_of_bounds fig5Param y k 1 (by norm_num)
    (by change fig5Param.loc 1 ≤ y.pos (k - 1); linarith [fig5Param_loc_one])
    (by change y.pos (k - 1) < fig5Param.loc 2; linarith [fig5Param_loc_two])
  exact ⟨hidx, by rw [carVelocity_def, hidx, fig5Param_pref_two]⟩

private lemma fig5_vel_three {y : CarConfig} {k : ℤ} (hlo : 3 ≤ y.pos (k - 1)) :
    indexOfSpeedCar fig5Param y k = 3 ∧ carVelocity fig5Param y k = 1 := by
  have hidx := indexOfSpeedCar_eq_N_of_le fig5Param (Nat.succ_pos 2) y k
    (by change fig5Param.loc 2 ≤ y.pos (k - 1); linarith [fig5Param_loc_two])
  exact ⟨hidx, by rw [carVelocity_def, hidx, fig5Param_pref_three]⟩

/-- Car cursors and velocities at the initial Figure 5 state for any $y_0 \in \mathcal{C}$ with
$y_0(-1) = 3/4$, $y_0(-2) = 5/4$, $y_0(-3) = 3$. -/
theorem fig5_init_cursors_and_velocities_of {y₀ : CarConfig}
    (hy1 : y₀.pos (-1) = 3 / 4) (hy2 : y₀.pos (-2) = 5 / 4) (hy3 : y₀.pos (-3) = 3) :
    (carCursor fig5Param y₀ 0 = -2 ∧
      carCursor fig5Param y₀ 1 = -3 ∧ carCursor fig5Param y₀ 2 = -3) ∧
    (∀ k : ℤ, 0 ≤ k → indexOfSpeedCar fig5Param y₀ k = 0 ∧ carVelocity fig5Param y₀ k = 0) ∧
    (indexOfSpeedCar fig5Param y₀ (-1) = 1 ∧ carVelocity fig5Param y₀ (-1) = 1 / 2) ∧
    (∀ k : ℤ, k ≤ -2 → indexOfSpeedCar fig5Param y₀ k = 3 ∧ carVelocity fig5Param y₀ k = 1) := by
  have hc0 : carCursor fig5Param y₀ 0 = -2 := by
    rw [carCursor_eq_iff, show (-2 : ℤ) + 1 = -1 by rfl, hy1, hy2, fig5Param_loc_zero]; norm_num
  have hc1 : carCursor fig5Param y₀ 1 = -3 := by
    rw [carCursor_eq_iff, show (-3 : ℤ) + 1 = -2 by rfl, hy2, hy3, fig5Param_loc_one]; norm_num
  have hc2 : carCursor fig5Param y₀ 2 = -3 := by
    rw [carCursor_eq_iff, show (-3 : ℤ) + 1 = -2 by rfl, hy2, hy3, fig5Param_loc_two]; norm_num
  refine ⟨⟨hc0, hc1, hc2⟩,
    fun k hk ↦ fig5_vel_zero (by linarith [y₀.pos_antitone (show (-1 : ℤ) ≤ k - 1 by omega), hy1]),
    fig5_vel_one (by rw [show (-1 : ℤ) - 1 = -2 by rfl, hy2]; norm_num)
      (by rw [show (-1 : ℤ) - 1 = -2 by rfl, hy2]; norm_num),
    fun k hk ↦ fig5_vel_three (by linarith [y₀.pos_antitone (show k - 1 ≤ -3 by omega), hy3])⟩

/-- First positive jump time $\widehat{\tau}_1(y_0) = 1/2$ for Figure 5. -/
theorem nextJumpTimeCar1_fig5_of {y₀ : CarConfig}
    (hy1 : y₀.pos (-1) = 3 / 4) (hy2 : y₀.pos (-2) = 5 / 4) (hy3 : y₀.pos (-3) = 3) :
    nextJumpTimeCar1 fig5Param (Nat.succ_pos 2) y₀ = 1 / 2 := by
  obtain ⟨⟨hc0, hc1, hc2⟩, _⟩ := fig5_init_cursors_and_velocities_of hy1 hy2 hy3
  refine nextJumpTimeCar1_fig5_of_cursors hc0 hc1 hc2 (by omega)
    (by rw [show (-2 : ℤ) + 1 = -1 by rfl, hy1]; norm_num)
    (by rw [show (-3 : ℤ) + 1 = -2 by rfl, hy2]; norm_num)
    (by rw [show (-3 : ℤ) + 1 = -2 by rfl, hy2]; norm_num)
    (Or.inl (by rw [show (-2 : ℤ) + 1 = -1 by rfl, hy1]; norm_num))

/-- After $\delta t_1 = 1/2$ in Figure 5, car $-1$ reaches $a_1 = 1$,
cars $-2$ and $-3$ reach $7/4$ and $7/2$, the front remains at $-1$, car $0$ jumps in velocity to
$q_1 = 1/2$, and $\widehat{\tau}_1(y_1) = 3/4$. -/
theorem fig5_step1_of {y₀ : CarConfig} (hyfront : y₀.front = -1)
    (hy1 : y₀.pos (-1) = 3 / 4) (hy2 : y₀.pos (-2) = 5 / 4) (hy3 : y₀.pos (-3) = 3) :
    let y₁ := carDyn fig5Param (Nat.succ_pos 2) (1 / 2) (by norm_num) y₀
    y₁ = carStateAtJump fig5Param (Nat.succ_pos 2) 1 y₀ ∧
      jumpTimeCar fig5Param (Nat.succ_pos 2) 1 y₀ = 1 / 2 ∧
      y₁.front = -1 ∧ (∀ k : ℤ, 0 ≤ k → y₁.pos k = 0) ∧
      y₁.pos (-1) = 1 ∧ y₁.pos (-2) = 7 / 4 ∧ y₁.pos (-3) = 7 / 2 ∧
      (carCursor fig5Param y₁ 0 = -1 ∧
        carCursor fig5Param y₁ 1 = -3 ∧ carCursor fig5Param y₁ 2 = -3) ∧
      (∀ k : ℤ, 1 ≤ k → indexOfSpeedCar fig5Param y₁ k = 0 ∧ carVelocity fig5Param y₁ k = 0) ∧
      (indexOfSpeedCar fig5Param y₁ 0 = 1 ∧ carVelocity fig5Param y₁ 0 = 1 / 2) ∧
      (indexOfSpeedCar fig5Param y₁ (-1) = 1 ∧ carVelocity fig5Param y₁ (-1) = 1 / 2) ∧
      (∀ k : ℤ, k ≤ -2 →
        indexOfSpeedCar fig5Param y₁ k = 3 ∧ carVelocity fig5Param y₁ k = 1) ∧
      nextJumpTimeCar1 fig5Param (Nat.succ_pos 2) y₁ = 3 / 4 := by
  let y₁ := carDyn fig5Param (Nat.succ_pos 2) (1 / 2) (by norm_num) y₀
  have htau := nextJumpTimeCar1_fig5_of hy1 hy2 hy3
  have hd : y₁ = carDyn0 fig5Param (1 / 2) (by norm_num) y₀ :=
    carDyn_eq_carDyn0_of_le fig5Param (Nat.succ_pos 2) (by norm_num) htau.symm.le
  have hjmp : y₁ = carStateAtJump fig5Param (Nat.succ_pos 2) 1 y₀ := by
    rw [carStateAtJump_succ, carStateAtJump_zero, hd]; simp only [htau]
  have hjt : jumpTimeCar fig5Param (Nat.succ_pos 2) 1 y₀ = 1 / 2 := by
    rw [jumpTimeCar_succ, jumpTimeCar_zero, carStateAtJump_zero, zero_add, htau]
  obtain ⟨_, hk0, hkm1, hkle⟩ := fig5_init_cursors_and_velocities_of hy1 hy2 hy3
  have h0 : ∀ k : ℤ, 0 ≤ k → y₁.pos k = 0 := fun k hk ↦ by
    rw [hd, carDyn0_pos_eq_pref, (hk0 k hk).1, fig5Param_pref_zero,
      y₀.pos_eq_zero_of_front_lt (by omega)]; norm_num
  have h1 : y₁.pos (-1) = 1 := by
    rw [hd, carDyn0_pos_eq_pref, hkm1.1, fig5Param_pref_one, hy1]; norm_num
  have h2 : y₁.pos (-2) = 7 / 4 := by
    rw [hd, carDyn0_pos_eq_pref, (hkle (-2) le_rfl).1, fig5Param_pref_three, hy2]; norm_num
  have h3 : y₁.pos (-3) = 7 / 2 := by
    rw [hd, carDyn0_pos_eq_pref, (hkle (-3) (by omega)).1, fig5Param_pref_three, hy3]; norm_num
  have hc0 : carCursor fig5Param y₁ 0 = -1 := by
    rw [carCursor_eq_iff, show (-1 : ℤ) + 1 = 0 by rfl, h0 0 le_rfl, h1, fig5Param_loc_zero]
    norm_num
  have hc1 : carCursor fig5Param y₁ 1 = -3 := by
    rw [carCursor_eq_iff, show (-3 : ℤ) + 1 = -2 by rfl, h2, h3, fig5Param_loc_one]; norm_num
  have hc2 : carCursor fig5Param y₁ 2 = -3 := by
    rw [carCursor_eq_iff, show (-3 : ℤ) + 1 = -2 by rfl, h2, h3, fig5Param_loc_two]; norm_num
  have htau1 : nextJumpTimeCar1 fig5Param (Nat.succ_pos 2) y₁ = 3 / 4 := by
    refine nextJumpTimeCar1_fig5_of_cursors hc0 hc1 hc2 (by omega)
      (by rw [show (-1 : ℤ) + 1 = 0 by rfl, h0 0 le_rfl]; norm_num)
      (by rw [show (-3 : ℤ) + 1 = -2 by rfl, h2]; norm_num)
      (by rw [show (-3 : ℤ) + 1 = -2 by rfl, h2]; norm_num)
      (Or.inr (Or.inl (by rw [show (-3 : ℤ) + 1 = -2 by rfl, h2]; norm_num)))
  exact ⟨hjmp, hjt, carConfig_front_eq_of (by rw [h1]; norm_num) (h0 0 le_rfl), h0, h1, h2, h3,
    ⟨hc0, hc1, hc2⟩, fun k hk ↦ fig5_vel_zero (by rw [h0 (k - 1) (by omega)]; norm_num),
    fig5_vel_one (by rw [show (0 : ℤ) - 1 = -1 by rfl, h1])
      (by rw [show (0 : ℤ) - 1 = -1 by rfl, h1]; norm_num),
    fig5_vel_one (by rw [show (-1 : ℤ) - 1 = -2 by rfl, h2]; norm_num)
      (by rw [show (-1 : ℤ) - 1 = -2 by rfl, h2]; norm_num),
    fun k hk ↦ fig5_vel_three (by linarith [y₁.pos_antitone (show k - 1 ≤ -3 by omega), h3]),
    htau1⟩

/-- After an additional $\delta t_2 = 3/4$ (total time $5/4$) in Figure 5,
car $-2$ reaches $a_2 = 5/2$, car positions become $y_0 = 3/8$, $y_{-1} = 11/8$, $y_{-2} = 5/2$,
$y_{-3} = 17/4$, the front advances to $0$, and car $-1$ jumps in velocity to $q_2 = 4/5$. -/
theorem fig5_step2_of {y₀ : CarConfig} (hyfront : y₀.front = -1)
    (hy1 : y₀.pos (-1) = 3 / 4) (hy2 : y₀.pos (-2) = 5 / 4) (hy3 : y₀.pos (-3) = 3) :
    let y₁ := carDyn fig5Param (Nat.succ_pos 2) (1 / 2) (by norm_num) y₀
    let y₂ := carDyn fig5Param (Nat.succ_pos 2) (3 / 4) (by norm_num) y₁
    y₂ = carDyn fig5Param (Nat.succ_pos 2) (5 / 4) (by norm_num) y₀ ∧
      y₂ = carStateAtJump fig5Param (Nat.succ_pos 2) 2 y₀ ∧
      jumpTimeCar fig5Param (Nat.succ_pos 2) 2 y₀ = 5 / 4 ∧ y₂.front = 0 ∧
      (∀ k : ℤ, 1 ≤ k → y₂.pos k = 0) ∧ y₂.pos 0 = 3 / 8 ∧
      y₂.pos (-1) = 11 / 8 ∧ y₂.pos (-2) = 5 / 2 ∧ y₂.pos (-3) = 17 / 4 ∧
      (carCursor fig5Param y₂ 0 = -1 ∧
        carCursor fig5Param y₂ 1 = -2 ∧ carCursor fig5Param y₂ 2 = -3) ∧
      (∀ k : ℤ, 1 ≤ k → indexOfSpeedCar fig5Param y₂ k = 0 ∧ carVelocity fig5Param y₂ k = 0) ∧
      (indexOfSpeedCar fig5Param y₂ 0 = 1 ∧ carVelocity fig5Param y₂ 0 = 1 / 2) ∧
      (indexOfSpeedCar fig5Param y₂ (-1) = 2 ∧ carVelocity fig5Param y₂ (-1) = 4 / 5) ∧
      (∀ k : ℤ, k ≤ -2 →
        indexOfSpeedCar fig5Param y₂ k = 3 ∧ carVelocity fig5Param y₂ k = 1) := by
  let y₁ := carDyn fig5Param (Nat.succ_pos 2) (1 / 2) (by norm_num) y₀
  let y₂ := carDyn fig5Param (Nat.succ_pos 2) (3 / 4) (by norm_num) y₁
  obtain ⟨hjmp1, hjt1, _, hy1_0, hy1_m1, hy1_m2, hy1_m3, _, hk_pos, hk0, hkm1, hkle, htau1⟩ :=
    fig5_step1_of hyfront hy1 hy2 hy3
  have hy₂_d0 : y₂ = carDyn0 fig5Param (3 / 4) (by norm_num) y₁ :=
    carDyn_eq_carDyn0_of_le fig5Param (Nat.succ_pos 2) (by norm_num) htau1.symm.le
  have htot : y₂ = carDyn fig5Param (Nat.succ_pos 2) (5 / 4) (by norm_num) y₀ := by
    have hadd : (1 / 2 : ℝ) + 3 / 4 = 5 / 4 := by norm_num
    dsimp only [y₂, y₁]; simp only [carDyn_carDyn, hadd]
  have hjmp2 : y₂ = carStateAtJump fig5Param (Nat.succ_pos 2) 2 y₀ := by
    rw [carStateAtJump_succ, ← hjmp1, hy₂_d0]; simp only [htau1]; rfl
  have hjt2 : jumpTimeCar fig5Param (Nat.succ_pos 2) 2 y₀ = 5 / 4 := by
    rw [jumpTimeCar_succ, hjt1, ← hjmp1, htau1]; norm_num
  have hstep (k : ℤ) : y₂.pos k =
      y₁.pos k + 3 / 4 * fig5Param.pref (indexOfSpeedCar fig5Param y₁ k) := by
    rw [hy₂_d0, carDyn0_pos_eq_pref]
  have hpos : ∀ k : ℤ, 1 ≤ k → y₂.pos k = 0 := fun k hk ↦ by
    rw [hstep, (hk_pos k hk).1, fig5Param_pref_zero, hy1_0 k (by omega)]; norm_num
  have h0 : y₂.pos 0 = 3 / 8 := by
    rw [hstep, hk0.1, fig5Param_pref_one, hy1_0 0 le_rfl]; norm_num
  have hm1 : y₂.pos (-1) = 11 / 8 := by
    rw [hstep, hkm1.1, fig5Param_pref_one, hy1_m1]; norm_num
  have hm2 : y₂.pos (-2) = 5 / 2 := by
    rw [hstep, (hkle (-2) le_rfl).1, fig5Param_pref_three, hy1_m2]; norm_num
  have hm3 : y₂.pos (-3) = 17 / 4 := by
    rw [hstep, (hkle (-3) (by omega)).1, fig5Param_pref_three, hy1_m3]; norm_num
  have hc0 : carCursor fig5Param y₂ 0 = -1 := by
    rw [carCursor_eq_iff, show (-1 : ℤ) + 1 = 0 by rfl, h0, hm1, fig5Param_loc_zero]; norm_num
  have hc1 : carCursor fig5Param y₂ 1 = -2 := by
    rw [carCursor_eq_iff, show (-2 : ℤ) + 1 = -1 by rfl, hm1, hm2, fig5Param_loc_one]; norm_num
  have hc2 : carCursor fig5Param y₂ 2 = -3 := by
    rw [carCursor_eq_iff, show (-3 : ℤ) + 1 = -2 by rfl, hm2, hm3, fig5Param_loc_two]; norm_num
  exact ⟨htot, hjmp2, hjt2, carConfig_front_eq_of (by rw [h0]; norm_num) (hpos 1 le_rfl),
    hpos, h0, hm1, hm2, hm3, ⟨hc0, hc1, hc2⟩,
    fun k hk ↦ fig5_vel_zero (by linarith [y₂.pos_antitone (show (0 : ℤ) ≤ k - 1 by omega), h0]),
    fig5_vel_one (by rw [show (0 : ℤ) - 1 = -1 by rfl, hm1]; norm_num)
      (by rw [show (0 : ℤ) - 1 = -1 by rfl, hm1]; norm_num),
    fig5_vel_two (by rw [show (-1 : ℤ) - 1 = -2 by rfl, hm2])
      (by rw [show (-1 : ℤ) - 1 = -2 by rfl, hm2]; norm_num),
    fun k hk ↦ fig5_vel_three (by linarith [y₂.pos_antitone (show k - 1 ≤ -3 by omega), hm3])⟩

/-- First positive jump time $\widehat{\tau}_1(\mathrm{fig5CarConfig0}) = 1/2$ in Figure 5. -/
theorem nextJumpTimeCar1_fig5CarConfig0 :
    nextJumpTimeCar1 fig5Param (Nat.succ_pos 2) fig5CarConfig0 = 1 / 2 :=
  nextJumpTimeCar1_fig5_of fig5CarConfig0_pos_neg_one
    fig5CarConfig0_pos_neg_two fig5CarConfig0_pos_neg_three

/-- First positive jump time $\widehat{\tau}_1(\mathrm{fig5CarConfig1}) = 3/4$ in Figure 5. -/
theorem nextJumpTimeCar1_fig5CarConfig1 :
    nextJumpTimeCar1 fig5Param (Nat.succ_pos 2) fig5CarConfig1 = 3 / 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htau⟩ :=
    fig5_step1_of fig5CarConfig0_front fig5CarConfig0_pos_neg_one
      fig5CarConfig0_pos_neg_two fig5CarConfig0_pos_neg_three
  exact htau

/-- Exact positions and velocities of `fig5CarConfig1` after $\delta t_1 = 1/2$ in Figure 5. -/
theorem fig5CarConfig1_positions_and_velocities :
    fig5CarConfig1.front = -1 ∧ (∀ k : ℤ, 0 ≤ k → fig5CarConfig1.pos k = 0) ∧
      fig5CarConfig1.pos (-1) = 1 ∧ fig5CarConfig1.pos (-2) = 7 / 4 ∧
      fig5CarConfig1.pos (-3) = 7 / 2 ∧
      carVelocity fig5Param fig5CarConfig1 0 = fig5Param.pref 1 ∧
      carVelocity fig5Param fig5CarConfig1 (-1) = fig5Param.pref 1 ∧
      carVelocity fig5Param fig5CarConfig1 (-2) = fig5Param.pref 3 ∧
      carVelocity fig5Param fig5CarConfig1 (-3) = fig5Param.pref 3 := by
  obtain ⟨_, _, hf, h0, h1, h2, h3, _, _, hv0, hvm1, hvle, _⟩ :=
    fig5_step1_of fig5CarConfig0_front fig5CarConfig0_pos_neg_one
      fig5CarConfig0_pos_neg_two fig5CarConfig0_pos_neg_three
  exact ⟨hf, h0, h1, h2, h3, hv0.2.trans fig5Param_pref_one.symm,
    hvm1.2.trans fig5Param_pref_one.symm,
    (hvle (-2) le_rfl).2.trans fig5Param_pref_three.symm,
    (hvle (-3) (by omega)).2.trans fig5Param_pref_three.symm⟩

/-- Exact positions, front advancement, and velocities of `fig5CarConfig2` after $\delta t_2 = 3/4$
(total time $5/4$) in Figure 5. -/
theorem fig5CarConfig2_positions_and_velocities :
    fig5CarConfig2 = carDyn fig5Param (Nat.succ_pos 2) (5 / 4) (by norm_num) fig5CarConfig0 ∧
      fig5CarConfig2.front = 0 ∧ (∀ k : ℤ, 1 ≤ k → fig5CarConfig2.pos k = 0) ∧
      fig5CarConfig2.pos 0 = 3 / 8 ∧ fig5CarConfig2.pos (-1) = 11 / 8 ∧
      fig5CarConfig2.pos (-2) = 5 / 2 ∧ fig5CarConfig2.pos (-3) = 17 / 4 ∧
      carVelocity fig5Param fig5CarConfig2 0 = fig5Param.pref 1 ∧
      carVelocity fig5Param fig5CarConfig2 (-1) = fig5Param.pref 2 ∧
      carVelocity fig5Param fig5CarConfig2 (-2) = fig5Param.pref 3 ∧
      carVelocity fig5Param fig5CarConfig2 (-3) = fig5Param.pref 3 := by
  obtain ⟨htot, _, _, hf, hpos, h0, h1, h2, h3, _, _, hv0, hvm1, hvle⟩ :=
    fig5_step2_of fig5CarConfig0_front fig5CarConfig0_pos_neg_one
      fig5CarConfig0_pos_neg_two fig5CarConfig0_pos_neg_three
  exact ⟨htot, hf, hpos, h0, h1, h2, h3, hv0.2.trans fig5Param_pref_one.symm,
    hvm1.2.trans fig5Param_pref_two.symm,
    (hvle (-2) le_rfl).2.trans fig5Param_pref_three.symm,
    (hvle (-3) (by omega)).2.trans fig5Param_pref_three.symm⟩

end Figure5CarDynamics

end Papers.arxiv_2504_00301

end
