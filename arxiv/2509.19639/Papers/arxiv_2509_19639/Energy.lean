module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.Emissions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Consumption, Coercivity, Bi-Objective Maps, and Example 6.1 Rates (`arXiv:2509.19639v2`)

Formalization of Section 5.2 (lines 651–668), the bi-objective vector maps of Section 6
(`\eqref{modelmop1}`, `\eqref{modelmop2}`), and the Example 6.1 benchmark rate
configurations of Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective
Reverse Logistics* (`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`):
- Production and remanufacturing energy consumption (`prodEnergy`, `remanEnergy`) and total annual
  energy cost `energyCost`.
- Strict lot-size–energy monotonicity (`strictMonoOn_prodEnergy_qp`, `strictMonoOn_remanEnergy_qr`).
- Uniform positive linear lower bound on `energyCost` over `par.feasibleSet` across the full range
  `0 < r ≤ 1`, boundedness and compactness of energy sublevel sets, and attainment of a global
  minimizer `exists_isMinOn_energyCost`.
- Bi-objective maps `ghgBiObj` and `energyBiObj`, and Example 6.1 benchmark configurations
  `example2Rates` and `example2EnvRates`.

## Main declarations

- `Papers.arxiv_2509_19639.prodEnergy`, `Papers.arxiv_2509_19639.remanEnergy`,
  `Papers.arxiv_2509_19639.energyCost`,
  `Papers.arxiv_2509_19639.energyCost_pos`,
  `Papers.arxiv_2509_19639.strictMonoOn_prodEnergy_qp`,
  `Papers.arxiv_2509_19639.strictMonoOn_remanEnergy_qr`.
- `Papers.arxiv_2509_19639.exists_pos_energyCost_linear_lower_bound_feasibleSet`,
  `Papers.arxiv_2509_19639.isBounded_energySublevel_feasibleSet`,
  `Papers.arxiv_2509_19639.finite_intTuples_energySublevel_feasibleSet`,
  `Papers.arxiv_2509_19639.isCompact_energySublevel_feasibleSet`,
  `Papers.arxiv_2509_19639.exists_isMinOn_energyCost`.
- `Papers.arxiv_2509_19639.ghgBiObj`, `Papers.arxiv_2509_19639.energyBiObj`,
  `Papers.arxiv_2509_19639.continuous_ghgBiObj_setQuality`,
  `Papers.arxiv_2509_19639.continuous_energyBiObj_setQuality`.
- `Papers.arxiv_2509_19639.example2Rates`, `Papers.arxiv_2509_19639.example2EnvRates`,
  `Papers.arxiv_2509_19639.example2Rates_posAssumptions`,
  `Papers.arxiv_2509_19639.example2Rates_r_lt_one`,
  `Papers.arxiv_2509_19639.example2EnvRates_posGHG`,
  `Papers.arxiv_2509_19639.example2EnvRates_posEnergy`,
  `Papers.arxiv_2509_19639.example2_decisionVec_mem_feasibleSet`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 5.2 (lines 651–668): `prodEnergy`, `remanEnergy`, `energyCost`, `energyCost_pos`,
    `strictMonoOn_prodEnergy_qp`, `strictMonoOn_remanEnergy_qr`,
    `exists_pos_energyCost_linear_lower_bound_feasibleSet`, `isCompact_energySublevel_feasibleSet`,
    `exists_isMinOn_energyCost`.
  - Section 6 (`\eqref{modelmop1}`, , `\eqref{modelmop2}`, lines 698–804):
    `ghgBiObj`, `energyBiObj`, `example2Rates`, `example2EnvRates`,
    `example2_decisionVec_mem_feasibleSet`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Section 5.2: Energy Consumption Model and Coercivity -/

/-- Production energy consumption
`E_p(Q_p, n) = (K_p + 2400 W_p prodRateDenom x / D_p) (n Q_p)`. -/
noncomputable def prodEnergy (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : ℝ :=
  (env.Kp + 2400 * env.Wp * par.prodRateDenom x / par.Dp) * (x 3 * x 0)

/-- Definitional equality for `prodEnergy`. -/
theorem prodEnergy_def (par : InventoryRates) (env : EnvironmentalRates) :
    prodEnergy par env =
      fun x ↦ (env.Kp + 2400 * env.Wp * par.prodRateDenom x / par.Dp) * (x 3 * x 0) := by rfl

@[simp, grind =]
theorem prodEnergy_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    prodEnergy par env x =
      (env.Kp + 2400 * env.Wp * par.prodRateDenom x / par.Dp) * (x 3 * x 0) := by rfl

/-- Remanufacturing energy consumption
`E_r(Q_r, m) = (K_r + 2400 W_r remanRateDenom x / D_r) (m Q_r)`. -/
noncomputable def remanEnergy (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : ℝ :=
  (env.Kr + 2400 * env.Wr * par.remanRateDenom x / par.Dr) * (x 2 * x 1)

/-- Definitional equality for `remanEnergy`. -/
theorem remanEnergy_def (par : InventoryRates) (env : EnvironmentalRates) :
    remanEnergy par env =
      fun x ↦ (env.Kr + 2400 * env.Wr * par.remanRateDenom x / par.Dr) * (x 2 * x 1) := by rfl

@[simp, grind =]
theorem remanEnergy_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    remanEnergy par env x =
      (env.Kr + 2400 * env.Wr * par.remanRateDenom x / par.Dr) * (x 2 * x 1) := by rfl

/-- Total annual energy consumption cost `E(Q_p, Q_r, m, n) = (E_p + E_r) * C_{ENG}`. -/
noncomputable def energyCost (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : ℝ :=
  (prodEnergy par env x + remanEnergy par env x) * env.cENG

/-- Definitional equality for `energyCost`. -/
theorem energyCost_def (par : InventoryRates) (env : EnvironmentalRates) :
    energyCost par env =
      fun x ↦ (prodEnergy par env x + remanEnergy par env x) * env.cENG := by rfl

@[simp, grind =]
theorem energyCost_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    energyCost par env x = (prodEnergy par env x + remanEnergy par env x) * env.cENG := by rfl

/-- Invariance of `prodEnergy` under changing coordinate `4` via `setQuality`. -/
theorem prodEnergy_setQuality (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ)
    (s : ℝ) : prodEnergy par env (setQuality x s) = prodEnergy par env x := by
  simp only [prodEnergy_apply, InventoryRates.prodRateDenom_setQuality, setQuality_three,
    setQuality_zero]

/-- Invariance of `remanEnergy` under changing coordinate `4` via `setQuality`. -/
theorem remanEnergy_setQuality (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ)
    (s : ℝ) : remanEnergy par env (setQuality x s) = remanEnergy par env x := by
  simp only [remanEnergy_apply, InventoryRates.remanRateDenom_setQuality, setQuality_two,
    setQuality_one]

/-- Invariance of `energyCost` under changing coordinate `4` via `setQuality`. -/
theorem energyCost_setQuality (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ)
    (s : ℝ) : energyCost par env (setQuality x s) = energyCost par env x := by
  simp only [energyCost_apply, prodEnergy_setQuality, remanEnergy_setQuality]

/-- Continuity of `s ↦ energyCost par env (setQuality x s)` for any fixed `x`. -/
theorem continuous_energyCost_setQuality (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : Continuous fun s ↦ energyCost par env (setQuality x s) := by
  simp only [energyCost_setQuality]
  exact continuous_const

/-- Strict positivity of the total energy cost `energyCost par env x` on
`continuousFeasibleSet`. -/
theorem energyCost_pos (par : InventoryRates) (env : EnvironmentalRates) {x : Fin 5 → ℝ}
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) (hx : x ∈ par.continuousFeasibleSet) :
    0 < energyCost par env x := by
  rw [InventoryRates.mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, hDen, _⟩
  have hDp := hpar.Dp_pos
  have hDr := hpar.Dr_pos
  have hpden := hDen.prodRateDenom_pos
  have hrden := hDen.remanRateDenom_pos
  have hqp := hCont.qp_pos
  have hqr := hCont.qr_pos
  have hm := hCont.m_pos
  have hn := hCont.n_pos
  have hKp := henv.Kp_nonneg
  have hKr := henv.Kr_nonneg
  have hWp := henv.Wp_nonneg
  have hWr := henv.Wr_nonneg
  have hKWp := henv.Kp_add_Wp_pos
  have hKWr := henv.Kr_add_Wr_pos
  have hcENG := henv.cENG_pos
  have hEp : 0 < prodEnergy par env x := by
    rw [prodEnergy_apply]
    have hcoeff : 0 < env.Kp + 2400 * env.Wp * par.prodRateDenom x / par.Dp := by
      rcases lt_or_eq_of_le hKp with hKp_pos | hKp_zero
      · positivity
      · have hWp_pos : 0 < env.Wp := by linarith
        positivity
    positivity
  have hEr : 0 < remanEnergy par env x := by
    rw [remanEnergy_apply]
    have hcoeff : 0 < env.Kr + 2400 * env.Wr * par.remanRateDenom x / par.Dr := by
      rcases lt_or_eq_of_le hKr with hKr_pos | hKr_zero
      · positivity
      · have hWr_pos : 0 < env.Wr := by linarith
        positivity
    positivity
  rw [energyCost_apply]
  positivity

private lemma strictMonoOn_energy_var {D S h K W k : ℝ}
    (hD : 0 < D) (hS : 0 ≤ S) (hh : 0 < h)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hKW : 0 < K + W) (hk : 0 < k) :
    StrictMonoOn
      (fun Q ↦ (K + 2400 * W * (1 - 2 * S * D / (h * (k * Q) ^ 2)) / D) * (k * Q))
      {Q : ℝ | 0 < Q} := by
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  change 0 < Q₁ at hQ₁
  change 0 < Q₂ at hQ₂
  have hkQ₁ : 0 < k * Q₁ := mul_pos hk hQ₁
  have hkQ₂ : 0 < k * Q₂ := mul_pos hk hQ₂
  have hid₁ :
      (K + 2400 * W * (1 - 2 * S * D / (h * (k * Q₁) ^ 2)) / D) * (k * Q₁) =
        K * (k * Q₁) + (2400 * W / D) * (k * Q₁) -
          (2400 * W / D) * (2 * S * D / h) / (k * Q₁) := by
    field_simp; ring
  have hid₂ :
      (K + 2400 * W * (1 - 2 * S * D / (h * (k * Q₂) ^ 2)) / D) * (k * Q₂) =
        K * (k * Q₂) + (2400 * W / D) * (k * Q₂) -
          (2400 * W / D) * (2 * S * D / h) / (k * Q₂) := by
    field_simp; ring
  dsimp only
  rw [hid₁, hid₂]
  have hklt : k * Q₁ < k * Q₂ := mul_lt_mul_of_pos_left hlt hk
  have hinv_le : (2400 * W / D) * (2 * S * D / h) / (k * Q₂) ≤
      (2400 * W / D) * (2 * S * D / h) / (k * Q₁) :=
    div_le_div_of_nonneg_left (by positivity) hkQ₁ hklt.le
  rcases lt_or_eq_of_le hK with hK_pos | hK_zero
  · have h1 : K * (k * Q₁) < K * (k * Q₂) := mul_lt_mul_of_pos_left hklt hK_pos
    have h2 : (2400 * W / D) * (k * Q₁) ≤ (2400 * W / D) * (k * Q₂) :=
      mul_le_mul_of_nonneg_left hklt.le (by positivity)
    linarith
  · have hW_pos : 0 < W := by linarith
    have h1 : K * (k * Q₁) ≤ K * (k * Q₂) := mul_le_mul_of_nonneg_left hklt.le hK
    have h2 : (2400 * W / D) * (k * Q₁) < (2400 * W / D) * (k * Q₂) :=
      mul_lt_mul_of_pos_left hklt (by positivity)
    linarith

/-- Strict monotonicity of `Qp ↦ prodEnergy par env ![Qp, Qr, m, n, s]` on `{Qp | 0 < Qp}` for
fixed `(Qr, m, n, s)` with `n > 0`. -/
theorem strictMonoOn_prodEnergy_qp (par : InventoryRates) (env : EnvironmentalRates)
    (hDp : 0 < par.Dp) (hSp : 0 ≤ par.Sp) (hhp : 0 < par.hp)
    (hKp : 0 ≤ env.Kp) (hWp : 0 ≤ env.Wp) (hKW : 0 < env.Kp + env.Wp)
    {Qr m n s : ℝ} (hn : 0 < n) :
    StrictMonoOn (fun Qp ↦ prodEnergy par env ![Qp, Qr, m, n, s]) {Qp : ℝ | 0 < Qp} := by
  have heq : (fun Qp ↦ prodEnergy par env ![Qp, Qr, m, n, s]) =
      fun Qp ↦ (env.Kp + 2400 * env.Wp *
        (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) / par.Dp) * (n * Qp) := by
    funext Qp; rw [prodEnergy_apply, InventoryRates.prodRateDenom_apply]; rfl
  rw [heq]
  exact strictMonoOn_energy_var hDp hSp hhp hKp hWp hKW hn

/-- Strict monotonicity of `Qr ↦ remanEnergy par env ![Qp, Qr, m, n, s]` on `{Qr | 0 < Qr}` for
fixed `(Qp, m, n, s)` with `m > 0`. -/
theorem strictMonoOn_remanEnergy_qr (par : InventoryRates) (env : EnvironmentalRates)
    (hDr : 0 < par.Dr) (hSr : 0 ≤ par.Sr) (hhr : 0 < par.hr)
    (hKr : 0 ≤ env.Kr) (hWr : 0 ≤ env.Wr) (hKW : 0 < env.Kr + env.Wr)
    {Qp m n s : ℝ} (hm : 0 < m) :
    StrictMonoOn (fun Qr ↦ remanEnergy par env ![Qp, Qr, m, n, s]) {Qr : ℝ | 0 < Qr} := by
  have heq : (fun Qr ↦ remanEnergy par env ![Qp, Qr, m, n, s]) =
      fun Qr ↦ (env.Kr + 2400 * env.Wr *
        (1 - 2 * par.Sr * par.Dr / (par.hr * (m * Qr) ^ 2)) / par.Dr) * (m * Qr) := by
    funext Qr; rw [remanEnergy_apply, InventoryRates.remanRateDenom_apply]; rfl
  rw [heq]
  exact strictMonoOn_energy_var hDr hSr hhr hKr hWr hKW hm

private lemma uniform_rateDenom_lower_bound {S D h y z : ℝ}
    (hS : 0 < S) (hD : 0 < D) (hh : 0 < h)
    (hy : ∃ a : ℕ, 1 ≤ a ∧ y = a) (hz : ∃ b : ℕ, 1 ≤ b ∧ z = b)
    (hden : 0 < 1 - 2 * S * D / (h * (z * y) ^ 2)) :
    1 - (2 * S * D / h) / ((Nat.floor (2 * S * D / h) + 1 : ℕ) : ℝ) ≤
      1 - 2 * S * D / (h * (z * y) ^ 2) := by
  rcases hy with ⟨a, ha, rfl⟩
  rcases hz with ⟨b, hb, rfl⟩
  set c : ℝ := 2 * S * D / h
  set k₀ : ℕ := Nat.floor c + 1
  have hc_pos : 0 < c := by positivity
  have hcast : ((b : ℝ) * (a : ℝ)) ^ 2 = (((b * a) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have hc_lt_ba : c < (((b * a) ^ 2 : ℕ) : ℝ) := by
    have hfrac_lt : c / (((b * a) ^ 2 : ℕ) : ℝ) < 1 := by
      have h1 : 2 * S * D / (h * ((b : ℝ) * (a : ℝ)) ^ 2) = c / (((b * a) ^ 2 : ℕ) : ℝ) := by
        rw [← hcast, div_div, mul_comm h]
      linarith
    have hba_pos : (0 : ℝ) < (((b * a) ^ 2 : ℕ) : ℝ) := by
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
      push_cast; positivity
    exact (div_lt_one hba_pos).mp hfrac_lt
  have hk₀_le : k₀ ≤ (b * a) ^ 2 := (Nat.floor_lt hc_pos.le).mpr hc_lt_ba
  have hk₀_le_real : (k₀ : ℝ) ≤ ((b : ℝ) * (a : ℝ)) ^ 2 := by rw [hcast]; exact_mod_cast hk₀_le
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
  have hdiv_le : c / ((b : ℝ) * (a : ℝ)) ^ 2 ≤ c / (k₀ : ℝ) :=
    div_le_div_of_nonneg_left hc_pos.le hk₀_pos hk₀_le_real
  have h2 : 2 * S * D / (h * ((b : ℝ) * (a : ℝ)) ^ 2) = c / ((b : ℝ) * (a : ℝ)) ^ 2 := by
    simp only [c]; ring
  rw [h2]; linarith

/-- Uniform positive linear lower bound on `energyCost par env x` over the mixed-integer feasible
set `par.feasibleSet`, across the full range `0 < r ≤ 1`. -/
theorem exists_pos_energyCost_linear_lower_bound_feasibleSet
    (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) :
    ∃ c > 0, ∀ x ∈ par.feasibleSet, c * (x 3 * x 0 + x 2 * x 1) ≤ energyCost par env x := by
  let dp : ℝ :=
    1 - (2 * par.Sp * par.Dp / par.hp) / ((Nat.floor (2 * par.Sp * par.Dp / par.hp) + 1 : ℕ) : ℝ)
  let dr : ℝ :=
    1 - (2 * par.Sr * par.Dr / par.hr) / ((Nat.floor (2 * par.Sr * par.Dr / par.hr) + 1 : ℕ) : ℝ)
  have hdp_pos : 0 < dp := by
    have hlt : 2 * par.Sp * par.Dp / par.hp <
        ((Nat.floor (2 * par.Sp * par.Dp / par.hp) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hk_pos : (0 : ℝ) < ((Nat.floor (2 * par.Sp * par.Dp / par.hp) + 1 : ℕ) : ℝ) := by
      positivity
    have hdiv := (div_lt_one hk_pos).mpr hlt
    dsimp [dp]; linarith
  have hdr_pos : 0 < dr := by
    have hlt : 2 * par.Sr * par.Dr / par.hr <
        ((Nat.floor (2 * par.Sr * par.Dr / par.hr) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hk_pos : (0 : ℝ) < ((Nat.floor (2 * par.Sr * par.Dr / par.hr) + 1 : ℕ) : ℝ) := by
      positivity
    have hdiv := (div_lt_one hk_pos).mpr hlt
    dsimp [dr]; linarith
  let cp : ℝ := (env.Kp + 2400 * env.Wp * dp / par.Dp) * env.cENG
  let cr : ℝ := (env.Kr + 2400 * env.Wr * dr / par.Dr) * env.cENG
  have hDp := hpar.Dp_pos
  have hDr := hpar.Dr_pos
  have hKp := henv.Kp_nonneg
  have hKr := henv.Kr_nonneg
  have hWp := henv.Wp_nonneg
  have hWr := henv.Wr_nonneg
  have hKWp := henv.Kp_add_Wp_pos
  have hKWr := henv.Kr_add_Wr_pos
  have hcENG := henv.cENG_pos
  have hcp_pos : 0 < cp := by
    dsimp [cp]
    rcases lt_or_eq_of_le hKp with hKp_pos | hKp_zero
    · positivity
    · have hWp_pos : 0 < env.Wp := by linarith
      positivity
  have hcr_pos : 0 < cr := by
    dsimp [cr]
    rcases lt_or_eq_of_le hKr with hKr_pos | hKr_zero
    · positivity
    · have hWr_pos : 0 < env.Wr := by linarith
      positivity
  refine ⟨min cp cr, lt_min hcp_pos hcr_pos, fun x hx ↦ ?_⟩
  rw [InventoryRates.mem_feasibleSet_iff] at hx
  rcases hx with ⟨hInt, hDen, _⟩
  have hCont := hInt.isContinuousDecision
  rw [isIntegralDecision_iff] at hInt
  rcases hInt with ⟨hx0, hx1, hx2, hx3, _⟩
  have hp_lb : dp ≤ par.prodRateDenom x := by
    have hdenp := hDen.prodRateDenom_pos
    rw [InventoryRates.prodRateDenom_apply] at hdenp ⊢
    exact uniform_rateDenom_lower_bound hpar.Sp_pos hDp hpar.hp_pos hx0 hx3 hdenp
  have hr_lb : dr ≤ par.remanRateDenom x := by
    have hdenr := hDen.remanRateDenom_pos
    rw [InventoryRates.remanRateDenom_apply] at hdenr ⊢
    exact uniform_rateDenom_lower_bound hpar.Sr_pos hDr hpar.hr_pos hx1 hx2 hdenr
  have hnx_pos : 0 ≤ x 3 * x 0 := mul_nonneg hCont.n_pos.le hCont.qp_pos.le
  have hmx_pos : 0 ≤ x 2 * x 1 := mul_nonneg hCont.m_pos.le hCont.qr_pos.le
  have hEp : (env.Kp + 2400 * env.Wp * dp / par.Dp) * (x 3 * x 0) ≤ prodEnergy par env x := by
    rw [prodEnergy_apply]
    refine mul_le_mul_of_nonneg_right ?_ hnx_pos
    have hmul : 2400 * env.Wp * dp / par.Dp ≤ 2400 * env.Wp * par.prodRateDenom x / par.Dp := by
      gcongr
    linarith
  have hEr : (env.Kr + 2400 * env.Wr * dr / par.Dr) * (x 2 * x 1) ≤ remanEnergy par env x := by
    rw [remanEnergy_apply]
    refine mul_le_mul_of_nonneg_right ?_ hmx_pos
    have hmul : 2400 * env.Wr * dr / par.Dr ≤ 2400 * env.Wr * par.remanRateDenom x / par.Dr := by
      gcongr
    linarith
  have hc1 : min cp cr * (x 3 * x 0) ≤ cp * (x 3 * x 0) :=
    mul_le_mul_of_nonneg_right (min_le_left cp cr) hnx_pos
  have hc2 : min cp cr * (x 2 * x 1) ≤ cr * (x 2 * x 1) :=
    mul_le_mul_of_nonneg_right (min_le_right cp cr) hmx_pos
  have hE_ge : cp * (x 3 * x 0) + cr * (x 2 * x 1) ≤ energyCost par env x := by
    rw [energyCost_apply]
    have hsum := add_le_add hEp hEr
    have hmul := mul_le_mul_of_nonneg_right hsum hcENG.le
    have hmul_eq :
        ((env.Kp + 2400 * env.Wp * dp / par.Dp) * (x 3 * x 0) +
          (env.Kr + 2400 * env.Wr * dr / par.Dr) * (x 2 * x 1)) * env.cENG =
          cp * (x 3 * x 0) + cr * (x 2 * x 1) := by dsimp [cp, cr]; ring
    exact hmul_eq.symm.trans_le hmul
  linarith

/-- Boundedness of energy-cost sublevel sets `{x ∈ par.feasibleSet | energyCost par env x ≤ M}`,
across all `0 < r ≤ 1`. -/
theorem isBounded_energySublevel_feasibleSet (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) (M : ℝ) :
    Bornology.IsBounded {x ∈ par.feasibleSet | energyCost par env x ≤ M} := by
  obtain ⟨c, hc_pos, hc_bound⟩ :=
    exists_pos_energyCost_linear_lower_bound_feasibleSet par env hpar henv
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 5 → ℝ)).mpr ⟨max 1 (M / c), ?_⟩
  intro x hx
  rcases hx with ⟨hx_feas, hx_le⟩
  have hlin : x 3 * x 0 + x 2 * x 1 ≤ M / c :=
    (le_div_iff₀' hc_pos).mpr ((hc_bound x hx_feas).trans hx_le)
  rw [InventoryRates.mem_feasibleSet_iff] at hx_feas
  have hCont := hx_feas.1.isContinuousDecision
  have hx0_ge : 1 ≤ x 0 := hCont.one_le_qp
  have hx1_ge : 1 ≤ x 1 := hCont.one_le_qr
  have hx2_ge : 1 ≤ x 2 := hCont.one_le_m
  have hx3_ge : 1 ≤ x 3 := hCont.one_le_n
  have hx4_nonneg : 0 ≤ x 4 := hCont.s_nonneg
  have hx4_le : x 4 ≤ 1 := hCont.s_le_one
  have hnx : 0 ≤ x 3 * x 0 := by positivity
  have hmx : 0 ≤ x 2 * x 1 := by positivity
  have hx0_le : x 0 ≤ M / c := by nlinarith
  have hx1_le : x 1 ≤ M / c := by nlinarith
  have hx2_le : x 2 ≤ M / c := by nlinarith
  have hx3_le : x 3 ≤ M / c := by nlinarith
  have hR_nonneg : 0 ≤ max 1 (M / c) := le_trans zero_le_one (le_max_left 1 (M / c))
  rw [Metric.mem_closedBall, dist_pi_le_iff hR_nonneg]
  intro i
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  fin_cases i
  · change |x 0| ≤ max 1 (M / c)
    rw [abs_of_nonneg (by linarith)]; exact hx0_le.trans (le_max_right _ _)
  · change |x 1| ≤ max 1 (M / c)
    rw [abs_of_nonneg (by linarith)]; exact hx1_le.trans (le_max_right _ _)
  · change |x 2| ≤ max 1 (M / c)
    rw [abs_of_nonneg (by linarith)]; exact hx2_le.trans (le_max_right _ _)
  · change |x 3| ≤ max 1 (M / c)
    rw [abs_of_nonneg (by linarith)]; exact hx3_le.trans (le_max_right _ _)
  · change |x 4| ≤ max 1 (M / c)
    rw [abs_of_nonneg hx4_nonneg]; exact hx4_le.trans (le_max_left _ _)

/-- Finiteness of integer tuples `(Q_p, Q_r, m, n)` appearing in any energy-cost sublevel set
`{x ∈ par.feasibleSet | energyCost par env x ≤ M}`. -/
theorem finite_intTuples_energySublevel_feasibleSet (par : InventoryRates)
    (env : EnvironmentalRates) (hpar : par.PosAssumptions) (henv : env.PosEnergy) (M : ℝ) :
    {t : ℕ × ℕ × ℕ × ℕ |
      ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet ∧
        energyCost par env (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M}.Finite := by
  obtain ⟨c, hc_pos, hc_bound⟩ :=
    exists_pos_energyCost_linear_lower_bound_feasibleSet par env hpar henv
  let B : ℕ := Nat.floor (max 0 (M / c))
  have hbox : ((Set.Iic B) ×ˢ (Set.Iic B) ×ˢ (Set.Iic B) ×ˢ (Set.Iic B)).Finite :=
    (Set.finite_Iic B).prod
      ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B)))
  refine hbox.subset ?_
  rintro ⟨Qp, Qr, m, n⟩ ⟨s, hx_feas, hx_le⟩
  have hlin : (n : ℝ) * (Qp : ℝ) + (m : ℝ) * (Qr : ℝ) ≤ M / c := by
    have h1 := (le_div_iff₀' hc_pos).mpr ((hc_bound _ hx_feas).trans hx_le)
    simpa only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three] using h1
  rw [InventoryRates.mem_feasibleSet_iff, isIntegralDecision_decisionVec_iff] at hx_feas
  rcases hx_feas with ⟨⟨hQp, hQr, hm, hn, _, _⟩, _, _⟩
  have hQpR : (Qp : ℝ) ≤ max 0 (M / c) := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ Qp := by positivity
    have h3 : (0 : ℝ) ≤ (m : ℝ) * (Qr : ℝ) := by positivity
    exact le_trans (by nlinarith) (le_max_right 0 (M / c))
  have hQrR : (Qr : ℝ) ≤ max 0 (M / c) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (0 : ℝ) ≤ Qr := by positivity
    have h3 : (0 : ℝ) ≤ (n : ℝ) * (Qp : ℝ) := by positivity
    exact le_trans (by nlinarith) (le_max_right 0 (M / c))
  have hmR : (m : ℝ) ≤ max 0 (M / c) := by
    have h1 : (1 : ℝ) ≤ Qr := by exact_mod_cast hQr
    have h2 : (0 : ℝ) ≤ m := by positivity
    have h3 : (0 : ℝ) ≤ (n : ℝ) * (Qp : ℝ) := by positivity
    exact le_trans (by nlinarith) (le_max_right 0 (M / c))
  have hnR : (n : ℝ) ≤ max 0 (M / c) := by
    have h1 : (1 : ℝ) ≤ Qp := by exact_mod_cast hQp
    have h2 : (0 : ℝ) ≤ n := by positivity
    have h3 : (0 : ℝ) ≤ (m : ℝ) * (Qr : ℝ) := by positivity
    exact le_trans (by nlinarith) (le_max_right 0 (M / c))
  exact ⟨Nat.le_floor hQpR, Nat.le_floor hQrR, Nat.le_floor hmR, Nat.le_floor hnR⟩

/-- Compactness of any energy-cost sublevel set `{x ∈ par.feasibleSet | energyCost par env x ≤ M}`,
across all `0 < r ≤ 1`. -/
theorem isCompact_energySublevel_feasibleSet (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) (M : ℝ) :
    IsCompact {x ∈ par.feasibleSet | energyCost par env x ≤ M} := by
  let S : Set (Fin 5 → ℝ) := {x ∈ par.feasibleSet | energyCost par env x ≤ M}
  let T : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}
  let slice : ℕ × ℕ × ℕ × ℕ → Set ℝ :=
    fun t ↦ {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}
  have hT : T.Finite := finite_intTuples_energySublevel_feasibleSet par env hpar henv M
  have hS_eq : S = ⋃ t ∈ T, (fun s ↦ decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) '' slice t := by
    ext x
    constructor
    · intro hx
      have hx_feas := hx.1
      rw [InventoryRates.mem_feasibleSet_iff, isIntegralDecision_iff] at hx_feas
      rcases hx_feas with ⟨⟨⟨Qp, _, hx0⟩, ⟨Qr, _, hx1⟩, ⟨m, _, hx2⟩, ⟨n, _, hx3⟩, hs0, hs1⟩, _⟩
      have hx_eq : decisionVec Qp Qr m n (x 4) = x := by
        ext i; fin_cases i
        · exact (decisionVec_zero Qp Qr m n (x 4)).trans hx0.symm
        · exact (decisionVec_one Qp Qr m n (x 4)).trans hx1.symm
        · exact (decisionVec_two Qp Qr m n (x 4)).trans hx2.symm
        · exact (decisionVec_three Qp Qr m n (x 4)).trans hx3.symm
        · exact decisionVec_four Qp Qr m n (x 4)
      rw [Set.mem_iUnion₂]
      exact ⟨(Qp, Qr, m, n), ⟨x 4, hx_eq.symm ▸ hx⟩, x 4, ⟨⟨hs0, hs1⟩, hx_eq.symm ▸ hx⟩, hx_eq⟩
    · intro hx
      rw [Set.mem_iUnion₂] at hx
      rcases hx with ⟨t, _, s, hs, rfl⟩
      exact hs.2
  change IsCompact S
  rw [hS_eq]
  refine hT.isCompact_biUnion fun t ht ↦ ?_
  rcases ht with ⟨s₀, hs₀⟩
  have h_eq_setQ :
      (fun s ↦ decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) =
        setQuality (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) := by
    funext s; exact (setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0 s).symm
  have hcont_map : Continuous fun s ↦ decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s := by
    rw [h_eq_setQ]; exact continuous_setQuality _
  have hs₀_feas := hs₀.1
  rw [InventoryRates.mem_feasibleSet_iff, isIntegralDecision_decisionVec_iff] at hs₀_feas
  rcases hs₀_feas with ⟨⟨hQp, hQr, hm, hn, _, _⟩, hDen₀, _⟩
  have hDen_zero : par.PosRateDenoms (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) := by
    rw [← setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s₀ 0,
      InventoryRates.posRateDenoms_setQuality_iff]
    exact hDen₀
  have hE_zero : energyCost par env (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) ≤ M := by
    rw [← setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s₀ 0, energyCost_setQuality]
    exact hs₀.2
  have hslice_eq :
      slice t = Set.Icc (0 : ℝ) 1 ∩
        {s : ℝ | par.remanStockLHS (setQuality (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) s) ≤
          (t.2.2.2 : ℝ) * par.p * par.q * (t.1 : ℝ)} := by
    ext s
    simp only [slice, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsI, hsS⟩
      refine ⟨hsI, ?_⟩
      have hs_feas := hsS.1
      rw [InventoryRates.mem_feasibleSet_iff] at hs_feas
      have hcon := hs_feas.2.2
      simp only [decisionVec_zero, decisionVec_three] at hcon
      rwa [setQuality_decisionVec]
    · rintro ⟨hsI, hcon⟩
      refine ⟨hsI, ?_, ?_⟩
      · rw [InventoryRates.mem_feasibleSet_iff]
        refine ⟨isIntegralDecision_decisionVec_iff.mpr ⟨hQp, hQr, hm, hn, hsI.1, hsI.2⟩, ?_, ?_⟩
        · rw [← setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0 s,
            InventoryRates.posRateDenoms_setQuality_iff]
          exact hDen_zero
        · simp only [decisionVec_zero, decisionVec_three]
          rwa [setQuality_decisionVec] at hcon
      · rw [← setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0 s, energyCost_setQuality]
        exact hE_zero
  have hslice_compact : IsCompact (slice t) := by
    rw [hslice_eq]
    exact isCompact_Icc.inter_right
      (isClosed_le (par.continuous_remanStockLHS_setQuality _) continuous_const)
  exact hslice_compact.image hcont_map

/-- Existence of a global minimizer of `energyCost par env` over `par.feasibleSet`, under
`par.PosAssumptions` and `env.PosEnergy` across the full range `0 < r ≤ 1`. -/
theorem exists_isMinOn_energyCost (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) :
    ∃ x ∈ par.feasibleSet, IsMinOn (energyCost par env) par.feasibleSet x := by
  obtain ⟨x₀, hx₀⟩ := par.feasibleSet_nonempty hpar
  let M : ℝ := energyCost par env x₀
  let S : Set (Fin 5 → ℝ) := {x ∈ par.feasibleSet | energyCost par env x ≤ M}
  have hx₀S : x₀ ∈ S := ⟨hx₀, le_rfl⟩
  have hS_compact : IsCompact S := isCompact_energySublevel_feasibleSet par env hpar henv M
  have hS_cont : ContinuousOn (energyCost par env) S := by
    have hsub : S ⊆ {x : Fin 5 → ℝ | 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3} := by
      intro x hx
      have hx_feas := hx.1
      rw [InventoryRates.mem_feasibleSet_iff] at hx_feas
      have hCont := hx_feas.1.isContinuousDecision
      exact ⟨hCont.one_le_qp, hCont.one_le_qr, hCont.one_le_m, hCont.one_le_n⟩
    refine ContinuousOn.mono ?_ hsub
    have hDp_ne : par.Dp ≠ 0 := hpar.Dp_pos.ne'
    have hDr_ne : par.Dr ≠ 0 := hpar.Dr_pos.ne'
    have hhp_ne : par.hp ≠ 0 := hpar.hp_pos.ne'
    have hhr_ne : par.hr ≠ 0 := hpar.hr_pos.ne'
    have hc0 : Continuous (fun x : Fin 5 → ℝ ↦ x 0) := continuous_apply 0
    have hc1 : Continuous (fun x : Fin 5 → ℝ ↦ x 1) := continuous_apply 1
    have hc2 : Continuous (fun x : Fin 5 → ℝ ↦ x 2) := continuous_apply 2
    have hc3 : Continuous (fun x : Fin 5 → ℝ ↦ x 3) := continuous_apply 3
    have hp_cont : ContinuousOn (prodEnergy par env)
        {x : Fin 5 → ℝ | 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3} := by
      simp_rw [prodEnergy_def, InventoryRates.prodRateDenom_apply]
      refine ContinuousOn.mul (ContinuousOn.add continuousOn_const
        (ContinuousOn.div (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
          (ContinuousOn.div continuousOn_const
            (ContinuousOn.mul continuousOn_const ((hc3.mul hc0).pow 2).continuousOn)
            (fun x hx ↦ by
              have h0 : 0 < x 0 := by linarith [hx.1]
              have h3 : 0 < x 3 := by linarith [hx.2.2.2]
              exact mul_ne_zero hhp_ne (pow_ne_zero 2 (mul_ne_zero h3.ne' h0.ne'))))))
          continuousOn_const (fun _ _ ↦ hDp_ne)))
        (hc3.mul hc0).continuousOn
    have hr_cont : ContinuousOn (remanEnergy par env)
        {x : Fin 5 → ℝ | 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3} := by
      simp_rw [remanEnergy_def, InventoryRates.remanRateDenom_apply]
      refine ContinuousOn.mul (ContinuousOn.add continuousOn_const
        (ContinuousOn.div (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
          (ContinuousOn.div continuousOn_const
            (ContinuousOn.mul continuousOn_const ((hc2.mul hc1).pow 2).continuousOn)
            (fun x hx ↦ by
              have h1 : 0 < x 1 := by linarith [hx.2.1]
              have h2 : 0 < x 2 := by linarith [hx.2.2.1]
              exact mul_ne_zero hhr_ne (pow_ne_zero 2 (mul_ne_zero h2.ne' h1.ne'))))))
          continuousOn_const (fun _ _ ↦ hDr_ne)))
        (hc2.mul hc1).continuousOn
    simp_rw [energyCost_def]
    exact (hp_cont.add hr_cont).mul continuousOn_const
  obtain ⟨x_min, hx_min_S, hx_min⟩ := hS_compact.exists_isMinOn ⟨x₀, hx₀S⟩ hS_cont
  refine ⟨x_min, hx_min_S.1, fun y hy ↦ ?_⟩
  by_cases hyM : energyCost par env y ≤ M
  · exact hx_min ⟨hy, hyM⟩
  · have hle : energyCost par env x_min ≤ energyCost par env x₀ := hx_min hx₀S
    have hlt : M < energyCost par env y := lt_of_not_ge hyM
    exact le_trans hle hlt.le

/-! ### Bi-Objective Maps (`\eqref{modelmop1}` and `\eqref{modelmop2}`) -/

/-- Bi-objective vector `(C(x), G(x))` pairing average inventory cost and GHG emissions cost. -/
noncomputable def ghgBiObj (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    Fin 2 → ℝ :=
  ![par.inventoryCost x, ghgCost par env x]

/-- Definitional equality for `ghgBiObj`. -/
theorem ghgBiObj_def (par : InventoryRates) (env : EnvironmentalRates) :
    ghgBiObj par env = fun x ↦ ![par.inventoryCost x, ghgCost par env x] := by rfl

/-- Pointwise evaluation formula for `ghgBiObj`. -/
theorem ghgBiObj_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    ghgBiObj par env x = ![par.inventoryCost x, ghgCost par env x] := by rfl

@[simp, grind =]
theorem ghgBiObj_zero (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    ghgBiObj par env x 0 = par.inventoryCost x := by rfl

@[simp, grind =]
theorem ghgBiObj_one (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    ghgBiObj par env x 1 = ghgCost par env x := by rfl

/-- Continuity of `s ↦ ghgBiObj par env (setQuality x s)` for any fixed `x`. -/
theorem continuous_ghgBiObj_setQuality (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : Continuous fun s ↦ ghgBiObj par env (setQuality x s) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i
  · simpa using par.continuous_inventoryCost_setQuality x
  · simpa using continuous_ghgCost_setQuality par env x

/-- Bi-objective vector `(C(x), E(x))` pairing average inventory cost and energy cost. -/
noncomputable def energyBiObj (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    Fin 2 → ℝ :=
  ![par.inventoryCost x, energyCost par env x]

/-- Definitional equality for `energyBiObj`. -/
theorem energyBiObj_def (par : InventoryRates) (env : EnvironmentalRates) :
    energyBiObj par env = fun x ↦ ![par.inventoryCost x, energyCost par env x] := by rfl

/-- Pointwise evaluation formula for `energyBiObj`. -/
theorem energyBiObj_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    energyBiObj par env x = ![par.inventoryCost x, energyCost par env x] := by rfl

@[simp, grind =]
theorem energyBiObj_zero (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    energyBiObj par env x 0 = par.inventoryCost x := by rfl

@[simp, grind =]
theorem energyBiObj_one (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    energyBiObj par env x 1 = energyCost par env x := by rfl

/-- Continuity of `s ↦ energyBiObj par env (setQuality x s)` for any fixed `x`. -/
theorem continuous_energyBiObj_setQuality (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : Continuous fun s ↦ energyBiObj par env (setQuality x s) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i
  · simpa using par.continuous_inventoryCost_setQuality x
  · simpa using continuous_energyCost_setQuality par env x

/-! ### Example 6.1 Multiobjective Benchmark Rates -/

/-- Multiobjective benchmark inventory rate configuration from Example 6.1:
`D_p = 1000`, `D_r = 422`, `p = 0.6`, `q = 0.9`, `r = 0.7`, `S_p = 50`, `S_r = 40`,
`h_p = 15`, `h_r = 15`. -/
noncomputable def example2Rates : InventoryRates where
  Dp := 1000
  Dr := 422
  p := 3 / 5
  q := 9 / 10
  r := 7 / 10
  Sp := 50
  Sr := 40
  hp := 15
  hr := 15

/-- Definitional equality for `example2Rates`. -/
theorem example2Rates_def :
    example2Rates = ⟨1000, 422, 3 / 5, 9 / 10, 7 / 10, 50, 40, 15, 15⟩ := by rfl

@[simp] theorem example2Rates_Dp : example2Rates.Dp = 1000 := by rfl
@[simp] theorem example2Rates_Dr : example2Rates.Dr = 422 := by rfl
@[simp] theorem example2Rates_p : example2Rates.p = 3 / 5 := by rfl
@[simp] theorem example2Rates_q : example2Rates.q = 9 / 10 := by rfl
@[simp] theorem example2Rates_r : example2Rates.r = 7 / 10 := by rfl
@[simp] theorem example2Rates_Sp : example2Rates.Sp = 50 := by rfl
@[simp] theorem example2Rates_Sr : example2Rates.Sr = 40 := by rfl
@[simp] theorem example2Rates_hp : example2Rates.hp = 15 := by rfl
@[simp] theorem example2Rates_hr : example2Rates.hr = 15 := by rfl

/-- Multiobjective benchmark environmental rate configuration from Example 6.1:
`a_p = a_r = 0.003`, `b_p = b_r = 0.12`, `c_p = c_r = 1.4`, `C_{GHG} = 2`,
`t_c = 1`, `g_t = 75`, `e_t = 0`, `K_p = K_r = 1`, `W_p = W_r = 1`, `C_{ENG} = 1`. -/
noncomputable def example2EnvRates : EnvironmentalRates where
  ap := 3 / 1000
  ar := 3 / 1000
  bp := 3 / 25
  br := 3 / 25
  cp := 7 / 5
  cr := 7 / 5
  Kp := 1
  Kr := 1
  Wp := 1
  Wr := 1
  tc := 1
  gt := 75
  et := 0
  cGHG := 2
  cENG := 1

/-- Definitional equality for `example2EnvRates`. -/
theorem example2EnvRates_def :
    example2EnvRates =
      ⟨3 / 1000, 3 / 1000, 3 / 25, 3 / 25, 7 / 5, 7 / 5, 1, 1, 1, 1, 1, 75, 0, 2, 1⟩ := by rfl

@[simp] theorem example2EnvRates_ap : example2EnvRates.ap = 3 / 1000 := by rfl
@[simp] theorem example2EnvRates_ar : example2EnvRates.ar = 3 / 1000 := by rfl
@[simp] theorem example2EnvRates_bp : example2EnvRates.bp = 3 / 25 := by rfl
@[simp] theorem example2EnvRates_br : example2EnvRates.br = 3 / 25 := by rfl
@[simp] theorem example2EnvRates_cp : example2EnvRates.cp = 7 / 5 := by rfl
@[simp] theorem example2EnvRates_cr : example2EnvRates.cr = 7 / 5 := by rfl
@[simp] theorem example2EnvRates_Kp : example2EnvRates.Kp = 1 := by rfl
@[simp] theorem example2EnvRates_Kr : example2EnvRates.Kr = 1 := by rfl
@[simp] theorem example2EnvRates_Wp : example2EnvRates.Wp = 1 := by rfl
@[simp] theorem example2EnvRates_Wr : example2EnvRates.Wr = 1 := by rfl
@[simp] theorem example2EnvRates_tc : example2EnvRates.tc = 1 := by rfl
@[simp] theorem example2EnvRates_gt : example2EnvRates.gt = 75 := by rfl
@[simp] theorem example2EnvRates_et : example2EnvRates.et = 0 := by rfl
@[simp] theorem example2EnvRates_cGHG : example2EnvRates.cGHG = 2 := by rfl
@[simp] theorem example2EnvRates_cENG : example2EnvRates.cENG = 1 := by rfl

/-- `example2Rates` satisfies all standing positivity assumptions. -/
theorem example2Rates_posAssumptions : example2Rates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, example2Rates_Dp, example2Rates_Dr,
    example2Rates_Sp, example2Rates_Sr, example2Rates_hp, example2Rates_hr,
    example2Rates_p, example2Rates_q, example2Rates_r]
  norm_num

/-- For `example2Rates`, the repaired-item return collection proportion satisfies `r < 1`. -/
theorem example2Rates_r_lt_one : example2Rates.r < 1 := by
  rw [example2Rates_r]; norm_num

/-- `example2EnvRates` satisfies all GHG positivity assumptions. -/
theorem example2EnvRates_posGHG : example2EnvRates.PosGHG := by
  simp only [EnvironmentalRates.posGHG_iff, example2EnvRates_ap, example2EnvRates_ar,
    example2EnvRates_cGHG, example2EnvRates_tc, example2EnvRates_gt, example2EnvRates_et]
  norm_num

/-- `example2EnvRates` satisfies all energy positivity assumptions. -/
theorem example2EnvRates_posEnergy : example2EnvRates.PosEnergy := by
  simp only [EnvironmentalRates.posEnergy_iff, example2EnvRates_Kp, example2EnvRates_Kr,
    example2EnvRates_Wp, example2EnvRates_Wr, example2EnvRates_cENG]
  norm_num

/-- `example2EnvRates` and `example2Rates` satisfy `b_p ≤ 2 a_p D_p`. -/
theorem example2EnvRates_bp_le :
    example2EnvRates.bp ≤ 2 * example2EnvRates.ap * example2Rates.Dp := by
  simp only [example2EnvRates_bp, example2EnvRates_ap, example2Rates_Dp]
  norm_num

/-- `example2EnvRates` and `example2Rates` satisfy `b_r ≤ 2 a_r D_r`. -/
theorem example2EnvRates_br_le :
    example2EnvRates.br ≤ 2 * example2EnvRates.ar * example2Rates.Dr := by
  simp only [example2EnvRates_br, example2EnvRates_ar, example2Rates_Dr]
  norm_num

/-- Feasibility of `(Q_p, Q_r, m, n, s) = (1000, 566, 1, 1, 1)` in `example2Rates.feasibleSet`. -/
theorem example2_decisionVec_mem_feasibleSet :
    decisionVec 1000 566 1 1 1 ∈ example2Rates.feasibleSet := by
  refine decisionVec_mem_feasibleSet_of_bounds example2Rates example2Rates_posAssumptions
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ <;>
    simp only [example2Rates_Dp, example2Rates_Dr, example2Rates_p, example2Rates_q,
      example2Rates_r, example2Rates_Sp, example2Rates_Sr, example2Rates_hp,
      example2Rates_hr] <;>
    norm_num

end Papers.arxiv_2509_19639
