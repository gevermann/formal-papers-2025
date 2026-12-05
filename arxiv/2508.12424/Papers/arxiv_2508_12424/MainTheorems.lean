module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import PaperLib.Analysis.FixedPoint.MawhinContinuation
public import Papers.arxiv_2508_12424.AlgebraicSystem
public import Papers.arxiv_2508_12424.PeriodicSimplexWitnesses

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Main Existence and Uniqueness Theorems for the Single-Peak Delayed Quasispecies Model

Formalization of Section 3 (`\label{sec:results}`) of Nolbert Morales and Edward A. Turner,
*Generalized Quasispecies Model with Time Delays and Periodic Fluctuations in Replication*
(`arXiv:2508.12424v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): interior root localization (`\label{Fromt}`), a priori frontier non-vanishing
(`\label{cots1}`), periodic existence under `[S]`, `[C]`, and `ContinuousOn ψ (Icc 0 1)` via
`FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_regular` (`\label{TeoP}`), and
equal-mutation uniqueness with witness and counterexample (`\label{TeoS}`).

## Main declarations

- `Papers.arxiv_2508_12424.mem_Icc_of_algMap_eq_zero`
- `Papers.arxiv_2508_12424.no_fixedPt_twoSpecies_mawhinHomotopyMap_frontier`
- `Papers.arxiv_2508_12424.no_fixedPt_quasispecies_mawhinHomotopyMap_frontier`
- `Papers.arxiv_2508_12424.mem_omegaBox_of_mem_closure_omegaBox_of_fixedPt`
- `Papers.arxiv_2508_12424.exists_periodic_quasispeciesSol_of_conditionS_conditionC`
- `Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_of_eta_eq_nu`
- `Papers.arxiv_2508_12424.exists_eta_eq_nu_quasispecies_witness`
- `Papers.arxiv_2508_12424.exists_not_quasispeciesSol_const_eta`

## Source correspondence

- `main.tex` (`arXiv:2508.12424v1`), Section `\label{sec:results}`:
  - `\label{Fromt}`: `Papers.arxiv_2508_12424.mem_Icc_of_algMap_eq_zero`.
  - `\label{cots1}`: `Papers.arxiv_2508_12424.no_fixedPt_quasispecies_mawhinHomotopyMap_frontier`.
  - `\label{TeoP}`:
    `Papers.arxiv_2508_12424.exists_periodic_quasispeciesSol_of_conditionS_conditionC`.
  - `\label{TeoS}`: `Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_of_eta_eq_nu`.

## Formalization notes

- In `arXiv:2508.12424v1` (lines 294 and 428), Theorem `\label{TeoS}` states that when
  $0 < \eta = \nu < 1$, the unique positive $T$-periodic solution is $x_0 = x_1 = \eta$ (writing
  $\dot{x}_1 = (\eta - x_1)\Phi_2(\mathbf{x})$ in `\eqref{Sist_simpli}`). Since $Q_{01} = 1 - q =
  1 - \eta$ and $Q_{11} = 1 - p = 1 - \eta$, the second equation is actually
  $\dot{x}_1 = (1 - \eta - x_1)\Phi_2(\mathbf{x})$, so the unique positive $T$-periodic solution is
  $(x_0, x_1) = (\eta, 1 - \eta)$ (coinciding with $(\eta, \eta)$ only when $\eta = 1/2$).
  `Papers.arxiv_2508_12424.exists_not_quasispeciesSol_const_eta` refutes the literal
  $(\eta, \eta)$ formula at $\eta = 1/3$, and
  `Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_of_eta_eq_nu` proves the
  repaired characterization.
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Interior root localization (`\label{Fromt}`) -/

private lemma periodicAverage_pos_of_pos {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) : 0 < ODE.periodicAverage T g := by
  rw [ODE.periodicAverage_def]
  exact mul_pos (inv_pos.mpr hT) (intervalIntegral.integral_pos hT hg_cont.continuousOn
    (fun t _ ↦ (hg_pos t).le) ⟨0, ⟨le_rfl, hT.le⟩, hg_pos 0⟩)

/-- Any interior root `(x, y) ∈ (0, 1) × (0, 1)` of the time-averaged algebraic system
`\eqref{sist}` satisfies `x + y = 1` and lies in `[η, ν] × [1 - ν, 1 - η]`. -/
theorem mem_Icc_of_algMap_eq_zero {T : ℝ} (hT : 0 < T) {f₀ f₁ q p ψ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hroot : algMap T f₀ f₁ q p ψ (x, y) = 0) :
    x + y = 1 ∧ x ∈ Icc (etaBound T q p) (nuBound T q p) ∧
      y ∈ Icc (1 - nuBound T q p) (1 - etaBound T q p) := by
  rw [algMap_apply] at hroot
  have h0 : algEq0 T f₀ f₁ q p ψ x y = 0 := congrArg Prod.fst hroot
  have h1 : algEq1 T f₀ f₁ q p ψ x y = 0 := congrArg Prod.snd hroot
  have ha₀ := periodicAverage_pos_of_pos hT hf₀c hf₀_pos
  have ha₁ := periodicAverage_pos_of_pos hT hf₁c hf₁_pos
  have hψx : 0 < ψ x := hψ_pos x hx
  have hψy : 0 < ψ y := hψ_pos y hy
  have hsum_eq : x + y = 1 := by
    have hadd : (1 - (x + y)) *
        (ODE.periodicAverage T f₀ * ψ x + ODE.periodicAverage T f₁ * ψ y) = 0 := by
      calc _ = algEq0 T f₀ f₁ q p ψ x y + algEq1 T f₀ f₁ q p ψ x y := by
              rw [algEq0_def, algEq1_def]; ring
        _ = 0 := by rw [h0, h1, add_zero]
    rcases mul_eq_zero.mp hadd with h1xy | hphi
    · linarith
    · exfalso; nlinarith
  have hi₀ := hf₀c.intervalIntegrable (μ := volume) 0 T
  have hi₁ := hf₁c.intervalIntegrable (μ := volume) 0 T
  have hiq : IntervalIntegrable (fun t ↦ q t * f₀ t) volume 0 T :=
    (hqc.mul hf₀c).intervalIntegrable 0 T
  have hip : IntervalIntegrable (fun t ↦ p t * f₁ t) volume 0 T :=
    (hpc.mul hf₁c).intervalIntegrable 0 T
  have hbal : ψ y * ODE.periodicAverage T (fun t ↦ f₁ t * (p t - x)) =
      ψ x * ODE.periodicAverage T (fun t ↦ f₀ t * (x - q t)) := by
    rw [show (fun t ↦ f₁ t * (p t - x)) = fun t ↦ p t * f₁ t - x * f₁ t from
        funext fun t ↦ by ring,
      ODE.periodicAverage_sub hip (hi₁.const_mul x), ODE.periodicAverage_const_mul,
      show (fun t ↦ f₀ t * (x - q t)) = fun t ↦ x * f₀ t - q t * f₀ t from
        funext fun t ↦ by ring,
      ODE.periodicAverage_sub (hi₀.const_mul x) hiq, ODE.periodicAverage_const_mul]
    rw [algEq0_def] at h0; linarith
  have hx_ge : etaBound T q p ≤ x := by
    by_contra hlt; push Not at hlt
    have hlhs : 0 < ψ y * ODE.periodicAverage T (fun t ↦ f₁ t * (p t - x)) :=
      mul_pos hψy (periodicAverage_pos_of_pos hT (hf₁c.mul (hpc.sub continuous_const)) fun t ↦
        mul_pos (hf₁_pos t) (sub_pos.mpr (hlt.trans_le (etaBound_le_p hT hpc hpp t))))
    have hrhs : 0 < ψ x * ODE.periodicAverage T (fun t ↦ f₀ t * (q t - x)) :=
      mul_pos hψx (periodicAverage_pos_of_pos hT (hf₀c.mul (hqc.sub continuous_const)) fun t ↦
        mul_pos (hf₀_pos t) (sub_pos.mpr (hlt.trans_le (etaBound_le_q hT hqc hqp t))))
    rw [show (fun t ↦ f₀ t * (x - q t)) = fun t ↦ -(f₀ t * (q t - x)) from funext fun t ↦ by ring,
      ODE.periodicAverage_neg] at hbal
    nlinarith
  have hx_le : x ≤ nuBound T q p := by
    by_contra hlt; push Not at hlt
    have hlhs : 0 < ψ y * ODE.periodicAverage T (fun t ↦ f₁ t * (x - p t)) :=
      mul_pos hψy (periodicAverage_pos_of_pos hT (hf₁c.mul (continuous_const.sub hpc)) fun t ↦
        mul_pos (hf₁_pos t) (sub_pos.mpr ((p_le_nuBound hT hpc hpp t).trans_lt hlt)))
    have hrhs : 0 < ψ x * ODE.periodicAverage T (fun t ↦ f₀ t * (x - q t)) :=
      mul_pos hψx (periodicAverage_pos_of_pos hT (hf₀c.mul (continuous_const.sub hqc)) fun t ↦
        mul_pos (hf₀_pos t) (sub_pos.mpr ((q_le_nuBound hT hqc hqp t).trans_lt hlt)))
    rw [show (fun t ↦ f₁ t * (p t - x)) = fun t ↦ -(f₁ t * (x - p t)) from funext fun t ↦ by ring,
      ODE.periodicAverage_neg] at hbal
    nlinarith
  exact ⟨hsum_eq, ⟨hx_ge, hx_le⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 2. A priori frontier non-vanishing (`\label{cots1}`) -/

private lemma periodicEval_mem_Ioo_of_mem_frontier_omegaBox {T : ℝ} [Fact (0 < T)]
    {η ν ε : ℝ} (hε_lt : ε < min η (1 - ν))
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)} (hx : x ∈ frontier (omegaBox T η ν ε)) (t : ℝ) :
    periodicEval x.1 t ∈ Ioo 0 1 ∧ periodicEval x.2 t ∈ Ioo 0 1 := by
  obtain ⟨⟨h1, h2⟩, _⟩ := mem_frontier_omegaBox_periodicEval_imp hx
  have hε_η : ε < η := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_ν : ε < 1 - ν := lt_of_lt_of_le hε_lt (min_le_right _ _)
  exact ⟨⟨by linarith [(h1 t).1], by linarith [(h1 t).2]⟩,
    ⟨by linarith [(h2 t).1], by linarith [(h2 t).2]⟩⟩

private lemma hasDerivAt_periodicEval_eq_zero_of_isMinOn {T : ℝ} (θ : C(AddCircle T, ℝ))
    (v : ℝ → ℝ) {t₀ : ℝ} (hd : ∀ t, HasDerivAt (periodicEval θ) (v t) t)
    (hmin : ∀ t, periodicEval θ t₀ ≤ periodicEval θ t) : v t₀ = 0 :=
  (IsMinOn.isLocalMin (fun t _ ↦ hmin t) univ_mem).hasDerivAt_eq_zero (hd t₀)

private lemma hasDerivAt_periodicEval_eq_zero_of_isMaxOn {T : ℝ} (θ : C(AddCircle T, ℝ))
    (v : ℝ → ℝ) {t₀ : ℝ} (hd : ∀ t, HasDerivAt (periodicEval θ) (v t) t)
    (hmax : ∀ t, periodicEval θ t ≤ periodicEval θ t₀) : v t₀ = 0 :=
  (IsMaxOn.isLocalMax (fun t _ ↦ hmax t) univ_mem).hasDerivAt_eq_zero (hd t₀)

/-- General a priori frontier non-vanishing on `frontier (omegaBox T η ν ε)` for any two-species
Nemytskii operator whose delayed factors `g₀, g₁` are strictly positive on `frontier (omegaBox ...)`
and whose time-averaged constant action `projQ ∘ N_op` matches `(algEq0, algEq1)`. -/
theorem no_fixedPt_twoSpecies_mawhinHomotopyMap_frontier {T : ℝ} [Fact (0 < T)]
    {f₀ f₁ q p ψ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    {g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ}
    (hg₀c : ∀ x, Continuous (g₀ x)) (hg₀p : ∀ x, Function.Periodic (g₀ x) T)
    (hg₁c : ∀ x, Continuous (g₁ x)) (hg₁p : ∀ x, Function.Periodic (g₁ x) T)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < min (etaBound T q p) (1 - nuBound T q p))
    (hg_pos : ∀ x ∈ frontier (omegaBox T (etaBound T q p) (nuBound T q p) ε),
      ∀ t : ℝ, 0 < g₀ x t ∧ 0 < g₁ x t)
    (hQ_const : ∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
      projQ (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        g₀ g₁ hg₀c hg₀p hg₁c hg₁p (constPair a b)) =
      constPair (algEq0 T f₀ f₁ q p ψ a b) (algEq1 T f₀ f₁ q p ψ a b))
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx : x ∈ frontier (omegaBox T (etaBound T q p) (nuBound T q p) ε)) :
    mawhinHomotopyMap (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      g₀ g₁ hg₀c hg₀p hg₁c hg₁p) lam x ≠ x := by
  intro hfix
  have hT : 0 < T := Fact.out
  let η : ℝ := etaBound T q p
  let ν : ℝ := nuBound T q p
  let N_op := twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
    g₀ g₁ hg₀c hg₀p hg₁c hg₁p
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · rw [mawhinHomotopyMap_zero] at hfix
    let a : ℝ := x.1 0 + circleAvg (N_op x).1
    let b : ℝ := x.2 0 + circleAvg (N_op x).2
    have hx_const : x = constPair a b := hfix.symm
    have hab_Ioo := periodicEval_mem_Ioo_of_mem_frontier_omegaBox hε_lt hx 0
    have ha_Ioo : a ∈ Ioo 0 1 := by
      have ha0 : a = periodicEval x.1 0 := by
        simpa [periodicEval_apply, constPair_fst] using
          (DFunLike.congr_fun (congrArg Prod.fst hx_const) (0 : AddCircle T)).symm
      exact ha0 ▸ hab_Ioo.1
    have hb_Ioo : b ∈ Ioo 0 1 := by
      have hb0 : b = periodicEval x.2 0 := by
        simpa [periodicEval_apply, constPair_snd] using
          (DFunLike.congr_fun (congrArg Prod.snd hx_const) (0 : AddCircle T)).symm
      exact hb0 ▸ hab_Ioo.2
    have havg1 : circleAvg (N_op x).1 = 0 := by
      have h0 := DFunLike.congr_fun (congrArg Prod.fst hfix) (0 : AddCircle T)
      simp only [Prod.fst_add, projP_apply, projQ_apply, constPair_fst,
        ContinuousMap.add_apply, ContinuousMap.const_apply] at h0; linarith
    have havg2 : circleAvg (N_op x).2 = 0 := by
      have h0 := DFunLike.congr_fun (congrArg Prod.snd hfix) (0 : AddCircle T)
      simp only [Prod.snd_add, projP_apply, projQ_apply, constPair_snd,
        ContinuousMap.add_apply, ContinuousMap.const_apply] at h0; linarith
    have hQab := hQ_const a b ha_Ioo hb_Ioo; rw [← hx_const] at hQab
    have hroot : algMap T f₀ f₁ q p ψ (a, b) = 0 := by
      rw [algMap_apply]; ext
      · have h1 := DFunLike.congr_fun (congrArg Prod.fst hQab) (0 : AddCircle T)
        simp only [projQ_apply, constPair_fst, ContinuousMap.const_apply] at h1
        exact h1.symm.trans havg1
      · have h2 := DFunLike.congr_fun (congrArg Prod.snd hQab) (0 : AddCircle T)
        simp only [projQ_apply, constPair_snd, ContinuousMap.const_apply] at h2
        exact h2.symm.trans havg2
    obtain ⟨_, ha_Icc, hb_Icc⟩ := mem_Icc_of_algMap_eq_zero hT hf₀_pos hf₀c hf₁_pos hf₁c
      hqc hqp hpc hpp hψ_pos ha_Ioo hb_Ioo hroot
    have hx_in : x ∈ omegaBox T η ν ε := by
      rw [hx_const, mem_omegaBox_iff]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp only [constPair_fst, constPair_snd,
        ContinuousMap.const_apply]
      · exact ⟨by linarith [ha_Icc.1], by linarith [ha_Icc.2]⟩
      · exact ⟨by linarith [hb_Icc.1], by linarith [hb_Icc.2]⟩
    exact (isOpen_omegaBox (T := T) η ν ε).interior_eq ▸ hx.2 <| hx_in
  · have hderiv := (fixedPt_mawhinHomotopyMap_pos_iff N_op hlam_pos x).mp hfix.symm
    obtain ⟨⟨hb1, hb2⟩, hatt⟩ := mem_frontier_omegaBox_periodicEval_imp hx
    rcases hatt with ⟨t, ht | ht⟩ | ⟨t, ht | ht⟩
    · have hN0 := (mul_eq_zero.mp (hasDerivAt_periodicEval_eq_zero_of_isMinOn x.1
        (fun s ↦ lam * periodicEval (N_op x).1 s)
        (fun s ↦ (hderiv s).1) fun s ↦ ht ▸ (hb1 s).1)).resolve_left hlam_pos.ne'
      rw [periodicEval_twoSpeciesNemytskii_fst, twoSpeciesRhsPair_fst, ht] at hN0
      have hpos1 : 0 < f₁ t * g₁ x t * (p t - (η - ε)) :=
        mul_pos (mul_pos (hf₁_pos t) (hg_pos x hx t).2)
          (sub_pos.mpr (by linarith [etaBound_le_p hT (q := q) hpc hpp t]))
      have hpos0 : 0 < f₀ t * g₀ x t * (q t - (η - ε)) :=
        mul_pos (mul_pos (hf₀_pos t) (hg_pos x hx t).1)
          (sub_pos.mpr (by linarith [etaBound_le_q hT (p := p) hqc hqp t]))
      linarith
    · have hN0 := (mul_eq_zero.mp (hasDerivAt_periodicEval_eq_zero_of_isMaxOn x.1
        (fun s ↦ lam * periodicEval (N_op x).1 s)
        (fun s ↦ (hderiv s).1) fun s ↦ ht ▸ (hb1 s).2)).resolve_left hlam_pos.ne'
      rw [periodicEval_twoSpeciesNemytskii_fst, twoSpeciesRhsPair_fst, ht] at hN0
      have hpos1 : 0 < f₁ t * g₁ x t * ((ν + ε) - p t) :=
        mul_pos (mul_pos (hf₁_pos t) (hg_pos x hx t).2)
          (sub_pos.mpr (by linarith [p_le_nuBound hT (q := q) hpc hpp t]))
      have hpos0 : 0 < f₀ t * g₀ x t * ((ν + ε) - q t) :=
        mul_pos (mul_pos (hf₀_pos t) (hg_pos x hx t).1)
          (sub_pos.mpr (by linarith [q_le_nuBound hT (p := p) hqc hqp t]))
      linarith
    · have hN0 := (mul_eq_zero.mp (hasDerivAt_periodicEval_eq_zero_of_isMinOn x.2
        (fun s ↦ lam * periodicEval (N_op x).2 s)
        (fun s ↦ (hderiv s).2) fun s ↦ ht ▸ (hb2 s).1)).resolve_left hlam_pos.ne'
      rw [periodicEval_twoSpeciesNemytskii_snd, twoSpeciesRhsPair_snd, ht] at hN0
      have hpos1 : 0 < f₁ t * g₁ x t * ((1 - p t) - (1 - ν - ε)) :=
        mul_pos (mul_pos (hf₁_pos t) (hg_pos x hx t).2)
          (sub_pos.mpr (by linarith [p_le_nuBound hT (q := q) hpc hpp t]))
      have hpos0 : 0 < f₀ t * g₀ x t * ((1 - q t) - (1 - ν - ε)) :=
        mul_pos (mul_pos (hf₀_pos t) (hg_pos x hx t).1)
          (sub_pos.mpr (by linarith [q_le_nuBound hT (p := p) hqc hqp t]))
      linarith
    · have hN0 := (mul_eq_zero.mp (hasDerivAt_periodicEval_eq_zero_of_isMaxOn x.2
        (fun s ↦ lam * periodicEval (N_op x).2 s)
        (fun s ↦ (hderiv s).2) fun s ↦ ht ▸ (hb2 s).2)).resolve_left hlam_pos.ne'
      rw [periodicEval_twoSpeciesNemytskii_snd, twoSpeciesRhsPair_snd, ht] at hN0
      have hpos1 : 0 < f₁ t * g₁ x t * ((1 - η + ε) - (1 - p t)) :=
        mul_pos (mul_pos (hf₁_pos t) (hg_pos x hx t).2)
          (sub_pos.mpr (by linarith [etaBound_le_p hT (q := q) hpc hpp t]))
      have hpos0 : 0 < f₀ t * g₀ x t * ((1 - η + ε) - (1 - q t)) :=
        mul_pos (mul_pos (hf₀_pos t) (hg_pos x hx t).1)
          (sub_pos.mpr (by linarith [etaBound_le_q hT (p := p) hqc hqp t]))
      linarith

/-- Lemma `\label{cots1}`: for `0 < η ≤ ν < 1`, `ContinuousOn ψ (Icc 0 1)`, and
`0 < ε < min η (1 - ν)`, the Mawhin homotopy for `quasispeciesNemytskii` has no fixed points on
`frontier (omegaBox T η ν ε)` for any `λ ∈ [0, 1]`. -/
theorem no_fixedPt_quasispecies_mawhinHomotopyMap_frontier {T : ℝ} [Fact (0 < T)]
    {f₀ f₁ q p τ₀ τ₁ ψ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T)
    (hψc : ContinuousOn ψ (Icc 0 1)) (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < min (etaBound T q p) (1 - nuBound T q p))
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx : x ∈ frontier (omegaBox T (etaBound T q p) (nuBound T q p) ε)) :
    mawhinHomotopyMap (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc) lam x ≠ x := by
  rw [quasispeciesNemytskii_def]
  exact no_fixedPt_twoSpecies_mawhinHomotopyMap_frontier hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p
    hqc hqp hpc hpp hψ_pos _ _ _ _ hε_pos hε_lt
    (fun _ hy t ↦ by
      have h1 := (periodicEval_mem_Ioo_of_mem_frontier_omegaBox hε_lt hy (t - τ₀ t)).1
      have h2 := (periodicEval_mem_Ioo_of_mem_frontier_omegaBox hε_lt hy (t - τ₁ t)).2
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h1),
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h2)]
      exact ⟨hψ_pos _ h1, hψ_pos _ h2⟩)
    (fun a b ha hb ↦ by
      rw [← quasispeciesNemytskii_def]
      exact projQ_quasispeciesNemytskii_constPair_of_mem_Icc T f₀ f₁ q p
        hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc
        (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb))
    hlam hx

/-- Any fixed point `x ∈ closure (omegaBox T η ν ε)` of `mawhinHomotopyMap` lies in the open box
`omegaBox T η ν ε`. -/
theorem mem_omegaBox_of_mem_closure_omegaBox_of_fixedPt {T : ℝ} [Fact (0 < T)]
    {f₀ f₁ q p τ₀ τ₁ ψ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T)
    (hψc : ContinuousOn ψ (Icc 0 1)) (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < min (etaBound T q p) (1 - nuBound T q p))
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx : x ∈ closure (omegaBox T (etaBound T q p) (nuBound T q p) ε))
    (hfix : mawhinHomotopyMap (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
      hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc) lam x = x) :
    x ∈ omegaBox T (etaBound T q p) (nuBound T q p) ε := by
  by_contra hnot
  have hfront : x ∈ frontier (omegaBox T (etaBound T q p) (nuBound T q p) ε) := by
    rw [(isOpen_omegaBox _ _ _).frontier_eq]
    exact ⟨hx, hnot⟩
  exact no_fixedPt_quasispecies_mawhinHomotopyMap_frontier hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p
    hqc hqp hpc hpp hτ₀c hτ₀p hτ₁c hτ₁p hψc hψ_pos hε_pos hε_lt hlam hfront hfix

/-! ### 3. Main existence theorem (`\label{TeoP}`) -/

private lemma reduced_mawhinHomotopyMap_zero_eq_neg_algMap_at {T : ℝ} [Fact (0 < T)]
    {f₀ f₁ q p ψ : ℝ → ℝ}
    (N_op : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)))
    {xy : ℝ × ℝ}
    (hQ : projQ (N_op (constPair xy.1 xy.2)) =
      constPair (algEq0 T f₀ f₁ q p ψ xy.1 xy.2) (algEq1 T f₀ f₁ q p ψ xy.1 xy.2)) :
    xy - projPRangeEquiv.symm (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
      (mawhinHomotopyMap N_op 0 (projPRangeEquiv (T := T) xy).1)) =
      -algMap T f₀ f₁ q p ψ xy := by
  ext
  · change xy.1 - (mawhinHomotopyMap N_op 0 (constPair xy.1 xy.2)).1 0 =
      -(algMap T f₀ f₁ q p ψ xy).1
    rw [mawhinHomotopyMap_zero, projP_apply, hQ, algMap_def]
    simp only [constPair_fst, Prod.fst_add, ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring
  · change xy.2 - (mawhinHomotopyMap N_op 0 (constPair xy.1 xy.2)).2 0 =
      -(algMap T f₀ f₁ q p ψ xy).2
    rw [mawhinHomotopyMap_zero, projP_apply, hQ, algMap_def]
    simp only [constPair_snd, Prod.snd_add, ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring

private lemma exists_fixedPt_quasispeciesOp_in_omegaBox {T : ℝ} [Fact (0 < T)]
    {f₀ f₁ q p τ₀ τ₁ ψ ψ' : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T)
    (hψc : ContinuousOn ψ (Icc 0 1)) (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    (hψ_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt ψ (ψ' u) u)
    (hC : ConditionC T f₀ f₁ q p ψ ψ')
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < min (etaBound T q p) (1 - nuBound T q p)) :
    ∃ x ∈ omegaBox T (etaBound T q p) (nuBound T q p) ε,
      mawhinOp (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc) x = x := by
  have hT : 0 < T := Fact.out
  let η : ℝ := etaBound T q p; let ν : ℝ := nuBound T q p
  let N_op := quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
    τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc
  let Ω := omegaBox T η ν ε
  let H : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) →
      (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) := fun tx ↦ mawhinHomotopyMap N_op tx.1 tx.2
  obtain ⟨hC_det, hfin, hsum⟩ := (conditionC_iff T f₀ f₁ q p ψ ψ').mp hC
  have hred : ∀ xy : ℝ × ℝ, xy.1 ∈ Icc 0 1 → xy.2 ∈ Icc 0 1 →
      xy - projPRangeEquiv.symm (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
        (H (0, (projPRangeEquiv (T := T) xy).1))) = -algMap T f₀ f₁ q p ψ xy := fun xy hx hy ↦
    reduced_mawhinHomotopyMap_zero_eq_neg_algMap_at N_op
      (projQ_quasispeciesNemytskii_constPair_of_mem_Icc T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
        hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc hx hy)
  have hzeros : ∀ xy : ℝ × ℝ, xy ∈ hfin.toFinset ↔
      (projPRangeEquiv (T := T) xy).1 ∈ Ω ∧
        xy - projPRangeEquiv.symm
          (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
            (H (0, (projPRangeEquiv xy).1))) = 0 := by
    intro xy
    have hmem_Ω : (projPRangeEquiv (T := T) xy).1 ∈ Ω ↔
        xy ∈ Ioo (η - ε) (ν + ε) ×ˢ Ioo (1 - ν - ε) (1 - η + ε) := by
      simp only [Ω, projPRangeEquiv_apply_val, mem_omegaBox_iff, constPair_fst, constPair_snd,
        ContinuousMap.const_apply, forall_const, mem_prod]
    have hε_η : ε < η := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_ν : ε < 1 - ν := lt_of_lt_of_le hε_lt (min_le_right _ _)
    rw [Set.Finite.mem_toFinset, mem_algRootSet_iff, hmem_Ω]
    refine ⟨fun ⟨hIoo01, hmap⟩ ↦ ?_, fun ⟨hIooε, hzero⟩ ↦ ?_⟩
    · obtain ⟨_, hx_Icc, hy_Icc⟩ := mem_Icc_of_algMap_eq_zero hT hf₀_pos hf₀c hf₁_pos hf₁c
        hqc hqp hpc hpp hψ_pos hIoo01.1 hIoo01.2 hmap
      refine ⟨⟨⟨by linarith [hx_Icc.1], by linarith [hx_Icc.2]⟩,
        ⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩⟩, ?_⟩
      rw [hred xy (Ioo_subset_Icc_self hIoo01.1) (Ioo_subset_Icc_self hIoo01.2), hmap, neg_zero]
    · have hIoo01 : xy ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨⟨by linarith [hIooε.1.1], by linarith [hIooε.1.2]⟩,
          ⟨by linarith [hIooε.2.1], by linarith [hIooε.2.2]⟩⟩
      rw [hred xy (Ioo_subset_Icc_self hIoo01.1) (Ioo_subset_Icc_self hIoo01.2), neg_eq_zero]
        at hzero
      exact ⟨hIoo01, hzero⟩
  have hN_cont : Continuous N_op := continuous_quasispeciesNemytskii T f₀ f₁ q p
    hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc
  have hN_bd := bounded_quasispeciesNemytskii_image_closure T f₀ f₁ q p
    hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc
    (isBounded_omegaBox η ν ε)
  exact FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_regular
    (projP (T := T)) projP_idem (projPRangeEquiv (T := T))
    (isOpen_omegaBox η ν ε) (isBounded_omegaBox η ν ε)
    (continuousOn_mawhinHomotopyMap hN_cont.continuousOn)
    (isCompact_closure_mawhinHomotopyMap_image (isBounded_omegaBox η ν ε) hN_bd)
    (fun lam hlam y hy ↦ no_fixedPt_quasispecies_mawhinHomotopyMap_frontier
      hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp
      hτ₀c hτ₀p hτ₁c hτ₁p hψc hψ_pos hε_pos hε_lt hlam hy)
    (fun y _ ↦ mawhinHomotopyMap_zero_mem_range_projP N_op y)
    hzeros
    (fun xy hxy ↦ by
      have hmem := (mem_algRootSet_iff.mp ((Set.Finite.mem_toFinset hfin).mp hxy)).1
      have hev : (fun z : ℝ × ℝ ↦ z - projPRangeEquiv.symm
          (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
            (H (0, (projPRangeEquiv (T := T) z).1)))) =ᶠ[𝓝 xy]
          fun z ↦ -algMap T f₀ f₁ q p ψ z := by
        filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem] with z hz
        exact hred z (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hz.2)
      exact (hasFDerivAt_neg_algMap T f₀ f₁ q p ψ ψ'
        (hψ_deriv xy.1 hmem.1) (hψ_deriv xy.2 hmem.2)).congr_of_eventuallyEq hev)
    (fun xy hxy ↦ by
      rw [ContinuousLinearMap.det, det_negAlgMapFDeriv]
      exact hC_det xy ((Set.Finite.mem_toFinset hfin).mp hxy))
    (by
      have hdet_eq : ∀ xy : ℝ × ℝ,
          (-algMapFDeriv T f₀ f₁ q p ψ ψ' xy.1 xy.2).det = algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2 :=
        fun xy ↦ det_negAlgMapFDeriv T f₀ f₁ q p ψ ψ' xy.1 xy.2
      simpa only [hdet_eq] using hsum)

/-- **Theorem 1 (`\label{TeoP}`)**: Assume $0 < \eta \le \nu < 1$ (in particular
$0 < \eta < \nu < 1$), `ContinuousOn ψ (Icc 0 1)`, and conditions `[S]` and `[C]` hold for the
two-species single-peak delayed quasispecies system `\eqref{eq:SistPrincipal}` ($n = 1$). Then there
exists at least one $T$-periodic positive solution $(x_0, x_1)$ satisfying
$\eta \le x_0(t) \le \nu$, $1 - \nu \le x_1(t) \le 1 - \eta$, and $x_0(t) + x_1(t) = 1$ for all
$t \in \mathbb{R}$. -/
theorem exists_periodic_quasispeciesSol_of_conditionS_conditionC {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₀ τ₁ ψ ψ' : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T)
    (hψc : ContinuousOn ψ (Icc 0 1)) (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    (hψ_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt ψ (ψ' u) u)
    (hη_pos : 0 < etaBound T q p)
    (hν_lt_one : nuBound T q p < 1)
    (hS : ConditionS T f₀ f₁ q p ψ) (hC : ConditionC T f₀ f₁ q p ψ ψ') :
    ∃ x₀ x₁ : ℝ → ℝ,
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ ![x₀, x₁] ∧
      Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
      ∀ t : ℝ, x₀ t ∈ Icc (etaBound T q p) (nuBound T q p) ∧
        x₁ t ∈ Icc (1 - nuBound T q p) (1 - etaBound T q p) ∧ x₀ t + x₁ t = 1 := by
  have : Fact (0 < T) := ⟨hT⟩
  obtain ⟨_, _⟩ := (conditionS_iff T f₀ f₁ q p ψ).mp hS
  let η : ℝ := etaBound T q p; let ν : ℝ := nuBound T q p
  let N_op := quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
    τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc
  let ε₀ : ℝ := min η (1 - ν) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (lt_min hη_pos (sub_pos.mpr hν_lt_one))
  have hε₀_lt : ε₀ < min η (1 - ν) := half_lt_self (lt_min hη_pos (sub_pos.mpr hν_lt_one))
  let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 1)
  have hε_le_ε₀ : ∀ k : ℕ, ε k ≤ ε₀ := fun k ↦
    div_le_self hε₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hex_k : ∀ k : ℕ, ∃ x ∈ omegaBox T η ν (ε k), mawhinOp N_op x = x := fun k ↦
    exists_fixedPt_quasispeciesOp_in_omegaBox hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p
      hqc hqp hpc hpp hτ₀c hτ₀p hτ₁c hτ₁p hψc hψ_pos hψ_deriv hC
      (div_pos hε₀_pos (by positivity)) ((hε_le_ε₀ k).trans_lt hε₀_lt)
  choose xseq hxseq_mem hxseq_fix using hex_k
  let Ω₀ := omegaBox T η ν ε₀
  let K := closure ((fun tx : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦
    mawhinHomotopyMap N_op tx.1 tx.2) '' (Icc 0 1 ×ˢ closure Ω₀))
  have hN_cont : Continuous N_op := continuous_quasispeciesNemytskii T f₀ f₁ q p
    hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc
  have hK_comp : IsCompact K := isCompact_closure_mawhinHomotopyMap_image
    (isBounded_omegaBox η ν ε₀)
    (bounded_quasispeciesNemytskii_image_closure T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
      hqc hqp hpc hpp τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc (isBounded_omegaBox η ν ε₀))
  have hxseq_K : ∀ k : ℕ, xseq k ∈ K := fun k ↦ by
    have hx_Ω₀ : xseq k ∈ Ω₀ := by
      have hk := (mem_omegaBox_iff _).mp (hxseq_mem k)
      rw [mem_omegaBox_iff]
      exact ⟨fun z ↦ ⟨by linarith [(hk.1 z).1, hε_le_ε₀ k], by linarith [(hk.1 z).2, hε_le_ε₀ k]⟩,
        fun z ↦ ⟨by linarith [(hk.2 z).1, hε_le_ε₀ k], by linarith [(hk.2 z).2, hε_le_ε₀ k]⟩⟩
    rw [← hxseq_fix k, ← mawhinHomotopyMap_one]
    exact subset_closure ⟨(1, xseq k), ⟨⟨zero_le_one, le_rfl⟩, subset_closure hx_Ω₀⟩, rfl⟩
  obtain ⟨xstar, -, φ, hφ_mono, hxstar_lim⟩ := hK_comp.tendsto_subseq hxseq_K
  have hA_cont : Continuous (mawhinOp N_op) := by
    rw [show mawhinOp N_op = fun y ↦ projP y + projQ (N_op y) + compIntZeroMean (N_op y) from
      funext fun y ↦ by rw [← mawhinHomotopyMap_one, mawhinHomotopyMap_eq, one_smul]]
    exact (projP.continuous.add (projQ.continuous.comp hN_cont)).add
      (compIntZeroMean.continuous.comp hN_cont)
  have hxstar_fix : mawhinOp N_op xstar = xstar :=
    tendsto_nhds_unique ((hA_cont.continuousAt.tendsto.comp hxstar_lim).congr fun m ↦
      hxseq_fix (φ m)) hxstar_lim
  have hε_lim : Tendsto (fun m ↦ ε (φ m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ε₀ * (1 / ((φ m : ℝ) + 1))) atTop (𝓝 (ε₀ * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    simpa only [ε, mul_one_div, mul_zero] using h1
  have hxstar_box : ∀ t : ℝ,
      periodicEval xstar.1 t ∈ Icc η ν ∧ periodicEval xstar.2 t ∈ Icc (1 - ν) (1 - η) := by
    intro t
    have hlim1 : Tendsto (fun m ↦ periodicEval (xseq (φ m)).1 t) atTop
        (𝓝 (periodicEval xstar.1 t)) :=
      ((continuous_eval_const (t : AddCircle T)).comp continuous_fst).continuousAt.tendsto.comp
        hxstar_lim
    have hlim2 : Tendsto (fun m ↦ periodicEval (xseq (φ m)).2 t) atTop
        (𝓝 (periodicEval xstar.2 t)) :=
      ((continuous_eval_const (t : AddCircle T)).comp continuous_snd).continuousAt.tendsto.comp
        hxstar_lim
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_of_tendsto_of_tendsto'
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hε_lim) hlim1
        fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).1 _).1.le
    · exact le_of_tendsto_of_tendsto' hlim1
        (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
        fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).1 _).2.le
    · exact le_of_tendsto_of_tendsto'
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hε_lim) hlim2
        fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).2 _).1.le
    · exact le_of_tendsto_of_tendsto' hlim2
        (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
        fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).2 _).2.le
  have hxstar_Ioo : ∀ t : ℝ,
      periodicEval xstar.1 t ∈ Ioo 0 1 ∧ periodicEval xstar.2 t ∈ Ioo 0 1 := fun t ↦
    ⟨⟨hη_pos.trans_le (hxstar_box t).1.1, (hxstar_box t).1.2.trans_lt hν_lt_one⟩,
      ⟨(sub_pos.mpr hν_lt_one).trans_le (hxstar_box t).2.1,
        (hxstar_box t).2.2.trans_lt (by linarith)⟩⟩
  have hsol : IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ
      ![periodicEval xstar.1, periodicEval xstar.2] :=
    (fixedPt_quasispeciesNemytskii_iff_of_mem_Icc T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc fun t ↦
        ⟨Ioo_subset_Icc_self (hxstar_Ioo t).1, Ioo_subset_Icc_self (hxstar_Ioo t).2⟩).mp
      hxstar_fix.symm
  have hQ_markov : ∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    twoSpeciesMatrix_mem_rowStochastic
      (fun t ↦ ⟨hη_pos.le.trans (etaBound_le_q hT hqc hqp t),
        (q_le_nuBound hT hqc hqp t).trans hν_lt_one.le⟩)
      (fun t ↦ ⟨hη_pos.le.trans (etaBound_le_p hT hpc hpp t),
        (p_le_nuBound hT hpc hpp t).trans hν_lt_one.le⟩)
  have hsimp := periodic_mem_stdSimplex_of_mem_Ioo hT
    (fun j t ↦ by fin_cases j <;> simp [hf₀_pos t, hf₁_pos t])
    (fun j ↦ by fin_cases j <;> simpa using ‹_›)
    (fun j ↦ by fin_cases j <;> simpa using ‹_›)
    hQ_markov hψc hψ_pos hsol
    (fun i ↦ by fin_cases i <;> [exact periodic_periodicEval xstar.1;
      exact periodic_periodicEval xstar.2])
    (fun t _ i ↦ by fin_cases i <;> [exact (hxstar_Ioo t).1; exact (hxstar_Ioo t).2])
  refine ⟨periodicEval xstar.1, periodicEval xstar.2, hsol,
    periodic_periodicEval xstar.1, periodic_periodicEval xstar.2, fun t ↦ ?_⟩
  have hsum_t := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp (hsimp t)).2
  rw [Fin.sum_univ_two] at hsum_t
  exact ⟨(hxstar_box t).1, (hxstar_box t).2, hsum_t⟩

/-! ### 4. Equal-mutation uniqueness theorem (`\label{TeoS}`), witness, and counterexample -/

private lemma etaBound_nuBound_const {T c : ℝ} (hT : 0 < T) :
    etaBound T (fun _ ↦ c) (fun _ ↦ c) = c ∧ nuBound T (fun _ ↦ c) (fun _ ↦ c) = c := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  rw [etaBound_def, nuBound_def, hne.image_const, csInf_singleton, csSup_singleton,
    min_self, max_self]
  exact ⟨rfl, rfl⟩

/-- **Theorem 2 (`\label{TeoS}`, repaired)**: When $0 < \eta = \nu < 1$ (so $q(t) = p(t) = \eta$
for all $t \in \mathbb{R}$), the constant pair $(x_0, x_1) = (\eta, 1 - \eta)$ is the unique
positive $T$-periodic solution of `\eqref{eq:SistPrincipal}` ($n = 1$) taking values in
$(0, 1)^2$ on $[0, T]$. -/
theorem existsUnique_periodic_quasispeciesSol_of_eta_eq_nu {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₀ τ₁ ψ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₁_pos : ∀ t, 0 < f₁ t)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    (hη_pos : 0 < etaBound T q p)
    (hη_eq_ν : etaBound T q p = nuBound T q p)
    (hν_lt_one : nuBound T q p < 1) :
    let η : ℝ := etaBound T q p
    (∀ t : ℝ, (fun _ : ℝ ↦ η) t ∈ Ioo 0 1 ∧ (fun _ : ℝ ↦ 1 - η) t ∈ Ioo 0 1) ∧
    IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ
      ![fun _ ↦ η, fun _ ↦ 1 - η] ∧
    (∀ x₀ x₁ : ℝ → ℝ,
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ ![x₀, x₁] →
      Function.Periodic x₀ T → Function.Periodic x₁ T →
      (∀ t ∈ Icc 0 T, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1) →
      x₀ = (fun _ ↦ η) ∧ x₁ = (fun _ ↦ 1 - η)) := by
  intro η
  have hη_lt_one : η < 1 := by dsimp only [η]; linarith
  have hq_eq : ∀ t : ℝ, q t = η := fun t ↦
    le_antisymm ((q_le_nuBound hT hqc hqp t).trans_eq hη_eq_ν.symm) (etaBound_le_q hT hqc hqp t)
  have hp_eq : ∀ t : ℝ, p t = η := fun t ↦
    le_antisymm ((p_le_nuBound hT hpc hpp t).trans_eq hη_eq_ν.symm) (etaBound_le_p hT hpc hpp t)
  have hsum2 : ∀ g : Fin (1 + 1) → ℝ, (∑ j : Fin (1 + 1), g j) = g 0 + g 1 :=
    fun g ↦ Fin.sum_univ_two g
  have hrhs0 : ∀ (y₀ y₁ : ℝ → ℝ) (t : ℝ),
      quasispeciesRhs 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ ![y₀, y₁] t 0 =
        (η - y₀ t) * outflowPhi 1 ![f₀, f₁] ![τ₀, τ₁] ψ ![y₀, y₁] t := fun y₀ y₁ t ↦ by
    rw [quasispeciesRhs_apply, outflowPhi_apply, hsum2, hsum2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_zero,
      twoSpeciesMatrix_apply_one_zero, hq_eq t, hp_eq t]; ring
  have hrhs1 : ∀ (y₀ y₁ : ℝ → ℝ) (t : ℝ),
      quasispeciesRhs 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ ![y₀, y₁] t 1 =
        (1 - η - y₁ t) * outflowPhi 1 ![f₀, f₁] ![τ₀, τ₁] ψ ![y₀, y₁] t := fun y₀ y₁ t ↦ by
    rw [quasispeciesRhs_apply, outflowPhi_apply, hsum2, hsum2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_one,
      twoSpeciesMatrix_apply_one_one, hq_eq t, hp_eq t]; ring
  refine ⟨fun _ ↦ ⟨⟨hη_pos, hη_lt_one⟩,
    ⟨sub_pos.mpr hη_lt_one, by linarith [show 0 < η from hη_pos]⟩⟩,
    fun t i ↦ ?_, fun x₀ x₁ hsol hx₀p hx₁p hx_Ioo ↦ ?_⟩
  · fin_cases i
    · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hrhs0]
      simp only [Matrix.cons_val_zero, sub_self, zero_mul]; exact hasDerivAt_const t η
    · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hrhs1]
      simp only [Matrix.cons_val_one, sub_self, zero_mul]; exact hasDerivAt_const t (1 - η)
  · have hper_Icc : ∀ (y : ℝ → ℝ), Function.Periodic y T → ∀ s : ℝ, ∃ r ∈ Icc 0 T, y s = y r :=
      fun y hy s ↦ by
        let r : ℝ := Int.fract (s / T) * T
        refine ⟨r, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s hT), ?_⟩
        conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T s hT.ne']
        exact hy.zsmul ⌊s / T⌋ r
    have hx_all_Ioo : ∀ t : ℝ, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1 := fun t ↦ by
      obtain ⟨r₀, hr₀, h0⟩ := hper_Icc x₀ hx₀p t
      obtain ⟨r₁, hr₁, h1⟩ := hper_Icc x₁ hx₁p t
      exact ⟨h0 ▸ (hx_Ioo r₀ hr₀).1, h1 ▸ (hx_Ioo r₁ hr₁).2⟩
    have hphi_pos : ∀ t : ℝ, 0 < outflowPhi 1 ![f₀, f₁] ![τ₀, τ₁] ψ ![x₀, x₁] t := fun t ↦ by
      rw [outflowPhi_apply, hsum2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact add_pos (mul_pos (hf₀_pos t) (hψ_pos _ (hx_all_Ioo _).1))
        (mul_pos (hf₁_pos t) (hψ_pos _ (hx_all_Ioo _).2))
    have hconst_of_period_ext : ∀ (y : ℝ → ℝ) (c : ℝ),
        Continuous y → Function.Periodic y T →
        (∀ t : ℝ, HasDerivAt y ((c - y t) * outflowPhi 1 ![f₀, f₁] ![τ₀, τ₁] ψ ![x₀, x₁] t) t) →
        y = fun _ ↦ c := fun y c hy_cont hy_per hy_d ↦ by
      have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
      obtain ⟨tmin, _, hy_min⟩ := isCompact_Icc.exists_isMinOn hne hy_cont.continuousOn
      obtain ⟨tmax, _, hy_max⟩ := isCompact_Icc.exists_isMaxOn hne hy_cont.continuousOn
      have hmin_all : ∀ s : ℝ, y tmin ≤ y s := fun s ↦ by
        obtain ⟨r, hr, hsr⟩ := hper_Icc y hy_per s; exact hsr ▸ hy_min hr
      have hmax_all : ∀ s : ℝ, y s ≤ y tmax := fun s ↦ by
        obtain ⟨r, hr, hsr⟩ := hper_Icc y hy_per s; exact hsr ▸ hy_max hr
      have hytmin : y tmin = c := sub_eq_zero.mp ((mul_eq_zero.mp
        ((IsMinOn.isLocalMin (fun s _ ↦ hmin_all s) univ_mem).hasDerivAt_eq_zero (hy_d tmin)))
        |>.resolve_right (hphi_pos tmin).ne') |>.symm
      have hytmax : y tmax = c := sub_eq_zero.mp ((mul_eq_zero.mp
        ((IsMaxOn.isLocalMax (fun s _ ↦ hmax_all s) univ_mem).hasDerivAt_eq_zero (hy_d tmax)))
        |>.resolve_right (hphi_pos tmax).ne') |>.symm
      ext s; exact le_antisymm ((hmax_all s).trans_eq hytmax) (hytmin ▸ hmin_all s)
    refine ⟨hconst_of_period_ext x₀ η
        (continuous_iff_continuousAt.mpr fun t ↦ (hsol t 0).continuousAt) hx₀p fun t ↦ ?_,
      hconst_of_period_ext x₁ (1 - η)
        (continuous_iff_continuousAt.mpr fun t ↦ (hsol t 1).continuousAt) hx₁p fun t ↦ ?_⟩
    · have h0 := hsol t 0; rwa [hrhs0] at h0
    · have h1 := hsol t 1; rwa [hrhs1] at h1

/-- Non-vacuity witness for Theorem `\label{TeoS}`
(`Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_of_eta_eq_nu`): for `T = 2π`,
time-varying positive periodic replication rates `f₀(t) = 2 + cos t`, `f₁(t) = 2 + sin t`,
constant equal mutation probabilities `q = p = 1/3`, time-varying delays `τ₀(t) = 1 + sin t`,
`τ₁(t) = 1 + cos t`, and logistic nonlinearity `ψ(u) = u * (1 - u)`, all hypotheses hold
simultaneously with `η = ν = 1/3` and `(1/3, 2/3)` is the unique positive `2π`-periodic solution
in the standard simplex. -/
theorem exists_eta_eq_nu_quasispecies_witness :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun _ ↦ 1 / 3
    let p : ℝ → ℝ := fun _ ↦ 1 / 3
    let τ₀ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let τ₁ : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let ψ : ℝ → ℝ := fun u ↦ u * (1 - u)
    let η : ℝ := etaBound T q p
    0 < T ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, 0 ≤ τ₀ t) ∧ Continuous τ₀ ∧ Function.Periodic τ₀ T ∧
      (∀ t, 0 ≤ τ₁ t) ∧ Continuous τ₁ ∧ Function.Periodic τ₁ T ∧
      ContinuousOn ψ (Icc 0 1) ∧ (∀ u ∈ Icc 0 1, ψ u ∈ Icc 0 1) ∧
      (∀ u ∈ Icc 0 1, ψ u = 0 ↔ u = 0 ∨ u = 1) ∧ (∀ u ∈ Ioo 0 1, 0 < ψ u) ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      0 < η ∧ η = nuBound T q p ∧ nuBound T q p < 1 ∧
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ
        ![fun _ ↦ η, fun _ ↦ 1 - η] ∧
      (∀ t : ℝ, (fun i : Fin 2 ↦ (![fun _ : ℝ ↦ η, fun _ ↦ 1 - η] i) t) ∈
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) ∧
      (∀ x₀ x₁ : ℝ → ℝ,
        IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ ![x₀, x₁] →
        Function.Periodic x₀ T → Function.Periodic x₁ T →
        (∀ t ∈ Icc 0 T, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1) →
        x₀ = (fun _ ↦ η) ∧ x₁ = (fun _ ↦ 1 - η)) := by
  intro T f₀ f₁ q p τ₀ τ₁ ψ η
  have hT : 0 < T := by dsimp only [T]; positivity
  have hη : η = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).1
  have hν : nuBound T q p = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).2
  have hf₀_pos : ∀ t, 0 < f₀ t := fun t ↦ by linarith [Real.neg_one_le_cos t]
  have hf₁_pos : ∀ t, 0 < f₁ t := fun t ↦ by linarith [Real.neg_one_le_sin t]
  have hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u := fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2)
  have hη_pos : 0 < η := by linarith
  have hη_eq_ν : η = nuBound T q p := hη.trans hν.symm
  have hν_lt : nuBound T q p < 1 := by linarith
  obtain ⟨_, hsol, huniq⟩ := existsUnique_periodic_quasispeciesSol_of_eta_eq_nu hT
    hf₀_pos hf₁_pos continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    hψ_pos hη_pos hη_eq_ν hν_lt
  refine ⟨hT, hf₀_pos, continuous_const.add Real.continuous_cos, fun t ↦ by simp [f₀, T],
    hf₁_pos, continuous_const.add Real.continuous_sin, fun t ↦ by simp [f₁, T],
    continuous_const, fun _ ↦ rfl, continuous_const, fun _ ↦ rfl,
    fun t ↦ by linarith [Real.neg_one_le_sin t],
    continuous_const.add Real.continuous_sin, fun t ↦ by simp [τ₀, T],
    fun t ↦ by linarith [Real.neg_one_le_cos t],
    continuous_const.add Real.continuous_cos, fun t ↦ by simp [τ₁, T],
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn,
    fun _ hu ↦ ⟨mul_nonneg hu.1 (sub_nonneg.mpr hu.2), by nlinarith [hu.1, hu.2]⟩,
    fun _ _ ↦ ⟨fun h ↦ (mul_eq_zero.mp h).imp_right fun h1 ↦ (sub_eq_zero.mp h1).symm,
      fun h ↦ mul_eq_zero.mpr (h.imp_right fun h1 ↦ sub_eq_zero.mpr h1.symm)⟩,
    hψ_pos,
    twoSpeciesMatrix_mem_rowStochastic (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    hη_pos, hη_eq_ν, hν_lt, hsol, fun _ ↦
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> (simp only [hη]; norm_num),
          by simp [Fin.sum_univ_two]⟩, huniq⟩

/-- Counterexample to the literal constant-solution formula `x₀ = x₁ = η` stated in Theorem
`\label{TeoS}` (`arXiv:2508.12424v1`, line 294): for `T = 2π`, `f₀ = f₁ = 1`, `τ₀ = τ₁ = 0`,
`q = p = 1/3`, and logistic `ψ(u) = u * (1 - u)`, every standing hypothesis of `\label{TeoS}`
holds with `0 < η = ν = 1/3 < 1`, yet the constant pair `(1/3, 1/3)` is neither a solution of
`\eqref{eq:SistPrincipal}` nor in the standard simplex `Σ₂`. -/
theorem exists_not_quasispeciesSol_const_eta :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun _ ↦ 1
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ 1 / 3
    let p : ℝ → ℝ := fun _ ↦ 1 / 3
    let τ₀ : ℝ → ℝ := fun _ ↦ 0
    let τ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ : ℝ → ℝ := fun u ↦ u * (1 - u)
    let η : ℝ := etaBound T q p
    0 < T ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, 0 ≤ τ₀ t) ∧ Continuous τ₀ ∧ Function.Periodic τ₀ T ∧
      (∀ t, 0 ≤ τ₁ t) ∧ Continuous τ₁ ∧ Function.Periodic τ₁ T ∧
      ContinuousOn ψ (Icc 0 1) ∧ (∀ u ∈ Icc 0 1, ψ u ∈ Icc 0 1) ∧
      (∀ u ∈ Icc 0 1, ψ u = 0 ↔ u = 0 ∨ u = 1) ∧ (∀ u ∈ Ioo 0 1, 0 < ψ u) ∧
      0 < η ∧ η = nuBound T q p ∧ nuBound T q p < 1 ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      ¬ IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ
        ![fun _ ↦ η, fun _ ↦ η] ∧
      (fun i : Fin 2 ↦ (![fun _ : ℝ ↦ η, fun _ ↦ η] i) 0) ∉
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights := by
  intro T f₀ f₁ q p τ₀ τ₁ ψ η
  have hT : 0 < T := by dsimp only [T]; positivity
  have hη : η = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).1
  have hν : nuBound T q p = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).2
  have hsum2 : ∀ g : Fin (1 + 1) → ℝ, (∑ j : Fin (1 + 1), g j) = g 0 + g 1 :=
    fun g ↦ Fin.sum_univ_two g
  refine ⟨hT, fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    continuous_const, fun _ ↦ rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn,
    fun _ hu ↦ ⟨mul_nonneg hu.1 (sub_nonneg.mpr hu.2), by nlinarith [hu.1, hu.2]⟩,
    fun _ _ ↦ ⟨fun h ↦ (mul_eq_zero.mp h).imp_right fun h1 ↦ (sub_eq_zero.mp h1).symm,
      fun h ↦ mul_eq_zero.mpr (h.imp_right fun h1 ↦ sub_eq_zero.mpr h1.symm)⟩,
    fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2),
    by linarith, hη.trans hν.symm, by linarith,
    twoSpeciesMatrix_mem_rowStochastic (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    fun hsol ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 := (hsol 0 1).unique (hasDerivAt_const (0 : ℝ) η)
    rw [quasispeciesRhs_apply, outflowPhi_apply, hsum2, hsum2] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_one,
      twoSpeciesMatrix_apply_one_one, f₀, f₁, q, p, ψ, hη] at h1
    norm_num at h1
  · have hsum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).2
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hη] at hsum
    norm_num at hsum

end Papers.arxiv_2508_12424
