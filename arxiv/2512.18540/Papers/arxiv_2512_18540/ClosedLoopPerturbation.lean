module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18540.StabilizingGNNPolicy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Perturbation Robustness (Theorem 2) and Non-Vacuity Witness

Formalizes closed-loop trajectory deviation bounds under simultaneous perturbations `(ΔS, ΔW, ΔB)`
to the communication graph support matrix and GNN weights/biases from `arXiv:2512.18540v2`
(Section 3.2, Theorem 2 `theorem_2` and its proof), together with an incremental `L^p`-gain
criterion for contractive Lipschitz discrete-time plants and a concrete joint non-vacuity witness.

## Main declarations

- **Polar control perturbation bounds**: `polarControlNorm_sub_lpNorm_le`,
  `polarControlNorm_sub_lpNorm_le_of_eq`, `polarControlEntry_sub_lpNorm_le`.
- **Closed-loop perturbation robustness (Theorem 2)**: `theorem_2_repaired`,
  `theorem_2_concrete_gnn_lru`, `theorem_2_closedLoop_rollout`, `theorem_2_shared_direction`.
- **Incremental `L^p`-gain of contractive Lipschitz plants & non-vacuity witness**:
  `hasIncrementalLpGain_plantTrajectory_of_lipschitz`, `stabilizingGNNPolicy_witness`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.2 (*Robustness Against Perturbations*, Theorem 2 `theorem_2`
  and its proof): `polarControlNorm_sub_lpNorm_le`, `theorem_2_repaired`,
  `theorem_2_concrete_gnn_lru`, `theorem_2_closedLoop_rollout`, `theorem_2_shared_direction`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2512_18540

section Theorem2

/-- Pointwise and sequence `L^p` difference bound for `polarControlNorm`: for `1 ≤ p` and
`‖D w t‖ ≤ 1`, `‖D_hat w t‖ ≤ 1`, `lpNorm p (u w - u_hat w) ≤ lpNorm p (M w - M_hat w) +
2 * lpNorm p (M_hat w)`. -/
theorem polarControlNorm_sub_lpNorm_le {W V_M U : Type*}
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ℝ} (hp1 : 1 ≤ p)
    (M M_hat : (ℕ → W) → (ℕ → V_M))
    (D D_hat : (ℕ → W) → (ℕ → U))
    (w : ℕ → W)
    (hM_diff : Memℓp (fun t ↦ M w t - M_hat w t) (ENNReal.ofReal p))
    (hM_hat : Memℓp (M_hat w) (ENNReal.ofReal p))
    (hD : ∀ t, ‖D w t‖ ≤ 1) (hD_hat : ∀ t, ‖D_hat w t‖ ≤ 1) :
    Memℓp (fun t ↦ polarControlNorm M D w t - polarControlNorm M_hat D_hat w t)
        (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ polarControlNorm M D w t - polarControlNorm M_hat D_hat w t) ≤
        lpNorm p (fun t ↦ M w t - M_hat w t) + 2 * lpNorm p (M_hat w) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨hbound_mem, hbound_add⟩ :=
    lpNorm_add_const_smul_le hp1 zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      hM_diff.norm hM_hat.norm
  obtain ⟨hmem, hnorm_bd⟩ := memℓp_and_lpNorm_le_of_dom hp_pos
    (fun t ↦ polarControlNorm M D w t - polarControlNorm M_hat D_hat w t) hbound_mem fun t ↦ by
    have hsplit : polarControlNorm M D w t - polarControlNorm M_hat D_hat w t =
        (‖M w t‖ - ‖M_hat w t‖) • D w t + ‖M_hat w t‖ • (D w t - D_hat w t) := by
      simp only [polarControlNorm_apply, sub_smul, smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(‖M w t‖ - ‖M_hat w t‖) • D w t‖ ≤ 1 * ‖M w t - M_hat w t‖ := by
      rw [norm_smul, Real.norm_eq_abs, one_mul]
      exact (mul_le_mul (abs_norm_sub_norm_le _ _) (hD t) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _)
    have h2 : ‖‖M_hat w t‖ • (D w t - D_hat w t)‖ ≤ 2 * ‖M_hat w t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hdiff : ‖D w t - D_hat w t‖ ≤ 2 :=
        (norm_sub_le _ _).trans ((add_le_add (hD t) (hD_hat t)).trans_eq (by norm_num))
      exact (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_eq (by ring)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h1 : lpNorm p (fun t ↦ ‖M w t - M_hat w t‖) = lpNorm p (fun t ↦ M w t - M_hat w t) := by
    simp only [lpNorm_def, norm_norm]
  have h2 : lpNorm p (fun t ↦ ‖M_hat w t‖) = lpNorm p (M_hat w) := by
    simp only [lpNorm_def, norm_norm]
  rw [one_mul, h1, h2] at hbound_add
  exact ⟨hmem, hnorm_bd.trans hbound_add⟩

/-- Shared-direction specialization (`D_hat = D`) of `polarControlNorm_sub_lpNorm_le`: when both
policies share the same realized direction sequence `D w`, the `+ 2 * lpNorm p (M_hat w)` residual
vanishes. -/
theorem polarControlNorm_sub_lpNorm_le_of_eq {W V_M U : Type*}
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ℝ} (hp1 : 1 ≤ p)
    (M M_hat : (ℕ → W) → (ℕ → V_M))
    (D : (ℕ → W) → (ℕ → U))
    (w : ℕ → W)
    (hM_diff : Memℓp (fun t ↦ M w t - M_hat w t) (ENNReal.ofReal p))
    (hD : ∀ t, ‖D w t‖ ≤ 1) :
    Memℓp (fun t ↦ polarControlNorm M D w t - polarControlNorm M_hat D w t)
        (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ polarControlNorm M D w t - polarControlNorm M_hat D w t) ≤
        lpNorm p (fun t ↦ M w t - M_hat w t) := by
  obtain ⟨hmem, hnorm⟩ := memℓp_and_lpNorm_le_of_pointwise (zero_lt_one.trans_le hp1)
    zero_le_one (fun t ↦ polarControlNorm M D w t - polarControlNorm M_hat D w t)
    hM_diff fun t ↦ by
      have hsplit : polarControlNorm M D w t - polarControlNorm M_hat D w t =
          (‖M w t‖ - ‖M_hat w t‖) • D w t := by
        simp only [polarControlNorm_apply, sub_smul]
      rw [hsplit, norm_smul, Real.norm_eq_abs, one_mul]
      exact (mul_le_mul (abs_norm_sub_norm_le _ _) (hD t) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _)
  rw [one_mul] at hnorm
  exact ⟨hmem, hnorm⟩

/-- Entrywise polar difference bound for `polarControlEntry`: for `1 ≤ p`, `‖D w t‖ ≤ 1`,
and `‖D_hat w t‖ ≤ 1`, `lpNorm p (u w - u_hat w) ≤ lpNorm p (M w - M_hat w) +
2 * lpNorm p (M_hat w)`. -/
theorem polarControlEntry_sub_lpNorm_le {W ι : Type*} [Fintype ι]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (M M_hat : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)))
    (D D_hat : (ℕ → W) → (ℕ → ι → ℝ))
    (w : ℕ → W)
    (hM_diff : Memℓp (fun t ↦ M w t - M_hat w t) (ENNReal.ofReal p))
    (hM_hat : Memℓp (M_hat w) (ENNReal.ofReal p))
    (hD : ∀ t, ‖D w t‖ ≤ 1) (hD_hat : ∀ t, ‖D_hat w t‖ ≤ 1) :
    Memℓp (fun t ↦ polarControlEntry M D w t - polarControlEntry M_hat D_hat w t)
        (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ polarControlEntry M D w t - polarControlEntry M_hat D_hat w t) ≤
        lpNorm p (fun t ↦ M w t - M_hat w t) + 2 * lpNorm p (M_hat w) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨hbound_mem, hbound_add⟩ :=
    lpNorm_add_const_smul_le hp1 zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      hM_diff.norm hM_hat.norm
  have habs_norm : ∀ v : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ),
      ‖WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |v i|)‖ = ‖v‖ := fun v ↦ by
    rw [piLp_norm_eq_sum_ofReal hp_pos, piLp_norm_eq_sum_ofReal hp_pos]
    simp only [Real.norm_eq_abs, abs_abs]
  obtain ⟨hmem, hnorm_bd⟩ := memℓp_and_lpNorm_le_of_dom hp_pos _ hbound_mem fun t ↦ by
    let domVec := WithLp.toLp (ENNReal.ofReal p) fun i ↦
      |(M w t - M_hat w t) i| + 2 * |M_hat w t i|
    have hnorm1 : ‖polarControlEntry M D w t - polarControlEntry M_hat D_hat w t‖ ≤ ‖domVec‖ := by
      have h := norm_piLp_le_of_abs_le hp1 zero_le_one
        (polarControlEntry M D w t - polarControlEntry M_hat D_hat w t).ofLp domVec.ofLp fun i ↦ by
          rw [one_mul]
          have hDi : |D w t i| ≤ 1 := by
            simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (D w t) i).trans (hD t)
          have hDhi : |D_hat w t i| ≤ 1 := by
            simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (D_hat w t) i).trans (hD_hat t)
          have hsplit : |M w t i| * D w t i - |M_hat w t i| * D_hat w t i =
              (|M w t i| - |M_hat w t i|) * D w t i +
                |M_hat w t i| * (D w t i - D_hat w t i) := by ring
          have h1 : |(|M w t i| - |M_hat w t i|) * D w t i| ≤ |M w t i - M_hat w t i| := by
            rw [abs_mul]
            exact (mul_le_mul (abs_abs_sub_abs_le_abs_sub _ _) hDi (abs_nonneg _)
              (abs_nonneg _)).trans_eq (mul_one _)
          have h2 : |(|M_hat w t i| * (D w t i - D_hat w t i))| ≤ 2 * |M_hat w t i| := by
            rw [abs_mul, abs_abs]
            have hdiff : |D w t i - D_hat w t i| ≤ 2 :=
              (abs_sub _ _).trans ((add_le_add hDi hDhi).trans_eq (by norm_num))
            exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by ring)
          have hdom_nn : 0 ≤ domVec i := by dsimp only [domVec]; positivity
          simp only [PiLp.sub_apply, polarControlEntry_apply]
          rw [hsplit, abs_of_nonneg hdom_nn]
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
      simpa only [WithLp.toLp_ofLp, one_mul] using h
    have hdom_eq : domVec =
        WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |(M w t - M_hat w t) i|) +
          (2 : ℝ) • WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |M_hat w t i|) := by
      ext i; simp [domVec]
    have hnorm2 : ‖domVec‖ ≤ 1 * ‖M w t - M_hat w t‖ + 2 * ‖M_hat w t‖ := by
      rw [hdom_eq, one_mul]
      calc
        ‖WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |(M w t - M_hat w t) i|) +
            (2 : ℝ) • WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |M_hat w t i|)‖
            ≤ ‖WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |(M w t - M_hat w t) i|)‖ +
                ‖(2 : ℝ) • WithLp.toLp (ENNReal.ofReal p) (fun i ↦ |M_hat w t i|)‖ :=
          norm_add_le _ _
        _ = ‖M w t - M_hat w t‖ + 2 * ‖M_hat w t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
            habs_norm (M w t - M_hat w t), habs_norm (M_hat w t)]
    exact hnorm1.trans hnorm2
  have h1 : lpNorm p (fun t ↦ ‖M w t - M_hat w t‖) = lpNorm p (fun t ↦ M w t - M_hat w t) := by
    simp only [lpNorm_def, norm_norm]
  have h2 : lpNorm p (fun t ↦ ‖M_hat w t‖) = lpNorm p (M_hat w) := by
    simp only [lpNorm_def, norm_norm]
  rw [one_mul, h1, h2] at hbound_add
  exact ⟨hmem, hnorm_bd.trans hbound_add⟩

private lemma memℓp_prod_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {q : ℝ≥0∞} {f : ℕ → E} {g : ℕ → F} (hf : Memℓp f q) (hg : Memℓp g q) :
    Memℓp (fun t ↦ (f t, g t)) q :=
  (hf.norm.add hg.norm).mono fun t ↦ by
    change ‖(f t, g t)‖ ≤ ‖f t‖ + ‖g t‖
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Closed-loop state sequence `t ↦ plantOp (fun s ↦ (polarControlNorm (lru ∘ gnnSeqOp σ S θ) D w s,
w s)) t` induced by a GNN–LRU magnitude operator and direction process `D`. -/
def gnnPolarState {V V_M U X : Type*} [Fintype V]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ℝ} (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (plantOp : (ℕ → U × MatLp p V (Fin (F 0))) → (ℕ → X))
    (lru : (ℕ → MatLp p V (Fin (F (Fin.last L)))) → (ℕ → V_M))
    (D : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U))
    (w : ℕ → MatLp p V (Fin (F 0))) (t : ℕ) : X :=
  plantOp (fun s ↦ (polarControlNorm (lru ∘ gnnSeqOp (p := p) σ S θ) D w s, w s)) t

private lemma theorem_2_core {V V_M U X : Type*} [Fintype V]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    {p : ℝ} [hpFact : Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≤ 2)
    (σ : ℝ → ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    {L : ℕ} {F : Fin (L + 1) → ℕ}
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    {plantOp : (ℕ → U × MatLp p V (Fin (F 0))) → (ℕ → X)}
    {γF : ℝ} (hPlantInc : HasIncrementalLpGain p plantOp γF)
    (lru : (ℕ → MatLp p V (Fin (F (Fin.last L)))) → (ℕ → V_M))
    {γLRU_inc γLRU : ℝ}
    (hlru_inc : HasIncrementalLpGain p lru γLRU_inc)
    (hlru_gain : HasLpGain p lru γLRU)
    (D D_hat : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U))
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    (hD_hat_causal : IsCausal D_hat) (hD_hat_bd : ∀ w t, ‖D_hat w t‖ ≤ 1)
    (w : ℕ → MatLp p V (Fin (F 0))) (hw : Memℓp w (ENNReal.ofReal p))
    (res : ℝ)
    (hu_res : lpNorm p (fun t ↦ polarControlNorm (lru ∘ gnnSeqOp (p := p) σ S θ) D w t -
        polarControlNorm (lru ∘ gnnSeqOp (p := p) σ S_hat θ_hat) D_hat w t) ≤
      lpNorm p (fun t ↦ lru (gnnSeqOp (p := p) σ S θ w) t -
        lru (gnnSeqOp (p := p) σ S_hat θ_hat w) t) + res) :
    Memℓp (fun t ↦ gnnPolarState σ S θ plantOp lru D w t -
        gnnPolarState σ S_hat θ_hat plantOp lru D_hat w t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ gnnPolarState σ S θ plantOp lru D w t -
          gnnPolarState σ S_hat θ_hat plantOp lru D_hat w t) ≤
        γF * (γLRU_inc * (L_σ ^ L * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB * lpNorm p w) +
          res) := by
  let u := polarControlNorm (lru ∘ gnnSeqOp (p := p) σ S θ) D
  let u_hat := polarControlNorm (lru ∘ gnnSeqOp (p := p) σ S_hat θ_hat) D_hat
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  obtain ⟨hΦ_mem, _⟩ := gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S θ w hw
  obtain ⟨hΦ_hat_mem, _⟩ := gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S_hat θ_hat w hw
  obtain ⟨_, hΦ_sub_norm⟩ :=
    gnnSeqOp_sub_lpNorm_le σ hp2 hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB w hw
  have hM_gain := hlru_gain.comp (hasLpGain_gnnSeqOp σ S θ hp2 hL hσ0 hσ)
  have hM_hat_gain := hlru_gain.comp (hasLpGain_gnnSeqOp σ S_hat θ_hat hp2 hL hσ0 hσ)
  have hu_gain := hasLpGain_polarControlNorm hp1 hM_gain hD_causal hD_bd
  have hu_hat_gain := hasLpGain_polarControlNorm hp1 hM_hat_gain hD_hat_causal hD_hat_bd
  rw [hasLpGain_iff] at hu_gain hu_hat_gain
  rw [hasIncrementalLpGain_iff] at hlru_inc hPlantInc
  obtain ⟨_, hγLRU_inc_nn, hlru_inc_spec⟩ := hlru_inc
  obtain ⟨_, hγF_nn, hPlant_spec⟩ := hPlantInc
  obtain ⟨_, hM_sub_norm⟩ :=
    hlru_inc_spec (gnnSeqOp σ S θ w) (gnnSeqOp σ S_hat θ_hat w) hΦ_mem hΦ_hat_mem
  have hu_mem : Memℓp (u w) (ENNReal.ofReal p) := (hu_gain.2.2 w hw).1
  have hu_hat_mem : Memℓp (u_hat w) (ENNReal.ofReal p) := (hu_hat_gain.2.2 w hw).1
  obtain ⟨hx_sub_mem, hx_sub_norm⟩ :=
    hPlant_spec _ _ (memℓp_prod_pair hu_mem hw) (memℓp_prod_pair hu_hat_mem hw)
  have huw_eq : lpNorm p (fun t ↦ (u w t, w t) - (u_hat w t, w t)) =
      lpNorm p (fun t ↦ u w t - u_hat w t) :=
    lpNorm_prod_sub_snd_eq p (fun t ↦ (u w t, w t)) (fun t ↦ (u_hat w t, w t))
      (fun t ↦ (u w t - u_hat w t, w t)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [huw_eq] at hx_sub_norm
  refine ⟨hx_sub_mem, ?_⟩
  have hM_sub_le := hM_sub_norm.trans (mul_le_mul_of_nonneg_left hΦ_sub_norm hγLRU_inc_nn)
  exact hx_sub_norm.trans
    (mul_le_mul_of_nonneg_left (hu_res.trans (add_le_add hM_sub_le le_rfl)) hγF_nn)

/-- **Theorem 2 (Repaired Closed-Loop Perturbation Bound)**: for `1 ≤ p ≤ 2`, activation `σ`
satisfying `σ 0 = 0` and `L_σ`-Lipschitz continuity, plant `plantOp` with incremental `L^p`-gain
`γF`, and LRU block `lru` with non-incremental `L^p`-gain `γLRU`, the closed-loop state deviation
under topology and GNN weight/bias perturbations `(ΔS, ΔW, ΔB)` satisfies
`‖x - x_hat‖_p ≤ γF * γLRU * L_σ ^ L * ‖w‖_p * (gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB +
2 * gnnZetaProd p S_hat θ_hat)`. -/
theorem theorem_2_repaired {V V_M U X : Type*} [Fintype V]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≤ 2)
    (σ : ℝ → ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    {L : ℕ} {F : Fin (L + 1) → ℕ}
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    {plantOp : (ℕ → U × MatLp p V (Fin (F 0))) → (ℕ → X)}
    {γF : ℝ} (hPlantInc : HasIncrementalLpGain p plantOp γF)
    (lru : (ℕ → MatLp p V (Fin (F (Fin.last L)))) → (ℕ → V_M))
    {γLRU : ℝ} (hlru_gain : HasLpGain p lru γLRU)
    (D D_hat : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U))
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    (hD_hat_causal : IsCausal D_hat) (hD_hat_bd : ∀ w t, ‖D_hat w t‖ ≤ 1)
    (w : ℕ → MatLp p V (Fin (F 0))) (hw : Memℓp w (ENNReal.ofReal p)) :
    let M := lru ∘ gnnSeqOp (p := p) σ S θ
    let M_hat := lru ∘ gnnSeqOp (p := p) σ S_hat θ_hat
    let u := polarControlNorm M D
    let u_hat := polarControlNorm M_hat D_hat
    let x : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → X) := fun w' t ↦ plantOp (fun s ↦ (u w' s, w' s)) t
    let x_hat : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → X) :=
      fun w' t ↦ plantOp (fun s ↦ (u_hat w' s, w' s)) t
    Memℓp (fun t ↦ x w t - x_hat w t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ x w t - x_hat w t) ≤
        γF * γLRU * L_σ ^ L * lpNorm p w *
          (gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB + 2 * gnnZetaProd p S_hat θ_hat) := by
  intro M M_hat u u_hat x x_hat
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let Φ := gnnSeqOp (p := p) σ S θ
  let Φ_hat := gnnSeqOp (p := p) σ S_hat θ_hat
  obtain ⟨hΦ_mem, _⟩ := gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S θ w hw
  obtain ⟨hΦ_hat_mem, hΦ_hat_norm⟩ := gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S_hat θ_hat w hw
  obtain ⟨hΦ_sub_mem, hΦ_sub_norm⟩ :=
    gnnSeqOp_sub_lpNorm_le σ hp2 hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB w hw
  have hM_gain := hlru_gain.comp (hasLpGain_gnnSeqOp σ S θ hp2 hL hσ0 hσ)
  have hM_hat_gain := hlru_gain.comp (hasLpGain_gnnSeqOp σ S_hat θ_hat hp2 hL hσ0 hσ)
  have hu_gain := hasLpGain_polarControlNorm hp1 hM_gain hD_causal hD_bd
  have hu_hat_gain := hasLpGain_polarControlNorm hp1 hM_hat_gain hD_hat_causal hD_hat_bd
  rw [hasLpGain_iff] at hlru_gain hu_gain hu_hat_gain
  rw [hasIncrementalLpGain_iff] at hPlantInc
  obtain ⟨_, hγLRU_nn, hlru_spec⟩ := hlru_gain
  obtain ⟨_, hγF_nn, hPlant_spec⟩ := hPlantInc
  obtain ⟨hM_mem, hM_norm⟩ := hlru_spec (Φ w) hΦ_mem
  obtain ⟨hM_hat_mem, hM_hat_norm⟩ := hlru_spec (Φ_hat w) hΦ_hat_mem
  have hu_mem : Memℓp (u w) (ENNReal.ofReal p) := (hu_gain.2.2 w hw).1
  have hu_hat_mem : Memℓp (u_hat w) (ENNReal.ofReal p) := (hu_hat_gain.2.2 w hw).1
  have hu_le_M : lpNorm p (u w) ≤ lpNorm p (M w) := by
    have h := (memℓp_and_lpNorm_le_of_pointwise hp_pos zero_le_one (u w) hM_mem fun t ↦ by
      simp only [u, M, Φ, Function.comp_apply, polarControlNorm_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hD_bd w t)).2
    rwa [one_mul] at h
  have hu_hat_le_M : lpNorm p (u_hat w) ≤ lpNorm p (M_hat w) := by
    have h := (memℓp_and_lpNorm_le_of_pointwise hp_pos zero_le_one (u_hat w) hM_hat_mem fun t ↦ by
      simp only [u_hat, M_hat, Φ_hat, Function.comp_apply, polarControlNorm_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hD_hat_bd w t)).2
    rwa [one_mul] at h
  have hu_sub_le : lpNorm p (fun t ↦ u w t - u_hat w t) ≤
      lpNorm p (u w) + lpNorm p (u_hat w) := by
    have hadd := lpNorm_add_le hp1 hu_mem hu_hat_mem.neg
    have hneg : lpNorm p (-u_hat w) = lpNorm p (u_hat w) := by
      simp only [lpNorm_def, Pi.neg_apply, norm_neg]
    have hsub : (fun t ↦ u w t - u_hat w t) = u w + -u_hat w := by
      funext t; simp [sub_eq_add_neg]
    rw [hsub, ← hneg]
    exact hadd
  have hΦ_tri : lpNorm p (Φ w) ≤
      lpNorm p (fun t ↦ Φ w t - Φ_hat w t) + lpNorm p (Φ_hat w) := by
    have hadd := lpNorm_add_le hp1 hΦ_sub_mem hΦ_hat_mem
    have heq : (fun t ↦ Φ w t - Φ_hat w t) + Φ_hat w = Φ w := by
      funext t; simp
    rwa [heq] at hadd
  obtain ⟨hx_sub_mem, hx_sub_norm⟩ :=
    hPlant_spec _ _ (memℓp_prod_pair hu_mem hw) (memℓp_prod_pair hu_hat_mem hw)
  have huw_eq : lpNorm p (fun t ↦ (u w t, w t) - (u_hat w t, w t)) =
      lpNorm p (fun t ↦ u w t - u_hat w t) :=
    lpNorm_prod_sub_snd_eq p (fun t ↦ (u w t, w t)) (fun t ↦ (u_hat w t, w t))
      (fun t ↦ (u w t - u_hat w t, w t)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [huw_eq] at hx_sub_norm
  refine ⟨hx_sub_mem, hx_sub_norm.trans ?_⟩
  have hu_bound : lpNorm p (fun t ↦ u w t - u_hat w t) ≤
      γLRU * L_σ ^ L * lpNorm p w *
        (gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB + 2 * gnnZetaProd p S_hat θ_hat) := by
    calc
      lpNorm p (fun t ↦ u w t - u_hat w t)
          ≤ lpNorm p (u w) + lpNorm p (u_hat w) := hu_sub_le
      _ ≤ γLRU * lpNorm p (Φ w) + γLRU * lpNorm p (Φ_hat w) :=
        add_le_add (hu_le_M.trans hM_norm) (hu_hat_le_M.trans hM_hat_norm)
      _ = γLRU * (lpNorm p (Φ w) + lpNorm p (Φ_hat w)) := by ring
      _ ≤ γLRU * ((lpNorm p (fun t ↦ Φ w t - Φ_hat w t) + lpNorm p (Φ_hat w)) +
            lpNorm p (Φ_hat w)) :=
        mul_le_mul_of_nonneg_left (add_le_add hΦ_tri le_rfl) hγLRU_nn
      _ = γLRU * (lpNorm p (fun t ↦ Φ w t - Φ_hat w t) + 2 * lpNorm p (Φ_hat w)) := by ring
      _ ≤ γLRU * (L_σ ^ L * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB * lpNorm p w +
            2 * (L_σ ^ L * gnnZetaProd p S_hat θ_hat * lpNorm p w)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hΦ_sub_norm (mul_le_mul_of_nonneg_left hΦ_hat_norm (by norm_num)))
          hγLRU_nn
      _ = γLRU * L_σ ^ L * lpNorm p w *
            (gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB + 2 * gnnZetaProd p S_hat θ_hat) := by
        ring
  exact (mul_le_mul_of_nonneg_left hu_bound hγF_nn).trans_eq (by ring)

/-- **Theorem 2 (Concrete End-to-End GNN–LRU–Plant Instantiation)**: instantiates
`theorem_2_repaired` directly on an explicit `LRUConfig` (`‖cfg.lambda j‖ < 1`), explicit gain
bound `γLRU := lruGainBound p L_NN cfg`, and `plantTrajectory F_plant`. -/
theorem theorem_2_concrete_gnn_lru {V U : Type*} [Fintype V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≤ 2)
    (σ : ℝ → ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    {L : ℕ} {F : Fin (L + 1) → ℕ}
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL_NN : 0 ≤ L_NN)
    (hσ0_NN : σ_NN 0 = 0) (hσ_NN : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) (hdim_in : Fintype.card V * F (Fin.last L) = cfg.d_in)
    (F_plant : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U) → (ℕ → MatLp p V (Fin (F 0))))
    {γF : ℝ}
    (hPlantInc : HasIncrementalLpGain p
      (fun uw : ℕ → U × MatLp p V (Fin (F 0)) ↦
        plantTrajectory F_plant (Prod.fst ∘ uw) (Prod.snd ∘ uw)) γF)
    (D D_hat : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U))
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    (hD_hat_causal : IsCausal D_hat) (hD_hat_bd : ∀ w t, ‖D_hat w t‖ ≤ 1)
    (w : ℕ → MatLp p V (Fin (F 0))) (hw : Memℓp w (ENNReal.ofReal p)) :
    let γLRU := lruGainBound p L_NN cfg
    let M := lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S θ
    let M_hat :=
      lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S_hat θ_hat
    let u := polarControlNorm M D
    let u_hat := polarControlNorm M_hat D_hat
    let x : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → MatLp p V (Fin (F 0))) :=
      fun w' ↦ plantTrajectory F_plant (u w') w'
    let x_hat : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → MatLp p V (Fin (F 0))) :=
      fun w' ↦ plantTrajectory F_plant (u_hat w') w'
    Memℓp (fun t ↦ x w t - x_hat w t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ x w t - x_hat w t) ≤
        γF * γLRU * L_σ ^ L * lpNorm p w *
          (gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB + 2 * gnnZetaProd p S_hat θ_hat) := by
  intro γLRU M M_hat u u_hat x x_hat
  let lruBlock : (ℕ → MatLp p V (Fin (F (Fin.last L)))) →
      (ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_out ↦ ℝ)) :=
    lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in
  have hlru_gain : HasLpGain p lruBlock γLRU := by
    simpa only [lruBlock, γLRU, mul_one] using
      (hasLpGain_lruOp p σ_NN hL_NN hσ0_NN hσ_NN cfg).comp (hasLpGain_flattenMatSeq p V hdim_in)
  exact theorem_2_repaired p hp2 σ hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB
    hPlantInc lruBlock hlru_gain D D_hat hD_causal hD_bd hD_hat_causal hD_hat_bd w hw

/-- **Theorem 2 (Constructive State-Feedback Closed-Loop Rollout)**: end-to-end perturbation
robustness directly for the constructive closed-loop state trajectories `closedLoopPolarState`
driven by a strictly causal plant `F_plant` with incremental `L^p`-gain `γF`, nominal and perturbed
GNN–LRU magnitude operators `M` and `M_hat`, and any two unit-bounded causal state-feedback
direction operators `D_state` and `D_hat_state` (including GNN–RNN `vecTanh` policies). -/
theorem theorem_2_closedLoop_rollout {V U : Type*} [Fintype V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≤ 2)
    (σ : ℝ → ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    {L : ℕ} {F : Fin (L + 1) → ℕ}
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL_NN : 0 ≤ L_NN)
    (hσ0_NN : σ_NN 0 = 0) (hσ_NN : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) (hdim_in : Fintype.card V * F (Fin.last L) = cfg.d_in)
    {F_plant : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U) → (ℕ → MatLp p V (Fin (F 0)))}
    (hF_sc : IsStrictlyCausalPlant F_plant)
    {γF : ℝ}
    (hPlantInc : HasIncrementalLpGain p
      (fun uw : ℕ → U × MatLp p V (Fin (F 0)) ↦
        plantTrajectory F_plant (Prod.fst ∘ uw) (Prod.snd ∘ uw)) γF)
    (D_state D_hat_state : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U))
    (hD_state_causal : IsCausal D_state) (hD_state_bd : ∀ x t, ‖D_state x t‖ ≤ 1)
    (hD_hat_state_causal : IsCausal D_hat_state) (hD_hat_state_bd : ∀ x t, ‖D_hat_state x t‖ ≤ 1)
    (w : ℕ → MatLp p V (Fin (F 0))) (hw : Memℓp w (ENNReal.ofReal p)) :
    let M := lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S θ
    let M_hat :=
      lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S_hat θ_hat
    let x := closedLoopPolarState F_plant M D_state
    let x_hat := closedLoopPolarState F_plant M_hat D_hat_state
    Memℓp (fun t ↦ x w t - x_hat w t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ x w t - x_hat w t) ≤
        γF * lruGainBound p L_NN cfg * L_σ ^ L * lpNorm p w *
          (gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB + 2 * gnnZetaProd p S_hat θ_hat) := by
  intro M M_hat x x_hat
  have hM_causal : IsCausal M :=
    ((hasLpGain_lruOp p σ_NN hL_NN hσ0_NN hσ_NN cfg).comp
      ((hasLpGain_flattenMatSeq p V hdim_in).comp
        (hasLpGain_gnnSeqOp σ S θ hp2 hL hσ0 hσ))).1
  have hM_hat_causal : IsCausal M_hat :=
    ((hasLpGain_lruOp p σ_NN hL_NN hσ0_NN hσ_NN cfg).comp
      ((hasLpGain_flattenMatSeq p V hdim_in).comp
        (hasLpGain_gnnSeqOp σ S_hat θ_hat hp2 hL hσ0 hσ))).1
  let D : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U) := fun w' t ↦ D_state (x w') t
  let D_hat : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U) := fun w' t ↦ D_hat_state (x_hat w') t
  have hD_causal : IsCausal D :=
    hD_state_causal.comp (isCausal_closedLoopPolarState hF_sc hM_causal hD_state_causal)
  have hD_hat_causal : IsCausal D_hat :=
    hD_hat_state_causal.comp
      (isCausal_closedLoopPolarState hF_sc hM_hat_causal hD_hat_state_causal)
  have hx_eq : x w = plantTrajectory F_plant (polarControlNorm M D w) w :=
    closedLoopPolarState_eq_plantTrajectory hF_sc M hD_state_causal w
  have hx_hat_eq : x_hat w = plantTrajectory F_plant (polarControlNorm M_hat D_hat w) w :=
    closedLoopPolarState_eq_plantTrajectory hF_sc M_hat hD_hat_state_causal w
  have hdiff_eq : (fun t ↦ x w t - x_hat w t) =
      fun t ↦ plantTrajectory F_plant (polarControlNorm M D w) w t -
        plantTrajectory F_plant (polarControlNorm M_hat D_hat w) w t := by
    funext t
    rw [congrFun hx_eq t, congrFun hx_hat_eq t]
  rw [hdiff_eq]
  exact theorem_2_concrete_gnn_lru p hp2 σ hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB
    σ_NN hL_NN hσ0_NN hσ_NN cfg hdim_in F_plant hPlantInc D D_hat hD_causal
    (fun w' t ↦ hD_state_bd (x w') t) hD_hat_causal
    (fun w' t ↦ hD_hat_state_bd (x_hat w') t) w hw

/-- **Theorem 2 (Shared-Direction Sharp Bound)**: when both nominal and perturbed policies use
the identical realized direction process `D_hat = D`, the `+ 2 * gnnZetaProd p S_hat θ_hat` mismatch
residual disappears, so the closed-loop trajectory deviation vanishes linearly as
`(ΔS, ΔW, ΔB) → 0`. -/
theorem theorem_2_shared_direction {V V_M U X : Type*} [Fintype V]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≤ 2)
    (σ : ℝ → ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    {L : ℕ} {F : Fin (L + 1) → ℕ}
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    {plantOp : (ℕ → U × MatLp p V (Fin (F 0))) → (ℕ → X)}
    {γF : ℝ} (hPlantInc : HasIncrementalLpGain p plantOp γF)
    (lru : (ℕ → MatLp p V (Fin (F (Fin.last L)))) → (ℕ → V_M))
    {γLRU_inc γLRU : ℝ}
    (hlru_inc : HasIncrementalLpGain p lru γLRU_inc)
    (hlru_gain : HasLpGain p lru γLRU)
    (D : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U))
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    (w : ℕ → MatLp p V (Fin (F 0))) (hw : Memℓp w (ENNReal.ofReal p)) :
    Memℓp (fun t ↦ gnnPolarState σ S θ plantOp lru D w t -
        gnnPolarState σ S_hat θ_hat plantOp lru D w t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ gnnPolarState σ S θ plantOp lru D w t -
          gnnPolarState σ S_hat θ_hat plantOp lru D w t) ≤
        γF * γLRU_inc * L_σ ^ L * lpNorm p w * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  obtain ⟨hΦ_mem, _⟩ := gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S θ w hw
  obtain ⟨hΦ_hat_mem, _⟩ := gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S_hat θ_hat w hw
  have hlru_inc' := hlru_inc
  rw [hasIncrementalLpGain_iff] at hlru_inc'
  obtain ⟨hM_sub_mem, _⟩ :=
    hlru_inc'.2.2 (gnnSeqOp σ S θ w) (gnnSeqOp σ S_hat θ_hat w) hΦ_mem hΦ_hat_mem
  obtain ⟨_, hu_sub⟩ := polarControlNorm_sub_lpNorm_le_of_eq hp1
    (lru ∘ gnnSeqOp σ S θ) (lru ∘ gnnSeqOp σ S_hat θ_hat) D w hM_sub_mem (hD_bd w)
  have hu_res : lpNorm p (fun t ↦ polarControlNorm (lru ∘ gnnSeqOp σ S θ) D w t -
        polarControlNorm (lru ∘ gnnSeqOp σ S_hat θ_hat) D w t) ≤
      lpNorm p (fun t ↦ lru (gnnSeqOp σ S θ w) t - lru (gnnSeqOp σ S_hat θ_hat w) t) + 0 := by
    rw [add_zero]
    exact hu_sub
  obtain ⟨hx_mem, hx_norm⟩ := theorem_2_core hp2 σ hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB
    hPlantInc lru hlru_inc hlru_gain D D hD_causal hD_bd hD_causal hD_bd w hw 0 hu_res
  refine ⟨hx_mem, hx_norm.trans_eq (by ring)⟩

/-- Every contractive Lipschitz discrete-time transition dynamics `shiftDynamicsOp f` with state
contraction `0 ≤ a < 1` and control Lipschitz constant `0 ≤ b` induces an open-loop trajectory
operator `uw ↦ plantTrajectory (shiftDynamicsOp f) (Prod.fst ∘ uw) (Prod.snd ∘ uw)` with
finite incremental `L^p`-gain `(b + 2) / (1 - a)` for all `1 ≤ p`. -/
theorem hasIncrementalLpGain_plantTrajectory_of_lipschitz {X U : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U]
    {p : ℝ} (hp1 : 1 ≤ p) (f : ℕ → X → U → X) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b)
    (hf_lip : ∀ t x₁ x₂ u₁ u₂, ‖f t x₁ u₁ - f t x₂ u₂‖ ≤ a * ‖x₁ - x₂‖ + b * ‖u₁ - u₂‖) :
    HasIncrementalLpGain p
      (fun uw : ℕ → U × X ↦ plantTrajectory (shiftDynamicsOp f) (Prod.fst ∘ uw) (Prod.snd ∘ uw))
      ((b + 2) / (1 - a)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hF_sc : IsStrictlyCausalPlant (shiftDynamicsOp f) := isStrictlyCausalPlant_shiftDynamicsOp f
  have hγ_nn : 0 ≤ (b + 2) / (1 - a) := div_nonneg (by linarith) (sub_pos.mpr ha1).le
  rw [hasIncrementalLpGain_iff]
  refine ⟨isCausal_plantTrajectory hF_sc, hγ_nn, fun uw₁ uw₂ huw₁ huw₂ ↦ ?_⟩
  let x₁ := plantTrajectory (shiftDynamicsOp f) (Prod.fst ∘ uw₁) (Prod.snd ∘ uw₁)
  let x₂ := plantTrajectory (shiftDynamicsOp f) (Prod.fst ∘ uw₂) (Prod.snd ∘ uw₂)
  let d : ℕ → ℝ := fun t ↦ match t with
    | 0 => ‖(uw₁ 0).2 - (uw₂ 0).2‖
    | k + 1 => b * ‖(uw₁ k).1 - (uw₂ k).1‖ + ‖(uw₁ (k + 1)).2 - (uw₂ (k + 1)).2‖
  have hd_nn : ∀ t, 0 ≤ d t := fun t ↦ by
    cases t with
    | zero => exact norm_nonneg _
    | succ k => exact add_nonneg (mul_nonneg hb (norm_nonneg _)) (norm_nonneg _)
  have hx_pt : ∀ t, ‖x₁ t - x₂ t‖ ≤ ∑ k ∈ Finset.range (t + 1), a ^ (t - k) * ‖d k‖ := by
    intro t
    induction t with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_zero, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (hd_nn 0)]
      dsimp only [x₁, x₂, d]
      rw [plantTrajectory_eq hF_sc, plantTrajectory_eq hF_sc]
      simp
    | succ m ih =>
      have hstep : ‖x₁ (m + 1) - x₂ (m + 1)‖ ≤ a * ‖x₁ m - x₂ m‖ + d (m + 1) := by
        dsimp only [x₁, x₂]
        rw [plantTrajectory_eq hF_sc, plantTrajectory_eq hF_sc]
        simp only [shiftDynamicsOp_succ, Function.comp_apply]
        set y₁ := plantTrajectory (shiftDynamicsOp f) (Prod.fst ∘ uw₁) (Prod.snd ∘ uw₁) m
        set y₂ := plantTrajectory (shiftDynamicsOp f) (Prod.fst ∘ uw₂) (Prod.snd ∘ uw₂) m
        have hsub : (f m y₁ (uw₁ m).1 + (uw₁ (m + 1)).2) -
            (f m y₂ (uw₂ m).1 + (uw₂ (m + 1)).2) =
            (f m y₁ (uw₁ m).1 - f m y₂ (uw₂ m).1) + ((uw₁ (m + 1)).2 - (uw₂ (m + 1)).2) := by
          abel
        rw [hsub]
        calc
          ‖(f m y₁ (uw₁ m).1 - f m y₂ (uw₂ m).1) + ((uw₁ (m + 1)).2 - (uw₂ (m + 1)).2)‖
              ≤ ‖f m y₁ (uw₁ m).1 - f m y₂ (uw₂ m).1‖ + ‖(uw₁ (m + 1)).2 - (uw₂ (m + 1)).2‖ :=
            norm_add_le _ _
          _ ≤ (a * ‖y₁ - y₂‖ + b * ‖(uw₁ m).1 - (uw₂ m).1‖) +
                ‖(uw₁ (m + 1)).2 - (uw₂ (m + 1)).2‖ :=
            add_le_add (hf_lip m y₁ y₂ (uw₁ m).1 (uw₂ m).1) le_rfl
          _ = a * ‖y₁ - y₂‖ + d (m + 1) := by dsimp only [d]; ring
      have hsum_eq : ∑ k ∈ Finset.range (m + 2), a ^ (m + 1 - k) * ‖d k‖ =
          a * (∑ k ∈ Finset.range (m + 1), a ^ (m - k) * ‖d k‖) + d (m + 1) := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        simp only [tsub_self, pow_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (hd_nn (m + 1))]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : m + 1 - k = (m - k) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hsum_eq]
      exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left ih ha0) le_rfl)
  let uNorm : ℕ → ℝ := fun t ↦ ‖uw₁ t - uw₂ t‖
  have hduw : Memℓp uNorm (ENNReal.ofReal p) := (huw₁.sub huw₂).norm
  let uShift : ℕ → ℝ := fun t ↦ Nat.rec (0 : ℝ) (fun k _ ↦ uNorm k) t
  have huShift_mem : Memℓp uShift (ENNReal.ofReal p) := by
    have h1 : Summable (fun t : ℕ ↦ ‖uNorm t‖ ^ p) := (memℓp_iff_summable_rpow hp_pos uNorm).mp hduw
    have h2 : (fun k : ℕ ↦ ‖uShift (k + 1)‖ ^ p) = fun k : ℕ ↦ ‖uNorm k‖ ^ p := rfl
    exact (memℓp_iff_summable_rpow hp_pos uShift).mpr ((summable_nat_add_iff 1).mp (h2 ▸ h1))
  have huShift_norm : lpNorm p uShift = lpNorm p uNorm := by
    have h1 : Summable (fun t : ℕ ↦ ‖uNorm t‖ ^ p) := (memℓp_iff_summable_rpow hp_pos uNorm).mp hduw
    have h2 : (fun k : ℕ ↦ ‖uShift (k + 1)‖ ^ p) = fun k : ℕ ↦ ‖uNorm k‖ ^ p := rfl
    have hsum : Summable (fun t : ℕ ↦ ‖uShift t‖ ^ p) := (summable_nat_add_iff 1).mp (h2 ▸ h1)
    have hsplit := hsum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, h2] at hsplit
    have h0 : ‖uShift 0‖ ^ p = 0 := by simp [uShift, Real.zero_rpow hp_pos.ne']
    rw [h0, zero_add] at hsplit
    rw [lpNorm_def, lpNorm_def, hsplit]
  obtain ⟨hbd_mem, hbd_add⟩ := lpNorm_add_const_smul_le hp1 hb zero_le_one huShift_mem hduw
  obtain ⟨hd_mem, hd_norm⟩ := memℓp_and_lpNorm_le_of_dom hp_pos _ hbd_mem fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hd_nn t)]
    cases t with
    | zero =>
      have h0 : uShift 0 = 0 := rfl
      simp only [d, h0, uNorm, mul_zero, zero_add, one_mul]
      exact (le_max_right ‖(uw₁ 0).1 - (uw₂ 0).1‖ ‖(uw₁ 0).2 - (uw₂ 0).2‖).trans_eq
        (Prod.norm_mk _ _).symm
    | succ k =>
      simp only [d, uShift, uNorm, one_mul]
      have h1 : ‖(uw₁ k).1 - (uw₂ k).1‖ ≤ ‖uw₁ k - uw₂ k‖ :=
        (le_max_left _ _).trans_eq (Prod.norm_mk _ _).symm
      have h2 : ‖(uw₁ (k + 1)).2 - (uw₂ (k + 1)).2‖ ≤ ‖uw₁ (k + 1) - uw₂ (k + 1)‖ :=
        (le_max_right _ _).trans_eq (Prod.norm_mk _ _).symm
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hb) h2
  have huNorm_eq : lpNorm p uNorm = lpNorm p (fun t ↦ uw₁ t - uw₂ t) := by
    simp only [uNorm, lpNorm_def, norm_norm]
  rw [one_mul, huShift_norm, huNorm_eq] at hbd_add
  have hd_le : lpNorm p d ≤ (b + 1) * lpNorm p (fun t ↦ uw₁ t - uw₂ t) :=
    hd_norm.trans (hbd_add.trans_eq (by ring))
  obtain ⟨hx_mem, hx_norm⟩ := lpNorm_causalGeomConv_le hp1 ha0 ha1 hd_mem hx_pt
  refine ⟨hx_mem, ?_⟩
  have h1a : 0 ≤ 1 / (1 - a) := one_div_nonneg.mpr (sub_pos.mpr ha1).le
  calc
    lpNorm p (fun t ↦ x₁ t - x₂ t) ≤ (1 / (1 - a)) * lpNorm p d := hx_norm
    _ ≤ (1 / (1 - a)) * ((b + 1) * lpNorm p (fun t ↦ uw₁ t - uw₂ t)) :=
      mul_le_mul_of_nonneg_left hd_le h1a
    _ ≤ (1 / (1 - a)) * ((b + 2) * lpNorm p (fun t ↦ uw₁ t - uw₂ t)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (lpNorm_nonneg _ _)) h1a
    _ = ((b + 2) / (1 - a)) * lpNorm p (fun t ↦ uw₁ t - uw₂ t) := by ring

local instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩

/-- Non-vacuity witness: concrete 2-node connected graph, 2-layer GNN (`L = 2`), 2-state
complex `LRUConfig` (`‖lambda j‖ < 1`) with 1-layer `MLPConfig`, 2-unit `RNNConfig` with
`vecTanh` direction, and damped nonlinear plant `shiftDynamicsOp` at `p = 2`, satisfying all
hypotheses of `corollary_1_gnn_lru_of_le_two`, `theorem_2_concrete_gnn_lru`, and
`theorem_2_shared_direction`. -/
theorem stabilizingGNNPolicy_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj)
      (S ΔS : Matrix (Fin 2) (Fin 2) ℝ)
      (F_dim : Fin 3 → ℕ) (θ θ_hat : GNNParams 2 F_dim)
      (cfg : LRUConfig) (cfg_rnn : RNNConfig)
      (F_plant : (ℕ → MatLp 2 (Fin 2) (Fin (F_dim 0))) → (ℕ → Fin 2 → ℝ) →
        (ℕ → MatLp 2 (Fin 2) (Fin (F_dim 0)))),
      Fintype.card (Fin 2) * F_dim (Fin.last 2) = cfg.d_in ∧
      IsGraphSupport G S ∧
      IsGraphSupport G (S + ΔS) ∧
      (∀ j, ‖cfg.lambda j‖ < 1) ∧
      (∀ t, ‖rnnSeqOp Real.tanh Real.tanh cfg_rnn (fun _ _ ↦ 1) t‖ ≤ 1) ∧
      HasLpGain 2 (gnnSeqOp (p := 2) Real.tanh S θ)
        ((1 : ℝ) ^ 2 * gnnRhoProd 2 S θ) ∧
      HasLpGain 2 (gnnSeqOp (p := 2) Real.tanh (S + ΔS) θ_hat)
        ((1 : ℝ) ^ 2 * gnnRhoProd 2 (S + ΔS) θ_hat) ∧
      HasLpGain 2 (lruOp (p := 2) Real.tanh cfg) (lruGainBound 2 1 cfg) ∧
      HasIncrementalLpGain 2
        (fun uw : ℕ → (Fin 2 → ℝ) × MatLp 2 (Fin 2) (Fin (F_dim 0)) ↦
          plantTrajectory F_plant (Prod.fst ∘ uw) (Prod.snd ∘ uw))
        (((1 / 4 : ℝ) + 2) / (1 - (1 / 2 : ℝ))) := by
  have hFact2' : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let G : SimpleGraph (Fin 2) := ⊤
  let S : Matrix (Fin 2) (Fin 2) ℝ := gcnSupportMatrix G (closedAdjMatrix G)
  let ΔS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 8
  let F_dim : Fin 3 → ℕ := fun _ ↦ 2
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1 / 4
  let θ : GNNParams 2 F_dim := ⟨fun _ ↦ W, fun _ ↦ B⟩
  let θ_hat : GNNParams 2 F_dim := ⟨fun _ ↦ W + ΔS, fun _ ↦ B + ΔS⟩
  let dim_nn : Fin 2 → ℕ := fun _ ↦ 2
  let nn : MLPConfig 1 dim_nn := ⟨fun _ ↦ Matrix.diagonal fun _ ↦ 1 / 2⟩
  let cfg : LRUConfig :=
    { d_in := 4
      d_state := 2
      d_out := 2
      lambda := ![⟨1 / 2, 1 / 4⟩, ⟨-1 / 3, 1 / 5⟩]
      hlambda := fun j ↦ by
        rw [Complex.norm_def]
        fin_cases j <;>
        · refine (Real.sqrt_lt (Complex.normSq_nonneg _) zero_le_one).mpr ?_
          simp [Complex.normSq]; norm_num
      gammaNorm := ![1, 1]
      B := Matrix.of fun _ _ ↦ 1 / 2
      C := Matrix.of fun _ _ ↦ 1 / 2
      D := Matrix.of fun _ _ ↦ 1 / 4
      F := Matrix.of fun _ _ ↦ 1 / 8
      L_nn := 1
      dim_nn := dim_nn
      hdim0 := rfl
      hdimL := rfl
      nn := nn }
  let cfg_rnn : RNNConfig :=
    { d_in := 4
      d_hidden := 2
      d_out := 2
      W_ih := Matrix.of fun _ _ ↦ 1 / 4
      W_hh := Matrix.of fun _ _ ↦ 1 / 4
      b_h := fun _ ↦ 0
      W_ho := Matrix.of fun _ _ ↦ 1 / 2
      b_o := fun _ ↦ 0
      h₀ := fun _ ↦ 0 }
  let f : ℕ → MatLp 2 (Fin 2) (Fin (F_dim 0)) → (Fin 2 → ℝ) →
      MatLp 2 (Fin 2) (Fin (F_dim 0)) :=
    fun _ x u ↦ (1 / 2 : ℝ) • x +
      WithLp.toLp (ENNReal.ofReal 2) fun ij : Fin 2 × Fin (F_dim 0) ↦ (1 / 8 : ℝ) * u ij.1
  let F_plant := shiftDynamicsOp f
  have htanh_lip : ∀ x y : ℝ, |Real.tanh x - Real.tanh y| ≤ (1 : ℝ) * |x - y| := by
    intro x y
    have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.tanh t‖ ≤ (1 : ℝ) := by
      intro t _
      rw [(hasDerivAt_realTanh t).deriv, Real.norm_eq_abs]
      have hsq : Real.tanh t ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one (Real.tanh t)).mpr (abs_realTanh_lt_one t).le
      rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
      linarith [sq_nonneg (Real.tanh t)]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hasDerivAt_realTanh t).differentiableAt) hbound
      (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs, one_mul] using hmvt
  have hF_lip : ∀ t x₁ x₂ u₁ u₂,
      ‖f t x₁ u₁ - f t x₂ u₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖u₁ - u₂‖ := by
    intro t x₁ x₂ u₁ u₂
    have hsplit : f t x₁ u₁ - f t x₂ u₂ =
        (1 / 2 : ℝ) • (x₁ - x₂) +
          WithLp.toLp (ENNReal.ofReal 2)
            fun ij : Fin 2 × Fin (F_dim 0) ↦ (1 / 8 : ℝ) * (u₁ ij.1 - u₂ ij.1) := by
      ext ij; simp [f]; ring
    have h1 : ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ = (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h2 : ‖WithLp.toLp (ENNReal.ofReal 2)
        fun ij : Fin 2 × Fin (F_dim 0) ↦ (1 / 8 : ℝ) * (u₁ ij.1 - u₂ ij.1)‖ ≤
        (1 / 4 : ℝ) * ‖u₁ - u₂‖ := by
      rw [piLp_norm_eq_sum_ofReal (by norm_num)]
      simp only [Real.norm_eq_abs]
      have hsum : ∑ ij : Fin 2 × Fin (F_dim 0),
          |(1 / 8 : ℝ) * (u₁ ij.1 - u₂ ij.1)| ^ (2 : ℝ) ≤
          ((1 / 4 : ℝ) * ‖u₁ - u₂‖) ^ (2 : ℝ) := by
        calc
          ∑ ij : Fin 2 × Fin (F_dim 0), |(1 / 8 : ℝ) * (u₁ ij.1 - u₂ ij.1)| ^ (2 : ℝ)
              ≤ ∑ _ij : Fin 2 × Fin (F_dim 0), ((1 / 8 : ℝ) * ‖u₁ - u₂‖) ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun ij _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
            rw [abs_mul, abs_of_nonneg (by norm_num)]
            have hpi : |u₁ ij.1 - u₂ ij.1| ≤ ‖u₁ - u₂‖ := norm_le_pi_norm (u₁ - u₂) ij.1
            exact mul_le_mul_of_nonneg_left hpi (by norm_num)
          _ = ((1 / 4 : ℝ) * ‖u₁ - u₂‖) ^ (2 : ℝ) := by simp [F_dim]; ring
      have hpow :
          (∑ ij : Fin 2 × Fin (F_dim 0),
            |(1 / 8 : ℝ) * (u₁ ij.1 - u₂ ij.1)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          (((1 / 4 : ℝ) * ‖u₁ - u₂‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum (by norm_num)
      have hnn : 0 ≤ (1 / 4 : ℝ) * ‖u₁ - u₂‖ := by positivity
      have hexp : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [← Real.rpow_mul hnn, hexp, Real.rpow_one] at hpow
      exact hpow
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1.le h2)
  refine ⟨G, Classical.decRel G.Adj, S, ΔS, F_dim, θ, θ_hat, cfg, cfg_rnn, F_plant,
    rfl, isGraphSupport_gcnSupportMatrix G (isGraphSupport_closedAdjMatrix G),
    fun i j hj ↦ False.elim (hj (by fin_cases i <;> fin_cases j <;> simp [G])),
    cfg.hlambda, norm_rnnSeqOp_tanh_le_one Real.tanh cfg_rnn _,
    hasLpGain_gnnSeqOp Real.tanh S θ le_rfl (zero_le_one : (0 : ℝ) ≤ 1) Real.tanh_zero htanh_lip,
    hasLpGain_gnnSeqOp Real.tanh (S + ΔS) θ_hat le_rfl (zero_le_one : (0 : ℝ) ≤ 1)
      Real.tanh_zero htanh_lip,
    hasLpGain_lruOp 2 Real.tanh (zero_le_one : (0 : ℝ) ≤ 1) Real.tanh_zero htanh_lip cfg,
    hasIncrementalLpGain_plantTrajectory_of_lipschitz (p := 2) (by norm_num) f
      (by norm_num) (by norm_num) (by norm_num) hF_lip⟩

end Theorem2

end Papers.arxiv_2512_18540
