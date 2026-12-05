module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2508_12225.ClosedLoopAnalysis

/-!
# Overall System State, Claim 1, and Input-Output State Reconstruction

This module formalizes the overall plant state vector $\phi(t)$ and the intermediate bounds from
Section V and its Appendix proof in Mohamad T. Shahab, *"Adaptive Control with Set-Point Tracking
and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`):

1. **Overall system state vector (`overallStateVec`)**:
   $\phi(t) = [y(t), y(t-1), \dots, y(t-n), u(t), u(t-1), \dots, u(t-n)]^\top \in
   \mathbb{R}^{2(n+1)}$ (lines 1134–1150), together with the initial regressor estimate
   $\|\psi(t_0)\| \le 2\|\phi(t_0)\| + (n+1)|r|$ (`norm_regressorVec_le_overallStateVec`,
   line 2390).
2. **Claim 1 (`claim_1_regressor_bound`,
   lines 2070–2143)**: combining Proposition 2 on large-regressor intervals $S_{\mathsf{L}}$ with
   the crude one-step bound `\eqref{crude2}` on small-regressor intervals $S_{\mathsf{S}}$ yields
   $$\|\psi(t)\| \le \gamma \lambda^{t - t_0} \|\psi(t_0)\| +
   \gamma \sum_{j=t_0}^{t-1} \lambda^{t - j - 1} |\overline{w}(j)| + \gamma \sqrt{\mu},
   \quad t \ge t_0.$$
3. **Input-output state reconstruction (`exists_overallStateVec_bound_of_regressor`,
   lines 2145–2388)**: using the plant difference equation `\eqref{plant1}`, the non-zero static
   gain condition $\sum_{j=1}^n b_j \ne 0$ on compact $\mathcal{S}$ (`HasNonzeroStaticGain`), and
   telescoping of $\overline{u}(t) = u(t) - u(t-1)$ to bound $|u(t)|$, $\|\phi(t)\|$, and
   $|w(t_0 - 1)|$ uniformly over $\theta \in \mathcal{S}$.

## Main declarations

- `Papers.arxiv_2508_12225.overallStateVec`,
  `Papers.arxiv_2508_12225.overallStateVec_def`,
  `Papers.arxiv_2508_12225.overallStateVec_apply_castAdd`,
  `Papers.arxiv_2508_12225.overallStateVec_apply_natAdd`,
  `Papers.arxiv_2508_12225.norm_regressorVec_le_overallStateVec`.
- `Papers.arxiv_2508_12225.claim_1_regressor_bound`.
- `Papers.arxiv_2508_12225.exists_plant_io_bounds`,
  `Papers.arxiv_2508_12225.abs_disturbance_prev_le_overallStateVec`,
  `Papers.arxiv_2508_12225.exists_overallStateVec_bound_of_regressor`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Section V (lines 1134–1150): `overallStateVec`.
  - Appendix (`\label{claim_no1}`, lines 1976–2143): `claim_1_regressor_bound`.
  - Appendix (lines 2145–2391): `norm_regressorVec_le_overallStateVec`,
    `exists_overallStateVec_bound_of_regressor`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2508_12225

/-! ### 1. Overall System State Vector and Initial Regressor Bound -/

section OverallState

/-- Overall system state vector
$\phi(t) = [y(t), y(t-1), \dots, y(t-n), u(t), u(t-1), \dots, u(t-n)]^\top \in
\mathbb{R}^{2(n+1)}$. -/
def overallStateVec (n : ℕ) (y u : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  WithLp.toLp 2 (fun i : Fin (2 * (n + 1)) ↦
    if i.1 < n + 1 then y (t - (i.1 : ℤ))
    else u (t - ((i.1 - (n + 1) : ℕ) : ℤ)))

/-- Definitional unfolding of `overallStateVec`. -/
theorem overallStateVec_def (n : ℕ) (y u : ℤ → ℝ) (t : ℤ) :
    overallStateVec n y u t = WithLp.toLp 2 (fun i : Fin (2 * (n + 1)) ↦
      if i.1 < n + 1 then y (t - (i.1 : ℤ))
      else u (t - ((i.1 - (n + 1) : ℕ) : ℤ))) := by
  rw [overallStateVec]

/-- Output-history entry `y(t - j)` of `overallStateVec n y u t` for `j : Fin (n + 1)`. -/
@[simp]
theorem overallStateVec_apply_castAdd (n : ℕ) (y u : ℤ → ℝ) (t : ℤ) (j : Fin (n + 1)) :
    overallStateVec n y u t ⟨j.1, by omega⟩ = y (t - (j.1 : ℤ)) := by
  have hj : (⟨j.1, by omega⟩ : Fin (2 * (n + 1))).1 < n + 1 := j.2
  rw [overallStateVec_def]
  simp only [hj, ↓reduceIte]

/-- Input-history entry `u(t - j)` of `overallStateVec n y u t` for `j : Fin (n + 1)`. -/
@[simp]
theorem overallStateVec_apply_natAdd (n : ℕ) (y u : ℤ → ℝ) (t : ℤ) (j : Fin (n + 1)) :
    overallStateVec n y u t ⟨(n + 1) + j.1, by omega⟩ = u (t - (j.1 : ℤ)) := by
  have hj : ¬ ((n + 1) + j.1 < n + 1) := by omega
  have hsub : (n + 1) + j.1 - (n + 1) = j.1 := by omega
  rw [overallStateVec_def]
  simp only [hj, ↓reduceIte, hsub]

/-- Initial regressor bound $\|\psi(t_0)\| \le 2 \|\phi(t_0)\| + (n + 1) |r|$. -/
theorem norm_regressorVec_le_overallStateVec (n : ℕ) (r : ℝ) (y u : ℤ → ℝ) (t₀ : ℤ) :
    ‖regressorVec n r y u t₀‖ ≤ 2 * ‖overallStateVec n y u t₀‖ + ((n + 1 : ℕ) : ℝ) * |r| := by
  let v₁ : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if i.1 < n + 1 then y (t₀ - (i.1 : ℤ))
      else u (t₀ - ((i.1 - (n + 1) : ℕ) : ℤ)))
  let v₂ : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if i.1 < n + 1 then 0
      else u (t₀ - ((i.1 - (n + 1) : ℕ) : ℤ) - 1))
  let vr : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if i.1 < n + 1 then r else 0)
  have hsplit : regressorVec n r y u t₀ = v₁ - v₂ - vr := by
    ext i
    change regressorVec n r y u t₀ i = v₁ i - v₂ i - vr i
    by_cases hi : i.1 < n + 1
    · have hi' : i = ⟨(⟨i.1, hi⟩ : Fin (n + 1)).1, by omega⟩ := rfl
      rw [hi', regressorVec_apply_castAdd, trackingError_def]
      dsimp only [v₁, v₂, vr]
      simp only [hi, ↓reduceIte]
      ring
    · let j : Fin n := ⟨i.1 - (n + 1), by omega⟩
      have hi' : i = ⟨(n + 1) + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi', regressorVec_apply_natAdd, diffInput_def]
      dsimp only [v₁, v₂, vr]
      have hnot : ¬ ((n + 1) + j.1 < n + 1) := by omega
      have hsub : (n + 1) + j.1 - (n + 1) = j.1 := by omega
      simp only [hnot, ↓reduceIte, hsub]
      ring
  have hv₁ : ‖v₁‖ ≤ ‖overallStateVec n y u t₀‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    let emb : Fin (2 * n + 1) ↪ Fin (2 * (n + 1)) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    have hterm : ∀ i : Fin (2 * n + 1),
        ‖v₁ i‖ ^ 2 = ‖overallStateVec n y u t₀ (emb i)‖ ^ 2 := by
      intro i
      dsimp only [v₁, emb]
      by_cases hi : i.1 < n + 1
      · have h1 := overallStateVec_apply_castAdd n y u t₀ ⟨i.1, hi⟩
        change ‖(if i.1 < n + 1 then y (t₀ - (i.1 : ℤ))
          else u (t₀ - ((i.1 - (n + 1) : ℕ) : ℤ)))‖ ^ 2 =
          ‖overallStateVec n y u t₀ ⟨i.1, by omega⟩‖ ^ 2
        rw [h1]
        simp only [hi, ↓reduceIte]
      · let j : Fin (n + 1) := ⟨i.1 - (n + 1), by omega⟩
        have hidx : (⟨i.1, by omega⟩ : Fin (2 * (n + 1))) = ⟨(n + 1) + j.1, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        change ‖(if i.1 < n + 1 then y (t₀ - (i.1 : ℤ))
          else u (t₀ - ((i.1 - (n + 1) : ℕ) : ℤ)))‖ ^ 2 =
          ‖overallStateVec n y u t₀ ⟨i.1, by omega⟩‖ ^ 2
        rw [hidx, overallStateVec_apply_natAdd]
        simp only [hi, ↓reduceIte]
        rfl
    simp_rw [hterm]
    rw [← Finset.sum_map Finset.univ emb (fun k ↦ ‖overallStateVec n y u t₀ k‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hv₂ : ‖v₂‖ ≤ ‖overallStateVec n y u t₀‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    let f : Fin (2 * (n + 1)) → ℝ := fun k ↦ ‖overallStateVec n y u t₀ k‖ ^ 2
    have hsplit_sum : (∑ i : Fin (2 * n + 1), ‖v₂ i‖ ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * (n + 1)) ↦ n + 2 ≤ k.1), f k := by
      let g : Fin (2 * n + 1) → Fin (2 * (n + 1)) := fun i ↦
        if i.1 < n + 1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      have hsub : (∑ i : Fin (2 * n + 1), ‖v₂ i‖ ^ 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ ¬ i.1 < n + 1),
            f (g i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1),
            ‖v₂ i‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hlt := (Finset.mem_filter.mp hi).2
          dsimp only [v₂]
          simp only [hlt, ↓reduceIte, norm_zero, sq, zero_mul]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hge := (Finset.mem_filter.mp hi).2
        let j : Fin (n + 1) := ⟨i.1 - (n + 1) + 1, by omega⟩
        have hg_eq : g i = ⟨(n + 1) + j.1, by omega⟩ := by
          dsimp only [g, j]
          simp only [hge, ↓reduceIte]
          ext
          dsimp
          omega
        dsimp only [f, v₂]
        rw [hg_eq, overallStateVec_apply_natAdd]
        simp only [hge, ↓reduceIte]
        have hsub' : t₀ - ((i.1 - (n + 1) : ℕ) : ℤ) - 1 = t₀ - (j.1 : ℤ) := by
          dsimp [j]; omega
        rw [hsub']
      rw [hsub]
      refine Finset.sum_bij (fun i _ ↦ g i) ?_ ?_ ?_ ?_
      · intro i hi
        have hge := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [g]
        simp only [hge, ↓reduceIte]
        omega
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [g] at hab
        simp only [ha', hb', ↓reduceIte, Fin.mk.injEq] at hab
        exact Fin.ext (by omega)
      · intro k hk
        have hge := (Finset.mem_filter.mp hk).2
        have hk_lt : k.1 - 1 < 2 * n + 1 := by omega
        refine ⟨⟨k.1 - 1, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        have hnot : ¬ ((⟨k.1 - 1, hk_lt⟩ : Fin (2 * n + 1)).1 < n + 1) := by dsimp; omega
        dsimp only [g]
        simp only [hnot, ↓reduceIte]
        ext
        dsimp
        omega
      · intro _ _; rfl
    rw [hsplit_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hvr : ‖vr‖ ≤ ((n + 1 : ℕ) : ℝ) * |r| := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin (2 * n + 1), ‖vr i‖ ^ 2) ≤ (((n + 1 : ℕ) : ℝ) * |r|) ^ 2 := by
      have hfilt : (∑ i : Fin (2 * n + 1), ‖vr i‖ ^ 2) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1), |r| ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ ¬ i.1 < n + 1),
            ‖vr i‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hge := (Finset.mem_filter.mp hi).2
          dsimp only [vr]
          simp only [hge, ↓reduceIte, norm_zero, sq, zero_mul]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt := (Finset.mem_filter.mp hi).2
        dsimp only [vr]
        simp only [hlt, ↓reduceIte, Real.norm_eq_abs]
      have hcard : (Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1)).card ≤ n + 1 := by
        have hsub : Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1) ⊆
            (Finset.range (n + 1)).attach.image
              (fun j ↦ ⟨j.1, by have := j.2; rw [Finset.mem_range] at this; omega⟩) := by
          intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_image]
          exact ⟨⟨i.1, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      have hc_real : ((Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1)).card : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
      have hpow : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      calc ((Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < n + 1)).card : ℝ) * |r| ^ 2
          ≤ ((n + 1 : ℕ) : ℝ) * |r| ^ 2 := mul_le_mul_of_nonneg_right hc_real (sq_nonneg _)
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * |r| ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = (((n + 1 : ℕ) : ℝ) * |r|) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  calc ‖regressorVec n r y u t₀‖
      = ‖v₁ - v₂ - vr‖ := by rw [hsplit]
    _ ≤ ‖v₁ - v₂‖ + ‖vr‖ := norm_sub_le _ _
    _ ≤ (‖v₁‖ + ‖v₂‖) + ‖vr‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖overallStateVec n y u t₀‖ + ‖overallStateVec n y u t₀‖ + ((n + 1 : ℕ) : ℝ) * |r| := by
        gcongr
    _ = 2 * ‖overallStateVec n y u t₀‖ + ((n + 1 : ℕ) : ℝ) * |r| := by ring

end OverallState

/-! ### 2. Claim 1: Uniform Regressor Bound Across Large and Small Regimes -/

section Claim1

/-- Uniform regressor bound across large and small regimes: for every
$\lambda \in (\underline{\lambda}, 1)$, there exists $\gamma > 0$ depending only on
$(n, \mathcal{S}, \mathbf{A}^*, \lambda)$ such that for every bi-infinite closed-loop trajectory,
$$\|\psi(t)\| \le \gamma \lambda^{t - t_0} \|\psi(t_0)\| +
\gamma \sum_{j=t_0}^{t-1} \lambda^{t - j - 1} |\overline{w}(j)| + \gamma \sqrt{\mu},
\quad t \ge t_0.$$ -/
theorem claim_1_regressor_bound {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    {aStar : Fin (2 * n + 1) → ℝ}
    {lam : ℝ} (hlam_gt : underlineLambda n aStar < lam) (hlam_lt : lam < 1) :
    ∃ γ > 0, ∀ (t₀ : ℤ)
      (θ : EuclideanSpace ℝ (Fin (2 * n))) (hθ : θ ∈ S)
      (θ₀ : EuclideanSpace ℝ (Fin (2 * n + 1))), θ₀ ∈ auxParamSet n S →
      ∀ (μ : ℝ), 0 < μ → ∀ (r : ℝ)
      (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (2 * n + 1))),
      IsPlantClosedLoopTrajectory n S ⟨θ, hθ⟩ hS₁.2.1 hS₁.1 aStar μ r t₀ θ θ₀ y u w θHat →
      ∀ t ≥ t₀,
      ‖regressorVec n r y u t‖ ≤
        γ * lam ^ (t - t₀) * ‖regressorVec n r y u t₀‖ +
          γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w j| +
          γ * Real.sqrt μ := by
  classical
  have hlam_pos : 0 < lam := (underlineLambda_nonneg n aStar).trans_lt hlam_gt
  obtain ⟨alpha_bar, halpha_pos, halpha⟩ := exists_closedLoopAuxNormBound hS₁ hS₂ aStar
  obtain ⟨s_bar, hs_pos, hs⟩ := exists_auxParamDiam hS₁.2.1
  obtain ⟨c_raw, hc_raw_pos, hc_prop⟩ := prop_2_large_regressor_bound hS₁ hS₂ hlam_gt hlam_lt
  let c : ℝ := max 1 c_raw
  let γ : ℝ := c * (alpha_bar + s_bar + 1)
  have hγ_pos : 0 < γ := by positivity
  have hc_le_γ : c ≤ γ := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨γ, hγ_pos, fun t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl t ht ↦ ?_⟩
  have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain ⟨θ, hθ⟩ hS₂
  let ψ := regressorVec n r y u
  have hsum_nonneg : 0 ≤ γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w j| :=
    mul_nonneg hγ_pos.le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (zpow_nonneg hlam_pos.le _) (abs_nonneg _))
  have hterm0_nonneg : 0 ≤ γ * lam ^ (t - t₀) * ‖ψ t₀‖ :=
    mul_nonneg (mul_nonneg hγ_pos.le (zpow_nonneg hlam_pos.le _)) (norm_nonneg _)
  by_cases hteq : t = t₀
  · subst hteq
    simp only [sub_self, zpow_zero, mul_one, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (norm_nonneg _) ((le_max_left 1 c_raw).trans hc_le_γ))
      (mul_nonneg hγ_pos.le (Real.sqrt_nonneg _))
  · have ht_gt : t₀ < t := lt_of_le_of_ne ht (Ne.symm hteq)
    let D : ℕ := (t - t₀).toNat
    have hD_eq : t₀ + (D : ℤ) = t := by dsimp [D]; omega
    let P : ℕ → Prop := fun m ↦ ∀ j ∈ Finset.Ico (t₀ + (m : ℤ)) t, μ ≤ ‖ψ j‖ ^ 2
    have hexP : ∃ m : ℕ, P m := by
      refine ⟨D, fun j hj ↦ ?_⟩
      rw [hD_eq, Finset.Ico_self] at hj
      exact absurd hj (Finset.notMem_empty j)
    let m_star := Nat.find hexP
    have hm_star_P : P m_star := Nat.find_spec hexP
    have hm_star_le : m_star ≤ D := Nat.find_le (fun j hj ↦ by
      rw [hD_eq, Finset.Ico_self] at hj
      exact absurd hj (Finset.notMem_empty j))
    let k_star : ℤ := t₀ + (m_star : ℤ)
    have hk_star_lo : t₀ ≤ k_star := by dsimp [k_star]; omega
    have hk_star_hi : k_star ≤ t := by dsimp [k_star]; omega
    by_cases hm0 : m_star = 0
    · have hk_eq : k_star = t₀ := by dsimp [k_star]; omega
      have hlarge : ∀ j ∈ Finset.Ico t₀ t, μ ≤ ‖ψ j‖ ^ 2 := by
        rw [← hk_eq]; exact hm_star_P
      have hprop := hc_prop t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl t₀ t le_rfl hlarge t ht le_rfl
      have h1 : c_raw * lam ^ (t - t₀) * ‖ψ t₀‖ ≤ γ * lam ^ (t - t₀) * ‖ψ t₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_right 1 c_raw).trans hc_le_γ)
            (zpow_nonneg hlam_pos.le _))
          (norm_nonneg _)
      have h2 : ∑ j ∈ Finset.Ico t₀ t, c_raw * lam ^ (t - j - 1) * |diffDisturbance w j| ≤
          γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_right 1 c_raw).trans hc_le_γ)
            (zpow_nonneg hlam_pos.le _))
          (abs_nonneg _)
      have h3 : 0 ≤ γ * Real.sqrt μ := mul_nonneg hγ_pos.le (Real.sqrt_nonneg _)
      linarith
    · have hm_pos : 0 < m_star := Nat.pos_of_ne_zero hm0
      have hnot_prev : ¬ P (m_star - 1) := Nat.find_min hexP (Nat.sub_lt hm_pos zero_lt_one)
      let j₀ : ℤ := k_star - 1
      have hj₀_eq : t₀ + ((m_star - 1 : ℕ) : ℤ) = j₀ := by dsimp [j₀, k_star]; omega
      have hj₀_small : ‖ψ j₀‖ ^ 2 < μ := by
        by_contra hge_mu
        push Not at hge_mu
        apply hnot_prev
        intro j hj
        rw [hj₀_eq, Finset.mem_Ico] at hj
        rcases eq_or_lt_of_le hj.1 with rfl | hgt
        · exact hge_mu
        · exact hm_star_P j (Finset.mem_Ico.mpr ⟨by dsimp [k_star, j₀] at hgt ⊢; omega, hj.2⟩)
      have hj₀_mem : j₀ ∈ Finset.Ico t₀ t :=
        Finset.mem_Ico.mpr ⟨by dsimp [j₀, k_star]; omega, by dsimp [j₀, k_star]; omega⟩
      have hψj₀_le : ‖ψ j₀‖ ≤ Real.sqrt μ := by
        have hs1 := Real.sqrt_le_sqrt hj₀_small.le
        rw [Real.sqrt_sq (norm_nonneg _)] at hs1
        exact hs1
      have hcrude := norm_regressorVec_succ_le hn hθ hθ₀ hcl halpha hs
        (Finset.mem_Ico.mp hj₀_mem).1
      have hj₀_succ : j₀ + 1 = k_star := by dsimp [j₀]; omega
      rw [hj₀_succ] at hcrude
      have hk_star_bd : ‖ψ k_star‖ ≤ (alpha_bar + s_bar) * Real.sqrt μ + |diffDisturbance w j₀| :=
        hcrude.trans (add_le_add (mul_le_mul_of_nonneg_left hψj₀_le (by positivity)) le_rfl)
      have hprop := hc_prop t₀ θ hθ θ₀ hθ₀ μ hμ r y u w θHat hcl k_star t hk_star_lo hm_star_P
        t hk_star_hi le_rfl
      have hexp_eq : t - k_star = t - j₀ - 1 := by dsimp [j₀]; omega
      have hlam_le_one : lam ^ (t - k_star) ≤ 1 := by
        have hk_nn : (0 : ℤ) ≤ t - k_star := by omega
        have heq : t - k_star = ((t - k_star).toNat : ℤ) := by omega
        rw [heq, zpow_natCast]
        exact pow_le_one₀ hlam_pos.le hlam_lt.le
      have hhead_bd : c_raw * lam ^ (t - k_star) * ‖ψ k_star‖ ≤
          γ * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| + γ * Real.sqrt μ := by
        have hc_le : c_raw ≤ c := le_max_right 1 c_raw
        calc c_raw * lam ^ (t - k_star) * ‖ψ k_star‖
            ≤ c * lam ^ (t - k_star) *
                ((alpha_bar + s_bar) * Real.sqrt μ + |diffDisturbance w j₀|) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right hc_le (zpow_nonneg hlam_pos.le _))
                hk_star_bd (norm_nonneg _) (by positivity)
          _ = c * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| +
                c * (alpha_bar + s_bar) * lam ^ (t - k_star) * Real.sqrt μ := by
              rw [hexp_eq]; ring
          _ ≤ γ * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| +
                c * (alpha_bar + s_bar) * 1 * Real.sqrt μ := by
              refine add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hc_le_γ (zpow_nonneg hlam_pos.le _)) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlam_le_one (by positivity)) (Real.sqrt_nonneg _))
          _ ≤ γ * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| + γ * Real.sqrt μ := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
              dsimp [γ]
              nlinarith [show 0 ≤ c by positivity]
      have htail_bd : ∑ j ∈ Finset.Ico k_star t, c_raw * lam ^ (t - j - 1) * |diffDisturbance w j| ≤
          ∑ j ∈ Finset.Ico k_star t, γ * lam ^ (t - j - 1) * |diffDisturbance w j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_right 1 c_raw).trans hc_le_γ)
            (zpow_nonneg hlam_pos.le _))
          (abs_nonneg _)
      have hsplit_sum :
          γ * lam ^ (t - j₀ - 1) * |diffDisturbance w j₀| +
            ∑ j ∈ Finset.Ico k_star t, γ * lam ^ (t - j - 1) * |diffDisturbance w j| ≤
          γ * ∑ j ∈ Finset.Ico t₀ t, lam ^ (t - j - 1) * |diffDisturbance w j| := by
        rw [Finset.mul_sum]
        have hIco_split : Finset.Ico t₀ t =
            Finset.Ico t₀ j₀ ∪ Finset.Ico j₀ t :=
          (Finset.Ico_union_Ico_eq_Ico (Finset.mem_Ico.mp hj₀_mem).1
            (Finset.mem_Ico.mp hj₀_mem).2.le).symm
        have hdisj : Disjoint (Finset.Ico t₀ j₀) (Finset.Ico j₀ t) :=
          Finset.Ico_disjoint_Ico_consecutive t₀ j₀ t
        have hj₀_lt : j₀ < t := (Finset.mem_Ico.mp hj₀_mem).2
        have hIco_j₀ : Finset.Ico j₀ t = insert j₀ (Finset.Ico (j₀ + 1) t) := by
          ext z
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hIco_split, Finset.sum_union hdisj, hIco_j₀, Finset.sum_insert (by simp), hj₀_succ]
        have hprefix_nonneg : 0 ≤ ∑ j ∈ Finset.Ico t₀ j₀,
            γ * (lam ^ (t - j - 1) * |diffDisturbance w j|) :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg hγ_pos.le (mul_nonneg (zpow_nonneg hlam_pos.le _) (abs_nonneg _))
        simp only [← mul_assoc] at hprefix_nonneg ⊢
        linarith
      linarith

end Claim1

/-! ### 3. Input-Output State Reconstruction under Nonzero Static Gain -/

section StateReconstruction

/-- Uniform plant-coefficient and inverse-static-gain bounds on compact admissible `S` satisfying
`HasNonzeroStaticGain n S`. -/
theorem exists_plant_io_bounds {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S) :
    ∃ C_io ≥ 1, ∀ θ ∈ S,
      (∀ j : Fin n, |plantA n θ j| ≤ C_io) ∧
      (∀ j : Fin n, |plantB n θ j| ≤ C_io) ∧
      1 ≤ C_io * |∑ j : Fin n, plantB n θ j| := by
  by_cases hNe : S.Nonempty
  · have hcont_θ : Continuous fun θ : EuclideanSpace ℝ (Fin (2 * n)) ↦ ‖θ‖ := continuous_norm
    obtain ⟨θ_max, -, hθ_max⟩ := hS₁.2.1.exists_isMaxOn hNe hcont_θ.continuousOn
    have hcont_b : Continuous fun θ : EuclideanSpace ℝ (Fin (2 * n)) ↦
        |∑ j : Fin n, plantB n θ j| := by
      refine Continuous.abs ?_
      classical
      have hs : ∀ s : Finset (Fin n), Continuous fun θ : EuclideanSpace ℝ (Fin (2 * n)) ↦
          ∑ j ∈ s, plantB n θ j := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((PiLp.continuous_apply 2 _ _).comp continuous_id).add ih
      exact hs Finset.univ
    obtain ⟨θ_min, hθ_min_mem, hθ_min⟩ := hS₁.2.1.exists_isMinOn hNe hcont_b.continuousOn
    have hb_ne : ∑ j : Fin n, plantB n θ_min j ≠ 0 := by
      rw [← eval_one_plantNumerPoly]
      exact hS₂ θ_min hθ_min_mem
    have hb_pos : 0 < |∑ j : Fin n, plantB n θ_min j| :=
      abs_pos.mpr hb_ne
    let C_io : ℝ := max (‖θ_max‖ + 1) ((|∑ j : Fin n, plantB n θ_min j|)⁻¹ + 1)
    have hC1 : 1 ≤ C_io :=
      (le_add_of_nonneg_left (norm_nonneg θ_max)).trans (le_max_left _ _)
    refine ⟨C_io, hC1, fun θ hθ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro j
      rw [plantA_def]
      exact (PiLp.norm_apply_le θ _).trans
        ((hθ_max hθ).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
    · intro j
      rw [plantB_def]
      exact (PiLp.norm_apply_le θ _).trans
        ((hθ_max hθ).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
    · have hmin_le : |∑ j : Fin n, plantB n θ_min j| ≤ |∑ j : Fin n, plantB n θ j| :=
        hθ_min hθ
      have hinv_le : (|∑ j : Fin n, plantB n θ_min j|)⁻¹ ≤ C_io :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
      calc (1 : ℝ) = (|∑ j : Fin n, plantB n θ_min j|)⁻¹ * |∑ j : Fin n, plantB n θ_min j| :=
            (inv_mul_cancel₀ hb_pos.ne').symm
        _ ≤ C_io * |∑ j : Fin n, plantB n θ j| :=
            mul_le_mul hinv_le hmin_le hb_pos.le (by positivity)
  · refine ⟨1, le_rfl, fun θ hθ ↦ False.elim (hNe ⟨θ, hθ⟩)⟩

/-- Reconstruction of `|w(t₀ - 1)|` in terms of `‖overallStateVec n y u t₀‖` along any plant
trajectory. -/
theorem abs_disturbance_prev_le_overallStateVec {n : ℕ} {C_io : ℝ} (hC : 1 ≤ C_io)
    {θ : EuclideanSpace ℝ (Fin (2 * n))}
    (hA : ∀ j : Fin n, |plantA n θ j| ≤ C_io)
    (hB : ∀ j : Fin n, |plantB n θ j| ≤ C_io)
    {y u w : ℤ → ℝ} (hplant : IsPlantTrajectory n θ y u w) (t₀ : ℤ) :
    |w (t₀ - 1)| ≤ ((2 * n + 1 : ℕ) : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
  have hp := hplant (t₀ - 1)
  have ht0 : t₀ - 1 + 1 = t₀ := by omega
  rw [ht0] at hp
  have hw_eq : w (t₀ - 1) = y t₀ -
      (∑ j : Fin n, plantA n θ j * y (t₀ - 1 - (j.1 : ℤ))) -
      (∑ j : Fin n, plantB n θ j * u (t₀ - 1 - (j.1 : ℤ))) := by linarith
  have hy0 : |y t₀| ≤ ‖overallStateVec n y u t₀‖ := by
    have h0 := overallStateVec_apply_castAdd n y u t₀ ⟨0, Nat.succ_pos n⟩
    simp only [CharP.cast_eq_zero, sub_zero] at h0
    rw [← h0, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (overallStateVec n y u t₀) _
  have hy_sum : |∑ j : Fin n, plantA n θ j * y (t₀ - 1 - (j.1 : ℤ))| ≤
      (n : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin n, |plantA n θ j * y (t₀ - 1 - (j.1 : ℤ))|
        ≤ ∑ _j : Fin n, C_io * ‖overallStateVec n y u t₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul (hA j) ?_ (abs_nonneg _) (zero_le_one.trans hC)
          have hj := overallStateVec_apply_castAdd n y u t₀ ⟨j.1 + 1, by omega⟩
          have hsub : t₀ - ((j.1 + 1 : ℕ) : ℤ) = t₀ - 1 - (j.1 : ℤ) := by omega
          rw [hsub] at hj
          rw [← hj, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (overallStateVec n y u t₀) _
      _ = (n : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hu_sum : |∑ j : Fin n, plantB n θ j * u (t₀ - 1 - (j.1 : ℤ))| ≤
      (n : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin n, |plantB n θ j * u (t₀ - 1 - (j.1 : ℤ))|
        ≤ ∑ _j : Fin n, C_io * ‖overallStateVec n y u t₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul (hB j) ?_ (abs_nonneg _) (zero_le_one.trans hC)
          have hj := overallStateVec_apply_natAdd n y u t₀ ⟨j.1 + 1, by omega⟩
          have hsub : t₀ - ((j.1 + 1 : ℕ) : ℤ) = t₀ - 1 - (j.1 : ℤ) := by omega
          rw [hsub] at hj
          rw [← hj, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (overallStateVec n y u t₀) _
      _ = (n : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hw_eq]
  have hyC : |y t₀| ≤ C_io * ‖overallStateVec n y u t₀‖ :=
    hy0.trans (le_mul_of_one_le_left (norm_nonneg _) hC)
  calc |y t₀ - (∑ j : Fin n, plantA n θ j * y (t₀ - 1 - (j.1 : ℤ))) -
          (∑ j : Fin n, plantB n θ j * u (t₀ - 1 - (j.1 : ℤ)))|
      ≤ |y t₀ - (∑ j : Fin n, plantA n θ j * y (t₀ - 1 - (j.1 : ℤ)))| +
          |∑ j : Fin n, plantB n θ j * u (t₀ - 1 - (j.1 : ℤ))| := abs_sub _ _
    _ ≤ (|y t₀| + |∑ j : Fin n, plantA n θ j * y (t₀ - 1 - (j.1 : ℤ))|) +
          |∑ j : Fin n, plantB n θ j * u (t₀ - 1 - (j.1 : ℤ))| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ C_io * ‖overallStateVec n y u t₀‖ + (n : ℝ) * C_io * ‖overallStateVec n y u t₀‖ +
          (n : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
        exact add_le_add (add_le_add hyC hy_sum) hu_sum
    _ = ((2 * n + 1 : ℕ) : ℝ) * C_io * ‖overallStateVec n y u t₀‖ := by
        push_cast
        ring

private lemma input_sub_eq_sum_diffInput (u : ℤ → ℝ) (t : ℤ) (m : ℕ) :
    u (t - (m : ℤ)) = u t - ∑ k ∈ Finset.range m, diffInput u (t - (k : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, diffInput_def, ih]
    have hsub : t - ((m + 1 : ℕ) : ℤ) = t - (m : ℤ) - 1 := by omega
    rw [hsub]
    ring

/-- State-norm reconstruction bounding `‖overallStateVec n y u t‖` in terms of
`‖regressorVec n r y u t‖`, `‖regressorVec n r y u (t - 1)‖`, `|r|`, and `|w (t - 1)|`. -/
theorem exists_overallStateVec_bound_of_regressor {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S) :
    ∃ C_φ ≥ 1, ∀ (θ : EuclideanSpace ℝ (Fin (2 * n))), θ ∈ S →
      ∀ (r : ℝ) (y u w : ℤ → ℝ),
      IsPlantTrajectory n θ y u w →
      ∀ t : ℤ,
      ‖overallStateVec n y u t‖ ≤
        C_φ * (‖regressorVec n r y u t‖ + ‖regressorVec n r y u (t - 1)‖ + |r| + |w (t - 1)|) := by
  obtain ⟨C_io, hC1, hC⟩ := exists_plant_io_bounds hS₁ hS₂
  let C_u : ℝ := C_io * (2 + 2 * (n : ℝ) * C_io + (n : ℝ) * C_io * (n : ℝ))
  let C_φ : ℝ := (2 * (n + 1 : ℕ) : ℝ) * (C_u + (n : ℝ) + 1)
  have hCφ1 : 1 ≤ C_φ := by
    have h1 : (2 : ℝ) ≤ (2 * (n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * (n + 1) by omega)
    have hC0 : (0 : ℝ) ≤ C_io := zero_le_one.trans hC1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hCu0 : (0 : ℝ) ≤ C_u := by dsimp [C_u]; positivity
    have h2 : (1 : ℝ) ≤ C_u + (n : ℝ) + 1 := by linarith
    dsimp [C_φ]
    nlinarith
  refine ⟨C_φ, hCφ1, fun θ hθ r y u w hplant t ↦ ?_⟩
  have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain ⟨θ, hθ⟩ hS₂
  obtain ⟨hA, hB, hBsum⟩ := hC θ hθ
  let ψt := regressorVec n r y u t
  let ψtm1 := regressorVec n r y u (t - 1)
  have hy_coord : ∀ j : Fin (n + 1), |y (t - (j.1 : ℤ))| ≤ ‖ψt‖ + |r| := by
    intro j
    have hy_eq : y (t - (j.1 : ℤ)) = trackingError r y (t - (j.1 : ℤ)) + r := by
      rw [trackingError_def]; ring
    have htr : |trackingError r y (t - (j.1 : ℤ))| ≤ ‖ψt‖ := by
      have hc := regressorVec_apply_castAdd n r y u t j
      rw [← hc, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le ψt _
    rw [hy_eq]
    exact (abs_add_le _ _).trans (add_le_add htr le_rfl)
  have hdu_curr : ∀ k : Fin n, |diffInput u (t - (k.1 : ℤ))| ≤ ‖ψt‖ := by
    intro k
    have hc := regressorVec_apply_natAdd n r y u t k
    rw [← hc, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le ψt _
  have hdu_prev : ∀ k : Fin n, |diffInput u (t - 1 - (k.1 : ℤ))| ≤ ‖ψtm1‖ := by
    intro k
    have hc := regressorVec_apply_natAdd n r y u (t - 1) k
    rw [← hc, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le ψtm1 _
  have htr_prev : ∀ j : Fin (n + 1), |trackingError r y (t - 1 - (j.1 : ℤ))| ≤ ‖ψtm1‖ := by
    intro j
    have hc := regressorVec_apply_castAdd n r y u (t - 1) j
    rw [← hc, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le ψtm1 _
  have hu_t : |u t| ≤ C_u * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by
    have hp := hplant (t - 1)
    have ht0 : t - 1 + 1 = t := by omega
    rw [ht0] at hp
    have hu_expand : (∑ j : Fin n, plantB n θ j * u (t - 1 - (j.1 : ℤ))) =
        (∑ j : Fin n, plantB n θ j) * u t -
          ∑ j : Fin n, plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ)) := by
      have hterm : ∀ j : Fin n, plantB n θ j * u (t - 1 - (j.1 : ℤ)) =
          plantB n θ j * u t -
            plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ)) := by
        intro j
        have heq := input_sub_eq_sum_diffInput u t (j.1 + 1)
        have hsub : t - ((j.1 + 1 : ℕ) : ℤ) = t - 1 - (j.1 : ℤ) := by omega
        rw [hsub] at heq
        rw [heq]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hy_expand : y t - (∑ j : Fin n, plantA n θ j * y (t - 1 - (j.1 : ℤ))) =
        trackingError r y t -
          (∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))) +
          (1 - ∑ j : Fin n, plantA n θ j) * r := by
      have hterm : ∀ j : Fin n, plantA n θ j * y (t - 1 - (j.1 : ℤ)) =
          plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ)) + plantA n θ j * r := by
        intro j
        rw [trackingError_def]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, trackingError_def]
      ring
    have hprod_eq : (∑ j : Fin n, plantB n θ j) * u t =
        trackingError r y t -
          (∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))) +
          (1 - ∑ j : Fin n, plantA n θ j) * r - w (t - 1) +
          ∑ j : Fin n, plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ)) := by
      linarith
    have h1 : |trackingError r y t| ≤ ‖ψt‖ := by
      have htr0 : |trackingError r y t| ≤ ‖ψt‖ := by
        have hc := regressorVec_apply_castAdd n r y u t ⟨0, Nat.succ_pos n⟩
        simp only [CharP.cast_eq_zero, sub_zero] at hc
        rw [← hc, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le ψt _
      exact htr0
    have h2 : |∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))| ≤
        (n : ℝ) * C_io * ‖ψtm1‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin n, |plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))|
          ≤ ∑ _j : Fin n, C_io * ‖ψtm1‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hA j) (htr_prev ⟨j.1, by omega⟩) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * C_io * ‖ψtm1‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h3 : |(1 - ∑ j : Fin n, plantA n θ j) * r| ≤ (1 + (n : ℝ) * C_io) * |r| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg r)
      calc |1 - ∑ j : Fin n, plantA n θ j|
          ≤ |(1 : ℝ)| + |∑ j : Fin n, plantA n θ j| := abs_sub _ _
        _ ≤ 1 + ∑ j : Fin n, |plantA n θ j| := by
            rw [abs_one]
            exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 1 + ∑ _j : Fin n, C_io := add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hA j)
        _ = 1 + (n : ℝ) * C_io := by simp [Finset.sum_const, nsmul_eq_mul]
    have h4 :
        |∑ j : Fin n, plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| ≤
        (n : ℝ) * C_io * (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin n, |plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))|
          ≤ ∑ _j : Fin n, C_io * ((n : ℝ) * (‖ψt‖ + ‖ψtm1‖)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul (hB j) ?_ (abs_nonneg _) (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ k ∈ Finset.range (j.1 + 1), |diffInput u (t - (k : ℤ))|
                ≤ ∑ _k ∈ Finset.range (j.1 + 1), (‖ψt‖ + ‖ψtm1‖) := by
                  refine Finset.sum_le_sum fun k hk ↦ ?_
                  have hk_lt : k < n := by have := Finset.mem_range.mp hk; omega
                  rcases eq_or_ne k 0 with rfl | hk0
                  · simp only [CharP.cast_eq_zero, sub_zero]
                    have hc0 := hdu_curr ⟨0, hn⟩
                    simp only [CharP.cast_eq_zero, sub_zero] at hc0
                    exact hc0.trans (le_add_of_nonneg_right (norm_nonneg _))
                  · have hsub : t - (k : ℤ) = t - 1 - ((k - 1 : ℕ) : ℤ) := by omega
                    rw [hsub]
                    exact (hdu_prev ⟨k - 1, by omega⟩).trans
                      (le_add_of_nonneg_left (norm_nonneg _))
              _ = ((j.1 + 1 : ℕ) : ℝ) * (‖ψt‖ + ‖ψtm1‖) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_add]
              _ ≤ (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast (show j.1 + 1 ≤ n by omega)
        _ = (n : ℝ) * C_io * (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hrhs_le : |(∑ j : Fin n, plantB n θ j) * u t| ≤
        (2 + 2 * (n : ℝ) * C_io + (n : ℝ) * C_io * (n : ℝ)) *
          (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by
      rw [hprod_eq]
      have habs : |trackingError r y t -
          (∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))) +
          (1 - ∑ j : Fin n, plantA n θ j) * r - w (t - 1) +
          ∑ j : Fin n, plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| ≤
          |trackingError r y t| +
            |∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))| +
            |(1 - ∑ j : Fin n, plantA n θ j) * r| + |w (t - 1)| +
            |∑ j : Fin n, plantB n θ j *
              ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| := by
        calc _ ≤ |trackingError r y t -
                  (∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))) +
                  (1 - ∑ j : Fin n, plantA n θ j) * r - w (t - 1)| +
                |∑ j : Fin n, plantB n θ j *
                  ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| :=
              abs_add_le _ _
          _ ≤ (|trackingError r y t -
                  (∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))) +
                  (1 - ∑ j : Fin n, plantA n θ j) * r| + |w (t - 1)|) +
                |∑ j : Fin n, plantB n θ j *
                  ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ (|trackingError r y t -
                  (∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ)))| +
                |(1 - ∑ j : Fin n, plantA n θ j) * r| + |w (t - 1)|) +
                |∑ j : Fin n, plantB n θ j *
                  ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ |trackingError r y t| +
                |∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))| +
                |(1 - ∑ j : Fin n, plantA n θ j) * r| + |w (t - 1)| +
                |∑ j : Fin n, plantB n θ j *
                  ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| :=
              add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hC0 : (0 : ℝ) ≤ C_io := zero_le_one.trans hC1
      have hψt0 : 0 ≤ ‖ψt‖ := norm_nonneg _
      have hψtm10 : 0 ≤ ‖ψtm1‖ := norm_nonneg _
      have hr0 : 0 ≤ |r| := abs_nonneg _
      have hw0 : 0 ≤ |w (t - 1)| := abs_nonneg _
      have hsum_bd : |trackingError r y t| +
          |∑ j : Fin n, plantA n θ j * trackingError r y (t - 1 - (j.1 : ℤ))| +
          |(1 - ∑ j : Fin n, plantA n θ j) * r| + |w (t - 1)| +
          |∑ j : Fin n, plantB n θ j * ∑ k ∈ Finset.range (j.1 + 1), diffInput u (t - (k : ℤ))| ≤
          ‖ψt‖ + (n : ℝ) * C_io * ‖ψtm1‖ + (1 + (n : ℝ) * C_io) * |r| + |w (t - 1)| +
            (n : ℝ) * C_io * (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) := by
        linarith [h1, h2, h3, h4]
      refine habs.trans (hsum_bd.trans ?_)
      have h1_le : ‖ψt‖ + (n : ℝ) * C_io * ‖ψtm1‖ + (1 + (n : ℝ) * C_io) * |r| + |w (t - 1)| +
          (n : ℝ) * C_io * (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) ≤
          2 * ‖ψt‖ + (1 + (n : ℝ) * C_io) * ‖ψtm1‖ + (1 + (n : ℝ) * C_io) * |r| + |w (t - 1)| +
            (n : ℝ) * C_io * (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) := by
        nlinarith
      have h2_le : 2 * ‖ψt‖ + (1 + (n : ℝ) * C_io) * ‖ψtm1‖ + (1 + (n : ℝ) * C_io) * |r| +
          |w (t - 1)| + (n : ℝ) * C_io * (n : ℝ) * (‖ψt‖ + ‖ψtm1‖) ≤
          (2 + 2 * (n : ℝ) * C_io + (n : ℝ) * C_io * (n : ℝ)) *
            (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by
        have hnc : 0 ≤ (n : ℝ) * C_io := mul_nonneg hn0 hC0
        have hnc2 : 0 ≤ (n : ℝ) * C_io * (n : ℝ) := mul_nonneg hnc hn0
        nlinarith [mul_nonneg hnc hψt0, mul_nonneg hnc hψtm10, mul_nonneg hnc hr0,
          mul_nonneg hnc hw0, mul_nonneg hnc2 hr0, mul_nonneg hnc2 hw0]
      exact h1_le.trans h2_le
    calc |u t| = 1 * |u t| := (one_mul _).symm
      _ ≤ (C_io * |∑ j : Fin n, plantB n θ j|) * |u t| :=
          mul_le_mul_of_nonneg_right hBsum (abs_nonneg _)
      _ = C_io * |(∑ j : Fin n, plantB n θ j) * u t| := by rw [abs_mul, mul_assoc]
      _ ≤ C_io * ((2 + 2 * (n : ℝ) * C_io + (n : ℝ) * C_io * (n : ℝ)) *
            (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) :=
          mul_le_mul_of_nonneg_left hrhs_le (zero_le_one.trans hC1)
      _ = C_u * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by dsimp [C_u]; ring
  have hu_coord : ∀ j : Fin (n + 1),
      |u (t - (j.1 : ℤ))| ≤ (C_u + (n : ℝ)) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by
    intro j
    rw [input_sub_eq_sum_diffInput u t j.1]
    have hsum_du : |∑ k ∈ Finset.range j.1, diffInput u (t - (k : ℤ))| ≤ (n : ℝ) * ‖ψt‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range j.1, |diffInput u (t - (k : ℤ))|
          ≤ ∑ _k ∈ Finset.range j.1, ‖ψt‖ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < n := by have := Finset.mem_range.mp hk; omega
            exact hdu_curr ⟨k, hk_lt⟩
        _ = (j.1 : ℝ) * ‖ψt‖ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ‖ψt‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact_mod_cast (show j.1 ≤ n by omega)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hψt0 : 0 ≤ ‖ψt‖ := norm_nonneg _
    have hψtm10 : 0 ≤ ‖ψtm1‖ := norm_nonneg _
    have hr0 : 0 ≤ |r| := abs_nonneg _
    have hw0 : 0 ≤ |w (t - 1)| := abs_nonneg _
    calc |u t - ∑ k ∈ Finset.range j.1, diffInput u (t - (k : ℤ))|
        ≤ |u t| + |∑ k ∈ Finset.range j.1, diffInput u (t - (k : ℤ))| := abs_sub _ _
      _ ≤ C_u * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) + (n : ℝ) * ‖ψt‖ :=
          add_le_add hu_t hsum_du
      _ ≤ (C_u + (n : ℝ)) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by nlinarith
  have hall_coord : ∀ i : Fin (2 * (n + 1)),
      |overallStateVec n y u t i| ≤
        (C_u + (n : ℝ) + 1) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|) := by
    intro i
    have hψt0 : 0 ≤ ‖ψt‖ := norm_nonneg _
    have hψtm10 : 0 ≤ ‖ψtm1‖ := norm_nonneg _
    have hr0 : 0 ≤ |r| := abs_nonneg _
    have hw0 : 0 ≤ |w (t - 1)| := abs_nonneg _
    have hC0 : (0 : ℝ) ≤ C_io := zero_le_one.trans hC1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hCu0 : 0 ≤ C_u := by dsimp [C_u]; positivity
    by_cases hi : i.1 < n + 1
    · have hi' : i = ⟨(⟨i.1, hi⟩ : Fin (n + 1)).1, by omega⟩ := rfl
      rw [hi', overallStateVec_apply_castAdd]
      exact (hy_coord ⟨i.1, hi⟩).trans (by nlinarith)
    · let j : Fin (n + 1) := ⟨i.1 - (n + 1), by omega⟩
      have hi' : i = ⟨(n + 1) + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi', overallStateVec_apply_natAdd]
      exact (hu_coord j).trans (by nlinarith)
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin (2 * (n + 1)), ‖overallStateVec n y u t i‖ ^ 2 ≤
      (C_φ * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 := by
    calc ∑ i : Fin (2 * (n + 1)), ‖overallStateVec n y u t i‖ ^ 2
        ≤ ∑ _i : Fin (2 * (n + 1)),
            ((C_u + (n : ℝ) + 1) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hall_coord i) 2
      _ = (2 * (n + 1 : ℕ) : ℝ) *
            ((C_u + (n : ℝ) + 1) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_φ * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (2 * (n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ 2 * (n + 1) by omega)
          have hsq1 : (2 * (n + 1 : ℕ) : ℝ) ≤ (2 * (n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hA0 : 0 ≤ ((C_u + (n : ℝ) + 1) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 :=
            sq_nonneg _
          calc (2 * (n + 1 : ℕ) : ℝ) *
                  ((C_u + (n : ℝ) + 1) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2
              ≤ (2 * (n + 1 : ℕ) : ℝ) ^ 2 *
                  ((C_u + (n : ℝ) + 1) * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq1 hA0
            _ = (C_φ * (‖ψt‖ + ‖ψtm1‖ + |r| + |w (t - 1)|)) ^ 2 := by dsimp [C_φ]; ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

end StateReconstruction

end Papers.arxiv_2508_12225
