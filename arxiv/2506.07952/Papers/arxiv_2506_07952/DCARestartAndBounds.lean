module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.DCALocalSearch
public import Papers.arxiv_2506_07952.DSRepresentability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.Frobenius

/-!
# DCA with Restart and Loose $\alpha, \beta$ Bounds (`arXiv:2506.07952`)

Formalization of DCA-Restart (`alg:DCARestart`), its convergence guarantees (`theorem:DCARestart`
items a–c), existence and a concrete restarting witness, and the upper/lower Lipschitz sensitivity
bounds and sign erratum for looser `α, β` DS decomposition bounds (`app:looseBds`) from George
Orfanides, Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of Submodular
Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **DCA-Restart (`alg:DCARestart`, `theorem:DCARestart`)**:
  `Papers.arxiv_2506_07952.IsDCARestartSeq`,
  `Papers.arxiv_2506_07952.theorem_DCARestart_descent`,
  `Papers.arxiv_2506_07952.theorem_DCARestart_chain_min_of_subproblem`,
  `Papers.arxiv_2506_07952.theorem_DCARestart_chain_min`,
  `Papers.arxiv_2506_07952.theorem_DCARestart_convergence`,
  `Papers.arxiv_2506_07952.theorem_DCARestart`,
  `Papers.arxiv_2506_07952.exists_isDCARestartSeq`,
  `Papers.arxiv_2506_07952.nontrivial_dcaRestart_witness`.
- **Loose `α, β` Lipschitz bounds & sign erratum (`app:looseBds`)**:
  `Papers.arxiv_2506_07952.norm_bachSubgrad_le_of_lipschitz`,
  `Papers.arxiv_2506_07952.looseBds_subproblem_ext_eq`,
  `Papers.arxiv_2506_07952.looseBds_upper_bound`,
  `Papers.arxiv_2506_07952.looseBds_subgrad_gap_nonneg_iff`,
  `Papers.arxiv_2506_07952.looseBds_lower_bound`,
  `Papers.arxiv_2506_07952.looseBds_exists_strict_gap`,
  `Papers.arxiv_2506_07952.erratum_looseBds_abs_alpha`.

## Source correspondence

- `appendix-ds-comparison.tex` (lines 9–82): DCA-Restart sequence, descent, chain-min, and
  convergence.
- `appendix-LooseBdsEffect.tex` (lines 1–56): upper/lower Lipschitz
  bounds, strict-gap existence, and `|α|/β` sign witness.

## Formalization Notes

- `appendix-LooseBdsEffect.tex:6-7, 29`: writes `α / β` instead of `|α| / β` (or `-α / β`)
  when `α ≤ 0 < β`; lines 14–15, 17, 30, 35, 55 use `|α| / β`, and lines 15, 17 print
  `L_{\tilde{h}^t_\downarrow}` for `L_{\tilde{h}_\downarrow}`. See `erratum_looseBds_abs_alpha`
  and `looseBds_upper_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section DCARestart

/-- Predicate encoding an execution sequence of DCA with restart (`alg:DCARestart`) with
tolerances `ε`, `ε'`, and subproblem accuracy `ε_x` for `F = G - H`. -/
def IsDCARestartSeq {n m : ℕ} (F G H : (Fin n → Fin (m + 1)) → ℝ) (ε ε' ε_x : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin m) ℝ) (x xbar : ℕ → Fin n → Fin (m + 1))
    (σ : ℕ → Equiv.Perm (Fin (n * m))) (Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  let g : Matrix (Fin n) (Fin m) ℝ → EReal :=
    fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  let f := dcObjective g (bachExt H)
  X 0 ∈ rowAntitoneUnitMat n m ∧
  ∀ t : ℕ,
    IsNonIncreasingPerm (X t) (σ t) ∧
    Y t = bachSubgrad H (σ t) ∧
    Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (X t) ∧
    (Xtilde (t + 1) ∈ rowAntitoneUnitMat n m ∧
      ∀ Z : Matrix (Fin n) (Fin m) ℝ,
        g (Xtilde (t + 1)) - (frobeniusPairing n m (Xtilde (t + 1)) (Y t) : EReal) ≤
          g Z - (frobeniusPairing n m Z (Y t) : EReal) + (ε_x : EReal)) ∧
    x t = (by
      classical
      exact if X t ∈ rowAntitoneBinMat n m then thetaMap (X t) else roundMatrix F (X t)) ∧
    (xbar t ∈ latticeNeighbors (x t) ∧ ∀ z ∈ latticeNeighbors (x t), F (xbar t) ≤ F z) ∧
    X (t + 1) = (if (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
        F (xbar t) < F (x t) - ε'
      then thetaInv (xbar t) else Xtilde (t + 1))

theorem isDCARestartSeq_def {n m : ℕ} (F G H : (Fin n → Fin (m + 1)) → ℝ) (ε ε' ε_x : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin m) ℝ) (x xbar : ℕ → Fin n → Fin (m + 1))
    (σ : ℕ → Equiv.Perm (Fin (n * m))) (Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ) :
    IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y =
      (let g : Matrix (Fin n) (Fin m) ℝ → EReal :=
        fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
      let f := dcObjective g (bachExt H)
      X 0 ∈ rowAntitoneUnitMat n m ∧
      ∀ t : ℕ,
        IsNonIncreasingPerm (X t) (σ t) ∧
        Y t = bachSubgrad H (σ t) ∧
        Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (X t) ∧
        (Xtilde (t + 1) ∈ rowAntitoneUnitMat n m ∧
          ∀ Z : Matrix (Fin n) (Fin m) ℝ,
            g (Xtilde (t + 1)) - (frobeniusPairing n m (Xtilde (t + 1)) (Y t) : EReal) ≤
              g Z - (frobeniusPairing n m Z (Y t) : EReal) + (ε_x : EReal)) ∧
        x t = (by
          classical
          exact if X t ∈ rowAntitoneBinMat n m then thetaMap (X t) else roundMatrix F (X t)) ∧
        (xbar t ∈ latticeNeighbors (x t) ∧ ∀ z ∈ latticeNeighbors (x t), F (xbar t) ≤ F z) ∧
        X (t + 1) = (if (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
            F (xbar t) < F (x t) - ε'
          then thetaInv (xbar t) else Xtilde (t + 1))) := rfl

private lemma restart_toReal_dcObjective_of_mem_unit {n m : ℕ}
    {F G H : (Fin n → Fin (m + 1)) → ℝ} (hEq : ∀ z, F z = G z - H z)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ : Z ∈ rowAntitoneUnitMat n m) :
    let g := fun W ↦ bachExt G W + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) W
    dcObjective g (bachExt H) Z = (bachExtReal F Z : EReal) ∧
      (dcObjective g (bachExt H) Z).toReal = bachExtReal F Z := by
  intro g
  have hZ' := rowAntitoneUnitMat_subset_rowAntitoneMat n m hZ
  have hgZ : g Z = (bachExtReal G Z : EReal) := by simp [g, hZ', hZ]
  have hhZ : bachExt H Z = (bachExtReal H Z : EReal) := by simp [hZ']
  have hdc : dcObjective g (bachExt H) Z = (bachExtReal F Z : EReal) := by
    rw [dcObjective_of_ne_top (by rw [hgZ]; exact EReal.coe_ne_top _), hgZ, hhZ,
      ← EReal.coe_sub, prop_LE_sub hEq Z]
  exact ⟨hdc, by rw [hdc, EReal.toReal_coe]⟩

private lemma restart_g_unit_ne_top_iff {n m : ℕ} (G : (Fin n → Fin (m + 1)) → ℝ)
    (Z : Matrix (Fin n) (Fin m) ℝ) :
    (bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) ≠ ⊤ ↔
      Z ∈ rowAntitoneUnitMat n m := by
  by_cases hZ : Z ∈ rowAntitoneUnitMat n m
  · simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m hZ, hZ]
  · simp [hZ, EReal.add_top_of_ne_bot (bachExt_ne_bot G Z)]

private lemma restart_g_unit_ne_bot {n m : ℕ} (G : (Fin n → Fin (m + 1)) → ℝ)
    (Z : Matrix (Fin n) (Fin m) ℝ) :
    (bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) ≠ ⊥ := by
  by_cases hZ : Z ∈ rowAntitoneUnitMat n m
  · simp [hZ, bachExt_ne_bot]
  · simp [hZ, EReal.add_top_of_ne_bot (bachExt_ne_bot G Z)]

theorem IsDCARestartSeq.mem_unit {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ} {ε ε' ε_x : ℝ}
    {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) (t : ℕ) :
    X t ∈ rowAntitoneUnitMat n m := by
  cases t with
  | zero => exact hrst.1
  | succ k =>
    rw [(hrst.2 k).2.2.2.2.2.2]
    split_ifs
    · exact rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _)
    · exact (hrst.2 k).2.2.2.1.1

private lemma isDCARestartSeq_Fx_le_f {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hEq : ∀ z, F z = G z - H z)
    {ε ε' ε_x : ℝ} {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) (t : ℕ) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    F (x t) ≤ (f (X t)).toReal := by
  intro g f
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hXt : X t ∈ rowAntitoneUnitMat n m := hrst.mem_unit t
  rw [(restart_toReal_dcObjective_of_mem_unit hEq hXt).2]
  classical
  rw [(hrst.2 t).2.2.2.2.1]
  split_ifs with hbin
  · exact (prop_LE_extension hF0 hbin).1.symm.le
  · exact prop_LE_round hF0 hXt

private lemma isDCARestartSeq_tilde_props {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    {ε ε' ε_x : ℝ} {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) (t : ℕ) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    (f (Xtilde (t + 1))).toReal ≤ (f (X t)).toReal + ε_x ∧
      ((f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε →
        Y t ∈ TauCeti.epsSubdifferential (frobeniusPairing n m) g (ε + ε_x) (X t) ∩
          TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (X t)) := by
  intro g f
  have hXt := hrst.mem_unit t
  have hXtilde := (hrst.2 t).2.2.2.1.1
  have hgx_ne : g (X t) ≠ ⊤ := (restart_g_unit_ne_top_iff G _).2 hXt
  have hgXt_ne : g (Xtilde (t + 1)) ≠ ⊤ := (restart_g_unit_ne_top_iff G _).2 hXtilde
  have hY_sub := (hrst.2 t).2.2.1
  have hhx_top := TauCeti.ne_top_of_mem_subdifferential _ hY_sub
  have hhx_bot := TauCeti.ne_bot_of_mem_subdifferential _ hY_sub
  have hhXt_top : bachExt H (Xtilde (t + 1)) ≠ ⊤ := by
    simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m hXtilde]
  have hhXt_bot : bachExt H (Xtilde (t + 1)) ≠ ⊥ := bachExt_ne_bot H _
  have hsub_toReal : ∀ Z : Matrix (Fin n) (Fin m) ℝ, g Z ≠ ⊤ →
      (g (Xtilde (t + 1))).toReal - frobeniusPairing n m (Xtilde (t + 1)) (Y t) ≤
        (g Z).toReal - frobeniusPairing n m Z (Y t) + ε_x := fun Z hZ ↦ by
    have hle := (hrst.2 t).2.2.2.1.2 Z
    change g (Xtilde (t + 1)) - _ ≤ g Z - _ + _ at hle
    rw [← EReal.coe_toReal hgXt_ne (restart_g_unit_ne_bot G _),
      ← EReal.coe_toReal hZ (restart_g_unit_ne_bot G _),
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  have hh_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (frobeniusPairing n m)
    hY_sub hhXt_top
  rw [map_sub, LinearMap.sub_apply] at hh_sub
  have hf_X := toReal_dcObjective (g := g) (restart_g_unit_ne_bot G _) hgx_ne hhx_bot hhx_top
  have hf_Xt := toReal_dcObjective (g := g) (restart_g_unit_ne_bot G _) hgXt_ne hhXt_bot hhXt_top
  refine ⟨?_, fun hstep ↦ ⟨?_, hY_sub⟩⟩
  · have := hsub_toReal (X t) hgx_ne; dsimp only [f]; rw [hf_X, hf_Xt]; linarith
  · refine (TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (frobeniusPairing n m)
      (restart_g_unit_ne_bot G) hgx_ne).2 fun Z hZ ↦ ?_
    have := hsub_toReal Z hZ; dsimp only [f] at hstep; rw [hf_X, hf_Xt] at hstep
    rw [map_sub, LinearMap.sub_apply]; linarith

/-- **DCA-Restart approximate descent (`theorem:DCARestart` item a)**:
whenever `0 ≤ ε' + ε_x`, every iterate satisfies `f(X^{t+1}) ≤ f(X^t) + ε_x` (in both `ℝ` and
`EReal`). -/
theorem theorem_DCARestart_descent {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hEq : ∀ z, F z = G z - H z)
    {ε ε' ε_x : ℝ} (hε' : 0 ≤ ε' + ε_x)
    {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) (t : ℕ) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    (f (X (t + 1))).toReal ≤ (f (X t)).toReal + ε_x ∧ f (X (t + 1)) ≤ f (X t) + (ε_x : EReal) := by
  intro g f
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hreal : (f (X (t + 1))).toReal ≤ (f (X t)).toReal + ε_x := by
    have hX := (hrst.2 t).2.2.2.2.2.2
    change X (t + 1) = if (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
      F (xbar t) < F (x t) - ε' then thetaInv (xbar t) else Xtilde (t + 1) at hX
    rw [hX]
    split_ifs with hcond
    · have hfx := isDCARestartSeq_Fx_le_f hG0 hH0 hEq hrst t
      have hxb := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
        (thetaInv_mem_rowAntitoneBinMat (xbar t))
      have hft : (f (thetaInv (xbar t))).toReal = F (xbar t) := by
        dsimp only [f, g]
        rw [(restart_toReal_dcObjective_of_mem_unit hEq hxb).2, bachExtReal_thetaInv hF0]
      dsimp only [f, g] at hfx hft ⊢
      linarith [hcond.2]
    · exact (isDCARestartSeq_tilde_props hrst t).1
  refine ⟨hreal, ?_⟩
  dsimp only [f, g] at hreal ⊢
  rw [(restart_toReal_dcObjective_of_mem_unit hEq (hrst.mem_unit (t + 1))).1,
    (restart_toReal_dcObjective_of_mem_unit hEq (hrst.mem_unit t)).1,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  rwa [(restart_toReal_dcObjective_of_mem_unit hEq (hrst.mem_unit (t + 1))).2,
    (restart_toReal_dcObjective_of_mem_unit hEq (hrst.mem_unit t)).2] at hreal

/-- Pre-restart chain-vector optimality for DCA-Restart: under row-stability of `σ t` and
`f(X^t) - f(\tilde{X}^{t+1}) ≤ ε`, `F(x^t) ≤ F(y^r) + ε + ε_x` for every chain vector `y^r`. -/
theorem theorem_DCARestart_chain_min_of_subproblem {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε ε' ε_x : ℝ} {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) (t : ℕ)
    (hstab : IsRowStablePerm (σ t))
    (hstep : (dcObjective (fun Z ↦ bachExt G Z +
        VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) (bachExt H) (X t)).toReal -
      (dcObjective (fun Z ↦ bachExt G Z +
        VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) (bachExt H)
        (Xtilde (t + 1))).toReal ≤ ε)
    (r : Fin (n * m + 1)) :
    F (x t) ≤ F (chainVec (σ t) r) + ε + ε_x := by
  let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  have hg := bachExt_add_charIndicator_inGamma0 hG0 hGsub
  have hh := bachExt_inGamma0_of_isSubmodularOn hH0 hHsub
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hcrit_x := ((isDCARestartSeq_tilde_props hrst t).2 hstep).1
  have hXt := hrst.mem_unit t
  have htc := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
    (thetaInv_mem_rowAntitoneBinMat (chainVec (σ t) r))
  have hsub_ch : Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H)
      (thetaInv (chainVec (σ t) r)) := by
    rw [(hrst.2 t).2.1]
    exact prop_LE_subgradient hH0 hHsub (rowAntitoneUnitMat_subset_rowAntitoneMat n m htc)
      (isNonIncreasingPerm_thetaInv_chainVec hstab r) hstab
  have hcrit := prop_criticality_toReal (B := frobeniusPairing n m) hg hh
    ⟨Y t, hcrit_x, hsub_ch⟩ (by simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m hXt])
    ((restart_g_unit_ne_top_iff G _).2 htc)
  rw [(restart_toReal_dcObjective_of_mem_unit hEq htc).2, bachExtReal_thetaInv hF0] at hcrit
  have hfx := isDCARestartSeq_Fx_le_f hG0 hH0 hEq hrst t
  dsimp only [g] at hfx hcrit
  linarith

/-- **DCA-Restart chain-vector optimality (`theorem:DCARestart` item b)**: if `σ t` is
row-stable and `f(X^t) - f(X^{t+1}) ≤ ε`, then `F(x^t) ≤ F(y^r) + ε + ε_x` for all chain
vectors `y^r`. -/
theorem theorem_DCARestart_chain_min {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε ε' ε_x : ℝ}
    {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) (t : ℕ)
    (hstab : IsRowStablePerm (σ t))
    (hstep : (dcObjective (fun Z ↦ bachExt G Z +
        VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) (bachExt H) (X t)).toReal -
      (dcObjective (fun Z ↦ bachExt G Z +
        VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) (bachExt H)
        (X (t + 1))).toReal ≤ ε)
    (r : Fin (n * m + 1)) :
    F (x t) ≤ F (chainVec (σ t) r) + ε + ε_x := by
  let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  let f := dcObjective g (bachExt H)
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hstep_tilde : (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε := by
    have hX := (hrst.2 t).2.2.2.2.2.2
    change X (t + 1) = if (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
      F (xbar t) < F (x t) - ε' then thetaInv (xbar t) else Xtilde (t + 1) at hX
    by_cases hcond : (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧ F (xbar t) < F (x t) - ε'
    · exact hcond.1
    · simp only [hX, hcond, ↓reduceIte] at hstep; exact hstep
  exact theorem_DCARestart_chain_min_of_subproblem hG0 hH0 hGsub hHsub hEq hrst t hstab
    hstep_tilde r

/-- **DCA-Restart convergence (`theorem:DCARestart` item c)**: for `0 < ε`, `ε ≤ ε'`, and
lower bound `Fstar ≤ F`, within at most `(f(X^0) - Fstar) / ε` iterations some iterate `x^t`
satisfies the stopping condition `f(X^t) - f(\tilde{X}^{t+1}) ≤ ε` and is an `ε'`-local
minimum of `F`. -/
theorem theorem_DCARestart_convergence {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hEq : ∀ z, F z = G z - H z)
    {ε ε' ε_x : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ε')
    {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y)
    {Fstar : ℝ} (hFstar : ∀ z, Fstar ≤ F z) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    ∃ t : ℕ, (t : ℝ) ≤ ((f (X 0)).toReal - Fstar) / ε ∧
      (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
      IsEpsLocalMin F ε' (x t) := by
  intro g f
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hf_ge : ∀ Z ∈ rowAntitoneUnitMat n m, Fstar ≤ (f Z).toReal := fun Z hZ ↦ by
    dsimp only [f, g]
    rw [(restart_toReal_dcObjective_of_mem_unit hEq hZ).2]
    exact (hFstar (roundMatrix F Z)).trans (prop_LE_round hF0 hZ)
  let α : ℝ := ((f (X 0)).toReal - Fstar) / ε
  have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.2 (hf_ge (X 0) (hrst.mem_unit 0))) hε.le
  let T : ℕ := Nat.floor α + 1
  have hT_gt : α < (T : ℝ) := by dsimp only [T]; push_cast; exact Nat.lt_floor_add_one α
  have hex : ∃ t : Fin T, (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
      IsEpsLocalMin F ε' (x t) := by
    by_contra! hnot
    have hstep_gt : ∀ t : Fin T, ε < (f (X t)).toReal - (f (X (t + 1))).toReal := fun t ↦ by
      have hX := (hrst.2 t).2.2.2.2.2.2
      change X (t + 1) = if (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
        F (xbar t) < F (x t) - ε' then thetaInv (xbar t) else Xtilde (t + 1) at hX
      by_cases htrig : (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε
      · have hnotloc : ¬ IsEpsLocalMin F ε' (x t) := hnot t htrig
        rw [isEpsLocalMin_iff] at hnotloc; push Not at hnotloc
        obtain ⟨z, hz, hlt⟩ := hnotloc
        have hbar_lt : F (xbar t) < F (x t) - ε' := by
          linarith [(hrst.2 t).2.2.2.2.2.1.2 z hz]
        have hif : X (t + 1) = thetaInv (xbar t) := by
          simp only [hX, htrig, hbar_lt, and_self, ↓reduceIte]
        have hfx := isDCARestartSeq_Fx_le_f hG0 hH0 hEq hrst t
        have hxb := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
          (thetaInv_mem_rowAntitoneBinMat (xbar t))
        have hft : (f (thetaInv (xbar t))).toReal = F (xbar t) := by
          dsimp only [f, g]
          rw [(restart_toReal_dcObjective_of_mem_unit hEq hxb).2, bachExtReal_thetaInv hF0]
        dsimp only [f, g] at hfx hft ⊢
        rw [hif, hft]; linarith
      · have hif : X (t + 1) = Xtilde (t + 1) := by
          simp only [hX, htrig, false_and, ↓reduceIte]
        rw [hif]; exact lt_of_not_ge htrig
    have hTpos : (0 : ℕ) < T := Nat.succ_pos _
    let _ : Nonempty (Fin T) := ⟨⟨0, hTpos⟩⟩
    have hsum_gt : ∑ _t : Fin T, ε < ∑ t : Fin T, ((f (X t)).toReal - (f (X (t + 1))).toReal) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hstep_gt t
    have htele : ∑ t : Fin T, ((f (X t)).toReal - (f (X (t + 1))).toReal) =
        (f (X 0)).toReal - (f (X T)).toReal := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (f (X k)).toReal - (f (X (k + 1))).toReal) T]
      exact Finset.sum_range_sub' (fun k ↦ (f (X k)).toReal) T
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htele] at hsum_gt
    have hT_le : (T : ℝ) ≤ α := by
      have h1 : (T : ℝ) * ε < (f (X 0)).toReal - Fstar :=
        lt_of_lt_of_le hsum_gt (by linarith [hf_ge (X T) (hrst.mem_unit T)])
      exact (lt_div_iff₀ hε).2 h1 |>.le
    linarith
  obtain ⟨t, ht_trig, ht_loc⟩ := hex
  have ht_le : (t : ℕ) ≤ Nat.floor α := Nat.le_of_lt_succ t.isLt
  have ht_real : (t : ℝ) ≤ α := (Nat.cast_le.2 ht_le).trans (Nat.floor_le hα_nn)
  exact ⟨t, ht_real, ht_trig, ht_loc⟩

/-- **Main theorem for DCA-Restart (`theorem:DCARestart` items a–c)**: bundles descent,
chain-vector optimality under row-stability, and convergence to an `ε'`-local minimum. -/
theorem theorem_DCARestart {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε ε' ε_x : ℝ} (hε : 0 ≤ ε) (hε_le : ε ≤ ε') (hεx : 0 ≤ ε_x)
    {X : ℕ → Matrix (Fin n) (Fin m) ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)}
    {σ : ℕ → Equiv.Perm (Fin (n * m))} {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrst : IsDCARestartSeq F G H ε ε' ε_x X x xbar σ Xtilde Y) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    (∀ t : ℕ, (f (X (t + 1))).toReal ≤ (f (X t)).toReal + ε_x) ∧
    (∀ t : ℕ, IsRowStablePerm (σ t) → (f (X t)).toReal - (f (X (t + 1))).toReal ≤ ε →
      ∀ r : Fin (n * m + 1), F (x t) ≤ F (chainVec (σ t) r) + ε + ε_x) ∧
    (0 < ε → ∀ Fstar : ℝ, (∀ z, Fstar ≤ F z) →
      ∃ t : ℕ, (t : ℝ) ≤ ((f (X 0)).toReal - Fstar) / ε ∧
        (f (X t)).toReal - (f (Xtilde (t + 1))).toReal ≤ ε ∧
        IsEpsLocalMin F ε' (x t)) :=
  ⟨fun t ↦ (theorem_DCARestart_descent hG0 hH0 hEq (by linarith) hrst t).1,
    fun t hstab hstep r ↦
      theorem_DCARestart_chain_min hG0 hH0 hGsub hHsub hEq hrst t hstab hstep r,
    fun hε_pos Fstar hFstar ↦
      theorem_DCARestart_convergence hG0 hH0 hEq hε_pos hε_le hrst hFstar⟩

private noncomputable def dcaRestartNext {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (G H : (Fin n → Fin (m + 1)) → ℝ) (ε ε' : ℝ)
    (U : {Z : Matrix (Fin n) (Fin m) ℝ // Z ∈ rowAntitoneUnitMat n m}) :
    {Z : Matrix (Fin n) (Fin m) ℝ // Z ∈ rowAntitoneUnitMat n m} := by
  classical
  let F := fun z ↦ G z - H z
  let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  let f := dcObjective g (bachExt H)
  let σu := canonicalPerm U.1
  let Yu := bachSubgrad H σu
  let FY := fun z ↦ G z - modularMatrixFun Yu z
  let xstar := (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
  let Xtilde_next := thetaInv xstar
  let xu := if U.1 ∈ rowAntitoneBinMat n m then thetaMap U.1 else roundMatrix F U.1
  let xbar_u :=
    ((latticeNeighbors xu).exists_min_image F (latticeNeighbors_nonempty hn hm xu)).choose
  exact if (f U.1).toReal - (f Xtilde_next).toReal ≤ ε ∧ F xbar_u < F xu - ε'
    then ⟨thetaInv xbar_u,
      rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _)⟩
    else ⟨Xtilde_next,
      rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _)⟩

/-- **Existence of DCA-Restart trajectories**: for `0 < n`, `0 < m`, `0 ≤ ε_x`, normalized
submodular `G, H`, and any initial `X0 ∈ [0, 1]_↓^{n×m}`, there exists a DCA-Restart sequence
starting at `X0` with row-stable permutations `σ t`. -/
theorem exists_isDCARestartSeq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {G H : (Fin n → Fin (m + 1)) → ℝ} (hG0 : G 0 = 0) (hH0 : H 0 = 0)
    (hGsub : IsSubmodularOn Set.univ G) (hHsub : IsSubmodularOn Set.univ H)
    {ε ε' ε_x : ℝ} (hεx : 0 ≤ ε_x)
    {X0 : Matrix (Fin n) (Fin m) ℝ} (hX0 : X0 ∈ rowAntitoneUnitMat n m) :
    ∃ X x xbar σ Xtilde Y,
      X 0 = X0 ∧ (∀ t, IsRowStablePerm (σ t)) ∧
      IsDCARestartSeq (fun z ↦ G z - H z) G H ε ε' ε_x X x xbar σ Xtilde Y := by
  classical
  let F := fun z ↦ G z - H z
  let seq : ℕ → {Z : Matrix (Fin n) (Fin m) ℝ // Z ∈ rowAntitoneUnitMat n m} :=
    Nat.rec ⟨X0, hX0⟩ fun _ U ↦ dcaRestartNext hn hm G H ε ε' U
  let X : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ (seq t).1
  let σ : ℕ → Equiv.Perm (Fin (n * m)) := fun t ↦ canonicalPerm (X t)
  let Y : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ bachSubgrad H (σ t)
  let Xtilde : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ match t with
    | 0 => 0
    | k + 1 =>
      let FY := fun z ↦ G z - modularMatrixFun (Y k) z
      thetaInv (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
  let x : ℕ → Fin n → Fin (m + 1) := fun t ↦
    if X t ∈ rowAntitoneBinMat n m then thetaMap (X t) else roundMatrix F (X t)
  let xbar : ℕ → Fin n → Fin (m + 1) := fun t ↦
    ((latticeNeighbors (x t)).exists_min_image F (latticeNeighbors_nonempty hn hm (x t))).choose
  refine ⟨X, x, xbar, σ, Xtilde, Y, rfl, fun t ↦ ?_, hX0, fun t ↦ ?_⟩
  · exact isRowStablePerm_canonicalPerm (rowAntitoneUnitMat_subset_rowAntitoneMat n m (seq t).2)
  · have hU := (seq t).2
    have hperm := isNonIncreasingPerm_canonicalPerm (X t)
    have hstab := isRowStablePerm_canonicalPerm (rowAntitoneUnitMat_subset_rowAntitoneMat n m hU)
    have hY_sub := prop_LE_subgradient hH0 hHsub
      (rowAntitoneUnitMat_subset_rowAntitoneMat n m hU) hperm hstab
    let FY := fun z ↦ G z - modularMatrixFun (Y t) z
    let xstar := (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
    have hxstar_min : ∀ z, FY xstar ≤ FY z + ε_x := fun z ↦ by
      linarith [(Finset.univ.exists_min_image FY Finset.univ_nonempty).choose_spec.2
        z (Finset.mem_univ z), hεx]
    have hXt_mem : Xtilde (t + 1) ∈ rowAntitoneUnitMat n m :=
      rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _)
    have hmin_nb := ((latticeNeighbors (x t)).exists_min_image F
      (latticeNeighbors_nonempty hn hm (x t))).choose_spec
    have hstep : X (t + 1) =
        if (dcObjective (fun Z ↦ bachExt G Z +
              VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z)
            (bachExt H) (X t)).toReal -
          (dcObjective (fun Z ↦ bachExt G Z +
              VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z)
            (bachExt H) (Xtilde (t + 1))).toReal ≤ ε ∧
          F (xbar t) < F (x t) - ε'
        then thetaInv (xbar t) else Xtilde (t + 1) := by
      change (dcaRestartNext hn hm G H ε ε' (seq t)).1 = _
      dsimp only [dcaRestartNext, X, x, xbar, σ, Y, Xtilde, F]
      rw [apply_ite Subtype.val]
    exact ⟨hperm, rfl, hY_sub,
      ⟨hXt_mem, (subproblem_eps_min_to_discrete hG0 hGsub (Y t) (ε_x := ε_x)).2 xstar hxstar_min⟩,
      rfl, hmin_nb, hstep⟩

/-- **Nontrivial restarting `n = 2, m = 1` DS witness**: `G` and `H` are normalized submodular,
`F = G - H` is non-submodular, standard DCA from `X 0 = Θ⁻¹((1, 1))` stagnates at `Xtilde 1 = X 0`,
while DCA-Restart triggers a restart at `t = 0` to `X 1 = Θ⁻¹((0, 1))` and terminates at the
exact local minimum `(0, 1)`. -/
theorem nontrivial_dcaRestart_witness :
    let G : (Fin 2 → Fin 2) → ℝ := fun z ↦ if z = 0 then 0 else 1
    let H : (Fin 2 → Fin 2) → ℝ := fun z ↦
      if z 0 = 1 ∧ z 1 = 0 then 2 else if z 0 = 0 ∧ z 1 = 1 then 3 else if z = 0 then 0 else 2
    let F : (Fin 2 → Fin 2) → ℝ := fun z ↦ G z - H z
    let e01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    let e11 : Fin 2 → Fin 2 := fun _ ↦ 1
    let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦
      if t = 0 then thetaInv e11 else thetaInv e01
    let x : ℕ → Fin 2 → Fin 2 := fun t ↦ if t = 0 then e11 else e01
    let xbar : ℕ → Fin 2 → Fin 2 := fun t ↦ if t = 0 then e01 else e11
    let σ : ℕ → Equiv.Perm (Fin (2 * 1)) := fun t ↦
      if t = 0 then Equiv.refl _ else Equiv.swap 0 1
    let Xtilde : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦
      if t ≤ 1 then thetaInv e11 else thetaInv e01
    let Y : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ bachSubgrad H (σ t)
    G 0 = 0 ∧ H 0 = 0 ∧ IsSubmodularOn Set.univ G ∧ IsSubmodularOn Set.univ H ∧
      ¬ IsSubmodularOn Set.univ F ∧ IsDCARestartSeq F G H 0 0 0 X x xbar σ Xtilde Y ∧
      Xtilde 1 = X 0 ∧ X 1 = thetaInv e01 ∧ F (x 1) < F (x 0) ∧ IsEpsLocalMin F 0 (x 1) := by
  intro G H F e01 e11 X x xbar σ Xtilde Y
  let e10 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  have f2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
    rcases Nat.eq_zero_or_pos a.1 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have := a.isLt; omega))
  have fz : ∀ z : Fin 2 → Fin 2, z = 0 ∨ z = e10 ∨ z = e01 ∨ z = e11 := fun z ↦ by
    rcases f2 (z 0) with h0 | h0 <;> rcases f2 (z 1) with h1 | h1
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, e01])))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, e10]))
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1, e11])))
  have he01 : e01 ≠ 0 := fun h ↦ absurd (congrFun h 1) (by simp [e01])
  have he10 : e10 ≠ 0 := fun h ↦ absurd (congrFun h 0) (by simp [e10])
  have he11 : e11 ≠ 0 := fun h ↦ absurd (congrFun h 0) (by simp [e11])
  have hG0 : G 0 = 0 := by simp [G]
  have hH0 : H 0 = 0 := by simp [H]
  have hGvals : G 0 = 0 ∧ G e10 = 1 ∧ G e01 = 1 ∧ G e11 = 1 := by
    simp [G, he10, he01, he11]
  have hHvals : H 0 = 0 ∧ H e10 = 2 ∧ H e01 = 3 ∧ H e11 = 2 := by
    simp [H, e10, e01, e11, he11]
  have hFvals : F 0 = 0 ∧ F e10 = -1 ∧ F e01 = -2 ∧ F e11 = -1 := by
    simp only [F, hGvals.1, hGvals.2.1, hGvals.2.2.1, hGvals.2.2.2,
      hHvals.1, hHvals.2.1, hHvals.2.2.1, hHvals.2.2.2]; norm_num
  have hGsub : IsSubmodularOn Set.univ G := fun u _ v _ ↦ by
    by_cases hu : u = 0
    · have hs : u ⊔ v = v := by ext i; simp [hu]
      have hi : u ⊓ v = 0 := by ext i; simp [hu]
      rw [hs, hi, hu, add_comm]
    · by_cases hv : v = 0
      · have hs : u ⊔ v = u := by ext i; simp [hv]
        have hi : u ⊓ v = 0 := by ext i; simp [hv]
        rw [hs, hi, hv, add_comm]
      · have hs : u ⊔ v ≠ 0 := fun h ↦ hu (by
          ext i; have h0 := congrFun h i
          simp only [Pi.sup_apply, Pi.zero_apply, max_eq_iff] at h0
          rcases h0 with ⟨h0, _⟩ | ⟨h0, hle⟩
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val (le_antisymm (hle.trans_eq h0) (Fin.zero_le _)))
        dsimp only [G]; simp only [hu, hv, hs, ↓reduceIte]; split_ifs <;> norm_num
  have hHsub : IsSubmodularOn Set.univ H := fun u _ v _ ↦ by
    by_cases huv : u ≤ v
    · rw [sup_of_le_right huv, inf_of_le_left huv, add_comm]
    · by_cases hvu : v ≤ u
      · rw [sup_of_le_left hvu, inf_of_le_right hvu, add_comm]
      · have hincomp : ∀ a b : Fin 2 → Fin 2, ¬ a ≤ b → ∃ i : Fin 2, b i < a i := fun a b h ↦ by
          by_contra hall; push Not at hall; exact h hall
        obtain ⟨i, hi⟩ := hincomp u v huv; obtain ⟨j, hj⟩ := hincomp v u hvu
        have hval01 : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := fun a b h ↦
          ⟨Fin.ext (by have := b.isLt; omega), Fin.ext (by have := b.isLt; omega)⟩
        rcases f2 i with rfl | rfl <;> rcases f2 j with rfl | rfl
        · exact absurd (lt_trans hi hj) (lt_irrefl _)
        · obtain ⟨hv0, hu0⟩ := hval01 (v 0) (u 0) hi
          obtain ⟨hu1, hv1⟩ := hval01 (u 1) (v 1) hj
          have hs : u ⊔ v = e11 := by ext k; fin_cases k <;> simp [e11, hu0, hu1, hv0, hv1]
          have hi' : u ⊓ v = 0 := by ext k; fin_cases k <;> simp [hu0, hu1, hv0, hv1]
          have hue : u = e10 := by ext k; fin_cases k <;> simp [e10, hu0, hu1]
          have hve : v = e01 := by ext k; fin_cases k <;> simp [e01, hv0, hv1]
          rw [hs, hi', hue, hve]; linarith [hHvals]
        · obtain ⟨hv1, hu1⟩ := hval01 (v 1) (u 1) hi
          obtain ⟨hu0, hv0⟩ := hval01 (u 0) (v 0) hj
          have hs : u ⊔ v = e11 := by ext k; fin_cases k <;> simp [e11, hu0, hu1, hv0, hv1]
          have hi' : u ⊓ v = 0 := by ext k; fin_cases k <;> simp [hu0, hu1, hv0, hv1]
          have hue : u = e01 := by ext k; fin_cases k <;> simp [e01, hu0, hu1]
          have hve : v = e10 := by ext k; fin_cases k <;> simp [e10, hv0, hv1]
          rw [hs, hi', hue, hve]; linarith [hHvals]
        · exact absurd (lt_trans hi hj) (lt_irrefl _)
  have hF_nonsub : ¬ IsSubmodularOn Set.univ F := fun hsub ↦ by
    have h := hsub e10 (Set.mem_univ _) e01 (Set.mem_univ _)
    have hsup : e10 ⊔ e01 = e11 := by ext i; fin_cases i <;> simp [e10, e01, e11]
    have hinf : e10 ⊓ e01 = 0 := by ext i; fin_cases i <;> simp [e10, e01]
    rw [hsup, hinf] at h; linarith [hFvals]
  have h00 : matIdx (n := 2) (m := 1) 0 = (0, 0) := by decide
  have h10 : matIdx (n := 2) (m := 1) 1 = (1, 0) := by decide
  have hperm11 : IsNonIncreasingPerm (thetaInv e11) (Equiv.refl (Fin (2 * 1))) :=
    fun r₁ r₂ hr ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [matFlat_def, h00, h10, thetaInv_apply, e11] at hr ⊢
  have hperm01 : IsNonIncreasingPerm (thetaInv e01) (Equiv.swap (0 : Fin (2 * 1)) 1) :=
    fun r₁ r₂ hr ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;>
        simp [matFlat_def, h00, h10, thetaInv_apply, e01] at hr ⊢
  have hc_id_1 : chainVec (Equiv.refl (Fin (2 * 1))) (0 : Fin 2).succ = e10 := by
    ext i; rw [chainVec_succ_val, Fin.castSucc_zero, chainVec_zero]
    fin_cases i <;> simp [h00, e10]
  have hc_id_2 : chainVec (Equiv.refl (Fin (2 * 1))) (1 : Fin 2).succ = e11 := by
    have : (1 : Fin 2).succ = Fin.last (2 * 1) := rfl
    rw [this, chainVec_last]; ext i; fin_cases i <;> simp [e11]
  have idx_id_0 : (Equiv.refl (Fin (2 * 1))).symm (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) =
      0 := by decide
  have idx_id_1 : (Equiv.refl (Fin (2 * 1))).symm (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) =
      1 := by decide
  have hYid_0 : bachSubgrad H (Equiv.refl (Fin (2 * 1))) 0 0 = 2 := by
    rw [bachSubgrad_def, idx_id_0, Fin.castSucc_zero, chainVec_zero, hc_id_1]
    linarith [hHvals]
  have hYid_1 : bachSubgrad H (Equiv.refl (Fin (2 * 1))) 1 0 = 0 := by
    rw [bachSubgrad_def, idx_id_1, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
      hc_id_1, hc_id_2]; linarith [hHvals]
  have hc_sw_1 : chainVec (Equiv.swap (0 : Fin (2 * 1)) 1) (0 : Fin 2).succ = e01 := by
    ext i; rw [chainVec_succ_val, Fin.castSucc_zero, chainVec_zero]
    have hsw : Equiv.swap (0 : Fin (2 * 1)) 1 0 = 1 := by decide
    fin_cases i <;> simp [hsw, h10, e01]
  have hc_sw_2 : chainVec (Equiv.swap (0 : Fin (2 * 1)) 1) (1 : Fin 2).succ = e11 := by
    have : (1 : Fin 2).succ = Fin.last (2 * 1) := rfl
    rw [this, chainVec_last]; ext i; fin_cases i <;> simp [e11]
  have idx_sw_0 : (Equiv.swap (0 : Fin (2 * 1)) 1).symm
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) = 1 := by decide
  have idx_sw_1 : (Equiv.swap (0 : Fin (2 * 1)) 1).symm
      (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) = 0 := by decide
  have hYsw_0 : bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1) 0 0 = -1 := by
    rw [bachSubgrad_def, idx_sw_0, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
      hc_sw_1, hc_sw_2]; linarith [hHvals]
  have hYsw_1 : bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1) 1 0 = 3 := by
    rw [bachSubgrad_def, idx_sw_1, Fin.castSucc_zero, chainVec_zero, hc_sw_1]
    linarith [hHvals]
  have hmin_id : ∀ z : Fin 2 → Fin 2,
      G e11 - modularMatrixFun (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) e11 ≤
        G z - modularMatrixFun (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) z + 0 := fun z ↦ by
    have hmod : ∀ u : Fin 2 → Fin 2,
        modularMatrixFun (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) u =
          (if (0 : ℕ) < (u 0 : ℕ) then (2 : ℝ) else 0) +
            (if (0 : ℕ) < (u 1 : ℕ) then (0 : ℝ) else 0) := fun u ↦ by
      simp [modularMatrixFun_def, Fin.sum_univ_two, hYid_0, hYid_1]
    rw [hmod e11, hmod z]
    rcases fz z with rfl | rfl | rfl | rfl <;>
      simp [e10, e01, e11] <;> linarith [hGvals]
  have hmin_sw : ∀ z : Fin 2 → Fin 2,
      G e01 - modularMatrixFun (bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1)) e01 ≤
        G z - modularMatrixFun (bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1)) z + 0 := fun z ↦ by
    have hmod : ∀ u : Fin 2 → Fin 2,
        modularMatrixFun (bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1)) u =
          (if (0 : ℕ) < (u 0 : ℕ) then (-1 : ℝ) else 0) +
            (if (0 : ℕ) < (u 1 : ℕ) then (3 : ℝ) else 0) := fun u ↦ by
      simp [modularMatrixFun_def, Fin.sum_univ_two, hYsw_0, hYsw_1]
    rw [hmod e01, hmod z]
    rcases fz z with rfl | rfl | rfl | rfl <;>
      simp [e10, e01, e11] <;> linarith [hGvals]
  have hXt1_min := (subproblem_eps_min_to_discrete hG0 hGsub
    (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) (ε_x := 0)).2 e11 hmin_id
  have hXt2_min := (subproblem_eps_min_to_discrete hG0 hGsub
    (bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1)) (ε_x := 0)).2 e01 hmin_sw
  have hF0 : F 0 = 0 := by simp [F, hG0, hH0]
  have hseq : IsDCARestartSeq F G H 0 0 0 X x xbar σ Xtilde Y := by
    refine ⟨rowAntitoneBinMat_subset_rowAntitoneUnitMat 2 1 (thetaInv_mem_rowAntitoneBinMat _),
      fun t ↦ ?_⟩
    have hX_bin : X t ∈ rowAntitoneBinMat 2 1 := by
      dsimp only [X]; split_ifs <;> exact thetaInv_mem_rowAntitoneBinMat _
    have hX_mat : X t ∈ rowAntitoneMat 2 1 :=
      rowAntitoneUnitMat_subset_rowAntitoneMat 2 1
        (rowAntitoneBinMat_subset_rowAntitoneUnitMat 2 1 hX_bin)
    have hperm_t : IsNonIncreasingPerm (X t) (σ t) := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact hperm11
      · simpa [X, σ, ht] using hperm01
    have hY_t : Y t ∈ TauCeti.subdifferential (frobeniusPairing 2 1) (bachExt H) (X t) :=
      prop_LE_subgradient hH0 hHsub hX_mat hperm_t (isRowStablePerm_fin_one _)
    have hx_t : x t = (by
        classical
        exact if X t ∈ rowAntitoneBinMat 2 1 then thetaMap (X t) else roundMatrix F (X t)) := by
      simp only [hX_bin, ↓reduceIte]
      rcases eq_or_ne t 0 with rfl | ht
      · simp [X, x, thetaMap_thetaInv]
      · simp [X, x, thetaMap_thetaInv, ht]
    have hxbar_t : xbar t ∈ latticeNeighbors (x t) ∧
        ∀ z ∈ latticeNeighbors (x t), F (xbar t) ≤ F z := by
      rcases eq_or_ne t 0 with rfl | ht
      · refine ⟨(mem_latticeNeighbors_iff _ _).2 ⟨0, fun k hk ↦ by
            fin_cases k
            · exact absurd rfl hk
            · simp [x, xbar, e01, e11], Or.inr (by simp [x, xbar, e01, e11])⟩,
          fun z _ ↦ ?_⟩
        rcases fz z with rfl | rfl | rfl | rfl <;>
          simp only [xbar, ↓reduceIte] <;> linarith [hFvals]
      · refine ⟨(mem_latticeNeighbors_iff _ _).2 ⟨0, fun k hk ↦ by
            fin_cases k
            · exact absurd rfl hk
            · simp [x, xbar, ht, e01, e11], Or.inl (by simp [x, xbar, ht, e01, e11])⟩,
          fun z hz ↦ ?_⟩
        obtain ⟨i, hother, hstep⟩ := (mem_latticeNeighbors_iff _ _).1 hz
        simp only [x, ht, ↓reduceIte] at hother hstep
        simp only [xbar, ht, ↓reduceIte]
        rcases fz z with rfl | rfl | rfl | rfl
        · linarith [hFvals]
        · have hdiff := hother (if i = 0 then 1 else 0) (by fin_cases i <;> decide)
          fin_cases i <;> simp [e10, e01] at hdiff
        · fin_cases i <;> simp [e01] at hstep
        · linarith [hFvals]
    have hXt_sub : Xtilde (t + 1) ∈ rowAntitoneUnitMat 2 1 ∧
        ∀ Z, (bachExt G (Xtilde (t + 1)) +
            VariationalAnalysis.charIndicator (rowAntitoneUnitMat 2 1) (Xtilde (t + 1))) -
          (frobeniusPairing 2 1 (Xtilde (t + 1)) (Y t) : EReal) ≤
          (bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat 2 1) Z) -
            (frobeniusPairing 2 1 Z (Y t) : EReal) + (0 : EReal) := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact ⟨rowAntitoneBinMat_subset_rowAntitoneUnitMat 2 1 (thetaInv_mem_rowAntitoneBinMat _),
          hXt1_min⟩
      · have hgt : ¬ t + 1 ≤ 1 := by omega
        have hXt' : Xtilde (t + 1) = thetaInv e01 := by simp [Xtilde, hgt]
        have hYt' : Y t = bachSubgrad H (Equiv.swap (0 : Fin (2 * 1)) 1) := by simp [Y, σ, ht]
        refine ⟨hXt' ▸ rowAntitoneBinMat_subset_rowAntitoneUnitMat 2 1
            (thetaInv_mem_rowAntitoneBinMat _),
          fun Z ↦ by rw [hXt', hYt']; exact hXt2_min Z⟩
    have hX_step : X (t + 1) =
        if (dcObjective (fun Z ↦ bachExt G Z +
              VariationalAnalysis.charIndicator (rowAntitoneUnitMat 2 1) Z)
            (bachExt H) (X t)).toReal -
            (dcObjective (fun Z ↦ bachExt G Z +
              VariationalAnalysis.charIndicator (rowAntitoneUnitMat 2 1) Z) (bachExt H)
              (Xtilde (t + 1))).toReal ≤ 0 ∧ F (xbar t) < F (x t) - 0
        then thetaInv (xbar t) else Xtilde (t + 1) := by
      rcases eq_or_ne t 0 with rfl | ht
      · have h01_ne : (0 + 1 : ℕ) ≠ 0 := by omega
        have h01_le : (0 + 1 : ℕ) ≤ 1 := by omega
        have h0_le : (0 : ℝ) ≤ 0 := le_rfl
        have hlt_vals : F e01 < F e11 := by linarith [hFvals]
        simp only [X, Xtilde, xbar, x, ↓reduceIte, h01_ne, h01_le, sub_zero, sub_self,
          h0_le, hlt_vals, and_self]
      · have hgt : ¬ t + 1 ≤ 1 := by omega
        have hfalse : ¬ F e11 < F e01 := by linarith [hFvals]
        simp only [X, Xtilde, xbar, x, ht, hgt, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
          hfalse, and_false]
    exact ⟨hperm_t, rfl, hY_t, hXt_sub, hx_t, hxbar_t, hX_step⟩
  have hdec : F (x 1) < F (x 0) := by simp only [x, one_ne_zero, ↓reduceIte]; linarith [hFvals]
  have hloc : IsEpsLocalMin F 0 (x 1) := fun z _ ↦ by
    rcases fz z with rfl | rfl | rfl | rfl <;>
      simp only [x, one_ne_zero, ↓reduceIte, add_zero] <;> linarith [hFvals]
  exact ⟨hG0, hH0, hGsub, hHsub, hF_nonsub, hseq, rfl, rfl, hdec, hloc⟩

end DCARestart

section LooseBoundsEffect

open scoped InnerProductSpace Matrix.Norms.Frobenius

private lemma bachSubgrad_smul {n m : ℕ} (c : ℝ) (F : (Fin n → Fin (m + 1)) → ℝ)
    (σ : Equiv.Perm (Fin (n * m))) :
    bachSubgrad (fun x ↦ c * F x) σ = c • bachSubgrad F σ := by
  ext i j; simp [bachSubgrad_def]; ring

private lemma mem_subdifferential_bachExt_smul_pos {n m : ℕ} {c : ℝ} (hc : 0 < c)
    (F : (Fin n → Fin (m + 1)) → ℝ) (X Y : Matrix (Fin n) (Fin m) ℝ) :
    Y ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt F) X ↔
      c • Y ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt (fun z ↦ c * F z)) X := by
  simp only [mem_subdifferential_bachExt_iff_posHom, map_smul, smul_eq_mul,
    bachExtReal_smul_fun]
  constructor
  · rintro ⟨hX, hXY, hall⟩
    refine ⟨hX, by rw [hXY], fun X' hX' ↦ mul_le_mul_of_nonneg_left (hall X' hX') hc.le⟩
  · rintro ⟨hX, hXY, hall⟩
    refine ⟨hX, mul_left_cancel₀ hc.ne' hXY, fun X' hX' ↦
      le_of_mul_le_mul_left (hall X' hX') hc⟩

/-- **Subgradient norm bound from continuous-extension Lipschitz constant**: if `L ≥ 0`,
`bachExtReal Htilde` is `L`-Lipschitz on `rowAntitoneMat n m` in Frobenius norm, and `σ` is
**row-stable**, then `‖bachSubgrad Htilde σ‖ ≤ L`. -/
theorem norm_bachSubgrad_le_of_lipschitz {n m : ℕ} {Htilde : (Fin n → Fin (m + 1)) → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L)
    (hLip : ∀ Z₁ ∈ rowAntitoneMat n m, ∀ Z₂ ∈ rowAntitoneMat n m,
      |bachExtReal Htilde Z₁ - bachExtReal Htilde Z₂| ≤ L * ‖Z₁ - Z₂‖)
    {σ : Equiv.Perm (Fin (n * m))} (hstab : IsRowStablePerm σ) :
    ‖bachSubgrad Htilde σ‖ ≤ L := by
  let Ytilde := bachSubgrad Htilde σ
  by_cases hY0 : ‖Ytilde‖ = 0
  · rw [hY0]; exact hL0
  have hYpos : 0 < ‖Ytilde‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hY0)
  let δ : ℝ := 1 / (2 * (‖Ytilde‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  let Z : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i j ↦ ((n * m : ℝ) - ((σ.symm (finProdFinEquiv (i, j)) : Fin (n * m)) : ℝ))
  let Z' : Matrix (Fin n) (Fin m) ℝ := Z + δ • Ytilde
  have hZ_flat : ∀ r : Fin (n * m), matFlat Z (σ r) = (n * m : ℝ) - (r : ℝ) := fun r ↦ by
    simp only [matFlat_def, Z, Matrix.of_apply, Prod.mk.eta, finProdFinEquiv_matIdx,
      Equiv.symm_apply_apply]
  have hY_entry_le : ∀ i j, |Ytilde i j| ≤ ‖Ytilde‖ := fun i j ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm Ytilde i j
  have hδ_gap : ∀ r₁ r₂ : Fin (n * m), r₁ < r₂ →
      δ * |matFlat Ytilde (σ r₂) - matFlat Ytilde (σ r₁)| < 1 := fun r₁ r₂ _ ↦ by
    have hdiff : |matFlat Ytilde (σ r₂) - matFlat Ytilde (σ r₁)| ≤ 2 * ‖Ytilde‖ := by
      have h1 := hY_entry_le (matIdx (σ r₂)).1 (matIdx (σ r₂)).2
      have h2 := hY_entry_le (matIdx (σ r₁)).1 (matIdx (σ r₁)).2
      calc |matFlat Ytilde (σ r₂) - matFlat Ytilde (σ r₁)|
          ≤ |matFlat Ytilde (σ r₂)| + |matFlat Ytilde (σ r₁)| := abs_sub _ _
        _ ≤ ‖Ytilde‖ + ‖Ytilde‖ := add_le_add h1 h2
        _ = 2 * ‖Ytilde‖ := by ring
    calc δ * |matFlat Ytilde (σ r₂) - matFlat Ytilde (σ r₁)|
        ≤ δ * (2 * ‖Ytilde‖) := mul_le_mul_of_nonneg_left hdiff hδ_pos.le
      _ = ‖Ytilde‖ / (‖Ytilde‖ + 1) := by dsimp only [δ]; field_simp
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hZ_perm : IsNonIncreasingPerm Z σ := fun r₁ r₂ hr ↦ by
    simp only [Function.comp_apply, hZ_flat]
    linarith [show (r₁ : ℝ) ≤ (r₂ : ℝ) from Nat.cast_le.2 hr]
  have hZ'_perm : IsNonIncreasingPerm Z' σ := fun r₁ r₂ hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · have h1 : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
      have hgap := hδ_gap r₁ r₂ hlt
      have hab : δ * matFlat Ytilde (σ r₂) - δ * matFlat Ytilde (σ r₁) < 1 := calc
        δ * matFlat Ytilde (σ r₂) - δ * matFlat Ytilde (σ r₁)
            = δ * (matFlat Ytilde (σ r₂) - matFlat Ytilde (σ r₁)) := by ring
        _ ≤ δ * |matFlat Ytilde (σ r₂) - matFlat Ytilde (σ r₁)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
        _ < 1 := hgap
      simp only [Function.comp_apply, matFlat_def, Z', Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      change matFlat Z (σ r₂) + δ * matFlat Ytilde (σ r₂) ≤
        matFlat Z (σ r₁) + δ * matFlat Ytilde (σ r₁)
      rw [hZ_flat, hZ_flat]; linarith
  have hZ_mem : Z ∈ rowAntitoneMat n m := by
    intro i j₁ j₂ hj
    let r₁ := σ.symm (finProdFinEquiv (i, j₁))
    let r₂ := σ.symm (finProdFinEquiv (i, j₂))
    have hrow : (matIdx (σ r₁)).1 = (matIdx (σ r₂)).1 := by simp [r₁, r₂]
    have hcol : (matIdx (σ r₁)).2 ≤ (matIdx (σ r₂)).2 := by simp [r₁, r₂, hj]
    have hr : r₁ ≤ r₂ := (isRowStablePerm_le_iff hstab hrow).2 hcol
    simpa [matFlat_def, r₁, r₂] using hZ_perm hr
  have hZ'_mem : Z' ∈ rowAntitoneMat n m := by
    intro i j₁ j₂ hj
    let r₁ := σ.symm (finProdFinEquiv (i, j₁))
    let r₂ := σ.symm (finProdFinEquiv (i, j₂))
    have hrow : (matIdx (σ r₁)).1 = (matIdx (σ r₂)).1 := by simp [r₁, r₂]
    have hcol : (matIdx (σ r₁)).2 ≤ (matIdx (σ r₂)).2 := by simp [r₁, r₂, hj]
    have hr : r₁ ≤ r₂ := (isRowStablePerm_le_iff hstab hrow).2 hcol
    simpa [matFlat_def, r₁, r₂] using hZ'_perm hr
  have hdiff_val : bachExtReal Htilde Z' - bachExtReal Htilde Z = δ * ‖Ytilde‖ ^ 2 := by
    rw [← bachExtReal_eq_sum_of_perm Htilde hZ'_perm, ← bachExtReal_eq_sum_of_perm Htilde hZ_perm,
      ← Finset.sum_sub_distrib]
    have hsum1 : ∑ r : Fin (n * m),
        (matFlat Z' (σ r) * (Htilde (chainVec σ r.succ) - Htilde (chainVec σ r.castSucc)) -
          matFlat Z (σ r) * (Htilde (chainVec σ r.succ) - Htilde (chainVec σ r.castSucc))) =
        δ * ∑ r : Fin (n * m), (matFlat Ytilde (σ r)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hflat : matFlat Z' (σ r) - matFlat Z (σ r) = δ * matFlat Ytilde (σ r) := by
        simp [matFlat_def, Z']
      have hsub : Htilde (chainVec σ r.succ) - Htilde (chainVec σ r.castSucc) =
          matFlat Ytilde (σ r) := by
        simp [Ytilde, matFlat_def, bachSubgrad_apply_perm]
      rw [← sub_mul, hflat, hsub]; ring
    have hnorm_sq : ∑ r : Fin (n * m), (matFlat Ytilde (σ r)) ^ 2 = ‖Ytilde‖ ^ 2 := by
      simp_rw [matFlat_def]
      rw [← sum_matIdx_perm σ (fun i j ↦ (Ytilde i j) ^ 2), Matrix.frobenius_norm_def,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hsum1, hnorm_sq]
  have hlip := hLip Z' hZ'_mem Z hZ_mem
  have hnorm_diff : ‖Z' - Z‖ = δ * ‖Ytilde‖ := by
    rw [show Z' - Z = δ • Ytilde by simp [Z'], norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
  rw [hdiff_val, abs_of_nonneg (mul_nonneg hδ_pos.le (sq_nonneg _)), hnorm_diff] at hlip
  have hsq_le : ‖Ytilde‖ ^ 2 ≤ L * ‖Ytilde‖ := by
    nlinarith [show δ * (‖Ytilde‖ ^ 2) ≤ δ * (L * ‖Ytilde‖) by linarith]
  nlinarith

/-- **Subproblem continuous-extension identity (`appendix-LooseBdsEffect.tex:7`)**:
with `c = |α| / β`, `G = F + c • Htilde`, `Ytilde = bachSubgrad Htilde σ`, `Y = c • Ytilde`, and
`Ft = G - modularMatrixFun Y`, on `ℝ_↓^{n×m}` we have
`f^t_↓(X) = f_↓(X) + c * (h̃_↓(X) - ⟨X, Ytilde⟩_F)`. -/
theorem looseBds_subproblem_ext_eq {n m : ℕ} (F Htilde : (Fin n → Fin (m + 1)) → ℝ)
    (α β : ℝ) (σ : Equiv.Perm (Fin (n * m))) {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneMat n m) :
    let c := |α| / β
    let G := fun x ↦ F x + c * Htilde x
    let Ytilde := bachSubgrad Htilde σ
    let Y := c • Ytilde
    let Ft := fun x ↦ G x - modularMatrixFun Y x
    bachExtReal Ft X =
      bachExtReal F X + c * (bachExtReal Htilde X - frobeniusPairing n m X Ytilde) := by
  intro c G Ytilde Y Ft
  have h1 : bachExtReal Ft X = bachExtReal G X - bachExtReal (modularMatrixFun Y) X :=
    prop_LE_sub (fun _ ↦ rfl) X
  have h2 : bachExtReal G X = bachExtReal F X + c * bachExtReal Htilde X := by
    have ha : G = F + fun x ↦ c * Htilde x := rfl
    rw [ha, bachExtReal_add, bachExtReal_smul_fun]
  have h3 : bachExtReal (modularMatrixFun Y) X = c * frobeniusPairing n m X Ytilde := by
    rw [bachExtReal_modularMatrixFun Y hX, frobeniusPairing_symm]
    simp only [Y, map_smul, smul_eq_mul]
  rw [h1, h2, h3]; ring

/-- **Upper bound on the subproblem Lipschitz constant (`appendix-LooseBdsEffect.tex:13-17`)**:
if `σ` is **row-stable**, `f_↓` is `L_f`-Lipschitz on `ℝ_↓^{n×m}`, and
`h̃_↓` is `L_htilde`-Lipschitz (`L_htilde ≥ 0`) on `ℝ_↓^{n×m}`, then `f^t_↓` is
`(L_f + 2 * (|α| / β) * L_htilde)`-Lipschitz on `ℝ_↓^{n×m}`. -/
theorem looseBds_upper_bound {n m : ℕ} {F Htilde : (Fin n → Fin (m + 1)) → ℝ}
    {α β L_f L_htilde : ℝ} (hL_htilde : 0 ≤ L_htilde)
    (hLipF : ∀ Z₁ ∈ rowAntitoneMat n m, ∀ Z₂ ∈ rowAntitoneMat n m,
      |bachExtReal F Z₁ - bachExtReal F Z₂| ≤ L_f * ‖Z₁ - Z₂‖)
    (hLipH : ∀ Z₁ ∈ rowAntitoneMat n m, ∀ Z₂ ∈ rowAntitoneMat n m,
      |bachExtReal Htilde Z₁ - bachExtReal Htilde Z₂| ≤ L_htilde * ‖Z₁ - Z₂‖)
    {σ : Equiv.Perm (Fin (n * m))} (hstab : IsRowStablePerm σ) :
    let c := |α| / β
    let G := fun x ↦ F x + c * Htilde x
    let Y := c • bachSubgrad Htilde σ
    let Ft := fun x ↦ G x - modularMatrixFun Y x
    ∀ X ∈ rowAntitoneMat n m, ∀ X' ∈ rowAntitoneMat n m,
      0 ≤ β →
      |bachExtReal Ft X - bachExtReal Ft X'| ≤ (L_f + 2 * c * L_htilde) * ‖X - X'‖ := by
  intro c G Y Ft X hX X' hX' hβ
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg α) hβ
  have hnormY : ‖bachSubgrad Htilde σ‖ ≤ L_htilde :=
    norm_bachSubgrad_le_of_lipschitz hL_htilde hLipH hstab
  have hsubX := looseBds_subproblem_ext_eq F Htilde α β σ hX
  have hsubX' := looseBds_subproblem_ext_eq F Htilde α β σ hX'
  dsimp only [c, G, Y, Ft] at hsubX hsubX' ⊢
  rw [hsubX, hsubX']
  have hcs : |frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| ≤ L_htilde * ‖X - X'‖ := by
    rw [frobeniusPairing_eq_inner]
    calc |⟪X - X', bachSubgrad Htilde σ⟫_ℝ|
        ≤ ‖X - X'‖ * ‖bachSubgrad Htilde σ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖X - X'‖ * L_htilde := mul_le_mul_of_nonneg_left hnormY (norm_nonneg _)
      _ = L_htilde * ‖X - X'‖ := mul_comm _ _
  have hpair_sub : frobeniusPairing n m X (bachSubgrad Htilde σ) -
      frobeniusPairing n m X' (bachSubgrad Htilde σ) =
      frobeniusPairing n m (X - X') (bachSubgrad Htilde σ) := by
    rw [map_sub, LinearMap.sub_apply]
  have hid :
      (bachExtReal F X + |α| / β * (bachExtReal Htilde X -
          frobeniusPairing n m X (bachSubgrad Htilde σ))) -
        (bachExtReal F X' + |α| / β * (bachExtReal Htilde X' -
          frobeniusPairing n m X' (bachSubgrad Htilde σ))) =
      (bachExtReal F X - bachExtReal F X') +
        |α| / β * (bachExtReal Htilde X - bachExtReal Htilde X') -
        |α| / β * frobeniusPairing n m (X - X') (bachSubgrad Htilde σ) := by
    rw [← hpair_sub]; ring
  rw [hid]
  have htri :
      |(bachExtReal F X - bachExtReal F X') +
          |α| / β * (bachExtReal Htilde X - bachExtReal Htilde X') -
          |α| / β * frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| ≤
      |bachExtReal F X - bachExtReal F X'| +
        |α| / β * |bachExtReal Htilde X - bachExtReal Htilde X'| +
        |α| / β * |frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| := by
    calc |(bachExtReal F X - bachExtReal F X') +
          |α| / β * (bachExtReal Htilde X - bachExtReal Htilde X') -
          |α| / β * frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)|
        ≤ |(bachExtReal F X - bachExtReal F X') +
            |α| / β * (bachExtReal Htilde X - bachExtReal Htilde X')| +
          |(|α| / β) * frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| := abs_sub _ _
      _ ≤ (|bachExtReal F X - bachExtReal F X'| +
            |(|α| / β) * (bachExtReal Htilde X - bachExtReal Htilde X')|) +
          |(|α| / β) * frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |bachExtReal F X - bachExtReal F X'| +
            |α| / β * |bachExtReal Htilde X - bachExtReal Htilde X'| +
            |α| / β * |frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc0]
  calc |(bachExtReal F X - bachExtReal F X') +
        |α| / β * (bachExtReal Htilde X - bachExtReal Htilde X') -
        |α| / β * frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)|
      ≤ |bachExtReal F X - bachExtReal F X'| +
          |α| / β * |bachExtReal Htilde X - bachExtReal Htilde X'| +
          |α| / β * |frobeniusPairing n m (X - X') (bachSubgrad Htilde σ)| := htri
    _ ≤ L_f * ‖X - X'‖ + |α| / β * (L_htilde * ‖X - X'‖) +
          |α| / β * (L_htilde * ‖X - X'‖) :=
        add_le_add (add_le_add (hLipF X hX X' hX')
          (mul_le_mul_of_nonneg_left (hLipH X hX X' hX') hc0))
          (mul_le_mul_of_nonneg_left hcs hc0)
    _ = (L_f + 2 * (|α| / β) * L_htilde) * ‖X - X'‖ := by ring

/-- **Subgradient gap characterization (`appendix-LooseBdsEffect.tex:23-25`)**:
if `Ytilde ∈ ∂h̃_↓(X^t)`, then for every `X ∈ ℝ_↓^{n×m}`, `0 ≤ h̃_↓(X) - ⟨X, Ytilde⟩_F` with
equality iff `Ytilde ∈ ∂h̃_↓(X)` (and when `α < 0 < β`, iff `(|α|/β) • Ytilde ∈ ∂h_↓(X)`). -/
theorem looseBds_subgrad_gap_nonneg_iff {n m : ℕ} {Htilde : (Fin n → Fin (m + 1)) → ℝ}
    {X_t X Ytilde : Matrix (Fin n) (Fin m) ℝ}
    (hXt_sub : Ytilde ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt Htilde) X_t)
    (hX : X ∈ rowAntitoneMat n m) :
    0 ≤ bachExtReal Htilde X - frobeniusPairing n m X Ytilde ∧
      (bachExtReal Htilde X - frobeniusPairing n m X Ytilde = 0 ↔
        Ytilde ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt Htilde) X) ∧
      (∀ α β : ℝ, α < 0 → 0 < β →
        (bachExtReal Htilde X - frobeniusPairing n m X Ytilde = 0 ↔
          (|α| / β) • Ytilde ∈ TauCeti.subdifferential (frobeniusPairing n m)
            (bachExt (fun z ↦ (|α| / β) * Htilde z)) X)) := by
  obtain ⟨_, _, hall⟩ := (mem_subdifferential_bachExt_iff_posHom Htilde X_t Ytilde).1 hXt_sub
  have hnn : 0 ≤ bachExtReal Htilde X - frobeniusPairing n m X Ytilde :=
    sub_nonneg.2 (hall X hX)
  have hiff : bachExtReal Htilde X - frobeniusPairing n m X Ytilde = 0 ↔
      Ytilde ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt Htilde) X := by
    rw [sub_eq_zero, eq_comm, mem_subdifferential_bachExt_iff_posHom]
    exact ⟨fun heq ↦ ⟨hX, heq, hall⟩, fun h ↦ h.2.1⟩
  refine ⟨hnn, hiff, fun α β hα hβ ↦ ?_⟩
  have hc : 0 < |α| / β := div_pos (abs_pos.2 hα.ne) hβ
  exact hiff.trans (mem_subdifferential_bachExt_smul_pos hc Htilde X Ytilde)

/-- **Lower bound on the subproblem Lipschitz constant (`appendix-LooseBdsEffect.tex:27-36`)**:
for any `α : ℝ` and `0 < β` (in particular `α ≤ 0 < β`), `X_t ∈ ℝ_↓^{n×m}` with non-increasing
permutation `σ`, and any `X ∈ ℝ_↓^{n×m}` with `X ≠ X_t`,
`(|α|/β) |h̃_↓(X) - ⟨X, Ytilde⟩| / ‖X - X_t‖ - |f_↓(X) - f_↓(X_t)| / ‖X - X_t‖`
`≤ |f^t_↓(X) - f^t_↓(X_t)| / ‖X - X_t‖`. -/
theorem looseBds_lower_bound {n m : ℕ} {F Htilde : (Fin n → Fin (m + 1)) → ℝ}
    {α β : ℝ} (hβ : 0 < β) {σ : Equiv.Perm (Fin (n * m))}
    {X_t X : Matrix (Fin n) (Fin m) ℝ}
    (hXt : X_t ∈ rowAntitoneMat n m) (hσ : IsNonIncreasingPerm X_t σ)
    (hX : X ∈ rowAntitoneMat n m) :
    let c := |α| / β
    let G := fun x ↦ F x + c * Htilde x
    let Ytilde := bachSubgrad Htilde σ
    let Y := c • Ytilde
    let Ft := fun x ↦ G x - modularMatrixFun Y x
    c * |bachExtReal Htilde X - frobeniusPairing n m X Ytilde| / ‖X - X_t‖ -
        |bachExtReal F X - bachExtReal F X_t| / ‖X - X_t‖ ≤
      |bachExtReal Ft X - bachExtReal Ft X_t| / ‖X - X_t‖ := by
  intro c G Ytilde Y Ft
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg α) hβ.le
  have hsubX := looseBds_subproblem_ext_eq F Htilde α β σ hX
  have hsubXt := looseBds_subproblem_ext_eq F Htilde α β σ hXt
  have htight : bachExtReal Htilde X_t - frobeniusPairing n m X_t Ytilde = 0 :=
    sub_eq_zero.2 (frobeniusPairing_bachSubgrad_eq_bachExtReal Htilde hσ).symm
  dsimp only [c, G, Ytilde, Y, Ft] at hsubX hsubXt htight ⊢
  rw [hsubX, hsubXt, htight, mul_zero, add_zero]
  have hdiff : (bachExtReal F X + |α| / β * (bachExtReal Htilde X -
      frobeniusPairing n m X (bachSubgrad Htilde σ))) - bachExtReal F X_t =
      (bachExtReal F X - bachExtReal F X_t) +
        |α| / β * (bachExtReal Htilde X - frobeniusPairing n m X (bachSubgrad Htilde σ)) := by
    ring
  rw [hdiff]
  have hrev : |(|α| / β) * (bachExtReal Htilde X - frobeniusPairing n m X (bachSubgrad Htilde σ))| -
      |bachExtReal F X - bachExtReal F X_t| ≤
      |(bachExtReal F X - bachExtReal F X_t) +
        |α| / β * (bachExtReal Htilde X - frobeniusPairing n m X (bachSubgrad Htilde σ))| := by
    have htri := abs_add_le
      ((bachExtReal F X - bachExtReal F X_t) +
        |α| / β * (bachExtReal Htilde X - frobeniusPairing n m X (bachSubgrad Htilde σ)))
      (-(bachExtReal F X - bachExtReal F X_t))
    simp only [add_neg_cancel_comm, abs_neg] at htri
    linarith
  rw [abs_mul, abs_of_nonneg hc0] at hrev
  have hdiv := div_le_div_of_nonneg_right hrev (norm_nonneg (X - X_t))
  rwa [sub_div] at hdiv

/-- **Existence of strict subgradient gap (`appendix-LooseBdsEffect.tex:54`)**: whenever
`2 ≤ n`, `1 ≤ m`, `Htilde` is normalized (`Htilde 0 = 0`) and strictly submodular,
`X_t ∈ ℝ_↓^{n×m}`, and `σ` is a row-stable non-increasing permutation of `X_t`, there exists
`X ∈ ℝ_↓^{n×m}` with `X ≠ X_t`, `Ytilde ∉ ∂h̃_↓(X)`, and
`0 < |h̃_↓(X) - ⟨X, Ytilde⟩_F| / ‖X - X_t‖`. -/
theorem looseBds_exists_strict_gap {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {Htilde : (Fin n → Fin (m + 1)) → ℝ} (hH0 : Htilde 0 = 0)
    (hHstrict : IsStrictlySubmodularOn Set.univ Htilde)
    {X_t : Matrix (Fin n) (Fin m) ℝ} (hXt : X_t ∈ rowAntitoneMat n m)
    {σ : Equiv.Perm (Fin (n * m))} (hσ : IsNonIncreasingPerm X_t σ)
    (hstab : IsRowStablePerm σ) :
    let Ytilde := bachSubgrad Htilde σ
    ∃ X ∈ rowAntitoneMat n m, X ≠ X_t ∧
      Ytilde ∉ TauCeti.subdifferential (frobeniusPairing n m) (bachExt Htilde) X ∧
      0 < |bachExtReal Htilde X - frobeniusPairing n m X Ytilde| / ‖X - X_t‖ := by
  intro Ytilde
  have hY_sub : Ytilde ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt Htilde) X_t :=
    prop_LE_subgradient hH0 hHstrict.isSubmodularOn hXt hσ hstab
  by_contra! hall
  have hlin : ∀ X ∈ rowAntitoneMat n m,
      bachExtReal Htilde X = frobeniusPairing n m Ytilde X := fun X hX ↦ by
    rw [frobeniusPairing_symm]
    by_cases hne : X = X_t
    · subst hne; exact (frobeniusPairing_bachSubgrad_eq_bachExtReal Htilde hσ).symm
    · have hgap0 : |bachExtReal Htilde X - frobeniusPairing n m X Ytilde| / ‖X - X_t‖ ≤ 0 := by
        by_contra! hpos
        by_cases hmem :
            Ytilde ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt Htilde) X
        · have hmem' := (looseBds_subgrad_gap_nonneg_iff hY_sub hX).2.1.2 hmem
          rw [hmem', abs_zero, zero_div] at hpos
          exact lt_irrefl 0 hpos
        · exact absurd (hall X hX hne hmem) (not_le_of_gt hpos)
      have hnorm_pos : 0 < ‖X - X_t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have habs0 : |bachExtReal Htilde X - frobeniusPairing n m X Ytilde| = 0 :=
        le_antisymm (by have := (div_le_iff₀ hnorm_pos).1 hgap0; linarith) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 habs0)
  have hmod : IsModularOn Set.univ Htilde :=
    ((prop_modular_extension Htilde Ytilde).2 ⟨hH0, hlin⟩).1
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let u0 : Fin n → Fin (m + 1) := Function.update 0 i0 ⟨1, by omega⟩
  let u1 : Fin n → Fin (m + 1) := Function.update 0 i1 ⟨1, by omega⟩
  have hnot1 : ¬ u0 ≤ u1 := fun hle ↦ by
    have h := hle i0; simp [u0, u1, i0, i1, hi01] at h
  have hnot2 : ¬ u1 ≤ u0 := fun hle ↦ by
    have h := hle i1; simp [u0, u1, i0, i1, hi01.symm] at h
  have hlt := hHstrict u0 (Set.mem_univ _) u1 (Set.mem_univ _) hnot1 hnot2
  have heq := hmod u0 (Set.mem_univ _) u1 (Set.mem_univ _)
  linarith

/-- **Sign erratum witness (`appendix-LooseBdsEffect.tex:6-7, 29`)**: for `F = 0`,
`Htilde = strictSubmodularQuad 0` on `Fin 2 → Fin 2`, `α = -1 < 0 < β = 1`, all diminishing-returns
bounds hold, yet the literal `α / β` expressions `F + (α / β) * Htilde` and `(α / β) * Htilde`
fail submodularity (unlike the `|α| / β` expressions). -/
theorem erratum_looseBds_abs_alpha :
    let F : (Fin 2 → Fin 2) → ℝ := 0
    let Htilde : (Fin 2 → Fin 2) → ℝ := fun x ↦ strictSubmodularQuad 0 (fun i ↦ (x i : ℝ))
    let α : ℝ := -1
    let β : ℝ := 1
    let G_lit : (Fin 2 → Fin 2) → ℝ := fun x ↦ F x + (α / β) * Htilde x
    let H_lit : (Fin 2 → Fin 2) → ℝ := fun x ↦ (α / β) * Htilde x
    α < 0 ∧ 0 < β ∧ F 0 = 0 ∧ Htilde 0 = 0 ∧
      IsStrictlySubmodularOn Set.univ Htilde ∧
      ¬ IsSubmodularOn Set.univ G_lit ∧ ¬ IsSubmodularOn Set.univ H_lit := by
  intro F Htilde α β G_lit H_lit
  have hH0 : Htilde 0 = 0 := by simp [Htilde, strictSubmodularQuad_def]
  have hHstrict : IsStrictlySubmodularOn Set.univ Htilde := fun u _ v _ h1 h2 ↦ by
    let φ : (Fin 2 → Fin 2) → (Fin 2 → ℝ) := fun z i ↦ (z i : ℝ)
    have hnot1 : ¬ φ u ≤ φ v := fun h ↦ h1 fun i ↦ Nat.cast_le.1 (h i)
    have hnot2 : ¬ φ v ≤ φ u := fun h ↦ h2 fun i ↦ Nat.cast_le.1 (h i)
    have hsup : φ (u ⊔ v) = φ u ⊔ φ v := by ext i; simp [φ, Nat.cast_max]
    have hinf : φ (u ⊓ v) = φ u ⊓ φ v := by ext i; simp [φ, Nat.cast_min]
    change strictSubmodularQuad 0 (φ (u ⊔ v)) + strictSubmodularQuad 0 (φ (u ⊓ v)) <
      strictSubmodularQuad 0 (φ u) + strictSubmodularQuad 0 (φ v)
    rw [hsup, hinf]
    exact isStrictlySubmodularOn_strictSubmodularQuad Set.univ 0
      (φ u) (Set.mem_univ _) (φ v) (Set.mem_univ _) hnot1 hnot2
  let e10 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  let e01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let e11 : Fin 2 → Fin 2 := fun _ ↦ 1
  have hsup : e10 ⊔ e01 = e11 := by ext i; fin_cases i <;> simp [e10, e01, e11]
  have hinf : e10 ⊓ e01 = 0 := by ext i; fin_cases i <;> simp [e10, e01]
  have hnot_H : ¬ IsSubmodularOn Set.univ H_lit := fun hsub ↦ by
    have h := hsub e10 (Set.mem_univ _) e01 (Set.mem_univ _)
    rw [hsup, hinf] at h
    have hv : Htilde 0 = 0 ∧ Htilde e10 = -(1 / 2 : ℝ) ∧ Htilde e01 = -(1 / 2 : ℝ) ∧
        Htilde e11 = -2 := by
      simp [Htilde, strictSubmodularQuad_def, Fin.sum_univ_two, e10, e01, e11]; norm_num
    simp only [H_lit, α, β] at h
    linarith [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  have hnot_G : ¬ IsSubmodularOn Set.univ G_lit := by
    have heq : G_lit = H_lit := by ext x; simp [G_lit, H_lit, F]
    rwa [heq]
  exact ⟨by norm_num, by norm_num, rfl, hH0, hHstrict, hnot_G, hnot_H⟩

end LooseBoundsEffect

end Papers.arxiv_2506_07952
