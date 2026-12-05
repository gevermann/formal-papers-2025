module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Papers.arxiv_2509_26452.FormulationDefs

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Papers.arxiv_2509_26452.NearOptimalSpace

/-!
# Closest Feasible Point LP, Lagrange Dual, and Strict Separating Hyperplanes

Formalization of Section 3.2.3 (`\eqref{eq: closest-feasible-inf}`) and Appendix B.4.1
(`subsec: sep-hyperplane`, `\eqref{eq: closest-feasible-inf-DUAL}`,
`\eqref{eq: closest-feasible-inf-DUAL-OBJ}`) of ORACLE:
1. Primal attainment and strict positivity $t^* > 0$ for the closest-feasible-point LP
   whenever $z_{\mathcal{O}}^* \notin \mathcal{Z}_\varepsilon$.
2. Finite-dimensional `PiLp` Hölder inequality across all conjugate exponents
   `ENNReal.HolderConjugate p q` ($1 \le p, q \le \infty$) and weak duality for the Lagrange dual.
3. Exact `EReal` evaluation of `closestFeasibleDualObjEReal`, proving that positive dual objective
   forces dual stationarity and produces a strictly separating hyperplane
   $\mu^{*\top} z_{\mathcal{O}}^* > \mu^{*\top} z_f$ for all $z_f \in \mathcal{Z}_\varepsilon$.
4. Unconditional LP strong duality at $p = \infty$ ($q = 1$) constructing explicit dual optimal
   multipliers $(\mu^*, \lambda_A^*, \eta_S^*, \eta_F^*, \lambda_v^*)$ with $\|\mu^*\|_1 \le 1$,
   and general `PiLp p` separation via Hahn–Banach.

## Main declarations

- **Hölder pairing and Step 3 primal attainment**:
  `Papers.«arxiv-2509.26452».abs_sum_mul_le_piLp_norm_mul`,
  `Papers.«arxiv-2509.26452».closestFeasibleLPFeasible_iff_norm`,
  `Papers.«arxiv-2509.26452».exists_closestFeasibleLP_optimal`.
- **Lagrange dual evaluation, weak duality, and strict separation**:
  `Papers.«arxiv-2509.26452».closestFeasibleDualObjEReal_eq_coe_of_stationarity`,
  `Papers.«arxiv-2509.26452».closestFeasibleDualObjEReal_eq_bot_of_not_stationarity`,
  `Papers.«arxiv-2509.26452».closestFeasible_weak_duality_linfty`,
  `Papers.«arxiv-2509.26452».strict_separation_of_closestFeasibleDualObjEReal_pos`.
- **Unconditional LP strong duality ($p = \infty$) and general `PiLp p` separation**:
  `Papers.«arxiv-2509.26452».exists_closestFeasibleDual_optimal_linfty`,
  `Papers.«arxiv-2509.26452».exists_separating_cut_from_closestFeasibleLP`,
  `Papers.«arxiv-2509.26452».exists_separating_cut_piLp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 3.2.3 (`\label{eq: closest-feasible-inf}`): `closestFeasibleLPFeasible_iff_norm`,
  `exists_closestFeasibleLP_optimal`.
- Appendix B.4.1 (`\label{subsec: sep-hyperplane}`, `\label{eq: closest-feasible-inf-DUAL}`,
  `\label{eq: closest-feasible-inf-DUAL-OBJ}`): `abs_sum_mul_le_piLp_norm_mul`,
  `closestFeasibleDualObjEReal_eq_coe_of_stationarity`,
  `closestFeasibleDualObjEReal_eq_bot_of_not_stationarity`,
  `closestFeasible_weak_duality_linfty`,
  `strict_separation_of_closestFeasibleDualObjEReal_pos`,
  `exists_closestFeasibleDual_optimal_linfty`,
  `exists_separating_cut_from_closestFeasibleLP`, `exists_separating_cut_piLp`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_26452

/-! ### 1. Finite-Dimensional `PiLp` Hölder Pairing -/

section HolderPairing

/-- Finite-dimensional Hölder inequality in `PiLp`: for conjugate exponents
`ENNReal.HolderConjugate p q` ($1 \le p, q \le \infty$), `|∑ j, u j * v j| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_sum_mul_le_piLp_norm_mul {n_z : ℕ} {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    (u : PiLp q (fun _ : Fin n_z ↦ ℝ)) (v : PiLp p (fun _ : Fin n_z ↦ ℝ)) :
    |∑ j : Fin n_z, u j * v j| ≤ ‖u‖ * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  rcases eq_or_ne p ⊤ with rfl | hpTop
  · have hq1 : q = 1 := by
      have hinv : (⊤ : ℝ≥0∞)⁻¹ + q⁻¹ = 1 := by simpa using hpq.inv_add_inv_eq_inv
      simpa only [ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] using hinv
    subst hq1
    rw [PiLp.norm_eq_of_L1]
    calc
      ∑ j : Fin n_z, |u j| * |v j|
          ≤ ∑ j : Fin n_z, |u j| * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
      _ = (∑ j : Fin n_z, |u j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ = (∑ j : Fin n_z, ‖u j‖) * ‖v‖ := by simp [Real.norm_eq_abs]
  · rcases eq_or_ne q ⊤ with rfl | hqTop
    · have hp1 : p = 1 := by
        have hinv : p⁻¹ + (⊤ : ℝ≥0∞)⁻¹ = 1 := by simpa using hpq.inv_add_inv_eq_inv
        simpa only [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] using hinv
      subst hp1
      rw [PiLp.norm_eq_of_L1]
      calc
        ∑ j : Fin n_z, |u j| * |v j|
            ≤ ∑ j : Fin n_z, ‖u‖ * |v j| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le u j) (abs_nonneg _)
        _ = ‖u‖ * ∑ j : Fin n_z, |v j| := (Finset.mul_sum _ _ _).symm
        _ = ‖u‖ * ∑ j : Fin n_z, ‖v j‖ := by simp [Real.norm_eq_abs]
    · have hinv : p⁻¹ + q⁻¹ = 1 := by simpa using hpq.inv_add_inv_eq_inv
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp at hinv
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hinv
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
      have hreal_conj : p.toReal.HolderConjugate q.toReal := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · have h1 : (1 : ℝ≥0∞) ≤ p := by
            rw [← ENNReal.inv_le_one]
            calc
              p⁻¹ ≤ p⁻¹ + q⁻¹ := le_self_add
              _ = 1 := hinv
          have hp_ge_one : 1 ≤ p.toReal := by
            simpa using ENNReal.toReal_mono hpTop h1
          exact lt_of_le_of_ne hp_ge_one (by
            intro hpeq
            have hp1 : p = 1 := (ENNReal.toReal_eq_one_iff p).mp hpeq.symm
            rw [hp1, inv_one] at hinv
            have hq_inv : q⁻¹ = 0 :=
              (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hinv.trans (add_zero 1).symm)
            exact hqTop (ENNReal.inv_eq_zero.mp hq_inv))
        · have htoReal := congrArg ENNReal.toReal hinv
          rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
            ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at htoReal
          exact htoReal
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
        (f := fun j ↦ |u j|) (g := fun j ↦ |v j|) hreal_conj.symm
        (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
      rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hp_pos]
      simpa only [Real.norm_eq_abs] using hholder

end HolderPairing

/-! ### 2. Step 3 Closest-Feasible LP Attainment and Dual Evaluation -/

section ClosestFeasibleLPAndDual

/-- In positive dimension `[NeZero n_z]`, `closestFeasibleLPFeasible` rewrites the `2 * n_z`
coordinate inequalities as `‖zO_star - zF‖ ≤ t` in the sup norm on `Fin n_z → ℝ`. -/
theorem closestFeasibleLPFeasible_iff_norm {n_x n_i n_e n_z : ℕ} [NeZero n_z]
    {P : LinearProgram n_x n_i n_e} {S : Matrix (Fin n_z) (Fin n_x) ℝ}
    {vStar ε : ℝ} {zO_star : Fin n_z → ℝ} {t : ℝ} {zF : Fin n_z → ℝ} {x : Fin n_x → ℝ} :
    closestFeasibleLPFeasible P S vStar ε zO_star t zF x ↔
      ‖zO_star - zF‖ ≤ t ∧ S *ᵥ x = zF ∧ x ∈ P.nearOptimalSet vStar ε := by
  have : Nonempty (Fin n_z) := Fin.pos_iff_nonempty.mp (NeZero.pos n_z)
  rw [closestFeasibleLPFeasible_iff, pi_norm_le_iff_of_nonempty]
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]

/-- **Attainment for the closest-feasible-point LP (`Step 3`)**: in positive dimension
`[NeZero n_z]`, whenever `Z = P.projectedNearOptimalSet S vStar ε` is nonempty and compact, there
exists an optimal triple `(tStar, zF, xStar)` minimizing `t` with
`tStar = ‖zO_star - zF‖ = Metric.infDist zO_star Z`, and `0 < tStar` whenever
`zO_star ∉ Z`. -/
theorem exists_closestFeasibleLP_optimal {n_x n_i n_e n_z : ℕ} [NeZero n_z]
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star : Fin n_z → ℝ)
    (hne : (P.projectedNearOptimalSet S vStar ε).Nonempty)
    (hK : IsCompact (P.projectedNearOptimalSet S vStar ε)) :
    ∃ (tStar : ℝ) (zF : Fin n_z → ℝ) (xStar : Fin n_x → ℝ),
      closestFeasibleLPFeasible P S vStar ε zO_star tStar zF xStar ∧
      (∀ t' zF' x', closestFeasibleLPFeasible P S vStar ε zO_star t' zF' x' → tStar ≤ t') ∧
      tStar = ‖zO_star - zF‖ ∧
      tStar = Metric.infDist zO_star (P.projectedNearOptimalSet S vStar ε) ∧
      (zO_star ∉ P.projectedNearOptimalSet S vStar ε → 0 < tStar) := by
  obtain ⟨zF, hzF, hdist⟩ := hK.exists_infDist_eq_dist hne zO_star
  obtain ⟨xStar, hSx, hxStar⟩ := (LinearProgram.mem_projectedNearOptimalSet_iff P).mp hzF
  let tStar := Metric.infDist zO_star (P.projectedNearOptimalSet S vStar ε)
  have ht_norm : tStar = ‖zO_star - zF‖ := by
    dsimp [tStar]
    rwa [dist_eq_norm] at hdist
  have hfeas : closestFeasibleLPFeasible P S vStar ε zO_star tStar zF xStar :=
    closestFeasibleLPFeasible_iff_norm.mpr ⟨ht_norm.ge, hSx, hxStar⟩
  refine ⟨tStar, zF, xStar, hfeas, ?_, ht_norm, rfl, ?_⟩
  · intro t' zF' x' hfeas'
    obtain ⟨hnorm', hSx', hx'⟩ := closestFeasibleLPFeasible_iff_norm.mp hfeas'
    have hzF' : zF' ∈ P.projectedNearOptimalSet S vStar ε :=
      (LinearProgram.mem_projectedNearOptimalSet_iff P).mpr ⟨x', hSx', hx'⟩
    calc
      tStar ≤ dist zO_star zF' := Metric.infDist_le_dist_of_mem hzF'
      _ = ‖zO_star - zF'‖ := dist_eq_norm zO_star zF'
      _ ≤ t' := hnorm'
  · intro hnotmem
    have hne_z : zO_star ≠ zF := fun h ↦ hnotmem (h ▸ hzF)
    rw [ht_norm]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne_z)

private lemma piLp_norm_toLp_top {n_z : ℕ} (v : Fin n_z → ℝ) :
    ‖WithLp.toLp ⊤ v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun j ↦ norm_le_pi_norm v j) (norm_nonneg v)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    exact PiLp.norm_apply_le (WithLp.toLp ⊤ v) j

private lemma dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma closestFeasibleLagrangianTerm_expand {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (mu : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
    (etaF : Fin n_e → ℝ) (lamV : ℝ) (x : Fin n_x → ℝ) (zF : Fin n_z → ℝ) :
    closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV x zF =
      (P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost) ⬝ᵥ x -
        (etaS + mu) ⬝ᵥ zF -
        (lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) := by
  rw [closestFeasibleLagrangianTerm_def, dotProduct_sub, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_transpose, dotProduct_mulVec_transpose, dotProduct_mulVec_transpose,
    add_dotProduct, add_dotProduct, add_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- When the dual stationarity conditions
$A^\top \lambda_A + S^\top \eta_S + F^\top \eta_F + \lambda_v c = 0$ and $\eta_S + \mu = 0$
hold, `closestFeasibleDualObjEReal` evaluates to the finite real constant
$\mu^\top z_{\mathcal{O}}^* - (\lambda_A^\top b + \eta_F^\top d +
\lambda_v v^*(1 + \varepsilon))$. -/
theorem closestFeasibleDualObjEReal_eq_coe_of_stationarity {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star mu : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
    (etaF : Fin n_e → ℝ) (lamV : ℝ)
    (hstatX : P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0)
    (hstatZ : etaS + mu = 0) :
    closestFeasibleDualObjEReal P S vStar ε zO_star mu lamA etaS etaF lamV =
      ((mu ⬝ᵥ zO_star -
        (lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) : ℝ) : EReal) := by
  rw [closestFeasibleDualObjEReal_def]
  have hconst :
      ((fun p : (Fin n_x → ℝ) × (Fin n_z → ℝ) ↦
        (closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV p.1 p.2 : EReal)) ''
          Set.univ) =
      {((-(lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) : ℝ) : EReal)} := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, zF⟩, rfl⟩
      rw [closestFeasibleLagrangianTerm_expand, hstatX, hstatZ, zero_dotProduct, zero_dotProduct]
      congr 1
      ring
    · rintro rfl
      refine ⟨(0, 0), ?_⟩
      rw [closestFeasibleLagrangianTerm_expand, hstatX, hstatZ, zero_dotProduct, zero_dotProduct]
      congr 1
      ring
  rw [hconst, csInf_singleton, ← EReal.coe_add, ← sub_eq_add_neg]

/-- If either dual stationarity equation fails, the unconstrained infimum over `(x, z_f)` in
`closestFeasibleDualObjEReal` is `⊥`. -/
theorem closestFeasibleDualObjEReal_eq_bot_of_not_stationarity {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star mu : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
    (etaF : Fin n_e → ℝ) (lamV : ℝ)
    (hnot : ¬ (P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0 ∧
      etaS + mu = 0)) :
    closestFeasibleDualObjEReal P S vStar ε zO_star mu lamA etaS etaF lamV = ⊥ := by
  rw [closestFeasibleDualObjEReal_def]
  have hinf :
      sInf ((fun p : (Fin n_x → ℝ) × (Fin n_z → ℝ) ↦
        (closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV p.1 p.2 : EReal)) ''
          Set.univ) = ⊥ := by
    rw [sInf_eq_bot]
    intro b hb
    rcases b with _ | _ | r
    · exact absurd rfl hb.ne
    · exact ⟨_, ⟨(0, 0), Set.mem_univ _, rfl⟩, EReal.coe_lt_top _⟩
    · let gX := P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost
      let gZ := etaS + mu
      let c0 := lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))
      by_cases hgX : gX = 0
      · have hgZ : gZ ≠ 0 := fun h ↦ hnot ⟨hgX, h⟩
        have hpos : 0 < gZ ⬝ᵥ gZ := by
          rw [dotProduct]
          refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ?_
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hgZ
          exact ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
        let R : ℝ := max 0 ((|r| + |c0| + 1) / (gZ ⬝ᵥ gZ))
        refine ⟨(closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV 0 (R • gZ) :
          EReal), ⟨(0, R • gZ), Set.mem_univ _, rfl⟩, ?_⟩
        change ((closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV 0 (R • gZ) :
          ℝ) : EReal) < (r : EReal)
        rw [EReal.coe_lt_coe_iff, closestFeasibleLagrangianTerm_expand]
        change gX ⬝ᵥ (0 : Fin n_x → ℝ) - gZ ⬝ᵥ (R • gZ) - c0 < r
        rw [dotProduct_zero, dotProduct_smul, smul_eq_mul, zero_sub]
        have hR : (|r| + |c0| + 1) / (gZ ⬝ᵥ gZ) ≤ R := le_max_right _ _
        have hmul : |r| + |c0| + 1 ≤ R * (gZ ⬝ᵥ gZ) := (div_le_iff₀ hpos).mp hR
        linarith [neg_abs_le r, neg_abs_le c0]
      · have hpos : 0 < gX ⬝ᵥ gX := by
          rw [dotProduct]
          refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ?_
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hgX
          exact ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
        let R : ℝ := max 0 ((|r| + |c0| + 1) / (gX ⬝ᵥ gX))
        refine ⟨(closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV (-R • gX) 0 :
          EReal), ⟨(-R • gX, 0), Set.mem_univ _, rfl⟩, ?_⟩
        change ((closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV (-R • gX) 0 :
          ℝ) : EReal) < (r : EReal)
        rw [EReal.coe_lt_coe_iff, closestFeasibleLagrangianTerm_expand]
        change gX ⬝ᵥ (-R • gX) - gZ ⬝ᵥ (0 : Fin n_z → ℝ) - c0 < r
        rw [dotProduct_zero, dotProduct_smul, smul_eq_mul, neg_mul, sub_zero]
        have hR : (|r| + |c0| + 1) / (gX ⬝ᵥ gX) ≤ R := le_max_right _ _
        have hmul : |r| + |c0| + 1 ≤ R * (gX ⬝ᵥ gX) := (div_le_iff₀ hpos).mp hR
        linarith [neg_abs_le r, neg_abs_le c0]
  rw [hinf, EReal.add_bot]

/-- **Weak duality for the closest-feasible Lagrange dual at $p = \infty$ ($q = 1$)**: in
positive dimension `[NeZero n_z]`, for any dual-feasible `(mu, lamA, lamV)` (`‖mu‖₁ ≤ 1`,
`lamA ≥ 0`, `lamV ≥ 0`) and primal-feasible `(t, zF, x)`,
`closestFeasibleDualObjEReal ... ≤ (t : EReal)`. -/
theorem closestFeasible_weak_duality_linfty {n_x n_i n_e n_z : ℕ} [NeZero n_z]
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star : Fin n_z → ℝ)
    {mu : PiLp 1 (fun _ : Fin n_z ↦ ℝ)} {lamA : Fin n_i → ℝ} {etaS : Fin n_z → ℝ}
    {etaF : Fin n_e → ℝ} {lamV : ℝ}
    (hdual : IsClosestFeasibleDualFeasible 1 mu lamA lamV)
    {t : ℝ} {zF : Fin n_z → ℝ} {x : Fin n_x → ℝ}
    (hprim : closestFeasibleLPFeasible P S vStar ε zO_star t zF x) :
    closestFeasibleDualObjEReal P S vStar ε zO_star (WithLp.ofLp mu) lamA etaS etaF lamV ≤
      (t : EReal) := by
  by_cases hstat :
      P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0 ∧
        etaS + WithLp.ofLp mu = 0
  · rw [closestFeasibleDualObjEReal_eq_coe_of_stationarity P S vStar ε zO_star (WithLp.ofLp mu)
      lamA etaS etaF lamV hstat.1 hstat.2, EReal.coe_le_coe_iff]
    obtain ⟨hlamA, hlamV, hmu_norm⟩ := isClosestFeasibleDualFeasible_iff.mp hdual
    obtain ⟨hnorm, hSx, hx⟩ := closestFeasibleLPFeasible_iff_norm.mp hprim
    obtain ⟨⟨hineq, heq⟩, hcost⟩ := (LinearProgram.mem_nearOptimalSet_iff P).mp hx
    have hdot_le : WithLp.ofLp mu ⬝ᵥ (zO_star - zF) ≤ t := by
      have h1 : |∑ j : Fin n_z, mu j * (zO_star j - zF j)| ≤
          ‖mu‖ * ‖WithLp.toLp ⊤ (zO_star - zF)‖ :=
        abs_sum_mul_le_piLp_norm_mul mu (WithLp.toLp ⊤ (zO_star - zF))
      have h2 : ‖WithLp.toLp ⊤ (zO_star - zF)‖ ≤ t :=
        (piLp_norm_toLp_top (zO_star - zF)).trans_le hnorm
      calc
        WithLp.ofLp mu ⬝ᵥ (zO_star - zF)
            = ∑ j : Fin n_z, mu j * (zO_star j - zF j) := rfl
        _ ≤ |∑ j : Fin n_z, mu j * (zO_star j - zF j)| := le_abs_self _
        _ ≤ ‖mu‖ * ‖WithLp.toLp ⊤ (zO_star - zF)‖ := h1
        _ ≤ 1 * t := mul_le_mul hmu_norm h2 (norm_nonneg _) zero_le_one
        _ = t := one_mul t
    have hlag_nonpos :
        closestFeasibleLagrangianTerm P S vStar ε (WithLp.ofLp mu) lamA etaS etaF lamV x zF +
          WithLp.ofLp mu ⬝ᵥ zF ≤ 0 := by
      rw [closestFeasibleLagrangianTerm_def]
      have hA_nonpos : lamA ⬝ᵥ (P.ineqMat *ᵥ x - P.ineqRhs) ≤ 0 := by
        rw [dotProduct]
        exact Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hlamA i) (sub_nonpos.mpr (hineq i))
      have hS_zero : etaS ⬝ᵥ (S *ᵥ x - zF) = 0 := by
        rw [hSx, sub_self, dotProduct_zero]
      have hF_zero : etaF ⬝ᵥ (P.eqMat *ᵥ x - P.eqRhs) = 0 := by
        rw [heq, sub_self, dotProduct_zero]
      have hv_nonpos : lamV * (P.cost ⬝ᵥ x - vStar * (1 + ε)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlamV (sub_nonpos.mpr hcost)
      linarith
    have hlag_eq :
        closestFeasibleLagrangianTerm P S vStar ε (WithLp.ofLp mu) lamA etaS etaF lamV x zF =
          -(lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) := by
      rw [closestFeasibleLagrangianTerm_expand, hstat.1, hstat.2, zero_dotProduct, zero_dotProduct]
      ring
    rw [dotProduct_sub] at hdot_le
    linarith
  · rw [closestFeasibleDualObjEReal_eq_bot_of_not_stationarity P S vStar ε zO_star
      (WithLp.ofLp mu) lamA etaS etaF lamV hstat]
    exact bot_le

/-- **Strict separating hyperplane from positive Lagrange dual objective (`Appendix B.4.1`)**:
whenever $\lambda_A \ge 0$, $\lambda_v \ge 0$, and the Lagrange dual objective
`closestFeasibleDualObjEReal` is strictly positive (`> 0`), dual stationarity holds and $\mu^*$
defines a hyperplane strictly separating $z_{\mathcal{O}}^*$ from the entire projected
near-optimal space: $\mu^{*\top} z_f < \mu^{*\top} z_{\mathcal{O}}^*$ for every
$z_f \in \mathcal{Z}_\varepsilon$. -/
theorem strict_separation_of_closestFeasibleDualObjEReal_pos {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star mu : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
    (etaF : Fin n_e → ℝ) (lamV : ℝ)
    (hlamA : ∀ i, 0 ≤ lamA i) (hlamV : 0 ≤ lamV)
    (hpos : (0 : EReal) <
      closestFeasibleDualObjEReal P S vStar ε zO_star mu lamA etaS etaF lamV) :
    (P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0 ∧
      etaS + mu = 0) ∧
    ∀ zF ∈ P.projectedNearOptimalSet S vStar ε, mu ⬝ᵥ zF < mu ⬝ᵥ zO_star := by
  have hstat : P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0 ∧
      etaS + mu = 0 := by
    by_contra hnot
    rw [closestFeasibleDualObjEReal_eq_bot_of_not_stationarity P S vStar ε zO_star mu lamA etaS
      etaF lamV hnot] at hpos
    exact not_lt_of_ge bot_le hpos
  rw [closestFeasibleDualObjEReal_eq_coe_of_stationarity P S vStar ε zO_star mu lamA etaS etaF
    lamV hstat.1 hstat.2, EReal.coe_pos] at hpos
  refine ⟨hstat, fun zF hzF ↦ ?_⟩
  obtain ⟨x, hSx, hx⟩ := (LinearProgram.mem_projectedNearOptimalSet_iff P).mp hzF
  obtain ⟨⟨hineq, heq⟩, hcost⟩ := (LinearProgram.mem_nearOptimalSet_iff P).mp hx
  have hlag_eq :
      closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV x zF =
        -(lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) := by
    rw [closestFeasibleLagrangianTerm_expand, hstat.1, hstat.2, zero_dotProduct, zero_dotProduct]
    ring
  have hlag_nonpos :
      closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV x zF + mu ⬝ᵥ zF ≤ 0 := by
    rw [closestFeasibleLagrangianTerm_def]
    have hA_nonpos : lamA ⬝ᵥ (P.ineqMat *ᵥ x - P.ineqRhs) ≤ 0 := by
      rw [dotProduct]
      exact Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlamA i) (sub_nonpos.mpr (hineq i))
    have hS_zero : etaS ⬝ᵥ (S *ᵥ x - zF) = 0 := by
      rw [hSx, sub_self, dotProduct_zero]
    have hF_zero : etaF ⬝ᵥ (P.eqMat *ᵥ x - P.eqRhs) = 0 := by
      rw [heq, sub_self, dotProduct_zero]
    have hv_nonpos : lamV * (P.cost ⬝ᵥ x - vStar * (1 + ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlamV (sub_nonpos.mpr hcost)
    linarith
  linarith

end ClosestFeasibleLPAndDual

/-! ### 3. Unconditional LP Strong Duality ($p = \infty$) and General `PiLp p` Separation -/

section StrongDualityAndSeparation

private abbrev ClosestRowIdx (n_z n_i n_e : ℕ) :=
  (Fin n_z ⊕ Fin n_z) ⊕ ((Fin n_i ⊕ Unit) ⊕ ((Fin n_z ⊕ Fin n_z) ⊕ (Fin n_e ⊕ Fin n_e)))

private abbrev ClosestVarIdx (n_z n_x : ℕ) :=
  Unit ⊕ (Fin n_z ⊕ Fin n_x)

private def closestPrimalMatrix {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ) :
    Matrix (ClosestRowIdx n_z n_i n_e) (ClosestVarIdx n_z n_x) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl (.inl _), .inl () => 1
    | .inl (.inl j), .inr (.inl k) => if j = k then 1 else 0
    | .inl (.inl _), .inr (.inr _) => 0
    | .inl (.inr _), .inl () => 1
    | .inl (.inr j), .inr (.inl k) => if j = k then -1 else 0
    | .inl (.inr _), .inr (.inr _) => 0
    | .inr (.inl (.inl i)), .inr (.inr j) => -P.ineqMat i j
    | .inr (.inl (.inl _)), _ => 0
    | .inr (.inl (.inr ())), .inr (.inr j) => -P.cost j
    | .inr (.inl (.inr ())), _ => 0
    | .inr (.inr (.inl (.inl j))), .inr (.inl k) => if j = k then 1 else 0
    | .inr (.inr (.inl (.inl j))), .inr (.inr k) => -S j k
    | .inr (.inr (.inl (.inl _))), .inl () => 0
    | .inr (.inr (.inl (.inr j))), .inr (.inl k) => if j = k then -1 else 0
    | .inr (.inr (.inl (.inr j))), .inr (.inr k) => S j k
    | .inr (.inr (.inl (.inr _))), .inl () => 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr j) => -P.eqMat i j
    | .inr (.inr (.inr (.inl _))), _ => 0
    | .inr (.inr (.inr (.inr i))), .inr (.inr j) => P.eqMat i j
    | .inr (.inr (.inr (.inr _))), _ => 0

private def closestPrimalRhs {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (vStar ε : ℝ) (zO_star : Fin n_z → ℝ) :
    ClosestRowIdx n_z n_i n_e → ℝ
  | .inl (.inl j) => zO_star j
  | .inl (.inr j) => -zO_star j
  | .inr (.inl (.inl i)) => -P.ineqRhs i
  | .inr (.inl (.inr ())) => -(vStar * (1 + ε))
  | .inr (.inr (.inl (.inl _))) => 0
  | .inr (.inr (.inl (.inr _))) => 0
  | .inr (.inr (.inr (.inl i))) => -P.eqRhs i
  | .inr (.inr (.inr (.inr i))) => P.eqRhs i

private def closestPrimalCost (n_z n_x : ℕ) : ClosestVarIdx n_z n_x → ℝ
  | .inl () => 1
  | .inr _ => 0

private def packClosestVar {n_z n_x : ℕ} (t : ℝ) (zF : Fin n_z → ℝ) (x : Fin n_x → ℝ) :
    ClosestVarIdx n_z n_x → ℝ
  | .inl () => t
  | .inr (.inl j) => zF j
  | .inr (.inr j) => x j

private lemma closestPrimalFeasible_iff {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star : Fin n_z → ℝ) (w : ClosestVarIdx n_z n_x → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (closestPrimalMatrix P S)
        (closestPrimalRhs P vStar ε zO_star) w ↔
      closestFeasibleLPFeasible P S vStar ε zO_star (w (.inl ()))
        (fun j ↦ w (.inr (.inl j))) (fun j ↦ w (.inr (.inr j))) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, closestFeasibleLPFeasible_iff]
  simp only [closestPrimalMatrix, closestPrimalRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, Sum.forall,
    LinearProgram.mem_nearOptimalSet_iff, LinearProgram.isFeasible_iff, Pi.le_def, funext_iff]
  have hunit : (default : Unit) = () := rfl
  simp only [hunit]
  constructor
  · rintro ⟨⟨hpos, hneg⟩, ⟨hineq, hcost⟩, ⟨hS1, hS2⟩, ⟨hF1, hF2⟩⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · have hp := hpos j
      have hn := hneg j
      simp only [ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at hp hn
      constructor <;> linarith
    · have h1 := hS1 j
      have h2 := hS2 j
      simp only [ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, zero_add, Finset.sum_neg_distrib] at h1 h2
      linarith
    · have hi := hineq i
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib] at hi
      linarith
    · have h1 := hF1 i
      have h2 := hF2 i
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      linarith
    · have hc := hcost ()
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib] at hc
      linarith
  · rintro ⟨hbox, hSx, ⟨hineq, heq⟩, hcost⟩
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun _ ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
      ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have hb := (hbox j).2
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.sum_const_zero, add_zero]
      linarith
    · have hb := (hbox j).1
      simp only [ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
      linarith
    · have hi := hineq i
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib]
      linarith
    · simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib]
      linarith
    · have hj := hSx j
      simp only [ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, zero_add, Finset.sum_neg_distrib]
      linarith
    · have hj := hSx j
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_add]
      linarith
    · have hi := heq i
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib]
      linarith
    · have hi := heq i
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      linarith

/-- **Unconditional LP strong duality for the closest-feasible-point problem (`p = ∞`, `q = 1`)**:
for every primal-optimal triple `(tStar, zF, xStar)` of `closestFeasibleLPFeasible`, there exist
dual multipliers `(muStar, lamA, etaS, etaF, lamV)` satisfying
`IsClosestFeasibleDualFeasible 1 muStar lamA lamV`, dual stationarity, and exact equality
`closestFeasibleDualObjEReal P S vStar ε zO_star (WithLp.ofLp muStar) lamA etaS etaF lamV =
  (tStar : EReal)`. -/
theorem exists_closestFeasibleDual_optimal_linfty {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star : Fin n_z → ℝ)
    {tStar : ℝ} {zF : Fin n_z → ℝ} {xStar : Fin n_x → ℝ}
    (hfeas : closestFeasibleLPFeasible P S vStar ε zO_star tStar zF xStar)
    (hmin : ∀ t' zF' x', closestFeasibleLPFeasible P S vStar ε zO_star t' zF' x' → tStar ≤ t') :
    ∃ (muStar : PiLp 1 (fun _ : Fin n_z ↦ ℝ)) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
      (etaF : Fin n_e → ℝ) (lamV : ℝ),
      IsClosestFeasibleDualFeasible 1 muStar lamA lamV ∧
      P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0 ∧
      etaS + WithLp.ofLp muStar = 0 ∧
      closestFeasibleDualObjEReal P S vStar ε zO_star (WithLp.ofLp muStar) lamA etaS etaF lamV =
        (tStar : EReal) := by
  let wStar : ClosestVarIdx n_z n_x → ℝ := packClosestVar tStar zF xStar
  have hwOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (closestPrimalMatrix P S)
      (closestPrimalRhs P vStar ε zO_star) (closestPrimalCost n_z n_x) wStar := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff]
    refine ⟨(closestPrimalFeasible_iff P S vStar ε zO_star wStar).mpr hfeas, fun w' hw' ↦ ?_⟩
    have hle := hmin (w' (.inl ())) (fun j ↦ w' (.inr (.inl j))) (fun j ↦ w' (.inr (.inr j)))
      ((closestPrimalFeasible_iff P S vStar ε zO_star w').mp hw')
    simpa [dotProduct, Fintype.sum_sum_type, closestPrimalCost, wStar, packClosestVar] using hle
  obtain ⟨y, hyDual, hyEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      hwOpt
  let muPos : Fin n_z → ℝ := fun j ↦ y (.inl (.inl j))
  let muNeg : Fin n_z → ℝ := fun j ↦ y (.inl (.inr j))
  let muVec : Fin n_z → ℝ := muPos - muNeg
  let lamA : Fin n_i → ℝ := fun i ↦ y (.inr (.inl (.inl i)))
  let lamV : ℝ := y (.inr (.inl (.inr ())))
  let etaSPos : Fin n_z → ℝ := fun j ↦ y (.inr (.inr (.inl (.inl j))))
  let etaSNeg : Fin n_z → ℝ := fun j ↦ y (.inr (.inr (.inl (.inr j))))
  let etaS : Fin n_z → ℝ := etaSPos - etaSNeg
  let etaFPos : Fin n_e → ℝ := fun i ↦ y (.inr (.inr (.inr (.inl i))))
  let etaFNeg : Fin n_e → ℝ := fun i ↦ y (.inr (.inr (.inr (.inr i))))
  let etaF : Fin n_e → ℝ := etaFPos - etaFNeg
  have htr := hyDual.transpose_mulVec_eq
  have htr_t : ∑ j : Fin n_z, (muPos j + muNeg j) = 1 := by
    have h0 := congrFun htr (.inl ())
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      closestPrimalMatrix, closestPrimalCost, Matrix.of_apply, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero] at h0
    dsimp [muPos, muNeg]
    rw [Finset.sum_add_distrib]
    exact h0
  have hnorm_mu : ‖WithLp.toLp 1 muVec‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L1]
    calc
      ∑ j : Fin n_z, ‖muVec j‖ = ∑ j : Fin n_z, |muPos j - muNeg j| := by
            simp [muVec, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n_z, (muPos j + muNeg j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hp := hyDual.nonneg (.inl (.inl j))
            have hn := hyDual.nonneg (.inl (.inr j))
            rw [abs_le]
            constructor <;> linarith
      _ = 1 := htr_t
  have hstatZ : etaS + muVec = 0 := by
    ext k
    have hk := congrFun htr (.inr (.inl k))
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      closestPrimalMatrix, closestPrimalCost, Matrix.of_apply, ite_mul, one_mul, neg_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
      add_zero, zero_add] at hk
    simp only [Pi.add_apply, Pi.zero_apply, etaS, muVec, Pi.sub_apply, muPos, muNeg,
      etaSPos, etaSNeg]
    linarith
  have hstatX : P.ineqMatᵀ *ᵥ lamA + Sᵀ *ᵥ etaS + P.eqMatᵀ *ᵥ etaF + lamV • P.cost = 0 := by
    ext k
    have hk := congrFun htr (.inr (.inr k))
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, closestPrimalMatrix, closestPrimalCost,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul,
      Finset.sum_neg_distrib] at hk
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.mulVec, Matrix.transpose_apply,
      dotProduct, smul_eq_mul, etaS, etaF, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      lamA, lamV, etaSPos, etaSNeg, etaFPos, etaFNeg]
    simp only [mul_comm _ (y _)] at hk ⊢
    linarith
  have hobj :
      muVec ⬝ᵥ zO_star - (lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) =
        tStar := by
    have hcost_w : closestPrimalCost n_z n_x ⬝ᵥ wStar = tStar := by
      simp [dotProduct, Fintype.sum_sum_type, closestPrimalCost, wStar, packClosestVar]
    rw [hcost_w] at hyEq
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      closestPrimalRhs, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hyEq
    have hunit : (default : Unit) = () := rfl
    simp only [hunit] at hyEq
    simp_rw [neg_mul, Finset.sum_neg_distrib] at hyEq
    simp only [dotProduct, muVec, etaF, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      muPos, muNeg, lamA, lamV, etaFPos, etaFNeg]
    simp only [mul_comm _ (y _)] at hyEq ⊢
    linarith
  refine ⟨WithLp.toLp 1 muVec, lamA, etaS, etaF, lamV,
    ⟨fun i ↦ hyDual.nonneg (.inr (.inl (.inl i))), hyDual.nonneg (.inr (.inl (.inr ()))), hnorm_mu⟩,
    hstatX, hstatZ, ?_⟩
  rw [closestFeasibleDualObjEReal_eq_coe_of_stationarity P S vStar ε zO_star muVec lamA etaS etaF
    lamV hstatX hstatZ, hobj]

/-- **LP-dual separating cut at $p = \infty$**: in positive dimension `[NeZero n_z]`, if
`Z = P.projectedNearOptimalSet S vStar ε` is nonempty and compact and `zO_star ∉ Z`, then Step 3
produces a closest point `zF ∈ Z` and a dual-norm-bounded normal `mu : PiLp 1 (Fin n_z → ℝ)`
with `‖mu‖ ≤ 1`, `∑ j, mu j * z j ≤ ∑ j, mu j * zF j` for all `z ∈ Z`, and
`∑ j, mu j * (zO_star j - zF j) = dist (WithLp.toLp ∞ zO_star) (WithLp.toLp ∞ zF)`. -/
theorem exists_separating_cut_from_closestFeasibleLP {n_x n_i n_e n_z : ℕ} [NeZero n_z]
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star : Fin n_z → ℝ)
    (hne : (P.projectedNearOptimalSet S vStar ε).Nonempty)
    (hK : IsCompact (P.projectedNearOptimalSet S vStar ε))
    (hnotmem : zO_star ∉ P.projectedNearOptimalSet S vStar ε) :
    ∃ (zF : Fin n_z → ℝ) (mu : PiLp 1 (fun _ : Fin n_z ↦ ℝ)),
      zF ∈ P.projectedNearOptimalSet S vStar ε ∧
      (∀ z ∈ P.projectedNearOptimalSet S vStar ε,
        dist (WithLp.toLp ⊤ zO_star) (WithLp.toLp ⊤ zF) ≤
          dist (WithLp.toLp ⊤ zO_star) (WithLp.toLp ⊤ z)) ∧
      ‖mu‖ ≤ 1 ∧
      (∀ z ∈ P.projectedNearOptimalSet S vStar ε, ∑ j, mu j * z j ≤ ∑ j, mu j * zF j) ∧
      ∑ j, mu j * (zO_star j - zF j) = dist (WithLp.toLp ⊤ zO_star) (WithLp.toLp ⊤ zF) := by
  obtain ⟨tStar, zF, xStar, hfeas, hmin, ht_norm, _, ht_pos⟩ :=
    exists_closestFeasibleLP_optimal P S vStar ε zO_star hne hK
  obtain ⟨muStar, lamA, etaS, etaF, lamV, hdual, hstatX, hstatZ, hobj⟩ :=
    exists_closestFeasibleDual_optimal_linfty P S vStar ε zO_star hfeas hmin
  have hzF_mem : zF ∈ P.projectedNearOptimalSet S vStar ε :=
    (LinearProgram.mem_projectedNearOptimalSet_iff P).mpr ⟨xStar, hfeas.2.1, hfeas.2.2⟩
  have hdist_eq : dist (WithLp.toLp ⊤ zO_star) (WithLp.toLp ⊤ zF) = tStar := by
    rw [dist_eq_norm, ← WithLp.toLp_sub, piLp_norm_toLp_top, ← ht_norm]
  rw [closestFeasibleDualObjEReal_eq_coe_of_stationarity P S vStar ε zO_star
    (WithLp.ofLp muStar) lamA etaS etaF lamV hstatX hstatZ, EReal.coe_eq_coe_iff] at hobj
  have hdot_attain : ∑ j : Fin n_z, muStar j * (zO_star j - zF j) = tStar := by
    have hupper : ∑ j : Fin n_z, muStar j * (zO_star j - zF j) ≤ tStar := by
      have hnorm_top : ‖WithLp.toLp ⊤ (zO_star - zF)‖ = tStar :=
        (piLp_norm_toLp_top (zO_star - zF)).trans ht_norm.symm
      calc
        ∑ j : Fin n_z, muStar j * (zO_star j - zF j)
            ≤ |∑ j : Fin n_z, muStar j * (zO_star j - zF j)| := le_abs_self _
        _ ≤ ‖muStar‖ * ‖WithLp.toLp ⊤ (zO_star - zF)‖ :=
              abs_sum_mul_le_piLp_norm_mul muStar (WithLp.toLp ⊤ (zO_star - zF))
        _ ≤ 1 * tStar := by
              rw [hnorm_top]
              exact mul_le_mul_of_nonneg_right hdual.2.2 (ht_pos hnotmem).le
        _ = tStar := one_mul tStar
    have hlower : tStar ≤ ∑ j : Fin n_z, muStar j * (zO_star j - zF j) := by
      obtain ⟨⟨hineq, heq⟩, hcost⟩ := (LinearProgram.mem_nearOptimalSet_iff P).mp hfeas.2.2
      have hlag :
          closestFeasibleLagrangianTerm P S vStar ε (WithLp.ofLp muStar) lamA etaS etaF lamV
            xStar zF + WithLp.ofLp muStar ⬝ᵥ zF ≤ 0 := by
        rw [closestFeasibleLagrangianTerm_def]
        have hA : lamA ⬝ᵥ (P.ineqMat *ᵥ xStar - P.ineqRhs) ≤ 0 := by
          rw [dotProduct]
          exact Finset.sum_nonpos fun i _ ↦
            mul_nonpos_of_nonneg_of_nonpos (hdual.1 i) (sub_nonpos.mpr (hineq i))
        have hS : etaS ⬝ᵥ (S *ᵥ xStar - zF) = 0 := by rw [hfeas.2.1, sub_self, dotProduct_zero]
        have hF : etaF ⬝ᵥ (P.eqMat *ᵥ xStar - P.eqRhs) = 0 := by rw [heq, sub_self, dotProduct_zero]
        have hv : lamV * (P.cost ⬝ᵥ xStar - vStar * (1 + ε)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hdual.2.1 (sub_nonpos.mpr hcost)
        linarith
      have hlag_eq :
          closestFeasibleLagrangianTerm P S vStar ε (WithLp.ofLp muStar) lamA etaS etaF lamV
            xStar zF = -(lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) := by
        rw [closestFeasibleLagrangianTerm_expand, hstatX, hstatZ, zero_dotProduct, zero_dotProduct]
        ring
      change tStar ≤ WithLp.ofLp muStar ⬝ᵥ (zO_star - zF)
      rw [dotProduct_sub]
      linarith
    exact le_antisymm hupper hlower
  have hzF_rhs :
      WithLp.ofLp muStar ⬝ᵥ zF =
        lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε)) := by
    have hsub : WithLp.ofLp muStar ⬝ᵥ zO_star - WithLp.ofLp muStar ⬝ᵥ zF = tStar := by
      rw [← dotProduct_sub]
      exact hdot_attain
    linarith
  refine ⟨zF, muStar, hzF_mem, fun z hz ↦ ?_, hdual.2.2, fun z hz ↦ ?_,
    hdot_attain.trans hdist_eq.symm⟩
  · rw [dist_eq_norm, ← WithLp.toLp_sub, piLp_norm_toLp_top,
      dist_eq_norm, ← WithLp.toLp_sub, piLp_norm_toLp_top, ← ht_norm]
    exact hmin ‖zO_star - z‖ z
      (Classical.choose ((LinearProgram.mem_projectedNearOptimalSet_iff P).mp hz))
      (closestFeasibleLPFeasible_iff_norm.mpr ⟨le_rfl,
        (Classical.choose_spec ((LinearProgram.mem_projectedNearOptimalSet_iff P).mp hz)).1,
        (Classical.choose_spec ((LinearProgram.mem_projectedNearOptimalSet_iff P).mp hz)).2⟩)
  · obtain ⟨x, hSx, hx⟩ := (LinearProgram.mem_projectedNearOptimalSet_iff P).mp hz
    obtain ⟨⟨hineq, heq⟩, hcost⟩ := (LinearProgram.mem_nearOptimalSet_iff P).mp hx
    have hlag :
        closestFeasibleLagrangianTerm P S vStar ε (WithLp.ofLp muStar) lamA etaS etaF lamV
          x z + WithLp.ofLp muStar ⬝ᵥ z ≤ 0 := by
      rw [closestFeasibleLagrangianTerm_def]
      have hA : lamA ⬝ᵥ (P.ineqMat *ᵥ x - P.ineqRhs) ≤ 0 := by
        rw [dotProduct]
        exact Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hdual.1 i) (sub_nonpos.mpr (hineq i))
      have hS : etaS ⬝ᵥ (S *ᵥ x - z) = 0 := by rw [hSx, sub_self, dotProduct_zero]
      have hF : etaF ⬝ᵥ (P.eqMat *ᵥ x - P.eqRhs) = 0 := by rw [heq, sub_self, dotProduct_zero]
      have hv : lamV * (P.cost ⬝ᵥ x - vStar * (1 + ε)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdual.2.1 (sub_nonpos.mpr hcost)
      linarith
    have hlag_eq :
        closestFeasibleLagrangianTerm P S vStar ε (WithLp.ofLp muStar) lamA etaS etaF lamV
          x z = -(lamA ⬝ᵥ P.ineqRhs + etaF ⬝ᵥ P.eqRhs + lamV * (vStar * (1 + ε))) := by
      rw [closestFeasibleLagrangianTerm_expand, hstatX, hstatZ, zero_dotProduct, zero_dotProduct]
      ring
    change WithLp.ofLp muStar ⬝ᵥ z ≤ WithLp.ofLp muStar ⬝ᵥ zF
    linarith

/-- **General `PiLp p` separation via Hahn–Banach (`1 ≤ p ≤ ∞`)**: for any nonempty closed
convex set `Z ⊆ PiLp p (Fin n_z → ℝ)`, any point `zO ∉ Z`, and any closest point `zF ∈ Z` to `zO`,
there exists a dual-norm-bounded normal `mu : PiLp q (Fin n_z → ℝ)` (`ENNReal.HolderConjugate p q`)
with `‖mu‖ ≤ 1`, `∑ j, mu j * z j ≤ ∑ j, mu j * zF j` for all `z ∈ Z`, and
`∑ j, mu j * (zO j - zF j) = dist zO zF`. -/
theorem exists_separating_cut_piLp {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} (_hZ_ne : Z.Nonempty) (hZ_conv : Convex ℝ Z)
    {zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)} (hzO : zO ∉ Z) (hzF : zF ∈ Z)
    (hclosest : ∀ z ∈ Z, dist zO zF ≤ dist zO z) :
    ∃ mu : PiLp q (fun _ : Fin n_z ↦ ℝ),
      ‖mu‖ ≤ 1 ∧
      (∀ z ∈ Z, ∑ j, mu j * z j ≤ ∑ j, mu j * zF j) ∧
      ∑ j, mu j * (zO j - zF j) = dist zO zF := by
  let r : ℝ := dist zO zF
  have hr_pos : 0 < r := dist_pos.mpr fun h ↦ hzO (h ▸ hzF)
  have hdisj : Disjoint (Metric.ball zO r) Z := by
    rw [Set.disjoint_left]
    intro y hy hyZ
    have h1 : dist y zO < r := Metric.mem_ball.mp hy
    rw [dist_comm] at h1
    exact not_lt_of_ge (hclosest y hyZ) h1
  obtain ⟨f, u, hf_ball, hf_Z⟩ :=
    geometric_hahn_banach_open (convex_ball zO r) Metric.isOpen_ball hZ_conv hdisj
  let g : StrongDual ℝ (PiLp p (fun _ : Fin n_z ↦ ℝ)) := -f
  have hg_Z : ∀ z ∈ Z, g z ≤ -u := fun z hz ↦ neg_le_neg (hf_Z z hz)
  have hg_ball : ∀ y ∈ Metric.ball zO r, -u < g y := fun y hy ↦ neg_lt_neg (hf_ball y hy)
  have hnonneg_bound : 0 ≤ (g zO + u) / r :=
    div_nonneg (by linarith [hg_ball zO (Metric.mem_ball_self hr_pos)]) hr_pos.le
  have hball_lb : r * ‖g‖ ≤ g zO + u := by
    have hnorm_le : ‖g‖ ≤ (g zO + u) / r := by
      refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      let c : ℝ := (g zO + u) / r
      have hc : 0 ≤ c := hnonneg_bound
      let δ : ℝ := ε' / (c + 1)
      have hδ_pos : 0 < δ := by positivity
      have h1δ_pos : 0 < 1 + δ := by linarith
      have hbound_nonneg : 0 ≤ (1 + δ) * c := by positivity
      have hstep : ‖g‖ ≤ (1 + δ) * c := by
        refine ContinuousLinearMap.opNorm_le_bound g hbound_nonneg fun w ↦ ?_
        by_cases hw : w = 0
        · simp [hw]
        · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
          let s : ℝ := r / ((1 + δ) * ‖w‖)
          have hs_pos : 0 < s := by positivity
          have hs_mul : s * ‖w‖ = r / (1 + δ) := by
            dsimp [s]
            field_simp [hw_pos.ne', h1δ_pos.ne']
          have hs_lt_r : s * ‖w‖ < r := by
            rw [hs_mul, div_lt_iff₀ h1δ_pos]
            nlinarith
          have hy_mem : zO + s • w ∈ Metric.ball zO r := by
            rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
            exact hs_lt_r
          have hgy := hg_ball (zO + s • w) hy_mem
          rw [map_add, map_smul, smul_eq_mul] at hgy
          have hneg_w : zO + (-s) • w ∈ Metric.ball zO r := by
            rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_neg,
              Real.norm_of_nonneg hs_pos.le]
            exact hs_lt_r
          have hgy' := hg_ball (zO + (-s) • w) hneg_w
          rw [map_add, map_smul, smul_eq_mul, neg_mul] at hgy'
          have habs_gw : s * |g w| < g zO + u := by
            rcases le_or_gt 0 (g w) with hgw | hgw
            · rw [abs_of_nonneg hgw]
              linarith
            · rw [abs_of_neg hgw]
              linarith
          rw [Real.norm_eq_abs]
          have hmul_eq : |g w| * r = (1 + δ) * ‖w‖ * (s * |g w|) := by
            dsimp [s]
            field_simp [hw_pos.ne', h1δ_pos.ne']
          have h1 : |g w| * r ≤ (1 + δ) * (g zO + u) * ‖w‖ := by
            have h2 : (1 + δ) * ‖w‖ * (s * |g w|) ≤ (1 + δ) * ‖w‖ * (g zO + u) :=
              (mul_lt_mul_of_pos_left habs_gw (by positivity)).le
            calc
              |g w| * r = (1 + δ) * ‖w‖ * (s * |g w|) := hmul_eq
              _ ≤ (1 + δ) * ‖w‖ * (g zO + u) := h2
              _ = (1 + δ) * (g zO + u) * ‖w‖ := by ring
          calc
            |g w| = (|g w| * r) / r := (mul_div_cancel_right₀ _ hr_pos.ne').symm
            _ ≤ ((1 + δ) * (g zO + u) * ‖w‖) / r := div_le_div_of_nonneg_right h1 hr_pos.le
            _ = (1 + δ) * c * ‖w‖ := by
                  dsimp [c]
                  ring
      have hδc : δ * c ≤ ε' := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      calc
        ‖g‖ ≤ (1 + δ) * c := hstep
        _ = c + δ * c := by ring
        _ ≤ (g zO + u) / r + ε' := by
              dsimp [c]
              linarith
    linarith [(le_div_iff₀ hr_pos).mp hnorm_le]
  have hupper_zF : g zO - g zF ≤ r * ‖g‖ := by
    calc
      g zO - g zF = g (zO - zF) := (map_sub g zO zF).symm
      _ ≤ ‖g (zO - zF)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖zO - zF‖ := g.le_opNorm (zO - zF)
      _ = r * ‖g‖ := by
            rw [← dist_eq_norm, mul_comm]
  have hzF_u : g zF ≤ -u := hg_Z zF hzF
  have hg_diff : g zO - g zF = r * ‖g‖ := by linarith
  have hg_zF_eq : g zF = -u := by linarith
  have hg_norm_pos : 0 < ‖g‖ := by
    by_contra hnot
    have h0 : ‖g‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg _)
    rw [h0, mul_zero] at hg_diff
    have hgzO : g zO = -u := by linarith
    have hball_zO := hg_ball zO (Metric.mem_ball_self hr_pos)
    linarith
  let mu : PiLp q (fun _ : Fin n_z ↦ ℝ) :=
    WithLp.toLp q fun j ↦ g (PiLp.single p j 1) / ‖g‖
  have hg_expand : ∀ v : PiLp p (fun _ : Fin n_z ↦ ℝ),
      g v / ‖g‖ = ∑ j : Fin n_z, mu j * v j := by
    intro v
    have hv : v = ∑ j : Fin n_z, v j • PiLp.single p j 1 := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp_rw [map_smul, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [mu]
    ring
  have hmu_norm : ‖mu‖ ≤ 1 := by
    rcases eq_or_ne q ⊤ with rfl | hqTop
    · dsimp [mu]
      rw [piLp_norm_toLp_top, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hg_norm_pos, div_le_one hg_norm_pos]
      let ej : PiLp p (fun _ : Fin n_z ↦ ℝ) := PiLp.single p j (1 : ℝ)
      have h1 : ‖g ej‖ ≤ ‖g‖ * ‖ej‖ := g.le_opNorm ej
      have h2 : ‖ej‖ ≤ 1 := by
        dsimp [ej]
        rw [PiLp.norm_single, norm_one]
      calc
        |g (PiLp.single p j 1)| = ‖g ej‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖ej‖ := h1
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left h2 hg_norm_pos.le
        _ = ‖g‖ := mul_one _
    · have hp_conj := ‹ENNReal.HolderConjugate p q›
      have hinv : p⁻¹ + q⁻¹ = 1 := by simpa using hp_conj.inv_add_inv_eq_inv
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hinv
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
      rw [PiLp.norm_eq_sum hq_pos]
      rcases eq_or_ne p ⊤ with rfl | hpTop
      · have hq1 : q = 1 := by
          have hinv : (⊤ : ℝ≥0∞)⁻¹ + q⁻¹ = 1 := by simpa using hp_conj.inv_add_inv_eq_inv
          simpa only [ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] using hinv
        subst hq1
        simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
        let sgn : PiLp ⊤ (fun _ : Fin n_z ↦ ℝ) :=
          WithLp.toLp ⊤ fun j ↦ if 0 ≤ mu j then 1 else -1
        have hsgn_norm : ‖sgn‖ ≤ 1 := by
          dsimp [sgn]
          rw [piLp_norm_toLp_top, pi_norm_le_iff_of_nonneg zero_le_one]
          intro j
          split_ifs <;> simp
        have hsum_abs : ∑ j : Fin n_z, |mu j| = ∑ j : Fin n_z, mu j * sgn j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [sgn]
          split_ifs with h0
          · rw [abs_of_nonneg h0, mul_one]
          · rw [abs_of_neg (not_le.mp h0), mul_neg_one]
        rw [hsum_abs, ← hg_expand sgn, div_le_one hg_norm_pos]
        calc
          g sgn ≤ ‖g sgn‖ := le_abs_self _
          _ ≤ ‖g‖ * ‖sgn‖ := g.le_opNorm sgn
          _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hsgn_norm hg_norm_pos.le
          _ = ‖g‖ := mul_one _
      · have hp0 : p ≠ 0 := by
          rintro rfl
          simp at hinv
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
        have htoReal := congrArg ENNReal.toReal hinv
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at htoReal
        let S : ℝ := ∑ j : Fin n_z, |mu j| ^ q.toReal
        have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        rcases hS_nonneg.eq_or_lt with hS0 | hSpos
        · simp only [Real.norm_eq_abs]
          change S ^ (1 / q.toReal) ≤ 1
          rw [← hS0, Real.zero_rpow (by positivity)]
          exact zero_le_one
        · let v : PiLp p (fun _ : Fin n_z ↦ ℝ) :=
            WithLp.toLp p fun j ↦
              (if 0 ≤ mu j then (1 : ℝ) else -1) * (|mu j| ^ (q.toReal / p.toReal)) /
                (S ^ (1 / p.toReal))
          have hv_norm : ‖v‖ ≤ 1 := by
            rw [PiLp.norm_eq_sum hp_pos]
            have h1 := Real.rpow_le_rpow
              (Real.rpow_nonneg
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
              (?_ : (∑ j : Fin n_z, ‖v j‖ ^ p.toReal) ^ (1 / p.toReal) ≤ 1)
              (le_of_lt (by positivity : 0 < (1 : ℝ)))
            · simpa using h1
            · have hterm : ∀ j : Fin n_z, ‖v j‖ ^ p.toReal = |mu j| ^ q.toReal / S := by
                intro j
                dsimp [v]
                rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hSpos _)]
                have hsgn_abs : |(if 0 ≤ mu j then (1 : ℝ) else -1)| = 1 := by
                  split_ifs <;> norm_num
                rw [hsgn_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                  Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _)
                    (Real.rpow_nonneg hSpos.le _),
                  ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hp_pos.ne',
                  ← Real.rpow_mul hSpos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
              simp_rw [hterm, ← Finset.sum_div]
              rw [div_self hSpos.ne', Real.one_rpow]
          have hpair : ∑ j : Fin n_z, mu j * v j = S ^ (1 / q.toReal) := by
            have hterm : ∀ j : Fin n_z, mu j * v j = |mu j| ^ q.toReal / S ^ (1 / p.toReal) := by
              intro j
              dsimp [v]
              have hsgn_mu : mu j * (if 0 ≤ mu j then (1 : ℝ) else -1) = |mu j| := by
                split_ifs with h0
                · rw [mul_one, abs_of_nonneg h0]
                · rw [mul_neg_one, abs_of_neg (not_le.mp h0)]
              calc
                mu j * ((if 0 ≤ mu j then (1 : ℝ) else -1) *
                    |mu j| ^ (q.toReal / p.toReal) / S ^ (1 / p.toReal))
                    = (mu j * (if 0 ≤ mu j then (1 : ℝ) else -1)) *
                        |mu j| ^ (q.toReal / p.toReal) / S ^ (1 / p.toReal) := by ring
                _ = |mu j| * |mu j| ^ (q.toReal / p.toReal) / S ^ (1 / p.toReal) := by
                      rw [hsgn_mu]
                _ = |mu j| ^ (1 + q.toReal / p.toReal) / S ^ (1 / p.toReal) := by
                      rcases eq_or_ne (mu j) 0 with h0 | hne0
                      · simp [h0, Real.zero_rpow (by positivity : (1 + q.toReal / p.toReal) ≠ 0)]
                      · rw [Real.rpow_add (abs_pos.mpr hne0), Real.rpow_one]
                _ = |mu j| ^ q.toReal / S ^ (1 / p.toReal) := by
                      congr 2
                      field_simp [hp_pos.ne', hq_pos.ne'] at htoReal ⊢
                      linarith
            simp_rw [hterm, ← Finset.sum_div]
            change S / S ^ (1 / p.toReal) = S ^ (1 / q.toReal)
            rw [div_eq_iff (Real.rpow_pos_of_pos hSpos _).ne', ← Real.rpow_add hSpos]
            conv_lhs => rw [← Real.rpow_one S]
            congr 1
            have h1p : 1 / p.toReal = p.toReal⁻¹ := one_div _
            have h1q : 1 / q.toReal = q.toReal⁻¹ := one_div _
            linarith
          have hS_le1 : S ^ (1 / q.toReal) ≤ 1 := by
            rw [← hpair, ← hg_expand v, div_le_one hg_norm_pos]
            calc
              g v ≤ ‖g v‖ := le_abs_self _
              _ ≤ ‖g‖ * ‖v‖ := g.le_opNorm v
              _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hv_norm hg_norm_pos.le
              _ = ‖g‖ := mul_one _
          simpa only [Real.norm_eq_abs] using hS_le1
  refine ⟨mu, hmu_norm, fun z hz ↦ ?_, ?_⟩
  · rw [← hg_expand z, ← hg_expand zF, div_le_div_iff_of_pos_right hg_norm_pos]
    exact (hg_Z z hz).trans_eq hg_zF_eq.symm
  · have hsub : ∑ j : Fin n_z, mu j * (zO j - zF j) =
        ∑ j : Fin n_z, mu j * zO j - ∑ j : Fin n_z, mu j * zF j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, ← hg_expand zO, ← hg_expand zF, ← sub_div, hg_diff,
      mul_div_cancel_right₀ _ hg_norm_pos.ne']

end StrongDualityAndSeparation

end Papers.arxiv_2509_26452
