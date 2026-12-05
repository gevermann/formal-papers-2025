module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.InnerDuality

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Group-Level LP Duality and Monolithic Semi-Infinite Reformulation (`arXiv:2510.10953`)

Dual representation of the group-level worst-case cost $\Omega_g(t_g)$ via finite linear
programming strong duality (Theorem 2) and the monolithic semi-infinite reformulation (Eq. 9) of
the MMA-DRO problem for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Group dual ($\Omega_g$, Theorem 2)**: `omegaDualObj`, `IsOmegaDualFeasible`,
  `sum_le_omegaDualObj`, `sum_innerModeCost_le_omegaDualObj`, `groupWorstCaseCost_le_omegaDualObj`,
  `exists_omegaDual_eq_sup_of_nonempty`, `exists_omegaDual_eq_groupWorstCaseCost`,
  `groupWorstCaseCost_eq_sInf_omegaDualObj`, `exists_omegaDual_eq_groupWorstCaseCost_of_binary`.
- **Monolithic SIP (Eq. 9)**: `IsMonolithicSipFeasible`, `monolithicSipObj`,
  `mmaDroObjective_le_monolithicSipObj`, `mmaDroObjective_eq_sInf_monolithicSipObj_of_interior`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{thm:dual of Omega}`, `\label{eq: dual of overall inner max}`,
  `\label{eq:continuous overall min}`, lines 438–501).
- Appendix A.2 (`\label{pf:theorem 2}`, lines 2886–2919).

## Formalization notes

Inherits the interiority condition from `InnerDuality` for the monolithic SIP equivalence.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2510_10953

/-! ### 2. Group-Level Mode Probability Dual ($\Omega_g$, Theorem 2) -/

section GroupModeDual

/-- Dual objective for the group worst-case cost $\Omega_g$ (Theorem 2, Eq. 8a). -/
def omegaDualObj {L : ℕ} (pHat x : Fin L → ℝ) (y ρ μ τ : ℝ) (lam α β : Fin L → ℝ) : ℝ :=
  μ * y + (∑ l, lam l * x l) + (∑ l, (α l - β l) * (pHat l * x l)) +
    ρ * τ * (∑ l, x l * pHat l)

lemma omegaDualObj_def {L : ℕ} (pHat x : Fin L → ℝ) (y ρ μ τ : ℝ) (lam α β : Fin L → ℝ) :
    omegaDualObj pHat x y ρ μ τ lam α β =
      μ * y + (∑ l, lam l * x l) + (∑ l, (α l - β l) * (pHat l * x l)) +
        ρ * τ * (∑ l, x l * pHat l) := rfl

@[simp, grind =] lemma omegaDualObj_apply {L : ℕ} (pHat x : Fin L → ℝ) (y ρ μ τ : ℝ)
    (lam α β : Fin L → ℝ) :
    omegaDualObj pHat x y ρ μ τ lam α β =
      μ * y + (∑ l, lam l * x l) + (∑ l, (α l - β l) * (pHat l * x l)) +
        ρ * τ * (∑ l, x l * pHat l) := rfl

/-- Dual feasibility predicate for Theorem 2 (Eq. 8b–8d) against a vector `v : Fin L → ℝ`
of mode worst-case costs. -/
def IsOmegaDualFeasible {L : ℕ} (v pHat x : Fin L → ℝ) (μ τ : ℝ)
    (lam α β : Fin L → ℝ) : Prop :=
  (∀ l, v l ≤ μ + lam l + (α l - β l) * (∑ k, x k * pHat k)) ∧
    (∀ l, 0 ≤ -α l - β l + τ) ∧
    0 ≤ τ ∧ (∀ l, 0 ≤ lam l) ∧ (∀ l, 0 ≤ α l) ∧ (∀ l, 0 ≤ β l)

lemma isOmegaDualFeasible_def {L : ℕ} (v pHat x : Fin L → ℝ) (μ τ : ℝ)
    (lam α β : Fin L → ℝ) :
    IsOmegaDualFeasible v pHat x μ τ lam α β =
      ((∀ l, v l ≤ μ + lam l + (α l - β l) * (∑ k, x k * pHat k)) ∧
        (∀ l, 0 ≤ -α l - β l + τ) ∧
        0 ≤ τ ∧ (∀ l, 0 ≤ lam l) ∧ (∀ l, 0 ≤ α l) ∧ (∀ l, 0 ≤ β l)) := rfl

@[simp, grind =] lemma isOmegaDualFeasible_iff {L : ℕ} {v pHat x : Fin L → ℝ} {μ τ : ℝ}
    {lam α β : Fin L → ℝ} :
    IsOmegaDualFeasible v pHat x μ τ lam α β ↔
      (∀ l, v l ≤ μ + lam l + (α l - β l) * (∑ k, x k * pHat k)) ∧
        (∀ l, 0 ≤ -α l - β l + τ) ∧
        0 ≤ τ ∧ (∀ l, 0 ≤ lam l) ∧ (∀ l, 0 ≤ α l) ∧ (∀ l, 0 ≤ β l) := .rfl

/-- Pointwise weak duality for any vector `p ∈ modeVariationSet pHat x y ρ` and any
Theorem 2 dual-feasible tuple `(μ, τ, lam, α, β)`. -/
theorem sum_le_omegaDualObj {L : ℕ} {v pHat x : Fin L → ℝ} {y ρ μ τ : ℝ}
    {lam α β p : Fin L → ℝ} (hp : p ∈ modeVariationSet pHat x y ρ)
    (hdual : IsOmegaDualFeasible v pHat x μ τ lam α β) :
    ∑ l, p l * v l ≤ omegaDualObj pHat x y ρ μ τ lam α β := by
  let S : ℝ := ∑ k, x k * pHat k
  obtain ⟨hp0, hpx, hpy, hpv⟩ := hp
  obtain ⟨hv, hτ_ge, hτ0, hlam0, hα0, hβ0⟩ := hdual
  have h1 : ∑ l, p l * v l ≤
      ∑ l, p l * (μ + lam l + (α l - β l) * S) :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hv l) (hp0 l)
  have h2 : ∑ l, p l * (μ + lam l + (α l - β l) * S) =
      μ * y + (∑ l, lam l * p l) + ∑ l, (α l - β l) * (p l * S) := by
    have hsplit : ∀ l : Fin L, p l * (μ + lam l + (α l - β l) * S) =
        μ * p l + lam l * p l + (α l - β l) * (p l * S) := fun l ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hpy]
  have h3 : ∑ l, lam l * p l ≤ ∑ l, lam l * x l :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hpx l) (hlam0 l)
  have h4 : ∀ l : Fin L, (α l - β l) * (p l * S) ≤
      (α l - β l) * (x l * pHat l) + τ * |p l * S - x l * pHat l| := fun l ↦ by
    have habs : α l - β l ≤ τ ∧ -(α l - β l) ≤ τ :=
      ⟨by linarith [hβ0 l, hτ_ge l], by linarith [hα0 l, hτ_ge l]⟩
    have hbd : |α l - β l| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod : (α l - β l) * (p l * S - x l * pHat l) ≤
        τ * |p l * S - x l * pHat l| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
    linarith
  have h5 : ∑ l, (α l - β l) * (p l * S) ≤
      (∑ l, (α l - β l) * (pHat l * x l)) + ρ * τ * S := by
    calc ∑ l, (α l - β l) * (p l * S)
        ≤ ∑ l, ((α l - β l) * (x l * pHat l) + τ * |p l * S - x l * pHat l|) :=
          Finset.sum_le_sum fun l _ ↦ h4 l
      _ = (∑ l, (α l - β l) * (pHat l * x l)) + τ * ∑ l, |p l * S - x l * pHat l| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (∑ l, (α l - β l) * (pHat l * x l)) + τ * (ρ * S) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpv hτ0)
      _ = (∑ l, (α l - β l) * (pHat l * x l)) + ρ * τ * S := by ring
  rw [omegaDualObj_def]
  change ∑ l, p l * v l ≤ μ * y + (∑ l, lam l * x l) +
    (∑ l, (α l - β l) * (pHat l * x l)) + ρ * τ * S
  linarith

/-- Pointwise weak duality for $\Omega_g$ specialized to `innerModeCost`. -/
theorem sum_innerModeCost_le_omegaDualObj {L : ℕ} {Ξ : Set ℝ} {m σ s pHat x : Fin L → ℝ}
    {y ρ b q t μ τ : ℝ} {lam α β p : Fin L → ℝ} (hp : p ∈ modeVariationSet pHat x y ρ)
    (hdual : IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q t)
      pHat x μ τ lam α β) :
    ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t ≤ omegaDualObj pHat x y ρ μ τ lam α β :=
  sum_le_omegaDualObj hp hdual

/-- Group-level weak duality: $\Omega_g(t) \le \mathrm{omegaDualObj}$ whenever $\Delta_g$ is
nonempty. -/
theorem groupWorstCaseCost_le_omegaDualObj {L : ℕ} {Ξ : Set ℝ} {m σ s pHat x : Fin L → ℝ}
    {y ρ b q t μ τ : ℝ} {lam α β : Fin L → ℝ}
    (hne : (modeVariationSet pHat x y ρ).Nonempty)
    (hdual : IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q t)
      pHat x μ τ lam α β) :
    groupWorstCaseCost Ξ m σ s pHat x y ρ b q t ≤ omegaDualObj pHat x y ρ μ τ lam α β := by
  rw [groupWorstCaseCost_def]
  exact csSup_le (hne.image _) fun _ ⟨_, hp, h_eq⟩ ↦
    h_eq ▸ sum_innerModeCost_le_omegaDualObj hp hdual

private abbrev OmegaDualIdx (L : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Fin L ⊕ Fin L ⊕ Fin L ⊕ Unit

private abbrev OmegaRowIdx (L : ℕ) : Type := Fin L ⊕ Fin L

private noncomputable def omegaLpMatrix {L : ℕ} (pHat x : Fin L → ℝ) :
    Matrix (OmegaRowIdx L) (OmegaDualIdx L) ℝ :=
  let S : ℝ := ∑ k, x k * pHat k
  Matrix.of fun r j ↦ match r, j with
    | .inl _, .inl () => 1
    | .inl _, .inr (.inl ()) => -1
    | .inl l, .inr (.inr (.inl l')) => if l' = l then 1 else 0
    | .inl l, .inr (.inr (.inr (.inl l'))) => if l' = l then S else 0
    | .inl l, .inr (.inr (.inr (.inr (.inl l')))) => if l' = l then -S else 0
    | .inl _, .inr (.inr (.inr (.inr (.inr ())))) => 0
    | .inr _, .inl () => 0
    | .inr _, .inr (.inl ()) => 0
    | .inr _, .inr (.inr (.inl _)) => 0
    | .inr l, .inr (.inr (.inr (.inl l'))) => if l' = l then -1 else 0
    | .inr l, .inr (.inr (.inr (.inr (.inl l')))) => if l' = l then -1 else 0
    | .inr _, .inr (.inr (.inr (.inr (.inr ())))) => 1

private def omegaLpRhs {L : ℕ} (v : Fin L → ℝ) : OmegaRowIdx L → ℝ :=
  Sum.elim v 0

private def omegaLpCost {L : ℕ} (pHat x : Fin L → ℝ) (y ρ : ℝ) : OmegaDualIdx L → ℝ
  | .inl () => y
  | .inr (.inl ()) => -y
  | .inr (.inr (.inl l)) => x l
  | .inr (.inr (.inr (.inl l))) => x l * pHat l
  | .inr (.inr (.inr (.inr (.inl l)))) => -(x l * pHat l)
  | .inr (.inr (.inr (.inr (.inr ())))) => ρ * ∑ k, x k * pHat k

private lemma omegaLpPrimal_iff {L : ℕ} (v pHat x : Fin L → ℝ) (w : OmegaDualIdx L → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (omegaLpMatrix pHat x) (omegaLpRhs v) w ↔
      0 ≤ w (.inl ()) ∧ 0 ≤ w (.inr (.inl ())) ∧
        IsOmegaDualFeasible v pHat x (w (.inl ()) - w (.inr (.inl ())))
          (w (.inr (.inr (.inr (.inr (.inr ()))))))
          (fun l ↦ w (.inr (.inr (.inl l))))
          (fun l ↦ w (.inr (.inr (.inr (.inl l)))))
          (fun l ↦ w (.inr (.inr (.inr (.inr (.inl l)))))) := by
  classical
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isOmegaDualFeasible_iff]
  have hrow1 : ∀ l : Fin L, (omegaLpMatrix pHat x *ᵥ w) (.inl l) =
      (w (.inl ()) - w (.inr (.inl ()))) + w (.inr (.inr (.inl l))) +
        (w (.inr (.inr (.inr (.inl l)))) - w (.inr (.inr (.inr (.inr (.inl l)))))) *
          (∑ k, x k * pHat k) := fun l ↦ by
    simp only [omegaLpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, one_mul, neg_mul, zero_mul, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    ring
  have hrow2 : ∀ l : Fin L, (omegaLpMatrix pHat x *ᵥ w) (.inr l) =
      -w (.inr (.inr (.inr (.inl l)))) - w (.inr (.inr (.inr (.inr (.inl l))))) +
        w (.inr (.inr (.inr (.inr (.inr ()))))) := fun l ↦ by
    simp only [omegaLpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, one_mul, neg_mul, zero_mul, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
    ring
  constructor
  · rintro ⟨hAx, hw0⟩
    refine ⟨hw0 (.inl ()), hw0 (.inr (.inl ())), fun l ↦ ?_, fun l ↦ ?_,
      hw0 (.inr (.inr (.inr (.inr (.inr ()))))), fun l ↦ hw0 (.inr (.inr (.inl l))),
      fun l ↦ hw0 (.inr (.inr (.inr (.inl l)))),
      fun l ↦ hw0 (.inr (.inr (.inr (.inr (.inl l)))))⟩
    · simpa [omegaLpRhs, hrow1] using hAx (.inl l)
    · simpa [omegaLpRhs, hrow2] using hAx (.inr l)
  · rintro ⟨h0, h1, hv, hτ_ge, hτ0, hlam0, hα0, hβ0⟩
    refine ⟨?_, ?_⟩
    · rintro (l | l)
      · simpa [omegaLpRhs, hrow1] using hv l
      · simpa [omegaLpRhs, hrow2] using hτ_ge l
    · rintro (_ | _ | l | l | l | _)
      · exact h0
      · exact h1
      · exact hlam0 l
      · exact hα0 l
      · exact hβ0 l
      · exact hτ0

private lemma omegaLpCost_dotProduct {L : ℕ} (pHat x : Fin L → ℝ) (y ρ : ℝ)
    (w : OmegaDualIdx L → ℝ) :
    omegaLpCost pHat x y ρ ⬝ᵥ w =
      omegaDualObj pHat x y ρ (w (.inl ()) - w (.inr (.inl ())))
        (w (.inr (.inr (.inr (.inr (.inr ()))))))
        (fun l ↦ w (.inr (.inr (.inl l))))
        (fun l ↦ w (.inr (.inr (.inr (.inl l)))))
        (fun l ↦ w (.inr (.inr (.inr (.inr (.inl l)))))) := by
  simp only [dotProduct, omegaLpCost, omegaDualObj_def, Fintype.sum_sum_type,
    Fintype.sum_unique]
  have hdiff : ∑ l : Fin L, (w (.inr (.inr (.inr (.inl l)))) -
        w (.inr (.inr (.inr (.inr (.inl l)))))) * (pHat l * x l) =
      (∑ l : Fin L, x l * pHat l * w (.inr (.inr (.inr (.inl l))))) +
        ∑ l : Fin L, -(x l * pHat l) * w (.inr (.inr (.inr (.inr (.inl l))))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hlam : ∑ l : Fin L, w (.inr (.inr (.inl l))) * x l =
      ∑ l : Fin L, x l * w (.inr (.inr (.inl l))) :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hdiff, hlam]
  ring

private lemma omegaLpDual_to_modeVariationSet {L : ℕ} {pHat x : Fin L → ℝ} {y ρ : ℝ}
    {z : OmegaRowIdx L → ℝ}
    (hz : LinearProgramming.IsIneqDualFeasible (omegaLpMatrix pHat x) (omegaLpCost pHat x y ρ) z) :
    (fun l ↦ z (.inl l)) ∈ modeVariationSet pHat x y ρ := by
  classical
  let S : ℝ := ∑ k, x k * pHat k
  obtain ⟨hAt, hz0⟩ := hz
  have hp0 : ∀ l, 0 ≤ z (.inl l) := fun l ↦ hz0 (.inl l)
  have hd0 : ∀ l, 0 ≤ z (.inr l) := fun l ↦ hz0 (.inr l)
  have hcol1 : ((omegaLpMatrix pHat x)ᵀ *ᵥ z) (.inl ()) = ∑ l, z (.inl l) := by
    simp [omegaLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcol2 : ((omegaLpMatrix pHat x)ᵀ *ᵥ z) (.inr (.inl ())) = -∑ l, z (.inl l) := by
    simp [omegaLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcol_lam : ∀ l : Fin L,
      ((omegaLpMatrix pHat x)ᵀ *ᵥ z) (.inr (.inr (.inl l))) = z (.inl l) := fun l ↦ by
    simp [omegaLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcol_α : ∀ l : Fin L, ((omegaLpMatrix pHat x)ᵀ *ᵥ z) (.inr (.inr (.inr (.inl l)))) =
      S * z (.inl l) - z (.inr l) := fun l ↦ by
    simp [S, omegaLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  have hcol_β : ∀ l : Fin L,
      ((omegaLpMatrix pHat x)ᵀ *ᵥ z) (.inr (.inr (.inr (.inr (.inl l))))) =
        -S * z (.inl l) - z (.inr l) := fun l ↦ by
    simp [S, omegaLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  have hcol_τ : ((omegaLpMatrix pHat x)ᵀ *ᵥ z) (.inr (.inr (.inr (.inr (.inr ()))))) =
      ∑ l, z (.inr l) := by
    simp [omegaLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hsum_y : ∑ l, z (.inl l) = y := by
    have hle1 := hAt (.inl ()); rw [hcol1, omegaLpCost] at hle1
    have hle2 := hAt (.inr (.inl ())); rw [hcol2, omegaLpCost] at hle2
    linarith
  have hpx : ∀ l, z (.inl l) ≤ x l := fun l ↦ by
    have h := hAt (.inr (.inr (.inl l)))
    rwa [hcol_lam, omegaLpCost] at h
  have habs : ∀ l, |z (.inl l) * S - x l * pHat l| ≤ z (.inr l) := fun l ↦ by
    have hα := hAt (.inr (.inr (.inr (.inl l))))
    rw [hcol_α, omegaLpCost] at hα
    have hβ := hAt (.inr (.inr (.inr (.inr (.inl l)))))
    rw [hcol_β, omegaLpCost] at hβ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_d : ∑ l, z (.inr l) ≤ ρ * S := by
    have h := hAt (.inr (.inr (.inr (.inr (.inr ())))))
    rwa [hcol_τ, omegaLpCost] at h
  exact ⟨hp0, hpx, hsum_y, (Finset.sum_le_sum fun l _ ↦ habs l).trans hsum_d⟩

private lemma modeVariationSet_to_omegaLpDual {L : ℕ} {pHat x : Fin L → ℝ} {y ρ : ℝ}
    {p : Fin L → ℝ} (hp : p ∈ modeVariationSet pHat x y ρ) :
    LinearProgramming.IsIneqDualFeasible (omegaLpMatrix pHat x) (omegaLpCost pHat x y ρ)
      (Sum.elim p (fun l ↦ |p l * (∑ k, x k * pHat k) - x l * pHat l|)) := by
  classical
  let S : ℝ := ∑ k, x k * pHat k
  obtain ⟨hp0, hpx, hpy, hpv⟩ := hp
  refine ⟨?_, ?_⟩
  · rintro (_ | _ | l | l | l | _)
    · simpa [omegaLpMatrix, omegaLpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hpy.le
    · simpa [omegaLpMatrix, omegaLpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        (neg_le_neg hpy.ge)
    · simpa [omegaLpMatrix, omegaLpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hpx l
    · simp only [omegaLpMatrix, omegaLpCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
        neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have := le_abs_self (p l * S - x l * pHat l)
      linarith
    · simp only [omegaLpMatrix, omegaLpCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
        neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have := neg_le_abs (p l * S - x l * pHat l)
      linarith
    · simpa [S, omegaLpMatrix, omegaLpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hpv
  · rintro (l | l)
    · exact hp0 l
    · exact abs_nonneg _

/-- **Theorem 2 (General Linear Programming Strong Duality for $\Omega_g$)**: for any vector
`v : Fin L → ℝ`, whenever `modeVariationSet pHat x y ρ` is nonempty, there exists an
`IsOmegaDualFeasible` dual tuple `(μ, τ, lam, α, β)` whose `omegaDualObj` equals the primal
supremum `sSup ((fun p ↦ ∑ l, p l * v l) '' modeVariationSet pHat x y ρ)`. -/
theorem exists_omegaDual_eq_sup_of_nonempty {L : ℕ} (v pHat x : Fin L → ℝ) (y ρ : ℝ)
    (hne : (modeVariationSet pHat x y ρ).Nonempty) :
    ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
      IsOmegaDualFeasible v pHat x μ τ lam α β ∧
        omegaDualObj pHat x y ρ μ τ lam α β =
          sSup ((fun p : Fin L → ℝ ↦ ∑ l, p l * v l) '' modeVariationSet pHat x y ρ) := by
  let M : ℝ := ∑ l : Fin L, |v l|
  let w₀ : OmegaDualIdx L → ℝ := fun j ↦ match j with
    | .inl () => M
    | _ => 0
  have hP : ∃ w, LinearProgramming.IsIneqPrimalFeasible
      (omegaLpMatrix pHat x) (omegaLpRhs v) w := by
    refine ⟨w₀, (omegaLpPrimal_iff v pHat x w₀).mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      le_rfl, fun l ↦ ?_, fun l ↦ by simp [w₀], le_rfl, fun l ↦ le_rfl, fun l ↦ le_rfl,
      fun l ↦ le_rfl⟩⟩
    have hvM : v l ≤ M := (le_abs_self (v l)).trans
      (Finset.single_le_sum (f := fun k ↦ |v k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l))
    simpa [w₀] using hvM
  obtain ⟨p₀, hp₀⟩ := hne
  have hD : ∃ z, LinearProgramming.IsIneqDualFeasible
      (omegaLpMatrix pHat x) (omegaLpCost pHat x y ρ) z :=
    ⟨_, modeVariationSet_to_omegaLpDual hp₀⟩
  obtain ⟨w, z, _, hz, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hw_feas := (omegaLpPrimal_iff v pHat x w).mp (by
    exact And.left (by rwa [← LinearProgramming.isIneqPrimalOptimal_iff] :
      LinearProgramming.IsIneqPrimalFeasible (omegaLpMatrix pHat x) (omegaLpRhs v) w ∧ _))
  let μ : ℝ := w (.inl ()) - w (.inr (.inl ()))
  let τ : ℝ := w (.inr (.inr (.inr (.inr (.inr ())))))
  let lam : Fin L → ℝ := fun l ↦ w (.inr (.inr (.inl l)))
  let α : Fin L → ℝ := fun l ↦ w (.inr (.inr (.inr (.inl l))))
  let β : Fin L → ℝ := fun l ↦ w (.inr (.inr (.inr (.inr (.inl l)))))
  have hdual : IsOmegaDualFeasible v pHat x μ τ lam α β := hw_feas.2.2
  have hp_mem : (fun l ↦ z (.inl l)) ∈ modeVariationSet pHat x y ρ :=
    omegaLpDual_to_modeVariationSet hz.isIneqDualFeasible
  have hdot_w : omegaLpCost pHat x y ρ ⬝ᵥ w = omegaDualObj pHat x y ρ μ τ lam α β :=
    omegaLpCost_dotProduct pHat x y ρ w
  have hdot_z : omegaLpRhs v ⬝ᵥ z = ∑ l, z (.inl l) * v l := by
    simp only [omegaLpRhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hobj_eq : omegaDualObj pHat x y ρ μ τ lam α β = ∑ l, z (.inl l) * v l := by
    rw [← hdot_w, hEq, hdot_z]
  have hle_sup : ∑ l, z (.inl l) * v l ≤
      sSup ((fun p : Fin L → ℝ ↦ ∑ l, p l * v l) '' modeVariationSet pHat x y ρ) := by
    refine le_csSup ?_ (Set.mem_image_of_mem _ hp_mem)
    exact ⟨omegaDualObj pHat x y ρ μ τ lam α β, fun _ ⟨p', hp', h_eq⟩ ↦
      h_eq ▸ sum_le_omegaDualObj hp' hdual⟩
  have hsup_le : sSup ((fun p : Fin L → ℝ ↦ ∑ l, p l * v l) '' modeVariationSet pHat x y ρ) ≤
      omegaDualObj pHat x y ρ μ τ lam α β :=
    csSup_le (Set.Nonempty.image _ ⟨p₀, hp₀⟩) fun _ ⟨p', hp', h_eq⟩ ↦
      h_eq ▸ sum_le_omegaDualObj hp' hdual
  exact ⟨μ, τ, lam, α, β, hdual, le_antisymm (hobj_eq.symm ▸ hle_sup) hsup_le⟩

/-- **Theorem 2 (Strong Duality for $\Omega_g(t_g)$)**: whenever `modeVariationSet pHat x y ρ` is
nonempty, there exist dual variables `(μ, τ, lam, α, β)` feasible for Eq. (8) whose dual objective
attains `groupWorstCaseCost Ξ m σ s pHat x y ρ b q t`. -/
theorem exists_omegaDual_eq_groupWorstCaseCost {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat x : Fin L → ℝ) (y ρ b q t : ℝ)
    (hne : (modeVariationSet pHat x y ρ).Nonempty) :
    ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
      IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q t) pHat x μ τ lam α β ∧
        omegaDualObj pHat x y ρ μ τ lam α β =
          groupWorstCaseCost Ξ m σ s pHat x y ρ b q t := by
  rw [groupWorstCaseCost_def]
  exact exists_omegaDual_eq_sup_of_nonempty
    (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q t) pHat x y ρ hne

/-- Infimal dual characterization of `groupWorstCaseCost`: $\Omega_g(t_g)$ equals the infimum of
`omegaDualObj` over all Theorem 2 dual-feasible tuples `(μ, τ, lam, α, β)`. -/
theorem groupWorstCaseCost_eq_sInf_omegaDualObj {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat x : Fin L → ℝ) (y ρ b q t : ℝ)
    (hne : (modeVariationSet pHat x y ρ).Nonempty) :
    groupWorstCaseCost Ξ m σ s pHat x y ρ b q t =
      sInf {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q t)
          pHat x μ τ lam α β ∧
          z = omegaDualObj pHat x y ρ μ τ lam α β} := by
  obtain ⟨μ₀, τ₀, lam₀, α₀, β₀, hdual₀, h_eq₀⟩ :=
    exists_omegaDual_eq_groupWorstCaseCost Ξ m σ s pHat x y ρ b q t hne
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, μ₀, τ₀, lam₀, α₀, β₀, hdual₀, rfl⟩ ?_
    rintro _ ⟨μ, τ, lam, α, β, hdual, rfl⟩
    exact groupWorstCaseCost_le_omegaDualObj hne hdual
  · exact csInf_le ⟨groupWorstCaseCost Ξ m σ s pHat x y ρ b q t,
      fun _ ⟨μ, τ, lam, α, β, hdual, h_eq⟩ ↦ h_eq ▸ groupWorstCaseCost_le_omegaDualObj hne hdual⟩
      ⟨μ₀, τ₀, lam₀, α₀, β₀, hdual₀, h_eq₀.symm⟩

/-- Specialization of Theorem 2 strong duality to binary group decisions `(y = 0 ∧ x = 0)` or
`(y = 1 ∧ ∃ l, x l = 1)`. -/
theorem exists_omegaDual_eq_groupWorstCaseCost_of_binary {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat x : Fin L → ℝ) (y ρ b q t : ℝ) (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ)
    (hx : ∀ l, x l = 0 ∨ x l = 1) (hxy : (y = 0 ∧ ∀ l, x l = 0) ∨ (y = 1 ∧ ∃ l, x l = 1)) :
    ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
      IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q t) pHat x μ τ lam α β ∧
        omegaDualObj pHat x y ρ μ τ lam α β =
          groupWorstCaseCost Ξ m σ s pHat x y ρ b q t :=
  exists_omegaDual_eq_groupWorstCaseCost Ξ m σ s pHat x y ρ b q t
    (nonempty_modeVariationSet_of_binary hpHat hρ hx hxy)

end GroupModeDual

/-! ### 3. Monolithic Semi-Infinite Reformulation (Eq. 9) -/

section MonolithicSip

/-- Feasibility predicate for the monolithic semi-infinite reformulation (Eq. 9). -/
def IsMonolithicSipFeasible {L G : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (b q T : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ)
    (μ τ : Fin G → ℝ) (lam α β γ ν κ ζ : Fin G → Fin L → ℝ) : Prop :=
  IsFeasibleSchedule T x y t ∧
    (∀ g l, 0 ≤ lam g l ∧ 0 ≤ α g l ∧ 0 ≤ β g l ∧ 0 ≤ τ g) ∧
    (∀ g l, 0 ≤ -α g l - β g l + τ g) ∧
    (∀ g l, piDualObj (m l) (σ l) (s l) (γ g l) (ν g l) (κ g l) (ζ g l) ≤
      μ g + lam g l + (α g l - β g l) * (∑ k, boolIndicator (x k g) * pHat k)) ∧
    (∀ g l, IsPiDualFeasible Ξ (m l) b q (t g) (γ g l) (ν g l) (κ g l) (ζ g l))

lemma isMonolithicSipFeasible_def {L G : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (b q T : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ)
    (μ τ : Fin G → ℝ) (lam α β γ ν κ ζ : Fin G → Fin L → ℝ) :
    IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ =
      (IsFeasibleSchedule T x y t ∧
        (∀ g l, 0 ≤ lam g l ∧ 0 ≤ α g l ∧ 0 ≤ β g l ∧ 0 ≤ τ g) ∧
        (∀ g l, 0 ≤ -α g l - β g l + τ g) ∧
        (∀ g l, piDualObj (m l) (σ l) (s l) (γ g l) (ν g l) (κ g l) (ζ g l) ≤
          μ g + lam g l + (α g l - β g l) * (∑ k, boolIndicator (x k g) * pHat k)) ∧
        (∀ g l, IsPiDualFeasible Ξ (m l) b q (t g) (γ g l) (ν g l) (κ g l) (ζ g l))) := rfl

@[simp, grind =] lemma isMonolithicSipFeasible_iff {L G : ℕ} {Ξ : Set ℝ}
    {m σ s pHat : Fin L → ℝ} {b q T : ℝ} {x : Fin L → Fin G → Bool} {y : Fin G → Bool}
    {t μ τ : Fin G → ℝ} {lam α β γ ν κ ζ : Fin G → Fin L → ℝ} :
    IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ ↔
      IsFeasibleSchedule T x y t ∧
        (∀ g l, 0 ≤ lam g l ∧ 0 ≤ α g l ∧ 0 ≤ β g l ∧ 0 ≤ τ g) ∧
        (∀ g l, 0 ≤ -α g l - β g l + τ g) ∧
        (∀ g l, piDualObj (m l) (σ l) (s l) (γ g l) (ν g l) (κ g l) (ζ g l) ≤
          μ g + lam g l + (α g l - β g l) * (∑ k, boolIndicator (x k g) * pHat k)) ∧
        (∀ g l, IsPiDualFeasible Ξ (m l) b q (t g) (γ g l) (ν g l) (κ g l) (ζ g l)) := .rfl

/-- Objective function of the monolithic semi-infinite reformulation (Eq. 9a). -/
noncomputable def monolithicSipObj {L G : ℕ} (pHat : Fin L → ℝ) (c : Fin G → ℝ) (ρ : ℝ)
    (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (μ τ : Fin G → ℝ)
    (lam α β : Fin G → Fin L → ℝ) : ℝ :=
  (∑ g, c g * boolIndicator (y g)) +
    (1 / ∑ g, boolIndicator (y g)) *
      ∑ g, omegaDualObj pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ
        (μ g) (τ g) (lam g) (α g) (β g)

lemma monolithicSipObj_def {L G : ℕ} (pHat : Fin L → ℝ) (c : Fin G → ℝ) (ρ : ℝ)
    (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (μ τ : Fin G → ℝ)
    (lam α β : Fin G → Fin L → ℝ) :
    monolithicSipObj pHat c ρ x y μ τ lam α β =
      (∑ g, c g * boolIndicator (y g)) +
        (1 / ∑ g, boolIndicator (y g)) *
          ∑ g, omegaDualObj pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ
            (μ g) (τ g) (lam g) (α g) (β g) := rfl

@[simp, grind =] lemma monolithicSipObj_apply {L G : ℕ} (pHat : Fin L → ℝ) (c : Fin G → ℝ)
    (ρ : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (μ τ : Fin G → ℝ)
    (lam α β : Fin G → Fin L → ℝ) :
    monolithicSipObj pHat c ρ x y μ τ lam α β =
      (∑ g, c g * boolIndicator (y g)) +
        (1 / ∑ g, boolIndicator (y g)) *
          ∑ g, omegaDualObj pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ
            (μ g) (τ g) (lam g) (α g) (β g) := rfl

/-- Weak duality for the monolithic SIP (Eq. 9): `mmaDroObjective ≤ monolithicSipObj` for
every monolithic-feasible tuple whenever all mode ambiguity sets are nonempty, `0 < L`,
`0 ≤ pHat`, and `0 ≤ ρ`. -/
theorem mmaDroObjective_le_monolithicSipObj {L G : ℕ} (hL : 0 < L) {Ξ : Set ℝ}
    {m σ s pHat : Fin L → ℝ} {c : Fin G → ℝ} {ρ b q T : ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty)
    {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t μ τ : Fin G → ℝ}
    {lam α β γ ν κ ζ : Fin G → Fin L → ℝ}
    (hfeas : IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ) :
    mmaDroObjective Ξ m σ s pHat c ρ b q x y t ≤
      monolithicSipObj pHat c ρ x y μ τ lam α β := by
  obtain ⟨hsched, hnn, hτ_ge, hlink, hpi⟩ := hfeas
  have hy_pos : 0 < ∑ g, boolIndicator (y g) :=
    sum_boolIndicator_pos_of_isFeasibleSchedule hL hsched
  have hgroup_le : ∀ g : Fin G,
      groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
          (boolIndicator (y g)) ρ b q (t g) ≤
        omegaDualObj pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ
          (μ g) (τ g) (lam g) (α g) (β g) := fun g ↦ by
    have hne : (modeVariationSet pHat (fun l ↦ boolIndicator (x l g))
        (boolIndicator (y g)) ρ).Nonempty :=
      nonempty_modeVariationSet_of_isFeasibleSchedule hsched hpHat hρ g
    have hτ0 : 0 ≤ τ g := (hnn g ⟨0, hL⟩).2.2.2
    have hΩ : IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q (t g))
        pHat (fun l ↦ boolIndicator (x l g)) (μ g) (τ g) (lam g) (α g) (β g) :=
      ⟨fun l ↦ (innerModeCost_le_piDualObj (hU l) (hpi g l)).trans (hlink g l),
        hτ_ge g, hτ0, fun l ↦ (hnn g l).1, fun l ↦ (hnn g l).2.1, fun l ↦ (hnn g l).2.2.1⟩
    exact groupWorstCaseCost_le_omegaDualObj hne hΩ
  rw [mmaDroObjective_def, monolithicSipObj_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun g _ ↦ hgroup_le g) (one_div_nonneg.mpr hy_pos.le))

private lemma sum_min_zero_le_mmaDroObjective {L G : ℕ} (hL : 0 < L) {Ξ : Set ℝ}
    {m σ s pHat : Fin L → ℝ} {c : Fin G → ℝ} {ρ b q T : ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty)
    {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hsched : IsFeasibleSchedule T x y t) :
    ∑ g : Fin G, min 0 (c g) ≤ mmaDroObjective Ξ m σ s pHat c ρ b q x y t := by
  rw [mmaDroObjective_def]
  have hc_le : ∑ g, min 0 (c g) ≤ ∑ g, c g * boolIndicator (y g) :=
    Finset.sum_le_sum fun g _ ↦ by cases y g <;> simp
  have hcost_nn : ∀ g : Fin G, 0 ≤ groupWorstCaseCost Ξ m σ s pHat
      (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ b q (t g) := fun g ↦ by
    rw [groupWorstCaseCost_def]
    obtain ⟨p', hp'⟩ := nonempty_modeVariationSet_of_isFeasibleSchedule hsched hpHat hρ g
    have h1 : 0 ≤ ∑ l, p' l * innerModeCost Ξ (m l) (σ l) (s l) b q (t g) :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp'.1 l) (by
        rw [innerModeCost_def]
        obtain ⟨ν', hν'⟩ := hU l
        exact (integral_nonneg fun ξ ↦ newsvendorCost_nonneg hb hq (t g) ξ).trans
          (le_csSup (bddAbove_innerModeCost (m l) (σ l) (s l) hb hq (t g))
            (Set.mem_image_of_mem _ hν')))
    exact h1.trans (le_csSup (((isCompact_modeVariationSet pHat
      (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ).image
      (by fun_prop : Continuous fun p : Fin L → ℝ ↦
        ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q (t g))).bddAbove)
      (Set.mem_image_of_mem _ hp'))
  have hy_pos : 0 < ∑ g, boolIndicator (y g) :=
    sum_boolIndicator_pos_of_isFeasibleSchedule hL hsched
  have hterm_nn : 0 ≤ (1 / ∑ g, boolIndicator (y g)) *
      ∑ g, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
        (boolIndicator (y g)) ρ b q (t g) :=
    mul_nonneg (one_div_nonneg.mpr hy_pos.le) (Finset.sum_nonneg fun g _ ↦ hcost_nn g)
  linarith

/-- **Equivalence between MMA-DRO and the Monolithic SIP (Eq. 9) under Isii Cone Interiority**:
assuming `0 < L`, `0 ≤ b, q, ρ`, `pHat ≥ 0`, and `(1, (m_l, σ_l^2, s_l σ_l^2))` in the interior
of `eqMomentCone Ξ (m l)` for every mode `l`, the infimum of `mmaDroObjective` over all feasible
schedules coincides with the infimum of `monolithicSipObj` over all monolithic-feasible points. -/
theorem mmaDroObjective_eq_sInf_monolithicSipObj_of_interior {L G : ℕ} (hL : 0 < L)
    (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (c : Fin G → ℝ) {ρ b q T : ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hint : ∀ l, ((1 : ℝ), ![m l, (σ l) ^ 2, s l * (σ l) ^ 2]) ∈ interior (eqMomentCone Ξ (m l))) :
    sInf {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
        IsFeasibleSchedule T x y t ∧ z = mmaDroObjective Ξ m σ s pHat c ρ b q x y t} =
      sInf {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t μ τ : Fin G → ℝ)
        (lam α β γ ν κ ζ : Fin G → Fin L → ℝ),
        IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ ∧
          z = monolithicSipObj pHat c ρ x y μ τ lam α β} := by
  have hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty := fun l ↦ by
    obtain ⟨μ, hfin, hsupp, hid, hsq, hmass, hm, hvar, hsemi⟩ := interior_subset (hint l)
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def,
        ← hmass, ENNReal.ofReal_one]⟩
    exact ⟨μ, hprob, hsupp, hid, hsq, hm.symm, hvar.symm, hsemi.symm⟩
  have hlift : ∀ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
      IsFeasibleSchedule T x y t →
      ∃ (μ τ : Fin G → ℝ) (lam α β γ ν κ ζ : Fin G → Fin L → ℝ),
        IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ ∧
          monolithicSipObj pHat c ρ x y μ τ lam α β =
            mmaDroObjective Ξ m σ s pHat c ρ b q x y t := by
    intro x y t hsched
    have hpi : ∀ g : Fin G, ∀ l : Fin L, ∃ γ ν κ ζ : ℝ,
        IsPiDualFeasible Ξ (m l) b q (t g) γ ν κ ζ ∧
          piDualObj (m l) (σ l) (s l) γ ν κ ζ =
            innerModeCost Ξ (m l) (σ l) (s l) b q (t g) := fun g l ↦
      exists_piDual_eq_innerModeCost_of_interior hb hq (t g) (hint l)
    choose γ ν κ ζ hpi_feas hpi_eq using hpi
    have hΩ : ∀ g : Fin G, ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible (fun l ↦ innerModeCost Ξ (m l) (σ l) (s l) b q (t g))
          pHat (fun l ↦ boolIndicator (x l g)) μ τ lam α β ∧
          omegaDualObj pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ
            μ τ lam α β =
            groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
              (boolIndicator (y g)) ρ b q (t g) := fun g ↦
      exists_omegaDual_eq_groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l g))
        (boolIndicator (y g)) ρ b q (t g)
        (nonempty_modeVariationSet_of_isFeasibleSchedule hsched hpHat hρ g)
    choose μ τ lam α β hΩ_feas hΩ_eq using hΩ
    refine ⟨μ, τ, lam, α, β, γ, ν, κ, ζ, ⟨hsched, fun g l ↦ ?_, fun g l ↦ ?_,
      fun g l ↦ ?_, hpi_feas⟩, ?_⟩
    · exact ⟨(hΩ_feas g).2.2.2.1 l, (hΩ_feas g).2.2.2.2.1 l,
        (hΩ_feas g).2.2.2.2.2 l, (hΩ_feas g).2.2.1⟩
    · exact (hΩ_feas g).2.1 l
    · rw [hpi_eq g l]; exact (hΩ_feas g).1 l
    · rw [monolithicSipObj_def, mmaDroObjective_def]
      congr 2; exact Finset.sum_congr rfl fun g _ ↦ hΩ_eq g
  let S_p : Set ℝ := {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
    IsFeasibleSchedule T x y t ∧ z = mmaDroObjective Ξ m σ s pHat c ρ b q x y t}
  let S_d : Set ℝ := {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t μ τ : Fin G → ℝ)
    (lam α β γ ν κ ζ : Fin G → Fin L → ℝ),
    IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ ∧
      z = monolithicSipObj pHat c ρ x y μ τ lam α β}
  rcases S_p.eq_empty_or_nonempty with hp_emp | hp_ne
  · have hd_emp : S_d = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, t, μ, τ, lam, α, β, γ, ν, κ, ζ, hfeas, rfl⟩
      have hmem : mmaDroObjective Ξ m σ s pHat c ρ b q x y t ∈ S_p := ⟨x, y, t, hfeas.1, rfl⟩
      rw [hp_emp] at hmem; exact hmem
    change sInf S_p = sInf S_d
    rw [hp_emp, hd_emp]
  · obtain ⟨_, x₀, y₀, t₀, hsched₀, rfl⟩ := hp_ne
    obtain ⟨μ₀, τ₀, lam₀, α₀, β₀, γ₀, ν₀, κ₀, ζ₀, hfeas₀, heq₀⟩ := hlift x₀ y₀ t₀ hsched₀
    have hd_ne : S_d.Nonempty := ⟨_, x₀, y₀, t₀, μ₀, τ₀, lam₀, α₀, β₀, γ₀, ν₀, κ₀, ζ₀, hfeas₀, rfl⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf hd_ne ?_
      rintro _ ⟨x, y, t, μ, τ, lam, α, β, γ, ν, κ, ζ, hfeas, rfl⟩
      have hbdd_p : BddBelow S_p := by
        refine ⟨∑ g : Fin G, min 0 (c g), ?_⟩
        rintro _ ⟨_, _, _, hsched', rfl⟩
        exact sum_min_zero_le_mmaDroObjective hL hpHat hρ hb hq hU hsched'
      exact (csInf_le hbdd_p ⟨x, y, t, hfeas.1, rfl⟩).trans
        (mmaDroObjective_le_monolithicSipObj hL hpHat hρ hU hfeas)
    · refine le_csInf ⟨_, x₀, y₀, t₀, hsched₀, rfl⟩ ?_
      rintro _ ⟨x, y, t, hsched, rfl⟩
      obtain ⟨μ, τ, lam, α, β, γ, ν, κ, ζ, hfeas, heq⟩ := hlift x y t hsched
      have hbdd_d : BddBelow S_d := by
        refine ⟨∑ g : Fin G, min 0 (c g), ?_⟩
        rintro _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfeas', rfl⟩
        exact (sum_min_zero_le_mmaDroObjective hL hpHat hρ hb hq hU hfeas'.1).trans
          (mmaDroObjective_le_monolithicSipObj hL hpHat hρ hU hfeas')
      exact (csInf_le hbdd_d ⟨x, y, t, μ, τ, lam, α, β, γ, ν, κ, ζ, hfeas, rfl⟩).trans_eq heq

end MonolithicSip


end Papers.arxiv_2510_10953
