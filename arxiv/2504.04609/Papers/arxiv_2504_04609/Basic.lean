module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kacprzak, Francois Kamper, Michael
   W. Heiss, Gianluca Janka, Ann M. Dillner, Satoshi Takahama, "Scalable Approximate Algorithms
   for Optimal Transport Linear Models", arXiv:2504.04609 (v1),
   https://arxiv.org/abs/2504.04609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Data.EReal.Operations
public import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Foundations for Optimal Transport Linear Models

This module formalizes the foundational objects and variational formulations of Optimal Transport
Linear Models (OTLM) from Kacprzak, Kamper, Heiss, Janka, Dillner, and Takahama
(`arXiv:2504.04609v1`, Sections 2–4 and Appendices C, E).

## Main declarations

- `generalizedKL` and `matrixGeneralizedKL`: generalized Kullback–Leibler divergence on
  unnormalized non-negative vectors and matrices, with bridge theorems to
  `InformationTheory.klFun` and `Matrix.relEntropy`, non-negativity, identity of
  indiscernibles, and strict convexity.
- `gibbsKernel`: the Gibbs kernel `K = exp(-C / ε)` and its entropic transport identity.
- `spanProjPenalty`, `otlmJointObjective`, and `otlm_marginal_eq_joint_inf`: the infimal
  column-span projection penalty `P_R(s | X)` and equivalence between the marginal-penalized
  and joint constrained OTLM objectives.
- `mmAuxWeights`: the normalized weight decomposition matrix `Z` used in the MM step.
- `truncatedL1Cost`, `relQuadCost`, and `peakConnectedCost`: the structured cost matrices used
  in the paper's applications.

## Source correspondence

- `otlm.tex`, Equation `eq:generalized_kl` (lines 171–174): `generalizedKL`,
  `matrixGeneralizedKL`.
- `otlm.tex`, Equations `eq:P` and `eq:otlm` (lines 234–254): `spanProjPenalty`,
  `otlmJointObjective`, `otlm_marginal_eq_joint_inf`.
- `otlm.tex`, Table 2 caption & Section 4.1 (lines 352–354, 379): `mmAuxWeights`.
- `otlm.tex`, Section 7.2 & Appendices C, E (lines 591–593, 796, 830, 870–873):
  `truncatedL1Cost`, `relQuadCost`, `peakConnectedCost`.
-/

public section

namespace Papers.arxiv_2504_04609

open scoped Matrix BigOperators
open InformationTheory

section VectorKL

variable {ι : Type*} [Fintype ι]

/-- Generalized Kullback–Leibler divergence for unnormalized non-negative vectors:
`KL(x ‖ y) = ∑ i, (x i * log (x i / y i) - x i + y i)` with `0 * log 0 = 0`. -/
@[expose] noncomputable def generalizedKL (x y : ι → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)

theorem generalizedKL_def (x y : ι → ℝ) :
    generalizedKL x y = ∑ i, (x i * Real.log (x i / y i) - x i + y i) :=
  rfl

@[simp]
theorem generalizedKL_self (x : ι → ℝ) : generalizedKL x x = 0 := by
  rw [generalizedKL_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  · simp [div_self hxi]

/-- Bridge between `generalizedKL` and `InformationTheory.klFun` for strictly positive reference
vectors `y > 0`. -/
theorem generalizedKL_eq_sum_klFun {x y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    generalizedKL x y = ∑ i, y i * klFun (x i / y i) := by
  rw [generalizedKL_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hyi : y i ≠ 0 := (hy i).ne'
  rw [klFun_apply]
  field_simp [hyi]
  ring

/-- Non-negativity of `generalizedKL` when `0 ≤ x` and `0 < y`. -/
theorem generalizedKL_nonneg {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    0 ≤ generalizedKL x y := by
  rw [generalizedKL_eq_sum_klFun hy]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (hy i).le (klFun_nonneg (div_nonneg (hx i) (hy i).le))

/-- Identity of indiscernibles for `generalizedKL` when `0 ≤ x` and `0 < y`. -/
theorem generalizedKL_eq_zero_iff {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    generalizedKL x y = 0 ↔ x = y := by
  rw [generalizedKL_eq_sum_klFun hy, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, mul_eq_zero]
    constructor
    · intro h
      ext i
      rcases h i with hy0 | hkl
      · exact False.elim ((hy i).ne' hy0)
      · rw [klFun_eq_zero_iff (div_nonneg (hx i) (hy i).le), div_eq_one_iff_eq (hy i).ne'] at hkl
        exact hkl
    · rintro rfl i
      right
      rw [div_self (hy i).ne', klFun_one]
  · intro i _
    exact mul_nonneg (hy i).le (klFun_nonneg (div_nonneg (hx i) (hy i).le))

/-- Convexity of `x ↦ generalizedKL x y` on the non-negative orthant for `y > 0`. -/
theorem convexOn_generalizedKL {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    ConvexOn ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ generalizedKL x y) := by
  refine ⟨?_, ?_⟩
  · intro x hx z hz a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hz i))
  · intro x hx z hz a b ha hb hab
    simp only [generalizedKL_eq_sum_klFun hy, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi := hy i
    have h1 : (a • x + b • z) i / y i = a * (x i / y i) + b * (z i / y i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    have hkl := strictConvexOn_klFun.convexOn.2
      (div_nonneg (hx i) hyi.le) (div_nonneg (hz i) hyi.le) ha hb hab
    simp only [smul_eq_mul] at hkl
    calc
      y i * klFun (a * (x i / y i) + b * (z i / y i))
        ≤ y i * (a * klFun (x i / y i) + b * klFun (z i / y i)) :=
          mul_le_mul_of_nonneg_left hkl hyi.le
      _ = a * (y i * klFun (x i / y i)) + b * (y i * klFun (z i / y i)) := by ring

/-- Strict convexity of `x ↦ generalizedKL x y` on the non-negative orthant for `y > 0`. -/
theorem strictConvexOn_generalizedKL {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    StrictConvexOn ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ generalizedKL x y) := by
  refine ⟨(convexOn_generalizedKL hy).1, ?_⟩
  intro x hx z hz hne a b ha hb hab
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  simp only [generalizedKL_eq_sum_klFun hy, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    have hyi := hy i
    have h1 : (a • x + b • z) i / y i = a * (x i / y i) + b * (z i / y i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    have hkl := strictConvexOn_klFun.convexOn.2
      (div_nonneg (hx i) hyi.le) (div_nonneg (hz i) hyi.le) ha.le hb.le hab
    simp only [smul_eq_mul] at hkl
    calc
      y i * klFun (a * (x i / y i) + b * (z i / y i))
        ≤ y i * (a * klFun (x i / y i) + b * klFun (z i / y i)) :=
          mul_le_mul_of_nonneg_left hkl hyi.le
      _ = a * (y i * klFun (x i / y i)) + b * (y i * klFun (z i / y i)) := by ring
  · have hyi := hy i₀
    have hdiv_ne : x i₀ / y i₀ ≠ z i₀ / y i₀ := by
      intro hdiv
      exact hi₀ ((div_left_inj₀ hyi.ne').mp hdiv)
    have h1 : (a • x + b • z) i₀ / y i₀ = a * (x i₀ / y i₀) + b * (z i₀ / y i₀) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    have hkl := strictConvexOn_klFun.2
      (div_nonneg (hx i₀) hyi.le) (div_nonneg (hz i₀) hyi.le) hdiv_ne ha hb hab
    simp only [smul_eq_mul] at hkl
    calc
      y i₀ * klFun (a * (x i₀ / y i₀) + b * (z i₀ / y i₀))
        < y i₀ * (a * klFun (x i₀ / y i₀) + b * klFun (z i₀ / y i₀)) :=
          mul_lt_mul_of_pos_left hkl hyi
      _ = a * (y i₀ * klFun (x i₀ / y i₀)) + b * (y i₀ * klFun (z i₀ / y i₀)) := by ring

end VectorKL

section MatrixKL

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Generalized Kullback–Leibler divergence on matrices:
`KL(P ‖ Q) = ∑ i, ∑ j, (P i j * log (P i j / Q i j) - P i j + Q i j)`. -/
@[expose] noncomputable def matrixGeneralizedKL (P Q : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, (P i j * Real.log (P i j / Q i j) - P i j + Q i j)

theorem matrixGeneralizedKL_def (P Q : Matrix ι κ ℝ) :
    matrixGeneralizedKL P Q = ∑ i, ∑ j, (P i j * Real.log (P i j / Q i j) - P i j + Q i j) :=
  rfl

@[simp]
theorem matrixGeneralizedKL_self (P : Matrix ι κ ℝ) : matrixGeneralizedKL P P = 0 := by
  rw [matrixGeneralizedKL_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hp : P i j = 0
  · simp [hp]
  · simp [div_self hp]

/-- Bridge between `matrixGeneralizedKL` and `TauCeti`'s `Matrix.relEntropy` when `0 < Q`. -/
theorem matrixGeneralizedKL_eq_relEntropy_sub_add {P Q : Matrix ι κ ℝ} (hQ : ∀ i j, 0 < Q i j) :
    matrixGeneralizedKL P Q =
      Matrix.relEntropy P Q - (∑ i, ∑ j, P i j) + (∑ i, ∑ j, Q i j) := by
  rw [matrixGeneralizedKL_def, Matrix.relEntropy_def]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp : P i j = 0
  · simp [hp]
  · rw [Real.log_div hp (hQ i j).ne']
    ring

/-- Bridge between `matrixGeneralizedKL` and `InformationTheory.klFun` when `0 < Q`. -/
theorem matrixGeneralizedKL_eq_sum_klFun {P Q : Matrix ι κ ℝ} (hQ : ∀ i j, 0 < Q i j) :
    matrixGeneralizedKL P Q = ∑ i, ∑ j, Q i j * klFun (P i j / Q i j) := by
  rw [matrixGeneralizedKL_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : Q i j ≠ 0 := (hQ i j).ne'
  rw [klFun_apply]
  field_simp [hq]
  ring

/-- Non-negativity of `matrixGeneralizedKL` when `0 ≤ P` and `0 < Q`. -/
theorem matrixGeneralizedKL_nonneg {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 < Q i j) :
    0 ≤ matrixGeneralizedKL P Q := by
  rw [matrixGeneralizedKL_eq_sum_klFun hQ]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (hQ i j).le (klFun_nonneg (div_nonneg (hP i j) (hQ i j).le))

end MatrixKL

section GibbsKernel

variable {ι κ : Type*}

/-- The Gibbs kernel `K = exp(-C / ε)` associated with cost matrix `C` and regularization `ε`. -/
@[expose] noncomputable def gibbsKernel (C : Matrix ι κ ℝ) (ε : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (-C i j / ε)

theorem gibbsKernel_def (C : Matrix ι κ ℝ) (ε : ℝ) :
    gibbsKernel C ε = Matrix.of fun i j ↦ Real.exp (-C i j / ε) :=
  rfl

@[simp]
theorem gibbsKernel_apply (C : Matrix ι κ ℝ) (ε : ℝ) (i : ι) (j : κ) :
    gibbsKernel C ε i j = Real.exp (-C i j / ε) :=
  rfl

theorem gibbsKernel_pos (C : Matrix ι κ ℝ) (ε : ℝ) (i : ι) (j : κ) :
    0 < gibbsKernel C ε i j :=
  Real.exp_pos _

/-- Entropic optimal transport identity (`eq:generalized_kl` and `\epsilon OT`):
`ε * KL(Q ‖ exp(-C / ε)) = ⟪C, Q⟫ + ε * ∑_{i,j} (Q_{ij} log Q_{ij} - Q_{ij} + K_{ij})`. -/
theorem eps_matrixGeneralizedKL_gibbsKernel [Fintype ι] [Fintype κ]
    (C Q : Matrix ι κ ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ε * matrixGeneralizedKL Q (gibbsKernel C ε) =
      (∑ i, ∑ j, C i j * Q i j) +
        ε * ∑ i, ∑ j, (Q i j * Real.log (Q i j) - Q i j + gibbsKernel C ε i j) := by
  rw [matrixGeneralizedKL_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hq : Q i j = (0 : ℝ)
  · simp [hq]
  · have hk : gibbsKernel C ε i j ≠ 0 := (gibbsKernel_pos C ε i j).ne'
    rw [Real.log_div hq hk, gibbsKernel_apply, Real.log_exp]
    simp only [neg_div]
    field_simp [hε]
    ring

end GibbsKernel

section OTLMFormulation

variable {ι κ μ : Type*}

/-- The infimal non-negative column-span projection penalty `P_R(s | X)` (`eq:P`):
`P_R(s | X) = inf { R(w) | w ≥ 0 ∧ X *ᵥ w = s }`. -/
@[expose] noncomputable def spanProjPenalty [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (s : ι → ℝ) : EReal :=
  sInf {v : EReal | ∃ w : μ → ℝ, (∀ j, 0 ≤ w j) ∧ X *ᵥ w = s ∧ v = (R w : EReal)}

theorem spanProjPenalty_def [Fintype μ] (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (s : ι → ℝ) :
    spanProjPenalty X R s =
      sInf {v : EReal | ∃ w : μ → ℝ, (∀ j, 0 ≤ w j) ∧ X *ᵥ w = s ∧ v = (R w : EReal)} :=
  rfl

/-- Joint OTLM objective over transport plan `Q` and non-negative dictionary weights `w`
(`otlm.tex`, Equation 253). -/
@[expose] noncomputable def otlmJointObjective [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (y : κ → ℝ)
    (L : (κ → ℝ) → (κ → ℝ) → ℝ) (R : (μ → ℝ) → ℝ) (ε α lam : ℝ)
    (Q : Matrix ι κ ℝ) (w : μ → ℝ) : ℝ :=
  (∑ i, ∑ j, C i j * Q i j) + ε * matrixGeneralizedKL Q (gibbsKernel C ε) +
    lam * L (Qᵀ *ᵥ 1) y + α * R w

theorem otlmJointObjective_def [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (y : κ → ℝ)
    (L : (κ → ℝ) → (κ → ℝ) → ℝ) (R : (μ → ℝ) → ℝ) (ε α lam : ℝ)
    (Q : Matrix ι κ ℝ) (w : μ → ℝ) :
    otlmJointObjective C y L R ε α lam Q w =
      (∑ i, ∑ j, C i j * Q i j) + ε * matrixGeneralizedKL Q (gibbsKernel C ε) +
        lam * L (Qᵀ *ᵥ 1) y + α * R w :=
  rfl

/-- Equivalence between the joint OTLM objective minimized over `w ≥ 0` subject to `Q *ᵥ 1 = X *ᵥ w`
and the marginal-penalized OTLM objective (`eq:otlm` ↔ Equation 253) for `0 < α`. -/
theorem otlm_marginal_eq_joint_inf [Fintype ι] [Fintype κ] [Fintype μ]
    (C : Matrix ι κ ℝ) (X : Matrix ι μ ℝ) (y : κ → ℝ)
    (L : (κ → ℝ) → (κ → ℝ) → ℝ) (R : (μ → ℝ) → ℝ) (ε lam : ℝ) {α : ℝ} (hα : 0 < α)
    (Q : Matrix ι κ ℝ) :
    sInf {v : EReal | ∃ w : μ → ℝ, (∀ j, 0 ≤ w j) ∧ Q *ᵥ 1 = X *ᵥ w ∧
      v = (otlmJointObjective C y L R ε α lam Q w : EReal)} =
      ((∑ i, ∑ j, C i j * Q i j) + ε * matrixGeneralizedKL Q (gibbsKernel C ε) +
        lam * L (Qᵀ *ᵥ 1) y : EReal) +
        (α : EReal) * spanProjPenalty X R (Q *ᵥ 1) := by
  let base : ℝ :=
    (∑ i, ∑ j, C i j * Q i j) + ε * matrixGeneralizedKL Q (gibbsKernel C ε) + lam * L (Qᵀ *ᵥ 1) y
  let S : Set EReal :=
    {u : EReal | ∃ w : μ → ℝ, (∀ j, 0 ≤ w j) ∧ X *ᵥ w = Q *ᵥ 1 ∧ u = (R w : EReal)}
  have hset :
      {v : EReal | ∃ w : μ → ℝ, (∀ j, 0 ≤ w j) ∧ Q *ᵥ 1 = X *ᵥ w ∧
        v = (otlmJointObjective C y L R ε α lam Q w : EReal)} =
      (fun u : EReal ↦ (base : EReal) + (α : EReal) * u) '' S := by
    ext v
    simp only [S, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w, hw0, hQw, rfl⟩
      exact ⟨(R w : EReal), ⟨w, hw0, hQw.symm, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨w, hw0, hXw, rfl⟩, rfl⟩
      exact ⟨w, hw0, hXw.symm, rfl⟩
  rw [spanProjPenalty_def, hset]
  change sInf ((fun u : EReal ↦ (base : EReal) + (α : EReal) * u) '' S) =
    (base : EReal) + (α : EReal) * sInf S
  refine le_antisymm ?_ ?_
  · refine sInf_le_iff.mpr ?_
    intro b hb
    induction b using EReal.rec with
    | bot => exact bot_le
    | coe b =>
      have hdiv : (((b - base) / α : ℝ) : EReal) ≤ sInf S := by
        refine le_sInf ?_
        rintro _ ⟨w, hw0, hXw, rfl⟩
        have hbw : (b : EReal) ≤ (base : EReal) + (α : EReal) * (R w : EReal) :=
          hb ⟨(R w : EReal), ⟨w, hw0, hXw, rfl⟩, rfl⟩
        rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hbw
        rw [EReal.coe_le_coe_iff, div_le_iff₀ hα]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (EReal.coe_nonneg.mpr hα.le)
      rw [← EReal.coe_mul, mul_div_cancel₀ _ hα.ne'] at hmul
      have hadd := add_le_add_right hmul (base : EReal)
      rw [← EReal.coe_add, add_sub_cancel] at hadd
      exact hadd
    | top =>
      have hemp : S = ∅ := by
        ext u
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro w hw0 hXw hu
        have hmem := hb ⟨(R w : EReal), ⟨w, hw0, hXw, rfl⟩, rfl⟩
        dsimp only at hmem
        rw [← EReal.coe_mul, ← EReal.coe_add, top_le_iff] at hmem
        exact EReal.coe_ne_top _ hmem
      rw [hemp, sInf_empty, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot base)]
  · refine le_sInf ?_
    rintro _ ⟨_, ⟨w, hw0, hXw, rfl⟩, rfl⟩
    have hmem : (R w : EReal) ∈ S := ⟨w, hw0, hXw, rfl⟩
    have hle : sInf S ≤ (R w : EReal) := sInf_le hmem
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hα.le)) _

/-- Normalized decomposition matrix `Z_{ij} = X_{ij} w'_j / (X *ᵥ w')_i` used in the MM step
(`otlm.tex`, Table 2 caption & Section 4.1, line 379). -/
@[expose] noncomputable def mmAuxWeights [Fintype μ] (X : Matrix ι μ ℝ) (w' : μ → ℝ) :
    Matrix ι μ ℝ :=
  Matrix.of fun i j ↦ X i j * w' j / (X *ᵥ w') i

theorem mmAuxWeights_def [Fintype μ] (X : Matrix ι μ ℝ) (w' : μ → ℝ) :
    mmAuxWeights X w' = Matrix.of fun i j ↦ X i j * w' j / (X *ᵥ w') i :=
  rfl

@[simp]
theorem mmAuxWeights_apply [Fintype μ] (X : Matrix ι μ ℝ) (w' : μ → ℝ) (i : ι) (j : μ) :
    mmAuxWeights X w' i j = X i j * w' j / (X *ᵥ w') i :=
  rfl

/-- Each row `Z_{i,·}` sums to `1` whenever `(X *ᵥ w')_i ≠ 0`. -/
theorem sum_mmAuxWeights_row [Fintype μ] {X : Matrix ι μ ℝ} {w' : μ → ℝ} {i : ι}
    (hi : (X *ᵥ w') i ≠ 0) :
    ∑ j, mmAuxWeights X w' i j = 1 := by
  simp only [mmAuxWeights_apply, ← Finset.sum_div]
  exact div_self hi

/-- Non-negativity of `mmAuxWeights` when `0 ≤ X` and `0 ≤ w'`. -/
theorem mmAuxWeights_nonneg [Fintype μ] {X : Matrix ι μ ℝ} {w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hw' : ∀ j, 0 ≤ w' j) (i : ι) (j : μ) :
    0 ≤ mmAuxWeights X w' i j := by
  rw [mmAuxWeights_apply]
  refine div_nonneg (mul_nonneg (hX i j) (hw' j)) ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX i k) (hw' k)

end OTLMFormulation

section CostMatrices

variable {ι : Type*}

/-- Truncated linear-grid cost matrix (`otlm.tex`, Appendix D, line 830):
`C_{ij} = ρ |x_i - x_j|` if `|x_i - x_j| < δ_max`, and `⊤` otherwise. -/
@[expose] noncomputable def truncatedL1Cost (x : ι → ℝ) (ρ δmax : ℝ) : Matrix ι ι EReal :=
  Matrix.of fun i j ↦ if |x i - x j| < δmax then ((ρ * |x i - x j| : ℝ) : EReal) else ⊤

theorem truncatedL1Cost_def (x : ι → ℝ) (ρ δmax : ℝ) :
    truncatedL1Cost x ρ δmax =
      Matrix.of fun i j ↦ if |x i - x j| < δmax then ((ρ * |x i - x j| : ℝ) : EReal) else ⊤ :=
  rfl

@[simp]
theorem truncatedL1Cost_apply (x : ι → ℝ) (ρ δmax : ℝ) (i j : ι) :
    truncatedL1Cost x ρ δmax i j =
      if |x i - x j| < δmax then ((ρ * |x i - x j| : ℝ) : EReal) else ⊤ :=
  rfl

/-- Non-stationary relative quadratic cost matrix for muonic X-ray spectra
(`otlm.tex`, Appendix E, lines 870–873):
`C_{ij} = ρ (x_i - x_j)^2 / x_i^2` if `|x_i - x_j| ≤ Δx_max`, and `⊤` otherwise. -/
@[expose] noncomputable def relQuadCost (x : ι → ℝ) (ρ Δxmax : ℝ) : Matrix ι ι EReal :=
  Matrix.of fun i j ↦
    if |x i - x j| ≤ Δxmax then ((ρ * (x i - x j) ^ 2 / x i ^ 2 : ℝ) : EReal) else ⊤

theorem relQuadCost_def (x : ι → ℝ) (ρ Δxmax : ℝ) :
    relQuadCost x ρ Δxmax =
      Matrix.of fun i j ↦
        if |x i - x j| ≤ Δxmax then ((ρ * (x i - x j) ^ 2 / x i ^ 2 : ℝ) : EReal) else ⊤ :=
  rfl

@[simp]
theorem relQuadCost_apply (x : ι → ℝ) (ρ Δxmax : ℝ) (i j : ι) :
    relQuadCost x ρ Δxmax i j =
      if |x i - x j| ≤ Δxmax then ((ρ * (x i - x j) ^ 2 / x i ^ 2 : ℝ) : EReal) else ⊤ :=
  rfl

/-- Interval connectedness inside `A ⊆ ι` for linearly ordered grid indices (`otlm.tex`,
Section 7.2, line 593 footnote 1): `i` and `j` are connected in `A` when every index `k` between
`min i j` and `max i j` lies in `A`. -/
@[expose] def intervalConnected [LinearOrder ι] (A : Set ι) (i j : ι) : Prop :=
  ∀ k : ι, min i j ≤ k → k ≤ max i j → k ∈ A

theorem intervalConnected_def [LinearOrder ι] (A : Set ι) (i j : ι) :
    intervalConnected A i j ↔ ∀ k : ι, min i j ≤ k → k ≤ max i j → k ∈ A :=
  Iff.rfl

theorem intervalConnected_symm [LinearOrder ι] (A : Set ι) (i j : ι) :
    intervalConnected A i j ↔ intervalConnected A j i := by
  simp only [intervalConnected_def, min_comm, max_comm]

/-- Peak-confined wavenumber cost matrix for infrared spectroscopy
(`otlm.tex`, Section 7.2, lines 591–593): `C_{ij} = 0.01 * |ω_i - ω_j|` unless either `i` or
`j` lies in `A = {k | t ≤ ν_k}` and `i, j` are not interval-connected in `A`, in which case
`C_{ij} = ⊤`. -/
@[expose] noncomputable def peakConnectedCost [Fintype ι] [LinearOrder ι]
    (ω ν : ι → ℝ) (t : ℝ) : Matrix ι ι EReal :=
  Matrix.of fun i j ↦
    if (t ≤ ν i ∨ t ≤ ν j) ∧ ¬ ∀ k : ι, min i j ≤ k → k ≤ max i j → t ≤ ν k then ⊤
    else (((1 / 100 : ℝ) * |ω i - ω j| : ℝ) : EReal)

theorem peakConnectedCost_def [Fintype ι] [LinearOrder ι] (ω ν : ι → ℝ) (t : ℝ) :
    peakConnectedCost ω ν t =
      Matrix.of fun i j ↦
        if (t ≤ ν i ∨ t ≤ ν j) ∧ ¬ ∀ k : ι, min i j ≤ k → k ≤ max i j → t ≤ ν k then ⊤
        else (((1 / 100 : ℝ) * |ω i - ω j| : ℝ) : EReal) :=
  rfl

@[simp]
theorem peakConnectedCost_apply [Fintype ι] [LinearOrder ι]
    (ω ν : ι → ℝ) (t : ℝ) (i j : ι) :
    peakConnectedCost ω ν t i j =
      if (t ≤ ν i ∨ t ≤ ν j) ∧ ¬ ∀ k : ι, min i j ≤ k → k ≤ max i j → t ≤ ν k then ⊤
      else (((1 / 100 : ℝ) * |ω i - ω j| : ℝ) : EReal) :=
  rfl

theorem peakConnectedCost_eq_top_iff [Fintype ι] [LinearOrder ι]
    (ω ν : ι → ℝ) (t : ℝ) (i j : ι) :
    peakConnectedCost ω ν t i j = ⊤ ↔
      (t ≤ ν i ∨ t ≤ ν j) ∧ ¬ intervalConnected {k | t ≤ ν k} i j := by
  rw [peakConnectedCost_apply, ite_eq_left_iff]
  constructor
  · intro h
    by_contra hnot
    exact EReal.coe_ne_top _ (h hnot)
  · intro h hnot
    exact absurd h hnot

theorem peakConnectedCost_symm [Fintype ι] [LinearOrder ι]
    (ω ν : ι → ℝ) (t : ℝ) (i j : ι) :
    peakConnectedCost ω ν t i j = peakConnectedCost ω ν t j i := by
  simp only [peakConnectedCost_apply, or_comm, min_comm, max_comm, abs_sub_comm]

end CostMatrices

end Papers.arxiv_2504_04609
