module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.Network
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Order.Interval.Finset.Fin

/-!
# Sample Average Approximation, Dual Closed Forms, and Benders Cuts

Formalizes the sample average approximation (SAA) time window model, LP duality and closed-form
solution, and integrated routing/window Benders decomposition (`arXiv:2508.01032`):
1. SAA window cost (`saaEarliness`, `saaTardiness`, `saaWindowCost`) and inequality-form LP bridge.
2. Critical indices `critIdx1`, `critIdx2`, dual LP, closed-form optimality, and permutation sort.
3. Integrated `SM`, Benders master `MP(SM)`, equivalence `sm_equiv_mpsm`, and Benders cuts.
4. Concrete `Q = 4` non-vacuity witness on `Fin 2`. All results use standard Lean axioms.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2508_01032

/-! ### Section 1: SAA Window Cost and Inequality-Form LP Bridge -/

section SAACostAndLP

/-- Empirical average earliness over `Q` arrival-time samples `τ`. -/
@[expose] noncomputable def saaEarliness {Q : ℕ} (τ : Fin Q → ℝ) (l : ℝ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q : Fin Q, earliness (τ q) l
/-- Definitional unfolding of `saaEarliness`. -/
lemma saaEarliness_def {Q : ℕ} (τ : Fin Q → ℝ) (l : ℝ) :
    saaEarliness τ l = (1 / (Q : ℝ)) * ∑ q : Fin Q, earliness (τ q) l := rfl
/-- Nonnegativity of `saaEarliness`. -/
theorem saaEarliness_nonneg {Q : ℕ} (τ : Fin Q → ℝ) (l : ℝ) : 0 ≤ saaEarliness τ l :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg Q)) (sum_nonneg fun _ _ ↦ earliness_nonneg _ _)

/-- Empirical average tardiness over `Q` arrival-time samples `τ`. -/
@[expose] noncomputable def saaTardiness {Q : ℕ} (τ : Fin Q → ℝ) (u : ℝ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q : Fin Q, tardiness (τ q) u
/-- Definitional unfolding of `saaTardiness`. -/
lemma saaTardiness_def {Q : ℕ} (τ : Fin Q → ℝ) (u : ℝ) :
    saaTardiness τ u = (1 / (Q : ℝ)) * ∑ q : Fin Q, tardiness (τ q) u := rfl
/-- Nonnegativity of `saaTardiness`. -/
theorem saaTardiness_nonneg {Q : ℕ} (τ : Fin Q → ℝ) (u : ℝ) : 0 ≤ saaTardiness τ u :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg Q)) (sum_nonneg fun _ _ ↦ tardiness_nonneg _ _)

/-- Sample average approximation (SAA) service time window cost for a customer. -/
@[expose] noncomputable def saaWindowCost {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights)
    (l u : ℝ) : ℝ :=
  windowCost w.aW w.aL w.aU (saaEarliness τ) (saaTardiness τ) l u
/-- Definitional unfolding of `saaWindowCost`. -/
lemma saaWindowCost_def {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) (l u : ℝ) :
    saaWindowCost τ w l u = windowCost w.aW w.aL w.aU (saaEarliness τ) (saaTardiness τ) l u := rfl
/-- Nonnegativity of `saaWindowCost` for any feasible window `0 ≤ l ≤ u`. -/
theorem saaWindowCost_nonneg {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights} {l u : ℝ}
    (hlu : IsWindowFeasible l u) : 0 ≤ saaWindowCost τ w l u :=
  add_nonneg (add_nonneg (mul_nonneg w.aW_nonneg (sub_nonneg.mpr hlu.le))
    (mul_nonneg w.aL_nonneg (saaEarliness_nonneg τ l)))
    (mul_nonneg w.aU_nonneg (saaTardiness_nonneg τ u))

/-- Primal feasibility of `(l, u, v₁, v₂)` for the linearized SAA LP. -/
@[expose] def IsSAAPrimalFeasible {Q : ℕ} (τ : Fin Q → ℝ) (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) : Prop :=
  IsWindowFeasible l u ∧ (∀ q, 0 ≤ v₁ q) ∧ (∀ q, 0 ≤ v₂ q) ∧
    (∀ q, l - τ q ≤ v₁ q) ∧ (∀ q, τ q - u ≤ v₂ q)
/-- Definitional unfolding of `IsSAAPrimalFeasible`. -/
lemma isSAAPrimalFeasible_def {Q : ℕ} (τ : Fin Q → ℝ) (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    IsSAAPrimalFeasible τ l u v₁ v₂ = (IsWindowFeasible l u ∧ (∀ q, 0 ≤ v₁ q) ∧
      (∀ q, 0 ≤ v₂ q) ∧ (∀ q, l - τ q ≤ v₁ q) ∧ (∀ q, τ q - u ≤ v₂ q)) := rfl
/-- Characterization of `IsSAAPrimalFeasible`. -/
@[simp, grind =] lemma isSAAPrimalFeasible_iff {Q : ℕ} {τ : Fin Q → ℝ} {l u : ℝ}
    {v₁ v₂ : Fin Q → ℝ} : IsSAAPrimalFeasible τ l u v₁ v₂ ↔ IsWindowFeasible l u ∧
      (∀ q, 0 ≤ v₁ q) ∧ (∀ q, 0 ≤ v₂ q) ∧ (∀ q, l - τ q ≤ v₁ q) ∧ (∀ q, τ q - u ≤ v₂ q) := .rfl

/-- Objective function of the linearized SAA LP. -/
@[expose] noncomputable def saaPrimalObj {Q : ℕ} (w : TimeWindowWeights) (l u : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : ℝ :=
  w.aW * (u - l) + (w.aL / (Q : ℝ)) * ∑ q : Fin Q, v₁ q + (w.aU / (Q : ℝ)) * ∑ q : Fin Q, v₂ q
/-- Definitional unfolding of `saaPrimalObj`. -/
lemma saaPrimalObj_def {Q : ℕ} (w : TimeWindowWeights) (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    saaPrimalObj w l u v₁ v₂ = w.aW * (u - l) + (w.aL / (Q : ℝ)) * ∑ q : Fin Q, v₁ q +
      (w.aU / (Q : ℝ)) * ∑ q : Fin Q, v₂ q := rfl
/-- Nonnegativity of `saaPrimalObj` on any primal feasible tuple. -/
theorem saaPrimalObj_nonneg {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} (hf : IsSAAPrimalFeasible τ l u v₁ v₂) :
    0 ≤ saaPrimalObj w l u v₁ v₂ :=
  add_nonneg (add_nonneg (mul_nonneg w.aW_nonneg (sub_nonneg.mpr hf.1.le))
    (mul_nonneg (div_nonneg w.aL_nonneg (Nat.cast_nonneg Q)) (sum_nonneg fun q _ ↦ hf.2.1 q)))
    (mul_nonneg (div_nonneg w.aU_nonneg (Nat.cast_nonneg Q)) (sum_nonneg fun q _ ↦ hf.2.2.1 q))

/-- Primal optimality of `(l, u, v₁, v₂)` for the linearized SAA LP. -/
@[expose] def IsSAAPrimalOptimal {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) (l u : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : Prop :=
  IsSAAPrimalFeasible τ l u v₁ v₂ ∧
    ∀ l' u' v₁' v₂', IsSAAPrimalFeasible τ l' u' v₁' v₂' →
      saaPrimalObj w l u v₁ v₂ ≤ saaPrimalObj w l' u' v₁' v₂'
/-- Definitional unfolding of `IsSAAPrimalOptimal`. -/
lemma isSAAPrimalOptimal_def {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) (l u : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : IsSAAPrimalOptimal τ w l u v₁ v₂ = (IsSAAPrimalFeasible τ l u v₁ v₂ ∧
      ∀ l' u' v₁' v₂', IsSAAPrimalFeasible τ l' u' v₁' v₂' →
        saaPrimalObj w l u v₁ v₂ ≤ saaPrimalObj w l' u' v₁' v₂') := rfl
/-- Characterization of `IsSAAPrimalOptimal`. -/
@[simp, grind =] lemma isSAAPrimalOptimal_iff {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} : IsSAAPrimalOptimal τ w l u v₁ v₂ ↔
      IsSAAPrimalFeasible τ l u v₁ v₂ ∧ ∀ l' u' v₁' v₂', IsSAAPrimalFeasible τ l' u' v₁' v₂' →
        saaPrimalObj w l u v₁ v₂ ≤ saaPrimalObj w l' u' v₁' v₂' := .rfl

/-- Any feasible window `(l, u)` lifts to an `IsSAAPrimalFeasible` tuple via hinge metrics. -/
theorem isSAAPrimalFeasible_hinge {Q : ℕ} (τ : Fin Q → ℝ) {l u : ℝ} (hlu : IsWindowFeasible l u) :
    IsSAAPrimalFeasible τ l u (fun q ↦ earliness (τ q) l) (fun q ↦ tardiness (τ q) u) :=
  ⟨hlu, fun _ ↦ earliness_nonneg _ _, fun _ ↦ tardiness_nonneg _ _,
    fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _⟩

/-- On hinge auxiliaries, `saaPrimalObj` equals `saaWindowCost`. -/
theorem saaPrimalObj_hinge_eq {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) (l u : ℝ) :
    saaPrimalObj w l u (fun q ↦ earliness (τ q) l) (fun q ↦ tardiness (τ q) u) =
      saaWindowCost τ w l u := by
  rw [saaPrimalObj_def, saaWindowCost_def, windowCost_def, saaEarliness_def, saaTardiness_def]; ring

/-- Any primal feasible `(l, u, v₁, v₂)` satisfies `saaWindowCost τ w l u ≤ saaPrimalObj`. -/
theorem saaWindowCost_le_saaPrimalObj {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} (hf : IsSAAPrimalFeasible τ l u v₁ v₂) :
    saaWindowCost τ w l u ≤ saaPrimalObj w l u v₁ v₂ := by
  rw [← saaPrimalObj_hinge_eq, saaPrimalObj_def, saaPrimalObj_def]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun q _ ↦ max_le (hf.2.2.2.1 q) (hf.2.1 q))
    (div_nonneg w.aL_nonneg (Nat.cast_nonneg Q))))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ max_le (hf.2.2.2.2 q) (hf.2.2.1 q))
      (div_nonneg w.aU_nonneg (Nat.cast_nonneg Q)))

/-- Minimizing `saaWindowCost` over `IsWindowFeasible` equals hinge-lift `IsSAAPrimalOptimal`. -/
theorem isSAAPrimalOptimal_hinge_iff {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights} {l u : ℝ} :
    IsSAAPrimalOptimal τ w l u (fun q ↦ earliness (τ q) l) (fun q ↦ tardiness (τ q) u) ↔
      IsWindowFeasible l u ∧
        ∀ l' u', IsWindowFeasible l' u' → saaWindowCost τ w l u ≤ saaWindowCost τ w l' u' := by
  refine ⟨fun ⟨hf, ho⟩ ↦ ⟨hf.1, fun l' u' hlu' ↦ ?_⟩, fun ⟨hlu, ho⟩ ↦
    ⟨isSAAPrimalFeasible_hinge τ hlu, fun l' u' v₁' v₂' hf' ↦ ?_⟩⟩
  · simpa [saaPrimalObj_hinge_eq] using ho l' u' _ _ (isSAAPrimalFeasible_hinge τ hlu')
  · rw [saaPrimalObj_hinge_eq]; exact (ho l' u' hf'.1).trans (saaWindowCost_le_saaPrimalObj hf')

/-- Equivalence of the linearized SAA LP minimum and the `saaWindowCost` minimum. -/
theorem saaPrimal_equiv_saaWindowCost {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) :
    sInf {z | ∃ l u v₁ v₂, IsSAAPrimalFeasible τ l u v₁ v₂ ∧ z = saaPrimalObj w l u v₁ v₂} =
      sInf {z | ∃ l u, IsWindowFeasible l u ∧ z = saaWindowCost τ w l u} := by
  let S₁ := {z | ∃ l u v₁ v₂, IsSAAPrimalFeasible τ l u v₁ v₂ ∧ z = saaPrimalObj w l u v₁ v₂}
  let S₂ := {z | ∃ l u, IsWindowFeasible l u ∧ z = saaWindowCost τ w l u}
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨_, _, _, _, hf, rfl⟩; exact saaPrimalObj_nonneg hf⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨_, _, hlu, rfl⟩; exact saaWindowCost_nonneg hlu⟩
  refine le_antisymm (le_csInf ⟨_, 0, 0, ⟨le_rfl, le_rfl⟩, rfl⟩ ?_)
    (le_csInf ⟨_, 0, 0, _, _, isSAAPrimalFeasible_hinge τ ⟨le_rfl, le_rfl⟩, rfl⟩ ?_)
  · rintro _ ⟨l, u, hlu, rfl⟩
    exact csInf_le hbdd₁ ⟨l, u, _, _, isSAAPrimalFeasible_hinge τ hlu,
      (saaPrimalObj_hinge_eq τ w l u).symm⟩
  · rintro _ ⟨l, u, v₁, v₂, hf, rfl⟩
    exact (csInf_le hbdd₂ ⟨l, u, hf.1, rfl⟩).trans (saaWindowCost_le_saaPrimalObj hf)

/-- Variable index type `Fin 2 ⊕ (Fin Q ⊕ Fin Q)` representing `(l, u, v₁, v₂)`. -/
abbrev SAAPrimalVar (Q : ℕ) : Type := Fin 2 ⊕ (Fin Q ⊕ Fin Q)
/-- Constraint row index type `(Fin Q ⊕ Fin Q) ⊕ Unit` for the SAA LP. -/
abbrev SAAConstraintIdx (Q : ℕ) : Type := (Fin Q ⊕ Fin Q) ⊕ Unit

/-- Constraint matrix for the inequality-form SAA LP `A *ᵥ x ≥ b, x ≥ 0`. -/
@[expose] noncomputable def saaLPA (Q : ℕ) : Matrix (SAAConstraintIdx Q) (SAAPrimalVar Q) ℝ :=
  Matrix.of fun r j ↦ match r, j with
    | .inl (.inl _), .inl i => if i = 0 then -1 else 0
    | .inl (.inl q), .inr (.inl q') => if q = q' then 1 else 0
    | .inl (.inr _), .inl i => if i = 1 then 1 else 0
    | .inl (.inr q), .inr (.inr q') => if q = q' then 1 else 0
    | .inr (), .inl i => if i = 0 then -1 else 1
    | _, _ => 0

/-- Right-hand side vector for the inequality-form SAA LP. -/
@[expose] noncomputable def saaLPb {Q : ℕ} (τ : Fin Q → ℝ) : SAAConstraintIdx Q → ℝ
  | .inl (.inl q) => -τ q | .inl (.inr q) => τ q | .inr () => 0

/-- Objective cost vector for the inequality-form SAA LP. -/
@[expose] noncomputable def saaLPc (Q : ℕ) (w : TimeWindowWeights) : SAAPrimalVar Q → ℝ
  | .inl i => if i = 0 then -w.aW else w.aW
  | .inr (.inl _) => w.aL / (Q : ℝ) | .inr (.inr _) => w.aU / (Q : ℝ)

/-- Pack `(l, u, v₁, v₂)` into a vector over `SAAPrimalVar Q`. -/
@[expose] def packSAAPrimal {Q : ℕ} (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) : SAAPrimalVar Q → ℝ
  | .inl i => if i = 0 then l else u | .inr (.inl q) => v₁ q | .inr (.inr q) => v₂ q

/-- Pack `(ρ₁, ρ₂, μ)` into a dual vector over `SAAConstraintIdx Q`. -/
@[expose] def packSAADual {Q : ℕ} (ρ₁ ρ₂ : Fin Q → ℝ) (μ : ℝ) : SAAConstraintIdx Q → ℝ
  | .inl (.inl q) => ρ₁ q | .inl (.inr q) => ρ₂ q | .inr () => μ

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- Every vector over `SAAPrimalVar Q` equals `packSAAPrimal` of its coordinates. -/
lemma eq_packSAAPrimal {Q : ℕ} (x : SAAPrimalVar Q → ℝ) :
    x = packSAAPrimal (x (.inl 0)) (x (.inl 1))
      (fun q ↦ x (.inr (.inl q))) (fun q ↦ x (.inr (.inr q))) := by
  ext (i | (q | q)); · fin_cases i <;> rfl
  · rfl
  · rfl

/-- Explicit evaluation of `saaLPA Q *ᵥ packSAAPrimal l u v₁ v₂`. -/
lemma saaLP_mulVec {Q : ℕ} (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    (∀ q, (saaLPA Q *ᵥ packSAAPrimal l u v₁ v₂) (.inl (.inl q)) = v₁ q - l) ∧
    (∀ q, (saaLPA Q *ᵥ packSAAPrimal l u v₁ v₂) (.inl (.inr q)) = u + v₂ q) ∧
    (saaLPA Q *ᵥ packSAAPrimal l u v₁ v₂) (.inr ()) = u - l := by
  classical
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, ?_⟩ <;>
    simp [saaLPA, packSAAPrimal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, ite_mul, sub_eq_add_neg, add_comm]

/-- Explicit evaluation of `(saaLPA Q)ᵀ *ᵥ packSAADual ρ₁ ρ₂ μ`. -/
lemma saaLP_transpose_mulVec {Q : ℕ} (ρ₁ ρ₂ : Fin Q → ℝ) (μ : ℝ) :
    ((saaLPA Q)ᵀ *ᵥ packSAADual ρ₁ ρ₂ μ) (.inl 0) = -(∑ q : Fin Q, ρ₁ q) - μ ∧
    ((saaLPA Q)ᵀ *ᵥ packSAADual ρ₁ ρ₂ μ) (.inl 1) = (∑ q : Fin Q, ρ₂ q) + μ ∧
    (∀ q, ((saaLPA Q)ᵀ *ᵥ packSAADual ρ₁ ρ₂ μ) (.inr (.inl q)) = ρ₁ q) ∧
    (∀ q, ((saaLPA Q)ᵀ *ᵥ packSAADual ρ₁ ρ₂ μ) (.inr (.inr q)) = ρ₂ q) := by
  classical
  refine ⟨?_, ?_, fun q ↦ ?_, fun q ↦ ?_⟩ <;>
    simp [saaLPA, packSAADual, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      sum_neg_distrib, ite_mul, sub_eq_add_neg]

/-- The packed primal objective equals `saaPrimalObj`. -/
lemma saaLP_c_dotProduct {Q : ℕ} (w : TimeWindowWeights) (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    saaLPc Q w ⬝ᵥ packSAAPrimal l u v₁ v₂ = saaPrimalObj w l u v₁ v₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, saaLPc, packSAAPrimal,
    saaPrimalObj_def, ↓reduceIte, fin2_one_ne_zero, ← mul_sum]; ring

/-- Equivalence between `LinearProgramming.IsIneqPrimalFeasible` and `IsSAAPrimalFeasible`. -/
theorem isIneqPrimalFeasible_packSAAPrimal_iff {Q : ℕ} {τ : Fin Q → ℝ}
    {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (saaLPA Q) (saaLPb τ) (packSAAPrimal l u v₁ v₂) ↔
      IsSAAPrimalFeasible τ l u v₁ v₂ := by
  obtain ⟨h1, h2, h3⟩ := saaLP_mulVec l u v₁ v₂
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isSAAPrimalFeasible_iff, isWindowFeasible_iff]
  refine ⟨fun ⟨hb, hx0⟩ ↦ ⟨⟨by simpa [packSAAPrimal] using hx0 (.inl 0),
      by have := hb (.inr ()); rw [h3] at this; simp only [saaLPb] at this; linarith⟩,
      fun q ↦ hx0 (.inr (.inl q)), fun q ↦ hx0 (.inr (.inr q)),
      fun q ↦ by
        have := hb (.inl (.inl q)); rw [h1 q] at this; simp only [saaLPb] at this; linarith,
      fun q ↦ by
        have := hb (.inl (.inr q)); rw [h2 q] at this; simp only [saaLPb] at this; linarith⟩,
    fun ⟨⟨hl0, hlu⟩, hv₁, hv₂, hc₁, hc₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro ((q | q) | ⟨⟩)
    · rw [h1 q]; simp only [saaLPb]; linarith [hc₁ q]
    · rw [h2 q]; simp only [saaLPb]; linarith [hc₂ q]
    · rw [h3]; simp only [saaLPb]; linarith
  · rintro (i | (q | q))
    · fin_cases i; exacts [by simpa [packSAAPrimal] using hl0,
        by simpa [packSAAPrimal] using hl0.trans hlu]
    · exact hv₁ q
    · exact hv₂ q

/-- Equivalence between `LinearProgramming.IsIneqPrimalOptimal` and `IsSAAPrimalOptimal`. -/
theorem isIneqPrimalOptimal_packSAAPrimal_iff {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal (saaLPA Q) (saaLPb τ) (saaLPc Q w)
        (packSAAPrimal l u v₁ v₂) ↔ IsSAAPrimalOptimal τ w l u v₁ v₂ := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff, isSAAPrimalOptimal_iff,
    isIneqPrimalFeasible_packSAAPrimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h l' u' v₁' v₂' hf' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · simpa [saaLP_c_dotProduct] using
      h (packSAAPrimal l' u' v₁' v₂') (isIneqPrimalFeasible_packSAAPrimal_iff.mpr hf')
  · rw [eq_packSAAPrimal x'] at hx' ⊢; rw [saaLP_c_dotProduct, saaLP_c_dotProduct]
    exact h _ _ _ _ (isIneqPrimalFeasible_packSAAPrimal_iff.mp hx')

end SAACostAndLP

/-! ### Section 2: Dual LP, Critical Sample Indices, and Closed-Form Optimality -/

section DualAndProp3

/-- Dual feasibility for the SAA LP dual. -/
@[expose] def IsSAADualFeasible (Q : ℕ) (w : TimeWindowWeights) (ρ₁ ρ₂ : Fin Q → ℝ) : Prop :=
  w.aW ≤ (∑ q : Fin Q, ρ₁ q) ∧ (∑ q : Fin Q, ρ₂ q) ≤ w.aW ∧
    (∀ q, 0 ≤ ρ₁ q ∧ ρ₁ q ≤ w.aL / (Q : ℝ)) ∧ (∀ q, 0 ≤ ρ₂ q ∧ ρ₂ q ≤ w.aU / (Q : ℝ))
/-- Definitional unfolding of `IsSAADualFeasible`. -/
lemma isSAADualFeasible_def (Q : ℕ) (w : TimeWindowWeights) (ρ₁ ρ₂ : Fin Q → ℝ) :
    IsSAADualFeasible Q w ρ₁ ρ₂ = (w.aW ≤ (∑ q : Fin Q, ρ₁ q) ∧ (∑ q : Fin Q, ρ₂ q) ≤ w.aW ∧
      (∀ q, 0 ≤ ρ₁ q ∧ ρ₁ q ≤ w.aL / (Q : ℝ)) ∧
      (∀ q, 0 ≤ ρ₂ q ∧ ρ₂ q ≤ w.aU / (Q : ℝ))) := rfl
/-- Characterization of `IsSAADualFeasible`. -/
@[simp, grind =] lemma isSAADualFeasible_iff {Q : ℕ} {w : TimeWindowWeights} {ρ₁ ρ₂ : Fin Q → ℝ} :
    IsSAADualFeasible Q w ρ₁ ρ₂ ↔ w.aW ≤ (∑ q : Fin Q, ρ₁ q) ∧ (∑ q : Fin Q, ρ₂ q) ≤ w.aW ∧
      (∀ q, 0 ≤ ρ₁ q ∧ ρ₁ q ≤ w.aL / (Q : ℝ)) ∧
      (∀ q, 0 ≤ ρ₂ q ∧ ρ₂ q ≤ w.aU / (Q : ℝ)) := .rfl

/-- Objective function of the SAA dual LP. -/
@[expose] noncomputable def saaDualObj {Q : ℕ} (τ ρ₁ ρ₂ : Fin Q → ℝ) : ℝ :=
  ∑ q : Fin Q, τ q * (ρ₂ q - ρ₁ q)
/-- Definitional unfolding of `saaDualObj`. -/
lemma saaDualObj_def {Q : ℕ} (τ ρ₁ ρ₂ : Fin Q → ℝ) :
    saaDualObj τ ρ₁ ρ₂ = ∑ q : Fin Q, τ q * (ρ₂ q - ρ₁ q) := rfl

/-- Dual optimality of `(ρ₁, ρ₂)` for the SAA dual LP. -/
@[expose] def IsSAADualOptimal {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) (ρ₁ ρ₂ : Fin Q → ℝ) :
    Prop :=
  IsSAADualFeasible Q w ρ₁ ρ₂ ∧
    ∀ ρ₁' ρ₂', IsSAADualFeasible Q w ρ₁' ρ₂' → saaDualObj τ ρ₁' ρ₂' ≤ saaDualObj τ ρ₁ ρ₂
/-- Definitional unfolding of `IsSAADualOptimal`. -/
lemma isSAADualOptimal_def {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) (ρ₁ ρ₂ : Fin Q → ℝ) :
    IsSAADualOptimal τ w ρ₁ ρ₂ = (IsSAADualFeasible Q w ρ₁ ρ₂ ∧
      ∀ ρ₁' ρ₂', IsSAADualFeasible Q w ρ₁' ρ₂' → saaDualObj τ ρ₁' ρ₂' ≤ saaDualObj τ ρ₁ ρ₂) :=
  rfl
/-- Characterization of `IsSAADualOptimal`. -/
@[simp, grind =] lemma isSAADualOptimal_iff {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {ρ₁ ρ₂ : Fin Q → ℝ} : IsSAADualOptimal τ w ρ₁ ρ₂ ↔ IsSAADualFeasible Q w ρ₁ ρ₂ ∧
      ∀ ρ₁' ρ₂', IsSAADualFeasible Q w ρ₁' ρ₂' → saaDualObj τ ρ₁' ρ₂' ≤ saaDualObj τ ρ₁ ρ₂ :=
  .rfl

/-- The packed dual objective equals `saaDualObj` for any multiplier `μ` on `l ≤ u`. -/
lemma saaLP_b_dotProduct {Q : ℕ} (τ ρ₁ ρ₂ : Fin Q → ℝ) (μ : ℝ) :
    saaLPb τ ⬝ᵥ packSAADual ρ₁ ρ₂ μ = saaDualObj τ ρ₁ ρ₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, saaLPb, packSAADual,
    saaDualObj_def, zero_mul, add_zero, neg_mul, mul_sub, sum_sub_distrib, sum_neg_distrib]; ring

/-- Equivalence between `LinearProgramming.IsIneqDualFeasible` with `μ = 0` and
`IsSAADualFeasible`. -/
theorem isIneqDualFeasible_packSAADual_zero_iff {Q : ℕ} {w : TimeWindowWeights}
    {ρ₁ ρ₂ : Fin Q → ℝ} :
    LinearProgramming.IsIneqDualFeasible (saaLPA Q) (saaLPc Q w) (packSAADual ρ₁ ρ₂ 0) ↔
      IsSAADualFeasible Q w ρ₁ ρ₂ := by
  obtain ⟨h0, h1, h2, h3⟩ := saaLP_transpose_mulVec ρ₁ ρ₂ 0
  rw [LinearProgramming.isIneqDualFeasible_iff, isSAADualFeasible_iff]
  refine ⟨fun ⟨hc, hy0⟩ ↦ ⟨
      by have := hc (.inl 0); rw [h0] at this; simp [saaLPc] at this; linarith,
      by have := hc (.inl 1); rw [h1] at this; simp [saaLPc] at this; linarith,
      fun q ↦ ⟨hy0 (.inl (.inl q)), by have hq := hc (.inr (.inl q)); rwa [h2 q] at hq⟩,
      fun q ↦ ⟨hy0 (.inl (.inr q)), by have hq := hc (.inr (.inr q)); rwa [h3 q] at hq⟩⟩,
    fun ⟨hs1, hs2, hr1, hr2⟩ ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [Sum.forall, Sum.forall, Fin.forall_fin_two]
    exact ⟨⟨by rw [h0]; simp [saaLPc]; linarith, by rw [h1]; simp [saaLPc]; linarith⟩,
      ⟨fun q ↦ by rw [h2 q]; exact (hr1 q).2, fun q ↦ by rw [h3 q]; exact (hr2 q).2⟩⟩
  · rcases i with ((q | q) | ⟨⟩); exacts [(hr1 q).1, (hr2 q).1, le_rfl]

/-- `IsIneqDualOptimal` at `packSAADual ρ₁ ρ₂ 0` implies `IsSAADualOptimal`. -/
theorem isSAADualOptimal_of_isIneqDualOptimal {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {ρ₁ ρ₂ : Fin Q → ℝ}
    (hopt : LinearProgramming.IsIneqDualOptimal (saaLPA Q) (saaLPb τ) (saaLPc Q w)
      (packSAADual ρ₁ ρ₂ 0)) : IsSAADualOptimal τ w ρ₁ ρ₂ :=
  ⟨isIneqDualFeasible_packSAADual_zero_iff.mp hopt.isIneqDualFeasible, fun _ _ hf' ↦ by
    simpa [saaLP_b_dotProduct] using
      hopt.dotProduct_le (isIneqDualFeasible_packSAADual_zero_iff.mpr hf')⟩

/-- Weak duality for the SAA LP via `LinearProgramming.ineq_weak_duality`. -/
theorem saaDual_le_saaPrimal {Q : ℕ} {τ : Fin Q → ℝ} {w : TimeWindowWeights}
    {l u : ℝ} {v₁ v₂ ρ₁ ρ₂ : Fin Q → ℝ}
    (hp : IsSAAPrimalFeasible τ l u v₁ v₂) (hd : IsSAADualFeasible Q w ρ₁ ρ₂) :
    saaDualObj τ ρ₁ ρ₂ ≤ saaPrimalObj w l u v₁ v₂ := by
  simpa [saaLP_b_dotProduct, saaLP_c_dotProduct] using
    LinearProgramming.ineq_weak_duality (isIneqPrimalFeasible_packSAAPrimal_iff.mpr hp)
      (isIneqDualFeasible_packSAADual_zero_iff.mpr hd)

/-- Unconditional existence of an optimal SAA primal solution via LP strong duality. -/
theorem exists_isSAAPrimalOptimal {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) :
    ∃ l u v₁ v₂, IsSAAPrimalOptimal τ w l u v₁ v₂ := by
  have hfeas : ∃ x, LinearProgramming.IsIneqPrimalFeasible (saaLPA Q) (saaLPb τ) x :=
    ⟨_, isIneqPrimalFeasible_packSAAPrimal_iff.mpr (isSAAPrimalFeasible_hinge τ ⟨le_rfl, le_rfl⟩)⟩
  have hbdd : BddBelow ((saaLPc Q w ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible (saaLPA Q) (saaLPb τ) x}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rw [eq_packSAAPrimal x] at hx ⊢; dsimp only; rw [saaLP_c_dotProduct]
    exact saaPrimalObj_nonneg (isIneqPrimalFeasible_packSAAPrimal_iff.mp hx)
  obtain ⟨x, _, hx_opt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  refine ⟨x (.inl 0), x (.inl 1), fun q ↦ x (.inr (.inl q)), fun q ↦ x (.inr (.inr q)), ?_⟩
  rwa [← isIneqPrimalOptimal_packSAAPrimal_iff, ← eq_packSAAPrimal x]

/-- When `ratioSum ≤ 1`, the width weight is strictly less than the earliness weight. -/
theorem TimeWindowWeights.aW_lt_aL {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) : w.aW < w.aL :=
  (div_lt_one w.aL_pos).mp (by
    rw [TimeWindowWeights.ratioSum_def] at hw; linarith [div_pos w.aW_pos w.aU_pos])

/-- When `ratioSum ≤ 1`, the width weight is strictly less than the tardiness weight. -/
theorem TimeWindowWeights.aW_lt_aU {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) : w.aW < w.aU :=
  (div_lt_one w.aU_pos).mp (by
    rw [TimeWindowWeights.ratioSum_def] at hw; linarith [div_pos w.aW_pos w.aL_pos])

private lemma ceil_ratio_spec {Q : ℕ} (hQ : 0 < Q) {aW a : ℝ} (haW : 0 < aW) (ha : 0 < a)
    (hlt : aW < a) :
    let c := Nat.ceil ((Q : ℝ) * (aW / a))
    0 < c ∧ c ≤ Q ∧ ((c - 1 : ℕ) : ℝ) / Q * a < aW ∧ aW ≤ (c : ℝ) / Q * a := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hpos : 0 < Nat.ceil ((Q : ℝ) * (aW / a)) :=
    Nat.ceil_pos.mpr (mul_pos hQ_pos (div_pos haW ha))
  have hle : Nat.ceil ((Q : ℝ) * (aW / a)) ≤ Q :=
    Nat.ceil_le.mpr (by have := (div_lt_one ha).mpr hlt; nlinarith)
  have h1 : ((Nat.ceil ((Q : ℝ) * (aW / a)) - 1 : ℕ) : ℝ) < (Q : ℝ) * (aW / a) := by
    rw [← Nat.lt_ceil]; omega
  refine ⟨hpos, hle, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hQ_pos]
    calc ((Nat.ceil ((Q : ℝ) * (aW / a)) - 1 : ℕ) : ℝ) * a
        < (Q : ℝ) * (aW / a) * a := mul_lt_mul_of_pos_right h1 ha
      _ = aW * Q := by field_simp [ha.ne']
  · rw [div_mul_eq_mul_div, le_div_iff₀ hQ_pos]
    calc aW * Q = (Q : ℝ) * (aW / a) * a := by field_simp [ha.ne']
      _ ≤ (Nat.ceil ((Q : ℝ) * (aW / a)) : ℝ) * a :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) ha.le

private lemma unique_interval_nat {a b Q : ℕ} {c w : ℝ} (hQ : 0 < Q) (hc : 0 ≤ c)
    (ha1 : (a : ℝ) / Q * c < w) (ha2 : w ≤ ((a + 1 : ℕ) : ℝ) / Q * c)
    (hb1 : (b : ℝ) / Q * c < w) (hb2 : w ≤ ((b + 1 : ℕ) : ℝ) / Q * c) : a = b := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h1 : a < b + 1 := Nat.cast_lt.mp
    ((div_lt_div_iff_of_pos_right hQ_pos).mp (lt_of_mul_lt_mul_right (ha1.trans_le hb2) hc))
  have h2 : b < a + 1 := Nat.cast_lt.mp
    ((div_lt_div_iff_of_pos_right hQ_pos).mp (lt_of_mul_lt_mul_right (hb1.trans_le ha2) hc))
  omega

/-- Lower critical sample index `P₁` (0-indexed in `Fin Q`). -/
@[expose] noncomputable def critIdx1 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) : Fin Q :=
  ⟨Nat.ceil ((Q : ℝ) * (w.aW / w.aL)) - 1, by
    have hpos : 0 < Nat.ceil ((Q : ℝ) * (w.aW / w.aL)) :=
      Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hQ) (div_pos w.aW_pos w.aL_pos))
    have hle : Nat.ceil ((Q : ℝ) * (w.aW / w.aL)) ≤ Q := Nat.ceil_le.mpr (by
      have := (div_lt_one w.aL_pos).mpr (TimeWindowWeights.aW_lt_aL hw); nlinarith)
    omega⟩

/-- Upper critical sample index `P₂` (0-indexed in `Fin Q`). -/
@[expose] noncomputable def critIdx2 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) : Fin Q :=
  ⟨Q - Nat.ceil ((Q : ℝ) * (w.aW / w.aU)), by
    have hpos : 0 < Nat.ceil ((Q : ℝ) * (w.aW / w.aU)) :=
      Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hQ) (div_pos w.aW_pos w.aU_pos))
    have hle : Nat.ceil ((Q : ℝ) * (w.aW / w.aU)) ≤ Q := Nat.ceil_le.mpr (by
      have := (div_lt_one w.aU_pos).mpr (TimeWindowWeights.aW_lt_aU hw); nlinarith)
    omega⟩

/-- Defining inequalities for `critIdx1`. -/
theorem critIdx1_spec (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1) :
    ((critIdx1 Q w hQ hw).val : ℝ) / Q * w.aL < w.aW ∧
      w.aW ≤ (((critIdx1 Q w hQ hw).val + 1 : ℕ) : ℝ) / Q * w.aL := by
  have h := ceil_ratio_spec hQ w.aW_pos w.aL_pos (TimeWindowWeights.aW_lt_aL hw)
  have hsucc : (critIdx1 Q w hQ hw).val + 1 = Nat.ceil ((Q : ℝ) * (w.aW / w.aL)) := by
    change (Nat.ceil _ - 1) + 1 = _; omega
  exact ⟨h.2.2.1, by simpa [hsucc] using h.2.2.2⟩

/-- Uniqueness of the index satisfying the defining inequalities of `critIdx1`. -/
theorem critIdx1_unique {Q : ℕ} {w : TimeWindowWeights} (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    {p : Fin Q} (hp : (p.val : ℝ) / Q * w.aL < w.aW ∧ w.aW ≤ ((p.val + 1 : ℕ) : ℝ) / Q * w.aL) :
    p = critIdx1 Q w hQ hw :=
  Fin.ext (unique_interval_nat hQ w.aL_nonneg hp.1 hp.2 (critIdx1_spec Q w hQ hw).1
    (critIdx1_spec Q w hQ hw).2)

/-- Defining inequalities for `critIdx2`. -/
theorem critIdx2_spec (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1) :
    ((Q - 1 - (critIdx2 Q w hQ hw).val : ℕ) : ℝ) / Q * w.aU < w.aW ∧
      w.aW ≤ ((Q - (critIdx2 Q w hQ hw).val : ℕ) : ℝ) / Q * w.aU := by
  have h := ceil_ratio_spec hQ w.aW_pos w.aU_pos (TimeWindowWeights.aW_lt_aU hw)
  have hr1 : Q - 1 - (critIdx2 Q w hQ hw).val = Nat.ceil ((Q : ℝ) * (w.aW / w.aU)) - 1 := by
    change Q - 1 - (Q - Nat.ceil _) = _; omega
  have hr2 : Q - (critIdx2 Q w hQ hw).val = Nat.ceil ((Q : ℝ) * (w.aW / w.aU)) := by
    change Q - (Q - Nat.ceil _) = _; omega
  rw [hr1, hr2]; exact h.2.2

/-- Uniqueness of the index satisfying the defining inequalities of `critIdx2`. -/
theorem critIdx2_unique {Q : ℕ} {w : TimeWindowWeights} (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    {p : Fin Q} (hp : ((Q - 1 - p.val : ℕ) : ℝ) / Q * w.aU < w.aW ∧
      w.aW ≤ ((Q - p.val : ℕ) : ℝ) / Q * w.aU) : p = critIdx2 Q w hQ hw := by
  have h0 := critIdx2_spec Q w hQ hw
  have hp2 : Q - p.val = (Q - 1 - p.val) + 1 := by have := p.isLt; omega
  have h02 : Q - (critIdx2 Q w hQ hw).val = (Q - 1 - (critIdx2 Q w hQ hw).val) + 1 := by
    have := (critIdx2 Q w hQ hw).isLt; omega
  have heq := unique_interval_nat hQ w.aU_nonneg hp.1 (hp2 ▸ hp.2) h0.1 (h02 ▸ h0.2)
  have := p.isLt; have := (critIdx2 Q w hQ hw).isLt; exact Fin.ext (by omega)

/-- Empirical early-violation rate bound `(P₁ - 1) / Q < a_w / a_ℓ`. -/
theorem critIdx1_violation_rate_lt (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) : ((critIdx1 Q w hQ hw).val : ℝ) / Q < w.aW / w.aL :=
  (lt_div_iff₀ w.aL_pos).mpr (critIdx1_spec Q w hQ hw).1

/-- Empirical late-violation rate bound `(Q - P₂) / Q < a_w / a_u`. -/
theorem critIdx2_violation_rate_lt (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) : ((Q - 1 - (critIdx2 Q w hQ hw).val : ℕ) : ℝ) / Q < w.aW / w.aU :=
  (lt_div_iff₀ w.aU_pos).mpr (critIdx2_spec Q w hQ hw).1

/-- Ordering `critIdx1 ≤ critIdx2` whenever `w.ratioSum ≤ 1`. -/
theorem critIdx1_le_critIdx2 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) : critIdx1 Q w hQ hw ≤ critIdx2 Q w hQ hw := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hb1 : ((critIdx1 Q w hQ hw).val : ℝ) < (Q : ℝ) * (w.aW / w.aL) := by
    simpa [div_lt_iff₀ hQ_pos, mul_comm] using critIdx1_violation_rate_lt Q w hQ hw
  have hb2 : ((Q - 1 - (critIdx2 Q w hQ hw).val : ℕ) : ℝ) < (Q : ℝ) * (w.aW / w.aU) := by
    simpa [div_lt_iff₀ hQ_pos, mul_comm] using critIdx2_violation_rate_lt Q w hQ hw
  have hsum : (critIdx1 Q w hQ hw).val + (Q - 1 - (critIdx2 Q w hQ hw).val) < Q := by
    rw [← @Nat.cast_lt ℝ]; push_cast
    calc ((critIdx1 Q w hQ hw).val : ℝ) + ((Q - 1 - (critIdx2 Q w hQ hw).val : ℕ) : ℝ)
        < (Q : ℝ) * (w.aW / w.aL) + (Q : ℝ) * (w.aW / w.aU) := add_lt_add hb1 hb2
      _ = (Q : ℝ) * w.ratioSum := by rw [TimeWindowWeights.ratioSum_def]; ring
      _ ≤ (Q : ℝ) := by nlinarith [hw]
  have := (critIdx2 Q w hQ hw).isLt; exact Fin.le_def.mpr (by omega)

/-- Closed-form optimal lower bound `τ(P₁)` for sorted arrival times. -/
@[expose] noncomputable def saaOptLower (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) (τ : Fin Q → ℝ) : ℝ := τ (critIdx1 Q w hQ hw)
/-- Definitional unfolding of `saaOptLower`. -/
lemma saaOptLower_def (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (τ : Fin Q → ℝ) : saaOptLower Q w hQ hw τ = τ (critIdx1 Q w hQ hw) := rfl
/-- Closed-form optimal upper bound `τ(P₂)` for sorted arrival times. -/
@[expose] noncomputable def saaOptUpper (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) (τ : Fin Q → ℝ) : ℝ := τ (critIdx2 Q w hQ hw)
/-- Definitional unfolding of `saaOptUpper`. -/
lemma saaOptUpper_def (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (τ : Fin Q → ℝ) : saaOptUpper Q w hQ hw τ = τ (critIdx2 Q w hQ hw) := rfl

/-- Closed-form optimal early-violation slack `v₁` for sorted arrival times. -/
@[expose] noncomputable def saaOptV1 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) (τ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  if q < critIdx1 Q w hQ hw then τ (critIdx1 Q w hQ hw) - τ q else 0
/-- Definitional unfolding of `saaOptV1`. -/
lemma saaOptV1_def (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (τ : Fin Q → ℝ) (q : Fin Q) :
    saaOptV1 Q w hQ hw τ q =
      if q < critIdx1 Q w hQ hw then τ (critIdx1 Q w hQ hw) - τ q else 0 := rfl

/-- Closed-form optimal late-violation slack `v₂` for sorted arrival times. -/
@[expose] noncomputable def saaOptV2 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) (τ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  if critIdx2 Q w hQ hw < q then τ q - τ (critIdx2 Q w hQ hw) else 0
/-- Definitional unfolding of `saaOptV2`. -/
lemma saaOptV2_def (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (τ : Fin Q → ℝ) (q : Fin Q) :
    saaOptV2 Q w hQ hw τ q =
      if critIdx2 Q w hQ hw < q then τ q - τ (critIdx2 Q w hQ hw) else 0 := rfl

/-- Closed-form optimal dual multiplier `ρ₁` for sorted arrival times. -/
@[expose] noncomputable def saaOptRho1 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) (q : Fin Q) : ℝ :=
  if q < critIdx1 Q w hQ hw then w.aL / (Q : ℝ)
  else if q = critIdx1 Q w hQ hw then w.aW - ((critIdx1 Q w hQ hw).val : ℝ) * (w.aL / (Q : ℝ))
  else 0
/-- Definitional unfolding of `saaOptRho1`. -/
lemma saaOptRho1_def (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (q : Fin Q) :
    saaOptRho1 Q w hQ hw q =
      if q < critIdx1 Q w hQ hw then w.aL / (Q : ℝ)
      else if q = critIdx1 Q w hQ hw then w.aW - ((critIdx1 Q w hQ hw).val : ℝ) * (w.aL / (Q : ℝ))
      else 0 := rfl

/-- Closed-form optimal dual multiplier `ρ₂` for sorted arrival times. -/
@[expose] noncomputable def saaOptRho2 (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q)
    (hw : w.ratioSum ≤ 1) (q : Fin Q) : ℝ :=
  if critIdx2 Q w hQ hw < q then w.aU / (Q : ℝ)
  else if q = critIdx2 Q w hQ hw then
    w.aW - ((Q - 1 - (critIdx2 Q w hQ hw).val : ℕ) : ℝ) * (w.aU / (Q : ℝ))
  else 0
/-- Definitional unfolding of `saaOptRho2`. -/
lemma saaOptRho2_def (Q : ℕ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (q : Fin Q) :
    saaOptRho2 Q w hQ hw q =
      if critIdx2 Q w hQ hw < q then w.aU / (Q : ℝ)
      else if q = critIdx2 Q w hQ hw then
        w.aW - ((Q - 1 - (critIdx2 Q w hQ hw).val : ℕ) : ℝ) * (w.aU / (Q : ℝ))
      else 0 := rfl

private lemma sum_saaOptRho1 {Q : ℕ} {w : TimeWindowWeights} (hQ : 0 < Q) (hw : w.ratioSum ≤ 1) :
    ∑ q : Fin Q, saaOptRho1 Q w hQ hw q = w.aW := by
  classical
  let p₁ := critIdx1 Q w hQ hw; let c₁ := w.aL / (Q : ℝ); let b₁ := w.aW - (p₁.val : ℝ) * c₁
  have hsplit : ∀ q : Fin Q, saaOptRho1 Q w hQ hw q =
      (if q < p₁ then c₁ else 0) + (if q = p₁ then b₁ else 0) := fun q ↦ by
    simp only [saaOptRho1, p₁, c₁, b₁]
    by_cases hlt : q < critIdx1 Q w hQ hw
    · simp [hlt, ne_of_lt hlt]
    · by_cases heq : q = critIdx1 Q w hQ hw <;> simp [hlt, heq]
  simp_rw [hsplit, sum_add_distrib, sum_ite_eq']; simp only [mem_univ, ↓reduceIte, ← sum_filter]
  rw [show (univ.filter fun q ↦ q < p₁) = Iio p₁ by ext; simp, sum_const, Fin.card_Iio,
    nsmul_eq_mul]; simp [b₁]

private lemma sum_saaOptRho2 {Q : ℕ} {w : TimeWindowWeights} (hQ : 0 < Q) (hw : w.ratioSum ≤ 1) :
    ∑ q : Fin Q, saaOptRho2 Q w hQ hw q = w.aW := by
  classical
  let p₂ := critIdx2 Q w hQ hw; let c₂ := w.aU / (Q : ℝ)
  let b₂ := w.aW - ((Q - 1 - p₂.val : ℕ) : ℝ) * c₂
  have hsplit : ∀ q : Fin Q, saaOptRho2 Q w hQ hw q =
      (if p₂ < q then c₂ else 0) + (if q = p₂ then b₂ else 0) := fun q ↦ by
    simp only [saaOptRho2, p₂, c₂, b₂]
    by_cases hgt : critIdx2 Q w hQ hw < q
    · simp [hgt, ne_of_gt hgt]
    · by_cases heq : q = critIdx2 Q w hQ hw <;> simp [hgt, heq]
  simp_rw [hsplit, sum_add_distrib, sum_ite_eq']; simp only [mem_univ, ↓reduceIte, ← sum_filter]
  rw [show (univ.filter fun q ↦ p₂ < q) = Ioi p₂ by ext; simp, sum_const, Fin.card_Ioi,
    nsmul_eq_mul]; simp [b₂]

/-- Primal feasibility of the closed-form SAA candidate for sorted arrival times. -/
theorem isSAAPrimalFeasible_saaOpt {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) {τ : Fin Q → ℝ} (hmono : Monotone τ)
    (hnonneg : 0 ≤ τ (critIdx1 Q w hQ hw)) :
    IsSAAPrimalFeasible τ (saaOptLower Q w hQ hw τ) (saaOptUpper Q w hQ hw τ)
      (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ) := by
  refine ⟨⟨hnonneg, hmono (critIdx1_le_critIdx2 Q w hQ hw)⟩, fun q ↦ ?_, fun q ↦ ?_,
    fun q ↦ ?_, fun q ↦ ?_⟩ <;> simp only [saaOptLower, saaOptUpper, saaOptV1, saaOptV2] <;>
    split_ifs with hq <;> first | exact le_rfl | exact sub_nonneg.mpr (hmono hq.le) |
      exact sub_nonpos.mpr (hmono (not_lt.mp hq))

private lemma rho_mid_bounds {Q k : ℕ} {aW a : ℝ} (h1 : (k : ℝ) / Q * a < aW)
    (h2 : aW ≤ ((k + 1 : ℕ) : ℝ) / Q * a) :
    0 ≤ aW - (k : ℝ) * (a / Q) ∧ aW - (k : ℝ) * (a / Q) ≤ a / Q := by
  push_cast at h2
  refine ⟨sub_nonneg.mpr (by linarith [show (k : ℝ) * (a / Q) = (k : ℝ) / Q * a by ring]), ?_⟩
  linarith [show ((k : ℝ) + 1) / Q * a = (k : ℝ) * (a / Q) + a / Q by ring]

/-- Dual feasibility of the closed-form multipliers `(saaOptRho1, saaOptRho2)`. -/
theorem isSAADualFeasible_saaOpt {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) :
    IsSAADualFeasible Q w (saaOptRho1 Q w hQ hw) (saaOptRho2 Q w hQ hw) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h1 := critIdx1_spec Q w hQ hw; have h2 := critIdx2_spec Q w hQ hw
  refine ⟨(sum_saaOptRho1 hQ hw).ge, (sum_saaOptRho2 hQ hw).le, fun q ↦ ?_, fun q ↦ ?_⟩
  · simp only [saaOptRho1]; split_ifs
    · exact ⟨div_nonneg w.aL_nonneg hQ_pos.le, le_rfl⟩
    · exact rho_mid_bounds h1.1 h1.2
    · exact ⟨le_rfl, div_nonneg w.aL_nonneg hQ_pos.le⟩
  · simp only [saaOptRho2]; split_ifs
    · exact ⟨div_nonneg w.aU_nonneg hQ_pos.le, le_rfl⟩
    · have hsub : Q - (critIdx2 Q w hQ hw).val = (Q - 1 - (critIdx2 Q w hQ hw).val) + 1 := by
        have := (critIdx2 Q w hQ hw).isLt; omega
      exact rho_mid_bounds h2.1 (hsub ▸ h2.2)
    · exact ⟨le_rfl, div_nonneg w.aU_nonneg hQ_pos.le⟩

private lemma saaOpt_cs {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1)
    {τ : Fin Q → ℝ} :
    let x := packSAAPrimal (saaOptLower Q w hQ hw τ) (saaOptUpper Q w hQ hw τ)
      (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ)
    let y := packSAADual (saaOptRho1 Q w hQ hw) (saaOptRho2 Q w hQ hw) 0
    (∀ j, LinearProgramming.dualSlack (saaLPA Q) (saaLPc Q w) y j * x j = 0) ∧
    (∀ i, ((saaLPA Q *ᵥ x) i - saaLPb τ i) * y i = 0) := by
  intro x y
  obtain ⟨ht0, ht1, ht2, ht3⟩ := saaLP_transpose_mulVec (saaOptRho1 Q w hQ hw)
    (saaOptRho2 Q w hQ hw) 0
  obtain ⟨hm1, hm2, _⟩ := saaLP_mulVec (saaOptLower Q w hQ hw τ) (saaOptUpper Q w hQ hw τ)
    (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ)
  refine ⟨?_, ?_⟩
  · rw [Sum.forall, Fin.forall_fin_two, Sum.forall]; refine ⟨⟨?_, ?_⟩, fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [LinearProgramming.dualSlack_apply, ht0]; simp [saaLPc, sum_saaOptRho1 hQ hw]
    · rw [LinearProgramming.dualSlack_apply, ht1]; simp [saaLPc, sum_saaOptRho2 hQ hw]
    · rw [LinearProgramming.dualSlack_apply, ht2 q]
      change (w.aL / (Q : ℝ) - saaOptRho1 Q w hQ hw q) * saaOptV1 Q w hQ hw τ q = 0
      simp only [saaOptRho1, saaOptV1]; split_ifs <;> ring
    · rw [LinearProgramming.dualSlack_apply, ht3 q]
      change (w.aU / (Q : ℝ) - saaOptRho2 Q w hQ hw q) * saaOptV2 Q w hQ hw τ q = 0
      simp only [saaOptRho2, saaOptV2]; split_ifs <;> ring
  · rintro ((q | q) | ⟨⟩)
    · rw [hm1 q]; change (saaOptV1 Q w hQ hw τ q - saaOptLower Q w hQ hw τ - (-τ q)) *
        saaOptRho1 Q w hQ hw q = 0
      simp only [saaOptV1, saaOptLower, saaOptRho1]; split_ifs <;> simp_all
    · rw [hm2 q]; change (saaOptUpper Q w hQ hw τ + saaOptV2 Q w hQ hw τ q - τ q) *
        saaOptRho2 Q w hQ hw q = 0
      simp only [saaOptUpper, saaOptV2, saaOptRho2]; split_ifs <;> simp_all
    · exact mul_zero _

/-- Zero duality gap between the closed-form primal and dual SAA solutions. -/
theorem saaPrimalObj_saaOpt_eq_saaDualObj {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) {τ : Fin Q → ℝ} (hmono : Monotone τ)
    (hnonneg : 0 ≤ τ (critIdx1 Q w hQ hw)) :
    saaPrimalObj w (saaOptLower Q w hQ hw τ) (saaOptUpper Q w hQ hw τ)
        (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ) =
      saaDualObj τ (saaOptRho1 Q w hQ hw) (saaOptRho2 Q w hQ hw) := by
  have hp := isIneqPrimalFeasible_packSAAPrimal_iff.mpr (isSAAPrimalFeasible_saaOpt hQ hw hmono
    hnonneg)
  have hd := isIneqDualFeasible_packSAADual_zero_iff.mpr (isSAADualFeasible_saaOpt hQ hw)
  simpa [saaLP_c_dotProduct, saaLP_b_dotProduct] using
    (LinearProgramming.ineq_complementary_slackness_iff hp hd).mpr (saaOpt_cs (τ := τ) hQ hw)

/-- Primal optimality of the closed-form SAA solution for sorted arrival times. -/
theorem isSAAPrimalOptimal_saaOpt {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) {τ : Fin Q → ℝ} (hmono : Monotone τ)
    (hnonneg : 0 ≤ τ (critIdx1 Q w hQ hw)) :
    IsSAAPrimalOptimal τ w (saaOptLower Q w hQ hw τ) (saaOptUpper Q w hQ hw τ)
      (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ) :=
  isIneqPrimalOptimal_packSAAPrimal_iff.mp
    (LinearProgramming.isIneqPrimalOptimal_of_complementary_slackness
      (isIneqPrimalFeasible_packSAAPrimal_iff.mpr (isSAAPrimalFeasible_saaOpt hQ hw hmono hnonneg))
      (isIneqDualFeasible_packSAADual_zero_iff.mpr (isSAADualFeasible_saaOpt hQ hw))
      (saaOpt_cs (τ := τ) hQ hw).1 (saaOpt_cs (τ := τ) hQ hw).2)

/-- Dual optimality of the closed-form SAA multipliers for sorted arrival times. -/
theorem isSAADualOptimal_saaOpt {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) {τ : Fin Q → ℝ} (hmono : Monotone τ)
    (hnonneg : 0 ≤ τ (critIdx1 Q w hQ hw)) :
    IsSAADualOptimal τ w (saaOptRho1 Q w hQ hw) (saaOptRho2 Q w hQ hw) :=
  isSAADualOptimal_of_isIneqDualOptimal
    (LinearProgramming.isIneqDualOptimal_of_complementary_slackness
      (isIneqPrimalFeasible_packSAAPrimal_iff.mpr (isSAAPrimalFeasible_saaOpt hQ hw hmono hnonneg))
      (isIneqDualFeasible_packSAADual_zero_iff.mpr (isSAADualFeasible_saaOpt hQ hw))
      (saaOpt_cs (τ := τ) hQ hw).1 (saaOpt_cs (τ := τ) hQ hw).2)

/-- Permutation invariance of `IsSAAPrimalFeasible`. -/
lemma isSAAPrimalFeasible_comp_perm {Q : ℕ} (σ : Equiv.Perm (Fin Q)) {τ : Fin Q → ℝ}
    {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} :
    IsSAAPrimalFeasible (τ ∘ σ) l u (v₁ ∘ σ) (v₂ ∘ σ) ↔ IsSAAPrimalFeasible τ l u v₁ v₂ :=
  ⟨fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, fun q ↦ by simpa using h1 (σ⁻¹ q),
    fun q ↦ by simpa using h2 (σ⁻¹ q), fun q ↦ by simpa using h3 (σ⁻¹ q),
    fun q ↦ by simpa using h4 (σ⁻¹ q)⟩,
   fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, fun _ ↦ h1 _, fun _ ↦ h2 _, fun _ ↦ h3 _, fun _ ↦ h4 _⟩⟩

/-- Permutation invariance of `saaPrimalObj`. -/
lemma saaPrimalObj_comp_perm {Q : ℕ} (σ : Equiv.Perm (Fin Q)) (w : TimeWindowWeights)
    (l u : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    saaPrimalObj w l u (v₁ ∘ σ) (v₂ ∘ σ) = saaPrimalObj w l u v₁ v₂ := by
  simp only [saaPrimalObj_def w, Function.comp_apply, Equiv.sum_comp σ]

/-- Permutation invariance of `IsSAAPrimalOptimal`. -/
lemma isSAAPrimalOptimal_comp_perm {Q : ℕ} (σ : Equiv.Perm (Fin Q)) {τ : Fin Q → ℝ}
    {w : TimeWindowWeights} {l u : ℝ} {v₁ v₂ : Fin Q → ℝ} :
    IsSAAPrimalOptimal (τ ∘ σ) w l u (v₁ ∘ σ) (v₂ ∘ σ) ↔ IsSAAPrimalOptimal τ w l u v₁ v₂ := by
  rw [isSAAPrimalOptimal_iff, isSAAPrimalOptimal_iff, isSAAPrimalFeasible_comp_perm]
  refine and_congr_right fun _ ↦ ⟨fun h l' u' v₁' v₂' hf' ↦ ?_, fun h l' u' v₁' v₂' hf' ↦ ?_⟩
  · simpa [saaPrimalObj_comp_perm] using
      h l' u' (v₁' ∘ σ) (v₂' ∘ σ) ((isSAAPrimalFeasible_comp_perm σ).mpr hf')
  · have e1 : (fun q ↦ v₁' (σ⁻¹ q)) ∘ σ = v₁' := by ext; simp
    have e2 : (fun q ↦ v₂' (σ⁻¹ q)) ∘ σ = v₂' := by ext; simp
    have h' := h l' u' (fun q ↦ v₁' (σ⁻¹ q)) (fun q ↦ v₂' (σ⁻¹ q))
      ((isSAAPrimalFeasible_comp_perm σ).mp (by rwa [e1, e2]))
    rw [saaPrimalObj_comp_perm σ]; exact h'.trans_eq (by rw [← saaPrimalObj_comp_perm σ, e1, e2])

/-- Permutation invariance of `IsSAADualFeasible`. -/
lemma isSAADualFeasible_comp_perm {Q : ℕ} (σ : Equiv.Perm (Fin Q)) {w : TimeWindowWeights}
    {ρ₁ ρ₂ : Fin Q → ℝ} :
    IsSAADualFeasible Q w (ρ₁ ∘ σ) (ρ₂ ∘ σ) ↔ IsSAADualFeasible Q w ρ₁ ρ₂ := by
  simp only [isSAADualFeasible_iff, Function.comp_apply, Equiv.sum_comp σ]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun q ↦ by simpa using h3 (σ⁻¹ q),
    fun q ↦ by simpa using h4 (σ⁻¹ q)⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun _ ↦ h3 _, fun _ ↦ h4 _⟩⟩

/-- Permutation invariance of `saaDualObj`. -/
lemma saaDualObj_comp_perm {Q : ℕ} (σ : Equiv.Perm (Fin Q)) (τ ρ₁ ρ₂ : Fin Q → ℝ) :
    saaDualObj (τ ∘ σ) (ρ₁ ∘ σ) (ρ₂ ∘ σ) = saaDualObj τ ρ₁ ρ₂ :=
  Equiv.sum_comp σ (fun q ↦ τ q * (ρ₂ q - ρ₁ q))

/-- Permutation invariance of `IsSAADualOptimal`. -/
lemma isSAADualOptimal_comp_perm {Q : ℕ} (σ : Equiv.Perm (Fin Q)) {τ : Fin Q → ℝ}
    {w : TimeWindowWeights} {ρ₁ ρ₂ : Fin Q → ℝ} :
    IsSAADualOptimal (τ ∘ σ) w (ρ₁ ∘ σ) (ρ₂ ∘ σ) ↔ IsSAADualOptimal τ w ρ₁ ρ₂ := by
  rw [isSAADualOptimal_iff, isSAADualOptimal_iff, isSAADualFeasible_comp_perm]
  refine and_congr_right fun _ ↦ ⟨fun h ρ₁' ρ₂' hf' ↦ ?_, fun h ρ₁' ρ₂' hf' ↦ ?_⟩
  · simpa [saaDualObj_comp_perm] using
      h (ρ₁' ∘ σ) (ρ₂' ∘ σ) ((isSAADualFeasible_comp_perm σ).mpr hf')
  · have e0 : (τ ∘ σ) ∘ ⇑(σ⁻¹) = τ := funext fun _ ↦ by simp
    have e1 : (fun q ↦ ρ₁' (σ⁻¹ q)) ∘ σ = ρ₁' := by ext; simp
    have e2 : (fun q ↦ ρ₂' (σ⁻¹ q)) ∘ σ = ρ₂' := by ext; simp
    have h' := h (fun q ↦ ρ₁' (σ⁻¹ q)) (fun q ↦ ρ₂' (σ⁻¹ q))
      ((isSAADualFeasible_comp_perm σ).mp (by rwa [e1, e2]))
    rw [← saaDualObj_comp_perm σ⁻¹ (τ ∘ σ) ρ₁' ρ₂', e0]
    exact h'.trans_eq (saaDualObj_comp_perm σ τ ρ₁ ρ₂).symm

/-- Unsorted closed-form primal optimality via `Tuple.sort`. -/
theorem isSAAPrimalOptimal_saaOpt_unsorted {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) (τ_raw : Fin Q → ℝ)
    (hnonneg : 0 ≤ τ_raw (Tuple.sort τ_raw (critIdx1 Q w hQ hw))) :
    let Λ := Tuple.sort τ_raw
    IsSAAPrimalOptimal τ_raw w (τ_raw (Λ (critIdx1 Q w hQ hw))) (τ_raw (Λ (critIdx2 Q w hQ hw)))
      (fun q ↦ saaOptV1 Q w hQ hw (τ_raw ∘ Λ) (Λ⁻¹ q))
      (fun q ↦ saaOptV2 Q w hQ hw (τ_raw ∘ Λ) (Λ⁻¹ q)) := by
  intro Λ; rw [← isSAAPrimalOptimal_comp_perm Λ]
  have h1 : (fun q ↦ saaOptV1 Q w hQ hw (τ_raw ∘ Λ) (Λ⁻¹ q)) ∘ Λ =
      saaOptV1 Q w hQ hw (τ_raw ∘ Λ) := by ext; simp
  have h2 : (fun q ↦ saaOptV2 Q w hQ hw (τ_raw ∘ Λ) (Λ⁻¹ q)) ∘ Λ =
      saaOptV2 Q w hQ hw (τ_raw ∘ Λ) := by ext; simp
  rw [h1, h2]; exact isSAAPrimalOptimal_saaOpt hQ hw (Tuple.monotone_sort τ_raw) hnonneg

/-- Unsorted closed-form dual optimality via `Tuple.sort`. -/
theorem isSAADualOptimal_saaOpt_unsorted {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) (τ_raw : Fin Q → ℝ)
    (hnonneg : 0 ≤ τ_raw (Tuple.sort τ_raw (critIdx1 Q w hQ hw))) :
    let Λ := Tuple.sort τ_raw
    IsSAADualOptimal τ_raw w
      (fun q ↦ saaOptRho1 Q w hQ hw (Λ⁻¹ q)) (fun q ↦ saaOptRho2 Q w hQ hw (Λ⁻¹ q)) := by
  intro Λ; rw [← isSAADualOptimal_comp_perm Λ]
  have h1 : (fun q ↦ saaOptRho1 Q w hQ hw (Λ⁻¹ q)) ∘ Λ = saaOptRho1 Q w hQ hw := by ext; simp
  have h2 : (fun q ↦ saaOptRho2 Q w hQ hw (Λ⁻¹ q)) ∘ Λ = saaOptRho2 Q w hQ hw := by ext; simp
  rw [h1, h2]; exact isSAADualOptimal_saaOpt hQ hw (Tuple.monotone_sort τ_raw) hnonneg

end DualAndProp3

/-! ### Section 3: Integrated `SM`, Benders Master `MP(SM)`, and Subgradient Cuts -/

section IntegratedBenders

/-- Optimal time-window design value `φ^k(y)` of the SAA subproblem at route vector `y`. -/
@[expose] noncomputable def saaSubproblemOpt {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (y : A → ℝ) : ℝ :=
  sInf {v | ∃ l u, IsWindowFeasible l u ∧ v = saaWindowCost (fun q ↦ arrivalTimeVec y (t q)) w l u}
/-- Definitional unfolding of `saaSubproblemOpt`. -/
lemma saaSubproblemOpt_def {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (y : A → ℝ) :
    saaSubproblemOpt t w y = sInf {v | ∃ l u, IsWindowFeasible l u ∧
      v = saaWindowCost (fun q ↦ arrivalTimeVec y (t q)) w l u} := rfl

/-- Nonnegativity of `saaSubproblemOpt`. -/
theorem saaSubproblemOpt_nonneg {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (y : A → ℝ) : 0 ≤ saaSubproblemOpt t w y :=
  le_csInf ⟨_, 0, 0, ⟨le_rfl, le_rfl⟩, rfl⟩ fun _ ⟨_, _, hlu, h⟩ ↦ h ▸ saaWindowCost_nonneg hlu

/-- Lower bound on `saaSubproblemOpt` by `saaDualObj` for any dual feasible `(ρ₁, ρ₂)`. -/
theorem saaDualObj_le_saaSubproblemOpt {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) {w : TimeWindowWeights} {ρ₁ ρ₂ : Fin Q → ℝ}
    (hd : IsSAADualFeasible Q w ρ₁ ρ₂) (y : A → ℝ) :
    saaDualObj (fun q ↦ arrivalTimeVec y (t q)) ρ₁ ρ₂ ≤ saaSubproblemOpt t w y := by
  rw [saaSubproblemOpt_def, ← saaPrimal_equiv_saaWindowCost]
  exact le_csInf ⟨_, 0, 0, _, _, isSAAPrimalFeasible_hinge _ ⟨le_rfl, le_rfl⟩, rfl⟩
    fun _ ⟨_, _, _, _, hp, h⟩ ↦ h ▸ saaDual_le_saaPrimal hp hd

/-- `saaSubproblemOpt` is always attained by an optimal primal `(l, u, v₁, v₂)`. -/
theorem saaSubproblemOpt_attained {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (y : A → ℝ) :
    ∃ l u v₁ v₂, IsSAAPrimalFeasible (fun q ↦ arrivalTimeVec y (t q)) l u v₁ v₂ ∧
      saaPrimalObj w l u v₁ v₂ = saaSubproblemOpt t w y := by
  obtain ⟨l, u, v₁, v₂, hopt⟩ := exists_isSAAPrimalOptimal (fun q ↦ arrivalTimeVec y (t q)) w
  refine ⟨l, u, v₁, v₂, hopt.1, ?_⟩
  rw [saaSubproblemOpt_def, ← saaPrimal_equiv_saaWindowCost]
  have hleast : IsLeast {z | ∃ l' u' v₁' v₂',
      IsSAAPrimalFeasible (fun q ↦ arrivalTimeVec y (t q)) l' u' v₁' v₂' ∧
        z = saaPrimalObj w l' u' v₁' v₂'} (saaPrimalObj w l u v₁ v₂) :=
    ⟨⟨l, u, v₁, v₂, hopt.1, rfl⟩, by rintro _ ⟨_, _, _, _, hf', rfl⟩; exact hopt.2 _ _ _ _ hf'⟩
  exact hleast.csInf_eq.symm

/-- `saaSubproblemOpt` is convex on the entire space `A → ℝ`. -/
theorem convexOn_saaSubproblemOpt {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) : ConvexOn ℝ Set.univ (saaSubproblemOpt t w) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨l₁, u₁, v₁₁, v₂₁, hf₁, heq₁⟩ := saaSubproblemOpt_attained t w y₁
  obtain ⟨l₂, u₂, v₁₂, v₂₂, hf₂, heq₂⟩ := saaSubproblemOpt_attained t w y₂
  let l := a * l₁ + b * l₂; let u := a * u₁ + b * u₂
  let v₁ : Fin Q → ℝ := fun q ↦ a * v₁₁ q + b * v₁₂ q
  let v₂ : Fin Q → ℝ := fun q ↦ a * v₂₁ q + b * v₂₂ q
  have hlin : ∀ q, arrivalTimeVec (a • y₁ + b • y₂) (t q) =
      a * arrivalTimeVec y₁ (t q) + b * arrivalTimeVec y₂ (t q) := fun q ↦ by
    simp only [arrivalTimeVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, ← mul_sum]
  have hf_comb :
      IsSAAPrimalFeasible (fun q ↦ arrivalTimeVec (a • y₁ + b • y₂) (t q)) l u v₁ v₂ := by
    refine ⟨⟨add_nonneg (mul_nonneg ha hf₁.1.1) (mul_nonneg hb hf₂.1.1),
      add_le_add (mul_le_mul_of_nonneg_left hf₁.1.2 ha) (mul_le_mul_of_nonneg_left hf₂.1.2 hb)⟩,
      fun q ↦ add_nonneg (mul_nonneg ha (hf₁.2.1 q)) (mul_nonneg hb (hf₂.2.1 q)),
      fun q ↦ add_nonneg (mul_nonneg ha (hf₁.2.2.1 q)) (mul_nonneg hb (hf₂.2.2.1 q)),
      fun q ↦ ?_, fun q ↦ ?_⟩ <;> dsimp only <;> rw [hlin q]
    · linarith [mul_le_mul_of_nonneg_left (hf₁.2.2.2.1 q) ha,
        mul_le_mul_of_nonneg_left (hf₂.2.2.2.1 q) hb]
    · linarith [mul_le_mul_of_nonneg_left (hf₁.2.2.2.2 q) ha,
        mul_le_mul_of_nonneg_left (hf₂.2.2.2.2 q) hb]
  have hle : saaSubproblemOpt t w (a • y₁ + b • y₂) ≤ saaPrimalObj w l u v₁ v₂ := by
    rw [saaSubproblemOpt_def, ← saaPrimal_equiv_saaWindowCost]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, hf, rfl⟩; exact saaPrimalObj_nonneg hf⟩
      ⟨l, u, v₁, v₂, hf_comb, rfl⟩
  have hobj : saaPrimalObj w l u v₁ v₂ =
      a * saaPrimalObj w l₁ u₁ v₁₁ v₂₁ + b * saaPrimalObj w l₂ u₂ v₁₂ v₂₂ := by
    simp only [saaPrimalObj_def, l, u, v₁, v₂, mul_add, sum_add_distrib, ← mul_sum]; ring
  rw [hobj, heq₁, heq₂] at hle; simpa [smul_eq_mul] using hle

section IntegratedSM
variable {V : Type*} [Fintype V] [DecidableEq V]

section ExplicitSM
variable (D : Digraph V) [DecidableRel D.Adj] (depot : V) {Q : ℕ}
  (t : Fin Q → NetworkArc D → ℝ) (TB : ℝ)

/-- Feasibility for the integrated stochastic MILP model `SM`. -/
@[expose] def IsSMFeasible (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (l u : Customer depot → ℝ) (v₁ v₂ : Customer depot → Fin Q → ℝ) : Prop :=
  IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
    ∀ k : Customer depot,
      IsSAAPrimalFeasible (fun q ↦ arrivalTimeVec (y k) (t q)) (l k) (u k) (v₁ k) (v₂ k)
/-- Definitional unfolding of `IsSMFeasible`. -/
lemma isSMFeasible_def (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (l u : Customer depot → ℝ) (v₁ v₂ : Customer depot → Fin Q → ℝ) :
    IsSMFeasible D depot t TB x y l u v₁ v₂ = (IsRouteFlow D depot x y ∧
      (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
      ∀ k : Customer depot, IsSAAPrimalFeasible (fun q ↦ arrivalTimeVec (y k) (t q))
        (l k) (u k) (v₁ k) (v₂ k)) := rfl

/-- Objective value of the integrated model `SM`. -/
@[expose] noncomputable def smObj (w : Customer depot → TimeWindowWeights)
    (l u : Customer depot → ℝ) (v₁ v₂ : Customer depot → Fin Q → ℝ) : ℝ :=
  ∑ k : Customer depot, saaPrimalObj (w k) (l k) (u k) (v₁ k) (v₂ k)
/-- Definitional unfolding of `smObj`. -/
lemma smObj_def (w : Customer depot → TimeWindowWeights) (l u : Customer depot → ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) :
    smObj depot w l u v₁ v₂ = ∑ k : Customer depot, saaPrimalObj (w k) (l k) (u k) (v₁ k) (v₂ k) :=
  rfl

/-- Optimality for the integrated model `SM`. -/
@[expose] def IsSMOptimal (w : Customer depot → TimeWindowWeights) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) : Prop :=
  IsSMFeasible D depot t TB x y l u v₁ v₂ ∧
    ∀ x' y' l' u' v₁' v₂', IsSMFeasible D depot t TB x' y' l' u' v₁' v₂' →
      smObj depot w l u v₁ v₂ ≤ smObj depot w l' u' v₁' v₂'
/-- Definitional unfolding of `IsSMOptimal`. -/
lemma isSMOptimal_def (w : Customer depot → TimeWindowWeights) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (l u : Customer depot → ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) :
    IsSMOptimal D depot t TB w x y l u v₁ v₂ = (IsSMFeasible D depot t TB x y l u v₁ v₂ ∧
      ∀ x' y' l' u' v₁' v₂', IsSMFeasible D depot t TB x' y' l' u' v₁' v₂' →
        smObj depot w l u v₁ v₂ ≤ smObj depot w l' u' v₁' v₂') := rfl

/-- Feasibility for the Benders master problem `MP(SM)`. -/
@[expose] def IsMPSMFeasible (w : Customer depot → TimeWindowWeights) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : Customer depot → ℝ) : Prop :=
  IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
    ∀ k : Customer depot, saaSubproblemOpt t (w k) (y k) ≤ ω k ∧ 0 ≤ ω k
/-- Definitional unfolding of `IsMPSMFeasible`. -/
lemma isMPSMFeasible_def (w : Customer depot → TimeWindowWeights) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : Customer depot → ℝ) :
    IsMPSMFeasible D depot t TB w x y ω = (IsRouteFlow D depot x y ∧
      (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
      ∀ k : Customer depot, saaSubproblemOpt t (w k) (y k) ≤ ω k ∧ 0 ≤ ω k) := rfl

/-- Objective value of the Benders master problem `MP(SM)`. -/
@[expose] def mpsmObj (ω : Customer depot → ℝ) : ℝ := ∑ k : Customer depot, ω k
/-- Definitional unfolding of `mpsmObj`. -/
lemma mpsmObj_def (ω : Customer depot → ℝ) : mpsmObj depot ω = ∑ k, ω k := rfl

/-- Optimality for the Benders master problem `MP(SM)`. -/
@[expose] def IsMPSMOptimal (w : Customer depot → TimeWindowWeights) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : Customer depot → ℝ) : Prop :=
  IsMPSMFeasible D depot t TB w x y ω ∧
    ∀ x' y' ω', IsMPSMFeasible D depot t TB w x' y' ω' → mpsmObj depot ω ≤ mpsmObj depot ω'
/-- Definitional unfolding of `IsMPSMOptimal`. -/
lemma isMPSMOptimal_def (w : Customer depot → TimeWindowWeights) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : Customer depot → ℝ) :
    IsMPSMOptimal D depot t TB w x y ω = (IsMPSMFeasible D depot t TB w x y ω ∧
      ∀ x' y' ω', IsMPSMFeasible D depot t TB w x' y' ω' → mpsmObj depot ω ≤ mpsmObj depot ω') :=
  rfl

private lemma saaPrimalObj_ge_subproblemOpt {A : Type*} [Fintype A] {Q : ℕ}
    {t : Fin Q → A → ℝ} {w : TimeWindowWeights} {y : A → ℝ} {l u : ℝ} {v₁ v₂ : Fin Q → ℝ}
    (hf : IsSAAPrimalFeasible (fun q ↦ arrivalTimeVec y (t q)) l u v₁ v₂) :
    saaSubproblemOpt t w y ≤ saaPrimalObj w l u v₁ v₂ := by
  rw [saaSubproblemOpt_def, ← saaPrimal_equiv_saaWindowCost]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, hk, rfl⟩; exact saaPrimalObj_nonneg hk⟩
    ⟨l, u, v₁, v₂, hf, rfl⟩

/-- Equivalence of optimal values between `SM` and `MP(SM)`. -/
theorem sm_equiv_mpsm (w : Customer depot → TimeWindowWeights) :
    sInf {z | ∃ x y l u v₁ v₂,
        IsSMFeasible D depot t TB x y l u v₁ v₂ ∧ z = smObj depot w l u v₁ v₂} =
      sInf {z | ∃ x y ω, IsMPSMFeasible D depot t TB w x y ω ∧ z = mpsmObj depot ω} := by
  let S₁ := {z | ∃ x y l u v₁ v₂,
    IsSMFeasible D depot t TB x y l u v₁ v₂ ∧ z = smObj depot w l u v₁ v₂}
  let S₂ := {z | ∃ x y ω, IsMPSMFeasible D depot t TB w x y ω ∧ z = mpsmObj depot ω}
  have hbdd₁ : BddBelow S₁ := ⟨0, by
    rintro _ ⟨_, _, _, _, _, _, hf, rfl⟩; exact sum_nonneg fun k _ ↦ saaPrimalObj_nonneg (hf.2.2 k)⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by
    rintro _ ⟨_, _, _, hf, rfl⟩; exact sum_nonneg fun k _ ↦ (hf.2.2 k).2⟩
  by_cases hne₂ : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := by
      obtain ⟨_, x, y, ω, hf, rfl⟩ := hne₂
      choose l u v₁ v₂ hfk _ using fun k ↦ saaSubproblemOpt_attained t (w k) (y k)
      exact ⟨smObj depot w l u v₁ v₂, x, y, l, u, v₁, v₂, ⟨hf.1, hf.2.1, hfk⟩, rfl⟩
    refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
    · rintro _ ⟨x, y, ω, hf, rfl⟩
      choose l u v₁ v₂ hfk heqk using fun k ↦ saaSubproblemOpt_attained t (w k) (y k)
      exact (csInf_le hbdd₁ ⟨x, y, l, u, v₁, v₂, ⟨hf.1, hf.2.1, hfk⟩, rfl⟩).trans
        (sum_le_sum fun k _ ↦ (heqk k).trans_le (hf.2.2 k).1)
    · rintro _ ⟨x, y, l, u, v₁, v₂, hf, rfl⟩
      exact csInf_le hbdd₂ ⟨x, y, fun k ↦ saaPrimalObj (w k) (l k) (u k) (v₁ k) (v₂ k),
        ⟨hf.1, hf.2.1, fun k ↦ ⟨saaPrimalObj_ge_subproblemOpt (hf.2.2 k),
          saaPrimalObj_nonneg (hf.2.2 k)⟩⟩, rfl⟩
  · have hne₁ : ¬ S₁.Nonempty := by
      rintro ⟨_, x, y, l, u, v₁, v₂, hf, rfl⟩
      exact hne₂ ⟨_, x, y, fun k ↦ saaPrimalObj (w k) (l k) (u k) (v₁ k) (v₂ k),
        ⟨hf.1, hf.2.1, fun k ↦ ⟨saaPrimalObj_ge_subproblemOpt (hf.2.2 k),
          saaPrimalObj_nonneg (hf.2.2 k)⟩⟩, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne₁ hne₂; simp [S₁, S₂, hne₁, hne₂]

end ExplicitSM

/-- Every optimal solution of `SM` projects to an optimal solution of `MP(SM)`. -/
theorem isMPSMOptimal_of_isSMOptimal (D : Digraph V) [DecidableRel D.Adj] (depot : V) {Q : ℕ}
    {t : Fin Q → NetworkArc D → ℝ} {TB : ℝ} {w : Customer depot → TimeWindowWeights}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    {l u : Customer depot → ℝ} {v₁ v₂ : Customer depot → Fin Q → ℝ}
    (hopt : IsSMOptimal D depot t TB w x y l u v₁ v₂) :
    IsMPSMOptimal D depot t TB w x y (fun k ↦ saaPrimalObj (w k) (l k) (u k) (v₁ k) (v₂ k)) := by
  refine ⟨⟨hopt.1.1, hopt.1.2.1, fun k ↦ ⟨saaPrimalObj_ge_subproblemOpt (hopt.1.2.2 k),
    saaPrimalObj_nonneg (hopt.1.2.2 k)⟩⟩, fun x' y' ω' hf' ↦ ?_⟩
  choose l' u' v₁' v₂' hfk' heqk' using fun k ↦ saaSubproblemOpt_attained t (w k) (y' k)
  exact (hopt.2 x' y' l' u' v₁' v₂' ⟨hf'.1, hf'.2.1, hfk'⟩).trans
    (sum_le_sum fun k _ ↦ (heqk' k).trans_le (hf'.2.2 k).1)

/-- Every optimal solution of `MP(SM)` lifts to an optimal solution of `SM`. -/
theorem isSMOptimal_of_isMPSMOptimal (D : Digraph V) [DecidableRel D.Adj] (depot : V) {Q : ℕ}
    {t : Fin Q → NetworkArc D → ℝ} {TB : ℝ} {w : Customer depot → TimeWindowWeights}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ω : Customer depot → ℝ}
    (hopt : IsMPSMOptimal D depot t TB w x y ω) :
    ∃ l u v₁ v₂, IsSMOptimal D depot t TB w x y l u v₁ v₂ ∧
      smObj depot w l u v₁ v₂ = mpsmObj depot ω := by
  choose l u v₁ v₂ hfk heqk using fun k ↦ saaSubproblemOpt_attained t (w k) (y k)
  have hsum_eq : smObj depot w l u v₁ v₂ = mpsmObj depot ω := le_antisymm
    (sum_le_sum fun k _ ↦ (heqk k).trans_le (hopt.1.2.2 k).1)
    ((hopt.2 x y (fun k ↦ saaSubproblemOpt t (w k) (y k)) ⟨hopt.1.1, hopt.1.2.1,
      fun k ↦ ⟨le_rfl, saaSubproblemOpt_nonneg t (w k) (y k)⟩⟩).trans_eq
      (sum_congr rfl fun k _ ↦ (heqk k).symm))
  refine ⟨l, u, v₁, v₂, ⟨⟨hopt.1.1, hopt.1.2.1, hfk⟩, fun x' y' l' u' v₁' v₂' hf' ↦ ?_⟩, hsum_eq⟩
  rw [hsum_eq]
  exact hopt.2 x' y' (fun k ↦ saaPrimalObj (w k) (l' k) (u' k) (v₁' k) (v₂' k))
    ⟨hf'.1, hf'.2.1, fun k ↦ ⟨saaPrimalObj_ge_subproblemOpt (hf'.2.2 k),
      saaPrimalObj_nonneg (hf'.2.2 k)⟩⟩

end IntegratedSM

/-- Explicit closed-form Benders subgradient vector for `saaSubproblemOpt t w` at `y_hat`. -/
@[expose] noncomputable def bendersSubgrad {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (y_hat : A → ℝ) : A → ℝ :=
  let Λ := Tuple.sort (fun q ↦ arrivalTimeVec y_hat (t q))
  fun a ↦ ∑ q : Fin Q, t q a * (saaOptRho2 Q w hQ hw (Λ⁻¹ q) - saaOptRho1 Q w hQ hw (Λ⁻¹ q))
/-- Definitional unfolding of `bendersSubgrad`. -/
lemma bendersSubgrad_def {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (y_hat : A → ℝ) (a : A) :
    bendersSubgrad t w hQ hw y_hat a = ∑ q : Fin Q, t q a *
      (saaOptRho2 Q w hQ hw ((Tuple.sort (fun r ↦ arrivalTimeVec y_hat (t r)))⁻¹ q) -
        saaOptRho1 Q w hQ hw ((Tuple.sort (fun r ↦ arrivalTimeVec y_hat (t r)))⁻¹ q)) := rfl

private lemma bendersSubgrad_dotProduct {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (y_hat y : A → ℝ) :
    bendersSubgrad t w hQ hw y_hat ⬝ᵥ y =
      saaDualObj (fun q ↦ arrivalTimeVec y (t q))
        (fun q ↦ saaOptRho1 Q w hQ hw ((Tuple.sort (fun r ↦ arrivalTimeVec y_hat (t r)))⁻¹ q))
        (fun q ↦ saaOptRho2 Q w hQ hw ((Tuple.sort (fun r ↦ arrivalTimeVec y_hat (t r)))⁻¹ q)) := by
  simp only [dotProduct, bendersSubgrad_def, saaDualObj_def, arrivalTimeVec_def, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Subgradient value identity: `saaSubproblemOpt t w y_hat = bendersSubgrad ... y_hat ⬝ᵥ y_hat`. -/
theorem saaSubproblemOpt_eq_bendersSubgrad_dotProduct {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (y_hat : A → ℝ) (hτ : 0 ≤ arrivalTimeVec y_hat
      (t (Tuple.sort (fun q ↦ arrivalTimeVec y_hat (t q)) (critIdx1 Q w hQ hw)))) :
    saaSubproblemOpt t w y_hat = bendersSubgrad t w hQ hw y_hat ⬝ᵥ y_hat := by
  let τ_raw : Fin Q → ℝ := fun q ↦ arrivalTimeVec y_hat (t q)
  let Λ := Tuple.sort τ_raw; let τ := τ_raw ∘ Λ
  have hopt := isSAAPrimalOptimal_saaOpt_unsorted hQ hw τ_raw hτ
  have hleast : IsLeast {z | ∃ l u v₁ v₂,
      IsSAAPrimalFeasible τ_raw l u v₁ v₂ ∧ z = saaPrimalObj w l u v₁ v₂}
      (saaPrimalObj w (τ_raw (Λ (critIdx1 Q w hQ hw))) (τ_raw (Λ (critIdx2 Q w hQ hw)))
        (fun q ↦ saaOptV1 Q w hQ hw τ (Λ⁻¹ q)) (fun q ↦ saaOptV2 Q w hQ hw τ (Λ⁻¹ q))) :=
    ⟨⟨_, _, _, _, hopt.1, rfl⟩, by rintro _ ⟨_, _, _, _, hf', rfl⟩; exact hopt.2 _ _ _ _ hf'⟩
  have hp1 : (fun q ↦ saaOptV1 Q w hQ hw τ (Λ⁻¹ q)) ∘ Λ = saaOptV1 Q w hQ hw τ := by ext; simp
  have hp2 : (fun q ↦ saaOptV2 Q w hQ hw τ (Λ⁻¹ q)) ∘ Λ = saaOptV2 Q w hQ hw τ := by ext; simp
  have hr1 : (fun q ↦ saaOptRho1 Q w hQ hw (Λ⁻¹ q)) ∘ Λ = saaOptRho1 Q w hQ hw := by ext; simp
  have hr2 : (fun q ↦ saaOptRho2 Q w hQ hw (Λ⁻¹ q)) ∘ Λ = saaOptRho2 Q w hQ hw := by ext; simp
  rw [saaSubproblemOpt_def, ← saaPrimal_equiv_saaWindowCost, hleast.csInf_eq,
    ← saaPrimalObj_comp_perm Λ, hp1, hp2]
  change saaPrimalObj w (saaOptLower Q w hQ hw τ) (saaOptUpper Q w hQ hw τ)
      (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ) = _
  rw [saaPrimalObj_saaOpt_eq_saaDualObj hQ hw (Tuple.monotone_sort τ_raw) hτ,
    bendersSubgrad_dotProduct]
  have hperm := saaDualObj_comp_perm Λ τ_raw (fun q ↦ saaOptRho1 Q w hQ hw (Λ⁻¹ q))
    (fun q ↦ saaOptRho2 Q w hQ hw (Λ⁻¹ q))
  rw [hr1, hr2] at hperm; exact hperm

/-- Global generalized Benders cut validity for `saaSubproblemOpt`. -/
theorem bendersSubgrad_cut {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (y_hat : A → ℝ) (hτ : 0 ≤ arrivalTimeVec y_hat
      (t (Tuple.sort (fun q ↦ arrivalTimeVec y_hat (t q)) (critIdx1 Q w hQ hw))))
    (y : A → ℝ) :
    saaSubproblemOpt t w y_hat + bendersSubgrad t w hQ hw y_hat ⬝ᵥ (y - y_hat) ≤
      saaSubproblemOpt t w y := by
  let Λ := Tuple.sort (fun q ↦ arrivalTimeVec y_hat (t q))
  have hd : IsSAADualFeasible Q w
      (fun q ↦ saaOptRho1 Q w hQ hw (Λ⁻¹ q)) (fun q ↦ saaOptRho2 Q w hQ hw (Λ⁻¹ q)) := by
    rw [← isSAADualFeasible_comp_perm Λ]
    have h1 : (fun q ↦ saaOptRho1 Q w hQ hw (Λ⁻¹ q)) ∘ Λ = saaOptRho1 Q w hQ hw := by ext; simp
    have h2 : (fun q ↦ saaOptRho2 Q w hQ hw (Λ⁻¹ q)) ∘ Λ = saaOptRho2 Q w hQ hw := by ext; simp
    rw [h1, h2]; exact isSAADualFeasible_saaOpt hQ hw
  have hwd := saaDualObj_le_saaSubproblemOpt t hd y
  rw [← bendersSubgrad_dotProduct t w hQ hw y_hat y] at hwd
  rw [saaSubproblemOpt_eq_bendersSubgrad_dotProduct t w hQ hw y_hat hτ, dotProduct_sub]; linarith

/-- Nonnegative-data corollary of `bendersSubgrad_cut`. -/
theorem bendersSubgrad_cut_of_nonneg {A : Type*} [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (w : TimeWindowWeights) (hQ : 0 < Q) (hw : w.ratioSum ≤ 1)
    (y_hat : A → ℝ) (ht : ∀ q a, 0 ≤ t q a) (hy : ∀ a, 0 ≤ y_hat a) (y : A → ℝ) :
    saaSubproblemOpt t w y_hat + bendersSubgrad t w hQ hw y_hat ⬝ᵥ (y - y_hat) ≤
      saaSubproblemOpt t w y :=
  bendersSubgrad_cut t w hQ hw y_hat (sum_nonneg fun a _ ↦ mul_nonneg (hy a) (ht _ a)) y

/-- Valid Benders cut on every feasible `MP(SM)` solution `(x, y, ω)`. -/
theorem mpsm_bendersCut_valid {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V} {Q : ℕ}
    {t : Fin Q → NetworkArc D → ℝ} {TB : ℝ} {w : Customer depot → TimeWindowWeights}
    (hQ : 0 < Q) (hw : ∀ k, (w k).ratioSum ≤ 1)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ω : Customer depot → ℝ}
    (hf : IsMPSMFeasible D depot t TB w x y ω) (y_hat : Customer depot → NetworkArc D → ℝ)
    (hτ : ∀ k, 0 ≤ arrivalTimeVec (y_hat k)
      (t (Tuple.sort (fun q ↦ arrivalTimeVec (y_hat k) (t q)) (critIdx1 Q (w k) hQ (hw k)))))
    (k : Customer depot) :
    saaSubproblemOpt t (w k) (y_hat k) +
        bendersSubgrad t (w k) hQ (hw k) (y_hat k) ⬝ᵥ (y k - y_hat k) ≤ ω k :=
  (bendersSubgrad_cut t (w k) hQ (hw k) (y_hat k) (hτ k) (y k)).trans (hf.2.2 k).1

end IntegratedBenders

/-! ### Section 4: Concrete `Q = 4` Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Sample time-window weights `a_w = 3/8, a_ℓ = 1, a_u = 1` for the `Q = 4` witness. -/
@[expose] noncomputable def saaWitnessWeights : TimeWindowWeights where
  aW := 3 / 8
  aL := 1
  aU := 1
  aW_pos := by norm_num
  aL_pos := by norm_num
  aU_pos := by norm_num
  aW_le_one := by norm_num
  aL_le_one := by norm_num
  aU_le_one := by norm_num

/-- Ratio-sum bound `saaWitnessWeights.ratioSum ≤ 1`. -/
lemma saaWitnessWeights_ratioSum_le : saaWitnessWeights.ratioSum ≤ 1 := by
  rw [TimeWindowWeights.ratioSum_def]; dsimp [saaWitnessWeights]; norm_num

/-- Four-sample link travel times on `Fin 2` for the `Q = 4` witness. -/
@[expose] noncomputable def witnessTravelTimes : Fin 4 → Fin 2 → ℝ
  | 0 => ![5, 3] | 1 => ![1, 1] | 2 => ![4, 2] | 3 => ![1, 3]

/-- Concrete `Q = 4` witness verifying `critIdx1 = 1` and `critIdx2 = 2`. -/
theorem witness_critIdx_fin4 :
    critIdx1 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le = 1 ∧
      critIdx2 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le = 2 := by
  refine ⟨(critIdx1_unique (by decide) saaWitnessWeights_ratioSum_le ?_).symm,
    (critIdx2_unique (by decide) saaWitnessWeights_ratioSum_le ?_).symm⟩ <;>
    · dsimp [saaWitnessWeights]; norm_num

/-- Concrete `Q = 4` witness on `Fin 2` verifying `IsSAAPrimalOptimal`, `IsSAADualOptimal`,
Benders subgradient value equality, and strict cut inequality. -/
theorem witness_prop3_and_benders_fin4 :
    let y_hat : Fin 2 → ℝ := ![1, 1]; let y_alt : Fin 2 → ℝ := ![0, 2]
    let τ_hat : Fin 4 → ℝ := fun q ↦ arrivalTimeVec y_hat (witnessTravelTimes q)
    let Λ := Tuple.sort τ_hat
    IsSAAPrimalOptimal τ_hat saaWitnessWeights (τ_hat (Λ 1)) (τ_hat (Λ 2))
      (fun q ↦ saaOptV1 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le
        (τ_hat ∘ Λ) (Λ⁻¹ q))
      (fun q ↦ saaOptV2 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le
        (τ_hat ∘ Λ) (Λ⁻¹ q)) ∧
    IsSAADualOptimal τ_hat saaWitnessWeights
      (fun q ↦ saaOptRho1 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le (Λ⁻¹ q))
      (fun q ↦ saaOptRho2 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le (Λ⁻¹ q)) ∧
    saaSubproblemOpt witnessTravelTimes saaWitnessWeights y_hat =
      bendersSubgrad witnessTravelTimes saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le
        y_hat ⬝ᵥ y_hat ∧
    saaSubproblemOpt witnessTravelTimes saaWitnessWeights y_hat +
        bendersSubgrad witnessTravelTimes saaWitnessWeights (by decide)
          saaWitnessWeights_ratioSum_le y_hat ⬝ᵥ (y_alt - y_hat) <
      saaSubproblemOpt witnessTravelTimes saaWitnessWeights y_alt := by
  intro y_hat y_alt τ_hat Λ
  have hpt : 0 ≤ τ_hat (Λ (critIdx1 4 saaWitnessWeights (by decide)
      saaWitnessWeights_ratioSum_le)) :=
    sum_nonneg fun a _ ↦ mul_nonneg (by fin_cases a <;> norm_num [y_hat])
      (by generalize Λ (critIdx1 4 saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le) = q
          fin_cases q <;> fin_cases a <;> norm_num [witnessTravelTimes])
  have hp := isSAAPrimalOptimal_saaOpt_unsorted (by decide) saaWitnessWeights_ratioSum_le τ_hat hpt
  have hd := isSAADualOptimal_saaOpt_unsorted (by decide) saaWitnessWeights_ratioSum_le τ_hat hpt
  have h1 := witness_critIdx_fin4.1; have h2 := witness_critIdx_fin4.2; rw [h1, h2] at hp
  refine ⟨hp, hd, saaSubproblemOpt_eq_bendersSubgrad_dotProduct witnessTravelTimes saaWitnessWeights
    (by decide) saaWitnessWeights_ratioSum_le y_hat hpt, ?_⟩
  let σ : Equiv.Perm (Fin 4) := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
  have hτ_inj : Function.Injective τ_hat := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | (norm_num [τ_hat, y_hat, witnessTravelTimes, arrivalTimeVec_def,
        Fin.sum_univ_two] at hab)
  have hΛ_eq : Λ = σ := Equiv.ext (congrFun (hτ_inj.comp_left
    (Tuple.unique_monotone (Tuple.monotone_sort τ_hat) (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        norm_num [Function.comp_apply, σ, τ_hat, y_hat, witnessTravelTimes,
          arrivalTimeVec_def, Fin.sum_univ_two]))))
  have hs : σ⁻¹ 0 = 3 ∧ σ⁻¹ 1 = 0 ∧ σ⁻¹ 2 = 2 ∧ σ⁻¹ 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hsub_val : saaSubproblemOpt witnessTravelTimes saaWitnessWeights y_hat +
      bendersSubgrad witnessTravelTimes saaWitnessWeights (by decide) saaWitnessWeights_ratioSum_le
        y_hat ⬝ᵥ (y_alt - y_hat) = 3 / 4 := by
    rw [saaSubproblemOpt_eq_bendersSubgrad_dotProduct witnessTravelTimes saaWitnessWeights
      (by decide) saaWitnessWeights_ratioSum_le y_hat hpt, dotProduct_sub]
    have hcut_eq : bendersSubgrad witnessTravelTimes saaWitnessWeights (by decide)
        saaWitnessWeights_ratioSum_le y_hat ⬝ᵥ y_alt = 3 / 4 := by
      simp only [dotProduct, bendersSubgrad_def, Fin.sum_univ_two, Fin.sum_univ_four]
      rw [show (fun r ↦ arrivalTimeVec y_hat (witnessTravelTimes r)) = τ_hat from rfl,
        show Tuple.sort τ_hat = Λ from rfl, hΛ_eq, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
      simp only [saaOptRho1, saaOptRho2, h1, h2]
      norm_num [witnessTravelTimes, saaWitnessWeights, y_alt]
    linarith
  have hd_alt : IsSAADualFeasible 4 saaWitnessWeights ![0, 1 / 4, 1 / 8, 0]
      ![1 / 4, 0, 0, 1 / 8] := by
    refine ⟨?_, ?_, fun q ↦ ?_, fun q ↦ ?_⟩ <;>
      first | (norm_num [Fin.sum_univ_four, saaWitnessWeights]; done) |
        (fin_cases q <;> norm_num [saaWitnessWeights])
  have halt_lb := saaDualObj_le_saaSubproblemOpt witnessTravelTimes hd_alt y_alt
  have hd_val : saaDualObj (fun q ↦ arrivalTimeVec y_alt (witnessTravelTimes q))
      ![0, 1 / 4, 1 / 8, 0] ![1 / 4, 0, 0, 1 / 8] = 5 / 4 := by
    norm_num [saaDualObj_def, Fin.sum_univ_four, y_alt, witnessTravelTimes,
      arrivalTimeVec_def, Fin.sum_univ_two]
  linarith

/-- Negative witness on `Q = 4`: the zero time window `[0, 0]` is strictly suboptimal for
`witnessTravelTimes` at `y_hat = ![1, 1]`. -/
theorem witness_not_isSAAPrimalOptimal_zero_fin4 :
    let y_hat : Fin 2 → ℝ := ![1, 1]
    let τ_hat : Fin 4 → ℝ := fun q ↦ arrivalTimeVec y_hat (witnessTravelTimes q)
    ¬ IsSAAPrimalOptimal τ_hat saaWitnessWeights 0 0 (fun _ ↦ 0) τ_hat := by
  intro y_hat τ_hat hopt
  have hle := hopt.2 0 10 (fun _ ↦ 0) (fun _ ↦ 0) (by
    refine ⟨⟨le_rfl, by norm_num⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun q ↦ ?_, fun q ↦ ?_⟩ <;>
      fin_cases q <;> norm_num [τ_hat, y_hat, witnessTravelTimes, arrivalTimeVec_def,
        Fin.sum_univ_two])
  norm_num [saaPrimalObj_def, Fin.sum_univ_four, τ_hat, y_hat, witnessTravelTimes,
    arrivalTimeVec_def, Fin.sum_univ_two, saaWitnessWeights] at hle

end Witnesses

end Papers.arxiv_2508_01032
