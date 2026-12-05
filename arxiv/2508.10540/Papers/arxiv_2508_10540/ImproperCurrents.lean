module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.BackwardRecursion
public import Papers.arxiv_2508_10540.CoefficientSystem
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Section 3 (Part IV): Improperness Decomposition and Source Erratum Counterexample

Formalizes the main improperness decomposition `J^μ = Ψ^μ + R^μ` (`\eqref{183}`–`\eqref{198}`),
the specialization to `noetherCurrent (boundaryCurrentBVert ...) 0`, the smooth Stueckelberg gauge
witness, and the compiling counterexample to the stray trailing `= 0` in Eq. `\eqref{a2}`
(`main.tex:136`) from Section 3 of Nuno Barros e Sá, *"Improper currents in theories with local
invariance"* (`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `improperOnShellCurrent`, `improperOnShellCurrent_eq_zero_of_isOnShell`: on-shell vanishing
  parcel `Ψ^{μ_0}` (`\eqref{187}`).
* `improperTrivialCurrent`, `spacetimeDiv_improperTrivialCurrent_eq_zero`: identically conserved
  (off-shell divergence-free) remainder parcel `R^{μ_0}` (`\eqref{188}`,
  `\eqref{194}`–`\eqref{198}`).
* `expandedCurrent_eq_improperOnShell_add_improperTrivial`, `improper_current_decomposition`,
  `improper_noetherCurrent_boundaryCurrentBVert`: full improperness decomposition theorem.
* `erratum_eq136_counterexample`, `improper_current_decomposition_nonvacuous`: Stueckelberg witness
  demonstrating joint non-vacuity and refuting the stray trailing `= 0` in `\eqref{a2}`.

Source discrepancies: `erratum_eq136_counterexample` exhibits a smooth locally invariant
Stueckelberg gauge
theory refuting the stray `= 0` at `main.tex:136`.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private def eSnoc {D k : ℕ} : ((Fin k → Fin D) × Fin D) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun γ ↦ (Fin.init γ, γ (Fin.last k)),
   fun _ ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp), Fin.snoc_init_self⟩

private def eCons {D k : ℕ} : (Fin D × (Fin k → Fin D)) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun γ ↦ (γ 0, Fin.tail γ),
   fun _ ↦ Prod.ext (by simp) (by simp), Fin.cons_self_tail⟩

private theorem partialDeriv_univ {D : ℕ} {ι : Type*} [Fintype ι] (ν : Fin D)
    {F : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ i, F i y) x = ∑ i, partialDeriv ν (F i) x :=
  partialDeriv_sum ν Finset.univ fun i _ ↦ (hF i).differentiable (by simp) x

private theorem sum_fin_sub_eq_zero {a b : ℕ} (h : a ≤ b) (F : Fin (a - b) → ℝ) :
    (∑ l : Fin (a - b), F l) = 0 :=
  Finset.sum_eq_zero fun l _ ↦ False.elim (by have hl := l.2; omega)

/-! ### 1. Improperness Decomposition `J^μ = Ψ^μ + R^μ` -/

/-- On-shell vanishing part `Ψ^{μ_0}` of the Noether current (Eq. (187)). -/
noncomputable def improperOnShellCurrent {D N A m n : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ) (_hmP : m ≤ P) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ l : Fin (m - i.1), (-1 : ℝ) ^ l.1 *
    ∑ α : Fin i.1 → Fin D, ∑ ν : Fin l.1 → Fin D,
      iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
        f I a ⟨i.1 + l.1 + 1, by omega⟩ (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
      iteratedPartial α (ε a) x

/-- Pointwise evaluation equation for `improperOnShellCurrent`. -/
theorem improperOnShellCurrent_apply {D N A m n : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ) (hmP : m ≤ P) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    improperOnShellCurrent L φ f ε P hmP μ₀ x =
      ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ l : Fin (m - i.1), (-1 : ℝ) ^ l.1 *
        ∑ α : Fin i.1 → Fin D, ∑ ν : Fin l.1 → Fin D,
          iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
            f I a ⟨i.1 + l.1 + 1, by omega⟩ (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
          iteratedPartial α (ε a) x := rfl

/-- `improperOnShellCurrent` is `C^∞` for smooth `L`, `φ`, `f`, `ε`. -/
theorem contDiff_top_improperOnShellCurrent {D N A m n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ} (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (P : ℕ) (hmP : m ≤ P) (μ₀ : Fin D) :
    ContDiff ℝ ∞ (improperOnShellCurrent L φ f ε P hmP μ₀) :=
  ContDiff.sum fun a _ ↦ ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦ contDiff_const.mul <|
    ContDiff.sum fun α _ ↦ ContDiff.sum fun ν _ ↦ (contDiff_top_iteratedPartial ν <|
      ContDiff.sum fun I _ ↦ (contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a _ _)).mul
        (contDiff_top_iteratedPartial α (hε a))

/-- `Ψ^{μ_0}` vanishes identically whenever `φ` is on-shell (`IsOnShell L φ`). -/
theorem improperOnShellCurrent_eq_zero_of_isOnShell {D N A m n : ℕ}
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    (f : SymCoeff D N A m) (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (P : ℕ) (hmP : m ≤ P) (hon : IsOnShell L φ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    improperOnShellCurrent L φ f ε P hmP μ₀ x = 0 := by
  rw [improperOnShellCurrent_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ <|
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun ν _ ↦ mul_eq_zero_of_left ?_ _
  rw [show (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
        f I a ⟨i.1 + l.1 + 1, by omega⟩ (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) = 0 from
      funext fun y ↦ Finset.sum_eq_zero fun I _ ↦ by rw [hon I y, zero_mul],
    iteratedPartial_zero]

/-- Identically conserved (off-shell divergence-free) remainder part `R^{μ_0}` (Eq. (188)). -/
noncomputable def improperTrivialCurrent {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 *
    ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
      iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
        (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
      iteratedPartial α (ε a) x

/-- Pointwise evaluation equation for `improperTrivialCurrent`. -/
theorem improperTrivialCurrent_apply {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    improperTrivialCurrent jCoeff ε μ₀ x =
      ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 *
        ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
          iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
            (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
          iteratedPartial α (ε a) x := rfl

/-- `improperTrivialCurrent` is `C^∞` for smooth `jCoeff` and `ε`. -/
theorem contDiff_top_improperTrivialCurrent {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a)) (μ₀ : Fin D) :
    ContDiff ℝ ∞ (improperTrivialCurrent jCoeff ε μ₀) :=
  ContDiff.sum fun a _ ↦ ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦ contDiff_const.mul <|
    ContDiff.sum fun α _ ↦ ContDiff.sum fun ν _ ↦
      (contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).mul
        (contDiff_top_iteratedPartial α (hε a))

private theorem sum_sum_const_mul_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {n : ℕ} (s : Fin n → ℝ) (G : (l : Fin n) → ι → (Fin l.1 → κ) → ℝ) (E : ι → ℝ) :
    (∑ α : ι, (∑ l : Fin n, s l * ∑ ν : Fin l.1 → κ, G l α ν) * E α) =
      ∑ l : Fin n, s l * ∑ α : ι, ∑ ν : Fin l.1 → κ, G l α ν * E α := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul]

/-- Off-shell current decomposition `J^{μ_0} = Ψ^{μ_0} + R^{μ_0}` (Eq. (183)). -/
theorem expandedCurrent_eq_improperOnShell_add_improperTrivial {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    expandedCurrent jCoeff ε μ₀ x =
      improperOnShellCurrent L φ f ε P hmP μ₀ x +
      improperTrivialCurrent jCoeff ε μ₀ x := by
  rw [expandedCurrent_apply, improperOnShellCurrent_apply, improperTrivialCurrent_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoef := fun α : Fin i.1 → Fin D ↦
    jCoeff_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a i (Fin.snoc α μ₀) x
  simp_rw [hcoef, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg₂ (· + ·)
    (sum_sum_const_mul_sum_mul (fun l : Fin (m - i.1) ↦ (-1 : ℝ) ^ l.1)
      (fun l α ν ↦ iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
        f I a ⟨i.1 + l.1 + 1, by omega⟩ (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x)
      (fun α ↦ iteratedPartial α (ε a) x))
    (sum_sum_const_mul_sum_mul (fun j : Fin (P + 1 - i.1) ↦ (-1 : ℝ) ^ j.1)
      (fun j α ν ↦ iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
        (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x)
      (fun α ↦ iteratedPartial α (ε a) x))

/-- Off-shell divergence vanishing `∂_{μ_0} R^{μ_0} = 0` for ANY smooth `jCoeff` (Eqs. 194–198). -/
theorem spacetimeDiv_improperTrivialCurrent_eq_zero {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (improperTrivialCurrent jCoeff ε) x = 0 := by
  rw [spacetimeDiv_apply]
  have hpd : ∀ μ₀ : Fin D, partialDeriv μ₀ (improperTrivialCurrent jCoeff ε μ₀) x =
      ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 *
        ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
          (iteratedPartial (Fin.cons μ₀ ν) (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
            (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x * iteratedPartial α (ε a) x +
          iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
            (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
            iteratedPartial (Fin.snoc α μ₀) (ε a) x) := fun μ₀ ↦ by
    rw [show improperTrivialCurrent jCoeff ε μ₀ = fun y ↦ ∑ a : Fin A, ∑ i : Fin (P + 1),
        ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 * ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
          iteratedPartial ν (fun z ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
            (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) z) y *
          iteratedPartial α (ε a) y from rfl,
      partialDeriv_univ μ₀ fun a ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        contDiff_const.mul <| ContDiff.sum fun α _ ↦ ContDiff.sum fun ν _ ↦
          (contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).mul
            (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partialDeriv_univ μ₀ fun i ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul <|
      ContDiff.sum fun α _ ↦ ContDiff.sum fun ν _ ↦
        (contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).mul
          (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_univ μ₀ fun j ↦ contDiff_const.mul <|
      ContDiff.sum fun α _ ↦ ContDiff.sum fun ν _ ↦
        (contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).mul
          (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_univ μ₀ fun α ↦ ContDiff.sum fun ν _ ↦
      (contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).mul
        (contDiff_top_iteratedPartial α (hε a))]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDeriv_univ μ₀ fun ν ↦
      (contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).mul
        (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [partialDeriv_mul μ₀
      ((contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a _ _)).differentiable
        (by simp) x)
      ((contDiff_top_iteratedPartial α (hε a)).differentiable (by simp) x),
      ← iteratedPartial_cons, ← iteratedPartial_cons, iteratedPartial_snoc_eq_cons α μ₀ (hε a) x]
  simp_rw [hpd]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  let T1 : ℕ → ℕ → ℝ := fun i j ↦ if hij : i + j < P + 1 then
    (-1 : ℝ) ^ j * ∑ α : Fin i → Fin D, ∑ γ : Fin (j + 1) → Fin D,
      iteratedPartial γ (fun y ↦ currentRemPart jCoeff a ⟨i + j, hij⟩
        (appendAfterCurrentIdx (Fin.snoc α (γ 0)) (Fin.tail γ)) y) x *
        iteratedPartial α (ε a) x else 0
  let T2 : ℕ → ℕ → ℝ := fun i j ↦ if hij : i + j < P + 1 then
    (-1 : ℝ) ^ j * ∑ β : Fin (i + 1) → Fin D, ∑ ν : Fin j → Fin D,
      iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i + j, hij⟩
        (appendAfterCurrentIdx β ν) y) x * iteratedPartial β (ε a) x else 0
  have hT1_alt : ∀ (i : Fin (P + 1)) (j : Fin (P + 1 - i.1)),
      (-1 : ℝ) ^ j.1 * ∑ μ₀ : Fin D, ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
        iteratedPartial (Fin.cons μ₀ ν) (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x * iteratedPartial α (ε a) x =
      T1 i.1 j.1 := fun i j ↦ by
    have hij : i.1 + j.1 < P + 1 := by omega
    simp only [T1, hij, ↓reduceDIte]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [← Finset.sum_mul]; congr 1
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (eCons (D := D) (k := j.1)) _ _ fun p ↦ ?_
    simp [eCons]
  have hT2_alt : ∀ (i : Fin (P + 1)) (j : Fin (P + 1 - i.1)),
      (-1 : ℝ) ^ j.1 * ∑ μ₀ : Fin D, ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x * iteratedPartial (Fin.snoc α μ₀) (ε a) x =
      T2 i.1 j.1 := fun i j ↦ by
    have hij : i.1 + j.1 < P + 1 := by omega
    simp only [T2, hij, ↓reduceDIte]; congr 1
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (eSnoc (D := D) (k := i.1)) _ _ fun p ↦ ?_
    simp [eSnoc]
  have hT1_zero : ∀ j : ℕ, (hjP : j < P + 1) → T1 0 j = 0 := fun j hjP ↦ by
    simp only [T1, show 0 + j < P + 1 by omega, ↓reduceDIte]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin D)
        (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      iteratedPartial_zero_order, ← Finset.sum_mul]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    have hcon : ∀ γ : Fin (j + 1) → Fin D, (fun y ↦ currentRemPart jCoeff a ⟨0 + j, by omega⟩
        (appendAfterCurrentIdx (Fin.snoc (Fin.elim0 : Fin 0 → Fin D) (γ 0))
          (Fin.tail γ)) y) = fun y ↦ currentRemPart jCoeff a ⟨j, hjP⟩ γ y := fun γ ↦ by
      ext y
      refine currentCoeff_congr (currentRemPart jCoeff) a (Nat.zero_add j) ?_ y
      have hsn : Fin.snoc (Fin.elim0 : Fin 0 → Fin D) (γ 0) = fun _ : Fin 1 ↦ γ 0 :=
        funext fun _ ↦ rfl
      rw [hsn, appendAfterCurrentIdx_single_eq_cons, Fin.cons_self_tail]
    simp_rw [hcon]
    exact sum_iteratedPartial_eq_zero_of_symmetrizeTensor_eq_zero
      (T := fun γ y ↦ currentRemPart jCoeff a ⟨j, hjP⟩ γ y)
      (fun γ ↦ contDiff_top_currentRemPart hj a ⟨j, hjP⟩ γ)
      (fun y γ ↦ symmetrizeTensor_currentRemPart jCoeff a ⟨j, hjP⟩ γ y) x
  have hT2_zero : ∀ i : ℕ, (hiP : i < P + 1) → T2 i 0 = 0 := fun i hiP ↦ by
    simp only [T2, Nat.add_zero, hiP, ↓reduceDIte, pow_zero, one_mul, Fintype.sum_unique,
      iteratedPartial_zero_order, appendAfterCurrentIdx_zero]
    exact sum_mul_eq_zero_of_symmetrizeTensor_eq_zero
      (T := fun β ↦ currentRemPart jCoeff a ⟨i, hiP⟩ β x)
      (S := fun β ↦ iteratedPartial β (ε a) x)
      (symmetrizeTensor_currentRemPart jCoeff a ⟨i, hiP⟩ · x)
      (fun σ β ↦ iteratedPartial_comp_perm β σ (hε a) x)
  have htel : ∀ i j : ℕ, (hij : i + j + 1 < P + 1) → T1 (i + 1) j + T2 i (j + 1) = 0 := by
    intro i j hij
    have hi1 : i + 1 + j < P + 1 := by omega
    have hj1 : i + (j + 1) < P + 1 := by omega
    simp only [T1, T2, hi1, hj1, ↓reduceDIte]
    have hsgn : (-1 : ℝ) ^ (j + 1) = -(-1 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [hsgn, neg_mul, ← sub_eq_add_neg, sub_eq_zero]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    congr 1
    have hc : appendAfterCurrentIdx (Fin.snoc β (γ 0)) (Fin.tail γ) =
        appendAfterCurrentIdx β γ ∘ finCongr (by omega) := by
      rw [appendAfterCurrentIdx_snoc_eq_cons]; funext ⟨k, hk⟩
      dsimp only [Function.comp_apply, finCongr_apply]
      congr 1; funext ⟨r, hr⟩; simp [Fin.cons_self_tail]
    exact congrArg (iteratedPartial γ · x) (funext fun y ↦
      currentCoeff_congr (currentRemPart jCoeff) a (by dsimp only; omega) hc y)
  have hS1 : ∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), T1 i.1 j.1 =
      ∑ i : Fin P, ∑ j : Fin (P - i.1), T1 (i.1 + 1) j.1 := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
    rw [Finset.sum_eq_zero fun j _ ↦ hT1_zero j.1 j.2, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (n := P + 1 - (i.1 + 1)),
      Fin.sum_univ_eq_sum_range (n := P - i.1),
      show P + 1 - (i.1 + 1) = P - i.1 from by omega]
  have hS2 : ∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), T2 i.1 j.1 =
      ∑ i : Fin P, ∑ j : Fin (P - i.1), T2 i.1 (j.1 + 1) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : ∑ j : Fin (P + 1 - P), T2 P j.1 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [show j.1 = 0 from by have := j.2; omega]; exact hT2_zero P (Nat.lt_succ_self P)
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_equiv (finCongr (by omega : P + 1 - i.1 = (P - i.1) + 1)) _
      (fun k : Fin ((P - i.1) + 1) ↦ T2 i.1 k.1) (fun _ ↦ by simp),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hT2_zero i.1 (by omega), zero_add]
  have hsplit : (∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 * ∑ μ₀ : Fin D,
      ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
        (iteratedPartial (Fin.cons μ₀ ν) (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x * iteratedPartial α (ε a) x +
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
          iteratedPartial (Fin.snoc α μ₀) (ε a) x)) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), T1 i.1 j.1) +
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), T2 i.1 j.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_add_distrib, mul_add]
    rw [hT1_alt i j, hT2_alt i j]
  have houter : (∑ μ₀ : Fin D, ∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 *
      ∑ α : Fin i.1 → Fin D, ∑ ν : Fin j.1 → Fin D,
        (iteratedPartial (Fin.cons μ₀ ν) (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x * iteratedPartial α (ε a) x +
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx (Fin.snoc α μ₀) ν) y) x *
          iteratedPartial (Fin.snoc α μ₀) (ε a) x)) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), T1 i.1 j.1) +
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1 - i.1), T2 i.1 j.1) := by
    rw [← hsplit, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [houter, hS1, hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ htel i.1 j.1 (by omega)

/-- Main Theorem of Section 3 (`improper_current_decomposition`): for any locally invariant
smooth theory, the expanded Noether current decomposes as `J^μ = Ψ^μ + R^μ`, where `Ψ^μ`
vanishes on-shell and `R^μ` has identically vanishing divergence off-shell. -/
theorem improper_current_decomposition {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (hε : ∀ a, ContDiff ℝ ∞ (ε a)) :
    (∀ μ₀ x, expandedCurrent jCoeff ε μ₀ x =
      improperOnShellCurrent L φ f ε P hmP μ₀ x + improperTrivialCurrent jCoeff ε μ₀ x) ∧
    (IsOnShell L φ → ∀ μ₀ x, improperOnShellCurrent L φ f ε P hmP μ₀ x = 0) ∧
    (∀ x, spacetimeDiv (improperTrivialCurrent jCoeff ε) x = 0) :=
  ⟨fun μ₀ x ↦ expandedCurrent_eq_improperOnShell_add_improperTrivial hmP hL hφ hf hf_sym hj
      hj_pref hinv ε μ₀ x,
    fun hon μ₀ x ↦ improperOnShellCurrent_eq_zero_of_isOnShell f ε P hmP hon μ₀ x,
    fun x ↦ spacetimeDiv_improperTrivialCurrent_eq_zero hj hε x⟩

/-- Direct specialization to
`noetherCurrent (boundaryCurrentBVert L φ (localSymmetryVariation f ε)) 0`. -/
theorem improper_noetherCurrent_boundaryCurrentBVert {D N A m n : ℕ}
    {L : JetFiber D N (n + 1) → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (boundaryCurrentBVert L φ (localSymmetryVariation f ε)) x = 0)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (hε : ∀ a, ContDiff ℝ ∞ (ε a)) :
    (∀ μ₀ x, noetherCurrent (boundaryCurrentBVert L φ (localSymmetryVariation f ε)) 0 μ₀ x =
      improperOnShellCurrent L φ f ε (m + n) (Nat.le_add_right m n) μ₀ x +
      improperTrivialCurrent (bVertJetCoeff L φ f) ε μ₀ x) ∧
    (IsOnShell L φ → ∀ μ₀ x,
      improperOnShellCurrent L φ f ε (m + n) (Nat.le_add_right m n) μ₀ x = 0) ∧
    (∀ x, spacetimeDiv (improperTrivialCurrent (bVertJetCoeff L φ f) ε) x = 0) := by
  have hinv' : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent (bVertJetCoeff L φ f) ε) x = 0 := fun ε' hε' hsupp x ↦ by
    have hEq : boundaryCurrentBVert L φ (localSymmetryVariation f ε') =
        expandedCurrent (bVertJetCoeff L φ f) ε' := funext fun μ₀ ↦ funext fun y ↦
      boundaryCurrentBVert_eq_expandedCurrent hL hφ hf hε' μ₀ y
    rw [← hEq]; exact hinv ε' hε' hsupp x
  have hdec := improper_current_decomposition (Nat.le_add_right m n) hL hφ hf hf_sym
    (contDiff_top_bVertJetCoeff hL hφ hf) (isPrefixSymmetric_bVertJetCoeff L φ f) hinv' ε hε
  refine ⟨fun μ₀ x ↦ ?_, hdec.2.1, hdec.2.2⟩
  rw [noetherCurrent_apply, Pi.zero_apply, Pi.zero_apply, add_zero,
    boundaryCurrentBVert_eq_expandedCurrent hL hφ hf hε μ₀ x]
  exact hdec.1 μ₀ x

/-! ### 2. Source Erratum Witness (`main.tex:136`) and Joint Non-Vacuity -/

private noncomputable def stueckelbergJetCoord (I : Fin 2) (k : Fin 2) (μ : Fin k.1 → Fin 1) :
    JetFiber 1 2 1 →L[ℝ] ℝ :=
  let p1 : JetFiber 1 2 1 →L[ℝ] ((k' : Fin 2) → (Fin k'.1 → Fin 1) → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ (k' : Fin 2) → (Fin k'.1 → Fin 1) → ℝ) I
  let p2 : ((k' : Fin 2) → (Fin k'.1 → Fin 1) → ℝ) →L[ℝ] ((Fin k.1 → Fin 1) → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun k' : Fin 2 ↦ (Fin k'.1 → Fin 1) → ℝ) k
  let p3 : ((Fin k.1 → Fin 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k.1 → Fin 1 ↦ ℝ) μ
  p3.comp (p2.comp p1)

private theorem stueckelbergJetCoord_apply (I : Fin 2) (k : Fin 2) (μ : Fin k.1 → Fin 1)
    (j : JetFiber 1 2 1) :
    stueckelbergJetCoord I k μ j = j I k μ := rfl

private noncomputable def stueckelbergLagrangian : JetFiber 1 2 1 → ℝ :=
  fun j ↦ (1 / 2 : ℝ) * (j 1 1 (fun _ ↦ 0) - j 0 0 Fin.elim0) ^ 2

private noncomputable def stueckelbergSymCoeff : SymCoeff 1 2 1 1 :=
  fun I _ k _ _ ↦ match I.1, k.1 with
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 0

private def stueckelbergField : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun _ ↦ 1, fun _ ↦ 0]

private theorem contDiff_top_stueckelbergLagrangian : ContDiff ℝ ∞ stueckelbergLagrangian := by
  let c1 := stueckelbergJetCoord 1 1 (fun _ ↦ 0)
  let c0 := stueckelbergJetCoord 0 0 Fin.elim0
  have hEq : stueckelbergLagrangian = fun j ↦ (1 / 2 : ℝ) * (c1 j - c0 j) ^ 2 := rfl
  rw [hEq]; exact contDiff_const.mul ((c1.contDiff.sub c0.contDiff).pow 2)

private theorem stueckelberg_fderiv (j v : JetFiber 1 2 1) :
    fderiv ℝ stueckelbergLagrangian j v =
      (j 1 1 (fun _ ↦ 0) - j 0 0 Fin.elim0) * (v 1 1 (fun _ ↦ 0) - v 0 0 Fin.elim0) := by
  let g : JetFiber 1 2 1 →L[ℝ] ℝ :=
    stueckelbergJetCoord 1 1 (fun _ ↦ 0) - stueckelbergJetCoord 0 0 Fin.elim0
  have hL_eq : stueckelbergLagrangian = fun w ↦ (1 / 2 : ℝ) * (g w * g w) := by
    ext w; simp [stueckelbergLagrangian, g, sq, stueckelbergJetCoord_apply]
  have hd : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * (g w * g w)) ((g j) • g) j := by
    have hmul : HasFDerivAt (fun w ↦ g w * g w) (g j • g + g j • g) j :=
      g.hasFDerivAt.mul g.hasFDerivAt
    have hsc := hmul.const_mul (1 / 2 : ℝ)
    convert hsc using 1; ext w; simp [g]; ring
  rw [hL_eq, hd.fderiv]; rfl

private theorem stueckelberg_lp (y : EuclideanSpace ℝ (Fin 1)) :
    (lagrangianJetPartial stueckelbergLagrangian 0 0 Fin.elim0
        (jetProlongation stueckelbergField y) = 1) ∧
    (∀ μ, lagrangianJetPartial stueckelbergLagrangian 0 1 μ
        (jetProlongation stueckelbergField y) = 0) ∧
    (lagrangianJetPartial stueckelbergLagrangian 1 0 Fin.elim0
        (jetProlongation stueckelbergField y) = 0) ∧
    (∀ μ, lagrangianJetPartial stueckelbergLagrangian 1 1 μ
        (jetProlongation stueckelbergField y) = -1) := by
  have hjet : jetProlongation (n := 1) stueckelbergField y 1 1 (fun _ ↦ 0) -
      jetProlongation (n := 1) stueckelbergField y 0 0 Fin.elim0 = -1 := by
    simp only [jetProlongation_apply, iteratedPartial_one, iteratedPartial_zero_order,
      stueckelbergField, Matrix.cons_val_one, Matrix.cons_val_zero, partialDeriv_const, zero_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lagrangianJetPartial_apply,
      symmetrizeTensor_eq_self (fun σ μ ↦ congrArg _ (Subsingleton.elim (μ ∘ σ) μ)),
      stueckelberg_fderiv, hjet,
      jetUnit_apply_of_ne_order 0 1 (by decide), jetUnit_apply_same_order]
    simp
  · intro μ; rw [lagrangianJetPartial_apply, symmetrizeTensor_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
    rw [stueckelberg_fderiv, jetUnit_apply_of_ne_field (by decide),
      jetUnit_apply_of_ne_order 0 0 (by decide), sub_self, mul_zero]
  · rw [lagrangianJetPartial_apply,
      symmetrizeTensor_eq_self (fun σ μ ↦ congrArg _ (Subsingleton.elim (μ ∘ σ) μ)),
      stueckelberg_fderiv, jetUnit_apply_of_ne_order 1 1 (by decide),
      jetUnit_apply_of_ne_field (by decide), sub_self, mul_zero]
  · intro μ; rw [lagrangianJetPartial_apply, symmetrizeTensor_apply]
    simp only [Fin.val_one]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
        (fun σ _ h ↦ absurd (Subsingleton.elim σ 1) h)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Nat.factorial_one, Nat.cast_one, inv_one, one_mul, stueckelberg_fderiv, hjet]
    have hμ : μ ∘ (1 : Equiv.Perm (Fin 1)) = fun _ ↦ 0 :=
      funext fun _ ↦ Fin.fin_one_eq_zero _
    rw [hμ, jetUnit_apply_same_order, jetUnit_apply_of_ne_order 1 0 (by decide)]
    simp

private theorem stueckelberg_el_and_bvert (ε : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (eulerLagrangeExpr stueckelbergLagrangian stueckelbergField 0 x = 1) ∧
    (eulerLagrangeExpr stueckelbergLagrangian stueckelbergField 1 x = 0) ∧
    (boundaryCurrentBVert stueckelbergLagrangian stueckelbergField
      (localSymmetryVariation stueckelbergSymCoeff ε) 0 x = ε 0 x) ∧
    (∑ I : Fin 2, eulerLagrangeExpr stueckelbergLagrangian stueckelbergField I x *
        localSymmetryVariation stueckelbergSymCoeff ε I x -
      spacetimeDiv (boundaryCurrentBVert stueckelbergLagrangian stueckelbergField
        (localSymmetryVariation stueckelbergSymCoeff ε)) x = 0) := by
  have hel0 : eulerLagrangeExpr stueckelbergLagrangian stueckelbergField 0 x = 1 := by
    rw [eulerLagrangeExpr_apply, Fin.sum_univ_two]
    have h00 : (∑ μ : Fin (0 : Fin 2).1 → Fin 1,
        iteratedPartial μ (fun y ↦ lagrangianJetPartial stueckelbergLagrangian 0 0 μ
          (jetProlongation stueckelbergField y)) x) = 1 := by
      rw [Fintype.sum_unique, iteratedPartial_zero_order]
      have hμ : (default : Fin (0 : Fin 2).1 → Fin 1) = Fin.elim0 := Subsingleton.elim _ _
      rw [hμ]; exact (stueckelberg_lp x).1
    have h01 : (∑ μ : Fin (1 : Fin 2).1 → Fin 1,
        iteratedPartial μ (fun y ↦ lagrangianJetPartial stueckelbergLagrangian 0 1 μ
          (jetProlongation stueckelbergField y)) x) = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [show (fun y ↦ lagrangianJetPartial stueckelbergLagrangian 0 1 μ
          (jetProlongation stueckelbergField y)) = 0 from funext fun y ↦ (stueckelberg_lp y).2.1 μ,
          iteratedPartial_zero]
    rw [h00, h01]; simp
  have hel1 : eulerLagrangeExpr stueckelbergLagrangian stueckelbergField 1 x = 0 := by
    rw [eulerLagrangeExpr_apply, Fin.sum_univ_two]
    have h10 : (∑ μ : Fin (0 : Fin 2).1 → Fin 1,
        iteratedPartial μ (fun y ↦ lagrangianJetPartial stueckelbergLagrangian 1 0 μ
          (jetProlongation stueckelbergField y)) x) = 0 := by
      rw [Fintype.sum_unique, iteratedPartial_zero_order]
      have hμ : (default : Fin (0 : Fin 2).1 → Fin 1) = Fin.elim0 := Subsingleton.elim _ _
      rw [hμ]; exact (stueckelberg_lp x).2.2.1
    have h11 : (∑ μ : Fin (1 : Fin 2).1 → Fin 1,
        iteratedPartial μ (fun y ↦ lagrangianJetPartial stueckelbergLagrangian 1 1 μ
          (jetProlongation stueckelbergField y)) x) = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [show (fun y ↦ lagrangianJetPartial stueckelbergLagrangian 1 1 μ
          (jetProlongation stueckelbergField y)) = fun _ ↦ (-1 : ℝ) from
            funext fun y ↦ (stueckelberg_lp y).2.2.2 μ,
          iteratedPartial_one, partialDeriv_const]
    rw [h10, h11]; simp
  have hvar0 : ∀ y, localSymmetryVariation stueckelbergSymCoeff ε 0 y = partialDeriv 0 (ε 0) y := by
    intro y; rw [localSymmetryVariation_apply, Fintype.sum_unique, Fin.sum_univ_two]
    simp [stueckelbergSymCoeff]
  have hvar1 : ∀ y, localSymmetryVariation stueckelbergSymCoeff ε 1 y = ε 0 y := by
    intro y; rw [localSymmetryVariation_apply, Fintype.sum_unique, Fin.sum_univ_two]
    simp [stueckelbergSymCoeff]
  have hb : ∀ y, boundaryCurrentBVert stueckelbergLagrangian stueckelbergField
      (localSymmetryVariation stueckelbergSymCoeff ε) 0 y = ε 0 y := fun y ↦ by
    rw [boundaryCurrentBVert_apply, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.zero_add]
    have hi : ∀ (I : Fin 2), ∑ i : Fin 1, (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose 1 (i.1 + 1) : ℝ) *
          ∑ α : Fin i.1 → Fin 1, ∑ β : Fin (0 - i.1) → Fin 1,
            iteratedPartial α (fun z ↦ lagrangianJetPartial stueckelbergLagrangian I
              ⟨0 + 1, by omega⟩
              ((Fin.cons 0 (Fin.append α β)) ∘ finCongr (by
                have hi0 : i.1 ≤ 0 := Nat.lt_succ_iff.mp i.2
                dsimp only; omega))
              (jetProlongation stueckelbergField z) *
              iteratedPartial β (localSymmetryVariation stueckelbergSymCoeff ε I) z) y =
        -(lagrangianJetPartial stueckelbergLagrangian I 1 (fun _ ↦ 0)
            (jetProlongation stueckelbergField y) *
          localSymmetryVariation stueckelbergSymCoeff ε I y) := fun I ↦ by
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.zero_add, pow_one, Nat.choose_self, Nat.cast_one, mul_one]
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 1)
          (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 1)
          (fun β _ h ↦ absurd (Subsingleton.elim β Fin.elim0) h)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        iteratedPartial_zero_order]
      have hidx : (Fin.cons (0 : Fin 1) (Fin.append (Fin.elim0 : Fin 0 → Fin 1)
          (Fin.elim0 : Fin 0 → Fin 1)) ∘ finCongr (by omega : 1 = 0 + (0 - 0) + 1)) =
          fun _ : Fin 1 ↦ 0 := funext fun _ ↦ Fin.fin_one_eq_zero _
      rw [hidx, neg_one_mul]; rfl
    rw [hi 0, hi 1, (stueckelberg_lp y).2.1, (stueckelberg_lp y).2.2.2, hvar1 y]
    ring
  refine ⟨hel0, hel1, hb x, ?_⟩
  rw [Fin.sum_univ_two, hel0, hel1, one_mul, zero_mul, add_zero, hvar0 x, spacetimeDiv_apply,
    Fintype.sum_unique]
  change partialDeriv 0 (ε 0) x - partialDeriv 0 (boundaryCurrentBVert stueckelbergLagrangian
    stueckelbergField (localSymmetryVariation stueckelbergSymCoeff ε) 0) x = 0
  rw [show boundaryCurrentBVert stueckelbergLagrangian stueckelbergField
    (localSymmetryVariation stueckelbergSymCoeff ε) 0 = ε 0 from funext hb, sub_self]

private theorem stueckelberg_setup :
    let jCoeff := bVertJetCoeff stueckelbergLagrangian stueckelbergField stueckelbergSymCoeff
    (∀ I, ContDiff ℝ ∞ (stueckelbergField I)) ∧
    (∀ I a k μ, ContDiff ℝ ∞ (stueckelbergSymCoeff I a k μ)) ∧
    (∀ I a k x, IsTotallySymmetric (fun α ↦ stueckelbergSymCoeff I a k α x)) ∧
    (∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) ∧
    (∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x)) ∧
    (∀ ε : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin 2, eulerLagrangeExpr stueckelbergLagrangian stueckelbergField I x *
          localSymmetryVariation stueckelbergSymCoeff ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0) := by
  intro jCoeff
  have hφ : ∀ I, ContDiff ℝ ∞ (stueckelbergField I) := fun I ↦ by
    fin_cases I <;> exact contDiff_const
  have hf : ∀ I a k μ, ContDiff ℝ ∞ (stueckelbergSymCoeff I a k μ) := fun I a k μ ↦ by
    change ContDiff ℝ ∞ (fun _ ↦ match I.1, k.1 with | 0, 1 => (1 : ℝ) | 1, 0 => 1 | _, _ => 0)
    exact contDiff_const
  have hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ stueckelbergSymCoeff I a k α x) :=
    fun _ _ _ _ _ _ ↦ rfl
  refine ⟨hφ, hf, hf_sym, contDiff_top_bVertJetCoeff contDiff_top_stueckelbergLagrangian hφ hf,
    isPrefixSymmetric_bVertJetCoeff stueckelbergLagrangian stueckelbergField stueckelbergSymCoeff,
    fun ε hε _ x ↦ ?_⟩
  have hEq : expandedCurrent jCoeff ε = boundaryCurrentBVert stueckelbergLagrangian
      stueckelbergField (localSymmetryVariation stueckelbergSymCoeff ε) := funext fun μ₀ ↦
    funext fun y ↦ (boundaryCurrentBVert_eq_expandedCurrent contDiff_top_stueckelbergLagrangian
      hφ hf hε μ₀ y).symm
  rw [hEq]; exact (stueckelberg_el_and_bvert ε x).2.2.2

/-- **Source Erratum Counterexample (`main.tex:136`)**: on the smooth `C^∞` quadratic Stueckelberg
gauge theory `L(A, θ, ∂A, ∂θ) = (1/2)(∂_0 θ - A)^2` (`D = 1, N = 2, A = 1, m = 1, P = 1`),
local invariance holds identically for all `ε` (`K = 0`), yet at `i = 0 < m` and smooth field
`(A, θ) = (1, 0)`, both `j^{(0)}` and `∑_I (δL/δφ_I) f_I^0 - ∂_0 j^{0 0}` equal `1 ≠ 0`,
refuting the stray trailing `= 0` printed at the end of Eq. `\eqref{a2}` (`main.tex:136`). -/
theorem erratum_eq136_counterexample :
    ∃ (L : JetFiber 1 2 1 → ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : SymCoeff 1 2 1 1) (jCoeff : CurrentCoeff 1 1 1),
      ContDiff ℝ ∞ L ∧ (∀ I, ContDiff ℝ ∞ (φ I)) ∧
      (∀ I a k μ, ContDiff ℝ ∞ (f I a k μ)) ∧
      (∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x)) ∧
      (∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) ∧
      (∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x)) ∧
      (∀ ε : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
        ∀ x, ∑ I : Fin 2, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
          spacetimeDiv (expandedCurrent jCoeff ε) x = 0) ∧
      (symmetrizeTensor (fun γ ↦ jCoeff 0 ⟨0, by omega⟩ γ 0) (fun _ ↦ 0) =
        ∑ I : Fin 2, eulerLagrangeExpr L φ I 0 * f I 0 ⟨1, by omega⟩ (fun _ ↦ 0) 0 -
          ∑ ν : Fin 1, partialDeriv ν (fun y ↦ jCoeff 0 ⟨1, by omega⟩
            (Fin.snoc (fun _ ↦ 0) ν) y) 0) ∧
      symmetrizeTensor (fun γ ↦ jCoeff 0 ⟨0, by omega⟩ γ 0) (fun _ ↦ 0) ≠ 0 := by
  let jCoeff := bVertJetCoeff stueckelbergLagrangian stueckelbergField stueckelbergSymCoeff
  obtain ⟨hφ_cd, hf_cd, hf_sym, hj_cd, hj_pref, hinv⟩ := stueckelberg_setup
  have hb0 : ∀ y, jCoeff 0 ⟨1, by omega⟩ (Fin.snoc (fun _ : Fin 1 ↦ 0) 0) y = 0 := fun y ↦ by
    have htop :=
      jet_coeff_sym_top_of_local_invariance (le_refl 1) hj_cd hinv 0 (fun _ : Fin 2 ↦ 0) y
    have hsym_eq : symmetrizeTensor (fun γ : Fin 2 → Fin 1 ↦ jCoeff 0 ⟨1, by omega⟩ γ y)
        (fun _ ↦ 0) = jCoeff 0 ⟨1, by omega⟩ (fun _ ↦ 0) y :=
      symmetrizeTensor_eq_self (fun σ γ ↦ congrArg _ (funext fun _ ↦ Subsingleton.elim _ _)) _
    rw [hsym_eq] at htop; convert htop using 2
  refine ⟨stueckelbergLagrangian, stueckelbergField, stueckelbergSymCoeff, jCoeff,
    contDiff_top_stueckelbergLagrangian, hφ_cd, hf_cd, hf_sym, hj_cd, hj_pref, hinv,
    jet_coeff_sym_low_of_local_invariance (le_refl 1) hf_sym hj_cd hj_pref hinv
      0 ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ 0) 0, ?_⟩
  rw [jet_coeff_sym_low_of_local_invariance (le_refl 1) hf_sym hj_cd hj_pref hinv
    0 ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ 0) 0, Fin.sum_univ_two,
    (stueckelberg_el_and_bvert (fun _ _ ↦ 0) 0).1,
    (stueckelberg_el_and_bvert (fun _ _ ↦ 0) 0).2.1, Fin.sum_univ_one]
  simp only [Fin.isValue, one_mul, zero_mul, add_zero]
  rw [show (fun y ↦ jCoeff 0 ⟨0 + 1, by omega⟩ (Fin.snoc (fun _ : Fin 1 ↦ 0) 0) y) = 0 from
    funext hb0, partialDeriv_zero, sub_zero]
  simp [stueckelbergSymCoeff]

/-- Joint non-vacuity witness for `improper_current_decomposition` and
`improper_noetherCurrent_boundaryCurrentBVert` on the smooth Stueckelberg gauge theory. -/
theorem improper_current_decomposition_nonvacuous :
    ∃ (L : JetFiber 1 2 1 → ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : SymCoeff 1 2 1 1) (jCoeff : CurrentCoeff 1 1 1),
      ContDiff ℝ ∞ L ∧ (∀ I, ContDiff ℝ ∞ (φ I)) ∧
      (∀ I a k μ, ContDiff ℝ ∞ (f I a k μ)) ∧
      (∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x)) ∧
      (∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) ∧
      (∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x)) ∧
      (∀ ε : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
        ∀ x, ∑ I : Fin 2, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
          spacetimeDiv (expandedCurrent jCoeff ε) x = 0) ∧
      (∃ ε : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ, (∀ a, ContDiff ℝ ∞ (ε a)) ∧
        expandedCurrent jCoeff ε 0 0 ≠ 0 ∧
        improperOnShellCurrent L φ f ε 1 (le_refl 1) 0 0 ≠ 0 ∧
        spacetimeDiv (improperTrivialCurrent jCoeff ε) 0 = 0) := by
  let jCoeff := bVertJetCoeff stueckelbergLagrangian stueckelbergField stueckelbergSymCoeff
  obtain ⟨hφ_cd, hf_cd, hf_sym, hj_cd, hj_pref, hinv⟩ := stueckelberg_setup
  let ε : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  have hε : ∀ a, ContDiff ℝ ∞ (ε a) := fun _ ↦ contDiff_const
  have hJ1 : expandedCurrent jCoeff ε 0 0 = 1 := by
    rw [← boundaryCurrentBVert_eq_expandedCurrent contDiff_top_stueckelbergLagrangian
      hφ_cd hf_cd hε 0 0]
    exact (stueckelberg_el_and_bvert ε 0).2.2.1
  have hPsi1 : improperOnShellCurrent stueckelbergLagrangian stueckelbergField
      stueckelbergSymCoeff ε 1 (le_refl 1) 0 0 = 1 := by
    rw [improperOnShellCurrent_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero]
    have h0 : (∑ l : Fin 1, (-1 : ℝ) ^ l.1 *
        ∑ α : Fin 0 → Fin 1, ∑ ν : Fin l.1 → Fin 1,
          iteratedPartial ν (fun y ↦ ∑ I : Fin 2, eulerLagrangeExpr stueckelbergLagrangian
            stueckelbergField I y * stueckelbergSymCoeff I 0 ⟨0 + l.1 + 1, by omega⟩
              (appendAfterCurrentIdx (Fin.snoc α 0) ν) y) 0 * iteratedPartial α (ε 0) 0) = 1 := by
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_mul, Fintype.sum_unique, iteratedPartial_zero_order,
        Fin.sum_univ_two, (stueckelberg_el_and_bvert ε _).1, (stueckelberg_el_and_bvert ε _).2.1,
        zero_mul, add_zero]
      simp [stueckelbergSymCoeff, ε]
    have h1 : (∑ l : Fin 0, (-1 : ℝ) ^ l.1 *
        ∑ α : Fin 1 → Fin 1, ∑ ν : Fin l.1 → Fin 1,
          iteratedPartial ν (fun y ↦ ∑ I : Fin 2, eulerLagrangeExpr stueckelbergLagrangian
            stueckelbergField I y * stueckelbergSymCoeff I 0 ⟨1 + l.1 + 1, by omega⟩
              (appendAfterCurrentIdx (Fin.snoc α 0) ν) y) 0 * iteratedPartial α (ε 0) 0) = 0 :=
      Fin.sum_univ_zero _
    change _ + _ = 1
    rw [h0, h1, add_zero]
  exact ⟨stueckelbergLagrangian, stueckelbergField, stueckelbergSymCoeff, jCoeff,
    contDiff_top_stueckelbergLagrangian, hφ_cd, hf_cd, hf_sym, hj_cd, hj_pref, hinv,
    ε, hε, by rw [hJ1]; exact one_ne_zero, by rw [hPsi1]; exact one_ne_zero,
    spacetimeDiv_improperTrivialCurrent_eq_zero hj_cd hε 0⟩

end Papers.arxiv_2508_10540
