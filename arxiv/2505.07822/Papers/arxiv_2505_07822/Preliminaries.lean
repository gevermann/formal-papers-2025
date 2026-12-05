module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Arul
   Joseph Gnanaprakasam, "Stability of quadratic functional equation in modular spaces",
   arXiv:2505.07822, https://arxiv.org/abs/2505.07822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ModularSpace.Basic
public import PaperLib.Analysis.ModularSpace.Instances

/-!
# Preliminaries on Modular Spaces

This module formalizes the introductory definitions, convergence properties, scaling inequalities,
$\Delta_2$-constant lower bounds, and sharpness/discrepancy witnesses of Abderrahman Baza,
Mohamed Rossafi, and Arul Joseph Gnanaprakasam, "Stability of quadratic functional equation in
modular spaces" (`arXiv:2505.07822`), proved under standard Lean axioms on canonical
`FunctionModular` carriers.

## Main declarations

- `IsRealModular`, `IsRealConvexModular`, `IsRealModular.toFunctionModular`,
  `IsRealConvexModular.toFunctionModular`, `isRealModular_toReal`, `isRealConvexModular_toReal`:
  finite real-valued modular predicates and bidirectional bridges to `FunctionModular`.
- `proposition1_3_add_const`, `proposition1_3_smul_add_smul`: translation invariance and real
  subconvex linear combinations of sequential modular convergence.
- `remark1_4_smul_le`, `remark1_4_convex_smul_le`, `remark1_4_sum_smul_le`,
  `remark1_4_tendsto_smul`, `remark1_4_eq_zero_of_delta2_lt_two`, `remark1_4_two_le_delta2`:
  radial monotonicity, contractive convex scaling, finite subconvex Jensen inequality, contractive
  scalar preservation of modular limits, and the lower bound `2 ≤ τ` on nontrivial convex
  $\Delta_2$ modular spaces.
- `mixedNakanoModular`: mixed-exponent Nakano modular `u ↦ ENNReal.ofReal (|u 0| ^ 2 + |u 1| ^ 3)`
  on `Fin 2 → ℝ` (convex, complete, global Fatou, `HasDelta2 8`, and not `p`-homogeneous).
- `counterexample_proposition1_3_vacuous`, `counterexample_remark1_4_signed_smul`,
  `counterexample_remark1_4_unbounded_sum`, `witness_remark1_4_nakanoVar_two_smul`,
  `witness_remark1_4_mixedNakano_delta2`: discrepancy counterexamples and sharpness witnesses.

## Source correspondence

- `main.tex` (Section 1, lines 59–124):
  - Definitions 1.1–1.2 (`\label{Definition1.1}`, lines 64–89): `FunctionModular` and the finite
    real-valued bridges `IsRealModular` and `IsRealConvexModular`.
  - Proposition 1.3 (lines 90–96): `proposition1_3_add_const`, `proposition1_3_smul_add_smul`,
    `counterexample_proposition1_3_vacuous`.
  - Remark 1.4 (lines 98–110): `remark1_4_smul_le`, `remark1_4_convex_smul_le`,
    `remark1_4_sum_smul_le`, `remark1_4_tendsto_smul`, `remark1_4_eq_zero_of_delta2_lt_two`,
    `remark1_4_two_le_delta2`, and the witnesses in `section Witnesses`.

## Formalization Notes

1. **Subconvex weight lower bound (`main.tex:94`)**: `α + β ≤ 1` with `α, β ≥ 1` has no real
   solutions (`counterexample_proposition1_3_vacuous`); repaired to `0 ≤ α`, `0 ≤ β` in
   `proposition1_3_smul_add_smul`.
2. **Signed scalar in convex scaling (`main.tex:101`)**: `ρ(α u) ≤ α ρ(u)` fails for `α < 0`
   (`counterexample_remark1_4_signed_smul`); repaired to `‖α‖` in `remark1_4_convex_smul_le`.
3. **Missing sum bound in finite combinations (`main.tex:103`)**: `0 ≤ λ_i ≤ 1` is insufficient
   without `∑ i, λ_i ≤ 1` (`counterexample_remark1_4_unbounded_sum`); repaired in
   `remark1_4_sum_smul_le`.
-/

public section

namespace Papers.arxiv_2505_07822

open Filter Set Topology FunctionModular
open scoped ENNReal NNReal

/-! ### Finite Real-Valued Modular Bridge -/

section RealModularBridge

/-- A finite real-valued modular `ρ : Y → ℝ` on a `𝕜`-module `Y`. -/
def IsRealModular (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    (ρ : Y → ℝ) : Prop :=
  (∀ u, 0 ≤ ρ u) ∧ (∀ u, ρ u = 0 ↔ u = 0) ∧
    (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ρ (α • u) = ρ u) ∧
    (∀ (a b : ℝ) (u v : Y), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ u + ρ v)

/-- A finite real-valued convex modular `ρ : Y → ℝ` on a `𝕜`-module `Y`. -/
def IsRealConvexModular (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    (ρ : Y → ℝ) : Prop :=
  (∀ u, 0 ≤ ρ u) ∧ (∀ u, ρ u = 0 ↔ u = 0) ∧
    (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ρ (α • u) = ρ u) ∧
    (∀ (a b : ℝ) (u v : Y), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ a * ρ u + b * ρ v)

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Definitional equality for `IsRealModular`. -/
theorem isRealModular_def (ρ : Y → ℝ) :
    IsRealModular 𝕜 ρ =
      ((∀ u, 0 ≤ ρ u) ∧ (∀ u, ρ u = 0 ↔ u = 0) ∧
        (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ρ (α • u) = ρ u) ∧
        (∀ (a b : ℝ) (u v : Y), 0 ≤ a → 0 ≤ b → a + b = 1 →
          ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ u + ρ v)) := by rfl

/-- Logical characterization of `IsRealModular`. -/
@[simp, grind =] theorem isRealModular_iff {ρ : Y → ℝ} :
    IsRealModular 𝕜 ρ ↔
      (∀ u, 0 ≤ ρ u) ∧ (∀ u, ρ u = 0 ↔ u = 0) ∧
        (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ρ (α • u) = ρ u) ∧
        (∀ (a b : ℝ) (u v : Y), 0 ≤ a → 0 ≤ b → a + b = 1 →
          ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ u + ρ v) := by rfl

/-- Nonnegativity of a real-valued modular. -/
theorem IsRealModular.nonneg {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u : Y) : 0 ≤ ρ u := hρ.1 u
/-- Definiteness `ρ u = 0 ↔ u = 0` of a real-valued modular. -/
theorem IsRealModular.eq_zero_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u : Y) :
    ρ u = 0 ↔ u = 0 := hρ.2.1 u
/-- A real-valued modular vanishes at `0`. -/
theorem IsRealModular.map_zero {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) : ρ 0 = 0 :=
  (hρ.eq_zero_iff 0).2 rfl
/-- Strict positivity characterization `0 < ρ u ↔ u ≠ 0` of a real-valued modular. -/
theorem IsRealModular.pos_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u : Y) :
    0 < ρ u ↔ u ≠ 0 :=
  (lt_iff_le_and_ne.trans (and_iff_right (hρ.nonneg u))).trans
    (ne_comm.trans (hρ.eq_zero_iff u).not)
/-- Unit-sphere scalar invariance `‖α‖ = 1 → ρ (α • u) = ρ u` of a real-valued modular. -/
theorem IsRealModular.unit_smul {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) {α : 𝕜}
    (hα : ‖α‖ = 1) (u : Y) : ρ (α • u) = ρ u := hρ.2.2.1 α u hα
/-- Pseudoconvexity of a real-valued modular on convex combinations. -/
theorem IsRealModular.add_le {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ u + ρ v :=
  hρ.2.2.2 a b u v ha hb hab

/-- Canonical lift of a finite real-valued modular `ρ : Y → ℝ` to `FunctionModular 𝕜 Y`. -/
noncomputable def IsRealModular.toFunctionModular {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) :
    FunctionModular 𝕜 Y :=
  FunctionModular.ofRealFun ρ hρ.nonneg hρ.eq_zero_iff
    (fun hα u ↦ hρ.unit_smul hα u) (fun ha hb hab u v ↦ hρ.add_le ha hb hab u v)
/-- Definitional equality for `IsRealModular.toFunctionModular`. -/
theorem IsRealModular.toFunctionModular_def {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) :
    hρ.toFunctionModular =
      FunctionModular.ofRealFun ρ hρ.nonneg hρ.eq_zero_iff
        (fun hα u ↦ hρ.unit_smul hα u) (fun ha hb hab u v ↦ hρ.add_le ha hb hab u v) := by rfl
@[simp, grind =] theorem IsRealModular.toFunctionModular_apply {ρ : Y → ℝ}
    (hρ : IsRealModular 𝕜 ρ) (u : Y) :
    hρ.toFunctionModular u = ENNReal.ofReal (ρ u) := by rfl
/-- Every modular lifted by `IsRealModular.toFunctionModular` takes finite values (`≠ ⊤`). -/
theorem IsRealModular.toFunctionModular_ne_top {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u : Y) :
    hρ.toFunctionModular u ≠ ⊤ := by simp [IsRealModular.toFunctionModular_apply]
/-- Recovering `ρ u` from `hρ.toFunctionModular u` via `ENNReal.toReal`. -/
theorem IsRealModular.toReal_toFunctionModular {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u : Y) :
    (hρ.toFunctionModular u).toReal = ρ u := by
  rw [IsRealModular.toFunctionModular_apply, ENNReal.toReal_ofReal (hρ.nonneg u)]
/-- Order comparison of `hρ.toFunctionModular u` against `ENNReal.ofReal r` for `0 ≤ r`. -/
theorem IsRealModular.toFunctionModular_le_ofReal_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ)
    {u : Y} {r : ℝ} (hr : 0 ≤ r) :
    hρ.toFunctionModular u ≤ ENNReal.ofReal r ↔ ρ u ≤ r := by
  rw [IsRealModular.toFunctionModular_apply, ENNReal.ofReal_le_ofReal_iff hr]
/-- Negation invariance `ρ (-u) = ρ u` of a real-valued modular. -/
theorem IsRealModular.map_neg {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u : Y) : ρ (-u) = ρ u := by
  rw [← hρ.toReal_toFunctionModular (-u), hρ.toFunctionModular.map_neg,
    hρ.toReal_toFunctionModular]
/-- Difference symmetry `ρ (u - v) = ρ (v - u)` of a real-valued modular. -/
theorem IsRealModular.sub_rev {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (u v : Y) :
    ρ (u - v) = ρ (v - u) := by rw [← hρ.map_neg (v - u), neg_sub]
/-- Norm-scalar invariance `ρ (α • u) = ρ ((RCLike.ofReal ‖α‖ : 𝕜) • u)` of a real-valued
modular. -/
theorem IsRealModular.smul_eq_norm_smul {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) (α : 𝕜) (u : Y) :
    ρ (α • u) = ρ ((RCLike.ofReal ‖α‖ : 𝕜) • u) := by
  rw [← hρ.toReal_toFunctionModular (α • u), hρ.toFunctionModular.map_smul_eq_ofReal_norm,
    hρ.toReal_toFunctionModular]

/-- Definitional equality for `IsRealConvexModular`. -/
theorem isRealConvexModular_def (ρ : Y → ℝ) :
    IsRealConvexModular 𝕜 ρ =
      ((∀ u, 0 ≤ ρ u) ∧ (∀ u, ρ u = 0 ↔ u = 0) ∧
        (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ρ (α • u) = ρ u) ∧
        (∀ (a b : ℝ) (u v : Y), 0 ≤ a → 0 ≤ b → a + b = 1 →
          ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ a * ρ u + b * ρ v)) := by
  rfl
/-- Logical characterization of `IsRealConvexModular`. -/
@[simp, grind =] theorem isRealConvexModular_iff {ρ : Y → ℝ} :
    IsRealConvexModular 𝕜 ρ ↔
      (∀ u, 0 ≤ ρ u) ∧ (∀ u, ρ u = 0 ↔ u = 0) ∧
        (∀ (α : 𝕜) (u : Y), ‖α‖ = 1 → ρ (α • u) = ρ u) ∧
        (∀ (a b : ℝ) (u v : Y), 0 ≤ a → 0 ≤ b → a + b = 1 →
          ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ a * ρ u + b * ρ v) := by
  rfl
/-- Convex combination inequality for a real-valued convex modular. -/
theorem IsRealConvexModular.convex_comb_le {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ a * ρ u + b * ρ v :=
  hρ.2.2.2 a b u v ha hb hab
/-- Every real-valued convex modular is a real-valued modular. -/
theorem IsRealConvexModular.isRealModular {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ) :
    IsRealModular 𝕜 ρ := by
  refine ⟨hρ.1, hρ.2.1, hρ.2.2.1, fun a b u v ha hb hab ↦ ?_⟩
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hnn_u : 0 ≤ ρ u := hρ.1 u
  have hnn_v : 0 ≤ ρ v := hρ.1 v
  exact (hρ.convex_comb_le ha hb hab u v).trans (by nlinarith)

/-- Canonical lift of a finite real-valued convex modular `ρ : Y → ℝ` to `FunctionModular 𝕜 Y`. -/
noncomputable def IsRealConvexModular.toFunctionModular {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) : FunctionModular 𝕜 Y := hρ.isRealModular.toFunctionModular
/-- Definitional equality for `IsRealConvexModular.toFunctionModular`. -/
theorem IsRealConvexModular.toFunctionModular_def {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ) :
    hρ.toFunctionModular = hρ.isRealModular.toFunctionModular := by rfl
@[simp, grind =] theorem IsRealConvexModular.toFunctionModular_apply {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) (u : Y) :
    hρ.toFunctionModular u = ENNReal.ofReal (ρ u) := by rfl
/-- Finiteness (`≠ ⊤`) of `IsRealConvexModular.toFunctionModular`. -/
theorem IsRealConvexModular.toFunctionModular_ne_top {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ)
    (u : Y) : hρ.toFunctionModular u ≠ ⊤ := by simp [IsRealConvexModular.toFunctionModular_apply]
/-- Recovering `ρ u` from `hρ.toFunctionModular u` via `ENNReal.toReal`. -/
theorem IsRealConvexModular.toReal_toFunctionModular {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) (u : Y) : (hρ.toFunctionModular u).toReal = ρ u := by
  rw [hρ.toFunctionModular_def, hρ.isRealModular.toReal_toFunctionModular]
/-- Order comparison of `hρ.toFunctionModular u` against `ENNReal.ofReal r` for `0 ≤ r`. -/
theorem IsRealConvexModular.toFunctionModular_le_ofReal_iff {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) {u : Y} {r : ℝ} (hr : 0 ≤ r) :
    hρ.toFunctionModular u ≤ ENNReal.ofReal r ↔ ρ u ≤ r := by
  rw [hρ.toFunctionModular_def, hρ.isRealModular.toFunctionModular_le_ofReal_iff hr]
/-- `IsRealConvexModular.toFunctionModular` is a convex `FunctionModular`. -/
instance IsRealConvexModular.instIsConvexToFunctionModular {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) : hρ.toFunctionModular.IsConvex :=
  FunctionModular.isConvex_ofRealFun ρ hρ.isRealModular.nonneg hρ.isRealModular.eq_zero_iff
    (fun hα u ↦ hρ.isRealModular.unit_smul hα u)
    (fun ha hb hab u v ↦ hρ.isRealModular.add_le ha hb hab u v)
    (fun ha hb hab u v ↦ hρ.convex_comb_le ha hb hab u v)
/-- Named theorem alias for `IsRealConvexModular.instIsConvexToFunctionModular`. -/
theorem isConvex_toFunctionModular {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ) :
    hρ.toFunctionModular.IsConvex := inferInstance
/-- Because a finite real-valued convex modular takes finite values everywhere on `Y`, its modular
vector space `hρ.toFunctionModular.space` is the whole space `⊤`. -/
@[simp] theorem space_toFunctionModular {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ) :
    hρ.toFunctionModular.space = ⊤ :=
  hρ.toFunctionModular.space_eq_top_of_ne_top hρ.toFunctionModular_ne_top
/-- Alias of `space_toFunctionModular` in the `IsRealConvexModular` namespace. -/
theorem IsRealConvexModular.space_toFunctionModular {ρ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ) :
    hρ.toFunctionModular.space = ⊤ := Papers.arxiv_2505_07822.space_toFunctionModular hρ

/-- Converse projection: any everywhere-finite `FunctionModular` induces an `IsRealModular` via
`ENNReal.toReal`. -/
theorem isRealModular_toReal (ρ : FunctionModular 𝕜 Y) (hfin : ∀ u, ρ u ≠ ⊤) :
    IsRealModular 𝕜 (fun u ↦ (ρ u).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, fun u ↦ ?_,
    fun α u hα ↦ congrArg ENNReal.toReal (ρ.map_smul_of_norm_eq_one hα u),
    fun a b u v ha hb hab ↦ (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin u, hfin v⟩)
      (ρ.map_smul_add_le ha hb hab u v)).trans_eq (ENNReal.toReal_add (hfin u) (hfin v))⟩
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (hfin u), ρ.map_eq_zero_iff]

/-- Converse projection: any everywhere-finite convex `FunctionModular` induces an
`IsRealConvexModular` via `ENNReal.toReal`. -/
theorem isRealConvexModular_toReal (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] (hfin : ∀ u, ρ u ≠ ⊤) :
    IsRealConvexModular 𝕜 (fun u ↦ (ρ u).toReal) := by
  have hmod := isRealModular_toReal ρ hfin
  refine ⟨hmod.1, hmod.2.1, hmod.2.2.1, fun a b u v ha hb hab ↦ ?_⟩
  have hau : ENNReal.ofReal a * ρ u ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin u)
  have hbv : ENNReal.ofReal b * ρ v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin v)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hau, hbv⟩)
    (ρ.map_smul_add_le_convex ha hb hab u v)).trans_eq ?_
  rw [ENNReal.toReal_add hau hbv, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- Modular convergence for `IsRealModular.toFunctionModular` coincides with real convergence of
`ρ (u i - x)` to `0`. -/
@[simp] theorem tendsto_toFunctionModular_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) {ι : Type*}
    {u : ι → Y} {l : Filter ι} {x : Y} :
    hρ.toFunctionModular.Tendsto u l x ↔ Filter.Tendsto (fun i ↦ ρ (u i - x)) l (𝓝 0) := by
  rw [hρ.toFunctionModular.tendsto_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, hρ.toReal_toFunctionModular, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  · simpa only [Function.comp_def, IsRealModular.toFunctionModular_apply, ENNReal.ofReal_zero]
      using (ENNReal.continuous_ofReal.tendsto 0).comp h
/-- Dot-notation alias of `tendsto_toFunctionModular_iff` on `IsRealModular`. -/
theorem IsRealModular.tendsto_toFunctionModular_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ)
    {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y} :
    hρ.toFunctionModular.Tendsto u l x ↔ Filter.Tendsto (fun i ↦ ρ (u i - x)) l (𝓝 0) :=
  Papers.arxiv_2505_07822.tendsto_toFunctionModular_iff hρ
/-- Modular convergence characterization for `IsRealConvexModular.toFunctionModular`. -/
@[simp] theorem IsRealConvexModular.tendsto_toFunctionModular_iff {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y} :
    hρ.toFunctionModular.Tendsto u l x ↔ Filter.Tendsto (fun i ↦ ρ (u i - x)) l (𝓝 0) := by
  rw [hρ.toFunctionModular_def, Papers.arxiv_2505_07822.tendsto_toFunctionModular_iff]

/-- Epsilon-`N` characterization of `IsCauchySeq` for `IsRealModular.toFunctionModular`. -/
@[simp] theorem isCauchySeq_toFunctionModular_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ)
    {u : ℕ → Y} :
    hρ.toFunctionModular.IsCauchySeq u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ρ (u n - u m) < ε := by
  rw [hρ.toFunctionModular.isCauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε) with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ (ENNReal.ofReal_lt_ofReal_iff hε).1 (hN m hm n hn)⟩
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ _ _ ↦ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      rcases h ε.toReal hpos with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn ↦ by
        rw [IsRealModular.toFunctionModular_apply, ← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (hN m hm n hn)⟩
/-- Dot-notation alias of `isCauchySeq_toFunctionModular_iff` on `IsRealModular`. -/
theorem IsRealModular.isCauchySeq_toFunctionModular_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ)
    {u : ℕ → Y} :
    hρ.toFunctionModular.IsCauchySeq u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ρ (u n - u m) < ε :=
  Papers.arxiv_2505_07822.isCauchySeq_toFunctionModular_iff hρ
/-- Epsilon-`N` characterization of `IsCauchySeq` for `IsRealConvexModular.toFunctionModular`. -/
@[simp] theorem IsRealConvexModular.isCauchySeq_toFunctionModular_iff {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) {u : ℕ → Y} :
    hρ.toFunctionModular.IsCauchySeq u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ρ (u n - u m) < ε := by
  rw [hρ.toFunctionModular_def, Papers.arxiv_2505_07822.isCauchySeq_toFunctionModular_iff]

/-- Characterization of `HasDelta2` for `IsRealModular.toFunctionModular`. -/
@[simp] theorem hasDelta2_toFunctionModular_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ) {τ : ℝ} :
    hρ.toFunctionModular.HasDelta2 τ ↔
      0 < τ ∧ ∀ u ∈ hρ.toFunctionModular.space, ρ ((2 : 𝕜) • u) ≤ τ * ρ u := by
  rw [hρ.toFunctionModular.hasDelta2_iff]
  refine and_congr_right fun hτ ↦ forall₂_congr fun u _ ↦ ?_
  rw [IsRealModular.toFunctionModular_apply, IsRealModular.toFunctionModular_apply,
    ← ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hτ.le (hρ.nonneg u))]
/-- Dot-notation alias of `hasDelta2_toFunctionModular_iff` on `IsRealModular`. -/
theorem IsRealModular.hasDelta2_toFunctionModular_iff {ρ : Y → ℝ} (hρ : IsRealModular 𝕜 ρ)
    {τ : ℝ} :
    hρ.toFunctionModular.HasDelta2 τ ↔
      0 < τ ∧ ∀ u ∈ hρ.toFunctionModular.space, ρ ((2 : 𝕜) • u) ≤ τ * ρ u :=
  Papers.arxiv_2505_07822.hasDelta2_toFunctionModular_iff hρ
/-- Characterization of `HasDelta2` for `IsRealConvexModular.toFunctionModular`. -/
@[simp] theorem IsRealConvexModular.hasDelta2_toFunctionModular_iff {ρ : Y → ℝ}
    (hρ : IsRealConvexModular 𝕜 ρ) {τ : ℝ} :
    hρ.toFunctionModular.HasDelta2 τ ↔ 0 < τ ∧ ∀ u : Y, ρ ((2 : 𝕜) • u) ≤ τ * ρ u := by
  have hspc : hρ.isRealModular.toFunctionModular.space = ⊤ := space_toFunctionModular hρ
  rw [hρ.toFunctionModular_def, Papers.arxiv_2505_07822.hasDelta2_toFunctionModular_iff, hspc]
  simp

/-- The real absolute value `abs : ℝ → ℝ` is a finite real-valued convex modular over `ℝ`. -/
theorem isRealConvexModular_abs : IsRealConvexModular ℝ (abs : ℝ → ℝ) := by
  simpa only [normModular_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
    isRealConvexModular_toReal (normModular ℝ ℝ) (fun _ ↦ ENNReal.ofReal_ne_top)

end RealModularBridge

/-! ### Sequential Convergence Properties -/

section Proposition1_3

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Translation invariance of sequential modular convergence. -/
theorem proposition1_3_add_const (ρ : FunctionModular 𝕜 Y) {u : ℕ → Y} {x : Y} (a : Y)
    (hu : ρ.Tendsto u Filter.atTop x) :
    ρ.Tendsto (fun n ↦ u n + a) Filter.atTop (x + a) := ρ.tendsto_add_const hu a

/-- Sequential modular convergence of real subconvex linear combinations (`0 ≤ α`, `0 ≤ β`,
`α + β ≤ 1`). -/
theorem proposition1_3_smul_add_smul (ρ : FunctionModular 𝕜 Y) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) {u v : ℕ → Y} {x y : Y}
    (hu : ρ.Tendsto u Filter.atTop x) (hv : ρ.Tendsto v Filter.atTop y) :
    ρ.Tendsto (fun n ↦ (RCLike.ofReal α : 𝕜) • u n + (RCLike.ofReal β : 𝕜) • v n) Filter.atTop
      ((RCLike.ofReal α : 𝕜) • x + (RCLike.ofReal β : 𝕜) • y) :=
  ρ.tendsto_smul_add_smul hα hβ hαβ hu hv

end Proposition1_3

/-! ### Monotonicity, Convex Scaling, Contractive Limits, and Δ₂ Lower Bound -/

section Remark1_4

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Radial monotonicity of a function modular `ρ` for `0 ≤ a ≤ b`. -/
theorem remark1_4_smul_le (ρ : FunctionModular 𝕜 Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (u : Y) : ρ ((RCLike.ofReal a : 𝕜) • u) ≤ ρ ((RCLike.ofReal b : 𝕜) • u) :=
  ρ.mono_smul ha hab u
/-- Contractive scalar inequality `ρ (α • u) ≤ ENNReal.ofReal ‖α‖ * ρ u` for `‖α‖ ≤ 1`. -/
theorem remark1_4_convex_smul_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {α : 𝕜} (hα : ‖α‖ ≤ 1)
    (u : Y) : ρ (α • u) ≤ ENNReal.ofReal ‖α‖ * ρ u := ρ.map_smul_le_of_norm_le_one hα u
/-- Finite subconvex Jensen inequality for a convex modular `ρ` when `0 ≤ w i` and
`∑ i ∈ s, w i ≤ 1`. -/
theorem remark1_4_sum_smul_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) (u : ι → Y) :
    ρ (∑ i ∈ s, (RCLike.ofReal (w i) : 𝕜) • u i) ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * ρ (u i) := ρ.map_sum_smul_le s hw hsum u
/-- Contractive scalar multiplication (`‖c‖ ≤ 1`) preserves sequential modular convergence. -/
theorem remark1_4_tendsto_smul (ρ : FunctionModular 𝕜 Y) {c : 𝕜} (hc : ‖c‖ ≤ 1) {u : ℕ → Y}
    {x : Y} (hu : ρ.Tendsto u Filter.atTop x) :
    ρ.Tendsto (fun n ↦ c • u n) Filter.atTop (c • x) := ρ.tendsto_smul_of_norm_le_one hc hu
/-- Degeneracy of convex modulars with subcritical $\Delta_2$ constant `τ < 2` on `ρ.space`. -/
theorem remark1_4_eq_zero_of_delta2_lt_two (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) (hτ : τ < 2) {u : Y} (hu : u ∈ ρ.space) : u = 0 :=
  ρ.eq_zero_of_hasDeltaK_lt one_lt_two hΔ hτ hu
/-- Lower bound `2 ≤ τ` for any $\Delta_2$-constant `τ` of a convex modular on a nontrivial
modular space `ρ.space`. -/
theorem remark1_4_two_le_delta2 (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] [Nontrivial ρ.space]
    {τ : ℝ} (hΔ : ρ.HasDelta2 τ) : 2 ≤ τ := ρ.hasDelta2_two_le_of_nontrivial hΔ

end Remark1_4

/-! ### Reusable Mixed-Exponent Nakano Modular on `Fin 2 → ℝ` -/

section MixedNakanoModular

private lemma mixedNakanoReal_nonneg (u : Fin 2 → ℝ) : 0 ≤ |u 0| ^ 2 + |u 1| ^ 3 :=
  add_nonneg (pow_nonneg (abs_nonneg _) 2) (pow_nonneg (abs_nonneg _) 3)

private lemma mixedNakanoReal_convex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : Fin 2 → ℝ) :
    |((RCLike.ofReal a : ℝ) • u + (RCLike.ofReal b : ℝ) • v) 0| ^ 2 +
        |((RCLike.ofReal a : ℝ) • u + (RCLike.ofReal b : ℝ) • v) 1| ^ 3 ≤
      a * (|u 0| ^ 2 + |u 1| ^ 3) + b * (|v 0| ^ 2 + |v 1| ^ 3) := by
  have hb' : b = 1 - a := by linarith
  have hlin0 : |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hlin1 : |a * u 1 + b * v 1| ≤ a * |u 1| + b * |v 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hsq : |a * u 0 + b * v 0| ^ 2 ≤ a * |u 0| ^ 2 + b * |v 0| ^ 2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hlin0 2).trans ?_
    have hid : a * |u 0| ^ 2 + b * |v 0| ^ 2 - (a * |u 0| + b * |v 0|) ^ 2 =
        a * b * (|u 0| - |v 0|) ^ 2 := by subst hb'; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (|u 0| - |v 0|))]
  have hcube : |a * u 1 + b * v 1| ^ 3 ≤ a * |u 1| ^ 3 + b * |v 1| ^ 3 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hlin1 3).trans ?_
    have hid : a * |u 1| ^ 3 + b * |v 1| ^ 3 - (a * |u 1| + b * |v 1|) ^ 3 =
        a * b * (|u 1| - |v 1|) ^ 2 * ((1 + a) * |u 1| + (1 + b) * |v 1|) := by subst hb'; ring
    have hpos : 0 ≤ (1 + a) * |u 1| + (1 + b) * |v 1| :=
      add_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
        (mul_nonneg (by linarith) (abs_nonneg _))
    linarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (|u 1| - |v 1|))) hpos]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Two-coordinate mixed-exponent Nakano modular `u ↦ ENNReal.ofReal (|u 0| ^ 2 + |u 1| ^ 3)` on
`Fin 2 → ℝ`. -/
noncomputable def mixedNakanoModular : FunctionModular ℝ (Fin 2 → ℝ) :=
  FunctionModular.ofRealFun (fun u : Fin 2 → ℝ ↦ |u 0| ^ 2 + |u 1| ^ 3) mixedNakanoReal_nonneg
    (fun u ↦ ⟨fun h ↦ funext fun i ↦ by
      have h0 : |u 0| ^ 2 = 0 :=
        le_antisymm (by linarith [pow_nonneg (abs_nonneg (u 1)) 3]) (pow_nonneg (abs_nonneg _) 2)
      have h1 : |u 1| ^ 3 = 0 :=
        le_antisymm (by linarith [pow_nonneg (abs_nonneg (u 0)) 2]) (pow_nonneg (abs_nonneg _) 3)
      fin_cases i
      · exact abs_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 h0)
      · exact abs_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 h1), fun h ↦ by simp [h]⟩)
    (fun {α} hα u ↦ by
      have hα' : |α| = 1 := by simpa only [Real.norm_eq_abs] using hα
      simp [Pi.smul_apply, smul_eq_mul, abs_mul, hα'])
    (fun {a b} ha hb hab u v ↦ by
      have ha1 : a ≤ 1 := by linarith
      have hb1 : b ≤ 1 := by linarith
      have hnn_u := mixedNakanoReal_nonneg u
      have hnn_v := mixedNakanoReal_nonneg v
      exact (mixedNakanoReal_convex ha hb hab u v).trans
        (by nlinarith : a * (|u 0| ^ 2 + |u 1| ^ 3) + b * (|v 0| ^ 2 + |v 1| ^ 3) ≤ _))

/-- Definitional equality for `mixedNakanoModular`. -/
theorem mixedNakanoModular_def (u : Fin 2 → ℝ) :
    mixedNakanoModular u = ENNReal.ofReal (|u 0| ^ 2 + |u 1| ^ 3) := by rfl
@[simp, grind =] theorem mixedNakanoModular_apply (u : Fin 2 → ℝ) :
    mixedNakanoModular u = ENNReal.ofReal (|u 0| ^ 2 + |u 1| ^ 3) := by rfl
/-- `mixedNakanoModular` takes finite values everywhere on `Fin 2 → ℝ`. -/
theorem mixedNakanoModular_ne_top (u : Fin 2 → ℝ) : mixedNakanoModular u ≠ ⊤ := by
  simp [mixedNakanoModular_apply]
/-- `mixedNakanoModular` is a convex function modular. -/
instance instIsConvexMixedNakanoModular : mixedNakanoModular.IsConvex where
  map_smul_add_le_convex ha hb hab u v := by
    simp only [mixedNakanoModular_apply]
    refine (ENNReal.ofReal_le_ofReal (mixedNakanoReal_convex ha hb hab u v)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg ha (mixedNakanoReal_nonneg u))
      (mul_nonneg hb (mixedNakanoReal_nonneg v)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
/-- The modular vector space of `mixedNakanoModular` is `⊤`. -/
@[simp] theorem space_mixedNakanoModular : mixedNakanoModular.space = ⊤ :=
  mixedNakanoModular.space_eq_top_of_ne_top mixedNakanoModular_ne_top
/-- `mixedNakanoModular.space` is nontrivial. -/
instance instNontrivialSpaceMixedNakanoModular : Nontrivial mixedNakanoModular.space := by
  refine ⟨⟨⟨![1, 0], by simp⟩, ⟨0, by simp⟩, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Subtype.val h) 0
  norm_num at h0

/-- Modular convergence for `mixedNakanoModular` coincides with product topology convergence in
`Fin 2 → ℝ`. -/
theorem tendsto_mixedNakanoModular_iff {ι : Type*} {u : ι → Fin 2 → ℝ} {l : Filter ι}
    {x : Fin 2 → ℝ} :
    mixedNakanoModular.Tendsto u l x ↔ Filter.Tendsto u l (𝓝 x) := by
  rw [mixedNakanoModular.tendsto_iff, tendsto_pi_nhds]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hreal : Filter.Tendsto (fun k ↦ |u k 0 - x 0| ^ 2 + |u k 1 - x 1| ^ 3) l (𝓝 0) := by
      have ht : Filter.Tendsto (fun k ↦ (mixedNakanoModular (u k - x)).toReal) l (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
      exact ht.congr fun k ↦ by
        rw [mixedNakanoModular_apply, ENNReal.toReal_ofReal (mixedNakanoReal_nonneg _),
          Pi.sub_apply, Pi.sub_apply]
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    fin_cases i
    · filter_upwards [hreal.eventually (Iio_mem_nhds (pow_pos hε 2))] with k hk
      exact Real.dist_eq (u k 0) (x 0) ▸ lt_of_pow_lt_pow_left₀ 2 hε.le
        ((le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 3)).trans_lt hk)
    · filter_upwards [hreal.eventually (Iio_mem_nhds (pow_pos hε 3))] with k hk
      exact Real.dist_eq (u k 1) (x 1) ▸ lt_of_pow_lt_pow_left₀ 3 hε.le
        ((le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) 2)).trans_lt hk)
  · have h0 : Filter.Tendsto (fun k ↦ u k 0 - x 0) l (𝓝 0) := by
      simpa using (h 0).sub (tendsto_const_nhds (x := x 0))
    have h1 : Filter.Tendsto (fun k ↦ u k 1 - x 1) l (𝓝 0) := by
      simpa using (h 1).sub (tendsto_const_nhds (x := x 1))
    have hsum : Filter.Tendsto (fun k ↦ |u k 0 - x 0| ^ 2 + |u k 1 - x 1| ^ 3) l (𝓝 0) := by
      simpa using (((continuous_abs.pow 2).tendsto 0).comp h0).add
        (((continuous_abs.pow 3).tendsto 0).comp h1)
    simpa only [Function.comp_def, mixedNakanoModular_apply, Pi.sub_apply, ENNReal.ofReal_zero]
      using (ENNReal.continuous_ofReal.tendsto 0).comp hsum

/-- `mixedNakanoModular` satisfies the global Fatou property on `Fin 2 → ℝ`. -/
theorem hasGlobalFatou_mixedNakanoModular : mixedNakanoModular.HasGlobalFatou := by
  rw [mixedNakanoModular.hasGlobalFatou_iff]
  intro u x ht
  have hcont : Continuous fun y : Fin 2 → ℝ ↦ mixedNakanoModular y := by
    simp only [mixedNakanoModular_apply]
    exact ENNReal.continuous_ofReal.comp
      (((continuous_abs.pow 2).comp (continuous_apply 0)).add
        ((continuous_abs.pow 3).comp (continuous_apply 1)))
  exact ((hcont.tendsto x).comp (tendsto_mixedNakanoModular_iff.1 ht)).liminf_eq.symm.le
/-- `mixedNakanoModular` is a complete modular space on `Fin 2 → ℝ`. -/
theorem isCompleteSpace_mixedNakanoModular : mixedNakanoModular.IsCompleteSpace := by
  rw [mixedNakanoModular.isCompleteSpace_def, mixedNakanoModular.isComplete_iff]
  intro u _ hc
  have hc_coord : ∀ i : Fin 2, CauchySeq (fun k ↦ u k i) := fun i ↦ Metric.cauchySeq_iff.2
    fun ε hε ↦ by
      fin_cases i
      · rcases mixedNakanoModular.isCauchySeq_iff.1 hc (ENNReal.ofReal (ε ^ 2))
          (ENNReal.ofReal_pos.2 (pow_pos hε 2)) with ⟨N, hN⟩
        exact ⟨N, fun m hm n hn ↦ Real.dist_eq (u m 0) (u n 0) ▸ lt_of_pow_lt_pow_left₀ 2 hε.le
          ((le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 3)).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 2)).1 (hN n hn m hm)))⟩
      · rcases mixedNakanoModular.isCauchySeq_iff.1 hc (ENNReal.ofReal (ε ^ 3))
          (ENNReal.ofReal_pos.2 (pow_pos hε 3)) with ⟨N, hN⟩
        exact ⟨N, fun m hm n hn ↦ Real.dist_eq (u m 1) (u n 1) ▸ lt_of_pow_lt_pow_left₀ 3 hε.le
          ((le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) 2)).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 3)).1 (hN n hn m hm)))⟩
  choose x hx using fun i ↦ cauchySeq_tendsto_of_complete (hc_coord i)
  exact ⟨x, by simp, tendsto_mixedNakanoModular_iff.2 (tendsto_pi_nhds.2 hx)⟩
/-- `mixedNakanoModular` satisfies the $\Delta_2$-condition with constant `8`. -/
theorem hasDelta2_mixedNakanoModular : mixedNakanoModular.HasDelta2 8 := by
  refine ⟨by norm_num, fun u _ ↦ ?_⟩
  simp only [mixedNakanoModular_apply, RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : (2 * |u 0|) ^ 2 + (2 * |u 1|) ^ 3 = 4 * |u 0| ^ 2 + 8 * |u 1| ^ 3 := by ring
  linarith [pow_nonneg (abs_nonneg (u 0)) 2, pow_nonneg (abs_nonneg (u 1)) 3]
/-- `mixedNakanoModular` is not `p`-homogeneous for any real exponent `p : ℝ`. -/
theorem not_homogeneous_mixedNakanoModular :
    ¬ ∃ p : ℝ, ∀ (c : ℝ) (u : Fin 2 → ℝ),
      mixedNakanoModular (c • u) = ENNReal.ofReal (|c| ^ p) * mixedNakanoModular u := by
  rintro ⟨p, hp⟩
  have h0 := hp 2 ![1, 0]
  have h1 := hp 2 ![0, 1]
  rw [show mixedNakanoModular ((2 : ℝ) • ![1, 0]) = ENNReal.ofReal 4 by simp; norm_num,
    show mixedNakanoModular ![1, 0] = 1 by simp, mul_one] at h0
  rw [show mixedNakanoModular ((2 : ℝ) • ![0, 1]) = ENNReal.ofReal 8 by simp; norm_num,
    show mixedNakanoModular ![0, 1] = 1 by simp, mul_one] at h1
  have h4 := congrArg ENNReal.toReal h0
  have h8 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (by norm_num)] at h4 h8
  linarith [h4.trans h8.symm]

end MixedNakanoModular

/-! ### Discrepancy Counterexamples and Sharpness Witnesses -/

section Witnesses

/-- Vacuity witness for the subconvex linear-combination weight condition: no real weights satisfy
`α + β ≤ 1`, `1 ≤ α`, and `1 ≤ β`, whereas `proposition1_3_smul_add_smul` applies cleanly on
`normModular ℝ ℝ` at `α = 1 / 2`, `β = 1 / 2`. -/
theorem counterexample_proposition1_3_vacuous :
    (¬ ∃ α β : ℝ, α + β ≤ 1 ∧ 1 ≤ α ∧ 1 ≤ β) ∧
      ((0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) + 1 / 2 ≤ 1 ∧
        ∀ (u v : ℕ → ℝ) (x y : ℝ),
          (normModular ℝ ℝ).Tendsto u Filter.atTop x →
          (normModular ℝ ℝ).Tendsto v Filter.atTop y →
          (normModular ℝ ℝ).Tendsto
            (fun n ↦ (RCLike.ofReal (1 / 2) : ℝ) • u n + (RCLike.ofReal (1 / 2) : ℝ) • v n)
            Filter.atTop
            ((RCLike.ofReal (1 / 2) : ℝ) • x + (RCLike.ofReal (1 / 2) : ℝ) • y)) :=
  ⟨fun ⟨_, _, hsum, ha, hb⟩ ↦ by linarith,
    by norm_num, by norm_num, by norm_num, fun _ _ _ _ hu hv ↦
      proposition1_3_smul_add_smul (normModular ℝ ℝ)
        (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hu hv⟩
/-- Counterexample showing the need for the norm `‖α‖` in the convex scaling inequality: `abs` is
a finite real-valued convex modular on `ℝ`, `α = -1 / 2` satisfies `‖α‖ ≤ 1`, and `u = 1`, yet
`|(α : ℝ) • u| ≤ α * |u|` fails (`1 / 2 ≤ -1 / 2` is false). -/
theorem counterexample_remark1_4_signed_smul :
    let α : ℝ := -1 / 2
    let u : ℝ := 1
    IsRealConvexModular ℝ (abs : ℝ → ℝ) ∧ ‖α‖ ≤ 1 ∧ ¬ (|(α : ℝ) • u| ≤ α * |u|) := by
  refine ⟨isRealConvexModular_abs, ?_, ?_⟩ <;> norm_num
/-- Counterexample showing the need for the sum constraint `∑ i ∈ s, w i ≤ 1` in the finite
subconvex Jensen inequality: on `powerNormModular 2 one_le_two`, the weights `w = ![1, 1]` satisfy
`0 ≤ w i ∧ w i ≤ 1` for each `i`, yet `ρ (∑ i, w i • u i) ≤ ∑ i, ENNReal.ofReal (w i) * ρ (u i)`
fails for `u = ![1, 1]` (`4 ≤ 2` is false). -/
theorem counterexample_remark1_4_unbounded_sum :
    let ρ : FunctionModular ℝ ℝ := powerNormModular (𝕜 := ℝ) (E := ℝ) 2 one_le_two
    let w : Fin 2 → ℝ := ![1, 1]
    let u : Fin 2 → ℝ := ![1, 1]
    ρ.IsConvex ∧ (∀ i : Fin 2, 0 ≤ w i ∧ w i ≤ 1) ∧
      ¬ (ρ (∑ i : Fin 2, (RCLike.ofReal (w i) : ℝ) • u i) ≤
        ∑ i : Fin 2, ENNReal.ofReal (w i) * ρ (u i)) := by
  refine ⟨inferInstance, fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, powerNormModular_apply, Real.norm_eq_abs]
  norm_num
/-- Sharpness witness showing that scalar multiplication by `2` (`‖(2 : ℝ)‖ = 2 > 1`) need not
preserve sequential modular convergence: on `nakanoVarSeqModular`, the sequence
`k ↦ Pi.single k (3 / 4 : ℝ)` lies in `nakanoVarSeqModular.space` and converges to `0`, whereas
its `2`-multiple fails to converge to `0`. -/
theorem witness_remark1_4_nakanoVar_two_smul :
    let u : ℕ → ℕ → ℝ := fun k ↦ Pi.single k (3 / 4 : ℝ)
    nakanoVarSeqModular.IsConvex ∧
      (∀ k : ℕ, u k ∈ nakanoVarSeqModular.space) ∧
      nakanoVarSeqModular.Tendsto u Filter.atTop 0 ∧
      1 < ‖(2 : ℝ)‖ ∧
      ¬ nakanoVarSeqModular.Tendsto (fun k : ℕ ↦ (2 : ℝ) • u k) Filter.atTop 0 :=
  ⟨inferInstance, single_three_fourths_mem_space_nakanoVarSeqModular,
    tendsto_single_three_fourths_nakanoVarSeqModular, by norm_num,
    not_tendsto_two_smul_single_three_fourths_nakanoVarSeqModular⟩
/-- Intended-domain witness for the $\Delta_2$-constant lower bound on a non-homogeneous modular:
`mixedNakanoModular` on `Fin 2 → ℝ` is convex, complete, satisfies `HasDelta2 8` (hence `2 ≤ 8` by
`remark1_4_two_le_delta2`), and is not `p`-homogeneous for any real exponent `p`. -/
theorem witness_remark1_4_mixedNakano_delta2 :
    mixedNakanoModular.IsConvex ∧
      mixedNakanoModular.IsCompleteSpace ∧
      mixedNakanoModular.HasDelta2 8 ∧
      2 ≤ (8 : ℝ) ∧
      ¬ ∃ p : ℝ, ∀ (c : ℝ) (u : Fin 2 → ℝ),
        mixedNakanoModular (c • u) = ENNReal.ofReal (|c| ^ p) * mixedNakanoModular u :=
  ⟨inferInstance, isCompleteSpace_mixedNakanoModular, hasDelta2_mixedNakanoModular,
    remark1_4_two_le_delta2 mixedNakanoModular hasDelta2_mixedNakanoModular,
    not_homogeneous_mixedNakanoModular⟩

end Witnesses

end Papers.arxiv_2505_07822
