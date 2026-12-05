module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Ziad Alkhoury, Guillaume
   Mercère, "On the equivalence between functionally affine LPV state-space representations and
   LFT models", arXiv:2505.14993, https://arxiv.org/abs/2505.14993. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.AffineLPVRealization
public import PaperLib.Optimization.RobustControl.DiscreteLFTStability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.OfFn

/-!
# Core Definitions: Recognizable Basis Functions, Auxiliary LFTs, and FALPV-to-LFT Conversion

Core definitions and structural lemmas for Petreczky–Alkhoury–Mercère (*On the equivalence between
functionally affine LPV state-space representations and LFT models*, `arXiv:2505.14993`):

1. **Recognizable scheduling functions** (`UnitHyperCube`, `IsPsiRealization`, `Recognizable`,
   `recognizable_hasSum_degree`, `recognizable_exists_radius_hasSum_words`, `scaledPsiLFT`).
2. **Auxiliary realization of the weighted coefficient series** (`sysBlockMatrix`, `tildeS_Sigma`,
   `tildeS_A`, `tildeS_B`, `tildeS_C`, `tildeS_D`, `tildeM_Psi`, `exists_minimalStablePsiLFT`,
   `minimalStablePsiLFT_evalConst`).
3. **Associated LFT, scheduling signals, canonical word decomposition, and block factorizations**
   (`falpvStateFam`, `falpvStateEquiv`, `mathcalGx`/`mathcalGu`/`mathcalHx`/`mathcalHy`,
   `falpvToLFT`, `IsLFTSolution`, `IsGeneralLFTSolution`, `evalWordDecomp`, `wordDecomp`,
   `factoredPsiLFT`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14993

open RobustControl Dynamics
open scoped Matrix Kronecker Matrix.Norms.L2Operator

universe u

/-! ### 1. Recognizable scheduling functions and Taylor expansion -/

section RecognizableFunctions

/-- Closed unit hypercube scheduling set `[-1, 1]^ι`. -/
abbrev UnitHyperCube (ι : Type*) : Type _ := { p : ι → ℝ // ∀ i, |p i| ≤ 1 }

private noncomputable def entryCLM (Ψ : Type*) [Fintype Ψ] (l : Ψ) :
    Matrix Ψ (Fin 1) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A l 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma entryCLM_apply {Ψ : Type*} [Fintype Ψ] (l : Ψ) (A : Matrix Ψ (Fin 1) ℝ) :
    entryCLM Ψ l A = A l 0 := rfl

private def rowLFT {ι : Type*} {S : ι → Type*} {Ψ : Type*}
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (l : Ψ) : DiscreteLFT ι S (Fin 1) (Fin 1) ℝ :=
  { A := M.A, B := M.B, C := Matrix.of fun _ q ↦ M.C l q, D := 0 }

private lemma evalConst_row_eq {ι : Type*} {S : ι → Type*} {Ψ : Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (M : DiscreteLFT ι S (Fin 1) Ψ ℝ)
    (hD : M.D = 0) (l : Ψ) :
    (M.IsStable → (rowLFT M l).IsStable) ∧
      (∀ w, (rowLFT M l).formalIO w 0 0 = M.formalIO w l 0) ∧
      (∀ p : ι → ℝ, M.evalConst p l 0 = (rowLFT M l).evalConst p 0 0) := by
  refine ⟨fun hS ↦ ((rowLFT M l).isStable_iff).mpr ((M.isStable_iff).mp hS), fun w ↦ ?_,
    fun p ↦ ?_⟩
  · cases w with
    | nil => simp [rowLFT, hD]
    | cons i rest =>
      rw [DiscreteLFT.formalIO_def, DiscreteLFT.formalIO_def]; dsimp only
      have hW : (rowLFT M l).wordAFull (i :: rest) = M.wordAFull (i :: rest) := by
        rw [DiscreteLFT.wordAFull_def, DiscreteLFT.wordAFull_def]; rfl
      rw [hW, Matrix.mul_assoc (rowLFT M l).C, Matrix.mul_assoc M.C]
      simp [rowLFT, Matrix.mul_apply]
  · rw [DiscreteLFT.evalConst_def, DiscreteLFT.evalConst_def, hD, zero_add]
    have hD1 : (rowLFT M l).D = 0 := rfl
    rw [hD1, zero_add, Matrix.mul_assoc M.C, Matrix.mul_assoc M.C,
      Matrix.mul_assoc (rowLFT M l).C, Matrix.mul_assoc (rowLFT M l).C]
    simp [rowLFT, Matrix.mul_apply]

section WithRealizationVars
variable {ι : Type*} {S : ι → Type*} {Ψ : Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- A discrete LFT `M` is a minimal, stable, zero-feedthrough realization of `ψ` on
`UnitHyperCube ι` when `ψ p l = M.evalConst p.1 l 0` for all `p` and `l`. -/
def IsPsiRealization (ψ : UnitHyperCube ι → Ψ → ℝ)
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) : Prop :=
  M.IsMinimal ∧ M.IsStable ∧ M.D = 0 ∧ ∀ p : UnitHyperCube ι, ψ p = fun l ↦ M.evalConst p.1 l 0

section IsPsiRealizationAPI
variable (ψ : UnitHyperCube ι → Ψ → ℝ) (M : DiscreteLFT ι S (Fin 1) Ψ ℝ)
theorem isPsiRealization_def :
    IsPsiRealization ψ M = (M.IsMinimal ∧ M.IsStable ∧ M.D = 0 ∧
      ∀ p : UnitHyperCube ι, ψ p = fun l ↦ M.evalConst p.1 l 0) := by rfl
@[simp] lemma isPsiRealization_iff :
    IsPsiRealization ψ M ↔ M.IsMinimal ∧ M.IsStable ∧ M.D = 0 ∧
      ∀ p : UnitHyperCube ι, ψ p = fun l ↦ M.evalConst p.1 l 0 := by rfl
end IsPsiRealizationAPI

theorem IsPsiRealization.isMinimal {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (h : IsPsiRealization ψ M) : M.IsMinimal := h.1
theorem IsPsiRealization.isStable {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (h : IsPsiRealization ψ M) : M.IsStable := h.2.1
theorem IsPsiRealization.D_eq_zero {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (h : IsPsiRealization ψ M) : M.D = 0 := h.2.2.1
theorem IsPsiRealization.eval_eq {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (h : IsPsiRealization ψ M) (p : UnitHyperCube ι) :
    ψ p = fun l ↦ M.evalConst p.1 l 0 := h.2.2.2 p

/-- A scheduling basis map `ψ : UnitHyperCube ι → Ψ → ℝ` is recognizable if it admits a
minimal, stable, zero-feedthrough discrete LFT realization on `Fin (S i)`. -/
def Recognizable (ψ : UnitHyperCube ι → Ψ → ℝ) : Prop :=
  ∃ (S : ι → ℕ) (M : DiscreteLFT ι (fun i ↦ Fin (S i)) (Fin 1) Ψ ℝ), IsPsiRealization ψ M

theorem recognizable_def (ψ : UnitHyperCube ι → Ψ → ℝ) :
    Recognizable ψ = ∃ (S : ι → ℕ) (M : DiscreteLFT ι (fun i ↦ Fin (S i)) (Fin 1) Ψ ℝ),
      IsPsiRealization ψ M := by rfl
@[simp] lemma recognizable_iff (ψ : UnitHyperCube ι → Ψ → ℝ) :
    Recognizable ψ ↔ ∃ (S : ι → ℕ) (M : DiscreteLFT ι (fun i ↦ Fin (S i)) (Fin 1) Ψ ℝ),
      IsPsiRealization ψ M := by rfl

/-- Any finite-type `IsPsiRealization` reindexes to an isomorphic realization on `Fin (S' i)`. -/
theorem exists_minimal_stable_realization_of_isPsiRealization {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M) :
    ∃ (S' : ι → ℕ) (M' : DiscreteLFT ι (fun i ↦ Fin (S' i)) (Fin 1) Ψ ℝ),
      IsPsiRealization ψ M' ∧ M.IsIso M' := by
  let e : ∀ i, S i ≃ Fin (Fintype.card (S i)) := fun i ↦ Fintype.equivFin (S i)
  let M' := M.reindex e; have hiso : M.IsIso M' := M.isIso_reindex e
  refine ⟨fun i ↦ Fintype.card (S i), M', (isPsiRealization_iff ψ M').mpr
    ⟨hiso.isMinimal_iff.mp hM.isMinimal, hiso.isStable_iff.mp hM.isStable,
      by simp [M', hM.D_eq_zero], fun p ↦ ?_⟩, hiso⟩
  rw [hM.eval_eq p]; ext l; exact congrFun (congrFun (M.evalConst_reindex e p.1).symm l) 0

/-- Any finite-type `IsPsiRealization` witnesses `Recognizable ψ`. -/
theorem recognizable_of_isPsiRealization
    {ψ : UnitHyperCube ι → Ψ → ℝ} {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    (hM : IsPsiRealization ψ M) : Recognizable ψ :=
  let ⟨S', M', hM', _⟩ := exists_minimal_stable_realization_of_isPsiRealization hM; ⟨S', M', hM'⟩

/-- Any stable zero-feedthrough LFT realization of `ψ` yields a minimal stable realization and
hence `Recognizable ψ`. -/
theorem recognizable_of_isStable_evalConst
    {ψ : UnitHyperCube ι → Ψ → ℝ} {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hS : M.IsStable)
    (hD : M.D = 0) (heval : ∀ p : UnitHyperCube ι, ψ p = fun l ↦ M.evalConst p.1 l 0) :
    Recognizable ψ := by
  obtain ⟨r, M_red, _, _, hmin_red, hstab_red, hIO_red, _⟩ :=
    hS.exists_minimal_stable_realization M
  have hD_red : M_red.D = 0 := by
    rw [← M_red.formalIO_nil, congrFun hIO_red [], M.formalIO_nil, hD]
  refine ⟨r, M_red, (isPsiRealization_iff ψ M_red).mpr ⟨hmin_red, hstab_red, hD_red, fun p ↦ ?_⟩⟩
  rw [heval p]; ext l
  obtain ⟨hS₁, hIO₁, hE₁⟩ := evalConst_row_eq M hD l
  obtain ⟨hS₂, hIO₂, hE₂⟩ := evalConst_row_eq M_red hD_red l
  have hIO₁₂ : (rowLFT M l).formalIO = (rowLFT M_red l).formalIO := by
    funext w; ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hIO₁ w, hIO₂ w, congrFun hIO_red w]
  have hs₁ := ((hS₁ hS).hasSum_evalConst_degree p.2).1
  have hs₂ := ((hS₂ hstab_red).hasSum_evalConst_degree p.2).1; rw [← hIO₁₂] at hs₂
  have heq : (rowLFT M l).evalConst p.1 = (rowLFT M_red l).evalConst p.1 := by
    have hD1 : (rowLFT M l).D = 0 := rfl
    have hD2 : (rowLFT M_red l).D = 0 := rfl
    rw [DiscreteLFT.evalConst_def, DiscreteLFT.evalConst_def, hD1, hD2, zero_add, zero_add,
      hs₁.unique hs₂]
  rw [hE₁ p.1, hE₂ p.1, congrFun (congrFun heq 0) 0]

/-- Homogeneous degree-series convergence for every entry `ψ p l` across `UnitHyperCube ι`. -/
theorem recognizable_hasSum_degree [Fintype Ψ] {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (p : UnitHyperCube ι) (l : Ψ) :
    HasSum (fun k : ℕ ↦ ∑ v : Fin (k + 1) → ι,
        (∏ r : Fin (k + 1), p.1 (v r)) * M.formalIO (List.ofFn v) l 0) (ψ p l) ∧
      Summable (fun k : ℕ ↦ ‖∑ v : Fin (k + 1) → ι,
        (∏ r : Fin (k + 1), p.1 (v r)) • M.formalIO (List.ofFn v)‖) := by
  classical
  obtain ⟨hhas, hsum⟩ := hM.isStable.hasSum_evalConst_degree p.2
  have hev := (entryCLM Ψ l).hasSum hhas
  have hp := congrFun (hM.eval_eq p) l
  rw [DiscreteLFT.evalConst_def, hM.D_eq_zero, zero_add] at hp
  rw [show entryCLM Ψ l (M.C * deltaConst S p.1 * (1 - M.A * deltaConst S p.1)⁻¹ * M.B) =
    ψ p l from hp.symm] at hev
  exact ⟨hev.congr_fun fun k ↦ by simp [entryCLM_apply, smul_eq_mul], hsum⟩

/-- Unordered noncommutative Taylor word-series convergence of `ψ p l` on a nonempty open
polydisc `|p.1 i| < ρ`. -/
theorem recognizable_exists_radius_hasSum_words [Finite Ψ] {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : UnitHyperCube ι, (∀ i, |p.1 i| < ρ) → ∀ l : Ψ,
      Summable (fun w : List ι ↦ if w = [] then 0 else (w.map p.1).prod * M.formalIO w l 0) ∧
      HasSum (fun w : List ι ↦ if w = [] then 0 else (w.map p.1).prod * M.formalIO w l 0)
        (ψ p l) := by
  have _ := Fintype.ofFinite Ψ; classical
  obtain ⟨ρ, hρ, hwords⟩ := hM.isStable.exists_radius_hasSum_evalConst_words
  refine ⟨ρ, hρ, fun p hp l ↦ ?_⟩
  have hev := (entryCLM Ψ l).hasSum (hwords p.1 hp).2
  have hp_eq := congrFun (hM.eval_eq p) l
  rw [DiscreteLFT.evalConst_def, hM.D_eq_zero, zero_add] at hp_eq
  rw [show entryCLM Ψ l (M.C * deltaConst S p.1 * (1 - M.A * deltaConst S p.1)⁻¹ * M.B) =
    ψ p l from hp_eq.symm] at hev
  have hhas : HasSum
      (fun w : List ι ↦ if w = [] then 0 else (w.map p.1).prod * M.formalIO w l 0) (ψ p l) :=
    hev.congr_fun fun w ↦ by by_cases hw : w = [] <;> simp [entryCLM_apply, hw, smul_eq_mul]
  exact ⟨hhas.summable, hhas⟩
end WithRealizationVars

/-- Scaled LFT realization `(c • M.A, M.B, c • M.C, 0)` corresponding to `p ↦ M.evalConst (c • p)`
when `M.D = 0`. -/
def scaledPsiLFT {ι : Type*} {S : ι → Type*} {Ψ : Type*}
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (c : ℝ) : DiscreteLFT ι S (Fin 1) Ψ ℝ where
  A := c • M.A; B := M.B; C := c • M.C; D := 0

section ScaledPsiLFTLemmas
variable {ι : Type*} {S : ι → Type*} {Ψ : Type*} (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (c : ℝ)
theorem scaledPsiLFT_def :
    scaledPsiLFT M c = { A := c • M.A, B := M.B, C := c • M.C, D := 0 } := by rfl
@[simp] lemma scaledPsiLFT_A : (scaledPsiLFT M c).A = c • M.A := by rfl
@[simp] lemma scaledPsiLFT_B : (scaledPsiLFT M c).B = M.B := by rfl
@[simp] lemma scaledPsiLFT_C : (scaledPsiLFT M c).C = c • M.C := by rfl
@[simp] lemma scaledPsiLFT_D : (scaledPsiLFT M c).D = 0 := by rfl
end ScaledPsiLFTLemmas

private lemma deltaConst_smul {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    [∀ i, DecidableEq (S i)] (c : ℝ) (p : ι → ℝ) :
    deltaConst S (c • p) = c • deltaConst S p := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; by_cases hab : a = b <;> simp [hab]
  · simp [hij]

section ScaledEval
variable {ι : Type*} {S : ι → Type*} {Ψ : Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Unconditional algebraic scaling identity for `scaledPsiLFT` when `M.D = 0`. -/
theorem scaledPsiLFT_evalConst {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (c : ℝ) (p : ι → ℝ) : (scaledPsiLFT M c).evalConst p = M.evalConst (c • p) := by
  rw [DiscreteLFT.evalConst_def, DiscreteLFT.evalConst_def, scaledPsiLFT_A, scaledPsiLFT_B,
    scaledPsiLFT_C, scaledPsiLFT_D, hD, zero_add, zero_add, deltaConst_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Repaired scaling lemma for recognizable realizations: whenever `0 ≤ c` and `c * ‖M.A‖ < 1`,
`scaledPsiLFT M c` is strictly stable, well-posed across `UnitHyperCube ι`, and evaluates to
`M.evalConst (c • p.1)`. -/
theorem scaledPsiLFT_isStable_and_evalConst {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c * ‖M.A‖ < 1) :
    (scaledPsiLFT M c).IsStable ∧ ∀ p : UnitHyperCube ι,
      IsUnit (1 - (scaledPsiLFT M c).A * deltaConst S p.1) ∧
        (scaledPsiLFT M c).evalConst p.1 = M.evalConst (c • p.1) := by
  have hS : (scaledPsiLFT M c).IsStable := by
    have htmp := M.isStable_scaled_of_nonneg_mul_lt_one hc0 hc
    rw [DiscreteLFT.isStable_iff] at htmp ⊢; simpa [scaledPsiLFT_A] using htmp
  exact ⟨hS, fun p ↦ ⟨hS.isUnit_one_sub_A_mul_deltaConst p.2, scaledPsiLFT_evalConst hD c p.1⟩⟩
end ScaledEval

end RecognizableFunctions

/-! ### 2. Auxiliary series and minimal stable realization -/

section AuxiliaryPsiSystem

/-- Block matrix `[[A_l, B_l], [C_l, D_l]]` for scheduling index `l : Option Ψ`. -/
def sysBlockMatrix {P Ψ X U Y R : Type*} (sys : AffineLPV P Ψ X U Y R) (l : Option Ψ) :
    Matrix (X ⊕ Y) (X ⊕ U) R := Matrix.fromBlocks (sys.A l) (sys.B l) (sys.C l) (sys.D l)

section SysBlockMatrixLemmas
variable {P Ψ X U Y R : Type*} (sys : AffineLPV P Ψ X U Y R) (l : Option Ψ)
theorem sysBlockMatrix_def :
    sysBlockMatrix sys l = Matrix.fromBlocks (sys.A l) (sys.B l) (sys.C l) (sys.D l) := by rfl
@[simp] lemma sysBlockMatrix_inl_inl (x₁ x₂ : X) :
    sysBlockMatrix sys l (Sum.inl x₁) (Sum.inl x₂) = sys.A l x₁ x₂ := by rfl
@[simp] lemma sysBlockMatrix_inl_inr (x : X) (u : U) :
    sysBlockMatrix sys l (Sum.inl x) (Sum.inr u) = sys.B l x u := by rfl
@[simp] lemma sysBlockMatrix_inr_inl (y : Y) (x : X) :
    sysBlockMatrix sys l (Sum.inr y) (Sum.inl x) = sys.C l y x := by rfl
@[simp] lemma sysBlockMatrix_inr_inr (y : Y) (u : U) :
    sysBlockMatrix sys l (Sum.inr y) (Sum.inr u) = sys.D l y u := by rfl
end SysBlockMatrixLemmas

section TildeSDefs
variable {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*} [DecidableEq ι]
  [∀ i, DecidableEq (S i)] [Fintype ι] [∀ i, Fintype (S i)] [Fintype Ψ]
/-- Weighted formal power series `\tilde{S}_\Sigma(ν) = ∑ l, S^l(ν) • [[A_l, B_l], [C_l, D_l]]`
associated with an AF-LPV system `sys` and an LFT realization `M` of `ψ`. -/
def tildeS_Sigma (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ)
    (ν : List ι) : Matrix (X ⊕ Y) (X ⊕ U) ℝ :=
  ∑ l : Ψ, (M.formalIO ν l 0) • sysBlockMatrix sys (some l)
/-- `A`-component `\tilde{S}_A(ν) = ∑ l, S^l(ν) • A_l` of `tildeS_Sigma`. -/
def tildeS_A (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ) (ν : List ι) :
    Matrix X X ℝ := ∑ l : Ψ, (M.formalIO ν l 0) • sys.A (some l)
/-- `B`-component `\tilde{S}_B(ν) = ∑ l, S^l(ν) • B_l` of `tildeS_Sigma`. -/
def tildeS_B (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ) (ν : List ι) :
    Matrix X U ℝ := ∑ l : Ψ, (M.formalIO ν l 0) • sys.B (some l)
/-- `C`-component `\tilde{S}_C(ν) = ∑ l, S^l(ν) • C_l` of `tildeS_Sigma`. -/
def tildeS_C (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ) (ν : List ι) :
    Matrix Y X ℝ := ∑ l : Ψ, (M.formalIO ν l 0) • sys.C (some l)
/-- `D`-component `\tilde{S}_D(ν) = ∑ l, S^l(ν) • D_l` of `tildeS_Sigma`. -/
def tildeS_D (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ) (ν : List ι) :
    Matrix Y U ℝ := ∑ l : Ψ, (M.formalIO ν l 0) • sys.D (some l)
section TildeSLemmas
variable (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ) (ν : List ι)
theorem tildeS_Sigma_def :
    tildeS_Sigma M sys ν = ∑ l : Ψ, (M.formalIO ν l 0) • sysBlockMatrix sys (some l) := by rfl
theorem tildeS_A_def : tildeS_A M sys ν = ∑ l : Ψ, (M.formalIO ν l 0) • sys.A (some l) := by rfl
theorem tildeS_B_def : tildeS_B M sys ν = ∑ l : Ψ, (M.formalIO ν l 0) • sys.B (some l) := by rfl
theorem tildeS_C_def : tildeS_C M sys ν = ∑ l : Ψ, (M.formalIO ν l 0) • sys.C (some l) := by rfl
theorem tildeS_D_def : tildeS_D M sys ν = ∑ l : Ψ, (M.formalIO ν l 0) • sys.D (some l) := by rfl
@[simp] lemma tildeS_Sigma_inl_inl (x₁ x₂ : X) :
    tildeS_Sigma M sys ν (Sum.inl x₁) (Sum.inl x₂) = tildeS_A M sys ν x₁ x₂ := by
  simp [tildeS_Sigma_def, tildeS_A_def, Matrix.sum_apply]
@[simp] lemma tildeS_Sigma_inl_inr (x : X) (u : U) :
    tildeS_Sigma M sys ν (Sum.inl x) (Sum.inr u) = tildeS_B M sys ν x u := by
  simp [tildeS_Sigma_def, tildeS_B_def, Matrix.sum_apply]
@[simp] lemma tildeS_Sigma_inr_inl (y : Y) (x : X) :
    tildeS_Sigma M sys ν (Sum.inr y) (Sum.inl x) = tildeS_C M sys ν y x := by
  simp [tildeS_Sigma_def, tildeS_C_def, Matrix.sum_apply]
@[simp] lemma tildeS_Sigma_inr_inr (y : Y) (u : U) :
    tildeS_Sigma M sys ν (Sum.inr y) (Sum.inr u) = tildeS_D M sys ν y u := by
  simp [tildeS_Sigma_def, tildeS_D_def, Matrix.sum_apply]
/-- Block decomposition of `tildeS_Sigma` into `tildeS_A`, `tildeS_B`, `tildeS_C`, `tildeS_D`. -/
theorem tildeS_Sigma_eq_fromBlocks : tildeS_Sigma M sys ν = Matrix.fromBlocks
    (tildeS_A M sys ν) (tildeS_B M sys ν) (tildeS_C M sys ν) (tildeS_D M sys ν) := by
  ext i j; cases i <;> cases j <;> simp
end TildeSLemmas
@[simp] lemma tildeS_Sigma_nil {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) : tildeS_Sigma M sys [] = 0 := by simp [tildeS_Sigma_def, hD]
@[simp] lemma tildeS_A_nil {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) : tildeS_A M sys [] = 0 := by simp [tildeS_A_def, hD]
@[simp] lemma tildeS_B_nil {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) : tildeS_B M sys [] = 0 := by simp [tildeS_B_def, hD]
@[simp] lemma tildeS_C_nil {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) : tildeS_C M sys [] = 0 := by simp [tildeS_C_def, hD]
@[simp] lemma tildeS_D_nil {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) : tildeS_D M sys [] = 0 := by simp [tildeS_D_def, hD]
end TildeSDefs

/-- The auxiliary Kronecker-lifted LFT `\widetilde{\mathcal{M}}(\Sigma, \psi)` realizing
`\tilde{S}_\Sigma`. -/
def tildeM_Psi {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*} [Fintype Ψ] [Fintype X]
    [DecidableEq X] [Fintype U] [DecidableEq U] (M : DiscreteLFT ι S (Fin 1) Ψ ℝ)
    (sys : AffineLPV P Ψ X U Y ℝ) : DiscreteLFT ι (fun i ↦ S i × (X ⊕ U)) (X ⊕ U) (X ⊕ Y) ℝ where
  A := (M.kronRight (X ⊕ U)).A
  B := Matrix.of fun p u ↦ (M.kronRight (X ⊕ U)).B p (0, u)
  C := (Matrix.of fun row (q : Ψ × (X ⊕ U)) ↦ sysBlockMatrix sys (some q.1) row q.2) *
    (M.kronRight (X ⊕ U)).C
  D := 0

section TildeMPsiLemmas
variable {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*} [Fintype Ψ] [Fintype X]
  [DecidableEq X] [Fintype U] [DecidableEq U] (M : DiscreteLFT ι S (Fin 1) Ψ ℝ)
  (sys : AffineLPV P Ψ X U Y ℝ)
theorem tildeM_Psi_def : tildeM_Psi M sys =
    { A := (M.kronRight (X ⊕ U)).A
      B := Matrix.of fun p u ↦ (M.kronRight (X ⊕ U)).B p (0, u)
      C := (Matrix.of fun row (q : Ψ × (X ⊕ U)) ↦ sysBlockMatrix sys (some q.1) row q.2) *
        (M.kronRight (X ⊕ U)).C
      D := 0 } := by rfl
@[simp] lemma tildeM_Psi_A : (tildeM_Psi M sys).A = (M.kronRight (X ⊕ U)).A := by rfl
@[simp] lemma tildeM_Psi_B :
    (tildeM_Psi M sys).B = Matrix.of fun p u ↦ (M.kronRight (X ⊕ U)).B p (0, u) := by rfl
theorem tildeM_Psi_C :
    (tildeM_Psi M sys).C = (Matrix.of fun row (q : Ψ × (X ⊕ U)) ↦
      sysBlockMatrix sys (some q.1) row q.2) * (M.kronRight (X ⊕ U)).C := by rfl
@[simp] lemma tildeM_Psi_D : (tildeM_Psi M sys).D = 0 := by rfl
end TildeMPsiLemmas

/-- `tildeM_Psi` inherits strict stability from `M`. -/
theorem tildeM_Psi_isStable {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (S i)] [Fintype Ψ] [Fintype X] [DecidableEq X] [Fintype U]
    [DecidableEq U] {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hS : M.IsStable)
    (sys : AffineLPV P Ψ X U Y ℝ) : (tildeM_Psi M sys).IsStable := by
  have hK := hS.kronRight (X ⊕ U)
  rw [DiscreteLFT.isStable_iff] at hK ⊢; simpa [tildeM_Psi_A] using hK

section TildeMPsiEval
variable {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U]
private lemma tildeM_Psi_wordAFull (M : DiscreteLFT ι S (Fin 1) Ψ ℝ)
    (sys : AffineLPV P Ψ X U Y ℝ) (ν : List ι) :
    (tildeM_Psi M sys).wordAFull ν = (M.kronRight (X ⊕ U)).wordAFull ν := by
  cases ν <;> simp [DiscreteLFT.wordAFull_def, tildeM_Psi_A]

/-- `tildeM_Psi` realizes `tildeS_Sigma M sys` when `M.D = 0`. -/
theorem tildeM_Psi_formalIO {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) : (tildeM_Psi M sys).formalIO = tildeS_Sigma M sys := by
  funext ν; cases ν with
  | nil => rw [DiscreteLFT.formalIO_nil, tildeM_Psi_D, tildeS_Sigma_nil hD]
  | cons i rest =>
    let Wsys : Matrix (X ⊕ Y) (Ψ × (X ⊕ U)) ℝ :=
      Matrix.of fun row q ↦ sysBlockMatrix sys (some q.1) row q.2
    let Ein : Matrix (Fin 1 × (X ⊕ U)) (X ⊕ U) ℝ := Matrix.of fun q u ↦ if q.2 = u then 1 else 0
    have hB_eq : (tildeM_Psi M sys).B = (M.kronRight (X ⊕ U)).B * Ein := by
      ext p u; rw [tildeM_Psi_B, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_one]; simp [Finset.sum_ite_eq', Ein]
    have hform : (tildeM_Psi M sys).formalIO (i :: rest) =
        Wsys * (M.formalIO (i :: rest) ⊗ₖ (1 : Matrix (X ⊕ U) (X ⊕ U) ℝ)) * Ein := by
      rw [DiscreteLFT.formalIO_def]; dsimp only
      rw [tildeM_Psi_C, tildeM_Psi_wordAFull, hB_eq, ← Matrix.mul_assoc _ _ Ein]
      congr 1; simp only [Matrix.mul_assoc]
      rw [← M.kronRight_formalIO (X ⊕ U) (i :: rest), DiscreteLFT.formalIO_def]; dsimp only
      simp only [Matrix.mul_assoc]; rfl
    rw [hform]; ext row u
    rw [tildeS_Sigma_def, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Finset.sum_eq_single u]
    · simp only [Ein, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single u (fun c _ hc ↦ by simp [hc]) (by simp)]; simp [Wsys, mul_comm]
    · intro c _ hc; simp [Ein, hc]
    · simp

/-- Convergence of the `evalConst` evaluation of `tildeM_Psi M sys` to `∑ l, ψ p l • S_l`. -/
theorem tildeM_Psi_evalConst [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (sys : AffineLPV P Ψ X U Y ℝ) (p : UnitHyperCube ι) :
    IsUnit (1 - (tildeM_Psi M sys).A * deltaConst (fun i ↦ S i × (X ⊕ U)) p.1) ∧
      (tildeM_Psi M sys).evalConst p.1 = ∑ l : Ψ, ψ p l • sysBlockMatrix sys (some l) := by
  have _ := Fintype.ofFinite Y; have hS_tilde := tildeM_Psi_isStable hM.isStable sys
  refine ⟨hS_tilde.isUnit_one_sub_A_mul_deltaConst p.2, ?_⟩
  have hs_tilde := (hS_tilde.hasSum_evalConst_degree p.2).1
  rw [DiscreteLFT.evalConst_def, tildeM_Psi_D, zero_add]
  have hs_sum : HasSum (fun k : ℕ ↦ ∑ v : Fin (k + 1) → ι,
      (∏ r : Fin (k + 1), p.1 (v r)) • (tildeM_Psi M sys).formalIO (List.ofFn v))
      (∑ l : Ψ, ψ p l • sysBlockMatrix sys (some l)) := by
    have hcomp : ∀ l : Ψ, HasSum (fun k : ℕ ↦ (∑ v : Fin (k + 1) → ι,
        (∏ r : Fin (k + 1), p.1 (v r)) * M.formalIO (List.ofFn v) l 0) •
          sysBlockMatrix sys (some l)) (ψ p l • sysBlockMatrix sys (some l)) := fun l ↦
      (recognizable_hasSum_degree hM p l).1.smul_const (sysBlockMatrix sys (some l))
    refine (hasSum_sum fun l _ ↦ hcomp l).congr_fun fun k ↦ ?_
    rw [tildeM_Psi_formalIO hM.D_eq_zero sys]
    simp only [tildeS_Sigma_def, Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp_rw [smul_smul, mul_comm (∏ r : Fin (k + 1), p.1 _) _, ← Finset.sum_smul]
  exact hs_tilde.unique hs_sum
end TildeMPsiEval

/-- There exists a minimal, stable, zero-feedthrough realization `M_psi` of
`tildeS_Sigma M sys`. -/
theorem exists_minimalStablePsiLFT {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ] [Finite X]
    [Finite U] {ψ : UnitHyperCube ι → Ψ → ℝ} {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    (hM : IsPsiRealization ψ M) (sys : AffineLPV P Ψ X U Y ℝ) :
    ∃ (r : ι → ℕ) (M_psi : DiscreteLFT ι (fun i ↦ Fin (r i)) (X ⊕ U) (X ⊕ Y) ℝ),
      M_psi.IsMinimal ∧ M_psi.IsStable ∧ M_psi.D = 0 ∧
        M_psi.formalIO = tildeS_Sigma M sys := by
  have _ := Fintype.ofFinite X; have _ := Fintype.ofFinite U; classical
  obtain ⟨r, M_psi, _, _, hmin, hstab, hIO, _⟩ :=
    (tildeM_Psi_isStable hM.isStable sys).exists_minimal_stable_realization (tildeM_Psi M sys)
  have hIO_eq := hIO.trans (tildeM_Psi_formalIO hM.D_eq_zero sys)
  exact ⟨r, M_psi, hmin, hstab,
    by rw [← M_psi.formalIO_nil, congrFun hIO_eq [], tildeS_Sigma_nil hM.D_eq_zero sys], hIO_eq⟩

/-- Any stable LFT realization `M_psi` of `tildeS_Sigma M sys` evaluates to
`∑ l, ψ p l • [[A_l, B_l], [C_l, D_l]]` for every `p : UnitHyperCube ι`. -/
theorem minimalStablePsiLFT_evalConst {ι : Type*} {S S_bar : ι → Type*} {P Ψ X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype Ψ] [Finite X] [Finite U]
    [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ} {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    (hM : IsPsiRealization ψ M) (sys : AffineLPV P Ψ X U Y ℝ)
    {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ} (hS_psi : M_psi.IsStable)
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) (p : UnitHyperCube ι) :
    IsUnit (1 - M_psi.A * deltaConst S_bar p.1) ∧
      M_psi.evalConst p.1 = ∑ l : Ψ, ψ p l • sysBlockMatrix sys (some l) := by
  have _ := Fintype.ofFinite X; have _ := Fintype.ofFinite U; have _ := Fintype.ofFinite Y
  classical
  refine ⟨hS_psi.isUnit_one_sub_A_mul_deltaConst p.2, ?_⟩
  have hD_psi : M_psi.D = 0 := by
    rw [← M_psi.formalIO_nil, congrFun hIO [], tildeS_Sigma_nil hM.D_eq_zero sys]
  have hs_psi := (hS_psi.hasSum_evalConst_degree p.2).1
  have hs_tilde := ((tildeM_Psi_isStable hM.isStable sys).hasSum_evalConst_degree p.2).1
  rw [hIO, ← tildeM_Psi_formalIO hM.D_eq_zero sys] at hs_psi
  rw [DiscreteLFT.evalConst_def, hD_psi, zero_add, hs_psi.unique hs_tilde]
  have htmp := (tildeM_Psi_evalConst hM sys p).2
  rwa [DiscreteLFT.evalConst_def, tildeM_Psi_D, zero_add] at htmp
end AuxiliaryPsiSystem

/-! ### 3. Associated LFT `falpvToLFT`, scheduling feedback, and word decomposition -/

section AssociatedLFT

section MathcalDefs
variable {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
  (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
/-- State-input partition `\mathcal{G}_x` consisting of the first `X` columns of `M_psi.B`. -/
def mathcalGx : Matrix (Σ i, S_bar i) X ℝ := Matrix.of fun p x ↦ M_psi.B p (Sum.inl x)
/-- Control-input partition `\mathcal{G}_u` consisting of the last `U` columns of `M_psi.B`. -/
def mathcalGu : Matrix (Σ i, S_bar i) U ℝ := Matrix.of fun p u ↦ M_psi.B p (Sum.inr u)
/-- State-output partition `\mathcal{H}_x` consisting of the first `X` rows of `M_psi.C`. -/
def mathcalHx : Matrix X (Σ i, S_bar i) ℝ := Matrix.of fun x p ↦ M_psi.C (Sum.inl x) p
/-- Measurement-output partition `\mathcal{H}_y` consisting of the last `Y` rows of `M_psi.C`. -/
def mathcalHy : Matrix Y (Σ i, S_bar i) ℝ := Matrix.of fun y p ↦ M_psi.C (Sum.inr y) p
theorem mathcalGx_def : mathcalGx M_psi = Matrix.of fun p x ↦ M_psi.B p (Sum.inl x) := by rfl
theorem mathcalGu_def : mathcalGu M_psi = Matrix.of fun p u ↦ M_psi.B p (Sum.inr u) := by rfl
theorem mathcalHx_def : mathcalHx M_psi = Matrix.of fun x p ↦ M_psi.C (Sum.inl x) p := by rfl
theorem mathcalHy_def : mathcalHy M_psi = Matrix.of fun y p ↦ M_psi.C (Sum.inr y) p := by rfl
@[simp] lemma mathcalGx_apply (p : Σ i, S_bar i) (x : X) :
    mathcalGx M_psi p x = M_psi.B p (Sum.inl x) := by rfl
@[simp] lemma mathcalGu_apply (p : Σ i, S_bar i) (u : U) :
    mathcalGu M_psi p u = M_psi.B p (Sum.inr u) := by rfl
@[simp] lemma mathcalHx_apply (x : X) (p : Σ i, S_bar i) :
    mathcalHx M_psi x p = M_psi.C (Sum.inl x) p := by rfl
@[simp] lemma mathcalHy_apply (y : Y) (p : Σ i, S_bar i) :
    mathcalHy M_psi y p = M_psi.C (Sum.inr y) p := by rfl
/-- Block `i` slice of `mathcalGx M_psi`. -/
def mathcalGxBlock (i : ι) : Matrix (S_bar i) X ℝ :=
  Matrix.of fun a x ↦ M_psi.blockB i a (Sum.inl x)
/-- Block `i` slice of `mathcalGu M_psi`. -/
def mathcalGuBlock (i : ι) : Matrix (S_bar i) U ℝ :=
  Matrix.of fun a u ↦ M_psi.blockB i a (Sum.inr u)
/-- Block `i` slice of `mathcalHx M_psi`. -/
def mathcalHxBlock (i : ι) : Matrix X (S_bar i) ℝ :=
  Matrix.of fun x a ↦ M_psi.blockC i (Sum.inl x) a
/-- Block `i` slice of `mathcalHy M_psi`. -/
def mathcalHyBlock (i : ι) : Matrix Y (S_bar i) ℝ :=
  Matrix.of fun y a ↦ M_psi.blockC i (Sum.inr y) a
theorem mathcalGxBlock_def (i : ι) :
    mathcalGxBlock M_psi i = Matrix.of fun a x ↦ M_psi.blockB i a (Sum.inl x) := by rfl
theorem mathcalGuBlock_def (i : ι) :
    mathcalGuBlock M_psi i = Matrix.of fun a u ↦ M_psi.blockB i a (Sum.inr u) := by rfl
theorem mathcalHxBlock_def (i : ι) :
    mathcalHxBlock M_psi i = Matrix.of fun x a ↦ M_psi.blockC i (Sum.inl x) a := by rfl
theorem mathcalHyBlock_def (i : ι) :
    mathcalHyBlock M_psi i = Matrix.of fun y a ↦ M_psi.blockC i (Sum.inr y) a := by rfl
@[simp] lemma mathcalGxBlock_apply (i : ι) (a : S_bar i) (x : X) :
    mathcalGxBlock M_psi i a x = M_psi.blockB i a (Sum.inl x) := by rfl
@[simp] lemma mathcalGuBlock_apply (i : ι) (a : S_bar i) (u : U) :
    mathcalGuBlock M_psi i a u = M_psi.blockB i a (Sum.inr u) := by rfl
@[simp] lemma mathcalHxBlock_apply (i : ι) (x : X) (a : S_bar i) :
    mathcalHxBlock M_psi i x a = M_psi.blockC i (Sum.inl x) a := by rfl
@[simp] lemma mathcalHyBlock_apply (i : ι) (y : Y) (a : S_bar i) :
    mathcalHyBlock M_psi i y a = M_psi.blockC i (Sum.inr y) a := by rfl
end MathcalDefs

section Lemma1Eq2
variable {ι : Type*} {S S_bar : ι → Type*} {P Ψ X U Y : Type*} [DecidableEq ι]
  [∀ i, DecidableEq (S i)] [Fintype ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S_bar i)]
  [∀ i, Fintype (S_bar i)] [Fintype Ψ] {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
  {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
private lemma formalIO_entry_eq (hIO : M_psi.formalIO = tildeS_Sigma M sys)
    {ν : List ι} (hν : ν ≠ []) (r : X ⊕ Y) (c : X ⊕ U) :
    (M_psi.C * M_psi.wordAFull ν * M_psi.B) r c = tildeS_Sigma M sys ν r c := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hν
  have h := congrFun hIO (i :: rest); rw [DiscreteLFT.formalIO_def] at h
  exact congrFun (congrFun h r) c
/-- Block recovery `(FALPV2LFT:lemma1:eq2)` for `tildeS_A` along nonempty words `ν ≠ []`. -/
theorem mathcalHx_mul_wordAFull_mul_mathcalGx_eq_tildeS_A
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {ν : List ι} (hν : ν ≠ []) :
    mathcalHx M_psi * M_psi.wordAFull ν * mathcalGx M_psi = tildeS_A M sys ν := by
  ext x₁ x₂; simpa [Matrix.mul_apply] using formalIO_entry_eq hIO hν (Sum.inl x₁) (Sum.inl x₂)
/-- Block recovery `(FALPV2LFT:lemma1:eq2)` for `tildeS_B` along nonempty words `ν ≠ []`. -/
theorem mathcalHx_mul_wordAFull_mul_mathcalGu_eq_tildeS_B
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {ν : List ι} (hν : ν ≠ []) :
    mathcalHx M_psi * M_psi.wordAFull ν * mathcalGu M_psi = tildeS_B M sys ν := by
  ext x u; simpa [Matrix.mul_apply] using formalIO_entry_eq hIO hν (Sum.inl x) (Sum.inr u)
/-- Block recovery `(FALPV2LFT:lemma1:eq2)` for `tildeS_C` along nonempty words `ν ≠ []`. -/
theorem mathcalHy_mul_wordAFull_mul_mathcalGx_eq_tildeS_C
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {ν : List ι} (hν : ν ≠ []) :
    mathcalHy M_psi * M_psi.wordAFull ν * mathcalGx M_psi = tildeS_C M sys ν := by
  ext y x; simpa [Matrix.mul_apply] using formalIO_entry_eq hIO hν (Sum.inr y) (Sum.inl x)
/-- Block recovery `(FALPV2LFT:lemma1:eq2)` for `tildeS_D` along nonempty words `ν ≠ []`. -/
theorem mathcalHy_mul_wordAFull_mul_mathcalGu_eq_tildeS_D
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {ν : List ι} (hν : ν ≠ []) :
    mathcalHy M_psi * M_psi.wordAFull ν * mathcalGu M_psi = tildeS_D M sys ν := by
  ext y u; simpa [Matrix.mul_apply] using formalIO_entry_eq hIO hν (Sum.inr y) (Sum.inr u)
end Lemma1Eq2

/-- Block family `none ↦ X`, `some i ↦ S_bar i` for the associated LFT `falpvToLFT`. -/
@[expose, reducible]
def falpvStateFam {ι : Type*} (X : Type u) (S_bar : ι → Type u) : Option ι → Type u
  | none => X | some i => S_bar i

/-- Finite type instance for `falpvStateFam X S_bar k`. -/
scoped instance instFintypeFalpvStateFam {ι : Type*} {X : Type u} {S_bar : ι → Type u}
    [Fintype X] [∀ i, Fintype (S_bar i)] : ∀ k : Option ι, Fintype (falpvStateFam X S_bar k)
  | none => inferInstanceAs (Fintype X) | some i => inferInstanceAs (Fintype (S_bar i))

/-- Decidable equality instance for `falpvStateFam X S_bar k`. -/
scoped instance instDecidableEqFalpvStateFam {ι : Type*} {X : Type u} {S_bar : ι → Type u}
    [DecidableEq X] [∀ i, DecidableEq (S_bar i)] :
    ∀ k : Option ι, DecidableEq (falpvStateFam X S_bar k)
  | none => inferInstanceAs (DecidableEq X) | some i => inferInstanceAs (DecidableEq (S_bar i))

/-- Canonical equivalence `(Σ k : Option ι, falpvStateFam X S_bar k) ≃ X ⊕ (Σ i : ι, S_bar i)`. -/
def falpvStateEquiv {ι : Type*} (X : Type u) (S_bar : ι → Type u) :
    (Σ k : Option ι, falpvStateFam X S_bar k) ≃ X ⊕ (Σ i : ι, S_bar i) where
  toFun | ⟨none, x⟩ => Sum.inl x | ⟨some i, s⟩ => Sum.inr ⟨i, s⟩
  invFun | Sum.inl x => ⟨none, x⟩ | Sum.inr ⟨i, s⟩ => ⟨some i, s⟩
  left_inv | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl
@[simp] lemma falpvStateEquiv_none {ι : Type*} (X : Type u) (S_bar : ι → Type u) (x : X) :
    falpvStateEquiv X S_bar ⟨none, x⟩ = Sum.inl x := by rfl
@[simp] lemma falpvStateEquiv_some {ι : Type*} (X : Type u) (S_bar : ι → Type u) (i : ι)
    (s : S_bar i) : falpvStateEquiv X S_bar ⟨some i, s⟩ = Sum.inr ⟨i, s⟩ := by rfl
@[simp] lemma falpvStateEquiv_symm_inl {ι : Type*} (X : Type u) (S_bar : ι → Type u) (x : X) :
    (falpvStateEquiv X S_bar).symm (Sum.inl x) = ⟨none, x⟩ := by rfl
@[simp] lemma falpvStateEquiv_symm_inr {ι : Type*} (X : Type u) (S_bar : ι → Type u)
    (p : Σ i : ι, S_bar i) :
    (falpvStateEquiv X S_bar).symm (Sum.inr p) = ⟨some p.1, p.2⟩ := by rfl

/-- Associated discrete LFT `\mathcal{M}(\Sigma)` constructed from an AF-LPV realization `sys` and
an auxiliary LFT `M_psi` realizing `tildeS_Sigma M sys`. -/
def falpvToLFT {ι : Type*} {P Ψ : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
    (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ) :
    DiscreteLFT (Option ι) (falpvStateFam X S_bar) U Y ℝ where
  A := Matrix.of fun p q ↦ match p, q with
    | ⟨none, x₁⟩, ⟨none, x₂⟩ => sys.A none x₁ x₂
    | ⟨none, x⟩, ⟨some j, b⟩ => M_psi.C (Sum.inl x) ⟨j, b⟩
    | ⟨some i, a⟩, ⟨none, x⟩ => M_psi.B ⟨i, a⟩ (Sum.inl x)
    | ⟨some i, a⟩, ⟨some j, b⟩ => M_psi.A ⟨i, a⟩ ⟨j, b⟩
  B := Matrix.of fun p u ↦ match p with
    | ⟨none, x⟩ => sys.B none x u | ⟨some i, a⟩ => M_psi.B ⟨i, a⟩ (Sum.inr u)
  C := Matrix.of fun y q ↦ match q with
    | ⟨none, x⟩ => sys.C none y x | ⟨some j, b⟩ => M_psi.C (Sum.inr y) ⟨j, b⟩
  D := sys.D none

theorem falpvToLFT_def {ι : Type*} {P Ψ : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
    (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ) :
    falpvToLFT sys M_psi =
      { A := Matrix.of fun p q ↦ match p, q with
          | ⟨none, x₁⟩, ⟨none, x₂⟩ => sys.A none x₁ x₂
          | ⟨none, x⟩, ⟨some j, b⟩ => M_psi.C (Sum.inl x) ⟨j, b⟩
          | ⟨some i, a⟩, ⟨none, x⟩ => M_psi.B ⟨i, a⟩ (Sum.inl x)
          | ⟨some i, a⟩, ⟨some j, b⟩ => M_psi.A ⟨i, a⟩ ⟨j, b⟩
        B := Matrix.of fun p u ↦ match p with
          | ⟨none, x⟩ => sys.B none x u | ⟨some i, a⟩ => M_psi.B ⟨i, a⟩ (Sum.inr u)
        C := Matrix.of fun y q ↦ match q with
          | ⟨none, x⟩ => sys.C none y x | ⟨some j, b⟩ => M_psi.C (Sum.inr y) ⟨j, b⟩
        D := sys.D none } := by rfl

section FalpvToLFTBlocks
variable {ι P Ψ : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
  (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
@[simp] lemma falpvToLFT_blockA_none_none :
    (falpvToLFT sys M_psi).blockA none none = sys.A none := by
  ext a b; rw [DiscreteLFT.blockA_apply]; rfl
@[simp] lemma falpvToLFT_blockA_none_some (j : ι) :
    (falpvToLFT sys M_psi).blockA none (some j) = mathcalHxBlock M_psi j := by
  ext a b; rw [DiscreteLFT.blockA_apply, mathcalHxBlock_apply, DiscreteLFT.blockC_apply]; rfl
@[simp] lemma falpvToLFT_blockA_some_none (i : ι) :
    (falpvToLFT sys M_psi).blockA (some i) none = mathcalGxBlock M_psi i := by
  ext a b; rw [DiscreteLFT.blockA_apply, mathcalGxBlock_apply, DiscreteLFT.blockB_apply]; rfl
@[simp] lemma falpvToLFT_blockA_some_some (i j : ι) :
    (falpvToLFT sys M_psi).blockA (some i) (some j) = M_psi.blockA i j := by
  ext a b; rw [DiscreteLFT.blockA_apply, DiscreteLFT.blockA_apply]; rfl
@[simp] lemma falpvToLFT_blockB_none : (falpvToLFT sys M_psi).blockB none = sys.B none := by
  ext a u; rw [DiscreteLFT.blockB_apply]; rfl
@[simp] lemma falpvToLFT_blockB_some (i : ι) :
    (falpvToLFT sys M_psi).blockB (some i) = mathcalGuBlock M_psi i := by
  ext a u; rw [DiscreteLFT.blockB_apply, mathcalGuBlock_apply, DiscreteLFT.blockB_apply]; rfl
@[simp] lemma falpvToLFT_blockC_none : (falpvToLFT sys M_psi).blockC none = sys.C none := by
  ext y a; rw [DiscreteLFT.blockC_apply]; rfl
@[simp] lemma falpvToLFT_blockC_some (j : ι) :
    (falpvToLFT sys M_psi).blockC (some j) = mathcalHyBlock M_psi j := by
  ext y a; rw [DiscreteLFT.blockC_apply, mathcalHyBlock_apply, DiscreteLFT.blockC_apply]; rfl
@[simp] lemma falpvToLFT_D : (falpvToLFT sys M_psi).D = sys.D none := by simp [falpvToLFT_def]
/-- Total state dimension of `falpvToLFT sys M_psi` equals `sys.dim + M_psi.dim`. -/
theorem falpvToLFT_dim [Fintype ι] [Fintype X] [∀ i, Fintype (S_bar i)] :
    (falpvToLFT sys M_psi).dim = sys.dim + M_psi.dim := by
  rw [DiscreteLFT.dim_def, AffineLPV.dim_def, DiscreteLFT.dim_def,
    Fintype.card_congr (falpvStateEquiv X S_bar), Fintype.card_sum]
end FalpvToLFTBlocks

/-- Backward time-shift operator `\lambda` with zero initial condition. -/
def shiftBack {X : Type*} (s : ℕ → X → ℝ) : ℕ → X → ℝ | 0 => 0 | t + 1 => s t
theorem shiftBack_def {X : Type*} (s : ℕ → X → ℝ) :
    shiftBack s = fun t ↦ match t with | 0 => 0 | n + 1 => s n := by funext t; cases t <;> rfl
@[simp] lemma shiftBack_zero {X : Type*} (s : ℕ → X → ℝ) : shiftBack s 0 = 0 := by rfl
@[simp] lemma shiftBack_succ {X : Type*} (s : ℕ → X → ℝ) (t : ℕ) :
    shiftBack s (t + 1) = s t := by rfl
lemma shiftBack_succ_eq_self_of_zero {X : Type*} {x : ℕ → X → ℝ} (hx0 : x 0 = 0) (t : ℕ) :
    shiftBack (fun s ↦ x (s + 1)) t = x t := by cases t <;> [exact hx0.symm; rfl]

section SchedulingSignals
variable {ι : Type*} {X : Type u} {S_bar : ι → Type u}

/-- Scheduling feedback operator `\Delta(p)` acting on internal signal `z` along `p`. -/
def deltaSchedulingOp (p : ℕ → UnitHyperCube ι)
    (z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ)
    (t : ℕ) : (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ
  | ⟨none, x⟩ => shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩) t x
  | ⟨some i, a⟩ => (p t).1 i * z t ⟨some i, a⟩

section
variable (p : ℕ → UnitHyperCube ι) (z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ)
theorem deltaSchedulingOp_def :
    deltaSchedulingOp p z = fun t q ↦ match q with
      | ⟨none, x⟩ => shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩) t x
      | ⟨some i, a⟩ => (p t).1 i * z t ⟨some i, a⟩ := by rfl
@[simp] lemma deltaSchedulingOp_none_zero (x : X) :
    deltaSchedulingOp p z 0 ⟨none, x⟩ = 0 := by rfl
@[simp] lemma deltaSchedulingOp_none_succ (t : ℕ) (x : X) :
    deltaSchedulingOp p z (t + 1) ⟨none, x⟩ = z t ⟨none, x⟩ := by rfl
@[simp] lemma deltaSchedulingOp_some (t : ℕ) (i : ι) (a : S_bar i) :
    deltaSchedulingOp p z t ⟨some i, a⟩ = (p t).1 i * z t ⟨some i, a⟩ := by rfl
end

/-- Combines `none`-component `z₁` and block `some`-component `z₂` into an LFT signal. -/
def combineLFTSignal (z₁ : ℕ → X → ℝ) (z₂ : ℕ → (Σ i : ι, S_bar i) → ℝ) (t : ℕ) :
    (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ
  | ⟨none, x⟩ => z₁ t x | ⟨some i, a⟩ => z₂ t ⟨i, a⟩

section
variable (z₁ : ℕ → X → ℝ) (z₂ : ℕ → (Σ i : ι, S_bar i) → ℝ)
theorem combineLFTSignal_def :
    combineLFTSignal z₁ z₂ = fun t q ↦ match q with
      | ⟨none, x⟩ => z₁ t x | ⟨some i, a⟩ => z₂ t ⟨i, a⟩ := by rfl
@[simp] lemma combineLFTSignal_none (t : ℕ) (x : X) :
    combineLFTSignal z₁ z₂ t ⟨none, x⟩ = z₁ t x := by rfl
@[simp] lemma combineLFTSignal_some (t : ℕ) (i : ι) (a : S_bar i) :
    combineLFTSignal z₁ z₂ t ⟨some i, a⟩ = z₂ t ⟨i, a⟩ := by rfl
end

section GeneralLFTSol
variable {U Y : Type*} [Fintype ι] [Fintype X] [∀ i, Fintype (S_bar i)] [Fintype U]
  (M_LFT : DiscreteLFT (Option ι) (falpvStateFam X S_bar) U Y ℝ)
  (p : ℕ → UnitHyperCube ι) (z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ)
  (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ)
/-- Feedback trajectory `(z, y, u)` for an `Option ι`-LFT `M_LFT` under `deltaSchedulingOp p`. -/
def IsGeneralLFTSolution : Prop :=
  (∀ t, z t = M_LFT.A *ᵥ deltaSchedulingOp p z t + M_LFT.B *ᵥ u t) ∧
    (∀ t, y t = M_LFT.C *ᵥ deltaSchedulingOp p z t + M_LFT.D *ᵥ u t)
theorem isGeneralLFTSolution_def :
    IsGeneralLFTSolution M_LFT p z y u =
      ((∀ t, z t = M_LFT.A *ᵥ deltaSchedulingOp p z t + M_LFT.B *ᵥ u t) ∧
        (∀ t, y t = M_LFT.C *ᵥ deltaSchedulingOp p z t + M_LFT.D *ᵥ u t)) := by rfl
@[simp] lemma isGeneralLFTSolution_iff :
    IsGeneralLFTSolution M_LFT p z y u ↔
      (∀ t, z t = M_LFT.A *ᵥ deltaSchedulingOp p z t + M_LFT.B *ᵥ u t) ∧
        (∀ t, y t = M_LFT.C *ᵥ deltaSchedulingOp p z t + M_LFT.D *ᵥ u t) := by exact Iff.rfl
end GeneralLFTSol

section LFTSol
variable {P Ψ U Y : Type*} [DecidableEq ι] [Fintype ι] [Fintype X]
  [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype U]
  (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
  (p : ℕ → UnitHyperCube ι) (x : ℕ → X → ℝ) (z_tilde : ℕ → (Σ i : ι, S_bar i) → ℝ)
  (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ)
/-- Partitioned `(sol:LFT)` equations for `falpvToLFT sys M_psi` with zero initial state. -/
def IsLFTSolution : Prop :=
  x 0 = 0 ∧
    (∀ t, x (t + 1) = sys.A none *ᵥ x t +
      mathcalHx M_psi *ᵥ (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + sys.B none *ᵥ u t) ∧
    (∀ t, z_tilde t = mathcalGx M_psi *ᵥ x t +
      M_psi.A *ᵥ (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + mathcalGu M_psi *ᵥ u t) ∧
    (∀ t, y t = sys.C none *ᵥ x t +
      mathcalHy M_psi *ᵥ (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + sys.D none *ᵥ u t)
theorem isLFTSolution_def :
    IsLFTSolution sys M_psi p x z_tilde y u = (x 0 = 0 ∧
      (∀ t, x (t + 1) = sys.A none *ᵥ x t + mathcalHx M_psi *ᵥ
        (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + sys.B none *ᵥ u t) ∧
      (∀ t, z_tilde t = mathcalGx M_psi *ᵥ x t + M_psi.A *ᵥ
        (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + mathcalGu M_psi *ᵥ u t) ∧
      (∀ t, y t = sys.C none *ᵥ x t + mathcalHy M_psi *ᵥ
        (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + sys.D none *ᵥ u t)) := by rfl
@[simp] lemma isLFTSolution_iff :
    IsLFTSolution sys M_psi p x z_tilde y u ↔ x 0 = 0 ∧
      (∀ t, x (t + 1) = sys.A none *ᵥ x t + mathcalHx M_psi *ᵥ
        (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + sys.B none *ᵥ u t) ∧
      (∀ t, z_tilde t = mathcalGx M_psi *ᵥ x t + M_psi.A *ᵥ
        (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + mathcalGu M_psi *ᵥ u t) ∧
      (∀ t, y t = sys.C none *ᵥ x t + mathcalHy M_psi *ᵥ
        (deltaConst S_bar (p t).1 *ᵥ z_tilde t) + sys.D none *ᵥ u t) := by exact Iff.rfl
end LFTSol

private lemma deltaConst_mulVec [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)]
    [∀ i, DecidableEq (S_bar i)] (p : ι → ℝ) (v : (Σ i, S_bar i) → ℝ) :
    deltaConst S_bar p *ᵥ v = fun q ↦ p q.1 * v q := by
  ext q; rw [deltaConst_eq_diagonal, Matrix.mulVec_diagonal]

section FalpvLFTEquiv
variable {P Ψ U Y : Type*} [DecidableEq ι] [Fintype ι] [Fintype X]
  [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype U]
  (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
  (p : ℕ → UnitHyperCube ι)

section
variable (z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ) (u : ℕ → U → ℝ) (t : ℕ)
private lemma falpvToLFT_step_none (a : X) :
    ((falpvToLFT sys M_psi).A *ᵥ deltaSchedulingOp p z t +
      (falpvToLFT sys M_psi).B *ᵥ u t) ⟨none, a⟩ =
      (sys.A none *ᵥ shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩) t +
        mathcalHx M_psi *ᵥ (deltaConst S_bar (p t).1 *ᵥ fun q ↦ z t ⟨some q.1, q.2⟩) +
        sys.B none *ᵥ u t) a := by
  rw [deltaConst_mulVec]; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Fintype.sum_option, falpvToLFT_def, deltaSchedulingOp_def, mathcalHx_def, Matrix.of_apply]
private lemma falpvToLFT_step_some (i : ι) (b : S_bar i) :
    ((falpvToLFT sys M_psi).A *ᵥ deltaSchedulingOp p z t +
      (falpvToLFT sys M_psi).B *ᵥ u t) ⟨some i, b⟩ =
      (mathcalGx M_psi *ᵥ shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩) t +
        M_psi.A *ᵥ (deltaConst S_bar (p t).1 *ᵥ fun q ↦ z t ⟨some q.1, q.2⟩) +
        mathcalGu M_psi *ᵥ u t) ⟨i, b⟩ := by
  rw [deltaConst_mulVec]; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Fintype.sum_option, falpvToLFT_def, deltaSchedulingOp_def, mathcalGx_def, mathcalGu_def,
    Matrix.of_apply]
private lemma falpvToLFT_out (y' : Y) :
    ((falpvToLFT sys M_psi).C *ᵥ deltaSchedulingOp p z t + (falpvToLFT sys M_psi).D *ᵥ u t) y' =
      (sys.C none *ᵥ shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩) t +
        mathcalHy M_psi *ᵥ (deltaConst S_bar (p t).1 *ᵥ fun q ↦ z t ⟨some q.1, q.2⟩) +
        sys.D none *ᵥ u t) y' := by
  rw [deltaConst_mulVec]; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Fintype.sum_option, falpvToLFT_def, deltaSchedulingOp_def, mathcalHy_def, Matrix.of_apply]
end

/-- A trajectory `(z, y, u)` is a general LFT solution of `falpvToLFT sys M_psi` iff its
shifted `none`-part and `some`-part satisfy `IsLFTSolution`. -/
theorem isGeneralLFTSolution_falpvToLFT_iff
    (z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ) (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ) :
    IsGeneralLFTSolution (falpvToLFT sys M_psi) p z y u ↔
      IsLFTSolution sys M_psi p (shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩))
        (fun s q ↦ z s ⟨some q.1, q.2⟩) y u := by
  rw [isGeneralLFTSolution_iff, isLFTSolution_iff]
  constructor
  · rintro ⟨hz, hy⟩; refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · ext a; have h := congrFun (hz t) ⟨none, a⟩; rwa [falpvToLFT_step_none] at h
    · ext ⟨i, b⟩; have h := congrFun (hz t) ⟨some i, b⟩; rwa [falpvToLFT_step_some] at h
    · ext y'; have h := congrFun (hy t) y'; rwa [falpvToLFT_out] at h
  · rintro ⟨_, hx_eq, hzt_eq, hy_eq⟩; refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · ext ⟨k, a⟩; cases k with
      | none => rw [falpvToLFT_step_none]; exact congrFun (hx_eq t) a
      | some i => rw [falpvToLFT_step_some]; exact congrFun (hzt_eq t) ⟨i, a⟩
    · ext y'; rw [falpvToLFT_out]; exact congrFun (hy_eq t) y'

/-- For `x 0 = 0`, `(combineLFTSignal (fun t ↦ x (t + 1)) z_tilde, y, u)` is a general LFT
solution of `falpvToLFT sys M_psi` iff `(x, z_tilde, y, u)` satisfies `IsLFTSolution`. -/
theorem isGeneralLFTSolution_combine_iff {x : ℕ → X → ℝ} (hx0 : x 0 = 0)
    (z_tilde : ℕ → (Σ i : ι, S_bar i) → ℝ) (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ) :
    IsGeneralLFTSolution (falpvToLFT sys M_psi) p
        (combineLFTSignal (fun t ↦ x (t + 1)) z_tilde) y u ↔
      IsLFTSolution sys M_psi p x z_tilde y u := by
  rw [isGeneralLFTSolution_falpvToLFT_iff]
  have h1 : shiftBack (fun s (x' : X) ↦
      combineLFTSignal (fun t ↦ x (t + 1)) z_tilde s ⟨none, x'⟩) = x := by
    ext t a; exact congrFun (shiftBack_succ_eq_self_of_zero hx0 t) a
  have h2 : (fun s q ↦ combineLFTSignal (fun t ↦ x (t + 1)) z_tilde s ⟨some q.1, q.2⟩) =
      z_tilde := rfl
  rw [h1, h2]

/-- Existence equivalence between general LFT solutions with shifted `none`-part and
`IsLFTSolution`. -/
theorem isGeneralLFTSolution_iff_exists_isLFTSolution (x : ℕ → X → ℝ) (y : ℕ → Y → ℝ)
    (u : ℕ → U → ℝ) :
    (∃ z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ,
        IsGeneralLFTSolution (falpvToLFT sys M_psi) p z y u ∧
          shiftBack (fun s (x' : X) ↦ z s ⟨none, x'⟩) = x) ↔
      ∃ z_tilde : ℕ → (Σ i : ι, S_bar i) → ℝ, IsLFTSolution sys M_psi p x z_tilde y u := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun s q ↦ z s ⟨some q.1, q.2⟩, (isGeneralLFTSolution_falpvToLFT_iff _ _ _ _ _ _).mp hz⟩
  · rintro ⟨z_tilde, hsol⟩
    refine ⟨combineLFTSignal (fun t ↦ x (t + 1)) z_tilde,
      (isGeneralLFTSolution_combine_iff sys M_psi p hsol.1 z_tilde y u).mpr hsol, ?_⟩
    ext t a; exact congrFun (shiftBack_succ_eq_self_of_zero hsol.1 t) a
end FalpvLFTEquiv
end SchedulingSignals

section WordDecomp
variable {ι : Type*}

/-- Evaluates a canonical decomposition `(v₁, segs)` into a word over `Option ι`, where each
pair `(α, v_next)` contributes `none^{α + 1}` followed by `v_next.map some`. -/
def evalWordDecomp (v₁ : List ι) (segs : List (ℕ × List ι)) : List (Option ι) :=
  v₁.map some ++ segs.flatMap (fun p ↦ List.replicate (p.1 + 1) none ++ p.2.map some)

theorem evalWordDecomp_def (v₁ : List ι) (segs : List (ℕ × List ι)) :
    evalWordDecomp v₁ segs = v₁.map some ++
      segs.flatMap (fun p ↦ List.replicate (p.1 + 1) none ++ p.2.map some) := by rfl
@[simp] lemma evalWordDecomp_nil (v₁ : List ι) : evalWordDecomp v₁ [] = v₁.map some := by
  simp [evalWordDecomp_def]
lemma evalWordDecomp_cons (v₁ : List ι) (α : ℕ) (v₂ : List ι) (rest : List (ℕ × List ι)) :
    evalWordDecomp v₁ ((α, v₂) :: rest) =
      v₁.map some ++ List.replicate (α + 1) none ++ evalWordDecomp v₂ rest := by
  simp [evalWordDecomp_def, List.append_assoc]

/-- Canonicality predicate for `(α_i - 1, v_{i+1})` segments: every interior segment
`v_2, ..., v_k` is nonempty, while the final suffix `v_{k+1}` may be empty. -/
def IsCanonicalSegs : List (ℕ × List ι) → Prop
  | [] | [_] => True
  | p :: q :: rest => p.2 ≠ [] ∧ IsCanonicalSegs (q :: rest)

theorem isCanonicalSegs_def (segs : List (ℕ × List ι)) :
    IsCanonicalSegs segs = match segs with
      | [] | [_] => True | p :: q :: rest => p.2 ≠ [] ∧ IsCanonicalSegs (q :: rest) := by
  cases segs with | nil => rfl | cons _ r => cases r <;> rfl
@[simp] lemma isCanonicalSegs_nil : IsCanonicalSegs ([] : List (ℕ × List ι)) := trivial
@[simp] lemma isCanonicalSegs_singleton (p : ℕ × List ι) : IsCanonicalSegs [p] := trivial
@[simp] lemma isCanonicalSegs_cons_cons (p q : ℕ × List ι) (rest : List (ℕ × List ι)) :
    IsCanonicalSegs (p :: q :: rest) ↔ p.2 ≠ [] ∧ IsCanonicalSegs (q :: rest) := by
  rw [isCanonicalSegs_def]

private lemma map_some_append_none_inj :
    ∀ {v₁ v₁' : List ι} {t₁ t₂ : List (Option ι)},
      v₁.map some ++ none :: t₁ = v₁'.map some ++ none :: t₂ → v₁ = v₁' ∧ t₁ = t₂
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, h2⟩; obtain ⟨rfl, rfl⟩ := map_some_append_none_inj h2; exact ⟨rfl, rfl⟩

private lemma replicate_none_append_inj :
    ∀ {a b : ℕ} {t₁ t₂ : List (Option ι)},
      t₁.head? ≠ some (none : Option ι) → t₂.head? ≠ some (none : Option ι) →
        List.replicate a (none : Option ι) ++ t₁ = List.replicate b none ++ t₂ → a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, _ + 1, _, _, h1, _, h => by
    rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
    exact absurd (congrArg List.head? h) h1
  | _ + 1, 0, _, _, _, h2, h => by
    rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
    exact absurd (congrArg List.head? h.symm) h2
  | _ + 1, _ + 1, _, _, h1, h2, h => by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at h
    have ⟨hab, ht⟩ := replicate_none_append_inj h1 h2 (List.cons.inj h).2
    exact ⟨congrArg (· + 1) hab, ht⟩

private lemma evalWordDecomp_head_ne_none {v : List ι} {segs : List (ℕ × List ι)}
    (hcan : IsCanonicalSegs ((0, v) :: segs)) :
    (evalWordDecomp v segs).head? ≠ some (none : Option ι) := by
  cases v with
  | cons _ _ => simp [evalWordDecomp_def]
  | nil => cases segs with
    | nil => simp
    | cons q rest => exact absurd rfl ((isCanonicalSegs_cons_cons _ q rest).mp hcan).1

private lemma isCanonicalSegs_tail {a : ℕ} {v : List ι} {segs : List (ℕ × List ι)}
    (hcan : IsCanonicalSegs ((a, v) :: segs)) :
    IsCanonicalSegs segs ∧ IsCanonicalSegs ((0, v) :: segs) := by
  cases segs with
  | nil => exact ⟨trivial, trivial⟩
  | cons q rest =>
    have h := (isCanonicalSegs_cons_cons (a, v) q rest).mp hcan
    exact ⟨h.2, (isCanonicalSegs_cons_cons (0, v) q rest).mpr h⟩

/-- Classification of words containing no `none` symbol (`decomp:word`, first branch). -/
theorem wordDecomp_none_not_mem (w : List (Option ι)) :
    (none : Option ι) ∉ w ↔ ∃! v₁ : List ι, w = v₁.map some := by
  constructor
  · intro hw; have hex : ∃ v₁ : List ι, w = v₁.map some := by
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons c rest ih => cases c with
        | none => exact False.elim (hw (by simp))
        | some i =>
          obtain ⟨v₁, hv₁⟩ := ih fun h ↦ hw (by simp [h]); exact ⟨i :: v₁, by simp [hv₁]⟩
    obtain ⟨v₁, hv₁⟩ := hex
    exact ⟨v₁, hv₁, fun v' hv' ↦
      List.map_injective_iff.mpr (Option.some_injective ι) (hv' ▸ hv₁)⟩
  · rintro ⟨_, rfl, _⟩; simp

/-- Existence of a canonical segment decomposition for any word containing `none`
(`decomp:word`). -/
theorem wordDecomp_exists (w : List (Option ι)) (hw : (none : Option ι) ∈ w) :
    ∃ (v₁ : List ι) (segs : List (ℕ × List ι)),
      segs ≠ [] ∧ IsCanonicalSegs segs ∧ w = evalWordDecomp v₁ segs := by
  induction w with
  | nil => simp at hw
  | cons c rest ih => cases c with
    | some i =>
      obtain ⟨v₁, segs, hne, hcan, hrest⟩ := ih (by simpa using hw)
      exact ⟨i :: v₁, segs, hne, hcan, by simp [evalWordDecomp_def, hrest]⟩
    | none =>
      by_cases hmem : (none : Option ι) ∈ rest
      · obtain ⟨v₁, segs, hne, hcan, hrest⟩ := ih hmem
        obtain ⟨⟨a, v₂⟩, srest, rfl⟩ : ∃ p srest, segs = p :: srest :=
          match segs with | [] => absurd rfl hne | p :: srest => ⟨p, srest, rfl⟩
        cases v₁ with
        | nil =>
          have hcan' : IsCanonicalSegs ((a + 1, v₂) :: srest) := match srest with
            | [] => trivial | q :: r => (isCanonicalSegs_cons_cons _ q r).mpr
                ((isCanonicalSegs_cons_cons _ q r).mp hcan)
          refine ⟨[], (a + 1, v₂) :: srest, List.cons_ne_nil _ _, hcan', ?_⟩
          rw [hrest, evalWordDecomp_cons, evalWordDecomp_cons]; simp [List.replicate_succ]
        | cons j u₁ =>
          refine ⟨[], (0, j :: u₁) :: (a, v₂) :: srest, List.cons_ne_nil _ _,
            (isCanonicalSegs_cons_cons _ _ _).mpr ⟨List.cons_ne_nil j u₁, hcan⟩, ?_⟩
          rw [hrest, evalWordDecomp_cons]; simp [evalWordDecomp_cons]
      · obtain ⟨v₂, hv₂, _⟩ := (wordDecomp_none_not_mem rest).mp hmem
        exact ⟨[], [(0, v₂)], List.cons_ne_nil _ _, trivial, by simp [evalWordDecomp_def, hv₂]⟩

/-- Uniqueness of the canonical segment decomposition (`decomp:word`). -/
theorem wordDecomp_unique :
    ∀ {segs₁ segs₂ : List (ℕ × List ι)} {v₁ v₂ : List ι},
      segs₁ ≠ [] → segs₂ ≠ [] → IsCanonicalSegs segs₁ → IsCanonicalSegs segs₂ →
        evalWordDecomp v₁ segs₁ = evalWordDecomp v₂ segs₂ → v₁ = v₂ ∧ segs₁ = segs₂
  | [], _, _, _, h1, _, _, _, _ => absurd rfl h1
  | _, [], _, _, _, h2, _, _, _ => absurd rfl h2
  | (_, u₁) :: rest₁, (_, u₂) :: rest₂, _, _, _, _, hcan₁, hcan₂, heq => by
    rw [evalWordDecomp_cons, evalWordDecomp_cons, List.replicate_succ, List.replicate_succ] at heq
    simp only [List.append_assoc, List.cons_append] at heq
    obtain ⟨hv, htail⟩ := map_some_append_none_inj heq
    have hc₁ := isCanonicalSegs_tail hcan₁; have hc₂ := isCanonicalSegs_tail hcan₂
    obtain ⟨hab, hrest_eq⟩ := replicate_none_append_inj
      (evalWordDecomp_head_ne_none hc₁.2) (evalWordDecomp_head_ne_none hc₂.2) htail
    subst hv; subst hab
    cases rest₁ with
    | nil => cases rest₂ with
      | nil =>
        rw [evalWordDecomp_nil, evalWordDecomp_nil] at hrest_eq
        exact ⟨rfl, by rw [List.map_injective_iff.mpr (Option.some_injective ι) hrest_eq]⟩
      | cons q r₂ =>
        have hmem : (none : Option ι) ∈ evalWordDecomp u₂ (q :: r₂) := by
          rw [evalWordDecomp_cons]; simp
        rw [← hrest_eq, evalWordDecomp_nil] at hmem; exact absurd hmem (by simp)
    | cons p r₁ => cases rest₂ with
      | nil =>
        have hmem : (none : Option ι) ∈ evalWordDecomp u₁ (p :: r₁) := by
          rw [evalWordDecomp_cons]; simp
        rw [hrest_eq, evalWordDecomp_nil] at hmem; exact absurd hmem (by simp)
      | cons q r₂ =>
        obtain ⟨hu, hr⟩ := wordDecomp_unique (List.cons_ne_nil p r₁) (List.cons_ne_nil q r₂)
          hc₁.1 hc₂.1 hrest_eq
        rw [hu, hr]; exact ⟨rfl, rfl⟩

/-- Combined existence-and-uniqueness characterization (`decomp:word`) for words containing
`none`. -/
theorem wordDecomp_existsUnique (w : List (Option ι)) :
    (none : Option ι) ∈ w ↔
      ∃! p : List ι × List (ℕ × List ι),
        p.2 ≠ [] ∧ IsCanonicalSegs p.2 ∧ w = evalWordDecomp p.1 p.2 := by
  constructor
  · intro hw; obtain ⟨v₁, segs, hne, hcan, hweq⟩ := wordDecomp_exists w hw
    refine ⟨(v₁, segs), ⟨hne, hcan, hweq⟩, fun ⟨v₂, segs₂⟩ ⟨hne₂, hcan₂, hweq₂⟩ ↦ ?_⟩
    obtain ⟨hv, hs⟩ := wordDecomp_unique hne₂ hne hcan₂ hcan (hweq₂.symm.trans hweq)
    exact Prod.ext hv hs
  · rintro ⟨⟨_, segs⟩, ⟨hne, _, rfl⟩, _⟩
    cases segs with | nil => exact absurd rfl hne | cons _ _ => rw [evalWordDecomp_cons]; simp
end WordDecomp

section Lemma2AndPowers

section LiftSomeHelpers
private def liftSomeEmb {ι : Type*} (X : Type u) (S_bar : ι → Type u)
    [DecidableEq ι] [∀ i, DecidableEq (S_bar i)] :
    Matrix (Σ k, falpvStateFam X S_bar k) (Σ i, S_bar i) ℝ :=
  Matrix.of fun p q ↦ match p with
    | ⟨none, _⟩ => 0 | ⟨some i, a⟩ => if (⟨i, a⟩ : Σ m, S_bar m) = q then 1 else 0
private def liftSomeProj {ι : Type*} (X : Type u) (S_bar : ι → Type u)
    [DecidableEq ι] [∀ i, DecidableEq (S_bar i)] :
    Matrix (Σ i, S_bar i) (Σ k, falpvStateFam X S_bar k) ℝ := (liftSomeEmb X S_bar)ᵀ
variable {ι P Ψ U Y : Type*} {X : Type u} {S_bar : ι → Type u}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
private lemma liftSomeProj_mul_apply {α : Type*} [Fintype X]
    (M : Matrix (Σ k, falpvStateFam X S_bar k) α ℝ) (i : ι) (a : S_bar i) (c : α) :
    (liftSomeProj X S_bar * M) ⟨i, a⟩ c = M ⟨some i, a⟩ c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨some i, a⟩ : Σ k, falpvStateFam X S_bar k)]
  · simp [liftSomeProj, liftSomeEmb]
  · rintro ⟨k, b⟩ hp; cases k with
    | none => simp [liftSomeProj, liftSomeEmb]
    | some j => simp [liftSomeProj, liftSomeEmb, show (⟨j, b⟩ : Σ m, S_bar m) ≠ ⟨i, a⟩ from
        fun h ↦ hp (by cases h; rfl)]
private lemma mul_liftSomeEmb_apply {α : Type*} [Fintype X]
    (M : Matrix α (Σ k, falpvStateFam X S_bar k) ℝ) (r : α) (j : ι) (b : S_bar j) :
    (M * liftSomeEmb X S_bar) r ⟨j, b⟩ = M r ⟨some j, b⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨some j, b⟩ : Σ k, falpvStateFam X S_bar k)]
  · simp [liftSomeEmb]
  · rintro ⟨k, a⟩ hp; cases k with
    | none => simp [liftSomeEmb]
    | some i => simp [liftSomeEmb, show (⟨i, a⟩ : Σ m, S_bar m) ≠ ⟨j, b⟩ from
        fun h ↦ hp (by cases h; rfl)]
private lemma liftSomeEmb_mul_blockIn [DecidableEq X] (i : ι) :
    liftSomeEmb X S_bar * blockIn (S := S_bar) i =
      blockIn (S := falpvStateFam X S_bar) (some i) := by
  ext ⟨k, a⟩ b; cases k with
  | none => simp [Matrix.mul_apply, liftSomeEmb, blockIn_apply]
  | some j =>
    rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨j, a⟩ : Σ m, S_bar m)]
    · simp only [liftSomeEmb, Matrix.of_apply, ↓reduceIte, one_mul, blockIn_apply]
      congr 1; exact propext ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩
    · intro q hq; simp [liftSomeEmb, hq.symm]
private lemma blockOut_mul_liftSomeProj [DecidableEq X] (i : ι) :
    blockOut (S := S_bar) i * liftSomeProj X S_bar =
      blockOut (S := falpvStateFam X S_bar) (some i) := by
  have hT := congrArg Matrix.transpose (liftSomeEmb_mul_blockIn (X := X) (S_bar := S_bar) i)
  rw [Matrix.transpose_mul] at hT
  have h1 : (blockIn (S := S_bar) (R := ℝ) i)ᵀ = blockOut (S := S_bar) i := by
    ext a p; simp [blockOut_apply, blockIn_apply, eq_comm]
  have h2 : (blockIn (S := falpvStateFam X S_bar) (R := ℝ) (some i))ᵀ =
      blockOut (S := falpvStateFam X S_bar) (some i) := by
    ext a p; simp [blockOut_apply, blockIn_apply, eq_comm]
  simpa [liftSomeProj, h1, h2] using hT
private lemma blockProjMat_some_eq [DecidableEq X] (i : ι) :
    blockProjMat (S := falpvStateFam X S_bar) (R := ℝ) (some i) =
      liftSomeEmb X S_bar * blockProjMat (S := S_bar) (R := ℝ) i * liftSomeProj X S_bar := by
  rw [blockProjMat_def, blockProjMat_def, ← liftSomeEmb_mul_blockIn, ← blockOut_mul_liftSomeProj]
  simp only [Matrix.mul_assoc]
section
variable [Fintype X] (sys : AffineLPV P Ψ X U Y ℝ)
  (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
private lemma liftSomeProj_mul_A_mul_liftSomeEmb :
    liftSomeProj X S_bar * (falpvToLFT sys M_psi).A * liftSomeEmb X S_bar = M_psi.A := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.mul_assoc, liftSomeProj_mul_apply, mul_liftSomeEmb_apply]; rfl
private lemma blockOut_none_mul_A_mul_liftSomeEmb [DecidableEq X] :
    blockOut (S := falpvStateFam X S_bar) none * (falpvToLFT sys M_psi).A * liftSomeEmb X S_bar =
      mathcalHx M_psi := by
  ext x ⟨j, b⟩; rw [Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_eq_single (⟨none, x⟩ : Σ k, falpvStateFam X S_bar k)]
  · simp [blockOut_apply, mul_liftSomeEmb_apply]; rfl
  · rintro ⟨k, a⟩ hk
    simp [blockOut_apply, show (⟨none, x⟩ : Σ m, falpvStateFam X S_bar m) ≠ ⟨k, a⟩ from hk.symm]
private lemma liftSomeProj_mul_A_mul_blockIn_none [DecidableEq X] :
    liftSomeProj X S_bar * (falpvToLFT sys M_psi).A *
      blockIn (S := falpvStateFam X S_bar) none = mathcalGx M_psi := by
  ext ⟨i, a⟩ x; rw [Matrix.mul_assoc, liftSomeProj_mul_apply, Matrix.mul_apply,
    Fintype.sum_eq_single (⟨none, x⟩ : Σ k, falpvStateFam X S_bar k)]
  · simp [blockIn_apply]; rfl
  · rintro ⟨k, b⟩ hk; simp [blockIn_apply, hk]
private lemma liftSomeProj_mul_B :
    liftSomeProj X S_bar * (falpvToLFT sys M_psi).B = mathcalGu M_psi := by
  ext ⟨i, a⟩ u; rw [liftSomeProj_mul_apply]; rfl
private lemma C_mul_liftSomeEmb :
    (falpvToLFT sys M_psi).C * liftSomeEmb X S_bar = mathcalHy M_psi := by
  ext y ⟨j, b⟩; rw [mul_liftSomeEmb_apply]; rfl
end
end LiftSomeHelpers

private lemma blockOut_mul_blockProjMat {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    [∀ k, DecidableEq (S k)] [Fintype ι] [∀ k, Fintype (S k)] (i : ι) :
    blockOut (S := S) (R := ℝ) i * blockProjMat (S := S) (R := ℝ) i = blockOut (S := S) i := by
  rw [blockProjMat_def, ← Matrix.mul_assoc, blockOut_mul_blockIn_same, Matrix.one_mul]
private lemma blockProjMat_mul_blockIn {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    [∀ k, DecidableEq (S k)] [Fintype ι] [∀ k, Fintype (S k)] (i : ι) :
    blockProjMat (S := S) (R := ℝ) i * blockIn (S := S) (R := ℝ) i = blockIn (S := S) i := by
  rw [blockProjMat_def, Matrix.mul_assoc, blockOut_mul_blockIn_same, Matrix.mul_one]

private lemma falpvToLFT_wordAFull_map_some {ι P Ψ U Y : Type*} {X : Type u} {S_bar : ι → Type u}
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
    (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).wordAFull (v.map some) =
      liftSomeEmb X S_bar * M_psi.wordAFull v * liftSomeProj X S_bar := by
  induction v using List.reverseRecOn with
  | nil => exact absurd rfl hv
  | append_singleton w j ih =>
    by_cases hw : w = []
    · subst hw; simp [blockProjMat_some_eq (X := X) (S_bar := S_bar) j]
    · have hwm : w.map some ≠ [] := by simp [hw]
      rw [List.map_append, List.map_cons, List.map_nil,
        DiscreteLFT.wordAFull_append_singleton _ hwm (some j),
        DiscreteLFT.wordAFull_append_singleton _ hw j, ih hw,
        blockProjMat_some_eq (X := X) (S_bar := S_bar) j]
      have hmid : liftSomeProj X S_bar * ((falpvToLFT sys M_psi).A *
          (liftSomeEmb X S_bar * (M_psi.wordAFull w * liftSomeProj X S_bar))) =
          M_psi.A * (M_psi.wordAFull w * liftSomeProj X S_bar) := by
        simp only [← Matrix.mul_assoc]; rw [liftSomeProj_mul_A_mul_liftSomeEmb]
      simp only [Matrix.mul_assoc]; rw [hmid]

private lemma falpvToLFT_wordAFull_none_cons_mul_blockIn {ι P Ψ U Y : Type*} {X : Type u}
    {S_bar : ι → Type u} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
    (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).wordAFull (none :: v.map some) *
        blockIn (S := falpvStateFam X S_bar) none =
      liftSomeEmb X S_bar * M_psi.wordAFull v * mathcalGx M_psi := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [List.map_cons, DiscreteLFT.wordAFull_cons_cons, ← List.map_cons,
    falpvToLFT_wordAFull_map_some sys M_psi (List.cons_ne_nil i rest)]
  simp only [Matrix.mul_assoc]; rw [blockProjMat_mul_blockIn]
  have hG := liftSomeProj_mul_A_mul_blockIn_none sys M_psi
  simp only [Matrix.mul_assoc] at hG; rw [hG, ← Matrix.mul_assoc]

section Lemma2Main
variable {ι P Ψ U Y : Type*} {S : ι → Type*} {X : Type u} {S_bar : ι → Type u}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [Fintype Ψ] [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
  {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} {sys : AffineLPV P Ψ X U Y ℝ}
  {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
/-- Part 1 of `(FALPV2LFT:lemma2.0)` (with `mathcalGx` per the proof): for nonempty `v`,
`blockOut none * (falpvToLFT sys M_psi).wordAFull (none :: v.map some ++ [none]) * blockIn none`
equals `tildeS_A M sys v`. -/
theorem falpvToLFT_wordAFull_none_some_none
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) :
    blockOut (S := falpvStateFam X S_bar) none *
        (falpvToLFT sys M_psi).wordAFull (none :: v.map some ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) none = tildeS_A M sys v := by
  rw [DiscreteLFT.wordAFull_append_singleton _ (List.cons_ne_nil _ _) none]
  simp only [Matrix.mul_assoc]; rw [falpvToLFT_wordAFull_none_cons_mul_blockIn sys M_psi hv]
  simp only [← Matrix.mul_assoc]
  rw [blockOut_mul_blockProjMat, blockOut_none_mul_A_mul_liftSomeEmb]
  exact mathcalHx_mul_wordAFull_mul_mathcalGx_eq_tildeS_A hIO hv
/-- Part 2 of `(FALPV2LFT:lemma2.0)`: for nonempty `v`,
`(falpvToLFT sys M_psi).reachWord (v.map some) none = tildeS_B M sys v`. -/
theorem falpvToLFT_reachWord_some
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).reachWord (v.map some) none = tildeS_B M sys v := by
  rw [DiscreteLFT.reachWord_def, DiscreteLFT.wordAFull_append_singleton _ (by simp [hv]) none,
    falpvToLFT_wordAFull_map_some sys M_psi hv]; simp only [← Matrix.mul_assoc]
  rw [blockOut_mul_blockProjMat, blockOut_none_mul_A_mul_liftSomeEmb,
    Matrix.mul_assoc (mathcalHx M_psi * M_psi.wordAFull v), liftSomeProj_mul_B]
  exact mathcalHx_mul_wordAFull_mul_mathcalGu_eq_tildeS_B hIO hv
/-- Part 3 of `(FALPV2LFT:lemma2.0)`: for nonempty `v`,
`(falpvToLFT sys M_psi).obsWord none (v.map some) = tildeS_C M sys v`. -/
theorem falpvToLFT_obsWord_none_some
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).obsWord none (v.map some) = tildeS_C M sys v := by
  rw [DiscreteLFT.obsWord_def, Matrix.mul_assoc (falpvToLFT sys M_psi).C,
    falpvToLFT_wordAFull_none_cons_mul_blockIn sys M_psi hv]
  simp only [← Matrix.mul_assoc]; rw [C_mul_liftSomeEmb]
  exact mathcalHy_mul_wordAFull_mul_mathcalGx_eq_tildeS_C hIO hv
/-- Formal IO map of `falpvToLFT sys M_psi` along lifted nonempty words `v.map some`. -/
theorem falpvToLFT_formalIO_some
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).formalIO (v.map some) = tildeS_D M sys v := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [List.map_cons, DiscreteLFT.formalIO_def]; dsimp only
  rw [← List.map_cons, falpvToLFT_wordAFull_map_some sys M_psi (List.cons_ne_nil i rest)]
  simp only [← Matrix.mul_assoc]
  rw [C_mul_liftSomeEmb, Matrix.mul_assoc (mathcalHy M_psi * M_psi.wordAFull (i :: rest)),
    liftSomeProj_mul_B]
  exact mathcalHy_mul_wordAFull_mul_mathcalGu_eq_tildeS_D hIO (List.cons_ne_nil i rest)
/-- Combined `(FALPV2LFT:lemma2.0)` identities (with `mathcalGx` per the proof). -/
theorem falpvToLFT_lemma2_0
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) :
    blockOut (S := falpvStateFam X S_bar) none *
        (falpvToLFT sys M_psi).wordAFull (none :: v.map some ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) none = tildeS_A M sys v ∧
      (falpvToLFT sys M_psi).reachWord (v.map some) none = tildeS_B M sys v ∧
      (falpvToLFT sys M_psi).obsWord none (v.map some) = tildeS_C M sys v :=
  ⟨falpvToLFT_wordAFull_none_some_none hIO hv, falpvToLFT_reachWord_some hIO hv,
    falpvToLFT_obsWord_none_some hIO hv⟩
end Lemma2Main

section NonePowers
variable {ι P Ψ U Y : Type*} {X : Type u} {S_bar : ι → Type u}
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
  (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
private lemma blockProjMat_mul_wordAFull_replicate_none (k : ℕ) :
    blockProjMat (S := falpvStateFam X S_bar) (R := ℝ) none *
        (falpvToLFT sys M_psi).wordAFull (List.replicate (k + 1) none) =
      (falpvToLFT sys M_psi).wordAFull (List.replicate (k + 1) none) := by
  cases k with
  | zero => simp [DiscreteLFT.wordAFull_singleton]
  | succ m => rw [List.replicate_succ', DiscreteLFT.wordAFull_append_singleton _ (by simp) none,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockProjMat_mul_self]
/-- State transition along `k + 1` copies of `none` equals `(sys.A none) ^ k`. -/
theorem falpvToLFT_wordAFull_replicate_none (k : ℕ) :
    blockOut (S := falpvStateFam X S_bar) none *
        (falpvToLFT sys M_psi).wordAFull (List.replicate (k + 1) none) *
        blockIn (S := falpvStateFam X S_bar) none = (sys.A none) ^ k := by
  induction k with
  | zero => simp [DiscreteLFT.wordAFull_singleton, blockProjMat_def, ← Matrix.mul_assoc]
  | succ k ih =>
    rw [List.replicate_succ', DiscreteLFT.wordAFull_append_singleton _ (by simp) none,
      ← blockProjMat_mul_wordAFull_replicate_none sys M_psi k]; simp only [← Matrix.mul_assoc]
    rw [blockOut_mul_blockProjMat, blockProjMat_def (S := falpvStateFam X S_bar) none,
      ← Matrix.mul_assoc (blockOut none * (falpvToLFT sys M_psi).A) (blockIn none),
      blockOut_mul_A_mul_blockIn, falpvToLFT_blockA_none_none,
      Matrix.mul_assoc (sys.A none), Matrix.mul_assoc (sys.A none), ih, ← pow_succ']
/-- Reachability word along `k` copies of `none` equals `(sys.A none) ^ k * sys.B none`. -/
theorem falpvToLFT_reachWord_replicate_none (k : ℕ) :
    (falpvToLFT sys M_psi).reachWord (List.replicate k none) none =
      (sys.A none) ^ k * sys.B none := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', DiscreteLFT.reachWord_append_singleton,
      falpvToLFT_blockA_none_none, ih, ← Matrix.mul_assoc, ← pow_succ']
/-- Observability word along `k` copies of `none` equals `sys.C none * (sys.A none) ^ k`. -/
theorem falpvToLFT_obsWord_replicate_none (k : ℕ) :
    (falpvToLFT sys M_psi).obsWord none (List.replicate k none) =
      sys.C none * (sys.A none) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, DiscreteLFT.obsWord_cons, ih,
      falpvToLFT_blockA_none_none, Matrix.mul_assoc, ← pow_succ]
/-- Formal IO map along `k + 1` copies of `none` equals
`sys.C none * (sys.A none) ^ k * sys.B none`. -/
theorem falpvToLFT_formalIO_replicate_none (k : ℕ) :
    (falpvToLFT sys M_psi).formalIO (List.replicate (k + 1) none) =
      sys.C none * (sys.A none) ^ k * sys.B none := by
  rw [List.replicate_succ, DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB,
    falpvToLFT_obsWord_replicate_none, falpvToLFT_blockB_none]
end NonePowers
end Lemma2AndPowers

end AssociatedLFT

end Papers.arxiv_2505_14993
