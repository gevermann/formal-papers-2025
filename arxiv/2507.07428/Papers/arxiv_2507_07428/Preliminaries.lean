module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneOperator.JointResolvent
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.SumRule

import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for Relocated Fixed-Point Iterations

Section 2 of Atenas, Bauschke, Dao, and Tam (`arXiv:2507.07428v3`): weak sequential closedness,
demiclosedness (`Definition 2.1`), demiclosedness of maximally monotone operators (`Fact 2.2`),
Rockafellar's sum rule (`Fact 2.3`), averaged-operator characterizations (`Fact 2.4`), resolvent
calculus (`Fact 2.5`), deterministic Robbins--Siegmund convergence (`Fact 2.7`), and Opial
sequences (`Definition 2.8`, `Fact 2.9`). (Constant-stepsize Douglas--Rachford convergence,
`Fact 2.6`, is derived in `DouglasRachford.lean`.)
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

section WeakSeqClosedAndDemiclosed

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A subset `D ⊆ X` is weakly sequentially closed if weak limits of sequences in `D` remain in
`D`. -/
def IsWeaklySeqClosed (D : Set X) : Prop :=
  ∀ (x : ℕ → X) (x₀ : X), (∀ n, x n ∈ D) →
    Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) → x₀ ∈ D

theorem isWeaklySeqClosed_def (D : Set X) :
    IsWeaklySeqClosed D =
      (∀ (x : ℕ → X) (x₀ : X), (∀ n, x n ∈ D) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) → x₀ ∈ D) :=
  rfl

@[simp]
theorem isWeaklySeqClosed_iff {D : Set X} :
    IsWeaklySeqClosed D ↔
      ∀ (x : ℕ → X) (x₀ : X), (∀ n, x n ∈ D) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) → x₀ ∈ D :=
  Iff.rfl

/-- Every weakly sequentially closed subset of a real inner product space is strongly sequentially
closed. -/
theorem IsWeaklySeqClosed.isSeqClosed {D : Set X} (hD : IsWeaklySeqClosed D) : IsSeqClosed D :=
  fun x x₀ hx hlim ↦ hD x x₀ hx
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      (f.continuous.tendsto x₀).comp hlim)

/-- The whole space `Set.univ` is weakly sequentially closed. -/
theorem isWeaklySeqClosed_univ : IsWeaklySeqClosed (Set.univ : Set X) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Every norm-closed convex subset of a real inner product space is weakly sequentially closed. -/
theorem IsClosed.isWeaklySeqClosed_of_convex {D : Set X} (hD : IsClosed D)
    (hconv : Convex ℝ D) : IsWeaklySeqClosed D := by
  intro x x₀ hx hlim
  have hweakClosed : IsClosed (toWeakSpace ℝ X '' D) := by
    have hcl := hconv.toWeakSpace_closure ℝ
    rw [hD.closure_eq] at hcl
    rw [hcl]
    exact isClosed_closure
  have hmem : toWeakSpace ℝ X x₀ ∈ toWeakSpace ℝ X '' D :=
    hweakClosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨x n, hx n, rfl⟩)
  obtain ⟨y, hyD, hy⟩ := hmem
  exact ((toWeakSpace ℝ X).injective hy) ▸ hyD

/-- A set-valued operator `T : D ⇉ X` is demiclosed on a nonempty weakly sequentially closed set
`D ⊆ X` if its graph in `D × X` is sequentially closed in `D^weak × X^strong`. -/
def IsSetDemiclosed (D : Set X) (T : X → Set X) : Prop :=
  D.Nonempty ∧ IsWeaklySeqClosed D ∧
    ∀ (x u : ℕ → X) (x₀ u₀ : X), (∀ n, x n ∈ D) → (∀ n, u n ∈ T (x n)) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) →
      Tendsto u atTop (𝓝 u₀) → u₀ ∈ T x₀

theorem isSetDemiclosed_def (D : Set X) (T : X → Set X) :
    IsSetDemiclosed D T =
      (D.Nonempty ∧ IsWeaklySeqClosed D ∧
        ∀ (x u : ℕ → X) (x₀ u₀ : X), (∀ n, x n ∈ D) → (∀ n, u n ∈ T (x n)) →
          Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) →
          Tendsto u atTop (𝓝 u₀) → u₀ ∈ T x₀) :=
  rfl

/-- Single-valued specialization of demiclosedness on `D ⊆ X`. -/
def IsDemiclosed (D : Set X) (T : X → X) : Prop :=
  D.Nonempty ∧ IsWeaklySeqClosed D ∧
    ∀ (x : ℕ → X) (x₀ u₀ : X), (∀ n, x n ∈ D) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) →
      Tendsto (fun n ↦ T (x n)) atTop (𝓝 u₀) → T x₀ = u₀

/-- Single-valued demiclosedness of `T` on `D` equals set-valued demiclosedness of `ofFun T`. -/
theorem isDemiclosed_iff_isSetDemiclosed_ofFun {D : Set X} {T : X → X} :
    IsDemiclosed D T ↔ IsSetDemiclosed D (ofFun T) := by
  refine ⟨fun ⟨hne, hcl, h⟩ ↦ ⟨hne, hcl, fun x u x₀ u₀ hx hu hxlim hulim ↦ ?_⟩,
    fun ⟨hne, hcl, h⟩ ↦ ⟨hne, hcl, fun x x₀ u₀ hx hxlim hulim ↦ ?_⟩⟩
  · have hueq : (fun n ↦ T (x n)) = u := funext fun n ↦ (mem_ofFun_iff.mp (hu n)).symm
    exact mem_ofFun_iff.mpr (h x x₀ u₀ hx hxlim (hueq ▸ hulim)).symm
  · exact (mem_ofFun_iff.mp (h x (fun n ↦ T (x n)) x₀ u₀ hx (fun _ ↦ rfl) hxlim hulim)).symm

/-- Every maximally monotone operator on `X` is demiclosed on `Set.univ`. -/
theorem isSetDemiclosed_of_isMaximalMonotone {A : X → Set X} (hA : IsMaximalMonotone A) :
    IsSetDemiclosed Set.univ A :=
  ⟨⟨0, Set.mem_univ 0⟩, isWeaklySeqClosed_univ,
    fun _ _ _ _ _ hmem hx hu ↦ hA.mem_of_tendsto_toWeakSpace_of_tendsto hx hu hmem⟩

end WeakSeqClosedAndDemiclosed

section MaximalMonotoneAndResolvents

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Rockafellar's full-domain sum rule for maximally monotone operators. -/
theorem isMaximalMonotone_opAdd_of_full_domain {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain A = Set.univ ∨ effectiveDomain B = Set.univ) :
    IsMaximalMonotone (opAdd A B) :=
  IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_or hA hB hdom

/-- For maximally monotone `A` and `γ > 0`, both `J_{γA}` and `Id - J_{γA}` are firmly
nonexpansive and maximally monotone. -/
theorem resolvent_and_sub_properties {A : X → Set X} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (resolvent A γ) ∧
      IsMaximalMonotone (ofFun (resolvent A γ)) ∧
      IsFirmlyNonexpansive (fun x ↦ x - resolvent A γ x) ∧
      IsMaximalMonotone (ofFun (fun x ↦ x - resolvent A γ x)) := by
  have hJ : IsFirmlyNonexpansive (resolvent A γ) := hA.isFirmlyNonexpansive_resolvent hγ
  have hIdJ : IsFirmlyNonexpansive (fun x ↦ x - resolvent A γ x) :=
    isFirmlyNonexpansive_sub_id_iff.mpr hJ
  have hJ_max : IsMaximalMonotone (ofFun (resolvent A γ)) :=
    isMaximalMonotone_ofFun_of_continuous hJ.isMonotoneOperator
      hJ.lipschitzWith_one.continuous
  have hIdJ_max : IsMaximalMonotone (ofFun (fun x ↦ x - resolvent A γ x)) :=
    isMaximalMonotone_ofFun_of_continuous hIdJ.isMonotoneOperator
      hIdJ.lipschitzWith_one.continuous
  exact ⟨hJ, hJ_max, hIdJ, hIdJ_max⟩

/-- Resolvent stepsize identity `J_{γA} x = J_{λγ A}(λ x + (1 - λ) J_{γA} x)` for `γ, λ > 0`. -/
theorem resolvent_stepsize_trick {A : X → Set X} (hA : IsMaximalMonotone A)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (x : X) :
    resolvent A γ x = resolvent A (lam * γ) (lam • x + (1 - lam) • resolvent A γ x) := by
  have hlg : 0 < lam * γ := mul_pos hlam hγ
  rw [hA.eq_resolvent_iff_mem hlg]
  have hdiff : (lam • x + (1 - lam) • resolvent A γ x) - resolvent A γ x =
      lam • (x - resolvent A γ x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, smul_smul, mul_inv, mul_comm lam⁻¹ γ⁻¹, mul_assoc, inv_mul_cancel₀ hlam.ne',
    mul_one]
  exact hA.sub_resolvent_mem hγ x

/-- Resolvent stepsize Lipschitz bound
`‖J_{γA} x - J_{λγ A} x‖ ≤ |1 - λ| * ‖J_{γA} x - x‖` for `γ, λ > 0`. -/
theorem norm_resolvent_sub_resolvent_mul_le {A : X → Set X} (hA : IsMaximalMonotone A)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (x : X) :
    ‖resolvent A γ x - resolvent A (lam * γ) x‖ ≤ |1 - lam| * ‖resolvent A γ x - x‖ := by
  have h := hA.norm_resolvent_sub_resolvent_le hγ (mul_pos hlam hγ) x
  have hfac : |γ - lam * γ| / γ = |1 - lam| := by
    rw [show γ - lam * γ = (1 - lam) * γ by ring, abs_mul, abs_of_pos hγ,
      mul_div_cancel_right₀ _ hγ.ne']
  rw [hfac, norm_sub_rev x (resolvent A γ x)] at h
  exact h

/-- Strong convergence `J_{γA} x → P_{\overline{\mathrm{dom}(A)}} x` as `γ → 0⁺`. -/
theorem tendsto_resolvent_nhdsGT_zero {A : X → Set X} (hA : IsMaximalMonotone A) (x : X) :
    Tendsto (fun γ ↦ resolvent A γ x) (𝓝[>] (0 : ℝ))
      (𝓝 (Metric.nearestPointProj (closure (effectiveDomain A)) x)) :=
  hA.tendsto_resolvent_nhdsGT_zero_closure x

end MaximalMonotoneAndResolvents

section AveragedOperators

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma norm_affine_inv_eq {α : ℝ} (hα0 : α ≠ 0) (u v : X) :
    ‖(1 - α⁻¹) • u + α⁻¹ • v‖ ^ 2 =
      ‖u‖ ^ 2 + α⁻¹ * (‖v‖ ^ 2 + (1 - α) / α * ‖u - v‖ ^ 2 - ‖u‖ ^ 2) := by
  rw [norm_one_sub_smul_add_smul_sq α⁻¹ u v]
  field_simp [hα0]
  ring

/-- Inequality characterization of `IsAveraged`: for `α ∈ (0, 1)`, `T` is `α`-averaged iff
`‖T x - T y‖² + ((1 - α) / α) * ‖(x - T x) - (y - T y)‖² ≤ ‖x - y‖²`. -/
theorem isAveraged_iff_contraction {α : ℝ} {T : X → X} :
    IsAveraged α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : X, ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  constructor
  · intro hT
    exact ⟨hT.1, fun x y ↦ hT.norm_sub_sq_add_div_le x y⟩
  · rintro ⟨hα, hineq⟩
    refine ⟨hα, fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x, ?_, fun x ↦ ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : ((1 - α⁻¹) • x + α⁻¹ • T x) - ((1 - α⁻¹) • y + α⁻¹ • T y) =
          (1 - α⁻¹) • (x - y) + α⁻¹ • (T x - T y) := by
        rw [smul_sub, smul_sub]
        abel
      have hsq : ‖((1 - α⁻¹) • x + α⁻¹ • T x) - ((1 - α⁻¹) • y + α⁻¹ • T y)‖ ^ 2 ≤
          ‖x - y‖ ^ 2 := by
        rw [hsub, norm_affine_inv_eq hα.1.ne']
        have hdiff : (x - y) - (T x - T y) = (x - T x) - (y - T y) := by abel
        rw [hdiff]
        have hle := hineq x y
        have hnonpos :
            α⁻¹ * (‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 -
              ‖x - y‖ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hα.1).le (by linarith)
        linarith
      have hsq2 : ‖(1 - α⁻¹) • x + α⁻¹ • T x - ((1 - α⁻¹) • y + α⁻¹ • T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
        hsq
      nlinarith [norm_nonneg ((1 - α⁻¹) • x + α⁻¹ • T x - ((1 - α⁻¹) • y + α⁻¹ • T y)),
        norm_nonneg (x - y)]
    · rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hα.1.ne', one_smul]
      have hc : (1 - α) + α * (1 - α⁻¹) = 0 := by
        field_simp [hα.1.ne']
        ring
      symm
      calc (1 - α) • x + ((α * (1 - α⁻¹)) • x + T x)
          = ((1 - α) + α * (1 - α⁻¹)) • x + T x := by rw [← add_assoc, ← add_smul]
        _ = T x := by rw [hc, zero_smul, zero_add]

/-- For `α ∈ (0, 1)`, `T` is `α`-averaged if and only if `(1 - α⁻¹) • Id + α⁻¹ • T` is
`1`-Lipschitz. -/
theorem isAveraged_iff_lipschitzWith_one_affine {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (T : X → X) :
    IsAveraged α T ↔ LipschitzWith 1 (fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x) := by
  constructor
  · rintro ⟨-, N, hN, hTN⟩
    have hEq : (fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x) = N := by
      ext x
      rw [hTN x, smul_add, smul_smul, smul_smul, mul_comm α⁻¹ α, mul_inv_cancel₀ hα.1.ne',
        one_smul, ← add_assoc, ← add_smul]
      have hc : (1 - α⁻¹) + α⁻¹ * (1 - α) = 0 := by
        field_simp [hα.1.ne']
        ring
      rw [hc, zero_smul, zero_add]
    rwa [hEq]
  · intro hL
    refine ⟨hα, fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x, hL, fun x ↦ ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hα.1.ne', one_smul, ← add_assoc, ← add_smul]
    have hc : (1 - α) + α * (1 - α⁻¹) = 0 := by
      field_simp [hα.1.ne']
      ring
    rw [hc, zero_smul, zero_add]

/-- Relaxation scaling law: for `α ∈ (0, 1)` and `λ ∈ (0, α⁻¹)`, `T` is `α`-averaged if and only
if `(1 - λ) • Id + λ • T` is `(λ * α)`-averaged. -/
theorem isAveraged_iff_relaxed {α lam : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) α⁻¹) (T : X → X) :
    IsAveraged α T ↔ IsAveraged (lam * α) (fun x ↦ (1 - lam) • x + lam • T x) := by
  have hla : lam * α ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hlam.1 hα.1, ?_⟩
    exact (mul_lt_mul_of_pos_right hlam.2 hα.1).trans_eq (inv_mul_cancel₀ hα.1.ne')
  have hOp :
      (fun x ↦ (1 - (lam * α)⁻¹) • x + (lam * α)⁻¹ • ((1 - lam) • x + lam • T x)) =
        (fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x) := by
    ext x
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have h1 : (1 - (lam * α)⁻¹) + (lam * α)⁻¹ * (1 - lam) = 1 - α⁻¹ := by
      field_simp [hlam.1.ne', hα.1.ne']
      ring
    have h2 : (lam * α)⁻¹ * lam = α⁻¹ := by
      field_simp [hlam.1.ne', hα.1.ne']
    rw [h1, h2]
  rw [isAveraged_iff_lipschitzWith_one_affine hα T,
    isAveraged_iff_lipschitzWith_one_affine hla (fun x ↦ (1 - lam) • x + lam • T x), hOp]

/-- Increasing the averaging parameter within `(0, 1)` preserves averagedness. -/
theorem IsAveraged.mono {α β : ℝ} {T : X → X} (hT : IsAveraged α T)
    (hαβ : α ≤ β) (hβ1 : β < 1) : IsAveraged β T := by
  rw [isAveraged_iff_contraction] at hT ⊢
  refine ⟨⟨hT.1.1.trans_le hαβ, hβ1⟩, fun x y ↦ ?_⟩
  have hstep := hT.2 x y
  have hdiv : (1 - β) / β ≤ (1 - α) / α := by
    have h1 : (1 - α) / α - (1 - β) / β = (β - α) / (α * β) := by
      field_simp [hT.1.1.ne', (hT.1.1.trans_le hαβ).ne']
      ring
    have hnn : 0 ≤ (β - α) / (α * β) :=
      div_nonneg (sub_nonneg.mpr hαβ) (mul_pos hT.1.1 (hT.1.1.trans_le hαβ)).le
    linarith
  have hmul : (1 - β) / β * ‖(x - T x) - (y - T y)‖ ^ 2 ≤
      (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  linarith

end AveragedOperators

section RobbinsSiegmundAndOpial

/-- Deterministic Robbins--Siegmund convergence lemma without additive error. -/
theorem robbins_siegmund_paper {α β ε : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) (hε : ∀ n, 0 ≤ ε n)
    (hε_sum : Summable ε) (hrec : ∀ n, α (n + 1) ≤ (1 + ε n) * α n - β n) :
    (∃ l ≥ 0, Tendsto α atTop (𝓝 l)) ∧ Summable β := by
  have hrec' : ∀ n, α (n + 1) ≤ (1 + ε n) * α n - β n + (0 : ℕ → ℝ) n := fun n ↦ by
    simpa only [Pi.zero_apply, add_zero] using hrec n
  exact ⟨robbins_siegmund_exists_tendsto hα hε hβ (fun _ ↦ le_rfl) hrec' hε_sum summable_zero,
    robbins_siegmund_summable hα hε hβ (fun _ ↦ le_rfl) hrec' hε_sum summable_zero⟩

section OpialDefs

variable {X : Type*} [NormedAddCommGroup X]

/-- A sequence `x : ℕ → X` is Opial with respect to `C ⊆ X` if `lim_{n → ∞} ‖x n - c‖` exists
in `ℝ` for every `c ∈ C`. -/
def IsOpialSeq (C : Set X) (x : ℕ → X) : Prop :=
  ∀ c ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - c‖) atTop (𝓝 l)

theorem isOpialSeq_def (C : Set X) (x : ℕ → X) :
    IsOpialSeq C x = (∀ c ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - c‖) atTop (𝓝 l)) :=
  rfl

@[simp]
theorem isOpialSeq_iff {C : Set X} {x : ℕ → X} :
    IsOpialSeq C x ↔ ∀ c ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - c‖) atTop (𝓝 l) :=
  Iff.rfl

/-- Every Opial sequence with respect to a nonempty subset `C ⊆ X` is norm-bounded. -/
theorem IsOpialSeq.isBounded_range {C : Set X} {x : ℕ → X}
    (hC : C.Nonempty) (hx : IsOpialSeq C x) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨l, hl⟩ := hx c hc
  have hbdd : BddAbove (Set.range fun n ↦ ‖x n - c‖) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
    refine ⟨max (l + 1) (Finset.sup' (Finset.range (N + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖x k - c‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ N
    · exact le_max_of_le_right
        (Finset.le_sup' (fun k ↦ ‖x k - c‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    · have hdist : dist ‖x n - c‖ l < 1 := hN n (Nat.le_of_not_ge hn)
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_max_of_le_left (by linarith [hdist.2])
  obtain ⟨M, hM⟩ := hbdd
  refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖c‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hnM : ‖x n - c‖ ≤ M := hM ⟨n, rfl⟩
  calc ‖x n‖ = ‖(x n - c) + c‖ := by abel_nf
    _ ≤ ‖x n - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ M + ‖c‖ := by linarith

end OpialDefs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Uniqueness of weak cluster points in `C` for an Opial sequence with respect to `C`. -/
theorem IsOpialSeq.eq_of_tendsto_subseq_toWeakSpace {C : Set X} {x : ℕ → X}
    (hx : IsOpialSeq C x) {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ X (x (φ k))) atTop (𝓝 (toWeakSpace ℝ X z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ X (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ X z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hx z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hx z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : X) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) := hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) := hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- In a real Hilbert space `X`, an Opial sequence with respect to a nonempty set `C` converges
weakly to a point in `C` if and only if all of its weak cluster points lie in `C`. -/
theorem IsOpialSeq.exists_mem_and_tendsto_toWeakSpace_iff [CompleteSpace X]
    {C : Set X} {x : ℕ → X} (hC : C.Nonempty) (hx : IsOpialSeq C x) :
    (∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X z))) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : X,
        Tendsto (fun k ↦ toWeakSpace ℝ X (x (φ k))) atTop (𝓝 (toWeakSpace ℝ X z)) → z ∈ C := by
  constructor
  · rintro ⟨z₀, hz₀, hlim⟩ φ hφ z hsub
    have heq : toWeakSpace ℝ X z = toWeakSpace ℝ X z₀ :=
      tendsto_nhds_unique hsub (hlim.comp hφ.tendsto_atTop)
    exact ((toWeakSpace ℝ X).injective heq) ▸ hz₀
  · intro hcluster
    have hbdd : Bornology.IsBounded (Set.range x) := hx.isBounded_range hC
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    have hcomp : IsCompact (closure (toWeakSpace ℝ X '' Set.range x)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
    obtain ⟨x_star, φ₀, hφ₀, hlim₀⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
    have hx_star_mem : x_star ∈ C := hcluster φ₀ hφ₀ x_star hlim₀
    have hfull : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x_star)) := by
      refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
      obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
      obtain ⟨z, τ, hτ, hlim_z⟩ :=
        TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
          (u := fun k ↦ x (ν (σ k))) fun _ ↦ Set.mem_range_self _
      have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
      have hz_mem : z ∈ C := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
      have hz_eq : z = x_star :=
        hx.eq_of_tendsto_subseq_toWeakSpace hψ hφ₀ hz_mem hx_star_mem hlim_z hlim₀
      exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
    exact ⟨x_star, hx_star_mem, hfull⟩

end RobbinsSiegmundAndOpial

end Papers.arxiv_2507_07428
