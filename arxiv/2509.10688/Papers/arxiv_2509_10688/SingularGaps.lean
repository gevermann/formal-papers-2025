module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.AnalyticRellich
public import Papers.arxiv_2509_10688.BlockCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Singular-Value Gaps and Coupled Sylvester Lower Bounds

This module defines the singular-value gap functionals and proves the paired Sylvester and smallest
singular-value lower bounds together with the block-SVD differential equations for Section 3 of
Xiao Shan Chen and Hongguo Xu (`arXiv:2509.10688`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.10688».singGap`, `Papers.«arxiv-2509.10688».rhoBlock`,
  `Papers.«arxiv-2509.10688».sigmaBlockMin`, `Papers.«arxiv-2509.10688».rhoHatBlock`,
  `Papers.«arxiv-2509.10688».sigmaMinAt`, `Papers.«arxiv-2509.10688».rhoBlockMin`,
  `Papers.«arxiv-2509.10688».rhoHatBlockMin`, `Papers.«arxiv-2509.10688».sigmaGlobalMin`,
  `Papers.«arxiv-2509.10688».rhoGlobalMin`, `Papers.«arxiv-2509.10688».rhoHatGlobalMin`.
- `Papers.«arxiv-2509.10688».abs_singGap_sub_le_opNorm_add`,
  `Papers.«arxiv-2509.10688».continuous_singGap`,
  `Papers.«arxiv-2509.10688».continuous_sigmaBlockMin`,
  `Papers.«arxiv-2509.10688».continuous_rhoBlock`,
  `Papers.«arxiv-2509.10688».continuous_rhoHatBlock`,
  `Papers.«arxiv-2509.10688».continuous_sigmaMinAt`,
  `Papers.«arxiv-2509.10688».exists_mem_Icc_rhoBlock_eq_rhoBlockMin`,
  `Papers.«arxiv-2509.10688».exists_mem_Icc_rhoHatBlock_eq_rhoHatBlockMin`,
  `Papers.«arxiv-2509.10688».exists_mem_Icc_sigmaMinAt_eq_sigmaGlobalMin`.
- `Papers.«arxiv-2509.10688».sigma_min_sq_mul_frobNorm_sq_le`,
  `Papers.«arxiv-2509.10688».singGap_sq_mul_frobNorm_sq_add_le`,
  `Papers.«arxiv-2509.10688».matrixDeriv_svd_diag`,
  `Papers.«arxiv-2509.10688».svd_offdiag_coupled`,
  `Papers.«arxiv-2509.10688».svd_null_offdiag`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 3 (`\label{sec3}`):
  singular-value gap definitions, `\label{dsvd-1}`–`\label{c-3-9}`, and coupled block-SVD
  differential equations.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

/-! ### 1. Singular-Value Gap Definitions and Continuity / Attainment API -/

/-- Minimum absolute distance $\rho(M_1, M_2) = \min_{\sigma_1 \in \sigma(M_1),\, \sigma_2 \in
\sigma(M_2)} |\sigma_1 - \sigma_2|$ between the singular-value sets of two complex matrices. -/
def singGap {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (M₁ : Matrix m₁ n₁ ℂ) (M₂ : Matrix m₂ n₂ ℂ) : ℝ :=
  sInf { d : ℝ | ∃ s₁ ∈ singValSet M₁, ∃ s₂ ∈ singValSet M₂, d = |s₁ - s₂| }

/-- Definitional expansion of `singGap`. -/
theorem singGap_def {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (M₁ : Matrix m₁ n₁ ℂ) (M₂ : Matrix m₂ n₂ ℂ) :
    singGap M₁ M₂ =
      sInf { d : ℝ | ∃ s₁ ∈ singValSet M₁, ∃ s₂ ∈ singValSet M₂, d = |s₁ - s₂| } := rfl

private theorem singGap_set_bddBelow {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (M₁ : Matrix m₁ n₁ ℂ) (M₂ : Matrix m₂ n₂ ℂ) :
    BddBelow { d : ℝ | ∃ s₁ ∈ singValSet M₁, ∃ s₂ ∈ singValSet M₂, d = |s₁ - s₂| } :=
  ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ abs_nonneg _⟩

/-- `singGap M₁ M₂` is nonnegative. -/
theorem singGap_nonneg {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (M₁ : Matrix m₁ n₁ ℂ) (M₂ : Matrix m₂ n₂ ℂ) : 0 ≤ singGap M₁ M₂ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ abs_nonneg _

/-- `singGap` is symmetric in its two matrix arguments. -/
theorem singGap_comm {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (M₁ : Matrix m₁ n₁ ℂ) (M₂ : Matrix m₂ n₂ ℂ) : singGap M₁ M₂ = singGap M₂ M₁ := by
  rw [singGap_def, singGap_def]; congr 1; ext d
  exact ⟨fun ⟨s₁, hs₁, s₂, hs₂, hd⟩ ↦ ⟨s₂, hs₂, s₁, hs₁, hd.trans (abs_sub_comm s₁ s₂)⟩,
    fun ⟨s₂, hs₂, s₁, hs₁, hd⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, hd.trans (abs_sub_comm s₂ s₁)⟩⟩

/-- Pointwise upper bound `singGap M₁ M₂ ≤ |s₁ - s₂|` for `s₁ ∈ singValSet M₁` and
`s₂ ∈ singValSet M₂`. -/
theorem singGap_le_abs_sub {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    {M₁ : Matrix m₁ n₁ ℂ} {M₂ : Matrix m₂ n₂ ℂ}
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ singValSet M₁) (hs₂ : s₂ ∈ singValSet M₂) :
    singGap M₁ M₂ ≤ |s₁ - s₂| :=
  csInf_le (singGap_set_bddBelow M₁ M₂) ⟨s₁, hs₁, s₂, hs₂, rfl⟩

/-- When both column index types are nonempty, `singGap M₁ M₂` is attained on `singValSet`. -/
theorem exists_mem_singValSet_singGap_eq {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [DecidableEq n₁] [Nonempty n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    (M₁ : Matrix m₁ n₁ ℂ) (M₂ : Matrix m₂ n₂ ℂ) :
    ∃ s₁ ∈ singValSet M₁, ∃ s₂ ∈ singValSet M₂, singGap M₁ M₂ = |s₁ - s₂| := by
  let S := { d : ℝ | ∃ s₁ ∈ singValSet M₁, ∃ s₂ ∈ singValSet M₂, d = |s₁ - s₂| }
  have hfin : S.Finite := by
    refine (((singValSet_finite M₁).prod (singValSet_finite M₂)).image
      fun p : ℝ × ℝ ↦ |p.1 - p.2|).subset ?_
    rintro d ⟨s₁, hs₁, s₂, hs₂, rfl⟩; exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩
  obtain ⟨s₁, hs₁⟩ := singValSet_nonempty M₁
  obtain ⟨s₂, hs₂⟩ := singValSet_nonempty M₂
  rcases hfin.isClosed.csInf_mem ⟨|s₁ - s₂|, s₁, hs₁, s₂, hs₂, rfl⟩
    (singGap_set_bddBelow M₁ M₂) with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Greatest lower bound characterization of `singGap M₁ M₂` when `n₁` and `n₂` are nonempty. -/
theorem le_singGap_iff {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {M₁ : Matrix m₁ n₁ ℂ} {M₂ : Matrix m₂ n₂ ℂ} {c : ℝ} :
    c ≤ singGap M₁ M₂ ↔ ∀ s₁ ∈ singValSet M₁, ∀ s₂ ∈ singValSet M₂, c ≤ |s₁ - s₂| := by
  refine ⟨fun hc s₁ hs₁ s₂ hs₂ ↦ hc.trans (singGap_le_abs_sub hs₁ hs₂), fun h ↦ ?_⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ := exists_mem_singValSet_singGap_eq M₁ M₂
  exact heq ▸ h s₁ hs₁ s₂ hs₂

/-- Mirsky Lipschitz bound for `singGap` under `opNorm`. -/
theorem abs_singGap_sub_le_opNorm_add {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [DecidableEq n₁] [Nonempty n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    (M₁ M₁' : Matrix m₁ n₁ ℂ) (M₂ M₂' : Matrix m₂ n₂ ℂ) :
    |singGap M₁' M₂' - singGap M₁ M₂| ≤ opNorm (M₁' - M₁) + opNorm (M₂' - M₂) := by
  have hhalf : ∀ (A A' : Matrix m₁ n₁ ℂ) (B B' : Matrix m₂ n₂ ℂ),
      singGap A B - (opNorm (A' - A) + opNorm (B' - B)) ≤ singGap A' B' := by
    intro A A' B B'; rw [le_singGap_iff]
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    have h1 := abs_le.mp (abs_singDownVec_sub_le_opNorm A A' i₁)
    have h2 := abs_le.mp (abs_singDownVec_sub_le_opNorm B B' i₂)
    have hgap : singGap A B ≤ |singDownVec A i₁ - singDownVec B i₂| :=
      singGap_le_abs_sub ⟨i₁, rfl⟩ ⟨i₂, rfl⟩
    rcases abs_cases (singDownVec A i₁ - singDownVec B i₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (singDownVec A' i₁ - singDownVec B' i₂) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  rw [abs_le]; refine ⟨by linarith [hhalf M₁ M₁' M₂ M₂'], ?_⟩
  have hrev := hhalf M₁' M₁ M₂' M₂
  rw [opNorm_sub_comm M₁ M₁', opNorm_sub_comm M₂ M₂'] at hrev; linarith

private theorem continuous_sum_univ_real {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
  simp_rw [Finset.sum_insert his]; exact (hf i).add ih

private theorem continuousAt_of_abs_sub_le {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {x₀ : X} (hg : ContinuousAt g x₀) (hg0 : g x₀ = 0)
    (hle : ∀ x, |f x - f x₀| ≤ g x) : ContinuousAt f x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hmem : {x : X | dist (g x) 0 < ε} ∈ 𝓝 x₀ := hg0 ▸ Metric.tendsto_nhds.mp hg ε hε
  filter_upwards [hmem] with x hx
  rw [Real.dist_eq] at hx ⊢; rw [sub_zero] at hx
  exact (hle x).trans_lt ((le_abs_self (g x)).trans_lt hx)

private theorem continuous_frobNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun A : Matrix m n ℂ ↦ frobNorm A) := by
  have heq : (fun A : Matrix m n ℂ ↦ frobNorm A) =
      fun A ↦ Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by
    ext A; rw [← frobNorm_sq_eq_sum_norm_sq, Real.sqrt_sq (frobNorm_nonneg A)]
  rw [heq]
  refine Continuous.sqrt (continuous_sum_univ_real fun i ↦ continuous_sum_univ_real fun j ↦ ?_)
  exact (((continuous_apply j).comp (continuous_apply i)).norm).pow 2

/-- Continuity of `opNorm` on complex matrices. -/
theorem continuous_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Continuous (fun A : Matrix m n ℂ ↦ opNorm A) := by
  rw [continuous_iff_continuousAt]; intro A
  have hg : ContinuousAt (fun B : Matrix m n ℂ ↦ frobNorm (B - A)) A :=
    ((continuous_frobNorm (m := m) (n := n)).comp (continuous_id.sub continuous_const)).continuousAt
  refine continuousAt_of_abs_sub_le hg (by simp) fun B ↦ ?_
  have hsub : |opNorm B - opNorm A| ≤ opNorm (B - A) := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have h := opNorm_triangle B (A - B); rw [add_sub_cancel, opNorm_sub_comm A B] at h; linarith
    · have h := opNorm_triangle A (B - A); rw [add_sub_cancel] at h; linarith
  exact hsub.trans (opNorm_le_frobNorm (B - A))

private theorem continuous_singGap_comp {X m₁ n₁ m₂ n₂ : Type*} [TopologicalSpace X]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {f₁ : X → Matrix m₁ n₁ ℂ} {f₂ : X → Matrix m₂ n₂ ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x ↦ singGap (f₁ x) (f₂ x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  exact continuousAt_of_abs_sub_le
    (((continuous_opNorm.comp (hf₁.sub continuous_const)).add
      (continuous_opNorm.comp (hf₂.sub continuous_const))).continuousAt)
    (by simp) fun x ↦ abs_singGap_sub_le_opNorm_add (f₁ x₀) (f₁ x) (f₂ x₀) (f₂ x)

/-- Joint continuity of `singGap` in `(M₁, M₂)` when `n₁` and `n₂` are nonempty. -/
theorem continuous_singGap {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] :
    Continuous (fun p : Matrix m₁ n₁ ℂ × Matrix m₂ n₂ ℂ ↦ singGap p.1 p.2) :=
  continuous_singGap_comp continuous_fst continuous_snd

section BlockGapAPI

variable {k : ℕ} {r : Fin k → ℕ}

/-- Block singular-value separation $\rho_j(t) = \min_{i \neq j} \rho(\Sigma_j(t), \Sigma_i(t))$
at parameter `t`, defaulting to `0` when `k ≤ 1`. -/
def rhoBlock (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) (t : ℝ) : ℝ :=
  sInf { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = singGap (S j t) (S i t) }

/-- Definitional expansion of `rhoBlock`. -/
theorem rhoBlock_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) :
    rhoBlock S j t = sInf { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = singGap (S j t) (S i t) } := rfl

/-- Smallest singular value $\sigma_{j,\min}(t) = \min \sigma(\Sigma_j(t))$ of the `j`-th block. -/
def sigmaBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) : ℝ := sInf (singValSet (S j t))

/-- Definitional expansion of `sigmaBlockMin`. -/
theorem sigmaBlockMin_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) : sigmaBlockMin S j t = sInf (singValSet (S j t)) := rfl

/-- Rectangular left-subspace gap $\widehat{\rho}_j(t) = \min\{\rho_j(t), \sigma_{j,\min}(t)\}$. -/
def rhoHatBlock (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) (t : ℝ) : ℝ :=
  min (rhoBlock S j t) (sigmaBlockMin S j t)

/-- Definitional expansion of `rhoHatBlock`. -/
theorem rhoHatBlock_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) : rhoHatBlock S j t = min (rhoBlock S j t) (sigmaBlockMin S j t) := rfl

/-- Minimum singular value $\sigma_{\min}(t) = \min_j \sigma_{j,\min}(t)$ across all `k` blocks. -/
def sigmaMinAt (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (t : ℝ) : ℝ :=
  sInf (Set.range fun j ↦ sigmaBlockMin S j t)

/-- Definitional expansion of `sigmaMinAt`. -/
theorem sigmaMinAt_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (t : ℝ) :
    sigmaMinAt S t = sInf (Set.range fun j ↦ sigmaBlockMin S j t) := rfl

/-- Interval minimum $\rho_{j,\min} = \min_{0 \le t \le 1} \rho_j(t)$. -/
def rhoBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) : ℝ :=
  sInf (rhoBlock S j '' Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `rhoBlockMin`. -/
theorem rhoBlockMin_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    rhoBlockMin S j = sInf (rhoBlock S j '' Set.Icc (0 : ℝ) 1) := rfl

/-- Interval minimum $\widehat{\rho}_{j,\min} = \min_{0 \le t \le 1} \widehat{\rho}_j(t)$. -/
def rhoHatBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) : ℝ :=
  sInf (rhoHatBlock S j '' Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `rhoHatBlockMin`. -/
theorem rhoHatBlockMin_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    rhoHatBlockMin S j = sInf (rhoHatBlock S j '' Set.Icc (0 : ℝ) 1) := rfl

/-- Interval minimum $\sigma_{\min} = \min_{0 \le t \le 1} \sigma_{\min}(t)$. -/
def sigmaGlobalMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) : ℝ :=
  sInf (sigmaMinAt S '' Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `sigmaGlobalMin`. -/
theorem sigmaGlobalMin_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    sigmaGlobalMin S = sInf (sigmaMinAt S '' Set.Icc (0 : ℝ) 1) := rfl

/-- Global right-factor gap $\rho_{\min} = \min_j \rho_{j,\min}$. -/
def rhoGlobalMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) : ℝ :=
  sInf (Set.range (rhoBlockMin S))

/-- Definitional expansion of `rhoGlobalMin`. -/
theorem rhoGlobalMin_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    rhoGlobalMin S = sInf (Set.range (rhoBlockMin S)) := rfl

/-- Global left-factor gap $\widehat{\rho}_{\min} = \min\{\sigma_{\min}, \min_j
\widehat{\rho}_{j,\min}\}$. -/
def rhoHatGlobalMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) : ℝ :=
  min (sigmaGlobalMin S) (sInf (Set.range (rhoHatBlockMin S)))

/-- Definitional expansion of `rhoHatGlobalMin`. -/
theorem rhoHatGlobalMin_def (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    rhoHatGlobalMin S = min (sigmaGlobalMin S) (sInf (Set.range (rhoHatBlockMin S))) := rfl

/-- `rhoBlock S j t` is nonnegative. -/
theorem rhoBlock_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) : 0 ≤ rhoBlock S j t :=
  Real.sInf_nonneg fun _ ⟨_, _, hd⟩ ↦ hd ▸ singGap_nonneg _ _

/-- `sigmaBlockMin S j t` is nonnegative. -/
theorem sigmaBlockMin_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) : 0 ≤ sigmaBlockMin S j t :=
  Real.sInf_nonneg fun _ hσ ↦ nonneg_of_mem_singValSet hσ

/-- `rhoHatBlock S j t` is nonnegative. -/
theorem rhoHatBlock_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    (t : ℝ) : 0 ≤ rhoHatBlock S j t :=
  le_min (rhoBlock_nonneg S j t) (sigmaBlockMin_nonneg S j t)

/-- `sigmaMinAt S t` is nonnegative. -/
theorem sigmaMinAt_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (t : ℝ) :
    0 ≤ sigmaMinAt S t :=
  Real.sInf_nonneg fun _ ⟨j, hj⟩ ↦ hj ▸ sigmaBlockMin_nonneg S j t

/-- `rhoBlockMin S j` is nonnegative. -/
theorem rhoBlockMin_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    0 ≤ rhoBlockMin S j :=
  Real.sInf_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ rhoBlock_nonneg S j t

/-- `rhoHatBlockMin S j` is nonnegative. -/
theorem rhoHatBlockMin_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    0 ≤ rhoHatBlockMin S j :=
  Real.sInf_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ rhoHatBlock_nonneg S j t

/-- `sigmaGlobalMin S` is nonnegative. -/
theorem sigmaGlobalMin_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    0 ≤ sigmaGlobalMin S :=
  Real.sInf_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ sigmaMinAt_nonneg S t

/-- `rhoGlobalMin S` is nonnegative. -/
theorem rhoGlobalMin_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    0 ≤ rhoGlobalMin S :=
  Real.sInf_nonneg fun _ ⟨j, hj⟩ ↦ hj ▸ rhoBlockMin_nonneg S j

/-- `rhoHatGlobalMin S` is nonnegative. -/
theorem rhoHatGlobalMin_nonneg (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    0 ≤ rhoHatGlobalMin S :=
  le_min (sigmaGlobalMin_nonneg S)
    (Real.sInf_nonneg fun _ ⟨j, hj⟩ ↦ hj ▸ rhoHatBlockMin_nonneg S j)

/-- For `i ≠ j`, `rhoBlock S j t ≤ singGap (S j t) (S i t)`. -/
theorem rhoBlock_le_singGap (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    {i j : Fin k} (hij : i ≠ j) (t : ℝ) : rhoBlock S j t ≤ singGap (S j t) (S i t) :=
  csInf_le ⟨0, fun _ ⟨_, _, hd⟩ ↦ hd ▸ singGap_nonneg _ _⟩ ⟨i, hij, rfl⟩

/-- When `k ≤ 1` (so no off-diagonal block `i ≠ j` exists), `rhoBlock S j t = 0`. -/
theorem rhoBlock_eq_zero_of_subsingleton [Subsingleton (Fin k)]
    (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) (t : ℝ) :
    rhoBlock S j t = 0 := by
  rw [rhoBlock_def]
  have hemp : { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = singGap (S j t) (S i t) } = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i ⟨hij, _⟩; exact hij (Subsingleton.elim i j)
  rw [hemp, Real.sInf_empty]

/-- For every `j : Fin k`, `sigmaMinAt S t ≤ sigmaBlockMin S j t`. -/
theorem sigmaMinAt_le_sigmaBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) (t : ℝ) : sigmaMinAt S t ≤ sigmaBlockMin S j t :=
  csInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ sigmaBlockMin_nonneg S i t⟩ ⟨j, rfl⟩

/-- Pointwise bound `rhoBlockMin S j ≤ rhoBlock S j t` for `t ∈ [0, 1]`. -/
theorem rhoBlockMin_le_rhoBlock (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : rhoBlockMin S j ≤ rhoBlock S j t :=
  csInf_le ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ rhoBlock_nonneg S j s⟩ ⟨t, ht, rfl⟩

/-- Pointwise bound `rhoHatBlockMin S j ≤ rhoHatBlock S j t` for `t ∈ [0, 1]`. -/
theorem rhoHatBlockMin_le_rhoHatBlock (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : rhoHatBlockMin S j ≤ rhoHatBlock S j t :=
  csInf_le ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ rhoHatBlock_nonneg S j s⟩ ⟨t, ht, rfl⟩

/-- Pointwise bound `sigmaGlobalMin S ≤ sigmaMinAt S t` for `t ∈ [0, 1]`. -/
theorem sigmaGlobalMin_le_sigmaMinAt (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : sigmaGlobalMin S ≤ sigmaMinAt S t :=
  csInf_le ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ sigmaMinAt_nonneg S s⟩ ⟨t, ht, rfl⟩

/-- Pointwise bound `sigmaGlobalMin S ≤ sigmaBlockMin S j t` for `t ∈ [0, 1]`. -/
theorem sigmaGlobalMin_le_sigmaBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : sigmaGlobalMin S ≤ sigmaBlockMin S j t :=
  (sigmaGlobalMin_le_sigmaMinAt S ht).trans (sigmaMinAt_le_sigmaBlockMin S j t)

/-- Monotonicity `rhoHatBlockMin S j ≤ rhoBlockMin S j`. -/
theorem rhoHatBlockMin_le_rhoBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) : rhoHatBlockMin S j ≤ rhoBlockMin S j := by
  refine le_csInf ⟨rhoBlock S j 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact (rhoHatBlockMin_le_rhoHatBlock S j ht).trans (min_le_left _ _)

/-- Block bound `rhoGlobalMin S ≤ rhoBlockMin S j`. -/
theorem rhoGlobalMin_le_rhoBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) : rhoGlobalMin S ≤ rhoBlockMin S j :=
  csInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ rhoBlockMin_nonneg S i⟩ ⟨j, rfl⟩

/-- Block bound `rhoHatGlobalMin S ≤ rhoHatBlockMin S j`. -/
theorem rhoHatGlobalMin_le_rhoHatBlockMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (j : Fin k) : rhoHatGlobalMin S ≤ rhoHatBlockMin S j :=
  (min_le_right _ _).trans
    (csInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ rhoHatBlockMin_nonneg S i⟩ ⟨j, rfl⟩)

/-- Null-block bound `rhoHatGlobalMin S ≤ sigmaGlobalMin S`. -/
theorem rhoHatGlobalMin_le_sigmaGlobalMin (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    rhoHatGlobalMin S ≤ sigmaGlobalMin S := min_le_left _ _

end BlockGapAPI

/-- When `0 < d`, `sInf (singValSet M)` equals the smallest ordered singular value. -/
theorem sInf_singValSet_eq_singDownVec_last {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    sInf (singValSet M) =
      singDownVec M ⟨Fintype.card (Fin d) - 1, by rw [Fintype.card_fin]; omega⟩ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, by rw [Fintype.card_fin]; omega⟩
  refine le_antisymm (csInf_le ⟨0, fun _ hσ ↦ nonneg_of_mem_singValSet hσ⟩ ⟨idx, rfl⟩) ?_
  refine le_csInf (singValSet_nonempty M) ?_; rintro _ ⟨i, rfl⟩
  exact singDownVec_antitone M (Fin.le_def.mpr (by dsimp only [idx]; omega))

/-- Mirsky Lipschitz bound for `sInf (singValSet M)` when `0 < d`. -/
theorem abs_sInf_singValSet_sub_le_opNorm {d : ℕ} (hd : 0 < d)
    (M M' : Matrix (Fin d) (Fin d) ℂ) :
    |sInf (singValSet M') - sInf (singValSet M)| ≤ opNorm (M' - M) := by
  rw [sInf_singValSet_eq_singDownVec_last hd M', sInf_singValSet_eq_singDownVec_last hd M]
  exact abs_singDownVec_sub_le_opNorm M M' _

private theorem continuous_finset_inf'_real {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq :
        (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' hne (fun i ↦ f i x)) :=
      funext fun _ ↦ Finset.inf'_cons hne _
    rw [heq]; exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem exists_mem_Icc_eq_sInf_image {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ t, 0 ≤ f t) : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, f t₀ = sInf (f '' Set.Icc (0 : ℝ) 1) := by
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hf.continuousOn
  refine ⟨t₀, ht₀, le_antisymm ?_
    (csInf_le ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hnn s⟩ ⟨t₀, ht₀, rfl⟩)⟩
  refine le_csInf ⟨f t₀, t₀, ht₀, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩; exact hmin ht

/-- Continuity of `sigmaBlockMin S j` when `0 < r j` and `S j` is continuous. -/
theorem continuous_sigmaBlockMin {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ} {j : Fin k}
    (hrj : 0 < r j) (hS : Continuous (S j)) : Continuous (sigmaBlockMin S j) := by
  rw [continuous_iff_continuousAt]; intro t₀
  exact continuousAt_of_abs_sub_le
    ((continuous_opNorm.comp (hS.sub continuous_const)).continuousAt)
    (by simp) fun t ↦ abs_sInf_singValSet_sub_le_opNorm hrj (S j t₀) (S j t)

/-- Continuity of `rhoBlock S j` when `∀ i, 0 < r i` and each `S i` is continuous. -/
theorem continuous_rhoBlock {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i) (hS : ∀ i : Fin k, Continuous (S i)) (j : Fin k) :
    Continuous (rhoBlock S j) := by
  let U : Finset (Fin k) := Finset.univ.erase j
  rcases U.eq_empty_or_nonempty with hemp | hne
  · have : Subsingleton (Fin k) := ⟨fun a b ↦ by
      by_contra hab; by_cases haj : a = j
      · subst haj
        exact Finset.notMem_empty b (hemp ▸ Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)
      · exact Finset.notMem_empty a (hemp ▸ Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩)⟩
    rw [show rhoBlock S j = fun _ ↦ 0 from funext fun t ↦ rhoBlock_eq_zero_of_subsingleton S j t]
    exact continuous_const
  · have heq : rhoBlock S j = fun t ↦ U.inf' hne (fun i ↦ singGap (S j t) (S i t)) := by
      ext t; apply le_antisymm
      · exact Finset.le_inf' hne _ fun i hi ↦ rhoBlock_le_singGap S (Finset.mem_erase.mp hi).1 t
      · obtain ⟨i₀, hi₀⟩ := hne
        refine le_csInf ⟨singGap (S j t) (S i₀ t), i₀, (Finset.mem_erase.mp hi₀).1, rfl⟩ ?_
        rintro _ ⟨i, hij, rfl⟩
        exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    rw [heq]; refine continuous_finset_inf'_real hne fun i _ ↦ ?_
    have : Nonempty (Fin (r j)) := ⟨⟨0, hr j⟩⟩
    have : Nonempty (Fin (r i)) := ⟨⟨0, hr i⟩⟩
    exact continuous_singGap_comp (hS j) (hS i)

/-- Continuity of `rhoHatBlock S j` when `∀ i, 0 < r i` and each `S i` is continuous. -/
theorem continuous_rhoHatBlock {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i) (hS : ∀ i : Fin k, Continuous (S i)) (j : Fin k) :
    Continuous (rhoHatBlock S j) :=
  (continuous_rhoBlock hr hS j).min (continuous_sigmaBlockMin (hr j) (hS j))

/-- Continuity of `sigmaMinAt S` when `∀ i, 0 < r i` and each `S i` is continuous. -/
theorem continuous_sigmaMinAt {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i) (hS : ∀ i : Fin k, Continuous (S i)) :
    Continuous (sigmaMinAt S) := by
  rcases (Finset.univ : Finset (Fin k)).eq_empty_or_nonempty with hemp | hne
  · have heq : sigmaMinAt S = fun _ ↦ 0 := by
      ext t; rw [sigmaMinAt_def]
      have hset : (Set.range fun j : Fin k ↦ sigmaBlockMin S j t) = ∅ := by
        ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro j; exact False.elim (Finset.notMem_empty j (hemp ▸ Finset.mem_univ j))
      rw [hset, Real.sInf_empty]
    rw [heq]; exact continuous_const
  · have heq : sigmaMinAt S =
        fun t ↦ (Finset.univ : Finset (Fin k)).inf' hne (fun j ↦ sigmaBlockMin S j t) := by
      ext t; apply le_antisymm
      · exact Finset.le_inf' hne _ fun j _ ↦ sigmaMinAt_le_sigmaBlockMin S j t
      · obtain ⟨j₀, _⟩ := hne
        refine le_csInf ⟨sigmaBlockMin S j₀ t, j₀, rfl⟩ ?_; rintro _ ⟨j, rfl⟩
        exact Finset.inf'_le _ (Finset.mem_univ j)
    rw [heq]; exact continuous_finset_inf'_real hne fun j _ ↦ continuous_sigmaBlockMin (hr j) (hS j)

/-- Attainment of `rhoBlockMin S j` on `[0, 1]` when `∀ i, 0 < r i` and `S` is continuous. -/
theorem exists_mem_Icc_rhoBlock_eq_rhoBlockMin {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i) (hS : ∀ i : Fin k, Continuous (S i)) (j : Fin k) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, rhoBlock S j t₀ = rhoBlockMin S j :=
  exists_mem_Icc_eq_sInf_image (continuous_rhoBlock hr hS j) (rhoBlock_nonneg S j)

/-- Attainment of `rhoHatBlockMin S j` on `[0, 1]` when `∀ i, 0 < r i` and `S` is continuous. -/
theorem exists_mem_Icc_rhoHatBlock_eq_rhoHatBlockMin {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i) (hS : ∀ i : Fin k, Continuous (S i)) (j : Fin k) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, rhoHatBlock S j t₀ = rhoHatBlockMin S j :=
  exists_mem_Icc_eq_sInf_image (continuous_rhoHatBlock hr hS j) (rhoHatBlock_nonneg S j)

/-- Attainment of `sigmaGlobalMin S` on `[0, 1]` when `∀ i, 0 < r i` and `S` is continuous. -/
theorem exists_mem_Icc_sigmaMinAt_eq_sigmaGlobalMin {k : ℕ} {r : Fin k → ℕ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i) (hS : ∀ i : Fin k, Continuous (S i)) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, sigmaMinAt S t₀ = sigmaGlobalMin S :=
  exists_mem_Icc_eq_sInf_image (continuous_sigmaMinAt hr hS) (sigmaMinAt_nonneg S)

/-! ### 2. Coupled Sylvester Singular-Value Bounds and Block-SVD Differential Equations -/

/-- Smallest singular-value lower bound
`sInf (singValSet M) ^ 2 * frobNorm Y ^ 2 ≤ frobNorm (Y * M) ^ 2` for any `p × d` matrix `Y`
and `d × d` matrix `M` (`0 < d`). -/
theorem sigma_min_sq_mul_frobNorm_sq_le {p : Type*} [Fintype p] {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix p (Fin d) ℂ) :
    sInf (singValSet M) ^ 2 * frobNorm Y ^ 2 ≤ frobNorm (Y * M) ^ 2 := by
  obtain ⟨⟨G, hG⟩, ⟨F, hF⟩, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  set s : Fin d → ℝ := fun q ↦ (Matrix.toEuclideanLin M).singularValues q.1
  have hM' : M = G * Matrix.diagonal (fun q : Fin d ↦ (s q : ℂ)) * F := hM
  have hs_ge : ∀ q : Fin d, sInf (singValSet M) ^ 2 ≤ s q ^ 2 := fun q ↦ by
    rw [sInf_singValSet_eq_singDownVec_last hd M]
    have hq_le : q.1 ≤ Fintype.card (Fin d) - 1 := by rw [Fintype.card_fin]; omega
    exact pow_le_pow_left₀ (singDownVec_nonneg M _)
      ((Matrix.toEuclideanLin M).singularValues_antitone hq_le) 2
  have hYM : frobNorm (Y * M) ^ 2 =
      frobNorm ((Y * G) * Matrix.diagonal (fun q : Fin d ↦ (s q : ℂ))) ^ 2 := by
    rw [hM', ← Matrix.mul_assoc Y, ← Matrix.mul_assoc Y G, frobNorm_mul_mem_unitaryGroup hF]
  rw [hYM, ← frobNorm_mul_mem_unitaryGroup hG Y, frobNorm_sq_eq_sum_norm_sq,
    frobNorm_sq_eq_sum_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [hs_ge q, sq_nonneg ‖(Y * G) i q‖]

private theorem scalar_coupled_sylvester_bound {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (w v : ℂ) :
    (s₁ - s₂) ^ 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2) ≤
      ‖w * (s₂ : ℂ) - (s₁ : ℂ) * v‖ ^ 2 + ‖(s₁ : ℂ) * w - v * (s₂ : ℂ)‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm w, hnorm v, hnorm (w * (s₂ : ℂ) - (s₁ : ℂ) * v),
    hnorm ((s₁ : ℂ) * w - v * (s₂ : ℂ))]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  have hid :
      (w.re * s₂ - s₁ * v.re) ^ 2 + (w.im * s₂ - s₁ * v.im) ^ 2 +
        ((s₁ * w.re - v.re * s₂) ^ 2 + (s₁ * w.im - v.im * s₂) ^ 2) =
      (s₁ - s₂) ^ 2 * (w.re ^ 2 + w.im ^ 2 + (v.re ^ 2 + v.im ^ 2)) +
        2 * s₁ * s₂ * ((w.re - v.re) ^ 2 + (w.im - v.im) ^ 2) := by ring
  rw [hid]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs₁) hs₂)
    (add_nonneg (sq_nonneg (w.re - v.re)) (sq_nonneg (w.im - v.im)))]

/-- Coupled Sylvester singular-value gap lower bound for square matrices `M₁` (`0 < d₁`) and
`M₂` (`0 < d₂`):
`singGap M₁ M₂ ^ 2 * (frobNorm W₁₂ ^ 2 + frobNorm V₁₂ ^ 2) ≤
  frobNorm (W₁₂ * M₂ - M₁ * V₁₂) ^ 2 + frobNorm (M₁ᴴ * W₁₂ - V₁₂ * M₂ᴴ) ^ 2`. -/
theorem singGap_sq_mul_frobNorm_sq_add_le {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (M₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (W₁₂ V₁₂ : Matrix (Fin d₁) (Fin d₂) ℂ) :
    singGap M₁ M₂ ^ 2 * (frobNorm W₁₂ ^ 2 + frobNorm V₁₂ ^ 2) ≤
      frobNorm (W₁₂ * M₂ - M₁ * V₁₂) ^ 2 + frobNorm (M₁ᴴ * W₁₂ - V₁₂ * M₂ᴴ) ^ 2 := by
  have : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  have : Nonempty (Fin d₂) := ⟨⟨0, hd₂⟩⟩
  obtain ⟨a₀, _, b₀, _, hgap_eq⟩ := exists_mem_singValSet_singGap_eq M₁ M₂
  have hgap_nn : 0 ≤ singGap M₁ M₂ := hgap_eq ▸ abs_nonneg (a₀ - b₀)
  obtain ⟨⟨G₁, hG₁⟩, ⟨F₁, hF₁⟩, hM₁⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M₁
  obtain ⟨⟨G₂, hG₂⟩, ⟨F₂, hF₂⟩, hM₂⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M₂
  set s₁ : Fin d₁ → ℝ := fun p ↦ (Matrix.toEuclideanLin M₁).singularValues p.1
  set s₂ : Fin d₂ → ℝ := fun q ↦ (Matrix.toEuclideanLin M₂).singularValues q.1
  let D₁ : Matrix (Fin d₁) (Fin d₁) ℂ := Matrix.diagonal fun p ↦ (s₁ p : ℂ)
  let D₂ : Matrix (Fin d₂) (Fin d₂) ℂ := Matrix.diagonal fun q ↦ (s₂ q : ℂ)
  have hM₁' : M₁ = G₁ * D₁ * F₁ := hM₁
  have hM₂' : M₂ = G₂ * D₂ * F₂ := hM₂
  have hD₁_herm : D₁ᴴ = D₁ := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext p; simp [RCLike.star_def]
  have hD₂_herm : D₂ᴴ = D₂ := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext q; simp [RCLike.star_def]
  have hG₁s : G₁ᴴ ∈ Matrix.unitaryGroup (Fin d₁) ℂ := Unitary.star_mem hG₁
  have hF₂s : F₂ᴴ ∈ Matrix.unitaryGroup (Fin d₂) ℂ := Unitary.star_mem hF₂
  let Wh : Matrix (Fin d₁) (Fin d₂) ℂ := G₁ᴴ * W₁₂ * G₂
  let Vh : Matrix (Fin d₁) (Fin d₂) ℂ := F₁ * V₁₂ * F₂ᴴ
  have hWh_norm : frobNorm Wh = frobNorm W₁₂ := by
    dsimp only [Wh]; rw [frobNorm_mul_mem_unitaryGroup hG₂, frobNorm_mem_unitaryGroup_mul hG₁s]
  have hVh_norm : frobNorm Vh = frobNorm V₁₂ := by
    dsimp only [Vh]; rw [frobNorm_mul_mem_unitaryGroup hF₂s, frobNorm_mem_unitaryGroup_mul hF₁]
  have heq1 : G₁ᴴ * (W₁₂ * M₂ - M₁ * V₁₂) * F₂ᴴ = Wh * D₂ - D₁ * Vh := by
    rw [hM₁', hM₂', Matrix.mul_sub, Matrix.sub_mul]; congr 1
    · simp only [Wh, Matrix.mul_assoc]
      rw [show F₂ * F₂ᴴ = 1 from by simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hF₂, Matrix.mul_one]
    · calc G₁ᴴ * (G₁ * D₁ * F₁ * V₁₂) * F₂ᴴ
          = (G₁ᴴ * G₁) * D₁ * (F₁ * V₁₂ * F₂ᴴ) := by simp only [Matrix.mul_assoc]
        _ = D₁ * Vh := by
            rw [show G₁ᴴ * G₁ = 1 from by simpa only [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp hG₁, Matrix.one_mul]
  have heq2 : F₁ * (M₁ᴴ * W₁₂ - V₁₂ * M₂ᴴ) * G₂ = D₁ * Wh - Vh * D₂ := by
    have hM₁h : M₁ᴴ = F₁ᴴ * D₁ * G₁ᴴ := by
      rw [hM₁', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD₁_herm, Matrix.mul_assoc]
    have hM₂h : M₂ᴴ = F₂ᴴ * D₂ * G₂ᴴ := by
      rw [hM₂', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD₂_herm, Matrix.mul_assoc]
    rw [hM₁h, hM₂h, Matrix.mul_sub, Matrix.sub_mul]; congr 1
    · calc F₁ * (F₁ᴴ * D₁ * G₁ᴴ * W₁₂) * G₂
          = (F₁ * F₁ᴴ) * D₁ * (G₁ᴴ * W₁₂ * G₂) := by simp only [Matrix.mul_assoc]
        _ = D₁ * Wh := by
            rw [show F₁ * F₁ᴴ = 1 from by simpa only [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff.mp hF₁, Matrix.one_mul]
    · calc F₁ * (V₁₂ * (F₂ᴴ * D₂ * G₂ᴴ)) * G₂
          = (F₁ * V₁₂ * F₂ᴴ) * D₂ * (G₂ᴴ * G₂) := by simp only [Matrix.mul_assoc]
        _ = Vh * D₂ := by
            rw [show G₂ᴴ * G₂ = 1 from by simpa only [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp hG₂, Matrix.mul_one]
  rw [← hWh_norm, ← hVh_norm,
    ← frobNorm_mem_unitaryGroup_mul hG₁s (W₁₂ * M₂ - M₁ * V₁₂),
    ← frobNorm_mul_mem_unitaryGroup hF₂s (G₁ᴴ * (W₁₂ * M₂ - M₁ * V₁₂)), heq1,
    ← frobNorm_mem_unitaryGroup_mul hF₁ (M₁ᴴ * W₁₂ - V₁₂ * M₂ᴴ),
    ← frobNorm_mul_mem_unitaryGroup hG₂ (F₁ * (M₁ᴴ * W₁₂ - V₁₂ * M₂ᴴ)), heq2, mul_add]
  simp only [frobNorm_sq_eq_sum_norm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
  rw [← mul_add]
  have hs₁_mem : s₁ p ∈ singValSet M₁ := ⟨finCongr (Fintype.card_fin d₁).symm p, rfl⟩
  have hs₂_mem : s₂ q ∈ singValSet M₂ := ⟨finCongr (Fintype.card_fin d₂).symm q, rfl⟩
  have hgap_sq : singGap M₁ M₂ ^ 2 ≤ (s₁ p - s₂ q) ^ 2 := by
    have hsq := pow_le_pow_left₀ hgap_nn (le_singGap_iff.mp le_rfl _ hs₁_mem _ hs₂_mem) 2
    rwa [sq_abs] at hsq
  have hsc := scalar_coupled_sylvester_bound
    (LinearMap.singularValues_nonneg M₁.toEuclideanLin p.1)
    (LinearMap.singularValues_nonneg M₂.toEuclideanLin q.1)
    (Wh p q) (Vh p q)
  have hent1 : (Wh * D₂ - D₁ * Vh) p q = Wh p q * (s₂ q : ℂ) - (s₁ p : ℂ) * Vh p q := by
    change (Wh * Matrix.diagonal (fun q ↦ (s₂ q : ℂ))) p q -
      (Matrix.diagonal (fun p ↦ (s₁ p : ℂ)) * Vh) p q = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hent2 : (D₁ * Wh - Vh * D₂) p q = (s₁ p : ℂ) * Wh p q - Vh p q * (s₂ q : ℂ) := by
    change (Matrix.diagonal (fun p ↦ (s₁ p : ℂ)) * Wh) p q -
      (Vh * Matrix.diagonal (fun q ↦ (s₂ q : ℂ))) p q = _
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hent1, hent2]
  exact (mul_le_mul_of_nonneg_right hgap_sq
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hsc

private theorem matrixDeriv_affine {m n : Type*} (B ΔB : Matrix m n ℂ) (t : ℝ) :
    matrixDeriv (fun s : ℝ ↦ B + (s : ℂ) • ΔB) t = ΔB := by
  ext i j; simp only [matrixDeriv_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : HasDerivAt (fun s : ℝ ↦ B i j + (s : ℂ) * ΔB i j) (0 + 1 * ΔB i j) t :=
    (hasDerivAt_const t (B i j)).add ((hasDerivAt_id t).ofReal_comp.mul_const (ΔB i j))
  rw [hd.deriv]; ring

private theorem matrixDeriv_tallBlockDiagPad {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    (S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (t : ℝ) :
    matrixDeriv (fun s ↦ tallBlockDiagPad hle (fun j ↦ S j s)) t =
      tallBlockDiagPad hle (fun j ↦ matrixDeriv (S j) t) := by
  ext a b; simp only [matrixDeriv_apply, tallBlockDiagPad_def, tallDiagPad_apply]
  split_ifs with ha
  · simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rcases hp : blockEquiv r ⟨a.1, ha⟩ with ⟨j₁, r₁⟩
    rcases hq : blockEquiv r b with ⟨j₂, r₂⟩
    obtain rfl | hne := eq_or_ne j₁ j₂
    · have hid : (fun s ↦ Matrix.blockDiagonal' (fun j ↦ S j s) ⟨j₁, r₁⟩ ⟨j₁, r₂⟩) =
          fun s ↦ S j₁ s r₁ r₂ := funext fun s ↦ Matrix.blockDiagonal'_apply_eq _ _ _ _
      rw [hid, Matrix.blockDiagonal'_apply_eq, matrixDeriv_apply]
    · have hz : (fun s ↦ Matrix.blockDiagonal' (fun j ↦ S j s) ⟨j₁, r₁⟩ ⟨j₂, r₂⟩) =
          fun _ ↦ 0 := funext fun s ↦ Matrix.blockDiagonal'_apply_ne _ _ _ hne
      rw [hz, Matrix.blockDiagonal'_apply_ne _ _ _ hne, deriv_const']
  · simp

private theorem differentiableAt_tallBlockDiagPad {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hS : ∀ j, IsEntrywiseAnalytic (S j)) (t : ℝ) (a : Fin m) (b : Fin (∑ j : Fin k, r j)) :
    DifferentiableAt ℝ (fun s ↦ tallBlockDiagPad hle (fun j ↦ S j s) a b) t := by
  simp only [tallBlockDiagPad_def, tallDiagPad_apply]
  split_ifs with ha
  · simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rcases hp : blockEquiv r ⟨a.1, ha⟩ with ⟨j₁, r₁⟩
    rcases hq : blockEquiv r b with ⟨j₂, r₂⟩
    obtain rfl | hne := eq_or_ne j₁ j₂
    · have hid : (fun s ↦ Matrix.blockDiagonal' (fun j ↦ S j s) ⟨j₁, r₁⟩ ⟨j₁, r₂⟩) =
          fun s ↦ S j₁ s r₁ r₂ := funext fun s ↦ Matrix.blockDiagonal'_apply_eq _ _ _ _
      rw [hid]; exact (hS j₁).differentiableAt r₁ r₂ t
    · have hz : (fun s ↦ Matrix.blockDiagonal' (fun j ↦ S j s) ⟨j₁, r₁⟩ ⟨j₂, r₂⟩) =
          fun _ ↦ 0 := funext fun s ↦ Matrix.blockDiagonal'_apply_ne _ _ _ hne
      rw [hz]; exact differentiableAt_const 0
  · exact differentiableAt_const 0

/-- Off-diagonal block skew-Hermiticity of `colSlice` derivatives along a unitary path. -/
theorem colSlice_deriv_skew {k : ℕ} {r : Fin k → ℕ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    (hV_ana : IsEntrywiseAnalytic V)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (i j : Fin k) (t : ℝ) :
    (colSlice (matrixDeriv V t) i)ᴴ * colSlice (V t) j =
      -(colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t := by
  have hconst : (fun s ↦ (colSlice (V s) i)ᴴ * colSlice (V s) j) =
      fun _ ↦ if h : i = j then cast (by subst h; rfl) (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)
        else 0 :=
    funext fun s ↦ colSlice_conjTranspose_mul_colSlice_of_mem_unitaryGroup (hV_unit s) i j
  have hd := congrArg (fun F ↦ matrixDeriv F t) hconst
  have hdm := matrixDeriv_mul (X := fun s ↦ (colSlice (V s) i)ᴴ) (Y := fun s ↦ colSlice (V s) j)
    (fun a _ ↦ (hV_ana.differentiableAt _ _ t).star)
    (fun a _ ↦ hV_ana.differentiableAt a _ t)
  rw [hdm, matrixDeriv_conjTranspose, matrixDeriv_colSlice, matrixDeriv_colSlice,
    matrixDeriv_const] at hd
  rw [Matrix.neg_mul]; exact eq_neg_of_add_eq_zero_left hd

/-- Off-diagonal block skew-Hermiticity of `tallSlice` derivatives along a unitary path. -/
theorem tallSlice_deriv_skew {m k : ℕ} {r : Fin k → ℕ} (hle : ∑ j : Fin k, r j ≤ m)
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (i j : Fin k) (t : ℝ) :
    (matrixDeriv (fun s ↦ tallSlice hle (W s) i) t)ᴴ * tallSlice hle (W t) j =
      -(tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t := by
  have hconst : (fun s ↦ (tallSlice hle (W s) i)ᴴ * tallSlice hle (W s) j) =
      fun _ ↦ if h : i = j then cast (by subst h; rfl) (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ)
        else 0 :=
    funext fun s ↦ tallSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup hle (hW_unit s) i j
  have hd := congrArg (fun F ↦ matrixDeriv F t) hconst
  have hdm := matrixDeriv_mul (X := fun s ↦ (tallSlice hle (W s) i)ᴴ)
    (Y := fun s ↦ tallSlice hle (W s) j)
    (fun a _ ↦ (hW_ana.differentiableAt _ _ t).star)
    (fun a _ ↦ hW_ana.differentiableAt a _ t)
  rw [hdm, matrixDeriv_conjTranspose, matrixDeriv_const] at hd
  rw [Matrix.neg_mul]; exact eq_neg_of_add_eq_zero_left hd

/-- Skew-Hermiticity between `tallSlice` and `tallNullSlice` derivatives along a unitary path. -/
theorem tallSlice_tallNullSlice_deriv_skew {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m) {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (j : Fin k) (t : ℝ) :
    (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t =
      -((tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t)ᴴ := by
  have hconst : (fun s ↦ (tallSlice hle (W s) j)ᴴ * tallNullSlice hle (W s)) = fun _ ↦ 0 :=
    funext fun s ↦ tallSlice_conjTranspose_mul_tallNullSlice_of_mem_unitaryGroup hle (hW_unit s) j
  have hd := congrArg (fun F ↦ matrixDeriv F t) hconst
  have hdm := matrixDeriv_mul (X := fun s ↦ (tallSlice hle (W s) j)ᴴ)
    (Y := fun s ↦ tallNullSlice hle (W s))
    (fun a _ ↦ (hW_ana.differentiableAt _ _ t).star)
    (fun a _ ↦ hW_ana.differentiableAt a _ t)
  rw [hdm, matrixDeriv_conjTranspose, matrixDeriv_const] at hd
  have hres := eq_neg_of_add_eq_zero_right hd
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hres

section SVDDiff

variable {m k : ℕ} {r : Fin k → ℕ} (hle : ∑ j : Fin k, r j ≤ m)
  {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
  {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
  {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
  {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}

private theorem deltaB_eq_svd_deriv
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ)
    (t : ℝ) :
    ΔB = matrixDeriv W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ +
      W t * tallBlockDiagPad hle (fun j ↦ matrixDeriv (S j) t) * (V t)ᴴ +
      W t * tallBlockDiagPad hle (fun j ↦ S j t) * (matrixDeriv V t)ᴴ := by
  have hd := congrArg (fun F ↦ matrixDeriv F t) (funext hdecomp)
  have hdm := matrixDeriv_mul_three
    (X := W) (Y := fun s ↦ tallBlockDiagPad hle (fun j ↦ S j s)) (Z := fun s ↦ (V s)ᴴ)
    (fun i c ↦ hW_ana.differentiableAt i c t)
    (fun c b ↦ differentiableAt_tallBlockDiagPad hle hS_ana t c b)
    (fun a b ↦ (hV_ana.differentiableAt b a t).star)
  rw [matrixDeriv_affine, hdm, matrixDeriv_tallBlockDiagPad, matrixDeriv_conjTranspose] at hd
  exact hd

private theorem tallSlice_conjTranspose_deltaB_colSlice
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ)
    (i j : Fin k) (t : ℝ) :
    (tallSlice hle (W t) i)ᴴ * ΔB * colSlice (V t) j =
      ((tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) * S j t +
        ((tallSlice hle (W t) i)ᴴ * tallSlice hle (W t) j) * matrixDeriv (S j) t -
        S i t * ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t) := by
  have hd := deltaB_eq_svd_deriv hle hW_ana hV_ana hS_ana hdecomp t
  have hterm1 : (tallSlice hle (W t) i)ᴴ *
      (matrixDeriv W t * tallBlockDiagPad hle (fun l ↦ S l t) * (V t)ᴴ) * colSlice (V t) j =
      ((tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) * S j t := by
    rw [Matrix.mul_assoc (tallSlice hle (W t) i)ᴴ,
      mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_unit t) rfl j,
      ← matrixDeriv_tallSlice, Matrix.mul_assoc]
  have hterm2 : (tallSlice hle (W t) i)ᴴ *
      (W t * tallBlockDiagPad hle (fun l ↦ matrixDeriv (S l) t) * (V t)ᴴ) * colSlice (V t) j =
      (tallSlice hle (W t) i)ᴴ * tallSlice hle (W t) j * matrixDeriv (S j) t := by
    rw [Matrix.mul_assoc (tallSlice hle (W t) i)ᴴ,
      mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_unit t) rfl j, Matrix.mul_assoc]
  have hterm3 : (tallSlice hle (W t) i)ᴴ *
      (W t * tallBlockDiagPad hle (fun l ↦ S l t) * (matrixDeriv V t)ᴴ) * colSlice (V t) j =
      -(S i t * ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t)) := by
    rw [mul_tallBlockDiagPad_mul_conjTranspose hle (W t) (matrixDeriv V t) (fun l ↦ S l t),
      Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single i]
    · simp only [← Matrix.mul_assoc]
      rw [tallSlice_orthonormalCols_of_mem_unitaryGroup hle (hW_unit t) i, Matrix.one_mul,
        Matrix.mul_assoc (S i t), colSlice_deriv_skew hV_ana hV_unit i j t,
        Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    · intro l _ hli; simp only [← Matrix.mul_assoc]
      rw [tallSlice_conjTranspose_mul_tallSlice_ne hle (hW_unit t) (Ne.symm hli)]
      simp only [Matrix.zero_mul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  conv_lhs => rw [hd]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hterm1, hterm2, hterm3,
    sub_eq_add_neg]

/-- Diagonal block-SVD differential identity: under `W_j(t)ᴴ W_j'(t) = 0` and `V_j(t)ᴴ V_j'(t) = 0`,
`matrixDeriv (S j) t = (tallSlice hle (W t) j)ᴴ * ΔB * colSlice (V t) j`. -/
theorem matrixDeriv_svd_diag
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ)
    (hW_gauge :
      ∀ j s, (tallSlice hle (W s) j)ᴴ * matrixDeriv (fun u ↦ tallSlice hle (W u) j) s = 0)
    (hV_gauge : ∀ j s, (colSlice (V s) j)ᴴ * matrixDeriv (fun u ↦ colSlice (V u) j) s = 0)
    (j : Fin k) (t : ℝ) :
    matrixDeriv (S j) t = (tallSlice hle (W t) j)ᴴ * ΔB * colSlice (V t) j := by
  rw [tallSlice_conjTranspose_deltaB_colSlice hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp j j t, hW_gauge j t, hV_gauge j t,
    tallSlice_orthonormalCols_of_mem_unitaryGroup hle (hW_unit t) j,
    Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_zero, sub_zero]

/-- Coupled off-diagonal block-SVD differential equations for `i ≠ j`:
`W_{ij}(t) S_j(t) - S_i(t) V_{ij}(t) = W_i(t)ᴴ ΔB V_j(t)` and
`S_i(t)ᴴ W_{ij}(t) - V_{ij}(t) S_j(t)ᴴ = -(W_j(t)ᴴ ΔB V_i(t))ᴴ`. -/
theorem svd_offdiag_coupled
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ)
    {i j : Fin k} (hij : i ≠ j) (t : ℝ) :
    ((tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) * S j t -
        S i t * ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t) =
      (tallSlice hle (W t) i)ᴴ * ΔB * colSlice (V t) j ∧
    (S i t)ᴴ * ((tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) -
        ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t) * (S j t)ᴴ =
      -((tallSlice hle (W t) j)ᴴ * ΔB * colSlice (V t) i)ᴴ := by
  have heq_ij : ∀ {a b : Fin k}, a ≠ b →
      ((tallSlice hle (W t) a)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) b) t) * S b t -
        S a t * ((colSlice (V t) a)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) b) t) =
      (tallSlice hle (W t) a)ᴴ * ΔB * colSlice (V t) b := fun {a b} hab ↦ by
    rw [tallSlice_conjTranspose_deltaB_colSlice hle hW_ana hV_ana hS_ana hW_unit hV_unit
      hdecomp a b t, tallSlice_conjTranspose_mul_tallSlice_ne hle (hW_unit t) hab,
      Matrix.zero_mul, add_zero]
  refine ⟨heq_ij hij, ?_⟩
  have hji := congrArg (fun M ↦ -Mᴴ) (heq_ij hij.symm)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, neg_sub] at hji
  have hW_sk : (matrixDeriv (fun s ↦ tallSlice hle (W s) i) t)ᴴ * tallSlice hle (W t) j =
      -(tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t :=
    tallSlice_deriv_skew hle hW_ana hW_unit i j t
  have hV_sk : (matrixDeriv (fun s ↦ colSlice (V s) i) t)ᴴ * colSlice (V t) j =
      -(colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t := by
    rw [matrixDeriv_colSlice V i t]
    exact colSlice_deriv_skew hV_ana hV_unit i j t
  rw [hW_sk, hV_sk] at hji
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at hji ⊢
  rwa [add_comm, ← sub_eq_add_neg] at hji

/-- Null-block off-diagonal SVD differential identity:
`W_{k+1}(t)ᴴ W_j'(t) S_j(t) = W_{k+1}(t)ᴴ ΔB V_j(t)`. -/
theorem svd_null_offdiag
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ s, W s ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ s, V s ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ s : ℝ, B + (s : ℂ) • ΔB = W s * tallBlockDiagPad hle (fun j ↦ S j s) * (V s)ᴴ)
    (j : Fin k) (t : ℝ) :
    ((tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) * S j t =
      (tallNullSlice hle (W t))ᴴ * ΔB * colSlice (V t) j := by
  have hd := deltaB_eq_svd_deriv hle hW_ana hV_ana hS_ana hdecomp t
  have hterm1 : (tallNullSlice hle (W t))ᴴ *
      (matrixDeriv W t * tallBlockDiagPad hle (fun l ↦ S l t) * (V t)ᴴ) * colSlice (V t) j =
      ((tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t) * S j t := by
    rw [Matrix.mul_assoc (tallNullSlice hle (W t))ᴴ,
      mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_unit t) rfl j,
      ← matrixDeriv_tallSlice, Matrix.mul_assoc]
  have hterm2 : (tallNullSlice hle (W t))ᴴ *
      (W t * tallBlockDiagPad hle (fun l ↦ matrixDeriv (S l) t) * (V t)ᴴ) *
        colSlice (V t) j = 0 := by
    rw [Matrix.mul_assoc (tallNullSlice hle (W t))ᴴ,
      mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_unit t) rfl j, ← Matrix.mul_assoc,
      tallNullSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup hle (hW_unit t) j,
      Matrix.zero_mul]
  have hterm3 : (tallNullSlice hle (W t))ᴴ *
      (W t * tallBlockDiagPad hle (fun l ↦ S l t) * (matrixDeriv V t)ᴴ) *
        colSlice (V t) j = 0 := by
    rw [mul_tallBlockDiagPad_mul_conjTranspose hle (W t) (matrixDeriv V t) (fun l ↦ S l t),
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [← Matrix.mul_assoc]
    rw [tallNullSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup hle (hW_unit t) l,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  conv_rhs => rw [hd]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hterm1, hterm2, hterm3,
    add_zero, add_zero]

end SVDDiff

end Papers.arxiv_2509_10688
end
