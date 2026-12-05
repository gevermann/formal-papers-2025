module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2504_03996.MomentDuality

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Semidefinite Representability of Distributionally Robust Piecewise-Quadratic Optimization

This module formalizes Section 3.2 (`\label{sec:dro}`, Proposition `\label{pr:dro}`, Eq.
`\label{primal1momsdp}`, `main1.tex:1040–1110`) and Section 3.3 (`\label{sec:delageye}`, Eq.
`\label{eq:del}`, Eq. `\label{primal2momsdp}`, `main1.tex:1112–1148`) of Burer, Natarajan, and
Willemsen (`arXiv:2504.03996v3`):

- **Piecewise-quadratic cost & DRO inner worst case**: `piecewiseQuadCost`,
  `droInnerWorstCase`, `droBlockMatrix`, `droInnerSDPSet`, and `droInnerSDPOptVal`.
- **Weak and strong SDP duality**: `dro_weak_duality`,
  `dro_inner_eq_sdpOptVal` (under `QSMBSDPTightAt n` and nonemptiness of `\mathcal{P}`),
  `dro_inner_eq_sdpOptVal_of_le_three` (unconditional for `n ≤ 3`), the general-`n` joint SDP
  upper bound `dro_le_sdpOptVal`, and the exact joint reformulations `dro_eq_sdpOptVal` and
  `dro_eq_sdpOptVal_of_le_three`.
- **Delage–Ye ambiguity set comparison**: `delageYeAmbiguitySetQ`,
  `delageYe_nonempty_iff` (characterizing nonemptiness on `[0, 1]^n` by `μ ∈ [0, 1]^n`,
  `Σ.IsSymm`, and `[[1, μᵀ], [μ, Σ]] ⪰ 0`), `delageYe_dro_weak_duality` (`\label{primal2momsdp}`
  when every `A_k` is negative semidefinite), and `exists_nonPosSemidef_ambiguitySetP_nonempty`
  (explicit `2 × 2` separation witness where `\mathcal{P}` is nonempty for indefinite `Σ`).
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped BigOperators Matrix

private lemma integrable_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) m) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) m) :
    (∫ x, ∑ i ∈ s, f i x ∂m) = ∑ i ∈ s, ∫ x, f i x ∂m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_eq s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section PiecewiseQuadraticDRO

/-- Piecewise quadratic cost `max_{k : Fin K} (ξᵀ A_k ξ + b_kᵀ ξ + c_k)` for `1 ≤ K`
(totalized to `0` when `K = 0`). -/
noncomputable def piecewiseQuadCost {n K : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  if h : 0 < K then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun k ↦ quadFun (A k) (b k) (c k) ξ
  else 0

theorem piecewiseQuadCost_def {n K : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) (ξ : Fin n → ℝ) :
    piecewiseQuadCost A b c ξ =
      if h : 0 < K then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun k ↦ quadFun (A k) (b k) (c k) ξ
      else 0 :=
  rfl

theorem piecewiseQuadCost_of_pos {n K : ℕ} (hK : 1 ≤ K)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (ξ : Fin n → ℝ) :
    piecewiseQuadCost A b c ξ =
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ quadFun (A k) (b k) (c k) ξ :=
  dite_eq_left hK

theorem quadFun_le_piecewiseQuadCost {n K : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) (k : Fin K) (ξ : Fin n → ℝ) :
    quadFun (A k) (b k) (c k) ξ ≤ piecewiseQuadCost A b c ξ := by
  have hK : 0 < K := Nat.pos_of_ne_zero (Fin.pos k).ne'
  rw [piecewiseQuadCost_of_pos hK]
  exact Finset.le_sup' (fun j : Fin K ↦ quadFun (A j) (b j) (c j) ξ) (Finset.mem_univ k)

theorem piecewiseQuadCost_le_iff {n K : ℕ} (hK : 1 ≤ K)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (ξ : Fin n → ℝ) (r : ℝ) :
    piecewiseQuadCost A b c ξ ≤ r ↔ ∀ k : Fin K, quadFun (A k) (b k) (c k) ξ ≤ r := by
  rw [piecewiseQuadCost_of_pos hK]
  exact ⟨fun h k ↦ (Finset.le_sup' (fun j : Fin K ↦ quadFun (A j) (b j) (c j) ξ)
    (Finset.mem_univ k)).trans h, fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

theorem continuous_piecewiseQuadCost {n K : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    Continuous (piecewiseQuadCost A b c) := by
  by_cases hK : 0 < K
  · have heq : piecewiseQuadCost A b c = fun ξ ↦
        Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ quadFun (A k) (b k) (c k) ξ :=
      funext fun ξ ↦ piecewiseQuadCost_of_pos hK A b c ξ
    rw [heq]
    exact Continuous.finset_sup'_apply _ fun k _ ↦ continuous_quadFun (A k) (b k) (c k)
  · have heq : piecewiseQuadCost A b c = fun _ ↦ (0 : ℝ) :=
      funext fun ξ ↦ dite_eq_right hK
    rw [heq]
    exact continuous_const

/-- Inner worst-case expected piecewise-quadratic cost
`sup { 𝔼_ℙ[max_k (ξᵀ A_k ξ + b_kᵀ ξ + c_k)] : ℙ ∈ \mathcal{P} }` (`Section 3.2`). -/
noncomputable def droInnerWorstCase {n K : ℕ} (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) : ℝ :=
  sSup ((fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ) ''
    ambiguitySetP n μ Sigma)

theorem droInnerWorstCase_def {n K : ℕ} (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    droInnerWorstCase μ Sigma A b c =
      sSup ((fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ) ''
        ambiguitySetP n μ Sigma) :=
  rfl

/-- Block LMI slack matrix for the `k`-th piecewise-quadratic piece in `\label{primal1momsdp}`. -/
noncomputable def droBlockMatrix {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c : ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ y₀ - c)
    (Matrix.replicateRow Unit fun j ↦ (y j - ∑ i, Z i j - b j) / 2)
    (Matrix.replicateCol Unit fun i ↦ (y i - ∑ j, Z j i - b i) / 2)
    (Y + (1 / 2 : ℝ) • (Z + Zᵀ) - A)

/-- Feasible set of the inner SDP reformulation over
`(y₀, y, Y, Z)` for fixed decision `x`. -/
def droInnerSDPSet (n K : ℕ) (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    Set ((ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ×
      (Fin K → Matrix (Fin n) (Fin n) ℝ)) :=
  {p | p.1.2.2.IsSymm ∧ IsSubmodularMatrix p.1.2.2 ∧
    (∀ k i j, 0 ≤ p.2 k i j) ∧
    (∀ k, (droBlockMatrix p.1.1 p.1.2.1 p.1.2.2 (p.2 k) (A k) (b k) (c k)).PosSemidef)}

/-- Optimal value of the inner SDP for fixed decision `x`. -/
noncomputable def droInnerSDPOptVal (n K : ℕ) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) : ℝ :=
  sInf ((fun p : (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ×
    (Fin K → Matrix (Fin n) (Fin n) ℝ) ↦
      p.1.1 + μ ⬝ᵥ p.1.2.1 + frobInner Sigma p.1.2.2) '' droInnerSDPSet n K A b c)

private lemma integrable_of_continuous_of_unitBox_null {n : ℕ}
    {m : Measure (Fin n → ℝ)} [IsFiniteMeasure m] (hm : m (unitBox n)ᶜ = 0)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) : Integrable g m := by
  have hrest : m.restrict (unitBox n) = m :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hm)
  rw [← hrest]
  exact hg.continuousOn.integrableOn_compact (isCompact_unitBox n)

private lemma quadFun_le_of_droBlockMatrix_posSemidef {n : ℕ}
    {y₀ : ℝ} {y : Fin n → ℝ} {Y Z A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {c : ℝ}
    (hZ_nn : ∀ i j, 0 ≤ Z i j)
    (hB_psd : (droBlockMatrix y₀ y Y Z A b c).PosSemidef)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ unitBox n) :
    quadFun A b c ξ ≤ quadFun Y y y₀ ξ := by
  let v : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) ξ
  have hquad := hB_psd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
    droBlockMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    quadFun_apply_sum] at hquad ⊢
  simp only [mul_add, Finset.sum_add_distrib] at hquad
  have hZ_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Z i j * (ξ j - ξ i * ξ j) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hxi := mem_unitBox_iff.mp hξ i
    have hxj := mem_unitBox_iff.mp hξ j
    exact mul_nonneg (hZ_nn i j) (by nlinarith)
  have hZ_quad :
      (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * Z i j * (ξ i * ξ j)) +
      (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * Z j i * (ξ i * ξ j)) =
      ∑ i : Fin n, ∑ j : Fin n, Z i j * (ξ i * ξ j) := by
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_exp : (∑ i : Fin n, ξ i * ∑ j : Fin n,
      (Y + (1 / 2 : ℝ) • (Z + Zᵀ) - A) i j * ξ j) =
      (∑ i : Fin n, ∑ j : Fin n, Y i j * ξ i * ξ j) +
      (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * Z i j * (ξ i * ξ j)) +
      (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * Z j i * (ξ i * ξ j)) -
      (∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hl1_exp : (∑ j : Fin n, (y j - ∑ i : Fin n, Z i j - b j) / 2 * ξ j) =
      (1 / 2 : ℝ) * (∑ j : Fin n, y j * ξ j) -
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Z i j * ξ j) -
      (1 / 2 : ℝ) * (∑ j : Fin n, b j * ξ j) := by
    have hswap_z : (∑ j : Fin n, (∑ i : Fin n, Z i j) * ξ j) =
        ∑ i : Fin n, ∑ j : Fin n, Z i j * ξ j := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    have hsplit : (∑ j : Fin n, (y j - ∑ i : Fin n, Z i j - b j) / 2 * ξ j) =
        (1 / 2 : ℝ) * (∑ j : Fin n, y j * ξ j) -
        (1 / 2 : ℝ) * (∑ j : Fin n, (∑ i : Fin n, Z i j) * ξ j) -
        (1 / 2 : ℝ) * (∑ j : Fin n, b j * ξ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hswap_z]
  have hl2_exp : (∑ i : Fin n, ξ i * ((y i - ∑ j : Fin n, Z j i - b i) / 2 * 1)) =
      (1 / 2 : ℝ) * (∑ i : Fin n, y i * ξ i) -
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Z i j * ξ j) -
      (1 / 2 : ℝ) * (∑ i : Fin n, b i * ξ i) := by
    have hswap_z : (∑ i : Fin n, ξ i * ∑ j : Fin n, Z j i) =
        ∑ i : Fin n, ∑ j : Fin n, Z i j * ξ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit : (∑ i : Fin n, ξ i * ((y i - ∑ j : Fin n, Z j i - b i) / 2 * 1)) =
        (1 / 2 : ℝ) * (∑ i : Fin n, y i * ξ i) -
        (1 / 2 : ℝ) * (∑ i : Fin n, ξ i * ∑ j : Fin n, Z j i) -
        (1 / 2 : ℝ) * (∑ i : Fin n, b i * ξ i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hswap_z]
  simp only [mul_sub, Finset.sum_sub_distrib] at hZ_nonneg
  rw [hq_exp, hl1_exp, hl2_exp, add_assoc (∑ i : Fin n, ∑ j : Fin n, Y i j * ξ i * ξ j),
    hZ_quad] at hquad
  linarith

private lemma integral_quadFun_le_of_mem_ambiguitySetP {n : ℕ}
    {μ : Fin n → ℝ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {ℙ : Measure (Fin n → ℝ)} (hℙ : ℙ ∈ ambiguitySetP n μ Sigma)
    (y₀ : ℝ) (y : Fin n → ℝ) {Y : Matrix (Fin n) (Fin n) ℝ} (hY_sub : IsSubmodularMatrix Y) :
    ∫ ξ, quadFun Y y y₀ ξ ∂ℙ ≤ y₀ + μ ⬝ᵥ y + frobInner Sigma Y := by
  obtain ⟨hprob, hnull, hmean, hdiag, hoff⟩ := hℙ
  have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ := fun i ↦
    integrable_of_continuous_of_unitBox_null hnull (continuous_apply i)
  have hint2 : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ℙ := fun i j ↦
    integrable_of_continuous_of_unitBox_null hnull ((continuous_apply i).mul (continuous_apply j))
  have hquad_eq : quadFun Y y y₀ = fun ξ ↦
      (∑ i : Fin n, ∑ j : Fin n, Y i j * (ξ i * ξ j)) + (∑ i : Fin n, y i * ξ i) + y₀ :=
    funext fun ξ ↦ by
      rw [quadFun_apply_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h0 : ∫ ξ, quadFun Y y y₀ ξ ∂ℙ =
      ∫ ξ, ((∑ i : Fin n, ∑ j : Fin n, Y i j * (ξ i * ξ j)) +
        (∑ i : Fin n, y i * ξ i) + y₀) ∂ℙ :=
    congrArg (fun g : (Fin n → ℝ) → ℝ ↦ ∫ ξ, g ξ ∂ℙ) hquad_eq
  have hint_q : Integrable
      (fun ξ : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, Y i j * (ξ i * ξ j)) ℙ :=
    integrable_finset_sum_eq Finset.univ fun i _ ↦
      integrable_finset_sum_eq Finset.univ fun j _ ↦ (hint2 i j).const_mul (Y i j)
  have hint_l : Integrable (fun ξ : Fin n → ℝ ↦ ∑ i : Fin n, y i * ξ i) ℙ :=
    integrable_finset_sum_eq Finset.univ fun i _ ↦ (hint1 i).const_mul (y i)
  have h1 := integral_add (hint_q.add hint_l) (integrable_const y₀)
  have h2 := integral_add hint_q hint_l
  dsimp only [Pi.add_apply] at h1 h2
  rw [h0, h1, h2,
    integral_finset_sum_eq Finset.univ fun i _ ↦
      integrable_finset_sum_eq Finset.univ fun j _ ↦ (hint2 i j).const_mul (Y i j),
    integral_finset_sum_eq Finset.univ fun i _ ↦ (hint1 i).const_mul (y i)]
  simp_rw [integral_finset_sum_eq Finset.univ fun j _ ↦ (hint2 _ j).const_mul (Y _ j)]
  have hsum2 : (∑ i : Fin n, ∑ j : Fin n, ∫ ξ, Y i j * (ξ i * ξ j) ∂ℙ) ≤
      frobInner Sigma Y := by
    rw [frobInner_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_const_mul]
    by_cases hij : i = j
    · subst hij
      rw [hdiag i, mul_comm]
    · have hle := mul_le_mul_of_nonpos_left (hoff i j) (hY_sub i j hij)
      linarith [mul_comm (Y i j) (Sigma i j)]
  have hsum1 : (∑ i : Fin n, ∫ ξ, y i * ξ i ∂ℙ) = μ ⬝ᵥ y := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hmean i, mul_comm]
  have hconst : (∫ _ : Fin n → ℝ, y₀ ∂ℙ) = y₀ := by
    simp [integral_const]
  linarith

private lemma bddAbove_image_integral_piecewiseQuadCost {n K : ℕ}
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    BddAbove ((fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ) ''
      ambiguitySetP n μ Sigma) := by
  let M : ℝ := ∑ k : Fin K, ((∑ i : Fin n, ∑ j : Fin n, |A k i j|) + (∑ i : Fin n, |b k i|) + |c k|)
  refine ⟨M, ?_⟩
  rintro _ ⟨ℙ, ⟨hprob, hnull, _, _, _⟩, rfl⟩
  have hint := integrable_of_continuous_of_unitBox_null hnull (continuous_piecewiseQuadCost A b c)
  have hae : ∀ᵐ ξ ∂ℙ, piecewiseQuadCost A b c ξ ≤ M := by
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    have hx := mem_unitBox_iff.mp hξ
    by_cases hK : 0 < K
    · rw [piecewiseQuadCost_le_iff hK]
      intro k
      have hk_le : quadFun (A k) (b k) (c k) ξ ≤
          (∑ i : Fin n, ∑ j : Fin n, |A k i j|) + (∑ i : Fin n, |b k i|) + |c k| := by
        rw [quadFun_apply_sum]
        have h1 : (∑ i : Fin n, ∑ j : Fin n, A k i j * ξ i * ξ j) ≤
            ∑ i : Fin n, ∑ j : Fin n, |A k i j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have habs : A k i j * ξ i * ξ j ≤ |A k i j| * 1 := by
            calc A k i j * ξ i * ξ j ≤ |A k i j * ξ i * ξ j| := le_abs_self _
              _ = |A k i j| * (|ξ i| * |ξ j|) := by rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ |A k i j| * 1 := by
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [abs_of_nonneg (hx i).1, abs_of_nonneg (hx j).1]
                  nlinarith [(hx i).1, (hx i).2, (hx j).1, (hx j).2]
          linarith
        have h2 : (∑ i : Fin n, b k i * ξ i) ≤ ∑ i : Fin n, |b k i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc b k i * ξ i ≤ |b k i * ξ i| := le_abs_self _
            _ = |b k i| * |ξ i| := abs_mul _ _
            _ ≤ |b k i| * 1 := mul_le_mul_of_nonneg_left
                (by rw [abs_of_nonneg (hx i).1]; exact (hx i).2) (abs_nonneg _)
            _ = |b k i| := mul_one _
        linarith [le_abs_self (c k)]
      exact le_trans hk_le (Finset.single_le_sum
        (f := fun j : Fin K ↦
          (∑ i : Fin n, ∑ l : Fin n, |A j i l|) + (∑ i : Fin n, |b j i|) + |c j|)
        (fun j _ ↦ by positivity) (Finset.mem_univ k))
    · rw [piecewiseQuadCost_def, dite_eq_right hK]
      dsimp [M]; positivity
  calc ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ
      ≤ ∫ _ : Fin n → ℝ, M ∂ℙ := integral_mono_ae hint (integrable_const M) hae
    _ = M := by simp

private lemma droInnerSDPSet_nonempty {n K : ℕ}
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hA_symm : ∀ k, (A k).IsSymm) (_hA_sub : ∀ k, IsSubmodularMatrix (-A k)) :
    (droInnerSDPSet n K A b c).Nonempty := by
  let d : Fin K → Fin n → ℝ := fun k i ↦ (∑ j : Fin n, |A k i j|) + 1
  let Z : Fin K → Matrix (Fin n) (Fin n) ℝ := fun k ↦ Matrix.diagonal (d k)
  let term : Fin K → ℝ := fun k ↦ |c k| + (∑ i : Fin n, ((d k i + b k i) / 2) ^ 2) + 1
  let y₀ : ℝ := ∑ k : Fin K, term k
  refine ⟨((y₀, 0, 0), Z), Matrix.isSymm_zero, fun _ _ _ ↦ le_rfl, fun k i j ↦ ?_, fun k ↦ ?_⟩
  · simp only [Z, Matrix.diagonal_apply]
    split_ifs
    · dsimp [d]; positivity
    · exact le_rfl
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j
      · simp [droBlockMatrix]
      · simp [droBlockMatrix, Z, Matrix.diagonal_apply, eq_comm]
      · simp [droBlockMatrix, Z, Matrix.diagonal_apply, eq_comm]
      · simp only [Matrix.conjTranspose_apply, star_trivial, droBlockMatrix,
          Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply,
          Matrix.transpose_apply, Matrix.sub_apply, smul_eq_mul, Z, Matrix.diagonal_apply, eq_comm]
        rw [(hA_symm k).apply i j]
        ring
    · set v₀ : ℝ := v (Sum.inl ())
      set u : Fin n → ℝ := fun i ↦ v (Sum.inr i)
      let r : Fin n → ℝ := fun i ↦ (-d k i - b k i) / 2
      have hZ_col : ∀ j : Fin n, (∑ i : Fin n, Z k i j) = d k j := fun j ↦ by
        simp [Z, Matrix.diagonal_apply]
      have hdiag_sum : ∀ i : Fin n,
          (∑ j : Fin n, ((1 / 2 : ℝ) * (Z k i j + Z k j i) - A k i j) * u j) =
            d k i * u i - ∑ j : Fin n, A k i j * u j := by
        intro i
        simp only [sub_mul, Finset.sum_sub_distrib, Z, Matrix.diagonal_apply]
        congr 1
        have heq : (∑ j : Fin n, (1 / 2 : ℝ) *
            ((if i = j then d k i else 0) + (if j = i then d k j else 0)) * u j) =
            ∑ j : Fin n, if j = i then d k i * u i else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hij : j = i
            · subst hij; simp only [↓reduceIte]; ring
            · simp [hij, Ne.symm hij]
        rw [heq, Finset.sum_ite_eq']
        simp
      have hquad : star v ⬝ᵥ (droBlockMatrix y₀ 0 0 (Z k) (A k) (b k) (c k) *ᵥ v) =
          (y₀ - c k) * v₀ ^ 2 + (∑ i : Fin n, 2 * v₀ * r i * u i) +
            (∑ i : Fin n, d k i * u i ^ 2) - ∑ i : Fin n, ∑ j : Fin n, A k i j * u i * u j := by
        have hv0 : v (Sum.inl default) = v₀ := rfl
        have hu_def : ∀ i, v (Sum.inr i) = u i := fun _ ↦ rfl
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Finset.univ_unique, Finset.sum_singleton, hv0, hu_def, droBlockMatrix,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.transpose_apply, smul_eq_mul, Pi.zero_apply, zero_sub, zero_add,
          hZ_col, hdiag_sum]
        simp only [r, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum]
        have hlin_sum : (∑ x : Fin n, v₀ * ((-d k x - b k x) / 2 * u x)) +
            (∑ x : Fin n, u x * ((-d k x - b k x) / 2 * v₀)) =
            ∑ i : Fin n, 2 * v₀ * ((-d k i - b k i) / 2) * u i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hd_sum : (∑ x : Fin n, u x * (d k x * u x)) = ∑ i : Fin n, d k i * u i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        have hA_sum : (∑ x : Fin n, ∑ j : Fin n, u x * (A k x j * u j)) =
            ∑ i : Fin n, ∑ j : Fin n, A k i j * u i * u j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      have hA_bound : (∑ i : Fin n, ∑ j : Fin n, A k i j * u i * u j) ≤
          ∑ i : Fin n, (∑ j : Fin n, |A k i j|) * u i ^ 2 := by
        have hpair : ∀ i j : Fin n,
            A k i j * u i * u j ≤ |A k i j| * ((u i ^ 2 + u j ^ 2) / 2) := by
          intro i j
          calc A k i j * u i * u j
              ≤ |A k i j * u i * u j| := le_abs_self _
            _ = |A k i j| * (|u i| * |u j|) := by rw [abs_mul, abs_mul, mul_assoc]
            _ ≤ |A k i j| * ((u i ^ 2 + u j ^ 2) / 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hsq1 : |u i| ^ 2 = u i ^ 2 := sq_abs (u i)
                have hsq2 : |u j| ^ 2 = u j ^ 2 := sq_abs (u j)
                nlinarith [sq_nonneg (|u i| - |u j|)]
        have hsum_pair : (∑ i : Fin n, ∑ j : Fin n, |A k i j| * ((u i ^ 2 + u j ^ 2) / 2)) =
            ∑ i : Fin n, (∑ j : Fin n, |A k i j|) * u i ^ 2 := by
          have hsplit : (∑ i : Fin n, ∑ j : Fin n, |A k i j| * ((u i ^ 2 + u j ^ 2) / 2)) =
              (∑ i : Fin n, ∑ j : Fin n, |A k i j| * (u i ^ 2 / 2)) +
                (∑ i : Fin n, ∑ j : Fin n, |A k i j| * (u j ^ 2 / 2)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hs1 : (∑ i : Fin n, ∑ j : Fin n, |A k i j| * (u i ^ 2 / 2)) =
              ∑ i : Fin n, (∑ j : Fin n, |A k i j|) * (u i ^ 2 / 2) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
          have hs2 : (∑ i : Fin n, ∑ j : Fin n, |A k i j| * (u j ^ 2 / 2)) =
              ∑ i : Fin n, (∑ j : Fin n, |A k i j|) * (u i ^ 2 / 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(hA_symm k).apply i j]
          rw [hsplit, hs1, hs2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j).trans_eq
          hsum_pair
      have hdiag_ge : (∑ i : Fin n, u i ^ 2) ≤
          (∑ i : Fin n, d k i * u i ^ 2) - ∑ i : Fin n, ∑ j : Fin n, A k i j * u i * u j := by
        have hd_eq : (∑ i : Fin n, d k i * u i ^ 2) =
            (∑ i : Fin n, (∑ j : Fin n, |A k i j|) * u i ^ 2) + ∑ i : Fin n, u i ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; ring
        linarith
      have hcomp_sq : -(v₀ ^ 2 * ∑ i : Fin n, r i ^ 2) ≤
          (∑ i : Fin n, 2 * v₀ * r i * u i) + ∑ i : Fin n, u i ^ 2 := by
        have hsum_sq : 0 ≤ ∑ i : Fin n, (u i + v₀ * r i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hexp : (∑ i : Fin n, (u i + v₀ * r i) ^ 2) =
            (∑ i : Fin n, 2 * v₀ * r i * u i) + (∑ i : Fin n, u i ^ 2) +
              v₀ ^ 2 * ∑ i : Fin n, r i ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hschur_nn : 0 ≤ (y₀ - c k - ∑ i : Fin n, r i ^ 2) * v₀ ^ 2 := by
        have hterm_le : term k ≤ y₀ :=
          Finset.single_le_sum (fun j _ ↦ by dsimp [term]; positivity) (Finset.mem_univ k)
        have hsum_eq : (∑ i : Fin n, r i ^ 2) = ∑ i : Fin n, ((d k i + b k i) / 2) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [r]; ring
        have hc_le : c k ≤ |c k| := le_abs_self (c k)
        refine mul_nonneg ?_ (sq_nonneg v₀)
        calc (0 : ℝ) ≤ term k - |c k| - ∑ i : Fin n, ((d k i + b k i) / 2) ^ 2 := by
              dsimp [term]; linarith
          _ ≤ y₀ - |c k| - ∑ i : Fin n, r i ^ 2 := by
              rw [hsum_eq]; linarith
          _ ≤ y₀ - c k - ∑ i : Fin n, r i ^ 2 := by linarith
      rw [hquad]
      have hlin_id : (y₀ - c k) * v₀ ^ 2 - v₀ ^ 2 * ∑ i : Fin n, r i ^ 2 =
          (y₀ - c k - ∑ i : Fin n, r i ^ 2) * v₀ ^ 2 := by ring
      linarith

private lemma vecMulVec_isSymm {n : ℕ} (ξ : Fin n → ℝ) :
    (Matrix.vecMulVec ξ ξ).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma dirac_compl_eq_zero {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {x : α} (hx : x ∈ s) :
    Measure.dirac x sᶜ = 0 := by
  rw [Measure.dirac_apply' x hs.compl]
  simp [hx]

private lemma droInnerWorstCase_le_of_mem_droInnerSDPSet {n K : ℕ} (hK : 1 ≤ K)
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    {p : (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) × (Fin K → Matrix (Fin n) (Fin n) ℝ)}
    (hp : p ∈ droInnerSDPSet n K A b c) :
    droInnerWorstCase μ Sigma A b c ≤ p.1.1 + μ ⬝ᵥ p.1.2.1 + frobInner Sigma p.1.2.2 := by
  refine csSup_le (hP.image _) ?_
  rintro _ ⟨ℙ, hℙ, rfl⟩
  have hprob : IsProbabilityMeasure ℙ := hℙ.1
  have hnull : ℙ (unitBox n)ᶜ = 0 := hℙ.2.1
  have hint1 := integrable_of_continuous_of_unitBox_null hnull (continuous_piecewiseQuadCost A b c)
  have hint2 := integrable_of_continuous_of_unitBox_null hnull
    (continuous_quadFun p.1.2.2 p.1.2.1 p.1.1)
  have hae : ∀ᵐ ξ ∂ℙ, piecewiseQuadCost A b c ξ ≤ quadFun p.1.2.2 p.1.2.1 p.1.1 ξ := by
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    rw [piecewiseQuadCost_le_iff hK]
    intro k
    exact quadFun_le_of_droBlockMatrix_posSemidef (hp.2.2.1 k) (hp.2.2.2 k) hξ
  exact le_trans (integral_mono_ae hint1 hint2 hae)
    (integral_quadFun_le_of_mem_ambiguitySetP hℙ p.1.1 p.1.2.1 hp.2.1)

private lemma bddBelow_droInnerSDPSet_image {n K : ℕ} (hK : 1 ≤ K)
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hP : (ambiguitySetP n μ Sigma).Nonempty) :
    BddBelow ((fun p : (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ×
      (Fin K → Matrix (Fin n) (Fin n) ℝ) ↦
        p.1.1 + μ ⬝ᵥ p.1.2.1 + frobInner Sigma p.1.2.2) '' droInnerSDPSet n K A b c) := by
  refine ⟨droInnerWorstCase μ Sigma A b c, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact droInnerWorstCase_le_of_mem_droInnerSDPSet hK μ Sigma A b c hP hp

/-- Weak duality for the inner distributionally robust problem: the
worst-case expected piecewise-quadratic cost over `\mathcal{P}` is bounded above by the inner
SDP optimal value. -/
theorem dro_weak_duality {n K : ℕ} (hK : 1 ≤ K)
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (hD : (droInnerSDPSet n K A b c).Nonempty) :
    droInnerWorstCase μ Sigma A b c ≤ droInnerSDPOptVal n K μ Sigma A b c := by
  refine le_csInf (hD.image _) ?_
  rintro _ ⟨_, hp, rfl⟩
  exact droInnerWorstCase_le_of_mem_droInnerSDPSet hK μ Sigma A b c hP hp

open scoped Pointwise in
private lemma dro_separating_pt_not_mem {n K : ℕ}
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (mkMomentTriple 1 μ hSigma, droInnerWorstCase μ Sigma A b c + ε) ∉
      convexHull ℝ ((fun ξ ↦ (mkMomentTriple 1 ξ (vecMulVec_isSymm ξ),
        piecewiseQuadCost A b c ξ)) '' unitBox n) +
      ((slackConeM2 n : Set (MomentSpace n)) ×ˢ Set.Iic (0 : ℝ)) := by
  set v_star : ℝ := droInnerWorstCase μ Sigma A b c
  have hbdd := bddAbove_image_integral_piecewiseQuadCost μ Sigma A b c
  have hbox_meas : MeasurableSet (unitBox n) := (isCompact_unitBox n).isClosed.measurableSet
  rintro ⟨u, hu, s, hs, hsum_pt⟩
  change u + s = (mkMomentTriple 1 μ hSigma, v_star + ε) at hsum_pt
  rw [mem_convexHull_iff_exists_fintype] at hu
  rcases hu with ⟨ι, _, w, z, hw0, hw1, hzS, hu_eq⟩
  classical
  choose ξ hξ_box hξ_eq using fun k ↦ hzS k
  let ℙ : Measure (Fin n → ℝ) := ∑ k : ι, ENNReal.ofReal (w k) • Measure.dirac (ξ k)
  have hprob : IsProbabilityMeasure ℙ := ⟨by
    simp [ℙ, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw0 k, hw1]⟩
  have hnull : ℙ (unitBox n)ᶜ = 0 := by
    simp [ℙ, fun k ↦ dirac_compl_eq_zero hbox_meas (hξ_box k)]
  have hint_comb : ∀ g : (Fin n → ℝ) → ℝ, ∫ x, g x ∂ℙ = ∑ k : ι, w k * g (ξ k) := fun g ↦ by
    have h_ind : ∀ t : Finset ι,
        Integrable g (∑ k ∈ t, ENNReal.ofReal (w k) • Measure.dirac (ξ k)) ∧
          ∫ x, g x ∂(∑ k ∈ t, ENNReal.ofReal (w k) • Measure.dirac (ξ k)) =
            ∑ k ∈ t, w k * g (ξ k) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        have ha_int : Integrable g (ENNReal.ofReal (w a) • Measure.dirac (ξ a)) :=
          Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨ha_int.add_measure ih.1, ?_⟩
        rw [integral_add_measure ha_int ih.1, integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (hw0 a), smul_eq_mul, ih.2]
    exact (h_ind Finset.univ).2
  have hsum_proj : ∀ (proj : MomentSpace n × ℝ → ℝ),
      (∀ r a b, proj (r • a + b) = r * proj a + proj b) → proj 0 = 0 →
      proj u = ∑ k : ι, w k * proj (z k) := fun proj hlin h0 ↦ by
    rw [← hu_eq]
    have h_ind : ∀ t : Finset ι, proj (∑ k ∈ t, w k • z k) = ∑ k ∈ t, w k * proj (z k) :=
      fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp [h0]
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
    exact h_ind Finset.univ
  have hmat_entry : ∀ i j : Fin n, ∫ x, x i * x j ∂ℙ = u.1.ofLp.2.ofLp.2.toMatrix i j := by
    intro i j
    rw [hint_comb]
    have h2 := hsum_proj (fun q ↦ q.1.ofLp.2.ofLp.2.toMatrix i j) (fun _ _ _ ↦ rfl) rfl
    have hz2 : ∀ k, (z k).1.ofLp.2.ofLp.2.toMatrix i j = ξ k i * ξ k j := fun k ↦ by
      rw [← hξ_eq k]; rfl
    simp_rw [hz2] at h2
    exact h2.symm
  have hℙ_P : ℙ ∈ ambiguitySetP n μ Sigma := by
    refine ⟨hprob, hnull, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [hint_comb]
      have h1 := hsum_proj (fun q ↦ q.1.ofLp.2.ofLp.1.ofLp i) (fun _ _ _ ↦ rfl) rfl
      have hz1 : ∀ k, (z k).1.ofLp.2.ofLp.1.ofLp i = ξ k i := fun k ↦ by
        rw [← hξ_eq k]; rfl
      simp_rw [hz1] at h1
      have hpt1 : u.1.ofLp.2.ofLp.1.ofLp i + s.1.ofLp.2.ofLp.1.ofLp i = μ i :=
        congrArg (fun q : MomentSpace n × ℝ ↦ q.1.ofLp.2.ofLp.1.ofLp i) hsum_pt
      have hs1 : s.1.ofLp.2.ofLp.1.ofLp i = 0 := congrFun (congrArg WithLp.ofLp hs.1.2.1) i
      linarith
    · have hpt2 : u.1.ofLp.2.ofLp.2.toMatrix i i + s.1.ofLp.2.ofLp.2.toMatrix i i = Sigma i i :=
        congrArg (fun q : MomentSpace n × ℝ ↦ q.1.ofLp.2.ofLp.2.toMatrix i i) hsum_pt
      linarith [hmat_entry i i, hs.1.2.2.2 i]
    · have hpt2 : u.1.ofLp.2.ofLp.2.toMatrix i j + s.1.ofLp.2.ofLp.2.toMatrix i j = Sigma i j :=
        congrArg (fun q : MomentSpace n × ℝ ↦ q.1.ofLp.2.ofLp.2.toMatrix i j) hsum_pt
      linarith [hmat_entry i j, hs.1.2.2.1 i j]
  have hval_ge : v_star + ε ≤ ∫ x, piecewiseQuadCost A b c x ∂ℙ := by
    rw [hint_comb]
    have h3 := hsum_proj (fun q ↦ q.2) (fun _ _ _ ↦ rfl) rfl
    have hz3 : ∀ k, (z k).2 = piecewiseQuadCost A b c (ξ k) := fun k ↦ by rw [← hξ_eq k]
    simp_rw [hz3] at h3
    have hpt3 : u.2 + s.2 = v_star + ε := congrArg Prod.snd hsum_pt
    linarith [show s.2 ≤ 0 from hs.2]
  have hle_v : ∫ x, piecewiseQuadCost A b c x ∂ℙ ≤ v_star := le_csSup hbdd ⟨ℙ, hℙ_P, rfl⟩
  linarith

open scoped Pointwise in
private lemma dro_exists_dual_submod_poly {n K : ℕ}
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (y₀ : ℝ) (yv : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ),
      Y.IsSymm ∧ IsSubmodularMatrix Y ∧
      (∀ ξ ∈ unitBox n, piecewiseQuadCost A b c ξ ≤ quadFun Y yv y₀ ξ) ∧
      y₀ + μ ⬝ᵥ yv + frobInner Sigma Y < droInnerWorstCase μ Sigma A b c + ε := by
  set v_star : ℝ := droInnerWorstCase μ Sigma A b c
  have hbdd := bddAbove_image_integral_piecewiseQuadCost μ Sigma A b c
  let E := MomentSpace n × ℝ
  let φ : (Fin n → ℝ) → E := fun ξ ↦
    (mkMomentTriple 1 ξ (vecMulVec_isSymm ξ), piecewiseQuadCost A b c ξ)
  have houter_cont : Continuous fun ξ : Fin n → ℝ ↦
      Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec ξ ξ) (vecMulVec_isSymm ξ) := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hcont_sum : Continuous fun ξ : Fin n → ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j - ξ₀ i * ξ₀ j) ^ 2 := by fun_prop
    have hsq_tend : Filter.Tendsto (fun ξ : Fin n → ℝ ↦
        ‖Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec ξ ξ) (vecMulVec_isSymm ξ) -
          Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec ξ₀ ξ₀)
            (vecMulVec_isSymm ξ₀)‖ ^ 2) (nhds ξ₀) (nhds 0) := by
      have heq : (fun ξ : Fin n → ℝ ↦
          ‖Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec ξ ξ) (vecMulVec_isSymm ξ) -
            Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec ξ₀ ξ₀)
              (vecMulVec_isSymm ξ₀)‖ ^ 2) =
          fun ξ ↦ ∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j - ξ₀ i * ξ₀ j) ^ 2 := by
        ext ξ; rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]; simp [Matrix.vecMulVec_apply]
      rw [heq]
      simpa using (hcont_sum.continuousAt (x := ξ₀)).tendsto
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  have hmom_cont : Continuous fun ξ : Fin n → ℝ ↦ mkMomentTriple 1 ξ (vecMulVec_isSymm ξ) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).prodMk houter_cont)))
  have hφ_cont : Continuous φ := hmom_cont.prodMk (continuous_piecewiseQuadCost A b c)
  let K₀ : Set E := convexHull ℝ (φ '' unitBox n)
  have hK₀_comp : IsCompact K₀ := ((isCompact_unitBox n).image hφ_cont).convexHull
  let C_cone : Set E := (slackConeM2 n : Set (MomentSpace n)) ×ˢ Set.Iic (0 : ℝ)
  have hC_closed : IsClosed C_cone := (slackConeM2 n).isClosed.prod isClosed_Iic
  have hKC_conv : Convex ℝ (K₀ + C_cone) :=
    (convex_convexHull ℝ _).add ((slackConeM2 n).convex.prod (convex_Iic 0))
  have hKC_closed : IsClosed (K₀ + C_cone) := by
    rw [← isSeqClosed_iff_isClosed]
    intro w z hw hlim
    choose u hu s hs hws using hw
    obtain ⟨u_lim, hu_lim, φ_idx, hmono, hu_tendsto⟩ := hK₀_comp.tendsto_subseq hu
    have hs_tendsto : Filter.Tendsto (fun k ↦ s (φ_idx k)) Filter.atTop (nhds (z - u_lim)) := by
      have heq : (fun k ↦ s (φ_idx k)) = fun k ↦ w (φ_idx k) - u (φ_idx k) :=
        funext fun k ↦ eq_sub_of_add_eq' (hws (φ_idx k))
      rw [heq]
      exact (hlim.comp hmono.tendsto_atTop).sub hu_tendsto
    exact ⟨u_lim, hu_lim, z - u_lim,
      hC_closed.mem_of_tendsto hs_tendsto (Filter.Eventually.of_forall fun k ↦ hs (φ_idx k)),
      add_sub_cancel u_lim z⟩
  have hpt_not_mem := dro_separating_pt_not_mem μ hSigma A b c hε
  obtain ⟨f, c_sep, hf_pt, hf_KC⟩ :=
    geometric_hahn_banach_point_closed hKC_conv hKC_closed hpt_not_mem
  have := FiniteDimensional.completeSpace ℝ (MomentSpace n)
  let y_ms : MomentSpace n :=
    (InnerProductSpace.toDual ℝ (MomentSpace n)).symm
      (f.comp (ContinuousLinearMap.inl ℝ (MomentSpace n) ℝ))
  let α : ℝ := f (0, 1)
  have hf_eval : ∀ (z : MomentSpace n) (r : ℝ), f (z, r) = inner ℝ y_ms z + α * r := by
    intro z r
    have h := (ContinuousLinearMap.comp_inl_add_comp_inr f (z, r)).symm
    have h1 : f.comp (ContinuousLinearMap.inl ℝ (MomentSpace n) ℝ) z = inner ℝ y_ms z :=
      (InnerProductSpace.toDual_symm_apply).symm
    have h2 : f.comp (ContinuousLinearMap.inr ℝ (MomentSpace n) ℝ) r = α * r := by
      change f (0, r) = f (0, 1) * r
      rw [show ((0 : MomentSpace n), r) = r • ((0 : MomentSpace n), (1 : ℝ)) from
        Prod.ext (smul_zero r).symm (by simp), map_smul, smul_eq_mul, mul_comm]
    dsimp only at h
    rw [h, h1, h2]
  have hf_cone : ∀ s ∈ C_cone, 0 ≤ f s := by
    intro s hs
    by_contra hneg; push Not at hneg
    have h0_box : (0 : Fin n → ℝ) ∈ unitBox n := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hu₀ : φ 0 ∈ K₀ := subset_convexHull ℝ _ ⟨0, h0_box, rfl⟩
    let t : ℝ := (|f (φ 0) - c_sep| + 1) / (-f s)
    have ht : 0 < t := div_pos (by positivity) (by linarith)
    have hts : t • s ∈ C_cone :=
      ⟨(slackConeM2 n).smul_mem hs.1 ht.le,
        show t * s.2 ≤ 0 from mul_nonpos_of_nonneg_of_nonpos ht.le hs.2⟩
    have hlt := hf_KC (φ 0 + t • s) ⟨φ 0, hu₀, t • s, hts, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hmul : t * f s = -(|f (φ 0) - c_sep| + 1) := by
      have hne : f s ≠ 0 := by linarith
      dsimp [t]; field_simp
    linarith [le_abs_self (f (φ 0) - c_sep)]
  have hα_nonpos : α ≤ 0 := by
    have h0 := hf_cone (0, -1) ⟨(slackConeM2 n).zero_mem, by norm_num⟩
    rw [hf_eval, inner_zero_right, zero_add] at h0
    linarith
  let y₀ : ℝ := y_ms.ofLp.1
  let yv : Fin n → ℝ := y_ms.ofLp.2.ofLp.1.ofLp
  let Y : Matrix (Fin n) (Fin n) ℝ := y_ms.ofLp.2.ofLp.2.toMatrix
  have hY_symm : Y.IsSymm := y_ms.ofLp.2.ofLp.2.isSymm_toMatrix
  have hy_eq : y_ms = mkMomentTriple y₀ yv hY_symm := by
    apply WithLp.ofLp_injective; refine Prod.ext rfl ?_
    apply WithLp.ofLp_injective; refine Prod.ext rfl ?_
    ext i j; exact congrFun (congrFun (mkMomentTriple_snd_snd y₀ yv hY_symm).symm i) j
  have hY_sub : IsSubmodularMatrix Y := by
    intro i j hij
    let Eij : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (-1 : ℝ) else 0
    have hEij_symm : Eij.IsSymm := by
      ext a b; simp only [Matrix.transpose_apply, Eij, Matrix.of_apply]
      simp only [show ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) ↔
        ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) by tauto]
    let z_slack : MomentSpace n := mkMomentTriple 0 0 hEij_symm
    have hz_slack : z_slack ∈ slackConeM2 n := by
      refine ⟨mkMomentTriple_fst 0 0 hEij_symm, mkMomentTriple_snd_fst' 0 0 hEij_symm,
        fun a b ↦ ?_, fun a ↦ ?_⟩
      · simp only [z_slack, mkMomentTriple_snd_snd, Eij, Matrix.of_apply]
        split_ifs <;> norm_num
      · simp only [z_slack, mkMomentTriple_snd_snd, Eij, Matrix.of_apply]
        by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all [Ne.symm hij]
    have h0 := hf_cone (z_slack, 0) ⟨hz_slack, le_rfl⟩
    rw [hf_eval, mul_zero, add_zero, hy_eq, inner_mkMomentTriple] at h0
    simp only [mul_zero, dotProduct_zero, zero_add, frobInner_eq_sum, Eij, Matrix.of_apply] at h0
    have hsum : (∑ a : Fin n, ∑ b : Fin n,
        Y a b * if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (-1 : ℝ) else 0) =
        -Y i j - Y j i := by
      rw [Fintype.sum_eq_add i j hij]
      · have hi : (∑ b : Fin n,
            Y i b * if (i = i ∧ b = j) ∨ (i = j ∧ b = i) then (-1 : ℝ) else 0) = -Y i j := by
          simp [hij, mul_ite]
        have hj : (∑ b : Fin n,
            Y j b * if (j = i ∧ b = j) ∨ (j = j ∧ b = i) then (-1 : ℝ) else 0) = -Y j i := by
          simp [Ne.symm hij, mul_ite]
        rw [hi, hj]; ring
      · intro a hai; simp [hai.1, hai.2]
    rw [hsum, hY_symm.apply i j] at h0
    linarith
  have hpt_ineq : y₀ + μ ⬝ᵥ yv + frobInner Sigma Y + α * (v_star + ε) < c_sep := by
    have h := hf_pt
    rw [hf_eval, hy_eq, inner_mkMomentTriple, dotProduct_comm, frobInner_comm Y Sigma] at h
    linarith
  have hbox_ineq : ∀ ξ ∈ unitBox n, c_sep < quadFun Y yv y₀ ξ + α * piecewiseQuadCost A b c ξ := by
    intro ξ hξ
    have h := hf_KC (φ ξ) ⟨φ ξ, subset_convexHull ℝ _ ⟨ξ, hξ, rfl⟩,
      0, ⟨(slackConeM2 n).zero_mem, le_rfl⟩, add_zero _⟩
    dsimp [φ] at h
    rw [hf_eval, hy_eq, inner_mkMomentTriple, frobInner_vecMulVec] at h
    rw [quadFun_def]
    linarith
  obtain ⟨ℙ₀, hℙ₀⟩ := hP
  have hprob₀ := hℙ₀.1
  have hnull₀ := hℙ₀.2.1
  have hint_q := integrable_of_continuous_of_unitBox_null hnull₀ (continuous_quadFun Y yv y₀)
  have hint_f :=
    integrable_of_continuous_of_unitBox_null hnull₀ (continuous_piecewiseQuadCost A b c)
  have hle_int : ∫ _ : Fin n → ℝ, c_sep ∂ℙ₀ ≤
      ∫ ξ, (quadFun Y yv y₀ ξ + α * piecewiseQuadCost A b c ξ) ∂ℙ₀ := by
    refine integral_mono_ae (integrable_const c_sep) (hint_q.add (hint_f.const_mul α)) ?_
    filter_upwards [ae_iff.mpr hnull₀] with ξ hξ
    exact (hbox_ineq ξ hξ).le
  rw [integral_const, probReal_univ, one_smul, integral_add hint_q (hint_f.const_mul α),
    integral_const_mul] at hle_int
  have hquad_le := integral_quadFun_le_of_mem_ambiguitySetP hℙ₀ y₀ yv hY_sub
  have hval_le : ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ₀ ≤ v_star := le_csSup hbdd ⟨ℙ₀, hℙ₀, rfl⟩
  have hα_neg : α < 0 := by nlinarith
  let rpos : ℝ := -α
  have hrpos : 0 < rpos := neg_pos.mpr hα_neg
  let y₀' : ℝ := (y₀ - c_sep) / rpos
  let yv' : Fin n → ℝ := (1 / rpos) • yv
  let Y' : Matrix (Fin n) (Fin n) ℝ := (1 / rpos) • Y
  refine ⟨y₀', yv', Y', hY_symm.smul (1 / rpos), hY_sub.smul (by positivity), fun ξ hξ ↦ ?_, ?_⟩
  · have hb := hbox_ineq ξ hξ
    have hq_exp : quadFun Y' yv' y₀' ξ = (quadFun Y yv y₀ ξ - c_sep) / rpos := by
      simp only [quadFun_apply_sum, Y', yv', y₀', Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        rpos]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, (1 / (-α) * Y i j) * ξ i * ξ j) =
          (∑ i : Fin n, ∑ j : Fin n, Y i j * ξ i * ξ j) / (-α) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ i : Fin n, (1 / (-α) * yv i) * ξ i) = (∑ i : Fin n, yv i * ξ i) / (-α) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2]
      have hα_ne : α ≠ 0 := hα_neg.ne
      field_simp; ring
    rw [hq_exp, le_div_iff₀ hrpos]
    dsimp [rpos]
    linarith
  · have heq : y₀' + μ ⬝ᵥ yv' + frobInner Sigma Y' =
        (y₀ - c_sep + μ ⬝ᵥ yv + frobInner Sigma Y) / rpos := by
      dsimp [y₀', yv', Y']
      simp only [dotProduct, frobInner_eq_sum, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ i : Fin n, μ i * (1 / rpos * yv i)) = (∑ i : Fin n, μ i * yv i) / rpos := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ i : Fin n, ∑ j : Fin n, Sigma i j * (1 / rpos * Y i j)) =
          (∑ i : Fin n, ∑ j : Fin n, Sigma i j * Y i j) / rpos := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2]; ring
    rw [heq, div_lt_iff₀ hrpos]
    dsimp [rpos]
    linarith

/-- **Proposition 4 (`\label{pr:dro}`, inner strong duality)**: Under `1 ≤ K`, symmetric
`-A_k` submodular for every `k`, nonemptiness of `\mathcal{P}`, and `QSMBSDPTightAt n`, the
worst-case expected piecewise-quadratic cost over `\mathcal{P}` equals the inner SDP optimal
value. -/
theorem dro_inner_eq_sdpOptVal {n K : ℕ} (htight : QSMBSDPTightAt n) (hK : 1 ≤ K)
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hA_symm : ∀ k, (A k).IsSymm) (hA_sub : ∀ k, IsSubmodularMatrix (-A k)) :
    droInnerWorstCase μ Sigma A b c = droInnerSDPOptVal n K μ Sigma A b c := by
  have hD_ne : (droInnerSDPSet n K A b c).Nonempty := droInnerSDPSet_nonempty A b c hA_symm hA_sub
  refine le_antisymm (dro_weak_duality hK μ Sigma A b c hP hD_ne) ?_
  have hbdd_sdp := bddBelow_droInnerSDPSet_image hK μ Sigma A b c hP
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y₀', yv', Y', hY'_symm, hY'_sub, hpoly_ge, hobj_lt⟩ :=
    dro_exists_dual_submod_poly μ hSigma hP A b c hε
  have hK_mem : ∀ k : Fin K,
      mkMomentTriple (y₀' - c k) (yv' - b k) (hY'_symm.sub (hA_symm k)) ∈
        copositiveSubmodConeK n := by
    intro k
    refine ⟨fun ξ hξ ↦ ?_, ?_⟩
    · simp only [mkMomentTriple_fst, mkMomentTriple_snd_fst', mkMomentTriple_snd_snd,
        quadFun_apply_sum, Matrix.sub_apply, Pi.sub_apply]
      have h1 := quadFun_le_piecewiseQuadCost A b c k ξ
      have h2 := hpoly_ge ξ hξ
      rw [quadFun_apply_sum] at h1 h2
      have hq_sub : (∑ i : Fin n, ∑ j : Fin n, (Y' i j - A k i j) * ξ i * ξ j) =
          (∑ i : Fin n, ∑ j : Fin n, Y' i j * ξ i * ξ j) -
            (∑ i : Fin n, ∑ j : Fin n, A k i j * ξ i * ξ j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hl_sub : (∑ i : Fin n, (yv' i - b k i) * ξ i) =
          (∑ i : Fin n, yv' i * ξ i) - (∑ i : Fin n, b k i * ξ i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    · intro i j hij
      change (Y' - A k) i j ≤ 0
      simp only [Matrix.sub_apply]
      have h1 := hY'_sub i j hij
      have h2 := hA_sub k i j hij
      simp only [Matrix.neg_apply] at h2
      linarith
  choose Z hZ_nn hZ_psd using fun k ↦ ((mem_copositiveSubmodConeK_iff_sdp htight _).mp (hK_mem k)).2
  have hfeas : ((y₀', yv', Y'), Z) ∈ droInnerSDPSet n K A b c := by
    refine ⟨hY'_symm, hY'_sub, hZ_nn, fun k ↦ ?_⟩
    have hpsd := hZ_psd k
    simp only [mkMomentTriple_fst, mkMomentTriple_snd_fst, mkMomentTriple_snd_snd,
      Pi.sub_apply] at hpsd
    convert hpsd using 2
    ext p q
    rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;>
      simp [droBlockMatrix, sub_right_comm, add_sub_right_comm]
  have hsdp_le : droInnerSDPOptVal n K μ Sigma A b c ≤ y₀' + μ ⬝ᵥ yv' + frobInner Sigma Y' :=
    csInf_le hbdd_sdp ⟨((y₀', yv', Y'), Z), hfeas, rfl⟩
  linarith

/-- **Proposition 4 (`\label{pr:dro}`, inner strong duality, `n ≤ 3`)**: Unconditional inner
strong duality `v^*(x) = \overline{v}_d^*(x)` for all `n ≤ 3` via Theorem 1. -/
theorem dro_inner_eq_sdpOptVal_of_le_three {n K : ℕ} (hn : n ≤ 3) (hK : 1 ≤ K)
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hA_symm : ∀ k, (A k).IsSymm) (hA_sub : ∀ k, IsSubmodularMatrix (-A k)) :
    droInnerWorstCase μ Sigma A b c = droInnerSDPOptVal n K μ Sigma A b c :=
  dro_inner_eq_sdpOptVal (qsmb_sdp_tight_of_le_three hn) hK μ hSigma hP A b c hA_symm hA_sub

/-- **Proposition 4 (`\label{pr:dro}`, general-`n` SDP upper bound)**: For any dimension `n`,
`1 ≤ K`, nonempty `\mathcal{X}`, nonempty `\mathcal{P}`, and `-A_k(x)` submodular for all
`x ∈ \mathcal{X}` and `k`, the DRO problem `\eqref{dro}` is bounded above by the joint SDP. -/
theorem dro_le_sdpOptVal {α : Type*} {n K : ℕ} (hK : 1 ≤ K)
    (𝒳 : Set α) (h𝒳 : 𝒳.Nonempty)
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (A : α → Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : α → Fin K → Fin n → ℝ)
    (c : α → Fin K → ℝ)
    (hbdd : BddBelow ((fun x ↦ droInnerWorstCase μ Sigma (A x) (b x) (c x)) '' 𝒳))
    (hA_symm : ∀ x ∈ 𝒳, ∀ k, (A x k).IsSymm)
    (hA_sub : ∀ x ∈ 𝒳, ∀ k, IsSubmodularMatrix (-A x k)) :
    sInf ((fun x ↦ droInnerWorstCase μ Sigma (A x) (b x) (c x)) '' 𝒳) ≤
      sInf ((fun p : α × (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ↦
        p.2.1 + μ ⬝ᵥ p.2.2.1 + frobInner Sigma p.2.2.2) ''
        {p | p.1 ∈ 𝒳 ∧ ∃ Z, (p.2, Z) ∈ droInnerSDPSet n K (A p.1) (b p.1) (c p.1)}) := by
  let obj : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun q ↦ q.1 + μ ⬝ᵥ q.2.1 + frobInner Sigma q.2.2
  have hjoint_ne : {p : α × (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) |
      p.1 ∈ 𝒳 ∧ ∃ Z, (p.2, Z) ∈ droInnerSDPSet n K (A p.1) (b p.1) (c p.1)}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := h𝒳
    obtain ⟨⟨q₀, Z₀⟩, hq₀⟩ := droInnerSDPSet_nonempty (A x₀) (b x₀) (c x₀)
      (hA_symm x₀ hx₀) (hA_sub x₀ hx₀)
    exact ⟨(x₀, q₀), hx₀, Z₀, hq₀⟩
  refine le_csInf (Set.Nonempty.image _ hjoint_ne) ?_
  rintro _ ⟨⟨x, q⟩, ⟨hx, Z, hqZ⟩, rfl⟩
  dsimp only
  have hweak := dro_weak_duality hK μ Sigma (A x) (b x) (c x) hP ⟨(q, Z), hqZ⟩
  have hle_q : droInnerSDPOptVal n K μ Sigma (A x) (b x) (c x) ≤ obj q :=
    csInf_le (bddBelow_droInnerSDPSet_image hK μ Sigma (A x) (b x) (c x) hP) ⟨(q, Z), hqZ, rfl⟩
  exact le_trans (csInf_le hbdd ⟨x, hx, rfl⟩) (le_trans hweak hle_q)

/-- **Proposition 4 (`\label{pr:dro}`, joint SDP reformulation)**: Minimizing the worst-case
expected piecewise-quadratic cost over `x ∈ \mathcal{X}` equals the joint SDP whenever
`QSMBSDPTightAt n` holds. -/
theorem dro_eq_sdpOptVal {α : Type*} {n K : ℕ} (htight : QSMBSDPTightAt n) (hK : 1 ≤ K)
    (𝒳 : Set α) (h𝒳 : 𝒳.Nonempty)
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (A : α → Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : α → Fin K → Fin n → ℝ)
    (c : α → Fin K → ℝ)
    (hbdd : BddBelow ((fun x ↦ droInnerWorstCase μ Sigma (A x) (b x) (c x)) '' 𝒳))
    (hA_symm : ∀ x ∈ 𝒳, ∀ k, (A x k).IsSymm)
    (hA_sub : ∀ x ∈ 𝒳, ∀ k, IsSubmodularMatrix (-A x k)) :
    sInf ((fun x ↦ droInnerWorstCase μ Sigma (A x) (b x) (c x)) '' 𝒳) =
      sInf ((fun p : α × (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ↦
        p.2.1 + μ ⬝ᵥ p.2.2.1 + frobInner Sigma p.2.2.2) ''
        {p | p.1 ∈ 𝒳 ∧ ∃ Z, (p.2, Z) ∈ droInnerSDPSet n K (A p.1) (b p.1) (c p.1)}) := by
  let obj : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun q ↦ q.1 + μ ⬝ᵥ q.2.1 + frobInner Sigma q.2.2
  obtain ⟨M₀, hM₀⟩ := hbdd
  have hjoint_bdd : BddBelow ((fun p : α × (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ↦
      obj p.2) '' {p | p.1 ∈ 𝒳 ∧ ∃ Z, (p.2, Z) ∈ droInnerSDPSet n K (A p.1) (b p.1) (c p.1)}) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨⟨x, q⟩, ⟨hx, Z, hqZ⟩, rfl⟩
    have hM_le : M₀ ≤ droInnerWorstCase μ Sigma (A x) (b x) (c x) := hM₀ ⟨x, hx, rfl⟩
    have hweak := dro_weak_duality hK μ Sigma (A x) (b x) (c x) hP ⟨(q, Z), hqZ⟩
    have hle_q : droInnerSDPOptVal n K μ Sigma (A x) (b x) (c x) ≤ obj q :=
      csInf_le (bddBelow_droInnerSDPSet_image hK μ Sigma (A x) (b x) (c x) hP) ⟨(q, Z), hqZ, rfl⟩
    exact le_trans hM_le (le_trans hweak hle_q)
  refine le_antisymm (dro_le_sdpOptVal hK 𝒳 h𝒳 μ Sigma hP A b c ⟨M₀, hM₀⟩ hA_symm hA_sub) ?_
  refine le_csInf (Set.Nonempty.image _ h𝒳) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [dro_inner_eq_sdpOptVal htight hK μ hSigma hP (A x) (b x) (c x)
    (hA_symm x hx) (hA_sub x hx)]
  refine le_csInf (Set.Nonempty.image _ (droInnerSDPSet_nonempty (A x) (b x) (c x)
    (hA_symm x hx) (hA_sub x hx))) ?_
  rintro _ ⟨⟨q, Z⟩, hqZ, rfl⟩
  exact csInf_le hjoint_bdd ⟨(x, q), ⟨hx, Z, hqZ⟩, rfl⟩

/-- **Proposition 4 (`\label{pr:dro}`, joint SDP reformulation, `n ≤ 3`)**: Unconditional exact
SDP reformulation of `\eqref{dro}` as `\eqref{primal1momsdp}` for all `n ≤ 3`. -/
theorem dro_eq_sdpOptVal_of_le_three {α : Type*} {n K : ℕ} (hn : n ≤ 3) (hK : 1 ≤ K)
    (𝒳 : Set α) (h𝒳 : 𝒳.Nonempty)
    (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsSymm)
    (hP : (ambiguitySetP n μ Sigma).Nonempty)
    (A : α → Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : α → Fin K → Fin n → ℝ)
    (c : α → Fin K → ℝ)
    (hbdd : BddBelow ((fun x ↦ droInnerWorstCase μ Sigma (A x) (b x) (c x)) '' 𝒳))
    (hA_symm : ∀ x ∈ 𝒳, ∀ k, (A x k).IsSymm)
    (hA_sub : ∀ x ∈ 𝒳, ∀ k, IsSubmodularMatrix (-A x k)) :
    sInf ((fun x ↦ droInnerWorstCase μ Sigma (A x) (b x) (c x)) '' 𝒳) =
      sInf ((fun p : α × (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ↦
        p.2.1 + μ ⬝ᵥ p.2.2.1 + frobInner Sigma p.2.2.2) ''
        {p | p.1 ∈ 𝒳 ∧ ∃ Z, (p.2, Z) ∈ droInnerSDPSet n K (A p.1) (b p.1) (c p.1)}) :=
  dro_eq_sdpOptVal (qsmb_sdp_tight_of_le_three hn) hK 𝒳 h𝒳 μ hSigma hP A b c hbdd hA_symm hA_sub

end PiecewiseQuadraticDRO

section DelageYeComparison

/-- Delage–Ye moment ambiguity set `\mathcal{Q}` (`Eq. \ref{eq:del}`) of Borel probability
measures supported on `C` with mean `μ` and second moment matrix `𝔼[ξ ξᵀ] ⪯ Σ`. -/
def delageYeAmbiguitySetQ (n : ℕ) (C : Set (Fin n → ℝ)) (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) : Set (Measure (Fin n → ℝ)) :=
  {ℙ | IsProbabilityMeasure ℙ ∧ ℙ Cᶜ = 0 ∧
    (∀ i, ∫ ξ, ξ i ∂ℙ = μ i) ∧
    (Sigma - Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂ℙ).PosSemidef}

/-- Nonemptiness characterization of the Delage–Ye ambiguity set `\mathcal{Q}` over the unit
box `[0, 1]^n` (`Section 3.3`): `\mathcal{Q}` is nonempty iff `μ ∈ [0, 1]^n`, `Σ` is symmetric,
and the bordered matrix `[[1, μᵀ], [μ, Σ]]` is positive semidefinite. -/
theorem delageYe_nonempty_iff (n : ℕ) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    (delageYeAmbiguitySetQ n (unitBox n) μ Sigma).Nonempty ↔
      μ ∈ unitBox n ∧ Sigma.IsSymm ∧ (borderedMatrix μ Sigma).PosSemidef := by
  constructor
  · rintro ⟨ℙ, hprob, hnull, hmean, hpsd⟩
    have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ := fun i ↦
      integrable_of_continuous_of_unitBox_null hnull (continuous_apply i)
    have hint2 : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ℙ := fun i j ↦
      integrable_of_continuous_of_unitBox_null hnull ((continuous_apply i).mul (continuous_apply j))
    have hμ_box : μ ∈ unitBox n := by
      rw [mem_unitBox_iff]
      intro i
      refine ⟨?_, ?_⟩
      · rw [← hmean i]
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_iff.mpr hnull] with ξ hξ
        exact (mem_unitBox_iff.mp hξ i).1
      · rw [← hmean i]
        have hle : ∫ ξ, ξ i ∂ℙ ≤ ∫ _ : Fin n → ℝ, (1 : ℝ) ∂ℙ := by
          refine integral_mono_ae (hint1 i) (integrable_const 1) ?_
          filter_upwards [ae_iff.mpr hnull] with ξ hξ
          exact (mem_unitBox_iff.mp hξ i).2
        simpa using hle
    let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂ℙ
    have hM₂_symm : M₂.IsSymm := by
      ext i j
      simp only [M₂, Matrix.transpose_apply, Matrix.of_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm _ _)
    have hSigma_symm : Sigma.IsSymm := by
      have hsub_symm : (Sigma - M₂).IsSymm := hpsd.isHermitian
      have heq : Sigma = (Sigma - M₂) + M₂ := (sub_add_cancel Sigma M₂).symm
      rw [heq]
      exact hsub_symm.add hM₂_symm
    have hM₂_sub_psd : (M₂ - Matrix.vecMulVec μ μ).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
          Matrix.vecMulVec_apply]
        rw [hM₂_symm.apply i j, mul_comm (μ j) (μ i)]
      · set s : ℝ := ∑ i : Fin n, v i * μ i
        have hint_sq : Integrable (fun ξ : Fin n → ℝ ↦ ((∑ i : Fin n, v i * ξ i) - s) ^ 2) ℙ :=
          integrable_of_continuous_of_unitBox_null hnull (by fun_prop)
        have h_exp : (fun ξ : Fin n → ℝ ↦ ((∑ i : Fin n, v i * ξ i) - s) ^ 2) =
            fun ξ ↦ (∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (ξ i * ξ j)) -
              (2 * s) * (∑ i : Fin n, v i * ξ i) + s ^ 2 := by
          ext ξ
          have hsq : (∑ i : Fin n, v i * ξ i) ^ 2 =
              ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (ξ i * ξ j) := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          linarith [show ((∑ i : Fin n, v i * ξ i) - s) ^ 2 =
            (∑ i : Fin n, v i * ξ i) ^ 2 - 2 * s * (∑ i : Fin n, v i * ξ i) + s ^ 2 by ring]
        have hint_q : Integrable (fun ξ : Fin n → ℝ ↦
            ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (ξ i * ξ j)) ℙ :=
          integrable_finset_sum_eq _ fun i _ ↦ integrable_finset_sum_eq _ fun j _ ↦
            (hint2 i j).const_mul _
        have hint_l : Integrable (fun ξ : Fin n → ℝ ↦ (2 * s) * (∑ i : Fin n, v i * ξ i)) ℙ :=
          (integrable_finset_sum_eq _ fun i _ ↦ (hint1 i).const_mul _).const_mul _
        have hint_val : ∫ ξ, ((∑ i : Fin n, v i * ξ i) - s) ^ 2 ∂ℙ =
            (∑ i : Fin n, ∑ j : Fin n, v i * v j * M₂ i j) - s ^ 2 := by
          have h0 : ∫ ξ, ((∑ i : Fin n, v i * ξ i) - s) ^ 2 ∂ℙ =
              ∫ ξ, ((∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (ξ i * ξ j)) -
                (2 * s) * (∑ i : Fin n, v i * ξ i) + s ^ 2) ∂ℙ :=
            congrArg (fun g : (Fin n → ℝ) → ℝ ↦ ∫ ξ, g ξ ∂ℙ) h_exp
          have h1 := integral_add (hint_q.sub hint_l) (integrable_const (s ^ 2))
          have h2 := integral_sub hint_q hint_l
          dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
          rw [h0, h1, h2, integral_const_mul,
            integral_finset_sum_eq Finset.univ fun i _ ↦
              integrable_finset_sum_eq Finset.univ fun j _ ↦
                (hint2 i j).const_mul (v i * v j),
            integral_finset_sum_eq Finset.univ fun i _ ↦ (hint1 i).const_mul (v i)]
          simp_rw [integral_finset_sum_eq Finset.univ fun j _ ↦ (hint2 _ j).const_mul (v _ * v j)]
          have hq_val : (∑ i : Fin n, ∑ j : Fin n, ∫ ξ, (v i * v j) * (ξ i * ξ j) ∂ℙ) =
              ∑ i : Fin n, ∑ j : Fin n, v i * v j * M₂ i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul]
            rfl
          have hl_val : (∑ i : Fin n, ∫ ξ, v i * ξ i ∂ℙ) = s := by
            dsimp [s]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul, hmean i]
          rw [hq_val, hl_val]
          simp only [integral_const, probReal_univ, one_smul]
          ring
        have hquad_eq : star v ⬝ᵥ ((M₂ - Matrix.vecMulVec μ μ) *ᵥ v) =
            (∑ i : Fin n, ∑ j : Fin n, v i * v j * M₂ i j) - s ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply,
            Matrix.vecMulVec_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          have h1 : (∑ i : Fin n, ∑ j : Fin n, v i * (M₂ i j * v j)) =
              ∑ i : Fin n, ∑ j : Fin n, v i * v j * M₂ i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : (∑ i : Fin n, ∑ j : Fin n, v i * (μ i * μ j * v j)) = s ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [s]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, h2]
        rw [hquad_eq, ← hint_val]
        exact integral_nonneg fun ξ ↦ sq_nonneg _
    have hsub_vec : (Sigma - Matrix.vecMulVec μ μ).PosSemidef := by
      have heq : Sigma - Matrix.vecMulVec μ μ = (Sigma - M₂) + (M₂ - Matrix.vecMulVec μ μ) := by
        ext i j; simp
      rw [heq]
      exact hpsd.add hM₂_sub_psd
    exact ⟨hμ_box, hSigma_symm, borderedMatrix_posSemidef_iff_sub_vecMulVec.mpr hsub_vec⟩
  · rintro ⟨hμ_box, _, hbord⟩
    refine ⟨Measure.dirac μ, inferInstance, by simp [hμ_box], fun i ↦ integral_dirac _ _, ?_⟩
    have hmat : (Matrix.of fun i j : Fin n ↦ ∫ ξ, ξ i * ξ j ∂(Measure.dirac μ)) =
        Matrix.vecMulVec μ μ := by
      ext i j
      simp [integral_dirac, Matrix.vecMulVec_apply]
    rw [hmat]
    exact borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hbord

/-- Inner worst-case expected piecewise-quadratic cost over the Delage–Ye ambiguity set
`\mathcal{Q}` (`Section 3.3`). -/
noncomputable def delageYeInnerWorstCase {n K : ℕ} (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) : ℝ :=
  sSup ((fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ) ''
    delageYeAmbiguitySetQ n (unitBox n) μ Sigma)

theorem delageYeInnerWorstCase_def {n K : ℕ} (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    delageYeInnerWorstCase μ Sigma A b c =
      sSup ((fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ) ''
        delageYeAmbiguitySetQ n (unitBox n) μ Sigma) :=
  rfl

/-- Block LMI slack matrix for the `k`-th piece in the Delage–Ye SDP.
-/
noncomputable def delageYeBlockMatrix {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ)
    (z w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c : ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ y₀ - (∑ i, z i) - c)
    (Matrix.replicateRow Unit fun j ↦ (y j + z j - w j - b j) / 2)
    (Matrix.replicateCol Unit fun i ↦ (y i + z i - w i - b i) / 2)
    (Y - A)

/-- Feasible set of the inner Delage–Ye SDP. -/
def delageYeInnerSDPSet (n K : ℕ) (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) :
    Set ((ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ×
      (Fin K → Fin n → ℝ) × (Fin K → Fin n → ℝ)) :=
  {p | p.1.2.2.IsSymm ∧ p.1.2.2.PosSemidef ∧
    (∀ k i, 0 ≤ p.2.1 k i) ∧ (∀ k i, 0 ≤ p.2.2 k i) ∧
    (∀ k, (delageYeBlockMatrix p.1.1 p.1.2.1 p.1.2.2 (p.2.1 k) (p.2.2 k)
      (A k) (b k) (c k)).PosSemidef)}

/-- Optimal value of the inner Delage–Ye SDP. -/
noncomputable def delageYeInnerSDPOptVal (n K : ℕ) (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ) : ℝ :=
  sInf ((fun p : (ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ×
    (Fin K → Fin n → ℝ) × (Fin K → Fin n → ℝ) ↦
      p.1.1 + μ ⬝ᵥ p.1.2.1 + frobInner Sigma p.1.2.2) '' delageYeInnerSDPSet n K A b c)

private lemma quadFun_le_of_delageYeBlockMatrix_posSemidef {n : ℕ}
    {y₀ : ℝ} {y z w : Fin n → ℝ} {Y A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {c : ℝ}
    (hz_nn : ∀ i, 0 ≤ z i) (hw_nn : ∀ i, 0 ≤ w i)
    (hB_psd : (delageYeBlockMatrix y₀ y Y z w A b c).PosSemidef)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ unitBox n) :
    quadFun A b c ξ ≤ quadFun Y y y₀ ξ := by
  let v : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) ξ
  have hquad : 0 ≤ 1 * ((y₀ - (∑ i, z i) - c) * 1 +
      ∑ j : Fin n, (y j + z j - w j - b j) / 2 * ξ j) +
      ∑ i : Fin n, ξ i * ((y i + z i - w i - b i) / 2 * 1 +
        ∑ j : Fin n, (Y - A) i j * ξ j) := by
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
      delageYeBlockMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply] using
      hB_psd.dotProduct_mulVec_nonneg v
  rw [quadFun_apply_sum, quadFun_apply_sum]
  have hq_exp : (∑ i : Fin n, ξ i * ∑ j : Fin n, (Y - A) i j * ξ j) =
      (∑ i : Fin n, ∑ j : Fin n, Y i j * ξ i * ξ j) -
      (∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    ring
  have hl1_exp : (∑ j : Fin n, (y j + z j - w j - b j) / 2 * ξ j) =
      (1 / 2 : ℝ) * (∑ j : Fin n, y j * ξ j) +
      (1 / 2 : ℝ) * (∑ j : Fin n, z j * ξ j) -
      (1 / 2 : ℝ) * (∑ j : Fin n, w j * ξ j) -
      (1 / 2 : ℝ) * (∑ j : Fin n, b j * ξ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hl2_exp : (∑ i : Fin n, ξ i * ((y i + z i - w i - b i) / 2 * 1)) =
      (1 / 2 : ℝ) * (∑ i : Fin n, y i * ξ i) +
      (1 / 2 : ℝ) * (∑ i : Fin n, z i * ξ i) -
      (1 / 2 : ℝ) * (∑ i : Fin n, w i * ξ i) -
      (1 / 2 : ℝ) * (∑ i : Fin n, b i * ξ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplit : (∑ i : Fin n, ξ i * ((y i + z i - w i - b i) / 2 * 1 +
      ∑ j : Fin n, (Y - A) i j * ξ j)) =
      (∑ i : Fin n, ξ i * ((y i + z i - w i - b i) / 2 * 1)) +
      (∑ i : Fin n, ξ i * ∑ j : Fin n, (Y - A) i j * ξ j) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hzw_nonneg : 0 ≤ ∑ i : Fin n, (z i * (1 - ξ i) + w i * ξ i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hxi := mem_unitBox_iff.mp hξ i
    exact add_nonneg (mul_nonneg (hz_nn i) (by linarith)) (mul_nonneg (hw_nn i) hxi.1)
  simp only [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hzw_nonneg
  rw [hsplit, hq_exp, hl1_exp, hl2_exp] at hquad
  linarith

private lemma max_zero_sub_max_neg_zero_sub (r : ℝ) :
    max r 0 - max (-r) 0 - r = 0 := by
  rcases le_total 0 r with h | h
  · have h1 : max r 0 = r := max_eq_left h
    have h2 : max (-r) 0 = 0 := max_eq_right (neg_nonpos.mpr h)
    linarith
  · have h1 : max r 0 = 0 := max_eq_right h
    have h2 : max (-r) 0 = -r := max_eq_left (neg_nonneg.mpr h)
    linarith

private lemma delageYeInnerSDPSet_nonempty {n K : ℕ}
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hA_nsd : ∀ k, (-A k).PosSemidef) :
    (delageYeInnerSDPSet n K A b c).Nonempty := by
  let z : Fin K → Fin n → ℝ := fun k i ↦ max (b k i) 0
  let w : Fin K → Fin n → ℝ := fun k i ↦ max (-b k i) 0
  let term : Fin K → ℝ := fun k ↦ (∑ i : Fin n, z k i) + |c k| + 1
  let y₀ : ℝ := ∑ k : Fin K, term k
  refine ⟨((y₀, 0, 0), z, w), Matrix.isSymm_zero, Matrix.PosSemidef.zero,
    fun k i ↦ le_max_right _ _, fun k i ↦ le_max_right _ _, fun k ↦ ?_⟩
  have hzw : ∀ j, z k j - w k j - b k j = 0 := fun j ↦ max_zero_sub_max_neg_zero_sub (b k j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j
    · simp [delageYeBlockMatrix]
    · simp [delageYeBlockMatrix, hzw]
    · simp [delageYeBlockMatrix, hzw]
    · simp only [Matrix.conjTranspose_apply, star_trivial, delageYeBlockMatrix,
        Matrix.fromBlocks_apply₂₂, zero_sub]
      have hsym := (hA_nsd k).isHermitian.apply i j
      simpa only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply] using hsym
  · have hdiag_nn : 0 ≤ y₀ - (∑ i : Fin n, z k i) - c k := by
      have hterm : term k ≤ y₀ :=
        Finset.single_le_sum (f := term) (fun j _ ↦ by
          have : 0 ≤ ∑ i : Fin n, z k i := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
          dsimp [term]; positivity) (Finset.mem_univ k)
      have hc_le : c k ≤ |c k| := le_abs_self (c k)
      set s : ℝ := ∑ i : Fin n, z k i
      have hterm_s : s + |c k| + 1 ≤ y₀ := hterm
      have h0_s : (0 : ℝ) ≤ s + |c k| + 1 - s - c k := by linarith
      exact h0_s.trans (sub_le_sub_right (sub_le_sub_right hterm_s s) (c k))
    have hsub_quad : 0 ≤ star (fun i ↦ v (Sum.inr i)) ⬝ᵥ
        ((-A k) *ᵥ (fun i ↦ v (Sum.inr i))) :=
      (hA_nsd k).dotProduct_mulVec_nonneg (fun i ↦ v (Sum.inr i))
    have hcalc : star v ⬝ᵥ
        (delageYeBlockMatrix y₀ 0 0 (z k) (w k) (A k) (b k) (c k) *ᵥ v) =
        (y₀ - (∑ i : Fin n, z k i) - c k) * v (Sum.inl ()) ^ 2 +
          star (fun i ↦ v (Sum.inr i)) ⬝ᵥ ((-A k) *ᵥ (fun i ↦ v (Sum.inr i))) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, delageYeBlockMatrix,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply, Matrix.neg_apply, Pi.zero_apply,
        zero_add, hzw, zero_div, zero_mul, Finset.sum_const_zero, add_zero, zero_sub]
      ring
    rw [hcalc]
    exact add_nonneg (mul_nonneg hdiag_nn (sq_nonneg _)) hsub_quad

/-- Weak duality for the Delage–Ye SDP when every `A_k` is negative
semidefinite (`(-A_k).PosSemidef`). -/
theorem delageYe_dro_weak_duality {n K : ℕ} (hK : 1 ≤ K)
    (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (b : Fin K → Fin n → ℝ) (c : Fin K → ℝ)
    (hA_nsd : ∀ k, (-A k).PosSemidef)
    (hQ : (delageYeAmbiguitySetQ n (unitBox n) μ Sigma).Nonempty) :
    delageYeInnerWorstCase μ Sigma A b c ≤ delageYeInnerSDPOptVal n K μ Sigma A b c := by
  have hD := delageYeInnerSDPSet_nonempty A b c hA_nsd
  refine csSup_le (Set.Nonempty.image _ hQ) ?_
  rintro _ ⟨ℙ, hℙ, rfl⟩
  refine le_csInf (Set.Nonempty.image _ hD) ?_
  rintro _ ⟨⟨⟨y₀, y, Y⟩, z, w⟩, ⟨hY_symm, hY_psd, hz_nn, hw_nn, hB_psd⟩, rfl⟩
  obtain ⟨hprob, hnull, hmean, hSigma_sub_psd⟩ := hℙ
  have hint_lhs := integrable_of_continuous_of_unitBox_null hnull
    (continuous_piecewiseQuadCost A b c)
  have hint_rhs := integrable_of_continuous_of_unitBox_null hnull (continuous_quadFun Y y y₀)
  have hae : ∀ᵐ ξ ∂ℙ, piecewiseQuadCost A b c ξ ≤ quadFun Y y y₀ ξ := by
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    rw [piecewiseQuadCost_le_iff hK]
    intro k
    exact quadFun_le_of_delageYeBlockMatrix_posSemidef (hz_nn k) (hw_nn k) (hB_psd k) hξ
  let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂ℙ
  have hM₂_symm : M₂.IsSymm := by
    ext i j
    simp only [M₂, Matrix.transpose_apply, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm _ _)
  have hSigma_symm : Sigma.IsSymm := by
    have heq : Sigma = (Sigma - M₂) + M₂ := (sub_add_cancel Sigma M₂).symm
    rw [heq]
    exact hSigma_sub_psd.isHermitian.add hM₂_symm
  have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ := fun i ↦
    integrable_of_continuous_of_unitBox_null hnull (continuous_apply i)
  have hint2 : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ℙ := fun i j ↦
    integrable_of_continuous_of_unitBox_null hnull ((continuous_apply i).mul (continuous_apply j))
  have hint_quad : ∫ ξ, quadFun Y y y₀ ξ ∂ℙ = y₀ + μ ⬝ᵥ y + frobInner M₂ Y := by
    have hquad_eq : quadFun Y y y₀ = fun ξ ↦
        (∑ i : Fin n, ∑ j : Fin n, Y i j * (ξ i * ξ j)) + (∑ i : Fin n, y i * ξ i) + y₀ :=
      funext fun ξ ↦ by
        rw [quadFun_apply_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h0 : ∫ ξ, quadFun Y y y₀ ξ ∂ℙ =
        ∫ ξ, ((∑ i : Fin n, ∑ j : Fin n, Y i j * (ξ i * ξ j)) +
          (∑ i : Fin n, y i * ξ i) + y₀) ∂ℙ :=
      congrArg (fun g : (Fin n → ℝ) → ℝ ↦ ∫ ξ, g ξ ∂ℙ) hquad_eq
    have h1 := integral_add
      ((integrable_finset_sum_eq Finset.univ fun i _ ↦
        integrable_finset_sum_eq Finset.univ fun j _ ↦ (hint2 i j).const_mul (Y i j)).add
        (integrable_finset_sum_eq Finset.univ fun i _ ↦ (hint1 i).const_mul (y i)))
      (integrable_const y₀)
    have h2 := integral_add
      (integrable_finset_sum_eq Finset.univ fun i _ ↦
        integrable_finset_sum_eq Finset.univ fun j _ ↦ (hint2 i j).const_mul (Y i j))
      (integrable_finset_sum_eq Finset.univ fun i _ ↦ (hint1 i).const_mul (y i))
    dsimp only [Pi.add_apply] at h1 h2
    rw [h0, h1, h2,
      integral_finset_sum_eq Finset.univ fun i _ ↦
        integrable_finset_sum_eq Finset.univ fun j _ ↦ (hint2 i j).const_mul (Y i j),
      integral_finset_sum_eq Finset.univ fun i _ ↦ (hint1 i).const_mul (y i)]
    simp_rw [integral_finset_sum_eq Finset.univ fun j _ ↦ (hint2 _ j).const_mul (Y _ j)]
    have hsum2 : (∑ i : Fin n, ∑ j : Fin n, ∫ ξ, Y i j * (ξ i * ξ j) ∂ℙ) = frobInner M₂ Y := by
      rw [frobInner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, mul_comm]
      rfl
    have hsum1 : (∑ i : Fin n, ∫ ξ, y i * ξ i ∂ℙ) = μ ⬝ᵥ y := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, hmean i, mul_comm]
    have hconst : (∫ _ : Fin n → ℝ, y₀ ∂ℙ) = y₀ := by simp [integral_const]
    linarith
  have hfrob_le : frobInner M₂ Y ≤ frobInner Sigma Y := by
    have htr_nn : 0 ≤ ((Sigma - M₂) * Y).trace :=
      ((hSigma_symm.sub hM₂_symm).posSemidef_iff_forall_trace_mul_nonneg.mp hSigma_sub_psd) Y hY_psd
    rw [← frobInner_symm_left (hSigma_symm.sub hM₂_symm)] at htr_nn
    have hsub_frob : frobInner (Sigma - M₂) Y = frobInner Sigma Y - frobInner M₂ Y := by
      simp only [frobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linarith
  calc ∫ ξ, piecewiseQuadCost A b c ξ ∂ℙ
      ≤ ∫ ξ, quadFun Y y y₀ ξ ∂ℙ := integral_mono_ae hint_lhs hint_rhs hae
    _ = y₀ + μ ⬝ᵥ y + frobInner M₂ Y := hint_quad
    _ ≤ y₀ + μ ⬝ᵥ y + frobInner Sigma Y := by linarith

/-- Explicit `2 × 2` example (`Section 3.3`) showing that `\mathcal{P}` can be nonempty even
when `Σ` is not positive semidefinite (in contrast to `\mathcal{Q}`): `μ = (1/2, 1/2)` and
`Σ = [[1/2, -1], [-1, 1/2]]` are realized by `(1/2) δ_{(0,1)} + (1/2) δ_{(1,0)}`. -/
theorem exists_nonPosSemidef_ambiguitySetP_nonempty :
    ∃ (μ : Fin 2 → ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma.IsSymm ∧ ¬ Sigma.PosSemidef ∧ (ambiguitySetP 2 μ Sigma).Nonempty := by
  let μ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else -1
  let x₀ : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1
  let x₁ : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  let ℙ : Measure (Fin 2 → ℝ) :=
    (1 / 2 : ENNReal) • Measure.dirac x₀ + (1 / 2 : ENNReal) • Measure.dirac x₁
  have hSigma_symm : Sigma.IsSymm := by
    ext i j
    simp only [Sigma, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  have hSigma_not_psd : ¬ Sigma.PosSemidef := by
    intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ (1 : ℝ))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Sigma, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero] at hq
    norm_num at hq
  have hx₀_box : x₀ ∈ unitBox 2 := by
    rw [mem_unitBox_iff]
    intro i; fin_cases i <;> simp [x₀]
  have hx₁_box : x₁ ∈ unitBox 2 := by
    rw [mem_unitBox_iff]
    intro i; fin_cases i <;> simp [x₁]
  have hprob : IsProbabilityMeasure ℙ := ⟨by
    simp only [ℙ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hnull : ℙ (unitBox 2)ᶜ = 0 := by
    simp [ℙ, hx₀_box, hx₁_box]
  have hint_eval : ∀ g : (Fin 2 → ℝ) → ℝ,
      ∫ ξ, g ξ ∂ℙ = (1 / 2 : ℝ) * g x₀ + (1 / 2 : ℝ) * g x₁ := by
    intro g
    have hfin1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac x₀) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac x₁) := ⟨by simp⟩
    have hint1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac x₀) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    have hint2 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac x₁) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    dsimp [ℙ]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  refine ⟨μ, Sigma, hSigma_symm, hSigma_not_psd,
    ℙ, hprob, hnull, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [hint_eval]
    fin_cases i <;> simp [x₀, x₁, μ]
  · rw [hint_eval]
    fin_cases i <;> simp [x₀, x₁, Sigma]
  · rw [hint_eval]
    fin_cases i <;> fin_cases j <;> simp [x₀, x₁, Sigma]

end DelageYeComparison

end Papers.arxiv_2504_03996
