module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marino Kühne, Panagiotis D. Grontas, Giulia
   De Pasquale, Giuseppe Belgioioso, Florian Dörfler, John Lygeros, "Optimizing Social Network
   Interventions via Hypergradient-Based Recommender System Design", arXiv:2502.12973 (v1),
   https://arxiv.org/abs/2502.12973. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12973.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Case Studies and Network Administrator Dynamics (`NAD`)

This module formalizes Section 4.1, Section 4.3, and Appendix 6.7 of Kühne et al., *Optimizing
Social Network Interventions via Hypergradient-Based Recommender System Design*
(`arXiv:2502.12973v1`).

## Main definitions and results

* `Papers.«arxiv-2502.12973».polarizationObj`,
  `Papers.«arxiv-2502.12973».isSmoothObjective_polarizationObj`,
  `Papers.«arxiv-2502.12973».newsAgencyConstraintSet`,
  `Papers.«arxiv-2502.12973».isAdmissibleConstraintSet_newsAgency`,
  `Papers.«arxiv-2502.12973».eqOpinionReduced_newsAgency_eq_zero`: Section 4.1 news-agency
  polarization minimization problem (12), verification of Assumptions 2.2–2.3, and equilibrium
  neutrality preservation $y^\star_\zeta(w) = 0$.
* `Papers.«arxiv-2502.12973».disagreementObj`,
  `Papers.«arxiv-2502.12973».empiricalPolarization`,
  `Papers.«arxiv-2502.12973».frobNormSq`,
  `Papers.«arxiv-2502.12973».isSmoothObjective_disagreementObj`,
  `Papers.«arxiv-2502.12973».frobConstraintSet`,
  `Papers.«arxiv-2502.12973».frobDegreeConstraintSet`,
  `Papers.«arxiv-2502.12973».isAdmissibleConstraintSet_frob`,
  `Papers.«arxiv-2502.12973».isAdmissibleConstraintSet_frobDegree`,
  `Papers.«arxiv-2502.12973».IsNadStep`, `Papers.«arxiv-2502.12973».IsNadOrbit`: Section 4.3 and
  Appendix 6.7 disagreement minimization problem (13)–(14) and Network Administrator Dynamics
  (`NAD`, Algorithm 2).
-/

namespace Papers.arxiv_2502_12973

open Matrix Finset
open scoped BigOperators ContDiff

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

public section

section NewsAgencyProblem

/-- Polarization objective $\varphi(w, y) = \frac{1}{n} \sum_{i=1}^n y_i^2$ from Section 2.2 and
Equation (12). -/
@[expose] noncomputable def polarizationObj (n : ℕ) (_w : OffDiag n → ℝ) (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, y i ^ 2

theorem polarizationObj_def (n : ℕ) (w : OffDiag n → ℝ) (y : Fin n → ℝ) :
    polarizationObj n w y = (1 / (n : ℝ)) * ∑ i : Fin n, y i ^ 2 :=
  rfl

/-- Smoothness ($C^\omega$, hence $C^1$) of `polarizationObj n` (Assumption 2.2). -/
theorem isSmoothObjective_polarizationObj (n : ℕ) :
    IsSmoothObjective (polarizationObj n) := by
  rw [isSmoothObjective_iff]
  have hfn : Function.uncurry (polarizationObj n) =
      fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => (1 / (n : ℝ)) * ∑ i : Fin n, p.2 i ^ 2 := by
    ext ⟨w, y⟩; rfl
  rw [hfn]
  refine (contDiff_const.mul (ContDiff.sum fun i _ => ?_)).of_le le_top
  have hyi : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_snd
  exact hyi.pow 2

/-- Constraint set $\mathcal{W}_{\mathrm{news}}$ of the news-agency intervention problem (12):
nonnegative edge weights, existing weights unrelated to $\zeta$ fixed to $w^{(0)}$, zero outgoing
weights from $\zeta$, and advertising budget $\sum_{i \neq \zeta} w_{i\zeta} \le b$. -/
@[expose] def newsAgencyConstraintSet (n : ℕ) (ζ : Fin n) (w₀ : OffDiag n → ℝ) (b : ℝ) :
    Set (OffDiag n → ℝ) :=
  {w | w ∈ reducedWeightDomain n ∧
    (∀ e : OffDiag n, e.1.1 ≠ ζ → e.1.2 ≠ ζ → w e = w₀ e) ∧
    (∀ e : OffDiag n, e.1.1 = ζ → w e = 0) ∧
    (∑ i ∈ Finset.univ.erase ζ, embedWeights w i ζ) ≤ b}

@[simp, grind =]
theorem mem_newsAgencyConstraintSet_iff {n : ℕ} {ζ : Fin n} {w₀ : OffDiag n → ℝ} {b : ℝ}
    {w : OffDiag n → ℝ} :
    w ∈ newsAgencyConstraintSet n ζ w₀ b ↔
      w ∈ reducedWeightDomain n ∧
        (∀ e : OffDiag n, e.1.1 ≠ ζ → e.1.2 ≠ ζ → w e = w₀ e) ∧
        (∀ e : OffDiag n, e.1.1 = ζ → w e = 0) ∧
        (∑ i ∈ Finset.univ.erase ζ, embedWeights w i ζ) ≤ b :=
  Iff.rfl

theorem initial_mem_newsAgencyConstraintSet {n : ℕ} {ζ : Fin n} {w₀ : OffDiag n → ℝ} {b : ℝ}
    (hw₀ : w₀ ∈ reducedWeightDomain n) (hout : ∀ e : OffDiag n, e.1.1 = ζ → w₀ e = 0)
    (hb : ∑ i ∈ Finset.univ.erase ζ, embedWeights w₀ i ζ ≤ b) :
    w₀ ∈ newsAgencyConstraintSet n ζ w₀ b :=
  ⟨hw₀, fun _ _ _ => rfl, hout, hb⟩

/-- **Admissibility (Assumption 2.3)** of the news-agency constraint set (12). -/
theorem isAdmissibleConstraintSet_newsAgency {n : ℕ} (ζ : Fin n) {w₀ : OffDiag n → ℝ} {b : ℝ}
    (hw₀ : w₀ ∈ reducedWeightDomain n) (hout : ∀ e : OffDiag n, e.1.1 = ζ → w₀ e = 0)
    (hb : ∑ i ∈ Finset.univ.erase ζ, embedWeights w₀ i ζ ≤ b) :
    IsAdmissibleConstraintSet n (newsAgencyConstraintSet n ζ w₀ b) := by
  refine ⟨⟨w₀, initial_mem_newsAgencyConstraintSet hw₀ hout hb⟩, ?_, ?_, fun _ hw => hw.1⟩
  · have hclosed_fixed : IsClosed
        {w : OffDiag n → ℝ | ∀ e : OffDiag n, e.1.1 ≠ ζ → e.1.2 ≠ ζ → w e = w₀ e} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun e => ?_
      by_cases h1 : e.1.1 ≠ ζ
      · by_cases h2 : e.1.2 ≠ ζ
        · have htrue : {w : OffDiag n → ℝ | e.1.1 ≠ ζ → e.1.2 ≠ ζ → w e = w₀ e} =
              {w | w e = w₀ e} :=
            Set.ext fun _ => ⟨fun h => h h1 h2, fun h _ _ => h⟩
          rw [htrue]
          exact isClosed_eq (continuous_apply e) continuous_const
        · have hfalse : {w : OffDiag n → ℝ | e.1.1 ≠ ζ → e.1.2 ≠ ζ → w e = w₀ e} = Set.univ :=
            Set.ext fun _ => ⟨fun _ => trivial, fun _ _ h => absurd h h2⟩
          rw [hfalse]
          exact isClosed_univ
      · have hfalse : {w : OffDiag n → ℝ | e.1.1 ≠ ζ → e.1.2 ≠ ζ → w e = w₀ e} = Set.univ :=
          Set.ext fun _ => ⟨fun _ => trivial, fun _ h => absurd h h1⟩
        rw [hfalse]
        exact isClosed_univ
    have hclosed_out : IsClosed {w : OffDiag n → ℝ | ∀ e : OffDiag n, e.1.1 = ζ → w e = 0} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun e => ?_
      by_cases h1 : e.1.1 = ζ
      · have htrue : {w : OffDiag n → ℝ | e.1.1 = ζ → w e = 0} = {w | w e = 0} :=
          Set.ext fun _ => ⟨fun h => h h1, fun h _ => h⟩
        rw [htrue]
        exact isClosed_eq (continuous_apply e) continuous_const
      · have hfalse : {w : OffDiag n → ℝ | e.1.1 = ζ → w e = 0} = Set.univ :=
          Set.ext fun _ => ⟨fun _ => trivial, fun _ h => absurd h h1⟩
        rw [hfalse]
        exact isClosed_univ
    have hclosed_bud : IsClosed
        {w : OffDiag n → ℝ | (∑ i ∈ Finset.univ.erase ζ, embedWeights w i ζ) ≤ b} := by
      have hcont : Continuous fun w : OffDiag n → ℝ =>
          ∑ i ∈ Finset.univ.erase ζ, embedWeights w i ζ := by
        refine continuous_sum _ fun i hi => ?_
        have hne : i ≠ ζ := Finset.ne_of_mem_erase hi
        have heq : (fun w : OffDiag n → ℝ => embedWeights w i ζ) = fun w => w ⟨(i, ζ), hne⟩ := by
          ext w; exact embedWeights_apply_ne w hne
        rw [heq]
        exact continuous_apply _
      exact isClosed_le hcont continuous_const
    exact (isClosed_reducedWeightDomain n).inter
      (hclosed_fixed.inter (hclosed_out.inter hclosed_bud))
  · intro w₁ hw₁ w₂ hw₂ a b' ha hb' hab
    refine ⟨convex_reducedWeightDomain n hw₁.1 hw₂.1 ha hb' hab, ?_, ?_, ?_⟩
    · intro e h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.1 e h1 h2, hw₂.2.1 e h1 h2]
      calc
        a * w₀ e + b' * w₀ e = (a + b') * w₀ e := by ring
        _ = w₀ e := by rw [hab, one_mul]
    · intro e h1
      simp [hw₁.2.2.1 e h1, hw₂.2.2.1 e h1]
    · have hsum : (∑ i ∈ Finset.univ.erase ζ, embedWeights (a • w₁ + b' • w₂) i ζ) =
          a * (∑ i ∈ Finset.univ.erase ζ, embedWeights w₁ i ζ) +
            b' * (∑ i ∈ Finset.univ.erase ζ, embedWeights w₂ i ζ) := by
        simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      set s₁ := ∑ i ∈ Finset.univ.erase ζ, embedWeights w₁ i ζ
      set s₂ := ∑ i ∈ Finset.univ.erase ζ, embedWeights w₂ i ζ
      have hs₁ : s₁ ≤ b := hw₁.2.2.2
      have hs₂ : s₂ ≤ b := hw₂.2.2.2
      calc
        a * s₁ + b' * s₂ ≤ a * b + b' * b :=
          add_le_add (mul_le_mul_of_nonneg_left hs₁ ha) (mul_le_mul_of_nonneg_left hs₂ hb')
        _ = (a + b') * b := by ring
        _ = b := by rw [hab, one_mul]

/-- **Neutrality Preservation (Section 4.1)**: because the news agency $\zeta$ has neutral
internal prejudice $s_\zeta = 0$ and no outgoing influence edges ($w_{\zeta j} = 0$), its
equilibrium external opinion remains strictly neutral: $y^\star_\zeta(w) = 0$. -/
theorem eqOpinionReduced_newsAgency_eq_zero {n : ℕ} {ζ : Fin n} {w₀ : OffDiag n → ℝ} {b : ℝ}
    {w : OffDiag n → ℝ} (hw : w ∈ newsAgencyConstraintSet n ζ w₀ b) {s : Fin n → ℝ}
    (hs : s ζ = 0) :
    eqOpinionReduced w s ζ = 0 := by
  have hsys := congr_fun (fjMatrixReduced_mulVec_eqOpinionReduced hw.1 s) ζ
  rw [fjMatrixReduced_def,
    fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag w)] at hsys
  have hrow0 : ∀ j : Fin n, embedWeights w ζ j = 0 := by
    intro j
    by_cases h : ζ = j
    · subst h; exact embedWeights_apply_diag w ζ
    · rw [embedWeights_apply_ne w h]
      exact hw.2.2.1 ⟨(ζ, j), h⟩ rfl
  simp only [hrow0, Finset.sum_const_zero, add_zero, one_mul, zero_mul, sub_zero] at hsys
  rw [hsys, hs]

end NewsAgencyProblem

section DisagreementAndNAD

/-- Network disagreement metric
$D(w, y) = \frac{1}{2} \sum_{i=1}^n \sum_{j=1}^n w_{ij} (y_i - y_j)^2$
from Section 4.3 and Equation (14). -/
@[expose] noncomputable def disagreementObj {n : ℕ} (w : OffDiag n → ℝ) (y : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, embedWeights w i j * (y i - y j) ^ 2

theorem disagreementObj_def {n : ℕ} (w : OffDiag n → ℝ) (y : Fin n → ℝ) :
    disagreementObj w y =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, embedWeights w i j * (y i - y j) ^ 2 :=
  rfl

/-- Empirical polarization metric $P(y) = \sum_{i=1}^n (y_i - \frac{1}{n} \sum_{j=1}^n y_j)^2$
from Section 4.3.1. -/
@[expose] noncomputable def empiricalPolarization {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)) ^ 2

theorem empiricalPolarization_def {n : ℕ} (y : Fin n → ℝ) :
    empiricalPolarization y = ∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)) ^ 2 :=
  rfl

/-- Squared Frobenius norm $\lVert W \rVert_F^2 = \sum_{i, j} W_{ij}^2$ from Section 1 and
Equation (13b). -/
@[expose] def frobNormSq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2

theorem frobNormSq_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq W = ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 :=
  rfl

theorem frobNormSq_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq W :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Smoothness ($C^\omega$, hence $C^1$) of `disagreementObj` (Assumption 2.2). -/
theorem isSmoothObjective_disagreementObj (n : ℕ) :
    IsSmoothObjective (disagreementObj (n := n)) := by
  rw [isSmoothObjective_iff]
  have hfn : Function.uncurry (disagreementObj (n := n)) =
      fun p : (OffDiag n → ℝ) × (Fin n → ℝ) =>
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, embedWeights p.1 i j * (p.2 i - p.2 j) ^ 2 := by
    ext ⟨w, y⟩; rfl
  rw [hfn]
  refine (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)).of_le le_top
  have hyi : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_snd
  have hyj : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => p.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) j).comp contDiff_snd
  by_cases hij : i = j
  · subst hij
    simp only [embedWeights_apply_diag, zero_mul]
    exact contDiff_const
  · simp only [embedWeights_apply_ne _ hij]
    have hw : ContDiff ℝ ω (fun p : (OffDiag n → ℝ) × (Fin n → ℝ) => p.1 ⟨(i, j), hij⟩) :=
      (contDiff_apply ℝ (fun _ : OffDiag n => ℝ) _).comp contDiff_fst
    exact hw.mul ((hyi.sub hyj).pow 2)

/-- Frobenius-ball constraint set $\{w \in \mathcal{B}_{\mathrm{red}} \mid
\lVert W(w) - W(w^{(0)}) \rVert_F^2 \le \delta^2 \lVert W(w^{(0)}) \rVert_F^2\}$ from (13b). -/
@[expose] def frobConstraintSet {n : ℕ} (w₀ : OffDiag n → ℝ) (δ : ℝ) : Set (OffDiag n → ℝ) :=
  {w | w ∈ reducedWeightDomain n ∧
    frobNormSq (embedWeights w - embedWeights w₀) ≤ δ ^ 2 * frobNormSq (embedWeights w₀)}

@[simp, grind =]
theorem mem_frobConstraintSet_iff {n : ℕ} {w₀ : OffDiag n → ℝ} {δ : ℝ} {w : OffDiag n → ℝ} :
    w ∈ frobConstraintSet w₀ δ ↔
      w ∈ reducedWeightDomain n ∧
        frobNormSq (embedWeights w - embedWeights w₀) ≤ δ ^ 2 * frobNormSq (embedWeights w₀) :=
  Iff.rfl

/-- Full NAD/BeeRS constraint set combining Frobenius similarity (13b) and out-degree
preservation (13a): $\sum_{j=1}^n (w_{ij} - w_{ij}^{(0)}) = 0$ for all $i \in V$. -/
@[expose] def frobDegreeConstraintSet {n : ℕ} (w₀ : OffDiag n → ℝ) (δ : ℝ) : Set (OffDiag n → ℝ) :=
  {w | w ∈ frobConstraintSet w₀ δ ∧
    ∀ i : Fin n, ∑ j : Fin n, embedWeights w i j = ∑ j : Fin n, embedWeights w₀ i j}

@[simp, grind =]
theorem mem_frobDegreeConstraintSet_iff {n : ℕ} {w₀ : OffDiag n → ℝ} {δ : ℝ} {w : OffDiag n → ℝ} :
    w ∈ frobDegreeConstraintSet w₀ δ ↔
      w ∈ frobConstraintSet w₀ δ ∧
        ∀ i : Fin n, ∑ j : Fin n, embedWeights w i j = ∑ j : Fin n, embedWeights w₀ i j :=
  Iff.rfl

/-- **Admissibility (Assumption 2.3)** of `frobConstraintSet`. -/
theorem isAdmissibleConstraintSet_frob {n : ℕ} {w₀ : OffDiag n → ℝ}
    (hw₀ : w₀ ∈ reducedWeightDomain n) (δ : ℝ) :
    IsAdmissibleConstraintSet n (frobConstraintSet w₀ δ) := by
  have hinit : w₀ ∈ frobConstraintSet w₀ δ := by
    refine ⟨hw₀, ?_⟩
    have h0 : frobNormSq (embedWeights w₀ - embedWeights w₀) = 0 := by
      simp [frobNormSq]
    rw [h0]
    exact mul_nonneg (sq_nonneg δ) (frobNormSq_nonneg _)
  refine ⟨⟨w₀, hinit⟩, ?_, ?_, fun _ hw => hw.1⟩
  · have hcont : Continuous fun w : OffDiag n → ℝ =>
        frobNormSq (embedWeights w - embedWeights w₀) := by
      refine continuous_sum Finset.univ fun i _ => continuous_sum Finset.univ fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        have heq : (fun w : OffDiag n → ℝ => (embedWeights w - embedWeights w₀) i i ^ 2) =
            fun _ => 0 := by
          ext w; simp [embedWeights_apply_diag]
        rw [heq]
        exact continuous_const
      · have heq : (fun w : OffDiag n → ℝ => (embedWeights w - embedWeights w₀) i j ^ 2) =
            fun w => (w ⟨(i, j), hij⟩ - w₀ ⟨(i, j), hij⟩) ^ 2 := by
          ext w; simp [embedWeights_apply_ne _ hij]
        rw [heq]
        exact ((continuous_apply _).sub continuous_const).pow 2
    exact (isClosed_reducedWeightDomain n).inter (isClosed_le hcont continuous_const)
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨convex_reducedWeightDomain n hw₁.1 hw₂.1 ha hb hab, ?_⟩
    have hlin : embedWeights (a • w₁ + b • w₂) - embedWeights w₀ =
        a • (embedWeights w₁ - embedWeights w₀) + b • (embedWeights w₂ - embedWeights w₀) := by
      rw [map_add, map_smul, map_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        a * embedWeights w₁ i j + b * embedWeights w₂ i j - embedWeights w₀ i j =
            a * embedWeights w₁ i j + b * embedWeights w₂ i j - (a + b) * embedWeights w₀ i j := by
          rw [hab, one_mul]
        _ = a * (embedWeights w₁ i j - embedWeights w₀ i j) +
              b * (embedWeights w₂ i j - embedWeights w₀ i j) := by ring
    rw [hlin]
    have hconv_sq : frobNormSq
        (a • (embedWeights w₁ - embedWeights w₀) + b • (embedWeights w₂ - embedWeights w₀)) ≤
        a * frobNormSq (embedWeights w₁ - embedWeights w₀) +
          b * frobNormSq (embedWeights w₂ - embedWeights w₀) := by
      simp only [frobNormSq_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      set x := (embedWeights w₁ - embedWeights w₀) i j
      set y := (embedWeights w₂ - embedWeights w₀) i j
      have h1 : 0 ≤ a * b * (x - y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 =
          (a + b) * (a * x ^ 2 + b * y ^ 2) := by ring
      rw [hab, one_mul] at hid
      linarith
    calc
      frobNormSq (a • (embedWeights w₁ - embedWeights w₀) +
          b • (embedWeights w₂ - embedWeights w₀))
          ≤ a * frobNormSq (embedWeights w₁ - embedWeights w₀) +
              b * frobNormSq (embedWeights w₂ - embedWeights w₀) := hconv_sq
      _ ≤ a * (δ ^ 2 * frobNormSq (embedWeights w₀)) +
            b * (δ ^ 2 * frobNormSq (embedWeights w₀)) :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
      _ = (a + b) * (δ ^ 2 * frobNormSq (embedWeights w₀)) := by ring
      _ = δ ^ 2 * frobNormSq (embedWeights w₀) := by rw [hab, one_mul]

/-- **Admissibility (Assumption 2.3)** of `frobDegreeConstraintSet` (13a)–(13b). -/
theorem isAdmissibleConstraintSet_frobDegree {n : ℕ} {w₀ : OffDiag n → ℝ}
    (hw₀ : w₀ ∈ reducedWeightDomain n) (δ : ℝ) :
    IsAdmissibleConstraintSet n (frobDegreeConstraintSet w₀ δ) := by
  have hfrob := isAdmissibleConstraintSet_frob hw₀ δ
  have hinit : w₀ ∈ frobDegreeConstraintSet w₀ δ := by
    refine ⟨⟨hw₀, ?_⟩, fun _ => rfl⟩
    have h0 : frobNormSq (embedWeights w₀ - embedWeights w₀) = 0 := by simp [frobNormSq]
    rw [h0]
    exact mul_nonneg (sq_nonneg δ) (frobNormSq_nonneg _)
  refine ⟨⟨w₀, hinit⟩, ?_, ?_, fun _ hw => hw.1.1⟩
  · have hclosed_deg : IsClosed
        {w : OffDiag n → ℝ |
          ∀ i : Fin n, ∑ j : Fin n, embedWeights w i j = ∑ j : Fin n, embedWeights w₀ i j} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      have hcont : Continuous fun w : OffDiag n → ℝ => ∑ j : Fin n, embedWeights w i j := by
        refine continuous_sum _ fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          have heq : (fun w : OffDiag n → ℝ => embedWeights w i i) = fun _ => 0 := by
            ext w; exact embedWeights_apply_diag w i
          rw [heq]
          exact continuous_const
        · have heq : (fun w : OffDiag n → ℝ => embedWeights w i j) = fun w => w ⟨(i, j), hij⟩ := by
            ext w; exact embedWeights_apply_ne w hij
          rw [heq]
          exact continuous_apply _
      exact isClosed_eq hcont continuous_const
    exact hfrob.isClosed.inter hclosed_deg
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨hfrob.convex hw₁.1 hw₂.1 ha hb hab, fun i => ?_⟩
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2 i, hw₂.2 i]
    calc
      a * ∑ j : Fin n, embedWeights w₀ i j + b * ∑ j : Fin n, embedWeights w₀ i j =
          (a + b) * ∑ j : Fin n, embedWeights w₀ i j := by ring
      _ = ∑ j : Fin n, embedWeights w₀ i j := by rw [hab, one_mul]

/-- Single iteration of Network Administrator Dynamics (`NAD`, Algorithm 2, lines 2–3): given
current weights $w^{(k)}$, compute $y^{(k)} = y^\star(w^{(k)})$ and choose $w^{(k+1)}$ minimizing
$D(w, y^{(k)})$ over $\mathcal{W}$ while holding opinions fixed. -/
@[expose] def IsNadStep {n : ℕ} (W : Set (OffDiag n → ℝ)) (s : Fin n → ℝ)
    (wCurr wNext : OffDiag n → ℝ) : Prop :=
  wNext ∈ W ∧ IsMinOn (fun w => disagreementObj w (eqOpinionReduced wCurr s)) W wNext

/-- Sequence of weight iterates generated by `NAD` (Algorithm 2). -/
@[expose] def IsNadOrbit {n : ℕ} (W : Set (OffDiag n → ℝ)) (s : Fin n → ℝ)
    (wSeq : ℕ → OffDiag n → ℝ) : Prop :=
  ∀ k : ℕ, IsNadStep W s (wSeq k) (wSeq (k + 1))

end DisagreementAndNAD

end

end Papers.arxiv_2502_12973
