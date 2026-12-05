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

public import Papers.arxiv_2502_12973.Applications

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical 2-Node Network Comparison: `BeeRS` vs. `NAD`

This module formalizes the exact analytical case study from Section 4.3.2 of Kühne et al.,
*Optimizing Social Network Interventions via Hypergradient-Based Recommender System Design*
(`arXiv:2502.12973v1`).

## Main definitions and results

* `Papers.«arxiv-2502.12973».toyPrejudice`,
  `Papers.«arxiv-2502.12973».symTwoNodeWeight`,
  `Papers.«arxiv-2502.12973».toyConstraintSet`,
  `Papers.«arxiv-2502.12973».mem_toyConstraintSet_iff`,
  `Papers.«arxiv-2502.12973».isAdmissibleConstraintSet_toyConstraintSet`: two-node network with
  internal prejudice $s = [1, 0]^\top$, symmetric edge weight $w_{01} = w_{10} = c$, and
  feasible Frobenius ball $c \in [4/5, 6/5] = [0.8, 1.2]$ around $w^{(0)} = 1$ ($\delta = 0.2$).
* `Papers.«arxiv-2502.12973».eqOpinionReduced_symTwoNodeWeight`,
  `Papers.«arxiv-2502.12973».eqOpinionReduced_symTwoNodeWeight_one`,
  `Papers.«arxiv-2502.12973».reducedObjective_disagreementObj_symTwoNodeWeight`,
  `Papers.«arxiv-2502.12973».hypergrad_disagreementObj_symTwoNodeWeight_one`: closed-form
  equilibrium opinions $y^\star(c) = \left(\frac{1+c}{1+2c}, \frac{c}{1+2c}\right)$, equilibrium
  disagreement $D(w(c), y^\star(c)) = \frac{c}{(1+2c)^2}$, and initial hypergradient
  $\nabla_w D(w, y^\star(w))\big|_{w=1} = \left[-\frac{1}{54}, -\frac{1}{54}\right]^\top$.
* `Papers.«arxiv-2502.12973».toyExample_nad_unique_minimizer`,
  `Papers.«arxiv-2502.12973».toyExample_beers_oneStep`,
  `Papers.«arxiv-2502.12973».toyExample_global_min`,
  `Papers.«arxiv-2502.12973».toyExample_disagreement_comparison`: proof that myopic `NAD`
  decreases the edge weight to $w = 4/5$ (increasing disagreement from $1/9$ to $20/169$), whereas
  hypergradient-based `BeeRS` increases the edge weight to $w = 6/5$ (attaining the global minimum
  disagreement $30/289$).
-/

namespace Papers.arxiv_2502_12973

open Matrix Finset
open scoped BigOperators Topology

private def edge01 : OffDiag 2 := ⟨(0, 1), by decide⟩
private def edge10 : OffDiag 2 := ⟨(1, 0), by decide⟩

private lemma edge01_ne_edge10 : edge01 ≠ edge10 := by decide

private lemma offDiag2_eq_or (e : OffDiag 2) : e = edge01 ∨ e = edge10 := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · left; rfl
  · right; rfl
  · exact absurd rfl hij

private lemma sum_offDiag2 (f : OffDiag 2 → ℝ) :
    ∑ e : OffDiag 2, f e = f edge01 + f edge10 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ edge01)]
  have herase : Finset.univ.erase edge01 = {edge10} := by
    ext e
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    rcases offDiag2_eq_or e with rfl | rfl
    · simp [edge01_ne_edge10]
    · simp [edge01_ne_edge10.symm]
  rw [herase, Finset.sum_singleton]

private noncomputable def basis01 : OffDiag 2 → ℝ :=
  Pi.single (M := fun _ => ℝ) edge01 1

private noncomputable def basis10 : OffDiag 2 → ℝ :=
  Pi.single (M := fun _ => ℝ) edge10 1

private lemma basis01_same : basis01 edge01 = 1 :=
  Pi.single_eq_same _ _

private lemma basis01_other : basis01 edge10 = 0 :=
  Pi.single_eq_of_ne edge01_ne_edge10.symm _

private lemma basis10_same : basis10 edge10 = 1 :=
  Pi.single_eq_same _ _

private lemma basis10_other : basis10 edge01 = 0 :=
  Pi.single_eq_of_ne edge01_ne_edge10 _

public section

section TwoNodeToyExample

/-- Internal prejudice vector $s = [1, 0]^\top$ of the 2-node network in Section 4.3.2. -/
@[expose] def toyPrejudice : Fin 2 → ℝ := ![1, 0]

/-- Undirected 2-node edge weight parameterization $w_{01} = w_{10} = c$ (Section 4.3.2,
footnote 3). -/
@[expose] def symTwoNodeWeight (c : ℝ) : OffDiag 2 → ℝ := fun _ => c

/-- Symmetric Frobenius-ball constraint set for the 2-node network with $w^{(0)} = 1$ and
$\delta = 0.2 = 1/5$ (Section 4.3.2). -/
@[expose] def toyConstraintSet : Set (OffDiag 2 → ℝ) :=
  {w | w ∈ frobConstraintSet (symTwoNodeWeight 1) (1 / 5) ∧
    ∀ e₁ e₂ : OffDiag 2, w e₁ = w e₂}

private lemma frobNormSq_embedWeights_symTwoNodeWeight_sub (c₁ c₂ : ℝ) :
    frobNormSq (embedWeights (symTwoNodeWeight c₁) - embedWeights (symTwoNodeWeight c₂)) =
      2 * (c₁ - c₂) ^ 2 := by
  rw [frobNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, embedWeights_apply_diag, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), symTwoNodeWeight]
  ring

private lemma frobNormSq_embedWeights_symTwoNodeWeight (c : ℝ) :
    frobNormSq (embedWeights (symTwoNodeWeight c)) = 2 * c ^ 2 := by
  have h0 : embedWeights (symTwoNodeWeight c) - embedWeights (symTwoNodeWeight 0) =
      embedWeights (symTwoNodeWeight c) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, symTwoNodeWeight]
  rw [← h0, frobNormSq_embedWeights_symTwoNodeWeight_sub c 0]
  ring

/-- Characterization of the 2-node feasible region: $w \in \mathcal{W}_{\mathrm{toy}}$ if and only
if $w_{01} = w_{10} = c$ with $c \in [4/5, 6/5] = [0.8, 1.2]$ (Section 4.3.2). -/
theorem mem_toyConstraintSet_iff {w : OffDiag 2 → ℝ} :
    w ∈ toyConstraintSet ↔ ∃ c ∈ Set.Icc (4 / 5 : ℝ) (6 / 5), w = symTwoNodeWeight c := by
  constructor
  · rintro ⟨⟨_, hfrob⟩, hsym⟩
    refine ⟨w edge01, ⟨?_, ?_⟩, ?_⟩
    · have hw : w = symTwoNodeWeight (w edge01) := by
        ext e; exact hsym e edge01
      rw [hw, frobNormSq_embedWeights_symTwoNodeWeight_sub,
        frobNormSq_embedWeights_symTwoNodeWeight] at hfrob
      have hsq : (w edge01 - 1) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by linarith
      have habs : |w edge01 - 1| ≤ 1 / 5 := by
        have h1 : |w edge01 - 1| ≤ |(1 / 5 : ℝ)| := sq_le_sq.mp hsq
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] using h1
      linarith [(abs_le.mp habs).1]
    · have hw : w = symTwoNodeWeight (w edge01) := by
        ext e; exact hsym e edge01
      rw [hw, frobNormSq_embedWeights_symTwoNodeWeight_sub,
        frobNormSq_embedWeights_symTwoNodeWeight] at hfrob
      have hsq : (w edge01 - 1) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by linarith
      have habs : |w edge01 - 1| ≤ 1 / 5 := by
        have h1 : |w edge01 - 1| ≤ |(1 / 5 : ℝ)| := sq_le_sq.mp hsq
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] using h1
      linarith [(abs_le.mp habs).2]
    · ext e; exact hsym e edge01
  · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
    refine ⟨⟨mem_reducedWeightDomain_iff.mpr fun _ => by dsimp [symTwoNodeWeight]; linarith, ?_⟩,
      fun _ _ => rfl⟩
    rw [frobNormSq_embedWeights_symTwoNodeWeight_sub, frobNormSq_embedWeights_symTwoNodeWeight]
    have habs : |c - 1| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (c - 1) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      have h1 : |c - 1| ≤ |(1 / 5 : ℝ)| := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] using habs
      exact sq_le_sq.mpr h1
    linarith

theorem isAdmissibleConstraintSet_toyConstraintSet :
    IsAdmissibleConstraintSet 2 toyConstraintSet := by
  have hw1 : symTwoNodeWeight 1 ∈ reducedWeightDomain 2 :=
    mem_reducedWeightDomain_iff.mpr fun _ => zero_le_one
  have hfrob := isAdmissibleConstraintSet_frob hw1 (1 / 5)
  refine ⟨⟨symTwoNodeWeight 1, mem_toyConstraintSet_iff.mpr
    ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩, ?_, ?_, fun _ hw => hw.1.1⟩
  · have hclosed_sym : IsClosed {w : OffDiag 2 → ℝ | ∀ e₁ e₂ : OffDiag 2, w e₁ = w e₂} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun e₁ => ?_
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun e₂ => ?_
      exact isClosed_eq (continuous_apply e₁) (continuous_apply e₂)
    exact hfrob.isClosed.inter hclosed_sym
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    exact ⟨hfrob.convex hw₁.1 hw₂.1 ha hb hab, fun e₁ e₂ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2 e₁ e₂, hw₂.2 e₁ e₂]⟩

/-- Closed-form equilibrium opinions $y^\star(w) = \left(\frac{1+c}{1+2c}, \frac{c}{1+2c}\right)$
for the 2-node network with $s = [1, 0]^\top$ and weight $c \ge 0$ (Section 4.3.2). -/
theorem eqOpinionReduced_symTwoNodeWeight {c : ℝ} (hc : 0 ≤ c) :
    eqOpinionReduced (symTwoNodeWeight c) toyPrejudice =
      ![(1 + c) / (1 + 2 * c), c / (1 + 2 * c)] := by
  symm
  refine eqOpinionReduced_unique (mem_reducedWeightDomain_iff.mpr fun _ => hc) ?_
  have hden : 1 + 2 * c ≠ 0 := by linarith
  ext i
  fin_cases i
  · change (fjMatrixReduced (symTwoNodeWeight c) *ᵥ
      ![(1 + c) / (1 + 2 * c), c / (1 + 2 * c)]) 0 = toyPrejudice 0
    dsimp only [toyPrejudice]
    rw [fjMatrixReduced_def,
      fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag _),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [embedWeights_apply_diag, embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      symTwoNodeWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  · change (fjMatrixReduced (symTwoNodeWeight c) *ᵥ
      ![(1 + c) / (1 + 2 * c), c / (1 + 2 * c)]) 1 = toyPrejudice 1
    dsimp only [toyPrejudice]
    rw [fjMatrixReduced_def,
      fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag _),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [embedWeights_apply_diag, embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      symTwoNodeWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- At the initial weight $w^{(0)} = 1$, the equilibrium opinions are
$y^\star(1) = [2/3, 1/3]^\top$ (Section 4.3.2). -/
theorem eqOpinionReduced_symTwoNodeWeight_one :
    eqOpinionReduced (symTwoNodeWeight 1) toyPrejudice = ![2 / 3, 1 / 3] := by
  rw [eqOpinionReduced_symTwoNodeWeight zero_le_one]
  ext i; fin_cases i <;> norm_num

/-- Closed-form equilibrium disagreement $D(w, y^\star(w)) = \frac{c}{(1+2c)^2}$ for $c \ge 0$
(Section 4.3.2). -/
theorem reducedObjective_disagreementObj_symTwoNodeWeight {c : ℝ} (hc : 0 ≤ c) :
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight c) =
      c / (1 + 2 * c) ^ 2 := by
  rw [reducedObjective_def, disagreementObj_def, eqOpinionReduced_symTwoNodeWeight hc,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [embedWeights_apply_diag, zero_mul, add_zero, zero_add,
    embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    symTwoNodeWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hden : 1 + 2 * c ≠ 0 := by linarith
  field_simp
  ring

theorem reducedObjective_disagreementObj_symTwoNodeWeight_one :
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1) = 1 / 9 := by
  rw [reducedObjective_disagreementObj_symTwoNodeWeight zero_le_one]
  norm_num

theorem reducedObjective_disagreementObj_symTwoNodeWeight_nad :
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight (4 / 5)) = 20 / 169 := by
  rw [reducedObjective_disagreementObj_symTwoNodeWeight (by norm_num)]
  norm_num

theorem reducedObjective_disagreementObj_symTwoNodeWeight_beers :
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight (6 / 5)) = 30 / 289 := by
  rw [reducedObjective_disagreementObj_symTwoNodeWeight (by norm_num)]
  norm_num

/-- Exact hypergradient of disagreement at $w^{(0)} = 1$ in the 2-node network:
$\nabla_w D(w, y^\star(w))\big|_{w = 1} = \left[-\frac{1}{54}, -\frac{1}{54}\right]^\top < 0$
(Section 4.3.2). -/
theorem hypergrad_disagreementObj_symTwoNodeWeight_one :
    hypergrad disagreementObj toyPrejudice (symTwoNodeWeight 1) = symTwoNodeWeight (-1 / 54) := by
  have hw1 : symTwoNodeWeight 1 ∈ reducedWeightDomain 2 :=
    mem_reducedWeightDomain_iff.mpr fun _ => zero_le_one
  have hdiff : DifferentiableAt ℝ (reducedObjective disagreementObj toyPrejudice)
      (symTwoNodeWeight 1) := by
    let F : (OffDiag 2 → ℝ) × (Fin 2 → ℝ) → ℝ := Function.uncurry (disagreementObj (n := 2))
    let G : (OffDiag 2 → ℝ) → (OffDiag 2 → ℝ) × (Fin 2 → ℝ) :=
      fun w => (w, eqOpinionReduced w toyPrejudice)
    have hfn : reducedObjective disagreementObj toyPrejudice = F ∘ G := by
      ext w; exact reducedObjective_def _ _ _
    rw [hfn]
    have h1 : DifferentiableAt ℝ F (G (symTwoNodeWeight 1)) :=
      (isSmoothObjective_disagreementObj 2).differentiableAt _ _
    have h2 : DifferentiableAt ℝ G (symTwoNodeWeight 1) :=
      differentiableAt_id.prodMk (differentiableAt_eqOpinionReduced toyPrejudice hw1)
    exact h1.comp (symTwoNodeWeight 1) h2
  have hrat : HasDerivAt (fun t : ℝ => (2 + t) / (2 * (3 + t) ^ 2)) (-1 / 54 : ℝ) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => 2 + t) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add 2
    have hden : HasDerivAt (fun t : ℝ => 2 * (3 + t) ^ 2) 12 (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => 3 + t) 1 (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_add 3
      have h2 : HasDerivAt (fun t : ℝ => (3 + t) ^ 2) 6 (0 : ℝ) := by
        convert h1.pow 2 using 1
        norm_num
      convert h2.const_mul (2 : ℝ) using 1
      norm_num
    have hdiv := hnum.div hden (by norm_num : ((fun t : ℝ => 2 * (3 + t) ^ 2) 0) ≠ 0)
    exact hdiv.congr_deriv (by norm_num)
  ext e
  rcases offDiag2_eq_or e with rfl | rfl
  · have hcurve : ∀ t : ℝ, |t| < 1 / 2 →
        reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1 + t • basis01) =
          (2 + t) / (2 * (3 + t) ^ 2) := by
      intro t ht
      have hpos : 0 < 3 + t := by linarith [(abs_lt.mp ht).1]
      have hne : 3 + t ≠ 0 := ne_of_gt hpos
      have hunit : IsUnit (fjMatrixReduced (symTwoNodeWeight 1 + t • basis01)) := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
        simp only [fjMatrixReduced_apply_diag,
          fjMatrixReduced_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          fjMatrixReduced_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Fin.sum_univ_two,
          embedWeights_apply_diag, embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight]
        change (1 + (0 + (1 + t * basis01 edge01))) * (1 + (1 + t * basis01 edge10 + 0)) -
          -(1 + t * basis01 edge01) * -(1 + t * basis01 edge10) ≠ 0
        rw [basis01_same, basis01_other]
        linarith
      have hy : eqOpinionReduced (symTwoNodeWeight 1 + t • basis01) toyPrejudice =
          ![2 / (3 + t), 1 / (3 + t)] := by
        symm
        refine eqOpinionReduced_eq_of_isUnit hunit ?_
        ext i; fin_cases i
        · change (fjMatrixReduced (symTwoNodeWeight 1 + t • basis01) *ᵥ
            ![2 / (3 + t), 1 / (3 + t)]) 0 = toyPrejudice 0
          dsimp only [toyPrejudice]
          rw [fjMatrixReduced_def,
            fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag _),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [embedWeights_apply_diag,
            embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          change (1 + (0 + (1 + t * basis01 edge01))) * (2 / (3 + t)) -
            (0 * (2 / (3 + t)) + (1 + t * basis01 edge01) * (1 / (3 + t))) = 1
          rw [basis01_same]
          field_simp; ring
        · change (fjMatrixReduced (symTwoNodeWeight 1 + t • basis01) *ᵥ
            ![2 / (3 + t), 1 / (3 + t)]) 1 = toyPrejudice 1
          dsimp only [toyPrejudice]
          rw [fjMatrixReduced_def,
            fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag _),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [embedWeights_apply_diag,
            embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          change (1 + ((1 + t * basis01 edge10) + 0)) * (1 / (3 + t)) -
            ((1 + t * basis01 edge10) * (2 / (3 + t)) + 0 * (1 / (3 + t))) = 0
          rw [basis01_other]
          field_simp; ring
      rw [reducedObjective_def, disagreementObj_def, hy, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [embedWeights_apply_diag, zero_mul, add_zero, zero_add,
        embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change 1 / 2 * ((1 + t * basis01 edge01) * (2 / (3 + t) - 1 / (3 + t)) ^ 2 +
        (1 + t * basis01 edge10) * (1 / (3 + t) - 2 / (3 + t)) ^ 2) =
        (2 + t) / (2 * (3 + t) ^ 2)
      rw [basis01_same, basis01_other]
      field_simp; ring
    have hline : HasDerivAt (fun t : ℝ =>
        reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1 + t • basis01))
        (hypergrad disagreementObj toyPrejudice (symTwoNodeWeight 1) edge01) 0 := by
      have harg0 : HasDerivAt (fun t : ℝ => symTwoNodeWeight 1 + t • basis01)
          ((1 : ℝ) • basis01) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const basis01).const_add (symTwoNodeWeight 1)
      have harg : HasDerivAt (fun t : ℝ => symTwoNodeWeight 1 + t • basis01) basis01 0 :=
        harg0.congr_deriv (one_smul ℝ basis01)
      have h0eq : symTwoNodeWeight 1 + (0 : ℝ) • basis01 = symTwoNodeWeight 1 := by simp
      have hdiff0 : DifferentiableAt ℝ (reducedObjective disagreementObj toyPrejudice)
          (symTwoNodeWeight 1 + (0 : ℝ) • basis01) := by rwa [h0eq]
      have hcomp := hdiff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) harg
      rw [h0eq] at hcomp
      rw [hypergrad_def, AdjointSensitivity.coordGrad_apply]
      exact hcomp
    have hev_t : (fun t : ℝ =>
        reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1 + t • basis01)) =ᶠ[𝓝 0]
        fun t => (2 + t) / (2 * (3 + t) ^ 2) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
        fun t ht => hcurve t (by simpa [Real.dist_eq] using ht)
    exact (hline.congr_of_eventuallyEq hev_t.symm).unique hrat
  · have hcurve : ∀ t : ℝ, |t| < 1 / 2 →
        reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1 + t • basis10) =
          (2 + t) / (2 * (3 + t) ^ 2) := by
      intro t ht
      have hpos : 0 < 3 + t := by linarith [(abs_lt.mp ht).1]
      have hne : 3 + t ≠ 0 := ne_of_gt hpos
      have hunit : IsUnit (fjMatrixReduced (symTwoNodeWeight 1 + t • basis10)) := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
        simp only [fjMatrixReduced_apply_diag,
          fjMatrixReduced_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          fjMatrixReduced_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Fin.sum_univ_two,
          embedWeights_apply_diag, embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight]
        change (1 + (0 + (1 + t * basis10 edge01))) * (1 + (1 + t * basis10 edge10 + 0)) -
          -(1 + t * basis10 edge01) * -(1 + t * basis10 edge10) ≠ 0
        rw [basis10_same, basis10_other]
        linarith
      have hy : eqOpinionReduced (symTwoNodeWeight 1 + t • basis10) toyPrejudice =
          ![(2 + t) / (3 + t), (1 + t) / (3 + t)] := by
        symm
        refine eqOpinionReduced_eq_of_isUnit hunit ?_
        ext i; fin_cases i
        · change (fjMatrixReduced (symTwoNodeWeight 1 + t • basis10) *ᵥ
            ![(2 + t) / (3 + t), (1 + t) / (3 + t)]) 0 = toyPrejudice 0
          dsimp only [toyPrejudice]
          rw [fjMatrixReduced_def,
            fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag _),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [embedWeights_apply_diag,
            embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          change (1 + (0 + (1 + t * basis10 edge01))) * ((2 + t) / (3 + t)) -
            (0 * ((2 + t) / (3 + t)) + (1 + t * basis10 edge01) * ((1 + t) / (3 + t))) = 1
          rw [basis10_other]
          field_simp; ring
        · change (fjMatrixReduced (symTwoNodeWeight 1 + t • basis10) *ᵥ
            ![(2 + t) / (3 + t), (1 + t) / (3 + t)]) 1 = toyPrejudice 1
          dsimp only [toyPrejudice]
          rw [fjMatrixReduced_def,
            fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag _),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [embedWeights_apply_diag,
            embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          change (1 + ((1 + t * basis10 edge10) + 0)) * ((1 + t) / (3 + t)) -
            ((1 + t * basis10 edge10) * ((2 + t) / (3 + t)) + 0 * ((1 + t) / (3 + t))) = 0
          rw [basis10_same]
          field_simp; ring
      rw [reducedObjective_def, disagreementObj_def, hy, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [embedWeights_apply_diag, zero_mul, add_zero, zero_add,
        embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, symTwoNodeWeight,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change 1 / 2 * ((1 + t * basis10 edge01) * ((2 + t) / (3 + t) - (1 + t) / (3 + t)) ^ 2 +
        (1 + t * basis10 edge10) * ((1 + t) / (3 + t) - (2 + t) / (3 + t)) ^ 2) =
        (2 + t) / (2 * (3 + t) ^ 2)
      rw [basis10_same, basis10_other]
      field_simp; ring
    have hline : HasDerivAt (fun t : ℝ =>
        reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1 + t • basis10))
        (hypergrad disagreementObj toyPrejudice (symTwoNodeWeight 1) edge10) 0 := by
      have harg0 : HasDerivAt (fun t : ℝ => symTwoNodeWeight 1 + t • basis10)
          ((1 : ℝ) • basis10) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const basis10).const_add (symTwoNodeWeight 1)
      have harg : HasDerivAt (fun t : ℝ => symTwoNodeWeight 1 + t • basis10) basis10 0 :=
        harg0.congr_deriv (one_smul ℝ basis10)
      have h0eq : symTwoNodeWeight 1 + (0 : ℝ) • basis10 = symTwoNodeWeight 1 := by simp
      have hdiff0 : DifferentiableAt ℝ (reducedObjective disagreementObj toyPrejudice)
          (symTwoNodeWeight 1 + (0 : ℝ) • basis10) := by rwa [h0eq]
      have hcomp := hdiff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) harg
      rw [h0eq] at hcomp
      rw [hypergrad_def, AdjointSensitivity.coordGrad_apply]
      exact hcomp
    have hev_t : (fun t : ℝ =>
        reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1 + t • basis10)) =ᶠ[𝓝 0]
        fun t => (2 + t) / (2 * (3 + t) ^ 2) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
        fun t ht => hcurve t (by simpa [Real.dist_eq] using ht)
    exact (hline.congr_of_eventuallyEq hev_t.symm).unique hrat

/-- **NAD Toy-Example Behavior (Section 4.3.2)**: starting from any feasible symmetric weight
$c \in [4/5, 6/5]$, myopically minimizing disagreement for fixed equilibrium opinions selects the
lower boundary $w_{\mathrm{NAD}} = 4/5$ ($w = 0.8$). -/
theorem toyExample_nad_unique_minimizer {c : ℝ} (hc : c ∈ Set.Icc (4 / 5 : ℝ) (6 / 5))
    {wNext : OffDiag 2 → ℝ}
    (hnad : IsNadStep toyConstraintSet toyPrejudice (symTwoNodeWeight c) wNext) :
    wNext = symTwoNodeWeight (4 / 5) := by
  rcases mem_toyConstraintSet_iff.mp hnad.1 with ⟨cNext, hcNext, rfl⟩
  have hmin := hnad.2 (mem_toyConstraintSet_iff.mpr ⟨4 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩)
  change disagreementObj (symTwoNodeWeight cNext)
      (eqOpinionReduced (symTwoNodeWeight c) toyPrejudice) ≤
    disagreementObj (symTwoNodeWeight (4 / 5))
      (eqOpinionReduced (symTwoNodeWeight c) toyPrejudice) at hmin
  rw [disagreementObj_def, disagreementObj_def,
    eqOpinionReduced_symTwoNodeWeight (by linarith [hc.1]), Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hmin
  simp only [embedWeights_apply_diag, zero_mul, add_zero, zero_add,
    embedWeights_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    embedWeights_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    symTwoNodeWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmin
  have hden : 1 + 2 * c ≠ 0 := by linarith [hc.1]
  have hdiff1 : ((1 + c) / (1 + 2 * c) - c / (1 + 2 * c)) ^ 2 = (1 / (1 + 2 * c)) ^ 2 := by
    field_simp; ring
  have hdiff2 : (c / (1 + 2 * c) - (1 + c) / (1 + 2 * c)) ^ 2 = (1 / (1 + 2 * c)) ^ 2 := by
    field_simp; ring
  rw [hdiff1, hdiff2] at hmin
  have hpos : 0 < (1 / (1 + 2 * c)) ^ 2 := sq_pos_of_pos (one_div_pos.mpr (by linarith [hc.1]))
  have hle : cNext ≤ 4 / 5 := by nlinarith [hcNext.1]
  have heq : cNext = 4 / 5 := le_antisymm hle hcNext.1
  rw [heq]

/-- **BeeRS Toy-Example Behavior (Section 4.3.2)**: starting from $w^{(0)} = 1$, a projected
hypergradient step with step size $\alpha \ge 54/5$ ($10.8$) moves to the upper boundary
$w_{\mathrm{BeeRS}} = 6/5$ ($w = 1.2$), which is the global minimizer of equilibrium disagreement
over $[4/5, 6/5]$. -/
theorem toyExample_beers_oneStep {α : ℝ} (hα : 54 / 5 ≤ α) (γ : ℝ) :
    (beersOrbit toyConstraintSet disagreementObj toyPrejudice (fun _ => α) γ
      (symTwoNodeWeight 1) 1).1 = symTwoNodeWeight (6 / 5) := by
  rw [beersOrbit_succ, beersOrbit_zero, beersStep_def,
    hypergrad_disagreementObj_symTwoNodeWeight_one]
  symm
  rw [eq_euclidProj_iff isAdmissibleConstraintSet_toyConstraintSet]
  refine ⟨mem_toyConstraintSet_iff.mpr ⟨6 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩, fun z hz => ?_⟩
  rcases mem_toyConstraintSet_iff.mp hz with ⟨cz, hcz, rfl⟩
  rw [sum_offDiag2]
  have h_edges : ∀ e : OffDiag 2,
      ((symTwoNodeWeight 1 - α • (γ • (0 : OffDiag 2 → ℝ) + symTwoNodeWeight (-1 / 54))) e -
          symTwoNodeWeight (6 / 5) e) *
        (symTwoNodeWeight cz e - symTwoNodeWeight (6 / 5) e) =
      (α / 54 - 1 / 5) * (cz - 6 / 5) := by
    intro e
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      symTwoNodeWeight]
    ring
  rw [h_edges edge01, h_edges edge10]
  nlinarith [hcz.2]

theorem toyExample_global_min {w : OffDiag 2 → ℝ} (hw : w ∈ toyConstraintSet) :
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight (6 / 5)) ≤
      reducedObjective disagreementObj toyPrejudice w := by
  rcases mem_toyConstraintSet_iff.mp hw with ⟨c, hc, rfl⟩
  rw [reducedObjective_disagreementObj_symTwoNodeWeight (by norm_num),
    reducedObjective_disagreementObj_symTwoNodeWeight (by linarith [hc.1])]
  have h1 : 0 < (1 + 2 * (6 / 5 : ℝ)) ^ 2 := by norm_num
  have h2 : 0 < (1 + 2 * c) ^ 2 := sq_pos_of_pos (by linarith [hc.1])
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [hc.1, hc.2]

/-- **Strict Performance Advantage of BeeRS over NAD (Section 4.3.2)**:
$D(w_{\mathrm{BeeRS}}, y^\star(w_{\mathrm{BeeRS}})) = \frac{30}{289} < \frac{1}{9} =
D(w^{(0)}, y^\star(w^{(0)})) < \frac{20}{169} = D(w_{\mathrm{NAD}}, y^\star(w_{\mathrm{NAD}}))$. -/
theorem toyExample_disagreement_comparison :
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight (6 / 5)) <
      reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1) ∧
    reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight 1) <
      reducedObjective disagreementObj toyPrejudice (symTwoNodeWeight (4 / 5)) := by
  rw [reducedObjective_disagreementObj_symTwoNodeWeight_beers,
    reducedObjective_disagreementObj_symTwoNodeWeight_one,
    reducedObjective_disagreementObj_symTwoNodeWeight_nad]
  constructor <;> norm_num

end TwoNodeToyExample

end

end Papers.arxiv_2502_12973
