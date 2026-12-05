module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.DiscontinuousGalerkin
public import Papers.arxiv_2508_21427.EntropyConservativeFlux
public import Papers.arxiv_2508_21427.FluxAndEntropy
public import Papers.arxiv_2508_21427.RusanovEntropyFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Multi-Dimensional Multi-Element Curvilinear DGSEM

Formalization of multi-dimensional periodic curvilinear DGSEM entropy conservation and
Rusanov entropy stability (Section 4.1, `lines 750–770`) of Ferdinand Thein and Hendrik Ranocha,
*Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Multi-dimensional multi-element curvilinear periodic DGSEM**: `elemWrapSucc`, `elemWrapPred`,
  `curvilinearPeriodicPenaltyDir`, `curvilinearMultiElemRHS`, `multiElemDiscreteMass`,
  `multiElemDiscreteEntropy`, `hasDerivAt_multiElemDiscreteMass`,
  `hasDerivAt_multiElemDiscreteEntropy_ec_periodic`,
  `deriv_multiElemDiscreteEntropy_rusanov_periodic_nonpos`,
  `nonneg_deriv_multiElemDiscreteEntropy_rusanov_periodic_phys`.
* **Non-vacuity and sharpness witnesses (`P = 3`, `d = 2, 3`, curvilinear, Rusanov)**:
  `shearMetric2DDeg`, `satisfiesMetricIdentities_shear2DDeg`,
  `witness_2D_curvilinear_P3_freestream`, `witness_3D_curvilinear_P3_freestream`,
  `witness_2D_3D_P3_coupled_rusanov_dissipation`, `witness_sharpness_rusanov_negDiss`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 4.1
  (`lines 750–770`): `curvilinearMultiElemRHS`, `hasDerivAt_multiElemDiscreteMass`,
  `hasDerivAt_multiElemDiscreteEntropy_ec_periodic`,
  `deriv_multiElemDiscreteEntropy_rusanov_periodic_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

private lemma differentiableAt_mathEntropy {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : DifferentiableAt ℝ (mathEntropy (d := d)) w := by
  have hfn : (mathEntropy (d := d)) = fun z ↦ -physEntropy z := mathEntropy_def
  rw [hfn]; exact (hasFDerivAt_physEntropy hw).neg.differentiableAt

private lemma deriv_neg_eq {f : ℝ → ℝ} (t : ℝ) : deriv (fun τ ↦ -f τ) t = -deriv f t := by
  change deriv (Neg.neg ∘ f) t = -deriv f t; exact deriv.neg

private lemma nonneg_deriv_of_neg_nonpos {f g : ℝ → ℝ} {t : ℝ} (hfg : f = fun τ ↦ -g τ)
    (hle : deriv g t ≤ 0) : 0 ≤ deriv f t := by
  rw [hfg, deriv_neg_eq]; linarith

private lemma hasDerivAt_zero_of_neg_zero {f g : ℝ → ℝ} {t : ℝ} (hfg : f = fun τ ↦ -g τ)
    (hg : HasDerivAt g 0 t) : HasDerivAt f 0 t := by
  rw [hfg, ← neg_zero]; exact hg.neg

/-! #### Genuine `d`-Dimensional Multi-Element Curvilinear DGSEM Balance -/

section MultiDimMultiElement

/-- Shift element index `e` forward by `+1` modulo `K α` along axis `α : Fin d`. -/
def elemWrapSucc {d : ℕ} (K : Fin d → ℕ) (α : Fin d) (e : ∀ β : Fin d, Fin (K β)) :
    ∀ β : Fin d, Fin (K β) :=
  Function.update e α ⟨((e α).1 + 1) % K α, Nat.mod_lt _ (e α).pos⟩

/-- Shift element index `e` backward by `-1` modulo `K α` along axis `α : Fin d`. -/
def elemWrapPred {d : ℕ} (K : Fin d → ℕ) (α : Fin d) (e : ∀ β : Fin d, Fin (K β)) :
    ∀ β : Fin d, Fin (K β) :=
  Function.update e α ⟨((e α).1 + (K α - 1)) % K α, Nat.mod_lt _ (e α).pos⟩

private lemma elemWrap_cancel {d : ℕ} (K : Fin d → ℕ) (α : Fin d)
    (e : ∀ β : Fin d, Fin (K β)) :
    elemWrapSucc K α (elemWrapPred K α e) = e ∧
      elemWrapPred K α (elemWrapSucc K α e) = e := by
  refine ⟨?_, ?_⟩ <;>
  · ext β; by_cases hβ : β = α
    · subst hβ; simp only [elemWrapSucc, elemWrapPred, Function.update_self]
      have hK := (e β).pos; have hlt := (e β).isLt
      first
      | calc (((e β).1 + (K β - 1)) % K β + 1) % K β = ((e β).1 + (K β - 1) + 1) % K β := by
              simp [Nat.add_mod]
          _ = ((e β).1 + K β) % K β := by congr 1; omega
          _ = (e β).1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      | calc (((e β).1 + 1) % K β + (K β - 1)) % K β = ((e β).1 + 1 + (K β - 1)) % K β := by
              simp [Nat.add_mod]
          _ = ((e β).1 + K β) % K β := by congr 1; omega
          _ = (e β).1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · simp [elemWrapSucc, elemWrapPred, hβ]

/-- Periodic multi-element boundary SAT penalty at node `idx` of element `e` along axis `α`. -/
noncomputable def curvilinearPeriodicPenaltyDir {d P : ℕ} (K : Fin d → ℕ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ)
    (e : ∀ β : Fin d, Fin (K β)) (α : Fin d) (idx : Fin d → Fin (P + 1)) :
    Fin (d + 1) → ℝ :=
  let nHere : Fin d → ℝ := fun l ↦ Ja e α l idx
  let fL := fSurf nHere (w (elemWrapPred K α e) (Function.update idx α (Fin.last P))) (w e idx)
  let fR := fSurf nHere (w e idx) (w (elemWrapSucc K α e) (Function.update idx α 0))
  (if idx α = 0 then (gllRefWeights P 0)⁻¹ • (fL - normalConsFlux nHere (w e idx)) else 0) +
    (if idx α = Fin.last P then
      (gllRefWeights P (Fin.last P))⁻¹ • (normalConsFlux nHere (w e idx) - fR) else 0)

theorem curvilinearPeriodicPenaltyDir_def {d P : ℕ} (K : Fin d → ℕ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ)
    (e : ∀ β : Fin d, Fin (K β)) (α : Fin d) (idx : Fin d → Fin (P + 1)) :
    curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx =
      let nHere : Fin d → ℝ := fun l ↦ Ja e α l idx
      let fL := fSurf nHere (w (elemWrapPred K α e) (Function.update idx α (Fin.last P))) (w e idx)
      let fR := fSurf nHere (w e idx) (w (elemWrapSucc K α e) (Function.update idx α 0))
      (if idx α = 0 then (gllRefWeights P 0)⁻¹ • (fL - normalConsFlux nHere (w e idx)) else 0) +
        (if idx α = Fin.last P then
          (gllRefWeights P (Fin.last P))⁻¹ • (normalConsFlux nHere (w e idx) - fR) else 0) :=
  rfl

/-- Semi-discrete RHS of a `d`-dimensional periodic curvilinear multi-element GLL DGSEM scheme
with `ecFlux` in the volume and `fSurf` on faces. -/
noncomputable def curvilinearMultiElemRHS {d P : ℕ} (K : Fin d → ℕ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ)
    (e : ∀ β : Fin d, Fin (K β)) (idx : Fin d → Fin (P + 1)) : Fin (d + 1) → ℝ :=
  -curvilinearFluxDiff (gllDiffMatrix P) (Ja e) ecFlux (w e) idx +
    ∑ α : Fin d, curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx

theorem curvilinearMultiElemRHS_def {d P : ℕ} (K : Fin d → ℕ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ)
    (e : ∀ β : Fin d, Fin (K β)) (idx : Fin d → Fin (P + 1)) :
    curvilinearMultiElemRHS K Ja fSurf w e idx =
      -curvilinearFluxDiff (gllDiffMatrix P) (Ja e) ecFlux (w e) idx +
        ∑ α : Fin d, curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx := rfl

/-- Total `d`-dimensional multi-element discrete mass. -/
noncomputable def multiElemDiscreteMass {d P : ℕ} (K : Fin d → ℕ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) :
    Fin (d + 1) → ℝ :=
  ∑ e : ∀ β : Fin d, Fin (K β), ∑ idx : Fin d → Fin (P + 1),
    tensorWeight (gllRefWeights P) idx • w e idx

theorem multiElemDiscreteMass_def {d P : ℕ} (K : Fin d → ℕ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) :
    multiElemDiscreteMass K w = ∑ e : ∀ β : Fin d, Fin (K β), ∑ idx : Fin d → Fin (P + 1),
      tensorWeight (gllRefWeights P) idx • w e idx := rfl

/-- Total `d`-dimensional multi-element discrete entropy. -/
noncomputable def multiElemDiscreteEntropy {d P : ℕ} (K : Fin d → ℕ) (S : (Fin (d + 1) → ℝ) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) : ℝ :=
  ∑ e : ∀ β : Fin d, Fin (K β), ∑ idx : Fin d → Fin (P + 1),
    tensorWeight (gllRefWeights P) idx * S (w e idx)

theorem multiElemDiscreteEntropy_def {d P : ℕ} (K : Fin d → ℕ) (S : (Fin (d + 1) → ℝ) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) :
    multiElemDiscreteEntropy K S w = ∑ e : ∀ β : Fin d, Fin (K β), ∑ idx : Fin d → Fin (P + 1),
      tensorWeight (gllRefWeights P) idx * S (w e idx) := rfl

private noncomputable abbrev faceW {d P : ℕ} (α : Fin d) (idx : Fin d → Fin (P + 1)) : ℝ :=
  ∏ β ∈ Finset.univ.erase α, gllRefWeights P (idx β)

private abbrev faceNorm {d P : ℕ} (K : Fin d → ℕ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    (e : ∀ β : Fin d, Fin (K β)) (α : Fin d) (idx : Fin d → Fin (P + 1)) (s : Fin (P + 1)) :
    Fin d → ℝ := fun l ↦ Ja e α l (Function.update idx α s)

private lemma sum_slice_ite_eq_filter_zero {M : Type*} [AddCommMonoid M] {d P : ℕ}
    (α : Fin d) (s : Fin (P + 1)) (g : (Fin d → Fin (P + 1)) → M) :
    (∑ idx : Fin d → Fin (P + 1), if idx α = s then g idx else 0) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        g (Function.update idx α s) := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun idx _ ↦ Function.update idx α s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · intro idx₁ h₁ idx₂ h₂ heq; ext β; by_cases hβ : β = α
    · subst hβ; exact congrArg Fin.val ((Finset.mem_filter.mp h₁).2.trans
        (Finset.mem_filter.mp h₂).2.symm)
    · exact congrArg Fin.val (by simpa [Function.update_of_ne hβ] using congrFun heq β)
  · intro idx hidx
    refine ⟨Function.update idx α 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    ext β; by_cases hβ : β = α <;> simp [hβ, (Finset.mem_filter.mp hidx).2]

private lemma prod_erase_update_eq {d P : ℕ} (α : Fin d) (s : Fin (P + 1))
    (idx : Fin d → Fin (P + 1)) : faceW α (Function.update idx α s) = faceW α idx :=
  Finset.prod_congr rfl fun β hβ ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hβ).1]

private lemma sum_tensorWeight_curvilinearPeriodicPenaltyDir_dot {d P : ℕ} (hP : 1 ≤ P)
    (K : Fin d → ℕ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ)
    (g : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ)
    (e : ∀ β : Fin d, Fin (K β)) (α : Fin d) :
    ∑ idx : Fin d → Fin (P + 1), tensorWeight (gllRefWeights P) idx *
        (g idx ⬝ᵥ curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        faceW α idx *
          ((g (Function.update idx α 0) ⬝ᵥ (fSurf (faceNorm K Ja e α idx 0)
              (w (elemWrapPred K α e) (Function.update idx α (Fin.last P)))
              (w e (Function.update idx α 0)) -
            normalConsFlux (faceNorm K Ja e α idx 0) (w e (Function.update idx α 0)))) +
           (g (Function.update idx α (Fin.last P)) ⬝ᵥ
            (normalConsFlux (faceNorm K Ja e α idx (Fin.last P))
                (w e (Function.update idx α (Fin.last P))) -
              fSurf (faceNorm K Ja e α idx (Fin.last P))
                (w e (Function.update idx α (Fin.last P)))
                (w (elemWrapSucc K α e) (Function.update idx α 0))))) := by
  have hω0 : gllRefWeights P 0 ≠ 0 := (gllRefWeights_pos hP 0).ne'
  have hωL : gllRefWeights P (Fin.last P) ≠ 0 := (gllRefWeights_pos hP (Fin.last P)).ne'
  have hsplit :
      ∑ idx : Fin d → Fin (P + 1), tensorWeight (gllRefWeights P) idx *
          (g idx ⬝ᵥ curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx) =
        (∑ idx, if idx α = 0 then faceW α idx * (g idx ⬝ᵥ (fSurf (fun l ↦ Ja e α l idx)
            (w (elemWrapPred K α e) (Function.update idx α (Fin.last P))) (w e idx) -
            normalConsFlux (fun l ↦ Ja e α l idx) (w e idx))) else 0) +
          (∑ idx, if idx α = Fin.last P then faceW α idx * (g idx ⬝ᵥ
            (normalConsFlux (fun l ↦ Ja e α l idx) (w e idx) - fSurf (fun l ↦ Ja e α l idx)
              (w e idx) (w (elemWrapSucc K α e) (Function.update idx α 0)))) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [curvilinearPeriodicPenaltyDir_def]; dsimp only; rw [dotProduct_add, mul_add]
    congr 1 <;>
    · split_ifs with hidx
      · rw [tensorWeight_eq_mul_prod_erase _ α, hidx, dotProduct_smul, smul_eq_mul]
        simp only [faceW]; field_simp [hω0, hωL]
      · simp
  rw [hsplit, sum_slice_ite_eq_filter_zero α 0, sum_slice_ite_eq_filter_zero α (Fin.last P),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hup0 : Function.update (Function.update idx α 0) α (Fin.last P) =
      Function.update idx α (Fin.last P) := by ext β; by_cases hβ : β = α <;> simp [hβ]
  have hupL : Function.update (Function.update idx α (Fin.last P)) α 0 =
      Function.update idx α 0 := by ext β; by_cases hβ : β = α <;> simp [hβ]
  rw [prod_erase_update_eq α 0, prod_erase_update_eq α (Fin.last P), hup0, hupL]; ring

private lemma sum_sbpBoundaryOp_diag_face {d P : ℕ} (hP : 1 ≤ P) (α : Fin d)
    (G : (Fin d → Fin (P + 1)) → ℝ) :
    ∑ idx : Fin d → Fin (P + 1), sbpBoundaryOp (P + 1) (idx α) (idx α) * G idx =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        (G (Function.update idx α (Fin.last P)) - G (Function.update idx α 0)) := by
  have hN : 2 ≤ P + 1 := by omega
  have hP0 : P ≠ 0 := by omega
  have hpoint : ∀ idx, sbpBoundaryOp (P + 1) (idx α) (idx α) * G idx =
      (if idx α = Fin.last P then G idx else 0) - (if idx α = 0 then G idx else 0) := fun idx ↦ by
    rw [sbpBoundaryOp_apply_of_two_le hN]
    by_cases h0 : idx α = 0
    · simp [h0, hP0]
    · by_cases hL : idx α = Fin.last P
      · simp [hL, hP0]
      · have hs0 : (idx α).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hsL : (idx α).1 ≠ P := fun h ↦ hL (Fin.ext (by simpa [Fin.last] using h))
        simp [h0, hL, hs0, hsL]
  simp_rw [hpoint, Finset.sum_sub_distrib, sum_slice_ite_eq_filter_zero]

private lemma sum_elem_face_shift {d P : ℕ} (K : Fin d → ℕ) (α : Fin d)
    (A B : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → ℝ) :
    (∑ e, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        faceW α idx * (A e idx - B e idx)) =
      ∑ e, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        faceW α idx * (A e idx - B (elemWrapSucc K α e) idx) := by
  have hsplit : ∀ f : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → ℝ,
      (∑ e, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
          faceW α idx * (A e idx - f e idx)) =
        (∑ e, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
            faceW α idx * A e idx) -
          ∑ e, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
            faceW α idx * f e idx := fun f ↦ by simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit B, hsplit (fun e idx ↦ B (elemWrapSucc K α e) idx)]
  congr 1
  let eqv : (∀ β : Fin d, Fin (K β)) ≃ (∀ β : Fin d, Fin (K β)) :=
    { toFun := elemWrapSucc K α
      invFun := elemWrapPred K α
      left_inv := fun e ↦ (elemWrap_cancel K α e).2
      right_inv := fun e ↦ (elemWrap_cancel K α e).1 }
  exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm

private lemma face_mass_alg (ω a b c d : ℝ) :
    -(ω * (a - b)) + ω * ((c - b) + (a - d)) = -(ω * (d - c)) := by ring

private lemma face_entropy_alg (ω qP qM vMf vMa vPf vPa : ℝ) :
    -(ω * (qP - qM)) + ω * ((vMf - vMa) + (vPa - vPf)) =
      ω * (((vPa - qP) - vPf) - ((vMa - qM) - vMf)) := by ring

private lemma sum_tensorWeight_curvilinearMultiElemRHS_mass {d P : ℕ} (hP : 1 ≤ P)
    (K : Fin d → ℕ)
    {Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    {w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ}
    (hw : ∀ e idx, w e idx ∈ consAdmissibleSet d)
    (hJa_cont : ∀ e α idx l,
      Ja e α l (Function.update idx α (Fin.last P)) =
        Ja (elemWrapSucc K α e) α l (Function.update idx α 0)) :
    ∑ e, ∑ idx, tensorWeight (gllRefWeights P) idx •
        curvilinearMultiElemRHS K Ja fSurf w e idx = 0 := by
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    curvilinearMultiElemRHS_def, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hvol : ∀ e,
      (∑ idx, tensorWeight (gllRefWeights P) idx *
          curvilinearFluxDiff (gllDiffMatrix P) (Ja e) ecFlux (w e) idx c) =
        ∑ α : Fin d, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
          faceW α idx * (normalConsFlux (faceNorm K Ja e α idx (Fin.last P))
              (w e (Function.update idx α (Fin.last P))) c -
            normalConsFlux (faceNorm K Ja e α idx 0) (w e (Function.update idx α 0)) c) :=
    fun e ↦ by
      rw [tensorInner_one_curvilinearFluxDiff_ecFlux hP (Ja e) (hw e) c]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hmul : (∑ idx, (∏ β ∈ Finset.univ.erase α, gllRefWeights P (idx β)) *
            sbpBoundaryOp (P + 1) (idx α) (idx α) *
            (∑ l : Fin d, Ja e α l idx * consFlux l (w e idx) c)) =
          ∑ idx, sbpBoundaryOp (P + 1) (idx α) (idx α) *
            (faceW α idx * normalConsFlux (fun l ↦ Ja e α l idx) (w e idx) c) :=
        Finset.sum_congr rfl fun idx _ ↦ by rw [normalConsFlux_apply]; simp only [faceW]; ring
      rw [hmul, sum_sbpBoundaryOp_diag_face hP α]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        rw [prod_erase_update_eq α 0, prod_erase_update_eq α (Fin.last P)]; simp [faceNorm]; ring
  have hpen : ∀ e,
      (∑ idx, tensorWeight (gllRefWeights P) idx *
          ∑ α : Fin d, curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx c) =
        ∑ α : Fin d, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
          faceW α idx *
            ((fSurf (faceNorm K Ja e α idx 0) (w (elemWrapPred K α e)
                (Function.update idx α (Fin.last P))) (w e (Function.update idx α 0)) c -
              normalConsFlux (faceNorm K Ja e α idx 0) (w e (Function.update idx α 0)) c) +
             (normalConsFlux (faceNorm K Ja e α idx (Fin.last P))
                (w e (Function.update idx α (Fin.last P))) c -
              fSurf (faceNorm K Ja e α idx (Fin.last P))
                (w e (Function.update idx α (Fin.last P)))
                (w (elemWrapSucc K α e) (Function.update idx α 0)) c)) := fun e ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdot := sum_tensorWeight_curvilinearPeriodicPenaltyDir_dot hP K Ja fSurf w
      (fun _ d' ↦ if d' = c then 1 else 0) e α
    simpa [dotProduct] using hdot
  simp_rw [hvol, hpen]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  simp_rw [face_mass_alg, Finset.sum_neg_distrib]; rw [neg_eq_zero, sum_elem_face_shift]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
  have hn : faceNorm K Ja (elemWrapSucc K α e) α idx 0 = faceNorm K Ja e α idx (Fin.last P) :=
    funext fun l ↦ (hJa_cont e α idx l).symm
  rw [hn, (elemWrap_cancel K α e).2, sub_self, mul_zero]

private lemma sum_tensorWeight_curvilinearMultiElemRHS_entropy {d P : ℕ} (hP : 1 ≤ P)
    (K : Fin d → ℕ)
    {Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    {w : (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ}
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hw : ∀ e idx, w e idx ∈ consAdmissibleSet d)
    (hJa_cont : ∀ e α idx l,
      Ja e α l (Function.update idx α (Fin.last P)) =
        Ja (elemWrapSucc K α e) α l (Function.update idx α 0)) :
    (∑ e, ∑ idx, tensorWeight (gllRefWeights P) idx *
        (mathEntropyVars (w e idx) ⬝ᵥ curvilinearMultiElemRHS K Ja fSurf w e idx)) =
      ∑ α : Fin d, ∑ e : ∀ β : Fin d, Fin (K β),
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
          faceW α idx * interfaceEntropyProd
            (normalConsFlux (faceNorm K Ja e α idx (Fin.last P)))
            (normalMathEntropyFlux (faceNorm K Ja e α idx (Fin.last P))) mathEntropyVars
            (fSurf (faceNorm K Ja e α idx (Fin.last P)))
            (w e (Function.update idx α (Fin.last P)))
            (w (elemWrapSucc K α e) (Function.update idx α 0)) := by
  have hvol : ∀ e,
      (∑ idx, tensorWeight (gllRefWeights P) idx * (mathEntropyVars (w e idx) ⬝ᵥ
          curvilinearFluxDiff (gllDiffMatrix P) (Ja e) ecFlux (w e) idx)) =
        ∑ α : Fin d, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
          faceW α idx * (normalMathEntropyFlux (faceNorm K Ja e α idx (Fin.last P))
              (w e (Function.update idx α (Fin.last P))) -
            normalMathEntropyFlux (faceNorm K Ja e α idx 0) (w e (Function.update idx α 0))) :=
    fun e ↦ by simpa [tensorInner_def, faceW, faceNorm] using
      tensorInner_curvilinearFluxDiff_ecFlux_math hP (hmetric e) (hw e)
  have hcomb :
      (∑ e, ∑ idx, tensorWeight (gllRefWeights P) idx *
          (mathEntropyVars (w e idx) ⬝ᵥ curvilinearMultiElemRHS K Ja fSurf w e idx)) =
        -(∑ e, ∑ idx, tensorWeight (gllRefWeights P) idx * (mathEntropyVars (w e idx) ⬝ᵥ
            curvilinearFluxDiff (gllDiffMatrix P) (Ja e) ecFlux (w e) idx)) +
          ∑ e, ∑ α : Fin d, ∑ idx, tensorWeight (gllRefWeights P) idx *
            (mathEntropyVars (w e idx) ⬝ᵥ
              curvilinearPeriodicPenaltyDir K Ja fSurf w e α idx) := by
    simp only [curvilinearMultiElemRHS_def, dotProduct_add, dotProduct_neg, mul_add, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [dotProduct_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hcomb]; simp_rw [hvol, sum_tensorWeight_curvilinearPeriodicPenaltyDir_dot hP K Ja fSurf w
    (fun idx ↦ mathEntropyVars (w _ idx))]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [dotProduct_sub, face_entropy_alg, ← fluxPotential_apply]
  rw [sum_elem_face_shift]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  have hn : faceNorm K Ja (elemWrapSucc K α e) α idx 0 = faceNorm K Ja e α idx (Fin.last P) :=
    funext fun l ↦ (hJa_cont e α idx l).symm
  rw [hn, (elemWrap_cancel K α e).2, interfaceEntropyProd_apply]

/-- Multi-dimensional multi-element periodic **discrete mass conservation** for curvilinear GLL
DGSEM with `ecFlux` and continuous contravariant metrics `Ja`. -/
theorem hasDerivAt_multiElemDiscreteMass {d P : ℕ} (hP : 1 ≤ P) (K : Fin d → ℕ)
    {Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    {w : ℝ → (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ} {t : ℝ}
    (hw : ∀ e idx, w t e idx ∈ consAdmissibleSet d)
    (hJa_cont : ∀ e α idx l,
      Ja e α l (Function.update idx α (Fin.last P)) =
        Ja (elemWrapSucc K α e) α l (Function.update idx α 0))
    (hode : ∀ e idx, HasDerivAt (fun τ ↦ w τ e idx)
      (curvilinearMultiElemRHS K Ja fSurf (w t) e idx) t) :
    HasDerivAt (fun τ ↦ multiElemDiscreteMass K (w τ)) 0 t := by
  rw [← sum_tensorWeight_curvilinearMultiElemRHS_mass hP K fSurf hw hJa_cont, hasDerivAt_pi]
  intro c
  simpa only [multiElemDiscreteMass_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun idx _ ↦
      (hasDerivAt_pi.mp (hode e idx) c).const_mul _

private lemma hasDerivAt_multiElemDiscreteEntropy_eval {d P : ℕ} (K : Fin d → ℕ)
    (fSurf : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ)
    {w : ℝ → (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ} {t : ℝ}
    (hw : ∀ e idx, w t e idx ∈ consAdmissibleSet d)
    (hode : ∀ e idx, HasDerivAt (fun τ ↦ w τ e idx)
      (curvilinearMultiElemRHS K Ja fSurf (w t) e idx) t) :
    HasDerivAt (fun τ ↦ multiElemDiscreteEntropy K mathEntropy (w τ))
      (∑ e, ∑ idx, tensorWeight (gllRefWeights P) idx *
        (mathEntropyVars (w t e idx) ⬝ᵥ curvilinearMultiElemRHS K Ja fSurf (w t) e idx)) t := by
  simpa only [multiElemDiscreteEntropy_def] using
    HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun idx _ ↦
      (hasDerivAt_comp_of_gradient (hode e idx) (differentiableAt_mathEntropy (hw e idx))
        (fderiv_mathEntropy (hw e idx))).const_mul _

/-- Multi-dimensional multi-element periodic **semi-discrete entropy conservation** for curvilinear
GLL DGSEM when both volume and surface fluxes use `ecFlux` (`normalECFlux`). -/
theorem hasDerivAt_multiElemDiscreteEntropy_ec_periodic {d P : ℕ} (hP : 1 ≤ P) (K : Fin d → ℕ)
    {Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    {w : ℝ → (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ} {t : ℝ}
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hw : ∀ e idx, w t e idx ∈ consAdmissibleSet d)
    (hJa_cont : ∀ e α idx l,
      Ja e α l (Function.update idx α (Fin.last P)) =
        Ja (elemWrapSucc K α e) α l (Function.update idx α 0))
    (hode : ∀ e idx, HasDerivAt (fun τ ↦ w τ e idx)
      (curvilinearMultiElemRHS K Ja normalECFlux (w t) e idx) t) :
    HasDerivAt (fun τ ↦ multiElemDiscreteEntropy K mathEntropy (w τ)) 0 t ∧
      HasDerivAt (fun τ ↦ multiElemDiscreteEntropy K physEntropy (w τ)) 0 t := by
  have hmath := hasDerivAt_multiElemDiscreteEntropy_eval K normalECFlux Ja hw hode
  have hzero :=
    sum_tensorWeight_curvilinearMultiElemRHS_entropy hP K normalECFlux hmetric hw hJa_cont
  have hiface :
      (∑ α : Fin d, ∑ e, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        faceW α idx * interfaceEntropyProd (normalConsFlux (faceNorm K Ja e α idx (Fin.last P)))
          (normalMathEntropyFlux (faceNorm K Ja e α idx (Fin.last P))) mathEntropyVars
          (normalECFlux (faceNorm K Ja e α idx (Fin.last P)))
          (w t e (Function.update idx α (Fin.last P)))
          (w t (elemWrapSucc K α e) (Function.update idx α 0))) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun idx _ ↦ by
      rw [interfaceEntropyProd_eq_zero_of_isEntropyConservative
        (isEntropyConservativeFlux_normalECFlux _) (hw _ _) (hw _ _), mul_zero]
  rw [hiface] at hzero; rw [hzero] at hmath
  refine ⟨hmath, hasDerivAt_zero_of_neg_zero (funext fun τ ↦ ?_) hmath⟩
  simp [multiElemDiscreteEntropy_def, mathEntropy_apply, Finset.sum_neg_distrib]

/-- Multi-dimensional multi-element periodic **semi-discrete mathematical entropy stability**
(`deriv ≤ 0`) under `normalRusanovECFlux` (`lamMax ≥ 0`). -/
theorem deriv_multiElemDiscreteEntropy_rusanov_periodic_nonpos {d P : ℕ} (hP : 1 ≤ P)
    (K : Fin d → ℕ)
    {Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    {lamMax : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ n, ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax n wL wR)
    {w : ℝ → (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ} {t : ℝ}
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hw : ∀ e idx, w t e idx ∈ consAdmissibleSet d)
    (hJa_cont : ∀ e α idx l,
      Ja e α l (Function.update idx α (Fin.last P)) =
        Ja (elemWrapSucc K α e) α l (Function.update idx α 0))
    (hode : ∀ e idx, HasDerivAt (fun τ ↦ w τ e idx)
      (curvilinearMultiElemRHS K Ja (fun n ↦ normalRusanovECFlux n (lamMax n)) (w t) e idx) t) :
    deriv (fun τ ↦ multiElemDiscreteEntropy K mathEntropy (w τ)) t ≤ 0 := by
  rw [(hasDerivAt_multiElemDiscreteEntropy_eval K _ Ja hw hode).deriv,
    sum_tensorWeight_curvilinearMultiElemRHS_entropy hP K
      (fun n ↦ normalRusanovECFlux n (lamMax n)) hmetric hw hJa_cont]
  refine Finset.sum_nonpos fun α _ ↦ Finset.sum_nonpos fun e _ ↦ Finset.sum_nonpos fun idx _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (Finset.prod_nonneg fun β _ ↦ (gllRefWeights_pos hP (idx β)).le)
    (interfaceEntropyProd_nonpos_of_isEntropyStable
      (isEntropyStableFlux_normalRusanovECFlux _ (hlam _)) (hw _ _) (hw _ _))

/-- Multi-dimensional multi-element periodic **semi-discrete physical entropy increase**
(`0 ≤ deriv`) under `normalRusanovECFlux` (`lamMax ≥ 0`). -/
theorem nonneg_deriv_multiElemDiscreteEntropy_rusanov_periodic_phys {d P : ℕ} (hP : 1 ≤ P)
    (K : Fin d → ℕ)
    {Ja : (∀ β : Fin d, Fin (K β)) → Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    {lamMax : (Fin d → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ n, ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax n wL wR)
    {w : ℝ → (∀ β : Fin d, Fin (K β)) → (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ} {t : ℝ}
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hw : ∀ e idx, w t e idx ∈ consAdmissibleSet d)
    (hJa_cont : ∀ e α idx l,
      Ja e α l (Function.update idx α (Fin.last P)) =
        Ja (elemWrapSucc K α e) α l (Function.update idx α 0))
    (hode : ∀ e idx, HasDerivAt (fun τ ↦ w τ e idx)
      (curvilinearMultiElemRHS K Ja (fun n ↦ normalRusanovECFlux n (lamMax n)) (w t) e idx) t) :
    0 ≤ deriv (fun τ ↦ multiElemDiscreteEntropy K physEntropy (w τ)) t :=
  nonneg_deriv_of_neg_nonpos (funext fun τ ↦ by
      simp [multiElemDiscreteEntropy_def, mathEntropy_apply, Finset.sum_neg_distrib])
    (deriv_multiElemDiscreteEntropy_rusanov_periodic_nonpos hP K hlam hmetric hw hJa_cont hode)

end MultiDimMultiElement

/-! ### 3. Non-Vacuity and Sharpness Witnesses (`P = 3`, `d = 2, 3`, Rusanov) -/

section Witnesses

/-- Curved 2D shear metric on degree-`P` GLL tensor nodes: `J a^0_0 = ξ_1`, `J a^1_0 = -ξ_0`,
and `J a^α_1 = 0`. -/
noncomputable def shearMetric2DDeg (P : ℕ) (α l : Fin 2) (idx : Fin 2 → Fin (P + 1)) : ℝ :=
  if l = 0 then (if α = 0 then gllRefNodes P (idx 1) else -gllRefNodes P (idx 0)) else 0

/-- The curved 2D shear metric `shearMetric2DDeg P` satisfies the discrete metric identities. -/
theorem satisfiesMetricIdentities_shear2DDeg (P : ℕ) :
    SatisfiesMetricIdentities (gllDiffMatrix P) (shearMetric2DDeg P) := by
  intro l idx
  fin_cases l
  · dsimp only [Fin.zero_eta]
    rw [Fin.sum_univ_two, tensorDiff_apply, tensorDiff_apply]
    have h0 : ∑ r : Fin (P + 1), gllDiffMatrix P (idx 0) r *
        shearMetric2DDeg P 0 0 (Function.update idx 0 r) = 0 := by
      have hp : ∀ r : Fin (P + 1),
          shearMetric2DDeg P 0 0 (Function.update idx 0 r) = gllRefNodes P (idx 1) :=
        fun r ↦ by simp [shearMetric2DDeg]
      simp_rw [hp, ← Finset.sum_mul, sum_gllDiffMatrix_row P (idx 0), zero_mul]
    have h1 : ∑ r : Fin (P + 1), gllDiffMatrix P (idx 1) r *
        shearMetric2DDeg P 1 0 (Function.update idx 1 r) = 0 := by
      have hp : ∀ r : Fin (P + 1),
          shearMetric2DDeg P 1 0 (Function.update idx 1 r) = -gllRefNodes P (idx 0) :=
        fun r ↦ by simp [shearMetric2DDeg]
      simp_rw [hp, ← Finset.sum_mul, sum_gllDiffMatrix_row P (idx 1), zero_mul]
    rw [h0, h1, add_zero]
  · rw [Fin.sum_univ_two, tensorDiff_apply, tensorDiff_apply]
    simp [shearMetric2DDeg]

/-- **2D `P = 3` curvilinear free-stream witness** on `shearMetric2DDeg 3` and `shearMetric2D`. -/
theorem witness_2D_curvilinear_P3_freestream :
    curvilinearFluxDiff (gllDiffMatrix 3) (shearMetric2DDeg 3) ecFlux
        (fun _ ↦ witnessConsState2D) = 0 ∧
      curvilinearFluxDiff (gllDiffMatrix 1) shearMetric2D ecFlux
        (fun _ ↦ witnessConsState2D) = 0 :=
  ⟨curvilinearFluxDiff_ecFlux_const_eq_zero witness_2D_admissible.2.1
      (satisfiesMetricIdentities_shear2DDeg 3),
    curvilinearFluxDiff_ecFlux_const_eq_zero witness_2D_admissible.2.1
      satisfiesMetricIdentities_shear2D⟩

/-- **3D `P = 3` Cartesian free-stream witness** at `witnessConsState3D`. -/
theorem witness_3D_curvilinear_P3_freestream :
    curvilinearFluxDiff (gllDiffMatrix 3) (cartesianMetric 3 3) ecFlux
      (fun _ ↦ witnessConsState3D) = 0 :=
  curvilinearFluxDiff_ecFlux_const_eq_zero witness_3D_admissible.2.1
    (satisfiesMetricIdentities_cartesianMetric 3 3)

private noncomputable def twoElemWave {d : ℕ} (P : ℕ) (k : Fin d)
    (w₀ w₁ : Fin (d + 1) → ℝ) (lam τ : ℝ) : Fin 2 → Fin (P + 1) → Fin (d + 1) → ℝ :=
  let u₀ : Fin 2 → Fin (P + 1) → Fin (d + 1) → ℝ := fun elem _ ↦ if elem = 0 then w₀ else w₁
  let fBdy := rusanovECFlux k (fun _ _ ↦ lam) w₁ w₀
  let rhs := coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
    (consFlux k) (ecFlux k) (rusanovECFlux k (fun _ _ ↦ lam)) fBdy fBdy u₀
  fun elem i ↦ u₀ elem i + τ • rhs elem i

private lemma twoElemWave_deriv_eq {d P : ℕ} (hP : 1 ≤ P) (k : Fin d)
    {w₀ w₁ : Fin (d + 1) → ℝ} (hw₀ : w₀ ∈ consAdmissibleSet d) (hw₁ : w₁ ∈ consAdmissibleSet d)
    (lam : ℝ) :
    deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy
        (twoElemWave P k w₀ w₁ lam τ)) 0 =
      interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (rusanovECFlux k (fun _ _ ↦ lam)) w₀ w₁ +
        interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (rusanovECFlux k (fun _ _ ↦ lam)) w₁ w₀ := by
  let u₀ : Fin 2 → Fin (P + 1) → Fin (d + 1) → ℝ := fun elem _ ↦ if elem = 0 then w₀ else w₁
  let fBdy := rusanovECFlux k (fun _ _ ↦ lam) w₁ w₀
  let rhs := coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
    (consFlux k) (ecFlux k) (rusanovECFlux k (fun _ _ ↦ lam)) fBdy fBdy u₀
  have h0_eq : twoElemWave P k w₀ w₁ lam 0 = u₀ := by ext elem i c; simp [twoElemWave, u₀]
  have hw_adm : ∀ elem i, twoElemWave P k w₀ w₁ lam 0 elem i ∈ consAdmissibleSet d :=
    fun elem i ↦ by rw [h0_eq]; dsimp only [u₀]; split_ifs <;> assumption
  have hode : ∀ elem i, HasDerivAt (fun τ ↦ twoElemWave P k w₀ w₁ lam τ elem i)
      (coupledFluxDiffRHS (fun _ ↦ gllRefWeights P) (fun _ ↦ gllDiffMatrix P)
        (consFlux k) (ecFlux k) (rusanovECFlux k (fun _ _ ↦ lam)) fBdy fBdy
        (twoElemWave P k w₀ w₁ lam 0) elem i) 0 := fun elem i ↦ by
    rw [h0_eq]
    have hid : HasDerivAt (fun τ : ℝ ↦ τ) 1 0 := hasDerivAt_id 0
    simpa only [twoElemWave, one_smul] using (hid.smul_const (rhs elem i)).const_add (u₀ elem i)
  have hderiv := hasDerivAt_totalDiscreteEntropy_coupled (K := 2) (N := fun _ ↦ P + 1)
    (by omega) (fun _ ↦ by omega) (fun _ ↦ isFSBPOperator_gll hP)
    (fun _ ↦ const_mem_polySubmodule P 1) (isEntropyConservativeFlux_ecFlux_math k) hw_adm
    hode (fun elem i ↦ differentiableAt_mathEntropy (hw_adm elem i))
    (fun elem i v ↦ fderiv_mathEntropy (hw_adm elem i) v)
  rw [hderiv.deriv, h0_eq, Fin.sum_univ_one]
  have hL0 : leftBoundaryState (u₀ 0) = w₀ := by
    rw [leftBoundaryState_of_pos (by omega : 0 < P + 1)]; simp [u₀]
  have hR0 : rightBoundaryState (u₀ 0) = w₀ := by
    rw [rightBoundaryState_of_pos (by omega : 0 < P + 1)]; simp [u₀]
  have hL1 : leftBoundaryState (u₀ 1) = w₁ := by
    rw [leftBoundaryState_of_pos (by omega : 0 < P + 1)]; simp [u₀]
  have hR1 : rightBoundaryState (u₀ 1) = w₁ := by
    rw [rightBoundaryState_of_pos (by omega : 0 < P + 1)]; simp [u₀]
  rw [show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl,
    show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
    show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl,
    show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl, hL0, hR0, hL1, hR1]
  dsimp only [fBdy]; rw [← interfaceEntropyProd_apply, add_comm]

private lemma witness_coupled_rusanov_dissipation {d P : ℕ} (hP : 1 ≤ P) (k : Fin d)
    {w₀ w₁ : Fin (d + 1) → ℝ} (hw₀ : w₀ ∈ consAdmissibleSet d) (hw₁ : w₁ ∈ consAdmissibleSet d)
    (hprod : interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
      (rusanovECFlux k (fun _ _ ↦ 1)) w₀ w₁ < 0) :
    deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy
        (twoElemWave P k w₀ w₁ 1 τ)) 0 < 0 ∧
      0 < deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) physEntropy
        (twoElemWave P k w₀ w₁ 1 τ)) 0 := by
  have heq := twoElemWave_deriv_eq (P := P) hP k hw₀ hw₁ 1
  have h10 := interfaceEntropyProd_rusanovECFlux_nonpos k (lamMax := fun _ _ ↦ 1) hw₁ hw₀
    zero_le_one
  have hmath : deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy
      (twoElemWave P k w₀ w₁ 1 τ)) 0 < 0 := by rw [heq]; linarith
  have hneg : (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) physEntropy
        (twoElemWave P k w₀ w₁ 1 τ)) =
      fun τ ↦ -totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy
        (twoElemWave P k w₀ w₁ 1 τ) := by
    ext τ; simp [totalDiscreteEntropy_def, discreteEntropy_def, mathEntropy_apply,
      Finset.sum_neg_distrib]
  refine ⟨hmath, ?_⟩; rw [hneg, deriv_neg_eq]; linarith

/-- **2D and 3D `P = 3` non-vacuity witnesses for strict Rusanov entropy dissipation**. -/
theorem witness_2D_3D_P3_coupled_rusanov_dissipation :
    let u₀2 : Fin 2 → Fin 4 → Fin 3 → ℝ :=
      fun elem _ ↦ if elem = 0 then primToCons 1 0 else witnessConsState2D
    let f2 := rusanovECFlux 0 (fun _ _ ↦ 1) witnessConsState2D (primToCons 1 0)
    let rhs2 := coupledFluxDiffRHS (fun _ ↦ gllRefWeights 3) (fun _ ↦ gllDiffMatrix 3)
      (consFlux 0) (ecFlux 0) (rusanovECFlux 0 (fun _ _ ↦ 1)) f2 f2 u₀2
    let w2 : ℝ → Fin 2 → Fin 4 → Fin 3 → ℝ := fun τ elem i ↦ u₀2 elem i + τ • rhs2 elem i
    let u₀3 : Fin 2 → Fin 4 → Fin 4 → ℝ :=
      fun elem _ ↦ if elem = 0 then primToCons 1 0 else witnessConsState3D
    let f3 := rusanovECFlux 0 (fun _ _ ↦ 1) witnessConsState3D (primToCons 1 0)
    let rhs3 := coupledFluxDiffRHS (fun _ ↦ gllRefWeights 3) (fun _ ↦ gllDiffMatrix 3)
      (consFlux 0) (ecFlux 0) (rusanovECFlux 0 (fun _ _ ↦ 1)) f3 f3 u₀3
    let w3 : ℝ → Fin 2 → Fin 4 → Fin 4 → ℝ := fun τ elem i ↦ u₀3 elem i + τ • rhs3 elem i
    (deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 3) mathEntropy (w2 τ)) 0 < 0 ∧
      0 < deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 3) physEntropy (w2 τ)) 0) ∧
    (deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 3) mathEntropy (w3 τ)) 0 < 0 ∧
      0 < deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 3) physEntropy (w3 τ)) 0) :=
  ⟨witness_coupled_rusanov_dissipation (by decide : 1 ≤ 3) (0 : Fin 2)
      (primToCons_mem_consAdmissibleSet one_pos 0) witness_2D_admissible.2.1
      (witness_2D_rusanovECFlux_dissipation 0).2.2.2,
    witness_coupled_rusanov_dissipation (by decide : 1 ≤ 3) (0 : Fin 3)
      (primToCons_mem_consAdmissibleSet one_pos 0) witness_3D_admissible.2.1
      (witness_3D_rusanovECFlux_dissipation 0).2.2.2⟩

/-- **Sharpness witness for negative Rusanov dissipation (`lamMax = -1 < 0`)**: violates
semi-discrete mathematical entropy stability (`0 < deriv`). -/
theorem witness_sharpness_rusanov_negDiss :
    let u₀ : Fin 2 → Fin 4 → Fin 3 → ℝ :=
      fun elem _ ↦ if elem = 0 then primToCons 1 0 else witnessConsState2D
    let fBdy := rusanovECFlux 0 (fun _ _ ↦ -1) witnessConsState2D (primToCons 1 0)
    let rhs := coupledFluxDiffRHS (fun _ ↦ gllRefWeights 3) (fun _ ↦ gllDiffMatrix 3)
      (consFlux 0) (ecFlux 0) (rusanovECFlux 0 (fun _ _ ↦ -1)) fBdy fBdy u₀
    let w : ℝ → Fin 2 → Fin 4 → Fin 3 → ℝ := fun τ elem i ↦ u₀ elem i + τ • rhs elem i
    0 < deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 3) mathEntropy (w τ)) 0 := by
  have hw₀ : primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) ∈ consAdmissibleSet 2 :=
    primToCons_mem_consAdmissibleSet one_pos 0
  have hw₁ : witnessConsState2D ∈ consAdmissibleSet 2 := witness_2D_admissible.2.1
  change 0 < deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 3) mathEntropy
    (twoElemWave 3 0 (primToCons 1 0) witnessConsState2D (-1) τ)) 0
  rw [twoElemWave_deriv_eq (P := 3) (by decide) 0 hw₀ hw₁ (-1)]
  have hpos_neg : 0 < interfaceEntropyProd (consFlux 0) (mathEntropyFlux 0) mathEntropyVars
      (rusanovECFlux 0 (fun _ _ ↦ -1)) (primToCons 1 0) witnessConsState2D := by
    have hpos1 := (witness_2D_rusanovECFlux_dissipation 0).2.2.2
    rw [interfaceEntropyProd_rusanovECFlux_eq 0 _ hw₀ hw₁] at hpos1 ⊢; linarith
  have h10 : 0 ≤ interfaceEntropyProd (consFlux 0) (mathEntropyFlux 0) mathEntropyVars
      (rusanovECFlux 0 (fun _ _ ↦ -1)) witnessConsState2D (primToCons 1 0) := by
    rw [interfaceEntropyProd_rusanovECFlux_eq 0 _ hw₁ hw₀]
    have hsum : 0 ≤ ∑ i : Fin 3, (mathEntropyVars (primToCons 1 0) i -
        mathEntropyVars witnessConsState2D i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  linarith

end Witnesses

end Papers.arxiv_2508_21427
