module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03210.ExactDesign
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.Convex.Function

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Continuous $D$-Optimal Design `(MP)` and Minimum-Volume Enclosing Ellipsoid Duality `(DMP)`

Formalizes, under standard Lean axioms, the continuous relaxation `(MP)` and MVEE dual `(DMP)`
from `Exact_D_Optimal_Revision.tex` (Sections 1.1 and 3.1, Algorithm 1 Line 2):

- **Section 3**: `IsPrimalFeasible`, `concaveOn_primalObj`, bijection with
  `ProbabilityTheory.DiscreteDesign`, Kiefer–Wolfowitz `isPrimalOptimal_iff_quadForm_le`,
  `isDualFeasible_iff_mem_quadraticEllipsoid`, `IsDualOptimal.eq`, `lagrangian`
  (`hasFDerivAt_lagrangian`), and `IsKKTPair`.
- **Section 4**: Lagrangian minimization (`lagrangian_ge_of_posDef`, `iInf_lagrangian_ereal`),
  weak duality (`primalObj_le_dualObj`, Remark 2 `weak_duality_gap_via_trace_amgm`), KKT
  equivalence `isKKTPair_iff_isPrimalOptimal_and_isDualOptimal`, strong duality
  `exists_unique_dualOptimal_and_primalOptimal`, and `initCoreWeights`.
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2507_03210

variable {n : ℕ} {κ : Type*}

/-! ### 3. Limit Problem `(MP)`, MVEE Dual `(DMP)`, Lagrangian $L_0$, and KKT Conditions -/

section PrimalDualAndKKT

theorem isPrimalFeasible_def [Fintype κ] (u : κ → ℝ) :
    IsPrimalFeasible u ↔ (∑ i : κ, u i = 1) ∧ ∀ i : κ, 0 ≤ u i := isPrimalFeasible_iff u
theorem IsPrimalFeasible.sum_eq_one [Fintype κ] {u : κ → ℝ} (h : IsPrimalFeasible u) :
    ∑ i : κ, u i = 1 := ((isPrimalFeasible_iff u).mp h).1
theorem IsPrimalFeasible.nonneg [Fintype κ] {u : κ → ℝ} (h : IsPrimalFeasible u) (i : κ) :
    0 ≤ u i := ((isPrimalFeasible_iff u).mp h).2 i
theorem IsPrimalFeasible.le_one [Fintype κ] {u : κ → ℝ} (h : IsPrimalFeasible u) (i : κ) :
    u i ≤ 1 := h.sum_eq_one ▸ Finset.single_le_sum (fun j _ ↦ h.nonneg j) (Finset.mem_univ i)
theorem IsExactFeasible.isPrimalFeasible [Fintype κ] {N : ℕ} {u : κ → ℝ}
    (h : IsExactFeasible N u) : IsPrimalFeasible u :=
  (isPrimalFeasible_iff u).mpr ⟨h.sum_eq_one, h.nonneg⟩

theorem isPrimalFeasible_zeroExtend_iff [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (u_bar : S → ℝ) : IsPrimalFeasible (zeroExtend S u_bar) ↔ IsPrimalFeasible u_bar := by
  rw [isPrimalFeasible_iff, isPrimalFeasible_iff, sum_zeroExtend]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa [i.2] using h i.1, fun h i ↦ ?_⟩
  by_cases hi : i ∈ S <;> simp [hi, h]

theorem convex_setOf_isPrimalFeasible [Fintype κ] : Convex ℝ {u : κ → ℝ | IsPrimalFeasible u} := by
  intro u hu v hv a b ha hb hab
  rw [Set.mem_ofPred_eq, isPrimalFeasible_iff]
  refine ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hu.nonneg i)) (mul_nonneg hb (hv.nonneg i))⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.sum_eq_one, hv.sum_eq_one, mul_one, hab]

theorem concaveOn_primalObj [Fintype κ] [DecidableEq κ] (X : Matrix (Fin n) κ ℝ) :
    ConcaveOn ℝ {u : κ → ℝ | (fisherMatrix X u).PosDef} (primalObj X) := by
  refine ⟨fun u hu v hv a b ha hb hab ↦ ?_, fun u hu v hv a b ha hb hab ↦ ?_⟩
  · change (fisherMatrix X (a • u + b • v)).PosDef
    rw [fisherMatrix_add, fisherMatrix_smul, fisherMatrix_smul]
    exact TauCeti.convex_setOfPred_posDef hu hv ha hb hab
  · simp only [primalObj_def, fisherMatrix_add, fisherMatrix_smul, smul_eq_mul]
    exact Matrix.log_det_convex_combination_ge hu hv ha hb hab

/-- Canonical conversion from simplex-feasible `u : κ → ℝ` to
`ProbabilityTheory.DiscreteDesign κ`. -/
noncomputable def toDiscreteDesign [Fintype κ] {u : κ → ℝ} (hu : IsPrimalFeasible u) :
    ProbabilityTheory.DiscreteDesign κ where
  weights := Finsupp.equivFunOnFinite.symm u
  nonneg i := hu.nonneg i
  sum_weights := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact hu.sum_eq_one
theorem toDiscreteDesign_def [Fintype κ] {u : κ → ℝ} (hu : IsPrimalFeasible u) :
    (toDiscreteDesign hu).weights = Finsupp.equivFunOnFinite.symm u := by
  unfold toDiscreteDesign; rfl
@[simp, grind =] theorem toDiscreteDesign_apply [Fintype κ] {u : κ → ℝ}
    (hu : IsPrimalFeasible u) (i : κ) : toDiscreteDesign hu i = u i := by
  unfold toDiscreteDesign; rfl
theorem mem_support_toDiscreteDesign_iff [Fintype κ] {u : κ → ℝ} (hu : IsPrimalFeasible u)
    {i : κ} : i ∈ (toDiscreteDesign hu).support ↔ 0 < u i := by
  rw [ProbabilityTheory.DiscreteDesign.mem_support_iff, toDiscreteDesign_apply]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hu.nonneg i) hne.symm, ne_of_gt⟩

/-- Weight-vector extraction from a `ProbabilityTheory.DiscreteDesign κ`. -/
def ofDiscreteDesign (ξ : ProbabilityTheory.DiscreteDesign κ) : κ → ℝ := fun i ↦ ξ i
theorem ofDiscreteDesign_def (ξ : ProbabilityTheory.DiscreteDesign κ) :
    ofDiscreteDesign ξ = fun i ↦ ξ i := by unfold ofDiscreteDesign; rfl
@[simp, grind =] theorem ofDiscreteDesign_apply (ξ : ProbabilityTheory.DiscreteDesign κ) (i : κ) :
    ofDiscreteDesign ξ i = ξ i := by unfold ofDiscreteDesign; rfl

theorem isPrimalFeasible_ofDiscreteDesign [Fintype κ] (ξ : ProbabilityTheory.DiscreteDesign κ) :
    IsPrimalFeasible (ofDiscreteDesign ξ) := by
  rw [isPrimalFeasible_iff]; refine ⟨?_, fun i ↦ ξ.apply_nonneg i⟩
  simpa [ofDiscreteDesign_apply] using (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    simpa [ProbabilityTheory.DiscreteDesign.mem_support_iff] using hi).symm.trans
    ξ.sum_support_eq_one

@[simp] theorem ofDiscreteDesign_toDiscreteDesign [Fintype κ] {u : κ → ℝ}
    (hu : IsPrimalFeasible u) : ofDiscreteDesign (toDiscreteDesign hu) = u := by
  ext i; rw [ofDiscreteDesign_apply, toDiscreteDesign_apply]
@[simp] theorem toDiscreteDesign_ofDiscreteDesign [Fintype κ]
    (ξ : ProbabilityTheory.DiscreteDesign κ) :
    toDiscreteDesign (isPrimalFeasible_ofDiscreteDesign ξ) = ξ :=
  DFunLike.ext _ _ fun i ↦ by rw [toDiscreteDesign_apply, ofDiscreteDesign_apply]

theorem infoMatrix_toDiscreteDesign [Fintype κ] [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    {u : κ → ℝ} (hu : IsPrimalFeasible u) :
    ProbabilityTheory.infoMatrix (col X) (toDiscreteDesign hu) = fisherMatrix X u := by
  rw [ProbabilityTheory.infoMatrix_eq_sum_of_support_subset (col X) (toDiscreteDesign hu)
      (Finset.subset_univ _), fisherMatrix_eq_sum_elemInfoMatrix]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toDiscreteDesign_apply]
theorem infoMatrix_eq_fisherMatrix_ofDiscreteDesign [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (ξ : ProbabilityTheory.DiscreteDesign κ) :
    ProbabilityTheory.infoMatrix (col X) ξ = fisherMatrix X (ofDiscreteDesign ξ) := by
  simpa using infoMatrix_toDiscreteDesign X (isPrimalFeasible_ofDiscreteDesign ξ)

section PrimalOpt
variable [Fintype κ] [DecidableEq κ]

theorem isPrimalOptimal_def (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) :
    IsPrimalOptimal X u_star ↔ IsPrimalFeasible u_star ∧ (fisherMatrix X u_star).PosDef ∧
      ∀ u : κ → ℝ, IsPrimalFeasible u → (fisherMatrix X u).PosDef →
        primalObj X u ≤ primalObj X u_star := isPrimalOptimal_iff X u_star
theorem IsPrimalOptimal.isPrimalFeasible {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ}
    (h : IsPrimalOptimal X u_star) : IsPrimalFeasible u_star :=
  ((isPrimalOptimal_iff X u_star).mp h).1
theorem IsPrimalOptimal.posDef {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ}
    (h : IsPrimalOptimal X u_star) : (fisherMatrix X u_star).PosDef :=
  ((isPrimalOptimal_iff X u_star).mp h).2.1
theorem IsPrimalOptimal.primalObj_le {X : Matrix (Fin n) κ ℝ} {u_star u : κ → ℝ}
    (h : IsPrimalOptimal X u_star) (hu : IsPrimalFeasible u)
    (hpd : (fisherMatrix X u).PosDef) : primalObj X u ≤ primalObj X u_star :=
  ((isPrimalOptimal_iff X u_star).mp h).2.2 u hu hpd

theorem isPrimalOptimal_iff_det_le (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) :
    IsPrimalOptimal X u_star ↔ IsPrimalFeasible u_star ∧ (fisherMatrix X u_star).PosDef ∧
      ∀ u : κ → ℝ, IsPrimalFeasible u →
        (fisherMatrix X u).det ≤ (fisherMatrix X u_star).det := by
  rw [isPrimalOptimal_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hpd_star ↦
    ⟨fun h u hu ↦ ?_, fun h u hu hpd ↦ (primalObj_le_primalObj_iff hpd hpd_star).mpr (h u hu)⟩
  by_cases hpd : (fisherMatrix X u).PosDef
  · exact (primalObj_le_primalObj_iff hpd hpd_star).mp (h u hu hpd)
  · have hdet0 : (fisherMatrix X u).det = 0 := by
      by_contra hne
      exact hpd ((fisherMatrix_posSemidef hu.nonneg).posDef_iff_det_ne_zero.mpr hne)
    rw [hdet0]; exact hpd_star.det_pos.le

theorem IsPrimalOptimal.det_le {X : Matrix (Fin n) κ ℝ} {u_star u : κ → ℝ}
    (h : IsPrimalOptimal X u_star) (hu : IsPrimalFeasible u) :
    (fisherMatrix X u).det ≤ (fisherMatrix X u_star).det :=
  ((isPrimalOptimal_iff_det_le X u_star).mp h).2.2 u hu

theorem isPrimalOptimal_iff_isLocallyDOptimal (X : Matrix (Fin n) κ ℝ) {u_star : κ → ℝ}
    (hu : IsPrimalFeasible u_star) :
    IsPrimalOptimal X u_star ↔
      PaperLib.ProbabilityTheory.IsLocallyDOptimal (col X) (toDiscreteDesign hu) := by
  rw [isPrimalOptimal_iff_det_le, PaperLib.ProbabilityTheory.isLocallyDOptimal_iff,
    infoMatrix_toDiscreteDesign]
  refine ⟨fun ⟨_, hpd, hle⟩ ↦ ⟨hpd, fun ξ ↦ ?_⟩, fun ⟨hpd, hle⟩ ↦ ⟨hu, hpd, fun u hu' ↦ ?_⟩⟩
  · rw [infoMatrix_eq_fisherMatrix_ofDiscreteDesign]
    exact hle (ofDiscreteDesign ξ) (isPrimalFeasible_ofDiscreteDesign ξ)
  · simpa [infoMatrix_toDiscreteDesign X hu'] using hle (toDiscreteDesign hu')

/-- Kiefer–Wolfowitz optimality criterion for `(MP)`: a simplex-feasible `u_star` with `M_* ≻ 0`
is primal optimal iff `x_iᵀ M_*⁻¹ x_i ≤ n` for all `i : κ`. -/
theorem isPrimalOptimal_iff_quadForm_le (X : Matrix (Fin n) κ ℝ) {u_star : κ → ℝ}
    (hu : IsPrimalFeasible u_star) (hpd : (fisherMatrix X u_star).PosDef) :
    IsPrimalOptimal X u_star ↔
      ∀ i : κ, col X i ⬝ᵥ ((fisherMatrix X u_star)⁻¹ *ᵥ col X i) ≤ (n : ℝ) := by
  rw [isPrimalOptimal_iff_isLocallyDOptimal X hu,
    PaperLib.ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card (col X)
      (by rwa [infoMatrix_toDiscreteDesign]),
    infoMatrix_toDiscreteDesign, Fintype.card_fin]

theorem IsPrimalOptimal.fisherMatrix_eq {X : Matrix (Fin n) κ ℝ} {u₁ u₂ : κ → ℝ}
    (h₁ : IsPrimalOptimal X u₁) (h₂ : IsPrimalOptimal X u₂) :
    fisherMatrix X u₁ = fisherMatrix X u₂ := by
  have hloc₁ := (isPrimalOptimal_iff_isLocallyDOptimal X h₁.isPrimalFeasible).mp h₁
  have hloc₂ := (isPrimalOptimal_iff_isLocallyDOptimal X h₂.isPrimalFeasible).mp h₂
  simpa [infoMatrix_toDiscreteDesign] using hloc₁.infoMatrix_eq hloc₂

theorem primalObj_exact_le_primalObj_rel {X : Matrix (Fin n) κ ℝ} {N : ℕ} {u_E u_star : κ → ℝ}
    (huE : IsExactFeasible N u_E) (hpdE : (fisherMatrix X u_E).PosDef)
    (hopt : IsPrimalOptimal X u_star) : primalObj X u_E ≤ primalObj X u_star :=
  hopt.primalObj_le huE.isPrimalFeasible hpdE
theorem det_exact_le_det_rel {X : Matrix (Fin n) κ ℝ} {N : ℕ} {u_E u_star : κ → ℝ}
    (huE : IsExactFeasible N u_E) (hopt : IsPrimalOptimal X u_star) :
    (fisherMatrix X u_E).det ≤ (fisherMatrix X u_star).det := hopt.det_le huE.isPrimalFeasible

end PrimalOpt

theorem dualObj_eq_neg_log_det (H : Matrix (Fin n) (Fin n) ℝ) :
    dualObj H = -Real.log H.det := by
  rw [dualObj_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]
theorem dualObj_inv_of_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    dualObj H⁻¹ = Real.log H.det := by
  rw [dualObj_def, Matrix.inv_eq_left_inv
    (Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'))]
@[simp] theorem dualObj_inv_fisherMatrix [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {u : κ → ℝ} (hM : (fisherMatrix X u).PosDef) :
    dualObj (fisherMatrix X u)⁻¹ = primalObj X u := by
  rw [dualObj_inv_of_posDef hM, primalObj_def]
theorem dualObj_le_dualObj_iff {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : H₁.PosDef)
    (h₂ : H₂.PosDef) : dualObj H₁ ≤ dualObj H₂ ↔ H₂.det ≤ H₁.det := by
  rw [dualObj_eq_neg_log_det, dualObj_eq_neg_log_det, neg_le_neg_iff,
    Real.log_le_log_iff h₂.det_pos h₁.det_pos]

theorem isDualFeasible_def (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsDualFeasible X H ↔ H.PosDef ∧ ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ) :=
  isDualFeasible_iff X H
theorem IsDualFeasible.posDef {X : Matrix (Fin n) κ ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDualFeasible X H) : H.PosDef := ((isDualFeasible_iff X H).mp h).1
theorem IsDualFeasible.quadForm_le {X : Matrix (Fin n) κ ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDualFeasible X H) (i : κ) : col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ) :=
  ((isDualFeasible_iff X H).mp h).2 i

/-- MVEE geometric ellipsoid characterization: for `H ≻ 0`, `vᵀ H v ≤ n` iff `v` lies in the
origin-centered ellipsoid `Matrix.quadraticEllipsoid 0 (n • H⁻¹)`. -/
theorem mem_quadraticEllipsoid_iff_dotProduct_le {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈
        Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) • H⁻¹) ↔
      v ⬝ᵥ (H *ᵥ v) ≤ (n : ℝ) := by
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero]
  change v ⬝ᵥ (((n : ℝ) • H⁻¹)⁻¹ *ᵥ v) ≤ 1 ↔ v ⬝ᵥ (H *ᵥ v) ≤ (n : ℝ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv0 : v = 0 := Subsingleton.elim v 0; subst hv0; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hinv : ((n : ℝ) • H⁻¹)⁻¹ = (n : ℝ)⁻¹ • H := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      exact Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'))
    rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hn_pos, mul_one]

/-- Geometric MVEE dual feasibility: `IsDualFeasible X H` iff `H ≻ 0` and every column `col X i`
is enclosed in `Matrix.quadraticEllipsoid 0 (n • H⁻¹)`. -/
theorem isDualFeasible_iff_mem_quadraticEllipsoid (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    IsDualFeasible X H ↔ H.PosDef ∧ ∀ i : κ,
      WithLp.toLp 2 (col X i) ∈
        Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) • H⁻¹) :=
  (isDualFeasible_iff X H).trans (and_congr_right fun hH ↦ forall_congr' fun i ↦
    (mem_quadraticEllipsoid_iff_dotProduct_le hH (col X i)).symm)

theorem convex_setOf_isDualFeasible (X : Matrix (Fin n) κ ℝ) :
    Convex ℝ {H : Matrix (Fin n) (Fin n) ℝ | IsDualFeasible X H} := by
  intro H₁ h₁ H₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isDualFeasible_iff]
  refine ⟨TauCeti.convex_setOfPred_posDef h₁.posDef h₂.posDef ha hb hab, fun i ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc a * (col X i ⬝ᵥ (H₁ *ᵥ col X i)) + b * (col X i ⬝ᵥ (H₂ *ᵥ col X i))
      ≤ a * (n : ℝ) + b * (n : ℝ) := add_le_add
        (mul_le_mul_of_nonneg_left (h₁.quadForm_le i) ha)
        (mul_le_mul_of_nonneg_left (h₂.quadForm_le i) hb)
    _ = (n : ℝ) := by rw [← add_mul, hab, one_mul]

theorem isDualOptimal_def (X : Matrix (Fin n) κ ℝ) (H_star : Matrix (Fin n) (Fin n) ℝ) :
    IsDualOptimal X H_star ↔ IsDualFeasible X H_star ∧
      ∀ H : Matrix (Fin n) (Fin n) ℝ, IsDualFeasible X H → dualObj H_star ≤ dualObj H :=
  isDualOptimal_iff X H_star
theorem IsDualOptimal.isDualFeasible {X : Matrix (Fin n) κ ℝ}
    {H_star : Matrix (Fin n) (Fin n) ℝ} (h : IsDualOptimal X H_star) :
    IsDualFeasible X H_star := ((isDualOptimal_iff X H_star).mp h).1
theorem IsDualOptimal.posDef {X : Matrix (Fin n) κ ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDualOptimal X H_star) : H_star.PosDef := h.isDualFeasible.posDef
theorem IsDualOptimal.quadForm_le {X : Matrix (Fin n) κ ℝ} {H_star : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDualOptimal X H_star) (i : κ) : col X i ⬝ᵥ (H_star *ᵥ col X i) ≤ (n : ℝ) :=
  h.isDualFeasible.quadForm_le i
theorem IsDualOptimal.dualObj_le {X : Matrix (Fin n) κ ℝ} {H_star H : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDualOptimal X H_star) (hH : IsDualFeasible X H) : dualObj H_star ≤ dualObj H :=
  ((isDualOptimal_iff X H_star).mp h).2 H hH

theorem isDualOptimal_iff_det_ge (X : Matrix (Fin n) κ ℝ) (H_star : Matrix (Fin n) (Fin n) ℝ) :
    IsDualOptimal X H_star ↔ IsDualFeasible X H_star ∧
      ∀ H : Matrix (Fin n) (Fin n) ℝ, IsDualFeasible X H → H.det ≤ H_star.det :=
  (isDualOptimal_iff X H_star).trans (and_congr_right fun hfeas ↦
    forall₂_congr fun _ hH ↦ dualObj_le_dualObj_iff hfeas.posDef hH.posDef)

/-- Uniqueness of the MVEE dual optimal matrix `H_star`. -/
theorem IsDualOptimal.eq {X : Matrix (Fin n) κ ℝ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsDualOptimal X H₁) (h₂ : IsDualOptimal X H₂) : H₁ = H₂ :=
  Matrix.eq_of_isMinOn_neg_log_det (convex_setOf_isDualFeasible X)
    h₁.isDualFeasible h₂.isDualFeasible h₁.posDef h₂.posDef
    (fun B hB _ ↦ by simpa only [dualObj_eq_neg_log_det] using h₁.dualObj_le hB)
    (fun B hB _ ↦ by simpa only [dualObj_eq_neg_log_det] using h₂.dualObj_le hB)

theorem lagrangian_eq_dualObj_add_trace_sub [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (u : κ → ℝ) :
    lagrangian X H u = dualObj H + (H * fisherMatrix X u).trace - (n : ℝ) * ∑ i : κ, u i := by
  rw [lagrangian_def, trace_mul_fisherMatrix]
  have hsum : (∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))) =
      (∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i))) - (n : ℝ) * ∑ i : κ, u i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (n : ℝ)]
  linarith

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- Fréchet derivative of `H ↦ lagrangian X H u` at `H ≻ 0` (`hH.isHermitian`), giving
`ΔH ↦ ((-H⁻¹ + fisherMatrix X u) * ΔH).trace` and matching `\nabla_H L_0(H, u) = 0`. -/
theorem hasFDerivAt_lagrangian [Fintype κ] [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (u : κ → ℝ) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ lagrangian X M u)
      ((⟨Matrix.traceLinearMap (Fin n) ℝ ℝ, continuous_id.matrix_trace⟩ :
          Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (-H⁻¹ + fisherMatrix X u))) H := by
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.traceLinearMap (Fin n) ℝ ℝ, continuous_id.matrix_trace⟩
  let mulCLM (A : Matrix (Fin n) (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) A
  have hsum := ((Matrix.hasFDerivAt_log_det_of_posDef hH).neg.add
    (trCLM.comp (mulCLM (fisherMatrix X u))).hasFDerivAt).sub_const ((n : ℝ) * ∑ i : κ, u i)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M ↦ ?_)).congr_fderiv ?_
  · rw [lagrangian_eq_dualObj_add_trace_sub, dualObj_eq_neg_log_det, Matrix.trace_mul_comm]
    rfl
  · ext ΔH
    change -(H⁻¹ * ΔH).trace + (fisherMatrix X u * ΔH).trace =
      ((-H⁻¹ + fisherMatrix X u) * ΔH).trace
    rw [add_mul, neg_mul, Matrix.trace_add, Matrix.trace_neg]

theorem fderiv_lagrangian_apply [Fintype κ] [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (u : κ → ℝ)
    (ΔH : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ lagrangian X M u) H ΔH =
      ((-H⁻¹ + fisherMatrix X u) * ΔH).trace :=
  DFunLike.congr_fun (hasFDerivAt_lagrangian X hH u).fderiv ΔH

end OperatorNorm

section KKT
variable [Fintype κ] [DecidableEq κ]

theorem isKKTPair_def (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsKKTPair X u H ↔
      H.PosDef ∧ (∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ)) ∧ (∀ i : κ, 0 ≤ u i) ∧
        (∀ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0) ∧
        (-H⁻¹ + fisherMatrix X u = 0) := isKKTPair_iff X u H
theorem IsKKTPair.posDef {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u H) : H.PosDef := ((isKKTPair_iff X u H).mp h).1
theorem IsKKTPair.quadForm_le {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) (i : κ) :
    col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ) := ((isKKTPair_iff X u H).mp h).2.1 i
theorem IsKKTPair.isDualFeasible {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) : IsDualFeasible X H :=
  (isDualFeasible_iff X H).mpr ⟨h.posDef, h.quadForm_le⟩
theorem IsKKTPair.nonneg {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u H) (i : κ) : 0 ≤ u i := ((isKKTPair_iff X u H).mp h).2.2.1 i
theorem IsKKTPair.comp_slack {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) (i : κ) :
    u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0 := ((isKKTPair_iff X u H).mp h).2.2.2.1 i
theorem IsKKTPair.stat_eq {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h : IsKKTPair X u H) : -H⁻¹ + fisherMatrix X u = 0 := ((isKKTPair_iff X u H).mp h).2.2.2.2
theorem IsKKTPair.fisherMatrix_eq_inv {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) : fisherMatrix X u = H⁻¹ :=
  eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h.stat_eq)
theorem IsKKTPair.fisherMatrix_posDef {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) : (fisherMatrix X u).PosDef := by
  rw [h.fisherMatrix_eq_inv]; exact h.posDef.inv
theorem IsKKTPair.inv_fisherMatrix_eq {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) : (fisherMatrix X u)⁻¹ = H := by
  rw [h.fisherMatrix_eq_inv]
  exact Matrix.inv_eq_left_inv
    (Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr h.posDef.det_pos.ne'))
theorem IsKKTPair.quadForm_eq_of_pos {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) {i : κ} (hi : 0 < u i) :
    col X i ⬝ᵥ (H *ᵥ col X i) = (n : ℝ) := by
  rcases mul_eq_zero.mp (h.comp_slack i) with hu0 | hsub
  · exact absurd hu0 hi.ne'
  · exact sub_eq_zero.mp hsub

theorem sum_eq_one_of_isKKTPair [NeZero n] {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) : ∑ i : κ, u i = 1 := by
  have hsum0 : ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ h.comp_slack i
  have htr : ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i)) = (n : ℝ) := by
    rw [← trace_mul_fisherMatrix, h.fisherMatrix_eq_inv,
      Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr h.posDef.det_pos.ne')]
    simp [Matrix.trace_one]
  have hexp : (∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))) =
      (n : ℝ) * (1 - ∑ i : κ, u i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htr]; ring
  rw [hexp] at hsum0
  exact (mul_eq_zero.mp hsum0).elim (fun hn ↦ absurd hn (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    fun h1 ↦ by linarith

theorem IsKKTPair.isPrimalFeasible [NeZero n] {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (h : IsKKTPair X u H) : IsPrimalFeasible u :=
  (isPrimalFeasible_iff u).mpr ⟨sum_eq_one_of_isKKTPair h, h.nonneg⟩

end KKT
end PrimalDualAndKKT

/-! ### 4. Lagrangian Minimization, Weak Duality, and Strong Primal-Dual Optimality -/

section DualityTheorems
section MainDuality
variable [Fintype κ] [DecidableEq κ]

theorem lagrangian_inv_fisherMatrix {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hM : (fisherMatrix X u).PosDef) :
    lagrangian X (fisherMatrix X u)⁻¹ u = primalObj X u + (n : ℝ) * (1 - ∑ i : κ, u i) := by
  rw [lagrangian_eq_dualObj_add_trace_sub, dualObj_inv_fisherMatrix hM,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), Matrix.trace_one,
    Fintype.card_fin]; ring

private lemma lagrangian_sub_min_eq {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hM : (fisherMatrix X u).PosDef) (H : Matrix (Fin n) (Fin n) ℝ) :
    lagrangian X H u - (primalObj X u + (n : ℝ) * (1 - ∑ i : κ, u i)) =
      (Real.log ((fisherMatrix X u)⁻¹).det +
        ((((fisherMatrix X u)⁻¹)⁻¹) * (H - (fisherMatrix X u)⁻¹)).trace) - Real.log H.det := by
  set M := fisherMatrix X u
  have hinv2 : (M⁻¹)⁻¹ = M :=
    Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))
  have htr : (M * (H - M⁻¹)).trace = (H * M).trace - (n : ℝ) := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
      Matrix.trace_sub, Matrix.trace_mul_comm M H, Matrix.trace_one, Fintype.card_fin]
  rw [lagrangian_eq_dualObj_add_trace_sub, dualObj_eq_neg_log_det, hinv2, htr, primalObj_def,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]; ring

theorem lagrangian_ge_of_posDef {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hM : (fisherMatrix X u).PosDef) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    primalObj X u + (n : ℝ) * (1 - ∑ i : κ, u i) ≤ lagrangian X H u := by
  linarith [Matrix.log_det_le_add_trace_mul_sub hM.inv hH, lagrangian_sub_min_eq hM H]

theorem eq_inv_fisherMatrix_iff_lagrangian_eq {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hM : (fisherMatrix X u).PosDef) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    H = (fisherMatrix X u)⁻¹ ↔
      lagrangian X H u = primalObj X u + (n : ℝ) * (1 - ∑ i : κ, u i) := by
  have hdiff := lagrangian_sub_min_eq hM H
  rw [eq_comm, ← Matrix.log_det_eq_add_trace_mul_sub_iff hM.inv hH]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Extended-real Lagrangian infimum over `{H | H.PosDef}` for arbitrary nonnegative weights `u`:
equals `ln det (X U Xᵀ) + n (1 - ∑ i, u_i)` when `X U Xᵀ ≻ 0`, and `-∞` (`⊥`) when singular. -/
theorem iInf_lagrangian_ereal (X : Matrix (Fin n) κ ℝ) {u : κ → ℝ} (hu : ∀ i : κ, 0 ≤ u i) :
    (⨅ H : {H : Matrix (Fin n) (Fin n) ℝ // H.PosDef}, (lagrangian X H.1 u : EReal)) =
      -Matrix.negLogDetEReal (fisherMatrix X u) +
        (((n : ℝ) * (1 - ∑ i : κ, u i) : ℝ) : EReal) := by
  set M := fisherMatrix X u
  by_cases hM : M.PosDef
  · rw [Matrix.negLogDetEReal_of_posDef hM, ← EReal.coe_neg, neg_neg, ← EReal.coe_add,
      ← primalObj_def]
    exact le_antisymm
      (le_trans (iInf_le _ ⟨M⁻¹, hM.inv⟩) (by rw [lagrangian_inv_fisherMatrix hM]))
      (le_iInf fun H ↦ EReal.coe_le_coe_iff.mpr (lagrangian_ge_of_posDef hM H.2))
  · rw [Matrix.negLogDetEReal_of_not_posDef hM, EReal.neg_top, EReal.bot_add]
    obtain ⟨v, hv_ne, hvM⟩ : ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ (M *ᵥ v) = 0 := by
      have hnot := mt (Matrix.posDef_iff_dotProduct_mulVec (M := M)).mpr hM
      rw [not_and, not_forall] at hnot
      obtain ⟨v, hv⟩ := hnot (fisherMatrix_isHermitian X u)
      rw [not_imp, star_trivial, not_lt] at hv
      exact ⟨v, hv.1, le_antisymm hv.2 (by simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (fisherMatrix_posSemidef hu)).2 v)⟩
    have hvv_pos : 0 < v ⬝ᵥ v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
      exact lt_of_lt_of_le (mul_self_pos.mpr hj)
        (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ j))
    have htr_zero : (ProbabilityTheory.elemInfoMatrix v * M).trace = 0 := by
      rw [Matrix.trace_mul_comm, ProbabilityTheory.trace_mul_elemInfoMatrix, hvM]
    let C : ℝ := M.trace - (n : ℝ) * ∑ i : κ, u i
    have hle_all : ∀ r : ℝ,
        (⨅ H : {H : Matrix (Fin n) (Fin n) ℝ // H.PosDef}, (lagrangian X H.1 u : EReal)) ≤
          (r : EReal) := fun r ↦ by
      let t : ℝ := Real.exp (C - r + 1) / (v ⬝ᵥ v)
      let Ht : Matrix (Fin n) (Fin n) ℝ := 1 + t • ProbabilityTheory.elemInfoMatrix v
      have hHt_pd : Ht.PosDef := Matrix.PosDef.one.add_posSemidef
        ((ProbabilityTheory.elemInfoMatrix_posSemidef v).smul (div_pos (Real.exp_pos _) hvv_pos).le)
      have hHt_det : Ht.det = 1 + Real.exp (C - r + 1) := by
        rw [PaperLib.ProbabilityTheory.det_add_smul_elemInfoMatrix Matrix.PosDef.one t v]
        simp [t, hvv_pos.ne']
      have hHt_tr : (Ht * M).trace = M.trace := by simp [Ht, Matrix.add_mul, htr_zero]
      have hlog_gt : C - r + 1 < Real.log Ht.det := by
        rw [hHt_det]; simpa only [Real.log_exp] using
          Real.log_lt_log (Real.exp_pos (C - r + 1)) (lt_one_add (Real.exp (C - r + 1)))
      refine (iInf_le _ ⟨Ht, hHt_pd⟩).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [lagrangian_eq_dualObj_add_trace_sub, dualObj_eq_neg_log_det, hHt_tr]; linarith
    rw [eq_bot_iff]
    generalize (⨅ H : {H : Matrix (Fin n) (Fin n) ℝ // H.PosDef},
      (lagrangian X H.1 u : EReal)) = z at hle_all
    induction z using EReal.rec with
    | bot => exact le_rfl
    | coe x => exact absurd (EReal.coe_le_coe_iff.mp (hle_all (x - 1))) (by linarith)
    | top => exact absurd (top_le_iff.mp (hle_all 0)) (EReal.coe_ne_top 0)

omit [DecidableEq κ] in
private lemma lagrangian_le_dualObj_of_feasible {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hu : IsPrimalFeasible u) (hH : IsDualFeasible X H) :
    lagrangian X H u ≤ dualObj H := by
  rw [lagrangian_def]
  have hsum : ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hu.nonneg i) (sub_nonpos.mpr (hH.quadForm_le i))
  linarith

/-- **Weak duality** (`primalObj ≤ dualObj`) for primal-feasible `u` (`X U Xᵀ ≻ 0`) and
dual-feasible `H`. -/
theorem primalObj_le_dualObj {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef) (hH : IsDualFeasible X H) :
    primalObj X u ≤ dualObj H := by
  have hlow := lagrangian_ge_of_posDef hM hH.posDef
  rw [hu.sum_eq_one, sub_self, mul_zero, add_zero] at hlow
  exact hlow.trans (lagrangian_le_dualObj_of_feasible hu hH)

theorem weak_duality_gap_nonneg {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : IsDualFeasible X H) : 0 ≤ -Real.log H.det - Real.log (fisherMatrix X u).det := by
  have h := primalObj_le_dualObj hu hM hH
  rw [primalObj_def, dualObj_eq_neg_log_det] at h; linarith

/-- Trace upper bound `trace(H X U Xᵀ) ≤ n` for primal-feasible `u` and dual-feasible `H`. -/
theorem trace_mul_fisherMatrix_le {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hu : IsPrimalFeasible u) (hH : IsDualFeasible X H) :
    (H * fisherMatrix X u).trace ≤ (n : ℝ) := by
  rw [trace_mul_fisherMatrix]
  calc ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i))
      ≤ ∑ i : κ, u i * (n : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hH.quadForm_le i) (hu.nonneg i)
    _ = (n : ℝ) := by rw [← Finset.sum_mul, hu.sum_eq_one, one_mul]

/-- Spectral AM-GM log-determinant inequality for a product of two positive-definite matrices:
`-ln det(H M) ≥ -n ln(trace(H M) / n)`. -/
theorem neg_log_det_mul_ge_neg_mul_log_trace_div [NeZero n] {H M : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (hM : M.PosDef) :
    -(n : ℝ) * Real.log ((H * M).trace / (n : ℝ)) ≤ -Real.log (H * M).det := by
  obtain ⟨C, hC⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hH
  set C₀ : Matrix (Fin n) (Fin n) ℝ := (C : Matrix (Fin n) (Fin n) ℝ)
  set W : Matrix (Fin n) (Fin n) ℝ := C₀ᵀ * M * C₀
  have hCt_inj : Function.Injective (fun v : Fin n → ℝ ↦ v ᵥ* C₀ᵀ) := fun x y hxy ↦ by
    have hmul : C₀ᵀ * (C₀⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, show C₀⁻¹ * C₀ = 1 by simp [C₀], Matrix.transpose_one]
    simpa [Matrix.vecMul_vecMul, hmul] using congrArg (· ᵥ* (C₀⁻¹)ᵀ) hxy
  have hW : W.PosDef := by
    simpa [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.mul_mul_conjTranspose_same (B := C₀ᵀ) hCt_inj
  have hW_det : W.det = (H * M).det := by
    rw [Matrix.det_mul, Matrix.det_mul, ← hC, Matrix.det_mul, Matrix.det_mul]; ring
  have hW_tr : W.trace = (H * M).trace := by
    dsimp only [W]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hC]
  have hW_tr_pos : 0 < W.trace := (hW.eigenvalues_pos 0).trans_le (by
    simpa [hW.isHermitian.trace_eq_sum_eigenvalues] using
      Finset.single_le_sum (fun i _ ↦ (hW.eigenvalues_pos i).le) (Finset.mem_univ 0))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set c : ℝ := (n : ℝ) / W.trace
  have htan := Matrix.log_det_le_trace_sub_card (hW.smul (div_pos hn_pos hW_tr_pos))
  have htr_cW : (c • W).trace = (n : ℝ) := by
    rw [Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ hW_tr_pos.ne']
  have hlog_cW : Real.log (c • W).det =
      -(n : ℝ) * Real.log (W.trace / (n : ℝ)) + Real.log W.det := by
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_pos (div_pos hn_pos hW_tr_pos) n).ne' hW.det_pos.ne',
      Real.log_pow, show (n : ℝ) / W.trace = (W.trace / (n : ℝ))⁻¹ from (inv_div W.trace n).symm,
      Real.log_inv]
    ring
  rw [htr_cW, Fintype.card_fin, sub_self, hlog_cW, hW_tr, hW_det] at htan; linarith

/-- Direct Remark 2 proof of weak duality via trace AM-GM (`Matrix.log_det_le_trace_sub_card`):
`-ln det H - ln det (X U Xᵀ) = -ln det (H X U Xᵀ) ≥ -n ln (trace(H X U Xᵀ) / n) ≥ 0`. -/
theorem weak_duality_gap_via_trace_amgm {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : IsDualFeasible X H) : 0 ≤ -Real.log H.det - Real.log (fisherMatrix X u).det := by
  rw [show -Real.log H.det - Real.log (fisherMatrix X u).det =
      -Real.log (H * fisherMatrix X u).det by
    rw [Matrix.det_mul, Real.log_mul hH.posDef.det_pos.ne' hM.det_pos.ne']; ring]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let _ : NeZero n := ⟨hn.ne'⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_le : Real.log ((H * fisherMatrix X u).trace / (n : ℝ)) ≤ 0 := by
      refine Real.log_nonpos (div_nonneg ?_ hn_pos.le)
        ((div_le_one hn_pos).mpr (trace_mul_fisherMatrix_le hu hH))
      rw [trace_mul_fisherMatrix]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu.nonneg i) (by simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH.posDef.posSemidef).2 (col X i))
    exact (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn_pos.le) hlog_le).trans
      (neg_log_det_mul_ge_neg_mul_log_trace_div hH.posDef hM)

theorem primalObj_eq_dualObj_iff_eq_inv {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : IsDualFeasible X H) : primalObj X u = dualObj H ↔ H = (fisherMatrix X u)⁻¹ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ (dualObj_inv_fisherMatrix hM).symm⟩
  have hlow := lagrangian_ge_of_posDef hM hH.posDef
  have hupp := lagrangian_le_dualObj_of_feasible hu hH
  rw [hu.sum_eq_one, sub_self, mul_zero, add_zero] at hlow
  rw [eq_inv_fisherMatrix_iff_lagrangian_eq hM hH.posDef, hu.sum_eq_one, sub_self, mul_zero,
    add_zero]
  linarith

theorem primalObj_eq_dualObj_iff_isKKTPair {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hu : IsPrimalFeasible u) (hM : (fisherMatrix X u).PosDef)
    (hH : IsDualFeasible X H) : primalObj X u = dualObj H ↔ IsKKTPair X u H := by
  rw [isKKTPair_iff]
  refine ⟨fun heq ↦ ?_, fun hkkt ↦ (primalObj_eq_dualObj_iff_eq_inv hu hM hH).mpr
    ((isKKTPair_iff X u H).mpr hkkt).inv_fisherMatrix_eq.symm⟩
  have hH_eq : H = (fisherMatrix X u)⁻¹ := (primalObj_eq_dualObj_iff_eq_inv hu hM hH).mp heq
  have hlag_eq : lagrangian X H u = dualObj H := by
    rw [hH_eq, lagrangian_inv_fisherMatrix hM, hu.sum_eq_one, sub_self, mul_zero, add_zero,
      dualObj_inv_fisherMatrix hM]
  have hsum0 : ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0 := by
    rw [lagrangian_def] at hlag_eq; linarith
  have hcomp : ∀ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hu.nonneg j) (sub_nonpos.mpr (hH.quadForm_le j))).mp
      hsum0 i (Finset.mem_univ i)
  have hinv2 : H⁻¹ = fisherMatrix X u := by
    rw [hH_eq]; exact Matrix.inv_eq_left_inv
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))
  exact ⟨hH.posDef, hH.quadForm_le, hu.nonneg, hcomp, by rw [hinv2, neg_add_cancel]⟩

/-- **KKT Primal-Dual Optimality Equivalence**: when `n ≥ 1`, `(u, H)` satisfies `IsKKTPair X u H`
iff `u` is primal optimal for `(MP)` and `H` is dual optimal for `(DMP)`. -/
theorem isKKTPair_iff_isPrimalOptimal_and_isDualOptimal [NeZero n] (X : Matrix (Fin n) κ ℝ)
    (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsKKTPair X u H ↔ IsPrimalOptimal X u ∧ IsDualOptimal X H := by
  constructor
  · intro hkkt
    have hu := hkkt.isPrimalFeasible; have hM := hkkt.fisherMatrix_posDef
    have hH := hkkt.isDualFeasible
    have hgap0 := (primalObj_eq_dualObj_iff_isKKTPair hu hM hH).mpr hkkt
    rw [isPrimalOptimal_iff, isDualOptimal_iff]
    exact ⟨⟨hu, hM, fun u' hu' hM' ↦ (primalObj_le_dualObj hu' hM' hH).trans_eq hgap0.symm⟩,
      ⟨hH, fun H' hH' ↦ hgap0.symm.trans_le (primalObj_le_dualObj hu hM hH')⟩⟩
  · rintro ⟨hu_opt, hH_opt⟩
    have hkw := (isPrimalOptimal_iff_quadForm_le X hu_opt.isPrimalFeasible hu_opt.posDef).mp hu_opt
    have hMinv_feas : IsDualFeasible X (fisherMatrix X u)⁻¹ :=
      (isDualFeasible_iff X _).mpr ⟨hu_opt.posDef.inv, hkw⟩
    have hle₁ : dualObj H ≤ primalObj X u := by
      simpa [dualObj_inv_fisherMatrix hu_opt.posDef] using hH_opt.dualObj_le hMinv_feas
    exact (primalObj_eq_dualObj_iff_isKKTPair hu_opt.isPrimalFeasible hu_opt.posDef
      hH_opt.isDualFeasible).mp
      (le_antisymm
        (primalObj_le_dualObj hu_opt.isPrimalFeasible hu_opt.posDef hH_opt.isDualFeasible)
        hle₁)

/-- **Existence, Uniqueness, and Strong Duality** for `(MP)`–`(DMP)` under full row rank. -/
theorem exists_unique_dualOptimal_and_primalOptimal [NeZero n] {X : Matrix (Fin n) κ ℝ}
    (hX : X.rank = n) :
    (∃! H_star : Matrix (Fin n) (Fin n) ℝ, IsDualOptimal X H_star) ∧
      ∃ (H_star : Matrix (Fin n) (Fin n) ℝ) (u_star : κ → ℝ),
        IsDualOptimal X H_star ∧ IsPrimalOptimal X u_star ∧
          fisherMatrix X u_star = H_star⁻¹ ∧ dualObj H_star = primalObj X u_star ∧
          IsKKTPair X u_star H_star := by
  have hspan : Submodule.span ℝ (Set.range (col X)) = ⊤ := (rank_eq_iff_span_col_eq_top X).mp hX
  have hne_κ : Nonempty κ := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hfin : Module.finrank ℝ (Fin n → ℝ) = 0 := by
      rw [← finrank_top ℝ (Fin n → ℝ), ← hspan, Set.range_eq_empty _, Submodule.span_empty,
        finrank_bot]
    simp only [Module.finrank_fin_fun] at hfin; exact NeZero.ne n hfin
  let _ : TopologicalSpace κ := ⊥
  have _ : DiscreteTopology κ := ⟨rfl⟩
  obtain ⟨ξ_star, hξ_opt⟩ :=
    PaperLib.ProbabilityTheory.exists_isLocallyDOptimal_of_compact (col X)
      continuous_of_discreteTopology hspan
  let u_star : κ → ℝ := ofDiscreteDesign ξ_star
  have hu_feas : IsPrimalFeasible u_star := isPrimalFeasible_ofDiscreteDesign ξ_star
  have hu_opt : IsPrimalOptimal X u_star := by
    rw [isPrimalOptimal_iff_isLocallyDOptimal X hu_feas, toDiscreteDesign_ofDiscreteDesign]
    exact hξ_opt
  let H_star : Matrix (Fin n) (Fin n) ℝ := (fisherMatrix X u_star)⁻¹
  have hH_feas : IsDualFeasible X H_star := (isDualFeasible_iff X H_star).mpr
    ⟨hu_opt.posDef.inv, (isPrimalOptimal_iff_quadForm_le X hu_feas hu_opt.posDef).mp hu_opt⟩
  have hsd : dualObj H_star = primalObj X u_star := dualObj_inv_fisherMatrix hu_opt.posDef
  have hkkt : IsKKTPair X u_star H_star :=
    (primalObj_eq_dualObj_iff_isKKTPair hu_feas hu_opt.posDef hH_feas).mp hsd.symm
  have hH_opt : IsDualOptimal X H_star :=
    ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal X u_star H_star).mp hkkt).2
  exact ⟨⟨H_star, hH_opt, fun H' hH' ↦ hH'.eq hH_opt⟩,
    ⟨H_star, u_star, hH_opt, hu_opt, hkkt.fisherMatrix_eq_inv, hsd, hkkt⟩⟩

/-- Canonical uniform initial weights `1 / n` supported on `initCoreSubset hX` for initializing
column generation (Algorithm 1 Line 2). -/
noncomputable def initCoreWeights {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    κ → ℝ := zeroExtend (initCoreSubset hX) (fun _ ↦ (1 : ℝ) / (n : ℝ))
theorem initCoreWeights_def {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    initCoreWeights hX = zeroExtend (initCoreSubset hX) (fun _ ↦ (1 : ℝ) / (n : ℝ)) := by
  unfold initCoreWeights; rfl
theorem pos_initCoreWeights_iff [NeZero n] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) (i : κ) :
    0 < initCoreWeights hX i ↔ i ∈ initCoreSubset hX := by
  rw [initCoreWeights_def]
  by_cases hi : i ∈ initCoreSubset hX <;> simp [hi, Nat.cast_pos.mpr (NeZero.pos n)]
@[simp] theorem initCoreWeights_primalSupport [NeZero n] {X : Matrix (Fin n) κ ℝ}
    (hX : X.rank = n) : primalSupport (initCoreWeights hX) = initCoreSubset hX := by
  ext i; rw [mem_primalSupport_iff, pos_initCoreWeights_iff]
theorem isPrimalFeasible_initCoreWeights [NeZero n] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    IsPrimalFeasible (initCoreWeights hX) := by
  rw [initCoreWeights_def, isPrimalFeasible_zeroExtend_iff, isPrimalFeasible_iff]
  refine ⟨?_, fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg n)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, initCoreSubset_card hX,
    nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
theorem isExactFeasible_initCoreWeights [NeZero n] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    IsExactFeasible n (initCoreWeights hX) := by
  have hpf := isPrimalFeasible_initCoreWeights hX
  rw [isExactFeasible_iff]
  refine ⟨NeZero.pos n, hpf.sum_eq_one, hpf.nonneg, fun i ↦ ?_⟩
  rw [initCoreWeights_def]
  by_cases hi : i ∈ initCoreSubset hX
  · exact ⟨1, by rw [zeroExtend_apply_mem _ _ hi,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)), Int.cast_one]⟩
  · exact ⟨0, by rw [zeroExtend_apply_notMem _ _ hi, zero_mul, Int.cast_zero]⟩
theorem fisherMatrix_initCoreWeights_posDef [NeZero n] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    (fisherMatrix X (initCoreWeights hX)).PosDef := by
  rw [fisherMatrix_posDef_iff_span_support_eq_top X (isPrimalFeasible_initCoreWeights hX).nonneg,
    eq_top_iff, ← (rank_eq_iff_span_col_eq_top _).mp (initCoreSubset_rank hX)]
  refine Submodule.span_mono ?_; rintro _ ⟨j, rfl⟩
  exact ⟨j.1, (pos_initCoreWeights_iff hX j.1).mpr j.2, rfl⟩

end MainDuality

/-- Specialization of `exists_unique_dualOptimal_and_primalOptimal` to `κ = Fin m`. -/
theorem exists_unique_dualOptimal_and_primalOptimal_fin {n m : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X.rank = n) :
    (∃! H_star : Matrix (Fin n) (Fin n) ℝ, IsDualOptimal X H_star) ∧
      ∃ (H_star : Matrix (Fin n) (Fin n) ℝ) (u_star : Fin m → ℝ),
        IsDualOptimal X H_star ∧ IsPrimalOptimal X u_star ∧
          fisherMatrix X u_star = H_star⁻¹ ∧ dualObj H_star = primalObj X u_star ∧
          IsKKTPair X u_star H_star := exists_unique_dualOptimal_and_primalOptimal hX

end DualityTheorems
end Papers.arxiv_2507_03210
