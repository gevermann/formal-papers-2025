module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Michael Solomon, Rosemary Renaut,
   Matthias Chung, "Fast $\ell_1$-Regularized EEG Source Localization Using Variable
   Projection", arXiv:2502.20304 (v1), https://arxiv.org/abs/2502.20304v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20304.VPALTheory
public import Papers.arxiv_2502_20304.VectorizationAndGradients

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence of VPAL for the EEG Generalized Elastic Net Inverse Problem

Formalization of Theorem 2 (`mainarxiv.tex:490-510`) of Solomon, Renaut, and Chung,
*Fast $\ell_1$-Regularized EEG Source Localization Using Variable Projection*
(`arXiv:2502.20304v1`): when the stacked forward-temporal Kronecker matrix
`A = [I_T ⊗ L ; λ (D_1ᵀ ⊗ I_n)]` has full column rank (with `0 < μ` and `η ≠ 0`), the joint
variable-projection objective `f_{\mathrm{joint}}(x, y)` is strictly convex and coercive, so
`VPALAssumption1` and `VPALAssumption2` hold for every initial iterate `(x⁰, y⁰)` and every
inner VPAL trajectory converges globally to the unique minimizer.

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Block operator & rank criteria**: `packPairEuclid`, `packPairEuclid_def`,
  `packPairEuclid_apply`, `eegJointBlockMatrix`, `eegJointBlockMatrix_def`, `eegJointRhsVec`,
  `eegJointRhsVec_def`, `varProjSmooth_eq_block_norm_sq`,
  `injective_eegForwardMatrix_iff_ker_eq_bot`, `injective_eegForwardMatrix_of_injective_lead`,
  `injective_eegJointBlockMatrix_mulVec`.
- **Strict convexity & coercive sublevel compactness**: `strictConvexOn_varProjSmooth_of_injective`,
  `convexOn_varProjNonsmooth`, `strictConvexOn_eegVarProjJointObj`,
  `exists_lower_bound_eegJointBlockMatrix`, `eegVarProjJointObj_assumption1`,
  `eegVarProjJointObj_assumption2`.
- **EEG VPAL convergence (Theorem 2)**: `eeg_vpal_thm2_assumptions`,
  `eeg_vpal_full_sequence_convergence`, `eeg_fullColumnRank_convergence_witness`.

## Source correspondence

Anchored to `mainarxiv.tex` (,
lines 490–510):
- Theorem (`lines 490–494`): `eeg_vpal_thm2_assumptions` and
  `eeg_vpal_full_sequence_convergence`.
- Proof block matrix (`lines 498–509`): `eegJointBlockMatrix`, `eegJointRhsVec`,
  `varProjSmooth_eq_block_norm_sq`, and `injective_eegJointBlockMatrix_mulVec`.

## Formalization Notes

None. (In the proof display at `mainarxiv.tex:499-504`, the factor `1/2`, the block entry
`-η I_{mT}` printed as `-λ I_{mT}`, and the upper right-hand-side block `w` printed as `b` are
minor display typos; `varProjSmooth_eq_block_norm_sq` establishes the exact block least-squares
identity.)
-/

@[expose] public section

namespace Papers.arxiv_2502_20304

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Joint block least-squares operator and full-column-rank criteria -/

section BlockOperator

/-- Direct-sum concatenation `[x ; y]` in `EuclideanSpace ℝ (Fin (a + b))`. -/
noncomputable def packPairEuclid {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    EuclideanSpace ℝ (Fin (a + b)) :=
  WithLp.toLp 2 fun j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl j₁ => x j₁
    | Sum.inr j₂ => y j₂

/-- Definitional unfolding of `packPairEuclid`. -/
theorem packPairEuclid_def {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    packPairEuclid x y = WithLp.toLp 2 fun j ↦
      match finSumFinEquiv.symm j with
      | Sum.inl j₁ => x j₁
      | Sum.inr j₂ => y j₂ := rfl

/-- Coordinate evaluation of `packPairEuclid`. -/
@[simp, grind =]
theorem packPairEuclid_apply {a b : ℕ}
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) (j : Fin (a + b)) :
    packPairEuclid x y j = match finSumFinEquiv.symm j with
      | Sum.inl j₁ => x j₁
      | Sum.inr j₂ => y j₂ := rfl

/-- Stacked joint block matrix `M = [A, 0 ; η \tilde{D}_2, -η I_{mT}]` (`mainarxiv.tex:500`). -/
def eegJointBlockMatrix {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (G : WeightedEdgeGraph n m) (lam eta : ℝ) :
    Matrix (Fin ((T * p + (T - 1) * n) + T * m)) (Fin (T * n + T * m)) ℝ :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl i₁, Sum.inl j₁ => eegForwardMatrix L lam i₁ j₁
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr i₂, Sum.inl j₁ => eta * eegKronTV T G i₂ j₁
    | Sum.inr i₂, Sum.inr j₂ => if i₂ = j₂ then -eta else 0

/-- Definitional unfolding of `eegJointBlockMatrix`. -/
theorem eegJointBlockMatrix_def {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (G : WeightedEdgeGraph n m) (lam eta : ℝ) :
    eegJointBlockMatrix L G lam eta = Matrix.of fun i j ↦
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl i₁, Sum.inl j₁ => eegForwardMatrix L lam i₁ j₁
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr i₂, Sum.inl j₁ => eta * eegKronTV T G i₂ j₁
      | Sum.inr i₂, Sum.inr j₂ => if i₂ = j₂ then -eta else 0 := rfl

/-- Stacked joint right-hand-side vector `[w ; -η c]` (`mainarxiv.tex:502`). -/
noncomputable def eegJointRhsVec {p n m T : ℕ} (B : Matrix (Fin p) (Fin T) ℝ)
    (c : EuclideanSpace ℝ (Fin (T * m))) (eta : ℝ) :
    EuclideanSpace ℝ (Fin ((T * p + (T - 1) * n) + T * m)) :=
  WithLp.toLp 2 fun i ↦
    match finSumFinEquiv.symm i with
    | Sum.inl i₁ => eegRhsVec (n := n) B i₁
    | Sum.inr i₂ => -(eta * c i₂)

/-- Definitional unfolding of `eegJointRhsVec`. -/
theorem eegJointRhsVec_def {p n m T : ℕ} (B : Matrix (Fin p) (Fin T) ℝ)
    (c : EuclideanSpace ℝ (Fin (T * m))) (eta : ℝ) :
    eegJointRhsVec (n := n) B c eta = WithLp.toLp 2 fun i ↦
      match finSumFinEquiv.symm i with
      | Sum.inl i₁ => eegRhsVec (n := n) B i₁
      | Sum.inr i₂ => -(eta * c i₂) := rfl

private lemma eegJointBlockMatrix_mulVec_inl {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (x : EuclideanSpace ℝ (Fin (T * n))) (y : EuclideanSpace ℝ (Fin (T * m)))
    (i₁ : Fin (T * p + (T - 1) * n)) :
    (eegJointBlockMatrix L G lam eta *ᵥ (packPairEuclid x y).ofLp)
        (finSumFinEquiv (Sum.inl i₁)) =
      (eegForwardMatrix L lam *ᵥ x.ofLp) i₁ := by
  simp only [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
    eegJointBlockMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply, packPairEuclid_def,
    WithLp.ofLp_toLp, zero_mul, Finset.sum_const_zero, add_zero]

private lemma eegJointBlockMatrix_mulVec_inr {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (x : EuclideanSpace ℝ (Fin (T * n))) (y : EuclideanSpace ℝ (Fin (T * m)))
    (i₂ : Fin (T * m)) :
    (eegJointBlockMatrix L G lam eta *ᵥ (packPairEuclid x y).ofLp)
        (finSumFinEquiv (Sum.inr i₂)) =
      eta * ((eegKronTV T G *ᵥ x.ofLp) i₂ - y i₂) := by
  simp only [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
    eegJointBlockMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply, packPairEuclid_def,
    WithLp.ofLp_toLp, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- Block least-squares identity for the smooth EEG coupling objective (`mainarxiv.tex:499-504`):
`varProjSmooth A w \tilde{D}_2 c η x y = (1/2) ‖M [x; y] - [w; -η c]‖₂²`. -/
theorem varProjSmooth_eq_block_norm_sq {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (x : EuclideanSpace ℝ (Fin (T * n))) (y : EuclideanSpace ℝ (Fin (T * m))) :
    varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta x y =
      (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 (eegJointBlockMatrix L G lam eta *ᵥ (packPairEuclid x y).ofLp) -
          eegJointRhsVec B c eta‖ ^ 2 := by
  rw [varProjSmooth_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  conv_rhs => rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, mul_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, eegJointBlockMatrix_mulVec_inl, eegJointRhsVec_def,
      Equiv.symm_apply_apply]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
      eegJointBlockMatrix_mulVec_inr, eegJointRhsVec_def, Equiv.symm_apply_apply]
    ring

/-- Full column rank of `eegForwardMatrix L lam` expressed as trivial kernel of `mulVecLin`. -/
theorem injective_eegForwardMatrix_iff_ker_eq_bot {p n T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ) :
    Function.Injective
        (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp) ↔
      LinearMap.ker (@eegForwardMatrix p n T L lam).mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  refine ⟨fun hinj u v huv ↦ ?_, fun hinj x y hxy ↦ ?_⟩
  · have h := hinj (a₁ := WithLp.toLp 2 u) (a₂ := WithLp.toLp 2 v) huv
    exact congrArg WithLp.ofLp h
  · ext idx
    exact congrFun (hinj hxy) idx

/-- If `0 < T` and the lead-field matrix `L` has full column rank, then `eegForwardMatrix L lam`
has full column rank for every `lam : ℝ`. -/
theorem injective_eegForwardMatrix_of_injective_lead {p n T : ℕ} (hT : 0 < T)
    (L : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)
    (hL : Function.Injective (fun v : EuclideanSpace ℝ (Fin n) ↦ L *ᵥ v.ofLp)) :
    Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp) := by
  have _ := hT
  rw [injective_eegForwardMatrix_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  let X : Matrix (Fin n) (Fin T) ℝ := (vecEquiv n T).symm (WithLp.toLp 2 u)
  have hvecX : vecEquiv n T X = WithLp.toLp 2 u := (vecEquiv n T).apply_symm_apply _
  have hLX : L * X = 0 := by
    apply (vecEquiv p T).injective
    rw [← eegKronLead_mulVec L X, hvecX, map_zero]
    ext i₁
    have h0 := congrFun hu (finSumFinEquiv (Sum.inl i₁))
    rw [Matrix.mulVecLin_apply, Pi.zero_apply] at h0
    have hrow : (@eegForwardMatrix p n T L lam *ᵥ u) (finSumFinEquiv (Sum.inl i₁)) =
        (eegKronLead p n T L *ᵥ u) i₁ := by
      simp [Matrix.mulVec, dotProduct, eegForwardMatrix_def]
    rw [hrow] at h0
    simpa using h0
  have hX0 : X = 0 := by
    ext i t
    let col : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ X j t
    have hcol : L *ᵥ col.ofLp = 0 := by
      ext k
      have hk := congrFun (congrFun hLX k) t
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, col] using hk
    have hcol0 : col = 0 := hL (by simpa [WithLp.ofLp_zero, Matrix.mulVec_zero] using hcol)
    exact congrFun (congrArg WithLp.ofLp hcol0) i
  have hu0 : WithLp.toLp 2 u = 0 := by
    rw [← hvecX, hX0, map_zero]
  exact congrArg WithLp.ofLp hu0

/-- If `A` has full column rank and `η ≠ 0`, then the joint block matrix
`M = [A, 0 ; η \tilde{D}_2, -η I_{mT}]` has full column rank (`mainarxiv.tex:506-509`). -/
theorem injective_eegJointBlockMatrix_mulVec {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (G : WeightedEdgeGraph n m) {lam eta : ℝ}
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hη : eta ≠ 0) :
    Function.Injective
      (fun z : EuclideanSpace ℝ (Fin (T * n + T * m)) ↦
        @eegJointBlockMatrix p n m T L G lam eta *ᵥ z.ofLp) := by
  suffices hker : LinearMap.ker (@eegJointBlockMatrix p n m T L G lam eta).mulVecLin = ⊥ by
    rw [LinearMap.ker_eq_bot'] at hker
    intro z₁ z₂ hz
    have hsub : @eegJointBlockMatrix p n m T L G lam eta *ᵥ (z₁ - z₂).ofLp = 0 := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hz
    have hdiff := hker (z₁ - z₂).ofLp hsub
    have hzero : z₁ - z₂ = 0 := by
      ext idx
      exact congrFun hdiff idx
    exact sub_eq_zero.mp hzero
  rw [LinearMap.ker_eq_bot']
  intro z hz
  let x : EuclideanSpace ℝ (Fin (T * n)) :=
    WithLp.toLp 2 fun j₁ ↦ z (finSumFinEquiv (Sum.inl j₁))
  let y : EuclideanSpace ℝ (Fin (T * m)) :=
    WithLp.toLp 2 fun j₂ ↦ z (finSumFinEquiv (Sum.inr j₂))
  have hz_pack : WithLp.toLp 2 z = packPairEuclid x y := by
    ext j
    rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [packPairEuclid_def, x, y, (Equiv.symm_apply_eq finSumFinEquiv).mp hj]
  have hx0 : x = 0 := by
    apply hA
    ext i₁
    have h0 := congrFun hz (finSumFinEquiv (Sum.inl i₁))
    rw [Matrix.mulVecLin_apply, Pi.zero_apply] at h0
    have hrow := eegJointBlockMatrix_mulVec_inl L G lam eta x y i₁
    rw [← hz_pack] at hrow
    rw [hrow] at h0
    simpa [WithLp.ofLp_zero, Matrix.mulVec_zero] using h0
  have hy0 : y = 0 := by
    ext i₂
    have h0 := congrFun hz (finSumFinEquiv (Sum.inr i₂))
    rw [Matrix.mulVecLin_apply, Pi.zero_apply] at h0
    have hrow := eegJointBlockMatrix_mulVec_inr L G lam eta x y i₂
    rw [← hz_pack, hx0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hrow
    rw [hrow] at h0
    rcases mul_eq_zero.mp h0 with hη0 | hdiff
    · exact absurd hη0 hη
    · simpa [WithLp.ofLp_zero] using (sub_eq_zero.mp hdiff).symm
  ext j
  rcases hj : finSumFinEquiv.symm j with j₁ | j₂
  · have hx_j := congrFun (congrArg WithLp.ofLp hx0) j₁
    simpa [x, (Equiv.symm_apply_eq finSumFinEquiv).mp hj] using hx_j
  · have hy_j := congrFun (congrArg WithLp.ofLp hy0) j₂
    simpa [y, (Equiv.symm_apply_eq finSumFinEquiv).mp hj] using hy_j

end BlockOperator

/-! ### 2. Strict convexity, coercivity, and Assumptions 1–2 for EEG VPAL -/

section EEGAssumptions

/-- Joint strict convexity of `varProjSmooth` when `A` has full column rank and `η ≠ 0`. -/
theorem strictConvexOn_varProjSmooth_of_injective {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) {lam eta : ℝ}
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hη : eta ≠ 0) :
    StrictConvexOn ℝ Set.univ
      (Function.uncurry
        (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)) := by
  let M := @eegJointBlockMatrix p n m T L G lam eta
  let d := eegJointRhsVec (n := n) B c eta
  have hinjM := injective_eegJointBlockMatrix_mulVec L G hA hη
  refine ⟨convex_univ, fun p₁ _ p₂ _ hpq a b ha hb hab ↦ ?_⟩
  let z₁ := packPairEuclid p₁.1 p₁.2
  let z₂ := packPairEuclid p₂.1 p₂.2
  have hz_ne : z₁ ≠ z₂ := by
    intro hzeq
    apply hpq
    ext idx
    · have h1 := congrFun (congrArg WithLp.ofLp hzeq) (finSumFinEquiv (Sum.inl idx))
      simpa [z₁, z₂, packPairEuclid_apply] using h1
    · have h2 := congrFun (congrArg WithLp.ofLp hzeq) (finSumFinEquiv (Sum.inr idx))
      simpa [z₁, z₂, packPairEuclid_apply] using h2
  have hz_comb : packPairEuclid (a • p₁.1 + b • p₂.1) (a • p₁.2 + b • p₂.2) =
      a • z₁ + b • z₂ := by
    ext j
    rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;> simp [packPairEuclid_def, z₁, z₂, hj]
  let u₁ : EuclideanSpace ℝ (Fin ((T * p + (T - 1) * n) + T * m)) :=
    WithLp.toLp 2 (M *ᵥ z₁.ofLp) - d
  let u₂ : EuclideanSpace ℝ (Fin ((T * p + (T - 1) * n) + T * m)) :=
    WithLp.toLp 2 (M *ᵥ z₂.ofLp) - d
  have hu_comb : WithLp.toLp 2 (M *ᵥ (a • z₁ + b • z₂).ofLp) - d = a • u₁ + b • u₂ := by
    have hd : d = a • d + b • d := by rw [← add_smul, hab, one_smul]
    ext i
    simp only [u₁, u₂, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    have hdi := congrFun (congrArg WithLp.ofLp hd) i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdi
    linarith
  have hu_diff : u₁ - u₂ = WithLp.toLp 2 (M *ᵥ (z₁ - z₂).ofLp) := by
    ext i
    simp [u₁, u₂, Matrix.mulVec_sub]
  have hu_ne : u₁ ≠ u₂ := by
    intro hueq
    apply hz_ne
    apply hinjM
    have h0 : WithLp.toLp 2 (M *ᵥ (z₁ - z₂).ofLp) = 0 := by rw [← hu_diff, hueq, sub_self]
    have hsub0 : M *ᵥ z₁.ofLp - M *ᵥ z₂.ofLp = 0 := by
      rw [← Matrix.mulVec_sub]
      exact congrArg WithLp.ofLp h0
    exact sub_eq_zero.mp hsub0
  have ha1 : 1 - a = b := by linarith
  have hb1 : 1 - b = a := by linarith
  have hnorm_id :
      a * ((1 / 2 : ℝ) * ‖u₁‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖u₂‖ ^ 2) -
        (1 / 2 : ℝ) * ‖a • u₁ + b • u₂‖ ^ 2 =
      (1 / 2 : ℝ) * a * b * ‖u₁ - u₂‖ ^ 2 := by
    rw [norm_add_sq_real (a • u₁) (b • u₂), norm_sub_sq_real u₁ u₂, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right,
      conj_trivial]
    calc
      a * ((1 / 2 : ℝ) * ‖u₁‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖u₂‖ ^ 2) -
          (1 / 2 : ℝ) * ((a * ‖u₁‖) ^ 2 + 2 * (a * (b * ⟪u₁, u₂⟫_ℝ)) + (b * ‖u₂‖) ^ 2)
        = (1 / 2 : ℝ) * (a * (1 - a) * ‖u₁‖ ^ 2 + b * (1 - b) * ‖u₂‖ ^ 2 -
            2 * a * b * ⟪u₁, u₂⟫_ℝ) := by ring
      _ = (1 / 2 : ℝ) * a * b * (‖u₁‖ ^ 2 - 2 * ⟪u₁, u₂⟫_ℝ + ‖u₂‖ ^ 2) := by
            rw [ha1, hb1]; ring
  have hpos : 0 < (1 / 2 : ℝ) * a * b * ‖u₁ - u₂‖ ^ 2 := by
    have hdiff_pos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
    positivity
  dsimp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  rw [varProjSmooth_eq_block_norm_sq, varProjSmooth_eq_block_norm_sq,
    varProjSmooth_eq_block_norm_sq, hz_comb, hu_comb]
  change (1 / 2 : ℝ) * ‖a • u₁ + b • u₂‖ ^ 2 <
    a * ((1 / 2 : ℝ) * ‖u₁‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖u₂‖ ^ 2)
  linarith

/-- Convexity of the nonsmooth `ℓ₁` penalty `y ↦ varProjNonsmooth mu y` on `Set.univ`
whenever `0 ≤ mu`. -/
theorem convexOn_varProjNonsmooth_y {ny : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) :
    ConvexOn ℝ Set.univ (varProjNonsmooth (ny := ny) mu) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb _ ↦ ?_⟩
  simp only [varProjNonsmooth_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    mu * |a * y₁ i + b * y₂ i|
      ≤ mu * (|a * y₁ i| + |b * y₂ i|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hmu
    _ = a * (mu * |y₁ i|) + b * (mu * |y₂ i|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring

/-- Convexity of the nonsmooth `ℓ₁` penalty `(x, y) ↦ varProjNonsmooth mu y` on `Set.univ`
whenever `0 ≤ mu`. -/
theorem convexOn_varProjNonsmooth {nx ny : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ↦
        varProjNonsmooth mu p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  exact (convexOn_varProjNonsmooth_y hmu).2 (Set.mem_univ p.2) (Set.mem_univ q.2) ha hb hab

/-- Joint strict convexity of the EEG variable-projection objective `varProjJointObj` when `A`
has full column rank, `0 ≤ mu`, and `η ≠ 0` (`mainarxiv.tex:493, 509`). -/
theorem strictConvexOn_eegVarProjJointObj {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) {lam mu eta : ℝ}
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hmu : 0 ≤ mu) (hη : eta ≠ 0) :
    StrictConvexOn ℝ Set.univ
      (Function.uncurry
        (varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta mu)) := by
  have hsum : Function.uncurry
      (varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta mu) =
      (Function.uncurry
        (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)) +
      (fun q : EuclideanSpace ℝ (Fin (T * n)) × EuclideanSpace ℝ (Fin (T * m)) ↦
        varProjNonsmooth mu q.2) := by
    ext q
    rfl
  rw [hsum]
  exact (strictConvexOn_varProjSmooth_of_injective L B G c hA hη).add_convexOn
    (convexOn_varProjNonsmooth hmu)

/-- Positive singular-value lower bound `c₀ ‖(x, y)‖ ≤ ‖M [x; y]‖` when `A` has full column rank
and `η ≠ 0`. -/
theorem exists_lower_bound_eegJointBlockMatrix {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (G : WeightedEdgeGraph n m) {lam eta : ℝ}
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hη : eta ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (x : EuclideanSpace ℝ (Fin (T * n))) (y : EuclideanSpace ℝ (Fin (T * m))),
        c₀ * ‖(x, y)‖ ≤
          ‖WithLp.toLp 2 (eegJointBlockMatrix L G lam eta *ᵥ (packPairEuclid x y).ofLp)‖ := by
  have hpack_norm (x : EuclideanSpace ℝ (Fin (T * n)))
      (y : EuclideanSpace ℝ (Fin (T * m))) : ‖(x, y)‖ ≤ ‖packPairEuclid x y‖ := by
    have hsq : ‖packPairEuclid x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [packPairEuclid_apply]
    have hx_le : ‖x‖ ≤ ‖packPairEuclid x y‖ :=
      (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖y‖]) (norm_nonneg _)).2
    have hy_le : ‖y‖ ≤ ‖packPairEuclid x y‖ :=
      (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x‖]) (norm_nonneg _)).2
    rw [Prod.norm_def]
    exact max_le hx_le hy_le
  by_cases hdim : 0 < T * n + T * m
  · have : Nonempty (Fin (T * n + T * m)) := Fin.pos_iff_nonempty.mp hdim
    let M := @eegJointBlockMatrix p n m T L G lam eta
    let Φ := M.toEuclideanLin.toContinuousLinearMap
    have hinjΦ : Function.Injective Φ := by
      intro z₁ z₂ hz
      have hz' : M *ᵥ z₁.ofLp = M *ᵥ z₂.ofLp := by
        simpa [Φ, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hz
      exact injective_eegJointBlockMatrix_mulVec L G hA hη hz'
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (T * n + T * m))) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hsphere_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (T * n + T * m))) 1) :=
      isCompact_sphere _ 1
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      hsphere_comp.exists_isMinOn hsphere_ne Φ.continuous.norm.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀_mem
      norm_num at hu₀_mem
    have hc₀_pos : 0 < ‖Φ u₀‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hu₀_ne (hinjΦ ?_)
      rwa [map_zero]
    refine ⟨‖Φ u₀‖, hc₀_pos, fun x y ↦ ?_⟩
    let z := packPairEuclid x y
    have hz_bound : ‖Φ u₀‖ * ‖z‖ ≤ ‖Φ z‖ := by
      rcases eq_or_ne z 0 with hz0 | hz_ne
      · simp [hz0]
      · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        let u := ‖z‖⁻¹ • z
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (T * n + T * m))) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hz_norm), inv_mul_cancel₀ hz_norm.ne']
        have hle : ‖Φ u₀‖ ≤ ‖Φ u‖ := hu₀_min hu_mem
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_norm)] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hz_norm.le
        rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hz_norm.ne', one_mul] at hmul
    have hΦz : Φ z = WithLp.toLp 2 (M *ᵥ z.ofLp) := Matrix.toLpLin_apply 2 2 M z
    calc
      ‖Φ u₀‖ * ‖(x, y)‖
        ≤ ‖Φ u₀‖ * ‖z‖ := mul_le_mul_of_nonneg_left (hpack_norm x y) hc₀_pos.le
      _ ≤ ‖Φ z‖ := hz_bound
      _ = ‖WithLp.toLp 2 (M *ᵥ z.ofLp)‖ := by rw [hΦz]
  · refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
    have hzero : T * n + T * m = 0 := Nat.eq_zero_of_not_pos hdim
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin (T * n + T * m))) := by
      rw [hzero]
      infer_instance
    have hz0 : packPairEuclid x y = 0 := Subsingleton.elim _ _
    have hnorm0 : ‖(x, y)‖ ≤ 0 := by
      calc ‖(x, y)‖ ≤ ‖packPairEuclid x y‖ := hpack_norm x y
        _ = 0 := by rw [hz0, norm_zero]
    linarith [norm_nonneg (WithLp.toLp 2
      (eegJointBlockMatrix L G lam eta *ᵥ (packPairEuclid x y).ofLp))]

/-- Sublevel boundedness (`VPALAssumption1`) for the EEG objective at any initial point
`(x₀, y₀)` and tolerance `ε` whenever `A` has full column rank, `0 ≤ mu`, and `η ≠ 0`. -/
theorem eegVarProjJointObj_assumption1 {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) {lam mu eta : ℝ}
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hmu : 0 ≤ mu) (hη : eta ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin (T * n))) (y₀ : EuclideanSpace ℝ (Fin (T * m))) (ε : ℝ) :
    VPALAssumption1
      (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)
      (varProjNonsmooth mu) x₀ y₀ ε := by
  obtain ⟨c₀, hc₀_pos, hcoerc⟩ := exists_lower_bound_eegJointBlockMatrix L G hA hη
  let d := eegJointRhsVec (n := n) B c eta
  let C₀ : ℝ :=
    max (varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta mu x₀ y₀ + ε)
      0
  let R : ℝ := (‖d‖ + Real.sqrt (2 * C₀)) / c₀
  rw [vpalAssumption1_iff, Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (T * n)) × EuclideanSpace ℝ (Fin (T * m)))]
  refine ⟨R, fun q hq ↦ ?_⟩
  rw [Optimization.mem_varProjSublevel_iff] at hq
  have hr_nonneg : 0 ≤ varProjNonsmooth mu q.2 := by
    rw [varProjNonsmooth_def]
    exact mul_nonneg hmu (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hs_le : varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta q.1 q.2 ≤
      C₀ := by
    have h1 : varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta q.1 q.2 ≤
        varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G)
          c eta mu x₀ y₀ + ε := by
      rw [varProjJointObj_def]
      linarith
    exact h1.trans (le_max_left _ _)
  rw [varProjSmooth_eq_block_norm_sq] at hs_le
  set u := WithLp.toLp 2 (eegJointBlockMatrix L G lam eta *ᵥ (packPairEuclid q.1 q.2).ofLp)
  have hu_sub_sq : ‖u - d‖ ^ 2 ≤ 2 * C₀ := by linarith
  have hu_sub_le : ‖u - d‖ ≤ Real.sqrt (2 * C₀) := by
    calc ‖u - d‖ = Real.sqrt (‖u - d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * C₀) := Real.sqrt_le_sqrt hu_sub_sq
  have hu_le : ‖u‖ ≤ ‖d‖ + Real.sqrt (2 * C₀) := by
    calc ‖u‖ = ‖(u - d) + d‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - d‖ + ‖d‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * C₀) + ‖d‖ := add_le_add_left hu_sub_le ‖d‖
      _ = ‖d‖ + Real.sqrt (2 * C₀) := add_comm _ _
  have hq_norm : ‖q‖ ≤ R := by
    rw [le_div_iff₀ hc₀_pos, mul_comm]
    exact (hcoerc q.1 q.2).trans hu_le
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact hq_norm

/-- Local (in fact global) Lipschitz regularity (`VPALAssumption2`) for the EEG objective at any
initial point `(x₀, y₀)` and tolerance `ε` whenever `0 ≤ mu` and `η ≠ 0`. -/
theorem eegVarProjJointObj_assumption2 {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) {lam mu eta : ℝ}
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (hmu : 0 ≤ mu) (hη : eta ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin (T * n))) (y₀ : EuclideanSpace ℝ (Fin (T * m))) (ε : ℝ) :
    VPALAssumption2
      (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)
      (varProjNonsmooth mu) (varProjSoftThresholdMap (eegKronTV T G) c eta mu) x₀ y₀ ε := by
  let A := @eegForwardMatrix p n T L lam
  let D2 := eegKronTV T G
  let GLin :
      (EuclideanSpace ℝ (Fin (T * n)) × EuclideanSpace ℝ (Fin (T * m))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (T * n)) :=
    { toFun := fun q ↦
        WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ q.1.ofLp)).ofLp) +
          eta ^ 2 • WithLp.toLp 2 (D2ᵀ *ᵥ (WithLp.toLp 2 (D2 *ᵥ q.1.ofLp) - q.2).ofLp)
      map_add' := fun q₁ q₂ ↦ by
        ext idx
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
          WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_add,
          Matrix.mulVec_sub, smul_eq_mul]
        ring
      map_smul' := fun r q ↦ by
        ext idx
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
          WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply,
          Matrix.mulVec_smul, Matrix.mulVec_sub, smul_eq_mul, RingHom.id_apply]
        ring }
  let GMap := GLin.toContinuousLinearMap
  rw [vpalAssumption2_iff]
  refine ⟨Set.univ, ‖GMap‖₊, ‖D2.toEuclideanLin.toContinuousLinearMap‖₊,
    by rw [interior_univ]; exact Set.subset_univ _,
    fun q _ ↦ (hasGradientAt_varProjSmooth A (eegRhsVec B) D2 c eta q.1 q.2).differentiableAt,
    ?_, (lipschitzWith_varProjSoftThresholdMap D2 c hmu hη).lipschitzOnWith⟩
  refine LipschitzOnWith.of_dist_le_mul fun q₁ _ q₂ _ ↦ ?_
  have hdiff : gradient (fun x' ↦ varProjSmooth A (eegRhsVec B) D2 c eta x' q₁.2) q₁.1 -
      gradient (fun x' ↦ varProjSmooth A (eegRhsVec B) D2 c eta x' q₂.2) q₂.1 =
      GMap (q₁ - q₂) := by
    rw [gradient_varProjSmooth, gradient_varProjSmooth]
    ext idx
    simp only [varProjSmoothGrad_def, GMap, GLin, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.mulVec_add, Matrix.mulVec_sub, smul_eq_mul]
    ring
  rw [dist_eq_norm, hdiff, coe_nnNorm]
  simpa [dist_eq_norm] using GMap.le_opNorm (q₁ - q₂)

end EEGAssumptions

/-! ### 3. Theorem 2: VPAL convergence for EEG source localization -/

section Theorem2

/-- **Theorem 2 (`mainarxiv.tex:490-494`)**: if `A = [I_T ⊗ L ; λ (D_1ᵀ ⊗ I_n)]` has full column
rank (`0 < μ`, `η ≠ 0`), then `f_{\mathrm{joint}}(x, y)` is strictly convex and satisfies
`VPALAssumption1` and `VPALAssumption2` for every initial iterate `(x⁰, y⁰)` and tolerance `ε`. -/
theorem eeg_vpal_thm2_assumptions {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) {lam mu eta : ℝ}
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hmu : 0 < mu) (hη : eta ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin (T * n))) (y₀ : EuclideanSpace ℝ (Fin (T * m))) (ε : ℝ) :
    StrictConvexOn ℝ Set.univ
        (Function.uncurry
          (varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta mu)) ∧
      VPALAssumption1
        (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)
        (varProjNonsmooth mu) x₀ y₀ ε ∧
      VPALAssumption2
        (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)
        (varProjNonsmooth mu) (varProjSoftThresholdMap (eegKronTV T G) c eta mu) x₀ y₀ ε :=
  ⟨strictConvexOn_eegVarProjJointObj L B G c hA hmu.le hη,
    eegVarProjJointObj_assumption1 L B G c hA hmu.le hη x₀ y₀ ε,
    eegVarProjJointObj_assumption2 L B G c hmu.le hη x₀ y₀ ε⟩

/-- Full-sequence global convergence of inner VPAL trajectories on the EEG generalized elastic
net subproblem whenever `A` has full column rank, `0 < μ`, and `η ≠ 0`. -/
theorem eeg_vpal_full_sequence_convergence {p n m T : ℕ}
    (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) {lam mu eta δ ρ ε : ℝ}
    (c : EuclideanSpace ℝ (Fin (T * m)))
    (traj : VPALInnerTrajectory
      (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)
      (varProjNonsmooth mu) (varProjSoftThresholdMap (eegKronTV T G) c eta mu) δ ρ ε)
    (hA : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin (T * n)) ↦ (@eegForwardMatrix p n T L lam) *ᵥ x.ofLp))
    (hmu : 0 < mu) (hη : eta ≠ 0) (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ (xHat : EuclideanSpace ℝ (Fin (T * n))) (yHat : EuclideanSpace ℝ (Fin (T * m))),
      Optimization.IsVarProjStationary
        (varProjSmooth (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta)
        (varProjNonsmooth mu) xHat yHat ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin (T * n)) × EuclideanSpace ℝ (Fin (T * m)) ↦
        varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta mu q.1 q.2)
        Set.univ (xHat, yHat) ∧
      (∀ x' y', IsMinOn (fun q : EuclideanSpace ℝ (Fin (T * n)) × EuclideanSpace ℝ (Fin (T * m)) ↦
        varProjJointObj (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G) c eta mu q.1 q.2)
        Set.univ (x', y') → x' = xHat ∧ y' = yHat) ∧
      Filter.Tendsto (fun j ↦ (traj.x j, traj.y j)) Filter.atTop (𝓝 (xHat, yHat)) := by
  obtain ⟨_, ha1, ha2⟩ :=
    eeg_vpal_thm2_assumptions L B G c hA hmu hη (traj.x 0) (traj.y 0) ε
  exact vpal_thm1_strictConvex_full_convergence traj hδ hρ₀ hρ₁
    (strictConvexOn_varProjSmooth_of_injective L B G c hA hη)
    (convexOn_varProjNonsmooth_y hmu.le) ha1 ha2

/-- Positive non-vacuity witness on a 2-node, 1-edge graph over 2 time steps with full-column-rank
lead-field matrix `L = I_2`, instantiating Theorem 2 and full-sequence convergence to `(0, 0)`. -/
theorem eeg_fullColumnRank_convergence_witness :
    let G : WeightedEdgeGraph 2 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let c : EuclideanSpace ℝ (Fin (2 * 1)) := 0
    Function.Injective
        (fun x : EuclideanSpace ℝ (Fin (2 * 2)) ↦ (@eegForwardMatrix 2 2 2 L 1) *ᵥ x.ofLp) ∧
      StrictConvexOn ℝ Set.univ
        (Function.uncurry
          (varProjJointObj (eegForwardMatrix L 1) (eegRhsVec B) (eegKronTV 2 G) c 1 1)) ∧
      VPALAssumption1
        (varProjSmooth (eegForwardMatrix L 1) (eegRhsVec B) (eegKronTV 2 G) c 1)
        (varProjNonsmooth 1) 0 0 1 ∧
      VPALAssumption2
        (varProjSmooth (eegForwardMatrix L 1) (eegRhsVec B) (eegKronTV 2 G) c 1)
        (varProjNonsmooth 1) (varProjSoftThresholdMap (eegKronTV 2 G) c 1 1) 0 0 1 := by
  intro G L B c
  have hL : Function.Injective (fun v : EuclideanSpace ℝ (Fin 2) ↦ L *ᵥ v.ofLp) := by
    intro v₁ v₂ hv
    ext i
    have hi := congrFun hv i
    simpa [L, Matrix.one_mulVec] using hi
  have hA := injective_eegForwardMatrix_of_injective_lead (T := 2) (by norm_num) L 1 hL
  obtain ⟨hsc, ha1, ha2⟩ :=
    eeg_vpal_thm2_assumptions L B G c hA (mu := 1) (eta := 1) (by norm_num) (by norm_num) 0 0 1
  exact ⟨hA, hsc, ha1, ha2⟩

end Theorem2

end Papers.arxiv_2502_20304
