module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_08616.Smoothing

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Implicit-Function Derivatives and Main Monotonicity Theorems for Linear GBT

Differential monotonicity analysis, main monotonicity theorems, and non-vacuity / counterexample
witnesses for Linear Generalized Bradley–Terry (GBT) models under standard Lean axioms:

1. **Implicit-function smoothness and derivative formulas on `[0, ∞)` and `[0, 1]`**:
   `contDiffOn_betaStarOpSmooth`, `contDiffOn_thetaStarOpSmooth`, `contDiffAt_thetaStarOpSmooth`,
   `hasDerivWithinAt_thetaStarOpSmooth_update` (with coordinatewise, same-orientation, and
   reversed-orientation specializations), `hasDerivAt_thetaStarOpSmooth_update`,
   `hasDerivWithinAt_thetaStarOpSmooth_append`, `hasDerivAt_thetaStarOpSmooth_append`,
   `thetaStarOpSmooth_one_sub_zero_eq_integral`, together with the `[0, 1]` interpolation API
   (`contDiffOn_betaStarSmooth`, `contDiffOn_thetaStarSmooth`,
   `hasDerivWithinAt_thetaStarSmooth_update`, `hasDerivWithinAt_thetaStarSmooth_append`,
   `thetaStarSmooth_one_sub_zero_eq_integral`) and the signed update counterexample
   `not_literal_update_deriv_sign_fin2`.
2. **Main monotonicity theorems**:
   `linearGBT_monotone_of_isGoodEmbedding`, `linearGBT_monotone_of_isDiffusionEmbedding`,
   `classicalGBT_monotone`, `linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity`, and
   `linearGBT_monotone_of_isOneHotEncoding`.
3. **Non-monotonicity counterexample and intended-domain generalization witnesses**:
   `introCounterexampleEmb`, `not_isMonotoneModel_introExample`,
   `exists_intended_domain_generalization_witness` (on `Set.univ`), and
   `exists_intended_domain_icc_witness` (jointly inhabiting `AppendInfinitelyFavors`,
   `UpdateFavors`, classical GBT non-generalization, monotonicity, and positive generalization on
   `Set.Icc (-1) 1` with `bernoulliIccRootLaw`).

## Main declarations

- `contDiffOn_betaStarOpSmooth`, `contDiffAt_betaStarOpSmooth`, `contDiffOn_thetaStarOpSmooth`,
  `contDiffAt_thetaStarOpSmooth`, `hasDerivWithinAt_thetaStarOpSmooth_general`,
  `hasDerivWithinAt_thetaStarOpSmooth_update`, `hasDerivAt_thetaStarOpSmooth_update`,
  `hasDerivWithinAt_thetaStarOpSmooth_update_apply`,
  `hasDerivWithinAt_thetaStarOpSmooth_update_same`,
  `hasDerivWithinAt_thetaStarOpSmooth_update_rev`,
  `hasDerivWithinAt_thetaStarOpSmooth_append`, `hasDerivAt_thetaStarOpSmooth_append`,
  `hasDerivWithinAt_thetaStarOpSmooth_append_apply`,
  `thetaStarOpSmooth_one_sub_zero_eq_integral`.
- `contDiffOn_betaStarSmooth`, `contDiffOn_thetaStarSmooth`,
  `hasDerivWithinAt_thetaStarSmooth_update`, `hasDerivWithinAt_thetaStarSmooth_append`,
  `not_literal_update_deriv_sign_fin2`, `thetaStarSmooth_one_sub_zero_eq_integral`.
- `linearGBT_monotone_of_isGoodEmbedding`, `linearGBT_monotone_of_isDiffusionEmbedding`,
  `classicalGBT_monotone`, `linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity`,
  `linearGBT_monotone_of_isOneHotEncoding`.
- `introCounterexampleEmb`, `not_isMonotoneModel_introExample`,
  `exists_intended_domain_generalization_witness`, `exists_intended_domain_icc_witness`.

## Source correspondence

- `introduction.tex` (lines 21–29): `introCounterexampleEmb`,
  `not_isMonotoneModel_introExample`.
- `monotonicity.tex` (lines 120–160): `classicalGBT_monotone`
  (Proposition 1).
- `learning.tex` (lines 110–159):
  `linearGBT_monotone_of_isDiffusionEmbedding` (Theorem 1),
  `linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity` (Theorem 2),
  `linearGBT_monotone_of_isOneHotEncoding`.
- `heat.tex` (lines 58–189):
  `contDiffOn_thetaStarOpSmooth`, `hasDerivWithinAt_thetaStarOpSmooth_update`,
  `hasDerivWithinAt_thetaStarOpSmooth_append` (Lemma 1),
  `thetaStarOpSmooth_one_sub_zero_eq_integral`,
  `linearGBT_monotone_of_isGoodEmbedding` (Theorem 3).
- `app_differential.tex` (lines 1–90):
  `contDiffOn_betaStarOpSmooth`, `hasDerivWithinAt_thetaStarOpSmooth_update`,
  `hasDerivWithinAt_thetaStarOpSmooth_append`.
- `app_theoonehot.tex` (lines 1–55):
  `linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity`.

## Formalization Notes

- In `heat.tex` (lines 46, 86–92, 109, 118, `arXiv:2506.08616`),
  the update operation `update(n, r)` replaces the raw value `r_n` of `D_n = (a_n, b_n, r_n)` by
  `r`, whereas the derivative formula writes `(r - s) · e_a^T (I + X(L + H))⁻¹ X e_{ab}` for
  `D_n ≃ (a, b, s)`. When `D_n` is stored in the reversed orientation `(b, a, -s)`, updating the
  stored value from `-s` to `r` yields `(b, a, r) ≃ (a, b, -r)` and produces the prefactor
  `(-r - s) = (r_n - r)` rather than `r - s` (`not_literal_update_deriv_sign_fin2`,
  `hasDerivWithinAt_thetaStarOpSmooth_update_rev`).
-/

@[expose] public section

open Matrix Real Set Filter
open scoped ComplexOrder Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2506_08616

/-! ### 1. Implicit-function smoothness and derivative formulas on `[0, ∞)` and `[0, 1]` -/

section ImplicitFunctionDerivatives

variable {Alt Feat : Type*} [Fintype Alt] [DecidableEq Alt] [Fintype Feat] [DecidableEq Feat]
  {R : Set ℝ}

omit [DecidableEq Alt] [Fintype Feat] in
private lemma posDef_reg_add_sandwich [Finite Feat] {σ : ℝ} (hσ : 0 < σ) (x : Matrix Feat Alt ℝ)
    {M : Matrix Alt Alt ℝ} (hM : M.PosSemidef) :
    ((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) + x * M * xᵀ).PosDef := by
  cases nonempty_fintype Feat
  have h1 : ((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ)).PosDef := PosDef.one.smul (by positivity)
  have h2 : (x * M * xᵀ).PosSemidef := by
    have hHerm : (x * M * xᵀ).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose,
        isHermitian_iff_isSymm.mp hM.isHermitian, Matrix.mul_assoc]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
    change 0 ≤ w ⬝ᵥ ((x * M * xᵀ) *ᵥ w)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simpa using hM.dotProduct_mulVec_nonneg (xᵀ *ᵥ w)
  exact PosDef.add_posSemidef h1 h2

private noncomputable def opHessianMatrix (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ)
    (β : EuclideanSpace ℝ Feat) : Matrix Feat Feat ℝ :=
  (1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
    x * (L + (empiricalHessian f D (linearScore x β) +
      lam • opPerturbationHessian f op (linearScore x β))) * xᵀ

private lemma opHessianMatrix_posDef (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam)
    (β : EuclideanSpace ℝ Feat) :
    (opHessianMatrix f σ x L D op lam β).PosDef := by
  have hH : (empiricalHessian f D (linearScore x β) +
      lam • opPerturbationHessian f op (linearScore x β)).PosSemidef :=
    ((isLaplacian_empiricalHessian f D _).add
      ((isLaplacian_opPerturbationHessian f op _).smul hlam)).posSemidef
  exact posDef_reg_add_sandwich hσ x (hL.add hH)

private noncomputable def hessianMatrix (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) : Matrix Feat Feat ℝ :=
  (1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
    x * (L + ((1 - t) • empiricalHessian f D₀ (linearScore x β) +
      t • empiricalHessian f D₁ (linearScore x β))) * xᵀ

private lemma hessianMatrix_posDef (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (β : EuclideanSpace ℝ Feat) :
    (hessianMatrix f σ x L D₀ D₁ t β).PosDef := by
  have hHt : ((1 - t) • empiricalHessian f D₀ (linearScore x β) +
      t • empiricalHessian f D₁ (linearScore x β)).PosSemidef :=
    ((isLaplacian_empiricalHessian f D₀ _).posSemidef.smul (sub_nonneg.mpr ht₁)).add
      ((isLaplacian_empiricalHessian f D₁ _).posSemidef.smul ht₀)
  exact posDef_reg_add_sandwich hσ x (hL.add hHt)

omit [Fintype Alt] [DecidableEq Alt] [DecidableEq Feat] in
private noncomputable def linearScoreCLM (x : Matrix Feat Alt ℝ) :
    EuclideanSpace ℝ Feat →L[ℝ] (Alt → ℝ) where
  toFun := linearScore x
  map_add' := linearScore_add x
  map_smul' c β := by simp [linearScore_smul]
  cont := continuous_pi fun a ↦ continuous_linearScore_apply x a

omit [Fintype Alt] [DecidableEq Alt] [DecidableEq Feat] in
private lemma linearScoreCLM_apply_toLp (x : Matrix Feat Alt ℝ) (v : Feat → ℝ) :
    linearScoreCLM x (WithLp.toLp 2 v) = xᵀ *ᵥ v := by
  ext a
  change (∑ d : Feat, x d a * v d) = ∑ d : Feat, xᵀ a d * v d
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Matrix.transpose_apply]

omit [Fintype Alt] [DecidableEq Alt] [DecidableEq Feat] in
private lemma contDiff_linearScore_sub (x : Matrix Feat Alt ℝ) (a b : Alt) :
    ContDiff ℝ ∞ (fun β : EuclideanSpace ℝ Feat ↦ linearScore x β a - linearScore x β b) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ) a -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ) b).comp (linearScoreCLM x)).contDiff

omit [DecidableEq Alt] [DecidableEq Feat] in
private lemma contDiff_gbtGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) :
    ContDiff ℝ ∞ (gbtGrad f σ x L D) := by
  classical
  have h1 : ContDiff ℝ ∞ (fun β : EuclideanSpace ℝ Feat ↦ (1 / σ ^ 2) • β) :=
    (contDiff_const (c := (1 / σ ^ 2 : ℝ))).smul contDiff_id
  have h2 : ContDiff ℝ ∞ (fun β : EuclideanSpace ℝ Feat ↦
      WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp)) := by
    let T := (Matrix.toEuclideanLin (x * L * xᵀ)).toContinuousLinearMap
    have hT : (fun β : EuclideanSpace ℝ Feat ↦ WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp)) = T := by
      ext β d; rfl
    rw [hT]; exact T.contDiff
  have h3 : ContDiff ℝ ∞ (fun β : EuclideanSpace ℝ Feat ↦
      WithLp.toLp 2 (fun d : Feat ↦ (D.map fun s ↦
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) *
          (x d s.fst - x d s.snd)).sum)) := by
    refine (contDiff_piLp 2).mpr fun d ↦ ?_
    induction D with
    | nil => simp only [List.map_nil, List.sum_nil]; exact contDiff_const
    | cons s D ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (((f.contDiff_phiDeriv.comp
        (contDiff_linearScore_sub x s.fst s.snd)).sub contDiff_const).mul contDiff_const).add ih
  have hgbt_eq : gbtGrad f σ x L D = fun β ↦ (1 / σ ^ 2) • β +
      WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp) +
      WithLp.toLp 2 (fun d : Feat ↦ (D.map fun s ↦
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) *
          (x d s.fst - x d s.snd)).sum) := by
    ext β d; simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hgbt_eq]
  exact (h1.add h2).add h3

omit [Fintype Alt] [DecidableEq Alt] [DecidableEq Feat] in
private lemma contDiff_opPerturbationGrad (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) :
    ContDiff ℝ ∞ (opPerturbationGrad f x D op) := by
  cases op with
  | append s =>
    exact ((f.contDiff_phiDeriv.comp
      (contDiff_linearScore_sub x s.fst s.snd)).sub contDiff_const).smul contDiff_const
  | update n r hr =>
    by_cases hn : n < D.length
    · have heq : opPerturbationGrad f x D (.update n r hr) = fun _ ↦
          (-(r - D[n].val)) • WithLp.toLp 2 (fun d : Feat ↦ x d D[n].fst - x d D[n].snd) := by
        ext β d; simp [hn]
      rw [heq]; exact contDiff_const
    · have heq : opPerturbationGrad f x D (.update n r hr) = fun _ ↦ 0 := by
        ext β d; simp [hn]
      rw [heq]; exact contDiff_const
  | exchange _ => exact contDiff_const
  | shuffle _ _ => exact contDiff_const

omit [DecidableEq Alt] [DecidableEq Feat] in
private lemma contDiff_smoothenedOpGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ Feat ↦
      smoothenedOpGrad f σ x L D op p.1 p.2) :=
  ((contDiff_gbtGrad f σ x L D).comp contDiff_snd).add
    (contDiff_fst.smul ((contDiff_opPerturbationGrad f x D op).comp contDiff_snd))

omit [DecidableEq Alt] [DecidableEq Feat] in
private lemma contDiff_smoothenedGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ Feat ↦
      smoothenedGrad f σ x L D₀ D₁ p.1 p.2) :=
  ((contDiff_const.sub contDiff_fst).smul ((contDiff_gbtGrad f σ x L D₀).comp contDiff_snd)).add
    (contDiff_fst.smul ((contDiff_gbtGrad f σ x L D₁).comp contDiff_snd))

private lemma hasFDerivAt_gbtGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (β : EuclideanSpace ℝ Feat) :
    HasFDerivAt (gbtGrad f σ x L D)
      ((Matrix.toEuclideanLin ((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
        x * (L + empiricalHessian f D (linearScore x β)) * xᵀ)).toContinuousLinearMap) β := by
  classical
  let A_reg : Matrix Feat Feat ℝ := (1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) + x * L * xᵀ
  let T_reg := (Matrix.toEuclideanLin A_reg).toContinuousLinearMap
  have h_reg : HasFDerivAt
      (fun v : EuclideanSpace ℝ Feat ↦
        (1 / σ ^ 2) • v + WithLp.toLp 2 ((x * L * xᵀ) *ᵥ v.ofLp)) T_reg β := by
    have heq : (fun v : EuclideanSpace ℝ Feat ↦
        (1 / σ ^ 2) • v + WithLp.toLp 2 ((x * L * xᵀ) *ᵥ v.ofLp)) = T_reg := by
      ext v d
      change (1 / σ ^ 2) * v.ofLp d + ((x * L * xᵀ) *ᵥ v.ofLp) d = (A_reg *ᵥ v.ofLp) d
      simp [A_reg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [heq]; exact T_reg.hasFDerivAt
  have h_emp : HasFDerivAt
      (fun v : EuclideanSpace ℝ Feat ↦ WithLp.toLp 2 (fun d : Feat ↦ (D.map fun s ↦
        (f.phiDeriv (linearScore x v s.fst - linearScore x v s.snd) - s.val) *
          (x d s.fst - x d s.snd)).sum))
      ((Matrix.toEuclideanLin
        (x * empiricalHessian f D (linearScore x β) * xᵀ)).toContinuousLinearMap) β := by
    let coordSum : Feat → Dataset Alt R → EuclideanSpace ℝ Feat → ℝ := fun d D' v ↦
      (D'.map fun s ↦ (f.phiDeriv (linearScore x v s.fst - linearScore x v s.snd) - s.val) *
        (x d s.fst - x d s.snd)).sum
    have h_coord : ∀ (d : Feat) (D' : Dataset Alt R), HasFDerivAt (coordSum d D')
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat) (WithLp.toLp 2 fun j : Feat ↦
          (x * empiricalHessian f D' (linearScore x β) * xᵀ) d j)) β := by
      intro d D'
      induction D' with
      | nil =>
        simp only [coordSum, List.map_nil, List.sum_nil, empiricalHessian_def, Matrix.mul_zero,
          Matrix.zero_mul, Matrix.zero_apply]
        have hz : (WithLp.toLp 2 (fun _ : Feat ↦ (0 : ℝ))) = 0 := rfl
        rw [hz, map_zero]; exact hasFDerivAt_const 0 β
      | cons s D' ih =>
        have hfun : coordSum d (s :: D') = fun v ↦
            (f.phiDeriv (linearScore x v s.fst - linearScore x v s.snd) - s.val) *
              (x d s.fst - x d s.snd) + coordSum d D' v := by ext v; simp [coordSum]
        rw [hfun]
        have hlin := (hasGradientAt_linearScore_sub x s.fst s.snd β).hasFDerivAt
        have hphi : HasFDerivAt (fun v : EuclideanSpace ℝ Feat ↦
            (f.phiDeriv (linearScore x v s.fst - linearScore x v s.snd) - s.val) *
              (x d s.fst - x d s.snd))
            ((f.phiSecondDeriv (linearScore x β s.fst - linearScore x β s.snd) *
              (x d s.fst - x d s.snd)) •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat)
                (WithLp.toLp 2 fun j : Feat ↦ x j s.fst - x j s.snd)) β := by
          refine ((((f.hasDerivAt_phiDeriv _).comp_hasFDerivAt β hlin).sub_const s.val).mul_const
            (x d s.fst - x d s.snd)).congr_fderiv ?_
          ext v; simp only [smul_apply, smul_eq_mul]; ring
        have hsum := hphi.add ih
        refine hsum.congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          empiricalHessian_def, List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply]
        have hedges : ∀ j : Feat, (x * edgeLaplacian s.fst s.snd * xᵀ) d j =
            (x d s.fst - x d s.snd) * (x j s.fst - x j s.snd) := by
          intro j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeLaplacian_apply, diffVec_apply]
          have hsum_a : ∑ a : Alt, x d a * ((if a = s.fst then (1 : ℝ) else 0) -
              (if a = s.snd then 1 else 0)) = x d s.fst - x d s.snd := by
            simp [mul_sub, Finset.sum_sub_distrib]
          have hsum_b : ∑ b : Alt, ((if b = s.fst then (1 : ℝ) else 0) -
              (if b = s.snd then 1 else 0)) * x j b = x j s.fst - x j s.snd := by
            simp [sub_mul, Finset.sum_sub_distrib]
          calc ∑ a : Alt, (∑ a' : Alt, x d a' * (((if a' = s.fst then (1 : ℝ) else 0) -
                  (if a' = s.snd then 1 else 0)) *
                  ((if a = s.fst then 1 else 0) - (if a = s.snd then 1 else 0)))) * x j a
              = (∑ a' : Alt, x d a' * ((if a' = s.fst then (1 : ℝ) else 0) -
                  (if a' = s.snd then 1 else 0))) *
                (∑ a : Alt, ((if a = s.fst then (1 : ℝ) else 0) -
                  (if a = s.snd then 1 else 0)) * x j a) := by
                rw [Finset.sum_mul_sum, Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a' _ ↦ by ring
            _ = (x d s.fst - x d s.snd) * (x j s.fst - x j s.snd) := by rw [hsum_a, hsum_b]
        simp only [hedges, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    let e_toLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Feat ↦ ℝ)).symm.toContinuousLinearMap
    have hcomp_pi : HasFDerivAt
        (fun v : EuclideanSpace ℝ Feat ↦ fun d : Feat ↦ coordSum d D v)
        (ContinuousLinearMap.pi fun d ↦
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat) (WithLp.toLp 2 fun j : Feat ↦
            (x * empiricalHessian f D (linearScore x β) * xᵀ) d j)) β :=
      hasFDerivAt_pi.mpr fun d ↦ h_coord d D
    have hres := e_toLp.hasFDerivAt.comp β hcomp_pi
    refine hres.congr_fderiv ?_
    ext v d
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat) (WithLp.toLp 2 fun j : Feat ↦
        (x * empiricalHessian f D (linearScore x β) * xᵀ) d j)) v =
      ((x * empiricalHessian f D (linearScore x β) * xᵀ) *ᵥ v.ofLp) d
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hsum := h_reg.add h_emp
  refine hsum.congr_fderiv ?_
  ext v d
  change (T_reg v).ofLp d + ((x * empiricalHessian f D (linearScore x β) * xᵀ) *ᵥ v.ofLp) d =
    (((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + empiricalHessian f D (linearScore x β)) * xᵀ) *ᵥ v.ofLp) d
  have hreg_apply : (T_reg v).ofLp d = (A_reg *ᵥ v.ofLp) d := rfl
  rw [hreg_apply]
  simp only [A_reg, Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec, Pi.add_apply]
  ring

private lemma hasFDerivAt_opPerturbationGrad (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    HasFDerivAt (opPerturbationGrad f x D op)
      ((Matrix.toEuclideanLin
        (x * opPerturbationHessian f op (linearScore x β) * xᵀ)).toContinuousLinearMap) β := by
  cases op with
  | append s =>
    have heq_fn : opPerturbationGrad f x D (.append s) =
        fun v ↦ gbtGrad f 1 x 0 [s] v - v := by
      ext v d
      simp [opPerturbationGrad_append, gbtGrad_def]
    rw [heq_fn]
    have hg := (hasFDerivAt_gbtGrad f 1 x 0 [s] β).sub (hasFDerivAt_id β)
    refine hg.congr_fderiv ?_
    ext v d
    change (((1 / (1 : ℝ) ^ 2) • (1 : Matrix Feat Feat ℝ) +
        x * (0 + empiricalHessian f [s] (linearScore x β)) * xᵀ) *ᵥ v.ofLp) d - v.ofLp d =
      ((x * opPerturbationHessian f (.append s) (linearScore x β) * xᵀ) *ᵥ v.ofLp) d
    simp only [one_pow, div_one, one_smul, zero_add, empiricalHessian_def, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, opPerturbationHessian_def,
      Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    ring
  | update n r hr =>
    have hz : ((Matrix.toEuclideanLin
        (x * opPerturbationHessian f (.update n r hr) (linearScore x β) *
          xᵀ)).toContinuousLinearMap) = 0 := by
      ext v d
      change ((x * (0 : Matrix Alt Alt ℝ) * xᵀ) *ᵥ v.ofLp) d = 0
      simp
    rw [hz]
    by_cases hn : n < D.length
    · have hfun : opPerturbationGrad f x D (.update n r hr) = fun _ ↦
          (-(r - D[n].val)) • WithLp.toLp 2 (fun d : Feat ↦ x d D[n].fst - x d D[n].snd) := by
        ext v d; simp [hn]
      rw [hfun]; exact hasFDerivAt_const _ β
    · have hfun : opPerturbationGrad f x D (.update n r hr) = fun _ ↦ 0 := by
        ext v d; simp [hn]
      rw [hfun]; exact hasFDerivAt_const _ β
  | exchange n =>
    have hz : ((Matrix.toEuclideanLin
        (x * opPerturbationHessian f (.exchange n) (linearScore x β) *
          xᵀ)).toContinuousLinearMap) = 0 := by
      ext v d; change ((x * (0 : Matrix Alt Alt ℝ) * xᵀ) *ᵥ v.ofLp) d = 0; simp
    rw [hz]; exact hasFDerivAt_const 0 β
  | shuffle N permN =>
    have hz : ((Matrix.toEuclideanLin
        (x * opPerturbationHessian f (.shuffle N permN) (linearScore x β) *
          xᵀ)).toContinuousLinearMap) = 0 := by
      ext v d; change ((x * (0 : Matrix Alt Alt ℝ) * xᵀ) *ᵥ v.ofLp) d = 0; simp
    rw [hz]; exact hasFDerivAt_const 0 β

private lemma hasFDerivAt_smoothenedOpGrad_snd (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    HasFDerivAt (fun v ↦ smoothenedOpGrad f σ x L D op lam v)
      ((Matrix.toEuclideanLin (opHessianMatrix f σ x L D op lam β)).toContinuousLinearMap) β := by
  have hsum := (hasFDerivAt_gbtGrad f σ x L D β).add
    ((hasFDerivAt_opPerturbationGrad f x D op β).const_smul lam)
  refine hsum.congr_fderiv ?_
  ext v d
  change (((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + empiricalHessian f D (linearScore x β)) * xᵀ) *ᵥ v.ofLp) d +
    lam * (((x * opPerturbationHessian f op (linearScore x β) * xᵀ) *ᵥ v.ofLp) d) =
    (opHessianMatrix f σ x L D op lam β *ᵥ v.ofLp) d
  simp only [opHessianMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq Alt] [DecidableEq Feat] in
private lemma hasFDerivAt_smoothenedOpGrad_fst (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam₀ : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    HasFDerivAt (fun lam : ℝ ↦ smoothenedOpGrad f σ x L D op lam β)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (opPerturbationGrad f x D op β)) lam₀ :=
  ((hasFDerivAt_id lam₀).smul_const (opPerturbationGrad f x D op β)).const_add
    (gbtGrad f σ x L D β)

private lemma hasFDerivAt_smoothenedGrad_snd (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    HasFDerivAt (fun v ↦ smoothenedGrad f σ x L D₀ D₁ t v)
      ((Matrix.toEuclideanLin (hessianMatrix f σ x L D₀ D₁ t β)).toContinuousLinearMap) β := by
  have h0 := (hasFDerivAt_gbtGrad f σ x L D₀ β).const_smul (1 - t)
  have h1 := (hasFDerivAt_gbtGrad f σ x L D₁ β).const_smul t
  refine (h0.add h1).congr_fderiv ?_
  ext v d
  change (1 - t) * (((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + empiricalHessian f D₀ (linearScore x β)) * xᵀ) *ᵥ v.ofLp) d +
    t * (((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + empiricalHessian f D₁ (linearScore x β)) * xᵀ) *ᵥ v.ofLp) d =
    (hessianMatrix f σ x L D₀ D₁ t β *ᵥ v.ofLp) d
  simp only [hessianMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq Alt] [DecidableEq Feat] in
private lemma hasFDerivAt_smoothenedGrad_fst (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t₀ : ℝ) (β : EuclideanSpace ℝ Feat) :
    HasFDerivAt (fun t : ℝ ↦ smoothenedGrad f σ x L D₀ D₁ t β)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (gbtGrad f σ x L D₁ β - gbtGrad f σ x L D₀ β)) t₀ := by
  have heq : (fun t : ℝ ↦ smoothenedGrad f σ x L D₀ D₁ t β) =
      fun t : ℝ ↦ gbtGrad f σ x L D₀ β + t • (gbtGrad f σ x L D₁ β - gbtGrad f σ x L D₀ β) := by
    ext t d; simp only [smoothenedGrad_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  rw [heq]
  exact ((hasFDerivAt_id t₀).smul_const
    (gbtGrad f σ x L D₁ β - gbtGrad f σ x L D₀ β)).const_add (gbtGrad f σ x L D₀ β)

private lemma isInvertible_toEuclideanLin_of_posDef {M : Matrix Feat Feat ℝ} (hM : M.PosDef) :
    ((Matrix.toEuclideanLin M).toContinuousLinearMap).IsInvertible := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM.isUnit
  let Tinv : EuclideanSpace ℝ Feat →L[ℝ] EuclideanSpace ℝ Feat :=
    (Matrix.toEuclideanLin M⁻¹).toContinuousLinearMap
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := Tinv) ?_ ?_
  · ext v d; change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) d = v d
    rw [Matrix.mulVec_mulVec, mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · ext v d; change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) d = v d
    rw [Matrix.mulVec_mulVec, nonsing_inv_mul _ hdet, Matrix.one_mulVec]

omit [Fintype Alt] [DecidableEq Alt] in
private lemma implicit_contDiffWithinAt_and_hasDerivWithinAt
    {G : ℝ × EuclideanSpace ℝ Feat → EuclideanSpace ℝ Feat}
    {βstar : ℝ → EuclideanSpace ℝ Feat} {S : Set ℝ} {t₀ : ℝ} (_ : t₀ ∈ S)
    {v₀ : EuclideanSpace ℝ Feat} {K₀ : Matrix Feat Feat ℝ}
    (hG_smooth : ContDiff ℝ ∞ G)
    (hzero : G (t₀, βstar t₀) = 0)
    (huniq : ∀ t ∈ S, ∀ β, G (t, β) = 0 → β = βstar t)
    (hfst : HasFDerivAt (fun t : ℝ ↦ G (t, βstar t₀))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀) t₀)
    (hsnd : HasFDerivAt (fun β ↦ G (t₀, β))
      ((Matrix.toEuclideanLin K₀).toContinuousLinearMap) (βstar t₀))
    (hK_pd : K₀.PosDef) :
    ContDiffWithinAt ℝ ∞ βstar S t₀ ∧
      HasDerivWithinAt βstar (WithLp.toLp 2 (-(K₀⁻¹ *ᵥ v₀.ofLp))) S t₀ := by
  let β₀ := βstar t₀
  have hG_cd : ContDiffAt ℝ ∞ G (t₀, β₀) := hG_smooth.contDiffAt
  have hG_fderiv : HasFDerivAt G
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀).coprod
        ((Matrix.toEuclideanLin K₀).toContinuousLinearMap))
      (t₀, β₀) := by
    refine (hG_cd.hasStrictFDerivAt_fderiv (by simp)).hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dt, dβ⟩ ↦ ?_
    have hdiffG : DifferentiableAt ℝ G (t₀, β₀) := hG_cd.differentiableAt (by simp)
    have hcomp_t : HasFDerivAt (fun t : ℝ ↦ G (t, β₀))
        (fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ Feat)) t₀ :=
      hdiffG.hasFDerivAt.comp t₀ ((hasFDerivAt_id t₀).prodMk (hasFDerivAt_const β₀ t₀))
    have hcomp_b : HasFDerivAt (fun β : EuclideanSpace ℝ Feat ↦ G (t₀, β))
        (fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat)) β₀ :=
      hdiffG.hasFDerivAt.comp β₀ ((hasFDerivAt_const t₀ β₀).prodMk (hasFDerivAt_id β₀))
    have heq1 := hcomp_t.unique hfst
    have heq2 := hcomp_b.unique hsnd
    have hsplit : (dt, dβ) = ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ Feat) dt +
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat) dβ := by ext <;> simp
    rw [hsplit, map_add, ContinuousLinearMap.coprod_apply]
    have hcomp1 := DFunLike.congr_fun heq1 dt
    have hcomp2 := DFunLike.congr_fun heq2 dβ
    simpa [ContinuousLinearMap.comp_apply] using congrArg₂ (· + ·) hcomp1 hcomp2
  have h_inv : (fderiv ℝ G (t₀, β₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat)).IsInvertible := by
    have heq : fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat) =
        (Matrix.toEuclideanLin K₀).toContinuousLinearMap := by
      rw [hG_fderiv.fderiv]; ext dβ d; simp
    rw [heq]; exact isInvertible_toEuclideanLin_of_posDef hK_pd
  have htop : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hG_cd.implicitFunction htop h_inv
  have hψ_cd : ContDiffAt ℝ ∞ ψ t₀ := hG_cd.contDiffAt_implicitFunction htop h_inv
  have hψ_fderiv := hG_cd.hasStrictFDerivAt_implicitFunction htop h_inv
  have hev : ∀ᶠ t in 𝓝 t₀, G (t, ψ t) = 0 := by
    filter_upwards [hG_cd.eventually_apply_implicitFunction htop h_inv] with t ht
    exact ht.trans hzero
  have heq_nhds : βstar =ᶠ[𝓝[S] t₀] ψ := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht_eq ht_mem
    exact (huniq t ht_mem (ψ t) ht_eq).symm
  have hself : ψ t₀ = βstar t₀ := hG_cd.implicitFunction_apply_self htop h_inv
  have hψ_deriv : HasDerivAt ψ (WithLp.toLp 2 (-(K₀⁻¹ *ᵥ v₀.ofLp))) t₀ := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hψ_fderiv.hasFDerivAt.congr_fderiv ?_
    have hdet : IsUnit K₀.det := (isUnit_iff_isUnit_det _).mp hK_pd.isUnit
    have heq_inr : fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat) =
        (Matrix.toEuclideanLin K₀).toContinuousLinearMap := by
      rw [hG_fderiv.fderiv]; ext dβ d; simp
    have heq_inl : fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ Feat) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀ := by
      rw [hG_fderiv.fderiv]; refine ContinuousLinearMap.ext fun dt ↦ ?_; ext d; simp
    have hinv_eq : (fderiv ℝ G (t₀, β₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat)).inverse =
        (Matrix.toEuclideanLin K₀⁻¹).toContinuousLinearMap := by
      rw [heq_inr]
      apply ContinuousLinearMap.inverse_eq
      · ext v j; change (K₀ *ᵥ (K₀⁻¹ *ᵥ v.ofLp)) j = v j
        rw [Matrix.mulVec_mulVec, mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      · ext v j; change (K₀⁻¹ *ᵥ (K₀ *ᵥ v.ofLp)) j = v j
        rw [Matrix.mulVec_mulVec, nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    refine ContinuousLinearMap.ext fun dt ↦ ?_
    ext d
    change -(((fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ Feat)).inverse
        ((fderiv ℝ G (t₀, β₀) ∘L ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ Feat)) dt)).ofLp d) =
      (dt • WithLp.toLp 2 (-(K₀⁻¹ *ᵥ v₀.ofLp))).ofLp d
    rw [heq_inl, hinv_eq]
    change -((K₀⁻¹ *ᵥ (dt • v₀.ofLp)) d) = dt * (-(K₀⁻¹ *ᵥ v₀.ofLp) d)
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_neg]
  exact ⟨hψ_cd.contDiffWithinAt.congr_of_eventuallyEq heq_nhds hself.symm,
    hψ_deriv.hasDerivWithinAt.congr_of_eventuallyEq heq_nhds hself.symm⟩

omit [DecidableEq Feat] in
/-- Smoothness (`ContDiffOn ℝ ∞`) of `lam ↦ betaStarOpSmooth f σ x L D op lam` over `[0, ∞)` for
every basic dataset operation `op`, `0 < σ`, and Laplacian matrix `L`. -/
theorem contDiffOn_betaStarOpSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) :
    ContDiffOn ℝ ∞ (betaStarOpSmooth f σ x L D op) (Set.Ici 0) := by
  classical
  intro μ hμ
  exact (implicit_contDiffWithinAt_and_hasDerivWithinAt hμ
    (contDiff_smoothenedOpGrad f σ x L D op)
    (smoothenedOpGrad_betaStarOpSmooth f hσ x hL.posSemidef D op hμ)
    (fun lam hlam _ hgrad ↦
      eq_betaStarOpSmooth_of_smoothenedOpGrad_eq_zero f hσ x hL.posSemidef D op hlam hgrad)
    (hasFDerivAt_smoothenedOpGrad_fst f σ x L D op μ _)
    (hasFDerivAt_smoothenedOpGrad_snd f σ x L D op μ _)
    (opHessianMatrix_posDef f hσ x hL.posSemidef D op hμ _)).1

omit [DecidableEq Feat] in
/-- Pointwise smoothness (`ContDiffAt ℝ ∞`) of `betaStarOpSmooth` at every `0 < μ`. -/
theorem contDiffAt_betaStarOpSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {μ : ℝ} (hμ : 0 < μ) :
    ContDiffAt ℝ ∞ (betaStarOpSmooth f σ x L D op) μ :=
  (contDiffOn_betaStarOpSmooth f hσ x hL D op μ hμ.le).contDiffAt (Ici_mem_nhds hμ)

omit [DecidableEq Feat] in
/-- Smoothness (`ContDiffOn ℝ ∞`) of the inferred score path `thetaStarOpSmooth` over `[0, ∞)`
for every basic dataset operation `op`, `0 < σ`, and Laplacian matrix `L`. -/
theorem contDiffOn_thetaStarOpSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) :
    ContDiffOn ℝ ∞ (thetaStarOpSmooth f σ x L D op) (Set.Ici 0) :=
  (linearScoreCLM x).contDiff.comp_contDiffOn (contDiffOn_betaStarOpSmooth f hσ x hL D op)

omit [DecidableEq Feat] in
/-- Pointwise smoothness (`ContDiffAt ℝ ∞`) of `thetaStarOpSmooth` at every `0 < μ`. -/
theorem contDiffAt_thetaStarOpSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {μ : ℝ} (hμ : 0 < μ) :
    ContDiffAt ℝ ∞ (thetaStarOpSmooth f σ x L D op) μ :=
  (contDiffOn_thetaStarOpSmooth f hσ x hL D op μ hμ.le).contDiffAt (Ici_mem_nhds hμ)

omit [DecidableEq Feat] in
/-- Coordinatewise smoothness (`ContDiffOn ℝ ∞`) of `lam ↦ thetaStarOpSmooth ... lam a` on
`Set.Ici 0`. -/
theorem contDiffOn_thetaStarOpSmooth_apply (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (a : Alt) :
    ContDiffOn ℝ ∞ (fun lam ↦ thetaStarOpSmooth f σ x L D op lam a) (Set.Ici 0) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ) a).contDiff.comp_contDiffOn
    (contDiffOn_thetaStarOpSmooth f hσ x hL D op)

/-- General differential formula for `thetaStarOpSmooth` along `Set.Ici 0` for any basic dataset
operation `op` and any `μ ∈ Set.Ici (0 : ℝ)`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_general (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let β_μ := betaStarOpSmooth f σ x L D op μ
    let θ_μ := thetaStarOpSmooth f σ x L D op μ
    let K_μ := (1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + (empiricalHessian f D θ_μ + μ • opPerturbationHessian f op θ_μ)) * xᵀ
    HasDerivWithinAt (thetaStarOpSmooth f σ x L D op)
      (xᵀ *ᵥ (-(K_μ⁻¹ *ᵥ (opPerturbationGrad f x D op β_μ).ofLp))) (Set.Ici 0) μ := by
  intro β_μ θ_μ K_μ
  have hβ := (implicit_contDiffWithinAt_and_hasDerivWithinAt hμ
    (contDiff_smoothenedOpGrad f σ x L D op)
    (smoothenedOpGrad_betaStarOpSmooth f hσ x hL.posSemidef D op hμ)
    (fun lam hlam _ hgrad ↦
      eq_betaStarOpSmooth_of_smoothenedOpGrad_eq_zero f hσ x hL.posSemidef D op hlam hgrad)
    (hasFDerivAt_smoothenedOpGrad_fst f σ x L D op μ β_μ)
    (hasFDerivAt_smoothenedOpGrad_snd f σ x L D op μ β_μ)
    (opHessianMatrix_posDef f hσ x hL.posSemidef D op hμ β_μ)).2
  have hLx := (linearScoreCLM x).hasFDerivAt.comp_hasDerivWithinAt μ hβ
  rwa [linearScoreCLM_apply_toLp] at hLx

omit [DecidableEq Feat] in
/-- **Update derivative formula for `thetaStarOpSmooth` over `[0, ∞)`**: for
`op = BasicDatasetOp.update n r hr` with `n < D.length` and any `μ ∈ Set.Ici (0 : ℝ)`,
`d/dλ (thetaStarOpSmooth) |_μ =
  (r - D[n].val) • (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd)`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_update (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) (r : ℝ) (hr : r ∈ R)
    {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.update n r hr) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivWithinAt (thetaStarOpSmooth f σ x L D (.update n r hr))
      ((r - D[n].val) • (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd))
      (Set.Ici 0) μ := by
  classical
  intro θ_μ X H
  have hgen := hasDerivWithinAt_thetaStarOpSmooth_general f hσ x hL D (.update n r hr) hμ
  let β_μ := betaStarOpSmooth f σ x L D (.update n r hr) μ
  have hgrad : -(opPerturbationGrad f x D (.update n r hr) β_μ).ofLp =
      (r - D[n].val) • (x *ᵥ diffVec D[n].fst D[n].snd) := by
    ext d
    have hxmul : (x *ᵥ diffVec D[n].fst D[n].snd) d = x d D[n].fst - x d D[n].snd := by
      simp [mulVec, dotProduct, diffVec_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.neg_apply, opPerturbationGrad_update, hn, ↓reduceDIte, PiLp.smul_apply,
      smul_eq_mul, Pi.smul_apply, hxmul]
    ring
  have hwood := woodbury_chaining σ hσ x hL.posSemidef
    (isLaplacian_empiricalHessian f D θ_μ).posSemidef (diffVec D[n].fst D[n].snd)
  have hderiv_eq : xᵀ *ᵥ (-(((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + (H + μ • opPerturbationHessian f (.update n r hr) θ_μ)) * xᵀ)⁻¹ *ᵥ
      (opPerturbationGrad f x D (.update n r hr) β_μ).ofLp)) =
      (r - D[n].val) • (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd) := by
    rw [opPerturbationHessian_def, smul_zero, add_zero, ← Matrix.mulVec_neg, hgrad,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hwood]
  exact hderiv_eq ▸ hgen

omit [DecidableEq Feat] in
/-- Two-sided update derivative formula `HasDerivAt` for `thetaStarOpSmooth` at any `0 < μ`. -/
theorem hasDerivAt_thetaStarOpSmooth_update (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) (r : ℝ) (hr : r ∈ R)
    {μ : ℝ} (hμ : 0 < μ) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.update n r hr) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivAt (thetaStarOpSmooth f σ x L D (.update n r hr))
      ((r - D[n].val) • (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd)) μ :=
  (hasDerivWithinAt_thetaStarOpSmooth_update f hσ x hL D hn r hr hμ.le).hasDerivAt
    (Ici_mem_nhds hμ)

omit [DecidableEq Feat] in
/-- Coordinatewise update derivative formula for `thetaStarOpSmooth` at alternative `a : Alt`
over `μ ∈ Set.Ici (0 : ℝ)`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_update_apply (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) (r : ℝ) (hr : r ∈ R) (a : Alt)
    {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.update n r hr) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivWithinAt (fun lam ↦ thetaStarOpSmooth f σ x L D (.update n r hr) lam a)
      ((r - D[n].val) * (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd) a)
      (Set.Ici 0) μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ) a).hasFDerivAt.comp_hasDerivWithinAt μ
    (hasDerivWithinAt_thetaStarOpSmooth_update f hσ x hL D hn r hr hμ)

omit [DecidableEq Feat] in
/-- Same-orientation specialization of the update derivative formula: when `D[n] = (a, b, s)`,
the derivative of alternative `a`'s score at `μ ∈ Set.Ici 0` has prefactor `r - s`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_update_same (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) (r : ℝ) (hr : r ∈ R)
    {a b : Alt} {s : ℝ} (hfst : D[n].fst = a) (hsnd : D[n].snd = b) (hval : D[n].val = s)
    {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.update n r hr) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivWithinAt (fun lam ↦ thetaStarOpSmooth f σ x L D (.update n r hr) lam a)
      ((r - s) * (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec a b) a)
      (Set.Ici 0) μ := by
  have hd := hasDerivWithinAt_thetaStarOpSmooth_update_apply f hσ x hL D hn r hr a hμ
  rwa [hfst, hsnd, hval] at hd

omit [DecidableEq Feat] in
/-- Reversed-orientation specialization of the update derivative formula: when `D[n]` is stored
as `(b, a, -s)` (`D[n] ≃ (a, b, s)`), updating the stored value from `-s` to `r` yields prefactor
`-r - s`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_update_rev (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) {n : ℕ} (hn : n < D.length) (r : ℝ) (hr : r ∈ R)
    {a b : Alt} {s : ℝ} (hfst : D[n].fst = b) (hsnd : D[n].snd = a) (hval : D[n].val = -s)
    {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.update n r hr) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivWithinAt (fun lam ↦ thetaStarOpSmooth f σ x L D (.update n r hr) lam a)
      ((-r - s) * (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec a b) a)
      (Set.Ici 0) μ := by
  intro θ_μ X H
  have hd := hasDerivWithinAt_thetaStarOpSmooth_update_apply f hσ x hL D hn r hr a hμ
  have hswap : (r - D[n].val) * (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd) a =
      (-r - s) * (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec a b) a := by
    rw [hfst, hsnd, hval, diffVec_swap b a, Matrix.mulVec_neg, Pi.neg_apply]
    ring
  exact hswap ▸ hd

omit [DecidableEq Feat] in
/-- **Append derivative formula for `thetaStarOpSmooth` over `[0, ∞)`**: for
`op = BasicDatasetOp.append s` and any `μ ∈ Set.Ici (0 : ℝ)`,
`d/dλ (thetaStarOpSmooth) |_μ =
  (s.val - Φ'_f(θ_μ s.fst - θ_μ s.snd)) •
    (((1 + X * (L + H + (μ * Φ''_f(θ_μ s.fst - θ_μ s.snd)) • S_{s.fst, s.snd}))⁻¹ * X) *ᵥ
      diffVec s.fst s.snd)`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_append (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (s : CompSample Alt R) {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.append s) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivWithinAt (thetaStarOpSmooth f σ x L D (.append s))
      ((s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) •
        (((1 + X * (L + H + (μ * f.phiSecondDeriv (θ_μ s.fst - θ_μ s.snd)) •
          edgeLaplacian s.fst s.snd))⁻¹ * X) *ᵥ diffVec s.fst s.snd))
      (Set.Ici 0) μ := by
  classical
  intro θ_μ X H
  have hgen := hasDerivWithinAt_thetaStarOpSmooth_general f hσ x hL D (.append s) hμ
  let β_μ := betaStarOpSmooth f σ x L D (.append s) μ
  have hgrad : -(opPerturbationGrad f x D (.append s) β_μ).ofLp =
      (s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) • (x *ᵥ diffVec s.fst s.snd) := by
    ext d
    have hxmul : (x *ᵥ diffVec s.fst s.snd) d = x d s.fst - x d s.snd := by
      simp [mulVec, dotProduct, diffVec_apply, mul_sub, Finset.sum_sub_distrib]
    change -((f.phiDeriv (θ_μ s.fst - θ_μ s.snd) - s.val) * (x d s.fst - x d s.snd)) =
      (s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) * (x *ᵥ diffVec s.fst s.snd) d
    rw [hxmul]; ring
  let H_μ := H + (μ * f.phiSecondDeriv (θ_μ s.fst - θ_μ s.snd)) • edgeLaplacian s.fst s.snd
  have hH_lap : IsLaplacian H_μ :=
    (isLaplacian_empiricalHessian f D θ_μ).add
      ((isLaplacian_edgeLaplacian s.fst s.snd).smul
        (mul_nonneg hμ (f.phiSecondDeriv_nonneg _)))
  have hwood := woodbury_chaining σ hσ x hL.posSemidef hH_lap.posSemidef (diffVec s.fst s.snd)
  have hderiv_eq : xᵀ *ᵥ (-(((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + (H + μ • opPerturbationHessian f (.append s) θ_μ)) * xᵀ)⁻¹ *ᵥ
      (opPerturbationGrad f x D (.append s) β_μ).ofLp)) =
      (s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) •
        (((1 + X * (L + H + (μ * f.phiSecondDeriv (θ_μ s.fst - θ_μ s.snd)) •
          edgeLaplacian s.fst s.snd))⁻¹ * X) *ᵥ diffVec s.fst s.snd) := by
    have hLH : L + H_μ = L + H +
        (μ * f.phiSecondDeriv (θ_μ s.fst - θ_μ s.snd)) • edgeLaplacian s.fst s.snd :=
      (add_assoc L H _).symm
    rw [opPerturbationHessian_def, smul_smul, ← Matrix.mulVec_neg, hgrad,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ← hLH]
    exact congrArg ((s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) • ·) hwood
  exact hderiv_eq ▸ hgen

omit [DecidableEq Feat] in
/-- Two-sided append derivative formula `HasDerivAt` for `thetaStarOpSmooth` at any `0 < μ`. -/
theorem hasDerivAt_thetaStarOpSmooth_append (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (s : CompSample Alt R) {μ : ℝ} (hμ : 0 < μ) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.append s) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivAt (thetaStarOpSmooth f σ x L D (.append s))
      ((s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) •
        (((1 + X * (L + H + (μ * f.phiSecondDeriv (θ_μ s.fst - θ_μ s.snd)) •
          edgeLaplacian s.fst s.snd))⁻¹ * X) *ᵥ diffVec s.fst s.snd)) μ :=
  (hasDerivWithinAt_thetaStarOpSmooth_append f hσ x hL D s hμ.le).hasDerivAt (Ici_mem_nhds hμ)

omit [DecidableEq Feat] in
/-- Coordinatewise append derivative formula for `thetaStarOpSmooth` at alternative `a : Alt`
over `μ ∈ Set.Ici (0 : ℝ)`. -/
theorem hasDerivWithinAt_thetaStarOpSmooth_append_apply (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (s : CompSample Alt R) (a : Alt) {μ : ℝ} (hμ : μ ∈ Set.Ici (0 : ℝ)) :
    let θ_μ := thetaStarOpSmooth f σ x L D (.append s) μ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D θ_μ
    HasDerivWithinAt (fun lam ↦ thetaStarOpSmooth f σ x L D (.append s) lam a)
      ((s.val - f.phiDeriv (θ_μ s.fst - θ_μ s.snd)) *
        (((1 + X * (L + H + (μ * f.phiSecondDeriv (θ_μ s.fst - θ_μ s.snd)) •
          edgeLaplacian s.fst s.snd))⁻¹ * X) *ᵥ diffVec s.fst s.snd) a)
      (Set.Ici 0) μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ) a).hasFDerivAt.comp_hasDerivWithinAt μ
    (hasDerivWithinAt_thetaStarOpSmooth_append f hσ x hL D s hμ)

omit [DecidableEq Feat] in
/-- Fundamental Theorem of Calculus along the operation-indexed smoothened path:
`linearGBT f σ x L (op.apply hR D) a - linearGBT f σ x L D a = ∫ lam in (0 : ℝ)..1, g lam`. -/
theorem thetaStarOpSmooth_one_sub_zero_eq_integral (hR : IsSymmetricAroundZero R)
    (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) (a : Alt) {g : ℝ → ℝ}
    (hg_deriv : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ thetaStarOpSmooth f σ x L D op u a) (g lam) (Set.Ici 0) lam)
    (hg_int : IntervalIntegrable g MeasureTheory.volume 0 1) :
    linearGBT f σ x L (op.apply hR D) a - linearGBT f σ x L D a =
      ∫ lam in (0 : ℝ)..1, g lam := by
  have hcont : ContinuousOn (fun u ↦ thetaStarOpSmooth f σ x L D op u a) (Set.Icc 0 1) :=
    (contDiffOn_thetaStarOpSmooth_apply f hσ x hL D op a).continuousOn.mono Icc_subset_Ici_self
  have hderiv_open : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ thetaStarOpSmooth f σ x L D op u a) (g lam) lam := fun lam hlam ↦
    (hg_deriv lam ⟨hlam.1.le, hlam.2.le⟩).hasDerivAt (Ici_mem_nhds hlam.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont hderiv_open hg_int
  simpa only [thetaStarOpSmooth_one hR, thetaStarOpSmooth_zero] using hftc.symm

omit [DecidableEq Feat] in
/-- Smoothness (`ContDiffOn ℝ ∞`) of the minimizing parameter path `t ↦ betaStarSmooth ... t` on
`Set.Icc 0 1` via the Implicit Function Theorem. -/
theorem contDiffOn_betaStarSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) :
    ContDiffOn ℝ ∞ (betaStarSmooth f σ x L D₀ D₁) (Set.Icc 0 1) := by
  classical
  intro t₀ ht₀
  exact (implicit_contDiffWithinAt_and_hasDerivWithinAt ht₀
    (contDiff_smoothenedGrad f σ x L D₀ D₁)
    (smoothenedGrad_betaStarSmooth f hσ x hL.posSemidef D₀ D₁ ht₀.1 ht₀.2)
    (fun t ht _ hgrad ↦
      eq_betaStarSmooth_of_smoothenedGrad_eq_zero f hσ x hL.posSemidef D₀ D₁ ht.1 ht.2 hgrad)
    (hasFDerivAt_smoothenedGrad_fst f σ x L D₀ D₁ t₀ _)
    (hasFDerivAt_smoothenedGrad_snd f σ x L D₀ D₁ t₀ _)
    (hessianMatrix_posDef f hσ x hL.posSemidef D₀ D₁ ht₀.1 ht₀.2 _)).1

omit [DecidableEq Feat] in
/-- Smoothness (`ContDiffOn ℝ ∞`) of `t ↦ thetaStarSmooth ... t` on `Set.Icc 0 1`. -/
theorem contDiffOn_thetaStarSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) :
    ContDiffOn ℝ ∞ (thetaStarSmooth f σ x L D₀ D₁) (Set.Icc 0 1) :=
  (linearScoreCLM x).contDiff.comp_contDiffOn (contDiffOn_betaStarSmooth f hσ x hL D₀ D₁)

omit [DecidableEq Feat] in
/-- Coordinatewise `ContDiffOn ℝ ∞` for `t ↦ thetaStarSmooth ... t a` on `Set.Icc 0 1`. -/
theorem contDiffOn_thetaStarSmooth_apply (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) (a : Alt) :
    ContDiffOn ℝ ∞ (fun t ↦ thetaStarSmooth f σ x L D₀ D₁ t a) (Set.Icc 0 1) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ) a).contDiff.comp_contDiffOn
    (contDiffOn_thetaStarSmooth f hσ x hL D₀ D₁)

/-- General differential identity along the convex dataset interpolation path `t ∈ [0, 1]`:
`d/dt (thetaStarSmooth t) = xᵀ K_t⁻¹ (∇ℒ(β*_t | D₀) - ∇ℒ(β*_t | D₁))`. -/
theorem hasDerivWithinAt_thetaStarSmooth_general (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    let β₀ := betaStarSmooth f σ x L D₀ D₁ t₀
    let K₀ := (1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) +
      x * (L + ((1 - t₀) • empiricalHessian f D₀ (linearScore x β₀) +
        t₀ • empiricalHessian f D₁ (linearScore x β₀))) * xᵀ
    let rhs := K₀⁻¹ *ᵥ (gbtGrad f σ x L D₀ β₀ - gbtGrad f σ x L D₁ β₀).ofLp
    HasDerivWithinAt (thetaStarSmooth f σ x L D₀ D₁) (xᵀ *ᵥ rhs) (Set.Icc 0 1) t₀ := by
  intro β₀ K₀ rhs
  have hβ := (implicit_contDiffWithinAt_and_hasDerivWithinAt ht₀
    (contDiff_smoothenedGrad f σ x L D₀ D₁)
    (smoothenedGrad_betaStarSmooth f hσ x hL.posSemidef D₀ D₁ ht₀.1 ht₀.2)
    (fun t ht _ hgrad ↦
      eq_betaStarSmooth_of_smoothenedGrad_eq_zero f hσ x hL.posSemidef D₀ D₁ ht.1 ht.2 hgrad)
    (hasFDerivAt_smoothenedGrad_fst f σ x L D₀ D₁ t₀ β₀)
    (hasFDerivAt_smoothenedGrad_snd f σ x L D₀ D₁ t₀ β₀)
    (hessianMatrix_posDef f hσ x hL.posSemidef D₀ D₁ ht₀.1 ht₀.2 β₀)).2
  have hLx := (linearScoreCLM x).hasFDerivAt.comp_hasDerivWithinAt t₀ hβ
  rw [linearScoreCLM_apply_toLp] at hLx
  have hK : hessianMatrix f σ x L D₀ D₁ t₀ β₀ = K₀ := rfl
  have hneg : -(K₀⁻¹ *ᵥ (gbtGrad f σ x L D₁ β₀ - gbtGrad f σ x L D₀ β₀).ofLp) = rhs := by
    rw [← Matrix.mulVec_neg]
    exact congrArg (K₀⁻¹ *ᵥ ·) (funext fun d ↦ by simp [PiLp.sub_apply])
  rw [hK, hneg] at hLx
  exact hLx

omit [DecidableEq Feat] in
/-- Update derivative formula along `Set.Icc 0 1` for `thetaStarSmooth` with
`D₁ = updateDataset n r hr D₀` (`n < D₀.length`). -/
theorem hasDerivWithinAt_thetaStarSmooth_update (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ : Dataset Alt R) {n : ℕ} (hn : n < D₀.length) (r : ℝ) (hr : r ∈ R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let D₁ := updateDataset n r hr D₀
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H : Matrix Alt Alt ℝ := empiricalHessian f D₀ (thetaStarSmooth f σ x L D₀ D₁ t)
    HasDerivWithinAt (thetaStarSmooth f σ x L D₀ D₁)
      ((r - D₀[n].val) • (((1 + X * (L + H))⁻¹ * X) *ᵥ diffVec D₀[n].fst D₀[n].snd))
      (Set.Icc 0 1) t := by
  intro D₁ X H
  have heq : thetaStarSmooth f σ x L D₀ D₁ = thetaStarOpSmooth f σ x L D₀ (.update n r hr) :=
    funext (thetaStarSmooth_updateDataset_eq f σ x L D₀ n r hr)
  have hH_eq : H = empiricalHessian f D₀ (thetaStarOpSmooth f σ x L D₀ (.update n r hr) t) := by
    simp only [H, heq]
  rw [heq, hH_eq]
  exact (hasDerivWithinAt_thetaStarOpSmooth_update f hσ x hL D₀ hn r hr ht.1).mono
    (Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)

omit [DecidableEq Feat] in
/-- Append derivative formula along `Set.Icc 0 1` for `thetaStarSmooth` with
`D₁ = appendDataset s D₀`. -/
theorem hasDerivWithinAt_thetaStarSmooth_append (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ : Dataset Alt R) (s : CompSample Alt R) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let D₁ := appendDataset s D₀
    let θ_t := thetaStarSmooth f σ x L D₀ D₁ t
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    let H_t : Matrix Alt Alt ℝ := empiricalHessian f D₀ θ_t +
      (t * f.phiSecondDeriv (θ_t s.fst - θ_t s.snd)) • edgeLaplacian s.fst s.snd
    HasDerivWithinAt (thetaStarSmooth f σ x L D₀ D₁)
      ((s.val - f.phiDeriv (θ_t s.fst - θ_t s.snd)) •
        (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec s.fst s.snd))
      (Set.Icc 0 1) t := by
  intro D₁ θ_t X H_t
  have heq : thetaStarSmooth f σ x L D₀ D₁ = thetaStarOpSmooth f σ x L D₀ (.append s) :=
    funext (thetaStarSmooth_appendDataset_eq f σ x L D₀ s)
  have hop := (hasDerivWithinAt_thetaStarOpSmooth_append f hσ x hL D₀ s ht.1).mono
    (Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
  rw [← heq, add_assoc L] at hop
  exact hop

/-- **Counterexample to the unsigned update derivative prefactor on reversed-orientation samples**:
for `D₀ = [(1, 0, 0)]`, `D₀[0]` is equivalent to `(0, 1, 0)` (`a = 0, b = 1, s = 0`), yet updating
index `0` to `r = 1` (`r - s = 1 > 0`) yields `D₁ = [(1, 0, 1)]`, strictly decreasing alternative
`0`'s score (`-1/3 < 0`) and refuting the literal `(r - s)` prefactor on `Set.Ici 0`. -/
theorem not_literal_update_deriv_sign_fin2 :
    let D₀ : Dataset (Fin 2) Set.univ := [CompSample.ofTriple 1 0 0 (by decide) (Set.mem_univ _)]
    let op : BasicDatasetOp (Fin 2) Set.univ := .update 0 1 (Set.mem_univ 1)
    let X : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) ^ 2 • ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1)
    let θ := thetaStarOpSmooth gaussianRootLaw 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 D₀ op
    CompSampleEquiv (D₀[0]'Nat.zero_lt_one)
        (CompSample.ofTriple 0 1 0 (by decide) (Set.mem_univ _)) ∧
      θ 1 0 < θ 0 0 ∧
      ¬ ∀ μ ∈ Set.Ici (0 : ℝ),
        let H := empiricalHessian gaussianRootLaw D₀ (θ μ)
        HasDerivWithinAt (fun lam ↦ θ lam 0)
          (((1 : ℝ) - 0) * (((1 + X * (0 + H))⁻¹ * X) *ᵥ diffVec 0 1) 0) (Set.Ici 0) μ := by
  intro D₀ op X θ
  have hequiv : CompSampleEquiv (D₀[0]'Nat.zero_lt_one)
      (CompSample.ofTriple 0 1 0 (by decide) (Set.mem_univ _)) :=
    Or.inr ⟨rfl, rfl, by change (0 : ℝ) = -0; norm_num⟩
  have hlt : θ 1 0 < θ 0 0 := by
    dsimp only [θ]
    rw [thetaStarOpSmooth_zero, thetaStarOpSmooth_one isSymmetricAroundZero_univ]
    have hβ₀ : betaStar gaussianRootLaw 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 D₀ = 0 := by
      refine (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos 1 Matrix.PosSemidef.zero D₀
        ?_).symm
      ext d; fin_cases d <;>
      · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
          one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D₀, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv, linearScore_one,
          PiLp.zero_apply]
        change 0 + (0 - 0 - 0) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) _ 1 -
          (1 : Matrix (Fin 2) (Fin 2) ℝ) _ 0) = 0; simp
    let D₁ := op.apply isSymmetricAroundZero_univ D₀
    have hD₁_eq : D₁ = [CompSample.ofTriple 1 0 1 (by decide) (Set.mem_univ _)] := rfl
    have hβ₁ : betaStar gaussianRootLaw 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 D₁ =
        !₂[-(1 / 3 : ℝ), (1 / 3 : ℝ)] := by
      refine (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos 1 Matrix.PosSemidef.zero D₁
        ?_).symm
      rw [hD₁_eq]; ext d; fin_cases d
      · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
          one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv, linearScore_one,
          PiLp.zero_apply, Matrix.one_apply]
        change -(1 / 3 : ℝ) + ((1 / 3 - -(1 / 3)) - 1) * (0 - 1) = 0; norm_num
      · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
          one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv, linearScore_one,
          PiLp.zero_apply, Matrix.one_apply]
        change (1 / 3 : ℝ) + ((1 / 3 - -(1 / 3)) - 1) * (1 - 0) = 0; norm_num
    change linearGBT gaussianRootLaw 1 1 0 D₁ 0 < linearGBT gaussianRootLaw 1 1 0 D₀ 0
    rw [linearGBT_def, linearGBT_def, linearScore_one, linearScore_one, hβ₀, hβ₁]; norm_num
  refine ⟨hequiv, hlt, fun hall ↦ ?_⟩
  have h1_good : IsGoodEmbedding (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h1_oh : IsOneHotEncoding (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      convert isOneHotEncoding_oneHotMatrix (id : Fin 2 → Fin 2)
      ext d a; simp [oneHotMatrix_apply, Matrix.one_apply, eq_comm]
    exact h1_oh.isGoodEmbedding
  have hcont : ContinuousOn (fun lam ↦ θ lam 0) (Set.Ici 0) :=
    (contDiffOn_thetaStarOpSmooth_apply gaussianRootLaw one_pos 1 isLaplacian_zero D₀ op
      0).continuousOn
  have hmono : MonotoneOn (fun lam ↦ θ lam 0) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (fun μ hμ ↦ (hall μ (interior_subset hμ)).mono interior_subset) fun μ _ ↦ ?_
    let H := empiricalHessian gaussianRootLaw D₀ (θ μ)
    have hg := h1_good (0 + H) (isLaplacian_zero.add (isLaplacian_empiricalHessian _ _ _))
    have hX_eq : X = (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 := by simp [X]
    rw [isGoodFor_def, ← hX_eq, isGoodGramFor_iff_dotProduct_diffVec] at hg
    have h01 : 0 ≤ (((1 + X * (0 + H))⁻¹ * X) *ᵥ diffVec 0 1) 0 := by
      simpa [single_dotProduct, one_mul] using hg 0 1
    linarith
  linarith [hlt, hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    zero_le_one]

omit [DecidableEq Feat] in
/-- Fundamental Theorem of Calculus along the convex dataset interpolation path:
`linearGBT f σ x L D₁ a - linearGBT f σ x L D₀ a = ∫ t in (0 : ℝ)..1, g t`
whenever `HasDerivWithinAt (fun s ↦ thetaStarSmooth ... s a) (g t) (Set.Icc 0 1) t` holds for all
`t ∈ [0, 1]` and `g` is interval integrable on `[0, 1]`. -/
theorem thetaStarSmooth_one_sub_zero_eq_integral (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) (a : Alt) {g : ℝ → ℝ}
    (hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ thetaStarSmooth f σ x L D₀ D₁ s a) (g t) (Set.Icc 0 1) t)
    (hg_int : IntervalIntegrable g MeasureTheory.volume 0 1) :
    linearGBT f σ x L D₁ a - linearGBT f σ x L D₀ a = ∫ t in (0 : ℝ)..1, g t := by
  have hcont : ContinuousOn (fun s ↦ thetaStarSmooth f σ x L D₀ D₁ s a) (Set.Icc 0 1) :=
    (contDiffOn_thetaStarSmooth_apply f hσ x hL D₀ D₁ a).continuousOn
  have hderiv_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ thetaStarSmooth f σ x L D₀ D₁ s a) (g t) t := fun t ht ↦
    (hg_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont hderiv_open hg_int
  simpa only [thetaStarSmooth_one, thetaStarSmooth_zero] using hftc.symm

end ImplicitFunctionDerivatives

/-! ### 2. Main monotonicity theorems for good, diffusion, classical, and one-hot embeddings -/

section MonotonicityTheorems

variable {Alt Feat : Type*} [Fintype Alt] [DecidableEq Alt] [Fintype Feat] [DecidableEq Feat]
  {R : Set ℝ}

omit [DecidableEq Feat] in
private lemma linearGBT_monotone_append (f : RootLaw R)
    {σ : ℝ} (hσ : 0 < σ) {x : Matrix Feat Alt ℝ} (hx : IsGoodEmbedding (σ • x))
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a : Alt) (D : Dataset Alt R)
    (s : CompSample Alt R) (hs : ∃ b : Alt, AppendInfinitelyFavors s a b) :
    linearGBT f σ x L D a ≤ linearGBT f σ x L (appendDataset s D) a := by
  classical
  obtain ⟨b, hab, m, hm, hcases⟩ := hs
  let D₁ := appendDataset s D
  let θ : ℝ → Alt → ℝ := thetaStarSmooth f σ x L D D₁
  let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
  have hX_gram : X = (σ • x)ᵀ * (σ • x) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  let g : ℝ → ℝ := fun t ↦
    (s.val - f.phiDeriv (θ t s.fst - θ t s.snd)) *
      (((1 + X * (L + (empiricalHessian f D (θ t) +
        (t * f.phiSecondDeriv (θ t s.fst - θ t s.snd)) •
          edgeLaplacian s.fst s.snd)))⁻¹ * X) *ᵥ diffVec s.fst s.snd) a
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    let H_t := empiricalHessian f D (θ t) +
      (t * f.phiSecondDeriv (θ t s.fst - θ t s.snd)) • edgeLaplacian s.fst s.snd
    have hH_lap : IsLaplacian H_t :=
      (isLaplacian_empiricalHessian f D (θ t)).add
        ((isLaplacian_edgeLaplacian s.fst s.snd).smul
          (mul_nonneg ht.1 (f.phiSecondDeriv_nonneg _)))
    have hLH_lap : IsLaplacian (L + H_t) := hL.add hH_lap
    have hgood := hx (L + H_t) hLH_lap
    rw [isGoodFor_def, ← hX_gram, isGoodGramFor_iff_dotProduct_diffVec] at hgood
    have hdiff_nonneg : ∀ u v : Alt,
        0 ≤ (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec u v) u := fun u v ↦ by
      simpa [single_dotProduct, one_mul] using hgood u v
    rcases hcases with ⟨hfst, hsnd, hval⟩ | ⟨hfst, hsnd, hval⟩
    · change 0 ≤ (s.val - f.phiDeriv (θ t s.fst - θ t s.snd)) *
        (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec s.fst s.snd) a
      rw [hfst, hsnd, hval]
      exact mul_nonneg (f.sub_phiDeriv_nonneg_of_isGreatest hm _) (hdiff_nonneg a b)
    · have hdiff_swap : (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec b a) a =
          -((((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec a b) a) := by
        rw [diffVec_swap a b, Matrix.mulVec_neg, Pi.neg_apply]
      change 0 ≤ (s.val - f.phiDeriv (θ t s.fst - θ t s.snd)) *
        (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec s.fst s.snd) a
      rw [hfst, hsnd, hval, hdiff_swap]
      have hneg : θ t b - θ t a = -(θ t a - θ t b) := by ring
      rw [hneg, f.phiDeriv_neg]
      have hmul_eq : (-m - -f.phiDeriv (θ t a - θ t b)) *
          -(((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec a b) a =
          (m - f.phiDeriv (θ t a - θ t b)) *
            (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec a b) a := by ring
      rw [hmul_eq]
      exact mul_nonneg (f.sub_phiDeriv_nonneg_of_isGreatest hm _) (hdiff_nonneg a b)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ θ u a) (g t) (Set.Icc 0 1) t := fun t ht ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ)
      a).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_thetaStarSmooth_append f hσ x hL D s ht)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((contDiffOn_thetaStarSmooth_apply f hσ x hL D D₁ a).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) (by simp)).congr fun t ht ↦
      ((hg_deriv t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm
  have hsub : linearGBT f σ x L D₁ a - linearGBT f σ x L D a = ∫ t in (0 : ℝ)..1, g t :=
    thetaStarSmooth_one_sub_zero_eq_integral f hσ x hL D D₁ a hg_deriv
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_nonneg zero_le_one hg_nonneg
  linarith

omit [DecidableEq Feat] in
private lemma linearGBT_monotone_update (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    {x : Matrix Feat Alt ℝ} (hx : IsGoodEmbedding (σ • x))
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a : Alt) (D : Dataset Alt R)
    (n : ℕ) (r : ℝ) (hr : r ∈ R) (hu : ∃ b : Alt, UpdateFavors D n r a b) :
    linearGBT f σ x L D a ≤ linearGBT f σ x L (updateDataset n r hr D) a := by
  classical
  obtain ⟨b, hn, hcases⟩ := hu
  let D₁ := updateDataset n r hr D
  let θ : ℝ → Alt → ℝ := thetaStarSmooth f σ x L D D₁
  let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
  have hX_gram : X = (σ • x)ᵀ * (σ • x) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  let g : ℝ → ℝ := fun t ↦
    (r - D[n].val) *
      (((1 + X * (L + empiricalHessian f D (θ t)))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd) a
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := by
    intro t _
    let H_t := empiricalHessian f D (θ t)
    have hLH_lap : IsLaplacian (L + H_t) := hL.add (isLaplacian_empiricalHessian f D (θ t))
    have hgood := hx (L + H_t) hLH_lap
    rw [isGoodFor_def, ← hX_gram, isGoodGramFor_iff_dotProduct_diffVec] at hgood
    have hdiff_nonneg : ∀ u v : Alt,
        0 ≤ (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec u v) u := fun u v ↦ by
      simpa [single_dotProduct, one_mul] using hgood u v
    rcases hcases with ⟨hfst, hsnd, hle⟩ | ⟨hfst, hsnd, hle⟩
    · change 0 ≤ (r - D[n].val) *
        (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd) a
      rw [hfst, hsnd]
      exact mul_nonneg (sub_nonneg.mpr hle) (hdiff_nonneg a b)
    · have hdiff_swap : diffVec D[n].fst D[n].snd = -diffVec a b := by
        rw [hfst, hsnd, diffVec_swap a b]
      change 0 ≤ (r - D[n].val) *
        (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec D[n].fst D[n].snd) a
      rw [hdiff_swap, Matrix.mulVec_neg, Pi.neg_apply]
      have hmul_eq : (r - D[n].val) * -(((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec a b) a =
          (D[n].val - r) * (((1 + X * (L + H_t))⁻¹ * X) *ᵥ diffVec a b) a := by ring
      rw [hmul_eq]
      exact mul_nonneg (sub_nonneg.mpr hle) (hdiff_nonneg a b)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ θ u a) (g t) (Set.Icc 0 1) t := fun t ht ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Alt ↦ ℝ)
      a).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_thetaStarSmooth_update f hσ x hL D hn r hr ht)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((contDiffOn_thetaStarSmooth_apply f hσ x hL D D₁ a).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) (by simp)).congr fun t ht ↦
      ((hg_deriv t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm
  have hsub : linearGBT f σ x L D₁ a - linearGBT f σ x L D a = ∫ t in (0 : ℝ)..1, g t :=
    thetaStarSmooth_one_sub_zero_eq_integral f hσ x hL D D₁ a hg_deriv
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_nonneg zero_le_one hg_nonneg
  linarith

omit [DecidableEq Feat] in
/-- **Monotonicity of Linear GBT under good embeddings**: if `0 < σ`, `L` is a Laplacian matrix,
and `x` is a good embedding (`IsGoodEmbedding x`), then `linearGBT f σ x L` is monotone
(`IsMonotoneModel hR`). -/
theorem linearGBT_monotone_of_isGoodEmbedding (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    {σ : ℝ} (hσ : 0 < σ) {x : Matrix Feat Alt ℝ} (hx : IsGoodEmbedding x)
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) :
    IsMonotoneModel hR (linearGBT f σ x L) := by
  have hxσ : IsGoodEmbedding (σ • x) := hx.smul σ
  rw [isMonotoneModel_iff_step]
  refine ⟨fun D n ↦ linearGBT_exchangeSample hR f σ x L n D,
    fun D N permN ↦ linearGBT_shuffleDataset f σ x L N permN D,
    fun a D s hs ↦ linearGBT_monotone_append f hσ hxσ hL a D s hs,
    fun a D n r hr hu ↦ linearGBT_monotone_update f hσ hxσ hL a D n r hr hu⟩

omit [DecidableEq Feat] in
/-- **Monotonicity of Linear GBT under diffusion embeddings**: for every diffusion embedding `x`
(`IsDiffusionEmbedding x`), every `0 < σ`, and every Laplacian matrix `L`, `linearGBT f σ x L` is
monotone. -/
theorem linearGBT_monotone_of_isDiffusionEmbedding (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    {σ : ℝ} (hσ : 0 < σ) {x : Matrix Feat Alt ℝ} (hx : IsDiffusionEmbedding x)
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) :
    IsMonotoneModel hR (linearGBT f σ x L) :=
  linearGBT_monotone_of_isGoodEmbedding hR f hσ hx.isGoodEmbedding hL

/-- **Monotonicity of classical GBT**: `classicalGBT f σ` (`x = 1`, `L = 0`) is monotone for every
root law `f` and `0 < σ`. -/
theorem classicalGBT_monotone (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    {σ : ℝ} (hσ : 0 < σ) :
    IsMonotoneModel hR (classicalGBT (Alt := Alt) (R := R) f σ) := by
  have h1 : IsOneHotEncoding (1 : Matrix Alt Alt ℝ) := by
    convert isOneHotEncoding_oneHotMatrix (id : Alt → Alt)
    ext d a; simp [oneHotMatrix_apply, Matrix.one_apply, eq_comm]
  exact linearGBT_monotone_of_isDiffusionEmbedding hR f hσ h1.isDiffusionEmbedding isLaplacian_zero

omit [DecidableEq Feat] in
/-- **Monotonicity of residual one-hot Linear GBT**: for every one-hot encoding `x`, residual
scale `s : ℝ`, `0 < σ`, and Laplacian matrix `L`, `linearGBT f σ (appendScaledIdentity x s) L` is
monotone. -/
theorem linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity
    (hR : IsSymmetricAroundZero R) (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    {x : Matrix Feat Alt ℝ} (hx : IsOneHotEncoding x) (s : ℝ)
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) :
    IsMonotoneModel hR (linearGBT f σ (appendScaledIdentity x s) L) :=
  linearGBT_monotone_of_isDiffusionEmbedding hR f hσ
    (isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding hx s) hL

omit [DecidableEq Feat] in
/-- **Monotonicity of pure one-hot Linear GBT**: for every one-hot encoding `x`, `0 < σ`, and
Laplacian matrix `L`, `linearGBT f σ x L` is monotone. -/
theorem linearGBT_monotone_of_isOneHotEncoding (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    {σ : ℝ} (hσ : 0 < σ) {x : Matrix Feat Alt ℝ} (hx : IsOneHotEncoding x)
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) :
    IsMonotoneModel hR (linearGBT f σ x L) :=
  linearGBT_monotone_of_isDiffusionEmbedding hR f hσ hx.isDiffusionEmbedding hL

end MonotonicityTheorems

/-! ### 3. Non-monotonicity counterexample and intended-domain generalization witnesses -/

section CounterexamplesAndWitnesses

/-- Two-dimensional feature embedding on `Fin 3` with columns `x_0 = (1, 0)`, `x_1 = (2, 0)`,
`x_2 = (0, 1)`, demonstrating failure of monotonicity for collinear unequal-norm features. -/
def introCounterexampleEmb : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 0], ![0, 0, 1]]

/-- **Collinear feature non-monotonicity counterexample**: with `x_0 = (1, 0)`, `x_1 = (2, 0)`,
`x_2 = (0, 1)`, `L = 0`, `σ = 1`, `f = bernoulliIccRootLaw`, `D₀ = []`, and `D₁ = [(0, 1, 1)]`,
appending a maximum-favoring comparison for `0` over `1` strictly decreases alternative `0`'s
inferred score (`linearGBT ... D₁ 0 < 0 = linearGBT ... D₀ 0`), violating `IsMonotoneModel`. -/
theorem not_isMonotoneModel_introExample :
    ¬ IsMonotoneModel isSymmetricAroundZero_Icc_neg_one_one
      (linearGBT bernoulliIccRootLaw 1 introCounterexampleEmb 0) := by
  intro hmono
  let hR := isSymmetricAroundZero_Icc_neg_one_one
  let s : CompSample (Fin 3) (Set.Icc (-1 : ℝ) 1) :=
    CompSample.ofTriple 0 1 1 (by decide) (by norm_num)
  let D₀ : Dataset (Fin 3) (Set.Icc (-1 : ℝ) 1) := []
  let D₁ : Dataset (Fin 3) (Set.Icc (-1 : ℝ) 1) := appendDataset s D₀
  have hfav : FavorsPreorder hR (0 : Fin 3) D₀ D₁ :=
    StepFavors.favorsPreorder (Or.inr (Or.inr (Or.inl ⟨s, 1, ⟨by decide, 1,
      isMaxInSet_Icc (by norm_num), Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩)))
  have hle : linearGBT bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₀ 0 ≤
      linearGBT bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₁ 0 := hmono 0 hfav
  have hβ₀ : betaStar bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₀ = 0 := by
    refine (eq_betaStar_of_gbtGrad_eq_zero bernoulliIccRootLaw one_pos introCounterexampleEmb
      Matrix.PosSemidef.zero D₀ ?_).symm
    ext d; fin_cases d <;> simp [gbtGrad_def, D₀]
  have hθ₀ : linearGBT bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₀ 0 = 0 := by
    rw [linearGBT_def, hβ₀, linearScore_apply]; simp
  have hgrad1 : gbtGrad bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₁
      (betaStar bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₁) = 0 :=
    gbtGrad_betaStar bernoulliIccRootLaw one_pos introCounterexampleEmb Matrix.PosSemidef.zero D₁
  let β₁ := betaStar bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₁
  have h0_coord := congr_arg (fun β : EuclideanSpace ℝ (Fin 2) ↦ β 0) hgrad1
  rw [gbtGrad_def] at h0_coord
  have hphi_eq : bernoulliIccRootLaw.phiDeriv = bernoulliRootLaw.phiDeriv := rfl
  have hdiff : linearScore introCounterexampleEmb β₁ 0 - linearScore introCounterexampleEmb β₁ 1 =
      -(β₁ 0) := by
    simp only [linearScore_apply, Fin.sum_univ_two, Fin.isValue, introCounterexampleEmb,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h0_coord' : β₁ 0 + (Real.tanh (-(β₁ 0)) - 1) * (1 - 2) = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one, one_mul,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D₁, D₀,
      appendDataset_def, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hphi_eq, bernoulliRootLaw_phiDeriv, s, CompSample.ofTriple_fst,
      CompSample.ofTriple_snd, CompSample.ofTriple_val] at h0_coord
    change β₁ 0 + (Real.tanh (linearScore introCounterexampleEmb β₁ 0 -
        linearScore introCounterexampleEmb β₁ 1) - 1) *
      (introCounterexampleEmb 0 0 - introCounterexampleEmb 0 1) = 0 at h0_coord
    rw [hdiff] at h0_coord
    simpa [introCounterexampleEmb] using h0_coord
  have htanh_lt : Real.tanh (-(β₁ 0)) < 1 := Real.tanh_lt_one _
  have hβ1_neg : β₁ 0 < 0 := by linarith
  have hθ₁ : linearGBT bernoulliIccRootLaw 1 introCounterexampleEmb 0 D₁ 0 = β₁ 0 := by
    rw [linearGBT_def, linearScore_apply]
    simp [Fin.sum_univ_two, introCounterexampleEmb, β₁]
  linarith [hθ₀, hθ₁, hle]

/-- **Gaussian generalization and monotonicity witness on `Set.univ`**: with `Alt = Fin 3`,
one-hot class map `cls = ![0, 0, 1]`, residual scale `1`, path Laplacian
`L = edgeLaplacian 0 1 + edgeLaplacian 1 2`, `σ = 1`, `f = gaussianRootLaw`, and `D = [(0, 2, 1)]`
(where alternative `1` is uncompared):
1. `classicalGBT gaussianRootLaw 1 D 1 = 0`,
2. `IsMonotoneModel isSymmetricAroundZero_univ (linearGBT gaussianRootLaw 1 x L)`, and
3. `linearGBT gaussianRootLaw 1 x L D 1 ≠ 0`. -/
theorem exists_intended_domain_generalization_witness :
    let cls : Fin 3 → Fin 2 := ![0, 0, 1]
    let x := appendScaledIdentity (oneHotMatrix cls) 1
    let L : Matrix (Fin 3) (Fin 3) ℝ := edgeLaplacian 0 1 + edgeLaplacian 1 2
    let D : Dataset (Fin 3) Set.univ := [CompSample.ofTriple 0 2 1 (by decide) (Set.mem_univ 1)]
    classicalGBT gaussianRootLaw 1 D 1 = 0 ∧
      IsMonotoneModel isSymmetricAroundZero_univ (linearGBT gaussianRootLaw 1 x L) ∧
      linearGBT gaussianRootLaw 1 x L D 1 ≠ 0 := by
  intro cls x L D
  have hx : IsOneHotEncoding (oneHotMatrix cls) := isOneHotEncoding_oneHotMatrix cls
  have hL : IsLaplacian L := (isLaplacian_edgeLaplacian 0 1).add (isLaplacian_edgeLaplacian 1 2)
  refine ⟨?_, ?_, ?_⟩
  · exact classicalGBT_eq_zero_of_uncompared gaussianRootLaw one_pos D (fun s hs ↦ by
      simp only [D, List.mem_singleton] at hs; subst hs; exact ⟨by decide, by decide⟩)
  · exact linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity isSymmetricAroundZero_univ
      gaussianRootLaw one_pos hx 1 hL
  · intro h1_zero
    let βsol : EuclideanSpace ℝ (Fin 2 ⊕ Fin 3) :=
      WithLp.toLp 2 (Sum.elim ![1 / 8, -(1 / 8)] ![3 / 16, -(1 / 16), -(1 / 8)])
    have hscore_sol : ∀ a : Fin 3, linearScore x βsol a =
        (if a = 0 then (5 / 16 : ℝ) else if a = 1 then (1 / 16 : ℝ) else -(1 / 4 : ℝ)) := by
      intro a
      fin_cases a <;>
      · simp only [linearScore_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three,
          x, cls, appendScaledIdentity_inl, appendScaledIdentity_inr, oneHotMatrix_apply,
          βsol, Sum.elim_inl, Sum.elim_inr]
        norm_num
    have hLscore : ∀ a : Fin 3, ((L *ᵥ linearScore x βsol) a) =
        (if a = 0 then (1 / 4 : ℝ) else if a = 1 then (1 / 16 : ℝ) else -(5 / 16 : ℝ)) := by
      intro a
      fin_cases a <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, L, Matrix.add_apply,
          edgeLaplacian_apply, hscore_sol]
        norm_num
    have hgrad_sol : gbtGrad gaussianRootLaw 1 x L D βsol = 0 := by
      ext d
      rw [gbtGrad_def]
      have hmul_eq : ((x * L * xᵀ) *ᵥ βsol.ofLp) d = (x *ᵥ (L *ᵥ linearScore x βsol)) d := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        refine congrArg (fun v ↦ (x *ᵥ (L *ᵥ v)) d) (funext fun a ↦ ?_)
        change (∑ j, xᵀ a j * βsol.ofLp j) = linearScore x βsol a
        simp [linearScore_apply, Matrix.transpose_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one, one_mul,
        D, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv,
        hscore_sol, CompSample.ofTriple_fst, CompSample.ofTriple_snd, CompSample.ofTriple_val,
        PiLp.zero_apply]
      rw [hmul_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [hLscore]
      rcases d with d | d <;> fin_cases d <;>
      · simp only [x, cls, appendScaledIdentity_inl, appendScaledIdentity_inr, oneHotMatrix_apply,
          βsol, Sum.elim_inl, Sum.elim_inr]
        norm_num
    have hβ_sol : betaStar gaussianRootLaw 1 x L D = βsol :=
      (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos x hL.posSemidef D hgrad_sol).symm
    have hscore1 : linearGBT gaussianRootLaw 1 x L D 1 = 1 / 16 := by
      rw [linearGBT_def, hβ_sol]
      simpa using hscore_sol 1
    linarith [hscore1, h1_zero]

/-- **Intended-domain non-vacuity and generalization witness on `Set.Icc (-1) 1`**:
with `f = bernoulliIccRootLaw`, `Alt = Fin 3`, `cls = ![0, 0, 1]`,
`x = appendScaledIdentity (oneHotMatrix cls) 1`, `L = edgeLaplacian 0 1 + edgeLaplacian 1 2`,
`σ = 1`, and `D = [(0, 2, 1)]`:
1. `AppendInfinitelyFavors` is non-vacuous on `(0, 2)`,
2. `UpdateFavors` is non-vacuous on `[(0, 2, 0)]`,
3. `classicalGBT bernoulliIccRootLaw 1 D 1 = 0` (classical GBT assigns zero to uncompared `1`),
4. `linearGBT bernoulliIccRootLaw 1 x L` is monotone on `Set.Icc (-1) 1`, and
5. `0 < linearGBT bernoulliIccRootLaw 1 x L D 1` (strictly positive generalization to `1`). -/
theorem exists_intended_domain_icc_witness :
    let cls : Fin 3 → Fin 2 := ![0, 0, 1]
    let x := appendScaledIdentity (oneHotMatrix cls) 1
    let L : Matrix (Fin 3) (Fin 3) ℝ := edgeLaplacian 0 1 + edgeLaplacian 1 2
    let D : Dataset (Fin 3) (Set.Icc (-1 : ℝ) 1) :=
      [CompSample.ofTriple 0 2 1 (by decide) (by norm_num)]
    (∃ s : CompSample (Fin 3) (Set.Icc (-1 : ℝ) 1), AppendInfinitelyFavors s 0 2) ∧
      UpdateFavors
        ([CompSample.ofTriple 0 2 0 (by decide) (by norm_num)] :
          Dataset (Fin 3) (Set.Icc (-1 : ℝ) 1)) 0 1 0 2 ∧
      classicalGBT bernoulliIccRootLaw 1 D 1 = 0 ∧
      IsMonotoneModel isSymmetricAroundZero_Icc_neg_one_one
        (linearGBT bernoulliIccRootLaw 1 x L) ∧
      0 < linearGBT bernoulliIccRootLaw 1 x L D 1 := by
  intro cls x L D
  have hx : IsOneHotEncoding (oneHotMatrix cls) := isOneHotEncoding_oneHotMatrix cls
  have hL : IsLaplacian L := (isLaplacian_edgeLaplacian 0 1).add (isLaplacian_edgeLaplacian 1 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨CompSample.ofTriple 0 2 1 (by decide) (by norm_num),
      by decide, 1, isMaxInSet_Icc (by norm_num), Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨by simp, Or.inl ⟨rfl, rfl, by change (0 : ℝ) ≤ 1; norm_num⟩⟩
  · exact classicalGBT_eq_zero_of_uncompared bernoulliIccRootLaw one_pos D (fun s hs ↦ by
      simp only [D, List.mem_singleton] at hs; subst hs; exact ⟨by decide, by decide⟩)
  · exact linearGBT_monotone_of_isOneHotEncoding_appendScaledIdentity
      isSymmetricAroundZero_Icc_neg_one_one bernoulliIccRootLaw one_pos hx 1 hL
  · let β := betaStar bernoulliIccRootLaw 1 x L D
    let θ := linearScore x β
    let g := Real.tanh (θ 0 - θ 2) - 1
    have hphi_eq : bernoulliIccRootLaw.phiDeriv = bernoulliRootLaw.phiDeriv := rfl
    have hgrad := gbtGrad_betaStar bernoulliIccRootLaw one_pos x hL.posSemidef D
    have hcoord : ∀ k : Fin 2 ⊕ Fin 3,
        β k + (x *ᵥ (L *ᵥ θ)) k + g * (x k 0 - x k 2) = 0 := by
      intro k
      have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 3) ↦ v k) hgrad
      rw [gbtGrad_def] at hk
      have hmul_eq : ((x * L * xᵀ) *ᵥ β.ofLp) k = (x *ᵥ (L *ᵥ θ)) k := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        refine congrArg (fun v ↦ (x *ᵥ (L *ᵥ v)) k) (funext fun a ↦ ?_)
        change (∑ j, xᵀ a j * β.ofLp j) = θ a
        simp [θ, linearScore_apply, Matrix.transpose_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one, one_mul,
        D, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hphi_eq,
        bernoulliRootLaw_phiDeriv, CompSample.ofTriple_fst, CompSample.ofTriple_snd,
        CompSample.ofTriple_val, PiLp.zero_apply] at hk
      change β k + ((x * L * xᵀ) *ᵥ β.ofLp) k + g * (x k 0 - x k 2) = 0 at hk
      rwa [hmul_eq] at hk
    have hL0 : (L *ᵥ θ) 0 = θ 0 - θ 1 := by
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, edgeLaplacian_apply]; ring
    have hL1 : (L *ᵥ θ) 1 = 2 * θ 1 - θ 0 - θ 2 := by
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, edgeLaplacian_apply]; ring
    have hL2 : (L *ᵥ θ) 2 = θ 2 - θ 1 := by
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, edgeLaplacian_apply]; ring
    have hxv : ∀ k : Fin 2 ⊕ Fin 3, (x *ᵥ (L *ᵥ θ)) k =
        x k 0 * (θ 0 - θ 1) + x k 1 * (2 * θ 1 - θ 0 - θ 2) + x k 2 * (θ 2 - θ 1) := by
      intro k
      have hsum : (x *ᵥ (L *ᵥ θ)) k =
          x k 0 * (L *ᵥ θ) 0 + x k 1 * (L *ᵥ θ) 1 + x k 2 * (L *ᵥ θ) 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hsum, hL0, hL1, hL2]
    have hθ0 : θ 0 = β (Sum.inl 0) + β (Sum.inr 0) := by
      simp [θ, linearScore_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        x, cls, appendScaledIdentity_inl, appendScaledIdentity_inr, oneHotMatrix_apply]
    have hθ1 : θ 1 = β (Sum.inl 0) + β (Sum.inr 1) := by
      simp [θ, linearScore_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        x, cls, appendScaledIdentity_inl, appendScaledIdentity_inr, oneHotMatrix_apply]
    have hθ2 : θ 2 = β (Sum.inl 1) + β (Sum.inr 2) := by
      simp [θ, linearScore_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        x, cls, appendScaledIdentity_inl, appendScaledIdentity_inr, oneHotMatrix_apply]
    have heq_inl0 : β (Sum.inl 0) + (θ 1 - θ 2) + g = 0 := by
      have h := hcoord (Sum.inl 0); rw [hxv] at h; simp [x, cls] at h; linarith
    have heq_inl1 : β (Sum.inl 1) + (θ 2 - θ 1) - g = 0 := by
      have h := hcoord (Sum.inl 1); rw [hxv] at h; simp [x, cls] at h; linarith
    have heq_inr0 : β (Sum.inr 0) + (θ 0 - θ 1) + g = 0 := by
      have h := hcoord (Sum.inr 0); rw [hxv] at h; simp [x] at h; linarith
    have heq_inr1 : β (Sum.inr 1) + (2 * θ 1 - θ 0 - θ 2) = 0 := by
      have h := hcoord (Sum.inr 1); rw [hxv] at h; simp [x] at h; linarith
    have heq_inr2 : β (Sum.inr 2) + (θ 2 - θ 1) - g = 0 := by
      have h := hcoord (Sum.inr 2); rw [hxv] at h; simp [x] at h; linarith
    have hg_neg : g < 0 := sub_neg.mpr (Real.tanh_lt_one (θ 0 - θ 2))
    change 0 < θ 1
    linarith

end CounterexamplesAndWitnesses

end Papers.arxiv_2506_08616

end
