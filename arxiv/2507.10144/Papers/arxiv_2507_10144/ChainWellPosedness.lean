module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.ChainOfSolvents

import PaperLib.NumberTheory.ClassFieldHecke.CubicLatticeCount
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Generic and Almost-Sure Well-Posedness of the Chain of Solvents

Generic Lebesgue and Gaussian almost-sure well-posedness of the repaired backward chain-of-solvents
construction, both for the initial node and simultaneously across all cyclic front-swap
permutations, together with a concrete `d = 3, b = 2` non-sufficiency witness, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), from Section 2.4 of Nian Shao, *A structural
bound for cluster robustness of randomized small-block Lanczos* (`arXiv:2507.10144v2`,
`arXiv_new.tex:558-602, 635`).

## Main declarations

- `volume_not_isChainWellPosed_eq_zero`, `ae_isChainWellPosed_volume`,
  `ae_isChainWellPosed_pi_stdGaussianMatrix`.
- `volume_not_isAllCycleChainWellPosed_eq_zero`, `ae_isAllCycleChainWellPosed_volume`,
  `ae_isAllCycleChainWellPosed_pi_stdGaussianMatrix`,
  `ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix`.
- `exists_isUnit_blockVandermonde_not_isChainWellPosed`.

## Source correspondence

- `arXiv_new.tex`, Section 2.4:
  - Non-sufficiency remark (`[Dennis1976, p. 841]`, lines 558–562):
    `exists_isUnit_blockVandermonde_not_isChainWellPosed`.
  - Proposition 3 (`\label{prop:wellpose}`, lines 563–602):
    `volume_not_isChainWellPosed_eq_zero`, `ae_isChainWellPosed_volume`,
    `ae_isChainWellPosed_pi_stdGaussianMatrix`.
  - All-cycle generic and Gaussian almost-sure well-posedness (line 635):
    `volume_not_isAllCycleChainWellPosed_eq_zero`, `ae_isAllCycleChainWellPosed_volume`,
    `ae_isAllCycleChainWellPosed_pi_stdGaussianMatrix`,
    `ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix`.
-/

public section

namespace Papers.arxiv_2507_10144

open MeasureTheory TauCeti.Probability
open scoped Matrix

/-! ### 1. Lebesgue-Preserving Coordinate Equivalence -/

section CoordinateEquiv

private def matrixTupleIdxEquiv (d b : ℕ) : Fin d × (Fin b × Fin b) ≃ Fin (d * (b * b)) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv
private def coordToMatrixTuple {d b : ℕ} (x : Fin (d * (b * b)) → ℝ) :
    Fin d → Matrix (Fin b) (Fin b) ℝ :=
  fun i ↦ Matrix.of fun r s ↦ x (matrixTupleIdxEquiv d b (i, (r, s)))
private def matrixTupleToCoord {d b : ℕ} (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) :
    Fin (d * (b * b)) → ℝ :=
  fun t ↦ let p := (matrixTupleIdxEquiv d b).symm t; Ω p.1 p.2.1 p.2.2
private lemma coordToMatrixTuple_matrixTupleToCoord {d b : ℕ}
    (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) : coordToMatrixTuple (matrixTupleToCoord Ω) = Ω := by
  funext i; ext r s; simp [coordToMatrixTuple, matrixTupleToCoord]
private lemma matrixTupleToCoord_coordToMatrixTuple {d b : ℕ} (x : Fin (d * (b * b)) → ℝ) :
    matrixTupleToCoord (coordToMatrixTuple (d := d) (b := b) x) = x := by
  funext t; simp [coordToMatrixTuple, matrixTupleToCoord]
private lemma measurable_matrixTupleToCoord (d b : ℕ) :
    Measurable (matrixTupleToCoord (d := d) (b := b)) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  change Measurable fun Ω : Fin d → Matrix (Fin b) (Fin b) ℝ ↦
    Ω ((matrixTupleIdxEquiv d b).symm t).1 ((matrixTupleIdxEquiv d b).symm t).2.1
      ((matrixTupleIdxEquiv d b).symm t).2.2
  exact (Matrix.measurable_apply
    (i := ((matrixTupleIdxEquiv d b).symm t).2.1)
    (j := ((matrixTupleIdxEquiv d b).symm t).2.2)).comp
    (measurable_pi_apply ((matrixTupleIdxEquiv d b).symm t).1)

private lemma measurePreserving_coordToMatrixTuple_volume (d b : ℕ) :
    MeasurePreserving (coordToMatrixTuple (d := d) (b := b))
      (volume : Measure (Fin (d * (b * b)) → ℝ))
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ)) := by
  let φ : (Σ _ : Fin d, (Σ _ : Fin b, Fin b)) ≃ Fin (d * (b * b)) :=
    (Equiv.sigmaEquivProd (Fin d) (Σ _ : Fin b, Fin b)).trans
      (((Equiv.refl (Fin d)).prodCongr (Equiv.sigmaEquivProd (Fin b) (Fin b))).trans
        (matrixTupleIdxEquiv d b))
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (d * (b * b)) ↦ ℝ) φ).symm
      (volume : Measure (Fin (d * (b * b)) → ℝ))
      (Measure.pi fun _ : (Σ _ : Fin d, (Σ _ : Fin b, Fin b)) ↦ (volume : Measure ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : Fin (d * (b * b)) ↦ (volume : Measure ℝ)) φ).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (d * (b * b)) ↦ ℝ) φ)
  have h2 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin d) (_ : (Σ _ : Fin b, Fin b)) ↦ (volume : Measure ℝ))
  have hblock : MeasurePreserving
      ((MeasurableEquiv.piCurry (fun (_ : Fin b) (_ : Fin b) ↦ ℝ)).trans
        (Matrix.ofMeasurableEquiv (Fin b) (Fin b) ℝ))
      (Measure.pi fun _ : (Σ _ : Fin b, Fin b) ↦ (volume : Measure ℝ))
      (volume : Measure (Matrix (Fin b) (Fin b) ℝ)) := by
    have hb1 := TauCeti.measurePreserving_piCurry
      (fun (_ : Fin b) (_ : Fin b) ↦ (volume : Measure ℝ))
    have hb2 := Matrix.volume_preserving_ofMeasurableEquiv (Fin b) (Fin b) ℝ
    rw [MeasureTheory.volume_pi] at hb2; exact hb2.comp hb1
  have h3 : MeasurePreserving
      (fun f (i : Fin d) ↦ (Matrix.ofMeasurableEquiv (Fin b) (Fin b) ℝ)
        ((MeasurableEquiv.piCurry (fun (_ : Fin b) (_ : Fin b) ↦ ℝ)) (f i)))
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : (Σ _ : Fin b, Fin b) ↦ (volume : Measure ℝ))
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hblock
  have hmeas : Measurable (coordToMatrixTuple (d := d) (b := b)) :=
    measurable_pi_iff.mpr fun i ↦ Measurable.of_eval_matrix _ fun r s ↦
      measurable_pi_apply (matrixTupleIdxEquiv d b (i, (r, s)))
  refine (h3.comp (h2.comp h1)).congr hmeas (ae_of_all _ fun x ↦ ?_)
  funext i; ext r s
  simp only [Function.comp_apply, Matrix.ofMeasurableEquiv_apply, Matrix.of_apply,
    MeasurableEquiv.piCurry_apply, Sigma.curry, coordToMatrixTuple]
  exact Equiv.piCongrLeft_symm_apply (fun _ : Fin (d * (b * b)) ↦ ℝ) φ x ⟨i, ⟨r, s⟩⟩

end CoordinateEquiv

/-! ### 2. Polynomial Denominator-Clearing and Generic Well-Posedness -/

section GenericChainWellPosedness

private noncomputable def Ω_mv (d b : ℕ) (i : Fin d) :
    Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
  Matrix.of fun r s ↦ MvPolynomial.X (matrixTupleIdxEquiv d b (i, (r, s)))
private noncomputable def d_mv (d b : ℕ) (i : Fin d) : MvPolynomial (Fin (d * (b * b))) ℝ :=
  (Ω_mv d b i).det
private noncomputable def M_mv {d b : ℕ} (lam : Fin d → Fin b → ℝ) (i : Fin d) :
    Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
  (Ω_mv d b i).adjugate * (Matrix.diagonal (fun r ↦ MvPolynomial.C (lam i r)) * Ω_mv d b i)

private noncomputable def polyInnerStep {d b : ℕ}
    (di : MvPolynomial (Fin (d * (b * b))) ℝ)
    (Mi : Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ))
    (kMax : ℕ)
    (NLt : (s : ℕ) → s < kMax →
      MvPolynomial (Fin (d * (b * b))) ℝ ×
        Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ)) :
    (k : ℕ) → k ≤ kMax →
      MvPolynomial (Fin (d * (b * b))) ℝ ×
        Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ)
  | 0, _ => (1, 1)
  | k + 1, hk =>
    let sq := polyInnerStep di Mi kMax NLt k (Nat.le_of_succ_le hk)
    let pN := NLt k hk
    (di * pN.1 * sq.1, pN.1 • (Mi * sq.2) - di • (sq.2 * pN.2))

private noncomputable def polyChainStep {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d) :
    MvPolynomial (Fin (d * (b * b))) ℝ ×
      Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
  let sq := polyInnerStep (d_mv d b t.rev) (M_mv lam t.rev) t.1
    (fun s hs ↦ polyChainStep lam ⟨s, lt_trans hs t.2⟩) t.1 le_rfl
  let O := Ω_mv d b t.rev * sq.2
  (O.det, O.adjugate * (Matrix.diagonal (fun r ↦ MvPolynomial.C (lam t.rev r)) * O))
termination_by t.1

private noncomputable def polyInnerFactor {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d) :
    MvPolynomial (Fin (d * (b * b))) ℝ ×
      Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
  polyInnerStep (d_mv d b t.rev) (M_mv lam t.rev) t.1
    (fun s hs ↦ polyChainStep lam ⟨s, lt_trans hs t.2⟩) t.1 le_rfl
private noncomputable def polyInnerAt {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d)
    (k : ℕ) (hk : k ≤ t.1) :
    MvPolynomial (Fin (d * (b * b))) ℝ ×
      Matrix (Fin b) (Fin b) (MvPolynomial (Fin (d * (b * b))) ℝ) :=
  polyInnerStep (d_mv d b t.rev) (M_mv lam t.rev) t.1
    (fun s hs ↦ polyChainStep lam ⟨s, lt_trans hs t.2⟩) k hk
private lemma polyInnerAt_zero {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d) :
    polyInnerAt lam t 0 (Nat.zero_le _) = (1, 1) := rfl
private lemma polyInnerAt_succ {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d)
    {k : ℕ} (hk : k + 1 ≤ t.1) :
    polyInnerAt lam t (k + 1) hk =
      let sq := polyInnerAt lam t k (Nat.le_of_succ_le hk)
      let pN := polyChainStep lam ⟨k, lt_trans hk t.2⟩
      (d_mv d b t.rev * pN.1 * sq.1,
        pN.1 • (M_mv lam t.rev * sq.2) - d_mv d b t.rev • (sq.2 * pN.2)) := rfl
private lemma polyInnerFactor_eq_polyInnerAt {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d) :
    polyInnerFactor lam t = polyInnerAt lam t t.1 le_rfl := rfl
private lemma polyChainStep_eq {d b : ℕ} (lam : Fin d → Fin b → ℝ) (t : Fin d) :
    polyChainStep lam t =
      let O := Ω_mv d b t.rev * (polyInnerFactor lam t).2
      (O.det, O.adjugate * (Matrix.diagonal (fun r ↦ MvPolynomial.C (lam t.rev r)) * O)) := by
  rw [polyChainStep]; rfl
private noncomputable def P_chain {d b : ℕ} (lam : Fin d → Fin b → ℝ) :
    MvPolynomial (Fin (d * (b * b))) ℝ :=
  (∏ i : Fin d, d_mv d b i) * (∏ t : Fin d, (polyChainStep lam t).1)

private lemma mapMatrix_eval_smul {n b : ℕ} (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (M : Matrix (Fin b) (Fin b) (MvPolynomial (Fin n) ℝ)) :
    (MvPolynomial.eval x).mapMatrix (p • M) =
      (MvPolynomial.eval x p) • (MvPolynomial.eval x).mapMatrix M := by
  ext r s; simp [RingHom.mapMatrix_apply]
private lemma mapMatrix_eval_diagonal {n b : ℕ} (x : Fin n → ℝ)
    (v : Fin b → MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.eval x).mapMatrix (Matrix.diagonal v) =
      Matrix.diagonal (fun r ↦ MvPolynomial.eval x (v r)) := by
  ext r s; by_cases hrs : r = s <;> simp [RingHom.mapMatrix_apply, hrs]
private lemma mapMatrix_eval_Ω_mv {d b : ℕ} (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (i : Fin d) :
    (MvPolynomial.eval (matrixTupleToCoord Ω)).mapMatrix (Ω_mv d b i) = Ω i := by
  ext r s; simp [Ω_mv, RingHom.mapMatrix_apply, matrixTupleToCoord]
private lemma eval_d_mv {d b : ℕ} (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ) (i : Fin d) :
    MvPolynomial.eval (matrixTupleToCoord Ω) (d_mv d b i) = (Ω i).det := by
  rw [d_mv, RingHom.map_det, mapMatrix_eval_Ω_mv]

private lemma matrix_inv_eq_det_inv_smul_adjugate {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}
    (hdet : M.det ≠ 0) : M⁻¹ = M.det⁻¹ • M.adjugate :=
  Matrix.inv_eq_left_inv <| by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma matrix_smul_inv_of_det_ne_zero {b : ℕ} {c : ℝ} {M : Matrix (Fin b) (Fin b) ℝ}
    (hc : c ≠ 0) (hdet : M.det ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]

private lemma mapMatrix_eval_M_mv {d b : ℕ} (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) {i : Fin d} (hdet : (Ω i).det ≠ 0) :
    (MvPolynomial.eval (matrixTupleToCoord Ω)).mapMatrix (M_mv lam i) =
      (Ω i).det • ((Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) := by
  have hmap : (MvPolynomial.eval (matrixTupleToCoord Ω)).mapMatrix (M_mv lam i) =
      (Ω i).adjugate * (Matrix.diagonal (lam i) * Ω i) := by
    rw [M_mv, map_mul, map_mul, RingHom.map_adjugate, mapMatrix_eval_Ω_mv,
      mapMatrix_eval_diagonal]
    simp [MvPolynomial.eval_C]
  rw [hmap, matrix_inv_eq_det_inv_smul_adjugate hdet, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, mul_inv_cancel₀ hdet, one_smul, Matrix.mul_assoc]

private lemma eval_polyChain_of_ne_zero {d b : ℕ} (Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lam : Fin d → Fin b → ℝ) (hΩ_det : ∀ i : Fin d, (Ω i).det ≠ 0) (n : ℕ) :
    ∀ (t : Fin d), t.1 = n →
    (∀ m : Fin d, m.1 ≤ t.1 →
      MvPolynomial.eval (matrixTupleToCoord Ω) (polyChainStep lam m).1 ≠ 0) →
    let B : Fin d → Matrix (Fin b) (Fin b) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
    let x := matrixTupleToCoord Ω
    MvPolynomial.eval x (polyInnerFactor lam t).1 ≠ 0 ∧
      chainInner B Ω lam t.rev t.1 =
        (MvPolynomial.eval x (polyInnerFactor lam t).1)⁻¹ •
          (MvPolynomial.eval x).mapMatrix (polyInnerFactor lam t).2 ∧
      IsUnit (chainSolventFactor B Ω lam t.rev) ∧
      IsUnit (chainOmegaHat B Ω lam t.rev) ∧
      chainBHat B Ω lam t.rev =
        (MvPolynomial.eval x (polyChainStep lam t).1)⁻¹ •
          (MvPolynomial.eval x).mapMatrix (polyChainStep lam t).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hn_nz B x
    have hinner : ∀ k (hk : k ≤ t.1),
        MvPolynomial.eval x (polyInnerAt lam t k hk).1 ≠ 0 ∧
        chainInner B Ω lam t.rev k =
          (MvPolynomial.eval x (polyInnerAt lam t k hk).1)⁻¹ •
            (MvPolynomial.eval x).mapMatrix (polyInnerAt lam t k hk).2 := by
      intro k hk
      induction k with
      | zero =>
        rw [polyInnerAt_zero]
        simp [chainInner_zero]
      | succ k ihk =>
        have hk_le : k ≤ t.1 := Nat.le_of_succ_le hk
        have hkt : k < t.1 := hk
        obtain ⟨hs_k, hS_k⟩ := ihk hk_le
        let mk : Fin d := ⟨k, lt_trans hkt t.2⟩
        have hmk_le : ∀ m : Fin d, m.1 ≤ mk.1 →
            MvPolynomial.eval x (polyChainStep lam m).1 ≠ 0 :=
          fun m hm ↦ hn_nz m (le_trans hm (le_of_lt hkt))
        obtain ⟨_, _, _, _, hBHat_k⟩ := ih k (ht ▸ hkt) mk rfl hmk_le
        have hpk : MvPolynomial.eval x (polyChainStep lam mk).1 ≠ 0 := hmk_le mk le_rfl
        have hdi : MvPolynomial.eval x (d_mv d b t.rev) ≠ 0 := by rw [eval_d_mv]; exact hΩ_det t.rev
        have hrev_mk : (⟨d - 1 - k, by omega⟩ : Fin d) = mk.rev := by ext; simp [mk]; omega
        have hkt_rev : k < t.rev.rev.1 := by simpa [Fin.rev_rev] using hkt
        rw [polyInnerAt_succ, chainInner_succ B Ω lam t.rev hkt_rev, hrev_mk, hS_k, hBHat_k]
        refine ⟨?_, ?_⟩
        · simp only [map_mul]; exact mul_ne_zero (mul_ne_zero hdi hpk) hs_k
        · have hM : (MvPolynomial.eval x).mapMatrix (M_mv lam t.rev) =
              MvPolynomial.eval x (d_mv d b t.rev) • B t.rev := by
            rw [eval_d_mv]; exact mapMatrix_eval_M_mv Ω lam (hΩ_det t.rev)
          simp only [map_sub, mapMatrix_eval_smul, map_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, hM]
          set di := MvPolynomial.eval x (d_mv d b t.rev)
          set pk := MvPolynomial.eval x (polyChainStep lam mk).1
          set sk := MvPolynomial.eval x (polyInnerAt lam t k hk_le).1
          rw [smul_sub, smul_smul, smul_smul]
          refine congrArg₂ (· - ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_) <;>
            field_simp [hdi, hpk, hs_k]
    obtain ⟨hs_t, hS_t⟩ := hinner t.1 le_rfl
    rw [← polyInnerFactor_eq_polyInnerAt] at hs_t hS_t
    have hpt : MvPolynomial.eval x (polyChainStep lam t).1 ≠ 0 := hn_nz t le_rfl
    let O_mv := Ω_mv d b t.rev * (polyInnerFactor lam t).2
    let O_eval : Matrix (Fin b) (Fin b) ℝ := Ω t.rev * (MvPolynomial.eval x).mapMatrix
      (polyInnerFactor lam t).2
    have hO_map : (MvPolynomial.eval x).mapMatrix O_mv = O_eval := by
      rw [show O_mv = Ω_mv d b t.rev * (polyInnerFactor lam t).2 from rfl, RingHom.map_mul,
        mapMatrix_eval_Ω_mv]
    have hO_det : O_eval.det ≠ 0 := by
      have hp_eq : MvPolynomial.eval x (polyChainStep lam t).1 = O_eval.det := by
        rw [polyChainStep_eq]; dsimp only; rw [RingHom.map_det, hO_map]
      rwa [← hp_eq]
    have hQ_det : ((MvPolynomial.eval x).mapMatrix (polyInnerFactor lam t).2).det ≠ 0 :=
      fun h0 ↦ hO_det (by rw [show O_eval = Ω t.rev * (MvPolynomial.eval x).mapMatrix
        (polyInnerFactor lam t).2 from rfl, Matrix.det_mul, h0, mul_zero])
    have hS_fac : chainSolventFactor B Ω lam t.rev =
        (MvPolynomial.eval x (polyInnerFactor lam t).1)⁻¹ •
          (MvPolynomial.eval x).mapMatrix (polyInnerFactor lam t).2 := by
      rw [chainSolventFactor_def, Fin.rev_rev]; exact hS_t
    have hS_unit : IsUnit (chainSolventFactor B Ω lam t.rev) := by
      rw [Matrix.isUnit_iff_isUnit_det, hS_fac, Matrix.det_smul, isUnit_iff_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs_t)) hQ_det
    have hOm_eq : chainOmegaHat B Ω lam t.rev =
        (MvPolynomial.eval x (polyInnerFactor lam t).1)⁻¹ • O_eval := by
      rw [chainOmegaHat_def, hS_fac, Matrix.mul_smul]
    have hOm_unit : IsUnit (chainOmegaHat B Ω lam t.rev) := by
      rw [Matrix.isUnit_iff_isUnit_det, hOm_eq, Matrix.det_smul, isUnit_iff_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs_t)) hO_det
    have hBHat_eq : chainBHat B Ω lam t.rev =
        (MvPolynomial.eval x (polyChainStep lam t).1)⁻¹ •
          (MvPolynomial.eval x).mapMatrix (polyChainStep lam t).2 := by
      rw [chainBHat_def, hOm_eq, matrix_smul_inv_of_det_ne_zero (inv_ne_zero hs_t) hO_det,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_inv, inv_mul_cancel₀ hs_t, one_smul, matrix_inv_eq_det_inv_smul_adjugate hO_det,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, polyChainStep_eq]
      dsimp only
      rw [RingHom.map_det, hO_map, map_mul, map_mul, RingHom.map_adjugate, hO_map,
        mapMatrix_eval_diagonal]
      simp [MvPolynomial.eval_C]
    exact ⟨hs_t, hS_t, hS_unit, hOm_unit, hBHat_eq⟩

private lemma eval_polyChain_at_one {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s)
    (n : ℕ) : ∀ (t : Fin d), t.1 = n →
    let Ω₁ : Fin d → Matrix (Fin b) (Fin b) ℝ := fun _ ↦ 1
    let x₀ := matrixTupleToCoord Ω₁
    MvPolynomial.eval x₀ (polyChainStep lam t).1 ≠ 0 ∧
      (MvPolynomial.eval x₀).mapMatrix (polyChainStep lam t).2 =
        MvPolynomial.eval x₀ (polyChainStep lam t).1 • Matrix.diagonal (lam t.rev) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht Ω₁ x₀
    have hinner : ∀ k (hk : k ≤ t.1),
        MvPolynomial.eval x₀ (polyInnerAt lam t k hk).1 ≠ 0 ∧
        (MvPolynomial.eval x₀).mapMatrix (polyInnerAt lam t k hk).2 =
          Matrix.diagonal (fun r ↦ MvPolynomial.eval x₀ (polyInnerAt lam t k hk).1 *
            ∏ m : Fin k, (lam t.rev r - lam ⟨d - 1 - m.1, by omega⟩ r)) := by
      intro k hk
      induction k with
      | zero => rw [polyInnerAt_zero]; simp
      | succ k ihk =>
        have hk_le : k ≤ t.1 := Nat.le_of_succ_le hk
        have hkt : k < t.1 := hk
        obtain ⟨hs_k, hQ_k⟩ := ihk hk_le
        obtain ⟨hpk, hNk⟩ := ih k (ht ▸ hkt) ⟨k, lt_trans hkt t.2⟩ rfl
        have hdi : MvPolynomial.eval x₀ (d_mv d b t.rev) = 1 := by rw [eval_d_mv]; simp [Ω₁]
        have hMi : (MvPolynomial.eval x₀).mapMatrix (M_mv lam t.rev) =
            Matrix.diagonal (lam t.rev) := by
          have := mapMatrix_eval_M_mv Ω₁ lam (i := t.rev) (by simp [Ω₁])
          simpa [Ω₁, x₀] using this
        have hmk_rev : (⟨k, lt_trans hkt t.2⟩ : Fin d).rev = ⟨d - 1 - k, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        rw [polyInnerAt_succ]
        refine ⟨?_, ?_⟩
        · simp only [map_mul, hdi, one_mul]; exact mul_ne_zero hpk hs_k
        · dsimp only
          rw [map_sub, mapMatrix_eval_smul, mapMatrix_eval_smul, RingHom.map_mul,
            RingHom.map_mul, hdi, one_smul, hMi, hQ_k, hNk, hmk_rev]
          ext r s
          by_cases hrs : r = s
          · subst hrs
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal,
              Matrix.diagonal_mul, Matrix.diagonal_apply_eq, smul_eq_mul, Fin.prod_univ_castSucc,
              Fin.val_castSucc, map_mul, hdi, one_mul]
            dsimp only [x₀, Ω₁]
            rw [show (⟨d - 1 - (Fin.last k).1, _⟩ : Fin d) = ⟨d - 1 - k, by omega⟩ from rfl]
            ring
          · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hrs]
    obtain ⟨hs_t, hQ_t⟩ := hinner t.1 le_rfl
    rw [← polyInnerFactor_eq_polyInnerAt] at hs_t hQ_t
    let O_mv := Ω_mv d b t.rev * (polyInnerFactor lam t).2
    let u : Fin b → ℝ := fun r ↦ MvPolynomial.eval x₀ (polyInnerFactor lam t).1 *
      ∏ m : Fin t.1, (lam t.rev r - lam ⟨d - 1 - m.1, by omega⟩ r)
    have hO_eval : (MvPolynomial.eval x₀).mapMatrix O_mv = Matrix.diagonal u := by
      rw [show O_mv = Ω_mv d b t.rev * (polyInnerFactor lam t).2 from rfl, RingHom.map_mul,
        mapMatrix_eval_Ω_mv, show Ω₁ t.rev = 1 from rfl, Matrix.one_mul, hQ_t]
    have hu_nz : ∀ r : Fin b, u r ≠ 0 := fun r ↦ by
      refine mul_ne_zero hs_t (Finset.prod_ne_zero_iff.mpr fun m _ ↦ sub_ne_zero.mpr ?_)
      refine hlam t.rev ⟨d - 1 - m.1, by omega⟩ ?_ r r
      intro hEq; have hval := congrArg Fin.val hEq; simp [Fin.val_rev] at hval; omega
    have hp_eq : MvPolynomial.eval x₀ (polyChainStep lam t).1 = (Matrix.diagonal u).det := by
      rw [polyChainStep_eq]; dsimp only; rw [RingHom.map_det, hO_eval]
    have hp_nz : MvPolynomial.eval x₀ (polyChainStep lam t).1 ≠ 0 := by
      rw [hp_eq, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hu_nz r
    refine ⟨hp_nz, ?_⟩
    conv_lhs => rw [polyChainStep_eq]
    dsimp only
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_adjugate, hO_eval, mapMatrix_eval_diagonal]
    simp only [MvPolynomial.eval_C]
    have hcomm : Matrix.diagonal (lam t.rev) * Matrix.diagonal u =
        Matrix.diagonal u * Matrix.diagonal (lam t.rev) := by
      ext r s; by_cases hrs : r = s <;> simp [hrs, mul_comm]
    rw [hcomm, ← Matrix.mul_assoc, Matrix.adjugate_mul, ← hp_eq, Matrix.smul_mul, Matrix.one_mul]

/-- **Generic well-posedness of the chain of solvents in Lebesgue measure**: when the diagonal
spectra `lam : Fin d → Fin b → ℝ` are pairwise disjoint across distinct blocks, the set of matrix
tuples `Ω` failing `IsChainWellPosed` has Lebesgue measure zero. -/
theorem volume_not_isChainWellPosed_eq_zero {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    volume
      {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
        ¬ IsChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam} = 0 := by
  have hP_ne : P_chain lam ≠ 0 := fun h0 ↦ by
    let Ω₁ : Fin d → Matrix (Fin b) (Fin b) ℝ := fun _ ↦ 1
    have hval0 : MvPolynomial.eval (matrixTupleToCoord Ω₁) (P_chain lam) = 0 := by
      rw [h0, map_zero]
    rw [P_chain, map_mul, map_prod, map_prod] at hval0
    have hprod1 : (∏ i : Fin d, MvPolynomial.eval (matrixTupleToCoord Ω₁) (d_mv d b i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [eval_d_mv]; simp [Ω₁]
    rw [hprod1, one_mul, Finset.prod_eq_zero_iff] at hval0
    obtain ⟨t, _, ht0⟩ := hval0
    exact (eval_polyChain_at_one hlam t.1 t rfl).1 ht0
  let Z : Set (Fin (d * (b * b)) → ℝ) := {x | MvPolynomial.eval x (P_chain lam) = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq (MvPolynomial.continuous_eval (p := P_chain lam)) continuous_const).measurableSet
  have hZ_vol : volume Z = 0 := TauCeti.CubicLatticeCount.volume_mvPolynomial_zeroSet_eq_zero hP_ne
  let T : Set (Fin d → Matrix (Fin b) (Fin b) ℝ) := matrixTupleToCoord ⁻¹' Z
  have hT_meas : MeasurableSet T := hZ_meas.preimage (measurable_matrixTupleToCoord d b)
  have hT_vol : volume T = 0 := by
    have hpre : coordToMatrixTuple ⁻¹' T = Z := by
      ext x; simp [T, matrixTupleToCoord_coordToMatrixTuple]
    rw [← (measurePreserving_coordToMatrixTuple_volume d b).measure_preimage
      hT_meas.nullMeasurableSet, hpre, hZ_vol]
  refine measure_mono_null (fun Ω hΩ ↦ ?_) hT_vol
  change MvPolynomial.eval (matrixTupleToCoord Ω) (P_chain lam) = 0
  by_contra hne
  apply hΩ
  rw [P_chain, map_mul, map_prod, map_prod] at hne
  obtain ⟨hdet_prod, hp_prod⟩ := mul_ne_zero_iff.mp hne
  have hΩ_det : ∀ i : Fin d, (Ω i).det ≠ 0 := fun i ↦ by
    have hi := (Finset.prod_ne_zero_iff.mp hdet_prod) i (Finset.mem_univ i)
    rwa [eval_d_mv] at hi
  have hΩ_unit : ∀ i : Fin d, IsUnit (Ω i) := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hΩ_det i))
  have hp_nz : ∀ m : Fin d, MvPolynomial.eval (matrixTupleToCoord Ω) (polyChainStep lam m).1 ≠ 0 :=
    fun m ↦ (Finset.prod_ne_zero_iff.mp hp_prod) m (Finset.mem_univ m)
  refine (isChainWellPosed_iff _ _ _).mpr ⟨hΩ_unit, fun i ↦ ?_⟩
  have hres := (eval_polyChain_of_ne_zero Ω lam hΩ_det i.rev.1 i.rev rfl fun m _ ↦ hp_nz m).2.2.1
  simpa [Fin.rev_rev] using hres

/-- Lebesgue-almost everywhere well-posedness of the chain of solvents under pairwise disjoint
block spectra. -/
theorem ae_isChainWellPosed_volume {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ ∂volume,
      IsChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam :=
  ae_iff.mpr (volume_not_isChainWellPosed_eq_zero hlam)

/-- Standard-Gaussian almost-sure well-posedness of the chain of solvents under pairwise disjoint
block spectra. -/
theorem ae_isChainWellPosed_pi_stdGaussianMatrix {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ
      ∂(Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b),
      IsChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam :=
  ae_of_volume_ae_pi_stdGaussianMatrix (ae_isChainWellPosed_volume hlam)

end GenericChainWellPosedness

/-! ### 3. All-Cycle Generic and Gaussian Almost-Sure Well-Posedness -/

section AllCycleWellPosedness

private lemma volume_not_cycle_isChainWellPosed_eq_zero {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) (k : Fin d) :
    volume
      {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
        ¬ IsChainWellPosed
          ((fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) ∘ cycleToFront k)
          (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k)} = 0 := by
  have hlam_k : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b,
      (lam ∘ cycleToFront k) i r ≠ (lam ∘ cycleToFront k) j s :=
    fun i j hij r s ↦ hlam _ _ ((cycleToFront k).injective.ne hij) r s
  let S : Set (Fin d → Matrix (Fin b) (Fin b) ℝ) :=
    {Ω | ¬ IsChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal ((lam ∘ cycleToFront k) i) * Ω i)
      Ω (lam ∘ cycleToFront k)}
  have hS_vol : volume S = 0 := volume_not_isChainWellPosed_eq_zero hlam_k
  let e : (Fin d → Matrix (Fin b) (Fin b) ℝ) ≃ᵐ (Fin d → Matrix (Fin b) (Fin b) ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ Matrix (Fin b) (Fin b) ℝ) (cycleToFront k)
  have hmp : MeasurePreserving e.symm
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ))
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact (measurePreserving_piCongrLeft
      (fun _ : Fin d ↦ (volume : Measure (Matrix (Fin b) (Fin b) ℝ)))
      (cycleToFront k)).symm e
  have hpre : e.symm ⁻¹' S =
      {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
        ¬ IsChainWellPosed
          ((fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) ∘ cycleToFront k)
          (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k)} := by
    ext Ω; rfl
  rw [← hpre, hmp.measure_preimage (NullMeasurableSet.of_null hS_vol), hS_vol]

/-- **All-cycle generic well-posedness in Lebesgue measure**: under pairwise disjoint block
spectra, the set of matrix tuples `Ω` failing `IsAllCycleChainWellPosed` has Lebesgue measure
zero. -/
theorem volume_not_isAllCycleChainWellPosed_eq_zero {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    volume
      {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
        ¬ IsAllCycleChainWellPosed
          (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam} = 0 := by
  have hunion :
      {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
        ¬ IsAllCycleChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam} =
      ⋃ k : Fin d,
        {Ω : Fin d → Matrix (Fin b) (Fin b) ℝ |
          ¬ IsChainWellPosed
            ((fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) ∘ cycleToFront k)
            (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k)} := by
    ext Ω; simp [isAllCycleChainWellPosed_iff]
  rw [hunion]
  exact measure_iUnion_null (volume_not_cycle_isChainWellPosed_eq_zero hlam)

/-- Lebesgue-almost everywhere simultaneous well-posedness across all cyclic front-swap
permutations under pairwise disjoint block spectra. -/
theorem ae_isAllCycleChainWellPosed_volume {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ ∂volume,
      IsAllCycleChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam :=
  ae_iff.mpr (volume_not_isAllCycleChainWellPosed_eq_zero hlam)

/-- Standard-Gaussian almost-sure simultaneous well-posedness across all cyclic front-swap
permutations under pairwise disjoint block spectra. -/
theorem ae_isAllCycleChainWellPosed_pi_stdGaussianMatrix {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ
      ∂(Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b),
      IsAllCycleChainWellPosed (fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i) Ω lam :=
  ae_of_volume_ae_pi_stdGaussianMatrix (ae_isAllCycleChainWellPosed_volume hlam)

/-- Standard-Gaussian almost-sure simultaneous well-posedness across all cyclic front-swap
permutations together with nonsingularity of `blockVandermonde` under pairwise disjoint block
spectra. -/
theorem ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix
    {d b : ℕ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ
      ∂(Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b),
      let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
      IsAllCycleChainWellPosed B Ω lam ∧ IsUnit (blockVandermonde B) :=
  (ae_isAllCycleChainWellPosed_pi_stdGaussianMatrix hlam).mono fun _ hall ↦
    ⟨hall, isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) hall⟩

end AllCycleWellPosedness

/-! ### 4. Concrete `d = 3, b = 2` Non-Sufficiency Witness -/

section NonSufficiencyWitness

private def nonsuffLam : Fin 3 → Fin 2 → ℝ := ![![1, 2], ![3, 4], ![5, 6]]

private def nonsuffOmega : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, 1, Matrix.of ![![3, 4], ![-1, -1]]]

private def nonsuffVInvScaled : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    (![![(36 : ℝ), 12, -60, -72, 36, 60], ![-72, -24, 240, 324, -168, -288],
       ![-30, -16, 78, 96, -48, -80], ![54, 30, -180, -246, 126, 216],
       ![6, 4, -18, -24, 12, 20], ![-9, -6, 30, 42, -21, -36]] : Fin 6 → Fin 6 → ℝ)
      (finProdFinEquiv p) (finProdFinEquiv q)

/-- Concrete `d = 3, b = 2` witness showing that nonsingularity of `blockVandermonde B` does not
imply well-posedness of the chain of solvents: all `Ω i` are invertible and spectra are pairwise
disjoint, `blockVandermonde B` is invertible, yet `chainSolventFactor B Ω lam 1 = B 1 - B 2` is
singular and hence `¬ IsChainWellPosed B Ω lam`. -/
theorem exists_isUnit_blockVandermonde_not_isChainWellPosed :
    ∃ (lam : Fin 3 → Fin 2 → ℝ) (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
      (∀ i : Fin 3, IsUnit (Ω i)) ∧
        (∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s) ∧
        IsUnit (blockVandermonde B) ∧ ¬ IsUnit (chainSolventFactor B Ω lam 1) ∧
        ¬ IsChainWellPosed B Ω lam := by
  let Ω := nonsuffOmega
  let lam := nonsuffLam
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
  have hΩ_inv2 : (Ω 2)⁻¹ = Matrix.of ![![-1, -4], ![1, 3]] :=
    Matrix.inv_eq_right_inv (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, nonsuffOmega, Matrix.mul_apply] <;> norm_num)
  have hΩ_unit : ∀ i : Fin 3, IsUnit (Ω i) := fun i ↦ by
    fin_cases i
    · exact isUnit_one
    · exact isUnit_one
    · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
        (by simp [Ω, nonsuffOmega, Matrix.det_fin_two]; norm_num))
  have hlam_disj : ∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s := fun i j hij r s ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      fin_cases r <;> fin_cases s <;> simp [lam, nonsuffLam]
  have hB0 : B 0 = Matrix.of ![![1, 0], ![0, 2]] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [B, Ω, nonsuffOmega, lam, nonsuffLam]
  have hB1 : B 1 = Matrix.of ![![3, 0], ![0, 4]] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [B, Ω, nonsuffOmega, lam, nonsuffLam]
  have hB2 : B 2 = Matrix.of ![![9, 4], ![-3, 2]] := by
    dsimp only [B]; rw [hΩ_inv2]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Ω, nonsuffOmega, lam, nonsuffLam, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;>
      norm_num
  have hB_explicit : B = ![Matrix.of ![![1, 0], ![0, 2]],
      Matrix.of ![![3, 0], ![0, 4]], Matrix.of ![![9, 4], ![-3, 2]]] := by
    funext i; fin_cases i; exacts [hB0, hB1, hB2]
  let W : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := (1 / 12 : ℝ) • nonsuffVInvScaled
  have hBW : blockVandermonde B * W = 1 := by
    rw [hB_explicit]; ext ⟨i, r⟩ ⟨j, s⟩
    fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
      simp [W, nonsuffVInvScaled, blockVandermonde_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, pow_two, finProdFinEquiv] <;> norm_num
  have hV_unit : IsUnit (blockVandermonde B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <|
      IsUnit.of_mul_eq_one W.det (by rw [← Matrix.det_mul, hBW, Matrix.det_one])
  have hS2 : chainSolventFactor B Ω lam 2 = 1 := chainSolventFactor_last (by omega) B Ω lam
  have hBH2 : chainBHat B Ω lam 2 = B 2 := by
    simpa [hS2] using
      chainSolventFactor_mul_chainBHat (rfl : B 2 = _) (hΩ_unit 2) (by rw [hS2]; exact isUnit_one)
  have hS1_eq : chainSolventFactor B Ω lam 1 = Matrix.of ![![-6, -4], ![3, 2]] := by
    rw [chainSolventFactor_def]
    change chainInner B Ω lam 1 1 = _
    rw [chainInner_succ B Ω lam 1 (by decide), chainInner_zero, Matrix.mul_one, Matrix.one_mul,
      show (⟨3 - 1 - 0, by omega⟩ : Fin 3) = 2 from rfl, hBH2, hB1, hB2]
    ext r s; fin_cases r <;> fin_cases s <;> simp <;> norm_num
  have hS1_not_unit : ¬ IsUnit (chainSolventFactor B Ω lam 1) := fun hu ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [hS1_eq, isUnit_iff_ne_zero, Matrix.det_fin_two] at hdet
    apply hdet; norm_num
  exact ⟨lam, Ω, hΩ_unit, hlam_disj, hV_unit, hS1_not_unit,
    fun hwp ↦ hS1_not_unit (((isChainWellPosed_iff _ _ _).mp hwp).2 1)⟩

end NonSufficiencyWitness

end Papers.arxiv_2507_10144
