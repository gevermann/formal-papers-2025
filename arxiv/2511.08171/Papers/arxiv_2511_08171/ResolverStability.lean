module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.UnitDiskPartitions
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hybrid Resolver, Stabilization-Correction Scheme, and Uniform Spectral Stability

Formalizes the hybrid resolver (`eqn13`, `eqn17`), DFP/BFG corrections and secant identity (`eqn15`,
`eqn:DFP`, `eqn:BFG`), adaptive damping (`eqn33`), coarse low-rank projections, stabilized resolvers
`ℛ̃^k` (`eqn26`), `L^{p*}` monotonicity, and `thm1` (`eqn19`, `eqn22`) from Sections 4.3 & 5 of Jin,
Wang, and Zou (`arXiv:2511.08171v1`), under standard Lean axioms.

## Main declarations
* `rankOneOp`, `hybridResolver`, `coeFn_hybridResolver`: rank-one & hybrid resolvers (`eqn17`).
* `dfpDelta`, `bfgDelta`, `resolverCorrection`, `resolverCorrection_secant`: updates & secant law.
* `dfpDamping`, `bfgDamping`, `resolverDamping`, `stabilizerConjugate`, `stabilizedResolver`.
* `normalizedLp_mono`, `normalizedStabilizerLpStar_le_norm`, `thm1`, `thm1_unitDisk_witness`,
  `erratum3_thm1_dfp_indefinite_counterexample`: `L^{p*}` monotonicity, `thm1`, and Erratum 3.

## Source correspondence and errata
Corresponds to `main.tex` (`arXiv:2511.08171v1`) Sec. 4.3
(`eqn13`--`eqn33`, `thm1`, L616--620) & Sec. 5 (`sec:IMP`, L733--737); documents DFP indefiniteness
(`erratum3_thm1_dfp_indefinite_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Rank-One Operators and Hybrid Resolver (`eqn13`, `eqn17`) -/
section HybridAndRankOne
variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Rank-one operator `(u ⊗ v) ξ = ⟨ξ, v⟩ u` from `(L^∞(Ω))'` to `L^∞(Ω)`. -/
def rankOneOp (u v : LinftySpace Ω) : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  (ContinuousLinearMap.apply ℝ ℝ v).smulRight u
/-- Definitional unfolding of `rankOneOp`. -/
theorem rankOneOp_def (u v : LinftySpace Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    rankOneOp u v ξ = (ξ v) • u := by rfl
/-- Evaluation of `rankOneOp`. -/
@[simp, grind =] theorem rankOneOp_apply (u v : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    rankOneOp u v ξ = (ξ v) • u := by rfl
/-- Duality pairing of `rankOneOp`. -/
theorem rankOneOp_pairing_apply (u v : LinftySpace Ω) (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    η (rankOneOp u v ξ) = ξ v * η u := by rw [rankOneOp_apply, map_smul, smul_eq_mul]

/-- Hybrid delta-plus-low-rank resolver `ℛ = D δ + ∑_{j=1}^K n_j ⊗ m_j` on `L¹(Ω)` (`eqn17`). -/
def hybridResolver {K : ℕ} (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (m n : Fin K → LinftySpace Ω) : L1Space Ω →L[ℝ] L1Space Ω :=
  linftyMulL1 D + ∑ j : Fin K, ((linftyToL1 hfin).comp (rankOneOp (n j) (m j))).comp l1ToDual
/-- Definitional unfolding of `hybridResolver`. -/
theorem hybridResolver_def {K : ℕ} (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (m n : Fin K → LinftySpace Ω) : hybridResolver hfin D m n = linftyMulL1 D +
      ∑ j : Fin K, ((linftyToL1 hfin).comp (rankOneOp (n j) (m j))).comp l1ToDual := by rfl
/-- Evaluation of `hybridResolver` on `ζ ∈ L¹(Ω)`. -/
@[simp, grind =] theorem hybridResolver_apply {K : ℕ} (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (D : LinftySpace Ω) (m n : Fin K → LinftySpace Ω) (ζ : L1Space Ω) :
    hybridResolver hfin D m n ζ =
      linftyMulL1 D ζ + ∑ j : Fin K, (l1ToDual ζ (m j)) • linftyToL1 hfin (n j) := by
  rw [hybridResolver_def, add_apply, sum_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rankOneOp_apply, map_smul]
/-- For `K = 0` low-rank terms, `hybridResolver` reduces to `linftyMulL1 D` (`eqn13`). -/
@[simp, grind =] theorem hybridResolver_zero (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (D : LinftySpace Ω) (m n : Fin 0 → LinftySpace Ω) :
    hybridResolver hfin D m n = linftyMulL1 D := by
  rw [hybridResolver_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- Almost-everywhere evaluation `(ℛ ζ)(x) = D(x) ζ(x) + ∑_j (∫_Ω m_j ζ) n_j(x)` (`eqn17`). -/
theorem coeFn_hybridResolver {K : ℕ} (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (m n : Fin K → LinftySpace Ω) (ζ : L1Space Ω) : ∀ᵐ x ∂VolMeasure Ω,
      hybridResolver hfin D m n ζ x =
        D x * ζ x + ∑ j : Fin K, (∫ x', m j x' * ζ x' ∂VolMeasure Ω) * n j x := by
  let term : Fin K → L1Space Ω := fun j ↦ (l1ToDual ζ (m j)) • linftyToL1 hfin (n j)
  have hpair : ∀ j : Fin K, l1ToDual ζ (m j) = ∫ x', m j x' * ζ x' ∂VolMeasure Ω := fun j ↦ by
    rw [l1ToDual_apply]; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  filter_upwards [Lp.coeFn_add (linftyMulL1 D ζ) (∑ j : Fin K, term j), coeFn_linftyMulL1 D ζ,
    Lp.coeFn_fun_finsetSum Finset.univ term,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (l1ToDual ζ (m j)) (linftyToL1 hfin (n j)),
    ae_all_iff.mpr fun j ↦ coeFn_linftyToL1 hfin (n j)] with x hadd hmul hsum hsm hcoe
  rw [hybridResolver_apply, hadd, Pi.add_apply, hmul, hsum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hsm j, Pi.smul_apply, hcoe j, smul_eq_mul, hpair j]
end HybridAndRankOne

/-! ### Section 2: DFP and BFG Corrections and Secant Identity (`eqn15`, `eqn:DFP`, `eqn:BFG`) -/
section QuasiNewtonCorrections
variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- DFP low-rank increment `δℛ_DFP = (⟨ζ̂, η̂⟩)⁻¹ (η̂ ⊗ η̂) - (⟨ζ̂, r⟩)⁻¹ (r ⊗ r)` (`eqn:DFP`). -/
def dfpDelta (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  (ζhat ηhat)⁻¹ • rankOneOp ηhat ηhat - (ζhat r)⁻¹ • rankOneOp r r
/-- Definitional unfolding of `dfpDelta`. -/
theorem dfpDelta_def (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    dfpDelta ζhat ηhat r = (ζhat ηhat)⁻¹ • rankOneOp ηhat ηhat - (ζhat r)⁻¹ • rankOneOp r r := by
  rfl
/-- Evaluation of `dfpDelta`. -/
@[simp, grind =] theorem dfpDelta_apply (ζhat : StrongDual ℝ (LinftySpace Ω))
    (ηhat r : LinftySpace Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    dfpDelta ζhat ηhat r ξ = ((ζhat ηhat)⁻¹ * ξ ηhat) • ηhat - ((ζhat r)⁻¹ * ξ r) • r := by
  rw [dfpDelta_def, sub_apply, smul_apply, smul_apply, rankOneOp_apply, rankOneOp_apply,
    smul_smul, smul_smul]
/-- Symmetry of the `dfpDelta` duality pairing. -/
theorem dfpDelta_pairing_symm (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω)
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (dfpDelta ζhat ηhat r η) = η (dfpDelta ζhat ηhat r ξ) := by
  rw [dfpDelta_apply, dfpDelta_apply, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
/-- Secant identity `(T + dfpDelta ζhat ηhat (T ζhat)) ζhat = ηhat`. -/
theorem dfpUpdate_secant (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω}
    (h1 : ζhat ηhat ≠ 0) (h2 : ζhat (T ζhat) ≠ 0) :
    (T + dfpDelta ζhat ηhat (T ζhat)) ζhat = ηhat := by
  rw [add_apply, dfpDelta_apply, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul, one_smul]; abel

/-- Positive-semidefiniteness preservation under the DFP rank-two update. -/
theorem dfpUpdate_self_nonneg (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    (hsymm : ∀ a b : StrongDual ℝ (LinftySpace Ω), a (T b) = b (T a))
    (hpsd : ∀ a : StrongDual ℝ (LinftySpace Ω), 0 ≤ a (T a))
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω}
    (h1 : 0 < ζhat ηhat) (h2 : 0 < ζhat (T ζhat)) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    0 ≤ ξ ((T + dfpDelta ζhat ηhat (T ζhat)) ξ) := by
  have hcs : (ξ (T ζhat)) ^ 2 ≤ ξ (T ξ) * ζhat (T ζhat) := by
    let t : ℝ := ξ (T ζhat) / ζhat (T ζhat); have hq := hpsd (ξ - t • ζhat)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsymm ζhat ξ] at hq
    have hmul := mul_nonneg hq h2.le
    have hsimp : (ξ (T ξ) - t * ξ (T ζhat) - (t * ξ (T ζhat) - t * (t * ζhat (T ζhat)))) *
        ζhat (T ζhat) = ξ (T ξ) * ζhat (T ζhat) - (ξ (T ζhat)) ^ 2 := by
      dsimp [t]; field_simp [h2.ne']; ring
    linarith
  rw [add_apply, map_add, dfpDelta_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hterm1 : 0 ≤ (ζhat ηhat)⁻¹ * ξ ηhat * ξ ηhat := by
    rw [mul_assoc, ← sq]; exact mul_nonneg (inv_nonneg.mpr h1.le) (sq_nonneg _)
  have hterm2 : (ζhat (T ζhat))⁻¹ * ξ (T ζhat) * ξ (T ζhat) ≤ ξ (T ξ) := by
    rwa [mul_assoc, ← sq, inv_mul_eq_div, div_le_iff₀ h2]
  linarith

/-- BFG low-rank increment (`eqn:BFG`). -/
def bfgDelta (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  (ζhat ηhat)⁻¹ • (rankOneOp (ηhat - r) ηhat + rankOneOp ηhat (ηhat - r)) -
    (ζhat (ηhat - r) / (ζhat ηhat) ^ 2) • rankOneOp ηhat ηhat
/-- Definitional unfolding of `bfgDelta`. -/
theorem bfgDelta_def (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    bfgDelta ζhat ηhat r = (ζhat ηhat)⁻¹ • (rankOneOp (ηhat - r) ηhat + rankOneOp ηhat (ηhat - r)) -
      (ζhat (ηhat - r) / (ζhat ηhat) ^ 2) • rankOneOp ηhat ηhat := by rfl
private lemma bfg_vec_eq {M : Type*} [AddCommGroup M] [Module ℝ M] (a b c d : ℝ) (x y : M) :
    a • (b • x + c • y) - d • (b • y) = (a * b) • x + (a * c - d * b) • y := by
  rw [smul_add, smul_smul, smul_smul, smul_smul, sub_smul, add_sub_assoc]
/-- Evaluation of `bfgDelta`. -/
@[simp, grind =] theorem bfgDelta_apply (ζhat : StrongDual ℝ (LinftySpace Ω))
    (ηhat r : LinftySpace Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    bfgDelta ζhat ηhat r ξ = ((ζhat ηhat)⁻¹ * ξ ηhat) • (ηhat - r) +
      ((ζhat ηhat)⁻¹ * ξ (ηhat - r) - (ζhat (ηhat - r) / (ζhat ηhat) ^ 2) * ξ ηhat) • ηhat := by
  rw [bfgDelta_def, sub_apply, smul_apply, smul_apply, add_apply, rankOneOp_apply, rankOneOp_apply,
    rankOneOp_apply]; exact bfg_vec_eq _ _ _ _ _ _
/-- Symmetry of the `bfgDelta` duality pairing. -/
theorem bfgDelta_pairing_symm (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω)
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (bfgDelta ζhat ηhat r η) = η (bfgDelta ζhat ηhat r ξ) := by
  rw [bfgDelta_apply, bfgDelta_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
/-- Secant identity `(T + bfgDelta ζhat ηhat (T ζhat)) ζhat = ηhat` when `⟨ζ̂, η̂⟩ ≠ 0`. -/
theorem bfgUpdate_secant (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω} (h1 : ζhat ηhat ≠ 0) :
    (T + bfgDelta ζhat ηhat (T ζhat)) ζhat = ηhat := by
  rw [add_apply, bfgDelta_apply, inv_mul_cancel₀ h1, one_smul]
  have hcoef : (ζhat ηhat)⁻¹ * ζhat (ηhat - T ζhat) -
      (ζhat (ηhat - T ζhat) / (ζhat ηhat) ^ 2) * ζhat ηhat = 0 := by field_simp [h1]; ring
  rw [hcoef, zero_smul, add_zero]; abel
/-- Positive-semidefiniteness preservation under the BFG rank-two update. -/
theorem bfgUpdate_self_nonneg (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    (hsymm : ∀ a b : StrongDual ℝ (LinftySpace Ω), a (T b) = b (T a))
    (hpsd : ∀ a : StrongDual ℝ (LinftySpace Ω), 0 ≤ a (T a))
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω}
    (h1 : 0 < ζhat ηhat) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    0 ≤ ξ ((T + bfgDelta ζhat ηhat (T ζhat)) ξ) := by
  let t : ℝ := ξ ηhat / ζhat ηhat
  have hquad : ξ ((T + bfgDelta ζhat ηhat (T ζhat)) ξ) =
      (ξ - t • ζhat) (T (ξ - t • ζhat)) + (ξ ηhat) ^ 2 / ζhat ηhat := by
    simp only [add_apply, map_add, bfgDelta_apply, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, hsymm ζhat ξ]; dsimp [t]; field_simp [h1.ne']; ring
  rw [hquad]; exact add_nonneg (hpsd (ξ - t • ζhat)) (div_nonneg (sq_nonneg _) h1.le)

/-- Low-rank resolver increment selected by `scheme : UpdateScheme`. -/
def resolverCorrection (scheme : UpdateScheme) (ζhat : StrongDual ℝ (LinftySpace Ω))
    (ηhat r : LinftySpace Ω) : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  match scheme with | .dfp => dfpDelta ζhat ηhat r | .bfg => bfgDelta ζhat ηhat r
/-- Definitional unfolding of `resolverCorrection`. -/
theorem resolverCorrection_def (scheme : UpdateScheme) (ζhat : StrongDual ℝ (LinftySpace Ω))
    (ηhat r : LinftySpace Ω) : resolverCorrection scheme ζhat ηhat r = match scheme with
      | .dfp => dfpDelta ζhat ηhat r | .bfg => bfgDelta ζhat ηhat r := by rfl
/-- Evaluation of `resolverCorrection`. -/
@[simp, grind =] theorem resolverCorrection_apply (scheme : UpdateScheme)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) : resolverCorrection scheme ζhat ηhat r ξ = match scheme with
      | .dfp => dfpDelta ζhat ηhat r ξ | .bfg => bfgDelta ζhat ηhat r ξ := by cases scheme <;> rfl
/-- Symmetry of the `resolverCorrection` duality pairing. -/
theorem resolverCorrection_pairing_symm (scheme : UpdateScheme)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω)
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (resolverCorrection scheme ζhat ηhat r η) = η (resolverCorrection scheme ζhat ηhat r ξ) := by
  cases scheme <;> [exact dfpDelta_pairing_symm _ _ _ _ _; exact bfgDelta_pairing_symm _ _ _ _ _]
/-- Unified secant identity `(T + resolverCorrection scheme ζhat ηhat (T ζhat)) ζhat = ηhat`
(`eqn15`). -/
theorem resolverCorrection_secant (scheme : UpdateScheme)
    (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω}
    (h1 : ζhat ηhat ≠ 0) (h2 : scheme = .dfp → ζhat (T ζhat) ≠ 0) :
    (T + resolverCorrection scheme ζhat ηhat (T ζhat)) ζhat = ηhat := by
  cases scheme <;> [exact dfpUpdate_secant T h1 (h2 rfl); exact bfgUpdate_secant T h1]
end QuasiNewtonCorrections

/-! ### Section 3: Adaptive Damping (`eqn33`), Coarse Projections, and Stabilized Resolver -/
section DampingAndStabilizedResolver
variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Reciprocal conjugate exponent `1 / p*` in `ℝ`, evaluating to `0` when `p* = ∞`. -/
def invConjExp (pstar : ℝ≥0∞) : ℝ := (pstar⁻¹ : ℝ≥0∞).toReal
/-- Definitional unfolding of `invConjExp`. -/
theorem invConjExp_def (pstar : ℝ≥0∞) : invConjExp pstar = (pstar⁻¹ : ℝ≥0∞).toReal := by rfl
/-- Nonnegativity of `invConjExp`. -/
theorem invConjExp_nonneg (pstar : ℝ≥0∞) : 0 ≤ invConjExp pstar := by exact ENNReal.toReal_nonneg

/-- Adaptive DFP damping parameter `λ_{k,p}^{DFP}` (`eqn33`). -/
def dfpDamping (Ω : Opens (Euclid d)) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) : ℝ :=
  let u := (Real.sqrt (ζhat ηhat))⁻¹ • ηhat; let v := (Real.sqrt (ζhat r))⁻¹ • r
  cLam * (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
    (eLpNorm (⇑(u + v)) p (VolMeasure Ω)).toReal * (eLpNorm (⇑(u - v)) p (VolMeasure Ω)).toReal
/-- Definitional unfolding of `dfpDamping`. -/
theorem dfpDamping_def (Ω : Opens (Euclid d)) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    dfpDamping Ω p pstar cLam ζhat ηhat r =
      let u := (Real.sqrt (ζhat ηhat))⁻¹ • ηhat; let v := (Real.sqrt (ζhat r))⁻¹ • r
      cLam * (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
        (eLpNorm (⇑(u + v)) p (VolMeasure Ω)).toReal *
        (eLpNorm (⇑(u - v)) p (VolMeasure Ω)).toReal := by rfl
/-- Nonnegativity of `dfpDamping` whenever `0 ≤ cLam`. -/
theorem dfpDamping_nonneg (Ω : Opens (Euclid d)) (p pstar : ℝ≥0∞) {cLam : ℝ} (hcLam : 0 ≤ cLam)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    0 ≤ dfpDamping Ω p pstar cLam ζhat ηhat r := by
  rw [dfpDamping_def]; exact mul_nonneg (mul_nonneg (mul_nonneg hcLam
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Adaptive BFG damping parameter `λ_{k,p}^{BFG}` (`eqn33`). -/
def bfgDamping (Ω : Opens (Euclid d)) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) : ℝ :=
  let w := (2 : ℝ) • (ηhat - r) - (ζhat (ηhat - r) / ζhat ηhat) • ηhat
  cLam * (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
    ((eLpNorm (⇑ηhat) p (VolMeasure Ω)).toReal / ζhat ηhat) * (eLpNorm (⇑w) p (VolMeasure Ω)).toReal
/-- Definitional unfolding of `bfgDamping`. -/
theorem bfgDamping_def (Ω : Opens (Euclid d)) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    bfgDamping Ω p pstar cLam ζhat ηhat r =
      let w := (2 : ℝ) • (ηhat - r) - (ζhat (ηhat - r) / ζhat ηhat) • ηhat
      cLam * (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
        ((eLpNorm (⇑ηhat) p (VolMeasure Ω)).toReal / ζhat ηhat) *
        (eLpNorm (⇑w) p (VolMeasure Ω)).toReal := by rfl
/-- Nonnegativity of `bfgDamping` whenever `0 ≤ cLam` and `0 ≤ ⟨ζ̂, η̂⟩`. -/
theorem bfgDamping_nonneg (Ω : Opens (Euclid d)) (p pstar : ℝ≥0∞) {cLam : ℝ} (hcLam : 0 ≤ cLam)
    {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω} (hpos : 0 ≤ ζhat ηhat)
    (r : LinftySpace Ω) : 0 ≤ bfgDamping Ω p pstar cLam ζhat ηhat r := by
  rw [bfgDamping_def]; exact mul_nonneg (mul_nonneg (mul_nonneg hcLam
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (div_nonneg ENNReal.toReal_nonneg hpos))
    ENNReal.toReal_nonneg

/-- Damping parameter `λ_{k,p}` selected by `scheme : UpdateScheme`. -/
def resolverDamping (Ω : Opens (Euclid d)) (scheme : UpdateScheme) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) : ℝ :=
  match scheme with
  | .dfp => dfpDamping Ω p pstar cLam ζhat ηhat r | .bfg => bfgDamping Ω p pstar cLam ζhat ηhat r
/-- Definitional unfolding of `resolverDamping`. -/
theorem resolverDamping_def (Ω : Opens (Euclid d)) (scheme : UpdateScheme) (p pstar : ℝ≥0∞)
    (cLam : ℝ) (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    resolverDamping Ω scheme p pstar cLam ζhat ηhat r = match scheme with
      | .dfp => dfpDamping Ω p pstar cLam ζhat ηhat r
      | .bfg => bfgDamping Ω p pstar cLam ζhat ηhat r := by rfl
/-- Nonnegativity of `resolverDamping` whenever `0 ≤ cLam` and `0 ≤ ⟨ζ̂, η̂⟩` (in the BFG case). -/
theorem resolverDamping_nonneg (Ω : Opens (Euclid d)) (scheme : UpdateScheme) (p pstar : ℝ≥0∞)
    {cLam : ℝ} (hcLam : 0 ≤ cLam) {ζhat : StrongDual ℝ (LinftySpace Ω)} {ηhat : LinftySpace Ω}
    (hpos : scheme = .bfg → 0 ≤ ζhat ηhat) (r : LinftySpace Ω) :
    0 ≤ resolverDamping Ω scheme p pstar cLam ζhat ηhat r := by
  cases scheme <;> [exact dfpDamping_nonneg _ _ _ hcLam _ _ _;
    exact bfgDamping_nonneg _ _ _ hcLam (hpos rfl) _]

/-- Stabilizer-conjugated operator `𝒮 ∘ linftyToDual ∘ T ∘ linftyToDual ∘ 𝒮`. -/
def stabilizerConjugate (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) :
    StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  (stabilizer P).comp ((linftyToDual hfin).comp (T.comp ((linftyToDual hfin).comp (stabilizer P))))
/-- Definitional unfolding of `stabilizerConjugate`. -/
theorem stabilizerConjugate_def (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) :
    stabilizerConjugate P hfin T = (stabilizer P).comp
      ((linftyToDual hfin).comp (T.comp ((linftyToDual hfin).comp (stabilizer P)))) := by rfl
/-- Evaluation of `stabilizerConjugate`. -/
@[simp, grind =] theorem stabilizerConjugate_apply (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    stabilizerConjugate P hfin T ξ =
      stabilizer P (linftyToDual hfin (T (linftyToDual hfin (stabilizer P ξ)))) := by rfl
/-- Pairing identity `⟨ξ, 𝒮 T 𝒮 ξ⟩ = ⟨𝒮 ξ, T (𝒮 ξ)⟩` via symmetry of `𝒮` and `linftyToDual`. -/
theorem stabilizerConjugate_pairing_eq (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ξ (stabilizerConjugate P hfin T ξ) =
      (linftyToDual hfin (stabilizer P ξ)) (T (linftyToDual hfin (stabilizer P ξ))) := by
  rw [stabilizerConjugate_apply, stabilizer_pairing_symm, linftyToDual_symm]
/-- Symmetry preservation under `stabilizerConjugate`. -/
theorem stabilizerConjugate_pairing_symm (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    {T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω}
    (hT : ∀ a b : StrongDual ℝ (LinftySpace Ω), a (T b) = b (T a))
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (stabilizerConjugate P hfin T η) = η (stabilizerConjugate P hfin T ξ) := by
  rw [stabilizerConjugate_apply, stabilizer_pairing_symm, linftyToDual_symm, hT,
    linftyToDual_symm, ← stabilizer_pairing_symm, ← stabilizerConjugate_apply]
private lemma linftyToDual_stabilizer_comm (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ξ : StrongDual ℝ (LinftySpace Ω))
    (u : LinftySpace Ω) :
    linftyToDual hfin (stabilizer P ξ) u = ξ (stabilizer P (linftyToDual hfin u)) :=
  (linftyToDual_symm hfin _ _).trans (stabilizer_pairing_symm P _ _)
/-- Coarse-mesh projection of a rank-one operator: `𝒮 (u ⊗ v) 𝒮 = (𝒮 u) ⊗ (𝒮 v)`. -/
theorem stabilizerConjugate_rankOneOp (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (u v : LinftySpace Ω) :
    stabilizerConjugate P hfin (rankOneOp u v) =
      rankOneOp (stabilizer P (linftyToDual hfin u)) (stabilizer P (linftyToDual hfin v)) :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp only [stabilizerConjugate_apply, rankOneOp_apply, map_smul, linftyToDual_stabilizer_comm]
/-- Coarse-mesh projection formula for the DFP low-rank increment (`main.tex` L734). -/
theorem stabilizerConjugate_dfpDelta (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    stabilizerConjugate P hfin (dfpDelta ζhat ηhat r) =
      let Sη := stabilizer P (linftyToDual hfin ηhat); let Sr := stabilizer P (linftyToDual hfin r)
      (ζhat ηhat)⁻¹ • rankOneOp Sη Sη - (ζhat r)⁻¹ • rankOneOp Sr Sr :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp only [stabilizerConjugate_apply, dfpDelta_def, sub_apply, smul_apply, rankOneOp_apply,
      map_sub, map_smul, linftyToDual_stabilizer_comm]
/-- Coarse-mesh projection formula for the BFG low-rank increment (`main.tex` L735--736). -/
theorem stabilizerConjugate_bfgDelta (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω) :
    stabilizerConjugate P hfin (bfgDelta ζhat ηhat r) =
      let Sη := stabilizer P (linftyToDual hfin ηhat)
      let Sdiff := stabilizer P (linftyToDual hfin (ηhat - r))
      (ζhat ηhat)⁻¹ • (rankOneOp Sdiff Sη + rankOneOp Sη Sdiff) -
        (ζhat (ηhat - r) / (ζhat ηhat) ^ 2) • rankOneOp Sη Sη :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp only [stabilizerConjugate_apply, bfgDelta_def, sub_apply, add_apply, smul_apply,
      rankOneOp_apply, map_sub, map_add, map_smul, linftyToDual_stabilizer_comm]

/-- Stabilized resolver sequence `ℛ̃^k` (`eqn26`) defined recursively from `ℛ⁰` and
`(ζseq, ηseq)`. -/
def stabilizedResolver (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) :
    ℕ → (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
  | 0 => initialResolver P D
  | k + 1 =>
    let Rprev := stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k
    let δR := resolverCorrection scheme (ζseq k) (ηseq k) (Rprev (ζseq k))
    let lam := resolverDamping Ω scheme p pstar cLam (ζseq k) (ηseq k) (Rprev (ζseq k))
    initialResolver P D +
      (1 + lam)⁻¹ • (Rprev - initialResolver P D + stabilizerConjugate P hfin δR)
/-- Base case `ℛ̃^0 = ℛ⁰` of `stabilizedResolver`. -/
@[simp, grind =] theorem stabilizedResolver_zero (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) :
    stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq 0 = initialResolver P D := by rfl
/-- Recursive step `ℛ̃^{k+1}` of `stabilizedResolver`. -/
@[simp, grind =] theorem stabilizedResolver_succ (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) (k : ℕ) :
    stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq (k + 1) =
      let Rprev := stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k
      let δR := resolverCorrection scheme (ζseq k) (ηseq k) (Rprev (ζseq k))
      let lam := resolverDamping Ω scheme p pstar cLam (ζseq k) (ηseq k) (Rprev (ζseq k))
      initialResolver P D +
        (1 + lam)⁻¹ • (Rprev - initialResolver P D + stabilizerConjugate P hfin δR) := by rfl
/-- Symmetry of every stabilized resolver `ℛ̃^k`. -/
theorem stabilizedResolver_symm (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) (k : ℕ)
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k η) =
      η (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k ξ) := by
  induction k generalizing ξ η with
  | zero => rw [stabilizedResolver_zero]; exact initialResolver_pairing_symm P D ξ η
  | succ k ih =>
    rw [stabilizedResolver_succ]; dsimp only
    simp only [add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, smul_eq_mul]
    rw [initialResolver_pairing_symm P D ξ η, ih ξ η, stabilizerConjugate_pairing_symm P hfin
      (resolverCorrection_pairing_symm scheme (ζseq k) (ηseq k) _) ξ η]
/-- When `D = 1`, `initialResolver P 1` is invariant under `stabilizerConjugate P hfin`. -/
theorem stabilizerConjugate_initialResolver_one (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    stabilizerConjugate P hfin (initialResolver P 1) = initialResolver P 1 :=
  ContinuousLinearMap.ext fun _ ↦ by
    rw [stabilizerConjugate_apply, initialResolver_one, stabilizer_idempotent,
      stabilizer_idempotent]

private lemma stabilizerConjugate_stabilizedResolver (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (hcoarse : stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (ηseq : ℕ → LinftySpace Ω) (k : ℕ) :
    stabilizerConjugate P hfin (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k) =
      stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k := by
  induction k with
  | zero => exact hcoarse
  | succ k ih =>
    have hstep : ∀ (R₀ Rprev δR : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (lam : ℝ),
        stabilizerConjugate P hfin R₀ = R₀ → stabilizerConjugate P hfin Rprev = Rprev →
        stabilizerConjugate P hfin (R₀ + (1 + lam)⁻¹ • (Rprev - R₀ + stabilizerConjugate P hfin δR))
          = R₀ + (1 + lam)⁻¹ • (Rprev - R₀ + stabilizerConjugate P hfin δR) := by
      intro R₀ Rprev δR lam h0 hp
      have h : stabilizerConjugate P hfin
          (R₀ + (1 + lam)⁻¹ • (Rprev - R₀ + stabilizerConjugate P hfin δR)) =
        stabilizerConjugate P hfin R₀ + (1 + lam)⁻¹ • (stabilizerConjugate P hfin Rprev -
          stabilizerConjugate P hfin R₀ + stabilizerConjugate P hfin δR) :=
        ContinuousLinearMap.ext fun _ ↦ by simp only [stabilizerConjugate_apply, add_apply,
          smul_apply, sub_apply, map_add, map_smul, map_sub, stabilizer_idempotent]
      rwa [h0, hp] at h
    exact hstep _ _ _ _ hcoarse ih

/-- Positive semidefiniteness of `stabilizedResolver` when `ℛ⁰` factors through `𝒮`, assuming
positive secant denominators. -/
theorem stabilizedResolver_self_nonneg_of_coarse (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (hcoarse : stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D)
    {p pstar : ℝ≥0∞} {cLam : ℝ} (hcLam : 0 ≤ cLam) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (ηseq : ℕ → LinftySpace Ω) (k : ℕ) (hpos_eta : ∀ j < k, 0 < ζseq j (ηseq j))
    (hpos_R : scheme = .dfp →
      ∀ j < k, 0 < ζseq j (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq j (ζseq j)))
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    0 ≤ ξ (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k ξ) := by
  induction k generalizing ξ with
  | zero => rw [stabilizedResolver_zero]; exact initialResolver_self_nonneg P D ξ
  | succ k ih =>
    have ih_psd : ∀ a : StrongDual ℝ (LinftySpace Ω),
        0 ≤ a (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k a) :=
      fun a ↦ ih (fun j hj ↦ hpos_eta j (Nat.lt_succ_of_lt hj))
        (fun hs j hj ↦ hpos_R hs j (Nat.lt_succ_of_lt hj)) a
    let Rprev := stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k
    let δR := resolverCorrection scheme (ζseq k) (ηseq k) (Rprev (ζseq k))
    let lam := resolverDamping Ω scheme p pstar cLam (ζseq k) (ηseq k) (Rprev (ζseq k))
    have hlam : 0 ≤ lam := resolverDamping_nonneg Ω scheme p pstar hcLam
      (fun _ ↦ (hpos_eta k (Nat.lt_succ_self k)).le) _
    have hden : 0 < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one hlam
    have hsplit : ξ (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq (k + 1) ξ) =
        (lam / (1 + lam)) * ξ (initialResolver P D ξ) +
          (1 + lam)⁻¹ * (ξ (Rprev ξ) + ξ (stabilizerConjugate P hfin δR ξ)) := by
      change ξ ((initialResolver P D + (1 + lam)⁻¹ •
          (Rprev - initialResolver P D + stabilizerConjugate P hfin δR)) ξ) = _
      simp only [add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, smul_eq_mul]
      field_simp [hden.ne']; ring
    have hc : stabilizerConjugate P hfin Rprev = Rprev :=
      stabilizerConjugate_stabilizedResolver scheme P hfin D hcoarse p pstar cLam ζseq ηseq k
    have hSξ : ξ (Rprev ξ) + ξ (stabilizerConjugate P hfin δR ξ) = (linftyToDual hfin
        (stabilizer P ξ)) ((Rprev + δR) (linftyToDual hfin (stabilizer P ξ))) := by
      conv_lhs => rw [← hc]
      rw [stabilizerConjugate_pairing_eq, stabilizerConjugate_pairing_eq]
      exact ((linftyToDual hfin (stabilizer P ξ)).map_add _ _).symm
    have hupd : 0 ≤ (linftyToDual hfin (stabilizer P ξ))
        ((Rprev + δR) (linftyToDual hfin (stabilizer P ξ))) := by
      have hsymm_k := stabilizedResolver_symm scheme P hfin D p pstar cLam ζseq ηseq k
      cases hs : scheme
      · rw [show δR = dfpDelta (ζseq k) (ηseq k) (Rprev (ζseq k)) from by
          dsimp only [δR]; rw [hs, resolverCorrection_def]]
        exact dfpUpdate_self_nonneg Rprev hsymm_k ih_psd
          (hpos_eta k (Nat.lt_succ_self k)) (hpos_R hs k (Nat.lt_succ_self k)) _
      · rw [show δR = bfgDelta (ζseq k) (ηseq k) (Rprev (ζseq k)) from by
          dsimp only [δR]; rw [hs, resolverCorrection_def]]
        exact bfgUpdate_self_nonneg Rprev hsymm_k ih_psd (hpos_eta k (Nat.lt_succ_self k)) _
    rw [hsplit, hSξ]; exact add_nonneg (mul_nonneg (div_nonneg hlam hden.le)
      (initialResolver_self_nonneg P D ξ)) (mul_nonneg (inv_nonneg.mpr hden.le) hupd)
end DampingAndStabilizedResolver

/-! ### Section 4: Normalized `L^{p*}` Monotonicity and Uniform Spectral Boundedness (`thm1`) -/
section NormalizedLpAndSpectralBound
variable {d : ℕ} {Ω : Opens (Euclid d)}

private lemma volMeasure_univ_toReal_pos_of_partition (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) : 0 < (VolMeasure Ω Set.univ).toReal :=
  ENNReal.toReal_pos ((P.vol_pos ⟨0, P.numCells_pos⟩).trans_le (measure_mono (subset_univ _))).ne'
    (by rw [volMeasure_univ]; exact hfin.ne)
/-- Monotonicity of `|Ω|^{-1/p} ‖f‖_{L^p(Ω)}` for `p₁ ≤ p₂` and `f ∈ L^∞(Ω)` (`main.tex`
L616--620). -/
theorem normalizedLp_mono (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (f : LinftySpace Ω) :
    (VolMeasure Ω Set.univ).toReal ^ (-invConjExp p₁) * (eLpNorm (⇑f) p₁ (VolMeasure Ω)).toReal ≤
      (VolMeasure Ω Set.univ).toReal ^ (-invConjExp p₂) *
        (eLpNorm (⇑f) p₂ (VolMeasure Ω)).toReal := by
  rcases eq_or_ne p₁ 0 with rfl | hp₁0
  · rw [eLpNorm_exponent_zero (Lp.aestronglyMeasurable f), ENNReal.toReal_zero, mul_zero]
    positivity
  have _inst : IsFiniteMeasure (VolMeasure Ω) := finiteMeasure_volMeasure hfin
  let V := (VolMeasure Ω Set.univ).toReal
  have hVpos := volMeasure_univ_toReal_pos_of_partition P hfin
  have hinv_le : invConjExp p₂ ≤ invConjExp p₁ :=
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp₁0) (ENNReal.inv_le_inv.mpr hp)
  have hcomp : eLpNorm (⇑f) p₁ (VolMeasure Ω) ≤
      eLpNorm (⇑f) p₂ (VolMeasure Ω) * VolMeasure Ω Set.univ ^ (invConjExp p₁ - invConjExp p₂) := by
    simpa only [invConjExp_def, one_div, ENNReal.toReal_inv] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable f)
  have hfin_rhs : eLpNorm (⇑f) p₂ (VolMeasure Ω) *
      VolMeasure Ω Set.univ ^ (invConjExp p₁ - invConjExp p₂) ≠ ⊤ :=
    ENNReal.mul_ne_top (eLpNorm_lt_top_of_mem_linftySpace hfin f p₂).ne
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hinv_le) (measure_ne_top _ _)).ne
  have hreal := ENNReal.toReal_mono hfin_rhs hcomp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  calc V ^ (-invConjExp p₁) * (eLpNorm (⇑f) p₁ (VolMeasure Ω)).toReal
      ≤ V ^ (-invConjExp p₁) * ((eLpNorm (⇑f) p₂ (VolMeasure Ω)).toReal *
          V ^ (invConjExp p₁ - invConjExp p₂)) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (V ^ (-invConjExp p₁) * V ^ (invConjExp p₁ - invConjExp p₂)) *
          (eLpNorm (⇑f) p₂ (VolMeasure Ω)).toReal := by ring
    _ = V ^ (-invConjExp p₂) * (eLpNorm (⇑f) p₂ (VolMeasure Ω)).toReal := by
        rw [← Real.rpow_add hVpos, show -invConjExp p₁ + (invConjExp p₁ - invConjExp p₂) =
          -invConjExp p₂ by ring]
/-- Volume-normalized `L^{p*}(Ω)` upper bound `|Ω|^{-1/p*} ‖𝒮 ξ‖_{L^{p*}(Ω)} ≤ ‖𝒮 ξ‖_{L^∞(Ω)}`
(`main.tex` L616). -/
theorem normalizedStabilizerLpStar_le_norm (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (pstar : ℝ≥0∞) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    (VolMeasure Ω Set.univ).toReal ^ (-invConjExp pstar) *
        (eLpNorm (⇑(stabilizer P ξ)) pstar (VolMeasure Ω)).toReal ≤ ‖stabilizer P ξ‖ := by
  have h := normalizedLp_mono P hfin (p₁ := pstar) (p₂ := ∞) le_top (stabilizer P ξ)
  rwa [invConjExp_def ∞, ENNReal.inv_top, ENNReal.toReal_zero, neg_zero, Real.rpow_zero, one_mul,
    ← Lp.norm_def] at h

private lemma abs_linftyToDual_stabilizer_mul_le (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) {p pstar : ℝ≥0∞} [p.HolderConjugate pstar]
    (ξ : StrongDual ℝ (LinftySpace Ω)) (f₁ f₂ : LinftySpace Ω) :
    |linftyToDual hfin (stabilizer P ξ) f₁ * linftyToDual hfin (stabilizer P ξ) f₂| ≤
      (VolMeasure Ω Set.univ).toReal ^ (2 * invConjExp pstar) *
        (eLpNorm (⇑f₁) p (VolMeasure Ω)).toReal * (eLpNorm (⇑f₂) p (VolMeasure Ω)).toReal *
        (P.meshFloor⁻¹ * ‖ξ‖) ^ 2 := by
  have _instConj : pstar.HolderConjugate p := inferInstance
  let V := (VolMeasure Ω Set.univ).toReal; set Sξ := stabilizer P ξ
  have hVpos := volMeasure_univ_toReal_pos_of_partition P hfin
  have hS_lp : (eLpNorm (⇑Sξ) pstar (VolMeasure Ω)).toReal ≤ V ^ invConjExp pstar * ‖Sξ‖ := by
    have hnorm := mul_le_mul_of_nonneg_left (normalizedStabilizerLpStar_le_norm P hfin pstar ξ)
      (Real.rpow_nonneg hVpos.le (invConjExp pstar))
    rwa [← mul_assoc, ← Real.rpow_add hVpos, add_neg_cancel, Real.rpow_zero, one_mul] at hnorm
  have hsingle : ∀ f : LinftySpace Ω, |linftyToDual hfin Sξ f| ≤
      V ^ invConjExp pstar * ‖Sξ‖ * (eLpNorm (⇑f) p (VolMeasure Ω)).toReal := fun f ↦ by
    have hfin_p := ENNReal.mul_ne_top (eLpNorm_lt_top_of_mem_linftySpace hfin Sξ pstar).ne
      (eLpNorm_lt_top_of_mem_linftySpace hfin f p).ne
    have hle : ‖∫ x, Sξ x * f x ∂VolMeasure Ω‖ₑ ≤
        eLpNorm (⇑Sξ) pstar (VolMeasure Ω) * eLpNorm (⇑f) p (VolMeasure Ω) :=
      TauCeti.enorm_integral_mul_le
    have hhold := ENNReal.toReal_mono hfin_p hle
    rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, ← linftyToDual_apply hfin Sξ f] at hhold
    exact hhold.trans (mul_le_mul_of_nonneg_right hS_lp ENNReal.toReal_nonneg)
  have hS := norm_stabilizer_le P ξ
  have hpow : V ^ invConjExp pstar * V ^ invConjExp pstar = V ^ (2 * invConjExp pstar) := by
    rw [← Real.rpow_add hVpos, two_mul]
  calc |linftyToDual hfin Sξ f₁ * linftyToDual hfin Sξ f₂|
      = |linftyToDual hfin Sξ f₁| * |linftyToDual hfin Sξ f₂| := abs_mul _ _
    _ ≤ (V ^ invConjExp pstar * ‖Sξ‖ * (eLpNorm (⇑f₁) p (VolMeasure Ω)).toReal) *
          (V ^ invConjExp pstar * ‖Sξ‖ * (eLpNorm (⇑f₂) p (VolMeasure Ω)).toReal) :=
        mul_le_mul (hsingle f₁) (hsingle f₂) (abs_nonneg _) (by positivity)
    _ = (V ^ invConjExp pstar * V ^ invConjExp pstar) * (eLpNorm (⇑f₁) p (VolMeasure Ω)).toReal *
          (eLpNorm (⇑f₂) p (VolMeasure Ω)).toReal * ‖Sξ‖ ^ 2 := by ring
    _ ≤ V ^ (2 * invConjExp pstar) * (eLpNorm (⇑f₁) p (VolMeasure Ω)).toReal *
          (eLpNorm (⇑f₂) p (VolMeasure Ω)).toReal * (P.meshFloor⁻¹ * ‖ξ‖) ^ 2 := by
        rw [hpow]; gcongr

private lemma stabilizerConjugate_delta_le (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) {p pstar : ℝ≥0∞} [p.HolderConjugate pstar]
    {cLam : ℝ} (hcLam : 0 < cLam) (ζhat : StrongDual ℝ (LinftySpace Ω)) (ηhat r : LinftySpace Ω)
    (hpos_eta : 0 < ζhat ηhat) (hpos_r : scheme = .dfp → 0 < ζhat r)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ξ (stabilizerConjugate P hfin (resolverCorrection scheme ζhat ηhat r) ξ) ≤
      resolverDamping Ω scheme p pstar cLam ζhat ηhat r * (cLam * P.meshFloor ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
  have hrearr : ∀ {d : ℝ}, d ≠ 0 → ∀ V A B N : ℝ, (V * A * B * (P.meshFloor⁻¹ * N) ^ 2) / d =
      (cLam * V * (A / d) * B) * (cLam * P.meshFloor ^ 2)⁻¹ * N ^ 2 := by
    intro d hd V A B N; have hc := hcLam.ne'; have hh := P.meshFloor_pos.ne'; field_simp
  rw [stabilizerConjugate_pairing_eq]; let Sξd := linftyToDual hfin (stabilizer P ξ)
  change Sξd (resolverCorrection scheme ζhat ηhat r Sξd) ≤ _
  cases hs : scheme with
  | dfp =>
    rw [resolverCorrection_apply, dfpDelta_apply, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, resolverDamping_def, dfpDamping_def]; dsimp only
    let u := (Real.sqrt (ζhat ηhat))⁻¹ • ηhat; let v := (Real.sqrt (ζhat r))⁻¹ • r
    have h₁ : (Real.sqrt (ζhat ηhat))⁻¹ * (Real.sqrt (ζhat ηhat))⁻¹ = (ζhat ηhat)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos_eta.le]
    have h₂ : (Real.sqrt (ζhat r))⁻¹ * (Real.sqrt (ζhat r))⁻¹ = (ζhat r)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hpos_r hs).le]
    have hfact : ((ζhat ηhat)⁻¹ * Sξd ηhat) * Sξd ηhat - ((ζhat r)⁻¹ * Sξd r) * Sξd r =
        Sξd (u + v) * Sξd (u - v) := by
      simp only [u, v, map_add, map_sub, map_smul, smul_eq_mul]; rw [← h₁, ← h₂]; ring
    rw [hfact]; exact (le_abs_self _).trans <|
      (abs_linftyToDual_stabilizer_mul_le P hfin (p := p) (pstar := pstar) ξ (u + v) (u - v)
        ).trans_eq (by have := hrearr one_ne_zero; simpa only [div_one] using this _ _ _ _)
  | bfg =>
    rw [resolverCorrection_apply, bfgDelta_apply, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, resolverDamping_def, bfgDamping_def]; dsimp only
    let w := (2 : ℝ) • (ηhat - r) - (ζhat (ηhat - r) / ζhat ηhat) • ηhat
    have hfact : ((ζhat ηhat)⁻¹ * Sξd ηhat) * Sξd (ηhat - r) +
        ((ζhat ηhat)⁻¹ * Sξd (ηhat - r) - (ζhat (ηhat - r) / (ζhat ηhat) ^ 2) * Sξd ηhat) *
          Sξd ηhat = (Sξd ηhat * Sξd w) / ζhat ηhat := by
      simp only [w, map_sub, map_smul, smul_eq_mul]; field_simp [hpos_eta.ne']; ring
    rw [hfact]
    have hmul := abs_linftyToDual_stabilizer_mul_le P hfin (p := p) (pstar := pstar) ξ ηhat w
    exact ((div_le_div_of_nonneg_right (le_abs_self _) hpos_eta.le).trans
      (div_le_div_of_nonneg_right hmul hpos_eta.le)).trans_eq (hrearr hpos_eta.ne' _ _ _ _)

/-- Inductive step bound `⟨ξ, (ℛ̃^k - ℛ⁰) ξ⟩ ≤ (cLam h²)⁻¹ ‖ξ‖²` (`eqn22`). -/
theorem stabilizedResolver_sub_initial_self_le (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    {p pstar : ℝ≥0∞} [p.HolderConjugate pstar] {cLam : ℝ} (hcLam : 0 < cLam)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) (k : ℕ)
    (hpos_eta : ∀ j < k, 0 < ζseq j (ηseq j))
    (hpos_R : scheme = .dfp →
      ∀ j < k, 0 < ζseq j (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq j (ζseq j)))
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ξ ((stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k - initialResolver P D) ξ) ≤
      (cLam * P.meshFloor ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
  induction k with
  | zero => rw [stabilizedResolver_zero, sub_apply, map_sub, sub_self]; positivity
  | succ k ih =>
    have ih_k := ih (fun j hj ↦ hpos_eta j (Nat.lt_succ_of_lt hj))
      (fun hs j hj ↦ hpos_R hs j (Nat.lt_succ_of_lt hj))
    let Rprev := stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k
    let δR := resolverCorrection scheme (ζseq k) (ηseq k) (Rprev (ζseq k))
    let lam := resolverDamping Ω scheme p pstar cLam (ζseq k) (ηseq k) (Rprev (ζseq k))
    have hlam : 0 ≤ lam := resolverDamping_nonneg Ω scheme p pstar hcLam.le
      (fun _ ↦ (hpos_eta k (Nat.lt_succ_self k)).le) _
    have hden : 0 < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one hlam
    have hdelta := stabilizerConjugate_delta_le scheme P hfin (p := p) (pstar := pstar) hcLam
      (ζseq k) (ηseq k) (Rprev (ζseq k)) (hpos_eta k (Nat.lt_succ_self k))
      (fun hs ↦ hpos_R hs k (Nat.lt_succ_self k)) ξ
    have hstep : ξ ((stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq (k + 1) -
          initialResolver P D) ξ) = (1 + lam)⁻¹ * (ξ ((Rprev - initialResolver P D) ξ) +
          ξ (stabilizerConjugate P hfin δR ξ)) := by
      rw [stabilizedResolver_succ]; dsimp only
      simp only [sub_apply, add_apply, smul_apply, map_sub, map_add, map_smul, smul_eq_mul]; ring
    calc ξ ((stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq (k + 1) -
            initialResolver P D) ξ)
        = (1 + lam)⁻¹ * (ξ ((Rprev - initialResolver P D) ξ) +
            ξ (stabilizerConjugate P hfin δR ξ)) := hstep
      _ ≤ (1 + lam)⁻¹ * ((cLam * P.meshFloor ^ 2)⁻¹ * ‖ξ‖ ^ 2 +
            lam * (cLam * P.meshFloor ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by gcongr
      _ = (1 + lam)⁻¹ * (1 + lam) * (cLam * P.meshFloor ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by ring
      _ = (cLam * P.meshFloor ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by rw [inv_mul_cancel₀ hden.ne', one_mul]
/-- Uniform spectral boundedness (`thm1`, `eqn19`):
`⟨ζ, ℛ̃^k ζ⟩ ≤ (h⁻¹ ‖D‖_{L^∞} + (cLam h²)⁻¹) ‖ζ‖_{(L^∞)'}²`. -/
theorem thm1 (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    {p pstar : ℝ≥0∞} [p.HolderConjugate pstar] {cLam : ℝ} (hcLam : 0 < cLam)
    (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω)) (ηseq : ℕ → LinftySpace Ω) (k : ℕ)
    (hpos_eta : ∀ j < k, 0 < ζseq j (ηseq j))
    (hpos_R : scheme = .dfp →
      ∀ j < k, 0 < ζseq j (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq j (ζseq j)))
    (ζ : StrongDual ℝ (LinftySpace Ω)) :
    ζ (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k ζ) ≤
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ζ‖ ^ 2 := by
  have hsplit : ζ (stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k ζ) =
      ζ (initialResolver P D ζ) + ζ ((stabilizedResolver scheme P hfin D p pstar cLam ζseq ηseq k -
        initialResolver P D) ζ) := by rw [sub_apply, map_sub]; ring
  linarith [initialResolver_self_le P D ζ, stabilizedResolver_sub_initial_self_le scheme P hfin D
    (p := p) (pstar := pstar) hcLam ζseq ηseq k hpos_eta hpos_R ζ]
end NormalizedLpAndSpectralBound

/-! ### Section 5: Unit-Disk Witness and Erratum 3 DFP Indefiniteness Counterexample -/
section UnitDiskWitnessAndErratum3

private lemma linftyToDual_one_one {d : ℕ} {Ω : Opens (Euclid d)}
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    linftyToDual hfin 1 1 = (VolMeasure Ω Set.univ).toReal := by
  rw [linftyToDual_apply]
  have hae :
      (fun x ↦ (1 : LinftySpace Ω) x * (1 : LinftySpace Ω) x) =ᵐ[VolMeasure Ω] fun _ ↦ 1 := by
    filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with x h1
    rw [h1, Pi.one_apply, mul_one]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def]

private lemma dfpDelta_self_eq {d : ℕ} {Ω : Opens (Euclid d)}
    (ξ ζ : StrongDual ℝ (LinftySpace Ω)) (u v : LinftySpace Ω) {a b c e : ℝ}
    (ha : ζ u = a) (hb : ζ v = b) (hc : ξ u = c) (he : ξ v = e) :
    ξ (dfpDelta ζ u v ξ) = a⁻¹ * c * c - b⁻¹ * e * e := by
  subst ha hb hc he; rw [dfpDelta_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma stabilizedResolver_one_dfp_of_zero {d : ℕ} {Ω : Opens (Euclid d)}
    (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (ηseq : ℕ → LinftySpace Ω) {ζ₁ : StrongDual ℝ (LinftySpace Ω)} {η₁ : LinftySpace Ω}
    (hζ0 : ζseq 0 = ζ₁) (hη0 : ηseq 0 = η₁) (ξ : StrongDual ℝ (LinftySpace Ω))
    (hR0 : initialResolver P D ξ = 0) {val : ℝ}
    (hδ : ξ (stabilizerConjugate P hfin (dfpDelta ζ₁ η₁ (initialResolver P D ζ₁)) ξ) = val) :
    ξ (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq 1 ξ) =
      (1 + dfpDamping Ω p pstar cLam ζ₁ η₁ (initialResolver P D ζ₁))⁻¹ * val := by
  have hR := stabilizedResolver_zero .dfp P hfin D p pstar cLam ζseq ηseq
  have hcorr : resolverCorrection .dfp (ζseq 0) (ηseq 0)
      (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq 0 (ζseq 0)) =
      dfpDelta ζ₁ η₁ (initialResolver P D ζ₁) := by rw [hR, hζ0, hη0, resolverCorrection_def]
  have hdamp : resolverDamping Ω .dfp p pstar cLam (ζseq 0) (ηseq 0)
      (stabilizedResolver .dfp P hfin D p pstar cLam ζseq ηseq 0 (ζseq 0)) =
      dfpDamping Ω p pstar cLam ζ₁ η₁ (initialResolver P D ζ₁) := by
    rw [hR, hζ0, hη0, resolverDamping_def]
  have hstep : ∀ (R₀ R' T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (l l' : ℝ),
      R₀ ξ = 0 → R' = R₀ → l = l' → ξ (T ξ) = val →
      ξ ((R₀ + (1 + l)⁻¹ • (R' - R₀ + T)) ξ) = (1 + l')⁻¹ * val := by
    rintro R₀ R' T l l' h0 rfl rfl hT
    rw [add_apply, smul_apply, add_apply, sub_apply, h0, sub_zero, zero_add, zero_add,
      ξ.map_smul, smul_eq_mul, hT]
  rw [stabilizedResolver_succ]; dsimp only; refine hstep _ _ _ _ _ hR0 hR hdamp ?_; rwa [hcorr]

private lemma partition_split_props {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (hV : (VolMeasure Ω Set.univ).toReal = Real.pi)
    (i0 : Fin Q.numCells) (hQvol : Q.cellVol i0 = Real.pi / 2) :
    let χpos : LinftySpace Ω := Q.cellInd i0; let χneg : LinftySpace Ω := 1 - χpos
    (χneg + (9 : ℝ) • χpos ∈ admissibleSet Ω 1 9) ∧
      (diagSqrt (χneg + (9 : ℝ) • χpos) = (1 : ℝ) • χneg + (3 : ℝ) • χpos) ∧
      ∀ a b c e : ℝ, linftyToDual hfin (a • χneg + b • χpos) (c • χneg + e • χpos) =
        (a * c + b * e) * (Real.pi / 2) := by
  intro χpos χneg
  have h1_1 : linftyToDual hfin 1 1 = Real.pi := (linftyToDual_one_one hfin).trans hV
  have h1_pos : linftyToDual hfin 1 χpos = Real.pi / 2 :=
    (linftyToDual_one_cellInd Q hfin i0).trans hQvol
  have hpos_1 : linftyToDual hfin χpos 1 = Real.pi / 2 :=
    (linftyToDual_symm hfin χpos 1).trans h1_pos
  have hpos_pos : linftyToDual hfin χpos χpos = Real.pi / 2 := by
    rw [linftyToDual_apply]
    have hae : (fun x ↦ χpos x * χpos x) =ᵐ[VolMeasure Ω]
        fun x ↦ (1 : LinftySpace Ω) x * χpos x := by
      filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω),
        TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (Q.measurableSet_cells i0)] with x h1 hi
      dsimp only [χpos]; rw [h1, Pi.one_apply, one_mul, CoarsePartition.cellInd_def, hi]
      by_cases hx : x ∈ Q.cells i0 <;> simp [hx]
    rw [integral_congr_ae hae, ← linftyToDual_apply hfin 1 χpos, h1_pos]
  have hχ_ae : ∀ᵐ x ∂VolMeasure Ω, (χpos x = 1 ∧ χneg x = 0) ∨ (χpos x = 0 ∧ χneg x = 1) := by
    filter_upwards [Lp.coeFn_sub (1 : LinftySpace Ω) χpos,
      Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω),
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (Q.measurableSet_cells i0)] with x hs h1 hi
    dsimp only [χneg, χpos] at hs ⊢
    rw [hs, Pi.sub_apply, h1, Pi.one_apply, CoarsePartition.cellInd_def, hi]
    by_cases hx : x ∈ Q.cells i0 <;> simp [hx]
  refine ⟨?_, ?_, fun a b c e ↦ ?_⟩
  · rw [mem_admissibleSet_iff_ae]
    filter_upwards [hχ_ae, Lp.coeFn_add χneg ((9 : ℝ) • χpos), Lp.coeFn_smul (9 : ℝ) χpos] with
      x hχ hadd hsm
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
    rcases hχ with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num
  · have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    refine Lp.ext ?_
    filter_upwards [hχ_ae, coeFn_diagSqrt (χneg + (9 : ℝ) • χpos),
      Lp.coeFn_add χneg ((9 : ℝ) • χpos),
      Lp.coeFn_smul (9 : ℝ) χpos, Lp.coeFn_add ((1 : ℝ) • χneg) ((3 : ℝ) • χpos),
      Lp.coeFn_smul (1 : ℝ) χneg, Lp.coeFn_smul (3 : ℝ) χpos] with x hχ hds hDa h9s ha3 h1s h3s
    rw [hds, hDa, Pi.add_apply, h9s, Pi.smul_apply, smul_eq_mul, ha3, Pi.add_apply, h1s, h3s,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases hχ with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, hsqrt9]
  · simp only [χneg, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      h1_1, h1_pos, hpos_1, hpos_pos]; ring

private lemma erratum3_core {d : ℕ} {Ω : Opens (Euclid d)} (P Q : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (hP1 : P.numCells = 1)
    (hV : (VolMeasure Ω Set.univ).toReal = Real.pi) (hPvol : ∀ j, P.cellVol j = Real.pi)
    (i0 : Fin Q.numCells) (hQvol : Q.cellVol i0 = Real.pi / 2) :
    let χpos : LinftySpace Ω := Q.cellInd i0; let χneg : LinftySpace Ω := 1 - χpos
    let D : LinftySpace Ω := χneg + (9 : ℝ) • χpos
    let ζ₁ : StrongDual ℝ (LinftySpace Ω) := linftyToDual hfin χpos; let η₁ : LinftySpace Ω := χpos
    let ζ₂ : StrongDual ℝ (LinftySpace Ω) := linftyToDual hfin ((3 : ℝ) • χneg - χpos)
    let ζseq : ℕ → StrongDual ℝ (LinftySpace Ω) := fun n ↦ if n = 0 then ζ₁ else ζ₂
    let ηseq : ℕ → LinftySpace Ω := fun _ ↦ η₁
    let lam : ℝ := dfpDamping Ω 2 2 1 ζ₁ η₁ (initialResolver P D ζ₁)
    D ∈ admissibleSet Ω 1 9 ∧
      stabilizerConjugate P hfin (initialResolver P D) ≠ initialResolver P D ∧
      ζseq 0 (ηseq 0) = Real.pi / 2 ∧ 0 < ζseq 0 (ηseq 0) ∧
      ζseq 0 (initialResolver P D (ζseq 0)) = 9 * Real.pi / 4 ∧
      0 < ζseq 0 (initialResolver P D (ζseq 0)) ∧
      ζ₂ (stabilizedResolver .dfp P hfin D 2 2 1 ζseq ηseq 1 ζ₂) =
        -(7 * Real.pi) / (2 * (1 + lam)) ∧
      ζ₂ (stabilizedResolver .dfp P hfin D 2 2 1 ζseq ηseq 1 ζ₂) < 0 := by
  intro χpos χneg D ζ₁ η₁ ζ₂ ζseq ηseq lam
  obtain ⟨hD_adm, hsD, hpair⟩ := partition_split_props Q hfin hV i0 hQvol
  let j0 : Fin P.numCells := ⟨0, P.numCells_pos⟩
  have hj0_eq : ∀ j : Fin P.numCells, j = j0 := fun j ↦
    Fin.ext (Nat.lt_one_iff.mp (j.isLt.trans_eq hP1))
  have hcell0 : P.cellInd j0 = 1 := by
    have htot := sum_cellInd_eq_one P
    rwa [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hj0_eq j) hj) (by simp)] at htot
  have hR0_eq : ∀ ξ : StrongDual ℝ (LinftySpace Ω),
      initialResolver P D ξ = (Real.pi⁻¹ * ξ (diagSqrt D)) • diagSqrt D := fun ξ ↦ by
    rw [initialResolver_apply, Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hj0_eq j) hj)
      (by simp), hcell0, mul_one, hPvol j0]
  have h1_decomp : (1 : LinftySpace Ω) = (1 : ℝ) • χneg + (1 : ℝ) • χpos := by
    rw [one_smul, one_smul]; exact (sub_add_cancel 1 χpos).symm
  have hζ₁_eq : ζ₁ = linftyToDual hfin ((0 : ℝ) • χneg + (1 : ℝ) • χpos) := by
    rw [zero_smul, zero_add, one_smul]
  have hη₁_eq : η₁ = (0 : ℝ) • χneg + (1 : ℝ) • χpos := by rw [zero_smul, zero_add, one_smul]
  have hζ₂_eq : ζ₂ = linftyToDual hfin ((3 : ℝ) • χneg + (-1 : ℝ) • χpos) := by
    rw [neg_one_smul, ← sub_eq_add_neg]
  have hζ₁η₁ : ζ₁ η₁ = Real.pi / 2 := by rw [hζ₁_eq, hη₁_eq, hpair]; ring
  have hζ₁sD : ζ₁ (diagSqrt D) = 3 * Real.pi / 2 := by rw [hζ₁_eq, hsD, hpair]; ring
  have hr_eq : initialResolver P D ζ₁ = (3 / 2 : ℝ) • diagSqrt D := by
    rw [hR0_eq ζ₁, hζ₁sD]; congr 1; field_simp [Real.pi_ne_zero]
  have hζ₁r : ζ₁ (initialResolver P D ζ₁) = 9 * Real.pi / 4 := by
    rw [hr_eq, ζ₁.map_smul, smul_eq_mul, hζ₁sD]; ring
  have hR0ζ₂ : initialResolver P D ζ₂ = 0 := by
    rw [hR0_eq ζ₂, show ζ₂ (diagSqrt D) = 0 by rw [hζ₂_eq, hsD, hpair]; ring, mul_zero, zero_smul]
  have hζ₂1 : ζ₂ 1 = Real.pi := (congrArg ζ₂ h1_decomp).trans (by rw [hζ₂_eq, hpair]; ring)
  have hSζ₂ : stabilizer P ζ₂ = 1 := by
    rw [stabilizer_apply, Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hj0_eq j) hj) (by simp),
      hcell0, hPvol j0, hζ₂1, inv_mul_cancel₀ Real.pi_ne_zero, one_smul]
  let oneDual := linftyToDual hfin (1 : LinftySpace Ω)
  have hone_eq : oneDual = linftyToDual hfin ((1 : ℝ) • χneg + (1 : ℝ) • χpos) :=
    congrArg (linftyToDual hfin) h1_decomp
  have hone_sD : oneDual (diagSqrt D) = 2 * Real.pi := by rw [hone_eq, hsD, hpair]; ring
  have hconj_ζ₂ : ∀ T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω,
      ζ₂ (stabilizerConjugate P hfin T ζ₂) = oneDual (T oneDual) := fun T ↦
    (stabilizerConjugate_pairing_eq P hfin T ζ₂).trans
      (by rw [congrArg (linftyToDual hfin) hSζ₂])
  have hnot_coarse : stabilizerConjugate P hfin (initialResolver P D) ≠ initialResolver P D := by
    intro heq; have hval := congrArg (fun T ↦ ζ₂ (T ζ₂)) heq
    have hlhs : ζ₂ (stabilizerConjugate P hfin (initialResolver P D) ζ₂) = 4 * Real.pi := by
      rw [hconj_ζ₂, hR0_eq oneDual, oneDual.map_smul, smul_eq_mul, hone_sD]
      field_simp [Real.pi_ne_zero]; ring
    linarith [hval, hlhs, (congrArg ζ₂ hR0ζ₂).trans (map_zero ζ₂), Real.pi_pos]
  have hone_η₁ : oneDual η₁ = Real.pi / 2 := by rw [hone_eq, hη₁_eq, hpair]; ring
  have hone_r : oneDual (initialResolver P D ζ₁) = 3 * Real.pi := by
    rw [hr_eq, oneDual.map_smul, smul_eq_mul, hone_sD]; ring
  have hδ_val : ζ₂ (stabilizerConjugate P hfin (dfpDelta ζ₁ η₁ (initialResolver P D ζ₁)) ζ₂) =
      -(7 * Real.pi) / 2 := by
    rw [hconj_ζ₂, dfpDelta_self_eq oneDual ζ₁ η₁ _ hζ₁η₁ hζ₁r hone_η₁ hone_r]
    field_simp [Real.pi_ne_zero]; ring
  have hden_pos : 0 < 1 + lam :=
    add_pos_of_pos_of_nonneg zero_lt_one (dfpDamping_nonneg Ω 2 2 zero_le_one ζ₁ η₁ _)
  have hR1_val : ζ₂ (stabilizedResolver .dfp P hfin D 2 2 1 ζseq ηseq 1 ζ₂) =
      -(7 * Real.pi) / (2 * (1 + lam)) := by
    have h1 := stabilizedResolver_one_dfp_of_zero P hfin D 2 2 1 ζseq ηseq rfl rfl ζ₂ hR0ζ₂ hδ_val
    rw [h1]; dsimp only [lam, ζseq, ηseq]; simp only [↓reduceIte]; field_simp [hden_pos.ne']
  refine ⟨hD_adm, hnot_coarse, hζ₁η₁, ?_, hζ₁r, ?_, hR1_val, ?_⟩
  · change 0 < ζ₁ η₁; rw [hζ₁η₁]; positivity
  · change 0 < ζ₁ (initialResolver P D ζ₁); rw [hζ₁r]; positivity
  · rw [hR1_val, neg_div]
    exact neg_lt_zero.mpr (div_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity))

/-- Non-vacuity witness for `thm1` on `unitDiskHalfPartition` at `k = 1` with `D = 1`, `p = 2`,
`cLam = 1`, and nonzero `ζ₀`, `η₀` for both `.dfp` and `.bfg`. -/
theorem thm1_unitDisk_witness :
    let P := unitDiskHalfPartition; let D : LinftySpace unitDisk := 1
    let ζ0 : StrongDual ℝ (LinftySpace unitDisk) := linftyToDual unitDisk_volume_lt_top 1
    let η0 : LinftySpace unitDisk := 1
    let ζseq : ℕ → StrongDual ℝ (LinftySpace unitDisk) := fun _ ↦ ζ0
    let ηseq : ℕ → LinftySpace unitDisk := fun _ ↦ η0
    ζ0 ≠ 0 ∧ η0 ≠ 0 ∧ (∀ scheme : UpdateScheme, (∀ j < 1, 0 < ζseq j (ηseq j)) ∧
      (scheme = .dfp → ∀ j < 1, 0 < ζseq j
        (stabilizedResolver scheme P unitDisk_volume_lt_top D 2 2 1 ζseq ηseq j (ζseq j))) ∧
      ∀ ζ : StrongDual ℝ (LinftySpace unitDisk),
        ζ (stabilizedResolver scheme P unitDisk_volume_lt_top D 2 2 1 ζseq ηseq 1 ζ) ≤
          (P.meshFloor⁻¹ * ‖D‖ + (1 * P.meshFloor ^ 2)⁻¹) * ‖ζ‖ ^ 2) := by
  intro P D ζ0 η0 ζseq ηseq
  have hζ0_η0 : ζ0 η0 = Real.pi :=
    (linftyToDual_one_one unitDisk_volume_lt_top).trans unitDisk_volume_eq
  have h0_pos : 0 < ζ0 η0 := by rw [hζ0_η0]; exact Real.pi_pos
  have hR0_pos : 0 < ζ0 (initialResolver P D ζ0) := by
    rw [initialResolver_one, stabilizer_apply]
    have hstab1 : (∑ j : Fin P.numCells, ((P.cellVol j)⁻¹ * ζ0 (P.cellInd j)) • P.cellInd j) =
        (1 : LinftySpace unitDisk) := by
      rw [← sum_cellInd_eq_one P]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ζ0 (P.cellInd j) = P.cellVol j from linftyToDual_one_cellInd P _ j,
        inv_mul_cancel₀ (P.cellVol_pos j).ne', one_smul]
    rw [hstab1]; exact h0_pos
  refine ⟨fun h0 ↦ Real.pi_ne_zero (by rw [h0, zero_apply] at hζ0_η0; exact hζ0_η0.symm),
    fun h0 ↦ Real.pi_ne_zero (by rw [h0, map_zero] at hζ0_η0; exact hζ0_η0.symm),
    fun scheme ↦ ⟨fun j hj ↦ ?_, fun _ j hj ↦ ?_, fun ζ ↦ ?_⟩⟩
  · obtain rfl := Nat.lt_one_iff.mp hj; exact h0_pos
  · obtain rfl := Nat.lt_one_iff.mp hj; rw [stabilizedResolver_zero]; exact hR0_pos
  · exact thm1 scheme P unitDisk_volume_lt_top D (p := 2) (pstar := 2) one_pos ζseq ηseq 1
      (fun j hj ↦ by obtain rfl := Nat.lt_one_iff.mp hj; exact h0_pos)
      (fun _ j hj ↦ by obtain rfl := Nat.lt_one_iff.mp hj; exact hR0_pos) ζ

/-- **Erratum 3 counterexample (DFP indefiniteness under non-coarse diagonal weight)**: on
`unitDisk` with `P = unitDiskOneCellPartition`, bounded positive weight `D = χ_{S₋} + 9 χ_{S₊}`
(`1 ≤ D ≤ 9` a.e.), `p = p* = 2`, `cLam = 1`, `ζseq 0 = linftyToDual χ_{S₊}`, `ηseq 0 = χ_{S₊}`,
and `ζ₂ = linftyToDual (3 χ_{S₋} - χ_{S₊})`, the initial denominators are strictly positive
(`⟨ζ̂¹, η̂¹⟩ = π / 2 > 0` and `⟨ζ̂¹, ℛ⁰ ζ̂¹⟩ = 9π / 4 > 0`), yet `𝒮 ℛ⁰ 𝒮 ≠ ℛ⁰` and
`⟨ζ₂, ℛ̃¹ ζ₂⟩ = -(7π) / (2 (1 + λ_{0,2})) < 0`, making the next DFP radicand strictly negative. -/
theorem erratum3_thm1_dfp_indefinite_counterexample :
    let P := unitDiskOneCellPartition
    let i0 : Fin unitDiskHalfPartition.numCells := ⟨0, unitDiskHalfPartition.numCells_pos⟩
    let χpos : LinftySpace unitDisk := unitDiskHalfPartition.cellInd i0
    let χneg : LinftySpace unitDisk := 1 - χpos
    let D : LinftySpace unitDisk := χneg + (9 : ℝ) • χpos
    let ζ₁ : StrongDual ℝ (LinftySpace unitDisk) := linftyToDual unitDisk_volume_lt_top χpos
    let η₁ : LinftySpace unitDisk := χpos
    let ζ₂ : StrongDual ℝ (LinftySpace unitDisk) :=
      linftyToDual unitDisk_volume_lt_top ((3 : ℝ) • χneg - χpos)
    let ζseq : ℕ → StrongDual ℝ (LinftySpace unitDisk) := fun n ↦ if n = 0 then ζ₁ else ζ₂
    let ηseq : ℕ → LinftySpace unitDisk := fun _ ↦ η₁
    let lam : ℝ := dfpDamping unitDisk 2 2 1 ζ₁ η₁ (initialResolver P D ζ₁)
    D ∈ admissibleSet unitDisk 1 9 ∧
      stabilizerConjugate P unitDisk_volume_lt_top (initialResolver P D) ≠ initialResolver P D ∧
      ζseq 0 (ηseq 0) = Real.pi / 2 ∧ 0 < ζseq 0 (ηseq 0) ∧
      ζseq 0 (initialResolver P D (ζseq 0)) = 9 * Real.pi / 4 ∧
      0 < ζseq 0 (initialResolver P D (ζseq 0)) ∧
      ζ₂ (stabilizedResolver .dfp P unitDisk_volume_lt_top D 2 2 1 ζseq ηseq 1 ζ₂) =
        -(7 * Real.pi) / (2 * (1 + lam)) ∧
      ζ₂ (stabilizedResolver .dfp P unitDisk_volume_lt_top D 2 2 1 ζseq ηseq 1 ζ₂) < 0 := by
  have hP1 : unitDiskOneCellPartition.numCells = 1 := by
    let P := unitDiskOneCellPartition
    have hsum : (∑ j : Fin P.numCells, P.cellVol j) = Real.pi := calc
      (∑ j : Fin P.numCells, P.cellVol j)
          = ∑ j : Fin P.numCells, linftyToDual unitDisk_volume_lt_top 1 (P.cellInd j) :=
            Finset.sum_congr rfl fun j _ ↦ (linftyToDual_one_cellInd P _ j).symm
      _ = linftyToDual unitDisk_volume_lt_top 1 (∑ j : Fin P.numCells, P.cellInd j) :=
            (map_sum _ _ _).symm
      _ = linftyToDual unitDisk_volume_lt_top 1 1 := by rw [sum_cellInd_eq_one]
      _ = Real.pi := (linftyToDual_one_one unitDisk_volume_lt_top).trans unitDisk_volume_eq
    simp only [P, unitDiskOneCellPartition_cellVol, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (hsum.trans (one_mul Real.pi).symm)
  exact erratum3_core unitDiskOneCellPartition unitDiskHalfPartition unitDisk_volume_lt_top hP1
    unitDisk_volume_eq unitDiskOneCellPartition_cellVol ⟨0, unitDiskHalfPartition.numCells_pos⟩
    (unitDiskHalfPartition_cellVol ⟨0, unitDiskHalfPartition.numCells_pos⟩)

end UnitDiskWitnessAndErratum3
end Papers.arxiv_2511_08171
