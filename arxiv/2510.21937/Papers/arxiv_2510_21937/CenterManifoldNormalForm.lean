module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.LieSeries
public import Papers.arxiv_2510_21937.HomologicalAlgebra
public import Papers.arxiv_2510_21937.CollinearPoints
public import Papers.arxiv_2510_21937.HaloBifurcation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resonant Center-Manifold Normal Form and Action-Angle Reduction

Formalizes Sections 2.5 and 3 of Celletti, Lhotka, and Pucacco (`arXiv:2510.21937v1`) under
standard Lean axioms: `\label{pro:cm}`, real `Sp(6, ℝ)` (`spatialDiagEquiv`), `\label{solss}`
inversion, ERTBP counterexamples (`L₂` `3/2`, `L₁` `5/2`), `cmRestrict`,
`\label{QP}` Darboux Jacobian, `\label{nfcm}` (`cmK2Poly`), and `\label{freqs}` limits.
Erratum: `\label{pro:cm}` (`E_HALO_v15_C.tex`) omits `NonResonantUpTo omegaz (N + 2)`.
-/

public section
namespace Papers.arxiv_2510_21937
noncomputable section
open MvPolynomial Matrix

/-! ### 1. Book-keeping Hamiltonian series & inductive normal form -/

/-- Book-keeping extended Hamiltonian series around a collinear equilibrium. -/
def bookkeepingCollinearSeries (lamx omegaz del : ℝ) (P : ℕ → TrigPhasePoly) :
    PowerSeries TrigPhasePoly := PowerSeries.mk fun n ↦ match n with
  | 0 => H0Res lamx omegaz | 1 => (Complex.I * (del : ℂ)) • (X 1 * X 4) + P 1 | n + 2 => P (n + 2)
theorem bookkeepingCollinearSeries_def (lamx omegaz del : ℝ) (P : ℕ → TrigPhasePoly) :
    bookkeepingCollinearSeries lamx omegaz del P = PowerSeries.mk fun n ↦ match n with
      | 0 => H0Res lamx omegaz | 1 => (Complex.I * (del : ℂ)) • (X 1 * X 4) + P 1
      | n + 2 => P (n + 2) := by rfl
@[simp] theorem coeff_zero_bookkeepingCollinearSeries (lx oz dl : ℝ) (P : ℕ → TrigPhasePoly) :
    PowerSeries.coeff 0 (bookkeepingCollinearSeries lx oz dl P) = H0Res lx oz :=
  PowerSeries.coeff_mk 0 _
@[simp] theorem coeff_one_bookkeepingCollinearSeries (lx oz dl : ℝ) (P : ℕ → TrigPhasePoly) :
    PowerSeries.coeff 1 (bookkeepingCollinearSeries lx oz dl P) =
      (Complex.I * (dl : ℂ)) • (X 1 * X 4) + P 1 := PowerSeries.coeff_mk 1 _
@[simp] theorem coeff_add_two_bookkeepingCollinearSeries (lx oz dl : ℝ) (P : ℕ → TrigPhasePoly)
    (n : ℕ) : PowerSeries.coeff (n + 2) (bookkeepingCollinearSeries lx oz dl P) = P (n + 2) :=
  PowerSeries.coeff_mk (n + 2) _
theorem totalDegree_bookkeepingCollinearSeries_le (lx oz dl : ℝ) {P : ℕ → TrigPhasePoly}
    (hP : ∀ n, (P n).totalDegree ≤ n + 2) (n : ℕ) :
    (PowerSeries.coeff n (bookkeepingCollinearSeries lx oz dl P)).totalDegree ≤ n + 2 := by
  rcases n with _ | _ | n
  · simpa using H0Res_totalDegree_le lx oz
  · rw [coeff_one_bookkeepingCollinearSeries]; exact (totalDegree_add _ _).trans
      (max_le ((totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans (by simp))) (hP 1))
  · simpa using hP (n + 2)
/-- Inductive extended Lie transform iterating `extExpLieStep k (χ k)` for `k = 1, ..., N`. -/
def extLieTransform (χ : ℕ → TrigPhasePoly) :
    ℕ → PowerSeries TrigPhasePoly → PowerSeries TrigPhasePoly
  | 0, H => H | N + 1, H => extExpLieStep (N + 1) (χ (N + 1)) (extLieTransform χ N H)
@[simp] theorem extLieTransform_zero (χ : ℕ → TrigPhasePoly) (H : PowerSeries TrigPhasePoly) :
    extLieTransform χ 0 H = H := by rfl
@[simp] theorem extLieTransform_succ (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (H : PowerSeries TrigPhasePoly) : extLieTransform χ (N + 1) H =
      extExpLieStep (N + 1) (χ (N + 1)) (extLieTransform χ N H) := by rfl
theorem coeff_extLieTransform_stabilize (χ : ℕ → TrigPhasePoly) {k N : ℕ} (h : k ≤ N)
    (H : PowerSeries TrigPhasePoly) : PowerSeries.coeff k (extLieTransform χ N H) =
      PowerSeries.coeff k (extLieTransform χ k H) := by
  induction N with
  | zero => exact (Nat.le_zero.mp h) ▸ rfl
  | succ N ih =>
    exact (eq_or_lt_of_le h).elim (fun e ↦ e ▸ rfl) fun hlt ↦ by
      rw [extLieTransform_succ, coeff_extExpLieStep_lt hlt, ih (by omega)]
@[simp] theorem coeff_zero_extLieTransform (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (H : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff 0 (extLieTransform χ N H) = PowerSeries.coeff 0 H := by
  rw [coeff_extLieTransform_stabilize χ (Nat.zero_le N), extLieTransform_zero]
/-- Explicit inverse of `extLieTransform χ N`. -/
def extLieInverse (χ : ℕ → TrigPhasePoly) :
    ℕ → PowerSeries TrigPhasePoly → PowerSeries TrigPhasePoly
  | 0, G => G | N + 1, G => extLieInverse χ N
    ((expLieEquiv (N + 1) (χ (N + 1))).symm (G - extShift (N + 1) (χ (N + 1))))
@[simp] theorem extLieInverse_zero (χ : ℕ → TrigPhasePoly) (G : PowerSeries TrigPhasePoly) :
    extLieInverse χ 0 G = G := by rfl
@[simp] theorem extLieInverse_succ (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (G : PowerSeries TrigPhasePoly) : extLieInverse χ (N + 1) G = extLieInverse χ N
      ((expLieEquiv (N + 1) (χ (N + 1))).symm (G - extShift (N + 1) (χ (N + 1)))) := by rfl
@[simp] theorem extLieInverse_extLieTransform (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (H : PowerSeries TrigPhasePoly) : extLieInverse χ N (extLieTransform χ N H) = H := by
  induction N with | zero => rfl | succ N ih => rw [extLieTransform_succ, extLieInverse_succ,
    extExpLieStep_def, add_sub_cancel_right, ← expLieEquiv_apply,
    (expLieEquiv _ _).symm_apply_apply, ih]
@[simp] theorem extLieTransform_extLieInverse (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (G : PowerSeries TrigPhasePoly) : extLieTransform χ N (extLieInverse χ N G) = G := by
  induction N generalizing G with | zero => rfl | succ N ih => rw [extLieInverse_succ,
    extLieTransform_succ, ih, extExpLieStep_def, ← expLieEquiv_apply,
    (expLieEquiv _ _).apply_symm_apply, sub_add_cancel]
/-- Truncation of a formal series to orders `≤ N`. -/
def truncNormalForm (N : ℕ) (K : PowerSeries TrigPhasePoly) : PowerSeries TrigPhasePoly :=
  PowerSeries.mk fun n ↦ if n ≤ N then PowerSeries.coeff n K else 0
theorem truncNormalForm_def (N : ℕ) (K : PowerSeries TrigPhasePoly) : truncNormalForm N K =
    PowerSeries.mk fun n ↦ if n ≤ N then PowerSeries.coeff n K else 0 := by rfl
@[simp] theorem coeff_truncNormalForm (N : ℕ) (K : PowerSeries TrigPhasePoly) (n : ℕ) :
    PowerSeries.coeff n (truncNormalForm N K) =
      if n ≤ N then PowerSeries.coeff n K else 0 := PowerSeries.coeff_mk n _
/-- Remainder series `R_{N+1}` extracting all orders `> N`. -/
def remainderSeries (N : ℕ) (K : PowerSeries TrigPhasePoly) : PowerSeries TrigPhasePoly :=
  PowerSeries.mk fun n ↦ if N < n then PowerSeries.coeff n K else 0
theorem remainderSeries_def (N : ℕ) (K : PowerSeries TrigPhasePoly) : remainderSeries N K =
    PowerSeries.mk fun n ↦ if N < n then PowerSeries.coeff n K else 0 := by rfl
@[simp] theorem coeff_remainderSeries (N : ℕ) (K : PowerSeries TrigPhasePoly) (n : ℕ) :
    PowerSeries.coeff n (remainderSeries N K) =
      if N < n then PowerSeries.coeff n K else 0 := PowerSeries.coeff_mk n _
theorem truncNormalForm_add_remainderSeries (N : ℕ) (K : PowerSeries TrigPhasePoly) :
    truncNormalForm N K + remainderSeries N K = K := PowerSeries.ext fun n ↦ by
  by_cases hn : n ≤ N <;> simp [hn, show ¬ N < n ↔ n ≤ N by omega]
/-- Canonical `N`-step normal-form series via `homGenerator`. -/
def nfSeries (lamx omegaz : ℝ) (H : PowerSeries TrigPhasePoly) : ℕ → PowerSeries TrigPhasePoly
  | 0 => H | k + 1 => let Hk := nfSeries lamx omegaz H k
    extExpLieStep (k + 1) (homGenerator lamx omegaz (PowerSeries.coeff (k + 1) Hk)) Hk
@[simp] theorem nfSeries_zero (lx oz : ℝ) (H : PowerSeries TrigPhasePoly) :
    nfSeries lx oz H 0 = H := by rfl
@[simp] theorem nfSeries_succ (lx oz : ℝ) (H : PowerSeries TrigPhasePoly) (k : ℕ) :
    nfSeries lx oz H (k + 1) = extExpLieStep (k + 1) (homGenerator lx oz
      (PowerSeries.coeff (k + 1) (nfSeries lx oz H k))) (nfSeries lx oz H k) := by rfl
/-- Canonical homological generating sequence `χ₁, χ₂, ...`. -/
def nfGenerator (lamx omegaz : ℝ) (H : PowerSeries TrigPhasePoly) : ℕ → TrigPhasePoly
  | 0 => 0
  | k + 1 => homGenerator lamx omegaz (PowerSeries.coeff (k + 1) (nfSeries lamx omegaz H k))
@[simp] theorem nfGenerator_zero (lx oz : ℝ) (H : PowerSeries TrigPhasePoly) :
    nfGenerator lx oz H 0 = 0 := by rfl
@[simp] theorem nfGenerator_succ (lx oz : ℝ) (H : PowerSeries TrigPhasePoly) (k : ℕ) :
    nfGenerator lx oz H (k + 1) = homGenerator lx oz
      (PowerSeries.coeff (k + 1) (nfSeries lx oz H k)) := by rfl
theorem extLieTransform_nfGenerator_eq_nfSeries (lx oz : ℝ) (H : PowerSeries TrigPhasePoly)
    (N : ℕ) : extLieTransform (nfGenerator lx oz H) N H = nfSeries lx oz H N := by
  induction N with | zero => rfl | succ N ih => simp [ih]
theorem totalDegree_nfSeries_le (lx oz : ℝ) {H : PowerSeries TrigPhasePoly}
    (hH : ∀ j, (PowerSeries.coeff j H).totalDegree ≤ j + 2) (N n : ℕ) :
    (PowerSeries.coeff n (nfSeries lx oz H N)).totalDegree ≤ n + 2 := by
  induction N generalizing n with | zero => exact hH n | succ N ih =>
    rw [nfSeries_succ]; exact totalDegree_extExpLieStep_le (Nat.succ_pos N)
      ((totalDegree_homGenerator_le _ _ _).trans (ih (N + 1))) ih n
theorem totalDegree_nfGenerator_le (lx oz : ℝ) {H : PowerSeries TrigPhasePoly}
    (hH : ∀ j, (PowerSeries.coeff j H).totalDegree ≤ j + 2) (k : ℕ) :
    (nfGenerator lx oz H k).totalDegree ≤ k + 2 :=
  Nat.casesOn k (by simp) fun k ↦ (totalDegree_homGenerator_le _ _ _).trans
    (totalDegree_nfSeries_le _ _ hH k (k + 1))
private theorem nonResonantUpTo_of_le {omegaz : ℝ} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (hnr : NonResonantUpTo omegaz D₂) : NonResonantUpTo omegaz D₁ := (nonResonantUpTo_iff _ _).mpr
  fun k m hk hle ↦ (nonResonantUpTo_iff _ _).mp hnr k m hk (hle.trans (by exact_mod_cast hD))

/-- **Proposition `\label{pro:cm}` (Center-manifold normal form)**: under `lamx ≠ 0`, degree
bounds, and `NonResonantUpTo omegaz (N + 2)`, `nfGenerator` yields `(i)`–`(iii)`, kernel
membership, `q₁ p₁` product dependence, even phase degree, and `expLieEquiv` recovery. -/
theorem pro_cm_normal_form {lamx omegaz : ℝ} (hlam : lamx ≠ 0) (N : ℕ)
    {H : PowerSeries TrigPhasePoly} (h0 : PowerSeries.coeff 0 H = H0Res lamx omegaz)
    (hdeg : ∀ n, (PowerSeries.coeff n H).totalDegree ≤ n + 2)
    (hnr : NonResonantUpTo omegaz (N + 2)) :
    let χ := nfGenerator lamx omegaz H; let K' := extLieTransform χ N H
    (∀ k, 1 ≤ k → k ≤ N → (χ k).totalDegree ≤ k + 2) ∧
      PowerSeries.coeff 0 K' = H0Res lamx omegaz ∧
      (∀ n, 1 ≤ n → n ≤ N → let Kn := PowerSeries.coeff n K'
        Kn.totalDegree ≤ n + 2 ∧ IsAngleIndependent Kn ∧ DependsOnlyOnProdQ1P1 Kn ∧
          HasResonantBalance Kn ∧ HasEvenPhaseDegree Kn ∧
          homologicalOp lamx omegaz Kn = 0 ∧ trigPoisson Kn (H0Res lamx omegaz) = 0) ∧
      extLieInverse χ N (truncNormalForm N K' + remainderSeries N K') = H := by
  intro χ K'; refine ⟨fun k _ _ ↦ totalDegree_nfGenerator_le lamx omegaz hdeg k,
    by rw [coeff_zero_extLieTransform, h0], fun n _ hnN ↦ ?_,
    by rw [truncNormalForm_add_remainderSeries, extLieInverse_extLieTransform]⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hstep : PowerSeries.coeff (m + 1) K' =
      homKernel (PowerSeries.coeff (m + 1) (nfSeries lamx omegaz H m)) := by
    rw [coeff_extLieTransform_stabilize _ hnN, extLieTransform_nfGenerator_eq_nfSeries,
      nfSeries_succ, coeff_extExpLieStep_H0Res (Nat.succ_pos m) _
      (by rw [← extLieTransform_nfGenerator_eq_nfSeries, coeff_zero_extLieTransform, h0])]
    exact sub_eq_of_eq_add (eq_homKernel_add_homologicalOp hlam (nonResonantUpTo_of_le
      (by omega : m + 1 + 2 ≤ N + 2) hnr) (totalDegree_nfSeries_le lamx omegaz hdeg m (m + 1)))
  have hAI := hstep ▸ isAngleIndependent_homKernel _
  have hHom := hstep ▸ homologicalOp_homKernel lamx omegaz _
  exact ⟨hstep ▸ (totalDegree_homKernel_le _).trans (totalDegree_nfSeries_le _ _ hdeg m _), hAI,
    hstep ▸ dependsOnlyOnProdQ1P1_homKernel _, hstep ▸ hasResonantBalance_homKernel _,
    hstep ▸ hasEvenPhaseDegree_homKernel _, hHom,
    by simpa [homologicalOp_def, (isAngleIndependent_iff_pderivAnglePoly _).mp hAI] using hHom⟩

/-- Collinear instantiation of `pro_cm_normal_form` for `0 < μ < 1` and `j : CollinearPoint`. -/
theorem pro_cm_collinear {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (j : CollinearPoint) (N : ℕ)
    {P : ℕ → TrigPhasePoly} (hP : ∀ n, (P n).totalDegree ≤ n + 2)
    (hnr : NonResonantUpTo (omegaZ (collinearCoeff j μ 2)) (N + 2)) :
    let c₂ := collinearCoeff j μ 2
    let H := bookkeepingCollinearSeries (lambdaX c₂) (omegaZ c₂) (detuning c₂) P
    let χ := nfGenerator (lambdaX c₂) (omegaZ c₂) H; let K' := extLieTransform χ N H
    PowerSeries.coeff 0 K' = H0Res (lambdaX c₂) (omegaZ c₂) ∧
      (∀ n, 1 ≤ n → n ≤ N → let Kn := PowerSeries.coeff n K'
        Kn.totalDegree ≤ n + 2 ∧ IsAngleIndependent Kn ∧ DependsOnlyOnProdQ1P1 Kn ∧
          HasResonantBalance Kn ∧ HasEvenPhaseDegree Kn ∧ homologicalOp (lambdaX c₂)
            (omegaZ c₂) Kn = 0 ∧ trigPoisson Kn (H0Res (lambdaX c₂) (omegaZ c₂)) = 0) ∧
      extLieInverse χ N (truncNormalForm N K' + remainderSeries N K') = H := by
  intro c₂ H χ K'; have h := pro_cm_normal_form
    (lambdaX_pos_of_one_lt (one_lt_collinearCoeff_two hμ₀ hμ₁ j)).ne' N
    (coeff_zero_bookkeepingCollinearSeries (lambdaX c₂) (omegaZ c₂) (detuning c₂) P)
    (totalDegree_bookkeepingCollinearSeries_le (lambdaX c₂) (omegaZ c₂) (detuning c₂) hP) hnr
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Explicit `N = 1` remainder witness: `R₂` can retain separate `q₁` (`X 0`) dependence. -/
theorem pro_cm_remainder_dep_q1_p1_witness :
    let P : ℕ → TrigPhasePoly := fun n ↦ if n = 2 then X 0 ^ 4 else 0
    let H := bookkeepingCollinearSeries 1 (1 / 5) 0 P
    let K' := extLieTransform (nfGenerator 1 (1 / 5) H) 1 H
    NonResonantUpTo (1 / 5) 3 ∧ (∀ n, (PowerSeries.coeff n H).totalDegree ≤ n + 2) ∧
      PowerSeries.coeff 2 (remainderSeries 1 K') = X 0 ^ 4 ∧
      ¬ DependsOnlyOnProdQ1P1 (PowerSeries.coeff 2 (remainderSeries 1 K')) := by
  intro P H K'
  have hnr : NonResonantUpTo (1 / 5 : ℝ) 3 := (nonResonantUpTo_iff _ _).mpr fun k m hk hle h ↦ by
    have : (-3 : ℤ) ≤ k ∧ k ≤ 3 := abs_le.mp (by exact_mod_cast hle)
    have : k + 5 * m = 0 := by exact_mod_cast (by linear_combination 5 * h : (k : ℝ) + 5 * m = 0)
    omega
  have hK'2 : PowerSeries.coeff 2 (remainderSeries 1 K') = X 0 ^ 4 := by
    simp [K', remainderSeries_def, homGenerator_def, extExpLieStep_def, extShift_def,
      coeff_expLieStep le_rfl, Finset.sum_range_succ, lieAd_apply, H, P]
  refine ⟨hnr, totalDegree_bookkeepingCollinearSeries_le 1 (1 / 5) 0 fun n ↦ by
      by_cases hn : n = 2 <;> simp [P, hn, totalDegree_X_pow],
    hK'2, fun h ↦ by
      rw [hK'2, dependsOnlyOnProdQ1P1_iff] at h
      simpa [X_pow_eq_monomial] using h (Finsupp.single 0 4) (by simp [X_pow_eq_monomial])⟩

/-! ### 2. Real `ℝ⁶` symplectomorphism, complexification bridge, and `\label{solss}` -/

private def phase3ToVec (z : PhaseSpace3) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim z.1.ofLp z.2.ofLp
private def vecToPhase3 (ξ : Fin 3 ⊕ Fin 3 → ℝ) : PhaseSpace3 :=
  (WithLp.toLp 2 (ξ ∘ Sum.inl), WithLp.toLp 2 (ξ ∘ Sum.inr))
private theorem phase3ToVec_vecToPhase3 (ξ) : phase3ToVec (vecToPhase3 ξ) = ξ :=
  funext fun | .inl _ | .inr _ => rfl
private theorem stdSymplecticForm_eq_dotProduct_J (u v : PhaseSpace3) :
    (TauCeti.stdSymplecticForm (V := V3)) u v =
      -(phase3ToVec u ⬝ᵥ (Matrix.J (Fin 3) ℝ *ᵥ phase3ToVec v)) := by
  rw [TauCeti.stdSymplecticForm_apply, v3_inner, v3_inner]
  simp [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_three,
    phase3ToVec]; ring

/-- Bundled `ℝ`-linear equivalence lifting `spatialDiagMatrix c₂` (`Sp(6, ℝ)` for `1 < c₂`). -/
def spatialDiagEquiv (c₂ : ℝ) (hc₂ : 1 < c₂) : PhaseSpace3 ≃ₗ[ℝ] PhaseSpace3 :=
  let hdet := SymplecticGroup.symplectic_det (spatialDiagMatrix_mem_symplecticGroup hc₂)
  { toFun := fun z ↦ vecToPhase3 (spatialDiagMatrix c₂ *ᵥ phase3ToVec z)
    invFun := fun z ↦ vecToPhase3 ((spatialDiagMatrix c₂)⁻¹ *ᵥ phase3ToVec z)
    map_add' := fun u v ↦ by rw [show phase3ToVec (u + v) = phase3ToVec u + phase3ToVec v from
      funext fun | .inl _ | .inr _ => rfl, Matrix.mulVec_add]; ext i <;> rfl
    map_smul' := fun r u ↦ by rw [show phase3ToVec (r • u) = r • phase3ToVec u from
      funext fun | .inl _ | .inr _ => rfl, Matrix.mulVec_smul, RingHom.id_apply]; ext i <;> rfl
    left_inv := fun z ↦ by dsimp only; rw [phase3ToVec_vecToPhase3, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]; ext i <;> rfl
    right_inv := fun z ↦ by dsimp only; rw [phase3ToVec_vecToPhase3, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]; ext i <;> rfl }
theorem spatialDiagEquiv_def (c₂ : ℝ) (hc₂ : 1 < c₂) :
    (spatialDiagEquiv c₂ hc₂ : PhaseSpace3 → PhaseSpace3) = fun z ↦
      (WithLp.toLp 2 ((spatialDiagMatrix c₂ *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl),
        WithLp.toLp 2 ((spatialDiagMatrix c₂ *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr)) := by rfl
@[simp] theorem spatialDiagEquiv_apply (c₂ : ℝ) (hc₂ : 1 < c₂) (z : PhaseSpace3) :
    spatialDiagEquiv c₂ hc₂ z =
      (WithLp.toLp 2 ((spatialDiagMatrix c₂ *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl),
        WithLp.toLp 2 ((spatialDiagMatrix c₂ *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr)) := by rfl
@[simp] theorem spatialDiagEquiv_symm_apply (c₂ : ℝ) (hc₂ : 1 < c₂) (z : PhaseSpace3) :
    (spatialDiagEquiv c₂ hc₂).symm z =
      (WithLp.toLp 2 (((spatialDiagMatrix c₂)⁻¹ *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl),
        WithLp.toLp 2 (((spatialDiagMatrix c₂)⁻¹ *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr)) := by
  rfl
theorem spatialDiagMatrix_inv_eq_J_conj {c₂ : ℝ} (hc₂ : 1 < c₂) : (spatialDiagMatrix c₂)⁻¹ =
    (-Matrix.J (Fin 3) ℝ) * (spatialDiagMatrix c₂)ᵀ * Matrix.J (Fin 3) ℝ :=
  SymplecticGroup.inv_eq_symplectic_inv _ (spatialDiagMatrix_mem_symplecticGroup hc₂)

/-- `spatialDiagEquiv c₂ hc₂` is a symplectomorphism of `(PhaseSpace3, stdSymplecticForm)`. -/
theorem spatialDiagEquiv_isSymplectomorphism {c₂ : ℝ} (hc₂ : 1 < c₂) :
    TauCeti.SymplecticForm.IsSymplectomorphism (TauCeti.stdSymplecticForm (V := V3))
      (TauCeti.stdSymplecticForm (V := V3)) (spatialDiagEquiv c₂ hc₂) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]; intro u v
  have hp (z) : phase3ToVec (spatialDiagEquiv c₂ hc₂ z) = spatialDiagMatrix c₂ *ᵥ phase3ToVec z :=
    phase3ToVec_vecToPhase3 _
  rw [stdSymplecticForm_eq_dotProduct_J, stdSymplecticForm_eq_dotProduct_J, hp, hp, neg_inj,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mul_assoc,
    SymplecticGroup.mem_iff'.mp (spatialDiagMatrix_mem_symplecticGroup hc₂),
    ← Matrix.dotProduct_mulVec]
theorem quadHamiltonian0_comp_spatialDiagEquiv {c₂ : ℝ} (hc₂ : 1 < c₂) (qtilde ptilde : V3) :
    quadHamiltonian0 c₂ (spatialDiagEquiv c₂ hc₂ (qtilde, ptilde)).1
        (spatialDiagEquiv c₂ hc₂ (qtilde, ptilde)).2 =
      lambdaX c₂ * qtilde 0 * ptilde 0 + (omegaY c₂ / 2) * (qtilde 1 ^ 2 + ptilde 1 ^ 2) +
        (omegaZ c₂ / 2) * (qtilde 2 ^ 2 + ptilde 2 ^ 2) := by
  simpa [spatialDiagEquiv_apply] using quadHamiltonian0_comp_spatialDiagMatrix hc₂ qtilde ptilde

/-- Embed real normal-form coordinates `(q̃, p̃) ∈ V3 × V3` into `Fin 6 → ℂ`. -/
def complexOfReal (q p : V3) (i : Fin 6) : ℂ := match i with
  | 0 => q 0 | 1 => q 1 | 2 => q 2 | 3 => p 0 | 4 => p 1 | 5 => p 2
theorem complexOfReal_def : complexOfReal = fun q p : V3 ↦ fun i : Fin 6 ↦ match i with
    | 0 => q 0 | 1 => q 1 | 2 => q 2 | 3 => p 0 | 4 => p 1 | 5 => p 2 := by rfl
@[simp] theorem complexOfReal_apply (q p : V3) (i : Fin 6) : complexOfReal q p i = match i with
    | 0 => q 0 | 1 => q 1 | 2 => q 2 | 3 => p 0 | 4 => p 1 | 5 => p 2 := by rfl
theorem uncomplexifyVec_complexOfReal_reality (q p : V3) :
    let w := uncomplexifyVec (complexOfReal q p)
    w 0 = q 0 ∧ w 3 = p 0 ∧ w 4 = -Complex.I * star (w 1) ∧ w 5 = -Complex.I * star (w 2) := by
  intro w; refine ⟨by simp [w], by simp [w], ?_, ?_⟩ <;>
  · simp [w, uncomplexifyVec_apply]; ring_nf; simp [Complex.I_sq]
theorem complexToLocalPhase_uncomplexifyVec_complexOfReal {c₂ : ℝ} (hc₂ : 1 < c₂) (q p : V3) :
    let ξ := complexToLocalPhase c₂ (uncomplexifyVec (complexOfReal q p))
    let z := spatialDiagEquiv c₂ hc₂ (q, p)
    (∀ i : Fin 3, ξ (Sum.inl i) = (z.1 i : ℂ)) ∧ (∀ i : Fin 3, ξ (Sum.inr i) = (z.2 i : ℂ)) := by
  intro ξ z; have hξ (j) : ξ j = ((spatialDiagMatrix c₂ *ᵥ phase3ToVec (q, p)) j : ℂ) := by
    simp only [ξ, complexToLocalPhase_apply, complexifyVec_uncomplexifyVec, Matrix.mulVec,
      dotProduct]; push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with k | k <;> fin_cases k <;> simp [phase3ToVec]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simpa [z, spatialDiagEquiv_apply, phase3ToVec] using hξ _
theorem diagQuadHamiltonianComplex_resonant_split_ofReal {c₂ : ℝ} (hc₂ : 1 < c₂) (q p : V3) :
    let w := uncomplexifyVec (complexOfReal q p)
    (lambdaX c₂ : ℂ) * w 0 * w 3 + Complex.I * omegaZ c₂ * (w 1 * w 4 + w 2 * w 5) +
        Complex.I * detuning c₂ * w 1 * w 4 =
      ((quadHamiltonian0 c₂ (spatialDiagEquiv c₂ hc₂ (q, p)).1
          (spatialDiagEquiv c₂ hc₂ (q, p)).2 : ℝ) : ℂ) := by
  intro w; rw [← diagQuadHamiltonianComplex_resonant_split, complexifyVec_uncomplexifyVec,
    diagQuadHamiltonianComplex_apply, quadHamiltonian0_comp_spatialDiagEquiv hc₂]
  simp only [complexOfReal_apply]; push_cast; ring
theorem stdComplexSymplecticForm_uncomplexifyVec_complexOfReal {c₂ : ℝ} (hc₂ : 1 < c₂)
    (u v : PhaseSpace3) :
    stdComplexSymplecticForm (uncomplexifyVec (complexOfReal u.1 u.2))
        (uncomplexifyVec (complexOfReal v.1 v.2)) =
      ((TauCeti.stdSymplecticForm (V := V3) (spatialDiagEquiv c₂ hc₂ u)
          (spatialDiagEquiv c₂ hc₂ v) : ℝ) : ℂ) := by
  rw [(TauCeti.SymplecticForm.isSymplectomorphism_iff.mp
      (spatialDiagEquiv_isSymplectomorphism hc₂)) u v, ← stdComplexSymplecticForm_complexifyVec,
    complexifyVec_uncomplexifyVec, complexifyVec_uncomplexifyVec, stdComplexSymplecticForm_apply,
    TauCeti.stdSymplecticForm_apply, v3_inner, v3_inner]
  simp only [complexOfReal_apply]; push_cast; ring

/-- Coordinate inversion instantiated at `χ = nfGenerator lx oz H`. -/
theorem solss_nfGenerator_coeffs (lx oz : ℝ) (H : PowerSeries TrigPhasePoly) (N : ℕ)
    (W : TrigPhasePoly) : let χ := nfGenerator lx oz H
    PowerSeries.coeff 0 (lieSeriesTransform χ N (PowerSeries.C W)) = W ∧
      (1 ≤ N → PowerSeries.coeff 1 (lieSeriesTransform χ N (PowerSeries.C W)) =
        trigPoisson W (χ 1)) ∧
      (2 ≤ N → PowerSeries.coeff 2 (lieSeriesTransform χ N (PowerSeries.C W)) =
        trigPoisson W (χ 2) + (1 / 2 : ℂ) • trigPoisson (trigPoisson W (χ 1)) (χ 1)) ∧
      (∀ k, 1 ≤ k → k ≤ N → PowerSeries.coeff k (lieSeriesTransform χ N (PowerSeries.C W)) =
        trigPoisson W (χ k) + lieGamma χ W k) :=
  ⟨solss_coeff_zero _ N W, fun h ↦ solss_coeff_one _ h W,
    fun h ↦ solss_coeff_two _ h W, fun _ hk hN ↦ solss_coeff_succ _ hk hN W⟩
theorem isAngleIndependent_trigPoisson {F G : TrigPhasePoly} (hF : IsAngleIndependent F)
    (hG : IsAngleIndependent G) : IsAngleIndependent (trigPoisson F G) := by
  rw [isAngleIndependent_iff_pderivAnglePoly] at hF hG ⊢
  simp [pderivAnglePoly_trigPoisson, hF, hG]
theorem isAngleIndependent_iterLieAd {χ F : TrigPhasePoly} (hχ : IsAngleIndependent χ)
    (hF : IsAngleIndependent F) (r : ℕ) : IsAngleIndependent (iterLieAd χ r F) := by
  induction r with | zero => simpa using hF | succ r ih =>
    rw [iterLieAd_succ, lieAd_apply]; exact isAngleIndependent_trigPoisson ih hχ
theorem isAngleIndependent_expLieStep {k : ℕ} {χk : TrigPhasePoly} (hχ : IsAngleIndependent χk)
    {f : PowerSeries TrigPhasePoly} (hf : ∀ n, IsAngleIndependent (PowerSeries.coeff n f))
    (n : ℕ) : IsAngleIndependent (PowerSeries.coeff n (expLieStep k χk f)) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using hf n
  · simp only [coeff_expLieStep (Nat.one_le_iff_ne_zero.mpr hk0),
      isAngleIndependent_iff_pderivAnglePoly, map_sum, Derivation.map_smul]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [(isAngleIndependent_iff_pderivAnglePoly _).mp
      (isAngleIndependent_iterLieAd hχ (hf _) r)]
theorem isAngleIndependent_lieSeriesTransform {χ : ℕ → TrigPhasePoly} {N : ℕ}
    (hχ : ∀ j, 1 ≤ j → j ≤ N → IsAngleIndependent (χ j)) {W : TrigPhasePoly}
    (hW : IsAngleIndependent W) (n : ℕ) :
    IsAngleIndependent (PowerSeries.coeff n (lieSeriesTransform χ N (PowerSeries.C W))) := by
  induction N generalizing n with
  | zero => rw [lieSeriesTransform_zero]; cases n with
    | zero => simpa using hW | succ => simp [isAngleIndependent_iff]
  | succ N ih =>
    rw [lieSeriesTransform_succ]; exact isAngleIndependent_expLieStep
      (hχ (N + 1) (Nat.succ_pos N) le_rfl) (ih fun j hj1 hjN ↦ hχ j hj1 (by omega)) n
theorem isAngleIndependent_homGenerator (lamx omegaz : ℝ) {F : TrigPhasePoly}
    (hF : IsAngleIndependent F) : IsAngleIndependent (homGenerator lamx omegaz F) := by
  rw [isAngleIndependent_iff] at hF ⊢; intro α m hm; rw [coeff_coeff_homGenerator]
  split_ifs <;> simp [hF α m hm]
theorem extExpLieStep_eq_expLieStep_of_isAngleIndependent {k : ℕ} {χk : TrigPhasePoly}
    (hχ : IsAngleIndependent χk) (H : PowerSeries TrigPhasePoly) :
    extExpLieStep k χk H = expLieStep k χk H := by
  have hp := (isAngleIndependent_iff_pderivAnglePoly χk).mp hχ
  rw [extExpLieStep_def, show extShift k χk = 0 by
    rw [extShift_def]; split_ifs <;> [rfl; exact PowerSeries.ext fun _ ↦ by simp [hp]],
    add_zero]

/-- Zero-eccentricity invariance of `\label{solss}`: all `χ_k` and `w_k` remain `f`-free. -/
theorem solss_ecc_zero_isAngleIndependent (lamx omegaz : ℝ) {H : PowerSeries TrigPhasePoly}
    (hH : ∀ n, IsAngleIndependent (PowerSeries.coeff n H)) (N : ℕ) :
    (∀ k, IsAngleIndependent (nfGenerator lamx omegaz H k)) ∧
      (∀ W, IsAngleIndependent W → ∀ n, IsAngleIndependent (PowerSeries.coeff n
        (lieSeriesTransform (nfGenerator lamx omegaz H) N (PowerSeries.C W)))) := by
  have hser : ∀ m n, IsAngleIndependent (PowerSeries.coeff n (nfSeries lamx omegaz H m)) := by
    intro m; induction m with | zero => exact hH | succ m ih =>
      intro n; have hg := isAngleIndependent_homGenerator lamx omegaz (ih (m + 1))
      rw [nfSeries_succ, extExpLieStep_eq_expLieStep_of_isAngleIndependent hg]
      exact isAngleIndependent_expLieStep hg ih n
  have hgen : ∀ k, IsAngleIndependent (nfGenerator lamx omegaz H k) := fun
    | 0 => by simp [isAngleIndependent_iff]
    | k + 1 => isAngleIndependent_homGenerator _ _ (hser k (k + 1))
  exact ⟨hgen, fun W hW n ↦ isAngleIndependent_lieSeriesTransform (fun j _ _ ↦ hgen j) hW n⟩
theorem pderivAnglePoly_solss_coeff_one {χ : ℕ → TrigPhasePoly} {N : ℕ} (hN : 1 ≤ N)
    {W : TrigPhasePoly} (hW : IsAngleIndependent W) :
    pderivAnglePoly (PowerSeries.coeff 1 (lieSeriesTransform χ N (PowerSeries.C W))) =
      trigPoisson W (pderivAnglePoly (χ 1)) := by
  rw [solss_coeff_one χ hN W, pderivAnglePoly_trigPoisson,
    (isAngleIndependent_iff_pderivAnglePoly W).mp hW, map_zero, LinearMap.zero_apply, zero_add]

/-- Nonzero-eccentricity `f`-dependence witness (`lines 729–733`): `χ₁` and `w₁` acquire `f`. -/
theorem solss_ecc_ne_zero_dep_f_witness (lamx omegaz del : ℝ) {e : ℝ} (he : e ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    let P : ℕ → TrigPhasePoly := fun n ↦ if n = 1 then C ((e : ℂ) • cosF) * (X 2 * X 5) else 0
    let H := bookkeepingCollinearSeries lamx omegaz del P; let χ := nfGenerator lamx omegaz H
    ¬ IsAngleIndependent (χ 1) ∧ ¬ IsAngleIndependent
      (PowerSeries.coeff 1 (lieSeriesTransform χ N (PowerSeries.C (X 2)))) := by
  intro P H χ; let α₂₅ : Fin 6 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 5 1
  have hH : ((PowerSeries.coeff 1 H).coeff α₂₅).coeff 1 = (e : ℂ) / 2 := by
    have h14 : (Finsupp.single (1 : Fin 6) 1 + Finsupp.single 4 1) ≠ α₂₅ := fun h ↦ by
      have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 1) h; simp [α₂₅] at this
    rw [show PowerSeries.coeff 1 H = (Complex.I * (del : ℂ)) • monomial
        (Finsupp.single 1 1 + Finsupp.single 4 1) 1 + monomial α₂₅ ((e : ℂ) • cosF) by
      simp [H, P, X, monomial_mul_monomial, α₂₅, C_mul_monomial]]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_monomial, coeff_monomial, h14,
      ↓reduceIte, zero_add, cosF_def, AddMonoidAlgebra.coeff_smul, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single]; norm_num; ring
  have hχ1 : ((χ 1).coeff α₂₅).coeff 1 = ((e : ℂ) / 2) / Complex.I := by
    simp [χ, coeff_coeff_homGenerator, hH, homEig_def, α₂₅]
  have hne0 : ((e : ℂ) / 2) / Complex.I ≠ 0 := by simp [he, Complex.I_ne_zero]
  refine ⟨fun h ↦ hne0 (hχ1 ▸ (isAngleIndependent_iff _).mp h α₂₅ 1 (by decide)), fun h ↦ ?_⟩
  rw [solss_coeff_one χ hN (X 2), show (X (2 : Fin 6) : TrigPhasePoly) =
      X ⟨(2 : Fin 3).val, by decide⟩ from rfl,
    trigPoisson_X_q_left (2 : Fin 3) (χ 1), isAngleIndependent_iff] at h
  exact hne0 (by simpa [hχ1, coeff_pderiv, α₂₅] using h (Finsupp.single 2 1) 1 (by decide))

/-! ### 3. Genuine ERTBP non-resonance counterexamples (`L₂` `3/2`, `L₁` `5/2`) -/

private theorem kernel_obstruction_of_eig_zero {lamx omegaz : ℝ} {F : TrigPhasePoly}
    (α : Fin 6 →₀ ℕ) {m : ℤ} (hm : m ≠ 0) (hF : ((F.coeff α).coeff m) ≠ 0)
    (heig : homEig lamx omegaz α m = 0) : homologicalOp lamx omegaz F = 0 →
      ¬ IsAngleIndependent F ∧ ¬ HasResonantBalance F ∧ F ≠ homKernel F ∧
        ∀ K χ : TrigPhasePoly, F = K + homologicalOp lamx omegaz χ → ¬ IsAngleIndependent K := by
  intro _; have hc_hom (G : TrigPhasePoly) : ((homologicalOp lamx omegaz G).coeff α).coeff m =
      ((G.coeff α).coeff m) * homEig lamx omegaz α m := by
    induction G using MvPolynomial.induction_on' with
    | add _ _ h₁ h₂ => simp [h₁, h₂, add_mul]
    | monomial β b => induction b using LaurentPolynomial.induction_on' with
      | add _ _ hb₁ hb₂ => simp [hb₁, hb₂, add_mul]
      | C_mul_T n c =>
        rw [homologicalOp_monomial_C_T]; simp only [coeff_monomial]; split_ifs with hβα
        · subst hβα; simp only [← LaurentPolynomial.single_eq_C_mul_T,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp_all
        · simp
  refine ⟨fun hAI ↦ hF ((isAngleIndependent_iff _).mp hAI α m hm), fun hbal ↦ ?_,
    fun hEq ↦ hF ((isAngleIndependent_iff _).mp (hEq ▸ isAngleIndependent_homKernel F) α m hm),
    fun K χ hsplit hK ↦ ?_⟩
  · have hdiff := (hasResonantBalance_iff _).mp hbal α
      (mem_support_iff.mpr fun h0 ↦ hF (by simp [h0]))
    have him : omegaz * ((α 1 : ℝ) - α 4 + α 2 - α 5) + m = 0 := by
      simpa [homEig_def] using congrArg Complex.im heig
    rw [show (α 1 : ℝ) - α 4 + α 2 - α 5 = 0 by exact_mod_cast (by omega :
      (α 1 : ℤ) - α 4 + α 2 - α 5 = 0), mul_zero, zero_add] at him
    exact hm (by exact_mod_cast him)
  · have hc := congrArg (fun p : TrigPhasePoly ↦ (p.coeff α).coeff m) hsplit
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, (isAngleIndependent_iff _).mp hK α m hm, hc_hom χ, heig,
      mul_zero, zero_add] at hc; exact hF hc
private theorem resonant_half_int_kernel_witness {lamx omegaz : ℝ} (m : ℤ)
    (hoz : (2 : ℝ) * omegaz + (m : ℝ) = 0) (hm : m ≠ 0) :
    let F : TrigPhasePoly := C (LaurentPolynomial.T m) * X 1 ^ 2
    ¬ NonResonantUpTo omegaz 2 ∧ F.totalDegree ≤ 2 ∧ homologicalOp lamx omegaz F = 0 ∧
      ¬ IsAngleIndependent F ∧ ¬ HasResonantBalance F ∧ F ≠ homKernel F ∧
      ∀ K χ : TrigPhasePoly, F = K + homologicalOp lamx omegaz χ → ¬ IsAngleIndependent K := by
  intro F; let α : Fin 6 →₀ ℕ := Finsupp.single 1 2
  have hF : F = monomial α (LaurentPolynomial.C 1 * LaurentPolynomial.T m) := by
    simp only [F, α]; rw [X_pow_eq_monomial, C_mul_monomial, mul_one, map_one, one_mul]
  have heig : homEig lamx omegaz α m = 0 := by
    simp only [homEig_def, α, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_ofNat, sub_self, mul_zero, sub_zero, add_zero, zero_add]
    linear_combination Complex.I * (by exact_mod_cast hoz : (2 : ℂ) * omegaz + m = 0)
  have hker : homologicalOp lamx omegaz F = 0 := by
    rw [hF, homologicalOp_monomial_C_T]; simp [heig]
  have hcoeff : ((F.coeff α).coeff m) ≠ 0 := by simp [hF]
  refine ⟨fun h ↦ (nonResonantUpTo_iff omegaz 2).mp h 2 m (by decide) (by norm_num)
      (by exact_mod_cast hoz), hF ▸ (totalDegree_monomial_le _ _).trans (by simp [α]),
    hker, kernel_obstruction_of_eig_zero α hm hcoeff heig hker⟩

/-- Genuine ERTBP non-resonance counterexample at `L₂` (`ω_z = 3 / 2`). -/
theorem ertbp_L₂_resonant_counterexample :
    ∃ μ ∈ Set.Ioo (0 : ℝ) (1 / 2), let c₂ := collinearCoeff .L₂ μ 2
      let F : TrigPhasePoly := C (LaurentPolynomial.T (-3)) * X 1 ^ 2
      omegaZ c₂ = 3 / 2 ∧ ¬ NonResonantUpTo (omegaZ c₂) 2 ∧ F.totalDegree ≤ 2 ∧
      homologicalOp (lambdaX c₂) (omegaZ c₂) F = 0 ∧ ¬ IsAngleIndependent F ∧
      ¬ HasResonantBalance F ∧ F ≠ homKernel F ∧
      ∀ K χ : TrigPhasePoly,
        F = K + homologicalOp (lambdaX c₂) (omegaZ c₂) χ → ¬ IsAngleIndependent K := by
  obtain ⟨μ, hμ, hc₂⟩ := exists_mu_collinearCoeff_L₂_eq_nine_fourths
  have hoz : omegaZ (collinearCoeff .L₂ μ 2) = 3 / 2 := by
    rw [omegaZ_apply, hc₂, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨μ, hμ, hoz, resonant_half_int_kernel_witness (-3) (by rw [hoz]; norm_num) (by decide)⟩

/-- Genuine ERTBP non-resonance counterexample at `L₁` (`ω_z = 5 / 2`). -/
theorem ertbp_L₁_resonant_counterexample :
    ∃ μ ∈ Set.Ioo (0 : ℝ) (1 / 2), let c₂ := collinearCoeff .L₁ μ 2
      let F : TrigPhasePoly := C (LaurentPolynomial.T (-5)) * X 1 ^ 2
      omegaZ c₂ = 5 / 2 ∧ ¬ NonResonantUpTo (omegaZ c₂) 2 ∧ F.totalDegree ≤ 2 ∧
      homologicalOp (lambdaX c₂) (omegaZ c₂) F = 0 ∧ ¬ IsAngleIndependent F ∧
      ¬ HasResonantBalance F ∧ F ≠ homKernel F ∧
      ∀ K χ : TrigPhasePoly,
        F = K + homologicalOp (lambdaX c₂) (omegaZ c₂) χ → ¬ IsAngleIndependent K := by
  obtain ⟨μ, hμ, hc₂⟩ := exists_mu_collinearCoeff_L₁_eq_twentyfive_fourths
  have hoz : omegaZ (collinearCoeff .L₁ μ 2) = 5 / 2 := by rw [omegaZ_apply, hc₂,
    show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨μ, hμ, hoz, resonant_half_int_kernel_witness (-5) (by rw [hoz]; norm_num) (by decide)⟩

/-! ### 4. Center-manifold reduction (`cmRestrict`), and `cmK2` -/

theorem trigPoisson_q1p1_of_dependsOnlyOnProdQ1P1 {K : TrigPhasePoly}
    (hK : DependsOnlyOnProdQ1P1 K) : trigPoisson K (X 0 * X 3) = 0 :=
  (trigPoisson_X0_X3_eq_zero_iff K).mpr hK

/-- Center-manifold algebraic restriction sending `(q₁, p₁) ↦ 0`. -/
def cmRestrict :
    TrigPhasePoly →ₐ[LaurentPolynomial ℂ] MvPolynomial (Fin 4) (LaurentPolynomial ℂ) :=
  aeval ![0, X 0, X 1, 0, X 2, X 3]
theorem cmRestrict_def :
    cmRestrict = aeval (R := LaurentPolynomial ℂ) ![0, X 0, X 1, 0, X 2, X 3] := by rfl
@[simp] theorem cmRestrict_X (i : Fin 6) : cmRestrict (X i) =
    (![0, X 0, X 1, 0, X 2, X 3] : Fin 6 → MvPolynomial (Fin 4) (LaurentPolynomial ℂ)) i :=
  aeval_X _ i
theorem cmRestrict_monomial (α : Fin 6 →₀ ℕ) (a : LaurentPolynomial ℂ) :
    cmRestrict (monomial α a) =
      if α 0 = 0 ∧ α 3 = 0 then C a * X 0 ^ α 1 * X 1 ^ α 2 * X 2 ^ α 4 * X 3 ^ α 5 else 0 := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp), map_prod, Fin.prod_univ_six]
  simp only [map_pow, cmRestrict_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h0 : α 0 = 0 <;> by_cases h3 : α 3 = 0 <;> simp [h0, h3, zero_pow]; ring
theorem cmRestrict_dependsOnlyOnProdQ1P1 {K : TrigPhasePoly} (hK : DependsOnlyOnProdQ1P1 K) :
    cmRestrict K = ∑ α ∈ K.support with α 0 = 0,
      C (K.coeff α) * X 0 ^ α 1 * X 1 ^ α 2 * X 2 ^ α 4 * X 3 ^ α 5 := by
  rw [dependsOnlyOnProdQ1P1_iff] at hK; conv_lhs => rw [K.as_sum, map_sum]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [cmRestrict_monomial]; by_cases h0 : α 0 = 0 <;> simp [h0, (hK α hα) ▸ h0]
theorem homogeneousComponent_eq_zero_of_hasEvenPhaseDegree {F : TrigPhasePoly}
    (hF : HasEvenPhaseDegree F) {d : ℕ} (hd : Odd d) :
    MvPolynomial.homogeneousComponent d F = 0 := by
  rw [hasEvenPhaseDegree_iff] at hF
  refine MvPolynomial.homogeneousComponent_eq_zero' d F fun α hα hdeg ↦ by
    rw [show α.degree = ∑ i : Fin 6, α i from Finset.sum_subset (Finset.subset_univ _)
      fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi] at hdeg
    exact Nat.not_even_iff_odd.mpr hd (hdeg ▸ hF α hα)

/-- Odd-degree cancellation. -/
theorem eq_zero_of_homologicalOp_eq_zero_of_isHomogeneous_odd {lamx omegaz : ℝ}
    (hlam : lamx ≠ 0) {F : TrigPhasePoly} (hnr : NonResonantUpTo omegaz F.totalDegree)
    (hker : homologicalOp lamx omegaz F = 0) {d : ℕ} (hhom : F.IsHomogeneous d) (hd : Odd d) :
    F = 0 :=
  MvPolynomial.homogeneousComponent_eq_self hhom ▸
    homogeneousComponent_eq_zero_of_hasEvenPhaseDegree
      (((homologicalOp_eq_zero_iff_eq_homKernel hlam hnr le_rfl).mp hker) ▸
        hasEvenPhaseDegree_homKernel F) hd

/-- Strictly even-degree decomposition. -/
theorem even_homogeneous_sum_of_hasEvenPhaseDegree {F : TrigPhasePoly}
    (hF : HasEvenPhaseDegree F) : F = ∑ k ∈ Finset.range (F.totalDegree / 2 + 1),
      MvPolynomial.homogeneousComponent (2 * k) F := by
  have hodd0 : (∑ d ∈ (Finset.range (F.totalDegree + 1)).filter (fun d ↦ ¬ Even d),
      MvPolynomial.homogeneousComponent d F) = 0 := Finset.sum_eq_zero fun d hd ↦
    homogeneousComponent_eq_zero_of_hasEvenPhaseDegree hF
      (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hd).2)
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent F,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (F.totalDegree + 1)) Even _,
    hodd0, add_zero]
  symm; refine Finset.sum_bij (fun k _ ↦ 2 * k)
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), even_two_mul k⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun d hd ↦ by obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hd).2; exact ⟨k, Finset.mem_range.mpr
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; omega), two_mul k⟩)
    fun _ _ ↦ rfl

/-- Action-angle coordinate transformation `\label{QP}` (`E_HALO_v15_C.tex`, lines 640–647). -/
def qpToComplex (Jx Jy Jz θx θy θz : ℝ) (i : Fin 6) : ℂ := match i with
  | 0 => Real.sqrt Jx * Complex.exp θx | 3 => Real.sqrt Jx * Complex.exp (-θx)
  | 1 => Real.sqrt Jy * (Real.sin θy - Complex.I * Real.cos θy)
  | 2 => Real.sqrt Jz * (Real.sin θz - Complex.I * Real.cos θz)
  | 4 => Real.sqrt Jy * (Real.cos θy - Complex.I * Real.sin θy)
  | 5 => Real.sqrt Jz * (Real.cos θz - Complex.I * Real.sin θz)
theorem qpToComplex_def : qpToComplex = fun Jx Jy Jz θx θy θz : ℝ ↦ fun i : Fin 6 ↦ match i with
    | 0 => Real.sqrt Jx * Complex.exp θx | 3 => Real.sqrt Jx * Complex.exp (-θx)
    | 1 => Real.sqrt Jy * (Real.sin θy - Complex.I * Real.cos θy)
    | 2 => Real.sqrt Jz * (Real.sin θz - Complex.I * Real.cos θz)
    | 4 => Real.sqrt Jy * (Real.cos θy - Complex.I * Real.sin θy)
    | 5 => Real.sqrt Jz * (Real.cos θz - Complex.I * Real.sin θz) := by rfl
@[simp] theorem qpToComplex_apply (Jx Jy Jz θx θy θz : ℝ) (i : Fin 6) :
    qpToComplex Jx Jy Jz θx θy θz i = match i with
      | 0 => Real.sqrt Jx * Complex.exp θx | 3 => Real.sqrt Jx * Complex.exp (-θx)
      | 1 => Real.sqrt Jy * (Real.sin θy - Complex.I * Real.cos θy)
      | 2 => Real.sqrt Jz * (Real.sin θz - Complex.I * Real.cos θz)
      | 4 => Real.sqrt Jy * (Real.cos θy - Complex.I * Real.sin θy)
      | 5 => Real.sqrt Jz * (Real.cos θz - Complex.I * Real.sin θz) := by rfl
theorem qpToComplex_eq_exp (Jx Jy Jz θx θy θz : ℝ) :
    qpToComplex Jx Jy Jz θx θy θz 1 = -Complex.I * Real.sqrt Jy * Complex.exp (Complex.I * θy) ∧
      qpToComplex Jx Jy Jz θx θy θz 2 = -Complex.I * Real.sqrt Jz * Complex.exp (Complex.I * θz) ∧
      qpToComplex Jx Jy Jz θx θy θz 4 = Real.sqrt Jy * Complex.exp (-(Complex.I * θy)) ∧
      qpToComplex Jx Jy Jz θx θy θz 5 = Real.sqrt Jz * Complex.exp (-(Complex.I * θz)) := by
  have hp (θ : ℝ) : Complex.exp (Complex.I * θ) = Real.cos θ + Complex.I * Real.sin θ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hn (θ : ℝ) : Complex.exp (-(Complex.I * θ)) = Real.cos θ - Complex.I * Real.sin θ := by
    rw [sub_eq_add_neg]; simpa [Real.cos_neg, Real.sin_neg, mul_neg, neg_mul] using hp (-θ)
  refine ⟨?_, ?_, by simp only [qpToComplex_apply, hn], by simp only [qpToComplex_apply, hn]⟩ <;>
    · simp only [qpToComplex_apply, hp]; ring_nf; simp only [Complex.I_sq]; ring
private theorem sqrt_mul_exp_cancel {J : ℝ} (hJ : 0 ≤ J) (z : ℂ) :
    ((Real.sqrt J : ℂ) * Complex.exp z) * ((Real.sqrt J : ℂ) * Complex.exp (-z)) = (J : ℂ) := by
  rw [show ((Real.sqrt J : ℂ) * Complex.exp z) * ((Real.sqrt J : ℂ) * Complex.exp (-z)) =
      ((Real.sqrt J ^ 2 : ℝ) : ℂ) * (Complex.exp z * Complex.exp (-z)) by push_cast; ring,
    Real.sq_sqrt hJ, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
theorem qpToComplex_mul_Q1_P1 {Jx : ℝ} (hJx : 0 ≤ Jx) (Jy Jz θx θy θz : ℝ) :
    qpToComplex Jx Jy Jz θx θy θz 0 * qpToComplex Jx Jy Jz θx θy θz 3 = (Jx : ℂ) := by
  simpa only [qpToComplex_apply] using sqrt_mul_exp_cancel hJx (θx : ℂ)
theorem qpToComplex_mul_Q2_P2 {Jy : ℝ} (hJy : 0 ≤ Jy) (Jx Jz θx θy θz : ℝ) :
    qpToComplex Jx Jy Jz θx θy θz 1 * qpToComplex Jx Jy Jz θx θy θz 4 =
      -Complex.I * (Jy : ℂ) := by
  have h := qpToComplex_eq_exp Jx Jy Jz θx θy θz
  rw [h.1, h.2.2.1, mul_assoc (-Complex.I), mul_assoc (-Complex.I), sqrt_mul_exp_cancel hJy]
theorem qpToComplex_mul_Q3_P3 {Jz : ℝ} (hJz : 0 ≤ Jz) (Jx Jy θx θy θz : ℝ) :
    qpToComplex Jx Jy Jz θx θy θz 2 * qpToComplex Jx Jy Jz θx θy θz 5 =
      -Complex.I * (Jz : ℂ) := by
  have h := qpToComplex_eq_exp Jx Jy Jz θx θy θz
  rw [h.2.1, h.2.2.2, mul_assoc (-Complex.I), mul_assoc (-Complex.I), sqrt_mul_exp_cancel hJz]
theorem complexifyVec_qpToComplex (Jx Jy Jz θx θy θz : ℝ) :
    let zt := complexifyVec (qpToComplex Jx Jy Jz θx θy θz)
    zt 0 = (Real.sqrt Jx * Real.exp θx : ℝ) ∧ zt 3 = (Real.sqrt Jx * Real.exp (-θx) : ℝ) ∧
      zt 1 = (Real.sqrt 2 * Real.sqrt Jy * Real.sin θy : ℝ) ∧
      zt 4 = (Real.sqrt 2 * Real.sqrt Jy * Real.cos θy : ℝ) ∧
      zt 2 = (Real.sqrt 2 * Real.sqrt Jz * Real.sin θz : ℝ) ∧
      zt 5 = (Real.sqrt 2 * Real.sqrt Jz * Real.cos θz : ℝ) := by
  intro zt; have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨by simp [zt, Complex.ofReal_exp], by simp [zt, Complex.ofReal_exp], ?_, ?_, ?_, ?_⟩ <;>
  · simp only [zt, complexifyVec_apply, qpToComplex_apply, Complex.ofReal_mul]; field_simp [h2ne]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; ring_nf; simp only [Complex.I_sq]
    norm_num; ring
theorem qpToComplex_quadratic_normal_form (lamx omegay omegaz : ℝ)
    {Jx Jy Jz : ℝ} (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy) (hJz : 0 ≤ Jz) (θx θy θz : ℝ) :
    let w := qpToComplex Jx Jy Jz θx θy θz
    (lamx : ℂ) * (w 0 * w 3) + Complex.I * (omegaz : ℂ) * (w 1 * w 4 + w 2 * w 5) +
        Complex.I * ((omegay - omegaz : ℝ) : ℂ) * (w 1 * w 4) =
      ((lamx * Jx + omegay * Jy + omegaz * Jz : ℝ) : ℂ) := by
  intro w; rw [qpToComplex_mul_Q1_P1 hJx, qpToComplex_mul_Q2_P2 hJy, qpToComplex_mul_Q3_P3 hJz]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Canonical Darboux symplectic Jacobian `dP_k ∧ dQ_k = dJ_k ∧ dθ_k` for `\label{QP}`. -/
theorem qpToComplex_canonical_darboux {Jx Jy Jz : ℝ} (hJx : 0 < Jx) (hJy : 0 < Jy)
    (hJz : 0 < Jz) (θx θy θz : ℝ) :
    let dθ : Fin 3 → Fin 6 → ℂ
      | 0 => ![Real.sqrt Jx * Complex.exp θx, 0, 0, -Real.sqrt Jx * Complex.exp (-θx), 0, 0]
      | 1 => ![0, Real.sqrt Jy * (Real.cos θy + Complex.I * Real.sin θy), 0, 0,
          Real.sqrt Jy * (-Real.sin θy - Complex.I * Real.cos θy), 0]
      | 2 => ![0, 0, Real.sqrt Jz * (Real.cos θz + Complex.I * Real.sin θz), 0, 0,
          Real.sqrt Jz * (-Real.sin θz - Complex.I * Real.cos θz)]
    let dJ : Fin 3 → Fin 6 → ℂ
      | 0 => ![((2 * Real.sqrt Jx : ℝ)⁻¹ : ℂ) * Complex.exp θx, 0, 0,
          ((2 * Real.sqrt Jx : ℝ)⁻¹ : ℂ) * Complex.exp (-θx), 0, 0]
      | 1 => ![0, ((2 * Real.sqrt Jy : ℝ)⁻¹ : ℂ) * (Real.sin θy - Complex.I * Real.cos θy),
          0, 0, ((2 * Real.sqrt Jy : ℝ)⁻¹ : ℂ) * (Real.cos θy - Complex.I * Real.sin θy), 0]
      | 2 => ![0, 0, ((2 * Real.sqrt Jz : ℝ)⁻¹ : ℂ) * (Real.sin θz - Complex.I * Real.cos θz),
          0, 0, ((2 * Real.sqrt Jz : ℝ)⁻¹ : ℂ) * (Real.cos θz - Complex.I * Real.sin θz)]
    HasDerivAt (fun θ ↦ qpToComplex Jx Jy Jz θ θy θz) (dθ 0) θx ∧
      HasDerivAt (fun θ ↦ qpToComplex Jx Jy Jz θx θ θz) (dθ 1) θy ∧
      HasDerivAt (fun θ ↦ qpToComplex Jx Jy Jz θx θy θ) (dθ 2) θz ∧
      HasDerivAt (fun J ↦ qpToComplex J Jy Jz θx θy θz) (dJ 0) Jx ∧
      HasDerivAt (fun J ↦ qpToComplex Jx J Jz θx θy θz) (dJ 1) Jy ∧
      HasDerivAt (fun J ↦ qpToComplex Jx Jy J θx θy θz) (dJ 2) Jz ∧
      (∀ i j : Fin 3, stdComplexSymplecticForm (dθ i) (dJ j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 3, stdComplexSymplecticForm (dθ i) (dθ j) = 0) ∧
      (∀ i j : Fin 3, stdComplexSymplecticForm (dJ i) (dJ j) = 0) := by
  intro dθ dJ
  have hq (θ : ℝ) : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) - Complex.I * (Real.cos u : ℂ))
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) θ :=
    ((Real.hasDerivAt_sin θ).ofReal_comp.sub ((Real.hasDerivAt_cos θ).ofReal_comp.const_mul
      Complex.I)).congr_deriv (by simp only [Complex.ofReal_neg]; ring)
  have hp (θ : ℝ) : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ))
      (-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) θ :=
    ((Real.hasDerivAt_cos θ).ofReal_comp.sub ((Real.hasDerivAt_sin θ).ofReal_comp.const_mul
      Complex.I)).congr_deriv (by simp only [Complex.ofReal_neg])
  have hsq {J : ℝ} (hJ : 0 < J) : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u : ℂ))
      ((2 * Real.sqrt J : ℝ)⁻¹ : ℂ) J := by
    simpa [one_div] using (Real.hasDerivAt_sqrt hJ.ne').ofReal_comp
  have hs {J : ℝ} (hJ : 0 < J) : (√J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]; intro i; fin_cases i <;> (try exact hasDerivAt_const _ _) <;>
      (try exact ((hasDerivAt_id θx).ofReal_comp.cexp.const_mul _).congr_deriv (by simp [dθ]));
      exact ((hasDerivAt_id θx).ofReal_comp.neg.cexp.const_mul _).congr_deriv (by simp [dθ])
  iterate 2
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> (try exact hasDerivAt_const _ _) <;>
      (try exact ((hq _).const_mul _).congr_deriv (by simp [dθ]));
      exact ((hp _).const_mul _).congr_deriv (by simp [dθ])
  rotate_left 3
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dθ, dJ, stdComplexSymplecticForm_apply]
    · field_simp [hs hJx]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; norm_num
    · field_simp [hs hJy]; ring_nf; simp only [Complex.I_sq]
      linear_combination 2 * Complex.cos_sq_add_sin_sq (θy : ℂ)
    · field_simp [hs hJz]; ring_nf; simp only [Complex.I_sq]
      linear_combination 2 * Complex.cos_sq_add_sin_sq (θz : ℂ)
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dθ, stdComplexSymplecticForm_apply] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dJ, stdComplexSymplecticForm_apply] <;> ring
  all_goals (rw [hasDerivAt_pi]; intro i; fin_cases i <;> (try exact hasDerivAt_const _ _) <;>
    exact ((hsq (by assumption)).mul_const _).congr_deriv (by simp [dJ]))

/-- Evaluation of `LaurentPolynomial ℂ` at `e^{i f} ∈ ℂˣ`. -/
def laurentEvalExp (f : ℝ) : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ)
  ⟨Complex.exp (Complex.I * f), Complex.exp (-(Complex.I * f)),
    by simp [← Complex.exp_add], by simp [← Complex.exp_add]⟩
theorem laurentEvalExp_def (f : ℝ) : laurentEvalExp f = LaurentPolynomial.eval₂ (RingHom.id ℂ)
    ⟨Complex.exp (Complex.I * f), Complex.exp (-(Complex.I * f)),
      by simp [← Complex.exp_add], by simp [← Complex.exp_add]⟩ := by rfl
@[simp] theorem laurentEvalExp_C (f : ℝ) (c : ℂ) :
    laurentEvalExp f (LaurentPolynomial.C c) = c := LaurentPolynomial.eval₂_C _ _ c

/-- Evaluation of `TrigPhasePoly` at `(f, w)`. -/
def evalTrigPhasePoly (f : ℝ) (w : Fin 6 → ℂ) : TrigPhasePoly →+* ℂ :=
  eval₂Hom (laurentEvalExp f) w
theorem evalTrigPhasePoly_def (f : ℝ) (w : Fin 6 → ℂ) :
    evalTrigPhasePoly f w = eval₂Hom (laurentEvalExp f) w := by rfl
@[simp] theorem evalTrigPhasePoly_X (f : ℝ) (w : Fin 6 → ℂ) (i : Fin 6) :
    evalTrigPhasePoly f w (X i) = w i := eval₂Hom_X' _ _ i
@[simp] theorem evalTrigPhasePoly_C_C (f : ℝ) (w : Fin 6 → ℂ) (c : ℂ) :
    evalTrigPhasePoly f w (C (LaurentPolynomial.C c)) = c := by simp [evalTrigPhasePoly_def]
theorem evalTrigPhasePoly_eq_of_isAngleIndependent {K : TrigPhasePoly}
    (hK : IsAngleIndependent K) (f g : ℝ) (w : Fin 6 → ℂ) :
    evalTrigPhasePoly f w K = evalTrigPhasePoly g w K := by
  obtain ⟨P, rfl⟩ := (isAngleIndependent_iff_exists_map K).mp hK
  simp only [evalTrigPhasePoly_def, eval₂Hom_map_hom]
  exact eval₂Hom_congr (RingHom.ext fun c ↦ by simp) rfl rfl
/-- Center-manifold monomial evaluation: depends only on `(J_y, J_z)` and
`θ_y - θ_z`. -/
theorem eval_monomial_qpToComplex_cm (f Jy Jz θy θz : ℝ) (c : ℂ) {α : Fin 6 →₀ ℕ}
    (h0 : α 0 = 0) (h3 : α 3 = 0) (hbal : α 1 + α 2 = α 4 + α 5) :
    evalTrigPhasePoly f (qpToComplex 0 Jy Jz 0 θy θz) (monomial α (LaurentPolynomial.C c)) =
      c * (-Complex.I) ^ (α 1 + α 2) * (Real.sqrt Jy : ℂ) ^ (α 1 + α 4) *
        (Real.sqrt Jz : ℂ) ^ (α 2 + α 5) * Complex.exp
          (Complex.I * (((α 1 : ℤ) - (α 4 : ℤ) : ℤ) : ℂ) * ((θy : ℂ) - (θz : ℂ))) := by
  have hq := qpToComplex_eq_exp 0 Jy Jz 0 θy θz
  have hyz : Complex.exp (Complex.I * θy) ^ α 1 * Complex.exp (-(Complex.I * θy)) ^ α 4 *
      (Complex.exp (Complex.I * θz) ^ α 2 * Complex.exp (-(Complex.I * θz)) ^ α 5) =
      Complex.exp (Complex.I * (((α 1 : ℤ) - (α 4 : ℤ) : ℤ) : ℂ) * (θy - θz)) := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast
    linear_combination Complex.I * θz * (by exact_mod_cast hbal : (α 1 : ℂ) + α 2 = α 4 + α 5)
  rw [evalTrigPhasePoly_def, eval₂Hom_monomial, laurentEvalExp_C, Finsupp.prod_fintype _ _
    fun _ ↦ by simp, Fin.prod_univ_six, h0, h3, pow_zero, pow_zero, one_mul, mul_one,
    hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]; simp only [mul_pow, pow_add]
  linear_combination c * (-Complex.I) ^ α 1 * (-Complex.I) ^ α 2 * (Real.sqrt Jy : ℂ) ^ α 1 *
    (Real.sqrt Jy : ℂ) ^ α 4 * (Real.sqrt Jz : ℂ) ^ α 2 * (Real.sqrt Jz : ℂ) ^ α 5 * hyz
theorem eval_monomial_qpToComplex_cm_even (f : ℝ) {Jy Jz : ℝ} (hJy : 0 ≤ Jy) (hJz : 0 ≤ Jz)
    (θy θz : ℝ) (c : ℂ) {α : Fin 6 →₀ ℕ} (h0 : α 0 = 0) (h3 : α 3 = 0)
    (hbal : α 1 + α 2 = α 4 + α 5) {r s : ℕ} (hr : α 1 + α 4 = 2 * r) (hs : α 2 + α 5 = 2 * s) :
    evalTrigPhasePoly f (qpToComplex 0 Jy Jz 0 θy θz) (monomial α (LaurentPolynomial.C c)) =
      c * (-Complex.I) ^ (α 1 + α 2) * (Jy : ℂ) ^ r * (Jz : ℂ) ^ s *
        Complex.exp (Complex.I * (((α 1 : ℤ) - (α 4 : ℤ) : ℤ) : ℂ) * ((θy : ℂ) - (θz : ℂ))) := by
  rw [eval_monomial_qpToComplex_cm f Jy Jz θy θz c h0 h3 hbal, hr, hs, pow_mul, pow_mul]
  simp only [← Complex.ofReal_pow, Real.sq_sqrt hJy, Real.sq_sqrt hJz]
/-- Full center-manifold evaluation: invariant under `f` and
angle shifts `(θy + δθ, θz + δθ)`. -/
theorem eval_qpToComplex_cm_shift {K : TrigPhasePoly} (hprod : DependsOnlyOnProdQ1P1 K)
    (hbal : HasResonantBalance K) (hAI : IsAngleIndependent K) (f Jy Jz θy θz δθ : ℝ) :
    evalTrigPhasePoly f (qpToComplex 0 Jy Jz 0 (θy + δθ) (θz + δθ)) K =
      evalTrigPhasePoly 0 (qpToComplex 0 Jy Jz 0 θy θz) K := by
  rw [evalTrigPhasePoly_eq_of_isAngleIndependent hAI f 0]
  obtain ⟨P, rfl⟩ := (isAngleIndependent_iff_exists_map K).mp hAI
  rw [dependsOnlyOnProdQ1P1_iff] at hprod; rw [hasResonantBalance_iff] at hbal
  rw [(MvPolynomial.map LaurentPolynomial.C P).as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_; rw [coeff_map]
  by_cases h0 : α 0 = 0
  · rw [eval_monomial_qpToComplex_cm 0 Jy Jz (θy + δθ) (θz + δθ) _ h0 ((hprod α hα) ▸ h0)
      (hbal α hα), eval_monomial_qpToComplex_cm 0 Jy Jz θy θz _ h0 ((hprod α hα) ▸ h0)
      (hbal α hα)]; push_cast; ring_nf
  · simp [evalTrigPhasePoly_def, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_six,
      zero_pow h0]

/-- Quartic center-manifold normal-form polynomial `K₂`. -/
def cmK2Poly (α β σ τ : ℝ) : TrigPhasePoly :=
  C (LaurentPolynomial.C (-α : ℂ)) * (X 1 * X 4) ^ 2 +
    C (LaurentPolynomial.C (-β : ℂ)) * (X 2 * X 5) ^ 2 +
    C (LaurentPolynomial.C (-σ : ℂ)) * (X 1 * X 4 * (X 2 * X 5)) +
    C (LaurentPolynomial.C (-τ : ℂ)) * (X 1 ^ 2 * X 5 ^ 2 + X 4 ^ 2 * X 2 ^ 2)
theorem cmK2Poly_def (α β σ τ : ℝ) : cmK2Poly α β σ τ =
    C (LaurentPolynomial.C (-α : ℂ)) * (X 1 * X 4) ^ 2 +
      C (LaurentPolynomial.C (-β : ℂ)) * (X 2 * X 5) ^ 2 +
      C (LaurentPolynomial.C (-σ : ℂ)) * (X 1 * X 4 * (X 2 * X 5)) +
      C (LaurentPolynomial.C (-τ : ℂ)) * (X 1 ^ 2 * X 5 ^ 2 + X 4 ^ 2 * X 2 ^ 2) := by rfl
private def CmOk (lx oz : ℝ) (F : TrigPhasePoly) : Prop := F.totalDegree ≤ 4 ∧
  pderivAnglePoly F = 0 ∧ trigPoisson F (X 0 * X 3) = 0 ∧
  HasResonantBalance F ∧ homologicalOp lx oz F = 0
private theorem cm_monom_ok (lx oz : ℝ) (c : ℂ) {γ : Fin 6 →₀ ℕ}
    (h : γ 0 = 0 ∧ γ 3 = 0 ∧ γ 1 + γ 2 = γ 4 + γ 5 ∧ ∑ i, γ i ≤ 4) :
    CmOk lx oz (monomial γ (LaurentPolynomial.C c)) := by
  have heig : homEig lx oz γ 0 = 0 := by
    rw [homEig_def, h.1, h.2.1]; linear_combination
      Complex.I * (oz : ℂ) * (by exact_mod_cast h.2.2.1 : (γ 1 : ℂ) + γ 2 = γ 4 + γ 5)
  refine ⟨(totalDegree_monomial_le _ _).trans (by simpa [Finsupp.sum_fintype] using h.2.2.2),
    by simp [pderivAnglePoly_monomial, pderivAngle_C],
    by simp [trigPoisson_X0_X3_eq_zero_iff, dependsOnlyOnProdQ1P1_iff, h.1, h.2.1],
    by simp [hasResonantBalance_iff, h.2.2.1], by rw [← mul_one (LaurentPolynomial.C c),
      ← LaurentPolynomial.T_zero, homologicalOp_monomial_C_T, heig]; simp⟩
private theorem cm_ok_add {lx oz : ℝ} {A B : TrigPhasePoly} (hA : CmOk lx oz A)
    (hB : CmOk lx oz B) : CmOk lx oz (A + B) :=
  ⟨(totalDegree_add A B).trans (max_le hA.1 hB.1), by simp [hA.2.1, hB.2.1],
    by simp [hA.2.2.1, hB.2.2.1], (hasResonantBalance_iff _).mpr fun γ hγ ↦
      (Finset.mem_union.mp (support_add hγ)).elim ((hasResonantBalance_iff _).mp hA.2.2.2.1 γ)
        ((hasResonantBalance_iff _).mp hB.2.2.2.1 γ), by simp [hA.2.2.2.2, hB.2.2.2.2]⟩

/-- Structural normal-form properties of `cmK2Poly`: total degree `≤ 4` and kernel membership. -/
theorem cmK2Poly_in_kernel (lamx omegaz α β σ τ : ℝ) :
    let K := cmK2Poly α β σ τ
    K.totalDegree ≤ 4 ∧ IsAngleIndependent K ∧ DependsOnlyOnProdQ1P1 K ∧
      HasResonantBalance K ∧ HasEvenPhaseDegree K ∧ homologicalOp lamx omegaz K = 0 := by
  intro K; let s (a b : Fin 6) (k : ℕ) : Fin 6 →₀ ℕ := Finsupp.single a k + Finsupp.single b k
  have hall : CmOk lamx omegaz K := by
    rw [show K = monomial (s 1 4 2) (LaurentPolynomial.C (-α : ℂ)) +
        monomial (s 2 5 2) (LaurentPolynomial.C (-β : ℂ)) +
        monomial (s 1 4 1 + s 2 5 1) (LaurentPolynomial.C (-σ : ℂ)) +
        (monomial (s 1 5 2) (LaurentPolynomial.C (-τ : ℂ)) +
          monomial (s 4 2 2) (LaurentPolynomial.C (-τ : ℂ))) by
      simp only [K, cmK2Poly_def, s, X, pow_two, mul_add, monomial_mul_monomial, C_mul_monomial,
        mul_one, add_add_add_comm, ← Finsupp.single_add]]
    refine cm_ok_add (cm_ok_add (cm_ok_add ?_ ?_) ?_) (cm_ok_add ?_ ?_) <;>
      exact cm_monom_ok _ _ _ (by simp [s, Fin.sum_univ_six])
  have hprod := (trigPoisson_X0_X3_eq_zero_iff K).mp hall.2.2.1
  exact ⟨hall.1, (isAngleIndependent_iff_pderivAnglePoly K).mpr hall.2.1, hprod, hall.2.2.2.1,
    hasEvenPhaseDegree_of_prod_of_resonant hprod hall.2.2.2.1, hall.2.2.2.2⟩

/-- Evaluation bridge from `cmK2Poly` under `qpToComplex` to `HaloBifurcation.cmK2`. -/
theorem eval_cmK2Poly_qpToComplex (c : CMNormalFormCoeffs) (f Jx : ℝ) {Jy Jz : ℝ}
    (hJy : 0 ≤ Jy) (hJz : 0 ≤ Jz) (θx θy θz : ℝ) :
    evalTrigPhasePoly f (qpToComplex Jx Jy Jz θx θy θz) (cmK2Poly c.α c.β c.σ c.τ) =
      (cmK2 c Jy Jz (θy - θz) : ℂ) := by
  have hcross : qpToComplex Jx Jy Jz θx θy θz 1 ^ 2 * qpToComplex Jx Jy Jz θx θy θz 5 ^ 2 +
      qpToComplex Jx Jy Jz θx θy θz 4 ^ 2 * qpToComplex Jx Jy Jz θx θy θz 2 ^ 2 =
      -((Jy : ℂ) * (Jz : ℂ) * (2 * (Real.cos (2 * (θy - θz)) : ℂ))) := by
    have hcos : Real.cos (2 * (θy - θz)) =
        (Real.cos θy * Real.cos θz + Real.sin θy * Real.sin θz) ^ 2 -
          (Real.sin θy * Real.cos θz - Real.cos θy * Real.sin θz) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sub]
      linear_combination (Real.cos_sq_add_sin_sq θy) * (Real.cos θz ^ 2 + Real.sin θz ^ 2) +
        Real.cos_sq_add_sin_sq θz
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by simp [show (4 : ℕ) = 2 * 2 from rfl]
    simp only [qpToComplex_apply, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hJy,
      Real.sq_sqrt hJz, hcos]; push_cast; ring_nf; rw [hI3, hI4]; simp only [Complex.I_sq]; ring
  rw [cmK2Poly_def]; simp only [map_add, map_mul, map_pow, evalTrigPhasePoly_C_C,
    evalTrigPhasePoly_X, qpToComplex_mul_Q2_P2 hJy, qpToComplex_mul_Q3_P3 hJz, hcross, cmK2_apply]
  ring_nf; simp only [Complex.I_sq]; push_cast; ring

/-- Complete center-manifold evaluation reproducing `cmHamiltonianN1 c`. -/
theorem eval_cmHamiltonianN1_qpToComplex (lamx : ℝ) (c : CMNormalFormCoeffs) (f : ℝ)
    {Jy Jz : ℝ} (hJy : 0 ≤ Jy) (hJz : 0 ≤ Jz) (θy θz : ℝ) :
    let K : TrigPhasePoly := H0Res lamx c.Ωz +
      (Complex.I * ((c.Ωy - c.Ωz : ℝ) : ℂ)) • (X 1 * X 4) + cmK2Poly c.α c.β c.σ c.τ
    evalTrigPhasePoly f (qpToComplex 0 Jy Jz 0 θy θz) K =
      (cmHamiltonianN1 c (!₂[θy, θz], !₂[Jy, Jz]) : ℂ) := by
  intro K
  have hquad := qpToComplex_quadratic_normal_form lamx c.Ωy c.Ωz le_rfl hJy hJz 0 θy θz
  have hsmul (a : ℂ) (P : TrigPhasePoly) : a • P = C (LaurentPolynomial.C a) * P := by
    ext α; simp [LaurentPolynomial.smul_eq_C_mul]
  simp only [K, map_add, H0Res_def, hsmul, map_mul, evalTrigPhasePoly_C_C, evalTrigPhasePoly_X,
    eval_cmK2Poly_qpToComplex c f 0 hJy hJz 0 θy θz] at hquad ⊢
  rw [cmHamiltonianN1_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cmK2_apply]
  push_cast at hquad ⊢; linear_combination hquad

/-- Eccentricity-truncated frequency expansion `∑_{n=0}^M Ω_{n} e^n`. -/
def eccFreqTrunc (c : ℕ → ℝ) (M : ℕ) (e : ℝ) : ℝ := ∑ n ∈ Finset.range (M + 1), c n * e ^ n
theorem eccFreqTrunc_def (c : ℕ → ℝ) (M : ℕ) (e : ℝ) :
    eccFreqTrunc c M e = ∑ n ∈ Finset.range (M + 1), c n * e ^ n := by rfl
@[simp] theorem eccFreqTrunc_zero (c : ℕ → ℝ) (M : ℕ) : eccFreqTrunc c M 0 = c 0 := by
  rw [eccFreqTrunc_def, Finset.sum_range_succ']; simp

/-- Zero-order limit: at `e = 0`, `Ω_y(0) = ω_y` and `Ω_z(0) = ω_z`. -/
theorem freqs_zero_ecc_limit {c₂ : ℝ} (hc₂ : 1 < c₂) (c : CMNormalFormCoeffs)
    {ΩySeq ΩzSeq : ℕ → ℝ} (M : ℕ) (h0y : ΩySeq 0 = omegaY c₂) (h0z : ΩzSeq 0 = omegaZ c₂)
    (hcOy : c.Ωy = eccFreqTrunc ΩySeq M 0) (hcOz : c.Ωz = eccFreqTrunc ΩzSeq M 0) :
    eccFreqTrunc ΩySeq M 0 = omegaY c₂ ∧ eccFreqTrunc ΩzSeq M 0 = omegaZ c₂ ∧
      cmDetuning c = detuning c₂ ∧ 0 < cmDetuning c := by
  have hy : c.Ωy = omegaY c₂ := by rw [hcOy, eccFreqTrunc_zero, h0y]
  have hz : c.Ωz = omegaZ c₂ := by rw [hcOz, eccFreqTrunc_zero, h0z]
  exact ⟨hy ▸ hcOy.symm, hz ▸ hcOz.symm, cmDetuning_pos_of_zero_ecc hc₂ hy hz⟩
end
end Papers.arxiv_2510_21937
