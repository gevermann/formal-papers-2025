module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_21200.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Continuous-Time q-LL and q-LLG Trajectories, Uniqueness, and Conservation Laws

Continuous-time initial-value trajectory predicates (`IsQLLSolution`, `IsQLLGSolution`), global
existence for arbitrary Hermitian data (`exists_isQLLSolution_of_isHermitian`,
`exists_isQLLGSolution_of_isHermitian`), global Gronwall uniqueness, unconditional Hermiticity
preservation, Lax trace-power, characteristic polynomial, spectrum, eigenvalue, rank,
positive-semidefiniteness, density-matrix, and purity conservation laws, unitary propagator
evolutions, and pure-state time rescaling $t \mapsto t / (1 + \kappa^2)$ for Mirzaei, Hashemi,
and Azimi-Mousolou, *LREI: A fast numerical solver for quantum Landau–Lifshitz equations*
(`arXiv:2508.21200`).

- **Lax conservation & unitary propagators**: `hasDerivAt_pow_of_hasDerivAt`,
  `hasDerivAt_trace_pow_of_hasDerivAt_lie`, `trace_pow_eq_of_forall_hasDerivAt_lie`,
  `trace_pow_eq_sum_roots_charpoly`, `charpoly_eq_of_trace_pow_eq`,
  `charpoly_eq_of_forall_hasDerivAt_lie`, `spectrum_eq_of_forall_hasDerivAt_lie`,
  `hasDerivAt_conj_unitary_propagator`, `isDensityMatrix_conj_of_mem_unitaryGroup`.
- **Trajectories, existence & invariance**: `IsQLLSolution`, `IsQLLGSolution`,
  `exists_isQLLSolution_of_isHermitian`, `exists_isQLLGSolution_of_isHermitian`,
  `IsQLLSolution.unique`, `IsQLLGSolution.unique`, `IsQLLSolution.isHermitian`,
  `IsQLLGSolution.isHermitian`, `IsQLLGSolution.isHermitian_deriv`, `IsQLLSolution.eigenvalues_eq`,
  `IsQLLGSolution.eigenvalues_eq`, `IsQLLSolution.isDensityMatrix`,
  `IsQLLGSolution.isDensityMatrix`, `IsQLLSolution.isPureDensityMatrix`,
  `IsQLLGSolution.isPureDensityMatrix`, `IsQLLSolution.to_isQLLGSolution_of_isPureDensityMatrix`.
-/

public section

namespace Papers.arxiv_2508_21200

open Matrix Polynomial
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### Continuous-Time Trajectories, Uniqueness, and Spectral Conservation Laws -/

section TrajectoriesAndConservation

private noncomputable def entryCLM {m n : Type*} (i : m) (j : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply i j }

private noncomputable def singleCLM {m n : Type*} [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    ℂ →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.single i j
      map_add' := fun x y ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h]
      map_smul' := fun r x ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h] }

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  refine ⟨fun hf i j ↦ (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hf, fun h ↦ ?_⟩
  have hsum : ∀ M : Matrix m n ℂ, M = ∑ i : m, ∑ j : n, singleCLM i j (M i j) := fun M ↦ by
    ext a b; simp [singleCLM, Matrix.single, Matrix.sum_apply, ite_and]
  rw [show f = fun s ↦ ∑ i : m, ∑ j : n, singleCLM i j (f s i j) from funext fun s ↦ hsum (f s),
    hsum f']
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (singleCLM i j).hasFDerivAt.comp_hasDerivAt t (h i j)

private lemma matrix_hasDerivAt_mul {n : Type*} [Fintype n]
    {A B : ℝ → Matrix n n ℂ} {A' B' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by classical exact hA.fun_mul hB
private lemma matrix_hasDerivAt_conjTranspose {n : Type*} [Finite n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᴴ) (A'ᴴ) t := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  exact fun i j ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hA j i)
private lemma matrix_hasDerivAt_trace {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).trace) A'.trace t := by
  rw [hasDerivAt_matrix_iff] at hA
  simpa only [Matrix.trace, Matrix.diag_apply] using HasDerivAt.fun_sum fun i _ ↦ hA i i
private lemma eq_of_forall_hasDerivAt_zero_complex {g : ℝ → ℂ}
    (hg : ∀ t : ℝ, HasDerivAt g 0 t) (t : ℝ) : g t = g 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0

private lemma isHermitian_mul_self_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * A = A ↔ ∀ i : n, hA.eigenvalues i ^ 2 = hA.eigenvalues i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hu : A *ᵥ ⇑(hA.eigenvectorBasis i) = (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i) :=
      by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
    have hu2 : (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i) =
        ((hA.eigenvalues i : ℂ) ^ 2) • ⇑(hA.eigenvectorBasis i) := by
      calc (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i)
          = (A * A) *ᵥ ⇑(hA.eigenvectorBasis i) := by rw [h, hu]
        _ = ((hA.eigenvalues i : ℂ) ^ 2) • ⇑(hA.eigenvectorBasis i) := by
            rw [← mulVec_mulVec, hu, mulVec_smul, hu, smul_smul, sq]
    exact_mod_cast (smul_left_injective ℂ ((WithLp.equiv 2 (n → ℂ)).injective.ne
      (hA.eigenvectorBasis.orthonormal.ne_zero i)) hu2).symm
  · let U : Matrix n n ℂ := hA.eigenvectorUnitary.1
    let D : Matrix n n ℂ := diagonal (fun i ↦ (hA.eigenvalues i : ℂ))
    have hU1 : Uᴴ * U = 1 := by
      simpa only [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hspec : A = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hA.spectral_theorem
    have hDD : D * D = D := by
      rw [diagonal_mul_diagonal]; congr 1; ext i
      exact_mod_cast (sq (hA.eigenvalues i)).symm.trans (h i)
    calc A * A
        = U * (D * ((Uᴴ * U) * D)) * Uᴴ := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, hDD, ← hspec]

private lemma frobenius_norm_le_sub_I_mul_lie_of_isHermitian {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (kappa : ℝ) (X : Matrix n n ℂ) :
    ‖X‖ ≤ ‖X - (Complex.I * (kappa : ℂ)) • ⁅M, X⁆‖ := by
  set Y : Matrix n n ℂ := (Complex.I * (kappa : ℂ)) • ⁅M, X⁆
  have him : ((Xᴴ * ⁅M, X⁆).trace).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← Complex.star_def, ← trace_conjTranspose, Ring.lie_def]
    simp only [Matrix.mul_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      hM.eq, Matrix.trace_sub, Matrix.mul_assoc]
    congr 1; rw [Matrix.trace_mul_comm M (Xᴴ * X), Matrix.mul_assoc]
  have hre : RCLike.re ⟪X, Y⟫_ℂ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul]
    simp [Y, Matrix.mul_smul, trace_smul, him]
  have hsq : ‖X‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := by rw [@norm_sub_sq ℂ, hre]; nlinarith [sq_nonneg ‖Y‖]
  nlinarith [norm_nonneg X, norm_nonneg (X - Y)]

private lemma sub_lie_of_isQLLGVelocity {n : Type*} [Fintype n] {hbar kappa : ℝ}
    {H ρ v : Matrix n n ℂ} (hv : IsQLLGVelocity hbar kappa H ρ v) :
    v - (Complex.I * (kappa : ℂ)) • ⁅ρ, v⁆ = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ := by
  conv_lhs => enter [1]; rw [isQLLGVelocity_iff.mp hv]
  exact add_sub_cancel_right _ _

/-- Matrix power product rule for $\rho : \mathbb{R} \to M_n(\mathbb{C})$. -/
theorem hasDerivAt_pow_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {t : ℝ} (hρ : HasDerivAt ρ M' t) :
    ∀ m : ℕ, HasDerivAt (fun s ↦ (ρ s) ^ m)
      (∑ k ∈ Finset.range m, (ρ t) ^ k * M' * (ρ t) ^ (m - 1 - k)) t
  | 0 => by
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const t (1 : Matrix n n ℂ)
  | m + 1 => by
    have hmul := (hasDerivAt_pow_of_hasDerivAt hρ m).fun_mul hρ
    simp only [pow_succ]; refine hmul.congr_deriv ?_
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
      Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ, Matrix.mul_assoc]

/-- Instantaneous Lax trace-power conservation $\frac{d}{dt}\mathrm{Tr}(\rho(t)^m) = 0$. -/
theorem hasDerivAt_trace_pow_of_hasDerivAt_lie {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {K : Matrix n n ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ ⁅ρ t, K⁆ t) (m : ℕ) :
    HasDerivAt (fun s ↦ ((ρ s) ^ m).trace) 0 t := by
  refine (matrix_hasDerivAt_trace (hasDerivAt_pow_of_hasDerivAt hρ m)).congr_deriv ?_
  rw [trace_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  set A := ρ t
  rw [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero]
  have h1 : (A ^ k * (A * K) * A ^ (m - 1 - k)).trace =
      (A ^ (m - 1 - k) * A ^ k * A * K).trace := by
    rw [Matrix.trace_mul_comm _ (A ^ (m - 1 - k))]; simp only [Matrix.mul_assoc]
  have h2 : (A ^ k * (K * A) * A ^ (m - 1 - k)).trace =
      (A ^ (m - 1 - k) * A ^ k * A * K).trace := by
    calc (A ^ k * (K * A) * A ^ (m - 1 - k)).trace
        = ((A ^ k * K) * (A * A ^ (m - 1 - k))).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A ^ (m - 1 - k) * A ^ k) * K).trace := by
          rw [Matrix.trace_mul_comm (A ^ k * K) _]; simp only [Matrix.mul_assoc]
      _ = (A ^ (m - 1 - k) * A ^ k * A * K).trace := by
          simp only [← pow_add, ← pow_succ, ← pow_succ']; ac_rfl
  exact h1.trans h2.symm

/-- Global Lax trace-power conservation $\mathrm{Tr}(\rho(t)^m) = \mathrm{Tr}(\rho(0)^m)$. -/
theorem trace_pow_eq_of_forall_hasDerivAt_lie {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {K : ℝ → Matrix n n ℂ}
    (hρ : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) (m : ℕ) (t : ℝ) :
    ((ρ t) ^ m).trace = ((ρ 0) ^ m).trace :=
  eq_of_forall_hasDerivAt_zero_complex
    (fun s ↦ hasDerivAt_trace_pow_of_hasDerivAt_lie (hρ s) m) t

/-- $\mathrm{Tr}(A^m)$ equals the $m$-th power sum of the roots of $A.\mathrm{charpoly}$. -/
theorem trace_pow_eq_sum_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (m : ℕ) : (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A
  have hpow : A' ^ m = reindex e e (A ^ m) := by
    simpa [A'] using ((Matrix.reindexAlgEquiv ℂ ℂ e).map_pow A m).symm
  have htr : (A ^ m).trace = (A' ^ m).trace := by
    rw [hpow]; simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply]
    exact (Equiv.sum_comp e.symm fun i ↦ (A ^ m) i i).symm
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  rw [htr, (Matrix.charpoly_reindex e A).symm,
    trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT m,
    roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT, Multiset.map_map]; rfl

/-- Over $\mathbb{C}$, matching power traces $\mathrm{Tr}(A^m) = \mathrm{Tr}(B^m)$ for
$1 \le m \le |n|$ imply $A.\mathrm{charpoly} = B.\mathrm{charpoly}$. -/
theorem charpoly_eq_of_trace_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (htr : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card n → (A ^ m).trace = (B ^ m).trace) :
    A.charpoly = B.charpoly := by
  set d := Fintype.card n; set sA := A.charpoly.roots; set sB := B.charpoly.roots
  have hpsum : ∀ m : ℕ, 1 ≤ m → m ≤ d → (sA.map (· ^ m)).sum = (sB.map (· ^ m)).sum :=
    fun m hm1 hmd ↦ by simpa only [sA, sB, ← trace_pow_eq_sum_roots_charpoly] using htr m hm1 hmd
  have hesymm : ∀ j : ℕ, j ≤ d → sA.esymm j = sB.esymm j := by
    intro j; induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hjd; rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hj0.ne' : (j : ℂ) ≠ 0)
        rw [sA.mul_esymm_eq_sum j, sB.mul_esymm_eq_sum j]; congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        rw [ih a.1 ha.2 (by omega), hpsum a.2 (by omega) (by omega)]
  ext k; rcases le_or_gt k d with hkd | hkd
  · rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits A.charpoly)
        (by rw [charpoly_natDegree_eq_dim]; exact hkd),
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits B.charpoly)
        (by rw [charpoly_natDegree_eq_dim]; exact hkd),
      (charpoly_monic A).leadingCoeff, (charpoly_monic B).leadingCoeff,
      charpoly_natDegree_eq_dim A, charpoly_natDegree_eq_dim B,
      hesymm (d - k) (Nat.sub_le d k)]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; exact hkd),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; exact hkd)]

/-- Global Lax characteristic-polynomial conservation. -/
theorem charpoly_eq_of_forall_hasDerivAt_lie {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {K : ℝ → Matrix n n ℂ}
    (hρ : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) (t : ℝ) : (ρ t).charpoly = (ρ 0).charpoly :=
  charpoly_eq_of_trace_pow_eq fun m _ _ ↦ trace_pow_eq_of_forall_hasDerivAt_lie hρ m t

/-- Global Lax spectrum conservation $\mathrm{spectrum}_{\mathbb{C}}(\rho(t)) =
\mathrm{spectrum}_{\mathbb{C}}(\rho(0))$. -/
theorem spectrum_eq_of_forall_hasDerivAt_lie {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {K : ℝ → Matrix n n ℂ}
    (hρ : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) (t : ℝ) : spectrum ℂ (ρ t) = spectrum ℂ (ρ 0) := by
  ext z; simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_eq_of_forall_hasDerivAt_lie hρ t]

private lemma rank_eq_of_lax {n : Type*} [Fintype n] {ρ K : ℝ → Matrix n n ℂ} {ρ₀ : Matrix n n ℂ}
    (hinit : ρ 0 = ρ₀) (hlax : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) {t : ℝ}
    (hA : (ρ t).IsHermitian) (hB : ρ₀.IsHermitian) : (ρ t).rank = ρ₀.rank := by
  classical
  have hchar : (ρ t).charpoly = ρ₀.charpoly := hinit ▸ charpoly_eq_of_forall_hasDerivAt_lie hlax t
  rw [hA.rank_eq_card_non_zero_eigs, hB.rank_eq_card_non_zero_eigs,
    (IsHermitian.eigenvalues_eq_eigenvalues_iff hA hB).mpr hchar]
private lemma posSemidef_of_lax {n : Type*} [Fintype n] {ρ K : ℝ → Matrix n n ℂ}
    {ρ₀ : Matrix n n ℂ} (hinit : ρ 0 = ρ₀) (hlax : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) {t : ℝ}
    (hA : (ρ t).IsHermitian) (hB : ρ₀.PosSemidef) : (ρ t).PosSemidef := by
  classical
  have hchar : (ρ t).charpoly = ρ₀.charpoly := hinit ▸ charpoly_eq_of_forall_hasDerivAt_lie hlax t
  rw [hA.posSemidef_iff_eigenvalues_nonneg,
    (IsHermitian.eigenvalues_eq_eigenvalues_iff hA hB.isHermitian).mpr hchar]
  exact hB.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hB
private lemma isDensityMatrix_of_lax {n : Type*} [Fintype n] {ρ K : ℝ → Matrix n n ℂ}
    {ρ₀ : Matrix n n ℂ} (hinit : ρ 0 = ρ₀) (hlax : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) {t : ℝ}
    (hA : (ρ t).IsHermitian) (hB : IsDensityMatrix ρ₀) : IsDensityMatrix (ρ t) := by
  classical
  refine isDensityMatrix_iff.mpr ⟨posSemidef_of_lax hinit hlax hA hB.posSemidef, ?_⟩
  simpa only [pow_one, hinit, hB.trace] using trace_pow_eq_of_forall_hasDerivAt_lie hlax 1 t
private lemma isPureDensityMatrix_of_lax {n : Type*} [Fintype n] {ρ K : ℝ → Matrix n n ℂ}
    {ρ₀ : Matrix n n ℂ} (hinit : ρ 0 = ρ₀) (hlax : ∀ t : ℝ, HasDerivAt ρ ⁅ρ t, K t⁆ t) {t : ℝ}
    (hA : (ρ t).IsHermitian) (hB : IsPureDensityMatrix ρ₀) : IsPureDensityMatrix (ρ t) := by
  classical
  have hchar : (ρ t).charpoly = ρ₀.charpoly := hinit ▸ charpoly_eq_of_forall_hasDerivAt_lie hlax t
  refine isPureDensityMatrix_iff.mpr ⟨isDensityMatrix_of_lax hinit hlax hA hB.isDensityMatrix, ?_⟩
  rw [isHermitian_mul_self_iff_eigenvalues hA,
    (IsHermitian.eigenvalues_eq_eigenvalues_iff hA hB.isHermitian).mpr hchar]
  exact (isHermitian_mul_self_iff_eigenvalues hB.isHermitian).mp hB.mul_self

/-- Unitary propagator evolution: if $\dot{U}(t) = -K(t) U(t)$ with $K(t)^{\mathrm{H}} = -K(t)$,
then $\rho(t) = U(t)\rho_0 U(t)^{\mathrm{H}}$ satisfies $\dot{\rho}(t) = [\rho(t), K(t)]$. -/
theorem hasDerivAt_conj_unitary_propagator {n : Type*} [Fintype n]
    {U K : ℝ → Matrix n n ℂ} (ρ₀ : Matrix n n ℂ) (hK : ∀ t : ℝ, (K t)ᴴ = -K t)
    (hU_deriv : ∀ t : ℝ, HasDerivAt U (-K t * U t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ U s * ρ₀ * (U s)ᴴ) ⁅U t * ρ₀ * (U t)ᴴ, K t⁆ t := by
  have hleft : HasDerivAt (fun s ↦ U s * ρ₀) ((-K t * U t) * ρ₀) t := by
    simpa only [Matrix.mul_zero, add_zero] using
      matrix_hasDerivAt_mul (hU_deriv t) (hasDerivAt_const t ρ₀)
  have hright : HasDerivAt (fun s ↦ (U s)ᴴ) ((U t)ᴴ * K t) t :=
    (matrix_hasDerivAt_conjTranspose (hU_deriv t)).congr_deriv
      (by rw [conjTranspose_mul, conjTranspose_neg, hK t, neg_neg])
  refine (matrix_hasDerivAt_mul hleft hright).congr_deriv ?_
  simp only [Ring.lie_def, Matrix.mul_assoc, Matrix.neg_mul]; abel

/-- Unitary conjugation $U \rho_0 U^{\mathrm{H}}$ with $U \in U(n)$ preserves characteristic
polynomial, spectrum, rank, Hermiticity, positive semidefiniteness, and `IsDensityMatrix`. -/
theorem isDensityMatrix_conj_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U ρ₀ : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    (U * ρ₀ * Uᴴ).charpoly = ρ₀.charpoly ∧
      spectrum ℂ (U * ρ₀ * Uᴴ) = spectrum ℂ ρ₀ ∧
      (U * ρ₀ * Uᴴ).rank = ρ₀.rank ∧
      (ρ₀.IsHermitian → (U * ρ₀ * Uᴴ).IsHermitian) ∧
      (ρ₀.PosSemidef → (U * ρ₀ * Uᴴ).PosSemidef) ∧
      (IsDensityMatrix ρ₀ → IsDensityMatrix (U * ρ₀ * Uᴴ)) := by
  have hU_cols : Uᴴ * U = 1 := isUnitaryCols_iff.mp (IsUnitaryCols.of_mem_unitaryGroup hU)
  have hchar : (U * ρ₀ * Uᴴ).charpoly = ρ₀.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_cols, Matrix.one_mul]
  have hspec : spectrum ℂ (U * ρ₀ * Uᴴ) = spectrum ℂ ρ₀ := by
    ext z; simp only [mem_spectrum_iff_isRoot_charpoly, hchar]
  have hrank : (U * ρ₀ * Uᴴ).rank = ρ₀.rank := by
    apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right U ρ₀))
    have hrec : Uᴴ * (U * ρ₀ * Uᴴ) * U = ρ₀ := by
      simp only [Matrix.mul_assoc, hU_cols, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hU_cols, Matrix.one_mul]
    exact (congr_arg Matrix.rank hrec.symm).trans_le
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have hHerm : ρ₀.IsHermitian → (U * ρ₀ * Uᴴ).IsHermitian := fun h ↦ by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq,
      Matrix.mul_assoc]
  have hPSD : ρ₀.PosSemidef → (U * ρ₀ * Uᴴ).PosSemidef := fun h ↦ by
    simpa only [conjTranspose_conjTranspose] using h.conjTranspose_mul_mul_same Uᴴ
  exact ⟨hchar, hspec, hrank, hHerm, hPSD, fun hD ↦ isDensityMatrix_iff.mpr
    ⟨hPSD hD.posSemidef, by rw [Matrix.trace_mul_cycle, hU_cols, Matrix.one_mul, hD.trace]⟩⟩

variable {n : Type*} [Fintype n]

/-- Trajectory solution predicate for the quantum Landau–Lifshitz initial-value problem. -/
def IsQLLSolution (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (ρ : ℝ → Matrix n n ℂ) : Prop :=
  ρ 0 = ρ₀ ∧ ∀ t : ℝ, HasDerivAt ρ (qLLRHS hbar kappa H (ρ t)) t
/-- Definitional unfolding of `IsQLLSolution`. -/
lemma isQLLSolution_def (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (ρ : ℝ → Matrix n n ℂ) :
    IsQLLSolution hbar kappa H ρ₀ ρ ↔
      ρ 0 = ρ₀ ∧ ∀ t : ℝ, HasDerivAt ρ (qLLRHS hbar kappa H (ρ t)) t := by rfl
/-- Characterization of `IsQLLSolution`. -/
@[simp, grind =]
lemma isQLLSolution_iff {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ} :
    IsQLLSolution hbar kappa H ρ₀ ρ ↔
      ρ 0 = ρ₀ ∧ ∀ t : ℝ, HasDerivAt ρ (qLLRHS hbar kappa H (ρ t)) t := by rfl
/-- Initial-condition projection for `IsQLLSolution`. -/
lemma IsQLLSolution.init {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ}
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) : ρ 0 = ρ₀ := hρ.1
/-- Time-derivative projection for `IsQLLSolution`. -/
lemma IsQLLSolution.hasDerivAt {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ}
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) :
    HasDerivAt ρ (qLLRHS hbar kappa H (ρ t)) t := hρ.2 t
/-- Entrywise characterization of `IsQLLSolution` via scalar complex derivatives. -/
theorem isQLLSolution_iff_entrywise {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    {ρ : ℝ → Matrix n n ℂ} :
    IsQLLSolution hbar kappa H ρ₀ ρ ↔
      ρ 0 = ρ₀ ∧ ∀ (t : ℝ) (i j : n),
        HasDerivAt (fun s ↦ ρ s i j) (qLLRHS hbar kappa H (ρ t) i j) t :=
  and_congr_right' (forall_congr' fun _ ↦ hasDerivAt_matrix_iff)

/-- Trajectory solution predicate for the quantum Landau–Lifshitz–Gilbert initial-value problem. -/
def IsQLLGSolution (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ)
    (ρ ρ' : ℝ → Matrix n n ℂ) : Prop :=
  ρ 0 = ρ₀ ∧ ∀ t : ℝ, HasDerivAt ρ (ρ' t) t ∧ IsQLLGVelocity hbar kappa H (ρ t) (ρ' t)
/-- Definitional unfolding of `IsQLLGSolution`. -/
lemma isQLLGSolution_def (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (ρ ρ' : ℝ → Matrix n n ℂ) :
    IsQLLGSolution hbar kappa H ρ₀ ρ ρ' ↔
      ρ 0 = ρ₀ ∧ ∀ t : ℝ, HasDerivAt ρ (ρ' t) t ∧ IsQLLGVelocity hbar kappa H (ρ t) (ρ' t) := by
  rfl
/-- Characterization of `IsQLLGSolution`. -/
@[simp, grind =]
lemma isQLLGSolution_iff {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ ρ' : ℝ → Matrix n n ℂ} :
    IsQLLGSolution hbar kappa H ρ₀ ρ ρ' ↔
      ρ 0 = ρ₀ ∧ ∀ t : ℝ, HasDerivAt ρ (ρ' t) t ∧ IsQLLGVelocity hbar kappa H (ρ t) (ρ' t) := by
  rfl
/-- Initial-condition projection for `IsQLLGSolution`. -/
lemma IsQLLGSolution.init {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ ρ' : ℝ → Matrix n n ℂ}
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') : ρ 0 = ρ₀ := hρ.1
/-- Time-derivative projection for `IsQLLGSolution`. -/
lemma IsQLLGSolution.hasDerivAt {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    {ρ ρ' : ℝ → Matrix n n ℂ} (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) :
    HasDerivAt ρ (ρ' t) t := (hρ.2 t).1
/-- Implicit q-LLG velocity relation projection for `IsQLLGSolution`. -/
lemma IsQLLGSolution.isQLLGVelocity {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    {ρ ρ' : ℝ → Matrix n n ℂ} (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) :
    IsQLLGVelocity hbar kappa H (ρ t) (ρ' t) := (hρ.2 t).2
/-- Entrywise characterization of `IsQLLGSolution` via scalar complex derivatives. -/
theorem isQLLGSolution_iff_entrywise {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    {ρ ρ' : ℝ → Matrix n n ℂ} :
    IsQLLGSolution hbar kappa H ρ₀ ρ ρ' ↔
      ρ 0 = ρ₀ ∧ ∀ t : ℝ,
        (∀ i j : n, HasDerivAt (fun s ↦ ρ s i j) (ρ' t i j) t) ∧
          IsQLLGVelocity hbar kappa H (ρ t) (ρ' t) :=
  and_congr_right' (forall_congr' fun _ ↦ and_congr_left' hasDerivAt_matrix_iff)

private lemma frobenius_norm_lie_le (A B : Matrix n n ℂ) : ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc ‖⁅A, B⁆‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (frobenius_norm_mul A B) (frobenius_norm_mul B A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private lemma eq_zero_on_ball_of_deriv_norm_le {f f' : ℝ → Matrix n n ℂ}
    {t₀ r K : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (ht₀ : f t₀ = 0)
    (hbound : ∀ t ∈ Set.Icc (t₀ - r) (t₀ + r), ‖f' t‖ ≤ K * ‖f t‖)
    {t : ℝ} (ht : t ∈ Set.Icc (t₀ - r) (t₀ + r)) : f t = 0 := by
  have hf_cont : Continuous f := Differentiable.continuous fun s ↦ (hf s).differentiableAt
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  rcases le_total t₀ t with hle | hle
  · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := t₀) (b := t₀ + r)
      hf_cont.continuousOn (fun s _ ↦ (hf s).hasDerivWithinAt) ht₀
      (fun s hs ↦ hbound s ⟨by linarith [hs.1], hs.2.le⟩) t ⟨hle, ht2⟩
  · let g : ℝ → Matrix n n ℂ := fun s ↦ f (2 * t₀ - s)
    let g' : ℝ → Matrix n n ℂ := fun s ↦ -f' (2 * t₀ - s)
    have hg : ∀ s, HasDerivAt g (g' s) s := fun s ↦
      (HasDerivAt.scomp s (hf (2 * t₀ - s)) ((hasDerivAt_id s).const_sub (2 * t₀))).congr_deriv
        (neg_one_smul _ _)
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := t₀) (b := t₀ + r)
      (Differentiable.continuous fun s ↦ (hg s).differentiableAt).continuousOn
      (fun s _ ↦ (hg s).hasDerivWithinAt)
      (by simp only [g, show 2 * t₀ - t₀ = t₀ by ring, ht₀])
      (fun s hs ↦ by
        rw [show ‖g' s‖ = ‖f' (2 * t₀ - s)‖ from norm_neg _]
        exact hbound (2 * t₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (2 * t₀ - t) ⟨by linarith, by linarith⟩
    simpa only [g, show 2 * t₀ - (2 * t₀ - t) = t by ring] using hzero

section TrajectoryProps

variable {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ ρ' : ℝ → Matrix n n ℂ}

/-- Trajectory uniqueness for the quantum Landau–Lifshitz initial-value problem. -/
theorem IsQLLSolution.unique {ρ₁ ρ₂ : ℝ → Matrix n n ℂ}
    (h₁ : IsQLLSolution hbar kappa H ρ₀ ρ₁) (h₂ : IsQLLSolution hbar kappa H ρ₀ ρ₂) :
    ρ₁ = ρ₂ := by
  classical
  funext t
  let E : ℝ → Matrix n n ℂ := fun s ↦ ρ₁ s - ρ₂ s
  let E' : ℝ → Matrix n n ℂ := fun s ↦ qLLRHS hbar kappa H (ρ₁ s) - qLLRHS hbar kappa H (ρ₂ s)
  have hE : ∀ s, HasDerivAt E (E' s) s := fun s ↦ (h₁.hasDerivAt s).sub (h₂.hasDerivAt s)
  have hE0 : E 0 = 0 := by rw [sub_eq_zero, h₁.init, h₂.init]
  let R : ℝ := |t| + 1
  have hc1 : Continuous ρ₁ := Differentiable.continuous fun s ↦ (h₁.hasDerivAt s).differentiableAt
  have hc2 : Continuous ρ₂ := Differentiable.continuous fun s ↦ (h₂.hasDerivAt s).differentiableAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    ((continuous_norm.comp hc1).add (continuous_norm.comp hc2)).continuousOn
  let K : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
    4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * max M 0 * ‖H‖
  have hbound : ∀ s ∈ Set.Icc (0 - R) (0 + R), ‖E' s‖ ≤ K * ‖E s‖ := by
    intro s hs
    have hMs : ‖ρ₁ s‖ + ‖ρ₂ s‖ ≤ max M 0 :=
      ((le_abs_self _).trans (hM s (by simpa using hs))).trans (le_max_left M 0)
    have hsub1 : ⁅ρ₁ s, H⁆ - ⁅ρ₂ s, H⁆ = ⁅E s, H⁆ := by simp only [E, Ring.lie_def]; noncomm_ring
    have hsub2 : ⁅ρ₁ s, ⁅ρ₁ s, H⁆⁆ - ⁅ρ₂ s, ⁅ρ₂ s, H⁆⁆ = ⁅E s, ⁅ρ₁ s, H⁆⁆ + ⁅ρ₂ s, ⁅E s, H⁆⁆ := by
      simp only [E, Ring.lie_def]; noncomm_ring
    rw [show E' s = (Complex.I / (hbar : ℂ)) • ⁅E s, H⁆ -
        ((kappa : ℂ) / (hbar : ℂ)) • (⁅E s, ⁅ρ₁ s, H⁆⁆ + ⁅ρ₂ s, ⁅E s, H⁆⁆) by
      simp only [E', qLLRHS_def, sub_sub_sub_comm, ← smul_sub, hsub1, hsub2]]
    calc ‖(Complex.I / (hbar : ℂ)) • ⁅E s, H⁆ -
          ((kappa : ℂ) / (hbar : ℂ)) • (⁅E s, ⁅ρ₁ s, H⁆⁆ + ⁅ρ₂ s, ⁅E s, H⁆⁆)‖
        ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖E s‖ * ‖H‖) + ‖(kappa : ℂ) / (hbar : ℂ)‖ *
            (2 * ‖E s‖ * (2 * ‖ρ₁ s‖ * ‖H‖) + 2 * ‖ρ₂ s‖ * (2 * ‖E s‖ * ‖H‖)) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le (E s) H
          · rw [norm_smul]; gcongr; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · exact (frobenius_norm_lie_le (E s) ⁅ρ₁ s, H⁆).trans
                (mul_le_mul_of_nonneg_left (frobenius_norm_lie_le (ρ₁ s) H) (by positivity))
            · exact (frobenius_norm_lie_le (ρ₂ s) ⁅E s, H⁆).trans
                (mul_le_mul_of_nonneg_left (frobenius_norm_lie_le (E s) H) (by positivity))
      _ = (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
            4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (‖ρ₁ s‖ + ‖ρ₂ s‖) * ‖H‖) * ‖E s‖ := by ring
      _ ≤ K * ‖E s‖ := by dsimp only [K]; gcongr
  exact sub_eq_zero.mp (eq_zero_on_ball_of_deriv_norm_le hE hE0 hbound
    ⟨by simp [R]; linarith [neg_abs_le t], by simp [R]; linarith [le_abs_self t]⟩)
/-- Conjugate-transpose equivariance of `IsQLLSolution` when $H$ is Hermitian. -/
theorem IsQLLSolution.conjTranspose (hH : H.IsHermitian) (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) :
    IsQLLSolution hbar kappa H ρ₀ᴴ (fun t ↦ (ρ t)ᴴ) :=
  ⟨congr_arg Matrix.conjTranspose hρ.init, fun t ↦ by
    rw [← conjTranspose_qLLRHS hH (ρ t)]; exact matrix_hasDerivAt_conjTranspose (hρ.hasDerivAt t)⟩
/-- Unconditional Hermiticity preservation for `IsQLLSolution`. -/
theorem IsQLLSolution.isHermitian (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : (ρ t).IsHermitian :=
  show (ρ t)ᴴ = ρ t from congr_fun ((hρ₀.eq ▸ hρ.conjTranspose hH).unique hρ) t

private lemma lie_sub_lie_conjTranspose (A B : Matrix n n ℂ) :
    ⁅A, B⁆ - ⁅Aᴴ, Bᴴ⁆ =
      ⁅(1 / 2 : ℝ) • (A + Aᴴ), B - Bᴴ⁆ + ⁅A - Aᴴ, (1 / 2 : ℝ) • (B + Bᴴ)⁆ := by
  ext i j
  simp only [Ring.lie_def, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring

/-- Unconditional Hermiticity preservation for `IsQLLGSolution`. -/
theorem IsQLLGSolution.isHermitian (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : (ρ t).IsHermitian := by
  classical
  let Δ : ℝ → Matrix n n ℂ := fun s ↦ ρ s - (ρ s)ᴴ
  let δ : ℝ → Matrix n n ℂ := fun s ↦ ρ' s - (ρ' s)ᴴ
  have hΔ_deriv : ∀ s, HasDerivAt Δ (δ s) s :=
    fun s ↦ (hρ.hasDerivAt s).sub (matrix_hasDerivAt_conjTranspose (hρ.hasDerivAt s))
  have hρ_cont : Continuous ρ :=
    Differentiable.continuous fun s ↦ (hρ.hasDerivAt s).differentiableAt
  have hΔ_cont : Continuous Δ := Differentiable.continuous fun s ↦ (hΔ_deriv s).differentiableAt
  have hsymm_herm : ∀ A : Matrix n n ℂ, ((1 / 2 : ℝ) • (A + Aᴴ)).IsHermitian := fun A ↦ by
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  let S : Set ℝ := {s : ℝ | Δ s = 0}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; intro t₀ ht₀
    have ht₀_eq : Δ t₀ = 0 := ht₀
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds
      (isOpen_lt (continuous_const.mul (continuous_norm.comp hΔ_cont)) continuous_const)
      (by simp [ht₀_eq] : |kappa| * ‖Δ t₀‖ < (1 / 2 : ℝ)))
    let r : ℝ := ε / 2
    have hsub : Set.Icc (t₀ - r) (t₀ + r) ⊆ Metric.ball t₀ ε := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, show r = ε / 2 from rfl],
        by linarith [hs.2, show r = ε / 2 from rfl]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - r) (b := t₀ + r)).exists_bound_of_continuousOn
      ((((hρ_cont.mul continuous_const).sub (continuous_const.mul hρ_cont)).const_smul
        (Complex.I / (hbar : ℂ))).norm).continuousOn
    let B₀ : ℝ := max B 0
    have hv_bound : ∀ s ∈ Set.Icc (t₀ - r) (t₀ + r), ‖ρ' s‖ ≤ 2 * B₀ := by
      intro s hs
      let M : Matrix n n ℂ := (1 / 2 : ℝ) • (ρ s + (ρ s)ᴴ)
      have hsplit : ρ s = M + (1 / 2 : ℝ) • Δ s := by
        ext i j; simp only [M, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          RCLike.real_smul_eq_coe_mul]; push_cast; ring
      have h1 : ⁅ρ s, ρ' s⁆ = ⁅M, ρ' s⁆ + (1 / 2 : ℝ) • ⁅Δ s, ρ' s⁆ := by
        conv_lhs => rw [hsplit]
        simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_sub]; abel
      have hle1 := frobenius_norm_le_sub_I_mul_lie_of_isHermitian (hsymm_herm (ρ s)) kappa (ρ' s)
      rw [show ρ' s - (Complex.I * (kappa : ℂ)) • ⁅M, ρ' s⁆ =
          (Complex.I / (hbar : ℂ)) • ⁅ρ s, H⁆ +
            (Complex.I * (kappa : ℂ)) • ((1 / 2 : ℝ) • ⁅Δ s, ρ' s⁆) by
        rw [← sub_lie_of_isQLLGVelocity (hρ.isQLLGVelocity s), h1, smul_add]; abel] at hle1
      have hBs : ‖(Complex.I / (hbar : ℂ)) • ⁅ρ s, H⁆‖ ≤ B₀ :=
        ((le_abs_self _).trans (hB s hs)).trans (le_max_left B 0)
      have hκΔ : |kappa| * ‖Δ s‖ ≤ 1 / 2 := le_of_lt (hball (hsub hs))
      have hle2 : ‖ρ' s‖ ≤ B₀ + (1 / 2 : ℝ) * ‖ρ' s‖ := by
        calc ‖ρ' s‖
            ≤ B₀ + ‖Complex.I * (kappa : ℂ)‖ * ((1 / 2 : ℝ) * (2 * ‖Δ s‖ * ‖ρ' s‖)) := by
              refine hle1.trans ((norm_add_le _ _).trans (add_le_add hBs ?_))
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              gcongr; exact frobenius_norm_lie_le (Δ s) (ρ' s)
          _ = B₀ + (|kappa| * ‖Δ s‖) * ‖ρ' s‖ := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; ring
          _ ≤ B₀ + (1 / 2 : ℝ) * ‖ρ' s‖ := by gcongr
      linarith
    let K : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ + 4 * |kappa| * B₀
    have hδ_bound : ∀ s ∈ Set.Icc (t₀ - r) (t₀ + r), ‖δ s‖ ≤ K * ‖Δ s‖ := by
      intro s hs
      let M : Matrix n n ℂ := (1 / 2 : ℝ) • (ρ s + (ρ s)ᴴ)
      let Sv : Matrix n n ℂ := (1 / 2 : ℝ) • (ρ' s + (ρ' s)ᴴ)
      have hSv_norm : ‖Sv‖ ≤ 2 * B₀ := by
        calc ‖Sv‖ ≤ (1 / 2 : ℝ) * (‖ρ' s‖ + ‖(ρ' s)ᴴ‖) := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              gcongr; exact norm_add_le _ _
          _ ≤ 2 * B₀ := by rw [frobenius_norm_conjTranspose]; linarith [hv_bound s hs]
      have hsub1 : ⁅ρ s, H⁆ - ⁅(ρ s)ᴴ, H⁆ = ⁅Δ s, H⁆ := by simp only [Δ, Ring.lie_def]; noncomm_ring
      have hδ_eq : δ s - (Complex.I * (kappa : ℂ)) • ⁅M, δ s⁆ =
          (Complex.I / (hbar : ℂ)) • ⁅Δ s, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅Δ s, Sv⁆ := by
        calc δ s - (Complex.I * (kappa : ℂ)) • ⁅M, δ s⁆
            = (ρ' s - (Complex.I * (kappa : ℂ)) • ⁅ρ s, ρ' s⁆) -
                ((ρ' s)ᴴ - (Complex.I * (kappa : ℂ)) • ⁅(ρ s)ᴴ, (ρ' s)ᴴ⁆) +
                  (Complex.I * (kappa : ℂ)) • ((⁅ρ s, ρ' s⁆ - ⁅(ρ s)ᴴ, (ρ' s)ᴴ⁆) - ⁅M, δ s⁆) := by
              simp only [δ, smul_sub]; abel
          _ = (Complex.I / (hbar : ℂ)) • ⁅Δ s, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅Δ s, Sv⁆ := by
              rw [sub_lie_of_isQLLGVelocity (hρ.isQLLGVelocity s),
                sub_lie_of_isQLLGVelocity ((hρ.isQLLGVelocity s).conjTranspose hH),
                ← smul_sub, hsub1, lie_sub_lie_conjTranspose (ρ s) (ρ' s), add_sub_cancel_left]
      have hle1 := frobenius_norm_le_sub_I_mul_lie_of_isHermitian (hsymm_herm (ρ s)) kappa (δ s)
      rw [hδ_eq] at hle1
      calc ‖δ s‖
          ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖Δ s‖ * ‖H‖) +
              ‖Complex.I * (kappa : ℂ)‖ * (2 * ‖Δ s‖ * ‖Sv‖) := by
            refine hle1.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le (Δ s) H
            · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le (Δ s) Sv
        _ ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖Δ s‖ * ‖H‖) + |kappa| * (2 * ‖Δ s‖ * (2 * B₀)) := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
        _ = K * ‖Δ s‖ := by ring
    refine ⟨r, half_pos hε, fun s hs ↦ eq_zero_on_ball_of_deriv_norm_le hΔ_deriv ht₀_eq hδ_bound ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; exact ⟨by linarith, by linarith⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨isClosed_eq hΔ_cont continuous_const, hS_open⟩
    ⟨0, by change ρ 0 - (ρ 0)ᴴ = 0; rw [hρ.init, hρ₀.eq, sub_self]⟩
  exact (sub_eq_zero.mp (hS_univ ▸ Set.mem_univ t : t ∈ S)).symm
/-- For any `IsQLLGSolution` with Hermitian $H$ and $\rho_0$, $\rho'(t)$ is Hermitian. -/
theorem IsQLLGSolution.isHermitian_deriv (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : (ρ' t).IsHermitian :=
  (hρ.isQLLGVelocity t).isHermitian hH (hρ.isHermitian hH hρ₀ t)
/-- Trajectory uniqueness for the quantum Landau–Lifshitz–Gilbert initial-value problem. -/
theorem IsQLLGSolution.unique {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ → Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (h₁ : IsQLLGSolution hbar kappa H ρ₀ ρ₁ ρ₁')
    (h₂ : IsQLLGSolution hbar kappa H ρ₀ ρ₂ ρ₂') :
    ρ₁ = ρ₂ ∧ ρ₁' = ρ₂' := by
  classical
  have h1_herm := h₁.isHermitian hH hρ₀
  have h2_herm := h₂.isHermitian hH hρ₀
  have hρ_eq : ρ₁ = ρ₂ := by
    funext t
    let R : ℝ := |t| + 1
    have hc2 : Continuous ρ₂ := Differentiable.continuous fun s ↦ (h₂.hasDerivAt s).differentiableAt
    have hlie_cont : Continuous fun s ↦ (Complex.I / (hbar : ℂ)) • ⁅ρ₂ s, H⁆ :=
      ((hc2.mul (continuous_const (y := H))).sub
        ((continuous_const (y := H)).mul hc2)).const_smul (Complex.I / (hbar : ℂ))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hlie_cont.norm.continuousOn
    let B₀ : ℝ := max B 0
    have hv2_bound : ∀ s ∈ Set.Icc (-R) R, ‖ρ₂' s‖ ≤ B₀ := fun s hs ↦ by
      have hle := frobenius_norm_le_sub_I_mul_lie_of_isHermitian (h2_herm s) kappa (ρ₂' s)
      rw [sub_lie_of_isQLLGVelocity (h₂.isQLLGVelocity s)] at hle
      exact hle.trans (((le_abs_self _).trans (hB s hs)).trans (le_max_left B 0))
    let E : ℝ → Matrix n n ℂ := fun s ↦ ρ₁ s - ρ₂ s
    let E' : ℝ → Matrix n n ℂ := fun s ↦ ρ₁' s - ρ₂' s
    have hE : ∀ s, HasDerivAt E (E' s) s := fun s ↦ (h₁.hasDerivAt s).sub (h₂.hasDerivAt s)
    have hE0 : E 0 = 0 := by rw [sub_eq_zero, h₁.init, h₂.init]
    let K : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ + 2 * |kappa| * B₀
    have hbound : ∀ s ∈ Set.Icc (0 - R) (0 + R), ‖E' s‖ ≤ K * ‖E s‖ := fun s hs ↦ by
      have hs' : s ∈ Set.Icc (-R) R := by simpa using hs
      have hsub1 : ⁅ρ₁ s, H⁆ - ⁅ρ₂ s, H⁆ = ⁅E s, H⁆ := by
        simp only [E, Ring.lie_def]; noncomm_ring
      have hsub2 : ⁅ρ₁ s, ρ₁' s⁆ - ⁅ρ₂ s, ρ₂' s⁆ = ⁅ρ₁ s, E' s⁆ + ⁅E s, ρ₂' s⁆ := by
        simp only [E, E', Ring.lie_def]; noncomm_ring
      have hsub_lie : E' s - (Complex.I * (kappa : ℂ)) • ⁅ρ₁ s, E' s⁆ =
          (Complex.I / (hbar : ℂ)) • ⁅E s, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅E s, ρ₂' s⁆ := by
        calc E' s - (Complex.I * (kappa : ℂ)) • ⁅ρ₁ s, E' s⁆
            = (ρ₁' s - (Complex.I * (kappa : ℂ)) • ⁅ρ₁ s, ρ₁' s⁆) -
                (ρ₂' s - (Complex.I * (kappa : ℂ)) • ⁅ρ₂ s, ρ₂' s⁆) +
                (Complex.I * (kappa : ℂ)) • (⁅ρ₁ s, ρ₁' s⁆ - ⁅ρ₂ s, ρ₂' s⁆ - ⁅ρ₁ s, E' s⁆) := by
              simp only [E', smul_sub]; abel
          _ = (Complex.I / (hbar : ℂ)) • ⁅E s, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅E s, ρ₂' s⁆ := by
              rw [sub_lie_of_isQLLGVelocity (h₁.isQLLGVelocity s),
                sub_lie_of_isQLLGVelocity (h₂.isQLLGVelocity s),
                ← smul_sub, hsub1, hsub2, add_sub_cancel_left]
      have hle := frobenius_norm_le_sub_I_mul_lie_of_isHermitian (h1_herm s) kappa (E' s)
      rw [hsub_lie] at hle
      calc ‖E' s‖
          ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖E s‖ * ‖H‖) +
              ‖Complex.I * (kappa : ℂ)‖ * (2 * ‖E s‖ * ‖ρ₂' s‖) := by
            refine hle.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le (E s) H
            · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le (E s) (ρ₂' s)
        _ ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖E s‖ * ‖H‖) + |kappa| * (2 * ‖E s‖ * B₀) := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have := hv2_bound s hs'
            gcongr
        _ = K * ‖E s‖ := by dsimp only [K]; ring
    exact sub_eq_zero.mp (eq_zero_on_ball_of_deriv_norm_le hE hE0 hbound
      ⟨by simp [R]; linarith [neg_abs_le t], by simp [R]; linarith [le_abs_self t]⟩)
  refine ⟨hρ_eq, funext fun t ↦ ?_⟩
  have ht : ρ₂ t = ρ₁ t := (congr_fun hρ_eq t).symm
  exact (h₁.isQLLGVelocity t).unique (h1_herm t) (ht ▸ h₂.isQLLGVelocity t)

private lemma lax_deriv_of_isQLLSolution (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) :
    HasDerivAt ρ ⁅ρ t, qLLGenerator hbar kappa H (ρ t)⁆ t := by
  have hd := hρ.hasDerivAt t; rwa [qLLRHS_eq_lie_qLLGenerator] at hd
private lemma lax_deriv_of_isQLLGSolution (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) :
    HasDerivAt ρ ⁅ρ t, qLLGGenerator hbar kappa H (ρ' t)⁆ t := by
  have hd := hρ.hasDerivAt t; rwa [(hρ.isQLLGVelocity t).eq_lie_qLLGGenerator] at hd

/-- Instantaneous trace-power conservation $\frac{d}{dt}\mathrm{Tr}(\rho(t)^m) = 0$ for q-LL. -/
theorem IsQLLSolution.hasDerivAt_trace_pow [DecidableEq n]
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ((ρ s) ^ m).trace) 0 t :=
  hasDerivAt_trace_pow_of_hasDerivAt_lie (lax_deriv_of_isQLLSolution hρ t) m
/-- Global trace-power conservation $\mathrm{Tr}(\rho(t)^m) = \mathrm{Tr}(\rho_0^m)$ for q-LL. -/
theorem IsQLLSolution.trace_pow_eq [DecidableEq n]
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (m : ℕ) (t : ℝ) : ((ρ t) ^ m).trace = (ρ₀ ^ m).trace :=
  hρ.init ▸ trace_pow_eq_of_forall_hasDerivAt_lie (lax_deriv_of_isQLLSolution hρ) m t
/-- Characteristic-polynomial conservation for `IsQLLSolution`. -/
theorem IsQLLSolution.charpoly_eq [DecidableEq n]
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : (ρ t).charpoly = ρ₀.charpoly :=
  charpoly_eq_of_trace_pow_eq fun m _ _ ↦ hρ.trace_pow_eq m t
/-- Spectrum conservation for `IsQLLSolution`. -/
theorem IsQLLSolution.spectrum_eq [DecidableEq n]
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : spectrum ℂ (ρ t) = spectrum ℂ ρ₀ := by
  ext z; simp only [mem_spectrum_iff_isRoot_charpoly, hρ.charpoly_eq t]
/-- Eigenvalue conservation $\lambda_k(\rho(t)) = \lambda_k(\rho_0)$ for q-LL. -/
theorem IsQLLSolution.eigenvalues_eq [DecidableEq n] (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) :
    (hρ.isHermitian hH hρ₀ t).eigenvalues = hρ₀.eigenvalues :=
  (IsHermitian.eigenvalues_eq_eigenvalues_iff (hρ.isHermitian hH hρ₀ t) hρ₀).mpr (hρ.charpoly_eq t)
/-- Instantaneous eigenvalue conservation $\frac{d}{dt}\lambda_k(\rho(t)) = 0$ for q-LL. -/
theorem IsQLLSolution.hasDerivAt_eigenvalues [DecidableEq n] (hH : H.IsHermitian)
    (hρ₀ : ρ₀.IsHermitian) (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (k : n) (t : ℝ) :
    HasDerivAt (fun s ↦ (hρ.isHermitian hH hρ₀ s).eigenvalues k) 0 t := by
  rw [show (fun s ↦ (hρ.isHermitian hH hρ₀ s).eigenvalues k) = fun _ ↦ hρ₀.eigenvalues k from
    funext fun s ↦ congr_fun (hρ.eigenvalues_eq hH hρ₀ s) k]
  exact hasDerivAt_const t (hρ₀.eigenvalues k)
/-- Instantaneous trace-power conservation $\frac{d}{dt}\mathrm{Tr}(\rho(t)^m) = 0$ for q-LLG. -/
theorem IsQLLGSolution.hasDerivAt_trace_pow [DecidableEq n]
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ((ρ s) ^ m).trace) 0 t :=
  hasDerivAt_trace_pow_of_hasDerivAt_lie (lax_deriv_of_isQLLGSolution hρ t) m
/-- Global trace-power conservation $\mathrm{Tr}(\rho(t)^m) = \mathrm{Tr}(\rho_0^m)$ for q-LLG. -/
theorem IsQLLGSolution.trace_pow_eq [DecidableEq n]
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (m : ℕ) (t : ℝ) :
    ((ρ t) ^ m).trace = (ρ₀ ^ m).trace :=
  hρ.init ▸ trace_pow_eq_of_forall_hasDerivAt_lie (lax_deriv_of_isQLLGSolution hρ) m t
/-- Characteristic-polynomial conservation for `IsQLLGSolution`. -/
theorem IsQLLGSolution.charpoly_eq [DecidableEq n]
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : (ρ t).charpoly = ρ₀.charpoly :=
  charpoly_eq_of_trace_pow_eq fun m _ _ ↦ hρ.trace_pow_eq m t
/-- Spectrum conservation for `IsQLLGSolution`. -/
theorem IsQLLGSolution.spectrum_eq [DecidableEq n]
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : spectrum ℂ (ρ t) = spectrum ℂ ρ₀ := by
  ext z; simp only [mem_spectrum_iff_isRoot_charpoly, hρ.charpoly_eq t]
/-- Eigenvalue conservation $\lambda_k(\rho(t)) = \lambda_k(\rho_0)$ for q-LLG. -/
theorem IsQLLGSolution.eigenvalues_eq [DecidableEq n] (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) :
    (hρ.isHermitian hH hρ₀ t).eigenvalues = hρ₀.eigenvalues :=
  (IsHermitian.eigenvalues_eq_eigenvalues_iff (hρ.isHermitian hH hρ₀ t) hρ₀).mpr (hρ.charpoly_eq t)
/-- Instantaneous eigenvalue conservation $\frac{d}{dt}\lambda_k(\rho(t)) = 0$ for q-LLG. -/
theorem IsQLLGSolution.hasDerivAt_eigenvalues [DecidableEq n] (hH : H.IsHermitian)
    (hρ₀ : ρ₀.IsHermitian) (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (k : n) (t : ℝ) :
    HasDerivAt (fun s ↦ (hρ.isHermitian hH hρ₀ s).eigenvalues k) 0 t := by
  rw [show (fun s ↦ (hρ.isHermitian hH hρ₀ s).eigenvalues k) = fun _ ↦ hρ₀.eigenvalues k from
    funext fun s ↦ congr_fun (hρ.eigenvalues_eq hH hρ₀ s) k]
  exact hasDerivAt_const t (hρ₀.eigenvalues k)
/-- Exact rank conservation $\mathrm{rank}(\rho(t)) = \mathrm{rank}(\rho_0)$ for q-LL. -/
theorem IsQLLSolution.rank_eq (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : (ρ t).rank = ρ₀.rank :=
  rank_eq_of_lax hρ.init (lax_deriv_of_isQLLSolution hρ) (hρ.isHermitian hH hρ₀ t) hρ₀
/-- Positive-semidefiniteness preservation for `IsQLLSolution`. -/
theorem IsQLLSolution.posSemidef (hH : H.IsHermitian) (hρ₀ : ρ₀.PosSemidef)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : (ρ t).PosSemidef :=
  posSemidef_of_lax hρ.init (lax_deriv_of_isQLLSolution hρ)
    (hρ.isHermitian hH hρ₀.isHermitian t) hρ₀
/-- Density-matrix preservation for `IsQLLSolution`. -/
theorem IsQLLSolution.isDensityMatrix (hH : H.IsHermitian) (hρ₀ : IsDensityMatrix ρ₀)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : IsDensityMatrix (ρ t) :=
  isDensityMatrix_of_lax hρ.init (lax_deriv_of_isQLLSolution hρ)
    (hρ.isHermitian hH hρ₀.isHermitian t) hρ₀
/-- Pure-density-matrix preservation for `IsQLLSolution`. -/
theorem IsQLLSolution.isPureDensityMatrix (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) (t : ℝ) : IsPureDensityMatrix (ρ t) :=
  isPureDensityMatrix_of_lax hρ.init (lax_deriv_of_isQLLSolution hρ)
    (hρ.isHermitian hH hρ₀.isHermitian t) hρ₀
/-- Exact rank conservation $\mathrm{rank}(\rho(t)) = \mathrm{rank}(\rho_0)$ for q-LLG. -/
theorem IsQLLGSolution.rank_eq (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : (ρ t).rank = ρ₀.rank :=
  rank_eq_of_lax hρ.init (lax_deriv_of_isQLLGSolution hρ) (hρ.isHermitian hH hρ₀ t) hρ₀
/-- Positive-semidefiniteness preservation for `IsQLLGSolution`. -/
theorem IsQLLGSolution.posSemidef (hH : H.IsHermitian) (hρ₀ : ρ₀.PosSemidef)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : (ρ t).PosSemidef :=
  posSemidef_of_lax hρ.init (lax_deriv_of_isQLLGSolution hρ)
    (hρ.isHermitian hH hρ₀.isHermitian t) hρ₀
/-- Density-matrix preservation for `IsQLLGSolution`. -/
theorem IsQLLGSolution.isDensityMatrix (hH : H.IsHermitian) (hρ₀ : IsDensityMatrix ρ₀)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : IsDensityMatrix (ρ t) :=
  isDensityMatrix_of_lax hρ.init (lax_deriv_of_isQLLGSolution hρ)
    (hρ.isHermitian hH hρ₀.isHermitian t) hρ₀
/-- Pure-density-matrix preservation for `IsQLLGSolution`. -/
theorem IsQLLGSolution.isPureDensityMatrix (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀)
    (hρ : IsQLLGSolution hbar kappa H ρ₀ ρ ρ') (t : ℝ) : IsPureDensityMatrix (ρ t) :=
  isPureDensityMatrix_of_lax hρ.init (lax_deriv_of_isQLLGSolution hρ)
    (hρ.isHermitian hH hρ₀.isHermitian t) hρ₀

/-- Pure-state time-rescaling theorem: if $\rho$ solves q-LL for Hermitian $H$, $\hslash \ne 0$,
and pure $\rho_0$, then $t \mapsto \rho(t / (1 + \kappa^2))$ solves q-LLG. -/
theorem IsQLLSolution.to_isQLLGSolution_of_isPureDensityMatrix
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀)
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) :
    IsQLLGSolution hbar kappa H ρ₀
      (fun t ↦ ρ (t / (1 + kappa ^ 2)))
      (fun t ↦ ((1 + kappa ^ 2)⁻¹ : ℝ) • qLLRHS hbar kappa H (ρ (t / (1 + kappa ^ 2)))) := by
  refine ⟨by dsimp only; rw [zero_div, hρ.init], fun t ↦ ⟨?_, ?_⟩⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ s * (1 + kappa ^ 2)⁻¹) ((1 + kappa ^ 2)⁻¹ : ℝ) t :=
      ((hasDerivAt_id t).mul_const ((1 + kappa ^ 2)⁻¹ : ℝ)).congr_deriv (one_mul _)
    rw [show (fun s : ℝ ↦ ρ (s / (1 + kappa ^ 2))) = fun s ↦ ρ (s * (1 + kappa ^ 2)⁻¹) from
      funext fun s ↦ congr_arg ρ (div_eq_mul_inv s _)]
    exact HasDerivAt.scomp t
      (div_eq_mul_inv t (1 + kappa ^ 2) ▸ hρ.hasDerivAt (t / (1 + kappa ^ 2))) hlin
  · exact (isQLLGVelocity_iff_eq_smul_qLLRHS_of_idempotent hhbar
      (hρ.isPureDensityMatrix hH hρ₀ (t / (1 + kappa ^ 2))).mul_self).mpr rfl

end TrajectoryProps

/-- Concrete positive witness for `IsQLLGVelocity`, `IsQLLSolution`, and `IsQLLGSolution` on
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_isQLLSolution_and_isQLLGSolution_fin_two :
    ∃ (H ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ρ ρ' : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧ IsDensityMatrix ρ₀ ∧
        IsQLLSolution 1 1 H ρ₀ ρ ∧ IsQLLGSolution 1 1 H ρ₀ ρ ρ' := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity (EuclideanSpace.single (0 : Fin 2) 1)
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hcomm : ⁅ρ₀, H⁆ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀, H, Ring.lie_def, Matrix.mul_apply]
  have hrhs : qLLRHS 1 1 H ρ₀ = 0 := by simp [qLLRHS_def, hcomm, Ring.lie_def]
  refine ⟨H, ρ₀, fun _ ↦ ρ₀, fun _ ↦ 0, hH,
    isPureDensityMatrix_single_zero_fin_two.isDensityMatrix,
    ⟨rfl, fun t ↦ by rw [hrhs]; exact hasDerivAt_const t ρ₀⟩,
    ⟨rfl, fun t ↦ ⟨hasDerivAt_const t ρ₀, by simp [isQLLGVelocity_iff, hcomm, Ring.lie_def]⟩⟩⟩
/-- Concrete negative witness for `IsQLLGVelocity`, `IsQLLSolution`, and `IsQLLGSolution` on
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_not_isQLLSolution_and_not_isQLLGSolution_fin_two :
    ∃ (H ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ρ ρ' : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      ¬ IsQLLGVelocity 1 1 H ρ₀ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        ¬ IsQLLSolution 1 1 H ρ₀ ρ ∧ ¬ IsQLLGSolution 1 1 H ρ₀ ρ ρ' := by
  refine ⟨0, 0, fun t ↦ (t : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_, ?_⟩
  · intro hv; have htr := hv.trace_eq_zero; simp [Matrix.trace] at htr
  · intro hsol
    have htr := hsol.hasDerivAt_trace_pow 1 0
    have htr1 : HasDerivAt (fun s : ℝ ↦ ((s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 1).trace) 2 0 := by
      rw [show (fun s : ℝ ↦ ((s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 1).trace) =
          fun s : ℝ ↦ (s : ℂ) * 2 by funext s; simp [Matrix.trace]; ring]
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).mul_const
        (2 : ℂ)
    have h02 : (0 : ℂ) = 2 := htr.unique htr1
    norm_num at h02
  · intro hsol; have htr := (hsol.isQLLGVelocity 0).trace_eq_zero; simp [Matrix.trace] at htr

end TrajectoriesAndConservation

/-! ### Global Existence for q-LL and q-LLG with Arbitrary Hermitian Data -/

section GlobalExistence

private def radialCutoff (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - x))

private lemma radialCutoff_nonneg (R x : ℝ) : 0 ≤ radialCutoff R x := le_max_left _ _

private lemma radialCutoff_le_one (R x : ℝ) : radialCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_one_of_le {R x : ℝ} (hx : x ≤ R) : radialCutoff R x = 1 := by
  rw [radialCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma radialCutoff_eq_zero_of_le {R x : ℝ} (hx : R + 1 ≤ x) : radialCutoff R x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma abs_radialCutoff_sub_le (R x y : ℝ) :
    |radialCutoff R x - radialCutoff R y| ≤ |x - y| := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;>
      rw [abs_le] <;> constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      rw [abs_le] <;> constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  refine (hmax _ _).trans ((hmin _ _).trans ?_)
  rw [show (R + 1 - x) - (R + 1 - y) = -(x - y) by ring, abs_neg]

private lemma lipschitzWith_radialCutoff_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {R B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hbound : ∀ x : E, ‖x‖ ≤ R + 1 → ‖f x‖ ≤ B)
    (hlip : ∀ x y : E, ‖x‖ ≤ R + 1 → ‖y‖ ≤ R + 1 → ‖f x - f y‖ ≤ L * ‖x - y‖) :
    LipschitzWith (Real.toNNReal (B + L)) (fun x : E ↦ radialCutoff R ‖x‖ • f x) := by
  rw [lipschitzWith_iff_norm_sub_le, Real.coe_toNNReal (B + L) (add_nonneg hB hL)]
  have hhalf : ∀ u w : E, ‖u‖ ≤ R + 1 →
      ‖radialCutoff R ‖u‖ • f u - radialCutoff R ‖w‖ • f w‖ ≤ (B + L) * ‖u - w‖ := by
    intro u w hu
    rcases le_or_gt ‖w‖ (R + 1) with hw | hw
    · rw [show radialCutoff R ‖u‖ • f u - radialCutoff R ‖w‖ • f w =
          (radialCutoff R ‖u‖ - radialCutoff R ‖w‖) • f u +
            radialCutoff R ‖w‖ • (f u - f w) by rw [sub_smul, smul_sub]; abel]
      calc ‖(radialCutoff R ‖u‖ - radialCutoff R ‖w‖) • f u +
            radialCutoff R ‖w‖ • (f u - f w)‖
          ≤ |radialCutoff R ‖u‖ - radialCutoff R ‖w‖| * ‖f u‖ +
              |radialCutoff R ‖w‖| * ‖f u - f w‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |‖u‖ - ‖w‖| * B + 1 * (L * ‖u - w‖) := by
            exact add_le_add
              (mul_le_mul (abs_radialCutoff_sub_le R ‖u‖ ‖w‖) (hbound u hu)
                (norm_nonneg _) (abs_nonneg _))
              (mul_le_mul (abs_le.mpr ⟨by linarith [radialCutoff_nonneg R ‖w‖],
                radialCutoff_le_one R ‖w‖⟩) (hlip u w hu hw) (norm_nonneg _) zero_le_one)
        _ ≤ ‖u - w‖ * B + 1 * (L * ‖u - w‖) :=
            add_le_add (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u w) hB) le_rfl
        _ = (B + L) * ‖u - w‖ := by ring
    · rw [radialCutoff_eq_zero_of_le hw.le, zero_smul, sub_zero,
        show radialCutoff R ‖u‖ = radialCutoff R ‖u‖ - radialCutoff R ‖w‖ by
          rw [radialCutoff_eq_zero_of_le hw.le, sub_zero], norm_smul, Real.norm_eq_abs]
      calc |radialCutoff R ‖u‖ - radialCutoff R ‖w‖| * ‖f u‖
          ≤ |‖u‖ - ‖w‖| * B :=
            mul_le_mul (abs_radialCutoff_sub_le R _ _) (hbound u hu) (norm_nonneg _) (abs_nonneg _)
        _ ≤ ‖u - w‖ * B := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u w) hB
        _ ≤ (B + L) * ‖u - w‖ := by nlinarith [norm_nonneg (u - w)]
  intro x y
  change ‖radialCutoff R ‖x‖ • f x - radialCutoff R ‖y‖ • f y‖ ≤ (B + L) * ‖x - y‖
  rcases le_or_gt ‖x‖ (R + 1) with hx | hx
  · exact hhalf x y hx
  · rcases le_or_gt ‖y‖ (R + 1) with hy | hy
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hhalf y x hy
    · rw [radialCutoff_eq_zero_of_le hx.le, radialCutoff_eq_zero_of_le hy.le, zero_smul,
        zero_smul, sub_self, norm_zero]
      positivity

private lemma norm_sq_eq_re_trace_pow_two {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ‖M‖ ^ 2 = RCLike.re ((M ^ 2).trace) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) M, frobenius_inner_eq_trace_conjTranspose_mul,
    hM.eq, sq]

private lemma real_smul_lie {n : Type*} [Fintype n] (r : ℝ) (A B : Matrix n n ℂ) :
    r • ⁅A, B⁆ = ⁅A, r • B⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma norm_qLLRHS_le {n : Type*} [Fintype n] (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) :
    ‖qLLRHS hbar kappa H ρ‖ ≤
      2 * ‖Complex.I / (hbar : ℂ)‖ * ‖ρ‖ * ‖H‖ +
        4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * ‖ρ‖ ^ 2 * ‖H‖ := by
  rw [qLLRHS_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    calc ‖Complex.I / (hbar : ℂ)‖ * ‖⁅ρ, H⁆‖
        ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖ρ‖ * ‖H‖) := by
          gcongr; exact frobenius_norm_lie_le ρ H
      _ = 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖ρ‖ * ‖H‖ := by ring
  · rw [norm_smul]
    calc ‖(kappa : ℂ) / (hbar : ℂ)‖ * ‖⁅ρ, ⁅ρ, H⁆⁆‖
        ≤ ‖(kappa : ℂ) / (hbar : ℂ)‖ * (2 * ‖ρ‖ * (2 * ‖ρ‖ * ‖H‖)) := by
          gcongr
          exact (frobenius_norm_lie_le ρ ⁅ρ, H⁆).trans
            (mul_le_mul_of_nonneg_left (frobenius_norm_lie_le ρ H) (by positivity))
      _ = 4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * ‖ρ‖ ^ 2 * ‖H‖ := by ring

private lemma norm_qLLRHS_sub_le {n : Type*} [Fintype n] (hbar kappa : ℝ)
    (H ρ₁ ρ₂ : Matrix n n ℂ) :
    ‖qLLRHS hbar kappa H ρ₁ - qLLRHS hbar kappa H ρ₂‖ ≤
      (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
        4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (‖ρ₁‖ + ‖ρ₂‖) * ‖H‖) * ‖ρ₁ - ρ₂‖ := by
  let E : Matrix n n ℂ := ρ₁ - ρ₂
  have hsub1 : ⁅ρ₁, H⁆ - ⁅ρ₂, H⁆ = ⁅E, H⁆ := by simp only [E, Ring.lie_def]; noncomm_ring
  have hsub2 : ⁅ρ₁, ⁅ρ₁, H⁆⁆ - ⁅ρ₂, ⁅ρ₂, H⁆⁆ = ⁅E, ⁅ρ₁, H⁆⁆ + ⁅ρ₂, ⁅E, H⁆⁆ := by
    simp only [E, Ring.lie_def]; noncomm_ring
  rw [show qLLRHS hbar kappa H ρ₁ - qLLRHS hbar kappa H ρ₂ =
      (Complex.I / (hbar : ℂ)) • ⁅E, H⁆ -
        ((kappa : ℂ) / (hbar : ℂ)) • (⁅E, ⁅ρ₁, H⁆⁆ + ⁅ρ₂, ⁅E, H⁆⁆) by
    simp only [qLLRHS_def, sub_sub_sub_comm, ← smul_sub, hsub1, hsub2]]
  calc ‖(Complex.I / (hbar : ℂ)) • ⁅E, H⁆ -
        ((kappa : ℂ) / (hbar : ℂ)) • (⁅E, ⁅ρ₁, H⁆⁆ + ⁅ρ₂, ⁅E, H⁆⁆)‖
      ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖E‖ * ‖H‖) + ‖(kappa : ℂ) / (hbar : ℂ)‖ *
          (2 * ‖E‖ * (2 * ‖ρ₁‖ * ‖H‖) + 2 * ‖ρ₂‖ * (2 * ‖E‖ * ‖H‖)) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le E H
        · rw [norm_smul]; gcongr; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (frobenius_norm_lie_le E ⁅ρ₁, H⁆).trans
              (mul_le_mul_of_nonneg_left (frobenius_norm_lie_le ρ₁ H) (by positivity))
          · exact (frobenius_norm_lie_le ρ₂ ⁅E, H⁆).trans
              (mul_le_mul_of_nonneg_left (frobenius_norm_lie_le E H) (by positivity))
    _ = (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
          4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (‖ρ₁‖ + ‖ρ₂‖) * ‖H‖) * ‖E‖ := by ring

/-- Global trajectory existence for the q-LL initial-value problem with arbitrary Hermitian
Hamiltonian $H$ and Hermitian initial state $\rho_0$. -/
theorem exists_isQLLSolution_of_isHermitian {n : Type*} [Fintype n] (hbar kappa : ℝ)
    {H ρ₀ : Matrix n n ℂ} (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian) :
    ∃ ρ : ℝ → Matrix n n ℂ, IsQLLSolution hbar kappa H ρ₀ ρ := by
  classical
  let R : ℝ := ‖ρ₀‖ + 1
  have hR1 : 0 ≤ R + 1 := by positivity
  let B : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * (R + 1) * ‖H‖ +
    4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (R + 1) ^ 2 * ‖H‖
  let L : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
    8 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (R + 1) * ‖H‖
  let v : Matrix n n ℂ → Matrix n n ℂ := fun M ↦ radialCutoff R ‖M‖ • qLLRHS hbar kappa H M
  have hv : LipschitzWith (Real.toNNReal (B + L)) v :=
    lipschitzWith_radialCutoff_smul (by positivity) (by positivity)
      (fun M hM ↦ (norm_qLLRHS_le hbar kappa H M).trans (by dsimp only [B]; gcongr))
      (fun M₁ M₂ hM₁ hM₂ ↦ (norm_qLLRHS_sub_le hbar kappa H M₁ M₂).trans (by
        dsimp only [L]
        have hsum : ‖M₁‖ + ‖M₂‖ ≤ 2 * (R + 1) := by linarith
        calc (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
              4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (‖M₁‖ + ‖M₂‖) * ‖H‖) * ‖M₁ - M₂‖
            ≤ (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
                4 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (2 * (R + 1)) * ‖H‖) * ‖M₁ - M₂‖ := by gcongr
          _ = (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
                8 * ‖(kappa : ℂ) / (hbar : ℂ)‖ * (R + 1) * ‖H‖) * ‖M₁ - M₂‖ := by ring))
  let ρ : ℝ → Matrix n n ℂ := fun t ↦ TauCeti.flowOfLipschitz v hv t ρ₀
  have hρ_init : ρ 0 = ρ₀ := _root_.Flow.map_zero_apply _ ρ₀
  have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (v (ρ t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hv ρ₀
  have hv_adj : ∀ M : Matrix n n ℂ, (v M)ᴴ = v (Mᴴ) := fun M ↦ by
    simp only [v, conjTranspose_smul, star_trivial, frobenius_norm_conjTranspose,
      conjTranspose_qLLRHS hH]
  have hρ_herm : ∀ t : ℝ, (ρ t).IsHermitian := fun t ↦ by
    have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ (ρ u)ᴴ) (v ((ρ s)ᴴ)) s := fun s ↦ by
      rw [← hv_adj (ρ s)]
      exact matrix_hasDerivAt_conjTranspose (hρ_deriv s)
    have heq := TauCeti.eq_flowOfLipschitz hv hγ_deriv t
    rw [show (ρ 0)ᴴ = ρ₀ by rw [hρ_init, hρ₀.eq]] at heq
    exact heq
  have hlax : ∀ t : ℝ,
      HasDerivAt ρ ⁅ρ t, radialCutoff R ‖ρ t‖ • qLLGenerator hbar kappa H (ρ t)⁆ t :=
    fun t ↦ by
      rw [← real_smul_lie, ← qLLRHS_eq_lie_qLLGenerator]
      exact hρ_deriv t
  have hnorm : ∀ t : ℝ, ‖ρ t‖ = ‖ρ₀‖ := fun t ↦ by
    have htr : ((ρ t) ^ 2).trace = (ρ₀ ^ 2).trace :=
      hρ_init ▸ trace_pow_eq_of_forall_hasDerivAt_lie hlax 2 t
    have hsq : ‖ρ t‖ ^ 2 = ‖ρ₀‖ ^ 2 := by
      rw [norm_sq_eq_re_trace_pow_two (hρ_herm t), norm_sq_eq_re_trace_pow_two hρ₀, htr]
    nlinarith [norm_nonneg (ρ t), norm_nonneg ρ₀]
  refine ⟨ρ, isQLLSolution_iff.mpr ⟨hρ_init, fun t ↦ ?_⟩⟩
  have hd := hρ_deriv t
  rwa [show v (ρ t) = qLLRHS hbar kappa H (ρ t) by
    dsimp only [v]
    rw [radialCutoff_eq_one_of_le (by rw [hnorm t]; dsimp only [R]; linarith), one_smul]] at hd

private noncomputable def symmPart {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • (M + Mᴴ)

private lemma isHermitian_symmPart {n : Type*} (M : Matrix n n ℂ) :
    (symmPart M).IsHermitian := by
  rw [IsHermitian, symmPart, conjTranspose_smul, star_trivial, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm]

private lemma symmPart_conjTranspose {n : Type*} (M : Matrix n n ℂ) :
    symmPart (Mᴴ) = symmPart M := by
  simp only [symmPart, conjTranspose_conjTranspose, add_comm]

private lemma symmPart_eq_self {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    symmPart M = M := by
  ext i j
  simp only [symmPart, Matrix.smul_apply, Matrix.add_apply, hM.eq, RCLike.real_smul_eq_coe_mul]
  push_cast; ring

private lemma symmPart_sub {n : Type*} (M₁ M₂ : Matrix n n ℂ) :
    symmPart M₁ - symmPart M₂ = symmPart (M₁ - M₂) := by
  simp only [symmPart, conjTranspose_sub, ← smul_sub, add_sub_add_comm]

private lemma norm_symmPart_le {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    ‖symmPart M‖ ≤ ‖M‖ := by
  rw [symmPart, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * ‖M + Mᴴ‖
      ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᴴ‖) := by gcongr; exact norm_add_le _ _
    _ = ‖M‖ := by rw [frobenius_norm_conjTranspose]; ring

private lemma exists_isQLLGVelocity_of_isHermitian {n : Type*} [Fintype n]
    (hbar kappa : ℝ) (H : Matrix n n ℂ) {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ∃ v : Matrix n n ℂ, IsQLLGVelocity hbar kappa H M v := by
  classical
  let T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X ↦ X - (Complex.I * (kappa : ℂ)) • ⁅M, X⁆
      map_add' := fun X Y ↦ by
        simp only [Ring.lie_def, Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub,
          sub_add_sub_comm]
      map_smul' := fun c X ↦ by
        simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply,
          smul_comm c (Complex.I * (kappa : ℂ))] }
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun X hX ↦ by
    change X - (Complex.I * (kappa : ℂ)) • ⁅M, X⁆ = 0 at hX
    exact norm_le_zero_iff.mp (by
      simpa only [hX, norm_zero] using frobenius_norm_le_sub_I_mul_lie_of_isHermitian hM kappa X)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    ((Complex.I / (hbar : ℂ)) • ⁅M, H⁆)
  exact ⟨v, isQLLGVelocity_iff.mpr (sub_eq_iff_eq_add.mp hv)⟩

private noncomputable def qllgVel {n : Type*} [Fintype n]
    (hbar kappa : ℝ) (H M : Matrix n n ℂ) : Matrix n n ℂ :=
  Classical.choose (exists_isQLLGVelocity_of_isHermitian hbar kappa H (isHermitian_symmPart M))

private lemma qllgVel_spec {n : Type*} [Fintype n]
    (hbar kappa : ℝ) (H M : Matrix n n ℂ) :
    IsQLLGVelocity hbar kappa H (symmPart M) (qllgVel hbar kappa H M) :=
  Classical.choose_spec
    (exists_isQLLGVelocity_of_isHermitian hbar kappa H (isHermitian_symmPart M))

private lemma qllgVel_conjTranspose {n : Type*} [Fintype n] {hbar kappa : ℝ}
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (M : Matrix n n ℂ) :
    (qllgVel hbar kappa H M)ᴴ = qllgVel hbar kappa H (Mᴴ) := by
  have h1 : (qllgVel hbar kappa H M)ᴴ = qllgVel hbar kappa H M :=
    (qllgVel_spec hbar kappa H M).isHermitian hH (isHermitian_symmPart M)
  have h2 : qllgVel hbar kappa H (Mᴴ) = qllgVel hbar kappa H M := by
    have hsp := qllgVel_spec hbar kappa H (Mᴴ)
    rw [symmPart_conjTranspose] at hsp
    exact hsp.unique (isHermitian_symmPart M) (qllgVel_spec hbar kappa H M)
  exact h1.trans h2.symm

private lemma norm_qllgVel_le {n : Type*} [Fintype n]
    (hbar kappa : ℝ) (H M : Matrix n n ℂ) :
    ‖qllgVel hbar kappa H M‖ ≤ 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ * ‖M‖ := by
  have hle := frobenius_norm_le_sub_I_mul_lie_of_isHermitian (isHermitian_symmPart M) kappa
    (qllgVel hbar kappa H M)
  rw [sub_lie_of_isQLLGVelocity (qllgVel_spec hbar kappa H M), norm_smul] at hle
  calc ‖qllgVel hbar kappa H M‖
      ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖symmPart M‖ * ‖H‖) :=
        hle.trans (mul_le_mul_of_nonneg_left (frobenius_norm_lie_le (symmPart M) H) (by positivity))
    _ ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖M‖ * ‖H‖) := by
        gcongr; exact norm_symmPart_le M
    _ = 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ * ‖M‖ := by ring

private lemma norm_qllgVel_sub_le {n : Type*} [Fintype n]
    (hbar kappa : ℝ) (H M₁ M₂ : Matrix n n ℂ) :
    ‖qllgVel hbar kappa H M₁ - qllgVel hbar kappa H M₂‖ ≤
      (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
        2 * |kappa| * ‖qllgVel hbar kappa H M₂‖) * ‖M₁ - M₂‖ := by
  let S₁ := symmPart M₁
  let S₂ := symmPart M₂
  let ΔS := S₁ - S₂
  let v₁ := qllgVel hbar kappa H M₁
  let v₂ := qllgVel hbar kappa H M₂
  let Δv := v₁ - v₂
  have hsub1 : ⁅S₁, H⁆ - ⁅S₂, H⁆ = ⁅ΔS, H⁆ := by simp only [ΔS, Ring.lie_def]; noncomm_ring
  have hsub2 : ⁅S₁, v₁⁆ - ⁅S₂, v₂⁆ = ⁅S₁, Δv⁆ + ⁅ΔS, v₂⁆ := by
    simp only [ΔS, Δv, Ring.lie_def]; noncomm_ring
  have hsub_lie : Δv - (Complex.I * (kappa : ℂ)) • ⁅S₁, Δv⁆ =
      (Complex.I / (hbar : ℂ)) • ⁅ΔS, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ΔS, v₂⁆ := by
    calc Δv - (Complex.I * (kappa : ℂ)) • ⁅S₁, Δv⁆
        = (v₁ - (Complex.I * (kappa : ℂ)) • ⁅S₁, v₁⁆) -
            (v₂ - (Complex.I * (kappa : ℂ)) • ⁅S₂, v₂⁆) +
            (Complex.I * (kappa : ℂ)) • (⁅S₁, v₁⁆ - ⁅S₂, v₂⁆ - ⁅S₁, Δv⁆) := by
          simp only [Δv, smul_sub]; abel
      _ = (Complex.I / (hbar : ℂ)) • ⁅ΔS, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ΔS, v₂⁆ := by
          rw [sub_lie_of_isQLLGVelocity (qllgVel_spec hbar kappa H M₁),
            sub_lie_of_isQLLGVelocity (qllgVel_spec hbar kappa H M₂),
            ← smul_sub, hsub1, hsub2, add_sub_cancel_left]
  have hle := frobenius_norm_le_sub_I_mul_lie_of_isHermitian (isHermitian_symmPart M₁) kappa Δv
  rw [hsub_lie] at hle
  have hΔS : ‖ΔS‖ ≤ ‖M₁ - M₂‖ := by
    change ‖symmPart M₁ - symmPart M₂‖ ≤ ‖M₁ - M₂‖
    rw [symmPart_sub]; exact norm_symmPart_le (M₁ - M₂)
  calc ‖Δv‖
      ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖ΔS‖ * ‖H‖) +
          ‖Complex.I * (kappa : ℂ)‖ * (2 * ‖ΔS‖ * ‖v₂‖) := by
        refine hle.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le ΔS H
        · rw [norm_smul]; gcongr; exact frobenius_norm_lie_le ΔS v₂
    _ = (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ + 2 * |kappa| * ‖v₂‖) * ‖ΔS‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    _ ≤ (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ + 2 * |kappa| * ‖v₂‖) * ‖M₁ - M₂‖ := by
        gcongr

/-- Global trajectory existence for the q-LLG initial-value problem with arbitrary Hermitian
Hamiltonian $H$ and Hermitian initial state $\rho_0$. -/
theorem exists_isQLLGSolution_of_isHermitian {n : Type*} [Fintype n] (hbar kappa : ℝ)
    {H ρ₀ : Matrix n n ℂ} (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian) :
    ∃ ρ ρ' : ℝ → Matrix n n ℂ, IsQLLGSolution hbar kappa H ρ₀ ρ ρ' := by
  classical
  let R : ℝ := ‖ρ₀‖ + 1
  have hR1 : 0 ≤ R + 1 := by positivity
  let B : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ * (R + 1)
  let L : ℝ := 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ + 2 * |kappa| * B
  let w : Matrix n n ℂ → Matrix n n ℂ :=
    fun M ↦ radialCutoff R ‖M‖ • qllgVel hbar kappa H M
  have hw : LipschitzWith (Real.toNNReal (B + L)) w :=
    lipschitzWith_radialCutoff_smul (by positivity) (by positivity)
      (fun M hM ↦ (norm_qllgVel_le hbar kappa H M).trans (by dsimp only [B]; gcongr))
      (fun M₁ M₂ _ hM₂ ↦ (norm_qllgVel_sub_le hbar kappa H M₁ M₂).trans (by
        have hM₂B : ‖qllgVel hbar kappa H M₂‖ ≤ B :=
          (norm_qllgVel_le hbar kappa H M₂).trans (by dsimp only [B]; gcongr)
        dsimp only [L]; gcongr))
  let ρ : ℝ → Matrix n n ℂ := fun t ↦ TauCeti.flowOfLipschitz w hw t ρ₀
  have hρ_init : ρ 0 = ρ₀ := _root_.Flow.map_zero_apply _ ρ₀
  have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (w (ρ t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hw ρ₀
  have hw_adj : ∀ M : Matrix n n ℂ, (w M)ᴴ = w (Mᴴ) := fun M ↦ by
    simp only [w, conjTranspose_smul, star_trivial, frobenius_norm_conjTranspose,
      qllgVel_conjTranspose hH]
  have hρ_herm : ∀ t : ℝ, (ρ t).IsHermitian := fun t ↦ by
    have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ (ρ u)ᴴ) (w ((ρ s)ᴴ)) s := fun s ↦ by
      rw [← hw_adj (ρ s)]
      exact matrix_hasDerivAt_conjTranspose (hρ_deriv s)
    have heq := TauCeti.eq_flowOfLipschitz hw hγ_deriv t
    rw [show (ρ 0)ᴴ = ρ₀ by rw [hρ_init, hρ₀.eq]] at heq
    exact heq
  have hvel : ∀ t : ℝ, IsQLLGVelocity hbar kappa H (ρ t) (qllgVel hbar kappa H (ρ t)) :=
    fun t ↦ by
      have hsp := qllgVel_spec hbar kappa H (ρ t)
      rwa [symmPart_eq_self (hρ_herm t)] at hsp
  have hlax : ∀ t : ℝ, HasDerivAt ρ
      ⁅ρ t, radialCutoff R ‖ρ t‖ • qLLGGenerator hbar kappa H (qllgVel hbar kappa H (ρ t))⁆ t :=
    fun t ↦ by
      rw [← real_smul_lie, ← (hvel t).eq_lie_qLLGGenerator]
      exact hρ_deriv t
  have hnorm : ∀ t : ℝ, ‖ρ t‖ = ‖ρ₀‖ := fun t ↦ by
    have htr : ((ρ t) ^ 2).trace = (ρ₀ ^ 2).trace :=
      hρ_init ▸ trace_pow_eq_of_forall_hasDerivAt_lie hlax 2 t
    have hsq : ‖ρ t‖ ^ 2 = ‖ρ₀‖ ^ 2 := by
      rw [norm_sq_eq_re_trace_pow_two (hρ_herm t), norm_sq_eq_re_trace_pow_two hρ₀, htr]
    nlinarith [norm_nonneg (ρ t), norm_nonneg ρ₀]
  refine ⟨ρ, fun t ↦ qllgVel hbar kappa H (ρ t), isQLLGSolution_iff.mpr ⟨hρ_init, fun t ↦ ⟨?_,
    hvel t⟩⟩⟩
  have hd := hρ_deriv t
  rwa [show w (ρ t) = qllgVel hbar kappa H (ρ t) by
    dsimp only [w]
    rw [radialCutoff_eq_one_of_le (by rw [hnorm t]; dsimp only [R]; linarith), one_smul]] at hd

end GlobalExistence

end Papers.arxiv_2508_21200
