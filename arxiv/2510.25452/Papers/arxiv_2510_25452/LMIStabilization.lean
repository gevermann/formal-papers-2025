module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, Tren M.
   J. T. Baltussen, W. P. M. H. Heemels, "Data-Driven Stabilization Using Prior Knowledge on
   Stabilizability and Controllability", arXiv:2510.25452 (v1),
   https://arxiv.org/abs/2510.25452, DOI: https://doi.org/10.1109/TAC.2026.3740618. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2510_25452.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Analysis.Matrix.SchurLoewner
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.DiscreteH2.LqrSdp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Data-Driven Stabilization LMI, Subspace Perturbation Lemmas, and Motivating Example

This module formalizes the foundational data-driven stabilization results and motivating
counterexamples for `arXiv:2510.25452v1` (*Data-Driven Stabilization Using Prior Knowledge on
Stabilizability and Controllability*):

1. **Data-driven stabilization LMI** (`add_mul_eq_zero_of_forall_mem_sigmaD_isSchurStable`,
   `forall_mem_sigmaD_isSchurStable_iff_eq_mul_inv`,
   `isInformativeForStabilization_iff_exists_lmi`, `rank_eq_of_isInformativeForStabilization`):
   every stabilizing gain for $\Sigma_{\mathcal{D}}$ annihilates the homogeneous nullspace
   $\Sigma_{\mathcal{D}}^0$, and informativity for stabilization (together with exact gain
   parametrization $K = U_- \Theta (X_- \Theta)^{-1}$) is equivalent to feasibility of the
   data-driven LMI, forcing $\mathrm{rank}(X_-) = n$.
2. **Subspace perturbation and power-invariance lemmas** (`forall_range_mulVec_le_iff`,
   `pow_mulVec_mem_of_le_finrank`): robust range inclusion under bounded $\ell^2$-operator-norm
   perturbations and Cayley--Hamilton finite-horizon invariance of $M^k v \in \mathcal{V}$.
3. **Motivating example and non-quadratic-stabilizability remark** (`mem_sigmaD_ex1_iff`,
   `rank_ex1Xminus`, `not_isInformativeForStabilization_ex1`,
   `mem_sigmaD_inter_sigmaStab_ex1_iff`, `ex1_closedLoop_isSchurStable`,
   `isPkInformative_sigmaStab_ex1`, `not_exists_common_lyapunov_ex1`,
   `not_exists_common_lyapunov_ex1K`): a rank-deficient dataset that fails informativity for
   stabilization yet is $\Sigma_{\mathrm{stab}}$-informative via $K = [-1\ \ 0]$, while admitting
   no common quadratic Lyapunov certificate $P > 0$.

## Main declarations

* `add_mul_eq_zero_of_forall_mem_sigmaD_isSchurStable`
* `forall_mem_sigmaD_isSchurStable_iff_eq_mul_inv`
* `isInformativeForStabilization_iff_exists_lmi`
* `rank_eq_of_isInformativeForStabilization`
* `forall_range_mulVec_le_iff`
* `pow_mulVec_mem_of_le_finrank`
* `ex1Uminus`, `ex1Xminus`, `ex1Xplus`, `ex1K`
* `mem_sigmaD_ex1_iff`, `rank_ex1Xminus`, `not_isInformativeForStabilization_ex1`,
  `mem_sigmaD_inter_sigmaStab_ex1_iff`, `ex1_closedLoop_isSchurStable`,
  `isPkInformative_sigmaStab_ex1`, `not_exists_common_lyapunov_ex1`,
  `not_exists_common_lyapunov_ex1K`

## Source correspondence

Corresponds to `arXiv:2510.25452`:
* `problem_formulation.tex:68-82` (`\label{prop:1}`, `\label{eq:dd_lmi}`, and the necessary rank
  condition at `problem_formulation.tex:81`, citing `[van2020data, Thm. 17]` and
  `[van2020data, Lem. 15]` at `stabilizability.tex:27, 107`).
* `problem_formulation.tex:117-151` (`\label{ex:1}`) and `stabilizability.tex:916-951`
  (`\label{eq:cl_system_ex1}`, `\label{eq:ex1_Lyap}`).
* `stabilizability.tex:32-60` (`\label{lem:imker_all}`) and `stabilizability.tex:82-102`
  (`\label{lem:imX_-imX_+}`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_25452

/-! ### 1. Data-driven stabilization LMI -/

section LmiCharacterization

private lemma abs_trace_le_of_isSchurStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSchurStable) :
    |A.trace| ≤ (n : ℝ) := by
  have hdisk : A.charpoly.HasRootsInUnitDisk :=
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mp hA
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have htr : (A.trace : ℂ) = Aℂ.trace := by
    simp [Aℂ, Matrix.trace]
  have hroots : ∀ z ∈ Aℂ.charpoly.roots, ‖z‖ ≤ 1 := by
    intro z hz
    have hrt : Polynomial.IsRoot Aℂ.charpoly z := (Polynomial.mem_roots'.mp hz).2
    have haev : Polynomial.aeval z A.charpoly = 0 := by
      have hchar : Aℂ.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map A _
      rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hrt
      exact hrt
    exact ((Polynomial.hasRootsInUnitDisk_iff.mp hdisk) z haev).le
  have hnorm_tr : ‖(A.trace : ℂ)‖ ≤ (Aℂ.charpoly.roots.card : ℝ) := by
    rw [htr, Matrix.trace_eq_sum_roots_charpoly Aℂ]
    refine (norm_multiset_sum_le _).trans ?_
    have hsum : (Aℂ.charpoly.roots.map norm).sum ≤ (Aℂ.charpoly.roots.map norm).card • (1 : ℝ) :=
      Multiset.sum_le_card_nsmul _ 1 fun r hr ↦ by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
        exact hroots z hz
    simpa only [Multiset.card_map, nsmul_eq_mul, mul_one] using hsum
  have hcard : Aℂ.charpoly.roots.card ≤ n := by
    calc Aℂ.charpoly.roots.card
        ≤ Aℂ.charpoly.natDegree := Polynomial.card_roots' _
      _ = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hle : |A.trace| ≤ (Aℂ.charpoly.roots.card : ℝ) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_tr
  exact hle.trans (by exact_mod_cast hcard)

/-- If a feedback gain `K` stabilizes all systems in `SigmaD Xminus Uminus Xplus` (and
`(Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus`), then `A₀ + B₀ * K = 0` for every
`(A₀, B₀) ∈ SigmaDZero Xminus Uminus`. -/
theorem add_mul_eq_zero_of_forall_mem_sigmaD_isSchurStable {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrueD : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus)
    {K : Matrix (Fin m) (Fin n) ℝ}
    (hstab : ∀ p ∈ SigmaD Xminus Uminus Xplus, (p.1 + p.2 * K).IsSchurStable) :
    ∀ p₀ ∈ SigmaDZero Xminus Uminus, p₀.1 + p₀.2 * K = 0 := by
  rintro ⟨A₀, B₀⟩ hp₀
  let D : Matrix (Fin n) (Fin n) ℝ := A₀ + B₀ * K
  let M : Matrix (Fin n) (Fin n) ℝ := Atrue + Btrue * K
  let H : Matrix (Fin n) (Fin n) ℝ := Dᵀ * D
  have htr_bound : ∀ α : ℝ, |M.trace + α * H.trace| ≤ (n : ℝ) := by
    intro α
    have hmem0 : (α • (Dᵀ * A₀), α • (Dᵀ * B₀)) ∈ SigmaDZero Xminus Uminus :=
      smul_mem_sigmaDZero α (mul_mem_sigmaDZero Dᵀ hp₀)
    have hmemD : (Atrue + α • (Dᵀ * A₀), Btrue + α • (Dᵀ * B₀)) ∈
        SigmaD Xminus Uminus Xplus :=
      (add_mem_sigmaD_iff htrueD).mpr hmem0
    have hschur := hstab _ hmemD
    have heq : (Atrue + α • (Dᵀ * A₀)) + (Btrue + α • (Dᵀ * B₀)) * K = M + α • H := by
      dsimp [M, H, D]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, smul_add]
      simp only [Matrix.mul_assoc]
      abel
    have hle := abs_trace_le_of_isSchurStable (heq ▸ hschur)
    simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using hle
  have hH_tr : H.trace = 0 := by
    by_contra hne
    have hlt := htr_bound (((n : ℝ) + 1 - M.trace) / H.trace)
    have hval : M.trace + (((n : ℝ) + 1 - M.trace) / H.trace) * H.trace = (n : ℝ) + 1 := by
      field_simp [hne]
      ring
    rw [hval, abs_of_nonneg (by positivity)] at hlt
    linarith
  have hsum : (∑ i : Fin n, ∑ j : Fin n, D j i ^ 2) = 0 := by
    simpa [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq] using hH_tr
  have hsq : ∀ i j : Fin n, D j i ^ 2 = 0 := by
    intro i j
    have hi : (∑ k : Fin n, D k i ^ 2) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.mp
        hsum i (Finset.mem_univ i)
    exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
  ext j i
  exact sq_eq_zero_iff.mp (hsq i j)

private lemma exists_rightInv_of_forall_mem_sigmaDZero {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    (hzero : ∀ p₀ ∈ SigmaDZero Xminus Uminus, p₀.1 + p₀.2 * K = 0) :
    ∃ G : Matrix (Fin T) (Fin n) ℝ, Xminus * G = 1 ∧ Uminus * G = K := by
  have hvec : ∀ (a₀ : Fin n → ℝ) (b₀ : Fin m → ℝ),
      a₀ ᵥ* Xminus + b₀ ᵥ* Uminus = 0 → a₀ + b₀ ᵥ* K = 0 := by
    intro a₀ b₀ hab
    ext j
    let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ if i = j then a₀ k else 0
    let B₀ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i k ↦ if i = j then b₀ k else 0
    have hmem : (A₀, B₀) ∈ SigmaDZero Xminus Uminus := by
      rw [mem_sigmaDZero_iff]
      ext i t
      by_cases hij : i = j
      · subst hij
        have ht := congrFun hab t
        simpa [A₀, B₀, Matrix.mul_apply, Matrix.vecMul, dotProduct] using ht
      · simp [A₀, B₀, hij, Matrix.mul_apply]
    have h0 := congrFun (congrFun (hzero (A₀, B₀) hmem) j) j
    simpa [A₀, B₀, Matrix.mul_apply, Matrix.vecMul, dotProduct] using h0
  let e : (Fin n ⊕ Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
  let Dmat : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ := Matrix.fromRows Xminus Uminus
  let Gmat : Matrix (Fin n ⊕ Fin m) (Fin n) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K
  let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
    Submodule.map e.toLinearMap (LinearMap.range Dmat.mulVecLin)
  let S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
    Submodule.map e.toLinearMap (LinearMap.range Gmat.mulVecLin)
  have horth : S₁ᗮ ≤ S₂ᗮ := by
    intro z hz
    rw [Submodule.mem_orthogonal] at hz ⊢
    have hDz : z.ofLp ᵥ* Dmat = 0 := by
      ext t
      have hz' := hz (e (Dmat *ᵥ Pi.single t 1))
        ⟨Dmat *ᵥ Pi.single t 1, ⟨Pi.single t 1, rfl⟩, rfl⟩
      have hdot : (Dmat *ᵥ Pi.single t 1) ⬝ᵥ z.ofLp = 0 := by
        simpa [e, PiLp.inner_apply, dotProduct, mul_comm] using hz'
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hdot
      exact hdot
    have hsplit : (z.ofLp ∘ Sum.inl) ᵥ* Xminus + (z.ofLp ∘ Sum.inr) ᵥ* Uminus = 0 := by
      ext t
      have ht := congrFun hDz t
      simpa [Dmat, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using ht
    have hGz : z.ofLp ᵥ* Gmat = 0 := by
      have h0 := hvec (z.ofLp ∘ Sum.inl) (z.ofLp ∘ Sum.inr) hsplit
      ext j
      have hj := congrFun h0 j
      simpa [Gmat, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using hj
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hdot : (Gmat *ᵥ x) ⬝ᵥ z.ofLp = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, hGz, zero_dotProduct]
    simpa [e, PiLp.inner_apply, dotProduct, mul_comm] using hdot
  have hle : S₂ ≤ S₁ := Submodule.orthogonal_le_orthogonal_iff.mp horth
  have hcol : ∀ j : Fin n, ∃ g : Fin T → ℝ, Dmat *ᵥ g = Gmat *ᵥ Pi.single j 1 := by
    intro j
    have hjS2 : e (Gmat *ᵥ Pi.single j 1) ∈ S₂ :=
      ⟨Gmat *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩, rfl⟩
    obtain ⟨v, ⟨g, rfl⟩, hveq⟩ := hle hjS2
    exact ⟨g, e.injective hveq⟩
  choose g hg using hcol
  let G : Matrix (Fin T) (Fin n) ℝ := Matrix.of fun t j ↦ g j t
  have hDG : Dmat * G = Gmat := by
    ext p j
    have hp := congrFun (hg j) p
    simpa [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hp
  have h1 : Xminus * G = 1 := by
    have hrow := congrArg Matrix.toRows₁ hDG
    simpa [Dmat, Gmat, Matrix.fromRows_mul, Matrix.toRows₁_fromRows] using hrow
  have h2 : Uminus * G = K := by
    have hrow := congrArg Matrix.toRows₂ hDG
    simpa [Dmat, Gmat, Matrix.fromRows_mul, Matrix.toRows₂_fromRows] using hrow
  exact ⟨G, h1, h2⟩

/-- **Data-driven stabilization LMI parametrization**: given `(Atrue, Btrue) ∈ SigmaD`, a feedback
gain `K` stabilizes every system in `SigmaD Xminus Uminus Xplus` if and only if there exists `Θ`
satisfying the data-driven LMI such that `K = Uminus * Θ * (Xminus * Θ)⁻¹`. -/
theorem forall_mem_sigmaD_isSchurStable_iff_eq_mul_inv {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrueD : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    (∀ p ∈ SigmaD Xminus Uminus Xplus, (p.1 + p.2 * K).IsSchurStable) ↔
      ∃ Θ : Matrix (Fin T) (Fin n) ℝ,
        (Xminus * Θ).IsSymm ∧
        (Matrix.fromBlocks (Xminus * Θ) (Xplus * Θ) ((Xplus * Θ)ᵀ) (Xminus * Θ)).PosDef ∧
        K = Uminus * Θ * (Xminus * Θ)⁻¹ := by
  constructor
  · intro hstab
    have hzero := add_mul_eq_zero_of_forall_mem_sigmaD_isSchurStable htrueD hstab
    obtain ⟨G, hXG, hUG⟩ := exists_rightInv_of_forall_mem_sigmaDZero hzero
    have hcl : (Atrue + Btrue * K)ᵀ.IsSchurStable :=
      (hstab (Atrue, Btrue) htrueD).transpose
    obtain ⟨P, Q, hP, hQ, hstein⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hcl
    let Θ : Matrix (Fin T) (Fin n) ℝ := G * P
    have hXΘ : Xminus * Θ = P := by
      dsimp [Θ]
      rw [← Matrix.mul_assoc, hXG, Matrix.one_mul]
    have hUΘ : Uminus * Θ = K * P := by
      dsimp [Θ]
      rw [← Matrix.mul_assoc, hUG]
    have hPinv : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hP).ne')
    have hP_symm : P.IsSymm := hP.isHermitian.isSymm
    have hXPΘ : Xplus * Θ = (Atrue + Btrue * K) * P := by
      have htrue : Xplus = Atrue * Xminus + Btrue * Uminus :=
        (mem_sigmaD_iff.mp htrueD)
      rw [htrue, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hXΘ, hUΘ,
        ← Matrix.mul_assoc Btrue K P, ← Matrix.add_mul]
    have hschur : Matrix.schurComplement P (Xplus * Θ) P = Q := by
      rw [Matrix.schurComplement_eq_sub_transpose, hXPΘ]
      have hprod : ((Atrue + Btrue * K) * P) * P⁻¹ * ((Atrue + Btrue * K) * P)ᵀ =
          (Atrue + Btrue * K) * P * (Atrue + Btrue * K)ᵀ := by
        rw [Matrix.mul_assoc (Atrue + Btrue * K) P P⁻¹, hPinv, Matrix.mul_one,
          Matrix.transpose_mul, hP_symm.eq, ← Matrix.mul_assoc]
      rw [hprod]
      simpa only [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] using hstein
    refine ⟨Θ, hXΘ ▸ hP_symm, ?_, ?_⟩
    · have hlmi : (Matrix.fromBlocks P (Xplus * Θ) ((Xplus * Θ)ᴴ) P).PosDef :=
        (Matrix.fromBlocks_posDef_iff_posDef_schurComplement P (Xplus * Θ) P).mpr
          ⟨hP, hschur ▸ hQ⟩
      simpa only [hXΘ, Matrix.conjTranspose_eq_transpose_of_trivial] using hlmi
    · rw [hXΘ, hUΘ, Matrix.mul_assoc, hPinv, Matrix.mul_one]
  · rintro ⟨Θ, hsymm, hlmi, rfl⟩
    let P : Matrix (Fin n) (Fin n) ℝ := Xminus * Θ
    have hlmi' : (Matrix.fromBlocks P (Xplus * Θ) ((Xplus * Θ)ᴴ) P).PosDef := by
      simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using hlmi
    obtain ⟨hP, hS⟩ :=
      (Matrix.fromBlocks_posDef_iff_posDef_schurComplement P (Xplus * Θ) P).mp hlmi'
    have hPinv_L : P⁻¹ * P = 1 :=
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hP).ne')
    have hPinv_R : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hP).ne')
    have hPinv_symm : P⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]
    rintro ⟨A, B⟩ hAB
    have hXP : Xplus = A * Xminus + B * Uminus := mem_sigmaD_iff.mp hAB
    have hAcl : A + B * (Uminus * Θ * P⁻¹) = (Xplus * Θ) * P⁻¹ := by
      calc A + B * (Uminus * Θ * P⁻¹)
          = (A * (P * P⁻¹)) + B * (Uminus * Θ * P⁻¹) := by rw [hPinv_R, Matrix.mul_one]
        _ = (A * Xminus * Θ + B * Uminus * Θ) * P⁻¹ := by
          simp only [P, Matrix.add_mul, Matrix.mul_assoc]
        _ = (Xplus * Θ) * P⁻¹ := by
          simp only [hXP, Matrix.add_mul, Matrix.mul_assoc]
    have hstein : Matrix.steinLinearMap (A + B * (Uminus * Θ * P⁻¹))ᵀ P =
        Matrix.schurComplement P (Xplus * Θ) P := by
      rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, hAcl,
        Matrix.schurComplement_eq_sub_transpose]
      have hterm : ((Xplus * Θ) * P⁻¹) * P * ((Xplus * Θ) * P⁻¹)ᵀ =
          (Xplus * Θ) * P⁻¹ * (Xplus * Θ)ᵀ := by
        rw [Matrix.mul_assoc (Xplus * Θ) P⁻¹ P, hPinv_L, Matrix.mul_one, Matrix.transpose_mul,
          hPinv_symm.eq, ← Matrix.mul_assoc]
      rw [hterm]
    exact Matrix.isSchurStable_transpose_iff.mp
      (Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
        ⟨P, Matrix.schurComplement P (Xplus * Θ) P, hP, hS, hstein⟩)

/-- **LMI characterization of data informativity for stabilization**: given
`(Atrue, Btrue) ∈ SigmaD`, the data `(Xminus, Uminus, Xplus)` are informative for stabilization
if and only if the data-driven LMI admits a feasible solution `Θ`. -/
theorem isInformativeForStabilization_iff_exists_lmi {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrueD : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus) :
    IsInformativeForStabilization Xminus Uminus Xplus ↔
      ∃ Θ : Matrix (Fin T) (Fin n) ℝ,
        (Xminus * Θ).IsSymm ∧
        (Matrix.fromBlocks (Xminus * Θ) (Xplus * Θ) ((Xplus * Θ)ᵀ) (Xminus * Θ)).PosDef := by
  constructor
  · rw [isInformativeForStabilization_iff]
    rintro ⟨K, hK⟩
    obtain ⟨Θ, hsymm, hlmi, -⟩ :=
      (forall_mem_sigmaD_isSchurStable_iff_eq_mul_inv htrueD K).mp
        (fun p hp ↦ hK p.1 p.2 hp)
    exact ⟨Θ, hsymm, hlmi⟩
  · rintro ⟨Θ, hsymm, hlmi⟩
    rw [isInformativeForStabilization_iff]
    refine ⟨Uminus * Θ * (Xminus * Θ)⁻¹, fun A B hAB ↦ ?_⟩
    exact (forall_mem_sigmaD_isSchurStable_iff_eq_mul_inv htrueD _).mpr
      ⟨Θ, hsymm, hlmi, rfl⟩ (A, B) hAB

/-- **Rank condition for stabilization informativity**: if `(Atrue, Btrue) ∈ SigmaD`, then
informativity of `(Xminus, Uminus, Xplus)` for stabilization implies `Xminus.rank = n`. -/
theorem rank_eq_of_isInformativeForStabilization {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrueD : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus)
    (hinf : IsInformativeForStabilization Xminus Uminus Xplus) : Xminus.rank = n := by
  obtain ⟨Θ, _, hlmi⟩ := (isInformativeForStabilization_iff_exists_lmi htrueD).mp hinf
  obtain ⟨hP, -⟩ :=
    (Matrix.fromBlocks_posDef_iff_posDef_schurComplement (Xminus * Θ)
      (Xplus * Θ) (Xminus * Θ)).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hlmi)
  have hdet : (Xminus * Θ).det ≠ 0 := (Matrix.PosDef.det_pos hP).ne'
  have hunit : IsUnit (Xminus * Θ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrank_prod : (Xminus * Θ).rank = n := by
    rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
  have hle : Xminus.rank ≤ n := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_height Xminus
  have hge : n ≤ Xminus.rank :=
    calc n = (Xminus * Θ).rank := hrank_prod.symm
      _ ≤ Xminus.rank := Matrix.rank_mul_le_left Xminus Θ
  exact le_antisymm hle hge

end LmiCharacterization

/-! ### 2. Subspace perturbation and power-invariance lemmas -/

section SubspaceLemmas

open scoped Matrix.Norms.L2Operator

/-- Every matrix `Nhat + Y * N₀` with `‖Y‖ ≤ ε` maps into a proper subspace `V < ⊤` if and only
if `range Nhat ⊆ V` and `N₀ = 0`. -/
theorem forall_range_mulVec_le_iff {n m r : ℕ} {V : Submodule ℝ (Fin n → ℝ)} (hV : V < ⊤)
    (Nhat : Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin r) (Fin m) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ Y : Matrix (Fin n) (Fin r) ℝ, ‖Y‖ ≤ ε →
        LinearMap.range (Nhat + Y * N₀).mulVecLin ≤ V) ↔
      LinearMap.range Nhat.mulVecLin ≤ V ∧ N₀ = 0 := by
  constructor
  · intro hall
    have hNhat : LinearMap.range Nhat.mulVecLin ≤ V := by
      simpa using hall 0 (by simpa using hε.le)
    refine ⟨hNhat, ?_⟩
    let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
    let VE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V.map e.toLinearMap
    have hVE_ne : VE ≠ ⊤ := by
      intro htop
      apply hV.ne
      ext x
      have hx : e x ∈ VE := htop ▸ Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
      simpa [e.injective hyx] using hy
    have hVEorth_ne : VEᗮ ≠ ⊥ := by
      intro hbot
      apply hVE_ne
      exact Submodule.orthogonal_eq_bot_iff.mp hbot
    obtain ⟨ξE, hξE_mem, hξE_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVEorth_ne
    let ξ : Fin n → ℝ := ξE.ofLp
    have hξ_orth : ∀ v ∈ V, ξ ⬝ᵥ v = 0 := by
      intro v hv
      have hvE : e v ∈ VE := Submodule.mem_map_of_mem hv
      have hin : ⟪e v, ξE⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hξE_mem _ hvE
      simpa [ξ, e, PiLp.inner_apply, dotProduct, mul_comm] using hin
    have hξ_dot : 0 < ξ ⬝ᵥ ξ := by
      have hnorm : 0 < ‖ξE‖ := norm_pos_iff.mpr hξE_ne
      have hsq : ‖ξE‖ ^ 2 = ξ ⬝ᵥ ξ := by
        have h1 := real_inner_self_eq_norm_sq ξE
        rw [PiLp.inner_apply] at h1
        simpa [ξ, dotProduct, sq] using h1.symm
      rw [← hsq]
      exact sq_pos_of_pos hnorm
    have hrow : ∀ η : Fin r → ℝ, η ᵥ* N₀ = 0 := by
      intro η
      by_cases hη : η = 0
      · subst hη; simp
      · let ηE : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm η
        have hηE_ne : ηE ≠ 0 := by
          intro h0
          apply hη
          ext j
          exact congrFun (congrArg WithLp.ofLp h0) j
        have hξ_norm : 0 < ‖ξE‖ := norm_pos_iff.mpr hξE_ne
        have hη_norm : 0 < ‖ηE‖ := norm_pos_iff.mpr hηE_ne
        let c : ℝ := ε / (‖ξE‖ * ‖ηE‖)
        have hc : 0 < c := div_pos hε (mul_pos hξ_norm hη_norm)
        let Y : Matrix (Fin n) (Fin r) ℝ := Matrix.vecMulVec (c • ξ) η
        have hY_norm : ‖Y‖ ≤ ε := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w ↦ ?_
          have hYw : Y *ᵥ w.ofLp = (c * ⟪ηE, w⟫) • ξ := by
            ext i
            have hin : ⟪ηE, w⟫ = η ⬝ᵥ w.ofLp := by
              simp [ηE, PiLp.inner_apply, dotProduct, mul_comm]
            simp [Y, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hin, smul_eq_mul]
            ring
          have hlin : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin r) ≪≫ₗ
              LinearMap.toContinuousLinearMap) Y) w = (c * ⟪ηE, w⟫) • ξE := by
            ext i
            exact congrFun hYw i
          rw [hlin, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
          calc c * |⟪ηE, w⟫| * ‖ξE‖
              ≤ c * (‖ηE‖ * ‖w‖) * ‖ξE‖ := by
                gcongr
                exact abs_real_inner_le_norm ηE w
            _ = (c * (‖ξE‖ * ‖ηE‖)) * ‖w‖ := by ring
            _ = ε * ‖w‖ := by
                dsimp [c]
                field_simp [hξ_norm.ne', hη_norm.ne']
        have hYN₀ : ∀ u : Fin m → ℝ, (Y * N₀) *ᵥ u ∈ V := by
          intro u
          have h1 : (Nhat + Y * N₀) *ᵥ u ∈ V := hall Y hY_norm ⟨u, rfl⟩
          have h2 : Nhat *ᵥ u ∈ V := hNhat ⟨u, rfl⟩
          have hsub : (Nhat + Y * N₀) *ᵥ u - Nhat *ᵥ u = (Y * N₀) *ᵥ u := by
            rw [Matrix.add_mulVec, add_sub_cancel_left]
          exact hsub ▸ V.sub_mem h1 h2
        have hdot_u : ∀ u : Fin m → ℝ, (η ᵥ* N₀) ⬝ᵥ u = 0 := by
          intro u
          have h0 := hξ_orth ((Y * N₀) *ᵥ u) (hYN₀ u)
          have hmul : ξ ⬝ᵥ ((Y * N₀) *ᵥ u) = (c * (ξ ⬝ᵥ ξ)) * ((η ᵥ* N₀) ⬝ᵥ u) := by
            rw [Matrix.dotProduct_mulVec]
            have hξY : ξ ᵥ* (Y * N₀) = (c * (ξ ⬝ᵥ ξ)) • (η ᵥ* N₀) := by
              dsimp [Y]
              rw [Matrix.vecMulVec_mul, Matrix.vecMul_vecMulVec, dotProduct_smul, smul_eq_mul,
                mul_comm]
            rw [hξY, smul_dotProduct, smul_eq_mul]
          rw [hmul, mul_eq_zero] at h0
          exact h0.resolve_left (mul_ne_zero hc.ne' hξ_dot.ne')
        ext j
        simpa [dotProduct_single] using hdot_u (Pi.single j 1)
    ext i j
    have hij := congrFun (hrow (Pi.single i 1)) j
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hij
  · rintro ⟨hNhat, rfl⟩ Y _
    simpa using hNhat

/-- If `v ∈ V` and `(M ^ k) *ᵥ v ∈ V` for all `1 ≤ k ≤ Module.finrank ℝ V`, then
`(M ^ k) *ᵥ v ∈ V` for every `k : ℕ`. -/
theorem pow_mulVec_mem_of_le_finrank {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hv : v ∈ V)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank ℝ V → (M ^ k) *ᵥ v ∈ V) :
    ∀ k : ℕ, (M ^ k) *ᵥ v ∈ V := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using hv
    · by_cases hle : k ≤ Module.finrank ℝ V
      · exact hpow k hk_pos hle
      · let j : ℕ := k - 1
        have hk_eq : k = j + 1 := (Nat.sub_add_cancel hk_pos).symm
        have hj_ge : Module.finrank ℝ V ≤ j := by omega
        let f : Fin (j + 1) → V := fun t ↦
          ⟨(M ^ (t : ℕ)) *ᵥ v, ih t (by omega)⟩
        have hnot : ¬ LinearIndependent ℝ f := by
          intro hli
          have hcard := hli.fintype_card_le_finrank
          simp only [Fintype.card_fin] at hcard
          omega
        obtain ⟨c, hcsum, t₀, ht₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
        let S : Finset (Fin (j + 1)) := Finset.univ.filter (fun t ↦ c t ≠ 0)
        have hSne : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
        let i : Fin (j + 1) := S.max' hSne
        have hi_mem : i ∈ S := Finset.max'_mem S hSne
        have hci : c i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
        have hc_gt : ∀ t : Fin (j + 1), i < t → c t = 0 := by
          intro t hlt
          by_contra ht0
          have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht0⟩
          exact (not_le_of_gt hlt) (Finset.le_max' S t htS)
        have hval_sum : (∑ t : Fin (j + 1), c t • ((M ^ (t : ℕ)) *ᵥ v)) = 0 := by
          have hsub := congrArg Subtype.val hcsum
          simpa [f] using hsub
        have hsplit : c i • ((M ^ (i : ℕ)) *ᵥ v) +
            ∑ t ∈ Finset.univ.filter (· < i), c t • ((M ^ (t : ℕ)) *ᵥ v) = 0 := by
          rw [← hval_sum]
          have hle_sum : ∑ t : Fin (j + 1), c t • ((M ^ (t : ℕ)) *ᵥ v) =
              ∑ t ∈ Finset.univ.filter (· ≤ i), c t • ((M ^ (t : ℕ)) *ᵥ v) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
            have hgt : i < t := by
              rw [Finset.mem_filter, not_and] at ht
              exact lt_of_not_ge (ht (Finset.mem_univ t))
            simp [hc_gt t hgt]
          have hi_le_mem : i ∈ Finset.univ.filter (· ≤ i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
          rw [hle_sum, ← Finset.add_sum_erase _ _ hi_le_mem]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext t
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hlt ↦ ⟨hlt.ne, hlt.le⟩, fun ⟨hne, hle'⟩ ↦ lt_of_le_of_ne hle' hne⟩
        have hMi : (M ^ (i : ℕ)) *ᵥ v =
            ∑ t ∈ Finset.univ.filter (· < i), (-(c t / c i)) • ((M ^ (t : ℕ)) *ᵥ v) := by
          have h1 : c i • ((M ^ (i : ℕ)) *ᵥ v) =
              - ∑ t ∈ Finset.univ.filter (· < i), c t • ((M ^ (t : ℕ)) *ᵥ v) :=
            eq_neg_of_add_eq_zero_left hsplit
          calc (M ^ (i : ℕ)) *ᵥ v
              = (c i)⁻¹ • (c i • ((M ^ (i : ℕ)) *ᵥ v)) := by rw [inv_smul_smul₀ hci]
            _ = (c i)⁻¹ • (- ∑ t ∈ Finset.univ.filter (· < i), c t • ((M ^ (t : ℕ)) *ᵥ v)) := by
                rw [h1]
            _ = ∑ t ∈ Finset.univ.filter (· < i), (-(c t / c i)) • ((M ^ (t : ℕ)) *ᵥ v) := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [smul_smul, ← neg_smul, div_eq_inv_mul]
        have hi_le : (i : ℕ) ≤ j := Nat.lt_succ_iff.mp i.isLt
        have hMk : (M ^ k) *ᵥ v =
            ∑ t ∈ Finset.univ.filter (· < i),
              (-(c t / c i)) • ((M ^ (j + 1 - (i : ℕ) + (t : ℕ))) *ᵥ v) := by
          calc (M ^ k) *ᵥ v
              = (M ^ (j + 1 - (i : ℕ) + (i : ℕ))) *ᵥ v := by
                congr 2
                omega
            _ = (M ^ (j + 1 - (i : ℕ))) *ᵥ ((M ^ (i : ℕ)) *ᵥ v) := by
                rw [pow_add, Matrix.mulVec_mulVec]
            _ = (M ^ (j + 1 - (i : ℕ))) *ᵥ
                  (∑ t ∈ Finset.univ.filter (· < i),
                    (-(c t / c i)) • ((M ^ (t : ℕ)) *ᵥ v)) := by rw [hMi]
            _ = ∑ t ∈ Finset.univ.filter (· < i),
                  (-(c t / c i)) • ((M ^ (j + 1 - (i : ℕ) + (t : ℕ))) *ᵥ v) := by
                rw [Matrix.mulVec_sum]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
        rw [hMk]
        refine Submodule.sum_mem V fun t ht ↦ Submodule.smul_mem V _ ?_
        have hti : (t : ℕ) < (i : ℕ) := (Finset.mem_filter.mp ht).2
        exact ih (j + 1 - (i : ℕ) + (t : ℕ)) (by omega)

end SubspaceLemmas

/-! ### 3. Motivating example and failure of common quadratic stabilization -/

section MotivatingExample

/-- Input data matrix $U_- = [1\ \ 2\ \ -1] \in \mathbb{R}^{1 \times 3}$ for the motivating
rank-deficient example. -/
def ex1Uminus : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, -1]]

/-- Definitional unfolding of `ex1Uminus`. -/
theorem ex1Uminus_def : ex1Uminus = Matrix.of ![![(1 : ℝ), 2, -1]] := by rfl

/-- Entrywise evaluation of `ex1Uminus`. -/
@[simp, grind =]
theorem ex1Uminus_apply (i : Fin 1) (t : Fin 3) :
    ex1Uminus i t = ![![(1 : ℝ), 2, -1]] i t := by rfl

/-- Past state data matrix $X_- = \begin{bmatrix} 1 & 2 & 4 \\ 0 & 0 & 0 \end{bmatrix}$ for the
motivating rank-deficient example. -/
def ex1Xminus : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 4], ![0, 0, 0]]

/-- Definitional unfolding of `ex1Xminus`. -/
theorem ex1Xminus_def : ex1Xminus = Matrix.of ![![(1 : ℝ), 2, 4], ![0, 0, 0]] := by rfl

/-- Entrywise evaluation of `ex1Xminus`. -/
@[simp, grind =]
theorem ex1Xminus_apply (i : Fin 2) (t : Fin 3) :
    ex1Xminus i t = ![![(1 : ℝ), 2, 4], ![0, 0, 0]] i t := by rfl

/-- Future state data matrix $X_+ = \begin{bmatrix} 2 & 4 & 3 \\ 0 & 0 & 0 \end{bmatrix}$ for
the motivating rank-deficient example. -/
def ex1Xplus : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![2, 4, 3], ![0, 0, 0]]

/-- Definitional unfolding of `ex1Xplus`. -/
theorem ex1Xplus_def : ex1Xplus = Matrix.of ![![(2 : ℝ), 4, 3], ![0, 0, 0]] := by rfl

/-- Entrywise evaluation of `ex1Xplus`. -/
@[simp, grind =]
theorem ex1Xplus_apply (i : Fin 2) (t : Fin 3) :
    ex1Xplus i t = ![![(2 : ℝ), 4, 3], ![0, 0, 0]] i t := by rfl

/-- Stabilizing feedback gain $K = [-1\ \ 0]$ for the motivating rank-deficient example. -/
def ex1K : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0]]

/-- Definitional unfolding of `ex1K`. -/
theorem ex1K_def : ex1K = Matrix.of ![![(-1 : ℝ), 0]] := by rfl

/-- Entrywise evaluation of `ex1K`. -/
@[simp, grind =]
theorem ex1K_apply (i : Fin 1) (j : Fin 2) :
    ex1K i j = ![![(-1 : ℝ), 0]] i j := by rfl

/-- Exact characterization of data-consistent systems `SigmaD ex1Xminus ex1Uminus ex1Xplus`. -/
theorem mem_sigmaD_ex1_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ} :
    (A, B) ∈ SigmaD ex1Xminus ex1Uminus ex1Xplus ↔
      ∃ α β : ℝ, A = Matrix.of ![![1, α], ![0, β]] ∧ B = Matrix.of ![![1], ![0]] := by
  rw [mem_sigmaD_iff]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h02 := congrFun (congrFun h 0) 2
    have h10 := congrFun (congrFun h 1) 0
    have h12 := congrFun (congrFun h 1) 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      ex1Xplus_apply, ex1Xminus_apply, ex1Uminus_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero] at h00 h02 h10 h12
    have hA00 : A 0 0 = 1 := by linarith
    have hB00 : B 0 0 = 1 := by linarith
    have hA10 : A 1 0 = 0 := by linarith
    have hB10 : B 1 0 = 0 := by linarith
    refine ⟨A 0 1, A 1 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hA00, hA10]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hB00, hB10]
  · rintro ⟨α, β, rfl, rfl⟩
    ext i t
    fin_cases i <;> fin_cases t <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The past state data matrix `ex1Xminus` has rank `1 < 2`. -/
theorem rank_ex1Xminus : ex1Xminus.rank = 1 ∧ ex1Xminus.rank < 2 := by
  have hrng : LinearMap.range ex1Xminus.mulVecLin = Submodule.span ℝ {![(1 : ℝ), 0]} := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have heq : ex1Xminus *ᵥ w = (w 0 + 2 * w 1 + 4 * w 2) • ![(1 : ℝ), 0] := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change ex1Xminus *ᵥ w ∈ Submodule.span ℝ {![(1 : ℝ), 0]}
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨![1, 0, 0], ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrank : ex1Xminus.rank = 1 := by
    rw [Matrix.rank, hrng]
    exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))
  exact ⟨hrank, by omega⟩

/-- The motivating rank-deficient dataset is not informative for stabilization. -/
theorem not_isInformativeForStabilization_ex1 :
    ¬ IsInformativeForStabilization ex1Xminus ex1Uminus ex1Xplus := by
  have htrue : (Matrix.of ![![(1 : ℝ), 0], ![0, 0]], Matrix.of ![![(1 : ℝ)], ![0]]) ∈
      SigmaD ex1Xminus ex1Uminus ex1Xplus :=
    mem_sigmaD_ex1_iff.mpr ⟨0, 0, rfl, rfl⟩
  rw [isInformativeForStabilization_iff_exists_lmi htrue]
  rintro ⟨Θ, _, hlmi⟩
  obtain ⟨hP, -⟩ := (Matrix.fromBlocks_posDef_iff_posDef_schurComplement (ex1Xminus * Θ)
    (ex1Xplus * Θ) (ex1Xminus * Θ)).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hlmi)
  have hpos : 0 < ![(0 : ℝ), 1] ⬝ᵥ ((ex1Xminus * Θ) *ᵥ ![(0 : ℝ), 1]) := by
    simpa only [star_trivial] using
      hP.dotProduct_mulVec_pos (x := ![(0 : ℝ), 1]) (fun h ↦ one_ne_zero (congrFun h 1))
  have hzero : (![(0 : ℝ), 1]) ⬝ᵥ ((ex1Xminus * Θ) *ᵥ ![(0 : ℝ), 1]) = 0 := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  linarith

/-- Exact characterization of stabilizable data-consistent systems
`SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1`. -/
theorem mem_sigmaD_inter_sigmaStab_ex1_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin 1) ℝ} :
    (A, B) ∈ SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1 ↔
      ∃ α β : ℝ, |β| < 1 ∧ A = Matrix.of ![![1, α], ![0, β]] ∧ B = Matrix.of ![![1], ![0]] := by
  constructor
  · rintro ⟨hD, hS⟩
    obtain ⟨α, β, rfl, rfl⟩ := mem_sigmaD_ex1_iff.mp hD
    obtain ⟨K, hK⟩ := mem_sigmaStab_iff_exists_add.mp hS
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (Matrix.of ![![1, α], ![0, β]] : Matrix (Fin 2) (Fin 2) ℝ) +
        (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) * K
    obtain ⟨h1, h2, h3⟩ := (Matrix.isSchurStable_fin_two_iff M).mp hK
    have htr : M.trace = 1 + K 0 0 + β := by
      simp [M, Matrix.trace, Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
    have hdet : M.det = (1 + K 0 0) * β := by
      simp [M, Matrix.det_fin_two, Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct]
    rw [htr] at h1 h2
    rw [hdet] at h1 h2 h3
    obtain ⟨h3l, h3r⟩ := abs_lt.mp h3
    have hβ : |β| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    exact ⟨α, β, hβ, rfl, rfl⟩
  · rintro ⟨α, β, hβ, rfl, rfl⟩
    refine ⟨mem_sigmaD_ex1_iff.mpr ⟨α, β, rfl, rfl⟩, ?_⟩
    refine mem_sigmaStab_iff_exists_add.mpr ⟨ex1K, ?_⟩
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (Matrix.of ![![1, α], ![0, β]] : Matrix (Fin 2) (Fin 2) ℝ) +
        (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) * ex1K
    rw [Matrix.isSchurStable_fin_two_iff]
    have htr : M.trace = β := by
      simp [M, Matrix.trace, Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
    have hdet : M.det = 0 := by
      simp [M, Matrix.det_fin_two, Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct]
    obtain ⟨hβl, hβr⟩ := abs_lt.mp hβ
    rw [htr, hdet]
    refine ⟨by linarith, by linarith, by norm_num⟩

/-- Every system in `SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1` has closed-loop matrix
`[[0, α], [0, β]]` with `|β| < 1` under `ex1K`, and is therefore Schur stable. -/
theorem ex1_closedLoop_isSchurStable {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin 1) ℝ}
    (hp : (A, B) ∈ SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1) :
    A + B * ex1K = Matrix.of ![![0, A 0 1], ![0, A 1 1]] ∧
      |A 1 1| < 1 ∧ (A + B * ex1K).IsSchurStable := by
  obtain ⟨α, β, hβ, rfl, rfl⟩ := mem_sigmaD_inter_sigmaStab_ex1_iff.mp hp
  have hcl : (Matrix.of ![![1, α], ![0, β]] : Matrix (Fin 2) (Fin 2) ℝ) +
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) * ex1K =
      (Matrix.of ![![0, α], ![0, β]] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct]
  have hschur : (Matrix.of ![![(0 : ℝ), α], ![0, β]]).IsSchurStable := by
    rw [Matrix.isSchurStable_fin_two_iff]
    have htr : (Matrix.of ![![(0 : ℝ), α], ![0, β]]).trace = β := by
      simp [Matrix.trace]
    have hdet : (Matrix.of ![![(0 : ℝ), α], ![0, β]]).det = 0 := by
      simp [Matrix.det_fin_two]
    obtain ⟨hβl, hβr⟩ := abs_lt.mp hβ
    rw [htr, hdet]
    refine ⟨by linarith, by linarith, by norm_num⟩
  refine ⟨by simpa using hcl, by simpa using hβ, hcl ▸ hschur⟩

/-- The motivating dataset is `SigmaStab`-informative for stabilization (witnessed by `ex1K`). -/
theorem isPkInformative_sigmaStab_ex1 :
    IsPkInformativeForStabilization ex1Xminus ex1Uminus ex1Xplus (SigmaStab 2 1) := by
  rw [isPkInformativeForStabilization_iff]
  exact ⟨ex1K, fun _ _ hp ↦ (ex1_closedLoop_isSchurStable hp).2.2⟩

/-- No common quadratic Lyapunov certificate `P > 0` exists for all closed-loop systems in
`SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1` under any feedback gain `K`. -/
theorem not_exists_common_lyapunov_ex1 :
    ¬ ∃ (K : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ), P.PosDef ∧
      ∀ p ∈ SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1,
        (P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ).PosDef := by
  rintro ⟨K, P, hP, hlyap⟩
  have hP00 : 0 < P 0 0 := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hP.dotProduct_mulVec_pos (x := ![(1 : ℝ), 0]) (fun h ↦ one_ne_zero (congrFun h 0))
  have hP11 : 0 < P 1 1 := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hP.dotProduct_mulVec_pos (x := ![(0 : ℝ), 1]) (fun h ↦ one_ne_zero (congrFun h 1))
  have hPsymm : P 1 0 = P 0 1 := by
    have hs := hP.isHermitian.isSymm.eq
    exact (congrFun (congrFun hs 1) 0).symm
  let x : ℝ := 1 + K 0 0
  let α : ℝ :=
    (2 * |P 0 1 * x| + |P 0 0 * x ^ 2| + P 0 0 + 1) / P 1 1 + 1 - K 0 1
  have hp : ((Matrix.of ![![(1 : ℝ), α], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ),
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ)) ∈
      SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1 :=
    mem_sigmaD_inter_sigmaStab_ex1_iff.mpr ⟨α, 0, by norm_num, rfl, rfl⟩
  have hpos : 0 < ![(1 : ℝ), 0] ⬝ᵥ ((P - ((Matrix.of ![![(1 : ℝ), α], ![0, 0]] :
      Matrix (Fin 2) (Fin 2) ℝ) + (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) *
      K) * P * ((Matrix.of ![![(1 : ℝ), α], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) +
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) * K)ᵀ) *ᵥ ![(1 : ℝ), 0]) := by
    simpa only [star_trivial] using
      (hlyap _ hp).dotProduct_mulVec_pos (x := ![(1 : ℝ), 0]) (fun h ↦ one_ne_zero (congrFun h 0))
  let y : ℝ := α + K 0 1
  have hy1 : 1 ≤ y := by
    have hnum : 0 ≤ 2 * |P 0 1 * x| + |P 0 0 * x ^ 2| + P 0 0 + 1 := by positivity
    have hdiv : 0 ≤ (2 * |P 0 1 * x| + |P 0 0 * x ^ 2| + P 0 0 + 1) / P 1 1 :=
      div_nonneg hnum hP11.le
    dsimp [y, α]
    linarith
  have hPy : P 1 1 * y = 2 * |P 0 1 * x| + |P 0 0 * x ^ 2| + P 0 0 + 1 + P 1 1 := by
    dsimp [y, α]
    field_simp [hP11.ne']
    ring
  have hquad_ge : P 0 0 + 1 ≤ P 1 1 * y ^ 2 + 2 * (P 0 1 * x) * y + P 0 0 * x ^ 2 := by
    have h1 : 2 * |P 0 1 * x| * y ≤ P 1 1 * y ^ 2 - (|P 0 0 * x ^ 2| + P 0 0 + 1) * y := by
      nlinarith [hPy]
    have h2 : |P 0 0 * x ^ 2| + P 0 0 + 1 ≤ (|P 0 0 * x ^ 2| + P 0 0 + 1) * y := by
      nlinarith [hy1, show 0 ≤ |P 0 0 * x ^ 2| + P 0 0 + 1 by positivity]
    have h3 : -(2 * |P 0 1 * x| * y) ≤ 2 * (P 0 1 * x) * y := by
      nlinarith [neg_abs_le (P 0 1 * x), hy1]
    have h4 : -|P 0 0 * x ^ 2| ≤ P 0 0 * x ^ 2 := neg_abs_le _
    linarith
  have heval : (![(1 : ℝ), 0]) ⬝ᵥ ((P - ((Matrix.of ![![(1 : ℝ), α], ![0, 0]] :
      Matrix (Fin 2) (Fin 2) ℝ) + (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) *
      K) * P * ((Matrix.of ![![(1 : ℝ), α], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) +
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) * K)ᵀ) *ᵥ ![(1 : ℝ), 0]) =
      P 0 0 - (P 1 1 * y ^ 2 + 2 * (P 0 1 * x) * y + P 0 0 * x ^ 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [Matrix.sub_apply, Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_two, hPsymm]
    dsimp [x, y]
    ring
  rw [heval] at hpos
  linarith

/-- The stabilizing gain `ex1K` admits no common quadratic Lyapunov certificate `P > 0` across
`SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1`. -/
theorem not_exists_common_lyapunov_ex1K :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      ∀ p ∈ SigmaD ex1Xminus ex1Uminus ex1Xplus ∩ SigmaStab 2 1,
        (P - (p.1 + p.2 * ex1K) * P * (p.1 + p.2 * ex1K)ᵀ).PosDef :=
  fun ⟨P, hP, hlyap⟩ ↦ not_exists_common_lyapunov_ex1 ⟨ex1K, P, hP, hlyap⟩

end MotivatingExample

end Papers.arxiv_2510_25452
