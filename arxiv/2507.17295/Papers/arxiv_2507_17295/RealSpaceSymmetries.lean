module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.LatticeModels

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Space Symmetries and Reality of Edge Spectra under Open Boundary Conditions

This module formalizes Supplemental Material Section S7 ("Reality of edge spectra under $x$- and
$y$-OBC in NH Chern and NH QSH insulators") of `arXiv:2507.17295v3` under standard Lean axioms.

## Main declarations

1. **General antiunitary and anti-Hermitian spectral theorems**:
   - `eigenvalue_conj_of_antiunitary_symm`, `eigenvalue_im_eq_zero_of_antiunitary_eigenstate`,
     `eigenvalue_im_eq_expectation_antiHermitian`,
     `eigenvalue_im_eq_zero_iff_expectation_antiHermitian`,
     `expectation_eq_zero_of_antiunitary_anticomm`.
2. **Rectangular-lattice spatial involutions and symmetry operators**:
   - `rectInv`, `rectInv_involutive`, `rectReflectY`, `rectReflectY_involutive`.
   - `chernOnsiteSigmaY`, `qshOnsiteSzSigmaY`, `chernSigmaXId`, `chernSigmaXInv`,
     `chernReflectY`, `qshSigmaXS0Id`, `qshSigmaXS0Inv`, `qshReflectY`, `qshTrsMat`.
3. **Repaired pseudo-Hermiticity, antiunitary $\Theta_y$-symmetry, and real edge eigenvalues**:
   - `chernRealSpaceOBC_decomp`, `chernRealSpaceOBC_pseudoHermitian_inv`,
     `chernRealSpaceOBC_antiunitary_reflectY`, `chernReflectY_anticomm_chernOnsiteSigmaY`,
     `chernRealSpaceOBC_eigenvalue_real_of_reflectY_eigenstate`.
   - `qshRealSpaceOBC_decomp`, `qshRealSpaceOBC_pseudoHermitian_inv`,
     `qshRealSpaceOBC_antiunitary_reflectY`, `qshReflectY_anticomm_qshOnsiteSzSigmaY`,
     `qshRealSpaceOBC_eigenvalue_real_of_reflectY_eigenstate`.
4. **Counterexamples to literal Section S7 formulas and non-vacuity witnesses**:
   - `erratum_sec_S7_chern_sigmaXId_not_pseudoHermitian`,
     `erratum_sec_S7_chern_sigmaXInv_conj_ne`, `erratum_sec_S7_qsh_trs_broken`,
     `exists_nonvacuous_chern_reflectY_real_eigenstate`,
     `exists_nonvacuous_qsh_reflectY_real_eigenstate`.

## Source correspondence

* `arxiv_v3.tex`:
  * Section S7 (lines 1670–1729): general antiunitary spectral pairing and reality of
    unbroken-symmetry eigenstates, expectation-value vanishing of the anti-Hermitian onsite
    operator, repaired rectangular-OBC pseudo-Hermiticity ($\sigma_x \otimes \mathcal{P}$ and
    $s_0 \otimes \sigma_x \otimes \mathcal{P}$) and antiunitary $y$-reflection symmetry
    $\Theta_y = (\mathbb{I} \otimes \mathcal{P}_y) K$, and counterexamples showing that the
    literal Section S7 operators $\sigma_x \otimes \mathbb{I}$ (line 1690),
    $(\sigma_x \otimes \mathcal{P}) K$ (lines 1686, 1690), and
    $(i s_y \otimes \mathbb{I}_\sigma \otimes \mathbb{I}) K$ (line 1728) fail on the
    Eq. (1) real-space tight-binding Hamiltonians.

## Formalization notes

In `arXiv:2507.17295v3` Section S7, three literal operator formulas do not hold for the Eq. (1)
tight-binding model `chernRealSpaceOBC` / `qshRealSpaceOBC`:
1. The onsite spin flip $\sigma_x \otimes \mathbb{I}$ fails
   $(\sigma_x \otimes \mathbb{I}) H (\sigma_x \otimes \mathbb{I}) = H^\dagger$ because it reverses
   the directed $x$- and $y$-hoppings; replacing it by full spatial inversion
   $\sigma_x \otimes \mathcal{P}$ (and $s_0 \otimes \sigma_x \otimes \mathcal{P}$ for QSH)
   restores exact pseudo-Hermiticity on every rectangular lattice `rectLattice Lx Ly`.
2. The antiunitary operator $(\sigma_x \otimes \mathcal{P}) K$ fails to commute with
   `chernRealSpaceOBC` because the $y$-hopping block $\frac{1}{2}(\sigma_x \mp i\sigma_z)$ is
   complex; replacing it by $\Theta_y = (\mathbb{I} \otimes \mathcal{P}_y) K$ restores exact
   antiunitary symmetry and forces real eigenvalues and vanishing anti-Hermitian expectation on
   all $\Theta_y$-eigenstates (with explicit nonzero witnesses on `rectLattice 1 2`).
3. The QSH bilayer of Eq. (1) has opposite masses and non-Hermitian parameters $(m, +\gamma)$ and
   $(-m, -\gamma)$, so the anti-Hermitian part is $i\gamma(s_z \otimes \sigma_y)$ rather than
   $i\gamma(s_0 \otimes \sigma_y)$, and $\mathcal{T} = (i s_y \otimes \mathbb{I}_\sigma \otimes
   \mathbb{I}) K$ does not commute with `qshRealSpaceOBC` whenever $m \neq 0$ or $\gamma \neq 0$.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

/-! ### Section 1: General Antiunitary and Anti-Hermitian Spectral Theorems -/

section GeneralSpectralTheorems

private lemma map_conj_mulVec_star {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    M.map (starRingEnd ℂ) *ᵥ star ψ = star (M *ᵥ ψ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, starRingEnd_apply,
    star_sum, star_mul']

private lemma dotProduct_star_self_eq_sum_norm_sq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ψ = ((∑ i : ι, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma isHermitian_star_dotProduct_mulVec_star {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ψ : ι → ℂ) :
    star (star ψ ⬝ᵥ (M *ᵥ ψ)) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  have h1 : star (star ψ ⬝ᵥ (M *ᵥ ψ)) = star (M *ᵥ ψ) ⬝ᵥ ψ := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
  rw [h1, Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]

private lemma isHermitian_star_dotProduct_mulVec_im {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ψ : ι → ℂ) :
    (star ψ ⬝ᵥ (M *ᵥ ψ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using
    isHermitian_star_dotProduct_mulVec_star hM ψ)

/-- If a matrix $H$ commutes with an invertible antiunitary operator $\Theta = U K$ in the sense
$U H^* = H U$, then any eigenpair $(E, \psi)$ with $\psi \neq 0$ maps to a nonzero eigenpair
$(E^*, U \psi^*)$. -/
theorem eigenvalue_conj_of_antiunitary_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℂ} (hU : IsUnit U)
    (hcomm : U * H.map (starRingEnd ℂ) = H * U)
    {ψ : ι → ℂ} {E : ℂ} (hψ : ψ ≠ 0) (heig : H *ᵥ ψ = E • ψ) :
    U *ᵥ star ψ ≠ 0 ∧ H *ᵥ (U *ᵥ star ψ) = (star E) • (U *ᵥ star ψ) := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · obtain ⟨V, _, hVU⟩ := isUnit_iff_exists.mp hU
    have hstar : star ψ = 0 := by
      calc star ψ = (1 : Matrix ι ι ℂ) *ᵥ star ψ := (Matrix.one_mulVec _).symm
        _ = (V * U) *ᵥ star ψ := by rw [hVU]
        _ = V *ᵥ (U *ᵥ star ψ) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    exact hψ (star_eq_zero.mp hstar)
  · calc H *ᵥ (U *ᵥ star ψ) = (H * U) *ᵥ star ψ := Matrix.mulVec_mulVec _ _ _
      _ = (U * H.map (starRingEnd ℂ)) *ᵥ star ψ := by rw [← hcomm]
      _ = U *ᵥ (H.map (starRingEnd ℂ) *ᵥ star ψ) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = U *ᵥ star (H *ᵥ ψ) := by rw [map_conj_mulVec_star]
      _ = U *ᵥ (star E • star ψ) := by rw [heig, star_smul]
      _ = (star E) • (U *ᵥ star ψ) := Matrix.mulVec_smul U (star E) (star ψ)

/-- If $H$ commutes with the antiunitary operator $\Theta = U K$ ($U H^* = H U$), then every
nonzero simultaneous eigenstate of $H$ and $\Theta$ ($\Theta \psi = \alpha \psi$ with
$\alpha \neq 0$) has a strictly real eigenvalue ($E^* = E$, i.e. $\mathrm{Im}\,E = 0$). -/
theorem eigenvalue_im_eq_zero_of_antiunitary_eigenstate {ι : Type*} [Fintype ι]
    {H U : Matrix ι ι ℂ} (hcomm : U * H.map (starRingEnd ℂ) = H * U)
    {ψ : ι → ℂ} {E α : ℂ} (hψ : ψ ≠ 0) (hα : α ≠ 0)
    (heig : H *ᵥ ψ = E • ψ) (hθ : U *ᵥ star ψ = α • ψ) :
    E.im = 0 ∧ star E = E := by
  have h1 : H *ᵥ (U *ᵥ star ψ) = (star E * α) • ψ := by
    calc H *ᵥ (U *ᵥ star ψ) = (H * U) *ᵥ star ψ := Matrix.mulVec_mulVec _ _ _
      _ = (U * H.map (starRingEnd ℂ)) *ᵥ star ψ := by rw [← hcomm]
      _ = U *ᵥ star (H *ᵥ ψ) := by rw [← Matrix.mulVec_mulVec, map_conj_mulVec_star]
      _ = (star E) • (U *ᵥ star ψ) := by rw [heig, star_smul, Matrix.mulVec_smul]
      _ = (star E * α) • ψ := by rw [hθ, smul_smul]
  have h2 : H *ᵥ (U *ᵥ star ψ) = (α * E) • ψ := by
    rw [hθ, Matrix.mulVec_smul, heig, smul_smul]
  have hdiff : (α * (E - star E)) • ψ = 0 := by
    have hsub : (α * E - star E * α) • ψ = 0 := by rw [sub_smul, ← h2, ← h1, sub_self]
    convert hsub using 2; ring
  have hEsub : E - star E = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hψ)).resolve_left hα
  have hstar : star E = E := (sub_eq_zero.mp hEsub).symm
  exact ⟨Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hstar), hstar⟩

/-- For a non-Hermitian decomposition $H = H_{\mathrm{herm}} + i A$ with Hermitian parts
$H_{\mathrm{herm}}$ and $A$, any eigenpair $(E, \psi)$ satisfies
$\mathrm{Im}(E)\sum_i \|\psi_i\|^2 = \mathrm{Re}\langle \psi | A | \psi \rangle$ and
$\mathrm{Im}\langle \psi | A | \psi \rangle = 0$. -/
theorem eigenvalue_im_eq_expectation_antiHermitian {ι : Type*} [Fintype ι]
    {H H_herm A : Matrix ι ι ℂ} (hdecomp : H = H_herm + Complex.I • A)
    (hH : H_herm.IsHermitian) (hA : A.IsHermitian)
    {ψ : ι → ℂ} {E : ℂ} (heig : H *ᵥ ψ = E • ψ) :
    E.im * (∑ i : ι, ‖ψ i‖ ^ 2) = (star ψ ⬝ᵥ (A *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (A *ᵥ ψ)).im = 0 := by
  have hAim := isHermitian_star_dotProduct_mulVec_im hA ψ
  have hHim := isHermitian_star_dotProduct_mulVec_im hH ψ
  have hExp : star ψ ⬝ᵥ (H *ᵥ ψ) =
      star ψ ⬝ᵥ (H_herm *ᵥ ψ) + Complex.I * (star ψ ⬝ᵥ (A *ᵥ ψ)) := by
    rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hLHS : star ψ ⬝ᵥ (H *ᵥ ψ) = E * ((∑ i : ι, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [heig, dotProduct_smul, smul_eq_mul, dotProduct_star_self_eq_sum_norm_sq]
  have him := congrArg Complex.im (hLHS.symm.trans hExp)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Complex.add_im, hHim, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add] at him
  exact ⟨him, hAim⟩

/-- Under $H = H_{\mathrm{herm}} + i A$ with Hermitian $H_{\mathrm{herm}}, A$ and nonzero
eigenstate $\psi$, the eigenvalue $E$ is real if and only if the expectation value
$\langle \psi | A | \psi \rangle$ vanishes. -/
theorem eigenvalue_im_eq_zero_iff_expectation_antiHermitian {ι : Type*} [Fintype ι]
    {H H_herm A : Matrix ι ι ℂ} (hdecomp : H = H_herm + Complex.I • A)
    (hH : H_herm.IsHermitian) (hA : A.IsHermitian)
    {ψ : ι → ℂ} {E : ℂ} (hψ : ψ ≠ 0) (heig : H *ᵥ ψ = E • ψ) :
    E.im = 0 ↔ star ψ ⬝ᵥ (A *ᵥ ψ) = 0 := by
  obtain ⟨hre, him⟩ := eigenvalue_im_eq_expectation_antiHermitian hdecomp hH hA heig
  have hnorm_pos : 0 < ∑ i : ι, ‖ψ i‖ ^ 2 := by
    have hex : ∃ i : ι, ψ i ≠ 0 := by by_contra h; push Not at h; exact hψ (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  constructor
  · intro hE; rw [hE, zero_mul] at hre; exact Complex.ext hre.symm him
  · intro hzero; rw [hzero, Complex.zero_re] at hre
    exact (mul_eq_zero.mp hre).resolve_right (ne_of_gt hnorm_pos)

/-- If a Hermitian observable $A$ anticommutes with a unitary antiunitary operator $\Theta = U K$
($U A^* = -A U$), then its expectation value vanishes on every unit-modulus $\Theta$-eigenstate
($U \psi^* = \alpha \psi$, $\|\alpha\| = 1$). -/
theorem expectation_eq_zero_of_antiunitary_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hA : A.IsHermitian)
    (hanti : U * A.map (starRingEnd ℂ) = -(A * U))
    {ψ : ι → ℂ} {α : ℂ} (hα : ‖α‖ = 1) (hθ : U *ᵥ star ψ = α • ψ) :
    star ψ ⬝ᵥ (A *ᵥ ψ) = 0 := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hα_mul : star α * α = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; norm_num
  have h1 : star (U *ᵥ star ψ) ⬝ᵥ (A *ᵥ (U *ᵥ star ψ)) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    rw [hθ, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      smul_eq_mul, hα_mul, one_mul]
  have hAU : A * U = -(U * A.map (starRingEnd ℂ)) := by rw [hanti, neg_neg]
  have hAθ : A *ᵥ (U *ᵥ star ψ) = -(U *ᵥ star (A *ᵥ ψ)) := by
    calc A *ᵥ (U *ᵥ star ψ) = (A * U) *ᵥ star ψ := Matrix.mulVec_mulVec _ _ _
      _ = (-(U * A.map (starRingEnd ℂ))) *ᵥ star ψ := by rw [hAU]
      _ = -(U *ᵥ star (A *ᵥ ψ)) := by
        rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, map_conj_mulVec_star]
  have h2 : star (U *ᵥ star ψ) ⬝ᵥ (A *ᵥ (U *ᵥ star ψ)) = -(star ψ ⬝ᵥ (A *ᵥ ψ)) := by
    rw [hAθ, dotProduct_neg, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one, star_star]
    have hdot : ψ ⬝ᵥ star (A *ᵥ ψ) = star (star ψ ⬝ᵥ (A *ᵥ ψ)) := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
    rw [hdot, isHermitian_star_dotProduct_mulVec_star hA ψ]
  have heq : star ψ ⬝ᵥ (A *ᵥ ψ) = -(star ψ ⬝ᵥ (A *ᵥ ψ)) := h1.symm.trans h2
  have htwo : (2 : ℂ) * (star ψ ⬝ᵥ (A *ᵥ ψ)) = 0 := by
    rw [two_mul]; nth_rw 2 [heq]; exact add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

end GeneralSpectralTheorems

/-! ### Section 2: Rectangular-Lattice Involutions and Symmetry Operators -/

section LatticeInvolutions

private def permInvMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if j = f i then 1 else 0

private lemma permInvMat_isHermitian {ι : Type*} [DecidableEq ι] {f : ι → ι}
    (hf : Function.Involutive f) : (permInvMat f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permInvMat, Matrix.of_apply]
  have hiff : i = f j ↔ j = f i := ⟨fun h ↦ by rw [h, hf j], fun h ↦ by rw [h, hf i]⟩
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact star_zero ℂ

private lemma permInvMat_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (A : Matrix ι ι ℂ) (i j : ι) :
    (permInvMat f * A) i j = A (f i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
  · simp [permInvMat]
  · intro k _ hk; simp [permInvMat, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_permInvMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι}
    (hf : Function.Involutive f) (A : Matrix ι ι ℂ) (i j : ι) :
    (A * permInvMat f) i j = A i (f j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f j)]
  · simp [permInvMat, hf j]
  · intro k _ hk
    have hne : j ≠ f k := fun h ↦ hk (by rw [h, hf k])
    simp [permInvMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permInvMat_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι}
    (hf : Function.Involutive f) : permInvMat f * permInvMat f = 1 := by
  ext i j
  rw [permInvMat_mul_apply, permInvMat, Matrix.of_apply, hf i, Matrix.one_apply]
  simp [eq_comm]

private lemma permInvMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι}
    (hf : Function.Involutive f) : permInvMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (permInvMat_isHermitian hf).eq, permInvMat_mul_self hf]

private lemma permInvMat_props {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι}
    (hf : Function.Involutive f) :
    (permInvMat f).IsHermitian ∧ permInvMat f * permInvMat f = 1 ∧
      permInvMat f ∈ Matrix.unitaryGroup ι ℂ :=
  ⟨permInvMat_isHermitian hf, permInvMat_mul_self hf, permInvMat_mem_unitaryGroup hf⟩

private lemma permInvMat_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι) (v : ι → ℂ) (i : ι) : (permInvMat f *ᵥ v) i = v (f i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (f i)]
  · simp [permInvMat]
  · intro k _ hk; simp [permInvMat, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma prod_involutive {α β : Type*} {f : α → α} {g : β → β}
    (hf : Function.Involutive f) (hg : Function.Involutive g) :
    Function.Involutive (fun p : α × β ↦ (f p.1, g p.2)) :=
  fun ⟨a, b⟩ ↦ Prod.ext (hf a) (hg b)

private lemma prod_fst_involutive {α β : Type*} {f : α → α} (hf : Function.Involutive f) :
    Function.Involutive (fun p : α × β ↦ (f p.1, p.2)) :=
  fun ⟨a, _⟩ ↦ Prod.ext (hf a) rfl

private lemma prod_snd_involutive {α β : Type*} {g : β → β} (hg : Function.Involutive g) :
    Function.Involutive (fun p : α × β ↦ (p.1, g p.2)) :=
  fun ⟨_, b⟩ ↦ Prod.ext rfl (hg b)

/-- Spatial inversion about the center of `rectLattice Lx Ly`, mapping
$(x, y) \mapsto (L_x - 1 - x, L_y - 1 - y)$. -/
def rectInv (Lx Ly : ℕ) (r : rectLattice Lx Ly) : rectLattice Lx Ly :=
  ⟨((Lx : ℤ) - 1 - r.1.1, (Ly : ℤ) - 1 - r.1.2), by
    have hr := mem_rectLattice_iff.mp r.2; rw [mem_rectLattice_iff]; omega⟩

/-- Coordinate formula for `rectInv`. -/
@[simp, grind =]
theorem rectInv_val (Lx Ly : ℕ) (r : rectLattice Lx Ly) :
    (rectInv Lx Ly r).1 = ((Lx : ℤ) - 1 - r.1.1, (Ly : ℤ) - 1 - r.1.2) := by
  rfl

/-- Applying `rectInv` twice returns the original site. -/
@[simp]
theorem rectInv_rectInv (Lx Ly : ℕ) (r : rectLattice Lx Ly) :
    rectInv Lx Ly (rectInv Lx Ly r) = r := by
  rcases r with ⟨⟨x, y⟩, hr⟩; ext <;> dsimp [rectInv] <;> omega

/-- Spatial inversion `rectInv` is an involution on `rectLattice Lx Ly`. -/
theorem rectInv_involutive (Lx Ly : ℕ) : Function.Involutive (rectInv Lx Ly) :=
  rectInv_rectInv Lx Ly

/-- Spatial $y$-reflection about the horizontal midline of `rectLattice Lx Ly`, mapping
$(x, y) \mapsto (x, L_y - 1 - y)$ and exchanging opposite $y$-edges. -/
def rectReflectY (Lx Ly : ℕ) (r : rectLattice Lx Ly) : rectLattice Lx Ly :=
  ⟨(r.1.1, (Ly : ℤ) - 1 - r.1.2), by
    have hr := mem_rectLattice_iff.mp r.2; rw [mem_rectLattice_iff]; omega⟩

/-- Coordinate formula for `rectReflectY`. -/
@[simp, grind =]
theorem rectReflectY_val (Lx Ly : ℕ) (r : rectLattice Lx Ly) :
    (rectReflectY Lx Ly r).1 = (r.1.1, (Ly : ℤ) - 1 - r.1.2) := by
  rfl

/-- Applying `rectReflectY` twice returns the original site. -/
@[simp]
theorem rectReflectY_rectReflectY (Lx Ly : ℕ) (r : rectLattice Lx Ly) :
    rectReflectY Lx Ly (rectReflectY Lx Ly r) = r := by
  rcases r with ⟨⟨x, y⟩, hr⟩
  apply Subtype.ext
  exact Prod.ext rfl (by dsimp [rectReflectY]; omega)

/-- Spatial $y$-reflection `rectReflectY` is an involution on `rectLattice Lx Ly`. -/
theorem rectReflectY_involutive (Lx Ly : ℕ) : Function.Involutive (rectReflectY Lx Ly) :=
  rectReflectY_rectReflectY Lx Ly

private def flipFin2 (s : Fin 2) : Fin 2 := ⟨1 - s.val, by omega⟩
private lemma flipFin2_involutive : Function.Involutive flipFin2 := fun s ↦ by fin_cases s <;> rfl
private lemma eq_flipFin2_iff (s s' : Fin 2) : s' = flipFin2 s ↔ s' ≠ s := by
  fin_cases s <;> fin_cases s' <;> decide

private def qshFlipSpin (a : Fin 4) : Fin 4 := ⟨2 * (a.val / 2) + (1 - a.val % 2), by omega⟩
private lemma qshFlipSpin_involutive : Function.Involutive qshFlipSpin :=
  fun a ↦ by fin_cases a <;> rfl
private lemma eq_qshFlipSpin_iff (a b : Fin 4) :
    b = qshFlipSpin a ↔ qshLayerIdx b = qshLayerIdx a ∧ qshSpinIdx b ≠ qshSpinIdx a := by
  fin_cases a <;> fin_cases b <;> decide
private lemma qshLayerIdx_qshFlipSpin (a : Fin 4) :
    qshLayerIdx (qshFlipSpin a) = qshLayerIdx a := by fin_cases a <;> rfl
private lemma qshSpinIdx_qshFlipSpin (a : Fin 4) :
    qshSpinIdx (qshFlipSpin a) = flipFin2 (qshSpinIdx a) := by fin_cases a <;> rfl

private def qshFlipLayer (a : Fin 4) : Fin 4 := ⟨(a.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
private lemma qshFlipLayer_involutive : Function.Involutive qshFlipLayer :=
  fun a ↦ by fin_cases a <;> rfl

/-- Onsite Pauli operator $\sigma_y \otimes \mathbb{I}_{\mathrm{lat}}$ on an arbitrary finite
lattice domain $S \subset \mathbb{Z}^2$. -/
noncomputable def chernOnsiteSigmaY (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun (r, s) (r', s') ↦
    if r' = r then QuantumInformation.pauliVecMat 0 1 0 s s' else 0

/-- Entrywise evaluation of `chernOnsiteSigmaY`. -/
@[simp]
theorem chernOnsiteSigmaY_apply (S : Finset (ℤ × ℤ)) (r r' : S) (s s' : Fin 2) :
    chernOnsiteSigmaY S (r, s) (r', s') =
      if r' = r then QuantumInformation.pauliVecMat 0 1 0 s s' else 0 := by
  rfl

/-- `chernOnsiteSigmaY S` is Hermitian on any finite lattice domain $S$. -/
theorem isHermitian_chernOnsiteSigmaY (S : Finset (ℤ × ℤ)) :
    (chernOnsiteSigmaY S).IsHermitian := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  simp only [Matrix.conjTranspose_apply, chernOnsiteSigmaY_apply]
  have hP := (QuantumInformation.pauliVecMat_ofReal_isHermitian 0 1 0).eq
  have hP_entry : star (QuantumInformation.pauliVecMat 0 1 0 s' s) =
      QuantumInformation.pauliVecMat 0 1 0 s s' := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP s) s'
  by_cases hrr : r' = r
  · subst hrr; simpa using hP_entry
  · simp [hrr, Ne.symm hrr]

/-- Onsite QSH anti-Hermitian generator $s_z \otimes \sigma_y \otimes \mathbb{I}_{\mathrm{lat}}$
acting as $+\sigma_y$ on Chern layer $0$ and $-\sigma_y$ on Chern layer $1$. -/
noncomputable def qshOnsiteSzSigmaY (S : Finset (ℤ × ℤ)) : Matrix (S × Fin 4) (S × Fin 4) ℂ :=
  qshBilayerHam (chernOnsiteSigmaY S) (-chernOnsiteSigmaY S) 0

/-- Definitional expansion of `qshOnsiteSzSigmaY`. -/
theorem qshOnsiteSzSigmaY_def (S : Finset (ℤ × ℤ)) :
    qshOnsiteSzSigmaY S = qshBilayerHam (chernOnsiteSigmaY S) (-chernOnsiteSigmaY S) 0 := by
  rfl

/-- `qshOnsiteSzSigmaY S` is Hermitian on any finite lattice domain $S$. -/
theorem isHermitian_qshOnsiteSzSigmaY (S : Finset (ℤ × ℤ)) :
    (qshOnsiteSzSigmaY S).IsHermitian := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Matrix.conjTranspose_apply, qshOnsiteSzSigmaY_def, qshBilayerHam_apply]
  have hC := (isHermitian_chernOnsiteSigmaY S).eq
  have hCe (x y : S) (u v : Fin 2) :
      star (chernOnsiteSigmaY S (y, v) (x, u)) = chernOnsiteSigmaY S (x, u) (y, v) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hC (x, u)) (y, v)
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]; exact hCe r r' (qshSpinIdx a) (qshSpinIdx b)
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte, Matrix.neg_apply, star_neg]
    rw [hCe r r' (qshSpinIdx a) (qshSpinIdx b)]

/-- Pure spin-flip operator $\sigma_x \otimes \mathbb{I}_{\mathrm{lat}}$ on
`rectLattice Lx Ly × Fin 2`. -/
def chernSigmaXId (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 2) (rectLattice Lx Ly × Fin 2) ℂ :=
  permInvMat fun p : rectLattice Lx Ly × Fin 2 ↦ (p.1, flipFin2 p.2)

/-- Entrywise evaluation of `chernSigmaXId`. -/
@[simp]
theorem chernSigmaXId_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (s s' : Fin 2) :
    chernSigmaXId Lx Ly (r, s) (r', s') = if r' = r ∧ s' ≠ s then 1 else 0 := by
  change (if (r', s') = (r, flipFin2 s) then (1 : ℂ) else 0) = _
  simp [Prod.mk.injEq, eq_flipFin2_iff]

/-- `chernSigmaXId Lx Ly` is a unitary Hermitian involution. -/
theorem chernSigmaXId_props (Lx Ly : ℕ) :
    (chernSigmaXId Lx Ly).IsHermitian ∧ chernSigmaXId Lx Ly * chernSigmaXId Lx Ly = 1 ∧
      chernSigmaXId Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 2) ℂ :=
  permInvMat_props (prod_snd_involutive flipFin2_involutive)

/-- Combined spin-flip and spatial-inversion operator $\sigma_x \otimes \mathcal{P}$ on
`rectLattice Lx Ly × Fin 2`. -/
def chernSigmaXInv (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 2) (rectLattice Lx Ly × Fin 2) ℂ :=
  permInvMat fun p : rectLattice Lx Ly × Fin 2 ↦ (rectInv Lx Ly p.1, flipFin2 p.2)

/-- Entrywise evaluation of `chernSigmaXInv`. -/
@[simp]
theorem chernSigmaXInv_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (s s' : Fin 2) :
    chernSigmaXInv Lx Ly (r, s) (r', s') =
      if r' = rectInv Lx Ly r ∧ s' ≠ s then 1 else 0 := by
  change (if (r', s') = (rectInv Lx Ly r, flipFin2 s) then (1 : ℂ) else 0) = _
  simp [Prod.mk.injEq, eq_flipFin2_iff]

/-- `chernSigmaXInv Lx Ly` is a unitary Hermitian involution. -/
theorem chernSigmaXInv_props (Lx Ly : ℕ) :
    (chernSigmaXInv Lx Ly).IsHermitian ∧ chernSigmaXInv Lx Ly * chernSigmaXInv Lx Ly = 1 ∧
      chernSigmaXInv Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 2) ℂ :=
  permInvMat_props (prod_involutive (rectInv_involutive Lx Ly) flipFin2_involutive)

/-- Spatial $y$-reflection operator $\mathbb{I}_2 \otimes \mathcal{P}_y$ on
`rectLattice Lx Ly × Fin 2`. -/
def chernReflectY (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 2) (rectLattice Lx Ly × Fin 2) ℂ :=
  permInvMat fun p : rectLattice Lx Ly × Fin 2 ↦ (rectReflectY Lx Ly p.1, p.2)

/-- Entrywise evaluation of `chernReflectY`. -/
@[simp]
theorem chernReflectY_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (s s' : Fin 2) :
    chernReflectY Lx Ly (r, s) (r', s') =
      if r' = rectReflectY Lx Ly r ∧ s' = s then 1 else 0 := by
  change (if (r', s') = (rectReflectY Lx Ly r, s) then (1 : ℂ) else 0) = _
  simp [Prod.mk.injEq]

/-- `chernReflectY Lx Ly` is a unitary Hermitian involution. -/
theorem chernReflectY_props (Lx Ly : ℕ) :
    (chernReflectY Lx Ly).IsHermitian ∧ chernReflectY Lx Ly * chernReflectY Lx Ly = 1 ∧
      chernReflectY Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 2) ℂ :=
  permInvMat_props (prod_fst_involutive (rectReflectY_involutive Lx Ly))

/-- Pure spin-flip operator $s_0 \otimes \sigma_x \otimes \mathbb{I}_{\mathrm{lat}}$ on
`rectLattice Lx Ly × Fin 4`. -/
def qshSigmaXS0Id (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 4) (rectLattice Lx Ly × Fin 4) ℂ :=
  permInvMat fun p : rectLattice Lx Ly × Fin 4 ↦ (p.1, qshFlipSpin p.2)

/-- Entrywise evaluation of `qshSigmaXS0Id`. -/
@[simp]
theorem qshSigmaXS0Id_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    qshSigmaXS0Id Lx Ly (r, a) (r', b) =
      if r' = r ∧ qshLayerIdx b = qshLayerIdx a ∧ qshSpinIdx b ≠ qshSpinIdx a then 1 else 0 := by
  change (if (r', b) = (r, qshFlipSpin a) then (1 : ℂ) else 0) = _
  simp [Prod.mk.injEq, eq_qshFlipSpin_iff]

/-- `qshSigmaXS0Id Lx Ly` is a unitary Hermitian involution. -/
theorem qshSigmaXS0Id_props (Lx Ly : ℕ) :
    (qshSigmaXS0Id Lx Ly).IsHermitian ∧ qshSigmaXS0Id Lx Ly * qshSigmaXS0Id Lx Ly = 1 ∧
      qshSigmaXS0Id Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 4) ℂ :=
  permInvMat_props (prod_snd_involutive qshFlipSpin_involutive)

/-- Combined spin-flip and spatial-inversion operator $s_0 \otimes \sigma_x \otimes \mathcal{P}$
on `rectLattice Lx Ly × Fin 4`. -/
def qshSigmaXS0Inv (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 4) (rectLattice Lx Ly × Fin 4) ℂ :=
  permInvMat fun p : rectLattice Lx Ly × Fin 4 ↦ (rectInv Lx Ly p.1, qshFlipSpin p.2)

/-- Entrywise evaluation of `qshSigmaXS0Inv`. -/
@[simp]
theorem qshSigmaXS0Inv_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    qshSigmaXS0Inv Lx Ly (r, a) (r', b) =
      if r' = rectInv Lx Ly r ∧ qshLayerIdx b = qshLayerIdx a ∧ qshSpinIdx b ≠ qshSpinIdx a
      then 1 else 0 := by
  change (if (r', b) = (rectInv Lx Ly r, qshFlipSpin a) then (1 : ℂ) else 0) = _
  simp [Prod.mk.injEq, eq_qshFlipSpin_iff]

/-- `qshSigmaXS0Inv Lx Ly` is a unitary Hermitian involution. -/
theorem qshSigmaXS0Inv_props (Lx Ly : ℕ) :
    (qshSigmaXS0Inv Lx Ly).IsHermitian ∧ qshSigmaXS0Inv Lx Ly * qshSigmaXS0Inv Lx Ly = 1 ∧
      qshSigmaXS0Inv Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 4) ℂ :=
  permInvMat_props (prod_involutive (rectInv_involutive Lx Ly) qshFlipSpin_involutive)

/-- Spatial $y$-reflection operator $\mathbb{I}_4 \otimes \mathcal{P}_y$ on
`rectLattice Lx Ly × Fin 4`. -/
def qshReflectY (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 4) (rectLattice Lx Ly × Fin 4) ℂ :=
  permInvMat fun p : rectLattice Lx Ly × Fin 4 ↦ (rectReflectY Lx Ly p.1, p.2)

/-- Entrywise evaluation of `qshReflectY`. -/
@[simp]
theorem qshReflectY_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    qshReflectY Lx Ly (r, a) (r', b) =
      if r' = rectReflectY Lx Ly r ∧ b = a then 1 else 0 := by
  change (if (r', b) = (rectReflectY Lx Ly r, a) then (1 : ℂ) else 0) = _
  simp [Prod.mk.injEq]

/-- `qshReflectY Lx Ly` is a unitary Hermitian involution. -/
theorem qshReflectY_props (Lx Ly : ℕ) :
    (qshReflectY Lx Ly).IsHermitian ∧ qshReflectY Lx Ly * qshReflectY Lx Ly = 1 ∧
      qshReflectY Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 4) ℂ :=
  permInvMat_props (prod_fst_involutive (rectReflectY_involutive Lx Ly))

/-- Unitary part $(i s_y) \otimes \mathbb{I}_2 \otimes \mathbb{I}_{\mathrm{lat}}$ of the
fermionic time-reversal operator $\mathcal{T} = ((i s_y) \otimes \mathbb{I}_2 \otimes
\mathbb{I}_{\mathrm{lat}}) K$ on `rectLattice Lx Ly × Fin 4`. -/
def qshTrsMat (Lx Ly : ℕ) :
    Matrix (rectLattice Lx Ly × Fin 4) (rectLattice Lx Ly × Fin 4) ℂ :=
  Matrix.of fun (r, a) (r', b) ↦
    if r' = r ∧ qshSpinIdx b = qshSpinIdx a then
      if qshLayerIdx a = 0 ∧ qshLayerIdx b = 1 then 1
      else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 0 then -1
      else 0
    else 0

/-- Entrywise evaluation of `qshTrsMat`. -/
@[simp]
theorem qshTrsMat_apply (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    qshTrsMat Lx Ly (r, a) (r', b) =
      if r' = r ∧ qshSpinIdx b = qshSpinIdx a then
        if qshLayerIdx a = 0 ∧ qshLayerIdx b = 1 then 1
        else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 0 then -1
        else 0
      else 0 := by
  rfl

private lemma qshTrsMat_entry_eq (Lx Ly : ℕ) (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    qshTrsMat Lx Ly (r, a) (r', b) =
      if r' = r ∧ b = qshFlipLayer a then (if qshLayerIdx a = 0 then 1 else -1) else 0 := by
  rw [qshTrsMat_apply]
  by_cases hr : r' = r
  · subst hr; fin_cases a <;> fin_cases b <;> simp [qshLayerIdx_def, qshSpinIdx_def, qshFlipLayer]
  · simp [hr]

private lemma qshTrsMat_mul_apply (Lx Ly : ℕ)
    (A : Matrix (rectLattice Lx Ly × Fin 4) (rectLattice Lx Ly × Fin 4) ℂ)
    (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    (qshTrsMat Lx Ly * A) (r, a) (r', b) =
      (if qshLayerIdx a = 0 then (1 : ℂ) else -1) * A (r, qshFlipLayer a) (r', b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single (qshFlipLayer a)]
    · rw [qshTrsMat_entry_eq]; simp
    · intro k _ hk; rw [qshTrsMat_entry_eq]; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by rw [qshTrsMat_entry_eq]; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_qshTrsMat_apply (Lx Ly : ℕ)
    (A : Matrix (rectLattice Lx Ly × Fin 4) (rectLattice Lx Ly × Fin 4) ℂ)
    (r r' : rectLattice Lx Ly) (a b : Fin 4) :
    (A * qshTrsMat Lx Ly) (r, a) (r', b) =
      A (r, a) (r', qshFlipLayer b) * (if qshLayerIdx b = 1 then (1 : ℂ) else -1) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
  · rw [Finset.sum_eq_single (qshFlipLayer b)]
    · have hlayer : (qshLayerIdx (qshFlipLayer b) = 0) ↔ (qshLayerIdx b = 1) := by
        fin_cases b <;> decide
      rw [qshTrsMat_entry_eq]; simp [qshFlipLayer_involutive b, hlayer]
    · intro k _ hk
      have hne : b ≠ qshFlipLayer k := fun h ↦ hk (by rw [h, qshFlipLayer_involutive k])
      rw [qshTrsMat_entry_eq]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by rw [qshTrsMat_entry_eq]; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `qshTrsMat` satisfies the fermionic time-reversal square law $\mathcal{T}^2 = -1$:
$U_{\mathcal{T}} U_{\mathcal{T}}^* = -I$. -/
theorem qshTrsMat_mul_map_conj (Lx Ly : ℕ) :
    qshTrsMat Lx Ly * (qshTrsMat Lx Ly).map (starRingEnd ℂ) = -1 := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [qshTrsMat_mul_apply, Matrix.map_apply, qshTrsMat_entry_eq, qshFlipLayer_involutive a,
    Matrix.neg_apply]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  have hlayer : (qshLayerIdx (qshFlipLayer a) = 0) ↔ (qshLayerIdx a ≠ 0) := by
    fin_cases a <;> decide
  by_cases h : r' = r ∧ b = a
  · rcases h with ⟨rfl, rfl⟩
    by_cases hb0 : qshLayerIdx b = 0 <;> simp [hlayer, hb0]
  · have h' : ¬(r = r' ∧ a = b) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- `qshTrsMat Lx Ly` is unitary. -/
theorem qshTrsMat_mem_unitaryGroup (Lx Ly : ℕ) :
    qshTrsMat Lx Ly ∈ Matrix.unitaryGroup (rectLattice Lx Ly × Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hskew : (qshTrsMat Lx Ly)ᴴ = -(qshTrsMat Lx Ly).map (starRingEnd ℂ) := by
    ext ⟨r, a⟩ ⟨r', b⟩
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply, qshTrsMat_entry_eq]
    have hba : (a = qshFlipLayer b) ↔ (b = qshFlipLayer a) :=
      ⟨fun h ↦ by rw [h, qshFlipLayer_involutive b], fun h ↦ by rw [h, qshFlipLayer_involutive a]⟩
    by_cases hr : r' = r
    · subst hr
      by_cases hab : b = qshFlipLayer a
      · subst hab
        have hlayer : (qshLayerIdx (qshFlipLayer a) = 0) ↔ (qshLayerIdx a ≠ 0) := by
          fin_cases a <;> decide
        by_cases ha0 : qshLayerIdx a = 0 <;> simp [qshFlipLayer_involutive a, hlayer, ha0]
      · have hab' : a ≠ qshFlipLayer b := fun h ↦ hab (hba.mp h)
        simp [hab, hab']
    · simp [hr, Ne.symm hr]
  rw [hskew, Matrix.mul_neg, qshTrsMat_mul_map_conj, neg_neg]

end LatticeInvolutions

/-! ### Section 3: Repaired Real-Space Symmetries and Reality of Edge Eigenvalues -/

section RepairedSymmetries

private lemma chernOnsiteBlock_flip (m γ : ℝ) (s s' : Fin 2) :
    chernOnsiteBlock m γ (flipFin2 s) (flipFin2 s') = chernOnsiteBlock m (-γ) s s' := by
  fin_cases s <;> fin_cases s' <;> simp [flipFin2, sub_eq_add_neg]

private lemma chernHopPlusX_flip (s s' : Fin 2) :
    chernHopPlusX (flipFin2 s) (flipFin2 s') = chernHopMinusX s s' := by
  fin_cases s <;> fin_cases s' <;> simp [flipFin2]

private lemma chernHopMinusX_flip (s s' : Fin 2) :
    chernHopMinusX (flipFin2 s) (flipFin2 s') = chernHopPlusX s s' := by
  fin_cases s <;> fin_cases s' <;> simp [flipFin2]

private lemma chernHopPlusY_flip (s s' : Fin 2) :
    chernHopPlusY (flipFin2 s) (flipFin2 s') = chernHopMinusY s s' := by
  fin_cases s <;> fin_cases s' <;> simp [flipFin2]

private lemma chernHopMinusY_flip (s s' : Fin 2) :
    chernHopMinusY (flipFin2 s) (flipFin2 s') = chernHopPlusY s s' := by
  fin_cases s <;> fin_cases s' <;> simp [flipFin2]

private lemma chernOnsiteBlock_star (m γ : ℝ) (s s' : Fin 2) :
    star (chernOnsiteBlock m γ s s') = chernOnsiteBlock m γ s s' := by
  fin_cases s <;> fin_cases s' <;> simp

private lemma chernHopPlusX_star (s s' : Fin 2) :
    star (chernHopPlusX s s') = chernHopPlusX s s' := by
  fin_cases s <;> fin_cases s' <;> simp

private lemma chernHopMinusX_star (s s' : Fin 2) :
    star (chernHopMinusX s s') = chernHopMinusX s s' := by
  fin_cases s <;> fin_cases s' <;> simp

private lemma chernHopPlusY_star (s s' : Fin 2) :
    star (chernHopPlusY s s') = chernHopMinusY s s' := by
  fin_cases s <;> fin_cases s' <;> simp

private lemma chernHopMinusY_star (s s' : Fin 2) :
    star (chernHopMinusY s s') = chernHopPlusY s s' := by
  fin_cases s <;> fin_cases s' <;> simp

/-- Decomposition of the real-space OBC non-Hermitian Chern Hamiltonian into its Hermitian part
and anti-Hermitian onsite operator $i\gamma(\sigma_y \otimes \mathbb{I}_{\mathrm{lat}})$. -/
theorem chernRealSpaceOBC_decomp (S : Finset (ℤ × ℤ)) (m γ : ℝ) :
    chernRealSpaceOBC S m γ =
        chernRealSpaceOBC S m 0 + Complex.I • (γ • chernOnsiteSigmaY S) ∧
      (chernRealSpaceOBC S m 0).IsHermitian ∧
      (γ • chernOnsiteSigmaY S).IsHermitian := by
  refine ⟨?_, isHermitian_chernRealSpaceOBC_zero S m, ?_⟩
  · ext ⟨r, s⟩ ⟨r', s'⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      chernRealSpaceOBC_apply, chernOnsiteSigmaY_apply]
    by_cases hrr : r'.1 = r.1
    · have hreq : r' = r := Subtype.ext hrr
      simp only [hreq, ↓reduceIte]
      fin_cases s <;> fin_cases s'
      · simp
      · simp only [Fin.zero_eta, Fin.mk_one, chernOnsiteBlock_apply_zero_one, Complex.ofReal_zero,
          add_zero, QuantumInformation.pauliVecMat_apply_zero_one, zero_sub, mul_one]
        calc (m : ℂ) + (γ : ℂ) = (m : ℂ) - (Complex.I * Complex.I) * (γ : ℂ) := by
              rw [Complex.I_mul_I]; ring
          _ = (m : ℂ) + Complex.I * ((γ : ℂ) * -Complex.I) := by ring
      · simp only [Fin.mk_one, Fin.zero_eta, chernOnsiteBlock_apply_one_zero, Complex.ofReal_zero,
          sub_zero, QuantumInformation.pauliVecMat_apply_one_zero, zero_add, mul_one]
        calc (m : ℂ) - (γ : ℂ) = (m : ℂ) + (Complex.I * Complex.I) * (γ : ℂ) := by
              rw [Complex.I_mul_I]; ring
          _ = (m : ℂ) + Complex.I * ((γ : ℂ) * Complex.I) := by ring
      · simp
    · have hrne : r' ≠ r := fun h ↦ hrr (congrArg Subtype.val h)
      simp only [hrr, hrne, ↓reduceIte, mul_zero, add_zero]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_chernOnsiteSigmaY S).eq,
      star_trivial]

private lemma chernRealSpaceOBC_conjTranspose_eq (S : Finset (ℤ × ℤ)) (m γ : ℝ) :
    (chernRealSpaceOBC S m γ)ᴴ = chernRealSpaceOBC S m (-γ) := by
  obtain ⟨hdecomp, hH, hA⟩ := chernRealSpaceOBC_decomp S m γ
  obtain ⟨hdecomp', _, _⟩ := chernRealSpaceOBC_decomp S m (-γ)
  rw [hdecomp, hdecomp', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hA.eq,
    Complex.star_def, Complex.conj_I, neg_smul, neg_smul, smul_neg]

/-- Exact pseudo-Hermiticity of the single-layer non-Hermitian Chern Hamiltonian on any
rectangular lattice `rectLattice Lx Ly` under $\sigma_x \otimes \mathcal{P}$:
$(\sigma_x \otimes \mathcal{P}) H (\sigma_x \otimes \mathcal{P}) = H^\dagger$. -/
theorem chernRealSpaceOBC_pseudoHermitian_inv (Lx Ly : ℕ) (m γ : ℝ) :
    chernSigmaXInv Lx Ly * chernRealSpaceOBC (rectLattice Lx Ly) m γ * chernSigmaXInv Lx Ly =
      (chernRealSpaceOBC (rectLattice Lx Ly) m γ)ᴴ := by
  rw [chernRealSpaceOBC_conjTranspose_eq]
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [chernSigmaXInv,
    mul_permInvMat_apply (prod_involutive (rectInv_involutive Lx Ly) flipFin2_involutive),
    permInvMat_mul_apply]
  simp only [chernRealSpaceOBC_apply, rectInv_val]
  have h1 : (((Lx : ℤ) - 1 - r'.1.1, (Ly : ℤ) - 1 - r'.1.2) =
      ((Lx : ℤ) - 1 - r.1.1, (Ly : ℤ) - 1 - r.1.2)) ↔ (r'.1 = r.1) := by
    simp only [Prod.ext_iff]; omega
  have h2 : (((Lx : ℤ) - 1 - r'.1.1, (Ly : ℤ) - 1 - r'.1.2) =
      ((Lx : ℤ) - 1 - r.1.1 + 1, (Ly : ℤ) - 1 - r.1.2)) ↔ (r'.1 = (r.1.1 - 1, r.1.2)) := by
    simp only [Prod.ext_iff]; omega
  have h3 : (((Lx : ℤ) - 1 - r'.1.1, (Ly : ℤ) - 1 - r'.1.2) =
      ((Lx : ℤ) - 1 - r.1.1 - 1, (Ly : ℤ) - 1 - r.1.2)) ↔ (r'.1 = (r.1.1 + 1, r.1.2)) := by
    simp only [Prod.ext_iff]; omega
  have h4 : (((Lx : ℤ) - 1 - r'.1.1, (Ly : ℤ) - 1 - r'.1.2) =
      ((Lx : ℤ) - 1 - r.1.1, (Ly : ℤ) - 1 - r.1.2 + 1)) ↔ (r'.1 = (r.1.1, r.1.2 - 1)) := by
    simp only [Prod.ext_iff]; omega
  have h5 : (((Lx : ℤ) - 1 - r'.1.1, (Ly : ℤ) - 1 - r'.1.2) =
      ((Lx : ℤ) - 1 - r.1.1, (Ly : ℤ) - 1 - r.1.2 - 1)) ↔ (r'.1 = (r.1.1, r.1.2 + 1)) := by
    simp only [Prod.ext_iff]; omega
  simp only [h1, h2, h3, h4, h5, chernOnsiteBlock_flip, chernHopPlusX_flip, chernHopMinusX_flip,
    chernHopPlusY_flip, chernHopMinusY_flip]
  rcases r with ⟨⟨x, y⟩, hr⟩; rcases r' with ⟨⟨x', y'⟩, hr'⟩
  simp only [Prod.mk.injEq]; split_ifs <;> simp_all <;> omega

/-- Exact antiunitary symmetry $\Theta_y = (\mathbb{I}_2 \otimes \mathcal{P}_y) K$ of the
single-layer non-Hermitian Chern Hamiltonian on any rectangular lattice `rectLattice Lx Ly`. -/
theorem chernRealSpaceOBC_antiunitary_reflectY (Lx Ly : ℕ) (m γ : ℝ) :
    chernReflectY Lx Ly * (chernRealSpaceOBC (rectLattice Lx Ly) m γ).map (starRingEnd ℂ) *
        chernReflectY Lx Ly =
      chernRealSpaceOBC (rectLattice Lx Ly) m γ := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [chernReflectY,
    mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
    permInvMat_mul_apply, Matrix.map_apply]
  simp only [chernRealSpaceOBC_apply, rectReflectY_val, starRingEnd_apply]
  have h1 : ((r'.1.1, (Ly : ℤ) - 1 - r'.1.2) = (r.1.1, (Ly : ℤ) - 1 - r.1.2)) ↔
      (r'.1 = r.1) := by simp only [Prod.ext_iff]; omega
  have h2 : ((r'.1.1, (Ly : ℤ) - 1 - r'.1.2) = (r.1.1 + 1, (Ly : ℤ) - 1 - r.1.2)) ↔
      (r'.1 = (r.1.1 + 1, r.1.2)) := by simp only [Prod.ext_iff]; omega
  have h3 : ((r'.1.1, (Ly : ℤ) - 1 - r'.1.2) = (r.1.1 - 1, (Ly : ℤ) - 1 - r.1.2)) ↔
      (r'.1 = (r.1.1 - 1, r.1.2)) := by simp only [Prod.ext_iff]; omega
  have h4 : ((r'.1.1, (Ly : ℤ) - 1 - r'.1.2) = (r.1.1, (Ly : ℤ) - 1 - r.1.2 + 1)) ↔
      (r'.1 = (r.1.1, r.1.2 - 1)) := by simp only [Prod.ext_iff]; omega
  have h5 : ((r'.1.1, (Ly : ℤ) - 1 - r'.1.2) = (r.1.1, (Ly : ℤ) - 1 - r.1.2 - 1)) ↔
      (r'.1 = (r.1.1, r.1.2 + 1)) := by simp only [Prod.ext_iff]; omega
  simp only [apply_ite (star : ℂ → ℂ), star_zero, h1, h2, h3, h4, h5, chernOnsiteBlock_star,
    chernHopPlusX_star, chernHopMinusX_star, chernHopPlusY_star, chernHopMinusY_star]
  rcases r with ⟨⟨x, y⟩, hr⟩; rcases r' with ⟨⟨x', y'⟩, hr'⟩
  simp only [Prod.mk.injEq]; split_ifs <;> simp_all; omega

/-- The antiunitary operator $\Theta_y = (\mathbb{I}_2 \otimes \mathcal{P}_y) K$ anticommutes with
the onsite Pauli operator $\sigma_y \otimes \mathbb{I}_{\mathrm{lat}}$. -/
theorem chernReflectY_anticomm_chernOnsiteSigmaY (Lx Ly : ℕ) :
    chernReflectY Lx Ly * (chernOnsiteSigmaY (rectLattice Lx Ly)).map (starRingEnd ℂ) =
      -(chernOnsiteSigmaY (rectLattice Lx Ly) * chernReflectY Lx Ly) := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [chernReflectY, permInvMat_mul_apply, Matrix.neg_apply,
    mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
    Matrix.map_apply]
  simp only [chernOnsiteSigmaY_apply, starRingEnd_apply]
  have hrr : (r' = rectReflectY Lx Ly r) ↔ (rectReflectY Lx Ly r' = r) :=
    ⟨fun h ↦ by rw [h, rectReflectY_rectReflectY], fun h ↦ by rw [← h, rectReflectY_rectReflectY]⟩
  by_cases h : r' = rectReflectY Lx Ly r
  · simp only [h, rectReflectY_rectReflectY, ↓reduceIte]
    fin_cases s <;> fin_cases s' <;>
      simp [QuantumInformation.pauliVecMat_apply_zero_zero,
        QuantumInformation.pauliVecMat_apply_zero_one,
        QuantumInformation.pauliVecMat_apply_one_zero,
        QuantumInformation.pauliVecMat_apply_one_one]
  · have h' : rectReflectY Lx Ly r' ≠ r := fun hc ↦ h (hrr.mpr hc)
    simp [h, h']

/-- Every nonzero eigenstate of `chernRealSpaceOBC (rectLattice Lx Ly) m γ` that is a
$\Theta_y$-eigenstate (`chernReflectY Lx Ly *ᵥ star ψ = α • ψ`, `α ≠ 0`) has a strictly real
eigenvalue `E.im = 0`, and when `γ ≠ 0` has vanishing onsite $\sigma_y$ expectation value. -/
theorem chernRealSpaceOBC_eigenvalue_real_of_reflectY_eigenstate (Lx Ly : ℕ) (m γ : ℝ)
    {ψ : rectLattice Lx Ly × Fin 2 → ℂ} {E α : ℂ} (hψ : ψ ≠ 0) (hα : α ≠ 0)
    (heig : chernRealSpaceOBC (rectLattice Lx Ly) m γ *ᵥ ψ = E • ψ)
    (hθ : chernReflectY Lx Ly *ᵥ star ψ = α • ψ) :
    E.im = 0 ∧ (γ ≠ 0 → star ψ ⬝ᵥ (chernOnsiteSigmaY (rectLattice Lx Ly) *ᵥ ψ) = 0) := by
  have hcomm : chernReflectY Lx Ly * (chernRealSpaceOBC (rectLattice Lx Ly) m γ).map
      (starRingEnd ℂ) = chernRealSpaceOBC (rectLattice Lx Ly) m γ * chernReflectY Lx Ly := by
    calc chernReflectY Lx Ly * (chernRealSpaceOBC (rectLattice Lx Ly) m γ).map (starRingEnd ℂ)
        = (chernReflectY Lx Ly * (chernRealSpaceOBC (rectLattice Lx Ly) m γ).map (starRingEnd ℂ) *
            chernReflectY Lx Ly) * chernReflectY Lx Ly := by
          rw [Matrix.mul_assoc, (chernReflectY_props Lx Ly).2.1, Matrix.mul_one]
      _ = chernRealSpaceOBC (rectLattice Lx Ly) m γ * chernReflectY Lx Ly := by
          rw [chernRealSpaceOBC_antiunitary_reflectY]
  have hE := (eigenvalue_im_eq_zero_of_antiunitary_eigenstate hcomm hψ hα heig hθ).1
  refine ⟨hE, fun hγ ↦ ?_⟩
  obtain ⟨hdecomp, hH, hA⟩ := chernRealSpaceOBC_decomp (rectLattice Lx Ly) m γ
  have hzero := (eigenvalue_im_eq_zero_iff_expectation_antiHermitian hdecomp hH hA hψ heig).mp hE
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hγ)

/-- Decomposition of the real-space OBC non-Hermitian QSH Hamiltonian into its Hermitian limit
and anti-Hermitian onsite operator $i\gamma(s_z \otimes \sigma_y \otimes
\mathbb{I}_{\mathrm{lat}})$,
matching the opposite non-Hermitian parameters $+\gamma$ and $-\gamma$ on the two Chern layers. -/
theorem qshRealSpaceOBC_decomp (S : Finset (ℤ × ℤ)) (m₁ m₂ γ μ : ℝ) :
    qshRealSpaceOBC S m₁ m₂ γ μ =
        qshRealSpaceOBC S m₁ m₂ 0 μ + Complex.I • (γ • qshOnsiteSzSigmaY S) ∧
      (qshRealSpaceOBC S m₁ m₂ 0 μ).IsHermitian ∧
      (γ • qshOnsiteSzSigmaY S).IsHermitian := by
  refine ⟨?_, isHermitian_qshRealSpaceOBC_zero S m₁ m₂ μ, ?_⟩
  · have hC1 := (chernRealSpaceOBC_decomp S m₁ γ).1
    have hC2 := (chernRealSpaceOBC_decomp S (-m₂) (-γ)).1
    ext ⟨r, a⟩ ⟨r', b⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      qshRealSpaceOBC_def, qshOnsiteSzSigmaY_def, qshBilayerHam_apply]
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
      rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
    · simp only [ha, hb, and_self, ↓reduceIte]
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul] using
        congrFun (congrFun hC1 (r, qshSpinIdx a)) (r', qshSpinIdx b)
    · simp [ha, hb]
    · simp [ha, hb]
    · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte, Matrix.neg_apply]
      have h2 := congrFun (congrFun hC2 (r, qshSpinIdx a)) (r', qshSpinIdx b)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_neg] at h2
      rw [h2]; ring
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_qshOnsiteSzSigmaY S).eq,
      star_trivial]

/-- Exact pseudo-Hermiticity of the two-layer non-Hermitian QSH Hamiltonian on any rectangular
lattice `rectLattice Lx Ly` under $s_0 \otimes \sigma_x \otimes \mathcal{P}$, valid for all
parameters $m_1, m_2, \gamma, \mu \in \mathbb{R}$. -/
theorem qshRealSpaceOBC_pseudoHermitian_inv (Lx Ly : ℕ) (m₁ m₂ γ μ : ℝ) :
    qshSigmaXS0Inv Lx Ly * qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ *
        qshSigmaXS0Inv Lx Ly =
      (qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ)ᴴ := by
  have h1 := chernRealSpaceOBC_pseudoHermitian_inv Lx Ly m₁ γ
  have h2 := chernRealSpaceOBC_pseudoHermitian_inv Lx Ly (-m₂) (-γ)
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [qshSigmaXS0Inv,
    mul_permInvMat_apply (prod_involutive (rectInv_involutive Lx Ly) qshFlipSpin_involutive),
    permInvMat_mul_apply, Matrix.conjTranspose_apply]
  simp only [qshRealSpaceOBC_def, qshBilayerHam_apply, qshLayerIdx_qshFlipSpin,
    qshSpinIdx_qshFlipSpin]
  have hrr : (rectInv Lx Ly r = rectInv Lx Ly r') ↔ (r' = r) :=
    ⟨fun h ↦ by have := congrArg (rectInv Lx Ly) h; rw [rectInv_rectInv, rectInv_rectInv] at this
                exact this.symm, fun h ↦ by rw [h]⟩
  have hss : (flipFin2 (qshSpinIdx a) = flipFin2 (qshSpinIdx b)) ↔
      (qshSpinIdx b = qshSpinIdx a) :=
    ⟨fun h ↦ by have := congrArg flipFin2 h; rw [flipFin2_involutive, flipFin2_involutive] at this
                exact this.symm, fun h ↦ by rw [h]⟩
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    have e1 := congrFun (congrFun h1 (r, qshSpinIdx a)) (r', qshSpinIdx b)
    rw [chernSigmaXInv,
      mul_permInvMat_apply (prod_involutive (rectInv_involutive Lx Ly) flipFin2_involutive),
      permInvMat_mul_apply, Matrix.conjTranspose_apply] at e1
    exact e1
  · simp only [ha, hb, zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte, ne_eq,
      not_false_eq_true, true_and, hrr, hss, apply_ite (star : ℂ → ℂ), star_zero,
      Complex.star_def, Complex.conj_ofReal]
  · simp only [ha, hb, zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte, ne_eq,
      not_false_eq_true, true_and, hrr, hss, apply_ite (star : ℂ → ℂ), star_zero,
      Complex.star_def, Complex.conj_ofReal]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte]
    have e2 := congrFun (congrFun h2 (r, qshSpinIdx a)) (r', qshSpinIdx b)
    rw [chernSigmaXInv,
      mul_permInvMat_apply (prod_involutive (rectInv_involutive Lx Ly) flipFin2_involutive),
      permInvMat_mul_apply, Matrix.conjTranspose_apply] at e2
    exact e2

/-- Exact antiunitary symmetry $\Theta_y = (\mathbb{I}_4 \otimes \mathcal{P}_y) K$ of the
two-layer non-Hermitian QSH Hamiltonian on any rectangular lattice `rectLattice Lx Ly`, valid
for all parameters $m_1, m_2, \gamma, \mu \in \mathbb{R}$. -/
theorem qshRealSpaceOBC_antiunitary_reflectY (Lx Ly : ℕ) (m₁ m₂ γ μ : ℝ) :
    qshReflectY Lx Ly * (qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ).map (starRingEnd ℂ) *
        qshReflectY Lx Ly =
      qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ := by
  have h1 := chernRealSpaceOBC_antiunitary_reflectY Lx Ly m₁ γ
  have h2 := chernRealSpaceOBC_antiunitary_reflectY Lx Ly (-m₂) (-γ)
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [qshReflectY,
    mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
    permInvMat_mul_apply, Matrix.map_apply]
  simp only [qshRealSpaceOBC_def, qshBilayerHam_apply]
  have hrr : (rectReflectY Lx Ly r = rectReflectY Lx Ly r') ↔ (r = r') :=
    ⟨fun h ↦ by have := congrArg (rectReflectY Lx Ly) h
                rw [rectReflectY_rectReflectY, rectReflectY_rectReflectY] at this; exact this,
     fun h ↦ by rw [h]⟩
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    have e1 := congrFun (congrFun h1 (r, qshSpinIdx a)) (r', qshSpinIdx b)
    rw [chernReflectY,
      mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
      permInvMat_mul_apply, Matrix.map_apply] at e1
    exact e1
  · simp only [ha, hb, zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte, ne_eq,
      not_false_eq_true, true_and, hrr, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
  · simp only [ha, hb, zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte, ne_eq,
      not_false_eq_true, true_and, hrr, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte]
    have e2 := congrFun (congrFun h2 (r, qshSpinIdx a)) (r', qshSpinIdx b)
    rw [chernReflectY,
      mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
      permInvMat_mul_apply, Matrix.map_apply] at e2
    exact e2

/-- The antiunitary operator $\Theta_y = (\mathbb{I}_4 \otimes \mathcal{P}_y) K$ anticommutes with
the QSH onsite operator $s_z \otimes \sigma_y \otimes \mathbb{I}_{\mathrm{lat}}$. -/
theorem qshReflectY_anticomm_qshOnsiteSzSigmaY (Lx Ly : ℕ) :
    qshReflectY Lx Ly * (qshOnsiteSzSigmaY (rectLattice Lx Ly)).map (starRingEnd ℂ) =
      -(qshOnsiteSzSigmaY (rectLattice Lx Ly) * qshReflectY Lx Ly) := by
  have hC := chernReflectY_anticomm_chernOnsiteSigmaY Lx Ly
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [qshReflectY, permInvMat_mul_apply, Matrix.neg_apply,
    mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
    Matrix.map_apply]
  simp only [qshOnsiteSzSigmaY_def, qshBilayerHam_apply]
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    have e := congrFun (congrFun hC (r, qshSpinIdx a)) (r', qshSpinIdx b)
    rw [chernReflectY, permInvMat_mul_apply, Matrix.neg_apply,
      mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
      Matrix.map_apply] at e
    exact e
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte, Matrix.neg_apply, map_neg]
    have e := congrFun (congrFun hC (r, qshSpinIdx a)) (r', qshSpinIdx b)
    rw [chernReflectY, permInvMat_mul_apply, Matrix.neg_apply,
      mul_permInvMat_apply (prod_fst_involutive (rectReflectY_involutive Lx Ly)),
      Matrix.map_apply] at e
    rw [e, neg_neg]

/-- Every nonzero eigenstate of `qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ` that is a
$\Theta_y$-eigenstate (`qshReflectY Lx Ly *ᵥ star ψ = α • ψ`, `α ≠ 0`) has a strictly real
eigenvalue `E.im = 0`, and when `γ ≠ 0` has vanishing $s_z \otimes \sigma_y$ expectation value. -/
theorem qshRealSpaceOBC_eigenvalue_real_of_reflectY_eigenstate (Lx Ly : ℕ) (m₁ m₂ γ μ : ℝ)
    {ψ : rectLattice Lx Ly × Fin 4 → ℂ} {E α : ℂ} (hψ : ψ ≠ 0) (hα : α ≠ 0)
    (heig : qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ *ᵥ ψ = E • ψ)
    (hθ : qshReflectY Lx Ly *ᵥ star ψ = α • ψ) :
    E.im = 0 ∧ (γ ≠ 0 → star ψ ⬝ᵥ (qshOnsiteSzSigmaY (rectLattice Lx Ly) *ᵥ ψ) = 0) := by
  have hcomm : qshReflectY Lx Ly *
      (qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ).map (starRingEnd ℂ) =
      qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ * qshReflectY Lx Ly := by
    calc qshReflectY Lx Ly *
            (qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ).map (starRingEnd ℂ)
        = (qshReflectY Lx Ly *
            (qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ).map (starRingEnd ℂ) *
            qshReflectY Lx Ly) * qshReflectY Lx Ly := by
          rw [Matrix.mul_assoc, (qshReflectY_props Lx Ly).2.1, Matrix.mul_one]
      _ = qshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ γ μ * qshReflectY Lx Ly := by
          rw [qshRealSpaceOBC_antiunitary_reflectY]
  have hE := (eigenvalue_im_eq_zero_of_antiunitary_eigenstate hcomm hψ hα heig hθ).1
  refine ⟨hE, fun hγ ↦ ?_⟩
  obtain ⟨hdecomp, hH, hA⟩ := qshRealSpaceOBC_decomp (rectLattice Lx Ly) m₁ m₂ γ μ
  have hzero := (eigenvalue_im_eq_zero_iff_expectation_antiHermitian hdecomp hH hA hψ heig).mp hE
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hγ)

end RepairedSymmetries

/-! ### Section 4: Counterexamples to Literal Formulas and Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

/-- Counterexample showing that the onsite spin-flip matrix $\sigma_x \otimes \mathbb{I}$ fails
pseudo-Hermiticity on `rectLattice 2 2` for every $(m, \gamma) \in \mathbb{R}^2$, because it
reverses the directed hopping blocks without inverting the lattice coordinates. -/
theorem erratum_sec_S7_chern_sigmaXId_not_pseudoHermitian (m γ : ℝ) :
    chernSigmaXId 2 2 * chernRealSpaceOBC (rectLattice 2 2) m γ * chernSigmaXId 2 2 ≠
      (chernRealSpaceOBC (rectLattice 2 2) m γ)ᴴ := by
  intro heq
  rw [chernRealSpaceOBC_conjTranspose_eq] at heq
  let r₀ : rectLattice 2 2 := ⟨(0, 0), mem_rectLattice_iff.mpr (by omega)⟩
  let r₁ : rectLattice 2 2 := ⟨(1, 0), mem_rectLattice_iff.mpr (by omega)⟩
  have h := congrFun (congrFun heq (r₀, (0 : Fin 2))) (r₁, (1 : Fin 2))
  rw [chernSigmaXId,
    mul_permInvMat_apply (prod_snd_involutive flipFin2_involutive),
    permInvMat_mul_apply] at h
  simp only [flipFin2, chernRealSpaceOBC_apply, r₀, r₁] at h
  norm_num at h

/-- Counterexample showing that the antiunitary operator $(\sigma_x \otimes \mathcal{P}) K$ fails
to commute with `chernRealSpaceOBC (rectLattice 2 2) m γ` for every $(m, \gamma) \in \mathbb{R}^2$,
because complex conjugation and $\sigma_x$ both flip the imaginary $\pm i \sigma_z / 2$ part of
the $y$-hopping block. -/
theorem erratum_sec_S7_chern_sigmaXInv_conj_ne (m γ : ℝ) :
    chernSigmaXInv 2 2 * (chernRealSpaceOBC (rectLattice 2 2) m γ).map (starRingEnd ℂ) *
        chernSigmaXInv 2 2 ≠
      chernRealSpaceOBC (rectLattice 2 2) m γ := by
  intro heq
  let r₀ : rectLattice 2 2 := ⟨(0, 0), mem_rectLattice_iff.mpr (by omega)⟩
  let r₁ : rectLattice 2 2 := ⟨(0, 1), mem_rectLattice_iff.mpr (by omega)⟩
  have h := congrFun (congrFun heq (r₀, (0 : Fin 2))) (r₁, (0 : Fin 2))
  rw [chernSigmaXInv,
    mul_permInvMat_apply (prod_involutive (rectInv_involutive 2 2) flipFin2_involutive),
    permInvMat_mul_apply, Matrix.map_apply] at h
  simp only [flipFin2, chernRealSpaceOBC_apply, rectInv_val, starRingEnd_apply, r₀, r₁] at h
  norm_num at h
  have him := congrArg Complex.im h
  norm_num at him

/-- Counterexample showing that the time-reversal operator
$\mathcal{T} = ((i s_y) \otimes \mathbb{I}_\sigma \otimes \mathbb{I}) K$ does not commute with
`qshRealSpaceOBC (rectLattice 1 1) m m γ μ` whenever $m \neq 0$ or $\gamma \neq 0$, because the
two Chern layers have opposite-sign onsite blocks $(+m, +\gamma)$ and $(-m, -\gamma)$. -/
theorem erratum_sec_S7_qsh_trs_broken {m γ μ : ℝ} (h : m ≠ 0 ∨ γ ≠ 0) :
    qshTrsMat 1 1 * (qshRealSpaceOBC (rectLattice 1 1) m m γ μ).map (starRingEnd ℂ) ≠
      qshRealSpaceOBC (rectLattice 1 1) m m γ μ * qshTrsMat 1 1 := by
  intro heq
  let r₀ : rectLattice 1 1 := ⟨(0, 0), mem_rectLattice_iff.mpr (by omega)⟩
  have h03 := congrFun (congrFun heq (r₀, (0 : Fin 4))) (r₀, (3 : Fin 4))
  have h12 := congrFun (congrFun heq (r₀, (1 : Fin 4))) (r₀, (2 : Fin 4))
  rw [qshTrsMat_mul_apply, mul_qshTrsMat_apply, Matrix.map_apply] at h03 h12
  simp only [qshFlipLayer, qshLayerIdx_def, qshSpinIdx_def, qshRealSpaceOBC_def,
    qshBilayerHam_apply,
    chernRealSpaceOBC_apply, starRingEnd_apply, r₀] at h03 h12
  norm_num at h03 h12
  have hr1 := congrArg Complex.re h03
  have hr2 := congrArg Complex.re h12
  simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hr1 hr2
  rcases h with hm | hγ
  · exact hm (by linarith)
  · exact hγ (by linarith)

/-- Explicit non-vacuity witness for `chernRealSpaceOBC_eigenvalue_real_of_reflectY_eigenstate`:
on `rectLattice 1 2` with $m = 1$ and $\gamma = 1/50$, there exists a nonzero simultaneous
eigenstate $\psi$ of `chernRealSpaceOBC (rectLattice 1 2) 1 (1 / 50)` and $\Theta_y$ (with
$\alpha = 1$) whose eigenvalue $E$ is strictly real. -/
theorem exists_nonvacuous_chern_reflectY_real_eigenstate :
    ∃ (ψ : rectLattice 1 2 × Fin 2 → ℂ) (E : ℂ),
      ψ ≠ 0 ∧
      chernRealSpaceOBC (rectLattice 1 2) 1 (1 / 50) *ᵥ ψ = E • ψ ∧
      chernReflectY 1 2 *ᵥ star ψ = (1 : ℂ) • ψ ∧
      E.im = 0 := by
  let lam : ℝ := Real.sqrt (5 / 4)
  have hlam_sq : lam ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by norm_num)
  let E2 : ℝ := 3 / 2 - (1 / 50 : ℝ) ^ 2 + lam
  have hE2_pos : 0 < E2 := by dsimp [E2]; linarith
  let E : ℝ := Real.sqrt E2
  have hE_ne : E ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hE2_pos)
  have hE_sq : E ^ 2 = E2 := Real.sq_sqrt (le_of_lt hE2_pos)
  let q : ℝ := lam + 1
  let r : ℝ := -(1 / 2)
  let p : ℝ := ((3 / 2 + 1 / 50) * q - (1 / 2) * r) / E
  let s : ℝ := ((1 / 2) * q + (1 / 2 - 1 / 50) * r) / E
  have hEp : (3 / 2 + 1 / 50) * q - (1 / 2) * r = E * p := by dsimp [p]; field_simp [hE_ne]
  have hEs : (1 / 2) * q + (1 / 2 - 1 / 50) * r = E * s := by dsimp [s]; field_simp [hE_ne]
  have hEq : (3 / 2 - 1 / 50) * p + (1 / 2) * s = E * q := by
    refine mul_left_cancel₀ hE_ne ?_
    calc E * ((3 / 2 - 1 / 50) * p + (1 / 2) * s)
        = (3 / 2 - 1 / 50) * (E * p) + (1 / 2) * (E * s) := by ring
      _ = (3 / 2 - 1 / 50) * ((3 / 2 + 1 / 50) * q - (1 / 2) * r) +
          (1 / 2) * ((1 / 2) * q + (1 / 2 - 1 / 50) * r) := by rw [← hEp, ← hEs]
      _ = (3 / 2 - (1 / 50 : ℝ) ^ 2 + lam) * (lam + 1) + (5 / 4 - lam ^ 2) := by
          dsimp [q, r]; ring
      _ = E2 * q := by rw [hlam_sq]; dsimp [E2, q]; ring
      _ = E * (E * q) := by rw [← hE_sq]; ring
  have hEr : -(1 / 2) * p + (1 / 2 + 1 / 50) * s = E * r := by
    refine mul_left_cancel₀ hE_ne ?_
    calc E * (-(1 / 2) * p + (1 / 2 + 1 / 50) * s)
        = -(1 / 2) * (E * p) + (1 / 2 + 1 / 50) * (E * s) := by ring
      _ = -(1 / 2) * ((3 / 2 + 1 / 50) * q - (1 / 2) * r) +
          (1 / 2 + 1 / 50) * ((1 / 2) * q + (1 / 2 - 1 / 50) * r) := by rw [← hEp, ← hEs]
      _ = E2 * r := by dsimp [E2, q, r]; ring
      _ = E * (E * r) := by rw [← hE_sq]; ring
  have hEpC : ((3 / 2 + 1 / 50 : ℂ) * (q : ℂ) - (1 / 2 : ℂ) * (r : ℂ)) = (E : ℂ) * (p : ℂ) := by
    have h := congrArg Complex.ofReal hEp; push_cast at h; exact h
  have hEsC : ((1 / 2 : ℂ) * (q : ℂ) + (1 / 2 - 1 / 50 : ℂ) * (r : ℂ)) = (E : ℂ) * (s : ℂ) := by
    have h := congrArg Complex.ofReal hEs; push_cast at h; exact h
  have hEqC : ((3 / 2 - 1 / 50 : ℂ) * (p : ℂ) + (1 / 2 : ℂ) * (s : ℂ)) = (E : ℂ) * (q : ℂ) := by
    have h := congrArg Complex.ofReal hEq; push_cast at h; exact h
  have hErC : (-(1 / 2 : ℂ) * (p : ℂ) + (1 / 2 + 1 / 50 : ℂ) * (s : ℂ)) = (E : ℂ) * (r : ℂ) := by
    have h := congrArg Complex.ofReal hEr; push_cast at h; exact h
  have hrC : (r : ℂ) = -(1 / 2 : ℂ) := by dsimp [r]; push_cast; rfl
  let r₀ : rectLattice 1 2 := ⟨(0, 0), mem_rectLattice_iff.mpr (by omega)⟩
  let r₁ : rectLattice 1 2 := ⟨(0, 1), mem_rectLattice_iff.mpr (by omega)⟩
  let ψ : rectLattice 1 2 × Fin 2 → ℂ := fun ⟨x, spin⟩ ↦
    if x.1.2 = 0 then
      if spin = 0 then (p : ℂ) + Complex.I * r else (q : ℂ) + Complex.I * s
    else
      if spin = 0 then (p : ℂ) - Complex.I * r else (q : ℂ) - Complex.I * s
  have hrect_univ : (Finset.univ : Finset (rectLattice 1 2)) = {r₀, r₁} := by
    ext ⟨⟨x, y⟩, hxy⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, true_iff, r₀, r₁]
    have hb := mem_rectLattice_iff.mp hxy; omega
  have hr₀_ne_r₁ : r₀ ≠ r₁ := by
    intro h; have := congrArg (fun z : rectLattice 1 2 ↦ z.1.2) h; norm_num [r₀, r₁] at this
  have hψ_ne : ψ ≠ 0 := by
    intro h0; have him := congrArg Complex.im (congrFun h0 (r₀, (0 : Fin 2)))
    simp [ψ, r₀, r] at him
  have hθ : chernReflectY 1 2 *ᵥ star ψ = (1 : ℂ) • ψ := by
    ext ⟨⟨⟨x, y⟩, hxy⟩, spin⟩
    rw [chernReflectY, permInvMat_mulVec_apply, one_smul]
    have hb := mem_rectLattice_iff.mp hxy
    have hy01 : y = 0 ∨ y = 1 := by omega
    rcases hy01 with rfl | rfl <;> fin_cases spin <;>
      simp [rectReflectY, ψ, sub_eq_add_neg]
  have heig : chernRealSpaceOBC (rectLattice 1 2) 1 (1 / 50) *ᵥ ψ = (E : ℂ) • ψ := by
    rw [hrC] at hEpC hEsC hErC
    ext ⟨⟨⟨x, y⟩, hxy⟩, spin⟩
    have hb := mem_rectLattice_iff.mp hxy
    have hx0 : x = 0 := by omega
    have hy01 : y = 0 ∨ y = 1 := by omega
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hrect_univ,
      Finset.sum_pair hr₀_ne_r₁, Fin.sum_univ_two, Fin.sum_univ_two]
    subst hx0
    rcases hy01 with rfl | rfl <;> fin_cases spin <;>
      simp only [chernRealSpaceOBC_apply, Pi.smul_apply, smul_eq_mul, ψ, r₀, r₁] <;>
      norm_num
    · ring_nf; rw [Complex.I_sq]; linear_combination hEpC + Complex.I * hErC
    · ring_nf; rw [Complex.I_sq]; linear_combination hEqC + Complex.I * hEsC
    · ring_nf; rw [Complex.I_sq]; linear_combination hEpC - Complex.I * hErC
    · ring_nf; rw [Complex.I_sq]; linear_combination hEqC - Complex.I * hEsC
  exact ⟨ψ, (E : ℂ), hψ_ne, heig, hθ, Complex.ofReal_im E⟩

/-- Explicit non-vacuity witness for `qshRealSpaceOBC_eigenvalue_real_of_reflectY_eigenstate`:
embedding the single-layer $\Theta_y$-eigenstate into layer $0$ of `qshRealSpaceOBC` at $\mu = 0$
yields a nonzero real-energy $\Theta_y$-eigenstate on `rectLattice 1 2`. -/
theorem exists_nonvacuous_qsh_reflectY_real_eigenstate :
    ∃ (ψ : rectLattice 1 2 × Fin 4 → ℂ) (E : ℂ),
      ψ ≠ 0 ∧
      qshRealSpaceOBC (rectLattice 1 2) 1 1 (1 / 50) 0 *ᵥ ψ = E • ψ ∧
      qshReflectY 1 2 *ᵥ star ψ = (1 : ℂ) • ψ ∧
      E.im = 0 := by
  obtain ⟨φ, E, hφ_ne, hφ_eig, hφ_θ, hE_im⟩ := exists_nonvacuous_chern_reflectY_real_eigenstate
  let ψ : rectLattice 1 2 × Fin 4 → ℂ := fun (r, a) ↦
    if qshLayerIdx a = 0 then φ (r, qshSpinIdx a) else 0
  have hψ_ne : ψ ≠ 0 := by
    intro h0; apply hφ_ne; ext ⟨r, s⟩
    have ha : qshLayerIdx ⟨s.val, by omega⟩ = 0 := by fin_cases s <;> rfl
    have hs : qshSpinIdx ⟨s.val, by omega⟩ = s := by fin_cases s <;> rfl
    simpa [ψ, ha, hs] using congrFun h0 (r, ⟨s.val, by omega⟩)
  have hψ_θ : qshReflectY 1 2 *ᵥ star ψ = (1 : ℂ) • ψ := by
    ext ⟨r, a⟩
    rw [qshReflectY, permInvMat_mulVec_apply, one_smul]
    simp only [Pi.star_apply, ψ]
    by_cases ha : qshLayerIdx a = 0
    · simp only [ha, ↓reduceIte]
      have h := congrFun hφ_θ (r, qshSpinIdx a)
      rw [chernReflectY, permInvMat_mulVec_apply, one_smul] at h
      exact h
    · simp [ha]
  have hψ_eig : qshRealSpaceOBC (rectLattice 1 2) 1 1 (1 / 50) 0 *ᵥ ψ = E • ψ := by
    ext ⟨r, a⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    by_cases ha : qshLayerIdx a = 0
    · have ha01 : a = 0 ∨ a = 1 := by
        fin_cases a <;> simp [qshLayerIdx_def] at ha ⊢
      have hsum (x : rectLattice 1 2) :
          (∑ b : Fin 4,
            qshRealSpaceOBC (rectLattice 1 2) 1 1 (1 / 50) 0 (r, a) (x, b) * ψ (x, b)) =
          ∑ s : Fin 2,
            chernRealSpaceOBC (rectLattice 1 2) 1 (1 / 50) (r, qshSpinIdx a) (x, s) *
              φ (x, s) := by
        rcases ha01 with rfl | rfl <;>
          simp [Fin.sum_univ_four, Fin.sum_univ_two, qshRealSpaceOBC_def,
            qshBilayerHam_apply, ψ, qshLayerIdx_def, qshSpinIdx_def]
      simp_rw [hsum]
      have h := congrFun hφ_eig (r, qshSpinIdx a)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
      simpa [ψ, ha] using h
    · have h0 (x : rectLattice 1 2) (b : Fin 4) :
          qshRealSpaceOBC (rectLattice 1 2) 1 1 (1 / 50) 0 (r, a) (x, b) * ψ (x, b) = 0 := by
        by_cases hb : qshLayerIdx b = 0
        · rw [qshRealSpaceOBC_def, qshBilayerHam_zero_offDiag _ _ r x (fun h ↦ ha (h.trans hb)),
            zero_mul]
        · simp [ψ, hb]
      simp only [h0, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul, ψ, ha, ↓reduceIte, mul_zero]
  exact ⟨ψ, E, hψ_ne, hψ_eig, hψ_θ, hE_im⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2507_17295
