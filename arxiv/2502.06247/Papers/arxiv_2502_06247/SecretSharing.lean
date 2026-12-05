module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06247.StabilizerEncoding

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Stabilizer-Based Quantum Secret Sharing and Ogawa Duality

This module formalizes qualified sets and forbidden sets for stabilizer-based quantum secret
sharing schemes, proving:

1. **Symplectic characterization of qualified sets** (`isQualifiedSet_iff_isQualifiedSymplectic`,
   Eq. (2)): an index set $J$ is qualified iff $f(S)_{(s)}^{(J)} = (f(S)^\perp)_{(s)}^{(J)}$.
2. **Complement duality between forbidden and qualified sets**
   (`isForbiddenSet_iff_isQualifiedSet_compl`, Ogawa et al.): $J$ is forbidden iff
   $\overline{J}$ is qualified.

## Main declarations

- `Papers.arxiv_2502_06247.IsQualifiedSet`,
  `Papers.arxiv_2502_06247.isQualifiedSet_iff_isQualifiedSymplectic`: operational qualified-set
  predicate and Eq. (2) equivalence.
- `Papers.arxiv_2502_06247.IsForbiddenSet`,
  `Papers.arxiv_2502_06247.isForbiddenSet_iff_isQualifiedSet_compl`: operational forbidden-set
  predicate and complement duality with qualified sets.
- `Papers.arxiv_2502_06247.stabilizerEncoderChannel_stdBasis`: action of the stabilizer
  encoding channel on standard basis matrices.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Sections 1 and 2.2
  (`arXiv.tex:47-48, 130-154`):
  - Stabilizer-based QSS access structure (`arXiv.tex:47-48, 132-138`): `IsQualifiedSet`,
    `IsForbiddenSet`.
  - Symplectic qualified-set condition Eq. (2) (`arXiv.tex:149-153`):
    `isQualifiedSet_iff_isQualifiedSymplectic`.
  - Forbidden-complement duality (`arXiv.tex:154`): `isForbiddenSet_iff_isQualifiedSet_compl`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker CStarAlgebra ComplexOrder

section Definitions

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- An index set `J : Finset ι` is a *qualified set* for `(S, χ)` if `S` is a stabilizer, `χ`
is compatible, and every stabilizer encoder admits a CPTP recovery channel `Dec` reconstructing
the secret from the `J`-shares. -/
def IsQualifiedSet (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (J : Finset ι) : Prop :=
  IsStabilizer S ∧ IsCompatibleChar S χ ∧
    ∀ (E : Matrix (ι → ZMod p)
        (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
      IsStabilizerEncoder S χ E →
        ∃ Dec : QuantumChannel (↥J → ZMod p)
            (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p),
          ∀ hE : IsStabilizerEncoder S χ E,
            Dec.comp ((marginalJChannel J).comp (stabilizerEncoderChannel E hE)) =
              QuantumChannel.id _

theorem isQualifiedSet_def (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (J : Finset ι) :
    IsQualifiedSet S χ J ↔
      IsStabilizer S ∧ IsCompatibleChar S χ ∧
        ∀ (E : Matrix (ι → ZMod p)
            (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
          IsStabilizerEncoder S χ E →
            ∃ Dec : QuantumChannel (↥J → ZMod p)
                (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p),
              ∀ hE : IsStabilizerEncoder S χ E,
                Dec.comp ((marginalJChannel J).comp (stabilizerEncoderChannel E hE)) =
                  QuantumChannel.id _ :=
  Iff.rfl

/-- An index set `J : Finset ι` is a *forbidden set* for `(S, χ)` if `S` is a stabilizer, `χ`
is compatible, and for every stabilizer encoder the marginal channel on `J` is a constant
replacement channel `QuantumChannel.replace σ hσ` independent of the secret. -/
def IsForbiddenSet (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (J : Finset ι) : Prop :=
  IsStabilizer S ∧ IsCompatibleChar S χ ∧
    ∀ (E : Matrix (ι → ZMod p)
        (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
      IsStabilizerEncoder S χ E →
        ∃ (σ : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ)
          (hσ : CStarMatrix.IsDensityMatrix σ),
          ∀ hE : IsStabilizerEncoder S χ E,
            (marginalJChannel J).comp (stabilizerEncoderChannel E hE) =
              QuantumChannel.replace σ hσ

theorem isForbiddenSet_def (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (J : Finset ι) :
    IsForbiddenSet S χ J ↔
      IsStabilizer S ∧ IsCompatibleChar S χ ∧
        ∀ (E : Matrix (ι → ZMod p)
            (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
          IsStabilizerEncoder S χ E →
            ∃ (σ : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ)
              (hσ : CStarMatrix.IsDensityMatrix σ),
              ∀ hE : IsStabilizerEncoder S χ E,
                (marginalJChannel J).comp (stabilizerEncoderChannel E hE) =
                  QuantumChannel.replace σ hσ :=
  Iff.rfl

end Definitions

section Helpers

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

private lemma ketBra_mul_ketBra {m : Type*} [Fintype m]
    (a b c d : EuclideanSpace ℂ m) :
    ketBra a b * ketBra c d = @inner ℂ _ _ b c • ketBra a d := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma sum_mul_star_sum_eq {α : Type*} [Fintype α] (r : ℂ) (f g : α → ℂ) :
    (r * ∑ u₁ : α, f u₁) * (star (∑ u₂ : α, g u₂) * star r) =
      (r * star r) * ∑ u₁ : α, ∑ u₂ : α, f u₁ * star (g u₂) := by
  rw [Finset.mul_sum, star_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₂ _ ↦ by ring

/-- Action of `stabilizerEncoderChannel E hE` on a standard basis matrix `|v₁⟩⟨v₂|`. -/
theorem stabilizerEncoderChannel_stdBasis {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E)
    (v₁ v₂ : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    stabilizerEncoderChannel E hE (CStarMatrix.stdBasis v₁ v₂) =
      CStarMatrix.ofMatrix (ketBra (codeword E v₁) (codeword E v₂)) := by
  rw [stabilizerEncoderChannel_apply]
  apply congrArg CStarMatrix.ofMatrix
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.stdBasis_apply, ketBra_apply, codeword_apply]
  rw [Finset.sum_eq_single v₂]
  · rw [Finset.sum_eq_single v₁]
    · simp
    · intro w₁ _ hw1; simp [hw1.symm]
    · intro hv1; exact absurd (Finset.mem_univ v₁) hv1
  · intro w₂ _ hw2
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun w₁ _ ↦ ?_) _
    simp [hw2.symm]
  · intro hv2; exact absurd (Finset.mem_univ v₂) hv2

private lemma partialTraceLeft_kronecker_unitary_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : Aᴴ * A = 1) (Y : Matrix (m × n) (m × n) ℂ) :
    Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y * (A ⊗ₖ (1 : Matrix n n ℂ))ᴴ) =
      Matrix.partialTraceLeft Y := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ∑ k : m,
        ∑ p₂ : m × n,
          (∑ p₁ : m × n,
              (A k p₁.1 * (if i = p₁.2 then (1 : ℂ) else 0)) * Y p₁ p₂) *
            star (A k p₂.1 * (if j = p₂.2 then (1 : ℂ) else 0))
      = ∑ k : m, ∑ x₂ : m, ∑ x₁ : m,
          A k x₁ * Y (x₁, i) (x₂, j) * star (A k x₂) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one, Fintype.sum_prod_type]
            rw [Finset.sum_comm, Finset.sum_eq_single i]
            · simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
              simp only [↓reduceIte, mul_one]
            · intro y₁ _ hy1
              exact Finset.sum_eq_zero fun x₁ _ ↦ by simp [hy1.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro y₂ _ hy2
            simp [hy2.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = ∑ x₂ : m, ∑ x₁ : m, (∑ k : m, Aᴴ x₂ k * A k x₁) * Y (x₁, i) (x₂, j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.conjTranspose_apply]; ring
    _ = ∑ x : m, Y (x, i) (x, j) := by
          have h1 : ∀ x₂ x₁ : m,
              (∑ k : m, Aᴴ x₂ k * A k x₁) = if x₂ = x₁ then 1 else 0 := fun x₂ x₁ ↦ by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hA x₂ x₁
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_eq_single x₁]
          · simp
          · intro x₂ _ hx2; simp [hx2]
          · intro hx1; exact absurd (Finset.mem_univ x₁) hx1

private lemma liftBipartiteMatrix_pauliWord_kronecker_one' (J : Finset ι) (a b : ↥Jᶜ → ZMod p) :
    liftBipartiteMatrix J
        (pauliWord p ω a b ⊗ₖ (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) =
      pauliWord p ω (symplecticExtend J (a, b)).1 (symplecticExtend J (a, b)).2 := by
  suffices hsub :
      pauliWord p ω a b ⊗ₖ (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ) =
        (pauliWord p ω (symplecticExtend J (a, b)).1 (symplecticExtend J (a, b)).2).submatrix
          (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm by
    rw [hsub, submatrix_symm_liftBipartiteMatrix]
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.submatrix_apply, pauliWord_apply, Matrix.kronecker_apply, Matrix.one_apply]
  let f : ι → ℂ := fun j ↦
    singlePauli p ω ((symplecticExtend J (a, b)).1 j) ((symplecticExtend J (a, b)).2 j)
      ((subsystemSplit (ZMod p) J).symm (x₁, y₁) j)
      ((subsystemSplit (ZMod p) J).symm (x₂, y₂) j)
  have hcompl : ∏ j : {j : ι // j ∈ Jᶜ}, f j.1 = pauliWord p ω a b x₁ x₂ := by
    rw [pauliWord_apply]
    refine Fintype.prod_equiv (Equiv.refl ↥Jᶜ)
      (fun j : {j : ι // j ∈ Jᶜ} ↦ f j.1) _ fun j ↦ ?_
    have hj : j.1 ∉ J := Finset.mem_compl.mp j.2
    simp [f, symplecticExtend_fst_coe, symplecticExtend_snd_coe, hj]
  have hJ : ∏ j : {j : ι // j ∉ Jᶜ}, f j.1 = (if y₁ = y₂ then (1 : ℂ) else 0) := by
    have heq_f : ∀ j : {j : ι // j ∉ Jᶜ},
        f j.1 = if y₁ ⟨j.1, by simpa using j.2⟩ =
            y₂ ⟨j.1, by simpa using j.2⟩ then 1 else 0 := fun j ↦ by
      have hj : j.1 ∈ J := by simpa using j.2
      simp [f, hj, singlePauli_apply]
    simp_rw [heq_f]
    by_cases hy : y₁ = y₂
    · subst hy; simp
    · have hne : ∃ j : {j : ι // j ∉ Jᶜ},
          y₁ ⟨j.1, by simpa using j.2⟩ ≠ y₂ ⟨j.1, by simpa using j.2⟩ := by
        by_contra h
        push Not at h
        apply hy
        ext j
        exact h ⟨j.1, by simp [j.2]⟩
      obtain ⟨j, hj⟩ := hne
      simp only [hy, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsplit := (Fintype.prod_subtype_mul_prod_subtype (fun j : ι ↦ j ∈ Jᶜ) f).symm
  rw [Subsingleton.elim (Subtype.fintype fun j : ι ↦ j ∈ Jᶜ) (Finset.Subtype.fintype Jᶜ)]
    at hsplit
  symm
  calc (∏ j : ι, f j)
      = (∏ j : {j : ι // j ∈ Jᶜ}, f j.1) * (∏ j : {j : ι // j ∉ Jᶜ}, f j.1) := hsplit
    _ = pauliWord p ω a b x₁ x₂ * (if y₁ = y₂ then (1 : ℂ) else 0) :=
        congrArg₂ (· * ·) hcompl hJ
    _ = (∏ j : ↥Jᶜ, singlePauli p ω (a j) (b j) (x₁ j) (x₂ j)) *
          if y₁ = y₂ then 1 else 0 := by
        rw [pauliWord_apply]

private lemma pauliWord_comm_stabilizerProjector_of_mem_dual
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) {u : (ι → ZMod p) × (ι → ZMod p)}
    (hu : u ∈ TauCeti.symplecticDual (stabilizerCode hω S)) :
    pauliWord p ω u.1 u.2 * stabilizerProjector S χ =
      stabilizerProjector S χ * pauliWord p ω u.1 u.2 := by
  have hpres : ∀ (w : (ι → ZMod p) × (ι → ZMod p)),
      w ∈ TauCeti.symplecticDual (stabilizerCode hω S) →
      ∀ ψ ∈ stabilizerCodespace S χ,
        Matrix.toEuclideanLin (pauliWord p ω w.1 w.2) ψ ∈ stabilizerCodespace S χ := by
    intro w hw ψ hψ
    rw [TauCeti.mem_symplecticDual] at hw
    rw [mem_stabilizerCodespace_iff] at hψ ⊢
    intro g
    obtain ⟨i, hg_elem⟩ := eq_pauliGroupElem_pauliToSymplectic hω g.1
    have hmem : pauliToSymplectic hω g.1 ∈ stabilizerCode hω S :=
      (mem_stabilizerCode_iff S).mpr ⟨g.1, g.2, rfl⟩
    have hform : TauCeti.symplecticForm (pauliToSymplectic hω g.1) w = 0 := hw _ hmem
    have hcomm : pauliMat g.1 * pauliWord p ω w.1 w.2 = pauliWord p ω w.1 w.2 * pauliMat g.1 := by
      have hgmat : pauliMat g.1 = ω ^ i.val •
          pauliWord p ω (pauliToSymplectic hω g.1).1 (pauliToSymplectic hω g.1).2 := by
        simpa using congrArg pauliMat hg_elem
      rw [hgmat, smul_mul_assoc, mul_smul_comm, pauliWord_mul_comm hω.pow_eq_one, hform]
      simp
    calc Matrix.toEuclideanLin (pauliMat g.1) (Matrix.toEuclideanLin (pauliWord p ω w.1 w.2) ψ)
        = Matrix.toEuclideanLin (pauliMat g.1 * pauliWord p ω w.1 w.2) ψ := by
            ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = Matrix.toEuclideanLin (pauliWord p ω w.1 w.2 * pauliMat g.1) ψ := by rw [hcomm]
      _ = Matrix.toEuclideanLin (pauliWord p ω w.1 w.2)
            (Matrix.toEuclideanLin (pauliMat g.1) ψ) := by
            ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = Matrix.toEuclideanLin (pauliWord p ω w.1 w.2) ((χ g : ℂ) • ψ) := by rw [hψ g]
      _ = (χ g : ℂ) • Matrix.toEuclideanLin (pauliWord p ω w.1 w.2) ψ := map_smul _ _ _
  have hP_mul : ∀ (w : (ι → ZMod p) × (ι → ZMod p)),
      w ∈ TauCeti.symplecticDual (stabilizerCode hω S) →
      stabilizerProjector S χ * pauliWord p ω w.1 w.2 * stabilizerProjector S χ =
        pauliWord p ω w.1 w.2 * stabilizerProjector S χ := by
    intro w hw
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro ψ
    have hmemP : Matrix.toEuclideanLin (stabilizerProjector S χ) ψ ∈ stabilizerCodespace S χ := by
      rw [← range_toEuclideanLin_stabilizerProjector hS hχ]
      exact LinearMap.mem_range_self _ _
    have hmemWP := hpres w hw _ hmemP
    rw [← range_toEuclideanLin_stabilizerProjector hS hχ] at hmemWP
    obtain ⟨φ, hφ⟩ := hmemWP
    have hP_fix : Matrix.toEuclideanLin (stabilizerProjector S χ)
        (Matrix.toEuclideanLin (pauliWord p ω w.1 w.2)
          (Matrix.toEuclideanLin (stabilizerProjector S χ) ψ)) =
        Matrix.toEuclideanLin (pauliWord p ω w.1 w.2)
          (Matrix.toEuclideanLin (stabilizerProjector S χ) ψ) := by
      rw [← hφ]
      ext x
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [stabilizerProjector_mul_self hS hχ]
    ext x
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
      congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp x) hP_fix
  have hneg : (-u.1, -u.2) ∈ TauCeti.symplecticDual (stabilizerCode hω S) := by
    change -u ∈ TauCeti.symplecticDual (stabilizerCode hω S)
    exact (TauCeti.symplecticDual (stabilizerCode hω S)).neg_mem hu
  have h1 := hP_mul u hu
  have h2 := hP_mul (-u.1, -u.2) hneg
  have hadj : (pauliWord p ω u.1 u.2)ᴴ = ω ^ (u.1 ⬝ᵥ u.2).val • pauliWord p ω (-u.1) (-u.2) :=
    pauliWord_conjTranspose hω.pow_eq_one u.1 u.2
  have h3 : stabilizerProjector S χ * (pauliWord p ω u.1 u.2)ᴴ * stabilizerProjector S χ =
      (pauliWord p ω u.1 u.2)ᴴ * stabilizerProjector S χ := by
    rw [hadj, Matrix.mul_smul, Matrix.smul_mul, smul_mul_assoc, h2]
  have h4 := congrArg Matrix.conjTranspose h3
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (stabilizerProjector_isHermitian hχ).eq, Matrix.conjTranspose_conjTranspose] at h4
  calc pauliWord p ω u.1 u.2 * stabilizerProjector S χ
      = stabilizerProjector S χ * pauliWord p ω u.1 u.2 * stabilizerProjector S χ := h1.symm
    _ = stabilizerProjector S χ * (pauliWord p ω u.1 u.2 * stabilizerProjector S χ) :=
        Matrix.mul_assoc _ _ _
    _ = stabilizerProjector S χ * pauliWord p ω u.1 u.2 := h4

/-- Any Pauli operator outside `f(S)` has zero inner product with the stabilizer projector. -/
theorem trace_pauliWord_conjTranspose_mul_stabilizerProjector_eq_zero_of_not_mem
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) {u : (ι → ZMod p) × (ι → ZMod p)}
    (hu : u ∉ stabilizerCode hω S) :
    ((pauliWord p ω u.1 u.2)ᴴ * stabilizerProjector S χ).trace = 0 := by
  have hu' : u ∉ TauCeti.symplecticDual (TauCeti.symplecticDual (stabilizerCode hω S)) := by
    rwa [TauCeti.symplecticDual_symplecticDual]
  rw [TauCeti.mem_symplecticDual] at hu'
  push Not at hu'
  obtain ⟨v, hv, hform⟩ := hu'
  let V := pauliWord p ω v.1 v.2
  let W := pauliWord p ω u.1 u.2
  let P := stabilizerProjector S χ
  have hVP : V * P = P * V := pauliWord_comm_stabilizerProjector_of_mem_dual hS hχ hv
  have hVW : V * Wᴴ = ω ^ (TauCeti.symplecticForm v u).val • (Wᴴ * V) := by
    have hadj : Wᴴ = ω ^ (u.1 ⬝ᵥ u.2).val • pauliWord p ω (-u.1) (-u.2) :=
      pauliWord_conjTranspose hω.pow_eq_one u.1 u.2
    have hneg : -TauCeti.symplecticForm v (-u) = TauCeti.symplecticForm v u := by
      rw [TauCeti.symplecticForm_apply, TauCeti.symplecticForm_apply]
      simp
      ring
    rw [hadj, mul_smul_comm, smul_mul_assoc, pauliWord_mul_comm hω.pow_eq_one,
      show (-u.1, -u.2) = -u from rfl, hneg, smul_comm, ← smul_mul_assoc]
  have htr : (Wᴴ * P).trace = ω ^ (TauCeti.symplecticForm v u).val * (Wᴴ * P).trace := by
    calc (Wᴴ * P).trace
        = ((Vᴴ * V) * (Wᴴ * P)).trace := by
          rw [pauliWord_conjTranspose_mul_self hω.pow_eq_one, Matrix.one_mul]
      _ = (Vᴴ * (V * Wᴴ) * P).trace := by simp [Matrix.mul_assoc]
      _ = (Vᴴ * (ω ^ (TauCeti.symplecticForm v u).val • (Wᴴ * V)) * P).trace := by rw [hVW]
      _ = ω ^ (TauCeti.symplecticForm v u).val * (Vᴴ * Wᴴ * (V * P)).trace := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          simp [Matrix.mul_assoc]
      _ = ω ^ (TauCeti.symplecticForm v u).val * (Vᴴ * Wᴴ * (P * V)).trace := by rw [hVP]
      _ = ω ^ (TauCeti.symplecticForm v u).val * ((V * Vᴴ) * (Wᴴ * P)).trace := by
          congr 1
          rw [← Matrix.mul_assoc (Vᴴ * Wᴴ) P V, Matrix.trace_mul_comm (Vᴴ * Wᴴ * P) V]
          simp [Matrix.mul_assoc]
      _ = ω ^ (TauCeti.symplecticForm v u).val * (Wᴴ * P).trace := by
          rw [pauliWord_mul_conjTranspose_self hω.pow_eq_one, Matrix.one_mul]
  have hpos : (TauCeti.symplecticForm v u).val ≠ 0 := fun hz ↦
    hform ((ZMod.val_eq_zero _).mp hz)
  have hω_ne : ω ^ (TauCeti.symplecticForm v u).val ≠ 1 :=
    hω.pow_ne_one_of_pos_of_lt hpos (ZMod.val_lt _)
  have hsub : (1 - ω ^ (TauCeti.symplecticForm v u).val) * (Wᴴ * P).trace = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne.symm)

private lemma exists_isDensityMatrix_unitary_conj_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {L : Matrix κ κ ℂ} (hL : L ∈ Matrix.unitaryGroup κ ℂ) (hL_tr : L.trace = 0) :
    ∃ ρ : CStarMatrix κ κ ℂ, CStarMatrix.IsDensityMatrix ρ ∧
      CStarMatrix.ofMatrix (L * CStarMatrix.ofMatrix.symm ρ * Lᴴ) ≠ ρ := by
  have hL_unit : Lᴴ * L = 1 := (Matrix.mem_unitaryGroup_iff'.mp hL)
  by_cases hdiag : ∃ v₁ v₂ : κ, v₁ ≠ v₂ ∧ L v₁ v₂ ≠ 0
  · obtain ⟨v₁, v₂, hv_ne, hL_ne⟩ := hdiag
    refine ⟨CStarMatrix.stdBasis v₂ v₂, CStarMatrix.isDensityMatrix_pure_stdBasis v₂, ?_⟩
    intro heq
    have h11 := congrArg (fun M : CStarMatrix κ κ ℂ ↦ M v₁ v₁) heq
    have hnorm : (L * CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis v₂ v₂) * Lᴴ) v₁ v₁ =
        L v₁ v₂ * star (L v₁ v₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.stdBasis_apply]
      rw [Finset.sum_eq_single v₂]
      · rw [Finset.sum_eq_single v₂]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hx; exact absurd (Finset.mem_univ v₂) hx
      · intro x _ hx
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ ↦ ?_) _
        simp [hx.symm]
      · intro hx; exact absurd (Finset.mem_univ v₂) hx
    have h0 : (CStarMatrix.stdBasis v₂ v₂ : CStarMatrix κ κ ℂ) v₁ v₁ = 0 := by
      simp [CStarMatrix.stdBasis_apply, hv_ne.symm]
    rw [CStarMatrix.ofMatrix_apply, hnorm, h0] at h11
    have hsq : Complex.normSq (L v₁ v₂) = 0 := by
      have h := Complex.mul_conj (L v₁ v₂)
      rw [← Complex.star_def, h11] at h
      exact Complex.ofReal_eq_zero.mp h.symm
    exact hL_ne (Complex.normSq_eq_zero.mp hsq)
  · push Not at hdiag
    obtain ⟨v₀⟩ := ‹Nonempty κ›
    have hdiag_ne : ∃ v₁ : κ, L v₁ v₁ ≠ L v₀ v₀ := by
      by_contra h
      push Not at h
      have htr : L.trace = (Fintype.card κ : ℂ) * L v₀ v₀ := by
        simp [Matrix.trace, Matrix.diag_apply, h, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [htr] at hL_tr
      have hcard_ne : (Fintype.card κ : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hv0_zero : L v₀ v₀ = 0 := (mul_eq_zero.mp hL_tr).resolve_left hcard_ne
      have hcol : (Lᴴ * L) v₀ v₀ = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = v₀
        · subst hk; simp [hv0_zero]
        · simp [hdiag k v₀ hk]
      have h10 : (1 : ℂ) = 0 := by
        simpa [Matrix.one_apply] using (congr_fun₂ hL_unit v₀ v₀).symm.trans hcol
      exact one_ne_zero h10
    obtain ⟨v₁, hv1_ne⟩ := hdiag_ne
    have hv_ne : v₁ ≠ v₀ := fun he ↦ hv1_ne (he ▸ rfl)
    let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    let ψ : κ → ℂ := c • (Pi.single v₁ 1 + Pi.single v₀ 1)
    have hψ_norm : ∑ x : κ, ψ x * star (ψ x) = 1 := by
      have hc : c * star c = (1 / 2 : ℂ) := by
        have hstar : star c = c := by
          dsimp only [c]
          rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
        have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num)
        rw [hstar]
        dsimp only [c]
        rw [← mul_inv, hsq, one_div]
      rw [Fintype.sum_eq_add v₁ v₀ hv_ne (fun k hk ↦ by simp [ψ, hk.1, hk.2])]
      have h1 : ψ v₁ = c := by simp [ψ, hv_ne]
      have h0 : ψ v₀ = c := by simp [ψ, hv_ne.symm]
      rw [h1, h0, hc]
      norm_num
    refine ⟨CStarMatrix.pureState ψ, CStarMatrix.isDensityMatrix_pureState hψ_norm, ?_⟩
    intro heq
    have h10 := congrArg (fun M : CStarMatrix κ κ ℂ ↦ M v₁ v₀) heq
    have hLmul : (L * CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ) * Lᴴ) v₁ v₀ =
        L v₁ v₁ * (c * star c) * star (L v₀ v₀) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.pureState_apply]
      rw [Finset.sum_eq_single v₀]
      · rw [Finset.sum_eq_single v₁]
        · have h1 : ψ v₁ = c := by simp [ψ, hv_ne]
          have h0 : ψ v₀ = c := by simp [ψ, hv_ne.symm]
          rw [h1, h0]
        · intro x _ hx; simp [hdiag v₁ x (Ne.symm hx)]
        · intro hv1; exact absurd (Finset.mem_univ v₁) hv1
      · intro x _ hx; simp [hdiag v₀ x (Ne.symm hx)]
      · intro hv0; exact absurd (Finset.mem_univ v₀) hv0
    have hR : (CStarMatrix.pureState ψ : CStarMatrix κ κ ℂ) v₁ v₀ = c * star c := by
      have h1 : ψ v₁ = c := by simp [ψ, hv_ne]
      have h0 : ψ v₀ = c := by simp [ψ, hv_ne.symm]
      simp [CStarMatrix.pureState_apply, h1, h0]
    rw [CStarMatrix.ofMatrix_apply, hLmul, hR] at h10
    have hc_ne : c * star c ≠ 0 := by
      have hstar : star c = c := by
        dsimp only [c]
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      rw [hstar]
      dsimp only [c]
      rw [← mul_inv, hsq]
      norm_num
    have hunit0 : star (L v₀ v₀) * L v₀ v₀ = 1 := by
      have h00 := congr_fun₂ hL_unit v₀ v₀
      rw [Matrix.mul_apply, Finset.sum_eq_single v₀] at h00
      · simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using h00
      · intro x _ hx; simp [hdiag x v₀ hx]
      · intro hv0; exact absurd (Finset.mem_univ v₀) hv0
    have hL10 : L v₁ v₁ * star (L v₀ v₀) = 1 := by
      have hmul : L v₁ v₁ * star (L v₀ v₀) * (c * star c) = 1 * (c * star c) := by
        calc L v₁ v₁ * star (L v₀ v₀) * (c * star c)
            = L v₁ v₁ * (c * star c) * star (L v₀ v₀) := by ring
          _ = c * star c := h10
          _ = 1 * (c * star c) := (one_mul _).symm
      exact mul_right_cancel₀ hc_ne hmul
    have hsame : L v₁ v₁ = L v₀ v₀ := by
      calc L v₁ v₁ = L v₁ v₁ * (star (L v₀ v₀) * L v₀ v₀) := by rw [hunit0, mul_one]
        _ = (L v₁ v₁ * star (L v₀ v₀)) * L v₀ v₀ := (mul_assoc _ _ _).symm
        _ = L v₀ v₀ := by rw [hL10, one_mul]
    exact hv1_ne hsame

private lemma marginalJChannel_stabilizerEncoder_stdBasis_of_isQualifiedSymplectic
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) {J : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) J)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)))
    (v₁ v₂ : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    marginalJChannel J (stabilizerEncoderChannel E hE (CStarMatrix.stdBasis v₁ v₂)) =
      CStarMatrix.ofMatrix
        (((p ^ (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) :
            ℕ) : ℂ)⁻¹ •
          ∑ u :
            Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
              ZMod p,
            ketBra
              (orthonormalBasis_qualified hS hχ hE hqual φ (u, v₁) : EuclideanSpace ℂ _)
              (orthonormalBasis_qualified hS hχ hE hqual φ (u, v₂) : EuclideanSpace ℂ _)) := by
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  let r : ℂ := (Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)
  have hr_star : star r = r := by rw [Complex.star_def, Complex.conj_ofReal]
  have hr_sq : (r⁻¹) * star (r⁻¹) = ((p ^ ℓ : ℕ) : ℂ)⁻¹ := by
    have hpow : 0 ≤ (p : ℝ) ^ ℓ := pow_nonneg (Nat.cast_nonneg _) _
    have hsq : r * r = ((p ^ ℓ : ℕ) : ℂ) := by
      dsimp only [r]
      exact_mod_cast Real.mul_self_sqrt hpow
    rw [star_inv₀, hr_star, ← mul_inv, hsq]
  let ϕ := orthonormalBasis_qualified hS hχ hE hqual φ
  have h1 := hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE hqual φ v₁
  have h2 := hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE hqual φ v₂
  have hsplit :
      (ketBra (codeword E v₁) (codeword E v₂)).submatrix
          (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm =
        ((p ^ ℓ : ℕ) : ℂ)⁻¹ •
          ∑ u₁ : Fin ℓ → ZMod p, ∑ u₂ : Fin ℓ → ZMod p,
            ketBra
              (ketTensor (φ u₁ : EuclideanSpace ℂ _) (ϕ (u₁, v₁) : EuclideanSpace ℂ _))
              (ketTensor (φ u₂ : EuclideanSpace ℂ _) (ϕ (u₂, v₂) : EuclideanSpace ℂ _)) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hc1 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (x₁, y₁)) h1
    have hc2 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (x₂, y₂)) h2
    simp only [hilbertSplit_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ketTensor_apply] at hc1 hc2
    have hr1 :
        ((Real.sqrt ((p : ℝ) ^
          (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J))) :
          ℂ)⁻¹) = r⁻¹ := rfl
    rw [hr1] at hc1 hc2
    rw [Matrix.submatrix_apply, ketBra_apply, hc1, hc2, star_mul]
    rw [sum_mul_star_sum_eq r⁻¹
      (fun u₁ ↦ (φ u₁ : EuclideanSpace ℂ _).ofLp x₁ * (ϕ (u₁, v₁) : EuclideanSpace ℂ _).ofLp y₁)
      (fun u₂ ↦ (φ u₂ : EuclideanSpace ℂ _).ofLp x₂ * (ϕ (u₂, v₂) : EuclideanSpace ℂ _).ofLp y₂),
      hr_sq]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ketBra_apply, ketTensor_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by simp [star_mul]
  rw [stabilizerEncoderChannel_stdBasis, marginalJChannel_apply]
  apply congrArg CStarMatrix.ofMatrix
  change Matrix.partialTraceLeft
      ((ketBra (codeword E v₁) (codeword E v₂)).submatrix
        (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) = _
  rw [hsplit, Matrix.partialTraceLeft_smul]
  congr 1
  have hsum_pt : ∀ (s : Finset (Fin ℓ → ZMod p))
      (g : (Fin ℓ → ZMod p) → Matrix ((↥Jᶜ → ZMod p) × (↥J → ZMod p)) _ ℂ),
      Matrix.partialTraceLeft (∑ u ∈ s, g u) = ∑ u ∈ s, Matrix.partialTraceLeft (g u) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [Matrix.partialTraceLeft_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Matrix.partialTraceLeft_add, ih]
  rw [hsum_pt]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [hsum_pt]
  simp_rw [partialTraceLeft_ketBra_ketTensor]
  have horth : ∀ u₂ : Fin ℓ → ZMod p,
      @inner ℂ (EuclideanSpace ℂ (↥Jᶜ → ZMod p)) _
          (φ u₂ : EuclideanSpace ℂ _) (φ u₁ : EuclideanSpace ℂ _) =
        if u₂ = u₁ then 1 else 0 := fun u₂ ↦
    (orthonormal_iff_ite.mp φ.orthonormal) u₂ u₁
  simp_rw [horth]
  rw [Finset.sum_eq_single u₁]
  · simp [ϕ]
  · intro u₂ _ hu2; simp [hu2]
  · intro hu1; exact absurd (Finset.mem_univ u₁) hu1

end Helpers

section MainAccessStructure

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- Eq. (2) (`arXiv.tex:149-153`): `J` is a qualified set for stabilizer `(S, χ)` if and only if
`f(S)_{(s)}^{(J)} = (f(S)^⊥)_{(s)}^{(J)}`. -/
theorem isQualifiedSet_iff_isQualifiedSymplectic
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (J : Finset ι) :
    IsQualifiedSet S χ J ↔
      IsStabilizer S ∧ IsCompatibleChar S χ ∧ IsQualifiedSymplectic (stabilizerCode hω S) J := by
  constructor
  · rintro ⟨hS, hχ, hdec_all⟩
    refine ⟨hS, hχ, ?_⟩
    rw [isQualifiedSymplectic_def]
    apply le_antisymm (symplecticShorten_mono (stabilizerCode_le_symplecticDual hS) J)
    by_contra hnot_le
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    obtain ⟨w, hw_dual, hw_not⟩ := hnot_le
    let u := symplecticExtend J w
    have hu_dual : u ∈ TauCeti.symplecticDual (stabilizerCode hω S) :=
      mem_symplecticShorten_iff_extend.mp hw_dual
    have hu_not : u ∉ stabilizerCode hω S :=
      fun h ↦ hw_not (mem_symplecticShorten_iff_extend.mpr h)
    obtain ⟨E, hE⟩ := exists_stabilizerEncoder hS hχ
    obtain ⟨hE1, hE2⟩ := (isStabilizerEncoder_def S χ E).mp hE
    obtain ⟨Dec, hDec_all⟩ := hdec_all E hE
    have hDec := hDec_all hE
    let W : Matrix (ι → ZMod p) (ι → ZMod p) ℂ := pauliWord p ω u.1 u.2
    have hW_lift : W = liftBipartiteMatrix J
        (pauliWord p ω w.1 w.2 ⊗ₖ (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) :=
      (liftBipartiteMatrix_pauliWord_kronecker_one' (ω := ω) J w.1 w.2).symm
    have hW_comm : W * stabilizerProjector S χ = stabilizerProjector S χ * W :=
      pauliWord_comm_stabilizerProjector_of_mem_dual hS hχ hu_dual
    let L := Eᴴ * W * E
    have hL_unit : L ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      calc (Eᴴ * W * E)ᴴ * (Eᴴ * W * E)
          = Eᴴ * Wᴴ * (E * Eᴴ) * W * E := by simp [Matrix.mul_assoc]
        _ = Eᴴ * Wᴴ * stabilizerProjector S χ * W * E := by rw [hE2]
        _ = Eᴴ * (Wᴴ * (W * stabilizerProjector S χ)) * E := by
            rw [Matrix.mul_assoc (Eᴴ * Wᴴ) _ W, ← hW_comm]
            simp only [Matrix.mul_assoc]
        _ = Eᴴ * ((Wᴴ * W) * stabilizerProjector S χ) * E := by rw [Matrix.mul_assoc Wᴴ W]
        _ = Eᴴ * stabilizerProjector S χ * E := by
            rw [pauliWord_conjTranspose_mul_self hω.pow_eq_one, Matrix.one_mul]
        _ = (Eᴴ * E) * (Eᴴ * E) := by rw [← hE2]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hE1, Matrix.mul_one]
    have hEL : E * L = W * E := by
      calc E * (Eᴴ * W * E) = (E * Eᴴ) * W * E := by simp [Matrix.mul_assoc]
        _ = stabilizerProjector S χ * W * E := by rw [hE2]
        _ = W * stabilizerProjector S χ * E := by rw [hW_comm]
        _ = W * (stabilizerProjector S χ * E) := Matrix.mul_assoc _ _ _
        _ = W * E := by rw [stabilizerProjector_mul_encoder hE]
    have hL_tr : L.trace = 0 := by
      have htr_conj : star L.trace = 0 := by
        rw [← Matrix.trace_conjTranspose]
        have hL_conj : Lᴴ = Eᴴ * Wᴴ * E := by simp [L, Matrix.mul_assoc]
        rw [hL_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE2, Matrix.trace_mul_comm]
        exact trace_pauliWord_conjTranspose_mul_stabilizerProjector_eq_zero_of_not_mem hS hχ hu_not
      simpa using congrArg star htr_conj
    obtain ⟨ρ₀, hρ₀, hLρ_ne⟩ := exists_isDensityMatrix_unitary_conj_ne hL_unit hL_tr
    let ρ₁ : CStarMatrix
        (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) _ ℂ :=
      CStarMatrix.ofMatrix (L * CStarMatrix.ofMatrix.symm ρ₀ * Lᴴ)
    have hmarg_eq : marginalJChannel J (stabilizerEncoderChannel E hE ρ₁) =
        marginalJChannel J (stabilizerEncoderChannel E hE ρ₀) := by
      rw [stabilizerEncoderChannel_apply, stabilizerEncoderChannel_apply]
      have hconj : E * CStarMatrix.ofMatrix.symm ρ₁ * Eᴴ =
          W * (E * CStarMatrix.ofMatrix.symm ρ₀ * Eᴴ) * Wᴴ := by
        have hsymm : CStarMatrix.ofMatrix.symm ρ₁ = L * CStarMatrix.ofMatrix.symm ρ₀ * Lᴴ := rfl
        rw [hsymm]
        calc E * (L * CStarMatrix.ofMatrix.symm ρ₀ * Lᴴ) * Eᴴ
            = (E * L) * CStarMatrix.ofMatrix.symm ρ₀ * (E * L)ᴴ := by
              simp [Matrix.mul_assoc]
          _ = (W * E) * CStarMatrix.ofMatrix.symm ρ₀ * (W * E)ᴴ := by rw [hEL]
          _ = W * (E * CStarMatrix.ofMatrix.symm ρ₀ * Eᴴ) * Wᴴ := by
              simp [Matrix.mul_assoc]
      rw [hconj, marginalJChannel_apply, marginalJChannel_apply]
      apply congrArg CStarMatrix.ofMatrix
      have hsub : (W * (E * CStarMatrix.ofMatrix.symm ρ₀ * Eᴴ) * Wᴴ).submatrix
            (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm =
          (pauliWord p ω w.1 w.2 ⊗ₖ (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) *
            ((E * CStarMatrix.ofMatrix.symm ρ₀ * Eᴴ).submatrix
              (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) *
            (pauliWord p ω w.1 w.2 ⊗ₖ (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ))ᴴ := by
        nth_rw 1 [← submatrix_symm_liftBipartiteMatrix J (E * CStarMatrix.ofMatrix.symm ρ₀ * Eᴴ)]
        rw [hW_lift, liftBipartiteMatrix_conjTranspose, liftBipartiteMatrix_mul,
          liftBipartiteMatrix_mul, liftBipartiteMatrix_submatrix_symm]
      rw [CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.ofMatrix.symm_apply_apply, hsub]
      exact partialTraceLeft_kronecker_unitary_conj
        (pauliWord_conjTranspose_mul_self hω.pow_eq_one w.1 w.2) _
    have hdec_eq : Dec (marginalJChannel J (stabilizerEncoderChannel E hE ρ₁)) =
        Dec (marginalJChannel J (stabilizerEncoderChannel E hE ρ₀)) := congrArg Dec hmarg_eq
    have hid1 := congrArg (fun Γ : QuantumChannel _ _ ↦ Γ ρ₁) hDec
    have hid0 := congrArg (fun Γ : QuantumChannel _ _ ↦ Γ ρ₀) hDec
    simp only [QuantumChannel.comp_apply, QuantumChannel.id_apply] at hid1 hid0
    exact hLρ_ne (hid1.symm.trans (hdec_eq.trans hid0))
  · rintro ⟨hS, hχ, hqual⟩
    refine ⟨hS, hχ, fun E hE ↦ ?_⟩
    classical
    obtain ⟨φ⟩ := exists_orthonormalBasis_shortened hS hχ J
    let ϕ := orthonormalBasis_qualified hS hχ hE hqual φ
    let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
    let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
    let P_QJ : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ :=
      ∑ u : Fin ℓ → ZMod p, ∑ v : Fin k → ZMod p,
        ketBra (ϕ (u, v) : EuclideanSpace ℂ (↥J → ZMod p))
          (ϕ (u, v) : EuclideanSpace ℂ (↥J → ZMod p))
    have hPQJ_herm : P_QJᴴ = P_QJ := by
      simp only [P_QJ, Matrix.conjTranspose_sum, ketBra_conjTranspose]
    have hPQJ_mul_self : P_QJ * P_QJ = P_QJ := by
      have hterm : ∀ u₁ v₁ u₂ v₂,
          ketBra (ϕ (u₁, v₁) : EuclideanSpace ℂ (↥J → ZMod p))
              (ϕ (u₁, v₁) : EuclideanSpace ℂ (↥J → ZMod p)) *
            ketBra (ϕ (u₂, v₂) : EuclideanSpace ℂ (↥J → ZMod p))
              (ϕ (u₂, v₂) : EuclideanSpace ℂ (↥J → ZMod p)) =
            if u₁ = u₂ ∧ v₁ = v₂ then
              ketBra (ϕ (u₁, v₁) : EuclideanSpace ℂ (↥J → ZMod p))
                (ϕ (u₁, v₁) : EuclideanSpace ℂ (↥J → ZMod p))
            else 0 := fun u₁ v₁ u₂ v₂ ↦ by
        rw [ketBra_mul_ketBra]
        have horth : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
            (ϕ (u₁, v₁) : EuclideanSpace ℂ (↥J → ZMod p))
            (ϕ (u₂, v₂) : EuclideanSpace ℂ (↥J → ZMod p)) =
            if (u₁, v₁) = (u₂, v₂) then 1 else 0 :=
          (orthonormal_iff_ite.mp ϕ.orthonormal) (u₁, v₁) (u₂, v₂)
        rw [horth]
        by_cases h : u₁ = u₂ ∧ v₁ = v₂
        · simp [h]
        · have hp : (u₁, v₁) ≠ (u₂, v₂) := fun he ↦
            h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
          simp [h, hp]
      dsimp only [P_QJ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, hterm]
      rw [Finset.sum_eq_single u₁]
      · rw [Finset.sum_eq_single v₁]
        · simp
        · intro v₂ _ hv2; simp [hv2.symm]
        · intro hv1; exact absurd (Finset.mem_univ v₁) hv1
      · intro u₂ _ hu2
        refine Finset.sum_eq_zero fun v₂ _ ↦ ?_
        simp [hu2.symm]
      · intro hu1; exact absurd (Finset.mem_univ u₁) hu1
    let P_perp : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ := 1 - P_QJ
    have hPperp_herm : P_perpᴴ = P_perp := by
      simp [P_perp, hPQJ_herm]
    have hPperp_mul : P_perpᴴ * P_perp = P_perp := by
      rw [hPperp_herm]
      dsimp only [P_perp]
      calc (1 - P_QJ) * (1 - P_QJ)
          = 1 - P_QJ - P_QJ + P_QJ * P_QJ := by noncomm_ring
        _ = 1 - P_QJ := by rw [hPQJ_mul_self]; abel
    let K : (Fin ℓ → ZMod p) ⊕ (↥J → ZMod p) → CStarMatrix (Fin k → ZMod p) (↥J → ZMod p) ℂ
      | .inl u => CStarMatrix.ofMatrix (Matrix.of fun v y ↦
          star ((ϕ (u, v) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp y))
      | .inr y => CStarMatrix.ofMatrix (Matrix.of fun v z ↦
          if v = 0 then P_perp y z else 0)
    have hK_tp : ∑ s, (K s).conjTranspose * K s = 1 := by
      rw [Fintype.sum_sum_type]
      have hleft : ∑ u : Fin ℓ → ZMod p, (K (.inl u)).conjTranspose * K (.inl u) =
          CStarMatrix.ofMatrix P_QJ := by
        ext y₁ y₂
        simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
          CStarMatrix.ofMatrix_apply, K, Matrix.of_apply, P_QJ, Matrix.sum_apply, ketBra_apply,
          star_star]
      have hright : ∑ y : ↥J → ZMod p, (K (.inr y)).conjTranspose * K (.inr y) =
          CStarMatrix.ofMatrix P_perp := by
        ext z₁ z₂
        simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
          CStarMatrix.ofMatrix_apply, K, Matrix.of_apply]
        have hsum : (∑ y : ↥J → ZMod p,
            ∑ v : Fin k → ZMod p,
              star (if v = 0 then P_perp y z₁ else 0) * if v = 0 then P_perp y z₂ else 0) =
            (P_perpᴴ * P_perp) z₁ z₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single (0 : Fin k → ZMod p)]
          · simp [Matrix.conjTranspose_apply]
          · intro v _ hv; simp [hv]
          · intro h0; exact absurd (Finset.mem_univ (0 : Fin k → ZMod p)) h0
        rw [hsum, hPperp_mul]
      rw [hleft, hright]
      ext y₁ y₂
      simp [P_perp, CStarMatrix.one_apply, Matrix.one_apply]
    let Dec := QuantumChannel.ofSchrodingerKraus K hK_tp
    refine ⟨Dec, fun hE' ↦ ?_⟩
    refine QuantumChannel.ext fun X ↦ ?_
    rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ congrArg₂ (· • ·) rfl ?_
    rw [QuantumChannel.id_apply, QuantumChannel.comp_apply, QuantumChannel.comp_apply]
    rw [marginalJChannel_stabilizerEncoder_stdBasis_of_isQualifiedSymplectic
      hS hχ hE' hqual φ v₁ v₂]
    dsimp only [Dec]
    rw [QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_sum_type]
    have hPQJ_ket : ∀ u' v, P_QJ * ketBra (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p))
        (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)) =
        ketBra (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p))
          (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)) := fun u' v ↦ by
      dsimp only [P_QJ]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, ketBra_mul_ketBra]
      rw [Finset.sum_eq_single u']
      · rw [Finset.sum_eq_single v]
        · have h1 : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
              (ϕ (u', v) : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) = 1 := by
            have hh := (orthonormal_iff_ite.mp ϕ.orthonormal) (u', v) (u', v)
            change @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
                (ϕ (u', v) : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) =
                if (u', v) = (u', v) then 1 else 0 at hh
            rw [hh]; simp only [↓reduceIte]
          rw [h1, one_smul]
        · intro v' _ hv'
          have h0 : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
              (ϕ (u', v') : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) = 0 := by
            have hh := (orthonormal_iff_ite.mp ϕ.orthonormal) (u', v') (u', v)
            change @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
                (ϕ (u', v') : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) =
                if (u', v') = (u', v) then 1 else 0 at hh
            have hne : (u', v') ≠ (u', v) := fun he ↦ hv' (congrArg Prod.snd he)
            rw [hh]; simp only [hne, ↓reduceIte]
          rw [h0, zero_smul]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro u'' _ hu''
        refine Finset.sum_eq_zero fun v' _ ↦ ?_
        have h0 : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
            (ϕ (u'', v') : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) = 0 := by
          have hh := (orthonormal_iff_ite.mp ϕ.orthonormal) (u'', v') (u', v)
          change @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
              (ϕ (u'', v') : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) =
              if (u'', v') = (u', v) then 1 else 0 at hh
          have hne : (u'', v') ≠ (u', v) := fun he ↦ hu'' (congrArg Prod.fst he)
          rw [hh]; simp only [hne, ↓reduceIte]
        rw [h0, zero_smul]
      · intro hu'; exact absurd (Finset.mem_univ u') hu'
    have hPperp_vec : ∀ u' v y,
        (∑ z : ↥J → ZMod p, P_perp y z * (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z) = 0 :=
      fun u' v y ↦ by
      have hmul : P_perp * ketBra (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p))
          (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)) = 0 := by
        dsimp only [P_perp]
        rw [sub_mul, one_mul, hPQJ_ket, sub_self]
      have hnorm : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
          (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p))
          (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)) = 1 := by
        have hh := (orthonormal_iff_ite.mp ϕ.orthonormal) (u', v) (u', v)
        change @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
            (ϕ (u', v) : EuclideanSpace ℂ _) (ϕ (u', v) : EuclideanSpace ℂ _) =
            if (u', v) = (u', v) then 1 else 0 at hh
        rw [hh]; simp only [↓reduceIte]
      have hne0 : (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)) ≠ 0 := fun hz ↦ by
        rw [hz, inner_zero_left] at hnorm
        exact zero_ne_one hnorm
      obtain ⟨z₀, hz₀⟩ : ∃ z₀, (ϕ (u', v) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hne0 (PiLp.ext h)
      have h00 := congr_fun₂ hmul y z₀
      simp only [Matrix.mul_apply, ketBra_apply, Matrix.zero_apply, ← mul_assoc,
        ← Finset.sum_mul] at h00
      exact (mul_eq_zero.mp h00).resolve_right (star_ne_zero.mpr hz₀)
    have hR_zero : ∑ y : ↥J → ZMod p,
        K (.inr y) * CStarMatrix.ofMatrix (((p ^ ℓ : ℕ) : ℂ)⁻¹ •
          ∑ u', ketBra (ϕ (u', v₁) : EuclideanSpace ℂ _) (ϕ (u', v₂) : EuclideanSpace ℂ _)) *
          (K (.inr y)).conjTranspose = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      ext w₁ w₂
      simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
        CStarMatrix.zero_apply, K, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
        ketBra_apply, smul_eq_mul]
      by_cases hw1 : w₁ = 0
      · subst hw1
        simp only [↓reduceIte]
        by_cases hw2 : w₂ = 0
        · subst hw2
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun z₂ _ ↦ mul_eq_zero_of_left ?_ _
          have hswap :
              (∑ x : ↥J → ZMod p, P_perp y x * (((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                ∑ u', (ϕ (u', v₁) : EuclideanSpace ℂ _).ofLp x *
                  star ((ϕ (u', v₂) : EuclideanSpace ℂ _).ofLp z₂))) =
              ((p ^ ℓ : ℕ) : ℂ)⁻¹ * ∑ u',
                (∑ x : ↥J → ZMod p, P_perp y x * (ϕ (u', v₁) : EuclideanSpace ℂ _).ofLp x) *
                  star ((ϕ (u', v₂) : EuclideanSpace ℂ _).ofLp z₂) := by
            calc ∑ x, P_perp y x * (((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                  ∑ u', (ϕ (u', v₁) : EuclideanSpace ℂ _).ofLp x *
                    star ((ϕ (u', v₂) : EuclideanSpace ℂ _).ofLp z₂))
                = ∑ x, ∑ u', ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                    ((P_perp y x * (ϕ (u', v₁) : EuclideanSpace ℂ _).ofLp x) *
                      star ((ϕ (u', v₂) : EuclideanSpace ℂ _).ofLp z₂)) := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u' _ ↦ by ring
              _ = ((p ^ ℓ : ℕ) : ℂ)⁻¹ * ∑ u',
                    (∑ x, P_perp y x * (ϕ (u', v₁) : EuclideanSpace ℂ _).ofLp x) *
                      star ((ϕ (u', v₂) : EuclideanSpace ℂ _).ofLp z₂) := by
                  rw [Finset.sum_comm, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u' _ ↦ ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
          rw [hswap]
          simp_rw [hPperp_vec]
          simp
        · simp [hw2]
      · simp [hw1]
    have hL_term : ∀ u : Fin ℓ → ZMod p,
        K (.inl u) * CStarMatrix.ofMatrix (((p ^ ℓ : ℕ) : ℂ)⁻¹ •
          ∑ u', ketBra (ϕ (u', v₁) : EuclideanSpace ℂ _) (ϕ (u', v₂) : EuclideanSpace ℂ _)) *
          (K (.inl u)).conjTranspose =
          ((p ^ ℓ : ℕ) : ℂ)⁻¹ • CStarMatrix.stdBasis v₁ v₂ := fun u ↦ by
      ext w₁ w₂
      simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
        CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, K, Matrix.of_apply, Matrix.smul_apply,
        Matrix.sum_apply, ketBra_apply, smul_eq_mul]
      have hinner1 : ∀ u' : Fin ℓ → ZMod p,
          (∑ z₁ : ↥J → ZMod p,
            star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
              (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) =
            if u = u' ∧ w₁ = v₁ then 1 else 0 := fun u' ↦ by
        have horth : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
            (ϕ (u, w₁) : EuclideanSpace ℂ _) (ϕ (u', v₁) : EuclideanSpace ℂ _) =
            if (u, w₁) = (u', v₁) then 1 else 0 :=
          (orthonormal_iff_ite.mp ϕ.orthonormal) (u, w₁) (u', v₁)
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply] at horth
        have hcomm :
            (∑ z₁ : ↥J → ZMod p,
              star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) =
              if (u, w₁) = (u', v₁) then 1 else 0 :=
          (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans horth
        rw [hcomm]
        by_cases h : u = u' ∧ w₁ = v₁
        · simp [h]
        · have hp : (u, w₁) ≠ (u', v₁) := fun he ↦ h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
          simp [h, hp]
      have hinner2 : ∀ u' : Fin ℓ → ZMod p,
          (∑ z₂ : ↥J → ZMod p,
            star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
              (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) =
            if u = u' ∧ w₂ = v₂ then 1 else 0 := fun u' ↦ by
        have horth : @inner ℂ (EuclideanSpace ℂ (↥J → ZMod p)) _
            (ϕ (u', v₂) : EuclideanSpace ℂ _) (ϕ (u, w₂) : EuclideanSpace ℂ _) =
            if (u', v₂) = (u, w₂) then 1 else 0 :=
          (orthonormal_iff_ite.mp ϕ.orthonormal) (u', v₂) (u, w₂)
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply] at horth
        have hcomm :
            (∑ z₂ : ↥J → ZMod p,
              star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) =
              if (u', v₂) = (u, w₂) then 1 else 0 :=
          (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans horth
        rw [hcomm]
        by_cases h : u = u' ∧ w₂ = v₂
        · simp [h]
        · have hp : (u', v₂) ≠ (u, w₂) := fun he ↦
            h ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
          simp [h, hp]
      have hsum_u' :
          (∑ z₂ : ↥J → ZMod p,
            (∑ z₁ : ↥J → ZMod p,
              star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                (((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                  ∑ u', (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁ *
                    star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂))) *
              star (star ((ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂))) =
            ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
              ∑ u',
                (∑ z₁, star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                  (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                (∑ z₂, star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                  (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) := by
        simp_rw [star_star]
        calc ∑ z₂, (∑ z₁, star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                (((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                  ∑ u', (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁ *
                    star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂))) *
                (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂
            = ∑ z₂, ∑ z₁, ∑ u', ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                ((star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                  (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                  (star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                    (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂)) := by
              refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u' _ ↦ by ring
          _ = ((p ^ ℓ : ℕ) : ℂ)⁻¹ * ∑ u',
                (∑ z₁, star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                  (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                (∑ z₂, star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                  (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) := by
              symm
              rw [Finset.mul_sum]
              calc ∑ u', ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                    ((∑ z₁, star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                      (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                    (∑ z₂, star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                      (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂))
                  = ∑ u', ∑ z₂, ∑ z₁, ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                      ((star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                        (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                        (star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                          (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂)) := by
                    refine Finset.sum_congr rfl fun u' _ ↦ ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
                    rw [Finset.sum_mul, Finset.mul_sum]
                _ = ∑ z₂, ∑ u', ∑ z₁, ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                      ((star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                        (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                        (star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                          (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂)) :=
                    Finset.sum_comm
                _ = ∑ z₂, ∑ z₁, ∑ u', ((p ^ ℓ : ℕ) : ℂ)⁻¹ *
                      ((star ((ϕ (u, w₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                        (ϕ (u', v₁) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₁) *
                        (star ((ϕ (u', v₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂) *
                          (ϕ (u, w₂) : EuclideanSpace ℂ (↥J → ZMod p)).ofLp z₂)) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hsum_u']
      simp_rw [hinner1, hinner2]
      rw [Finset.sum_eq_single u]
      · by_cases hw : w₁ = v₁ ∧ w₂ = v₂
        · rcases hw with ⟨rfl, rfl⟩
          simp
        · have hw' : ¬(v₁ = w₁ ∧ v₂ = w₂) := fun ⟨h1, h2⟩ ↦ hw ⟨h1.symm, h2.symm⟩
          have hzero : (if u = u ∧ w₁ = v₁ then (1 : ℂ) else 0) *
              (if u = u ∧ w₂ = v₂ then (1 : ℂ) else 0) = 0 := by
            by_cases h1 : w₁ = v₁
            · have h2 : w₂ ≠ v₂ := fun hh ↦ hw ⟨h1, hh⟩
              simp [h2]
            · simp [h1]
          rw [hzero, mul_zero]
          simp only [hw', ↓reduceIte, mul_zero]
      · intro u' _ hu'; simp [hu'.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hR_zero, add_zero]
    rw [Finset.sum_congr rfl fun u _ ↦ hL_term u]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card p, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hp_ne : ((p ^ ℓ : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [mul_inv_cancel₀ hp_ne, one_smul]

/-- Ogawa complement duality (`arXiv.tex:154`): `J` is a forbidden set for `(S, χ)` if and only if
`Jᶜ` is a qualified set for `(S, χ)`. -/
theorem isForbiddenSet_iff_isQualifiedSet_compl
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (J : Finset ι) :
    IsForbiddenSet S χ J ↔ IsQualifiedSet S χ Jᶜ := by
  rw [isQualifiedSet_iff_isQualifiedSymplectic]
  constructor
  · rintro ⟨hS, hχ, hforb_all⟩
    refine ⟨hS, hχ, ?_⟩
    rw [isQualifiedSymplectic_def]
    apply le_antisymm (symplecticShorten_mono (stabilizerCode_le_symplecticDual hS) Jᶜ)
    intro w hw_dual
    obtain ⟨E, hE⟩ := exists_stabilizerEncoder hS hχ
    obtain ⟨hE1, hE2⟩ := (isStabilizerEncoder_def S χ E).mp hE
    obtain ⟨σ, hσ, hforb⟩ := hforb_all E hE
    have hforbE := hforb hE
    let eJ : ↥J ≃ ↥Jᶜᶜ :=
      { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
        invFun := fun j ↦ ⟨j.1, by simpa using j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let wJ : (↥J → ZMod p) × (↥J → ZMod p) :=
      (fun j ↦ w.1 (eJ j), fun j ↦ w.2 (eJ j))
    let W_J : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ := pauliWord p ω wJ.1 wJ.2
    let u := symplecticExtend Jᶜ w
    have hu_dual : u ∈ TauCeti.symplecticDual (stabilizerCode hω S) :=
      mem_symplecticShorten_iff_extend.mp hw_dual
    let W : Matrix (ι → ZMod p) (ι → ZMod p) ℂ := pauliWord p ω u.1 u.2
    have hW_lift : W =
        liftBipartiteMatrix J ((1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ W_J) := by
      rw [liftBipartiteMatrix_pauliWord_one_kronecker]
      refine congrArg₂ (pauliWord p ω) ?_ ?_
      · ext x
        by_cases hx : x ∈ J
        · have hxcc : x ∈ Jᶜᶜ := by simp [hx]
          dsimp only [u, wJ, eJ]
          simp [hx, symplecticExtend_fst_coe Jᶜ w ⟨x, hxcc⟩]
        · have hxc : x ∈ Jᶜ := Finset.mem_compl.mpr hx
          dsimp only [u]
          simp [hx]
      · ext x
        by_cases hx : x ∈ J
        · have hxcc : x ∈ Jᶜᶜ := by simp [hx]
          dsimp only [u, wJ, eJ]
          simp [hx, symplecticExtend_snd_coe Jᶜ w ⟨x, hxcc⟩]
        · have hxc : x ∈ Jᶜ := Finset.mem_compl.mpr hx
          dsimp only [u]
          simp [hx]
    let c : ℂ := CStarMatrix.trace (CStarMatrix.ofMatrix W_J * σ)
    have hEWE : Eᴴ * W * E = c • 1 := by
      apply CStarMatrix.ofMatrix.injective
      refine CStarMatrix.eq_of_forall_isDensityMatrix_trace_mul_eq fun ρ hρ ↦ ?_
      have hLHS : CStarMatrix.trace (ρ * CStarMatrix.ofMatrix (Eᴴ * W * E)) =
          CStarMatrix.trace (CStarMatrix.ofMatrix W_J *
            marginalJChannel J (stabilizerEncoderChannel E hE ρ)) := by
        rw [CStarMatrix.trace_def]
        have hmul_symm : CStarMatrix.ofMatrix.symm (ρ * CStarMatrix.ofMatrix (Eᴴ * W * E)) =
            CStarMatrix.ofMatrix.symm ρ * (Eᴴ * W * E) := rfl
        rw [hmul_symm]
        have hc1 : (CStarMatrix.ofMatrix.symm ρ * (Eᴴ * W * E)).trace =
            (W * (E * CStarMatrix.ofMatrix.symm ρ * Eᴴ)).trace := by
          rw [← Matrix.mul_assoc (CStarMatrix.ofMatrix.symm ρ) (Eᴴ * W) E,
            Matrix.trace_mul_comm (CStarMatrix.ofMatrix.symm ρ * (Eᴴ * W)) E,
            ← Matrix.mul_assoc E (CStarMatrix.ofMatrix.symm ρ) (Eᴴ * W),
            ← Matrix.mul_assoc (E * CStarMatrix.ofMatrix.symm ρ) Eᴴ W,
            Matrix.trace_mul_comm]
        have hlift_sub : W * (E * CStarMatrix.ofMatrix.symm ρ * Eᴴ) =
            liftBipartiteMatrix J
              (((1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ W_J) *
                ((E * CStarMatrix.ofMatrix.symm ρ * Eᴴ).submatrix
                  (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm)) := by
          nth_rw 1 [hW_lift, ← submatrix_symm_liftBipartiteMatrix J
            (E * CStarMatrix.ofMatrix.symm ρ * Eᴴ)]
          rw [liftBipartiteMatrix_mul]
        rw [hc1, hlift_sub, trace_liftBipartiteMatrix, ← Matrix.trace_partialTraceLeft,
          Matrix.partialTraceLeft_one_kronecker_mul, marginalJChannel_apply,
          stabilizerEncoderChannel_apply, CStarMatrix.trace_def]
        rfl
      have hRHS : CStarMatrix.trace (ρ * CStarMatrix.ofMatrix (c • 1)) =
          c * CStarMatrix.trace ρ := by
        rw [CStarMatrix.trace_def]
        change (CStarMatrix.ofMatrix.symm ρ * (c • 1)).trace =
          c * (CStarMatrix.ofMatrix.symm ρ).trace
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      rw [hLHS, ← QuantumChannel.comp_apply, hforbE, QuantumChannel.replace_apply,
        mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul, hRHS]
      change CStarMatrix.trace ρ * c = c * CStarMatrix.trace ρ
      rw [mul_comm]
    have hPWP : W * stabilizerProjector S χ = c • stabilizerProjector S χ := by
      have hW_comm : W * stabilizerProjector S χ = stabilizerProjector S χ * W :=
        pauliWord_comm_stabilizerProjector_of_mem_dual hS hχ hu_dual
      calc W * stabilizerProjector S χ
          = W * (stabilizerProjector S χ * stabilizerProjector S χ) := by
            rw [stabilizerProjector_mul_self hS hχ]
        _ = (W * stabilizerProjector S χ) * stabilizerProjector S χ := (Matrix.mul_assoc _ _ _).symm
        _ = stabilizerProjector S χ * W * stabilizerProjector S χ := by rw [hW_comm]
        _ = (E * Eᴴ) * W * (E * Eᴴ) := by rw [hE2]
        _ = E * (Eᴴ * W * E) * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = c • (E * Eᴴ) := by rw [hEWE, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = c • stabilizerProjector S χ := by rw [hE2]
    by_contra hw_not
    have hu_not : u ∉ stabilizerCode hω S :=
      fun h ↦ hw_not (mem_symplecticShorten_iff_extend.mpr h)
    have htr0 :=
      trace_pauliWord_conjTranspose_mul_stabilizerProjector_eq_zero_of_not_mem hS hχ hu_not
    have htr_lhs : (Wᴴ * (W * stabilizerProjector S χ)).trace =
        ((p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) : ℕ) : ℂ) := by
      rw [← Matrix.mul_assoc, pauliWord_conjTranspose_mul_self hω.pow_eq_one, Matrix.one_mul,
        trace_stabilizerProjector hS hχ]
    have htr_rhs : (Wᴴ * (c • stabilizerProjector S χ)).trace = 0 := by
      rw [mul_smul_comm, Matrix.trace_smul, htr0, smul_zero]
    rw [hPWP, htr_rhs] at htr_lhs
    have hp_ne :
        ((p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    exact hp_ne htr_lhs.symm
  · rintro ⟨hS, hχ, hqual⟩
    refine ⟨hS, hχ, fun E hE ↦ ?_⟩
    classical
    obtain ⟨φ⟩ := exists_orthonormalBasis_shortened hS hχ Jᶜ
    let ℓ' := Jᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Jᶜ)
    let eJ : ↥J ≃ ↥Jᶜᶜ :=
      { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
        invFun := fun j ↦ ⟨j.1, by simpa using j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let φ' : (Fin ℓ' → ZMod p) → EuclideanSpace ℂ (↥J → ZMod p) := fun u ↦
      WithLp.toLp 2 fun j ↦
        (φ u : EuclideanSpace ℂ (↥Jᶜᶜ → ZMod p)).ofLp (fun x ↦ j (eJ.symm x))
    have hφ'_orth : ∀ u₁ u₂ : Fin ℓ' → ZMod p,
        @inner ℂ _ _ (φ' u₁) (φ' u₂) = if u₁ = u₂ then 1 else 0 := fun u₁ u₂ ↦ by
      have hinner : @inner ℂ _ _ (φ' u₁) (φ' u₂) =
          @inner ℂ _ _ (φ u₁ : EuclideanSpace ℂ (↥Jᶜᶜ → ZMod p))
            (φ u₂ : EuclideanSpace ℂ (↥Jᶜᶜ → ZMod p)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, φ']
        refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ ZMod p) eJ) _ _ fun j ↦ ?_
        have heq : (fun x : ↥Jᶜᶜ ↦ j (eJ.symm x)) =
            Equiv.piCongrLeft' (fun _ ↦ ZMod p) eJ j := by
          ext x; simp [Equiv.piCongrLeft', eJ]
        rw [heq]
      rw [hinner]
      exact (orthonormal_iff_ite.mp φ.orthonormal) u₁ u₂
    let σ : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ :=
      ((p ^ ℓ' : ℕ) : ℂ)⁻¹ • ∑ u : Fin ℓ' → ZMod p, CStarMatrix.pureState (φ' u).ofLp
    have hσ : CStarMatrix.IsDensityMatrix σ := by
      refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨?_, ?_⟩
      · have hm : ((p ^ ℓ' : ℕ) : ℝ)⁻¹ •
            (∑ u : Fin ℓ' → ZMod p, CStarMatrix.pureState (φ' u).ofLp) = σ := by
          ext i j
          simp [σ, Complex.real_smul]
        rw [← hm]
        exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun u _ ↦ CStarMatrix.pureState_nonneg _)
      · have htr_u : ∀ u : Fin ℓ' → ZMod p,
            CStarMatrix.trace (CStarMatrix.pureState (φ' u).ofLp) = 1 := fun u ↦ by
          rw [CStarMatrix.trace_pureState]
          have h1 := hφ'_orth u u
          simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply] at h1
          simpa [mul_comm] using h1
        have hp_ne : ((p ^ ℓ' : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
        rw [CStarMatrix.trace_smul, CStarMatrix.trace_sum]
        simp_rw [htr_u]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card p, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul, mul_one, inv_mul_cancel₀ hp_ne]
    refine ⟨σ, hσ, fun hE' ↦ ?_⟩
    refine QuantumChannel.ext fun X ↦ ?_
    rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ congrArg₂ (· • ·) rfl ?_
    rw [QuantumChannel.comp_apply, QuantumChannel.replace_apply, CStarMatrix.trace_stdBasis]
    let ϕ := orthonormalBasis_qualified hS hχ hE' hqual φ
    have h1 := hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE' hqual φ v₁
    have h2 := hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE' hqual φ v₂
    let r : ℂ := (Real.sqrt ((p : ℝ) ^ ℓ') : ℂ)
    have hr_star : star r = r := by rw [Complex.star_def, Complex.conj_ofReal]
    have hr_sq : r⁻¹ * star r⁻¹ = ((p ^ ℓ' : ℕ) : ℂ)⁻¹ := by
      have hpow : 0 ≤ (p : ℝ) ^ ℓ' := pow_nonneg (Nat.cast_nonneg _) _
      have hsq : r * r = ((p ^ ℓ' : ℕ) : ℂ) := by
        dsimp only [r]
        exact_mod_cast Real.mul_self_sqrt hpow
      rw [star_inv₀, hr_star, ← mul_inv, hsq]
    have hsplitJ :
        (ketBra (codeword E v₁) (codeword E v₂)).submatrix
            (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm =
          ((p ^ ℓ' : ℕ) : ℂ)⁻¹ •
            ∑ u₁ : Fin ℓ' → ZMod p, ∑ u₂ : Fin ℓ' → ZMod p,
              ketBra
                (ketTensor (ϕ (u₁, v₁) : EuclideanSpace ℂ _) (φ' u₁))
                (ketTensor (ϕ (u₂, v₂) : EuclideanSpace ℂ _) (φ' u₂)) := by
      ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
      let x₁' : ↥Jᶜᶜ → ZMod p := fun z ↦ x₁ (eJ.symm z)
      let x₂' : ↥Jᶜᶜ → ZMod p := fun z ↦ x₂ (eJ.symm z)
      have hsub1 : (subsystemSplit (ZMod p) J).symm (y₁, x₁) =
          (subsystemSplit (ZMod p) Jᶜ).symm (x₁', y₁) := by
        ext i
        by_cases hi : i ∈ J
        · have hic : i ∈ Jᶜᶜ := by simp [hi]
          simp [hi, x₁', eJ]
        · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
          simp [hi, hic]
      have hsub2 : (subsystemSplit (ZMod p) J).symm (y₂, x₂) =
          (subsystemSplit (ZMod p) Jᶜ).symm (x₂', y₂) := by
        ext i
        by_cases hi : i ∈ J
        · have hic : i ∈ Jᶜᶜ := by simp [hi]
          simp [hi, x₂', eJ]
        · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
          simp [hi, hic]
      have hc1 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (x₁', y₁)) h1
      have hc2 := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (x₂', y₂)) h2
      simp only [hilbertSplit_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, ketTensor_apply] at hc1 hc2
      have hr1 :
          ((Real.sqrt ((p : ℝ) ^
            (Jᶜᶜ.card - Module.finrank (ZMod p)
              (symplecticShorten (stabilizerCode hω S) Jᶜ))) : ℂ)⁻¹) = r⁻¹ := rfl
      rw [hr1] at hc1 hc2
      rw [Matrix.submatrix_apply, ketBra_apply, hsub1, hsub2, hc1, hc2, star_mul]
      rw [sum_mul_star_sum_eq r⁻¹
        (fun u₁ ↦ (φ u₁ : EuclideanSpace ℂ _).ofLp x₁' * (ϕ (u₁, v₁) : EuclideanSpace ℂ _).ofLp y₁)
        (fun u₂ ↦ (φ u₂ : EuclideanSpace ℂ _).ofLp x₂' * (ϕ (u₂, v₂) : EuclideanSpace ℂ _).ofLp y₂),
        hr_sq]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ketBra_apply, ketTensor_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      simp only [φ', x₁', x₂', star_mul]
      ring
    rw [stabilizerEncoderChannel_stdBasis, marginalJChannel_apply]
    have hpt :
        Matrix.partialTraceLeft
            ((ketBra (codeword E v₁) (codeword E v₂)).submatrix
              (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) =
          CStarMatrix.ofMatrix.symm ((if v₁ = v₂ then (1 : ℂ) else 0) • σ) := by
      rw [hsplitJ, Matrix.partialTraceLeft_smul]
      have hsum_pt : ∀ (s : Finset (Fin ℓ' → ZMod p))
          (g : (Fin ℓ' → ZMod p) → Matrix ((↥Jᶜ → ZMod p) × (↥J → ZMod p)) _ ℂ),
          Matrix.partialTraceLeft (∑ u ∈ s, g u) = ∑ u ∈ s, Matrix.partialTraceLeft (g u) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [Matrix.partialTraceLeft_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
            Matrix.partialTraceLeft_add, ih]
      rw [hsum_pt]
      simp_rw [hsum_pt, partialTraceLeft_ketBra_ketTensor]
      have horth : ∀ u₁ u₂ : Fin ℓ' → ZMod p,
          @inner ℂ (EuclideanSpace ℂ (↥Jᶜ → ZMod p)) _
              (ϕ (u₂, v₂) : EuclideanSpace ℂ _) (ϕ (u₁, v₁) : EuclideanSpace ℂ _) =
            if u₁ = u₂ ∧ v₁ = v₂ then 1 else 0 := fun u₁ u₂ ↦ by
        have hh := (orthonormal_iff_ite.mp ϕ.orthonormal) (u₂, v₂) (u₁, v₁)
        change @inner ℂ (EuclideanSpace ℂ (↥Jᶜ → ZMod p)) _
            (ϕ (u₂, v₂) : EuclideanSpace ℂ _) (ϕ (u₁, v₁) : EuclideanSpace ℂ _) = _ at hh
        rw [hh]
        by_cases h : u₁ = u₂ ∧ v₁ = v₂
        · simp [h]
        · have hp : (u₂, v₂) ≠ (u₁, v₁) := fun he ↦
            h ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
          simp [h, hp]
      by_cases hv : v₁ = v₂
      · subst hv
        simp only [↓reduceIte, one_smul]
        ext a b
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          CStarMatrix.ofMatrix_symm_apply, σ, CStarMatrix.smul_apply, CStarMatrix.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        simp_rw [horth]
        rw [Finset.sum_eq_single u₁]
        · simp [ketBra_apply, CStarMatrix.pureState_apply]
        · intro u₂ _ hu2; simp [hu2.symm]
        · intro hu1; exact absurd (Finset.mem_univ u₁) hu1
      · simp only [hv, ↓reduceIte, zero_smul]
        ext a b
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          CStarMatrix.ofMatrix_symm_apply, CStarMatrix.zero_apply]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u₁ _ ↦
          Finset.sum_eq_zero fun u₂ _ ↦ ?_)
        simp [horth, hv]
    rw [CStarMatrix.ofMatrix.symm_apply_apply, hpt, CStarMatrix.ofMatrix.apply_symm_apply]

end MainAccessStructure

end Papers.arxiv_2502_06247
