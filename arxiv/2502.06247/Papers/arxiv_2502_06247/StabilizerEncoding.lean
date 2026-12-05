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

public import Papers.arxiv_2502_06247.QuantumSubsystem
public import Papers.arxiv_2502_06247.SymplecticShortening

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Stabilizer Encoders and Lemma 2 (Shortened-Codespace Decomposition)

This module formalizes isometric stabilizer encoders $E : \mathbb{C}^{p^k} \to Q(S, \chi)
\subseteq \mathbb{C}^{p^n}$ and Lemma 2 (`Proving`), showing that when $J$ is qualified, every
basis codeword decomposes as
$$|\Psi_{\vec{v}_k}\rangle = \frac{1}{\sqrt{p^\ell}}
\sum_{\vec{u}_\ell \in \mathbb{F}_p^\ell} |\varphi_{\overline{J}}(\vec{u}_\ell)\rangle
\otimes |\phi_J(\vec{u}_\ell, \vec{v}_k)\rangle$$
for an orthonormal basis $\{|\phi_J(\vec{u}_\ell, \vec{v}_k)\rangle\}$ of
$Q(S_{(s)}^{(\overline{J})})$.

## Main declarations

- `Papers.arxiv_2502_06247.IsStabilizerEncoder`,
  `Papers.arxiv_2502_06247.exists_stabilizerEncoder`,
  `Papers.arxiv_2502_06247.stabilizerEncoderChannel`,
  `Papers.arxiv_2502_06247.codeword`: stabilizer encoders, isometric encoding channels, and
  orthonormal basis codewords $|\Psi_{\vec{v}_k}\rangle$.
- `Papers.arxiv_2502_06247.stabilizerProjector_sandwich_ketBra_kronecker_one`,
  `Papers.arxiv_2502_06247.qualifiedBasisVec`,
  `Papers.arxiv_2502_06247.orthonormalBasis_qualified`,
  `Papers.arxiv_2502_06247.codeword_eq_sum_tensor_of_isQualifiedSymplectic`: Lemma 2
  (`Proving`, `arXiv.tex:186-196`).

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Sections 2.1, 2.2, and 2.3
  (`arXiv.tex:113-116, 130-138, 173-196`):
  - Encoding a secret into $Q(S)$ (`arXiv.tex:114-116, 135, 176-177`): `IsStabilizerEncoder`,
    `exists_stabilizerEncoder`, `stabilizerEncoderChannel`, `codeword`.
  - Codeword decomposition for qualified sets (`arXiv.tex:186-196`, Lemma `\ref{Proving}`):
    `qualifiedBasisVec`, `orthonormalBasis_qualified`,
    `codeword_eq_sum_tensor_of_isQualifiedSymplectic`.

## Formalization Notes

None in this module (Lemma `\ref{Proving}` uses $\dim Q(S_{(s)}^{(J)}) = p^\ell$ as proved in
`SymplecticShortening.lean`).
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker

section StabilizerEncoders

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- An isometric stabilizer encoder `E` embeds `Fin k → ZMod p` onto `stabilizerCodespace S χ`
(`Eᴴ * E = 1` and `E * Eᴴ = stabilizerProjector S χ`). -/
def IsStabilizerEncoder (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ) :
    Prop :=
  Eᴴ * E = 1 ∧ E * Eᴴ = stabilizerProjector S χ

theorem isStabilizerEncoder_def (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ) :
    IsStabilizerEncoder S χ E ↔ Eᴴ * E = 1 ∧ E * Eᴴ = stabilizerProjector S χ := by
  rw [IsStabilizerEncoder]

/-- Encoding quantum channel `ρ ↦ E * ρ * Eᴴ` induced by a stabilizer encoder `E`. -/
noncomputable def stabilizerEncoderChannel {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ)
    (hE : IsStabilizerEncoder S χ E) :
    QuantumChannel
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p)
      (ι → ZMod p) :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ CStarMatrix.ofMatrix E) (by
    rw [Fintype.sum_unique]
    exact CStarMatrix.ofMatrix.symm.injective hE.1)

@[simp, grind =]
theorem stabilizerEncoderChannel_apply {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ)
    (hE : IsStabilizerEncoder S χ E)
    (X : CStarMatrix
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ) :
    stabilizerEncoderChannel E hE X =
      CStarMatrix.ofMatrix (E * CStarMatrix.ofMatrix.symm X * Eᴴ) := by
  change (∑ _ : Unit, CStarMatrix.ofMatrix E * X * (CStarMatrix.ofMatrix E).conjTranspose) = _
  rw [Fintype.sum_unique]
  rfl

/-- Logical codeword `|Ψ_{v}⟩` of `Q(S, χ)` defined as the `v`-th column of `E`. -/
def codeword {S : Subgroup (pauliGroup p ω hω ι)}
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    EuclideanSpace ℂ (ι → ZMod p) :=
  WithLp.toLp 2 (fun x ↦ E x v)

@[simp, grind =]
theorem codeword_apply {S : Subgroup (pauliGroup p ω hω ι)}
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p)
    (x : ι → ZMod p) : (codeword E v).ofLp x = E x v := by
  rw [codeword]

theorem orthonormal_codeword {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) :
    Orthonormal ℂ (codeword E) := by
  rw [orthonormal_iff_ite]
  intro v₁ v₂
  have h1 := congr_fun₂ hE.1 v₁ v₂
  simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply,
    mul_comm] using h1

theorem stabilizerProjector_mul_encoder {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) :
    stabilizerProjector S χ * E = E := by
  rw [← hE.2, Matrix.mul_assoc, hE.1, Matrix.mul_one]

theorem codeword_mem_codespace {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    codeword E v ∈ stabilizerCodespace S χ := by
  rw [← range_toEuclideanLin_stabilizerProjector hS hχ]
  refine ⟨codeword E v, ?_⟩
  ext x
  have hcol := congr_fun₂ (stabilizerProjector_mul_encoder hE) x v
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcol

theorem eq_ketBra_sum_codeword {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) :
    stabilizerProjector S χ = ∑ v, ketBra (codeword E v) (codeword E v) := by
  rw [← hE.2]
  ext x y
  simp [Matrix.mul_apply, Matrix.sum_apply, ketBra_apply]

theorem exists_stabilizerEncoder {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) :
    ∃ E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ,
      IsStabilizerEncoder S χ E := by
  classical
  let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
  let Q := stabilizerCodespace S χ
  have hcard : Fintype.card (Fin k → ZMod p) = Module.finrank ℂ Q := by
    rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin, finrank_stabilizerCodespace hS hχ]
  let b0 := stdOrthonormalBasis ℂ Q
  let eqIdx : Fin (Module.finrank ℂ Q) ≃ (Fin k → ZMod p) :=
    Fintype.equivOfCardEq (by simp [hcard])
  let b : OrthonormalBasis (Fin k → ZMod p) ℂ Q := b0.reindex eqIdx
  let E : Matrix (ι → ZMod p) (Fin k → ZMod p) ℂ :=
    Matrix.of fun x v ↦ (b v : EuclideanSpace ℂ _).ofLp x
  refine ⟨E, ?_, ?_⟩
  · ext v₁ v₂
    have horth := (orthonormal_iff_ite.mp b.orthonormal) v₁ v₂
    simpa [E, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm] using horth
  · let P := stabilizerProjector S χ
    have hP_herm : P.IsHermitian := stabilizerProjector_isHermitian hχ
    have hP_range : LinearMap.range P.toEuclideanLin = Q :=
      range_toEuclideanLin_stabilizerProjector hS hχ
    have hproj_eq : (E * Eᴴ).toEuclideanLin = P.toEuclideanLin := by
      apply LinearMap.ext
      intro ψ
      have hEE : (E * Eᴴ).toEuclideanLin ψ =
          ∑ v : Fin k → ZMod p,
            @inner ℂ _ _ (b v : EuclideanSpace ℂ _) ψ • (b v : EuclideanSpace ℂ _) := by
        apply PiLp.ext
        intro x
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.conjTranspose_apply, E, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
          starRingEnd_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      rw [hEE]
      have hmemP : P.toEuclideanLin ψ ∈ Q := by rw [← hP_range]; exact LinearMap.mem_range_self _ _
      have hsub_ortho : ∀ v : Fin k → ZMod p,
          @inner ℂ _ _ (b v : EuclideanSpace ℂ _) (ψ - P.toEuclideanLin ψ) = 0 := fun v ↦ by
        have hbv : (b v : EuclideanSpace ℂ _) ∈ LinearMap.range P.toEuclideanLin :=
          hP_range.symm ▸ (b v).2
        obtain ⟨φ, hφ⟩ := hbv
        have hP_self : P.toEuclideanLin (b v : EuclideanSpace ℂ _) =
            (b v : EuclideanSpace ℂ _) := by
          have hP2 : P * P = P := stabilizerProjector_mul_self hS hχ
          calc P.toEuclideanLin (b v : EuclideanSpace ℂ _)
              = P.toEuclideanLin (P.toEuclideanLin φ) := by rw [hφ]
            _ = (P * P).toEuclideanLin φ := by
                ext z; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            _ = P.toEuclideanLin φ := by rw [hP2]
            _ = (b v : EuclideanSpace ℂ _) := hφ
        calc @inner ℂ _ _ (b v : EuclideanSpace ℂ _) (ψ - P.toEuclideanLin ψ)
            = @inner ℂ _ _ (b v : EuclideanSpace ℂ _) ψ -
                @inner ℂ _ _ (b v : EuclideanSpace ℂ _) (P.toEuclideanLin ψ) :=
                inner_sub_right _ _ _
          _ = @inner ℂ _ _ (b v : EuclideanSpace ℂ _) ψ -
                @inner ℂ _ _ (P.toEuclideanLin (b v : EuclideanSpace ℂ _)) ψ := by
                congr 1
                rw [toEuclideanLin_conjTranspose_inner, hP_herm.eq]
          _ = 0 := by rw [hP_self, sub_self]
      have hinner_eq : ∀ v : Fin k → ZMod p,
          @inner ℂ _ _ (b v : EuclideanSpace ℂ _) ψ =
            @inner ℂ _ _ (b v : EuclideanSpace ℂ _) (P.toEuclideanLin ψ) := fun v ↦ by
        rw [← sub_eq_zero, ← inner_sub_right, hsub_ortho v]
      simp_rw [hinner_eq]
      apply PiLp.ext
      intro x
      have hrepr := congrArg (fun z : Q ↦ (z : EuclideanSpace ℂ _).ofLp x)
        (b.sum_repr' ⟨P.toEuclideanLin ψ, hmemP⟩)
      simpa [Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrepr
    exact Matrix.toEuclideanLin.injective hproj_eq

theorem encoder_equiv_unitary {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    {E₁ E₂ : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE₁ : IsStabilizerEncoder S χ E₁) (hE₂ : IsStabilizerEncoder S χ E₂) :
    ∃ U ∈ Matrix.unitaryGroup
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ,
      E₁ = E₂ * U := by
  refine ⟨E₂ᴴ * E₁, Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · calc (E₂ᴴ * E₁)ᴴ * (E₂ᴴ * E₁)
        = E₁ᴴ * (E₂ * E₂ᴴ) * E₁ := by simp [Matrix.mul_assoc]
      _ = E₁ᴴ * (E₁ * E₁ᴴ) * E₁ := by rw [hE₂.2, hE₁.2]
      _ = (E₁ᴴ * E₁) * (E₁ᴴ * E₁) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hE₁.1, Matrix.mul_one]
  · symm
    calc E₂ * (E₂ᴴ * E₁) = (E₂ * E₂ᴴ) * E₁ := (Matrix.mul_assoc _ _ _).symm
      _ = (E₁ * E₁ᴴ) * E₁ := by rw [hE₂.2, hE₁.2]
      _ = E₁ * (E₁ᴴ * E₁) := Matrix.mul_assoc _ _ _
      _ = E₁ := by rw [hE₁.1, Matrix.mul_one]

end StabilizerEncoders

section LemmaProving

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

theorem pauliMat_mul_stabilizerProjector {S : Subgroup (pauliGroup p ω hω ι)}
    (hS : IsStabilizer S) {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) (g : S) :
    pauliMat g.1 * stabilizerProjector S χ = (χ g : ℂ) • stabilizerProjector S χ := by
  apply Matrix.toEuclideanLin.injective
  ext ψ x
  have hmem : Matrix.toEuclideanLin (stabilizerProjector S χ) ψ ∈ stabilizerCodespace S χ := by
    rw [← range_toEuclideanLin_stabilizerProjector hS hχ]
    exact LinearMap.mem_range_self _ _
  have heig := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp x)
    ((mem_stabilizerCodespace_iff.mp hmem) g)
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using heig

theorem stabilizerProjector_mul_pauliMat {S : Subgroup (pauliGroup p ω hω ι)}
    (hS : IsStabilizer S) {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) (g : S) :
    stabilizerProjector S χ * pauliMat g.1 = (χ g : ℂ) • stabilizerProjector S χ := by
  have hleft := congrArg Matrix.conjTranspose (pauliMat_mul_stabilizerProjector hS hχ g⁻¹)
  rw [Matrix.conjTranspose_mul, (stabilizerProjector_isHermitian hχ).eq, Subgroup.coe_inv,
    ← pauliMat_inv, inv_inv, Matrix.conjTranspose_smul, (stabilizerProjector_isHermitian hχ).eq,
    map_inv, Units.val_inv_eq_inv_val, star_inv₀, hχ.star_coe, inv_inv] at hleft
  exact hleft

private lemma liftBipartiteMatrix_pauliWord_kronecker_one (J : Finset ι) (a b : ↥Jᶜ → ZMod p) :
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
            y₂ ⟨j.1, by simpa using j.2⟩ then 1 else 0 := by
      intro j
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

theorem liftBipartiteMatrix_pauliWord_one_kronecker (J : Finset ι) (a b : ↥J → ZMod p) :
    liftBipartiteMatrix J
        ((1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ pauliWord p ω a b) =
      pauliWord p ω
        (fun x ↦ if hx : x ∈ J then a ⟨x, hx⟩ else 0)
        (fun x ↦ if hx : x ∈ J then b ⟨x, hx⟩ else 0) := by
  suffices hsub :
      (1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ pauliWord p ω a b =
        (pauliWord p ω
          (fun x ↦ if hx : x ∈ J then a ⟨x, hx⟩ else 0)
          (fun x ↦ if hx : x ∈ J then b ⟨x, hx⟩ else 0)).submatrix
          (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm by
    rw [hsub, submatrix_symm_liftBipartiteMatrix]
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.submatrix_apply, pauliWord_apply, Matrix.kronecker_apply, Matrix.one_apply]
  let f : ι → ℂ := fun j ↦
    singlePauli p ω (if hj : j ∈ J then a ⟨j, hj⟩ else 0)
      (if hj : j ∈ J then b ⟨j, hj⟩ else 0)
      ((subsystemSplit (ZMod p) J).symm (x₁, y₁) j)
      ((subsystemSplit (ZMod p) J).symm (x₂, y₂) j)
  have hJ : ∏ j : {j : ι // j ∈ J}, f j.1 = pauliWord p ω a b y₁ y₂ := by
    rw [pauliWord_apply]
    refine Fintype.prod_equiv (Equiv.refl ↥J) (fun j : {j : ι // j ∈ J} ↦ f j.1) _ fun j ↦ ?_
    simp [f, j.2]
  have hcompl : ∏ j : {j : ι // j ∉ J}, f j.1 = (if x₁ = x₂ then (1 : ℂ) else 0) := by
    have heq_f : ∀ j : {j : ι // j ∉ J},
        f j.1 = if x₁ ⟨j.1, Finset.mem_compl.mpr j.2⟩ =
            x₂ ⟨j.1, Finset.mem_compl.mpr j.2⟩ then 1 else 0 := by
      intro j
      simp [f, j.2, singlePauli_apply]
    simp_rw [heq_f]
    by_cases hx : x₁ = x₂
    · subst hx; simp
    · have hne : ∃ j : {j : ι // j ∉ J},
          x₁ ⟨j.1, Finset.mem_compl.mpr j.2⟩ ≠ x₂ ⟨j.1, Finset.mem_compl.mpr j.2⟩ := by
        by_contra h
        push Not at h
        apply hx
        ext j
        exact h ⟨j.1, Finset.mem_compl.mp j.2⟩
      obtain ⟨j, hj⟩ := hne
      simp only [hx, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsplit := (Fintype.prod_subtype_mul_prod_subtype (fun j : ι ↦ j ∈ J) f).symm
  rw [Subsingleton.elim (Subtype.fintype fun j : ι ↦ j ∈ J) (Finset.Subtype.fintype J)] at hsplit
  symm
  calc (∏ j : ι, f j)
      = (∏ j : {j : ι // j ∈ J}, f j.1) * (∏ j : {j : ι // j ∉ J}, f j.1) := hsplit
    _ = pauliWord p ω a b y₁ y₂ * (if x₁ = x₂ then (1 : ℂ) else 0) :=
        congrArg₂ (· * ·) hJ hcompl
    _ = (if x₁ = x₂ then 1 else 0) * ∏ j : ↥J, singlePauli p ω (a j) (b j) (y₁ j) (y₂ j) := by
        rw [pauliWord_apply, mul_comm]

theorem stabilizerProjector_mul_pauliWord_mul_stabilizerProjector_eq_zero_of_not_mem_dual
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) {w : (ι → ZMod p) × (ι → ZMod p)}
    (hw : w ∉ TauCeti.symplecticDual (stabilizerCode hω S)) :
    stabilizerProjector S χ * pauliWord p ω w.1 w.2 * stabilizerProjector S χ = 0 := by
  rw [TauCeti.mem_symplecticDual] at hw
  push Not at hw
  obtain ⟨u, hu, hform⟩ := hw
  rw [mem_stabilizerCode_iff] at hu
  obtain ⟨g, hg, hfg⟩ := hu
  obtain ⟨i, hg_elem⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
  rw [hfg] at hg_elem
  have hgmat : pauliMat g = ω ^ i.val • pauliWord p ω u.1 u.2 := by
    have := congrArg pauliMat hg_elem
    simpa using this
  have hcomm : pauliMat g * pauliWord p ω w.1 w.2 =
      ω ^ (-TauCeti.symplecticForm u w).val • (pauliWord p ω w.1 w.2 * pauliMat g) := by
    rw [hgmat, smul_mul_assoc, pauliWord_mul_comm hω.pow_eq_one, mul_smul_comm, smul_comm]
  let X := stabilizerProjector S χ * pauliWord p ω w.1 w.2 * stabilizerProjector S χ
  have h1 : stabilizerProjector S χ * (pauliMat g * pauliWord p ω w.1 w.2) *
      stabilizerProjector S χ = (χ ⟨g, hg⟩ : ℂ) • X := by
    rw [← Matrix.mul_assoc (stabilizerProjector S χ) (pauliMat g),
      stabilizerProjector_mul_pauliMat hS hχ ⟨g, hg⟩, smul_mul_assoc, smul_mul_assoc]
  have h2 : stabilizerProjector S χ *
      (ω ^ (-TauCeti.symplecticForm u w).val • (pauliWord p ω w.1 w.2 * pauliMat g)) *
      stabilizerProjector S χ =
      (ω ^ (-TauCeti.symplecticForm u w).val * (χ ⟨g, hg⟩ : ℂ)) • X := by
    rw [mul_smul_comm, smul_mul_assoc,
      ← Matrix.mul_assoc (stabilizerProjector S χ) (pauliWord p ω w.1 w.2) (pauliMat g),
      Matrix.mul_assoc (stabilizerProjector S χ * pauliWord p ω w.1 w.2) (pauliMat g),
      pauliMat_mul_stabilizerProjector hS hχ ⟨g, hg⟩, mul_smul_comm, smul_smul, mul_comm]
  have heq : ((ω ^ (-TauCeti.symplecticForm u w).val - 1) * (χ ⟨g, hg⟩ : ℂ)) • X = 0 := by
    have heq' : (χ ⟨g, hg⟩ : ℂ) • X =
        (ω ^ (-TauCeti.symplecticForm u w).val * (χ ⟨g, hg⟩ : ℂ)) • X := by
      rw [← h1, hcomm, h2]
    calc ((ω ^ (-TauCeti.symplecticForm u w).val - 1) * (χ ⟨g, hg⟩ : ℂ)) • X
        = (ω ^ (-TauCeti.symplecticForm u w).val * (χ ⟨g, hg⟩ : ℂ)) • X -
            (χ ⟨g, hg⟩ : ℂ) • X := by
          rw [sub_mul, one_mul, sub_smul]
      _ = 0 := sub_eq_zero.mpr heq'.symm
  have hpos : (-TauCeti.symplecticForm u w).val ≠ 0 := fun hz ↦
    hform (neg_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
  have hω_ne : ω ^ (-TauCeti.symplecticForm u w).val - 1 ≠ 0 :=
    sub_ne_zero.mpr (hω.pow_ne_one_of_pos_of_lt hpos (ZMod.val_lt _))
  have hsc_ne : (ω ^ (-TauCeti.symplecticForm u w).val - 1) * (χ ⟨g, hg⟩ : ℂ) ≠ 0 :=
    mul_ne_zero hω_ne (Units.ne_zero _)
  exact smul_eq_zero.mp heq |>.resolve_left hsc_ne

private lemma trace_pauliWord_conjTranspose_mul_pauliWordBasis_repr
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix (κ → ZMod p) (κ → ZMod p) ℂ)
    (ab : (κ → ZMod p) × (κ → ZMod p)) :
    (pauliWordBasis hω).repr A ab =
      ((p ^ Fintype.card κ : ℕ) : ℂ)⁻¹ * ((pauliWord p ω ab.1 ab.2)ᴴ * A).trace := by
  have hrepr : A = ∑ xy, (pauliWordBasis hω).repr A xy • pauliWord p ω xy.1 xy.2 := by
    have h := (pauliWordBasis hω).sum_repr A
    simpa [pauliWordBasis_apply] using h.symm
  have htr : ((pauliWord p ω ab.1 ab.2)ᴴ * A).trace =
      (pauliWordBasis hω).repr A ab * ((p ^ Fintype.card κ : ℕ) : ℂ) := by
    conv_lhs => rw [hrepr]
    rw [Finset.mul_sum, Matrix.trace_sum]
    simp_rw [mul_smul_comm, Matrix.trace_smul, trace_conjTranspose_pauliWord_mul hω, smul_eq_mul]
    rw [Finset.sum_eq_single ab]
    · simp
    · intro xy _ hne
      have hnot : ¬ (ab.1 = xy.1 ∧ ab.2 = xy.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [hnot]
    · intro hab; exact absurd (Finset.mem_univ ab) hab
  have hp_ne : ((p ^ Fintype.card κ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [htr, mul_comm _ ((p ^ Fintype.card κ : ℕ) : ℂ), ← mul_assoc, inv_mul_cancel₀ hp_ne,
    one_mul]

private lemma sum_kronecker_left {κ m₁ n₁ m₂ n₂ R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset κ) (f : κ → Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private lemma sandwich_term_of_mem
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) {J : Finset ι}
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)))
    (u w : Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
      ZMod p)
    (ab : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p))
    (hab : ab ∈ symplecticShorten (stabilizerCode hω S) J) :
    stabilizerProjector S χ *
        (((pauliWordBasis hω).repr
            (ketBra (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
              (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) ab) •
          pauliWord p ω (symplecticExtend J ab).1 (symplecticExtend J ab).2) *
        stabilizerProjector S χ =
      (((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
        @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
          (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) •
        stabilizerProjector S χ := by
  have hab_code : ab ∈ stabilizerCode hω (shortenedStabilizer S J) := by
    rw [stabilizerCode_shortenedStabilizer]
    exact hab
  rw [mem_stabilizerCode_iff] at hab_code
  obtain ⟨g₀, hg₀, hfg₀⟩ := hab_code
  obtain ⟨i, hg₀_elem⟩ := eq_pauliGroupElem_pauliToSymplectic hω g₀
  rw [hfg₀] at hg₀_elem
  let g : pauliGroup p ω hω ι := pauliEmbedSet hω Jᶜ g₀
  have hgS : g ∈ S := mem_shortenedStabilizer_iff.mp hg₀
  have hg_elem : g =
      pauliGroupElem hω i (symplecticExtend J ab).1 (symplecticExtend J ab).2 := by
    apply pauliMat_injective
    simp only [g, hg₀_elem, pauliEmbedSet_apply_pauliGroupElem, pauliMat_pauliGroupElem]
    congr 2
    · ext x
      by_cases hx : x ∈ Jᶜ
      · simp [hx, symplecticExtend_fst_coe J ab ⟨x, hx⟩]
      · have hxj : x ∈ J := by simpa using hx
        simp [hx, symplecticExtend_fst_of_mem J ab hxj]
    · ext x
      by_cases hx : x ∈ Jᶜ
      · simp [hx, symplecticExtend_snd_coe J ab ⟨x, hx⟩]
      · have hxj : x ∈ J := by simpa using hx
        simp [hx, symplecticExtend_snd_of_mem J ab hxj]
  have hg₀_mat : pauliMat g₀ = ω ^ i.val • pauliWord p ω ab.1 ab.2 := by
    rw [hg₀_elem, pauliMat_pauliGroupElem]
  have hg_mat : pauliMat g =
      ω ^ i.val • pauliWord p ω (symplecticExtend J ab).1 (symplecticExtend J ab).2 := by
    rw [hg_elem, pauliMat_pauliGroupElem]
  have hωi_ne : ω ^ i.val ≠ 0 := pow_ne_zero _ (hω.ne_zero (Fact.out : p.Prime).ne_zero)
  let lam : ℂ := (ω ^ i.val)⁻¹ * (χ ⟨g, hgS⟩ : ℂ)
  have hlam_ne : lam ≠ 0 := mul_ne_zero (inv_ne_zero hωi_ne) (Units.ne_zero _)
  have hword_eig : Matrix.toEuclideanLin (pauliWord p ω ab.1 ab.2)
      (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) =
      lam • (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) := by
    have heig := (mem_stabilizerCodespace_iff.mp (φ w).2) ⟨g₀, hg₀⟩
    have hchar : (shortenedChar S χ J ⟨g₀, hg₀⟩ : ℂ) = (χ ⟨g, hgS⟩ : ℂ) := by
      simp [shortenedChar_apply, g]
    rw [hchar, hg₀_mat, map_smul, LinearMap.smul_apply] at heig
    have hsmul := congrArg ((ω ^ i.val)⁻¹ • ·) heig
    rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hωi_ne, one_smul] at hsmul
    rw [hsmul, smul_smul]
  have hword_adj_eig : Matrix.toEuclideanLin (pauliWord p ω ab.1 ab.2)ᴴ
      (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) =
      lam⁻¹ • (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) := by
    calc Matrix.toEuclideanLin (pauliWord p ω ab.1 ab.2)ᴴ
          (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
        = Matrix.toEuclideanLin (pauliWord p ω ab.1 ab.2)ᴴ
            (lam⁻¹ • (lam • (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)))) := by
          rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
      _ = lam⁻¹ • Matrix.toEuclideanLin (pauliWord p ω ab.1 ab.2)ᴴ
            (Matrix.toEuclideanLin (pauliWord p ω ab.1 ab.2)
              (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) := by
          rw [← hword_eig, map_smul]
      _ = lam⁻¹ • (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) := by
          refine congrArg (lam⁻¹ • ·) ?_
          apply PiLp.ext
          intro x
          rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
            pauliWord_conjTranspose_mul_self hω.pow_eq_one, Matrix.one_mulVec]
  have hc_val : (pauliWordBasis hω).repr
        (ketBra (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
          (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) ab =
      ((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
        (lam⁻¹ * @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
          (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) := by
    rw [trace_pauliWord_conjTranspose_mul_pauliWordBasis_repr, Fintype.card_coe]
    refine congrArg (((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ * ·) ?_
    rw [trace_mul_ketBra, hword_adj_eig, inner_smul_right]
  have hP_word : stabilizerProjector S χ *
      pauliWord p ω (symplecticExtend J ab).1 (symplecticExtend J ab).2 *
      stabilizerProjector S χ = lam • stabilizerProjector S χ := by
    have hmul_g : pauliMat g * stabilizerProjector S χ =
        (χ ⟨g, hgS⟩ : ℂ) • stabilizerProjector S χ :=
      pauliMat_mul_stabilizerProjector hS hχ ⟨g, hgS⟩
    rw [hg_mat, smul_mul_assoc] at hmul_g
    have hword_P : pauliWord p ω (symplecticExtend J ab).1 (symplecticExtend J ab).2 *
        stabilizerProjector S χ = lam • stabilizerProjector S χ := by
      have hs := congrArg ((ω ^ i.val)⁻¹ • ·) hmul_g
      rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hωi_ne, one_smul] at hs
      rw [hs, smul_smul]
    rw [Matrix.mul_assoc, hword_P, mul_smul_comm, stabilizerProjector_mul_self hS hχ]
  rw [Matrix.mul_smul, Matrix.smul_mul, hP_word, hc_val, smul_smul]
  refine congrArg (· • stabilizerProjector S χ) ?_
  calc ((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
          (lam⁻¹ * @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
            (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) * lam
      = ((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
          ((lam⁻¹ * lam) * @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
            (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) := by ring
    _ = ((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
          @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
            (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) := by
        rw [inv_mul_cancel₀ hlam_ne, one_mul]

/-- Key projector sandwich identity behind Lemma 2 (`Proving`): when `J` is qualified and
`{φ(u)}` is an orthonormal basis of `Q(S_{(s)}^{(J)})`, sandwiching `(|φ(w)⟩⟨φ(u)| ⊗ I_J)`
between `P_S` yields `(p^ℓ)⁻¹ δ_{u,w} P_S`. -/
theorem stabilizerProjector_sandwich_ketBra_kronecker_one
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) {J : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) J)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)))
    (u w : Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
      ZMod p) :
    stabilizerProjector S χ *
        liftBipartiteMatrix J
          (ketBra (φ w : EuclideanSpace ℂ _) (φ u : EuclideanSpace ℂ _) ⊗ₖ
            (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) *
        stabilizerProjector S χ =
      if u = w then
        ((p ^ (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) :
          ℕ) : ℂ)⁻¹ • stabilizerProjector S χ
      else 0 := by
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  let A : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ :=
    ketBra (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
  let c : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p) → ℂ := fun ab ↦ (pauliWordBasis hω).repr A ab
  have hA_exp : A = ∑ ab, c ab • pauliWord p ω ab.1 ab.2 := by
    have h := (pauliWordBasis hω).sum_repr A
    simpa [c, pauliWordBasis_apply] using h.symm
  have hLift : liftBipartiteMatrix J (A ⊗ₖ (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) =
      ∑ ab, c ab •
        pauliWord p ω (symplecticExtend J ab).1 (symplecticExtend J ab).2 := by
    rw [hA_exp, sum_kronecker_left]
    simp_rw [Matrix.smul_kronecker]
    ext x y
    rw [liftBipartiteMatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    have hsub := congrArg (fun M : Matrix (ι → ZMod p) (ι → ZMod p) ℂ ↦ M x y)
      (liftBipartiteMatrix_pauliWord_kronecker_one (ω := ω) J ab.1 ab.2)
    rw [liftBipartiteMatrix_apply] at hsub
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hsub]
  rw [hLift, Matrix.mul_sum, Matrix.sum_mul]
  have hsum_split :
      (∑ ab : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p),
        stabilizerProjector S χ *
          (c ab • pauliWord p ω (symplecticExtend J ab).1 (symplecticExtend J ab).2) *
          stabilizerProjector S χ) =
        ((p ^ Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) : ℕ) : ℂ) •
          ((((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
            @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
              (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) •
            stabilizerProjector S χ) := by
    classical
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun ab ↦ ab ∈ symplecticShorten (stabilizerCode hω S) J)]
    have hzero :
        ∑ ab : {ab : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p) //
            ab ∉ symplecticShorten (stabilizerCode hω S) J},
          stabilizerProjector S χ *
            (c ab.1 • pauliWord p ω (symplecticExtend J ab.1).1 (symplecticExtend J ab.1).2) *
            stabilizerProjector S χ = 0 :=
      Finset.sum_eq_zero fun ab _ ↦ by
        rw [isQualifiedSymplectic_def] at hqual
        have hnotS : ab.1 ∉ symplecticShorten (TauCeti.symplecticDual (stabilizerCode hω S)) J := by
          rw [← hqual]
          exact ab.2
        have hnot : symplecticExtend J ab.1 ∉ TauCeti.symplecticDual (stabilizerCode hω S) := by
          rwa [← mem_symplecticShorten_iff_extend]
        rw [Matrix.mul_smul, Matrix.smul_mul,
          stabilizerProjector_mul_pauliWord_mul_stabilizerProjector_eq_zero_of_not_mem_dual
            hS hχ hnot, smul_zero]
    have hmem :
        ∑ ab : {ab : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p) //
            ab ∈ symplecticShorten (stabilizerCode hω S) J},
          stabilizerProjector S χ *
            (c ab.1 • pauliWord p ω (symplecticExtend J ab.1).1 (symplecticExtend J ab.1).2) *
            stabilizerProjector S χ =
          ∑ _ab : {ab : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p) //
              ab ∈ symplecticShorten (stabilizerCode hω S) J},
            (((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ *
              @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
                (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p))) •
              stabilizerProjector S χ :=
      Finset.sum_congr rfl fun ab _ ↦ sandwich_term_of_mem hS hχ φ u w ab.1 ab.2
    rw [hzero, add_zero, hmem, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ]
    have hcard :
        Fintype.card {ab : (↥Jᶜ → ZMod p) × (↥Jᶜ → ZMod p) //
            ab ∈ symplecticShorten (stabilizerCode hω S) J} =
          p ^ Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
    rw [hcard]
  rw [hsum_split, smul_smul]
  have horth : @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
      (φ w : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) =
      if u = w then 1 else 0 := by
    simpa [orthonormal_iff_ite] using (orthonormal_iff_ite.mp φ.orthonormal) u w
  have hle : Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) ≤ Jᶜ.card :=
    finrank_symplecticShorten_le_card_of_le_dual (stabilizerCode_le_symplecticDual hS) J
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpow_eq : ((p ^ Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) : ℕ) :
      ℂ) * ((p ^ Jᶜ.card : ℕ) : ℂ)⁻¹ = ((p ^ ℓ : ℕ) : ℂ)⁻¹ := by
    have hc :
        Jᶜ.card = ℓ + Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) := by
      dsimp only [ℓ]; omega
    conv_lhs => rw [hc, pow_add]
    push_cast
    rw [mul_inv, ← mul_assoc, mul_comm ((p : ℂ) ^ _), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hp_ne), mul_one]
  rw [horth, ← mul_assoc, hpow_eq]
  by_cases huw : u = w <;> simp [huw, ℓ]

/-- Existence of an orthonormal basis `{|φ(u)⟩}` of `Q(S_{(s)}^{(J)})` (`arXiv.tex:184`). -/
theorem exists_orthonormalBasis_shortened
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) (J : Finset ι) :
    Nonempty (OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J))) := by
  classical
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  let Q := stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)
  have hcard : Fintype.card (Fin ℓ → ZMod p) = Module.finrank ℂ Q := by
    rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin,
      finrank_stabilizerCodespace_shortened hS hχ J]
  let eqIdx : Fin (Module.finrank ℂ Q) ≃ (Fin ℓ → ZMod p) :=
    Fintype.equivOfCardEq (by simp [hcard])
  exact ⟨(stdOrthonormalBasis ℂ Q).reindex eqIdx⟩

/-- The `J`-subsystem vector `|ϕ_J(u, v)⟩ = √(p^ℓ) (⟨φ(u)| ⊗ I_J) |Ψ_v⟩` (`arXiv.tex:190-193`). -/
noncomputable def qualifiedBasisVec
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ)
    (J : Finset ι)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)))
    (uv :
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p) ×
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p)) :
    EuclideanSpace ℂ (↥J → ZMod p) :=
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  WithLp.toLp 2 fun y ↦
    (Real.sqrt ((p : ℝ) ^ ℓ) : ℂ) *
      ∑ x : ↥Jᶜ → ZMod p,
        star ((φ uv.1 : EuclideanSpace ℂ _).ofLp x) *
          (codeword E uv.2).ofLp ((subsystemSplit (ZMod p) J).symm (x, y))

@[simp, grind =]
theorem qualifiedBasisVec_apply
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ)
    (J : Finset ι)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)))
    (u : Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
      ZMod p)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p)
    (y : ↥J → ZMod p) :
    (qualifiedBasisVec E J φ (u, v)).ofLp y =
      (Real.sqrt ((p : ℝ) ^
        (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J))) : ℂ) *
      ∑ x : ↥Jᶜ → ZMod p,
        star ((φ u : EuclideanSpace ℂ _).ofLp x) *
          (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x, y)) := by
  rw [qualifiedBasisVec]

theorem orthonormal_qualifiedBasisVec
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) {J : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) J)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J))) :
    Orthonormal ℂ (qualifiedBasisVec E J φ) := by
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  rw [orthonormal_iff_ite]
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  let r : ℂ := (Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)
  have hr_star : star r = r := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hr_sq : r * r = ((p ^ ℓ : ℕ) : ℂ) := by
    dsimp only [r]
    have hpow : 0 ≤ (p : ℝ) ^ ℓ := pow_nonneg (Nat.cast_nonneg _) _
    exact_mod_cast Real.mul_self_sqrt hpow
  let K := liftBipartiteMatrix J
    (ketBra (φ u₁ : EuclideanSpace ℂ _) (φ u₂ : EuclideanSpace ℂ _) ⊗ₖ
      (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ))
  have hinner_K :
      @inner ℂ _ _ (qualifiedBasisVec E J φ (u₁, v₁)) (qualifiedBasisVec E J φ (u₂, v₂)) =
        ((p ^ ℓ : ℕ) : ℂ) *
          @inner ℂ _ _ (codeword E v₁) (Matrix.toEuclideanLin K (codeword E v₂)) := by
    let ψ₁ := codeword E v₁
    let ψ₂ := codeword E v₂
    have hrhs :
        @inner ℂ _ _ ψ₁ (Matrix.toEuclideanLin K ψ₂) =
          ∑ x₁ : ↥Jᶜ → ZMod p, ∑ y : ↥J → ZMod p,
            star (ψ₁.ofLp ((subsystemSplit (ZMod p) J).symm (x₁, y))) *
              ∑ x₂ : ↥Jᶜ → ZMod p,
                ((φ u₁ : EuclideanSpace ℂ _).ofLp x₁ *
                  star ((φ u₂ : EuclideanSpace ℂ _).ofLp x₂)) *
                  ψ₂.ofLp ((subsystemSplit (ZMod p) J).symm (x₂, y)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, starRingEnd_apply]
      rw [← Equiv.sum_comp (subsystemSplit (ZMod p) J).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_comm]
      congr 1
      rw [← Equiv.sum_comp (subsystemSplit (ZMod p) J).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [K, liftBipartiteMatrix_apply]
      · intro y₂ _ hy₂
        simp [K, liftBipartiteMatrix_apply, hy₂.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hrhs, ← hr_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, qualifiedBasisVec_apply, starRingEnd_apply,
      star_mul, star_sum, star_star]
    calc ∑ y : ↥J → ZMod p,
          (r * ∑ x₂ : ↥Jᶜ → ZMod p,
            star ((φ u₂ : EuclideanSpace ℂ _).ofLp x₂) *
              ψ₂.ofLp ((subsystemSplit (ZMod p) J).symm (x₂, y))) *
            ((∑ x₁ : ↥Jᶜ → ZMod p,
                star (ψ₁.ofLp ((subsystemSplit (ZMod p) J).symm (x₁, y))) *
                  (φ u₁ : EuclideanSpace ℂ _).ofLp x₁) * star r)
        = (r * r) * ∑ y : ↥J → ZMod p, ∑ x₁ : ↥Jᶜ → ZMod p, ∑ x₂ : ↥Jᶜ → ZMod p,
            star (ψ₁.ofLp ((subsystemSplit (ZMod p) J).symm (x₁, y))) *
              ((φ u₁ : EuclideanSpace ℂ _).ofLp x₁ *
                star ((φ u₂ : EuclideanSpace ℂ _).ofLp x₂)) *
              ψ₂.ofLp ((subsystemSplit (ZMod p) J).symm (x₂, y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hr_star]
          have hR : (r * r) * ∑ x₁ : ↥Jᶜ → ZMod p, ∑ x₂ : ↥Jᶜ → ZMod p,
              star (ψ₁.ofLp ((subsystemSplit (ZMod p) J).symm (x₁, y))) *
                ((φ u₁ : EuclideanSpace ℂ _).ofLp x₁ *
                  star ((φ u₂ : EuclideanSpace ℂ _).ofLp x₂)) *
                ψ₂.ofLp ((subsystemSplit (ZMod p) J).symm (x₂, y)) =
              ∑ x₁ : ↥Jᶜ → ZMod p, ∑ x₂ : ↥Jᶜ → ZMod p,
                (r * r) * (star (ψ₁.ofLp ((subsystemSplit (ZMod p) J).symm (x₁, y))) *
                  ((φ u₁ : EuclideanSpace ℂ _).ofLp x₁ *
                    star ((φ u₂ : EuclideanSpace ℂ _).ofLp x₂)) *
                  ψ₂.ofLp ((subsystemSplit (ZMod p) J).symm (x₂, y))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.mul_sum _ _ _
          rw [hR, Finset.mul_sum, Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
      _ = (r * r) * ∑ x₁ : ↥Jᶜ → ZMod p, ∑ y : ↥J → ZMod p,
            star (ψ₁.ofLp ((subsystemSplit (ZMod p) J).symm (x₁, y))) *
              ∑ x₂ : ↥Jᶜ → ZMod p,
                ((φ u₁ : EuclideanSpace ℂ _).ofLp x₁ *
                  star ((φ u₂ : EuclideanSpace ℂ _).ofLp x₂)) *
                  ψ₂.ofLp ((subsystemSplit (ZMod p) J).symm (x₂, y)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ by ring
  have hP_v₁ : Matrix.toEuclideanLin (stabilizerProjector S χ) (codeword E v₁) = codeword E v₁ := by
    ext x
    have hcol := congr_fun₂ (stabilizerProjector_mul_encoder hE) x v₁
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcol
  have hP_v₂ : Matrix.toEuclideanLin (stabilizerProjector S χ) (codeword E v₂) = codeword E v₂ := by
    ext x
    have hcol := congr_fun₂ (stabilizerProjector_mul_encoder hE) x v₂
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcol
  have hsand_eq :
      @inner ℂ _ _ (codeword E v₁) (Matrix.toEuclideanLin K (codeword E v₂)) =
        @inner ℂ _ _ (codeword E v₁)
          (Matrix.toEuclideanLin (stabilizerProjector S χ * K * stabilizerProjector S χ)
            (codeword E v₂)) := by
    calc @inner ℂ _ _ (codeword E v₁) (Matrix.toEuclideanLin K (codeword E v₂))
        = @inner ℂ _ _ (Matrix.toEuclideanLin (stabilizerProjector S χ) (codeword E v₁))
            (Matrix.toEuclideanLin K
              (Matrix.toEuclideanLin (stabilizerProjector S χ) (codeword E v₂))) := by
          rw [hP_v₁, hP_v₂]
      _ = @inner ℂ _ _ (codeword E v₁)
            (Matrix.toEuclideanLin (stabilizerProjector S χ)
              (Matrix.toEuclideanLin K
                (Matrix.toEuclideanLin (stabilizerProjector S χ) (codeword E v₂)))) := by
          rw [toEuclideanLin_conjTranspose_inner, (stabilizerProjector_isHermitian hχ).eq]
      _ = _ := by
          congr 1
          ext x
          simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hinner_K, hsand_eq]
  have hsand := stabilizerProjector_sandwich_ketBra_kronecker_one hS hχ hqual φ u₂ u₁
  change stabilizerProjector S χ * K * stabilizerProjector S χ = _ at hsand
  rw [hsand]
  have hp_ne : ((p ^ ℓ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have horth_code := (orthonormal_iff_ite.mp (orthonormal_codeword hE)) v₁ v₂
  by_cases hu : u₁ = u₂
  · subst hu
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    rw [map_smul, LinearMap.smul_apply, hP_v₂, inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul, horth_code]
  · have hne : u₂ ≠ u₁ := fun h ↦ hu h.symm
    simp only [hne, ↓reduceIte, Prod.mk.injEq, hu, false_and, map_zero, LinearMap.zero_apply,
      inner_zero_right, mul_zero]

private lemma pauliMat_embed_mulVec {S : Subgroup (pauliGroup p ω hω ι)}
    {J : Finset ι} (h : restrictedStabilizer S J) (ψ : EuclideanSpace ℂ (ι → ZMod p))
    (x : ↥Jᶜ → ZMod p) (y : ↥J → ZMod p) :
    (Matrix.toEuclideanLin (pauliMat (pauliEmbedSet hω J h.1)) ψ).ofLp
        ((subsystemSplit (ZMod p) J).symm (x, y)) =
      ∑ y' : ↥J → ZMod p,
        pauliMat h.1 y y' * ψ.ofLp ((subsystemSplit (ZMod p) J).symm (x, y')) := by
  obtain ⟨i, hi⟩ := eq_pauliGroupElem_pauliToSymplectic hω h.1
  have hmat : pauliMat h.1 = ω ^ i.val • pauliWord p ω
      (pauliToSymplectic hω h.1).1 (pauliToSymplectic hω h.1).2 := by
    simpa using congrArg pauliMat hi
  have hg_mat : pauliMat (pauliEmbedSet hω J h.1) =
      ω ^ i.val • liftBipartiteMatrix J
        ((1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ
          pauliWord p ω (pauliToSymplectic hω h.1).1 (pauliToSymplectic hω h.1).2) := by
    rw [liftBipartiteMatrix_pauliWord_one_kronecker]
    have hext := congrArg (pauliEmbedSet hω J) hi
    rw [pauliEmbedSet_apply_pauliGroupElem] at hext
    have hm := congrArg pauliMat hext
    simpa using hm
  rw [hg_mat, map_smul, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hmat]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (subsystemSplit (ZMod p) J).symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun y' _ ↦ ?_
    simp [liftBipartiteMatrix_apply]
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    simp [liftBipartiteMatrix_apply, hx'.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma pauliMat_embedCompl_mulVec {S : Subgroup (pauliGroup p ω hω ι)}
    {J : Finset ι} (g₀ : shortenedStabilizer S J) (ψ : EuclideanSpace ℂ (ι → ZMod p))
    (x : ↥Jᶜ → ZMod p) (y : ↥J → ZMod p) :
    (Matrix.toEuclideanLin (pauliMat (pauliEmbedSet hω Jᶜ g₀.1)) ψ).ofLp
        ((subsystemSplit (ZMod p) J).symm (x, y)) =
      ∑ x' : ↥Jᶜ → ZMod p,
        pauliMat g₀.1 x x' * ψ.ofLp ((subsystemSplit (ZMod p) J).symm (x', y)) := by
  obtain ⟨i, hi⟩ := eq_pauliGroupElem_pauliToSymplectic hω g₀.1
  have hmat : pauliMat g₀.1 = ω ^ i.val • pauliWord p ω
      (pauliToSymplectic hω g₀.1).1 (pauliToSymplectic hω g₀.1).2 := by
    simpa using congrArg pauliMat hi
  have hg_mat : pauliMat (pauliEmbedSet hω Jᶜ g₀.1) =
      ω ^ i.val • liftBipartiteMatrix J
        (pauliWord p ω (pauliToSymplectic hω g₀.1).1 (pauliToSymplectic hω g₀.1).2 ⊗ₖ
          (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) := by
    rw [liftBipartiteMatrix_pauliWord_kronecker_one]
    have hext := congrArg (pauliEmbedSet hω Jᶜ) hi
    rw [pauliEmbedSet_apply_pauliGroupElem] at hext
    have hm := congrArg pauliMat hext
    simp only [pauliMat_pauliGroupElem] at hm
    have hfun1 :
        (fun j : ι ↦ if hj : j ∈ Jᶜ then (pauliToSymplectic hω g₀.1).1 ⟨j, hj⟩ else 0) =
          (symplecticExtend J (pauliToSymplectic hω g₀.1)).1 := by
      ext j
      by_cases hj : j ∈ Jᶜ
      · simp [hj, symplecticExtend_fst_coe J (pauliToSymplectic hω g₀.1) ⟨j, hj⟩]
      · have hjj : j ∈ J := by simpa using hj
        simp [hj, symplecticExtend_fst_of_mem J (pauliToSymplectic hω g₀.1) hjj]
    have hfun2 :
        (fun j : ι ↦ if hj : j ∈ Jᶜ then (pauliToSymplectic hω g₀.1).2 ⟨j, hj⟩ else 0) =
          (symplecticExtend J (pauliToSymplectic hω g₀.1)).2 := by
      ext j
      by_cases hj : j ∈ Jᶜ
      · simp [hj, symplecticExtend_snd_coe J (pauliToSymplectic hω g₀.1) ⟨j, hj⟩]
      · have hjj : j ∈ J := by simpa using hj
        simp [hj, symplecticExtend_snd_of_mem J (pauliToSymplectic hω g₀.1) hjj]
    rw [hfun1, hfun2] at hm
    exact hm
  rw [hg_mat, map_smul, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hmat]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (subsystemSplit (ZMod p) J).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp [liftBipartiteMatrix_apply]
  · intro y' _ hy'
    simp [liftBipartiteMatrix_apply, hy'.symm]
  · intro hy; exact absurd (Finset.mem_univ y) hy

theorem qualifiedBasisVec_mem_restricted
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) (J : Finset ι)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)))
    (u : Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
      ZMod p)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    qualifiedBasisVec E J φ (u, v) ∈
      stabilizerCodespace (restrictedStabilizer S J) (restrictedChar S χ J) := by
  rw [mem_stabilizerCodespace_iff]
  intro h
  ext y
  have heig_full : Matrix.toEuclideanLin (pauliMat (pauliEmbedSet hω J h.1)) (codeword E v) =
      (χ ⟨pauliEmbedSet hω J h.1, mem_restrictedStabilizer_iff.mp h.2⟩ : ℂ) • codeword E v :=
    (mem_stabilizerCodespace_iff.mp (codeword_mem_codespace hS hχ hE v))
      ⟨pauliEmbedSet hω J h.1, mem_restrictedStabilizer_iff.mp h.2⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, qualifiedBasisVec_apply]
  let r : ℂ := (Real.sqrt ((p : ℝ) ^
    (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J))) : ℂ)
  calc ∑ y' : ↥J → ZMod p,
        pauliMat h.1 y y' *
          (r * ∑ x : ↥Jᶜ → ZMod p,
            star ((φ u : EuclideanSpace ℂ _).ofLp x) *
              (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x, y')))
      = r * ∑ x : ↥Jᶜ → ZMod p, star ((φ u : EuclideanSpace ℂ _).ofLp x) *
          (Matrix.toEuclideanLin (pauliMat (pauliEmbedSet hω J h.1)) (codeword E v)).ofLp
            ((subsystemSplit (ZMod p) J).symm (x, y)) := by
          rw [Finset.mul_sum]
          have h1 : ∀ x : ↥Jᶜ → ZMod p,
              r * (star ((φ u : EuclideanSpace ℂ _).ofLp x) *
                (Matrix.toEuclideanLin (pauliMat (pauliEmbedSet hω J h.1)) (codeword E v)).ofLp
                  ((subsystemSplit (ZMod p) J).symm (x, y))) =
                ∑ y' : ↥J → ZMod p,
                  pauliMat h.1 y y' *
                    (r * (star ((φ u : EuclideanSpace ℂ _).ofLp x) *
                      (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x, y')))) := by
            intro x
            rw [pauliMat_embed_mulVec h (codeword E v) x y, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (restrictedChar S χ J h : ℂ) *
          (r * ∑ x : ↥Jᶜ → ZMod p,
            star ((φ u : EuclideanSpace ℂ _).ofLp x) *
              (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x, y))) := by
          have hchar : (χ ⟨pauliEmbedSet hω J h.1, mem_restrictedStabilizer_iff.mp h.2⟩ : ℂ) =
              (restrictedChar S χ J h : ℂ) :=
            (congrArg Units.val (restrictedChar_apply S χ J h)).symm
          simp_rw [heig_full, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hchar]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- The orthonormal basis `{|ϕ_J(u, v)⟩}` of `Q(S_{(s)}^{(\overline{J})})` constructing
the Lemma 2 (`Proving`) tensor-product decomposition (`arXiv.tex:190-193`). -/
noncomputable def orthonormalBasis_qualified
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) {J : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) J)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J))) :
    OrthonormalBasis
      ((Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
          ZMod p) ×
        (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p))
      ℂ (stabilizerCodespace (restrictedStabilizer S J) (restrictedChar S χ J)) := by
  classical
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
  let QJ := stabilizerCodespace (restrictedStabilizer S J) (restrictedChar S χ J)
  let κ := (Fin ℓ → ZMod p) × (Fin k → ZMod p)
  let v : κ → QJ := fun uv ↦
    ⟨qualifiedBasisVec E J φ uv, qualifiedBasisVec_mem_restricted hS hχ hE J φ uv.1 uv.2⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro uv₁ uv₂
    simpa [v] using (orthonormal_iff_ite.mp
      (orthonormal_qualifiedBasisVec hS hχ hE hqual φ)) uv₁ uv₂
  have hcard : Fintype.card κ = Module.finrank ℂ QJ := by
    rw [finrank_stabilizerCodespace_restricted hS hχ hqual]
    simp [κ, ℓ, k, ZMod.card p, pow_add]
  let b : Module.Basis κ ℂ QJ :=
    basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard
  exact b.toOrthonormalBasis (by
    change Orthonormal ℂ (⇑b)
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using hv)

@[simp]
theorem orthonormalBasis_qualified_apply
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
    (u : Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
      ZMod p)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    (orthonormalBasis_qualified hS hχ hE hqual φ (u, v) : EuclideanSpace ℂ (↥J → ZMod p)) =
      qualifiedBasisVec E J φ (u, v) := by
  classical
  dsimp only [orthonormalBasis_qualified]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Explicit decomposition of `codeword E v` over `φ` and `orthonormalBasis_qualified`
(`arXiv.tex:193`). -/
theorem hilbertSplit_codeword_eq_sum_ketTensor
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
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    hilbertSplit (ZMod p) J (codeword E v) =
      ((Real.sqrt ((p : ℝ) ^
        (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J))) :
        ℂ)⁻¹) •
        ∑ u :
          Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
            ZMod p,
          ketTensor (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
            (orthonormalBasis_qualified hS hχ hE hqual φ (u, v) :
              EuclideanSpace ℂ (↥J → ZMod p)) := by
  let ℓ := Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)
  let r : ℂ := (Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)
  have hr_ne : r ≠ 0 := by
    have hpow : 0 < (p : ℝ) ^ ℓ := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpow).ne'
  ext ⟨x, y⟩
  simp only [hilbertSplit_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, ketTensor_apply, orthonormalBasis_qualified_apply]
  let ψy : EuclideanSpace ℂ (↥Jᶜ → ZMod p) :=
    WithLp.toLp 2 fun x' ↦ (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x', y))
  have hψy_mem : ψy ∈ stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J) := by
    rw [mem_stabilizerCodespace_iff]
    intro g₀
    ext x'
    have heig := (mem_stabilizerCodespace_iff.mp (codeword_mem_codespace hS hχ hE v))
      ⟨pauliEmbedSet hω Jᶜ g₀.1, mem_shortenedStabilizer_iff.mp g₀.2⟩
    have hmul := pauliMat_embedCompl_mulVec g₀ (codeword E v) x' y
    have hchar : (χ ⟨pauliEmbedSet hω Jᶜ g₀.1, mem_shortenedStabilizer_iff.mp g₀.2⟩ : ℂ) =
        (shortenedChar S χ J g₀ : ℂ) :=
      (congrArg Units.val (shortenedChar_apply S χ J g₀)).symm
    rw [heig, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hchar] at hmul
    simpa [ψy, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hmul.symm
  have hrepr := congrArg (fun z : stabilizerCodespace (shortenedStabilizer S J)
      (shortenedChar S χ J) ↦ (z : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp x)
    (φ.sum_repr' ⟨ψy, hψy_mem⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
  have hcoeff : ∀ u : Fin ℓ → ZMod p,
      @inner ℂ _ _ (φ u : EuclideanSpace ℂ _) ψy =
        r⁻¹ * (qualifiedBasisVec E J φ (u, v)).ofLp y := fun u ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, qualifiedBasisVec_apply, ψy]
    change (∑ x', _ * _) = r⁻¹ * (r * _)
    rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [mul_comm]
  rw [← show ψy.ofLp x = (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x, y)) from rfl,
    ← hrepr]
  simp_rw [show ∀ u : Fin ℓ → ZMod p,
      @inner ℂ _ _ (φ u) ⟨ψy, hψy_mem⟩ = @inner ℂ _ _ (φ u : EuclideanSpace ℂ _) ψy from
    fun _ ↦ rfl, hcoeff]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Lemma 2 (`Proving`, `arXiv.tex:186-196`): when `J` is qualified for `S` and `{|φ(u)⟩}` is an
orthonormal basis of `Q(S_{(s)}^{(J)})`, there exists an orthonormal basis `{|ϕ_J(u, v)⟩}` of
`Q(S_{(s)}^{(\overline{J})})` such that each basis codeword decomposes as Eq. (9). -/
theorem codeword_eq_sum_tensor_of_isQualifiedSymplectic
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) {J : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) J)
    (φ : OrthonormalBasis
      (Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J))) :
    ∃ ϕ : OrthonormalBasis
        ((Fin (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) →
            ZMod p) ×
          (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p))
        ℂ (stabilizerCodespace (restrictedStabilizer S J) (restrictedChar S χ J)),
      ∀ v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p,
        hilbertSplit (ZMod p) J (codeword E v) =
          ((Real.sqrt ((p : ℝ) ^
            (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J))) :
            ℂ)⁻¹) •
            ∑ u :
              Fin (Jᶜ.card - Module.finrank (ZMod p)
                  (symplecticShorten (stabilizerCode hω S) J)) → ZMod p,
              ketTensor (φ u : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
                (ϕ (u, v) : EuclideanSpace ℂ (↥J → ZMod p)) :=
  ⟨orthonormalBasis_qualified hS hχ hE hqual φ,
    hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE hqual φ⟩

end LemmaProving

end Papers.arxiv_2502_06247
