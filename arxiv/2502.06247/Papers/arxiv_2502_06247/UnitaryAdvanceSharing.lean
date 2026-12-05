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

public import Papers.arxiv_2502_06247.SecretSharing

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import all PaperLib.InformationTheory.Coding.Hull

/-!
# Unitary-Transformation Advance Sharing for Stabilizer QSS

This module formalizes the unitary-transformation advance sharing scheme of Section 4
(`arXiv.tex:249-310`), proving under standard Lean axioms that an index set $A$ is advance
shareable if and only if $A$ is a forbidden set (`isUnitaryAdvanceShareable_iff_isForbiddenSet`),
together with the EAQECC parameter identities of Remark 1.

## Main declarations

- `Papers.arxiv_2502_06247.unitaryChannel`, `Papers.arxiv_2502_06247.appendLeftChannel`:
  unitary conjugation channels and ancillary-state preparation channels.
- `Papers.arxiv_2502_06247.unitarySplitEquiv`, `Papers.arxiv_2502_06247.sumPiEquiv`,
  `Papers.arxiv_2502_06247.unitarySplitSumEquiv`: subsystem index and register-splitting
  equivalences.
- `Papers.arxiv_2502_06247.advanceInitialState`,
  `Papers.arxiv_2502_06247.advanceInitialDensityMatrix`,
  `Papers.arxiv_2502_06247.advanceUnitary`,
  `Papers.arxiv_2502_06247.codeword_eq_unitary_advanceInitialState`: initial state
  $|\Phi_J\rangle$ (Eq. (12)), unitary transformation $U_J$, and Eq. (13).
- `Papers.arxiv_2502_06247.IsUnitaryAdvanceShareable`,
  `Papers.arxiv_2502_06247.isUnitaryAdvanceShareable_iff_isForbiddenSet`: operational
  unitary advance sharing predicate and Main Theorem ($A$ advance shareable $\iff A$ forbidden).
- `Papers.arxiv_2502_06247.symplecticHull_symplecticPuncture_eq_symplecticShorten`,
  `Papers.arxiv_2502_06247.eaqeccLogicalDim_symplecticPuncture`,
  `Papers.arxiv_2502_06247.eaqeccEbits_symplecticPuncture`,
  `Papers.arxiv_2502_06247.eaqeccEbits_symplecticPuncture_le`,
  `Papers.arxiv_2502_06247.finrank_shortened_codespace_compl`: Remark 1 EAQECC parameter
  identities for the punctured code on $A^c$.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Sections 1 and 4
  (`arXiv.tex:83-85, 249-310`):
  - Initial state $|\Phi_J\rangle$ in Eq. (12) (`arXiv.tex:280-283`): `advanceInitialState`,
    `advanceInitialDensityMatrix`, `isDensityMatrix_advanceInitialDensityMatrix`.
  - Unitary extension $U_J$ and Eq. (13) (`arXiv.tex:261-287`): `advanceUnitary`,
    `advanceUnitary_mulVec_single`, `codeword_eq_unitary_advanceInitialState`.
  - Main Theorem (`arXiv.tex:83-85, 300-306`): `IsUnitaryAdvanceShareable`,
    `isUnitaryAdvanceShareable_implies_isForbiddenSet`,
    `isForbiddenSet_implies_isUnitaryAdvanceShareable`,
    `isUnitaryAdvanceShareable_iff_isForbiddenSet`.
  - Remark 1 (`arXiv.tex:307-310`): `symplecticHull_symplecticPuncture_eq_symplecticShorten`,
    `eaqeccLogicalDim_symplecticPuncture`, `eaqeccEbits_symplecticPuncture`,
    `eaqeccEbits_symplecticPuncture_le`, `finrank_shortened_codespace_compl`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker CStarAlgebra ComplexOrder

section ChannelBuilders

/-- Quantum channel `X ↦ U * X * Uᴴ` induced by an isometry `U : Matrix β α ℂ` with
`Uᴴ * U = 1`. -/
noncomputable def unitaryChannel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (U : Matrix β α ℂ) (hU : Uᴴ * U = 1) : QuantumChannel α β :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ CStarMatrix.ofMatrix U) (by
    rw [Fintype.sum_unique]
    exact CStarMatrix.ofMatrix.symm.injective hU)

theorem unitaryChannel_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (U : Matrix β α ℂ) (hU : Uᴴ * U = 1) :
    unitaryChannel U hU =
      QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ CStarMatrix.ofMatrix U) (by
        rw [Fintype.sum_unique]
        exact CStarMatrix.ofMatrix.symm.injective hU) := by
  rfl

@[simp, grind =]
theorem unitaryChannel_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (U : Matrix β α ℂ) (hU : Uᴴ * U = 1) (X : CStarMatrix α α ℂ) :
    unitaryChannel U hU X = CStarMatrix.ofMatrix (U * CStarMatrix.ofMatrix.symm X * Uᴴ) := by
  change (∑ _ : Unit, CStarMatrix.ofMatrix U * X * (CStarMatrix.ofMatrix U).conjTranspose) = _
  rw [Fintype.sum_unique]
  rfl

theorem unitaryChannel_conjTranspose_comp {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (unitaryChannel Uᴴ (by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp hU)).comp
      (unitaryChannel U (by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp hU)) = QuantumChannel.id α := by
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [QuantumChannel.comp_apply, unitaryChannel_apply, QuantumChannel.id_apply,
    Matrix.conjTranspose_conjTranspose, CStarMatrix.ofMatrix.symm_apply_apply]
  calc CStarMatrix.ofMatrix (Uᴴ * (U * CStarMatrix.ofMatrix.symm X * Uᴴ) * U)
      = CStarMatrix.ofMatrix ((Uᴴ * U) * CStarMatrix.ofMatrix.symm X * (Uᴴ * U)) := by
        simp only [Matrix.mul_assoc]
    _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one, CStarMatrix.ofMatrix.apply_symm_apply]

theorem unitaryChannel_comp_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (unitaryChannel U (by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp hU)).comp
      (unitaryChannel Uᴴ (by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp hU)) = QuantumChannel.id α := by
  have h2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [QuantumChannel.comp_apply, unitaryChannel_apply, QuantumChannel.id_apply,
    Matrix.conjTranspose_conjTranspose, CStarMatrix.ofMatrix.symm_apply_apply]
  calc CStarMatrix.ofMatrix (U * (Uᴴ * CStarMatrix.ofMatrix.symm X * U) * Uᴴ)
      = CStarMatrix.ofMatrix ((U * Uᴴ) * CStarMatrix.ofMatrix.symm X * (U * Uᴴ)) := by
        simp only [Matrix.mul_assoc]
    _ = X := by rw [h2, Matrix.one_mul, Matrix.mul_one, CStarMatrix.ofMatrix.apply_symm_apply]

/-- Quantum channel appending a fixed density matrix `ρ` on the left (`X ↦ ρ ⊗ X`). -/
noncomputable def appendLeftChannel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix m m ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ) : QuantumChannel n (m × n) :=
  ((QuantumChannel.replace (n := Unit) ρ hρ).kronecker (QuantumChannel.id n)).comp
    (reindexChannel (Equiv.punitProd n : Unit × n ≃ n).symm)

theorem appendLeftChannel_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix m m ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ) :
    appendLeftChannel ρ hρ =
      ((QuantumChannel.replace (n := Unit) ρ hρ).kronecker (QuantumChannel.id n)).comp
        (reindexChannel (Equiv.punitProd n : Unit × n ≃ n).symm) := by
  rfl

@[simp, grind =]
theorem appendLeftChannel_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix m m ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ) (X : CStarMatrix n n ℂ) :
    appendLeftChannel ρ hρ X =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρ ⊗ₖ CStarMatrix.ofMatrix.symm X) := by
  have hsub :
      (CStarMatrix.ofMatrix.symm X).submatrix
          (Equiv.punitProd n : Unit × n ≃ n) (Equiv.punitProd n : Unit × n ≃ n) =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm X := by
    ext ⟨_, i⟩ ⟨_, j⟩
    simp
  rw [appendLeftChannel_def, QuantumChannel.comp_apply, reindexChannel_apply,
    Equiv.symm_symm, hsub, QuantumChannel.kronecker_ofMatrix_kronecker,
    QuantumChannel.replace_apply, QuantumChannel.id_apply]
  have htr : CStarMatrix.trace (CStarMatrix.ofMatrix (1 : Matrix Unit Unit ℂ)) = 1 := by
    simp
  rw [htr, one_smul, CStarMatrix.ofMatrix.apply_symm_apply]

theorem partialTraceLeft_comp_appendLeftChannel {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (ρ : CStarMatrix m m ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (QuantumChannel.partialTraceLeft m n).comp (appendLeftChannel ρ hρ) = QuantumChannel.id n := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [QuantumChannel.comp_apply, appendLeftChannel_apply, QuantumChannel.partialTraceLeft_apply,
    CStarMatrix.partialTraceLeftCP_ofMatrix_kronecker, QuantumChannel.id_apply]
  have htr : (CStarMatrix.ofMatrix.symm ρ).trace = 1 := hρ.trace_eq_one
  rw [htr, one_smul, CStarMatrix.ofMatrix.apply_symm_apply]

end ChannelBuilders

section RegisterEquivs

/-- Equivalence splitting `↥Aᶜ` into `|Aᶜ| - k` ancilla qudits and `k` secret qudits. -/
noncomputable def unitarySplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) {k : ℕ} (hk : k ≤ Aᶜ.card) :
    Fin (Aᶜ.card - k) ⊕ Fin k ≃ ↥Aᶜ :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      Nat.sub_add_cancel hk])

/-- Function-space equivalence `((α → F) × (β → F)) ≃ (γ → F)` induced by `e : α ⊕ β ≃ γ`. -/
def sumPiEquiv {α β γ F : Type*} (e : α ⊕ β ≃ γ) :
    ((α → F) × (β → F)) ≃ (γ → F) :=
  (Equiv.sumArrowEquivProdArrow α β F).symm.trans (Equiv.piCongrLeft' (fun _ ↦ F) e)

theorem sumPiEquiv_def {α β γ F : Type*} (e : α ⊕ β ≃ γ) :
    sumPiEquiv (F := F) e =
      (Equiv.sumArrowEquivProdArrow α β F).symm.trans (Equiv.piCongrLeft' (fun _ ↦ F) e) := by
  rfl

@[simp]
theorem sumPiEquiv_apply_left {α β γ F : Type*} (e : α ⊕ β ≃ γ)
    (u : α → F) (v : β → F) (i : α) :
    sumPiEquiv e (u, v) (e (.inl i)) = u i := by
  simp [sumPiEquiv]

@[simp]
theorem sumPiEquiv_apply_right {α β γ F : Type*} (e : α ⊕ β ≃ γ)
    (u : α → F) (v : β → F) (j : β) :
    sumPiEquiv e (u, v) (e (.inr j)) = v j := by
  simp [sumPiEquiv]

@[simp]
theorem sumPiEquiv_symm_apply_fst {α β γ F : Type*} (e : α ⊕ β ≃ γ)
    (w : γ → F) (i : α) :
    ((sumPiEquiv e).symm w).1 i = w (e (.inl i)) := by
  simp [sumPiEquiv]

@[simp]
theorem sumPiEquiv_symm_apply_snd {α β γ F : Type*} (e : α ⊕ β ≃ γ)
    (w : γ → F) (j : β) :
    ((sumPiEquiv e).symm w).2 j = w (e (.inr j)) := by
  simp [sumPiEquiv]

/-- Equivalence splitting `Fin (Aᶜ.card - k)` into `Fin ℓ` and `Fin (Aᶜ.card - k - ℓ)`. -/
def unitarySplitSumEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) {ℓ k : ℕ} (hℓk : ℓ + k ≤ Aᶜ.card) :
    Fin ℓ ⊕ Fin (Aᶜ.card - k - ℓ) ≃ Fin (Aᶜ.card - k) :=
  finSumFinEquiv.trans (finCongr (by omega))

end RegisterEquivs

section InitialStateAndUnitary

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

private def complComplEquiv (A : Finset ι) : ↥A ≃ ↥Aᶜᶜ where
  toFun j := ⟨j.1, by simp [j.2]⟩
  invFun j := ⟨j.1, by simpa using j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Initial state `|Φ_J⟩` of Eq. (12) (`arXiv.tex:282`) on `(↥A → ZMod p) × (Fin (Aᶜ.card - k)
→ ZMod p)` built from an orthonormal basis `φ` of `Q(S_{(s)}^{(Aᶜ)})`. -/
noncomputable def advanceInitialState
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    EuclideanSpace ℂ
      ((↥A → ZMod p) ×
        (Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) →
          ZMod p)) :=
  let ℓ := Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)
  let eA : (↥A → ZMod p) ≃ (↥Aᶜᶜ → ZMod p) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod p) (complComplEquiv A)
  let eSum := sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk)
  ((Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)⁻¹) •
    ∑ u : Fin ℓ → ZMod p,
      ketTensor
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eA.symm
          (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)))
        (EuclideanSpace.single (eSum (u, 0)) (1 : ℂ))

theorem advanceInitialState_def
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    advanceInitialState A hℓk φ =
      let ℓ := Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)
      let eA : (↥A → ZMod p) ≃ (↥Aᶜᶜ → ZMod p) :=
        Equiv.piCongrLeft' (fun _ ↦ ZMod p)
          { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
            invFun := fun j ↦ ⟨j.1, by simpa using j.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      let eSum := sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk)
      ((Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)⁻¹) •
        ∑ u : Fin ℓ → ZMod p,
          ketTensor
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eA.symm
              (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)))
            (EuclideanSpace.single (eSum (u, 0)) (1 : ℂ)) := by
  rfl

@[simp, grind =]
theorem advanceInitialState_apply
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ)))
    (x : ↥A → ZMod p)
    (z : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) →
      ZMod p) :
    (advanceInitialState A hℓk φ).ofLp (x, z) =
      let eSum := sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk)
      if (eSum.symm z).2 = 0 then
        ((Real.sqrt ((p : ℝ) ^ (Aᶜᶜ.card -
          Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ))) : ℂ)⁻¹) *
          (φ (eSum.symm z).1 : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp
            (fun j : ↥Aᶜᶜ ↦ x ⟨j.1, by simpa using j.2⟩)
      else 0 := by
  let ℓ := Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)
  let eSum := sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk)
  rw [advanceInitialState_def]
  dsimp only
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ketTensor_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hsingle : ∀ u : Fin ℓ → ZMod p,
      (EuclideanSpace.single
          (sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk) (u, 0)) (1 : ℂ)).ofLp z =
        if (eSum.symm z).1 = u ∧ (eSum.symm z).2 = 0 then 1 else 0 := fun u ↦ by
    have hs :
        (EuclideanSpace.single
            (sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk) (u, 0)) (1 : ℂ)).ofLp z =
          if z = eSum (u, 0) then 1 else 0 := by
      simp [eSum]
    rw [hs]
    have heqv : (z = eSum (u, 0)) ↔ ((eSum.symm z).1 = u ∧ (eSum.symm z).2 = 0) := by
      rw [← eSum.symm_apply_eq, Prod.ext_iff]
    by_cases h : z = eSum (u, 0)
    · simp [h]
    · have h' : ¬ ((eSum.symm z).1 = u ∧ (eSum.symm z).2 = 0) := fun hp ↦ h (heqv.mpr hp)
      simp [h, h']
  simp_rw [hsingle]
  by_cases hz : (eSum.symm z).2 = 0
  · dsimp only [eSum] at hz
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    rw [Finset.sum_eq_single (eSum.symm z).1]
    · simp [Equiv.piCongrLeft', eSum, hz]
    · intro u _ hu; simp [hu.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · dsimp only [eSum] at hz
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    simp [hz, eSum]

/-- Density matrix `|Φ_J⟩⟨Φ_J|` corresponding to `advanceInitialState`. -/
noncomputable def advanceInitialDensityMatrix
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    CStarMatrix
      ((↥A → ZMod p) ×
        (Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) →
          ZMod p))
      ((↥A → ZMod p) ×
        (Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) →
          ZMod p)) ℂ :=
  CStarMatrix.pureState (advanceInitialState A hℓk φ).ofLp

theorem advanceInitialDensityMatrix_def
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    advanceInitialDensityMatrix A hℓk φ =
      CStarMatrix.pureState (advanceInitialState A hℓk φ).ofLp := by
  rfl

theorem isDensityMatrix_advanceInitialDensityMatrix
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    CStarMatrix.IsDensityMatrix (advanceInitialDensityMatrix A hℓk φ) := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  let ℓ := Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)
  let m' := Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) - ℓ
  let eA : (↥A → ZMod p) ≃ (↥Aᶜᶜ → ZMod p) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod p) (complComplEquiv A)
  have heA_fun (x : ↥A → ZMod p) :
      (fun j : ↥Aᶜᶜ ↦ x ⟨j.1, by simpa using j.2⟩) = eA x := by
    ext j
    simp [eA, Equiv.piCongrLeft', complComplEquiv]
  let eSum := sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk)
  let r : ℂ := (Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)
  have hr_star : star r = r := by rw [Complex.star_def, Complex.conj_ofReal]
  have hr_sq : r⁻¹ * star r⁻¹ = ((p ^ ℓ : ℕ) : ℂ)⁻¹ := by
    have hpow : 0 ≤ (p : ℝ) ^ ℓ := pow_nonneg (Nat.cast_nonneg _) _
    have hsq : r * r = ((p ^ ℓ : ℕ) : ℂ) := by
      dsimp only [r]; exact_mod_cast Real.mul_self_sqrt hpow
    rw [star_inv₀, hr_star, ← mul_inv, hsq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsum_z :
      (∑ z, ∑ x, (advanceInitialState A hℓk φ).ofLp (x, z) *
          star ((advanceInitialState A hℓk φ).ofLp (x, z))) =
        ∑ uz : (Fin ℓ → ZMod p) × (Fin m' → ZMod p), ∑ x : ↥A → ZMod p,
          (if uz.2 = 0 then
            (r⁻¹ * (φ uz.1 : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp (eA x)) *
              star (r⁻¹ * (φ uz.1 : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp (eA x))
          else 0) := by
    refine Fintype.sum_equiv eSum.symm _ _ fun z ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [advanceInitialState_apply]
    by_cases hz : (eSum.symm z).2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
      dsimp only [eSum] at hz
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, heA_fun]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      dsimp only [eSum] at hz
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, star_zero, mul_zero]
  rw [hsum_z, Fintype.sum_prod_type]
  have hzero_z : ∀ u : Fin ℓ → ZMod p,
      (∑ z₀ : Fin m' → ZMod p, ∑ x : ↥A → ZMod p,
          (if z₀ = 0 then
            (r⁻¹ * (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp (eA x)) *
              star (r⁻¹ * (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp (eA x))
          else 0)) =
        ((p ^ ℓ : ℕ) : ℂ)⁻¹ := fun u ↦ by
    rw [Finset.sum_eq_single (0 : Fin m' → ZMod p)]
    · simp only [↓reduceIte, star_mul]
      have hterm : ∑ x : ↥A → ZMod p,
          (r⁻¹ * (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp (eA x)) *
            (star ((φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)).ofLp (eA x)) * star r⁻¹) =
          (r⁻¹ * star r⁻¹) *
            @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p))
              (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
        rw [← Fintype.sum_equiv eA _ _ fun _ ↦ rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      have h1 : @inner ℂ _ _ (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p))
          (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)) = 1 :=
        ((orthonormal_iff_ite.mp φ.orthonormal) u u).trans
          (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
      rw [hterm, h1, hr_sq, mul_one]
    · intro z₀ _ hz₀; simp [hz₀]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [hzero_z]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card p, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
  have hp_ne : ((p ^ ℓ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact mul_inv_cancel₀ hp_ne

private noncomputable def advanceRegisterEquiv
    {S : Subgroup (pauliGroup p ω hω ι)}
    (A : Finset ι)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
      Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ) :
    ((Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
          ZMod p) ×
        (Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) -
          (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ))) →
          ZMod p)) ×
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ≃
      (↥Aᶜ → ZMod p) :=
  (Equiv.prodCongr (sumPiEquiv (unitarySplitSumEquiv A hℓk)) (Equiv.refl _)).trans
    (sumPiEquiv e)

private lemma exists_advanceUnitaryBasis
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) (A : Finset ι)
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
      Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    ∃ b : OrthonormalBasis (↥Aᶜ → ZMod p) ℂ (EuclideanSpace ℂ (↥Aᶜ → ZMod p)),
      ∀ y : ↥Aᶜ → ZMod p,
        (advanceRegisterEquiv A hℓk e |>.symm y).1.2 = 0 →
          b y =
            (orthonormalBasis_qualified hS hχ hE hqual φ
              ((advanceRegisterEquiv A hℓk e |>.symm y).1.1,
               (advanceRegisterEquiv A hℓk e |>.symm y).2) :
              EuclideanSpace ℂ (↥Aᶜ → ZMod p)) := by
  let eFull := advanceRegisterEquiv A hℓk e
  let ϕ := orthonormalBasis_qualified hS hχ hE hqual φ
  let s : Set (↥Aᶜ → ZMod p) := {y | (eFull.symm y).1.2 = 0}
  let target : (↥Aᶜ → ZMod p) → EuclideanSpace ℂ (↥Aᶜ → ZMod p) := fun y ↦
    (ϕ ((eFull.symm y).1.1, (eFull.symm y).2) : EuclideanSpace ℂ (↥Aᶜ → ZMod p))
  have horth : Orthonormal ℂ (s.domRestrict target) := by
    rw [orthonormal_iff_ite]
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    change @inner ℂ _ _ (ϕ ((eFull.symm y₁).1.1, (eFull.symm y₁).2))
        (ϕ ((eFull.symm y₂).1.1, (eFull.symm y₂).2)) =
      if (⟨y₁, hy₁⟩ : s) = ⟨y₂, hy₂⟩ then 1 else 0
    have hinner := (orthonormal_iff_ite.mp ϕ.orthonormal)
      ((eFull.symm y₁).1.1, (eFull.symm y₁).2) ((eFull.symm y₂).1.1, (eFull.symm y₂).2)
    rw [hinner]
    have heqv : ((eFull.symm y₁).1.1, (eFull.symm y₁).2) =
        ((eFull.symm y₂).1.1, (eFull.symm y₂).2) ↔ (⟨y₁, hy₁⟩ : s) = ⟨y₂, hy₂⟩ := by
      constructor
      · intro h
        exact Subtype.ext (eFull.symm.injective
          (Prod.ext (Prod.ext (Prod.ext_iff.mp h).1 (hy₁.trans hy₂.symm)) (Prod.ext_iff.mp h).2))
      · intro h
        have hy12 : eFull.symm y₁ = eFull.symm y₂ := congrArg (fun z : s ↦ eFull.symm z.1) h
        exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp hy12).1).1 (Prod.ext_iff.mp hy12).2
    by_cases h : (⟨y₁, hy₁⟩ : s) = ⟨y₂, hy₂⟩
    · simp [heqv.mpr h, h]
    · simp [mt heqv.mp h, h]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (↥Aᶜ → ZMod p)) =
      Fintype.card (↥Aᶜ → ZMod p) := by
    simp
  exact Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth

/-- Unitary matrix `U_J ∈ Matrix.unitaryGroup (↥Aᶜ → ZMod p) ℂ` extending
`|u_ℓ⟩|0⟩^{⊗ |J|-k-ℓ}|v_k⟩ ↦ |ϕ_J(u_ℓ, v_k)⟩` (`arXiv.tex:261-265`). -/
noncomputable def advanceUnitary
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) (A : Finset ι)
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
      Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    Matrix (↥Aᶜ → ZMod p) (↥Aᶜ → ZMod p) ℂ :=
  let b := Classical.choose (exists_advanceUnitaryBasis hS hχ hE A hqual hℓk e φ)
  Matrix.of fun x y ↦ (b y).ofLp x

theorem advanceUnitary_mem_unitaryGroup
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) (A : Finset ι)
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
      Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ))) :
    advanceUnitary hS hχ hE A hqual hℓk e φ ∈ Matrix.unitaryGroup (↥Aᶜ → ZMod p) ℂ := by
  let b := Classical.choose (exists_advanceUnitaryBasis hS hχ hE A hqual hℓk e φ)
  rw [Matrix.mem_unitaryGroup_iff']
  ext y₁ y₂
  have horth := (orthonormal_iff_ite.mp b.orthonormal) y₁ y₂
  simpa [advanceUnitary, b, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm] using horth

theorem advanceUnitary_mulVec_single
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) (A : Finset ι)
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
      Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ)))
    (u : Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
      ZMod p)
    (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) :
    advanceUnitary hS hχ hE A hqual hℓk e φ *ᵥ
        Pi.single (sumPiEquiv e (sumPiEquiv (unitarySplitSumEquiv A hℓk) (u, 0), v)) (1 : ℂ) =
      (orthonormalBasis_qualified hS hχ hE hqual φ (u, v) :
        EuclideanSpace ℂ (↥Aᶜ → ZMod p)).ofLp := by
  let b := Classical.choose (exists_advanceUnitaryBasis hS hχ hE A hqual hℓk e φ)
  have hb := Classical.choose_spec (exists_advanceUnitaryBasis hS hχ hE A hqual hℓk e φ)
  let y := advanceRegisterEquiv A hℓk e ((u, 0), v)
  have hy_eq : (advanceRegisterEquiv A hℓk e).symm y = ((u, 0), v) :=
    Equiv.symm_apply_apply _ _
  have hby : b y =
      (orthonormalBasis_qualified hS hχ hE hqual φ (u, v) : EuclideanSpace ℂ (↥Aᶜ → ZMod p)) := by
    have h0 := hb y (by rw [hy_eq])
    rw [hy_eq] at h0
    exact h0
  have hy' : sumPiEquiv e (sumPiEquiv (unitarySplitSumEquiv A hℓk) (u, 0), v) = y := rfl
  rw [hy', Matrix.mulVec_single_one]
  ext x
  change (b y).ofLp x = _
  rw [hby]

private lemma toEuclideanLin_single_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : n) :
    Matrix.toEuclideanLin A (EuclideanSpace.single v (1 : ℂ)) = WithLp.toLp 2 (fun x ↦ A x v) := by
  ext x
  rw [Matrix.toLpLin_apply]
  change (A *ᵥ (EuclideanSpace.single v (1 : ℂ)).ofLp) x = A x v
  have hs : (EuclideanSpace.single v (1 : ℂ)).ofLp = Pi.single v (1 : ℂ) := by
    ext i; simp [Pi.single_apply, eq_comm]
  rw [hs, Matrix.mulVec_single_one]
  rfl

private lemma toEuclideanLin_one_eq {m : Type*} [Fintype m] [DecidableEq m]
    (u : EuclideanSpace ℂ m) :
    Matrix.toEuclideanLin (1 : Matrix m m ℂ) u = u := by
  ext a
  simp

private lemma piLpCongr_prodAssoc_ketTensor_single
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (e₀ : β × γ ≃ δ) (ξ : EuclideanSpace ℂ α) (z : β) (v : γ) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodCongr (Equiv.refl α) e₀)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc α β γ)
          (ketTensor (ketTensor ξ (EuclideanSpace.single z (1 : ℂ)))
            (EuclideanSpace.single v (1 : ℂ)))) =
      ketTensor ξ (EuclideanSpace.single (e₀ (z, v)) (1 : ℂ)) := by
  ext ⟨a, y⟩
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.coe_fn_mk,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.prodAssoc_symm_apply, ketTensor_apply, mul_assoc]
  congr 1
  change (EuclideanSpace.single z (1 : ℂ)).ofLp (e₀.symm y).1 *
      (EuclideanSpace.single v (1 : ℂ)).ofLp (e₀.symm y).2 =
    (EuclideanSpace.single (e₀ (z, v)) (1 : ℂ)).ofLp y
  by_cases hy : y = e₀ (z, v)
  · subst hy; simp
  · have hne : ¬ ((e₀.symm y).1 = z ∧ (e₀.symm y).2 = v) := by
      intro ⟨h1, h2⟩
      exact hy (e₀.symm_apply_eq.mp (Prod.ext h1 h2))
    by_cases h1 : (e₀.symm y).1 = z
    · have h2 : (e₀.symm y).2 ≠ v := fun h2 ↦ hne ⟨h1, h2⟩
      simp [hy, h2]
    · simp [hy, h1]

private lemma ketTensor_sum_left {κ m n : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ketTensor (∑ u ∈ s, f u) v = ∑ u ∈ s, ketTensor (f u) v := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨i, j⟩; simp [ketTensor_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ketTensor_add_left, ih]

/-- Eq. (13) (`arXiv.tex:286`): encoding any secret `ψ` in `Q(S, χ)` equals applying
`I_A ⊗ U_J` to `|Φ_J⟩ ⊗ |ψ⟩`. -/
theorem codeword_eq_unitary_advanceInitialState
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ)
    {E : Matrix (ι → ZMod p)
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ}
    (hE : IsStabilizerEncoder S χ E) (A : Finset ι)
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ)
    (hℓk : (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) +
      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≤ Aᶜ.card)
    (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
      Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
    (φ : OrthonormalBasis
      (Fin (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) →
        ZMod p)
      ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ)))
    (ψ : EuclideanSpace ℂ
      (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))
        (Matrix.toEuclideanLin E ψ) =
      Matrix.toEuclideanLin
        ((1 : Matrix (↥A → ZMod p) (↥A → ZMod p) ℂ) ⊗ₖ
          advanceUnitary hS hχ hE A hqual hℓk e φ)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (Equiv.prodCongr (Equiv.refl (↥A → ZMod p)) (sumPiEquiv e))
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _)
            (ketTensor (advanceInitialState A hℓk φ) ψ))) := by
  let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
  let ℓ := Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)
  let eA : (↥A → ZMod p) ≃ (↥Aᶜᶜ → ZMod p) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod p) (complComplEquiv A)
  let eSum := sumPiEquiv (F := ZMod p) (unitarySplitSumEquiv A hℓk)
  let U := advanceUnitary hS hχ hE A hqual hℓk e φ
  let ϕ := orthonormalBasis_qualified hS hχ hE hqual φ
  have hsingle (v : Fin k → ZMod p) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))
          (Matrix.toEuclideanLin E (EuclideanSpace.single v (1 : ℂ))) =
        Matrix.toEuclideanLin ((1 : Matrix (↥A → ZMod p) (↥A → ZMod p) ℂ) ⊗ₖ U)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (Equiv.prodCongr (Equiv.refl (↥A → ZMod p)) (sumPiEquiv e))
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _)
              (ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v (1 : ℂ))))) := by
    have hE_single : Matrix.toEuclideanLin E (EuclideanSpace.single v (1 : ℂ)) = codeword E v := by
      rw [toEuclideanLin_single_eq]
      ext x
      rw [codeword_apply]
    have hU_single (u : Fin ℓ → ZMod p) :
        Matrix.toEuclideanLin U (EuclideanSpace.single (sumPiEquiv e (eSum (u, 0), v)) (1 : ℂ)) =
          (ϕ (u, v) : EuclideanSpace ℂ (↥Aᶜ → ZMod p)) := by
      rw [toEuclideanLin_single_eq]
      ext y
      have hcol := congrFun (advanceUnitary_mulVec_single hS hχ hE A hqual hℓk e φ u v) y
      rw [Matrix.mulVec_single_one] at hcol
      exact hcol
    have hlin_ket :
        ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v (1 : ℂ)) =
          ((Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)⁻¹) •
            ∑ u : Fin ℓ → ZMod p,
              ketTensor
                (ketTensor
                  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eA.symm
                    (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)))
                  (EuclideanSpace.single (eSum (u, 0)) (1 : ℂ)))
                (EuclideanSpace.single v (1 : ℂ)) := by
      rw [advanceInitialState, ketTensor_smul_left, ketTensor_sum_left]
    have hRHS_expand :
        Matrix.toEuclideanLin ((1 : Matrix (↥A → ZMod p) (↥A → ZMod p) ℂ) ⊗ₖ U)
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (Equiv.prodCongr (Equiv.refl (↥A → ZMod p)) (sumPiEquiv e))
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _)
                (ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v (1 : ℂ))))) =
          ((Real.sqrt ((p : ℝ) ^ ℓ) : ℂ)⁻¹) •
            ∑ u : Fin ℓ → ZMod p,
              ketTensor
                (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eA.symm
                  (φ u : EuclideanSpace ℂ (↥Aᶜᶜ → ZMod p)))
                (ϕ (u, v) : EuclideanSpace ℂ (↥Aᶜ → ZMod p)) := by
      rw [hlin_ket, map_smul, map_smul, map_smul, map_sum, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [piLpCongr_prodAssoc_ketTensor_single (sumPiEquiv e), toEuclideanLin_kronecker_ketTensor,
        toEuclideanLin_one_eq, hU_single u]
    rw [hE_single, hRHS_expand]
    have hsp := hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE hqual φ v
    ext ⟨a, y⟩
    have hsub : (subsystemSplit (ZMod p) A).symm (y, a) =
        (subsystemSplit (ZMod p) Aᶜ).symm (eA a, y) := by
      ext i
      by_cases hi : i ∈ A
      · have hic : i ∈ Aᶜᶜ := by simp [hi]
        simp [hi, eA, Equiv.piCongrLeft', complComplEquiv]
      · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
        simp [hi, hic]
    have hc := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (eA a, y)) hsp
    simp only [hilbertSplit_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ketTensor_apply] at hc
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ketTensor_apply]
    change (codeword E v).ofLp ((subsystemSplit (ZMod p) A).symm (y, a)) = _
    rw [hsub, hc]
    rfl
  have hdecomp : ψ = ∑ v : Fin k → ZMod p, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
    ext v'
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v']
    · simp
    · intro v _ hv; simp [hv.symm]
    · intro hv; exact absurd (Finset.mem_univ v') hv
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  have hket_sum :
      ketTensor (advanceInitialState A hℓk φ)
          (∑ v : Fin k → ZMod p, ψ.ofLp v • EuclideanSpace.single v (1 : ℂ)) =
        ∑ v : Fin k → ZMod p,
          ψ.ofLp v • ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v (1 : ℂ)) := by
    ext ⟨p₀, v'⟩
    simp only [ketTensor_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hket_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, map_smul, hsingle v]

end InitialStateAndUnitary

section MainTheorem

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- An index set `A : Finset ι` is *unitarily advance shareable* for stabilizer `(S, χ)` if the
dealer can prepare an initial state `ρ_init` on `↥A × Fin (|Aᶜ| - k)`, distribute the `↥A`
qudits in advance, and for every stabilizer encoder realize the encoding via a unitary `U` on
`↥Aᶜ` (`arXiv.tex:280-299`). -/
def IsUnitaryAdvanceShareable (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (A : Finset ι) : Prop :=
  IsStabilizer S ∧ IsCompatibleChar S χ ∧
    ∃ (_ : Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S) ≤ Aᶜ.card)
      (e : Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
        Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
      (ρ_init : CStarMatrix
        ((↥A → ZMod p) ×
          (Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) →
            ZMod p))
        ((↥A → ZMod p) ×
          (Fin (Aᶜ.card - (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) →
            ZMod p)) ℂ)
      (_ : CStarMatrix.IsDensityMatrix ρ_init),
      ∀ (E : Matrix (ι → ZMod p)
          (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
        IsStabilizerEncoder S χ E →
          ∃ (U : Matrix (↥Aᶜ → ZMod p) (↥Aᶜ → ZMod p) ℂ)
            (hU : U ∈ Matrix.unitaryGroup (↥Aᶜ → ZMod p) ℂ),
            ∀ hE : IsStabilizerEncoder S χ E, ∀ hρ : CStarMatrix.IsDensityMatrix ρ_init,
              ((QuantumChannel.id (↥A → ZMod p)).kronecker
                  ((unitaryChannel U (by
                    simpa [Matrix.star_eq_conjTranspose] using
                      Matrix.mem_unitaryGroup_iff'.mp hU)).comp
                    (reindexChannel (sumPiEquiv e)))).comp
                ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
                  (appendLeftChannel ρ_init hρ)) =
              (reindexChannel ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))).comp
                (stabilizerEncoderChannel E hE)

theorem isUnitaryAdvanceShareable_def (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (A : Finset ι) :
    IsUnitaryAdvanceShareable S χ A ↔
      IsStabilizer S ∧ IsCompatibleChar S χ ∧
        ∃ (_ : Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S) ≤ Aᶜ.card)
          (e : Fin (Aᶜ.card - (Fintype.card ι -
              Module.finrank (ZMod p) (stabilizerCode hω S))) ⊕
            Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) ≃ ↥Aᶜ)
          (ρ_init : CStarMatrix
            ((↥A → ZMod p) ×
              (Fin (Aᶜ.card - (Fintype.card ι -
                Module.finrank (ZMod p) (stabilizerCode hω S))) → ZMod p))
            ((↥A → ZMod p) ×
              (Fin (Aᶜ.card - (Fintype.card ι -
                Module.finrank (ZMod p) (stabilizerCode hω S))) → ZMod p)) ℂ)
          (_ : CStarMatrix.IsDensityMatrix ρ_init),
          ∀ (E : Matrix (ι → ZMod p)
              (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
            IsStabilizerEncoder S χ E →
              ∃ (U : Matrix (↥Aᶜ → ZMod p) (↥Aᶜ → ZMod p) ℂ)
                (hU : U ∈ Matrix.unitaryGroup (↥Aᶜ → ZMod p) ℂ),
                ∀ hE : IsStabilizerEncoder S χ E, ∀ hρ : CStarMatrix.IsDensityMatrix ρ_init,
                  ((QuantumChannel.id (↥A → ZMod p)).kronecker
                      ((unitaryChannel U (by
                        simpa [Matrix.star_eq_conjTranspose] using
                          Matrix.mem_unitaryGroup_iff'.mp hU)).comp
                        (reindexChannel (sumPiEquiv e)))).comp
                    ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
                      (appendLeftChannel ρ_init hρ)) =
                  (reindexChannel ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))).comp
                    (stabilizerEncoderChannel E hE) :=
  Iff.rfl

private lemma qchannel_comp_assoc {n₁ n₂ n₃ n₄ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [Fintype n₄] (Ψ : QuantumChannel n₃ n₄)
    (Φ : QuantumChannel n₂ n₃) (Λ : QuantumChannel n₁ n₂) :
    (Ψ.comp Φ).comp Λ = Ψ.comp (Φ.comp Λ) :=
  QuantumChannel.ext fun _ ↦ rfl

private lemma qchannel_id_comp {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Φ : QuantumChannel n₁ n₂) : (QuantumChannel.id n₂).comp Φ = Φ :=
  QuantumChannel.ext fun _ ↦ rfl

private lemma partialTraceLeft_comp_reindex_split_comm (A : Finset ι) :
    (QuantumChannel.partialTraceLeft (↥A → ZMod p) (↥Aᶜ → ZMod p)).comp
        (reindexChannel ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))) =
      marginalJChannel Aᶜ := by
  let eA : (↥A → ZMod p) ≃ (↥Aᶜᶜ → ZMod p) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod p) (complComplEquiv A)
  refine QuantumChannel.ext fun X ↦ ?_
  rw [QuantumChannel.comp_apply, QuantumChannel.partialTraceLeft_apply, reindexChannel_apply,
    marginalJChannel_apply]
  apply congrArg CStarMatrix.ofMatrix
  ext x₁ x₂
  simp only [CStarMatrix.ofMatrix_apply, Matrix.partialTraceLeft_apply, Matrix.submatrix_apply,
    CStarMatrix.ofMatrix_symm_apply]
  refine Fintype.sum_equiv eA _ _ fun a ↦ ?_
  have h1 : ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _)).symm (a, x₁) =
      (subsystemSplit (ZMod p) Aᶜ).symm (eA a, x₁) := by
    ext i
    by_cases hi : i ∈ A
    · have hic : i ∈ Aᶜᶜ := by simp [hi]
      simp [hi, eA, Equiv.piCongrLeft', complComplEquiv]
    · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      simp [hi, hic]
  have h2 : ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _)).symm (a, x₂) =
      (subsystemSplit (ZMod p) Aᶜ).symm (eA a, x₂) := by
    ext i
    by_cases hi : i ∈ A
    · have hic : i ∈ Aᶜᶜ := by simp [hi]
      simp [hi, eA, Equiv.piCongrLeft', complComplEquiv]
    · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      simp [hi, hic]
  rw [h1, h2]

private lemma partialTraceLeft_comp_partialTraceLeft_comp_prodAssoc
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    (QuantumChannel.partialTraceLeft β γ).comp
        ((QuantumChannel.partialTraceLeft α (β × γ)).comp
          (reindexChannel (Equiv.prodAssoc α β γ))) =
      QuantumChannel.partialTraceLeft (α × β) γ := by
  refine QuantumChannel.ext fun X ↦ ?_
  ext c₁ c₂
  simp only [QuantumChannel.comp_apply, QuantumChannel.partialTraceLeft_apply,
    CStarMatrix.partialTraceLeftCP_apply, reindexChannel_apply, CStarMatrix.ofMatrix_apply,
    Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply, Equiv.prodAssoc_symm_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- Any unitarily advance shareable set `A` is a forbidden set (`arXiv.tex:300-304`):
the complement `Aᶜ` can reconstruct the secret by applying `Uᴴ`. -/
theorem isUnitaryAdvanceShareable_implies_isForbiddenSet
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} {A : Finset ι}
    (hadv : IsUnitaryAdvanceShareable S χ A) :
    IsForbiddenSet S χ A := by
  rw [isForbiddenSet_iff_isQualifiedSet_compl, isQualifiedSet_def]
  obtain ⟨hS, hχ, _, e, ρ_init, hρ, hU_all⟩ := hadv
  refine ⟨hS, hχ, fun E hE ↦ ?_⟩
  obtain ⟨U, hU, hEq_all⟩ := hU_all E hE
  let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
  let hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let hU2 : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hU
  let Dec : QuantumChannel (↥Aᶜ → ZMod p) (Fin k → ZMod p) :=
    (QuantumChannel.partialTraceLeft (Fin (Aᶜ.card - k) → ZMod p) (Fin k → ZMod p)).comp
      ((reindexChannel (sumPiEquiv e).symm).comp (unitaryChannel Uᴴ hU2))
  refine ⟨Dec, fun hE' ↦ ?_⟩
  have hEq := hEq_all hE' hρ
  have hmarg := congrArg
    (QuantumChannel.partialTraceLeft (↥A → ZMod p) (↥Aᶜ → ZMod p)).comp hEq
  rw [← qchannel_comp_assoc, QuantumChannel.partialTraceLeft_comp_kronecker] at hmarg
  conv_rhs at hmarg =>
    rw [← qchannel_comp_assoc, partialTraceLeft_comp_reindex_split_comm]
  calc Dec.comp ((marginalJChannel Aᶜ).comp (stabilizerEncoderChannel E hE'))
      = ((QuantumChannel.partialTraceLeft (Fin (Aᶜ.card - k) → ZMod p) (Fin k → ZMod p)).comp
          ((reindexChannel (sumPiEquiv e).symm).comp (unitaryChannel Uᴴ hU2))).comp
            (((unitaryChannel U hU1).comp (reindexChannel (sumPiEquiv e))).comp
              ((QuantumChannel.partialTraceLeft (↥A → ZMod p) _).comp
                ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
                  (appendLeftChannel ρ_init hρ)))) := by
          rw [← hmarg]
          rfl
    _ = ((QuantumChannel.partialTraceLeft (Fin (Aᶜ.card - k) → ZMod p) (Fin k → ZMod p)).comp
          ((reindexChannel (sumPiEquiv e).symm).comp
            (((unitaryChannel Uᴴ hU2).comp (unitaryChannel U hU1)).comp
              (reindexChannel (sumPiEquiv e))))).comp
          ((QuantumChannel.partialTraceLeft (↥A → ZMod p) _).comp
            ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
              (appendLeftChannel ρ_init hρ))) := by
          simp only [qchannel_comp_assoc]
    _ = ((QuantumChannel.partialTraceLeft (Fin (Aᶜ.card - k) → ZMod p) (Fin k → ZMod p)).comp
          ((reindexChannel (sumPiEquiv e).symm).comp (reindexChannel (sumPiEquiv e)))).comp
          ((QuantumChannel.partialTraceLeft (↥A → ZMod p) _).comp
            ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
              (appendLeftChannel ρ_init hρ))) := by
          rw [unitaryChannel_conjTranspose_comp hU, qchannel_id_comp]
    _ = (QuantumChannel.partialTraceLeft (Fin (Aᶜ.card - k) → ZMod p) (Fin k → ZMod p)).comp
          ((QuantumChannel.partialTraceLeft (↥A → ZMod p) _).comp
            ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
              (appendLeftChannel ρ_init hρ))) := by
          rw [reindexChannel_comp_symm, qchannel_comp_assoc, qchannel_id_comp]
    _ = ((QuantumChannel.partialTraceLeft (Fin (Aᶜ.card - k) → ZMod p) (Fin k → ZMod p)).comp
          ((QuantumChannel.partialTraceLeft (↥A → ZMod p) _).comp
            (reindexChannel (Equiv.prodAssoc _ _ _)))).comp
          (appendLeftChannel ρ_init hρ) := by
          simp only [qchannel_comp_assoc]
    _ = (QuantumChannel.partialTraceLeft _ (Fin k → ZMod p)).comp
          (appendLeftChannel ρ_init hρ) := by
          rw [partialTraceLeft_comp_partialTraceLeft_comp_prodAssoc]
    _ = QuantumChannel.id _ := partialTraceLeft_comp_appendLeftChannel ρ_init hρ

private lemma reindexChannel_ofMatrix_ketBra {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ≃ β)
    (u₁ u₂ : EuclideanSpace ℂ α) :
    reindexChannel f (CStarMatrix.ofMatrix (ketBra u₁ u₂)) =
      CStarMatrix.ofMatrix (ketBra
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f u₁)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f u₂)) := by
  rw [reindexChannel_apply, CStarMatrix.ofMatrix.symm_apply_apply]
  apply congrArg CStarMatrix.ofMatrix
  ext b₁ b₂
  simp [ketBra_apply, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma reindexChannel_stdBasis {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ≃ β) (i j : α) :
    reindexChannel f (CStarMatrix.stdBasis i j) = CStarMatrix.stdBasis (f i) (f j) := by
  rw [reindexChannel_apply]
  ext x y
  simp only [CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.stdBasis_apply, Equiv.eq_symm_apply]

private lemma unitaryChannel_stdBasis_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (U : Matrix β α ℂ) (hU : Uᴴ * U = 1) (a b : α) (y₁ y₂ : β) :
    unitaryChannel U hU (CStarMatrix.stdBasis a b) y₁ y₂ = U y₁ a * star (U y₂ b) := by
  rw [unitaryChannel_apply, CStarMatrix.ofMatrix_apply]
  change (U * Matrix.single a b (1 : ℂ) * Uᴴ) y₁ y₂ = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  · intro c _ hc
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ ↦ ?_) _
    simp [hc.symm]
  · intro hm; exact absurd (Finset.mem_univ b) hm

private lemma id_kronecker_apply {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁]
    (Ψ : QuantumChannel n₁ n₂) (X : CStarMatrix (m × n₁) (m × n₁) ℂ)
    (a₁ a₂ : m) (y₁ y₂ : n₂) :
    ((QuantumChannel.id m).kronecker Ψ) X (a₁, y₁) (a₂, y₂) =
      ∑ i₂ : n₁, ∑ j₂ : n₁,
        X (a₁, i₂) (a₂, j₂) * Ψ (CStarMatrix.stdBasis i₂ j₂) y₁ y₂ := by
  classical
  change ((QuantumChannel.id m).kronecker Ψ).toCP X (a₁, y₁) (a₂, y₂) = _
  rw [QuantumChannel.toCP_kronecker, CompletelyPositiveMap.kronecker_def,
    CompletelyPositiveMap.kroneckerLinearMap_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hid : ((QuantumChannel.id m).toCP (CStarMatrix.stdBasis a₁ a₂)) a₁ a₂ = 1 := by
        change (QuantumChannel.id m (CStarMatrix.stdBasis a₁ a₂)) a₁ a₂ = 1
        simp
      rw [hid, mul_one]
      rfl
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
      have hid : ((QuantumChannel.id m).toCP (CStarMatrix.stdBasis a₁ j₁)) a₁ a₂ = 0 := by
        change (QuantumChannel.id m (CStarMatrix.stdBasis a₁ j₁)) a₁ a₂ = 0
        simp [hj₁]
      rw [hid, mul_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ a₂) hm
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦
      Finset.sum_eq_zero fun j₂ _ ↦ ?_
    have hid : ((QuantumChannel.id m).toCP (CStarMatrix.stdBasis i₁ j₁)) a₁ a₂ = 0 := by
      change (QuantumChannel.id m (CStarMatrix.stdBasis i₁ j₁)) a₁ a₂ = 0
      simp [hi₁]
    rw [hid, mul_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ a₁) hm

private lemma id_kronecker_unitary_comp_reindex_ketBra
    {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq m] [DecidableEq n₁] [DecidableEq n₂]
    (U : Matrix n₂ n₂ ℂ) (hU : Uᴴ * U = 1) (f : n₁ ≃ n₂)
    (u₁ u₂ : EuclideanSpace ℂ (m × n₁)) :
    ((QuantumChannel.id m).kronecker ((unitaryChannel U hU).comp (reindexChannel f)))
        (CStarMatrix.ofMatrix (ketBra u₁ u₂)) =
      CStarMatrix.ofMatrix (ketBra
        (Matrix.toEuclideanLin ((1 : Matrix m m ℂ) ⊗ₖ U)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodCongr (Equiv.refl m) f) u₁))
        (Matrix.toEuclideanLin ((1 : Matrix m m ℂ) ⊗ₖ U)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodCongr (Equiv.refl m) f) u₂))) := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  rw [id_kronecker_apply]
  simp only [QuantumChannel.comp_apply, reindexChannel_stdBasis, unitaryChannel_stdBasis_apply,
    CStarMatrix.ofMatrix_apply, ketBra_apply]
  have hsum :
      (∑ i₂ : n₁, ∑ j₂ : n₁,
          (u₁.ofLp (a₁, i₂) * star (u₂.ofLp (a₂, j₂))) * (U y₁ (f i₂) * star (U y₂ (f j₂)))) =
        (∑ i₂ : n₁, U y₁ (f i₂) * u₁.ofLp (a₁, i₂)) *
          star (∑ j₂ : n₁, U y₂ (f j₂) * u₂.ofLp (a₂, j₂)) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp only [star_mul]
    ring
  have hmulVec (a : m) (y : n₂) (u : EuclideanSpace ℂ (m × n₁)) :
      (Matrix.toEuclideanLin ((1 : Matrix m m ℂ) ⊗ₖ U)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodCongr (Equiv.refl m) f) u)).ofLp
          (a, y) =
        ∑ i₂ : n₁, U y (f i₂) * u.ofLp (a, i₂) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, LinearIsometryEquiv.piLpCongrLeft_apply]
      simpa using (Equiv.sum_comp f fun x ↦ U y x * u.ofLp (a, f.symm x)).symm
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [ha'.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  rw [hsum, hmulVec a₁ y₁ u₁, hmulVec a₂ y₂ u₂]

/-- Every forbidden set `A` is unitarily advance shareable (`arXiv.tex:305-306`). -/
theorem isForbiddenSet_implies_isUnitaryAdvanceShareable
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} {A : Finset ι}
    (hforb : IsForbiddenSet S χ A) :
    IsUnitaryAdvanceShareable S χ A := by
  classical
  have hqualSet : IsQualifiedSet S χ Aᶜ :=
    (isForbiddenSet_iff_isQualifiedSet_compl A).mp hforb
  obtain ⟨hS, hχ, hqual⟩ := (isQualifiedSet_iff_isQualifiedSymplectic Aᶜ).mp hqualSet
  have hℓk := ell_add_k_le_card (stabilizerCode_le_symplecticDual hS) hqual
  have hk : Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S) ≤ Aᶜ.card := by
    omega
  let e := unitarySplitEquiv A hk
  obtain ⟨φ⟩ := exists_orthonormalBasis_shortened hS hχ Aᶜ
  let ρ_init := advanceInitialDensityMatrix A hℓk φ
  have hρ : CStarMatrix.IsDensityMatrix ρ_init :=
    isDensityMatrix_advanceInitialDensityMatrix A hℓk φ
  refine ⟨hS, hχ, hk, e, ρ_init, hρ, fun E hE ↦ ?_⟩
  let U := advanceUnitary hS hχ hE A hqual hℓk e φ
  have hU := advanceUnitary_mem_unitaryGroup hS hχ hE A hqual hℓk e φ
  refine ⟨U, hU, fun hE' hρ' ↦ ?_⟩
  refine QuantumChannel.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ congrArg₂ (· • ·) rfl ?_
  have hvec (v : Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) →
      ZMod p) :
      Matrix.toEuclideanLin
          ((1 : Matrix (↥A → ZMod p) (↥A → ZMod p) ℂ) ⊗ₖ U)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (Equiv.prodCongr (Equiv.refl (↥A → ZMod p)) (sumPiEquiv e))
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc _ _ _)
              (ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v (1 : ℂ))))) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))
          (codeword E v) := by
    have hE_single : Matrix.toEuclideanLin E (EuclideanSpace.single v (1 : ℂ)) = codeword E v := by
      rw [toEuclideanLin_single_eq]
      ext x
      rw [codeword_apply]
    have h13 := (codeword_eq_unitary_advanceInitialState hS hχ hE A hqual hℓk e φ
      (EuclideanSpace.single v (1 : ℂ))).symm
    rwa [hE_single] at h13
  have hstd : CStarMatrix.stdBasis v₁ v₂ =
      CStarMatrix.ofMatrix (ketBra (EuclideanSpace.single v₁ (1 : ℂ))
        (EuclideanSpace.single v₂ (1 : ℂ))) := by
    ext a b
    simp only [CStarMatrix.stdBasis_apply]
    by_cases ha : v₁ = a <;> by_cases hb : v₂ = b <;> simp [ha, hb, eq_comm]
  have hket_eq :
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρ_init ⊗ₖ
          ketBra (EuclideanSpace.single v₁ (1 : ℂ)) (EuclideanSpace.single v₂ (1 : ℂ))) =
        CStarMatrix.ofMatrix
          (ketBra (ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v₁ (1 : ℂ)))
            (ketTensor (advanceInitialState A hℓk φ) (EuclideanSpace.single v₂ (1 : ℂ)))) := by
    apply congrArg CStarMatrix.ofMatrix
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [ρ_init, advanceInitialDensityMatrix_def, Matrix.kroneckerMap_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.pureState_apply, ketBra_apply,
      ketTensor_apply, star_mul]
    ring
  have hLHS :
      (((QuantumChannel.id (↥A → ZMod p)).kronecker
          ((unitaryChannel U (by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)).comp
            (reindexChannel (sumPiEquiv e)))).comp
        ((reindexChannel (Equiv.prodAssoc _ _ _)).comp
          (appendLeftChannel ρ_init hρ'))) (CStarMatrix.stdBasis v₁ v₂) =
        CStarMatrix.ofMatrix (ketBra
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _)) (codeword E v₁))
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _)) (codeword E v₂))) := by
    rw [QuantumChannel.comp_apply, QuantumChannel.comp_apply, appendLeftChannel_apply, hstd,
      CStarMatrix.ofMatrix.symm_apply_apply, hket_eq, reindexChannel_ofMatrix_ketBra,
      id_kronecker_unitary_comp_reindex_ketBra, hvec v₁, hvec v₂]
  have hRHS :
      ((reindexChannel ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _))).comp
          (stabilizerEncoderChannel E hE')) (CStarMatrix.stdBasis v₁ v₂) =
        CStarMatrix.ofMatrix (ketBra
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _)) (codeword E v₁))
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            ((subsystemSplit (ZMod p) A).trans (Equiv.prodComm _ _)) (codeword E v₂))) := by
    rw [QuantumChannel.comp_apply, stabilizerEncoderChannel_stdBasis,
      reindexChannel_ofMatrix_ketBra]
  rw [hLHS, hRHS]

/-- **Main Theorem** (`arXiv.tex:83-85, 300-306`): in the unitary-transformation advance sharing
scheme, an index set `A : Finset ι` is advance shareable if and only if `A` is a forbidden set. -/
theorem isUnitaryAdvanceShareable_iff_isForbiddenSet
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (A : Finset ι) :
    IsUnitaryAdvanceShareable S χ A ↔ IsForbiddenSet S χ A :=
  ⟨isUnitaryAdvanceShareable_implies_isForbiddenSet,
   isForbiddenSet_implies_isUnitaryAdvanceShareable⟩

end MainTheorem

section Remark1

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

private lemma eaqeccLogicalDim_eq {F κ : Type*} [Field F] [Fintype κ]
    (D : Submodule F ((κ → F) × (κ → F))) :
    TauCeti.eaqeccLogicalDim D =
      (Module.finrank F (TauCeti.symplecticDual D) -
        Module.finrank F (TauCeti.symplecticHull D)) / 2 :=
  rfl

private lemma eaqeccEbits_eq {F κ : Type*} [Field F] [Fintype κ]
    (D : Submodule F ((κ → F) × (κ → F))) :
    TauCeti.eaqeccEbits D =
      (Module.finrank F D - Module.finrank F (TauCeti.symplecticHull D)) / 2 :=
  rfl

private lemma finrank_add_finrank_symplecticDual' {F κ : Type*} [Field F] [Fintype κ]
    (D : Submodule F ((κ → F) × (κ → F))) :
    Module.finrank F D + Module.finrank F (TauCeti.symplecticDual D) = 2 * Fintype.card κ := by
  have hdual_eq : TauCeti.symplecticDual D = TauCeti.symplecticForm.orthogonal D := by
    ext v
    rw [TauCeti.mem_symplecticDual, LinearMap.BilinForm.mem_orthogonal_iff]
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (TauCeti.isRefl_symplecticForm (F := F) (ι := κ)) D
  have hbot : D ⊓ TauCeti.symplecticForm.orthogonal ⊤ = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot TauCeti.nondegenerate_symplecticForm,
      inf_bot_eq]
  have htot : Module.finrank F ((κ → F) × (κ → F)) = 2 * Fintype.card κ := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  rw [hbot, finrank_bot, add_zero, htot, ← hdual_eq] at hsum
  exact hsum

/-- In Remark 1 (`arXiv.tex:307-310`), when `Aᶜ` is qualified, the symplectic hull of the
punctured code `f(S)_{(p)}^{(A)}` equals the shortened code `f(S)_{(s)}^{(A)}`. -/
theorem symplecticHull_symplecticPuncture_eq_symplecticShorten
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {A : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ) :
    TauCeti.symplecticHull (symplecticPuncture (stabilizerCode hω S) A) =
      symplecticShorten (stabilizerCode hω S) A := by
  let C := stabilizerCode hω S
  have hC : C ≤ TauCeti.symplecticDual C := stabilizerCode_le_symplecticDual hS
  rw [TauCeti.symplecticHull_def, ← symplecticShorten_symplecticDual]
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_inf, mem_symplecticPuncture, mem_symplecticShorten_iff_extend] at hv
    rcases hv with ⟨⟨x, hxC, hx_keep⟩, hv_dual⟩
    have hx_dual : x ∈ TauCeti.symplecticDual C := hC hxC
    have hw_dual : x - symplecticExtend A v ∈ TauCeti.symplecticDual C :=
      (TauCeti.symplecticDual C).sub_mem hx_dual hv_dual
    let w_sub : (↥Aᶜᶜ → ZMod p) × (↥Aᶜᶜ → ZMod p) :=
      (fun j ↦ (x - symplecticExtend A v).1 j.1, fun j ↦ (x - symplecticExtend A v).2 j.1)
    have hext : symplecticExtend Aᶜ w_sub = x - symplecticExtend A v := by
      ext i
      · by_cases hi : i ∈ Aᶜ
        · rw [symplecticExtend_fst_of_mem Aᶜ w_sub hi]
          change (0 : ZMod p) =
            x.1 (Subtype.val ⟨i, hi⟩) - (symplecticExtend A v).1 (Subtype.val ⟨i, hi⟩)
          rw [symplecticExtend_fst_coe, (hx_keep ⟨i, hi⟩).1, sub_self]
        · have hic : i ∈ Aᶜᶜ := Finset.mem_compl.mpr hi
          change (symplecticExtend Aᶜ w_sub).1 (Subtype.val ⟨i, hic⟩) = _
          rw [symplecticExtend_fst_coe]
      · by_cases hi : i ∈ Aᶜ
        · rw [symplecticExtend_snd_of_mem Aᶜ w_sub hi]
          change (0 : ZMod p) =
            x.2 (Subtype.val ⟨i, hi⟩) - (symplecticExtend A v).2 (Subtype.val ⟨i, hi⟩)
          rw [symplecticExtend_snd_coe, (hx_keep ⟨i, hi⟩).2, sub_self]
        · have hic : i ∈ Aᶜᶜ := Finset.mem_compl.mpr hi
          change (symplecticExtend Aᶜ w_sub).2 (Subtype.val ⟨i, hic⟩) = _
          rw [symplecticExtend_snd_coe]
    have hw_short_dual : w_sub ∈ symplecticShorten (TauCeti.symplecticDual C) Aᶜ := by
      rw [mem_symplecticShorten_iff_extend, hext]
      exact hw_dual
    have hw_short : w_sub ∈ symplecticShorten C Aᶜ := by
      rw [isQualifiedSymplectic_def] at hqual
      rwa [hqual]
    have hw_C : x - symplecticExtend A v ∈ C := by
      rw [mem_symplecticShorten_iff_extend, hext] at hw_short
      exact hw_short
    have hv_C : symplecticExtend A v ∈ C := by
      have heq : symplecticExtend A v = x - (x - symplecticExtend A v) := by simp
      rw [heq]
      exact C.sub_mem hxC hw_C
    exact mem_symplecticShorten_iff_extend.mpr hv_C
  · exact le_inf (symplecticShorten_le_symplecticPuncture C A)
      (symplecticShorten_mono hC A)

/-- Remark 1 (`arXiv.tex:309`): the logical qudit dimension of the punctured EAQECC
`f(S)_{(p)}^{(A)}` equals `k = |ι| - dim f(S)`. -/
theorem eaqeccLogicalDim_symplecticPuncture
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {A : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ) :
    TauCeti.eaqeccLogicalDim (symplecticPuncture (stabilizerCode hω S) A) =
      Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S) := by
  let C := stabilizerCode hω S
  rw [eaqeccLogicalDim_eq, symplecticHull_symplecticPuncture_eq_symplecticShorten hS hqual,
    ← symplecticShorten_symplecticDual]
  have h1 := finrank_symplecticShorten_add_two_card C A
  have h2 := finrank_symplecticShorten_add_two_card (TauCeti.symplecticDual C) A
  rw [TauCeti.symplecticDual_symplecticDual] at h2
  have hqual_dim : Module.finrank (ZMod p) (symplecticShorten (TauCeti.symplecticDual C) Aᶜ) =
      Module.finrank (ZMod p) (symplecticShorten C Aᶜ) :=
    congrArg (fun M : Submodule (ZMod p) ((↥Aᶜᶜ → ZMod p) × (↥Aᶜᶜ → ZMod p)) ↦
      Module.finrank (ZMod p) M) ((isQualifiedSymplectic_def C Aᶜ).mp hqual).symm
  have hdual_C := finrank_add_finrank_symplecticDual' C
  have hC_le : Module.finrank (ZMod p) C ≤ Fintype.card ι := finrank_stabilizerCode_le hS
  have hdiff : Module.finrank (ZMod p) (symplecticShorten (TauCeti.symplecticDual C) A) -
      Module.finrank (ZMod p) (symplecticShorten C A) =
      2 * (Fintype.card ι - Module.finrank (ZMod p) C) := by
    omega
  rw [hdiff]
  exact Nat.mul_div_right _ two_pos

/-- Remark 1 (`arXiv.tex:309`): the ebit count of the punctured EAQECC `f(S)_{(p)}^{(A)}` equals
`ℓ = |A| - dim f(S)_{(s)}^{(Aᶜ)}`. -/
theorem eaqeccEbits_symplecticPuncture
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {A : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ) :
    TauCeti.eaqeccEbits (symplecticPuncture (stabilizerCode hω S) A) =
      A.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ) := by
  let C := stabilizerCode hω S
  rw [eaqeccEbits_eq, symplecticHull_symplecticPuncture_eq_symplecticShorten hS hqual]
  have hdual_P := finrank_add_finrank_symplecticDual' (symplecticPuncture C A)
  rw [← symplecticShorten_symplecticDual, Fintype.card_coe] at hdual_P
  have h1 := finrank_symplecticShorten_add_two_card C A
  have h2 := finrank_symplecticShorten_add_two_card (TauCeti.symplecticDual C) A
  rw [TauCeti.symplecticDual_symplecticDual] at h2
  have hqual_dim : Module.finrank (ZMod p) (symplecticShorten (TauCeti.symplecticDual C) Aᶜ) =
      Module.finrank (ZMod p) (symplecticShorten C Aᶜ) :=
    congrArg (fun M : Submodule (ZMod p) ((↥Aᶜᶜ → ZMod p) × (↥Aᶜᶜ → ZMod p)) ↦
      Module.finrank (ZMod p) M) ((isQualifiedSymplectic_def C Aᶜ).mp hqual).symm
  have hdual_C := finrank_add_finrank_symplecticDual' C
  have hsplit : A.card + Aᶜ.card = Fintype.card ι := Finset.card_add_card_compl A
  have hS_le : Module.finrank (ZMod p) (symplecticShorten C Aᶜ) ≤ A.card := by
    have h := finrank_symplecticShorten_le_card_of_le_dual (stabilizerCode_le_symplecticDual hS) Aᶜ
    simpa using h
  have hdiff : Module.finrank (ZMod p) (symplecticPuncture C A) -
      Module.finrank (ZMod p) (symplecticShorten C A) =
      2 * (A.card - Module.finrank (ZMod p) (symplecticShorten C Aᶜ)) := by
    omega
  rw [hdiff]
  exact Nat.mul_div_right _ two_pos

/-- Remark 1 (`arXiv.tex:309`): the ebit count of the punctured EAQECC `f(S)_{(p)}^{(A)}` is
bounded above by `|A|`. -/
theorem eaqeccEbits_symplecticPuncture_le
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {A : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) Aᶜ) :
    TauCeti.eaqeccEbits (symplecticPuncture (stabilizerCode hω S) A) ≤ A.card := by
  rw [eaqeccEbits_symplecticPuncture hS hqual]
  exact Nat.sub_le _ _

/-- Remark 1 (`arXiv.tex:309`): the pre-held stabilizer code `Q(S_{(s)}^{(Aᶜ)})` on `A` has
dimension `p ^ ℓ` where `ℓ = |Aᶜᶜ| - dim f(S)_{(s)}^{(Aᶜ)}`. -/
theorem finrank_shortened_codespace_compl
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) {χ : S →* ℂˣ}
    (hχ : IsCompatibleChar S χ) (A : Finset ι) :
    Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer S Aᶜ) (shortenedChar S χ Aᶜ)) =
      p ^ (Aᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Aᶜ)) :=
  finrank_stabilizerCodespace_shortened hS hχ Aᶜ

end Remark1

end Papers.arxiv_2502_06247
