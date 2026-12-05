module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2510_20398.GenuineSuperalgebra

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation

/-!
# 6-Sector Block Matrix `Γ` and Appendix E Quartic Decomposition

This module formalizes the unified 6-sector field notation `Ψ = (φ, σ, ψ̄¹, ψ¹, ψ̄², ψ²)`, the
block-diagonal coupling matrix `Γ = diag(Γ_B, Γ_F, Γ_F)` and its graded symmetrization
`Γ^sym`, and the explicit Appendix E decomposition `S^{(4)} = S_{BB} + S_{BF} + S_{FF}` of the
quartic `T`-integrated transverse action from Section 8.1 and Appendix E of Delporte, La Scala,
Sasakura, and Toriumi (`arXiv:2510.20398v1`) under the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_20398.gammaBlock`, `Papers.arxiv_2510_20398.sectorGrade`,
  `Papers.arxiv_2510_20398.gammaSym`: `6 × 6` coupling matrix `Γ`, Grassmann parity grades,
  and graded symmetrization `Γ^sym`.
* `Papers.arxiv_2510_20398.superField`, `Papers.arxiv_2510_20398.actionBF_eq_gammaBlock`:
  unified 6-sector field `Ψ^α_a` and `Γ`-block form of `actionBF`.
* `Papers.arxiv_2510_20398.flavourDelta`, `Papers.arxiv_2510_20398.perpField`,
  `Papers.arxiv_2510_20398.perpDot`: antisymmetrized flavour delta and transverse contractions.
* `Papers.arxiv_2510_20398.quarticAction`, `Papers.arxiv_2510_20398.quarticBB`,
  `Papers.arxiv_2510_20398.quarticBF`, `Papers.arxiv_2510_20398.quarticFF`,
  `Papers.arxiv_2510_20398.quarticAction_eq_BB_add_BF_add_FF`: Appendix E decomposition
  `S^{(4)} = S_{BB} + S_{BF} + S_{FF}`.

## Source correspondence

* `arXiv:2510.20398v1`, Section 8.1 (`eq:nstot`–`eq:ngammabf`, `main.tex:1410–1438`).
* `arXiv:2510.20398v1`, Appendix E (`app:nsperpexp`, `main.tex:2333–2353`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

/-- The `6 × 6` block-diagonal matrix `Γ = diag(Γ_B, Γ_F, Γ_F)` (`eq:ngamma`, `eq:ngammabf`). -/
def gammaBlock : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun α β : Fin 6 ↦
    if α = 0 ∧ β = 1 then 2 * Complex.I
    else if (α = 2 ∧ β = 3) ∨ (α = 4 ∧ β = 5) then 1
    else 0

theorem gammaBlock_def :
    gammaBlock =
      Matrix.of fun α β : Fin 6 ↦
        if α = 0 ∧ β = 1 then 2 * Complex.I
        else if (α = 2 ∧ β = 3) ∨ (α = 4 ∧ β = 5) then 1
        else 0 := by rfl

/-- Grassmann parity grade `[α] ∈ {0, 1}` of the 6-component field
`Ψ = (φ, σ, ψ̄¹, ψ¹, ψ̄², ψ²)`. -/
def sectorGrade : Fin 6 → ℕ
  | 0 => 0
  | 1 => 0
  | _ => 1

theorem sectorGrade_def (α : Fin 6) :
    sectorGrade α = if α.1 < 2 then 0 else 1 := by
  fin_cases α <;> rfl

/-- Graded-symmetric block matrix `Γ^sym_{αβ} = (1 / 2)(Γ_{αβ} + (-1)^([α][β]) Γ_{βα})`
(`main.tex:1500`). -/
def gammaSym : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun α β : Fin 6 ↦
    (1 / 2 : ℂ) *
      (gammaBlock α β + (-1 : ℂ) ^ (sectorGrade α * sectorGrade β) * gammaBlock β α)

theorem gammaSym_def (α β : Fin 6) :
    gammaSym α β =
      (1 / 2 : ℂ) *
        (gammaBlock α β + (-1 : ℂ) ^ (sectorGrade α * sectorGrade β) * gammaBlock β α) := by
  simp [gammaSym]

/-- Component `Ψ^α_a` of the unified 6-sector field `Ψ = (φ, σ, ψ̄¹, ψ¹, ψ̄², ψ²)`. -/
def superField {m : ℕ} (α : Fin 6) (a : Fin m) : GenuineSuperAlg m :=
  match α with
  | 0 => bosPhi a
  | 1 => bosSigma a
  | 2 => fermiBar1 a
  | 3 => fermi1 a
  | 4 => fermiBar2 a
  | 5 => fermi2 a

theorem superField_def {m : ℕ} (α : Fin 6) (a : Fin m) :
    superField α a =
      match α with
      | 0 => bosPhi a
      | 1 => bosSigma a
      | 2 => fermiBar1 a
      | 3 => fermi1 a
      | 4 => fermiBar2 a
      | 5 => fermi2 a := by rfl

/-- Rewriting the `J`-bilinear part of `actionBF` in terms of `gammaBlock` (`eq:nstot`). -/
theorem actionBF_eq_gammaBlock {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (eps epsTilde : ℝ) :
    actionBF J eps epsTilde =
      -(∑ a : Fin m, bosPhi a * bosPhi a) +
        (∑ α : Fin 6, ∑ β : Fin 6, ∑ a : Fin m, ∑ b : Fin m,
          (gammaBlock α β * (J a b : ℂ)) • (superField α a * superField β b)) -
        (eps : ℂ) • (∑ a : Fin m, bosSigma a * bosSigma a) +
        (Complex.I * (Real.sqrt epsTilde : ℂ)) • (∑ a : Fin m, fermiBar1 a * fermi1 a) -
        (Complex.I * (Real.sqrt epsTilde : ℂ)) • (∑ a : Fin m, fermiBar2 a * fermi2 a) := by
  have hsum :
      (∑ α : Fin 6, ∑ β : Fin 6, ∑ a : Fin m, ∑ b : Fin m,
        (gammaBlock α β * (J a b : ℂ)) • (superField α a * superField β b)) =
        ((2 : ℂ) * Complex.I) •
          (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (bosPhi a * bosSigma b)) +
          (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (fermiBar1 a * fermi1 b)) +
          (∑ a : Fin m, ∑ b : Fin m, (J a b : ℂ) • (fermiBar2 a * fermi2 b)) := by
    simp only [Fin.sum_univ_six, gammaBlock_def, Matrix.of_apply]
    simp [superField_def, Finset.smul_sum, ← smul_smul]
  rw [actionBF_def, hsum]
  abel

/-- Antisymmetrized flavour delta `δ^{ij}_{i'j'} = δ_{ii'} δ_{jj'} - δ_{ij'} δ_{ji'}`. -/
def flavourDelta {p : ℕ} (i j i' j' : Fin p) : ℂ :=
  (if i = i' ∧ j = j' then 1 else 0) - if i = j' ∧ j = i' then 1 else 0

theorem flavourDelta_def {p : ℕ} (i j i' j' : Fin p) :
    flavourDelta i j i' j' =
      (if i = i' ∧ j = j' then 1 else 0) - if i = j' ∧ j = i' then 1 else 0 := by rfl

/-- Transverse 6-sector field `Ψ^{⊥ α i}_a` in `GenuineSuperAlg (p * m)` (`p` flavours,
`m` transverse components). -/
def perpField {p m : ℕ} (α : Fin 6) (i : Fin p) (a : Fin m) : GenuineSuperAlg (p * m) :=
  superField α (finProdFinEquiv (i, a))

theorem perpField_def {p m : ℕ} (α : Fin 6) (i : Fin p) (a : Fin m) :
    perpField α i a = superField α (finProdFinEquiv (i, a)) := by rfl

/-- Vector contraction `Ψ^{⊥ α i} · Ψ^{⊥ β j} = ∑_a Ψ^{⊥ α i}_a Ψ^{⊥ β j}_a`. -/
def perpDot {p m : ℕ} (α β : Fin 6) (i j : Fin p) : GenuineSuperAlg (p * m) :=
  ∑ a : Fin m, perpField α i a * perpField β j a

theorem perpDot_def {p m : ℕ} (α β : Fin 6) (i j : Fin p) :
    perpDot α β i j = ∑ a : Fin m, perpField α i a * perpField β j a := by rfl

/-- Quartic `T`-integrated action coefficient `(1/2) ∑ Γ^sym_{αβ} Γ^sym_{α'β'} (-1)^{[α'][β]}
δ^{ij}_{i'j'} (Ψ^{⊥ α i} · Ψ^{⊥ α' i'}) (Ψ^{⊥ β j} · Ψ^{⊥ β' j'})` (`eq:nsnot`/`eq:nsperp`,
without the overall `ν^{2(p-2)} / (α p!)` prefactor). -/
def quarticAction (p m : ℕ) : GenuineSuperAlg (p * m) :=
  (1 / 2 : ℂ) •
    ∑ α : Fin 6, ∑ β : Fin 6, ∑ α' : Fin 6, ∑ β' : Fin 6,
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        (gammaSym α β * gammaSym α' β' *
          (-1 : ℂ) ^ (sectorGrade α' * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α α' i i' * perpDot β β' j j')

theorem quarticAction_def (p m : ℕ) :
    quarticAction p m =
      (1 / 2 : ℂ) •
        ∑ α : Fin 6, ∑ β : Fin 6, ∑ α' : Fin 6, ∑ β' : Fin 6,
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            (gammaSym α β * gammaSym α' β' *
              (-1 : ℂ) ^ (sectorGrade α' * sectorGrade β) * flavourDelta i j i' j') •
              (perpDot α α' i i' * perpDot β β' j j') := by rfl

/-- Boson-boson quartic term `-(∑ δ^{ij}_{i'j'} (φ^i·φ^{i'} σ^j·σ^{j'} + φ^i·σ^{i'} σ^j·φ^{j'}))`
of Appendix E (`main.tex:2344`). -/
def quarticBB (p m : ℕ) : GenuineSuperAlg (p * m) :=
  -∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
    (flavourDelta i j i' j') •
      (perpDot 0 0 i i' * perpDot 1 1 j j' + perpDot 0 1 i i' * perpDot 1 0 j j')

theorem quarticBB_def (p m : ℕ) :
    quarticBB p m =
      -∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        (flavourDelta i j i' j') •
          (perpDot 0 0 i i' * perpDot 1 1 j j' + perpDot 0 1 i i' * perpDot 1 0 j j') := by rfl

/-- Boson-fermion quartic term `i ∑ δ^{ij}_{i'j'} (φ^i·ψ̄^{κ i'} σ^j·ψ^{κ j'} +
σ^i·ψ̄^{κ i'} φ^j·ψ^{κ j'})` of Appendix E (`main.tex:2345–2346`). -/
def quarticBF (p m : ℕ) : GenuineSuperAlg (p * m) :=
  Complex.I •
    ∑ κ : Fin 2, ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
      (flavourDelta i j i' j') •
        (perpDot 0 (if κ = 0 then 2 else 4) i i' * perpDot 1 (if κ = 0 then 3 else 5) j j' +
          perpDot 1 (if κ = 0 then 2 else 4) i i' * perpDot 0 (if κ = 0 then 3 else 5) j j')

theorem quarticBF_def (p m : ℕ) :
    quarticBF p m =
      Complex.I •
        ∑ κ : Fin 2, ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          (flavourDelta i j i' j') •
            (perpDot 0 (if κ = 0 then 2 else 4) i i' *
                perpDot 1 (if κ = 0 then 3 else 5) j j' +
              perpDot 1 (if κ = 0 then 2 else 4) i i' *
                perpDot 0 (if κ = 0 then 3 else 5) j j') := by rfl

/-- Fermion-fermion quartic term `-(1/4) ∑ δ^{ij}_{i'j'} (ψ̄^{κ i}·ψ̄^{κ' i'} ψ^{κ j}·ψ^{κ' j'}
+ ψ̄^{κ i}·ψ^{κ' i'} ψ̄^{κ' j'}·ψ^{κ j})` of Appendix E (`main.tex:2348–2351`). -/
def quarticFF (p m : ℕ) : GenuineSuperAlg (p * m) :=
  -(1 / 4 : ℂ) •
    ∑ κ : Fin 2, ∑ κ' : Fin 2, ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
      (flavourDelta i j i' j') •
        (perpDot (if κ = 0 then 2 else 4) (if κ' = 0 then 2 else 4) i i' *
            perpDot (if κ = 0 then 3 else 5) (if κ' = 0 then 3 else 5) j j' +
          perpDot (if κ = 0 then 2 else 4) (if κ' = 0 then 3 else 5) i i' *
            perpDot (if κ' = 0 then 2 else 4) (if κ = 0 then 3 else 5) j' j)

theorem quarticFF_def (p m : ℕ) :
    quarticFF p m =
      -(1 / 4 : ℂ) •
        ∑ κ : Fin 2, ∑ κ' : Fin 2, ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          (flavourDelta i j i' j') •
            (perpDot (if κ = 0 then 2 else 4) (if κ' = 0 then 2 else 4) i i' *
                perpDot (if κ = 0 then 3 else 5) (if κ' = 0 then 3 else 5) j j' +
              perpDot (if κ = 0 then 2 else 4) (if κ' = 0 then 3 else 5) i i' *
                perpDot (if κ' = 0 then 2 else 4) (if κ = 0 then 3 else 5) j' j) := by rfl

private lemma perpField_bos_comm {p m : ℕ} (α : Fin 6) (hα : α = 0 ∨ α = 1) (i : Fin p)
    (a : Fin m) (y : GenuineSuperAlg (p * m)) :
    perpField α i a * y = y * perpField α i a := by
  rcases hα with rfl | rfl
  · rw [perpField_def, superField_def, bosPhi_def]
    exact Algebra.commutes _ y
  · rw [perpField_def, superField_def, bosSigma_def]
    exact Algebra.commutes _ y

private lemma perpField_fermi_anticomm {p m : ℕ} (α β : Fin 6) (hα : 2 ≤ α.1) (hβ : 2 ≤ β.1)
    (i j : Fin p) (a b : Fin m) :
    perpField α i a * perpField β j b = -(perpField β j b * perpField α i a) := by
  have h_ι : ∀ (γ : Fin 6) (hγ : 2 ≤ γ.1) (k : Fin p) (c : Fin m),
      ∃ v : (Fin 4 × Fin (p * m)) →₀ GenuineBosRing (p * m),
        perpField γ k c = ExteriorAlgebra.ι (GenuineBosRing (p * m)) v := by
    intro γ hγ k c
    fin_cases γ
    · simp at hγ
    · simp at hγ
    · exact ⟨Finsupp.single (0, finProdFinEquiv (k, c)) 1,
        by rw [perpField_def, superField_def, fermiBar1_def]⟩
    · exact ⟨Finsupp.single (1, finProdFinEquiv (k, c)) 1,
        by rw [perpField_def, superField_def, fermi1_def]⟩
    · exact ⟨Finsupp.single (2, finProdFinEquiv (k, c)) 1,
        by rw [perpField_def, superField_def, fermiBar2_def]⟩
    · exact ⟨Finsupp.single (3, finProdFinEquiv (k, c)) 1,
        by rw [perpField_def, superField_def, fermi2_def]⟩
  obtain ⟨v₁, hv₁⟩ := h_ι α hα i a
  obtain ⟨v₂, hv₂⟩ := h_ι β hβ j b
  rw [hv₁, hv₂]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma perpField_mem_evenOdd_one {p m : ℕ} (α : Fin 6) (hα : 2 ≤ α.1) (i : Fin p)
    (a : Fin m) : perpField α i a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 1 := by
  fin_cases α
  · simp at hα
  · simp at hα
  · rw [perpField_def, superField_def, fermiBar1_def]
    exact CliffordAlgebra.ι_mem_evenOdd_one _ _
  · rw [perpField_def, superField_def, fermi1_def]
    exact CliffordAlgebra.ι_mem_evenOdd_one _ _
  · rw [perpField_def, superField_def, fermiBar2_def]
    exact CliffordAlgebra.ι_mem_evenOdd_one _ _
  · rw [perpField_def, superField_def, fermi2_def]
    exact CliffordAlgebra.ι_mem_evenOdd_one _ _

private lemma perpDot_bos_fermi_mem_evenOdd_one {p m : ℕ} (α β : Fin 6)
    (h : (α = 0 ∨ α = 1) ∧ 2 ≤ β.1 ∨ 2 ≤ α.1 ∧ (β = 0 ∨ β = 1)) (i j : Fin p) :
    perpDot (p := p) (m := m) α β i j ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm (GenuineBosRing (p * m)) _) 1 := by
  rw [perpDot_def]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rcases h with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · have hα_even : perpField α i a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 := by
      rcases hα with rfl | rfl
      · rw [perpField_def, superField_def, bosPhi_def]
        exact SetLike.algebraMap_mem_graded _ _
      · rw [perpField_def, superField_def, bosSigma_def]
        exact SetLike.algebraMap_mem_graded _ _
    have hmul : perpField α i a * perpField β j a ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm (GenuineBosRing (p * m))
          ((Fin 4 × Fin (p * m)) →₀ GenuineBosRing (p * m))) (0 + 1) :=
      Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 0 1) _ hα_even _
        (perpField_mem_evenOdd_one β hβ j a)
    simpa using hmul
  · have hβ_even : perpField β j a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 := by
      rcases hβ with rfl | rfl
      · rw [perpField_def, superField_def, bosPhi_def]
        exact SetLike.algebraMap_mem_graded _ _
      · rw [perpField_def, superField_def, bosSigma_def]
        exact SetLike.algebraMap_mem_graded _ _
    have hmul : perpField α i a * perpField β j a ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm (GenuineBosRing (p * m))
          ((Fin 4 × Fin (p * m)) →₀ GenuineBosRing (p * m))) (1 + 0) :=
      Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 1 0) _
        (perpField_mem_evenOdd_one α hα i a) _ hβ_even
    simpa using hmul

private lemma perpDot_fermi_anticomm {p m : ℕ} (α₁ β₁ α₂ β₂ : Fin 6)
    (h1 : (α₁ = 0 ∨ α₁ = 1) ∧ 2 ≤ β₁.1 ∨ 2 ≤ α₁.1 ∧ (β₁ = 0 ∨ β₁ = 1))
    (h2 : (α₂ = 0 ∨ α₂ = 1) ∧ 2 ≤ β₂.1 ∨ 2 ≤ α₂.1 ∧ (β₂ = 0 ∨ β₂ = 1))
    (i₁ j₁ i₂ j₂ : Fin p) :
    perpDot (p := p) (m := m) α₁ β₁ i₁ j₁ * perpDot α₂ β₂ i₂ j₂ =
      -(perpDot α₂ β₂ i₂ j₂ * perpDot α₁ β₁ i₁ j₁) := by
  have hmem1 := perpDot_bos_fermi_mem_evenOdd_one (m := m) α₁ β₁ h1 i₁ j₁
  have hmem2 := perpDot_bos_fermi_mem_evenOdd_one (m := m) α₂ β₂ h2 i₂ j₂
  have hinv := evenOdd_one_mul_eq_involute_mul hmem1 (perpDot α₂ β₂ i₂ j₂)
  rw [CliffordAlgebra.involute_eq_of_mem_odd (Q := 0) hmem2, neg_mul] at hinv
  exact hinv

private lemma perpDot_fermi_symm {p : ℕ} (m : ℕ) (α β : Fin 6) (hα : 2 ≤ α.1) (hβ : 2 ≤ β.1)
    (i j : Fin p) : perpDot (p := p) (m := m) α β i j = -perpDot β α j i := by
  rw [perpDot_def, perpDot_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact perpField_fermi_anticomm α β hα hβ i j a a

private lemma perpDot_bos_fermi_symm {p m : ℕ} (α β : Fin 6) (hα : α = 0 ∨ α = 1)
    (i j : Fin p) : perpDot (p := p) (m := m) α β i j = perpDot β α j i := by
  rw [perpDot_def, perpDot_def]
  refine Finset.sum_congr rfl fun a _ ↦ perpField_bos_comm α hα i a _

private lemma perpDot_fermi_mem_evenOdd_zero {p m : ℕ} (α β : Fin 6) (hα : 2 ≤ α.1)
    (hβ : 2 ≤ β.1) (i j : Fin p) :
    perpDot (p := p) (m := m) α β i j ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm _ _) 0 := by
  rw [perpDot_def]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  have hmul : perpField α i a * perpField β j a ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm (GenuineBosRing (p * m))
        ((Fin 4 × Fin (p * m)) →₀ GenuineBosRing (p * m))) (1 + 1) :=
    Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le _ 1 1) _
      (perpField_mem_evenOdd_one α hα i a) _ (perpField_mem_evenOdd_one β hβ j a)
  rw [show (1 : ZMod 2) + 1 = 0 by decide] at hmul
  exact hmul

private lemma perpDot_fermi_comm {p : ℕ} (m : ℕ) (α₁ β₁ α₂ β₂ : Fin 6) (hα₁ : 2 ≤ α₁.1)
    (hβ₁ : 2 ≤ β₁.1) (i₁ j₁ i₂ j₂ : Fin p) :
    perpDot (p := p) (m := m) α₁ β₁ i₁ j₁ * perpDot α₂ β₂ i₂ j₂ =
      perpDot α₂ β₂ i₂ j₂ * perpDot α₁ β₁ i₁ j₁ :=
  (ExteriorAlgebra.commute_of_mem_evenOdd_zero
    (perpDot_fermi_mem_evenOdd_zero (m := m) α₁ β₁ hα₁ hβ₁ i₁ j₁) _).eq

private lemma flavourDelta_swap {p : ℕ} (i j i' j' : Fin p) :
    flavourDelta j i j' i' = flavourDelta i j i' j' := by
  simp only [flavourDelta_def]
  congr 2 <;> exact eq_iff_iff.mpr (by tauto)

private lemma flavourDelta_transpose {p : ℕ} (i j i' j' : Fin p) :
    flavourDelta i' j' i j = flavourDelta i j i' j' := by
  simp only [flavourDelta_def]
  congr 2 <;> exact eq_iff_iff.mpr (by tauto)

private lemma sum_flavour_swap_both {p m : ℕ}
    (F : Fin p → Fin p → Fin p → Fin p → GenuineSuperAlg (p * m)) :
    (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        flavourDelta i j i' j' • F j i j' i') =
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        flavourDelta i j i' j' • F i j i' j' := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [flavourDelta_swap]

private lemma sum_flavour_transpose {p m : ℕ}
    (F : Fin p → Fin p → Fin p → Fin p → GenuineSuperAlg (p * m)) :
    (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        flavourDelta i j i' j' • F i' j' i j) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        flavourDelta i j i' j' • F i j i' j' := by
  calc (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • F i' j' i j)
      = ∑ i : Fin p, ∑ i' : Fin p, ∑ j : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • F i' j' i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i' : Fin p, ∑ i : Fin p, ∑ j : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • F i' j' i j := Finset.sum_comm
    _ = ∑ i' : Fin p, ∑ i : Fin p, ∑ j' : Fin p, ∑ j : Fin p,
          flavourDelta i j i' j' • F i' j' i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i' : Fin p, ∑ j' : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          flavourDelta i j i' j' • F i' j' i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i' : Fin p, ∑ j' : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          flavourDelta i' j' i j • F i' j' i j := by
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [flavourDelta_transpose]

private lemma sum_gammaSym {G : Type*} [AddCommGroup G] [Module ℂ G]
    (f : Fin 6 → Fin 6 → G) :
    (∑ α : Fin 6, ∑ β : Fin 6, gammaSym α β • f α β) =
      Complex.I • (f 0 1 + f 1 0) +
        (1 / 2 : ℂ) • (f 2 3 - f 3 2 + f 4 5 - f 5 4) := by
  have h01 : gammaSym 0 1 = Complex.I := by
    simp [gammaSym_def, gammaBlock_def, sectorGrade_def]
  have h10 : gammaSym 1 0 = Complex.I := by
    simp [gammaSym_def, gammaBlock_def, sectorGrade_def]
  have h23 : gammaSym 2 3 = (1 / 2 : ℂ) := by
    simp [gammaSym_def, gammaBlock_def, sectorGrade_def]
  have h32 : gammaSym 3 2 = -(1 / 2 : ℂ) := by
    simp [gammaSym_def, gammaBlock_def, sectorGrade_def]
  have h45 : gammaSym 4 5 = (1 / 2 : ℂ) := by
    simp [gammaSym_def, gammaBlock_def, sectorGrade_def]
  have h54 : gammaSym 5 4 = -(1 / 2 : ℂ) := by
    simp [gammaSym_def, gammaBlock_def, sectorGrade_def]
  simp only [Fin.sum_univ_six, Fin.isValue, h01, h10, h23, h32, h45, h54]
  simp [gammaSym_def, gammaBlock_def, sectorGrade_def, sub_eq_add_neg, smul_add, neg_smul]
  abel

private def quarticQ (p m : ℕ) (α α' β β' : Fin 6) : GenuineSuperAlg (p * m) :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
    flavourDelta i j i' j' • (perpDot (m := m) α α' i i' * perpDot β β' j j')

private def quarticB (p m : ℕ) (b1 b2 c1 c2 : Fin 6) : GenuineSuperAlg (p * m) :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
    flavourDelta i j i' j' • (perpDot (m := m) b1 c2 i i' * perpDot c1 b2 j' j)

private def quarticTff (p m : ℕ) (α α' β β' : Fin 6) : GenuineSuperAlg (p * m) :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
    (-flavourDelta i j i' j') • (perpDot (m := m) α α' i i' * perpDot β β' j j')

private def quarticSff (p m : ℕ) (κ κ' : Fin 2) : GenuineSuperAlg (p * m) :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
    flavourDelta i j i' j' •
      (perpDot (m := m) (if κ = 0 then 2 else 4) (if κ' = 0 then 2 else 4) i i' *
          perpDot (if κ = 0 then 3 else 5) (if κ' = 0 then 3 else 5) j j' +
        perpDot (if κ = 0 then 2 else 4) (if κ' = 0 then 3 else 5) i i' *
          perpDot (if κ' = 0 then 2 else 4) (if κ = 0 then 3 else 5) j' j)

private lemma quarticTff_eq_neg_quarticQ (p m : ℕ) (α α' β β' : Fin 6) :
    quarticTff p m α α' β β' = -quarticQ p m α α' β β' := by
  simp only [quarticTff, quarticQ, neg_smul, Finset.sum_neg_distrib]

private lemma quarticSff_eq_add (p m : ℕ) (κ κ' : Fin 2) :
    let b1 : Fin 6 := if κ = 0 then 2 else 4
    let b2 : Fin 6 := if κ = 0 then 3 else 5
    let c1 : Fin 6 := if κ' = 0 then 2 else 4
    let c2 : Fin 6 := if κ' = 0 then 3 else 5
    quarticSff p m κ κ' = quarticQ p m b1 c1 b2 c2 + quarticB p m b1 b2 c1 c2 := by
  intro b1 b2 c1 c2
  dsimp only [quarticSff, quarticQ, quarticB, b1, b2, c1, c2]
  simp only [smul_add, Finset.sum_add_distrib]

private lemma quarticFF_cancel {G : Type*} [AddCommGroup G] [Module ℂ G] (A B : G) :
    -A - (-(-B)) - (-(-B) - (-A)) = (-2 : ℂ) • (A + B) := by
  module

private lemma quarticFF_pair (p m : ℕ) (κ κ' : Fin 2) :
    let b1 : Fin 6 := if κ = 0 then 2 else 4
    let b2 : Fin 6 := if κ = 0 then 3 else 5
    let c1 : Fin 6 := if κ' = 0 then 2 else 4
    let c2 : Fin 6 := if κ' = 0 then 3 else 5
    quarticTff p m b1 c1 b2 c2 - quarticTff p m b1 c2 b2 c1 -
        (quarticTff p m b2 c1 b1 c2 - quarticTff p m b2 c2 b1 c1) =
      (-2 : ℂ) • quarticSff p m κ κ' := by
  intro b1 b2 c1 c2
  have hb1 : 2 ≤ b1.1 := by fin_cases κ <;> decide
  have hb2 : 2 ≤ b2.1 := by fin_cases κ <;> decide
  have hc1 : 2 ≤ c1.1 := by fin_cases κ' <;> decide
  have hc2 : 2 ≤ c2.1 := by fin_cases κ' <;> decide
  have ht4 : quarticQ p m b2 c2 b1 c1 = quarticQ p m b1 c1 b2 c2 := by
    rw [quarticQ]
    have h1 :
        (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) b2 c2 i i' * perpDot b1 c1 j j')) =
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) b1 c1 j j' * perpDot b2 c2 i i') := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [perpDot_fermi_comm m b2 c2 b1 c1 hb2 hc2]
    exact h1.trans (sum_flavour_swap_both
      (fun i j i' j' ↦ perpDot (m := m) b1 c1 i i' * perpDot b2 c2 j j'))
  have ht2 : quarticQ p m b1 c2 b2 c1 = -quarticB p m b1 b2 c1 c2 := by
    rw [quarticQ, quarticB, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [perpDot_fermi_symm m b2 c1 hb2 hc1 j j', mul_neg, smul_neg]
  have ht3 : quarticQ p m b2 c1 b1 c2 = -quarticB p m b1 b2 c1 c2 := by
    have h1 : quarticQ p m b2 c1 b1 c2 =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) b1 c2 j j' * perpDot b2 c1 i i') := by
      rw [quarticQ]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [perpDot_fermi_comm m b2 c1 b1 c2 hb2 hc1]
    exact h1.trans ((sum_flavour_swap_both
      (fun i j i' j' ↦ perpDot (m := m) b1 c2 i i' * perpDot b2 c1 j j')).trans ht2)
  rw [quarticTff_eq_neg_quarticQ, quarticTff_eq_neg_quarticQ,
    quarticTff_eq_neg_quarticQ, quarticTff_eq_neg_quarticQ,
    ht4, ht3, ht2, quarticSff_eq_add p m κ κ']
  exact quarticFF_cancel _ _

private lemma quarticFF_eq_Sff (p m : ℕ) :
    quarticFF p m =
      -(1 / 4 : ℂ) • ((quarticSff p m 0 0 + quarticSff p m 0 1) +
        (quarticSff p m 1 0 + quarticSff p m 1 1)) := by
  rw [quarticFF_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, quarticSff]

private lemma quarticFF_rearrange {G : Type*} [AddCommGroup G] [Module ℂ G]
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ S₀₀ S₀₁ S₁₀ S₁₁ : G}
    (h00 : a₁ - a₂ - (b₁ - b₂) = (-2 : ℂ) • S₀₀)
    (h01 : a₃ - a₄ - (b₃ - b₄) = (-2 : ℂ) • S₀₁)
    (h10 : c₁ - c₂ - (d₁ - d₂) = (-2 : ℂ) • S₁₀)
    (h11 : c₃ - c₄ - (d₃ - d₄) = (-2 : ℂ) • S₁₁) :
    (1 / 2 : ℂ) • ((1 / 2 : ℂ) •
      ((1 / 2 : ℂ) • (a₁ - a₂ + a₃ - a₄) - (1 / 2 : ℂ) • (b₁ - b₂ + b₃ - b₄) +
        (1 / 2 : ℂ) • (c₁ - c₂ + c₃ - c₄) - (1 / 2 : ℂ) • (d₁ - d₂ + d₃ - d₄))) =
      -(1 / 4 : ℂ) • ((S₀₀ + S₀₁) + (S₁₀ + S₁₁)) := by
  have hr :
      (a₁ - a₂ + a₃ - a₄) - (b₁ - b₂ + b₃ - b₄) +
        (c₁ - c₂ + c₃ - c₄) - (d₁ - d₂ + d₃ - d₄) =
      (a₁ - a₂ - (b₁ - b₂)) + (a₃ - a₄ - (b₃ - b₄)) +
        ((c₁ - c₂ - (d₁ - d₂)) + (c₃ - c₄ - (d₃ - d₄))) := by abel
  have h1 :
      (1 / 2 : ℂ) • (a₁ - a₂ + a₃ - a₄) - (1 / 2 : ℂ) • (b₁ - b₂ + b₃ - b₄) +
        (1 / 2 : ℂ) • (c₁ - c₂ + c₃ - c₄) - (1 / 2 : ℂ) • (d₁ - d₂ + d₃ - d₄) =
      (1 / 2 : ℂ) • ((a₁ - a₂ + a₃ - a₄) - (b₁ - b₂ + b₃ - b₄) +
        (c₁ - c₂ + c₃ - c₄) - (d₁ - d₂ + d₃ - d₄)) := by
    simp only [smul_sub, smul_add]
  rw [h1, hr, h00, h01, h10, h11]
  have h2 :
      (-2 : ℂ) • S₀₀ + (-2 : ℂ) • S₀₁ + ((-2 : ℂ) • S₁₀ + (-2 : ℂ) • S₁₁) =
        (-2 : ℂ) • ((S₀₀ + S₀₁) + (S₁₀ + S₁₁)) := by
    simp only [smul_add]
  rw [h2, smul_smul, smul_smul, smul_smul]
  have hc : (1 / 2 : ℂ) * (1 / 2 : ℂ) * (1 / 2 : ℂ) * (-2 : ℂ) = -(1 / 4 : ℂ) := by norm_num
  rw [hc]

private lemma quartic_split_main {G : Type*} [AddCommGroup G] [Module ℂ G]
    (a b c d e f g h i j k l : G) :
    (1 / 2 : ℂ) • (Complex.I • (a + b + (c + d)) +
        (1 / 2 : ℂ) • (e + f - (g + h) + (i + j) - (k + l))) =
      (1 / 2 : ℂ) • (Complex.I • (a + c)) +
        (1 / 2 : ℂ) • (Complex.I • (b + d) + (1 / 2 : ℂ) • (e - g + i - k)) +
        (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (f - h + j - l)) := by
  simp only [smul_add, smul_sub]
  abel

private def quarticSB (p m : ℕ) (α β : Fin 6) : GenuineSuperAlg (p * m) :=
  ∑ α' : Fin 6, ∑ β' : Fin 6,
    gammaSym α' β' •
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (sectorGrade α' * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α α' i i' * perpDot β β' j j')

private def quarticSBB (p m : ℕ) (α β : Fin 6) : GenuineSuperAlg (p * m) :=
  Complex.I •
    ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (0 * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α 0 i i' * perpDot β 1 j j')) +
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (0 * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α 1 i i' * perpDot β 0 j j'))

private def quarticSBF (p m : ℕ) (α β : Fin 6) : GenuineSuperAlg (p * m) :=
  (1 / 2 : ℂ) •
    ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (1 * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α 2 i i' * perpDot β 3 j j')) -
      (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (1 * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α 3 i i' * perpDot β 2 j j')) +
      (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (1 * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α 4 i i' * perpDot β 5 j j')) -
      (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((-1 : ℂ) ^ (1 * sectorGrade β) * flavourDelta i j i' j') •
          (perpDot α 5 i i' * perpDot β 4 j j')))

private lemma quarticAction_eq_SB (p m : ℕ) :
    quarticAction p m =
      (1 / 2 : ℂ) •
        (Complex.I • (quarticSB p m 0 1 + quarticSB p m 1 0) +
          (1 / 2 : ℂ) •
            (quarticSB p m 2 3 - quarticSB p m 3 2 + quarticSB p m 4 5 - quarticSB p m 5 4)) := by
  rw [quarticAction_def]
  congr 1
  have hre : (∑ α : Fin 6, ∑ β : Fin 6, ∑ α' : Fin 6, ∑ β' : Fin 6,
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          (gammaSym α β * gammaSym α' β' *
            (-1 : ℂ) ^ (sectorGrade α' * sectorGrade β) * flavourDelta i j i' j') •
            (perpDot α α' i i' * perpDot β β' j j')) =
      ∑ α : Fin 6, ∑ β : Fin 6, gammaSym α β • quarticSB p m α β := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [quarticSB]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [smul_smul]
    ring_nf
  rw [hre, sum_gammaSym (quarticSB p m)]

private lemma quarticSB_split (p m : ℕ) (α β : Fin 6) :
    quarticSB p m α β = quarticSBB p m α β + quarticSBF p m α β := by
  dsimp only [quarticSB]
  rw [sum_gammaSym]
  dsimp only [quarticSBB, quarticSBF, sectorGrade]
  simp [Finset.smul_sum, smul_add, sub_eq_add_neg]

private lemma quarticBB_eq_SBB (p m : ℕ) :
    (1 / 2 : ℂ) • (Complex.I • (quarticSBB p m 0 1 + quarticSBB p m 1 0)) = quarticBB p m := by
  dsimp only [quarticSBB]
  simp only [sectorGrade, zero_mul, pow_zero, one_mul]
  have hswap10 :
      (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 1 0 i i' * perpDot 0 1 j j')) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 0 1 i i' * perpDot 1 0 j j') := by
    calc (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 1 0 i i' * perpDot 0 1 j j'))
        = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 0 1 j j' * perpDot 1 0 i i') := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          congr 1
          rw [perpDot_def 1 0 i i', perpDot_def 0 1 j j', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_assoc, perpField_bos_comm 0 (Or.inl rfl) i' a, ← mul_assoc,
            perpField_bos_comm 1 (Or.inr rfl) i a, mul_assoc]
      _ = _ := sum_flavour_swap_both (fun i j i' j' ↦ perpDot 0 1 i i' * perpDot 1 0 j j')
  have hswap11 :
      (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 1 1 i i' * perpDot 0 0 j j')) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 0 0 i i' * perpDot 1 1 j j') := by
    calc (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 1 1 i i' * perpDot 0 0 j j'))
        = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 0 0 j j' * perpDot 1 1 i i') := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          congr 1
          rw [perpDot_def 1 1 i i', perpDot_def 0 0 j j', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_assoc, perpField_bos_comm 1 (Or.inr rfl) i' a, ← mul_assoc,
            perpField_bos_comm 1 (Or.inr rfl) i a, mul_assoc]
      _ = _ := sum_flavour_swap_both (fun i j i' j' ↦ perpDot 0 0 i i' * perpDot 1 1 j j')
  rw [hswap10, hswap11, quarticBB_def, ← neg_one_smul ℂ]
  have hII : (1 / 2 : ℂ) * (Complex.I * Complex.I) = -(1 / 2 : ℂ) := by
    rw [← pow_two, Complex.I_sq]; ring
  simp only [smul_add, smul_smul, hII, Finset.sum_add_distrib]
  module

private lemma quarticBF_kappa (p m : ℕ) (b1 b2 : Fin 6) (hb1 : b1 = 2 ∨ b1 = 4)
    (hb2 : b2 = b1 + 1) :
    Complex.I •
        (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 0 b1 i i' * perpDot 1 b2 j j')) -
      Complex.I •
        (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 0 b2 i i' * perpDot 1 b1 j j')) +
      (Complex.I •
        (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 1 b1 i i' * perpDot 0 b2 j j')) -
      Complex.I •
        (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 1 b2 i i' * perpDot 0 b1 j j'))) =
      ((2 : ℂ) * Complex.I) •
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' •
            (perpDot (m := m) 0 b1 i i' * perpDot 1 b2 j j' +
              perpDot 1 b1 i i' * perpDot 0 b2 j j') := by
  have hb1_le : 2 ≤ b1.1 := by rcases hb1 with rfl | rfl <;> decide
  have hb2_le : 2 ≤ b2.1 := by rcases hb1 with rfl | rfl <;> subst hb2 <;> decide
  have hanti1 : ∀ i j i' j' : Fin p,
      -(perpDot (m := m) 0 b2 i i' * perpDot 1 b1 j j') =
        perpDot 1 b1 j j' * perpDot 0 b2 i i' := by
    intro i j i' j'
    rw [perpDot_fermi_anticomm 0 b2 1 b1 (Or.inl ⟨Or.inl rfl, hb2_le⟩)
      (Or.inl ⟨Or.inr rfl, hb1_le⟩), neg_neg]
  have hanti2 : ∀ i j i' j' : Fin p,
      -(perpDot (m := m) 1 b2 i i' * perpDot 0 b1 j j') =
        perpDot 0 b1 j j' * perpDot 1 b2 i i' := by
    intro i j i' j'
    rw [perpDot_fermi_anticomm 1 b2 0 b1 (Or.inl ⟨Or.inr rfl, hb2_le⟩)
      (Or.inl ⟨Or.inl rfl, hb1_le⟩), neg_neg]
  have hneg1 :
      -(∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 0 b2 i i' * perpDot 1 b1 j j')) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 1 b1 i i' * perpDot 0 b2 j j') := by
    calc -(∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 0 b2 i i' * perpDot 1 b1 j j'))
        = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (-(perpDot (m := m) 0 b2 i i' * perpDot 1 b1 j j')) := by
          simp only [Finset.sum_neg_distrib, smul_neg]
      _ = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 1 b1 j j' * perpDot 0 b2 i i') := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [hanti1]
      _ = _ := sum_flavour_swap_both (fun i j i' j' ↦ perpDot 1 b1 i i' * perpDot 0 b2 j j')
  have hneg2 :
      -(∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 1 b2 i i' * perpDot 0 b1 j j')) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          flavourDelta i j i' j' • (perpDot (m := m) 0 b1 i i' * perpDot 1 b2 j j') := by
    calc -(∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 1 b2 i i' * perpDot 0 b1 j j'))
        = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (-(perpDot (m := m) 1 b2 i i' * perpDot 0 b1 j j')) := by
          simp only [Finset.sum_neg_distrib, smul_neg]
      _ = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) 0 b1 j j' * perpDot 1 b2 i i') := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [hanti2]
      _ = _ := sum_flavour_swap_both (fun i j i' j' ↦ perpDot 0 b1 i i' * perpDot 1 b2 j j')
  simp only [sub_eq_add_neg, ← smul_neg, hneg1, hneg2, smul_add, Finset.sum_add_distrib]
  module

private lemma quarticBF_eq_SBF (p m : ℕ) :
    (1 / 2 : ℂ) • (Complex.I • (quarticSBF p m 0 1 + quarticSBF p m 1 0) +
        (1 / 2 : ℂ) •
          (quarticSBB p m 2 3 - quarticSBB p m 3 2 + quarticSBB p m 4 5 - quarticSBB p m 5 4)) =
      quarticBF p m := by
  have hB_match :
      (1 / 2 : ℂ) •
          (quarticSBB p m 2 3 - quarticSBB p m 3 2 + quarticSBB p m 4 5 - quarticSBB p m 5 4) =
        Complex.I • (quarticSBF p m 0 1 + quarticSBF p m 1 0) := by
    have htr : ∀ (b₁ b₂ c₁ c₂ : Fin 6) (hc₁ : c₁ = 0 ∨ c₁ = 1) (hc₂ : c₂ = 0 ∨ c₂ = 1),
        (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) b₁ c₁ i i' * perpDot b₂ c₂ j j')) =
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot (m := m) c₁ b₁ i i' * perpDot c₂ b₂ j j') := by
      intro b₁ b₂ c₁ c₂ hc₁ hc₂
      calc (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) b₁ c₁ i i' * perpDot b₂ c₂ j j'))
          = ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) c₁ b₁ i' i * perpDot c₂ b₂ j' j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [perpDot_bos_fermi_symm c₁ b₁ hc₁ i' i, perpDot_bos_fermi_symm c₂ b₂ hc₂ j' j]
        _ = _ := sum_flavour_transpose
            (fun i j i' j' ↦ perpDot c₁ b₁ i i' * perpDot c₂ b₂ j j')
    have h23 : quarticSBB p m 2 3 = Complex.I •
        ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 0 2 i i' * perpDot 1 3 j j')) +
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 1 2 i i' * perpDot 0 3 j j')) := by
      dsimp only [quarticSBB]; simp only [sectorGrade, zero_mul, pow_zero, one_mul]
      rw [htr 2 3 0 1 (Or.inl rfl) (Or.inr rfl), htr 2 3 1 0 (Or.inr rfl) (Or.inl rfl)]
    have h32 : quarticSBB p m 3 2 = Complex.I •
        ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 0 3 i i' * perpDot 1 2 j j')) +
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 1 3 i i' * perpDot 0 2 j j')) := by
      dsimp only [quarticSBB]; simp only [sectorGrade, zero_mul, pow_zero, one_mul]
      rw [htr 3 2 0 1 (Or.inl rfl) (Or.inr rfl), htr 3 2 1 0 (Or.inr rfl) (Or.inl rfl)]
    have h45 : quarticSBB p m 4 5 = Complex.I •
        ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 0 4 i i' * perpDot 1 5 j j')) +
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 1 4 i i' * perpDot 0 5 j j')) := by
      dsimp only [quarticSBB]; simp only [sectorGrade, zero_mul, pow_zero, one_mul]
      rw [htr 4 5 0 1 (Or.inl rfl) (Or.inr rfl), htr 4 5 1 0 (Or.inr rfl) (Or.inl rfl)]
    have h54 : quarticSBB p m 5 4 = Complex.I •
        ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 0 5 i i' * perpDot 1 4 j j')) +
          ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
            flavourDelta i j i' j' • (perpDot 1 5 i i' * perpDot 0 4 j j')) := by
      dsimp only [quarticSBB]; simp only [sectorGrade, zero_mul, pow_zero, one_mul]
      rw [htr 5 4 0 1 (Or.inl rfl) (Or.inr rfl), htr 5 4 1 0 (Or.inr rfl) (Or.inl rfl)]
    rw [h23, h32, h45, h54]
    dsimp only [quarticSBF]
    simp only [sectorGrade, mul_zero, one_mul, pow_zero]
    have hc : (1 / 2 : ℂ) * Complex.I = Complex.I * (1 / 2 : ℂ) := mul_comm _ _
    simp only [smul_add, smul_sub, smul_smul, hc]
    abel
  rw [hB_match, ← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  dsimp only [quarticSBF]
  simp only [sectorGrade, mul_zero, pow_zero, one_mul]
  have hcoeff : Complex.I * (1 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.I := mul_comm _ _
  have hpair1 := quarticBF_kappa p m 2 3 (Or.inl rfl) rfl
  have hpair2 := quarticBF_kappa p m 4 5 (Or.inr rfl) rfl
  rw [← smul_add, smul_smul, hcoeff, ← smul_smul]
  have hinner :
      Complex.I •
          ((∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 0 2 i i' * perpDot 1 3 j j') -
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 0 3 i i' * perpDot 1 2 j j') +
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 0 4 i i' * perpDot 1 5 j j') -
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 0 5 i i' * perpDot 1 4 j j')) +
          (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 1 2 i i' * perpDot 0 3 j j') -
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 1 3 i i' * perpDot 0 2 j j') +
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 1 4 i i' * perpDot 0 5 j j') -
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot (m := m) 1 5 i i' * perpDot 0 4 j j'))) =
        ((2 : ℂ) * Complex.I) •
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' •
                (perpDot (m := m) 0 2 i i' * perpDot 1 3 j j' +
                  perpDot 1 2 i i' * perpDot 0 3 j j') +
          ((2 : ℂ) * Complex.I) •
            ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' •
                (perpDot (m := m) 0 4 i i' * perpDot 1 5 j j' +
                  perpDot 1 4 i i' * perpDot 0 5 j j') := by
    calc
      Complex.I • _ =
          (Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 0 2 i i' * perpDot 1 3 j j')) -
            Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 0 3 i i' * perpDot 1 2 j j')) +
            (Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 1 2 i i' * perpDot 0 3 j j')) -
            Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 1 3 i i' * perpDot 0 2 j j')))) +
          (Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 0 4 i i' * perpDot 1 5 j j')) -
            Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 0 5 i i' * perpDot 1 4 j j')) +
            (Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 1 4 i i' * perpDot 0 5 j j')) -
            Complex.I • (∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
              flavourDelta i j i' j' • (perpDot 1 5 i i' * perpDot 0 4 j j')))) := by
        simp only [smul_add, smul_sub]
        abel
      _ = _ := by rw [hpair1, hpair2]
  rw [hinner, quarticBF_def, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_add, smul_smul,
    Finset.sum_add_distrib]
  have hIhalf : (1 / 2 : ℂ) * ((2 : ℂ) * Complex.I) = Complex.I := by ring
  rw [hIhalf]

private lemma quarticFF_eq_SBF (p m : ℕ) :
    (1 / 2 : ℂ) • ((1 / 2 : ℂ) •
        (quarticSBF p m 2 3 - quarticSBF p m 3 2 + quarticSBF p m 4 5 - quarticSBF p m 5 4)) =
      quarticFF p m := by
  have hSBF_Tff (α β : Fin 6) (hβ : 2 ≤ β.1) :
      quarticSBF p m α β = (1 / 2 : ℂ) •
        (quarticTff p m α 2 β 3 - quarticTff p m α 3 β 2 +
          quarticTff p m α 4 β 5 - quarticTff p m α 5 β 4) := by
    have hsg : sectorGrade β = 1 := by
      fin_cases β <;> first | exact absurd hβ (by decide) | rfl
    dsimp only [quarticSBF]
    rw [quarticTff, quarticTff, quarticTff, quarticTff]
    simp only [hsg, one_mul, pow_one, neg_one_mul]
  have hp00 := quarticFF_pair p m 0 0
  have hp01 := quarticFF_pair p m 0 1
  have hp10 := quarticFF_pair p m 1 0
  have hp11 := quarticFF_pair p m 1 1
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hp00 hp01 hp10 hp11
  rw [hSBF_Tff 2 3 (by decide), hSBF_Tff 3 2 (by decide),
    hSBF_Tff 4 5 (by decide), hSBF_Tff 5 4 (by decide), quarticFF_eq_Sff p m]
  exact quarticFF_rearrange hp00 hp01 hp10 hp11

/-- Explicit Appendix E decomposition `S^{(4)} = S_{BB} + S_{BF} + S_{FF}`
(`main.tex:2338–2352`). -/
theorem quarticAction_eq_BB_add_BF_add_FF (p m : ℕ) :
    quarticAction p m = quarticBB p m + quarticBF p m + quarticFF p m := by
  rw [quarticAction_eq_SB, quarticSB_split, quarticSB_split, quarticSB_split,
    quarticSB_split, quarticSB_split, quarticSB_split]
  rw [quartic_split_main, quarticBB_eq_SBB, quarticBF_eq_SBF, quarticFF_eq_SBF]

end Papers.arxiv_2510_20398
