module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Deterministic Underlying States are incompatible with a Counterfactual account of
   Lüders' rule", arXiv:2502.00546 (v3), https://arxiv.org/abs/2502.00546, DOI:
   https://doi.org/10.1103/mrqr-sdyf. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2502_00546.SpectralTheory
public import Papers.arxiv_2502_00546.BornAndLuders

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Sequential Measurements, Order Independence, and the Compatibility Lemma

This module formalizes the sequential-measurement and compatibility results of `arXiv:2502.00546v3`:
1. Conditional and two-step sequential Born probabilities (`condProbPure`, `seqProbPure`) and the
   associated POVM effect operators `seqEffectOp`.
2. Proof of the compatibility equivalence (`lemma_compatibility`): two observables commute iff
   sequential measurement probabilities are order-independent across all pure states and
   eigenvalues.
3. Multi-observable sequential Lüders updates (`seqLudersPure`), sequential Kraus operators
   (`listSeqKrausOp`), joint sequential probabilities (`listSeqProbPure`), product reduction,
   permutation invariance, and marginalization (`non-disturbance`) for pairwise commuting families.

## Main declarations

- `Papers.arxiv_2502_00546.condProbPure`, `Papers.arxiv_2502_00546.seqEffectOp`,
  `Papers.arxiv_2502_00546.seqProbPure`: conditional and sequential pure-state probabilities and
  two-step POVM effects.
- `Papers.arxiv_2502_00546.sum_seqEffectOp_eq_one`: completeness of the sequential POVM.
- `Papers.arxiv_2502_00546.lemma_compatibility`: equivalence between compatibility (`Commute A B`)
  and order-independent sequential probabilities.
- `Papers.arxiv_2502_00546.seqLudersPure`, `Papers.arxiv_2502_00546.listSeqKrausOp`,
  `Papers.arxiv_2502_00546.listSeqProbPure`, `Papers.arxiv_2502_00546.listSeqProbPure_perm`,
  `Papers.arxiv_2502_00546.sum_listSeqProbPure_cons`: multi-observable sequential joint
  distribution, permutation invariance, and marginalization.

## Source correspondence

- Compiled source `ImpossibilityTheorem.tex` (`arXiv:2502.00546v3`):
  - Eqs. (9)–(10):
    `condProbPure`, `seqEffectOp`, `seqEffectOp_isPositive`, `sum_seqEffectOp_eq_one`,
    `seqProbPure`, `seqProbPure_eq_inner`.
  - Lemma 1 & Appendix proof:
    `lemma_compatibility`, `commutatorOp_eq_zero_iff_seqProbPure_eq`.
  - Discussion & Proof of Proposition 1 (Eq. (19)): `seqLudersPure`, `listSeqKrausOp`,
    `listSeqProbPure`, `listSeqProbPure_eq_inner`, `listSeqProbPure_eq_inner_prod`,
    `listSeqProbPure_perm`, `sum_listSeqProbPure_cons`.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2502_00546

section TwoStepSequential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Conditional outcome probability
$P_\psi[\hat{B}=\beta \mid \hat{A}=\alpha] \equiv P_{T_{[\hat{A}=\alpha]}(\psi)}[\hat{B}=\beta]$.
-/
noncomputable def condProbPure (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ)
    (B : H →ₗ[ℂ] H) (β : ℝ) : ℝ :=
  probPure (ludersPure A α ψ) B β

/-- Definitional formula for `condProbPure`. -/
lemma condProbPure_def (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    condProbPure ψ A α B β = probPure (ludersPure A α ψ) B β := by
  rfl

/-- Two-step sequential POVM element
$\hat{\Pi}(\hat{A}=\alpha)\hat{\Pi}(\hat{B}=\beta)\hat{\Pi}(\hat{A}=\alpha)$. -/
noncomputable def seqEffectOp (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) : H →ₗ[ℂ] H :=
  spectralProj A α * spectralProj B β * spectralProj A α

/-- Definitional formula for `seqEffectOp`. -/
lemma seqEffectOp_def (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    seqEffectOp A α B β = spectralProj A α * spectralProj B β * spectralProj A α := by
  rfl

/-- Every sequential effect operator `seqEffectOp A α B β` is symmetric. -/
lemma seqEffectOp_isSymmetric (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    (seqEffectOp A α B β).IsSymmetric := by
  intro x y
  have hA := spectralProj_isSymmetric A α
  have hB := spectralProj_isSymmetric B β
  rw [seqEffectOp_def]
  calc
    ⟪(spectralProj A α * spectralProj B β * spectralProj A α) x, y⟫_ℂ
        = ⟪spectralProj A α (spectralProj B β (spectralProj A α x)), y⟫_ℂ := by
          rw [mul_apply_eq_comp, mul_apply_eq_comp]
    _ = ⟪spectralProj B β (spectralProj A α x), spectralProj A α y⟫_ℂ := hA _ y
    _ = ⟪spectralProj A α x, spectralProj B β (spectralProj A α y)⟫_ℂ := hB _ _
    _ = ⟪x, spectralProj A α (spectralProj B β (spectralProj A α y))⟫_ℂ := hA x _
    _ = ⟪x, (spectralProj A α * spectralProj B β * spectralProj A α) y⟫_ℂ := by
          rw [mul_apply_eq_comp, mul_apply_eq_comp]

/-- Every sequential effect operator `seqEffectOp A α B β` is positive. -/
lemma seqEffectOp_isPositive (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    (seqEffectOp A α B β).IsPositive := by
  refine ⟨seqEffectOp_isSymmetric A α B β, fun x ↦ ?_⟩
  have hA := spectralProj_isSymmetric A α
  have hB := spectralProj_isPositive B β
  rw [seqEffectOp_def]
  calc
    0 ≤ (⟪spectralProj B β (spectralProj A α x), spectralProj A α x⟫_ℂ).re :=
      hB.re_inner_nonneg_left _
    _ = (⟪spectralProj A α (spectralProj B β (spectralProj A α x)), x⟫_ℂ).re := by rw [hA]
    _ = (⟪(spectralProj A α * spectralProj B β * spectralProj A α) x, x⟫_ℂ).re := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp]

/-- Completeness of the sequential POVM $\{\hat{\Pi}(\hat{A}=\alpha)\hat{\Pi}(\hat{B}=\beta)
\hat{\Pi}(\hat{A}=\alpha) : (\alpha,\beta) \in \sigma(\hat{A}) \times \sigma(\hat{B})\}$. -/
theorem sum_seqEffectOp_eq_one {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ∑ α ∈ realSpectrum A, ∑ β ∈ realSpectrum B, seqEffectOp A α B β = 1 := by
  have hinner (α : ℝ) : ∑ β ∈ realSpectrum B, seqEffectOp A α B β = spectralProj A α := by
    simp_rw [seqEffectOp_def, ← Finset.sum_mul, ← Finset.mul_sum, sum_spectralProj_eq_one hB,
      mul_one, (spectralProj_isIdempotentElem A α).eq]
  simp_rw [hinner]
  exact sum_spectralProj_eq_one hA

/-- Two-step sequential Born probability $P_\psi[\hat{A}=\alpha,\hat{B}=\beta] \doteq
P_\psi[\hat{A}=\alpha]\,P_\psi[\hat{B}=\beta \mid \hat{A}=\alpha]$. -/
noncomputable def seqProbPure (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) : ℝ :=
  probPure ψ A α * condProbPure ψ A α B β

/-- Definitional formula for `seqProbPure`. -/
lemma seqProbPure_def (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    seqProbPure ψ A α B β = probPure ψ A α * condProbPure ψ A α B β := by
  rfl

/-- Sandwich inner-product identity:
$P_\psi[\hat{A}=\alpha,\hat{B}=\beta] =
\langle \psi \mid \hat{\Pi}(\hat{A}=\alpha)\hat{\Pi}(\hat{B}=\beta)\hat{\Pi}(\hat{A}=\alpha)
\mid \psi \rangle$. -/
theorem seqProbPure_eq_inner (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    seqProbPure ψ A α B β = (⟪ψ, seqEffectOp A α B β ψ⟫_ℂ).re := by
  rw [seqProbPure_def, condProbPure_def, seqEffectOp_def]
  by_cases h0 : spectralProj A α ψ = 0
  · have hp0 : probPure ψ A α = 0 := by rw [probPure_eq_norm_sq, h0, norm_zero, sq, mul_zero]
    rw [hp0, zero_mul, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, map_zero,
      inner_zero_right, Complex.zero_re]
  · have hnorm : ‖spectralProj A α ψ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hsym := spectralProj_isSymmetric A α
    nth_rw 2 [probPure_def]
    rw [ludersPure_def, map_smul, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal]
    have hconj : ⟪spectralProj A α ψ, spectralProj B β (spectralProj A α ψ)⟫_ℂ =
        ⟪ψ, (spectralProj A α * spectralProj B β * spectralProj A α) ψ⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym]
    rw [hconj, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [probPure_eq_norm_sq, ← sq, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_mul]

/-- Sequential probability is nonnegative. -/
lemma seqProbPure_nonneg (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    0 ≤ seqProbPure ψ A α B β := by
  rw [seqProbPure_eq_inner]
  simpa using (seqEffectOp_isPositive A α B β).re_inner_nonneg_right ψ

/-- Sequential probabilities over `realSpectrum A ×ˢ realSpectrum B` sum to `1` for normalized
states. -/
theorem sum_seqProbPure_eq_one {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ∑ α ∈ realSpectrum A, ∑ β ∈ realSpectrum B, seqProbPure ψ A α B β = 1 := by
  simp_rw [seqProbPure_eq_inner, ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply,
    sum_seqEffectOp_eq_one hA hB, one_apply_eq_self, hψ.inner_self_eq_one, Complex.one_re]

/-- **Compatibility lemma**: two symmetric observables `A, B` commute if and only if sequential
measurement probabilities agree in both orders for every normalized pure state `ψ` and eigenvalues
`α ∈ realSpectrum A`, `β ∈ realSpectrum B`. -/
theorem lemma_compatibility {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    Commute A B ↔
      ∀ ψ : H, QuantumInformation.IsNormalizedState ψ →
        ∀ α ∈ realSpectrum A, ∀ β ∈ realSpectrum B,
          seqProbPure ψ A α B β = seqProbPure ψ B β A α := by
  rw [commute_iff_forall_spectralProj hA hB]
  constructor
  · intro hcomm ψ _ α hα β hβ
    have heq : seqEffectOp A α B β = seqEffectOp B β A α :=
      (commute_iff_mul_mul_eq_of_isStarProjection
        (spectralProj_isStarProjection A α) (spectralProj_isStarProjection B β)).mp
        (hcomm α hα β hβ)
    rw [seqProbPure_eq_inner, seqProbPure_eq_inner, heq]
  · intro hseq α hα β hβ
    rw [commute_iff_mul_mul_eq_of_isStarProjection
      (spectralProj_isStarProjection A α) (spectralProj_isStarProjection B β)]
    refine ext_normalizedState_inner_self fun ψ hψ ↦ ?_
    have h1 := seqEffectOp_isSymmetric A α B β
    have h2 := seqEffectOp_isSymmetric B β A α
    have him1 : (⟪ψ, seqEffectOp A α B β ψ⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, h1 ψ ψ])
    have him2 : (⟪ψ, seqEffectOp B β A α ψ⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, h2 ψ ψ])
    have hre : (⟪ψ, seqEffectOp A α B β ψ⟫_ℂ).re = (⟪ψ, seqEffectOp B β A α ψ⟫_ℂ).re := by
      rw [← seqProbPure_eq_inner, ← seqProbPure_eq_inner]
      exact hseq ψ hψ α hα β hβ
    exact Complex.ext hre (him1.trans him2.symm)

/-- Commutator form of the compatibility lemma: `[A, B] = 0` iff sequential probabilities are
order-independent for all normalized pure states and eigenvalues. -/
theorem commutatorOp_eq_zero_iff_seqProbPure_eq {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    QuantumInformation.commutatorOp A B = 0 ↔
      ∀ ψ : H, QuantumInformation.IsNormalizedState ψ →
        ∀ α ∈ realSpectrum A, ∀ β ∈ realSpectrum B,
          seqProbPure ψ A α B β = seqProbPure ψ B β A α := by
  rw [QuantumInformation.commutatorOp_eq_zero_iff_commute, lemma_compatibility hA hB]

end TwoStepSequential

section MultiStepSequential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Iterated Lüders state update $(T_{[\hat{A}_m = \alpha_m]} \circ \cdots \circ
T_{[\hat{A}_1 = \alpha_1]})(\psi)$ along a list of observable-outcome pairs. -/
noncomputable def seqLudersPure : List ((H →ₗ[ℂ] H) × ℝ) → H → H
  | [], ψ => ψ
  | (A, α) :: rest, ψ => seqLudersPure rest (ludersPure A α ψ)

/-- Base case evaluation for `seqLudersPure`. -/
@[simp, grind =]
lemma seqLudersPure_nil (ψ : H) : seqLudersPure [] ψ = ψ := by
  rfl

/-- Cons step evaluation for `seqLudersPure`. -/
@[simp, grind =]
lemma seqLudersPure_cons (A : H →ₗ[ℂ] H) (α : ℝ) (rest : List ((H →ₗ[ℂ] H) × ℝ)) (ψ : H) :
    seqLudersPure ((A, α) :: rest) ψ = seqLudersPure rest (ludersPure A α ψ) := by
  rfl

/-- Sequential Kraus operator attached to a list of observable-outcome pairs:
$\hat{\Pi}_1 \cdots \hat{\Pi}_m \cdots \hat{\Pi}_1$. -/
noncomputable def listSeqKrausOp : List ((H →ₗ[ℂ] H) × ℝ) → (H →ₗ[ℂ] H)
  | [] => 1
  | (A, α) :: rest => spectralProj A α * listSeqKrausOp rest * spectralProj A α

/-- Multi-observable sequential probability
$P_\psi[\hat{A}_1 = \alpha_1, \dots, \hat{A}_m = \alpha_m]
= \prod_{i=1}^m P_\psi[\hat{A}_i = \alpha_i \mid \hat{A}_1 = \alpha_1, \dots,
\hat{A}_{i-1} = \alpha_{i-1}]$. -/
noncomputable def listSeqProbPure (ψ : H) : List ((H →ₗ[ℂ] H) × ℝ) → ℝ
  | [] => (⟪ψ, ψ⟫_ℂ).re
  | (A, α) :: rest => probPure ψ A α * listSeqProbPure (ludersPure A α ψ) rest

@[simp, grind =]
lemma listSeqProbPure_nil (ψ : H) : listSeqProbPure ψ [] = (⟪ψ, ψ⟫_ℂ).re := by
  rfl

@[simp, grind =]
lemma listSeqProbPure_cons (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (rest : List ((H →ₗ[ℂ] H) × ℝ)) :
    listSeqProbPure ψ ((A, α) :: rest) =
      probPure ψ A α * listSeqProbPure (ludersPure A α ψ) rest := by
  rfl

/-- `listSeqKrausOp L` is symmetric for any list `L`. -/
lemma listSeqKrausOp_isSymmetric :
    ∀ L : List ((H →ₗ[ℂ] H) × ℝ), (listSeqKrausOp L).IsSymmetric
  | [] => fun _ _ ↦ rfl
  | (A, α) :: rest => by
    intro x y
    have hA := spectralProj_isSymmetric A α
    have hr := listSeqKrausOp_isSymmetric rest
    change ⟪(spectralProj A α * listSeqKrausOp rest * spectralProj A α) x, y⟫_ℂ =
      ⟪x, (spectralProj A α * listSeqKrausOp rest * spectralProj A α) y⟫_ℂ
    calc
      ⟪(spectralProj A α * listSeqKrausOp rest * spectralProj A α) x, y⟫_ℂ
          = ⟪spectralProj A α (listSeqKrausOp rest (spectralProj A α x)), y⟫_ℂ := by
            rw [mul_apply_eq_comp, mul_apply_eq_comp]
      _ = ⟪listSeqKrausOp rest (spectralProj A α x), spectralProj A α y⟫_ℂ := hA _ y
      _ = ⟪spectralProj A α x, listSeqKrausOp rest (spectralProj A α y)⟫_ℂ := hr _ _
      _ = ⟪x, spectralProj A α (listSeqKrausOp rest (spectralProj A α y))⟫_ℂ := hA x _
      _ = ⟪x, (spectralProj A α * listSeqKrausOp rest * spectralProj A α) y⟫_ℂ := by
            rw [mul_apply_eq_comp, mul_apply_eq_comp]

/-- `listSeqKrausOp L` is positive for any list `L`. -/
lemma listSeqKrausOp_isPositive :
    ∀ L : List ((H →ₗ[ℂ] H) × ℝ), (listSeqKrausOp L).IsPositive
  | [] => ⟨fun _ _ ↦ rfl, fun x ↦ by
      simp [listSeqKrausOp, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]⟩
  | (A, α) :: rest => by
    refine ⟨listSeqKrausOp_isSymmetric ((A, α) :: rest), fun x ↦ ?_⟩
    have hA := spectralProj_isSymmetric A α
    have hr := listSeqKrausOp_isPositive rest
    change 0 ≤ (⟪(spectralProj A α * listSeqKrausOp rest * spectralProj A α) x, x⟫_ℂ).re
    calc
      0 ≤ (⟪listSeqKrausOp rest (spectralProj A α x), spectralProj A α x⟫_ℂ).re :=
        hr.re_inner_nonneg_left _
      _ = (⟪spectralProj A α (listSeqKrausOp rest (spectralProj A α x)), x⟫_ℂ).re := by rw [hA]
      _ = (⟪(spectralProj A α * listSeqKrausOp rest * spectralProj A α) x, x⟫_ℂ).re := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp]

/-- Sandwich inner-product representation of `listSeqProbPure` for any list `L` and vector `ψ`. -/
theorem listSeqProbPure_eq_inner (ψ : H) :
    ∀ L : List ((H →ₗ[ℂ] H) × ℝ),
      listSeqProbPure ψ L = (⟪ψ, listSeqKrausOp L ψ⟫_ℂ).re
  | [] => by simp [listSeqKrausOp]
  | (A, α) :: rest => by
    rw [listSeqProbPure_cons, listSeqProbPure_eq_inner (ludersPure A α ψ) rest]
    change probPure ψ A α * (⟪ludersPure A α ψ, listSeqKrausOp rest (ludersPure A α ψ)⟫_ℂ).re =
      (⟪ψ, (spectralProj A α * listSeqKrausOp rest * spectralProj A α) ψ⟫_ℂ).re
    by_cases h0 : spectralProj A α ψ = 0
    · have hp0 : probPure ψ A α = 0 := by rw [probPure_eq_norm_sq, h0, norm_zero, sq, mul_zero]
      rw [hp0, zero_mul, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, map_zero,
        inner_zero_right, Complex.zero_re]
    · have hnorm : ‖spectralProj A α ψ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hsym := spectralProj_isSymmetric A α
      rw [ludersPure_def, map_smul, inner_smul_left, inner_smul_right, map_inv₀,
        Complex.conj_ofReal]
      have hconj : ⟪spectralProj A α ψ, listSeqKrausOp rest (spectralProj A α ψ)⟫_ℂ =
          ⟪ψ, (spectralProj A α * listSeqKrausOp rest * spectralProj A α) ψ⟫_ℂ := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym]
      rw [hconj, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
        probPure_eq_norm_sq, ← sq, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnorm),
        one_mul]

/-- `listSeqProbPure` is always nonnegative. -/
lemma listSeqProbPure_nonneg (ψ : H) (L : List ((H →ₗ[ℂ] H) × ℝ)) :
    0 ≤ listSeqProbPure ψ L := by
  rw [listSeqProbPure_eq_inner]
  simpa using (listSeqKrausOp_isPositive L).re_inner_nonneg_right ψ

/-- For a pairwise commuting list of spectral projections, `listSeqKrausOp L` simplifies to the
single ordered product $\prod_{i=1}^m \hat{\Pi}(\hat{A}_i = \alpha_i)$. -/
theorem listSeqKrausOp_eq_prod :
    ∀ L : List ((H →ₗ[ℂ] H) × ℝ),
      (∀ p ∈ L, ∀ q ∈ L, Commute (spectralProj p.1 p.2) (spectralProj q.1 q.2)) →
      listSeqKrausOp L = (L.map (fun p ↦ spectralProj p.1 p.2)).prod
  | [], _ => rfl
  | (A, α) :: rest, hcomm => by
    have hrest : ∀ p ∈ rest, ∀ q ∈ rest, Commute (spectralProj p.1 p.2) (spectralProj q.1 q.2) :=
      fun p hp q hq ↦ hcomm p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have hhead : Commute (listSeqKrausOp rest) (spectralProj A α) := by
      rw [listSeqKrausOp_eq_prod rest hrest]
      refine Commute.list_prod_left _ _ fun X hX ↦ ?_
      rcases List.mem_map.mp hX with ⟨q, hq, rfl⟩
      exact hcomm q (List.mem_cons_of_mem _ hq) (A, α) List.mem_cons_self
    change spectralProj A α * listSeqKrausOp rest * spectralProj A α =
      spectralProj A α * (rest.map (fun p ↦ spectralProj p.1 p.2)).prod
    rw [mul_assoc, hhead.eq, ← mul_assoc, (spectralProj_isIdempotentElem A α).eq,
      listSeqKrausOp_eq_prod rest hrest]

/-- When observables in `L` pairwise commute and are symmetric,
$P_\psi[\vec{A}=\vec{\alpha}] = \langle \psi \mid \prod_{i=1}^m \hat{\Pi}(\hat{A}_i=\alpha_i)
\mid \psi \rangle$. -/
theorem listSeqProbPure_eq_inner_prod (ψ : H) (L : List ((H →ₗ[ℂ] H) × ℝ))
    (hsymm : ∀ p ∈ L, p.1.IsSymmetric)
    (hcomm : ∀ p ∈ L, ∀ q ∈ L, Commute p.1 q.1) :
    listSeqProbPure ψ L =
      (⟪ψ, (L.map (fun p ↦ spectralProj p.1 p.2)).prod ψ⟫_ℂ).re := by
  rw [listSeqProbPure_eq_inner, listSeqKrausOp_eq_prod L]
  intro p hp q hq
  by_cases hp_sp : p.2 ∈ realSpectrum p.1
  · by_cases hq_sp : q.2 ∈ realSpectrum q.1
    · exact (commute_iff_forall_spectralProj (hsymm p hp) (hsymm q hq)).mp
        (hcomm p hp q hq) p.2 hp_sp q.2 hq_sp
    · rw [spectralProj_eq_zero_of_notMem hq_sp]
      exact Commute.zero_right _
  · rw [spectralProj_eq_zero_of_notMem hp_sp]
    exact Commute.zero_left _

private lemma list_prod_perm_eq {R : Type*} [Monoid R] :
    ∀ {l₁ l₂ : List R}, l₁.Perm l₂ →
      (∀ x ∈ l₁, ∀ y ∈ l₁, Commute x y) →
      l₁.prod = l₂.prod
  | _, _, .nil, _ => rfl
  | _, _, .cons x hperm, hcomm => by
    simp only [List.prod_cons]
    congr 1
    exact list_prod_perm_eq hperm fun a ha b hb ↦
      hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  | _, _, .swap x y l, hcomm => by
    simp only [List.prod_cons, ← mul_assoc]
    have hxy : Commute x y := hcomm x (List.mem_cons_of_mem _ List.mem_cons_self)
      y List.mem_cons_self
    rw [hxy.eq]
  | _, _, .trans h₁ h₂, hcomm => by
    have hcomm' : ∀ x ∈ _, ∀ y ∈ _, Commute x y := fun x hx y hy ↦
      hcomm x (h₁.mem_iff.mpr hx) y (h₁.mem_iff.mpr hy)
    exact (list_prod_perm_eq h₁ hcomm).trans (list_prod_perm_eq h₂ hcomm')

/-- Permutation invariance of multi-observable sequential probabilities for pairwise commuting
observables. -/
theorem listSeqProbPure_perm (ψ : H) {l₁ l₂ : List ((H →ₗ[ℂ] H) × ℝ)} (hperm : l₁.Perm l₂)
    (hsymm : ∀ p ∈ l₁, p.1.IsSymmetric)
    (hcomm : ∀ p ∈ l₁, ∀ q ∈ l₁, Commute p.1 q.1) :
    listSeqProbPure ψ l₁ = listSeqProbPure ψ l₂ := by
  have hsymm₂ : ∀ p ∈ l₂, p.1.IsSymmetric := fun p hp ↦ hsymm p (hperm.mem_iff.mpr hp)
  have hcomm₂ : ∀ p ∈ l₂, ∀ q ∈ l₂, Commute p.1 q.1 := fun p hp q hq ↦
    hcomm p (hperm.mem_iff.mpr hp) q (hperm.mem_iff.mpr hq)
  rw [listSeqProbPure_eq_inner_prod ψ l₁ hsymm hcomm,
    listSeqProbPure_eq_inner_prod ψ l₂ hsymm₂ hcomm₂]
  have hprod : (l₁.map (fun p ↦ spectralProj p.1 p.2)).prod =
      (l₂.map (fun p ↦ spectralProj p.1 p.2)).prod := by
    refine list_prod_perm_eq
      (hperm.map (fun p : (H →ₗ[ℂ] H) × ℝ ↦ spectralProj p.1 p.2)) fun X hX Y hY ↦ ?_
    rcases List.mem_map.mp hX with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hY with ⟨q, hq, rfl⟩
    by_cases hp_sp : p.2 ∈ realSpectrum p.1
    · by_cases hq_sp : q.2 ∈ realSpectrum q.1
      · exact (commute_iff_forall_spectralProj (hsymm p hp) (hsymm q hq)).mp
          (hcomm p hp q hq) p.2 hp_sp q.2 hq_sp
      · rw [spectralProj_eq_zero_of_notMem hq_sp]
        exact Commute.zero_right _
    · rw [spectralProj_eq_zero_of_notMem hp_sp]
      exact Commute.zero_left _
  rw [hprod]

/-- Marginalization (`non-disturbance`) when summing over all eigenvalues of the leading
observable `B` in a commuting list. -/
theorem sum_listSeqProbPure_cons (ψ : H) (B : H →ₗ[ℂ] H) (hB : B.IsSymmetric)
    (L : List ((H →ₗ[ℂ] H) × ℝ)) (hsymm : ∀ p ∈ L, p.1.IsSymmetric)
    (hcommL : ∀ p ∈ L, ∀ q ∈ L, Commute p.1 q.1)
    (hcommB : ∀ p ∈ L, Commute B p.1) :
    ∑ β ∈ realSpectrum B, listSeqProbPure ψ ((B, β) :: L) = listSeqProbPure ψ L := by
  have hterm (β : ℝ) :
      listSeqProbPure ψ ((B, β) :: L) =
        (⟪ψ, (spectralProj B β * (L.map (fun p ↦ spectralProj p.1 p.2)).prod) ψ⟫_ℂ).re := by
    rw [listSeqProbPure_eq_inner_prod ψ ((B, β) :: L)]
    · simp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpL
      · exact hB
      · exact hsymm p hpL
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hpL <;> rcases List.mem_cons.mp hq with rfl | hqL
      · exact Commute.refl _
      · exact hcommB q hqL
      · exact (hcommB p hpL).symm
      · exact hcommL p hpL q hqL
  simp_rw [hterm]
  rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, ← Finset.sum_mul,
    sum_spectralProj_eq_one hB, one_mul, listSeqProbPure_eq_inner_prod ψ L hsymm hcommL]

/-- Connecting `seqProbPure` and two-element `listSeqProbPure`. -/
lemma listSeqProbPure_pair (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) (B : H →ₗ[ℂ] H) (β : ℝ) :
    listSeqProbPure ψ [(A, α), (B, β)] = seqProbPure ψ A α B β := by
  rw [listSeqProbPure_cons, listSeqProbPure_cons, listSeqProbPure_nil, seqProbPure_def,
    condProbPure_def]
  by_cases h0 : spectralProj B β (ludersPure A α ψ) = 0
  · have hp0 : probPure (ludersPure A α ψ) B β = 0 := by
      rw [probPure_eq_norm_sq, h0, norm_zero, sq, mul_zero]
    rw [hp0, zero_mul, mul_zero]
  · have hpos : 0 < probPure (ludersPure A α ψ) B β :=
      (probPure_pos_iff (ludersPure A α ψ) B β).mpr h0
    have hn : QuantumInformation.IsNormalizedState (ludersPure B β (ludersPure A α ψ)) :=
      isNormalizedState_ludersPure hpos
    have hinner : (⟪ludersPure B β (ludersPure A α ψ),
        ludersPure B β (ludersPure A α ψ)⟫_ℂ).re = 1 := by
      rw [hn.inner_self_eq_one, Complex.one_re]
    rw [hinner, mul_one]

end MultiStepSequential

end Papers.arxiv_2502_00546
