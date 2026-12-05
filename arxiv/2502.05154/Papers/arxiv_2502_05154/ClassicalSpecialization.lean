module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Heisenberg-Robertson-Schrodinger Uncertainty Principles", arXiv:2502.05154 (v1),
   https://arxiv.org/abs/2502.05154. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05154.NoncommutativeUncertainty

/-!
# Classical Hilbert Space Specialization (`A = ℂ`)

This module formalizes the classical Heisenberg–Robertson uncertainty principle (Theorem 1.1,
Eq. (1)) and Heisenberg–Robertson–Schrödinger uncertainty principle (Theorem 1.2) on complex
Hilbert spaces from Section 1 of K. Mahesh Krishna, *Noncommutative
Heisenberg-Robertson-Schrodinger Uncertainty Principles* (`arXiv:2502.05154v1`), and derives
them as the `A = ℂ` specialization of Theorem 2.1 and Corollary 2.2.

## Main declarations

* `Papers.arxiv_2502_05154.hilbertUncertainty`: classical uncertainty
  `Δ_h(A) := ‖A h - ⟪A h, h⟫_ℂ • h‖` on a complex Hilbert space `H`.
* `Papers.arxiv_2502_05154.hilbertUncertainty_eq_normUncertainty`: identification with
  `normUncertainty ℂ A h hh` when `A` is self-adjoint.
* `Papers.arxiv_2502_05154.hilbertUncertainty_eq_sqrt_norm_sq_sub`: variance formula
  `Δ_h(A) = √(‖A h‖ ^ 2 - (⟪A h, h⟫_ℂ).re ^ 2)` for unit vectors `‖h‖ = 1`.
* `Papers.arxiv_2502_05154.theorem_1_1_heisenberg_robertson`: Theorem 1.1 (Eq. (1)).
* `Papers.arxiv_2502_05154.theorem_1_2_schrodinger`: Theorem 1.2.

## Source correspondence

* `NON_HEISENBERG.tex` (`arXiv:2502.05154v1`):
  - Classical uncertainty definition (lines 106–109): `hilbertUncertainty`,
    `hilbertUncertainty_eq_sqrt_norm_sq_sub`.
  - Theorem 1.1 (Eq. (1), lines 111–116): `theorem_1_1_heisenberg_robertson`.
  - Theorem 1.2 (lines 118–126): `theorem_1_2_schrodinger`.
  - Abstract reduction statement (line 96): derivation from `corollary_2_2_iv` and
    `theorem_2_1_v_first`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace LinearPMap

namespace Papers.arxiv_2502_05154

section HilbertSpaceUncertainty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫_H" => @Inner.inner ℂ H InnerProductSpace.toInner x y

/-- Classical uncertainty `Δ_h(A) := ‖A h - ⟪A h, h⟫_ℂ • h‖` of a partially defined operator
`A : H →ₗ.[ℂ] H` at `h ∈ 𝒟(A)` (Section 1, line 108). -/
noncomputable def hilbertUncertainty (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) : ℝ :=
  ‖A ⟨h, hh⟩ - ⟪A ⟨h, hh⟩, h⟫_H • h‖

omit [CompleteSpace H] in
lemma hilbertUncertainty_def (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) :
    hilbertUncertainty A h hh = ‖A ⟨h, hh⟩ - ⟪A ⟨h, hh⟩, h⟫_H • h‖ := rfl

/-- For a self-adjoint operator `A` on `H`, `⟪A h, h⟫_ℂ` is real (`star z = z`). -/
lemma isSelfAdjoint_hilbert_inner_self {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    IsSelfAdjoint ⟪A ⟨h, hh⟩, h⟫_H := by
  let : LeftCStarModule ℂ H := LeftCStarModule.ofInnerProductSpace
  have hm := (isModuleSelfAdjoint_complex_iff_isSelfAdjoint A).mpr hA
  have h1 := isSelfAdjoint_inner_apply_self ℂ hm.symm hh
  change star ⟪h, A ⟨h, hh⟩⟫_H = ⟪h, A ⟨h, hh⟩⟫_H at h1
  rw [Complex.star_def, inner_conj_symm] at h1
  rw [IsSelfAdjoint, Complex.star_def, inner_conj_symm]
  exact h1.symm

/-- For a self-adjoint operator `A` on `H`, `hilbertUncertainty A h hh` coincides with
`normUncertainty ℂ A h hh` with respect to `LeftCStarModule.ofInnerProductSpace`. -/
theorem hilbertUncertainty_eq_normUncertainty {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    hilbertUncertainty A h hh =
      (by
        let : LeftCStarModule ℂ H := LeftCStarModule.ofInnerProductSpace
        exact normUncertainty ℂ A h hh) := by
  have hre : ⟪h, A ⟨h, hh⟩⟫_H = ⟪A ⟨h, hh⟩, h⟫_H := by
    have hs := (isSelfAdjoint_hilbert_inner_self hA hh).star_eq
    rwa [Complex.star_def, inner_conj_symm] at hs
  rw [hilbertUncertainty_def, normUncertainty_def, centeredVec_def]
  change ‖A ⟨h, hh⟩ - ⟪A ⟨h, hh⟩, h⟫_H • h‖ = ‖A ⟨h, hh⟩ - ⟪h, A ⟨h, hh⟩⟫_H • h‖
  rw [hre]

omit [CompleteSpace H] in
/-- Unit norm `‖h‖ = 1` in `H` is equivalent to `inner ℂ h h = 1`. -/
lemma norm_eq_one_iff_leftInner_eq_one {h : H} :
    ‖h‖ = 1 ↔ @inner ℂ H LeftCStarModule.ofInnerProductSpace.toInner h h = 1 := by
  change ‖h‖ = 1 ↔ ⟪h, h⟫_H = 1
  rw [inner_self_eq_norm_sq_to_K]
  constructor
  · intro hn
    simp [hn]
  · intro h1
    have h1' : ‖h‖ ^ 2 = 1 := by
      have h1c : ((‖h‖ ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast
        exact h1
      exact_mod_cast h1c
    rw [sq_eq_one_iff] at h1'
    rcases h1' with hpos | hneg
    · exact hpos
    · linarith [norm_nonneg h]

/-- Variance identity `Δ_h(A) = √(‖A h‖ ^ 2 - (⟪A h, h⟫_ℂ).re ^ 2)` for self-adjoint `A` and
unit vector `‖h‖ = 1` (Section 1, line 108). -/
theorem hilbertUncertainty_eq_sqrt_norm_sq_sub {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) (hh1 : ‖h‖ = 1) :
    hilbertUncertainty A h hh = √(‖A ⟨h, hh⟩‖ ^ 2 - (⟪A ⟨h, hh⟩, h⟫_H).re ^ 2) := by
  let : LeftCStarModule ℂ H := LeftCStarModule.ofInnerProductSpace
  have hm := (isModuleSelfAdjoint_complex_iff_isSelfAdjoint A).mpr hA
  have hx1 : inner ℂ h h = 1 := norm_eq_one_iff_leftInner_eq_one.mp hh1
  have hsq := normUncertainty_sq_eq ℂ hm.symm hh hx1
  rw [← hilbertUncertainty_eq_normUncertainty hA hh] at hsq
  have hdiff :
      inner ℂ (A ⟨h, hh⟩) (A ⟨h, hh⟩) - inner ℂ (A ⟨h, hh⟩) h ^ 2 =
        ((‖A ⟨h, hh⟩‖ ^ 2 - (⟪A ⟨h, hh⟩, h⟫_H).re ^ 2 : ℝ) : ℂ) := by
    change ⟪A ⟨h, hh⟩, A ⟨h, hh⟩⟫_H - ⟪h, A ⟨h, hh⟩⟫_H ^ 2 = _
    have hre : ⟪h, A ⟨h, hh⟩⟫_H = ⟪A ⟨h, hh⟩, h⟫_H := by
      have hs := (isSelfAdjoint_hilbert_inner_self hA hh).star_eq
      rwa [Complex.star_def, inner_conj_symm] at hs
    have him : (⟪A ⟨h, hh⟩, h⟫_H).im = 0 :=
      Complex.conj_eq_iff_im.mp (isSelfAdjoint_hilbert_inner_self hA hh).star_eq
    rw [hre, inner_self_eq_norm_sq_to_K]
    apply Complex.ext
    · simp [sq, him]
    · simp [sq, him]
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at hsq
  have hnonneg : 0 ≤ ‖A ⟨h, hh⟩‖ ^ 2 - (⟪A ⟨h, hh⟩, h⟫_H).re ^ 2 := by
    have h0 := inner_apply_sub_sq_nonneg ℂ hm.symm hh hx1
    rw [hdiff] at h0
    exact RCLike.ofReal_nonneg.mp h0
  rw [abs_of_nonneg hnonneg] at hsq
  calc hilbertUncertainty A h hh = √(hilbertUncertainty A h hh ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √(‖A ⟨h, hh⟩‖ ^ 2 - (⟪A ⟨h, hh⟩, h⟫_H).re ^ 2) := by rw [hsq]

/-- **Theorem 1.1 (Eq. (1), Heisenberg–Robertson Uncertainty Principle)**:
for self-adjoint operators `A, B` on a complex Hilbert space `H` and `h ∈ 𝒟(AB) ∩ 𝒟(BA)`
with `‖h‖ = 1`,
`(1/2)|⟪[A,B]h, h⟫| ≤ Δ_h(A) Δ_h(B) ≤ (1/4)(Δ_h(A) + Δ_h(B))^2 ≤ (1/2)(Δ_h(A)^2 + Δ_h(B)^2)`. -/
theorem theorem_1_1_heisenberg_robertson {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {h : H} (hh : h ∈ (opComm A B).domain) (hh1 : ‖h‖ = 1) :
    (1 / 2 : ℝ) * ‖⟪opComm A B ⟨h, hh⟩, h⟫_H‖ ≤
        hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right *
          hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right ∧
      hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right *
          hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right ≤
        (1 / 4 : ℝ) *
          (hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right +
            hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right) ^ 2 ∧
      (1 / 4 : ℝ) *
          (hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right +
            hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right) ^ 2 ≤
        (1 / 2 : ℝ) *
          (hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right ^ 2 +
            hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right ^ 2) := by
  let : LeftCStarModule ℂ H := LeftCStarModule.ofInnerProductSpace
  have hmA := (isModuleSelfAdjoint_complex_iff_isSelfAdjoint A).mpr hA
  have hmB := (isModuleSelfAdjoint_complex_iff_isSelfAdjoint B).mpr hB
  have hx1 : inner ℂ h h = 1 := norm_eq_one_iff_leftInner_eq_one.mp hh1
  have hcor := corollary_2_2_iv ℂ (fun _ _ ↦ Commute.all _ _) hmA.symm hmB.symm hh hx1
  rw [← hilbertUncertainty_eq_normUncertainty hA (OpMulMem.ofMem hh.2).mem_right,
    ← hilbertUncertainty_eq_normUncertainty hB (OpMulMem.ofMem hh.1).mem_right] at hcor
  have hcomm_norm :
      ‖inner ℂ (opComm A B ⟨h, hh⟩) h‖ = ‖⟪opComm A B ⟨h, hh⟩, h⟫_H‖ := by
    change ‖⟪h, opComm A B ⟨h, hh⟩⟫_H‖ = ‖⟪opComm A B ⟨h, hh⟩, h⟫_H‖
    rw [← inner_conj_symm (opComm A B ⟨h, hh⟩) h, RCLike.norm_conj]
  rw [hcomm_norm] at hcor
  refine ⟨hcor, ?_, ?_⟩
  · have hsq : 0 ≤ (hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right -
        hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right) ^ 2 := sq_nonneg _
    linarith
  · have hsq : 0 ≤ (hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right -
        hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right) ^ 2 := sq_nonneg _
    linarith

/-- **Theorem 1.2 (Heisenberg–Robertson–Schrödinger Uncertainty Principle)**:
for self-adjoint operators `A, B` on a complex Hilbert space `H` and `h ∈ 𝒟(AB) ∩ 𝒟(BA)`
with `‖h‖ = 1`:
1. `Δ_h(A) Δ_h(B) ≥ |⟪Ah, Bh⟫ - ⟪Ah, h⟫ ⟪Bh, h⟫|`,
2. `|⟪Ah, Bh⟫ - ⟪Ah, h⟫ ⟪Bh, h⟫| = (1/2) √(|⟪{A,B}h, h⟫ - 2⟪Ah, h⟫ ⟪Bh, h⟫|^2 + |⟪[A,B]h, h⟫|^2)`,
3. `|⟪{A,B}h, h⟫ - 2⟪Ah, h⟫ ⟪Bh, h⟫|^2 + |⟪[A,B]h, h⟫|^2 =
    ((⟪{A,B}h, h⟫ - 2⟪Ah, h⟫ ⟪Bh, h⟫)^2 - ⟪[A,B]h, h⟫^2).re`. -/
theorem theorem_1_2_schrodinger {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {h : H} (hh : h ∈ (opComm A B).domain) (hh1 : ‖h‖ = 1) :
    ‖⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H -
          ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
            ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H‖ ≤
        hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right *
          hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right ∧
      ‖⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H -
          ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
            ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H‖ =
        (1 / 2 : ℝ) *
          √(‖⟪opAntiComm A B ⟨h, hh⟩, h⟫_H -
              2 * (⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
                ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H)‖ ^ 2 +
            ‖⟪opComm A B ⟨h, hh⟩, h⟫_H‖ ^ 2) ∧
      ‖⟪opAntiComm A B ⟨h, hh⟩, h⟫_H -
          2 * (⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
            ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H)‖ ^ 2 +
        ‖⟪opComm A B ⟨h, hh⟩, h⟫_H‖ ^ 2 =
        ((⟪opAntiComm A B ⟨h, hh⟩, h⟫_H -
            2 * (⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
              ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H)) ^ 2 -
          ⟪opComm A B ⟨h, hh⟩, h⟫_H ^ 2).re := by
  let : LeftCStarModule ℂ H := LeftCStarModule.ofInnerProductSpace
  have hmA := (isModuleSelfAdjoint_complex_iff_isSelfAdjoint A).mpr hA
  have hmB := (isModuleSelfAdjoint_complex_iff_isSelfAdjoint B).mpr hB
  have hx1 : inner ℂ h h = 1 := norm_eq_one_iff_leftInner_eq_one.mp hh1
  set z : ℂ :=
    ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H -
      ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H * ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H
  set anti : ℂ :=
    ⟪opAntiComm A B ⟨h, hh⟩, h⟫_H -
      2 * (⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H)
  set comm : ℂ := ⟪opComm A B ⟨h, hh⟩, h⟫_H
  change ‖z‖ ≤
      hilbertUncertainty A h (OpMulMem.ofMem hh.2).mem_right *
        hilbertUncertainty B h (OpMulMem.ofMem hh.1).mem_right ∧
    ‖z‖ = (1 / 2 : ℝ) * √(‖anti‖ ^ 2 + ‖comm‖ ^ 2) ∧
    ‖anti‖ ^ 2 + ‖comm‖ ^ 2 = (anti ^ 2 - comm ^ 2).re
  have h1 := theorem_2_1_v_first ℂ hmB.symm (OpMulMem.ofMem hh.2).mem_right
    (OpMulMem.ofMem hh.1).mem_right hx1
  rw [← hilbertUncertainty_eq_normUncertainty hA (OpMulMem.ofMem hh.2).mem_right,
    ← hilbertUncertainty_eq_normUncertainty hB (OpMulMem.ofMem hh.1).mem_right] at h1
  have hstar_z :
      star z =
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H -
          ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H *
            ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H := by
    simp only [z, star_sub, star_mul]
    rw [(isSelfAdjoint_hilbert_inner_self hA _).star_eq,
      (isSelfAdjoint_hilbert_inner_self hB _).star_eq,
      Complex.star_def, inner_conj_symm]
  have hreA : ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H =
      ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H := by
    have hs := (isSelfAdjoint_hilbert_inner_self hA (OpMulMem.ofMem hh.2).mem_right).star_eq
    rwa [Complex.star_def, inner_conj_symm] at hs
  have hreB : ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H =
      ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H := by
    have hs := (isSelfAdjoint_hilbert_inner_self hB (OpMulMem.ofMem hh.1).mem_right).star_eq
    rwa [Complex.star_def, inner_conj_symm] at hs
  have hnorm_z :
      ‖inner ℂ (A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩)
          (B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩) -
        inner ℂ (A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩) h *
          inner ℂ (B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩) h‖ = ‖z‖ := by
    change ‖⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩,
          A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H -
        ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H *
          ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H‖ = ‖z‖
    have hmul : ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H =
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H *
          ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H := mul_comm _ _
    rw [hreA, hreB, hmul, ← hstar_z, norm_star]
  rw [hnorm_z] at h1
  have hadd_mod := inner_centeredVec_add_swap ℂ hmA.symm hmB.symm hh hx1
  have hsub_mod := inner_centeredVec_sub_swap ℂ hmA.symm hmB.symm hh hx1
  rw [inner_centeredVec_cross ℂ hmB.symm (OpMulMem.ofMem hh.2).mem_right
      (OpMulMem.ofMem hh.1).mem_right hx1,
    inner_centeredVec_cross ℂ hmA.symm (OpMulMem.ofMem hh.1).mem_right
      (OpMulMem.ofMem hh.2).mem_right hx1] at hadd_mod hsub_mod
  have hanti_eq : z + star z = anti := by
    change (⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩,
          A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H -
        ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H *
          ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H) +
      (⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩,
          B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H -
        ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H *
          ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H) =
      ⟪h, opAntiComm A B ⟨h, hh⟩⟫_H -
        ringAntiComm ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H
          ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H at hadd_mod
    have hmul : ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H =
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H *
          ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H := mul_comm _ _
    rw [hreA, hreB, hmul, ← hstar_z,
      ringAntiComm_of_commute (Commute.all (_ : ℂ) _)] at hadd_mod
    have hhop : ⟪opAntiComm A B ⟨h, hh⟩, h⟫_H = ⟪h, opAntiComm A B ⟨h, hh⟩⟫_H := by
      simp only [opAntiComm_apply, inner_add_left, inner_add_right]
      have h1_symm := hmA.symm ⟨B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩,
        (OpMulMem.ofMem hh.1).mem_left⟩ ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩
      have h2_symm := hmB.symm ⟨A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩,
        (OpMulMem.ofMem hh.2).mem_left⟩ ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩
      have h3_symm := hmA.symm ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩
        ⟨B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, (OpMulMem.ofMem hh.1).mem_left⟩
      have h4_symm := hmB.symm ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩
        ⟨A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, (OpMulMem.ofMem hh.2).mem_left⟩
      have hres := (congrArg₂ (· + ·) (h1_symm.trans h4_symm) (h2_symm.trans h3_symm)).trans
        (add_comm _ _)
      exact hres.symm
    have hhop' : ⟪h, opAntiComm A B ⟨h, hh⟩⟫_H = ⟪opAntiComm A B ⟨h, hh⟩, h⟫_H := hhop.symm
    rw [hhop', ← hmul, add_comm] at hadd_mod
    exact hadd_mod
  have hcomm_eq : star z - z = comm := by
    change (⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩,
          A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H -
        ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H *
          ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H) -
      (⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩,
          B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H -
        ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H *
          ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H) =
      -(⟪h, opComm A B ⟨h, hh⟩⟫_H +
        ringComm ⟪h, A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩⟫_H
          ⟪h, B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩⟫_H) at hsub_mod
    have hop_comm : ⟪h, opComm A B ⟨h, hh⟩⟫_H = star ⟪opComm A B ⟨h, hh⟩, h⟫_H := by
      rw [Complex.star_def, inner_conj_symm]
    have hmul : ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H *
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H =
        ⟪B ⟨h, (OpMulMem.ofMem hh.1).mem_right⟩, h⟫_H *
          ⟪A ⟨h, (OpMulMem.ofMem hh.2).mem_right⟩, h⟫_H := mul_comm _ _
    rw [hreA, hreB, hmul, ← hstar_z, ← hmul, hop_comm,
      ringComm_of_commute (Commute.all (_ : ℂ) _), add_zero] at hsub_mod
    change star z - z = -star comm at hsub_mod
    have h1' := congrArg star hsub_mod
    simp only [star_sub, star_neg, star_star] at h1'
    calc star z - z = -(z - star z) := by ring
      _ = -(-comm) := by rw [h1']
      _ = comm := neg_neg comm
  have hnorm_id :
      ‖z + star z‖ ^ 2 + ‖star z - z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    have hre_z : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    have him_z : star z - z = ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [two_mul, sub_eq_add_neg]
    rw [hre_z, him_z, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre_id :
      ‖z + star z‖ ^ 2 + ‖star z - z‖ ^ 2 = ((z + star z) ^ 2 - (star z - z) ^ 2).re := by
    have hre_z : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    have him_z : star z - z = ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [two_mul, sub_eq_add_neg]
    rw [hnorm_id, Complex.sq_norm, Complex.normSq_apply, hre_z, him_z, mul_pow, Complex.I_sq,
      mul_neg_one, sub_neg_eq_add]
    norm_cast
    norm_num
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [← hanti_eq, ← hcomm_eq, hnorm_id]
    have h4 : √(4 * ‖z‖ ^ 2) = 2 * ‖z‖ := by
      calc √(4 * ‖z‖ ^ 2) = √((2 * ‖z‖) ^ 2) := by ring_nf
        _ = 2 * ‖z‖ := Real.sqrt_sq (by positivity)
    rw [h4]
    ring
  · rw [← hanti_eq, ← hcomm_eq]
    exact hre_id

end HilbertSpaceUncertainty

end Papers.arxiv_2502_05154
