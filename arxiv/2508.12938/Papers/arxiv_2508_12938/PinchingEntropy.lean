module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2508_12938.PinchingChannel

import PaperLib.Analysis.Matrix.LiebConcavity
import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Pinching Entropy Production, Majorization, Data-Processing Inequality, and `C^*(S)`

This module completes Appendix Sections 1–2 (`eqn17`–`eqn18`, `eqn39`–`eqn43`, `eqnB.23`, and
Properties 5–7) of Bhattacharyya–Chatterjee–Agrawal–Deb (`arXiv:2508.12938v1`).

1. **Repaired Property 7 & entropy production (`eqnB.23`)**: A pinching channel `Λ` commutes with
   the functional calculus of its own output, `Λ[cfc f (Λ[ρ])] = cfc f (Λ[ρ])` (repairing the
   erroneous `f(Λ[ρ]) = Λ[f(ρ)]` claim in Appendix Section 2). Together with self-adjointness,
   this proves `D(ρ ‖ Λ[ρ]) = S(Λ[ρ]) - S(ρ)` in both nats and bits and bridges the Stinespring
   entropy reduction `H(A_X | E)` to `D(ρ_AB ‖ Λ_X[ρ_AB])`.
2. **Properties 5–6 & unitary-averaging DPI**: Entropy non-decrease `S(ρ) ≤ S(Λ[ρ])`, Schur–Horn
   eigenvalue majorization `λ(Λ[ρ]) ≺ λ(ρ)`, unitary conjugation invariance of relative entropy,
   and the pinching data-processing inequality `D(Λ[ρ] ‖ Λ[σ]) ≤ D(ρ ‖ σ)` for all positive
   semidefinite matrices via unitary averaging `Λ[A] = 2^{-|ι|} ∑_s U_s A U_sᴴ` and boundary
   regularization `ρ + ε • 1`.
3. **Binary projective measurements (`IsBinaryProjMeas`)**: packaged predicate and projections
   for two-outcome orthogonal Hermitian projector families `{P 0, P 1}`.

## Main declarations

- `Papers.«arxiv-2508.12938».pinchingChannel_cfc_pinchingChannel`,
  `Papers.«arxiv-2508.12938».relativeEntropy_pinchingChannel_eq_sub`,
  `Papers.«arxiv-2508.12938».relativeEntropyBits_pinchingChannel_eq_sub`,
  `Papers.«arxiv-2508.12938».condEntropyBits_coherentMeas_eq_relativeEntropyBits`.
- `Papers.«arxiv-2508.12938».vonNeumannEntropy_le_pinchingChannel`,
  `Papers.«arxiv-2508.12938».vonNeumannEntropyBits_le_pinchingChannel`,
  `Papers.«arxiv-2508.12938».majorizedBy_eigenvalues₀_pinchingChannel`.
- `Papers.«arxiv-2508.12938».pinchingChannel_eq_avg_unitary`,
  `Papers.«arxiv-2508.12938».relativeEntropy_unitary_conj`,
  `Papers.«arxiv-2508.12938».relativeEntropy_pinchingChannel_le`,
  `Papers.«arxiv-2508.12938».relativeEntropyBits_pinchingChannel_le`,
  `Papers.«arxiv-2508.12938».IsBinaryProjMeas`.

## Source correspondence

- Appendix Section 2 (Properties 5–6, repaired Property 7, `eqn39`, `eqnB.23`):
  `pinchingChannel_cfc_pinchingChannel`, `relativeEntropy_pinchingChannel_eq_sub`,
  `relativeEntropyBits_pinchingChannel_eq_sub`, `vonNeumannEntropy_le_pinchingChannel`,
  `majorizedBy_eigenvalues₀_pinchingChannel`.
- Appendix Sections 1–3 (`eqn17`, `eqn83` DPI):
  `condEntropyBits_coherentMeas_eq_relativeEntropyBits`, `relativeEntropy_pinchingChannel_le`,
  `relativeEntropyBits_pinchingChannel_le`.

## Formalization notes

Pinching Property 7 (Appendix Section 2) asserts `f(Λ[ρ]) = Λ[f(ρ)]` for arbitrary measurable
`f`, which fails even for `f(t) = t^2` (see `README.md#formalization-notes`). What `eqnB.23`
requires is `Λ[f(Λ[ρ])] = f(Λ[ρ])`, formalized here as `pinchingChannel_cfc_pinchingChannel`.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938

/-! ### 1. Commutation, repaired Property 7, entropy production, and Property 5 -/

section EntropyProduction

variable {𝕜 d ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Each projector `P i` commutes with the pinched matrix `Λ[ρ]`. -/
theorem mul_pinchingChannel_comm [Fintype d] [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (i : ι) (ρ : Matrix d d 𝕜) :
    P i * pinchingChannel P ρ = pinchingChannel P ρ * P i := by
  have hL : P i * pinchingChannel P ρ = P i * ρ * P i := by
    simp only [pinchingChannel_def, Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · have hii : P i * P i = P i := by simpa using hOrth i i
      simp only [← Matrix.mul_assoc, hii]
    · intro j _ hji
      simp only [← Matrix.mul_assoc, hOrth i j, hji.symm, ↓reduceIte, Matrix.zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hR : pinchingChannel P ρ * P i = P i * ρ * P i := by
    simp only [pinchingChannel_def, Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · have hii : P i * P i = P i := by simpa using hOrth i i
      simp only [Matrix.mul_assoc, hii]
    · intro j _ hji
      simp only [Matrix.mul_assoc, hOrth j i, hji, ↓reduceIte, Matrix.mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact hL.trans hR.symm

/-- Functional calculus of `Λ[ρ]` commutes with every projector `P i`. -/
theorem cfc_pinchingChannel_mul_comm [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) (i : ι) :
    cfc f (pinchingChannel P ρ) * P i = P i * cfc f (pinchingChannel P ρ) :=
  (isHermitian_pinchingChannel hHerm hρ).cfc_mul_eq_mul_cfc
    (isHermitian_pinchingChannel hHerm hρ) (mul_pinchingChannel_comm hOrth i ρ).symm f

/-- **Repaired Property 7**: for any Hermitian matrix `ρ` and real function `f`, the pinching
channel leaves `cfc f (Λ[ρ])` invariant: `Λ[cfc f (Λ[ρ])] = cfc f (Λ[ρ])`. -/
theorem pinchingChannel_cfc_pinchingChannel [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    pinchingChannel P (cfc f (pinchingChannel P ρ)) = cfc f (pinchingChannel P ρ) :=
  pinchingChannel_eq_self_of_commute hOrth hSum (cfc_pinchingChannel_mul_comm hHerm hOrth hρ f)

/-- Trace reduction used in `eqnB.23`: `Re Tr(ρ * f(Λ[ρ])) = Re Tr(Λ[ρ] * f(Λ[ρ]))`. -/
theorem re_trace_mul_cfc_pinchingChannel [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (ρ * cfc f (pinchingChannel P ρ)).trace =
      RCLike.re (pinchingChannel P ρ * cfc f (pinchingChannel P ρ)).trace := by
  conv_lhs => rw [← pinchingChannel_cfc_pinchingChannel hHerm hOrth hSum hρ f]
  rw [trace_mul_pinchingChannel_eq]

/-- **Entropy-production relative entropy identity (`eqnB.23`, in nats)**: for any positive
semidefinite `ρ`, `D(ρ ‖ Λ[ρ]) = S(Λ[ρ]) - S(ρ)`. -/
theorem relativeEntropy_pinchingChannel_eq_sub [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) :
    Matrix.relativeEntropy ρ (pinchingChannel P ρ) =
      (((pinchingChannel P ρ).vonNeumannEntropy - ρ.vonNeumannEntropy : ℝ) : EReal) := by
  have hker := ker_pinchingChannel_le hHerm hSum hρ
  have hΛHerm := isHermitian_pinchingChannel hHerm hρ.isHermitian
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    re_trace_mul_cfc_pinchingChannel hHerm hOrth hSum hρ.isHermitian Real.log,
    hΛHerm.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  congr 1
  ring

/-- **Entropy-production identity (`eqnB.23`, finite bit-unit form)**:
`D_bits(ρ ‖ Λ[ρ]) = H(Λ[ρ]) - H(ρ)`. -/
theorem relativeEntropyBits_pinchingChannel_eq_sub [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) :
    relativeEntropyBits ρ (pinchingChannel P ρ) =
      vonNeumannEntropyBits (pinchingChannel P ρ) - vonNeumannEntropyBits ρ := by
  have hker := ker_pinchingChannel_le hHerm hSum hρ
  have h1 := relativeEntropyBitsE_eq_coe (ρ := ρ) (σ := pinchingChannel P ρ) hker
  have h2 := relativeEntropy_pinchingChannel_eq_sub hHerm hOrth hSum hρ
  rw [relativeEntropyBitsE_def, h2, ← EReal.coe_div] at h1
  have hval := EReal.coe_eq_coe_iff.mp h1
  rw [← hval, vonNeumannEntropyBits_def, vonNeumannEntropyBits_def]
  ring

/-- **Stinespring-to-pinching equivalence (`eqn17` + `eqnB.23` → `eqn43`)**:
`H(A_X | E) = D_bits(ρ_AB ‖ Λ_X[ρ_AB])`. -/
theorem condEntropyBits_coherentMeas_eq_relativeEntropyBits
    {dA dB dE : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dE] [DecidableEq dE]
    {P : Fin 2 → Matrix dA dA 𝕜} (hHerm : ∀ x, (P x).IsHermitian)
    (hOrth : ∀ x y, P x * P y = if x = y then P x else 0) (hSum : ∑ x : Fin 2, P x = 1)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    condEntropyRightGivenLeftBits
        (pureBipartiteState (coherentMeasMat P ψ)).partialTraceLeft =
      relativeEntropyBits (ψ * ψᴴ)
        (pinchingChannel (bipartitePinchingProj (dB := dB) P) (ψ * ψᴴ)) := by
  rw [condEntropyBits_coherentMeas_eq_pinching_delta hHerm hOrth hSum ψ]
  have hpsd : (ψ * ψᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same ψ
  exact (relativeEntropyBits_pinchingChannel_eq_sub
    (isHermitian_bipartitePinchingProj hHerm)
    (mul_bipartitePinchingProj hOrth)
    (sum_bipartitePinchingProj hSum) hpsd).symm

/-- **Property 5 (Entropy non-decrease, nats)**: `S(ρ) ≤ S(Λ[ρ])` for any positive
semidefinite matrix `ρ`. -/
theorem vonNeumannEntropy_le_pinchingChannel [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy ≤ (pinchingChannel P ρ).vonNeumannEntropy := by
  have hnn := hρ.relativeEntropy_nonneg (posSemidef_pinchingChannel hHerm hρ)
    (trace_pinchingChannel hOrth hSum ρ).symm
  rw [relativeEntropy_pinchingChannel_eq_sub hHerm hOrth hSum hρ, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, sub_nonneg] at hnn
  exact hnn

/-- **Property 5 (Entropy non-decrease, bits)**: `H(ρ) ≤ H(Λ[ρ])` for any positive
semidefinite matrix `ρ`. -/
theorem vonNeumannEntropyBits_le_pinchingChannel [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) :
    vonNeumannEntropyBits ρ ≤ vonNeumannEntropyBits (pinchingChannel P ρ) := by
  rw [vonNeumannEntropyBits_def, vonNeumannEntropyBits_def]
  exact div_le_div_of_nonneg_right (vonNeumannEntropy_le_pinchingChannel hHerm hOrth hSum hρ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

end EntropyProduction

/-! ### 2. Unitary averaging representation, Property 6 (majorization), and pinching DPI -/

section MajorizationAndDPI

variable {𝕜 d ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Sign-flipping unitary `U_s = ∑ i, (±1) • P i` associated with a sign assignment
`s : ι → Bool`. -/
def pinchingUnitary (P : ι → Matrix d d 𝕜) (s : ι → Bool) : Matrix d d 𝕜 :=
  ∑ i : ι, (if s i then (1 : 𝕜) else -1) • P i

theorem pinchingUnitary_def (P : ι → Matrix d d 𝕜) (s : ι → Bool) :
    pinchingUnitary P s = ∑ i : ι, (if s i then (1 : 𝕜) else -1) • P i := by rfl

theorem isHermitian_pinchingUnitary {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (s : ι → Bool) : (pinchingUnitary P s).IsHermitian := by
  rw [Matrix.IsHermitian, pinchingUnitary_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (hHerm i).eq]
  cases s i <;> simp

theorem pinchingUnitary_mul_self [Fintype d] [DecidableEq d] [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (hSum : ∑ i : ι, P i = 1)
    (s : ι → Bool) : pinchingUnitary P s * pinchingUnitary P s = 1 := by
  rw [pinchingUnitary_def, Finset.sum_mul]
  calc
    ∑ i : ι, ((if s i then (1 : 𝕜) else -1) • P i) * ∑ j : ι,
        (if s j then (1 : 𝕜) else -1) • P j
        = ∑ i : ι, ∑ j : ι,
            ((if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)) • (P i * P j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ i : ι, ((if s i then (1 : 𝕜) else -1) * (if s i then (1 : 𝕜) else -1)) •
          (P i * P i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            simp [hOrth i j, hji.symm]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
    _ = ∑ i : ι, P i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hii : P i * P i = P i := by simpa using hOrth i i
          cases s i <;> simp [hii]
    _ = 1 := hSum

theorem pinchingUnitary_mem_unitaryGroup [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) (s : ι → Bool) :
    pinchingUnitary P s ∈ Matrix.unitaryGroup d 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (pinchingUnitary P s) = pinchingUnitary P s := by
    simpa only [Matrix.star_eq_conjTranspose] using (isHermitian_pinchingUnitary hHerm s).eq
  rw [hstar]
  exact pinchingUnitary_mul_self hOrth hSum s

private lemma sum_sign_pair_eq [DecidableEq ι] (i j : ι) :
    ∑ s : ι → Bool, ((if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)) =
      if i = j then (Fintype.card (ι → Bool) : 𝕜) else 0 := by
  split_ifs with hij
  · subst hij
    have h1 : ∀ s : ι → Bool,
        ((if s i then (1 : 𝕜) else -1) * (if s i then (1 : 𝕜) else -1)) = 1 := fun s ↦ by
      cases s i <;> norm_num
    simp [h1]
  · let τ : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun s ↦ Function.update s i (!s i)
        invFun := fun s ↦ Function.update s i (!s i)
        left_inv := fun s ↦ by
          ext k
          by_cases hk : k = i <;> simp [hk]
        right_inv := fun s ↦ by
          ext k
          by_cases hk : k = i <;> simp [hk] }
    have hτ (s : ι → Bool) (k : ι) : τ s k = Function.update s i (!s i) k := rfl
    have hflip : ∀ s : ι → Bool,
        (if (τ s) i then (1 : 𝕜) else -1) * (if (τ s) j then (1 : 𝕜) else -1) =
          -((if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)) := fun s ↦ by
      rw [hτ s i, hτ s j, Function.update_self, Function.update_of_ne (Ne.symm hij)]
      cases s i <;> cases s j <;> norm_num
    set S : 𝕜 := ∑ s : ι → Bool, (if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)
    have hsum : S = -S := by
      calc
        S = ∑ s : ι → Bool,
              (if (τ s) i then (1 : 𝕜) else -1) * (if (τ s) j then (1 : 𝕜) else -1) :=
            (Equiv.sum_comp τ _).symm
        _ = ∑ s : ι → Bool,
              -((if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)) := by
            refine Finset.sum_congr rfl fun s _ ↦ hflip s
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : 𝕜) * S = 0 := by
      calc
        (2 : 𝕜) * S = S + S := two_mul S
        _ = S + -S := congrArg (S + ·) hsum
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Unitary averaging identity**: any pinching channel is the uniform mixture of unitary
conjugations by `pinchingUnitary P s` over `s : ι → Bool`. -/
theorem pinchingChannel_eq_avg_unitary [Fintype d] [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hHerm : ∀ i, (P i).IsHermitian) (A : Matrix d d 𝕜) :
    pinchingChannel P A =
      (Fintype.card (ι → Bool) : ℝ)⁻¹ •
        ∑ s : ι → Bool, pinchingUnitary P s * A * (pinchingUnitary P s)ᴴ := by
  have hcard : (Fintype.card (ι → Bool) : 𝕜) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum :
      ∑ s : ι → Bool, pinchingUnitary P s * A * (pinchingUnitary P s)ᴴ =
        (Fintype.card (ι → Bool) : 𝕜) • pinchingChannel P A := by
    calc
      ∑ s : ι → Bool, pinchingUnitary P s * A * (pinchingUnitary P s)ᴴ
          = ∑ s : ι → Bool, (∑ i : ι, (if s i then (1 : 𝕜) else -1) • P i) * A *
              (∑ j : ι, (if s j then (1 : 𝕜) else -1) • P j) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [(isHermitian_pinchingUnitary hHerm s).eq, pinchingUnitary_def]
      _ = ∑ s : ι → Bool, ∑ i : ι, ∑ j : ι,
            ((if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)) •
              (P i * A * P j) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ∑ i : ι, ∑ j : ι,
            (∑ s : ι → Bool, (if s i then (1 : 𝕜) else -1) * (if s j then (1 : 𝕜) else -1)) •
              (P i * A * P j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_smul]
      _ = ∑ i : ι, (Fintype.card (ι → Bool) : 𝕜) • (P i * A * P i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [sum_sign_pair_eq (𝕜 := 𝕜)]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              simp [hji.symm]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
      _ = (Fintype.card (ι → Bool) : 𝕜) • pinchingChannel P A := by
            rw [pinchingChannel_def, Finset.smul_sum]
  rw [hsum, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, RCLike.ofReal_inv,
    RCLike.ofReal_natCast, inv_mul_cancel₀ hcard, one_smul]

/-- **Property 6 (Schur–Horn eigenvalue majorization)**: for any Hermitian matrix `ρ`,
the descending eigenvalue tuple of `Λ[ρ]` is majorized by that of `ρ`: `λ(Λ[ρ]) ≺ λ(ρ)`. -/
theorem majorizedBy_eigenvalues₀_pinchingChannel [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.IsHermitian) :
    TauCeti.MajorizedBy (isHermitian_pinchingChannel hHerm hρ).eigenvalues₀ hρ.eigenvalues₀ := by
  classical
  let hΛ := isHermitian_pinchingChannel hHerm hρ
  let V : Matrix.unitaryGroup d 𝕜 := hΛ.eigenvectorUnitary
  let hull : Set (d → ℝ) := convexHull ℝ (Set.range fun σ : Equiv.Perm d ↦ hρ.eigenvalues ∘ σ)
  have hmem (s : ι → Bool) :
      (fun k : d ↦ RCLike.re (((star V : Matrix d d 𝕜) *
        (pinchingUnitary P s * ρ * (pinchingUnitary P s)ᴴ) * V) k k)) ∈ hull := by
    let Us : Matrix.unitaryGroup d 𝕜 :=
      ⟨pinchingUnitary P s, pinchingUnitary_mem_unitaryGroup hHerm hOrth hSum s⟩
    let W : Matrix.unitaryGroup d 𝕜 := star V * Us
    have heq : (fun k : d ↦ RCLike.re (((star V : Matrix d d 𝕜) *
        (pinchingUnitary P s * ρ * (pinchingUnitary P s)ᴴ) * V) k k)) =
        (fun k : d ↦ RCLike.re ((W * ρ * star W : Matrix d d 𝕜) k k)) := by
      ext k
      have hWcoe : (W : Matrix d d 𝕜) = (star V : Matrix d d 𝕜) * pinchingUnitary P s := by
        simp [W, Us, Submonoid.coe_mul]
      have hWstar : (↑(star W) : Matrix d d 𝕜) = (pinchingUnitary P s)ᴴ * (V : Matrix d d 𝕜) := by
        simp [W, Us, star_mul, Submonoid.coe_mul, Unitary.coe_star, star_star,
          Matrix.star_eq_conjTranspose]
      rw [hWcoe, hWstar]
      simp only [Matrix.mul_assoc]
    rw [heq]
    have hrange := hρ.range_re_diag_unitary_mul_mul_star (𝕜 := 𝕜)
    have hmem_range :
        (fun k : d ↦ RCLike.re ((W * ρ * star W : Matrix d d 𝕜) k k)) ∈
          Set.range fun (U : Matrix.unitaryGroup d 𝕜) (k : d) ↦
            RCLike.re ((U * ρ * star U : Matrix d d 𝕜) k k) := ⟨W, rfl⟩
    rwa [hrange] at hmem_range
  have havg_mem :
      (Fintype.card (ι → Bool) : ℝ)⁻¹ • ∑ s : ι → Bool,
        (fun k : d ↦ RCLike.re (((star V : Matrix d d 𝕜) *
          (pinchingUnitary P s * ρ * (pinchingUnitary P s)ᴴ) * V) k k)) ∈ hull := by
    have hnonneg : ∀ s ∈ (Finset.univ : Finset (ι → Bool)),
        0 ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ := fun _ _ ↦ by positivity
    have hsum_w : ∑ _ ∈ (Finset.univ : Finset (ι → Bool)),
        (Fintype.card (ι → Bool) : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
    simpa only [Finset.smul_sum] using
      (convex_convexHull ℝ _).sum_mem hnonneg hsum_w fun s _ ↦ hmem s
  have heig_eq :
      hΛ.eigenvalues =
        (Fintype.card (ι → Bool) : ℝ)⁻¹ • ∑ s : ι → Bool,
          (fun k : d ↦ RCLike.re (((star V : Matrix d d 𝕜) *
            (pinchingUnitary P s * ρ * (pinchingUnitary P s)ᴴ) * V) k k)) := by
    ext k
    have hdiag : ((star V : Matrix d d 𝕜) * pinchingChannel P ρ * (V : Matrix d d 𝕜)) k k =
        (hΛ.eigenvalues k : 𝕜) := by
      have hconj := hΛ.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hconj
      simpa [V, Matrix.diagonal_apply_eq] using congr_fun₂ hconj k k
    have hre : hΛ.eigenvalues k =
        RCLike.re (((star V : Matrix d d 𝕜) * pinchingChannel P ρ * (V : Matrix d d 𝕜)) k k) := by
      rw [hdiag, RCLike.ofReal_re]
    rw [hre, pinchingChannel_eq_avg_unitary hHerm ρ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Finset.sum_mul]
    simp only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
      RCLike.smul_re, smul_eq_mul, map_sum]
  have hΛ_mem : hΛ.eigenvalues ∈ hull := heig_eq ▸ havg_mem
  let eqv : Fin (Fintype.card d) ≃ d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  have heig₀ (A : Matrix d d 𝕜) (hA : A.IsHermitian) :
      hA.eigenvalues₀ = hA.eigenvalues ∘ eqv := by
    ext i
    simp [Matrix.IsHermitian.eigenvalues, eqv]
  have himage : LinearMap.funLeft ℝ ℝ eqv '' Set.range (fun σ : Equiv.Perm d ↦ hρ.eigenvalues ∘ σ) ⊆
      Set.range fun σ : Equiv.Perm (Fin (Fintype.card d)) ↦ hρ.eigenvalues₀ ∘ σ := by
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    refine ⟨eqv.symm.permCongr σ, ?_⟩
    ext i
    simp [heig₀ ρ hρ]
  have hmem₀ : hΛ.eigenvalues₀ ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (Fintype.card d)) ↦ hρ.eigenvalues₀ ∘ σ) := by
    rw [heig₀ (pinchingChannel P ρ) hΛ]
    refine convexHull_mono himage ?_
    rw [← LinearMap.image_convexHull]
    exact ⟨hΛ.eigenvalues, hΛ_mem, rfl⟩
  have hrado := (TauCeti.mem_convexHull_range_comp_perm_iff_of_antitone
    hρ.eigenvalues₀_antitone hΛ.eigenvalues₀_antitone).mp hmem₀
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone hΛ.eigenvalues₀_antitone,
    TauCeti.decSort_eq_self_of_antitone hρ.eigenvalues₀_antitone]
  exact hrado

/-- Unitary conjugation preserves quantum relative entropy for arbitrary matrices. -/
theorem relativeEntropy_unitary_conj [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d 𝕜) (ρ σ : Matrix d d 𝕜) :
    Matrix.relativeEntropy ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ)
        ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ) =
      Matrix.relativeEntropy ρ σ := by
  have hUU : (U : Matrix d d 𝕜)ᴴ * (U : Matrix d d 𝕜) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hconj_mulVec (M : Matrix d d 𝕜) (v : d → 𝕜) :
      ((U : Matrix d d 𝕜) * M * (U : Matrix d d 𝕜)ᴴ) *ᵥ ((U : Matrix d d 𝕜) *ᵥ v) =
        (U : Matrix d d 𝕜) *ᵥ (M *ᵥ v) := by
    calc
      ((U : Matrix d d 𝕜) * M * (U : Matrix d d 𝕜)ᴴ) *ᵥ ((U : Matrix d d 𝕜) *ᵥ v)
          = (((U : Matrix d d 𝕜) * M * (U : Matrix d d 𝕜)ᴴ) * (U : Matrix d d 𝕜)) *ᵥ v :=
            Matrix.mulVec_mulVec _ _ _
      _ = ((U : Matrix d d 𝕜) * M * ((U : Matrix d d 𝕜)ᴴ * (U : Matrix d d 𝕜))) *ᵥ v := by
            simp only [Matrix.mul_assoc]
      _ = ((U : Matrix d d 𝕜) * M) *ᵥ v := by rw [hUU, Matrix.mul_one]
      _ = (U : Matrix d d 𝕜) *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
  have hker_iff :
      LinearMap.ker ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ).mulVecLin ≤
        LinearMap.ker ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    constructor <;> intro h v hv
    · have hv0 : σ *ᵥ v = 0 := hv
      have hv' : (U : Matrix d d 𝕜) *ᵥ v ∈
          LinearMap.ker ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ).mulVecLin := by
        change ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ) *ᵥ ((U : Matrix d d 𝕜) *ᵥ v) = 0
        rw [hconj_mulVec, hv0, Matrix.mulVec_zero]
      have hres :
          ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ) *ᵥ ((U : Matrix d d 𝕜) *ᵥ v) = 0 :=
        h hv'
      have hUρ : (U : Matrix d d 𝕜) *ᵥ (ρ *ᵥ v) = 0 := (hconj_mulVec ρ v).symm.trans hres
      change ρ *ᵥ v = 0
      calc
        ρ *ᵥ v = ((U : Matrix d d 𝕜)ᴴ * (U : Matrix d d 𝕜)) *ᵥ (ρ *ᵥ v) := by
              rw [hUU, Matrix.one_mulVec]
        _ = (U : Matrix d d 𝕜)ᴴ *ᵥ ((U : Matrix d d 𝕜) *ᵥ (ρ *ᵥ v)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hUρ, Matrix.mulVec_zero]
    · have hv_ker : ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ) *ᵥ v = 0 := hv
      have hv' : (U : Matrix d d 𝕜)ᴴ *ᵥ v ∈ LinearMap.ker σ.mulVecLin := by
        change σ *ᵥ ((U : Matrix d d 𝕜)ᴴ *ᵥ v) = 0
        calc
          σ *ᵥ ((U : Matrix d d 𝕜)ᴴ *ᵥ v)
              = (((U : Matrix d d 𝕜)ᴴ * (U : Matrix d d 𝕜)) * σ * (U : Matrix d d 𝕜)ᴴ) *ᵥ v := by
                rw [hUU, Matrix.one_mul, Matrix.mulVec_mulVec]
          _ = ((U : Matrix d d 𝕜)ᴴ * ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ)) *ᵥ v := by
                simp only [Matrix.mul_assoc]
          _ = (U : Matrix d d 𝕜)ᴴ *ᵥ (((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ) *ᵥ v) :=
                (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv_ker, Matrix.mulVec_zero]
      have hres : ρ *ᵥ ((U : Matrix d d 𝕜)ᴴ *ᵥ v) = 0 := h hv'
      change ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ) *ᵥ v = 0
      calc
        ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ) *ᵥ v
            = ((U : Matrix d d 𝕜) * ρ) *ᵥ ((U : Matrix d d 𝕜)ᴴ *ᵥ v) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = (U : Matrix d d 𝕜) *ᵥ (ρ *ᵥ ((U : Matrix d d 𝕜)ᴴ *ᵥ v)) := by
              rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hres, Matrix.mulVec_zero]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [Matrix.relativeEntropy_of_ker_le (hker_iff.mpr hker), Matrix.relativeEntropy_of_ker_le hker,
      Matrix.cfc_conj_of_conjTranspose_mul_self hUU Real.log_zero,
      Matrix.cfc_conj_of_conjTranspose_mul_self hUU Real.log_zero]
    congr 2
    have hmat :
        ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ) *
            ((U : Matrix d d 𝕜) * cfc Real.log ρ * (U : Matrix d d 𝕜)ᴴ -
              (U : Matrix d d 𝕜) * cfc Real.log σ * (U : Matrix d d 𝕜)ᴴ) =
          (U : Matrix d d 𝕜) * (ρ * (cfc Real.log ρ - cfc Real.log σ)) *
            (U : Matrix d d 𝕜)ᴴ := by
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_assoc]
      congr 1
      simp only [← Matrix.mul_assoc ((U : Matrix d d 𝕜)ᴴ) (U : Matrix d d 𝕜), hUU,
        Matrix.one_mul]
    rw [hmat, Matrix.trace_conj_of_conjTranspose_mul_self hUU]
  · rw [Matrix.relativeEntropy_of_not_ker_le (by rwa [hker_iff]),
      Matrix.relativeEntropy_of_not_ker_le hker]

private lemma re_trace_add_smul_one_tendsto [Fintype d] [DecidableEq d] {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Tendsto (fun ε : ℝ ↦
        RCLike.re ((A + ε • (1 : Matrix d d 𝕜)) *
          (cfc Real.log (A + ε • (1 : Matrix d d 𝕜)) -
            cfc Real.log (B + ε • (1 : Matrix d d 𝕜)))).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace)) := by
  have hlog_add (M : Matrix d d 𝕜) (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
      M + ε • (1 : Matrix d d 𝕜) = cfc (fun x : ℝ ↦ x + ε) M ∧
        cfc Real.log (M + ε • (1 : Matrix d d 𝕜)) = cfc (fun x : ℝ ↦ Real.log (x + ε)) M := by
    have hMadd : M + ε • (1 : Matrix d d 𝕜) = cfc (fun x : ℝ ↦ x + ε) M := by
      rw [cfc_add M _ _ (M.finite_real_spectrum.continuousOn _)
          (M.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ M hM.isHermitian.isSelfAdjoint,
        cfc_const ε M hM.isHermitian.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    have hcont : ContinuousOn Real.log ((fun x : ℝ ↦ x + ε) '' spectrum ℝ M) := by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      have hpos : hM.isHermitian.eigenvalues i + ε ≠ 0 :=
        ne_of_gt (add_pos_of_nonneg_of_pos (hM.eigenvalues_nonneg i) hε)
      exact (Real.continuousAt_log hpos).continuousWithinAt
    refine ⟨hMadd, ?_⟩
    rw [hMadd, ← cfc_comp' Real.log (fun x : ℝ ↦ x + ε) M hcont
      (M.finite_real_spectrum.continuousOn _) hM.isHermitian.isSelfAdjoint]
  have hev :
      (fun ε : ℝ ↦ RCLike.re ((A + ε • (1 : Matrix d d 𝕜)) *
        (cfc Real.log (A + ε • (1 : Matrix d d 𝕜)) -
          cfc Real.log (B + ε • (1 : Matrix d d 𝕜)))).trace) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ∑ i : d, ∑ j : d,
        ((hA.isHermitian.eigenvalues i + ε) * Real.log (hA.isHermitian.eigenvalues i + ε) -
          (hA.isHermitian.eigenvalues i + ε) * Real.log (hB.isHermitian.eigenvalues j + ε)) *
          ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hAε := hlog_add A hA hε
    have hBε := hlog_add B hB hε
    rw [hAε.2, hBε.2, hAε.1, mul_sub, Matrix.trace_sub, map_sub]
    have h1 :
        RCLike.re (cfc (fun x : ℝ ↦ x + ε) A * cfc (fun x : ℝ ↦ Real.log (x + ε)) A).trace =
          ∑ i : d, ∑ j : d,
            ((hA.isHermitian.eigenvalues i + ε) * Real.log (hA.isHermitian.eigenvalues i + ε) *
              ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2) := by
      have hid : cfc (fun x : ℝ ↦ x + ε) A * cfc (fun x : ℝ ↦ Real.log (x + ε)) A =
          cfc (fun x : ℝ ↦ x + ε) A * cfc (fun x : ℝ ↦ Real.log (x + ε)) A *
            cfc (fun _ : ℝ ↦ (1 : ℝ)) B := by
        rw [cfc_const_one ℝ B hB.isHermitian.isSelfAdjoint, mul_one]
      have hmul_cfc : cfc (fun x : ℝ ↦ x + ε) A * cfc (fun x : ℝ ↦ Real.log (x + ε)) A =
          cfc (fun x : ℝ ↦ (x + ε) * Real.log (x + ε)) A :=
        (cfc_mul (fun x : ℝ ↦ x + ε) (fun x : ℝ ↦ Real.log (x + ε)) A
          (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)).symm
      rw [hid, hmul_cfc, Matrix.IsHermitian.re_trace_cfc_mul_cfc hA.isHermitian hB.isHermitian]
      simp [mul_one]
    have h2 := Matrix.IsHermitian.re_trace_cfc_mul_cfc hA.isHermitian hB.isHermitian
      (fun x : ℝ ↦ x + ε) (fun y : ℝ ↦ Real.log (y + ε))
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlim_tgt :
      RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace =
        ∑ i : d, ∑ j : d,
          (hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) -
            hA.isHermitian.eigenvalues i * Real.log (hB.isHermitian.eigenvalues j)) *
            ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hD : A * (cfc Real.log A - cfc Real.log B) =
        cfc (fun x ↦ x * Real.log x) A * cfc (fun _ : ℝ ↦ (1 : ℝ)) B -
          cfc (fun x : ℝ ↦ x) A * cfc Real.log B := by
      rw [mul_sub, hA.isHermitian.mul_cfc, cfc_const_one ℝ B hB.isHermitian.isSelfAdjoint,
        mul_one, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
    rw [hD, Matrix.trace_sub, map_sub,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hA.isHermitian hB.isHermitian,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hA.isHermitian hB.isHermitian,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_one]
    ring
  rw [hlim_tgt]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_finsetSum Finset.univ fun j _ ↦ ?_).congr' hev.symm
  by_cases hij : ⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  obtain hb0 | hbpos := (hB.eigenvalues_nonneg j).eq_or_lt
  · have ha0 := hA.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hB.isHermitian hker hij hb0.symm
    simp [ha0, ← hb0]
  · have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hshiftA : Tendsto (fun ε : ℝ ↦ hA.isHermitian.eigenvalues i + ε)
        (𝓝[>] 0) (𝓝 (hA.isHermitian.eigenvalues i)) := by
      simpa using tendsto_const_nhds.add hid
    have hmul_log := Real.continuous_mul_log.continuousAt.tendsto.comp hshiftA
    have hshiftB : Tendsto (fun ε : ℝ ↦ hB.isHermitian.eigenvalues j + ε)
        (𝓝[>] 0) (𝓝 (hB.isHermitian.eigenvalues j)) := by
      simpa using tendsto_const_nhds.add hid
    have hlogB := (Real.continuousAt_log hbpos.ne').tendsto.comp hshiftB
    exact ((hmul_log.sub (hshiftA.mul hlogB)).mul_const _).congr'
      (Eventually.of_forall fun _ ↦ rfl)

/-- **Pinching Data-Processing Inequality (`eqn83`, nats)**:
for all positive semidefinite matrices `ρ` and `σ`, `D(Λ[ρ] ‖ Λ[σ]) ≤ D(ρ ‖ σ)`. -/
theorem relativeEntropy_pinchingChannel_le [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (pinchingChannel P ρ) (pinchingChannel P σ) ≤
      Matrix.relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]
    exact le_top
  have hkerΛ := ker_pinchingChannel_le_ker_pinchingChannel hHerm hσ hker
  rw [Matrix.relativeEntropy_of_ker_le hkerΛ, Matrix.relativeEntropy_of_ker_le hker,
    EReal.coe_le_coe_iff]
  have hε_le : ∀ ε : ℝ, 0 < ε →
      RCLike.re ((pinchingChannel P ρ + ε • (1 : Matrix d d 𝕜)) *
        (cfc Real.log (pinchingChannel P ρ + ε • (1 : Matrix d d 𝕜)) -
          cfc Real.log (pinchingChannel P σ + ε • (1 : Matrix d d 𝕜)))).trace ≤
      RCLike.re ((ρ + ε • (1 : Matrix d d 𝕜)) *
        (cfc Real.log (ρ + ε • (1 : Matrix d d 𝕜)) -
          cfc Real.log (σ + ε • (1 : Matrix d d 𝕜)))).trace := by
    intro ε hε
    let ρ' : Matrix d d 𝕜 := ρ + ε • (1 : Matrix d d 𝕜)
    let σ' : Matrix d d 𝕜 := σ + ε • (1 : Matrix d d 𝕜)
    have hρ' : ρ'.PosDef := by
      rw [show ρ' = ε • (1 : Matrix d d 𝕜) + ρ from add_comm ρ (ε • 1)]
      exact (Matrix.PosDef.one.smul hε).add_posSemidef hρ
    have hσ' : σ'.PosDef := by
      rw [show σ' = ε • (1 : Matrix d d 𝕜) + σ from add_comm σ (ε • 1)]
      exact (Matrix.PosDef.one.smul hε).add_posSemidef hσ
    have hΛρ' : pinchingChannel P ρ + ε • (1 : Matrix d d 𝕜) = pinchingChannel P ρ' := by
      rw [pinchingChannel_add, pinchingChannel_smul, pinchingChannel_one hOrth hSum]
    have hΛσ' : pinchingChannel P σ + ε • (1 : Matrix d d 𝕜) = pinchingChannel P σ' := by
      rw [pinchingChannel_add, pinchingChannel_smul, pinchingChannel_one hOrth hSum]
    rw [hΛρ', hΛσ', pinchingChannel_eq_avg_unitary hHerm ρ',
      pinchingChannel_eq_avg_unitary hHerm σ']
    let c : ℝ := (Fintype.card (ι → Bool) : ℝ)⁻¹
    let w : (ι → Bool) → ℝ := fun _ ↦ c
    let p : (ι → Bool) → Matrix d d 𝕜 × Matrix d d 𝕜 := fun s ↦
      (pinchingUnitary P s * ρ' * (pinchingUnitary P s)ᴴ,
       pinchingUnitary P s * σ' * (pinchingUnitary P s)ᴴ)
    have hw0 : ∀ s ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ w s := fun _ _ ↦ by positivity
    have hw1 : ∑ s ∈ (Finset.univ : Finset (ι → Bool)), w s = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
    have hmem : ∀ s ∈ (Finset.univ : Finset (ι → Bool)),
        p s ∈ {A : Matrix d d 𝕜 | A.PosDef} ×ˢ {A : Matrix d d 𝕜 | A.PosDef} := by
      intro s _
      let Us : Matrix.unitaryGroup d 𝕜 :=
        ⟨pinchingUnitary P s, pinchingUnitary_mem_unitaryGroup hHerm hOrth hSum s⟩
      have hUs_mul : (Us : Matrix d d 𝕜) * (Us : Matrix d d 𝕜)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Us.2
      have hUs_inj : Function.Injective (Us : Matrix d d 𝕜).vecMul := fun v u hvw ↦ by
        dsimp only at hvw
        calc
          v = v ᵥ* ((Us : Matrix d d 𝕜) * (Us : Matrix d d 𝕜)ᴴ) := by
                rw [hUs_mul, Matrix.vecMul_one]
          _ = (v ᵥ* (Us : Matrix d d 𝕜)) ᵥ* (Us : Matrix d d 𝕜)ᴴ :=
                (Matrix.vecMul_vecMul _ _ _).symm
          _ = (u ᵥ* (Us : Matrix d d 𝕜)) ᵥ* (Us : Matrix d d 𝕜)ᴴ := by rw [hvw]
          _ = u ᵥ* ((Us : Matrix d d 𝕜) * (Us : Matrix d d 𝕜)ᴴ) :=
                Matrix.vecMul_vecMul _ _ _
          _ = u := by rw [hUs_mul, Matrix.vecMul_one]
      exact ⟨hρ'.mul_mul_conjTranspose_same hUs_inj, hσ'.mul_mul_conjTranspose_same hUs_inj⟩
    have hconv := (Matrix.convexOn_re_relativeEntropy_posDef (𝕜 := 𝕜) (n := d)).map_sum_le
      hw0 hw1 hmem
    have hsum_eq :
        (∑ s ∈ (Finset.univ : Finset (ι → Bool)), w s • p s) =
          (c • ∑ s : ι → Bool, (p s).1, c • ∑ s : ι → Bool, (p s).2) := by
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, w, Finset.smul_sum]
      · simp only [Prod.snd_sum, Prod.smul_snd, w, Finset.smul_sum]
    rw [hsum_eq] at hconv
    refine hconv.trans_eq ?_
    have hterm : ∀ s : ι → Bool,
        RCLike.re ((p s).1 * (cfc Real.log (p s).1 - cfc Real.log (p s).2)).trace =
          RCLike.re (ρ' * (cfc Real.log ρ' - cfc Real.log σ')).trace := by
      intro s
      let Us : Matrix.unitaryGroup d 𝕜 :=
        ⟨pinchingUnitary P s, pinchingUnitary_mem_unitaryGroup hHerm hOrth hSum s⟩
      have hrel := relativeEntropy_unitary_conj Us ρ' σ'
      have hp1pd : (p s).1.PosDef := (hmem s (Finset.mem_univ s)).1
      have hp2pd : (p s).2.PosDef := (hmem s (Finset.mem_univ s)).2
      rw [Matrix.relativeEntropy_of_posDef hp2pd, Matrix.relativeEntropy_of_posDef hσ',
        EReal.coe_eq_coe_iff] at hrel
      exact hrel
    simp only [smul_eq_mul, hterm, ← Finset.sum_mul, hw1, one_mul]
    rfl
  exact le_of_tendsto_of_tendsto
    (re_trace_add_smul_one_tendsto (posSemidef_pinchingChannel hHerm hρ)
      (posSemidef_pinchingChannel hHerm hσ) hkerΛ)
    (re_trace_add_smul_one_tendsto hρ hσ hker)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_le ε hε)

/-- **Pinching Data-Processing Inequality (bits)**:
`D_bits(Λ[ρ] ‖ Λ[σ]) ≤ D_bits(ρ ‖ σ)` under the support condition `ker σ ≤ ker ρ`. -/
theorem relativeEntropyBits_pinchingChannel_le [Fintype d] [DecidableEq d] [DecidableEq ι]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropyBits (pinchingChannel P ρ) (pinchingChannel P σ) ≤
      relativeEntropyBits ρ σ := by
  have hkerΛ := ker_pinchingChannel_le_ker_pinchingChannel hHerm hσ hker
  have hd := relativeEntropy_pinchingChannel_le hHerm hOrth hSum hρ hσ
  rw [Matrix.relativeEntropy_of_ker_le hkerΛ, Matrix.relativeEntropy_of_ker_le hker,
    EReal.coe_le_coe_iff] at hd
  rw [relativeEntropyBits_def, relativeEntropyBits_def]
  exact div_le_div_of_nonneg_right hd (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

end MajorizationAndDPI

/-! ### 3. Binary projective measurements (`IsBinaryProjMeas`) -/

section BinaryProjMeas

/-- Binary projective measurement resolution `{P 0, P 1}` of Hermitian orthogonal projectors
summing to the identity. -/
def IsBinaryProjMeas {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (P : Fin 2 → Matrix d d 𝕜) : Prop :=
  (∀ i, (P i).IsHermitian) ∧ (∀ i j, P i * P j = if i = j then P i else 0) ∧
    ∑ i : Fin 2, P i = 1

theorem isBinaryProjMeas_iff {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (P : Fin 2 → Matrix d d 𝕜) :
    IsBinaryProjMeas P ↔ (∀ i, (P i).IsHermitian) ∧
      (∀ i j, P i * P j = if i = j then P i else 0) ∧ ∑ i : Fin 2, P i = 1 := by rfl

theorem IsBinaryProjMeas.isHermitian {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P) (i : Fin 2) : (P i).IsHermitian :=
  hP.1 i

theorem IsBinaryProjMeas.orth {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P) (i j : Fin 2) :
    P i * P j = if i = j then P i else 0 :=
  hP.2.1 i j

theorem IsBinaryProjMeas.sum_eq_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P) : ∑ i : Fin 2, P i = 1 :=
  hP.2.2

end BinaryProjMeas

end Papers.arxiv_2508_12938

end
