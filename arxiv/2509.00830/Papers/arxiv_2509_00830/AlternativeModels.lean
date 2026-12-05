module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.YangBaxter
public import Papers.arxiv_2509_00830.ThreeParticle
public import Papers.arxiv_2509_00830.Dynamics

/-!
# Left–Right Boundary Symmetry and Integrable TASEP-Type Long-Range Swap Model

This module formalizes the interaction-matrix sum decomposition `\eqref{813pm810}`, the literal
left–right boundary-condition symmetry of Section 2.4, the species-reversal
symmetry between drop–push-type and TASEP-type models (`\eqref{4201000pm726611}`,
`\eqref{4201000pm72661}`), and the integrability (three-particle reducibility, scattering matrix,
general-$n$ Yang–Baxter equation, and single-species reduction) of the TASEP-type long-range swap
model from Sections 2.2, 2.4, and 4 of Eunghyun Lee, *Multispecies totally asymmetric simple
exclusion process with long-range swap* (`arXiv:2509.00830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.matB_add_matB'_eq_swap`,
  `Papers.arxiv_2509_00830.matB_add_matB'_fin2_entries`: swap decomposition `\eqref{813pm810}`.
* `Papers.arxiv_2509_00830.twoParticleWordSwapMat`,
  `Papers.arxiv_2509_00830.twoParticleLeftFreeODE`,
  `Papers.arxiv_2509_00830.twoParticleLeftMasterEqAdj`,
  `Papers.arxiv_2509_00830.leftMoving_boundary_symmetry`: Section 2.4 left-moving boundary
  symmetry and role reversal between forward jump and backward push.
* `Papers.arxiv_2509_00830.matBTasep`, `Papers.arxiv_2509_00830.matB'Tasep`,
  `Papers.arxiv_2509_00830.tasepType_fin2_entries`,
  `Papers.arxiv_2509_00830.speciesRevMat`, `Papers.arxiv_2509_00830.speciesRev_symmetry_bc`:
  TASEP-type matrices `\eqref{4201000pm72661}` and species-reversal boundary symmetry.
* `Papers.arxiv_2509_00830.tasepType_threeParticle_braid`,
  `Papers.arxiv_2509_00830.tasepType_triple_vanish`,
  `Papers.arxiv_2509_00830.tasepType_nilpotent_sq`,
  `Papers.arxiv_2509_00830.tasepType_threeParticle_reducibility`: three-particle reducibility
  for the TASEP-type model.
* `Papers.arxiv_2509_00830.matRTasep`, `Papers.arxiv_2509_00830.matRTasepInv_eq_matRTasep`,
  `Papers.arxiv_2509_00830.matTTasep_mul_self_swap`, `Papers.arxiv_2509_00830.matTTasep_ybe`,
  `Papers.arxiv_2509_00830.matRTasep_ybe`, `Papers.arxiv_2509_00830.singleSpecies_reduction`:
  TASEP-type scattering matrix, general-$n$ Yang–Baxter equation, and $N = 1$ reduction.

## Source correspondence

* Section 2.2 (`\eqref{813pm810}`, lines 756–765): `matB_add_matB'_eq_swap`,
  `matB_add_matB'_fin2_entries`.
* Section 2.4 (`\label{127pm813}`, lines 845–850): `twoParticleWordSwapMat`,
  `twoParticleLeftFreeODE`, `twoParticleLeftMasterEqAdj`, `leftMoving_boundary_symmetry`.
* Section 4, TASEP-type model (`\eqref{4201000pm726611}`, `\eqref{4201000pm72661}`, Table
  `tab:classification`, lines 1950–2025): `matBTasep`, `matB'Tasep`, `speciesRevMat`,
  `speciesRev_symmetry_bc`, `tasepType_threeParticle_reducibility`, `matRTasepInv_eq_matRTasep`,
  `matTTasep_ybe`, `matRTasep_ybe`, `singleSpecies_reduction`, `singleSpecies_bc_reduction`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Private algebraic helpers -/

private def swapKernelMat (N : ℕ) {R : Type*} [Zero R] (f : Fin N → Fin N → R) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 then f ν.1 ν.2 else 0

private def swapBlockMat (N : ℕ) (d s : Fin N → Fin N → ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun π ν ↦
    (if π = ν then d ν.1 ν.2 else 0) + (if π.1 = ν.2 ∧ π.2 = ν.1 then s ν.1 ν.2 else 0)

private theorem swapBlockMat_mul (N : ℕ) (d₁ s₁ d₂ s₂ : Fin N → Fin N → ℂ) (π ν : Fin N × Fin N) :
    (swapBlockMat N d₁ s₁ * swapBlockMat N d₂ s₂) π ν =
      if ν.1 = ν.2 then
        if π = ν then (d₁ ν.1 ν.2 + s₁ ν.1 ν.2) * (d₂ ν.1 ν.2 + s₂ ν.1 ν.2) else 0
      else if π = ν then d₁ ν.1 ν.2 * d₂ ν.1 ν.2 + s₁ ν.2 ν.1 * s₂ ν.1 ν.2
      else if π.1 = ν.2 ∧ π.2 = ν.1 then s₁ ν.1 ν.2 * d₂ ν.1 ν.2 + d₁ ν.2 ν.1 * s₂ ν.1 ν.2
      else 0 := by
  by_cases hdiag : ν.1 = ν.2
  · rw [Matrix.mul_apply, Finset.sum_eq_single ν]
    · rcases π with ⟨π₁, π₂⟩; rcases ν with ⟨ν₁, ν₂⟩; dsimp at hdiag; subst hdiag
      by_cases h : π₁ = ν₁ ∧ π₂ = ν₁
      · rcases h with ⟨rfl, rfl⟩; simp [swapBlockMat]
      · simp [swapBlockMat, Prod.mk.injEq, h]
    · intro μ _ hμ
      simp [swapBlockMat, hμ, show ¬ (μ.1 = ν.2 ∧ μ.2 = ν.1) from
        fun ⟨h1, h2⟩ ↦ hμ (Prod.ext (h1.trans hdiag.symm) (h2.trans hdiag))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let ν' : Fin N × Fin N := (ν.2, ν.1)
    have hν' : ν' ≠ ν := fun h ↦ hdiag (congrArg Prod.fst h).symm
    rw [Matrix.mul_apply, Finset.sum_eq_add ν ν' hν'.symm]
    · rcases π with ⟨π₁, π₂⟩; rcases ν with ⟨ν₁, ν₂⟩; dsimp [ν'] at hdiag ⊢
      by_cases h1 : π₁ = ν₁ ∧ π₂ = ν₂
      · rcases h1 with ⟨rfl, rfl⟩
        simp [swapBlockMat, hdiag, Prod.mk.injEq, Ne.symm hdiag]
      · by_cases h2 : π₁ = ν₂ ∧ π₂ = ν₁
        · rcases h2 with ⟨rfl, rfl⟩
          simp [swapBlockMat, hdiag, Prod.mk.injEq, Ne.symm hdiag, add_comm]
        · simp [swapBlockMat, hdiag, Prod.mk.injEq, h1, h2]
    · intro μ _ hμ
      simp [swapBlockMat, hμ.1,
        show ¬ (μ.1 = ν.2 ∧ μ.2 = ν.1) from fun h ↦ hμ.2 (Prod.ext h.1 h.2)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem word_comp_transposition_iff {n N : ℕ} (i : Fin (n - 1)) (π ν : Word n N) :
    ((∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → π k = ν k) ∧
      (π (strand i) = ν (strandSucc i) ∧ π (strandSucc i) = ν (strand i))) ↔
      π = ν ∘ transposition i := by
  constructor
  · rintro ⟨hout, h1, h2⟩; funext k
    by_cases hk1 : k = strand i
    · subst hk1; simp [transposition_apply_strand, h1]
    · by_cases hk2 : k = strandSucc i
      · subst hk2; simp [transposition_apply_strandSucc, h2]
      · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2, hout k hk1 hk2]
  · rintro rfl; refine ⟨fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    · simp [transposition_apply_strand]
    · simp [transposition_apply_strandSucc]

private theorem twoSiteOp_swapKernel_mulVec_ket {n N : ℕ} {R : Type*} [Semiring R]
    (i : Fin (n - 1)) (f : Fin N → Fin N → R) (ν : Word n N) :
    twoSiteOp n i (swapKernelMat N f) *ᵥ ket R ν =
      f (ν (strand i)) (ν (strandSucc i)) • ket R (ν ∘ transposition i) := by
  funext π; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ν]
  · simp only [twoSiteOp_apply, swapKernelMat, Matrix.of_apply, ket_apply, Pi.smul_apply,
      smul_eq_mul, ↓reduceIte, mul_one]
    have hiff := word_comp_transposition_iff i π ν
    by_cases h : π = ν ∘ transposition i
    · have h' := hiff.mpr h
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h'.1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h'.2 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h hn, mul_one]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h, mul_zero]
      split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) h
      · rfl
      · rfl
  · intro μ _ hμ; simp [ket_apply, hμ]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem twoSiteOp_swapKernel_ybe {n N : ℕ} {R : Type*} [CommSemiring R]
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) (g₁ g₂ g₃ : Fin N → Fin N → R) :
    twoSiteOp n i (swapKernelMat N g₁) * twoSiteOp n j (swapKernelMat N g₂) *
        twoSiteOp n i (swapKernelMat N g₃) =
      twoSiteOp n j (swapKernelMat N g₃) * twoSiteOp n i (swapKernelMat N g₂) *
        twoSiteOp n j (swapKernelMat N g₁) := by
  have hi_sj : transposition i (strandSucc j) = strandSucc j := by
    have hne1 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
    have hne2 : strandSucc i ≠ strandSucc j := fun h ↦ hne1 (by
      have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega)
    rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
  have hj_si : transposition j (strand i) = strand i := by
    rw [transposition_eq_swap, strand_eq_strandSucc_of_succ hij,
      Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc i) (strand_ne_strandSucc_of_succ hij)]
  have hj_ssi : transposition j (strandSucc i) = strandSucc j := by
    rw [← strand_eq_strandSucc_of_succ hij, transposition_apply_strand]
  apply matrix_ext_ket; intro ν
  simp only [← Matrix.mulVec_mulVec, twoSiteOp_swapKernel_mulVec_ket, Matrix.mulVec_smul,
    smul_smul]
  have hbraid : ((ν ∘ transposition i) ∘ transposition j) ∘ transposition i =
      ((ν ∘ transposition j) ∘ transposition i) ∘ transposition j := by
    funext k
    change ν ((transposition i * transposition j * transposition i) k) =
      ν ((transposition j * transposition i * transposition j) k)
    rw [transposition_braid (Or.inl hij)]
  rw [hbraid]; congr 1
  simp only [Function.comp_apply, strand_eq_strandSucc_of_succ hij, transposition_apply_strand,
    transposition_apply_strandSucc, hi_sj, hj_si, hj_ssi]
  ring

private theorem strand_3_0 : strand (0 : Fin (3 - 1)) = (0 : Fin 3) := by
  ext; rw [val_strand]; rfl
private theorem strandSucc_3_0 : strandSucc (0 : Fin (3 - 1)) = (1 : Fin 3) := by
  ext; rw [val_strandSucc]; rfl
private theorem strand_3_1 : strand (1 : Fin (3 - 1)) = (1 : Fin 3) := by
  ext; rw [val_strand]; rfl
private theorem strandSucc_3_1 : strandSucc (1 : Fin (3 - 1)) = (2 : Fin 3) := by
  ext; rw [val_strandSucc]; rfl

private theorem word3_comp_t0 {α : Type*} (ν : Fin 3 → α) :
    ν ∘ transposition (0 : Fin (3 - 1)) = ![ν 1, ν 0, ν 2] := by
  funext k; fin_cases k
  · change ν ((transposition (0 : Fin (3 - 1))) (0 : Fin 3)) = ν 1
    rw [← strand_3_0, transposition_apply_strand, strandSucc_3_0]
  · change ν ((transposition (0 : Fin (3 - 1))) (1 : Fin 3)) = ν 0
    rw [← strandSucc_3_0, transposition_apply_strandSucc, strand_3_0]
  · change ν ((transposition (0 : Fin (3 - 1))) (2 : Fin 3)) = ν 2
    rw [transposition_eq_swap, strand_3_0, strandSucc_3_0,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

private theorem word3_comp_t1 {α : Type*} (ν : Fin 3 → α) :
    ν ∘ transposition (1 : Fin (3 - 1)) = ![ν 0, ν 2, ν 1] := by
  funext k; fin_cases k
  · change ν ((transposition (1 : Fin (3 - 1))) (0 : Fin 3)) = ν 0
    rw [transposition_eq_swap, strand_3_1, strandSucc_3_1,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · change ν ((transposition (1 : Fin (3 - 1))) (1 : Fin 3)) = ν 2
    rw [← strand_3_1, transposition_apply_strand, strandSucc_3_1]
  · change ν ((transposition (1 : Fin (3 - 1))) (2 : Fin 3)) = ν 1
    rw [← strandSucc_3_1, transposition_apply_strandSucc, strand_3_1]

private theorem v3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private theorem v3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private theorem v3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-! ### Sum decomposition `\eqref{813pm810}` and Section 2.4 left–right symmetry -/

/-- Sum decomposition `\eqref{813pm810}`: $\mathbf{B} + \mathbf{B}'$ is the two-site species-swap
permutation matrix. -/
theorem matB_add_matB'_eq_swap (N : ℕ) (R : Type*) [AddZeroClass R] [One R]
    (π ν : Fin N × Fin N) :
    (matB N R + matB' N R) π ν = if π.1 = ν.2 ∧ π.2 = ν.1 then 1 else 0 := by
  rw [Matrix.add_apply, matB_apply, matB'_apply]
  by_cases hswap : π.1 = ν.2 ∧ π.2 = ν.1
  · rcases le_or_gt ν.1 ν.2 with hle | hlt
    · simp [hswap, hle, not_lt_of_ge hle]
    · simp [hswap, hlt, not_le_of_gt hlt]
  · have h1 : ¬ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 ≤ ν.2) := fun h ↦ hswap ⟨h.1, h.2.1⟩
    have h2 : ¬ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 < ν.1) := fun h ↦ hswap ⟨h.1, h.2.1⟩
    simp [hswap, h1, h2]

/-- Verification that for $N = 2$, `matB 2 R + matB' 2 R` matches `\eqref{813pm810}`. -/
theorem matB_add_matB'_fin2_entries {R : Type*} [AddZeroClass R] [One R] :
    (matB 2 R + matB' 2 R) (0, 0) (0, 0) = 1 ∧
      (matB 2 R + matB' 2 R) (0, 1) (1, 0) = 1 ∧
      (matB 2 R + matB' 2 R) (1, 0) (0, 1) = 1 ∧
      (matB 2 R + matB' 2 R) (1, 1) (1, 1) = 1 ∧
      (matB 2 R + matB' 2 R) (0, 1) (0, 1) = 0 ∧
      (matB 2 R + matB' 2 R) (1, 0) (1, 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [matB_add_matB'_eq_swap] <;> simp

/-- Two-site word-swap matrix $(a, b) \mapsto (b, a)$ aligning two-particle species order with
direction of particle motion (leftward vs rightward). -/
def twoParticleWordSwapMat (N : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 then 1 else 0

@[simp]
theorem twoParticleWordSwapMat_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    twoParticleWordSwapMat N R π ν = if π.1 = ν.2 ∧ π.2 = ν.1 then 1 else 0 := by rfl

theorem twoParticleWordSwapMat_mul_self (N : ℕ) (R : Type*) [Semiring R] :
    twoParticleWordSwapMat N R * twoParticleWordSwapMat N R = 1 := by
  ext π ν; rw [Matrix.mul_apply, Finset.sum_eq_single (π.2, π.1)]
  · by_cases h : π = ν
    · subst h; simp
    · have hne : ¬ (π.2 = ν.2 ∧ π.1 = ν.1) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h2 h1)
      simp [h, hne]
  · intro μ _ hμ
    have hne : ¬ (π.1 = μ.2 ∧ π.2 = μ.1) := fun ⟨h1, h2⟩ ↦ hμ (Prod.ext h2.symm h1.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem twoParticleWordSwapMat_conj {N : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) (π ν : Fin N × Fin N) :
    (twoParticleWordSwapMat N R * M * twoParticleWordSwapMat N R) π ν =
      M (π.2, π.1) (ν.2, ν.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ν.2, ν.1)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (π.2, π.1)]
    · simp
    · intro κ _ hκ
      have hne : ¬ (π.1 = κ.2 ∧ π.2 = κ.1) := fun ⟨h1, h2⟩ ↦ hκ (Prod.ext h2.symm h1.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro μ _ hμ
    simp [show ¬ (μ.1 = ν.2 ∧ μ.2 = ν.1) from fun ⟨h1, h2⟩ ↦ hμ (Prod.ext h1 h2)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Free two-particle evolution ODE for a left-moving system on $\mathbb{Z}^2 \times \mathbb{R}$. -/
def twoParticleLeftFreeODE {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  ∀ (x₁ x₂ : ℤ) (t : ℝ),
    HasMatrixDerivAt (fun s ↦ U x₁ x₂ s)
      (U (x₁ + 1) x₂ t + U x₁ (x₂ + 1) t - (2 : ℂ) • U x₁ x₂ t) t

/-- Left-moving adjacent master equation at `(x, x + 1)` with motion-ordered species words:
the first matrix `matB` governs self-configuration backward pushes and the second matrix `matB'`
governs forward jump-overs from `(x + 1, x + 2)`. -/
def twoParticleLeftMasterEqAdj {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x : ℤ) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U x (x + 1) s)
    (U x (x + 2) t + matB N ℂ * U x (x + 1) t + matB' N ℂ * U (x + 1) (x + 2) t -
      (2 : ℂ) • U x (x + 1) t) t

/-- Section 2.4 (`\label{127pm813}`, lines 845–850): under leftward motion where an incoming
particle treats a same-species resident as weaker, the exact same boundary condition
`\eqref{4201000pm726}` (`twoParticleBC`) reduces the left-moving free ODE to the left-moving
adjacent master equation, while the physical roles of `matB` and `matB'` reverse (`S * matB * S`
encodes the left-moving backward push at `(x, x + 1)` with $\nu_2 \le \nu_1$, and `S * matB' * S`
encodes the left-moving forward jump-over from `(x + 1, x + 2)` with $\nu_1 < \nu_2$). -/
theorem leftMoving_boundary_symmetry {N : ℕ} :
    (∀ (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      twoParticleLeftFreeODE U → twoParticleBC U →
        ∀ (x : ℤ) (t : ℝ), twoParticleLeftMasterEqAdj U x t) ∧
    (∀ π ν : Fin N × Fin N,
      (twoParticleWordSwapMat N ℂ * matB N ℂ * twoParticleWordSwapMat N ℂ) π ν =
        (if (π = ν ∧ ν.1 = ν.2) ∨ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 < ν.1) then 1 else 0) ∧
      (twoParticleWordSwapMat N ℂ * matB' N ℂ * twoParticleWordSwapMat N ℂ) π ν =
        (if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2 then 1 else 0)) := by
  refine ⟨fun U hfree hbc x t ↦ ?_, fun π ν ↦ ⟨?_, ?_⟩⟩
  · refine (hfree x (x + 1) t).congr_deriv ?_
    rw [(twoParticleBC_iff U).mp hbc (x + 1) t, add_sub_cancel_right,
      show x + 1 + 1 = x + 2 by ring]
    abel
  · rw [twoParticleWordSwapMat_conj, matB_apply]
    rcases π with ⟨π₁, π₂⟩; rcases ν with ⟨ν₁, ν₂⟩
    simp only [Prod.mk.injEq]
    by_cases h1 : π₂ = ν₁ ∧ π₁ = ν₂
    · rcases h1 with ⟨rfl, rfl⟩
      rcases lt_trichotomy π₁ π₂ with hlt | heq | hgt
      · simp [hlt, hlt.le]
      · subst heq; simp
      · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hgt.ne']
    · have ha : ¬ (π₂ = ν₁ ∧ π₁ = ν₂ ∧ ν₂ ≤ ν₁) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      have hb : ¬ (((π₁ = ν₁ ∧ π₂ = ν₂) ∧ ν₁ = ν₂) ∨ (π₁ = ν₂ ∧ π₂ = ν₁ ∧ ν₂ < ν₁)) := by
        rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨h2, h3, _⟩)
        · exact h1 ⟨rfl, rfl⟩
        · exact h1 ⟨h3, h2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  · rw [twoParticleWordSwapMat_conj, matB'_apply]
    by_cases h1 : π.2 = ν.1 ∧ π.1 = ν.2 ∧ ν.1 < ν.2
    · have hb : π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2 := ⟨h1.2.1, h1.1, h1.2.2⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd hb hn]
    · have hb : ¬ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h hb]

/-! ### Section 4: TASEP-Type Long-Range Swap Model (`\eqref{4201000pm72661}`) -/

/-- The $N^2 \times N^2$ TASEP-type forward-jump interaction matrix of `\eqref{4201000pm72661}`
($\nu_1 < \nu_2$, with same-species priority assigned to $\mathbf{B}'_{\mathrm{TASEP}}$). -/
def matBTasep (N : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2 then 1 else 0

/-- The $N^2 \times N^2$ TASEP-type backward-push / same-species interaction matrix of
`\eqref{4201000pm72661}` ($\nu_2 \le \nu_1$). -/
def matB'Tasep (N : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 ≤ ν.1 then 1 else 0

theorem matBTasep_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    matBTasep N R = Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2 then 1 else 0 := by
  rfl

theorem matB'Tasep_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    matB'Tasep N R =
      Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 ≤ ν.1 then 1 else 0 := by
  rfl

@[simp]
theorem matBTasep_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    matBTasep N R π ν = if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2 then 1 else 0 := by rfl

@[simp]
theorem matB'Tasep_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    matB'Tasep N R π ν = if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 ≤ ν.1 then 1 else 0 := by rfl

/-- Verification that for $N = 2$, `matBTasep 2 R` and `matB'Tasep 2 R` match the two $4 \times 4$
matrices in `\eqref{4201000pm72661}`. -/
theorem tasepType_fin2_entries {R : Type*} [Zero R] [One R] :
    matBTasep 2 R (0, 0) (0, 0) = 0 ∧ matBTasep 2 R (0, 1) (1, 0) = 0 ∧
      matBTasep 2 R (1, 0) (0, 1) = 1 ∧ matBTasep 2 R (1, 1) (1, 1) = 0 ∧
      matB'Tasep 2 R (0, 0) (0, 0) = 1 ∧ matB'Tasep 2 R (0, 1) (1, 0) = 1 ∧
      matB'Tasep 2 R (1, 0) (0, 1) = 0 ∧ matB'Tasep 2 R (1, 1) (1, 1) = 1 := by
  simp

/-- Permutation matrix reversing species labels `(a, b) ↦ (Fin.rev a, Fin.rev b)`. -/
def speciesRevMat (N : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π.1 = ν.1.rev ∧ π.2 = ν.2.rev then 1 else 0

@[simp]
theorem speciesRevMat_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    speciesRevMat N R π ν = if π.1 = ν.1.rev ∧ π.2 = ν.2.rev then 1 else 0 := by rfl

theorem speciesRevMat_mul_self (N : ℕ) (R : Type*) [Semiring R] :
    speciesRevMat N R * speciesRevMat N R = 1 := by
  ext π ν; rw [Matrix.mul_apply, Finset.sum_eq_single (π.1.rev, π.2.rev), Matrix.one_apply]
  · by_cases hp : π = ν
    · subst hp; simp [speciesRevMat_apply]
    · have hne : ¬ (π.1 = ν.1 ∧ π.2 = ν.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp only [speciesRevMat_apply, Fin.rev_rev, Fin.rev_inj, hne, ↓reduceIte, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp).symm
  · intro μ _ hμ
    have hne : ¬ (π.1 = μ.1.rev ∧ π.2 = μ.2.rev) := fun ⟨h1, h2⟩ ↦ hμ
      (Prod.ext ((Fin.rev_rev μ.1).symm.trans (congrArg Fin.rev h1.symm))
        ((Fin.rev_rev μ.2).symm.trans (congrArg Fin.rev h2.symm)))
    simp [speciesRevMat_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem speciesRevMat_conj {N : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) (π ν : Fin N × Fin N) :
    (speciesRevMat N R * M * speciesRevMat N R) π ν = M (π.1.rev, π.2.rev) (ν.1.rev, ν.2.rev) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ν.1.rev, ν.2.rev)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (π.1.rev, π.2.rev)]
    · simp [speciesRevMat_apply]
    · intro κ _ hκ
      have hne : ¬ (π.1 = κ.1.rev ∧ π.2 = κ.2.rev) := fun ⟨h1, h2⟩ ↦ hκ
        (Prod.ext ((Fin.rev_rev κ.1).symm.trans (congrArg Fin.rev h1.symm))
          ((Fin.rev_rev κ.2).symm.trans (congrArg Fin.rev h2.symm)))
      simp [speciesRevMat_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro μ _ hμ
    simp [speciesRevMat_apply, show ¬ (μ.1 = ν.1.rev ∧ μ.2 = ν.2.rev) from
      fun ⟨h1, h2⟩ ↦ hμ (Prod.ext h1 h2)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem speciesRevMat_conj_matB (N : ℕ) (R : Type*) [Semiring R] :
    speciesRevMat N R * matB N R * speciesRevMat N R = matB'Tasep N R := by
  ext π ν; rw [speciesRevMat_conj, matB_apply, matB'Tasep_apply]
  simp only [Fin.rev_inj, Fin.rev_le_rev]

theorem speciesRevMat_conj_matB' (N : ℕ) (R : Type*) [Semiring R] :
    speciesRevMat N R * matB' N R * speciesRevMat N R = matBTasep N R := by
  ext π ν; rw [speciesRevMat_conj, matB'_apply, matBTasep_apply]
  simp only [Fin.rev_inj, Fin.rev_lt_rev]

theorem speciesRevMat_conj_matBTasep (N : ℕ) (R : Type*) [Semiring R] :
    speciesRevMat N R * matBTasep N R * speciesRevMat N R = matB' N R := by
  ext π ν; rw [speciesRevMat_conj, matBTasep_apply, matB'_apply]
  simp only [Fin.rev_inj, Fin.rev_lt_rev]

theorem speciesRevMat_conj_matB'Tasep (N : ℕ) (R : Type*) [Semiring R] :
    speciesRevMat N R * matB'Tasep N R * speciesRevMat N R = matB N R := by
  ext π ν; rw [speciesRevMat_conj, matB'Tasep_apply, matB_apply]
  simp only [Fin.rev_inj, Fin.rev_le_rev]

/-- Species-reversal boundary symmetry between the drop–push-type boundary condition
`\eqref{4201000pm726611}` and the TASEP-type boundary condition `\eqref{4201000pm72661}`. -/
theorem speciesRev_symmetry_bc {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    (∀ x t, U x x t = matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t) ↔
      ∀ x t,
        speciesRevMat N ℂ * U x x t =
          matB'Tasep N ℂ * (speciesRevMat N ℂ * U (x - 1) x t) +
            matBTasep N ℂ * (speciesRevMat N ℂ * U x (x + 1) t) := by
  let J := speciesRevMat N ℂ
  have hJJ : J * J = 1 := speciesRevMat_mul_self N ℂ
  constructor
  · intro hbc x t
    calc J * U x x t
        = J * (matB N ℂ * (J * (J * U (x - 1) x t)) +
            matB' N ℂ * (J * (J * U x (x + 1) t))) := by
          rw [← Matrix.mul_assoc J J, hJJ, Matrix.one_mul, ← Matrix.mul_assoc J J, hJJ,
            Matrix.one_mul, hbc x t]
      _ = (J * matB N ℂ * J) * (J * U (x - 1) x t) +
            (J * matB' N ℂ * J) * (J * U x (x + 1) t) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = matB'Tasep N ℂ * (J * U (x - 1) x t) + matBTasep N ℂ * (J * U x (x + 1) t) := by
          rw [speciesRevMat_conj_matB, speciesRevMat_conj_matB']
  · intro hbc x t
    calc U x x t
        = J * (J * U x x t) := by rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
      _ = J * (matB'Tasep N ℂ * (J * U (x - 1) x t) +
            matBTasep N ℂ * (J * U x (x + 1) t)) := by rw [hbc x t]
      _ = (J * matB'Tasep N ℂ * J) * U (x - 1) x t +
            (J * matBTasep N ℂ * J) * U x (x + 1) t := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t := by
          rw [speciesRevMat_conj_matB'Tasep, speciesRevMat_conj_matBTasep]

/-! ### TASEP-type three-particle algebra and reducibility -/

/-- Two-site TASEP-type forward-jump operator $\mathbf{B}^{\mathrm{TASEP}}_i$ on `Word n N`. -/
def matBTasepOp (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    Matrix (Word n N) (Word n N) R :=
  twoSiteOp n i (matBTasep N R)

/-- Two-site TASEP-type backward-push operator $\mathbf{B}'^{\mathrm{TASEP}}_i$ on `Word n N`. -/
def matB'TasepOp (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    Matrix (Word n N) (Word n N) R :=
  twoSiteOp n i (matB'Tasep N R)

theorem matBTasepOp_def (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    matBTasepOp n N R i = twoSiteOp n i (matBTasep N R) := by rfl

theorem matB'TasepOp_def (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    matB'TasepOp n N R i = twoSiteOp n i (matB'Tasep N R) := by rfl

@[simp]
theorem matBTasepOp_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] (i : Fin (n - 1))
    (ν : Word n N) :
    matBTasepOp n N R i *ᵥ ket R ν =
      if ν (strand i) < ν (strandSucc i) then ket R (ν ∘ transposition i) else 0 := by
  have heq : matBTasep N R = swapKernelMat N (fun a b ↦ if a < b then (1 : R) else 0) := by
    ext π ν'
    by_cases h : π.1 = ν'.2 ∧ π.2 = ν'.1
    · simp [matBTasep_apply, swapKernelMat, h]
    · have h' : ¬ (π.1 = ν'.2 ∧ π.2 = ν'.1 ∧ ν'.1 < ν'.2) := fun x ↦ h ⟨x.1, x.2.1⟩
      simp [matBTasep_apply, swapKernelMat, h, h']
  rw [matBTasepOp_def, heq, twoSiteOp_swapKernel_mulVec_ket]
  by_cases h : ν (strand i) < ν (strandSucc i) <;> simp [h]

@[simp]
theorem matB'TasepOp_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] (i : Fin (n - 1))
    (ν : Word n N) :
    matB'TasepOp n N R i *ᵥ ket R ν =
      if ν (strandSucc i) ≤ ν (strand i) then ket R (ν ∘ transposition i) else 0 := by
  have heq : matB'Tasep N R = swapKernelMat N (fun a b ↦ if b ≤ a then (1 : R) else 0) := by
    ext π ν'
    by_cases h : π.1 = ν'.2 ∧ π.2 = ν'.1
    · simp [matB'Tasep_apply, swapKernelMat, h]
    · have h' : ¬ (π.1 = ν'.2 ∧ π.2 = ν'.1 ∧ ν'.2 ≤ ν'.1) := fun x ↦ h ⟨x.1, x.2.1⟩
      simp [matB'Tasep_apply, swapKernelMat, h, h']
  rw [matB'TasepOp_def, heq, twoSiteOp_swapKernel_mulVec_ket]
  by_cases h : ν (strandSucc i) ≤ ν (strand i) <;> simp [h]

private theorem matBTasepOp_3_0 {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matBTasepOp 3 N R 0 *ᵥ ket R ν = if ν 0 < ν 1 then ket R ![ν 1, ν 0, ν 2] else 0 := by
  rw [matBTasepOp_mulVec_ket, strand_3_0, strandSucc_3_0, word3_comp_t0]

private theorem matB'TasepOp_3_0 {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matB'TasepOp 3 N R 0 *ᵥ ket R ν = if ν 1 ≤ ν 0 then ket R ![ν 1, ν 0, ν 2] else 0 := by
  rw [matB'TasepOp_mulVec_ket, strand_3_0, strandSucc_3_0, word3_comp_t0]

private theorem matBTasepOp_3_1 {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matBTasepOp 3 N R 1 *ᵥ ket R ν = if ν 1 < ν 2 then ket R ![ν 0, ν 2, ν 1] else 0 := by
  rw [matBTasepOp_mulVec_ket, strand_3_1, strandSucc_3_1, word3_comp_t1]

private theorem matB'TasepOp_3_1 {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matB'TasepOp 3 N R 1 *ᵥ ket R ν = if ν 2 ≤ ν 1 then ket R ![ν 0, ν 2, ν 1] else 0 := by
  rw [matB'TasepOp_mulVec_ket, strand_3_1, strandSucc_3_1, word3_comp_t1]

/-- Three-particle braid identity for the TASEP-type long-range swap operators. -/
theorem tasepType_threeParticle_braid (N : ℕ) (R : Type*) [Semiring R] :
    matB'TasepOp 3 N R 0 * matB'TasepOp 3 N R 1 * matBTasepOp 3 N R 0 =
      matBTasepOp 3 N R 1 * matB'TasepOp 3 N R 0 * matB'TasepOp 3 N R 1 := by
  apply matrix_ext_ket; intro ν
  simp only [← Matrix.mulVec_mulVec]
  rw [matBTasepOp_3_0, matB'TasepOp_3_1]
  by_cases h01 : ν 0 < ν 1 <;> by_cases h21 : ν 2 ≤ ν 1
  · simp only [h01, h21, ↓reduceIte]
    rw [matB'TasepOp_3_1, matB'TasepOp_3_0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    by_cases h20 : ν 2 ≤ ν 0
    · simp only [h20, ↓reduceIte]
      rw [matB'TasepOp_3_0, matBTasepOp_3_1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h21, h01, ↓reduceIte]
    · simp only [h20, ↓reduceIte, Matrix.mulVec_zero]
  · simp only [h01, h21, ↓reduceIte, Matrix.mulVec_zero]
    rw [matB'TasepOp_3_1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, show ¬ ν 2 ≤ ν 0 from fun h20 ↦ h21 (le_trans h20 h01.le), ↓reduceIte,
      Matrix.mulVec_zero]
  · simp only [h01, h21, ↓reduceIte, Matrix.mulVec_zero]
    rw [matB'TasepOp_3_0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    by_cases h20 : ν 2 ≤ ν 0
    · simp only [h20, ↓reduceIte]
      rw [matBTasepOp_3_1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h01, ↓reduceIte]
    · simp only [h20, ↓reduceIte, Matrix.mulVec_zero]
  · simp [h01, h21]

private theorem triple_tasep_ket_zero {N : ℕ} {R : Type*} [Semiring R]
    {P Q S : Prop} [Decidable P] [Decidable Q] [Decidable S]
    {A B C : Matrix (Word 3 N) (Word 3 N) R} {ν ν₁ ν₂ ν₃ : Word 3 N}
    (hC : C *ᵥ ket R ν = if P then ket R ν₁ else 0)
    (hB : B *ᵥ ket R ν₁ = if Q then ket R ν₂ else 0)
    (hA : A *ᵥ ket R ν₂ = if S then ket R ν₃ else 0)
    (hbot : P → Q → S → False) : (A * B * C) *ᵥ ket R ν = 0 := by
  simp only [← Matrix.mulVec_mulVec, hC]
  by_cases h1 : P
  · simp only [h1, ↓reduceIte, hB]
    by_cases h2 : Q
    · simp only [h2, ↓reduceIte, hA]
      exact ite_eq_right_iff.mpr fun h3 ↦ False.elim (hbot h1 h2 h3)
    · simp only [h2, ↓reduceIte, Matrix.mulVec_zero]
  · simp only [h1, ↓reduceIte, Matrix.mulVec_zero]

/-- Vanishing of the four alternating three-particle triple products for the TASEP-type
operators. -/
theorem tasepType_triple_vanish (N : ℕ) (R : Type*) [Semiring R] :
    matBTasepOp 3 N R 1 * matB'TasepOp 3 N R 0 * matBTasepOp 3 N R 1 = 0 ∧
      matB'TasepOp 3 N R 1 * matBTasepOp 3 N R 0 * matB'TasepOp 3 N R 1 = 0 ∧
      matB'TasepOp 3 N R 0 * matBTasepOp 3 N R 1 * matB'TasepOp 3 N R 0 = 0 ∧
      matBTasepOp 3 N R 0 * matB'TasepOp 3 N R 1 * matBTasepOp 3 N R 0 = 0 := by
  refine ⟨matrix_ext_ket fun ν ↦ ?_, matrix_ext_ket fun ν ↦ ?_,
    matrix_ext_ket fun ν ↦ ?_, matrix_ext_ket fun ν ↦ ?_⟩
  · rw [Matrix.zero_mulVec]
    exact triple_tasep_ket_zero (matBTasepOp_3_1 R ν) (matB'TasepOp_3_0 R _)
      (matBTasepOp_3_1 R _) fun h1 h2 h3 ↦ by
        simp only [v3_0, v3_1, v3_2] at h1 h2 h3
        exact lt_irrefl _ (lt_trans (lt_of_lt_of_le h1 h2) h3)
  · rw [Matrix.zero_mulVec]
    exact triple_tasep_ket_zero (matB'TasepOp_3_1 R ν) (matBTasepOp_3_0 R _)
      (matB'TasepOp_3_1 R _) fun h1 h2 h3 ↦ by
        simp only [v3_0, v3_1, v3_2] at h1 h2 h3
        exact lt_irrefl _ (lt_of_lt_of_le h2 (le_trans h1 h3))
  · rw [Matrix.zero_mulVec]
    exact triple_tasep_ket_zero (matB'TasepOp_3_0 R ν) (matBTasepOp_3_1 R _)
      (matB'TasepOp_3_0 R _) fun h1 h2 h3 ↦ by
        simp only [v3_0, v3_1, v3_2] at h1 h2 h3
        exact lt_irrefl _ (lt_of_le_of_lt (le_trans h3 h1) h2)
  · rw [Matrix.zero_mulVec]
    exact triple_tasep_ket_zero (matBTasepOp_3_0 R ν) (matB'TasepOp_3_1 R _)
      (matBTasepOp_3_0 R _) fun h1 h2 h3 ↦ by
        simp only [v3_0, v3_1, v3_2] at h1 h2 h3
        exact lt_irrefl _ (lt_trans h1 (lt_of_lt_of_le h3 h2))

/-- Square-nilpotency of $(\mathbf{I} \otimes \mathbf{B}^{\mathrm{TASEP}})
(\mathbf{B}'^{\mathrm{TASEP}} \otimes \mathbf{I})$. -/
theorem tasepType_nilpotent_sq (N : ℕ) (R : Type*) [Semiring R] :
    (matBTasepOp 3 N R 1 * matB'TasepOp 3 N R 0) ^ 2 = 0 := by
  rw [sq]
  calc matBTasepOp 3 N R 1 * matB'TasepOp 3 N R 0 * (matBTasepOp 3 N R 1 * matB'TasepOp 3 N R 0)
      = matBTasepOp 3 N R 1 * (matB'TasepOp 3 N R 0 * matBTasepOp 3 N R 1 *
          matB'TasepOp 3 N R 0) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [(tasepType_triple_vanish N R).2.2.1, Matrix.mul_zero]

/-- First three-particle pairwise boundary condition for the TASEP-type model (`x₁ = x₂`). -/
def threeParticleBC₁Tasep {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (x x' : ℤ) (t : ℝ),
    U ![x, x, x'] t =
      matBTasepOp 3 N ℂ 0 * U ![x - 1, x, x'] t + matB'TasepOp 3 N ℂ 0 * U ![x, x + 1, x'] t

/-- Second three-particle pairwise boundary condition for the TASEP-type model (`x₂ = x₃`). -/
def threeParticleBC₂Tasep {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (x' x : ℤ) (t : ℝ),
    U ![x', x, x] t =
      matBTasepOp 3 N ℂ 1 * U ![x', x - 1, x] t + matB'TasepOp 3 N ℂ 1 * U ![x', x, x + 1] t

/-- Three-particle TASEP-type master equation when particles 1 and 2 are adjacent. -/
def threeParticleMasterEqAdjLeftTasep {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 0 + 1, X 2] t + U ![X 0, X 0 + 1, X 2 - 1] t +
      matBTasepOp 3 N ℂ 0 * U ![X 0 - 1, X 0, X 2] t +
      matB'TasepOp 3 N ℂ 0 * U ![X 0, X 0 + 1, X 2] t - (3 : ℂ) • U X t) t

/-- Three-particle TASEP-type master equation when particles 2 and 3 are adjacent. -/
def threeParticleMasterEqAdjRightTasep {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 1, X 1 + 1] t + U ![X 0, X 1 - 1, X 1 + 1] t +
      matBTasepOp 3 N ℂ 1 * U ![X 0, X 1 - 1, X 1] t +
      matB'TasepOp 3 N ℂ 1 * U ![X 0, X 1, X 1 + 1] t - (3 : ℂ) • U X t) t

/-- Three-particle TASEP-type master equation for a fully adjacent cluster `(x, x + 1, x + 2)`. -/
def threeParticleMasterEqClusterTasep {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 0 + 1, X 0 + 2] t + matBTasepOp 3 N ℂ 0 * U ![X 0 - 1, X 0, X 0 + 2] t +
      (matBTasepOp 3 N ℂ 1 * matBTasepOp 3 N ℂ 0) * U ![X 0 - 1, X 0, X 0 + 1] t +
      (matB'TasepOp 3 N ℂ 0 + matB'TasepOp 3 N ℂ 1 +
        matB'TasepOp 3 N ℂ 0 * matB'TasepOp 3 N ℂ 1 * matBTasepOp 3 N ℂ 0) *
        U ![X 0, X 0 + 1, X 0 + 2] t - (3 : ℂ) • U X t) t

@[simp] theorem threeParticleBC₁Tasep_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleBC₁Tasep U ↔ ∀ (x x' : ℤ) (t : ℝ), U ![x, x, x'] t =
      matBTasepOp 3 N ℂ 0 * U ![x - 1, x, x'] t + matB'TasepOp 3 N ℂ 0 * U ![x, x + 1, x'] t :=
  Iff.rfl

@[simp] theorem threeParticleBC₂Tasep_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleBC₂Tasep U ↔ ∀ (x' x : ℤ) (t : ℝ), U ![x', x, x] t =
      matBTasepOp 3 N ℂ 1 * U ![x', x - 1, x] t + matB'TasepOp 3 N ℂ 1 * U ![x', x, x + 1] t :=
  Iff.rfl

private theorem shiftLeftAt_three_0 (X : PosVec 3) :
    shiftLeftAt X 0 = ![X 0 - 1, X 1, X 2] := by funext k; fin_cases k <;> simp
private theorem shiftLeftAt_three_1 (X : PosVec 3) :
    shiftLeftAt X 1 = ![X 0, X 1 - 1, X 2] := by funext k; fin_cases k <;> simp
private theorem shiftLeftAt_three_2 (X : PosVec 3) :
    shiftLeftAt X 2 = ![X 0, X 1, X 2 - 1] := by funext k; fin_cases k <;> simp

/-- Three-particle two-particle reducibility for the TASEP-type long-range swap model
(`\eqref{4201000pm72661}`, line 1990). -/
theorem tasepType_threeParticle_reducibility {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ)
    (hfree : threeParticleFreeODE U) (hbc₁ : threeParticleBC₁Tasep U)
    (hbc₂ : threeParticleBC₂Tasep U) (X : PosVec 3) (t : ℝ) :
    (X 0 < X 1 - 1 ∧ X 1 < X 2 - 1 → threeParticleMasterEqSep U X t) ∧
      (X 1 = X 0 + 1 ∧ X 1 < X 2 - 1 → threeParticleMasterEqAdjLeftTasep U X t) ∧
      (X 0 < X 1 - 1 ∧ X 2 = X 1 + 1 → threeParticleMasterEqAdjRightTasep U X t) ∧
      (X 1 = X 0 + 1 ∧ X 2 = X 1 + 1 → threeParticleMasterEqClusterTasep U X t) := by
  have hbase : HasMatrixDerivAt (fun s ↦ U X s)
      (U ![X 0 - 1, X 1, X 2] t + U ![X 0, X 1 - 1, X 2] t + U ![X 0, X 1, X 2 - 1] t -
        (3 : ℂ) • U X t) t := by
    simpa only [shiftLeftAt_three_0, shiftLeftAt_three_1, shiftLeftAt_three_2] using
      (threeParticleFreeODE_iff U).mp hfree X t
  rw [threeParticleBC₁Tasep_iff] at hbc₁; rw [threeParticleBC₂Tasep_iff] at hbc₂
  refine ⟨fun _ ↦ (threeParticleMasterEqSep_iff U X t).mpr hbase, ?_, ?_, ?_⟩
  · rintro ⟨h1, _⟩; have h1sub : X 1 - 1 = X 0 := by omega
    refine hbase.congr_deriv ?_; rw [h1sub, h1, hbc₁ (X 0) (X 2) t]; abel
  · rintro ⟨_, h2⟩; have h2sub : X 2 - 1 = X 1 := by omega
    refine hbase.congr_deriv ?_; rw [h2sub, h2, hbc₂ (X 0) (X 1) t]; abel
  · rintro ⟨h1, h2⟩
    have h1sub : X 1 - 1 = X 0 := by omega
    have h2' : X 2 = X 0 + 2 := by omega
    have h2sub : X 2 - 1 = X 0 + 1 := by omega
    set B₀ := matBTasepOp 3 N ℂ 0; set B₁ := matBTasepOp 3 N ℂ 1
    set B'₀ := matB'TasepOp 3 N ℂ 0; set B'₁ := matB'TasepOp 3 N ℂ 1
    have hstep1 : U ![X 0, X 0 + 1, X 0 + 1] t =
        B₁ * U ![X 0, X 0, X 0 + 1] t + B'₁ * U ![X 0, X 0 + 1, X 0 + 2] t := by
      have h := hbc₂ (X 0) (X 0 + 1) t
      have hs : X 0 + 1 - 1 = X 0 := by omega
      have ha : X 0 + 1 + 1 = X 0 + 2 := by omega
      rwa [hs, ha] at h
    have hstep2 : (1 - B₁ * B'₀) * U ![X 0, X 0 + 1, X 0 + 1] t =
        B₁ * B₀ * U ![X 0 - 1, X 0, X 0 + 1] t + B'₁ * U ![X 0, X 0 + 1, X 0 + 2] t := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      calc U ![X 0, X 0 + 1, X 0 + 1] t - B₁ * B'₀ * U ![X 0, X 0 + 1, X 0 + 1] t
          = B₁ * (B₀ * U ![X 0 - 1, X 0, X 0 + 1] t + B'₀ * U ![X 0, X 0 + 1, X 0 + 1] t) +
              B'₁ * U ![X 0, X 0 + 1, X 0 + 2] t - B₁ * B'₀ * U ![X 0, X 0 + 1, X 0 + 1] t := by
            nth_rw 1 [hstep1, hbc₁ (X 0) (X 0 + 1) t]
        _ = B₁ * B₀ * U ![X 0 - 1, X 0, X 0 + 1] t + B'₁ * U ![X 0, X 0 + 1, X 0 + 2] t := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]; abel
    have hsq : (B₁ * B'₀) * (B₁ * B'₀) = 0 := by simpa only [sq] using tasepType_nilpotent_sq N ℂ
    have hinv : (1 + B₁ * B'₀) * (1 - B₁ * B'₀) = 1 := by
      simp only [add_mul, mul_sub, one_mul, mul_one, hsq]; abel
    have hcluster : U ![X 0, X 0 + 1, X 0 + 1] t =
        (B₁ * B₀) * U ![X 0 - 1, X 0, X 0 + 1] t +
          (B'₁ + B'₀ * B'₁ * B₀) * U ![X 0, X 0 + 1, X 0 + 2] t := by
      have hsolve : U ![X 0, X 0 + 1, X 0 + 1] t =
          (1 + B₁ * B'₀) * (B₁ * B₀ * U ![X 0 - 1, X 0, X 0 + 1] t +
            B'₁ * U ![X 0, X 0 + 1, X 0 + 2] t) := by
        calc U ![X 0, X 0 + 1, X 0 + 1] t
            = ((1 + B₁ * B'₀) * (1 - B₁ * B'₀)) * U ![X 0, X 0 + 1, X 0 + 1] t := by
                rw [hinv, Matrix.one_mul]
          _ = (1 + B₁ * B'₀) * ((1 - B₁ * B'₀) * U ![X 0, X 0 + 1, X 0 + 1] t) :=
                Matrix.mul_assoc _ _ _
          _ = _ := by rw [hstep2]
      have ht1 : (1 + B₁ * B'₀) * (B₁ * B₀) = B₁ * B₀ := by
        rw [Matrix.add_mul, Matrix.one_mul, ← Matrix.mul_assoc,
          (tasepType_triple_vanish N ℂ).1, Matrix.zero_mul, add_zero]
      have ht2 : (1 + B₁ * B'₀) * B'₁ = B'₁ + B'₀ * B'₁ * B₀ := by
        rw [Matrix.add_mul, Matrix.one_mul, tasepType_threeParticle_braid N ℂ]
      rw [hsolve, Matrix.mul_add, ← Matrix.mul_assoc, ht1, ← Matrix.mul_assoc, ht2]
    refine hbase.congr_deriv ?_
    rw [h1sub, h2sub, h1, h2', hbc₁ (X 0) (X 0 + 2) t, hcluster]
    change U ![X 0 - 1, X 0 + 1, X 0 + 2] t +
        (B₀ * U ![X 0 - 1, X 0, X 0 + 2] t + B'₀ * U ![X 0, X 0 + 1, X 0 + 2] t) +
        (B₁ * B₀ * U ![X 0 - 1, X 0, X 0 + 1] t +
          (B'₁ + B'₀ * B'₁ * B₀) * U ![X 0, X 0 + 1, X 0 + 2] t) - (3 : ℂ) • U X t =
      U ![X 0 - 1, X 0 + 1, X 0 + 2] t + B₀ * U ![X 0 - 1, X 0, X 0 + 2] t +
        (B₁ * B₀) * U ![X 0 - 1, X 0, X 0 + 1] t +
        (B'₀ + B'₁ + B'₀ * B'₁ * B₀) * U ![X 0, X 0 + 1, X 0 + 2] t - (3 : ℂ) • U X t
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]; abel

/-! ### TASEP-type scattering matrix, Yang–Baxter equation, and $N = 1$ reduction -/

/-- Scalar two-particle scattering amplitude for the TASEP-type model: equals
$-(1 - \xi_\beta) / (1 - \xi_\alpha)$ for `a = b`, $\xi_\beta$ for `b < a`, and
$\xi_\alpha^{-1}$ for `a < b`. -/
noncomputable def scatterFactorTasep (ξβ ξα : ℂ) {N : ℕ} (a b : Fin N) : ℂ :=
  if a = b then -(1 - ξβ) / (1 - ξα) else if b < a then ξβ else ξα⁻¹

@[simp]
theorem scatterFactorTasep_same (ξβ ξα : ℂ) {N : ℕ} (a : Fin N) :
    scatterFactorTasep ξβ ξα a a = -(1 - ξβ) / (1 - ξα) := by simp [scatterFactorTasep]

theorem scatterFactorTasep_of_gt (ξβ ξα : ℂ) {N : ℕ} {a b : Fin N} (h : b < a) :
    scatterFactorTasep ξβ ξα a b = ξβ := by simp [scatterFactorTasep, ne_of_gt h, h]

theorem scatterFactorTasep_of_lt (ξβ ξα : ℂ) {N : ℕ} {a b : Fin N} (h : a < b) :
    scatterFactorTasep ξβ ξα a b = ξα⁻¹ := by
  simp [scatterFactorTasep, ne_of_lt h, not_lt_of_gt h]

/-- Closed-form $N^2 \times N^2$ TASEP-type scattering matrix
$\mathbf{R}^{\mathrm{TASEP}}_{\beta\alpha}$. -/
noncomputable def matRTasep (N : ℕ) (ξβ ξα : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun π ν ↦ if π.1 = ν.2 ∧ π.2 = ν.1 then scatterFactorTasep ξβ ξα ν.1 ν.2 else 0

@[simp]
theorem matRTasep_apply {N : ℕ} (ξβ ξα : ℂ) (π ν : Fin N × Fin N) :
    matRTasep N ξβ ξα π ν =
      if π.1 = ν.2 ∧ π.2 = ν.1 then scatterFactorTasep ξβ ξα ν.1 ν.2 else 0 := by rfl

/-- Scattering denominator
$\mathbf{I} \otimes \mathbf{I} - \xi_\beta^{-1}\mathbf{B}^{\mathrm{TASEP}} - \xi_\alpha
\mathbf{B}'^{\mathrm{TASEP}}$ for the TASEP-type model. -/
noncomputable def scatteringDenomTasep (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  1 - ξβ⁻¹ • matBTasep N ℂ - ξα • matB'Tasep N ℂ

@[simp]
theorem scatteringDenomTasep_apply {N : ℕ} (ξβ ξα : ℂ) (π ν : Fin N × Fin N) :
    scatteringDenomTasep N ξβ ξα π ν =
      (if π = ν then (1 : ℂ) else 0) -
        ξβ⁻¹ * (if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2 then 1 else 0) -
        ξα * (if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 ≤ ν.1 then 1 else 0) := by
  simp [scatteringDenomTasep, Matrix.one_apply, matBTasep_apply, matB'Tasep_apply]

/-- Literal matrix-inverse definition of the TASEP-type two-particle scattering matrix. -/
noncomputable def matRTasepInv (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  -(scatteringDenomTasep N ξβ ξα)⁻¹ * scatteringDenomTasep N ξα ξβ

private theorem scatteringDenomTasep_eq_swapBlock (N : ℕ) (ξβ ξα : ℂ) :
    scatteringDenomTasep N ξβ ξα =
      swapBlockMat N (fun _ _ ↦ 1) (fun a b ↦ if a < b then -ξβ⁻¹ else -ξα) := by
  ext π ν; simp only [scatteringDenomTasep_apply, swapBlockMat, Matrix.of_apply]
  by_cases hswap : π.1 = ν.2 ∧ π.2 = ν.1
  · rcases lt_or_ge ν.1 ν.2 with hlt | hle
    · simp [hswap, hlt, not_le_of_gt hlt]; ring
    · simp [hswap, hle, not_lt_of_ge hle]; ring
  · have h1 : ¬ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 < ν.2) := fun h ↦ hswap ⟨h.1, h.2.1⟩
    have h2 : ¬ (π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 ≤ ν.1) := fun h ↦ hswap ⟨h.1, h.2.1⟩
    simp [hswap, h1, h2]

private theorem matRTasep_eq_swapBlock (N : ℕ) (ξβ ξα : ℂ) :
    matRTasep N ξβ ξα = swapBlockMat N (fun _ _ ↦ 0) (scatterFactorTasep ξβ ξα) := by
  ext π ν; simp [matRTasep_apply, swapBlockMat]

/-- Equivalence of the inverse-based and closed-form TASEP-type two-particle scattering
matrices. -/
theorem matRTasepInv_eq_matRTasep (N : ℕ) {ξβ ξα : ℂ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0)
    (hα1 : ξα ≠ 1) (hneq : 2 ≤ N → ξα ≠ ξβ) :
    matRTasepInv N ξβ ξα = matRTasep N ξβ ξα := by
  have h1α : 1 - ξα ≠ 0 := sub_ne_zero.mpr hα1.symm
  let invS := swapBlockMat N (fun a b ↦ if a = b then (1 - ξα)⁻¹ else (1 - ξα * ξβ⁻¹)⁻¹)
    (fun a b ↦ if a = b then 0 else (1 - ξα * ξβ⁻¹)⁻¹ * (if a < b then ξβ⁻¹ else ξα))
  have hrinv : scatteringDenomTasep N ξβ ξα * invS = 1 := by
    rw [scatteringDenomTasep_eq_swapBlock]; ext π ν
    rw [swapBlockMat_mul, Matrix.one_apply]
    by_cases hdiag : ν.1 = ν.2
    · simp only [hdiag, ↓reduceIte, lt_self_iff_false, add_zero, ← sub_eq_add_neg,
        mul_inv_cancel₀ h1α]
    · have h2N : 2 ≤ N := by
        have : ν.1.1 ≠ ν.2.1 := fun h ↦ hdiag (Fin.ext h)
        have := ν.1.2; have := ν.2.2; omega
      have hsub : ξβ - ξα ≠ 0 := sub_ne_zero.mpr (hneq h2N).symm
      have hdet : 1 - ξα * ξβ⁻¹ ≠ 0 := by
        intro h; apply hneq h2N
        calc ξα = ξα * ξβ⁻¹ * ξβ := by rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
          _ = ξβ := by rw [(sub_eq_zero.mp h).symm, one_mul]
      simp only [hdiag, ↓reduceIte]
      rcases lt_or_gt_of_ne hdiag with hlt | hgt
      · have hngt : ¬ ν.2 < ν.1 := not_lt_of_gt hlt
        by_cases h1 : π = ν
        · subst h1; simp only [↓reduceIte, hlt, hngt, one_mul]; field_simp; ring
        · by_cases h2 : π.1 = ν.2 ∧ π.2 = ν.1
          · have h2' : π ≠ ν := fun e ↦ hdiag (e ▸ h2.1)
            simp only [h2', h2, and_self, ↓reduceIte, hlt, one_mul]; ring
          · simp [h1, h2]
      · have hngt : ¬ ν.1 < ν.2 := not_lt_of_gt hgt
        by_cases h1 : π = ν
        · subst h1; simp only [↓reduceIte, hgt, hngt, one_mul]; field_simp; ring
        · by_cases h2 : π.1 = ν.2 ∧ π.2 = ν.1
          · have h2' : π ≠ ν := fun e ↦ hdiag (e ▸ h2.1)
            simp only [h2', h2, and_self, ↓reduceIte, hngt, one_mul]; ring
          · simp [h1, h2]
  have hlin : scatteringDenomTasep N ξβ ξα * matRTasep N ξβ ξα =
      -scatteringDenomTasep N ξα ξβ := by
    rw [scatteringDenomTasep_eq_swapBlock, matRTasep_eq_swapBlock,
      scatteringDenomTasep_eq_swapBlock]
    ext π ν; rw [Matrix.neg_apply, swapBlockMat_mul, swapBlockMat, Matrix.of_apply]
    by_cases hdiag : ν.1 = ν.2
    · rcases π with ⟨π₁, π₂⟩; rcases ν with ⟨ν₁, ν₂⟩; dsimp at hdiag; subst hdiag
      by_cases h : π₁ = ν₁ ∧ π₂ = ν₁
      · rcases h with ⟨rfl, rfl⟩
        simp only [↓reduceIte, lt_self_iff_false, zero_add, scatterFactorTasep_same, and_self]
        field_simp; ring
      · have hns : ¬ (π₁ = ν₁ ∧ π₂ = ν₁) := h
        simp [Prod.mk.injEq, hns]
    · simp only [hdiag, ↓reduceIte, mul_zero, zero_add, one_mul]
      rcases lt_or_gt_of_ne hdiag with hlt | hgt
      · have hngt : ¬ ν.2 < ν.1 := not_lt_of_gt hlt
        rw [scatterFactorTasep_of_lt ξβ ξα hlt]
        by_cases h1 : π = ν
        · subst h1
          have hns : ¬ (π.1 = π.2 ∧ π.2 = π.1) := fun h ↦ hdiag h.1
          simp [hns, hngt, mul_inv_cancel₀ hα0]
        · by_cases h2 : π.1 = ν.2 ∧ π.2 = ν.1
          · simp [h1, h2, hlt]
          · simp [h1, h2]
      · have hngt : ¬ ν.1 < ν.2 := not_lt_of_gt hgt
        rw [scatterFactorTasep_of_gt ξβ ξα hgt]
        by_cases h1 : π = ν
        · subst h1
          have hns : ¬ (π.1 = π.2 ∧ π.2 = π.1) := fun h ↦ hdiag h.1
          simp [hns, hgt, inv_mul_cancel₀ hβ0]
        · by_cases h2 : π.1 = ν.2 ∧ π.2 = ν.1
          · simp [h1, h2, hngt]
          · simp [h1, h2]
  have hdet : IsUnit (scatteringDenomTasep N ξβ ξα).det :=
    Matrix.isUnit_det_of_right_inverse hrinv
  calc matRTasepInv N ξβ ξα
      = (scatteringDenomTasep N ξβ ξα)⁻¹ * (-scatteringDenomTasep N ξα ξβ) := by
          rw [matRTasepInv, neg_mul, mul_neg]
    _ = (scatteringDenomTasep N ξβ ξα)⁻¹ *
          (scatteringDenomTasep N ξβ ξα * matRTasep N ξβ ξα) := by rw [hlin]
    _ = ((scatteringDenomTasep N ξβ ξα)⁻¹ * scatteringDenomTasep N ξβ ξα) *
          matRTasep N ξβ ξα := by rw [Matrix.mul_assoc]
    _ = matRTasep N ξβ ξα := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- $n$-particle two-site TASEP-type scattering operator
$\mathbf{T}^{\mathrm{TASEP}}_{i,\beta\alpha}$. -/
noncomputable def matTTasep (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    Matrix (Word n N) (Word n N) ℂ :=
  twoSiteOp n i (matRTasep N ξβ ξα)

@[simp]
theorem matTTasep_mulVec_ket {n N : ℕ} (i : Fin (n - 1)) (ξβ ξα : ℂ) (ν : Word n N) :
    matTTasep n N i ξβ ξα *ᵥ ket ℂ ν =
      scatterFactorTasep ξβ ξα (ν (strand i)) (ν (strandSucc i)) •
        ket ℂ (ν ∘ transposition i) := by
  rw [matTTasep]; exact twoSiteOp_swapKernel_mulVec_ket i (scatterFactorTasep ξβ ξα) ν

/-- Relation `(C1)` for the TASEP-type two-site scattering operators. -/
theorem matTTasep_comm_of_disjoint {n N : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) (ξβ ξα ξδ ξγ : ℂ) :
    matTTasep n N i ξβ ξα * matTTasep n N j ξδ ξγ =
      matTTasep n N j ξδ ξγ * matTTasep n N i ξβ ξα :=
  twoSiteOp_comm_of_disjoint h _ _

/-- Relation `(C2)` (unitarity) for the TASEP-type two-site scattering operators. -/
theorem matTTasep_mul_self_swap {n N : ℕ} (i : Fin (n - 1)) {ξβ ξα : ℂ}
    (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0) (hα1 : ξα ≠ 1) (hβ1 : ξβ ≠ 1) :
    matTTasep n N i ξβ ξα * matTTasep n N i ξα ξβ = 1 := by
  apply matrix_ext_ket; intro ν
  rw [← Matrix.mulVec_mulVec, matTTasep_mulVec_ket, Matrix.mulVec_smul, matTTasep_mulVec_ket,
    smul_smul, Matrix.one_mulVec]
  have hcomp : (ν ∘ transposition i) ∘ transposition i = ν := by
    funext k; change ν ((transposition i * transposition i) k) = ν k
    rw [transposition_mul_self]; rfl
  rw [hcomp, Function.comp_apply, Function.comp_apply, transposition_apply_strand,
    transposition_apply_strandSucc]
  have hunit : scatterFactorTasep ξα ξβ (ν (strand i)) (ν (strandSucc i)) *
      scatterFactorTasep ξβ ξα (ν (strandSucc i)) (ν (strand i)) = 1 := by
    rcases lt_trichotomy (ν (strand i)) (ν (strandSucc i)) with hlt | heq | hgt
    · rw [scatterFactorTasep_of_lt ξα ξβ hlt, scatterFactorTasep_of_gt ξβ ξα hlt,
        inv_mul_cancel₀ hβ0]
    · rw [heq, scatterFactorTasep_same, scatterFactorTasep_same]
      have h1α : 1 - ξα ≠ 0 := sub_ne_zero.mpr hα1.symm
      have h1β : 1 - ξβ ≠ 0 := sub_ne_zero.mpr hβ1.symm
      field_simp
    · rw [scatterFactorTasep_of_gt ξα ξβ hgt, scatterFactorTasep_of_lt ξβ ξα hgt,
        mul_inv_cancel₀ hα0]
  rw [hunit, one_smul]

/-- General-$n$ Yang–Baxter equation `(C3)` for `matTTasep` on adjacent indices `i + 1 = j`. -/
theorem matTTasep_ybe {n N : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) (ξγ ξβ ξα : ℂ) :
    matTTasep n N i ξγ ξβ * matTTasep n N j ξγ ξα * matTTasep n N i ξβ ξα =
      matTTasep n N j ξβ ξα * matTTasep n N i ξγ ξα * matTTasep n N j ξγ ξβ :=
  twoSiteOp_swapKernel_ybe hij _ _ _

/-- Yang–Baxter equation `(C3)` / `\eqref{eq:YB-again}` for `matRTasep` (line 1990). -/
theorem matRTasep_ybe (N : ℕ) (ξγ ξβ ξα : ℂ) :
    matTTasep 3 N ⟨0, by omega⟩ ξγ ξβ * matTTasep 3 N ⟨1, by omega⟩ ξγ ξα *
        matTTasep 3 N ⟨0, by omega⟩ ξβ ξα =
      matTTasep 3 N ⟨1, by omega⟩ ξβ ξα * matTTasep 3 N ⟨0, by omega⟩ ξγ ξα *
        matTTasep 3 N ⟨1, by omega⟩ ξγ ξβ :=
  matTTasep_ybe (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl ξγ ξβ ξα

/-- Single-species reduction ($N = 1$, Table `tab:classification`): TASEP-type reduces to the
classical TASEP boundary condition ($\mathbf{B}^{\mathrm{TASEP}} = 0,
\mathbf{B}'^{\mathrm{TASEP}} = 1$), while drop–push-type reduces to the classical drop–push
boundary condition ($\mathbf{B} = 1, \mathbf{B}' = 0$). -/
theorem singleSpecies_reduction (R : Type*) [Zero R] [One R] :
    matBTasep 1 R = 0 ∧ matB'Tasep 1 R = 1 ∧ matB 1 R = 1 ∧ matB' 1 R = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext π ν; simp [matBTasep_apply, Subsingleton.elim ν.1 ν.2]
  · ext ⟨π₁, π₂⟩ ⟨ν₁, ν₂⟩
    rw [Subsingleton.elim π₁ ν₁, Subsingleton.elim π₂ ν₂, Subsingleton.elim ν₁ ν₂]
    simp [matB'Tasep_apply]
  · ext ⟨π₁, π₂⟩ ⟨ν₁, ν₂⟩
    rw [Subsingleton.elim π₁ ν₁, Subsingleton.elim π₂ ν₂, Subsingleton.elim ν₁ ν₂]
    simp [matB_apply]
  · ext π ν; simp [matB'_apply, Subsingleton.elim ν.1 ν.2]

/-- Single-species boundary-condition equations for $N = 1$:
$\mathbf{U}(x,x;t) = \mathbf{U}(x,x+1;t)$ for TASEP-type and
$\mathbf{U}(x,x;t) = \mathbf{U}(x-1,x;t)$ for drop–push-type. -/
theorem singleSpecies_bc_reduction
    (U : ℤ → ℤ → ℝ → Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (x : ℤ) (t : ℝ) :
    (matBTasep 1 ℂ * U (x - 1) x t + matB'Tasep 1 ℂ * U x (x + 1) t = U x (x + 1) t) ∧
      (matB 1 ℂ * U (x - 1) x t + matB' 1 ℂ * U x (x + 1) t = U (x - 1) x t) := by
  rcases singleSpecies_reduction ℂ with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]; simp

end Papers.arxiv_2509_00830
