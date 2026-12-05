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
# Non-Integrable Reversed-Priority Alternative Model

This module formalizes the non-integrable reversed-priority model from Section 4
(`\eqref{4201000pm819}`) of Eunghyun Lee, *Multispecies totally asymmetric simple exclusion process
with long-range swap* (`arXiv:2509.00830v1`), including its $N^2 \times N^2$ interaction matrices,
hidden-state cycle for $(2, 1, 3)$, diagonal two-particle scattering matrix and general-$n$
Yang–Baxter equation, non-invertibility of the cluster denominator for $n \ge 3$, and failure of
three-particle reducibility, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.matBNonInt`, `Papers.arxiv_2509_00830.matB'NonInt`,
  `Papers.arxiv_2509_00830.nonInt_fin2_entries`: reversed-priority interaction matrices
  `\eqref{4201000pm819}`.
* `Papers.arxiv_2509_00830.nonIntHiddenStep`, `Papers.arxiv_2509_00830.nonIntInitHidden`,
  `Papers.arxiv_2509_00830.nonInt_hiddenStep_loop`: local update rule and non-settling 2-cycle
  for species `(2, 1, 3)` at `(x, x + 1, x + 2)`.
* `Papers.arxiv_2509_00830.scatterFactorNonInt`, `Papers.arxiv_2509_00830.matRNonInt`,
  `Papers.arxiv_2509_00830.scatteringDenomNonInt`,
  `Papers.arxiv_2509_00830.matRNonIntInv_eq_matRNonInt`,
  `Papers.arxiv_2509_00830.matTNonInt_ybe`, `Papers.arxiv_2509_00830.matRNonInt_ybe`:
  diagonal two-particle scattering matrix and Yang–Baxter equation.
* `Papers.arxiv_2509_00830.nonInt_not_isUnit_cluster_denom`,
  `Papers.arxiv_2509_00830.threeParticleBC₁NonInt`,
  `Papers.arxiv_2509_00830.threeParticleBC₂NonInt`,
  `Papers.arxiv_2509_00830.nonInt_reducibility_fails`: singular cluster denominator and
  explicit breakdown of three-particle two-particle reducibility.

## Source correspondence

* Section 4, non-integrable alternative (`\eqref{4201000pm819}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:2027-2057`):
  all declarations in this module.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Private diagonal two-site operator helpers -/

private theorem twoSiteOp_diag_mulVec_ket {n N : ℕ} {R : Type*} [Semiring R]
    (i : Fin (n - 1)) (d : Fin N × Fin N → R) (ν : Word n N) :
    twoSiteOp n i (Matrix.diagonal d) *ᵥ ket R ν =
      d (ν (strand i), ν (strandSucc i)) • ket R ν := by
  funext π; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ν]
  · simp only [twoSiteOp_apply, Matrix.diagonal_apply, ket_apply, Pi.smul_apply, smul_eq_mul,
      ↓reduceIte, mul_one]
    by_cases h : π = ν
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h, mul_zero]
      split_ifs with h1 h2
      · exfalso; apply h; funext k
        by_cases hk1 : k = strand i
        · subst hk1; exact (Prod.mk.inj h2).1
        · by_cases hk2 : k = strandSucc i
          · subst hk2; exact (Prod.mk.inj h2).2
          · exact h1 k hk1 hk2
      · rfl
      · rfl
  · intro μ _ hμ; simp [ket_apply, hμ]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem twoSiteOp_diag_mul {n N : ℕ} {R : Type*} [CommSemiring R] (i : Fin (n - 1))
    (d : Fin N × Fin N → R) (M : Matrix (Word n N) (Word n N) R) (π ν : Word n N) :
    (twoSiteOp n i (Matrix.diagonal d) * M) π ν =
      d (π (strand i), π (strandSucc i)) * M π ν := by
  rw [Matrix.mul_apply, Finset.sum_eq_single π]
  · simp [twoSiteOp_apply]
  · intro μ _ hμ
    simp only [twoSiteOp_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2
    · exfalso; apply hμ; funext k
      by_cases hk1 : k = strand i
      · subst hk1; exact (Prod.mk.inj h2).1.symm
      · by_cases hk2 : k = strandSucc i
        · subst hk2; exact (Prod.mk.inj h2).2.symm
        · exact (h1 k hk1 hk2).symm
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem strand_three_0 : strand (0 : Fin (3 - 1)) = (0 : Fin 3) := by
  ext; rw [val_strand]; rfl
private theorem strandSucc_three_0 : strandSucc (0 : Fin (3 - 1)) = (1 : Fin 3) := by
  ext; rw [val_strandSucc]; rfl
private theorem strand_three_1 : strand (1 : Fin (3 - 1)) = (1 : Fin 3) := by
  ext; rw [val_strand]; rfl
private theorem strandSucc_three_1 : strandSucc (1 : Fin (3 - 1)) = (2 : Fin 3) := by
  ext; rw [val_strandSucc]; rfl

private theorem shiftLeftAt_three_0' (X : PosVec 3) :
    shiftLeftAt X 0 = ![X 0 - 1, X 1, X 2] := by funext k; fin_cases k <;> simp
private theorem shiftLeftAt_three_1' (X : PosVec 3) :
    shiftLeftAt X 1 = ![X 0, X 1 - 1, X 2] := by funext k; fin_cases k <;> simp
private theorem shiftLeftAt_three_2' (X : PosVec 3) :
    shiftLeftAt X 2 = ![X 0, X 1, X 2 - 1] := by funext k; fin_cases k <;> simp

private theorem v3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private theorem v3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-! ### Non-integrable reversed-priority matrices and infinite cycle -/

/-- First $N^2 \times N^2$ interaction matrix of the non-integrable model `\eqref{4201000pm819}`:
diagonal with entry $1$ when $\nu_2 < \nu_1$ (stronger pushes weaker forward without swap). -/
def matBNonInt (N : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π = ν ∧ ν.2 < ν.1 then 1 else 0

/-- Second $N^2 \times N^2$ interaction matrix of the non-integrable model `\eqref{4201000pm819}`:
diagonal with entry $1$ when $\nu_1 \le \nu_2$ (weaker pushed backward without swap). -/
def matB'NonInt (N : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun π ν ↦ if π = ν ∧ ν.1 ≤ ν.2 then 1 else 0

theorem matBNonInt_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    matBNonInt N R = Matrix.of fun π ν ↦ if π = ν ∧ ν.2 < ν.1 then 1 else 0 := by rfl

theorem matB'NonInt_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    matB'NonInt N R = Matrix.of fun π ν ↦ if π = ν ∧ ν.1 ≤ ν.2 then 1 else 0 := by rfl

@[simp]
theorem matBNonInt_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    matBNonInt N R π ν = if π = ν ∧ ν.2 < ν.1 then 1 else 0 := by rfl

@[simp]
theorem matB'NonInt_apply {N : ℕ} {R : Type*} [Zero R] [One R] (π ν : Fin N × Fin N) :
    matB'NonInt N R π ν = if π = ν ∧ ν.1 ≤ ν.2 then 1 else 0 := by rfl

/-- Verification that for $N = 2$, `matBNonInt 2 R` and `matB'NonInt 2 R` match
$\mathrm{diag}(0, 0, 1, 0)$ and $\mathrm{diag}(1, 1, 0, 1)$ in `\eqref{4201000pm819}`. -/
theorem nonInt_fin2_entries {R : Type*} [Zero R] [One R] :
    matBNonInt 2 R (0, 0) (0, 0) = 0 ∧ matBNonInt 2 R (0, 1) (0, 1) = 0 ∧
      matBNonInt 2 R (1, 0) (1, 0) = 1 ∧ matBNonInt 2 R (1, 1) (1, 1) = 0 ∧
      matBNonInt 2 R (0, 1) (1, 0) = 0 ∧ matBNonInt 2 R (1, 0) (0, 1) = 0 ∧
      matB'NonInt 2 R (0, 0) (0, 0) = 1 ∧ matB'NonInt 2 R (0, 1) (0, 1) = 1 ∧
      matB'NonInt 2 R (1, 0) (1, 0) = 0 ∧ matB'NonInt 2 R (1, 1) (1, 1) = 1 ∧
      matB'NonInt 2 R (0, 1) (1, 0) = 0 ∧ matB'NonInt 2 R (1, 0) (0, 1) = 0 := by
  simp

/-- Reversed local hidden-state update rule (Section 4, line 2029): stronger active particle
pushes a weaker resident forward in the same direction, while a weaker active particle is pushed
backward by a stronger/equal resident and reverses direction. -/
def nonIntHiddenStep {N : ℕ} : HiddenState N → HiddenState N
  | .settled occ => .settled occ
  | .active occ s pos dir =>
    match occ pos with
    | ⊥ => .settled (Function.update occ pos ↑s)
    | (r : Fin N) =>
      if r < s then
        .active (Function.update occ pos ↑s) r
          (pos + match dir with | .right => 1 | .left => -1) dir
      else
        .active occ s
          (pos + match dir with | .right => -1 | .left => 1)
          (match dir with | .right => .left | .left => .right)

/-- Initial active hidden state created when particle `k` vacates `c.1.1 k` and hops to
`c.1.1 k + 1`. -/
noncomputable def nonIntInitHidden {n N : ℕ} (c : Config n N) (k : Fin n) : HiddenState N :=
  .active (Function.update (siteOccupancy c) (c.1.1 k) ⊥) (c.2 k) (c.1.1 k + 1) .right

theorem nonIntInitHidden_def {n N : ℕ} (c : Config n N) (k : Fin n) :
    nonIntInitHidden c k =
      .active (Function.update (siteOccupancy c) (c.1.1 k) ⊥) (c.2 k) (c.1.1 k + 1) .right := by
  rfl

/-- Infinite 2-cycle loop in `nonIntHiddenStep` (line 2031): for species `(2, 1, 3)` at sites
`(x, x + 1, x + 2)`, when species `2` jumps to `x + 1`, species `1` enters an endless 2-cycle
between `x + 2` (moving right) and `x + 1` (moving left) and never settles. -/
theorem nonInt_hiddenStep_loop {N : ℕ} (hN : 3 ≤ N) (x : ℤ) :
    let X : OrderedPos 3 :=
      ⟨![x, x + 1, x + 2], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let π : Word 3 N := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩]
    let s : HiddenState N := nonIntHiddenStep (nonIntInitHidden (X, π) ⟨0, by omega⟩)
    nonIntHiddenStep^[2] s = s ∧
      nonIntHiddenStep s ≠ s ∧
      (∀ m : ℕ, ∀ occ : ℤ → WithBot (Fin N),
        nonIntHiddenStep^[m] (nonIntInitHidden (X, π) ⟨0, by omega⟩) ≠ .settled occ) := by
  intro X π s
  let s₀ : Fin N := ⟨0, by omega⟩; let s₁ : Fin N := ⟨1, by omega⟩; let s₂ : Fin N := ⟨2, by omega⟩
  let occ₀ := Function.update (siteOccupancy (X, π)) x ⊥
  let occ₁ := Function.update occ₀ (x + 1) ↑s₁
  have hX1 : (X, π).1.1 ⟨1, by omega⟩ = x + 1 := rfl
  have hX2 : (X, π).1.1 ⟨2, by omega⟩ = x + 2 := rfl
  have hocc₀_1 : occ₀ (x + 1) = ↑s₀ := by
    dsimp [occ₀]; rw [Function.update_of_ne (by omega), ← hX1, siteOccupancy_pos]; rfl
  have hocc₁_1 : occ₁ (x + 1) = ↑s₁ := Function.update_self _ _ _
  have hocc₁_2 : occ₁ (x + 2) = ↑s₂ := by
    dsimp [occ₁, occ₀]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ← hX2,
      siteOccupancy_pos]; rfl
  have hs_eq : s = .active occ₁ s₀ (x + 2) .right := by
    change nonIntHiddenStep (.active occ₀ s₁ (x + 1) .right) = .active occ₁ s₀ (x + 2) .right
    simp only [nonIntHiddenStep, hocc₀_1, show s₀ < s₁ by simp [s₀, s₁], ↓reduceIte]
    congr 1; ring
  have hstep1 : nonIntHiddenStep s = .active occ₁ s₀ (x + 1) .left := by
    rw [hs_eq]
    simp only [nonIntHiddenStep, hocc₁_2, show ¬ s₂ < s₀ by simp [s₀, s₂], ↓reduceIte]
    congr 1; ring
  have hstep2 : nonIntHiddenStep (nonIntHiddenStep s) = s := by
    rw [hstep1]
    simp only [nonIntHiddenStep, hocc₁_1, show ¬ s₁ < s₀ by simp [s₀, s₁], ↓reduceIte, hs_eq]
    congr 1; ring
  have hmod : ∀ m : ℕ, nonIntHiddenStep^[m] s = if m % 2 = 0 then s else nonIntHiddenStep s := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hm : m % 2 = 0
      · simp [hm, show (m + 1) % 2 ≠ 0 by omega]
      · simp [hm, show (m + 1) % 2 = 0 by omega, hstep2]
  refine ⟨hstep2, ?_, ?_⟩
  · rw [hstep1, hs_eq]; intro h
    have hp := congrArg (fun st : HiddenState N ↦ match st with
      | .settled _ => (0 : ℤ) | .active _ _ p _ => p) h
    dsimp at hp; omega
  · intro m occ hset
    cases m with
    | zero => rw [Function.iterate_zero_apply, nonIntInitHidden_def] at hset; cases hset
    | succ m =>
      rw [Function.iterate_succ_apply] at hset
      change nonIntHiddenStep^[m] s = .settled occ at hset
      rw [hmod m] at hset
      split_ifs at hset
      · rw [hs_eq] at hset; cases hset
      · rw [hstep1] at hset; cases hset

/-! ### Diagonal scattering matrix and Yang–Baxter equation -/

/-- Diagonal scalar two-particle scattering amplitude derived from `\eqref{4201000pm819}`:
equals $-((1 - \xi_\alpha) \xi_\beta) / ((1 - \xi_\beta) \xi_\alpha)$ for `b < a` and
$-(1 - \xi_\beta) / (1 - \xi_\alpha)$ for `a ≤ b`. -/
noncomputable def scatterFactorNonInt (ξβ ξα : ℂ) {N : ℕ} (a b : Fin N) : ℂ :=
  if b < a then -((1 - ξα) * ξβ) / ((1 - ξβ) * ξα) else -(1 - ξβ) / (1 - ξα)

theorem scatterFactorNonInt_def (ξβ ξα : ℂ) {N : ℕ} (a b : Fin N) :
    scatterFactorNonInt ξβ ξα a b =
      if b < a then -((1 - ξα) * ξβ) / ((1 - ξβ) * ξα) else -(1 - ξβ) / (1 - ξα) := by rfl

theorem scatterFactorNonInt_of_gt (ξβ ξα : ℂ) {N : ℕ} {a b : Fin N} (h : b < a) :
    scatterFactorNonInt ξβ ξα a b = -((1 - ξα) * ξβ) / ((1 - ξβ) * ξα) := by
  simp [scatterFactorNonInt, h]

theorem scatterFactorNonInt_of_le (ξβ ξα : ℂ) {N : ℕ} {a b : Fin N} (h : a ≤ b) :
    scatterFactorNonInt ξβ ξα a b = -(1 - ξβ) / (1 - ξα) := by
  simp [scatterFactorNonInt, not_lt_of_ge h]

/-- Diagonal two-particle scattering matrix $\mathbf{R}^{\mathrm{nonInt}}_{\beta\alpha}$ derived
from `\eqref{4201000pm819}`. -/
noncomputable def matRNonInt (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun π ν ↦ if π = ν then scatterFactorNonInt ξβ ξα ν.1 ν.2 else 0

theorem matRNonInt_def (N : ℕ) (ξβ ξα : ℂ) :
    matRNonInt N ξβ ξα =
      Matrix.of fun π ν ↦ if π = ν then scatterFactorNonInt ξβ ξα ν.1 ν.2 else 0 := by rfl

@[simp]
theorem matRNonInt_apply {N : ℕ} (ξβ ξα : ℂ) (π ν : Fin N × Fin N) :
    matRNonInt N ξβ ξα π ν = if π = ν then scatterFactorNonInt ξβ ξα ν.1 ν.2 else 0 := by rfl

/-- Scattering denominator
$\mathbf{I} \otimes \mathbf{I} - \xi_\beta^{-1}\mathbf{B}^{\mathrm{nonInt}} - \xi_\alpha
\mathbf{B}'^{\mathrm{nonInt}}$ for `\eqref{4201000pm819}`. -/
noncomputable def scatteringDenomNonInt (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  1 - ξβ⁻¹ • matBNonInt N ℂ - ξα • matB'NonInt N ℂ

theorem scatteringDenomNonInt_def (N : ℕ) (ξβ ξα : ℂ) :
    scatteringDenomNonInt N ξβ ξα = 1 - ξβ⁻¹ • matBNonInt N ℂ - ξα • matB'NonInt N ℂ := by rfl

@[simp]
theorem scatteringDenomNonInt_apply {N : ℕ} (ξβ ξα : ℂ) (π ν : Fin N × Fin N) :
    scatteringDenomNonInt N ξβ ξα π ν =
      (if π = ν then (1 : ℂ) else 0) -
        ξβ⁻¹ * (if π = ν ∧ ν.2 < ν.1 then 1 else 0) -
        ξα * (if π = ν ∧ ν.1 ≤ ν.2 then 1 else 0) := by
  simp [scatteringDenomNonInt, Matrix.one_apply, matBNonInt_apply, matB'NonInt_apply]

/-- Literal matrix-inverse definition of the diagonal scattering matrix for
`\eqref{4201000pm819}`. -/
noncomputable def matRNonIntInv (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  -(scatteringDenomNonInt N ξβ ξα)⁻¹ * scatteringDenomNonInt N ξα ξβ

theorem matRNonIntInv_def (N : ℕ) (ξβ ξα : ℂ) :
    matRNonIntInv N ξβ ξα =
      -(scatteringDenomNonInt N ξβ ξα)⁻¹ * scatteringDenomNonInt N ξα ξβ := by rfl

private noncomputable def denomNonIntDiag (ξβ ξα : ℂ) {N : ℕ} (ν : Fin N × Fin N) : ℂ :=
  if ν.2 < ν.1 then 1 - ξβ⁻¹ else 1 - ξα

private theorem scatteringDenomNonInt_eq_diagonal (N : ℕ) (ξβ ξα : ℂ) :
    scatteringDenomNonInt N ξβ ξα = Matrix.diagonal (denomNonIntDiag ξβ ξα) := by
  ext π ν; rw [scatteringDenomNonInt_apply, Matrix.diagonal_apply]
  by_cases h : π = ν
  · subst h
    by_cases hlt : π.2 < π.1
    · simp [denomNonIntDiag, hlt, not_le_of_gt hlt]
    · simp [denomNonIntDiag, hlt, not_lt.mp hlt]
  · simp [h]

private theorem matRNonInt_eq_diagonal (N : ℕ) (ξβ ξα : ℂ) :
    matRNonInt N ξβ ξα = Matrix.diagonal (fun ν ↦ scatterFactorNonInt ξβ ξα ν.1 ν.2) := by
  ext π ν; rw [matRNonInt_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- Equivalence of the inverse-based and closed-form diagonal scattering matrices for
`\eqref{4201000pm819}`. -/
theorem matRNonIntInv_eq_matRNonInt (N : ℕ) {ξβ ξα : ℂ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0)
    (hα1 : ξα ≠ 1) (hβ1 : ξβ ≠ 1) :
    matRNonIntInv N ξβ ξα = matRNonInt N ξβ ξα := by
  have h1α : 1 - ξα ≠ 0 := sub_ne_zero.mpr hα1.symm
  have h1β : 1 - ξβ ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have h1β' : 1 - ξβ⁻¹ ≠ 0 := fun h ↦
    hβ1 (by simpa using congrArg Inv.inv (sub_eq_zero.mp h).symm)
  have hdet : IsUnit (scatteringDenomNonInt N ξβ ξα).det := by
    apply Matrix.isUnit_det_of_right_inverse
      (B := Matrix.diagonal fun ν ↦ (denomNonIntDiag ξβ ξα ν)⁻¹)
    rw [scatteringDenomNonInt_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext π ν; rw [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : π = ν
    · subst h; simp only [↓reduceIte, denomNonIntDiag]
      split_ifs <;> exact mul_inv_cancel₀ (by assumption)
    · simp [h]
  have hlin : scatteringDenomNonInt N ξβ ξα * matRNonInt N ξβ ξα =
      -scatteringDenomNonInt N ξα ξβ := by
    rw [scatteringDenomNonInt_eq_diagonal, matRNonInt_eq_diagonal,
      scatteringDenomNonInt_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext π ν; rw [Matrix.neg_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : π = ν
    · subst h; simp only [↓reduceIte, denomNonIntDiag]
      by_cases hlt : π.2 < π.1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn), scatterFactorNonInt_of_gt ξβ ξα hlt]
        field_simp; ring
      · have hle : π.1 ≤ π.2 := not_lt.mp hlt
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hlt),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hlt), scatterFactorNonInt_of_le ξβ ξα hle]
        field_simp
    · simp [h]
  calc matRNonIntInv N ξβ ξα
      = (scatteringDenomNonInt N ξβ ξα)⁻¹ * (-scatteringDenomNonInt N ξα ξβ) := by
          rw [matRNonIntInv_def, neg_mul, mul_neg]
    _ = (scatteringDenomNonInt N ξβ ξα)⁻¹ *
          (scatteringDenomNonInt N ξβ ξα * matRNonInt N ξβ ξα) := by rw [hlin]
    _ = ((scatteringDenomNonInt N ξβ ξα)⁻¹ * scatteringDenomNonInt N ξβ ξα) *
          matRNonInt N ξβ ξα := by rw [Matrix.mul_assoc]
    _ = matRNonInt N ξβ ξα := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- $n$-particle two-site scattering operator $\mathbf{T}^{\mathrm{nonInt}}_{i,\beta\alpha}$
for `\eqref{4201000pm819}`. -/
noncomputable def matTNonInt (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    Matrix (Word n N) (Word n N) ℂ :=
  twoSiteOp n i (matRNonInt N ξβ ξα)

theorem matTNonInt_def (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    matTNonInt n N i ξβ ξα = twoSiteOp n i (matRNonInt N ξβ ξα) := by rfl

@[simp]
theorem matTNonInt_mulVec_ket {n N : ℕ} (i : Fin (n - 1)) (ξβ ξα : ℂ) (ν : Word n N) :
    matTNonInt n N i ξβ ξα *ᵥ ket ℂ ν =
      scatterFactorNonInt ξβ ξα (ν (strand i)) (ν (strandSucc i)) • ket ℂ ν := by
  rw [matTNonInt_def, matRNonInt_eq_diagonal, twoSiteOp_diag_mulVec_ket]

/-- General-$n$ Yang–Baxter equation for `matTNonInt` on adjacent indices `i + 1 = j`. -/
theorem matTNonInt_ybe {n N : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    {ξγ ξβ ξα : ℂ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0)
    (hα1 : ξα ≠ 1) (hβ1 : ξβ ≠ 1) (hγ1 : ξγ ≠ 1) :
    matTNonInt n N i ξγ ξβ * matTNonInt n N j ξγ ξα * matTNonInt n N i ξβ ξα =
      matTNonInt n N j ξβ ξα * matTNonInt n N i ξγ ξα * matTNonInt n N j ξγ ξβ := by
  have h1α : 1 - ξα ≠ 0 := sub_ne_zero.mpr hα1.symm
  have h1β : 1 - ξβ ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have h1γ : 1 - ξγ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  have hst : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  apply matrix_ext_ket; intro ν
  simp only [← Matrix.mulVec_mulVec, matTNonInt_mulVec_ket, Matrix.mulVec_smul, smul_smul, hst]
  congr 1
  rcases lt_or_ge (ν (strandSucc i)) (ν (strand i)) with h01 | h01 <;>
    rcases lt_or_ge (ν (strandSucc j)) (ν (strandSucc i)) with h12 | h12
  · rw [scatterFactorNonInt_of_gt _ _ h01, scatterFactorNonInt_of_gt _ _ h12,
      scatterFactorNonInt_of_gt _ _ h01, scatterFactorNonInt_of_gt _ _ h12,
      scatterFactorNonInt_of_gt _ _ h01, scatterFactorNonInt_of_gt _ _ h12]; ring
  · rw [scatterFactorNonInt_of_gt _ _ h01, scatterFactorNonInt_of_le _ _ h12,
      scatterFactorNonInt_of_gt _ _ h01, scatterFactorNonInt_of_le _ _ h12,
      scatterFactorNonInt_of_gt _ _ h01, scatterFactorNonInt_of_le _ _ h12]
    field_simp
  · rw [scatterFactorNonInt_of_le _ _ h01, scatterFactorNonInt_of_gt _ _ h12,
      scatterFactorNonInt_of_le _ _ h01, scatterFactorNonInt_of_gt _ _ h12,
      scatterFactorNonInt_of_le _ _ h01, scatterFactorNonInt_of_gt _ _ h12]
    field_simp
  · rw [scatterFactorNonInt_of_le _ _ h01, scatterFactorNonInt_of_le _ _ h12,
      scatterFactorNonInt_of_le _ _ h01, scatterFactorNonInt_of_le _ _ h12,
      scatterFactorNonInt_of_le _ _ h01, scatterFactorNonInt_of_le _ _ h12]; ring

/-- Yang–Baxter equation for the diagonal two-particle scattering matrix `matRNonInt` derived
from `\eqref{4201000pm819}` (line 2056). -/
theorem matRNonInt_ybe (N : ℕ) {ξγ ξβ ξα : ℂ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0)
    (hα1 : ξα ≠ 1) (hβ1 : ξβ ≠ 1) (hγ1 : ξγ ≠ 1) :
    matTNonInt 3 N ⟨0, by omega⟩ ξγ ξβ * matTNonInt 3 N ⟨1, by omega⟩ ξγ ξα *
        matTNonInt 3 N ⟨0, by omega⟩ ξβ ξα =
      matTNonInt 3 N ⟨1, by omega⟩ ξβ ξα * matTNonInt 3 N ⟨0, by omega⟩ ξγ ξα *
        matTNonInt 3 N ⟨1, by omega⟩ ξγ ξβ :=
  matTNonInt_ybe (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl hα0 hβ0 hα1 hβ1 hγ1

/-! ### Singular cluster denominator and failure of three-particle reducibility -/

/-- Two-site operator $\mathbf{B}^{\mathrm{nonInt}}_i$ on `Word n N`. -/
def matBNonIntOp (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    Matrix (Word n N) (Word n N) R :=
  twoSiteOp n i (matBNonInt N R)

/-- Two-site operator $\mathbf{B}'^{\mathrm{nonInt}}_i$ on `Word n N`. -/
def matB'NonIntOp (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    Matrix (Word n N) (Word n N) R :=
  twoSiteOp n i (matB'NonInt N R)

theorem matBNonIntOp_def (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    matBNonIntOp n N R i = twoSiteOp n i (matBNonInt N R) := by rfl

theorem matB'NonIntOp_def (n N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] (i : Fin (n - 1)) :
    matB'NonIntOp n N R i = twoSiteOp n i (matB'NonInt N R) := by rfl

private theorem matBNonInt_eq_diagonal (N : ℕ) (R : Type*) [Zero R] [One R] :
    matBNonInt N R =
      Matrix.diagonal (fun p : Fin N × Fin N ↦ if p.2 < p.1 then (1 : R) else 0) := by
  ext π ν; rw [matBNonInt_apply, Matrix.diagonal_apply]
  by_cases h : π = ν
  · subst h; simp
  · simp [h]

private theorem matB'NonInt_eq_diagonal (N : ℕ) (R : Type*) [Zero R] [One R] :
    matB'NonInt N R =
      Matrix.diagonal (fun p : Fin N × Fin N ↦ if p.1 ≤ p.2 then (1 : R) else 0) := by
  ext π ν; rw [matB'NonInt_apply, Matrix.diagonal_apply]
  by_cases h : π = ν
  · subst h; simp
  · simp [h]

@[simp]
theorem matBNonIntOp_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] (i : Fin (n - 1))
    (ν : Word n N) :
    matBNonIntOp n N R i *ᵥ ket R ν =
      if ν (strandSucc i) < ν (strand i) then ket R ν else 0 := by
  rw [matBNonIntOp_def, matBNonInt_eq_diagonal, twoSiteOp_diag_mulVec_ket]
  by_cases h : ν (strandSucc i) < ν (strand i) <;> simp [h]

@[simp]
theorem matB'NonIntOp_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] (i : Fin (n - 1))
    (ν : Word n N) :
    matB'NonIntOp n N R i *ᵥ ket R ν =
      if ν (strand i) ≤ ν (strandSucc i) then ket R ν else 0 := by
  rw [matB'NonIntOp_def, matB'NonInt_eq_diagonal, twoSiteOp_diag_mulVec_ket]
  by_cases h : ν (strand i) ≤ ν (strandSucc i) <;> simp [h]

/-- Non-invertibility of
$\mathbb{I} - \mathbf{B}^{\mathrm{nonInt}}_2 \mathbf{B}'^{\mathrm{nonInt}}_1$
for $n \ge 3$ and $N \ge 2$: $\ket{0, 1, 0, \dots, 0}$ is a $1$-eigenvector of
$\mathbf{B}^{\mathrm{nonInt}}_2 \mathbf{B}'^{\mathrm{nonInt}}_1$. -/
theorem nonInt_not_isUnit_cluster_denom {n N : ℕ} (hn : 3 ≤ n) (hN : 2 ≤ N)
    (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsUnit (1 - matBNonIntOp n N R ⟨1, by omega⟩ * matB'NonIntOp n N R ⟨0, by omega⟩) := by
  intro hu
  let ν₀ : Word n N := fun k ↦ if k.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hs0 : strand (⟨0, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := by
    ext; rw [val_strand]
  have hss0 : strandSucc (⟨0, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := by
    ext; rw [val_strandSucc]
  have hs1 : strand (⟨1, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := by
    ext; rw [val_strand]
  have hss1 : strandSucc (⟨1, by omega⟩ : Fin (n - 1)) = ⟨2, by omega⟩ := by
    ext; rw [val_strandSucc]
  have h0 : ν₀ (strand ⟨0, by omega⟩) ≤ ν₀ (strandSucc ⟨0, by omega⟩) := by
    rw [hs0, hss0]; simp [ν₀]
  have h1 : ν₀ (strandSucc ⟨1, by omega⟩) < ν₀ (strand ⟨1, by omega⟩) := by
    rw [hs1, hss1]; simp [ν₀]
  have heig : (1 - matBNonIntOp n N R ⟨1, by omega⟩ * matB'NonIntOp n N R ⟨0, by omega⟩) *ᵥ
      ket R ν₀ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, matB'NonIntOp_mulVec_ket,
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h0 hn'), matBNonIntOp_mulVec_ket,
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h1 hn'), sub_self]
  rcases hu with ⟨u, hu⟩
  have hk0 : ket R ν₀ = 0 := by
    calc ket R ν₀ = (u⁻¹.1 * u.1) *ᵥ ket R ν₀ := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      _ = u⁻¹.1 *ᵥ ((1 - matBNonIntOp n N R ⟨1, by omega⟩ *
            matB'NonIntOp n N R ⟨0, by omega⟩) *ᵥ ket R ν₀) := by rw [hu, Matrix.mulVec_mulVec]
      _ = 0 := by rw [heig, Matrix.mulVec_zero]
  exact one_ne_zero ((by simp [ket_apply] : ket R ν₀ ν₀ = 1).symm.trans (congrFun hk0 ν₀))

/-- First three-particle pairwise boundary condition for `\eqref{4201000pm819}` (`x₁ = x₂`). -/
def threeParticleBC₁NonInt {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (x x' : ℤ) (t : ℝ),
    U ![x, x, x'] t =
      matBNonIntOp 3 N ℂ 0 * U ![x - 1, x, x'] t + matB'NonIntOp 3 N ℂ 0 * U ![x, x + 1, x'] t

/-- Second three-particle pairwise boundary condition for `\eqref{4201000pm819}` (`x₂ = x₃`). -/
def threeParticleBC₂NonInt {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (x' x : ℤ) (t : ℝ),
    U ![x', x, x] t =
      matBNonIntOp 3 N ℂ 1 * U ![x', x - 1, x] t + matB'NonIntOp 3 N ℂ 1 * U ![x', x, x + 1] t

@[simp] theorem threeParticleBC₁NonInt_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleBC₁NonInt U ↔ ∀ (x x' : ℤ) (t : ℝ), U ![x, x, x'] t =
      matBNonIntOp 3 N ℂ 0 * U ![x - 1, x, x'] t + matB'NonIntOp 3 N ℂ 0 * U ![x, x + 1, x'] t :=
  Iff.rfl

@[simp] theorem threeParticleBC₂NonInt_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleBC₂NonInt U ↔ ∀ (x' x : ℤ) (t : ℝ), U ![x', x, x] t =
      matBNonIntOp 3 N ℂ 1 * U ![x', x - 1, x] t + matB'NonIntOp 3 N ℂ 1 * U ![x', x, x + 1] t :=
  Iff.rfl

/-- Breakdown of two-particle reducibility for `\eqref{4201000pm819}` (line 2057): for every
$N \ge 2$, the explicit harmonic function $u(X) = X_2 - X_0 - 2$ supported on $\ket{0, 1, 0}$
solves the three-particle free evolution ODE and both pairwise boundary conditions, yet
$\mathbf{U}(x, x + 1, x + 1; t) \neq 0$ while $\mathbf{U}(x - 1, x, x + 1; t) = 0$ and
$\mathbf{U}(x, x + 1, x + 2; t) = 0$. -/
theorem nonInt_reducibility_fails {N : ℕ} (hN : 2 ≤ N) :
    ∃ U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ,
      threeParticleFreeODE U ∧
        threeParticleBC₁NonInt U ∧
        threeParticleBC₂NonInt U ∧
        ∀ (x : ℤ) (t : ℝ),
          U ![x, x + 1, x + 1] t ≠ 0 ∧
            U ![x - 1, x, x + 1] t = 0 ∧
            U ![x, x + 1, x + 2] t = 0 ∧
            ∀ M₁ M₂ : Matrix (Word 3 N) (Word 3 N) ℂ,
              U ![x, x + 1, x + 1] t ≠
                M₁ * U ![x - 1, x, x + 1] t + M₂ * U ![x, x + 1, x + 2] t := by
  let w₀ : Word 3 N := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
  let u : PosVec 3 → ℂ := fun X ↦ ((X 2 - X 0 - 2 : ℤ) : ℂ)
  let U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ :=
    fun X _ ↦ Matrix.of fun π ν ↦ if π = w₀ ∧ ν = w₀ then u X else 0
  have hdiag0 : ∀ {i : Fin (3 - 1)} {d : Fin N × Fin N → ℂ} {M : Matrix (Word 3 N) (Word 3 N) ℂ},
      d (w₀ (strand i), w₀ (strandSucc i)) = 0 → (∀ π ν, π ≠ w₀ → M π ν = 0) →
      twoSiteOp 3 i (Matrix.diagonal d) * M = 0 := by
    intro i d M hd0 hM; ext π ν; rw [twoSiteOp_diag_mul]
    by_cases hπ : π = w₀
    · subst hπ; simp [hd0]
    · simp [hM π ν hπ]
  have hdiag1 : ∀ {i : Fin (3 - 1)} {d : Fin N × Fin N → ℂ} {M : Matrix (Word 3 N) (Word 3 N) ℂ},
      d (w₀ (strand i), w₀ (strandSucc i)) = 1 → (∀ π ν, π ≠ w₀ → M π ν = 0) →
      twoSiteOp 3 i (Matrix.diagonal d) * M = M := by
    intro i d M hd1 hM; ext π ν; rw [twoSiteOp_diag_mul]
    by_cases hπ : π = w₀
    · subst hπ; simp [hd1]
    · simp [hM π ν hπ]
  have hsupp : ∀ X t π ν, π ≠ w₀ → U X t π ν = 0 := fun X t π ν hπ ↦ by simp [U, hπ]
  have hB0 : ∀ X t, matBNonIntOp 3 N ℂ 0 * U X t = 0 := fun X t ↦ by
    rw [matBNonIntOp_def, matBNonInt_eq_diagonal]
    exact hdiag0 (by rw [strand_three_0, strandSucc_three_0]; simp [w₀]) (hsupp X t)
  have hB'0 : ∀ X t, matB'NonIntOp 3 N ℂ 0 * U X t = U X t := fun X t ↦ by
    rw [matB'NonIntOp_def, matB'NonInt_eq_diagonal]
    exact hdiag1 (by rw [strand_three_0, strandSucc_three_0]; simp [w₀]) (hsupp X t)
  have hB1 : ∀ X t, matBNonIntOp 3 N ℂ 1 * U X t = U X t := fun X t ↦ by
    rw [matBNonIntOp_def, matBNonInt_eq_diagonal]
    exact hdiag1 (by rw [strand_three_1, strandSucc_three_1]; simp [w₀]) (hsupp X t)
  have hB'1 : ∀ X t, matB'NonIntOp 3 N ℂ 1 * U X t = 0 := fun X t ↦ by
    rw [matB'NonIntOp_def, matB'NonInt_eq_diagonal]
    exact hdiag0 (by rw [strand_three_1, strandSucc_three_1]; simp [w₀]) (hsupp X t)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · rw [threeParticleFreeODE_iff]; intro X t
    have hzero : U (shiftLeftAt X 0) t + U (shiftLeftAt X 1) t + U (shiftLeftAt X 2) t -
        (3 : ℂ) • U X t = 0 := by
      ext π ν
      simp only [U, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.zero_apply, smul_eq_mul]
      by_cases h : π = w₀ ∧ ν = w₀
      · simp only [h, and_self, ↓reduceIte, u, shiftLeftAt_three_0', shiftLeftAt_three_1',
          shiftLeftAt_three_2', v3_zero, v3_two]
        push_cast; ring
      · simp [h]
    rw [hzero, hasMatrixDerivAt_iff]; intro π ν
    simp only [Matrix.zero_apply]; exact hasDerivAt_const t _
  · rw [threeParticleBC₁NonInt_iff]; intro x x' t
    rw [hB0 ![x - 1, x, x'] t, hB'0 ![x, x + 1, x'] t, zero_add]
    have hu : u ![x, x, x'] = u ![x, x + 1, x'] := by simp [u]
    dsimp only [U]; rw [hu]
  · rw [threeParticleBC₂NonInt_iff]; intro x' x t
    rw [hB1 ![x', x - 1, x] t, hB'1 ![x', x, x + 1] t, add_zero]
    have hu : u ![x', x, x] = u ![x', x - 1, x] := by simp [u]
    dsimp only [U]; rw [hu]
  · intro x t
    have hne : U ![x, x + 1, x + 1] t ≠ 0 := by
      intro h0
      have hv := congrFun (congrFun h0 w₀) w₀
      simp only [U, Matrix.of_apply, and_self, ↓reduceIte, u, v3_zero, v3_two,
        Matrix.zero_apply] at hv
      have hint : x + 1 - x - 2 = 0 := Int.cast_eq_zero.mp hv
      omega
    have hz1 : U ![x - 1, x, x + 1] t = 0 := by
      ext π ν; simp only [U, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff, and_imp]
      rintro rfl rfl
      have h0 : x + 1 - (x - 1) - 2 = 0 := by omega
      simp only [u, v3_zero, v3_two, h0, Int.cast_zero]
    have hz2 : U ![x, x + 1, x + 2] t = 0 := by
      ext π ν; simp only [U, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff, and_imp]
      rintro rfl rfl
      have h0 : x + 2 - x - 2 = 0 := by omega
      simp only [u, v3_zero, v3_two, h0, Int.cast_zero]
    refine ⟨hne, hz1, hz2, fun M₁ M₂ heq ↦ ?_⟩
    rw [hz1, hz2, Matrix.mul_zero, Matrix.mul_zero, add_zero] at heq
    exact hne heq

end Papers.arxiv_2509_00830
