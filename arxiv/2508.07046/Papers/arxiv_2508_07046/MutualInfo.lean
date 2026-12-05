module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07046.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Mutual Information for the Single-Excitation Two-Qubit State (`arXiv:2508.07046v2`)

Formalization of Appendix B of Mohamed Hatifi, *Geometry-Controlled Freezing and Revival of
Bell Nonlocality through Environmental Memory* (`Manuscript.tex`, lines 457–551):

- General bipartite quantum mutual information `I₂(A : B) = S₂(ρ_A) + S₂(ρ_B) - S₂(ρ_{AB})`
  in bits (`log₂`): nonnegativity `0 ≤ I₂(A : B)`, identification with quantum relative entropy
  `D(ρ_{AB} ‖ ρ_A ⊗ ρ_B) = I(A : B)`, and the vanishing characterization
  `I₂(A : B) = 0 ↔ ρ_{AB} = ρ_A ⊗ ρ_B`.
- Reduced density matrices `ρ_A = Tr_B ρ_{AB} = diag(1 - P₁, P₁)` and
  `ρ_B = Tr_A ρ_{AB} = diag(1 - P₂, P₂)` of the single-excitation state and their von Neumann
  entropies `S₂(ρ_A) = h(P₁)`, `S₂(ρ_B) = h(P₂)` in bits.
- Full two-qubit spectrum `{P₁ + P₂, 1 - P₁ - P₂, 0, 0}` and von Neumann entropy
  `S₂(ρ_{AB}) = h(P₁ + P₂)` via unitary transformation to the bright/dark basis.
- Closed-form quantum mutual information `I₂(A : B) = h(P₁) + h(P₂) - h(P₁ + P₂)`, explicit
  logarithmic expansion (Eq. `eq:QMIexplicit`), range `0 ≤ I₂(A : B) ≤ 2`, maximal value `2`
  iff `P₁ = P₂ = 1/2`, and vanishing iff `P₁ P₂ = 0`.
-/

namespace Papers.arxiv_2508_07046

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder

public section

/-! ### B.1 General Bipartite Quantum Mutual Information and Product-State Characterization -/

private theorem cfc_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ ((d i : ℝ) : ℂ)) =
      Matrix.diagonal fun i ↦ ((f (d i) : ℝ) : ℂ) := by
  let A : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((d i : ℝ) : ℂ)
  have hA : A.IsHermitian := by
    ext a b
    by_cases h : a = b
    · subst h; simp [A, Matrix.conjTranspose_apply]
    · simp [A, Matrix.conjTranspose_apply, h, Ne.symm h]
  ext i j
  let B : Matrix (Fin 1) (Fin 1) ℂ := algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (d j)
  have hB : B.IsHermitian := by
    ext a b
    fin_cases a
    fin_cases b
    simp [B, Matrix.conjTranspose_apply, Matrix.algebraMap_eq_diagonal]
  let V : Matrix ι (Fin 1) ℂ := Matrix.single j 0 1
  have hAV : A * V = V * B := by
    ext a b
    fin_cases b
    by_cases ha : a = j
    · subst ha
      simp [A, B, V, Matrix.mul_apply, Matrix.single, Matrix.diagonal_apply,
        Matrix.algebraMap_eq_diagonal]
    · simp [A, B, V, Matrix.mul_apply, Matrix.single, Matrix.diagonal_apply,
        Matrix.algebraMap_eq_diagonal, ha, Ne.symm ha]
  have hcfc := hA.cfc_mul_eq_mul_cfc hB hAV f
  have hcfcB : cfc f B = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (f (d j)) :=
    cfc_algebraMap (R := ℝ) (d j) f
  rw [hcfcB] at hcfc
  have hij := congr_fun (congr_fun hcfc i) 0
  by_cases hij_eq : i = j
  · subst hij_eq
    simpa [V, Matrix.mul_apply, Matrix.single, Matrix.diagonal_apply,
      Matrix.algebraMap_eq_diagonal] using hij
  · simpa [V, Matrix.mul_apply, Matrix.single, Matrix.diagonal_apply,
      Matrix.algebraMap_eq_diagonal, hij_eq, Ne.symm hij_eq] using hij

private theorem PosSemidef.diag_re_nonneg {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (p : ι) :
    0 ≤ (M p p).re := by
  classical
  have := Fintype.ofFinite ι
  have h := hM.dotProduct_mulVec_nonneg (Pi.single p 1)
  rw [Complex.nonneg_iff] at h
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1

private theorem PosSemidef.entry_eq_zero_of_diag_re_eq_zero {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {p : ι} (hp : (M p p).re = 0) (q : ι) :
    M p q = 0 ∧ M q p = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hpp_im : (M p p).im = 0 := by
    have hh : star (M p p) = M p p := congr_fun (congr_fun hM.1 p) p
    have him := congr_arg Complex.im hh
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hpp0 : M p p = 0 := Complex.ext hp hpp_im
  by_cases hpq : q = p
  · subst hpq; exact ⟨hpp0, hpp0⟩
  · have hquad (c : ℂ) :
        0 ≤ 2 * (c * M p q).re + Complex.normSq c * (M q q).re := by
      have h := hM.dotProduct_mulVec_nonneg (Pi.single p 1 + Pi.single q c)
      rw [Complex.nonneg_iff] at h
      have hqp : M q p = star (M p q) := (congr_fun (congr_fun hM.1 q) p).symm
      have hsum :
          (star (Pi.single p 1 + Pi.single q c) ⬝ᵥ
            M.mulVec (Pi.single p 1 + Pi.single q c)).re =
          2 * (c * M p q).re + Complex.normSq c * (M q q).re := by
        have hcalc :
            star (Pi.single p 1 + Pi.single q c) ⬝ᵥ
              M.mulVec (Pi.single p 1 + Pi.single q c) =
            M p p + (c * M p q + star (c * M p q)) +
              ((Complex.normSq c : ℝ) : ℂ) * M q q := by
          have h1 : M.mulVec (Pi.single p (1 : ℂ) + Pi.single q c) =
              fun x ↦ M x p + M x q * c := by
            ext x
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib]
          have h2 : star (Pi.single p (1 : ℂ) + Pi.single q c) =
              fun x ↦ (if x = p then (1 : ℂ) else 0) + (if x = q then star c else 0) := by
            ext x
            simp [Pi.single_apply, apply_ite star]
          rw [h1, h2]
          simp only [dotProduct, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hqp, star_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
          ring
        rw [hcalc, hpp0, Complex.add_re, zero_add, Complex.add_re,
          Complex.star_def, Complex.conj_re, Complex.re_ofReal_mul]
        ring
      linarith [h.1]
    have hre0 : (M p q).re = 0 := by
      have hqq_nn : 0 ≤ (M q q).re := PosSemidef.diag_re_nonneg hM q
      set den := (M q q).re + 1
      have hden_pos : 0 < den := by linarith
      set t := (M p q).re / den
      have h1 := hquad ((-t : ℝ) : ℂ)
      have hc1 : (((-t : ℝ) : ℂ) * M p q).re = -t * (M p q).re := by
        rw [Complex.re_ofReal_mul]
      have hc2 : Complex.normSq (((-t : ℝ) : ℂ)) = t ^ 2 := by
        rw [Complex.normSq_ofReal]; ring
      rw [hc1, hc2] at h1
      have h2 : 0 ≤ -2 * t * (M p q).re + t ^ 2 * den := by
        nlinarith [sq_nonneg t]
      have h3 : -2 * t * (M p q).re + t ^ 2 * den = -((M p q).re ^ 2 / den) := by
        simp only [t]
        field_simp [hden_pos.ne']
        ring
      rw [h3] at h2
      have hsq_nonpos : (M p q).re ^ 2 ≤ 0 := by
        have hmul : 0 ≤ -((M p q).re ^ 2) := by
          have : 0 ≤ -((M p q).re ^ 2 / den) * den := mul_nonneg h2 hden_pos.le
          have hcancel : -((M p q).re ^ 2 / den) * den = -((M p q).re ^ 2) := by
            field_simp [hden_pos.ne']
          linarith
        linarith
      have hsq0 : (M p q).re ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have him0 : (M p q).im = 0 := by
      have hqq_nn : 0 ≤ (M q q).re := PosSemidef.diag_re_nonneg hM q
      set den := (M q q).re + 1
      have hden_pos : 0 < den := by linarith
      set t := (M p q).im / den
      have h1 := hquad (((t : ℝ) : ℂ) * I)
      have hc1 : ((((t : ℝ) : ℂ) * I) * M p q).re = -t * (M p q).im := by
        rw [mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
      have hc2 : Complex.normSq (((t : ℝ) : ℂ) * I) = t ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]
        ring
      rw [hc1, hc2] at h1
      have h2 : 0 ≤ -2 * t * (M p q).im + t ^ 2 * den := by
        nlinarith [sq_nonneg t]
      have h3 : -2 * t * (M p q).im + t ^ 2 * den = -((M p q).im ^ 2 / den) := by
        simp only [t]
        field_simp [hden_pos.ne']
        ring
      rw [h3] at h2
      have hsq_nonpos : (M p q).im ^ 2 ≤ 0 := by
        have hmul : 0 ≤ -((M p q).im ^ 2) := by
          have : 0 ≤ -((M p q).im ^ 2 / den) * den := mul_nonneg h2 hden_pos.le
          have hcancel : -((M p q).im ^ 2 / den) * den = -((M p q).im ^ 2) := by
            field_simp [hden_pos.ne']
          linarith
        linarith
      have hsq0 : (M p q).im ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hpq0 : M p q = 0 := Complex.ext hre0 him0
    have hqp : M q p = star (M p q) := (congr_fun (congr_fun hM.1 q) p).symm
    exact ⟨hpq0, by rw [hqp, hpq0, star_zero]⟩

private theorem vonNeumannEntropy_eq_neg_sum_eigenvalues_mul_log
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.vonNeumannEntropy = -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
  rw [hA.vonNeumannEntropy_eq_sum_negMulLog]
  simp [Real.negMulLog, Finset.sum_neg_distrib]

private lemma conjTranspose_kronecker {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul, mul_comm]

private lemma partialTraceRight_kronecker_conj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (UA : Matrix m m ℂ) {UB : Matrix n n ℂ} (hUB : UB * UBᴴ = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)).partialTraceRight = UAᴴ * ρ.partialTraceRight * UA := by
  have hUB_orth (a₂ b₂ : n) : ∑ k : n, UBᴴ k b₂ * UB a₂ k = if a₂ = b₂ then 1 else 0 := by
    have h := congr_fun (congr_fun hUB a₂) b₂
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  ext i₁ i₂
  simp only [Matrix.partialTraceRight_apply, conjTranspose_kronecker, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep1 :
      ∑ a₁ : m, ∑ k : n, ∑ a₂ : n, ∑ b₁ : m, ∑ b₂ : n,
        (UAᴴ i₁ b₁ * UBᴴ k b₂ * ρ (b₁, b₂) (a₁, a₂)) * (UA a₁ i₂ * UB a₂ k) =
      ∑ a₁ : m, ∑ a₂ : n, ∑ b₁ : m, ∑ b₂ : n,
        (UAᴴ i₁ b₁ * ρ (b₁, b₂) (a₁, a₂) * UA a₁ i₂) * (∑ k : n, UBᴴ k b₂ * UB a₂ k) := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hstep1]
  simp only [hUB_orth, mul_ite, mul_one, mul_zero]
  have hsum_a2 (a₁ : m) (b₁ : m) (b₂ : n) :
      ∑ a₂ : n, (if a₂ = b₂ then UAᴴ i₁ b₁ * ρ (b₁, b₂) (a₁, a₂) * UA a₁ i₂ else 0) =
        UAᴴ i₁ b₁ * ρ (b₁, b₂) (a₁, b₂) * UA a₁ i₂ := by
    rw [Finset.sum_ite_eq']
    simp
  have hstep2 (a₁ : m) :
      ∑ a₂ : n, ∑ b₁ : m, ∑ b₂ : n,
        (if a₂ = b₂ then UAᴴ i₁ b₁ * ρ (b₁, b₂) (a₁, a₂) * UA a₁ i₂ else 0) =
      ∑ b₁ : m, ∑ b₂ : n, UAᴴ i₁ b₁ * ρ (b₁, b₂) (a₁, b₂) * UA a₁ i₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ hsum_a2 a₁ b₁ b₂
  simp_rw [hstep2]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  simp only [Finset.sum_mul]

private lemma partialTraceLeft_kronecker_conj
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {UA : Matrix m m ℂ} (hUA : UA * UAᴴ = 1) (UB : Matrix n n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)).partialTraceLeft = UBᴴ * ρ.partialTraceLeft * UB := by
  have hUA_orth (a₁ b₁ : m) : ∑ k : m, UAᴴ k b₁ * UA a₁ k = if a₁ = b₁ then 1 else 0 := by
    have h := congr_fun (congr_fun hUA a₁) b₁
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  ext j₁ j₂
  simp only [Matrix.partialTraceLeft_apply, conjTranspose_kronecker, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep1 :
      ∑ a₁ : m, ∑ k : m, ∑ a₂ : n, ∑ b₁ : m, ∑ b₂ : n,
        (UAᴴ k b₁ * UBᴴ j₁ b₂ * ρ (b₁, b₂) (a₁, a₂)) * (UA a₁ k * UB a₂ j₂) =
      ∑ a₁ : m, ∑ a₂ : n, ∑ b₁ : m, ∑ b₂ : n,
        (UBᴴ j₁ b₂ * ρ (b₁, b₂) (a₁, a₂) * UB a₂ j₂) * (∑ k : m, UAᴴ k b₁ * UA a₁ k) := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hstep1]
  simp only [hUA_orth, mul_ite, mul_one, mul_zero]
  have hstep2 (a₁ : m) (a₂ : n) :
      ∑ b₁ : m, ∑ b₂ : n,
        (if a₁ = b₁ then UBᴴ j₁ b₂ * ρ (b₁, b₂) (a₁, a₂) * UB a₂ j₂ else 0) =
      ∑ b₂ : n, UBᴴ j₁ b₂ * ρ (a₁, b₂) (a₁, a₂) * UB a₂ j₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- **Bipartite quantum mutual information equals quantum relative entropy**:
`D(ρ_{AB} ‖ ρ_A ⊗ ρ_B) = I(A : B)_ρ` for every bipartite density matrix `ρ`. -/
theorem quantumMutualInfo_eq_relativeEntropy
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      (ρ.quantumMutualInfo : EReal) := by
  set ρA := ρ.partialTraceRight
  set ρB := ρ.partialTraceLeft
  have hA : ρA.IsHermitian := hρ.partialTraceRight.isHermitian
  have hB : ρB.IsHermitian := hρ.partialTraceLeft.isHermitian
  set lam := hA.eigenvalues
  set mu := hB.eigenvalues
  set UA : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  set UB : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  have hUA1 : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUA2 : UA * UAᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUB1 : UBᴴ * UB = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUB2 : UB * UBᴴ = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hspecA : ρA = UA * Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ)) * UAᴴ := by
    have hsp := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    have hfn : (RCLike.ofReal ∘ hA.eigenvalues : m → ℂ) = fun i ↦ ((lam i : ℝ) : ℂ) := rfl
    rw [hfn] at hsp
    simpa [Matrix.mul_assoc, UA] using hsp
  have hspecB : ρB = UB * Matrix.diagonal (fun j ↦ ((mu j : ℝ) : ℂ)) * UBᴴ := by
    have hsp := hB.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    have hfn : (RCLike.ofReal ∘ hB.eigenvalues : n → ℂ) = fun j ↦ ((mu j : ℝ) : ℂ) := rfl
    rw [hfn] at hsp
    simpa [Matrix.mul_assoc, UB] using hsp
  set W : Matrix (m × n) (m × n) ℂ := UA ⊗ₖ UB
  have hW1 : Wᴴ * W = 1 := by
    rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA1, hUB1,
      Matrix.one_kronecker_one]
  have hW2 : W * Wᴴ = 1 := by
    rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA2, hUB2,
      Matrix.one_kronecker_one]
  have hdiagKron :
      (Matrix.diagonal fun i ↦ ((lam i : ℝ) : ℂ)) ⊗ₖ
        (Matrix.diagonal fun j ↦ ((mu j : ℝ) : ℂ)) =
      Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ) := by
    ext p q
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hprod_decomp :
      ρA ⊗ₖ ρB =
        W * (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ)) * Wᴴ := by
    rw [hspecA, hspecB, ← hdiagKron, conjTranspose_kronecker]
    dsimp only [W]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  set ρt : Matrix (m × n) (m × n) ℂ := Wᴴ * ρ * W
  have hρt : ρt.IsDensityMatrix := by
    have hW1' : (Wᴴ)ᴴ * Wᴴ = 1 := by simpa using hW2
    simpa [ρt] using hρ.conj_of_conjTranspose_mul_self hW1'
  have hρ_eq : ρ = W * ρt * Wᴴ := by
    calc ρ = 1 * ρ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (W * Wᴴ) * ρ * (W * Wᴴ) := by rw [hW2]
      _ = W * (Wᴴ * ρ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
  have hρt_trR : ρt.partialTraceRight = Matrix.diagonal fun i ↦ ((lam i : ℝ) : ℂ) := by
    have hcalc : ρt.partialTraceRight = UAᴴ * ρA * UA := by
      simpa [ρt, W, ρA] using partialTraceRight_kronecker_conj UA hUB2 ρ
    rw [hcalc, hspecA]
    calc UAᴴ * (UA * Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ)) * UAᴴ) * UA
        = (UAᴴ * UA) * Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ)) * (UAᴴ * UA) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ)) := by
          rw [hUA1, Matrix.one_mul, Matrix.mul_one]
  have hρt_trL : ρt.partialTraceLeft = Matrix.diagonal fun j ↦ ((mu j : ℝ) : ℂ) := by
    have hcalc : ρt.partialTraceLeft = UBᴴ * ρB * UB := by
      simpa [ρt, W, ρB] using partialTraceLeft_kronecker_conj hUA2 UB ρ
    rw [hcalc, hspecB]
    calc UBᴴ * (UB * Matrix.diagonal (fun j ↦ ((mu j : ℝ) : ℂ)) * UBᴴ) * UB
        = (UBᴴ * UB) * Matrix.diagonal (fun j ↦ ((mu j : ℝ) : ℂ)) * (UBᴴ * UB) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ ((mu j : ℝ) : ℂ)) := by
          rw [hUB1, Matrix.one_mul, Matrix.mul_one]
  have hsum_row (i : m) : ∑ j : n, (ρt (i, j) (i, j)).re = lam i := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hρt_trR i) i)
    simpa [Matrix.partialTraceRight_apply, Complex.re_sum] using h
  have hsum_col (j : n) : ∑ i : m, (ρt (i, j) (i, j)).re = mu j := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hρt_trL j) j)
    simpa [Matrix.partialTraceLeft_apply, Complex.re_sum] using h
  have hdiag_zero_of_mul_eq_zero (i : m) (j : n) (h0 : lam i * mu j = 0) :
      (ρt (i, j) (i, j)).re = 0 := by
    have hnn : ∀ k : n, 0 ≤ (ρt (i, k) (i, k)).re := fun k ↦
      PosSemidef.diag_re_nonneg hρt.posSemidef (i, k)
    have hnn' : ∀ k : m, 0 ≤ (ρt (k, j) (k, j)).re := fun k ↦
      PosSemidef.diag_re_nonneg hρt.posSemidef (k, j)
    rcases mul_eq_zero.mp h0 with hi | hj
    · have hsum := hsum_row i
      rw [hi] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hsum j (Finset.mem_univ j)
    · have hsum := hsum_col j
      rw [hj] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn' k).mp hsum i (Finset.mem_univ i)
  have hker : LinearMap.ker (ρA ⊗ₖ ρB).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [hprod_decomp] at hv
    set w := Wᴴ.mulVec v
    have hdiag_w :
        (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ)).mulVec w = 0 := by
      have h1 : Wᴴ.mulVec ((W * (Matrix.diagonal fun p : m × n ↦
          ((lam p.1 * mu p.2 : ℝ) : ℂ)) * Wᴴ).mulVec v) = 0 := by
        rw [hv, Matrix.mulVec_zero]
      calc (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ)).mulVec w
          = (1 * (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ))).mulVec
              (Wᴴ.mulVec v) := by rw [Matrix.one_mul]
        _ = (Wᴴ * W * (Matrix.diagonal fun p : m × n ↦
              ((lam p.1 * mu p.2 : ℝ) : ℂ))).mulVec (Wᴴ.mulVec v) := by rw [hW1]
        _ = Wᴴ.mulVec ((W * (Matrix.diagonal fun p : m × n ↦
              ((lam p.1 * mu p.2 : ℝ) : ℂ)) * Wᴴ).mulVec v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := h1
    have hρt_w : ρt.mulVec w = 0 := by
      ext q
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hp := congr_fun hdiag_w p
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hp
      rcases hp with h0 | hw0
      · have hcol := (PosSemidef.entry_eq_zero_of_diag_re_eq_zero hρt.posSemidef
          (hdiag_zero_of_mul_eq_zero p.1 p.2 (mul_eq_zero.mpr h0)) q).2
        simp [hcol]
      · simp [hw0]
    rw [hρ_eq]
    simp [w, ← Matrix.mulVec_mulVec, hρt_w]
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker]
  have hcfc_log :
      cfc Real.log (ρA ⊗ₖ ρB) =
        W * (Matrix.diagonal fun p : m × n ↦ ((Real.log (lam p.1 * mu p.2) : ℝ) : ℂ)) * Wᴴ := by
    rw [hprod_decomp]
    calc cfc Real.log (W * (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ)) * Wᴴ)
        = W * cfc Real.log (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ)) * Wᴴ :=
          Matrix.cfc_conj_of_conjTranspose_mul_self hW1 Real.log_zero
            (Matrix.diagonal fun p : m × n ↦ ((lam p.1 * mu p.2 : ℝ) : ℂ))
      _ = W * (Matrix.diagonal fun p : m × n ↦ ((Real.log (lam p.1 * mu p.2) : ℝ) : ℂ)) * Wᴴ := by
          rw [cfc_diagonal_real]
  have htrace_log :
      RCLike.re (ρ * cfc Real.log (ρA ⊗ₖ ρB)).trace =
        -ρA.vonNeumannEntropy - ρB.vonNeumannEntropy := by
    have htr_conj :
        (ρ * cfc Real.log (ρA ⊗ₖ ρB)).trace =
          (ρt * Matrix.diagonal fun p : m × n ↦ ((Real.log (lam p.1 * mu p.2) : ℝ) : ℂ)).trace := by
      rw [hρ_eq, hcfc_log]
      let D : Matrix (m × n) (m × n) ℂ :=
        Matrix.diagonal fun p : m × n ↦ ((Real.log (lam p.1 * mu p.2) : ℝ) : ℂ)
      calc ((W * ρt * Wᴴ) * (W * D * Wᴴ)).trace
          = (W * (ρt * (Wᴴ * W) * D) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (W * (ρt * D) * Wᴴ).trace := by rw [hW1, Matrix.mul_one]
        _ = (ρt * D).trace := Matrix.trace_conj_of_conjTranspose_mul_self hW1 (ρt * D)
    have hre_eq : ∀ z : ℂ, RCLike.re z = z.re := fun _ ↦ rfl
    rw [htr_conj, hre_eq]
    dsimp only [Matrix.trace, Matrix.diag]
    rw [Complex.re_sum, Fintype.sum_prod_type]
    have hterm (i : m) (j : n) :
        ((ρt * Matrix.diagonal fun p : m × n ↦ ((Real.log (lam p.1 * mu p.2) : ℝ) : ℂ))
          (i, j) (i, j)).re =
        (Real.log (lam i) + Real.log (mu j)) * (ρt (i, j) (i, j)).re := by
      have hentry :
          (ρt * Matrix.diagonal fun p : m × n ↦ ((Real.log (lam p.1 * mu p.2) : ℝ) : ℂ))
            (i, j) (i, j) =
          ρt (i, j) (i, j) * ((Real.log (lam i * mu j) : ℝ) : ℂ) := by
        rw [Matrix.mul_diagonal]
      rw [hentry, mul_comm, Complex.re_ofReal_mul]
      by_cases hmul0 : lam i * mu j = 0
      · rw [hdiag_zero_of_mul_eq_zero i j hmul0]
        ring
      · obtain ⟨hi0, hj0⟩ := mul_ne_zero_iff.mp hmul0
        rw [Real.log_mul hi0 hj0]
    simp_rw [hterm]
    have hsplit :
        ∑ i : m, ∑ j : n, (Real.log (lam i) + Real.log (mu j)) * (ρt (i, j) (i, j)).re =
          (∑ i : m, lam i * Real.log (lam i)) + (∑ j : n, mu j * Real.log (mu j)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, hsum_row i, mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, hsum_col j, mul_comm]
    rw [hsplit, vonNeumannEntropy_eq_neg_sum_eigenvalues_mul_log hA,
      vonNeumannEntropy_eq_neg_sum_eigenvalues_mul_log hB]
    ring
  rw [htrace_log, Matrix.quantumMutualInfo_def]
  congr 1
  ring

private lemma isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    (A ⊗ₖ B).IsDensityMatrix := by
  classical
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hA.posSemidef.kronecker hB.posSemidef, ?_⟩
  simp [Matrix.trace_kronecker, hA.trace, hB.trace]

/-- **Zero mutual information characterization** (`Manuscript.tex` line 471): for any bipartite
density matrix `ρ`, `I₂(A : B)_ρ = 0` if and only if `ρ = ρ_A ⊗ ρ_B`. -/
theorem quantumMutualInfoTwo_eq_zero_iff
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.quantumMutualInfoTwo = 0 ↔ ρ = ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft := by
  rw [Matrix.quantumMutualInfoTwo_eq_div_log_two,
    div_eq_zero_iff.trans (or_iff_left (Real.log_pos one_lt_two).ne'),
    ← EReal.coe_eq_zero, ← quantumMutualInfo_eq_relativeEntropy hρ]
  exact hρ.relativeEntropy_eq_zero_iff
    (isDensityMatrix_kronecker hρ.partialTraceRight hρ.partialTraceLeft)

/-! ### B.2 Reduced States and Entropies of the Single-Excitation State -/

/-- Reduced density matrix `ρ_A = Tr_B ρ_{AB} = diag(1 - ‖α₁‖², ‖α₁‖²)` (Eq. `eq:ReducedStates`). -/
theorem partialTraceRight_singleExcitationState (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).partialTraceRight =
      Matrix.diagonal ![((1 - ‖α₁‖ ^ 2 : ℝ) : ℂ), ((‖α₁‖ ^ 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.partialTraceRight_apply, singleExcitationState_apply, Fin.sum_univ_two]

/-- Reduced density matrix `ρ_B = Tr_A ρ_{AB} = diag(1 - ‖α₂‖², ‖α₂‖²)` (Eq. `eq:ReducedStates`). -/
theorem partialTraceLeft_singleExcitationState (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).partialTraceLeft =
      Matrix.diagonal ![((1 - ‖α₂‖ ^ 2 : ℝ) : ℂ), ((‖α₂‖ ^ 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.partialTraceLeft_apply, singleExcitationState_apply, Fin.sum_univ_two]
  ring

private lemma binEntropy_eq_negMulLog (p : ℝ) :
    Real.binEntropy p = Real.negMulLog p + Real.negMulLog (1 - p) :=
  Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p

private theorem vonNeumannEntropyTwo_diagonal_two (p : ℝ) :
    (Matrix.diagonal ![((1 - p : ℝ) : ℂ), ((p : ℝ) : ℂ)]).vonNeumannEntropyTwo =
      binEntropyBits p := by
  have hd_eq :
      (Matrix.diagonal ![((1 - p : ℝ) : ℂ), ((p : ℝ) : ℂ)]) =
        Matrix.diagonal fun i : Fin 2 ↦ ((![1 - p, p] i : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hre_eq : ∀ z : ℂ, RCLike.re z = z.re := fun _ ↦ rfl
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropy_def, hd_eq,
    cfc_diagonal_real, Matrix.trace_diagonal, hre_eq]
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re,
    Matrix.cons_val_zero, Matrix.cons_val_one, binEntropyBits_def, binEntropy_eq_negMulLog]
  ring

/-- Von Neumann entropy in bits of `ρ_A = Tr_B ρ_{AB}`: `S₂(ρ_A) = h(‖α₁‖²)` (Eq. (17)). -/
theorem vonNeumannEntropyTwo_partialTraceRight_singleExcitationState (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).partialTraceRight.vonNeumannEntropyTwo =
      binEntropyBits (‖α₁‖ ^ 2) := by
  rw [partialTraceRight_singleExcitationState, vonNeumannEntropyTwo_diagonal_two]

/-- Von Neumann entropy in bits of `ρ_B = Tr_A ρ_{AB}`: `S₂(ρ_B) = h(‖α₂‖²)` (Eq. (17)). -/
theorem vonNeumannEntropyTwo_partialTraceLeft_singleExcitationState (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).partialTraceLeft.vonNeumannEntropyTwo =
      binEntropyBits (‖α₂‖ ^ 2) := by
  rw [partialTraceLeft_singleExcitationState, vonNeumannEntropyTwo_diagonal_two]

/-! ### B.3 Full Two-Qubit State Spectrum and Entropy -/

private noncomputable def brightDarkUnitary (α₁ α₂ : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let P := ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2
  let r : ℂ := ((Real.sqrt P : ℝ) : ℂ)
  Matrix.of fun i j ↦
    if P = 0 then (if i = j then 1 else 0)
    else if i = (0, 0) ∧ j = (0, 0) then 1
    else if i = (1, 1) ∧ j = (1, 1) then 1
    else if i = (1, 0) ∧ j = (1, 0) then α₁ / r
    else if i = (0, 1) ∧ j = (1, 0) then α₂ / r
    else if i = (1, 0) ∧ j = (0, 1) then -star α₂ / r
    else if i = (0, 1) ∧ j = (0, 1) then star α₁ / r
    else 0

private theorem brightDarkUnitary_conjTranspose_mul_self (α₁ α₂ : ℂ) :
    (brightDarkUnitary α₁ α₂)ᴴ * brightDarkUnitary α₁ α₂ = 1 := by
  set P := ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2
  by_cases hP : P = 0
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [brightDarkUnitary, P, hP, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hP_pos : 0 < P := lt_of_le_of_ne (by positivity) (Ne.symm hP)
    set r : ℂ := ((Real.sqrt P : ℝ) : ℂ)
    have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP_pos).ne'
    have hr_sq : r ^ 2 = ((P : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hP_pos.le]
    have ha1 : star α₁ * α₁ = ((‖α₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have ha2 : star α₂ * α₂ = ((‖α₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hsum_norm : star α₁ * α₁ + star α₂ * α₂ = r ^ 2 := by
      rw [ha1, ha2, hr_sq]
      simp [P]
    have hr : star r = r := by simp [r]
    have hdiag1 :
        star (α₁ / r) * (α₁ / r) + star (α₂ / r) * (α₂ / r) = 1 := by
      rw [star_div₀, star_div₀, hr]
      field_simp [hr_ne]
      rw [hsum_norm]
    have hdiag2 :
        star (-star α₂ / r) * (-star α₂ / r) + star (star α₁ / r) * (star α₁ / r) = 1 := by
      rw [star_div₀, star_div₀, hr, star_neg, star_star, star_star]
      field_simp [hr_ne]
      rw [← hsum_norm]; ring
    have hoff1 :
        star (α₁ / r) * (-star α₂ / r) + star (α₂ / r) * (star α₁ / r) = 0 := by
      rw [star_div₀, star_div₀, hr]
      field_simp [hr_ne]
      ring
    have hoff2 :
        star (-star α₂ / r) * (α₁ / r) + star (star α₁ / r) * (α₂ / r) = 0 := by
      rw [star_div₀, star_div₀, hr, star_neg, star_star, star_star]
      field_simp [hr_ne]
      ring
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, brightDarkUnitary, Matrix.of_apply, P, hP, ↓reduceIte, Matrix.one_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
    · simp
    · simp
    · simp
    · simp
    · simp
    · simpa [r, P, Complex.conj_ofReal, add_comm] using hdiag2
    · simpa [r, P, Complex.conj_ofReal, add_comm] using hoff2
    · simp
    · simp
    · simpa [r, P, Complex.conj_ofReal, add_comm] using hoff1
    · simpa [r, P, Complex.conj_ofReal, add_comm] using hdiag1
    · simp
    · simp
    · simp
    · simp
    · simp

private theorem singleExcitationState_mul_brightDarkUnitary (α₁ α₂ : ℂ) :
    singleExcitationState α₁ α₂ * brightDarkUnitary α₁ α₂ =
      brightDarkUnitary α₁ α₂ *
        Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
          if p = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
          else if p = (1, 0) then ((‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 : ℝ) : ℂ)
          else 0 := by
  set P := ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2
  by_cases hP : P = 0
  · have ha1 : ‖α₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖α₁‖, sq_nonneg ‖α₂‖]
    have ha2 : ‖α₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖α₁‖, sq_nonneg ‖α₂‖]
    have hα1 : α₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha1)
    have hα2 : α₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha2)
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [brightDarkUnitary, singleExcitationState_apply, P, hP, hα1, hα2,
        Matrix.mul_apply]
  · have ha1 : ((‖α₁‖ ^ 2 : ℝ) : ℂ) = α₁ * star α₁ := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    have ha2 : ((‖α₂‖ ^ 2 : ℝ) : ℂ) = α₂ * star α₂ := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      singleExcitationState_apply, brightDarkUnitary, Matrix.of_apply, Matrix.diagonal_apply,
      P, hP, ↓reduceIte]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Complex.ofReal_add, ha1, ha2] <;>
      ring

private theorem brightDarkUnitary_conj_singleExcitation (α₁ α₂ : ℂ) :
    (brightDarkUnitary α₁ α₂)ᴴ * singleExcitationState α₁ α₂ * brightDarkUnitary α₁ α₂ =
      Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
        if p = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
        else if p = (1, 0) then ((‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
  rw [Matrix.mul_assoc, singleExcitationState_mul_brightDarkUnitary, ← Matrix.mul_assoc,
    brightDarkUnitary_conjTranspose_mul_self, Matrix.one_mul]

/-- Von Neumann entropy in bits of the full two-qubit single-excitation state (Eq. (18)):
`S₂(ρ_{AB}) = h(‖α₁‖² + ‖α₂‖²)`, independent of the relative phase `φ`. -/
theorem vonNeumannEntropyTwo_singleExcitationState (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).vonNeumannEntropyTwo =
      binEntropyBits (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2) := by
  let U := brightDarkUnitary α₁ α₂
  have hU : Uᴴ * U = 1 := brightDarkUnitary_conjTranspose_mul_self α₁ α₂
  have hconj := brightDarkUnitary_conj_singleExcitation α₁ α₂
  have hent :
      (singleExcitationState α₁ α₂).vonNeumannEntropy =
        (Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
          if p = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
          else if p = (1, 0) then ((‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 : ℝ) : ℂ)
          else 0).vonNeumannEntropy := by
    have hU' : U * Uᴴ = 1 := by
      have hu : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
        Matrix.mem_unitaryGroup_iff'.mpr hU
      exact Matrix.mem_unitaryGroup_iff.mp hu
    calc (singleExcitationState α₁ α₂).vonNeumannEntropy
        = (U * (Uᴴ * singleExcitationState α₁ α₂ * U) * Uᴴ).vonNeumannEntropy := by
          congr 1
          calc singleExcitationState α₁ α₂
              = 1 * singleExcitationState α₁ α₂ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
            _ = (U * Uᴴ) * singleExcitationState α₁ α₂ * (U * Uᴴ) := by rw [hU']
            _ = U * (Uᴴ * singleExcitationState α₁ α₂ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * singleExcitationState α₁ α₂ * U).vonNeumannEntropy :=
          Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hU _
      _ = _ := by rw [hconj]
  set P := ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2
  have hd_eq :
      (Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
        if p = (0, 0) then ((1 - ‖α₁‖ ^ 2 - ‖α₂‖ ^ 2 : ℝ) : ℂ)
        else if p = (1, 0) then ((‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 : ℝ) : ℂ)
        else 0) =
      Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
        (((if p = (0, 0) then 1 - P else if p = (1, 0) then P else 0 : ℝ) : ℂ)) := by
    ext p q
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      simp [P, sub_sub]
  have hre_eq : ∀ z : ℂ, RCLike.re z = z.re := fun _ ↦ rfl
  rw [Matrix.vonNeumannEntropyTwo_def, hent, hd_eq, Matrix.vonNeumannEntropy_def,
    cfc_diagonal_real, Matrix.trace_diagonal, hre_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue,
    one_ne_zero, and_self, and_false, false_and, ↓reduceIte, Complex.add_re,
    Complex.ofReal_re, Real.negMulLog_zero, add_zero, binEntropyBits_def,
    binEntropy_eq_negMulLog]
  ring

/-! ### B.4 Closed-Form QMI, Explicit Logarithms, and Bounds -/

/-- Closed-form quantum mutual information in bits for the single-excitation state
(Eq. `eq:QMIClosed`): `I₂(A : B) = h(‖α₁‖²) + h(‖α₂‖²) - h(‖α₁‖² + ‖α₂‖²)`. -/
theorem quantumMutualInfoTwo_singleExcitationState (α₁ α₂ : ℂ) :
    (singleExcitationState α₁ α₂).quantumMutualInfoTwo =
      binEntropyBits (‖α₁‖ ^ 2) + binEntropyBits (‖α₂‖ ^ 2) -
        binEntropyBits (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2) := by
  rw [Matrix.quantumMutualInfoTwo_def,
    vonNeumannEntropyTwo_partialTraceRight_singleExcitationState,
    vonNeumannEntropyTwo_partialTraceLeft_singleExcitationState,
    vonNeumannEntropyTwo_singleExcitationState]

/-- Explicit logarithmic expansion of the single-excitation quantum mutual information
(Eq. `eq:QMIexplicit`, `Manuscript.tex` lines 529–540) for `0 < P₁, 0 < P₂, P₁ + P₂ < 1`. -/
theorem qmiClosedForm_eq_explicit_log {P₁ P₂ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hsum : P₁ + P₂ < 1) :
    binEntropyBits P₁ + binEntropyBits P₂ - binEntropyBits (P₁ + P₂) =
      (Real.log 2)⁻¹ *
        (P₁ * Real.log ((1 - P₁) * (P₁ + P₂) / (P₁ * (1 - P₁ - P₂))) +
         P₂ * Real.log ((1 - P₂) * (P₁ + P₂) / (P₂ * (1 - P₁ - P₂))) +
         Real.log ((1 - P₁ - P₂) / ((1 - P₁) * (1 - P₂)))) := by
  have h1P₁ : 0 < 1 - P₁ := by linarith
  have h1P₂ : 0 < 1 - P₂ := by linarith
  have hP12 : 0 < P₁ + P₂ := by linarith
  have h1P12 : 0 < 1 - P₁ - P₂ := by linarith
  have h1sub12 : 1 - (P₁ + P₂) = 1 - P₁ - P₂ := by ring
  have hlog1 :
      Real.log ((1 - P₁) * (P₁ + P₂) / (P₁ * (1 - P₁ - P₂))) =
        Real.log (1 - P₁) + Real.log (P₁ + P₂) - Real.log P₁ - Real.log (1 - P₁ - P₂) := by
    rw [Real.log_div (mul_ne_zero h1P₁.ne' hP12.ne') (mul_ne_zero hP₁.ne' h1P12.ne'),
      Real.log_mul h1P₁.ne' hP12.ne', Real.log_mul hP₁.ne' h1P12.ne']
    ring
  have hlog2 :
      Real.log ((1 - P₂) * (P₁ + P₂) / (P₂ * (1 - P₁ - P₂))) =
        Real.log (1 - P₂) + Real.log (P₁ + P₂) - Real.log P₂ - Real.log (1 - P₁ - P₂) := by
    rw [Real.log_div (mul_ne_zero h1P₂.ne' hP12.ne') (mul_ne_zero hP₂.ne' h1P12.ne'),
      Real.log_mul h1P₂.ne' hP12.ne', Real.log_mul hP₂.ne' h1P12.ne']
    ring
  have hlog3 :
      Real.log ((1 - P₁ - P₂) / ((1 - P₁) * (1 - P₂))) =
        Real.log (1 - P₁ - P₂) - Real.log (1 - P₁) - Real.log (1 - P₂) := by
    rw [Real.log_div h1P12.ne' (mul_ne_zero h1P₁.ne' h1P₂.ne'),
      Real.log_mul h1P₁.ne' h1P₂.ne']
    ring
  rw [binEntropyBits_def, binEntropyBits_def, binEntropyBits_def,
    binEntropy_eq_negMulLog, binEntropy_eq_negMulLog, binEntropy_eq_negMulLog,
    h1sub12, hlog1, hlog2, hlog3]
  simp only [Real.negMulLog, div_eq_inv_mul]
  ring

/-- Nonnegativity of the single-excitation quantum mutual information (`Manuscript.tex`
line 546): `0 ≤ h(P₁) + h(P₂) - h(P₁ + P₂)` for `0 ≤ P₁, 0 ≤ P₂, P₁ + P₂ ≤ 1`. -/
theorem qmiClosedForm_nonneg {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hsum : P₁ + P₂ ≤ 1) :
    0 ≤ binEntropyBits P₁ + binEntropyBits P₂ - binEntropyBits (P₁ + P₂) := by
  let α₁ : ℂ := ((Real.sqrt P₁ : ℝ) : ℂ)
  let α₂ : ℂ := ((Real.sqrt P₂ : ℝ) : ℂ)
  have hα₁ : ‖α₁‖ ^ 2 = P₁ := by
    simp [α₁, Real.sq_sqrt hP₁]
  have hα₂ : ‖α₂‖ ^ 2 = P₂ := by
    simp [α₂, Real.sq_sqrt hP₂]
  have hdens : (singleExcitationState α₁ α₂).IsDensityMatrix :=
    singleExcitationState_isDensityMatrix (by linarith)
  have hqmi := hdens.quantumMutualInfoTwo_nonneg
  rw [quantumMutualInfoTwo_singleExcitationState, hα₁, hα₂] at hqmi
  exact hqmi

/-- Two-bit upper bound on the single-excitation quantum mutual information
(`Manuscript.tex` line 546): `h(P₁) + h(P₂) - h(P₁ + P₂) ≤ 2` for `0 ≤ P₁, 0 ≤ P₂, P₁ + P₂ ≤ 1`. -/
theorem qmiClosedForm_le_two {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hsum : P₁ + P₂ ≤ 1) :
    binEntropyBits P₁ + binEntropyBits P₂ - binEntropyBits (P₁ + P₂) ≤ 2 := by
  linarith [binEntropyBits_le_one P₁, binEntropyBits_le_one P₂,
    binEntropyBits_nonneg (add_nonneg hP₁ hP₂) hsum]

/-- Saturation of the 2-bit upper bound (`Manuscript.tex` lines 548–549): on the physical
simplex `0 ≤ P₁, 0 ≤ P₂, P₁ + P₂ ≤ 1`, `h(P₁) + h(P₂) - h(P₁ + P₂) = 2 ↔ P₁ = 1/2 ∧ P₂ = 1/2`. -/
theorem qmiClosedForm_eq_two_iff {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hsum : P₁ + P₂ ≤ 1) :
    binEntropyBits P₁ + binEntropyBits P₂ - binEntropyBits (P₁ + P₂) = 2 ↔
      P₁ = 1 / 2 ∧ P₂ = 1 / 2 := by
  constructor
  · intro h
    have hb1 : binEntropyBits P₁ ≤ 1 := binEntropyBits_le_one P₁
    have hb2 : binEntropyBits P₂ ≤ 1 := binEntropyBits_le_one P₂
    have hb12 : 0 ≤ binEntropyBits (P₁ + P₂) :=
      binEntropyBits_nonneg (add_nonneg hP₁ hP₂) hsum
    have hP₁_eq : binEntropyBits P₁ = 1 := by linarith
    have hP₂_eq : binEntropyBits P₂ = 1 := by linarith
    exact ⟨(binEntropyBits_eq_one_iff P₁).mp hP₁_eq, (binEntropyBits_eq_one_iff P₂).mp hP₂_eq⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [binEntropyBits_half]

/-- Factorized-state vanishing characterization (`Manuscript.tex` lines 549–550): on the
physical simplex `0 ≤ P₁, 0 ≤ P₂, P₁ + P₂ ≤ 1`, `h(P₁) + h(P₂) - h(P₁ + P₂) = 0 ↔ P₁ * P₂ = 0`. -/
theorem qmiClosedForm_eq_zero_iff {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hsum : P₁ + P₂ ≤ 1) :
    binEntropyBits P₁ + binEntropyBits P₂ - binEntropyBits (P₁ + P₂) = 0 ↔ P₁ * P₂ = 0 := by
  let α₁ : ℂ := ((Real.sqrt P₁ : ℝ) : ℂ)
  let α₂ : ℂ := ((Real.sqrt P₂ : ℝ) : ℂ)
  have hα₁ : ‖α₁‖ ^ 2 = P₁ := by
    simp [α₁, Real.sq_sqrt hP₁]
  have hα₂ : ‖α₂‖ ^ 2 = P₂ := by
    simp [α₂, Real.sq_sqrt hP₂]
  have hdens : (singleExcitationState α₁ α₂).IsDensityMatrix :=
    singleExcitationState_isDensityMatrix (by linarith)
  rw [← hα₁, ← hα₂, ← quantumMutualInfoTwo_singleExcitationState,
    quantumMutualInfoTwo_eq_zero_iff hdens]
  constructor
  · intro hprod
    have hentry := congr_fun (congr_fun hprod (1, 0)) (0, 1)
    simp only [singleExcitationState_apply, partialTraceRight_singleExcitationState,
      partialTraceLeft_singleExcitationState, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Prod.mk.injEq, Fin.isValue, one_ne_zero, zero_ne_one, and_self, ↓reduceIte,
        mul_zero] at hentry
    have hsq : Real.sqrt P₁ * Real.sqrt P₂ = 0 := by
      have hre := congr_arg Complex.re hentry
      simpa [α₁, α₂] using hre
    have hmul : P₁ * P₂ = (Real.sqrt P₁ * Real.sqrt P₂) * (Real.sqrt P₁ * Real.sqrt P₂) := by
      calc P₁ * P₂ = (Real.sqrt P₁ * Real.sqrt P₁) * (Real.sqrt P₂ * Real.sqrt P₂) := by
            rw [Real.mul_self_sqrt hP₁, Real.mul_self_sqrt hP₂]
        _ = (Real.sqrt P₁ * Real.sqrt P₂) * (Real.sqrt P₁ * Real.sqrt P₂) := by ring
    rw [hα₁, hα₂, hmul, hsq, mul_zero]
  · intro hmul0
    rcases mul_eq_zero.mp hmul0 with hP1_0 | hP2_0
    · have hα1_0 : α₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hP1_0)
      rw [hα1_0, partialTraceRight_singleExcitationState, partialTraceLeft_singleExcitationState]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;> simp
    · have hα2_0 : α₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hP2_0)
      rw [hα2_0, partialTraceRight_singleExcitationState, partialTraceLeft_singleExcitationState]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;> simp

end

end Papers.arxiv_2508_07046
