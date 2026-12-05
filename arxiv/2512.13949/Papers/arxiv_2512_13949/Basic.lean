module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachariah Malik, Quinn Langfitt, Zain
   Saleem, "Coherence Response in Noisy Quantum Measurements", arXiv:2512.13949 (v2),
   https://arxiv.org/abs/2512.13949. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.KrausRepresentation

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Basic Definitions: Assignment Matrix, Coherence-Response Matrix, and Operator Basis

This module sets up the finite-dimensional Hilbert-space operator basis, lexicographical
off-diagonal indexing, effective Heisenberg POVM, population and coherence vectors, assignment
matrix `A`, coherence-response matrix `C`, and operator-valued channel kernel `K` from Zachariah
Malik, Quinn Langfitt, and Zain Saleem, *Coherence Response in Noisy Quantum Measurements*
(`arXiv:2512.13949v2`).

## Main declarations

- `Papers.arxiv_2512_13949.ketBra`, `Papers.arxiv_2512_13949.symBasisOp`,
  `Papers.arxiv_2512_13949.asymBasisOp`, `Papers.arxiv_2512_13949.hsInner`: computational-basis
  matrix units, Hermitian symmetric/antisymmetric off-diagonal basis operators, and Hilbert–Schmidt
  inner product.
- `Papers.arxiv_2512_13949.UpperPair`, `Papers.arxiv_2512_13949.CohIdx`,
  `Papers.arxiv_2512_13949.cohIdxEquiv`: lexicographical off-diagonal coherence indexing
  `UpperPair N × Fin 2 ≃ Fin (N * (N - 1))`.
- `Papers.arxiv_2512_13949.effectivePOVM`, `Papers.arxiv_2512_13949.observedProb`: effective
  Heisenberg POVM $F_k = \mathcal{E}^\dagger(\lvert k \rangle \langle k \rvert)$ and outcome
  probabilities $z_k$.
- `Papers.arxiv_2512_13949.popVec`, `Papers.arxiv_2512_13949.cohVec`,
  `Papers.arxiv_2512_13949.alphaCoeff`, `Papers.arxiv_2512_13949.betaCoeff`,
  `Papers.arxiv_2512_13949.assignmentMatrix`, `Papers.arxiv_2512_13949.coherenceMatrix`,
  `Papers.arxiv_2512_13949.opKernel`: population/coherence vectors, assignment and
  coherence-response matrices $A$ and $C$, and operator-valued kernel $K(s, t)$.

## Source correspondence

Compiled source: `AndC_matrix.tex` (`arXiv:2512.13949v2`):

- Section 1 & Section 2.1 (Eq. (7)): `effectivePOVM`, `observedProb`.
- Section 2.2 (Eqs. (11)–(13)): `ketBra`, `symBasisOp`, `asymBasisOp`, `hsInner`, `popVec`,
  `cohRe`, `cohIm`, `cohVec`, `alphaCoeff`, `betaCoeff`, `betaRe`, `betaIm`, `assignmentMatrix`,
  `coherenceMatrix`.
- Section 2.3 (Eq. (23)): `opKernel`.

## Formalization notes

- Section 2.2 (Eqs. (14)–(15)) writes $\beta_{k,\ell r} = \langle r \vert F_k \vert \ell \rangle$,
  which flips the sign of $\beta^{(I)}_{k,\ell r}$ relative to Eq. (12), Eq. (17), Eq. (19), and
  Appendix A; we adopt the primary convention
  $\beta_{k,\ell r} = \langle \ell \vert F_k \vert r \rangle$ matching Eq. (12) and Eq. (19).
- Section 2.2 (Eq. (21)) omits the factor of `2` in the entries of row `[C]_k`; we include
  the factor of `2` so that $z = A x + C y$ holds as in Eq. (19) and Section 4.3
  (see `Papers/arxiv_2512_13949/Errata.lean` and `README.md` `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13949

open scoped ComplexOrder Matrix MatrixOrder

section OperatorBasis

variable (N : ℕ)

/-- Rank-one matrix unit $\lvert \ell \rangle \langle r \rvert$ in the computational basis on
`Fin N`. -/
def ketBra (ℓ r : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single ℓ r (1 : ℂ)

/-- Definitional expansion of `ketBra`. -/
theorem ketBra_def (ℓ r : Fin N) :
    ketBra N ℓ r = Matrix.single ℓ r (1 : ℂ) := by
  unfold ketBra
  rfl

/-- Entrywise evaluation of `ketBra`. -/
@[simp, grind =]
theorem ketBra_apply (ℓ r i j : Fin N) :
    ketBra N ℓ r i j = if ℓ = i ∧ r = j then 1 else 0 := by
  simp [ketBra, Matrix.single]

/-- Diagonal computational-basis projector $\lvert k \rangle \langle k \rvert$ coincides with
`Matrix.stdBasisPOVM ℂ (Fin N) k`. -/
theorem ketBra_self_eq_stdBasisPOVM (k : Fin N) :
    ketBra N k k = Matrix.stdBasisPOVM ℂ (Fin N) k := by
  ext i j
  simp [eq_comm]

/-- Symmetric Hermitian off-diagonal operator $\lvert \ell \rangle \langle r \rvert +
\lvert r \rangle \langle \ell \rvert$. -/
def symBasisOp (ℓ r : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  ketBra N ℓ r + ketBra N r ℓ

/-- Definitional expansion of `symBasisOp`. -/
theorem symBasisOp_def (ℓ r : Fin N) :
    symBasisOp N ℓ r = ketBra N ℓ r + ketBra N r ℓ := by
  unfold symBasisOp
  rfl

/-- Entrywise evaluation of `symBasisOp`. -/
@[simp, grind =]
theorem symBasisOp_apply (ℓ r i j : Fin N) :
    symBasisOp N ℓ r i j =
      (if ℓ = i ∧ r = j then (1 : ℂ) else 0) +
        (if r = i ∧ ℓ = j then 1 else 0) := by
  simp [symBasisOp]

/-- Antisymmetric Hermitian off-diagonal operator $i (\lvert \ell \rangle \langle r \rvert -
\lvert r \rangle \langle \ell \rvert)$. -/
def asymBasisOp (ℓ r : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (ketBra N ℓ r - ketBra N r ℓ)

/-- Definitional expansion of `asymBasisOp`. -/
theorem asymBasisOp_def (ℓ r : Fin N) :
    asymBasisOp N ℓ r = Complex.I • (ketBra N ℓ r - ketBra N r ℓ) := by
  unfold asymBasisOp
  rfl

/-- Entrywise evaluation of `asymBasisOp`. -/
@[simp, grind =]
theorem asymBasisOp_apply (ℓ r i j : Fin N) :
    asymBasisOp N ℓ r i j =
      Complex.I * ((if ℓ = i ∧ r = j then (1 : ℂ) else 0) -
        (if r = i ∧ ℓ = j then 1 else 0)) := by
  simp [asymBasisOp]

variable {N}

/-- Hilbert–Schmidt inner product $\langle B, D \rangle_{\mathrm{HS}} = \mathrm{Tr}(B^\dagger D)$
on $N \times N$ complex matrices. -/
def hsInner (B D : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (Bᴴ * D).trace

/-- Definitional expansion of `hsInner`. -/
theorem hsInner_def (B D : Matrix (Fin N) (Fin N) ℂ) :
    hsInner B D = (Bᴴ * D).trace := by
  unfold hsInner
  rfl

/-- Conjugate transpose of `ketBra N ℓ r` swaps indices. -/
@[simp]
theorem ketBra_conjTranspose (ℓ r : Fin N) :
    (ketBra N ℓ r)ᴴ = ketBra N r ℓ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ketBra_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

/-- `symBasisOp N ℓ r` is Hermitian. -/
theorem isHermitian_symBasisOp (ℓ r : Fin N) : (symBasisOp N ℓ r).IsHermitian := by
  rw [Matrix.IsHermitian, symBasisOp_def, Matrix.conjTranspose_add, ketBra_conjTranspose,
    ketBra_conjTranspose, add_comm]

/-- `asymBasisOp N ℓ r` is Hermitian. -/
theorem isHermitian_asymBasisOp (ℓ r : Fin N) : (asymBasisOp N ℓ r).IsHermitian := by
  rw [Matrix.IsHermitian, asymBasisOp_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    ketBra_conjTranspose, ketBra_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
  ring

/-- Multiplication rule for computational-basis rank-one operators:
$(\lvert a \rangle \langle b \rvert)(\lvert c \rangle \langle d \rvert) = \delta_{bc}
\lvert a \rangle \langle d \rvert$. -/
@[simp]
theorem ketBra_mul_ketBra (a b c d : Fin N) :
    ketBra N a b * ketBra N c d = if b = c then ketBra N a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply]
  split_ifs with hbc
  · subst hbc
    rw [Finset.sum_eq_single b]
    · by_cases ha : a = i <;> by_cases hd : d = j <;> simp [ha, hd]
    · intro k _ hkb
      simp [hkb.symm]
    · simp
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hbk : b = k
    · subst hbk
      simp [Ne.symm hbc]
    · simp [hbk]

/-- Trace of a single rank-one operator $\mathrm{Tr}(\lvert a \rangle \langle b \rvert) =
\delta_{ab}$. -/
@[simp]
theorem trace_ketBra (a b : Fin N) :
    (ketBra N a b).trace = if a = b then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, ketBra_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      simp [Ne.symm hka]
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · exact absurd (hk.1.trans hk.2.symm) hab
    · rfl

/-- Orthonormality of the operator basis $\{\lvert \ell \rangle \langle r \rvert\}$ with respect
to the Hilbert–Schmidt inner product. -/
@[simp]
theorem hsInner_ketBra (a b c d : Fin N) :
    hsInner (ketBra N a b) (ketBra N c d) = if a = c ∧ b = d then 1 else 0 := by
  rw [hsInner_def, ketBra_conjTranspose, ketBra_mul_ketBra]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]

end OperatorBasis

section CoherenceIndexing

/-- Strictly ordered off-diagonal index pairs $\{(\ell, r) : \mathrm{Fin}\,N \times
\mathrm{Fin}\,N \mid \ell < r\}$. -/
abbrev UpperPair (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 }

/-- Coherence vector index `(pair, part)` where `part = 0` selects real part and `part = 1`
selects imaginary part. -/
abbrev CohIdx (N : ℕ) : Type :=
  UpperPair N × Fin 2

private def upperPairFinset (N : ℕ) : Finset (Lex (Fin N × Fin N)) :=
  (Finset.univ : Finset (Lex (Fin N × Fin N))).filter fun p ↦ (ofLex p).1 < (ofLex p).2

private lemma card_upperPairFinset (N : ℕ) :
    (upperPairFinset N).card = N * (N - 1) / 2 := by
  have h1 : (upperPairFinset N).card =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ ofLex p) ?_ ?_ ?_
    · intro p hp
      simp only [upperPairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p _ q _ hpq
      exact ofLex.injective hpq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨toLex p, by simp [upperPairFinset, hp], rfl⟩
  rw [h1]
  have h2 : ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2).card =
      ∑ r : Fin N, r.val := by
    have hbij : ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2).card =
        Fintype.card (Σ r : Fin N, Fin r.val) := by
      refine Finset.card_bij (fun p hp ↦
          ⟨p.2, ⟨p.1.val, (Finset.mem_filter.mp hp).2⟩⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨l₁, r₁⟩ _ ⟨l₂, r₂⟩ _ heq
        have hr : r₁ = r₂ := congrArg Sigma.fst heq
        have hl : l₁.val = l₂.val :=
          congrArg (fun x : Σ r : Fin N, Fin r.val ↦ x.2.val) heq
        exact Prod.ext (Fin.ext hl) hr
      · rintro ⟨r, ⟨l, hl⟩⟩ _
        exact ⟨(⟨l, lt_trans hl r.isLt⟩, r),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
    rw [hbij, Fintype.card_sigma]
    simp
  rw [h2, Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]

private lemma card_upperPair (N : ℕ) :
    Fintype.card (UpperPair N) = N * (N - 1) / 2 := by
  rw [Fintype.card_subtype, ← card_upperPairFinset N]
  refine Finset.card_bij (fun p _ ↦ toLex p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [upperPairFinset, hp]
  · intro p _ q _ hpq
    exact toLex.injective hpq
  · intro p hp
    simp only [upperPairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨ofLex p, by simp [hp], rfl⟩

/-- Lexicographical equivalence between `UpperPair N` and `Fin (N * (N - 1) / 2)`. -/
def upperPairEquiv (N : ℕ) : UpperPair N ≃ Fin (N * (N - 1) / 2) :=
  let e1 : UpperPair N ≃ ↥(upperPairFinset N) :=
    { toFun := fun p ↦ ⟨toLex p.1, by simp [upperPairFinset, p.2]⟩
      invFun := fun q ↦ ⟨ofLex q.1, (Finset.mem_filter.mp q.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  e1.trans (((upperPairFinset N).orderIsoOfFin (card_upperPairFinset N)).symm.toEquiv)

private lemma two_mul_card_upperPair (N : ℕ) :
    N * (N - 1) / 2 * 2 = N * (N - 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self N
  omega

/-- Lexicographical equivalence `UpperPair N × Fin 2 ≃ Fin (N * (N - 1))` matching the column
ordering of `y` and `C`. -/
def cohIdxEquiv (N : ℕ) : CohIdx N ≃ Fin (N * (N - 1)) :=
  ((upperPairEquiv N).prodCongr (Equiv.refl (Fin 2))).trans
    (finProdFinEquiv.trans (finCongr (two_mul_card_upperPair N)))

/-- For two-state systems (`N = 2`), the unique off-diagonal pair `(0, 1)` maps to `0` and `1`
for its real and imaginary parts under `cohIdxEquiv 2`. -/
@[simp]
theorem cohIdxEquiv_two_zero :
    cohIdxEquiv 2 (⟨(0, 1), Nat.zero_lt_one⟩, 0) = 0 := by
  have h0 : upperPairEquiv 2 ⟨(0, 1), Nat.zero_lt_one⟩ = 0 := Fin.eq_zero _
  rw [cohIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, h0,
    Equiv.trans_apply]
  decide

/-- For two-state systems (`N = 2`), `(⟨(0, 1), _⟩, 1)` maps to `1` under `cohIdxEquiv 2`. -/
@[simp]
theorem cohIdxEquiv_two_one :
    cohIdxEquiv 2 (⟨(0, 1), Nat.zero_lt_one⟩, 1) = 1 := by
  have h0 : upperPairEquiv 2 ⟨(0, 1), Nat.zero_lt_one⟩ = 0 := Fin.eq_zero _
  rw [cohIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, h0,
    Equiv.trans_apply]
  decide

end CoherenceIndexing

section CoreDefinitions

variable {N : ℕ}

/-- Effective Heisenberg-picture POVM element $F_k = \mathcal{E}^\dagger(\lvert k \rangle
\langle k \rvert)$ associated with a channel `Φ`. -/
def effectivePOVM (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.adjointMap Φ (Matrix.stdBasisPOVM ℂ (Fin N) k)

/-- Definitional expansion of `effectivePOVM`. -/
theorem effectivePOVM_def (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) :
    effectivePOVM Φ k = Matrix.adjointMap Φ (Matrix.stdBasisPOVM ℂ (Fin N) k) := by
  unfold effectivePOVM
  rfl

/-- Entrywise formula for `effectivePOVM`: $F_k(\ell, r) = (\Phi(\lvert r \rangle
\langle \ell \rvert))_{k, k}$. -/
@[simp, grind =]
theorem effectivePOVM_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    effectivePOVM Φ k ℓ r = Φ (ketBra N r ℓ) k k := by
  simp [effectivePOVM, Matrix.adjointMap_apply, ketBra]

/-- Observed noisy measurement probability $z_k = \mathrm{Re}\,\mathrm{Tr}(\lvert k \rangle
\langle k \rvert \Phi(\tilde{\rho}))$. -/
def observedProb (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) : ℝ :=
  ((Matrix.stdBasisPOVM ℂ (Fin N) k * Φ ρ).trace).re

/-- Definitional expansion of `observedProb`. -/
theorem observedProb_def (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    observedProb Φ ρ k = ((Matrix.stdBasisPOVM ℂ (Fin N) k * Φ ρ).trace).re := by
  unfold observedProb
  rfl

/-- Direct diagonal evaluation `observedProb Φ ρ k = (Φ ρ k k).re`. -/
@[simp, grind =]
theorem observedProb_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    observedProb Φ ρ k = (Φ ρ k k).re := by
  simp [observedProb]

/-- Ideal computational-basis population vector $x_\ell = \mathrm{Re}(\tilde{\rho}_{\ell \ell})$.
-/
def popVec (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) : ℝ :=
  (ρ ℓ ℓ).re

/-- Definitional expansion of `popVec`. -/
theorem popVec_def (ρ : Matrix (Fin N) (Fin N) ℂ) :
    popVec ρ = fun ℓ ↦ (ρ ℓ ℓ).re := by
  unfold popVec
  rfl

/-- Entrywise evaluation of `popVec`. -/
@[simp, grind =]
theorem popVec_apply (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    popVec ρ ℓ = (ρ ℓ ℓ).re := by
  unfold popVec
  rfl

/-- Complex off-diagonal coherence coefficient $c_{\ell r} = \langle \ell \vert \tilde{\rho}
\vert r \rangle$. -/
def cohCoeff (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ r : Fin N) : ℂ :=
  ρ ℓ r

/-- Entrywise evaluation of `cohCoeff`. -/
@[simp, grind =]
theorem cohCoeff_apply (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ r : Fin N) :
    cohCoeff ρ ℓ r = ρ ℓ r := by
  unfold cohCoeff
  rfl

/-- Real part $c^{(R)}_{\ell r} = \mathrm{Re}(\tilde{\rho}_{\ell r})$ of a coherence entry. -/
def cohRe (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ r : Fin N) : ℝ :=
  (ρ ℓ r).re

/-- Entrywise evaluation of `cohRe`. -/
@[simp, grind =]
theorem cohRe_apply (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ r : Fin N) :
    cohRe ρ ℓ r = (ρ ℓ r).re := by
  unfold cohRe
  rfl

/-- Imaginary part $c^{(I)}_{\ell r} = \mathrm{Im}(\tilde{\rho}_{\ell r})$ of a coherence
entry. -/
def cohIm (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ r : Fin N) : ℝ :=
  (ρ ℓ r).im

/-- Entrywise evaluation of `cohIm`. -/
@[simp, grind =]
theorem cohIm_apply (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ r : Fin N) :
    cohIm ρ ℓ r = (ρ ℓ r).im := by
  unfold cohIm
  rfl

/-- Stacked coherence parameter vector $y \in \mathbb{R}^{N(N-1)}$ listing
$(c^{(R)}_{\ell r}, c^{(I)}_{\ell r})$ in lexicographical order over $\ell < r$. -/
def cohVec (ρ : Matrix (Fin N) (Fin N) ℂ) : Fin (N * (N - 1)) → ℝ :=
  fun j ↦
    let idx := (cohIdxEquiv N).symm j
    if idx.2 = 0 then cohRe ρ idx.1.1.1 idx.1.1.2 else cohIm ρ idx.1.1.1 idx.1.1.2

/-- Definitional expansion of `cohVec` at an encoded `CohIdx`. -/
@[simp, grind =]
theorem cohVec_cohIdxEquiv (ρ : Matrix (Fin N) (Fin N) ℂ) (p : UpperPair N) (t : Fin 2) :
    cohVec ρ (cohIdxEquiv N (p, t)) =
      if t = 0 then cohRe ρ p.1.1 p.1.2 else cohIm ρ p.1.1 p.1.2 := by
  simp [cohVec]

/-- Diagonal POVM coefficient $\alpha_{k\ell} = \mathrm{Re}\langle \ell \vert F_k \vert \ell
\rangle$. -/
def alphaCoeff (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ : Fin N) : ℝ :=
  (effectivePOVM Φ k ℓ ℓ).re

/-- Entrywise evaluation of `alphaCoeff`. -/
@[simp, grind =]
theorem alphaCoeff_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ : Fin N) :
    alphaCoeff Φ k ℓ = (effectivePOVM Φ k ℓ ℓ).re := by
  unfold alphaCoeff
  rfl

/-- Complex off-diagonal POVM coefficient $\beta_{k, \ell r} = \langle \ell \vert F_k \vert r
\rangle$. -/
def betaCoeff (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) : ℂ :=
  effectivePOVM Φ k ℓ r

/-- Entrywise evaluation of `betaCoeff`. -/
@[simp, grind =]
theorem betaCoeff_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    betaCoeff Φ k ℓ r = effectivePOVM Φ k ℓ r := by
  unfold betaCoeff
  rfl

/-- Real part $\beta^{(R)}_{k,\ell r} = \mathrm{Re}\langle \ell \vert F_k \vert r \rangle$. -/
def betaRe (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) : ℝ :=
  (effectivePOVM Φ k ℓ r).re

/-- Entrywise evaluation of `betaRe`. -/
@[simp, grind =]
theorem betaRe_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    betaRe Φ k ℓ r = (effectivePOVM Φ k ℓ r).re := by
  unfold betaRe
  rfl

/-- Imaginary part $\beta^{(I)}_{k,\ell r} = \mathrm{Im}\langle \ell \vert F_k \vert r \rangle$.
-/
def betaIm (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) : ℝ :=
  (effectivePOVM Φ k ℓ r).im

/-- Entrywise evaluation of `betaIm`. -/
@[simp, grind =]
theorem betaIm_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    betaIm Φ k ℓ r = (effectivePOVM Φ k ℓ r).im := by
  unfold betaIm
  rfl

/-- Classical assignment matrix $A \in \mathbb{R}^{N \times N}$ with $A_{k\ell} = \alpha_{k\ell}$.
-/
def assignmentMatrix (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k ℓ ↦ alphaCoeff Φ k ℓ

/-- Entrywise evaluation of `assignmentMatrix`. -/
@[simp, grind =]
theorem assignmentMatrix_apply
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) (k ℓ : Fin N) :
    assignmentMatrix Φ k ℓ = alphaCoeff Φ k ℓ := by
  unfold assignmentMatrix
  rfl

/-- Coherence-response matrix $C \in \mathbb{R}^{N \times N(N-1)}$ with row $k$ stacking
$(2\beta^{(R)}_{k,\ell r}, 2\beta^{(I)}_{k,\ell r})$ in lexicographical order over $\ell < r$.
-/
def coherenceMatrix (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin (N * (N - 1))) ℝ :=
  Matrix.of fun k j ↦
    let idx := (cohIdxEquiv N).symm j
    if idx.2 = 0 then 2 * betaRe Φ k idx.1.1.1 idx.1.1.2
    else 2 * betaIm Φ k idx.1.1.1 idx.1.1.2

/-- Entrywise evaluation of `coherenceMatrix` at an encoded `CohIdx`. -/
@[simp, grind =]
theorem coherenceMatrix_apply_cohIdxEquiv
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) (p : UpperPair N) (t : Fin 2) :
    coherenceMatrix Φ k (cohIdxEquiv N (p, t)) =
      if t = 0 then 2 * betaRe Φ k p.1.1 p.1.2 else 2 * betaIm Φ k p.1.1 p.1.2 := by
  simp [coherenceMatrix]

/-- Operator-valued kernel $K(s, t) = \Phi(\lvert s \rangle \langle t \rvert)$ representing the
action of the channel on computational-basis matrix units. -/
def opKernel (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (s t : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Φ (ketBra N s t)

/-- Definitional expansion of `opKernel`. -/
theorem opKernel_def (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (s t : Fin N) :
    opKernel Φ s t = Φ (ketBra N s t) := by
  unfold opKernel
  rfl

/-- Evaluation of `opKernel` at matrix entries. -/
@[simp, grind =]
theorem opKernel_apply (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (s t i j : Fin N) :
    opKernel Φ s t i j = Φ (ketBra N s t) i j := by
  unfold opKernel
  rfl

end CoreDefinitions

end Papers.arxiv_2512_13949
