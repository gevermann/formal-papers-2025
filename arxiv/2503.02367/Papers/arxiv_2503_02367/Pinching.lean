module

/- Source paper attribution (adapted work):
Title: Eigenvalue bounds for the quantum chromatic number of graph powers
Authors: Aida Abiad, Benjamin Jany
Source: arXiv:2503.02367 (v1), https://arxiv.org/abs/2503.02367
Copyright: Copyright (c) 2025 Aida Abiad, Benjamin Jany
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Basic

/-!
# Quantum Distance-`k` Colorings and Matrix Pinching Characterizations

This module formalizes Section 1 and Section 3 of `arXiv:2503.02367v1`
(Abiad and Jany) under standard Lean axioms on top of
`PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Basic`:

1. **Quantum distance-`k` colorings and $\chi_{kq}(G)$** (Section 1, Definition 1):
   projective-measurement definition (`SimpleGraph.IsQuantumDistColoring`), specialization at
   `k = 1` to ordinary quantum colorings (`SimpleGraph.IsQuantumColoring`), power-graph identity
   $\chi_{kq}(G) = \chi_q(G^k)$, and classical relaxation bound $\chi_{kq}(G) \le \chi_k(G)$.
2. **Matrix pinching and block-diagonal projectors** (Section 3, Definition 7):
   the pinching operation $\mathcal{C}_{\mathcal{P}}(X) = \sum_s P_s X P_s$ (`Matrix.pinching`)
   and the block-diagonal projector lift $P_s = \sum_{v \in V} e_v e_v^\dagger \otimes P_{v,s}$
   (`SimpleGraph.blockDiagProj`), forming a resolution of the identity by orthogonal projectors.
3. **Forward pinching theorem and diagonal-subtraction sharpness** (Section 3, Theorem 8):
   diagonal invariance $\mathcal{C}_{\mathcal{P}}(E \otimes I_d) = E \otimes I_d$,
   diagonal-subtracted power annihilation
   $\mathcal{C}_{\mathcal{P}}((A^\ell - \mathrm{diag}(A^\ell)) \otimes I_d) = 0$ and exact
   formula $\mathcal{C}_{\mathcal{P}}(A^\ell \otimes I_d) = \mathrm{diag}(A^\ell) \otimes I_d$
   for $\ell \le k$, polynomial extension
   $\mathcal{C}_{\mathcal{P}}((p(A) - \mathrm{diag}(p(A))) \otimes I_d) = 0$ for
   $\deg p \le k$, distance-`1` annihilation $\mathcal{C}_{\mathcal{P}}(A \otimes I_d) = 0$,
   and a counterexample on $K_2$ at $k = 2, \ell = 2$ showing that diagonal subtraction is
   necessary for $k \ge 2$.
4. **Converse pinching reconstruction** (Section 3, Theorem 9):
   reconstruction of a quantum distance-`k` `c`-coloring from a complete family of orthogonal
   projectors fixing diagonal matrices and pinching either $(A^\ell - \mathrm{diag}(A^\ell))
   \otimes I_d$ or literally $A^\ell \otimes I_d$ to `0` for all $1 \le \ell \le k$, together
   with the full characterization equivalence.
5. **Non-vacuity and sharpness witnesses**:
   explicit verification on `cycleGraph 4` ($\chi_{1q}(C_4) = 2 < 4 = \chi_{2q}(C_4)$) and $K_2$
   at $k = 2$.

## Main declarations

- **Section 1 (Quantum distance-`k` colorings and $\chi_{kq}$)**:
  `Papers.arxiv_2503_02367.isQuantumDistColoring_iff_distance`,
  `Papers.arxiv_2503_02367.isQuantumDistColoring_one_iff_quantumColoring`,
  `Papers.arxiv_2503_02367.isQuantumDistColoring_iff_graphPower`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_eq_quantumChromaticNumber_graphPower`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_one_eq_quantumChromaticNumber`,
  `Papers.arxiv_2503_02367.isQuantumDistColoring_of_distColoring`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.cast_quantumDistChromaticNumber_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_mono_of_le`.
- **Section 3 (Definition 7 & block-diagonal projectors)**:
  `Papers.arxiv_2503_02367.pinching_eq_sum`,
  `Papers.arxiv_2503_02367.blockDiagProj_eq_sum_single_kronecker`,
  `Papers.arxiv_2503_02367.isStarProjection_blockDiagProj`,
  `Papers.arxiv_2503_02367.sum_blockDiagProj_eq_one`.
- **Section 3 (Theorem 8 forward pinching & counterexample)**:
  `Papers.arxiv_2503_02367.pinching_diagonal_kronecker_one`,
  `Papers.arxiv_2503_02367.pinching_adjMatrix_pow_sub_diag_eq_zero`,
  `Papers.arxiv_2503_02367.pinching_adjMatrix_pow_kronecker_one`,
  `Papers.arxiv_2503_02367.pinching_aeval_adjMatrix_sub_diag_eq_zero`,
  `Papers.arxiv_2503_02367.pinching_aeval_adjMatrix_kronecker_one`,
  `Papers.arxiv_2503_02367.pinching_adjMatrix_kronecker_one_of_quantumColoring`,
  `Papers.arxiv_2503_02367.counterexample_pinching_adjMatrix_sq_ne_zero`.
- **Section 3 (Theorem 9 converse pinching reconstruction)**:
  `Papers.arxiv_2503_02367.exists_isQuantumDistColoring_of_pinching_sub_diag`,
  `Papers.arxiv_2503_02367.exists_isQuantumDistColoring_of_pinching_pow`,
  `Papers.arxiv_2503_02367.isQuantumDistColorable_iff_exists_pinching`.
- **Witnesses**:
  `Papers.arxiv_2503_02367.witness_cycleGraph_four`,
  `Papers.arxiv_2503_02367.witness_converse_pinching_top_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02367v1`):
- Abstract (L271) & Section 1 (L338–341):
  `Papers.arxiv_2503_02367.isQuantumDistColoring_of_distColoring`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.cast_quantumDistChromaticNumber_le_distChromaticNumber`.
- Definition 1 (`\label{def:quantumdistancechromaticnumber}`, L322–336):
  `Papers.arxiv_2503_02367.isQuantumDistColoring_iff_distance`,
  `Papers.arxiv_2503_02367.isQuantumDistColoring_one_iff_quantumColoring`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_one_eq_quantumChromaticNumber`.
- Power-graph equivalence (`\label{rmk:kqcoloringandpowergraph}`, L339–341 & L690):
  `Papers.arxiv_2503_02367.isQuantumDistColoring_iff_graphPower`,
  `Papers.arxiv_2503_02367.quantumDistChromaticNumber_eq_quantumChromaticNumber_graphPower`.
- Section 3 (`\label{sec:pinching}`, Definition 7, L444–448):
  `Papers.arxiv_2503_02367.pinching_eq_sum`.
- Theorem 8 (`\label{thm:coltopinch}`, L452–460) & polynomial pinching (L559):
  `Papers.arxiv_2503_02367.blockDiagProj_eq_sum_single_kronecker`,
  `Papers.arxiv_2503_02367.isStarProjection_blockDiagProj`,
  `Papers.arxiv_2503_02367.sum_blockDiagProj_eq_one`,
  `Papers.arxiv_2503_02367.pinching_diagonal_kronecker_one`,
  `Papers.arxiv_2503_02367.pinching_adjMatrix_pow_sub_diag_eq_zero`,
  `Papers.arxiv_2503_02367.pinching_adjMatrix_pow_kronecker_one`,
  `Papers.arxiv_2503_02367.pinching_aeval_adjMatrix_sub_diag_eq_zero`,
  `Papers.arxiv_2503_02367.pinching_aeval_adjMatrix_kronecker_one`,
  `Papers.arxiv_2503_02367.pinching_adjMatrix_kronecker_one_of_quantumColoring`,
  `Papers.arxiv_2503_02367.counterexample_pinching_adjMatrix_sq_ne_zero`.
- Theorem 9 (converse pinching reconstruction, L478–480):
  `Papers.arxiv_2503_02367.exists_isQuantumDistColoring_of_pinching_sub_diag`,
  `Papers.arxiv_2503_02367.exists_isQuantumDistColoring_of_pinching_pow`,
  `Papers.arxiv_2503_02367.isQuantumDistColorable_iff_exists_pinching`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3 Theorem 8, item 1:
pinching `A^ℓ ⊗ₖ 1` equals `diag(A^ℓ) ⊗ₖ 1` rather than `0` when `ℓ ≥ 2`, witnessed by
`Papers.arxiv_2503_02367.counterexample_pinching_adjMatrix_sq_ne_zero`).
-/

@[expose] public section

open scoped Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2503_02367

/-! ### 1. Quantum Distance-`k` Colorings and Chromatic Numbers -/

section QuantumDistColoring

variable {V : Type*}

/-- **Definition 1**: a collection of complex
`d × d` matrices `{P_{v,h} : v ∈ V, h ∈ Fin c}` (`d > 0`) forms a quantum `k`-distance
`c`-coloring of `G` if and only if each `P_{v,h}` is an orthogonal projection,
`∑ h, P_{v,h} = 1` for every vertex `v`, and `P_{v,h} * P_{w,h} = 0` for all distinct vertices
`v ≠ w` at extended distance `G.edist v w ≤ k` and every color `h`. -/
theorem isQuantumDistColoring_iff_distance {G : SimpleGraph V} {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumDistColoring k d c P ↔
      0 < d ∧ (∀ v h, IsStarProjection (P v h)) ∧ (∀ v, ∑ h : Fin c, P v h = 1) ∧
        ∀ v w h, v ≠ w → G.edist v w ≤ k → P v h * P w h = 0 :=
  SimpleGraph.isQuantumDistColoring_iff

/-- For `k = 1`, quantum `1`-distance `c`-colorings of `G` coincide with ordinary quantum
`c`-colorings `G.IsQuantumColoring d c P`. -/
theorem isQuantumDistColoring_one_iff_quantumColoring {G : SimpleGraph V} {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumDistColoring 1 d c P ↔ G.IsQuantumColoring d c P :=
  SimpleGraph.isQuantumDistColoring_one_iff

/-- Quantum `k`-distance `c`-colorings of `G` coincide with quantum `c`-colorings of the `k`-th
distance power `G.graphPower k`. -/
theorem isQuantumDistColoring_iff_graphPower (G : SimpleGraph V) (k d c : ℕ)
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) :
    G.IsQuantumDistColoring k d c P ↔ (G.graphPower k).IsQuantumColoring d c P :=
  Iff.rfl

/-- **Power-graph identity**: the quantum `k`-distance
chromatic number $\chi_{kq}(G)$ equals the quantum chromatic number $\chi_q(G^k)$ of the `k`-th
distance power `G.graphPower k`. -/
theorem quantumDistChromaticNumber_eq_quantumChromaticNumber_graphPower
    (G : SimpleGraph V) (k : ℕ) :
    G.quantumDistChromaticNumber k = (G.graphPower k).quantumChromaticNumber :=
  SimpleGraph.quantumDistChromaticNumber_def G k

/-- At `k = 1`, the quantum `1`-distance chromatic number equals the quantum chromatic number
$\chi_q(G)$. -/
theorem quantumDistChromaticNumber_one_eq_quantumChromaticNumber (G : SimpleGraph V) :
    G.quantumDistChromaticNumber 1 = G.quantumChromaticNumber :=
  SimpleGraph.quantumDistChromaticNumber_one G

/-- Every classical `k`-distance `c`-coloring `(G.graphPower k).Coloring (Fin c)` induces a
`1`-dimensional quantum `k`-distance `c`-coloring of `G`. -/
theorem isQuantumDistColoring_of_distColoring {G : SimpleGraph V} {k c : ℕ}
    (C : (G.graphPower k).Coloring (Fin c)) :
    G.IsQuantumDistColoring k 1 c (fun v h ↦ if C v = h then 1 else 0) :=
  SimpleGraph.IsQuantumDistColoring.of_coloring C

/-- **Classical upper bound**: for any finite simple graph `G`, the quantum `k`-distance chromatic
number satisfies $\chi_{kq}(G) \le \chi_k(G)$ in `ℕ`. -/
theorem quantumDistChromaticNumber_le_distChromaticNumber (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.quantumDistChromaticNumber k ≤ (G.graphPower k).chromaticNumber.toNat :=
  G.quantumDistChromaticNumber_le_distChromaticNumber k

/-- **Classical upper bound in `ℕ∞`**: for any finite simple graph `G`,
`(G.quantumDistChromaticNumber k : ℕ∞) ≤ (G.graphPower k).chromaticNumber`. -/
theorem cast_quantumDistChromaticNumber_le_distChromaticNumber (G : SimpleGraph V) [Finite V]
    (k : ℕ) :
    (G.quantumDistChromaticNumber k : ℕ∞) ≤ (G.graphPower k).chromaticNumber :=
  G.cast_quantumDistChromaticNumber_le_chromaticNumber k

/-- Monotonicity of $\chi_{kq}(G)$ in the distance threshold `k`: if `k₁ ≤ k₂`, then
`G.quantumDistChromaticNumber k₁ ≤ G.quantumDistChromaticNumber k₂`. -/
theorem quantumDistChromaticNumber_mono_of_le (G : SimpleGraph V) [Finite V] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    G.quantumDistChromaticNumber k₁ ≤ G.quantumDistChromaticNumber k₂ :=
  G.quantumDistChromaticNumber_mono hk

end QuantumDistColoring

/-! ### 2. Matrix Pinching and Block-Diagonal Projectors -/

section BlockDiagPinching

variable {V : Type*}

/-- **Definition 7 (Pinching)**: the pinching of `X` by a finite family `P : ι → Matrix n n ℂ` is
$\mathcal{C}_{\mathcal{P}}(X) := \sum_{s} P_s X P_s$. -/
theorem pinching_eq_sum {n ι : Type*} [Fintype n] [Fintype ι]
    (P : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    Matrix.pinching P X = ∑ s : ι, P s * X * P s :=
  Matrix.pinching_def P X

/-- Kronecker expansion of the block-diagonal projector
$P_s = \sum_{v \in V} e_v e_v^\dagger \otimes P_{v,s}$ from Theorem 8. -/
theorem blockDiagProj_eq_sum_single_kronecker [Fintype V] [DecidableEq V] {d c : ℕ}
    (P : V → Fin c → Matrix (Fin d) (Fin d) ℂ) (s : Fin c) :
    SimpleGraph.blockDiagProj P s = ∑ v : V, Matrix.single v v (1 : ℂ) ⊗ₖ P v s :=
  SimpleGraph.blockDiagProj_eq_sum_single_kronecker P s

/-- Each block-diagonal matrix `SimpleGraph.blockDiagProj P s` attached to a quantum
`k`-distance `c`-coloring is an orthogonal projection. -/
theorem isStarProjection_blockDiagProj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) (s : Fin c) :
    IsStarProjection (SimpleGraph.blockDiagProj P s) :=
  hP.isStarProjection_blockDiagProj s

/-- **Theorem 8 (`\label{thm:coltopinch}`, resolution of the identity)**: the block-diagonal
orthogonal projectors `SimpleGraph.blockDiagProj P s` sum to the identity matrix on `V × Fin d`. -/
theorem sum_blockDiagProj_eq_one [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) :
    ∑ s : Fin c, SimpleGraph.blockDiagProj P s = 1 :=
  hP.sum_blockDiagProj_eq_one

end BlockDiagPinching

/-! ### 3. Forward Pinching Theorem and Necessity of Diagonal Subtraction -/

section ForwardPinching

variable {V : Type*}

/-- **Theorem 8 (`\label{thm:coltopinch}`, item 2)**: for any diagonal matrix `E = diagonal f`,
the block-diagonal pinching fixes `E ⊗ₖ 1`:
`Matrix.pinching (blockDiagProj P) (diagonal f ⊗ₖ 1) = diagonal f ⊗ₖ 1`. -/
theorem pinching_diagonal_kronecker_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) (f : V → ℂ) :
    Matrix.pinching (SimpleGraph.blockDiagProj P)
      (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) :=
  hP.pinching_diagonal_kronecker_one f

/-- **Theorem 8 (`\label{thm:coltopinch}`, item 1 — diagonal-subtracted form)**: for any quantum
`k`-distance coloring `P` and every `ℓ ≤ k`, the block-diagonal pinching annihilates
`(A^ℓ - diag(A^ℓ)) ⊗ₖ 1`. -/
theorem pinching_adjMatrix_pow_sub_diag_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P)
    {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    Matrix.pinching (SimpleGraph.blockDiagProj P)
      ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 :=
  hP.pinching_adjMatrix_pow_sub_diag_eq_zero hℓ

/-- **Theorem 8 (`\label{thm:coltopinch}`, exact action on `A^ℓ ⊗ₖ 1`)**: for any quantum
`k`-distance coloring `P` and every `ℓ ≤ k`, pinching `A^ℓ ⊗ₖ 1` projects onto its diagonal block
`diag(A^ℓ) ⊗ₖ 1`. -/
theorem pinching_adjMatrix_pow_kronecker_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P)
    {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    Matrix.pinching (SimpleGraph.blockDiagProj P)
      ((G.adjMatrix ℂ ^ ℓ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hsplit : (G.adjMatrix ℂ ^ ℓ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
      (G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ) +
      Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← Matrix.add_kronecker, sub_add_cancel]
  rw [hsplit, Matrix.pinching_add, pinching_adjMatrix_pow_sub_diag_eq_zero hP hℓ, zero_add,
    pinching_diagonal_kronecker_one hP]

/-- **Polynomial forward pinching theorem**: for any polynomial `p` of degree at most `k` over a
commutative semiring `R` with `[Algebra R ℂ]`, the block-diagonal pinching of a quantum
`k`-distance coloring `P` annihilates `(p(A) - diag(p(A))) ⊗ₖ 1`. -/
theorem pinching_aeval_adjMatrix_sub_diag_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P)
    {R : Type*} [CommSemiring R] [Algebra R ℂ] {p : R[X]} (hp : p.natDegree ≤ k) :
    Matrix.pinching (SimpleGraph.blockDiagProj P)
      ((Polynomial.aeval (G.adjMatrix ℂ) p -
        Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 :=
  hP.pinching_aeval_adjMatrix_sub_diag_eq_zero hp

/-- **Exact polynomial pinching action**: for any polynomial `p` of degree at most `k`, pinching
`p(A) ⊗ₖ 1` equals `diag(p(A)) ⊗ₖ 1`. -/
theorem pinching_aeval_adjMatrix_kronecker_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P)
    {R : Type*} [CommSemiring R] [Algebra R ℂ] {p : R[X]} (hp : p.natDegree ≤ k) :
    Matrix.pinching (SimpleGraph.blockDiagProj P)
      ((Polynomial.aeval (G.adjMatrix ℂ) p) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hsplit : (Polynomial.aeval (G.adjMatrix ℂ) p) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
      (Polynomial.aeval (G.adjMatrix ℂ) p -
        Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ) +
      Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← Matrix.add_kronecker, sub_add_cancel]
  rw [hsplit, Matrix.pinching_add, pinching_aeval_adjMatrix_sub_diag_eq_zero hP hp, zero_add,
    pinching_diagonal_kronecker_one hP]

/-- **Distance-`1` forward pinching corollary**: when `k = 1`, `diag(A) = 0`, so the
block-diagonal pinching of an ordinary quantum coloring `P` literally annihilates `A ⊗ₖ 1`. -/
theorem pinching_adjMatrix_kronecker_one_of_quantumColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d c : ℕ}
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumColoring d c P) :
    Matrix.pinching (SimpleGraph.blockDiagProj P)
      (G.adjMatrix ℂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 :=
  hP.pinching_adjMatrix_kronecker_one

/-- **Necessity of diagonal subtraction for `k ≥ 2`**: on the complete graph `K_2` (`⊤` on `Fin 2`)
at `k = 2, ℓ = 2`, there exists a `(2, 1, 2)`-quantum distance-`2` coloring whose block-diagonal
pinching of `(A^2) ⊗ₖ 1` is nonzero (since `(A^2)_00 = 1 ≠ 0`). -/
theorem counterexample_pinching_adjMatrix_sq_ne_zero :
    ∃ (d c : ℕ) (P : Fin 2 → Fin c → Matrix (Fin d) (Fin d) ℂ),
      (⊤ : SimpleGraph (Fin 2)).IsQuantumDistColoring 2 d c P ∧
        Matrix.pinching (SimpleGraph.blockDiagProj P)
          (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ ^ 2) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℂ)) ≠ 0 :=
  SimpleGraph.exists_quantumDistColoring_two_top_fin_two_pinching_adjMatrix_sq_ne_zero

end ForwardPinching

/-! ### 4. Converse Pinching Reconstruction (Theorem 9) -/

section ConversePinching

variable {V : Type*}

/-- **Theorem 9 (Converse pinching reconstruction — diagonal-subtracted form)**: if a complete
family `Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ` (`d > 0`) of orthogonal projections fixes
every `diagonal f ⊗ₖ 1` under pinching and annihilates `(A^ℓ - diag(A^ℓ)) ⊗ₖ 1` for all
`1 ≤ ℓ ≤ k`, then `G` admits a quantum `k`-distance `c`-coloring in dimension `d`. -/
theorem exists_isQuantumDistColoring_of_pinching_sub_diag [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ} (hd : 0 < d)
    {Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ}
    (hQ : ∀ s, IsStarProjection (Q s)) (hsum : ∑ s : Fin c, Q s = 1)
    (hdiag : ∀ f : V → ℂ,
      Matrix.pinching Q (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
        Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    (hpinch : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k →
      Matrix.pinching Q
        ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℂ)) = 0) :
    ∃ P : V → Fin c → Matrix (Fin d) (Fin d) ℂ, G.IsQuantumDistColoring k d c P :=
  SimpleGraph.exists_isQuantumDistColoring_of_pinching_adjMatrix_pow hd hQ hsum hdiag hpinch

/-- **Theorem 9 (Converse pinching reconstruction — literal zero-pinching form)**: if a complete
family `Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ` (`d > 0`) of orthogonal projections fixes
every `diagonal f ⊗ₖ 1` under pinching and annihilates `A^ℓ ⊗ₖ 1` for all `1 ≤ ℓ ≤ k`, then
`G` admits a quantum `k`-distance `c`-coloring in dimension `d`. -/
theorem exists_isQuantumDistColoring_of_pinching_pow [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ} (hd : 0 < d)
    {Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ}
    (hQ : ∀ s, IsStarProjection (Q s)) (hsum : ∑ s : Fin c, Q s = 1)
    (hdiag : ∀ f : V → ℂ,
      Matrix.pinching Q (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
        Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    (hpinch : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k →
      Matrix.pinching Q
        ((G.adjMatrix ℂ ^ ℓ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0) :
    ∃ P : V → Fin c → Matrix (Fin d) (Fin d) ℂ, G.IsQuantumDistColoring k d c P := by
  let M : Matrix V V ℂ := ∑ ℓ ∈ Finset.Icc 1 k, G.adjMatrix ℂ ^ ℓ
  have hM_pinch : Matrix.pinching Q (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
    have hM_kron : M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
        ∑ ℓ ∈ Finset.Icc 1 k, ((G.adjMatrix ℂ ^ ℓ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      dsimp [M]
      induction Finset.Icc 1 k using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Matrix.add_kronecker, ih, Finset.sum_insert ha]
    rw [hM_kron, Matrix.pinching_sum]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    exact hpinch ℓ hℓ.1 hℓ.2
  refine SimpleGraph.exists_isQuantumDistColoring_of_pinching hd hQ hsum hdiag (M := M)
    (fun u v huv hed ↦ ?_) hM_pinch
  have hreach : G.Reachable u v :=
    SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
  have hdist_pos : 1 ≤ G.dist u v := hreach.pos_dist_of_ne huv
  have hdist_le : G.dist u v ≤ k := by
    rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach)] at hed
    exact Nat.cast_le.mp hed
  have hdist_mem : G.dist u v ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hdist_pos, hdist_le⟩
  have hM_val : M u v =
      ((∑ ℓ ∈ Finset.Icc 1 k, (G.finsetWalkLength ℓ u v).card : ℕ) : ℂ) := by
    simp only [M, Matrix.sum_apply, G.adjMatrix_pow_apply_eq_card_walk (α := ℂ),
      SimpleGraph.card_set_walk_length_eq, Nat.cast_sum]
  rw [hM_val, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have hw_mem : w ∈ G.finsetWalkLength (G.dist u v) u v :=
    SimpleGraph.mem_finsetWalkLength_iff.mpr hw
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨w, hw_mem⟩)
    (Finset.single_le_sum (f := fun ℓ ↦ (G.finsetWalkLength ℓ u v).card)
      (fun _ _ ↦ Nat.zero_le _) hdist_mem)

/-- **Combined pinching characterization of quantum `k`-distance `c`-colorability**:
`G.IsQuantumDistColorable k c` holds if and only if there exist `d > 0` and a complete family of
orthogonal projections `Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ` fixing diagonal matrices
under pinching and annihilating `(A^ℓ - diag(A^ℓ)) ⊗ₖ 1` for all `1 ≤ ℓ ≤ k`. -/
theorem isQuantumDistColorable_iff_exists_pinching [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k c : ℕ) :
    G.IsQuantumDistColorable k c ↔
      ∃ (d : ℕ) (Q : Fin c → Matrix (V × Fin d) (V × Fin d) ℂ),
        0 < d ∧ (∀ s, IsStarProjection (Q s)) ∧ ∑ s : Fin c, Q s = 1 ∧
          (∀ f : V → ℂ,
            Matrix.pinching Q (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
              Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
          ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k →
            Matrix.pinching Q
              ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
                (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
  constructor
  · rintro ⟨d, P, hP⟩
    exact ⟨d, SimpleGraph.blockDiagProj P, (isQuantumDistColoring_iff_distance.mp hP).1,
      fun s ↦ isStarProjection_blockDiagProj hP s, sum_blockDiagProj_eq_one hP,
      fun f ↦ pinching_diagonal_kronecker_one hP f,
      fun ℓ _ hℓ ↦ pinching_adjMatrix_pow_sub_diag_eq_zero hP hℓ⟩
  · rintro ⟨d, Q, hd, hQ, hsum, hdiag, hpinch⟩
    obtain ⟨P, hP⟩ := exists_isQuantumDistColoring_of_pinching_sub_diag hd hQ hsum hdiag hpinch
    exact ⟨d, P, hP⟩

end ConversePinching

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete witness on `cycleGraph 4`**: $\chi_{1q}(C_4) = \chi_q(C_4) = 2$ and
$\chi_{2q}(C_4) = 4$, witnessing strict monotonicity in `k` and joint satisfiability of the
forward pinching identities. -/
theorem witness_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).quantumDistChromaticNumber 1 = 2 ∧
      (SimpleGraph.cycleGraph 4).quantumDistChromaticNumber 2 = 4 :=
  ⟨(quantumDistChromaticNumber_one_eq_quantumChromaticNumber _).trans
      SimpleGraph.quantumChromaticNumber_cycleGraph_four,
    SimpleGraph.quantumDistChromaticNumber_cycleGraph_four_two⟩

/-- **Joint non-vacuity witness for Theorem 9 on `K_2` at `k = 2`**: the block-diagonal
projection family `Q` of a `(2, 1, 2)`-quantum distance-`2` coloring of `K_2` satisfies every
hypothesis of `exists_isQuantumDistColoring_of_pinching_sub_diag` while
`pinching Q (A^2 ⊗ₖ 1) ≠ 0`. -/
theorem witness_converse_pinching_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    ∃ (d c : ℕ) (Q : Fin c → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ),
      0 < d ∧ (∀ s, IsStarProjection (Q s)) ∧ ∑ s : Fin c, Q s = 1 ∧
        (∀ f : Fin 2 → ℂ,
          Matrix.pinching Q (Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
            Matrix.diagonal f ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 →
          Matrix.pinching Q
            ((G.adjMatrix ℂ ^ ℓ - Matrix.diagonal (G.adjMatrix ℂ ^ ℓ).diag) ⊗ₖ
              (1 : Matrix (Fin d) (Fin d) ℂ)) = 0) ∧
        Matrix.pinching Q ((G.adjMatrix ℂ ^ 2) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ≠ 0 := by
  intro G
  obtain ⟨d, c, P, hP, hne⟩ := counterexample_pinching_adjMatrix_sq_ne_zero
  exact ⟨d, c, SimpleGraph.blockDiagProj P, (isQuantumDistColoring_iff_distance.mp hP).1,
    fun s ↦ isStarProjection_blockDiagProj hP s, sum_blockDiagProj_eq_one hP,
    fun f ↦ pinching_diagonal_kronecker_one hP f,
    fun ℓ _ hℓ ↦ pinching_adjMatrix_pow_sub_diag_eq_zero hP hℓ, hne⟩

end Witnesses

end Papers.arxiv_2503_02367
