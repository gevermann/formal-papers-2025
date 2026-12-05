module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor A. Byzov, Igor A. Pushkarev,
   "Explicit construction of infinite families of strongly regular digraphs with parameters
   $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$", arXiv:2509.25425,
   https://arxiv.org/abs/2509.25425, DOI: https://doi.org/10.17223/20710410/69/7. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Duval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Directed Strongly Regular Graph Bridge

Foundational combinatorial and matrix-theoretic bridge for directed strongly regular graphs
(DSRGs) with parameters $(v, k, t, \lambda, \mu)$, connecting the directed two-walk definition,
the quadratic adjacency-matrix formulation, zero-diagonal $\{0, 1\}$-matrix reconstruction, and
Duval's inequality $t > \lambda$ in the $\mu = t$ regime:

1. **Combinatorial two-walk characterization**: defines `directedTwoWalkCount` counting
   intermediate vertices $z$ with $x \to z \to y$ and establishes
   `isDSRGWith_iff_directedTwoPaths`.
2. **Matrix characterization and reconstruction**: defines `IsDSRGMatrix` for a matrix
   $A \in \mathrm{Mat}_{V \times V}(R)$ satisfying $|V| = v$,
   $A^2 = t I_v + \lambda A + \mu (J_v - I_v - A)$, and $A J_v = J_v A = k J_v$; proves
   `isDSRGMatrix_adjMatrix_iff` for loopless digraphs over characteristic-zero rings; and
   constructs `digraphOfAdjMatrix` recovering a `(v, k, t, \lambda, \mu)`-DSRG from any
   zero-diagonal $\{0, 1\}$-matrix satisfying `IsDSRGMatrix` (`isDSRGWith_digraphOfAdjMatrix`).
3. **The $\mu = t$ regime**: proves `t_gt_lambda_of_isDSRGWith` ($\lambda < t$ whenever
   $D$ is a nonempty $(v, k, t, \lambda, t)$-DSRG with $k > 0$) via Duval's integer eigenvalue
   theorem, together with the simplified matrix equation $A^2 + (t - \lambda)A = t J_v$
   (`isDSRGMatrix_mu_eq_t_iff`).
4. **Witnesses**: concrete proper DSRG witness `Digraph.dsrgSix.looplessCompl` with parameters
   $(6, 3, 2, 1, 2)$ (`t_gt_lambda_dsrgSix_looplessCompl`) and a $k = 0$ sharpness witness
   showing positivity of $k$ is necessary for $\lambda < t$
   (`exists_isDSRGWith_t_le_lambda_of_k_eq_zero`).

## Main declarations

- `Papers.arxiv_2509_25425.directedTwoWalkCount`,
  `Papers.arxiv_2509_25425.directedTwoWalkCount_def`,
  `Papers.arxiv_2509_25425.directedTwoWalkCount_eq_ncard`,
  `Papers.arxiv_2509_25425.isDSRGWith_iff_directedTwoPaths`
- `Papers.arxiv_2509_25425.IsDSRGMatrix`,
  `Papers.arxiv_2509_25425.isDSRGMatrix_def`,
  `Papers.arxiv_2509_25425.isDSRGMatrix_iff`,
  `Papers.arxiv_2509_25425.isDSRGMatrix_adjMatrix_iff`
- `Papers.arxiv_2509_25425.digraphOfAdjMatrix`,
  `Papers.arxiv_2509_25425.digraphOfAdjMatrix_def`,
  `Papers.arxiv_2509_25425.digraphOfAdjMatrix_adj`,
  `Papers.arxiv_2509_25425.isLoopless_digraphOfAdjMatrix`,
  `Papers.arxiv_2509_25425.adjMatrix_digraphOfAdjMatrix`,
  `Papers.arxiv_2509_25425.isDSRGWith_digraphOfAdjMatrix`
- `Papers.arxiv_2509_25425.t_gt_lambda_of_isDSRGWith`,
  `Papers.arxiv_2509_25425.isDSRGMatrix_mu_eq_t_iff`
- `Papers.arxiv_2509_25425.t_gt_lambda_dsrgSix_looplessCompl`,
  `Papers.arxiv_2509_25425.exists_isDSRGWith_t_le_lambda_of_k_eq_zero`

## Source correspondence

- Adapted from `arXiv:2509.25425` (Byzov and Pushkarev, *Explicit construction of infinite
  families of strongly regular digraphs with parameters
  $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$*):
  - Combinatorial and matrix definitions of $\mathrm{dsrg}(v, k, t, \lambda, \mu)$:
    `directedTwoWalkCount`, `isDSRGWith_iff_directedTwoPaths`, `IsDSRGMatrix`,
    `isDSRGMatrix_adjMatrix_iff`, `digraphOfAdjMatrix`, `isDSRGWith_digraphOfAdjMatrix`.
  - Necessary condition $t > \lambda$ and matrix equation $A^2 + (t - \lambda)A = t J_v$ for
    $\mathrm{dsrg}(v, k, t, \lambda, t)$: `t_gt_lambda_of_isDSRGWith`,
    `isDSRGMatrix_mu_eq_t_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open AssociationScheme
open scoped Matrix

namespace Digraph
export PaperLib.Digraph (IsDSRGWith IsProperDSRGWith looplessCompl dsrgSix
  isProperDSRGWith_looplessCompl_dsrgSix isDSRGWith_bot)
end Digraph

namespace Papers.arxiv_2509_25425

/-! ### 1. Combinatorial Two-Walk Characterization -/

/-- The number of directed `2`-walks `(x, z, y)` from `x` to `y` in a digraph `D`, counting
intermediate vertices `z` with `D.Adj x z ∧ D.Adj z y`. -/
noncomputable def directedTwoWalkCount {V : Type*} (D : Digraph V) (x y : V) : ℕ :=
  Set.ncard {z : V | D.Adj x z ∧ D.Adj z y}

/-- Definitional unfolding of `directedTwoWalkCount`. -/
lemma directedTwoWalkCount_def {V : Type*} (D : Digraph V) (x y : V) :
    directedTwoWalkCount D x y = Set.ncard {z : V | D.Adj x z ∧ D.Adj z y} := rfl

/-- The directed `2`-walk count from `x` to `y` equals the cardinality of the intersection of the
out-neighborhood of `x` and the in-neighborhood of `y`. -/
theorem directedTwoWalkCount_eq_ncard {V : Type*} (D : Digraph V) (x y : V) :
    directedTwoWalkCount D x y = (D.outNeighborSet x ∩ D.inNeighborSet y).ncard := rfl

/-- Combinatorial two-walk characterization of `Digraph.IsDSRGWith`: a finite digraph `D` is a
`(v, k, t, lam, μ)`-DSRG if and only if `Fintype.card V = v`, `D` is loopless and `k`-regular,
and the number of directed `2`-walks from `x` to `y` is `t` when `x = y`, `lam` when `D.Adj x y`,
and `μ` when `x ≠ y` and `¬ D.Adj x y`. -/
theorem isDSRGWith_iff_directedTwoPaths {V : Type*} [Fintype V] {D : Digraph V}
    {v k t lam μ : ℕ} :
    D.IsDSRGWith v k t lam μ ↔
      Fintype.card V = v ∧ D.IsLoopless ∧ D.IsRegularOfDegree k ∧
        (∀ x, directedTwoWalkCount D x x = t) ∧
        (∀ x y, D.Adj x y → directedTwoWalkCount D x y = lam) ∧
        (∀ x y, x ≠ y → ¬ D.Adj x y → directedTwoWalkCount D x y = μ) := by
  rw [PaperLib.Digraph.isDSRGWith_def]
  refine ⟨fun ⟨hcard, hloop, hreg, ht, hlam, hμ⟩ ↦
      ⟨hcard, hloop, hreg,
        fun x ↦ (directedTwoWalkCount_eq_ncard D x x).trans (ht x),
        fun x y hadj ↦ (directedTwoWalkCount_eq_ncard D x y).trans
          (hlam x y (hloop.ne_of_adj hadj) hadj),
        fun x y hne hna ↦ (directedTwoWalkCount_eq_ncard D x y).trans (hμ x y hne hna)⟩,
    fun ⟨hcard, hloop, hreg, ht, hlam, hμ⟩ ↦
      ⟨hcard, hloop, hreg,
        fun x ↦ (directedTwoWalkCount_eq_ncard D x x).symm.trans (ht x),
        fun x y _ hadj ↦ (directedTwoWalkCount_eq_ncard D x y).symm.trans (hlam x y hadj),
        fun x y hne hna ↦ (directedTwoWalkCount_eq_ncard D x y).symm.trans (hμ x y hne hna)⟩⟩

/-! ### 2. Matrix Equations and Digraph Reconstruction -/

/-- Matrix characterization predicate for a `(v, k, t, lam, μ)`-DSRG over a ring `R`:
`Fintype.card V = v`, `A * A = t • 1 + lam • A + μ • (J - 1 - A)`, `A * J = k • J`, and
`J * A = k • J`. -/
def IsDSRGMatrix {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (A : Matrix V V R) (v k t lam μ : ℕ) : Prop :=
  Fintype.card V = v ∧
    A * A = (t : R) • 1 + (lam : R) • A +
      (μ : R) • (AssociationScheme.allOnes V R - 1 - A) ∧
    A * AssociationScheme.allOnes V R = (k : R) • AssociationScheme.allOnes V R ∧
    AssociationScheme.allOnes V R * A = (k : R) • AssociationScheme.allOnes V R

/-- Definitional unfolding of `IsDSRGMatrix`. -/
lemma isDSRGMatrix_def {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (A : Matrix V V R) (v k t lam μ : ℕ) :
    IsDSRGMatrix A v k t lam μ =
      (Fintype.card V = v ∧
        A * A = (t : R) • 1 + (lam : R) • A +
          (μ : R) • (AssociationScheme.allOnes V R - 1 - A) ∧
        A * AssociationScheme.allOnes V R = (k : R) • AssociationScheme.allOnes V R ∧
        AssociationScheme.allOnes V R * A = (k : R) • AssociationScheme.allOnes V R) := rfl

/-- Characterization of `IsDSRGMatrix A v k t lam μ`. -/
@[grind =] theorem isDSRGMatrix_iff {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    {A : Matrix V V R} {v k t lam μ : ℕ} :
    IsDSRGMatrix A v k t lam μ ↔
      Fintype.card V = v ∧
        A * A = (t : R) • 1 + (lam : R) • A +
          (μ : R) • (AssociationScheme.allOnes V R - 1 - A) ∧
        A * AssociationScheme.allOnes V R = (k : R) • AssociationScheme.allOnes V R ∧
        AssociationScheme.allOnes V R * A = (k : R) • AssociationScheme.allOnes V R := .rfl

/-- Over any characteristic-zero ring `R`, a loopless digraph `D` on `v` vertices is a
`(v, k, t, lam, μ)`-DSRG if and only if `IsDSRGMatrix (D.adjMatrix R) v k t lam μ`. -/
theorem isDSRGMatrix_adjMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {v k t lam μ : ℕ} (hcard : Fintype.card V = v) (hloop : D.IsLoopless) (R : Type*)
    [Ring R] [CharZero R] :
    D.IsDSRGWith v k t lam μ ↔ IsDSRGMatrix (D.adjMatrix R) v k t lam μ := by
  rw [PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq_ring hcard hloop R, isDSRGMatrix_iff]
  exact ⟨fun ⟨hAJ, hJA, hsq⟩ ↦ ⟨hcard, hsq, hAJ, hJA⟩,
    fun ⟨_, hsq, hAJ, hJA⟩ ↦ ⟨hAJ, hJA, hsq⟩⟩

/-- Construct a digraph on `V` from a matrix `A : Matrix V V R` by placing an arc `(u, v)`
whenever `A u v = 1`. -/
def digraphOfAdjMatrix {V R : Type*} [One R] (A : Matrix V V R) : Digraph V where
  Adj u v := A u v = 1

/-- Definitional unfolding of `digraphOfAdjMatrix`. -/
lemma digraphOfAdjMatrix_def {V R : Type*} [One R] (A : Matrix V V R) :
    digraphOfAdjMatrix A = ⟨fun u v ↦ A u v = 1⟩ := rfl

/-- Adjacency characterization for `digraphOfAdjMatrix`. -/
@[simp, grind =] theorem digraphOfAdjMatrix_adj {V R : Type*} [One R] (A : Matrix V V R)
    (u v : V) : (digraphOfAdjMatrix A).Adj u v ↔ A u v = 1 := .rfl

/-- If `A` has zero diagonal and `0 ≠ 1` in `R`, then `digraphOfAdjMatrix A` is loopless. -/
theorem isLoopless_digraphOfAdjMatrix {V R : Type*} [Zero R] [One R] {A : Matrix V V R}
    (hdiag : ∀ x, A x x = 0) (h01 : (0 : R) ≠ 1) : (digraphOfAdjMatrix A).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun x hx ↦ h01 ((hdiag x).symm.trans hx)

/-- If `A` is a `{0, 1}`-matrix over a type with `0 ≠ 1`, then the adjacency matrix of
`digraphOfAdjMatrix A` equals `A`. -/
theorem adjMatrix_digraphOfAdjMatrix {V R : Type*} [Zero R] [One R] {A : Matrix V V R}
    (hzo : AssociationScheme.IsZeroOneMatrix A) (h01 : (0 : R) ≠ 1) :
    (digraphOfAdjMatrix A).adjMatrix R = A := by
  ext u v
  rcases hzo u v with h0 | h1
  · have hna : ¬ (digraphOfAdjMatrix A).Adj u v := fun h ↦ h01 (h0.symm.trans h)
    rw [Digraph.adjMatrix_apply_of_not_adj hna, h0]
  · have ha : (digraphOfAdjMatrix A).Adj u v := h1
    rw [Digraph.adjMatrix_apply_of_adj ha, h1]

/-- Any zero-diagonal `{0, 1}`-matrix `A` over a characteristic-zero ring `R` satisfying
`IsDSRGMatrix A v k t lam μ` defines a `(v, k, t, lam, μ)`-DSRG `digraphOfAdjMatrix A`. -/
theorem isDSRGWith_digraphOfAdjMatrix {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    [CharZero R] {A : Matrix V V R} {v k t lam μ : ℕ} (hcard : Fintype.card V = v)
    (hzo : AssociationScheme.IsZeroOneMatrix A) (hdiag : ∀ x, A x x = 0)
    (hmat : IsDSRGMatrix A v k t lam μ) :
    (digraphOfAdjMatrix A).IsDSRGWith v k t lam μ := by
  have h01 : (0 : R) ≠ 1 := zero_ne_one
  have hloop := isLoopless_digraphOfAdjMatrix hdiag h01
  rw [isDSRGMatrix_adjMatrix_iff hcard hloop R, adjMatrix_digraphOfAdjMatrix hzo h01]
  exact hmat

/-! ### 3. The `μ = t` Regime and Duval's Inequality `t > λ` -/

/-- In any nonempty `(v, k, t, lam, t)`-DSRG with `0 < k`, we have `lam < t`. -/
theorem t_gt_lambda_of_isDSRGWith {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    {v k t lam : ℕ} (h : D.IsDSRGWith v k t lam t) (hk : 0 < k) : lam < t := by
  rcases eq_or_lt_of_le h.t_le_k with rfl | htk
  · exact h.l_lt_k hk
  · have ht_pos : 0 < t := by
      by_contra ht0
      have ht_eq0 : t = 0 := Nat.eq_zero_of_not_pos ht0
      rw [ht_eq0] at h htk
      exact htk.ne (h.eq_of_mu_eq_zero hk rfl).1
    have hprop : D.IsProperDSRGWith v k t lam t := ⟨h, ht_pos, htk⟩
    classical
    obtain ⟨ρ, σ, mρ, mσ, hσρ, hsum, hprod, _, hmρ, _, htr, _⟩ :=
      hprop.exists_int_eigenvalues
    rw [sub_self, mul_eq_zero] at hprod
    rcases hprod with hρ | hσ
    · rw [hρ] at hsum hσρ
      omega
    · rw [hσ] at hσρ htr
      have hpos : (0 : ℤ) < (mρ : ℤ) * ρ := mul_pos (Nat.cast_pos.mpr hmρ) hσρ
      omega

/-- Simplified matrix characterization when `μ = t`: `IsDSRGMatrix A v k t lam t` holds if and
only if `Fintype.card V = v`, `A * A + (t - lam) • A = t • J`, `A * J = k • J`, and
`J * A = k • J`. -/
theorem isDSRGMatrix_mu_eq_t_iff {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    {A : Matrix V V R} {v k t lam : ℕ} :
    IsDSRGMatrix A v k t lam t ↔
      Fintype.card V = v ∧
        A * A + ((t : R) - (lam : R)) • A = (t : R) • AssociationScheme.allOnes V R ∧
        A * AssociationScheme.allOnes V R = (k : R) • AssociationScheme.allOnes V R ∧
        AssociationScheme.allOnes V R * A = (k : R) • AssociationScheme.allOnes V R := by
  rw [isDSRGMatrix_iff]
  have hrhs : (t : R) • (1 : Matrix V V R) + (lam : R) • A +
      (t : R) • (AssociationScheme.allOnes V R - 1 - A) =
      (t : R) • AssociationScheme.allOnes V R - ((t : R) - (lam : R)) • A := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]
    noncomm_ring
  rw [hrhs, eq_sub_iff_add_eq]

/-! ### 4. Concrete and Sharpness Witnesses -/

/-- Concrete witness for `t > λ` in the `μ = t` regime: `Digraph.dsrgSix.looplessCompl` is a
proper `(6, 3, 2, 1, 2)`-DSRG with `2 > 1`. -/
theorem t_gt_lambda_dsrgSix_looplessCompl :
    Digraph.dsrgSix.looplessCompl.IsProperDSRGWith 6 3 2 1 2 ∧ (2 : ℕ) > 1 :=
  ⟨Digraph.isProperDSRGWith_looplessCompl_dsrgSix,
    t_gt_lambda_of_isDSRGWith Digraph.isProperDSRGWith_looplessCompl_dsrgSix.isDSRGWith
      (by decide)⟩

/-- Sharpness witness for the `0 < k` hypothesis of `t_gt_lambda_of_isDSRGWith`: the empty
digraph on `Fin 2` is a `(2, 0, 0, 1, 0)`-DSRG with `t ≤ lam`. -/
theorem exists_isDSRGWith_t_le_lambda_of_k_eq_zero :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V) (v t lam : ℕ),
      D.IsDSRGWith v 0 t lam t ∧ t ≤ lam :=
  ⟨Fin 2, inferInstance, inferInstance, ⊥, 2, 0, 1, Digraph.isDSRGWith_bot 1, by decide⟩

end Papers.arxiv_2509_25425
