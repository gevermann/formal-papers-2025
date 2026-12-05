module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Simple Eigenvalues and Non-Vanishing Eigenvectors of the Anderson Model

This module defines the spectral simplicity and eigenvector non-vanishing predicates, the
one-parameter matrix pencil $H_t(A, B) = A + tB$, good and bad matrix pairs and graph potentials,
matrix and vector supports, walk-based graph distance balls, and the discrete $d$-dimensional
periodic torus graph $(\mathbb{Z}/L_1\mathbb{Z}) \times \cdots \times (\mathbb{Z}/L_d\mathbb{Z})$.

## Main declarations

- `Papers.arxiv_2512_00278.HasSimpleEigenvalues`,
  `Papers.arxiv_2512_00278.HasNonvanishingEigenvectors`: spectral simplicity and eigenvector
  non-vanishing predicates on real square matrices.
- `Papers.arxiv_2512_00278.pencil`, `Papers.arxiv_2512_00278.IsGoodPair`,
  `Papers.arxiv_2512_00278.IsBadPair`: one-parameter linear matrix pencil $H_t(A, B) = A + tB$
  and good/bad pair classifications.
- `Papers.arxiv_2512_00278.IsGoodPotential`, `Papers.arxiv_2512_00278.IsBadPotential`:
  good/bad potential classifications for $H_t = \Delta + t\,\mathrm{diag}(v)$ on a simple graph.
- `Papers.arxiv_2512_00278.supportGraph`, `Papers.arxiv_2512_00278.vectorSupport`,
  `Papers.arxiv_2512_00278.graphBall`: matrix support graph, vector support, and graph metric
  balls.
- `Papers.arxiv_2512_00278.TorusVertex`, `Papers.arxiv_2512_00278.torusGraph`,
  `Papers.arxiv_2512_00278.torusGraph_connected`,
  `Papers.arxiv_2512_00278.torusGraph_three_const_one_isBadPotential`: finite periodic grid
  $(\mathbb{Z}/L_1\mathbb{Z}) \times \cdots \times (\mathbb{Z}/L_d\mathbb{Z})$, connectivity for
  $L_i > 2$, and constant-potential degeneracy witness.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 1: finite torus grid $G$, discrete Laplacian $\Delta$,
    and onsite potential $V = \mathrm{diag}(\{\omega_x\}_{x \in G})$.
  - Definition 1.1: `IsGoodPotential`, `IsBadPotential`.
  - Definition 1.5: `supportGraph`.
  - Definition 1.6: `vectorSupport`.
  - Definition 1.7: `graphBall`.
  - Definition 2.2: `pencil`, `IsGoodPair`, `IsBadPair`.

## Formalization Notes

None.
-/

public section

open Filter Set SimpleGraph
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2512_00278

/-! ### Spectral Simplicity and Non-Vanishing Eigenvectors -/

section SpectralConditionsFintype

variable {n : Type*} [Fintype n]

/-- A real square matrix `M` has *simple eigenvalues* if for every `μ : ℝ`, any two eigenvectors
of `M` with eigenvalue `μ` are linearly dependent (equivalently, every eigenspace has dimension at
most `1`). -/
def HasSimpleEigenvalues (M : Matrix n n ℝ) : Prop :=
  ∀ (μ : ℝ) (u v : n → ℝ), M *ᵥ u = μ • u → M *ᵥ v = μ • v →
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0

theorem hasSimpleEigenvalues_def (M : Matrix n n ℝ) :
    HasSimpleEigenvalues M ↔
      ∀ (μ : ℝ) (u v : n → ℝ), M *ᵥ u = μ • u → M *ᵥ v = μ • v →
        ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0 := by
  rw [HasSimpleEigenvalues]

/-- A real square matrix `M` has *non-vanishing eigenvectors* if every nonzero real eigenvector `φ`
of `M` satisfies `φ i ≠ 0` at every coordinate `i : n`. -/
def HasNonvanishingEigenvectors (M : Matrix n n ℝ) : Prop :=
  ∀ (μ : ℝ) (φ : n → ℝ), φ ≠ 0 → M *ᵥ φ = μ • φ → ∀ i : n, φ i ≠ 0

theorem hasNonvanishingEigenvectors_def (M : Matrix n n ℝ) :
    HasNonvanishingEigenvectors M ↔
      ∀ (μ : ℝ) (φ : n → ℝ), φ ≠ 0 → M *ᵥ φ = μ • φ → ∀ i : n, φ i ≠ 0 := by
  rw [HasNonvanishingEigenvectors]

/-- If `M` has simple eigenvalues and an orthonormal eigenbasis `{φ_k}`, then `M` has
non-vanishing eigenvectors if and only if every basis vector `φ k` has all entries nonzero. -/
theorem hasNonvanishingEigenvectors_iff_of_hasSimpleEigenvalues {M : Matrix n n ℝ}
    (hsimp : HasSimpleEigenvalues M) {φ : n → n → ℝ} {lam : n → ℝ}
    (horth : Orthonormal ℝ (fun k ↦ (WithLp.toLp 2 (φ k) : EuclideanSpace ℝ n)))
    (heig : ∀ k, M *ᵥ φ k = lam k • φ k) :
    HasNonvanishingEigenvectors M ↔ ∀ k i, φ k i ≠ 0 := by
  classical
  constructor
  · intro hnv k i
    exact hnv (lam k) (φ k) (fun h0 ↦ horth.ne_zero k (by ext j; simp [h0])) (heig k) i
  · intro hall μ u hu0 hu
    have hli : LinearIndependent ℝ (fun k ↦ (WithLp.toLp 2 (φ k) : EuclideanSpace ℝ n)) :=
      horth.linearIndependent
    let uE : EuclideanSpace ℝ n := WithLp.toLp 2 u
    have hu_span : uE ∈ Submodule.span ℝ (Set.range
        (fun k ↦ (WithLp.toLp 2 (φ k) : EuclideanSpace ℝ n))) := by
      have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range
          (fun k ↦ (WithLp.toLp 2 (φ k) : EuclideanSpace ℝ n)))) =
          Module.finrank ℝ (EuclideanSpace ℝ n) := by
        rw [finrank_span_eq_card hli, finrank_euclideanSpace]
      exact Submodule.eq_top_of_finrank_eq hcard ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu_span
    have hu_eq : u = ∑ k : n, c k • φ k := by
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℝ n ↦ x.ofLp i) hc.symm
      simpa [uE, Finset.sum_apply] using hi
    have hMu : M *ᵥ u = ∑ k : n, (c k * lam k) • φ k := by
      rw [hu_eq, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, heig k, smul_smul]
    have hμu : μ • u = ∑ k : n, (c k * μ) • φ k := by
      rw [hu_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_comm]
    have hdiff : ∑ k : n, (c k * (lam k - μ)) •
        (WithLp.toLp 2 (φ k) : EuclideanSpace ℝ n) = 0 := by
      ext i
      have hi := congrFun (hMu.symm.trans (hu.trans hμu)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
      calc ∑ x : n, c x * (lam x - μ) * φ x i
          = (∑ x : n, c x * lam x * φ x i) - ∑ x : n, c x * μ * φ x i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 0 := sub_eq_zero.mpr hi
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      (fun k ↦ c k * (lam k - μ)) hdiff
    have hex_k : ∃ k₀, c k₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hu0
      rw [hu_eq]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hnone k]
    obtain ⟨k₀, hck₀⟩ := hex_k
    have hlam₀ : lam k₀ = μ :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hcoeff k₀)).resolve_left hck₀)
    have hφk₀_eig : M *ᵥ φ k₀ = μ • φ k₀ := by rw [← hlam₀]; exact heig k₀
    obtain ⟨a, b, hab, hlin⟩ := hsimp μ u (φ k₀) hu hφk₀_eig
    have hφk₀_ne : φ k₀ ≠ 0 := fun h0 ↦ horth.ne_zero k₀ (by ext j; simp [h0])
    have ha_ne : a ≠ 0 := by
      intro ha0
      rcases hab with ha | hb
      · exact ha ha0
      · rw [ha0, zero_smul, zero_add] at hlin
        exact hφk₀_ne ((smul_eq_zero.mp hlin).resolve_left hb)
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_smul, add_zero] at hlin
      exact hu0 ((smul_eq_zero.mp hlin).resolve_left ha_ne)
    have hu_scaled : u = (-b / a) • φ k₀ := by
      have h1 : a • u = (-b) • φ k₀ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hlin
      calc u = a⁻¹ • (a • u) := by rw [inv_smul_smul₀ ha_ne]
        _ = a⁻¹ • ((-b) • φ k₀) := by rw [h1]
        _ = (-b / a) • φ k₀ := by rw [smul_smul, div_eq_inv_mul]
    intro i
    rw [hu_scaled, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hb_ne) ha_ne) (hall k₀ i)

/-- A pair of real matrices `(A, B)` is *good* if `H_t(A, B) = A + tB` has simple eigenvalues and
non-vanishing eigenvectors for all but finitely many `t ∈ ℝ`. -/
def IsGoodPair (A B : Matrix n n ℝ) : Prop :=
  {t : ℝ | ¬ (HasSimpleEigenvalues (A + t • B) ∧
    HasNonvanishingEigenvectors (A + t • B))}.Finite

theorem isGoodPair_def (A B : Matrix n n ℝ) :
    IsGoodPair A B ↔
      {t : ℝ | ¬ (HasSimpleEigenvalues (A + t • B) ∧
        HasNonvanishingEigenvectors (A + t • B))}.Finite := by
  rw [IsGoodPair]

/-- A pair of real matrices `(A, B)` is *bad* if `H_t(A, B) = A + tB` fails to have simple
eigenvalues and non-vanishing eigenvectors at every `t ∈ ℝ`. -/
def IsBadPair (A B : Matrix n n ℝ) : Prop :=
  ∀ t : ℝ, ¬ (HasSimpleEigenvalues (A + t • B) ∧
    HasNonvanishingEigenvectors (A + t • B))

theorem isBadPair_def (A B : Matrix n n ℝ) :
    IsBadPair A B ↔
      ∀ t : ℝ, ¬ (HasSimpleEigenvalues (A + t • B) ∧
        HasNonvanishingEigenvectors (A + t • B)) := by
  rw [IsBadPair]

theorem IsBadPair.not_isGoodPair {A B : Matrix n n ℝ} (h : IsBadPair A B) :
    ¬ IsGoodPair A B := by
  intro hgood
  have huniv : {t : ℝ | ¬ (HasSimpleEigenvalues (A + t • B) ∧
      HasNonvanishingEigenvectors (A + t • B))} = Set.univ :=
    Set.eq_univ_of_forall h
  rw [isGoodPair_def, huniv] at hgood
  exact Set.infinite_univ hgood

end SpectralConditionsFintype

section SpectralConditionsFintypeDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A potential `v : n → ℝ` on a simple graph `G` is *good* if `(G.lapMatrix ℝ, diagonal v)` is a
good pair. -/
def IsGoodPotential (G : SimpleGraph n) [DecidableRel G.Adj] (v : n → ℝ) : Prop :=
  IsGoodPair (G.lapMatrix ℝ) (Matrix.diagonal v)

theorem isGoodPotential_def (G : SimpleGraph n) [DecidableRel G.Adj] (v : n → ℝ) :
    IsGoodPotential G v ↔ IsGoodPair (G.lapMatrix ℝ) (Matrix.diagonal v) := by
  rw [IsGoodPotential]

/-- A potential `v : n → ℝ` on a simple graph `G` is *bad* if `(G.lapMatrix ℝ, diagonal v)` is a
bad pair. -/
def IsBadPotential (G : SimpleGraph n) [DecidableRel G.Adj] (v : n → ℝ) : Prop :=
  IsBadPair (G.lapMatrix ℝ) (Matrix.diagonal v)

theorem isBadPotential_def (G : SimpleGraph n) [DecidableRel G.Adj] (v : n → ℝ) :
    IsBadPotential G v ↔ IsBadPair (G.lapMatrix ℝ) (Matrix.diagonal v) := by
  rw [IsBadPotential]

theorem IsBadPotential.not_isGoodPotential {G : SimpleGraph n} [DecidableRel G.Adj] {v : n → ℝ}
    (h : IsBadPotential G v) : ¬ IsGoodPotential G v :=
  h.not_isGoodPair

/-- For a real symmetric matrix `M`, `HasSimpleEigenvalues M` is equivalent to injectivity of
`hM.eigenvalues`. -/
theorem hasSimpleEigenvalues_iff_injective_eigenvalues {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    HasSimpleEigenvalues M ↔ Function.Injective hM.eigenvalues := by
  constructor
  · intro hsimp k₁ k₂ heq
    by_contra hne
    have hu_eq : M *ᵥ (hM.eigenvectorBasis k₁).ofLp =
        hM.eigenvalues k₁ • (hM.eigenvectorBasis k₁).ofLp := by
      simpa using hM.mulVec_eigenvectorBasis k₁
    have hv_eq : M *ᵥ (hM.eigenvectorBasis k₂).ofLp =
        hM.eigenvalues k₁ • (hM.eigenvectorBasis k₂).ofLp := by
      rw [heq]; simpa using hM.mulVec_eigenvectorBasis k₂
    obtain ⟨a, b, hab, hlin⟩ :=
      hsimp (hM.eigenvalues k₁) (hM.eigenvectorBasis k₁).ofLp (hM.eigenvectorBasis k₂).ofLp
        hu_eq hv_eq
    have hli := hM.eigenvectorBasis.orthonormal.linearIndependent
    have hlin' : a • hM.eigenvectorBasis k₁ + b • hM.eigenvectorBasis k₂ = 0 := by
      ext i; exact congrFun hlin i
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      (fun k ↦ if k = k₁ then a else if k = k₂ then b else 0)
    have hsum : ∑ k : n, (if k = k₁ then a else if k = k₂ then b else 0) •
        hM.eigenvectorBasis k = 0 := by
      rw [Finset.sum_eq_add k₁ k₂ hne]
      · simp [Ne.symm hne, hlin']
      · exact fun k _ hk1 ↦ by simp [hk1.1, hk1.2]
      · intro hk1; exact absurd (Finset.mem_univ k₁) hk1
      · intro hk2; exact absurd (Finset.mem_univ k₂) hk2
    rcases hab with ha | hb
    · exact ha (by simpa [hne] using hcoeff hsum k₁)
    · exact hb (by simpa [hne, Ne.symm hne] using hcoeff hsum k₂)
  · intro hinj μ u v hu hv
    by_cases hu0 : u = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu0]⟩
    · set b := hM.eigenvectorBasis
      let uE : EuclideanSpace ℝ n := WithLp.toLp 2 u
      let vE : EuclideanSpace ℝ n := WithLp.toLp 2 v
      have hsym_inner : ∀ x y : EuclideanSpace ℝ n,
          ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
        intro x y
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          ← Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
      have hb_eig : ∀ k, M.toEuclideanLin (b k) = hM.eigenvalues k • b k := by
        intro k
        ext i
        simpa [b, Matrix.toLpLin_apply] using congrFun (hM.mulVec_eigenvectorBasis k) i
      have hu_coord : ∀ k, hM.eigenvalues k ≠ μ → (b.repr uE).ofLp k = 0 := by
        intro k hk
        have h1 : ⟪b k, M.toEuclideanLin uE⟫_ℝ = μ * ⟪b k, uE⟫_ℝ := by
          have : M.toEuclideanLin uE = μ • uE := by
            ext i; simpa [Matrix.toLpLin_apply] using congrFun hu i
          rw [this, inner_smul_right]
        have h2 : ⟪b k, M.toEuclideanLin uE⟫_ℝ = hM.eigenvalues k * ⟪b k, uE⟫_ℝ := by
          rw [hsym_inner, hb_eig, inner_smul_left, starRingEnd_apply, star_trivial]
        have hmul : (hM.eigenvalues k - μ) * ⟪b k, uE⟫_ℝ = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hsub | hinn
        · exact absurd (sub_eq_zero.mp hsub) hk
        · simpa [OrthonormalBasis.repr_apply_apply] using hinn
      have hv_coord : ∀ k, hM.eigenvalues k ≠ μ → (b.repr vE).ofLp k = 0 := by
        intro k hk
        have h1 : ⟪b k, M.toEuclideanLin vE⟫_ℝ = μ * ⟪b k, vE⟫_ℝ := by
          have : M.toEuclideanLin vE = μ • vE := by
            ext i; simpa [Matrix.toLpLin_apply] using congrFun hv i
          rw [this, inner_smul_right]
        have h2 : ⟪b k, M.toEuclideanLin vE⟫_ℝ = hM.eigenvalues k * ⟪b k, vE⟫_ℝ := by
          rw [hsym_inner, hb_eig, inner_smul_left, starRingEnd_apply, star_trivial]
        have hmul : (hM.eigenvalues k - μ) * ⟪b k, vE⟫_ℝ = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hsub | hinn
        · exact absurd (sub_eq_zero.mp hsub) hk
        · simpa [OrthonormalBasis.repr_apply_apply] using hinn
      have hex : ∃ k₀, hM.eigenvalues k₀ = μ := by
        by_contra hall
        push Not at hall
        have hrepr0 : b.repr uE = 0 := by ext k; exact hu_coord k (hall k)
        have huE0 : uE = 0 := b.repr.injective (hrepr0.trans (map_zero _).symm)
        exact hu0 (congrArg WithLp.ofLp huE0)
      obtain ⟨k₀, hk₀⟩ := hex
      refine ⟨(b.repr vE).ofLp k₀, -((b.repr uE).ofLp k₀), ?_, ?_⟩
      · right
        refine neg_ne_zero.mpr fun h0 ↦ hu0 ?_
        have hrepr0 : b.repr uE = 0 := by
          ext k
          by_cases hk : k = k₀
          · subst hk; exact h0
          · exact hu_coord k (fun heq ↦ hk (hinj (heq.trans hk₀.symm)))
        exact congrArg WithLp.ofLp (b.repr.injective (hrepr0.trans (map_zero _).symm))
      · have hE : (b.repr vE).ofLp k₀ • uE + -((b.repr uE).ofLp k₀) • vE = 0 := by
          apply b.repr.injective
          ext k
          simp only [map_add, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
          by_cases hk : k = k₀
          · subst hk; ring
          · have hne : hM.eigenvalues k ≠ μ := fun heq ↦ hk (hinj (heq.trans hk₀.symm))
            rw [hu_coord k hne, hv_coord k hne]; ring
        ext i; exact congrFun (congrArg WithLp.ofLp hE) i

end SpectralConditionsFintypeDecidable

/-! ### One-Parameter Matrix Pencils and Matrix/Vector Supports -/

section PencilsAndSupports

variable {n : Type*}

/-- The one-parameter linear matrix pencil $H_t(A, B) = A + t B$. -/
def pencil (A B : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  A + t • B

theorem pencil_def (A B : Matrix n n ℝ) (t : ℝ) :
    pencil A B t = A + t • B := by
  rw [pencil]

@[simp]
theorem pencil_zero (A B : Matrix n n ℝ) : pencil A B 0 = A := by
  simp [pencil_def]

theorem pencil_isHermitian {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : (pencil A B t).IsHermitian := by
  rw [pencil_def]
  exact hA.add (hB.smul (IsSelfAdjoint.all t))

/-- The support graph `supp(A)` of a real matrix `A`: vertices `i` and `j` are adjacent if and
only if `i ≠ j` and `A i j = A j i ≠ 0`. -/
def supportGraph (A : Matrix n n ℝ) : SimpleGraph n where
  Adj i j := i ≠ j ∧ A i j = A j i ∧ A i j ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, fun hji ↦ h.2.2 (h.2.1.trans hji)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem supportGraph_adj_iff (A : Matrix n n ℝ) (i j : n) :
    (supportGraph A).Adj i j ↔ i ≠ j ∧ A i j = A j i ∧ A i j ≠ 0 :=
  Iff.rfl

theorem supportGraph_adj_iff_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) (i j : n) :
    (supportGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  have hsym : A i j = A j i := by
    have := congrFun (congrFun hA j) i
    simpa using this
  simp [supportGraph_adj_iff, hsym]

/-- The support graph of the discrete Laplacian `G.lapMatrix ℝ` of a simple graph `G` equals
`G`. -/
@[simp]
theorem supportGraph_lapMatrix_eq [Fintype n] [DecidableEq n]
    (G : SimpleGraph n) [DecidableRel G.Adj] :
    supportGraph (G.lapMatrix ℝ) = G := by
  ext i j
  rw [supportGraph_adj_iff]
  constructor
  · rintro ⟨hne, _, hne0⟩
    by_contra hadj
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hadj] at hne0
  · intro hadj
    have hne : i ≠ j := G.ne_of_adj hadj
    have hadj' : G.Adj j i := hadj.symm
    refine ⟨hne, ?_, ?_⟩
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hne.symm,
        hadj, hadj']
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hadj]

/-- The support of a vector `φ : n → ℝ` is `{i : n | φ i ≠ 0}`. -/
def vectorSupport (φ : n → ℝ) : Set n :=
  Function.support φ

theorem vectorSupport_def (φ : n → ℝ) : vectorSupport φ = Function.support φ := by
  rw [vectorSupport]

@[simp]
theorem mem_vectorSupport_iff (φ : n → ℝ) (i : n) : i ∈ vectorSupport φ ↔ φ i ≠ 0 :=
  Iff.rfl

/-- The closed graph distance ball `B_r(i) = {j : n | ∃ p : G.Walk i j, p.length ≤ r}` of radius
`r` around `i` in `G`. On connected graphs this agrees with `{j : n | G.dist i j ≤ r}` while
avoiding `G.dist = 0` junk values on disconnected pairs. -/
def graphBall (G : SimpleGraph n) (r : ℕ) (i : n) : Set n :=
  {j : n | ∃ p : G.Walk i j, p.length ≤ r}

theorem graphBall_def (G : SimpleGraph n) (r : ℕ) (i : n) :
    graphBall G r i = {j : n | ∃ p : G.Walk i j, p.length ≤ r} := by
  rw [graphBall]

@[simp]
theorem mem_graphBall_iff (G : SimpleGraph n) (r : ℕ) (i j : n) :
    j ∈ graphBall G r i ↔ ∃ p : G.Walk i j, p.length ≤ r :=
  Iff.rfl

theorem mem_graphBall_iff_dist_of_reachable {G : SimpleGraph n} {i j : n}
    (hij : G.Reachable i j) (r : ℕ) :
    j ∈ graphBall G r i ↔ G.dist i j ≤ r := by
  rw [mem_graphBall_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ (G.dist_le p).trans hp, fun hd ↦ ?_⟩
  obtain ⟨p, hp⟩ := hij.exists_walk_length_eq_dist
  exact ⟨p, hp ▸ hd⟩

theorem mem_graphBall_iff_dist_of_connected {G : SimpleGraph n} (hG : G.Connected)
    (r : ℕ) (i j : n) :
    j ∈ graphBall G r i ↔ G.dist i j ≤ r :=
  mem_graphBall_iff_dist_of_reachable (hG i j) r

theorem self_mem_graphBall (G : SimpleGraph n) (r : ℕ) (i : n) :
    i ∈ graphBall G r i :=
  ⟨.nil, Nat.zero_le r⟩

@[simp]
theorem graphBall_zero (G : SimpleGraph n) (i : n) :
    graphBall G 0 i = {i} := by
  ext j
  simp only [mem_graphBall_iff, Nat.le_zero, mem_singleton_iff]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact ⟨.nil, rfl⟩

theorem graphBall_mono (G : SimpleGraph n) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (i : n) :
    graphBall G r₁ i ⊆ graphBall G r₂ i := fun _ ⟨p, hp⟩ ↦
  ⟨p, le_trans hp hr⟩

theorem adj_mem_graphBall_succ {G : SimpleGraph n} {r : ℕ} {i k m : n}
    (hm : m ∈ graphBall G r k) (hadj : G.Adj i m) :
    i ∈ graphBall G (r + 1) k := by
  rcases hm with ⟨p, hp⟩
  refine ⟨p.concat hadj.symm, ?_⟩
  rw [SimpleGraph.Walk.length_concat]
  omega

end PencilsAndSupports

/-! ### Finite Periodic Torus Grid -/

section FiniteTorus

/-- Vertices of the $d$-dimensional discrete torus $(\mathbb{Z}/L_1\mathbb{Z}) \times \cdots
\times (\mathbb{Z}/L_d\mathbb{Z})$. -/
abbrev TorusVertex {d : ℕ} (L : Fin d → ℕ) : Type :=
  ∀ i : Fin d, ZMod (L i)

/-- The discrete periodic torus graph on `TorusVertex L`: two vertices are adjacent if and only if
they differ by `±1` in a single coordinate `i : Fin d`. -/
def torusGraph {d : ℕ} (L : Fin d → ℕ) : SimpleGraph (TorusVertex L) where
  Adj x y := x ≠ y ∧ ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1
  symm := ⟨fun x y h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr (add_sub_cancel_right x (Pi.single i 1)).symm⟩
    · exact ⟨i, Or.inl (sub_add_cancel x (Pi.single i 1)).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem torusGraph_adj_iff {d : ℕ} (L : Fin d → ℕ) (x y : TorusVertex L) :
    (torusGraph L).Adj x y ↔
      x ≠ y ∧ ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 :=
  Iff.rfl

/-- Decidable adjacency instance for the discrete periodic torus graph `torusGraph L`. -/
instance instDecidableRelTorusGraphAdj {d : ℕ} (L : Fin d → ℕ) :
    DecidableRel (torusGraph L).Adj := fun x y ↦
  inferInstanceAs (Decidable
    (x ≠ y ∧ ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1))

/-- The discrete torus graph `torusGraph L` is connected whenever `2 < L i` for every `i`. -/
theorem torusGraph_connected {d : ℕ} {L : Fin d → ℕ} (hL : ∀ i, 2 < L i) :
    (torusGraph L).Connected := by
  let : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  have hsingle_ne : ∀ (x : TorusVertex L) (i : Fin d), x ≠ x + Pi.single i 1 := by
    intro x i heq
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hi
    have h10 : (1 : ZMod (L i)) ≠ 0 := by
      intro h0
      have hdvd : L i ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (L i)).mp (by simpa using h0)
      have := Nat.le_of_dvd zero_lt_one hdvd
      have := hL i
      omega
    exact h10 hi
  have hreach_zero : ∀ x : TorusVertex L, (torusGraph L).Reachable 0 x := by
    intro x
    suffices ∀ m : ℕ, m ≤ d →
        (torusGraph L).Reachable 0 (fun i : Fin d ↦ if i.1 < m then x i else 0) by
      simpa using this d le_rfl
    intro m hm
    induction m with
    | zero =>
      have hz : (fun i : Fin d ↦ if i.1 < 0 then x i else 0) = 0 := by ext i; simp
      rw [hz]
    | succ m ih =>
      have hm' : m < d := hm
      let idx : Fin d := ⟨m, hm'⟩
      let base : TorusVertex L := fun i : Fin d ↦ if i.1 < m then x i else 0
      have hbase : (torusGraph L).Reachable 0 base := ih (Nat.le_of_succ_le hm)
      suffices ∀ k : ℕ, (torusGraph L).Reachable base (base + Pi.single idx (k : ZMod (L idx))) by
        have hval := this (x idx).val
        rw [ZMod.natCast_zmod_val] at hval
        have heq : base + Pi.single idx (x idx) =
            fun i : Fin d ↦ if i.1 < m + 1 then x i else 0 := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [base, idx]
          · have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
            have hlt : i.1 < m + 1 ↔ i.1 < m := by omega
            simp [base, idx, hi, hlt]
        rw [← heq]
        exact hbase.trans hval
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hadj : (torusGraph L).Adj (base + Pi.single idx (k : ZMod (L idx)))
            (base + Pi.single idx ((k + 1 : ℕ) : ZMod (L idx))) := by
          have hstep : base + Pi.single idx ((k + 1 : ℕ) : ZMod (L idx)) =
              (base + Pi.single idx (k : ZMod (L idx))) + Pi.single idx 1 := by
            ext i
            by_cases hi : i = idx
            · subst hi; simp [Nat.cast_add, add_assoc]
            · simp [hi]
          rw [hstep]
          exact ⟨hsingle_ne _ idx, idx, Or.inl rfl⟩
        exact ihk.trans hadj.reachable
  exact Connected.mk fun x y ↦ (hreach_zero x).symm.trans (hreach_zero y)

/-- Intended-domain sanity check on the 3-cycle `torusGraph (fun _ : Fin 1 ↦ 3)`: the constant
potential `v ≡ 1` has degenerate Laplacian spectrum (`λ = 3 + t` of multiplicity `2`) and is a bad
potential. -/
theorem torusGraph_three_const_one_isBadPotential :
    IsBadPotential (torusGraph (fun _ : Fin 1 ↦ 3)) (fun _ ↦ 1) := by
  classical
  intro t ⟨hsimp, _⟩
  let v₀ : TorusVertex (fun _ : Fin 1 ↦ 3) := fun _ ↦ 0
  let v₁ : TorusVertex (fun _ : Fin 1 ↦ 3) := fun _ ↦ 1
  let v₂ : TorusVertex (fun _ : Fin 1 ↦ 3) := fun _ ↦ 2
  have hv01 : v₀ ≠ v₁ := fun h ↦ by have h0 := congrFun h 0; revert h0; decide
  have hv02 : v₀ ≠ v₂ := fun h ↦ by have h0 := congrFun h 0; revert h0; decide
  have hv12 : v₁ ≠ v₂ := fun h ↦ by have h0 := congrFun h 0; revert h0; decide
  have hadj01 : (torusGraph (fun _ : Fin 1 ↦ 3)).Adj v₀ v₁ := by
    refine ⟨hv01, 0, Or.inl ?_⟩
    ext i; fin_cases i; decide
  have hadj02 : (torusGraph (fun _ : Fin 1 ↦ 3)).Adj v₀ v₂ := by
    refine ⟨hv02, 0, Or.inr ?_⟩
    ext i; fin_cases i; decide
  have hadj12 : (torusGraph (fun _ : Fin 1 ↦ 3)).Adj v₁ v₂ := by
    refine ⟨hv12, 0, Or.inl ?_⟩
    ext i; fin_cases i; decide
  let u₁ : TorusVertex (fun _ : Fin 1 ↦ 3) → ℝ :=
    fun x ↦ if x = v₀ then 1 else if x = v₁ then -1 else 0
  let u₂ : TorusVertex (fun _ : Fin 1 ↦ 3) → ℝ :=
    fun x ↦ if x = v₀ then 1 else if x = v₂ then -1 else 0
  have hx_cases : ∀ x : TorusVertex (fun _ : Fin 1 ↦ 3), x = v₀ ∨ x = v₁ ∨ x = v₂ := by
    intro x
    have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
      match hx : x 0 with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
    rcases hx0 with h | h | h
    · left; ext i; fin_cases i; exact h
    · right; left; ext i; fin_cases i; exact h
    · right; right; ext i; fin_cases i; exact h
  have hnb0 : (torusGraph (fun _ : Fin 1 ↦ 3)).neighborFinset v₀ = {v₁, v₂} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases hx_cases y with rfl | rfl | rfl
      · exact absurd rfl hadj.ne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hadj01
      · exact hadj02
  have hnb1 : (torusGraph (fun _ : Fin 1 ↦ 3)).neighborFinset v₁ = {v₀, v₂} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases hx_cases y with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hadj.ne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hadj01.symm
      · exact hadj12
  have hnb2 : (torusGraph (fun _ : Fin 1 ↦ 3)).neighborFinset v₂ = {v₀, v₁} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases hx_cases y with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hadj.ne
    · rintro (rfl | rfl)
      · exact hadj02.symm
      · exact hadj12.symm
  have hu₁_v₀ : u₁ v₀ = 1 := by simp [u₁]
  have hu₁_v₁ : u₁ v₁ = -1 := by simp [u₁, hv01.symm]
  have hu₁_v₂ : u₁ v₂ = 0 := by simp [u₁, hv02.symm, hv12.symm]
  have hu₂_v₀ : u₂ v₀ = 1 := by simp [u₂]
  have hu₂_v₁ : u₂ v₁ = 0 := by simp [u₂, hv01.symm, hv12]
  have hu₂_v₂ : u₂ v₂ = -1 := by simp [u₂, hv02.symm]
  have hu₁_eig : ((torusGraph (fun _ : Fin 1 ↦ 3)).lapMatrix ℝ +
      t • Matrix.diagonal fun _ ↦ 1) *ᵥ u₁ = (3 + t) • u₁ := by
    ext x
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, SimpleGraph.lapMatrix_mulVec_apply', Matrix.mulVec_diagonal]
    rcases hx_cases x with rfl | rfl | rfl
    · rw [hnb0, Finset.sum_pair hv12, hu₁_v₀, hu₁_v₁, hu₁_v₂]; ring
    · rw [hnb1, Finset.sum_pair hv02, hu₁_v₀, hu₁_v₁, hu₁_v₂]; ring
    · rw [hnb2, Finset.sum_pair hv01, hu₁_v₀, hu₁_v₁, hu₁_v₂]; ring
  have hu₂_eig : ((torusGraph (fun _ : Fin 1 ↦ 3)).lapMatrix ℝ +
      t • Matrix.diagonal fun _ ↦ 1) *ᵥ u₂ = (3 + t) • u₂ := by
    ext x
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, SimpleGraph.lapMatrix_mulVec_apply', Matrix.mulVec_diagonal]
    rcases hx_cases x with rfl | rfl | rfl
    · rw [hnb0, Finset.sum_pair hv12, hu₂_v₀, hu₂_v₁, hu₂_v₂]; ring
    · rw [hnb1, Finset.sum_pair hv02, hu₂_v₀, hu₂_v₁, hu₂_v₂]; ring
    · rw [hnb2, Finset.sum_pair hv01, hu₂_v₀, hu₂_v₁, hu₂_v₂]; ring
  obtain ⟨a, b, hab, hlin⟩ := hsimp (3 + t) u₁ u₂ hu₁_eig hu₂_eig
  have h1 := congrFun hlin v₁
  have h2 := congrFun hlin v₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu₁_v₁, hu₁_v₂, hu₂_v₁, hu₂_v₂,
    Pi.zero_apply] at h1 h2
  rcases hab with ha | hb
  · exact ha (by linarith)
  · exact hb (by linarith)

end FiniteTorus

end Papers.arxiv_2512_00278
