module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Sule, Wojciech Czaja, "Neumann
   eigenmaps for landmark embedding", arXiv:2502.06689 (v1), https://arxiv.org/abs/2502.06689.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2502_06689.SubgraphWalkBasis

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Variational Neumann Spectrum, Courant–Fischer Eigenvalues, and Boundary Conditions

This module formalizes the variational Neumann Rayleigh quotient on extended subgraphs
$V^* = S \cup \delta S$, the first nontrivial Neumann eigenvalue $\lambda_1^N$ and eigenfunction
$f_1^N$, the sequential Courant–Fischer $k$-th Neumann eigenpairs $(\lambda_k^N, f_k^N)$, and the
interior eigenvalue equation together with the vanishing discrete Neumann normal derivative on
$\delta S$ for *Neumann eigenmaps for landmark embedding* (`arXiv:2502.06689v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2502_06689.neumannDenom`, `Papers.arxiv_2502_06689.neumannRayleighQuotient`:
  degree-weighted denominator $\sum_{x \in S} f(x)^2 d(x)$ and variational Neumann Rayleigh
  quotient on $V^* = S \cup \delta S$.
* `Papers.arxiv_2502_06689.IsOrthogonalToDegree`,
  `Papers.arxiv_2502_06689.neumannAdmissibleSet`,
  `Papers.arxiv_2502_06689.two_le_card_of_mem_neumannAdmissibleSet`: orthogonality condition
  $f|_S \perp T_S \mathbf{1}$, admissible set for $\lambda_1^N$, and sharp cardinality bound
  $2 \le |S|$.
* `Papers.arxiv_2502_06689.neumannEigenvalue₁`,
  `Papers.arxiv_2502_06689.neumannEigenfunction`,
  `Papers.arxiv_2502_06689.neumannEigenfunction₁`: variational first nontrivial Neumann
  eigenvalue $\lambda_1^N$, $k$-th extended Neumann eigenfunctions, and $f_1^N$.
* `Papers.arxiv_2502_06689.neumannWeightedInner`,
  `Papers.arxiv_2502_06689.neumannPrefixAdmissible`,
  `Papers.arxiv_2502_06689.neumannEigenvalue`,
  `Papers.arxiv_2502_06689.isLeast_neumannRayleighQuotient_prefix`,
  `Papers.arxiv_2502_06689.neumannEigenvalue_eq_one_sub_sigma`: sequential Courant–Fischer
  characterization of $\lambda_k^N = 1 - \sigma_k$ and specialization to $\lambda_1^N$.
* `Papers.arxiv_2502_06689.neumann_eigenfunction_main_of_isLeast`,
  `Papers.arxiv_2502_06689.neumann_eigenfunction₁_main`,
  `Papers.arxiv_2502_06689.neumann_eigenfunction_main`: interior eigenvalue equation on $S$ and
  vanishing discrete Neumann normal derivative on $\delta S$ for arbitrary variational minimizers
  and for the constructed eigenfunctions $f_1^N$ and $f_k^N$.

## Source correspondence

* Section 2 (`main.tex` lines 91–97): `neumannDenom`, `neumannRayleighQuotient`,
  `IsOrthogonalToDegree`, `neumannAdmissibleSet`, `neumannEigenvalue₁`, `neumannEigenfunction`,
  `neumannEigenfunction₁`, `neumannWeightedInner`, `neumannPrefixAdmissible`, `neumannEigenvalue`.
* Section 2 & Appendix A (`main.tex` lines 119–135, 324–352):
  `neumann_eigenfunction_main_of_isLeast`, `neumann_eigenfunction₁_main`,
  `neumann_eigenfunction_main`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_06689

/-! ### Variational Neumann Quotient and Admissible Space -/

section VariationalQuotient

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree-weighted $L^2$ denominator $\sum_{x \in S} f(x)^2 d(x)$ of the Neumann Rayleigh
quotient. -/
@[expose] noncomputable def neumannDenom (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) : ℝ :=
  ∑ x : S, (f ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ^ 2 * vertexDegree W x.1

/-- Definitional unfolding of `neumannDenom`. -/
theorem neumannDenom_def (W : Matrix V V ℝ) (S : Finset V) (f : extendedVertices W S → ℝ) :
    neumannDenom W S f =
      ∑ x : S, (f ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ^ 2 * vertexDegree W x.1 :=
  rfl

/-- `neumannDenom` depends on $f$ only through its restriction `restrictToSubgraph W S f`. -/
theorem neumannDenom_eq_of_restrictToSubgraph_eq {W : Matrix V V ℝ} {S : Finset V}
    {f g : extendedVertices W S → ℝ}
    (hfg : restrictToSubgraph W S f = restrictToSubgraph W S g) :
    neumannDenom W S f = neumannDenom W S g := by
  rw [neumannDenom_def, neumannDenom_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := congr_fun hfg x
  simp only [restrictToSubgraph_apply] at hx
  rw [hx]

/-- Quadratic scaling of `neumannDenom` under scalar multiplication. -/
@[simp, grind =]
theorem neumannDenom_smul (W : Matrix V V ℝ) (S : Finset V) (c : ℝ)
    (f : extendedVertices W S → ℝ) :
    neumannDenom W S (c • f) = c ^ 2 * neumannDenom W S f := by
  rw [neumannDenom_def, neumannDenom_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity of `neumannDenom` when ambient vertex degrees on $S$ are nonnegative. -/
theorem neumannDenom_nonneg {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 ≤ vertexDegree W x) (f : extendedVertices W S → ℝ) :
    0 ≤ neumannDenom W S f := by
  rw [neumannDenom_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (hd x.1 x.2)

/-- Identification of `neumannDenom W S f` with the squared Euclidean norm
$\|T_S^{1/2} (f|_S)\|_2^2$ when ambient degrees on $S$ are nonnegative. -/
theorem neumannDenom_eq_norm_sq {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 ≤ vertexDegree W x) (f : extendedVertices W S → ℝ) :
    neumannDenom W S f =
      ‖WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S f)‖ ^ 2 := by
  rw [neumannDenom_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [sqrtSubgraphDegMatrix_mulVec_apply, restrictToSubgraph_apply]
  rw [mul_pow, Real.sq_sqrt (hd x.1 x.2), mul_comm]

/-- Under positive ambient degrees on $S$, `neumannDenom W S f` is strictly positive if and only
if `restrictToSubgraph W S f ≠ 0`. -/
theorem neumannDenom_pos_iff {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (f : extendedVertices W S → ℝ) :
    0 < neumannDenom W S f ↔ restrictToSubgraph W S f ≠ 0 := by
  rw [neumannDenom_eq_norm_sq (fun x hx ↦ (hd x hx).le) f, sq_pos_iff, norm_ne_zero_iff]
  constructor
  · intro hne h0
    apply hne
    rw [h0, Matrix.mulVec_zero]
    rfl
  · intro hne h0
    apply hne
    have hmul : sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S f = 0 :=
      congr_arg WithLp.ofLp h0
    calc
      restrictToSubgraph W S f
          = (invSqrtSubgraphDegMatrix W S * sqrtSubgraphDegMatrix W S) *ᵥ
              restrictToSubgraph W S f := by
            rw [invSqrt_mul_sqrtSubgraphDegMatrix hd, Matrix.one_mulVec]
      _ = invSqrtSubgraphDegMatrix W S *ᵥ
            (sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S f) := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]

/-- Variational Neumann Rayleigh quotient
$\frac{\sum_{\{x, y\} \in S^*} w(x, y)(f(x) - f(y))^2}{\sum_{x \in S} f(x)^2 d(x)}$ on
$V^* = S \cup \delta S$. -/
@[expose] noncomputable def neumannRayleighQuotient (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) : ℝ :=
  neumannEdgeEnergy W S f / neumannDenom W S f

/-- Definitional unfolding of `neumannRayleighQuotient`. -/
theorem neumannRayleighQuotient_def (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) :
    neumannRayleighQuotient W S f = neumannEdgeEnergy W S f / neumannDenom W S f :=
  rfl

/-- Scale invariance of `neumannRayleighQuotient` for nonzero scalars $c \ne 0$. -/
theorem neumannRayleighQuotient_smul (W : Matrix V V ℝ) (S : Finset V) {c : ℝ} (hc : c ≠ 0)
    (f : extendedVertices W S → ℝ) :
    neumannRayleighQuotient W S (c • f) = neumannRayleighQuotient W S f := by
  rw [neumannRayleighQuotient_def, neumannRayleighQuotient_def, neumannEdgeEnergy_smul,
    neumannDenom_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Nonnegativity of `neumannRayleighQuotient` for nonnegative weights. -/
theorem neumannRayleighQuotient_nonneg {W : Matrix V V ℝ} (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (S : Finset V) (f : extendedVertices W S → ℝ) :
    0 ≤ neumannRayleighQuotient W S f :=
  div_nonneg (neumannEdgeEnergy_nonneg hW_nonneg S f)
    (neumannDenom_nonneg (fun x _ ↦ vertexDegree_nonneg hW_nonneg x) f)

/-- Harmonic boundary extension `neumannExtend` does not increase `neumannRayleighQuotient`. -/
theorem neumannRayleighQuotient_neumannExtend_le {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) (f : extendedVertices W S → ℝ) :
    neumannRayleighQuotient W S (neumannExtend W S (restrictToSubgraph W S f)) ≤
      neumannRayleighQuotient W S f := by
  rw [neumannRayleighQuotient_def, neumannRayleighQuotient_def,
    neumannDenom_eq_of_restrictToSubgraph_eq (restrictToSubgraph_neumannExtend W S _)]
  exact div_le_div_of_nonneg_right (neumannEdgeEnergy_neumannExtend_le hW_symm hW_nonneg f)
    (neumannDenom_nonneg (fun x _ ↦ vertexDegree_nonneg hW_nonneg x) f)

/-- Degree-orthogonality condition $f|_S \perp T_S \mathbf{1}$ on $S$. -/
@[expose] def IsOrthogonalToDegree (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) : Prop :=
  restrictToSubgraph W S f ⬝ᵥ (subgraphDegMatrix W S *ᵥ 1) = 0

/-- Definitional unfolding of `IsOrthogonalToDegree`. -/
theorem isOrthogonalToDegree_def (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) :
    IsOrthogonalToDegree W S f ↔
      restrictToSubgraph W S f ⬝ᵥ (subgraphDegMatrix W S *ᵥ 1) = 0 :=
  Iff.rfl

/-- Equivalence of `IsOrthogonalToDegree W S f` with $\sum_{x \in S} f(x) d(x) = 0$. -/
@[simp, grind =]
theorem isOrthogonalToDegree_iff_sum (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) :
    IsOrthogonalToDegree W S f ↔
      ∑ x : S, f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * vertexDegree W x.1 = 0 := by
  rw [isOrthogonalToDegree_def, dotProduct]
  simp only [restrictToSubgraph_apply, subgraphDegMatrix_mulVec_apply, Pi.one_apply, mul_one]

/-- Admissible function set $\{f : V^* \to \mathbb{R} \mid f|_S \ne 0 \wedge f|_S \perp T_S
\mathbf{1}\}$ for the first nontrivial Neumann eigenvalue $\lambda_1^N$. -/
@[expose] def neumannAdmissibleSet (W : Matrix V V ℝ) (S : Finset V) :
    Set (extendedVertices W S → ℝ) :=
  {f | restrictToSubgraph W S f ≠ 0 ∧ IsOrthogonalToDegree W S f}

/-- Definitional unfolding of `neumannAdmissibleSet`. -/
theorem neumannAdmissibleSet_def (W : Matrix V V ℝ) (S : Finset V) :
    neumannAdmissibleSet W S = {f | restrictToSubgraph W S f ≠ 0 ∧ IsOrthogonalToDegree W S f} :=
  rfl

/-- Membership characterization for `neumannAdmissibleSet W S`. -/
@[simp, grind =]
theorem mem_neumannAdmissibleSet_iff (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) :
    f ∈ neumannAdmissibleSet W S ↔ restrictToSubgraph W S f ≠ 0 ∧ IsOrthogonalToDegree W S f :=
  Iff.rfl

/-- Existence of an admissible function under positive ambient degrees on $S$ forces $2 \le |S|$. -/
theorem two_le_card_of_mem_neumannAdmissibleSet {W : Matrix V V ℝ} {S : Finset V}
    {f : extendedVertices W S → ℝ} (hf : f ∈ neumannAdmissibleSet W S)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) : 2 ≤ S.card := by
  rcases (mem_neumannAdmissibleSet_iff W S f).mp hf with ⟨hne, horth⟩
  have hex : ∃ x : S, restrictToSubgraph W S f x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨x₀.1, x₀.2⟩
  by_contra hlt
  have hcard1 : Fintype.card S ≤ 1 := by
    rw [Fintype.card_coe]
    omega
  have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard1
  have hsum := (isOrthogonalToDegree_iff_sum W S f).mp horth
  have huniv : (Finset.univ : Finset S) = {x₀} := by
    ext y
    simp [hsub.elim y x₀]
  rw [huniv, Finset.sum_singleton] at hsum
  have hzero : f ⟨x₀.1, mem_extendedVertices_of_mem x₀.2⟩ = 0 :=
    (mul_eq_zero.mp hsum).resolve_right (hd x₀.1 x₀.2).ne'
  exact hx₀ (by simpa only [restrictToSubgraph_apply] using hzero)

/-- First nontrivial Neumann eigenvalue $\lambda_1^N$, defined variationally as the infimum of
`neumannRayleighQuotient` over `neumannAdmissibleSet W S`. -/
@[expose] noncomputable def neumannEigenvalue₁ (W : Matrix V V ℝ) (S : Finset V) : ℝ :=
  sInf (neumannRayleighQuotient W S '' neumannAdmissibleSet W S)

/-- Definitional unfolding of `neumannEigenvalue₁`. -/
theorem neumannEigenvalue₁_def (W : Matrix V V ℝ) (S : Finset V) :
    neumannEigenvalue₁ W S = sInf (neumannRayleighQuotient W S '' neumannAdmissibleSet W S) :=
  rfl

/-- $k$-th Neumann eigenfunction on $V^* = S \cup \delta S$, obtained by applying `neumannExtend`
to $T_S^{-1/2} u_k$ where $u_k$ is the $k$-th vector of `neumannBasis W S`. -/
@[expose] noncomputable def neumannEigenfunction (W : Matrix V V ℝ) (S : Finset V)
    (k : Fin S.card) : extendedVertices W S → ℝ :=
  neumannExtend W S (invSqrtSubgraphDegMatrix W S *ᵥ ⇑(neumannBasis W S k))

/-- Definitional unfolding of `neumannEigenfunction`. -/
theorem neumannEigenfunction_def (W : Matrix V V ℝ) (S : Finset V) (k : Fin S.card) :
    neumannEigenfunction W S k =
      neumannExtend W S (invSqrtSubgraphDegMatrix W S *ᵥ ⇑(neumannBasis W S k)) :=
  rfl

/-- Restriction of `neumannEigenfunction W S k` to $S$. -/
@[simp, grind =]
theorem restrictToSubgraph_neumannEigenfunction (W : Matrix V V ℝ) (S : Finset V)
    (k : Fin S.card) :
    restrictToSubgraph W S (neumannEigenfunction W S k) =
      invSqrtSubgraphDegMatrix W S *ᵥ ⇑(neumannBasis W S k) := by
  rw [neumannEigenfunction_def, restrictToSubgraph_neumannExtend]

/-- Applying $T_S^{1/2}$ to `restrictToSubgraph W S (neumannEigenfunction W S k)` recovers
`neumannBasis W S k` under positive ambient degrees on $S$. -/
theorem sqrtSubgraphDegMatrix_mulVec_restrict_neumannEigenfunction {W : Matrix V V ℝ}
    {S : Finset V} (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S (neumannEigenfunction W S k) =
      ⇑(neumannBasis W S k) := by
  rw [restrictToSubgraph_neumannEigenfunction, Matrix.mulVec_mulVec,
    sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.one_mulVec]

/-- First nontrivial Neumann eigenfunction $f_1^N$ on $V^* = S \cup \delta S$, equal to
`neumannEigenfunction W S ⟨1, h⟩` whenever $1 < |S|$ and $0$ otherwise. -/
@[expose] noncomputable def neumannEigenfunction₁ (W : Matrix V V ℝ) (S : Finset V) :
    extendedVertices W S → ℝ :=
  if h : 1 < S.card then neumannEigenfunction W S ⟨1, h⟩ else 0

/-- Definitional unfolding of `neumannEigenfunction₁`. -/
theorem neumannEigenfunction₁_def (W : Matrix V V ℝ) (S : Finset V) :
    neumannEigenfunction₁ W S =
      if h : 1 < S.card then neumannEigenfunction W S ⟨1, h⟩ else 0 :=
  rfl

/-- Evaluation of `neumannEigenfunction₁ W S` when $2 \le |S|$. -/
theorem neumannEigenfunction₁_eq_of_two_le {W : Matrix V V ℝ} {S : Finset V} (hS : 2 ≤ S.card) :
    neumannEigenfunction₁ W S = neumannEigenfunction W S ⟨1, by omega⟩ := by
  have h1 : 1 < S.card := by omega
  rw [neumannEigenfunction₁_def, dite_eq_left_of_eq_true (eq_true h1)]

end VariationalQuotient

/-! ### Sequential Courant–Fischer Neumann Eigenvalues and Spectral Identification -/

section CourantFischer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree-weighted inner product $\sum_{x \in S} f(x) g(x) d(x)$ of functions on $V^*$
restricted to $S$. -/
@[expose] noncomputable def neumannWeightedInner (W : Matrix V V ℝ) (S : Finset V)
    (f g : extendedVertices W S → ℝ) : ℝ :=
  ∑ x : S,
    f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ *
      g ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * vertexDegree W x.1

/-- Definitional unfolding of `neumannWeightedInner`. -/
theorem neumannWeightedInner_def (W : Matrix V V ℝ) (S : Finset V)
    (f g : extendedVertices W S → ℝ) :
    neumannWeightedInner W S f g =
      ∑ x : S,
        f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ *
          g ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * vertexDegree W x.1 :=
  rfl

/-- Symmetry of `neumannWeightedInner`. -/
theorem neumannWeightedInner_comm (W : Matrix V V ℝ) (S : Finset V)
    (f g : extendedVertices W S → ℝ) :
    neumannWeightedInner W S f g = neumannWeightedInner W S g f := by
  rw [neumannWeightedInner_def, neumannWeightedInner_def]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- `neumannWeightedInner` depends on its first argument only through `restrictToSubgraph`. -/
theorem neumannWeightedInner_eq_of_restrictToSubgraph_eq_left {W : Matrix V V ℝ} {S : Finset V}
    {f₁ f₂ : extendedVertices W S → ℝ}
    (hf : restrictToSubgraph W S f₁ = restrictToSubgraph W S f₂)
    (g : extendedVertices W S → ℝ) :
    neumannWeightedInner W S f₁ g = neumannWeightedInner W S f₂ g := by
  rw [neumannWeightedInner_def, neumannWeightedInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := congr_fun hf x
  simp only [restrictToSubgraph_apply] at hx
  rw [hx]

/-- Self inner product `neumannWeightedInner W S f f` coincides with `neumannDenom W S f`. -/
@[simp, grind =]
theorem neumannWeightedInner_self (W : Matrix V V ℝ) (S : Finset V)
    (f : extendedVertices W S → ℝ) :
    neumannWeightedInner W S f f = neumannDenom W S f := by
  rw [neumannWeightedInner_def, neumannDenom_def]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Identification of `neumannWeightedInner` with the Euclidean inner product of
$T_S^{1/2} (f|_S)$ and $T_S^{1/2} (g|_S)$ on `EuclideanSpace ℝ S`. -/
theorem neumannWeightedInner_eq_inner {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 ≤ vertexDegree W x) (f g : extendedVertices W S → ℝ) :
    neumannWeightedInner W S f g =
      ⟪WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S f),
        WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S g)⟫ := by
  rw [neumannWeightedInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial,
    sqrtSubgraphDegMatrix_mulVec_apply, restrictToSubgraph_apply]
  calc
    f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * g ⟨x.1, mem_extendedVertices_of_mem x.2⟩ *
        vertexDegree W x.1
        = f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * g ⟨x.1, mem_extendedVertices_of_mem x.2⟩ *
            (Real.sqrt (vertexDegree W x.1) * Real.sqrt (vertexDegree W x.1)) := by
          rw [Real.mul_self_sqrt (hd x.1 x.2)]
    _ = Real.sqrt (vertexDegree W x.1) * g ⟨x.1, mem_extendedVertices_of_mem x.2⟩ *
          (Real.sqrt (vertexDegree W x.1) * f ⟨x.1, mem_extendedVertices_of_mem x.2⟩) := by
          ring

/-- Weighted inner product against `neumannEigenfunction W S j` equals the Euclidean inner product
of $T_S^{1/2} (f|_S)$ with `neumannBasis W S j`. -/
theorem neumannWeightedInner_neumannEigenfunction {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (f : extendedVertices W S → ℝ) (j : Fin S.card) :
    neumannWeightedInner W S f (neumannEigenfunction W S j) =
      ⟪WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S f),
        neumannBasis W S j⟫ := by
  rw [neumannWeightedInner_eq_inner (fun x hx ↦ (hd x hx).le),
    sqrtSubgraphDegMatrix_mulVec_restrict_neumannEigenfunction hd j]

/-- Prefix-orthogonal admissible set for the $k$-th Courant–Fischer Neumann eigenvalue, consisting
of functions $f : V^* \to \mathbb{R}$ with $f|_S \ne 0$ that are $T_S$-orthogonal to
`neumannEigenfunction W S j` for all $j < k$. -/
@[expose] noncomputable def neumannPrefixAdmissible (W : Matrix V V ℝ) (S : Finset V) (k : ℕ) :
    Set (extendedVertices W S → ℝ) :=
  {f | restrictToSubgraph W S f ≠ 0 ∧
    ∀ j : Fin S.card, j.1 < k → neumannWeightedInner W S f (neumannEigenfunction W S j) = 0}

/-- Definitional unfolding of `neumannPrefixAdmissible`. -/
theorem neumannPrefixAdmissible_def (W : Matrix V V ℝ) (S : Finset V) (k : ℕ) :
    neumannPrefixAdmissible W S k =
      {f | restrictToSubgraph W S f ≠ 0 ∧
        ∀ j : Fin S.card, j.1 < k →
          neumannWeightedInner W S f (neumannEigenfunction W S j) = 0} :=
  rfl

/-- Membership characterization for `neumannPrefixAdmissible W S k`. -/
@[simp, grind =]
theorem mem_neumannPrefixAdmissible_iff (W : Matrix V V ℝ) (S : Finset V) (k : ℕ)
    (f : extendedVertices W S → ℝ) :
    f ∈ neumannPrefixAdmissible W S k ↔
      restrictToSubgraph W S f ≠ 0 ∧
        ∀ j : Fin S.card, j.1 < k →
          neumannWeightedInner W S f (neumannEigenfunction W S j) = 0 :=
  Iff.rfl

/-- Sequential $k$-th Neumann eigenvalue $\lambda_k^N$, defined as the infimum of
`neumannRayleighQuotient` over `neumannPrefixAdmissible W S k`. -/
@[expose] noncomputable def neumannEigenvalue (W : Matrix V V ℝ) (S : Finset V) (k : ℕ) : ℝ :=
  sInf (neumannRayleighQuotient W S '' neumannPrefixAdmissible W S k)

/-- Definitional unfolding of `neumannEigenvalue`. -/
theorem neumannEigenvalue_def (W : Matrix V V ℝ) (S : Finset V) (k : ℕ) :
    neumannEigenvalue W S k =
      sInf (neumannRayleighQuotient W S '' neumannPrefixAdmissible W S k) :=
  rfl

/-- Orthogonality to the leading eigenfunction `neumannEigenfunction W S ⟨0, hS⟩` is equivalent to
`IsOrthogonalToDegree W S f`. -/
theorem neumannWeightedInner_zero_eq_zero_iff {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card)
    (f : extendedVertices W S → ℝ) :
    neumannWeightedInner W S f (neumannEigenfunction W S ⟨0, hS⟩) = 0 ↔
      IsOrthogonalToDegree W S f := by
  rw [neumannWeightedInner_neumannEigenfunction hd f ⟨0, hS⟩, isOrthogonalToDegree_iff_sum,
    PiLp.inner_apply]
  have hvol : 0 < Real.sqrt (subgraphVol W S) :=
    Real.sqrt_pos.mpr (subgraphVol_pos hd (Finset.card_pos.mp hS))
  have hsum : ⟪WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ restrictToSubgraph W S f),
      neumannBasis W S ⟨0, hS⟩⟫ =
      (Real.sqrt (subgraphVol W S))⁻¹ *
        ∑ x : S, f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * vertexDegree W x.1 := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial,
      sqrtSubgraphDegMatrix_mulVec_apply, restrictToSubgraph_apply]
    rw [neumannBasis_zero_apply hW_symm hW_nonneg hd hS x, Real.sqrt_div (hd x.1 x.2).le]
    calc
      Real.sqrt (vertexDegree W x.1) / Real.sqrt (subgraphVol W S) *
          (Real.sqrt (vertexDegree W x.1) * f ⟨x.1, mem_extendedVertices_of_mem x.2⟩)
          = (Real.sqrt (subgraphVol W S))⁻¹ *
              (f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ *
                (Real.sqrt (vertexDegree W x.1) * Real.sqrt (vertexDegree W x.1))) := by
            rw [div_eq_inv_mul]
            ring
      _ = (Real.sqrt (subgraphVol W S))⁻¹ *
            (f ⟨x.1, mem_extendedVertices_of_mem x.2⟩ * vertexDegree W x.1) := by
            rw [Real.mul_self_sqrt (hd x.1 x.2).le]
  rw [← PiLp.inner_apply, hsum, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (inv_ne_zero hvol.ne'), fun h ↦ Or.inr h⟩

/-- At index $k = 1$, `neumannPrefixAdmissible W S 1` coincides with `neumannAdmissibleSet W S`. -/
theorem neumannPrefixAdmissible_one_eq {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    neumannPrefixAdmissible W S 1 = neumannAdmissibleSet W S := by
  ext f
  rw [mem_neumannPrefixAdmissible_iff, mem_neumannAdmissibleSet_iff]
  by_cases hS : 0 < S.card
  · refine and_congr_right fun _ ↦ ?_
    rw [← neumannWeightedInner_zero_eq_zero_iff hW_symm hW_nonneg hd hS f]
    constructor
    · intro hall
      exact hall ⟨0, hS⟩ Nat.zero_lt_one
    · intro h0 j hj
      have hj_eq : j = ⟨0, hS⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      rwa [hj_eq]
  · have hemp : IsEmpty S := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]
      omega
    have hzero : restrictToSubgraph W S f = 0 := Subsingleton.elim _ _
    simp [hzero]

/-- At index $k = 1$, the sequential Courant–Fischer eigenvalue `neumannEigenvalue W S 1` equals
`neumannEigenvalue₁ W S`. -/
theorem neumannEigenvalue_one_eq {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    neumannEigenvalue W S 1 = neumannEigenvalue₁ W S := by
  rw [neumannEigenvalue_def, neumannEigenvalue₁_def,
    neumannPrefixAdmissible_one_eq hW_symm hW_nonneg hd]

private theorem quadForm_neumannLapMatrix_eq_spectral_sum {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (u : S → ℝ) :
    u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) =
      ∑ i : Fin S.card,
        (1 - neumannSigma W S i) *
          ⟪neumannBasis W S i, WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ u)⟫ ^ 2 := by
  let w : EuclideanSpace ℝ S := WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ u)
  let b := neumannBasis W S
  have hu : u = invSqrtSubgraphDegMatrix W S *ᵥ ⇑w := by
    change u = invSqrtSubgraphDegMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ u)
    rw [Matrix.mulVec_mulVec, invSqrt_mul_sqrtSubgraphDegMatrix hd, Matrix.one_mulVec]
  have hquad : u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) =
      ⇑w ⬝ᵥ (normNeumannLapMatrix W S *ᵥ ⇑w) := by
    calc
      u ⬝ᵥ (neumannLapMatrix W S *ᵥ u)
          = (⇑w ᵥ* invSqrtSubgraphDegMatrix W S) ⬝ᵥ
              (neumannLapMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ ⇑w)) := by
            conv_lhs =>
              rw [hu]
              arg 1
              rw [← transpose_invSqrtSubgraphDegMatrix, Matrix.mulVec_transpose]
      _ = ⇑w ⬝ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ
            (neumannLapMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ ⇑w))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = ⇑w ⬝ᵥ (normNeumannLapMatrix W S *ᵥ ⇑w) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← normNeumannLapMatrix_def]
  have hinner : ⇑w ⬝ᵥ (normNeumannLapMatrix W S *ᵥ ⇑w) =
      ⟪w, WithLp.toLp 2 (normNeumannLapMatrix W S *ᵥ ⇑w)⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hquad, hinner]
  let N_lin := Matrix.toEuclideanLin (normNeumannLapMatrix W S)
  have hN_apply : WithLp.toLp 2 (normNeumannLapMatrix W S *ᵥ ⇑w) = N_lin w := rfl
  rw [hN_apply]
  have hw_exp : w = ∑ i : Fin S.card, ⟪b i, w⟫ • b i := (b.sum_repr' w).symm
  have hNw : N_lin w = ∑ i : Fin S.card, (⟪b i, w⟫ * (1 - neumannSigma W S i)) • b i := by
    conv_lhs => rw [hw_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have heig : N_lin (b i) = (1 - neumannSigma W S i) • b i := by
      apply PiLp.ext
      intro x
      exact congr_fun (normNeumannLapMatrix_mulVec_neumannBasis hW_symm hW_nonneg hd i) x
    rw [heig, smul_smul]
  rw [hNw, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right]
  have hwi : ⟪w, b i⟫ = ⟪b i, w⟫ := real_inner_comm (b i) w
  rw [hwi]
  ring

private theorem norm_sq_eq_spectral_sum (W : Matrix V V ℝ) (S : Finset V)
    (w : EuclideanSpace ℝ S) :
    ‖w‖ ^ 2 = ∑ i : Fin S.card, ⟪neumannBasis W S i, w⟫ ^ 2 := by
  let b := neumannBasis W S
  have hw_exp : w = ∑ i : Fin S.card, ⟪b i, w⟫ • b i := (b.sum_repr' w).symm
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs =>
    arg 2
    rw [hw_exp]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, conj_trivial, sq]

/-- Unit denominator `neumannDenom W S (neumannEigenfunction W S k) = 1` for every $k$. -/
theorem neumannDenom_neumannEigenfunction {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    neumannDenom W S (neumannEigenfunction W S k) = 1 := by
  rw [neumannDenom_eq_norm_sq (fun x hx ↦ (hd x hx).le),
    sqrtSubgraphDegMatrix_mulVec_restrict_neumannEigenfunction hd k]
  have hnorm : ‖neumannBasis W S k‖ = 1 := (neumannBasis W S).orthonormal.1 k
  change ‖neumannBasis W S k‖ ^ 2 = 1
  rw [hnorm, one_pow]

/-- Nonvanishing restriction `restrictToSubgraph W S (neumannEigenfunction W S k) ≠ 0`. -/
theorem restrictToSubgraph_neumannEigenfunction_ne_zero {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    restrictToSubgraph W S (neumannEigenfunction W S k) ≠ 0 := by
  rw [← neumannDenom_pos_iff hd, neumannDenom_neumannEigenfunction hd k]
  exact zero_lt_one

/-- Exact evaluation `neumannRayleighQuotient W S (neumannEigenfunction W S k) = 1 - \sigma_k` for
every $k : \mathrm{Fin}\; |S|$. -/
theorem neumannRayleighQuotient_neumannEigenfunction {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    neumannRayleighQuotient W S (neumannEigenfunction W S k) = 1 - neumannSigma W S k := by
  rw [neumannRayleighQuotient_def, neumannDenom_neumannEigenfunction hd k, div_one,
    neumannEigenfunction_def, neumannEdgeEnergy_neumannExtend hW_symm hW_nonneg,
    quadForm_neumannLapMatrix_eq_spectral_sum hW_symm hW_nonneg hd]
  have hw : WithLp.toLp 2
      (sqrtSubgraphDegMatrix W S *ᵥ
        (invSqrtSubgraphDegMatrix W S *ᵥ ⇑(neumannBasis W S k))) =
      neumannBasis W S k := by
    apply PiLp.ext
    intro x
    have hx := congr_fun (sqrtSubgraphDegMatrix_mulVec_restrict_neumannEigenfunction hd k) x
    rwa [restrictToSubgraph_neumannEigenfunction] at hx
  rw [hw, Finset.sum_eq_single k]
  · have h1 : ⟪neumannBasis W S k, neumannBasis W S k⟫ = 1 :=
      (neumannBasis W S).inner_eq_one k
    rw [h1, one_pow, mul_one]
  · intro i _ hik
    have h0 : ⟪neumannBasis W S i, neumannBasis W S k⟫ = 0 :=
      (neumannBasis W S).inner_eq_zero hik
    rw [h0, zero_pow two_ne_zero, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Every `neumannEigenfunction W S k` belongs to `neumannPrefixAdmissible W S k.1`. -/
theorem neumannEigenfunction_mem_prefixAdmissible {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    neumannEigenfunction W S k ∈ neumannPrefixAdmissible W S k.1 := by
  rw [mem_neumannPrefixAdmissible_iff]
  refine ⟨restrictToSubgraph_neumannEigenfunction_ne_zero hd k, fun j hj ↦ ?_⟩
  rw [neumannWeightedInner_neumannEigenfunction hd,
    sqrtSubgraphDegMatrix_mulVec_restrict_neumannEigenfunction hd k]
  have hkj : k ≠ j := fun h ↦ (ne_of_lt hj) (congr_arg Fin.val h).symm
  exact (neumannBasis W S).inner_eq_zero hkj

/-- Courant–Fischer variational characterization: $1 - \sigma_k$ is the least element of the image
of `neumannPrefixAdmissible W S k.1` under `neumannRayleighQuotient W S`. -/
theorem isLeast_neumannRayleighQuotient_prefix {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    IsLeast (neumannRayleighQuotient W S '' neumannPrefixAdmissible W S k.1)
      (1 - neumannSigma W S k) := by
  refine ⟨⟨neumannEigenfunction W S k, neumannEigenfunction_mem_prefixAdmissible hd k,
    neumannRayleighQuotient_neumannEigenfunction hW_symm hW_nonneg hd k⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rcases (mem_neumannPrefixAdmissible_iff W S k.1 f).mp hf with ⟨hne, horth⟩
  have hdenom_pos : 0 < neumannDenom W S f := (neumannDenom_pos_iff hd f).mpr hne
  rw [neumannRayleighQuotient_def, le_div_iff₀ hdenom_pos]
  let u := restrictToSubgraph W S f
  let w : EuclideanSpace ℝ S := WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ u)
  have hdenom_eq : neumannDenom W S f = ∑ i : Fin S.card, ⟪neumannBasis W S i, w⟫ ^ 2 := by
    rw [neumannDenom_eq_norm_sq (fun x hx ↦ (hd x hx).le) f, norm_sq_eq_spectral_sum]
  calc
    (1 - neumannSigma W S k) * neumannDenom W S f
        = ∑ i : Fin S.card, (1 - neumannSigma W S k) * ⟪neumannBasis W S i, w⟫ ^ 2 := by
          rw [hdenom_eq, Finset.mul_sum]
    _ ≤ ∑ i : Fin S.card, (1 - neumannSigma W S i) * ⟪neumannBasis W S i, w⟫ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hik : i.1 < k.1
          · have h0 := horth i hik
            rw [neumannWeightedInner_neumannEigenfunction hd f i, real_inner_comm] at h0
            change _ ≤ _
            rw [h0]
            simp
          · have hle : k ≤ i := Nat.not_lt.mp hik
            have hsig : neumannSigma W S i ≤ neumannSigma W S k :=
              neumannSigma_antitone hW_symm hW_nonneg hd hle
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) :=
          (quadForm_neumannLapMatrix_eq_spectral_sum hW_symm hW_nonneg hd u).symm
    _ = neumannEdgeEnergy W S (neumannExtend W S u) :=
          (neumannEdgeEnergy_neumannExtend hW_symm hW_nonneg u).symm
    _ ≤ neumannEdgeEnergy W S f := neumannEdgeEnergy_neumannExtend_le hW_symm hW_nonneg f

/-- Spectral formula `neumannEigenvalue W S k.1 = 1 - neumannSigma W S k` for every
$k : \mathrm{Fin}\; |S|$. -/
theorem neumannEigenvalue_eq_one_sub_sigma {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    neumannEigenvalue W S k.1 = 1 - neumannSigma W S k := by
  rw [neumannEigenvalue_def]
  exact (isLeast_neumannRayleighQuotient_prefix hW_symm hW_nonneg hd k).csInf_eq

/-- `neumannEigenvalue W S k.1` is the least element of the Rayleigh quotient image of
`neumannPrefixAdmissible W S k.1`. -/
theorem isLeast_neumannEigenvalue {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    IsLeast (neumannRayleighQuotient W S '' neumannPrefixAdmissible W S k.1)
      (neumannEigenvalue W S k.1) := by
  rw [neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd k]
  exact isLeast_neumannRayleighQuotient_prefix hW_symm hW_nonneg hd k

/-- Leading Neumann eigenvalue vanishes: `neumannEigenvalue W S 0 = 0` when $0 < |S|$. -/
@[grind =]
theorem neumannEigenvalue_zero {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card) :
    neumannEigenvalue W S 0 = 0 := by
  have hk := neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd ⟨0, hS⟩
  simpa [neumannSigma_zero hW_symm hW_nonneg hd hS] using hk

/-- Monotonicity $\lambda_i^N \le \lambda_j^N$ of the Neumann eigenvalues across
$\mathrm{Fin}\; |S|$. -/
theorem neumannEigenvalue_monotone_fin {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    Monotone (fun k : Fin S.card ↦ neumannEigenvalue W S k.1) := by
  intro i j hij
  dsimp only
  rw [neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd i,
    neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd j]
  have hsig := neumannSigma_antitone hW_symm hW_nonneg hd hij
  linarith

/-- Spectral bounds $0 \le \lambda_k^N \le 2$ for every $k : \mathrm{Fin}\; |S|$. -/
theorem neumannEigenvalue_mem_Icc {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    neumannEigenvalue W S k.1 ∈ Set.Icc (0 : ℝ) 2 := by
  rw [neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd k]
  have hbd := abs_le.mp (abs_neumannSigma_le_one hW_symm hW_nonneg hd k)
  exact ⟨by linarith, by linarith⟩

/-- Under $2 \le |S|$, `neumannEigenfunction₁ W S` belongs to `neumannAdmissibleSet W S`. -/
theorem neumannEigenfunction₁_mem_admissibleSet {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    neumannEigenfunction₁ W S ∈ neumannAdmissibleSet W S := by
  rw [neumannEigenfunction₁_eq_of_two_le hS, ← neumannPrefixAdmissible_one_eq hW_symm hW_nonneg hd]
  exact neumannEigenfunction_mem_prefixAdmissible hd ⟨1, by omega⟩

/-- Under $2 \le |S|$, $1 - \sigma_1$ is the least element of the Rayleigh quotient image of
`neumannAdmissibleSet W S`. -/
theorem isLeast_neumannRayleighQuotient {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    IsLeast (neumannRayleighQuotient W S '' neumannAdmissibleSet W S)
      (1 - neumannSigma W S ⟨1, by omega⟩) := by
  rw [← neumannPrefixAdmissible_one_eq hW_symm hW_nonneg hd]
  exact isLeast_neumannRayleighQuotient_prefix hW_symm hW_nonneg hd ⟨1, by omega⟩

/-- Spectral identification $\lambda_1^N = 1 - \sigma_1$ under $2 \le |S|$. -/
theorem neumannEigenvalue₁_eq_one_sub_sigma {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    neumannEigenvalue₁ W S = 1 - neumannSigma W S ⟨1, by omega⟩ := by
  rw [← neumannEigenvalue_one_eq hW_symm hW_nonneg hd]
  exact neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd ⟨1, by omega⟩

/-- `neumannEigenvalue₁ W S` is achieved as the minimum of `neumannRayleighQuotient W S` on
`neumannAdmissibleSet W S`. -/
theorem isLeast_neumannEigenvalue₁ {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    IsLeast (neumannRayleighQuotient W S '' neumannAdmissibleSet W S)
      (neumannEigenvalue₁ W S) := by
  rw [neumannEigenvalue₁_eq_one_sub_sigma hW_symm hW_nonneg hd hS]
  exact isLeast_neumannRayleighQuotient hW_symm hW_nonneg hd hS

/-- `neumannEigenfunction₁ W S` attains `neumannEigenvalue₁ W S` under $2 \le |S|$. -/
theorem neumannRayleighQuotient_neumannEigenfunction₁ {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    neumannRayleighQuotient W S (neumannEigenfunction₁ W S) = neumannEigenvalue₁ W S := by
  rw [neumannEigenfunction₁_eq_of_two_le hS,
    neumannRayleighQuotient_neumannEigenfunction hW_symm hW_nonneg hd,
    neumannEigenvalue₁_eq_one_sub_sigma hW_symm hW_nonneg hd hS]

/-- Nonnegativity $0 \le \lambda_1^N$ of the first nontrivial Neumann eigenvalue. -/
theorem neumannEigenvalue₁_nonneg {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    0 ≤ neumannEigenvalue₁ W S := by
  rw [← neumannEigenvalue_one_eq hW_symm hW_nonneg hd]
  exact (neumannEigenvalue_mem_Icc hW_symm hW_nonneg hd ⟨1, by omega⟩).1

/-- Upper bound $\lambda_1^N \le 2$ on the first nontrivial Neumann eigenvalue. -/
theorem neumannEigenvalue₁_le_two {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    neumannEigenvalue₁ W S ≤ 2 := by
  rw [← neumannEigenvalue_one_eq hW_symm hW_nonneg hd]
  exact (neumannEigenvalue_mem_Icc hW_symm hW_nonneg hd ⟨1, by omega⟩).2

end CourantFischer

/-! ### Interior Eigenvalue Equation and Vanishing Discrete Neumann Boundary Condition -/

section EigenfunctionMainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Universal variational minimizer theorem for the $k$-th Courant–Fischer problem: any minimizer
$f \in \mathrm{neumannPrefixAdmissible}\; W\; S\; k$ attains $\lambda_k^N$, satisfies the interior
eigenvalue equation $(L_{V^*} f)(x) = \lambda_k^N d(x) f(x)$ on $S$, and satisfies the vanishing
discrete Neumann normal derivative condition on $\delta S$. -/
theorem neumann_eigenfunction_prefix_main_of_isLeast {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) {f : extendedVertices W S → ℝ}
    (hf_adm : f ∈ neumannPrefixAdmissible W S k.1)
    (hf_min : ∀ g ∈ neumannPrefixAdmissible W S k.1,
      neumannRayleighQuotient W S f ≤ neumannRayleighQuotient W S g) :
    neumannRayleighQuotient W S f = neumannEigenvalue W S k.1 ∧
      (∀ x : S,
        (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ f)
          ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
          neumannEigenvalue W S k.1 * vertexDegree W x.1 *
            f ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ∧
      SatisfiesNeumannBoundary W S f ∧
      (∀ x : boundaryVertices W S,
        ∑ y ∈ Finset.univ.filter (fun y : S ↦ s(x.1, y.1) ∈ boundaryEdges W S),
          W x.1 y.1 *
            (f ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
              f ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0) := by
  have hisLeast_f : IsLeast (neumannRayleighQuotient W S '' neumannPrefixAdmissible W S k.1)
      (neumannRayleighQuotient W S f) := by
    refine ⟨⟨f, hf_adm, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hf_min g hg
  have hval : neumannRayleighQuotient W S f = neumannEigenvalue W S k.1 :=
    hisLeast_f.unique (isLeast_neumannEigenvalue hW_symm hW_nonneg hd k)
  rcases (mem_neumannPrefixAdmissible_iff W S k.1 f).mp hf_adm with ⟨hne, horth⟩
  let u := restrictToSubgraph W S f
  let f_ext := neumannExtend W S u
  have hdenom_pos : 0 < neumannDenom W S f := (neumannDenom_pos_iff hd f).mpr hne
  have hf_ext_adm : f_ext ∈ neumannPrefixAdmissible W S k.1 := by
    rw [mem_neumannPrefixAdmissible_iff]
    refine ⟨by simpa [f_ext, u] using hne, fun j hj ↦ ?_⟩
    rw [neumannWeightedInner_eq_of_restrictToSubgraph_eq_left
      (restrictToSubgraph_neumannExtend W S u)]
    exact horth j hj
  have hquot_le : neumannRayleighQuotient W S f ≤ neumannRayleighQuotient W S f_ext :=
    hf_min f_ext hf_ext_adm
  rw [neumannRayleighQuotient_def, neumannRayleighQuotient_def,
    neumannDenom_eq_of_restrictToSubgraph_eq (restrictToSubgraph_neumannExtend W S u),
    div_le_div_iff_of_pos_right hdenom_pos] at hquot_le
  have hbdry_sum_zero : ∑ y : boundaryVertices W S,
      boundaryDegVec W S y *
        (f ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ -
          (boundaryDegVec W S y)⁻¹ *
            ∑ z : S, W y.1 z.1 * f ⟨z.1, mem_extendedVertices_of_mem z.2⟩) ^ 2 = 0 := by
    have hcomp := neumannEdgeEnergy_eq_quadForm_add_boundary hW_symm hW_nonneg f
    have hext := neumannEdgeEnergy_neumannExtend hW_symm hW_nonneg u
    have hnonneg : 0 ≤ ∑ y : boundaryVertices W S,
        boundaryDegVec W S y *
          (f ⟨y.1, mem_extendedVertices_of_mem_boundary y.2⟩ -
            (boundaryDegVec W S y)⁻¹ *
              ∑ z : S, W y.1 z.1 * f ⟨z.1, mem_extendedVertices_of_mem z.2⟩) ^ 2 :=
      Finset.sum_nonneg fun y _ ↦
        mul_nonneg (boundaryDegVec_pos hW_symm hW_nonneg y).le (sq_nonneg _)
    linarith
  have hnb : SatisfiesNeumannBoundary W S f := by
    rw [satisfiesNeumannBoundary_iff_boundary_avg hW_symm hW_nonneg]
    intro y
    have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦
      mul_nonneg (boundaryDegVec_pos hW_symm hW_nonneg z).le (sq_nonneg _))).mp
      hbdry_sum_zero y (Finset.mem_univ y)
    have hsq := (mul_eq_zero.mp hy_zero).resolve_left (boundaryDegVec_pos hW_symm hW_nonneg y).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hnb_edges := (satisfiesNeumannBoundary_iff_sum_boundaryEdges hW_symm hW_nonneg f).mp hnb
  refine ⟨hval, ?_, hnb, hnb_edges⟩
  rw [lapMatrix_extendedVertices_eq_iff_neumannLapMatrix hW_symm hW_nonneg hnb
    (neumannEigenvalue W S k.1)]
  let w : EuclideanSpace ℝ S := WithLp.toLp 2 (sqrtSubgraphDegMatrix W S *ᵥ u)
  let b := neumannBasis W S
  let lam := 1 - neumannSigma W S k
  have hlam_eq : neumannEigenvalue W S k.1 = lam :=
    neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd k
  rw [hlam_eq]
  have henergy_eq : u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) = lam * neumannDenom W S f := by
    have h1 : neumannEdgeEnergy W S f = u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) := by
      have hcomp := neumannEdgeEnergy_eq_quadForm_add_boundary hW_symm hW_nonneg f
      linarith
    have h2 : neumannEdgeEnergy W S f = lam * neumannDenom W S f := by
      have hq := hval.trans hlam_eq
      rwa [neumannRayleighQuotient_def, div_eq_iff hdenom_pos.ne'] at hq
    linarith
  have hspec_diff : ∑ i : Fin S.card,
      ((1 - neumannSigma W S i) - lam) * ⟪b i, w⟫ ^ 2 = 0 := by
    have hq : u ⬝ᵥ (neumannLapMatrix W S *ᵥ u) =
        ∑ i : Fin S.card, (1 - neumannSigma W S i) * ⟪b i, w⟫ ^ 2 :=
      quadForm_neumannLapMatrix_eq_spectral_sum hW_symm hW_nonneg hd u
    have hn : neumannDenom W S f = ∑ i : Fin S.card, ⟪b i, w⟫ ^ 2 := by
      rw [neumannDenom_eq_norm_sq (fun x hx ↦ (hd x hx).le) f, norm_sq_eq_spectral_sum]
    have hsub : (∑ i : Fin S.card, (1 - neumannSigma W S i) * ⟪b i, w⟫ ^ 2) -
        lam * ∑ i : Fin S.card, ⟪b i, w⟫ ^ 2 = 0 := by
      rw [← hq, ← hn, henergy_eq, sub_self]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with i
    ring
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin S.card)),
      0 ≤ ((1 - neumannSigma W S i) - lam) * ⟪b i, w⟫ ^ 2 := by
    intro i _
    by_cases hik : i.1 < k.1
    · have h0 := horth i hik
      rw [neumannWeightedInner_neumannEigenfunction hd f i, real_inner_comm] at h0
      change 0 ≤ ((1 - neumannSigma W S i) - lam) * ⟪b i, w⟫ ^ 2
      rw [h0]
      simp
    · have hle : k ≤ i := Nat.not_lt.mp hik
      have hsig := neumannSigma_antitone hW_symm hW_nonneg hd hle
      exact mul_nonneg (by dsimp [lam]; linarith) (sq_nonneg _)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hspec_diff
  have heig_w : normNeumannLapMatrix W S *ᵥ ⇑w = lam • ⇑w := by
    let N_lin := Matrix.toEuclideanLin (normNeumannLapMatrix W S)
    suffices hlin : N_lin w = lam • w by
      ext x
      exact congr_fun (congr_arg WithLp.ofLp hlin) x
    have hw_exp : w = ∑ i : Fin S.card, ⟪b i, w⟫ • b i := (b.sum_repr' w).symm
    conv_lhs => rw [hw_exp]
    conv_rhs => rw [hw_exp]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_smul]
    have heig_i : N_lin (b i) = (1 - neumannSigma W S i) • b i := by
      apply PiLp.ext
      intro x
      exact congr_fun (normNeumannLapMatrix_mulVec_neumannBasis hW_symm hW_nonneg hd i) x
    rw [heig_i, smul_smul]
    congr 1
    have hi0 := hterm_zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hdiff | hsq
    · have heq : 1 - neumannSigma W S i = lam := sub_eq_zero.mp hdiff
      rw [heq, mul_comm]
    · rw [sq_eq_zero_iff.mp hsq]
      ring
  have hu_inv : invSqrtSubgraphDegMatrix W S *ᵥ ⇑w = u := by
    change invSqrtSubgraphDegMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, invSqrt_mul_sqrtSubgraphDegMatrix hd, Matrix.one_mulVec]
  have hgen := neumannLapMatrix_mulVec_invSqrt_of_normNeumannLapMatrix hd heig_w
  rw [hu_inv] at hgen
  exact hgen.symm

/-- Universal variational minimizer theorem for $\lambda_1^N$: every minimizer $f$ of
`neumannRayleighQuotient W S` on `neumannAdmissibleSet W S` attains `neumannEigenvalue₁ W S`,
solves the interior eigenvalue equation $(L_{V^*} f)(x) = \lambda_1^N d(x) f(x)$ on $S$, and
satisfies the vanishing discrete Neumann normal derivative condition on $\delta S$. -/
theorem neumann_eigenfunction_main_of_isLeast {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) {f : extendedVertices W S → ℝ}
    (hf_adm : f ∈ neumannAdmissibleSet W S)
    (hf_min : ∀ g ∈ neumannAdmissibleSet W S,
      neumannRayleighQuotient W S f ≤ neumannRayleighQuotient W S g) :
    neumannRayleighQuotient W S f = neumannEigenvalue₁ W S ∧
      (∀ x : S,
        (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ f)
          ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
          neumannEigenvalue₁ W S * vertexDegree W x.1 *
            f ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ∧
      SatisfiesNeumannBoundary W S f ∧
      (∀ x : boundaryVertices W S,
        ∑ y ∈ Finset.univ.filter (fun y : S ↦ s(x.1, y.1) ∈ boundaryEdges W S),
          W x.1 y.1 *
            (f ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
              f ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0) := by
  have hS : 2 ≤ S.card := two_le_card_of_mem_neumannAdmissibleSet hf_adm hd
  let k₁ : Fin S.card := ⟨1, by omega⟩
  have hadm_eq := neumannPrefixAdmissible_one_eq hW_symm hW_nonneg hd
  have heig_eq := neumannEigenvalue_one_eq hW_symm hW_nonneg hd
  have hf_adm' : f ∈ neumannPrefixAdmissible W S k₁.1 := by rwa [hadm_eq]
  have hf_min' : ∀ g ∈ neumannPrefixAdmissible W S k₁.1,
      neumannRayleighQuotient W S f ≤ neumannRayleighQuotient W S g := by
    intro g hg
    rw [hadm_eq] at hg
    exact hf_min g hg
  have hmain := neumann_eigenfunction_prefix_main_of_isLeast hW_symm hW_nonneg hd k₁ hf_adm' hf_min'
  change _ ∧ _ ∧ _ ∧ _ at hmain
  rwa [heig_eq] at hmain

/-- Interior eigenvalue equation and discrete Neumann boundary condition for the $k$-th
constructed eigenfunction `neumannEigenfunction W S k` on $V^* = S \cup \delta S$. -/
theorem neumann_eigenfunction_main {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (k : Fin S.card) :
    (∀ x : S,
      (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ neumannEigenfunction W S k)
        ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
        neumannEigenvalue W S k.1 * vertexDegree W x.1 *
          neumannEigenfunction W S k ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ∧
      SatisfiesNeumannBoundary W S (neumannEigenfunction W S k) ∧
      (∀ x : boundaryVertices W S,
        ∑ y ∈ Finset.univ.filter (fun y : S ↦ s(x.1, y.1) ∈ boundaryEdges W S),
          W x.1 y.1 *
            (neumannEigenfunction W S k ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
              neumannEigenfunction W S k ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0) := by
  have heig_norm := normNeumannLapMatrix_mulVec_neumannBasis hW_symm hW_nonneg hd k
  rw [← neumannEigenvalue_eq_one_sub_sigma hW_symm hW_nonneg hd k] at heig_norm
  have heig_lap := (neumannLapMatrix_mulVec_invSqrt_of_normNeumannLapMatrix hd heig_norm).symm
  obtain ⟨hnb, hint⟩ := lapMatrix_extendedVertices_neumannExtend_of_eigenpair hW_symm hW_nonneg
    heig_lap
  rw [← neumannEigenfunction_def] at hnb hint
  exact ⟨hint, hnb,
    (satisfiesNeumannBoundary_iff_sum_boundaryEdges hW_symm hW_nonneg _).mp hnb⟩

/-- Interior eigenvalue equation $(L_{V^*} f_1^N)(x) = \lambda_1^N d(x) f_1^N(x)$ on $S$ and
vanishing discrete Neumann normal derivative on $\delta S$ for `neumannEigenfunction₁ W S` when
$2 \le |S|$. -/
theorem neumann_eigenfunction₁_main {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 2 ≤ S.card) :
    (∀ x : S,
      (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ neumannEigenfunction₁ W S)
        ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
        neumannEigenvalue₁ W S * vertexDegree W x.1 *
          neumannEigenfunction₁ W S ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ∧
      SatisfiesNeumannBoundary W S (neumannEigenfunction₁ W S) ∧
      (∀ x : boundaryVertices W S,
        ∑ y ∈ Finset.univ.filter (fun y : S ↦ s(x.1, y.1) ∈ boundaryEdges W S),
          W x.1 y.1 *
            (neumannEigenfunction₁ W S ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ -
              neumannEigenfunction₁ W S ⟨y.1, mem_extendedVertices_of_mem y.2⟩) = 0) := by
  rw [neumannEigenfunction₁_eq_of_two_le hS, ← neumannEigenvalue_one_eq hW_symm hW_nonneg hd]
  exact neumann_eigenfunction_main hW_symm hW_nonneg hd ⟨1, by omega⟩

end EigenfunctionMainTheorem

/-! ### Benchmark Verification on a Concrete Weighted Subgraph with Boundary -/

section BenchmarkExample

private def triangleWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = j then 0 else 1

private theorem isSymm_triangleWeight : triangleWeight.IsSymm := by
  ext i j
  simp [triangleWeight, eq_comm]

private theorem triangleWeight_nonneg (a b : Fin 3) : 0 ≤ triangleWeight a b := by
  unfold triangleWeight
  split_ifs <;> norm_num

private theorem vertexDegree_triangleWeight (x : Fin 3) :
    vertexDegree triangleWeight x = 2 := by
  rw [vertexDegree_eq_sum]
  fin_cases x <;> simp [triangleWeight, Fin.sum_univ_three] <;> norm_num

private def landmarkPair : Finset (Fin 3) := {0, 1}

/-- Concrete non-vacuity witness on a $3$-vertex cycle with a $2$-vertex landmark subgraph and
nonempty boundary $\delta S$, jointly inhabiting all standing hypotheses and conclusions of the
variational Neumann spectrum theorems with $\lambda_1^N = \frac{3}{2}$. -/
theorem exists_benchmark_neumann_witness :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3)),
      W.IsSymm ∧
      (∀ a b, 0 ≤ W a b) ∧
      (∀ x ∈ S, 0 < vertexDegree W x) ∧
      2 ≤ S.card ∧
      (boundaryVertices W S).Nonempty ∧
      neumannEigenvalue₁ W S = 3 / 2 ∧
      neumannEigenfunction₁ W S ∈ neumannAdmissibleSet W S ∧
      SatisfiesNeumannBoundary W S (neumannEigenfunction₁ W S) ∧
      (∀ x : S,
        (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ neumannEigenfunction₁ W S)
          ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
          neumannEigenvalue₁ W S * vertexDegree W x.1 *
            neumannEigenfunction₁ W S ⟨x.1, mem_extendedVertices_of_mem x.2⟩) := by
  have hd : ∀ x ∈ landmarkPair, 0 < vertexDegree triangleWeight x := by
    intro x _
    rw [vertexDegree_triangleWeight]
    norm_num
  have hS : 2 ≤ landmarkPair.card := by decide
  have h0S : (0 : Fin 3) ∈ landmarkPair := by decide
  have h1S : (1 : Fin 3) ∈ landmarkPair := by decide
  have h2B : (2 : Fin 3) ∈ boundaryVertices triangleWeight landmarkPair := by
    rw [IsSymm.mem_boundaryVertices_iff isSymm_triangleWeight]
    refine ⟨by decide, 0, h0S, ?_⟩
    simp [triangleWeight]
  have hadm := neumannEigenfunction₁_mem_admissibleSet isSymm_triangleWeight
    triangleWeight_nonneg hd hS
  obtain ⟨hint, hnb, _⟩ := neumann_eigenfunction₁_main isSymm_triangleWeight
    triangleWeight_nonneg hd hS
  let f₀ := neumannEigenfunction₁ triangleWeight landmarkPair
  let v0 : extendedVertices triangleWeight landmarkPair := ⟨0, mem_extendedVertices_of_mem h0S⟩
  let v1 : extendedVertices triangleWeight landmarkPair := ⟨1, mem_extendedVertices_of_mem h1S⟩
  let v2 : extendedVertices triangleWeight landmarkPair :=
    ⟨2, mem_extendedVertices_of_mem_boundary h2B⟩
  have hsum_S : ∀ φ : landmarkPair → ℝ,
      ∑ x : landmarkPair, φ x = φ ⟨0, h0S⟩ + φ ⟨1, h1S⟩ := by
    intro φ
    have huniv : (Finset.univ : Finset landmarkPair) = {⟨0, h0S⟩, ⟨1, h1S⟩} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp [landmarkPair] at hx <;> simp
    rw [huniv, Finset.sum_pair (by simp [Subtype.ext_iff])]
  have hsum_V : ∀ ψ : extendedVertices triangleWeight landmarkPair → ℝ,
      ∑ x : extendedVertices triangleWeight landmarkPair, ψ x = ψ v0 + ψ v1 + ψ v2 := by
    intro ψ
    have huniv : (Finset.univ : Finset (extendedVertices triangleWeight landmarkPair)) =
        {v0, v1, v2} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp [v0, v1, v2]
    rw [huniv, Finset.sum_insert (by simp [v0, v1, v2, Subtype.ext_iff]),
      Finset.sum_pair (by simp [v1, v2, Subtype.ext_iff]), add_assoc]
  have horth := (isOrthogonalToDegree_iff_sum _ _ f₀).mp hadm.2
  rw [hsum_S] at horth
  change f₀ v0 * vertexDegree triangleWeight 0 + f₀ v1 * vertexDegree triangleWeight 1 = 0 at horth
  rw [vertexDegree_triangleWeight 0, vertexDegree_triangleWeight 1] at horth
  have hf1 : f₀ v1 = -f₀ v0 := by linarith
  have hf0_ne : f₀ v0 ≠ 0 := by
    intro h0
    apply hadm.1
    ext ⟨x, hx⟩
    fin_cases x
    · exact h0
    · change f₀ v1 = 0
      linarith
    · simp [landmarkPair] at hx
  have hnb2 := (satisfiesNeumannBoundary_def _ _ f₀).mp hnb ⟨2, h2B⟩
  rw [hsum_S] at hnb2
  change triangleWeight 2 0 * (f₀ v2 - f₀ v0) + triangleWeight 2 1 * (f₀ v2 - f₀ v1) = 0 at hnb2
  have hw20 : triangleWeight 2 0 = 1 := by simp [triangleWeight]
  have hw21 : triangleWeight 2 1 = 1 := by simp [triangleWeight]
  rw [hw20, hw21, hf1] at hnb2
  have hf2 : f₀ v2 = 0 := by linarith
  have hint0 := hint ⟨0, h0S⟩
  rw [lapMatrix_mulVec_apply,
    vertexDegree_subgraphWeight_extendedVertices isSymm_triangleWeight triangleWeight_nonneg
      ⟨0, h0S⟩,
    hsum_V] at hint0
  change vertexDegree triangleWeight 0 * f₀ v0 -
      (subgraphWeight triangleWeight _ v0 v0 * f₀ v0 +
        subgraphWeight triangleWeight _ v0 v1 * f₀ v1 +
        subgraphWeight triangleWeight _ v0 v2 * f₀ v2) =
      neumannEigenvalue₁ triangleWeight landmarkPair *
        vertexDegree triangleWeight 0 * f₀ v0 at hint0
  simp only [subgraphWeight_apply, vertexDegree_triangleWeight, hf1, hf2] at hint0
  have hw00 : triangleWeight 0 0 = 0 := by simp [triangleWeight]
  have hw01 : triangleWeight 0 1 = 1 := by simp [triangleWeight]
  have hw02 : triangleWeight 0 2 = 1 := by simp [triangleWeight]
  rw [hw00, hw01, hw02] at hint0
  have hmul : (neumannEigenvalue₁ triangleWeight landmarkPair * 2 - 3) * f₀ v0 = 0 := by linarith
  have hlam : neumannEigenvalue₁ triangleWeight landmarkPair = 3 / 2 := by
    have hlin := (mul_eq_zero.mp hmul).resolve_right hf0_ne
    linarith
  exact ⟨triangleWeight, landmarkPair, isSymm_triangleWeight, triangleWeight_nonneg, hd, hS,
    ⟨2, h2B⟩, hlam, hadm, hnb, hint⟩

end BenchmarkExample

end Papers.arxiv_2502_06689
