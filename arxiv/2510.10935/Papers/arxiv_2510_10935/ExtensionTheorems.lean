module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Extensions of Operator-Valued
   Kernels on $\mathbb{F}^{+}_{d}$", arXiv:2510.10935v3, https://arxiv.org/abs/2510.10935v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.RowContraction
public import Mathlib.Algebra.Star.StarProjection
public import Papers.arxiv_2510_10935.KolmogorovModel

/-!
# Cuntz–Toeplitz Realizations and Kernel Extension Theorems

This module formalizes Section 3 (Existence and Boundary Agreement) of James Tian's preprint
*Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$* (`arXiv:2510.10935v3`):

* **Cuntz–Toeplitz realization kernels** (`cuntzToeplitzKernel`, `HasCuntzToeplitzRealization`):
  kernels of the form $\widetilde{K}(\alpha, \beta) = W^{*} S^{\alpha} P (S^{\beta})^{*} W$, where
  $S = (S_1, \dots, S_d)$ is a row isometry with orthogonal ranges on a Hilbert space
  $\mathcal{K}$, $P$ is an orthogonal projection on $\mathcal{K}$, and $W : H \to \mathcal{K}$ is
  bounded; proof of global positive definiteness (`isPosDefKernel_cuntzToeplitzKernel`).
* **Coextension-to-extension engine**: given a column contraction $C$ on $H^{(N-1)}_{K}$ extending
  the interior shift action on $\Lambda_{N-2}$ and any row-isometric coextension $(S, J)$ of $C$,
  setting $P = J J^{*}$ and $W = J V_{\emptyset}$ produces a global positive-definite,
  shift-dominated interior extension $\widetilde{K} \in E_{\mathrm{int}}(K)$
  (`isInteriorExtension_cuntzToeplitzKernel_of_coextension`).
* **Existence with interior preservation**: whenever $1 \le N$, $K$ is positive definite on
  $\Lambda_N$, and $K_{\Sigma} \le K$ on $\Lambda_{N-1}$, $E_{\mathrm{int}}(K)$ is nonempty and
  contains an extension admitting a Cuntz–Toeplitz realization
  (`exists_interiorExtension_with_cuntzToeplitz`, `nonempty_interiorExtensions`).
* **Boundary extension criterion**: whenever $1 \le N$, $K$ is positive definite on $\Lambda_N$,
  and the boundary data of $K$ at level $N$ are shift consistent, $E_{\mathrm{bd}}(K)$ is
  nonempty and contains an extension admitting a Cuntz–Toeplitz realization
  (`exists_boundaryExtension_with_cuntzToeplitz`, `nonempty_boundaryExtensions`).

## Main declarations

* `Papers.arxiv_2510_10935.cuntzToeplitzKernel`, `HasCuntzToeplitzRealization`,
  `isPosDefKernel_cuntzToeplitzKernel`, `isPosDefKernel_of_hasCuntzToeplitzRealization`
* `Papers.arxiv_2510_10935.isStarProjection_comp_adjoint_of_isometry`,
  `cuntzToeplitzKernel_eq_of_coextension`, `inner_cuntzToeplitzKernel_of_coextension`,
  `isShiftDominatedOn_cuntzToeplitzKernel_of_coextension`,
  `wordOp_wordRev_interiorCanonVec_one`, `eqOn_interiorWords_cuntzToeplitzKernel_of_coextension`,
  `isInteriorExtension_cuntzToeplitzKernel_of_coextension`
* `Papers.arxiv_2510_10935.exists_interiorExtension_with_cuntzToeplitz`,
  `nonempty_interiorExtensions`
* `Papers.arxiv_2510_10935.exists_boundaryExtension_with_cuntzToeplitz`,
  `nonempty_boundaryExtensions`

## Source correspondence

* Section 3 of `arXiv:2510.10935v3`:
  - Theorem 3.1 (Existence with interior preservation):
    `cuntzToeplitzKernel`, `HasCuntzToeplitzRealization`, `isPosDefKernel_cuntzToeplitzKernel`,
    `exists_interiorExtension_with_cuntzToeplitz`, `nonempty_interiorExtensions`.
  - Theorem 3.2 (Boundary extension criterion):
    `exists_boundaryExtension_with_cuntzToeplitz`, `nonempty_boundaryExtensions`.
    The auxiliary hypothesis $K_{\Sigma} \le K$ on $\Lambda_{N-1}$ in the source statement is
    deduced automatically from shift consistency via
    `isShiftDominatedOn_of_isShiftConsistent` (yielding a strictly stronger formal statement).
-/

@[expose] public section

namespace Papers.arxiv_2510_10935

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ComplexConjugate InnerProduct InnerProductSpace

universe u

/-! ### Cuntz–Toeplitz realization kernels -/

section CuntzToeplitzKernel

variable {d : ℕ} {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The Cuntz–Toeplitz realization kernel
$\widetilde{K}(\alpha, \beta) = W^{*} S^{\alpha} P (S^{\beta})^{*} W$ associated with operators
$S = (S_1, \dots, S_d)$ on $\mathcal{K}$, $P : \mathcal{K} \to \mathcal{K}$, and
$W : H \to \mathcal{K}$. -/
noncomputable def cuntzToeplitzKernel (S : Fin d → K →L[ℂ] K) (P : K →L[ℂ] K)
    (W : H →L[ℂ] K) (α β : FreeWord d) : H →L[ℂ] H :=
  (W†) ∘L OperatorDilation.wordOp S α ∘L P ∘L ((OperatorDilation.wordOp S β)†) ∘L W

lemma cuntzToeplitzKernel_def (S : Fin d → K →L[ℂ] K) (P : K →L[ℂ] K)
    (W : H →L[ℂ] K) (α β : FreeWord d) :
    cuntzToeplitzKernel S P W α β =
      (W†) ∘L OperatorDilation.wordOp S α ∘L P ∘L ((OperatorDilation.wordOp S β)†) ∘L W :=
  rfl

@[simp, grind =]
theorem cuntzToeplitzKernel_apply (S : Fin d → K →L[ℂ] K) (P : K →L[ℂ] K)
    (W : H →L[ℂ] K) (α β : FreeWord d) (u : H) :
    cuntzToeplitzKernel S P W α β u =
      (W†) (OperatorDilation.wordOp S α (P (((OperatorDilation.wordOp S β)†) (W u)))) :=
  rfl

/-- An orthogonal projection `P` satisfies `P† ∘L P = P`. -/
theorem adjoint_comp_self_of_isStarProjection {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    (P†) ∘L P = P := by
  have hP_adj : P† = P := hP.isSelfAdjoint.adjoint_eq
  have hP_idem : P ∘L P = P := hP.isIdempotentElem
  rw [hP_adj, hP_idem]

/-- Pairing formula for a Cuntz–Toeplitz kernel when `P` is an orthogonal projection:
$\langle u, W^{*} S^{\alpha} P (S^{\beta})^{*} W v \rangle_H =
\langle P (S^{\alpha})^{*} W u, P (S^{\beta})^{*} W v \rangle_{\mathcal{K}}$. -/
theorem inner_cuntzToeplitzKernel_of_isStarProjection (S : Fin d → K →L[ℂ] K)
    {P : K →L[ℂ] K} (hP : IsStarProjection P) (W : H →L[ℂ] K)
    (α β : FreeWord d) (u v : H) :
    ⟪u, cuntzToeplitzKernel S P W α β v⟫_ℂ =
      ⟪P (((OperatorDilation.wordOp S α)†) (W u)),
        P (((OperatorDilation.wordOp S β)†) (W v))⟫_ℂ := by
  rw [cuntzToeplitzKernel_apply, adjoint_inner_right]
  rw [← adjoint_inner_left (OperatorDilation.wordOp S α)]
  nth_rw 1 [← adjoint_comp_self_of_isStarProjection hP]
  rw [comp_apply, adjoint_inner_right]

/-- Any Cuntz–Toeplitz kernel with an orthogonal projection `P` is globally positive definite. -/
theorem isPosDefKernel_cuntzToeplitzKernel (S : Fin d → K →L[ℂ] K)
    {P : K →L[ℂ] K} (hP : IsStarProjection P) (W : H →L[ℂ] K) :
    IsPosDefKernel (cuntzToeplitzKernel S P W) := by
  intro m α _ u
  let y : K := ∑ j : Fin m, P (((OperatorDilation.wordOp S (α j))†) (W (u j)))
  have hsum :
      ∑ j : Fin m, ∑ k : Fin m, ⟪u j, cuntzToeplitzKernel S P W (α j) (α k) (u k)⟫_ℂ =
        ⟪y, y⟫_ℂ := by
    dsimp only [y]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact inner_cuntzToeplitzKernel_of_isStarProjection S hP W (α j) (α k) (u j) (u k)
  rw [hsum, inner_self_eq_norm_sq_to_K]
  simp

end CuntzToeplitzKernel

section CuntzToeplitzRealization

/-- A global kernel $\widetilde{K} : \mathbb{F}^{+}_{d} \times \mathbb{F}^{+}_{d} \to L(H)$
admits a **Cuntz–Toeplitz realization** if there exist a Hilbert space $\mathcal{K}$, a row
isometry $S = (S_1, \dots, S_d)$ on $\mathcal{K}$ with orthogonal ranges, an orthogonal
projection $P$ on $\mathcal{K}$, and a bounded linear map $W : H \to \mathcal{K}$ such that
$\widetilde{K}(\alpha, \beta) = W^{*} S^{\alpha} P (S^{\beta})^{*} W$ for all
$\alpha, \beta \in \mathbb{F}^{+}_{d}$. -/
def HasCuntzToeplitzRealization {d : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) : Prop :=
  ∃ (Kspace : Type u) (_ : NormedAddCommGroup Kspace) (_ : InnerProductSpace ℂ Kspace)
    (_ : CompleteSpace Kspace) (S : Fin d → Kspace →L[ℂ] Kspace)
    (P : Kspace →L[ℂ] Kspace) (W : H →L[ℂ] Kspace),
    OperatorDilation.IsRowIsometry S ∧ IsStarProjection P ∧
      ∀ α β, Ktilde α β = cuntzToeplitzKernel S P W α β

lemma hasCuntzToeplitzRealization_def {d : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    HasCuntzToeplitzRealization Ktilde ↔
      ∃ (Kspace : Type u) (_ : NormedAddCommGroup Kspace) (_ : InnerProductSpace ℂ Kspace)
        (_ : CompleteSpace Kspace) (S : Fin d → Kspace →L[ℂ] Kspace)
        (P : Kspace →L[ℂ] Kspace) (W : H →L[ℂ] Kspace),
        OperatorDilation.IsRowIsometry S ∧ IsStarProjection P ∧
          ∀ α β, Ktilde α β = cuntzToeplitzKernel S P W α β :=
  Iff.rfl

theorem hasCuntzToeplitzRealization_iff {d : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    HasCuntzToeplitzRealization Ktilde ↔
      ∃ (Kspace : Type u) (_ : NormedAddCommGroup Kspace) (_ : InnerProductSpace ℂ Kspace)
        (_ : CompleteSpace Kspace) (S : Fin d → Kspace →L[ℂ] Kspace)
        (P : Kspace →L[ℂ] Kspace) (W : H →L[ℂ] Kspace),
        OperatorDilation.IsRowIsometry S ∧ IsStarProjection P ∧
          ∀ α β, Ktilde α β = cuntzToeplitzKernel S P W α β :=
  Iff.rfl

/-- Every kernel admitting a Cuntz–Toeplitz realization is globally positive definite. -/
theorem isPosDefKernel_of_hasCuntzToeplitzRealization {d : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (h : HasCuntzToeplitzRealization Ktilde) :
    IsPosDefKernel Ktilde := by
  obtain ⟨Kspace, _, _, _, S, P, W, _, hP, hKtilde⟩ := h
  have hfn : Ktilde = cuntzToeplitzKernel S P W := by
    ext α β u
    exact congrArg (fun L : H →L[ℂ] H ↦ L u) (hKtilde α β)
  rw [hfn]
  exact isPosDefKernel_cuntzToeplitzKernel S hP W

end CuntzToeplitzRealization

/-! ### Coextension-to-kernel-extension engine -/

section CoextensionEngine

private lemma operatorDilation_wordRev_eq {d : ℕ} (α : FreeWord d) :
    OperatorDilation.wordRev α = wordRev α := by
  induction α using FreeMonoid.inductionOn' with
  | one => rw [OperatorDilation.wordRev_one, wordRev_one]
  | of_mul i γ ih => rw [OperatorDilation.wordRev_of_mul, wordRev_of_mul, ih]

/-- For any linear isometry $J : E \to \mathcal{K}$ between Hilbert spaces, $P = J J^{*}$ is an
orthogonal projection on $\mathcal{K}$. -/
theorem isStarProjection_comp_adjoint_of_isometry {E Kspace : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Kspace] [InnerProductSpace ℂ Kspace] [CompleteSpace Kspace]
    (J : E →ₗᵢ[ℂ] Kspace) :
    IsStarProjection (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†) where
  isIdempotentElem := by
    change (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†) ∘L
        (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†) =
      J.toContinuousLinearMap ∘L J.toContinuousLinearMap†
    rw [comp_assoc, ← comp_assoc (J.toContinuousLinearMap†), J.adjoint_comp_self,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]

/-- **Dilation kernel reduction**: when $(S, J)$ coextends $C$ (i.e., $S_i^{*} J = J C_i$ for
all $i$), the Cuntz–Toeplitz kernel with $P = J J^{*}$ and $W = J V$ simplifies for all
$\alpha, \beta \in \mathbb{F}^{+}_{d}$ to
$V^{*} (C^{\tilde{\alpha}})^{*} C^{\tilde{\beta}} V$. -/
theorem cuntzToeplitzKernel_eq_of_coextension {d : ℕ} {H E Kspace : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Kspace] [InnerProductSpace ℂ Kspace] [CompleteSpace Kspace]
    {C : Fin d → E →L[ℂ] E} {S : Fin d → Kspace →L[ℂ] Kspace}
    {J : E →ₗᵢ[ℂ] Kspace} (V : H →L[ℂ] E)
    (hco : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L C i)
    (α β : FreeWord d) :
    cuntzToeplitzKernel S (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†)
        (J.toContinuousLinearMap ∘L V) α β =
      (V†) ∘L ((OperatorDilation.wordOp C (wordRev α))†) ∘L
        OperatorDilation.wordOp C (wordRev β) ∘L V := by
  have h1 :
      J.toContinuousLinearMap† ∘L OperatorDilation.wordOp S α ∘L J.toContinuousLinearMap =
        (OperatorDilation.wordOp C (wordRev α))† := by
    rw [← operatorDilation_wordRev_eq]
    exact OperatorDilation.adjoint_comp_wordOp_comp_of_isometry hco α
  have h2 :
      J.toContinuousLinearMap† ∘L ((OperatorDilation.wordOp S β)†) ∘L J.toContinuousLinearMap =
        OperatorDilation.wordOp C (wordRev β) := by
    rw [OperatorDilation.wordOp_reverse_adjoint hco β, operatorDilation_wordRev_eq,
      ← comp_assoc, J.adjoint_comp_self, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  rw [cuntzToeplitzKernel_def, adjoint_comp]
  calc
    ((V†) ∘L J.toContinuousLinearMap†) ∘L OperatorDilation.wordOp S α ∘L
        (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†) ∘L
        ((OperatorDilation.wordOp S β)†) ∘L (J.toContinuousLinearMap ∘L V)
      = (V†) ∘L (J.toContinuousLinearMap† ∘L OperatorDilation.wordOp S α ∘L
          J.toContinuousLinearMap) ∘L
          (J.toContinuousLinearMap† ∘L ((OperatorDilation.wordOp S β)†) ∘L
            J.toContinuousLinearMap) ∘L V := by
        simp only [comp_assoc]
    _ = (V†) ∘L ((OperatorDilation.wordOp C (wordRev α))†) ∘L
          OperatorDilation.wordOp C (wordRev β) ∘L V := by
        rw [h1, h2]

/-- Reproducing inner-product identity for a Cuntz–Toeplitz kernel constructed from a
coextension $(S, J)$ of $C$: for all $\alpha, \beta \in \mathbb{F}^{+}_{d}$ and $u, v \in H$,
$\langle u, \widetilde{K}(\alpha, \beta) v \rangle_H =
\langle C^{\tilde{\alpha}} V u, C^{\tilde{\beta}} V v \rangle_E$. -/
theorem inner_cuntzToeplitzKernel_of_coextension {d : ℕ} {H E Kspace : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Kspace] [InnerProductSpace ℂ Kspace] [CompleteSpace Kspace]
    {C : Fin d → E →L[ℂ] E} {S : Fin d → Kspace →L[ℂ] Kspace}
    {J : E →ₗᵢ[ℂ] Kspace} (V : H →L[ℂ] E)
    (hco : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L C i)
    (α β : FreeWord d) (u v : H) :
    ⟪u, cuntzToeplitzKernel S (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†)
        (J.toContinuousLinearMap ∘L V) α β v⟫_ℂ =
      ⟪OperatorDilation.wordOp C (wordRev α) (V u),
        OperatorDilation.wordOp C (wordRev β) (V v)⟫_ℂ := by
  rw [cuntzToeplitzKernel_eq_of_coextension V hco, comp_apply, comp_apply, comp_apply,
    adjoint_inner_right, adjoint_inner_right]

/-- Whenever $C = (C_1, \dots, C_d)$ is a column contraction on $E$ and $(S, J)$ coextends $C$,
the induced Cuntz–Toeplitz kernel $\widetilde{K}$ satisfies global shift dominance
$\widetilde{K}_{\Sigma} \le \widetilde{K}$ on $\mathbb{F}^{+}_{d}$. -/
theorem isShiftDominatedOn_cuntzToeplitzKernel_of_coextension {d : ℕ} {H E Kspace : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Kspace] [InnerProductSpace ℂ Kspace] [CompleteSpace Kspace]
    {C : Fin d → E →L[ℂ] E} (hC_col : OperatorDilation.IsColumnContraction C)
    {S : Fin d → Kspace →L[ℂ] Kspace} {J : E →ₗᵢ[ℂ] Kspace} (V : H →L[ℂ] E)
    (hco : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L C i) :
    IsShiftDominatedOn Set.univ
      (cuntzToeplitzKernel S (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†)
        (J.toContinuousLinearMap ∘L V)) := by
  let Ktilde :=
    cuntzToeplitzKernel S (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†)
      (J.toContinuousLinearMap ∘L V)
  intro m α _ u
  let z : E := ∑ j : Fin m, OperatorDilation.wordOp C (wordRev (α j)) (V (u j))
  have hK :
      ∑ j : Fin m, ∑ k : Fin m, ⟪u j, Ktilde (α j) (α k) (u k)⟫_ℂ = ⟪z, z⟫_ℂ := by
    dsimp only [z]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact inner_cuntzToeplitzKernel_of_coextension V hco (α j) (α k) (u j) (u k)
  have hS :
      ∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel Ktilde (α j) (α k) (u k)⟫_ℂ =
        ∑ i : Fin d, ⟪C i z, C i z⟫_ℂ := by
    simp_rw [inner_shiftedKernel_right]
    calc
      ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
          ⟪u j, Ktilde (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ
        = ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin m,
            ⟪u j, Ktilde (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
            ⟪u j, Ktilde (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ :=
          Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
            ⟪C i (OperatorDilation.wordOp C (wordRev (α j)) (V (u j))),
              C i (OperatorDilation.wordOp C (wordRev (α k)) (V (u k)))⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_cuntzToeplitzKernel_of_coextension V hco]
          simp_rw [wordRev_mul_of, OperatorDilation.wordOp_of_mul, comp_apply]
      _ = ∑ i : Fin d, ⟪C i z, C i z⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [z]
          simp_rw [map_sum, sum_inner, inner_sum]
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  change (∑ j : Fin m, ∑ k : Fin m, ⟪u j, Ktilde (α j) (α k) (u k)⟫_ℂ) -
      (∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel Ktilde (α j) (α k) (u k)⟫_ℂ) ≥ 0
  rw [hK, hS]
  simp_rw [inner_self_eq_norm_sq_to_K]
  have hle : ∑ i : Fin d, ‖C i z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    (OperatorDilation.isColumnContraction_iff_sum_norm_sq_le C).mp hC_col z
  have hleC : ((∑ i : Fin d, ‖C i z‖ ^ 2 : ℝ) : ℂ) ≤ ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    Complex.real_le_real.mpr hle
  push_cast at hleC
  exact sub_nonneg.mpr hleC

private lemma exists_mul_of_wordLength_pos {d : ℕ} {γ : FreeWord d} (hγ : 0 < wordLength γ) :
    ∃ (η : FreeWord d) (i : Fin d), γ = η * FreeMonoid.of i ∧ wordLength η + 1 = wordLength γ := by
  rcases hrev : γ.toList.reverse with _ | ⟨i, ts⟩
  · have hzero : γ.toList = [] := by
      simpa using congrArg List.reverse hrev
    have hlen : wordLength γ = 0 := by
      rw [wordLength_def, hzero, List.length_nil]
    omega
  · refine ⟨FreeMonoid.ofList ts.reverse, i, ?_, ?_⟩
    · ext1
      have hlist : γ.toList = (i :: ts).reverse := by
        simpa using congrArg List.reverse hrev
      rw [hlist, List.reverse_cons]
      simp
    · have hlen : γ.toList.reverse.length = (i :: ts).length := congrArg List.length hrev
      rw [wordLength_def, wordLength_def, FreeMonoid.toList_ofList, List.length_reverse]
      rw [List.length_reverse, List.length_cons] at hlen
      exact hlen.symm

/-- Iterated action on interior words: if $C_i V_{\alpha} = V_{\alpha i}$ for all
$\alpha \in \Lambda_{N-2}$, then $C^{\tilde{\gamma}} V_{\emptyset} u = V_{\gamma} u$ for every
$\gamma \in \Lambda_{N-1}$ and $u \in H$. -/
theorem wordOp_wordRev_interiorCanonVec_one {d N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hN : 1 ≤ N)
    (hK : IsPosDefKernelOn (ballWords d N) K)
    {C : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hC_step : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      C i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
        interiorCanonVec hK (α * FreeMonoid.of i)
          (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u)
    {γ : FreeWord d} (hγ : γ ∈ interiorWords d N) (u : H) :
    OperatorDilation.wordOp C (wordRev γ)
        (interiorCanonVec hK 1 (one_mem_interiorWords hN) u) =
      interiorCanonVec hK γ hγ u := by
  have main : ∀ (n : ℕ) (γ : FreeWord d) (hlen : wordLength γ = n)
      (hγ : γ ∈ interiorWords d N),
      OperatorDilation.wordOp C (wordRev γ)
          (interiorCanonVec hK 1 (one_mem_interiorWords hN) u) =
        interiorCanonVec hK γ hγ u := by
    intro n
    induction n with
    | zero =>
      intro γ hlen hγ
      have hγ1 : γ = 1 := wordLength_eq_zero_iff.mp hlen
      subst hγ1
      rw [wordRev_one, OperatorDilation.wordOp_one, one_apply_eq_self]
    | succ k ih =>
      intro γ hlen hγ
      obtain ⟨η, i, rfl, hlen'⟩ :=
        exists_mul_of_wordLength_pos (by omega : 0 < wordLength γ)
      have hη_len : wordLength η = k := by omega
      have hη_dbl : η ∈ doubleInteriorWords d N := by
        simp only [mem_interiorWords_iff, mem_doubleInteriorWords_iff, wordLength_mul_of]
          at hγ ⊢
        omega
      have hη_int : η ∈ interiorWords d N := doubleInteriorWords_subset_interiorWords d N hη_dbl
      rw [wordRev_mul_of, OperatorDilation.wordOp_of_mul, comp_apply, ih η hη_len hη_int]
      exact hC_step i η hη_dbl u
  exact main (wordLength γ) γ rfl hγ

/-- Interior agreement on $\Lambda_{N-1} \times \Lambda_{N-1}$ for a Cuntz–Toeplitz kernel
induced by a coextension $(S, J)$ of $C$. -/
theorem eqOn_interiorWords_cuntzToeplitzKernel_of_coextension {d N : ℕ} {H Kspace : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Kspace] [InnerProductSpace ℂ Kspace] [CompleteSpace Kspace]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hN : 1 ≤ N)
    (hK : IsPosDefKernelOn (ballWords d N) K)
    {C : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hC_step : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      C i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
        interiorCanonVec hK (α * FreeMonoid.of i)
          (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u)
    {S : Fin d → Kspace →L[ℂ] Kspace} {J : interiorSpace hK →ₗᵢ[ℂ] Kspace}
    (hco : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L C i)
    {α : FreeWord d} (hα : α ∈ interiorWords d N)
    {β : FreeWord d} (hβ : β ∈ interiorWords d N) :
    cuntzToeplitzKernel S (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†)
        (J.toContinuousLinearMap ∘L interiorCanonVec hK 1 (one_mem_interiorWords hN)) α β =
      K α β := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inner_cuntzToeplitzKernel_of_coextension _ hco,
    wordOp_wordRev_interiorCanonVec_one hN hK hC_step hα u,
    wordOp_wordRev_interiorCanonVec_one hN hK hC_step hβ v,
    inner_interiorCanonVec]

/-- Combining positive definiteness, interior agreement, and global shift dominance for any
coextension $(S, J)$ of a step-compatible column contraction $C$ on $H^{(N-1)}_{K}$. -/
theorem isInteriorExtension_cuntzToeplitzKernel_of_coextension {d N : ℕ} {H Kspace : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Kspace] [InnerProductSpace ℂ Kspace] [CompleteSpace Kspace]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hN : 1 ≤ N)
    (hK : IsPosDefKernelOn (ballWords d N) K)
    {C : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hC_col : OperatorDilation.IsColumnContraction C)
    (hC_step : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      C i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
        interiorCanonVec hK (α * FreeMonoid.of i)
          (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u)
    {S : Fin d → Kspace →L[ℂ] Kspace} {J : interiorSpace hK →ₗᵢ[ℂ] Kspace}
    (hco : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L C i) :
    IsInteriorExtension K N
      (cuntzToeplitzKernel S (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†)
        (J.toContinuousLinearMap ∘L interiorCanonVec hK 1 (one_mem_interiorWords hN))) :=
  ⟨isPosDefKernel_cuntzToeplitzKernel S (isStarProjection_comp_adjoint_of_isometry J) _,
    fun _ hα _ hβ ↦
      eqOn_interiorWords_cuntzToeplitzKernel_of_coextension hN hK hC_step hco hα hβ,
    isShiftDominatedOn_cuntzToeplitzKernel_of_coextension hC_col _ hco⟩

end CoextensionEngine

/-! ### Existence with interior preservation (Theorem 3.1) -/

section InteriorExistence

/-- **Existence with interior preservation**: if $1 \le N$,
$K : \Lambda_N \times \Lambda_N \to L(H)$ is positive definite, and $K_{\Sigma} \le K$ on
$\Lambda_{N-1}$, then there exists a global positive-definite extension
$\widetilde{K} \in E_{\mathrm{int}}(K)$ admitting a Cuntz–Toeplitz realization
$\widetilde{K}(\alpha, \beta) = W^{*} S^{\alpha} P (S^{\beta})^{*} W$. -/
theorem exists_interiorExtension_with_cuntzToeplitz
    {d N : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hN : 1 ≤ N) (hK : IsPosDefKernelOn (ballWords d N) K)
    (hdom : IsShiftDominatedOn (interiorWords d N) K) :
    ∃ Ktilde ∈ interiorExtensions K N, HasCuntzToeplitzRealization Ktilde := by
  let hdom2 : IsShiftDominatedOn (doubleInteriorWords d N) K :=
    hdom.mono (doubleInteriorWords_subset_interiorWords d N)
  let B : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK := interiorShift hK hdom2
  have hB_col : OperatorDilation.IsColumnContraction B :=
    isColumnContraction_interiorShift hK hdom2
  have hB_step :
      ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
        B i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
          interiorCanonVec hK (α * FreeMonoid.of i)
            (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u :=
    fun i α hα u ↦ interiorShift_apply_canonVec_of_mem_doubleInterior hK hdom2 i hα u
  obtain ⟨Kspace, _, _, _, S, J, hS, hco⟩ :=
    OperatorDilation.frazhoBuncePopescu_dilation hB_col
  let P : Kspace →L[ℂ] Kspace := J.toContinuousLinearMap ∘L J.toContinuousLinearMap†
  let W : H →L[ℂ] Kspace :=
    J.toContinuousLinearMap ∘L interiorCanonVec hK 1 (one_mem_interiorWords hN)
  let Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H) := cuntzToeplitzKernel S P W
  refine ⟨Ktilde, ?_, ?_⟩
  · exact isInteriorExtension_cuntzToeplitzKernel_of_coextension hN hK hB_col hB_step hco
  · exact ⟨Kspace, inferInstance, inferInstance, inferInstance, S, P, W, hS,
      isStarProjection_comp_adjoint_of_isometry J, fun _ _ ↦ rfl⟩

/-- Nonemptiness of the interior extension class $E_{\mathrm{int}}(K)$ under positive definiteness
on $\Lambda_N$ and one-step shift dominance $K_{\Sigma} \le K$ on $\Lambda_{N-1}$ ($N \ge 1$). -/
theorem nonempty_interiorExtensions
    {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hN : 1 ≤ N) (hK : IsPosDefKernelOn (ballWords d N) K)
    (hdom : IsShiftDominatedOn (interiorWords d N) K) :
    (interiorExtensions K N).Nonempty := by
  obtain ⟨Ktilde, hmem, _⟩ := exists_interiorExtension_with_cuntzToeplitz hN hK hdom
  exact ⟨Ktilde, hmem⟩

end InteriorExistence

/-! ### Boundary extension criterion (Theorem 3.2) -/

section BoundaryCriterion

/-- **Boundary extension criterion**: if $1 \le N$, $K : \Lambda_N \times \Lambda_N \to L(H)$ is
positive definite, and the boundary data of $K$ at level $N$ are shift consistent (which
automatically implies $K_{\Sigma} \le K$ on $\Lambda_{N-1}$ via
`isShiftDominatedOn_of_isShiftConsistent`), then there exists a global positive-definite extension
$\widetilde{K} \in E_{\mathrm{bd}}(K)$ (so $\widetilde{K} = K$ on $\Lambda_N \times \Lambda_N$ and
$\widetilde{K}_{\Sigma} \le \widetilde{K}$ globally) admitting a Cuntz–Toeplitz realization. -/
theorem exists_boundaryExtension_with_cuntzToeplitz
    {d N : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hN : 1 ≤ N) (hK : IsPosDefKernelOn (ballWords d N) K)
    (hsc : IsShiftConsistent hK) :
    ∃ Ktilde ∈ boundaryExtensions K N, HasCuntzToeplitzRealization Ktilde := by
  obtain ⟨T, hT_col, hT_step, hT_ib, hT_bb⟩ := hsc
  obtain ⟨Kspace, _, _, _, S, J, hS, hco⟩ :=
    OperatorDilation.frazhoBuncePopescu_dilation hT_col
  let P : Kspace →L[ℂ] Kspace := J.toContinuousLinearMap ∘L J.toContinuousLinearMap†
  let V₀ : H →L[ℂ] interiorSpace hK := interiorCanonVec hK 1 (one_mem_interiorWords hN)
  let W : H →L[ℂ] Kspace := J.toContinuousLinearMap ∘L V₀
  let Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H) := cuntzToeplitzKernel S P W
  have hint : IsInteriorExtension K N Ktilde :=
    isInteriorExtension_cuntzToeplitzKernel_of_coextension hN hK hT_col hT_step hco
  have hreal : HasCuntzToeplitzRealization Ktilde :=
    ⟨Kspace, inferInstance, inferInstance, inferInstance, S, P, W, hS,
      isStarProjection_comp_adjoint_of_isometry J, fun _ _ ↦ rfl⟩
  have hword_sph :
      ∀ {γ : FreeWord d}, γ ∈ sphereWords d N →
        ∃ (γ' : FreeWord d) (i : Fin d) (hγ' : γ' ∈ interiorWords d N),
          γ = γ' * FreeMonoid.of i ∧
          ∀ u : H,
            OperatorDilation.wordOp T (wordRev γ) (V₀ u) =
              T i (interiorCanonVec hK γ' hγ' u) := by
    intro γ hγ
    have hpos : 0 < wordLength γ := by
      rw [mem_sphereWords_iff] at hγ
      omega
    obtain ⟨γ', i, rfl, hlen⟩ := exists_mul_of_wordLength_pos hpos
    have hγ' : γ' ∈ interiorWords d N := by
      rw [mem_sphereWords_iff] at hγ
      rw [mem_interiorWords_iff]
      omega
    refine ⟨γ', i, hγ', rfl, fun u ↦ ?_⟩
    rw [wordRev_mul_of, OperatorDilation.wordOp_of_mul, comp_apply,
      wordOp_wordRev_interiorCanonVec_one hN hK hT_step hγ' u]
  have hib :
      ∀ {α β : FreeWord d}, α ∈ interiorWords d N → β ∈ sphereWords d N →
        Ktilde α β = K α β := by
    intro α β hα hβ
    obtain ⟨β', j, hβ', rfl, hβ_op⟩ := hword_sph hβ
    ext v
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [inner_cuntzToeplitzKernel_of_coextension V₀ hco,
      wordOp_wordRev_interiorCanonVec_one hN hK hT_step hα u, hβ_op v]
    exact hT_ib j α hα β' hβ' u v
  have hball : ∀ α ∈ ballWords d N, ∀ β ∈ ballWords d N, Ktilde α β = K α β := by
    intro α hα β hβ
    rw [ballWords_eq_interiorWords_union_sphereWords] at hα hβ
    rcases hα with hα_int | hα_sph <;> rcases hβ with hβ_int | hβ_sph
    · exact hint.2.1 α hα_int β hβ_int
    · exact hib hα_int hβ_sph
    · have hba : Ktilde β α = K β α := hib hβ_int hα_sph
      have hKtilde_adj : (Ktilde β α)† = Ktilde α β :=
        hint.1.isHermitian_apply (Set.mem_univ β) (Set.mem_univ α)
      have hK_adj : (K β α)† = K α β :=
        hK.isHermitian_apply (interiorWords_subset_ballWords d N hβ_int)
          (sphereWords_subset_ballWords d N hα_sph)
      rw [← hKtilde_adj, ← hK_adj, hba]
    · obtain ⟨α', i, hα', rfl, hα_op⟩ := hword_sph hα_sph
      obtain ⟨β', j, hβ', rfl, hβ_op⟩ := hword_sph hβ_sph
      ext v
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [inner_cuntzToeplitzKernel_of_coextension V₀ hco, hα_op u, hβ_op v]
      exact hT_bb i j α' hα' β' hβ' u v
  exact ⟨Ktilde, ⟨hint, hball⟩, hreal⟩

/-- Nonemptiness of the boundary extension class $E_{\mathrm{bd}}(K)$ under positive definiteness
on $\Lambda_N$ and level-$N$ shift consistency ($N \ge 1$). -/
theorem nonempty_boundaryExtensions
    {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hN : 1 ≤ N) (hK : IsPosDefKernelOn (ballWords d N) K)
    (hsc : IsShiftConsistent hK) :
    (boundaryExtensions K N).Nonempty := by
  obtain ⟨Ktilde, hmem, _⟩ := exists_boundaryExtension_with_cuntzToeplitz hN hK hsc
  exact ⟨Ktilde, hmem⟩

end BoundaryCriterion

end Papers.arxiv_2510_10935
