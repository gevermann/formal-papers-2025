module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel de Roux, Zedong Peng, David E.
   Bernal Neira, "Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems",
   arXiv:2506.18265 (v1), https://arxiv.org/abs/2506.18265v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18265.Preliminaries

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Outer Approximation Algorithm for Integer Semidefinite Programs

This module formalizes under standard Lean axioms the polyhedral outer-approximation algorithm
for integer semidefinite programs (Section 3) from Daniel de Roux, Zedong Peng, and David E.
Bernal Neira, "Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems"
(`arXiv:2506.18265v1`):

1. **Polyhedral outer approximations (`IsPolyhedralOuterApprox`, `polyOuterApprox`)**: finite
   intersections of symmetric closed half-spaces containing the positive semidefinite cone, and
   the dual-cone outer approximation `P_T = {X ∈ S^n : ∀ T ∈ T, 0 ≤ ⟨T, X⟩}` with monotonicity,
   polyhedrality for finite PSD cut families, and convexity.
2. **Outer approximation and inner SDP subproblems (`OASDP(P_T)` and `SDP(X^L)`)**: feasibility,
   optimality, relaxation lower bounds, integer-assignment validity, the sandwich inequality
   `⟨C, Xhat⟩ ≤ ⟨C, X*⟩ ≤ ⟨C, X'⟩` with zero-gap global optimality certification, and the
   `ε`-tolerance optimality guarantee `eps_optimal_of_gap_le`.
3. **Lagrangian dual of the inner subproblem (`DSDP(X^L)`)**: dual feasibility, automatic symmetry
   of the dual slack `S`, weak duality `observation_1_weak_duality`, and zero-gap optimality
   certification `inner_zero_gap_optimal`.
4. **Finite-convergence duality lemma (`lemma_1_finiteSDP_part1`, `lemma_1_finiteSDP`)**: adding a
   strong-dual optimal slack `S'` at `X^L` ensures that any subsequent outer-approximation optimum
   sharing the integer entries of `X^L` achieves zero duality gap and certifies global `ISDP`
   optimality of the inner minimizer `X'`.
5. **Initialization cut set (`initCutSet`) and Algorithm 1 termination**: the rank-one cut set
   `{(e_i ± e_j)(e_i ± e_j)ᵀ}` captures the necessary PSD inequalities `2 |X_{ij}| ≤ X_{ii} +
   X_{jj}`, while monotone lower bounds (`OuterApproxIterate.obj_Xhat_mono`), non-cycling
   (`alg1_no_cycling`), and box-bound finiteness on `P.L` (`finite_validIntAssignments`) yield
   finite termination (`alg1_finite_termination`).
6. **Non-vacuity `Fin 2` witness**: a concrete non-diagonal `ISDP 2 1` demonstrating the
   non-PSD initialization relaxation optimum, positive initial gap, zero-gap inner dual cut `S'`,
   one-step gap closure, and a valid two-step `OuterApproxIterate` trace.

## Main declarations

- `IsPolyhedralOuterApprox`, `polyOuterApprox`, `posSemidef_mem_polyOuterApprox`,
  `polyOuterApprox_anti`, `isPolyhedralOuterApprox_polyOuterApprox`, `convex_polyOuterApprox`.
- `ISDP.IsOASDPFeasible`, `ISDP.IsOASDPOptimal`, `ISDP.isOASDPFeasible_of_isFeasible`,
  `ISDP.oasdp_obj_le_isdp_obj`.
- `ISDP.IsValidIntAssignment`, `ISDP.IsInnerSDPFeasible`, `ISDP.IsInnerSDPOptimal`,
  `ISDP.isFeasible_of_isInnerSDPFeasible`, `ISDP.sandwich_inequality`,
  `ISDP.eps_optimal_of_gap_le`.
- `ISDP.IsDualFeasible`, `ISDP.IsDualFeasible.isSymm`, `ISDP.dualObj`,
  `ISDP.observation_1_weak_duality`, `ISDP.inner_zero_gap_optimal`.
- `ISDP.lemma_1_finiteSDP_part1`, `ISDP.lemma_1_finiteSDP`.
- `initCutSet`, `posSemidef_of_mem_initCutSet`, `finite_initCutSet`,
  `mem_polyOuterApprox_initCutSet_iff`, `posSemidef_implies_diag_abs_bound`.
- `OuterApproxIterate`, `OuterApproxIterate.obj_Xhat_mono`, `alg1_no_cycling`,
  `finite_validIntAssignments`, `validIntAssignmentCount`, `alg1_finite_termination`.
- `outerWitnessISDP`, `outerWitness_fin_two_witness`, `outerWitnessTrace`.

## Source correspondence

Corresponds to `arxiv-format.tex`, Section `\ref{oa_sec:2}`:
- Definition 1 and `P_{\mathcal{T}}`: `IsPolyhedralOuterApprox`, `polyOuterApprox`,
  `posSemidef_mem_polyOuterApprox`, `polyOuterApprox_anti`,
  `isPolyhedralOuterApprox_polyOuterApprox`, `convex_polyOuterApprox` (clarifying that
  Definition 1 approximates the positive semidefinite cone `\mathbb{S}^n_+`).
- `\eqref{oasdp}`: `ISDP.IsOASDPFeasible`, `ISDP.IsOASDPOptimal`,
  `ISDP.isOASDPFeasible_of_isFeasible`, `ISDP.oasdp_obj_le_isdp_obj` (using the lower/upper
  bound convention `P.l ≤ X ≤ P.u` established in `Preliminaries.lean`).
- `\eqref{inner_sdp}` and Equation `(1)`: `ISDP.IsValidIntAssignment`, `ISDP.IsInnerSDPFeasible`,
  `ISDP.IsInnerSDPOptimal`, `ISDP.isFeasible_of_isInnerSDPFeasible`, `ISDP.sandwich_inequality`.
- Observation 1 (`\eqref{Dual_OA_sdp}`): `ISDP.IsDualFeasible`, `ISDP.IsDualFeasible.isSymm`,
  `ISDP.dualObj`, `ISDP.observation_1_weak_duality`, `ISDP.inner_zero_gap_optimal` (using
  `y ∈ \mathbb{R}^r` and `P.L` matching the `ISDP` data).
- Lemma 1: `ISDP.lemma_1_finiteSDP_part1`, `ISDP.lemma_1_finiteSDP`
  (with constraint index `i ∈ [r]`).
- Initialization cuts (lines 368–373): `initCutSet`, `posSemidef_of_mem_initCutSet`,
  `finite_initCutSet`, `mem_polyOuterApprox_initCutSet_iff`, `posSemidef_implies_diag_abs_bound`.
- Algorithm 1: `OuterApproxIterate`, `OuterApproxIterate.obj_Xhat_mono`,
  `ISDP.eps_optimal_of_gap_le`, `alg1_no_cycling`, `finite_validIntAssignments`,
  `alg1_finite_termination`.

## Source formula notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2506_18265

/-! ### 1. Polyhedral outer approximations of the positive semidefinite cone -/

section PolyhedralOuterApprox

/-- A set `P` of `n × n` real matrices is a polyhedral outer approximation of the positive
semidefinite cone if it contains every symmetric positive semidefinite matrix and equals a finite
intersection of closed Frobenius half-spaces within the space of symmetric matrices. -/
def IsPolyhedralOuterApprox (n : ℕ) (P : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  {X | X.IsSymm ∧ X.PosSemidef} ⊆ P ∧
    ∃ (q : ℕ) (T : Fin q → Matrix (Fin n) (Fin n) ℝ) (c : Fin q → ℝ),
      (∀ i, (T i).IsSymm) ∧
        P = {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm ∧ ∀ i, c i ≤ frobInner (T i) X}

/-- Definitional equality for `IsPolyhedralOuterApprox`. -/
lemma isPolyhedralOuterApprox_def (n : ℕ) (P : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsPolyhedralOuterApprox n P =
      ({X | X.IsSymm ∧ X.PosSemidef} ⊆ P ∧
        ∃ (q : ℕ) (T : Fin q → Matrix (Fin n) (Fin n) ℝ) (c : Fin q → ℝ),
          (∀ i, (T i).IsSymm) ∧
            P = {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm ∧ ∀ i, c i ≤ frobInner (T i) X}) := rfl

/-- Characterization of `IsPolyhedralOuterApprox`. -/
@[simp, grind =] lemma isPolyhedralOuterApprox_iff (n : ℕ)
    (P : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsPolyhedralOuterApprox n P ↔
      {X | X.IsSymm ∧ X.PosSemidef} ⊆ P ∧
        ∃ (q : ℕ) (T : Fin q → Matrix (Fin n) (Fin n) ℝ) (c : Fin q → ℝ),
          (∀ i, (T i).IsSymm) ∧
            P = {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm ∧ ∀ i, c i ≤ frobInner (T i) X} := .rfl

/-- Characterization of `IsPolyhedralOuterApprox` as a nonempty finite intersection of symmetric
half-spaces. -/
theorem isPolyhedralOuterApprox_iff_iInter (n : ℕ) (P : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsPolyhedralOuterApprox n P ↔
      {X | X.IsSymm ∧ X.PosSemidef} ⊆ P ∧
        ∃ (q : ℕ) (_ : 0 < q) (T : Fin q → Matrix (Fin n) (Fin n) ℝ) (c : Fin q → ℝ),
          (∀ i, (T i).IsSymm) ∧
            P = ⋂ i : Fin q, {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm ∧ c i ≤ frobInner (T i) X} :=
  by
  constructor
  · rintro ⟨hsub, q, T, c, hT, rfl⟩
    refine ⟨hsub, ?_⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨1, Nat.one_pos, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Matrix.isSymm_zero, ?_⟩
      ext X; simp
    · refine ⟨q, hq, T, c, hT, ?_⟩
      ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hX, h⟩ i ↦ ⟨hX, h i⟩, fun h ↦ ⟨(h ⟨0, hq⟩).1, fun i ↦ (h i).2⟩⟩
  · rintro ⟨hsub, q, hq, T, c, hT, rfl⟩
    refine ⟨hsub, q, T, c, hT, ?_⟩
    ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(h ⟨0, hq⟩).1, fun i ↦ (h i).2⟩, fun ⟨hX, h⟩ i ↦ ⟨hX, h i⟩⟩

/-- Polyhedral cone outer approximation induced by a cut family `𝒯`: symmetric matrices `X`
satisfying `0 ≤ ⟨T, X⟩` for all `T ∈ 𝒯`. -/
def polyOuterApprox {n : ℕ} (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.IsSymm ∧ ∀ T ∈ 𝒯, 0 ≤ frobInner T X}

/-- Definitional formula for `polyOuterApprox`. -/
lemma polyOuterApprox_def {n : ℕ} (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) :
    polyOuterApprox 𝒯 = {X | X.IsSymm ∧ ∀ T ∈ 𝒯, 0 ≤ frobInner T X} := rfl

/-- Membership characterization for `polyOuterApprox`. -/
@[simp, grind =] lemma mem_polyOuterApprox_iff {n : ℕ}
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ polyOuterApprox 𝒯 ↔ X.IsSymm ∧ ∀ T ∈ 𝒯, 0 ≤ frobInner T X := .rfl

/-- Every positive semidefinite matrix lies in `polyOuterApprox 𝒯` whenever all cuts in `𝒯` are
positive semidefinite. -/
theorem posSemidef_mem_polyOuterApprox {n : ℕ} {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    X ∈ polyOuterApprox 𝒯 :=
  ⟨Matrix.isHermitian_iff_isSymm.mp hX.isHermitian,
    fun T hT ↦ frobInner_nonneg (h𝒯 T hT) hX⟩

/-- Antitonicity of `polyOuterApprox`: enlarging the cut family shrinks the outer approximation. -/
theorem polyOuterApprox_anti {n : ℕ} {𝒯₁ 𝒯₂ : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h : 𝒯₁ ⊆ 𝒯₂) : polyOuterApprox 𝒯₂ ⊆ polyOuterApprox 𝒯₁ :=
  fun _ ⟨hX, hcut⟩ ↦ ⟨hX, fun T hT ↦ hcut T (h hT)⟩

/-- Membership characterization for inserting one cut into `polyOuterApprox`. -/
lemma mem_polyOuterApprox_insert_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ polyOuterApprox (insert S 𝒯) ↔ 0 ≤ frobInner S X ∧ X ∈ polyOuterApprox 𝒯 := by
  simp only [mem_polyOuterApprox_iff, Set.mem_insert_iff, forall_eq_or_imp]; tauto

/-- When `𝒯` is a finite set of positive semidefinite matrices, `polyOuterApprox 𝒯` is a
polyhedral outer approximation of the positive semidefinite cone. -/
theorem isPolyhedralOuterApprox_polyOuterApprox {n : ℕ}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (hfin : 𝒯.Finite)
    (hpsd : ∀ T ∈ 𝒯, T.PosSemidef) : IsPolyhedralOuterApprox n (polyOuterApprox 𝒯) := by
  classical
  let _ : Fintype 𝒯 := hfin.fintype
  let e : 𝒯 ≃ Fin (Fintype.card 𝒯) := Fintype.equivFin 𝒯
  refine ⟨fun X ⟨_, hX⟩ ↦ posSemidef_mem_polyOuterApprox hpsd hX,
    Fintype.card 𝒯, fun i ↦ (e.symm i).1, fun _ ↦ 0,
    fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hpsd _ (e.symm i).2).isHermitian, ?_⟩
  ext X
  simp only [mem_polyOuterApprox_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h _ (e.symm i).2, fun h T hT ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (e ⟨T, hT⟩)

/-- For any cut family `𝒯`, `polyOuterApprox 𝒯` is convex. -/
theorem convex_polyOuterApprox {n : ℕ} (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Convex ℝ (polyOuterApprox 𝒯) := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb _
  refine ⟨(hX₁.1.smul a).add (hX₂.1.smul b), fun T hT ↦ ?_⟩
  rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right]
  exact add_nonneg (mul_nonneg ha (hX₁.2 T hT)) (mul_nonneg hb (hX₂.2 T hT))

end PolyhedralOuterApprox

/-! ### 2. Linear outer approximation `OASDP(P_T)` -/

section OasdpSection

/-- Feasibility of `X` for the linear outer-approximation program `OASDP(P_T)` associated with an
`ISDP n r` and cut set `𝒯`. -/
def ISDP.IsOASDPFeasible {n r : ℕ} (P : ISDP n r)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ polyOuterApprox 𝒯 ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
    ∀ p ∈ P.L, P.l p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ P.u p.1 p.2 ∧
      ∃ z : ℤ, X p.1 p.2 = (z : ℝ)

/-- Definitional equality for `ISDP.IsOASDPFeasible`. -/
lemma ISDP.isOASDPFeasible_def {n r : ℕ} (P : ISDP n r)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsOASDPFeasible 𝒯 X =
      (X ∈ polyOuterApprox 𝒯 ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
        ∀ p ∈ P.L, P.l p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ P.u p.1 p.2 ∧
          ∃ z : ℤ, X p.1 p.2 = (z : ℝ)) := rfl

/-- Characterization of `ISDP.IsOASDPFeasible`. -/
@[simp, grind =] lemma ISDP.isOASDPFeasible_iff {n r : ℕ} (P : ISDP n r)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsOASDPFeasible 𝒯 X ↔
      X ∈ polyOuterApprox 𝒯 ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
        ∀ p ∈ P.L, P.l p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ P.u p.1 p.2 ∧
          ∃ z : ℤ, X p.1 p.2 = (z : ℝ) := .rfl

/-- Optimality of `X` for the linear outer-approximation program `OASDP(P_T)`. -/
def ISDP.IsOASDPOptimal {n r : ℕ} (P : ISDP n r)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsOASDPFeasible 𝒯 X ∧ ∀ X', P.IsOASDPFeasible 𝒯 X' → P.obj X ≤ P.obj X'

/-- Definitional equality for `ISDP.IsOASDPOptimal`. -/
lemma ISDP.isOASDPOptimal_def {n r : ℕ} (P : ISDP n r)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsOASDPOptimal 𝒯 X =
      (P.IsOASDPFeasible 𝒯 X ∧ ∀ X', P.IsOASDPFeasible 𝒯 X' → P.obj X ≤ P.obj X') := rfl

/-- Characterization of `ISDP.IsOASDPOptimal`. -/
@[simp, grind =] lemma ISDP.isOASDPOptimal_iff {n r : ℕ} (P : ISDP n r)
    (𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsOASDPOptimal 𝒯 X ↔
      P.IsOASDPFeasible 𝒯 X ∧ ∀ X', P.IsOASDPFeasible 𝒯 X' → P.obj X ≤ P.obj X' := .rfl

/-- Antitonicity of `ISDP.IsOASDPFeasible` with respect to the cut family `𝒯`. -/
theorem ISDP.isOASDPFeasible_anti {n r : ℕ} {P : ISDP n r}
    {𝒯₁ 𝒯₂ : Set (Matrix (Fin n) (Fin n) ℝ)} (h : 𝒯₁ ⊆ 𝒯₂)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : P.IsOASDPFeasible 𝒯₂ X) :
    P.IsOASDPFeasible 𝒯₁ X :=
  ⟨polyOuterApprox_anti h hX.1, hX.2.1, hX.2.2⟩

/-- Every `ISDP`-feasible matrix is feasible for `OASDP(P_T)` whenever all cuts in `𝒯` are
positive semidefinite. -/
theorem ISDP.isOASDPFeasible_of_isFeasible {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : P.IsFeasible X) : P.IsOASDPFeasible 𝒯 X :=
  ⟨posSemidef_mem_polyOuterApprox h𝒯 hX.1, hX.2.1, hX.2.2⟩

/-- An optimal solution `Xhat` to `OASDP(P_T)` (with positive semidefinite cuts `𝒯`) gives a
lower bound on the objective of every `ISDP`-feasible matrix `Xstar`. -/
theorem ISDP.oasdp_obj_le_isdp_obj {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {Xhat Xstar : Matrix (Fin n) (Fin n) ℝ}
    (hhat : P.IsOASDPOptimal 𝒯 Xhat) (hstar : P.IsFeasible Xstar) : P.obj Xhat ≤ P.obj Xstar :=
  hhat.2 Xstar (P.isOASDPFeasible_of_isFeasible h𝒯 hstar)

end OasdpSection

/-! ### 3. Inner semidefinite subproblem `SDP(X^L)` and sandwich inequality -/

section InnerSdpSection

/-- Validity of integer box bounds and integrality on `P.L` for a template matrix `XL`. -/
def ISDP.IsValidIntAssignment {n r : ℕ} (P : ISDP n r)
    (XL : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ p ∈ P.L, P.l p.1 p.2 ≤ XL p.1 p.2 ∧ XL p.1 p.2 ≤ P.u p.1 p.2 ∧
    ∃ z : ℤ, XL p.1 p.2 = (z : ℝ)

/-- Definitional equality for `ISDP.IsValidIntAssignment`. -/
lemma ISDP.isValidIntAssignment_def {n r : ℕ} (P : ISDP n r) (XL : Matrix (Fin n) (Fin n) ℝ) :
    P.IsValidIntAssignment XL =
      (∀ p ∈ P.L, P.l p.1 p.2 ≤ XL p.1 p.2 ∧ XL p.1 p.2 ≤ P.u p.1 p.2 ∧
        ∃ z : ℤ, XL p.1 p.2 = (z : ℝ)) := rfl

/-- Characterization of `ISDP.IsValidIntAssignment`. -/
@[simp, grind =] lemma ISDP.isValidIntAssignment_iff {n r : ℕ} (P : ISDP n r)
    (XL : Matrix (Fin n) (Fin n) ℝ) :
    P.IsValidIntAssignment XL ↔
      ∀ p ∈ P.L, P.l p.1 p.2 ≤ XL p.1 p.2 ∧ XL p.1 p.2 ≤ P.u p.1 p.2 ∧
        ∃ z : ℤ, XL p.1 p.2 = (z : ℝ) := .rfl

/-- Any `OASDP`-feasible matrix satisfies `ISDP.IsValidIntAssignment`. -/
lemma ISDP.IsOASDPFeasible.isValidIntAssignment {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : P.IsOASDPFeasible 𝒯 X) : P.IsValidIntAssignment X := hX.2.2

/-- Feasibility of `X` for the inner semidefinite subproblem `SDP(XL)`. -/
def ISDP.IsInnerSDPFeasible {n r : ℕ} (P : ISDP n r)
    (XL X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
    ∀ p ∈ P.L, X p.1 p.2 = XL p.1 p.2

/-- Definitional equality for `ISDP.IsInnerSDPFeasible`. -/
lemma ISDP.isInnerSDPFeasible_def {n r : ℕ} (P : ISDP n r)
    (XL X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsInnerSDPFeasible XL X =
      (X.PosSemidef ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
        ∀ p ∈ P.L, X p.1 p.2 = XL p.1 p.2) := rfl

/-- Characterization of `ISDP.IsInnerSDPFeasible`. -/
@[simp, grind =] lemma ISDP.isInnerSDPFeasible_iff {n r : ℕ} (P : ISDP n r)
    (XL X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsInnerSDPFeasible XL X ↔
      X.PosSemidef ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
        ∀ p ∈ P.L, X p.1 p.2 = XL p.1 p.2 := .rfl

/-- Optimality of `X` for the inner semidefinite subproblem `SDP(XL)`. -/
def ISDP.IsInnerSDPOptimal {n r : ℕ} (P : ISDP n r)
    (XL X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsInnerSDPFeasible XL X ∧ ∀ X', P.IsInnerSDPFeasible XL X' → P.obj X ≤ P.obj X'

/-- Definitional equality for `ISDP.IsInnerSDPOptimal`. -/
lemma ISDP.isInnerSDPOptimal_def {n r : ℕ} (P : ISDP n r) (XL X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsInnerSDPOptimal XL X =
      (P.IsInnerSDPFeasible XL X ∧ ∀ X', P.IsInnerSDPFeasible XL X' → P.obj X ≤ P.obj X') := rfl

/-- Characterization of `ISDP.IsInnerSDPOptimal`. -/
@[simp, grind =] lemma ISDP.isInnerSDPOptimal_iff {n r : ℕ} (P : ISDP n r)
    (XL X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsInnerSDPOptimal XL X ↔
      P.IsInnerSDPFeasible XL X ∧ ∀ X', P.IsInnerSDPFeasible XL X' → P.obj X ≤ P.obj X' := .rfl

/-- Inner SDP feasibility depends only on the entries of `XL` in `P.L`. -/
theorem ISDP.isInnerSDPFeasible_congr {n r : ℕ} (P : ISDP n r)
    {XL₁ XL₂ X : Matrix (Fin n) (Fin n) ℝ} (h : ∀ p ∈ P.L, XL₁ p.1 p.2 = XL₂ p.1 p.2) :
    P.IsInnerSDPFeasible XL₁ X ↔ P.IsInnerSDPFeasible XL₂ X := by
  simp only [isInnerSDPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun hX p hp ↦ (hX p hp).trans (h p hp), fun hX p hp ↦ (hX p hp).trans (h p hp).symm⟩

/-- Inner SDP optimality depends only on the entries of `XL` in `P.L`. -/
theorem ISDP.isInnerSDPOptimal_congr {n r : ℕ} (P : ISDP n r)
    {XL₁ XL₂ X : Matrix (Fin n) (Fin n) ℝ} (h : ∀ p ∈ P.L, XL₁ p.1 p.2 = XL₂ p.1 p.2) :
    P.IsInnerSDPOptimal XL₁ X ↔ P.IsInnerSDPOptimal XL₂ X := by
  simp only [isInnerSDPOptimal_iff]
  refine and_congr (P.isInnerSDPFeasible_congr h) ⟨fun hopt X' hX' ↦ ?_, fun hopt X' hX' ↦ ?_⟩
  · exact hopt X' ((P.isInnerSDPFeasible_congr h).mpr hX')
  · exact hopt X' ((P.isInnerSDPFeasible_congr h).mp hX')

/-- The feasible set of the continuous inner SDP subproblem `SDP(XL)` is convex. -/
theorem ISDP.convex_isInnerSDPFeasible {n r : ℕ} (P : ISDP n r)
    (XL : Matrix (Fin n) (Fin n) ℝ) : Convex ℝ {X | P.IsInnerSDPFeasible XL X} := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  refine ⟨(hX₁.1.smul ha).add (hX₂.1.smul hb), fun i ↦ ?_, fun p hp ↦ ?_⟩
  · rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right, hX₁.2.1 i, hX₂.2.1 i]
    calc a * P.b i + b * P.b i = (a + b) * P.b i := by ring
      _ = P.b i := by rw [hab, one_mul]
  · change a * X₁ p.1 p.2 + b * X₂ p.1 p.2 = XL p.1 p.2
    rw [hX₁.2.2 p hp, hX₂.2.2 p hp]
    calc a * XL p.1 p.2 + b * XL p.1 p.2 = (a + b) * XL p.1 p.2 := by ring
      _ = XL p.1 p.2 := by rw [hab, one_mul]

/-- If `XL` is a valid integer assignment on `P.L`, then every matrix feasible for `SDP(XL)` is
feasible for the `ISDP`. -/
theorem ISDP.isFeasible_of_isInnerSDPFeasible {n r : ℕ} {P : ISDP n r}
    {XL X : Matrix (Fin n) (Fin n) ℝ}
    (hXL : P.IsValidIntAssignment XL) (hX : P.IsInnerSDPFeasible XL X) : P.IsFeasible X :=
  ⟨hX.1, hX.2.1, fun p hp ↦ by rw [hX.2.2 p hp]; exact hXL p hp⟩

/-- When an outer-approximation minimizer `Xhat` matches the objective value of an inner-SDP
feasible matrix `X'` (with `XL` matching `Xhat` on `P.L`), `X'` is globally optimal for `P`. -/
theorem ISDP.isOptimal_of_oasdp_obj_eq_inner_obj {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {Xhat XL X' : Matrix (Fin n) (Fin n) ℝ}
    (hhat : P.IsOASDPOptimal 𝒯 Xhat) (hagree : ∀ p ∈ P.L, XL p.1 p.2 = Xhat p.1 p.2)
    (hprime : P.IsInnerSDPFeasible XL X') (heq : P.obj Xhat = P.obj X') : P.IsOptimal X' := by
  have hXL : P.IsValidIntAssignment XL := fun p hp ↦ by
    rw [hagree p hp]; exact hhat.1.isValidIntAssignment p hp
  have hfeas : P.IsFeasible X' := P.isFeasible_of_isInnerSDPFeasible hXL hprime
  refine ⟨hfeas, fun Y hY ↦ ?_⟩
  rw [← heq]
  exact P.oasdp_obj_le_isdp_obj h𝒯 hhat hY

/-- **Sandwich inequality**: for positive semidefinite cuts `𝒯`, an outer-approximation optimum
`Xhat`, an inner-SDP optimum `X'` at `Xhat`, and an `ISDP` optimum `Xstar` satisfy
`P.obj Xhat ≤ P.obj Xstar ≤ P.obj X'`, and equality `P.obj Xhat = P.obj X'` certifies global
optimality of `X'`. -/
theorem ISDP.sandwich_inequality {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {Xhat Xstar X' : Matrix (Fin n) (Fin n) ℝ}
    (hhat : P.IsOASDPOptimal 𝒯 Xhat) (hprime : P.IsInnerSDPOptimal Xhat X')
    (hstar : P.IsOptimal Xstar) :
    (P.obj Xhat ≤ P.obj Xstar ∧ P.obj Xstar ≤ P.obj X') ∧
      (P.obj Xhat = P.obj X' → P.IsOptimal X') := by
  have hX'feas : P.IsFeasible X' :=
    P.isFeasible_of_isInnerSDPFeasible hhat.1.isValidIntAssignment hprime.1
  refine ⟨⟨P.oasdp_obj_le_isdp_obj h𝒯 hhat hstar.1, hstar.2 X' hX'feas⟩, fun heq ↦ ?_⟩
  exact P.isOptimal_of_oasdp_obj_eq_inner_obj h𝒯 hhat (fun _ _ ↦ rfl) hprime.1 heq

/-- **Tolerance stopping guarantee**: when an outer-approximation optimum `Xhat` and an inner-SDP
feasible matrix `X'` at `Xhat` satisfy `|P.obj X' - P.obj Xhat| ≤ ε`, `X'` is `ISDP`-feasible
and `ε`-optimal (`P.obj X' - P.obj Xstar ≤ ε` for every `ISDP`-feasible `Xstar`). -/
theorem ISDP.eps_optimal_of_gap_le {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {Xhat X' : Matrix (Fin n) (Fin n) ℝ}
    (hhat : P.IsOASDPOptimal 𝒯 Xhat) (hprime : P.IsInnerSDPFeasible Xhat X')
    {ε : ℝ} (hgap : |P.obj X' - P.obj Xhat| ≤ ε) :
    P.IsFeasible X' ∧ ∀ Xstar, P.IsFeasible Xstar → P.obj X' - P.obj Xstar ≤ ε := by
  have hfeas : P.IsFeasible X' :=
    P.isFeasible_of_isInnerSDPFeasible hhat.1.isValidIntAssignment hprime
  refine ⟨hfeas, fun Xstar hstar ↦ ?_⟩
  have hle : P.obj Xhat ≤ P.obj Xstar := P.oasdp_obj_le_isdp_obj h𝒯 hhat hstar
  have hsub : P.obj X' - P.obj Xhat ≤ ε := (le_abs_self _).trans hgap
  linarith

end InnerSdpSection

/-! ### 4. Inner dual program `DSDP(X^L)` and weak duality -/

section InnerDualSection

/-- Dual feasibility of `(γ, S, y)` for the Lagrangian dual of `SDP(XL)`: `γ` is symmetric and
supported on `P.L`, `S` is positive semidefinite, and `C - ∑ y_i A_i - γ = S`. -/
def ISDP.IsDualFeasible {n r : ℕ} (P : ISDP n r)
    (γ S : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) : Prop :=
  γ.IsSymm ∧ S.PosSemidef ∧ (∀ p, p ∉ P.L → γ p.1 p.2 = 0) ∧
    P.C - (∑ i : Fin r, y i • P.A i) - γ = S

/-- Definitional equality for `ISDP.IsDualFeasible`. -/
lemma ISDP.isDualFeasible_def {n r : ℕ} (P : ISDP n r)
    (γ S : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    P.IsDualFeasible γ S y =
      (γ.IsSymm ∧ S.PosSemidef ∧ (∀ p, p ∉ P.L → γ p.1 p.2 = 0) ∧
        P.C - (∑ i : Fin r, y i • P.A i) - γ = S) := rfl

/-- Characterization of `ISDP.IsDualFeasible`. -/
@[simp, grind =] lemma ISDP.isDualFeasible_iff {n r : ℕ} (P : ISDP n r)
    (γ S : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    P.IsDualFeasible γ S y ↔
      γ.IsSymm ∧ S.PosSemidef ∧ (∀ p, p ∉ P.L → γ p.1 p.2 = 0) ∧
        P.C - (∑ i : Fin r, y i • P.A i) - γ = S := .rfl

/-- Symmetry of the dual slack `S` follows directly from symmetry of `P.C`, `P.A`, and `γ`. -/
theorem ISDP.IsDualFeasible.isSymm {n r : ℕ} {P : ISDP n r}
    {γ S : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ} (h : P.IsDualFeasible γ S y) : S.IsSymm := by
  rw [← h.2.2.2]
  refine (P.hC.sub ?_).sub h.1
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (P.hA i).eq]

/-- Dual objective value `bᵀ y + ⟨γ, XL⟩` of the inner dual program at `XL`. -/
def ISDP.dualObj {n r : ℕ} (P : ISDP n r)
    (XL γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) : ℝ :=
  (∑ i : Fin r, P.b i * y i) + frobInner γ XL

/-- Definitional formula for `ISDP.dualObj`. -/
lemma ISDP.dualObj_def {n r : ℕ} (P : ISDP n r)
    (XL γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    P.dualObj XL γ y = (∑ i : Fin r, P.b i * y i) + frobInner γ XL := rfl

/-- Unfolding lemma for `ISDP.dualObj`. -/
@[simp, grind =] lemma ISDP.dualObj_apply {n r : ℕ} (P : ISDP n r)
    (XL γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin r → ℝ) :
    P.dualObj XL γ y = (∑ i : Fin r, P.b i * y i) + frobInner γ XL := rfl

private lemma frobInner_eq_of_eq_on_L {n r : ℕ} (P : ISDP n r)
    {γ M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hγ : ∀ p, p ∉ P.L → γ p.1 p.2 = 0)
    (hM : ∀ p ∈ P.L, M₁ p.1 p.2 = M₂ p.1 p.2) :
    frobInner γ M₁ = frobInner γ M₂ := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hmem : (i, j) ∈ P.L
  · rw [hM (i, j) hmem]
  · rw [hγ (i, j) hmem, zero_mul, zero_mul]

/-- Exact duality-gap identity relating the inner primal and dual objectives to `⟨S, X⟩`. -/
theorem ISDP.inner_duality_gap_eq {n r : ℕ} {P : ISDP n r}
    {XL X γ S : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hXeq : ∀ i : Fin r, frobInner (P.A i) X = P.b i)
    (hXagree : ∀ p ∈ P.L, X p.1 p.2 = XL p.1 p.2)
    (hγ : ∀ p, p ∉ P.L → γ p.1 p.2 = 0)
    (hS : P.C - (∑ i : Fin r, y i • P.A i) - γ = S) :
    P.obj X - P.dualObj XL γ y = frobInner S X := by
  rw [← hS, frobInner_sub_left, frobInner_sub_left, frobInner_sum_left]
  have hsum : ∑ i : Fin r, frobInner (y i • P.A i) X = ∑ i : Fin r, P.b i * y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobInner_smul_left, hXeq i, mul_comm]
  rw [hsum, frobInner_eq_of_eq_on_L P hγ hXagree, P.obj_def, P.dualObj_def]
  ring

/-- **Weak duality for the inner SDP pair**: any primal-feasible `X` for `SDP(XL)` and dual-feasible
`(γ, S, y)` satisfy `P.dualObj XL γ y ≤ P.obj X`. -/
theorem ISDP.observation_1_weak_duality {n r : ℕ} {P : ISDP n r}
    {XL X γ S : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hX : P.IsInnerSDPFeasible XL X) (hD : P.IsDualFeasible γ S y) :
    P.dualObj XL γ y ≤ P.obj X := by
  have hgap := P.inner_duality_gap_eq hX.2.1 hX.2.2 hD.2.2.1 hD.2.2.2
  have hnn : 0 ≤ frobInner S X := frobInner_nonneg hD.2.1 hX.1
  linarith

/-- **Zero-gap optimality certification** for the inner SDP pair: equality `P.dualObj XL γ y =
P.obj X` between primal-feasible `X` and dual-feasible `(γ, S, y)` certifies optimality of both
`X` and `(γ, S, y)`. -/
theorem ISDP.inner_zero_gap_optimal {n r : ℕ} {P : ISDP n r}
    {XL X γ S : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hX : P.IsInnerSDPFeasible XL X) (hD : P.IsDualFeasible γ S y)
    (hgap : P.dualObj XL γ y = P.obj X) :
    P.IsInnerSDPOptimal XL X ∧
      ∀ γ' S' y', P.IsDualFeasible γ' S' y' → P.dualObj XL γ' y' ≤ P.dualObj XL γ y :=
  ⟨⟨hX, fun _ hX' ↦ hgap ▸ P.observation_1_weak_duality hX' hD⟩,
    fun _ _ _ hD' ↦ hgap.symm ▸ P.observation_1_weak_duality hX hD'⟩

end InnerDualSection

/-! ### 5. Finite-convergence duality lemma -/

section FiniteSdpLemma

/-- First part of the finite-convergence duality lemma: if `(γ, S', y)` achieves strong duality
with optimal inner value `P.obj X'` at `XL`, and a symmetric matrix `Xhat` satisfies the linear
equations `⟨A_i, Xhat⟩ = b_i`, agrees with `XL` on `P.L`, and satisfies the dual cut
`0 ≤ ⟨Xhat, S'⟩`, then `P.obj X' ≤ P.obj Xhat`. -/
theorem ISDP.lemma_1_finiteSDP_part1 {n r : ℕ} {P : ISDP n r}
    {XL X' Xhat γ S' : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hD : P.IsDualFeasible γ S' y) (hsd : P.dualObj XL γ y = P.obj X')
    (hXhat_symm : Xhat.IsSymm) (hXhat_eq : ∀ i : Fin r, frobInner (P.A i) Xhat = P.b i)
    (hXhat_cut : 0 ≤ frobInner Xhat S') (hagree : ∀ p ∈ P.L, Xhat p.1 p.2 = XL p.1 p.2) :
    P.obj X' ≤ P.obj Xhat := by
  have hS_eq : frobInner Xhat S' = frobInner S' Xhat := by
    rw [frobInner_eq_trace_mul hXhat_symm, Matrix.trace_mul_comm,
      ← frobInner_eq_trace_mul hD.isSymm]
  have hgap := P.inner_duality_gap_eq hXhat_eq hagree hD.2.2.1 hD.2.2.2
  linarith

/-- Full finite-convergence duality lemma: if the outer-approximation minimizer `Xhat` for `𝒯`
agrees with `XL` on `P.L`, and `𝒯` contains a strong-dual optimal slack `S'` for `SDP(XL)`, then
`P.obj X' = P.obj Xhat`, `X'` is globally optimal for `P`, and `P.obj X'` equals the optimal value
of every global `ISDP` optimum `Xstar`. -/
theorem ISDP.lemma_1_finiteSDP {n r : ℕ} {P : ISDP n r}
    {𝒯 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒯 : ∀ T ∈ 𝒯, T.PosSemidef)
    {XL X' Xhat γ S' : Matrix (Fin n) (Fin n) ℝ} {y : Fin r → ℝ}
    (hS' : S' ∈ 𝒯) (hD : P.IsDualFeasible γ S' y) (hsd : P.dualObj XL γ y = P.obj X')
    (hXL : P.IsValidIntAssignment XL) (hX' : P.IsInnerSDPOptimal XL X')
    (hXhat : P.IsOASDPOptimal 𝒯 Xhat) (hagree : ∀ p ∈ P.L, Xhat p.1 p.2 = XL p.1 p.2) :
    P.obj X' = P.obj Xhat ∧ P.IsOptimal X' ∧ ∀ Xstar, P.IsOptimal Xstar → P.obj X' = P.obj Xstar :=
  by
  have hcut : 0 ≤ frobInner Xhat S' := by
    rw [frobInner_comm]
    exact hXhat.1.1.2 S' hS'
  have hle : P.obj X' ≤ P.obj Xhat :=
    P.lemma_1_finiteSDP_part1 hD hsd hXhat.1.1.1 hXhat.1.2.1 hcut hagree
  have hX'feas : P.IsFeasible X' := P.isFeasible_of_isInnerSDPFeasible hXL hX'.1
  have hge : P.obj Xhat ≤ P.obj X' := P.oasdp_obj_le_isdp_obj h𝒯 hXhat hX'feas
  have heq : P.obj X' = P.obj Xhat := le_antisymm hle hge
  have hopt : P.IsOptimal X' :=
    P.isOptimal_of_oasdp_obj_eq_inner_obj h𝒯 hXhat (fun p hp ↦ (hagree p hp).symm)
      hX'.1 heq.symm
  refine ⟨heq, hopt, fun Xstar hstar ↦ ?_⟩
  exact le_antisymm (hopt.2 Xstar hstar.1) (hstar.2 X' hX'feas)

end FiniteSdpLemma

/-! ### 6. Initialization cut set and diagonal dominance necessity -/

section InitCutSetSection

/-- Initialization cut set `{(e_i ± e_j)(e_i ± e_j)ᵀ : i, j ∈ Fin n}` for the outer
approximation algorithm. -/
def initCutSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (Set.range fun p : Fin n × Fin n ↦
    Matrix.vecMulVec (Pi.single p.1 (1 : ℝ) + Pi.single p.2 1)
      (Pi.single p.1 (1 : ℝ) + Pi.single p.2 1)) ∪
  (Set.range fun p : Fin n × Fin n ↦
    Matrix.vecMulVec (Pi.single p.1 (1 : ℝ) - Pi.single p.2 1)
      (Pi.single p.1 (1 : ℝ) - Pi.single p.2 1))

/-- Definitional formula for `initCutSet`. -/
lemma initCutSet_def (n : ℕ) :
    initCutSet n =
      (Set.range fun p : Fin n × Fin n ↦
        Matrix.vecMulVec (Pi.single p.1 (1 : ℝ) + Pi.single p.2 1)
          (Pi.single p.1 (1 : ℝ) + Pi.single p.2 1)) ∪
      (Set.range fun p : Fin n × Fin n ↦
        Matrix.vecMulVec (Pi.single p.1 (1 : ℝ) - Pi.single p.2 1)
          (Pi.single p.1 (1 : ℝ) - Pi.single p.2 1)) :=
  rfl

/-- Membership characterization for `initCutSet`. -/
lemma mem_initCutSet_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    T ∈ initCutSet n ↔
      (∃ i j : Fin n,
        Matrix.vecMulVec (Pi.single i (1 : ℝ) + Pi.single j 1)
          (Pi.single i (1 : ℝ) + Pi.single j 1) = T) ∨
      (∃ i j : Fin n,
        Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single j 1)
          (Pi.single i (1 : ℝ) - Pi.single j 1) = T) := by
  simp [initCutSet_def]

/-- Every matrix in `initCutSet n` is positive semidefinite. -/
theorem posSemidef_of_mem_initCutSet {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ initCutSet n) : T.PosSemidef := by
  rcases (mem_initCutSet_iff T).mp hT with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · exact Matrix.posSemidef_vecMulVec_self _
  · exact Matrix.posSemidef_vecMulVec_self _

/-- `initCutSet n` is finite. -/
theorem finite_initCutSet (n : ℕ) : (initCutSet n).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

/-- `polyOuterApprox (initCutSet n)` is a polyhedral outer approximation of the positive
semidefinite cone. -/
theorem isPolyhedralOuterApprox_initCutSet (n : ℕ) :
    IsPolyhedralOuterApprox n (polyOuterApprox (initCutSet n)) :=
  isPolyhedralOuterApprox_polyOuterApprox (finite_initCutSet n)
    fun _ hT ↦ posSemidef_of_mem_initCutSet hT

private lemma frobInner_init_add {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (i j : Fin n) :
    frobInner
      (Matrix.vecMulVec (Pi.single i (1 : ℝ) + Pi.single j 1)
        (Pi.single i (1 : ℝ) + Pi.single j 1)) X =
      X i i + X j j + 2 * X i j := by
  rw [frobInner_vecMulVec_left hX]
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, single_dotProduct,
    Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply, one_mul, hX.apply j i]
  ring

private lemma frobInner_init_sub {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (i j : Fin n) :
    frobInner
      (Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single j 1)
        (Pi.single i (1 : ℝ) - Pi.single j 1)) X =
      X i i + X j j - 2 * X i j := by
  rw [frobInner_vecMulVec_left hX]
  simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub, single_dotProduct,
    Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply, one_mul, hX.apply j i]
  ring

/-- A symmetric matrix lies in `polyOuterApprox (initCutSet n)` if and only if it satisfies
`2 * |X i j| ≤ X i i + X j j` for all `i, j : Fin n`. -/
theorem mem_polyOuterApprox_initCutSet_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    X ∈ polyOuterApprox (initCutSet n) ↔ ∀ i j : Fin n, 2 * |X i j| ≤ X i i + X j j := by
  rw [mem_polyOuterApprox_iff]
  refine ⟨fun ⟨_, h⟩ i j ↦ ?_, fun h ↦ ⟨hX, fun T hT ↦ ?_⟩⟩
  · have hadd : 0 ≤ X i i + X j j + 2 * X i j := by
      rw [← frobInner_init_add hX i j]
      exact h _ ((mem_initCutSet_iff _).mpr (.inl ⟨i, j, rfl⟩))
    have hsub : 0 ≤ X i i + X j j - 2 * X i j := by
      rw [← frobInner_init_sub hX i j]
      exact h _ ((mem_initCutSet_iff _).mpr (.inr ⟨i, j, rfl⟩))
    have habs : |2 * X i j| ≤ X i i + X j j := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using habs
  · rcases (mem_initCutSet_iff T).mp hT with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · rw [frobInner_init_add hX i j]
      have hij := h i j
      linarith [neg_abs_le (X i j)]
    · rw [frobInner_init_sub hX i j]
      have hij := h i j
      linarith [le_abs_self (X i j)]

/-- Necessity of the initialization inequality `2 * |X i j| ≤ X i i + X j j` for every positive
semidefinite matrix `X`. -/
theorem posSemidef_implies_diag_abs_bound {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : ∀ i j : Fin n, 2 * |X i j| ≤ X i i + X j j :=
  (mem_polyOuterApprox_initCutSet_iff (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian)).mp
    (posSemidef_mem_polyOuterApprox (fun _ hT ↦ posSemidef_of_mem_initCutSet hT) hX)

end InitCutSetSection

/-! ### 7. Outer approximation algorithm non-cycling and finite termination -/

section OuterApproxAlgorithm

/-- Finite execution trace of length `M` of the outer approximation algorithm for `P : ISDP n r`,
recording at each iteration `k : Fin M` the cut family `𝒯 k`, outer-approximation minimizer
`Xhat k`, inner-SDP minimizer `X' k`, and strong-dual optimal variables `(γ k, S' k, y k)`. -/
structure OuterApproxIterate {n r : ℕ} (P : ISDP n r) (M : ℕ) where
  /-- Active cut family `𝒯_k` at iteration `k`. -/
  𝒯 : Fin M → Set (Matrix (Fin n) (Fin n) ℝ)
  /-- Outer-approximation minimizer `Xhat_k` at iteration `k`. -/
  Xhat : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Inner-SDP minimizer `X'_k` for `SDP(Xhat_k)` at iteration `k`. -/
  X' : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Dual matrix multiplier `γ_k` supported on `P.L` at iteration `k`. -/
  γ : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Dual slack cut `S'_k` generated at iteration `k`. -/
  S' : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Dual vector multiplier `y_k` at iteration `k`. -/
  y : Fin M → Fin r → ℝ
  /-- Initial cut family contains the initialization cut set. -/
  init_subset : ∀ hM : 0 < M, initCutSet n ⊆ 𝒯 ⟨0, hM⟩
  /-- All initial cuts are positive semidefinite. -/
  init_psd : ∀ hM : 0 < M, ∀ T ∈ 𝒯 ⟨0, hM⟩, T.PosSemidef
  /-- Cut-set update `𝒯_{k+1} = insert S'_k 𝒯_k`. -/
  step_insert : ∀ (k : ℕ) (hk : k + 1 < M),
    𝒯 ⟨k + 1, hk⟩ = insert (S' ⟨k, Nat.lt_of_succ_lt hk⟩) (𝒯 ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- `Xhat_k` solves `OASDP(P_{𝒯_k})`. -/
  oasdp_opt : ∀ k : Fin M, P.IsOASDPOptimal (𝒯 k) (Xhat k)
  /-- `X'_k` solves `SDP(Xhat_k)`. -/
  inner_opt : ∀ k : Fin M, P.IsInnerSDPOptimal (Xhat k) (X' k)
  /-- `(γ_k, S'_k, y_k)` is dual feasible for `DSDP(Xhat_k)`. -/
  dual_feas : ∀ k : Fin M, P.IsDualFeasible (γ k) (S' k) (y k)
  /-- Strong duality holds between `SDP(Xhat_k)` and `DSDP(Xhat_k)`. -/
  strong_duality : ∀ k : Fin M, P.dualObj (Xhat k) (γ k) (y k) = P.obj (X' k)

/-- Every cut matrix present in `tr.𝒯 k` along an `OuterApproxIterate` trace is positive
semidefinite. -/
theorem OuterApproxIterate.posSemidef_𝒯 {n r M : ℕ} {P : ISDP n r}
    (tr : OuterApproxIterate P M) :
    ∀ (k : Fin M) {T : Matrix (Fin n) (Fin n) ℝ}, T ∈ tr.𝒯 k → T.PosSemidef := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact fun T hT ↦ tr.init_psd hk T hT
  | succ k ih =>
    intro T hT
    rw [tr.step_insert k hk] at hT
    rcases Set.mem_insert_iff.mp hT with rfl | hprev
    · exact (tr.dual_feas ⟨k, Nat.lt_of_succ_lt hk⟩).2.1
    · exact ih (Nat.lt_of_succ_lt hk) hprev

/-- Monotonicity of cut sets `tr.𝒯 a ⊆ tr.𝒯 b` for `a ≤ b` along an `OuterApproxIterate`. -/
theorem OuterApproxIterate.𝒯_mono {n r M : ℕ} {P : ISDP n r}
    (tr : OuterApproxIterate P M) {a b : Fin M} (hab : a ≤ b) :
    tr.𝒯 a ⊆ tr.𝒯 b := by
  obtain ⟨k, hk⟩ := a
  obtain ⟨m, hm⟩ := b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  clear hab
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    have hkd : k + d < M := Nat.lt_of_succ_lt hm
    have hstep : tr.𝒯 ⟨k + d, hkd⟩ ⊆ tr.𝒯 ⟨k + d + 1, hm⟩ := by
      rw [tr.step_insert (k + d) hm]
      exact Set.subset_insert _ _
    exact (ih hkd).trans hstep

/-- Non-decreasing lower bounds `P.obj (tr.Xhat a) ≤ P.obj (tr.Xhat b)` for `a ≤ b` along an
`OuterApproxIterate`. -/
theorem OuterApproxIterate.obj_Xhat_mono {n r M : ℕ} {P : ISDP n r}
    (tr : OuterApproxIterate P M) {a b : Fin M} (hab : a ≤ b) :
    P.obj (tr.Xhat a) ≤ P.obj (tr.Xhat b) :=
  (tr.oasdp_opt a).2 (tr.Xhat b) (P.isOASDPFeasible_anti (tr.𝒯_mono hab) (tr.oasdp_opt b).1)

/-- **Non-cycling of the outer approximation algorithm**: if an iterate `Xhat m` (`k < m`) repeats
the integer entries of `Xhat k` on `P.L`, then the duality gap vanishes at step `m`
(`P.obj (tr.X' m) = P.obj (tr.Xhat m)`) and `tr.X' m` is globally optimal for `P`. -/
theorem alg1_no_cycling {n r M : ℕ} {P : ISDP n r} (tr : OuterApproxIterate P M)
    {k m : Fin M} (hkm : k < m) (hagree : ∀ p ∈ P.L, tr.Xhat m p.1 p.2 = tr.Xhat k p.1 p.2) :
    P.obj (tr.X' m) = P.obj (tr.Xhat m) ∧ P.IsOptimal (tr.X' m) := by
  have hk1_lt : k.1 + 1 < M := Nat.lt_of_le_of_lt hkm m.2
  have hS'_mem : tr.S' k ∈ tr.𝒯 m := by
    have h1 : tr.S' k ∈ tr.𝒯 ⟨k.1 + 1, hk1_lt⟩ := by
      rw [tr.step_insert k.1 hk1_lt]; exact Set.mem_insert _ _
    exact tr.𝒯_mono (Nat.succ_le_of_lt hkm) h1
  have hlem := P.lemma_1_finiteSDP (fun T hT ↦ tr.posSemidef_𝒯 m hT) hS'_mem
    (tr.dual_feas k) (tr.strong_duality k) (tr.oasdp_opt k).1.isValidIntAssignment
    (tr.inner_opt k) (tr.oasdp_opt m) hagree
  have hinner_m : P.IsInnerSDPOptimal (tr.Xhat k) (tr.X' m) :=
    (P.isInnerSDPOptimal_congr hagree).mp (tr.inner_opt m)
  have hobj_eq : P.obj (tr.X' m) = P.obj (tr.X' k) :=
    le_antisymm (hinner_m.2 (tr.X' k) (tr.inner_opt k).1)
      ((tr.inner_opt k).2 (tr.X' m) hinner_m.1)
  have heq : P.obj (tr.X' m) = P.obj (tr.Xhat m) := hobj_eq.trans hlem.1
  have hopt : P.IsOptimal (tr.X' m) :=
    P.isOptimal_of_oasdp_obj_eq_inner_obj (fun T hT ↦ tr.posSemidef_𝒯 m hT)
      (tr.oasdp_opt m) (fun _ _ ↦ rfl) (tr.inner_opt m).1 heq.symm
  exact ⟨heq, hopt⟩

/-- Finiteness of the set of valid integer assignments on `P.L`, bounded entrywise between
`⌈P.l p.1 p.2⌉` and `⌊P.u p.1 p.2⌋`. -/
theorem finite_validIntAssignments {n r : ℕ} (P : ISDP n r) :
    ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ fun p : P.L ↦ X p.1.1 p.1.2) ''
      {X | P.IsValidIntAssignment X}).Finite := by
  classical
  let _ : Fintype P.L := Fintype.ofFinite P.L
  let box : P.L → Finset ℝ :=
    fun p ↦ (Finset.Icc ⌈P.l p.1.1 p.1.2⌉ ⌊P.u p.1.1 p.1.2⌋).image (Int.cast : ℤ → ℝ)
  have hsub :
      ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ fun p : P.L ↦ X p.1.1 p.1.2) ''
        {X | P.IsValidIntAssignment X}) ⊆ ↑(Fintype.piFinset box) := by
    rintro _ ⟨X, hX, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro p
    obtain ⟨hl, hu, z, hz⟩ := hX p.1 p.2
    rw [hz] at hl hu
    refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl, Int.le_floor.mpr hu⟩,
      hz.symm⟩
  exact (Finset.finite_toSet _).subset hsub

/-- Number of distinct valid integer assignments on `P.L`. -/
noncomputable def validIntAssignmentCount {n r : ℕ} (P : ISDP n r) : ℕ :=
  (finite_validIntAssignments P).toFinset.card

/-- **Finite termination bound**: any outer-approximation trace in which every iteration maintains
a gap strictly exceeding `ε ≥ 0` has length at most `validIntAssignmentCount P`. -/
theorem alg1_finite_termination {n r M : ℕ} {P : ISDP n r}
    (tr : OuterApproxIterate P M) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : ∀ k : Fin M, ε < |P.obj (tr.X' k) - P.obj (tr.Xhat k)|) :
    M ≤ validIntAssignmentCount P := by
  let S := (finite_validIntAssignments P).toFinset
  let f : Fin M → (P.L → ℝ) := fun k p ↦ tr.Xhat k p.1.1 p.1.2
  have hmem : ∀ k ∈ (Finset.univ : Finset (Fin M)), f k ∈ S := fun k _ ↦ by
    rw [Set.Finite.mem_toFinset]
    exact ⟨tr.Xhat k, (tr.oasdp_opt k).1.isValidIntAssignment, rfl⟩
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin M)) := by
    intro k _ m _ hkm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hagree : ∀ p ∈ P.L, tr.Xhat m p.1 p.2 = tr.Xhat k p.1 p.2 :=
        fun p hp ↦ (congrFun hkm ⟨p, hp⟩).symm
      have hm := hgap m
      rw [(alg1_no_cycling tr hlt hagree).1, sub_self, abs_zero] at hm
      linarith
    · have hagree : ∀ p ∈ P.L, tr.Xhat k p.1 p.2 = tr.Xhat m p.1 p.2 :=
        fun p hp ↦ congrFun hkm ⟨p, hp⟩
      have hk := hgap k
      rw [(alg1_no_cycling tr hgt hagree).1, sub_self, abs_zero] at hk
      linarith
  have hcard : (Finset.univ : Finset (Fin M)).card ≤ S.card :=
    Finset.card_le_card_of_injOn f hmem hinj
  simpa only [Finset.card_univ, Fintype.card_fin, validIntAssignmentCount] using hcard

/-- Any outer-approximation trace of length strictly exceeding `validIntAssignmentCount P`
reaches the stopping criterion `|P.obj (tr.X' k) - P.obj (tr.Xhat k)| ≤ ε` for any `ε ≥ 0`. -/
theorem alg1_terminates_within_bound {n r M : ℕ} {P : ISDP n r}
    (tr : OuterApproxIterate P M) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : validIntAssignmentCount P < M) :
    ∃ k : Fin M, |P.obj (tr.X' k) - P.obj (tr.Xhat k)| ≤ ε := by
  by_contra h
  push Not at h
  exact absurd (alg1_finite_termination tr hε h) (not_le.mpr hM)

end OuterApproxAlgorithm

/-! ### 8. Non-degenerate `Fin 2` non-vacuity witness -/

section Witnesses

/-- Concrete non-diagonal binary `ISDP 2 1` witness with `C = [[1, 1], [1, 2]]`,
`A₀ = [[1, 1], [1, 1]]`, `b₀ = 9`, and integer index `L = {(0, 0)}` bounded in `[0, 1]`. -/
def outerWitnessISDP : ISDP 2 1 where
  C := !![1, 1; 1, 2]
  hC := by ext i j; fin_cases i <;> fin_cases j <;> simp
  A := fun _ ↦ !![1, 1; 1, 1]
  hA := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
  b := fun _ ↦ 9
  L := {(0, 0)}
  u := fun _ _ ↦ 1
  l := fun _ _ ↦ 0

/-- Initial outer-approximation minimizer `[[1, 9/4], [9/4, 7/2]]` for `outerWitnessISDP`, which
lies in `polyOuterApprox (initCutSet 2)` without being positive semidefinite. -/
noncomputable def outerWitnessXhat0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 9 / 4; 9 / 4, 7 / 2]

/-- Optimal inner-SDP and global `ISDP` minimizer `[[1, 2], [2, 4]]` for `outerWitnessISDP`. -/
def outerWitnessX' : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]

/-- Optimal dual matrix multiplier `γ = [[-2, 0], [0, 0]]` supported on `L = {(0, 0)}`. -/
def outerWitnessGamma : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, 0]

/-- Optimal dual slack cut `S' = [[4/3, -2/3], [-2/3, 1/3]] = (1/3) [2, -1][2, -1]ᵀ`. -/
noncomputable def outerWitnessS' : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 / 3, -2 / 3; -2 / 3, 1 / 3]

/-- Optimal dual scalar `y = ![5/3]` for `DSDP(outerWitnessXhat0)`. -/
noncomputable def outerWitnessY : Fin 1 → ℝ := ![5 / 3]

private lemma outerWitness_obj_Xhat0 : outerWitnessISDP.obj outerWitnessXhat0 = 25 / 2 := by
  rw [ISDP.obj_def, frobInner_eq_sum]
  norm_num [outerWitnessISDP, outerWitnessXhat0, Fin.sum_univ_two]

private lemma outerWitness_obj_X' : outerWitnessISDP.obj outerWitnessX' = 13 := by
  rw [ISDP.obj_def, frobInner_eq_sum]
  norm_num [outerWitnessISDP, outerWitnessX', Fin.sum_univ_two]

private lemma outerWitness_dualObj_eq :
    outerWitnessISDP.dualObj outerWitnessXhat0 outerWitnessGamma outerWitnessY =
      outerWitnessISDP.obj outerWitnessX' := by
  rw [outerWitness_obj_X', ISDP.dualObj_def, frobInner_eq_sum]
  norm_num [outerWitnessISDP, outerWitnessXhat0, outerWitnessGamma, outerWitnessY,
    Fin.sum_univ_two]

private lemma outerWitnessXhat0_oasdp_opt :
    outerWitnessISDP.IsOASDPOptimal (initCutSet 2) outerWitnessXhat0 := by
  have hsym : outerWitnessXhat0.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [outerWitnessXhat0]
  have hfeas : outerWitnessISDP.IsOASDPFeasible (initCutSet 2) outerWitnessXhat0 := by
    refine ⟨(mem_polyOuterApprox_initCutSet_iff hsym).mpr fun i j ↦ ?_, fun i ↦ ?_, fun p hp ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [outerWitnessXhat0]
    · fin_cases i; rw [frobInner_eq_sum]
      norm_num [outerWitnessISDP, outerWitnessXhat0, Fin.sum_univ_two]
    · change p ∈ {(0, 0)} at hp; rw [Set.mem_singleton_iff] at hp; subst hp
      exact ⟨by norm_num [outerWitnessISDP, outerWitnessXhat0],
        by norm_num [outerWitnessISDP, outerWitnessXhat0], ⟨1, by norm_num [outerWitnessXhat0]⟩⟩
  refine ⟨hfeas, fun X hX ↦ ?_⟩
  have h10 : X 1 0 = X 0 1 := hX.1.1.apply 0 1
  have hdiag : 2 * |X 0 1| ≤ X 0 0 + X 1 1 :=
    (mem_polyOuterApprox_initCutSet_iff hX.1.1).mp hX.1 0 1
  have hA0 := hX.2.1 0
  rw [frobInner_eq_sum] at hA0
  simp only [outerWitnessISDP, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hA0
  have hobj_X : outerWitnessISDP.obj X = 18 - X 0 0 - 2 * X 0 1 := by
    rw [ISDP.obj_def, frobInner_eq_sum]
    simp only [outerWitnessISDP, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have h00_le : X 0 0 ≤ 1 := (hX.2.2 (0, 0) (Set.mem_singleton _)).2.1
  have h01_le : 2 * X 0 1 ≤ 2 * |X 0 1| := by linarith [le_abs_self (X 0 1)]
  linarith [outerWitness_obj_Xhat0]

private lemma outerWitness_dual_feas :
    outerWitnessISDP.IsDualFeasible outerWitnessGamma outerWitnessS' outerWitnessY := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [outerWitnessGamma], ?_,
    fun p hp ↦ ?_, ?_⟩
  · have hSvec : outerWitnessS' = (1 / 3 : ℝ) • Matrix.vecMulVec ![2, -1] ![2, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [outerWitnessS', Matrix.vecMulVec_apply]
    rw [hSvec]; exact (Matrix.posSemidef_vecMulVec_self ![2, -1]).smul (by norm_num)
  · rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hp (Set.mem_singleton _)) | rfl
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [outerWitnessISDP, outerWitnessGamma, outerWitnessS', outerWitnessY]

private lemma outerWitnessX'_inner_opt :
    outerWitnessISDP.IsInnerSDPOptimal outerWitnessXhat0 outerWitnessX' := by
  have hX'psd : outerWitnessX'.PosSemidef := by
    have hvec : outerWitnessX' = Matrix.vecMulVec ![1, 2] ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [outerWitnessX', Matrix.vecMulVec_apply]
    rw [hvec]; exact Matrix.posSemidef_vecMulVec_self ![1, 2]
  have hX'feas : outerWitnessISDP.IsInnerSDPFeasible outerWitnessXhat0 outerWitnessX' := by
    refine ⟨hX'psd, fun i ↦ ?_, fun p hp ↦ ?_⟩
    · fin_cases i; rw [frobInner_eq_sum]
      norm_num [outerWitnessISDP, outerWitnessX', Fin.sum_univ_two]
    · change p ∈ {(0, 0)} at hp; rw [Set.mem_singleton_iff] at hp; subst hp
      norm_num [outerWitnessX', outerWitnessXhat0]
  exact (outerWitnessISDP.inner_zero_gap_optimal hX'feas outerWitness_dual_feas
    outerWitness_dualObj_eq).1

private lemma outerWitnessX'_oasdp_opt_step1 :
    outerWitnessISDP.IsOASDPOptimal (insert outerWitnessS' (initCutSet 2)) outerWitnessX' := by
  have hpsd_set : ∀ T ∈ insert outerWitnessS' (initCutSet 2), T.PosSemidef := fun T hT ↦
    (Set.mem_insert_iff.mp hT).elim (fun h ↦ h ▸ outerWitness_dual_feas.2.1)
      posSemidef_of_mem_initCutSet
  have hX'feas : outerWitnessISDP.IsFeasible outerWitnessX' :=
    outerWitnessISDP.isFeasible_of_isInnerSDPFeasible
      outerWitnessXhat0_oasdp_opt.1.isValidIntAssignment outerWitnessX'_inner_opt.1
  refine ⟨outerWitnessISDP.isOASDPFeasible_of_isFeasible hpsd_set hX'feas, fun X hX ↦ ?_⟩
  have hcut : 0 ≤ frobInner outerWitnessS' X := hX.1.2 outerWitnessS' (Set.mem_insert _ _)
  have hS_eq := outerWitness_dual_feas.2.2.2
  have hexp : frobInner outerWitnessS' X = outerWitnessISDP.obj X - 15 + 2 * X 0 0 := by
    rw [← hS_eq, frobInner_sub_left, frobInner_sub_left, frobInner_sum_left, Fin.sum_univ_one,
      frobInner_smul_left, hX.2.1 0]
    have hgam : frobInner outerWitnessGamma X = -2 * X 0 0 := by
      rw [frobInner_eq_sum]; norm_num [outerWitnessGamma, Fin.sum_univ_two]
    rw [hgam, ISDP.obj_def]; norm_num [outerWitnessISDP, outerWitnessY]
  have h00_le : X 0 0 ≤ 1 := (hX.2.2 (0, 0) (Set.mem_singleton _)).2.1
  linarith [outerWitness_obj_X']

/-- Concrete two-step `OuterApproxIterate` trace on `outerWitnessISDP`, starting from
`initCutSet 2` (step `0`, positive gap `1 / 2`) and closing the gap to `0` at step `1` after
inserting `outerWitnessS'`. -/
noncomputable def outerWitnessTrace : OuterApproxIterate outerWitnessISDP 2 where
  𝒯 := ![initCutSet 2, insert outerWitnessS' (initCutSet 2)]
  Xhat := ![outerWitnessXhat0, outerWitnessX']
  X' := ![outerWitnessX', outerWitnessX']
  γ := ![outerWitnessGamma, outerWitnessGamma]
  S' := ![outerWitnessS', outerWitnessS']
  y := ![outerWitnessY, outerWitnessY]
  init_subset := fun _ ↦ Set.Subset.rfl
  init_psd := fun _ _ hT ↦ posSemidef_of_mem_initCutSet hT
  step_insert := fun k hk ↦ by rcases k with _ | k; exacts [rfl, by omega]
  oasdp_opt := fun k ↦ by
    fin_cases k; exacts [outerWitnessXhat0_oasdp_opt, outerWitnessX'_oasdp_opt_step1]
  inner_opt := fun k ↦ by
    fin_cases k
    · exact outerWitnessX'_inner_opt
    · refine (outerWitnessISDP.isInnerSDPOptimal_congr fun p hp ↦ ?_).mp outerWitnessX'_inner_opt
      change p ∈ {(0, 0)} at hp; rw [Set.mem_singleton_iff] at hp; subst hp
      norm_num [outerWitnessX', outerWitnessXhat0]
  dual_feas := fun k ↦ by fin_cases k <;> exact outerWitness_dual_feas
  strong_duality := fun k ↦ by
    fin_cases k <;> rw [ISDP.dualObj_def, ISDP.obj_def, frobInner_eq_sum, frobInner_eq_sum] <;>
      norm_num [outerWitnessISDP, outerWitnessXhat0, outerWitnessX', outerWitnessGamma,
        outerWitnessY, Fin.sum_univ_two]

/-- **Non-vacuity `Fin 2` witness theorem**: on the non-diagonal `ISDP 2 1` `outerWitnessISDP`,
`outerWitnessXhat0` is `OASDP(initCutSet 2)`-optimal with objective `25 / 2` and fails to be
positive semidefinite, `outerWitnessX'` is `SDP(outerWitnessXhat0)`-optimal with objective `13`,
`(outerWitnessGamma, outerWitnessS', outerWitnessY)` achieves zero inner duality gap `13`, and
`lemma_1_finiteSDP` / `alg1_no_cycling` certify that `outerWitnessX'` is globally optimal for
`outerWitnessISDP`. -/
theorem outerWitness_fin_two_witness :
    outerWitnessISDP.IsOASDPOptimal (initCutSet 2) outerWitnessXhat0 ∧
      ¬ outerWitnessXhat0.PosSemidef ∧
      outerWitnessISDP.obj outerWitnessXhat0 = 25 / 2 ∧
      outerWitnessISDP.IsInnerSDPOptimal outerWitnessXhat0 outerWitnessX' ∧
      outerWitnessISDP.obj outerWitnessX' = 13 ∧
      outerWitnessISDP.IsDualFeasible outerWitnessGamma outerWitnessS' outerWitnessY ∧
      outerWitnessISDP.dualObj outerWitnessXhat0 outerWitnessGamma outerWitnessY =
        outerWitnessISDP.obj outerWitnessX' ∧
      outerWitnessISDP.IsOptimal outerWitnessX' := by
  have hnot_psd : ¬ outerWitnessXhat0.PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg ![-9 / 4, 1]
    norm_num [star_trivial, outerWitnessXhat0, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
  have hopt : outerWitnessISDP.IsOptimal outerWitnessX' :=
    (alg1_no_cycling outerWitnessTrace (by decide : (0 : Fin 2) < 1) fun p hp ↦ by
      change p ∈ {(0, 0)} at hp; rw [Set.mem_singleton_iff] at hp; subst hp
      norm_num [outerWitnessTrace, outerWitnessX', outerWitnessXhat0]).2
  exact ⟨outerWitnessXhat0_oasdp_opt, hnot_psd, outerWitness_obj_Xhat0, outerWitnessX'_inner_opt,
    outerWitness_obj_X', outerWitness_dual_feas, outerWitness_dualObj_eq, hopt⟩

end Witnesses

end Papers.arxiv_2506_18265
