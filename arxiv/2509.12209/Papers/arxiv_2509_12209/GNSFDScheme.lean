module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.ClassicalGFDM
public import Papers.arxiv_2509_12209.FractionalGFDM
public import Papers.arxiv_2509_12209.Denominator

import Mathlib.Tactic.FinCases

/-!
# Generalized NSFD Scheme and Algorithm 1 Optimization (`arxiv-2509.12209`)

Formalizes the explicit standard and Generalized Non-Standard Finite Difference (GNSFD) schemes,
the full-grid time-marching rollout on non-uniform partitions of $[0, 1]$, and the Algorithm 1
discrete parameter-grid optimization and rollout from Sections 2.4 and 3 of Devank Mishra,
Sheerin Kayenat, and Amit K. Verma, *Generalized Non-Standard Finite Difference Method for
Fractional PDEs on Non-Uniform Grids* (`arXiv:2509.12209`,
`Devank_Intern_2025.tex`):

1. **Explicit standard and generalized NSFD schemes (Section 2.4 & Section 3)**:
   - `Papers.arxiv_2509_12209.spatialOperatorStep` and its expansion
     `Papers.arxiv_2509_12209.spatialOperatorStep_eq_expanded` in terms of the GFDM stencil
     weights $\Lambda_0, \Lambda_i$ and $\Lambda_0^C, \Lambda_i^C$.
   - Single-node update `Papers.arxiv_2509_12209.gnsfdNextVal`, standard scheme specialization
     `Papers.arxiv_2509_12209.standardNextVal`, canonical two-sided neighbor index map
     `Papers.arxiv_2509_12209.twoSidedNbrIdx`, grid step operator
     `Papers.arxiv_2509_12209.gnsfdGridStep`, and multi-step rollout
     `Papers.arxiv_2509_12209.gnsfdRollout` preserving the initial condition and Dirichlet
     boundary values.
2. **Algorithm 1 discrete parameter-grid optimization and rollout (Section 3.2)**:
   - `Papers.arxiv_2509_12209.alg1BestTriple` and `Papers.arxiv_2509_12209.alg1BestVal`
     selecting an optimal parameter triple $(\alpha_{j^\star}, \gamma_{k^\star}, \mu_{l^\star})$
     over finite grids of sizes $n_1, n_2, n_3 > 0$, minimizing the nodewise error objective
     (`Papers.arxiv_2509_12209.alg1BestTriple_le`), preserving denominator admissibility and
     positivity (`Papers.arxiv_2509_12209.alg1BestTriple_denom_admissible`), and instantiated on
     the $11 \times 10 \times 10$ grid of Example 1
     (`Papers.arxiv_2509_12209.alg1_example1_instantiation`).
   - Nodewise grid step `Papers.arxiv_2509_12209.alg1GridStep` and multi-step time-marching
     rollout `Papers.arxiv_2509_12209.alg1Rollout`, proved equivalent to `gnsfdRollout` with
     the nodewise optimal denominator schedule selected at every step
     (`Papers.arxiv_2509_12209.alg1Rollout_eq_gnsfdRollout`).

## Main declarations

- `Papers.arxiv_2509_12209.spatialOperatorStep`,
  `Papers.arxiv_2509_12209.spatialOperatorStep_def`,
  `Papers.arxiv_2509_12209.spatialOperatorStep_eq_expanded`,
  `Papers.arxiv_2509_12209.gnsfdNextVal`, `Papers.arxiv_2509_12209.gnsfdNextVal_def`,
  `Papers.arxiv_2509_12209.gnsfdNextVal_zero_phi`,
  `Papers.arxiv_2509_12209.gnsfdNextVal_sub_div_eq`,
  `Papers.arxiv_2509_12209.standardNextVal`, `Papers.arxiv_2509_12209.twoSidedNbrIdx`,
  `Papers.arxiv_2509_12209.node_twoSidedNbrIdx_eq`,
  `Papers.arxiv_2509_12209.gnsfdGridStep`, `Papers.arxiv_2509_12209.gnsfdRollout`,
  `Papers.arxiv_2509_12209.gnsfdRollout_zero`, `Papers.arxiv_2509_12209.gnsfdRollout_succ`,
  `Papers.arxiv_2509_12209.gnsfdRollout_boundary_left`,
  `Papers.arxiv_2509_12209.gnsfdRollout_boundary_right`,
  `Papers.arxiv_2509_12209.sampleAdvectionDiffusion_gnsfdRollout_boundaries`
- `Papers.arxiv_2509_12209.alg1BestTriple`, `Papers.arxiv_2509_12209.alg1BestVal`,
  `Papers.arxiv_2509_12209.alg1BestTriple_le`,
  `Papers.arxiv_2509_12209.alg1BestTriple_denom_admissible`,
  `Papers.arxiv_2509_12209.alg1GridStep`,
  `Papers.arxiv_2509_12209.alg1GridStep_eq_gnsfdGridStep`,
  `Papers.arxiv_2509_12209.alg1_example1_instantiation`,
  `Papers.arxiv_2509_12209.alg1_example1_pde_witness`,
  `Papers.arxiv_2509_12209.alg1Rollout`, `Papers.arxiv_2509_12209.alg1Rollout_zero`,
  `Papers.arxiv_2509_12209.alg1Rollout_succ`,
  `Papers.arxiv_2509_12209.alg1Rollout_boundary_left`,
  `Papers.arxiv_2509_12209.alg1Rollout_boundary_right`,
  `Papers.arxiv_2509_12209.alg1Rollout_eq_gnsfdRollout`

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Section 2.4 (`\label{eq:standardNumericalScheme}`, lines 231–235):
    `spatialOperatorStep`, `standardNextVal`.
  - Section 3 (`\label{eq:nonStandardNumericalScheme}`, lines 236–243):
    `gnsfdNextVal`, `gnsfdGridStep`, `gnsfdRollout`, `twoSidedNbrIdx`.
  - Section 3.2 (Algorithm 1, lines 256–283): `alg1BestTriple`, `alg1BestVal`,
    `alg1BestTriple_le`, `alg1BestTriple_denom_admissible`, `alg1GridStep`,
    `alg1_example1_instantiation`, `alg1Rollout`, `alg1Rollout_eq_gnsfdRollout`.

## Formalization notes

None in the scheme and optimization formulations formalized here; see `ClassicalGFDMOrder.lean`
and `FractionalGFDM.lean` for the general second-derivative truncation order on asymmetric stars
($\mathcal{O}(h)$ rather than $\mathcal{O}(h^2)$) and the interior Caputo GFDM inconsistency
obstruction outside the fractional-quadratic span.
-/

public section

namespace Papers.arxiv_2509_12209

/-! ### 1. Explicit Standard and Generalized NSFD Schemes -/

section ExplicitSchemes

/-- Spatial GFDM operator evaluation at time `t`, central value `u₀`, and neighbor values `uNbr`
for the PDE `P` and star stencil `S`. -/
@[expose] noncomputable def spatialOperatorStep {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (t u₀ : ℝ) (uNbr : Fin s → ℝ) : ℝ :=
  P.f₁ t S.center u₀ * discreteDeriv1 S u₀ uNbr +
    P.f₂ t S.center u₀ * discreteDeriv2 S u₀ uNbr +
    P.g t S.center u₀ * discreteCaputoDeriv S P.order u₀ uNbr +
    P.h t S.center u₀

/-- Definitional unfolding of `spatialOperatorStep`. -/
lemma spatialOperatorStep_def {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    spatialOperatorStep P S t u₀ uNbr =
      P.f₁ t S.center u₀ * discreteDeriv1 S u₀ uNbr +
        P.f₂ t S.center u₀ * discreteDeriv2 S u₀ uNbr +
        P.g t S.center u₀ * discreteCaputoDeriv S P.order u₀ uNbr +
        P.h t S.center u₀ :=
  rfl

/-- Weight-expanded form of `spatialOperatorStep` in terms of `-u₀ * Λ₀ + ∑ u_i * Λ_i`. -/
theorem spatialOperatorStep_eq_expanded {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    spatialOperatorStep P S t u₀ uNbr =
      P.f₁ t S.center u₀ *
          (-u₀ * classicalLambda0 S 0 + ∑ i : Fin s, uNbr i * classicalLambda S i 0) +
        P.f₂ t S.center u₀ *
          (-u₀ * classicalLambda0 S 1 + ∑ i : Fin s, uNbr i * classicalLambda S i 1) +
        P.g t S.center u₀ *
          (-u₀ * caputoLambda0 S P.order 0 +
            ∑ i : Fin s, uNbr i * caputoLambda S P.order i 0) +
        P.h t S.center u₀ := by
  rw [spatialOperatorStep_def, discreteDeriv1_def, discreteDeriv2_def, discreteDerivVec_def,
    discreteCaputoDeriv_def, discreteCaputoDerivVec_def]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]

/-- Explicit single-node GNSFD time update
$U_0^{n+1} = U_0^n + \phi \cdot L_S(t, U_0^n, U_{\mathrm{nbr}})$. -/
@[expose] noncomputable def gnsfdNextVal {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (φVal t u₀ : ℝ) (uNbr : Fin s → ℝ) : ℝ :=
  u₀ + φVal * spatialOperatorStep P S t u₀ uNbr

/-- Definitional unfolding of `gnsfdNextVal`. -/
lemma gnsfdNextVal_def {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (φVal t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    gnsfdNextVal P S φVal t u₀ uNbr = u₀ + φVal * spatialOperatorStep P S t u₀ uNbr :=
  rfl

/-- At zero denominator value `φVal = 0`, `gnsfdNextVal` reduces to `u₀`. -/
@[simp, grind =]
theorem gnsfdNextVal_zero_phi {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    gnsfdNextVal P S 0 t u₀ uNbr = u₀ := by
  simp [gnsfdNextVal_def]

/-- Algebraic difference-quotient identity for `gnsfdNextVal` when `φVal ≠ 0`. -/
theorem gnsfdNextVal_sub_div_eq {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    {φVal : ℝ} (hφ : φVal ≠ 0) (t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    (gnsfdNextVal P S φVal t u₀ uNbr - u₀) / φVal = spatialOperatorStep P S t u₀ uNbr := by
  rw [gnsfdNextVal_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hφ]

/-- Standard explicit GFDM time update obtained by specializing `φVal` to `dt`. -/
@[expose] noncomputable def standardNextVal {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (dt t u₀ : ℝ) (uNbr : Fin s → ℝ) : ℝ :=
  gnsfdNextVal P S dt t u₀ uNbr

/-- Definitional unfolding of `standardNextVal`. -/
lemma standardNextVal_def {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (dt t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    standardNextVal P S dt t u₀ uNbr = gnsfdNextVal P S dt t u₀ uNbr :=
  rfl

/-- Difference-quotient identity for `standardNextVal` when `dt ≠ 0`. -/
theorem standardNextVal_sub_div_eq {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    {dt : ℝ} (hdt : dt ≠ 0) (t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    (standardNextVal P S dt t u₀ uNbr - u₀) / dt = spatialOperatorStep P S t u₀ uNbr :=
  gnsfdNextVal_sub_div_eq P S hdt t u₀ uNbr

/-- Canonical two-sided neighbor index map `![i - 1, i + 1]` on `Fin (N + 2)` for an interior
node `0 < i.1 < N + 1`. -/
@[expose] def twoSidedNbrIdx {N : ℕ} (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    Fin 2 → Fin (N + 2) :=
  ![⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩]

/-- Definitional unfolding of `twoSidedNbrIdx`. -/
lemma twoSidedNbrIdx_def {N : ℕ} (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    twoSidedNbrIdx i hi₀ hi₁ = ![⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩] :=
  rfl

/-- Left neighbor index of `twoSidedNbrIdx`. -/
@[simp]
theorem twoSidedNbrIdx_zero {N : ℕ} (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    twoSidedNbrIdx i hi₀ hi₁ 0 = ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- Right neighbor index of `twoSidedNbrIdx`. -/
@[simp]
theorem twoSidedNbrIdx_one {N : ℕ} (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    twoSidedNbrIdx i hi₀ hi₁ 1 = ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- Compatibility of `twoSidedNbrIdx` with the physical neighbor nodes of `StarStencil.twoSided`. -/
theorem node_twoSidedNbrIdx_eq {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) (k : Fin 2) :
    G.node (twoSidedNbrIdx i hi₀ hi₁ k) = (StarStencil.twoSided G i hi₀ hi₁ w).nbr k := by
  fin_cases k
  · simp [StarStencil.twoSided_nbr_zero, twoSidedNbrIdx_zero]
  · simp [StarStencil.twoSided_nbr_one, twoSidedNbrIdx_one]

/-- Single full-grid GNSFD time-marching step from time index `n` and grid state `U` using
local denominator values `φNode`: assigns `P.uL` at `0`, `P.uR` at `Fin.last (N + 1)`, and
`gnsfdNextVal` at every interior node. -/
@[expose] noncomputable def gnsfdGridStep {N s : ℕ} (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (n : ℕ) (U φNode : Fin (N + 2) → ℝ) (dt : ℝ) : Fin (N + 2) → ℝ :=
  fun i ↦
    if h0 : i.1 = 0 then P.uL
    else if hL : i.1 = N + 1 then P.uR
    else
      have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
      have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
      gnsfdNextVal P (stencil i hi0 hi1) (φNode i) ((n : ℝ) * dt) (U i)
        (fun k ↦ U (nbrIdx i hi0 hi1 k))

/-- Definitional unfolding of `gnsfdGridStep`. -/
lemma gnsfdGridStep_def {N s : ℕ} (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (n : ℕ) (U φNode : Fin (N + 2) → ℝ) (dt : ℝ) (i : Fin (N + 2)) :
    gnsfdGridStep P stencil nbrIdx n U φNode dt i =
      if h0 : i.1 = 0 then P.uL
      else if hL : i.1 = N + 1 then P.uR
      else
        have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
        have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
        gnsfdNextVal P (stencil i hi0 hi1) (φNode i) ((n : ℝ) * dt) (U i)
          (fun k ↦ U (nbrIdx i hi0 hi1 k)) :=
  rfl

/-- Left Dirichlet boundary value of `gnsfdGridStep`. -/
@[simp]
theorem gnsfdGridStep_zero {N s : ℕ} (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (n : ℕ) (U φNode : Fin (N + 2) → ℝ) (dt : ℝ) :
    gnsfdGridStep P stencil nbrIdx n U φNode dt 0 = P.uL := by
  simp [gnsfdGridStep_def]

/-- Right Dirichlet boundary value of `gnsfdGridStep`. -/
@[simp]
theorem gnsfdGridStep_last {N s : ℕ} (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (n : ℕ) (U φNode : Fin (N + 2) → ℝ) (dt : ℝ) :
    gnsfdGridStep P stencil nbrIdx n U φNode dt (Fin.last (N + 1)) = P.uR := by
  rw [gnsfdGridStep_def]
  simp

/-- Interior node update formula for `gnsfdGridStep`. -/
theorem gnsfdGridStep_interior {N s : ℕ} (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (n : ℕ) (U φNode : Fin (N + 2) → ℝ) (dt : ℝ) {i : Fin (N + 2)}
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    gnsfdGridStep P stencil nbrIdx n U φNode dt i =
      gnsfdNextVal P (stencil i hi₀ hi₁) (φNode i) ((n : ℝ) * dt) (U i)
        (fun k ↦ U (nbrIdx i hi₀ hi₁ k)) := by
  rw [gnsfdGridStep_def]
  have h0 : i.1 ≠ 0 := hi₀.ne'
  have hL : i.1 ≠ N + 1 := hi₁.ne
  simp [h0, hL]

/-- Multi-step GNSFD time-marching rollout `n ↦ Fin (N + 2) → ℝ` starting from the initial
condition `fun i ↦ P.u₀ (G.node i)` at `n = 0` and advancing via `gnsfdGridStep`. -/
@[expose] noncomputable def gnsfdRollout {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) : ℕ → Fin (N + 2) → ℝ
  | 0 => fun i ↦ P.u₀ (G.node i)
  | n + 1 =>
    gnsfdGridStep P stencil nbrIdx n (gnsfdRollout P G stencil nbrIdx φStep dt n) (φStep n) dt

/-- Initial condition of `gnsfdRollout` at `n = 0`. -/
@[simp]
theorem gnsfdRollout_zero {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) :
    gnsfdRollout P G stencil nbrIdx φStep dt 0 = fun i ↦ P.u₀ (G.node i) :=
  rfl

/-- Recursive time-step equation of `gnsfdRollout` at `n + 1`. -/
@[simp]
theorem gnsfdRollout_succ {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) (n : ℕ) :
    gnsfdRollout P G stencil nbrIdx φStep dt (n + 1) =
      gnsfdGridStep P stencil nbrIdx n (gnsfdRollout P G stencil nbrIdx φStep dt n) (φStep n) dt :=
  rfl

/-- Every positive time level `n ≥ 1` of `gnsfdRollout` satisfies the left Dirichlet condition
`U n 0 = P.uL`. -/
theorem gnsfdRollout_boundary_left {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gnsfdRollout P G stencil nbrIdx φStep dt n 0 = P.uL := by
  cases n with
  | zero => omega
  | succ m => rw [gnsfdRollout_succ, gnsfdGridStep_zero]

/-- Every positive time level `n ≥ 1` of `gnsfdRollout` satisfies the right Dirichlet condition
`U n (Fin.last (N + 1)) = P.uR`. -/
theorem gnsfdRollout_boundary_right {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gnsfdRollout P G stencil nbrIdx φStep dt n (Fin.last (N + 1)) = P.uR := by
  cases n with
  | zero => omega
  | succ m => rw [gnsfdRollout_succ, gnsfdGridStep_last]

/-- Interior update equation of `gnsfdRollout` at time level `n + 1` and interior node `i`. -/
theorem gnsfdRollout_interior {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) (n : ℕ) {i : Fin (N + 2)}
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    gnsfdRollout P G stencil nbrIdx φStep dt (n + 1) i =
      gnsfdNextVal P (stencil i hi₀ hi₁) (φStep n i) ((n : ℝ) * dt)
        (gnsfdRollout P G stencil nbrIdx φStep dt n i)
        (fun k ↦ gnsfdRollout P G stencil nbrIdx φStep dt n (nbrIdx i hi₀ hi₁ k)) := by
  rw [gnsfdRollout_succ, gnsfdGridStep_interior P stencil nbrIdx n _ (φStep n) dt hi₀ hi₁]

/-- Intended-domain rollout witness on `sampleAdvectionDiffusionPDE` and `sampleNonUniformGrid`
with two-sided stencils and `twoSidedNbrIdx`: boundary conditions hold for all `n ≥ 1` and all
interior stencils are non-degenerate. -/
theorem sampleAdvectionDiffusion_gnsfdRollout_boundaries (φStep : ℕ → Fin 5 → ℝ) (dt : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    let stencil : (i : Fin 5) → 0 < i.1 → i.1 < 4 → StarStencil 2 :=
      fun i hi₀ hi₁ ↦ StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1)
    let U := gnsfdRollout sampleAdvectionDiffusionPDE sampleNonUniformGrid stencil
      twoSidedNbrIdx φStep dt
    U n 0 = 0 ∧ U n (Fin.last 4) = 0 ∧
      (∀ (i : Fin 5) (hi₀ : 0 < i.1) (hi₁ : i.1 < 4), (stencil i hi₀ hi₁).IsNonDegenerate) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (gnsfdRollout_boundary_left sampleAdvectionDiffusionPDE sampleNonUniformGrid
      (fun i hi₀ hi₁ ↦ StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1))
      twoSidedNbrIdx φStep dt hn).trans rfl
  · exact (gnsfdRollout_boundary_right sampleAdvectionDiffusionPDE sampleNonUniformGrid
      (fun i hi₀ hi₁ ↦ StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1))
      twoSidedNbrIdx φStep dt hn).trans rfl
  · exact fun i hi₀ hi₁ ↦ StarStencil.isNonDegenerate_twoSided sampleNonUniformGrid i hi₀ hi₁
      one_ne_zero one_ne_zero

end ExplicitSchemes

/-! ### 2. Algorithm 1 Discrete Parameter-Grid Optimization and Rollout -/

section Algorithm1

/-- Discrete parameter-grid optimizer for Algorithm 1: given nonempty finite candidate grids
`αGrid : Fin n₁ → ℝ`, `γGrid : Fin n₂ → ℝ`, `μGrid : Fin n₃ → ℝ`, a parameterized denominator
family `φParam`, and a nodewise error evaluator `errEval`, returns an index triple `(j*, k*, l*)`
minimizing `errEval (gnsfdNextVal P S (φParam (αGrid j) (γGrid k) (μGrid l) dt) t u₀ uNbr)`. -/
noncomputable def alg1BestTriple {s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (S : StarStencil s) (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℝ → ℝ) (dt t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    Fin n₁ × Fin n₂ × Fin n₃ :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (fun p ↦ errEval (gnsfdNextVal P S (φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt)
      t u₀ uNbr))
    ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩, ⟨0, hn₃⟩), Finset.mem_univ _⟩).choose

/-- Numerical GNSFD update value produced by `alg1BestTriple` at the selected parameter triple. -/
@[expose] noncomputable def alg1BestVal {s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (S : StarStencil s) (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℝ → ℝ) (dt t u₀ : ℝ) (uNbr : Fin s → ℝ) : ℝ :=
  let p := alg1BestTriple hn₁ hn₂ hn₃ P S φParam αGrid γGrid μGrid errEval dt t u₀ uNbr
  gnsfdNextVal P S (φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt) t u₀ uNbr

/-- Definitional unfolding of `alg1BestVal`. -/
lemma alg1BestVal_def {s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (S : StarStencil s) (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℝ → ℝ) (dt t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    alg1BestVal hn₁ hn₂ hn₃ P S φParam αGrid γGrid μGrid errEval dt t u₀ uNbr =
      let p := alg1BestTriple hn₁ hn₂ hn₃ P S φParam αGrid γGrid μGrid errEval dt t u₀ uNbr
      gnsfdNextVal P S (φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt) t u₀ uNbr :=
  rfl

/-- Global grid optimality of Algorithm 1: for every candidate triple `(j, k, l)`, the error at
`alg1BestVal` is at most the error at `(j, k, l)`. -/
theorem alg1BestTriple_le {s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (S : StarStencil s) (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℝ → ℝ) (dt t u₀ : ℝ) (uNbr : Fin s → ℝ)
    (j : Fin n₁) (k : Fin n₂) (l : Fin n₃) :
    errEval (alg1BestVal hn₁ hn₂ hn₃ P S φParam αGrid γGrid μGrid errEval dt t u₀ uNbr) ≤
      errEval (gnsfdNextVal P S (φParam (αGrid j) (γGrid k) (μGrid l) dt) t u₀ uNbr) := by
  rw [alg1BestVal_def]
  exact (Finset.exists_min_image (Finset.univ : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (fun p ↦ errEval (gnsfdNextVal P S (φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt)
      t u₀ uNbr))
    ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩, ⟨0, hn₃⟩), Finset.mem_univ _⟩).choose_spec.2
    (j, k, l) (Finset.mem_univ _)

/-- If every grid triple `(αGrid j, γGrid k, μGrid l)` defines an admissible denominator function
that is strictly positive at `dt`, then the selected triple `alg1BestTriple` also defines an
admissible denominator function that is strictly positive at `dt`. -/
theorem alg1BestTriple_denom_admissible {s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (S : StarStencil s) (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℝ → ℝ) (dt t u₀ : ℝ) (uNbr : Fin s → ℝ)
    (hadm : ∀ (j : Fin n₁) (k : Fin n₂) (l : Fin n₃),
      IsDenominatorFunction (φParam (αGrid j) (γGrid k) (μGrid l)) ∧
        0 < φParam (αGrid j) (γGrid k) (μGrid l) dt) :
    let p := alg1BestTriple hn₁ hn₂ hn₃ P S φParam αGrid γGrid μGrid errEval dt t u₀ uNbr
    IsDenominatorFunction (φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2)) ∧
      0 < φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt := by
  dsimp only
  let p := alg1BestTriple hn₁ hn₂ hn₃ P S φParam αGrid γGrid μGrid errEval dt t u₀ uNbr
  exact hadm p.1 p.2.1 p.2.2

/-- Full-grid Algorithm 1 update: enforces Dirichlet boundary conditions at `0` and
`Fin.last (N + 1)` and selects `alg1BestVal` at every interior node `i` using local objective
`errEval i`. -/
@[expose] noncomputable def alg1GridStep {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : Fin (N + 2) → ℝ → ℝ) (n : ℕ) (U : Fin (N + 2) → ℝ) (dt : ℝ) :
    Fin (N + 2) → ℝ :=
  fun i ↦
    if h0 : i.1 = 0 then P.uL
    else if hL : i.1 = N + 1 then P.uR
    else
      have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
      have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
      alg1BestVal hn₁ hn₂ hn₃ P (stencil i hi0 hi1) φParam αGrid γGrid μGrid (errEval i) dt
        ((n : ℝ) * dt) (U i) (fun k ↦ U (nbrIdx i hi0 hi1 k))

/-- Definitional unfolding of `alg1GridStep`. -/
lemma alg1GridStep_def {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : Fin (N + 2) → ℝ → ℝ) (n : ℕ) (U : Fin (N + 2) → ℝ) (dt : ℝ)
    (i : Fin (N + 2)) :
    alg1GridStep hn₁ hn₂ hn₃ P stencil nbrIdx φParam αGrid γGrid μGrid errEval n U dt i =
      if h0 : i.1 = 0 then P.uL
      else if hL : i.1 = N + 1 then P.uR
      else
        have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
        have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
        alg1BestVal hn₁ hn₂ hn₃ P (stencil i hi0 hi1) φParam αGrid γGrid μGrid (errEval i) dt
          ((n : ℝ) * dt) (U i) (fun k ↦ U (nbrIdx i hi0 hi1 k)) :=
  rfl

/-- `alg1GridStep` realizes `gnsfdGridStep` with the nodewise optimal denominator value vector
selected by `alg1BestTriple`. -/
theorem alg1GridStep_eq_gnsfdGridStep {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : Fin (N + 2) → ℝ → ℝ) (n : ℕ) (U : Fin (N + 2) → ℝ) (dt : ℝ) :
    let φNode : Fin (N + 2) → ℝ := fun i ↦
      if h0 : i.1 = 0 then dt
      else if hL : i.1 = N + 1 then dt
      else
        have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
        have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
        let p := alg1BestTriple hn₁ hn₂ hn₃ P (stencil i hi0 hi1) φParam αGrid γGrid μGrid
          (errEval i) dt ((n : ℝ) * dt) (U i) (fun k ↦ U (nbrIdx i hi0 hi1 k))
        φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt
    alg1GridStep hn₁ hn₂ hn₃ P stencil nbrIdx φParam αGrid γGrid μGrid errEval n U dt =
      gnsfdGridStep P stencil nbrIdx n U φNode dt := by
  intro φNode
  ext i
  rw [alg1GridStep_def, gnsfdGridStep_def]
  split_ifs with h0 hL
  · rfl
  · rfl
  · simp only [φNode, h0, ↓reduceDIte, hL, alg1BestVal_def]

/-- Multi-step Algorithm 1 time-marching rollout `n ↦ Fin (N + 2) → ℝ` starting from the initial
condition `fun i ↦ P.u₀ (G.node i)` at `n = 0` and advancing at each time step `n` via
`alg1GridStep` with nodewise error evaluator `errEval n`. -/
@[expose] noncomputable def alg1Rollout {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℕ → Fin (N + 2) → ℝ → ℝ) (dt : ℝ) : ℕ → Fin (N + 2) → ℝ
  | 0 => fun i ↦ P.u₀ (G.node i)
  | n + 1 =>
    alg1GridStep hn₁ hn₂ hn₃ P stencil nbrIdx φParam αGrid γGrid μGrid (errEval n) n
      (alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt n) dt

/-- Initial condition of `alg1Rollout` at `n = 0`. -/
@[simp]
theorem alg1Rollout_zero {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℕ → Fin (N + 2) → ℝ → ℝ) (dt : ℝ) :
    alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt 0 =
      fun i ↦ P.u₀ (G.node i) :=
  rfl

/-- Recursive time-step equation of `alg1Rollout` at `n + 1`. -/
@[simp]
theorem alg1Rollout_succ {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℕ → Fin (N + 2) → ℝ → ℝ) (dt : ℝ) (n : ℕ) :
    alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt (n + 1) =
      alg1GridStep hn₁ hn₂ hn₃ P stencil nbrIdx φParam αGrid γGrid μGrid (errEval n) n
        (alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt n) dt :=
  rfl

/-- Every positive time level `n ≥ 1` of `alg1Rollout` satisfies the left Dirichlet condition
`U n 0 = P.uL`. -/
theorem alg1Rollout_boundary_left {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℕ → Fin (N + 2) → ℝ → ℝ) (dt : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt n 0 = P.uL := by
  cases n with
  | zero => omega
  | succ m =>
    rw [alg1Rollout_succ, alg1GridStep_def]
    simp

/-- Every positive time level `n ≥ 1` of `alg1Rollout` satisfies the right Dirichlet condition
`U n (Fin.last (N + 1)) = P.uR`. -/
theorem alg1Rollout_boundary_right {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℕ → Fin (N + 2) → ℝ → ℝ) (dt : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt n
        (Fin.last (N + 1)) = P.uR := by
  cases n with
  | zero => omega
  | succ m =>
    rw [alg1Rollout_succ, alg1GridStep_def]
    simp

/-- `alg1Rollout` realizes `gnsfdRollout` with the nodewise optimal denominator schedule
selected by `alg1BestTriple` at each time step `n` and interior node `i`. -/
theorem alg1Rollout_eq_gnsfdRollout {N s n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φParam : ℝ → ℝ → ℝ → ℝ → ℝ)
    (αGrid : Fin n₁ → ℝ) (γGrid : Fin n₂ → ℝ) (μGrid : Fin n₃ → ℝ)
    (errEval : ℕ → Fin (N + 2) → ℝ → ℝ) (dt : ℝ) :
    let U := alg1Rollout hn₁ hn₂ hn₃ P G stencil nbrIdx φParam αGrid γGrid μGrid errEval dt
    let φStep : ℕ → Fin (N + 2) → ℝ := fun n i ↦
      if h0 : i.1 = 0 then dt
      else if hL : i.1 = N + 1 then dt
      else
        have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
        have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
        let p := alg1BestTriple hn₁ hn₂ hn₃ P (stencil i hi0 hi1) φParam αGrid γGrid μGrid
          (errEval n i) dt ((n : ℝ) * dt) (U n i) (fun k ↦ U n (nbrIdx i hi0 hi1 k))
        φParam (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) dt
    U = gnsfdRollout P G stencil nbrIdx φStep dt := by
  intro U φStep
  funext n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [gnsfdRollout_succ, ← ih]
    exact alg1GridStep_eq_gnsfdGridStep hn₁ hn₂ hn₃ P stencil nbrIdx φParam αGrid γGrid μGrid
      (errEval m) m (U m) dt

/-- Concrete Algorithm 1 instantiation on Example 1's $11 \times 10 \times 10$ parameter grid
($\alpha_j = j / 10$, $\gamma_k = k + 1$, $\mu_l = l + 1$) with `example1DenomComb` at
$\Delta t = 1 / 10$: the selected parameter triple always yields an admissible, strictly positive
denominator function and achieves error at most every candidate triple on the grid. -/
theorem alg1_example1_instantiation {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (errEval : ℝ → ℝ) (t u₀ : ℝ) (uNbr : Fin s → ℝ) :
    let αGrid : Fin 11 → ℝ := fun j ↦ (j.1 : ℝ) / 10
    let γGrid : Fin 10 → ℝ := fun k ↦ (k.1 : ℝ) + 1
    let μGrid : Fin 10 → ℝ := fun l ↦ (l.1 : ℝ) + 1
    let p := alg1BestTriple (by decide : 0 < 11) (by decide : 0 < 10) (by decide : 0 < 10)
      P S example1DenomComb αGrid γGrid μGrid errEval (1 / 10) t u₀ uNbr
    IsDenominatorFunction (example1DenomComb (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2)) ∧
      0 < example1DenomComb (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) (1 / 10) ∧
      (∀ (j : Fin 11) (k l : Fin 10),
        errEval (alg1BestVal (by decide : 0 < 11) (by decide : 0 < 10) (by decide : 0 < 10)
          P S example1DenomComb αGrid γGrid μGrid errEval (1 / 10) t u₀ uNbr) ≤
          errEval (gnsfdNextVal P S (example1DenomComb (αGrid j) (γGrid k) (μGrid l) (1 / 10))
            t u₀ uNbr)) := by
  dsimp only
  let αGrid : Fin 11 → ℝ := fun j ↦ (j.1 : ℝ) / 10
  let γGrid : Fin 10 → ℝ := fun k ↦ (k.1 : ℝ) + 1
  let μGrid : Fin 10 → ℝ := fun l ↦ (l.1 : ℝ) + 1
  have hadm : ∀ (j : Fin 11) (k : Fin 10) (l : Fin 10),
      IsDenominatorFunction (example1DenomComb (αGrid j) (γGrid k) (μGrid l)) ∧
        0 < example1DenomComb (αGrid j) (γGrid k) (μGrid l) (1 / 10) := by
    intro j k l
    refine example1DenomComb_witness ⟨by positivity, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have hj : (j.1 : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      dsimp only [αGrid]
      linarith
    · have hk : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
      dsimp only [γGrid]
      linarith
    · have hk : (k.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      dsimp only [γGrid]
      linarith
    · have hl : (0 : ℝ) ≤ l.1 := Nat.cast_nonneg l.1
      dsimp only [μGrid]
      linarith
    · have hl : (l.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
      dsimp only [μGrid]
      linarith
  have hsel := alg1BestTriple_denom_admissible (by decide : 0 < 11) (by decide : 0 < 10)
    (by decide : 0 < 10) P S example1DenomComb αGrid γGrid μGrid errEval (1 / 10) t u₀ uNbr hadm
  exact ⟨hsel.1, hsel.2, fun j k l ↦ alg1BestTriple_le (by decide : 0 < 11) (by decide : 0 < 10)
    (by decide : 0 < 10) P S example1DenomComb αGrid γGrid μGrid errEval (1 / 10) t u₀ uNbr j k l⟩

/-- Concrete PDE specialization of `alg1_example1_instantiation` on `sampleExample1PDE`,
`sampleExample1Sol`, and `StarStencil.sampleTwoSidedStencil`. -/
theorem alg1_example1_pde_witness (t : ℝ) :
    let S := StarStencil.sampleTwoSidedStencil
    let errEval : ℝ → ℝ := fun val ↦ |sampleExample1Sol (t + 1 / 10) S.center - val|
    let αGrid : Fin 11 → ℝ := fun j ↦ (j.1 : ℝ) / 10
    let γGrid : Fin 10 → ℝ := fun k ↦ (k.1 : ℝ) + 1
    let μGrid : Fin 10 → ℝ := fun l ↦ (l.1 : ℝ) + 1
    let p := alg1BestTriple (by decide : 0 < 11) (by decide : 0 < 10) (by decide : 0 < 10)
      sampleExample1PDE S example1DenomComb αGrid γGrid μGrid errEval (1 / 10) t
      (sampleExample1Sol t S.center) (fun i ↦ sampleExample1Sol t (S.nbr i))
    IsDenominatorFunction (example1DenomComb (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2)) ∧
      0 < example1DenomComb (αGrid p.1) (γGrid p.2.1) (μGrid p.2.2) (1 / 10) :=
  let S := StarStencil.sampleTwoSidedStencil
  let errEval : ℝ → ℝ := fun val ↦ |sampleExample1Sol (t + 1 / 10) S.center - val|
  let h := alg1_example1_instantiation sampleExample1PDE S errEval t
    (sampleExample1Sol t S.center) (fun i ↦ sampleExample1Sol t (S.nbr i))
  ⟨h.1, h.2.1⟩

end Algorithm1

end Papers.arxiv_2509_12209
