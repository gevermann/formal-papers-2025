module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remo Marini, Riccardo Arpe, "Cyber Risk
   Scoring with QUBO: A Quantum and Hybrid Benchmark Study", arXiv:2512.18305,
   https://arxiv.org/abs/2512.18305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2512_18305.Defs
public import Papers.arxiv_2512_18305.QuboIsing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Properties of the Five Cyber-Risk Hamiltonian Components

This module proves the exact analytical properties of the five Hamiltonian terms `H₁`–`H₅`
(Eqs. (2)–(6), `main.tex:161-199`) and total composite Hamiltonian `H` (Eq. (1), `main.tex:148`)
of `arXiv:2512.18305`:

- **Eq. (2) (`H₁`)**: nonnegativity, unique global minimization at `FS = IS`, higher-risk
  stiffness (`hamiltonianH1_stiffness_lt`), and exact quadratic decomposition.
- **Eq. (3) (`H₂`)**: symmetric bilinear representation `-(1/2) ⟨FS, S · FS⟩`, antitonicity on
  nonnegative risk profiles, box minimization at `FS ≡ 10`, and indefiniteness (non-convexity)
  whenever any positive pairwise coupling exists.
- **Eq. (4) (`H₃`)**: random-walk Laplacian representation `‖L_rw FS‖₂²`, shift invariance,
  exact characterization `H₃(FS) = 0 ↔ FS` is constant on connected components (via Mathlib's
  `SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable`), and exact 2-hop interaction
  coupling formula (`rwLaplacian_gram_offDiag_eq`, `rwLaplacian_gram_pos_of_common_neighbor`)
  showing strictly positive quadratic couplings between every pair of distance-2 vertices.
- **Eq. (5) (`H₄`)**: exact linear-collapse identity
  `H₄(FS) = -∑ i, ((|V| - 2) w_i + W) FS_i`, vanishing under zero flags, and score/flag
  antitonicity.
- **Eq. (6) (`H₅`)**: vanishing when all initial scores are below `7`, and score antitonicity.
- **Composite Hamiltonian `H`**: exact symmetric quadratic representation
  `totalHamiltonian_eq_quadEnergy`, exact 4-bit QUBO and Ising reductions
  (`totalHamiltonian_decodeProfile_eq_quboEnergy`, `isMinOn_totalHamiltonian_iff_qubo`),
  diagonal-dominance positive definiteness (`totalQuadMatrix_posDef_of_diagDom`), unique
  continuous global minimizer (`existsUnique_isMinOn_totalHamiltonian_of_posDef`), and
  unboundedness below when `λ₂` dominates `λ₁` (`totalHamiltonian_unboundedBelow_of_large_lam2`).
-/

public section

namespace Papers.arxiv_2512_18305

open Matrix

/-! ### Component `H₁`: Initial-Score Retention (Eq. (2), `main.tex:157-164`) -/

/-- Nonnegativity `0 ≤ H₁(FS)` whenever all initial scores satisfy `0 ≤ IS_i` (`main.tex:161`). -/
theorem hamiltonianH1_nonneg {V : Type*} [Fintype V] {infra : Infrastructure V}
    (hIS : ∀ i, 0 ≤ infra.initScore i) (fs : V → ℝ) :
    0 ≤ hamiltonianH1 infra fs := by
  rw [hamiltonianH1_eq]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hIS i) (sq_nonneg _)

/-- `H₁` vanishes at the initial score vector `FS = IS` (`main.tex:158-161`). -/
theorem hamiltonianH1_self {V : Type*} [Fintype V] (infra : Infrastructure V) :
    hamiltonianH1 infra infra.initScore = 0 := by
  rw [hamiltonianH1_eq]
  simp

/-- `FS = IS` is a global minimizer of `H₁` whenever `0 ≤ IS_i` for all `i`. -/
theorem hamiltonianH1_isMinOn {V : Type*} [Fintype V] {infra : Infrastructure V}
    (hIS : ∀ i, 0 ≤ infra.initScore i) :
    IsMinOn (hamiltonianH1 infra) Set.univ infra.initScore := by
  rw [isMinOn_univ_iff]
  intro fs
  rw [hamiltonianH1_self]
  exact hamiltonianH1_nonneg hIS fs

/-- When every node has strictly positive initial score `0 < IS_i`, `H₁(FS) = 0 ↔ FS = IS`,
making `IS` the unique global minimizer of `H₁` (`main.tex:158-161`). -/
theorem hamiltonianH1_eq_zero_iff {V : Type*} [Fintype V] {infra : Infrastructure V}
    (hIS : ∀ i, 0 < infra.initScore i) (fs : V → ℝ) :
    hamiltonianH1 infra fs = 0 ↔ fs = infra.initScore := by
  rw [hamiltonianH1_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hIS i)) (sq_nonneg _)]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    have hsq : (infra.initScore i - fs i) ^ 2 = 0 :=
      (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hIS i))
    have hsub : infra.initScore i - fs i = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h i _
    rw [h, sub_self]
    ring

/-- Higher-risk stiffness of `H₁` (`main.tex:158`): for equal nonzero deviations
`|IS_i - FS_i| = |IS_j - FS_j| > 0`, the node with higher initial score `IS_i > IS_j` incurs a
strictly larger retention penalty. -/
theorem hamiltonianH1_stiffness_lt {V : Type*} {infra : Infrastructure V} {fs : V → ℝ}
    {i j : V} (hlt : infra.initScore j < infra.initScore i)
    (hdisp : |infra.initScore i - fs i| = |infra.initScore j - fs j|)
    (hne : fs i ≠ infra.initScore i) :
    infra.initScore j * (infra.initScore j - fs j) ^ 2 <
      infra.initScore i * (infra.initScore i - fs i) ^ 2 := by
  have hsq_eq : (infra.initScore i - fs i) ^ 2 = (infra.initScore j - fs j) ^ 2 := by
    rw [← sq_abs, hdisp, sq_abs]
  have hsq_pos : 0 < (infra.initScore i - fs i) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  rw [← hsq_eq]
  exact mul_lt_mul_of_pos_right hlt hsq_pos

/-- Exact quadratic expansion of `H₁(FS)` into diagonal quadratic, linear, and constant terms. -/
theorem hamiltonianH1_expand {V : Type*} [Fintype V] [DecidableEq V]
    (infra : Infrastructure V) (fs : V → ℝ) :
    hamiltonianH1 infra fs =
      fs ⬝ᵥ (Matrix.diagonal infra.initScore *ᵥ fs) +
        (fun i ↦ -2 * infra.initScore i ^ 2) ⬝ᵥ fs + ∑ i : V, infra.initScore i ^ 3 := by
  rw [hamiltonianH1_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Component `H₂`: Connectivity Risk Penalty (Eq. (3), `main.tex:166-174`) -/

/-- Symmetric bilinear identity `H₂(FS) = -(1/2) * (FS ⬝ᵥ (S *ᵥ FS))` for symmetric zero-diagonal
connection strength matrices `S` (Eq. (3), `main.tex:170`). -/
theorem hamiltonianH2_eq_neg_half_dotProduct {V : Type*} [Fintype V] [LinearOrder V]
    {infra : Infrastructure V} (hsymm : infra.connStrength.IsSymm)
    (hdiag : ∀ i, infra.connStrength i i = 0) (fs : V → ℝ) :
    hamiltonianH2 infra fs = -(1 / 2 : ℝ) * (fs ⬝ᵥ (infra.connStrength *ᵥ fs)) := by
  rw [hamiltonianH2_eq]
  let f : V → V → ℝ := fun i j ↦ infra.connStrength i j * fs i * fs j
  have hf_symm : ∀ i j, f i j = f j i := by
    intro i j
    have hs : infra.connStrength i j = infra.connStrength j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i
    dsimp only [f]
    rw [hs]
    ring
  have hf_diag : ∀ i, f i i = 0 := by
    intro i
    simp [f, hdiag]
  have htwo := two_mul_sum_lt_eq_sum_sum f hf_symm hf_diag
  have hdot : fs ⬝ᵥ (infra.connStrength *ᵥ fs) = ∑ i : V, ∑ j : V, f i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, f]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, ← htwo]
  ring

/-- Antitonicity of `H₂` on nonnegative risk profiles: increasing scores lowers `H₂` whenever
`0 ≤ S_{ij}`, pushing connected nodes toward higher risk (`main.tex:167-170`). -/
theorem hamiltonianH2_antitone_on_nonneg {V : Type*} [Fintype V] [LinearOrder V]
    {infra : Infrastructure V} (hS : ∀ i j, 0 ≤ infra.connStrength i j)
    {fs₁ fs₂ : V → ℝ} (hpos : ∀ i, 0 ≤ fs₁ i) (hle : ∀ i, fs₁ i ≤ fs₂ i) :
    hamiltonianH2 infra fs₂ ≤ hamiltonianH2 infra fs₁ := by
  rw [hamiltonianH2_eq, hamiltonianH2_eq, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · have hpos2 : 0 ≤ fs₂ j := le_trans (hpos j) (hle j)
    have hmul : fs₁ i * fs₁ j ≤ fs₂ i * fs₂ j :=
      mul_le_mul (hle i) (hle j) (hpos j) (le_trans (hpos i) (hle i))
    have hmul' : infra.connStrength i j * (fs₁ i * fs₁ j) ≤
        infra.connStrength i j * (fs₂ i * fs₂ j) :=
      mul_le_mul_of_nonneg_left hmul (hS i j)
    linarith [hpos2]
  · exact le_rfl

/-- On `riskBox V = [1, 10]^V`, `H₂` attains its global minimum at the all-maximum risk profile
`FS ≡ 10` whenever `0 ≤ S_{ij}`. -/
theorem hamiltonianH2_isMinOn_riskBox_const_ten {V : Type*} [Fintype V] [LinearOrder V]
    {infra : Infrastructure V} (hS : ∀ i j, 0 ≤ infra.connStrength i j) :
    IsMinOn (hamiltonianH2 infra) (riskBox V) (fun _ ↦ 10) := by
  rw [isMinOn_iff]
  intro fs hfs
  rw [mem_riskBox_iff] at hfs
  exact hamiltonianH2_antitone_on_nonneg hS
    (fun i ↦ le_trans zero_le_one (hfs i).1) (fun i ↦ (hfs i).2)

/-- Indefiniteness (non-convexity) of `H₂`: whenever a symmetric zero-diagonal strength matrix
has any positive off-diagonal entry `S_{ab} > 0`, `H₂` takes both strictly negative values
(on `e_a + e_b`) and strictly positive values (on `e_a - e_b`). -/
theorem hamiltonianH2_indefinite {V : Type*} [Fintype V] [LinearOrder V]
    {infra : Infrastructure V} (hsymm : infra.connStrength.IsSymm)
    (hdiag : ∀ i, infra.connStrength i i = 0)
    {a b : V} (hab : a ≠ b) (hSab : 0 < infra.connStrength a b) :
    (∃ fs : V → ℝ, hamiltonianH2 infra fs < 0) ∧
      (∃ fs : V → ℝ, 0 < hamiltonianH2 infra fs) := by
  have hs : infra.connStrength b a = infra.connStrength a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm a) b
  have heval : ∀ (s : ℝ),
      hamiltonianH2 infra (fun k ↦ if k = a then 1 else if k = b then s else 0) =
        -(s * infra.connStrength a b) := by
    intro s
    rw [hamiltonianH2_eq_neg_half_dotProduct hsymm hdiag]
    simp only [dotProduct, Matrix.mulVec]
    have hinner : ∀ i : V,
        (∑ j : V, (if i = a then (1 : ℝ) else if i = b then s else 0) *
          (infra.connStrength i j * (if j = a then 1 else if j = b then s else 0))) =
        if i = a then s * infra.connStrength a b
        else if i = b then s * infra.connStrength b a else 0 := by
      intro i
      by_cases hia : i = a
      · rw [hia]
        have hba : b ≠ a := Ne.symm hab
        have hterm : ∀ j : V,
            (1 : ℝ) * (infra.connStrength a j * (if j = a then 1 else if j = b then s else 0)) =
              if j = b then s * infra.connStrength a b else 0 := by
          intro j
          by_cases hja : j = a
          · rw [hja]; simp [hdiag a, hab]
          · by_cases hjb : j = b
            · rw [hjb]; simp [hba]; ring
            · simp [hja, hjb]
        simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
        simp
      · by_cases hib : i = b
        · rw [hib]
          have hba : b ≠ a := Ne.symm hab
          have hterm : ∀ j : V,
              s * (infra.connStrength b j * (if j = a then 1 else if j = b then s else 0)) =
                if j = a then s * infra.connStrength b a else 0 := by
            intro j
            by_cases hja : j = a
            · rw [hja]; simp
            · by_cases hjb : j = b
              · rw [hjb]; simp [hba, hdiag b]
              · simp [hja, hjb]
          simp only [hba, ↓reduceIte]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
          simp
        · simp only [hia, hib, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    conv_lhs =>
      arg 2; arg 2; ext i
      rw [Finset.mul_sum, hinner i]
    have hsum : (∑ i : V, if i = a then s * infra.connStrength a b
        else if i = b then s * infra.connStrength b a else 0) =
        s * infra.connStrength a b + s * infra.connStrength b a := by
      have hsplit : ∀ i : V,
          (if i = a then s * infra.connStrength a b
            else if i = b then s * infra.connStrength b a else 0) =
          (if i = a then s * infra.connStrength a b else 0) +
            (if i = b then s * infra.connStrength b a else 0) := by
        intro i
        by_cases hia : i = a
        · rw [hia]; simp [hab]
        · by_cases hib : i = b
          · rw [hib]; simp [Ne.symm hab]
          · simp [hia, hib]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp
    rw [hsum, hs]
    ring
  refine ⟨⟨fun k ↦ if k = a then 1 else if k = b then 1 else 0, ?_⟩,
    ⟨fun k ↦ if k = a then 1 else if k = b then -1 else 0, ?_⟩⟩
  · rw [heval 1]; linarith
  · rw [heval (-1)]; linarith

/-! ### Component `H₃`: Random-Walk Laplacian & 2-Hop Coupling Density (`main.tex:175-183`) -/

/-- Nonnegativity `0 ≤ H₃(FS)` for every score vector `FS` (Eq. (4), `main.tex:179`). -/
theorem hamiltonianH3_nonneg {V : Type*} [Fintype V]
    (infra : Infrastructure V) [DecidableRel infra.graph.Adj] (fs : V → ℝ) :
    0 ≤ hamiltonianH3 infra fs := by
  rw [hamiltonianH3_eq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact random-walk Laplacian norm-squared identity `H₃(FS) = ∑ i, (L_rw *ᵥ FS)_i^2` on graphs
without isolated vertices (`∀ i, 0 < G.degree i`). -/
theorem hamiltonianH3_eq_sum_rwLaplacian_sq {V : Type*} [Fintype V] [DecidableEq V]
    {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (fs : V → ℝ) :
    hamiltonianH3 infra fs = ∑ i : V, (rwLaplacian infra.graph *ᵥ fs) i ^ 2 := by
  rw [hamiltonianH3_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rwLaplacian_mulVec_apply infra.graph fs (hdeg i)]

/-- Exact quadratic-form identity `H₃(FS) = FS ⬝ᵥ ((L_rwᵀ * L_rw) *ᵥ FS)` on graphs without
isolated vertices. -/
theorem hamiltonianH3_eq_dotProduct_gram {V : Type*} [Fintype V] [DecidableEq V]
    {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (fs : V → ℝ) :
    hamiltonianH3 infra fs =
      fs ⬝ᵥ (((rwLaplacian infra.graph)ᵀ * rwLaplacian infra.graph) *ᵥ fs) := by
  rw [hamiltonianH3_eq_sum_rwLaplacian_sq hdeg]
  have hgram :
      fs ⬝ᵥ (((rwLaplacian infra.graph)ᵀ * rwLaplacian infra.graph) *ᵥ fs) =
        (rwLaplacian infra.graph *ᵥ fs) ⬝ᵥ (rwLaplacian infra.graph *ᵥ fs) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hgram]
  simp only [dotProduct, sq]

/-- Uniform shift invariance `H₃(FS + t·1) = H₃(FS)` on graphs without isolated vertices. -/
theorem hamiltonianH3_shift_invariant {V : Type*} [Fintype V]
    {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (fs : V → ℝ) (t : ℝ) :
    hamiltonianH3 infra (fun i ↦ fs i + t) = hamiltonianH3 infra fs := by
  rw [hamiltonianH3_eq, hamiltonianH3_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdegR : (infra.graph.degree i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hdeg i))
  have hcard : (infra.graph.neighborFinset i).card = infra.graph.degree i :=
    infra.graph.card_neighborFinset_eq_degree (v := i)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, add_div,
    mul_div_cancel_left₀ _ hdegR]
  ring

/-- `H₃` vanishes identically on constant risk profiles when no vertex is isolated. -/
theorem hamiltonianH3_const {V : Type*} [Fintype V]
    {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (c : ℝ) :
    hamiltonianH3 infra (fun _ ↦ c) = 0 := by
  have h0 : hamiltonianH3 infra (fun _ ↦ (0 : ℝ)) = 0 := by
    rw [hamiltonianH3_eq]
    simp
  have hshift := hamiltonianH3_shift_invariant hdeg (fun _ ↦ (0 : ℝ)) c
  simpa using hshift.trans h0

/-- Exact discrete-harmonic kernel characterization of `H₃` (Eq. (4), `main.tex:179`): on a finite
graph with no isolated vertices, `H₃(FS) = 0` iff `FS` is constant on every connected component of
`infra.graph`, proved via `SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable`. -/
theorem hamiltonianH3_eq_zero_iff_forall_reachable {V : Type*} [Fintype V]
    {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (fs : V → ℝ) :
    hamiltonianH3 infra fs = 0 ↔ ∀ i j : V, infra.graph.Reachable i j → fs i = fs j := by
  classical
  rw [hamiltonianH3_eq_sum_rwLaplacian_sq hdeg,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    ← SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  constructor
  · intro h
    ext i
    have hi : (rwLaplacian infra.graph *ᵥ fs) i = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    rw [rwLaplacian_mulVec_apply_div] at hi
    have hdegR : (infra.graph.degree i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hdeg i))
    exact (div_eq_zero_iff.mp hi).resolve_right hdegR
  · intro h i _
    rw [rwLaplacian_mulVec_apply_div, h]
    simp

/-- On a connected graph with at least `2` vertices, `H₃(FS) = 0` iff `FS` is globally constant. -/
theorem hamiltonianH3_eq_zero_iff_const_of_connected {V : Type*} [Fintype V]
    {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hconn : infra.graph.Connected) (hcard : 1 < Fintype.card V) (fs : V → ℝ) :
    hamiltonianH3 infra fs = 0 ↔ ∃ c : ℝ, ∀ i, fs i = c := by
  have hdeg : ∀ i : V, 0 < infra.graph.degree i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : V, j ≠ i := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
      exact exists_ne i
    have hreach : infra.graph.Reachable i j := hconn i j
    rcases hreach.some with _ | ⟨hadj, _⟩
    · exact absurd rfl hj
    · rw [← infra.graph.card_neighborFinset_eq_degree (v := i)]
      exact Finset.card_pos.mpr ⟨_, (infra.graph.mem_neighborFinset i _).mpr hadj⟩
  rw [hamiltonianH3_eq_zero_iff_forall_reachable hdeg]
  constructor
  · intro h
    have : Nonempty V := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hcard)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨fs v₀, fun i ↦ h i v₀ (hconn i v₀)⟩
  · rintro ⟨c, hc⟩ i j _
    rw [hc i, hc j]

/-- Exact off-diagonal entry of the `H₃` quadratic interaction matrix `L_rwᵀ * L_rw` for distinct
nodes `j ≠ k`:
`(L_rwᵀ * L_rw)_{j,k} = -(1/d_j + 1/d_k) · 1_{j ~ k} + ∑_{i ∈ N(j) ∩ N(k)} 1/d_i^2`. -/
theorem rwLaplacian_gram_offDiag_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i)
    {j k : V} (hjk : j ≠ k) :
    ((rwLaplacian G)ᵀ * rwLaplacian G) j k =
      -(if G.Adj j k then (G.degree j : ℝ)⁻¹ + (G.degree k : ℝ)⁻¹ else 0) +
        ∑ i ∈ G.neighborFinset j ∩ G.neighborFinset k, ((G.degree i : ℝ) ^ 2)⁻¹ := by
  have hlap_diag : ∀ i : V, G.lapMatrix ℝ i i = (G.degree i : ℝ) := by
    intro i
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  have hlap_off : ∀ {a b : V}, a ≠ b → G.lapMatrix ℝ a b = if G.Adj a b then -1 else 0 := by
    intro a b hab
    by_cases h : G.Adj a b <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hab, h]
  have hrw_diag : ∀ i : V, rwLaplacian G i i = 1 := by
    intro i
    rw [rwLaplacian_apply, hlap_diag i]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hdeg i)))
  have hrw_off : ∀ {a b : V}, a ≠ b →
      rwLaplacian G a b = if G.Adj a b then -((G.degree a : ℝ)⁻¹) else 0 := by
    intro a b hab
    rw [rwLaplacian_apply, hlap_off hab]
    split_ifs <;> simp [div_eq_mul_inv]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have hsplit : ∀ i : V,
      rwLaplacian G i j * rwLaplacian G i k =
        (if i = j then rwLaplacian G j j * rwLaplacian G j k else 0) +
          (if i = k then rwLaplacian G k j * rwLaplacian G k k else 0) +
          if i ∈ G.neighborFinset j ∩ G.neighborFinset k then ((G.degree i : ℝ) ^ 2)⁻¹ else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      have hnotmem : i ∉ G.neighborFinset i ∩ G.neighborFinset k := by
        simp [SimpleGraph.mem_neighborFinset]
      simp [hjk, hnotmem]
    · by_cases hik : i = k
      · subst hik
        have hnotmem : i ∉ G.neighborFinset j ∩ G.neighborFinset i := by
          simp [SimpleGraph.mem_neighborFinset]
        simp [Ne.symm hjk, hnotmem]
      · have hij' : i ≠ j := hij
        have hik' : i ≠ k := hik
        rw [hrw_off hij', hrw_off hik']
        simp only [hij', hik', ↓reduceIte, zero_add]
        by_cases h1 : G.Adj i j
        · by_cases h2 : G.Adj i k
          · have hmem : i ∈ G.neighborFinset j ∩ G.neighborFinset k := by
              simp [SimpleGraph.mem_neighborFinset, h1.symm, h2.symm]
            simp only [h1, h2, hmem, ↓reduceIte]
            ring
          · have hnotmem : i ∉ G.neighborFinset j ∩ G.neighborFinset k := by
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
              exact fun h ↦ h2 h.2.symm
            simp only [h1, h2, hnotmem, ↓reduceIte, mul_zero]
        · have hnotmem : i ∉ G.neighborFinset j ∩ G.neighborFinset k := by
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact fun h ↦ h1 h.1.symm
          simp only [h1, hnotmem, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_mem, Finset.univ_inter]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [hrw_diag j, hrw_diag k, hrw_off hjk, hrw_off (Ne.symm hjk)]
  by_cases hadj : G.Adj j k
  · simp only [hadj, hadj.symm, ↓reduceIte]
    ring
  · have hadj' : ¬ G.Adj k j := fun h ↦ hadj h.symm
    simp only [hadj, hadj', ↓reduceIte]
    ring

/-- 2-Hop QUBO Coupling Theorem (`main.tex:70, 268, 310`): for any two distinct non-adjacent nodes
`j ≠ k` sharing at least one common neighbor `i`, the `H₃` quadratic interaction matrix entry
`(L_rwᵀ * L_rw)_{j, k}` is strictly positive. Thus `H₃` induces a strictly nonzero 2-hop pairwise
QUBO coupling between every pair of distance-2 vertices, turning vertex neighborhoods into QUBO
cliques. -/
theorem rwLaplacian_gram_pos_of_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v)
    {j k i : V} (hjk : j ≠ k) (hnadj : ¬ G.Adj j k)
    (hij : G.Adj i j) (hik : G.Adj i k) :
    0 < ((rwLaplacian G)ᵀ * rwLaplacian G) j k := by
  rw [rwLaplacian_gram_offDiag_eq G hdeg hjk]
  simp only [hnadj, ↓reduceIte, neg_zero, zero_add]
  have hmem : i ∈ G.neighborFinset j ∩ G.neighborFinset k := by
    simp [SimpleGraph.mem_neighborFinset, hij.symm, hik.symm]
  have hpos_i : 0 < ((G.degree i : ℝ) ^ 2)⁻¹ := by
    have hd : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr (hdeg i)
    positivity
  exact lt_of_lt_of_le hpos_i
    (Finset.single_le_sum (f := fun v : V ↦ ((G.degree v : ℝ) ^ 2)⁻¹)
      (fun v _ ↦ by positivity) hmem)

/-! ### Component `H₄`: Exposure and Update-Flag Term (Eq. (5), `main.tex:184-192`) -/

/-- Exact linear-collapse identity for Eq. (5) (`main.tex:188`):
`H₄(FS) = -∑ i, ((|V| - 2) * w_i + ∑ j, w_j) * FS_i`,
showing that the literal pair-sum expression for `H₄` is purely linear in `FS` with zero
quadratic cross-terms. -/
theorem hamiltonianH4_eq_linear {V : Type*} [Fintype V] [LinearOrder V]
    (infra : Infrastructure V) (fs : V → ℝ) :
    hamiltonianH4 infra fs =
      -(∑ i : V,
        (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * fs i) := by
  rw [hamiltonianH4_eq]
  congr 1
  let f : V → V → ℝ := fun i j ↦
    if i = j then 0 else (flagWeight infra i + flagWeight infra j) * (fs i + fs j)
  have hf_symm : ∀ i j, f i j = f j i := by
    intro i j
    dsimp only [f]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp only [h, h', ↓reduceIte]
      ring
  have hf_diag : ∀ i, f i i = 0 := fun i ↦ by simp [f]
  have hlt_eq :
      (∑ i : V, ∑ j : V,
          if i < j then (flagWeight infra i + flagWeight infra j) * (fs i + fs j) else 0) =
        ∑ i : V, ∑ j : V, if i < j then f i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · simp [f, ne_of_lt hlt]
    · rfl
  have hdouble :
      (∑ i : V, ∑ j : V, f i j) =
        2 * ∑ i : V,
          (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * fs i := by
    have hsplit : ∀ i j : V,
        f i j = (flagWeight infra i + flagWeight infra j) * (fs i + fs j) -
          if i = j then 4 * flagWeight infra i * fs i else 0 := by
      intro i j
      dsimp only [f]
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    simp_rw [hsplit]
    simp_rw [Finset.sum_sub_distrib]
    have hdiag_sum :
        (∑ i : V, ∑ j : V, if i = j then 4 * flagWeight infra i * fs i else 0) =
          ∑ i : V, 4 * flagWeight infra i * fs i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hdiag_sum]
    have hexpand :
        (∑ i : V, ∑ j : V, (flagWeight infra i + flagWeight infra j) * (fs i + fs j)) =
          (∑ i : V, ∑ j : V, flagWeight infra i * fs i) +
            (∑ i : V, ∑ j : V, flagWeight infra i * fs j) +
            (∑ i : V, ∑ j : V, flagWeight infra j * fs i) +
            (∑ i : V, ∑ j : V, flagWeight infra j * fs j) := by
      have hterm : ∀ i j : V,
          (flagWeight infra i + flagWeight infra j) * (fs i + fs j) =
            flagWeight infra i * fs i + flagWeight infra i * fs j +
              flagWeight infra j * fs i + flagWeight infra j * fs j := fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hexpand]
    have s1 : (∑ i : V, ∑ _j : V, flagWeight infra i * fs i) =
        ∑ i : V, (Fintype.card V : ℝ) * flagWeight infra i * fs i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have s4 : (∑ _i : V, ∑ j : V, flagWeight infra j * fs j) =
        ∑ i : V, (Fintype.card V : ℝ) * flagWeight infra i * fs i := by
      rw [Finset.sum_comm]
      exact s1
    have s3 : (∑ i : V, ∑ j : V, flagWeight infra j * fs i) =
        ∑ i : V, totalFlagWeight infra * fs i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [totalFlagWeight_eq, Finset.sum_mul]
    have s2 : (∑ i : V, ∑ j : V, flagWeight infra i * fs j) =
        ∑ i : V, totalFlagWeight infra * fs i := by
      rw [Finset.sum_comm]
      exact s3
    rw [s1, s2, s3, s4, Finset.mul_sum]
    have hcomb :
        ((∑ i : V, (Fintype.card V : ℝ) * flagWeight infra i * fs i) +
            (∑ i : V, totalFlagWeight infra * fs i) +
            (∑ i : V, totalFlagWeight infra * fs i) +
            (∑ i : V, (Fintype.card V : ℝ) * flagWeight infra i * fs i)) -
          (∑ i : V, 4 * flagWeight infra i * fs i) =
        ∑ i : V,
          (((Fintype.card V : ℝ) * flagWeight infra i * fs i + totalFlagWeight infra * fs i +
              totalFlagWeight infra * fs i + (Fintype.card V : ℝ) * flagWeight infra i * fs i) -
            4 * flagWeight infra i * fs i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hcomb]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htwo := two_mul_sum_lt_eq_sum_sum f hf_symm hf_diag
  rw [hlt_eq]
  linarith

/-- `H₄` vanishes identically when no node has update or internet-exposure flags set
(`main.tex:123`). -/
theorem hamiltonianH4_eq_zero_of_no_flags {V : Type*} [Fintype V] [LinearOrder V]
    {infra : Infrastructure V}
    (hno : ∀ i, infra.noUpdate i = false) (hint : ∀ i, infra.internetExposed i = false)
    (fs : V → ℝ) :
    hamiltonianH4 infra fs = 0 := by
  rw [hamiltonianH4_eq]
  have hw : ∀ i, flagWeight infra i = 0 := by
    intro i
    rw [flagWeight_eq, hno i, hint i]
    simp
  simp [hw]

/-- Antitonicity of `H₄` in final scores: increasing scores lowers `H₄`. -/
theorem hamiltonianH4_antitone_scores {V : Type*} [Fintype V] [LinearOrder V]
    (infra : Infrastructure V) {fs₁ fs₂ : V → ℝ} (hle : ∀ i, fs₁ i ≤ fs₂ i) :
    hamiltonianH4 infra fs₂ ≤ hamiltonianH4 infra fs₁ := by
  rw [hamiltonianH4_eq, hamiltonianH4_eq, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (add_le_add (hle i) (hle j))
      (add_nonneg (flagWeight_nonneg infra i) (flagWeight_nonneg infra j))
  · exact le_rfl

/-- Antitonicity of `H₄` in exposure/update flags (Appendix A, `main.tex:377`): activating flags
lowers `H₄` on nonnegative score profiles, amplifying risk pressure. -/
theorem hamiltonianH4_antitone_flags {V : Type*} [Fintype V] [LinearOrder V]
    {infra₁ infra₂ : Infrastructure V}
    (hflags : ∀ i, flagWeight infra₁ i ≤ flagWeight infra₂ i)
    {fs : V → ℝ} (hpos : ∀ i, 0 ≤ fs i) :
    hamiltonianH4 infra₂ fs ≤ hamiltonianH4 infra₁ fs := by
  rw [hamiltonianH4_eq, hamiltonianH4_eq, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (add_le_add (hflags i) (hflags j))
      (add_nonneg (hpos i) (hpos j))
  · exact le_rfl

/-! ### Component `H₅`: Critical-Node Preservation (Eq. (6), `main.tex:194-200`) -/

/-- Indicator vector taking value `-1` on critical nodes (`IS_i ≥ 7`) and `0` otherwise. -/
noncomputable def criticalLinearVec {V : Type*} (infra : Infrastructure V) : V → ℝ := by
  classical
  exact fun i ↦ if (7 : ℝ) ≤ infra.initScore i then -1 else 0

/-- Linear inner-product form `H₅(FS) = criticalLinearVec infra ⬝ᵥ FS`. -/
theorem hamiltonianH5_eq_dotProduct {V : Type*} [Fintype V]
    (infra : Infrastructure V) (fs : V → ℝ) :
    hamiltonianH5 infra fs = criticalLinearVec infra ⬝ᵥ fs := by
  classical
  rw [hamiltonianH5_eq_neg_sum_ite]
  simp only [dotProduct, criticalLinearVec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (7 : ℝ) ≤ infra.initScore i <;> simp [h]

/-- `H₅` vanishes identically when all nodes have initial score strictly below `7`
(`main.tex:117, 195-198`). -/
theorem hamiltonianH5_eq_zero_of_lt_seven {V : Type*} [Fintype V]
    {infra : Infrastructure V} (hlt : ∀ i, infra.initScore i < 7) (fs : V → ℝ) :
    hamiltonianH5 infra fs = 0 := by
  classical
  rw [hamiltonianH5_eq_neg_sum_ite]
  have hzero : ∀ i : V, (if (7 : ℝ) ≤ infra.initScore i then fs i else 0) = 0 := fun i ↦ by
    simp [not_le.mpr (hlt i)]
  simp [hzero]

/-- Antitonicity of `H₅` in final scores (Eq. (6), `main.tex:198`). -/
theorem hamiltonianH5_antitone {V : Type*} [Fintype V]
    (infra : Infrastructure V) {fs₁ fs₂ : V → ℝ} (hle : ∀ i, fs₁ i ≤ fs₂ i) :
    hamiltonianH5 infra fs₂ ≤ hamiltonianH5 infra fs₁ := by
  classical
  rw [hamiltonianH5_eq_neg_sum_ite, hamiltonianH5_eq_neg_sum_ite, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact hle i
  · exact le_rfl

/-! ### Composite Hamiltonian `H`: Quadratic Form, QUBO Reduction, Convexity & Uniqueness -/

/-- Symmetric quadratic matrix `A = λ₁ diag(IS) - (λ₂/2) S + λ₃ L_rwᵀ L_rw` of the composite
cyber-risk Hamiltonian (Eq. (1), `main.tex:148-199`). -/
noncomputable def totalQuadMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (w : HamiltonianWeights) (infra : Infrastructure V) [DecidableRel infra.graph.Adj] :
    Matrix V V ℝ :=
  w.lam1 • Matrix.diagonal infra.initScore - (w.lam2 / 2) • infra.connStrength +
    w.lam3 • ((rwLaplacian infra.graph)ᵀ * rwLaplacian infra.graph)

/-- Linear coefficient vector `b` of the composite cyber-risk Hamiltonian. -/
noncomputable def totalLinearVec {V : Type*} [Fintype V]
    (w : HamiltonianWeights) (infra : Infrastructure V) : V → ℝ :=
  fun i ↦
    -2 * w.lam1 * infra.initScore i ^ 2 -
      w.lam4 * (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) +
      w.lam5 * criticalLinearVec infra i

/-- Constant energy offset `c = λ₁ ∑ i, IS_i^3` of the composite cyber-risk Hamiltonian. -/
def totalConst {V : Type*} [Fintype V]
    (w : HamiltonianWeights) (infra : Infrastructure V) : ℝ :=
  w.lam1 * ∑ i : V, infra.initScore i ^ 3

/-- Symmetry of `totalQuadMatrix w infra` whenever `infra.connStrength` is symmetric. -/
theorem totalQuadMatrix_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm) :
    (totalQuadMatrix w infra).IsSymm := by
  unfold totalQuadMatrix
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.diagonal_transpose, hsymm,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact quadratic representation of Eq. (1) (`main.tex:148-199`):
`H(FS) = FS ⬝ᵥ (A *ᵥ FS) + b ⬝ᵥ FS + c` with `A = totalQuadMatrix w infra`,
`b = totalLinearVec w infra`, and `c = totalConst w infra`. -/
theorem totalHamiltonian_eq_quadEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm) (hdiag : ∀ i, infra.connStrength i i = 0)
    (hdeg : ∀ i, 0 < infra.graph.degree i) (fs : V → ℝ) :
    totalHamiltonian w infra fs =
      quadEnergy (totalQuadMatrix w infra) (totalLinearVec w infra) (totalConst w infra) fs := by
  rw [totalHamiltonian_eq, hamiltonianH1_expand,
    hamiltonianH2_eq_neg_half_dotProduct hsymm hdiag,
    hamiltonianH3_eq_dotProduct_gram hdeg, hamiltonianH4_eq_linear,
    hamiltonianH5_eq_dotProduct, quadEnergy_eq]
  unfold totalQuadMatrix totalLinearVec totalConst
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_smul]
  simp only [smul_eq_mul]
  have hlin :
      (fun i ↦ -2 * w.lam1 * infra.initScore i ^ 2 -
          w.lam4 * (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) +
          w.lam5 * criticalLinearVec infra i) ⬝ᵥ fs =
        w.lam1 * ((fun i ↦ -2 * infra.initScore i ^ 2) ⬝ᵥ fs) +
          w.lam4 * (-(∑ i : V,
            (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * fs i)) +
          w.lam5 * (criticalLinearVec infra ⬝ᵥ fs) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  ring

/-- Exact 4-bit QUBO reduction of the composite cyber-risk Hamiltonian (`main.tex:138, 148-199`):
evaluating `totalHamiltonian w infra` on any decoded `4 |V|`-bit binary assignment equals a pure
QUBO energy plus an explicit constant offset. -/
theorem totalHamiltonian_decodeProfile_eq_quboEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm) (hdiag : ∀ i, infra.connStrength i i = 0)
    (hdeg : ∀ i, 0 < infra.graph.degree i) (x : V ×ₗ Fin 4 → Bool) :
    totalHamiltonian w infra (decodeProfile x) =
      quboEnergy (encodedQuboMatrix (totalQuadMatrix w infra) (totalLinearVec w infra)) x +
        encodedQuboOffset (totalQuadMatrix w infra) (totalLinearVec w infra)
          (totalConst w infra) := by
  rw [totalHamiltonian_eq_quadEnergy w hsymm hdiag hdeg,
    quadEnergy_decodeProfile_eq_quboEnergy (totalQuadMatrix_isSymm w hsymm)]

/-- Exact discrete-optimality equivalence between the 5-term cyber-risk Hamiltonian on
`{1, …, 10}^V` and its `4 |V|`-bit QUBO formulation (`main.tex:138, 148-199`). -/
theorem isMinOn_totalHamiltonian_iff_qubo {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm) (hdiag : ∀ i, infra.connStrength i i = 0)
    (hdeg : ∀ i, 0 < infra.graph.degree i) (x : V ×ₗ Fin 4 → Bool) :
    IsMinOn (quboEnergy (encodedQuboMatrix (totalQuadMatrix w infra) (totalLinearVec w infra)))
        Set.univ x ↔
      IsMinOn (fun r : V → Fin 10 ↦ totalHamiltonian w infra (scoreProfile r))
        Set.univ (decodeProfileFin x) := by
  have heq : (fun r : V → Fin 10 ↦ totalHamiltonian w infra (scoreProfile r)) =
      fun r : V → Fin 10 ↦
        quadEnergy (totalQuadMatrix w infra) (totalLinearVec w infra) (totalConst w infra)
          (scoreProfile r) := by
    ext r
    exact totalHamiltonian_eq_quadEnergy w hsymm hdiag hdeg (scoreProfile r)
  rw [heq]
  exact isMinOn_encodedQubo_iff_discrete (totalQuadMatrix_isSymm w hsymm)
    (totalLinearVec w infra) (totalConst w infra) x

/-- Diagonal-dominance positive-definiteness criterion for `totalQuadMatrix w infra`: if
`0 ≤ λ₃` and `(|λ₂|/2) * ∑ j, |S_{ij}| < λ₁ * IS_i` at every node `i`, then `totalQuadMatrix`
is strictly positive definite (`Matrix.PosDef`). -/
theorem totalQuadMatrix_posDef_of_diagDom {V : Type*} [Fintype V] [DecidableEq V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm)
    (hlam3 : 0 ≤ w.lam3)
    (hdom : ∀ i : V,
      (|w.lam2| / 2) * (∑ j : V, |infra.connStrength i j|) < w.lam1 * infra.initScore i) :
    (totalQuadMatrix w infra).PosDef := by
  have hA_symm : (totalQuadMatrix w infra).IsSymm := totalQuadMatrix_isSymm w hsymm
  have hA_herm : (totalQuadMatrix w infra).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA_symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_herm fun x hx ↦ ?_
  simp only [star_trivial]
  -- Expand the quadratic form into its three parts.
  have hquad_split :
      x ⬝ᵥ (totalQuadMatrix w infra *ᵥ x) =
        (∑ i : V, w.lam1 * infra.initScore i * x i ^ 2) -
          (w.lam2 / 2) * (x ⬝ᵥ (infra.connStrength *ᵥ x)) +
          w.lam3 * ∑ i : V, (rwLaplacian infra.graph *ᵥ x) i ^ 2 := by
    unfold totalQuadMatrix
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul]
    simp only [smul_eq_mul]
    have hdiag_part :
        w.lam1 * (x ⬝ᵥ (Matrix.diagonal infra.initScore *ᵥ x)) =
          ∑ i : V, w.lam1 * infra.initScore i * x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hgram_part :
        x ⬝ᵥ (((rwLaplacian infra.graph)ᵀ * rwLaplacian infra.graph) *ᵥ x) =
          ∑ i : V, (rwLaplacian infra.graph *ᵥ x) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hdiag_part, hgram_part]
  -- Bound the connectivity coupling term via `|x_i x_j| ≤ (x_i^2 + x_j^2) / 2`.
  have hS_bound :
      (w.lam2 / 2) * (x ⬝ᵥ (infra.connStrength *ᵥ x)) ≤
        ∑ i : V, ((|w.lam2| / 2) * ∑ j : V, |infra.connStrength i j|) * x i ^ 2 := by
    have hsymm_abs : ∀ i j : V, |infra.connStrength i j| = |infra.connStrength j i| := by
      intro i j
      have hs : infra.connStrength i j = infra.connStrength j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i
      rw [hs]
    have h1 :
        (w.lam2 / 2) * (x ⬝ᵥ (infra.connStrength *ᵥ x)) ≤
          (|w.lam2| / 2) *
            ∑ i : V, ∑ j : V, |infra.connStrength i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
      have habs :
          (w.lam2 / 2) * (x ⬝ᵥ (infra.connStrength *ᵥ x)) ≤
            |(w.lam2 / 2) * (x ⬝ᵥ (infra.connStrength *ᵥ x))| := le_abs_self _
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
      refine le_trans habs (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      have hterm : |x i * (infra.connStrength i j * x j)| =
          |infra.connStrength i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]; ring
      rw [hterm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have hxi : |x i| ^ 2 = x i ^ 2 := sq_abs _
      have hxj : |x j| ^ 2 = x j ^ 2 := sq_abs _
      nlinarith
    have h2 :
        ∑ i : V, ∑ j : V, |infra.connStrength i j| * ((x i ^ 2 + x j ^ 2) / 2) =
          ∑ i : V, (∑ j : V, |infra.connStrength i j|) * x i ^ 2 := by
      have hsplit : ∀ i j : V,
          |infra.connStrength i j| * ((x i ^ 2 + x j ^ 2) / 2) =
            (|infra.connStrength i j| * x i ^ 2) / 2 +
              (|infra.connStrength i j| * x j ^ 2) / 2 := fun i j ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap :
          (∑ i : V, ∑ j : V, (|infra.connStrength i j| * x j ^ 2) / 2) =
            ∑ i : V, ∑ j : V, (|infra.connStrength i j| * x i ^ 2) / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hsymm_abs j i]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, Finset.mul_sum] at h1
    refine le_trans h1 (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hgram_nonneg : 0 ≤ w.lam3 * ∑ i : V, (rwLaplacian infra.graph *ᵥ x) i ^ 2 :=
    mul_nonneg hlam3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hex_nz : ∃ i : V, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_nz
  have hmargin :
      0 < ∑ i : V,
        (w.lam1 * infra.initScore i - (|w.lam2| / 2) * ∑ j : V, |infra.connStrength i j|) *
          x i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt (hdom i))) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_ne_zero hi₀)⟩
  have hsub :
      (∑ i : V, w.lam1 * infra.initScore i * x i ^ 2) -
          (∑ i : V, ((|w.lam2| / 2) * ∑ j : V, |infra.connStrength i j|) * x i ^ 2) =
        ∑ i : V,
          (w.lam1 * infra.initScore i - (|w.lam2| / 2) * ∑ j : V, |infra.connStrength i j|) *
            x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad_split]
  linarith

/-- Exact completion-of-the-square identity and unique continuous global minimizer of
`totalHamiltonian w infra` whenever `totalQuadMatrix w infra` is positive definite. -/
theorem existsUnique_isMinOn_totalHamiltonian_of_posDef {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm) (hdiag : ∀ i, infra.connStrength i i = 0)
    (hdeg : ∀ i, 0 < infra.graph.degree i)
    (hpd : (totalQuadMatrix w infra).PosDef) :
    ∃! fsStar : V → ℝ,
      IsMinOn (totalHamiltonian w infra) Set.univ fsStar ∧
        2 • (totalQuadMatrix w infra *ᵥ fsStar) + totalLinearVec w infra = 0 := by
  set A := totalQuadMatrix w infra
  set b := totalLinearVec w infra
  set c := totalConst w infra
  have hA_symm : A.IsSymm := totalQuadMatrix_isSymm w hsymm
  have hA_unit : IsUnit A := hpd.isUnit
  have hA_mul_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  let fsStar : V → ℝ := -((1 / 2 : ℝ) • (A⁻¹ *ᵥ b))
  have hstat : 2 • (A *ᵥ fsStar) + b = 0 := by
    dsimp only [fsStar]
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA_mul_inv,
      Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have hExcess : ∀ fs : V → ℝ,
      totalHamiltonian w infra fs - totalHamiltonian w infra fsStar =
        (fs - fsStar) ⬝ᵥ (A *ᵥ (fs - fsStar)) := by
    intro fs
    rw [totalHamiltonian_eq_quadEnergy w hsymm hdiag hdeg fs,
      totalHamiltonian_eq_quadEnergy w hsymm hdiag hdeg fsStar, quadEnergy_eq, quadEnergy_eq]
    have hb_eq : b = -(2 • (A *ᵥ fsStar)) := eq_neg_of_add_eq_zero_right hstat
    have hsymm_dot : ∀ u v : V → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
      intro u v
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm, dotProduct_comm]
    change fs ⬝ᵥ (A *ᵥ fs) + b ⬝ᵥ fs + c - (fsStar ⬝ᵥ (A *ᵥ fsStar) + b ⬝ᵥ fsStar + c) =
      (fs - fsStar) ⬝ᵥ (A *ᵥ (fs - fsStar))
    rw [hb_eq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp only [neg_dotProduct, two_smul, add_dotProduct]
    rw [dotProduct_comm (A *ᵥ fsStar) fs, dotProduct_comm (A *ᵥ fsStar) fsStar]
    have hcross := hsymm_dot fs fsStar
    linarith
  refine ⟨fsStar, ⟨?_, hstat⟩, ?_⟩
  · rw [isMinOn_univ_iff]
    intro fs
    have hdiff := hExcess fs
    by_cases heq : fs = fsStar
    · subst heq; exact le_rfl
    · have hpos : 0 < (fs - fsStar) ⬝ᵥ (A *ᵥ (fs - fsStar)) := by
        simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr heq)
      linarith
  · rintro fs ⟨hmin, _⟩
    by_contra hne
    have hpos : 0 < (fs - fsStar) ⬝ᵥ (A *ᵥ (fs - fsStar)) := by
      simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hle : totalHamiltonian w infra fs ≤ totalHamiltonian w infra fsStar :=
      isMinOn_univ_iff.mp hmin fsStar
    linarith [hExcess fs]

/-- Unboundedness below on `V → ℝ` when `λ₂` dominates `λ₁`: if
`λ₁ ∑ i, IS_i < λ₂ ∑_{i < j} S_{ij}` on a graph without isolated vertices, evaluating
`totalHamiltonian w infra` along uniform rays `t • 1` drives the energy to `-∞`. -/
theorem totalHamiltonian_unboundedBelow_of_large_lam2 {V : Type*} [Fintype V] [LinearOrder V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i)
    (hdom : w.lam1 * (∑ i : V, infra.initScore i) <
      w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)) :
    ∀ M : ℝ, ∃ fs : V → ℝ, totalHamiltonian w infra fs < M := by
  set α : ℝ := w.lam1 * (∑ i : V, infra.initScore i) -
    w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)
  have hα : α < 0 := sub_neg.mpr hdom
  set β : ℝ := -2 * w.lam1 * (∑ i : V, infra.initScore i ^ 2) -
    2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) -
    w.lam5 * (criticalNodeCount infra : ℝ)
  set γ : ℝ := w.lam1 * (∑ i : V, infra.initScore i ^ 3)
  have hconst_eval : ∀ t : ℝ,
      totalHamiltonian w infra (fun _ ↦ t) = α * t ^ 2 + β * t + γ := by
    intro t
    rw [totalHamiltonian_eq, hamiltonianH1_eq, hamiltonianH2_eq, hamiltonianH3_const hdeg,
      hamiltonianH4_eq_linear]
    have h1 :
        (∑ i : V, infra.initScore i * (infra.initScore i - t) ^ 2) =
          (∑ i : V, infra.initScore i) * t ^ 2 -
            2 * (∑ i : V, infra.initScore i ^ 2) * t + ∑ i : V, infra.initScore i ^ 3 := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 :
        (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * t * t else 0) =
          (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) * t ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have h4 :
        (∑ i : V,
          (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * t) =
          2 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) * t := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← totalFlagWeight_eq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have h5 : hamiltonianH5 infra (fun _ ↦ t) = -(criticalNodeCount infra : ℝ) * t := by
      classical
      rw [hamiltonianH5_eq_neg_sum_filter, criticalNodeCount_eq_card_filter, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [h1, h2, h4, h5]
    dsimp only [α, β, γ]
    ring
  intro M
  let t : ℝ := max 1 ((|β| + |γ| + |M| + 1) / (-α))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : (|β| + |γ| + |M| + 1) / (-α) ≤ t := le_max_right _ _
  have hnegα : 0 < -α := neg_pos.mpr hα
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hmain : |β| + |γ| + |M| + 1 ≤ (-α) * t := by
    have h := (div_le_iff₀ hnegα).mp ht2
    linarith
  have hsq : (-α) * t ≤ (-α) * t ^ 2 := by
    have ht_le : t ≤ t ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left ht_le (le_of_lt hnegα)
  have hβ : β * t ≤ |β| * t := mul_le_mul_of_nonneg_right (le_abs_self β) (le_of_lt ht_pos)
  have hγ : γ ≤ |γ| := le_abs_self γ
  have hM : -|M| ≤ M := neg_abs_le M
  refine ⟨fun _ ↦ t, ?_⟩
  rw [hconst_eval t]
  have hquad_big : (|β| + |γ| + |M| + 1) * t ≤ (-α) * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmain (le_of_lt ht_pos)
    linarith
  have hlin_le : |β| * t + |γ| + |M| + 1 ≤ (|β| + |γ| + |M| + 1) * t := by
    have hnonneg : 0 ≤ |γ| + |M| + 1 := by positivity
    nlinarith
  linarith

end Papers.arxiv_2512_18305

end
