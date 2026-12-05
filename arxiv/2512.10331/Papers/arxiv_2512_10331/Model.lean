module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcilio Ferreira dos Santos,
   "Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian
   SIR Model", arXiv:2512.10331, https://arxiv.org/abs/2512.10331. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Curvature-Weighted SIR Network Model (`arXiv:2512.10331`)

Formulation of the curvature-weighted network SIR compartmental model from Sections 2.1, 2.3,
2.5, and 5.1 of Marcílio Ferreira dos Santos, *Curvature-Weighted Contact Networks: Spectral
Reduction and Global Stability in a Markovian SIR Model* (`arXiv:2512.10331`,
`elsarticle-template-num.tex`):

1. **Curvature-weighted and row-stochastic contact matrices**: `weightMatrix`,
   `expWeightMatrix`, `contactMatrix` (`A ⊙ W`), and `normalizedContactMatrix`, together with
   irreducibility and row-stochasticity on connected finite graphs of cardinality at least `2`.
2. **SIR vector fields, invariant region, DFE, and reproduction number**: `sirField`,
   `sirFullField` (with decoupled recovered compartment `r`), `sirInvariantRegion` (`Ω`),
   `diseaseFreeEq` (`E₀ = (1, 0)`), `reproductionNumber` (`R₀ = (β / γ) * perronRoot M`), and
   `IsGloballyAsymptoticallyStableOn`.

## Main declarations

- `Papers.arxiv_2512_10331.weightMatrix`, `Papers.arxiv_2512_10331.expWeightMatrix`,
  `Papers.arxiv_2512_10331.contactMatrix`, `Papers.arxiv_2512_10331.normalizedContactMatrix`:
  edge weight and contact matrix constructions with `contactMatrix_isIrreducible`,
  `normalizedContactMatrix_mem_rowStochastic`, and `normalizedContactMatrix_isIrreducible`.
- `Papers.arxiv_2512_10331.sirField`, `Papers.arxiv_2512_10331.sirFullField`,
  `Papers.arxiv_2512_10331.sirInvariantRegion`, `Papers.arxiv_2512_10331.diseaseFreeEq`,
  `Papers.arxiv_2512_10331.reproductionNumber`,
  `Papers.arxiv_2512_10331.IsGloballyAsymptoticallyStableOn`.

## Source correspondence

- Section 2.1 (`lines 260–299`): `weightMatrix`, `expWeightMatrix`, `contactMatrix`,
  `normalizedContactMatrix`.
- Section 2.3 & Section 5.1 (`lines 364–384`, `1005–1011`): `sirField`, `sirFullField`,
  `hasDerivAt_sirFullField_iff`.
- Section 2.4 (`lines 388–393`): `sirInvariantRegion`.
- Section 2.5 (`lines 405–423`): `diseaseFreeEq`, `reproductionNumber`.
-/

public section

open Filter Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_10331

/-! ### 1. Curvature Weight Matrices and Contact Matrices -/

section ContactMatrices

/-- Curvature-modulated weight matrix `W i j = f (κ i j)` from edge curvatures `κ` and link
function `f`. -/
def weightMatrix {V : Type*} (f : ℝ → ℝ) (κ : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ f (κ i j)

/-- Definitional formula for `weightMatrix`. -/
theorem weightMatrix_def {V : Type*} (f : ℝ → ℝ) (κ : V → V → ℝ) :
    weightMatrix f κ = Matrix.of fun i j ↦ f (κ i j) := by
  unfold weightMatrix; rfl

/-- Entrywise evaluation of `weightMatrix`. -/
@[simp, grind =]
theorem weightMatrix_apply {V : Type*} (f : ℝ → ℝ) (κ : V → V → ℝ) (i j : V) :
    weightMatrix f κ i j = f (κ i j) := by
  unfold weightMatrix; rfl

/-- Canonical exponential curvature weight matrix `W i j = exp (-κ i j)`. -/
noncomputable def expWeightMatrix {V : Type*} (κ : V → V → ℝ) : Matrix V V ℝ :=
  weightMatrix (fun x ↦ Real.exp (-x)) κ

/-- Definitional formula for `expWeightMatrix`. -/
theorem expWeightMatrix_def {V : Type*} (κ : V → V → ℝ) :
    expWeightMatrix κ = weightMatrix (fun x ↦ Real.exp (-x)) κ := by
  unfold expWeightMatrix; rfl

/-- Entrywise evaluation of `expWeightMatrix`. -/
@[simp, grind =]
theorem expWeightMatrix_apply {V : Type*} (κ : V → V → ℝ) (i j : V) :
    expWeightMatrix κ i j = Real.exp (-κ i j) := by
  unfold expWeightMatrix weightMatrix; rfl

/-- Every entry of `expWeightMatrix κ` is strictly positive. -/
theorem expWeightMatrix_pos {V : Type*} (κ : V → V → ℝ) (i j : V) :
    0 < expWeightMatrix κ i j := by
  rw [expWeightMatrix_apply]; exact Real.exp_pos _

/-- Effective contact matrix `M = A ⊙ W`, the Hadamard product of the adjacency matrix of `G` and
the weight matrix `W`. -/
def contactMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℝ) : Matrix V V ℝ :=
  G.adjMatrix ℝ ⊙ W

/-- Definitional formula for `contactMatrix`. -/
theorem contactMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℝ) :
    contactMatrix G W = G.adjMatrix ℝ ⊙ W := by
  unfold contactMatrix; rfl

/-- Entrywise evaluation of `contactMatrix`. -/
@[simp, grind =]
theorem contactMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℝ) (i j : V) :
    contactMatrix G W i j = (if G.Adj i j then 1 else 0) * W i j := by
  simp [contactMatrix_def, Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply]

/-- On an edge `G.Adj i j`, `contactMatrix G W i j = W i j`. -/
theorem contactMatrix_apply_of_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (W : Matrix V V ℝ) {i j : V} (hij : G.Adj i j) :
    contactMatrix G W i j = W i j := by
  simp [hij]

/-- Off edges (`¬ G.Adj i j`), `contactMatrix G W i j = 0`. -/
theorem contactMatrix_apply_of_not_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (W : Matrix V V ℝ) {i j : V} (hij : ¬ G.Adj i j) :
    contactMatrix G W i j = 0 := by
  simp [hij]

/-- If `W` is nonnegative on edges of `G`, then `contactMatrix G W` is entrywise nonnegative. -/
theorem contactMatrix_nonneg {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW : ∀ i j, G.Adj i j → 0 ≤ W i j) (i j : V) :
    0 ≤ contactMatrix G W i j := by
  by_cases hij : G.Adj i j
  · simpa [hij] using hW i j hij
  · simp [hij]

/-- On a connected finite graph with at least two vertices, if `W` is strictly positive on every
edge, then `contactMatrix G W` is irreducible. -/
theorem contactMatrix_isIrreducible {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {W : Matrix V V ℝ}
    (hW : ∀ i j, G.Adj i j → 0 < W i j) :
    (contactMatrix G W).IsIrreducible := by
  have hirrA : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  have hnn : ∀ i j, 0 ≤ contactMatrix G W i j :=
    contactMatrix_nonneg fun i j hij ↦ (hW i j hij).le
  rw [Matrix.isIrreducible_iff_forall_transGen hnn]
  have hA_trans := (Matrix.isIrreducible_iff_forall_transGen hirrA.nonneg).mp hirrA
  intro i j
  refine Relation.TransGen.mono (fun a b hab ↦ ?_) i j (hA_trans i j)
  rw [Matrix.supportDigraph_adj] at hab ⊢
  have hadj : G.Adj a b := by
    by_contra hnot
    simp [SimpleGraph.adjMatrix_apply, hnot] at hab
  simpa [hadj] using hW a b hadj

/-- Row-stochastic normalized curvature-weighted contact matrix `M_{ij} = (A_{ij} W_{ij}) /
∑_k A_{ik} W_{ik}`. -/
noncomputable def normalizedContactMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (G.adjMatrix ℝ i j * W i j) / ∑ k, G.adjMatrix ℝ i k * W i k

/-- Definitional formula for `normalizedContactMatrix`. -/
theorem normalizedContactMatrix_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℝ) :
    normalizedContactMatrix G W = Matrix.of fun i j ↦
      (G.adjMatrix ℝ i j * W i j) / ∑ k, G.adjMatrix ℝ i k * W i k := by
  unfold normalizedContactMatrix; rfl

/-- Entrywise evaluation of `normalizedContactMatrix`. -/
@[simp, grind =]
theorem normalizedContactMatrix_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℝ) (i j : V) :
    normalizedContactMatrix G W i j =
      (G.adjMatrix ℝ i j * W i j) / ∑ k, G.adjMatrix ℝ i k * W i k := by
  unfold normalizedContactMatrix; rfl

private lemma contactRowSum_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {W : Matrix V V ℝ}
    (hW : ∀ i j, G.Adj i j → 0 < W i j) (i : V) :
    0 < ∑ k : V, G.adjMatrix ℝ i k * W i k := by
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨w⟩ := hG i j
  cases w with
  | nil => exact absurd rfl hij
  | @cons _ k _ hadj _ =>
    refine Finset.sum_pos' (fun m _ ↦ ?_)
      ⟨k, Finset.mem_univ k, by simpa [hadj] using hW i k hadj⟩
    by_cases him : G.Adj i m
    · simpa [him] using (hW i m him).le
    · simp [him]

/-- On a connected finite graph with at least two vertices and strictly positive edge weights,
`normalizedContactMatrix G W` belongs to `Matrix.rowStochastic ℝ V`. -/
theorem normalizedContactMatrix_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {W : Matrix V V ℝ} (hW : ∀ i j, G.Adj i j → 0 < W i j) :
    normalizedContactMatrix G W ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hrow : 0 < ∑ k : V, G.adjMatrix ℝ i k * W i k := contactRowSum_pos_of_connected hG hW i
    by_cases hij : G.Adj i j
    · exact div_nonneg (by simpa [hij] using (hW i j hij).le) hrow.le
    · simp [hij]
  · have hrow : 0 < ∑ k : V, G.adjMatrix ℝ i k * W i k := contactRowSum_pos_of_connected hG hW i
    simp only [normalizedContactMatrix_apply, ← Finset.sum_div]
    exact div_self hrow.ne'

/-- On a connected finite graph with at least two vertices and strictly positive edge weights,
`normalizedContactMatrix G W` is irreducible. -/
theorem normalizedContactMatrix_isIrreducible {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {W : Matrix V V ℝ}
    (hW : ∀ i j, G.Adj i j → 0 < W i j) :
    (normalizedContactMatrix G W).IsIrreducible := by
  have hirrA : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  have hnn : ∀ i j, 0 ≤ normalizedContactMatrix G W i j := fun i j ↦ by
    have hrow : 0 < ∑ k : V, G.adjMatrix ℝ i k * W i k := contactRowSum_pos_of_connected hG hW i
    by_cases hij : G.Adj i j
    · exact div_nonneg (by simpa [hij] using (hW i j hij).le) hrow.le
    · simp [hij]
  rw [Matrix.isIrreducible_iff_forall_transGen hnn]
  have hA_trans := (Matrix.isIrreducible_iff_forall_transGen hirrA.nonneg).mp hirrA
  intro i j
  refine Relation.TransGen.mono (fun a b hab ↦ ?_) i j (hA_trans i j)
  rw [Matrix.supportDigraph_adj] at hab ⊢
  have hadj : G.Adj a b := by
    by_contra hnot
    simp [SimpleGraph.adjMatrix_apply, hnot] at hab
  have hrow : 0 < ∑ k : V, G.adjMatrix ℝ a k * W a k := contactRowSum_pos_of_connected hG hW a
  rw [normalizedContactMatrix_apply]
  exact div_pos (by simpa [hadj] using hW a b hadj) hrow

end ContactMatrices

/-! ### 2. Network SIR Vector Field, Invariant Region, DFE, and `R₀` -/

section ModelDefs

variable {ι : Type*} [Fintype ι]

/-- Vector field of the network SIR ODE system `\eqref{eq:model}`:
`s_i' = u (1 - s_i) - β s_i (M y)_i` and `y_i' = β s_i (M y)_i - γ y_i`. -/
def sirField (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ u * (1 - p.1 i) - β * p.1 i * (M *ᵥ p.2) i,
   fun i ↦ β * p.1 i * (M *ᵥ p.2) i - γ * p.2 i)

/-- Definitional formula for `sirField`. -/
theorem sirField_def (M : Matrix ι ι ℝ) (β γ u : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    sirField M β γ u p =
      (fun i ↦ u * (1 - p.1 i) - β * p.1 i * (M *ᵥ p.2) i,
       fun i ↦ β * p.1 i * (M *ᵥ p.2) i - γ * p.2 i) := by
  unfold sirField; rfl

/-- First-component (susceptible) evaluation of `sirField`. -/
@[simp, grind =]
theorem sirField_fst_apply (M : Matrix ι ι ℝ) (β γ u : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (sirField M β γ u p).1 i = u * (1 - p.1 i) - β * p.1 i * (M *ᵥ p.2) i := by
  unfold sirField; rfl

/-- Second-component (infected) evaluation of `sirField`. -/
@[simp, grind =]
theorem sirField_snd_apply (M : Matrix ι ι ℝ) (β γ u : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (sirField M β γ u p).2 i = β * p.1 i * (M *ᵥ p.2) i - γ * p.2 i := by
  unfold sirField; rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `sirField` on `(ι → ℝ) × (ι → ℝ)`. -/
theorem sirField_contDiff (M : Matrix ι ι ℝ) (β γ u : ℝ) :
    ContDiff ℝ ⊤ (sirField M β γ u) := by
  unfold sirField
  have hMy (i : ι) : ContDiff ℝ ⊤ (fun p : (ι → ℝ) × (ι → ℝ) ↦ (M *ᵥ p.2) i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp contDiff_snd)
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun i ↦ ?_)
  · exact (contDiff_const.mul (contDiff_const.sub
      ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_fst))).sub
      ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_fst)).mul (hMy i))
  · exact ((contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_fst)).mul (hMy i)).sub
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_snd))

/-- Continuity of `sirField` on `(ι → ℝ) × (ι → ℝ)`. -/
theorem sirField_continuous (M : Matrix ι ι ℝ) (β γ u : ℝ) :
    Continuous (sirField M β γ u) :=
  (sirField_contDiff M β γ u).continuous

/-- Full three-compartment SIR vector field `(s, y, r)` including `r_i' = γ y_i - u r_i`
from Section 5.1. -/
def sirFullField (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  ((sirField M β γ u (q.1, q.2.1)).1,
   (sirField M β γ u (q.1, q.2.1)).2,
   fun i ↦ γ * q.2.1 i - u * q.2.2 i)

/-- Definitional formula for `sirFullField`. -/
theorem sirFullField_def (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    sirFullField M β γ u q =
      ((sirField M β γ u (q.1, q.2.1)).1,
       (sirField M β γ u (q.1, q.2.1)).2,
       fun i ↦ γ * q.2.1 i - u * q.2.2 i) := by
  unfold sirFullField; rfl

/-- First-component evaluation of `sirFullField`. -/
@[simp, grind =]
theorem sirFullField_fst (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    (sirFullField M β γ u q).1 = (sirField M β γ u (q.1, q.2.1)).1 := by
  unfold sirFullField; rfl

/-- Second-component evaluation of `sirFullField`. -/
@[simp, grind =]
theorem sirFullField_snd_fst (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    (sirFullField M β γ u q).2.1 = (sirField M β γ u (q.1, q.2.1)).2 := by
  unfold sirFullField; rfl

/-- Third-component (recovered) evaluation of `sirFullField`. -/
@[simp, grind =]
theorem sirFullField_snd_snd (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (sirFullField M β γ u q).2.2 i = γ * q.2.1 i - u * q.2.2 i := by
  unfold sirFullField; rfl

/-- Decoupling equivalence for the full SIR system: `(s, y, r)` solves `sirFullField` at `t`
iff `(s, y)` solves `sirField` at `t` and `r_i' = γ y_i - u r_i` for every `i`. -/
theorem hasDerivAt_sirFullField_iff {M : Matrix ι ι ℝ} {β γ u : ℝ}
    {s y r : ℝ → ι → ℝ} {t : ℝ} :
    HasDerivAt (fun τ ↦ (s τ, y τ, r τ)) (sirFullField M β γ u (s t, y t, r t)) t ↔
      HasDerivAt (fun τ ↦ (s τ, y τ)) (sirField M β γ u (s t, y t)) t ∧
        ∀ i, HasDerivAt (fun τ ↦ r τ i) (γ * y t i - u * r t i) t := by
  constructor
  · intro h
    have hs : HasDerivAt s (sirField M β γ u (s t, y t)).1 t :=
      (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t h
    have hyr : HasDerivAt (fun τ ↦ (y τ, r τ))
        ((sirField M β γ u (s t, y t)).2, fun i ↦ γ * y t i - u * r t i) t :=
      (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t h
    have hy : HasDerivAt y (sirField M β γ u (s t, y t)).2 t :=
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t hyr
    have hr : HasDerivAt r (fun i ↦ γ * y t i - u * r t i) t :=
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t hyr
    exact ⟨hs.prodMk hy, fun i ↦ (hasDerivAt_pi.mp hr) i⟩
  · rintro ⟨hsy, hr⟩
    have hs : HasDerivAt s (sirField M β γ u (s t, y t)).1 t :=
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t hsy
    have hy : HasDerivAt y (sirField M β γ u (s t, y t)).2 t :=
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t hsy
    exact hs.prodMk (hy.prodMk (hasDerivAt_pi.mpr hr))

end ModelDefs

section RegionDefs

/-- The epidemiological state region `Ω = {(s, y) ∈ [0, 1]^n × [0, 1]^n : s_i + y_i ≤ 1}`. -/
def sirInvariantRegion (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | ∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2 i ∧ p.1 i + p.2 i ≤ 1}

/-- Definitional formula for `sirInvariantRegion`. -/
theorem sirInvariantRegion_def (ι : Type*) :
    sirInvariantRegion ι = {p : (ι → ℝ) × (ι → ℝ) |
      ∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2 i ∧ p.1 i + p.2 i ≤ 1} := by
  unfold sirInvariantRegion; rfl

/-- Coordinatewise membership characterization for `sirInvariantRegion`. -/
@[simp, grind =]
theorem mem_sirInvariantRegion_iff {ι : Type*} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ sirInvariantRegion ι ↔ ∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2 i ∧ p.1 i + p.2 i ≤ 1 := by
  unfold sirInvariantRegion; rfl

/-- Every point of `sirInvariantRegion ι` satisfies `p.1 i ≤ 1` for all `i`. -/
theorem le_one_of_mem_sirInvariantRegion_fst {ι : Type*} {p : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ sirInvariantRegion ι) (i : ι) : p.1 i ≤ 1 := by
  rw [mem_sirInvariantRegion_iff] at hp
  linarith [(hp i).2.1, (hp i).2.2]

/-- Every point of `sirInvariantRegion ι` satisfies `p.2 i ≤ 1` for all `i`. -/
theorem le_one_of_mem_sirInvariantRegion_snd {ι : Type*} {p : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ sirInvariantRegion ι) (i : ι) : p.2 i ≤ 1 := by
  rw [mem_sirInvariantRegion_iff] at hp
  linarith [(hp i).1, (hp i).2.2]

/-- `sirInvariantRegion ι` is convex. -/
theorem convex_sirInvariantRegion (ι : Type*) : Convex ℝ (sirInvariantRegion ι) := by
  intro p hp q hq a b ha hb hab
  rw [mem_sirInvariantRegion_iff] at hp hq ⊢
  intro i
  refine ⟨add_nonneg (mul_nonneg ha (hp i).1) (mul_nonneg hb (hq i).1),
    add_nonneg (mul_nonneg ha (hp i).2.1) (mul_nonneg hb (hq i).2.1), ?_⟩
  have ha1 : a * (p.1 i + p.2 i) ≤ a * 1 := mul_le_mul_of_nonneg_left (hp i).2.2 ha
  have hb1 : b * (q.1 i + q.2 i) ≤ b * 1 := mul_le_mul_of_nonneg_left (hq i).2.2 hb
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linarith

/-- `sirInvariantRegion ι` is closed in `(ι → ℝ) × (ι → ℝ)`. -/
theorem isClosed_sirInvariantRegion (ι : Type*) : IsClosed (sirInvariantRegion ι) := by
  have heq : sirInvariantRegion ι = ⋂ i : ι,
      (((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i) ⁻¹' Ici 0) ∩
       ((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 i) ⁻¹' Ici 0) ∩
       ((fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i + p.2 i) ⁻¹' Iic 1)) := by
    ext p
    simp [mem_sirInvariantRegion_iff, and_assoc]
  rw [heq]
  refine isClosed_iInter fun i ↦ ((isClosed_Ici.preimage ?_).inter (isClosed_Ici.preimage ?_)).inter
    (isClosed_Iic.preimage ?_)
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd
  · exact ((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd)

/-- `sirInvariantRegion ι` is compact when `ι` is finite. -/
theorem isCompact_sirInvariantRegion (ι : Type*) [Finite ι] :
    IsCompact (sirInvariantRegion ι) := by
  have _ := Fintype.ofFinite ι
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_sirInvariantRegion ι) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [mem_sirInvariantRegion_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Real.norm_of_nonneg (hp i).1]
    exact le_one_of_mem_sirInvariantRegion_fst hp i
  · rw [Real.norm_of_nonneg (hp i).2.1]
    exact le_one_of_mem_sirInvariantRegion_snd hp i

/-- The disease-free equilibrium `E₀ = (1, 0)`. -/
def diseaseFreeEq (ι : Type*) : (ι → ℝ) × (ι → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)

/-- Definitional formula for `diseaseFreeEq`. -/
theorem diseaseFreeEq_def (ι : Type*) :
    diseaseFreeEq ι = ((fun _ ↦ 1 : ι → ℝ), (fun _ ↦ 0 : ι → ℝ)) := by
  unfold diseaseFreeEq; rfl

/-- First component of `diseaseFreeEq`. -/
@[simp, grind =]
theorem diseaseFreeEq_fst (ι : Type*) (i : ι) : (diseaseFreeEq ι).1 i = 1 := by
  unfold diseaseFreeEq; rfl

/-- Second component of `diseaseFreeEq`. -/
@[simp, grind =]
theorem diseaseFreeEq_snd (ι : Type*) (i : ι) : (diseaseFreeEq ι).2 i = 0 := by
  unfold diseaseFreeEq; rfl

/-- The disease-free equilibrium lies in `sirInvariantRegion ι`. -/
theorem diseaseFreeEq_mem_sirInvariantRegion (ι : Type*) :
    diseaseFreeEq ι ∈ sirInvariantRegion ι := by
  rw [mem_sirInvariantRegion_iff]
  intro i
  norm_num

end RegionDefs

section EquilibriumAndR0

variable {ι : Type*} [Fintype ι]

/-- The disease-free equilibrium `E₀ = (1, 0)` is an equilibrium of `sirField M β γ u`. -/
theorem sirField_diseaseFreeEq (M : Matrix ι ι ℝ) (β γ u : ℝ) :
    sirField M β γ u (diseaseFreeEq ι) = 0 := by
  ext i
  · simp [sirField_fst_apply, Matrix.mulVec, dotProduct]
  · simp [sirField_snd_apply, Matrix.mulVec, dotProduct]

/-- Curvature-weighted basic reproduction number `R₀ = (β / γ) * λ_max(M)`. -/
noncomputable def reproductionNumber (M : Matrix ι ι ℝ) (β γ : ℝ) : ℝ :=
  (β / γ) * Matrix.perronRoot M

/-- Definitional formula for `reproductionNumber`. -/
theorem reproductionNumber_def (M : Matrix ι ι ℝ) (β γ : ℝ) :
    reproductionNumber M β γ = (β / γ) * Matrix.perronRoot M := by
  unfold reproductionNumber; rfl

/-- Nonnegativity of `reproductionNumber` when `0 ≤ β` and `0 ≤ γ`. -/
theorem reproductionNumber_nonneg (M : Matrix ι ι ℝ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    0 ≤ reproductionNumber M β γ := by
  rw [reproductionNumber_def]
  exact mul_nonneg (div_nonneg hβ hγ) (Matrix.perronRoot_nonneg M)

/-- Strict positivity of `reproductionNumber` when `[Nonempty ι]`, `M` is irreducible,
`0 < β`, and `0 < γ`. -/
theorem reproductionNumber_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 < reproductionNumber M β γ := by
  rw [reproductionNumber_def]
  exact mul_pos (div_pos hβ hγ) (Matrix.perronRoot_pos_of_isIrreducible hM)

end EquilibriumAndR0

section StabilityDef

/-- Global asymptotic stability of an equilibrium `eqPt ∈ S` within a subset `S ⊆ E` for an
autonomous ODE `x' = v x`: Lyapunov stability in `S` together with global attractivity of all global
forward solutions remaining in `S`. -/
def IsGloballyAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (S : Set E) (eqPt : E) : Prop :=
  eqPt ∈ S ∧
  v eqPt = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ S, dist x₀ eqPt < δ →
    ∀ sol : ℝ → E, sol 0 = x₀ →
      (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (v (sol t)) t) →
      ∀ t ∈ Ici (0 : ℝ), dist (sol t) eqPt < ε) ∧
  (∀ x₀ ∈ S, ∀ sol : ℝ → E, sol 0 = x₀ →
    (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (v (sol t)) t) →
    Tendsto sol atTop (𝓝 eqPt))

/-- Definitional unfolding of `IsGloballyAsymptoticallyStableOn`. -/
theorem isGloballyAsymptoticallyStableOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (S : Set E) (eqPt : E) :
    IsGloballyAsymptoticallyStableOn v S eqPt =
      (eqPt ∈ S ∧
       v eqPt = 0 ∧
       (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ S, dist x₀ eqPt < δ →
         ∀ sol : ℝ → E, sol 0 = x₀ →
           (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (v (sol t)) t) →
           ∀ t ∈ Ici (0 : ℝ), dist (sol t) eqPt < ε) ∧
       (∀ x₀ ∈ S, ∀ sol : ℝ → E, sol 0 = x₀ →
         (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (v (sol t)) t) →
         Tendsto sol atTop (𝓝 eqPt))) := by
  unfold IsGloballyAsymptoticallyStableOn; rfl

/-- Characterization of `IsGloballyAsymptoticallyStableOn`. -/
@[simp, grind =]
theorem isGloballyAsymptoticallyStableOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (S : Set E) (eqPt : E) :
    IsGloballyAsymptoticallyStableOn v S eqPt ↔
      eqPt ∈ S ∧
      v eqPt = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ S, dist x₀ eqPt < δ →
        ∀ sol : ℝ → E, sol 0 = x₀ →
          (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (v (sol t)) t) →
          ∀ t ∈ Ici (0 : ℝ), dist (sol t) eqPt < ε) ∧
      (∀ x₀ ∈ S, ∀ sol : ℝ → E, sol 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (v (sol t)) t) →
        Tendsto sol atTop (𝓝 eqPt)) := by
  unfold IsGloballyAsymptoticallyStableOn; rfl

end StabilityDef

section SanityCheck

/-- Non-vacuity check: on `K₂` (`Fin 2`) with zero edge curvatures `κ = 0`, the exponential
contact matrix `M` is irreducible, its row-stochastic normalization is irreducible and
row-stochastic, `E₀ ∈ Ω`, and `0 < R₀` when `β = 2, γ = 1`. -/
theorem exists_connected_curvature_network_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let κ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := contactMatrix G (expWeightMatrix κ)
    M.IsIrreducible ∧
    normalizedContactMatrix G (expWeightMatrix κ) ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
    (normalizedContactMatrix G (expWeightMatrix κ)).IsIrreducible ∧
    diseaseFreeEq (Fin 2) ∈ sirInvariantRegion (Fin 2) ∧
    0 < reproductionNumber M 2 1 := by
  intro G κ M
  have hG : G.Connected := SimpleGraph.connected_top
  have hW : ∀ i j, G.Adj i j → 0 < expWeightMatrix κ i j := fun i j _ ↦ expWeightMatrix_pos κ i j
  have hM : M.IsIrreducible := contactMatrix_isIrreducible hG hW
  exact ⟨hM, normalizedContactMatrix_mem_rowStochastic hG hW,
    normalizedContactMatrix_isIrreducible hG hW, diseaseFreeEq_mem_sirInvariantRegion (Fin 2),
    reproductionNumber_pos hM zero_lt_two zero_lt_one⟩

end SanityCheck

end Papers.arxiv_2512_10331
