module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ListTotalColoring
public import PaperLib.Combinatorics.SimpleGraph.SemitotalGraph
public import PaperLib.Combinatorics.TopologicalIndex.AtomBondSum
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SimpleGraph.NormalFactorGraph.Basic

/-!
# ABS Topological Index, ABS Matrix, ABS Energy, and Semitotal Graph Constructions

Canonical-carrier definitions and foundational spectral/degree identities for
`arXiv:2509.02155v1` (*On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some
Graphs*, by Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and A. N. Bhavale), reusing
upstream `PaperLib` declarations (`SimpleGraph.absWeight`, `SimpleGraph.absIndex`,
`SimpleGraph.edgeDegreeSum`, `SimpleGraph.subdivisionGraph`, `SimpleGraph.semitotalPointGraph`,
and `SimpleGraph.semitotalLineGraph`).

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`):
- Section 1: `harmonicWeight`, `harmonicIndex`, `absWeight`, `absIndex`, `absMatrix`,
  `absEigenvalues`, `absEnergy`.
- Section 2: `adjCharpoly`, `absCharpoly`, `SimpleGraph.subdivisionGraph` (`S(G)`),
  `semitotalPointGraph` (`T_1(G)`), `semitotalLineGraph` (`T_2(G)`), and their vertex degrees.
-/

public section

open scoped Matrix Polynomial Finset Sym2

namespace Papers.arxiv_2509_02155

open SimpleGraph

/-! ### 1. ABS and Harmonic Weights and Topological Indices -/

section WeightsAndIndices

/-- The atom--bond sum-connectivity ($ABS$) degree weight
$\phi_{ABS}(x, y) = \sqrt{\frac{x + y - 2}{x + y}}$ (`SimpleGraph.absWeight`). -/
noncomputable abbrev absWeight : ℝ → ℝ → ℝ := SimpleGraph.absWeight

theorem absWeight_def (x y : ℝ) : absWeight x y = Real.sqrt ((x + y - 2) / (x + y)) :=
  SimpleGraph.absWeight_def x y

theorem absWeight_comm (x y : ℝ) : absWeight x y = absWeight y x :=
  SimpleGraph.absWeight_comm x y

theorem absWeight_self (d : ℝ) : absWeight d d = Real.sqrt ((d - 1) / d) := by
  rw [absWeight_def]; congr 1
  by_cases hd : d = 0
  · subst hd; simp
  · field_simp [hd]; ring

theorem absWeight_nonneg (x y : ℝ) : 0 ≤ absWeight x y :=
  SimpleGraph.absWeight_nonneg x y

theorem absWeight_pos {x y : ℝ} (h : 2 < x + y) : 0 < absWeight x y :=
  SimpleGraph.absWeight_pos h

theorem absWeight_eq_sqrt_one_sub {x y : ℝ} (h : x + y ≠ 0) :
    absWeight x y = Real.sqrt (1 - 2 / (x + y)) :=
  SimpleGraph.absWeight_eq_sqrt_one_sub h

theorem absWeight_sq_of_two_le {x y : ℝ} (h : 2 ≤ x + y) :
    absWeight x y ^ 2 = 1 - 2 / (x + y) := by
  have hsum_pos : 0 < x + y := by linarith
  rw [absWeight_def, Real.sq_sqrt (div_nonneg (by linarith) hsum_pos.le)]
  field_simp [hsum_pos.ne']

/-- The harmonic degree weight $\phi_H(x, y) = \frac{2}{x + y}$. -/
noncomputable def harmonicWeight (x y : ℝ) : ℝ := 2 / (x + y)

theorem harmonicWeight_def (x y : ℝ) : harmonicWeight x y = 2 / (x + y) := by rfl

theorem harmonicWeight_comm (x y : ℝ) : harmonicWeight x y = harmonicWeight y x := by
  rw [harmonicWeight_def, harmonicWeight_def, add_comm]

@[simp]
theorem harmonicWeight_self (d : ℝ) : harmonicWeight d d = 1 / d := by
  rw [harmonicWeight_def]
  by_cases hd : d = 0
  · subst hd; simp
  · field_simp [hd]; ring

theorem harmonicWeight_nonneg {x y : ℝ} (h : 0 ≤ x + y) : 0 ≤ harmonicWeight x y :=
  div_nonneg zero_le_two h

theorem harmonicWeight_pos {x y : ℝ} (h : 0 < x + y) : 0 < harmonicWeight x y :=
  div_pos zero_lt_two h

section GraphIndices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **atom--bond sum-connectivity ($ABS$) index** (`SimpleGraph.absIndex`). -/
noncomputable abbrev absIndex : ℝ := G.absIndex

theorem absIndex_def :
    absIndex G = G.edgeDegreeSum (fun x y ↦ absWeight x y) (fun _ _ ↦ absWeight_comm _ _) :=
  G.absIndex_def

theorem absIndex_eq_edgeDegreeSum_sqrt_one_sub :
    absIndex G =
      G.edgeDegreeSum (fun x y ↦ Real.sqrt (1 - 2 / ((x : ℝ) + (y : ℝ))))
        (fun _ _ ↦ by rw [add_comm]) := by
  rw [absIndex_def]
  refine G.edgeDegreeSum_congr _ _ fun u v huv ↦ absWeight_eq_sqrt_one_sub ?_
  have hu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  positivity

/-- The **harmonic index** $H(G) = \sum_{uv \in E(G)} \frac{2}{d_u + d_v}$. -/
noncomputable def harmonicIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ harmonicWeight x y) (fun _ _ ↦ harmonicWeight_comm _ _)

theorem harmonicIndex_def :
    harmonicIndex G =
      G.edgeDegreeSum (fun x y ↦ harmonicWeight x y) (fun _ _ ↦ harmonicWeight_comm _ _) := by
  rfl

theorem absIndex_bot : absIndex (⊥ : SimpleGraph V) = 0 := SimpleGraph.absIndex_bot

theorem harmonicIndex_bot : harmonicIndex (⊥ : SimpleGraph V) = 0 := edgeDegreeSum_bot _ _

theorem absIndex_eq_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    absIndex G = (#G.edgeFinset : ℝ) * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [absIndex, hreg.absIndex_eq, SimpleGraph.absWeight_def]
  congr 2; field_simp [hd_ne]; ring

theorem harmonicIndex_eq_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    harmonicIndex G = (#G.edgeFinset : ℝ) / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [harmonicIndex_def, hreg.edgeDegreeSum_eq, harmonicWeight_def]
  field_simp [hd_ne]; ring

end GraphIndices

end WeightsAndIndices

/-! ### 2. ABS Matrix, Characteristic Polynomial, Eigenvalues, and Energy -/

section AbsSpectral

section BasicMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **$ABS$ matrix** $\tilde{A}(G)$ of a finite simple graph `G`. -/
noncomputable def absMatrix : Matrix V V ℝ := G.weightedAdjMatrix absWeight

theorem absMatrix_def : absMatrix G = G.weightedAdjMatrix absWeight := by rfl

@[simp]
theorem absMatrix_apply (u v : V) :
    absMatrix G u v = if G.Adj u v then absWeight (G.degree u) (G.degree v) else 0 := by rfl

theorem absMatrix_nonneg (u v : V) : 0 ≤ absMatrix G u v := by
  rw [absMatrix_apply]; split_ifs
  · exact absWeight_nonneg _ _
  · exact le_rfl

theorem isSymm_absMatrix : (absMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix absWeight absWeight_comm

theorem isHermitian_absMatrix : (absMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix absWeight absWeight_comm

@[simp]
theorem trace_absMatrix : (absMatrix G).trace = 0 := G.trace_weightedAdjMatrix absWeight

end BasicMatrix

section PolyAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **$ABS$ characteristic polynomial** $\phi(G : \mu) = \det(\mu I - \tilde{A}(G))$. -/
noncomputable def absCharpoly : ℝ[X] := (absMatrix G).charpoly

theorem absCharpoly_def : absCharpoly G = (absMatrix G).charpoly := by rfl

/-- The **adjacency characteristic polynomial** $\psi(G : \mu) = \det(\mu I - A(G))$. -/
noncomputable def adjCharpoly : ℝ[X] := (G.adjMatrix ℝ).charpoly

theorem adjCharpoly_def : adjCharpoly G = (G.adjMatrix ℝ).charpoly := by rfl

/-- The ordered real **$ABS$ eigenvalues** $\mu_1 \ge \dots \ge \mu_n$ of `G`. -/
noncomputable def absEigenvalues : Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues absWeight absWeight_comm

theorem absEigenvalues_def :
    absEigenvalues G = G.weightedAdjEigenvalues absWeight absWeight_comm := by rfl

/-- The **$ABS$ energy** $E_{ABS}(G) = \sum_{i=1}^n |\mu_i|$ of `G`. -/
noncomputable def absEnergy : ℝ := G.degreeWeightedEnergy absWeight

theorem absEnergy_def : absEnergy G = G.degreeWeightedEnergy absWeight := by rfl

theorem sum_absEigenvalues_eq_zero : ∑ i : Fin (Fintype.card V), absEigenvalues G i = 0 :=
  G.sum_weightedAdjEigenvalues_eq_zero absWeight absWeight_comm

theorem absEnergy_nonneg : 0 ≤ absEnergy G := G.degreeWeightedEnergy_nonneg absWeight

theorem absEnergy_eq_sum_absEigenvalues :
    absEnergy G = ∑ i : Fin (Fintype.card V), |absEigenvalues G i| :=
  G.weightedEnergy_eq_sum_weightedAdjEigenvalues absWeight absWeight_comm

end PolyAndEnergy

section IsoAndRegular

theorem Iso.absCharpoly_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : absCharpoly G = absCharpoly H :=
  e.charpoly_weightedAdjMatrix_eq absWeight

theorem Iso.absEnergy_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : absEnergy G = absEnergy H :=
  e.weightedEnergy_eq absWeight

private lemma absWeight_nat_self_eq_sqrt_div {r : ℕ} (hr : 1 ≤ r) :
    absWeight (r : ℝ) (r : ℝ) = Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv : ((r : ℝ) - 1) / (r : ℝ) = ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ) ^ 2 := by
    field_simp [hr_pos.ne']
  rw [absWeight_self, hdiv, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hr_pos.le]

theorem absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    absMatrix G = (Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ)) • G.adjMatrix ℝ := by
  rw [absMatrix_def, G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree absWeight hreg,
    absWeight_nat_self_eq_sqrt_div hr]

theorem absEnergy_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    absEnergy G = (Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ)) * G.energy := by
  rw [absEnergy_def, G.weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree absWeight hreg,
    absWeight_nat_self_eq_sqrt_div hr, abs_of_nonneg (by positivity)]

end IsoAndRegular

end AbsSpectral

/-! ### 3. Subdivision, Semitotal Point, and Semitotal Line Graphs -/

section SubdivisionAndSemitotal

theorem degree_subdivisionGraph_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.subdivisionGraph.Adj] (u : V) :
    G.subdivisionGraph.degree (.inl u) = G.degree u := by
  classical
  convert SimpleGraph.degree_subdivisionGraph_inl G u

theorem degree_subdivisionGraph_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.subdivisionGraph.Adj] (e : G.edgeSet) :
    G.subdivisionGraph.degree (.inr e) = 2 := by
  classical
  convert SimpleGraph.degree_subdivisionGraph_inr G e

theorem card_edgeFinset_subdivisionGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.subdivisionGraph.Adj] :
    #G.subdivisionGraph.edgeFinset = 2 * #G.edgeFinset := by
  have hsub := G.subdivisionGraph.sum_degrees_eq_twice_card_edges
  have horig := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsub
  have hinl : ∑ u : V, G.subdivisionGraph.degree (.inl u) = ∑ u : V, G.degree u :=
    Finset.sum_congr rfl fun u _ ↦ degree_subdivisionGraph_inl G u
  have hinr : ∑ e : G.edgeSet, G.subdivisionGraph.degree (.inr e) = 2 * #G.edgeFinset := by
    rw [Finset.sum_congr rfl fun e _ ↦ degree_subdivisionGraph_inr G e, Finset.sum_const,
      Finset.card_univ, G.card_edgeSet, smul_eq_mul, mul_comm]
  rw [hinl, hinr, horig] at hsub
  omega

/-- The **semitotal point graph** $T_1(G)$ (`SimpleGraph.semitotalPointGraph`). -/
public abbrev semitotalPointGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.semitotalPointGraph G

theorem semitotalPointGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (semitotalPointGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  SimpleGraph.semitotalPointGraph_adj_inl_inl

theorem semitotalPointGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V) (e : G.edgeSet) :
    (semitotalPointGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) :=
  SimpleGraph.semitotalPointGraph_adj_inl_inr

theorem semitotalPointGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (u : V) :
    (semitotalPointGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) :=
  SimpleGraph.semitotalPointGraph_adj_inr_inl

theorem semitotalPointGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (semitotalPointGraph G).Adj (.inr e₁) (.inr e₂) ↔ False :=
  SimpleGraph.semitotalPointGraph_adj_inr_inr

theorem degree_semitotalPointGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (semitotalPointGraph G).degree (.inl u) = 2 * G.degree u :=
  SimpleGraph.degree_semitotalPointGraph_inl G u

theorem degree_semitotalPointGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) :
    (semitotalPointGraph G).degree (.inr e) = 2 :=
  SimpleGraph.degree_semitotalPointGraph_inr G e

/-- The **semitotal line graph** $T_2(G)$ (`SimpleGraph.semitotalLineGraph`). -/
public abbrev semitotalLineGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.semitotalLineGraph G

theorem semitotalLineGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (semitotalLineGraph G).Adj (.inl u) (.inl v) ↔ False :=
  SimpleGraph.semitotalLineGraph_adj_inl_inl

theorem semitotalLineGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V) (e : G.edgeSet) :
    (semitotalLineGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) :=
  SimpleGraph.semitotalLineGraph_adj_inl_inr

theorem semitotalLineGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (u : V) :
    (semitotalLineGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) :=
  SimpleGraph.semitotalLineGraph_adj_inr_inl

theorem semitotalLineGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (semitotalLineGraph G).Adj (.inr e₁) (.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ :=
  SimpleGraph.semitotalLineGraph_adj_inr_inr

theorem degree_semitotalLineGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (semitotalLineGraph G).degree (.inl u) = G.degree u :=
  SimpleGraph.degree_semitotalLineGraph_inl G u

theorem degree_semitotalLineGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (semitotalLineGraph G).degree (.inr ⟨s(u, v), huv⟩) = G.degree u + G.degree v :=
  SimpleGraph.degree_semitotalLineGraph_inr G huv

theorem degree_semitotalLineGraph_inr_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (e : G.edgeSet) :
    (semitotalLineGraph G).degree (.inr e) = 2 * r :=
  hreg.degree_semitotalLineGraph_inr e

end SubdivisionAndSemitotal

end Papers.arxiv_2509_02155
