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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2512_00278.AlgebraicIndependenceMeasure
public import Papers.arxiv_2512_00278.Defs
public import Papers.arxiv_2512_00278.GeneralPerturbation

import Mathlib.MeasureTheory.Measure.NullMeasurable
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Genericity of Good Potentials for Continuous Onsite Distributions

This module formalizes Theorem 1.2 and the accompanying
algebraic-independence remark of Lindblad and Guerrero (`arXiv:2512.00278v1`):

1. **Algebraic-independence criterion (`ae_isGoodPotential_of_ae_algebraicIndependent`,
   `prob_isGoodPotential_eq_one_of_ae_algebraicIndependent`)**: On any finite connected simple
   graph `G`, if a probability measure `ℙ` on potentials `v : n → ℝ` assigns algebraically
   independent entries over `ℚ` almost surely, then `v` is a good potential almost surely
   (with probability `1`).
2. **Continuous i.i.d. onsite potentials (`ae_isGoodPotential_of_absolutelyContinuous`,
   `prob_isGoodPotential_eq_one_of_absolutelyContinuous`)**: If `μ` is a probability measure on `ℝ`
   absolutely continuous with respect to Lebesgue measure `volume`, then under the product
   measure `Measure.pi (fun _ : n ↦ μ)`, a random potential `v : n → ℝ` on a finite connected
   graph `G` is good almost surely (with probability `1`).
3. **Specialization to the periodic discrete torus (`prob_torusGraph_isGoodPotential_eq_one`)**:
   For any dimension `d` and side lengths `L : Fin d → ℕ` with `2 < L i` for every `i`, an i.i.d.
   onsite potential drawn from `μ ≪ volume` on `torusGraph L` is a good potential with
   probability `1`.

## Main declarations

- `Papers.arxiv_2512_00278.ae_isGoodPotential_of_ae_algebraicIndependent`: almost-sure goodness
  for any measure whose realizations are almost surely algebraically independent over `ℚ`.
- `Papers.arxiv_2512_00278.prob_isGoodPotential_eq_one_of_ae_algebraicIndependent`: probability-1
  version for probability measures assigning `ℚ`-algebraically independent entries almost surely.
- `Papers.arxiv_2512_00278.ae_isGoodPotential_of_absolutelyContinuous`: almost-sure goodness
  under i.i.d. single-site distributions `μ ≪ volume`.
- `Papers.arxiv_2512_00278.prob_isGoodPotential_eq_one_of_absolutelyContinuous`: probability-1
  goodness on any finite connected graph for i.i.d. single-site distributions `μ ≪ volume`.
- `Papers.arxiv_2512_00278.prob_torusGraph_isGoodPotential_eq_one`: specialization of Theorem 1.2
  to the discrete $d$-dimensional periodic torus `torusGraph L`.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 1.1, Remark after Theorem 1.2: `ae_isGoodPotential_of_ae_algebraicIndependent`,
    `prob_isGoodPotential_eq_one_of_ae_algebraicIndependent`.
  - Section 1.1, Theorem 1.2 and Section 2.2 proof:
    `ae_isGoodPotential_of_absolutelyContinuous`,
    `prob_isGoodPotential_eq_one_of_absolutelyContinuous`,
    `prob_torusGraph_isGoodPotential_eq_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2512_00278

private lemma lapMatrix_rat_entries {n : Type*} [Fintype n] [DecidableEq n]
    (G : SimpleGraph n) [DecidableRel G.Adj] (i j : n) :
    ∃ q : ℚ, (q : ℝ) = (G.lapMatrix ℝ) i j := by
  refine ⟨(G.lapMatrix ℚ) i j, ?_⟩
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma isGoodPotential_of_algebraicIndependent {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph n} [DecidableRel G.Adj] (hG : G.Connected)
    {v : n → ℝ} (hv : AlgebraicIndependent ℚ v) :
    IsGoodPotential G v := by
  rw [isGoodPotential_def]
  refine isGoodPair_of_algebraicIndependent_diagonal
    (G.isHermitian_lapMatrix ℝ) (lapMatrix_rat_entries G) ?_ hv
  rw [supportGraph_lapMatrix_eq]
  exact hG

private lemma probReal_eq_one_of_ae {α : Type*} [MeasurableSpace α]
    {ℙ : Measure α} [IsProbabilityMeasure ℙ] {P : α → Prop} (hP : ∀ᵐ x ∂ℙ, P x) :
    ℙ.real {x : α | P x} = 1 := by
  have hcompl : ℙ {x : α | P x}ᶜ = 0 := ae_iff.mp hP
  have hmeas : ℙ {x : α | P x} = 1 :=
    (measure_of_measure_compl_eq_zero hcompl).trans measure_univ
  simp [Measure.real, hmeas]

private lemma ae_algebraicIndependent_of_absolutelyContinuous {n : Type*} [Fintype n]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    ∀ᵐ v ∂(Measure.pi fun _ : n ↦ μ), AlgebraicIndependent ℚ v := by
  rw [ae_iff]
  have hpi_ac : (Measure.pi fun _ : n ↦ μ) ≪ (volume : Measure (n → ℝ)) := by
    rw [volume_pi]
    exact Measure.AbsolutelyContinuous.pi fun _ : n ↦ hμ
  exact hpi_ac volume_setOf_not_algebraicIndependent

/-- On a finite connected simple graph `G`, if a measure `ℙ` on potentials `v : n → ℝ` assigns
algebraically independent entries over `ℚ` almost surely, then `IsGoodPotential G v` holds
`ℙ`-almost everywhere. -/
theorem ae_isGoodPotential_of_ae_algebraicIndependent {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph n} [DecidableRel G.Adj] (hG : G.Connected)
    {ℙ : Measure (n → ℝ)} (hind : ∀ᵐ v ∂ℙ, AlgebraicIndependent ℚ v) :
    ∀ᵐ v ∂ℙ, IsGoodPotential G v :=
  hind.mono fun _ hv ↦ isGoodPotential_of_algebraicIndependent hG hv

/-- On a finite connected simple graph `G`, if a probability measure `ℙ` on potentials `v : n → ℝ`
assigns algebraically independent entries over `ℚ` almost surely, then
`ℙ.real {v : n → ℝ | IsGoodPotential G v} = 1`. -/
theorem prob_isGoodPotential_eq_one_of_ae_algebraicIndependent {n : Type*} [Fintype n]
    [DecidableEq n] {G : SimpleGraph n} [DecidableRel G.Adj] (hG : G.Connected)
    {ℙ : Measure (n → ℝ)} [IsProbabilityMeasure ℙ]
    (hind : ∀ᵐ v ∂ℙ, AlgebraicIndependent ℚ v) :
    ℙ.real {v : n → ℝ | IsGoodPotential G v} = 1 :=
  probReal_eq_one_of_ae (ae_isGoodPotential_of_ae_algebraicIndependent hG hind)

/-- Let `G` be a finite connected simple graph and let `μ` be a probability measure on `ℝ` that is
absolutely continuous with respect to Lebesgue measure `volume`. Then under the product measure
`Measure.pi (fun _ : n ↦ μ)`, a potential `v : n → ℝ` is good almost surely. -/
theorem ae_isGoodPotential_of_absolutelyContinuous {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph n} [DecidableRel G.Adj] (hG : G.Connected)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    ∀ᵐ v ∂(Measure.pi fun _ : n ↦ μ), IsGoodPotential G v :=
  ae_isGoodPotential_of_ae_algebraicIndependent hG
    (ae_algebraicIndependent_of_absolutelyContinuous hμ)

/-- Let `G` be a finite connected simple graph and let `μ` be a probability measure on `ℝ` that is
absolutely continuous with respect to Lebesgue measure `volume`. Then the product probability that
`v : n → ℝ` is a good potential equals `1`. -/
theorem prob_isGoodPotential_eq_one_of_absolutelyContinuous {n : Type*} [Fintype n]
    [DecidableEq n] {G : SimpleGraph n} [DecidableRel G.Adj] (hG : G.Connected)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    (Measure.pi fun _ : n ↦ μ).real {v : n → ℝ | IsGoodPotential G v} = 1 :=
  probReal_eq_one_of_ae (ae_isGoodPotential_of_absolutelyContinuous hG hμ)

/-- For any dimension `d` and side lengths `L : Fin d → ℕ` with `2 < L i` for every `i`, if the
onsite potential entries are drawn independently from a probability measure `μ ≪ volume` on `ℝ`,
then the potential on `torusGraph L` is good with probability `1`. -/
theorem prob_torusGraph_isGoodPotential_eq_one {d : ℕ} {L : Fin d → ℕ}
    (hL : ∀ i, 2 < L i) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
    (Measure.pi fun _ : TorusVertex L ↦ μ).real
      {v : TorusVertex L → ℝ | IsGoodPotential (torusGraph L) v} = 1 := by
  let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  exact prob_isGoodPotential_eq_one_of_absolutelyContinuous (torusGraph_connected hL) hμ

end Papers.arxiv_2512_00278
