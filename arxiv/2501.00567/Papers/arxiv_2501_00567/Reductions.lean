module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Martinsson, Raphael Steiner, "Local
   Shearer bound", arXiv:2501.00567, https://arxiv.org/abs/2501.00567. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anders Martinsson and Raphael Steiner,
"Local Shearer bound", arXiv:2501.00567 (v1), https://arxiv.org/abs/2501.00567.
Original paper copyright (c) 2024 Anders Martinsson and Raphael Steiner, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2501_00567/README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.LocalDemand
public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Kelly–Postle Demand Reduction and Perron–Frobenius Eigenvectors

This module proves the external reductions and auxiliary inequalities invoked in the deductions
of the main fractional-coloring bounds from the weighted local Shearer bound:

1. **Three-term arithmetic–geometric mean inequality**:
   for nonnegative reals $a, b, c \ge 0$, $(a b c)^{1/3} \le (a + b + c) / 3$
   (`Papers.arxiv_2501_00567.rpow_one_third_mul_three_le_div_three`).
2. **Neighborhood independent-set distributions on triangle-free graphs**:
   pushing any vertex probability distribution forward along $u \mapsto N_G(u)$ in a
   triangle-free graph yields an independent-set distribution
   (`Papers.arxiv_2501_00567.exists_indepProb_neighborhood`), specializing to both the uniform
   neighborhood distribution (`Papers.arxiv_2501_00567.exists_indepProb_uniform_neighborhood`)
   and the degree-weighted neighborhood distribution
   (`Papers.arxiv_2501_00567.exists_indepProb_degree_weighted_neighborhood`).
3. **Kelly–Postle demand-coloring reduction**:
   for every $\varepsilon, c > 0$ and sufficiently large $n$, any $n$-vertex triangle-free
   graph admitting a demand coloring with demands $h(v) \ge c (\ln d_G(v)) / d_G(v)$ satisfies
   $\chi_f(G) \le (\sqrt{2 / c} + \varepsilon) \sqrt{n / \ln n}$
   (`Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_of_hasDemandColoring`,
   together with the independent-set distribution corollary
   `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_of_indepProb`).
4. **Perron–Frobenius eigenvector theorem for nonnegative matrices**:
   for any entrywise nonnegative square real matrix $A$ on a nonempty finite index type, the
   spectral radius $\rho(A)$ is an eigenvalue of $A$ with a nonzero entrywise nonnegative
   eigenvector (`Papers.arxiv_2501_00567.exists_nonneg_eigenvector_realSpectralRadius`,
   `Papers.arxiv_2501_00567.realSpectralRadius_mem_spectrum_of_nonneg`, and
   `Papers.arxiv_2501_00567.exists_nonneg_eigenvector_realSpectralRadius_fin`).

## Main declarations

* `Papers.arxiv_2501_00567.rpow_one_third_mul_three_le_div_three`: unweighted three-term AM–GM
  inequality $(a b c)^{1/3} \le (a + b + c) / 3$ for $a, b, c \ge 0$.
* `Papers.arxiv_2501_00567.isProbDist_convex_comb`,
  `Papers.arxiv_2501_00567.indepVertexProb_add`,
  `Papers.arxiv_2501_00567.indepVertexProb_smul`: convex combinations of finite probability
  distributions and linearity of vertex inclusion probabilities.
* `Papers.arxiv_2501_00567.exists_indepProb_neighborhood`,
  `Papers.arxiv_2501_00567.exists_indepProb_uniform_neighborhood`,
  `Papers.arxiv_2501_00567.exists_indepProb_degree_weighted_neighborhood`: pushforward, uniform,
  and degree-weighted neighborhood probability distributions on `G.indepSets` for triangle-free
  graphs.
* `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_of_hasDemandColoring`,
  `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_of_indepProb`: asymptotic
  upper bound $\chi_f(G) \le (\sqrt{2 / c} + \varepsilon) \sqrt{n / \ln n}$ from logarithmic local
  demands on triangle-free graphs.
* `Papers.arxiv_2501_00567.exists_nonneg_eigenvector_realSpectralRadius`,
  `Papers.arxiv_2501_00567.realSpectralRadius_mem_spectrum_of_nonneg`,
  `Papers.arxiv_2501_00567.exists_nonneg_eigenvector_realSpectralRadius_fin`: Perron–Frobenius
  eigenvalue and nonnegative eigenvector existence for entrywise nonnegative real matrices.

## Source correspondence

* `arXiv:2501.00567v1`, Section 3 (`\label{sec:deduc}`, `main.tex`
  lines 312–320):
  `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_of_hasDemandColoring` and
  `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_of_indepProb`.
* `arXiv:2501.00567v1`, Section 3 (`\label{thm:edgebound}` proof, `main.tex` lines 333–346):
  `Papers.arxiv_2501_00567.exists_indepProb_degree_weighted_neighborhood` and
  `Papers.arxiv_2501_00567.rpow_one_third_mul_three_le_div_three`.
* `arXiv:2501.00567v1`, Section 3 (`\label{thm:frobenius}`, `main.tex` lines 349–351):
  `Papers.arxiv_2501_00567.exists_nonneg_eigenvector_realSpectralRadius`,
  `Papers.arxiv_2501_00567.realSpectralRadius_mem_spectrum_of_nonneg`, and
  `Papers.arxiv_2501_00567.exists_nonneg_eigenvector_realSpectralRadius_fin`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2501_00567

/-! ### 1. Three-Term Arithmetic–Geometric Mean Helper and Elementary Logarithmic Bounds -/

section ElementaryBounds

/-- Three-term arithmetic–geometric mean inequality: for nonnegative real numbers
$a, b, c \ge 0$, $(a b c)^{1/3} \le (a + b + c) / 3$. -/
theorem rpow_one_third_mul_three_le_div_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    (a * b * c) ^ (1 / 3 : ℝ) ≤ (a + b + c) / 3 := by
  have hw : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hsum : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num
  calc
    (a * b * c) ^ (1 / 3 : ℝ)
        = (a * b) ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := Real.mul_rpow (mul_nonneg ha hb) hc
    _ = a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by rw [Real.mul_rpow ha hb]
    _ ≤ 1 / 3 * a + 1 / 3 * b + 1 / 3 * c :=
        Real.geom_mean_le_arith_mean3_weighted hw hw hw ha hb hc hsum
    _ = (a + b + c) / 3 := by ring

private lemma sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_mul ha]
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
          mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (-1) := by
          rw [← Real.exp_add]
          norm_num
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos : 0 < 4 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
  nlinarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  calc
    Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
    _ = 2 * Real.log (Real.sqrt x) := by
        rw [Real.log_pow]
        norm_num
    _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos hs]
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  calc
    Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
    _ = 2 * Real.log (Real.sqrt x) := by
        rw [Real.log_pow]
        norm_num
    _ ≤ 2 * (2 * Real.sqrt (Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hs) (by norm_num)
    _ = 4 * Real.sqrt (Real.sqrt x) := by ring

private lemma sqrt_log_div_le_two_div_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (Real.log x / x) ≤ 2 / Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set r : ℝ := Real.sqrt (Real.sqrt x)
  have hr1 : 1 ≤ r := by
    have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    simpa [r] using Real.sqrt_le_sqrt hs1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr4 : r ^ 4 = x := by
    have hr2 : r ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [hr2]
      _ = x := Real.sq_sqrt hx0.le
  have hlog : Real.log x ≤ 4 * r ^ 2 := by
    have h4 : Real.log x ≤ 4 * r := log_le_four_mul_sqrt_sqrt hx0
    nlinarith
  have hdiv : Real.log x / x ≤ (2 / r) ^ 2 := by
    calc
      Real.log x / x ≤ (4 * r ^ 2) / x := div_le_div_of_nonneg_right hlog hx0.le
      _ = (4 * r ^ 2) / r ^ 4 := by rw [hr4]
      _ = (2 / r) ^ 2 := by
          field_simp
          ring
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))

private lemma log_div_self_antitone {x y : ℝ} (hxe : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hy : 0 < y := hx.trans_le hxy
  have hlogx : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hyx_pos : 0 < y / x := div_pos hy hx
  have hyx_ge : 0 ≤ y / x - 1 := sub_nonneg.mpr ((one_le_div hx).mpr hxy)
  have h1 : Real.log (y / x) ≤ (y / x - 1) * Real.log x := by
    calc
      Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hyx_pos
      _ = (y / x - 1) * 1 := (mul_one _).symm
      _ ≤ (y / x - 1) * Real.log x := mul_le_mul_of_nonneg_left hlogx hyx_ge
  have h2 : x * (Real.log y - Real.log x) ≤ (y - x) * Real.log x := by
    have hmul := mul_le_mul_of_nonneg_left h1 hx.le
    rw [Real.log_div hy.ne' hx.ne'] at hmul
    have hid : x * ((y / x - 1) * Real.log x) = (y - x) * Real.log x := by
      field_simp
    linarith
  exact (div_le_div_iff₀ hy hx).mpr (by linarith)

end ElementaryBounds

/-! ### 2. Neighborhood Distributions and Kelly–Postle Demand Reduction -/

section NeighborhoodDistributions

open SimpleGraph

/-- Any convex combination `a • p₁ + b • p₂` (`0 ≤ a`, `0 ≤ b`, `a + b = 1`) of probability
distributions on a finite type `X` is a probability distribution. -/
theorem isProbDist_convex_comb {X : Type*} [Fintype X] {p₁ p₂ : X → ℝ}
    (hp₁ : ProbabilityTheory.IsProbDist p₁) (hp₂ : ProbabilityTheory.IsProbDist p₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ProbabilityTheory.IsProbDist (a • p₁ + b • p₂) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp₁.nonneg x)) (mul_nonneg hb (hp₂.nonneg x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp₁.sum_eq_one, hp₂.sum_eq_one, mul_one, hab]

/-- Additivity of `SimpleGraph.indepVertexProb` in the distribution weight vector. -/
theorem indepVertexProb_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p₁ p₂ : G.indepSets → ℝ) (v : V) :
    G.indepVertexProb (p₁ + p₂) v = G.indepVertexProb p₁ v + G.indepVertexProb p₂ v := by
  classical
  rw [indepVertexProb_def, indepVertexProb_def, indepVertexProb_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp

/-- Homogeneity of `SimpleGraph.indepVertexProb` under scalar multiplication of the weight
vector. -/
theorem indepVertexProb_smul {V : Type*} [Fintype V] (G : SimpleGraph V)
    (a : ℝ) (p : G.indepSets → ℝ) (v : V) :
    G.indepVertexProb (a • p) v = a * G.indepVertexProb p v := by
  classical
  rw [indepVertexProb_def, indepVertexProb_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp

private lemma indepVertexProb_ite_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq G.indepSets] (I₀ : G.indepSets) (v : V) [Decidable (v ∈ I₀.1)] :
    G.indepVertexProb (fun I ↦ if I = I₀ then (1 : ℝ) else 0) v =
      if v ∈ I₀.1 then 1 else 0 := by
  classical
  rw [indepVertexProb_def]
  have hcongr : (∑ I : G.indepSets, if v ∈ I.1 then (if I = I₀ then (1 : ℝ) else 0) else 0) =
      ∑ I : G.indepSets, if I = I₀ then (if v ∈ I₀.1 then (1 : ℝ) else 0) else 0 :=
    Finset.sum_congr rfl fun I _ ↦ by
      rcases eq_or_ne I I₀ with rfl | hne <;> simp [*]
  rw [hcongr]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma neighborFinset_mem_indepSets {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (u : V) :
    G.neighborFinset u ∈ G.indepSets := by
  rw [mem_indepSets_iff, coe_neighborFinset]
  exact G.isIndepSet_neighborSet_of_triangleFree hcf u

/-- In a finite triangle-free graph `G`, pushing any probability distribution `μ` on `V` forward
along `u ↦ G.neighborFinset u` produces a probability distribution `p` on `G.indepSets` whose
inclusion probability at each vertex `v` is `∑ u ∈ G.neighborFinset v, μ u`. -/
theorem exists_indepProb_neighborhood {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {μ : V → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, G.indepVertexProb p v = ∑ u ∈ G.neighborFinset v, μ u := by
  classical
  let ν : V → G.indepSets := fun u ↦ ⟨G.neighborFinset u, neighborFinset_mem_indepSets hcf u⟩
  let p : G.indepSets → ℝ := fun I ↦ ∑ u : V, if I = ν u then μ u else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun I ↦ Finset.sum_nonneg fun u _ ↦ by split_ifs; exacts [hμ.nonneg u, le_rfl], ?_⟩
    calc
      ∑ I : G.indepSets, p I
          = ∑ u : V, ∑ I : G.indepSets, if I = ν u then μ u else 0 := Finset.sum_comm
      _ = ∑ u : V, μ u := by simp
      _ = 1 := hμ.sum_eq_one
  refine ⟨p, hp, fun v ↦ ?_⟩
  rw [indepVertexProb_def]
  have hexp : (∑ I : G.indepSets, if v ∈ I.1 then p I else 0) =
      ∑ u : V, ∑ I : G.indepSets, if I = ν u then (if v ∈ (ν u).1 then μ u else 0) else 0 := by
    calc
      (∑ I : G.indepSets, if v ∈ I.1 then p I else 0)
          = ∑ I : G.indepSets, ∑ u : V,
              if v ∈ I.1 then (if I = ν u then μ u else 0) else 0 :=
            Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp [p]
      _ = ∑ u : V, ∑ I : G.indepSets,
              if v ∈ I.1 then (if I = ν u then μ u else 0) else 0 :=
            Finset.sum_comm
      _ = ∑ u : V, ∑ I : G.indepSets,
            if I = ν u then (if v ∈ (ν u).1 then μ u else 0) else 0 :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun I _ ↦ by
              rcases eq_or_ne I (ν u) with rfl | hne <;> simp [*]
  rw [hexp]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ν, mem_neighborFinset]
  have hfilt : G.neighborFinset v = Finset.univ.filter (fun u ↦ G.Adj u v) := by
    ext u
    simp [mem_neighborFinset, adj_comm]
  rw [hfilt, Finset.sum_filter]

/-- In a nonempty finite triangle-free graph `G`, sampling a vertex `u` uniformly at random and
taking `G.neighborFinset u` yields a probability distribution `p` on `G.indepSets` covering
every vertex `v` with probability `(G.degree v : ℝ) / (Fintype.card V : ℝ)`. -/
theorem exists_indepProb_uniform_neighborhood {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, G.indepVertexProb p v = (G.degree v : ℝ) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let μ : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
  have hμ : ProbabilityTheory.IsProbDist μ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [μ, hn_pos.ne']
  obtain ⟨p, hp, hprob⟩ := exists_indepProb_neighborhood hcf hμ
  refine ⟨p, hp, fun v ↦ ?_⟩
  rw [hprob v]
  simp [μ, G.card_neighborFinset_eq_degree v, div_eq_mul_inv]

/-- In a finite triangle-free graph `G` with `m = G.edgeFinset.card > 0`, sampling a vertex `u`
with probability `G.degree u / (2 * m)` and taking `G.neighborFinset u` yields a probability
distribution `p` on `G.indepSets` covering every vertex `v` with probability
`(∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (2 * m)`. -/
theorem exists_indepProb_degree_weighted_neighborhood {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hm : 0 < G.edgeFinset.card) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, G.indepVertexProb p v =
        (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) := by
  have h2m_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
  let μ : V → ℝ := fun u ↦ (G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))
  have hμ : ProbabilityTheory.IsProbDist μ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    dsimp only [μ]
    rw [← Finset.sum_div]
    have hdeg_sum : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hdeg_sum, div_self h2m_pos.ne']
  obtain ⟨p, hp, hprob⟩ := exists_indepProb_neighborhood hcf hμ
  refine ⟨p, hp, fun v ↦ ?_⟩
  rw [hprob v, Finset.sum_div]

private lemma exists_indepSets_cover_degree_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ I₀ I₁ : G.indepSets, ∀ v : V, G.degree v ≤ 1 → v ∈ I₀.1 ∨ v ∈ I₁.1 := by
  classical
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A₀ : Finset V := Finset.univ.filter fun v ↦
    G.degree v ≤ 1 ∧ ∀ u : V, G.Adj v u → ord v < ord u
  let A₁ : Finset V := Finset.univ.filter fun v ↦
    G.degree v ≤ 1 ∧ ∃ u : V, G.Adj v u ∧ ord u < ord v
  have hA₀ : A₀ ∈ G.indepSets := by
    rw [mem_indepSets_iff]
    intro v hv w hw _ hadj
    simp only [A₀, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hv hw
    exact lt_asymm (hv.2 w hadj) (hw.2 v hadj.symm)
  have hA₁ : A₁ ∈ G.indepSets := by
    rw [mem_indepSets_iff]
    intro v hv w hw _ hadj
    simp only [A₁, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hv hw
    obtain ⟨hv_deg, u₁, hadj₁, hord₁⟩ := hv
    obtain ⟨hw_deg, u₂, hadj₂, hord₂⟩ := hw
    have hcard_v : (G.neighborFinset v).card ≤ 1 := by
      rwa [G.card_neighborFinset_eq_degree v]
    have hcard_w : (G.neighborFinset w).card ≤ 1 := by
      rwa [G.card_neighborFinset_eq_degree w]
    have hwu₁ : w = u₁ := Finset.card_le_one.mp hcard_v
      w ((G.mem_neighborFinset v w).mpr hadj) u₁ ((G.mem_neighborFinset v u₁).mpr hadj₁)
    have hvu₂ : v = u₂ := Finset.card_le_one.mp hcard_w
      v ((G.mem_neighborFinset w v).mpr hadj.symm) u₂ ((G.mem_neighborFinset w u₂).mpr hadj₂)
    exact lt_asymm (hwu₁ ▸ hord₁) (hvu₂ ▸ hord₂)
  refine ⟨⟨A₀, hA₀⟩, ⟨A₁, hA₁⟩, fun v hv_deg ↦ ?_⟩
  by_cases hex : ∃ u : V, G.Adj v u ∧ ord u < ord v
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_deg, hex⟩)
  · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_deg, fun u hadj ↦ ?_⟩)
    push Not at hex
    exact lt_of_le_of_ne (hex u hadj) fun heq ↦ hadj.ne (ord.injective heq)

private lemma exists_indepProb_combined {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {h : V → ℝ}
    (hcol : G.HasDemandColoring h) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      (∀ v : V, G.degree v ≤ 1 → δ / 2 ≤ G.indepVertexProb p v) ∧
      (∀ v : V, ((1 - δ) / 2) * h v +
        ((1 - δ) / 2) * ((G.degree v : ℝ) / (Fintype.card V : ℝ)) ≤
          G.indepVertexProb p v) := by
  classical
  have h1δ0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  obtain ⟨I₀, I₁, hdeg1_cov⟩ := exists_indepSets_cover_degree_le_one G
  let pA₀ : G.indepSets → ℝ := fun I ↦ if I = I₀ then 1 else 0
  let pA₁ : G.indepSets → ℝ := fun I ↦ if I = I₁ then 1 else 0
  have hpA₀ : ProbabilityTheory.IsProbDist pA₀ := ProbabilityTheory.isProbDist_ite_eq I₀
  have hpA₁ : ProbabilityTheory.IsProbDist pA₁ := ProbabilityTheory.isProbDist_ite_eq I₁
  obtain ⟨p₁, hp₁, hcov₁⟩ := (G.hasDemandColoring_iff_exists_indepProb h).mp hcol
  obtain ⟨p₂, hp₂, hcov₂⟩ := exists_indepProb_uniform_neighborhood hcf
  let pLow : G.indepSets → ℝ := (1 / 2 : ℝ) • pA₀ + (1 / 2 : ℝ) • pA₁
  let pHigh : G.indepSets → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  let p : G.indepSets → ℝ := δ • pLow + (1 - δ) • pHigh
  have hpLow : ProbabilityTheory.IsProbDist pLow :=
    isProbDist_convex_comb hpA₀ hpA₁ (by norm_num) (by norm_num) (by norm_num)
  have hpHigh : ProbabilityTheory.IsProbDist pHigh :=
    isProbDist_convex_comb hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hp : ProbabilityTheory.IsProbDist p :=
    isProbDist_convex_comb hpLow hpHigh hδ0 h1δ0 (by ring)
  have hp_expand (v : V) : G.indepVertexProb p v =
      (δ / 2) * G.indepVertexProb pA₀ v + (δ / 2) * G.indepVertexProb pA₁ v +
        ((1 - δ) / 2) * G.indepVertexProb p₁ v + ((1 - δ) / 2) * G.indepVertexProb p₂ v := by
    simp only [p, pLow, pHigh, indepVertexProb_add, indepVertexProb_smul]
    ring
  refine ⟨p, hp, fun v hdeg1 ↦ ?_, fun v ↦ ?_⟩
  · have h0 := indepVertexProb_nonneg hpA₀.nonneg v
    have h1 := indepVertexProb_nonneg hpA₁.nonneg v
    have h2 := indepVertexProb_nonneg hp₁.nonneg v
    have h3 := indepVertexProb_nonneg hp₂.nonneg v
    have hhigh_nn : 0 ≤ ((1 - δ) / 2) * G.indepVertexProb p₁ v +
        ((1 - δ) / 2) * G.indepVertexProb p₂ v :=
      add_nonneg (mul_nonneg (by linarith) h2) (mul_nonneg (by linarith) h3)
    rcases hdeg1_cov v hdeg1 with hv0 | hv1
    · have heq : G.indepVertexProb pA₀ v = 1 := by simp [pA₀, indepVertexProb_ite_eq, hv0]
      have hA₁_nn : 0 ≤ (δ / 2) * G.indepVertexProb pA₁ v := mul_nonneg (by linarith) h1
      have hexp := hp_expand v
      rw [heq] at hexp
      linarith
    · have heq : G.indepVertexProb pA₁ v = 1 := by simp [pA₁, indepVertexProb_ite_eq, hv1]
      have hA₀_nn : 0 ≤ (δ / 2) * G.indepVertexProb pA₀ v := mul_nonneg (by linarith) h0
      have hexp := hp_expand v
      rw [heq] at hexp
      linarith
  · have h0 := indepVertexProb_nonneg hpA₀.nonneg v
    have h1 := indepVertexProb_nonneg hpA₁.nonneg v
    have hlow_nn : 0 ≤ (δ / 2) * G.indepVertexProb pA₀ v +
        (δ / 2) * G.indepVertexProb pA₁ v :=
      add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg (by linarith) h1)
    have h1_scaled : ((1 - δ) / 2) * h v ≤ ((1 - δ) / 2) * G.indepVertexProb p₁ v :=
      mul_le_mul_of_nonneg_left (hcov₁ v) (by linarith)
    have hexp := hp_expand v
    rw [hcov₂ v] at hexp
    linarith

end NeighborhoodDistributions

section KellyPostleReduction

open SimpleGraph

private lemma exists_kelly_postle_params {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 / 2 ∧
      1 / (Real.sqrt (2 / c) + ε) ≤ (1 - δ) * Real.sqrt (c * (1 / 2 - η)) := by
  have h2c_pos : 0 < 2 / c := div_pos zero_lt_two hc
  have hsqrt_2c_pos : 0 < Real.sqrt (2 / c) := Real.sqrt_pos.mpr h2c_pos
  set α : ℝ := 1 / (Real.sqrt (2 / c) + ε)
  have hα_pos : 0 < α := one_div_pos.mpr (add_pos hsqrt_2c_pos hε)
  have hα_sq_lt : α ^ 2 < c / 2 := by
    have hlt : Real.sqrt (2 / c) < Real.sqrt (2 / c) + ε := lt_add_of_pos_right _ hε
    have hα_lt : α < 1 / Real.sqrt (2 / c) := one_div_lt_one_div_of_lt hsqrt_2c_pos hlt
    have hsq_rhs : (1 / Real.sqrt (2 / c)) ^ 2 = c / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt h2c_pos.le, one_div_div]
    exact (pow_lt_pow_left₀ hα_lt hα_pos.le (by norm_num)).trans_eq hsq_rhs
  set gap : ℝ := c / 2 - α ^ 2
  have hgap_pos : 0 < gap := sub_pos.mpr hα_sq_lt
  set δ : ℝ := min (1 / 4) (gap / (4 * c))
  set η : ℝ := min (1 / 8) (gap / (4 * c))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hη_le : η ≤ 1 / 8 := min_le_left _ _
  have hhalf_η_pos : 0 < 1 / 2 - η := by linarith
  refine ⟨δ, η, hδ_pos, by linarith, hη_pos, by linarith, ?_⟩
  have hδ_gap : c * δ ≤ gap / 4 := by
    have hle : δ ≤ gap / (4 * c) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    have hid : c * (gap / (4 * c)) = gap / 4 := by field_simp
    linarith
  have hη_gap : c * η ≤ gap / 4 := by
    have hle : η ≤ gap / (4 * c) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    have hid : c * (gap / (4 * c)) = gap / 4 := by field_simp
    linarith
  have hsq_le : α ^ 2 ≤ ((1 - δ) * Real.sqrt (c * (1 / 2 - η))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hc hhalf_η_pos).le]
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hcη : 0 ≤ c * (1 / 2 - η) := (mul_pos hc hhalf_η_pos).le
    have hprod : (1 - 2 * δ) * (c * (1 / 2 - η)) ≤ (1 - δ) ^ 2 * (c * (1 / 2 - η)) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) hcη
    have hexp : (1 - 2 * δ) * (c * (1 / 2 - η)) =
        c / 2 - c * δ - c * η + 2 * (c * δ * η) := by ring
    have hδη : 0 ≤ c * δ * η := by positivity
    have hgap_def : gap = c / 2 - α ^ 2 := rfl
    linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  exact (Real.sqrt_sq hα_pos.le).symm.trans_le
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))

private lemma kelly_postle_high_degree_bound {α c δ η x d : ℝ}
    (hc : 0 < c) (h1δ_pos : 0 < 1 - δ) (hη_pos : 0 < η) (hhalf_η_pos : 0 < 1 / 2 - η)
    (hα_le_comb : α ≤ (1 - δ) * Real.sqrt (c * (1 / 2 - η)))
    (hx_pos : 0 < x) (hlog_pos : 0 < Real.log x) (hL_η : (2 / η) ^ 2 ≤ Real.log x)
    (hd_pos : 0 < d) (hdM : Real.sqrt x / Real.log x ≤ d) :
    α * Real.sqrt (Real.log x / x) ≤
      ((1 - δ) / 2) * (c * (Real.log d / d)) + ((1 - δ) / 2) * (d / x) := by
  let M : ℝ := Real.sqrt x / Real.log x
  have hM_pos : 0 < M := div_pos (Real.sqrt_pos.mpr hx_pos) hlog_pos
  have hlog_M_le : Real.log M ≤ Real.log d := Real.log_le_log hM_pos hdM
  have hlog_M_eq : Real.log M = Real.log x / 2 - Real.log (Real.log x) := by
    dsimp only [M]
    rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' hlog_pos.ne', Real.log_sqrt hx_pos.le]
  have hsqrt_η : 2 / η ≤ Real.sqrt (Real.log x) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hL_η)
  have hloglog_le : Real.log (Real.log x) ≤ η * Real.log x := by
    have h1 : Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) :=
      log_le_two_mul_sqrt hlog_pos
    have h2 : 2 ≤ η * Real.sqrt (Real.log x) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_η hη_pos.le
      have hid : η * (2 / η) = 2 := mul_div_cancel₀ 2 hη_pos.ne'
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Real.log x))
    rw [mul_assoc, Real.mul_self_sqrt hlog_pos.le] at h3
    linarith
  have hlogd_ge : (1 / 2 - η) * Real.log x ≤ Real.log d := by linarith
  have hlogd_nn : 0 ≤ Real.log d :=
    (mul_pos hhalf_η_pos hlog_pos).le.trans hlogd_ge
  have hamgm : Real.sqrt ((c * (Real.log d / d)) * (d / x)) ≤
      (c * (Real.log d / d) + d / x) / 2 :=
    sqrt_mul_le_half_add (by positivity) (by positivity)
  have hprod_eq : (c * (Real.log d / d)) * (d / x) = c * Real.log d / x := by
    have hd_ne : d ≠ 0 := hd_pos.ne'
    field_simp
  have hq_le_amgm : α * Real.sqrt (Real.log x / x) ≤
      (1 - δ) * ((c * (Real.log d / d) + d / x) / 2) := by
    calc
      α * Real.sqrt (Real.log x / x)
          ≤ ((1 - δ) * Real.sqrt (c * (1 / 2 - η))) * Real.sqrt (Real.log x / x) :=
            mul_le_mul_of_nonneg_right hα_le_comb (Real.sqrt_nonneg _)
      _ = (1 - δ) * Real.sqrt ((c * (1 / 2 - η)) * (Real.log x / x)) := by
            rw [mul_assoc, ← Real.sqrt_mul (mul_pos hc hhalf_η_pos).le]
      _ = (1 - δ) * Real.sqrt (c * ((1 / 2 - η) * Real.log x) / x) := by
            congr 2; ring
      _ ≤ (1 - δ) * Real.sqrt (c * Real.log d / x) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlogd_ge hc.le) hx_pos.le))
              h1δ_pos.le
      _ = (1 - δ) * Real.sqrt ((c * (Real.log d / d)) * (d / x)) := by rw [hprod_eq]
      _ ≤ (1 - δ) * ((c * (Real.log d / d) + d / x) / 2) :=
            mul_le_mul_of_nonneg_left hamgm h1δ_pos.le
  linarith

/-- **Kelly–Postle demand reduction**: for every $\varepsilon, c > 0$, there exists $N \ge 2$ such
that every triangle-free graph $G$ on $n \ge N$ vertices admitting an $h$-coloring for a demand
function $h$ with $h(v) \ge c (\ln d_G(v)) / d_G(v)$ whenever $d_G(v) > 0$ satisfies
$\chi_f(G) \le (\sqrt{2 / c} + \varepsilon) \sqrt{n / \ln n}$. -/
theorem eventually_fractionalChromaticNumber_le_of_hasDemandColoring
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (h : V → ℝ), N ≤ Fintype.card V → G.CliqueFree 3 → IsDemandFunction h →
      (∀ v : V, 0 < G.degree v →
        c * (Real.log (G.degree v) / (G.degree v)) ≤ h v) →
      G.HasDemandColoring h →
      G.fractionalChromaticNumber ≤
        (Real.sqrt (2 / c) + ε) *
          Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V)) := by
  obtain ⟨δ, η, hδ_pos, hδ_lt1, hη_pos, hη_lt, hα_le_comb⟩ :=
    exists_kelly_postle_params hε hc
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  have hhalf_η_pos : 0 < 1 / 2 - η := sub_pos.mpr hη_lt
  have hS_pos : 0 < Real.sqrt (2 / c) + ε :=
    add_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two hc)) hε
  set α : ℝ := 1 / (Real.sqrt (2 / c) + ε)
  have hα_pos : 0 < α := one_div_pos.mpr hS_pos
  have hmin23_pos : 0 < min (Real.log 2 / 2) (Real.log 3 / 3) :=
    lt_min (div_pos (Real.log_pos (by norm_num)) zero_lt_two)
      (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  set c₂₃ : ℝ := ((1 - δ) / 2) * c * min (Real.log 2 / 2) (Real.log 3 / 3)
  have hc₂₃_pos : 0 < c₂₃ := by positivity
  set R₀ : ℝ := max 16 (max (4 * α / δ) (2 * α / c₂₃))
  have hR₀_ge16 : 16 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by linarith
  set L₀ : ℝ := max 1 (max ((4 * α / ((1 - δ) * c)) ^ 2) ((2 / η) ^ 2))
  set X₀ : ℝ := max (R₀ ^ 4) (Real.exp L₀)
  refine ⟨max 2 (Nat.ceil X₀), le_max_left 2 _, ?_⟩
  intro V _ G _ h hN hcf hh hdem hcol
  set x : ℝ := (Fintype.card V : ℝ)
  have hX₀_le_x : X₀ ≤ x :=
    (Nat.le_ceil X₀).trans
      ((Nat.cast_le.mpr (le_max_right 2 _)).trans (Nat.cast_le.mpr hN))
  have hR₀4_le_x : R₀ ^ 4 ≤ x := (le_max_left _ _).trans hX₀_le_x
  have hexpL₀_le_x : Real.exp L₀ ≤ x := (le_max_right _ _).trans hX₀_le_x
  have hx_ge16 : 16 ≤ x := by
    have h16 : (16 : ℝ) ≤ R₀ ^ 4 :=
      (by norm_num : (16 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hR₀_ge16 4)
    exact h16.trans hR₀4_le_x
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have : Nonempty V :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by omega) ((le_max_left 2 _).trans hN))
  set r : ℝ := Real.sqrt (Real.sqrt x)
  have hR₀_le_r : R₀ ≤ r := by
    have h1 : R₀ ^ 2 ≤ Real.sqrt x := by
      have hsq4 : (R₀ ^ 2) ^ 2 ≤ x := by
        calc
          (R₀ ^ 2) ^ 2 = R₀ ^ 4 := by ring
          _ ≤ x := hR₀4_le_x
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq4)
    exact (Real.sqrt_sq hR₀_pos.le).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hr_pos : 0 < r := hR₀_pos.trans_le hR₀_le_r
  have hL₀_le_log : L₀ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hexpL₀_le_x
  have hlog_ge1 : 1 ≤ Real.log x := (le_max_left 1 _).trans hL₀_le_log
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog_ge1
  set q : ℝ := α * Real.sqrt (Real.log x / x)
  have hq_pos : 0 < q := mul_pos hα_pos (Real.sqrt_pos.mpr (div_pos hlog_pos hx_pos))
  have hinv_q : 1 / q = (Real.sqrt (2 / c) + ε) * Real.sqrt (x / Real.log x) := by
    dsimp only [q, α]
    rw [Real.sqrt_div hlog_pos.le x, Real.sqrt_div hx_pos.le (Real.log x)]
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hsl : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    have hS_ne : Real.sqrt (2 / c) + ε ≠ 0 := hS_pos.ne'
    field_simp
  obtain ⟨p, hp, hp_deg1, hp_high⟩ :=
    exists_indepProb_combined hcf hcol hδ_pos.le hδ_lt1.le
  suffices hcov : ∀ v : V, q ≤ G.indepVertexProb p v from
    hinv_q ▸ fractionalChromaticNumber_le_inv_of_indepProb hp hq_pos hcov
  intro v
  have hq_le_r : q ≤ 2 * α / r := by
    calc
      q = α * Real.sqrt (Real.log x / x) := rfl
      _ ≤ α * (2 / r) :=
          mul_le_mul_of_nonneg_left (sqrt_log_div_le_two_div_sqrt_sqrt hx_ge1) hα_pos.le
      _ = 2 * α / r := by ring
  by_cases hdeg1 : G.degree v ≤ 1
  · have hr_bound : 4 * α / δ ≤ r :=
      ((le_max_left _ _).trans (le_max_right 16 _)).trans hR₀_le_r
    have hq_le_δ : q ≤ δ / 2 := by
      calc
        q ≤ 2 * α / r := hq_le_r
        _ ≤ 2 * α / (4 * α / δ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hr_bound
        _ = δ / 2 := by
            have hα_ne : α ≠ 0 := hα_pos.ne'
            have hδ_ne : δ ≠ 0 := hδ_pos.ne'
            field_simp
            ring
    exact hq_le_δ.trans (hp_deg1 v hdeg1)
  · push Not at hdeg1
    have hdeg_pos : 0 < G.degree v := by omega
    set d : ℝ := (G.degree v : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr hdeg_pos
    have hcomb_v : ((1 - δ) / 2) * (c * (Real.log d / d)) + ((1 - δ) / 2) * (d / x) ≤
        G.indepVertexProb p v := by
      have h1 : ((1 - δ) / 2) * (c * (Real.log d / d)) ≤ ((1 - δ) / 2) * h v :=
        mul_le_mul_of_nonneg_left (hdem v hdeg_pos) (by positivity)
      linarith [hp_high v]
    have hsecond_nn : 0 ≤ ((1 - δ) / 2) * (d / x) := by positivity
    by_cases hdM : d < Real.sqrt x / Real.log x
    · have hd_le_sqrt : d ≤ Real.sqrt x :=
        hdM.le.trans (div_le_self (Real.sqrt_nonneg x) hlog_ge1)
      have hd_cases : (G.degree v = 2 ∨ G.degree v = 3) ∨ 4 ≤ G.degree v := by omega
      rcases hd_cases with hd23 | hd4
      · have hmin : min (Real.log 2 / 2) (Real.log 3 / 3) ≤ Real.log d / d := by
          rcases hd23 with hd2 | hd3
          · have hd_eq : d = 2 := by simp [d, hd2]
            rw [hd_eq]; exact min_le_left _ _
          · have hd_eq : d = 3 := by simp [d, hd3]
            rw [hd_eq]; exact min_le_right _ _
        have hr_bound : 2 * α / c₂₃ ≤ r :=
          ((le_max_right _ _).trans (le_max_right 16 _)).trans hR₀_le_r
        have hq_le_c23 : q ≤ c₂₃ := by
          calc
            q ≤ 2 * α / r := hq_le_r
            _ ≤ 2 * α / (2 * α / c₂₃) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hr_bound
            _ = c₂₃ := by
                have hα_ne : α ≠ 0 := hα_pos.ne'
                have hc_ne : c₂₃ ≠ 0 := hc₂₃_pos.ne'
                field_simp
        have hc23_le : c₂₃ ≤ ((1 - δ) / 2) * (c * (Real.log d / d)) := by
          dsimp only [c₂₃]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmin hc.le) (by positivity)
        linarith
      · have hd_ge4 : (4 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd4
        have hanti : Real.log (Real.sqrt x) / Real.sqrt x ≤ Real.log d / d :=
          log_div_self_antitone (exp_one_le_four.trans hd_ge4) hd_le_sqrt
        have hL_bound : (4 * α / ((1 - δ) * c)) ^ 2 ≤ Real.log x :=
          ((le_max_left _ _).trans (le_max_right 1 _)).trans hL₀_le_log
        have hsqrt_log_ge : 4 * α / ((1 - δ) * c) ≤ Real.sqrt (Real.log x) :=
          (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hL_bound)
        have hα_le_log : α ≤ ((1 - δ) * c / 4) * Real.sqrt (Real.log x) := by
          have hpos_dc : 0 < (1 - δ) * c := mul_pos h1δ_pos hc
          have hmul := mul_le_mul_of_nonneg_left hsqrt_log_ge
            (div_pos hpos_dc (by norm_num : (0 : ℝ) < 4)).le
          have hid : ((1 - δ) * c / 4) * (4 * α / ((1 - δ) * c)) = α := by
            have hne : (1 - δ) * c ≠ 0 := hpos_dc.ne'
            field_simp
          linarith
        have hq_le_mid : q ≤ ((1 - δ) / 2) * (c * (Real.log d / d)) := by
          have hsq_log : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
            Real.mul_self_sqrt hlog_pos.le
          calc
            q = α * (Real.sqrt (Real.log x) / Real.sqrt x) := by
                rw [← Real.sqrt_div hlog_pos.le x]
            _ ≤ (((1 - δ) * c / 4) * Real.sqrt (Real.log x)) *
                  (Real.sqrt (Real.log x) / Real.sqrt x) :=
                mul_le_mul_of_nonneg_right hα_le_log (by positivity)
            _ = ((1 - δ) / 2) * (c * ((Real.log x / 2) / Real.sqrt x)) := by
                have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
                field_simp
                nlinarith [hsq_log]
            _ = ((1 - δ) / 2) * (c * (Real.log (Real.sqrt x) / Real.sqrt x)) := by
                rw [Real.log_sqrt hx_pos.le]
            _ ≤ ((1 - δ) / 2) * (c * (Real.log d / d)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hanti hc.le) (by positivity)
        linarith
    · push Not at hdM
      have hL_η : (2 / η) ^ 2 ≤ Real.log x :=
        ((le_max_right _ _).trans (le_max_right 1 _)).trans hL₀_le_log
      exact (kelly_postle_high_degree_bound hc h1δ_pos hη_pos hhalf_η_pos hα_le_comb
        hx_pos hlog_pos hL_η hd_pos hdM).trans hcomb_v

/-- **Kelly–Postle reduction for independent-set distributions**: for every $\varepsilon, c > 0$,
there exists $N \ge 2$ such that every triangle-free graph $G$ on $n \ge N$ vertices admitting a
probability distribution on `G.indepSets` that covers every positive-degree vertex $v$ with
probability at least $c (\ln d_G(v)) / d_G(v)$ satisfies
$\chi_f(G) \le (\sqrt{2 / c} + \varepsilon) \sqrt{n / \ln n}$. -/
theorem eventually_fractionalChromaticNumber_le_of_indepProb
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.CliqueFree 3 →
      (∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, 0 < G.degree v →
          c * (Real.log (G.degree v) / (G.degree v)) ≤ G.indepVertexProb p v) →
      G.fractionalChromaticNumber ≤
        (Real.sqrt (2 / c) + ε) *
          Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V)) := by
  obtain ⟨N, hN2, hKP⟩ := eventually_fractionalChromaticNumber_le_of_hasDemandColoring hε hc
  refine ⟨N, hN2, ?_⟩
  intro V _ G _ hN hcf ⟨p, hp, hcov⟩
  let h : V → ℝ := G.indepVertexProb p
  have hh : IsDemandFunction h := fun v ↦
    ⟨indepVertexProb_nonneg hp.nonneg v, indepVertexProb_le_one hp v⟩
  have hcol : G.HasDemandColoring h :=
    (G.hasDemandColoring_iff_exists_indepProb h).mpr ⟨p, hp, fun _ ↦ le_rfl⟩
  exact hKP G h hN hcf hh hcov hcol

end KellyPostleReduction

/-! ### 3. Perron–Frobenius Theorem for Entrywise Nonnegative Real Matrices -/

section PerronFrobenius

open Matrix

/-- **Perron–Frobenius theorem for nonnegative real matrices**: for any entrywise nonnegative
square real matrix $A$ on a nonempty finite index type $\iota$, there exists a nonzero entrywise
nonnegative vector $u : \iota \to \mathbb{R}$ satisfying $A u = \rho(A) u$, where $\rho(A)$ is
`A.realSpectralRadius`. -/
theorem exists_nonneg_eigenvector_realSpectralRadius
    {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j : ι, 0 ≤ A i j) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ (∀ i : ι, 0 ≤ u i) ∧ A *ᵥ u = A.realSpectralRadius • u := by
  obtain ⟨r, hr0, hρ, u, hu_nn, hu_ne, hAu⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix ι ι ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  exact ⟨u, hu_ne, fun i ↦ hu_nn i, hr_eq.symm ▸ hAu⟩

/-- For any entrywise nonnegative square real matrix $A$ on a nonempty finite index type with
decidable equality, `A.realSpectralRadius` belongs to the real spectrum `spectrum ℝ A`. -/
theorem realSpectralRadius_mem_spectrum_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j : ι, 0 ≤ A i j) :
    A.realSpectralRadius ∈ spectrum ℝ A := by
  obtain ⟨u, hu_ne, -, hAu⟩ := exists_nonneg_eigenvector_realSpectralRadius hA
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu_ne, hAu⟩

/-- **Perron–Frobenius theorem on $\mathbb{R}^{n \times n}$**: for any entrywise nonnegative real
matrix $A \in \mathbb{R}^{n \times n}$ ($n \ne 0$), the spectral radius `A.realSpectralRadius`
belongs to `spectrum ℝ A` and admits a nonzero entrywise nonnegative eigenvector
$u \in \mathbb{R}^n$. -/
theorem exists_nonneg_eigenvector_realSpectralRadius_fin
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    A.realSpectralRadius ∈ spectrum ℝ A ∧
      ∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ i : Fin n, 0 ≤ u i) ∧ A *ᵥ u = A.realSpectralRadius • u :=
  ⟨realSpectralRadius_mem_spectrum_of_nonneg hA,
    exists_nonneg_eigenvector_realSpectralRadius hA⟩

end PerronFrobenius

end Papers.arxiv_2501_00567

end
