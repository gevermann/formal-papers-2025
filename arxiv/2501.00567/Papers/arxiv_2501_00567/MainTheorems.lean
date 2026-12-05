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
public import PaperLib.Combinatorics.SpectralGraph.SpectralColoring
public import Papers.arxiv_2501_00567.ShearerFunction

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2501_00567.Reductions
import Papers.arxiv_2501_00567.WeightedShearer

/-!
# Main Theorems of "Local Shearer Bound"

This module formalizes the four main theorems of Martinsson and Steiner (`arXiv:2501.00567v1`),
resolving the local fractional Shearer/Molloy conjecture (Conjecture 1.1 of Kelly and Postle)
and the vertex-count fractional chromatic conjecture (Conjecture 1.3 of Cames van Batenburg, de
Joannis de Verclos, Kang, and Pirot), establishing the edge-count fractional chromatic upper
bound, and proving the spectral fractional chromatic bound together with its connection to
Conjecture 1.7 (`SimpleGraph.MartinssonSteinerSpectralChromaticConjecture`).

## Main declarations

* `Papers.arxiv_2501_00567.exists_indepProb_ge_shearerFunc_degree`,
  `Papers.arxiv_2501_00567.exists_indepProb_local_shearer_threshold`,
  `Papers.arxiv_2501_00567.local_shearer_bound_indepProb`,
  `Papers.arxiv_2501_00567.local_shearer_bound_demandColoring`:
  exact, threshold, and universal $o(1)$-rate formulations of the local Shearer bound on
  independent-set distributions and measurable $h$-colorings (Theorem 1.2, resolving
  Conjecture 1.1).
* `Papers.arxiv_2501_00567.maxTriangleFreeFractionalChromaticNumberByVertices`,
  `Papers.arxiv_2501_00567.fractionalChromaticNumber_le_maxTriangleFreeByVertices`,
  `Papers.arxiv_2501_00567.exists_cliqueFree_three_eq_maxTriangleFreeByVertices`,
  `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_sqrt_two_mul`,
  `Papers.arxiv_2501_00567.fractionalChromaticNumber_le_sqrt_two_add_o_one`,
  `Papers.arxiv_2501_00567.maxTriangleFreeByVertices_le_sqrt_two_add_o_one`:
  asymptotic upper bound $(\sqrt{2} + o(1)) \sqrt{n / \ln n}$ for $n$-vertex triangle-free graphs
  (Theorem 1.4, resolving Conjecture 1.3).
* `Papers.arxiv_2501_00567.maxTriangleFreeFractionalChromaticNumberByEdges`,
  `Papers.arxiv_2501_00567.fractionalChromaticNumber_le_maxTriangleFreeByEdges`,
  `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_edgebound`,
  `Papers.arxiv_2501_00567.fractionalChromaticNumber_le_eighteen_cuberoot_add_o_one`,
  `Papers.arxiv_2501_00567.maxTriangleFreeByEdges_le_eighteen_cuberoot_add_o_one`:
  edge-count bound $(18^{1/3} + o(1)) m^{1/3} / (\ln m)^{2/3}$ for $m$-edge triangle-free graphs
  (Theorem 1.5).
* `Papers.arxiv_2501_00567.fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius`,
  `Papers.arxiv_2501_00567.eventually_fractionalChromaticNumber_le_spectral_log`,
  `Papers.arxiv_2501_00567.fractionalChromaticNumber_le_one_add_o_one_spectral_log`,
  `Papers.arxiv_2501_00567.martinssonSteinerSpectralChromaticConjecture_implies_fractional`:
  exact and asymptotic spectral upper bounds $\chi_f(G) \le 1 / f(\rho(G)) =
  (1 + o(1)) \rho(G) / \ln \rho(G)$ (Theorem 1.6) and the conditional bridge from
  `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture` (Conjecture 1.7).

## Source correspondence

* `arXiv:2501.00567v1`, Section 1 (Conjecture 1.1, Theorem 1.2) & Section 3
  (`main.tex` lines 123–138, 305–308): local Shearer bound.
* `arXiv:2501.00567v1`, Section 1 (Conjecture 1.3, Theorem 1.4) &
  Section 3 (`main.tex` lines 144–151, 318–329): vertex-count fractional chromatic bound.
* `arXiv:2501.00567v1`, Section 1 (Theorem 1.5) & Section 3
  (`main.tex` lines 155–158, 332–347): edge-count fractional chromatic bound.
* `arXiv:2501.00567v1`, Section 1 (Theorem 1.6, Conjecture 1.7) & Section 3
  (`main.tex` lines 165–174, 354–362): spectral fractional chromatic bound and open integral
  conjecture.
-/

public section

open Filter SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_2501_00567

/-! ### 1. Local Shearer Bound (`thm:main2`, resolving `con:localshearer`) -/

section LocalShearerBound

/-- **Exact degree-indexed local Shearer bound**: for every finite triangle-free simple graph `G`,
there exists a probability distribution `p` on `G.indepSets` such that every vertex `v` belongs to a
`p`-random independent set with probability at least `shearerFunc (G.degree v)`. -/
theorem exists_indepProb_ge_shearerFunc_degree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, shearerFunc (G.degree v) ≤ G.indepVertexProb p v := by
  obtain ⟨p, hp, hcov⟩ :=
    exists_indepProb_ge_shearerFunc_weighted hcf (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  refine ⟨p, hp, fun v ↦ ?_⟩
  have hratio : (∑ _u ∈ G.neighborFinset v, (1 : ℝ)) / 1 = (G.degree v : ℝ) := by
    simp [G.card_neighborFinset_eq_degree v]
  simpa [hratio] using hcov v

/-- **Threshold form of the local Shearer bound**: for every `ε > 0`, there exists `D ≥ 2` such
that every finite triangle-free simple graph `G` admits a probability distribution `p` on
`G.indepSets` covering every vertex `v` of degree `D ≤ G.degree v` with probability at least
`(1 - ε) * (Real.log (G.degree v) / (G.degree v : ℝ))`. -/
theorem exists_indepProb_local_shearer_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, D ≤ G.degree v →
          (1 - ε) * (Real.log (G.degree v) / (G.degree v : ℝ)) ≤ G.indepVertexProb p v := by
  have hlt : 1 - ε < 1 := by linarith
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_shearerFunc_div_log_div).1 (1 - ε) hlt)
  refine ⟨max 2 (Nat.ceil X₀), le_max_left 2 _, fun {V} _ G _ hcf ↦ ?_⟩
  obtain ⟨p, hp, hcov⟩ := exists_indepProb_ge_shearerFunc_degree hcf
  refine ⟨p, hp, fun v hv ↦ ?_⟩
  have hv2 : (2 : ℝ) ≤ (G.degree v : ℝ) := by
    exact_mod_cast (le_max_left 2 (Nat.ceil X₀)).trans hv
  have hvX₀ : X₀ ≤ (G.degree v : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil X₀)).trans hv)
  have hlog_pos : 0 < Real.log (G.degree v : ℝ) := Real.log_pos (by linarith)
  have hdeg_pos : (0 : ℝ) < (G.degree v : ℝ) := by linarith
  have hq_pos : 0 < Real.log (G.degree v : ℝ) / (G.degree v : ℝ) := div_pos hlog_pos hdeg_pos
  have hratio : 1 - ε ≤ shearerFunc (G.degree v : ℝ) /
      (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) := (hX₀ (G.degree v : ℝ) hvX₀).le
  have hmul : (1 - ε) * (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) ≤
      shearerFunc (G.degree v : ℝ) := by
    calc
      (1 - ε) * (Real.log (G.degree v : ℝ) / (G.degree v : ℝ))
          ≤ (shearerFunc (G.degree v : ℝ) /
              (Real.log (G.degree v : ℝ) / (G.degree v : ℝ))) *
            (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio hq_pos.le
      _ = shearerFunc (G.degree v : ℝ) := div_mul_cancel₀ _ hq_pos.ne'
  exact hmul.trans (hcov v)

private noncomputable def localShearerSlack (d : ℕ) : ℝ :=
  if 2 ≤ d then max 0 (1 - shearerFunc d / (Real.log d / d)) else 0

private lemma localShearerSlack_nonneg (d : ℕ) : 0 ≤ localShearerSlack d := by
  dsimp only [localShearerSlack]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma localShearerSlack_lt_one {d : ℕ} (hd : 2 ≤ d) : localShearerSlack d < 1 := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < shearerFunc d / (Real.log d / d) :=
    div_pos (shearerFunc_pos d) (div_pos (Real.log_pos (by linarith)) (by linarith))
  simp only [localShearerSlack, hd, ↓reduceIte, max_lt_iff]
  exact ⟨zero_lt_one, by linarith⟩

private lemma tendsto_localShearerSlack :
    Filter.Tendsto localShearerSlack Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ max 0 (1 - shearerFunc x / (Real.log x / x)))
      Filter.atTop (nhds (max 0 (1 - 1))) :=
    (tendsto_const_nhds.max (tendsto_const_nhds.sub tendsto_shearerFunc_div_log_div))
  rw [sub_self, max_self] at hsub
  have hnat : Filter.Tendsto (fun d : ℕ ↦ max 0 (1 - shearerFunc d / (Real.log d / d)))
      Filter.atTop (nhds 0) := hsub.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  simp [localShearerSlack, hd]

private lemma localShearerSlack_mul_le_shearerFunc {d : ℕ} (hd : 0 < d) :
    (1 - localShearerSlack d) * (Real.log d / d) ≤ shearerFunc d := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with h1 | hd2
  · simp [← h1, localShearerSlack, shearerFunc_one]
  · have hd_ge2 : 2 ≤ d := hd2
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
    have hq_pos : 0 < Real.log d / d := div_pos (Real.log_pos (by linarith)) (by linarith)
    have hle : 1 - shearerFunc d / (Real.log d / d) ≤ localShearerSlack d := by
      simp only [localShearerSlack, hd_ge2, ↓reduceIte]
      exact le_max_right _ _
    have hmul : 1 - localShearerSlack d ≤ shearerFunc d / (Real.log d / d) := by linarith
    calc
      (1 - localShearerSlack d) * (Real.log d / d)
          ≤ (shearerFunc d / (Real.log d / d)) * (Real.log d / d) :=
            mul_le_mul_of_nonneg_right hmul hq_pos.le
      _ = shearerFunc d := div_mul_cancel₀ _ hq_pos.ne'

/-- **Local Shearer bound (independent-set distribution form)**: there exists an explicit function
`η : ℕ → ℝ` with `0 ≤ η d` and `η d → 0` as `d → ∞` such that every finite triangle-free graph `G`
admits a probability distribution `p` on `G.indepSets` covering every positive-degree vertex `v`
with probability at least `(1 - η (G.degree v)) * (Real.log (G.degree v) / G.degree v)`. -/
theorem local_shearer_bound_indepProb :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ d : ℕ, 0 ≤ η d) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
        ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
          ∀ v : V, 0 < G.degree v →
            (1 - η (G.degree v)) * (Real.log (G.degree v) / (G.degree v : ℝ)) ≤
              G.indepVertexProb p v := by
  refine ⟨localShearerSlack, tendsto_localShearerSlack, localShearerSlack_nonneg, ?_⟩
  intro V _ G _ hcf
  obtain ⟨p, hp, hcov⟩ := exists_indepProb_ge_shearerFunc_degree hcf
  exact ⟨p, hp, fun v hv ↦ (localShearerSlack_mul_le_shearerFunc hv).trans (hcov v)⟩

/-- **Local Shearer bound (measurable demand-coloring form, resolving Kelly–Postle
Conjecture 2.2)**: there exists `η : ℕ → ℝ` with `0 ≤ η d` and `η d → 0` as `d → ∞` such that
every finite triangle-free graph `G` admits a measurable $h$-coloring for the degree-dependent
demand function `h v = if 0 < G.degree v then (1 - η (G.degree v)) * (log d / d) else 1`. -/
theorem local_shearer_bound_demandColoring :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ d : ℕ, 0 ≤ η d) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
        let h : V → ℝ := fun v ↦
          if 0 < G.degree v then
            (1 - η (G.degree v)) * (Real.log (G.degree v) / (G.degree v : ℝ))
          else 1
        IsDemandFunction h ∧ G.HasDemandColoring h := by
  refine ⟨localShearerSlack, tendsto_localShearerSlack, localShearerSlack_nonneg, ?_⟩
  intro V _ G _ hcf h
  have hh : IsDemandFunction h := fun v ↦ by
    dsimp only [h]
    split_ifs with hv
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hv) with h1 | h2
      · simp [← h1]
      · have hpos : 0 < 1 - localShearerSlack (G.degree v) :=
          sub_pos.mpr (localShearerSlack_lt_one h2)
        have hd_real : (2 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast h2
        have hq_nonneg : 0 ≤ Real.log (G.degree v : ℝ) / (G.degree v : ℝ) :=
          div_nonneg (Real.log_pos (by linarith)).le (by linarith)
        have hle : (1 - localShearerSlack (G.degree v)) *
            (Real.log (G.degree v : ℝ) / (G.degree v : ℝ)) ≤ 1 :=
          (localShearerSlack_mul_le_shearerFunc hv).trans (shearerFunc_le_one _)
        exact ⟨mul_nonneg hpos.le hq_nonneg, hle⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨hh, (G.hasDemandColoring_iff_exists_indepProb h).mpr ?_⟩
  obtain ⟨p, hp, hcov⟩ := exists_indepProb_ge_shearerFunc_degree hcf
  refine ⟨p, hp, fun v ↦ ?_⟩
  dsimp only [h]
  split_ifs with hv
  · exact (localShearerSlack_mul_le_shearerFunc hv).trans (hcov v)
  · have hv0 : G.degree v = 0 := Nat.eq_zero_of_not_pos hv
    simpa [hv0, shearerFunc_zero] using hcov v

end LocalShearerBound

/-! ### 2. Vertex-Count Bound (`thm:main3`, resolving `con:fractionalcoloring`) -/

section VertexBound

private lemma div_log_mono {x y : ℝ} (hxe : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hy : 0 < y := hx.trans_le hxy
  have hlogx : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx
  have hlogy_pos : 0 < Real.log y := hlogx_pos.trans_le (Real.log_le_log hx hxy)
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
    have hid : x * ((y / x - 1) * Real.log x) = (y - x) * Real.log x := by field_simp
    linarith
  exact (div_le_div_iff₀ hlogx_pos hlogy_pos).mpr (by linarith)

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma tendsto_sqrt_div_log_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (x / Real.log x)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ ?_
  let B : ℝ := max 4 ((2 * max M 0 ^ 2) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨B, fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    calc
      Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx_pos.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
      _ ≤ 2 * Real.sqrt x := by linarith
  have hdiv_ge : Real.sqrt x / 2 ≤ x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    calc
      (Real.sqrt x / 2) * Real.log x ≤ (Real.sqrt x / 2) * (2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = Real.sqrt x ^ 2 := by ring
      _ = x := Real.sq_sqrt hx_pos.le
  have hM0_sq : (2 * max M 0 ^ 2) ^ 2 ≤ x := (le_max_right _ _).trans hx
  have hsqrt_x : 2 * max M 0 ^ 2 ≤ Real.sqrt x :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hM0_sq)
  have hsq : max M 0 ^ 2 ≤ x / Real.log x := by linarith
  exact (le_max_left M 0).trans <|
    (Real.sqrt_sq (le_max_right M 0)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma cliqueFree_comap_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) {k : ℕ} (hcf : G.CliqueFree k) : H.CliqueFree k := by
  rintro t ⟨hcl, hcard⟩
  refine hcf (t.map e.toEquiv.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simpa using hcard⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_rel_iff.mpr (hcl ha hb fun hab ↦ hxy (congrArg e hab))

/-- Maximum fractional chromatic number among triangle-free simple graphs on `n` vertices. -/
noncomputable def maxTriangleFreeFractionalChromaticNumberByVertices (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.fractionalChromaticNumber = r}

private lemma bddAbove_vertexSpectrum (n : ℕ) :
    BddAbove {r : ℝ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.fractionalChromaticNumber = r} :=
  ⟨(n : ℝ), by
    rintro _ ⟨G, -, rfl⟩
    simpa using G.fractionalChromaticNumber_le_card⟩

private lemma bot_cliqueFree_three (V : Type*) : (⊥ : SimpleGraph V).CliqueFree 3 := by
  rintro t ⟨hcl, hcard⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
  exact absurd (hcl ha hb hab) (by simp)

/-- Every finite triangle-free graph on `V` has fractional chromatic number at most
`maxTriangleFreeFractionalChromaticNumberByVertices (Fintype.card V)`. -/
theorem fractionalChromaticNumber_le_maxTriangleFreeByVertices
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hcf : G.CliqueFree 3) :
    G.fractionalChromaticNumber ≤
      maxTriangleFreeFractionalChromaticNumberByVertices (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
  have hcf' : (G.comap e).CliqueFree 3 := cliqueFree_comap_equiv iso hcf
  rw [← iso.fractionalChromaticNumber_eq]
  exact le_csSup (bddAbove_vertexSpectrum (Fintype.card V)) ⟨G.comap e, hcf', rfl⟩

/-- For every `n : ℕ`, `maxTriangleFreeFractionalChromaticNumberByVertices n` is attained by a
triangle-free simple graph on `Fin n`. -/
theorem exists_cliqueFree_three_eq_maxTriangleFreeByVertices (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.fractionalChromaticNumber = maxTriangleFreeFractionalChromaticNumberByVertices n := by
  let S : Set ℝ :=
    Set.range fun G : {G : SimpleGraph (Fin n) // G.CliqueFree 3} ↦ G.1.fractionalChromaticNumber
  have hfin_graph : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  have hS_fin : S.Finite := Set.finite_range _
  have hS_ne : S.Nonempty := ⟨_, ⟨⟨⊥, bot_cliqueFree_three (Fin n)⟩, rfl⟩⟩
  have hmem := Set.Nonempty.csSup_mem hS_ne hS_fin
  have hS_eq : S =
      {r : ℝ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.fractionalChromaticNumber = r} := by
    ext r
    simp [S]
  rw [hS_eq] at hmem
  exact hmem

/-- **Threshold form of the vertex-count bound (`thm:main3`, confirming `con:fractionalcoloring`)**:
for every `δ > 0`, there exists `N ≥ 2` such that every finite triangle-free graph `G` on `n ≥ N`
vertices satisfies `G.fractionalChromaticNumber ≤ (√2 + δ) * √(n / Real.log n)`. -/
theorem eventually_fractionalChromaticNumber_le_sqrt_two_mul {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.CliqueFree 3 →
      G.fractionalChromaticNumber ≤
        (Real.sqrt 2 + δ) *
          Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V)) := by
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have htarget_pos : 0 < Real.sqrt 2 + ε := add_pos (Real.sqrt_pos.mpr zero_lt_two) hε
  have hc_lt1 : 2 / (Real.sqrt 2 + ε) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos htarget_pos)]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  let c : ℝ := max (1 / 2) ((1 + 2 / (Real.sqrt 2 + ε) ^ 2) / 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_lt_one : c < 1 := max_lt (by norm_num) (by linarith)
  have hc_lower : 2 / (Real.sqrt 2 + ε) ^ 2 < c := by
    have hmid : 2 / (Real.sqrt 2 + ε) ^ 2 < (1 + 2 / (Real.sqrt 2 + ε) ^ 2) / 2 := by linarith
    exact hmid.trans_le (le_max_right _ _)
  have hsqrt_le : Real.sqrt (2 / c) + ε ≤ Real.sqrt 2 + δ := by
    have h2c_lt : 2 / c < (Real.sqrt 2 + ε) ^ 2 := by
      rw [div_lt_iff₀ hc_pos]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos htarget_pos)).mp hc_lower
      linarith
    have hsqrt_lt : Real.sqrt (2 / c) < Real.sqrt 2 + ε :=
      (Real.sqrt_lt' htarget_pos).mpr h2c_lt
    dsimp only [ε] at hsqrt_lt ⊢
    linarith
  obtain ⟨n₀, -, hn₀⟩ := eventually_fractionalChromaticNumber_le_of_indepProb hε hc_pos
  obtain ⟨D, hD2, hD⟩ :=
    exists_indepProb_local_shearer_threshold (ε := 1 - c) (sub_pos.mpr hc_lt_one)
  let n₀' : ℕ := max n₀ 3
  have hn₀'_ge3 : 3 ≤ n₀' := le_max_right _ _
  have hn₀_le_n₀' : n₀ ≤ n₀' := le_max_left _ _
  have h1c_eq : 1 - (1 - c) = c := by ring
  let target : ℝ := max ((D : ℝ) + 1) (n₀' : ℝ)
  have htend : Filter.Tendsto (fun x : ℝ ↦ (Real.sqrt 2 + δ) * Real.sqrt (x / Real.log x))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (add_pos (Real.sqrt_pos.mpr zero_lt_two) hδ)
      tendsto_sqrt_div_log_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend target)
  let n₁ : ℕ := max n₀' (Nat.ceil X₁)
  have hn₁_ge3 : 3 ≤ n₁ := hn₀'_ge3.trans (le_max_left _ _)
  refine ⟨n₁, by omega, fun {V} _ G _ hn hcf ↦ ?_⟩
  have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hn₁_ge3.trans hn
  have hmono_n₁ : (n₁ : ℝ) / Real.log (n₁ : ℝ) ≤
      (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) :=
    div_log_mono (exp_one_lt_three.le.trans (by exact_mod_cast hn₁_ge3)) (by exact_mod_cast hn)
  have hX₁_le_n₁ : X₁ ≤ (n₁ : ℝ) := (Nat.le_ceil X₁).trans (by exact_mod_cast le_max_right n₀' _)
  have htarget_le_n :
      target ≤ (Real.sqrt 2 + δ) *
        Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
    calc
      target ≤ (Real.sqrt 2 + δ) * Real.sqrt ((n₁ : ℝ) / Real.log (n₁ : ℝ)) :=
          hX₁ (n₁ : ℝ) hX₁_le_n₁
      _ ≤ (Real.sqrt 2 + δ) *
          Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono_n₁) (by positivity)
  obtain ⟨S, hS_deg, hpeel⟩ := G.exists_induce_minDegree_ge_and_fractionalChromaticNumber_le D
  let G' := G.induce (S : Set V)
  have hG'_cf : G'.CliqueFree 3 := hcf.comap (Embedding.induce (S : Set V)).isContained
  have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hcard_S : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have hG'_le : G'.fractionalChromaticNumber ≤
      (Real.sqrt 2 + δ) * Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
    by_cases hS_small : S.card < n₀'
    · have h1 : G'.fractionalChromaticNumber ≤ (S.card : ℝ) := by
        simpa [hcard_S] using G'.fractionalChromaticNumber_le_card
      have h2 : (S.card : ℝ) ≤ (n₀' : ℝ) := by exact_mod_cast hS_small.le
      exact h1.trans (h2.trans ((le_max_right _ _).trans htarget_le_n))
    · push Not at hS_small
      obtain ⟨p, hp, hcov⟩ := hD G' hG'_cf
      have hcov' : ∀ u : (S : Set V), 0 < G'.degree u →
          c * (Real.log (G'.degree u) / (G'.degree u : ℝ)) ≤ G'.indepVertexProb p u := by
        intro u _
        simpa [h1c_eq] using hcov u (hS_deg u)
      have hKP := hn₀ G' (hn₀_le_n₀'.trans (hS_small.trans (le_of_eq hcard_S.symm))) hG'_cf
        ⟨p, hp, hcov'⟩
      have hratio_le : (Real.sqrt (2 / c) + ε) *
            Real.sqrt ((Fintype.card (S : Set V) : ℝ) / Real.log (Fintype.card (S : Set V) : ℝ)) ≤
          (Real.sqrt 2 + δ) *
            Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
        have hS3 : (3 : ℝ) ≤ (Fintype.card (S : Set V) : ℝ) := by
          rw [hcard_S]
          exact_mod_cast hn₀'_ge3.trans hS_small
        have hS_le : (Fintype.card (S : Set V) : ℝ) ≤ (Fintype.card V : ℝ) := by
          rw [hcard_S]
          exact_mod_cast hS_le_V
        have hmono_S := div_log_mono (exp_one_lt_three.le.trans hS3) hS_le
        exact mul_le_mul hsqrt_le (Real.sqrt_le_sqrt hmono_S) (Real.sqrt_nonneg _) (by positivity)
      exact hKP.trans hratio_le
  have hD_le : (D : ℝ) + 1 ≤
      (Real.sqrt 2 + δ) * Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) :=
    (le_max_left _ _).trans htarget_le_n
  exact hpeel.trans (max_le hG'_le hD_le)

private noncomputable def vertexBoundSlack (n : ℕ) : ℝ :=
  if 2 ≤ n then
    max 0 (maxTriangleFreeFractionalChromaticNumberByVertices n /
      Real.sqrt ((n : ℝ) / Real.log n) - Real.sqrt 2)
  else 0

private lemma vertexBoundSlack_nonneg (n : ℕ) : 0 ≤ vertexBoundSlack n := by
  dsimp only [vertexBoundSlack]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma tendsto_vertexBoundSlack :
    Filter.Tendsto vertexBoundSlack Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact Filter.Eventually.of_forall fun n ↦ ha.trans_le (vertexBoundSlack_nonneg n)
  · obtain ⟨N, hN2, hN⟩ := eventually_fractionalChromaticNumber_le_sqrt_two_mul (half_pos hb)
    refine Filter.eventually_atTop.mpr ⟨max N 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hnN : N ≤ n := (le_max_left N 2).trans hn
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / Real.log n) := by
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos (by linarith)))
    obtain ⟨G, hcf, hG_eq⟩ := exists_cliqueFree_three_eq_maxTriangleFreeByVertices n
    classical
    have hbound := hN G (by simpa using hnN) hcf
    rw [hG_eq, Fintype.card_fin] at hbound
    have hdiv : maxTriangleFreeFractionalChromaticNumberByVertices n /
        Real.sqrt ((n : ℝ) / Real.log n) ≤ Real.sqrt 2 + b / 2 :=
      (div_le_iff₀ hsqrt_pos).mpr hbound
    have hslack_le : vertexBoundSlack n ≤ b / 2 := by
      simp only [vertexBoundSlack, hn2, ↓reduceIte, max_le_iff]
      exact ⟨(half_pos hb).le, by linarith⟩
    exact hslack_le.trans_lt (half_lt_self hb)

/-- **Universal $o(1)$-rate vertex-count bound (`thm:main3`, confirming `con:fractionalcoloring`)**:
there exists `η : ℕ → ℝ` with `0 ≤ η n` and `η n → 0` as `n → ∞` such that the maximum fractional
chromatic number `maxTriangleFreeFractionalChromaticNumberByVertices n` among all $n$-vertex
triangle-free graphs ($n \ge 2$) is at most `(√2 + η n) * √(n / Real.log n)`. -/
theorem maxTriangleFreeByVertices_le_sqrt_two_add_o_one :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ n : ℕ, 0 ≤ η n) ∧
      ∀ {n : ℕ}, 2 ≤ n →
        maxTriangleFreeFractionalChromaticNumberByVertices n ≤
          (Real.sqrt 2 + η n) * Real.sqrt ((n : ℝ) / Real.log n) := by
  refine ⟨vertexBoundSlack, tendsto_vertexBoundSlack, vertexBoundSlack_nonneg, fun {n} hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / Real.log n) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos (by linarith)))
  have hle : maxTriangleFreeFractionalChromaticNumberByVertices n /
      Real.sqrt ((n : ℝ) / Real.log n) - Real.sqrt 2 ≤ vertexBoundSlack n := by
    simp only [vertexBoundSlack, hn, ↓reduceIte]
    exact le_max_right _ _
  have hdiv : maxTriangleFreeFractionalChromaticNumberByVertices n /
      Real.sqrt ((n : ℝ) / Real.log n) ≤ Real.sqrt 2 + vertexBoundSlack n := by linarith
  exact (div_le_iff₀ hsqrt_pos).mp hdiv

/-- **Graph-indexed $o(1)$-rate vertex-count bound (`thm:main3`)**: there exists `η : ℕ → ℝ` with
`0 ≤ η n` and `η n → 0` as `n → ∞` such that every finite triangle-free graph `G` on `n ≥ 2`
vertices satisfies `G.fractionalChromaticNumber ≤ (√2 + η n) * √(n / Real.log n)`. -/
theorem fractionalChromaticNumber_le_sqrt_two_add_o_one :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ n : ℕ, 0 ≤ η n) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ Fintype.card V → G.CliqueFree 3 →
        G.fractionalChromaticNumber ≤
          (Real.sqrt 2 + η (Fintype.card V)) *
            Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V)) := by
  obtain ⟨η, hη_lim, hη_nn, hmax⟩ := maxTriangleFreeByVertices_le_sqrt_two_add_o_one
  exact ⟨η, hη_lim, hη_nn, fun {V} _ G _ hn hcf ↦
    (fractionalChromaticNumber_le_maxTriangleFreeByVertices hcf).trans (hmax hn)⟩

end VertexBound

/-! ### 3. Edge-Count Fractional Chromatic Bound (`thm:edgebound`) -/

section EdgeBound

private lemma support_eq_pos_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.support = {v : V | 0 < G.degree v} := by
  ext v
  simp only [Set.mem_ofPred_eq, G.degree_pos, G.mem_support_iff_not_isIsolated]

private lemma card_pos_degree_le_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card {v : V | 0 < G.degree v} ≤ 2 * G.edgeFinset.card := by
  classical
  let H := G.induce G.support
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [G.card_edgeFinset_induce_support] at hsum
  have h1 : Fintype.card G.support ≤ ∑ v : G.support, H.degree v := by
    calc
      Fintype.card G.support = ∑ _v : G.support, 1 := by simp
      _ ≤ ∑ v : G.support, H.degree v := Finset.sum_le_sum fun v _ ↦ by
          obtain ⟨w, hw⟩ := G.mem_support.mp v.2
          exact Finset.card_pos.mpr ⟨⟨w, G.mem_support.mpr ⟨v.1, hw.symm⟩⟩,
            (H.mem_neighborFinset v _).mpr hw⟩
  have hcard_eq : Fintype.card {v : V | 0 < G.degree v} = Fintype.card G.support :=
    Fintype.card_congr
      { toFun := fun v ↦ ⟨v.1, (support_eq_pos_degree G).symm ▸ v.2⟩
        invFun := fun v ↦ ⟨v.1, (support_eq_pos_degree G) ▸ v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  omega

private lemma completeBipartiteGraph_cliqueFree_three {V W : Type*} :
    (completeBipartiteGraph V W).CliqueFree 3 := by
  rintro t ⟨hcl, hcard⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < t.card)
  have h1 := hcl ha hb hab
  have h2 := hcl ha hc hac
  have h3 := hcl hb hc hbc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp [completeBipartiteGraph] at h1 h2 h3

private lemma card_edgeFinset_completeBipartiteGraph_fin_one (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin m)).edgeFinset.card = m := by
  have henc := SimpleGraph.encard_edgeSet_completeBipartiteGraph (W₁ := Fin 1) (W₂ := Fin m)
  rw [← (completeBipartiteGraph (Fin 1) (Fin m)).coe_edgeFinset,
    Set.encard_coe_eq_coe_finsetCard] at henc
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_one, one_mul] at henc
  exact_mod_cast henc

private lemma iso_card_edgeFinset_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  have hmap : ∀ x : Sym2 V, Sym2.map e x ∈ H.edgeFinset ↔ x ∈ G.edgeFinset := by
    intro x
    induction x using Sym2.ind with
    | _ u v => simp [mem_edgeFinset, e.map_rel_iff]
  have hsymm : ∀ y : Sym2 W, Sym2.map e.symm y ∈ G.edgeFinset ↔ y ∈ H.edgeFinset := by
    intro y
    induction y using Sym2.ind with
    | _ u v => simp [mem_edgeFinset, e.symm.map_rel_iff]
  have he : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map e x, (hmap x).mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map e.symm y, (hsymm y).mpr hy⟩
      left_inv := fun ⟨x, _⟩ ↦ by ext; simp [Sym2.map_map]
      right_inv := fun ⟨y, _⟩ ↦ by ext; simp [Sym2.map_map] }
  simpa only [Fintype.card_coe] using Fintype.card_congr he

/-- Maximum fractional chromatic number among finite triangle-free simple graphs with `m` edges. -/
noncomputable def maxTriangleFreeFractionalChromaticNumberByEdges (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.CliqueFree 3 ∧ G.edgeFinset.card = m ∧ G.fractionalChromaticNumber = r}

private lemma mem_edgeSpectrum_of_exists_fin (m : ℕ) :
    ∃ G : SimpleGraph (Fin (1 + m)), ∃ (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ G.edgeFinset.card = m := by
  classical
  let K := completeBipartiteGraph (Fin 1) (Fin m)
  let e0 : Fin (Fintype.card (Fin 1 ⊕ Fin m)) ≃ Fin 1 ⊕ Fin m :=
    (Fintype.equivFin (Fin 1 ⊕ Fin m)).symm
  let e1 : Fin (1 + m) ≃ Fin (Fintype.card (Fin 1 ⊕ Fin m)) :=
    finCongr (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
  let e' : Fin (1 + m) ≃ Fin 1 ⊕ Fin m := e1.trans e0
  let G : SimpleGraph (Fin (1 + m)) := K.comap e'
  let iso : G ≃g K := ⟨e', Iff.rfl⟩
  refine ⟨G, inferInstance, cliqueFree_comap_equiv iso completeBipartiteGraph_cliqueFree_three, ?_⟩
  rw [iso_card_edgeFinset_eq iso, card_edgeFinset_completeBipartiteGraph_fin_one m]

private lemma bddAbove_edgeSpectrum (m : ℕ) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ G.edgeFinset.card = m ∧ G.fractionalChromaticNumber = r} := by
  refine ⟨max 1 (2 * (m : ℝ)), ?_⟩
  rintro _ ⟨n, G, dG, -, hm, rfl⟩
  let _ : DecidableRel G.Adj := dG
  rcases eq_or_ne m 0 with rfl | hm0
  · have hbot : G = ⊥ := by
      rw [eq_bot_iff_forall_not_adj]
      intro u v hadj
      have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
    subst hbot
    rcases isEmpty_or_nonempty (Fin n) with hE | hNE
    · rw [(⊥ : SimpleGraph (Fin n)).fractionalChromaticNumber_of_isEmpty]
      exact zero_le_one.trans (le_max_left _ _)
    · rw [fractionalChromaticNumber_bot_of_nonempty]
      exact le_max_left _ _
  · have hpos_v : ∃ v : Fin n, 0 < G.degree v := by
      by_contra! h
      have hsum0 : ∑ v : Fin n, G.degree v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (h v)
      rw [G.sum_degrees_eq_twice_card_edges, hm] at hsum0
      omega
    obtain ⟨v₀, hv₀⟩ := hpos_v
    rw [G.fractionalChromaticNumber_eq_induce_pos_degree ⟨v₀, hv₀⟩]
    have hcard_le := (G.induce {v : Fin n | 0 < G.degree v}).fractionalChromaticNumber_le_card
    have hle2m : (Fintype.card {v : Fin n | 0 < G.degree v} : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast hm ▸ card_pos_degree_le_two_mul_card_edgeFinset G
    exact hcard_le.trans (hle2m.trans (le_max_right _ _))

/-- Every finite triangle-free simple graph `G` satisfies
`G.fractionalChromaticNumber ≤ maxTriangleFreeFractionalChromaticNumberByEdges` at
`G.edgeFinset.card`. -/
theorem fractionalChromaticNumber_le_maxTriangleFreeByEdges
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    G.fractionalChromaticNumber ≤
      maxTriangleFreeFractionalChromaticNumberByEdges G.edgeFinset.card := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
  have hcf' : (G.comap e).CliqueFree 3 := cliqueFree_comap_equiv iso hcf
  have hm' : (G.comap e).edgeFinset.card = G.edgeFinset.card := iso_card_edgeFinset_eq iso
  rw [← iso.fractionalChromaticNumber_eq]
  exact le_csSup (bddAbove_edgeSpectrum G.edgeFinset.card)
    ⟨Fintype.card V, G.comap e, inferInstance, hcf', hm', rfl⟩

/-- **Threshold form of the edge-count bound (`thm:edgebound`)**: for every `ε > 0`, there exists
`M ≥ 2` such that every finite triangle-free graph `G` with `m = G.edgeFinset.card ≥ M` edges
satisfies `G.fractionalChromaticNumber ≤ (18^(1/3) + ε) * m^(1/3) / (Real.log m)^(2/3)`. -/
theorem eventually_fractionalChromaticNumber_le_edgebound {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      M ≤ G.edgeFinset.card → G.CliqueFree 3 →
      G.fractionalChromaticNumber ≤
        ((18 : ℝ) ^ (1 / 3 : ℝ) + ε) *
          ((G.edgeFinset.card : ℝ) ^ (1 / 3 : ℝ) /
            (Real.log (G.edgeFinset.card : ℝ)) ^ (2 / 3 : ℝ)) := by
  have h18_pos : (0 : ℝ) < (18 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hT_pos : 0 < (18 : ℝ) ^ (1 / 3 : ℝ) + ε := add_pos h18_pos hε
  let c₁ : ℝ := 1 / ((18 : ℝ) ^ (1 / 3 : ℝ) + ε)
  have hc₁_pos : 0 < c₁ := one_div_pos.mpr hT_pos
  have hc₁_lt : c₁ < 1 / (18 : ℝ) ^ (1 / 3 : ℝ) :=
    one_div_lt_one_div_of_lt h18_pos (lt_add_of_pos_right _ hε)
  have hc₁_cube : 18 * c₁ ^ 3 < 1 := by
    have hpow : c₁ ^ 3 < (1 / (18 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hc₁_lt hc₁_pos.le (by norm_num)
    have hcube : (1 / (18 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 1 / 18 := by
      rw [div_pow, one_pow, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hcube] at hpow
    linarith
  let θ : ℝ := max (1 / 2) ((1 + Real.sqrt (18 * c₁ ^ 3)) / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_lt_one : θ < 1 := by
    have hsqrt_lt : Real.sqrt (18 * c₁ ^ 3) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    exact max_lt (by norm_num) (by linarith)
  have h18_le_θ2 : 18 * c₁ ^ 3 ≤ θ ^ 2 := by
    have hsq_lt : Real.sqrt (18 * c₁ ^ 3) < θ := by
      have hsqrt_lt : Real.sqrt (18 * c₁ ^ 3) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
      exact (by linarith : Real.sqrt (18 * c₁ ^ 3) <
        (1 + Real.sqrt (18 * c₁ ^ 3)) / 2).trans_le (le_max_right _ _)
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_lt.le 2
    rwa [Real.sq_sqrt (by positivity)] at hle
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_shearerFunc_div_log_div).1 θ hθ_lt_one)
  let X_lim : ℝ := max 3 (max X₀ (Real.exp 1))
  have hlog_rpow_lim : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / 3 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hlog_rpow_lim (9 * c₁ / θ))
  let M₀ : ℝ := max (X_lim ^ 3) (max Y₀ (Real.exp 1))
  refine ⟨max 2 (Nat.ceil M₀), le_max_left 2 _, fun {V} _ G _ hm hcf ↦ ?_⟩
  have hm2 : 2 ≤ G.edgeFinset.card := (le_max_left 2 _).trans hm
  let m : ℝ := (G.edgeFinset.card : ℝ)
  have hm_ge_M₀ : M₀ ≤ m := by
    dsimp only [m]
    exact (Nat.le_ceil M₀).trans (by exact_mod_cast (le_max_right 2 _).trans hm)
  have hm_ge_Xlim3 : X_lim ^ 3 ≤ m := (le_max_left _ _).trans hm_ge_M₀
  have hm_ge_Y₀ : Y₀ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge_M₀
  have hm_ge_exp1 : Real.exp 1 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge_M₀
  have hm_ge_3 : 3 ≤ X_lim := le_max_left _ _
  have hm_ge_27 : 27 ≤ m := by
    have h27 : (27 : ℝ) ≤ X_lim ^ 3 := by
      have hpow := pow_le_pow_left₀ (by norm_num) hm_ge_3 3
      norm_num at hpow
      exact hpow
    exact h27.trans hm_ge_Xlim3
  have hm_pos : 0 < m := by linarith
  have hlogm_ge1 : 1 ≤ Real.log m := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hm_ge_exp1
  have hlogm_pos : 0 < Real.log m := lt_of_lt_of_le zero_lt_one hlogm_ge1
  have hm13_pos : 0 < m ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hXlim_le_m13 : X_lim ≤ m ^ (1 / 3 : ℝ) := by
    have h1 : (X_lim ^ 3) ^ (1 / 3 : ℝ) ≤ m ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hm_ge_Xlim3 (by norm_num)
    have hX_nonneg : 0 ≤ X_lim := by linarith
    rw [← Real.rpow_natCast X_lim 3, ← Real.rpow_mul hX_nonneg] at h1
    simpa using h1
  have hm13_ge_X₀ : X₀ ≤ m ^ (1 / 3 : ℝ) := ((le_max_left _ _).trans (le_max_right 3 _)).trans
    hXlim_le_m13
  have hm13_ge_exp1 : Real.exp 1 ≤ m ^ (1 / 3 : ℝ) :=
    ((le_max_right _ _).trans (le_max_right 3 _)).trans hXlim_le_m13
  have hlogm13_eq : Real.log (m ^ (1 / 3 : ℝ)) = Real.log m / 3 := by
    rw [Real.log_rpow hm_pos]
    ring
  have hlogm13_ge1 : 1 ≤ Real.log (m ^ (1 / 3 : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hm13_ge_exp1
  have hf_m13 : θ * (Real.log (m ^ (1 / 3 : ℝ)) / m ^ (1 / 3 : ℝ)) ≤
      shearerFunc (m ^ (1 / 3 : ℝ)) := by
    have hlog_pos : 0 < Real.log (m ^ (1 / 3 : ℝ)) := lt_of_lt_of_le zero_lt_one hlogm13_ge1
    have hq_pos : 0 < Real.log (m ^ (1 / 3 : ℝ)) / m ^ (1 / 3 : ℝ) := div_pos hlog_pos hm13_pos
    have hrat := (hX₀ (m ^ (1 / 3 : ℝ)) hm13_ge_X₀).le
    calc
      θ * (Real.log (m ^ (1 / 3 : ℝ)) / m ^ (1 / 3 : ℝ))
          ≤ (shearerFunc (m ^ (1 / 3 : ℝ)) /
              (Real.log (m ^ (1 / 3 : ℝ)) / m ^ (1 / 3 : ℝ))) *
            (Real.log (m ^ (1 / 3 : ℝ)) / m ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hrat hq_pos.le
      _ = shearerFunc (m ^ (1 / 3 : ℝ)) := div_mul_cancel₀ _ hq_pos.ne'
  have hsum_pos : 0 < ∑ v : V, G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  have hv₀_ex : ∃ v₀ : V, 0 < G.degree v₀ := by
    by_contra! h
    have hsum0 : ∑ v : V, G.degree v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (h v)
    omega
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  rw [G.fractionalChromaticNumber_eq_induce_pos_degree ⟨v₀, hv₀⟩]
  classical
  let W := {v : V | 0 < G.degree v}
  let G' := G.induce W
  have hG'_cf : G'.CliqueFree 3 := hcf.comap (Embedding.induce W).isContained
  have hG'_deg_pos : ∀ u : W, 0 < G'.degree u := by
    intro u
    rw [← G'.card_neighborFinset_eq_degree u, Finset.card_pos]
    have hu_deg : 0 < G.degree u.1 := u.2
    rw [← G.card_neighborFinset_eq_degree u.1, Finset.card_pos] at hu_deg
    obtain ⟨w, hw⟩ := hu_deg
    rw [G.mem_neighborFinset] at hw
    have hw_deg : 0 < G.degree w :=
      Finset.card_pos.mpr ⟨u.1, (G.mem_neighborFinset w u.1).mpr hw.symm⟩
    exact ⟨⟨w, hw_deg⟩, (G'.mem_neighborFinset u ⟨w, hw_deg⟩).mpr hw⟩
  have hG'_edges : G'.edgeFinset.card = G.edgeFinset.card := by
    have hss : W = G.support := (support_eq_pos_degree G).symm
    have hcard_supp : (G.induce G.support).edgeFinset.card = G.edgeFinset.card :=
      G.card_edgeFinset_induce_support
    let e : G' ≃g G.induce G.support :=
      { toFun := fun u ↦ ⟨u.1, hss ▸ u.2⟩
        invFun := fun u ↦ ⟨u.1, hss.symm ▸ u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [iso_card_edgeFinset_eq e, hcard_supp]
  have hm'_pos : 0 < G'.edgeFinset.card := by omega
  obtain ⟨p₁, hp₁, hcov₁⟩ := exists_indepProb_ge_shearerFunc_degree hG'_cf
  obtain ⟨p₂, hp₂, hcov₂⟩ := exists_indepProb_ge_shearerFunc_weighted hG'_cf
    (w := fun u : W ↦ (G'.degree u : ℝ)) (fun u ↦ Nat.cast_pos.mpr (hG'_deg_pos u))
  obtain ⟨p₃, hp₃, hcov₃⟩ := exists_indepProb_degree_weighted_neighborhood hG'_cf hm'_pos
  let p₂₃ : G'.indepSets → ℝ := (1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • p₃
  have hp₂₃ : ProbabilityTheory.IsProbDist p₂₃ :=
    isProbDist_convex_comb hp₂ hp₃ (by norm_num) (by norm_num) (by norm_num)
  let p : G'.indepSets → ℝ := (1 / 3 : ℝ) • p₁ + (2 / 3 : ℝ) • p₂₃
  have hp : ProbabilityTheory.IsProbDist p :=
    isProbDist_convex_comb hp₁ hp₂₃ (by norm_num) (by norm_num) (by norm_num)
  let q : ℝ := c₁ * ((Real.log m) ^ (2 / 3 : ℝ) / m ^ (1 / 3 : ℝ))
  have hq_pos : 0 < q := mul_pos hc₁_pos (div_pos (Real.rpow_pos_of_pos hlogm_pos _) hm13_pos)
  have hinv_q : 1 / q =
      ((18 : ℝ) ^ (1 / 3 : ℝ) + ε) *
        (m ^ (1 / 3 : ℝ) / (Real.log m) ^ (2 / 3 : ℝ)) := by
    dsimp only [q, c₁]
    have hm13_ne : m ^ (1 / 3 : ℝ) ≠ 0 := hm13_pos.ne'
    have hlog23_ne : (Real.log m) ^ (2 / 3 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hlogm_pos _).ne'
    have hT_ne : (18 : ℝ) ^ (1 / 3 : ℝ) + ε ≠ 0 := hT_pos.ne'
    field_simp [hm13_ne, hlog23_ne, hT_ne]
  suffices hcov : ∀ u : W, q ≤ G'.indepVertexProb p u by
    simpa [hinv_q, m] using fractionalChromaticNumber_le_inv_of_indepProb hp hq_pos hcov
  intro u
  let S : ℝ := ∑ w ∈ G'.neighborFinset u, (G'.degree w : ℝ)
  let d : ℝ := (G'.degree u : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (hG'_deg_pos u)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmix :
      (1 / 3 : ℝ) * shearerFunc d + (1 / 3 : ℝ) * shearerFunc (S / d) +
          (1 / 3 : ℝ) * (S / (2 * m)) ≤
        G'.indepVertexProb p u := by
    have h1 := hcov₁ u
    have h2 := hcov₂ u
    have h3 := hcov₃ u
    rw [hG'_edges] at h3
    have hexp : G'.indepVertexProb p u =
        (1 / 3 : ℝ) * G'.indepVertexProb p₁ u + (1 / 3 : ℝ) * G'.indepVertexProb p₂ u +
          (1 / 3 : ℝ) * G'.indepVertexProb p₃ u := by
      simp only [p, p₂₃, indepVertexProb_add, indepVertexProb_smul]
      ring
    linarith
  have h_small_branch : (1 / 3 : ℝ) * shearerFunc (m ^ (1 / 3 : ℝ)) ≥ q := by
    have hlog13_ge : 9 * c₁ / θ ≤ (Real.log m) ^ (1 / 3 : ℝ) := hY₀ m hm_ge_Y₀
    have hmul_log : 9 * c₁ * (Real.log m) ^ (2 / 3 : ℝ) ≤ θ * Real.log m := by
      have hmul := mul_le_mul_of_nonneg_right hlog13_ge
        (Real.rpow_nonneg hlogm_pos.le (2 / 3 : ℝ))
      have hrpow_sum : (Real.log m) ^ (1 / 3 : ℝ) * (Real.log m) ^ (2 / 3 : ℝ) = Real.log m := by
        rw [← Real.rpow_add hlogm_pos]
        norm_num
      rw [hrpow_sum] at hmul
      calc
        9 * c₁ * (Real.log m) ^ (2 / 3 : ℝ)
            = θ * (9 * c₁ / θ * (Real.log m) ^ (2 / 3 : ℝ)) := by
              have hθ_ne : θ ≠ 0 := hθ_pos.ne'
              field_simp
        _ ≤ θ * Real.log m := mul_le_mul_of_nonneg_left hmul hθ_pos.le
    calc
      q = (9 * c₁ * (Real.log m) ^ (2 / 3 : ℝ)) / (9 * m ^ (1 / 3 : ℝ)) := by
            dsimp only [q]; ring
      _ ≤ (θ * Real.log m) / (9 * m ^ (1 / 3 : ℝ)) :=
            div_le_div_of_nonneg_right hmul_log (by positivity)
      _ = (1 / 3 : ℝ) * (θ * (Real.log (m ^ (1 / 3 : ℝ)) / m ^ (1 / 3 : ℝ))) := by
            rw [hlogm13_eq]; ring
      _ ≤ (1 / 3 : ℝ) * shearerFunc (m ^ (1 / 3 : ℝ)) := by
            linarith [hf_m13]
  by_cases hd_small : d < m ^ (1 / 3 : ℝ)
  · have hanti : shearerFunc (m ^ (1 / 3 : ℝ)) ≤ shearerFunc d :=
      antitoneOn_shearerFunc hd_pos.le hm13_pos.le hd_small.le
    have h2_nn : 0 ≤ (1 / 3 : ℝ) * shearerFunc (S / d) :=
      mul_nonneg (by norm_num) (shearerFunc_nonneg _)
    have h3_nn : 0 ≤ (1 / 3 : ℝ) * (S / (2 * m)) := by positivity
    linarith
  · push Not at hd_small
    by_cases hSd_small : S / d < m ^ (1 / 3 : ℝ)
    · have hanti : shearerFunc (m ^ (1 / 3 : ℝ)) ≤ shearerFunc (S / d) :=
        antitoneOn_shearerFunc (div_nonneg hS_nonneg hd_pos.le) hm13_pos.le hSd_small.le
      have h1_nn : 0 ≤ (1 / 3 : ℝ) * shearerFunc d :=
        mul_nonneg (by norm_num) (shearerFunc_nonneg _)
      have h3_nn : 0 ≤ (1 / 3 : ℝ) * (S / (2 * m)) := by positivity
      linarith
    · push Not at hSd_small
      have hS_pos : 0 < S := by
        have h1 : 0 < S / d := hm13_pos.trans_le hSd_small
        simpa using (lt_div_iff₀ hd_pos).mp h1
      have hd_ge_X₀ : X₀ ≤ d := hm13_ge_X₀.trans hd_small
      have hSd_ge_X₀ : X₀ ≤ S / d := hm13_ge_X₀.trans hSd_small
      have hd_ge_e : Real.exp 1 ≤ d := hm13_ge_exp1.trans hd_small
      have hSd_ge_e : Real.exp 1 ≤ S / d := hm13_ge_exp1.trans hSd_small
      have hf_d : (θ / 3) * (Real.log m / d) ≤ shearerFunc d := by
        have hlogd_pos : 0 < Real.log d := lt_of_lt_of_le zero_lt_one
          (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hd_ge_e)
        have hq_d : 0 < Real.log d / d := div_pos hlogd_pos hd_pos
        have hrat := (hX₀ d hd_ge_X₀).le
        have hlog_mono : Real.log m / 3 ≤ Real.log d :=
          hlogm13_eq ▸ Real.log_le_log hm13_pos hd_small
        calc
          (θ / 3) * (Real.log m / d) = θ * ((Real.log m / 3) / d) := by ring
          _ ≤ θ * (Real.log d / d) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_mono hd_pos.le) hθ_pos.le
          _ ≤ (shearerFunc d / (Real.log d / d)) * (Real.log d / d) :=
              mul_le_mul_of_nonneg_right hrat hq_d.le
          _ = shearerFunc d := div_mul_cancel₀ _ hq_d.ne'
      have hf_Sd : (θ / 3) * (Real.log m / (S / d)) ≤ shearerFunc (S / d) := by
        have hSd_pos : 0 < S / d := div_pos hS_pos hd_pos
        have hlogSd_pos : 0 < Real.log (S / d) := lt_of_lt_of_le zero_lt_one
          (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hSd_ge_e)
        have hq_Sd : 0 < Real.log (S / d) / (S / d) := div_pos hlogSd_pos hSd_pos
        have hrat := (hX₀ (S / d) hSd_ge_X₀).le
        have hlog_mono : Real.log m / 3 ≤ Real.log (S / d) :=
          hlogm13_eq ▸ Real.log_le_log hm13_pos hSd_small
        calc
          (θ / 3) * (Real.log m / (S / d)) = θ * ((Real.log m / 3) / (S / d)) := by ring
          _ ≤ θ * (Real.log (S / d) / (S / d)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hlog_mono hSd_pos.le) hθ_pos.le
          _ ≤ (shearerFunc (S / d) / (Real.log (S / d) / (S / d))) *
              (Real.log (S / d) / (S / d)) := mul_le_mul_of_nonneg_right hrat hq_Sd.le
          _ = shearerFunc (S / d) := div_mul_cancel₀ _ hq_Sd.ne'
      let a : ℝ := (θ / 3) * (Real.log m / d)
      let b : ℝ := (θ / 3) * (Real.log m / (S / d))
      let c : ℝ := S / (2 * m)
      have ha : 0 ≤ a := by positivity
      have hb : 0 ≤ b := by positivity
      have hc : 0 ≤ c := by positivity
      have hamgm := rpow_one_third_mul_three_le_div_three ha hb hc
      have hprod : a * b * c = (θ ^ 2 / 18) * ((Real.log m) ^ 2 / m) := by
        dsimp only [a, b, c]
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hS_ne : S ≠ 0 := hS_pos.ne'
        have hm_ne : m ≠ 0 := hm_pos.ne'
        field_simp [hd_ne, hS_ne, hm_ne]
        ring
      have hcoeff : c₁ ^ 3 ≤ θ ^ 2 / 18 := by linarith
      have hq3 : q ^ 3 ≤ a * b * c := by
        rw [hprod]
        have hq_cube : q ^ 3 = c₁ ^ 3 * ((Real.log m) ^ 2 / m) := by
          have hlog_pow : (Real.log m ^ (2 / 3 : ℝ)) ^ 3 = (Real.log m) ^ 2 := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlogm_pos.le,
              show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hm_pow : (m ^ (1 / 3 : ℝ)) ^ 3 = m := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hm_pos.le,
              show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
          dsimp only [q]
          rw [mul_pow]
          congr 1
          rw [div_pow, hlog_pow, hm_pow]
        rw [hq_cube]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hq_le_amgm : q ≤ (a * b * c) ^ (1 / 3 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hq3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hq_pos.le] at h1
        simpa using h1
      have h_lin : (a + b + c) / 3 ≤ G'.indepVertexProb p u := by
        dsimp only [a, b, c]
        linarith
      linarith

private noncomputable def edgeBoundSlack (m : ℕ) : ℝ :=
  if 2 ≤ m then
    max 0 (maxTriangleFreeFractionalChromaticNumberByEdges m /
      ((m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ)) -
      (18 : ℝ) ^ (1 / 3 : ℝ))
  else 0

private lemma edgeBoundSlack_nonneg (m : ℕ) : 0 ≤ edgeBoundSlack m := by
  dsimp only [edgeBoundSlack]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma tendsto_edgeBoundSlack :
    Filter.Tendsto edgeBoundSlack Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact Filter.Eventually.of_forall fun m ↦ ha.trans_le (edgeBoundSlack_nonneg m)
  · obtain ⟨M, hM2, hM⟩ := eventually_fractionalChromaticNumber_le_edgebound (half_pos hb)
    refine Filter.eventually_atTop.mpr ⟨max M 2, fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := (le_max_right M 2).trans hm
    have hmM : M ≤ m := (le_max_left M 2).trans hm
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hdenom_pos : 0 < (m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ) :=
      div_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
    have hmax_le : maxTriangleFreeFractionalChromaticNumberByEdges m ≤
        ((18 : ℝ) ^ (1 / 3 : ℝ) + b / 2) *
          ((m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ)) := by
      refine csSup_le ?_ ?_
      · obtain ⟨G, dG, hcf, he⟩ := mem_edgeSpectrum_of_exists_fin m
        exact ⟨G.fractionalChromaticNumber, _, G, dG, hcf, he, rfl⟩
      · rintro _ ⟨k, G, dG, hcf, he, rfl⟩
        let _ : DecidableRel G.Adj := dG
        simpa [he] using hM G (he.symm ▸ hmM) hcf
    have hdiv : maxTriangleFreeFractionalChromaticNumberByEdges m /
        ((m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ)) ≤
        (18 : ℝ) ^ (1 / 3 : ℝ) + b / 2 :=
      (div_le_iff₀ hdenom_pos).mpr hmax_le
    have hslack_le : edgeBoundSlack m ≤ b / 2 := by
      simp only [edgeBoundSlack, hm2, ↓reduceIte, max_le_iff]
      exact ⟨(half_pos hb).le, by linarith⟩
    exact hslack_le.trans_lt (half_lt_self hb)

/-- **Universal $o(1)$-rate edge-count bound (`thm:edgebound`)**: there exists `η : ℕ → ℝ` with
`0 ≤ η m` and `η m → 0` as `m → ∞` such that `maxTriangleFreeFractionalChromaticNumberByEdges m`
for `2 ≤ m` is at most `(18^(1/3) + η m) * m^(1/3) / (Real.log m)^(2/3)`. -/
theorem maxTriangleFreeByEdges_le_eighteen_cuberoot_add_o_one :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ m : ℕ, 0 ≤ η m) ∧
      ∀ {m : ℕ}, 2 ≤ m →
        maxTriangleFreeFractionalChromaticNumberByEdges m ≤
          ((18 : ℝ) ^ (1 / 3 : ℝ) + η m) *
            ((m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ)) := by
  refine ⟨edgeBoundSlack, tendsto_edgeBoundSlack, edgeBoundSlack_nonneg, fun {m} hm ↦ ?_⟩
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdenom_pos : 0 < (m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  have hle : maxTriangleFreeFractionalChromaticNumberByEdges m /
      ((m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ)) -
      (18 : ℝ) ^ (1 / 3 : ℝ) ≤ edgeBoundSlack m := by
    simp only [edgeBoundSlack, hm, ↓reduceIte]
    exact le_max_right _ _
  have hdiv : maxTriangleFreeFractionalChromaticNumberByEdges m /
      ((m : ℝ) ^ (1 / 3 : ℝ) / (Real.log (m : ℝ)) ^ (2 / 3 : ℝ)) ≤
      (18 : ℝ) ^ (1 / 3 : ℝ) + edgeBoundSlack m := by linarith
  exact (div_le_iff₀ hdenom_pos).mp hdiv

/-- **Graph-indexed $o(1)$-rate edge-count bound (`thm:edgebound`)**: there exists `η : ℕ → ℝ` with
`0 ≤ η m` and `η m → 0` as `m → ∞` such that every finite triangle-free graph `G` with
`m = G.edgeFinset.card ≥ 2` edges satisfies
`G.fractionalChromaticNumber ≤ (18^(1/3) + η m) * m^(1/3) / (Real.log m)^(2/3)`. -/
theorem fractionalChromaticNumber_le_eighteen_cuberoot_add_o_one :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ m : ℕ, 0 ≤ η m) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.edgeFinset.card → G.CliqueFree 3 →
        G.fractionalChromaticNumber ≤
          ((18 : ℝ) ^ (1 / 3 : ℝ) + η G.edgeFinset.card) *
            ((G.edgeFinset.card : ℝ) ^ (1 / 3 : ℝ) /
              (Real.log (G.edgeFinset.card : ℝ)) ^ (2 / 3 : ℝ)) := by
  obtain ⟨η, hη_lim, hη_nn, hmax⟩ := maxTriangleFreeByEdges_le_eighteen_cuberoot_add_o_one
  exact ⟨η, hη_lim, hη_nn, fun {V} _ G _ hm hcf ↦
    (fractionalChromaticNumber_le_maxTriangleFreeByEdges G hcf).trans (hmax hm)⟩

end EdgeBound

/-! ### 4. Spectral Fractional Chromatic Bound (`thm:main4`) and Conjecture 1.7 -/

section SpectralBound

private lemma connected_fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.CliqueFree 3) :
    G.fractionalChromaticNumber ≤ 1 / shearerFunc G.adjSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  have hA_nn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  obtain ⟨u, hu_ne, hu_nn, hAu⟩ := exists_nonneg_eigenvector_realSpectralRadius hA_nn
  rw [← G.adjSpectralRadius_def] at hAu
  have hu_pos : ∀ v : V, 0 < u v := hconn.pos_of_adjMatrix_mulVec_eq_smul hu_nn hu_ne hAu
  obtain ⟨p, hp, hcov⟩ := exists_indepProb_ge_shearerFunc_weighted hcf hu_pos
  have hratio (v : V) : (∑ x ∈ G.neighborFinset v, u x) / u v = G.adjSpectralRadius := by
    have hmul : ∑ x ∈ G.neighborFinset v, u x = G.adjSpectralRadius * u v := by
      have hrow := congrFun hAu v
      simpa [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] using hrow
    rw [hmul, mul_div_cancel_right₀ _ (hu_pos v).ne']
  exact fractionalChromaticNumber_le_inv_of_indepProb hp
    (shearerFunc_pos G.adjSpectralRadius) fun v ↦ (hratio v) ▸ hcov v

/-- **Exact spectral local Shearer bound**: for every finite triangle-free simple graph `G`,
`G.fractionalChromaticNumber ≤ 1 / shearerFunc G.adjSpectralRadius`. -/
theorem fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    G.fractionalChromaticNumber ≤ 1 / shearerFunc G.adjSpectralRadius := by
  have hB_nonneg : 0 ≤ 1 / shearerFunc G.adjSpectralRadius :=
    one_div_nonneg.mpr (shearerFunc_nonneg G.adjSpectralRadius)
  refine G.fractionalChromaticNumber_le_of_forall_connectedComponent hB_nonneg fun c inst ↦ ?_
  classical
  have hconn : (G.induce c.supp).Connected := c.maximal_connected_induce_supp.prop
  have hcf_c : (G.induce c.supp).CliqueFree 3 :=
    hcf.comap (Embedding.induce c.supp).isContained
  have hle_c := connected_fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius hconn hcf_c
  have hρ_le : (G.induce c.supp).adjSpectralRadius ≤ G.adjSpectralRadius :=
    G.adjSpectralRadius_induce_le c.supp
  have hf_le : shearerFunc G.adjSpectralRadius ≤ shearerFunc (G.induce c.supp).adjSpectralRadius :=
    antitoneOn_shearerFunc (G.induce c.supp).adjSpectralRadius_nonneg G.adjSpectralRadius_nonneg
      hρ_le
  exact hle_c.trans (one_div_le_one_div_of_le (shearerFunc_pos G.adjSpectralRadius) hf_le)

/-- **Threshold form of the spectral bound (`thm:main4`)**: for every `ε > 0`, there exists
`R > 1` such that every finite triangle-free simple graph `G` with `R ≤ G.adjSpectralRadius`
satisfies `G.fractionalChromaticNumber ≤
(1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius)`. -/
theorem eventually_fractionalChromaticNumber_le_spectral_log {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
      G.fractionalChromaticNumber ≤
        (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) := by
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_inv_shearerFunc_div_div_log).2 (1 + ε) (by linarith))
  refine ⟨max R₀ 2, lt_of_lt_of_le one_lt_two (le_max_right R₀ 2), fun {V} _ G _ hcf hρ ↦ ?_⟩
  have hρ1 : 1 < G.adjSpectralRadius :=
    lt_of_lt_of_le (lt_of_lt_of_le one_lt_two (le_max_right R₀ 2)) hρ
  have hρR₀ : R₀ ≤ G.adjSpectralRadius := (le_max_left R₀ 2).trans hρ
  have hq_pos : 0 < G.adjSpectralRadius / Real.log G.adjSpectralRadius :=
    div_pos (zero_lt_one.trans hρ1) (Real.log_pos hρ1)
  have hrat : (1 / shearerFunc G.adjSpectralRadius) /
      (G.adjSpectralRadius / Real.log G.adjSpectralRadius) ≤ 1 + ε :=
    (hR₀ G.adjSpectralRadius hρR₀).le
  have hinv_le : 1 / shearerFunc G.adjSpectralRadius ≤
      (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) :=
    (div_le_iff₀ hq_pos).mp hrat
  exact (fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius G hcf).trans hinv_le

private noncomputable def spectralBoundSlack (x : ℝ) : ℝ :=
  if 1 < x then max 0 ((1 / shearerFunc x) / (x / Real.log x) - 1) else 0

private lemma spectralBoundSlack_nonneg (x : ℝ) : 0 ≤ spectralBoundSlack x := by
  dsimp only [spectralBoundSlack]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma tendsto_spectralBoundSlack :
    Filter.Tendsto spectralBoundSlack Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ max 0 ((1 / shearerFunc x) / (x / Real.log x) - 1))
      Filter.atTop (nhds (max 0 (1 - 1))) :=
    (tendsto_const_nhds.max (tendsto_inv_shearerFunc_div_div_log.sub tendsto_const_nhds))
  rw [sub_self, max_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  simp [spectralBoundSlack, hx]

/-- **Universal $o(1)$-rate spectral bound (`thm:main4`)**: there exists `η : ℝ → ℝ` with
`0 ≤ η x` and `η x → 0` as `x → ∞` such that every finite triangle-free graph `G` with
`1 < G.adjSpectralRadius` satisfies `G.fractionalChromaticNumber ≤
(1 + η G.adjSpectralRadius) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius)`. -/
theorem fractionalChromaticNumber_le_one_add_o_one_spectral_log :
    ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧ (∀ x : ℝ, 0 ≤ η x) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → 1 < G.adjSpectralRadius →
        G.fractionalChromaticNumber ≤
          (1 + η G.adjSpectralRadius) *
            (G.adjSpectralRadius / Real.log G.adjSpectralRadius) := by
  refine ⟨spectralBoundSlack, tendsto_spectralBoundSlack, spectralBoundSlack_nonneg, ?_⟩
  intro V _ G _ hcf hρ1
  have hq_pos : 0 < G.adjSpectralRadius / Real.log G.adjSpectralRadius :=
    div_pos (zero_lt_one.trans hρ1) (Real.log_pos hρ1)
  have hle : (1 / shearerFunc G.adjSpectralRadius) /
      (G.adjSpectralRadius / Real.log G.adjSpectralRadius) - 1 ≤
      spectralBoundSlack G.adjSpectralRadius := by
    simp only [spectralBoundSlack, hρ1, ↓reduceIte]
    exact le_max_right _ _
  have hdiv : (1 / shearerFunc G.adjSpectralRadius) /
      (G.adjSpectralRadius / Real.log G.adjSpectralRadius) ≤
      1 + spectralBoundSlack G.adjSpectralRadius := by linarith
  exact (fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius G hcf).trans
    ((div_le_iff₀ hq_pos).mp hdiv)

/-- **Relation to Conjecture 1.7 (`SimpleGraph.MartinssonSteinerSpectralChromaticConjecture`)**:
assuming the open integral conjecture `(G.chromaticNumber.toNat : ℝ) ≤ (1 + ε) * ρ(G) / ln ρ(G)`
for large `ρ(G)` on triangle-free graphs immediately recovers the asymptotic fractional bound proved
unconditionally in `fractionalChromaticNumber_le_inv_shearerFunc_adjSpectralRadius`. -/
theorem martinssonSteinerSpectralChromaticConjecture_implies_fractional
    (hMS : SimpleGraph.MartinssonSteinerSpectralChromaticConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
      G.fractionalChromaticNumber ≤
        (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) :=
  hMS.fractionalChromaticNumber_le hε

end SpectralBound

end Papers.arxiv_2501_00567

end
