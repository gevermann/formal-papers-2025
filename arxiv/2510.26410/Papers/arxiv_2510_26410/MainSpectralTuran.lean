module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2510_26410.Defs
public import Papers.arxiv_2510_26410.MultipartiteDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_26410.WeightedMotzkinStraus

/-!
# Main Weighted Spectral Turán Theorem and Direct Consequences (`arXiv:2510.26410`)

Formalizes Theorem 1.1 (`thm:main`) and its direct consequences from Liu and Ning, *A new
spectral Turán theorem for weighted graphs and consequences* (`arXiv:2510.26410`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_26410.thm_main_le`: weighted spectral Turán upper bound (`thm:main`).
- `Papers.arxiv_2510_26410.thm_main_eq_of_extremal`: sufficiency of `IsWeightedTuranExtremal`
  for equality in `thm:main`.
- `Papers.arxiv_2510_26410.thm_main_eq_iff`: repaired iff equality characterization for
  `thm:main` on graphs with at least one edge and nonvanishing edge weights.
- `Papers.arxiv_2510_26410.coro_liu_ning_26_le`,
  `Papers.arxiv_2510_26410.coro_liu_ning_26_eq_iff`: unweighted localized spectral Turán bound
  and equality characterization (`coro:Liu-Ning-26`).
- `Papers.arxiv_2510_26410.coro_niki_spectral_turan_edge`: Nikiforov's edge-spectral Turán
  inequality (`coro:Niki-spectral-Turan-edge`).
- `Papers.arxiv_2510_26410.coro_bradac_2022`: Bradač / Malec–Tompkins localized Turán theorem
  (`coro:Bradc2022`).
- `Papers.arxiv_2510_26410.coro_weighted_edwards_elphick`: weighted Edwards–Elphick inequality
  (`coro:weighted-Edwards-Elphick`).
- `Papers.arxiv_2510_26410.coro_weighted_cvetkovic`: weighted Cvetković inequality
  (`coro:weighted-Cvetkovic`).

## Source correspondence

Corresponds to Theorem 1.1 (`thm:main`), Corollary 1.1 (`coro:Liu-Ning-26`), Corollary 2.1
(`coro:Bradc2022`), Corollary 2.5 (`coro:Niki-spectral-Turan-edge`), Corollary 2.8
(`coro:weighted-Edwards-Elphick`), and Corollary 2.9 (`coro:weighted-Cvetkovic`) in Sections 1, 2,
3, and 4 of `arXiv:2510.26410`.

## Formalization Notes

In Theorem 1.1 (`thm:main`) of `arXiv:2510.26410`, the equality characterization omits the
hypotheses that `G` has at least one edge and nonzero edge weights `w(e) ≠ 0` on edges `e ∈ E(G)`
(without `w(e) ≠ 0`, zero-weight edges are invisible to `A(G)` and `λ(G)`). `thm_main_eq_iff`
adds `G.edgeFinset.Nonempty` and `∀ u v, G.Adj u v → w u v ≠ 0`, and `coro_liu_ning_26_eq_iff`
adds `G.edgeFinset.Nonempty`. Likewise, `coro_weighted_edwards_elphick` and
`coro_weighted_cvetkovic` make explicit `[Nonempty V]`, since on `V = Empty` one has `χ(G) = 0`
while the totalized left-hand side `1 + 0 / 0` equals `1`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix Matrix.Norms.Frobenius

/-! ### 1. Matrix, Projection, and Edge Cauchy–Schwarz Helpers -/

section Helpers

private lemma mulVec_vecMulVec_eq_smul {V : Type*} [Fintype V] (a b c : V → ℝ) :
    Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext v
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma dotProduct_complPartVec_self {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (u : V → ℝ) :
    complPartVec S u ⬝ᵥ u = u ⬝ᵥ u - partVec S u ⬝ᵥ partVec S u := by
  simp only [dotProduct, complPartVec_apply, partVec_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

private lemma partVec_dotProduct_partVec {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (u : V → ℝ) :
    partVec S u ⬝ᵥ partVec S u = ∑ v ∈ S, (u v) ^ 2 := by
  simp only [dotProduct, partVec_apply]
  calc
    ∑ v : V, (if v ∈ S then u v else 0) * (if v ∈ S then u v else 0)
        = ∑ v : V, if v ∈ S then (u v) ^ 2 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp [sq]
    _ = ∑ v ∈ S, (u v) ^ 2 := by simp

private lemma lagrange_eq_of_cs_eq {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (hcs : (∑ i ∈ s, a i * b i) ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)) :
    ∀ i ∈ s, (∑ j ∈ s, b j ^ 2) * a i = (∑ j ∈ s, a j * b j) * b i := by
  let B := ∑ j ∈ s, b j ^ 2
  let C := ∑ j ∈ s, a j * b j
  have hsum : ∑ i ∈ s, (B * a i - C * b i) ^ 2 = 0 := by
    have hexp :
        ∑ i ∈ s, (B * a i - C * b i) ^ 2 =
          B ^ 2 * (∑ i ∈ s, a i ^ 2) - 2 * B * C * C + C ^ 2 * B := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum]
      have h2 : ∑ i ∈ s, 2 * (B * a i) * (C * b i) = 2 * B * C * C := by
        dsimp only [C]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2]
    rw [hexp]
    calc
      B ^ 2 * (∑ i ∈ s, a i ^ 2) - 2 * B * C * C + C ^ 2 * B
          = B * (B * (∑ i ∈ s, a i ^ 2) - C ^ 2) := by ring
      _ = B * ((∑ i ∈ s, a i ^ 2) * B - C ^ 2) := by ring
      _ = 0 := by dsimp only [B, C]; rw [hcs]; ring
  intro i hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

private noncomputable def weightedEdgeTerm {V : Type*} (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ w u v * x u * x v, fun u v ↦ by simp only [hw u v]; ring⟩

private noncomputable def weightedEdgeLeft {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) : Sym2 V → ℝ :=
  fun e ↦ Real.sqrt (edgeCliqueFactor G e) * |Sym2.lift ⟨w, hw⟩ e|

private noncomputable def weightedEdgeRight {V : Type*} (G : SimpleGraph V)
    (x : V → ℝ) : Sym2 V → ℝ :=
  fun e ↦ Real.sqrt (Sym2.lift
    ⟨fun u v ↦ ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
      (x u) ^ 2 * (x v) ^ 2,
      fun u v ↦ by simp only [Sym2.eq_swap]; ring⟩ e)

private lemma weightedEdgeLeft_sq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    weightedEdgeLeft G w hw e ^ 2 = edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hfac := edgeCliqueFactor_nonneg hadj
    simp only [weightedEdgeLeft, mul_pow, Real.sq_sqrt hfac, sq_abs]

private lemma weightedEdgeRight_sq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (x : V → ℝ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    weightedEdgeRight G x e ^ 2 = Sym2.lift
      ⟨fun u v ↦ ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
        (x u) ^ 2 * (x v) ^ 2,
        fun u v ↦ by simp only [Sym2.eq_swap]; ring⟩ e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
      exact_mod_cast G.two_le_edgeCliqueNum_of_adj hadj
    have hnonneg :
        0 ≤ ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
          (x u) ^ 2 * (x v) ^ 2 := by
      refine mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _))
        (sq_nonneg _)
    simpa only [weightedEdgeRight, Sym2.lift_mk] using Real.sq_sqrt hnonneg

private lemma abs_weightedEdgeTerm_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (x : V → ℝ)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    |weightedEdgeTerm w hw x e| = weightedEdgeLeft G w hw e * weightedEdgeRight G x e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
      exact_mod_cast G.two_le_edgeCliqueNum_of_adj hadj
    have hcl_pos : (0 : ℝ) < G.edgeCliqueNum s(u, v) := by linarith
    have hcl1_pos : (0 : ℝ) < (G.edgeCliqueNum s(u, v) : ℝ) - 1 := by linarith
    have hfac_nonneg : 0 ≤ edgeCliqueFactor G s(u, v) := edgeCliqueFactor_nonneg hadj
    have hprod :
        edgeCliqueFactor G s(u, v) *
          (((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
            (x u) ^ 2 * (x v) ^ 2) =
          (x u * x v) ^ 2 := by
      rw [edgeCliqueFactor_def]
      field_simp [hcl_pos.ne', hcl1_pos.ne']
    simp only [weightedEdgeTerm, weightedEdgeLeft, weightedEdgeRight, Sym2.lift_mk]
    calc
      |w u v * x u * x v| = |w u v| * |x u * x v| := by rw [mul_assoc, abs_mul]
      _ = |w u v| * Real.sqrt ((x u * x v) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ = |w u v| * (Real.sqrt (edgeCliqueFactor G s(u, v)) *
            Real.sqrt (((G.edgeCliqueNum s(u, v) : ℝ) /
              ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) * (x u) ^ 2 * (x v) ^ 2)) := by
        rw [← Real.sqrt_mul hfac_nonneg, hprod]
      _ = Real.sqrt (edgeCliqueFactor G s(u, v)) * |w u v| *
            Real.sqrt (((G.edgeCliqueNum s(u, v) : ℝ) /
              ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) * (x u) ^ 2 * (x v) ^ 2) := by ring

private lemma eig_spectralRadius_cs_chain {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    {μ : ℝ} {x : V → ℝ} (hμ : |μ| = weightedSpectralRadius G w) (hx : x ⬝ᵥ x = 1)
    (heig : G.edgeWeightedAdjMatrix w *ᵥ x = μ • x) :
    let a := weightedEdgeLeft G w hw
    let b := weightedEdgeRight G x
    let f := weightedEdgeTerm w hw x
    weightedSpectralRadius G w = 2 * |∑ e ∈ G.edgeFinset, f e| ∧
      2 * |∑ e ∈ G.edgeFinset, f e| ≤ 2 * ∑ e ∈ G.edgeFinset, a e * b e ∧
      (2 * ∑ e ∈ G.edgeFinset, a e * b e) ^ 2 ≤
        (2 * ∑ e ∈ G.edgeFinset, a e ^ 2) * (2 * ∑ e ∈ G.edgeFinset, b e ^ 2) ∧
      2 * ∑ e ∈ G.edgeFinset, b e ^ 2 ≤ 1 ∧
      2 * ∑ e ∈ G.edgeFinset, a e ^ 2 = weightedTuranBound G w hw ^ 2 := by
  dsimp only
  have hdot : x ⬝ᵥ (G.edgeWeightedAdjMatrix w *ᵥ x) = μ := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx, mul_one]
  have hsum_f : μ = 2 * ∑ e ∈ G.edgeFinset, weightedEdgeTerm w hw x e := by
    rw [← hdot]
    exact dotProduct_edgeWeightedAdjMatrix_mulVec_eq_two_mul_sum G w hw x
  have hrad :
      weightedSpectralRadius G w = 2 * |∑ e ∈ G.edgeFinset, weightedEdgeTerm w hw x e| := by
    rw [← hμ, hsum_f, abs_mul, abs_of_nonneg (by norm_num)]
  have htri :
      2 * |∑ e ∈ G.edgeFinset, weightedEdgeTerm w hw x e| ≤
        2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e * weightedEdgeRight G x e := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun e he ↦ abs_weightedEdgeTerm_eq hw x he
  have hcs :
      (2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e * weightedEdgeRight G x e) ^ 2 ≤
        (2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e ^ 2) *
          (2 * ∑ e ∈ G.edgeFinset, weightedEdgeRight G x e ^ 2) := by
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset
      (weightedEdgeLeft G w hw) (weightedEdgeRight G x)
    linarith
  have hy : IsSimplexVec (fun v ↦ (x v) ^ 2) := by
    refine ⟨fun v ↦ sq_nonneg (x v), ?_⟩
    simpa only [dotProduct, ← sq] using hx
  have hms : 2 * ∑ e ∈ G.edgeFinset, weightedEdgeRight G x e ^ 2 ≤ 1 := by
    have hcongr :
        2 * ∑ e ∈ G.edgeFinset, weightedEdgeRight G x e ^ 2 =
          2 * ∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
                (x u) ^ 2 * (x v) ^ 2,
              fun u v ↦ by simp only [Sym2.eq_swap]; ring⟩ e := by
      congr 1
      exact Finset.sum_congr rfl fun e he ↦ weightedEdgeRight_sq x he
    rw [hcongr]
    exact weighted_ms_sum_le hy
  have hleft :
      2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e ^ 2 =
        weightedTuranBound G w hw ^ 2 := by
    have hcongr :
        2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e ^ 2 =
          2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
      congr 1
      exact Finset.sum_congr rfl fun e he ↦ weightedEdgeLeft_sq hw he
    have hnn :
        0 ≤ 2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e he ↦ ?_)
      induction e using Sym2.ind with
      | _ u v =>
        exact mul_nonneg (edgeCliqueFactor_nonneg (G.mem_edgeFinset.mp he)) (sq_nonneg _)
    rw [hcongr, weightedTuranBound_def, Real.sq_sqrt hnn]
  exact ⟨hrad, htri, hcs, hms, hleft⟩

end Helpers

/-! ### 2. Main Weighted Spectral Turán Theorem (`thm:main`) -/

section MainTheorem

/-- **Main theorem, upper bound (`thm:main`)**: for any finite simple graph `G` with symmetric
edge weights `w`,
`weightedSpectralRadius G w ≤ √(2 ∑_{e ∈ E(G)} ((cl(e) - 1) / cl(e)) w(e)^2)`. -/
theorem thm_main_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    weightedSpectralRadius G w ≤ weightedTuranBound G w hw := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [weightedSpectralRadius_isEmpty]
    exact weightedTuranBound_nonneg G w hw
  · obtain ⟨μ, x, hμ, hx, heig⟩ := exists_unit_eigenvector_weightedSpectralRadius G hw
    obtain ⟨hrad, htri, hcs, hms, hleft⟩ := eig_spectralRadius_cs_chain G hw hμ hx heig
    have hsum_a_nn : 0 ≤ 2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq1 :
        weightedSpectralRadius G w ^ 2 ≤
          (2 * ∑ e ∈ G.edgeFinset,
            weightedEdgeLeft G w hw e * weightedEdgeRight G x e) ^ 2 := by
      rw [hrad]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) htri 2
    have hsq2 :
        (2 * ∑ e ∈ G.edgeFinset, weightedEdgeLeft G w hw e ^ 2) *
            (2 * ∑ e ∈ G.edgeFinset, weightedEdgeRight G x e ^ 2) ≤
          weightedTuranBound G w hw ^ 2 := by
      rw [← hleft]
      exact (mul_le_mul_of_nonneg_left hms hsum_a_nn).trans_eq (mul_one _)
    have hsq_bound : weightedSpectralRadius G w ^ 2 ≤ weightedTuranBound G w hw ^ 2 :=
      hsq1.trans (hcs.trans hsq2)
    rw [weightedTuranBound_def]
    refine Real.le_sqrt_of_sq_le ?_
    rwa [weightedTuranBound_def, Real.sq_sqrt (by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e he ↦ ?_)
      induction e using Sym2.ind with
      | _ u v =>
        exact mul_nonneg (edgeCliqueFactor_nonneg (G.mem_edgeFinset.mp he)) (sq_nonneg _))]
      at hsq_bound

/-- **Main theorem, equality sufficiency (`thm:main`)**: if `(G, w)` satisfies
`IsWeightedTuranExtremal G w`, then equality holds in `thm_main_le`. -/
theorem thm_main_eq_of_extremal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hext : IsWeightedTuranExtremal G w) :
    weightedSpectralRadius G w = weightedTuranBound G w hw := by
  rcases hext with ⟨r, P, u, σ, hr2, hP, hσ, hA, hnorm⟩
  by_cases hA0 : G.edgeWeightedAdjMatrix w = 0
  · have hrad0 : weightedSpectralRadius G w = 0 := by
      rw [weightedSpectralRadius_def, hA0, Matrix.realSpectralRadius_zero]
    have hw0 : ∀ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e = 0 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp he
        have h0 := congrFun (congrFun hA0 a) b
        simpa [SimpleGraph.edgeWeightedAdjMatrix_apply, hadj] using h0
    have hbd0 : weightedTuranBound G w hw = 0 := by
      rw [weightedTuranBound_def]
      have hsum0 :
          ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 = 0 :=
        Finset.sum_eq_zero fun e he ↦ by rw [hw0 e he]; ring
      rw [hsum0, mul_zero, Real.sqrt_zero]
    exact hrad0.trans hbd0.symm
  · have hu0 : u ≠ 0 := by
      intro hu
      apply hA0
      rw [hA, hu]
      ext a b
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, partVec_apply,
        complPartVec_apply, Pi.zero_apply, ite_self, mul_zero, Finset.sum_const_zero,
        smul_eq_mul, Matrix.zero_apply]
    have hsupp : ∀ v, (∀ i : Fin r, v ∉ P i) → u v = 0 := by
      intro v hv
      have hv_supp : v ∉ G.support := by
        rw [← hP.2.2.1, Set.mem_iUnion]
        push Not
        exact hv
      obtain ⟨x₀, y₀, hxy0⟩ : ∃ a b, G.edgeWeightedAdjMatrix w a b ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA0 (Matrix.ext fun a b ↦ hall a b)
      have hxy' := hxy0
      rw [hA, Matrix.smul_apply, smul_eq_mul,
        sum_vecMulVec_partVec_complPartVec_apply hP.2.1] at hxy'
      split_ifs at hxy' with hex
      · rcases hex with ⟨i₀, hx₀, _⟩
        have hux₀ : u x₀ ≠ 0 := fun h ↦ by simp [h] at hxy'
        have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
        have hnadj : ¬ G.Adj x₀ v := fun hadj ↦ hv_supp hadj.mem_support_right
        have hA_xv : G.edgeWeightedAdjMatrix w x₀ v = 0 := by
          simp [SimpleGraph.edgeWeightedAdjMatrix_apply, hnadj]
        rw [hA, Matrix.smul_apply, smul_eq_mul,
          sum_vecMulVec_partVec_complPartVec_apply hP.2.1] at hA_xv
        have hexv : ∃ i : Fin r, x₀ ∈ P i ∧ v ∉ P i := ⟨i₀, hx₀, hv i₀⟩
        simp only [hexv, ↓reduceIte] at hA_xv
        rcases mul_eq_zero.mp hA_xv with h0 | h0
        · exact absurd h0 hσ0
        · exact (mul_eq_zero.mp h0).resolve_left hux₀
      · simp at hxy'
    let μ : ℝ := Real.sqrt (1 - 1 / (r : ℝ)) * ‖G.edgeWeightedAdjMatrix w‖
    have heig : G.edgeWeightedAdjMatrix w *ᵥ u = (σ * μ) • u := by
      calc
        G.edgeWeightedAdjMatrix w *ᵥ u
            = (σ • ∑ i : Fin r,
                Matrix.vecMulVec (partVec (P i) u) (complPartVec (P i) u)) *ᵥ u := by rw [hA]
        _ = σ • ∑ i : Fin r,
              Matrix.vecMulVec (partVec (P i) u) (complPartVec (P i) u) *ᵥ u := by
          rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
        _ = σ • ∑ i : Fin r, μ • partVec (P i) u := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mulVec_vecMulVec_eq_smul, dotProduct_complPartVec_self, hnorm i, sub_sub_cancel]
        _ = σ • (μ • ∑ i : Fin r, partVec (P i) u) := by rw [← Finset.smul_sum]
        _ = (σ * μ) • u := by rw [sum_partVec_eq_self hP.2.1 hsupp, smul_smul]
    have hμ_le : |σ * μ| ≤ weightedSpectralRadius G w :=
      abs_le_weightedSpectralRadius_of_mulVec_eq_smul G w hu0 heig
    have hr_pos : (0 : ℝ) < r := by
      have : 2 ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ this hr_pos.le
      linarith
    have habs_σμ : |σ * μ| = μ := by
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, hσ_abs, one_mul,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    have hcl := (localCliqueNum_eq_of_isCompleteMultipartiteOn_support hr2 hP).2
    have hbd_eq : weightedTuranBound G w hw = μ := by
      have hcongr :
          ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 =
            (1 - 1 / (r : ℝ)) * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp he
          rw [edgeCliqueFactor_eq_one_sub_inv (by rw [hcl a b hadj]; omega), hcl a b hadj]
      rw [weightedTuranBound_def, hcongr,
        show 2 * ((1 - 1 / (r : ℝ)) * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2) =
          (1 - 1 / (r : ℝ)) * (2 * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2) by ring,
        ← frobeniusNorm_sq_edgeWeightedAdjMatrix G w hw,
        Real.sqrt_mul h1r_nonneg, Real.sqrt_sq (norm_nonneg _)]
    exact le_antisymm (thm_main_le G hw) (by linarith [habs_σμ, hμ_le, hbd_eq])

/-- **Main theorem, repaired iff characterization (`thm:main`)**: for any graph `G` with at
least one edge and symmetric edge weights `w` nonvanishing on `E(G)`,
`weightedSpectralRadius G w = weightedTuranBound G w hw ↔ IsWeightedTuranExtremal G w`. -/
theorem thm_main_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hE : G.edgeFinset.Nonempty) (hw0 : ∀ u v, G.Adj u v → w u v ≠ 0) :
    weightedSpectralRadius G w = weightedTuranBound G w hw ↔ IsWeightedTuranExtremal G w := by
  refine ⟨fun heq ↦ ?_, thm_main_eq_of_extremal G hw⟩
  obtain ⟨e₀, he₀⟩ := hE
  have hnonempty_V : Nonempty V := by
    induction e₀ using Sym2.ind with
    | _ u₀ _ => exact ⟨u₀⟩
  have hbd_pos : 0 < weightedTuranBound G w hw := by
    rw [weightedTuranBound_def, Real.sqrt_pos]
    refine mul_pos (by norm_num) ?_
    have hterm_pos : 0 < edgeCliqueFactor G e₀ * (Sym2.lift ⟨w, hw⟩ e₀) ^ 2 := by
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        have hadj : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he₀
        have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u₀, v₀) := by
          exact_mod_cast G.two_le_edgeCliqueNum_of_adj hadj
        have hfac_pos : 0 < edgeCliqueFactor G s(u₀, v₀) := by
          rw [edgeCliqueFactor_def]
          exact div_pos (by linarith) (by linarith)
        exact mul_pos hfac_pos (sq_pos_of_ne_zero (hw0 u₀ v₀ hadj))
    have hle := Finset.single_le_sum
      (f := fun e ↦ edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2)
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          exact mul_nonneg (edgeCliqueFactor_nonneg (G.mem_edgeFinset.mp he)) (sq_nonneg _)) he₀
    exact lt_of_lt_of_le hterm_pos hle
  have hrad_pos : 0 < weightedSpectralRadius G w := heq ▸ hbd_pos
  obtain ⟨μ, x, hμ, hx, heig⟩ := exists_unit_eigenvector_weightedSpectralRadius G hw
  obtain ⟨hrad, htri, hcs, hms, hleft⟩ := eig_spectralRadius_cs_chain G hw hμ hx heig
  let a := weightedEdgeLeft G w hw
  let b := weightedEdgeRight G x
  let f := weightedEdgeTerm w hw x
  have hsum_a_pos : 0 < 2 * ∑ e ∈ G.edgeFinset, a e ^ 2 := by
    rw [hleft, ← heq]
    exact sq_pos_of_pos hrad_pos
  have hsum_ab_nn : 0 ≤ 2 * ∑ e ∈ G.edgeFinset, a e * b e := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hsq1 : weightedSpectralRadius G w ^ 2 ≤ (2 * ∑ e ∈ G.edgeFinset, a e * b e) ^ 2 := by
    rw [hrad]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) htri 2
  have hsq2 :
      (2 * ∑ e ∈ G.edgeFinset, a e ^ 2) * (2 * ∑ e ∈ G.edgeFinset, b e ^ 2) ≤
        2 * ∑ e ∈ G.edgeFinset, a e ^ 2 :=
    (mul_le_mul_of_nonneg_left hms hsum_a_pos.le).trans_eq (mul_one _)
  have hsq_eq : weightedSpectralRadius G w ^ 2 = 2 * ∑ e ∈ G.edgeFinset, a e ^ 2 := by
    rw [hleft, ← heq]
  have hms_eq : 2 * ∑ e ∈ G.edgeFinset, b e ^ 2 = 1 := by
    have hprod_eq :
        (2 * ∑ e ∈ G.edgeFinset, a e ^ 2) * (2 * ∑ e ∈ G.edgeFinset, b e ^ 2) =
          2 * ∑ e ∈ G.edgeFinset, a e ^ 2 :=
      le_antisymm hsq2 (by linarith [hsq1, hcs, hsq_eq])
    nlinarith
  have hcs_eq :
      (∑ e ∈ G.edgeFinset, a e * b e) ^ 2 =
        (∑ e ∈ G.edgeFinset, a e ^ 2) * (∑ e ∈ G.edgeFinset, b e ^ 2) := by
    have h1 : (2 * ∑ e ∈ G.edgeFinset, a e * b e) ^ 2 =
        (2 * ∑ e ∈ G.edgeFinset, a e ^ 2) * (2 * ∑ e ∈ G.edgeFinset, b e ^ 2) := by
      linarith [hsq1, hcs, hsq2, hsq_eq]
    linarith
  have htri_eq : |∑ e ∈ G.edgeFinset, f e| = ∑ e ∈ G.edgeFinset, |f e| := by
    have hsum_abs_eq :
        2 * ∑ e ∈ G.edgeFinset, a e * b e = 2 * ∑ e ∈ G.edgeFinset, |f e| := by
      congr 1
      exact Finset.sum_congr rfl fun e he ↦ (abs_weightedEdgeTerm_eq hw x he).symm
    have hrad_sq :
        (2 * |∑ e ∈ G.edgeFinset, f e|) ^ 2 = (2 * ∑ e ∈ G.edgeFinset, a e * b e) ^ 2 := by
      rw [← hrad, hsq_eq, ← mul_one (2 * ∑ e ∈ G.edgeFinset, a e ^ 2), ← hms_eq]
      linarith [hcs_eq]
    have h2eq : 2 * |∑ e ∈ G.edgeFinset, f e| = 2 * ∑ e ∈ G.edgeFinset, a e * b e := by
      nlinarith [abs_nonneg (∑ e ∈ G.edgeFinset, f e), hsum_ab_nn, hrad_sq]
    linarith [hsum_abs_eq, h2eq]
  have hy : IsSimplexVec (fun v ↦ (x v) ^ 2) := by
    refine ⟨fun v ↦ sq_nonneg (x v), ?_⟩
    simpa only [dotProduct, ← sq] using hx
  have hms_quad_eq :
      (fun v ↦ (x v) ^ 2) ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ
        (fun v ↦ (x v) ^ 2)) = 1 := by
    rw [weighted_ms_sum_eq]
    have hcongr :
        2 * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦
            ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
              (x u) ^ 2 * (x v) ^ 2,
            fun u v ↦ by simp only [Sym2.eq_swap]; ring⟩ e =
          2 * ∑ e ∈ G.edgeFinset, b e ^ 2 := by
      congr 1
      exact Finset.sum_congr rfl fun e he ↦ (weightedEdgeRight_sq x he).symm
    rw [hcongr, hms_eq]
  obtain ⟨r, P, hr2, hP_y, _, hpart_y⟩ := (weighted_ms_eq_iff hy).mp hms_quad_eq
  let B : ℝ := ∑ e ∈ G.edgeFinset, b e ^ 2
  let C : ℝ := ∑ e ∈ G.edgeFinset, a e * b e
  have hB_eq : B = 1 / 2 := by dsimp [B]; linarith
  have hC_eq : C = weightedSpectralRadius G w / 2 := by
    have h2 : 2 * C = weightedSpectralRadius G w := by
      dsimp [C]
      have : 2 * ∑ e ∈ G.edgeFinset, a e * b e = 2 * ∑ e ∈ G.edgeFinset, |f e| := by
        congr 1
        exact Finset.sum_congr rfl fun e he ↦ (abs_weightedEdgeTerm_eq hw x he).symm
      rw [this, ← htri_eq, ← hrad]
    linarith
  have hprop : ∀ e ∈ G.edgeFinset, B * a e = C * b e :=
    lagrange_eq_of_cs_eq G.edgeFinset hcs_eq
  have hpos_edge : ∀ u v, G.Adj u v → 0 < (x u) ^ 2 ∧ 0 < (x v) ^ 2 := by
    intro u v hadj
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
      exact_mod_cast G.two_le_edgeCliqueNum_of_adj hadj
    have hfac_pos : 0 < edgeCliqueFactor G s(u, v) := by
      rw [edgeCliqueFactor_def]; exact div_pos (by linarith) (by linarith)
    have ha_pos : 0 < a s(u, v) := by
      dsimp only [a, weightedEdgeLeft]
      exact mul_pos (Real.sqrt_pos.mpr hfac_pos) (abs_pos.mpr (hw0 u v hadj))
    have hC_pos : 0 < C := by rw [hC_eq]; linarith
    have hb_pos : 0 < b s(u, v) := by
      have hBa_pos : 0 < B * a s(u, v) := mul_pos (by linarith [hB_eq]) ha_pos
      have hCb_pos : 0 < C * b s(u, v) := (hprop s(u, v) he) ▸ hBa_pos
      exact pos_of_mul_pos_right hCb_pos hC_pos.le
    have hratio_pos :
        0 < (G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1) :=
      div_pos (by linarith) (by linarith)
    have hprod_pos :
        0 < ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
          (x u) ^ 2 * (x v) ^ 2 := by
      simpa only [b, weightedEdgeRight_sq x he, Sym2.lift_mk] using sq_pos_of_pos hb_pos
    have hxy_pos : 0 < (x u) ^ 2 * (x v) ^ 2 := by
      have : 0 < ((G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)) *
          ((x u) ^ 2 * (x v) ^ 2) := by linarith
      exact pos_of_mul_pos_right this hratio_pos.le
    constructor
    · by_contra! hle
      have hx0 : (x u) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      rw [hx0, zero_mul] at hxy_pos
      exact lt_irrefl 0 hxy_pos
    · by_contra! hle
      have hx0 : (x v) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      rw [hx0, mul_zero] at hxy_pos
      exact lt_irrefl 0 hxy_pos
  have hsupp_eq : {v : V | 0 < (x v) ^ 2} = G.support := by
    ext v
    constructor
    · intro hv
      have hv_union : v ∈ ⋃ i : Fin r, (P i : Set V) := hP_y.2.2.1.symm ▸ hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv_union
      let j : Fin r := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        intro h
        have hv' : i.1 = j.1 := congrArg Fin.val h
        dsimp only [j] at hv'
        split_ifs at hv' with hi0 <;> simp at hv' <;> omega
      obtain ⟨z, hz⟩ := hP_y.1 j
      exact ⟨z, hP_y.2.2.2.2 hij hi hz⟩
    · rintro ⟨z, hz⟩
      exact (hpos_edge v z hz).1
  have hP : IsCompleteMultipartiteOn G G.support P := hsupp_eq ▸ hP_y
  have hcl_eq : ∀ u v, G.Adj u v → G.edgeCliqueNum s(u, v) = r :=
    (localCliqueNum_eq_of_isCompleteMultipartiteOn_support hr2 hP).2
  let σ : ℝ := if 0 ≤ ∑ e ∈ G.edgeFinset, f e then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hsign : ∀ e ∈ G.edgeFinset, f e = σ * |f e| := by
    have hsum_sign : ∑ e ∈ G.edgeFinset, (|f e| - σ * f e) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← htri_eq]
      dsimp only [σ]
      split_ifs with hs
      · rw [abs_of_nonneg hs, one_mul, sub_self]
      · rw [abs_of_neg (not_le.mp hs), neg_one_mul, sub_self]
    have hterm_nn : ∀ e ∈ G.edgeFinset, 0 ≤ |f e| - σ * f e := fun e _ ↦ by
      have hle : σ * f e ≤ |σ * f e| := le_abs_self _
      have habs : |σ * f e| = |f e| := by
        have hσ_abs : |σ| = 1 := by rcases hσ with hσ1 | hσ1 <;> norm_num [hσ1]
        rw [abs_mul, hσ_abs, one_mul]
      linarith
    intro e he
    have he0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_sign e he
    have hσf : σ * f e = |f e| := by linarith
    have hσ2 : σ * σ = 1 := by rcases hσ with hσ1 | hσ1 <;> norm_num [hσ1]
    calc
      f e = (σ * σ) * f e := by rw [hσ2, one_mul]
      _ = σ * (σ * f e) := by ring
      _ = σ * |f e| := by rw [hσf]
  let c : ℝ := weightedSpectralRadius G w * ((r : ℝ) / ((r : ℝ) - 1))
  have hr2_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hc_pos : 0 < c := mul_pos hrad_pos (div_pos (by linarith) (by linarith))
  have hw_formula : ∀ u v, G.Adj u v → w u v = σ * c * x u * x v := by
    intro u v hadj
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    have hcl_uv : G.edgeCliqueNum s(u, v) = r := hcl_eq u v hadj
    have hprop_uv := hprop s(u, v) he
    rw [hB_eq, hC_eq] at hprop_uv
    have hfac_uv : edgeCliqueFactor G s(u, v) = ((r : ℝ) - 1) / (r : ℝ) := by
      rw [edgeCliqueFactor_def, hcl_uv]
    have habs_w : |w u v| = c * |x u * x v| := by
      have ha_uv : a s(u, v) = Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) * |w u v| := by
        dsimp only [a, weightedEdgeLeft]
        rw [hfac_uv]
        rfl
      have hb_uv : b s(u, v) = Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) * |x u * x v| := by
        dsimp [b, weightedEdgeRight]
        rw [hcl_uv,
          show ((r : ℝ) / ((r : ℝ) - 1)) * (x u) ^ 2 * (x v) ^ 2 =
            ((r : ℝ) / ((r : ℝ) - 1)) * (x u * x v) ^ 2 by ring,
          Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), Real.sqrt_sq_eq_abs]
      rw [ha_uv, hb_uv] at hprop_uv
      have hmul := congrArg (Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) * ·) hprop_uv
      have hsr : Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) * Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) =
          1 := by
        rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith)),
          show ((r : ℝ) / ((r : ℝ) - 1)) * (((r : ℝ) - 1) / (r : ℝ)) = 1 by
            field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) - 1 ≠ 0 by linarith],
          Real.sqrt_one]
      have hsr2 : Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) * Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) =
          (r : ℝ) / ((r : ℝ) - 1) :=
        Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))
      have hL :
          Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) *
              (1 / 2 * (Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) * |w u v|)) =
            (1 / 2) * |w u v| := by
        calc
          _ = (1 / 2) * (Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) *
                Real.sqrt (((r : ℝ) - 1) / (r : ℝ))) * |w u v| := by ring
          _ = (1 / 2) * |w u v| := by rw [hsr, mul_one]
      have hR :
          Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) *
              (weightedSpectralRadius G w / 2 *
                (Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) * |x u * x v|)) =
            (1 / 2) * (c * |x u * x v|) := by
        calc
          _ = (1 / 2) * (weightedSpectralRadius G w *
                (Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)) *
                  Real.sqrt ((r : ℝ) / ((r : ℝ) - 1)))) * |x u * x v| := by ring
          _ = (1 / 2) * (c * |x u * x v|) := by dsimp only [c]; rw [hsr2]; ring
      linarith [hmul, hL, hR]
    have hf_uv := hsign s(u, v) he
    simp only [f, weightedEdgeTerm, Sym2.lift_mk] at hf_uv
    have hf_eq : w u v * (x u * x v) = (σ * c * (x u * x v)) * (x u * x v) := by
      calc
        w u v * (x u * x v) = w u v * x u * x v := by ring
        _ = σ * |w u v * x u * x v| := hf_uv
        _ = σ * (|w u v| * |x u * x v|) := by rw [mul_assoc, abs_mul]
        _ = σ * ((c * |x u * x v|) * |x u * x v|) := by rw [habs_w]
        _ = σ * c * (x u * x v) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]; ring
        _ = (σ * c * (x u * x v)) * (x u * x v) := by ring
    have hx_uv_ne : x u * x v ≠ 0 := by
      have ⟨hxu, hxv⟩ := hpos_edge u v hadj
      exact mul_ne_zero (fun h ↦ by simp [h] at hxu) (fun h ↦ by simp [h] at hxv)
    have hmul_cancel := mul_right_cancel₀ hx_uv_ne hf_eq
    linarith [hmul_cancel]
  let uVec : V → ℝ := Real.sqrt c • x
  refine ⟨r, P, uVec, σ, hr2, hP, hσ, ?_, ?_⟩
  · ext a b
    rw [SimpleGraph.edgeWeightedAdjMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      sum_vecMulVec_partVec_complPartVec_apply hP.2.1]
    split_ifs with hadj hex1 hex2
    · simp only [uVec, Pi.smul_apply, smul_eq_mul]
      calc
        w a b = σ * c * x a * x b := hw_formula a b hadj
        _ = σ * ((Real.sqrt c * x a) * (Real.sqrt c * x b)) := by
          have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
          calc
            σ * c * x a * x b = σ * (c * x a * x b) := by ring
            _ = σ * ((Real.sqrt c * Real.sqrt c) * x a * x b) := by rw [hsq]
            _ = σ * ((Real.sqrt c * x a) * (Real.sqrt c * x b)) := by ring
    · have ha_supp : a ∈ G.support := hadj.mem_support_left
      have hb_supp : b ∈ G.support := hadj.mem_support_right
      rw [← hP.2.2.1, Set.mem_iUnion] at ha_supp hb_supp
      obtain ⟨i, ha_mem⟩ := ha_supp
      obtain ⟨j, hb_mem⟩ := hb_supp
      have hij : i ≠ j := fun h ↦ hP.2.2.2.1 i ha_mem (h ▸ hb_mem) hadj.ne hadj
      have hb_not_i : b ∉ P i := Finset.disjoint_left.mp (hP.2.1 hij.symm) hb_mem
      exact absurd ⟨i, ha_mem, hb_not_i⟩ hex1
    · rcases hex2 with ⟨i, ha_mem, hb_not_i⟩
      by_cases hb_supp : b ∈ G.support
      · obtain ⟨j, hb_mem⟩ := Set.mem_iUnion.mp (hP.2.2.1.symm ▸ hb_supp)
        have hij : i ≠ j := fun h ↦ hb_not_i (h ▸ hb_mem)
        exact absurd (hP.2.2.2.2 hij ha_mem hb_mem) hadj
      · have hxb0 : x b = 0 := by
          rw [← hsupp_eq] at hb_supp
          exact sq_eq_zero_iff.mp (le_antisymm (not_lt.mp hb_supp) (sq_nonneg _))
        simp [uVec, hxb0]
    · simp
  · have hrad_frob :
        weightedSpectralRadius G w =
          Real.sqrt (1 - 1 / (r : ℝ)) * ‖G.edgeWeightedAdjMatrix w‖ := by
      have hcongr :
          ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 =
            (1 - 1 / (r : ℝ)) * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp he
          rw [edgeCliqueFactor_eq_one_sub_inv (by rw [hcl_eq a b hadj]; omega), hcl_eq a b hadj]
      rw [heq, weightedTuranBound_def, hcongr,
        show 2 * ((1 - 1 / (r : ℝ)) * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2) =
          (1 - 1 / (r : ℝ)) * (2 * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2) by ring,
        ← frobeniusNorm_sq_edgeWeightedAdjMatrix G w hw,
        Real.sqrt_mul (by
          have : (1 : ℝ) / r ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          linarith),
        Real.sqrt_sq (norm_nonneg _)]
    have hu_dot : uVec ⬝ᵥ uVec = c := by
      simp only [uVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have : ∑ v : V, (Real.sqrt c * x v) * (Real.sqrt c * x v) = c * (x ⬝ᵥ x) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
        calc
          (Real.sqrt c * x v) * (Real.sqrt c * x v) = (Real.sqrt c * Real.sqrt c) * (x v * x v) :=
            by ring
          _ = c * (x v * x v) := by rw [hsq]
      rw [this, hx, mul_one]
    intro i
    have hpart_dot : partVec (P i) uVec ⬝ᵥ partVec (P i) uVec = c / (r : ℝ) := by
      rw [partVec_dotProduct_partVec]
      have hcongr : ∑ v ∈ P i, (uVec v) ^ 2 = c * ∑ v ∈ P i, (x v) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [uVec, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc_pos.le]
      rw [hcongr, hpart_y i]
      ring
    rw [hpart_dot, hu_dot, ← hrad_frob]
    dsimp only [c]
    field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) - 1 ≠ 0 by linarith]
    ring

end MainTheorem

/-! ### 3. Unweighted Spectral Turán and Nikiforov Corollaries -/

section UnweightedCorollaries

private lemma iso_equipartite_to_multipartiteOn {V : Type*} [Finite V] {G : SimpleGraph V}
    {r t : ℕ} (ht : 1 ≤ t)
    (iso : G.induce G.support ≃g SimpleGraph.completeEquipartiteGraph r t) :
    ∃ P : Fin r → Finset V,
      IsCompleteMultipartiteOn G G.support P ∧ ∀ i : Fin r, #(P i) = t := by
  classical
  have := Fintype.ofFinite V
  let P : Fin r → Finset V := fun i ↦
    Finset.univ.filter fun v ↦ ∃ hv : v ∈ G.support, (iso ⟨v, hv⟩).1 = i
  refine ⟨P, ⟨fun i ↦ ?_, fun i j hij ↦ ?_, Set.ext fun v ↦ ?_,
      fun i u hu v hv huv hadj ↦ ?_, fun i j hij u hu v hv ↦ ?_⟩, fun i ↦ ?_⟩
  · let z := iso.symm (i, ⟨0, ht⟩)
    exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, by simp [z]⟩⟩
  · dsimp only [P]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨hvS, hi⟩ := (Finset.mem_filter.mp hvi).2
    obtain ⟨_, hj⟩ := (Finset.mem_filter.mp hvj).2
    exact hij (hi.symm.trans hj)
  · simp only [P, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun hv ↦ ⟨(iso ⟨v, hv⟩).1, hv, rfl⟩⟩
  · obtain ⟨huS, hui⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hvi⟩ := (Finset.mem_filter.mp hv).2
    have hadj' : (G.induce G.support).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
    rw [← iso.map_rel_iff] at hadj'
    exact hadj' (hui.trans hvi.symm)
  · obtain ⟨huS, hui⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hvi⟩ := (Finset.mem_filter.mp hv).2
    change (G.induce G.support).Adj ⟨u, huS⟩ ⟨v, hvS⟩
    rw [← iso.map_rel_iff]
    change (iso ⟨u, huS⟩).1 ≠ (iso ⟨v, hvS⟩).1
    rwa [hui, hvi]
  · have heq : Fintype.card {v : V // v ∈ P i} = Fintype.card (Fin t) := by
      refine Fintype.card_congr
        { toFun := fun v ↦ (iso ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩).2
          invFun := fun k ↦ ⟨(iso.symm (i, k)).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso.symm (i, k)).2, by simp⟩⟩
          left_inv := fun v ↦ ?_
          right_inv := fun k ↦ by simp }
      dsimp only
      apply Subtype.ext
      have h1 : (iso ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩).1 = i :=
        (Finset.mem_filter.mp v.2).2.2
      have hpair : (i, (iso ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩).2) =
          iso ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩ :=
        Prod.ext h1.symm rfl
      have hsymm :
          iso.symm (i, (iso ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩).2) =
            ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩ := by
        rw [hpair, iso.symm_apply_apply]
      exact congrArg (Subtype.val : G.support → V) hsymm
    simpa only [Fintype.card_coe, Fintype.card_fin] using heq

private lemma neighborFinset_of_mem_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {P : Fin r → Finset V}
    (hP : IsCompleteMultipartiteOn G G.support P) {i : Fin r} {v : V} (hv : v ∈ P i) :
    G.neighborFinset v = (Finset.univ.erase i).biUnion P := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset]
  constructor
  · intro hadj
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.2.2.1.symm ▸ hadj.mem_support_right)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr
      ⟨fun hji ↦ hP.2.2.2.1 i hv (hji ▸ hj) hadj.ne hadj, Finset.mem_univ j⟩, hj⟩
  · intro hu
    rcases Finset.mem_biUnion.mp hu with ⟨j, hj_mem, hj⟩
    exact hP.2.2.2.2 (Finset.mem_erase.mp hj_mem).1.symm hv hj

private lemma card_edgeFinset_of_isCompleteMultipartiteOn_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {P : Fin r → Finset V}
    (hP : IsCompleteMultipartiteOn G G.support P) :
    2 * #G.edgeFinset = ∑ i : Fin r, #(P i) * (∑ j ∈ Finset.univ.erase i, #(P j)) := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hunion : (Finset.univ.filter (· ∈ G.support)) = Finset.univ.biUnion P := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [← hP.2.2.1, Set.mem_iUnion]
    rfl
  have hsum_supp : ∑ v : V, G.degree v = ∑ v ∈ Finset.univ.biUnion P, G.degree v := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ G.support))]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v ↦ v ∉ G.support), G.degree v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_n : v ∉ G.support := (Finset.mem_filter.mp hv).2
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hv_n ⟨u, (G.mem_neighborFinset v u).mp hu⟩
    rw [hzero, add_zero, hunion]
  rw [hsum_supp, Finset.sum_biUnion fun i _ j _ hij ↦ hP.2.1 hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : ∀ v ∈ P i, G.degree v = ∑ j ∈ Finset.univ.erase i, #(P j) := fun v hv ↦ by
    rw [SimpleGraph.degree, neighborFinset_of_mem_part hP hv,
      Finset.card_biUnion fun a _ b _ hab ↦ hP.2.1 hab]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]

/-- **Localized spectral Turán upper bound (`coro:Liu-Ning-26`)**:
`G.adjSpectralRadius ≤ √(2 ∑_{e ∈ E(G)} (cl(e) - 1) / cl(e))`. -/
theorem coro_liu_ning_26_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e) := by
  have h := thm_main_le G (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [weightedSpectralRadius_const_one, weightedTuranBound_def] at h
  have hcongr :
      ∑ e ∈ G.edgeFinset,
          edgeCliqueFactor G e *
            (Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e) ^ 2 =
        ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp
  rwa [hcongr] at h

/-- **Localized spectral Turán equality characterization (`coro:Liu-Ning-26`)**:
for a graph `G` with at least one edge, `G.adjSpectralRadius = √(2 ∑_{e ∈ E(G)} (cl(e)-1)/cl(e))`
iff `G[supp(G)]` is complete bipartite (with `ω(G) = 2`) or regular complete multipartite
(with `ω(G) ≥ 3`). -/
theorem coro_liu_ning_26_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    G.adjSpectralRadius = Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e) ↔
      (G.cliqueNum = 2 ∧ (G.induce G.support).IsCompleteBipartite) ∨
        (3 ≤ G.cliqueNum ∧ IsRegularCompleteMultipartite (G.induce G.support)) := by
  classical
  constructor
  · intro heq
    have hcongr :
        ∑ e ∈ G.edgeFinset,
            edgeCliqueFactor G e *
              (Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e) ^ 2 =
          ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp
    have heq' :
        weightedSpectralRadius G (fun _ _ ↦ (1 : ℝ)) =
          weightedTuranBound G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) := by
      rw [weightedSpectralRadius_const_one, weightedTuranBound_def, hcongr]
      exact heq
    obtain ⟨r, P, u, σ, hr2, hP, hσ, hA, hnorm⟩ :=
      (thm_main_eq_iff G (fun _ _ ↦ rfl) hE (fun _ _ _ ↦ one_ne_zero)).mp heq'
    have hω : G.cliqueNum = r := cliqueNum_eq_of_isCompleteMultipartiteOn_support hr2 hP
    rcases Nat.eq_or_lt_of_le hr2 with rfl | hr3
    · exact Or.inl ⟨hω, (isCompleteMultipartiteOn_two_iff_isCompleteBipartite G G.support).mp
        ⟨P, hP⟩⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have hpair : ∀ {i j : Fin r}, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, σ * (u x * u y) = 1 := by
        intro i j hij x hx y hy
        have hadj : G.Adj x y := hP.2.2.2.2 hij hx hy
        have h1 : G.edgeWeightedAdjMatrix (fun _ _ ↦ (1 : ℝ)) x y = 1 := by
          simp [SimpleGraph.edgeWeightedAdjMatrix_apply, hadj]
        have hy_not_i : y ∉ P i := Finset.disjoint_left.mp (hP.2.1 hij.symm) hy
        rw [hA, Matrix.smul_apply, smul_eq_mul,
          sum_vecMulVec_partVec_complPartVec_apply hP.2.1] at h1
        have hex : ∃ k : Fin r, x ∈ P k ∧ y ∉ P k := ⟨i, hx, hy_not_i⟩
        simpa only [hex, ↓reduceIte] using h1
      have hσ1 : σ = 1 := by
        let i0 : Fin r := ⟨0, by omega⟩
        let i1 : Fin r := ⟨1, by omega⟩
        let i2 : Fin r := ⟨2, by omega⟩
        have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
        have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
        obtain ⟨x0, hx0⟩ := hP.1 i0
        obtain ⟨x1, hx1⟩ := hP.1 i1
        obtain ⟨x2, hx2⟩ := hP.1 i2
        have e01 := hpair h01 x0 hx0 x1 hx1
        have e02 := hpair h02 x0 hx0 x2 hx2
        have e12 := hpair h12 x1 hx1 x2 hx2
        have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hsq_pos : σ = (u x0) ^ 2 := by
          calc
            σ = σ * (1 * 1) := by ring
            _ = σ * ((σ * (u x0 * u x1)) * (σ * (u x0 * u x2))) := by rw [e01, e02]
            _ = σ ^ 2 * (u x0) ^ 2 * (σ * (u x1 * u x2)) := by ring
            _ = 1 * (u x0) ^ 2 * 1 := by rw [hσ2, e12]
            _ = (u x0) ^ 2 := by ring
        have hσ_nn : 0 ≤ σ := hsq_pos ▸ sq_nonneg _
        rcases hσ with rfl | rfl
        · rfl
        · linarith
      have hu_sq : ∀ i : Fin r, ∀ x ∈ P i, (u x) ^ 2 = 1 := by
        intro i x hx
        let j : Fin r := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        let k : Fin r := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩
          else ⟨1, by omega⟩
        have hij : i ≠ j := by
          intro h
          have hv : i.1 = j.1 := congrArg Fin.val h
          dsimp only [j] at hv
          split_ifs at hv with hi0 <;> simp at hv <;> omega
        have hik : i ≠ k := by
          intro h
          have hv : i.1 = k.1 := congrArg Fin.val h
          dsimp only [k] at hv
          split_ifs at hv with hi0 hi1 <;> simp at hv <;> omega
        have hjk : j ≠ k := by
          intro h
          have hv : j.1 = k.1 := congrArg Fin.val h
          dsimp only [j, k] at hv
          split_ifs at hv with hi0 hi1; simp at hv
        obtain ⟨y, hy⟩ := hP.1 j
        obtain ⟨z, hz⟩ := hP.1 k
        have eij := hpair hij x hx y hy
        have eik := hpair hik x hx z hz
        have ejk := hpair hjk y hy z hz
        rw [hσ1, one_mul] at eij eik ejk
        calc
          (u x) ^ 2 = (u x) ^ 2 * (u y * u z) := by rw [ejk, mul_one]
          _ = (u x * u y) * (u x * u z) := by ring
          _ = 1 * 1 := by rw [eij, eik]
          _ = 1 := one_mul 1
      have hcard_eq : ∀ i : Fin r, #(P i) = #(P ⟨0, by omega⟩) := by
        have hdot_card : ∀ i : Fin r,
            partVec (P i) u ⬝ᵥ partVec (P i) u = (#(P i) : ℝ) := fun i ↦ by
          rw [partVec_dotProduct_partVec]
          calc
            ∑ v ∈ P i, (u v) ^ 2 = ∑ _ ∈ P i, (1 : ℝ) :=
              Finset.sum_congr rfl fun v hv ↦ hu_sq i v hv
            _ = (#(P i) : ℝ) := by simp
        intro i
        have hi0 := (hnorm i).trans (hnorm ⟨0, by omega⟩).symm
        rw [hdot_card i, hdot_card ⟨0, by omega⟩] at hi0
        exact Nat.cast_injective hi0
      have ht : 1 ≤ #(P ⟨0, by omega⟩) := Finset.card_pos.mpr (hP.1 ⟨0, by omega⟩)
      exact isRegularCompleteMultipartite_induce_of_equal_parts hr2 ht hP hcard_eq
  · intro hdisj
    refine le_antisymm (coro_liu_ning_26_le G) ?_
    rcases hdisj with ⟨_, hbip⟩ | ⟨_, hreg⟩
    · obtain ⟨P, hP⟩ :=
        (isCompleteMultipartiteOn_two_iff_isCompleteBipartite G G.support).mpr hbip
      let a : ℕ := #(P 0)
      let b : ℕ := #(P 1)
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP.1 0))
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP.1 1))
      let x : V → ℝ := fun v ↦ if v ∈ P 0 then Real.sqrt b else if v ∈ P 1 then Real.sqrt a else 0
      have hx0 : x ≠ 0 := by
        obtain ⟨v₀, hv₀⟩ := hP.1 0
        intro h
        have hv0_eq : x v₀ = 0 := congrFun h v₀
        simp only [x, hv₀, ↓reduceIte] at hv0_eq
        exact (Real.sqrt_pos.mpr hb_pos).ne' hv0_eq
      have heig : G.adjMatrix ℝ *ᵥ x = Real.sqrt ((a : ℝ) * b) • x := by
        ext v
        rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
        simp only [dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter,
          show Finset.univ.filter (fun u ↦ G.Adj v u) = G.neighborFinset v by
            ext u; simp [SimpleGraph.mem_neighborFinset]]
        by_cases hv0 : v ∈ P 0
        · have hN : G.neighborFinset v = P 1 := by
            rw [neighborFinset_of_mem_part hP hv0,
              show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.singleton_biUnion]
          rw [hN]
          have hcongr : ∑ u ∈ P 1, x u = ∑ _ ∈ P 1, Real.sqrt a := by
            refine Finset.sum_congr rfl fun u hu1 ↦ ?_
            have hu0 : u ∉ P 0 :=
              Finset.disjoint_left.mp (hP.2.1 (by decide : (1 : Fin 2) ≠ 0)) hu1
            simp [x, hu0, hu1]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          simp only [x, hv0, ↓reduceIte]
          calc
            (b : ℝ) * Real.sqrt a = Real.sqrt ((b : ℝ) ^ 2) * Real.sqrt a := by
              rw [Real.sqrt_sq hb_pos.le]
            _ = Real.sqrt ((b : ℝ) ^ 2 * a) := (Real.sqrt_mul (sq_nonneg _) _).symm
            _ = Real.sqrt ((a : ℝ) * b * b) := by ring_nf
            _ = Real.sqrt ((a : ℝ) * b) * Real.sqrt b :=
              Real.sqrt_mul (mul_nonneg ha_pos.le hb_pos.le) _
        · by_cases hv1 : v ∈ P 1
          · have hN : G.neighborFinset v = P 0 := by
              rw [neighborFinset_of_mem_part hP hv1,
                show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.singleton_biUnion]
            rw [hN]
            have hcongr : ∑ u ∈ P 0, x u = ∑ _ ∈ P 0, Real.sqrt b :=
              Finset.sum_congr rfl fun u hu0 ↦ by simp [x, hu0]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            simp only [x, hv0, hv1, ↓reduceIte]
            calc
              (a : ℝ) * Real.sqrt b = Real.sqrt ((a : ℝ) ^ 2) * Real.sqrt b := by
                rw [Real.sqrt_sq ha_pos.le]
              _ = Real.sqrt ((a : ℝ) ^ 2 * b) := (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt ((a : ℝ) * b * a) := by ring_nf
              _ = Real.sqrt ((a : ℝ) * b) * Real.sqrt a :=
                Real.sqrt_mul (mul_nonneg ha_pos.le hb_pos.le) _
          · have hv_supp : v ∉ G.support := by
              rw [← hP.2.2.1, Set.mem_iUnion]
              rintro ⟨i, hi⟩
              fin_cases i <;> contradiction
            have hN : G.neighborFinset v = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu
              exact hv_supp ⟨u, (G.mem_neighborFinset v u).mp hu⟩
            rw [hN, Finset.sum_empty]
            simp [x, hv0, hv1]
      have hle_rad : Real.sqrt ((a : ℝ) * b) ≤ G.adjSpectralRadius := by
        rw [G.adjSpectralRadius_def]
        have h := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hx0 heig
        rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
      have hm : #G.edgeFinset = a * b := by
        have h2m := card_edgeFinset_of_isCompleteMultipartiteOn_support hP
        simp only [Fin.sum_univ_two] at h2m
        have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
        have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
        rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton] at h2m
        have h2m' : 2 * #G.edgeFinset = 2 * (a * b) := by
          dsimp only [a, b]
          linarith [h2m]
        omega
      have hcl := (localCliqueNum_eq_of_isCompleteMultipartiteOn_support (by norm_num) hP).2
      have hsum_eq : 2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e = (a : ℝ) * b := by
        have hcongr : ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e =
            ∑ _ ∈ G.edgeFinset, (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            have h2 := hcl u v (G.mem_edgeFinset.mp he)
            rw [edgeCliqueFactor_def, h2]
            norm_num
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hm]
        push_cast
        ring
      rwa [hsum_eq]
    · rcases hreg with ⟨r, t, hr2, ht1, ⟨iso⟩⟩
      obtain ⟨P, hP, hcard⟩ := iso_equipartite_to_multipartiteOn ht1 iso
      let x : V → ℝ := fun v ↦ if v ∈ G.support then 1 else 0
      have hx0 : x ≠ 0 := by
        obtain ⟨e₀, he₀⟩ := hE
        induction e₀ using Sym2.ind with
        | _ u₀ _ =>
          have hu₀ : u₀ ∈ G.support := (G.mem_edgeFinset.mp he₀).mem_support_left
          intro h
          have hu_eq : x u₀ = 0 := congrFun h u₀
          simp [x, hu₀] at hu_eq
      have heig : G.adjMatrix ℝ *ᵥ x = (((r - 1) * t : ℕ) : ℝ) • x := by
        ext v
        rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
        simp only [dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter,
          show Finset.univ.filter (fun u ↦ G.Adj v u) = G.neighborFinset v by
            ext u; simp [SimpleGraph.mem_neighborFinset]]
        by_cases hv : v ∈ G.support
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hP.2.2.1.symm ▸ hv)
          have hcongr : ∑ u ∈ G.neighborFinset v, x u = ∑ _ ∈ G.neighborFinset v, (1 : ℝ) :=
            Finset.sum_congr rfl fun u hu ↦ by
              simp [x, ((G.mem_neighborFinset v u).mp hu).mem_support_right]
          have hdeg : G.degree v = (r - 1) * t := by
            rw [SimpleGraph.degree, neighborFinset_of_mem_part hP hi₀,
              Finset.card_biUnion fun a _ b _ hab ↦ hP.2.1 hab]
            have hsum : ∑ i ∈ Finset.univ.erase i₀, #(P i) =
                ∑ _ ∈ Finset.univ.erase i₀, t :=
              Finset.sum_congr rfl fun i _ ↦ hcard i
            rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_fin, smul_eq_mul]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, ← SimpleGraph.degree, hdeg]
          simp [x, hv]
        · have hN : G.neighborFinset v = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro u hu
            exact hv ⟨u, (G.mem_neighborFinset v u).mp hu⟩
          rw [hN, Finset.sum_empty]
          simp [x, hv]
      have hle_rad : (((r - 1) * t : ℕ) : ℝ) ≤ G.adjSpectralRadius := by
        rw [G.adjSpectralRadius_def]
        have h := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hx0 heig
        rwa [abs_of_nonneg (Nat.cast_nonneg _)] at h
      have h2m : 2 * #G.edgeFinset = r * (t * ((r - 1) * t)) := by
        have h := card_edgeFinset_of_isCompleteMultipartiteOn_support hP
        have hcongr : ∑ i : Fin r, #(P i) * (∑ j ∈ Finset.univ.erase i, #(P j)) =
            ∑ _ : Fin r, t * ((r - 1) * t) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcard i]
          congr 1
          rw [Finset.sum_congr rfl fun j _ ↦ hcard j, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, smul_eq_mul]
        rw [h, hcongr, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hcl := (localCliqueNum_eq_of_isCompleteMultipartiteOn_support hr2 hP).2
      have hr2_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have hsum_eq :
          2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e = (((r - 1) * t : ℕ) : ℝ) ^ 2 := by
        have hcongr : ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e =
            ∑ _ ∈ G.edgeFinset, (((r : ℝ) - 1) / (r : ℝ)) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            have hr_uv := hcl u v (G.mem_edgeFinset.mp he)
            rw [edgeCliqueFactor_def, hr_uv]
        have h2m_real : 2 * (#G.edgeFinset : ℝ) = (r : ℝ) * ((t : ℝ) * (((r : ℝ) - 1) * t)) := by
          have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) h2m
          push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hcast
          exact hcast
        rw [hcongr, Finset.sum_const, nsmul_eq_mul,
          show 2 * ((#G.edgeFinset : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) =
            (2 * (#G.edgeFinset : ℝ)) * (((r : ℝ) - 1) / (r : ℝ)) by ring,
          h2m_real]
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
        field_simp [show (r : ℝ) ≠ 0 by linarith]
      rwa [hsum_eq, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **Nikiforov's edge-spectral Turán inequality (`coro:Niki-spectral-Turan-edge`)**: if `G` is
`K_{r+1}`-free, then `G.adjSpectralRadius ≤ √(2 (1 - 1 / r) |E(G)|)`. -/
theorem coro_niki_spectral_turan_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hcf : G.CliqueFree (r + 1)) :
    G.adjSpectralRadius ≤ Real.sqrt (2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ)) := by
  refine (coro_liu_ning_26_le G).trans (Real.sqrt_le_sqrt ?_)
  rcases G.edgeFinset.eq_empty_or_nonempty with hE | hE
  · simp [hE]
  · have hbound : ∀ e ∈ G.edgeFinset, edgeCliqueFactor G e ≤ 1 - 1 / (r : ℝ) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he
        obtain ⟨K, hK_cliq, _, _⟩ := G.exists_isNClique_edgeCliqueNum hadj
        have hK_le : #K ≤ r := by
          by_contra! hlt
          obtain ⟨T, hTK, hTcard⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ #K)
          exact hcf T ⟨hK_cliq.isClique.subset (Finset.coe_subset.mpr hTK), hTcard⟩
        have hcl_le : G.edgeCliqueNum s(u, v) ≤ r := hK_cliq.card_eq ▸ hK_le
        have hr_pos : (0 : ℝ) < r := by
          have := G.two_le_edgeCliqueNum_of_adj hadj
          exact Nat.cast_pos.mpr (by omega)
        have hle := edgeCliqueFactor_le_of_le hadj hcl_le
        rwa [show ((r : ℝ) - 1) / (r : ℝ) = 1 - 1 / (r : ℝ) by
          field_simp [hr_pos.ne']] at hle
    calc
      2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e
          ≤ 2 * ∑ _ ∈ G.edgeFinset, (1 - 1 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by norm_num)
      _ = 2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end UnweightedCorollaries

/-! ### 4. Bradač, Weighted Edwards–Elphick, and Weighted Cvetković Corollaries -/

section WeightedCorollaries

/-- **Bradač / Malec–Tompkins theorem (`coro:Bradc2022`)**: for any finite graph `G` on `n`
vertices, `∑_{e ∈ E(G)} cl(e) / (cl(e) - 1) ≤ n^2 / 2`. -/
theorem coro_bradac_2022 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, (G.edgeCliqueNum e : ℝ) / ((G.edgeCliqueNum e : ℝ) - 1) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hE | hE
  · rw [hE, Finset.sum_empty]
    positivity
  · let w : V → V → ℝ := fun u v ↦
      (G.edgeCliqueNum s(u, v) : ℝ) / ((G.edgeCliqueNum s(u, v) : ℝ) - 1)
    have hw : ∀ u v, w u v = w v u := fun u v ↦ by simp only [w, Sym2.eq_swap]
    let W : ℝ := ∑ e ∈ G.edgeFinset, (G.edgeCliqueNum e : ℝ) / ((G.edgeCliqueNum e : ℝ) - 1)
    have hW_lift : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e = W := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => rfl
    have hW_pos : 0 < W := by
      obtain ⟨e₀, he₀⟩ := hE
      have h0_pos : 0 < (G.edgeCliqueNum e₀ : ℝ) / ((G.edgeCliqueNum e₀ : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ G.edgeCliqueNum e₀ := by
          exact_mod_cast G.two_le_edgeCliqueNum_of_mem_edgeFinset he₀
        exact div_pos (by linarith) (by linarith)
      have hnn : ∀ e ∈ G.edgeFinset,
          0 ≤ (G.edgeCliqueNum e : ℝ) / ((G.edgeCliqueNum e : ℝ) - 1) := fun e he ↦ by
        have h2 : (2 : ℝ) ≤ G.edgeCliqueNum e := by
          exact_mod_cast G.two_le_edgeCliqueNum_of_mem_edgeFinset he
        exact div_nonneg (by linarith) (by linarith)
      exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hnn he₀)
    have hray := two_mul_sum_edgeWeight_le_card_mul_weightedSpectralRadius G hw
    rw [hW_lift] at hray
    have hmain := thm_main_le G hw
    have hbd_eq : weightedTuranBound G w hw = Real.sqrt (2 * W) := by
      rw [weightedTuranBound_def]
      congr 2
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have h2 : (2 : ℝ) ≤ G.edgeCliqueNum s(u, v) := by
          exact_mod_cast G.two_le_edgeCliqueNum_of_adj (G.mem_edgeFinset.mp he)
        rw [edgeCliqueFactor_def, Sym2.lift_mk]
        dsimp only [w]
        field_simp [show (G.edgeCliqueNum s(u, v) : ℝ) ≠ 0 by linarith,
          show (G.edgeCliqueNum s(u, v) : ℝ) - 1 ≠ 0 by linarith]
    have hineq : 2 * W ≤ (Fintype.card V : ℝ) * Real.sqrt (2 * W) :=
      hray.trans (mul_le_mul_of_nonneg_left (hmain.trans_eq hbd_eq) (Nat.cast_nonneg _))
    have hsq : (2 * W) ^ 2 ≤ ((Fintype.card V : ℝ) * Real.sqrt (2 * W)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hineq 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have h2W_le : 2 * W ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
    linarith

private lemma one_le_chromaticNumber_toNat {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ G.chromaticNumber.toNat ∧ G.cliqueNum ≤ G.chromaticNumber.toNat := by
  have := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) G.chromaticNumber_le_card
  have hω_le_χ : G.cliqueNum ≤ G.chromaticNumber.toNat := by
    have h := G.cliqueNum_le_chromaticNumber
    rw [← ENat.natCast_toNat hne_top] at h
    exact Nat.cast_le.mp h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1_ω : 1 ≤ G.cliqueNum :=
    (G.one_le_vertexCliqueNum v₀).trans (G.vertexCliqueNum_le_cliqueNum v₀)
  exact ⟨h1_ω.trans hω_le_χ, hω_le_χ⟩

/-- **Weighted Edwards–Elphick theorem (`coro:weighted-Edwards-Elphick`)**: for any nonempty
finite graph `G` with symmetric edge weights `w`,
`1 + λ(G)^2 / (‖A(G)‖_F^2 - λ(G)^2) ≤ χ(G)`. -/
theorem coro_weighted_edwards_elphick {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    1 + weightedSpectralRadius G w ^ 2 /
        (‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2) ≤
      (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨hχ1, hω_le_χ⟩ := one_le_chromaticNumber_toNat G
  have hχ1_real : (1 : ℝ) ≤ G.chromaticNumber.toNat := by exact_mod_cast hχ1
  by_cases hA0 : G.edgeWeightedAdjMatrix w = 0
  · have hrad0 : weightedSpectralRadius G w = 0 := by
      rw [weightedSpectralRadius_def, hA0, Matrix.realSpectralRadius_zero]
    rw [hrad0, hA0]
    simpa using hχ1_real
  · have hlt : weightedSpectralRadius G w ^ 2 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2 :=
      weightedSpectralRadius_sq_lt_frobeniusNorm_sq_of_ne_zero G hw hA0
    have hden_pos : 0 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2 :=
      sub_pos.mpr hlt
    let χ : ℕ := G.chromaticNumber.toNat
    have hχ_pos : (0 : ℝ) < χ := by dsimp [χ]; linarith
    have hmain := thm_main_le G hw
    have hsq_le : weightedSpectralRadius G w ^ 2 ≤ weightedTuranBound G w hw ^ 2 :=
      pow_le_pow_left₀ (weightedSpectralRadius_nonneg G w) hmain 2
    have hbd_le :
        weightedTuranBound G w hw ^ 2 ≤ (1 - 1 / (χ : ℝ)) * ‖G.edgeWeightedAdjMatrix w‖ ^ 2 := by
      rw [weightedTuranBound_def, Real.sq_sqrt (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            exact mul_nonneg (edgeCliqueFactor_nonneg (G.mem_edgeFinset.mp he)) (sq_nonneg _)))]
      rw [frobeniusNorm_sq_edgeWeightedAdjMatrix G w hw]
      have hsum_le :
          ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e * (Sym2.lift ⟨w, hw⟩ e) ^ 2 ≤
            (1 - 1 / (χ : ℝ)) * ∑ e ∈ G.edgeFinset, (Sym2.lift ⟨w, hw⟩ e) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          have hcl_le : G.edgeCliqueNum s(u, v) ≤ χ :=
            (G.edgeCliqueNum_le_cliqueNum _).trans hω_le_χ
          have hfac_le := edgeCliqueFactor_le_of_le hadj hcl_le
          rw [show ((χ : ℝ) - 1) / (χ : ℝ) = 1 - 1 / (χ : ℝ) by
            field_simp [hχ_pos.ne']] at hfac_le
          exact mul_le_mul_of_nonneg_right hfac_le (sq_nonneg _)
      linarith
    have hlam_χ : weightedSpectralRadius G w ^ 2 ≤
        ((χ : ℝ) - 1) * (‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left (hsq_le.trans hbd_le) hχ_pos.le
      rw [← mul_assoc, show (χ : ℝ) * (1 - 1 / (χ : ℝ)) = (χ : ℝ) - 1 by
        field_simp [hχ_pos.ne']] at hmul
      linarith
    have hdiv :
        weightedSpectralRadius G w ^ 2 /
            (‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2) ≤
          (χ : ℝ) - 1 :=
      (div_le_iff₀ hden_pos).mpr hlam_χ
    linarith

/-- **Weighted Cvetković theorem (`coro:weighted-Cvetkovic`)**: for any nonempty finite graph
`G` with symmetric edge weights `w` satisfying `‖A(G)‖_F^2 ≤ 2 ∑_{e ∈ E(G)} w(e)`,
`1 + λ(G) / (n - λ(G)) ≤ χ(G)`. -/
theorem coro_weighted_cvetkovic {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hsum : ‖G.edgeWeightedAdjMatrix w‖ ^ 2 ≤ 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e) :
    1 + weightedSpectralRadius G w /
        ((Fintype.card V : ℝ) - weightedSpectralRadius G w) ≤
      (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨hχ1, _⟩ := one_le_chromaticNumber_toNat G
  have hχ1_real : (1 : ℝ) ≤ G.chromaticNumber.toNat := by exact_mod_cast hχ1
  by_cases hA0 : G.edgeWeightedAdjMatrix w = 0
  · have hrad0 : weightedSpectralRadius G w = 0 := by
      rw [weightedSpectralRadius_def, hA0, Matrix.realSpectralRadius_zero]
    rw [hrad0]
    simpa using hχ1_real
  · have hnorm_pos : 0 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hA0)
    have hray := two_mul_sum_edgeWeight_le_card_mul_weightedSpectralRadius G hw
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hF_le_nlam : ‖G.edgeWeightedAdjMatrix w‖ ^ 2 ≤
        (Fintype.card V : ℝ) * weightedSpectralRadius G w :=
      hsum.trans hray
    have hlam_pos : 0 < weightedSpectralRadius G w :=
      pos_of_mul_pos_right (hnorm_pos.trans_le hF_le_nlam) hn_pos.le
    have hlt : weightedSpectralRadius G w ^ 2 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2 :=
      weightedSpectralRadius_sq_lt_frobeniusNorm_sq_of_ne_zero G hw hA0
    have hlam_lt_n : weightedSpectralRadius G w < (Fintype.card V : ℝ) := by
      have hsq_lt : weightedSpectralRadius G w * weightedSpectralRadius G w <
          (Fintype.card V : ℝ) * weightedSpectralRadius G w := by
        nlinarith [hlt, hF_le_nlam]
      exact (mul_lt_mul_iff_left₀ hlam_pos).mp hsq_lt
    have hden1_pos : 0 < ‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2 :=
      sub_pos.mpr hlt
    have hden_le :
        ‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2 ≤
          weightedSpectralRadius G w * ((Fintype.card V : ℝ) - weightedSpectralRadius G w) := by
      linarith [hF_le_nlam]
    have hfrac_le :
        weightedSpectralRadius G w /
            ((Fintype.card V : ℝ) - weightedSpectralRadius G w) ≤
          weightedSpectralRadius G w ^ 2 /
            (‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2) := by
      calc
        weightedSpectralRadius G w / ((Fintype.card V : ℝ) - weightedSpectralRadius G w)
            = weightedSpectralRadius G w ^ 2 /
                (weightedSpectralRadius G w *
                  ((Fintype.card V : ℝ) - weightedSpectralRadius G w)) := by
          rw [sq, mul_div_mul_left _ _ hlam_pos.ne']
        _ ≤ weightedSpectralRadius G w ^ 2 /
              (‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden1_pos hden_le
    linarith [hfrac_le, coro_weighted_edwards_elphick G hw]

end WeightedCorollaries

end Papers.arxiv_2510_26410
