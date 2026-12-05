module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.CutWeights
public import Papers.arxiv_2503_13409.HighLevelApprox
public import Papers.arxiv_2503_13409.KruskalTreeAlgo
public import Mathlib.MeasureTheory.Measure.Prod

import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Theorem (`thm:main`), Corollary 2 (`cor:main`), and Non-Degenerate Euclidean Witness

This module combines the three algorithmic phases of `arXiv:2503.13409` — Phase 1 (`thm_gammakt` in
`KruskalTreeAlgo`), Phase 2 (`thm_cw` in `CutWeights`), and Phase 3 (`highLevelApprox_isBufApprox`
in `HighLevelApprox`) — to establish the headline theorems of the paper unconditionally under
standard Lean axioms:

1. **Main Theorem (`thm:main`, `main.tex` lines 195–197)**:
   - `thm_main` (`γ > 1, α > 1, ε > 0`): end-to-end `(γ * α)`-approximation of $\mathrm{BUF}_\infty$
     with probability `≥ 1 - 2 / n` over the independent product measure `μ_kt.prod μ_cw` in
     expected time `Õ_{γ,α,ε}((d + 1) n^{1+1/γ²+ε} (log δ + 1) + n^{1+1/α²})`.
   - `thm_main_gamma_one` (`γ = 1, α > 1`): exact MST + Algorithm 3 giving an `α`-approximation
     with probability `≥ 1 - 1 / n`.
2. **Corollary 2 (`cor:main`, `main.tex` lines 544–551)**:
   - `cor_main` (`c > 1, ε > 0`): instantiates `thm_main` at `γ = α = √c` for a `c`-approximation
     with probability `≥ 1 - 2 / n` and subquadratic exponents `1 / c + ε` and `1 / c`.
   - `cor_main_one` (`c = 1`): exact MST + exact cut weights giving a deterministic `1`-approx.
3. **Non-degenerate 4-point 2D Euclidean witness (`witness_nondegenerate_fourPtQuad`)**: jointly
   inhabits all headline predicates (`IsGammaKruskalTree`, `SatisfiesPropertyStar`,
   `OrderedTreeEdges`, `IsApproxCutWeight`, `IsBufApprox`, `DynamicAFNState.Valid`,
   `afnPrefixState`) on a genuine non-ultrametric 4-point set in `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `Papers.arxiv_2503_13409.fourPtQuad`, `quadTree`: concrete 4-point non-ultrametric 2D witness.

## Main results

* `Papers.arxiv_2503_13409.thm_main`, `thm_main_gamma_one`: **Main Theorem (`thm:main`)**.
* `Papers.arxiv_2503_13409.cor_main`, `cor_main_one`: **Corollary 2 (`cor:main`)**.
* `Papers.arxiv_2503_13409.quadTree_isTree`, `witness_nondegenerate_fourPtQuad`: non-degenerate
  joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.DataStructure Cslib.DataStructure.DisjointSet Cslib.DataStructure.AVLTree
open Cslib.DataStructure.NearNeighbor Cslib.Algorithms.Lean.Kruskal Cslib.Probability
open MeasureTheory ProbabilityTheory SimpleGraph Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Main Theorem (`thm:main`) and Corollary 2 (`cor:main`) -/

section MainTheorem

/-- **Main Theorem (`thm:main`, `main.tex` lines 195–197, `γ > 1, α > 1` case)**:
for any `γ > 1`, `α > 1`, and `ε > 0`, there exist Andoni–Indyk ball-carving parameters and
constants independent of `d`, `n`, and the point set such that for every `d : ℕ`, `n ≥ 2`, and
injective Euclidean configuration `pts : Fin n → EuclideanSpace ℝ (Fin d)` with spread `δ`,
combining Phase 1 (`thm_gammakt`, multi-scale Local-BFS + Kruskal) with Phase 2 (`thm_cw`,
Algorithm 3 with Dynamic Partition AFN) and Phase 3 (Algorithm 1, Cartesian tree) over the
independent product measure `μ_kt.prod μ_cw`:
1. Achieves Phase-1 parameter & expected-work bounds `Õ_{γ,ε}((d + 1) n^{1+1/γ²+ε} (log δ + 1))`
   and Phase-2 space/query/AVL/Union-Find bounds `Õ_α(n^{1+1/α²})`;
2. Outputs a `(γ * α)`-approximation of $\mathrm{BUF}_\infty$ with probability at least
   `1 - 2 / n` (proved unconditionally under standard Lean axioms). -/
theorem thm_main {γ α ε : ℝ} (hγ : 1 < γ) (hα : 1 < α) (hε : 0 < ε) :
    ∃ (t U : ℕ) (τ₀ w p₁ p₂ C_hash C_K : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 1 < τ₀ ∧ τ₀ < γ ∧ 0 < w ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₂ < p₁ ∧
      0 < C_hash ∧ 0 < C_K ∧
      ∀ (d n : ℕ) (_hn : 2 ≤ n) (pts : Fin n → EuclideanSpace ℝ (Fin d))
        (hpts : Function.Injective pts),
        let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
        let δ := metricSpread (Fin n)
        let K_kt : ℕ := ⌈Real.log δ / Real.log τ₀⌉₊ + 1
        let k_and := numHashes n p₂
        let R : Fin K_kt → ℝ := fun k ↦ minPairDist (Fin n) * τ₀ ^ k.1
        let L_kt : ℕ := ⌈(3 * Real.log n + Real.log K_kt) /
          (p₁ * (n : ℝ) ^ (-(1 / γ ^ 2 + ε)))⌉₊
        let baseSeed := Measure.pi fun _ : Fin k_and ↦ andoniIndykMeasure d t U w
        let scaleHash : Fin K_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))) →
            Fin n → (Fin k_and → Option (Fin U × (Fin t → ℤ))) :=
          fun k i x ↦ andHash (andoniIndykHash d t U w) k_and i ((R k)⁻¹ • pts x)
        let μ_kt : Measure (Fin K_kt → Fin L_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))) :=
          Measure.pi fun _ : Fin K_kt ↦ Measure.pi fun _ : Fin L_kt ↦ baseSeed
        let K_cw := afnNumCopies n
        let L_cw := afnNumDirs n α
        let M_cw := afnTopM n α
        let μ_cw : Measure (Fin K_cw → Fin L_cw → EuclideanSpace ℝ (Fin d)) :=
          Measure.pi fun _ : Fin K_cw ↦
            Measure.pi fun _ : Fin L_cw ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
        let ordOf : (T₀ : SimpleGraph (Fin n)) → OrderedTreeEdges T₀ sym2Dist :=
          fun T₀ ↦ Classical.choice (OrderedTreeEdges.exists_orderedTreeEdges T₀ sym2Dist)
        let treeOf : (Fin K_kt → Fin L_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))) → SimpleGraph (Fin n) :=
          fun s₁ ↦ multiScaleKruskalTree scaleHash (γ / τ₀) R s₁
        -- Phase 1 (`thm_gammakt`) parameter, edge, expected work, hash, and Kruskal UF bounds
        ((K_kt : ℝ) ≤ C_K * (Real.log δ + 1)) ∧
        ((L_kt : ℝ) ≤ ((3 * Real.log n + Real.log K_kt) / p₁) * (n : ℝ) ^ (1 / γ ^ 2 + ε) + 1) ∧
        (∀ s₁ : Fin K_kt → Fin L_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))),
          (multiScaleEdges scaleHash (γ / τ₀) R s₁ (List.finRange n)).length ≤ K_kt * L_kt * n) ∧
        (∫⁻ s₁, (multiScaleWork scaleHash (γ / τ₀) R s₁ (List.finRange n) : ℝ≥0∞) ∂μ_kt ≤
          ENNReal.ofReal (7 / 2 * (K_kt : ℝ) * (L_kt : ℝ) * (n : ℝ))) ∧
        (((K_kt * L_kt * n * (k_and * andoniIndykEvalOps d t U) : ℕ) : ℝ) ≤
          (K_kt : ℝ) * (L_kt : ℝ) * (n : ℝ) * C_hash * ((d : ℝ) + 1) * (Real.log n + 1)) ∧
        -- Phase 2 (`thm_cw`) parameter, space, query, AVL-visit, and UF bounds
        ((L_cw : ℝ) ≤ Real.log 4 * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.log n) + α) *
          (n : ℝ) ^ (1 / α ^ 2) + 1) ∧
        (M_cw = 4 * L_cw + 1) ∧
        ((K_cw : ℝ) ≤ 3 * Real.log n / Real.log 2 + 1) ∧
        (∀ s₁ (dirs : Fin K_cw → Fin L_cw → EuclideanSpace ℝ (Fin d)), (treeOf s₁).IsTree →
          (∀ k ≤ (ordOf (treeOf s₁)).edges.length,
            (afnPrefixState (M := M_cw) pts dirs (ordOf (treeOf s₁)).edges k).totalNodes ≤
              K_cw * L_cw * n) ∧
          approxCutWeightsQueries (M := M_cw) pts dirs (ordOf (treeOf s₁)) ≤ n * Nat.log 2 n ∧
          approxCutWeightsQueryVisits (M := M_cw) pts dirs (ordOf (treeOf s₁)) ≤
            n * Nat.log 2 n *
              (K_cw * ((L_cw + M_cw) * (6 * Nat.log 2 (L_cw + 1) + 4 * Nat.log 2 (M_cw + 1)))) ∧
          approxCutWeightsMergeVisits (M := M_cw) pts dirs (ordOf (treeOf s₁)) ≤
            n * Nat.log 2 n * (K_cw * L_cw * (6 * Nat.log 2 (M_cw + 2))) ∧
          total id (UnionFind.run (UnionFind.init n)
              (algoCWDisjointSetClient (ordOf (treeOf s₁)).edges)).traces ≤
            (2 * (ordOf (treeOf s₁)).edges.length) * (5 * Nat.inverseAckermann n + 2)) ∧
        -- End-to-end `(γ * α)`-approximation of `BUF_∞` with probability `≥ 1 - 2 / n`
        (μ_kt.prod μ_cw).real {p |
          ¬ ∃ (hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf p.1))
              (hacw : IsApproxCutWeight α (ordOf (treeOf p.1)).cutWeight
                (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1)))),
            IsBufApprox (γ * α)
              (highLevelApproxUltrametric hKT.isTree (ordOf (treeOf p.1))
                (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1))) hacw)} ≤
          2 / (n : ℝ) := by
  obtain ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀1, hτ₀γ, hw, hp₁, hp₂, hp₂₁,
    hChash, hCK, hkt⟩ := thm_gammakt hγ hε
  refine ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀1, hτ₀γ, hw, hp₁, hp₂, hp₂₁,
    hChash, hCK, ?_⟩
  intro d n hn pts hpts
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  intro _ δ K_kt k_and R L_kt baseSeed scaleHash μ_kt K_cw L_cw M_cw μ_cw ordOf treeOf
  have : IsProbabilityMeasure (andoniIndykMeasure d t U w) :=
    isProbabilityMeasure_andoniIndykMeasure d t U hw
  have : IsProbabilityMeasure baseSeed := by dsimp only [baseSeed]; infer_instance
  have : IsProbabilityMeasure μ_kt := by dsimp only [μ_kt]; infer_instance
  have : IsProbabilityMeasure μ_cw := by dsimp only [μ_cw]; infer_instance
  obtain ⟨hK_kt, hL_kt, hedges, hwork, hhash, hfail_kt⟩ := hkt d n hn pts hpts
  refine ⟨hK_kt, hL_kt, fun s₁ ↦ (hedges s₁).1, hwork, hhash,
    afnNumDirs_le hn hα, afnTopM_eq n α, afnNumCopies_le (by omega),
    fun s₁ dirs hT ↦ by
      have hc := lemma_algocw_complexity (α := α) pts hT (ordOf (treeOf s₁)) dirs
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩, ?_⟩
  -- Product-measure union bound `≤ 1 / n + 1 / n = 2 / n` via finite collision-pattern partition.
  classical
  let Ω₁ := Fin K_kt → Fin L_kt → (Fin k_and →
    (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))
  let Ω₂ := Fin K_cw → Fin L_cw → EuclideanSpace ℝ (Fin d)
  let Idx := Fin K_kt × Fin L_kt × Fin n × Fin n
  let colVec : Ω₁ → (Idx → Bool) := fun s₁ idx ↦
    decide (scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.1 =
      scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.2)
  let Atom : (Idx → Bool) → Set Ω₁ := fun v ↦ {s₁ | colVec s₁ = v}
  have hAtom_meas : ∀ v : Idx → Bool, MeasurableSet (Atom v) := fun v ↦ by
    have heq : Atom v = ⋂ idx : Idx,
        {s₁ : Ω₁ | decide (scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.1 =
          scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.2) = v idx} := by
      ext s₁; simp [Atom, colVec, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun idx ↦ ?_
    have hE_meas : MeasurableSet
        {s₁ : Ω₁ | scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.1 =
          scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.2} := by
      have hpre : {s₁ : Ω₁ | scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.1 =
            scaleHash idx.1 (s₁ idx.1 idx.2.1) idx.2.2.2} =
          (fun s₁ : Ω₁ ↦ s₁ idx.1 idx.2.1) ⁻¹'
            (Set.pi Set.univ fun _ : Fin k_and ↦
              {p | andoniIndykHash d t U w p ((R idx.1)⁻¹ • pts idx.2.2.1) =
                andoniIndykHash d t U w p ((R idx.1)⁻¹ • pts idx.2.2.2)}) := by
        ext s₁
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, scaleHash, andHash,
          funext_iff]
      rw [hpre]
      exact (MeasurableSet.univ_pi fun _ ↦
        measurableSet_andoniIndykHash_eq d t U hw _ _).preimage
        ((measurable_pi_apply idx.2.1).comp (measurable_pi_apply idx.1))
    cases hv : v idx
    · convert hE_meas.compl using 1
      ext s₁; simp
    · convert hE_meas using 1
      ext s₁; simp
  have hAtom_disj : Set.PairwiseDisjoint (Set.univ : Set (Idx → Bool)) Atom := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro s₁ h1 h2
    exact hne (h1.symm.trans h2)
  have hTree_const : ∀ {v : Idx → Bool} {s₁ s₂ : Ω₁},
      s₁ ∈ Atom v → s₂ ∈ Atom v → treeOf s₁ = treeOf s₂ := fun {v s₁ s₂} h1 h2 ↦ by
    refine multiScaleKruskalTree_congr scaleHash (γ / τ₀) R fun k l x y ↦ ?_
    have h1' : colVec s₁ (k, l, x, y) = v (k, l, x, y) := congrFun h1 (k, l, x, y)
    have h2' : colVec s₂ (k, l, x, y) = v (k, l, x, y) := congrFun h2 (k, l, x, y)
    exact decide_eq_decide.mp (h1'.trans h2'.symm)
  let BadKT : Set Ω₁ :=
    {s₁ | ¬ IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf s₁)}
  let GoodV : Finset (Idx → Bool) :=
    Finset.univ.filter fun v ↦ ∃ s₁ ∈ Atom v,
      IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf s₁)
  let BadCW : SimpleGraph (Fin n) → Set Ω₂ := fun T₀ ↦
    {dirs | ¬ IsApproxCutWeight α (ordOf T₀).cutWeight
      (approxCutWeights (M := M_cw) pts dirs α (ordOf T₀))}
  let treeV : (Idx → Bool) → SimpleGraph (Fin n) := fun v ↦
    if h : ∃ s₁ ∈ Atom v, IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf s₁)
    then treeOf (Classical.choose h) else ⊥
  have hGoodV_kt : ∀ v ∈ GoodV,
      IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeV v) := fun v hv ↦ by
    have hex : ∃ s₁ ∈ Atom v,
        IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf s₁) :=
      (Finset.mem_filter.mp hv).2
    simp only [treeV, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2
  have hGoodV_eq : ∀ v ∈ GoodV, ∀ s₁ ∈ Atom v, treeOf s₁ = treeV v := fun v hv s₁ hs₁ ↦ by
    have hex : ∃ s₁ ∈ Atom v,
        IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf s₁) :=
      (Finset.mem_filter.mp hv).2
    simp only [treeV, hex, ↓reduceDIte]
    exact hTree_const hs₁ (Classical.choose_spec hex).1
  -- Containment of total failure event in `(BadKT ×ˢ univ) ∪ ⋃ v ∈ GoodV, Atom v ×ˢ BadCW`.
  have hsub : {p : Ω₁ × Ω₂ |
      ¬ ∃ (hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf p.1))
          (hacw : IsApproxCutWeight α (ordOf (treeOf p.1)).cutWeight
            (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1)))),
        IsBufApprox (γ * α)
          (highLevelApproxUltrametric hKT.isTree (ordOf (treeOf p.1))
            (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1))) hacw)} ⊆
      (BadKT ×ˢ (Set.univ : Set Ω₂)) ∪ ⋃ v ∈ GoodV, Atom v ×ˢ BadCW (treeV v) := by
    intro p hp
    by_cases hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf p.1)
    · right
      let v := colVec p.1
      have hp_atom : p.1 ∈ Atom v := rfl
      have hv_good : v ∈ GoodV := Finset.mem_filter.mpr ⟨Finset.mem_univ v, p.1, hp_atom, hKT⟩
      have hTeq : treeOf p.1 = treeV v := hGoodV_eq v hv_good p.1 hp_atom
      refine Set.mem_biUnion hv_good ⟨hp_atom, ?_⟩
      intro hacw_v
      apply hp
      have hacw : IsApproxCutWeight α (ordOf (treeOf p.1)).cutWeight
          (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1))) := by
        rw [hTeq]; exact hacw_v
      exact ⟨hKT, hacw, highLevelApprox_isBufApprox hγ.le hα.le hKT _ _ hacw⟩
    · exact Or.inl ⟨hKT, Set.mem_univ p.2⟩
  -- Bound each `μ_cw (BadCW (treeV v)) ≤ ENNReal.ofReal n⁻¹` for `v ∈ GoodV`.
  have hBadCW_le : ∀ v ∈ GoodV, μ_cw (BadCW (treeV v)) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := fun v hv ↦ by
    have hT := (hGoodV_kt v hv).isTree
    have h1 := lemma_algocw_correct hn hα pts hpts hT (ordOf (treeV v))
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_cw (BadCW (treeV v)))]
    exact ENNReal.ofReal_le_ofReal h1
  have hBadKT_le : μ_kt BadKT ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_kt BadKT)]
    exact ENNReal.ofReal_le_ofReal hfail_kt
  have hsum_atoms : ∑ v ∈ GoodV, μ_kt (Atom v) ≤ 1 := by
    rw [← measure_biUnion_finset (hAtom_disj.subset (by simp)) (fun v _ ↦ hAtom_meas v)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hmeas_le : (μ_kt.prod μ_cw) {p : Ω₁ × Ω₂ |
      ¬ ∃ (hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ (treeOf p.1))
          (hacw : IsApproxCutWeight α (ordOf (treeOf p.1)).cutWeight
            (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1)))),
        IsBufApprox (γ * α)
          (highLevelApproxUltrametric hKT.isTree (ordOf (treeOf p.1))
            (approxCutWeights (M := M_cw) pts p.2 α (ordOf (treeOf p.1))) hacw)} ≤
      ENNReal.ofReal (2 / (n : ℝ)) := by
    calc (μ_kt.prod μ_cw) _
        ≤ (μ_kt.prod μ_cw)
            ((BadKT ×ˢ Set.univ) ∪ ⋃ v ∈ GoodV, Atom v ×ˢ BadCW (treeV v)) := measure_mono hsub
      _ ≤ (μ_kt.prod μ_cw) (BadKT ×ˢ Set.univ) +
            (μ_kt.prod μ_cw) (⋃ v ∈ GoodV, Atom v ×ˢ BadCW (treeV v)) := measure_union_le _ _
      _ ≤ μ_kt BadKT * μ_cw Set.univ +
            ∑ v ∈ GoodV, (μ_kt.prod μ_cw) (Atom v ×ˢ BadCW (treeV v)) := by
          rw [Measure.prod_prod]
          exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ = μ_kt BadKT + ∑ v ∈ GoodV, μ_kt (Atom v) * μ_cw (BadCW (treeV v)) := by
          simp only [measure_univ, mul_one, Measure.prod_prod]
      _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹) +
            ∑ v ∈ GoodV, μ_kt (Atom v) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
          refine add_le_add hBadKT_le (Finset.sum_le_sum fun v hv ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hBadCW_le v hv) (by positivity)
      _ = ENNReal.ofReal ((n : ℝ)⁻¹) +
            (∑ v ∈ GoodV, μ_kt (Atom v)) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹) + 1 * ENNReal.ofReal ((n : ℝ)⁻¹) := by
          gcongr
      _ = ENNReal.ofReal (2 / (n : ℝ)) := by
          rw [one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Main Theorem (`thm:main`, `main.tex` line 196, `γ = 1, α > 1` endpoint)**:
computing an exact minimum spanning tree `T` of `(⊤, sym2Dist)` via Kruskal's algorithm (`O(n²)`
edges, matching `n^{1+1/1²} = n²`) and running Algorithm 3 (`approxCutWeights`) yields an
`α`-approximation of $\mathrm{BUF}_\infty$ with probability at least `1 - 1 / n`. -/
theorem thm_main_gamma_one {d n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (hpts : Function.Injective pts) :
    let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
    let T : SimpleGraph (Fin n) := by
      classical exact toSimpleGraph (kruskalGraph (⊤ : SimpleGraph (Fin n)) sym2Dist)
    let ord : OrderedTreeEdges T sym2Dist :=
      Classical.choice (OrderedTreeEdges.exists_orderedTreeEdges T sym2Dist)
    let K_cw := afnNumCopies n
    let L_cw := afnNumDirs n α
    let M_cw := afnTopM n α
    let μ_cw : Measure (Fin K_cw → Fin L_cw → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin K_cw ↦
        Measure.pi fun _ : Fin L_cw ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist 1 T ∧
    (∀ dirs : Fin K_cw → Fin L_cw → EuclideanSpace ℝ (Fin d),
      approxCutWeightsQueries (M := M_cw) pts dirs ord ≤ n * Nat.log 2 n) ∧
    μ_cw.real {dirs |
      ¬ ∃ (hT : T.IsTree)
          (hacw : IsApproxCutWeight α ord.cutWeight (approxCutWeights (M := M_cw) pts dirs α ord)),
        IsBufApprox α
          (highLevelApproxUltrametric hT ord (approxCutWeights (M := M_cw) pts dirs α ord) hacw)} ≤
      (n : ℝ)⁻¹ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  intro _ T ord K_cw L_cw M_cw μ_cw
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected :=
    ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact .rfl
      · exact SimpleGraph.Adj.reachable (by simp [huv])⟩
  have hMST : (⊤ : SimpleGraph (Fin n)).IsMST sym2Dist T := by
    dsimp only [T]
    exact kruskalGraph_isMST hconn sym2Dist
  have hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist 1 T :=
    mst_isOneKruskalTree
      (fun e _ ↦ by induction e using Sym2.ind with | _ a b => rw [sym2Dist_mk]; exact dist_nonneg)
      hMST
  have hcw := lemma_algocw_correct hn hα pts hpts hKT.isTree ord
  refine ⟨hKT, fun dirs ↦ (lemma_algocw_complexity (α := α) pts hKT.isTree ord dirs).2.1, ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hcw
  intro dirs hfail hacw
  apply hfail
  refine ⟨hKT.isTree, hacw, ?_⟩
  simpa only [one_mul] using highLevelApprox_isBufApprox le_rfl hα.le hKT ord _ hacw

/-- **Corollary 2 (`cor:main`, `main.tex` lines 544–551, `c > 1` case)**:
for every `c > 1` and `ε > 0`, instantiating `thm_main` at `γ = α = √c` yields an unconditional
Euclidean algorithm computing a `c`-approximation of $\mathrm{BUF}_\infty$ with probability at
least `1 - 2 / n` in `Õ_{c,ε}((d + 1) n^{1+1/c+ε} (log δ + 1))` expected time and space. -/
theorem cor_main {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ (t U : ℕ) (τ₀ w p₁ p₂ C_hash C_K : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 1 < τ₀ ∧ τ₀ < Real.sqrt c ∧ 0 < w ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₂ < p₁ ∧
      0 < C_hash ∧ 0 < C_K ∧
      ∀ (d n : ℕ) (_hn : 2 ≤ n) (pts : Fin n → EuclideanSpace ℝ (Fin d))
        (hpts : Function.Injective pts),
        let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
        let δ := metricSpread (Fin n)
        let K_kt : ℕ := ⌈Real.log δ / Real.log τ₀⌉₊ + 1
        let k_and := numHashes n p₂
        let R : Fin K_kt → ℝ := fun k ↦ minPairDist (Fin n) * τ₀ ^ k.1
        let L_kt : ℕ := ⌈(3 * Real.log n + Real.log K_kt) /
          (p₁ * (n : ℝ) ^ (-(1 / c + ε)))⌉₊
        let baseSeed := Measure.pi fun _ : Fin k_and ↦ andoniIndykMeasure d t U w
        let scaleHash : Fin K_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))) →
            Fin n → (Fin k_and → Option (Fin U × (Fin t → ℤ))) :=
          fun k i x ↦ andHash (andoniIndykHash d t U w) k_and i ((R k)⁻¹ • pts x)
        let μ_kt : Measure (Fin K_kt → Fin L_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))) :=
          Measure.pi fun _ : Fin K_kt ↦ Measure.pi fun _ : Fin L_kt ↦ baseSeed
        let K_cw := afnNumCopies n
        let L_cw := afnNumDirs n (Real.sqrt c)
        let M_cw := afnTopM n (Real.sqrt c)
        let μ_cw : Measure (Fin K_cw → Fin L_cw → EuclideanSpace ℝ (Fin d)) :=
          Measure.pi fun _ : Fin K_cw ↦
            Measure.pi fun _ : Fin L_cw ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
        let ordOf : (T₀ : SimpleGraph (Fin n)) → OrderedTreeEdges T₀ sym2Dist :=
          fun T₀ ↦ Classical.choice (OrderedTreeEdges.exists_orderedTreeEdges T₀ sym2Dist)
        let treeOf : (Fin K_kt → Fin L_kt → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))) → SimpleGraph (Fin n) :=
          fun s₁ ↦ multiScaleKruskalTree scaleHash (Real.sqrt c / τ₀) R s₁
        ((K_kt : ℝ) ≤ C_K * (Real.log δ + 1)) ∧
        ((L_kt : ℝ) ≤ ((3 * Real.log n + Real.log K_kt) / p₁) * (n : ℝ) ^ (1 / c + ε) + 1) ∧
        ((L_cw : ℝ) ≤ Real.log 4 * Real.sqrt (2 * Real.pi) *
          (Real.sqrt (2 * Real.log n) + Real.sqrt c) * (n : ℝ) ^ (1 / c) + 1) ∧
        (∫⁻ s₁, (multiScaleWork scaleHash (Real.sqrt c / τ₀) R s₁ (List.finRange n) : ℝ≥0∞) ∂μ_kt ≤
          ENNReal.ofReal (7 / 2 * (K_kt : ℝ) * (L_kt : ℝ) * (n : ℝ))) ∧
        (μ_kt.prod μ_cw).real {p |
          ¬ ∃ (hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist (Real.sqrt c)
                (treeOf p.1))
              (hacw : IsApproxCutWeight (Real.sqrt c) (ordOf (treeOf p.1)).cutWeight
                (approxCutWeights (M := M_cw) pts p.2 (Real.sqrt c) (ordOf (treeOf p.1)))),
            IsBufApprox c
              (highLevelApproxUltrametric hKT.isTree (ordOf (treeOf p.1))
                (approxCutWeights (M := M_cw) pts p.2 (Real.sqrt c) (ordOf (treeOf p.1)))
                hacw)} ≤
          2 / (n : ℝ) := by
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt (by linarith)
  have hmul : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (by linarith)
  have hgt1 : 1 < Real.sqrt c := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  obtain ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀1, hτ₀γ, hw, hp₁, hp₂, hp₂₁,
    hChash, hCK, hmain⟩ := thm_main hgt1 hgt1 hε
  refine ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀1, hτ₀γ, hw, hp₁, hp₂, hp₂₁,
    hChash, hCK, ?_⟩
  intro d n hn pts hpts _ δ K_kt k_and R L_kt baseSeed scaleHash μ_kt K_cw L_cw M_cw μ_cw ordOf
    treeOf
  have hm := hmain d n hn pts hpts
  have hL_eq : ⌈(3 * Real.log n + Real.log K_kt) /
      (p₁ * (n : ℝ) ^ (-(1 / Real.sqrt c ^ 2 + ε)))⌉₊ = L_kt := by
    dsimp only [L_kt]; rw [hsq]
  dsimp only at hm
  have hgoal : ∀ (L : ℕ), L = ⌈(3 * Real.log n + Real.log K_kt) /
      (p₁ * (n : ℝ) ^ (-(1 / Real.sqrt c ^ 2 + ε)))⌉₊ →
      ((K_kt : ℝ) ≤ C_K * (Real.log δ + 1)) ∧
      ((L : ℝ) ≤ ((3 * Real.log n + Real.log K_kt) / p₁) * (n : ℝ) ^ (1 / c + ε) + 1) ∧
      ((L_cw : ℝ) ≤ Real.log 4 * Real.sqrt (2 * Real.pi) *
        (Real.sqrt (2 * Real.log n) + Real.sqrt c) * (n : ℝ) ^ (1 / c) + 1) ∧
      (∫⁻ s₁ : Fin K_kt → Fin L → (Fin k_and →
          (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))),
          (multiScaleWork scaleHash (Real.sqrt c / τ₀) R s₁ (List.finRange n) : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin K_kt ↦ Measure.pi fun _ : Fin L ↦ baseSeed) ≤
        ENNReal.ofReal (7 / 2 * (K_kt : ℝ) * (L : ℝ) * (n : ℝ))) ∧
      ((Measure.pi fun _ : Fin K_kt ↦ Measure.pi fun _ : Fin L ↦ baseSeed).prod μ_cw).real {p |
        ¬ ∃ (hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist (Real.sqrt c)
              (multiScaleKruskalTree scaleHash (Real.sqrt c / τ₀) R p.1))
            (hacw : IsApproxCutWeight (Real.sqrt c)
              (ordOf (multiScaleKruskalTree scaleHash (Real.sqrt c / τ₀) R p.1)).cutWeight
              (approxCutWeights (M := M_cw) pts p.2 (Real.sqrt c)
                (ordOf (multiScaleKruskalTree scaleHash (Real.sqrt c / τ₀) R p.1)))),
          IsBufApprox c
            (highLevelApproxUltrametric hKT.isTree
              (ordOf (multiScaleKruskalTree scaleHash (Real.sqrt c / τ₀) R p.1))
              (approxCutWeights (M := M_cw) pts p.2 (Real.sqrt c)
                (ordOf (multiScaleKruskalTree scaleHash (Real.sqrt c / τ₀) R p.1)))
              hacw)} ≤
        2 / (n : ℝ) := by
    rintro _ rfl
    refine ⟨hm.1, ?_, ?_, hm.2.2.2.1, ?_⟩
    · have h1 := hm.2.1; conv_lhs => rw [hsq]
      rw [hsq] at h1; exact h1
    · have h2 := hm.2.2.2.2.2.1; rw [hsq] at h2; exact h2
    · simpa only [hmul] using hm.2.2.2.2.2.2.2.2.2
  exact hgoal L_kt hL_eq.symm

/-- **Corollary 2 (`cor:main`, `main.tex` line 546, `c = 1` exact base case)**:
computing an exact MST of `(⊤, sym2Dist)` together with exact cut weights produces a deterministic
`1`-approximation (exact optimal solution) of $\mathrm{BUF}_\infty$. -/
theorem cor_main_one {d n : ℕ} (hn : 2 ≤ n)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (hpts : Function.Injective pts) :
    let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
    ∃ Δ : UltrametricOn (Fin n), IsBufApprox 1 Δ := by
  classical
  intro _
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected :=
    ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact .rfl
      · exact SimpleGraph.Adj.reachable (by simp [huv])⟩
  have hMST : (⊤ : SimpleGraph (Fin n)).IsMST sym2Dist
      (toSimpleGraph (kruskalGraph (⊤ : SimpleGraph (Fin n)) sym2Dist)) :=
    kruskalGraph_isMST hconn sym2Dist
  let ord : OrderedTreeEdges (toSimpleGraph (kruskalGraph (⊤ : SimpleGraph (Fin n)) sym2Dist))
      sym2Dist := Classical.choice (OrderedTreeEdges.exists_orderedTreeEdges _ sym2Dist)
  exact ⟨highLevelApproxUltrametric hMST.1.2 ord ord.cutWeight
      (IsApproxCutWeight.refl ord.cutWeight),
    exact_buf_of_isMST hMST ord⟩

end MainTheorem

/-! ### Non-Degenerate 4-Point 2D Euclidean Joint-Hypothesis Witness -/

section NonDegenerateWitness

/-- Concrete 4-point non-ultrametric Euclidean configuration in `ℝ²`:
`p₀ = (0, 0)`, `p₁ = (1, 0)`, `p₂ = (1, 2)`, `p₃ = (0, 3)`. -/
noncomputable def fourPtQuad : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1, 2]
  | 3 => WithLp.toLp 2 ![0, 3]

/-- Path spanning tree `0 — 1 — 2 — 3` on `Fin 4` (the exact MST of `fourPtQuad`). -/
def quadTree : SimpleGraph (Fin 4) :=
  graphOfEdges [(0, 1), (2, 3), (1, 2)]

/-- `fourPtQuad` is injective (all four points are pairwise distinct in `ℝ²`). -/
theorem fourPtQuad_injective : Function.Injective fourPtQuad := by
  intro i j hij
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hij
  fin_cases i <;> fin_cases j <;> simp [fourPtQuad] at h0 h1 ⊢

private theorem fourPtQuad_dist_sq (i j : Fin 4) :
    Dist.dist (fourPtQuad i) (fourPtQuad j) ^ 2 =
      ((fourPtQuad i).ofLp 0 - (fourPtQuad j).ofLp 0) ^ 2 +
      ((fourPtQuad i).ofLp 1 - (fourPtQuad j).ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- `quadTree` is a tree on `Fin 4` (connected with 3 edges). -/
theorem quadTree_isTree : quadTree.IsTree := by
  classical
  have h01 : quadTree.Adj 0 1 := by
    rw [quadTree, graphOfEdges_adj]; exact ⟨⟨(0, 1), by simp, rfl⟩, by decide⟩
  have h12 : quadTree.Adj 1 2 := by
    rw [quadTree, graphOfEdges_adj]; exact ⟨⟨(1, 2), by simp, rfl⟩, by decide⟩
  have h23 : quadTree.Adj 2 3 := by
    rw [quadTree, graphOfEdges_adj]; exact ⟨⟨(2, 3), by simp, rfl⟩, by decide⟩
  have hconn : quadTree.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ x : Fin 4, quadTree.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact .rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  have hedge : quadTree.edgeFinset = {s(0, 1), s(2, 3), s(1, 2)} := by
    ext e
    rw [mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [quadTree, mem_edgeSet, graphOfEdges_adj, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  change quadTree.edgeFinset.card + 1 = Fintype.card (Fin 4)
  rw [hedge]
  have hcard : ({s((0 : Fin 4), 1), s(2, 3), s(1, 2)} : Finset (Sym2 (Fin 4))).card = 3 := by
    decide
  rw [hcard]
  decide

/-- **Joint non-vacuity witness on a genuine non-ultrametric 4-point 2D Euclidean space**:
`fourPtQuad ⊆ EuclideanSpace ℝ (Fin 2)` is injective, genuinely non-ultrametric
(`dist 0 2 = √5 > 2 = max (dist 0 1) (dist 1 2)`), its path spanning tree `quadTree` satisfies
Property `(*)` (`SatisfiesPropertyStar 1 quadTree`) and is a `1`-Kruskal tree (hence a `γ`-KT for
every `γ ≥ 1`), admits an explicit non-decreasing `OrderedTreeEdges` ordering, yields a valid
`2`-approximation of $\mathrm{BUF}_\infty$ via Algorithm 1, and inhabits `DynamicAFNState.Valid`
across every step of `afnPrefixState`. -/
theorem witness_nondegenerate_fourPtQuad :
    let _ : MetricSpace (Fin 4) := MetricSpace.induced fourPtQuad fourPtQuad_injective inferInstance
    (¬ ∀ x y z : Fin 4, Dist.dist x z ≤ max (Dist.dist x y) (Dist.dist y z)) ∧
    SatisfiesPropertyStar 1 quadTree ∧
    IsGammaKruskalTree (⊤ : SimpleGraph (Fin 4)) sym2Dist 1 quadTree ∧
    ∃ (ord : OrderedTreeEdges quadTree sym2Dist),
      ord.edges = [(0, 1), (2, 3), (1, 2)] ∧
      IsBufApprox 2 (highLevelApproxUltrametric quadTree_isTree ord
        (fun i ↦ 2 * ord.cutWeight i)
        (isApproxCutWeight_iff.mpr fun i ↦ ⟨by
            obtain ⟨x, _, y, _, heq⟩ := ord.exists_mem_cutWeight_eq i
            linarith [dist_nonneg (x := x) (y := y)],
          le_rfl⟩)) ∧
      (∀ k ≤ 3,
        (afnPrefixState (M := afnTopM 4 2) fourPtQuad
          (fun (_ : Fin (afnNumCopies 4)) (_ : Fin (afnNumDirs 4 2)) ↦ 0) ord.edges k).Valid) := by
  intro _
  have hd01 : Dist.dist (0 : Fin 4) 1 = 1 := by
    have hsq' : Dist.dist (0 : Fin 4) 1 ^ 2 = 1 := by
      change Dist.dist (fourPtQuad 0) (fourPtQuad 1) ^ 2 = 1
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]
    nlinarith [dist_nonneg (x := (0 : Fin 4)) (y := 1)]
  have hd12 : Dist.dist (1 : Fin 4) 2 = 2 := by
    have hsq' : Dist.dist (1 : Fin 4) 2 ^ 2 = 4 := by
      change Dist.dist (fourPtQuad 1) (fourPtQuad 2) ^ 2 = 4
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]; norm_num
    nlinarith [dist_nonneg (x := (1 : Fin 4)) (y := 2)]
  have hd23_lo : 1 ≤ Dist.dist (2 : Fin 4) 3 := by
    have hsq' : Dist.dist (2 : Fin 4) 3 ^ 2 = 2 := by
      change Dist.dist (fourPtQuad 2) (fourPtQuad 3) ^ 2 = 2
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]; norm_num
    nlinarith [dist_nonneg (x := (2 : Fin 4)) (y := 3)]
  have hd23_hi : Dist.dist (2 : Fin 4) 3 ≤ 2 := by
    have hsq' : Dist.dist (2 : Fin 4) 3 ^ 2 = 2 := by
      change Dist.dist (fourPtQuad 2) (fourPtQuad 3) ^ 2 = 2
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]; norm_num
    nlinarith [dist_nonneg (x := (2 : Fin 4)) (y := 3)]
  have hd02_gt2 : 2 < Dist.dist (0 : Fin 4) 2 := by
    have hsq' : Dist.dist (0 : Fin 4) 2 ^ 2 = 5 := by
      change Dist.dist (fourPtQuad 0) (fourPtQuad 2) ^ 2 = 5
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]; norm_num
    nlinarith [dist_nonneg (x := (0 : Fin 4)) (y := 2)]
  have hd03_gt2 : 2 < Dist.dist (0 : Fin 4) 3 := by
    have hsq' : Dist.dist (0 : Fin 4) 3 ^ 2 = 9 := by
      change Dist.dist (fourPtQuad 0) (fourPtQuad 3) ^ 2 = 9
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]; norm_num
    nlinarith [dist_nonneg (x := (0 : Fin 4)) (y := 3)]
  have hd13_gt2 : 2 < Dist.dist (1 : Fin 4) 3 := by
    have hsq' : Dist.dist (1 : Fin 4) 3 ^ 2 = 10 := by
      change Dist.dist (fourPtQuad 1) (fourPtQuad 3) ^ 2 = 10
      rw [fourPtQuad_dist_sq]; simp [fourPtQuad]; norm_num
    nlinarith [dist_nonneg (x := (1 : Fin 4)) (y := 3)]
  -- Every edge of `quadTree` has weight `≤ 2`.
  have hedge_le2 : ∀ e ∈ quadTree.edgeSet, sym2Dist e ≤ 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : quadTree.Adj a b := quadTree.mem_edgeSet.mp he
      rw [quadTree, graphOfEdges_adj] at hab
      rcases hab.1 with ⟨p, hp, hsym⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [sym2Dist_mk]
      rcases hp with rfl | rfl | rfl
      · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith
        · rw [_root_.dist_comm]; linarith
      · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hd23_hi
        · rw [_root_.dist_comm]; exact hd23_hi
      · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith
        · rw [_root_.dist_comm]; linarith
  -- Every non-edge distinct pair `{u, v}` has `2 ≤ dist u v`.
  have hnonedge_ge2 : ∀ u v : Fin 4, u ≠ v → ¬ quadTree.Adj u v → 2 ≤ Dist.dist u v := by
    intro u v huv hnot
    have hadj_iff : ∀ a b : Fin 4, quadTree.Adj a b ↔
        (s(a, b) = s(0, 1) ∨ s(a, b) = s(2, 3) ∨ s(a, b) = s(1, 2)) ∧ a ≠ b := fun a b ↦ by
      simp [quadTree, graphOfEdges_adj]
    rw [hadj_iff] at hnot
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exfalso; exact hnot ⟨Or.inl rfl, by decide⟩
    · exact hd02_gt2.le
    · exact hd03_gt2.le
    · exfalso; exact hnot ⟨Or.inl (Sym2.eq_swap), by decide⟩
    · exact absurd rfl huv
    · exfalso; exact hnot ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact hd13_gt2.le
    · rw [_root_.dist_comm]; exact hd02_gt2.le
    · exfalso; exact hnot ⟨Or.inr (Or.inr Sym2.eq_swap), by decide⟩
    · exact absurd rfl huv
    · exfalso; exact hnot ⟨Or.inr (Or.inl rfl), by decide⟩
    · rw [_root_.dist_comm]; exact hd03_gt2.le
    · rw [_root_.dist_comm]; exact hd13_gt2.le
    · exfalso; exact hnot ⟨Or.inr (Or.inl Sym2.eq_swap), by decide⟩
    · exact absurd rfl huv
  -- 1. Genuine non-ultrametricity at `(0, 1, 2)`.
  have hnot_ultra : ¬ ∀ x y z : Fin 4, Dist.dist x z ≤ max (Dist.dist x y) (Dist.dist y z) := by
    intro h
    have h012 := h 0 1 2
    rw [hd01, hd12] at h012
    have hmax : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
    linarith
  -- 2. `SatisfiesPropertyStar 1 quadTree`.
  have hstar : SatisfiesPropertyStar 1 quadTree := by
    rw [satisfiesPropertyStar_iff]
    intro u v
    by_cases huv : u = v
    · subst huv
      refine ⟨Walk.nil, fun e he ↦ ?_⟩
      simp at he
    · by_cases hadj : quadTree.Adj u v
      · refine ⟨Walk.cons hadj Walk.nil, fun e he ↦ ?_⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he
        rw [sym2Dist_mk]
        linarith
      · obtain ⟨p⟩ := quadTree_isTree.1 u v
        refine ⟨p, fun e he ↦ ?_⟩
        have h1 := hedge_le2 e (p.edges_subset_edgeSet he)
        have h2 := hnonedge_ge2 u v huv hadj
        linarith
  -- 3. `IsGammaKruskalTree ⊤ sym2Dist 1 quadTree`.
  have hKT : IsGammaKruskalTree (⊤ : SimpleGraph (Fin 4)) sym2Dist 1 quadTree := by
    rw [isGammaKruskalTree_iff]
    refine ⟨⟨le_top, quadTree_isTree⟩, fun u v hadj hnot p _ ↦ ?_⟩
    have huv : u ≠ v := hadj.ne
    have h2 := hnonedge_ge2 u v huv hnot
    rw [sym2Dist_mk]
    refine walkMaxWeight_le_of_forall (by linarith) fun e he ↦ ?_
    have h1 := hedge_le2 e (p.edges_subset_edgeSet he)
    linarith
  -- 4. Explicit `OrderedTreeEdges` for `quadTree`.
  let ord : OrderedTreeEdges quadTree sym2Dist := {
    edges := [(0, 1), (2, 3), (1, 2)]
    mem_edgeSet := fun p hp ↦ by
      rw [quadTree, graphOfEdges_adj]
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    complete := fun u v huv ↦ by
      rw [quadTree, graphOfEdges_adj] at huv
      exact huv.1
    nodup_sym2 := by decide
    sorted := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, false_implies, implies_true,
        sym2Dist_mk]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  }
  have hacw : IsApproxCutWeight 2 ord.cutWeight (fun i ↦ 2 * ord.cutWeight i) :=
    isApproxCutWeight_iff.mpr fun i ↦ ⟨by
      obtain ⟨x, _, y, _, heq⟩ := ord.exists_mem_cutWeight_eq i
      linarith [dist_nonneg (x := x) (y := y)], le_rfl⟩
  have hbuf : IsBufApprox 2 (highLevelApproxUltrametric quadTree_isTree ord
      (fun i ↦ 2 * ord.cutWeight i) hacw) := by
    simpa only [one_mul] using highLevelApprox_isBufApprox le_rfl (by norm_num : (1 : ℝ) ≤ 2)
      hKT ord (fun i ↦ 2 * ord.cutWeight i) hacw
  refine ⟨hnot_ultra, hstar, hKT, ord, rfl, hbuf, fun k hk ↦ ?_⟩
  exact (afnPrefixState_inv (one_le_afnTopM 4 2) fourPtQuad
    (fun (_ : Fin (afnNumCopies 4)) (_ : Fin (afnNumDirs 4 2)) ↦ 0) quadTree_isTree ord
    (by simpa [ord] using hk)).2.2.2.1

end NonDegenerateWitness

end Papers.arxiv_2503_13409
