module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02136.Defs
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-degree orientation LCAs for large and medium `r`

This module formalizes the first two unbounded-degree orientation algorithms of
`arXiv:2501.02136` (Section 3.2):

* **Large `r`** (`prop_ub_1`, Proposition 3.4): a deterministic `2`-probe LCA `algLargeR` that
  `(2 α n)^{1/2}`-orients any `n`-vertex graph of arboricity at most `α` by orienting each edge
  toward its higher-degree endpoint.
* **Medium `r`** (`prop_ub_2`, Proposition 3.5 & Algorithm 1): a randomized LCA `randMediumR`
  that `r`-orients any `n`-vertex graph of arboricity at most `α` for all
  `10 (α^2 n)^{1/3} ≤ r ≤ (2 α n)^{1/2}` with high probability `≥ 1 - n^{-c}` using at most
  `O_c((α n / r^2) log n)` adjacency-list and degree probes per edge query.

## Main definitions

* `Papers.arxiv_2501_02136.algLargeR`: the `2`-probe higher-degree orientation LCA.
* `Papers.arxiv_2501_02136.mediumSampleCount`: neighbor sample count per medium-edge query.
* `Papers.arxiv_2501_02136.detMediumR`: deterministic instance of Algorithm 1 given shared
  randomness.
* `Papers.arxiv_2501_02136.randMediumR`: randomized Algorithm 1 (`RandLCA`).

## Main results

* `Papers.arxiv_2501_02136.prop_ub_1`: Proposition 3.4 (`prop:ub-1`).
* `Papers.arxiv_2501_02136.prop_ub_2`: Proposition 3.5 (`prop:ub-2`), proved on the full range
  `10 (α^2 n)^{1/3} ≤ r ≤ (2 α n)^{1/2}` so it joins seamlessly with `prop_ub_1`.
-/

public section

namespace Papers.arxiv_2501_02136

open scoped ENNReal

/-! ### Reusable probability and graph-sum helpers -/

/-- Finite union bound for `PMF.toOuterMeasure` in `ℝ`. -/
theorem pmf_toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (S : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ S, E i)).toReal ≤ ∑ i ∈ S, (p.toOuterMeasure (E i)).toReal := by
  have hle : p.toOuterMeasure (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, p.toOuterMeasure (E i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)
  have hfin : ∑ i ∈ S, p.toOuterMeasure (E i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top p (E i)
  calc (p.toOuterMeasure (⋃ i ∈ S, E i)).toReal
      ≤ (∑ i ∈ S, p.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono hfin hle
    _ = ∑ i ∈ S, (p.toOuterMeasure (E i)).toReal :=
        ENNReal.toReal_sum fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top p (E i)

/-- Every `EdgeQuery n` injects into `Fin n × Fin n`, so there are at most `n ^ 2` edge queries. -/
theorem card_edgeQuery_le_sq (n : ℕ) : Fintype.card (EdgeQuery n) ≤ n ^ 2 := by
  have hinj : Function.Injective (fun e : EdgeQuery n ↦ (e.u, e.v)) := by
    intro e₁ e₂ h
    exact EdgeQuery.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  calc Fintype.card (EdgeQuery n)
      ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective _ hinj
    _ = n ^ 2 := by simp [sq]

/-- Summing a function over the adjacency-list indices `Fin (G.deg u)` equals summing over the
neighbor finset of `u`. -/
theorem GraphInput.sum_adjList_eq_sum_neighborFinset {n : ℕ} (G : GraphInput n)
    [DecidableRel G.graph.Adj] (u : Fin n) (f : Fin n → ℝ) :
    ∑ a : Fin (G.deg u), (match G.adjList u a.1 with | none => 0 | some w => f w) =
      ∑ w ∈ G.graph.neighborFinset u, f w := by
  refine Finset.sum_nbij
    (fun a : Fin (G.deg u) ↦ Option.get (G.adjList u a.1) (G.adjList_isSome_of_lt a.2))
    ?_ ?_ ?_ ?_
  · intro a _
    exact (SimpleGraph.mem_neighborFinset G.graph u _).mpr
      (G.adjList_mem u a.1 _ (Option.some_get _).symm)
  · intro a _ b _ hab
    dsimp only at hab
    have ha := (Option.some_get (G.adjList_isSome_of_lt a.2)).symm
    have hb := (Option.some_get (G.adjList_isSome_of_lt b.2)).symm
    rw [hab] at ha
    exact Fin.ext (G.adjList_inj u a.1 b.1 _ ha hb)
  · intro w hw
    have hadj : G.graph.Adj u w := (SimpleGraph.mem_neighborFinset G.graph u w).mp hw
    obtain ⟨i, hi, hEq⟩ := G.exists_adjList_eq_some hadj
    refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    simp [hEq]
  · intro a _
    conv_lhs => rw [← Option.some_get (G.adjList_isSome_of_lt a.2)]

/-- Helper lower bound `1 / 2 ≤ Real.log n` for `n ≥ 2`. -/
theorem half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-! ### Proposition 3.4 (`prop:ub-1`): `O(1)` algorithm for large `r` -/

/-- The `2`-probe deterministic LCA that orients each edge toward its higher-degree endpoint
(`arXiv:2501.02136`, Proposition 3.4). -/
def algLargeR (n : ℕ) : DetLCA n (EdgeQuery n) EdgeDir :=
  ⟨fun e ↦
    ProbeTree.probe (.degree e.u) fun du ↦
      ProbeTree.probe (.degree e.v) fun dv ↦
        ProbeTree.ret (if du ≤ dv then .forward else .backward)⟩

/-- `algLargeR` uses only degree probes (and in particular no adjacency-matrix probes). -/
theorem algLargeR_usesOnlyListAndDegree (n : ℕ) : (algLargeR n).UsesOnlyListAndDegree := by
  rw [DetLCA.usesOnlyListAndDegree_iff]
  intro e
  exact (ProbeTree.usesOnlyListAndDegree_probe_degree e.u _).mpr fun _ ↦
    (ProbeTree.usesOnlyListAndDegree_probe_degree e.v _).mpr fun _ ↦
      ProbeTree.usesOnlyListAndDegree_ret _

/-- `algLargeR` uses exactly `2` probes on every graph and edge query. -/
theorem algLargeR_probeCount (n : ℕ) (G : GraphInput n) (e : EdgeQuery n) :
    (algLargeR n).probeCount G e = 2 := by
  simp [algLargeR, DetLCA.probeCount_mk, ProbeTree.probeCount_probe, ProbeTree.probeCount_ret]

/-- `algLargeR` produces a `(2 α n)^{1/2}`-orientation on every `n`-vertex graph of arboricity at
most `α`. -/
theorem algLargeR_isROrientationOn {n α : ℕ} (G : GraphInput n) (hG : HasArboricityLe G.graph α) :
    (algLargeR n).IsROrientationOn G (Real.sqrt (2 * (α : ℝ) * n)) := by
  classical
  rw [DetLCA.isROrientationOn_iff]
  intro v
  by_contra hgt
  push Not at hgt
  set S : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦
    ∃ h : G.graph.Adj v w,
      (v < w ∧ (algLargeR n).eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
      (w < v ∧ (algLargeR n).eval G (EdgeQuery.ofNe h.ne) = .backward)
  have hout : outDegree ((algLargeR n).toOrientation G) v = S.card :=
    (algLargeR n).outDegree_toOrientation G v
  rw [hout] at hgt
  have hS_sub : S ⊆ G.graph.neighborFinset v := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hadj, -⟩
    exact (SimpleGraph.mem_neighborFinset G.graph v w).mpr hadj
  have hv_notMem : v ∉ S := fun hv ↦ G.graph.loopless.irrefl v (Finset.mem_filter.mp hv).2.1
  have hdeg_v : S.card ≤ G.graph.degree v := by
    rw [SimpleGraph.degree]
    exact Finset.card_le_card hS_sub
  have hdeg_w : ∀ w ∈ S, S.card ≤ G.graph.degree w := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hadj, ⟨hlt, hdir⟩ | ⟨hgtw, hdir⟩⟩
    · rw [EdgeQuery.ofNe_of_lt hlt] at hdir
      simp only [algLargeR, DetLCA.eval_mk, ProbeTree.eval_probe, ProbeTree.eval_ret,
        GraphInput.answer_degree] at hdir
      have hle : G.deg v ≤ G.deg w := by
        by_contra hnot
        simp [hnot] at hdir
      rw [G.deg_eq_degree, G.deg_eq_degree] at hle
      exact hdeg_v.trans hle
    · rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgtw] at hdir
      simp only [algLargeR, DetLCA.eval_mk, ProbeTree.eval_probe, ProbeTree.eval_ret,
        GraphInput.answer_degree] at hdir
      have hlt_deg : G.deg v < G.deg w := by
        by_contra hnot
        have hle : G.deg w ≤ G.deg v := Nat.le_of_not_lt hnot
        simp [hle] at hdir
      rw [G.deg_eq_degree, G.deg_eq_degree] at hlt_deg
      exact hdeg_v.trans hlt_deg.le
  have hsum_lower : (S.card + 1) * S.card ≤ ∑ x : Fin n, G.graph.degree x := by
    calc (S.card + 1) * S.card
        = ∑ _x ∈ insert v S, S.card := by
            rw [Finset.sum_const, Finset.card_insert_of_notMem hv_notMem, smul_eq_mul]
      _ ≤ ∑ x ∈ insert v S, G.graph.degree x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · exact hdeg_v
            · exact hdeg_w x hxS
      _ ≤ ∑ x : Fin n, G.graph.degree x :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum_upper : ∑ x : Fin n, G.graph.degree x ≤ 2 * α * n := by
    simpa [Fintype.card_fin] using hG.sum_degree_le_mul
  have hnat : (S.card + 1) * S.card ≤ 2 * α * n := hsum_lower.trans hsum_upper
  have hreal : ((S.card : ℝ) + 1) * (S.card : ℝ) ≤ 2 * (α : ℝ) * n := by
    exact_mod_cast hnat
  have hsq : 2 * (α : ℝ) * n < (S.card : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (2 * (α : ℝ) * n) := Real.sqrt_nonneg _
    have hpow := pow_lt_pow_left₀ hgt h0 (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hpow
  nlinarith

/-- **Proposition 3.4** (`prop:ub-1`, `arXiv:2501.02136`): there exists a deterministic `2`-probe
LCA (using only degree probes) that `(2 α n)^{1/2}`-orients any `n`-vertex graph of arboricity
at most `α`. -/
theorem prop_ub_1 (n α : ℕ) :
    ∃ A : DetLCA n (EdgeQuery n) EdgeDir,
      A.UsesOnlyListAndDegree ∧
      (∀ G e, A.probeCount G e ≤ 2) ∧
      ∀ G : GraphInput n, HasArboricityLe G.graph α →
        A.IsROrientationOn G (Real.sqrt (2 * (α : ℝ) * n)) :=
  ⟨algLargeR n, algLargeR_usesOnlyListAndDegree n, fun G e ↦ (algLargeR_probeCount n G e).le,
    fun G hG ↦ algLargeR_isROrientationOn G hG⟩

/-! ### Proposition 3.5 (`prop:ub-2`) & Algorithm 1 (`alg:medium-r`) for medium `r` -/

/-- Number of uniformly sampled neighbors in Case 3 of Algorithm 1 (`alg:medium-r`), chosen so the
upper and lower multiplicative Chernoff failure probabilities are each at most `n^{-(c + 2)}`. -/
noncomputable def mediumSampleCount (n : ℕ) (r c : ℝ) (d : ℕ) : ℕ :=
  Nat.ceil (6 * (c + 2) * Real.log (n : ℝ) * (d : ℝ) / (r / 10))

/-- Probe tree that inspects `idxs` adjacency-list slots of `u` and counts how many resulting
neighbors are medium-degree (`r < deg w < α n / (r / 10)`). -/
noncomputable def sampleMedium (n α : ℕ) (r : ℝ) (u : Fin n) : List ℕ → ProbeTree n ℕ
  | [] => ProbeTree.ret 0
  | idx :: rest =>
      ProbeTree.probe (.adjList u idx) fun
        | none => sampleMedium n α r u rest
        | some w =>
            ProbeTree.probe (.degree w) fun dw ↦
              (sampleMedium n α r u rest).map fun cnt ↦
                if r < (dw : ℝ) ∧ (dw : ℝ) < (α : ℝ) * n / (r / 10) then cnt + 1 else cnt

/-- `sampleMedium` uses only adjacency-list and degree probes. -/
theorem sampleMedium_usesOnlyListAndDegree (n α : ℕ) (r : ℝ) (u : Fin n) :
    ∀ idxs : List ℕ, (sampleMedium n α r u idxs).UsesOnlyListAndDegree
  | [] => ProbeTree.usesOnlyListAndDegree_ret 0
  | idx :: rest => by
      simp only [sampleMedium]
      refine (ProbeTree.usesOnlyListAndDegree_probe_adjList u idx _).mpr fun a ↦ ?_
      cases a with
      | none => exact sampleMedium_usesOnlyListAndDegree n α r u rest
      | some w =>
          refine (ProbeTree.usesOnlyListAndDegree_probe_degree w _).mpr fun _ ↦ ?_
          exact ProbeTree.usesOnlyListAndDegree_map _
            (sampleMedium_usesOnlyListAndDegree n α r u rest)

/-- `sampleMedium` uses at most `2 * idxs.length` probes. -/
theorem sampleMedium_probeCount_le (n α : ℕ) (r : ℝ) (u : Fin n) (G : GraphInput n) :
    ∀ idxs : List ℕ, (sampleMedium n α r u idxs).probeCount G ≤ 2 * idxs.length
  | [] => by simp [sampleMedium, ProbeTree.probeCount_ret]
  | idx :: rest => by
      have ih := sampleMedium_probeCount_le n α r u G rest
      simp only [sampleMedium, ProbeTree.probeCount_probe, GraphInput.answer_adjList,
        List.length_cons]
      cases G.adjList u idx with
      | none => dsimp only; omega
      | some w =>
          dsimp only
          simp only [ProbeTree.probeCount_probe, ProbeTree.probeCount_map]
          omega

/-- Exact count returned by `sampleMedium`. -/
theorem sampleMedium_eval_eq (n α : ℕ) (r : ℝ) (u : Fin n) (G : GraphInput n) :
    ∀ idxs : List ℕ,
      (sampleMedium n α r u idxs).eval G =
        (idxs.map fun idx ↦
          match G.adjList u idx with
          | none => 0
          | some w =>
              if r < (G.deg w : ℝ) ∧ (G.deg w : ℝ) < (α : ℝ) * n / (r / 10) then 1 else 0).sum
  | [] => by simp [sampleMedium, ProbeTree.eval_ret]
  | idx :: rest => by
      have ih := sampleMedium_eval_eq n α r u G rest
      simp only [sampleMedium, ProbeTree.eval_probe, GraphInput.answer_adjList,
        List.map_cons, List.sum_cons]
      cases h : G.adjList u idx with
      | none => simpa using ih
      | some w =>
          simp only [ProbeTree.eval_probe, GraphInput.answer_degree, ProbeTree.eval_map, ih]
          split_ifs <;> omega

/-- Shared-randomness space for Algorithm 1: independent uniform neighbor-index tuples indexed by
edge query `e` and degree `d = dIdx.1 + 1`. -/
abbrev MediumSampleSpace (n : ℕ) (r c : ℝ) :=
  ∀ p : EdgeQuery n × Fin n, Fin (mediumSampleCount n r c (p.2.1 + 1)) → Fin (p.2.1 + 1)

/-- Product distribution on `MediumSampleSpace n r c`. -/
noncomputable def mediumSamplePMF (n : ℕ) (r c : ℝ) : PMF (MediumSampleSpace n r c) :=
  Cslib.Probability.PMF.pi fun p ↦
    Cslib.Probability.PMF.pi fun _ ↦
      Cslib.Probability.PMF.uniformOfFintype (Fin (p.2.1 + 1))

/-- Decision tree for Algorithm 1 (`alg:medium-r`) once the degrees `du = deg e.u` and
`dv = deg e.v` have been probed. -/
noncomputable def detMediumBody (n α : ℕ) (r c : ℝ) (ω : MediumSampleSpace n r c)
    (e : EdgeQuery n) (du dv : ℕ) : ProbeTree n EdgeDir :=
  if (du : ℝ) ≤ r then ProbeTree.ret .forward
  else if (dv : ℝ) ≤ r then ProbeTree.ret .backward
  else if (α : ℝ) * n / (r / 10) ≤ (du : ℝ) then ProbeTree.ret .backward
  else if (α : ℝ) * n / (r / 10) ≤ (dv : ℝ) then ProbeTree.ret .forward
  else if hdu : 1 ≤ du ∧ du ≤ n then
    let dIdx : Fin n := ⟨du - 1, by omega⟩
    let k := mediumSampleCount n r c (dIdx.1 + 1)
    let idxs : List ℕ := List.ofFn fun j : Fin k ↦ (ω (e, dIdx) j).1
    (sampleMedium n α r e.u idxs).map fun (cnt : ℕ) ↦
      if (cnt : ℝ) ≤ (2 * (r / 10) / (du : ℝ)) * (k : ℝ) then .forward else .backward
  else ProbeTree.ret .forward

/-- Deterministic instance of Algorithm 1 (`alg:medium-r`) given shared randomness `ω`. -/
noncomputable def detMediumR (n α : ℕ) (r c : ℝ) (ω : MediumSampleSpace n r c) :
    DetLCA n (EdgeQuery n) EdgeDir :=
  ⟨fun e ↦
    ProbeTree.probe (.degree e.u) fun du ↦
      ProbeTree.probe (.degree e.v) fun dv ↦
        detMediumBody n α r c ω e du dv⟩

/-- Randomized Algorithm 1 (`alg:medium-r`, `arXiv:2501.02136`). -/
noncomputable def randMediumR (n α : ℕ) (r c : ℝ) : RandLCA n (EdgeQuery n) EdgeDir :=
  (mediumSamplePMF n r c).map (detMediumR n α r c)

/-- Every deterministic instance of Algorithm 1 uses only adjacency-list and degree probes. -/
theorem detMediumR_usesOnlyListAndDegree (n α : ℕ) (r c : ℝ) (ω : MediumSampleSpace n r c) :
    (detMediumR n α r c ω).UsesOnlyListAndDegree := by
  rw [DetLCA.usesOnlyListAndDegree_iff]
  intro e
  refine (ProbeTree.usesOnlyListAndDegree_probe_degree e.u _).mpr fun du ↦
    (ProbeTree.usesOnlyListAndDegree_probe_degree e.v _).mpr fun dv ↦ ?_
  dsimp only [detMediumBody]
  split_ifs
  · exact ProbeTree.usesOnlyListAndDegree_ret _
  · exact ProbeTree.usesOnlyListAndDegree_ret _
  · exact ProbeTree.usesOnlyListAndDegree_ret _
  · exact ProbeTree.usesOnlyListAndDegree_ret _
  · exact ProbeTree.usesOnlyListAndDegree_map _
      (sampleMedium_usesOnlyListAndDegree n α r e.u _)
  · exact ProbeTree.usesOnlyListAndDegree_ret _

/-- Deterministic worst-case probe-count bound for Algorithm 1 on every graph input and edge
query. -/
theorem detMediumR_probeCount_le {n α : ℕ} {r c : ℝ} (hn : 2 ≤ n) (hα : 1 ≤ α) (hc : 0 ≤ c)
    (hr_pos : 0 < r) (hr_high : r ≤ Real.sqrt (2 * (α : ℝ) * n))
    (ω : MediumSampleSpace n r c) (G : GraphInput n) (e : EdgeQuery n) :
    ((detMediumR n α r c ω).probeCount G e : ℝ) ≤
      (16 + 1200 * (c + 2)) * ((α : ℝ) * n / r ^ 2 * Real.log (n : ℝ)) := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hr_sq : r ^ 2 ≤ 2 * (α : ℝ) * n := by
    have h1 := pow_le_pow_left₀ hr_pos.le hr_high 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hratio_ge : (1 / 2 : ℝ) ≤ (α : ℝ) * n / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod_ge : (1 / 4 : ℝ) ≤ (α : ℝ) * n / r ^ 2 * Real.log (n : ℝ) := by
    nlinarith
  have h4_le : (4 : ℝ) ≤ 16 * ((α : ℝ) * n / r ^ 2 * Real.log (n : ℝ)) := by linarith
  simp only [detMediumR, DetLCA.probeCount_mk, ProbeTree.probeCount_probe,
    GraphInput.answer_degree]
  dsimp only [detMediumBody]
  split_ifs with h1 h2 h3 h4 hdu
  · simp only [ProbeTree.probeCount_ret, Nat.cast_add, Nat.cast_zero]
    nlinarith
  · simp only [ProbeTree.probeCount_ret, Nat.cast_add, Nat.cast_zero]
    nlinarith
  · simp only [ProbeTree.probeCount_ret, Nat.cast_add, Nat.cast_zero]
    nlinarith
  · simp only [ProbeTree.probeCount_ret, Nat.cast_add, Nat.cast_zero]
    nlinarith
  · simp only [ProbeTree.probeCount_map]
    set dIdx : Fin n := ⟨G.deg e.u - 1, by omega⟩
    set k := mediumSampleCount n r c (dIdx.1 + 1)
    have hsm : (sampleMedium n α r e.u (List.ofFn fun j : Fin k ↦ (ω (e, dIdx) j).1)).probeCount
        G ≤ 2 * k := by
      simpa [List.length_ofFn] using
        sampleMedium_probeCount_le n α r e.u G (List.ofFn fun j : Fin k ↦ (ω (e, dIdx) j).1)
    have hdu_eq : dIdx.1 + 1 = G.deg e.u := by
      simp only [dIdx]; omega
    have hdu_lt : (G.deg e.u : ℝ) < (α : ℝ) * n / (r / 10) := lt_of_not_ge h3
    have hx_nonneg : 0 ≤ 6 * (c + 2) * Real.log (n : ℝ) * (G.deg e.u : ℝ) / (r / 10) := by
      positivity
    have hk_le : (k : ℝ) ≤
        6 * (c + 2) * Real.log (n : ℝ) * (G.deg e.u : ℝ) / (r / 10) + 1 := by
      have hceil := (Nat.ceil_lt_add_one hx_nonneg).le
      simpa [k, mediumSampleCount, hdu_eq] using hceil
    have hterm_le : 6 * (c + 2) * Real.log (n : ℝ) * (G.deg e.u : ℝ) / (r / 10) ≤
        600 * (c + 2) * ((α : ℝ) * n / r ^ 2 * Real.log (n : ℝ)) := by
      have hs_pos : (0 : ℝ) < r / 10 := by linarith
      have h1' : 6 * (c + 2) * Real.log (n : ℝ) * (G.deg e.u : ℝ) / (r / 10) ≤
          6 * (c + 2) * Real.log (n : ℝ) * ((α : ℝ) * n / (r / 10)) / (r / 10) := by
        gcongr
      refine h1'.trans_eq ?_
      field_simp
      ring
    have hcast : ((1 + (1 + (sampleMedium n α r e.u
        (List.ofFn fun j : Fin k ↦ (ω (e, dIdx) j).1)).probeCount G) : ℕ) : ℝ) ≤
        2 + 2 * (k : ℝ) := by
      have : 1 + (1 + (sampleMedium n α r e.u
          (List.ofFn fun j : Fin k ↦ (ω (e, dIdx) j).1)).probeCount G) ≤ 2 + 2 * k := by omega
      exact_mod_cast this
    linarith
  · simp only [ProbeTree.probeCount_ret, Nat.cast_add, Nat.cast_zero]
    nlinarith

/-- The set of medium-degree vertices (`r < deg v < α n / (r / 10)`). -/
private noncomputable def mediumVerts {n : ℕ} (G : GraphInput n) (α : ℕ) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ r < (G.deg v : ℝ) ∧ (G.deg v : ℝ) < (α : ℝ) * n / (r / 10)

/-- The set of large-degree vertices (`α n / (r / 10) ≤ deg v`). -/
private noncomputable def largeVerts {n : ℕ} (G : GraphInput n) (α : ℕ) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ (α : ℝ) * n / (r / 10) ≤ (G.deg v : ℝ)

/-- Number of medium-degree neighbors of `u` in `G`. -/
private noncomputable def medDeg {n : ℕ} (G : GraphInput n) [DecidableRel G.graph.Adj]
    (α : ℕ) (r : ℝ) (u : Fin n) : ℕ :=
  ((mediumVerts G α r).filter fun w ↦ G.graph.Adj u w).card

/-- In the medium-`r` regime (`2 ≤ n`, `1 ≤ α`, `10 (α^2 n)^{1/3} ≤ r`), we always have `10 ≤ r`. -/
private theorem ten_le_of_medium_lower {n α : ℕ} {r : ℝ} (hn : 2 ≤ n) (hα : 1 ≤ α)
    (hr_low : 10 * ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3) ≤ r) : (10 : ℝ) ≤ r := by
  have hbase : (1 : ℝ) ≤ (α : ℝ) ^ 2 * n := by
    have : (1 : ℝ) ≤ α := by exact_mod_cast hα
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h1 : (1 : ℝ) ≤ ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow hbase (by norm_num)
  linarith

/-- Single-edge Chernoff failure probability bound in Case 3 of Algorithm 1. -/
private theorem mediumEdge_bad_prob_le {n α : ℕ} {r c : ℝ} (hn : 2 ≤ n) (hα : 1 ≤ α) (hc : 0 ≤ c)
    (hr_low : 10 * ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3) ≤ r)
    (G : GraphInput n) [DecidableRel G.graph.Adj] (e : EdgeQuery n)
    (huM : e.u ∈ mediumVerts G α r) (hvM : e.v ∈ mediumVerts G α r) :
    ((mediumSamplePMF n r c).toOuterMeasure {ω : MediumSampleSpace n r c |
        ((medDeg G α r e.u : ℝ) ≤ r / 10 ∧ (detMediumR n α r c ω).eval G e ≠ .forward) ∨
        (3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) ∧
          (detMediumR n α r c ω).eval G e ≠ .backward)}).toReal ≤
      (n : ℝ) ^ (-(c + 2)) := by
  have hr_ge10 : (10 : ℝ) ≤ r := ten_le_of_medium_lower hn hα hr_low
  have hs_pos : (0 : ℝ) < r / 10 := by linarith
  have hu_bounds := (Finset.mem_filter.mp huM).2
  have hv_bounds := (Finset.mem_filter.mp hvM).2
  have hdu_pos : 1 ≤ G.deg e.u := by
    have : (1 : ℝ) < (G.deg e.u : ℝ) := by linarith
    exact_mod_cast this.le
  have hdu_le : G.deg e.u ≤ n := G.deg_le e.u
  let dIdx : Fin n := ⟨G.deg e.u - 1, by omega⟩
  have hdIdx_eq : dIdx.1 + 1 = G.deg e.u := by simp only [dIdx]; omega
  set k : ℕ := mediumSampleCount n r c (dIdx.1 + 1)
  have hdu_pos_r : (0 : ℝ) < (G.deg e.u : ℝ) := by exact_mod_cast (by omega : 0 < G.deg e.u)
  have hk_ge : 6 * (c + 2) * Real.log (n : ℝ) * (G.deg e.u : ℝ) / (r / 10) ≤ (k : ℝ) := by
    simpa [k, mediumSampleCount, hdIdx_eq] using
      Nat.le_ceil (6 * (c + 2) * Real.log (n : ℝ) * ((dIdx.1 + 1 : ℕ) : ℝ) / (r / 10))
  have hksd : 6 * (c + 2) * Real.log (n : ℝ) ≤ (k : ℝ) * (r / 10) / (G.deg e.u : ℝ) := by
    have h1 := (div_le_iff₀ hs_pos).mp hk_ge
    rw [le_div_iff₀ hdu_pos_r]
    nlinarith
  -- Project `mediumSamplePMF` to the single coordinate `(e, dIdx)`.
  let proj : MediumSampleSpace n r c → (Fin k → Fin (dIdx.1 + 1)) := fun ω ↦ ω (e, dIdx)
  let localPMF : PMF (Fin k → Fin (dIdx.1 + 1)) :=
    Cslib.Probability.PMF.pi fun _ : Fin k ↦
      Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))
  have hmap_proj : (mediumSamplePMF n r c).map proj = localPMF :=
    Cslib.Probability.PMF.pi_map_eval _ (e, dIdx)
  let score₀ : Fin (dIdx.1 + 1) → ℝ := fun a ↦
    match G.adjList e.u a.1 with
    | none => 0
    | some w => if r < (G.deg w : ℝ) ∧ (G.deg w : ℝ) < (α : ℝ) * n / (r / 10) then 1 else 0
  let score : Fin k → Fin (dIdx.1 + 1) → ℝ := fun _ a ↦ score₀ a
  have hscore_Icc : ∀ j a, a ∈ (Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))).support →
      score j a ∈ Set.Icc (0 : ℝ) 1 := by
    intro j a _
    simp only [score, score₀, Set.mem_Icc]
    cases G.adjList e.u a.1 with
    | none => dsimp only; constructor <;> norm_num
    | some w => dsimp only; split_ifs <;> constructor <;> norm_num
  have heval_eq : ∀ ω : MediumSampleSpace n r c,
      (detMediumR n α r c ω).eval G e =
        if ∑ j : Fin k, score j (proj ω j) ≤ (2 * (r / 10) / (G.deg e.u : ℝ)) * (k : ℝ) then
          .forward else .backward := by
    intro ω
    have hnot1 : ¬ (G.deg e.u : ℝ) ≤ r := not_le.mpr hu_bounds.1
    have hnot2 : ¬ (G.deg e.v : ℝ) ≤ r := not_le.mpr hv_bounds.1
    have hnot3 : ¬ (α : ℝ) * n / (r / 10) ≤ (G.deg e.u : ℝ) := not_le.mpr hu_bounds.2
    have hnot4 : ¬ (α : ℝ) * n / (r / 10) ≤ (G.deg e.v : ℝ) := not_le.mpr hv_bounds.2
    have hdu_cond : 1 ≤ G.deg e.u ∧ G.deg e.u ≤ n := ⟨hdu_pos, hdu_le⟩
    simp only [detMediumR, DetLCA.eval_mk, ProbeTree.eval_probe, GraphInput.answer_degree]
    simp only [detMediumBody, hnot1, hnot2, hnot3, hnot4, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true hdu_cond), ProbeTree.eval_map]
    have hcnt : (((sampleMedium n α r e.u
        (List.ofFn fun j : Fin k ↦ (proj ω j).1)).eval G : ℕ) : ℝ) =
        ∑ j : Fin k, score j (proj ω j) := by
      rw [sampleMedium_eval_eq, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_def, score, score₀]
      cases G.adjList e.u (proj ω j).1 with
      | none => simp
      | some w => dsimp only; split_ifs <;> simp
    rw [hcnt]
  have hmean : ∑ j : Fin k, ∑ a : Fin (dIdx.1 + 1),
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))) a).toReal * score j a =
      (k : ℝ) * ((medDeg G α r e.u : ℝ) / (G.deg e.u : ℝ)) := by
    have hsingle : ∑ a : Fin (dIdx.1 + 1),
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))) a).toReal * score₀ a =
        (medDeg G α r e.u : ℝ) / (G.deg e.u : ℝ) := by
      have hcard : Fintype.card (Fin (dIdx.1 + 1)) = G.deg e.u := by
        simp [hdIdx_eq]
      have hcast : ∀ a : Fin (dIdx.1 + 1),
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))) a).toReal =
            ((G.deg e.u : ℝ))⁻¹ := by
        intro a
        rw [Cslib.Probability.PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      simp_rw [hcast, ← Finset.mul_sum]
      rw [inv_mul_eq_div]
      congr 1
      let eFin : Fin (dIdx.1 + 1) ≃ Fin (G.deg e.u) := finCongr hdIdx_eq
      rw [← Equiv.sum_comp eFin.symm]
      have hrew : ∑ x : Fin (G.deg e.u), score₀ (eFin.symm x) =
          ∑ x : Fin (G.deg e.u), (match G.adjList e.u x.1 with
            | none => (0 : ℝ)
            | some w =>
                if r < (G.deg w : ℝ) ∧ (G.deg w : ℝ) < (α : ℝ) * n / (r / 10) then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hval : (eFin.symm x).1 = x.1 := by simp [eFin]
        simp [score₀, hval]
      rw [hrew, G.sum_adjList_eq_sum_neighborFinset]
      have hfilt : ∑ w ∈ G.graph.neighborFinset e.u,
          (if r < (G.deg w : ℝ) ∧ (G.deg w : ℝ) < (α : ℝ) * n / (r / 10) then (1 : ℝ) else 0) =
          ((G.graph.neighborFinset e.u).filter fun w ↦
            r < (G.deg w : ℝ) ∧ (G.deg w : ℝ) < (α : ℝ) * n / (r / 10)).card := by
        rw [Finset.sum_boole]
      rw [hfilt]
      congr 1
      simp only [medDeg, mediumVerts]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      tauto
    have hconst : ∀ j : Fin k, ∑ a : Fin (dIdx.1 + 1),
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))) a).toReal * score j a =
        (medDeg G α r e.u : ℝ) / (G.deg e.u : ℝ) := fun _ ↦ hsingle
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hexp_n : Real.exp (-((c + 2) * Real.log (n : ℝ))) = (n : ℝ) ^ (-(c + 2)) := by
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < n by positivity)]
    congr 1; ring
  have hlog_nonneg : 0 ≤ (c + 2) * Real.log (n : ℝ) := by
    have := half_le_log_of_two_le hn
    nlinarith
  by_cases hlow : (medDeg G α r e.u : ℝ) ≤ r / 10
  · have hnot_high : ¬ 3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) := by linarith
    have hsub : {ω : MediumSampleSpace n r c |
        ((medDeg G α r e.u : ℝ) ≤ r / 10 ∧ (detMediumR n α r c ω).eval G e ≠ .forward) ∨
        (3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) ∧ (detMediumR n α r c ω).eval G e ≠ .backward)} ⊆
        proj ⁻¹' {outcome : Fin k → Fin (dIdx.1 + 1) |
          (1 + 1 : ℝ) * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)) ≤
            ∑ j : Fin k, score j (outcome j)} := by
      intro ω hω
      rcases hω with ⟨-, hne⟩ | ⟨hhi, -⟩
      · rw [heval_eq] at hne
        have hgt : (2 * (r / 10) / (G.deg e.u : ℝ)) * (k : ℝ) <
            ∑ j : Fin k, score j (proj ω j) := by
          by_contra hle
          push Not at hle
          simp [hle] at hne
        change (1 + 1 : ℝ) * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)) ≤
          ∑ j : Fin k, score j (proj ω j)
        have hEq : (1 + 1 : ℝ) * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)) =
            (2 * (r / 10) / (G.deg e.u : ℝ)) * (k : ℝ) := by ring
        linarith
      · exact absurd hhi hnot_high
    have hmono := ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((mediumSamplePMF n r c).toOuterMeasure.mono hsub)
    rw [← PMF.toOuterMeasure_map_apply, hmap_proj] at hmono
    refine hmono.trans ?_
    have hμ : ∑ j : Fin k, ∑ a : Fin (dIdx.1 + 1),
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))) a).toReal * score j a ≤
        (k : ℝ) * (r / 10) / (G.deg e.u : ℝ) := by
      rw [hmean, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlow hdu_pos_r.le)
        (Nat.cast_nonneg k)
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
      (fun _ : Fin k ↦ Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1)))
      score hscore_Icc hμ (by norm_num : (0 : ℝ) ≤ 1) (le_refl 1)
    refine hch.trans ?_
    rw [← hexp_n]
    exact Real.exp_le_exp.mpr (by linarith)
  · by_cases hhigh : 3 * (r / 10) ≤ (medDeg G α r e.u : ℝ)
    · have hsub : {ω : MediumSampleSpace n r c |
          ((medDeg G α r e.u : ℝ) ≤ r / 10 ∧ (detMediumR n α r c ω).eval G e ≠ .forward) ∨
          (3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) ∧
            (detMediumR n α r c ω).eval G e ≠ .backward)} ⊆
          proj ⁻¹' {outcome : Fin k → Fin (dIdx.1 + 1) |
            ∑ j : Fin k, score j (outcome j) ≤
              (1 - (1 / 3 : ℝ)) * (3 * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)))} := by
        intro ω hω
        rcases hω with ⟨hlo, -⟩ | ⟨-, hne⟩
        · exact absurd hlo hlow
        · rw [heval_eq] at hne
          have hle : ∑ j : Fin k, score j (proj ω j) ≤
              (2 * (r / 10) / (G.deg e.u : ℝ)) * (k : ℝ) := by
            by_contra hgt
            push Not at hgt
            simp [not_le.mpr hgt] at hne
          change ∑ j : Fin k, score j (proj ω j) ≤
            (1 - (1 / 3 : ℝ)) * (3 * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)))
          have hEq : (1 - (1 / 3 : ℝ)) * (3 * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ))) =
              (2 * (r / 10) / (G.deg e.u : ℝ)) * (k : ℝ) := by ring
          linarith
      have hmono := ENNReal.toReal_mono
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((mediumSamplePMF n r c).toOuterMeasure.mono hsub)
      rw [← PMF.toOuterMeasure_map_apply, hmap_proj] at hmono
      refine hmono.trans ?_
      have hμ : 3 * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)) ≤
          ∑ j : Fin k, ∑ a : Fin (dIdx.1 + 1),
            ((Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1))) a).toReal * score j a := by
        rw [hmean]
        have hEq : 3 * ((k : ℝ) * (r / 10) / (G.deg e.u : ℝ)) =
            (k : ℝ) * ((3 * (r / 10)) / (G.deg e.u : ℝ)) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhigh hdu_pos_r.le)
          (Nat.cast_nonneg k)
      have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
        (fun _ : Fin k ↦ Cslib.Probability.PMF.uniformOfFintype (Fin (dIdx.1 + 1)))
        score hscore_Icc hμ (by norm_num : (0 : ℝ) ≤ 1 / 3)
      refine hch.trans ?_
      rw [← hexp_n]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hempty : {ω : MediumSampleSpace n r c |
          ((medDeg G α r e.u : ℝ) ≤ r / 10 ∧ (detMediumR n α r c ω).eval G e ≠ .forward) ∨
          (3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) ∧
            (detMediumR n α r c ω).eval G e ≠ .backward)} = ∅ := by
        ext ω
        simp [hlow, hhigh]
      rw [hempty]
      have h0 : ((mediumSamplePMF n r c).toOuterMeasure ∅).toReal = 0 := by simp
      rw [h0]
      positivity

/-- Deterministic correctness of Algorithm 1 on any shared-randomness sample `ω` where all
medium-to-medium edge queries satisfy the Chernoff threshold property. -/
private theorem detMediumR_isROrientationOn_of_good {n α : ℕ} {r c : ℝ} (hn : 2 ≤ n) (hα : 1 ≤ α)
    (hr_low : 10 * ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3) ≤ r)
    (hr_high : r ≤ Real.sqrt (2 * (α : ℝ) * n))
    (G : GraphInput n) [DecidableRel G.graph.Adj] (hG : HasArboricityLe G.graph α)
    (ω : MediumSampleSpace n r c)
    (hgood : ∀ e : EdgeQuery n, e.u ∈ mediumVerts G α r → e.v ∈ mediumVerts G α r →
      ((medDeg G α r e.u : ℝ) ≤ r / 10 → (detMediumR n α r c ω).eval G e = .forward) ∧
      (3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) → (detMediumR n α r c ω).eval G e = .backward)) :
    (detMediumR n α r c ω).IsROrientationOn G r := by
  set s : ℝ := r / 10 with hs_def
  have hr_ge10 : (10 : ℝ) ≤ r := ten_le_of_medium_lower hn hα hr_low
  have hs_pos : 0 < s := by linarith [hs_def]
  have hhr_pos : 0 < r := by linarith
  have hr_lt_large : r < (α : ℝ) * n / s := by
    rw [lt_div_iff₀ hs_pos]
    have hsq : r ^ 2 ≤ 2 * (α : ℝ) * n := by
      have h1 := pow_le_pow_left₀ hhr_pos.le hr_high 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hαn : (0 : ℝ) < (α : ℝ) * n := by positivity
    nlinarith [hs_def]
  have hr_cube : 1000 * (α : ℝ) ^ 2 * n ≤ r ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hr_low 3
    have hrhs : (10 * ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3)) ^ 3 = 1000 * (α : ℝ) ^ 2 * n := by
      rw [mul_pow, ← Real.rpow_natCast (((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    linarith
  have hsum_deg : ∑ v : Fin n, (G.deg v : ℝ) ≤ 2 * (α : ℝ) * n := by
    have h1 : ∑ v : Fin n, G.deg v ≤ 2 * α * n := by
      have h2 := hG.sum_degree_le_mul
      simp only [Fintype.card_fin] at h2
      simpa [G.deg_eq_degree] using h2
    exact_mod_cast h1
  -- Bound the number of large vertices: `|L| ≤ 2 s`.
  have hcard_large : ((largeVerts G α r).card : ℝ) ≤ 2 * s := by
    have hmul : ((largeVerts G α r).card : ℝ) * ((α : ℝ) * n / s) ≤ 2 * (α : ℝ) * n := by
      calc ((largeVerts G α r).card : ℝ) * ((α : ℝ) * n / s)
          = ∑ _v ∈ largeVerts G α r, ((α : ℝ) * n / s) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ largeVerts G α r, (G.deg v : ℝ) :=
              Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin n, (G.deg v : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ ≤ 2 * (α : ℝ) * n := hsum_deg
    have hαn : (0 : ℝ) < (α : ℝ) * n := by positivity
    have h1 : ((largeVerts G α r).card : ℝ) * ((α : ℝ) * n) ≤ 2 * s * ((α : ℝ) * n) := by
      have h2 := (mul_le_mul_iff_left₀ hs_pos).mpr hmul
      have hl : ((largeVerts G α r).card : ℝ) * ((α : ℝ) * n / s) * s =
          ((largeVerts G α r).card : ℝ) * ((α : ℝ) * n) := by field_simp
      linarith
    exact le_of_mul_le_mul_right h1 hαn
  -- Bound the number of medium vertices: `|M| ≤ 2 α n / r`.
  have hcard_med : ((mediumVerts G α r).card : ℝ) ≤ 2 * (α : ℝ) * n / r := by
    rw [le_div_iff₀ hhr_pos]
    calc ((mediumVerts G α r).card : ℝ) * r
        = ∑ _v ∈ mediumVerts G α r, r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ mediumVerts G α r, (G.deg v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ ((Finset.mem_filter.mp hv).2).1.le
      _ ≤ ∑ v : Fin n, (G.deg v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ ≤ 2 * (α : ℝ) * n := hsum_deg
  -- Bound the number of medium vertices with `> s` medium neighbors: `|H| ≤ 3 s`.
  let H_set : Finset (Fin n) := (mediumVerts G α r).filter fun u ↦ s < (medDeg G α r u : ℝ)
  have hcard_H : (H_set.card : ℝ) ≤ 3 * s := by
    let GM := G.graph.induce (mediumVerts G α r : Set (Fin n))
    have hGM : HasArboricityLe GM α := hG.induce _
    have hsum_GM : ∑ x : (mediumVerts G α r : Set (Fin n)), GM.degree x ≤
        2 * α * (mediumVerts G α r).card := by
      have h1 := hGM.sum_degree_le_mul
      simpa [Fintype.card_coe] using h1
    have hdeg_GM : ∀ x : (mediumVerts G α r : Set (Fin n)), GM.degree x = medDeg G α r x.1 := by
      intro x
      simp only [SimpleGraph.degree, medDeg]
      refine Finset.card_bij (fun (y : (mediumVerts G α r : Set (Fin n))) _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact Finset.mem_filter.mpr ⟨y.2, hy⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwM, hadj⟩
        exact ⟨⟨w, hwM⟩, (SimpleGraph.mem_neighborFinset GM x ⟨w, hwM⟩).mpr hadj, rfl⟩
    have hsum_medDeg : ∑ u ∈ mediumVerts G α r, medDeg G α r u ≤
        2 * α * (mediumVerts G α r).card := by
      rw [← Finset.sum_attach (mediumVerts G α r)]
      have hEq : ∑ x ∈ (mediumVerts G α r).attach, medDeg G α r x.1 =
          ∑ x : (mediumVerts G α r : Set (Fin n)), GM.degree x := by
        rw [← Finset.univ_eq_attach]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1, x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
          (fun y _ ↦ ⟨⟨y.1, y.2⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ ↦ (hdeg_GM ⟨x.1, x.2⟩).symm)
      rw [hEq]
      exact hsum_GM
    have hsum_medDeg_r : ∑ u ∈ mediumVerts G α r, (medDeg G α r u : ℝ) ≤
        4 * (α : ℝ) ^ 2 * n / r := by
      have h1 : (∑ u ∈ mediumVerts G α r, (medDeg G α r u : ℝ)) ≤
          2 * (α : ℝ) * ((mediumVerts G α r).card : ℝ) := by exact_mod_cast hsum_medDeg
      calc ∑ u ∈ mediumVerts G α r, (medDeg G α r u : ℝ)
          ≤ 2 * (α : ℝ) * ((mediumVerts G α r).card : ℝ) := h1
        _ ≤ 2 * (α : ℝ) * (2 * (α : ℝ) * n / r) :=
              mul_le_mul_of_nonneg_left hcard_med (by positivity)
        _ = 4 * (α : ℝ) ^ 2 * n / r := by ring
    have hH_mul : (H_set.card : ℝ) * s ≤ 4 * (α : ℝ) ^ 2 * n / r := by
      calc (H_set.card : ℝ) * s
          = ∑ _u ∈ H_set, s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ H_set, (medDeg G α r u : ℝ) :=
              Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
        _ ≤ ∑ u ∈ mediumVerts G α r, (medDeg G α r u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ 4 * (α : ℝ) ^ 2 * n / r := hsum_medDeg_r
    have hbound : 4 * (α : ℝ) ^ 2 * n / r ≤ 3 * s * s := by
      rw [div_le_iff₀ hhr_pos]
      have hα2n : (0 : ℝ) ≤ (α : ℝ) ^ 2 * n := by positivity
      have : 3 * s * s * r = (3 / 100 : ℝ) * r ^ 3 := by rw [hs_def]; ring
      linarith
    exact le_of_mul_le_mul_right (hH_mul.trans hbound) hs_pos
  -- Now verify `outDegree w ≤ r` for every vertex `w`.
  rw [DetLCA.isROrientationOn_iff]
  intro w
  rw [(detMediumR n α r c ω).outDegree_toOrientation G w]
  set outN : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
    ∃ h : G.graph.Adj w x,
      (w < x ∧ (detMediumR n α r c ω).eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
      (x < w ∧ (detMediumR n α r c ω).eval G (EdgeQuery.ofNe h.ne) = .backward)
  -- Case 1: `w` is small (`G.deg w ≤ r`).
  by_cases hw_small : (G.deg w : ℝ) ≤ r
  · have hsub : outN ⊆ G.graph.neighborFinset w := by
      intro x hx
      exact (SimpleGraph.mem_neighborFinset G.graph w x).mpr (Finset.mem_filter.mp hx).2.1
    have hcard : outN.card ≤ G.deg w := by
      rw [G.deg_eq_degree, SimpleGraph.degree]
      exact Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans hw_small
  · push Not at hw_small
    -- Case 2: `w` is large (`α n / s ≤ G.deg w`).
    by_cases hw_large : (α : ℝ) * n / s ≤ (G.deg w : ℝ)
    · have hsub : outN ⊆ largeVerts G α r := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hadj, ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩⟩
        · rw [EdgeQuery.ofNe_of_lt hlt] at hdir
          by_contra hxL
          have hx_lt : (G.deg x : ℝ) < (α : ℝ) * n / s := by
            simpa [largeVerts, ← hs_def] using hxL
          simp only [detMediumR, DetLCA.eval_mk, ProbeTree.eval_probe,
            GraphInput.answer_degree, detMediumBody, not_le.mpr hw_small, ↓reduceIte,
            ← hs_def] at hdir
          by_cases hxS : (G.deg x : ℝ) ≤ r
          · simp [hxS] at hdir
          · simp [hxS, hw_large] at hdir
        · rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt] at hdir
          by_contra hxL
          have hx_lt : (G.deg x : ℝ) < (α : ℝ) * n / s := by
            simpa [largeVerts, ← hs_def] using hxL
          simp only [detMediumR, DetLCA.eval_mk, ProbeTree.eval_probe,
            GraphInput.answer_degree, detMediumBody, ← hs_def] at hdir
          by_cases hxS : (G.deg x : ℝ) ≤ r
          · simp [hxS] at hdir
          · simp [hxS, not_le.mpr hw_small, not_le.mpr hx_lt, hw_large] at hdir
      have hcard : (outN.card : ℝ) ≤ ((largeVerts G α r).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith [hs_def]
    · -- Case 3: `w` is medium (`r < G.deg w < α n / s`).
      push Not at hw_large
      have hwM : w ∈ mediumVerts G α r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_small, hw_large⟩
      -- Every out-neighbor of `w` is either large or medium (never small).
      have hno_small : ∀ x ∈ outN, r < (G.deg x : ℝ) := by
        intro x hx
        by_contra hxS
        push Not at hxS
        rcases (Finset.mem_filter.mp hx).2 with ⟨hadj, ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩⟩
        · rw [EdgeQuery.ofNe_of_lt hlt] at hdir
          simp only [detMediumR, DetLCA.eval_mk, ProbeTree.eval_probe,
            GraphInput.answer_degree, detMediumBody, not_le.mpr hw_small, hxS, ↓reduceIte,
            ProbeTree.eval_ret] at hdir
          cases hdir
        · rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt] at hdir
          simp only [detMediumR, DetLCA.eval_mk, ProbeTree.eval_probe,
            GraphInput.answer_degree, detMediumBody, hxS, ↓reduceIte, ProbeTree.eval_ret] at hdir
          cases hdir
      let outMed : Finset (Fin n) := outN.filter fun x ↦ x ∈ mediumVerts G α r
      have hsplit : outN ⊆ largeVerts G α r ∪ outMed := by
        intro x hx
        by_cases hxL : (α : ℝ) * n / s ≤ (G.deg x : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)
        · push Not at hxL
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr
              ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_small x hx, hxL⟩⟩)
      have houtMed_le : (outMed.card : ℝ) ≤ 3 * s := by
        by_cases hmd : (medDeg G α r w : ℝ) < 3 * s
        · have hsub : outMed ⊆ (mediumVerts G α r).filter fun x ↦ G.graph.Adj w x := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxO, hxM⟩
            exact Finset.mem_filter.mpr ⟨hxM, (Finset.mem_filter.mp hxO).2.1⟩
          have hcard : (outMed.card : ℝ) ≤ (medDeg G α r w : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          linarith
        · push Not at hmd
          have hsub : outMed ⊆ H_set := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxO, hxM⟩
            rcases (Finset.mem_filter.mp hxO).2 with ⟨hadj, ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩⟩
            · rw [EdgeQuery.ofNe_of_lt hlt] at hdir
              have hbw := (hgood ⟨w, x, hlt⟩ hwM hxM).2 hmd
              rw [hbw] at hdir
              cases hdir
            · rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt] at hdir
              refine Finset.mem_filter.mpr ⟨hxM, ?_⟩
              by_contra hle
              push Not at hle
              have hfw := (hgood ⟨x, w, hgt⟩ hxM hwM).1 hle
              rw [hfw] at hdir
              cases hdir
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard_H
      have hcard_union : (outN.card : ℝ) ≤
          ((largeVerts G α r).card : ℝ) + (outMed.card : ℝ) := by
        have hnat : outN.card ≤ (largeVerts G α r).card + outMed.card :=
          (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
        exact_mod_cast hnat
      linarith [hs_def]

/-- **Proposition 3.5** (`prop:ub-2`, `arXiv:2501.02136`): for any `n ≥ 2`, `α ≥ 1`, confidence
exponent `c ≥ 0`, and `10 (α^2 n)^{1/3} ≤ r ≤ (2 α n)^{1/2}`, Algorithm 1 (`randMediumR`) uses
only adjacency-list and degree probes, makes at most
`(16 + 1200 (c + 2)) * ((α n / r^2) * log n)` probes per edge query (deterministically in the worst
case), and `r`-orients every `n`-vertex graph of arboricity at most `α` with probability at least
`1 - n^{-c}`. -/
theorem prop_ub_2 {n α : ℕ} {r c : ℝ} (hn : 2 ≤ n) (hα : 1 ≤ α) (hc : 0 ≤ c)
    (hr_low : 10 * ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3) ≤ r)
    (hr_high : r ≤ Real.sqrt (2 * (α : ℝ) * n)) :
    ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
      (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
      (∀ D ∈ A.support, ∀ G e,
        (D.probeCount G e : ℝ) ≤
          (16 + 1200 * (c + 2)) * ((α : ℝ) * n / r ^ 2 * Real.log (n : ℝ))) ∧
      ∀ G : GraphInput n, HasArboricityLe G.graph α →
        1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal := by
  have hr_pos : 0 < r := by linarith [ten_le_of_medium_lower hn hα hr_low]
  refine ⟨randMediumR n α r c, ?_, ?_, ?_⟩
  · intro D hD
    rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨ω, -, rfl⟩
    exact detMediumR_usesOnlyListAndDegree n α r c ω
  · intro D hD G e
    rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨ω, -, rfl⟩
    exact detMediumR_probeCount_le hn hα hc hr_pos hr_high ω G e
  · intro G hG
    classical
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (randMediumR n α r c)
      {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r}
    suffices hfail :
        ((randMediumR n α r c).toOuterMeasure
          {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r}ᶜ).toReal ≤
        (n : ℝ) ^ (-c) by linarith
    rw [randMediumR, PMF.toOuterMeasure_map_apply]
    let medEdges : Finset (EdgeQuery n) :=
      Finset.univ.filter fun e : EdgeQuery n ↦
        e.u ∈ mediumVerts G α r ∧ e.v ∈ mediumVerts G α r
    let badEdge : EdgeQuery n → Set (MediumSampleSpace n r c) := fun e ↦
      {ω : MediumSampleSpace n r c |
        ((medDeg G α r e.u : ℝ) ≤ r / 10 ∧ (detMediumR n α r c ω).eval G e ≠ .forward) ∨
        (3 * (r / 10) ≤ (medDeg G α r e.u : ℝ) ∧ (detMediumR n α r c ω).eval G e ≠ .backward)}
    have hsub : detMediumR n α r c ⁻¹'
        {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r}ᶜ ⊆
        ⋃ e ∈ medEdges, badEdge e := by
      intro ω hω
      by_contra hnot
      apply hω
      refine detMediumR_isROrientationOn_of_good hn hα hr_low hr_high G hG ω ?_
      intro e huM hvM
      have hne : ω ∉ badEdge e := fun h ↦
        hnot (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ e, huM, hvM⟩) h)
      simp only [badEdge, Set.mem_ofPred_eq, not_or, not_and, not_not] at hne
      exact hne
    have hmono := ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((mediumSamplePMF n r c).toOuterMeasure.mono hsub)
    refine hmono.trans ((pmf_toOuterMeasure_biUnion_toReal_le _ medEdges badEdge).trans ?_)
    calc ∑ e ∈ medEdges, ((mediumSamplePMF n r c).toOuterMeasure (badEdge e)).toReal
        ≤ ∑ _e ∈ medEdges, (n : ℝ) ^ (-(c + 2)) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            rcases (Finset.mem_filter.mp he).2 with ⟨huM, hvM⟩
            exact mediumEdge_bad_prob_le hn hα hc hr_low G e huM hvM
      _ = (medEdges.card : ℝ) * (n : ℝ) ^ (-(c + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(c + 2)) := by
            have hcard : medEdges.card ≤ n ^ 2 :=
              (Finset.card_le_univ medEdges).trans (card_edgeQuery_le_sq n)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (n : ℝ) ^ (-c) := by
            have hpos : (0 : ℝ) < n := by positivity
            rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast (n : ℝ) 2).symm,
              ← Real.rpow_add hpos]
            congr 1; ring

end Papers.arxiv_2501_02136
