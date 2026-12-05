module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien de Castelnau, Mingfei Yu, Giovanni
   De Micheli, "Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis", arXiv:2506.12883,
   https://arxiv.org/abs/2506.12883. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12883.EGraph
import Mathlib.Data.Nat.Find

/-!
# HE Cost Extraction (Algorithm 2) and End-to-End Cut Tracing Optimality

This module formalizes Algorithm 2 (`alg:he_extraction`, Extraction for HE cost) from Section 4.1
of Julien de Castelnau, Mingfei Yu, and Giovanni De Micheli, *Cut Tracing with E-Graphs for Boolean
FHE Circuit Synthesis* (`arXiv:2506.12883`), together with existence of optimal extractors, exact
window optimality, exactness of the depth-bound proxy cost `Cᵢ = (MD_best + i)² × MC`, a global
optimality horizon criterion for `k`, and the end-to-end cut-tracing dominance theorem.

## Main definitions

* `Papers.arxiv_2506_12883.IsMDOptimal`: specification of `md_global_greedy_dag(E)` (an extracted
  XAG achieving the minimum multiplicative depth in `E`).
* `Papers.arxiv_2506_12883.IsDepthBoundedMCOptimal`: specification of `depth_bounded_ilp(E, d)`
  (an extracted XAG with `MD ≤ d` minimizing `MC`).
* `Papers.arxiv_2506_12883.heExtractionStep`, `heExtractionState`, `heExtraction`: exact
  line-by-line formalization of Algorithm 2 (`alg:he_extraction`).

## Main results

* `Papers.arxiv_2506_12883.exists_isMDOptimal`, `exists_isDepthBoundedMCOptimal`: unconditional
  existence of optimal MD and depth-bounded MC extractors on any nonempty e-graph.
* `Papers.arxiv_2506_12883.heExtraction_isExtractedFrom`, `heExtraction_computes`,
  `circuitMD_heExtraction_le`: extraction, semantic soundness, and depth bound of Algorithm 2.
* `Papers.arxiv_2506_12883.heCost_heExtraction_le_window`: exact optimality of Algorithm 2 over
  all extracted XAGs with `MD ≤ MD_best + k`.
* `Papers.arxiv_2506_12883.heExtractionState_cost_exact`: the tracked upper-bound cost
  `(MD_best + i)² × MC` equals the exact `heCost` of the returned circuit at termination.
* `Papers.arxiv_2506_12883.heCost_heExtraction_le_global`: sufficient horizon criterion for
  unconditional global HE-cost optimality over the entire e-graph.
* `Papers.arxiv_2506_12883.cutTracing_heExtraction_dominance`: end-to-end soundness and dominance
  of cut tracing followed by Algorithm 2 over the initial, intermediate, and final baseline XAGs.
-/

public section

namespace Papers.arxiv_2506_12883

open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Specifications and Existence of MD-Optimal and Depth-Bounded MC-Optimal Extractors -/

/-- Specification of `md_global_greedy_dag(E)` (Section 4.1): `N` is extracted from `E` and
achieves the minimum multiplicative depth among all XAGs extractable from `E`. -/
def IsMDOptimal {n m : ℕ} (E : EGraph Zhegalkin.signature n m) (N : XAG n m) : Prop :=
  IsExtractedFrom E N ∧ ∀ N' : XAG n m, IsExtractedFrom E N' → circuitMD N ≤ circuitMD N'

/-- Specification of `depth_bounded_ilp(E, d)` (Section 4.1): `N` is extracted from `E`, satisfies
`circuitMD N ≤ d`, and achieves the minimum multiplicative complexity among all extracted XAGs of
depth at most `d`. -/
def IsDepthBoundedMCOptimal {n m : ℕ} (E : EGraph Zhegalkin.signature n m) (d : ℕ)
    (N : XAG n m) : Prop :=
  IsExtractedFrom E N ∧ circuitMD N ≤ d ∧
    ∀ N' : XAG n m, IsExtractedFrom E N' → circuitMD N' ≤ d → circuitMC N ≤ circuitMC N'

/-- An MD-optimal circuit is extractable from `E`. -/
theorem IsMDOptimal.isExtractedFrom {n m : ℕ} {E : EGraph Zhegalkin.signature n m} {N : XAG n m}
    (h : IsMDOptimal E N) : IsExtractedFrom E N :=
  h.1

/-- An MD-optimal circuit achieves minimum multiplicative depth over all circuits in `E`. -/
theorem IsMDOptimal.le {n m : ℕ} {E : EGraph Zhegalkin.signature n m} {N : XAG n m}
    (h : IsMDOptimal E N) {N' : XAG n m} (hN' : IsExtractedFrom E N') :
    circuitMD N ≤ circuitMD N' :=
  h.2 N' hN'

/-- Characterization of `IsMDOptimal`. -/
theorem isMDOptimal_iff {n m : ℕ} {E : EGraph Zhegalkin.signature n m} {N : XAG n m} :
    IsMDOptimal E N ↔
      IsExtractedFrom E N ∧ ∀ N' : XAG n m, IsExtractedFrom E N' → circuitMD N ≤ circuitMD N' :=
  Iff.rfl

/-- Characterization of `IsDepthBoundedMCOptimal`. -/
theorem isDepthBoundedMCOptimal_iff {n m : ℕ} {E : EGraph Zhegalkin.signature n m} {d : ℕ}
    {N : XAG n m} :
    IsDepthBoundedMCOptimal E d N ↔
      IsExtractedFrom E N ∧ circuitMD N ≤ d ∧
        ∀ N' : XAG n m, IsExtractedFrom E N' → circuitMD N' ≤ d → circuitMC N ≤ circuitMC N' :=
  Iff.rfl

/-- Every e-graph representing at least one XAG admits an MD-optimal extracted XAG. -/
theorem exists_isMDOptimal {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    (hne : ∃ c : XAG n m, IsExtractedFrom E c) :
    ∃ N : XAG n m, IsMDOptimal E N := by
  classical
  have hex : ∃ d : ℕ, ∃ c : XAG n m, IsExtractedFrom E c ∧ circuitMD c = d :=
    let ⟨c, hc⟩ := hne
    ⟨circuitMD c, c, hc, rfl⟩
  obtain ⟨N, hNext, hNmd⟩ := Nat.find_spec hex
  refine ⟨N, hNext, fun N' hN' => ?_⟩
  rw [hNmd]
  exact Nat.find_min' hex ⟨N', hN', rfl⟩

/-- Whenever an e-graph contains an XAG of depth at most `d`, it admits a depth-bounded MC-optimal
extracted XAG for bound `d`. -/
theorem exists_isDepthBoundedMCOptimal {n m : ℕ} {E : EGraph Zhegalkin.signature n m} {d : ℕ}
    (hne : ∃ c : XAG n m, IsExtractedFrom E c ∧ circuitMD c ≤ d) :
    ∃ N : XAG n m, IsDepthBoundedMCOptimal E d N := by
  classical
  have hex : ∃ mc : ℕ, ∃ c : XAG n m, IsExtractedFrom E c ∧ circuitMD c ≤ d ∧ circuitMC c = mc :=
    let ⟨c, hc, hmd⟩ := hne
    ⟨circuitMC c, c, hc, hmd, rfl⟩
  obtain ⟨N, hNext, hNmd, hNmc⟩ := Nat.find_spec hex
  refine ⟨N, hNext, hNmd, fun N' hN' hN'md => ?_⟩
  rw [hNmc]
  exact Nat.find_min' hex ⟨N', hN', hN'md, rfl⟩

/-- If `N₀` is MD-optimal in `E`, then for every depth bound `d ≥ circuitMD N₀`, a depth-bounded
MC-optimal XAG exists in `E`. -/
theorem exists_isDepthBoundedMCOptimal_of_isMDOptimal {n m : ℕ}
    {E : EGraph Zhegalkin.signature n m} {N₀ : XAG n m} (hmd : IsMDOptimal E N₀)
    {d : ℕ} (hd : circuitMD N₀ ≤ d) :
    ∃ N : XAG n m, IsDepthBoundedMCOptimal E d N :=
  exists_isDepthBoundedMCOptimal ⟨N₀, hmd.1, hd⟩

/-! ### Algorithm 2 (`alg:he_extraction`): Extraction for HE Cost -/

/-- One iteration of the `for i = 0 → k` loop in Algorithm 2 (`alg:he_extraction`, lines 3–7). -/
@[expose] def heExtractionStep {n m : ℕ} (md₀ : ℕ) (ilp : ℕ → XAG n m)
    (acc : XAG n m × ℕ) (i : ℕ) : XAG n m × ℕ :=
  let N := ilp (md₀ + i)
  let cᵢ := (md₀ + i) ^ 2 * circuitMC N
  if cᵢ ≤ acc.2 then (N, cᵢ) else acc

/-- Full state `(N_best, C_best)` produced by Algorithm 2 (`alg:he_extraction`, lines 1–8) after
running `mdGreedy` followed by `k + 1` ILP iterations `i = 0, 1, …, k`. -/
@[expose] def heExtractionState {n m : ℕ} (mdGreedy : XAG n m) (ilp : ℕ → XAG n m) (k : ℕ) :
    XAG n m × ℕ :=
  let md₀ := circuitMD mdGreedy
  let c₀ := md₀ ^ 2 * circuitMC mdGreedy
  (List.range (k + 1)).foldl (heExtractionStep md₀ ilp) (mdGreedy, c₀)

/-- Extracted XAG returned by Algorithm 2 (`alg:he_extraction`, line 8). -/
@[expose] def heExtraction {n m : ℕ} (mdGreedy : XAG n m) (ilp : ℕ → XAG n m) (k : ℕ) :
    XAG n m :=
  (heExtractionState mdGreedy ilp k).1

private theorem heExtraction_foldl_spec {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    (md₀ k : ℕ) (ilp : ℕ → XAG n m) (l : List ℕ)
    (hl_le : ∀ i ∈ l, i ≤ k)
    (hl_ilp : ∀ i ∈ l, IsDepthBoundedMCOptimal E (md₀ + i) (ilp (md₀ + i)))
    (acc : XAG n m × ℕ)
    (hacc_ext : IsExtractedFrom E acc.1)
    (hacc_md : circuitMD acc.1 ≤ md₀ + k)
    (hacc_cost : heCost acc.1 ≤ acc.2) :
    let res := l.foldl (heExtractionStep md₀ ilp) acc
    IsExtractedFrom E res.1 ∧
    circuitMD res.1 ≤ md₀ + k ∧
    heCost res.1 ≤ res.2 ∧
    res.2 ≤ acc.2 ∧
    ∀ i ∈ l, res.2 ≤ (md₀ + i) ^ 2 * circuitMC (ilp (md₀ + i)) := by
  induction l generalizing acc with
  | nil =>
    exact ⟨hacc_ext, hacc_md, hacc_cost, le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    have ha_le : a ≤ k := hl_le a List.mem_cons_self
    have ha_ilp : IsDepthBoundedMCOptimal E (md₀ + a) (ilp (md₀ + a)) :=
      hl_ilp a List.mem_cons_self
    have hstep_he : heCost (ilp (md₀ + a)) ≤ (md₀ + a) ^ 2 * circuitMC (ilp (md₀ + a)) := by
      rw [heCost_eq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha_ilp.2.1 2)
    have hrest_le : ∀ i ∈ rest, i ≤ k := fun i hi => hl_le i (List.mem_cons_of_mem a hi)
    have hrest_ilp : ∀ i ∈ rest, IsDepthBoundedMCOptimal E (md₀ + i) (ilp (md₀ + i)) :=
      fun i hi => hl_ilp i (List.mem_cons_of_mem a hi)
    by_cases hcmp : (md₀ + a) ^ 2 * circuitMC (ilp (md₀ + a)) ≤ acc.2
    · have hstep : heExtractionStep md₀ ilp acc a =
          (ilp (md₀ + a), (md₀ + a) ^ 2 * circuitMC (ilp (md₀ + a))) := by
        simp only [heExtractionStep, hcmp, ↓reduceIte]
      rw [hstep]
      obtain ⟨hext, hmd, hcost, hle, hall⟩ :=
        ih hrest_le hrest_ilp (ilp (md₀ + a), (md₀ + a) ^ 2 * circuitMC (ilp (md₀ + a)))
          ha_ilp.1 (ha_ilp.2.1.trans (Nat.add_le_add_left ha_le md₀)) hstep_he
      refine ⟨hext, hmd, hcost, hle.trans hcmp, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact hle
      · exact hall i hmem
    · have hstep : heExtractionStep md₀ ilp acc a = acc := by
        simp only [heExtractionStep, hcmp, ↓reduceIte]
      rw [hstep]
      obtain ⟨hext, hmd, hcost, hle, hall⟩ :=
        ih hrest_le hrest_ilp acc hacc_ext hacc_md hacc_cost
      refine ⟨hext, hmd, hcost, hle, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · omega
      · exact hall i hmem

/-- Core invariant bundle satisfied by `heExtractionState mdGreedy ilp k`. -/
theorem heExtractionState_spec {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i))) :
    let res := heExtractionState mdGreedy ilp k
    IsExtractedFrom E res.1 ∧
    circuitMD res.1 ≤ circuitMD mdGreedy + k ∧
    heCost res.1 ≤ res.2 ∧
    res.2 ≤ heCost mdGreedy ∧
    ∀ i ≤ k, res.2 ≤ (circuitMD mdGreedy + i) ^ 2 * circuitMC (ilp (circuitMD mdGreedy + i)) := by
  have hfold := heExtraction_foldl_spec (E := E) (circuitMD mdGreedy) k ilp (List.range (k + 1))
    (fun i hi => by rw [List.mem_range] at hi; omega)
    (fun i hi => hilp i (by rw [List.mem_range] at hi; omega))
    (mdGreedy, circuitMD mdGreedy ^ 2 * circuitMC mdGreedy)
    hmd.1 (Nat.le_add_right _ _) le_rfl
  refine ⟨hfold.1, hfold.2.1, hfold.2.2.1, hfold.2.2.2.1, fun i hi => ?_⟩
  exact hfold.2.2.2.2 i (List.mem_range.mpr (by omega))

/-- Algorithm 2 (`alg:he_extraction`) returns a valid extracted XAG from `E`. -/
theorem heExtraction_isExtractedFrom {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i))) :
    IsExtractedFrom E (heExtraction mdGreedy ilp k) :=
  (heExtractionState_spec hmd hilp).1

/-- Semantic soundness of Algorithm 2 (`alg:he_extraction`): when `E` is sound for `f`, the
extracted XAG computes `f`. -/
theorem heExtraction_computes {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {f : (Fin n → Bool) → Fin m → Bool} (hsound : E.Sound Zhegalkin.interpretation f)
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i))) :
    (heExtraction mdGreedy ilp k).Computes Zhegalkin.interpretation f :=
  computes_of_isExtractedFrom hsound (heExtraction_isExtractedFrom hmd hilp)

/-- Depth bound of Algorithm 2 (`alg:he_extraction`): the returned XAG has multiplicative depth
at most `MD_best + k`. -/
theorem circuitMD_heExtraction_le {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i))) :
    circuitMD (heExtraction mdGreedy ilp k) ≤ circuitMD mdGreedy + k :=
  (heExtractionState_spec hmd hilp).2.1

/-- Upper-bound helper: the tracked cost `C_best` in `heExtractionState` is bounded by `heCost N`
for every extracted XAG `N` with `circuitMD N ≤ circuitMD mdGreedy + k`. -/
private theorem heExtractionState_snd_le_window {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i)))
    {N : XAG n m} (hNext : IsExtractedFrom E N) (hNmd : circuitMD N ≤ circuitMD mdGreedy + k) :
    (heExtractionState mdGreedy ilp k).2 ≤ heCost N := by
  have hspec := heExtractionState_spec hmd hilp
  have hge : circuitMD mdGreedy ≤ circuitMD N := hmd.2 N hNext
  let i := circuitMD N - circuitMD mdGreedy
  have hi : i ≤ k := by omega
  have hadd : circuitMD mdGreedy + i = circuitMD N := by omega
  have hilp_i := hilp i hi
  rw [hadd] at hilp_i
  have hmc : circuitMC (ilp (circuitMD N)) ≤ circuitMC N := hilp_i.2.2 N hNext le_rfl
  have hbound := hspec.2.2.2.2 i hi
  rw [hadd] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ hmc)

/-- **Exact Window Optimality of Algorithm 2 (`alg:he_extraction`, Section 4.1)**: the XAG returned
by `heExtraction` achieves the exact minimum HE cost `MD² × MC` among all XAGs extractable from
`E` with multiplicative depth at most `MD_best + k`. -/
theorem heCost_heExtraction_le_window {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i)))
    {N : XAG n m} (hNext : IsExtractedFrom E N) (hNmd : circuitMD N ≤ circuitMD mdGreedy + k) :
    heCost (heExtraction mdGreedy ilp k) ≤ heCost N :=
  (heExtractionState_spec hmd hilp).2.2.1.trans
    (heExtractionState_snd_le_window hmd hilp hNext hNmd)

/-- **Exactness of the Depth-Bound Proxy Cost** (Algorithm 2, line 5): although Algorithm 2 scores
iteration `i` using the depth upper bound `(MD_best + i)² × MC` rather than the actual `MD(N)`,
the final tracked cost `C_best` equals the exact `heCost` of the returned XAG. -/
theorem heExtractionState_cost_exact {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i))) :
    (heExtractionState mdGreedy ilp k).2 = heCost (heExtraction mdGreedy ilp k) := by
  have hspec := heExtractionState_spec hmd hilp
  exact le_antisymm
    (heExtractionState_snd_le_window hmd hilp hspec.1 hspec.2.1)
    hspec.2.2.1

/-- **Global Optimality Horizon Criterion for Algorithm 2**: if either `MD_best = 0` or the sweep
horizon `k` satisfies `heCost mdGreedy ≤ (MD_best + k + 1)²`, then Algorithm 2 achieves the
unconditional global minimum HE cost over all XAGs extractable from `E`. -/
theorem heCost_heExtraction_le_global {n m : ℕ} {E : EGraph Zhegalkin.signature n m}
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal E mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal E (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i)))
    (hhorizon : circuitMD mdGreedy = 0 ∨ heCost mdGreedy ≤ (circuitMD mdGreedy + k + 1) ^ 2)
    {N : XAG n m} (hNext : IsExtractedFrom E N) :
    heCost (heExtraction mdGreedy ilp k) ≤ heCost N := by
  by_cases hwin : circuitMD N ≤ circuitMD mdGreedy + k
  · exact heCost_heExtraction_le_window hmd hilp hNext hwin
  · have hspec := heExtractionState_spec hmd hilp
    have hle_greedy : heCost (heExtraction mdGreedy ilp k) ≤ heCost mdGreedy :=
      hspec.2.2.1.trans hspec.2.2.2.1
    rcases hhorizon with hzero | hsq
    · have hhe0 : heCost mdGreedy = 0 := by rw [heCost_eq, hzero]; simp
      omega
    · have hgt : circuitMD mdGreedy + k + 1 ≤ circuitMD N := by omega
      have hmc_pos : 1 ≤ circuitMC N := by
        have hmd_le_mc := circuitMD_le_circuitMC N
        omega
      have hpow : (circuitMD mdGreedy + k + 1) ^ 2 ≤ circuitMD N ^ 2 :=
        Nat.pow_le_pow_left hgt 2
      have hheN : (circuitMD mdGreedy + k + 1) ^ 2 ≤ heCost N := by
        calc
          (circuitMD mdGreedy + k + 1) ^ 2 = (circuitMD mdGreedy + k + 1) ^ 2 * 1 :=
            (Nat.mul_one _).symm
          _ ≤ circuitMD N ^ 2 * circuitMC N := Nat.mul_le_mul hpow hmc_pos
          _ = heCost N := rfl
      exact hle_greedy.trans (hsq.trans hheN)

/-! ### End-to-End Cut Tracing + Algorithm 2 Dominance Theorem -/

/-- **End-to-End Cut Tracing + HE Extraction Theorem** (Sections 3.2 and 4.1):
Given any initial XAG `c₀` and any composed cut-tracing flow `TraceState.init c₀ →* stMid →* stFin`
(e.g., MC rewriting/resubstitution followed by ESOP balancing, Figure 4):
1. Running Algorithm 2 (`heExtraction`) on `stFin.egraph` produces an XAG computing the exact same
   Boolean function as `c₀`;
2. Its HE cost is at most that of every circuit in `stFin.egraph` with `MD ≤ MD_best + k` — in
   particular dominating `c₀`, `stMid.circuit`, and `stFin.circuit` whenever their depths lie in
   the sweep window;
3. Whenever `MD_best = 0` or `heCost mdGreedy ≤ (MD_best + k + 1)²`, it dominates `c₀`,
   `stMid.circuit`, `stFin.circuit`, and every extractable XAG unconditionally. -/
theorem cutTracing_heExtraction_dominance {n m : ℕ} (c₀ : XAG n m)
    {stMid stFin : TraceState Zhegalkin.signature n m}
    (h1 : TraceFlow Zhegalkin.interpretation (TraceState.init c₀) stMid)
    (h2 : TraceFlow Zhegalkin.interpretation stMid stFin)
    {mdGreedy : XAG n m} {ilp : ℕ → XAG n m} {k : ℕ}
    (hmd : IsMDOptimal stFin.egraph mdGreedy)
    (hilp : ∀ i ≤ k, IsDepthBoundedMCOptimal stFin.egraph (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i))) :
    let cOut := heExtraction mdGreedy ilp k
    cOut.Computes Zhegalkin.interpretation (c₀.eval Zhegalkin.interpretation) ∧
    (circuitMD c₀ ≤ circuitMD mdGreedy + k → heCost cOut ≤ heCost c₀) ∧
    (circuitMD stMid.circuit ≤ circuitMD mdGreedy + k → heCost cOut ≤ heCost stMid.circuit) ∧
    (circuitMD stFin.circuit ≤ circuitMD mdGreedy + k → heCost cOut ≤ heCost stFin.circuit) ∧
    ((circuitMD mdGreedy = 0 ∨ heCost mdGreedy ≤ (circuitMD mdGreedy + k + 1) ^ 2) →
      heCost cOut ≤ heCost c₀ ∧
      heCost cOut ≤ heCost stMid.circuit ∧
      heCost cOut ≤ heCost stFin.circuit) := by
  have hinv0 := TraceState.inv_init Zhegalkin.interpretation c₀
  obtain ⟨hinvMid, hsub0Mid⟩ := traceFlow_inv_and_subset h1 hinv0
  obtain ⟨hinvFin, hsubMidFin⟩ := traceFlow_inv_and_subset h2 hinvMid
  have hsub0Fin := hsub0Mid.trans hsubMidFin
  have hc0 : IsExtractedFrom stFin.egraph c₀ := by
    have hinit := hinv0.isExtractedFrom
    rw [TraceState.init_circuit] at hinit
    exact hsub0Fin.isExtractedFrom hinit
  have hmid : IsExtractedFrom stFin.egraph stMid.circuit :=
    hsubMidFin.isExtractedFrom hinvMid.isExtractedFrom
  have hfin : IsExtractedFrom stFin.egraph stFin.circuit :=
    hinvFin.isExtractedFrom
  refine ⟨heExtraction_computes hinvFin.sound hmd hilp,
    fun h => heCost_heExtraction_le_window hmd hilp hc0 h,
    fun h => heCost_heExtraction_le_window hmd hilp hmid h,
    fun h => heCost_heExtraction_le_window hmd hilp hfin h,
    fun hhor => ⟨heCost_heExtraction_le_global hmd hilp hhor hc0,
      heCost_heExtraction_le_global hmd hilp hhor hmid,
      heCost_heExtraction_le_global hmd hilp hhor hfin⟩⟩

end Papers.arxiv_2506_12883
