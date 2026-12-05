module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.MaxKEdgeAlg
public import Papers.arxiv_2509_05157.DynamicForests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 5.2: Maximal `k`-Edge-Connected Subgraphs (`theorem:computingmaximal`,
`corollary:mult`, `theorem:dynamicsubgraphs`)

This module completes the formalization of Section 5.2 of
`main.tex` (lines 165–201 and 593–650):

## Main definitions

* `peelingCascadeGraph`: explicit `4k`-vertex simple graph family (`k ≥ 3`) demonstrating that
  Algorithm 3's peeling loop can delete `≥ k * (k - 1)` edges after a single size-2 cut.
* `SupportsMaxKEdgeQueryWorstCase`, `SupportsMaxKEdgeQueryAmortized`: fully dynamic query
  predicates for returning `maximalKEdgePartition` w.h.p. while restoring the dynamic state.

## Main results

* `theorem_computingmaximal` (`main.tex:168–170, 606–635`): computes `maximalKEdgePartition` of any
  `n`-vertex, `m`-edge simple graph w.h.p. in `Õ(m + n^2 / k)` time.
* `corollary_mult` (`main.tex:178–181`): computes `maximalKEdgePartition` of any `n`-vertex,
  `m`-edge multigraph w.h.p. in `Õ(m + k^2 * n + k * n^2)` time via `lemma:reduction`.
* `alg3_peeling_edges_lower_bound`: proves that on `peelingCascadeGraph k` (`k ≥ 3`), every vertex
  initially has degree `≥ k`, `(A, B)` has cut weight `2 < k`, `B` is `k`-edge-connected, and
  `peelLoop` on `A` deletes `≥ k * (k - 1)` edges (strictly exceeding `n^2 / k = 16k` for `k ≥ 18`).
* `theorem_dynamicsubgraphs` and `theorem_dynamicsubgraphs_of_sq_le` (`main.tex:187–198, 638`):
  all three dynamic regimes with exact query budget `min(m, n*k) + n^2 / k` (and sharp `n^2 / k`
  whenever `k^2 ≤ n` or `m * k ≤ n^2`).
* Unconditional non-vacuity witnesses and concrete 8-vertex `K₄ + bridge + K₄` witness.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut Cslib.Probability Cslib.DataStructure

/-! ### Polylogarithmic helper bounds for Algorithm 3 -/

section PolyLogHelpers

private theorem log_add_one_le_self {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n := by
  have h1 : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem isPolyLog_pow_base {f : ℕ → ℕ} (hf : IsPolyLog f) (d : ℕ) :
    IsPolyLog (fun n => (f n) ^ d) := by
  induction d with
  | zero => simpa using isPolyLog_const 1
  | succ d ih => simpa [pow_succ] using ih.mul hf

private theorem isPolyLog_sparsifierQueryFactor_comp (c : ℕ) :
    IsPolyLog (fun n => sparsifierQueryFactor (alg3CompReliability c n) n) := by
  have hcr : IsPolyLog (alg3CompReliability c) := isPolyLog_alg3CompReliability c
  have hv : IsPolyLog (fun n => votingNumSamples n (alg3CompReliability c n)) := by
    have heq : (fun n => votingNumSamples n (alg3CompReliability c n)) =
        fun n => 131072 * (alg3CompReliability c n + 3) * (Nat.log 2 n + 1) := by
      funext n; exact votingNumSamples_eq n _
    rw [heq]
    exact ((isPolyLog_const 131072).mul (hcr.add (isPolyLog_const 3))).mul isPolyLog_log
  have hmid : IsPolyLog (fun n => 8200 * (1045 + 2 * alg3CompReliability c n) + 20) :=
    ((isPolyLog_const 8200).mul ((isPolyLog_const 1045).add
      ((isPolyLog_const 2).mul hcr))).add (isPolyLog_const 20)
  have hsp : (fun n => sparsifierQueryFactor (alg3CompReliability c n) n) =
      fun n => (votingNumSamples n (alg3CompReliability c n) + 1) *
        (8200 * (1045 + 2 * alg3CompReliability c n) + 20) * (Nat.log 2 n + 1) := by
    funext n; exact sparsifierQueryFactor_eq _ n
  rw [hsp]
  exact ((hv.add (isPolyLog_const 1)).mul hmid).mul isPolyLog_log

private theorem exists_polyLog_T_mc_upper {T_mc : ℕ → ℕ} (hMcLog : IsPolyLog T_mc) (c : ℕ) :
    ∃ T_mc_n : ℕ → ℕ, IsPolyLog T_mc_n ∧
      ∀ {n m : ℕ}, 2 ≤ n →
        m ≤ 1024 * (1045 + 2 * alg3CompReliability c n) * n → T_mc m ≤ T_mc_n n := by
  obtain ⟨C_mc, d_mc, hMc_bd⟩ := isPolyLog_iff.mp hMcLog
  let K₀ : ℕ := 1024 * (1045 + 2 * (c + 2))
  let T_mc_n : ℕ → ℕ := fun n => C_mc * (Nat.log 2 K₀ + 1 + 2 * (Nat.log 2 n + 1)) ^ d_mc
  have hbase : IsPolyLog (fun n => Nat.log 2 K₀ + 1 + 2 * (Nat.log 2 n + 1)) :=
    (isPolyLog_const (Nat.log 2 K₀ + 1)).add ((isPolyLog_const 2).mul isPolyLog_log)
  refine ⟨T_mc_n, (isPolyLog_const C_mc).mul (isPolyLog_pow_base hbase d_mc), fun {n m} hn hm => ?_⟩
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  have hLn : Nat.log 2 n + 1 ≤ n := log_add_one_le_self (by omega)
  have hK : 1024 * (1045 + 2 * alg3CompReliability c n) ≤ K₀ * n := by
    rw [alg3CompReliability_eq]
    dsimp only [K₀]
    have h1 : 1045 + 2 * ((c + 2) * (Nat.log 2 n + 1)) ≤
        (1045 + 2 * (c + 2)) * (Nat.log 2 n + 1) := by nlinarith
    have h2 : 1024 * (1045 + 2 * ((c + 2) * (Nat.log 2 n + 1))) ≤
        1024 * (1045 + 2 * (c + 2)) * (Nat.log 2 n + 1) := by nlinarith
    exact h2.trans (Nat.mul_le_mul_left _ hLn)
  have hm_sq : m ≤ K₀ * (n * n) := by
    calc m ≤ 1024 * (1045 + 2 * alg3CompReliability c n) * n := hm
      _ ≤ K₀ * n * n := Nat.mul_le_mul_right n hK
      _ = K₀ * (n * n) := by ring
  have h2K : K₀ < 2 ^ (Nat.log 2 K₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) K₀
  have h2n : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpow : m < 2 ^ (Nat.log 2 K₀ + 1 + 2 * (Nat.log 2 n + 1)) := by
    have hnn : n * n < 2 ^ (2 * (Nat.log 2 n + 1)) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h2n h2n
    rw [pow_add]
    exact lt_of_le_of_lt hm_sq (Nat.mul_lt_mul'' h2K hnn)
  have hlog_m : Nat.log 2 m + 1 ≤ Nat.log 2 K₀ + 1 + 2 * (Nat.log 2 n + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp; omega
    · exact Nat.log_lt_of_lt_pow hm0 hpow
  exact (hMc_bd m).trans (Nat.mul_le_mul_left C_mc (Nat.pow_le_pow_left hlog_m d_mc))

private theorem pmf_pure_fail_zero' {α : Type*} {x : α} {Q : α → Prop} (hx : Q x) :
    (PMF.pure x).toOuterMeasure {y | ¬Q y} = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  intro y
  by_cases hy : y = x
  · subst hy
    have hnot : y ∉ {z | ¬Q z} := by simpa [Set.mem_ofPred_eq] using hx
    rw [Set.indicator_of_notMem hnot]
  · simp [PMF.pure_apply, hy]

private theorem empty_edges_eq' (n : ℕ) : (DynamicGraphState.empty n).edges = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [← (DynamicGraphState.empty n).toSimpleGraph_edgeFinset, SimpleGraph.mem_edgeFinset,
      DynamicGraphState.toSimpleGraph_empty]
    simp

end PolyLogHelpers

/-! ### Static simple graphs (`theorem:computingmaximal`, `main.tex:168–170, 606–635`) -/

section StaticSimpleGraphs

/-- **Theorem `theorem:computingmaximal` (`main.tex`, lines 168–170
and 606–635)**:
For any simple graph `G` on `Fin n` (`n ≥ 2`) with `m = G.edgeFinset.card` edges, any positive
integer `k ≥ 1`, and any reliability parameter `c ≥ 1`, given polylogarithmic Sleator–Tarjan trees,
Euler-tour trees, amortized dynamic MSF (e.g. Holm–de Lichtenberg–Thorup 2001), and a static
near-linear minimum-cut solver (e.g. Karger 2000), Algorithm 3 computes the exact partition
`maximalKEdgePartition (adjWeight G) k` with probability at least `1 - 1 / n ^ c` in total time
`Õ(m + n ^ 2 / k)`. -/
theorem theorem_computingmaximal {U_Tree U_MSF T_mc : ℕ → ℕ}
    (hTreeLog : IsPolyLog U_Tree) (hMSFLog : IsPolyLog U_MSF) (hMcLog : IsPolyLog T_mc)
    (T_ST : DynamicTreeFamily U_Tree) (T_ET : EulerTourFamily U_Tree)
    (M : DynamicMSFAmortizedFamily U_MSF) (S_mc : StaticMinCutSolver T_mc)
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ C_fac : ℕ → ℕ, IsPolyLog C_fac ∧
      ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          ∃ μ : PMF (Finset (Finset (Fin n)) × ℕ),
            μ.toOuterMeasure {r | ¬(
              r.1 = maximalKEdgePartition (adjWeight G) k ∧
              r.2 ≤ C_fac n * (G.edgeFinset.card + n ^ 2 / k))} ≤
              (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨U_CS, U_SF, hCS_pl, hSF_pl, hCS_ex, hSF_ex⟩ :=
    (lemma_dyn_forest_datastructures hTreeLog T_ST T_ET).2.1 hMSFLog M
  obtain ⟨T_mc_n, hTmc_pl, hTmc_bd⟩ := exists_polyLog_T_mc_upper hMcLog c
  let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
  let U_fac : ℕ → ℕ := fun n => U_SF n + U_CS n + 1
  let B_v : ℕ → ℕ := fun n =>
    sparsifierQueryFactor (alg3CompReliability c n) n * U_fac n +
      T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)
  let C_fac : ℕ → ℕ := fun n => 3 * U_upd n + 2 * B_v n
  have hU_upd_pl : IsPolyLog U_upd := (hSF_pl.add hCS_pl).add (isPolyLog_const 12)
  have hU_fac_pl : IsPolyLog U_fac := (hSF_pl.add hCS_pl).add (isPolyLog_const 1)
  have hBv_pl : IsPolyLog B_v :=
    ((isPolyLog_sparsifierQueryFactor_comp c).mul hU_fac_pl).add
      (hTmc_pl.mul (((isPolyLog_const 1024).mul ((isPolyLog_const 1045).add
        ((isPolyLog_const 2).mul (isPolyLog_alg3CompReliability c)))).add (isPolyLog_const 1)))
  have hC_pl : IsPolyLog C_fac :=
    ((isPolyLog_const 3).mul hU_upd_pl).add ((isPolyLog_const 2).mul hBv_pl)
  refine ⟨C_fac, hC_pl, fun {n k} hn hk G _ => ?_⟩
  obtain ⟨C_CS, τ_CS, exec_CS, R_CS, c₀_CS, w_CS, Φ_CS, hr₀_CS, hΦ₀_CS, A_CS⟩ := hCS_ex n
  obtain ⟨C_SF, τ_SF, exec_SF, R_SF, c₀_SF, w_SF, Φ_SF, hr₀_SF, hΦ₀_SF, A_SF⟩ := hSF_ex n
  obtain ⟨C, τ, exec, R, c_emp, w, Φ, hr_emp, hΦ_emp, A_R, hCompQ⟩ :=
    dynCompNMC_build_amortized R_SF R_CS hr₀_SF hΦ₀_SF hr₀_CS hΦ₀_CS A_SF A_CS
  have hloop : ∀ e ∈ G.edgeFinset, ¬e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeFinset he
  have hdisj : Disjoint G.edgeFinset (DynamicGraphState.empty n).edges := by
    rw [empty_edges_eq' n]; exact Finset.disjoint_empty_right _
  obtain ⟨G₀, c₀, cost_init, hG₀_edges, hr₀, hcost_init⟩ :=
    dynamicGraph_insertMany_amortized R A_R hr_emp G.edgeFinset hloop hdisj
  have hG₀_eq : G₀.edges = G.edgeFinset := by
    rw [hG₀_edges, empty_edges_eq' n, Finset.empty_union]
  have hG₀_graph : G₀.toSimpleGraph = G := by
    ext u v
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, G₀.toSimpleGraph_edgeFinset,
      hG₀_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  obtain ⟨μ_alg, hμ_alg⟩ :=
    alg3_master hn hk hc S_mc (fun m hm => hTmc_bd hn hm) R A_R hCompQ hr₀
  refine ⟨μ_alg.bind fun r => PMF.pure (r.1, cost_init + r.2.2), ?_⟩
  have hbind := pmf_bind_fail_le μ_alg (fun r => PMF.pure (r.1, cost_init + r.2.2))
    (fun r => r.1 = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k ∧
      R.rep G₀ r.2.1 ∧
      r.2.2 + Φ G₀ r.2.1 ≤
        2 * min G₀.edges.card (n * k) * U_upd n +
          (if k < n then 2 * B_v n * (n ^ 2 / k) else 0) + Φ G₀ c₀)
    (fun r => r.1 = maximalKEdgePartition (adjWeight G) k ∧
      r.2 ≤ C_fac n * (G.edgeFinset.card + n ^ 2 / k))
    ((1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞)) 0 hμ_alg
  rw [add_zero] at hbind
  refine hbind fun r hr => ?_
  rw [pmf_pure_fail_zero']
  refine ⟨?_, ?_⟩
  · convert hr.1 using 2
    funext u v
    by_cases h : G.Adj u v
    · rw [adjWeight_of_adj h, adjWeight_of_adj (hG₀_graph.symm ▸ h)]
    · rw [adjWeight_of_not_adj h, adjWeight_of_not_adj (hG₀_graph.symm ▸ h)]
  · have hmin_le : min G₀.edges.card (n * k) ≤ G.edgeFinset.card :=
      (min_le_left _ _).trans (le_of_eq (congrArg Finset.card hG₀_eq))
    have hmul_min : 2 * min G₀.edges.card (n * k) * U_upd n ≤
        2 * G.edgeFinset.card * U_upd n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hmin_le)
    have hite_le : (if k < n then 2 * B_v n * (n ^ 2 / k) else 0) ≤
        2 * B_v n * (n ^ 2 / k) := by split_ifs <;> omega
    have hcost_init' : cost_init + Φ G₀ c₀ ≤ G.edgeFinset.card * U_upd n := by
      simpa only [hΦ_emp, add_zero] using hcost_init
    have h3m : G.edgeFinset.card * U_upd n + 2 * G.edgeFinset.card * U_upd n =
        3 * G.edgeFinset.card * U_upd n := by ring
    have htot_eq : C_fac n * (G.edgeFinset.card + n ^ 2 / k) =
        3 * G.edgeFinset.card * U_upd n + 2 * B_v n * (n ^ 2 / k) +
          3 * U_upd n * (n ^ 2 / k) + 2 * B_v n * G.edgeFinset.card := by
      dsimp only [C_fac]; ring
    have hcost_r := hr.2.2
    omega

end StaticSimpleGraphs

/-! ### Static multigraphs (`corollary:mult`, `main.tex:178–181`) -/

section StaticMultigraphs

/-- In any loopless symmetric multigraph, every vertex degree is at most
`totalDoubledWeight W / 2`. -/
private theorem rowDeg_le_half_totalDoubledWeight {n : ℕ} {W : Fin n → Fin n → ℕ}
    (hW : IsMultigraph W) (v : Fin n) :
    rowDeg W v ≤ totalDoubledWeight W / 2 := by
  have h1 : 2 * rowDeg W v ≤ totalDoubledWeight W := by
    unfold totalDoubledWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hrest : rowDeg W v ≤ ∑ u ∈ Finset.univ.erase v, rowDeg W u := by
      unfold rowDeg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hW.2 v, zero_add]
      refine Finset.sum_le_sum fun u _ => ?_
      calc W v u = W u v := hW.1 v u
        _ ≤ ∑ w : Fin n, W u w :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  omega

/-- If every vertex in a multigraph `W` has degree `< k`, then `maximalKEdgePartition W k` consists
solely of singletons. -/
private theorem maximalKEdgePartition_eq_singletons_of_deg_lt {n k : ℕ} {W : Fin n → Fin n → ℕ}
    (hdeg : ∀ v : Fin n, rowDeg W v < k) :
    maximalKEdgePartition W k = Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)) := by
  refine (eq_maximalKEdgePartition_of_cover (W := W) (k := k) ?_ ?_).symm
  · intro T hT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
    refine isMaximalKEdgeConnected_iff.mpr ⟨isKEdgeConnectedOn_singleton W k v, fun S hSk hvS => ?_⟩
    by_contra hnot
    have hv : v ∈ S := hvS (Finset.mem_singleton_self v)
    have hne : ({v} : Finset (Fin n)) ≠ S := fun hEq => hnot (hEq ▸ Finset.Subset.refl _)
    have hge := (isKEdgeConnectedOn_iff_crossWeight.mp hSk).2 {v} hvS
      (Finset.singleton_nonempty v) hne
    have hle : crossWeight W {v} (S \ {v}) ≤ rowDeg W v := by
      rw [crossWeight_eq_sum, Finset.sum_singleton, rowDeg]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have := hdeg v
    omega
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩

/-- **Corollary `corollary:mult` (`main.tex`, lines 178–181)**:
For any multigraph `W` on `Fin n` (`n ≥ 2`) with `m = totalDoubledWeight W / 2` edges, any
positive integer `k ≥ 1`, and any reliability parameter `c ≥ 1`, reducing `W` to a simple graph
via `multigraph_to_simple_reduction` (`lemma:reduction`) and invoking `theorem_computingmaximal`
computes `maximalKEdgePartition W k` with probability at least `1 - 1 / n ^ c` in total time
`Õ(m + k ^ 2 * n + k * n ^ 2)` (polylog in `n + min m k`). -/
theorem corollary_mult {U_Tree U_MSF T_mc : ℕ → ℕ}
    (hTreeLog : IsPolyLog U_Tree) (hMSFLog : IsPolyLog U_MSF) (hMcLog : IsPolyLog T_mc)
    (T_ST : DynamicTreeFamily U_Tree) (T_ET : EulerTourFamily U_Tree)
    (M : DynamicMSFAmortizedFamily U_MSF) (S_mc : StaticMinCutSolver T_mc)
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ C_fac : ℕ → ℕ, IsPolyLog C_fac ∧
      ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
        ∀ {W : Fin n → Fin n → ℕ}, IsMultigraph W →
          let m := totalDoubledWeight W / 2
          ∃ μ : PMF (Finset (Finset (Fin n)) × ℕ),
            μ.toOuterMeasure {r | ¬(
              r.1 = maximalKEdgePartition W k ∧
              r.2 ≤ C_fac (n + min m k) * (m + k ^ 2 * n + k * n ^ 2))} ≤
              (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨C_s, hCs_pl, hsimple⟩ :=
    theorem_computingmaximal hTreeLog hMSFLog hMcLog T_ST T_ET M S_mc hc
  obtain ⟨C₀, d₀, hCs_bd⟩ := isPolyLog_iff.mp hCs_pl
  let C_fac : ℕ → ℕ := fun N => 4 * C₀ * 2 ^ d₀ * (Nat.log 2 N + 1) ^ d₀
  have hC_pl : IsPolyLog C_fac :=
    isPolyLog_iff.mpr ⟨4 * C₀ * 2 ^ d₀, d₀, fun _ => le_rfl⟩
  refine ⟨C_fac, hC_pl, fun {n k} hn hk W hW => ?_⟩
  intro m
  by_cases hmk : m < k
  · have hdeg : ∀ v : Fin n, rowDeg W v < k := fun v =>
      lt_of_le_of_lt (rowDeg_le_half_totalDoubledWeight hW v) hmk
    refine ⟨PMF.pure (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)), 0), ?_⟩
    rw [pmf_pure_fail_zero' ⟨(maximalKEdgePartition_eq_singletons_of_deg_lt hdeg).symm,
      Nat.zero_le _⟩]
    exact bot_le
  · have hkm : k ≤ m := by omega
    have hmin_eq : min m k = k := min_eq_right hkm
    obtain ⟨n', G', _, dec, hn_le, hn'_le, hm'_le, hdec⟩ := multigraph_to_simple_reduction hk hW
    obtain ⟨μ', hμ'⟩ := hsimple (hn.trans hn_le) hk G'
    have hprob_le : (1 : ℝ≥0∞) / ((n' ^ c : ℕ) : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) :=
      ENNReal.div_le_div_left (Nat.cast_le.mpr (Nat.pow_le_pow_left hn_le c)) 1
    refine ⟨μ'.bind fun r => PMF.pure (dec r.1, r.2), ?_⟩
    have hbind := pmf_bind_fail_le μ' (fun r => PMF.pure (dec r.1, r.2))
      (fun r => r.1 = maximalKEdgePartition (adjWeight G') k ∧
        r.2 ≤ C_s n' * (G'.edgeFinset.card + n' ^ 2 / k))
      (fun r => r.1 = maximalKEdgePartition W k ∧
        r.2 ≤ C_fac (n + min m k) * (m + k ^ 2 * n + k * n ^ 2))
      ((1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞)) 0 (hμ'.trans hprob_le)
    rw [add_zero] at hbind
    refine hbind fun r hr => ?_
    rw [pmf_pure_fail_zero']
    refine ⟨hr.1.symm ▸ hdec, ?_⟩
    have hn'_sq : n' ≤ (n + min m k) ^ 2 := by
      rw [hmin_eq, sq]
      have h1 : k + 1 ≤ n + k := by omega
      have h2 : n ≤ n + k := by omega
      exact hn'_le.trans (Nat.mul_le_mul h1 h2)
    have hlog_n' : Nat.log 2 n' + 1 ≤ 2 * (Nat.log 2 (n + min m k) + 1) := by
      have hlt : n + min m k < 2 ^ (Nat.log 2 (n + min m k) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have hlt2 : n' < 2 ^ (2 * (Nat.log 2 (n + min m k) + 1)) := by
        rw [two_mul, pow_add]
        exact lt_of_le_of_lt hn'_sq (by rw [sq]; exact Nat.mul_lt_mul'' hlt hlt)
      exact Nat.log_lt_of_lt_pow (by omega) hlt2
    have hCs_n' : C_s n' ≤ C₀ * 2 ^ d₀ * (Nat.log 2 (n + min m k) + 1) ^ d₀ := by
      calc C_s n' ≤ C₀ * (Nat.log 2 n' + 1) ^ d₀ := hCs_bd n'
        _ ≤ C₀ * (2 * (Nat.log 2 (n + min m k) + 1)) ^ d₀ :=
            Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hlog_n' d₀)
        _ = C₀ * 2 ^ d₀ * (Nat.log 2 (n + min m k) + 1) ^ d₀ := by rw [mul_pow]; ring
    have hdiv_le : n' ^ 2 / k ≤ 4 * (k * n ^ 2) := by
      have h1 : n' ≤ 2 * k * n := by nlinarith
      have h2 : n' ^ 2 ≤ (4 * (k * n ^ 2)) * k := by nlinarith
      exact Nat.div_le_of_le_mul (by linarith)
    have hsum_le : G'.edgeFinset.card + n' ^ 2 / k ≤ 4 * (m + k ^ 2 * n + k * n ^ 2) := by
      dsimp only [m] at hm'_le ⊢; omega
    calc r.2 ≤ C_s n' * (G'.edgeFinset.card + n' ^ 2 / k) := hr.2
      _ ≤ (C₀ * 2 ^ d₀ * (Nat.log 2 (n + min m k) + 1) ^ d₀) *
            (4 * (m + k ^ 2 * n + k * n ^ 2)) := Nat.mul_le_mul hCs_n' hsum_le
      _ = C_fac (n + min m k) * (m + k ^ 2 * n + k * n ^ 2) := by dsimp only [C_fac]; ring

end StaticMultigraphs

/-! ### Peeling cascade lower bound for dynamic Algorithm 3 (`main.tex:187–198, 622–624, 638`) -/

section PeelingCascadeCounterexample

/-- Explicit `4k`-vertex simple graph family (`k ≥ 3`) where `A = {0, ..., 2k - 1}` is the
`(k - 1)`-th power of the path `P_{2k}`, `B = {2k, ..., 4k - 1}` is the clique `K_{2k}`, and `A`
and `B` are connected by exactly two edges `s(0, 2k)` and `s(2k - 1, 2k + 1)`. Every vertex has
degree `≥ k`, `(A, B)` has cut weight `2 < k`, `B` is `k`-edge-connected, and after removing the
two cut edges Algorithm 3's peeling loop deletes `≥ k * (k - 1)` edges inside `A`. -/
def peelingCascadeGraph (k : ℕ) : SimpleGraph (Fin (4 * k)) where
  Adj i j :=
    (i.val < 2 * k ∧ j.val < 2 * k ∧ i ≠ j ∧
      (if i.val < j.val then j.val - i.val < k else i.val - j.val < k)) ∨
    (2 * k ≤ i.val ∧ 2 * k ≤ j.val ∧ i ≠ j) ∨
    (i.val = 0 ∧ j.val = 2 * k) ∨ (j.val = 0 ∧ i.val = 2 * k) ∨
    (i.val = 2 * k - 1 ∧ j.val = 2 * k + 1) ∨ (j.val = 2 * k - 1 ∧ i.val = 2 * k + 1)
  symm := ⟨by
    intro i j h
    rcases h with ⟨hi, hj, hne, hdist⟩ | ⟨hi, hj, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨hj, hi, hne.symm, ?_⟩
      by_cases hlt : i.val < j.val
      · have hnot : ¬j.val < i.val := by omega
        simp only [hlt, ↓reduceIte] at hdist
        simp only [hnot, ↓reduceIte]; exact hdist
      · have hlt' : j.val < i.val := by
          have : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
          omega
        simp only [hlt, ↓reduceIte] at hdist
        simp only [hlt', ↓reduceIte]; exact hdist
    · exact Or.inr (Or.inl ⟨hj, hi, hne.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨_, _, hne, _⟩ | ⟨_, _, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega⟩

/-- Adjacency characterization for `peelingCascadeGraph`. -/
theorem peelingCascadeGraph_adj_iff (k : ℕ) (i j : Fin (4 * k)) :
    (peelingCascadeGraph k).Adj i j ↔
      (i.val < 2 * k ∧ j.val < 2 * k ∧ i ≠ j ∧
        (if i.val < j.val then j.val - i.val < k else i.val - j.val < k)) ∨
      (2 * k ≤ i.val ∧ 2 * k ≤ j.val ∧ i ≠ j) ∨
      (i.val = 0 ∧ j.val = 2 * k) ∨ (j.val = 0 ∧ i.val = 2 * k) ∨
      (i.val = 2 * k - 1 ∧ j.val = 2 * k + 1) ∨ (j.val = 2 * k - 1 ∧ i.val = 2 * k + 1) := by
  unfold peelingCascadeGraph; rfl

/-- Decidable adjacency instance for `peelingCascadeGraph`. -/
instance instDecidableRelPeelingCascadeGraph (k : ℕ) :
    DecidableRel (peelingCascadeGraph k).Adj := fun i j =>
  decidable_of_iff _ (peelingCascadeGraph_adj_iff k i j).symm

/-- **Algorithm 3 dynamic peeling lower bound (`main.tex:187–198, 622–624, 638`)**:
On `G = peelingCascadeGraph k` (`k ≥ 3`, `n = 4 * k`) with vertex bipartition `A = {i < 2k}` and
`B = {i ≥ 2k}`:
1. Every vertex has degree `≥ k` in `G`, so Algorithm 3 performs zero peeling before splitting `G`;
2. `crossWeight (adjWeight G) A B = 2 < k` and `B` is `k`-edge-connected;
3. Once `(A, B)` is cut, `peelLoop G k A` peels all `2k` vertices of `A` (`S_p = ∅`) and deletes
   at least `k * (k - 1)` edges (strictly exceeding `n ^ 2 / k = 16 * k` for all `k ≥ 18`). -/
theorem alg3_peeling_edges_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    let G := peelingCascadeGraph k
    let A : Finset (Fin (4 * k)) := Finset.univ.filter fun i => i.val < 2 * k
    let B : Finset (Fin (4 * k)) := Finset.univ.filter fun i => 2 * k ≤ i.val
    (∀ v : Fin (4 * k), k ≤ crossWeight (adjWeight G) {v} (Finset.univ \ {v})) ∧
    (peelLoop G k Finset.univ).1 = Finset.univ ∧
    crossWeight (adjWeight G) A B = 2 ∧
    IsKEdgeConnectedOn (adjWeight G) k B ∧
    (peelLoop G k A).1 = ∅ ∧
    k * (k - 1) ≤ (peelLoop G k A).2.2.card ∧
    (18 ≤ k → (4 * k) ^ 2 / k < (peelLoop G k A).2.2.card) := by
  intro G A B
  have hdeg_all : ∀ v : Fin (4 * k),
      k ≤ crossWeight (adjWeight G) {v} (Finset.univ \ {v}) := by
    intro v
    rw [crossWeight_singleton_eq_card_neighbors G]
    by_cases hv : v.val < 2 * k
    · by_cases hv0 : v.val = 0
      · let S_nb : Finset (Fin (4 * k)) :=
          (Finset.Ico 1 k).attach.image
            (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩)
            ∪ {⟨2 * k, by omega⟩}
        have hsub : S_nb ⊆ (Finset.univ.erase v).filter fun u => G.Adj v u := by
          intro u hu
          rw [Finset.mem_filter, Finset.mem_erase]
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨hx1, hxk⟩ := Finset.mem_Ico.mp hx
            have hne : (⟨x, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
              simp only [Fin.ext_iff] at h; omega
            refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
            left; refine ⟨hv, by dsimp only; omega, hne.symm, ?_⟩
            have hlt : v.val < x := by omega
            dsimp only
            simp only [hlt, ↓reduceIte]; omega
          · rw [Finset.mem_singleton] at h2; subst h2
            have hne : (⟨2 * k, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
              simp only [Fin.ext_iff] at h; omega
            refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
            exact Or.inr (Or.inr (Or.inl ⟨hv0, rfl⟩))
        have hcard_S : S_nb.card = k := by
          dsimp only [S_nb]
          have hdisj : Disjoint
              ((Finset.Ico 1 k).attach.image
                fun x => (⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ : Fin (4 * k)))
              {⟨2 * k, by omega⟩} := by
            rw [Finset.disjoint_singleton_right]
            intro hm
            obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp hm
            simp only [Fin.mk.injEq] at heq
            have := (Finset.mem_Ico.mp hx).2; omega
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
            Finset.card_image_of_injective]
          · rw [Finset.card_attach, Nat.card_Ico]; omega
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        calc k = S_nb.card := hcard_S.symm
          _ ≤ _ := Finset.card_le_card hsub
      · by_cases hve : v.val = 2 * k - 1
        · let S_nb : Finset (Fin (4 * k)) :=
            (Finset.Ico k (2 * k - 1)).attach.image
              (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩)
              ∪ {⟨2 * k + 1, by omega⟩}
          have hsub : S_nb ⊆ (Finset.univ.erase v).filter fun u => G.Adj v u := by
            intro u hu
            rw [Finset.mem_filter, Finset.mem_erase]
            rcases Finset.mem_union.mp hu with h1 | h2
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
              have hne : (⟨x, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
                simp only [Fin.ext_iff] at h; omega
              refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
              left; refine ⟨hv, by dsimp only; omega, hne.symm, ?_⟩
              have hnot : ¬v.val < x := by omega
              dsimp only
              simp only [hnot, ↓reduceIte]; omega
            · rw [Finset.mem_singleton] at h2; subst h2
              have hne : (⟨2 * k + 1, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
                simp only [Fin.ext_iff] at h; omega
              refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hve, rfl⟩))))
          have hcard_S : S_nb.card = k := by
            dsimp only [S_nb]
            have hdisj : Disjoint
                ((Finset.Ico k (2 * k - 1)).attach.image
                  fun x => (⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ : Fin (4 * k)))
                {⟨2 * k + 1, by omega⟩} := by
              rw [Finset.disjoint_singleton_right]
              intro hm
              obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp hm
              simp only [Fin.mk.injEq] at heq
              have := (Finset.mem_Ico.mp hx).2; omega
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
              Finset.card_image_of_injective]
            · rw [Finset.card_attach, Nat.card_Ico]; omega
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          calc k = S_nb.card := hcard_S.symm
            _ ≤ _ := Finset.card_le_card hsub
        · by_cases hlow : v.val < k
          · let S_nb : Finset (Fin (4 * k)) :=
              (Finset.Ico (v.val + 1) (v.val + k)).attach.image
                (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩)
                ∪ {⟨0, by omega⟩}
            have hsub : S_nb ⊆ (Finset.univ.erase v).filter fun u => G.Adj v u := by
              intro u hu
              rw [Finset.mem_filter, Finset.mem_erase]
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
                have hne : (⟨x, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
                  simp only [Fin.ext_iff] at h; omega
                refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
                left; refine ⟨hv, by dsimp only; omega, hne.symm, ?_⟩
                have hlt : v.val < x := by omega
                dsimp only
                simp only [hlt, ↓reduceIte]; omega
              · rw [Finset.mem_singleton] at h2; subst h2
                have hne : (⟨0, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
                  simp only [Fin.ext_iff] at h; omega
                refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
                left; refine ⟨hv, by dsimp only; omega, hne.symm, ?_⟩
                have hnot : ¬v.val < 0 := by omega
                dsimp only
                simp only [hnot, ↓reduceIte]; omega
            have hcard_S : S_nb.card = k := by
              dsimp only [S_nb]
              have hdisj : Disjoint
                  ((Finset.Ico (v.val + 1) (v.val + k)).attach.image
                    fun x => (⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ : Fin (4 * k)))
                  {⟨0, by omega⟩} := by
                rw [Finset.disjoint_singleton_right]
                intro hm
                obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp hm
                simp only [Fin.mk.injEq] at heq
                have := (Finset.mem_Ico.mp hx).1; omega
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
                Finset.card_image_of_injective]
              · rw [Finset.card_attach, Nat.card_Ico]; omega
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            calc k = S_nb.card := hcard_S.symm
              _ ≤ _ := Finset.card_le_card hsub
          · let S_nb : Finset (Fin (4 * k)) :=
              (Finset.Ico (v.val + 1 - k) v.val).attach.image
                (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩)
                ∪ {⟨2 * k - 1, by omega⟩}
            have hsub : S_nb ⊆ (Finset.univ.erase v).filter fun u => G.Adj v u := by
              intro u hu
              rw [Finset.mem_filter, Finset.mem_erase]
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
                have hne : (⟨x, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
                  simp only [Fin.ext_iff] at h; omega
                refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
                left; refine ⟨hv, by dsimp only; omega, hne.symm, ?_⟩
                have hnot : ¬v.val < x := by omega
                dsimp only
                simp only [hnot, ↓reduceIte]; omega
              · rw [Finset.mem_singleton] at h2; subst h2
                have hne : (⟨2 * k - 1, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by
                  simp only [Fin.ext_iff] at h; omega
                refine ⟨⟨hne, Finset.mem_univ _⟩, (peelingCascadeGraph_adj_iff k _ _).mpr ?_⟩
                left; refine ⟨hv, by dsimp only; omega, hne.symm, ?_⟩
                have hlt : v.val < 2 * k - 1 := by omega
                dsimp only
                simp only [hlt, ↓reduceIte]; omega
            have hcard_S : S_nb.card = k := by
              dsimp only [S_nb]
              have hdisj : Disjoint
                  ((Finset.Ico (v.val + 1 - k) v.val).attach.image
                    fun x => (⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ : Fin (4 * k)))
                  {⟨2 * k - 1, by omega⟩} := by
                rw [Finset.disjoint_singleton_right]
                intro hm
                obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp hm
                simp only [Fin.mk.injEq] at heq
                have := (Finset.mem_Ico.mp hx).2; omega
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
                Finset.card_image_of_injective]
              · rw [Finset.card_attach, Nat.card_Ico]; omega
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            calc k = S_nb.card := hcard_S.symm
              _ ≤ _ := Finset.card_le_card hsub
    · have hsub : B.erase v ⊆ (Finset.univ.erase v).filter fun u => G.Adj v u := by
        intro u hu
        obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
        have hu_ge : 2 * k ≤ u.val := (Finset.mem_filter.mp huB).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
          (peelingCascadeGraph_adj_iff k _ _).mpr (Or.inr (Or.inl ⟨by omega, hu_ge, hne.symm⟩))⟩
      have hBcard : B.card = 2 * k := by
        have hbij : B = (Finset.Ico (2 * k) (4 * k)).attach.image
            (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin (4 * k))) := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun hx => ⟨x.val, ⟨hx, x.isLt⟩, Fin.eta x _⟩,
            fun ⟨a, ⟨ha, _⟩, hEq⟩ => by subst hEq; exact ha⟩
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Ico]; omega
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have her : (B.erase v).card = 2 * k - 1 := by
        rw [Finset.card_erase_of_mem hvB, hBcard]
      have hle := Finset.card_le_card hsub
      omega
  have hpeel_univ : (peelLoop G k Finset.univ).1 = Finset.univ := by
    rw [peelLoop_of_forall_ge G k fun v _ => hdeg_all v]
  have hcut_AB : crossWeight (adjWeight G) A B = 2 := by
    rw [crossWeight_eq_sum]
    have hpair : ∀ u ∈ A, ∀ v ∈ B, adjWeight G u v =
        if (u.val = 0 ∧ v.val = 2 * k) ∨ (u.val = 2 * k - 1 ∧ v.val = 2 * k + 1) then 1 else 0 := by
      intro u hu v hv
      have huA : u.val < 2 * k := (Finset.mem_filter.mp hu).2
      have hvB : 2 * k ≤ v.val := (Finset.mem_filter.mp hv).2
      have hiff : G.Adj u v ↔
          (u.val = 0 ∧ v.val = 2 * k) ∨ (u.val = 2 * k - 1 ∧ v.val = 2 * k + 1) := by
        rw [peelingCascadeGraph_adj_iff]
        constructor
        · rintro (⟨_, hv', _, _⟩ | ⟨hu', _, _⟩ | h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩)
          · omega
          · omega
          · exact Or.inl h
          · omega
          · exact Or.inr h
          · omega
        · rintro (h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      by_cases h : (u.val = 0 ∧ v.val = 2 * k) ∨ (u.val = 2 * k - 1 ∧ v.val = 2 * k + 1)
      · simp only [h, ↓reduceIte]; exact adjWeight_of_adj (hiff.mpr h)
      · simp only [h, ↓reduceIte]; exact adjWeight_of_not_adj (mt hiff.mp h)
    let u₀ : Fin (4 * k) := ⟨0, by omega⟩
    let u₁ : Fin (4 * k) := ⟨2 * k - 1, by omega⟩
    let v₀ : Fin (4 * k) := ⟨2 * k, by omega⟩
    let v₁ : Fin (4 * k) := ⟨2 * k + 1, by omega⟩
    have hu₀A : u₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u₀]; omega⟩
    have hu₁A : u₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u₁]; omega⟩
    have hv₀B : v₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v₀]; omega⟩
    have hv₁B : v₁ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v₁]; omega⟩
    have hu_ne : u₀ ≠ u₁ := fun h => by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
    calc ∑ u ∈ A, ∑ v ∈ B, adjWeight G u v
        = ∑ u ∈ A, ∑ v ∈ B,
            (if (u.val = 0 ∧ v.val = 2 * k) ∨ (u.val = 2 * k - 1 ∧ v.val = 2 * k + 1)
              then 1 else 0) :=
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpair u hu v hv
      _ = ∑ u ∈ ({u₀, u₁} : Finset (Fin (4 * k))), ∑ v ∈ B,
            (if (u.val = 0 ∧ v.val = 2 * k) ∨ (u.val = 2 * k - 1 ∧ v.val = 2 * k + 1)
              then 1 else 0) := by
          rw [← Finset.sum_subset
            (Finset.insert_subset hu₀A (Finset.singleton_subset_iff.mpr hu₁A))]
          intro u _ hnu
          refine Finset.sum_eq_zero fun v _ => ?_
          have hfalse :
              ¬((u.val = 0 ∧ v.val = 2 * k) ∨ (u.val = 2 * k - 1 ∧ v.val = 2 * k + 1)) := by
            rintro (⟨h0, _⟩ | ⟨h1, _⟩)
            · exact hnu (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
            · exact hnu (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1)))
          simp only [hfalse, ↓reduceIte]
      _ = 2 := by
          rw [Finset.sum_pair hu_ne]
          have hs0 : ∑ v ∈ B, (if (u₀.val = 0 ∧ v.val = 2 * k) ∨
              (u₀.val = 2 * k - 1 ∧ v.val = 2 * k + 1) then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single v₀]
            · simp [u₀, v₀]
            · intro v _ hne
              have hf : ¬((u₀.val = 0 ∧ v.val = 2 * k) ∨
                  (u₀.val = 2 * k - 1 ∧ v.val = 2 * k + 1)) := by
                rintro (⟨_, hv⟩ | ⟨h0, _⟩)
                · exact hne (Fin.ext hv)
                · dsimp [u₀] at h0; omega
              simp only [hf, ↓reduceIte]
            · intro h; exact absurd hv₀B h
          have hs1 : ∑ v ∈ B, (if (u₁.val = 0 ∧ v.val = 2 * k) ∨
              (u₁.val = 2 * k - 1 ∧ v.val = 2 * k + 1) then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single v₁]
            · simp [u₁, v₁]
            · intro v _ hne
              have hf : ¬((u₁.val = 0 ∧ v.val = 2 * k) ∨
                  (u₁.val = 2 * k - 1 ∧ v.val = 2 * k + 1)) := by
                rintro (⟨h0, _⟩ | ⟨_, hv⟩)
                · dsimp [u₁] at h0; omega
                · exact hne (Fin.ext hv)
              simp only [hf, ↓reduceIte]
            · intro h; exact absurd hv₁B h
          rw [hs0, hs1]
  have hB_conn : IsKEdgeConnectedOn (adjWeight G) k B := by
    rw [isKEdgeConnectedOn_iff_crossWeight]
    have hBcard : B.card = 2 * k := by
      have hbij : B = (Finset.Ico (2 * k) (4 * k)).attach.image
          (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin (4 * k))) := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hx => ⟨x.val, ⟨hx, x.isLt⟩, Fin.eta x _⟩,
          fun ⟨a, ⟨ha, _⟩, hEq⟩ => by subst hEq; exact ha⟩
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ico]; omega
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    refine ⟨Finset.card_pos.mp (by omega), fun X hXB hXne hXneB => ?_⟩
    have h1 : 1 ≤ X.card := Finset.card_pos.mpr hXne
    have hadd : X.card + (B \ X).card = 2 * k := by
      have := Finset.card_sdiff_add_card_eq_card hXB; omega
    have h2 : 1 ≤ (B \ X).card := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXB, hXneB⟩); omega
    have hsum_eq : crossWeight (adjWeight G) X (B \ X) = X.card * (B \ X).card := by
      rw [crossWeight_eq_sum]
      calc ∑ u ∈ X, ∑ v ∈ B \ X, adjWeight G u v
          = ∑ _u ∈ X, ∑ _v ∈ B \ X, 1 := Finset.sum_congr rfl fun u hu =>
              Finset.sum_congr rfl fun v hv => adjWeight_of_adj
                ((peelingCascadeGraph_adj_iff k u v).mpr (Or.inr (Or.inl
                  ⟨(Finset.mem_filter.mp (hXB hu)).2,
                    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2,
                    fun hEq => (Finset.mem_sdiff.mp hv).2 (hEq ▸ hu)⟩)))
        _ = X.card * (B \ X).card := by simp
    rw [hsum_eq]; nlinarith
  have hSp_empty : (peelLoop G k A).1 = ∅ := by
    by_contra hne
    set S_p := (peelLoop G k A).1
    have hSne : S_p.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hps := peelLoop_spec G k A
    let v := S_p.min' hSne
    have hvSp : v ∈ S_p := Finset.min'_mem S_p hSne
    have hdeg : k ≤ crossWeight (adjWeight G) {v} (S_p \ {v}) := hps.2.1 v hvSp
    rw [crossWeight_singleton_eq_card_neighbors G] at hdeg
    have hsub : ((S_p.erase v).filter fun u => G.Adj v u).image Fin.val ⊆
        Finset.Ico (v.val + 1) (v.val + k) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨huEr, hadj⟩ := Finset.mem_filter.mp hu
      obtain ⟨huv, huSp⟩ := Finset.mem_erase.mp huEr
      have hvle : v ≤ u := Finset.min'_le S_p u huSp
      have hvlt : v.val < u.val := lt_of_le_of_ne hvle (fun h => huv (Fin.ext h.symm))
      have hvA : v.val < 2 * k := (Finset.mem_filter.mp (hps.1 hvSp)).2
      have huA : u.val < 2 * k := (Finset.mem_filter.mp (hps.1 huSp)).2
      rw [peelingCascadeGraph_adj_iff] at hadj
      rcases hadj with ⟨_, _, _, hdist⟩ | ⟨hv', _, _⟩ | ⟨_, hu'⟩ | ⟨_, hv'⟩ | ⟨_, hu'⟩ | ⟨_, hv'⟩
      · simp only [hvlt, ↓reduceIte] at hdist
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · omega
      · omega
      · omega
      · omega
      · omega
    have hcard_le : ((S_p.erase v).filter fun u => G.Adj v u).card ≤ k - 1 := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    omega
  have hEpeel_lb : k * (k - 1) ≤ (peelLoop G k A).2.2.card := by
    have hps := peelLoop_spec G k A
    let P : Finset (ℕ × ℕ) := Finset.Ico 0 k ×ˢ Finset.Ico 1 k
    let f : ℕ × ℕ → Sym2 (Fin (4 * k)) := fun p =>
      if h : p.1 < 4 * k ∧ p.1 + p.2 < 4 * k then
        s(⟨p.1, h.1⟩, ⟨p.1 + p.2, h.2⟩)
      else
        s(⟨0, by omega⟩, ⟨0, by omega⟩)
    have hsub : P.image f ⊆ (peelLoop G k A).2.2 := by
      intro e he
      obtain ⟨⟨i, d⟩, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hi, hd⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hik⟩ := Finset.mem_Ico.mp hi
      obtain ⟨hd1, hdk⟩ := Finset.mem_Ico.mp hd
      have hcond : i < 4 * k ∧ i + d < 4 * k := ⟨by omega, by omega⟩
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      let u : Fin (4 * k) := ⟨i, hcond.1⟩
      let v : Fin (4 * k) := ⟨i + d, hcond.2⟩
      have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u]; omega⟩
      have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v]; omega⟩
      have hadj : G.Adj u v := by
        rw [peelingCascadeGraph_adj_iff]
        left
        refine ⟨by dsimp [u]; omega, by dsimp [v]; omega,
          fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega, ?_⟩
        have hlt : u.val < v.val := by dsimp [u, v]; omega
        simp only [hlt, ↓reduceIte]; dsimp [u, v]; omega
      exact hps.2.2.2.2.2.1 u huA v hvA hadj
        (Or.inl (by rw [hSp_empty]; exact Finset.notMem_empty _))
    have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hi1, hd1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨hi2, hd2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
      obtain ⟨_, hik1⟩ := Finset.mem_Ico.mp hi1
      obtain ⟨hd1_1, hdk1⟩ := Finset.mem_Ico.mp hd1
      obtain ⟨_, hik2⟩ := Finset.mem_Ico.mp hi2
      obtain ⟨hd2_1, hdk2⟩ := Finset.mem_Ico.mp hd2
      have hc1 : p₁.1 < 4 * k ∧ p₁.1 + p₁.2 < 4 * k := ⟨by omega, by omega⟩
      have hc2 : p₂.1 < 4 * k ∧ p₂.1 + p₂.2 < 4 * k := ⟨by omega, by omega⟩
      dsimp only [f] at heq
      rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [Fin.mk.injEq] at ha hb
        exact Prod.ext ha (by omega)
      · simp only [Fin.mk.injEq] at ha hb
        omega
    have hPcard : (P.image f).card = k * (k - 1) := by
      rw [Finset.card_image_of_injOn hinj]
      dsimp only [P]
      rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]
      simp
    exact hPcard ▸ Finset.card_le_card hsub
  refine ⟨hdeg_all, hpeel_univ, hcut_AB, hB_conn, hSp_empty, hEpeel_lb, fun hk18 => ?_⟩
  have hdiv : (4 * k) ^ 2 / k = 16 * k := by
    have hsq : (4 * k) ^ 2 = (16 * k) * k := by ring
    rw [hsq, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv]
  have hlt : 16 * k < k * (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel]; nlinarith
  omega

end PeelingCascadeCounterexample

/-! ### Dynamic maximal `k`-edge-connected subgraphs (`theorem:dynamicsubgraphs`) -/

section DynamicMaxKEdge

/-- Query-correctness predicate for a worst-case fully dynamic maximal `k`-edge-connected subgraphs
data structure on `Fin n`: for every reachable state `c_cur` representing `G` and every
`1 ≤ k < n`, returns `maximalKEdgePartition (adjWeight G.toSimpleGraph) k` w.h.p.
(`≥ 1 - 1 / n ^ c`), restoring `R` to `G`, in cost
`≤ Q_fac n * (min G.edges.card (n * k) + n ^ 2 / k)`. -/
def SupportsMaxKEdgeQueryWorstCase {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c : ℕ) (Q_fac : ℕ → ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C} {k : ℕ},
    R.rep G c_cur → 1 ≤ k → k < n →
    ∃ μ : PMF (Finset (Finset (Fin n)) × C × ℕ),
      μ.toOuterMeasure {r | ¬(
        r.1 = maximalKEdgePartition (adjWeight G.toSimpleGraph) k ∧
        R.rep G r.2.1 ∧
        r.2.2 ≤ Q_fac n * (min G.edges.card (n * k) + n ^ 2 / k))} ≤
        (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞)

/-- Amortized counterpart of `SupportsMaxKEdgeQueryWorstCase`: query costs telescope cleanly with
the global amortized potential `Φ` shared with edge updates. -/
def SupportsMaxKEdgeQueryAmortized {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec)
    (Φ : DynamicGraphState n → C → ℕ) (c : ℕ) (Q_fac : ℕ → ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C} {k : ℕ},
    R.rep G c_cur → 1 ≤ k → k < n →
    ∃ μ : PMF (Finset (Finset (Fin n)) × C × ℕ),
      μ.toOuterMeasure {r | ¬(
        r.1 = maximalKEdgePartition (adjWeight G.toSimpleGraph) k ∧
        R.rep G r.2.1 ∧
        r.2.2 + Φ G r.2.1 ≤ Q_fac n * (min G.edges.card (n * k) + n ^ 2 / k) + Φ G c_cur)} ≤
        (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞)

/-- **Theorem `theorem:dynamicsubgraphs` (`main.tex`, lines 187–198
and 638; sharp query bound including dynamic peeling cost)**:
For any fully dynamic simple graph on `Fin n` (`n ≥ 2`), given polylogarithmic Sleator–Tarjan and
Euler-tour tree families (`T_ST`, `T_ET`) and any near-linear static minimum-cut solver
(`StaticMinCutSolver T_mc`), the global dynamic NMC data structure answers maximal
`k`-edge-connected subgraph queries for every `1 ≤ k < n` w.h.p. (`≥ 1 - 1 / n ^ c`) while
restoring the dynamic graph state across all three regimes:
1. Worst-case `n^{o(1)}` (`IsSubPoly`) update and `n^{o(1)} * (min(m, n*k) + n^2 / k)` query;
2. Amortized `Õ(1)` (`IsPolyLog`) update and `Õ(min(m, n*k) + n^2 / k)` query (native `Amortized`);
3. Worst-case `Õ(1)` (`IsPolyLog`) update and `Õ(min(m, n*k) + n^2 / k)` query.
See `theorem_dynamicsubgraphs_of_sq_le` for the exact `n^2 / k` bound when `k^2 ≤ n` or
`m * k ≤ n^2`, and `alg3_peeling_edges_lower_bound` for the necessity of the `min(m, n*k)` term
in Algorithm 3 when `k > √n`. -/
theorem theorem_dynamicsubgraphs {U_Tree T_mc : ℕ → ℕ}
    (hTreeLog : IsPolyLog U_Tree) (hMcLog : IsPolyLog T_mc)
    (T_ST : DynamicTreeFamily U_Tree) (T_ET : EulerTourFamily U_Tree)
    (S_mc : StaticMinCutSolver T_mc) {c : ℕ} (hc : 1 ≤ c) :
    -- (1) Worst-case `n^{o(1)}` update and `n^{o(1)} * (min(m, n*k) + n^2 / k)` query
    (∀ {U_MSF : ℕ → ℕ}, IsSubPoly U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsSubPoly U_upd ∧ IsSubPoly Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Bound R w (fun _ _ => U_upd n) ∧
            SupportsMaxKEdgeQueryWorstCase R c Q_fac) ∧
    -- (2) Amortized `Õ(1)` update and `Õ(min(m, n*k) + n^2 / k)` query
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFAmortizedFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ)
            (Φ : DynamicGraphState n → C → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Φ (DynamicGraphState.empty n) c₀ = 0 ∧
            Amortized R w Φ (fun _ _ => U_upd n) ∧
            SupportsMaxKEdgeQueryAmortized R Φ c Q_fac) ∧
    -- (3) Worst-case `Õ(1)` update and `Õ(min(m, n*k) + n^2 / k)` query
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Bound R w (fun _ _ => U_upd n) ∧
            SupportsMaxKEdgeQueryWorstCase R c Q_fac) := by
  classical
  obtain ⟨T_mc_n, hTmc_pl, hTmc_bd⟩ := exists_polyLog_T_mc_upper hMcLog c
  obtain ⟨hD1, hD2, hD3⟩ := lemma_dyn_forest_datastructures hTreeLog T_ST T_ET
  have hmc_term_pl : IsPolyLog (fun n =>
      T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)) :=
    hTmc_pl.mul (((isPolyLog_const 1024).mul ((isPolyLog_const 1045).add
      ((isPolyLog_const 2).mul (isPolyLog_alg3CompReliability c)))).add (isPolyLog_const 1))
  have hwc_query : ∀ {n U_SF U_CS : ℕ} {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
      {R : StateTransitionImpl (dynamicGraphSpec n) exec} {w : τ → ℕ}
      (Q_fac : ℕ → ℕ), 2 ≤ n →
      Bound R w (fun _ _ => U_SF + U_CS + 12) →
      SupportsCompNMCQueryWorstCase R (U_SF + U_CS + 1) →
      2 * (U_SF + U_CS + 12) +
        2 * (sparsifierQueryFactor (alg3CompReliability c n) n * (U_SF + U_CS + 1) +
          T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)) ≤ Q_fac n →
      SupportsMaxKEdgeQueryWorstCase R c Q_fac := by
    intro n U_SF U_CS C τ exec R w Q_fac hn B_R hCompQ hQ_le G c_cur k hr hk hkn
    obtain ⟨μ, hμ⟩ := alg3_master hn hk hc S_mc (fun m hm => hTmc_bd hn hm) R
      (bound_to_amortized B_R) hCompQ.toAmortized hr
    refine ⟨μ, hμ.trans' (PMF.toOuterMeasure_mono μ fun r hr_not hr_good => hr_not.1 ?_)⟩
    refine ⟨hr_good.1, hr_good.2.1, ?_⟩
    have hbd := hr_good.2.2
    simp only [hkn, ↓reduceIte, add_zero] at hbd
    set B_v := sparsifierQueryFactor (alg3CompReliability c n) n * (U_SF + U_CS + 1) +
      T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)
    have h1 : 2 * min G.edges.card (n * k) * (U_SF + U_CS + 12) ≤
        2 * (U_SF + U_CS + 12) * (min G.edges.card (n * k) + n ^ 2 / k) := by
      have : min G.edges.card (n * k) ≤ min G.edges.card (n * k) + n ^ 2 / k := Nat.le_add_right _ _
      nlinarith
    have h2 : 2 * B_v * (n ^ 2 / k) ≤ 2 * B_v * (min G.edges.card (n * k) + n ^ 2 / k) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have h3 : (2 * (U_SF + U_CS + 12) + 2 * B_v) * (min G.edges.card (n * k) + n ^ 2 / k) ≤
        Q_fac n * (min G.edges.card (n * k) + n ^ 2 / k) := Nat.mul_le_mul_right _ hQ_le
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: Worst-case `IsSubPoly`
    intro U_MSF hsub M
    obtain ⟨U_CS, U_SF, hCS_sp, hSF_sp, hCS_ex, hSF_ex⟩ := hD1 hsub M
    let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
    let Q_fac : ℕ → ℕ := fun n =>
      2 * U_upd n + 2 * (sparsifierQueryFactor (alg3CompReliability c n) n * (U_SF n + U_CS n + 1) +
        T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
    have hU_sp : IsSubPoly U_upd := (hSF_sp.add hCS_sp).add (isPolyLog_const 12).isSubPoly
    have hQ_sp : IsSubPoly Q_fac :=
      ((isPolyLog_const 2).isSubPoly.mul hU_sp).add
        ((isPolyLog_const 2).isSubPoly.mul
          (((isPolyLog_sparsifierQueryFactor_comp c).isSubPoly.mul
            ((hSF_sp.add hCS_sp).add (isPolyLog_const 1).isSubPoly)).add hmc_term_pl.isSubPoly))
    refine ⟨U_upd, Q_fac, hU_sp, hQ_sp, fun {n} hn => ?_⟩
    obtain ⟨C_CS, τ_CS, exec_CS, R_CS, c₀_CS, w_CS, hr₀_CS, B_CS⟩ := hCS_ex n
    obtain ⟨C_SF, τ_SF, exec_SF, R_SF, c₀_SF, w_SF, hr₀_SF, B_SF⟩ := hSF_ex n
    obtain ⟨C, τ, exec, R, c₀, w, hr₀, B_R, hCompQ⟩ :=
      dynCompNMC_build_worstCase R_SF R_CS hr₀_SF hr₀_CS B_SF B_CS
    exact ⟨C, τ, exec, R, c₀, w, hr₀, B_R, hwc_query Q_fac hn B_R hCompQ le_rfl⟩
  · -- Regime 2: Amortized `IsPolyLog`
    intro U_MSF hpl M
    obtain ⟨U_CS, U_SF, hCS_pl, hSF_pl, hCS_ex, hSF_ex⟩ := hD2 hpl M
    let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
    let Q_fac : ℕ → ℕ := fun n =>
      2 * U_upd n + 2 * (sparsifierQueryFactor (alg3CompReliability c n) n * (U_SF n + U_CS n + 1) +
        T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
    have hU_pl : IsPolyLog U_upd := (hSF_pl.add hCS_pl).add (isPolyLog_const 12)
    have hQ_pl : IsPolyLog Q_fac :=
      ((isPolyLog_const 2).mul hU_pl).add
        ((isPolyLog_const 2).mul
          (((isPolyLog_sparsifierQueryFactor_comp c).mul
            ((hSF_pl.add hCS_pl).add (isPolyLog_const 1))).add hmc_term_pl))
    refine ⟨U_upd, Q_fac, hU_pl, hQ_pl, fun {n} hn => ?_⟩
    obtain ⟨C_CS, τ_CS, exec_CS, R_CS, c₀_CS, w_CS, Φ_CS, hr₀_CS, hΦ₀_CS, A_CS⟩ := hCS_ex n
    obtain ⟨C_SF, τ_SF, exec_SF, R_SF, c₀_SF, w_SF, Φ_SF, hr₀_SF, hΦ₀_SF, A_SF⟩ := hSF_ex n
    obtain ⟨C, τ, exec, R, c₀, w, Φ, hr₀, hΦ₀, A_R, hCompQ⟩ :=
      dynCompNMC_build_amortized R_SF R_CS hr₀_SF hΦ₀_SF hr₀_CS hΦ₀_CS A_SF A_CS
    refine ⟨C, τ, exec, R, c₀, w, Φ, hr₀, hΦ₀, A_R, fun {G c_cur k} hr hk hkn => ?_⟩
    obtain ⟨μ, hμ⟩ := alg3_master hn hk hc S_mc (fun m hm => hTmc_bd hn hm) R A_R hCompQ hr
    refine ⟨μ, hμ.trans' (PMF.toOuterMeasure_mono μ fun r hr_not hr_good => hr_not.1 ?_)⟩
    refine ⟨hr_good.1, hr_good.2.1, ?_⟩
    have hbd := hr_good.2.2
    simp only [hkn, ↓reduceIte] at hbd
    set B_v := sparsifierQueryFactor (alg3CompReliability c n) n * (U_SF n + U_CS n + 1) +
      T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)
    have h1 : 2 * min G.edges.card (n * k) * U_upd n ≤
        2 * U_upd n * (min G.edges.card (n * k) + n ^ 2 / k) := by
      have : min G.edges.card (n * k) ≤ min G.edges.card (n * k) + n ^ 2 / k := Nat.le_add_right _ _
      nlinarith
    have h2 : 2 * B_v * (n ^ 2 / k) ≤ 2 * B_v * (min G.edges.card (n * k) + n ^ 2 / k) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hQeq : Q_fac n = 2 * U_upd n + 2 * B_v := rfl
    rw [hQeq, add_mul]
    dsimp only [U_upd] at h1 ⊢
    omega
  · -- Regime 3: Worst-case `IsPolyLog`
    intro U_MSF hpl M
    obtain ⟨U_CS, U_SF, hCS_pl, hSF_pl, hCS_ex, hSF_ex⟩ := hD3 hpl M
    let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
    let Q_fac : ℕ → ℕ := fun n =>
      2 * U_upd n + 2 * (sparsifierQueryFactor (alg3CompReliability c n) n * (U_SF n + U_CS n + 1) +
        T_mc_n n * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
    have hU_pl : IsPolyLog U_upd := (hSF_pl.add hCS_pl).add (isPolyLog_const 12)
    have hQ_pl : IsPolyLog Q_fac :=
      ((isPolyLog_const 2).mul hU_pl).add
        ((isPolyLog_const 2).mul
          (((isPolyLog_sparsifierQueryFactor_comp c).mul
            ((hSF_pl.add hCS_pl).add (isPolyLog_const 1))).add hmc_term_pl))
    refine ⟨U_upd, Q_fac, hU_pl, hQ_pl, fun {n} hn => ?_⟩
    obtain ⟨C_CS, τ_CS, exec_CS, R_CS, c₀_CS, w_CS, hr₀_CS, B_CS⟩ := hCS_ex n
    obtain ⟨C_SF, τ_SF, exec_SF, R_SF, c₀_SF, w_SF, hr₀_SF, B_SF⟩ := hSF_ex n
    obtain ⟨C, τ, exec, R, c₀, w, hr₀, B_R, hCompQ⟩ :=
      dynCompNMC_build_worstCase R_SF R_CS hr₀_SF hr₀_CS B_SF B_CS
    exact ⟨C, τ, exec, R, c₀, w, hr₀, B_R, hwc_query Q_fac hn B_R hCompQ le_rfl⟩

/-- **Sharp `n^2 / k` specialization of `theorem_dynamicsubgraphs` (`main.tex:187–198`)**:
Whenever `k ^ 2 ≤ n` (i.e. `k ≤ √n`, covering the paper's `k = Ω(n^{1/8}) .. O(√n)` regime) or
`m * k ≤ n ^ 2`, we have `min m (n * k) + n ^ 2 / k ≤ 2 * (n ^ 2 / k)`, recovering the exact
`Õ(n ^ 2 / k)` / `n^{o(1)} * (n ^ 2 / k)` query time of `theorem:dynamicsubgraphs`. -/
theorem theorem_dynamicsubgraphs_of_sq_le {n m k Q : ℕ} (hk : 1 ≤ k)
    (hregime : k ^ 2 ≤ n ∨ m * k ≤ n ^ 2) :
    Q * (min m (n * k) + n ^ 2 / k) ≤ (2 * Q) * (n ^ 2 / k) := by
  have hmin : min m (n * k) ≤ n ^ 2 / k := by
    rcases hregime with hsq | hmk
    · refine (min_le_right m (n * k)).trans ?_
      rw [Nat.le_div_iff_mul_le hk]
      calc n * k * k = n * k ^ 2 := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n hsq
        _ = n ^ 2 := (sq n).symm
    · exact (min_le_left m (n * k)).trans ((Nat.le_div_iff_mul_le hk).mpr hmk)
  have hsum : min m (n * k) + n ^ 2 / k ≤ 2 * (n ^ 2 / k) := by omega
  calc Q * (min m (n * k) + n ^ 2 / k) ≤ Q * (2 * (n ^ 2 / k)) := Nat.mul_le_mul_left Q hsum
    _ = (2 * Q) * (n ^ 2 / k) := by ring

end DynamicMaxKEdge

/-! ### Unconditional non-vacuity and concrete 8-vertex `K₄ + bridge + K₄` witnesses -/

section Witnesses

/-- Unconditional joint non-vacuity witness for `theorem_computingmaximal`, `corollary_mult`, and
`theorem_dynamicsubgraphs`: all dynamic-tree, dynamic-MSF, and static min-cut hypotheses are
jointly inhabited under standard Lean axioms. -/
theorem maxKEdge_hypotheses_nonempty_witness :
    ∃ (U_Tree U_MSF T_mc : ℕ → ℕ),
      IsPolyLog U_Tree ∧ IsPolyLog U_MSF ∧ IsPolyLog T_mc ∧
      Nonempty (DynamicTreeFamily U_Tree) ∧
      Nonempty (EulerTourFamily U_Tree) ∧
      Nonempty (DynamicMSFWorstCaseFamily U_MSF) ∧
      Nonempty (DynamicMSFAmortizedFamily U_MSF) ∧
      Nonempty (StaticMinCutSolver T_mc) := by
  obtain ⟨hW, hA, hT, hE⟩ := families_nonempty
  exact ⟨fun _ => 1, fun _ => 1, fun _ => 1,
    isPolyLog_const 1, isPolyLog_const 1, isPolyLog_const 1,
    hT, hE, hW, hA, staticMinCutSolver_nonempty⟩

/-- Concrete 8-vertex simple graph `K₄ + bridge + K₄`: two 4-cliques `{0,1,2,3}` and `{4,5,6,7}`
joined by the single bridge `s(3, 4)`. -/
def k4BridgeK4Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
    (4 ≤ u.val ∧ 4 ≤ v.val ∧ u ≠ v) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, hne⟩ | ⟨h1, h2, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, hne.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, hne.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · exact hne rfl
    · omega
    · omega⟩

/-- Adjacency characterization for `k4BridgeK4Graph`. -/
theorem k4BridgeK4Graph_adj_iff (u v : Fin 8) :
    k4BridgeK4Graph.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
      (4 ≤ u.val ∧ 4 ≤ v.val ∧ u ≠ v) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) := by
  unfold k4BridgeK4Graph; rfl

/-- Decidable adjacency instance for `k4BridgeK4Graph`. -/
instance instDecidableRelK4BridgeK4Graph : DecidableRel k4BridgeK4Graph.Adj := fun u v =>
  decidable_of_iff _ (k4BridgeK4Graph_adj_iff u v).symm

/-- Concrete witness: the maximal `3`-edge-connected subgraphs of `k4BridgeK4Graph` are exactly the
two 4-cliques `{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
theorem maximalKEdgePartition_K4_bridge_K4 :
    let L : Finset (Fin 8) := {0, 1, 2, 3}
    let R : Finset (Fin 8) := {4, 5, 6, 7}
    maximalKEdgePartition (adjWeight k4BridgeK4Graph) 3 = {L, R} := by
  intro L R
  have hReq : Finset.univ \ L = R := by decide
  have hcut : crossWeight (adjWeight k4BridgeK4Graph) L (Finset.univ \ L) = 1 := by
    rw [hReq, crossWeight_eq_sum]
    rw [Finset.sum_eq_single (3 : Fin 8)]
    · rw [Finset.sum_eq_single (4 : Fin 8)]
      · exact adjWeight_of_adj ((k4BridgeK4Graph_adj_iff 3 4).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · intro v hvR hv4
        refine adjWeight_of_not_adj fun h => ?_
        rw [k4BridgeK4Graph_adj_iff] at h
        have hv_ge : 4 ≤ v.val := by fin_cases v <;> simp [R] at hvR ⊢
        rcases h with ⟨_, hlt, _⟩ | ⟨h3, _, _⟩ | ⟨_, h4⟩ | ⟨h3, _⟩
        · omega
        · exact absurd h3 (by decide)
        · exact hv4 (Fin.ext h4)
        · exact absurd h3 (by decide)
      · intro h; exact absurd (by decide : (4 : Fin 8) ∈ R) h
    · intro u huL hu3
      refine Finset.sum_eq_zero fun v hvR => adjWeight_of_not_adj fun h => ?_
      rw [k4BridgeK4Graph_adj_iff] at h
      have hu_lt : u.val < 4 := by fin_cases u <;> simp [L] at huL ⊢
      have hv_ge : 4 ≤ v.val := by fin_cases v <;> simp [R] at hvR ⊢
      rcases h with ⟨_, hlt, _⟩ | ⟨hge, _, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
      · omega
      · omega
      · exact hu3 (Fin.ext h3)
      · omega
    · intro h; exact absurd (by decide : (3 : Fin 8) ∈ L) h
  have hcl := isKEdgeClosed_split (isMultigraph_adjWeight k4BridgeK4Graph)
    (isKEdgeClosed_univ (adjWeight k4BridgeK4Graph) 3) (Finset.subset_univ L) (by omega)
  rw [hReq] at hcl
  have hLconn : IsKEdgeConnectedOn (adjWeight k4BridgeK4Graph) 3 L := by
    rw [isKEdgeConnectedOn_iff_crossWeight]
    refine ⟨⟨0, by decide⟩, fun A hAL hAne hAneL => ?_⟩
    have hsum : crossWeight (adjWeight k4BridgeK4Graph) A (L \ A) = A.card * (L \ A).card := by
      rw [crossWeight_eq_sum]
      calc ∑ u ∈ A, ∑ v ∈ L \ A, adjWeight k4BridgeK4Graph u v
          = ∑ _u ∈ A, ∑ _v ∈ L \ A, 1 := Finset.sum_congr rfl fun u hu =>
              Finset.sum_congr rfl fun v hv => adjWeight_of_adj (by
                have huL : u ∈ L := hAL hu
                have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
                have hne : u ≠ v := fun hEq => (Finset.mem_sdiff.mp hv).2 (hEq ▸ hu)
                have hu4 : u.val < 4 := by fin_cases u <;> simp [L] at huL ⊢
                have hv4 : v.val < 4 := by fin_cases v <;> simp [L] at hvL ⊢
                exact Or.inl ⟨hu4, hv4, hne⟩)
        _ = A.card * (L \ A).card := by simp
    have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hL4 : L.card = 4 := by decide
    have hadd : A.card + (L \ A).card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card hAL; omega
    have h2 : 1 ≤ (L \ A).card := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAL, hAneL⟩); omega
    rw [hsum]; nlinarith
  have hRconn : IsKEdgeConnectedOn (adjWeight k4BridgeK4Graph) 3 R := by
    rw [isKEdgeConnectedOn_iff_crossWeight]
    refine ⟨⟨4, by decide⟩, fun A hAR hAne hAneR => ?_⟩
    have hsum : crossWeight (adjWeight k4BridgeK4Graph) A (R \ A) = A.card * (R \ A).card := by
      rw [crossWeight_eq_sum]
      calc ∑ u ∈ A, ∑ v ∈ R \ A, adjWeight k4BridgeK4Graph u v
          = ∑ _u ∈ A, ∑ _v ∈ R \ A, 1 := Finset.sum_congr rfl fun u hu =>
              Finset.sum_congr rfl fun v hv => adjWeight_of_adj (by
                have huR : u ∈ R := hAR hu
                have hvR : v ∈ R := (Finset.mem_sdiff.mp hv).1
                have hne : u ≠ v := fun hEq => (Finset.mem_sdiff.mp hv).2 (hEq ▸ hu)
                have hu4 : 4 ≤ u.val := by fin_cases u <;> simp [R] at huR ⊢
                have hv4 : 4 ≤ v.val := by fin_cases v <;> simp [R] at hvR ⊢
                exact Or.inr (Or.inl ⟨hu4, hv4, hne⟩))
        _ = A.card * (R \ A).card := by simp
    have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hR4 : R.card = 4 := by decide
    have hadd : A.card + (R \ A).card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card hAR; omega
    have h2 : 1 ≤ (R \ A).card := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAR, hAneR⟩); omega
    rw [hsum]; nlinarith
  refine (eq_maximalKEdgePartition_of_cover (W := adjWeight k4BridgeK4Graph) (k := 3) ?_ ?_).symm
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact isMaximalKEdgeConnected_of_closed hcl.1 hLconn
    · rw [Finset.mem_singleton.mp hS']
      exact isMaximalKEdgeConnected_of_closed hcl.2 hRconn
  · decide

end Witnesses

end Papers.arxiv_2509_05157
