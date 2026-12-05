module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.Listing
public import Papers.arxiv_2505_11947.LowlinkLevel
public import Papers.arxiv_2505_11947.Examples

/-!
# Exact and Heuristic Algorithms for Level Minimization (Problem 2, Algorithms 1–2, Theorem 16)

Formalization of Section 6 of `arXiv:2505.11947v1` ("Which Phylogenetic Networks are Level-k
Networks with Additional Arcs? Structure and Algorithms"):

- **Problem 1 & Problem 2**:
  `IsReticulationMinimizationSolution`, `IsLevelMinimizationSolution`.
- **Algorithm 1**: `exactLevelMinimization`, enumerating
  `minimalSupportNetworks N` (`ℬ_N`), computing `level G` for each via `compLevel` in `O(|E(N)|)`
  time, and returning a minimum-level support network `G* ∈ ℬ_N` and `level*(N)`.
- **Theorem 16**: `exactLevelMinimization_spec`, proving correctness for
  Problem 2 together with explicit step bounds `≤ 47 * |ℬ_N| * |E(N)|` and
  `≤ 47 * ψ ^ |E(N)| * |E(N)|` (and `O(ψ^|E(N)| · |E(N)|)`).
- **Algorithm 2**: `heuristicLevelMinimization`, searching over
  `minimumSupportNetworks N` (`𝒞_N`), with `heuristicLevelMinimization_spec` (`O(|𝒞_N| · |E(N)|)`
  step bound), `heuristicLevelMinimization_fig4_suboptimal` (Figure 4 suboptimality), and
  unconditional concrete witnesses `fig4Sparse`, `reticulationMinimization_fig4_witness`,
  `exactLevelMinimization_fig4_witness`, and `heuristicLevelMinimization_fig4_witness`.
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function

/-! ### 1. Problem 1 and Problem 2 Solution Specifications -/

section ProblemSpecs
variable {V : Type*} [Fintype V]

/-- Solution predicate for reticulation minimization: `G` is a support network of `N` with
`reticulationCount G = rStar = baseTier N`. -/
def IsReticulationMinimizationSolution (N : Digraph V) (rStar : ℕ) (G : Digraph V) : Prop :=
  G ∈ supportNetworks N ∧ reticulationCount G = rStar ∧ rStar = baseTier N

lemma isReticulationMinimizationSolution_def (N : Digraph V) (rStar : ℕ) (G : Digraph V) :
    IsReticulationMinimizationSolution N rStar G =
      (G ∈ supportNetworks N ∧ reticulationCount G = rStar ∧ rStar = baseTier N) := by rfl

@[simp, grind =] theorem isReticulationMinimizationSolution_iff {N : Digraph V} {rStar : ℕ}
    {G : Digraph V} :
    IsReticulationMinimizationSolution N rStar G ↔
      G ∈ supportNetworks N ∧ reticulationCount G = rStar ∧ rStar = baseTier N := .rfl

/-- Solution predicate for level minimization: `G` is a support network of `N` with
`level G = kStar = baseLevel N`. -/
def IsLevelMinimizationSolution (N : Digraph V) (kStar : ℕ) (G : Digraph V) : Prop :=
  G ∈ supportNetworks N ∧ level G = kStar ∧ kStar = baseLevel N

lemma isLevelMinimizationSolution_def (N : Digraph V) (kStar : ℕ) (G : Digraph V) :
    IsLevelMinimizationSolution N kStar G =
      (G ∈ supportNetworks N ∧ level G = kStar ∧ kStar = baseLevel N) := by rfl

@[simp, grind =] theorem isLevelMinimizationSolution_iff {N : Digraph V} {kStar : ℕ}
    {G : Digraph V} :
    IsLevelMinimizationSolution N kStar G ↔
      G ∈ supportNetworks N ∧ level G = kStar ∧ kStar = baseLevel N := .rfl

/-- `reticulationMinimization S` produces a valid reticulation-minimization solution for `N`. -/
theorem reticulationMinimization_solves_problem1 [DecidableEq V] {N : Digraph V}
    (S : SparseDigraphAdj N) (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (rStar, G, _) := reticulationMinimization S
    IsReticulationMinimizationSolution N rStar G := by
  classical
  obtain ⟨hmin, hret, hbase, -⟩ := reticulationMinimization_spec S hN
  exact ⟨minimumSupportNetworks_subset_supportNetworks N hmin, hret, hbase⟩

end ProblemSpecs

/-! ### 2. Out-Adjacency List Construction from Arc Lists -/

section ArcListToOutAdj
variable {V : Type*}

private def buildOutNbrsFromArcsAux {n : ℕ} (e : Fin n ≃ V) :
    List (V × V) → Vector (List (Fin n)) n → ℕ → Vector (List (Fin n)) n × ℕ
  | [], acc, steps => (acc, steps)
  | a :: rest, acc, steps =>
    let u := e.symm a.1
    let v := e.symm a.2
    buildOutNbrsFromArcsAux e rest (acc.set u.1 (v :: acc[u.1])) (steps + 1)

private def buildOutNbrsFromArcs {n : ℕ} (e : Fin n ≃ V) (L : List (V × V)) :
    Vector (List (Fin n)) n × ℕ :=
  buildOutNbrsFromArcsAux e L (Vector.replicate n []) n

private lemma buildOutNbrsFromArcsAux_spec {n : ℕ} (e : Fin n ≃ V) :
    ∀ (L : List (V × V)) (acc : Vector (List (Fin n)) n) (steps : ℕ),
      L.Nodup → (∀ u : Fin n, (acc[u]).Nodup) →
      (∀ u v : Fin n, v ∈ acc[u] → (e u, e v) ∉ L) →
      let res := buildOutNbrsFromArcsAux e L acc steps
      (∀ u : Fin n, (res.1[u]).Nodup) ∧
      (∀ u v : Fin n, v ∈ res.1[u] ↔ v ∈ acc[u] ∨ (e u, e v) ∈ L) ∧
      res.2 = steps + L.length
  | [], acc, steps, _, hnd_acc, _ => ⟨hnd_acc, fun _ _ ↦ by simp [buildOutNbrsFromArcsAux], rfl⟩
  | a :: rest, acc, steps, hL, hnd_acc, hdisj => by
    have ha_not : a ∉ rest := (List.nodup_cons.mp hL).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hL).2
    let u₀ := e.symm a.1
    let v₀ := e.symm a.2
    have hv₀_not : v₀ ∉ acc[u₀] := fun hv ↦
      hdisj u₀ v₀ hv (by simp [u₀, v₀])
    let acc₁ := acc.set u₀.1 (v₀ :: acc[u₀.1])
    have hnd₁ : ∀ u : Fin n, (acc₁[u]).Nodup := fun u ↦ by
      by_cases hu : u = u₀
      · subst hu
        change (acc₁[u₀.1]).Nodup
        simp only [acc₁, Vector.getElem_set_self, List.nodup_cons]
        exact ⟨hv₀_not, hnd_acc u₀⟩
      · have hne : u₀.1 ≠ u.1 := fun h ↦ hu (Fin.ext h.symm)
        change (acc₁[u.1]).Nodup
        dsimp only [acc₁]
        rw [Vector.getElem_set_ne _ _ hne]
        exact hnd_acc u
    have hdisj₁ : ∀ u v : Fin n, v ∈ acc₁[u] → (e u, e v) ∉ rest := fun u v hv hmem ↦ by
      by_cases hu : u = u₀
      · subst hu
        change v ∈ acc₁[u₀.1] at hv
        simp only [acc₁, Vector.getElem_set_self, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact ha_not (by simpa [u₀, v₀] using hmem)
        · exact hdisj u₀ v hv' (List.mem_cons_of_mem _ hmem)
      · have hne : u₀.1 ≠ u.1 := fun h ↦ hu (Fin.ext h.symm)
        change v ∈ acc₁[u.1] at hv
        dsimp only [acc₁] at hv
        rw [Vector.getElem_set_ne _ _ hne] at hv
        exact hdisj u v hv (List.mem_cons_of_mem _ hmem)
    obtain ⟨h1, h2, h3⟩ :=
      buildOutNbrsFromArcsAux_spec e rest acc₁ (steps + 1) hrest_nd hnd₁ hdisj₁
    refine ⟨h1, fun u v ↦ ?_, ?_⟩
    · change v ∈ (buildOutNbrsFromArcsAux e rest acc₁ (steps + 1)).1[u] ↔ _
      rw [h2 u v]
      by_cases hu : u = u₀
      · subst hu
        change v ∈ acc₁[u₀.1] ∨ _ ↔ _
        simp only [acc₁, Vector.getElem_set_self, List.mem_cons]
        have heq : (e u₀, e v) = a ↔ v = v₀ := by
          constructor
          · intro h
            simpa [v₀] using congrArg e.symm (congrArg Prod.snd h)
          · intro h; subst h; simp [u₀, v₀]
        tauto
      · have hne : u₀.1 ≠ u.1 := fun h ↦ hu (Fin.ext h.symm)
        change v ∈ acc₁[u.1] ∨ _ ↔ _
        dsimp only [acc₁]
        rw [Vector.getElem_set_ne _ _ hne, List.mem_cons]
        have hnea : (e u, e v) ≠ a := fun h ↦
          hu (by simpa [u₀] using congrArg e.symm (congrArg Prod.fst h))
        tauto
    · change (buildOutNbrsFromArcsAux e rest acc₁ (steps + 1)).2 = _
      rw [h3, List.length_cons]; omega

private lemma buildOutNbrsFromArcs_spec {n : ℕ} (e : Fin n ≃ V) {L : List (V × V)}
    (hL : L.Nodup) :
    let res := buildOutNbrsFromArcs e L
    (∀ u : Fin n, (res.1[u]).Nodup) ∧
    (∀ u v : Fin n, v ∈ res.1[u] ↔ (e u, e v) ∈ L) ∧
    res.2 = n + L.length := by
  have h1 := buildOutNbrsFromArcsAux_spec e L (Vector.replicate n []) n hL
    (fun u ↦ by simp) (fun u v hv ↦ by simp at hv)
  simpa [buildOutNbrsFromArcs] using h1

private def outAdjListOfArcList [DecidableEq V] {n : ℕ} (e : Fin n ≃ V)
    {L : List (V × V)} (hL : L.Nodup) :
    OutAdjList (ofArcSet (L.toFinset : Set (V × V))) e where
  outNbrs := (buildOutNbrsFromArcs e L).1
  nodup := (buildOutNbrsFromArcs_spec e hL).1
  mem_outNbrs_iff u v := by
    rw [(buildOutNbrsFromArcs_spec e hL).2.1 u v, ofArcSet_adj, Finset.mem_coe, List.mem_toFinset]

end ArcListToOutAdj

/-! ### 3. Algorithms 1 and 2, Theorem 16, and Figure 4 Failure -/

section LevelAlgorithms
variable {V : Type*} [Fintype V] [DecidableEq V]

private def minLevelOverArcLists {n : ℕ} (e : Fin n ≃ V) :
    List (List (V × V)) → ℕ × List (V × V) × ℕ
  | [] => (0, [], 0)
  | [L] =>
    let (outNbrs, s1) := buildOutNbrsFromArcs e L
    let (lev, s2) := compLevel outNbrs
    (lev, L, s1 + s2 + 1)
  | L :: L' :: rest =>
    let (outNbrs, s1) := buildOutNbrsFromArcs e L
    let (lev, s2) := compLevel outNbrs
    let (bestLev, bestL, sRest) := minLevelOverArcLists e (L' :: rest)
    if lev ≤ bestLev then (lev, L, s1 + s2 + 1 + sRest)
    else (bestLev, bestL, s1 + s2 + 1 + sRest)

private lemma minLevelOverArcLists_spec {N : Digraph V} {n : ℕ} (e : Fin n ≃ V)
    (hcard_n : n = Fintype.card V) (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∀ Ls : List (List (V × V)), Ls ≠ [] →
      (∀ L ∈ Ls, L.Nodup ∧ (L.toFinset : Set (V × V)) ⊆ N.arcSet ∧
        ofArcSet (L.toFinset : Set (V × V)) ∈ supportNetworks N) →
      let (bestLev, bestL, steps) := minLevelOverArcLists e Ls
      bestL ∈ Ls ∧
      bestLev = level (ofArcSet (bestL.toFinset : Set (V × V))) ∧
      (∀ L ∈ Ls, bestLev ≤ level (ofArcSet (L.toFinset : Set (V × V)))) ∧
      steps ≤ 28 * Ls.length * N.arcCount
  | [], hne, _ => absurd rfl hne
  | [L], _, hLs => by
    obtain ⟨hnd, hsub, hmem⟩ := hLs L (List.mem_singleton_self L)
    let G := ofArcSet (L.toFinset : Set (V × V))
    have hGs : IsSupportNetwork N G := mem_supportNetworks_iff.mp hmem
    let outL : OutAdjList G e := outAdjListOfArcList e hnd
    have hlev : (compLevel (buildOutNbrsFromArcs e L).1).1 = level G :=
      compLevel_eq_level outL hGs.isAcyclic
    have hs1 : (buildOutNbrsFromArcs e L).2 ≤ 3 * N.arcCount := by
      rw [(buildOutNbrsFromArcs_spec e hnd).2.2, hcard_n]
      have hv := hN.card_le_two_mul_arcCount
      have hlen : L.length ≤ N.arcCount := by
        rw [← List.toFinset_card_of_nodup hnd, ← card_arcFinset N]
        exact Finset.card_le_card fun x hx ↦ mem_arcFinset_iff.mpr (hsub hx)
      omega
    have hs2 : (compLevel (buildOutNbrsFromArcs e L).1).2 ≤ 24 * N.arcCount :=
      compLevel_steps_le_of_isSupportNetwork outL hN hGs
    have h1 := hN.one_le_arcCount
    dsimp only [minLevelOverArcLists]
    refine ⟨List.mem_singleton_self L, hlev, fun L' hL' ↦ ?_,
      by simp only [List.length_singleton]; omega⟩
    rw [List.mem_singleton] at hL'; subst hL'; exact hlev.le
  | L :: L' :: rest, _, hLs => by
    obtain ⟨hnd, hsub, hmem⟩ := hLs L List.mem_cons_self
    let G := ofArcSet (L.toFinset : Set (V × V))
    have hGs : IsSupportNetwork N G := mem_supportNetworks_iff.mp hmem
    let outL : OutAdjList G e := outAdjListOfArcList e hnd
    have hlev : (compLevel (buildOutNbrsFromArcs e L).1).1 = level G :=
      compLevel_eq_level outL hGs.isAcyclic
    have hs1 : (buildOutNbrsFromArcs e L).2 ≤ 3 * N.arcCount := by
      rw [(buildOutNbrsFromArcs_spec e hnd).2.2, hcard_n]
      have hv := hN.card_le_two_mul_arcCount
      have hlen : L.length ≤ N.arcCount := by
        rw [← List.toFinset_card_of_nodup hnd, ← card_arcFinset N]
        exact Finset.card_le_card fun x hx ↦ mem_arcFinset_iff.mpr (hsub hx)
      omega
    have hs2 : (compLevel (buildOutNbrsFromArcs e L).1).2 ≤ 24 * N.arcCount :=
      compLevel_steps_le_of_isSupportNetwork outL hN hGs
    have ih := minLevelOverArcLists_spec e hcard_n hN (L' :: rest) (List.cons_ne_nil _ _)
      (fun x hx ↦ hLs x (List.mem_cons_of_mem _ hx))
    set recRes := minLevelOverArcLists e (L' :: rest)
    have h1 := hN.one_le_arcCount
    have hst : (buildOutNbrsFromArcs e L).2 + (compLevel (buildOutNbrsFromArcs e L).1).2 + 1 +
        recRes.2.2 ≤ 28 * (L :: L' :: rest).length * N.arcCount := by
      have hlen : (L :: L' :: rest).length = 1 + (L' :: rest).length := by simp; omega
      have h28 : 28 * (L :: L' :: rest).length * N.arcCount =
          28 * N.arcCount + 28 * (L' :: rest).length * N.arcCount := by
        rw [hlen]; ring
      linarith [ih.2.2.2]
    dsimp only [minLevelOverArcLists]
    split_ifs with hle
    · refine ⟨List.mem_cons_self, hlev, fun x hx ↦ ?_, hst⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hlev.le
      · exact hle.trans (ih.2.2.1 x hxt)
    · refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, fun x hx ↦ ?_, hst⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact (hlev ▸ Nat.le_of_not_ge hle)
      · exact ih.2.2.1 x hxt

private def evalFamilyMinLevel {N : Digraph V} (fam : SupportFamily) (S : SparseDigraphAdj N) :
    ℕ × Digraph V × ℕ :=
  let (arcLists, sEnum) := enumSupportArcLists fam S
  let (bestLev, bestL, sEval) := minLevelOverArcLists S.vertEquiv arcLists
  (bestLev, ofArcSet (bestL.toFinset : Set (V × V)), sEnum + sEval)

private lemma evalFamilyMinLevel_spec {N : Digraph V} (fam : SupportFamily)
    (S : SparseDigraphAdj N) (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (kStar, GStar, steps) := evalFamilyMinLevel fam S
    GStar ∈ supportFamilyFinset fam N ∧
    level GStar = kStar ∧
    (∀ G ∈ supportFamilyFinset fam N, kStar ≤ level G) ∧
    steps ≤ 47 * (supportFamilyFinset fam N).card * N.arcCount := by
  obtain ⟨hsound, _, hsurj, hlen_eq, hcard_pos, hs_enum⟩ := enumSupportArcLists_spec fam S hN
  set arcLists := (enumSupportArcLists fam S).1
  have hne : arcLists ≠ [] := List.ne_nil_of_length_pos (hlen_eq ▸ hcard_pos)
  have hsub_sup : ∀ L ∈ arcLists, L.Nodup ∧ (L.toFinset : Set (V × V)) ⊆ N.arcSet ∧
      ofArcSet (L.toFinset : Set (V × V)) ∈ supportNetworks N := fun L hL ↦ by
    obtain ⟨h1, h2, h3⟩ := hsound L hL
    refine ⟨h1, h2, ?_⟩
    cases fam <;> simp only [supportFamilyFinset_all, supportFamilyFinset_minimal,
      supportFamilyFinset_minimum] at h3
    · exact h3
    · exact minimalSupportNetworks_subset_supportNetworks N h3
    · exact minimumSupportNetworks_subset_supportNetworks N h3
  have hmin :=
    minLevelOverArcLists_spec S.vertEquiv S.card_eq_numVerts.symm hN arcLists hne hsub_sup
  obtain ⟨hbest_mem, hbest_lev, hbest_le, hs_eval⟩ := hmin
  refine ⟨(hsound _ hbest_mem).2.2, hbest_lev.symm, fun G hG ↦ ?_, ?_⟩
  · obtain ⟨L, hL, rfl⟩ := (hsurj G).mp hG
    exact hbest_le L hL
  · change (enumSupportArcLists fam S).2 + (minLevelOverArcLists S.vertEquiv arcLists).2.2 ≤
        47 * (supportFamilyFinset fam N).card * N.arcCount
    rw [hlen_eq] at hs_eval
    linarith

/-- Exact method for solving level minimization, exhaustively searching
`ℬ_N = minimalSupportNetworks N` and evaluating `level G` for each `G ∈ ℬ_N` in `O(|E(N)|)` time
via `compLevel`. Returns `(baseLevel N, G*, steps)`. -/
def exactLevelMinimization {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × Digraph V × ℕ :=
  evalFamilyMinLevel .minimal S

/-- `exactLevelMinimization S` returns a correct solution to level minimization
(`G* ∈ ℬ_N`, `level G* = k* = baseLevel N`) in `O(|ℬ_N| · |E(N)|)` steps
(`≤ 47 * |ℬ_N| * |E(N)|`), hence in `O(ψ^|E(N)| · |E(N)|)` steps
(`≤ 47 * ψ^|E(N)| * |E(N)|`). -/
theorem exactLevelMinimization_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (kStar, GStar, steps) := exactLevelMinimization S
    GStar ∈ minimalSupportNetworks N ∧
    IsLevelMinimizationSolution N kStar GStar ∧
    steps ≤ 47 * (minimalSupportNetworks N).card * N.arcCount ∧
    (steps : ℝ) ≤ 47 * Real.plasticNumber ^ N.arcCount * N.arcCount := by
  obtain ⟨hmem, hlev, hmin_le, hsteps⟩ := evalFamilyMinLevel_spec .minimal S hN
  simp only [supportFamilyFinset_minimal] at hmem hmin_le hsteps
  obtain ⟨Gopt, hGopt_mem, hGopt_lev⟩ := exists_mem_minimalSupportNetworks_level_eq_baseLevel hN
  have hle_opt : (exactLevelMinimization S).1 ≤ baseLevel N := hGopt_lev ▸ hmin_le Gopt hGopt_mem
  have hge_opt : baseLevel N ≤ (exactLevelMinimization S).1 :=
    hlev ▸ baseLevel_le_level_of_isSupportNetwork
      (mem_supportNetworks_iff.mp (minimalSupportNetworks_subset_supportNetworks N hmem))
  have hbase : (exactLevelMinimization S).1 = baseLevel N := le_antisymm hle_opt hge_opt
  have hpsi : ((exactLevelMinimization S).2.2 : ℝ) ≤
      47 * Real.plasticNumber ^ N.arcCount * N.arcCount := by
    have hc : ((exactLevelMinimization S).2.2 : ℝ) ≤
        47 * ((minimalSupportNetworks N).card : ℝ) * (N.arcCount : ℝ) := by
      exact_mod_cast hsteps
    have hcard := hN.card_minimalSupportNetworks_le_plasticNumber_pow
    have harc : (0 : ℝ) ≤ N.arcCount := Nat.cast_nonneg _
    nlinarith
  exact ⟨hmem, ⟨minimalSupportNetworks_subset_supportNetworks N hmem, hlev, hbase⟩, hsteps, hpsi⟩

/-- Heuristic method for level minimization searching over `𝒞_N = minimumSupportNetworks N` instead
of `ℬ_N`. -/
def heuristicLevelMinimization {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × Digraph V × ℕ :=
  evalFamilyMinLevel .minimum S

/-- Correctness of search over `𝒞_N` and `O(|𝒞_N| · |E(N)|)` step-count bound for
`heuristicLevelMinimization`. -/
theorem heuristicLevelMinimization_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (kStar, GStar, steps) := heuristicLevelMinimization S
    GStar ∈ minimumSupportNetworks N ∧
    GStar ∈ supportNetworks N ∧
    level GStar = kStar ∧
    baseLevel N ≤ kStar ∧
    (∀ G ∈ minimumSupportNetworks N, kStar ≤ level G) ∧
    steps ≤ 47 * (minimumSupportNetworks N).card * N.arcCount := by
  obtain ⟨hmem, hlev, hmin_le, hsteps⟩ := evalFamilyMinLevel_spec .minimum S hN
  simp only [supportFamilyFinset_minimum] at hmem hmin_le hsteps
  have hsup := minimumSupportNetworks_subset_supportNetworks N hmem
  exact ⟨hmem, hsup, hlev, hlev ▸ baseLevel_le_level_of_isSupportNetwork
    (mem_supportNetworks_iff.mp hsup), hmin_le, hsteps⟩

/-- For any sparse adjacency representation `S` of `fig4Network`, `heuristicLevelMinimization`
outputs a level-`2` support network even though `baseLevel fig4Network = 1` (achieved by
`exactLevelMinimization`). -/
theorem heuristicLevelMinimization_fig4_suboptimal (S : SparseDigraphAdj fig4Network) :
    (heuristicLevelMinimization S).1 = 2 ∧
    (heuristicLevelMinimization S).1 ≠ baseLevel fig4Network ∧
    baseLevel fig4Network = 1 := by
  have hspec := heuristicLevelMinimization_spec S fig4Network_isNetwork
  have h2 := (fig4Network_forall_minimumSupportNetworks _ hspec.1).2
  have hlev_eq : (heuristicLevelMinimization S).1 = 2 := hspec.2.2.1.symm.trans h2
  refine ⟨hlev_eq, ?_, fig4Network_baseLevel⟩
  rw [hlev_eq, fig4Network_baseLevel]; decide

/-- Concrete sparse adjacency-list representation of `fig4Network`. -/
def fig4Sparse : SparseDigraphAdj fig4Network where
  numVerts := 21
  vertEquiv := Equiv.refl (Fin 21)
  outNbrs := fig4OutNbrs
  outNbrs_nodup := fig4OutNbrs_nodup
  mem_outNbrs_iff := mem_fig4OutNbrs_iff

/-- Unconditional concrete witness that `reticulationMinimization fig4Sparse` solves reticulation
minimization on `fig4Network`. -/
theorem reticulationMinimization_fig4_witness :
    IsReticulationMinimizationSolution fig4Network
      (reticulationMinimization fig4Sparse).1
      (reticulationMinimization fig4Sparse).2.1 :=
  reticulationMinimization_solves_problem1 fig4Sparse fig4Network_isNetwork

/-- Unconditional concrete witness that `exactLevelMinimization fig4Sparse` solves level
minimization on `fig4Network` with `k* = baseLevel fig4Network = 1`. -/
theorem exactLevelMinimization_fig4_witness :
    (exactLevelMinimization fig4Sparse).2.1 ∈ minimalSupportNetworks fig4Network ∧
    IsLevelMinimizationSolution fig4Network (exactLevelMinimization fig4Sparse).1
      (exactLevelMinimization fig4Sparse).2.1 ∧
    (exactLevelMinimization fig4Sparse).1 = 1 ∧
    (exactLevelMinimization fig4Sparse).2.2 ≤
      47 * (minimalSupportNetworks fig4Network).card * fig4Network.arcCount ∧
    ((exactLevelMinimization fig4Sparse).2.2 : ℝ) ≤
      47 * Real.plasticNumber ^ fig4Network.arcCount * fig4Network.arcCount := by
  obtain ⟨hmem, hsol, hsteps, hpsi⟩ :=
    exactLevelMinimization_spec fig4Sparse fig4Network_isNetwork
  exact ⟨hmem, hsol, hsol.2.2.trans fig4Network_baseLevel, hsteps, hpsi⟩

/-- Unconditional concrete witness that `heuristicLevelMinimization fig4Sparse` returns level `2`,
strictly exceeding `baseLevel fig4Network = 1`. -/
theorem heuristicLevelMinimization_fig4_witness :
    (heuristicLevelMinimization fig4Sparse).1 = 2 ∧
    (heuristicLevelMinimization fig4Sparse).1 ≠ baseLevel fig4Network ∧
    baseLevel fig4Network = 1 :=
  heuristicLevelMinimization_fig4_suboptimal fig4Sparse

end LevelAlgorithms

end Papers.arxiv_2505_11947
