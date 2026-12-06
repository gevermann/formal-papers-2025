module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Fankang He,
   Anders Yeo, "Note on Long Directed Cycles in Eulerian Digraphs", arXiv:2510.26426,
   https://arxiv.org/abs/2510.26426. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26426.FinalOutBranching

/-!
# Long Directed Cycles in Eulerian Digraphs

This module completes the formalization of Jiangdong Ai, Gregory Gutin, Fankang He, and Anders
Yeo, *Note on Long Directed Cycles in Eulerian Digraphs*, `arXiv:2510.26426`
(`main.tex`), in Lean with standard axioms, proving the main lower
bound on directed cycle length in finite loopless Eulerian digraphs:

1. **Back-arc bound**: `Papers.arxiv_2510_26426.backArcCount_le_card_mul_sub_one` bounds the
   number of back arcs of any out-branching `(F, r)` by `Fintype.card V * (t - 1)` when every
   directed cycle has length at most `t`, via ancestor-level injection into `Finset.Ico`.
2. **Claim 1 (prefix in-cut and forward-arc bounds)**:
   `Papers.arxiv_2510_26426.claim1_inCutArcCount_levelPrefix_le` specializes the window bound to
   final out-branchings on digraphs of circumference at most `t`, and
   `Papers.arxiv_2510_26426.claim1_forwardArcCount_le` deduces
   `2 * forwardArcCount D F r ≤ Fintype.card V * t * (t + 1)` and
   `(forwardArcCount D F r : ℝ) ≤ |V| * t * (t + 1) / 2`.
3. **Longest cycle attainment and main theorem**:
   `Papers.arxiv_2510_26426.exists_longest_isDirectedCycle` establishes attainment of the
   maximum directed cycle length on nontrivial finite Eulerian digraphs;
   `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge` and
   `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge_of_isEulerian` prove the existence of
   a directed cycle of length at least `Real.sqrt (2 * d) - 3 / 2`; and
   `Papers.arxiv_2510_26426.exists_isCycle_length_ge` provides the `TauCeti.ArrowWalk.IsCycle`
   counterpart.
4. **Concrete witnesses**: `Papers.arxiv_2510_26426.loopless_top_fin_four_main_witness` on
   `(⊤ : Digraph (Fin 4)).loopless` (`n = 4`, `d = 3`, `4`-cycle `[0, 1, 2, 3]`) and
   `Papers.arxiv_2510_26426.cycleFinThree_main_witness` on `Digraph.cycleFinThree` (`n = 3`,
   `d = 1`, `3`-cycle).

## Main declarations

- `Papers.arxiv_2510_26426.backArcCount_le_card_mul_sub_one`
- `Papers.arxiv_2510_26426.claim1_inCutArcCount_levelPrefix_le`
- `Papers.arxiv_2510_26426.claim1_forwardArcCount_le`
- `Papers.arxiv_2510_26426.exists_longest_isDirectedCycle`
- `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge`
- `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge_of_isEulerian`
- `Papers.arxiv_2510_26426.exists_isCycle_length_ge`
- `Papers.arxiv_2510_26426.loopless_top_fin_four_main_witness`
- `Papers.arxiv_2510_26426.cycleFinThree_main_witness`
- `Papers.arxiv_2510_26426.loopless_top_fin_two_literal_length_counterexample`
- `Papers.arxiv_2510_26426.bollobasScott_literal_length_counterexample`
- `Papers.arxiv_2510_26426.subsingleton_loopless_no_directedCycle`
- `Papers.arxiv_2510_26426.bot_fin_one_literal_main_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2510.26426`):
  - Proof of Theorem 1.4, back-arc bound (lines 272–273):
    `Papers.arxiv_2510_26426.backArcCount_le_card_mul_sub_one`.
  - Proof of Theorem 1.4, Claim 1 (Claim 2.3, lines 275–288):
    `Papers.arxiv_2510_26426.claim1_inCutArcCount_levelPrefix_le`,
    `Papers.arxiv_2510_26426.claim1_forwardArcCount_le`.
  - Theorem 1.4 and concluding estimate (lines 228–230, 271–295):
    `Papers.arxiv_2510_26426.exists_longest_isDirectedCycle`,
    `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge`,
    `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge_of_isEulerian`,
    `Papers.arxiv_2510_26426.exists_isCycle_length_ge`.

## Formalization Notes

- `main.tex:200–202` (`arXiv:2510.26426`, Sec. 1, Conjecture 1.1): literally states `length at
  least c · w(G) / n` instead of total arc weight (`directedCycleArcWeight C w`), which fails for
  every `c > 0` (`loopless_top_fin_two_literal_length_counterexample` and
  `bollobasScott_literal_length_counterexample`). Repaired as
  `Digraph.BollobasScottWeightedCycleConjecture` in
  `PaperLib.Combinatorics.Digraph.EulerianCycle`; see `README.md#formalization-notes`.
- `main.tex:228–230` (`arXiv:2510.26426`, Sec. 1, Theorem 1.4): states the directed-cycle lower
  bound for any `n`-vertex Eulerian digraph without explicitly writing `n ≥ 2`. Since a loopless
  digraph on `n ≤ 1` vertices has `0` arcs (`d = 0`) and no directed cycles
  (`subsingleton_loopless_no_directedCycle` and `bot_fin_one_literal_main_counterexample`),
  `exists_longest_isDirectedCycle`, `exists_isDirectedCycle_length_ge_of_isEulerian`,
  `exists_isDirectedCycle_length_ge`, and `exists_isCycle_length_ge` make `[Nontrivial V]`
  (`n ≥ 2`) explicit; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_26426

open Finset Function Relation Digraph PaperLib.Digraph

section BackArcAndClaimOne
variable {V : Type*} [Fintype V]

/-- In a finite digraph `D` whose directed cycles all have length at most `t`, the number of back
arcs of any out-branching `F` rooted at `r` is at most `Fintype.card V * (t - 1)`. -/
theorem backArcCount_le_card_mul_sub_one {D F : Digraph V} {r : V} {t : ℕ}
    (hF : D.IsOutBranchingAt F r) (ht : ∀ C : List V, D.IsDirectedCycle C → C.length ≤ t) :
    backArcCount D F r ≤ Fintype.card V * (t - 1) := by
  classical
  rw [backArcCount_eq_sum hF]
  have hfib : ∀ u : V, {v : V | D.Adj u v ∧ F.IsBackArc u v}.ncard ≤ t - 1 := by
    intro u
    let S : Finset V := Finset.univ.filter fun v ↦ D.Adj u v ∧ F.IsBackArc u v
    have hncard : {v : V | D.Adj u v ∧ F.IsBackArc u v}.ncard = S.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [S]
    have hmaps : Set.MapsTo (F.outBranchingLevel r) (S : Set V)
        (Finset.Ico (F.outBranchingLevel r u + 1 - t) (F.outBranchingLevel r u) : Set ℕ) := by
      intro v hv
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨huv, hback⟩ := hv
      obtain ⟨C, hC, -, -, hClen, -⟩ := hF.isDirectedCycle_of_isBackArc huv hback
      have hCt : C.length ≤ t := ht C hC
      have hlt : F.outBranchingLevel r v < F.outBranchingLevel r u :=
        (hF.isBackArc_iff_reflTransGen_and_level_lt.mp hback).2
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    have hinj : Set.InjOn (F.outBranchingLevel r) (S : Set V) := by
      intro v₁ hv₁ v₂ hv₂ hlvl
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hF.eq_of_reflTransGen_and_outBranchingLevel_eq
        hv₁.2.reflTransGen hv₂.2.reflTransGen hlvl
    have hle : S.card ≤ (Finset.Ico (F.outBranchingLevel r u + 1 - t)
        (F.outBranchingLevel r u)).card :=
      Finset.card_le_card_of_injOn (F.outBranchingLevel r) hmaps hinj
    rw [Nat.card_Ico] at hle
    omega
  calc
    ∑ u : V, {v : V | D.Adj u v ∧ F.IsBackArc u v}.ncard
        ≤ ∑ _u : V, (t - 1) := Finset.sum_le_sum fun u _ ↦ hfib u
    _ = Fintype.card V * (t - 1) := by simp

/-- On a finite digraph `D` whose directed cycles all have length at most `t`, the number of
incoming cut arcs entering the `i`-th cumulative level prefix `levelPrefixFinset F r i` of a final
out-branching `(F, r)` is at most
`∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card`. -/
theorem claim1_inCutArcCount_levelPrefix_le {D F : Digraph V} {r : V} {t : ℕ}
    (hF : D.IsFinalOutBranchingAt F r)
    (ht : ∀ C : List V, D.IsDirectedCycle C → C.length ≤ t) (i : ℕ) :
    D.inCutArcCount (levelPrefixFinset F r i) ≤
      ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card := by
  refine inCutArcCount_levelPrefix_le_of_window hF fun x y hxy hx hy ↦ ?_
  have hback : F.IsBackArc x y :=
    isFinalOutBranchingAt_upper_to_lower_isBackArc hF hxy (by omega)
  obtain ⟨C, hC, -, -, hClen, -⟩ := hF.isOutBranchingAt.isDirectedCycle_of_isBackArc hxy hback
  have hCt : C.length ≤ t := ht C hC
  omega

/-- On a finite Eulerian digraph `D` whose directed cycles all have length at most `t`, the
number of forward arcs with respect to any final out-branching `(F, r)` satisfies
`2 * forwardArcCount D F r ≤ Fintype.card V * t * (t + 1)` and
`(forwardArcCount D F r : ℝ) ≤ (Fintype.card V : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / 2`. -/
theorem claim1_forwardArcCount_le {D F : Digraph V} {r : V} {t : ℕ}
    (hEul : IsEulerian D) (hF : D.IsFinalOutBranchingAt F r)
    (ht : ∀ C : List V, D.IsDirectedCycle C → C.length ≤ t) :
    2 * forwardArcCount D F r ≤ Fintype.card V * t * (t + 1) ∧
      (forwardArcCount D F r : ℝ) ≤ (Fintype.card V : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / 2 :=
  forwardArcCount_le_card_mul_tri_of_cut_bound hEul hF
    fun i _ ↦ claim1_inCutArcCount_levelPrefix_le hF ht i

end BackArcAndClaimOne

section MainTheorem
variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Every finite Eulerian digraph on at least two vertices contains a directed cycle of maximum
length. -/
theorem exists_longest_isDirectedCycle {D : Digraph V} (hEul : IsEulerian D) :
    ∃ C : List V, D.IsDirectedCycle C ∧
      ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length := by
  let S : Set ℕ := {k : ℕ | ∃ C : List V, D.IsDirectedCycle C ∧ C.length = k}
  have hne : S.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := hEul.exists_isDirectedCycle_of_nontrivial
    exact ⟨C₀.length, C₀, hC₀, rfl⟩
  have hbdd : BddAbove S :=
    ⟨Fintype.card V, fun _ ⟨C', hC', hlen⟩ ↦ hlen ▸ hC'.nodup.length_le_card⟩
  obtain ⟨C, hC, hmax⟩ := Nat.sSup_mem hne hbdd
  refine ⟨C, hC, fun C' hC' ↦ ?_⟩
  have hle : C'.length ≤ sSup S := le_csSup hbdd ⟨C', hC', rfl⟩
  omega

/-- Every finite loopless Eulerian digraph on `n ≥ 2` vertices with average out-degree `d` contains
a directed cycle of length at least `Real.sqrt (2 * d) - 3 / 2`. -/
theorem exists_isDirectedCycle_length_ge_of_isEulerian {D : Digraph V}
    (hloop : D.IsLoopless) (hEul : IsEulerian D) {n : ℕ} (hn : Fintype.card V = n)
    {d : ℝ} (hd : avgOutDegree D = d) :
    ∃ C : List V, D.IsDirectedCycle C ∧ Real.sqrt (2 * d) - 3 / 2 ≤ (C.length : ℝ) := by
  obtain ⟨C, hC, hmax⟩ := exists_longest_isDirectedCycle hEul
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  obtain ⟨F, hF⟩ := hEul.isStronglyConnected.exists_isFinalOutBranchingAt hloop r
  have harc : D.arcCount = forwardArcCount D F r + backArcCount D F r :=
    arcCount_eq_forwardArcCount_add_backArcCount hF
  have hfwd : 2 * forwardArcCount D F r ≤ n * C.length * (C.length + 1) := by
    simpa [hn] using (claim1_forwardArcCount_le hEul hF hmax).1
  have hback : backArcCount D F r ≤ n * (C.length - 1) := by
    simpa [hn] using backArcCount_le_card_mul_sub_one hF.isOutBranchingAt hmax
  have hsub_le : C.length * (C.length + 1) + 2 * (C.length - 1) ≤
      C.length ^ 2 + 3 * C.length := by
    have h1 : C.length - 1 ≤ C.length := Nat.sub_le C.length 1
    nlinarith
  have hnat : 2 * D.arcCount ≤ n * (C.length ^ 2 + 3 * C.length) := by
    calc
      2 * D.arcCount = 2 * forwardArcCount D F r + 2 * backArcCount D F r := by omega
      _ ≤ n * C.length * (C.length + 1) + 2 * (n * (C.length - 1)) := by omega
      _ = n * (C.length * (C.length + 1) + 2 * (C.length - 1)) := by ring
      _ ≤ n * (C.length ^ 2 + 3 * C.length) := Nat.mul_le_mul_left n hsub_le
  have hnd : (n : ℝ) * d = (D.arcCount : ℝ) := by
    rw [← hn, ← hd]
    exact card_mul_avgOutDegree D
  have hreal : 2 * (n : ℝ) * d ≤ (n : ℝ) * ((C.length : ℝ) ^ 2 + 3 * (C.length : ℝ)) := by
    have hcast : (2 * D.arcCount : ℝ) ≤ (n : ℝ) * ((C.length : ℝ) ^ 2 + 3 * (C.length : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hn_pos : 0 < n := hn ▸ Fintype.card_pos
  exact ⟨C, hC, real_sqrt_two_mul_sub_three_halves_le hn_pos hreal⟩

/-- Every finite loopless Eulerian digraph on at least two vertices contains a directed cycle of
length at least `Real.sqrt (2 * avgOutDegree D) - 3 / 2`. -/
theorem exists_isDirectedCycle_length_ge {D : Digraph V} (hloop : D.IsLoopless)
    (hEul : IsEulerian D) :
    ∃ C : List V, D.IsDirectedCycle C ∧
      Real.sqrt (2 * avgOutDegree D) - 3 / 2 ≤ (C.length : ℝ) :=
  exists_isDirectedCycle_length_ge_of_isEulerian hloop hEul rfl rfl

/-- Closed `TauCeti.ArrowWalk.IsCycle` counterpart of the cycle length lower bound for finite
loopless Eulerian digraphs on at least two vertices. -/
theorem exists_isCycle_length_ge {D : Digraph V} (hloop : D.IsLoopless)
    (hEul : IsEulerian D) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ Real.sqrt (2 * avgOutDegree D) - 3 / 2 ≤ (c.length : ℝ) := by
  obtain ⟨C, hC, hlen⟩ := exists_isDirectedCycle_length_ge hloop hEul
  let v : V := C.head hC.ne_nil
  let u : V := C.getLast hC.ne_nil
  let p : TauCeti.ArrowWalk D.AdjHom v u :=
    (arrowWalkEquiv D v u).symm
      ⟨C, hC.isChain, List.head?_eq_some_head hC.ne_nil, List.getLast?_eq_some_getLast hC.ne_nil⟩
  have hp_vert : p.vertices = C := vertices_arrowWalkEquiv_symm_apply _
  have hp_path : p.IsPath := (TauCeti.ArrowWalk.isPath_def p).mpr (hp_vert ▸ hC.nodup)
  let c : TauCeti.ArrowWalk D.AdjHom v v := p.cons ⟨hC.adj_getLast_head⟩
  have hc : c.IsCycle := hp_path.isCycle_cons ⟨hC.adj_getLast_head⟩
  have hplen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v u p
  have hclen : c.length = C.length := by
    rw [hp_vert] at hplen
    exact hplen.symm
  exact ⟨v, c, hc, hclen ▸ hlen⟩

end MainTheorem

section Witnesses

/-- Concrete intended-domain witness on `Fin 4`: the loopless complete digraph
`(⊤ : Digraph (Fin 4)).loopless` is loopless and Eulerian on `4` vertices with average out-degree
`3`, admits the directed `4`-cycle `[0, 1, 2, 3]`, and satisfies
`Real.sqrt (2 * 3) - 3 / 2 ≤ 4`. -/
theorem loopless_top_fin_four_main_witness :
    (⊤ : Digraph (Fin 4)).loopless.IsLoopless ∧
      IsEulerian (⊤ : Digraph (Fin 4)).loopless ∧
      Fintype.card (Fin 4) = 4 ∧
      avgOutDegree (⊤ : Digraph (Fin 4)).loopless = 3 ∧
      (⊤ : Digraph (Fin 4)).loopless.IsDirectedCycle ([0, 1, 2, 3] : List (Fin 4)) ∧
      Real.sqrt (2 * 3) - 3 / 2 ≤ (4 : ℝ) ∧
      ∃ C : List (Fin 4), (⊤ : Digraph (Fin 4)).loopless.IsDirectedCycle C ∧
        Real.sqrt (2 * 3) - 3 / 2 ≤ (C.length : ℝ) := by
  let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
  have hloop : D.IsLoopless := isLoopless_loopless ⊤
  have hEul : IsEulerian D := isEulerian_loopless_top
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hout : ∀ v : Fin 4, D.outDegree v = 3 := fun v ↦ by
    rw [outDegree_def]
    have hcoe : D.outNeighborSet v = ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)) := by
      ext w
      simp [D, loopless_adj, ne_comm]
    rw [hcoe, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have havg : avgOutDegree D = 3 := by
    rw [avgOutDegree_def, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hout, nsmul_eq_mul]
    norm_num
  have hcyc : D.IsDirectedCycle ([0, 1, 2, 3] : List (Fin 4)) := by
    refine isDirectedCycle_iff.mpr ⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩
    · simp [D, loopless_adj, List.isChain_cons_cons]
    · simp [D, loopless_adj]
  have hbound : Real.sqrt (2 * 3) - 3 / 2 ≤ (4 : ℝ) := by
    have hsq : 2 * (3 : ℝ) ≤ (4 + 3 / 2 : ℝ) ^ 2 := by norm_num
    have hsqrt : Real.sqrt (2 * 3) ≤ 4 + 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    linarith
  have hmain : ∃ C : List (Fin 4), D.IsDirectedCycle C ∧
      Real.sqrt (2 * 3) - 3 / 2 ≤ (C.length : ℝ) :=
    exists_isDirectedCycle_length_ge_of_isEulerian hloop hEul hcard havg
  exact ⟨hloop, hEul, hcard, havg, hcyc, hbound, hmain⟩

/-- Concrete witness on `Fin 3`: `cycleFinThree` is loopless and Eulerian with average out-degree
`1`, satisfies `backArcCount ≤ 3 * (3 - 1)` and `2 * forwardArcCount ≤ 3 * 3 * 4` relative to its
final out-branching `orientedPath 3` rooted at `0`, and satisfies
`Real.sqrt (2 * 1) - 3 / 2 ≤ 3`. -/
theorem cycleFinThree_main_witness :
    cycleFinThree.IsLoopless ∧
      IsEulerian cycleFinThree ∧
      avgOutDegree cycleFinThree = 1 ∧
      backArcCount cycleFinThree (orientedPath 3) 0 ≤ 3 * (3 - 1) ∧
      2 * forwardArcCount cycleFinThree (orientedPath 3) 0 ≤ 3 * 3 * 4 ∧
      Real.sqrt (2 * 1) - 3 / 2 ≤ (3 : ℝ) := by
  obtain ⟨hloop, hEul, hfinal, -, -⟩ := cycleFinThree_finalOutBranching_witness
  have hlen : ∀ C : List (Fin 3), cycleFinThree.IsDirectedCycle C → C.length ≤ 3 :=
    fun C hC ↦ by simpa using hC.nodup.length_le_card
  have hback : backArcCount cycleFinThree (orientedPath 3) 0 ≤ 3 * (3 - 1) := by
    simpa using backArcCount_le_card_mul_sub_one hfinal.isOutBranchingAt hlen
  have hfwd : 2 * forwardArcCount cycleFinThree (orientedPath 3) 0 ≤ 3 * 3 * 4 := by
    simpa using (claim1_forwardArcCount_le hEul hfinal hlen).1
  have hbound : Real.sqrt (2 * 1) - 3 / 2 ≤ (3 : ℝ) := by
    have hsq : 2 * (1 : ℝ) ≤ (3 + 3 / 2 : ℝ) ^ 2 := by norm_num
    have hsqrt : Real.sqrt (2 * 1) ≤ 3 + 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    linarith
  exact ⟨hloop, hEul, avgOutDegree_cycleFinThree, hback, hfwd, hbound⟩

/-- Concrete witness on `(⊤ : Digraph (Fin 2)).loopless` disproving the literal `C.length`
wording of Conjecture 1.1 (`main.tex:200–202`): for every `c > 0`,
taking `w _ _ := 3 / c` satisfies all standing hypotheses while giving `c * w(D) / 2 = 3`, whereas
every directed cycle `C` in `D` has `C.length ≤ 2`. -/
theorem loopless_top_fin_two_literal_length_counterexample {c : ℝ} (hc : 0 < c) :
    let D : Digraph (Fin 2) := (⊤ : Digraph (Fin 2)).loopless
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3 / c
    D.IsLoopless ∧ IsEulerian D ∧ (∀ u v, 0 ≤ w u v) ∧
      (∀ C : List (Fin 2), D.IsDirectedCycle C →
        (C.length : ℝ) <
          c * (∑ u : Fin 2, ∑ v : Fin 2, @ite ℝ (D.Adj u v) (Classical.dec _) (w u v) 0) /
            (2 : ℝ)) := by
  classical
  dsimp only
  let D : Digraph (Fin 2) := (⊤ : Digraph (Fin 2)).loopless
  refine ⟨isLoopless_loopless ⊤, isEulerian_loopless_top, fun _ _ ↦ by positivity, fun C hC ↦ ?_⟩
  have hlen : C.length ≤ 2 := by simpa using hC.nodup.length_le_card
  have hsum : (∑ u : Fin 2, ∑ v : Fin 2,
      @ite ℝ (D.Adj u v) (Classical.dec _) (3 / c) 0) = 2 * (3 / c) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, D, loopless_adj, top_adj, true_and, ne_eq, not_true_eq_false,
      ↓reduceIte, h01, h10, not_false_eq_true]
    ring
  have hbound : c * (∑ u : Fin 2, ∑ v : Fin 2,
      @ite ℝ (D.Adj u v) (Classical.dec _) (3 / c) 0) / (2 : ℝ) = 3 := by
    rw [hsum]
    have hcne : c ≠ 0 := hc.ne'
    field_simp
  rw [hbound]
  have hlenR : (C.length : ℝ) ≤ 2 := by exact_mod_cast hlen
  linarith

/-- Disproof of the literal `C.length` formulation of Conjecture 1.1 in
`main.tex:200–202`: no universal `c > 0` guarantees a directed cycle
`C` with `C.length ≥ c * w(D) / n` over all finite loopless Eulerian digraphs `D` and nonnegative
weights `w`. -/
theorem bollobasScott_literal_length_counterexample :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (D : Digraph (Fin n)), D.IsLoopless → IsEulerian D →
        ∀ w : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ w u v) →
          ∃ C : List (Fin n), D.IsDirectedCycle C ∧
            c * (∑ u : Fin n, ∑ v : Fin n, @ite ℝ (D.Adj u v) (Classical.dec _) (w u v) 0) /
              (n : ℝ) ≤ (C.length : ℝ)) := by
  rintro ⟨c, hc, hcon⟩
  obtain ⟨hloop, hEul, hw, hlt⟩ := loopless_top_fin_two_literal_length_counterexample hc
  obtain ⟨C, hC, hge⟩ := hcon 2 le_rfl _ hloop hEul (fun _ _ ↦ 3 / c) hw
  exact not_lt_of_ge hge (hlt C hC)

/-- Any loopless digraph on a subsingleton vertex type (`Fintype.card V ≤ 1`) is Eulerian with
`avgOutDegree D = 0`, yet contains no directed cycle. -/
theorem subsingleton_loopless_no_directedCycle {V : Type*} [Fintype V] [Subsingleton V]
    {D : Digraph V} (hloop : D.IsLoopless) :
    IsEulerian D ∧ avgOutDegree D = 0 ∧ ¬ ∃ C : List V, D.IsDirectedCycle C := by
  refine ⟨isEulerian_of_subsingleton D, ?_, ?_⟩
  · have hbot : D = ⊥ := by
      ext u v
      simp only [Digraph.bot_adj, iff_false]
      rw [Subsingleton.elim u v]
      exact hloop v
    rw [hbot, avgOutDegree_bot]
  · rintro ⟨C, hC⟩
    have h2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless hloop
    have hle : C.length ≤ Fintype.card V := hC.nodup.length_le_card
    have hcard : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
    omega

/-- Concrete `n = 1`, `d = 0` counterexample showing why `[Nontrivial V]` (`n ≥ 2`) is required in
Theorem 1.4 (`main.tex:228–230`): `(⊥ : Digraph (Fin 1))` is loopless and Eulerian with
`Fintype.card (Fin 1) = 1` and `avgOutDegree = 0`, yet admits no directed cycle `C` (even though
`Real.sqrt (2 * 0) - 3 / 2 = -3 / 2 ≤ 0`). -/
theorem bot_fin_one_literal_main_counterexample :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧
      IsEulerian (⊥ : Digraph (Fin 1)) ∧
      Fintype.card (Fin 1) = 1 ∧
      avgOutDegree (⊥ : Digraph (Fin 1)) = 0 ∧
      ¬ ∃ C : List (Fin 1), (⊥ : Digraph (Fin 1)).IsDirectedCycle C ∧
        Real.sqrt (2 * 0) - 3 / 2 ≤ (C.length : ℝ) := by
  obtain ⟨hEul, havg, hno⟩ :=
    subsingleton_loopless_no_directedCycle (D := (⊥ : Digraph (Fin 1))) isLoopless_bot
  exact ⟨isLoopless_bot, hEul, Fintype.card_fin 1, havg, fun ⟨C, hC, _⟩ ↦ hno ⟨C, hC⟩⟩

end Witnesses

end Papers.arxiv_2510_26426
