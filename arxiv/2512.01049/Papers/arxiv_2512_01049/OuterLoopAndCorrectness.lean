module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01049.DijkstraCycleAlgorithm

/-!
# Section 2.2: Outer Loop Invariants, $\gamma / 2$ Termination Soundness, and Remark 1

This module formalizes the sound outer-loop correctness analysis of Section 2.2 of H. Shakeri,
T. Amtoft, B. Moradi-Jamei, N. Albin, and
P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum Weight Cycles in Mining Cyclic Graph
Topologies* (`arXiv:2512.01049v1`):

- Soundness of the $\gamma / 2$ inner-loop early termination cutoff
  (`weightedDist_ge_of_inner_termination`, `SimpleCycle.two_mul_weightedDist_le_length`,
  `gamma_le_cycle_of_inner_termination`).
- Remark 1: `dToCycle_lt_half_gamma_of_discard_cond`,
  `rem_practical_discarding`.
- Corollary of Theorem 2 + Lemma 1 (`thm_exclude_vertices_of_delta_le`): vertex exclusion from
  exact global composite distance $d^+(x) = d^+(x, c)$.
- Exact Algorithm 1 outer-loop state and transition relation (`OuterState`, `OuterLoopInvariant`,
  `IsAlgo1OuterStep`, `Algo1OuterReachable`), together with Invariants (14)–(15)
  (`lem_outer_gamma_invariants`), which hold unconditionally for Algorithm 1.
- Soundness of the core $\gamma / 2$-cutoff outer loop without the flawed Lines 30–36 vertex
  discarding (`IsOuterLoopStepNoDiscard`, `lem_outer_no_discard`,
  `thm_overall_correctness_no_discard`, `outerLoop_remaining_ssubset`).

Concrete disproofs of Lemma 3, Lemma 2 Invariant (16), and Theorem 3 for Algorithm 1
with Lines 30–36 (as well as Lemma 3 without any $\gamma / 2$ cutoff) are proved in
`Papers.arxiv_2512_01049.VertexDiscardingDisproof` and
`Papers.arxiv_2512_01049.NoCutoffDisproof`, and documented in
`Papers/arxiv_2512_01049/README.md` (under Formalization Notes and Refuted Key Results).
-/

@[expose] public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

variable {V : Type*}

/-! ### Soundness of the $\gamma / 2$ Early Termination Cutoff (Proof of Lemma 2, lines 343–353) -/

/-- **Unexplored Distance Lower Bound (Proof of Lemma 2, Invariant (14))**:
under nonnegative edge weights, when the inner loop for root $x$ terminates with $\delta(u) \ge R$
(where $R = \gamma_{\mathrm{new}} / 2$) for all $u \notin Q_{\mathrm{final}}$, the true
shortest-path
distance in $G$ also satisfies $d(x, v) \ge R$ for every vertex $v \notin Q_{\mathrm{final}}$
reachable from $x$. -/
theorem weightedDist_ge_of_inner_termination_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) {R : ℝ}
    (hterm : ∀ u ∉ S.Q, (↑R : WithTop ℝ) ≤ S.δ u) {v : V} (hv : v ∉ S.Q)
    (hreach : G.Reachable x v) :
    R ≤ G.weightedDist w x v := by
  classical
  rw [weightedDist_eq_sInf_isPath hw_nn x v]
  have hne : {r : ℝ | ∃ p : G.Walk x v, p.IsPath ∧ p.weight w = r}.Nonempty := by
    obtain ⟨p₀⟩ := hreach
    exact ⟨p₀.bypass.weight w, p₀.bypass, p₀.bypass_isPath, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨p, hp_path, rfl⟩
  obtain ⟨z, r, hz_notQ, hr_Q, hr_wt⟩ :=
    exists_isQPath_prefix_of_not_mem hw_nn p hp_path hv
  have h1 : (↑R : WithTop ℝ) ≤ S.δ z := hterm z hz_notQ
  have h2 : S.δ z ≤ ↑(r.weight w) := hinv.delta_qpath_le z r hr_Q
  have h3 : R ≤ r.weight w := WithTop.coe_le_coe.mp (h1.trans h2)
  exact h3.trans hr_wt

/-- **Unexplored Distance Lower Bound (Proof of Lemma 2, Invariant (14))**:
positive symmetric edge-weight specialization of
`weightedDist_ge_of_inner_termination_of_nonneg`. -/
theorem weightedDist_ge_of_inner_termination {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) {R : ℝ}
    (hterm : ∀ u ∉ S.Q, (↑R : WithTop ℝ) ≤ S.δ u) {v : V} (hv : v ∉ S.Q)
    (hreach : G.Reachable x v) :
    R ≤ G.weightedDist w x v :=
  weightedDist_ge_of_inner_termination_of_nonneg (fun _ _ h ↦ hw.nonneg h) hinv hterm hv hreach

/-- **Cycle Two-Path Decomposition Bound (Proof of Lemma 2, Invariant (14))**:
under nonnegative symmetric edge weights, any simple cycle $C \in \mathscr{C}$ containing both
$x \in \mathrm{vertices}(C)$ and $v \in \mathrm{vertices}(C)$ decomposes into two walks
$\pi_1, \pi_2$ between $x$ and $v$, so $2\, d(x, v) \le \ell(\pi_1) + \ell(\pi_2) = \ell(C)$. -/
theorem SimpleCycle.two_mul_weightedDist_le_length_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) (C : SimpleCycle G)
    {x v : V} (hx : x ∈ cycleVertices C) (hv : v ∈ cycleVertices C) :
    2 * G.weightedDist w x v ≤ cycleLength w C := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [mem_cycleVertices_ofWalk_iff c hc] at hx hv
  rw [cycleLength_ofWalk hw_symm]
  let p₁ : G.Walk u x := c.takeUntil x hx
  let p₂ : G.Walk x u := c.dropUntil x hx
  have hp : p₁.append p₂ = c := c.take_spec hx
  let q : G.Walk x x := p₂.append p₁
  have hq_wt : q.weight w = c.weight w := by
    have h1 := congrArg (Walk.weight w) hp
    rw [Walk.weight_append] at h1
    simp only [q, Walk.weight_append]
    linarith
  have hv_q : v ∈ q.support := by
    have hv_p : v ∈ (p₁.append p₂).support := hp.symm ▸ hv
    rw [Walk.mem_support_append_iff] at hv_p ⊢
    exact hv_p.symm
  let π₁ : G.Walk x v := q.takeUntil v hv_q
  let π₂ : G.Walk v x := q.dropUntil v hv_q
  have hπ : π₁.append π₂ = q := q.take_spec hv_q
  have hπ_wt : π₁.weight w + π₂.weight w = c.weight w := by
    have h1 := congrArg (Walk.weight w) hπ
    rw [Walk.weight_append, hq_wt] at h1
    exact h1
  have hle₁ : G.weightedDist w x v ≤ π₁.weight w :=
    G.weightedDist_le_weight hw_nn π₁
  have hle₂ : G.weightedDist w x v ≤ π₂.weight w := by
    have hrev := G.weightedDist_le_weight hw_nn π₂.reverse
    rwa [Walk.weight_reverse hw_symm] at hrev
  linarith

/-- **Cycle Two-Path Decomposition Bound (Proof of Lemma 2, Invariant (14))**:
positive symmetric edge-weight specialization of
`SimpleCycle.two_mul_weightedDist_le_length_of_nonneg`. -/
theorem SimpleCycle.two_mul_weightedDist_le_length {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (C : SimpleCycle G)
    {x v : V} (hx : x ∈ cycleVertices C) (hv : v ∈ cycleVertices C) :
    2 * G.weightedDist w x v ≤ cycleLength w C :=
  SimpleCycle.two_mul_weightedDist_le_length_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hw.symm C hx hv

/-- **Inner-Loop Termination Soundness (Proof of Lemma 2, Invariant (14))**:
under nonnegative symmetric edge weights, when the inner loop for root $x$ terminates at state $S$
with real bound $S.\gamma = \uparrow\gamma_0$ such that $\delta(v) \ge \gamma_0 / 2$ for all
$v \notin S.Q$, every simple cycle $C \in \mathscr{C}$ passing through $x$
($x \in \mathrm{vertices}(C)$) satisfies $\gamma_0 \le \ell(C)$. -/
theorem gamma_le_cycle_of_inner_termination_real_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) {γ₀ : ℝ} (hγ : S.γ = ↑γ₀)
    (hterm : ∀ v ∉ S.Q, (↑(γ₀ / 2) : WithTop ℝ) ≤ S.δ v)
    (C : SimpleCycle G) (hx : x ∈ cycleVertices C) :
    γ₀ ≤ cycleLength w C := by
  by_cases hsub : cycleVertices C ⊆ S.Q
  · have hle := hinv.gamma_cycle C hx hsub
    rw [hγ, WithTop.coe_le_coe] at hle
    exact hle
  · obtain ⟨v, hvC, hv_notQ⟩ := Set.not_subset.mp hsub
    have hdist : γ₀ / 2 ≤ G.weightedDist w x v :=
      weightedDist_ge_of_inner_termination_of_nonneg hw_nn hinv hterm hv_notQ
        (cycleVertices_reachable C hx hvC)
    have hlen : 2 * G.weightedDist w x v ≤ cycleLength w C :=
      SimpleCycle.two_mul_weightedDist_le_length_of_nonneg hw_nn hw_symm C hx hvC
    linarith

/-- **Inner-Loop Termination Soundness (Proof of Lemma 2, Invariant (14))**:
positive symmetric edge-weight specialization of
`gamma_le_cycle_of_inner_termination_real_of_nonneg`. -/
theorem gamma_le_cycle_of_inner_termination_real {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) {γ₀ : ℝ} (hγ : S.γ = ↑γ₀)
    (hterm : ∀ v ∉ S.Q, (↑(γ₀ / 2) : WithTop ℝ) ≤ S.δ v)
    (C : SimpleCycle G) (hx : x ∈ cycleVertices C) :
    γ₀ ≤ cycleLength w C :=
  gamma_le_cycle_of_inner_termination_real_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hw.symm hinv hγ hterm C hx

/-- Under nonnegative edge weights, if the inner loop for root $x$ terminates with
$\delta(u) = \top$ for all $u \notin S.Q$ (the case $\gamma = \top$), then every vertex $v$
reachable from $x$ in $G$ belongs to $S.Q$. -/
theorem mem_Q_of_forall_not_mem_delta_eq_top_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S)
    (hterm_top : ∀ u ∉ S.Q, S.δ u = ⊤) {v : V} (hreach : G.Reachable x v) :
    v ∈ S.Q := by
  classical
  by_contra hv_notQ
  obtain ⟨p₀⟩ := hreach
  obtain ⟨z, r, hz_notQ, hr_Q, _⟩ :=
    exists_isQPath_prefix_of_not_mem hw_nn p₀.bypass p₀.bypass_isPath hv_notQ
  have h1 : S.δ z ≤ ↑(r.weight w) := hinv.delta_qpath_le z r hr_Q
  rw [hterm_top z hz_notQ] at h1
  exact WithTop.top_le_iff.mp h1 |> WithTop.coe_ne_top

/-- Positive symmetric edge-weight specialization of
`mem_Q_of_forall_not_mem_delta_eq_top_of_nonneg`. -/
theorem mem_Q_of_forall_not_mem_delta_eq_top {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S)
    (hterm_top : ∀ u ∉ S.Q, S.δ u = ⊤) {v : V} (hreach : G.Reachable x v) :
    v ∈ S.Q :=
  mem_Q_of_forall_not_mem_delta_eq_top_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hinv hterm_top hreach

/-- **General Inner-Loop Termination Predicate (Algorithm 1, Line 8)**: at the end of the inner
`while` loop for root $x$, no vertex $v \notin S.Q$ has $\delta(v) < \gamma / 2$ (meaning that
if $S.\gamma = \top$ then $\delta(v) = \top$ for all $v \notin S.Q$, and if
$S.\gamma = \uparrow\gamma_0$ then $\uparrow(\gamma_0 / 2) \le \delta(v)$ for all
$v \notin S.Q$). -/
def IsInnerTerminated {G : SimpleGraph V} (S : InnerState G) : Prop :=
  (S.γ = ⊤ → ∀ v ∉ S.Q, S.δ v = ⊤) ∧
  (∀ γ₀ : ℝ, S.γ = ↑γ₀ → ∀ v ∉ S.Q, (↑(γ₀ / 2) : WithTop ℝ) ≤ S.δ v)

lemma isInnerTerminated_def {G : SimpleGraph V} (S : InnerState G) :
    IsInnerTerminated S =
      ((S.γ = ⊤ → ∀ v ∉ S.Q, S.δ v = ⊤) ∧
       (∀ γ₀ : ℝ, S.γ = ↑γ₀ → ∀ v ∉ S.Q, (↑(γ₀ / 2) : WithTop ℝ) ≤ S.δ v)) := rfl

/-- **Full Inner-Loop Termination Soundness (Proof of Lemma 2)**: under nonnegative symmetric
edge weights, whenever the inner loop for root $x$ terminates at state $S$, every simple cycle
$C \in \mathscr{C}$ passing through $x$ satisfies $S.\gamma \le \uparrow\ell(C)$. -/
theorem gamma_le_cycle_of_inner_termination_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hterm : IsInnerTerminated S)
    (C : SimpleCycle G) (hx : x ∈ cycleVertices C) :
    S.γ ≤ ↑(cycleLength w C) := by
  cases hγ : S.γ with
  | top =>
    have hsub : cycleVertices C ⊆ S.Q := fun _ hv ↦
      mem_Q_of_forall_not_mem_delta_eq_top_of_nonneg hw_nn hinv (hterm.1 hγ)
        (cycleVertices_reachable C hx hv)
    have hle := hinv.gamma_cycle C hx hsub
    rwa [hγ] at hle
  | coe γ₀ =>
    rw [WithTop.coe_le_coe]
    exact gamma_le_cycle_of_inner_termination_real_of_nonneg
      hw_nn hw_symm hinv hγ (hterm.2 γ₀ hγ) C hx

/-- **Full Inner-Loop Termination Soundness (Proof of Lemma 2)**: positive symmetric edge-weight
specialization of `gamma_le_cycle_of_inner_termination_of_nonneg`. -/
theorem gamma_le_cycle_of_inner_termination {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hterm : IsInnerTerminated S)
    (C : SimpleCycle G) (hx : x ∈ cycleVertices C) :
    S.γ ≤ ↑(cycleLength w C) :=
  gamma_le_cycle_of_inner_termination_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hw.symm hinv hterm C hx

/-! ### Remark 1 and Theorem 2 + Lemma 1 Corollary -/

/-- **Remark 1 (`\label{rem:practical_discarding}`, lines 412–415), Part 1**: under the Line 30
vertex discarding activation conditions $S.\mathrm{dPlusMin} \neq \top$,
$\uparrow\gamma_0 < S.\mathrm{lBest}$, and $S.\mathrm{dPlusMin} < \uparrow(3\gamma_0 / 2)$,
Invariant (13) (`hinv.dplus_min`) implies $S.\mathrm{dToCycle} < \uparrow(\gamma_0 / 2)$. -/
theorem dToCycle_lt_half_gamma_of_discard_cond {G : SimpleGraph V} {w : V → V → ℝ}
    {x : V} {S : InnerState G} (hinv : InnerLoopInvariant G w x S) {γ₀ : ℝ}
    (hd_ne_top : S.dPlusMin ≠ ⊤) (hl_gt : (↑γ₀ : WithTop ℝ) < S.lBest)
    (hd_lt : S.dPlusMin < ↑(3 * γ₀ / 2)) :
    S.dToCycle < ↑(γ₀ / 2) := by
  obtain ⟨c, _, hd_eq, hto_eq, hl_eq⟩ := hinv.dplus_min.2.2 hd_ne_top
  rw [hd_eq, compositeDistToCycle_def, WithTop.coe_lt_coe] at hd_lt
  rw [hl_eq, WithTop.coe_lt_coe] at hl_gt
  rw [hto_eq, WithTop.coe_lt_coe]
  linarith

/-- **Remark 1 (`\label{rem:practical_discarding}`, lines 412–415), Part 2**: when the inner loop
terminates at state $S$ with $S.\gamma = \uparrow\gamma_0$ and the Line 30 discarding conditions
hold ($S.\mathrm{dPlusMin} \neq \top$, $\uparrow\gamma_0 < S.\mathrm{lBest}$,
$S.\mathrm{dPlusMin} < \uparrow(3\gamma_0 / 2)$), any vertex $z \in V$ satisfying the discarding
criterion $S.\delta(z) \le S.\mathrm{dToCycle}$ satisfies
$S.\mathrm{dToCycle} < \uparrow(\gamma_0 / 2)$, belongs to $S.Q$ (was explored and finalized during
the inner loop), and has finite exact distance
$S.\delta(z) = \uparrow(d(x, z)) \le S.\mathrm{dToCycle}$. -/
theorem rem_practical_discarding {G : SimpleGraph V} {w : V → V → ℝ}
    {x : V} {S : InnerState G} (hinv : InnerLoopInvariant G w x S)
    (hterm : IsInnerTerminated S) {γ₀ : ℝ} (hγ : S.γ = ↑γ₀)
    (hd_ne_top : S.dPlusMin ≠ ⊤) (hl_gt : (↑γ₀ : WithTop ℝ) < S.lBest)
    (hd_lt : S.dPlusMin < ↑(3 * γ₀ / 2)) {z : V} (hz : S.δ z ≤ S.dToCycle) :
    S.dToCycle < ↑(γ₀ / 2) ∧ z ∈ S.Q ∧ S.δ z = ↑(G.weightedDist w x z) ∧
      (↑(G.weightedDist w x z) : WithTop ℝ) ≤ S.dToCycle := by
  have hto_lt : S.dToCycle < ↑(γ₀ / 2) :=
    dToCycle_lt_half_gamma_of_discard_cond hinv hd_ne_top hl_gt hd_lt
  have hzQ : z ∈ S.Q := by
    by_contra hz_notQ
    have hge : (↑(γ₀ / 2) : WithTop ℝ) ≤ S.δ z := hterm.2 γ₀ hγ z hz_notQ
    exact not_lt_of_ge (hge.trans hz) hto_lt
  have hδz : S.δ z = ↑(G.weightedDist w x z) := hinv.delta_eq z hzQ
  exact ⟨hto_lt, hzQ, hδz, hδz ▸ hz⟩

/-- **Remark 1 (`\label{rem:practical_discarding}`, lines 413–415), Unexplored-Vertex Bound**:
under nonnegative edge weights, when the inner loop terminates at state $S$ with
$S.\gamma = \uparrow\gamma_0$ and the Line 30 discarding conditions hold
($S.\mathrm{dPlusMin} \neq \top$, $\uparrow\gamma_0 < S.\mathrm{lBest}$,
$S.\mathrm{dPlusMin} < \uparrow(3\gamma_0 / 2)$), every unexplored vertex $z \notin S.Q$
(whether reachable or unreachable from $x$) satisfies
$\uparrow(\gamma_0 / 2) \le d(x, z)$ and $S.\mathrm{dToCycle} < d(x, z)$ in
$\mathbb{R} \cup \{\infty\}$, and hence automatically fails the discarding criterion. -/
theorem rem_practical_discarding_unexplored_of_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hterm : IsInnerTerminated S) {γ₀ : ℝ}
    (hγ : S.γ = ↑γ₀) (hd_ne_top : S.dPlusMin ≠ ⊤)
    (hl_gt : (↑γ₀ : WithTop ℝ) < S.lBest) (hd_lt : S.dPlusMin < ↑(3 * γ₀ / 2))
    {z : V} (hz_notQ : z ∉ S.Q) :
    (↑(γ₀ / 2) : WithTop ℝ) ≤ distTop G w x z ∧ S.dToCycle < distTop G w x z := by
  have hto_lt : S.dToCycle < ↑(γ₀ / 2) :=
    dToCycle_lt_half_gamma_of_discard_cond hinv hd_ne_top hl_gt hd_lt
  have hge : (↑(γ₀ / 2) : WithTop ℝ) ≤ distTop G w x z := by
    by_cases hreach : G.Reachable x z
    · rw [distTop_of_reachable w hreach, WithTop.coe_le_coe]
      exact weightedDist_ge_of_inner_termination_of_nonneg hw_nn hinv (hterm.2 γ₀ hγ)
        hz_notQ hreach
    · rw [distTop_of_not_reachable w hreach]
      exact le_top
  exact ⟨hge, lt_of_lt_of_le hto_lt hge⟩

/-- **Remark 1 (`\label{rem:practical_discarding}`, lines 413–415), Unexplored-Vertex Bound**:
positive symmetric edge-weight specialization of `rem_practical_discarding_unexplored_of_nonneg`. -/
theorem rem_practical_discarding_unexplored {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hterm : IsInnerTerminated S) {γ₀ : ℝ}
    (hγ : S.γ = ↑γ₀) (hd_ne_top : S.dPlusMin ≠ ⊤)
    (hl_gt : (↑γ₀ : WithTop ℝ) < S.lBest) (hd_lt : S.dPlusMin < ↑(3 * γ₀ / 2))
    {z : V} (hz_notQ : z ∉ S.Q) :
    (↑(γ₀ / 2) : WithTop ℝ) ≤ distTop G w x z ∧ S.dToCycle < distTop G w x z :=
  rem_practical_discarding_unexplored_of_nonneg (fun _ _ h ↦ hw.nonneg h) hinv hterm hγ
    hd_ne_top hl_gt hd_lt hz_notQ

/-- **Corollary of Theorem 2 and Lemma 1 (Proof of Lemma 3, lines 379–391)**: if a cycle $c$
genuinely attains the global composite distance $d^+(x) = d^+(x, c)$ and satisfies
$\ell(c) > \gamma_0 \ge \ell(c^*)$ for an MWC $c^*$, then in any inner-loop state $S$ satisfying
`InnerLoopInvariant G w x S`, every vertex $z \in V$ with $S.\delta(z) \le \uparrow d(x, c)$
satisfies $z \notin \mathrm{vertices}(c^*)$. (Note: as shown in `VertexDiscardingDisproof.lean`,
Algorithm 1's Line 30 condition $d^+_{\min} < 3\gamma_0 / 2$ does **not** guarantee
$d^+(x, c) = d^+(x)$.) -/
theorem thm_exclude_vertices_of_delta_le {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V} {S : InnerState G}
    (hinv : InnerLoopInvariant G w x S) {c c_star : SimpleCycle G} {γ₀ : ℝ}
    (hc_eq : compositeDistToCycle G w x c = compositeDist G w x)
    (hγ_ge : cycleLength w c_star ≤ γ₀) (hl_gt : γ₀ < cycleLength w c)
    (hc_star : IsMWC G w c_star) {z : V}
    (hz : S.δ z ≤ ↑(distToCycle G w x c)) :
    z ∉ cycleVertices c_star := by
  have hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b := fun _ _ h ↦ hw.nonneg h
  have hδz_ne_top : S.δ z ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hz
  obtain ⟨π, _, hπ_wt⟩ := hinv.delta_qpath_exists z hδz_ne_top
  have hdist_le_π : G.weightedDist w x z ≤ π.weight w :=
    G.weightedDist_le_weight hw_nn π
  have hπ_le_dc : π.weight w ≤ distToCycle G w x c :=
    WithTop.coe_le_coe.mp (hπ_wt ▸ hz)
  have hdist_le_dc : G.weightedDist w x z ≤ distToCycle G w x c :=
    hdist_le_π.trans hπ_le_dc
  have hj : compositeDist G w x = distToCycle G w x c + cycleLength w c :=
    hc_eq.symm.trans (compositeDistToCycle_def G w x c)
  have hnot_shortest : ∃ c' : SimpleCycle G, cycleLength w c' < cycleLength w c :=
    ⟨c_star, hγ_ge.trans_lt hl_gt⟩
  exact thm_exclude_vertices_of_connected hG hw_nn hj hnot_shortest hdist_le_dc hc_star

/-! ### Outer Loop State, Exact Algorithm 1 Invariants (14)–(15), and Core No-Discard Correctness -/

/-- State of the outer `for` loop in Algorithm 1 (`\label{alg:MWC_Dijkstra}`, Lines 1–3, 28–36). -/
structure OuterState (V : Type*) where
  /-- Set $X \subseteq V$ of starting vertices processed so far by the outer loop. -/
  X : Set V
  /-- Set $V_{\mathrm{active}} \subseteq V$ of vertices not yet discarded. -/
  V_active : Set V
  /-- Global minimum cycle length $\gamma \in \mathbb{R} \cup \{\infty\}$ found so far. -/
  γ : WithTop ℝ

/-- Initial outer-loop state at Lines 1–2 of Algorithm 1: $X = \emptyset$,
$V_{\mathrm{active}} = V$, $\gamma = \infty$. -/
def OuterState.init (V : Type*) : OuterState V :=
  { X := ∅, V_active := Set.univ, γ := ⊤ }

@[simp]
lemma OuterState.init_X (V : Type*) : (OuterState.init V).X = ∅ := rfl

@[simp]
lemma OuterState.init_V_active (V : Type*) : (OuterState.init V).V_active = Set.univ := rfl

@[simp]
lemma OuterState.init_γ (V : Type*) : (OuterState.init V).γ = ⊤ := rfl

/-- **Outer Loop Invariants (14)–(16) (Lemma 2, Equations
`\label{eq:gamma-leq}`–`\label{eq:active_correct}`)**: the three invariants stated for the outer
`for` loop in Algorithm 1. -/
structure OuterLoopInvariant (G : SimpleGraph V) (w : V → V → ℝ)
    (O : OuterState V) : Prop where
  /-- Invariant (14): if $C$ is a simple cycle with
  $\mathrm{vertices}(C) \cap X \neq \emptyset$, then $\gamma \le \ell(C)$. -/
  gamma_le : ∀ C : SimpleCycle G, (cycleVertices C ∩ O.X).Nonempty → O.γ ≤ ↑(cycleLength w C)
  /-- Invariant (15): if $\gamma < \infty$, then there exists a simple
  cycle $C$ with $\ell(C) = \gamma$. -/
  gamma_eq : O.γ ≠ ⊤ → ∃ C : SimpleCycle G, O.γ = ↑(cycleLength w C)
  /-- Invariant (16): all vertices of any MWC $c^*$ remain in
  $V_{\mathrm{active}}$. -/
  active_correct : ∀ c_star : SimpleCycle G, IsMWC G w c_star →
    cycleVertices c_star ⊆ O.V_active

/-- **Lemma 2, Base Case (`\label{lem:outer}`, line 338)**: initially ($X = \emptyset$,
$\gamma = \infty$, $V_{\mathrm{active}} = V$), all three outer-loop invariants (14)–(16) hold. -/
theorem lem_outer_base (G : SimpleGraph V) (w : V → V → ℝ) :
    OuterLoopInvariant G w (OuterState.init V) :=
  ⟨fun _ ⟨v, _, hvX⟩ ↦ absurd hvX (Set.notMem_empty v),
   fun hne ↦ absurd rfl hne,
   fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- Exact single outer-loop iteration of Algorithm 1 (`\label{alg:MWC_Dijkstra}`, Lines 3–36):
selects an unprocessed active vertex $x \in V_{\mathrm{active}} \setminus X$, executes the exact
inner modified Dijkstra loop from `InnerState.init G x O.γ` to a terminated state $S$, updates
$\gamma \gets S.\gamma$, and applies the exact Line 30–35 vertex discarding rule. -/
structure IsAlgo1OuterStep (G : SimpleGraph V) (w : V → V → ℝ)
    (O O' : OuterState V) (x : V) (S : InnerState G) : Prop where
  /-- Outer loop processes an active vertex $x \in V_{\mathrm{active}}$. -/
  x_mem_active : x ∈ O.V_active
  /-- Outer loop processes an unprocessed vertex $x \notin X$. -/
  x_not_mem_X : x ∉ O.X
  /-- $X' = X \cup \{x\}$. -/
  X_eq : O'.X = insert x O.X
  /-- Exact inner-loop execution from `InnerState.init G x O.γ` to $S$ (Lines 4–27). -/
  inner_reach : Algo1InnerReachable G w x (InnerState.init G x O.γ) S
  /-- Inner-loop termination condition (Line 8 fails for all $v \notin S.Q$). -/
  inner_term : IsInnerTerminated S
  /-- $\gamma$ is updated to $O'.\gamma = S.\gamma$. -/
  gamma_eq_inner : O'.γ = S.γ
  /-- Exact Lines 30–35 vertex discarding update on $V_{\mathrm{active}}$. -/
  discard_eq :
    ((∃ γ₀ : ℝ, S.γ = ↑γ₀ ∧ S.dPlusMin ≠ ⊤ ∧ (↑γ₀ : WithTop ℝ) < S.lBest ∧
        S.dPlusMin < ↑(3 * γ₀ / 2)) →
      O'.V_active = O.V_active \ {z : V | z ≠ x ∧ z ∉ O.X ∧ S.δ z ≤ S.dToCycle}) ∧
    ((¬ ∃ γ₀ : ℝ, S.γ = ↑γ₀ ∧ S.dPlusMin ≠ ⊤ ∧ (↑γ₀ : WithTop ℝ) < S.lBest ∧
        S.dPlusMin < ↑(3 * γ₀ / 2)) →
      O'.V_active = O.V_active)

/-- Reachability relation for exact Algorithm 1 outer-loop executions (including Lines 30–36). -/
inductive Algo1OuterReachable (G : SimpleGraph V) (w : V → V → ℝ) :
    OuterState V → OuterState V → Prop
  | refl (O : OuterState V) : Algo1OuterReachable G w O O
  | step {O₁ O₂ O₃ : OuterState V} {x : V} {S : InnerState G}
      (hreach : Algo1OuterReachable G w O₁ O₂)
      (hstep : IsAlgo1OuterStep G w O₂ O₃ x S) :
      Algo1OuterReachable G w O₁ O₃

/-- **Lemma 2, Invariants (14)–(15) — Inductive
Step**: under nonnegative symmetric edge weights, across any exact Algorithm 1 outer-loop step,
Invariants (14) and (15) are preserved unconditionally (using Lemma 1 `lem_inner_of_nonneg` and
the $\gamma / 2$ cutoff soundness theorem). -/
theorem lem_outer_gamma_invariants_step_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {O O' : OuterState V}
    {x : V} {S : InnerState G}
    (hγ_le : ∀ C : SimpleCycle G, (cycleVertices C ∩ O.X).Nonempty → O.γ ≤ ↑(cycleLength w C))
    (hγ_eq : O.γ ≠ ⊤ → ∃ C : SimpleCycle G, O.γ = ↑(cycleLength w C))
    (hstep : IsAlgo1OuterStep G w O O' x S) :
    (∀ C : SimpleCycle G, (cycleVertices C ∩ O'.X).Nonempty → O'.γ ≤ ↑(cycleLength w C)) ∧
    (O'.γ ≠ ⊤ → ∃ C : SimpleCycle G, O'.γ = ↑(cycleLength w C)) := by
  have hreach := hstep.inner_reach.toInnerLoopReachable
  have hinv_inner : InnerLoopInvariant G w x S := lem_inner_of_nonneg hw_nn hw_symm x O.γ hreach
  have hγ_mono : S.γ ≤ O.γ := hreach.gamma_le
  refine ⟨?_, ?_⟩
  · intro C hne
    rw [hstep.X_eq] at hne; rw [hstep.gamma_eq_inner]
    by_cases hX : (cycleVertices C ∩ O.X).Nonempty
    · exact hγ_mono.trans (hγ_le C hX)
    · rcases hne with ⟨v, hvC, rfl | hvX⟩
      · exact gamma_le_cycle_of_inner_termination_of_nonneg
          hw_nn hw_symm hinv_inner hstep.inner_term C hvC
      · exact absurd ⟨v, hvC, hvX⟩ hX
  · intro hne
    rw [hstep.gamma_eq_inner] at hne ⊢
    rcases lt_or_eq_of_le hγ_mono with hlt | heq
    · obtain ⟨C, _, hC_eq⟩ := hreach.gamma_lt_imp_exists_cycle hlt
      exact ⟨C, hC_eq⟩
    · rw [heq] at hne ⊢; exact hγ_eq hne

/-- **Lemma 2, Invariants (14)–(15) — Inductive
Step**: positive symmetric edge-weight specialization of
`lem_outer_gamma_invariants_step_of_nonneg`. -/
theorem lem_outer_gamma_invariants_step {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {O O' : OuterState V}
    {x : V} {S : InnerState G}
    (hγ_le : ∀ C : SimpleCycle G, (cycleVertices C ∩ O.X).Nonempty → O.γ ≤ ↑(cycleLength w C))
    (hγ_eq : O.γ ≠ ⊤ → ∃ C : SimpleCycle G, O.γ = ↑(cycleLength w C))
    (hstep : IsAlgo1OuterStep G w O O' x S) :
    (∀ C : SimpleCycle G, (cycleVertices C ∩ O'.X).Nonempty → O'.γ ≤ ↑(cycleLength w C)) ∧
    (O'.γ ≠ ⊤ → ∃ C : SimpleCycle G, O'.γ = ↑(cycleLength w C)) :=
  lem_outer_gamma_invariants_step_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hw.symm hγ_le hγ_eq hstep

/-- **Lemma 2, Invariants (14)–(15) for Exact
Algorithm 1**: under nonnegative symmetric edge weights, across every reachable execution of
Algorithm 1 (with or without vertex discarding), Invariants (14) and (15) hold. (By contrast,
Invariant (16) `\label{eq:active_correct}` fails under Lines 30–36; see
`VertexDiscardingDisproof.lean`.) -/
theorem lem_outer_gamma_invariants_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {O : OuterState V}
    (hreach : Algo1OuterReachable G w (OuterState.init V) O) :
    (∀ C : SimpleCycle G, (cycleVertices C ∩ O.X).Nonempty → O.γ ≤ ↑(cycleLength w C)) ∧
    (O.γ ≠ ⊤ → ∃ C : SimpleCycle G, O.γ = ↑(cycleLength w C)) := by
  induction hreach with
  | refl =>
    have h0 := lem_outer_base G w
    exact ⟨h0.gamma_le, h0.gamma_eq⟩
  | step _ hstep ih =>
    exact lem_outer_gamma_invariants_step_of_nonneg hw_nn hw_symm ih.1 ih.2 hstep

/-- **Lemma 2, Invariants (14)–(15) for Exact
Algorithm 1**: positive symmetric edge-weight specialization of
`lem_outer_gamma_invariants_of_nonneg`. -/
theorem lem_outer_gamma_invariants {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {O : OuterState V}
    (hreach : Algo1OuterReachable G w (OuterState.init V) O) :
    (∀ C : SimpleCycle G, (cycleVertices C ∩ O.X).Nonempty → O.γ ≤ ↑(cycleLength w C)) ∧
    (O.γ ≠ ⊤ → ∃ C : SimpleCycle G, O.γ = ↑(cycleLength w C)) :=
  lem_outer_gamma_invariants_of_nonneg (fun _ _ h ↦ hw.nonneg h) hw.symm hreach

/-- Outer-loop step for the core modified Dijkstra + $\gamma / 2$ early-termination algorithm
(Algorithm 1 with Lines 30–36 vertex discarding omitted, so $V_{\mathrm{active}}$ is preserved). -/
structure IsOuterLoopStepNoDiscard (G : SimpleGraph V) (w : V → V → ℝ)
    (O O' : OuterState V) (x : V) (S : InnerState G) : Prop where
  /-- Outer loop processes an active vertex $x \in V_{\mathrm{active}}$. -/
  x_mem_active : x ∈ O.V_active
  /-- Outer loop processes an unprocessed vertex $x \notin X$. -/
  x_not_mem_X : x ∉ O.X
  /-- $X' = X \cup \{x\}$. -/
  X_eq : O'.X = insert x O.X
  /-- Inner-loop execution from `InnerState.init G x O.γ` to $S$. -/
  inner_reach : InnerLoopReachable G w x (InnerState.init G x O.γ) S
  /-- Inner-loop termination condition (Line 8 fails for all $v \notin S.Q$). -/
  inner_term : IsInnerTerminated S
  /-- $\gamma$ is updated to $O'.\gamma = S.\gamma$. -/
  gamma_eq_inner : O'.γ = S.γ
  /-- Lines 30–36 omitted: $V_{\mathrm{active}}$ is unchanged. -/
  V_active_eq : O'.V_active = O.V_active

/-- Reachability relation for Algorithm 1 without the Lines 30–36 vertex discarding step. -/
inductive OuterLoopNoDiscardReachable (G : SimpleGraph V) (w : V → V → ℝ) :
    OuterState V → OuterState V → Prop
  | refl (O : OuterState V) : OuterLoopNoDiscardReachable G w O O
  | step {O₁ O₂ O₃ : OuterState V} {x : V} {S : InnerState G}
      (hreach : OuterLoopNoDiscardReachable G w O₁ O₂)
      (hstep : IsOuterLoopStepNoDiscard G w O₂ O₃ x S) :
      OuterLoopNoDiscardReachable G w O₁ O₃

/-- Inductive step of Lemma 2 for the core $\gamma / 2$-cutoff outer loop
without Lines 30–36 vertex discarding, under nonnegative symmetric edge weights. -/
theorem lem_outer_no_discard_step_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {O O' : OuterState V}
    {x : V} {S : InnerState G} (hinv : OuterLoopInvariant G w O)
    (hstep : IsOuterLoopStepNoDiscard G w O O' x S) :
    OuterLoopInvariant G w O' := by
  have hinv_inner : InnerLoopInvariant G w x S :=
    lem_inner_of_nonneg hw_nn hw_symm x O.γ hstep.inner_reach
  have hγ_mono : S.γ ≤ O.γ := hstep.inner_reach.gamma_le
  refine ⟨?_, ?_, ?_⟩
  · intro C hne
    rw [hstep.X_eq] at hne; rw [hstep.gamma_eq_inner]
    by_cases hX : (cycleVertices C ∩ O.X).Nonempty
    · exact hγ_mono.trans (hinv.gamma_le C hX)
    · rcases hne with ⟨v, hvC, rfl | hvX⟩
      · exact gamma_le_cycle_of_inner_termination_of_nonneg
          hw_nn hw_symm hinv_inner hstep.inner_term C hvC
      · exact absurd ⟨v, hvC, hvX⟩ hX
  · intro hne
    rw [hstep.gamma_eq_inner] at hne ⊢
    rcases lt_or_eq_of_le hγ_mono with hlt | heq
    · obtain ⟨C, _, hC_eq⟩ := hstep.inner_reach.gamma_lt_imp_exists_cycle hlt
      exact ⟨C, hC_eq⟩
    · rw [heq] at hne ⊢; exact hinv.gamma_eq hne
  · intro c_star hc_star
    rw [hstep.V_active_eq]
    exact hinv.active_correct c_star hc_star

/-- Inductive step of Lemma 2 for the core $\gamma / 2$-cutoff outer loop
without Lines 30–36 vertex discarding: positive symmetric edge-weight specialization of
`lem_outer_no_discard_step_of_nonneg`. -/
theorem lem_outer_no_discard_step {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {O O' : OuterState V}
    {x : V} {S : InnerState G} (hinv : OuterLoopInvariant G w O)
    (hstep : IsOuterLoopStepNoDiscard G w O O' x S) :
    OuterLoopInvariant G w O' :=
  lem_outer_no_discard_step_of_nonneg (fun _ _ h ↦ hw.nonneg h) hw.symm hinv hstep

/-- **Lemma 2 for Core Algorithm 1 (without Lines 30–36)**: under
nonnegative symmetric edge weights and without vertex discarding, all three outer-loop invariants
(14)–(16) hold across every reachable state. -/
theorem lem_outer_no_discard_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {O : OuterState V}
    (hreach : OuterLoopNoDiscardReachable G w (OuterState.init V) O) :
    OuterLoopInvariant G w O := by
  induction hreach with
  | refl => exact lem_outer_base G w
  | step _ hstep ih => exact lem_outer_no_discard_step_of_nonneg hw_nn hw_symm ih hstep

/-- **Lemma 2 for Core Algorithm 1 (without Lines 30–36)**: positive
symmetric edge-weight specialization of `lem_outer_no_discard_of_nonneg`. -/
theorem lem_outer_no_discard {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {O : OuterState V}
    (hreach : OuterLoopNoDiscardReachable G w (OuterState.init V) O) :
    OuterLoopInvariant G w O :=
  lem_outer_no_discard_of_nonneg (fun _ _ h ↦ hw.nonneg h) hw.symm hreach

/-- **Outer-Loop Termination Measure (Proof of Theorem 3)**: whenever an outer-loop step
processes an unprocessed active vertex $x \in V_{\mathrm{active}} \setminus X$ and only removes
vertices from $V_{\mathrm{active}}$, the remaining unprocessed active vertex set
$V_{\mathrm{active}} \setminus X$ shrinks strictly ($O'.V_{\mathrm{active}} \setminus O'.X \subset
O.V_{\mathrm{active}} \setminus O.X$). -/
theorem outerLoop_remaining_ssubset {O O' : OuterState V} {x : V}
    (hx_act : x ∈ O.V_active) (hx_notX : x ∉ O.X)
    (hX : O'.X = insert x O.X) (hact : O'.V_active ⊆ O.V_active) :
    O'.V_active \ O'.X ⊂ O.V_active \ O.X := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ⟨hact hz.1, fun hzX ↦ hz.2 (hX ▸ Set.mem_insert_of_mem x hzX)⟩, ?_⟩
  intro heq
  have hx_old : x ∈ O.V_active \ O.X := ⟨hx_act, hx_notX⟩
  have hx_new : x ∈ O'.V_active \ O'.X := heq.symm ▸ hx_old
  exact hx_new.2 (hX ▸ Set.mem_insert x O.X)

/-- **Outer-Loop Termination Measure (`main.tex:401`)**: on a finite vertex set $V$, whenever an
outer-loop step processes an unprocessed active vertex $x \in V_{\mathrm{active}} \setminus X$ and
only removes vertices from $V_{\mathrm{active}}$, the cardinality of remaining unprocessed active
vertices decreases strictly: $|O'.V_{\mathrm{active}} \setminus O'.X| <
|O.V_{\mathrm{active}} \setminus O.X|$. -/
theorem outerLoop_remaining_ncard_lt [Finite V] {O O' : OuterState V} {x : V}
    (hx_act : x ∈ O.V_active) (hx_notX : x ∉ O.X)
    (hX : O'.X = insert x O.X) (hact : O'.V_active ⊆ O.V_active) :
    (O'.V_active \ O'.X).ncard < (O.V_active \ O.X).ncard :=
  Set.ncard_lt_ncard (outerLoop_remaining_ssubset hx_act hx_notX hX hact) (Set.toFinite _)

/-- **Outer-Loop Termination Measure (`main.tex:401`) for Exact Algorithm 1**: on a finite vertex
set $V$, every `IsAlgo1OuterStep` strictly decreases $|V_{\mathrm{active}} \setminus X|$. -/
theorem IsAlgo1OuterStep.remaining_ncard_lt [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    {O O' : OuterState V} {x : V} {S : InnerState G}
    (hstep : IsAlgo1OuterStep G w O O' x S) :
    (O'.V_active \ O'.X).ncard < (O.V_active \ O.X).ncard := by
  have hact : O'.V_active ⊆ O.V_active := by
    by_cases hcond : ∃ γ₀ : ℝ, S.γ = ↑γ₀ ∧ S.dPlusMin ≠ ⊤ ∧ (↑γ₀ : WithTop ℝ) < S.lBest ∧
        S.dPlusMin < ↑(3 * γ₀ / 2)
    · rw [hstep.discard_eq.1 hcond]
      exact Set.sdiff_subset
    · rw [hstep.discard_eq.2 hcond]
  exact outerLoop_remaining_ncard_lt hstep.x_mem_active hstep.x_not_mem_X hstep.X_eq hact

/-- **Outer-Loop Termination Measure (`main.tex:401`) for Core No-Discard Algorithm 1**: on a
finite vertex set $V$, every `IsOuterLoopStepNoDiscard` strictly decreases
$|V_{\mathrm{active}} \setminus X|$. -/
theorem IsOuterLoopStepNoDiscard.remaining_ncard_lt [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} {O O' : OuterState V} {x : V} {S : InnerState G}
    (hstep : IsOuterLoopStepNoDiscard G w O O' x S) :
    (O'.V_active \ O'.X).ncard < (O.V_active \ O.X).ncard :=
  outerLoop_remaining_ncard_lt hstep.x_mem_active hstep.x_not_mem_X hstep.X_eq
    hstep.V_active_eq.subset

/-- **Overall Correctness for Core Algorithm 1 (without Lines 30–36)**: under nonnegative
symmetric edge weights, when Algorithm 1 runs with the $\gamma / 2$ inner-loop early termination
cutoff and without the flawed Lines 30–36 vertex discarding step, upon termination
($V_{\mathrm{active}} \subseteq X$) it returns
$\gamma = \uparrow\ell(c^*) = \uparrow\mathrm{mwcLength}(G, w)$ for every MWC $c^*$. -/
theorem thm_overall_correctness_no_discard_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {O : OuterState V}
    (hreach : OuterLoopNoDiscardReachable G w (OuterState.init V) O)
    (hdone : O.V_active ⊆ O.X) {c_star : SimpleCycle G} (hc_star : IsMWC G w c_star) :
    O.γ = ↑(cycleLength w c_star) ∧ O.γ = ↑(mwcLength G w) := by
  have hinv : OuterLoopInvariant G w O := lem_outer_no_discard_of_nonneg hw_nn hw_symm hreach
  have hsub : cycleVertices c_star ⊆ O.X :=
    (hinv.active_correct c_star hc_star).trans hdone
  obtain ⟨u, hu⟩ := cycleVertices_nonempty c_star
  have hinter : (cycleVertices c_star ∩ O.X).Nonempty := ⟨u, hu, hsub hu⟩
  have hle : O.γ ≤ ↑(cycleLength w c_star) := hinv.gamma_le c_star hinter
  have hne_top : O.γ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  obtain ⟨C', hC'⟩ := hinv.gamma_eq hne_top
  have hge : (↑(cycleLength w c_star) : WithTop ℝ) ≤ O.γ := by
    rw [hC', WithTop.coe_le_coe]
    exact (isMWC_iff G w c_star).mp hc_star C'
  have hγ_eq : O.γ = ↑(cycleLength w c_star) := le_antisymm hle hge
  refine ⟨hγ_eq, ?_⟩
  rw [hγ_eq, hc_star.length_eq_mwcLength hw_nn]

/-- **Overall Correctness for Core Algorithm 1 (without Lines 30–36)**: positive symmetric
edge-weight specialization of `thm_overall_correctness_no_discard_of_nonneg`. -/
theorem thm_overall_correctness_no_discard {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {O : OuterState V}
    (hreach : OuterLoopNoDiscardReachable G w (OuterState.init V) O)
    (hdone : O.V_active ⊆ O.X) {c_star : SimpleCycle G} (hc_star : IsMWC G w c_star) :
    O.γ = ↑(cycleLength w c_star) ∧ O.γ = ↑(mwcLength G w) :=
  thm_overall_correctness_no_discard_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hw.symm hreach hdone hc_star

/-! ### Non-Vacuity Witness on $K_3$ -/

private abbrev k3Graph : SimpleGraph (Fin 3) := ⊤

private abbrev k3Weight : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ (1 : ℝ)

private lemma k3Graph_connected : k3Graph.Connected :=
  ⟨fun a b ↦ if h : a = b then h ▸ Reachable.refl a else ⟨Walk.cons h Walk.nil⟩⟩

private lemma k3Graph_isPosEdgeWeight : k3Graph.IsPosEdgeWeight k3Weight :=
  ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩

private lemma k3Graph_three_le_cycleLength (c : SimpleCycle k3Graph) :
    (3 : ℝ) ≤ cycleLength k3Weight c := by
  rw [cycleLength_def]
  have h1 : ∀ e ∈ c.edges, SimpleGraph.sym2EdgeWeight k3Weight e = 1 := fun e _ ↦ by
    rw [SimpleGraph.sym2EdgeWeight_def]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast c.three_le_length

private def k3TriangleWalk (x a b : Fin 3) (hxa : x ≠ a) (hab : a ≠ b) (hxb : x ≠ b) :
    k3Graph.Walk x x :=
  Walk.cons hxa (Walk.cons hab (Walk.cons hxb.symm Walk.nil))

private lemma k3TriangleWalk_isCycle (x a b : Fin 3) (hxa : x ≠ a) (hab : a ≠ b) (hxb : x ≠ b) :
    (k3TriangleWalk x a b hxa hab hxb).IsCycle := by
  have hp : (Walk.cons hab (Walk.cons hxb.symm Walk.nil) : k3Graph.Walk a x).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hab, hxa.symm⟩, hxb.symm⟩
  have hnot : s(x, a) ∉ (Walk.cons hab (Walk.cons hxb.symm Walk.nil) : k3Graph.Walk a x).edges := by
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩))
    · exact hxa rfl
    · exact hxb rfl
    · exact hxb rfl
    · exact hab rfl
  exact Path.cons_isCycle ⟨_, hp⟩ hxa hnot

private def k3Triangle : SimpleCycle k3Graph :=
  SimpleGraph.SimpleCycle.ofWalk
    (k3TriangleWalk 0 1 2 (by decide) (by decide) (by decide))
    (k3TriangleWalk_isCycle 0 1 2 (by decide) (by decide) (by decide))

private lemma k3Triangle_length : cycleLength k3Weight k3Triangle = 3 := by
  rw [k3Triangle, cycleLength_ofWalk (fun _ _ ↦ rfl), k3TriangleWalk]
  simp only [Walk.weight_cons, Walk.weight_nil]
  norm_num

private lemma k3Triangle_isMWC : IsMWC k3Graph k3Weight k3Triangle := by
  rw [isMWC_iff]
  intro c'
  rw [k3Triangle_length]
  exact k3Graph_three_le_cycleLength c'

private lemma k3Graph_weightedDist_of_ne {x y : Fin 3} (hxy : x ≠ y) :
    k3Graph.weightedDist k3Weight x y = 1 := by
  refine le_antisymm ?_ ?_
  · have hle :=
      k3Graph.weightedDist_le_weight (w := k3Weight) (fun _ _ _ ↦ zero_le_one)
        (Walk.cons hxy Walk.nil)
    simpa using hle
  · rw [weightedDist_eq_sInf_isPath (w := k3Weight) (fun _ _ _ ↦ zero_le_one) x y]
    have hp1 : (Walk.cons hxy Walk.nil : k3Graph.Walk x y).IsPath := by
      rw [Walk.isPath_def]
      simp [hxy]
    refine le_csInf ⟨1, Walk.cons hxy Walk.nil, hp1, by simp⟩ ?_
    rintro _ ⟨p, _, rfl⟩
    cases p with
    | nil => exact absurd rfl hxy
    | cons _ q =>
      rw [Walk.weight_cons]
      have hq := q.weight_nonneg (w := k3Weight) (fun _ _ _ ↦ zero_le_one)
      linarith

private lemma exists_inner_run_k3 (x a b : Fin 3) (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (γ₀ : WithTop ℝ) :
    ∃ S : InnerState k3Graph,
      InnerLoopReachable k3Graph k3Weight x (InnerState.init k3Graph x γ₀) S ∧
      IsInnerTerminated S ∧
      S.γ = min γ₀ ↑(3 : ℝ) := by
  let δ₁ : Fin 3 → WithTop ℝ := fun v ↦ if v = x then ↑(0 : ℝ) else ↑(1 : ℝ)
  let S₁ : InnerState k3Graph := {
    Q := {x}, δ := δ₁, pred := fun _ ↦ x, γ := γ₀,
    detectedCycles := ∅, dPlusMin := ⊤, dToCycle := ⊤, lBest := ⊤
  }
  let S₂ : InnerState k3Graph := {
    Q := {a, x}, δ := δ₁, pred := fun _ ↦ x, γ := γ₀,
    detectedCycles := ∅, dPlusMin := ⊤, dToCycle := ⊤, lBest := ⊤
  }
  let D_lca : LcaCycleData k3Graph x b a := {
    pathPY := Walk.cons hxb Walk.nil
    pathPZ := Walk.cons hxa Walk.nil
    adjYZ := hab.symm
    isPathPY := by
      simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
        and_true]
      exact hxb
    isPathPZ := by
      simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
        and_true]
      exact hxa
    inter_eq_lca := fun v hvY hvZ ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hvY hvZ
      rcases hvY with rfl | rfl <;> rcases hvZ with h | h
      · exact h.symm
      · exact absurd h hxa
      · exact absurd h hxb.symm
      · exact absurd h hab.symm
    notMem_edges_pathPY := by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hxb rfl
      · exact hxa rfl
    notMem_edges_pathPZ := by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hxb rfl
      · exact hab rfl
  }
  let c_det : SimpleCycle k3Graph := D_lca.detectedCycle
  have hc_len : cycleLength k3Weight c_det = 3 := by
    rw [D_lca.detectedCycle_length_raw (fun _ _ ↦ rfl)]
    simp only [D_lca, Walk.weight_cons, Walk.weight_nil]
    norm_num
  have hlca : IsLcaDetectedCycle k3Graph k3Weight x b a c_det := by
    refine ⟨x, D_lca, rfl, ?_, ?_⟩
    · rw [k3Graph_weightedDist_of_ne hxb,
        k3Graph.weightedDist_self (w := k3Weight) (fun _ _ _ ↦ zero_le_one) x]
      simp [D_lca]
    · rw [k3Graph_weightedDist_of_ne hxa,
        k3Graph.weightedDist_self (w := k3Weight) (fun _ _ _ ↦ zero_le_one) x]
      simp [D_lca]
  let S₃ : InnerState k3Graph := {
    Q := Set.univ, δ := δ₁, pred := fun _ ↦ x, γ := min γ₀ ↑(3 : ℝ),
    detectedCycles := {c_det},
    dPlusMin := ↑(compositeDistToCycle k3Graph k3Weight x c_det),
    dToCycle := ↑(distToCycle k3Graph k3Weight x c_det),
    lBest := ↑(cycleLength k3Weight c_det)
  }
  have huniv : insert b ({a, x} : Set (Fin 3)) = Set.univ := by
    ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases v <;> first | decide | contradiction
  have hstep₁ : IsInnerLoopStep k3Graph k3Weight x (InnerState.init k3Graph x γ₀) S₁ x := {
    y_not_mem := Set.notMem_empty x
    delta_y_ne_top := by simp
    y_argmin := fun v _ ↦ by
      simp only [InnerState.init_δ]
      split_ifs <;> simp
    Q_eq := by simp [S₁]
    delta_step := fun z ↦
      ⟨fun hz ↦ by
         by_cases hzx : z = x <;> simp [S₁, δ₁, hzx] at hz ⊢,
       fun hz _ ↦ by
         by_cases hzx : z = x <;> simp [S₁, δ₁, hzx] at hz ⊢,
       fun hz hadj ↦ by
         by_cases hzx : z = x
         · simp [hzx] at hz
         · exact absurd (Ne.symm hzx) hadj⟩
    pred_step := fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    detected_step := ⟨∅, by simp [S₁], fun z hz ↦ absurd hz (Set.notMem_empty z),
      le_rfl, fun _ h ↦ False.elim h, Or.inl rfl,
      Or.inl ⟨fun _ h ↦ False.elim h, rfl, rfl, rfl⟩⟩
  }
  have hstep₂ : IsInnerLoopStep k3Graph k3Weight x S₁ S₂ a := {
    y_not_mem := by simp [S₁, hxa.symm]
    delta_y_ne_top := by simp [S₁, δ₁, hxa.symm]
    y_argmin := fun v hv ↦ by
      have hvx : v ≠ x := hv
      simp [S₁, δ₁, hxa.symm, hvx]
    Q_eq := rfl
    delta_step := fun z ↦
      ⟨fun _ ↦ rfl,
       fun hz _ ↦ by
         simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
         simp only [S₂, S₁, δ₁, hz.2, hxa.symm, ↓reduceIte, ← WithTop.coe_add]
         norm_num,
       fun hz hadj ↦ by
         simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, top_adj] at hz hadj
         exact absurd (Ne.symm hz.1) hadj⟩
    pred_step := fun z ↦
      ⟨fun ⟨hz, _, hlt⟩ ↦ by
         simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
         simp only [S₁, δ₁, hz.2, hxa.symm, ↓reduceIte, ← WithTop.coe_add,
           WithTop.coe_lt_coe] at hlt
         linarith,
       fun _ ↦ rfl⟩
    detected_step := ⟨∅, by simp [S₂, S₁],
      fun z hz hne _ ↦ absurd (Set.mem_singleton_iff.mp hz) hne,
      le_rfl, fun _ h ↦ False.elim h, Or.inl rfl,
      Or.inl ⟨fun _ h ↦ False.elim h, rfl, rfl, rfl⟩⟩
  }
  have hstep₃ : IsInnerLoopStep k3Graph k3Weight x S₂ S₃ b := {
    y_not_mem := by simp [S₂, hab.symm, hxb.symm]
    delta_y_ne_top := by simp [S₂, δ₁, hxb.symm]
    y_argmin := fun v hv ↦ by
      simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      simp [S₂, δ₁, hxb.symm, hv.2]
    Q_eq := huniv.symm
    delta_step := fun z ↦
      ⟨fun _ ↦ rfl,
       fun hz _ ↦ absurd (huniv ▸ Set.mem_univ z) hz,
       fun hz _ ↦ absurd (huniv ▸ Set.mem_univ z) hz⟩
    pred_step := fun z ↦
      ⟨fun ⟨hz, _, _⟩ ↦ absurd (huniv ▸ Set.mem_univ z) hz, fun _ ↦ rfl⟩
    detected_step := by
      refine ⟨{c_det}, by simp [S₃, S₂], ?_, min_le_left _ _, ?_, ?_, Or.inr ?_⟩
      · intro z hz hne _
        simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨c_det, Set.mem_singleton c_det, hlca⟩
        · exact absurd rfl hne
      · intro c hc
        rw [Set.mem_singleton_iff.mp hc, hc_len]
        exact min_le_right _ _
      · rcases min_cases γ₀ (↑(3 : ℝ) : WithTop ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact Or.inl hmin
        · refine Or.inr ⟨c_det, Set.mem_singleton c_det, ?_⟩
          dsimp [S₃]
          rw [hc_len]
          exact hmin
      · exact ⟨c_det, Set.mem_singleton c_det, WithTop.coe_lt_top _,
          fun c' hc' ↦ (Set.mem_singleton_iff.mp hc') ▸ le_rfl, rfl, rfl, rfl⟩
  }
  have hreach₁ := InnerLoopReachable.step (InnerLoopReachable.refl _) hstep₁
  have hreach₂ := InnerLoopReachable.step hreach₁ hstep₂
  have hreach₃ := InnerLoopReachable.step hreach₂ hstep₃
  have hterm₃ : IsInnerTerminated S₃ :=
    ⟨fun _ v hv ↦ absurd (Set.mem_univ v) hv, fun _ _ v hv ↦ absurd (Set.mem_univ v) hv⟩
  exact ⟨S₃, hreach₃, hterm₃, rfl⟩

/-- Non-vacuity witness for `thm_overall_correctness_no_discard` on the unit-weighted triangle
graph $K_3$: instantiates `Connected`, `IsPosEdgeWeight`, `IsMWC` for the 3-cycle, and a full
three-iteration `OuterLoopNoDiscardReachable` execution terminating with
$V_{\mathrm{active}} \subseteq X$ and $\gamma = 3$. -/
theorem nonvacuity_thm_overall_correctness_no_discard :
    ∃ (G : SimpleGraph (Fin 3)) (w : Fin 3 → Fin 3 → ℝ)
      (O : OuterState (Fin 3)) (c_star : SimpleCycle G),
      G.Connected ∧
      G.IsPosEdgeWeight w ∧
      IsMWC G w c_star ∧
      OuterLoopNoDiscardReachable G w (OuterState.init (Fin 3)) O ∧
      O.V_active ⊆ O.X ∧
      O.γ = ↑(3 : ℝ) := by
  obtain ⟨S₀, hrun₀, hterm₀, hγ₀⟩ :=
    exists_inner_run_k3 0 1 2 (by decide) (by decide) (by decide) ⊤
  obtain ⟨S₁, hrun₁, hterm₁, hγ₁⟩ :=
    exists_inner_run_k3 1 0 2 (by decide) (by decide) (by decide) (↑(3 : ℝ))
  obtain ⟨S₂, hrun₂, hterm₂, hγ₂⟩ :=
    exists_inner_run_k3 2 0 1 (by decide) (by decide) (by decide) (↑(3 : ℝ))
  let O₁ : OuterState (Fin 3) := { X := {0}, V_active := Set.univ, γ := S₀.γ }
  let O₂ : OuterState (Fin 3) := { X := {1, 0}, V_active := Set.univ, γ := S₁.γ }
  let O₃ : OuterState (Fin 3) := { X := {2, 1, 0}, V_active := Set.univ, γ := S₂.γ }
  have hO₁ : IsOuterLoopStepNoDiscard k3Graph k3Weight (OuterState.init (Fin 3)) O₁ 0 S₀ :=
    ⟨Set.mem_univ 0, Set.notMem_empty 0, by simp [O₁], hrun₀, hterm₀, rfl, rfl⟩
  have hO₂ : IsOuterLoopStepNoDiscard k3Graph k3Weight O₁ O₂ 1 S₁ := by
    refine ⟨Set.mem_univ 1, by simp [O₁], rfl, ?_, hterm₁, rfl, rfl⟩
    have hγ₀_eq : O₁.γ = ↑(3 : ℝ) := by simp [O₁, hγ₀]
    rwa [hγ₀_eq]
  have hO₃ : IsOuterLoopStepNoDiscard k3Graph k3Weight O₂ O₃ 2 S₂ := by
    refine ⟨Set.mem_univ 2, by simp [O₂], rfl, ?_, hterm₂, rfl, rfl⟩
    have hγ₁_eq : O₂.γ = ↑(3 : ℝ) := by simp [O₂, hγ₁]
    rwa [hγ₁_eq]
  have hreach := OuterLoopNoDiscardReachable.step
    (OuterLoopNoDiscardReachable.step
      (OuterLoopNoDiscardReachable.step (OuterLoopNoDiscardReachable.refl _) hO₁) hO₂) hO₃
  have hdone : O₃.V_active ⊆ O₃.X := by
    intro v _
    fin_cases v <;> simp [O₃]
  have hγ₃ : O₃.γ = ↑(3 : ℝ) := by simp [O₃, hγ₂]
  exact ⟨k3Graph, k3Weight, O₃, k3Triangle, k3Graph_connected, k3Graph_isPosEdgeWeight,
    k3Triangle_isMWC, hreach, hdone, hγ₃⟩

/-! ### Outer-Loop Termination and Non-Vacuity for Vertex Exclusion -/

/-- Termination characterization for exact Algorithm 1: once $V_{\mathrm{active}} \subseteq X$,
no further outer-loop step can be taken. -/
theorem not_isAlgo1OuterStep_of_subset {G : SimpleGraph V} {w : V → V → ℝ}
    {O : OuterState V} (hdone : O.V_active ⊆ O.X) :
    ¬ ∃ O' x S, IsAlgo1OuterStep G w O O' x S := by
  rintro ⟨_, x, _, h⟩
  exact h.x_not_mem_X (hdone h.x_mem_active)

/-- Termination characterization for the core no-discard outer loop: once
$V_{\mathrm{active}} \subseteq X$, no further outer-loop step can be taken. -/
theorem not_isOuterLoopStepNoDiscard_of_subset {G : SimpleGraph V} {w : V → V → ℝ}
    {O : OuterState V} (hdone : O.V_active ⊆ O.X) :
    ¬ ∃ O' x S, IsOuterLoopStepNoDiscard G w O O' x S := by
  rintro ⟨_, x, _, h⟩
  exact h.x_not_mem_X (hdone h.x_mem_active)

/-- Existential form of overall correctness for the core no-discard outer loop on a finite
cyclic graph under nonnegative symmetric edge weights: upon termination ($V_{\mathrm{active}}
\subseteq X$), there exists an MWC $c^*$ such that
$\gamma = \uparrow\ell(c^*) = \uparrow\mathrm{mwcLength}(G, w)$. -/
theorem exists_isMWC_of_overall_correctness_no_discard_of_nonneg [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleCycle G)) {w : V → V → ℝ}
    (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) (hw_symm : ∀ a b, w a b = w b a)
    {O : OuterState V} (hreach : OuterLoopNoDiscardReachable G w (OuterState.init V) O)
    (hdone : O.V_active ⊆ O.X) :
    ∃ c_star : SimpleCycle G,
      IsMWC G w c_star ∧ O.γ = ↑(cycleLength w c_star) ∧ O.γ = ↑(mwcLength G w) := by
  obtain ⟨c_star, hc_star⟩ := exists_isMWC (G := G) hne w
  exact ⟨c_star, hc_star,
    thm_overall_correctness_no_discard_of_nonneg hw_nn hw_symm hreach hdone hc_star⟩

/-- Existential form of overall correctness for the core no-discard outer loop on a finite
cyclic graph: positive symmetric edge-weight specialization of
`exists_isMWC_of_overall_correctness_no_discard_of_nonneg`. -/
theorem exists_isMWC_of_overall_correctness_no_discard [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleCycle G)) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {O : OuterState V}
    (hreach : OuterLoopNoDiscardReachable G w (OuterState.init V) O)
    (hdone : O.V_active ⊆ O.X) :
    ∃ c_star : SimpleCycle G,
      IsMWC G w c_star ∧ O.γ = ↑(cycleLength w c_star) ∧ O.γ = ↑(mwcLength G w) :=
  exists_isMWC_of_overall_correctness_no_discard_of_nonneg hne
    (fun _ _ h ↦ hw.nonneg h) hw.symm hreach hdone

private abbrev k4Graph : SimpleGraph (Fin 4) := ⊤

private def k4Weight (u v : Fin 4) : ℝ :=
  if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 10
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 2
  else 1

private lemma k4Weight_symm (u v : Fin 4) : k4Weight u v = k4Weight v u := by
  simp only [k4Weight]
  by_cases h1 : (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  · have h1' : (v = 1 ∧ u = 3) ∨ (v = 3 ∧ u = 1) := by tauto
    simp [h1, h1']
  · have h1' : ¬ ((v = 1 ∧ u = 3) ∨ (v = 3 ∧ u = 1)) := by tauto
    by_cases h2 : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
    · have h2' : (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 2) := by tauto
      simp [h1, h1', h2, h2']
    · have h2' : ¬ ((v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 2)) := by tauto
      simp [h1, h1', h2, h2']

private lemma k4Weight_ge_one (u v : Fin 4) : (1 : ℝ) ≤ k4Weight u v := by
  simp only [k4Weight]
  split_ifs <;> norm_num

private lemma k4Graph_connected : k4Graph.Connected :=
  ⟨fun a b ↦ if h : a = b then h ▸ Reachable.refl a else ⟨Walk.cons h Walk.nil⟩⟩

private lemma k4Graph_isPosEdgeWeight : k4Graph.IsPosEdgeWeight k4Weight :=
  ⟨fun u v _ ↦ lt_of_lt_of_le zero_lt_one (k4Weight_ge_one u v), k4Weight_symm⟩

private lemma k4Weight_sym2_ge_one (e : Sym2 (Fin 4)) :
    (1 : ℝ) ≤ SimpleGraph.sym2EdgeWeight k4Weight e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.sym2EdgeWeight_mk k4Weight_symm]
    exact k4Weight_ge_one a b

private lemma k4Weight_sym2_ge_two_of_mem_three {e : Sym2 (Fin 4)}
    (h3 : (3 : Fin 4) ∈ e) (hnd : ¬ e.IsDiag) (hne : e ≠ s((0 : Fin 4), (3 : Fin 4))) :
    (2 : ℝ) ≤ SimpleGraph.sym2EdgeWeight k4Weight e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.sym2EdgeWeight_mk k4Weight_symm]
    simp only [Sym2.mk_isDiag_iff] at hnd
    simp only [Sym2.mem_iff] at h3
    fin_cases a <;> fin_cases b <;> simp_all [k4Weight] <;> norm_num

private lemma k4Graph_three_le_cycleLength (C : SimpleCycle k4Graph) :
    (3 : ℝ) ≤ cycleLength k4Weight C := by
  have hcard : (3 : ℝ) ≤ (C.edges.card : ℝ) := by exact_mod_cast C.three_le_length
  have hsum : (C.edges.card : ℝ) ≤ ∑ e ∈ C.edges, SimpleGraph.sym2EdgeWeight k4Weight e := by
    calc (C.edges.card : ℝ) = ∑ _e ∈ C.edges, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ C.edges, SimpleGraph.sym2EdgeWeight k4Weight e :=
        Finset.sum_le_sum fun e _ ↦ k4Weight_sym2_ge_one e
  rw [cycleLength_def]
  exact hcard.trans hsum

private def k4TriangleWalk (x a b : Fin 4) (hxa : x ≠ a) (hab : a ≠ b) (hxb : x ≠ b) :
    k4Graph.Walk x x :=
  Walk.cons hxa (Walk.cons hab (Walk.cons hxb.symm Walk.nil))

private lemma k4TriangleWalk_isCycle (x a b : Fin 4) (hxa : x ≠ a) (hab : a ≠ b) (hxb : x ≠ b) :
    (k4TriangleWalk x a b hxa hab hxb).IsCycle := by
  have hp : (Walk.cons hab (Walk.cons hxb.symm Walk.nil) : k4Graph.Walk a x).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hab, hxa.symm⟩, hxb.symm⟩
  have hnot :
      s(x, a) ∉ (Walk.cons hab (Walk.cons hxb.symm Walk.nil) : k4Graph.Walk a x).edges := by
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩))
    · exact hxa rfl
    · exact hxb rfl
    · exact hxb rfl
    · exact hab rfl
  exact Path.cons_isCycle ⟨_, hp⟩ hxa hnot

private def k4Triangle012 : SimpleCycle k4Graph :=
  SimpleGraph.SimpleCycle.ofWalk
    (k4TriangleWalk 0 1 2 (by decide) (by decide) (by decide))
    (k4TriangleWalk_isCycle 0 1 2 (by decide) (by decide) (by decide))

private def k4Triangle023 : SimpleCycle k4Graph :=
  SimpleGraph.SimpleCycle.ofWalk
    (k4TriangleWalk 0 2 3 (by decide) (by decide) (by decide))
    (k4TriangleWalk_isCycle 0 2 3 (by decide) (by decide) (by decide))

private lemma k4Triangle012_length : cycleLength k4Weight k4Triangle012 = 3 := by
  rw [k4Triangle012, cycleLength_ofWalk k4Weight_symm, k4TriangleWalk]
  simp only [Walk.weight_cons, Walk.weight_nil, k4Weight]
  norm_num

private lemma k4Triangle023_length : cycleLength k4Weight k4Triangle023 = 4 := by
  rw [k4Triangle023, cycleLength_ofWalk k4Weight_symm, k4TriangleWalk]
  simp only [Walk.weight_cons, Walk.weight_nil, k4Weight]
  norm_num

private lemma k4Graph_one_le_weightedDist_of_ne {x y : Fin 4} (hxy : x ≠ y) :
    (1 : ℝ) ≤ k4Graph.weightedDist k4Weight x y := by
  have hw_nn : ∀ ⦃a b : Fin 4⦄, k4Graph.Adj a b → 0 ≤ k4Weight a b :=
    fun _ _ h ↦ k4Graph_isPosEdgeWeight.nonneg h
  rw [weightedDist_eq_sInf_isPath hw_nn x y]
  have hp1 : (Walk.cons hxy Walk.nil : k4Graph.Walk x y).IsPath := by
    rw [Walk.isPath_def]
    simp [hxy]
  refine le_csInf ⟨k4Weight x y, Walk.cons hxy Walk.nil, hp1, by simp⟩ ?_
  rintro _ ⟨p, _, rfl⟩
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ v _ hadj q =>
    rw [Walk.weight_cons]
    have hq := q.weight_nonneg hw_nn
    have h1 := k4Weight_ge_one x v
    linarith

private lemma k4Graph_four_le_compositeDistToCycle (C : SimpleCycle k4Graph) :
    (4 : ℝ) ≤ compositeDistToCycle k4Graph k4Weight 3 C := by
  have hw_nn : ∀ ⦃a b : Fin 4⦄, k4Graph.Adj a b → 0 ≤ k4Weight a b :=
    fun _ _ h ↦ k4Graph_isPosEdgeWeight.nonneg h
  rw [compositeDistToCycle_def]
  by_cases h3 : (3 : Fin 4) ∈ cycleVertices C
  · have hcard2 : (C.edges.filter fun e ↦ (3 : Fin 4) ∈ e).card = 2 :=
      C.card_edges_incident_of_mem ((mem_cycleVertices_iff C 3).mp h3)
    have hgt1 : 1 < (C.edges.filter fun e ↦ (3 : Fin 4) ∈ e).card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hgt1
    have hex : ∃ e₀ ∈ C.edges, (3 : Fin 4) ∈ e₀ ∧ e₀ ≠ s((0 : Fin 4), (3 : Fin 4)) := by
      rw [Finset.mem_filter] at he₁ he₂
      by_cases h1 : e₁ = s((0 : Fin 4), (3 : Fin 4))
      · exact ⟨e₂, he₂.1, he₂.2, fun h2 ↦ hne12 (h1.trans h2.symm)⟩
      · exact ⟨e₁, he₁.1, he₁.2, h1⟩
    obtain ⟨e₀, he₀, he₀3, he₀ne⟩ := hex
    have hge2 : (2 : ℝ) ≤ SimpleGraph.sym2EdgeWeight k4Weight e₀ :=
      k4Weight_sym2_ge_two_of_mem_three he₀3 (C.not_isDiag_of_mem_edges he₀) he₀ne
    have hlen4 : (4 : ℝ) ≤ cycleLength k4Weight C := by
      rw [cycleLength_def, ← Finset.add_sum_erase _ _ he₀]
      have herase_card : 2 ≤ (C.edges.erase e₀).card := by
        rw [Finset.card_erase_of_mem he₀]
        have h3len : 3 ≤ C.edges.card := C.three_le_length
        omega
      have herase_sum :
          (2 : ℝ) ≤ ∑ e ∈ C.edges.erase e₀, SimpleGraph.sym2EdgeWeight k4Weight e := by
        calc (2 : ℝ) ≤ ((C.edges.erase e₀).card : ℝ) := by exact_mod_cast herase_card
          _ = ∑ _e ∈ C.edges.erase e₀, (1 : ℝ) := by simp
          _ ≤ ∑ e ∈ C.edges.erase e₀, SimpleGraph.sym2EdgeWeight k4Weight e :=
            Finset.sum_le_sum fun e _ ↦ k4Weight_sym2_ge_one e
      linarith
    have hd_nn : 0 ≤ distToCycle k4Graph k4Weight 3 C := distToCycle_nonneg hw_nn 3 C
    linarith
  · have hd1 : (1 : ℝ) ≤ distToCycle k4Graph k4Weight 3 C := by
      rw [distToCycle_def]
      obtain ⟨v₀, hv₀⟩ := cycleVertices_nonempty C
      refine le_csInf ⟨k4Graph.weightedDist k4Weight 3 v₀, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv3 : (3 : Fin 4) ≠ v := fun h ↦ h3 (h ▸ hv)
      exact k4Graph_one_le_weightedDist_of_ne hv3
    have hlen3 : (3 : ℝ) ≤ cycleLength k4Weight C := k4Graph_three_le_cycleLength C
    linarith

/-- Non-vacuity witness for `thm_exclude_vertices_of_connected` / `thm_exclude_vertices_of_delta_le`
on $K_4$ with positive symmetric edge weights: the triangle $(0, 1, 2)$ is an MWC of length $3$,
the triangle $(0, 2, 3)$ of length $4 > 3$ attains the global composite distance $d^+(3) = 4$,
and vertex $z = 3$ satisfies $d(3, 3) \le d(3, c)$ with $3 \notin \mathrm{vertices}(c^*)$. -/
theorem nonvacuity_thm_exclude_vertices :
    ∃ (G : SimpleGraph (Fin 4)) (w : Fin 4 → Fin 4 → ℝ) (j z : Fin 4)
      (c c_star : SimpleCycle G),
      G.Connected ∧
      G.IsPosEdgeWeight w ∧
      IsMWC G w c_star ∧
      cycleLength w c_star < cycleLength w c ∧
      compositeDist G w j = distToCycle G w j c + cycleLength w c ∧
      G.weightedDist w j z ≤ distToCycle G w j c ∧
      z ∉ cycleVertices c_star := by
  have hw_nn : ∀ ⦃a b : Fin 4⦄, k4Graph.Adj a b → 0 ≤ k4Weight a b :=
    fun _ _ h ↦ k4Graph_isPosEdgeWeight.nonneg h
  have hc_star_mwc : IsMWC k4Graph k4Weight k4Triangle012 := by
    rw [isMWC_iff]
    intro C
    rw [k4Triangle012_length]
    exact k4Graph_three_le_cycleLength C
  have hlt : cycleLength k4Weight k4Triangle012 < cycleLength k4Weight k4Triangle023 := by
    rw [k4Triangle012_length, k4Triangle023_length]
    norm_num
  have h3_mem_c : (3 : Fin 4) ∈ cycleVertices k4Triangle023 := by
    rw [k4Triangle023, mem_cycleVertices_ofWalk_iff]
    simp [k4TriangleWalk]
  have h3_not_mem_star : (3 : Fin 4) ∉ cycleVertices k4Triangle012 := by
    rw [k4Triangle012, mem_cycleVertices_ofWalk_iff]
    simp [k4TriangleWalk]
  have hd_zero : distToCycle k4Graph k4Weight 3 k4Triangle023 = 0 :=
    distToCycle_eq_zero_of_mem hw_nn h3_mem_c
  have hcomp_eq :
      compositeDist k4Graph k4Weight 3 =
        distToCycle k4Graph k4Weight 3 k4Triangle023 + cycleLength k4Weight k4Triangle023 := by
    rw [← compositeDistToCycle_def]
    refine le_antisymm (compositeDist_le_compositeDistToCycle hw_nn 3 k4Triangle023) ?_
    rw [compositeDistToCycle_def, hd_zero, k4Triangle023_length, zero_add, compositeDist_def]
    refine le_csInf ⟨compositeDistToCycle k4Graph k4Weight 3 k4Triangle023, k4Triangle023, rfl⟩ ?_
    rintro _ ⟨C, rfl⟩
    exact k4Graph_four_le_compositeDistToCycle C
  have hdist_le :
      k4Graph.weightedDist k4Weight 3 3 ≤ distToCycle k4Graph k4Weight 3 k4Triangle023 := by
    rw [k4Graph.weightedDist_self hw_nn 3, hd_zero]
  exact ⟨k4Graph, k4Weight, 3, 3, k4Triangle023, k4Triangle012, k4Graph_connected,
    k4Graph_isPosEdgeWeight, hc_star_mwc, hlt, hcomp_eq, hdist_le, h3_not_mem_star⟩

end Papers.arxiv_2512_01049
