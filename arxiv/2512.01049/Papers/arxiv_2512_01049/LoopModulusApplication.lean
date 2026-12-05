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

public import Papers.arxiv_2512_01049.OuterLoopAndCorrectness

/-!
# Section 4: Application — Accelerating Loop Modulus Computation

This module formalizes Section 4 of H. Shakeri, T. Amtoft,
B. Moradi-Jamei, N. Albin, and P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum Weight
Cycles in Mining Cyclic Graph Topologies* (`arXiv:2512.01049v1`).

## Main declarations

- **Section 4.1 (`\label{subsec:modulus_algo_bottleneck}`, Equations (18)–(19))**:
  `modulusEnergy`, `rhoLength`, `rhoLength_eq_sum_edges`, `IsModulusFeasible`,
  `isModulusFeasible_const_one`, `loopModulus2` (Equation (18) `\label{eq:modulus_primal}`),
  `loopModulus2_empty`, `loopModulus2_mono`, `exists_optimal_isModulusFeasible`,
  `IsViolatedCycle` (Equation (19) `\label{eq:rho_length_violation}`),
  `nonvacuity_loopModulus2_k3`.
- **Section 4.2 (`\label{subsec:algo1_for_constraints}`, Iterative Constraint Generation &
  Bottleneck Equivalence)**:
  `isMWC_minimizes_rhoLength`, `exists_violatedCycle_iff_mwcLength_lt`,
  `exists_violatedCycle_of_algo1_no_discard`, `loopModulus2_eq_of_no_violation`,
  `loopModulus2_le_div_sq_of_no_eps_violation`.
- **Section 4.3 (`\label{subsec:pruning_heuristic}`, Induced Subgraph Cycle Lifting)**:
  `liftInducedCycle`, `liftInducedCycle_edges`, `rhoLength_liftInducedCycle`,
  `isViolatedCycle_liftInducedCycle_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

variable {V : Type*}

/-! ### Section 4.1: Loop Modulus Primal Formulation (Equations (18)–(19)) -/

/-- Quadratic energy $\sum_{e \in E(G)} \rho(e)^2$ of an edge density $\rho : \mathrm{Sym2}\ V \to
\mathbb{R}$ in the primal 2-Modulus quadratic program (Equation (18)). -/
def modulusEnergy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, (ρ e) ^ 2

lemma modulusEnergy_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Sym2 V → ℝ) :
    modulusEnergy G ρ = ∑ e ∈ G.edgeFinset, (ρ e) ^ 2 := rfl

/-- The quadratic energy $\sum_{e \in E(G)} \rho(e)^2$ is always nonnegative. -/
theorem modulusEnergy_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Sym2 V → ℝ) : 0 ≤ modulusEnergy G ρ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The quadratic energy of the zero density $\rho = 0$ is $0$. -/
@[simp]
theorem modulusEnergy_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    modulusEnergy G (fun _ ↦ 0) = 0 := by
  simp [modulusEnergy]

/-- Quadratic energy under scalar rescaling:
$\mathcal{E}_2(c \cdot \rho) = c^2 \mathcal{E}_2(\rho)$. -/
theorem modulusEnergy_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (ρ : Sym2 V → ℝ) :
    modulusEnergy G (fun e ↦ c * ρ e) = c ^ 2 * modulusEnergy G ρ := by
  simp only [modulusEnergy, mul_pow, ← Finset.mul_sum]

/-- Equation (19): the $\rho$-length
$l_\rho(\gamma) = \sum_{e \in \gamma} \rho(e)$ of a simple cycle $\gamma \in \mathscr{C}$ under an
edge density $\rho : \mathrm{Sym2}\ V \to \mathbb{R}$. -/
noncomputable def rhoLength {G : SimpleGraph V} (ρ : Sym2 V → ℝ) (γ : SimpleCycle G) : ℝ :=
  cycleLength (fun u v ↦ ρ s(u, v)) γ

lemma rhoLength_def {G : SimpleGraph V} (ρ : Sym2 V → ℝ) (γ : SimpleCycle G) :
    rhoLength ρ γ = cycleLength (fun u v ↦ ρ s(u, v)) γ := rfl

/-- The $\rho$-length of a simple cycle equals the direct edge-set sum
$\sum_{e \in \gamma.\mathrm{edges}} \rho(e)$. -/
theorem rhoLength_eq_sum_edges {G : SimpleGraph V} (ρ : Sym2 V → ℝ) (γ : SimpleCycle G) :
    rhoLength ρ γ = ∑ e ∈ γ.edges, ρ e := by
  rw [rhoLength_def, cycleLength_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => exact SimpleGraph.sym2EdgeWeight_mk (fun _ _ ↦ by rw [Sym2.eq_swap]) a b

/-- The $\rho$-length of a simple cycle scales linearly under positive scalar multiplication of
$\rho$. -/
theorem rhoLength_smul {G : SimpleGraph V} (c : ℝ) (ρ : Sym2 V → ℝ) (γ : SimpleCycle G) :
    rhoLength (fun e ↦ c * ρ e) γ = c * rhoLength ρ γ := by
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      p.weight (fun a b ↦ c * ρ s(a, b)) = c * p.weight (fun a b ↦ ρ s(a, b)) := by
    intro u v p
    induction p with
    | nil => simp
    | cons _ _ ih =>
      simp only [Walk.weight_cons, ih]
      ring
  obtain ⟨u, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [rhoLength_def, rhoLength_def,
    cycleLength_ofWalk (fun _ _ ↦ by rw [Sym2.eq_swap]),
    cycleLength_ofWalk (fun _ _ ↦ by rw [Sym2.eq_swap])]
  exact hwalk w

/-- Feasibility of an edge density $\rho : \mathrm{Sym2}\ V \to \mathbb{R}$ for the 2-Modulus
primal problem (Equation (18)) on a family of simple cycles
$L \subseteq \mathscr{C}$: $\rho(e) \ge 0$ on all edges $e \in E(G)$ and $l_\rho(\gamma) \ge 1$ for
all $\gamma \in L$. -/
def IsModulusFeasible (G : SimpleGraph V) (L : Set (SimpleCycle G))
    (ρ : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeSet, 0 ≤ ρ e) ∧ (∀ γ ∈ L, 1 ≤ rhoLength ρ γ)

lemma isModulusFeasible_def (G : SimpleGraph V) (L : Set (SimpleCycle G))
    (ρ : Sym2 V → ℝ) :
    IsModulusFeasible G L ρ =
      ((∀ e ∈ G.edgeSet, 0 ≤ ρ e) ∧ (∀ γ ∈ L, 1 ≤ rhoLength ρ γ)) := rfl

/-- The constant unit density $\rho(e) = 1$ is feasible for every family $L \subseteq \mathscr{C}$
of simple cycles (since every simple cycle has combinatorial length at least $3 \ge 1$). -/
theorem isModulusFeasible_const_one (G : SimpleGraph V) (L : Set (SimpleCycle G)) :
    IsModulusFeasible G L (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ zero_le_one, fun γ _ ↦ ?_⟩
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      p.weight (fun _ _ : V ↦ (1 : ℝ)) = (p.length : ℝ) := by
    intro u v p
    induction p with
    | nil => simp
    | cons _ _ ih =>
      simp only [Walk.weight_cons, Walk.length_cons, ih]
      push_cast
      ring
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [rhoLength_def, cycleLength_ofWalk (fun _ _ ↦ rfl), hwalk]
  have h3 : (3 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hc.three_le_length
  linarith

/-- **Equation (18)**: the 2-Modulus
$\mathrm{Mod}_2(L) = \inf_{\rho \ge 0} \{ \sum_{e \in E} \rho(e)^2 \mid \forall \gamma \in L,\;
l_\rho(\gamma) \ge 1 \}$ of a family of simple loops $L \subseteq \mathscr{C}$. -/
noncomputable def loopModulus2 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) : ℝ :=
  sInf (modulusEnergy G '' {ρ : Sym2 V → ℝ | IsModulusFeasible G L ρ})

lemma loopModulus2_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) :
    loopModulus2 G L =
      sInf (modulusEnergy G '' {ρ : Sym2 V → ℝ | IsModulusFeasible G L ρ}) := rfl

private lemma bddBelow_loopModulus2_set [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) :
    BddBelow (modulusEnergy G '' {ρ : Sym2 V → ℝ | IsModulusFeasible G L ρ}) :=
  ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact modulusEnergy_nonneg G ρ⟩

/-- For any feasible density $\rho$ for $L$, $\mathrm{Mod}_2(L) \le \mathcal{E}_2(\rho)$. -/
theorem loopModulus2_le_of_isModulusFeasible [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : Set (SimpleCycle G)} {ρ : Sym2 V → ℝ}
    (hρ : IsModulusFeasible G L ρ) :
    loopModulus2 G L ≤ modulusEnergy G ρ :=
  csInf_le (bddBelow_loopModulus2_set G L) ⟨ρ, hρ, rfl⟩

/-- The 2-Modulus $\mathrm{Mod}_2(L)$ is always nonnegative. -/
theorem loopModulus2_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set (SimpleCycle G)) : 0 ≤ loopModulus2 G L :=
  Real.sInf_nonneg fun _ ⟨ρ, _, h⟩ ↦ h ▸ modulusEnergy_nonneg G ρ

/-- **Algorithm 2, Line 2**: when the loop family is empty
($L = \emptyset$), $\rho = 0$ is feasible and $\mathrm{Mod}_2(\emptyset) = 0$. -/
@[simp]
theorem loopModulus2_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    loopModulus2 G ∅ = 0 := by
  refine le_antisymm ?_ (loopModulus2_nonneg G ∅)
  have h0 : IsModulusFeasible G ∅ (fun _ ↦ 0) := ⟨fun _ _ ↦ le_rfl, by simp⟩
  exact (loopModulus2_le_of_isModulusFeasible G h0).trans_eq (modulusEnergy_zero G)

/-- **Subset Monotonicity of 2-Modulus (Algorithm 2 Constraint Addition, Section 4.1)**:
if $L_1 \subseteq L_2 \subseteq \mathscr{C}$, then $\mathrm{Mod}_2(L_1) \le \mathrm{Mod}_2(L_2)$. -/
theorem loopModulus2_mono [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L₁ L₂ : Set (SimpleCycle G)} (hsub : L₁ ⊆ L₂) :
    loopModulus2 G L₁ ≤ loopModulus2 G L₂ := by
  refine csInf_le_csInf (bddBelow_loopModulus2_set G L₁)
    ⟨modulusEnergy G (fun _ ↦ 1), (fun _ ↦ 1), isModulusFeasible_const_one G L₂, rfl⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hsub hγ)⟩, rfl⟩

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) =
        (fun x ↦ g a x + ∑ i ∈ s, g i x) := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Attainment of the Equation (18) Minimum**: on any finite graph
$G$ and any loop family $L \subseteq \mathscr{C}$, there exists a feasible density
$\rho^* \ge 0$ attaining the infimum $\mathcal{E}_2(\rho^*) = \mathrm{Mod}_2(L)$. -/
theorem exists_optimal_isModulusFeasible [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : Set (SimpleCycle G)) :
    ∃ ρ_star : Sym2 V → ℝ,
      IsModulusFeasible G L ρ_star ∧ modulusEnergy G ρ_star = loopModulus2 G L := by
  classical
  let M : ℝ := (G.edgeFinset.card : ℝ) + 1
  have h1_le_M : (1 : ℝ) ≤ M := by
    have hcard_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  let K : Set (G.edgeFinset → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) M)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let cycleSum (γ : SimpleCycle G) (f : G.edgeFinset → ℝ) : ℝ :=
    ∑ e ∈ γ.edges.attach, f ⟨e.1, G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet e.2)⟩
  have hcycleSum_cont : ∀ γ : SimpleCycle G, Continuous (cycleSum γ) := fun γ ↦
    continuous_sum_finset γ.edges.attach _ fun _ _ ↦ continuous_apply _
  let C : Set (G.edgeFinset → ℝ) := ⋂ γ ∈ L, cycleSum γ ⁻¹' Set.Ici (1 : ℝ)
  have hC_closed : IsClosed C :=
    isClosed_biInter fun γ _ ↦ isClosed_Ici.preimage (hcycleSum_cont γ)
  let F : Set (G.edgeFinset → ℝ) := K ∩ C
  have hF_compact : IsCompact F :=
    hK_compact.of_isClosed_subset (hK_compact.isClosed.inter hC_closed) Set.inter_subset_left
  let f_one : G.edgeFinset → ℝ := fun _ ↦ 1
  have hf_one_mem : f_one ∈ F := by
    refine ⟨fun _ _ ↦ ⟨zero_le_one, h1_le_M⟩, Set.mem_biInter fun γ _ ↦ ?_⟩
    change (1 : ℝ) ≤ ∑ _e ∈ γ.edges.attach, (1 : ℝ)
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
    have h3 : (3 : ℝ) ≤ (γ.edges.card : ℝ) := by exact_mod_cast γ.three_le_length
    linarith
  let energy : (G.edgeFinset → ℝ) → ℝ := fun f ↦ ∑ e : G.edgeFinset, (f e) ^ 2
  have henergy_cont : Continuous energy :=
    continuous_sum_finset Finset.univ _ fun e _ ↦ (continuous_apply e).pow 2
  obtain ⟨f_star, hf_star_mem, hf_star_min⟩ :=
    hF_compact.exists_isMinOn ⟨f_one, hf_one_mem⟩ henergy_cont.continuousOn
  let ρ_star : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then f_star ⟨e, he⟩ else 0
  have hextend_energy : ∀ (f : G.edgeFinset → ℝ),
      modulusEnergy G (fun e ↦ if he : e ∈ G.edgeFinset then f ⟨e, he⟩ else 0) = energy f := by
    intro f
    rw [modulusEnergy_def, ← Finset.sum_attach (s := G.edgeFinset)]
    have hcongr :
        (∑ e ∈ G.edgeFinset.attach,
          (if he : e.1 ∈ G.edgeFinset then f ⟨e.1, he⟩ else 0) ^ 2) =
          ∑ e ∈ G.edgeFinset.attach, (f e) ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ by rw [dite_eq_left e.2]
    rw [hcongr]
    simp [energy, Finset.univ_eq_attach]
  have hextend_rhoLength : ∀ (f : G.edgeFinset → ℝ) (γ : SimpleCycle G),
      rhoLength (fun e ↦ if he : e ∈ G.edgeFinset then f ⟨e, he⟩ else 0) γ = cycleSum γ f := by
    intro f γ
    rw [rhoLength_eq_sum_edges, ← Finset.sum_attach (s := γ.edges)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [dite_eq_left (G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet e.2))]
  have hρ_star_feas : IsModulusFeasible G L ρ_star := by
    refine ⟨fun e he ↦ ?_, fun γ hγ ↦ ?_⟩
    · have he' : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
      simp only [ρ_star, dite_eq_left he']
      exact (hf_star_mem.1 ⟨e, he'⟩ (Set.mem_univ _)).1
    · rw [hextend_rhoLength f_star γ]
      exact Set.mem_iInter₂.mp hf_star_mem.2 γ hγ
  have hle_loop : loopModulus2 G L ≤ modulusEnergy G ρ_star :=
    loopModulus2_le_of_isModulusFeasible G hρ_star_feas
  have hloop_ge : modulusEnergy G ρ_star ≤ loopModulus2 G L := by
    rw [loopModulus2_def]
    refine le_csInf ⟨modulusEnergy G ρ_star, ρ_star, hρ_star_feas, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    by_cases hcard : modulusEnergy G ρ ≤ (G.edgeFinset.card : ℝ)
    · let f : G.edgeFinset → ℝ := fun e ↦ ρ e.1
      have hf_K : f ∈ K := by
        intro e _
        have hnn : 0 ≤ f e := hρ.1 e.1 (G.mem_edgeFinset.mp e.2)
        have hsq_le_sum : (f e) ^ 2 ≤ modulusEnergy G ρ := by
          rw [modulusEnergy_def]
          exact Finset.single_le_sum (f := fun e' ↦ (ρ e') ^ 2) (fun _ _ ↦ sq_nonneg _) e.2
        have hcard_le_Msq : (G.edgeFinset.card : ℝ) ≤ M ^ 2 := by
          have hcard_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hsq_le_Msq : (f e) ^ 2 ≤ M ^ 2 := (hsq_le_sum.trans hcard).trans hcard_le_Msq
        have hle_M : f e ≤ M := by nlinarith
        exact ⟨hnn, hle_M⟩
      have hf_C : f ∈ C := by
        refine Set.mem_biInter fun γ hγ ↦ ?_
        change (1 : ℝ) ≤ cycleSum γ f
        have hsum_eq : cycleSum γ f = rhoLength ρ γ := by
          rw [rhoLength_eq_sum_edges, ← Finset.sum_attach (s := γ.edges)]
        rw [hsum_eq]
        exact hρ.2 γ hγ
      have hmin := hf_star_min ⟨hf_K, hf_C⟩
      have hf_energy : energy f = modulusEnergy G ρ := by
        rw [modulusEnergy_def, ← Finset.sum_attach (s := G.edgeFinset)]
        simp [energy, f, Finset.univ_eq_attach]
      rw [hextend_energy f_star]
      exact hmin.trans_eq hf_energy
    · push Not at hcard
      have hf_one_energy : energy f_one = (G.edgeFinset.card : ℝ) := by
        simp [energy, f_one]
      have hmin := hf_star_min hf_one_mem
      rw [hextend_energy f_star]
      exact (hmin.trans_eq hf_one_energy).trans hcard.le
  exact ⟨ρ_star, hρ_star_feas, le_antisymm hloop_ge hle_loop⟩

/-- **Equation (19)**: a simple cycle $\gamma \in \mathscr{C}$
violates the loop-modulus constraint for current density $\rho$ at tolerance
$\epsilon_{\mathrm{tol}}$ if $l_\rho(\gamma) < 1 - \epsilon_{\mathrm{tol}}$. -/
def IsViolatedCycle {G : SimpleGraph V} (ρ : Sym2 V → ℝ) (ε_tol : ℝ)
    (γ : SimpleCycle G) : Prop :=
  rhoLength ρ γ < 1 - ε_tol

lemma isViolatedCycle_def {G : SimpleGraph V} (ρ : Sym2 V → ℝ) (ε_tol : ℝ)
    (γ : SimpleCycle G) :
    IsViolatedCycle ρ ε_tol γ = (rhoLength ρ γ < 1 - ε_tol) := rfl

lemma isViolatedCycle_iff {G : SimpleGraph V} (ρ : Sym2 V → ℝ) (ε_tol : ℝ)
    (γ : SimpleCycle G) :
    IsViolatedCycle ρ ε_tol γ ↔ rhoLength ρ γ < 1 - ε_tol := Iff.rfl

/-! ### Section 4.2: Bottleneck Equivalence and Iterative Convergence Guarantees -/

/-- **Most-Violated Cycle Property (Section 4.1 Step 3, Equation (19))**: any Minimum Weight Cycle
$\gamma^*$ of $(G, \rho)$ minimizes the $\rho$-length $l_\rho(\gamma)$ over all simple cycles
$\gamma \in \mathscr{C}$. -/
theorem isMWC_minimizes_rhoLength {G : SimpleGraph V} {ρ : Sym2 V → ℝ}
    {γ_star : SimpleCycle G} (hMWC : IsMWC G (fun u v ↦ ρ s(u, v)) γ_star) :
    ∀ γ : SimpleCycle G, rhoLength ρ γ_star ≤ rhoLength ρ γ := by
  intro γ
  rw [rhoLength_def, rhoLength_def]
  exact (isMWC_iff G (fun u v ↦ ρ s(u, v)) γ_star).mp hMWC γ

/-- **Section 4.2 Bottleneck Equivalence (`\label{subsec:algo1_for_constraints}`, lines 547–565)**:
on a finite non-acyclic graph $G$ with nonnegative density $\rho$, there exists a violating simple
cycle $\gamma \in \mathscr{C}$ satisfying Equation (19)
($l_\rho(\gamma) < 1 - \epsilon_{\mathrm{tol}}$) if and only if the Minimum Weight Cycle length of
$(G, \rho)$ satisfies $\mathrm{mwcLength}(G, \rho) < 1 - \epsilon_{\mathrm{tol}}$; moreover, any
MWC $\gamma^*$ of $(G, \rho)$ is a "most violated" cycle minimizing $l_\rho(\gamma)$ over
$\mathscr{C}$. -/
theorem exists_violatedCycle_iff_mwcLength_lt [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleCycle G)) {ρ : Sym2 V → ℝ}
    (hρ : ∀ e ∈ G.edgeSet, 0 ≤ ρ e) (ε_tol : ℝ) :
    (∃ γ : SimpleCycle G, IsViolatedCycle ρ ε_tol γ) ↔
      mwcLength G (fun u v ↦ ρ s(u, v)) < 1 - ε_tol := by
  have hw_nn : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ ρ s(u, v) :=
    fun _ _ h ↦ hρ _ (G.mem_edgeSet.mpr h)
  constructor
  · rintro ⟨γ, hγ⟩
    exact (mwcLength_le_length hw_nn γ).trans_lt hγ
  · intro hlt
    obtain ⟨γ_star, hγ_star⟩ := exists_isMWC (G := G) hne (fun u v ↦ ρ s(u, v))
    refine ⟨γ_star, ?_⟩
    rw [isViolatedCycle_iff, rhoLength_def, hγ_star.length_eq_mwcLength hw_nn]
    exact hlt

/-- **Algorithm 1 Constraint-Finding Equivalence**:
executing the core no-discard outer loop of Algorithm 1 on $(G, \rho)$ (with nonnegative density
$\rho$ on edges of a finite cyclic graph $G$) until termination ($V_{\mathrm{active}} \subseteq X$)
detects a violating cycle if and only if $O.\gamma < \uparrow(1 - \epsilon_{\mathrm{tol}})$, in
which
case every MWC $\gamma^*$ of $(G, \rho)$ violates the constraint at tolerance
$\epsilon_{\mathrm{tol}}$.
-/
theorem exists_violatedCycle_of_algo1_no_discard [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleCycle G)) {ρ : Sym2 V → ℝ}
    (hρ_nn : ∀ e ∈ G.edgeSet, 0 ≤ ρ e) {O : OuterState V}
    (hreach : OuterLoopNoDiscardReachable G (fun u v ↦ ρ s(u, v)) (OuterState.init V) O)
    (hdone : O.V_active ⊆ O.X) (ε_tol : ℝ) :
    (O.γ < ↑(1 - ε_tol) ↔ ∃ γ : SimpleCycle G, IsViolatedCycle ρ ε_tol γ) ∧
    (O.γ < ↑(1 - ε_tol) →
      ∀ γ_star : SimpleCycle G,
        IsMWC G (fun u v ↦ ρ s(u, v)) γ_star → IsViolatedCycle ρ ε_tol γ_star) := by
  have hw_nn : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ ρ s(u, v) :=
    fun _ _ h ↦ hρ_nn _ (G.mem_edgeSet.mpr h)
  have hw_symm : ∀ a b : V, ρ s(a, b) = ρ s(b, a) := fun _ _ ↦ by rw [Sym2.eq_swap]
  obtain ⟨_, _, _, hO_mwc⟩ :=
    exists_isMWC_of_overall_correctness_no_discard_of_nonneg hne hw_nn hw_symm hreach hdone
  refine ⟨?_, ?_⟩
  · rw [hO_mwc, WithTop.coe_lt_coe]
    exact (exists_violatedCycle_iff_mwcLength_lt hne hρ_nn ε_tol).symm
  · intro hlt γ_star hMWC
    have hO_eq :=
      (thm_overall_correctness_no_discard_of_nonneg hw_nn hw_symm hreach hdone hMWC).1
    rw [hO_eq, WithTop.coe_lt_coe] at hlt
    exact hlt

/-- **Exact Convergence Certificate for Iterative Loop Modulus (Section 4.1, Step 4)**:
if $L' \subseteq L$ is a working constraint subset and $\rho^*$ is an optimal feasible density for
$L'$ ($\mathcal{E}_2(\rho^*) = \mathrm{Mod}_2(L')$) that has no violating cycles in $L$ at tolerance
$\epsilon_{\mathrm{tol}} = 0$
($\forall \gamma \in L,\; \neg \mathrm{IsViolatedCycle}\ \rho^*\ 0\ \gamma$),
then $\rho^*$ is feasible and optimal for the full loop family $L$, and
$\mathrm{Mod}_2(L') = \mathrm{Mod}_2(L) = \mathcal{E}_2(\rho^*)$. -/
theorem loopModulus2_eq_of_no_violation [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L' L : Set (SimpleCycle G)} (hsub : L' ⊆ L) {ρ_star : Sym2 V → ℝ}
    (hfeas' : IsModulusFeasible G L' ρ_star)
    (hopt' : modulusEnergy G ρ_star = loopModulus2 G L')
    (hno_viol : ∀ γ ∈ L, ¬ IsViolatedCycle ρ_star 0 γ) :
    IsModulusFeasible G L ρ_star ∧
    loopModulus2 G L = loopModulus2 G L' ∧
    loopModulus2 G L = modulusEnergy G ρ_star := by
  have hfeasL : IsModulusFeasible G L ρ_star := by
    refine ⟨hfeas'.1, fun γ hγ ↦ ?_⟩
    have hnv := hno_viol γ hγ
    rw [isViolatedCycle_iff, sub_zero, not_lt] at hnv
    exact hnv
  have hle1 : loopModulus2 G L' ≤ loopModulus2 G L := loopModulus2_mono G hsub
  have hle2 : loopModulus2 G L ≤ loopModulus2 G L' :=
    (loopModulus2_le_of_isModulusFeasible G hfeasL).trans_eq hopt'
  have heq : loopModulus2 G L = loopModulus2 G L' := le_antisymm hle2 hle1
  exact ⟨hfeasL, heq, heq.trans hopt'.symm⟩

/-- **Tolerance Convergence Sandwich Bound for Iterative Loop Modulus
(Section 4.1, Equation (19))**: if $L' \subseteq L$, $0 \le \epsilon_{\mathrm{tol}} < 1$, and
$\rho$ is a nonnegative edge density with no $\epsilon_{\mathrm{tol}}$-violating cycles in $L$
($\forall \gamma \in L,\; \neg \mathrm{IsViolatedCycle}\ \rho\ \epsilon_{\mathrm{tol}}\ \gamma$),
then the rescaled density $\tilde{\rho} = (1 - \epsilon_{\mathrm{tol}})^{-1} \rho$ is feasible for
$L$ and $\mathrm{Mod}_2(L') \le \mathrm{Mod}_2(L) \le
\mathcal{E}_2(\rho) / (1 - \epsilon_{\mathrm{tol}})^2$. -/
theorem loopModulus2_le_div_sq_of_no_eps_violation [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L' L : Set (SimpleCycle G)} (hsub : L' ⊆ L)
    {ρ : Sym2 V → ℝ} (hρ_nn : ∀ e ∈ G.edgeSet, 0 ≤ ρ e)
    {ε_tol : ℝ} (hε : ε_tol < 1)
    (hno_viol : ∀ γ ∈ L, ¬ IsViolatedCycle ρ ε_tol γ) :
    IsModulusFeasible G L (fun e ↦ (1 - ε_tol)⁻¹ * ρ e) ∧
    loopModulus2 G L' ≤ loopModulus2 G L ∧
    loopModulus2 G L ≤ modulusEnergy G ρ / (1 - ε_tol) ^ 2 := by
  have hpos : 0 < 1 - ε_tol := sub_pos.mpr hε
  have hfeas : IsModulusFeasible G L (fun e ↦ (1 - ε_tol)⁻¹ * ρ e) := by
    refine ⟨fun e he ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hρ_nn e he), fun γ hγ ↦ ?_⟩
    have hnv := hno_viol γ hγ
    rw [isViolatedCycle_iff, not_lt] at hnv
    rw [rhoLength_smul, inv_mul_eq_div, one_le_div hpos]
    exact hnv
  have hbound : loopModulus2 G L ≤ modulusEnergy G ρ / (1 - ε_tol) ^ 2 := by
    refine (loopModulus2_le_of_isModulusFeasible G hfeas).trans_eq ?_
    rw [modulusEnergy_smul, inv_pow, inv_mul_eq_div]
  exact ⟨hfeas, loopModulus2_mono G hsub, hbound⟩

/-! ### Section 4.3: Induced Subgraph Cycle Lifting -/

/-- Lifts a simple cycle $\gamma$ in the induced subgraph $G[V_{\mathrm{keep}}]$ (Algorithm 2
pruned view $G_{\mathrm{view}} = G[V_{\mathrm{keep}}]$) along the canonical graph embedding
`(SimpleGraph.Embedding.induce V_keep).toHom` (`Subtype.val`) to a simple cycle in the full graph
$G$. -/
def liftInducedCycle (G : SimpleGraph V) (V_keep : Set V)
    (γ : SimpleCycle (G.induce V_keep)) : SimpleCycle G :=
  ⟨γ.edges.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩, by
    obtain ⟨u, c, hc, hmem⟩ := γ.isSimpleCycleEdgeSet
    let f : G.induce V_keep →g G := (SimpleGraph.Embedding.induce V_keep).toHom
    have hf_inj : Function.Injective f := Subtype.val_injective
    refine ⟨f u, c.map f, hc.map hf_inj, fun e ↦ ?_⟩
    rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact ⟨e', (hmem e').mp he', rfl⟩
    · rintro ⟨e', he', rfl⟩
      exact ⟨e', (hmem e').mpr he', rfl⟩⟩

@[simp]
lemma liftInducedCycle_edges (G : SimpleGraph V) (V_keep : Set V)
    (γ : SimpleCycle (G.induce V_keep)) :
    (liftInducedCycle G V_keep γ).edges =
      γ.edges.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := rfl

/-- **Induced-Subgraph Weight Preservation (Section 4.3, Algorithm 2)**: lifting a simple cycle
$\gamma$ from the pruned induced subgraph $G[V_{\mathrm{keep}}]$ to the full graph $G$ preserves
its $\rho$-length under the global edge density $\rho$. -/
theorem rhoLength_liftInducedCycle {G : SimpleGraph V} (V_keep : Set V)
    (ρ : Sym2 V → ℝ) (γ : SimpleCycle (G.induce V_keep)) :
    rhoLength ρ (liftInducedCycle G V_keep γ) =
      rhoLength (fun e ↦ ρ (e.map Subtype.val)) γ := by
  rw [rhoLength_eq_sum_edges, rhoLength_eq_sum_edges, liftInducedCycle_edges, Finset.sum_map]
  rfl

/-- **Induced-Subgraph Violation Equivalence (Section 4.3, Algorithm 2)**: lifting a simple cycle
$\gamma$ from the pruned induced subgraph $G[V_{\mathrm{keep}}]$ to the full graph $G$ preserves
Equation (19) constraint violation at tolerance $\epsilon_{\mathrm{tol}}$. -/
theorem isViolatedCycle_liftInducedCycle_iff {G : SimpleGraph V} (V_keep : Set V)
    (ρ : Sym2 V → ℝ) (ε_tol : ℝ) (γ : SimpleCycle (G.induce V_keep)) :
    IsViolatedCycle ρ ε_tol (liftInducedCycle G V_keep γ) ↔
      IsViolatedCycle (fun e ↦ ρ (e.map Subtype.val)) ε_tol γ := by
  rw [isViolatedCycle_iff, isViolatedCycle_iff, rhoLength_liftInducedCycle]

/-! ### Non-Vacuity Witness on $K_3$ -/

private def k3ModulusWalk : (⊤ : SimpleGraph (Fin 3)).Walk (0 : Fin 3) 0 :=
  Walk.cons (by decide : (0 : Fin 3) ≠ 1)
    (Walk.cons (by decide : (1 : Fin 3) ≠ 2)
      (Walk.cons (by decide : (2 : Fin 3) ≠ 0) Walk.nil))

private lemma k3ModulusWalk_isCycle : k3ModulusWalk.IsCycle := by
  have hp :
      (Walk.cons (by decide : (1 : Fin 3) ≠ 2)
        (Walk.cons (by decide : (2 : Fin 3) ≠ 0) Walk.nil) :
          (⊤ : SimpleGraph (Fin 3)).Walk (1 : Fin 3) 0).IsPath := by
    rw [Walk.isPath_def]
    decide
  have hnot :
      s((0 : Fin 3), (1 : Fin 3)) ∉
        (Walk.cons (by decide : (1 : Fin 3) ≠ 2)
          (Walk.cons (by decide : (2 : Fin 3) ≠ 0) Walk.nil) :
            (⊤ : SimpleGraph (Fin 3)).Walk (1 : Fin 3) 0).edges := by
    decide
  exact Path.cons_isCycle ⟨_, hp⟩ (by decide : (0 : Fin 3) ≠ 1) hnot

private def k3ModulusCycle : SimpleCycle (⊤ : SimpleGraph (Fin 3)) :=
  SimpleGraph.SimpleCycle.ofWalk k3ModulusWalk k3ModulusWalk_isCycle

/-- Explicit non-vacuity witness for the 2-Modulus primal formulation on the triangle graph $K_3$:
the uniform edge density $\rho \equiv 1/3$ is feasible for all simple cycles of $K_3$ and attains
the exact 2-Modulus $\mathrm{Mod}_2(\mathscr{C}(K_3)) = 1/3$. -/
theorem nonvacuity_loopModulus2_k3 :
    IsModulusFeasible (⊤ : SimpleGraph (Fin 3)) Set.univ (fun _ ↦ 1 / 3) ∧
    loopModulus2 (⊤ : SimpleGraph (Fin 3)) Set.univ = 1 / 3 := by
  have hfeas : IsModulusFeasible (⊤ : SimpleGraph (Fin 3)) Set.univ (fun _ ↦ 1 / 3) := by
    refine ⟨fun _ _ ↦ by norm_num, fun γ _ ↦ ?_⟩
    rw [rhoLength_eq_sum_edges, Finset.sum_const, nsmul_eq_mul]
    have h3 : (3 : ℝ) ≤ (γ.edges.card : ℝ) := by exact_mod_cast γ.three_le_length
    linarith
  have hedges_eq :
      (⊤ : SimpleGraph (Fin 3)).edgeFinset =
        {s((0 : Fin 3), (1 : Fin 3)), s((1 : Fin 3), (2 : Fin 3)),
         s((2 : Fin 3), (0 : Fin 3))} := by
    decide
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    decide
  have henergy_third :
      modulusEnergy (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1 / 3) = 1 / 3 := by
    rw [modulusEnergy_def, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hmod_le : loopModulus2 (⊤ : SimpleGraph (Fin 3)) Set.univ ≤ 1 / 3 :=
    (loopModulus2_le_of_isModulusFeasible (⊤ : SimpleGraph (Fin 3)) hfeas).trans_eq henergy_third
  have hmod_ge : 1 / 3 ≤ loopModulus2 (⊤ : SimpleGraph (Fin 3)) Set.univ := by
    rw [loopModulus2_def]
    refine le_csInf
      ⟨modulusEnergy (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1 / 3), (fun _ ↦ 1 / 3), hfeas, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have hc_len : 1 ≤ rhoLength ρ k3ModulusCycle := hρ.2 k3ModulusCycle (Set.mem_univ _)
    have hcyc_edges :
        k3ModulusCycle.edges =
          {s((0 : Fin 3), (1 : Fin 3)), s((1 : Fin 3), (2 : Fin 3)),
           s((2 : Fin 3), (0 : Fin 3))} := by
      rw [k3ModulusCycle, SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset]
      decide
    rw [rhoLength_eq_sum_edges, hcyc_edges] at hc_len
    rw [modulusEnergy_def, hedges_eq]
    have hne01_12 : s((0 : Fin 3), (1 : Fin 3)) ≠ s((1 : Fin 3), (2 : Fin 3)) := by decide
    have hne01_20 : s((0 : Fin 3), (1 : Fin 3)) ≠ s((2 : Fin 3), (0 : Fin 3)) := by decide
    have hne12_20 : s((1 : Fin 3), (2 : Fin 3)) ≠ s((2 : Fin 3), (0 : Fin 3)) := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01_12, hne01_20,
      hne12_20, or_self, not_false_eq_true, Finset.sum_singleton] at hc_len ⊢
    nlinarith [sq_nonneg (ρ s(0, 1) - ρ s(1, 2)), sq_nonneg (ρ s(1, 2) - ρ s(2, 0)),
      sq_nonneg (ρ s(2, 0) - ρ s(0, 1))]
  exact ⟨hfeas, le_antisymm hmod_le hmod_ge⟩

end Papers.arxiv_2512_01049
