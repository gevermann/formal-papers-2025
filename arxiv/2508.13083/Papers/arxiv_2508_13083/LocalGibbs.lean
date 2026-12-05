module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.GibbsDefs
public import Papers.arxiv_2508_13083.CongestedClique
public import Papers.arxiv_2508_13083.DistributedMH
public import Papers.arxiv_2508_13083.Simulation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Gibbs Distributions and Deterministic `O(n^{1/3})`-Round Hamiltonian Aggregation

This module formalizes:
* **Local Gibbs Distribution** (Definition, Section 2.5, line 181 of Joshua Z. Sobel,
  *Congested Clique Counting for Local Gibbs Distributions*, `arXiv:2508.13083`), together with
  canonical instantiations for the Potts and hardcore models.
* **Distributed Hamiltonian aggregation (Corollary 1 proof, lines 256–257)**: an explicit
  deterministic `34 + 256 * ⌊n^{1/3}⌋ ≤ 34 + 256 * n^{1/3}`-round Congested Clique protocol with
  bounded `O(log n)`-bit message alphabet `HamMsg n h EInfo 𝒜` computing the exact Hamiltonian of
  all `n` distributed samples at machine `0`.

## Main definitions

* `Papers.arxiv_2508_13083.LocalGibbsSpec`: local Gibbs distribution (Definition, Section 2.5)
  with additive `[0, h]`-valued vertex and edge Hamiltonian subfunctions, local pairwise MRF
  representations, and a Congested Clique initialization protocol.
* `Papers.arxiv_2508_13083.HamMsg`: bounded message alphabet for Hamiltonian aggregation.
* `Papers.arxiv_2508_13083.aggregateHamiltonians`: deterministic `O(n^{1/3})`-round protocol
  computing all `n` sample Hamiltonians at machine `0`.
* `Papers.arxiv_2508_13083.plainEdgeInfo`, `Papers.arxiv_2508_13083.pottsLocalGibbs`,
  `Papers.arxiv_2508_13083.hardcoreLocalGibbs`: canonical local Gibbs instantiations.

## Main results

* `Papers.arxiv_2508_13083.aggregateHamiltonians_rounds_le`,
  `Papers.arxiv_2508_13083.aggregateHamiltonians_correct`: exact `O(n^{1/3})`-round
  Hamiltonian aggregation (lines 256–257).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2508_13083

/-! ### Local Gibbs Distributions (Definition, Section 2.5) -/

/-- **Local Gibbs Distribution (Section 2.5, line 181)**:
A graph-indexed family of Gibbs distributions on `Fin n` with alphabet `𝒜` and local edge/vertex
annotations `(EInfo, VInfo)` is *local* if:
1. For every inverse temperature `β ≥ 0` it is represented by a local pairwise MRF family;
2. The Hamiltonian decomposes as `H(σ) = ∑_v H_v(v, vInfo v, σ v) + ∑_{e={u,w}} H_e(u, w, info_e,
   σ u, σ w)` with each subfunction bounded by `h`;
3. An initial valid labeling `σ ∈ 𝒮` can be constructed in the Congested Clique (in the paper,
   in `O(log n)` rounds). -/
structure LocalGibbsSpec (n h : ℕ) (EInfo VInfo 𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] where
  /-- Local vertex Hamiltonian subfunction `H_v ∈ {0, ..., h}`. -/
  vertexEnergy : Fin n → VInfo → 𝒜 → ℕ
  /-- Vertex subfunction bound `H_v ≤ h`. -/
  vertexEnergy_le : ∀ v vi a, vertexEnergy v vi a ≤ h
  /-- Local edge Hamiltonian subfunction `H_e ∈ {0, ..., h}`. -/
  edgeEnergy : Fin n → Fin n → EInfo → 𝒜 → 𝒜 → ℕ
  /-- Symmetry of edge Hamiltonian subfunction on undirected edges. -/
  edgeEnergy_symm : ∀ u w info x y, edgeEnergy w u info y x = edgeEnergy u w info x y
  /-- Edge subfunction bound `H_e ≤ h`. -/
  edgeEnergy_le : ∀ u w info x y, edgeEnergy u w info x y ≤ h
  /-- Underlying `GibbsModel` on any graph `G` with valid annotations `(edgeInfo, vInfo)`. -/
  model : (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] →
    (edgeInfo : Fin n → Fin n → Option EInfo) → ValidEdgeInfo G edgeInfo →
    (Fin n → VInfo) → GibbsModel (Fin n) 𝒜
  /-- Condition 2: Hamiltonian decomposition into vertex and edge subfunctions. -/
  hamiltonian_eq : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (σ : Fin n → 𝒜),
    (model G edgeInfo hE vInfo).hamiltonian σ =
      (∑ v : Fin n, vertexEnergy v (vInfo v) (σ v)) +
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u w ↦ match edgeInfo u w with
          | some info => edgeEnergy u w info (σ u) (σ w)
          | none => 0,
          fun u w ↦ by
            dsimp only
            rw [hE.symm u w]
            cases edgeInfo u w with
            | none => rfl
            | some info => exact (edgeEnergy_symm u w info (σ u) (σ w)).symm⟩ e
  /-- Condition 1: local pairwise MRF representation at every inverse temperature `β ≥ 0` and
  activation probability `p ≤ 1`. -/
  mrfSpec : (Fin n → ℝ) → (Fin n → ℝ≥0) → LocalMRFSpec n EInfo VInfo 𝒜
  /-- The `mrfSpec β p` represents `model` at inverse temperature `β ch` for every `ch`. -/
  mrfSpec_represents : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (β : Fin n → ℝ), (∀ ch, 0 ≤ β ch) →
    ∀ (p : Fin n → ℝ≥0), (∀ ch, p ch ≤ 1) → ∀ (ch : Fin n),
    ((mrfSpec β p).toPairwiseMRF edgeInfo hE vInfo ch).RepresentsGibbs
      (model G edgeInfo hE vInfo) (β ch)
  /-- Activation probability field of `mrfSpec β p` equals `p` when `∀ ch, p ch ≤ 1`. -/
  mrfSpec_actProb : ∀ (β : Fin n → ℝ) (p : Fin n → ℝ≥0), (∀ ch, p ch ≤ 1) → ∀ (ch : Fin n),
    (mrfSpec β p).actProb ch = p ch
  /-- Condition 3: Congested Clique message alphabet for constructing an initial state `σ ∈ 𝒮`. -/
  InitMsg : Type
  /-- Condition 3: Congested Clique protocol constructing an initial state `σ ∈ 𝒮` from local
  input `(edgeInfo v, vInfo v)`. -/
  initProtocol : CCProtocol.{0, 0, 0, 0} n (fun _ ↦ (Fin n → Option EInfo) × VInfo)
    InitMsg (fun _ ↦ 𝒜)
  /-- Correctness of `initProtocol`: its output always belongs to `(model ...).states`. -/
  initProtocol_mem : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo),
    initProtocol.run (fun v ↦ (edgeInfo v, vInfo v)) ∈ (model G edgeInfo hE vInfo).states

/-! ### Deterministic `O(n^{1/3})`-Round Hamiltonian Aggregation (Lines 256–257) -/

/-- Message alphabet for deterministic `O(n^{1/3})`-round Hamiltonian aggregation:
edge annotations `Option EInfo`, vertex labels `𝒜`, or bounded integer partial energies
`Fin (h * (n + n * n) + 1)` (`O(log n)` bits whenever `h, |EInfo|, |𝒜| ≤ poly(n)`). -/
abbrev HamMsg (n h : ℕ) (EInfo 𝒜 : Type) : Type :=
  Option EInfo ⊕ 𝒜 ⊕ Fin (h * (n + n * n) + 1)

theorem card_hamMsg (n h : ℕ) (EInfo 𝒜 : Type) [Fintype EInfo] [Fintype 𝒜] :
    Fintype.card (HamMsg n h EInfo 𝒜) =
      (Fintype.card EInfo + 1) + Fintype.card 𝒜 + (h * (n + n * n) + 1) := by
  simp only [HamMsg, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  ring

private theorem sum_edgeFinset_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n → ℕ) (hf : ∀ u w, f w u = f u w) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, fun u w ↦ (hf u w).symm⟩ e) =
      ∑ u : Fin n, ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w), f u w := by
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2
  have hP : (∑ p ∈ P, f p.1 p.2) =
      ∑ u : Fin n, ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w), f u w := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_filter]
  rw [← hP]
  symm
  refine Finset.sum_nbij (fun p : Fin n × Fin n ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro ⟨u, w⟩ hp
    have hadj : G.Adj u w := (Finset.mem_filter.mp hp).2.2
    exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)
  · intro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
    have hlt1 : u₁ < w₁ := (Finset.mem_filter.mp h1).2.1
    have hlt2 : u₂ < w₂ := (Finset.mem_filter.mp h2).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hlt1 (lt_asymm hlt2)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact absurd heq (G.ne_of_adj hadj)
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩
  · intro ⟨u, w⟩ _
    rfl

/-- **Deterministic `O(n^{1/3})`-round Hamiltonian Aggregation (Section 3.2, lines 256–257)**:
Given `n` distributed labelings `X` held across the `n` machines alongside `(edgeInfo, vInfo)`,
machine `0` learns the exact vector `(H(X 0), ..., H(X (n - 1)))` in `34 + 256 * ⌊n^{1/3}⌋`
synchronous point-to-point rounds using bounded `O(log n)`-bit messages `HamMsg n h EInfo 𝒜`. -/
noncomputable def aggregateHamiltonians {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) :
    CCProtocol.{0, 0, 0, 0} n (fun _ ↦ SimInput n EInfo VInfo 𝒜)
      (HamMsg n h EInfo 𝒜) (fun _ ↦ Option (Fin n → ℕ)) :=
  let B := h * (n + n * n) + 1
  let _ : Inhabited (Option EInfo) := ⟨none⟩
  let _ : Inhabited (Fin B) := ⟨⟨0, Nat.succ_pos _⟩⟩
  let slotX : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n) :=
    fun xyz ↦ xyz.1
  let slotY : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n) :=
    fun xyz ↦ xyz.2.1
  let slotZ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n) :=
    fun xyz ↦ xyz.2.2
  let encE : Option EInfo → HamMsg n h EInfo 𝒜 := Sum.inl
  let decE : HamMsg n h EInfo 𝒜 → Option EInfo := fun m ↦ m.elim id (fun _ ↦ none)
  let encA : 𝒜 → HamMsg n h EInfo 𝒜 := fun a ↦ Sum.inr (Sum.inl a)
  let decA : HamMsg n h EInfo 𝒜 → 𝒜 :=
    fun m ↦ m.elim (fun _ ↦ default) (fun m' ↦ m'.elim id (fun _ ↦ default))
  let encN : Fin B → HamMsg n h EInfo 𝒜 := fun k ↦ Sum.inr (Sum.inr k)
  let decN : HamMsg n h EInfo 𝒜 → Fin B :=
    fun m ↦ m.elim (fun _ ↦ ⟨0, Nat.succ_pos _⟩)
      (fun m' ↦ m'.elim (fun _ ↦ ⟨0, Nat.succ_pos _⟩) id)
  let trunc (k : ℕ) : Fin B := ⟨min k (h * (n + n * n)), by omega⟩
  -- Phase 1: distribute `edgeInfo` to `(x, y)` subcubes.
  let p1 : CCProtocol.{0, 0, 0, 0} n (fun _ ↦ SimInput n EInfo VInfo 𝒜) (HamMsg n h EInfo 𝒜)
      (fun _ ↦ SimInput n EInfo VInfo 𝒜 × (Fin n → Fin n → Option EInfo)) :=
    ((twoHopDistribute hn (α := Option EInfo) slotX slotY).mapMsg encE decE).comapInput
      (fun _ inp ↦ inp.1) |>.withInput
  -- Phase 2: distribute `X` to `(x, z)` subcubes.
  let p2 : CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ SimInput n EInfo VInfo 𝒜 × (Fin n → Fin n → Option EInfo)) (HamMsg n h EInfo 𝒜)
      (fun _ ↦ (SimInput n EInfo VInfo 𝒜 × (Fin n → Fin n → Option EInfo)) ×
        (Fin n → Fin n → 𝒜)) :=
    ((twoHopDistribute hn (α := 𝒜) slotX slotZ).mapMsg encA decA).comapInput
      (fun _ st ↦ st.1.2.2) |>.withInput
  -- Phase 3: distribute `X` to `(y, z)` subcubes.
  let p3 : CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ (SimInput n EInfo VInfo 𝒜 × (Fin n → Fin n → Option EInfo)) ×
        (Fin n → Fin n → 𝒜)) (HamMsg n h EInfo 𝒜)
      (fun _ ↦ ((SimInput n EInfo VInfo 𝒜 × (Fin n → Fin n → Option EInfo)) ×
        (Fin n → Fin n → 𝒜)) × (Fin n → Fin n → 𝒜)) :=
    ((twoHopDistribute hn (α := 𝒜) slotY slotZ).mapMsg encA decA).comapInput
      (fun _ st ↦ st.1.1.2.2) |>.withInput
  -- Local subcube compression: sum `edgeEnergy` over `w` in block `y` with `u < w`.
  let addTrunc (a b : Fin B) : Fin B := trunc (a.1 + b.1)
  have hadd_comm : Std.Commutative addTrunc := ⟨fun a b ↦ by
    apply Fin.ext; dsimp only [addTrunc, trunc]; rw [add_comm]⟩
  have hadd_assoc : Std.Associative addTrunc := ⟨fun a b c ↦ by
    apply Fin.ext; dsimp only [addTrunc, trunc]; omega⟩
  let p3' := p3.mapOut fun M st ↦
    let tbl (u ch : Fin n) : Fin B :=
      match machineTriple hn M with
      | none => ⟨0, Nat.succ_pos _⟩
      | some (_, y, _) =>
        trunc (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y ∧ u < w),
          match st.1.1.2 u w with
          | none => 0
          | some info => S.edgeEnergy u w info (st.1.2 u ch) (st.2 w ch))
    (st.1.1.1, tbl)
  -- Phase 4: aggregate subcube edge sums along `y`-axis via `twoHopAggregate`.
  let p4 : CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ SimInput n EInfo VInfo 𝒜 × (Fin n → Fin n → Fin B)) (HamMsg n h EInfo 𝒜)
      (fun _ ↦ Fin n → Fin B) :=
    (((twoHopAggregate hn addTrunc ⟨0, Nat.succ_pos _⟩).mapMsg encN decN).comapInput
      (fun _ st ↦ st.2) |>.withInput).mapOut fun u st ↦
        fun ch ↦ trunc (S.vertexEnergy u st.1.1.2.1 (st.1.1.2.2 ch) + (st.2 ch).1)
  -- Phase 5 (1 round): vertex `u` sends partial Hamiltonian `H^{u, ch}` directly to `ch`.
  let p5 : CCProtocol.{0, 0, 0, 0} n (fun _ ↦ Fin n → Fin B) (HamMsg n h EInfo 𝒜)
      (fun _ ↦ Fin B) :=
    { rounds := 1
      State := fun _ ↦ (Fin n → Fin B) × Fin B
      init := fun _ hvec ↦ (hvec, ⟨0, Nat.succ_pos _⟩)
      send := fun _ _ st ch ↦ encN (st.1 ch)
      step := fun _ _ st inbox ↦ (st.1, trunc (∑ u : Fin n, (decN (inbox u)).1))
      out := fun _ st ↦ st.2 }
  -- Phase 6 (1 round): gather all `n` chain Hamiltonians at machine `0`.
  let p6 : CCProtocol.{0, 0, 0, 0} n (fun _ ↦ Fin B) (HamMsg n h EInfo 𝒜)
      (fun _ ↦ Option (Fin n → ℕ)) :=
    ((gatherAtZero (n := n) (α := Fin B)).mapMsg encN decN).mapOut fun _ opt ↦
      opt.map fun f ch ↦ (f ch).1
  ((((p1.seq p2).seq p3').seq p4).seq p5).seq p6

theorem aggregateHamiltonians_rounds {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) :
    (aggregateHamiltonians hn S).rounds = 34 + 256 * cubeRoot n := by
  dsimp only [aggregateHamiltonians]
  simp_rw [CCProtocol.rounds_seq, CCProtocol.rounds_mapOut, CCProtocol.rounds_withInput,
    CCProtocol.rounds_comapInput, CCProtocol.rounds_mapMsg, gatherAtZero_rounds,
    twoHopDistribute_rounds, twoHopAggregate_rounds]
  omega

theorem aggregateHamiltonians_rounds_le {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) :
    ((aggregateHamiltonians hn S).rounds : ℝ) ≤ 34 + 256 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [aggregateHamiltonians_rounds]
  push_cast
  linarith [cubeRoot_le_rpow n]

/-- Exact correctness of `aggregateHamiltonians`: machine `0` receives `some (fun ch ↦ H(X ch))`. -/
theorem aggregateHamiltonians_correct {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (X : Fin n → Fin n → 𝒜) :
    (aggregateHamiltonians hn S).run (fun v ↦ (edgeInfo v, vInfo v, fun ch ↦ X ch v)) ⟨0, hn⟩ =
      some (fun ch : Fin n ↦ (S.model G edgeInfo hE vInfo).hamiltonian (X ch)) := by
  let B := h * (n + n * n) + 1
  let trunc (k : ℕ) : Fin B := ⟨min k (h * (n + n * n)), by omega⟩
  let addTrunc (a b : Fin B) : Fin B := trunc (a.1 + b.1)
  have hadd_comm : Std.Commutative addTrunc := ⟨fun a b ↦ by
    apply Fin.ext; dsimp only [addTrunc, trunc]; rw [add_comm]⟩
  have hadd_assoc : Std.Associative addTrunc := ⟨fun a b c ↦ by
    apply Fin.ext; dsimp only [addTrunc, trunc]; omega⟩
  have hfold_trunc : ∀ {ι : Type} [Fintype ι] (f : ι → ℕ),
      (Finset.univ.fold addTrunc ⟨0, Nat.succ_pos _⟩ (fun i ↦ trunc (f i))).1 =
        min (∑ i : ι, f i) (h * (n + n * n)) := by
    intro ι _ f
    have hgen : ∀ s : Finset ι,
        (s.fold addTrunc ⟨0, Nat.succ_pos _⟩ (fun i ↦ trunc (f i))).1 =
          min (∑ i ∈ s, f i) (h * (n + n * n)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.fold_cons ha, Finset.sum_cons ha]
        dsimp only [addTrunc, trunc]
        rw [ih]
        omega
    exact hgen Finset.univ
  dsimp only [aggregateHamiltonians]
  rw [CCProtocol.run_seq, CCProtocol.run_seq, CCProtocol.run_seq, CCProtocol.run_seq,
    CCProtocol.run_seq, CCProtocol.run_mapOut, CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
  dsimp only
  rw [run_gatherAtZero (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)]
  dsimp only [Option.map]
  congr 1
  funext ch
  -- Evaluate Phase 5 (1-round sum) and Phases 1–4 at machine `ch`.
  rw [CCProtocol.run_eq, CCProtocol.runAt_succ, CCProtocol.runAt_zero]
  dsimp only
  rw [CCProtocol.run_mapOut, CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl), CCProtocol.run_mapOut, CCProtocol.run_withInput,
    CCProtocol.run_comapInput, CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl),
    CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl), CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
  -- Phase 5 sums `H^{u, ch}` over all `u : Fin n`.
  change (trunc (∑ u : Fin n,
      (trunc (S.vertexEnergy u (vInfo u) (X ch u) +
        ((twoHopAggregate hn addTrunc ⟨0, Nat.succ_pos _⟩).run _ u ch).1)).1)).1 =
    (S.model G edgeInfo hE vInfo).hamiltonian (X ch)
  have hedgeSum_u : ∀ u : Fin n,
      ((twoHopAggregate hn addTrunc ⟨0, Nat.succ_pos _⟩).run
        (fun M u' ch' ↦
          match machineTriple hn M with
          | none => ⟨0, Nat.succ_pos _⟩
          | some (_, y, _) =>
            trunc (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y ∧ u' < w),
              match (twoHopDistribute hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1)).run
                  edgeInfo M u' w with
              | none => 0
              | some info =>
                S.edgeEnergy u' w info
                  ((twoHopDistribute hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)).run
                    (fun v c ↦ X c v) M u' ch')
                  ((twoHopDistribute hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)).run
                    (fun v c ↦ X c v) M w ch'))) u ch).1 =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
        match edgeInfo u w with
        | none => 0
        | some info => S.edgeEnergy u w info (X ch u) (X ch w) := by
    intro u
    rw [twoHopAggregate_correct]
    have heq_y : (fun y : Fin (cubeRoot n) ↦
        (match machineTriple hn (subcubeMachine (blockOf hn u) y (blockOf hn ch)) with
        | none => ⟨0, Nat.succ_pos _⟩
        | some (_, y', _) =>
          trunc (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y' ∧ u < w),
            match (twoHopDistribute hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1)).run edgeInfo
                (subcubeMachine (blockOf hn u) y (blockOf hn ch)) u w with
            | none => 0
            | some info =>
              S.edgeEnergy u w info
                ((twoHopDistribute hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)).run
                  (fun v c ↦ X c v) (subcubeMachine (blockOf hn u) y (blockOf hn ch)) u ch)
                ((twoHopDistribute hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)).run
                  (fun v c ↦ X c v) (subcubeMachine (blockOf hn u) y (blockOf hn ch)) w ch)))) =
        fun y : Fin (cubeRoot n) ↦
          trunc (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y ∧ u < w),
            match edgeInfo u w with
            | none => 0
            | some info => S.edgeEnergy u w info (X ch u) (X ch w)) := by
      funext y
      rw [machineTriple_subcubeMachine hn]
      refine congrArg trunc (Finset.sum_congr rfl fun w hw ↦ ?_)
      have hwy : blockOf hn w = y := (Finset.mem_filter.mp hw).2.1
      rw [twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1) edgeInfo
          (blockOf hn u) y (blockOf hn ch) u w rfl hwy,
        twoHopDistribute_correct hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2) (fun v c ↦ X c v)
          (blockOf hn u) y (blockOf hn ch) u ch rfl rfl,
        twoHopDistribute_correct hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2) (fun v c ↦ X c v)
          (blockOf hn u) y (blockOf hn ch) w ch hwy rfl]
    rw [heq_y, hfold_trunc]
    have hpart :
        (∑ y : Fin (cubeRoot n),
          ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y ∧ u < w),
            match edgeInfo u w with
            | none => 0
            | some info => S.edgeEnergy u w info (X ch u) (X ch w)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
          match edgeInfo u w with
          | none => 0
          | some info => S.edgeEnergy u w info (X ch u) (X ch w) := by
      have h1 :
          (∑ y : Fin (cubeRoot n),
            ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y ∧ u < w),
              match edgeInfo u w with
              | none => 0
              | some info => S.edgeEnergy u w info (X ch u) (X ch w)) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w),
            match edgeInfo u w with
            | none => 0
            | some info => S.edgeEnergy u w info (X ch u) (X ch w) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single (blockOf hn w)]
        · simp
        · intro y _ hne; simp [hne.symm]
        · intro hn'; exact absurd (Finset.mem_univ _) hn'
      rw [h1, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hlt : u < w
      · cases hinfo : edgeInfo u w with
        | none => simp [hlt]
        | some info =>
          have hadj : G.Adj u w := (hE.isSome_iff u w).mp (by simp [hinfo])
          simp [hlt, hadj]
      · simp [hlt]
    rw [hpart]
    have hle :
        (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
          match edgeInfo u w with
          | none => 0
          | some info => S.edgeEnergy u w info (X ch u) (X ch w)) ≤ h * (n + n * n) := by
      have hcard_le : (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w))
      calc
        _ ≤ ∑ _w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w), h := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            cases edgeInfo u w with
            | none => exact Nat.zero_le h
            | some info => exact S.edgeEnergy_le u w info (X ch u) (X ch w)
        _ = (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w)).card * h := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n * h := Nat.mul_le_mul_right h hcard_le
        _ ≤ h * (n + n * n) := by
            rw [mul_comm n h]; exact Nat.mul_le_mul_left h (Nat.le_add_right _ _)
    exact Nat.min_eq_left hle
  have hsumEq :
      (∑ u : Fin n,
        (trunc (S.vertexEnergy u (vInfo u) (X ch u) +
          ((twoHopAggregate hn addTrunc ⟨0, Nat.succ_pos _⟩).run
            (fun M u' ch' ↦
              match machineTriple hn M with
              | none => ⟨0, Nat.succ_pos _⟩
              | some (_, y, _) =>
                trunc (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ blockOf hn w = y ∧ u' < w),
                  match (twoHopDistribute hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.1)).run
                      edgeInfo M u' w with
                  | none => 0
                  | some info =>
                    S.edgeEnergy u' w info
                      ((twoHopDistribute hn (fun xyz ↦ xyz.1) (fun xyz ↦ xyz.2.2)).run
                        (fun v c ↦ X c v) M u' ch')
                      ((twoHopDistribute hn (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)).run
                        (fun v c ↦ X c v) M w ch'))) u ch).1)).1) =
      ∑ u : Fin n,
        (trunc (S.vertexEnergy u (vInfo u) (X ch u) +
          ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
            match edgeInfo u w with
            | none => 0
            | some info => S.edgeEnergy u w info (X ch u) (X ch w))).1 :=
    Finset.sum_congr rfl fun u _ ↦
      congrArg (fun k ↦ (trunc (S.vertexEnergy u (vInfo u) (X ch u) + k)).1) (hedgeSum_u u)
  refine (congrArg (fun k ↦ (trunc k).1) hsumEq).trans ?_
  have hbound_u : ∀ u : Fin n,
      S.vertexEnergy u (vInfo u) (X ch u) +
        (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
          match edgeInfo u w with
          | none => 0
          | some info => S.edgeEnergy u w info (X ch u) (X ch w)) ≤ h * (n + n * n) := by
    intro u
    have hv := S.vertexEnergy_le u (vInfo u) (X ch u)
    have hcard_le : (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w)).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w))
    have he : (∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
        match edgeInfo u w with
        | none => 0
        | some info => S.edgeEnergy u w info (X ch u) (X ch w)) ≤ n * h := by
      calc
        _ ≤ ∑ _w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w), h := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            cases edgeInfo u w with
            | none => exact Nat.zero_le h
            | some info => exact S.edgeEnergy_le u w info (X ch u) (X ch w)
        _ = (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w)).card * h := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n * h := Nat.mul_le_mul_right h hcard_le
    have h1 : h + n * h ≤ h * (n + n * n) := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      nlinarith
    omega
  have htrunc_u : ∀ u : Fin n,
      (trunc (S.vertexEnergy u (vInfo u) (X ch u) +
        ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
          match edgeInfo u w with
          | none => 0
          | some info => S.edgeEnergy u w info (X ch u) (X ch w))).1 =
      S.vertexEnergy u (vInfo u) (X ch u) +
        ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
          match edgeInfo u w with
          | none => 0
          | some info => S.edgeEnergy u w info (X ch u) (X ch w) :=
    fun u ↦ Nat.min_eq_left (hbound_u u)
  simp_rw [htrunc_u]
  rw [Finset.sum_add_distrib]
  let fEdge (u w : Fin n) : ℕ :=
    match edgeInfo u w with
    | some info => S.edgeEnergy u w info (X ch u) (X ch w)
    | none => 0
  have hfEdge_symm : ∀ u w, fEdge w u = fEdge u w := fun u w ↦ by
    dsimp only [fEdge]
    rw [hE.symm u w]
    cases edgeInfo u w with
    | none => rfl
    | some info => exact S.edgeEnergy_symm u w info (X ch u) (X ch w)
  have hedge_total :
      (∑ u : Fin n, ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w),
        match edgeInfo u w with
        | none => 0
        | some info => S.edgeEnergy u w info (X ch u) (X ch w)) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fEdge, fun u w ↦ (hfEdge_symm u w).symm⟩ e := by
    symm
    exact (sum_edgeFinset_eq_sum_lt G fEdge hfEdge_symm).trans
      (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
        dsimp only [fEdge]; cases edgeInfo u w <;> rfl)
  rw [hedge_total, ← S.hamiltonian_eq G edgeInfo hE vInfo (X ch)]
  have hHle : (S.model G edgeInfo hE vInfo).hamiltonian (X ch) ≤ h * (n + n * n) := by
    rw [S.hamiltonian_eq G edgeInfo hE vInfo (X ch)]
    have h1 : (∑ v : Fin n, S.vertexEnergy v (vInfo v) (X ch v)) ≤ n * h := by
      calc
        _ ≤ ∑ _v : Fin n, h := Finset.sum_le_sum fun v _ ↦ S.vertexEnergy_le v (vInfo v) (X ch v)
        _ = n * h := by simp
    have h2 : (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fEdge, fun u w ↦ (hfEdge_symm u w).symm⟩ e) ≤ n * n * h := by
      rw [sum_edgeFinset_eq_sum_lt G fEdge hfEdge_symm]
      calc
        _ ≤ ∑ _u : Fin n, ∑ _w ∈ Finset.univ.filter (fun w : Fin n ↦ _u < w ∧ G.Adj _u w), h := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
            dsimp only [fEdge]
            cases edgeInfo u w with
            | none => exact Nat.zero_le h
            | some info => exact S.edgeEnergy_le u w info (X ch u) (X ch w)
        _ ≤ ∑ _u : Fin n, n * h := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul]
            have hle_u : (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w)).card ≤ n := by
              simpa using Finset.card_le_univ
                (Finset.univ.filter (fun w : Fin n ↦ u < w ∧ G.Adj u w))
            exact Nat.mul_le_mul_right h hle_u
        _ = n * (n * h) := by simp
        _ = n * n * h := by ring
    nlinarith
  dsimp only [trunc]
  exact Nat.min_eq_left hHle

/-! ### Canonical `LocalGibbsSpec` Instantiations: Potts and Hardcore Models -/

/-- Canonical edge annotation representing a plain graph `G` (`some ()` iff `G.Adj u w`). -/
def plainEdgeInfo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u w : Fin n) : Option PUnit :=
  if G.Adj u w then some PUnit.unit else none

theorem validEdgeInfo_plainEdgeInfo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ValidEdgeInfo G (plainEdgeInfo G) where
  symm u w := by
    unfold plainEdgeInfo
    by_cases h : G.Adj u w
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]
  isSome_iff u w := by
    unfold plainEdgeInfo
    by_cases h : G.Adj u w
    · simp [h]
    · simp [h]

/-- The Potts model on `Fin n` with `q ≥ 1` colors is a `LocalGibbsSpec` with `h = 1` and
0-round initialization (`fun _ ↦ 0`). -/
noncomputable def pottsLocalGibbs (n q : ℕ) [NeZero q] :
    LocalGibbsSpec n 1 PUnit PUnit (Fin q) where
  vertexEnergy _ _ _ := 0
  vertexEnergy_le _ _ _ := Nat.zero_le 1
  edgeEnergy _ _ _ x y := if x = y then 1 else 0
  edgeEnergy_symm _ _ _ x y := by by_cases h : x = y <;> simp [h, eq_comm]
  edgeEnergy_le _ _ _ x y := by split_ifs <;> norm_num
  model G _ _ _ _ := pottsModel G q
  hamiltonian_eq G _ edgeInfo hE _ σ := by
    rw [pottsModel_hamiltonian, pottsHamiltonian_eq_sum, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      have hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
      cases hinfo : edgeInfo u w with
      | none => simp [hinfo] at hsome
      | some info => simp [isMonoEdge_mk, hinfo]
  mrfSpec β p :=
    { vertexWeight := fun _ _ _ _ _ ↦ 1
      vertexWeight_pos := fun _ _ _ _ ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact_mod_cast NeZero.pos q
      edgeWeight := fun ch _ _ _ x y ↦
        if x = y then Real.toNNReal (Real.exp (-(β ch))) else 1
      edgeWeight_symm := fun _ _ _ _ x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      actProb := fun ch ↦ min (p ch) 1
      actProb_le_one := fun ch ↦ min_le_right _ _ }
  mrfSpec_represents G _ edgeInfo hE vInfo β _ p _ ch := by
    have hlam_eq : Real.toNNReal (Real.exp (-(β ch))) =
        NNReal.mk (Real.exp (-(β ch))) (Real.exp_pos _).le := by
      ext; exact Real.coe_toNNReal _ (Real.exp_pos _).le
    refine PairwiseMRF.representsGibbs_of_proportional 1 zero_lt_one fun σ ↦ ?_
    rw [one_mul]
    have heqF :
        ((LocalMRFSpec.toPairwiseMRF
          { vertexWeight := fun _ _ _ _ _ ↦ 1
            vertexWeight_pos := fun _ _ _ _ ↦ by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one]
              exact_mod_cast NeZero.pos q
            edgeWeight := fun ch _ _ _ x y ↦
              if x = y then Real.toNNReal (Real.exp (-(β ch))) else 1
            edgeWeight_symm := fun _ _ _ _ x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
            actProb := fun ch ↦ min (p ch) 1
            actProb_le_one := fun ch ↦ min_le_right _ _ }
          edgeInfo hE vInfo ch).configWeight σ : ℝ) =
        ((pottsMRF G q (NNReal.mk (Real.exp (-(β ch))) (Real.exp_pos _).le)).configWeight σ :
          ℝ) := by
      congr 1
      rw [PairwiseMRF.configWeight_eq_prod, PairwiseMRF.configWeight_eq_prod]
      congr 1
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [LocalMRFSpec.toPairwiseMRF_vertexWeight, pottsMRF_vertexWeight]
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u w =>
          have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
          have hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
          cases hinfo : edgeInfo u w with
          | none => simp [hinfo] at hsome
          | some info =>
            simp only [PairwiseMRF.edgePotential_mk, LocalMRFSpec.toPairwiseMRF_edgeWeight, hinfo,
              pottsMRF_edgeWeight, hlam_eq]
    rw [heqF, pottsMRF_configWeight, GibbsModel.weight_eq_ite, pottsModel_states,
      pottsModel_hamiltonian, ite_eq_left (Finset.mem_univ σ), NNReal.coe_pow, NNReal.coe_mk,
      ← Real.exp_nat_mul]
    congr 1; ring
  mrfSpec_actProb _ p hp ch := min_eq_left (hp ch)
  InitMsg := PUnit
  initProtocol := CCProtocol.localComp fun _ _ ↦ 0
  initProtocol_mem _ _ _ _ _ := by rw [pottsModel_states]; exact Finset.mem_univ _

/-- The hardcore model on `Fin n` is a `LocalGibbsSpec` with `h = 1` and 0-round initialization
(`fun _ ↦ false`, the empty independent set). -/
noncomputable def hardcoreLocalGibbs (n : ℕ) :
    LocalGibbsSpec n 1 PUnit PUnit Bool where
  vertexEnergy _ _ a := if a then 1 else 0
  vertexEnergy_le _ _ a := by cases a <;> norm_num
  edgeEnergy _ _ _ _ _ := 0
  edgeEnergy_symm _ _ _ _ _ := rfl
  edgeEnergy_le _ _ _ _ _ := Nat.zero_le 1
  model G _ _ _ _ := hardcoreModel G
  hamiltonian_eq G _ edgeInfo _ _ σ := by
    rw [hardcoreModel_hamiltonian, card_boolToFinset_eq_sum]
    symm
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u w => simp only [Sym2.lift_mk]; cases edgeInfo u w <;> rfl
  mrfSpec β p :=
    { vertexWeight := fun ch _ _ _ a ↦
        if a then Real.toNNReal (Real.exp (-(β ch))) else 1
      vertexWeight_pos := fun _ _ _ _ ↦ by
        rw [Fintype.sum_bool]
        exact lt_of_lt_of_le zero_lt_one le_add_self
      edgeWeight := fun _ _ _ _ x y ↦ if x && y then 0 else 1
      edgeWeight_symm := fun _ _ _ _ x y ↦ by cases x <;> cases y <;> rfl
      actProb := fun ch ↦ min (p ch) 1
      actProb_le_one := fun ch ↦ min_le_right _ _ }
  mrfSpec_represents G _ edgeInfo hE vInfo β _ p _ ch := by
    have hlam_eq : Real.toNNReal (Real.exp (-(β ch))) =
        NNReal.mk (Real.exp (-(β ch))) (Real.exp_pos _).le := by
      ext; exact Real.coe_toNNReal _ (Real.exp_pos _).le
    refine PairwiseMRF.representsGibbs_of_proportional 1 zero_lt_one fun σ ↦ ?_
    rw [one_mul]
    have heqF :
        ((LocalMRFSpec.toPairwiseMRF
          { vertexWeight := fun ch _ _ _ a ↦
              if a then Real.toNNReal (Real.exp (-(β ch))) else 1
            vertexWeight_pos := fun _ _ _ _ ↦ by
              rw [Fintype.sum_bool]; exact lt_of_lt_of_le zero_lt_one le_add_self
            edgeWeight := fun _ _ _ _ x y ↦ if x && y then 0 else 1
            edgeWeight_symm := fun _ _ _ _ x y ↦ by cases x <;> cases y <;> rfl
            actProb := fun ch ↦ min (p ch) 1
            actProb_le_one := fun ch ↦ min_le_right _ _ }
          edgeInfo hE vInfo ch).configWeight σ : ℝ) =
        ((hardcoreMRF G (NNReal.mk (Real.exp (-(β ch))) (Real.exp_pos _).le)).configWeight σ :
          ℝ) := by
      congr 1
      rw [PairwiseMRF.configWeight_eq_prod, PairwiseMRF.configWeight_eq_prod]
      congr 1
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp [LocalMRFSpec.toPairwiseMRF_vertexWeight, hardcoreMRF_vertexWeight, hlam_eq]
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u w =>
          have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
          have hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
          cases hinfo : edgeInfo u w with
          | none => simp [hinfo] at hsome
          | some info =>
            simp [PairwiseMRF.edgePotential_mk, LocalMRFSpec.toPairwiseMRF_edgeWeight, hinfo,
              hardcoreMRF_edgeWeight]
    rw [heqF, hardcoreMRF_configWeight, GibbsModel.weight_eq_ite, hardcoreModel_states,
      hardcoreModel_hamiltonian]
    split_ifs
    · rw [NNReal.coe_pow, NNReal.coe_mk, ← Real.exp_nat_mul]; congr 1; ring
    · simp
  mrfSpec_actProb _ p hp ch := min_eq_left (hp ch)
  InitMsg := PUnit
  initProtocol := CCProtocol.localComp fun _ _ ↦ false
  initProtocol_mem G _ _ _ _ := by
    rw [CCProtocol.run_localComp, hardcoreModel_states]
    exact false_mem_indepLabelings G

theorem plainEdgeInfo_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u w : Fin n) :
    plainEdgeInfo G u w = if G.Adj u w then some PUnit.unit else none := by
  rfl

theorem pottsLocalGibbs_model (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option PUnit) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → PUnit) :
    (pottsLocalGibbs n q).model G edgeInfo hE vInfo = pottsModel G q := by
  rfl

/-- The initialization message alphabet of `pottsLocalGibbs` is `PUnit`. -/
theorem pottsLocalGibbs_initMsg (n q : ℕ) [NeZero q] :
    (pottsLocalGibbs n q).InitMsg = PUnit := by
  rfl

theorem pottsLocalGibbs_initProtocol_rounds (n q : ℕ) [NeZero q] :
    (pottsLocalGibbs n q).initProtocol.rounds = 0 :=
  CCProtocol.rounds_localComp _

theorem pottsLocalGibbs_mrfSpec_toPairwiseMRF_vertexWeight (n q : ℕ) [NeZero q]
    (G : SimpleGraph (Fin n))
    (edgeInfo : Fin n → Fin n → Option PUnit) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → PUnit) (β : Fin n → ℝ) (p : Fin n → ℝ≥0) (ch v : Fin n) (a : Fin q) :
    (((pottsLocalGibbs n q).mrfSpec β p).toPairwiseMRF edgeInfo hE vInfo ch).vertexWeight v a =
      1 := by
  rw [LocalMRFSpec.toPairwiseMRF_vertexWeight]
  rfl

theorem pottsLocalGibbs_mrfSpec_toPairwiseMRF_edgeWeight (n q : ℕ) [NeZero q]
    (G : SimpleGraph (Fin n))
    (edgeInfo : Fin n → Fin n → Option PUnit) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → PUnit) (β : Fin n → ℝ) (p : Fin n → ℝ≥0) (ch u w : Fin n)
    (hadj : G.Adj u w) (x y : Fin q) :
    (((pottsLocalGibbs n q).mrfSpec β p).toPairwiseMRF edgeInfo hE vInfo ch).edgeWeight u w x y =
      if x = y then Real.toNNReal (Real.exp (-(β ch))) else 1 := by
  rw [LocalMRFSpec.toPairwiseMRF_edgeWeight]
  have hsome : (edgeInfo u w).isSome := (hE.isSome_iff u w).mpr hadj
  cases hinfo : edgeInfo u w with
  | none => simp [hinfo] at hsome
  | some info => rfl

theorem hardcoreLocalGibbs_model (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option PUnit) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → PUnit) :
    (hardcoreLocalGibbs n).model G edgeInfo hE vInfo = hardcoreModel G := by
  rfl

theorem hardcoreLocalGibbs_initProtocol_rounds (n : ℕ) :
    (hardcoreLocalGibbs n).initProtocol.rounds = 0 :=
  CCProtocol.rounds_localComp _

end Papers.arxiv_2508_13083
