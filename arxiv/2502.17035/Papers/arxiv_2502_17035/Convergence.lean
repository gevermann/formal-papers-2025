module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karine Altisen, Marius Bozga, "Revisited
   Convergence of Dolev et al BFS Spanning Tree Algorithm", arXiv:2502.17035,
   https://arxiv.org/abs/2502.17035. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.PiLex
public import Papers.arxiv_2502_17035.SmoothSteps
import Cslib.Foundations.Relation.Termination
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Push

/-!
# Potential Function, Convergence, and Silent Self-Stabilization of Algorithm BFS

This module formalizes Section 5.3 (`sec:dstep-potential:function`, `main.tex:1021-1099`),
Section 4 (`sec:proof`, `main.tex:525-736`), and the BFS spanning tree characterization of
terminal configurations (`main.tex:402-405`, `main.tex:512-518`) of Karine Altisen and Marius
Bozga, *Revisited Convergence of Dolev et al.'s BFS Spanning Tree Algorithm* (`arXiv:2502.17035`).

## Main definitions

- `RankInterval`, `SumInterval`, `PotentialDomain`: the finite codomain
  `D(γ₀) = (2^Edges)^{K₀} × [sum_d (γ₀^⊥), sum_d (γ₀^⊤)]`.
- `potential`: the `par`-independent potential function `π_{γ₀} : Config G r → PotentialDomain γ₀`.
- `setLex`, `potentialRel`: the well-founded orders `≺_{setlex}` and `≺_d`.
- `cpCount`: the number `#CP(γ)` of `CP`-enabled nodes in `γ`.

## Main results

- `wellFounded_setLex`, `wellFounded_potentialRel`: well-foundedness of `≺_{setlex}` and `≺_d`.
- `dstep_potential_properties`: Proposition 2 (`prop:dstep-potential`, `main.tex:643-657`).
- `terminating_pStep`: Lemma 1 (`lemma:p-steps:wf`, `main.tex:618-620`).
- `terminating_dStep_sup_pStep`: Lemma 2 (`lemma:dp-steps:wf`, `main.tex:663-665`).
- `terminating_partition`: Theorem 1 (`main.tex:712-714`),
  `Relation.Terminating (RStep ⊔ (DStep ⊔ PStep))`.
- `terminating_step`, `terminating_detStep`: Equation (1) (`ass:well-founded:step`,
  `main.tex:532-534`) for both general `Step` and deterministic list-based `DetStep`.
- `normal_step_d_eq_dist`, `normal_step_par_dist`, `converges_to_bfs_spanning_tree`: every
  execution terminates in a configuration encoding exact BFS distances and a BFS spanning tree.
-/

public section

namespace Papers.arxiv_2502_17035

/-! ### Potential Function and Proposition 2 (`prop:dstep-potential`) -/

section Potential

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- The finite rank interval `K₀ = [min_d (γ₀^⊥), max_d (γ₀^⊤)]` (`main.tex:1061-1063`). -/
public abbrev RankInterval [Fintype V] (γ₀ : Config G r) : Type :=
  Set.Icc (minD (dbot γ₀)) (maxD (dtop γ₀))

/-- The finite sum interval `[sum_d (γ₀^⊥), sum_d (γ₀^⊤)]` (`main.tex:1064-1065`). -/
public abbrev SumInterval [Fintype V] (γ₀ : Config G r) : Type :=
  Set.Icc (sumD (dbot γ₀)) (sumD (dtop γ₀))

/-- The finite potential domain `D(γ₀) = (2^Edges)^{K₀} × [sum_d (γ₀^⊥), sum_d (γ₀^⊤)]` from
Proposition 2(b) (`main.tex:1064-1069`). -/
@[ext]
public structure PotentialDomain [Fintype V] (γ₀ : Config G r) where
  /-- `K₀`-indexed family of finite edge sets. -/
  edges : RankInterval γ₀ → Finset (Sym2 V)
  /-- Bounded sum of `d`-values in `[sum_d (γ₀^⊥), sum_d (γ₀^⊤)]`. -/
  sumVal : SumInterval γ₀

/-- Helper: `sumD (dbot γ₀) ≤ sumD (dtop γ₀)`. -/
private lemma sumD_dbot_le_dtop [Fintype V] (γ₀ : Config G r) :
    sumD (dbot γ₀) ≤ sumD (dtop γ₀) :=
  sumD_mono (dLe_trans (dbot_dLe γ₀) (dLe_dtop γ₀))

/-- The potential function `π_{γ₀} : Config G r → PotentialDomain γ₀` from Proposition 2(b)
(`main.tex:648-651`, `main.tex:1069-1073`). On `B(γ₀)`, its second component is identically
`sumD γ`; outside `B(γ₀)`, the sum is clamped to `[sum_d (γ₀^⊥), sum_d (γ₀^⊤)]`. -/
public noncomputable def potential [Fintype V] (γ₀ γ : Config G r) : PotentialDomain γ₀ where
  edges k := nonSmoothEdges G γ.d k.1
  sumVal :=
    ⟨max (sumD (dbot γ₀)) (min (sumD (dtop γ₀)) (sumD γ)),
      le_max_left _ _,
      max_le (sumD_dbot_le_dtop γ₀) (min_le_left _ _)⟩

/-- The `edges` projection of `potential γ₀ γ` at rank `k` is `nonSmoothEdges G γ.d k.1`. -/
@[simp]
public theorem potential_edges [Fintype V] (γ₀ γ : Config G r) (k : RankInterval γ₀) :
    (potential γ₀ γ).edges k = nonSmoothEdges G γ.d k.1 := by
  rfl

/-- For every `γ ∈ B(γ₀)`, `(potential γ₀ γ).sumVal` equals `sumD γ`. -/
public theorem potential_sumVal_of_mem_boundSet [Fintype V] {γ₀ γ : Config G r}
    (hγ : γ ∈ boundSet γ₀) :
    ((potential γ₀ γ).sumVal : ℕ) = sumD γ := by
  obtain ⟨hlo, hhi⟩ := sumD_mem_Icc_of_mem_boundSet hγ
  change max (sumD (dbot γ₀)) (min (sumD (dtop γ₀)) (sumD γ)) = sumD γ
  rw [min_eq_right hhi, max_eq_right hlo]

/-- **Proposition 2(b)** (`par`-independence): `potential γ₀` depends only on `d`-variables. -/
public theorem potential_eq_of_d_eq [Fintype V] (γ₀ : Config G r) {γ₁ γ₂ : Config G r}
    (hd : γ₁.d = γ₂.d) :
    potential γ₀ γ₁ = potential γ₀ γ₂ := by
  ext k
  · simp only [potential_edges, hd]
  · change max (sumD (dbot γ₀)) (min (sumD (dtop γ₀)) (sumD γ₁)) =
      max (sumD (dbot γ₀)) (min (sumD (dtop γ₀)) (sumD γ₂))
    rw [sumD_eq_of_d_eq hd]

/-- Strict lexicographic order `≺_{setlex}` on `K`-indexed families of finite sets
(`main.tex:1025-1033`). -/
public def setLex {K α : Type*} [LT K] (X Y : K → Finset α) : Prop :=
  Pi.Lex (· < ·) (fun {_} ↦ (· ⊂ ·)) X Y

/-- Unfolded characterization of `setLex`. -/
public theorem setLex_iff {K α : Type*} [LT K] {X Y : K → Finset α} :
    setLex X Y ↔ ∃ kStar : K, (∀ k : K, k < kStar → X k = Y k) ∧ X kStar ⊂ Y kStar :=
  Iff.rfl

/-- `setLex` is well-founded whenever the index type `K` is a finite linear order
(`main.tex:1031-1033`). -/
public theorem wellFounded_setLex {K α : Type*} [LinearOrder K] [Finite K] :
    WellFounded (setLex (K := K) (α := α)) := by
  have hssub : WellFounded ((· ⊂ ·) : Finset α → Finset α → Prop) :=
    Subrelation.wf (fun h ↦ Finset.card_lt_card h) (measure Finset.card).wf
  exact @Pi.Lex.wellFounded K (fun _ ↦ Finset α) (· < ·) (fun _ ↦ (· ⊂ ·)) _ _ (fun _ ↦ hssub)

/-- The strict lexicographic potential order `≺_d` on `PotentialDomain γ₀`
(`main.tex:1075-1081`): `(E₁, s₁) ≺_d (E₂, s₂)` iff `E₁ ≺_{setlex} E₂` or
`(E₁ = E₂ ∧ s₂ < s₁)`. -/
public def potentialRel [Fintype V] (γ₀ : Config G r) (x y : PotentialDomain γ₀) : Prop :=
  setLex x.edges y.edges ∨ (x.edges = y.edges ∧ (y.sumVal : ℕ) < (x.sumVal : ℕ))

/-- `potentialRel γ₀` is well-founded (`main.tex:652`, `main.tex:1078-1081`). -/
public theorem wellFounded_potentialRel [Fintype V] (γ₀ : Config G r) :
    WellFounded (potentialRel γ₀) := by
  have hfin : Finite (RankInterval γ₀) := (Set.finite_Icc _ _).to_subtype
  have hwf_edges : WellFounded (setLex (K := RankInterval γ₀) (α := Sym2 V)) :=
    wellFounded_setLex
  have hwf_sum : WellFounded (fun s₁ s₂ : SumInterval γ₀ ↦ (s₂ : ℕ) < (s₁ : ℕ)) := by
    refine Subrelation.wf (r := InvImage (· < ·) (fun s : SumInterval γ₀ ↦ sumD (dtop γ₀) - s.1))
      ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
    intro s₁ s₂ hlt
    have hs₁ : (s₁ : ℕ) ≤ sumD (dtop γ₀) := s₁.2.2
    change sumD (dtop γ₀) - (s₁ : ℕ) < sumD (dtop γ₀) - (s₂ : ℕ)
    omega
  have hwf_prod : WellFounded (Prod.Lex (setLex (K := RankInterval γ₀) (α := Sym2 V))
      (fun s₁ s₂ : SumInterval γ₀ ↦ (s₂ : ℕ) < (s₁ : ℕ))) :=
    hwf_edges.prod_lex hwf_sum
  refine Subrelation.wf ?_ (InvImage.wf (fun x : PotentialDomain γ₀ ↦ (x.edges, x.sumVal)) hwf_prod)
  intro x y hxy
  rcases hxy with hlex | ⟨heq, hlt⟩
  · exact Prod.Lex.left _ _ hlex
  · change Prod.Lex _ _ (x.edges, x.sumVal) (y.edges, y.sumVal)
    rw [heq]
    exact Prod.Lex.right _ hlt

/-- **Proposition 2(c)** (strict decrease): for every `γ ∈ B(γ₀)` and `d`-step `γ →_d γ'`,
`π_{γ₀}(γ') ≺_d π_{γ₀}(γ)` (`main.tex:652-656`, `main.tex:1082-1099`). -/
public theorem potential_decreasing [Fintype V] (hconn : G.Connected) {γ₀ γ γ' : Config G r}
    (hγ : γ ∈ boundSet γ₀) (hstep : DStep G r γ γ') :
    potentialRel γ₀ (potential γ₀ γ') (potential γ₀ γ) := by
  have hγ' : γ' ∈ boundSet γ₀ := preserves_boundSet hconn γ₀ (Or.inl hstep) hγ
  by_cases hsm : IsSmoothStep G r γ γ'
  · right
    constructor
    · funext k
      exact (nonSmoothEdges_eq_of_smoothStep hconn hstep hsm k.1).symm
    · rw [potential_sumVal_of_mem_boundSet hγ, potential_sumVal_of_mem_boundSet hγ']
      exact smoothStep_sumD_lt hconn hstep hsm
  · left
    rw [setLex_iff]
    set kStar := minActiveNonSmoothRank G r γ γ'
    have hk_mem : kStar ∈ Set.Icc (minD (dbot γ₀)) (maxD (dtop γ₀)) :=
      minActiveNonSmoothRank_mem_Icc hγ hsm
    refine ⟨⟨kStar, hk_mem⟩, ?_, ?_⟩
    · intro k hk
      exact (nonSmoothEdges_eq_of_nonSmoothStep_lt hconn hstep hk).symm
    · exact nonSmoothEdges_ssubset_of_nonSmoothStep hconn hstep hsm

/-- **Proposition 2** (`prop:dstep-potential`, `main.tex:643-657`): combined statement of parts
(a), (b), and (c) for the explicitly constructed `boundSet γ₀`, `potential γ₀`, and
`potentialRel γ₀`. -/
public theorem dstep_potential_properties [Fintype V] (hconn : G.Connected) (γ₀ : Config G r) :
    (γ₀ ∈ boundSet γ₀ ∧ Relation.Preserves (DStep G r ⊔ PStep G r) (· ∈ boundSet γ₀)) ∧
    (∀ ⦃γ₁ γ₂ : Config G r⦄, γ₁.d = γ₂.d → potential γ₀ γ₁ = potential γ₀ γ₂) ∧
    (WellFounded (potentialRel γ₀) ∧
      ∀ ⦃γ γ' : Config G r⦄, γ ∈ boundSet γ₀ → DStep G r γ γ' →
        potentialRel γ₀ (potential γ₀ γ') (potential γ₀ γ)) :=
  ⟨⟨mem_boundSet_self γ₀, preserves_boundSet hconn γ₀⟩,
   fun _ _ hd ↦ potential_eq_of_d_eq γ₀ hd,
   ⟨wellFounded_potentialRel γ₀, fun _ _ hγ hstep ↦ potential_decreasing hconn hγ hstep⟩⟩

end Potential

/-! ### Convergence Proof (Section 4: Lemmas 1–2, Theorem 1, Equation (1)) -/

section Convergence

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- The potential `#CP(γ)` counting the number of `CP`-enabled nodes in configuration `γ`
(`main.tex:622-624`). -/
public noncomputable def cpCount [Fintype V] (γ : Config G r) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V ↦ cpEnabled γ p).card

/-- Every `par`-step strictly decreases `cpCount` (`main.tex:630-633`). -/
public theorem cpCount_lt_of_pStep [Fintype V] {γ γ' : Config G r} (h : PStep G r γ γ') :
    cpCount γ' < cpCount γ := by
  classical
  obtain ⟨hsub, p₀, hp₀, hp₀'⟩ := pStep_cpEnabled_strict h
  simp only [cpCount]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hsub p hp
  · intro heq
    have hmem : p₀ ∈ Finset.univ.filter fun p : V ↦ cpEnabled γ p := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp₀
    rw [← heq, Finset.mem_filter] at hmem
    exact hp₀' hmem.2

/-- **Lemma 1** (`lemma:p-steps:wf`, `main.tex:618-620`): `PStep` is well-founded (terminating). -/
public theorem terminating_pStep [Finite V] : Relation.Terminating (PStep G r) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Subrelation.wf (fun h ↦ cpCount_lt_of_pStep h) (measure cpCount).wf

/-- **Lemma 2** (`lemma:dp-steps:wf`, `main.tex:663-665`): `DStep ⊔ PStep` is well-founded
(terminating). -/
public theorem terminating_dStep_sup_pStep [Finite V] (hconn : G.Connected) :
    Relation.Terminating (DStep G r ⊔ PStep G r) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine terminating_sup_of_abstraction (terminating_pStep (G := G) (r := r)) fun γ₀ ↦ ?_
  refine ⟨boundSet γ₀,
    fun γ γ' ↦ potentialRel γ₀ (potential γ₀ γ') (potential γ₀ γ),
    fun γ γ' ↦ potential γ₀ γ' = potential γ₀ γ,
    ?_, mem_boundSet_self γ₀, preserves_boundSet hconn γ₀, ?_, ?_, ?_⟩
  · exact InvImage.wf (potential γ₀) (wellFounded_potentialRel γ₀)
  · intro γ γ' hγ hstep
    exact potential_decreasing hconn hγ hstep
  · intro a b c hab hbc
    rwa [hbc]
  · intro a b hpstep
    exact (potential_eq_of_d_eq γ₀ (pStep_d_fun_eq hpstep)).symm

/-- **Theorem 1** (`main.tex:712-714`): `RStep ⊔ (DStep ⊔ PStep)` is well-founded
(terminating). -/
public theorem terminating_partition [Finite V] (hconn : G.Connected) :
    Relation.Terminating (RStep G r ⊔ (DStep G r ⊔ PStep G r)) := by
  refine terminating_sup_of_abstraction (terminating_dStep_sup_pStep hconn) fun _ ↦ ?_
  refine ⟨Set.univ,
    fun γ γ' ↦ γ'.d r < γ.d r,
    fun γ γ' ↦ γ'.d r = γ.d r,
    ?_, Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_, ?_⟩
  · exact InvImage.wf (fun γ : Config G r ↦ γ.d r) Nat.lt_wfRel.wf
  · intro γ γ' _ hrstep
    exact (rStep_root_d_eq_zero hrstep).2
  · intro a b c hab hbc
    rwa [hbc]
  · intro a b hdp
    rcases hdp with hdstep | hpstep
    · exact (dStep_root_d_eq hdstep).symm
    · exact (pStep_d_eq hpstep r).symm

/-- **Equation (1)** (`ass:well-founded:step`, `main.tex:532-534`): the unfair-daemon atomic step
relation `Step` of Algorithm `BFS` is well-founded (terminating) on every finite connected rooted
graph. -/
public theorem terminating_step [Finite V] (hconn : G.Connected) :
    Relation.Terminating (Step G r) := by
  refine (terminating_partition (G := G) (r := r) hconn).of_le ?_
  intro γ γ' hstep
  exact step_iff_partition.mp hstep

/-- Convergence for the literal list-based deterministic Algorithm 1 (`DetStep`): every execution
under the unfair daemon is finite. -/
public theorem terminating_detStep [Finite V] (nbrs : V → List V)
    (hnbrs : ∀ p q, q ∈ nbrs p ↔ G.Adj p q) (hconn : G.Connected) :
    Relation.Terminating (DetStep G r nbrs hnbrs hconn) :=
  (terminating_step (G := G) (r := r) hconn).of_le fun _ _ h ↦ detStep_le_step nbrs hnbrs hconn h

/-- Equivalent stream formulation (`main.tex:536-542`): there is no infinite execution
`γ₀ → γ₁ → γ₂ → ...` of Algorithm `BFS` under the unfair daemon. -/
public theorem isEmpty_infinite_execution [Finite V] (hconn : G.Connected) :
    IsEmpty { f : ℕ → Config G r // ∀ n : ℕ, Step G r (f n) (f (n + 1)) } :=
  Relation.Terminating.iff_isEmpty_chain.mp (terminating_step hconn)

/-- Every initial configuration reaches a terminal configuration in finitely many steps. -/
public theorem normalizing_step [Finite V] (hconn : G.Connected) :
    Relation.Normalizing (Step G r) :=
  (terminating_step hconn).to_normalizing

end Convergence

/-! ### BFS Spanning Tree Specification of Terminal Configurations -/

section TerminalSpec

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- In any terminal configuration `γ`, every node's `d`-variable equals its exact graph distance to
the root `r` (`main.tex:402-406`, `main.tex:512-518`). -/
public theorem normal_step_d_eq_dist (hconn : G.Connected) {γ : Config G r}
    (hnorm : Relation.Normal (Step G r) γ) (p : V) :
    γ.d p = G.dist p r := by
  have hdis : ∀ u : V, ¬ nodeEnabled γ u := (normal_step_iff hconn).mp hnorm
  have hroot : γ.d r = 0 := by
    by_contra hne
    exact hdis r (nodeEnabled_root_of_d_ne hne)
  have hcd_eq : ∀ u : V, u ≠ r → γ.d u = minNeighborDist G γ.d u := by
    intro u hu
    by_contra hne
    exact hdis u (nodeEnabled_of_d_ne hu hne)
  have hle : ∀ n : ℕ, ∀ u : V, G.dist u r = n → γ.d u ≤ G.dist u r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hu
      by_cases hur : u = r
      · rw [hur, hroot]
        exact Nat.zero_le _
      · obtain ⟨q, hadj, hdist⟩ := exists_adj_dist_succ hconn hur
        have hq : γ.d q ≤ G.dist q r := ih (G.dist q r) (by omega) q rfl
        have hmin : γ.d u ≤ γ.d q + 1 := by
          rw [hcd_eq u hur]
          exact minNeighborDist_le hadj
        omega
  have hge : ∀ n : ℕ, ∀ u : V, γ.d u = n → G.dist u r ≤ γ.d u := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hu
      by_cases hur : u = r
      · rw [hur, G.dist_self]
        exact Nat.zero_le _
      · obtain ⟨q, hadj, hq_eq⟩ := exists_adj_minNeighborDist_eq hconn γ.d hur
        have hu_eq : γ.d u = γ.d q + 1 := (hcd_eq u hur).trans hq_eq
        have hq : G.dist q r ≤ γ.d q := ih (γ.d q) (by omega) q rfl
        have htri : G.dist u r ≤ G.dist u q + G.dist q r := hconn.dist_triangle
        have hadj_d : G.dist u q = 1 := G.dist_eq_one_iff_adj.mpr hadj
        omega
  exact le_antisymm (hle (G.dist p r) p rfl) (hge (γ.d p) p rfl)

/-- In any terminal configuration `γ`, every non-root node's parent pointer points to a neighbor
strictly closer to the root `r` by `1` (`G.dist (γ.par p hp).1 r + 1 = G.dist p r`), so the
parent pointers form a BFS spanning tree rooted at `r` (`main.tex:402-405`). -/
public theorem normal_step_par_dist (hconn : G.Connected) {γ : Config G r}
    (hnorm : Relation.Normal (Step G r) γ) {p : V} (hp : p ≠ r) :
    G.dist (γ.par p hp).1 r + 1 = G.dist p r := by
  have hdis : ∀ u : V, ¬ nodeEnabled γ u := (normal_step_iff hconn).mp hnorm
  have hcd_eq : γ.d p = minNeighborDist G γ.d p := by
    by_contra hne
    exact hdis p (nodeEnabled_of_d_ne hp hne)
  have hpar_eq : γ.d (γ.par p hp).1 + 1 = γ.d p := by
    by_contra hne
    exact hdis p (nodeEnabled_of_par_ne hp hcd_eq hne)
  rw [← normal_step_d_eq_dist hconn hnorm (γ.par p hp).1, ← normal_step_d_eq_dist hconn hnorm p]
  exact hpar_eq

/-- Silent self-stabilization of Algorithm `BFS` under the unfair daemon: from any arbitrary
initial configuration `γ₀`, there exists a finite execution reaching a terminal configuration `γ`
whose `d`-values equal exact graph distances and whose parent pointers define a BFS spanning tree
rooted at `r`. -/
public theorem converges_to_bfs_spanning_tree [Finite V] (hconn : G.Connected)
    (γ₀ : Config G r) :
    ∃ γ : Config G r,
      Relation.ReflTransGen (Step G r) γ₀ γ ∧
      Relation.Normal (Step G r) γ ∧
      (∀ p : V, γ.d p = G.dist p r) ∧
      (∀ (p : V) (hp : p ≠ r), G.dist (γ.par p hp).1 r + 1 = G.dist p r) := by
  obtain ⟨γ, hreach, hnorm⟩ := normalizing_step hconn γ₀
  exact ⟨γ, hreach, hnorm, normal_step_d_eq_dist hconn hnorm,
    fun _ hp ↦ normal_step_par_dist hconn hnorm hp⟩

end TerminalSpec

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

section Witness

/-- Concrete 4-vertex diamond graph on `Fin 4` (root `0`, edges `{0,1}, {0,2}, {1,2}, {1,3},
{2,3}`): a non-tree connected graph containing a cycle `0-1-2` and distinct BFS layers `0, 1, 2`. -/
private def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by
    intro u h
    match u with
    | ⟨0, _⟩ => simp at h
    | ⟨1, _⟩ => simp at h
    | ⟨2, _⟩ => simp at h
    | ⟨3, _⟩ => simp at h⟩

private lemma diamondGraph_connected : diamondGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach0 : ∀ w : Fin 4, diamondGraph.Reachable w 0 := by
    intro w
    match w with
    | ⟨0, _⟩ => exact SimpleGraph.Reachable.refl 0
    | ⟨1, _⟩ => exact SimpleGraph.Adj.reachable (by simp [diamondGraph])
    | ⟨2, _⟩ => exact SimpleGraph.Adj.reachable (by simp [diamondGraph])
    | ⟨3, _⟩ =>
      exact (SimpleGraph.Adj.reachable (v := (1 : Fin 4)) (by simp [diamondGraph])).trans
        (SimpleGraph.Adj.reachable (by simp [diamondGraph]))
  exact (hreach0 u).trans (hreach0 v).symm

/-- Non-degenerate joint-hypothesis witness: on the 4-vertex cyclic diamond graph `diamondGraph`
rooted at `0`, Algorithm `BFS` is terminating from a concrete corrupted configuration `γ₀` and
converges to a terminal BFS spanning tree configuration whose `d`-values match exact graph
distances. -/
public theorem witness_diamond_graph_convergence :
    ∃ (G : SimpleGraph (Fin 4)) (r : Fin 4) (_ : G.Connected) (γ₀ : Config G r),
      Relation.Terminating (Step G r) ∧
      (∃ γ : Config G r, Relation.ReflTransGen (Step G r) γ₀ γ ∧
        Relation.Normal (Step G r) γ ∧
        ∀ p : Fin 4, γ.d p = G.dist p r) := by
  let par₀ : (p : Fin 4) → p ≠ 0 → { q : Fin 4 // diamondGraph.Adj p q } :=
    fun p hp ↦
      match p with
      | ⟨0, _⟩ => absurd rfl hp
      | ⟨1, _⟩ => ⟨3, by simp [diamondGraph]⟩
      | ⟨2, _⟩ => ⟨1, by simp [diamondGraph]⟩
      | ⟨3, _⟩ => ⟨2, by simp [diamondGraph]⟩
  let γ₀ : Config diamondGraph 0 :=
    { d := fun p ↦ match p with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 20
      par := par₀ }
  obtain ⟨γ, hreach, hnorm, hdist, _⟩ :=
    converges_to_bfs_spanning_tree diamondGraph_connected γ₀
  exact ⟨diamondGraph, 0, diamondGraph_connected, γ₀,
    terminating_step diamondGraph_connected, γ, hreach, hnorm, hdist⟩

/-- Helper computing `minNeighborDist diamondGraph d 1` on concrete distance profiles. -/
private lemma minNeighborDist_diamond_one {d : Fin 4 → ℕ}
    (h0 : d 0 = 10) (h2 : d 2 = 9) (h3 : d 3 = 9) :
    minNeighborDist diamondGraph d 1 = 10 := by
  apply le_antisymm
  · have hle : minNeighborDist diamondGraph d 1 ≤ d 2 + 1 :=
      minNeighborDist_le (by simp [diamondGraph])
    omega
  · rw [le_minNeighborDist_iff (r := 0) diamondGraph_connected (by decide)]
    intro q hadj
    match q with
    | 0 => omega
    | 1 => simp [diamondGraph] at hadj
    | 2 => omega
    | 3 => omega

/-- Helper computing `minNeighborDist diamondGraph d 3` on concrete distance profiles. -/
private lemma minNeighborDist_diamond_three {d : Fin 4 → ℕ}
    (h1 : d 1 = 1) (h2 : d 2 = 1) :
    minNeighborDist diamondGraph d 3 = 2 := by
  apply le_antisymm
  · have hle : minNeighborDist diamondGraph d 3 ≤ d 1 + 1 :=
      minNeighborDist_le (by simp [diamondGraph])
    omega
  · rw [le_minNeighborDist_iff (r := 0) diamondGraph_connected (by decide)]
    intro q hadj
    match q with
    | 0 => simp [diamondGraph] at hadj
    | 1 => omega
    | 2 => omega
    | 3 => simp [diamondGraph] at hadj

/-- Concrete non-degenerate witnesses of both a smooth `d`-step (strictly increasing `sumD`) and
a non-smooth `d`-step (strictly decreasing `E_{γ, k*}`), both strictly decreasing `potential`
under `potentialRel` on `diamondGraph`. -/
public theorem witness_diamond_graph_dsteps :
    ∃ (G : SimpleGraph (Fin 4)) (r : Fin 4) (_ : G.Connected)
      (γ₁ γ₂ γ₃ γ₄ : Config G r),
      DStep G r γ₁ γ₂ ∧ IsSmoothStep G r γ₁ γ₂ ∧ sumD γ₁ < sumD γ₂ ∧
      potentialRel γ₁ (potential γ₁ γ₂) (potential γ₁ γ₁) ∧
      DStep G r γ₃ γ₄ ∧ ¬ IsSmoothStep G r γ₃ γ₄ ∧
      potentialRel γ₃ (potential γ₃ γ₄) (potential γ₃ γ₃) := by
  let par₀ : (p : Fin 4) → p ≠ 0 → { q : Fin 4 // diamondGraph.Adj p q } :=
    fun p hp ↦
      match p with
      | ⟨0, _⟩ => absurd rfl hp
      | ⟨1, _⟩ => ⟨0, by simp [diamondGraph]⟩
      | ⟨2, _⟩ => ⟨0, by simp [diamondGraph]⟩
      | ⟨3, _⟩ => ⟨1, by simp [diamondGraph]⟩
  let γ₁ : Config diamondGraph 0 :=
    { d := fun p ↦ match p with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 9
      par := par₀ }
  let γ₂ : Config diamondGraph 0 :=
    { d := fun p ↦ match p with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 9
      par := par₀ }
  have hdist1 : minNeighborDist diamondGraph γ₁.d 1 = 10 :=
    minNeighborDist_diamond_one rfl rfl rfl
  have hdstep12 : DStep diamondGraph 0 γ₁ γ₂ := by
    refine dStep_of_step (step_of_single_cd (p := 1) (by decide) (by rw [hdist1]; decide)
      hdist1.symm ?_ rfl) rfl ⟨1, by decide⟩
    intro q hq
    match q with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd rfl hq
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  have hsmooth12 : IsSmoothStep diamondGraph 0 γ₁ γ₂ := by
    rw [isSmoothStep_iff]
    have hbound : ∀ u : Fin 4, 9 ≤ γ₁.d u ∧ γ₁.d u ≤ 10 := by
      intro u
      match u with
      | 0 | 1 | 2 | 3 => decide
    intro p _ q _
    rw [edgeSmooth_iff_le]
    have hp := hbound p
    have hq := hbound q
    omega
  let γ₃ : Config diamondGraph 0 :=
    { d := fun p ↦ match p with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 5
      par := par₀ }
  let γ₄ : Config diamondGraph 0 :=
    { d := fun p ↦ match p with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
      par := par₀ }
  have hdist3 : minNeighborDist diamondGraph γ₃.d 3 = 2 :=
    minNeighborDist_diamond_three rfl rfl
  have hdstep34 : DStep diamondGraph 0 γ₃ γ₄ := by
    refine dStep_of_step (step_of_single_cd (p := 3) (by decide) (by rw [hdist3]; decide)
      hdist3.symm ?_ rfl) rfl ⟨3, by decide⟩
    intro q hq
    match q with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => exact absurd rfl hq
  have hns34 : ¬ IsSmoothStep diamondGraph 0 γ₃ γ₄ := by
    rw [isSmoothStep_iff]
    intro hsm
    have h := hsm 3 (by decide) 1 (by simp [diamondGraph])
    rw [edgeSmooth_iff_le] at h
    exact absurd h.1 (by decide)
  exact ⟨diamondGraph, 0, diamondGraph_connected, γ₁, γ₂, γ₃, γ₄,
    hdstep12, hsmooth12, smoothStep_sumD_lt diamondGraph_connected hdstep12 hsmooth12,
    potential_decreasing diamondGraph_connected (mem_boundSet_self γ₁) hdstep12,
    hdstep34, hns34,
    potential_decreasing diamondGraph_connected (mem_boundSet_self γ₃) hdstep34⟩

end Witness

end Papers.arxiv_2502_17035
