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

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Cslib.Foundations.Relation.Termination
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Push

/-!
# Definitions for Dolev et al.'s Self-Stabilizing BFS Spanning Tree Algorithm

This module formalizes the foundational definitions and abstract termination criterion from
Karine Altisen and Marius Bozga, *Revisited Convergence of Dolev et al.'s BFS Spanning Tree
Algorithm* (`arXiv:2502.17035`), Sections 2–4:

- The general relation-union accessibility and termination criteria (`prop:well-founded` and its
  corollary, `main.tex:568-612`).
- Configurations, local action guards, atomic-state unfair-daemon steps (`alg`, `main.tex:309-386`),
  and the step partition `Step = RStep ∪ DStep ∪ PStep` (`main.tex:545-562`).
- The deterministic list-based parent selection macro `Par_dist` and corresponding deterministic
  step relation refining `Step`.

## Main definitions

- `Config`: network configurations assigning distance estimates `d` and neighbor parent pointers
  `par` to nodes of a simple graph `G` rooted at `r`.
- `minNeighborDist`: the local macro `Dist_p = min { q.d + 1 | q ∈ N(p) }`.
- `rootEnabled`, `cdEnabled`, `cpEnabled`, `nodeEnabled`: local action guards of Algorithm 1.
- `Step`, `RStep`, `DStep`, `PStep`: unfair-daemon atomic step relation and its partition.
- `parDist`, `DetStep`: deterministic list-based parent selection and step relation.

## Main results

- `sn_sup_of_abstraction`: Proposition 1 (`prop:well-founded`, generalized by omitting the unused
  transitivity assumption on `E₁`).
- `terminating_sup_of_abstraction`: Corollary of Proposition 1 (`main.tex:607-612`).
- `step_iff_partition`: exact partition of `Step` into `RStep ⊔ DStep ⊔ PStep`.
- `normal_step_iff`: a configuration is terminal for `Step` iff no node is enabled.
-/

public section

namespace Papers.arxiv_2502_17035

/-! ### Abstract Well-Foundedness Criterion (Proposition 1) -/

section WellFoundedUnion

/-- Helper for Proposition 1: once an `R₁'`-step has been taken from an `R₁'`-accessible element
`a` to `b ∈ B₁`, the element `b` is strongly normalizing under `R₁ ⊔ R₂`. -/
private lemma sn_sup_of_rel {α : Type*} {R₁ R₂ : α → α → Prop}
    (hR₂ : Relation.Terminating R₂)
    {B₁ : Set α} {R₁' E₁ : α → α → Prop}
    (hB₁ : Relation.Preserves (R₁ ⊔ R₂) (· ∈ B₁))
    (hR₁_le : ∀ ⦃a b⦄, a ∈ B₁ → R₁ a b → R₁' a b)
    (hcomp : ∀ ⦃a b c⦄, R₁' a b → E₁ b c → R₁' a c)
    (hR₂_le : ∀ ⦃a b⦄, R₂ a b → E₁ a b) :
    ∀ a, Relation.SN R₁' a → ∀ b, R₁' a b → b ∈ B₁ → Relation.SN (R₁ ⊔ R₂) b := by
  intro a ha
  induction ha with
  | intro a _ ih₁ =>
    intro b hab hbB
    have hb₂ : Relation.SN R₂ b := hR₂.apply b
    induction hb₂ with
    | intro b _ ih₂ =>
      refine Relation.SN.intro fun c hc ↦ ?_
      have hcB : c ∈ B₁ := hB₁ hc hbB
      rcases hc with hbc₁ | hbc₂
      · exact ih₁ b hab c (hR₁_le hbB hbc₁) hcB
      · exact ih₂ c hbc₂ (hcomp hab (hR₂_le hbc₂)) hcB

/-- **Proposition 1** (`prop:well-founded`, `main.tex:568-583`, generalized): sufficient conditions
for accessibility (`Relation.SN`, i.e., every forward `(R₁ ⊔ R₂)`-execution starting from `x` is
finite) of the union of two step relations `R₁` and `R₂`.

Note: transitivity of `E₁` (listed in the prose statement of Proposition 1) is not required for
the proof, so this theorem strictly generalizes Proposition 1. -/
public theorem sn_sup_of_abstraction {α : Type*} {R₁ R₂ : α → α → Prop} {x : α}
    (hR₂ : Relation.Terminating R₂)
    {B₁ : Set α} {R₁' E₁ : α → α → Prop}
    (hR₁' : Relation.Terminating R₁')
    (hx : x ∈ B₁)
    (hB₁ : Relation.Preserves (R₁ ⊔ R₂) (· ∈ B₁))
    (hR₁_le : ∀ ⦃a b⦄, a ∈ B₁ → R₁ a b → R₁' a b)
    (hcomp : ∀ ⦃a b c⦄, R₁' a b → E₁ b c → R₁' a c)
    (hR₂_le : ∀ ⦃a b⦄, R₂ a b → E₁ a b) :
    Relation.SN (R₁ ⊔ R₂) x := by
  have hx₂ : Relation.SN R₂ x := hR₂.apply x
  induction hx₂ with
  | intro x _ ih =>
    refine Relation.SN.intro fun y hy ↦ ?_
    have hyB : y ∈ B₁ := hB₁ hy hx
    rcases hy with hxy₁ | hxy₂
    · exact sn_sup_of_rel hR₂ hB₁ hR₁_le hcomp hR₂_le x (hR₁'.apply x) y (hR₁_le hx hxy₁) hyB
    · exact ih y hxy₂ hyB

/-- **Corollary of Proposition 1** (`main.tex:607-612`): if for every element `x` there exist an
invariant set `B₁` containing `x` and abstract relations `R₁'` (terminating) and `E₁` satisfying
the hypotheses of Proposition 1, then `R₁ ⊔ R₂` is terminating (well-founded). -/
public theorem terminating_sup_of_abstraction {α : Type*} {R₁ R₂ : α → α → Prop}
    (hR₂ : Relation.Terminating R₂)
    (h : ∀ x : α, ∃ (B₁ : Set α) (R₁' E₁ : α → α → Prop),
      Relation.Terminating R₁' ∧
      x ∈ B₁ ∧
      Relation.Preserves (R₁ ⊔ R₂) (· ∈ B₁) ∧
      (∀ ⦃a b⦄, a ∈ B₁ → R₁ a b → R₁' a b) ∧
      (∀ ⦃a b c⦄, R₁' a b → E₁ b c → R₁' a c) ∧
      (∀ ⦃a b⦄, R₂ a b → E₁ a b)) :
    Relation.Terminating (R₁ ⊔ R₂) := by
  rw [Relation.Terminating.iff_forall_sn]
  intro x
  obtain ⟨B₁, R₁', E₁, hR₁', hx, hB₁, hR₁_le, hcomp, hR₂_le⟩ := h x
  exact sn_sup_of_abstraction hR₂ hR₁' hx hB₁ hR₁_le hcomp hR₂_le

end WellFoundedUnion

/-! ### Network Configurations and Algorithm BFS (Algorithm 1) -/

section Algorithm

variable {V : Type*} (G : SimpleGraph V) (r : V)

/-- A configuration of Dolev et al.'s BFS spanning tree algorithm on a bidirectional graph `G`
with root `r` (Algorithm 1, `main.tex:309-357`, and Section 3, `main.tex:490-510`).

Each node `p` stores a natural-number distance estimate `d p : ℕ`, and each non-root node `p ≠ r`
stores a parent channel `par p hp` pointing to an adjacent node of `p` in `G`. (The root's `par`
variable is never read or written in Algorithm 1.) -/
@[ext]
public structure Config where
  /-- Distance estimate `p.d ∈ ℕ` at each node `p`. -/
  d : V → ℕ
  /-- Parent pointer `p.par` for each non-root node `p ≠ r`, pointing to a neighbor in `G`. -/
  par : (p : V) → p ≠ r → { q : V // G.Adj p q }

variable {G r}

/-- In a connected graph `G`, every non-root node `p ≠ r` has at least one neighbor. -/
public theorem exists_adj_of_ne (hconn : G.Connected) {p : V} (hp : p ≠ r) :
    ∃ q : V, G.Adj p q := by
  obtain ⟨w⟩ := hconn p r
  cases w with
  | nil => exact absurd rfl hp
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Every connected rooted graph admits at least one configuration. -/
public theorem nonempty_config (hconn : G.Connected) : Nonempty (Config G r) :=
  ⟨{ d := fun _ ↦ 0
     par := fun _ hp ↦
       ⟨(exists_adj_of_ne hconn hp).choose, (exists_adj_of_ne hconn hp).choose_spec⟩ }⟩

/-- The macro `Dist_p = min { q.d + 1 | q ∈ p.neighbors }` from Algorithm 1 (`main.tex:331`).
For any non-root node `p ≠ r` in a connected graph `G`, the set of neighbor distances is nonempty,
so `sInf` equals its exact minimum. -/
public noncomputable def minNeighborDist (G : SimpleGraph V) (d : V → ℕ) (p : V) : ℕ :=
  sInf { k : ℕ | ∃ q : V, G.Adj p q ∧ k = d q + 1 }

/-- `minNeighborDist G d p ≤ d q + 1` for every neighbor `q` of `p`. -/
public theorem minNeighborDist_le {d : V → ℕ} {p q : V} (hadj : G.Adj p q) :
    minNeighborDist G d p ≤ d q + 1 :=
  Nat.sInf_le ⟨q, hadj, rfl⟩

/-- In a connected graph, for every non-root node `p ≠ r`, `minNeighborDist G d p` is attained by
some neighbor `q` of `p`. -/
public theorem exists_adj_minNeighborDist_eq (hconn : G.Connected) (d : V → ℕ) {p : V}
    (hp : p ≠ r) :
    ∃ q : V, G.Adj p q ∧ minNeighborDist G d p = d q + 1 := by
  obtain ⟨q₀, hq₀⟩ := exists_adj_of_ne hconn hp
  have hne : { k : ℕ | ∃ q : V, G.Adj p q ∧ k = d q + 1 }.Nonempty := ⟨d q₀ + 1, q₀, hq₀, rfl⟩
  obtain ⟨q, hadj, hq⟩ := Nat.sInf_mem hne
  exact ⟨q, hadj, hq⟩

/-- Lower-bound characterization of `minNeighborDist` for a non-root node in a connected graph. -/
public theorem le_minNeighborDist_iff (hconn : G.Connected) {d : V → ℕ} {p : V} (hp : p ≠ r)
    {m : ℕ} :
    m ≤ minNeighborDist G d p ↔ ∀ q : V, G.Adj p q → m ≤ d q + 1 := by
  constructor
  · intro hm q hadj
    exact le_trans hm (minNeighborDist_le hadj)
  · intro h
    obtain ⟨q, hadj, hq⟩ := exists_adj_minNeighborDist_eq hconn d hp
    rw [hq]
    exact h q hadj

/-- `minNeighborDist G d p` is strictly positive for every non-root node in a connected graph. -/
public theorem minNeighborDist_pos (hconn : G.Connected) (d : V → ℕ) {p : V} (hp : p ≠ r) :
    0 < minNeighborDist G d p := by
  obtain ⟨q, _, hq⟩ := exists_adj_minNeighborDist_eq hconn d hp
  omega

/-- Monotonicity of `minNeighborDist` with respect to pointwise order on `d`. -/
public theorem minNeighborDist_mono (hconn : G.Connected) {d₁ d₂ : V → ℕ} (h : ∀ q, d₁ q ≤ d₂ q)
    {p : V} (hp : p ≠ r) :
    minNeighborDist G d₁ p ≤ minNeighborDist G d₂ p := by
  obtain ⟨q, hadj, hq⟩ := exists_adj_minNeighborDist_eq hconn d₂ hp
  rw [hq]
  exact le_trans (minNeighborDist_le hadj) (Nat.add_le_add_right (h q) 1)

/-- Guard of Action `Root` (Algorithm 1, `main.tex:341`): enabled at the root iff `r.d ≠ 0`. -/
public def rootEnabled (γ : Config G r) : Prop :=
  γ.d r ≠ 0

/-- Guard of Action `CD` (Algorithm 1, `main.tex:350`): enabled at a non-root node `p` iff
`p.d ≠ Dist_p`. -/
public def cdEnabled (γ : Config G r) (p : V) : Prop :=
  p ≠ r ∧ γ.d p ≠ minNeighborDist G γ.d p

/-- Guard of Action `CP` (Algorithm 1, `main.tex:352`): enabled at a non-root node `p` iff
`p.d = Dist_p` and `p.par.d + 1 ≠ p.d`. -/
public def cpEnabled (γ : Config G r) (p : V) : Prop :=
  ∃ hp : p ≠ r, γ.d p = minNeighborDist G γ.d p ∧ γ.d (γ.par p hp).1 + 1 ≠ γ.d p

/-- A node `p` is enabled in configuration `γ` iff one of its actions (`Root`, `CD`, or `CP`)
is enabled (`main.tex:374-376`). -/
public def nodeEnabled (γ : Config G r) (p : V) : Prop :=
  (p = r ∧ rootEnabled γ) ∨ cdEnabled γ p ∨ cpEnabled γ p

/-- If `CP` is enabled at `p`, then `γ.d p = minNeighborDist G γ.d p`. -/
public theorem cpEnabled_d_eq {γ : Config G r} {p : V} (h : cpEnabled γ p) :
    γ.d p = minNeighborDist G γ.d p :=
  h.choose_spec.1

/-- The root is enabled whenever `γ.d r ≠ 0`. -/
public theorem nodeEnabled_root_of_d_ne {γ : Config G r} (h : γ.d r ≠ 0) :
    nodeEnabled γ r :=
  Or.inl ⟨rfl, h⟩

/-- A non-root node is enabled whenever `γ.d p ≠ minNeighborDist G γ.d p`. -/
public theorem nodeEnabled_of_d_ne {γ : Config G r} {p : V} (hp : p ≠ r)
    (h : γ.d p ≠ minNeighborDist G γ.d p) :
    nodeEnabled γ p :=
  Or.inr (Or.inl ⟨hp, h⟩)

/-- A non-root node is enabled whenever `γ.d p = minNeighborDist G γ.d p` and
`γ.d (γ.par p hp).1 + 1 ≠ γ.d p`. -/
public theorem nodeEnabled_of_par_ne {γ : Config G r} {p : V} (hp : p ≠ r)
    (hd : γ.d p = minNeighborDist G γ.d p) (hpar : γ.d (γ.par p hp).1 + 1 ≠ γ.d p) :
    nodeEnabled γ p :=
  Or.inr (Or.inr ⟨hp, hd, hpar⟩)

/-- Actions `CD` and `CP` are locally mutually exclusive at every node. -/
public theorem not_cdEnabled_of_cpEnabled {γ : Config G r} {p : V} (h : cpEnabled γ p) :
    ¬ cdEnabled γ p := by
  rcases h with ⟨_, hd, _⟩
  rintro ⟨_, hne⟩
  exact hne hd

/-- `CD` is never enabled at the root. -/
public theorem not_cdEnabled_root (γ : Config G r) : ¬ cdEnabled γ r :=
  fun h ↦ h.1 rfl

/-- `CP` is never enabled at the root. -/
public theorem not_cpEnabled_root (γ : Config G r) : ¬ cpEnabled γ r :=
  fun ⟨hp, _, _⟩ ↦ hp rfl

/-- Atomic-state unfair-daemon step relation `Step` of Algorithm `BFS` (`main.tex:377-390`,
`main.tex:447-449`).

In a step `γ → γ'`, the unfair daemon activates a nonempty set `A` of enabled nodes. Each
activated node atomically executes its unique enabled action reading from `γ` and writing to `γ'`,
while non-activated nodes keep their state unchanged. -/
public def Step (G : SimpleGraph V) (r : V) (γ γ' : Config G r) : Prop :=
  ∃ A : Set V, A.Nonempty ∧ (∀ p ∈ A, nodeEnabled γ p) ∧
    (r ∈ A → γ'.d r = 0) ∧
    (r ∉ A → γ'.d r = γ.d r) ∧
    (∀ (p : V) (hp : p ≠ r), p ∈ A → cdEnabled γ p →
      γ'.d p = minNeighborDist G γ.d p ∧ γ'.par p hp = γ.par p hp) ∧
    (∀ (p : V) (hp : p ≠ r), p ∈ A → cpEnabled γ p →
      γ'.d p = γ.d p ∧ γ.d (γ'.par p hp).1 + 1 = γ.d p) ∧
    (∀ (p : V) (hp : p ≠ r), p ∉ A →
      γ'.d p = γ.d p ∧ γ'.par p hp = γ.par p hp)

/-- Root step relation `Step^(r)` (`main.tex:550-552`): a `Step` in which the root executes,
i.e., `γ.d r ≠ γ'.d r`. -/
public def RStep (G : SimpleGraph V) (r : V) (γ γ' : Config G r) : Prop :=
  Step G r γ γ' ∧ γ.d r ≠ γ'.d r

/-- Distance step relation `Step^(d)` (`main.tex:553-557`): a `Step` in which the root does not
execute (`γ.d r = γ'.d r`) and at least one non-root node changes its `d`-variable. -/
public def DStep (G : SimpleGraph V) (r : V) (γ γ' : Config G r) : Prop :=
  Step G r γ γ' ∧ γ.d r = γ'.d r ∧ ∃ p : V, γ.d p ≠ γ'.d p

/-- Parent step relation `Step^(p)` (`main.tex:558-561`): a `Step` in which all `d`-variables are
left unchanged (`∀ p, γ.d p = γ'.d p`). -/
public def PStep (G : SimpleGraph V) (r : V) (γ γ' : Config G r) : Prop :=
  Step G r γ γ' ∧ ∀ p : V, γ.d p = γ'.d p

/-- Every `RStep` is a `Step`. -/
public theorem rStep_to_step {γ γ' : Config G r} (h : RStep G r γ γ') : Step G r γ γ' :=
  h.1

/-- In any `RStep`, the root changes its `d`-value. -/
public theorem rStep_root_d_ne {γ γ' : Config G r} (h : RStep G r γ γ') : γ.d r ≠ γ'.d r :=
  h.2

/-- Every `DStep` is a `Step`. -/
public theorem dStep_to_step {γ γ' : Config G r} (h : DStep G r γ γ') : Step G r γ γ' :=
  h.1

/-- In any `DStep`, the root does not change its `d`-value. -/
public theorem dStep_root_d_eq {γ γ' : Config G r} (h : DStep G r γ γ') : γ.d r = γ'.d r :=
  h.2.1

/-- In any `DStep`, at least one node changes its `d`-value. -/
public theorem dStep_exists_d_ne {γ γ' : Config G r} (h : DStep G r γ γ') :
    ∃ p : V, γ.d p ≠ γ'.d p :=
  h.2.2

/-- Constructor for `DStep` from a `Step` preserving `r.d` and changing at least one `d`-value. -/
public theorem dStep_of_step {γ γ' : Config G r} (hstep : Step G r γ γ')
    (hr : γ.d r = γ'.d r) (hchg : ∃ p : V, γ.d p ≠ γ'.d p) :
    DStep G r γ γ' :=
  ⟨hstep, hr, hchg⟩

/-- A single-node `CD` update of a non-root node `p ≠ r` (leaving all other `d`-values and all
`par`-values unchanged) is a valid `Step`. -/
public theorem step_of_single_cd {γ γ' : Config G r} {p : V} (hp : p ≠ r)
    (hcd : γ.d p ≠ minNeighborDist G γ.d p)
    (hd_p : γ'.d p = minNeighborDist G γ.d p)
    (hd_other : ∀ q : V, q ≠ p → γ'.d q = γ.d q)
    (hpar : γ'.par = γ.par) :
    Step G r γ γ' := by
  refine ⟨{p}, ⟨p, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact Or.inr (Or.inl ⟨hp, hcd⟩)
  · intro hmem
    exact absurd (Set.mem_singleton_iff.mp hmem).symm hp
  · intro _
    exact hd_other r hp.symm
  · intro q hq hmem _
    have hqp : q = p := Set.mem_singleton_iff.mp hmem
    subst hqp
    exact ⟨hd_p, by rw [hpar]⟩
  · intro q _ hmem hcp
    have hqp : q = p := Set.mem_singleton_iff.mp hmem
    subst hqp
    exact absurd (cpEnabled_d_eq hcp) hcd
  · intro q hq hnot
    have hqp : q ≠ p := fun h ↦ hnot (Set.mem_singleton_iff.mpr h)
    exact ⟨hd_other q hqp, by rw [hpar]⟩

/-- Every `PStep` is a `Step`. -/
public theorem pStep_to_step {γ γ' : Config G r} (h : PStep G r γ γ') : Step G r γ γ' :=
  h.1

/-- In any `PStep`, every node keeps the same `d`-value. -/
public theorem pStep_d_eq {γ γ' : Config G r} (h : PStep G r γ γ') (p : V) : γ.d p = γ'.d p :=
  h.2 p

/-- In any `PStep`, the `d`-value function is unchanged. -/
public theorem pStep_d_fun_eq {γ γ' : Config G r} (h : PStep G r γ γ') : γ.d = γ'.d :=
  funext h.2

/-- In any `PStep`, every `CP`-enabled node in `γ'` was already `CP`-enabled in `γ`, and at least
one `CP`-enabled node in `γ` becomes `CP`-disabled in `γ'`. -/
public theorem pStep_cpEnabled_strict {γ γ' : Config G r} (h : PStep G r γ γ') :
    (∀ p : V, cpEnabled γ' p → cpEnabled γ p) ∧
    ∃ p : V, cpEnabled γ p ∧ ¬ cpEnabled γ' p := by
  obtain ⟨⟨A, ⟨p₀, hp₀A⟩, hA_en, hr_in, _, hcd, hcp, hout⟩, hd_eq⟩ := h
  have hd_fun : γ'.d = γ.d := (funext hd_eq).symm
  have hr_notA : r ∉ A := by
    intro hrA
    rcases hA_en r hrA with ⟨_, hr_ne⟩ | hcd_r | hcp_r
    · exact hr_ne (by rw [hd_eq r, hr_in hrA])
    · exact not_cdEnabled_root γ hcd_r
    · exact not_cpEnabled_root γ hcp_r
  have hA_cp : ∀ p ∈ A, cpEnabled γ p := by
    intro p hpA
    rcases hA_en p hpA with ⟨rfl, _⟩ | hcd_p | hcp_p
    · exact absurd hpA hr_notA
    · have hp_ne : p ≠ r := hcd_p.1
      have hupd := (hcd p hp_ne hpA hcd_p).1
      exact absurd (by rw [hd_eq p, hupd]) hcd_p.2
    · exact hcp_p
  refine ⟨?_, ⟨p₀, hA_cp p₀ hp₀A, ?_⟩⟩
  · intro p ⟨hp, hdist', hpar'⟩
    by_cases hpA : p ∈ A
    · exact hA_cp p hpA
    · have hpar_eq : γ'.par p hp = γ.par p hp := (hout p hp hpA).2
      refine ⟨hp, ?_, ?_⟩
      · simpa only [hd_fun] using hdist'
      · simpa only [hd_fun, hpar_eq] using hpar'
  · intro ⟨hp₀, _, hpar'⟩
    have hcp₀ : cpEnabled γ p₀ := hA_cp p₀ hp₀A
    have hupd := (hcp p₀ hp₀ hp₀A hcp₀).2
    exact hpar' (by simpa only [hd_fun] using hupd)

/-- Exact partition of `Step` into `RStep ⊔ DStep ⊔ PStep` (`main.tex:546-548`). -/
public theorem step_iff_partition {γ γ' : Config G r} :
    Step G r γ γ' ↔ (RStep G r ⊔ (DStep G r ⊔ PStep G r)) γ γ' := by
  constructor
  · intro hstep
    by_cases hr : γ.d r = γ'.d r
    · by_cases hd : ∀ p, γ.d p = γ'.d p
      · exact Or.inr (Or.inr ⟨hstep, hd⟩)
      · push Not at hd
        exact Or.inr (Or.inl ⟨hstep, hr, hd⟩)
    · exact Or.inl ⟨hstep, hr⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- In any `RStep`, the root's distance estimate is set to `0` and strictly decreases. -/
public theorem rStep_root_d_eq_zero {γ γ' : Config G r} (h : RStep G r γ γ') :
    γ'.d r = 0 ∧ γ'.d r < γ.d r := by
  obtain ⟨⟨A, _, _, hr_in, hr_out, _, _, _⟩, hr_ne⟩ := h
  have hrA : r ∈ A := by_contra fun hnot ↦ hr_ne (hr_out hnot).symm
  have hzero : γ'.d r = 0 := hr_in hrA
  refine ⟨hzero, ?_⟩
  omega

/-- In any `Step`, if a non-root node `p ≠ r` changes its `d`-value, then `γ'.d p` equals
`minNeighborDist G γ.d p`. -/
public theorem step_d_eq_minNeighborDist_of_ne {γ γ' : Config G r} (hstep : Step G r γ γ')
    {p : V} (hp : p ≠ r) (hne : γ'.d p ≠ γ.d p) :
    γ'.d p = minNeighborDist G γ.d p := by
  obtain ⟨A, _, hA_en, _, _, hcd, hcp, hout⟩ := hstep
  by_cases hpA : p ∈ A
  · rcases hA_en p hpA with ⟨rfl, _⟩ | hcd_en | hcp_en
    · exact absurd rfl hp
    · exact (hcd p hp hpA hcd_en).1
    · exact absurd (hcp p hp hpA hcp_en).1 hne
  · exact absurd (hout p hp hpA).1 hne

/-- In any `DStep`, any node `p` whose `d`-value changes is a non-root node and updates to
`minNeighborDist G γ.d p`. -/
public theorem dStep_ne_root_of_d_ne {γ γ' : Config G r} (hstep : DStep G r γ γ')
    {p : V} (hne : γ'.d p ≠ γ.d p) :
    p ≠ r ∧ γ'.d p = minNeighborDist G γ.d p := by
  have hp : p ≠ r := by
    intro hpr
    subst hpr
    exact hne hstep.2.1.symm
  exact ⟨hp, step_d_eq_minNeighborDist_of_ne hstep.1 hp hne⟩

/-- In a connected graph, a configuration is terminal (`Relation.Normal (Step G r)`) iff no node
is enabled (`main.tex:380-382`). -/
public theorem normal_step_iff (hconn : G.Connected) {γ : Config G r} :
    Relation.Normal (Step G r) γ ↔ ∀ p : V, ¬ nodeEnabled γ p := by
  classical
  constructor
  · intro hnorm p hp_en
    apply hnorm
    rcases hp_en with ⟨hpr, hr_en⟩ | hcd_en | hcp_en
    · subst hpr
      refine ⟨{ d := fun q ↦ if q = p then 0 else γ.d q, par := γ.par }, {p}, ⟨p, rfl⟩, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rw [Set.mem_singleton_iff.mp hq]
        exact Or.inl ⟨rfl, hr_en⟩
      · intro _; simp
      · intro hnot; exact absurd rfl hnot
      · intro q hq hmem _; exact absurd (Set.mem_singleton_iff.mp hmem) hq
      · intro q hq hmem _; exact absurd (Set.mem_singleton_iff.mp hmem) hq
      · intro q hq _; simp [hq]
    · refine ⟨{ d := fun q ↦ if q = p then minNeighborDist G γ.d p else γ.d q, par := γ.par },
        {p}, ⟨p, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rw [Set.mem_singleton_iff.mp hq]
        exact Or.inr (Or.inl hcd_en)
      · intro hmem; exact absurd (Set.mem_singleton_iff.mp hmem).symm hcd_en.1
      · intro _; simp [Ne.symm hcd_en.1]
      · intro q _ hmem _
        have hqp : q = p := Set.mem_singleton_iff.mp hmem
        subst hqp
        simp
      · intro q _ hmem hcp
        have hqp : q = p := Set.mem_singleton_iff.mp hmem
        subst hqp
        exact absurd hcd_en (not_cdEnabled_of_cpEnabled hcp)
      · intro q _ hnot
        have hqp : q ≠ p := fun h ↦ hnot (Set.mem_singleton_iff.mpr h)
        simp [hqp]
    · obtain ⟨hp, hd_eq, hpar_ne⟩ := hcp_en
      obtain ⟨q₀, hq₀_adj, hq₀_eq⟩ := exists_adj_minNeighborDist_eq hconn γ.d hp
      refine ⟨{ d := γ.d
                par := fun u hu ↦ if hup : u = p then ⟨q₀, hup ▸ hq₀_adj⟩ else γ.par u hu },
        {p}, ⟨p, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rw [Set.mem_singleton_iff.mp hq]
        exact Or.inr (Or.inr ⟨hp, hd_eq, hpar_ne⟩)
      · intro hmem; exact absurd (Set.mem_singleton_iff.mp hmem).symm hp
      · intro _; rfl
      · intro q _ hmem hcd
        have hqp : q = p := Set.mem_singleton_iff.mp hmem
        subst hqp
        exact absurd hcd (not_cdEnabled_of_cpEnabled ⟨hp, hd_eq, hpar_ne⟩)
      · intro q hq hmem _
        have hqp : q = p := Set.mem_singleton_iff.mp hmem
        subst hqp
        refine ⟨rfl, ?_⟩
        simp only [↓reduceDIte]
        rw [hd_eq, hq₀_eq]
      · intro q hq hnot
        have hqp : q ≠ p := fun h ↦ hnot (Set.mem_singleton_iff.mpr h)
        simp [hqp]
  · intro hdis ⟨γ', A, ⟨p, hpA⟩, hA_en, _⟩
    exact hdis p (hA_en p hpA)

/-! ### Deterministic List-Based Parent Selection (`Par_dist`, Algorithm 1) -/

/-- Deterministic `Par_dist` macro from Algorithm 1 (`main.tex:332-333`): given a constant local
list `nbrs p` of neighbors of each node `p` (with `q ∈ nbrs p ↔ G.Adj p q`), returns the first
channel `q` in `nbrs p` satisfying `γ.d q + 1 = γ.d p` whenever `γ.d p = Dist_p`. -/
public def parDist (nbrs : V → List V) (hnbrs : ∀ p q, q ∈ nbrs p ↔ G.Adj p q)
    (hconn : G.Connected) (γ : Config G r) (p : V) (hp : p ≠ r)
    (hd : γ.d p = minNeighborDist G γ.d p) : { q : V // G.Adj p q } :=
  have hex : ∃ q ∈ nbrs p, decide (γ.d q + 1 = γ.d p) = true := by
    obtain ⟨q, hadj, hq⟩ := exists_adj_minNeighborDist_eq hconn γ.d hp
    exact ⟨q, (hnbrs p q).mpr hadj, decide_eq_true (hq.symm.trans hd.symm)⟩
  have hsome : ((nbrs p).find? fun q ↦ decide (γ.d q + 1 = γ.d p)).isSome :=
    List.find?_isSome.mpr hex
  let q := ((nbrs p).find? fun q ↦ decide (γ.d q + 1 = γ.d p)).get hsome
  have hmem : q ∈ nbrs p := List.mem_of_find?_eq_some (Option.some_get hsome).symm
  ⟨q, (hnbrs p q).mp hmem⟩

/-- The neighbor returned by `parDist` satisfies `γ.d q + 1 = γ.d p`. -/
public theorem parDist_d_add_one (nbrs : V → List V) (hnbrs : ∀ p q, q ∈ nbrs p ↔ G.Adj p q)
    (hconn : G.Connected) (γ : Config G r) (p : V) (hp : p ≠ r)
    (hd : γ.d p = minNeighborDist G γ.d p) :
    γ.d (parDist nbrs hnbrs hconn γ p hp hd).1 + 1 = γ.d p := by
  have hex : ∃ q ∈ nbrs p, decide (γ.d q + 1 = γ.d p) = true := by
    obtain ⟨q, hadj, hq⟩ := exists_adj_minNeighborDist_eq hconn γ.d hp
    exact ⟨q, (hnbrs p q).mpr hadj, decide_eq_true (hq.symm.trans hd.symm)⟩
  have hsome : ((nbrs p).find? fun q ↦ decide (γ.d q + 1 = γ.d p)).isSome :=
    List.find?_isSome.mpr hex
  have hfind : (nbrs p).find? (fun q ↦ decide (γ.d q + 1 = γ.d p)) =
      some (parDist nbrs hnbrs hconn γ p hp hd).1 :=
    (Option.some_get hsome).symm
  have hdec := List.find?_some hfind
  exact of_decide_eq_true hdec

/-- Deterministic list-based atomic-state step relation implementing Algorithm 1 literally
(using `parDist` for Action `CP`). -/
public def DetStep (G : SimpleGraph V) (r : V) (nbrs : V → List V)
    (hnbrs : ∀ p q, q ∈ nbrs p ↔ G.Adj p q) (hconn : G.Connected)
    (γ γ' : Config G r) : Prop :=
  ∃ A : Set V, A.Nonempty ∧ (∀ p ∈ A, nodeEnabled γ p) ∧
    (r ∈ A → γ'.d r = 0) ∧
    (r ∉ A → γ'.d r = γ.d r) ∧
    (∀ (p : V) (hp : p ≠ r), p ∈ A → cdEnabled γ p →
      γ'.d p = minNeighborDist G γ.d p ∧ γ'.par p hp = γ.par p hp) ∧
    (∀ (p : V) (hp : p ≠ r), p ∈ A → ∀ hcp : cpEnabled γ p,
      γ'.d p = γ.d p ∧
      γ'.par p hp = parDist nbrs hnbrs hconn γ p hp (cpEnabled_d_eq hcp)) ∧
    (∀ (p : V) (hp : p ≠ r), p ∉ A →
      γ'.d p = γ.d p ∧ γ'.par p hp = γ.par p hp)

/-- Every deterministic list-based step `DetStep` is a valid `Step`. -/
public theorem detStep_le_step (nbrs : V → List V) (hnbrs : ∀ p q, q ∈ nbrs p ↔ G.Adj p q)
    (hconn : G.Connected) {γ γ' : Config G r}
    (h : DetStep G r nbrs hnbrs hconn γ γ') :
    Step G r γ γ' := by
  obtain ⟨A, hne, hA_en, hr_in, hr_out, hcd, hcp, hout⟩ := h
  refine ⟨A, hne, hA_en, hr_in, hr_out, hcd, ?_, hout⟩
  intro p hp hpA hcp_en
  obtain ⟨hd, hpar⟩ := hcp p hp hpA hcp_en
  refine ⟨hd, ?_⟩
  rw [hpar]
  exact parDist_d_add_one nbrs hnbrs hconn γ p hp (cpEnabled_d_eq hcp_en)

end Algorithm

end Papers.arxiv_2502_17035
