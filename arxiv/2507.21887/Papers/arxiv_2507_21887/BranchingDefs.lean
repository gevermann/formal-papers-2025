module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions for Multi-Type General (Crump–Mode–Jagers) Branching Processes

This module formalizes the foundational definitions of Subsections 2.1 and 2.2 of Kolesko,
Meiners, and Tomic (`arXiv:2507.21887v1`):

1. **Ulam–Harris genealogical notation (Subsection 2.1)**:
   - Ulam–Harris tree $\mathcal{I} = \mathrm{List}\;\mathbb{N}$, ancestor truncation
     $u|_k = u.\mathrm{take}\;k$ (`ulamTrunc`).
   - Multi-type general branching process `MultitypeBranchingProcess`: ancestor type
     $\tau(\varnothing) \in [p]$, nondecreasing offspring birth delays $X_{u, k}^i \in [0, \infty]$,
     offspring types $\tau(uk) \in [p]$, recursive types $\tau(u)$ (`nodeType`), birth times
     $S(u)$ (`birthTime`), generations $\mathcal{G}_n$ (`genSet`), family tree $\mathcal{T}$
     (`familyTree`), survival set $\mathcal{S}$ (`survivalSet`), coming generation $\mathcal{C}_t$
     (`comingGeneration`), counting processes $\mathcal{Z}_t^j, \mathcal{Z}_t$ (`typeCountProcess`,
     `countVectorProcess`), and offspring point processes $\xi_u^{i, j}, \xi_u$
     (`offspringPointProcess`, `offspringCount`, `nodePointProcess`).
2. **Probability law, intensity measures, Laplace transforms, and Assumptions (A1)–(A2)**:
   - I.i.d. branching law `IsIIDBranchingLaw`: the ancestor type $\tau(\varnothing)$ and the
     node reproduction arrays $\boldsymbol{\xi}_u$, $u \in \mathcal{I}$, are mutually independent
     and identically distributed across $u \in \mathcal{I}$.
   - Intensity measures $\mu^{i, j} = \mathbf{E}[\xi^{i, j}]$ (`intensityMeasure`), Laplace
     transforms $\mathcal{L}\mu^{i, j}$ (`laplaceIntensityENNReal`), domains
     $\mathcal{D}(\mathcal{L}\mu^{i, j})$ (`laplaceComponentDomain`) and
     $\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ (`laplaceDomain`), complex and real Laplace
     matrices $\mathcal{L}\boldsymbol{\mu}(z)$ (`laplaceMatrix`, `laplaceRealMatrix`), atom-at-zero
     matrix $\boldsymbol{\mu}(0)$ (`atomZeroMatrix`), Standing Assumption **(A1)**
     (`HasSubcriticalInstantOffspring`), and Standing Assumption **(A2)**
     (`IsMalthusianParameter`).

## Main declarations

* `Papers.«arxiv-2507.21887».ulamTrunc`, `Papers.«arxiv-2507.21887».MultitypeBranchingProcess`.
* `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.reproduction`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.nodeType`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.actualDelay`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.birthTime`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.birthTime_eq_sum_ulamTrunc`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.birthTime_mono_of_prefix`.
* `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.genSet`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.familyTree`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.survivalSet`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.comingGeneration`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.typeCountProcess`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.countVectorProcess`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.offspringPointProcess`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.offspringCount`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.nodePointProcess`.
* `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.IsIIDBranchingLaw`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.intensityMeasure`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.laplaceIntensityENNReal`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.laplaceComponentDomain`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.laplaceDomain`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.laplaceMatrix`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.laplaceRealMatrix`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.atomZeroMatrix`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.HasSubcriticalInstantOffspring`,
  `Papers.«arxiv-2507.21887».MultitypeBranchingProcess.IsMalthusianParameter`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Ulam–Harris genealogical notation (Subsection 2.1, lines 384–406) -/

/-- Generation-$k$ ancestor truncation $u|_k$ of an Ulam–Harris word $u \in \mathcal{I} =
\mathrm{List}\;\mathbb{N}$ (Subsection 2.1, lines 404–405): equals the prefix of $u$ in generation
$k$ if $k \le |u|$, and $u$ otherwise. -/
def ulamTrunc (u : List ℕ) (k : ℕ) : List ℕ :=
  u.take k

theorem ulamTrunc_def (u : List ℕ) (k : ℕ) :
    ulamTrunc u k = u.take k := by rfl

@[simp, grind =]
theorem ulamTrunc_zero (u : List ℕ) :
    ulamTrunc u 0 = [] :=
  List.take_zero

@[simp, grind =]
theorem ulamTrunc_of_length_le {u : List ℕ} {k : ℕ} (hk : u.length ≤ k) :
    ulamTrunc u k = u :=
  List.take_of_length_le hk

@[simp, grind =]
theorem length_ulamTrunc_of_le {u : List ℕ} {k : ℕ} (hk : k ≤ u.length) :
    (ulamTrunc u k).length = k :=
  List.length_take_of_le hk

theorem ulamTrunc_isPrefix (u : List ℕ) (k : ℕ) :
    ulamTrunc u k <+: u :=
  List.take_prefix k u

/-! ### 2. Multi-type general branching process (Subsection 2.1, lines 329–456) -/

/-- A multi-type general (Crump–Mode–Jagers) branching process with $p$ types on a measurable
space $\Omega$ (Subsection 2.1):
- `ancestorType`: type $\tau(\varnothing) \in [p]$ of the ancestor $\varnothing = []$ born at
  time $0$,
- `birthDelay u i k ω`: relative birth time $X_{u, k}^i(\omega) \in [0, \infty]$ of the $k$-th
  offspring of individual $u \in \mathcal{I}$ when $u$ has type $i \in [p]$ (with
  $X_{u, k}^i = \top$ indicating fewer than $k + 1$ offspring), nondecreasing in $k$,
- `childType u i k ω`: type $\tau(uk) \in [p]$ of the $k$-th offspring of individual $u$ when $u$
  has type $i$. -/
@[ext]
structure MultitypeBranchingProcess (p : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Type $\tau(\varnothing) \in [p]$ of the ancestor individual $\varnothing$. -/
  ancestorType : Ω → Fin p
  /-- Relative birth time $X_{u, k}^i \in [0, \infty]$ of the $k$-th child of node $u$ of
  type $i$. -/
  birthDelay : List ℕ → Fin p → ℕ → Ω → ℝ≥0∞
  /-- Offspring type $\tau(uk) \in [p]$ of the $k$-th child of node $u$ of type $i$. -/
  childType : List ℕ → Fin p → ℕ → Ω → Fin p
  /-- Ordering assumption $0 \le X_1 \le X_2 \le \dots$ (Subsection 2.1, line 373). -/
  birthDelay_mono : ∀ u i ω, Monotone (fun k ↦ birthDelay u i k ω)
  /-- Measurability of the ancestor's type $\tau(\varnothing)$. -/
  measurable_ancestorType : Measurable ancestorType
  /-- Measurability of each offspring birth delay $X_{u, k}^i$. -/
  measurable_birthDelay : ∀ u i k, Measurable (birthDelay u i k)
  /-- Measurability of each offspring type $\tau(uk)$. -/
  measurable_childType : ∀ u i k, Measurable (childType u i k)

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-- Bundled reproduction array $\boldsymbol{\xi}_u(\omega) = ((X_{u, k}^i(\omega),
\tau_{u, k}^i(\omega)))_{i \in [p],\, k \in \mathbb{N}}$ of node $u \in \mathcal{I}$
(Subsection 2.1, lines 407–414). -/
def reproduction (u : List ℕ) (ω : Ω) : Fin p → ℕ → ℝ≥0∞ × Fin p :=
  fun i k ↦ (B.birthDelay u i k ω, B.childType u i k ω)

theorem reproduction_def (u : List ℕ) (ω : Ω) :
    B.reproduction u ω = fun i k ↦ (B.birthDelay u i k ω, B.childType u i k ω) := by rfl

@[simp, grind =]
theorem reproduction_apply (u : List ℕ) (ω : Ω) (i : Fin p) (k : ℕ) :
    B.reproduction u ω i k = (B.birthDelay u i k ω, B.childType u i k ω) := by rfl

@[fun_prop]
theorem measurable_reproduction (u : List ℕ) : Measurable (B.reproduction u) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
    (B.measurable_birthDelay u i k).prodMk (B.measurable_childType u i k)

/-- Combined measurable family indexing the ancestor type at `none` and the node reproduction
array $\boldsymbol{\xi}_u$ at `some u`. -/
def nodeFamily : Option (List ℕ) → Ω → Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p)
  | none, ω => Sum.inl (B.ancestorType ω)
  | some u, ω => Sum.inr (B.reproduction u ω)

@[simp, grind =]
theorem nodeFamily_none (ω : Ω) :
    B.nodeFamily none ω = Sum.inl (B.ancestorType ω) := by rfl

@[simp, grind =]
theorem nodeFamily_some (u : List ℕ) (ω : Ω) :
    B.nodeFamily (some u) ω = Sum.inr (B.reproduction u ω) := by rfl

@[fun_prop]
theorem measurable_nodeFamily (o : Option (List ℕ)) : Measurable (B.nodeFamily o) := by
  cases o with
  | none => exact measurable_inl.comp B.measurable_ancestorType
  | some u => exact measurable_inr.comp (B.measurable_reproduction u)

/-- Recursive type $\tau(u) \in [p]$ of individual $u \in \mathcal{I}$ (Subsection 2.1,
lines 418–442). -/
def nodeType (u : List ℕ) (ω : Ω) : Fin p :=
  List.reverseRecOn u (B.ancestorType ω) (fun v k ih ↦ B.childType v ih k ω)

theorem nodeType_def (u : List ℕ) (ω : Ω) :
    B.nodeType u ω =
      List.reverseRecOn u (B.ancestorType ω) (fun v k ih ↦ B.childType v ih k ω) := by rfl

@[simp, grind =]
theorem nodeType_nil (ω : Ω) :
    B.nodeType [] ω = B.ancestorType ω := by
  simp [nodeType_def]

@[simp, grind =]
theorem nodeType_snoc (u : List ℕ) (k : ℕ) (ω : Ω) :
    B.nodeType (u ++ [k]) ω = B.childType u (B.nodeType u ω) k ω := by
  simp [nodeType_def]

/-- Actual birth delay $X_{u, k}(\omega) = X_{u, k}^{\tau(u)}(\omega) \in [0, \infty]$ of the $k$-th
child of individual $u \in \mathcal{I}$ (Subsection 2.1, line 431). -/
def actualDelay (u : List ℕ) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  B.birthDelay u (B.nodeType u ω) k ω

theorem actualDelay_def (u : List ℕ) (k : ℕ) (ω : Ω) :
    B.actualDelay u k ω = B.birthDelay u (B.nodeType u ω) k ω := by rfl

/-- Birth time $S(u) \in [0, \infty]$ of individual $u \in \mathcal{I}$ (Subsection 2.1,
line 444), defined recursively by $S(\varnothing) = 0$ and $S(uk) = S(u) + X_{u, k}$. -/
def birthTime (u : List ℕ) (ω : Ω) : ℝ≥0∞ :=
  List.reverseRecOn u 0 (fun v k ih ↦ ih + B.actualDelay v k ω)

theorem birthTime_def (u : List ℕ) (ω : Ω) :
    B.birthTime u ω = List.reverseRecOn u 0 (fun v k ih ↦ ih + B.actualDelay v k ω) := by rfl

@[simp, grind =]
theorem birthTime_nil (ω : Ω) :
    B.birthTime [] ω = 0 := by
  simp [birthTime_def]

@[simp, grind =]
theorem birthTime_snoc (u : List ℕ) (k : ℕ) (ω : Ω) :
    B.birthTime (u ++ [k]) ω = B.birthTime u ω + B.actualDelay u k ω := by
  simp [birthTime_def]

@[fun_prop]
theorem measurable_nodeType (u : List ℕ) : Measurable (B.nodeType u) := by
  induction u using List.reverseRecOn with
  | nil =>
    have hfn : B.nodeType [] = B.ancestorType := funext B.nodeType_nil
    rw [hfn]
    exact B.measurable_ancestorType
  | append_singleton v k ih =>
    have hfn : B.nodeType (v ++ [k]) = fun ω ↦ B.childType v (B.nodeType v ω) k ω :=
      funext (B.nodeType_snoc v k)
    rw [hfn]
    have hm : Measurable (fun (pair : Fin p × Ω) ↦ B.childType v pair.1 k pair.2) :=
      measurable_from_prod_countable_right fun i ↦ B.measurable_childType v i k
    exact hm.comp (ih.prodMk measurable_id)

@[fun_prop]
theorem measurable_actualDelay (u : List ℕ) (k : ℕ) : Measurable (B.actualDelay u k) := by
  have hm : Measurable (fun (pair : Fin p × Ω) ↦ B.birthDelay u pair.1 k pair.2) :=
    measurable_from_prod_countable_right fun i ↦ B.measurable_birthDelay u i k
  exact hm.comp ((B.measurable_nodeType u).prodMk measurable_id)

@[fun_prop]
theorem measurable_birthTime (u : List ℕ) : Measurable (B.birthTime u) := by
  induction u using List.reverseRecOn with
  | nil =>
    have hfn : B.birthTime [] = fun _ ↦ (0 : ℝ≥0∞) := funext B.birthTime_nil
    rw [hfn]
    exact measurable_const
  | append_singleton v k ih =>
    have hfn : B.birthTime (v ++ [k]) = fun ω ↦ B.birthTime v ω + B.actualDelay v k ω :=
      funext (B.birthTime_snoc v k)
    rw [hfn]
    exact ih.add (B.measurable_actualDelay v k)

/-- **Path sum formula for birth times** (Subsection 2.1, line 444):
$S(u) = \sum_{k=0}^{|u|-1} X_{u|_k, u_k}$. -/
theorem birthTime_eq_sum_ulamTrunc (u : List ℕ) (ω : Ω) :
    B.birthTime u ω =
      ∑ m ∈ range u.length, B.actualDelay (ulamTrunc u m) (u.getD m 0) ω := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v k ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ, birthTime_snoc, ih]
    congr 1
    · refine sum_congr rfl fun m hm ↦ ?_
      have hlt : m < v.length := mem_range.mp hm
      have htake : ulamTrunc (v ++ [k]) m = ulamTrunc v m := by
        simp [ulamTrunc_def, List.take_append_of_le_length hlt.le]
      have hget : (v ++ [k]).getD m 0 = v.getD m 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [htake, hget]
    · have htake : ulamTrunc (v ++ [k]) v.length = v := by
        simp [ulamTrunc_def]
      have hget : (v ++ [k]).getD v.length 0 = k := by
        simp [List.getD_eq_getElem?_getD]
      rw [htake, hget]

/-- **Ancestor birth-time monotonicity** (Proof of Theorem 2.1, line 1012):
if $u \preceq v$ ($u$ is an ancestor of $v$), then $S(u) \le S(v)$. -/
theorem birthTime_mono_of_prefix {u v : List ℕ} (huv : u <+: v) (ω : Ω) :
    B.birthTime u ω ≤ B.birthTime v ω := by
  rcases huv with ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w' k ih =>
    rw [← List.append_assoc, birthTime_snoc]
    exact ih.trans le_self_add

/-- Generation $n$ of the branching process, $\mathcal{G}_n = \{u \in \mathcal{I} : |u| = n
\text{ and } S(u) < \infty\}$ (Subsection 2.1, lines 418–437). -/
def genSet (n : ℕ) (ω : Ω) : Set (List ℕ) :=
  {u : List ℕ | u.length = n ∧ B.birthTime u ω < ⊤}

theorem genSet_def (n : ℕ) (ω : Ω) :
    B.genSet n ω = {u : List ℕ | u.length = n ∧ B.birthTime u ω < ⊤} := by rfl

@[simp, grind =]
theorem mem_genSet_iff {n : ℕ} {ω : Ω} {u : List ℕ} :
    u ∈ B.genSet n ω ↔ u.length = n ∧ B.birthTime u ω < ⊤ := by rfl

/-- Generation $0$ is $\mathcal{G}_0 = \{\varnothing\}$ (Subsection 2.1, line 418). -/
@[simp, grind =]
theorem genSet_zero (ω : Ω) :
    B.genSet 0 ω = {[]} := by
  ext u
  simp only [mem_genSet_iff, List.length_eq_zero_iff, mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  simp [ENNReal.zero_lt_top]

/-- Generation $n + 1$ recursion $\mathcal{G}_{n+1} = \{uk \in \mathcal{I} : u \in \mathcal{G}_n
\text{ and } X_{u, k} < \infty\}$ (Subsection 2.1, line 436). -/
theorem genSet_succ (n : ℕ) (ω : Ω) :
    B.genSet (n + 1) ω =
      {w : List ℕ | ∃ u ∈ B.genSet n ω, ∃ k : ℕ, w = u ++ [k] ∧ B.actualDelay u k ω < ⊤} := by
  ext w
  simp only [mem_genSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hlen, hlt⟩
    cases w using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton u k =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      rw [birthTime_snoc, ENNReal.add_lt_top] at hlt
      exact ⟨u, ⟨hlen, hlt.1⟩, k, rfl, hlt.2⟩
  · rintro ⟨u, ⟨hlen, hu⟩, k, rfl, hk⟩
    simp [hlen, birthTime_snoc, ENNReal.add_lt_top, hu, hk]

/-- The family tree $\mathcal{T} = \bigcup_{n \in \mathbb{N}_0} \mathcal{G}_n$ of all alive
individuals (Subsection 2.1, line 440). -/
def familyTree (ω : Ω) : Set (List ℕ) :=
  ⋃ n : ℕ, B.genSet n ω

theorem familyTree_def (ω : Ω) :
    B.familyTree ω = ⋃ n : ℕ, B.genSet n ω := by rfl

@[simp, grind =]
theorem mem_familyTree_iff {ω : Ω} {u : List ℕ} :
    u ∈ B.familyTree ω ↔ B.birthTime u ω < ⊤ := by
  simp [familyTree_def, mem_genSet_iff]

/-- The survival set $\mathcal{S} = \bigcap_{n \ge 1} \{\#\mathcal{G}_n \ge 1\}$ (Subsection 2.2,
line 505). -/
def survivalSet : Set Ω :=
  ⋂ n : ℕ, {ω : Ω | (B.genSet (n + 1) ω).Nonempty}

theorem survivalSet_def :
    B.survivalSet = ⋂ n : ℕ, {ω : Ω | (B.genSet (n + 1) ω).Nonempty} := by rfl

/-- The coming generation $\mathcal{C}_t = \{uj \in \mathcal{T} : S(u) \le t < S(uj)\}$ at time
$t \ge 0$ (Theorem 2.1, line 703). -/
def comingGeneration (t : ℝ) (ω : Ω) : Set (List ℕ) :=
  {w : List ℕ | ∃ u : List ℕ, ∃ k : ℕ,
    w = u ++ [k] ∧ w ∈ B.familyTree ω ∧
    B.birthTime u ω ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < B.birthTime w ω}

theorem comingGeneration_def (t : ℝ) (ω : Ω) :
    B.comingGeneration t ω =
      {w : List ℕ | ∃ u : List ℕ, ∃ k : ℕ,
        w = u ++ [k] ∧ w ∈ B.familyTree ω ∧
        B.birthTime u ω ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < B.birthTime w ω} := by rfl

@[simp, grind =]
theorem mem_comingGeneration_snoc_iff (t : ℝ) (ω : Ω) (u : List ℕ) (k : ℕ) :
    u ++ [k] ∈ B.comingGeneration t ω ↔
      u ++ [k] ∈ B.familyTree ω ∧
        B.birthTime u ω ≤ ENNReal.ofReal t ∧
        ENNReal.ofReal t < B.birthTime (u ++ [k]) ω := by
  simp only [comingGeneration_def, mem_ofPred_eq]
  constructor
  · rintro ⟨u', k', heq, hmem, hle, hlt⟩
    have hdrop : (u ++ [k]).dropLast = (u' ++ [k']).dropLast := congrArg List.dropLast heq
    rw [List.dropLast_concat, List.dropLast_concat] at hdrop
    subst hdrop
    have hk : k = k' := List.singleton_inj.mp (List.append_cancel_left heq)
    subst hk
    exact ⟨hmem, hle, hlt⟩
  · rintro ⟨hmem, hle, hlt⟩
    exact ⟨u, k, rfl, hmem, hle, hlt⟩

/-- Type-$j$ counting process $\mathcal{Z}_t^j = \sum_{u \in \mathcal{T}}
\mathbf{1}_{\{j\}}(\tau(u)) \mathbf{1}_{[0, \infty)}(t - S(u))$ (Subsection 2.1, line 448). -/
def typeCountProcess (t : ℝ) (j : Fin p) (ω : Ω) : ℝ≥0∞ :=
  ∑' u : List ℕ,
    {u : List ℕ | u ∈ B.familyTree ω ∧ B.nodeType u ω = j ∧
      B.birthTime u ω ≤ ENNReal.ofReal t}.indicator 1 u

theorem typeCountProcess_def (t : ℝ) (j : Fin p) (ω : Ω) :
    B.typeCountProcess t j ω =
      ∑' u : List ℕ,
        {u : List ℕ | u ∈ B.familyTree ω ∧ B.nodeType u ω = j ∧
          B.birthTime u ω ≤ ENNReal.ofReal t}.indicator 1 u := by rfl

/-- Vector counting process $\mathcal{Z}_t = (\mathcal{Z}_t^1, \dots, \mathcal{Z}_t^p)$
(Subsection 2.1, line 453). -/
def countVectorProcess (t : ℝ) (ω : Ω) : Fin p → ℝ≥0∞ :=
  fun j ↦ B.typeCountProcess t j ω

theorem countVectorProcess_def (t : ℝ) (ω : Ω) :
    B.countVectorProcess t ω = fun j ↦ B.typeCountProcess t j ω := by rfl

/-- Offspring point process $\xi_u^{i, j}(\omega)$ of birth times of type-$j$ children produced
by individual $u$ when of type $i$ (Subsection 2.1, lines 337–349, 407–412). -/
def offspringPointProcess (u : List ℕ) (i j : Fin p) (ω : Ω) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    {k : ℕ | B.birthDelay u i k ω < ⊤ ∧ B.childType u i k ω = j}.indicator
      (fun k ↦ Measure.dirac (B.birthDelay u i k ω).toReal) k

theorem offspringPointProcess_def (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringPointProcess u i j ω =
      Measure.sum fun k : ℕ ↦
        {k : ℕ | B.birthDelay u i k ω < ⊤ ∧ B.childType u i k ω = j}.indicator
          (fun k ↦ Measure.dirac (B.birthDelay u i k ω).toReal) k := by rfl

/-- Each offspring point process $\xi_u^{i, j}$ is supported on $[0, \infty)$
(Subsection 2.1, line 338). -/
@[simp, grind =]
theorem offspringPointProcess_Iio_zero (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringPointProcess u i j ω (Set.Iio (0 : ℝ)) = 0 := by
  rw [offspringPointProcess_def, Measure.sum_apply _ measurableSet_Iio]
  have hzero :
      (fun k : ℕ ↦
        ({k' : ℕ | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = j}.indicator
          (fun k' ↦ Measure.dirac (B.birthDelay u i k' ω).toReal) k) (Set.Iio (0 : ℝ))) = 0 := by
    ext k
    by_cases h : k ∈ {k' : ℕ | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = j}
    · rw [indicator_of_mem h, Measure.dirac_apply' _ measurableSet_Iio,
        indicator_of_notMem (by simp), Pi.zero_apply]
    · simp [indicator_of_notMem h]
  simp [hzero]

/-- Total number of type-$j$ offspring $N_u^{i, j} = \xi_u^{i, j}([0, \infty)) \in \mathbb{N}_0
\cup \{\infty\}$ (Subsection 2.1, line 339). -/
def offspringCount (u : List ℕ) (i j : Fin p) (ω : Ω) : ℝ≥0∞ :=
  B.offspringPointProcess u i j ω (Set.Ici (0 : ℝ))

theorem offspringCount_def (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringCount u i j ω = B.offspringPointProcess u i j ω (Set.Ici (0 : ℝ)) := by rfl

/-- Total offspring point process $\xi_u = \sum_{j=1}^p \xi_u^{\tau(u), j}$ of individual $u$
(Subsection 2.1, lines 364, 427). -/
def nodePointProcess (u : List ℕ) (ω : Ω) : Measure ℝ :=
  Measure.sum fun j : Fin p ↦ B.offspringPointProcess u (B.nodeType u ω) j ω

theorem nodePointProcess_def (u : List ℕ) (ω : Ω) :
    B.nodePointProcess u ω =
      Measure.sum fun j : Fin p ↦ B.offspringPointProcess u (B.nodeType u ω) j ω := by rfl

/-! ### 3. I.i.d. branching law, intensity measures, Laplace transforms, and (A1)–(A3) -/

/-- **I.i.d. branching law** (`arXiv:2507.21887v1`, Subsection 2.1, lines 407–416):
under probability measure $P$, the ancestor's type $\tau(\varnothing)$ and the node reproduction
arrays $(\boldsymbol{\xi}_u)_{u \in \mathcal{I}}$ are mutually independent, and each
$\boldsymbol{\xi}_u$ has the same distribution as $\boldsymbol{\xi}_\varnothing$. -/
structure IsIIDBranchingLaw (P : Measure Ω) : Prop where
  /-- $P$ is a probability measure on $\Omega$. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- $\tau(\varnothing)$ and $(\boldsymbol{\xi}_u)_{u \in \mathcal{I}}$ are mutually
  independent under $P$. -/
  iIndepFun : iIndepFun B.nodeFamily P
  /-- Every $\boldsymbol{\xi}_u$ is identically distributed with $\boldsymbol{\xi}_\varnothing$. -/
  identDistrib : ∀ u : List ℕ, Measure.map (B.reproduction u) P = Measure.map (B.reproduction []) P

/-- The intensity measure $\mu^{i, j} := \mathbf{E}[\xi^{i, j}]$ of the ancestor's offspring point
process $\xi_\varnothing^{i, j}$ under probability measure $P$ (Subsection 2.2, line 460). -/
def intensityMeasure (P : Measure Ω) (i j : Fin p) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    (P.restrict {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j}).map
      (fun ω ↦ (B.birthDelay [] i k ω).toReal)

theorem intensityMeasure_def (P : Measure Ω) (i j : Fin p) :
    B.intensityMeasure P i j =
      Measure.sum fun k : ℕ ↦
        (P.restrict {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j}).map
          (fun ω ↦ (B.birthDelay [] i k ω).toReal) := by rfl

/-- Every intensity measure $\mu^{i, j}$ is supported on $[0, \infty)$. -/
@[simp, grind =]
theorem intensityMeasure_Iio_zero (P : Measure Ω) (i j : Fin p) :
    B.intensityMeasure P i j (Set.Iio (0 : ℝ)) = 0 := by
  rw [intensityMeasure_def, Measure.sum_apply _ measurableSet_Iio]
  have hzero :
      (fun k : ℕ ↦
        (P.restrict {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j}).map
          (fun ω ↦ (B.birthDelay [] i k ω).toReal) (Set.Iio (0 : ℝ))) = 0 := by
    ext k
    have hm : Measurable (fun ω : Ω ↦ (B.birthDelay [] i k ω).toReal) :=
      ENNReal.measurable_toReal.comp (B.measurable_birthDelay [] i k)
    rw [Measure.map_apply hm measurableSet_Iio]
    have hempty : (fun ω : Ω ↦ (B.birthDelay [] i k ω).toReal) ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
      ext ω; simp [ENNReal.toReal_nonneg]
    simp [hempty]
  simp [hzero]

/-- For every measurable set $s \subseteq \mathbb{R}$, $\mu^{i, j}(s) =
\mathbf{E}[\xi_\varnothing^{i, j}(s)]$ (Subsection 2.2, line 460). -/
theorem intensityMeasure_apply (P : Measure Ω) (i j : Fin p) {s : Set ℝ}
    (hs : MeasurableSet s) :
    B.intensityMeasure P i j s = ∫⁻ ω, B.offspringPointProcess [] i j ω s ∂P := by
  rw [intensityMeasure_def, Measure.sum_apply _ hs]
  have hfn (k : ℕ) :
      (fun ω : Ω ↦
        ({k' : ℕ | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j}.indicator
          (fun k' ↦ Measure.dirac (B.birthDelay [] i k' ω).toReal) k) s) =
      ((fun ω : Ω ↦ (B.birthDelay [] i k ω).toReal) ⁻¹' s ∩
        {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j}).indicator 1 := by
    ext ω
    by_cases hω : B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j
    · have hk : k ∈ {k' : ℕ | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j} := hω
      rw [indicator_of_mem hk, Measure.dirac_apply' _ hs]
      by_cases hxs : (B.birthDelay [] i k ω).toReal ∈ s
      · have hmem : ω ∈ (fun ω' : Ω ↦ (B.birthDelay [] i k ω').toReal) ⁻¹' s ∩
          {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j} := ⟨hxs, hω⟩
        simp [hxs, hmem]
      · have hmem : ω ∉ (fun ω' : Ω ↦ (B.birthDelay [] i k ω').toReal) ⁻¹' s ∩
          {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j} := fun h ↦ hxs h.1
        simp [hxs, hmem]
    · have hk : k ∉ {k' : ℕ | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j} := hω
      have hmem : ω ∉ (fun ω' : Ω ↦ (B.birthDelay [] i k ω').toReal) ⁻¹' s ∩
        {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j} := fun h ↦ hω h.2
      simp [indicator_of_notMem hk, indicator_of_notMem hmem]
  have hterm : ∀ k : ℕ,
      (P.restrict {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j}).map
        (fun ω ↦ (B.birthDelay [] i k ω).toReal) s =
      ∫⁻ ω,
        ({k' : ℕ | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j}.indicator
          (fun k' ↦ Measure.dirac (B.birthDelay [] i k' ω).toReal) k) s ∂P := fun k ↦ by
    have hE : MeasurableSet {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j} :=
      ((B.measurable_birthDelay [] i k) measurableSet_Iio).inter
        ((B.measurable_childType [] i k) (MeasurableSingletonClass.measurableSet_singleton j))
    have hm : Measurable (fun ω : Ω ↦ (B.birthDelay [] i k ω).toReal) :=
      ENNReal.measurable_toReal.comp (B.measurable_birthDelay [] i k)
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
      ← lintegral_indicator_one ((hm hs).inter hE), ← hfn k]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · refine lintegral_congr fun ω ↦ ?_
    rw [offspringPointProcess_def, Measure.sum_apply _ hs]
  · intro k
    have hE : MeasurableSet {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j} :=
      ((B.measurable_birthDelay [] i k) measurableSet_Iio).inter
        ((B.measurable_childType [] i k) (MeasurableSingletonClass.measurableSet_singleton j))
    have hm : Measurable (fun ω : Ω ↦ (B.birthDelay [] i k ω).toReal) :=
      ENNReal.measurable_toReal.comp (B.measurable_birthDelay [] i k)
    rw [hfn k]
    exact (measurable_const.indicator ((hm hs).inter hE)).aemeasurable

/-- Real Laplace transform $\mathcal{L}\mu^{i, j} : \mathbb{R} \to [0, \infty]$ of the intensity
measure $\mu^{i, j}$, defined by $\theta \mapsto \int_{[0, \infty)} e^{-\theta x} \,
\mu^{i, j}(\mathrm{d}x)$ (Subsection 2.2, line 464). -/
def laplaceIntensityENNReal (P : Measure Ω) (i j : Fin p) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x)) ∂(B.intensityMeasure P i j)

theorem laplaceIntensityENNReal_def (P : Measure Ω) (i j : Fin p) (θ : ℝ) :
    B.laplaceIntensityENNReal P i j θ =
      ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x)) ∂(B.intensityMeasure P i j) :=
  by rfl

/-- Domain $\mathcal{D}(\mathcal{L}\mu^{i, j}) = \{z \in \mathbb{C} :
\mathcal{L}\mu^{i, j}(\mathrm{Re}(z)) < \infty\}$ (Subsection 2.2, line 468). -/
def laplaceComponentDomain (P : Measure Ω) (i j : Fin p) : Set ℂ :=
  {z : ℂ | B.laplaceIntensityENNReal P i j z.re < ⊤}

theorem laplaceComponentDomain_def (P : Measure Ω) (i j : Fin p) :
    B.laplaceComponentDomain P i j =
      {z : ℂ | B.laplaceIntensityENNReal P i j z.re < ⊤} := by rfl

/-- Matrix Laplace transform domain
$\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) = \bigcap_{i, j \in [p]}
\mathcal{D}(\mathcal{L}\mu^{i, j})$ (Subsection 2.2, lines 472–474). -/
def laplaceDomain (P : Measure Ω) : Set ℂ :=
  ⋂ (i : Fin p) (j : Fin p), B.laplaceComponentDomain P i j

theorem laplaceDomain_def (P : Measure Ω) :
    B.laplaceDomain P = ⋂ (i : Fin p) (j : Fin p), B.laplaceComponentDomain P i j := by rfl

@[simp, grind =]
theorem mem_laplaceDomain_iff {P : Measure Ω} {z : ℂ} :
    z ∈ B.laplaceDomain P ↔ ∀ i j : Fin p, B.laplaceIntensityENNReal P i j z.re < ⊤ := by
  simp [laplaceDomain_def, laplaceComponentDomain_def]

/-- Complex Laplace transform matrix $\mathcal{L}\boldsymbol{\mu}(z) =
\left(\int_{[0, \infty)} e^{-z x} \, \mu^{i, j}(\mathrm{d}x)\right)_{i, j \in [p]}$
(Subsection 2.2, lines 466–474). -/
def laplaceMatrix (P : Measure Ω) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun (i j : Fin p) ↦
    ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂(B.intensityMeasure P i j)

theorem laplaceMatrix_def (P : Measure Ω) (z : ℂ) :
    B.laplaceMatrix P z =
      Matrix.of fun (i j : Fin p) ↦
        ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂(B.intensityMeasure P i j) := by rfl

@[simp, grind =]
theorem laplaceMatrix_apply (P : Measure Ω) (z : ℂ) (i j : Fin p) :
    B.laplaceMatrix P z i j =
      ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂(B.intensityMeasure P i j) := by rfl

/-- Real nonnegative Laplace transform matrix $\mathcal{L}\boldsymbol{\mu}(\theta) \in
\mathbb{R}^{p \times p}$ for $\theta \in \mathbb{R}$ (Subsection 2.2, line 475). -/
def laplaceRealMatrix (P : Measure Ω) (θ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (i j : Fin p) ↦ (B.laplaceIntensityENNReal P i j θ).toReal

theorem laplaceRealMatrix_def (P : Measure Ω) (θ : ℝ) :
    B.laplaceRealMatrix P θ =
      Matrix.of fun (i j : Fin p) ↦ (B.laplaceIntensityENNReal P i j θ).toReal := by rfl

@[simp, grind =]
theorem laplaceRealMatrix_apply (P : Measure Ω) (θ : ℝ) (i j : Fin p) :
    B.laplaceRealMatrix P θ i j = (B.laplaceIntensityENNReal P i j θ).toReal := by rfl

theorem laplaceRealMatrix_nonneg (P : Measure Ω) (θ : ℝ) (i j : Fin p) :
    0 ≤ B.laplaceRealMatrix P θ i j :=
  ENNReal.toReal_nonneg

/-- Atom-at-zero intensity matrix $\boldsymbol{\mu}(0) = (\mu^{i, j}(\{0\}))_{i, j \in [p]}$
(Subsection 2.2, line 485). -/
def atomZeroMatrix (P : Measure Ω) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (i j : Fin p) ↦ (B.intensityMeasure P i j {(0 : ℝ)}).toReal

theorem atomZeroMatrix_def (P : Measure Ω) :
    B.atomZeroMatrix P =
      Matrix.of fun (i j : Fin p) ↦ (B.intensityMeasure P i j {(0 : ℝ)}).toReal := by rfl

@[simp, grind =]
theorem atomZeroMatrix_apply (P : Measure Ω) (i j : Fin p) :
    B.atomZeroMatrix P i j = (B.intensityMeasure P i j {(0 : ℝ)}).toReal := by rfl

/-- **Standing Assumption (A1)** (`\label{ass:subcritical instant offspring}`, line 485):
the spectral radius $\rho_{\boldsymbol{\mu}(0)}$ of $\boldsymbol{\mu}(0)$ satisfies
$\rho_{\boldsymbol{\mu}(0)} < 1$. -/
def HasSubcriticalInstantOffspring (P : Measure Ω) : Prop :=
  (B.atomZeroMatrix P).perronRoot < 1

theorem hasSubcriticalInstantOffspring_def (P : Measure Ω) :
    B.HasSubcriticalInstantOffspring P ↔ (B.atomZeroMatrix P).perronRoot < 1 := by rfl

/-- **Standing Assumption (A2)** (`\label{ass:Malthusian parameter}`, lines 488–496):
$\alpha > 0$ is the maximal Malthusian parameter such that
$\alpha \in \mathcal{D}(\mathcal{L}\boldsymbol{\mu})$,
$\rho_{\mathcal{L}\boldsymbol{\mu}(\alpha)} = 1$, and
$\rho_{\mathcal{L}\boldsymbol{\mu}(\theta)} < 1$ for all $\theta > \alpha$. -/
def IsMalthusianParameter (P : Measure Ω) (α : ℝ) : Prop :=
  0 < α ∧ (α : ℂ) ∈ B.laplaceDomain P ∧
    (B.laplaceRealMatrix P α).perronRoot = 1 ∧
    ∀ θ : ℝ, α < θ → (B.laplaceRealMatrix P θ).perronRoot < 1

theorem isMalthusianParameter_def (P : Measure Ω) (α : ℝ) :
    B.IsMalthusianParameter P α ↔
      0 < α ∧ (α : ℂ) ∈ B.laplaceDomain P ∧
        (B.laplaceRealMatrix P α).perronRoot = 1 ∧
        ∀ θ : ℝ, α < θ → (B.laplaceRealMatrix P θ).perronRoot < 1 := by rfl

/-- Weighted offspring integral $\int_{[0, \infty)} (1 + s^{k - 1}) e^{-\theta s} \,
\xi_u^{i, j}(\mathrm{d}s) \in [0, \infty]$ of order $k$ at $\theta \in \mathbb{R}$
(Assumption **(A3)**, Subsection 2.4, line 800). -/
def offspringWeightedENNReal (k : ℕ) (θ : ℝ) (u : List ℕ) (i j : Fin p) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal ((1 + s ^ (k - 1)) * Real.exp (-θ * s))
    ∂(B.offspringPointProcess u i j ω)

theorem offspringWeightedENNReal_def (k : ℕ) (θ : ℝ) (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringWeightedENNReal k θ u i j ω =
      ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal ((1 + s ^ (k - 1)) * Real.exp (-θ * s))
        ∂(B.offspringPointProcess u i j ω) := by rfl

/-- **Assumption (A3)** (`\label{ass:L^q norm}`, Subsection 2.4, line 800):
for $1 < q \le 2$, pole order $k = \mathtt{k}_\lambda$, and $\theta = \mathrm{Re}(\lambda)$,
$\mathbf{E}[(\int_{[0, \infty)} (1 + s^{k - 1}) e^{-\theta s} \,
\xi^{i, j}(\mathrm{d}s))^q] < \infty$ for all $i, j \in [p]$. -/
def HasFiniteLqOffspringMoment (P : Measure Ω) (k : ℕ) (q θ : ℝ) : Prop :=
  1 < q ∧ q ≤ 2 ∧
    ∀ i j : Fin p, ∫⁻ ω, (B.offspringWeightedENNReal k θ [] i j ω) ^ q ∂P < ⊤

theorem hasFiniteLqOffspringMoment_def (P : Measure Ω) (k : ℕ) (q θ : ℝ) :
    B.HasFiniteLqOffspringMoment P k q θ ↔
      1 < q ∧ q ≤ 2 ∧
        ∀ i j : Fin p, ∫⁻ ω, (B.offspringWeightedENNReal k θ [] i j ω) ^ q ∂P < ⊤ := by rfl

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
