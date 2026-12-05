module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Disjointness-Compliable Set Families and Edge-Cover Problems: Core Definitions

Core definitions for the formalization of Zeev Nutov and Anael Vaknin,
*Approximation and parameterized algorithms for covering disjointness-compliable set families*
(`arXiv:2512.20180`).

## Main definitions

* `EdgeCoversSet`, `EdgeSetCoversSet`, `CoversFamily`, `IsFeasibleCover`, `IsMinimalCover`,
  `edgeSetCost`, `IsOptimalCover`: edge covers of set families on finite `SimpleGraph`s.
* `IsDisjointnessCompliable`, `IsSymmetric`, `IsProper`, `IsMonotone`, `IsUncrossable`,
  `IsTerminalSeparable`: set-family axioms (Definition `d:dc`, Section 1, Remark in Section 4,
  and the terminal-separability condition for Section 5).
* `IsCore`, `cores`, `terminals`, `haloFamily`, `IsRestrictedCover`: cores, terminals, halo
  families, and restricted halo covers (Section 1).
* `edgeGraph`, `uncontract`, `residualFamily`, `numCores`, `coreReduction`, `density`: contracted
  residual instances and core-reduction density (Sections 1 and 3).
* `IsSpider`, `IsTSpider`: spiders and terminal spiders (Section 3).
* `QuotaTreeInstance`, `GP2PInstance`, `MultirootQuotaTreeInstance`,
  `MultiInstanceQuotaTreeInstance`, `MultirootGroupSteinerInstance`, `CoveringSteinerInstance`,
  `MultirootCoveringSteinerInstance`, `SteinerForestInstance`: combinatorial network-design
  instances and their associated set families (Sections 1, 4, and 6).
-/

public section

namespace Papers.arxiv_2512_20180

open SimpleGraph

section Covering

variable {V : Type*}

/-- The spanning graph `(V, J)` induced by a finite set of edges `J`. -/
@[expose] def edgeGraph (J : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (J : Set (Sym2 V))

/-- An edge `e` covers a vertex set `A` if it has exactly one endpoint in `A`
(`main.tex:119`). -/
def EdgeCoversSet (e : Sym2 V) (A : Finset V) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A

/-- An edge set `J` covers a vertex set `A` if some edge in `J` covers `A`
(`main.tex:120`). -/
def EdgeSetCoversSet (J : Finset (Sym2 V)) (A : Finset V) : Prop :=
  ∃ e ∈ J, EdgeCoversSet e A

/-- An edge set `J` covers a set family `ℱ` (is an `ℱ`-cover) if `J` covers every `A ∈ ℱ`
(`main.tex:121-122`). -/
def CoversFamily (ℱ : Set (Finset V)) (J : Finset (Sym2 V)) : Prop :=
  ∀ A ∈ ℱ, EdgeSetCoversSet J A

/-- An edge set `J` is a feasible `ℱ`-cover in `G` if `J ⊆ E(G)` and `J` covers `ℱ`. -/
def IsFeasibleCover (G : SimpleGraph V) (ℱ : Set (Finset V)) (J : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ J, e ∈ G.edgeSet) ∧ CoversFamily ℱ J

/-- An edge set `J` is an inclusion-minimal `ℱ`-cover in `G` (`main.tex:418`). -/
def IsMinimalCover (G : SimpleGraph V) (ℱ : Set (Finset V)) (J : Finset (Sym2 V)) : Prop :=
  IsFeasibleCover G ℱ J ∧ ∀ J' ⊂ J, ¬ CoversFamily ℱ J'

/-- The total cost `c(J) = ∑ e ∈ J, c e` of an edge set `J`. -/
def edgeSetCost (c : Sym2 V → ℝ) (J : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ J, c e

/-- An edge set `J` is an optimal `ℱ`-cover in `(G, c)` (`main.tex:134`). -/
def IsOptimalCover (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (J : Finset (Sym2 V)) : Prop :=
  IsFeasibleCover G ℱ J ∧ ∀ J', IsFeasibleCover G ℱ J' → edgeSetCost c J ≤ edgeSetCost c J'

/-- An edge set `J` is an inclusion-minimal optimal `ℱ`-cover in `(G, c)` (`main.tex:563`). -/
def IsMinimalOptimalCover (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (J : Finset (Sym2 V)) : Prop :=
  IsOptimalCover G c ℱ J ∧ IsMinimalCover G ℱ J

/-- Endpoints of edges in `J` (`V_J`). -/
def edgeVerts [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ J, v ∈ e)

/-- Degree of a vertex `v` in an edge set `J` (number of edges in `J` incident to `v`). -/
def edgeDeg [DecidableEq V] (J : Finset (Sym2 V)) (v : V) : ℕ :=
  (J.filter (fun e => v ∈ e)).card

theorem edgeCoversSet_iff {e : Sym2 V} {A : Finset V} :
    EdgeCoversSet e A ↔ ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A := Iff.rfl

theorem edgeSetCoversSet_iff {J : Finset (Sym2 V)} {A : Finset V} :
    EdgeSetCoversSet J A ↔ ∃ e ∈ J, EdgeCoversSet e A := Iff.rfl

theorem coversFamily_iff {ℱ : Set (Finset V)} {J : Finset (Sym2 V)} :
    CoversFamily ℱ J ↔ ∀ A ∈ ℱ, EdgeSetCoversSet J A := Iff.rfl

theorem isFeasibleCover_iff {G : SimpleGraph V} {ℱ : Set (Finset V)} {J : Finset (Sym2 V)} :
    IsFeasibleCover G ℱ J ↔ (∀ e ∈ J, e ∈ G.edgeSet) ∧ CoversFamily ℱ J := Iff.rfl

theorem IsFeasibleCover.subset_edgeSet {G : SimpleGraph V} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} (h : IsFeasibleCover G ℱ J) : ∀ e ∈ J, e ∈ G.edgeSet := h.1

theorem IsFeasibleCover.coversFamily {G : SimpleGraph V} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} (h : IsFeasibleCover G ℱ J) : CoversFamily ℱ J := h.2

theorem isMinimalCover_iff {G : SimpleGraph V} {ℱ : Set (Finset V)} {J : Finset (Sym2 V)} :
    IsMinimalCover G ℱ J ↔ IsFeasibleCover G ℱ J ∧ ∀ J' ⊂ J, ¬ CoversFamily ℱ J' := Iff.rfl

theorem IsMinimalCover.isFeasibleCover {G : SimpleGraph V} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} (h : IsMinimalCover G ℱ J) : IsFeasibleCover G ℱ J := h.1

theorem isOptimalCover_iff {G : SimpleGraph V} {c : Sym2 V → ℝ} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} :
    IsOptimalCover G c ℱ J ↔
      IsFeasibleCover G ℱ J ∧ ∀ J', IsFeasibleCover G ℱ J' → edgeSetCost c J ≤ edgeSetCost c J' :=
  Iff.rfl

theorem IsOptimalCover.isFeasibleCover {G : SimpleGraph V} {c : Sym2 V → ℝ} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} (h : IsOptimalCover G c ℱ J) : IsFeasibleCover G ℱ J := h.1

theorem IsOptimalCover.le_cost {G : SimpleGraph V} {c : Sym2 V → ℝ} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} (h : IsOptimalCover G c ℱ J) {J' : Finset (Sym2 V)}
    (hJ' : IsFeasibleCover G ℱ J') : edgeSetCost c J ≤ edgeSetCost c J' := h.2 J' hJ'

theorem isMinimalOptimalCover_iff {G : SimpleGraph V} {c : Sym2 V → ℝ} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} :
    IsMinimalOptimalCover G c ℱ J ↔ IsOptimalCover G c ℱ J ∧ IsMinimalCover G ℱ J := Iff.rfl

theorem IsMinimalOptimalCover.isOptimalCover {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {ℱ : Set (Finset V)} {J : Finset (Sym2 V)} (h : IsMinimalOptimalCover G c ℱ J) :
    IsOptimalCover G c ℱ J := h.1

theorem IsMinimalOptimalCover.isMinimalCover {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {ℱ : Set (Finset V)} {J : Finset (Sym2 V)} (h : IsMinimalOptimalCover G c ℱ J) :
    IsMinimalCover G ℱ J := h.2

theorem edgeSetCost_eq_sum (c : Sym2 V → ℝ) (J : Finset (Sym2 V)) :
    edgeSetCost c J = ∑ e ∈ J, c e := by rfl

theorem edgeDeg_eq_card [DecidableEq V] (J : Finset (Sym2 V)) (v : V) :
    edgeDeg J v = (J.filter (fun e => v ∈ e)).card := by rfl

theorem edgeCoversSet_mk_iff {u v : V} {A : Finset V} :
    EdgeCoversSet s(u, v) A ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, v, rfl, hu, hv⟩
    · exact ⟨v, u, Sym2.eq_swap, hv, hu⟩

theorem edgeCoversSet_compl_iff [Fintype V] [DecidableEq V] {e : Sym2 V} {A : Finset V} :
    EdgeCoversSet e Aᶜ ↔ EdgeCoversSet e A := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeCoversSet_mk_iff, Finset.mem_compl]
    tauto

theorem not_edgeCoversSet_empty (e : Sym2 V) : ¬ EdgeCoversSet e ∅ := by
  rintro ⟨u, _, _, hu, _⟩
  exact Finset.notMem_empty u hu

theorem not_edgeCoversSet_univ [Fintype V] (e : Sym2 V) : ¬ EdgeCoversSet e Finset.univ := by
  rintro ⟨_, v, _, _, hv⟩
  exact hv (Finset.mem_univ v)

theorem edgeSetCoversSet_compl_iff [Fintype V] [DecidableEq V]
    {J : Finset (Sym2 V)} {A : Finset V} :
    EdgeSetCoversSet J Aᶜ ↔ EdgeSetCoversSet J A := by
  simp only [EdgeSetCoversSet, edgeCoversSet_compl_iff]

theorem edgeSetCoversSet_mono {J₁ J₂ : Finset (Sym2 V)} {A : Finset V} (hsub : J₁ ⊆ J₂)
    (h : EdgeSetCoversSet J₁ A) : EdgeSetCoversSet J₂ A := by
  obtain ⟨e, he, hcov⟩ := h
  exact ⟨e, hsub he, hcov⟩

theorem coversFamily_mono {ℱ : Set (Finset V)} {J₁ J₂ : Finset (Sym2 V)} (hsub : J₁ ⊆ J₂)
    (h : CoversFamily ℱ J₁) : CoversFamily ℱ J₂ :=
  fun A hA => edgeSetCoversSet_mono hsub (h A hA)

theorem notMem_empty_of_coversFamily {ℱ : Set (Finset V)} {J : Finset (Sym2 V)}
    (hJ : CoversFamily ℱ J) : (∅ : Finset V) ∉ ℱ := by
  intro h
  obtain ⟨e, _, hcov⟩ := hJ ∅ h
  exact not_edgeCoversSet_empty e hcov

theorem notMem_univ_of_coversFamily [Fintype V] {ℱ : Set (Finset V)} {J : Finset (Sym2 V)}
    (hJ : CoversFamily ℱ J) : (Finset.univ : Finset V) ∉ ℱ := by
  intro h
  obtain ⟨e, _, hcov⟩ := hJ Finset.univ h
  exact not_edgeCoversSet_univ e hcov

theorem isMinimalCover_iff_erase [DecidableEq V] {G : SimpleGraph V} {ℱ : Set (Finset V)}
    {J : Finset (Sym2 V)} :
    IsMinimalCover G ℱ J ↔
      IsFeasibleCover G ℱ J ∧ ∀ e ∈ J, ¬ CoversFamily ℱ (J.erase e) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, fun e he => hmin (J.erase e) (Finset.erase_ssubset he)⟩
  · rintro ⟨hfeas, herase⟩
    refine ⟨hfeas, fun J' hJ' hcov => ?_⟩
    obtain ⟨e, heJ, heJ'⟩ := Finset.exists_of_ssubset hJ'
    have hsub : J' ⊆ J.erase e := Finset.subset_erase.mpr ⟨hJ'.subset, heJ'⟩
    exact herase e heJ (coversFamily_mono hsub hcov)

theorem edgeGraph_adj_iff {J : Finset (Sym2 V)} {u v : V} :
    (edgeGraph J).Adj u v ↔ s(u, v) ∈ J ∧ u ≠ v := by
  simp [edgeGraph, SimpleGraph.fromEdgeSet_adj]

theorem edgeGraph_le_of_subset {G : SimpleGraph V} {J : Finset (Sym2 V)}
    (hJ : ∀ e ∈ J, e ∈ G.edgeSet) : edgeGraph J ≤ G := by
  intro u v huv
  rw [edgeGraph_adj_iff] at huv
  exact (G.mem_edgeSet.mp (hJ _ huv.1))

theorem edgeSetCost_empty (c : Sym2 V → ℝ) : edgeSetCost c ∅ = 0 := by
  simp [edgeSetCost]

theorem edgeSetCost_nonneg {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) (J : Finset (Sym2 V)) :
    0 ≤ edgeSetCost c J :=
  Finset.sum_nonneg fun e _ => hc e

theorem edgeSetCost_mono {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {J₁ J₂ : Finset (Sym2 V)}
    (hsub : J₁ ⊆ J₂) : edgeSetCost c J₁ ≤ edgeSetCost c J₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hc e

theorem edgeSetCost_union_le [DecidableEq V] {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    (J₁ J₂ : Finset (Sym2 V)) :
    edgeSetCost c (J₁ ∪ J₂) ≤ edgeSetCost c J₁ + edgeSetCost c J₂ := by
  unfold edgeSetCost
  have h := Finset.sum_union_inter (s₁ := J₁) (s₂ := J₂) (f := c)
  have hinter : 0 ≤ ∑ e ∈ J₁ ∩ J₂, c e := Finset.sum_nonneg fun e _ => hc e
  linarith

theorem edgeSetCost_union_of_disjoint [DecidableEq V] (c : Sym2 V → ℝ) {J₁ J₂ : Finset (Sym2 V)}
    (hdisj : Disjoint J₁ J₂) :
    edgeSetCost c (J₁ ∪ J₂) = edgeSetCost c J₁ + edgeSetCost c J₂ :=
  Finset.sum_union hdisj

theorem mem_edgeVerts_iff [Fintype V] [DecidableEq V] {J : Finset (Sym2 V)} {v : V} :
    v ∈ edgeVerts J ↔ ∃ e ∈ J, v ∈ e := by
  simp [edgeVerts]

/-- Every feasible instance with nonnegative edge costs admits an inclusion-minimal optimal
cover. -/
theorem exists_isMinimalOptimalCover [Finite V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {ℱ : Set (Finset V)}
    (hfeas : ∃ J, IsFeasibleCover G ℱ J) :
    ∃ J, IsMinimalOptimalCover G c ℱ J := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let allFeas : Finset (Finset (Sym2 V)) :=
    Finset.univ.filter (fun J => IsFeasibleCover G ℱ J)
  have hne : allFeas.Nonempty := by
    obtain ⟨J₀, hJ₀⟩ := hfeas
    exact ⟨J₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₀⟩⟩
  obtain ⟨J₁, hJ₁_mem, hJ₁_min⟩ := Finset.exists_min_image allFeas (edgeSetCost c) hne
  let optFeas : Finset (Finset (Sym2 V)) :=
    allFeas.filter (fun J => edgeSetCost c J = edgeSetCost c J₁)
  have hopt_ne : optFeas.Nonempty :=
    ⟨J₁, Finset.mem_filter.mpr ⟨hJ₁_mem, rfl⟩⟩
  obtain ⟨J, hJ_mem, hJ_card⟩ := Finset.exists_min_image optFeas Finset.card hopt_ne
  rw [Finset.mem_filter] at hJ_mem
  have hJ_feas : IsFeasibleCover G ℱ J := (Finset.mem_filter.mp hJ_mem.1).2
  have hJ_opt : IsOptimalCover G c ℱ J := by
    refine ⟨hJ_feas, fun J' hJ' => ?_⟩
    rw [hJ_mem.2]
    exact hJ₁_min J' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩)
  refine ⟨J, hJ_opt, hJ_feas, fun J' hJ' hcov' => ?_⟩
  have hJ'_feas : IsFeasibleCover G ℱ J' :=
    ⟨fun e he => hJ_feas.1 e (hJ'.subset he), hcov'⟩
  have hJ'_all : J' ∈ allFeas := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'_feas⟩
  have hle₁ : edgeSetCost c J' ≤ edgeSetCost c J := edgeSetCost_mono hc hJ'.subset
  have hle₂ : edgeSetCost c J ≤ edgeSetCost c J' := hJ_opt.2 J' hJ'_feas
  have heq : edgeSetCost c J' = edgeSetCost c J₁ := le_antisymm hle₁ hle₂ |>.trans hJ_mem.2
  have hJ'_opt : J' ∈ optFeas := Finset.mem_filter.mpr ⟨hJ'_all, heq⟩
  have hcard_le : J.card ≤ J'.card := hJ_card J' hJ'_opt
  have hcard_lt : J'.card < J.card := Finset.card_lt_card hJ'
  omega

end Covering

section SetFamilyAxioms

variable {V : Type*}

/-- A set family `ℱ` is **disjointness-compliable** if `A' ⊆ A ∈ ℱ` implies `A' ∈ ℱ` or
`A \ A' ∈ ℱ` (Definition `d:dc`, `main.tex:145-147`). -/
def IsDisjointnessCompliable [DecidableEq V] (ℱ : Set (Finset V)) : Prop :=
  ∀ ⦃A A' : Finset V⦄, A ∈ ℱ → A' ⊆ A → A' ∈ ℱ ∨ A \ A' ∈ ℱ

/-- A set family `ℱ` is **symmetric** if `A ∈ ℱ` implies `V \ A ∈ ℱ` (`main.tex:148`). -/
def IsSymmetric [Fintype V] [DecidableEq V] (ℱ : Set (Finset V)) : Prop :=
  ∀ ⦃A : Finset V⦄, A ∈ ℱ → Aᶜ ∈ ℱ

/-- A set family `ℱ` is **proper** if it is disjointness-compliable and symmetric
(Definition `d:dc`, `main.tex:148`). -/
def IsProper [Fintype V] [DecidableEq V] (ℱ : Set (Finset V)) : Prop :=
  IsDisjointnessCompliable ℱ ∧ IsSymmetric ℱ

/-- A set family `ℱ` is **monotone** if `∅ ≠ A' ⊆ A ∈ ℱ` implies `A' ∈ ℱ`
(Remark, `main.tex:681`). -/
def IsMonotone (ℱ : Set (Finset V)) : Prop :=
  ∀ ⦃A A' : Finset V⦄, A ∈ ℱ → A'.Nonempty → A' ⊆ A → A' ∈ ℱ

/-- A set family `ℱ` is **uncrossable** if `A, B ∈ ℱ` implies `A ∩ B, A ∪ B ∈ ℱ` or
`A \ B, B \ A ∈ ℱ` (`main.tex:158-159`). -/
def IsUncrossable [DecidableEq V] (ℱ : Set (Finset V)) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ∈ ℱ → B ∈ ℱ →
    (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)

/-- An `ℱ`-**core** is an inclusion-minimal member of `ℱ` (`main.tex:283-284`). -/
def IsCore (ℱ : Set (Finset V)) (C : Finset V) : Prop :=
  C ∈ ℱ ∧ ∀ C' ⊂ C, C' ∉ ℱ

/-- The family `𝒞_ℱ` of all `ℱ`-cores (`main.tex:285`). -/
def cores (ℱ : Set (Finset V)) : Set (Finset V) :=
  {C | IsCore ℱ C}

/-- The set `T` of terminals (singleton members of `ℱ`, `main.tex:434-435`). -/
noncomputable def terminals [Fintype V] (ℱ : Set (Finset V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ({v} : Finset V) ∈ ℱ)

theorem mem_terminals_iff [Fintype V] {ℱ : Set (Finset V)} {v : V} :
    v ∈ terminals ℱ ↔ ({v} : Finset V) ∈ ℱ := by
  classical
  simp [terminals]

/-- The **halo-family** `ℱ(C)` of a core `C` consists of all sets in `ℱ` containing no `ℱ`-core
distinct from `C` (`main.tex:286-287`). -/
def haloFamily (ℱ : Set (Finset V)) (C : Finset V) : Set (Finset V) :=
  {A ∈ ℱ | ∀ C', IsCore ℱ C' → C' ≠ C → ¬ C' ⊆ A}

/-- An edge set `J` is a **restricted `ℱ(C)`-cover** if `J` covers `ℱ(C)` in `G` and no edge of
`J` has an endpoint in an `ℱ`-core distinct from `C` (`main.tex:300-301`). -/
def IsRestrictedCover (G : SimpleGraph V) (ℱ : Set (Finset V)) (C : Finset V)
    (J : Finset (Sym2 V)) : Prop :=
  IsFeasibleCover G (haloFamily ℱ C) J ∧
    ∀ e ∈ J, ∀ C', IsCore ℱ C' → C' ≠ C → ∀ v ∈ C', v ∉ e

/-- A set family `ℱ` is **terminal-separable** if every `A ∈ ℱ` remains in `ℱ` upon deleting
either `T \ S` or `S` for any subset `S ⊆ T` of terminals. This is the exact structural
condition satisfied by rooted-monotone unions (Multiroot Quota Tree, Multiroot Covering Steiner,
and `{-1, 0, n}`-G-P2P) under which the Section 5 non-symmetric DP decomposition is sound. -/
def IsTerminalSeparable [Fintype V] [DecidableEq V] (ℱ : Set (Finset V)) : Prop :=
  ∀ ⦃A : Finset V⦄, A ∈ ℱ → ∀ S : Finset V, S ⊆ terminals ℱ →
    A \ (terminals ℱ \ S) ∈ ℱ ∨ A \ S ∈ ℱ

/-- A set `A` **divides** a set `S` if both `S ∩ A` and `S \ A` are nonempty
(`main.tex:969`). -/
def Divides [DecidableEq V] (A S : Finset V) : Prop :=
  (S ∩ A).Nonempty ∧ (S \ A).Nonempty

/-- The subfamily `ℱ_S = {A ∈ ℱ : A divides S}` (`main.tex:970-972`). -/
def dividingFamily [DecidableEq V] (ℱ : Set (Finset V)) (S : Finset V) : Set (Finset V) :=
  {A ∈ ℱ | Divides A S}

/-- The restriction of `ℱ` to `V \ (T \ S)` (`main.tex:1077-1078`). -/
def restrictedFamily [Fintype V] [DecidableEq V] (ℱ : Set (Finset V)) (S : Finset V) :
    Set (Finset V) :=
  {A ∈ ℱ | Disjoint A (terminals ℱ \ S)}

theorem isDisjointnessCompliable_iff [DecidableEq V] {ℱ : Set (Finset V)} :
    IsDisjointnessCompliable ℱ ↔
      ∀ ⦃A A' : Finset V⦄, A ∈ ℱ → A' ⊆ A → A' ∈ ℱ ∨ A \ A' ∈ ℱ := Iff.rfl

theorem isSymmetric_iff [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)} :
    IsSymmetric ℱ ↔ ∀ ⦃A : Finset V⦄, A ∈ ℱ → Aᶜ ∈ ℱ := Iff.rfl

theorem isProper_iff [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)} :
    IsProper ℱ ↔ IsDisjointnessCompliable ℱ ∧ IsSymmetric ℱ := Iff.rfl

theorem IsProper.isDisjointnessCompliable [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)}
    (h : IsProper ℱ) : IsDisjointnessCompliable ℱ := h.1

theorem IsProper.isSymmetric [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)}
    (h : IsProper ℱ) : IsSymmetric ℱ := h.2

theorem isMonotone_iff {ℱ : Set (Finset V)} :
    IsMonotone ℱ ↔ ∀ ⦃A A' : Finset V⦄, A ∈ ℱ → A'.Nonempty → A' ⊆ A → A' ∈ ℱ := Iff.rfl

theorem isUncrossable_iff [DecidableEq V] {ℱ : Set (Finset V)} :
    IsUncrossable ℱ ↔
      ∀ ⦃A B : Finset V⦄, A ∈ ℱ → B ∈ ℱ →
        (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ) := Iff.rfl

theorem isCore_iff {ℱ : Set (Finset V)} {C : Finset V} :
    IsCore ℱ C ↔ C ∈ ℱ ∧ ∀ C' ⊂ C, C' ∉ ℱ := Iff.rfl

theorem IsCore.mem {ℱ : Set (Finset V)} {C : Finset V} (h : IsCore ℱ C) : C ∈ ℱ := h.1

theorem IsCore.minimal {ℱ : Set (Finset V)} {C : Finset V} (h : IsCore ℱ C) :
    ∀ C' ⊂ C, C' ∉ ℱ := h.2

theorem mem_cores_iff {ℱ : Set (Finset V)} {C : Finset V} :
    C ∈ cores ℱ ↔ IsCore ℱ C := Iff.rfl

theorem mem_haloFamily_iff {ℱ : Set (Finset V)} {C A : Finset V} :
    A ∈ haloFamily ℱ C ↔ A ∈ ℱ ∧ ∀ C', IsCore ℱ C' → C' ≠ C → ¬ C' ⊆ A := Iff.rfl

theorem isRestrictedCover_iff {G : SimpleGraph V} {ℱ : Set (Finset V)} {C : Finset V}
    {J : Finset (Sym2 V)} :
    IsRestrictedCover G ℱ C J ↔
      IsFeasibleCover G (haloFamily ℱ C) J ∧
        ∀ e ∈ J, ∀ C', IsCore ℱ C' → C' ≠ C → ∀ v ∈ C', v ∉ e := Iff.rfl

theorem isTerminalSeparable_iff [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)} :
    IsTerminalSeparable ℱ ↔
      ∀ ⦃A : Finset V⦄, A ∈ ℱ → ∀ S : Finset V, S ⊆ terminals ℱ →
        A \ (terminals ℱ \ S) ∈ ℱ ∨ A \ S ∈ ℱ := Iff.rfl

theorem divides_iff [DecidableEq V] {A S : Finset V} :
    Divides A S ↔ (S ∩ A).Nonempty ∧ (S \ A).Nonempty := Iff.rfl

theorem mem_dividingFamily_iff [DecidableEq V] {ℱ : Set (Finset V)} {S A : Finset V} :
    A ∈ dividingFamily ℱ S ↔ A ∈ ℱ ∧ Divides A S := Iff.rfl

theorem mem_restrictedFamily_iff [Fintype V] [DecidableEq V] {ℱ : Set (Finset V)}
    {S A : Finset V} :
    A ∈ restrictedFamily ℱ S ↔ A ∈ ℱ ∧ Disjoint A (terminals ℱ \ S) := Iff.rfl

end SetFamilyAxioms

section Residual

variable {V : Type*} [Fintype V]

/-- The uncontracted vertex set corresponding to a subset `B` of connected components of
`(V, J)`. -/
noncomputable def uncontract (J : Finset (Sym2 V))
    (B : Finset (edgeGraph J).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (edgeGraph J).connectedComponentMk v ∈ B)

theorem mem_uncontract_iff {J : Finset (Sym2 V)}
    {B : Finset (edgeGraph J).ConnectedComponent} {v : V} :
    v ∈ uncontract J B ↔ (edgeGraph J).connectedComponentMk v ∈ B := by
  classical
  simp [uncontract]

/-- The vertices belonging to a connected component `c` of `(V, J)`. -/
noncomputable def compVerts (J : Finset (Sym2 V))
    (c : (edgeGraph J).ConnectedComponent) : Finset V :=
  uncontract J {c}

theorem compVerts_eq_uncontract {J : Finset (Sym2 V)} {c : (edgeGraph J).ConnectedComponent} :
    compVerts J c = uncontract J {c} := by rfl

theorem mem_compVerts_iff {J : Finset (Sym2 V)} {c : (edgeGraph J).ConnectedComponent} {v : V} :
    v ∈ compVerts J c ↔ (edgeGraph J).connectedComponentMk v = c := by
  simp [compVerts, mem_uncontract_iff]

/-- The edges of `J` lying inside a connected component `c` of `(V, J)`. -/
noncomputable def compEdges (J : Finset (Sym2 V))
    (c : (edgeGraph J).ConnectedComponent) : Finset (Sym2 V) := by
  classical
  exact J.filter (fun e => ∀ v ∈ e, v ∈ compVerts J c)

theorem mem_compEdges_iff {J : Finset (Sym2 V)} {c : (edgeGraph J).ConnectedComponent}
    {e : Sym2 V} :
    e ∈ compEdges J c ↔ e ∈ J ∧ ∀ v ∈ e, v ∈ compVerts J c := by
  classical
  simp [compEdges]

/-- The **residual family** `ℱ^J` on the contracted vertex set `V^J` of connected components of
`(V, J)` (`main.tex:140-143`). -/
def residualFamily (ℱ : Set (Finset V)) (J : Finset (Sym2 V)) :
    Set (Finset (edgeGraph J).ConnectedComponent) :=
  {B | uncontract J B ∈ ℱ}

theorem mem_residualFamily_iff {ℱ : Set (Finset V)} {J : Finset (Sym2 V)}
    {B : Finset (edgeGraph J).ConnectedComponent} :
    B ∈ residualFamily ℱ J ↔ uncontract J B ∈ ℱ := Iff.rfl

/-- The number `ν(J)` of `ℱ^J`-cores (`main.tex:536`). -/
noncomputable def numCores (ℱ : Set (Finset V)) (J : Finset (Sym2 V)) : ℕ :=
  (cores (residualFamily ℱ J)).ncard

/-- The core reduction `Δ(S) = ν(∅) - ν(S)` achieved by an edge set `S` (`main.tex:537`). -/
noncomputable def coreReduction (ℱ : Set (Finset V)) (S : Finset (Sym2 V)) : ℕ :=
  numCores ℱ ∅ - numCores ℱ S

/-- The density `σ(S) = c(S) / Δ(S)` of an edge set `S` (`main.tex:538`). -/
noncomputable def density (c : Sym2 V → ℝ) (ℱ : Set (Finset V)) (S : Finset (Sym2 V)) : ℝ :=
  edgeSetCost c S / (coreReduction ℱ S : ℝ)

theorem numCores_eq_ncard (ℱ : Set (Finset V)) (J : Finset (Sym2 V)) :
    numCores ℱ J = (cores (residualFamily ℱ J)).ncard := by rfl

theorem coreReduction_eq (ℱ : Set (Finset V)) (S : Finset (Sym2 V)) :
    coreReduction ℱ S = numCores ℱ ∅ - numCores ℱ S := by rfl

theorem density_eq (c : Sym2 V → ℝ) (ℱ : Set (Finset V)) (S : Finset (Sym2 V)) :
    density c ℱ S = edgeSetCost c S / (coreReduction ℱ S : ℝ) := by rfl

end Residual

section Spiders

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A **spider** in `G` rooted at `r` is a tree on at least two vertices such that every vertex
other than `r` has degree at most `2` (`main.tex:504-506`). -/
def IsSpider (G : SimpleGraph V) (S : Finset (Sym2 V)) (r : V) : Prop :=
  (∀ e ∈ S, e ∈ G.edgeSet) ∧
  r ∈ edgeVerts S ∧
  2 ≤ (edgeVerts S).card ∧
  ((edgeGraph S).induce (edgeVerts S : Set V)).IsTree ∧
  ∀ v ∈ edgeVerts S, v ≠ r → edgeDeg S v ≤ 2

/-- A **`T`-spider** in `G` rooted at `r` is a spider in which every terminal is either the root
or a leaf, every non-root leaf is a terminal, and at least two terminals belong to the spider
(`main.tex:507-509`). -/
def IsTSpider (G : SimpleGraph V) (T : Finset V) (S : Finset (Sym2 V)) (r : V) : Prop :=
  IsSpider G S r ∧
  (∀ v ∈ edgeVerts S, v ∈ T → v = r ∨ edgeDeg S v = 1) ∧
  (∀ v ∈ edgeVerts S, v ≠ r → edgeDeg S v = 1 → v ∈ T) ∧
  2 ≤ (edgeVerts S ∩ T).card

theorem isSpider_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} {r : V} :
    IsSpider G S r ↔
      (∀ e ∈ S, e ∈ G.edgeSet) ∧
      r ∈ edgeVerts S ∧
      2 ≤ (edgeVerts S).card ∧
      ((edgeGraph S).induce (edgeVerts S : Set V)).IsTree ∧
      ∀ v ∈ edgeVerts S, v ≠ r → edgeDeg S v ≤ 2 := Iff.rfl

theorem isTSpider_iff {G : SimpleGraph V} {T : Finset V} {S : Finset (Sym2 V)} {r : V} :
    IsTSpider G T S r ↔
      IsSpider G S r ∧
      (∀ v ∈ edgeVerts S, v ∈ T → v = r ∨ edgeDeg S v = 1) ∧
      (∀ v ∈ edgeVerts S, v ≠ r → edgeDeg S v = 1 → v ∈ T) ∧
      2 ≤ (edgeVerts S ∩ T).card := Iff.rfl

end Spiders

section Problems

variable {V : Type*}

/-- An instance of **Quota Tree** (`main.tex:171-173`): a graph `G`, edge costs `c`, a root `r`,
nonnegative integer charges `b`, and a quota `q ≥ 1`. -/
@[ext] structure QuotaTreeInstance (V : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Root vertex `r`. -/
  root : V
  /-- Nonnegative integer vertex charges `b(v)`. -/
  charge : V → ℕ
  /-- Target quota `q`. -/
  quota : ℕ

/-- The set family `{A : r ∈ A ∧ b(A) < q}` of a Quota Tree instance (`main.tex:222`). -/
def QuotaTreeInstance.family (I : QuotaTreeInstance V) : Set (Finset V) :=
  {A | I.root ∈ A ∧ (∑ v ∈ A, I.charge v) < I.quota}

/-- A feasible Quota Tree solution: edge subset `J ⊆ E(G)` whose connected component containing
`r` has total charge at least `q` (`main.tex:173`). -/
def QuotaTreeInstance.IsFeasible [Fintype V] (I : QuotaTreeInstance V) (J : Finset (Sym2 V)) :
    Prop :=
  (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
    I.quota ≤ ∑ v ∈ compVerts J ((edgeGraph J).connectedComponentMk I.root), I.charge v

/-- An instance of **Generalized Point-to-Point Connection (G-P2P)** (`main.tex:181-183`,
`main.tex:703-706`): a graph `G`, edge costs `c`, and integer charges `b : V → ℤ`. -/
@[ext] structure GP2PInstance (V : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Integer vertex charges `b(v)`. -/
  charge : V → ℤ

/-- The total charge `b(V) = ∑ v, b(v)` of a G-P2P instance. -/
def GP2PInstance.totalCharge [Fintype V] (I : GP2PInstance V) : ℤ :=
  ∑ v : V, I.charge v

/-- The set family `{A : b(A) < 0}` of a G-P2P instance (`main.tex:706`). -/
def GP2PInstance.family (I : GP2PInstance V) : Set (Finset V) :=
  {A | (∑ v ∈ A, I.charge v) < 0}

/-- The symmetric (proper) set family `{A : b(A) ≠ 0}` for zero-charge G-P2P
(`main.tex:226`, `main.tex:1150`). -/
def GP2PInstance.zeroFamily (I : GP2PInstance V) : Set (Finset V) :=
  {A | (∑ v ∈ A, I.charge v) ≠ 0}

/-- A feasible G-P2P solution: every connected component of `(V, J)` has nonnegative total
charge (`main.tex:183`). -/
def GP2PInstance.IsFeasible [Fintype V] (I : GP2PInstance V) (J : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
    ∀ c : (edgeGraph J).ConnectedComponent, 0 ≤ ∑ v ∈ compVerts J c, I.charge v

/-- An instance of **Multiroot Quota Tree** (`main.tex:790-795`): nonnegative charges `b(v)`,
roots `R`, and demands `k_r` (`k_r > b(r)` for `r ∈ R`). -/
@[ext] structure MultirootQuotaTreeInstance (V : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Nonnegative integer vertex charges `b(v)`. -/
  charge : V → ℕ
  /-- Set of roots `R`. -/
  roots : Finset V
  /-- Demand `k_r` for each root `r ∈ R`. -/
  demand : V → ℕ

/-- The set family `⋃_{r ∈ R} {A : r ∈ A ∧ b(A) < k_r}` of Multiroot Quota Tree
(`main.tex:794`, `main.tex:804`). -/
def MultirootQuotaTreeInstance.family (I : MultirootQuotaTreeInstance V) : Set (Finset V) :=
  {A | ∃ r ∈ I.roots, r ∈ A ∧ (∑ v ∈ A, I.charge v) < I.demand r}

/-- An instance of **Multi-Instance Quota Tree** (`main.tex:824-830`): `q` separate Quota Tree
requirements indexed by `ι`. -/
@[ext] structure MultiInstanceQuotaTreeInstance (V : Type*) (ι : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Root `r_i` for each sub-instance `i`. -/
  root : ι → V
  /-- Nonnegative charge vector `b_i` for each sub-instance `i`. -/
  charge : ι → V → ℕ
  /-- Quota `k_i` for each sub-instance `i`. -/
  quota : ι → ℕ

/-- The set family `⋃_i {A : r_i ∈ A ∧ b_i(A) < k_i}` of Multi-Instance Quota Tree
(`main.tex:830`). -/
def MultiInstanceQuotaTreeInstance.family {ι : Type*}
    (I : MultiInstanceQuotaTreeInstance V ι) : Set (Finset V) :=
  {A | ∃ i : ι, I.root i ∈ A ∧ (∑ v ∈ A, I.charge i v) < I.quota i}

/-- An instance of single-root **Covering Steiner** (`main.tex:189-191`). -/
@[ext] structure CoveringSteinerInstance (V : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Root vertex `r`. -/
  root : V
  /-- Collection of groups `𝒳 ⊆ 2^V`. -/
  groups : Finset (Finset V)
  /-- Demand `k_X` for each group `X`. -/
  demand : Finset V → ℕ

/-- The set family `{A : r ∈ A ∧ ∃ X ∈ 𝒳, |A ∩ X| < k_X}` of Covering Steiner
(`main.tex:920`). -/
def CoveringSteinerInstance.family [DecidableEq V] (I : CoveringSteinerInstance V) :
    Set (Finset V) :=
  {A | I.root ∈ A ∧ ∃ X ∈ I.groups, (A ∩ X).card < I.demand X}

/-- An instance of **Multiroot Covering Steiner** (`main.tex:347-351`, `main.tex:909-914`). -/
@[ext] structure MultirootCoveringSteinerInstance (V : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Set of roots `R`. -/
  roots : Finset V
  /-- Group family `𝒳^r` for each root `r ∈ R`. -/
  groups : V → Finset (Finset V)
  /-- Demand `k^r_X` for each root `r` and group `X ∈ 𝒳^r`. -/
  demand : V → Finset V → ℕ

/-- The set family `⋃_{r ∈ R} {A : r ∈ A ∧ ∃ X ∈ 𝒳^r, |A ∩ X| < k^r_X}` of Multiroot Covering
Steiner (`main.tex:913-914`). -/
def MultirootCoveringSteinerInstance.family [DecidableEq V]
    (I : MultirootCoveringSteinerInstance V) : Set (Finset V) :=
  {A | ∃ r ∈ I.roots, r ∈ A ∧ ∃ X ∈ I.groups r, (A ∩ X).card < I.demand r X}

/-- An instance of **Multiroot Group Steiner** (`main.tex:866-871`), the unit-demand special case
of Multiroot Covering Steiner. -/
def MultirootGroupSteinerInstance (V : Type*) (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (R : Finset V) (groups : V → Finset (Finset V)) : MultirootCoveringSteinerInstance V :=
  ⟨G, c, R, groups, fun _ _ => 1⟩

/-- An instance of **Steiner Forest** (`main.tex:1113-1116`): a family of pairwise disjoint
terminal groups `T₁, …, T_p`, each of size at least `2`. -/
@[ext] structure SteinerForestInstance (V : Type*) (ι : Type*) where
  /-- Underlying undirected graph. -/
  graph : SimpleGraph V
  /-- Edge cost function. -/
  cost : Sym2 V → ℝ
  /-- Terminal groups `T_i`. -/
  group : ι → Finset V
  /-- Terminal groups are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (fun i j => Disjoint (group i) (group j))
  /-- Each terminal group has size at least `2`. -/
  two_le_card : ∀ i, 2 ≤ (group i).card

/-- The set family `{A : ∃ i, A divides T_i}` of Steiner Forest (`main.tex:1116`). -/
def SteinerForestInstance.family [DecidableEq V] {ι : Type*} (I : SteinerForestInstance V ι) :
    Set (Finset V) :=
  {A | ∃ i : ι, Divides A (I.group i)}

theorem QuotaTreeInstance.mem_family_iff (I : QuotaTreeInstance V) {A : Finset V} :
    A ∈ I.family ↔ I.root ∈ A ∧ (∑ v ∈ A, I.charge v) < I.quota := by rfl

theorem QuotaTreeInstance.isFeasible_iff [Fintype V] (I : QuotaTreeInstance V)
    {J : Finset (Sym2 V)} :
    I.IsFeasible J ↔
      (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
        I.quota ≤ ∑ v ∈ compVerts J ((edgeGraph J).connectedComponentMk I.root), I.charge v := by
  rfl

theorem GP2PInstance.totalCharge_eq [Fintype V] (I : GP2PInstance V) :
    I.totalCharge = ∑ v : V, I.charge v := by rfl

theorem GP2PInstance.mem_family_iff (I : GP2PInstance V) {A : Finset V} :
    A ∈ I.family ↔ (∑ v ∈ A, I.charge v) < 0 := by rfl

theorem GP2PInstance.mem_zeroFamily_iff (I : GP2PInstance V) {A : Finset V} :
    A ∈ I.zeroFamily ↔ (∑ v ∈ A, I.charge v) ≠ 0 := by rfl

theorem GP2PInstance.isFeasible_iff [Fintype V] (I : GP2PInstance V) {J : Finset (Sym2 V)} :
    I.IsFeasible J ↔
      (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
        ∀ c : (edgeGraph J).ConnectedComponent, 0 ≤ ∑ v ∈ compVerts J c, I.charge v := by
  rfl

theorem MultirootQuotaTreeInstance.mem_family_iff (I : MultirootQuotaTreeInstance V)
    {A : Finset V} :
    A ∈ I.family ↔ ∃ r ∈ I.roots, r ∈ A ∧ (∑ v ∈ A, I.charge v) < I.demand r := by rfl

theorem MultiInstanceQuotaTreeInstance.mem_family_iff {ι : Type*}
    (I : MultiInstanceQuotaTreeInstance V ι) {A : Finset V} :
    A ∈ I.family ↔ ∃ i : ι, I.root i ∈ A ∧ (∑ v ∈ A, I.charge i v) < I.quota i := by rfl

theorem CoveringSteinerInstance.mem_family_iff [DecidableEq V] (I : CoveringSteinerInstance V)
    {A : Finset V} :
    A ∈ I.family ↔ I.root ∈ A ∧ ∃ X ∈ I.groups, (A ∩ X).card < I.demand X := by rfl

theorem MultirootCoveringSteinerInstance.mem_family_iff [DecidableEq V]
    (I : MultirootCoveringSteinerInstance V) {A : Finset V} :
    A ∈ I.family ↔
      ∃ r ∈ I.roots, r ∈ A ∧ ∃ X ∈ I.groups r, (A ∩ X).card < I.demand r X := by rfl

theorem SteinerForestInstance.mem_family_iff [DecidableEq V] {ι : Type*}
    (I : SteinerForestInstance V ι) {A : Finset V} :
    A ∈ I.family ↔ ∃ i : ι, Divides A (I.group i) := by rfl

end Problems

end Papers.arxiv_2512_20180

end
