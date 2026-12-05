module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.Hypergraph.Factorization
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Bounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Hypergraph Universality (`arXiv:2511.23341`)

Core definitions and Section 2 preliminaries from Allen, Böttcher, and Katz,
*Bounds for Hypergraph Universality* (`arXiv:2511.23341`), built directly on
`TauCeti.UniformHypergraph` and the shared `PaperLib` hypergraph API
(`Uniform`, `Degeneracy`, `Factorization`):

- Base-2 logarithm `log2` (standing convention of Section 2, `main.tex:143`).
- Vertex links `link`, back-links `backLink` relative to a vertex ordering, prefix `D`-degeneracy
  orderings `IsDegenerateOrdering` (bridged to canonical `TauCeti.UniformHypergraph.IsDegenerate`),
  connectivity bridge to canonical `TauCeti.UniformHypergraph.IsConnected`, universality
  `IsUniversalFor`, and the classes `DegenerateClass` (`ℋ^{(r)}(n, D)`) and
  `BoundedDegDegenerateClass` (`ℋ^{(r)}_Δ(n, D)`).
- Observation 2.1 (`obs_vtxdeg`, `main.tex:152-154`): edge count and high-degree vertex count
  bounds for `D`-degenerate `r`-uniform hypergraphs.
- Theorem 2.2 (`stirling_limit`, `choose_lower_bound`, `choose_upper_bound`, `main.tex:160-169`):
  Stirling's approximation and standard binomial coefficient bounds.
- Theorem 2.3 (`chernoff_upper`, `chernoff_lower`, `main.tex:172-179`): one-sided multiplicative
  Chernoff bounds for sums of independent `[0, 1]`-valued random variables.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Base-2 logarithm convention -/

/-- Base-2 logarithm `log₂ x`, matching the standing convention of Section 2 (`main.tex:143`). -/
noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

/-- Definitional unfolding of `log2`. -/
lemma log2_def (x : ℝ) : log2 x = Real.logb 2 x := by
  rfl

/-- `log2 x` equals `Real.log x / Real.log 2`. -/
lemma log2_eq_div (x : ℝ) : log2 x = Real.log x / Real.log 2 := by
  rw [log2_def, Real.logb]

/-- `log2` is nonnegative on `[1, ∞)`. -/
lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  Real.logb_nonneg (by norm_num) hx

/-- `log2` is strictly positive on `(1, ∞)`. -/
lemma log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  Real.logb_pos (by norm_num) hx

/-- `Real.log x ≤ log2 x` for `1 ≤ x` since `0 < Real.log 2 < 1`. -/
lemma log_le_log2 {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ log2 x := by
  rw [log2_eq_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  exact le_div_iff₀ hlog2_pos |>.mpr (mul_le_of_le_one_right (Real.log_nonneg hx) hlog2_le)

/-- `log2 x → ∞` as `x → ∞`. -/
lemma tendsto_log2_atTop : Tendsto log2 atTop atTop := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : log2 = fun x => Real.log x / Real.log 2 := funext log2_eq_div
  rw [heq]
  exact Real.tendsto_log_atTop.atTop_div_const h

/-! ### Links, back-links, degeneracy, connectivity, and universality -/

section HypergraphDefs

variable {r : ℕ} {V : Type*}

/-- The **link** `L(v)` of a vertex `v` in an `r`-uniform hypergraph `H` (`main.tex:148`):
all `(r - 1)`-element subsets `X` not containing `v` such that `insert v X ∈ H.edges`. -/
def link [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) : Finset (Finset V) :=
  (H.edges.filter (v ∈ ·)).image (fun e => e.erase v)

/-- Definitional unfolding of `link`. -/
lemma link_def [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) :
    link H v = (H.edges.filter (v ∈ ·)).image (fun e => e.erase v) := by
  rfl

/-- Membership in `link H v` is equivalent to `v ∉ b` and `insert v b ∈ H.edges`. -/
@[simp]
lemma mem_link_iff [DecidableEq V] {H : TauCeti.UniformHypergraph r V} {v : V} {b : Finset V} :
    b ∈ link H v ↔ v ∉ b ∧ insert v b ∈ H.edges := by
  rw [link_def, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [mem_filter] at he
    exact ⟨notMem_erase v e, by rw [insert_erase he.2]; exact he.1⟩
  · rintro ⟨hvb, hins⟩
    refine ⟨insert v b, mem_filter.mpr ⟨hins, mem_insert_self v b⟩, erase_insert hvb⟩

/-- Every set in `link H v` has cardinality `r - 1`. -/
lemma card_of_mem_link [DecidableEq V] {H : TauCeti.UniformHypergraph r V} {v : V} {b : Finset V}
    (hb : b ∈ link H v) : b.card = r - 1 := by
  rw [mem_link_iff] at hb
  have hcard := H.edge_card (insert v b) hb.2
  rw [card_insert_of_notMem hb.1] at hcard
  omega

/-- The cardinality of `link H v` equals the vertex degree `H.degree v`. -/
@[simp]
lemma card_link_eq_degree [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) :
    (link H v).card = H.degree v := by
  rw [link_def, TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq => ?_
  rw [mem_coe, mem_filter] at he₁ he₂
  rw [← insert_erase he₁.2, ← insert_erase he₂.2, hEq]

/-- The **back-link** `L⁻(v_i)` of `ord i` relative to an ordering `ord : Fin n ≃ V`
(`main.tex:148`): all sets in `link H (ord i)` whose vertices strictly precede `i`. -/
def backLink [DecidableEq V] {n : ℕ} (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V)
    (i : Fin n) : Finset (Finset V) :=
  (link H (ord i)).filter (fun b => ∀ u ∈ b, ord.symm u < i)

/-- Definitional unfolding of `backLink`. -/
lemma backLink_def [DecidableEq V] {n : ℕ} (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V)
    (i : Fin n) :
    backLink H ord i = (link H (ord i)).filter (fun b => ∀ u ∈ b, ord.symm u < i) := by
  rfl

/-- Membership characterization of `backLink`. -/
@[simp]
lemma mem_backLink_iff [DecidableEq V] {n : ℕ} {H : TauCeti.UniformHypergraph r V}
    {ord : Fin n ≃ V} {i : Fin n} {b : Finset V} :
    b ∈ backLink H ord i ↔ b ∈ link H (ord i) ∧ ∀ u ∈ b, ord.symm u < i := by
  rw [backLink_def, mem_filter]

/-- `backLink H ord i` is a subset of `link H (ord i)`. -/
lemma backLink_subset_link [DecidableEq V] {n : ℕ} (H : TauCeti.UniformHypergraph r V)
    (ord : Fin n ≃ V) (i : Fin n) : backLink H ord i ⊆ link H (ord i) :=
  filter_subset _ _

/-- An ordering `ord : Fin n ≃ V` is a **`D`-degeneracy ordering** of `H` (`main.tex:108, 150`)
if every vertex `ord i` has at most `D` sets in its back-link. -/
def IsDegenerateOrdering [DecidableEq V] {n : ℕ} (H : TauCeti.UniformHypergraph r V) (D : ℕ)
    (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, (backLink H ord i).card ≤ D

/-- Definitional unfolding of `IsDegenerateOrdering`. -/
lemma isDegenerateOrdering_def [DecidableEq V] {n : ℕ} (H : TauCeti.UniformHypergraph r V)
    (D : ℕ) (ord : Fin n ≃ V) :
    IsDegenerateOrdering H D ord = ∀ i : Fin n, (backLink H ord i).card ≤ D := by
  rfl

/-- Reversing `ord : Fin n ≃ V` identifies the back-link cardinality of `ord i` with the suffix
degree of `ord i` in `TauCeti.UniformHypergraph.suffixVerts`. -/
lemma card_backLink_eq_suffix_degree [DecidableEq V] {n : ℕ} (H : TauCeti.UniformHypergraph r V)
    (ord : Fin n ≃ V) (i : Fin n) :
    (backLink H ord i).card =
      (H.induce (TauCeti.UniformHypergraph.suffixVerts (Fin.revPerm.trans ord) i.rev)).degree
        ((Fin.revPerm.trans ord) i.rev) := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
  have hord_rev : (Fin.revPerm.trans ord) i.rev = ord i := by simp
  rw [hord_rev]
  refine card_bij (fun b _ => insert (ord i) b) ?_ ?_ ?_
  · intro b hb
    rcases mem_backLink_iff.mp hb with ⟨hb_link, hb_lt⟩
    rcases mem_link_iff.mp hb_link with ⟨_, hins⟩
    refine mem_filter.mpr ⟨TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr ⟨hins, ?_⟩,
      mem_insert_self _ _⟩
    intro u hu
    rw [TauCeti.UniformHypergraph.mem_suffixVerts_iff]
    simp only [Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_le_rev]
    rcases mem_insert.mp hu with rfl | hub
    · simp
    · exact le_of_lt (hb_lt u hub)
  · intro b₁ hb₁ b₂ hb₂ hEq
    have h1 : ord i ∉ b₁ := (mem_link_iff.mp (mem_backLink_iff.mp hb₁).1).1
    have h2 : ord i ∉ b₂ := (mem_link_iff.mp (mem_backLink_iff.mp hb₂).1).1
    have := congrArg (fun s => s.erase (ord i)) hEq
    simpa [erase_insert h1, erase_insert h2] using this
  · intro e he
    rcases mem_filter.mp he with ⟨he_ind, hmem⟩
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he_ind with ⟨he_edges, he_suf⟩
    refine ⟨e.erase (ord i), mem_backLink_iff.mpr ⟨mem_link_iff.mpr ⟨notMem_erase _ _, ?_⟩, ?_⟩,
      insert_erase hmem⟩
    · rwa [insert_erase hmem]
    · intro u hu
      have hne : u ≠ ord i := (mem_erase.mp hu).1
      have hle : ord.symm u ≤ i := by
        have hs := TauCeti.UniformHypergraph.mem_suffixVerts_iff.mp (he_suf (mem_erase.mp hu).2)
        simpa [Equiv.symm_trans_apply, Fin.rev_le_rev] using hs
      exact lt_of_le_of_ne hle fun hEq => hne (by simpa using congrArg ord hEq)

/-- A prefix back-link `D`-degeneracy ordering `ord` is equivalent to a canonical suffix
`D`-degeneracy ordering `Fin.revPerm.trans ord`. -/
theorem isDegenerateOrdering_iff_isDegeneracyOrdering [DecidableEq V] {n : ℕ}
    {H : TauCeti.UniformHypergraph r V} {D : ℕ} {ord : Fin n ≃ V} :
    IsDegenerateOrdering H D ord ↔ H.IsDegeneracyOrdering D (Fin.revPerm.trans ord) := by
  rw [isDegenerateOrdering_def, TauCeti.UniformHypergraph.isDegeneracyOrdering_iff]
  constructor
  · intro h j
    simpa [card_backLink_eq_suffix_degree H ord j.rev] using h j.rev
  · intro h i
    rw [card_backLink_eq_suffix_degree H ord i]
    exact h i.rev

/-- Any hypergraph admitting a back-link `D`-degeneracy ordering `ord : Fin n ≃ V` satisfies the
canonical `TauCeti.UniformHypergraph.IsDegenerate H D` predicate. -/
theorem isDegenerate_of_isDegenerateOrdering [DecidableEq V] {n : ℕ}
    {H : TauCeti.UniformHypergraph r V} {D : ℕ} {ord : Fin n ≃ V}
    (hord : IsDegenerateOrdering H D ord) : H.IsDegenerate D :=
  TauCeti.UniformHypergraph.isDegenerate_iff_exists_equiv_fin.mpr
    ⟨n, Fin.revPerm.trans ord, isDegenerateOrdering_iff_isDegeneracyOrdering.mp hord⟩

/-- Equivalence between canonical `TauCeti.UniformHypergraph.IsDegenerate H D` and the existence of
a back-link `D`-degeneracy ordering `Fin (Fintype.card V) ≃ V` (`main.tex:108, 150`). -/
theorem isDegenerate_iff_exists_backLink_ordering [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {D : ℕ} :
    H.IsDegenerate D ↔ ∃ ord : Fin (Fintype.card V) ≃ V, IsDegenerateOrdering H D ord := by
  constructor
  · intro h
    rcases TauCeti.UniformHypergraph.isDegenerate_iff.mp h with ⟨ord₀, hord₀⟩
    let ord : Fin (Fintype.card V) ≃ V :=
      Fin.revPerm.trans ((finCongr (Nat.card_eq_fintype_card (α := V)).symm).trans ord₀)
    refine ⟨ord, isDegenerateOrdering_iff_isDegeneracyOrdering.mpr ?_⟩
    rw [TauCeti.UniformHypergraph.isDegeneracyOrdering_iff] at hord₀ ⊢
    intro i
    have hcomp : Fin.revPerm.trans ord =
        (finCongr (Nat.card_eq_fintype_card (α := V)).symm).trans ord₀ := by
      ext j; simp [ord]
    rw [hcomp]
    have hsuf : TauCeti.UniformHypergraph.suffixVerts
          ((finCongr (Nat.card_eq_fintype_card (α := V)).symm).trans ord₀) i =
        TauCeti.UniformHypergraph.suffixVerts ord₀
          (finCongr (Nat.card_eq_fintype_card (α := V)).symm i) := by
      ext v
      simp only [TauCeti.UniformHypergraph.mem_suffixVerts_iff, Equiv.symm_trans_apply,
        finCongr_symm, finCongr_apply, Fin.le_def, Fin.val_cast]
    rw [hsuf]
    exact hord₀ (finCongr (Nat.card_eq_fintype_card (α := V)).symm i)
  · rintro ⟨ord, hord⟩
    exact isDegenerate_of_isDegenerateOrdering hord

/-- Specialization of `isDegenerate_iff_exists_backLink_ordering` to vertex type `Fin n`. -/
theorem isDegenerate_iff_exists_backLink_ordering_fin {n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {D : ℕ} :
    H.IsDegenerate D ↔ ∃ ord : Fin n ≃ Fin n, IsDegenerateOrdering H D ord := by
  constructor
  · intro h
    rcases isDegenerate_iff_exists_backLink_ordering.mp h with ⟨ord₀, hord₀⟩
    let ord : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans ord₀
    refine ⟨ord, ?_⟩
    rw [isDegenerateOrdering_def] at hord₀ ⊢
    intro i
    have heq : backLink H ord i = backLink H ord₀ ((finCongr (Fintype.card_fin n)).symm i) := by
      ext b
      simp only [mem_backLink_iff, ord, Equiv.trans_apply, Equiv.symm_trans_apply,
        finCongr_symm, finCongr_apply, Fin.lt_def, Fin.val_cast]
    rw [heq]
    exact hord₀ _
  · rintro ⟨ord, hord⟩
    exact isDegenerate_of_isDegenerateOrdering hord

/-- Every `r`-uniform hypergraph with `1 ≤ r` has edge count equal to the sum of its back-link
sizes along any vertex ordering `ord : Fin n ≃ V`. -/
theorem card_edges_eq_sum_card_backLink [DecidableEq V] {n : ℕ} (hr : 1 ≤ r)
    (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V) :
    H.edges.card = ∑ i : Fin n, (backLink H ord i).card := by
  have hsum := H.card_edges_eq_sum_suffix_degree (Fin.revPerm.trans ord) hr
  rw [hsum]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun i _ => ?_)
  exact (card_backLink_eq_suffix_degree H ord i).symm

/-- Any `D`-degenerate `r`-uniform hypergraph (`1 ≤ r`) on `n` vertices has at most `D * n`
edges (`main.tex:150`). -/
theorem card_edges_le_of_isDegenerateOrdering [DecidableEq V] {n : ℕ} (hr : 1 ≤ r)
    {H : TauCeti.UniformHypergraph r V} {D : ℕ} {ord : Fin n ≃ V}
    (hord : IsDegenerateOrdering H D ord) :
    H.edges.card ≤ D * n :=
  (isDegenerateOrdering_iff_isDegeneracyOrdering.mp hord).card_edges_le hr

/-- **Observation 2.1** (`obs:vtxdeg`, `main.tex:152-154`): for a `D`-degenerate `r`-uniform
hypergraph `H` (`1 ≤ r`) on `n` vertices and `X = {v | k ≤ H.degree v}`, we have
`(|X| * k) / r ≤ |E(H)| ≤ D * n` and (for `0 < k`) `|X| ≤ r * D * n / k`. -/
theorem obs_vtxdeg [Fintype V] [DecidableEq V] (hr : 1 ≤ r) {H : TauCeti.UniformHypergraph r V}
    {D k : ℕ} (hdeg : H.IsDegenerate D) :
    let X := univ.filter (fun v : V => k ≤ H.degree v)
    ((X.card : ℝ) * (k : ℝ) / (r : ℝ) ≤ (H.edges.card : ℝ) ∧
      (H.edges.card : ℝ) ≤ (D : ℝ) * (Fintype.card V : ℝ)) ∧
    (0 < k → (X.card : ℝ) ≤ (r : ℝ) * (D : ℝ) * (Fintype.card V : ℝ) / (k : ℝ)) := by
  intro X
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhand : X.card * k ≤ r * H.edges.card := by
    rw [← H.sum_degree_eq_mul_card_edges]
    calc
      X.card * k = ∑ _v ∈ X, k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ X, H.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ ∑ v : V, H.degree v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hedges : H.edges.card ≤ D * Fintype.card V := hdeg.card_edges_le hr
  have h1 : (X.card : ℝ) * (k : ℝ) / (r : ℝ) ≤ (H.edges.card : ℝ) := by
    rw [div_le_iff₀ hr_pos]
    have hcast : ((X.card * k : ℕ) : ℝ) ≤ ((r * H.edges.card : ℕ) : ℝ) := Nat.cast_le.mpr hhand
    push_cast at hcast
    linarith
  have h2 : (H.edges.card : ℝ) ≤ (D : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hedges
  refine ⟨⟨h1, h2⟩, fun hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos]
  have h3 := h1.trans h2
  rw [div_le_iff₀ hr_pos] at h3
  nlinarith

/-- Real-threshold corollary of Observation 2.1: if every `v ∈ S` satisfies `c < H.degree v`
with `0 < c`, then `|S| ≤ r * D * |V| / c`. -/
theorem card_filter_gt_degree_le [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    {H : TauCeti.UniformHypergraph r V} {D : ℕ} (hdeg : H.IsDegenerate D)
    {c : ℝ} (hc : 0 < c) {S : Finset V} (hS : ∀ v ∈ S, c < (H.degree v : ℝ)) :
    (S.card : ℝ) ≤ (r : ℝ) * (D : ℝ) * (Fintype.card V : ℝ) / c := by
  have hsum : (S.card : ℝ) * c ≤ (r : ℝ) * (H.edges.card : ℝ) := by
    have hhand : (∑ v : V, (H.degree v : ℝ)) = (r : ℝ) * (H.edges.card : ℝ) := by
      exact_mod_cast H.sum_degree_eq_mul_card_edges
    rw [← hhand]
    calc
      (S.card : ℝ) * c = ∑ _v ∈ S, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, (H.degree v : ℝ) := sum_le_sum fun v hv => le_of_lt (hS v hv)
      _ ≤ ∑ v : V, (H.degree v : ℝ) := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hedges : (H.edges.card : ℝ) ≤ (D : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hdeg.card_edges_le hr
  rw [le_div_iff₀ hc]
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Reflexive-transitive edge-chain characterization of canonical
`TauCeti.UniformHypergraph.IsConnected`. -/
theorem isConnected_iff_reflTransGen (H : TauCeti.UniformHypergraph r V) :
    H.IsConnected ↔
      Nonempty V ∧
        ∀ u v : V, Relation.ReflTransGen (fun x y : V => ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e) u v := by
  rw [TauCeti.UniformHypergraph.isConnected_iff, Hypergraph.isConnected_def]
  have hadj : ∀ x y : V,
      H.toHypergraph.Adj x y ↔ ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e := fun x y => by
    constructor
    · rintro ⟨s, hs, hx, hy⟩
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at hs
      rcases hs with ⟨e, he, rfl⟩
      exact ⟨e, he, hx, hy⟩
    · rintro ⟨e, he, hx, hy⟩
      exact ⟨(e : Set V),
        TauCeti.UniformHypergraph.toHypergraph_edgeSet H ▸ ⟨e, he, rfl⟩, hx, hy⟩
  have hrel : ∀ u v : V,
      Relation.ReflTransGen H.toHypergraph.Adj u v ↔
        Relation.ReflTransGen (fun x y : V => ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e) u v := fun u v => by
    constructor
    · intro h; induction h with
      | refl => exact .refl
      | tail _ step ih => exact ih.tail ((hadj _ _).mp step)
    · intro h; induction h with
      | refl => exact .refl
      | tail _ step ih => exact ih.tail ((hadj _ _).mpr step)
  constructor
  · rintro ⟨⟨v, _⟩, hreach⟩
    exact ⟨⟨v⟩, fun u w => (hrel u w).mp (hreach (by simp) (by simp)).2.2⟩
  · rintro ⟨⟨v⟩, hchain⟩
    exact ⟨⟨v, by simp⟩, fun u hu w hw => ⟨hu, hw, (hrel u w).mpr (hchain u w)⟩⟩

/-- An `r`-uniform hypergraph `Γ` is **universal** for a class `ℋ` of `r`-uniform hypergraphs on
`Fin n` (`main.tex:99`) if every `H ∈ ℋ` embeds into `Γ` as a (not necessarily induced)
subhypergraph. -/
def IsUniversalFor [DecidableEq V] {n : ℕ}
    (ℋ : Set (TauCeti.UniformHypergraph r (Fin n)))
    (Γ : TauCeti.UniformHypergraph r V) : Prop :=
  ∀ H ∈ ℋ, H.Embeds Γ

/-- Definitional unfolding of `IsUniversalFor`. -/
lemma isUniversalFor_def [DecidableEq V] {n : ℕ}
    (ℋ : Set (TauCeti.UniformHypergraph r (Fin n)))
    (Γ : TauCeti.UniformHypergraph r V) :
    IsUniversalFor ℋ Γ = ∀ H ∈ ℋ, H.Embeds Γ := by
  rfl

/-- The class `ℋ^{(r)}(n, D)` of all `D`-degenerate `r`-uniform hypergraphs on `n` vertices
(`main.tex:108`). -/
def DegenerateClass (r n D : ℕ) : Set (TauCeti.UniformHypergraph r (Fin n)) :=
  {H | H.IsDegenerate D}

/-- Membership characterization of `DegenerateClass`. -/
@[simp]
lemma mem_degenerateClass_iff {r n D : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)} :
    H ∈ DegenerateClass r n D ↔ H.IsDegenerate D := by
  rfl

/-- The class `ℋ^{(r)}_Δ(n, D)` of all `D`-degenerate `r`-uniform hypergraphs on `n` vertices with
maximum degree at most `Δ` (`main.tex:108`). -/
def BoundedDegDegenerateClass (r n D Δ : ℕ) : Set (TauCeti.UniformHypergraph r (Fin n)) :=
  {H | H.IsDegenerate D ∧ ∀ v : Fin n, H.degree v ≤ Δ}

/-- Membership characterization of `BoundedDegDegenerateClass`. -/
@[simp]
lemma mem_boundedDegDegenerateClass_iff {r n D Δ : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)} :
    H ∈ BoundedDegDegenerateClass r n D Δ ↔ H.IsDegenerate D ∧ ∀ v : Fin n, H.degree v ≤ Δ := by
  rfl

end HypergraphDefs

/-! ### Theorem 2.2: Stirling's Approximation and Binomial Bounds -/

/-- **Theorem 2.2(a)** (`eq:stirling_v1`, `main.tex:160-164`): Stirling's asymptotic formula
`lim_{n → ∞} n! / (√(2π n) * (n / e)^n) = 1`. -/
theorem stirling_limit :
    Tendsto (fun n : ℕ =>
      (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n))
      atTop (nhds 1) := by
  have hlim := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hdiv : Tendsto (fun n : ℕ => Stirling.stirlingSeq n / Real.sqrt Real.pi) atTop (nhds 1) := by
    simpa [div_self hpi] using hlim.div_const (Real.sqrt Real.pi)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Stirling.stirlingSeq]
  have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * (n : ℝ)) * Real.sqrt Real.pi := by
    rw [show 2 * Real.pi * (n : ℝ) = 2 * (n : ℝ) * Real.pi by ring,
      Real.sqrt_mul (by positivity)]
  rw [hsqrt]
  field_simp [hpi]

/-- Lower bound in **Theorem 2.2(b)** (`eq:stirling`, `main.tex:166-168`):
`(n / k)^k ≤ n.choose k` for `1 ≤ k ≤ n`. -/
theorem choose_lower_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]
  have hdesc_nat : n ^ k * k.factorial ≤ n.descFactorial k * k ^ k := by
    rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range]
    rw [show n ^ k = ∏ _j ∈ range k, n by rw [prod_const, card_range],
      show k ^ k = ∏ _j ∈ range k, k by rw [prod_const, card_range],
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj => ?_
    have hj_lt : j < k := mem_range.mp hj
    have hj_le_n : j ≤ n := le_of_lt (lt_of_lt_of_le hj_lt hkn)
    zify [le_of_lt hj_lt, hj_le_n]
    nlinarith
  have hdesc : (n : ℝ) ^ k * (k.factorial : ℝ) ≤ (n.descFactorial k : ℝ) * (k : ℝ) ^ k := by
    exact_mod_cast hdesc_nat
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n k
    have hcast : ((n.descFactorial k : ℕ) : ℝ) = ((k.factorial * n.choose k : ℕ) : ℝ) :=
      congrArg Nat.cast this
    push_cast at hcast
    linarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [← hch] at hdesc
  nlinarith

/-- Upper bound in **Theorem 2.2(b)** (`eq:stirling`, `main.tex:166-168`):
`n.choose k ≤ (e * n / k)^k` for `1 ≤ k`. -/
theorem choose_upper_bound {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc_le : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n k
    have hcast : ((n.descFactorial k : ℕ) : ℝ) = ((k.factorial * n.choose k : ℕ) : ℝ) :=
      congrArg Nat.cast this
    push_cast at hcast
    linarith
  have hexp : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_k, div_le_iff₀ hfac_pos] at hexp
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by linarith
  have h2 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤
      (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
  have h3 : (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) =
      (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
  have h4 : (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) ≤
      (Real.exp 1) ^ k * (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- Combined **Theorem 2.2(b)** (`eq:stirling`, `main.tex:166-168`). -/
theorem choose_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) ∧
      (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k :=
  ⟨choose_lower_bound hk hkn, choose_upper_bound hk⟩

/-! ### Theorem 2.3: Multiplicative Chernoff Bounds -/

/-- **Theorem 2.3(i)** (`chernoff_upper`, `main.tex:172-175`): upper multiplicative Chernoff bound
for a finite sum of independent `[0, 1]`-valued (in particular Bernoulli) random variables. -/
theorem chernoff_upper {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(δ ^ 2 / (2 + δ)) * (∑ i ∈ s, μ[X i])) := by
  have h1 := h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 (le_of_lt hδ)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hsum_nn : 0 ≤ ∑ i ∈ s, μ[X i] := sum_nonneg fun i hi =>
    integral_nonneg_of_ae ((h01 i hi).mono fun ω hω => hω.1)
  have hdenom1 : 0 < 2 + 2 * δ / 3 := by linarith
  have hdenom2 : 0 < 2 + δ := by linarith
  have hfrac : δ ^ 2 / (2 + δ) ≤ δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) hdenom1 (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hfrac hsum_nn
  linarith [show -(∑ i ∈ s, μ[X i]) * δ ^ 2 / (2 + 2 * δ / 3) =
    -(δ ^ 2 / (2 + 2 * δ / 3) * (∑ i ∈ s, μ[X i])) by ring]

/-- **Theorem 2.3(ii)** (`chernoff_lower`, `main.tex:172-176`): lower multiplicative Chernoff bound
for a finite sum of independent `[0, 1]`-valued (in particular Bernoulli) random variables, valid
for all `0 < δ`. -/
theorem chernoff_lower {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hδ0 : 0 < δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-(δ ^ 2 / 2) * (∑ i ∈ s, μ[X i])) := by
  have h1 := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 (le_of_lt hδ0)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  linarith [show -(∑ i ∈ s, μ[X i]) * δ ^ 2 / 2 = -(δ ^ 2 / 2) * (∑ i ∈ s, μ[X i]) by ring]

end Papers.arxiv_2511_23341
