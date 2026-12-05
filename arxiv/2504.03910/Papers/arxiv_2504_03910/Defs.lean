module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Data.Finset.Laminar
public import TauCeti.Data.Sym.Crosses

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

/-!
# Pliable, $\gamma$-Pliable, Sparse, and $\beta$-Crossing Set Families

Core definitions and foundational lemmas for `arXiv:2504.03910` (*Tight analysis of the primal-dual
method for edge-covering pliable set families* by Zeev Nutov):

* Edge-cut operators $\delta_J(S)$, $d_J(S)$, $\delta_J(S, T)$, $d_J(S, T)$, covers, and
  inclusion-minimal covers on finite multigraphs (`ends : E → Sym2 V`), reusing
  `TauCeti.Data.Sym.Crosses`, `TauCeti.Data.Finset.Laminar`, and
  `CslibFrontier.Foundations.Combinatorics.Multigraph`.
* Residual families $\mathcal{F}^J$, $\mathcal{F}$-cores $\mathcal{C}_{\mathcal{F}}$,
  pliable and $\gamma$-pliable families (Definition 1, `main.tex:135-144`), sparse families
  (`main.tex:169-170`), and $\beta$-crossing families (`main.tex:194-195`).
* Residual closure (Lemma `l:res`, `main.tex:351-353`) and core crossing / disjointness
  (Lemma `l:CS`, `main.tex:369-374`).
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*}

section CutsAndCovers

/-- The set of edges in `J` crossing `S`, denoted $\delta_J(S)$ in `main.tex:96`. -/
noncomputable def cutEdges (ends : E → Sym2 V) (J : Finset E) (S : Finset V) : Finset E := by
  classical
  exact J.filter fun e ↦ (ends e).Crosses (S : Set V)

/-- The number of edges in `J` crossing `S`, denoted $d_J(S)$ in `main.tex:96`. -/
noncomputable def cutDeg (ends : E → Sym2 V) (J : Finset E) (S : Finset V) : ℕ :=
  #(cutEdges ends J S)

/-- Whether a vertex pair `p : Sym2 V` has one endpoint in `S` and the other in `T`. -/
def PairBetween (p : Sym2 V) (S T : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ T, p = s(u, v)

/-- The set of edges in `J` between `S` and `T`, denoted $\delta_J(S, T)$ in `main.tex:94-95`. -/
noncomputable def betweenEdges (ends : E → Sym2 V) (J : Finset E) (S T : Finset V) : Finset E := by
  classical
  exact J.filter fun e ↦ PairBetween (ends e) S T

/-- The number of edges in `J` between `S` and `T`, denoted $d_J(S, T)$ in `main.tex:95`. -/
noncomputable def betweenDeg (ends : E → Sym2 V) (J : Finset E) (S T : Finset V) : ℕ :=
  #(betweenEdges ends J S T)

/-- An edge set `J` covers `S` if $d_J(S) \ge 1$ (`main.tex:97`). -/
def Covers (ends : E → Sym2 V) (J : Finset E) (S : Finset V) : Prop :=
  ∃ e ∈ J, (ends e).Crosses (S : Set V)

/-- An edge set `J` covers a set family `ℱ` if it covers every `S ∈ ℱ` (`main.tex:106`). -/
def CoversFamily (ends : E → Sym2 V) (J : Finset E) (ℱ : Finset (Finset V)) : Prop :=
  ∀ S ∈ ℱ, Covers ends J S

/-- An edge set `I` is an inclusion-minimal cover of `ℱ` (`main.tex:312`). -/
def IsMinimalCover (ends : E → Sym2 V) (I : Finset E) (ℱ : Finset (Finset V)) : Prop :=
  CoversFamily ends I ℱ ∧ ∀ J ⊂ I, ¬ CoversFamily ends J ℱ

/-- A set `S ∈ ℱ` is a witness set for an edge `e ∈ I` if $\delta_I(S) = \{e\}$
(`main.tex:385-386`). -/
def IsWitnessSet (ends : E → Sym2 V) (I : Finset E) (ℱ : Finset (Finset V))
    (e : E) (S : Finset V) : Prop :=
  S ∈ ℱ ∧ cutEdges ends I S = {e}

/-- Membership characterization for `cutEdges`. -/
theorem mem_cutEdges {ends : E → Sym2 V} {J : Finset E} {S : Finset V} {e : E} :
    e ∈ cutEdges ends J S ↔ e ∈ J ∧ (ends e).Crosses (S : Set V) := by
  classical
  simp [cutEdges]

/-- `cutEdges` expressed as a filter when a `DecidablePred` instance is available. -/
theorem cutEdges_eq_filter (ends : E → Sym2 V) (J : Finset E) (S : Finset V)
    [DecidablePred fun e : E ↦ (ends e).Crosses (S : Set V)] :
    cutEdges ends J S = J.filter fun e : E ↦ (ends e).Crosses (S : Set V) := by
  ext e
  rw [mem_cutEdges, mem_filter]

/-- `cutDeg` equals the cardinality of `cutEdges`. -/
theorem cutDeg_eq_card (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutDeg ends J S = #(cutEdges ends J S) := by rfl

/-- `betweenDeg` equals the cardinality of `betweenEdges`. -/
theorem betweenDeg_eq_card (ends : E → Sym2 V) (J : Finset E) (S T : Finset V) :
    betweenDeg ends J S T = #(betweenEdges ends J S T) := by rfl

/-- Semantic characterization of `Covers`. -/
theorem covers_iff {ends : E → Sym2 V} {J : Finset E} {S : Finset V} :
    Covers ends J S ↔ ∃ e ∈ J, (ends e).Crosses (S : Set V) := by rfl

/-- Semantic characterization of `CoversFamily`. -/
theorem coversFamily_iff {ends : E → Sym2 V} {J : Finset E} {ℱ : Finset (Finset V)} :
    CoversFamily ends J ℱ ↔ ∀ S ∈ ℱ, Covers ends J S := by rfl

/-- Semantic characterization of `IsMinimalCover`. -/
theorem isMinimalCover_iff {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)} :
    IsMinimalCover ends I ℱ ↔ CoversFamily ends I ℱ ∧ ∀ J ⊂ I, ¬ CoversFamily ends J ℱ := by rfl

/-- An inclusion-minimal cover covers the family. -/
theorem IsMinimalCover.coversFamily {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    (h : IsMinimalCover ends I ℱ) : CoversFamily ends I ℱ := by exact h.1

/-- Semantic characterization of `IsWitnessSet`. -/
theorem isWitnessSet_iff {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e : E} {S : Finset V} :
    IsWitnessSet ends I ℱ e S ↔ S ∈ ℱ ∧ cutEdges ends I S = {e} := by rfl

/-- A witness set belongs to `ℱ`. -/
theorem IsWitnessSet.mem_family {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e : E} {S : Finset V} (h : IsWitnessSet ends I ℱ e S) : S ∈ ℱ := by exact h.1

/-- The cut of a witness set in `I` is the singleton `{e}`. -/
theorem IsWitnessSet.cutEdges_eq {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e : E} {S : Finset V} (h : IsWitnessSet ends I ℱ e S) : cutEdges ends I S = {e} := by exact h.2

/-- The witnessed edge belongs to `I`. -/
theorem IsWitnessSet.edge_mem {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e : E} {S : Finset V} (h : IsWitnessSet ends I ℱ e S) : e ∈ I := by
  exact (mem_cutEdges.mp (h.2.symm ▸ mem_singleton_self e)).1

/-- The witnessed edge crosses its witness set. -/
theorem IsWitnessSet.crosses {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e : E} {S : Finset V} (h : IsWitnessSet ends I ℱ e S) : (ends e).Crosses (S : Set V) := by
  exact (mem_cutEdges.mp (h.2.symm ▸ mem_singleton_self e)).2

/-- Membership characterization for `betweenEdges`. -/
theorem mem_betweenEdges {ends : E → Sym2 V} {J : Finset E} {S T : Finset V} {e : E} :
    e ∈ betweenEdges ends J S T ↔ e ∈ J ∧ PairBetween (ends e) S T := by
  classical
  simp [betweenEdges]

/-- Characterization of `PairBetween` on an unordered pair `s(u, v)`. -/
theorem pairBetween_mk_iff {u v : V} {S T : Finset V} :
    PairBetween s(u, v) S T ↔ (u ∈ S ∧ v ∈ T) ∨ (v ∈ S ∧ u ∈ T) := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- `PairBetween` is symmetric in `S` and `T`. -/
theorem pairBetween_comm {p : Sym2 V} {S T : Finset V} :
    PairBetween p S T ↔ PairBetween p T S := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [pairBetween_mk_iff, pairBetween_mk_iff]
    tauto

/-- A pair crosses `S` iff it has one endpoint in `S` and one outside `S`. -/
theorem sym2_crosses_coe_iff {p : Sym2 V} {S : Finset V} :
    p.Crosses (S : Set V) ↔ ∃ u ∈ S, ∃ v, v ∉ S ∧ p = s(u, v) := by
  induction p using Sym2.ind with
  | _ x y =>
    rw [Sym2.crosses_mk_iff]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
      · exact ⟨x, hx, y, hy, rfl⟩
      · exact ⟨y, hy, x, hx, Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩

/-- A pair crosses `S` iff it lies between `S` and `Sᶜ`. -/
theorem sym2_crosses_iff_pairBetween_compl [Fintype V] [DecidableEq V]
    {p : Sym2 V} {S : Finset V} :
    p.Crosses (S : Set V) ↔ PairBetween p S Sᶜ := by
  rw [sym2_crosses_coe_iff]
  simp [PairBetween]

/-- Connection between `cutEdges` and `Cslib.Multigraph.edgeCut`. -/
theorem cutEdges_eq_inter_edgeCut [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J S = J ∩ Cslib.Multigraph.edgeCut ends S := by
  ext e
  rw [mem_cutEdges, mem_inter, Cslib.Multigraph.mem_edgeCut, sym2_crosses_iff_pairBetween_compl]
  rfl

/-- `cutEdges` on the full edge set equals `Cslib.Multigraph.edgeCut`. -/
theorem cutEdges_univ_eq_edgeCut [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (S : Finset V) :
    cutEdges ends Finset.univ S = Cslib.Multigraph.edgeCut ends S := by
  classical
  rw [cutEdges_eq_inter_edgeCut, univ_inter]

/-- `cutEdges` equals `betweenEdges` with the complement `Sᶜ`. -/
theorem cutEdges_eq_betweenEdges_compl [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J S = betweenEdges ends J S Sᶜ := by
  ext e
  rw [mem_cutEdges, mem_betweenEdges, sym2_crosses_iff_pairBetween_compl]

/-- `cutEdges` is invariant under complementation. -/
theorem cutEdges_compl [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J Sᶜ = cutEdges ends J S := by
  ext e
  rw [mem_cutEdges, mem_cutEdges, Finset.coe_compl, Sym2.crosses_compl]

/-- `cutDeg` is invariant under complementation. -/
theorem cutDeg_compl [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutDeg ends J Sᶜ = cutDeg ends J S := by
  rw [cutDeg, cutDeg, cutEdges_compl]

/-- `cutEdges` of the empty vertex set is empty. -/
@[simp]
theorem cutEdges_empty_set (ends : E → Sym2 V) (J : Finset E) :
    cutEdges ends J ∅ = ∅ := by
  ext e
  rw [mem_cutEdges, sym2_crosses_coe_iff]
  simp

/-- `cutEdges` of the full vertex set is empty. -/
@[simp]
theorem cutEdges_univ_set [Fintype V] (ends : E → Sym2 V) (J : Finset E) :
    cutEdges ends J Finset.univ = ∅ := by
  ext e
  rw [mem_cutEdges, sym2_crosses_coe_iff]
  simp

/-- `cutEdges` is monotone in the edge set. -/
@[gcongr]
theorem cutEdges_mono {ends : E → Sym2 V} {J₁ J₂ : Finset E} (h : J₁ ⊆ J₂) (S : Finset V) :
    cutEdges ends J₁ S ⊆ cutEdges ends J₂ S := by
  intro e he
  rw [mem_cutEdges] at he ⊢
  exact ⟨h he.1, he.2⟩

/-- `cutDeg` is monotone in the edge set. -/
@[gcongr]
theorem cutDeg_mono {ends : E → Sym2 V} {J₁ J₂ : Finset E} (h : J₁ ⊆ J₂) (S : Finset V) :
    cutDeg ends J₁ S ≤ cutDeg ends J₂ S :=
  card_le_card (cutEdges_mono h S)

/-- `cutEdges` of a subset `J` is a subset of `J`. -/
theorem cutEdges_subset (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J S ⊆ J := fun _ he ↦ (mem_cutEdges.mp he).1

/-- `cutEdges` distributes over union of edge sets. -/
theorem cutEdges_union [DecidableEq E] (ends : E → Sym2 V) (J₁ J₂ : Finset E) (S : Finset V) :
    cutEdges ends (J₁ ∪ J₂) S = cutEdges ends J₁ S ∪ cutEdges ends J₂ S := by
  ext e
  simp only [mem_cutEdges, mem_union]
  tauto

/-- `cutEdges` of a disjoint union of edge sets adds degrees. -/
theorem cutDeg_union_of_disjoint [DecidableEq E] {ends : E → Sym2 V} {J₁ J₂ : Finset E}
    (hd : Disjoint J₁ J₂) (S : Finset V) :
    cutDeg ends (J₁ ∪ J₂) S = cutDeg ends J₁ S + cutDeg ends J₂ S := by
  rw [cutDeg, cutEdges_union, card_union_of_disjoint]
  · rfl
  · exact hd.mono (cutEdges_subset ends J₁ S) (cutEdges_subset ends J₂ S)

/-- `Covers ends J S` iff `cutEdges ends J S` is nonempty. -/
theorem covers_iff_cutEdges_nonempty {ends : E → Sym2 V} {J : Finset E} {S : Finset V} :
    Covers ends J S ↔ (cutEdges ends J S).Nonempty := by
  simp only [Covers, Finset.Nonempty, mem_cutEdges]

/-- `Covers ends J S` iff `1 ≤ cutDeg ends J S`. -/
theorem covers_iff_one_le_cutDeg {ends : E → Sym2 V} {J : Finset E} {S : Finset V} :
    Covers ends J S ↔ 1 ≤ cutDeg ends J S := by
  rw [covers_iff_cutEdges_nonempty, cutDeg, Finset.one_le_card]

/-- `¬ Covers ends J S` iff `cutDeg ends J S = 0`. -/
theorem not_covers_iff_cutDeg_eq_zero {ends : E → Sym2 V} {J : Finset E} {S : Finset V} :
    ¬ Covers ends J S ↔ cutDeg ends J S = 0 := by
  rw [covers_iff_one_le_cutDeg]
  omega

/-- `Covers` is monotone in the edge set. -/
theorem Covers.mono {ends : E → Sym2 V} {J₁ J₂ : Finset E} {S : Finset V}
    (h : Covers ends J₁ S) (hsub : J₁ ⊆ J₂) : Covers ends J₂ S := by
  rcases h with ⟨e, he, hc⟩
  exact ⟨e, hsub he, hc⟩

/-- `CoversFamily` is monotone in the edge set. -/
theorem CoversFamily.mono {ends : E → Sym2 V} {J₁ J₂ : Finset E} {ℱ : Finset (Finset V)}
    (h : CoversFamily ends J₁ ℱ) (hsub : J₁ ⊆ J₂) : CoversFamily ends J₂ ℱ :=
  fun S hS ↦ (h S hS).mono hsub

/-- Characterization of `IsMinimalCover` via witness sets (`main.tex:389`). -/
theorem isMinimalCover_iff_exists_witnessSet {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)} :
    IsMinimalCover ends I ℱ ↔
      CoversFamily ends I ℱ ∧ ∀ e ∈ I, ∃ S, IsWitnessSet ends I ℱ e S := by
  classical
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, fun e he ↦ ?_⟩
    have hsub : I.erase e ⊂ I := Finset.erase_ssubset he
    have hncov : ¬ CoversFamily ends (I.erase e) ℱ := hmin (I.erase e) hsub
    simp only [CoversFamily, not_forall] at hncov
    rcases hncov with ⟨S, hS, hSncov⟩
    refine ⟨S, hS, ?_⟩
    ext f
    rw [mem_cutEdges, mem_singleton]
    constructor
    · rintro ⟨hfI, hfc⟩
      by_contra hne
      exact hSncov ⟨f, mem_erase.mpr ⟨hne, hfI⟩, hfc⟩
    · rintro hf
      rw [hf]
      rcases hcov S hS with ⟨g, hgI, hgc⟩
      have hge : g = e := by
        by_contra hne
        exact hSncov ⟨g, mem_erase.mpr ⟨hne, hgI⟩, hgc⟩
      exact hge ▸ ⟨hgI, hgc⟩
  · rintro ⟨hcov, hwit⟩
    refine ⟨hcov, fun J hJI hJcov ↦ ?_⟩
    obtain ⟨e, heI, heJ⟩ := Finset.exists_of_ssubset hJI
    obtain ⟨S, hSℱ, hcut⟩ := hwit e heI
    obtain ⟨f, hfJ, hfc⟩ := hJcov S hSℱ
    have hfcut : f ∈ cutEdges ends I S := mem_cutEdges.mpr ⟨hJI.subset hfJ, hfc⟩
    rw [hcut, mem_singleton] at hfcut
    exact heJ (hfcut ▸ hfJ)

/-- Disjoint-union cut identity: for disjoint `X, Y`,
$d_J(X) + d_J(Y) = d_J(X \cup Y) + 2 d_J(X, Y)$ (used at `main.tex:178` and `main.tex:210`). -/
theorem cutDeg_add_cutDeg_eq_union_add_two_mul_betweenDeg [DecidableEq V]
    (ends : E → Sym2 V) (J : Finset E) {X Y : Finset V} (hXY : Disjoint X Y) :
    cutDeg ends J X + cutDeg ends J Y =
      cutDeg ends J (X ∪ Y) + 2 * betweenDeg ends J X Y := by
  classical
  have hpoint : ∀ e ∈ J,
      (if (ends e).Crosses (X : Set V) then (1 : ℕ) else 0) +
        (if (ends e).Crosses (Y : Set V) then 1 else 0) =
      (if (ends e).Crosses ((X ∪ Y : Finset V) : Set V) then 1 else 0) +
        2 * (if PairBetween (ends e) X Y then 1 else 0) := by
    intro e _
    induction hp : ends e using Sym2.ind with
    | _ u v =>
      have hdisj : ∀ z, z ∈ X → z ∈ Y → False := fun z hx hy ↦
        Finset.disjoint_left.mp hXY hx hy
      simp only [Sym2.crosses_mk_iff, pairBetween_mk_iff, Finset.mem_coe, Finset.mem_union]
      by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X <;>
        by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
      all_goals first | exfalso; exact hdisj u huX huY | exfalso; exact hdisj v hvX hvY | simp [*]
  have hsum := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at hsum
  simpa only [cutDeg, cutEdges, betweenDeg, betweenEdges] using hsum

/-- The weight $w(e)$ of an edge `e` relative to a family `𝒞` (typically the family of cores):
the number of sets in `𝒞` crossed by `e` (`main.tex:408`). -/
noncomputable def edgeWeight (ends : E → Sym2 V) (𝒞 : Finset (Finset V)) (e : E) : ℕ := by
  classical
  exact #(𝒞.filter fun C : Finset V ↦ (ends e).Crosses (C : Set V))

/-- `edgeWeight` as a filtered cardinality when a `DecidablePred` instance is available. -/
theorem edgeWeight_eq_card (ends : E → Sym2 V) (𝒞 : Finset (Finset V)) (e : E)
    [DecidablePred fun C : Finset V ↦ (ends e).Crosses (C : Set V)] :
    edgeWeight ends 𝒞 e = #(𝒞.filter fun C : Finset V ↦ (ends e).Crosses (C : Set V)) := by
  classical
  simp only [edgeWeight]
  congr 1
  ext C
  simp only [mem_filter]

/-- `1 ≤ edgeWeight ends 𝒞 e` iff `e` crosses at least one set in `𝒞`. -/
theorem one_le_edgeWeight_iff {ends : E → Sym2 V} {𝒞 : Finset (Finset V)} {e : E} :
    1 ≤ edgeWeight ends 𝒞 e ↔ ∃ C ∈ 𝒞, (ends e).Crosses (C : Set V) := by
  classical
  rw [edgeWeight_eq_card, Finset.one_le_card]
  simp only [Finset.Nonempty, mem_filter]

/-- `edgeWeight ends 𝒞 e = 0` iff `e` crosses no set in `𝒞`. -/
theorem edgeWeight_eq_zero_iff {ends : E → Sym2 V} {𝒞 : Finset (Finset V)} {e : E} :
    edgeWeight ends 𝒞 e = 0 ↔ ∀ C ∈ 𝒞, ¬ (ends e).Crosses (C : Set V) := by
  have h := one_le_edgeWeight_iff (ends := ends) (𝒞 := 𝒞) (e := e)
  constructor
  · intro h0 C hC hc
    have h1 : 1 ≤ edgeWeight ends 𝒞 e := h.mpr ⟨C, hC, hc⟩
    omega
  · intro hno
    by_contra hne
    have h1 : 1 ≤ edgeWeight ends 𝒞 e := Nat.pos_of_ne_zero hne
    obtain ⟨C, hC, hc⟩ := h.mp h1
    exact hno C hC hc

/-- The subset of edges in `J` that cover at least one set in `𝒞`. -/
noncomputable def coreCoveringEdges (ends : E → Sym2 V) (J : Finset E)
    (𝒞 : Finset (Finset V)) : Finset E := by
  classical
  exact J.filter fun e ↦ ∃ C ∈ 𝒞, (ends e).Crosses (C : Set V)

/-- Membership characterization for `coreCoveringEdges`. -/
theorem mem_coreCoveringEdges {ends : E → Sym2 V} {J : Finset E} {𝒞 : Finset (Finset V)} {e : E} :
    e ∈ coreCoveringEdges ends J 𝒞 ↔ e ∈ J ∧ ∃ C ∈ 𝒞, (ends e).Crosses (C : Set V) := by
  classical
  simp [coreCoveringEdges]

/-- `coreCoveringEdges` is a subset of `J`. -/
theorem coreCoveringEdges_subset (ends : E → Sym2 V) (J : Finset E) (𝒞 : Finset (Finset V)) :
    coreCoveringEdges ends J 𝒞 ⊆ J := fun _ he ↦ (mem_coreCoveringEdges.mp he).1

/-- `edgeWeight` as a sum of indicators over `𝒞`. -/
theorem edgeWeight_eq_sum (ends : E → Sym2 V) (𝒞 : Finset (Finset V)) (e : E)
    [DecidablePred fun C : Finset V ↦ (ends e).Crosses (C : Set V)] :
    edgeWeight ends 𝒞 e = ∑ C ∈ 𝒞, if (ends e).Crosses (C : Set V) then 1 else 0 := by
  classical
  simp only [edgeWeight, Finset.card_filter]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  split_ifs <;> rfl

/-- Double counting of core degrees: $\sum_{C \in \mathcal{C}} d_J(C) = \sum_{e \in J} w(e)$. -/
theorem sum_cutDeg_eq_sum_edgeWeight (ends : E → Sym2 V) (J : Finset E)
    (𝒞 : Finset (Finset V)) :
    ∑ C ∈ 𝒞, cutDeg ends J C = ∑ e ∈ J, edgeWeight ends 𝒞 e := by
  classical
  calc
    ∑ C ∈ 𝒞, cutDeg ends J C
      = ∑ C ∈ 𝒞, ∑ e ∈ J, if (ends e).Crosses (C : Set V) then 1 else 0 := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          simp only [cutDeg, cutEdges, Finset.card_filter]
    _ = ∑ e ∈ J, ∑ C ∈ 𝒞, if (ends e).Crosses (C : Set V) then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ e ∈ J, edgeWeight ends 𝒞 e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          exact (edgeWeight_eq_sum ends 𝒞 e).symm

end CutsAndCovers

section SetFamilies

/-- The residual family $\mathcal{F}^J$ with respect to a set of unordered pairs `J`
(`main.tex:113`). -/
noncomputable def residualPairs (ℱ : Finset (Finset V)) (J : Finset (Sym2 V)) :
    Finset (Finset V) := by
  classical
  exact ℱ.filter fun S ↦ ∀ p ∈ J, ¬ p.Crosses (S : Set V)

/-- The residual family $\mathcal{F}^J = \{S \in \mathcal{F} : d_J(S) = 0\}$ with respect to an
edge set `J` (`main.tex:113`). -/
noncomputable def residual (ends : E → Sym2 V) (ℱ : Finset (Finset V)) (J : Finset E) :
    Finset (Finset V) := by
  classical
  exact ℱ.filter fun S ↦ ¬ Covers ends J S

/-- Membership in `residualPairs`. -/
theorem mem_residualPairs {ℱ : Finset (Finset V)} {J : Finset (Sym2 V)} {S : Finset V} :
    S ∈ residualPairs ℱ J ↔ S ∈ ℱ ∧ ∀ p ∈ J, ¬ p.Crosses (S : Set V) := by
  classical
  simp [residualPairs]

/-- Membership in `residual`. -/
theorem mem_residual {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {J : Finset E} {S : Finset V} :
    S ∈ residual ends ℱ J ↔ S ∈ ℱ ∧ ¬ Covers ends J S := by
  classical
  simp [residual]

/-- Membership in `residual` via `cutDeg = 0`. -/
theorem mem_residual_iff_cutDeg_eq_zero {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {J : Finset E} {S : Finset V} :
    S ∈ residual ends ℱ J ↔ S ∈ ℱ ∧ cutDeg ends J S = 0 := by
  rw [mem_residual, not_covers_iff_cutDeg_eq_zero]

/-- `residual` with respect to `J : Finset E` equals `residualPairs` on `J.image ends`. -/
theorem residual_eq_residualPairs [DecidableEq V] (ends : E → Sym2 V)
    (ℱ : Finset (Finset V)) (J : Finset E) :
    residual ends ℱ J = residualPairs ℱ (J.image ends) := by
  ext S
  simp [mem_residual, mem_residualPairs, Covers]

/-- Residual of empty edge set is the original family. -/
@[simp]
theorem residualPairs_empty (ℱ : Finset (Finset V)) :
    residualPairs ℱ ∅ = ℱ := by
  ext S
  simp [mem_residualPairs]

/-- Residual of empty edge set is the original family. -/
@[simp]
theorem residual_empty (ends : E → Sym2 V) (ℱ : Finset (Finset V)) :
    residual ends ℱ ∅ = ℱ := by
  ext S
  simp [mem_residual, Covers]

/-- Iterated `residualPairs` is the residual with respect to the union. -/
theorem residualPairs_residualPairs [DecidableEq V] (ℱ : Finset (Finset V))
    (J₁ J₂ : Finset (Sym2 V)) :
    residualPairs (residualPairs ℱ J₁) J₂ = residualPairs ℱ (J₁ ∪ J₂) := by
  ext S
  simp only [mem_residualPairs, mem_union]
  constructor
  · rintro ⟨⟨hS, h1⟩, h2⟩
    exact ⟨hS, fun p hp ↦ hp.elim (h1 p) (h2 p)⟩
  · rintro ⟨hS, h⟩
    exact ⟨⟨hS, fun p hp ↦ h p (Or.inl hp)⟩, fun p hp ↦ h p (Or.inr hp)⟩

/-- Iterated `residual` is the residual with respect to the union. -/
theorem residual_residual [DecidableEq E] (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (J₁ J₂ : Finset E) :
    residual ends (residual ends ℱ J₁) J₂ = residual ends ℱ (J₁ ∪ J₂) := by
  ext S
  simp only [mem_residual, Covers, mem_union]
  constructor
  · rintro ⟨⟨hS, h1⟩, h2⟩
    refine ⟨hS, ?_⟩
    rintro ⟨e, he | he, hc⟩
    · exact h1 ⟨e, he, hc⟩
    · exact h2 ⟨e, he, hc⟩
  · rintro ⟨hS, h⟩
    refine ⟨⟨hS, ?_⟩, ?_⟩
    · rintro ⟨e, he, hc⟩; exact h ⟨e, Or.inl he, hc⟩
    · rintro ⟨e, he, hc⟩; exact h ⟨e, Or.inr he, hc⟩

/-- `residual` is a subset of `ℱ`. -/
theorem residual_subset (ends : E → Sym2 V) (ℱ : Finset (Finset V)) (J : Finset E) :
    residual ends ℱ J ⊆ ℱ := fun _ hS ↦ (mem_residual.mp hS).1

/-- `residual` is empty iff `J` covers `ℱ`. -/
theorem residual_eq_empty_iff {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {J : Finset E} :
    residual ends ℱ J = ∅ ↔ CoversFamily ends J ℱ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_residual, CoversFamily]
  constructor
  · intro h S hS
    by_contra hc
    exact h S ⟨hS, hc⟩
  · intro h S ⟨hS, hnc⟩
    exact hnc (h S hS)

/-- The family $\mathcal{C}_{\mathcal{F}}$ of $\mathcal{F}$-cores (inclusion-minimal sets in
$\mathcal{F}$, `main.tex:111, 244`). -/
noncomputable def cores (ℱ : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact ℱ.filter fun C ↦ ∀ S ∈ ℱ, S ⊆ C → S = C

/-- Membership in `cores ℱ`. -/
theorem mem_cores {ℱ : Finset (Finset V)} {C : Finset V} :
    C ∈ cores ℱ ↔ C ∈ ℱ ∧ ∀ S ∈ ℱ, S ⊆ C → S = C := by
  classical
  simp [cores]

/-- Every core belongs to `ℱ`. -/
theorem cores_subset (ℱ : Finset (Finset V)) : cores ℱ ⊆ ℱ :=
  fun _ hC ↦ (mem_cores.mp hC).1

/-- Every set in `ℱ` contains an `ℱ`-core. -/
theorem exists_core_subset {ℱ : Finset (Finset V)} {S : Finset V} (hS : S ∈ ℱ) :
    ∃ C ∈ cores ℱ, C ⊆ S := by
  classical
  let sub := ℱ.filter fun T ↦ T ⊆ S
  have hne : sub.Nonempty := ⟨S, mem_filter.mpr ⟨hS, Subset.rfl⟩⟩
  obtain ⟨C, hCsub, hCmin⟩ := Finset.exists_min_image sub Finset.card hne
  have hCmem := mem_filter.mp hCsub
  refine ⟨C, mem_cores.mpr ⟨hCmem.1, fun T hT hTC ↦ ?_⟩, hCmem.2⟩
  have hTsub : T ∈ sub := mem_filter.mpr ⟨hT, hTC.trans hCmem.2⟩
  exact Finset.eq_of_subset_of_card_le hTC (hCmin T hTsub)

/-- `cores ℱ` is nonempty iff `ℱ` is nonempty. -/
theorem cores_nonempty_iff {ℱ : Finset (Finset V)} :
    (cores ℱ).Nonempty ↔ ℱ.Nonempty := by
  constructor
  · rintro ⟨C, hC⟩; exact ⟨C, cores_subset ℱ hC⟩
  · rintro ⟨S, hS⟩
    obtain ⟨C, hC, _⟩ := exists_core_subset hS
    exact ⟨C, hC⟩

/-- `cores ℱ` is empty iff `ℱ` is empty. -/
theorem cores_eq_empty_iff {ℱ : Finset (Finset V)} :
    cores ℱ = ∅ ↔ ℱ = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, cores_nonempty_iff]

/-- At least two of four propositions hold. -/
def AtLeastTwoOfFour (P₁ P₂ P₃ P₄ : Prop) : Prop :=
  (P₁ ∧ P₂) ∨ (P₁ ∧ P₃) ∨ (P₁ ∧ P₄) ∨ (P₂ ∧ P₃) ∨ (P₂ ∧ P₄) ∨ (P₃ ∧ P₄)

/-- Semantic characterization of `AtLeastTwoOfFour`. -/
theorem atLeastTwoOfFour_iff {P₁ P₂ P₃ P₄ : Prop} :
    AtLeastTwoOfFour P₁ P₂ P₃ P₄ ↔
      (P₁ ∧ P₂) ∨ (P₁ ∧ P₃) ∨ (P₁ ∧ P₄) ∨ (P₂ ∧ P₃) ∨ (P₂ ∧ P₄) ∨ (P₃ ∧ P₄) := by rfl

/-- If at least two of four propositions hold and two of them fail, the other two hold. -/
theorem AtLeastTwoOfFour.of_not_one_two {P₁ P₂ P₃ P₄ : Prop}
    (h : AtLeastTwoOfFour P₁ P₂ P₃ P₄) (h1 : ¬ P₁) (h2 : ¬ P₂) : P₃ ∧ P₄ := by
  unfold AtLeastTwoOfFour at h; tauto

/-- If at least two of four propositions hold and the first and third fail, the second and fourth
hold. -/
theorem AtLeastTwoOfFour.of_not_one_three {P₁ P₂ P₃ P₄ : Prop}
    (h : AtLeastTwoOfFour P₁ P₂ P₃ P₄) (h1 : ¬ P₁) (h3 : ¬ P₃) : P₂ ∧ P₄ := by
  unfold AtLeastTwoOfFour at h; tauto

/-- A set family `ℱ` on `V` is **pliable** if $\emptyset, V \notin \mathcal{F}$ and for any
$A, B \in \mathcal{F}$, at least two of $A \cap B, A \cup B, A \setminus B, B \setminus A$
belong to $\mathcal{F}$ (Definition 1, `main.tex:137-138`). -/
structure IsPliable [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop where
  /-- The empty set does not belong to `ℱ`. -/
  empty_notMem : ∅ ∉ ℱ
  /-- The full vertex set `V` does not belong to `ℱ`. -/
  univ_notMem : Finset.univ ∉ ℱ
  /-- For any `A, B ∈ ℱ`, at least two of `A ∩ B`, `A ∪ B`, `A \ B`, `B \ A` lie in `ℱ`. -/
  two_of_four : ∀ A ∈ ℱ, ∀ B ∈ ℱ,
    AtLeastTwoOfFour (A ∩ B ∈ ℱ) (A ∪ B ∈ ℱ) (A \ B ∈ ℱ) (B \ A ∈ ℱ)

/-- Property $(\gamma)$: for every edge set `J`, sets $S_1 \subset S_2$ in $\mathcal{F}^J$, and
$\mathcal{F}^J$-core $C$ crossing both $S_1$ and $S_2$, the set $S_2 \setminus (S_1 \cup C)$
is either empty or belongs to $\mathcal{F}^J$ (Definition 1, `main.tex:139-144`). -/
def HasPropertyGamma [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ (J : Finset (Sym2 V)) (S₁ S₂ C : Finset V),
    S₁ ∈ residualPairs ℱ J → S₂ ∈ residualPairs ℱ J → S₁ ⊂ S₂ →
    C ∈ cores (residualPairs ℱ J) → C.Crosses S₁ → C.Crosses S₂ →
    S₂ \ (S₁ ∪ C) = ∅ ∨ S₂ \ (S₁ ∪ C) ∈ residualPairs ℱ J

/-- Semantic characterization of `HasPropertyGamma`. -/
theorem hasPropertyGamma_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    HasPropertyGamma ℱ ↔
      ∀ (J : Finset (Sym2 V)) (S₁ S₂ C : Finset V),
        S₁ ∈ residualPairs ℱ J → S₂ ∈ residualPairs ℱ J → S₁ ⊂ S₂ →
        C ∈ cores (residualPairs ℱ J) → C.Crosses S₁ → C.Crosses S₂ →
        S₂ \ (S₁ ∪ C) = ∅ ∨ S₂ \ (S₁ ∪ C) ∈ residualPairs ℱ J := by rfl

/-- A set family `ℱ` is **$\gamma$-pliable** if it is pliable and satisfies Property $(\gamma)$
(Definition 1, `main.tex:139-144`). -/
structure IsGammaPliable [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop where
  /-- The family is pliable. -/
  pliable : IsPliable ℱ
  /-- The family satisfies Property $(\gamma)$. -/
  propertyGamma : HasPropertyGamma ℱ

/-- A set family `ℱ` is **sparse** if for every edge set `J`, every $S \in \mathcal{F}^J$ crosses
at most one $\mathcal{F}^J$-core (`main.tex:169-170`). -/
def IsSparse (ℱ : Finset (Finset V)) : Prop :=
  ∀ (J : Finset (Sym2 V)) (S C₁ C₂ : Finset V),
    S ∈ residualPairs ℱ J → C₁ ∈ cores (residualPairs ℱ J) → C₂ ∈ cores (residualPairs ℱ J) →
    S.Crosses C₁ → S.Crosses C₂ → C₁ = C₂

/-- Semantic characterization of `IsSparse`. -/
theorem isSparse_iff {ℱ : Finset (Finset V)} :
    IsSparse ℱ ↔
      ∀ (J : Finset (Sym2 V)) (S C₁ C₂ : Finset V),
        S ∈ residualPairs ℱ J → C₁ ∈ cores (residualPairs ℱ J) → C₂ ∈ cores (residualPairs ℱ J) →
        S.Crosses C₁ → S.Crosses C₂ → C₁ = C₂ := by rfl

/-- A set family `ℱ` is **$\beta$-crossing** if for every edge set `J`, every $\mathcal{F}^J$-core
crosses at most $\beta$ pairwise disjoint sets in $\mathcal{F}^J$ (`main.tex:194-195`). -/
def IsBetaCrossing (β : ℕ) (ℱ : Finset (Finset V)) : Prop :=
  ∀ (J : Finset (Sym2 V)) (C : Finset V) (𝒜 : Finset (Finset V)),
    C ∈ cores (residualPairs ℱ J) → 𝒜 ⊆ residualPairs ℱ J →
    (𝒜 : Set (Finset V)).PairwiseDisjoint id →
    (∀ S ∈ 𝒜, C.Crosses S) → #𝒜 ≤ β

/-- Semantic characterization of `IsBetaCrossing`. -/
theorem isBetaCrossing_iff {β : ℕ} {ℱ : Finset (Finset V)} :
    IsBetaCrossing β ℱ ↔
      ∀ (J : Finset (Sym2 V)) (C : Finset V) (𝒜 : Finset (Finset V)),
        C ∈ cores (residualPairs ℱ J) → 𝒜 ⊆ residualPairs ℱ J →
        (𝒜 : Set (Finset V)).PairwiseDisjoint id →
        (∀ S ∈ 𝒜, C.Crosses S) → #𝒜 ≤ β := by rfl

/-- If a pair `p` crosses neither `A` nor `B`, it crosses none of `A ∩ B`, `A ∪ B`, `A \ B`,
or `B \ A` (`main.tex:348-349`). -/
theorem not_crosses_four_of_not_crosses [DecidableEq V] {p : Sym2 V} {A B : Finset V}
    (hA : ¬ p.Crosses (A : Set V)) (hB : ¬ p.Crosses (B : Set V)) :
    ¬ p.Crosses ((A ∩ B : Finset V) : Set V) ∧
    ¬ p.Crosses ((A ∪ B : Finset V) : Set V) ∧
    ¬ p.Crosses ((A \ B : Finset V) : Set V) ∧
    ¬ p.Crosses ((B \ A : Finset V) : Set V) := by
  induction p using Sym2.ind with
  | _ x y =>
    simp only [Sym2.crosses_mk_iff, Finset.mem_coe, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff] at hA hB ⊢
    tauto

/-- Lemma `l:res` (`main.tex:351-353`): any residual family of a pliable family is pliable. -/
theorem IsPliable.of_residualPairs [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (J : Finset (Sym2 V)) :
    IsPliable (residualPairs ℱ J) where
  empty_notMem h := hℱ.empty_notMem (mem_residualPairs.mp h).1
  univ_notMem h := hℱ.univ_notMem (mem_residualPairs.mp h).1
  two_of_four A hA B hB := by
    obtain ⟨hAℱ, hAJ⟩ := mem_residualPairs.mp hA
    obtain ⟨hBℱ, hBJ⟩ := mem_residualPairs.mp hB
    have h4 := hℱ.two_of_four A hAℱ B hBℱ
    have lift : ∀ X, (X = A ∩ B ∨ X = A ∪ B ∨ X = A \ B ∨ X = B \ A) →
        X ∈ ℱ → X ∈ residualPairs ℱ J := by
      intro X hX hXℱ
      refine mem_residualPairs.mpr ⟨hXℱ, fun p hp ↦ ?_⟩
      have hnc := not_crosses_four_of_not_crosses (hAJ p hp) (hBJ p hp)
      rcases hX with rfl | rfl | rfl | rfl <;> tauto
    unfold AtLeastTwoOfFour at h4 ⊢
    rcases h4 with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨lift _ (Or.inl rfl) h1, lift _ (Or.inr (Or.inl rfl)) h2⟩
    · exact Or.inr (Or.inl ⟨lift _ (Or.inl rfl) h1, lift _ (Or.inr (Or.inr (Or.inl rfl))) h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨lift _ (Or.inl rfl) h1,
        lift _ (Or.inr (Or.inr (Or.inr rfl))) h4⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lift _ (Or.inr (Or.inl rfl)) h2,
        lift _ (Or.inr (Or.inr (Or.inl rfl))) h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lift _ (Or.inr (Or.inl rfl)) h2,
        lift _ (Or.inr (Or.inr (Or.inr rfl))) h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lift _ (Or.inr (Or.inr (Or.inl rfl))) h3,
        lift _ (Or.inr (Or.inr (Or.inr rfl))) h4⟩))))

/-- Lemma `l:res` (`main.tex:351-353`) for multigraph edge sets: any residual family of a pliable
family is pliable. -/
theorem IsPliable.of_residual [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (ends : E → Sym2 V) (J : Finset E) :
    IsPliable (residual ends ℱ J) := by
  rw [residual_eq_residualPairs]
  exact hℱ.of_residualPairs (J.image ends)

/-- Lemma `l:res` (`main.tex:351-353`): any residual family of a $\gamma$-pliable family is
$\gamma$-pliable. -/
theorem IsGammaPliable.of_residualPairs [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (J : Finset (Sym2 V)) :
    IsGammaPliable (residualPairs ℱ J) where
  pliable := hℱ.pliable.of_residualPairs J
  propertyGamma := by
    intro J' S₁ S₂ C hS₁ hS₂ hsub hC hc₁ hc₂
    rw [residualPairs_residualPairs] at hS₁ hS₂ hC ⊢
    exact hℱ.propertyGamma (J ∪ J') S₁ S₂ C hS₁ hS₂ hsub hC hc₁ hc₂

/-- Lemma `l:res` (`main.tex:351-353`) for multigraph edge sets: any residual family of a
$\gamma$-pliable family is $\gamma$-pliable. -/
theorem IsGammaPliable.of_residual [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (ends : E → Sym2 V) (J : Finset E) :
    IsGammaPliable (residual ends ℱ J) := by
  rw [residual_eq_residualPairs]
  exact hℱ.of_residualPairs (J.image ends)

/-- Property $(\gamma)$ specialized to `J = ∅` on a $\gamma$-pliable family. -/
theorem IsGammaPliable.propertyGamma_self [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) {S₁ S₂ C : Finset V} (hS₁ : S₁ ∈ ℱ) (hS₂ : S₂ ∈ ℱ)
    (hsub : S₁ ⊂ S₂) (hC : C ∈ cores ℱ) (hc₁ : C.Crosses S₁) (hc₂ : C.Crosses S₂) :
    S₂ \ (S₁ ∪ C) = ∅ ∨ S₂ \ (S₁ ∪ C) ∈ ℱ := by
  have h := hℱ.propertyGamma ∅ S₁ S₂ C
  simp only [residualPairs_empty] at h
  exact h hS₁ hS₂ hsub hC hc₁ hc₂

/-- Residual closure of sparsity (`main.tex:716`). -/
theorem IsSparse.of_residualPairs {ℱ : Finset (Finset V)}
    (hℱ : IsSparse ℱ) (J : Finset (Sym2 V)) :
    IsSparse (residualPairs ℱ J) := by
  classical
  intro J' S C₁ C₂ hS hC₁ hC₂ hc₁ hc₂
  rw [residualPairs_residualPairs] at hS hC₁ hC₂
  exact hℱ (J ∪ J') S C₁ C₂ hS hC₁ hC₂ hc₁ hc₂

/-- Residual closure of sparsity for multigraph edge sets (`main.tex:716`). -/
theorem IsSparse.of_residual {ℱ : Finset (Finset V)}
    (hℱ : IsSparse ℱ) (ends : E → Sym2 V) (J : Finset E) :
    IsSparse (residual ends ℱ J) := by
  classical
  rw [residual_eq_residualPairs]
  exact hℱ.of_residualPairs (J.image ends)

/-- Sparsity specialized to `J = ∅`. -/
theorem IsSparse.unique_core_crossing {ℱ : Finset (Finset V)}
    (hℱ : IsSparse ℱ) {S C₁ C₂ : Finset V} (hS : S ∈ ℱ) (hC₁ : C₁ ∈ cores ℱ)
    (hC₂ : C₂ ∈ cores ℱ) (hc₁ : S.Crosses C₁) (hc₂ : S.Crosses C₂) : C₁ = C₂ := by
  have h := hℱ ∅ S C₁ C₂
  simp only [residualPairs_empty] at h
  exact h hS hC₁ hC₂ hc₁ hc₂

/-- Residual closure of the $\beta$-crossing property. -/
theorem IsBetaCrossing.of_residualPairs {β : ℕ} {ℱ : Finset (Finset V)}
    (hℱ : IsBetaCrossing β ℱ) (J : Finset (Sym2 V)) :
    IsBetaCrossing β (residualPairs ℱ J) := by
  classical
  intro J' C 𝒜 hC h𝒜 hdisj hcross
  rw [residualPairs_residualPairs] at hC h𝒜
  exact hℱ (J ∪ J') C 𝒜 hC h𝒜 hdisj hcross

/-- Residual closure of the $\beta$-crossing property for multigraph edge sets. -/
theorem IsBetaCrossing.of_residual {β : ℕ} {ℱ : Finset (Finset V)}
    (hℱ : IsBetaCrossing β ℱ) (ends : E → Sym2 V) (J : Finset E) :
    IsBetaCrossing β (residual ends ℱ J) := by
  classical
  rw [residual_eq_residualPairs]
  exact hℱ.of_residualPairs (J.image ends)

/-- $\beta$-crossing specialized to `J = ∅`. -/
theorem IsBetaCrossing.card_le_self {β : ℕ} {ℱ : Finset (Finset V)}
    (hℱ : IsBetaCrossing β ℱ) {C : Finset V} {𝒜 : Finset (Finset V)}
    (hC : C ∈ cores ℱ) (h𝒜 : 𝒜 ⊆ ℱ) (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id)
    (hcross : ∀ S ∈ 𝒜, C.Crosses S) : #𝒜 ≤ β := by
  have h := hℱ ∅ C 𝒜
  simp only [residualPairs_empty] at h
  exact h hC h𝒜 hdisj hcross

/-- Lemma `l:CS` (`main.tex:369-374`): in a pliable family, if a core `C` intersects `S ∈ ℱ`,
then either `C ⊆ S` or `C` and `S` cross with `S \ C, S ∪ C ∈ ℱ` and `C ∩ S, C \ S ∉ ℱ`. -/
theorem IsPliable.core_subset_or_crosses [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) {S C : Finset V} (hS : S ∈ ℱ) (hC : C ∈ cores ℱ)
    (hinter : (C ∩ S).Nonempty) :
    C ⊆ S ∨ (C.Crosses S ∧ S \ C ∈ ℱ ∧ S ∪ C ∈ ℱ ∧ C ∩ S ∉ ℱ ∧ C \ S ∉ ℱ) := by
  by_cases hCS : C ⊆ S
  · exact Or.inl hCS
  · right
    obtain ⟨hCℱ, hCmin⟩ := mem_cores.mp hC
    have hCdiff : (C \ S).Nonempty := Finset.sdiff_nonempty.mpr hCS
    have hSdiff : (S \ C).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hSC
      have heq : S = C := hCmin S hS hSC
      exact hCS (heq ▸ Subset.rfl)
    have hcap_not : C ∩ S ∉ ℱ := by
      intro hmem
      have heq : C ∩ S = C := hCmin (C ∩ S) hmem inter_subset_left
      exact hCS (heq ▸ inter_subset_right)
    have hdiff_not : C \ S ∉ ℱ := by
      intro hmem
      have heq : C \ S = C := hCmin (C \ S) hmem sdiff_subset
      obtain ⟨v, hv⟩ := hinter
      have hv1 : v ∈ C := (mem_inter.mp hv).1
      have hv2 : v ∈ S := (mem_inter.mp hv).2
      rw [← heq] at hv1
      exact (mem_sdiff.mp hv1).2 hv2
    have h24 := hℱ.two_of_four C hCℱ S hS
    have hboth : C ∪ S ∈ ℱ ∧ S \ C ∈ ℱ := h24.of_not_one_three hcap_not hdiff_not
    have hcup : S ∪ C ∈ ℱ := union_comm C S ▸ hboth.1
    have hcompl : (Cᶜ ∩ Sᶜ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, ← compl_union, compl_eq_empty_iff] at hempty
      exact hℱ.univ_notMem (hempty ▸ hboth.1)
    have hcross : C.Crosses S :=
      Finset.crosses_iff.mpr ⟨hinter, hCdiff, hSdiff, hcompl⟩
    exact ⟨hcross, hboth.2, hcup, hcap_not, hdiff_not⟩

/-- Corollary in Lemma `l:CS` (`main.tex:373`): the cores of a pliable family are pairwise
disjoint. -/
theorem IsPliable.cores_pairwise_disjoint [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) :
    (cores ℱ : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe] at hC₁ hC₂
  rw [Function.onFun, id, id, Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_inter
  have hinter : (C₁ ∩ C₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_inter
  rcases hℱ.core_subset_or_crosses (cores_subset ℱ hC₂) hC₁ hinter with hsub | ⟨_, hdiff, _, _, _⟩
  · exact hne ((mem_cores.mp hC₂).2 C₁ (cores_subset ℱ hC₁) hsub)
  · have heq : C₂ \ C₁ = C₂ := (mem_cores.mp hC₂).2 (C₂ \ C₁) hdiff sdiff_subset
    obtain ⟨v, hv⟩ := hinter
    have hv2 : v ∈ C₂ := (mem_inter.mp hv).2
    rw [← heq] at hv2
    exact (mem_sdiff.mp hv2).2 (mem_inter.mp hv).1

/-- Every core of a pliable family is nonempty. -/
theorem IsPliable.nonempty_of_mem [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) {S : Finset V} (hS : S ∈ ℱ) : S.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hℱ.empty_notMem (h ▸ hS)

end SetFamilies

end Papers.arxiv_2504_03910
