module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.Circuits

import Mathlib.Data.Fintype.CardEmbedding

/-!
# The Hard Clique Constraint System `F_{G, k}`, Slimness, and Treewidth

Formalization of Section 4.1 (`\label{section:lower_bounds}`) of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`, lines 956–1018):

1. **The hard constraint system `F_{G, k}`**: `CliqueVar`, `CliqueCon`, `chiVertex`, `chiEdgeDir`,
   `chiEdge`, `cliqueSystem`, `OrderedClique`, `OrderedClique.toAssignment`, and the model
   characterization (`cliqueAssignment_satisfies`, `satisfies_cliqueSystem_iff`,
   `cliqueSystem_completeGraph_modelCount`).
2. **Complete-OBDD slimness**: `hasCompleteOBDDWidthLe_chiEdge_five`,
   `hasCompleteOBDDWidthLe_chiEdge` (`\le 8`), and `hasCompleteOBDDWidthLe_chiVertex`
   (`\le |V| * k + 2`).
3. **Dual and incidence treewidth bounds**: `dualTreewidth_cliqueSystem_le`,
   `incidenceTreewidth_cliqueSystem_le_add_one`, `incidenceTreewidth_cliqueSystem_le`, and the
   sharpness witness `incidenceTreewidth_cliqueSystem_fin2_one` for `k = 1`.

## Source correspondence

* `\label{lemma:models_are_ordered_k_cliques}` — `cliqueAssignment_satisfies`,
  `satisfies_cliqueSystem_iff`, `OrderedClique.toAssignment_injective`,
  `cliqueSystem_completeGraph_modelCount`.
* `\label{lemma:chi_uv_are_slim_for_complete_OBDD}` — `hasCompleteOBDDWidthLe_chiEdge_five`,
  `hasCompleteOBDDWidthLe_chiEdge`.
* `\label{lemma:chi_i_are_slim_for_complete_OBDD}` — `hasCompleteOBDDWidthLe_chiVertex`.
* `\label{lemma:tw_at_most_k}` — `dualTreewidth_cliqueSystem_le`,
  `incidenceTreewidth_cliqueSystem_le_add_one`, `incidenceTreewidth_cliqueSystem_le`.

## Formalization notes

* In `\label{lemma:chi_uv_are_slim_for_complete_OBDD}` (`arXiv:2502.00434`, line 1002), the proof
  states that `\sum_{i \in [k]} x_i[uv] = 1` admits a width-`2` complete OBDD, whereas for
  `k \ge 3` it requires width `3` (tracking counts `0`, `1`, and `\ge 2`). The lemma's stated
  bound of width at most `8` holds directly (`hasCompleteOBDDWidthLe_chiEdge_five` gives width `5`).
* In `\label{lemma:tw_at_most_k}` (`arXiv:2502.00434`, lines 1013–1016), combining dual
  treewidth `\le k` with `tw_i \le tw_d + 1` yields `\le k + 1` rather than `\le k`, and for
  `k = 1` the incidence graph of `F_{K_2, 1}` is a `4`-cycle of treewidth `2 > 1`
  (`incidenceTreewidth_cliqueSystem_fin2_one`). For all `k \ge 2`, direct bag construction
  establishes `tw_i(F_{G, k}) \le k` (`incidenceTreewidth_cliqueSystem_le`).
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. The Hard Constraint System `F_{G, k}` -/

section CliqueSystem

/-- Directed adjacent variable `x_i[uv]` for clique position `i : Fin k` and ordered adjacent
pair `(fst, snd)` in `G`. -/
@[ext]
structure CliqueVar {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Clique position index in `Fin k`. -/
  idx : Fin k
  /-- First endpoint of the directed edge variable. -/
  fst : V
  /-- Second endpoint of the directed edge variable. -/
  snd : V
  /-- Adjacency witness in `G`. -/
  adj : G.Adj fst snd
deriving DecidableEq

namespace CliqueVar

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Swap the orientation of a directed edge variable `x_i[uv]` to `x_i[vu]`. -/
def edgeSymm (x : CliqueVar G k) : CliqueVar G k :=
  ⟨x.idx, x.snd, x.fst, x.adj.symm⟩

@[simp, grind =]
lemma edgeSymm_idx (x : CliqueVar G k) : x.edgeSymm.idx = x.idx := by rfl

@[simp, grind =]
lemma edgeSymm_fst (x : CliqueVar G k) : x.edgeSymm.fst = x.snd := by rfl

@[simp, grind =]
lemma edgeSymm_snd (x : CliqueVar G k) : x.edgeSymm.snd = x.fst := by rfl

@[simp]
lemma edgeSymm_edgeSymm (x : CliqueVar G k) : x.edgeSymm.edgeSymm = x := by rfl

/-- Underlying unordered edge of `x : CliqueVar G k` in `G.edgeSet`. -/
def edge (x : CliqueVar G k) : G.edgeSet :=
  ⟨s(x.fst, x.snd), x.adj⟩

lemma edge_def (x : CliqueVar G k) : x.edge = ⟨s(x.fst, x.snd), x.adj⟩ := by rfl

@[simp, grind =]
lemma edge_edgeSymm (x : CliqueVar G k) : x.edgeSymm.edge = x.edge := by
  ext1
  exact Sym2.eq_swap

/-- Equivalence between `CliqueVar G k` and `Fin k × {p : V × V // G.Adj p.1 p.2}`. -/
def equivProd (G : SimpleGraph V) (k : ℕ) :
    CliqueVar G k ≃ Fin k × {p : V × V // G.Adj p.1 p.2} where
  toFun x := ⟨x.idx, ⟨(x.fst, x.snd), x.adj⟩⟩
  invFun q := ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp]
lemma equivProd_apply (x : CliqueVar G k) :
    equivProd G k x = ⟨x.idx, ⟨(x.fst, x.snd), x.adj⟩⟩ := by rfl

@[simp]
lemma equivProd_symm_apply (q : Fin k × {p : V × V // G.Adj p.1 p.2}) :
    (equivProd G k).symm q = ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩ := by rfl

instance [Fintype V] [DecidableRel G.Adj] : Fintype (CliqueVar G k) :=
  Fintype.ofEquiv _ (equivProd G k).symm

/-- Number of variables in `F_{K_n, k}` equals `k * (n * (n - 1))`. -/
theorem card_completeGraph (n k : ℕ) :
    Fintype.card (CliqueVar (SimpleGraph.completeGraph (Fin n)) k) = k * (n * (n - 1)) := by
  classical
  rw [Fintype.card_congr (equivProd _ _), Fintype.card_prod, Fintype.card_fin]
  congr 1
  have hdisj :
      Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hp1 hp2
  have hunion :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
    ext p; simp [ne_or_eq]
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin n))) (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun a _ ↦ ?_)).trans
      (Finset.card_fin n)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at hsum
  have hcard :
      Fintype.card {p : Fin n × Fin n // (SimpleGraph.completeGraph (Fin n)).Adj p.1 p.2} =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card :=
    Fintype.card_of_subtype _ fun p ↦ by simp [SimpleGraph.completeGraph_eq_top]
  rw [hcard]
  have hsub : n * n - n = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

end CliqueVar

/-- Constraint index for `F_{G, k}`: either vertex constraint `χ_i` or edge constraint `χ_e`. -/
inductive CliqueCon {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Vertex existence/uniqueness constraint `χ_i` for clique slot `i : Fin k`. -/
  | vertex (i : Fin k)
  /-- Edge consistency constraint `χ_{uv}` for unordered edge `e : G.edgeSet`. -/
  | edge (e : G.edgeSet)
deriving DecidableEq

namespace CliqueCon

/-- Equivalence between `CliqueCon G k` and `Fin k ⊕ G.edgeSet`. -/
def equivSum {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    CliqueCon G k ≃ Fin k ⊕ G.edgeSet where
  toFun
    | .vertex i => .inl i
    | .edge e => .inr e
  invFun
    | .inl i => .vertex i
    | .inr e => .edge e
  left_inv c := by cases c <;> rfl
  right_inv s := by cases s <;> rfl

instance {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) : Finite (CliqueCon G k) :=
  Finite.of_equiv _ (equivSum G k).symm

instance {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Fintype (CliqueCon G k) :=
  Fintype.ofEquiv _ (equivSum G k).symm

end CliqueCon

section CliqueConstraints

section ChiEdgeDir

variable {V : Type*} (G : SimpleGraph V) (k : ℕ)

/-- Directed form of the edge constraint `χ_{uv}` for adjacent endpoints `u` and `v`. -/
def chiEdgeDir {u v : V} (hadj : G.Adj u v) (α : CliqueVar G k → Bool) : Bool :=
  decide (
    ((Finset.univ.filter fun i : Fin k ↦ α ⟨i, u, v, hadj⟩ = true).card = 1 ∧
     (Finset.univ.filter fun i : Fin k ↦ α ⟨i, v, u, hadj.symm⟩ = true).card = 1) ∨
    (∀ i : Fin k, α ⟨i, u, v, hadj⟩ = false ∧ α ⟨i, v, u, hadj.symm⟩ = false))

lemma chiEdgeDir_def {u v : V} (hadj : G.Adj u v) (α : CliqueVar G k → Bool) :
    chiEdgeDir G k hadj α = decide (
      ((Finset.univ.filter fun i : Fin k ↦ α ⟨i, u, v, hadj⟩ = true).card = 1 ∧
       (Finset.univ.filter fun i : Fin k ↦ α ⟨i, v, u, hadj.symm⟩ = true).card = 1) ∨
      (∀ i : Fin k, α ⟨i, u, v, hadj⟩ = false ∧ α ⟨i, v, u, hadj.symm⟩ = false)) := by rfl

theorem chiEdgeDir_symm {u v : V} (hadj : G.Adj u v) (α : CliqueVar G k → Bool) :
    chiEdgeDir G k hadj α = chiEdgeDir G k hadj.symm α := by
  simp only [chiEdgeDir_def]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩) (fun hall ↦ .inr fun i ↦ (hall i).symm),
    fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩) (fun hall ↦ .inr fun i ↦ (hall i).symm)⟩

private lemma cliqueVar_edge_eq_iff {x : CliqueVar G k} {u v : V} (hadj : G.Adj u v) :
    x.edge = ⟨s(u, v), hadj⟩ ↔ (x.fst = u ∧ x.snd = v) ∨ (x.fst = v ∧ x.snd = u) := by
  rw [Subtype.ext_iff, CliqueVar.edge_def]
  exact Sym2.eq_iff

end ChiEdgeDir

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)

/-- Evaluation of vertex constraint `χ_i` in `F_{G, k}`. -/
@[expose] def chiVertex (i : Fin k) (α : CliqueVar G k → Bool) : Bool :=
  decide (∃ u : V,
    (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ x.fst = u ∧ α x = true).card =
      k - 1 ∧
    (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true).card = k - 1)

lemma chiVertex_def (i : Fin k) (α : CliqueVar G k → Bool) :
    chiVertex G k i α = decide (∃ u : V,
      (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ x.fst = u ∧ α x = true).card =
        k - 1 ∧
      (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true).card = k - 1) := by rfl

@[simp, grind =]
lemma chiVertex_eq_true_iff {i : Fin k} {α : CliqueVar G k → Bool} :
    chiVertex G k i α = true ↔
      ∃ u : V,
        (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ x.fst = u ∧ α x = true).card =
          k - 1 ∧
        (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true).card = k - 1 := by
  simp [chiVertex_def]

/-- Evaluation of unordered edge constraint `χ_e` for `e : G.edgeSet`. -/
@[expose] def chiEdge (e : G.edgeSet) (α : CliqueVar G k → Bool) : Bool :=
  let S := Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e ∧ α x = true
  decide (S.card = 0 ∨ (S.card = 2 ∧ (S.image CliqueVar.fst).card = 2))

lemma chiEdge_def (e : G.edgeSet) (α : CliqueVar G k → Bool) :
    chiEdge G k e α =
      let S := Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e ∧ α x = true
      decide (S.card = 0 ∨ (S.card = 2 ∧ (S.image CliqueVar.fst).card = 2)) := by rfl

@[simp, grind =]
theorem chiEdge_mk {u v : V} (hadj : G.Adj u v) (α : CliqueVar G k → Bool) :
    chiEdge G k ⟨s(u, v), hadj⟩ α = chiEdgeDir G k hadj α := by
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  let S := Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e ∧ α x = true
  let A₁ := Finset.univ.filter fun i : Fin k ↦ α ⟨i, u, v, hadj⟩ = true
  let A₂ := Finset.univ.filter fun i : Fin k ↦ α ⟨i, v, u, hadj.symm⟩ = true
  have huv : u ≠ v := hadj.ne
  have hS_split :
      S = A₁.image (fun i ↦ ⟨i, u, v, hadj⟩) ∪ A₂.image (fun i ↦ ⟨i, v, u, hadj.symm⟩) := by
    ext x
    simp only [S, A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨he, hα⟩
      rcases (cliqueVar_edge_eq_iff G k hadj).mp he with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · left; refine ⟨x.idx, ?_, CliqueVar.ext rfl hf.symm hs.symm⟩
        have hx : (⟨x.idx, u, v, hadj⟩ : CliqueVar G k) = x :=
          CliqueVar.ext rfl hf.symm hs.symm
        simpa [hx] using hα
      · right; refine ⟨x.idx, ?_, CliqueVar.ext rfl hf.symm hs.symm⟩
        have hx : (⟨x.idx, v, u, hadj.symm⟩ : CliqueVar G k) = x :=
          CliqueVar.ext rfl hf.symm hs.symm
        simpa [hx] using hα
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨(cliqueVar_edge_eq_iff G k hadj).mpr (.inl ⟨rfl, rfl⟩), hi⟩
      · exact ⟨(cliqueVar_edge_eq_iff G k hadj).mpr (.inr ⟨rfl, rfl⟩), hi⟩
  have hdisj : Disjoint (A₁.image fun i ↦ (⟨i, u, v, hadj⟩ : CliqueVar G k))
      (A₂.image fun i ↦ (⟨i, v, u, hadj.symm⟩ : CliqueVar G k)) := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
    exact huv (congrArg CliqueVar.fst h).symm
  have hcard1 : (A₁.image fun i ↦ (⟨i, u, v, hadj⟩ : CliqueVar G k)).card = A₁.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg CliqueVar.idx h
  have hcard2 : (A₂.image fun i ↦ (⟨i, v, u, hadj.symm⟩ : CliqueVar G k)).card = A₂.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg CliqueVar.idx h
  have hScard : S.card = A₁.card + A₂.card := by
    rw [hS_split, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  rw [chiEdge_def, chiEdgeDir_def]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change S.card = 0 ∨ (S.card = 2 ∧ (S.image CliqueVar.fst).card = 2) ↔
    (A₁.card = 1 ∧ A₂.card = 1) ∨
      (∀ i : Fin k, α ⟨i, u, v, hadj⟩ = false ∧ α ⟨i, v, u, hadj.symm⟩ = false)
  constructor
  · rintro (h0 | ⟨h2, himg⟩)
    · right
      intro i
      have h1 : α ⟨i, u, v, hadj⟩ ≠ true := fun ht ↦ by
        have hm : i ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        have := Finset.card_pos.mpr ⟨i, hm⟩
        omega
      have h2' : α ⟨i, v, u, hadj.symm⟩ ≠ true := fun ht ↦ by
        have hm : i ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        have := Finset.card_pos.mpr ⟨i, hm⟩
        omega
      exact ⟨Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2'⟩
    · left
      have hsub : S.image CliqueVar.fst ⊆ {u, v} := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        rcases (cliqueVar_edge_eq_iff G k hadj).mp (Finset.mem_filter.mp hx).2.1 with
          ⟨hf, _⟩ | ⟨hf, _⟩ <;> simp [hf]
      have heq_img : S.image CliqueVar.fst = {u, v} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, himg])
      rcases Finset.mem_image.mp (heq_img ▸ by simp : u ∈ S.image CliqueVar.fst) with
        ⟨x₁, hx₁, hx₁u⟩
      rcases Finset.mem_image.mp (heq_img ▸ by simp : v ∈ S.image CliqueVar.fst) with
        ⟨x₂, hx₂, hx₂v⟩
      rw [hS_split, Finset.mem_union] at hx₁ hx₂
      have hA1pos : 0 < A₁.card := by
        rcases hx₁ with h | h
        · rcases Finset.mem_image.mp h with ⟨i, hi, _⟩; exact Finset.card_pos.mpr ⟨i, hi⟩
        · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact (huv hx₁u.symm).elim
      have hA2pos : 0 < A₂.card := by
        rcases hx₂ with h | h
        · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact (huv hx₂v).elim
        · rcases Finset.mem_image.mp h with ⟨i, hi, _⟩; exact Finset.card_pos.mpr ⟨i, hi⟩
      omega
  · rintro (⟨hA1, hA2⟩ | hall)
    · right
      refine ⟨by omega, ?_⟩
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < A₂.card)
      have hsub : S.image CliqueVar.fst ⊆ {u, v} := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        rcases (cliqueVar_edge_eq_iff G k hadj).mp (Finset.mem_filter.mp hx).2.1 with
          ⟨hf, _⟩ | ⟨hf, _⟩ <;> simp [hf]
      have hsup : {u, v} ⊆ S.image CliqueVar.fst := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_image.mpr ⟨⟨i₁, w, v, hadj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (cliqueVar_edge_eq_iff G k hadj).mpr (.inl ⟨rfl, rfl⟩),
              (Finset.mem_filter.mp hi₁).2⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i₂, w, u, hadj.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (cliqueVar_edge_eq_iff G k hadj).mpr (.inr ⟨rfl, rfl⟩),
              (Finset.mem_filter.mp hi₂).2⟩, rfl⟩
      rw [Finset.Subset.antisymm hsub hsup, Finset.card_pair huv]
    · left
      have hA1 : A₁ = ∅ := by
        ext i; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rw [(hall i).1]; decide
      have hA2 : A₂ = ∅ := by
        ext i; simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rw [(hall i).2]; decide
      rw [hScard, hA1, hA2]; simp

/-- The hard constraint system `F_{G, k}` encoding ordered `k`-cliques in `G`. -/
@[expose] def cliqueSystem : ConstraintSystem (CliqueVar G k) (CliqueCon G k) where
  scope
    | .vertex i => Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i
    | .edge e => Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e
  eval
    | .vertex i => chiVertex G k i
    | .edge e => chiEdge G k e
  depends_on_scope := by
    rintro (i | e) α β h
    · simp only [chiVertex_def]
      congr 1; apply propext
      have hf1 : ∀ u : V,
          (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ x.fst = u ∧ α x = true) =
            (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ x.fst = u ∧ β x = true) :=
        fun u ↦ Finset.filter_congr fun x _ ↦ by
          by_cases hxi : x.idx = i
          · rw [h x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)]
          · simp [hxi]
      have hf2 :
          (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true) =
            (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ β x = true) :=
        Finset.filter_congr fun x _ ↦ by
          by_cases hxi : x.idx = i
          · rw [h x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)]
          · simp [hxi]
      simp only [hf1, hf2]
    · simp only [chiEdge_def]
      have hf :
          (Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e ∧ α x = true) =
            (Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e ∧ β x = true) :=
        Finset.filter_congr fun x _ ↦ by
          by_cases hxe : x.edge = e
          · rw [h x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩)]
          · simp [hxe]
      rw [hf]

@[simp, grind =]
lemma cliqueSystem_scope_vertex (i : Fin k) :
    (cliqueSystem G k).scope (.vertex i) = Finset.univ.filter fun x : CliqueVar G k ↦ x.idx =
      i := by rfl

@[simp, grind =]
lemma cliqueSystem_scope_edge (e : G.edgeSet) :
    (cliqueSystem G k).scope (.edge e) = Finset.univ.filter fun x : CliqueVar G k ↦ x.edge = e := by
      rfl

@[simp, grind =]
lemma cliqueSystem_eval_vertex (i : Fin k) (α : CliqueVar G k → Bool) :
    (cliqueSystem G k).eval (.vertex i) α = chiVertex G k i α := by rfl

@[simp, grind =]
lemma cliqueSystem_eval_edge (e : G.edgeSet) (α : CliqueVar G k → Bool) :
    (cliqueSystem G k).eval (.edge e) α = chiEdge G k e α := by rfl

end CliqueConstraints

section OrderedCliques

/-- An ordered `k`-clique in `G`: an injective map `Fin k → V` whose image is a clique. -/
@[ext]
structure OrderedClique {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Sequence of `k` distinct vertices forming a clique. -/
  toFun : Fin k → V
  /-- Distinctness of the clique vertices. -/
  injective : Function.Injective toFun
  /-- Pairwise adjacency of distinct clique indices. -/
  adj_of_ne : ∀ ⦃i j : Fin k⦄, i ≠ j → G.Adj (toFun i) (toFun j)

instance {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    CoeFun (OrderedClique G k) (fun _ ↦ Fin k → V) :=
  ⟨OrderedClique.toFun⟩

namespace OrderedClique

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Vertex set of an ordered `k`-clique. -/
def vertexSet (S : OrderedClique G k) : Set V := Set.range S

lemma vertexSet_def (S : OrderedClique G k) : S.vertexSet = Set.range S := by rfl

@[simp, grind =]
lemma mem_vertexSet_iff {S : OrderedClique G k} {v : V} : v ∈ S.vertexSet ↔
    ∃ i : Fin k, S i = v := by rfl

/-- Canonical Boolean assignment `α_S` encoding an ordered `k`-clique `S`. -/
def toAssignment [DecidableEq V] (S : OrderedClique G k) (x : CliqueVar G k) : Bool :=
  decide (S x.idx = x.fst ∧ ∃ j : Fin k, S j = x.snd)

lemma toAssignment_def [DecidableEq V] (S : OrderedClique G k) (x : CliqueVar G k) :
    S.toAssignment x = decide (S x.idx = x.fst ∧ ∃ j : Fin k, S j = x.snd) := by rfl

@[simp, grind =]
lemma toAssignment_eq_true_iff [DecidableEq V] {S : OrderedClique G k} {x : CliqueVar G k} :
    S.toAssignment x = true ↔ S x.idx = x.fst ∧ ∃ j : Fin k, S j = x.snd := by
  simp [toAssignment_def]

@[simp]
lemma toAssignment_edge_self [DecidableEq V] (S : OrderedClique G k) {i j : Fin k}
    (hij : i ≠ j) :
    S.toAssignment ⟨i, S i, S j, S.adj_of_ne hij⟩ = true := by
  simp

/-- Any two ordered `k`-cliques with `2 ≤ k` and equal `toAssignment` are equal. -/
theorem toAssignment_injective [DecidableEq V] (hk : 2 ≤ k) :
    Function.Injective (toAssignment (G := G) (k := k)) := by
  intro S T hST
  ext i
  let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j] at hval
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : i.val + 1 = k := by have := i.isLt; omega
      rw [this, Nat.mod_self] at hval; omega
  have hs : S.toAssignment ⟨i, S i, S j, S.adj_of_ne hij⟩ = true := S.toAssignment_edge_self hij
  rw [hST, toAssignment_eq_true_iff] at hs
  exact hs.1.symm

end OrderedClique

section CliqueModels

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

private lemma card_filter_idx_eq {S : OrderedClique G k} (i : Fin k) (p : CliqueVar G k → Prop)
    [DecidablePred p] (hp_inv : ∀ j : Fin k, ∀ hji : j ≠ i,
      p ⟨i, S i, S j, S.adj_of_ne hji.symm⟩) :
    (Finset.univ.filter fun x : CliqueVar G k ↦
      x.idx = i ∧ p x ∧ S.toAssignment x = true).card = k - 1 := by
  rw [show k - 1 = (Finset.univ.erase i).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]]
  refine (Finset.card_bij (fun j hj ↦
      (⟨i, S i, S j, S.adj_of_ne (Finset.mem_erase.mp hj).1.symm⟩ : CliqueVar G k))
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
      hp_inv j (Finset.mem_erase.mp hj).1,
      OrderedClique.toAssignment_eq_true_iff.mpr ⟨rfl, j, rfl⟩⟩)
    (fun j₁ _ j₂ _ h ↦ S.injective (congrArg CliqueVar.snd h)) ?_).symm
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    OrderedClique.toAssignment_eq_true_iff] at hx
  obtain ⟨rfl, _, hfst, j, hj⟩ := hx
  have hji : j ≠ x.idx := fun heq ↦ x.adj.ne (by rw [← hfst, ← hj, heq])
  exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, CliqueVar.ext rfl hfst hj⟩

/-- Every ordered `k`-clique assignment `α_S` satisfies `F_{G, k}`. -/
theorem cliqueAssignment_satisfies (S : OrderedClique G k) :
    (cliqueSystem G k).satisfies S.toAssignment := by
  rw [ConstraintSystem.satisfies_iff]
  rintro (i | e)
  · rw [cliqueSystem_eval_vertex, chiVertex_eq_true_iff]
    refine ⟨S i, card_filter_idx_eq i (fun x ↦ x.fst = S i) (fun _ _ ↦ rfl), ?_⟩
    simpa only [true_and] using card_filter_idx_eq i (fun _ ↦ True) (fun _ _ ↦ trivial)
  · rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      rw [cliqueSystem_eval_edge, chiEdge_mk G k hadj, chiEdgeDir_def, decide_eq_true_eq]
      by_cases hu : ∃ a : Fin k, S a = u
      · by_cases hv : ∃ b : Fin k, S b = v
        · left
          obtain ⟨a, ha_eq⟩ := hu
          obtain ⟨b, hb_eq⟩ := hv
          have ha : (Finset.univ.filter fun i : Fin k ↦
              S.toAssignment ⟨i, u, v, hadj⟩ = true) = {a} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              OrderedClique.toAssignment_eq_true_iff, Finset.mem_singleton]
            exact ⟨fun ⟨h, _⟩ ↦ S.injective (h.trans ha_eq.symm),
              fun h ↦ ⟨(congrArg S h).trans ha_eq, b, hb_eq⟩⟩
          have hb : (Finset.univ.filter fun i : Fin k ↦
              S.toAssignment ⟨i, v, u, hadj.symm⟩ = true) = {b} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              OrderedClique.toAssignment_eq_true_iff, Finset.mem_singleton]
            exact ⟨fun ⟨h, _⟩ ↦ S.injective (h.trans hb_eq.symm),
              fun h ↦ ⟨(congrArg S h).trans hb_eq, a, ha_eq⟩⟩
          rw [ha, hb, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩
        · right; intro i
          simp only [OrderedClique.toAssignment_def, decide_eq_false_iff_not, not_and]
          exact ⟨fun _ ↦ hv, fun h ↦ (hv ⟨i, h⟩).elim⟩
      · right; intro i
        simp only [OrderedClique.toAssignment_def, decide_eq_false_iff_not, not_and]
        exact ⟨fun h ↦ (hu ⟨i, h⟩).elim, fun _ ↦ hu⟩

/-- Every satisfying assignment of `F_{G, k}` is of the form `α_S` for an ordered `k`-clique
`S` of `G` (uniquely so when `2 ≤ k`). -/
theorem satisfies_cliqueSystem_iff (α : CliqueVar G k → Bool) :
    (cliqueSystem G k).satisfies α ↔ ∃ S : OrderedClique G k, α = S.toAssignment := by
  refine ⟨fun hsat ↦ ?_, ?_⟩
  · rw [ConstraintSystem.satisfies_iff] at hsat
    have hvertex : ∀ i : Fin k, ∃ u : V,
        (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ x.fst = u ∧ α x = true).card =
          k - 1 ∧
        (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true).card = k - 1 :=
      fun i ↦ (chiVertex_eq_true_iff G k).mp (hsat (.vertex i))
    let f : Fin k → V := fun i ↦ Classical.choose (hvertex i)
    have hf_spec : ∀ i : Fin k,
        (Finset.univ.filter fun x : CliqueVar G k ↦
          x.idx = i ∧ x.fst = f i ∧ α x = true).card = k - 1 ∧
        (Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true).card = k - 1 :=
      fun i ↦ Classical.choose_spec (hvertex i)
    have hfst_eq : ∀ {x : CliqueVar G k}, α x = true → x.fst = f x.idx := by
      intro x hx
      let A := Finset.univ.filter fun y : CliqueVar G k ↦
        y.idx = x.idx ∧ y.fst = f x.idx ∧ α y = true
      let B := Finset.univ.filter fun y : CliqueVar G k ↦ y.idx = x.idx ∧ α y = true
      have heq : A = B := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ⟨hy.1, hy.2.2⟩)
        (by rw [(hf_spec x.idx).1, (hf_spec x.idx).2])
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hx⟩
      rw [← heq] at hxB
      exact (Finset.mem_filter.mp hxB).2.2.1
    have hrev : ∀ {x : CliqueVar G k}, α x = true →
        ∃ j : Fin k, j ≠ x.idx ∧ f j = x.snd ∧
          ∃ hadj : G.Adj (f j) (f x.idx), α ⟨j, f j, f x.idx, hadj⟩ = true := by
      intro x hx
      have he' : chiEdge G k ⟨s(x.fst, x.snd), x.adj⟩ α = true := hsat (.edge x.edge)
      rw [chiEdge_mk G k x.adj, chiEdgeDir_def, decide_eq_true_eq] at he'
      rcases he' with ⟨_, hcard2⟩ | hall
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 <
          (Finset.univ.filter fun j : Fin k ↦ α ⟨j, x.snd, x.fst, x.adj.symm⟩ = true).card)
        have hαj : α ⟨j, x.snd, x.fst, x.adj.symm⟩ = true := (Finset.mem_filter.mp hj).2
        have hfsnd : x.snd = f j := hfst_eq hαj
        have hffst : x.fst = f x.idx := hfst_eq hx
        have hji : j ≠ x.idx := fun heq ↦ x.adj.ne (by rw [hffst, hfsnd, heq])
        refine ⟨j, hji, hfsnd.symm, hfsnd ▸ hffst ▸ x.adj.symm, ?_⟩
        simpa [← hfsnd, ← hffst] using hαj
      · have := (hall x.idx).1
        have hx' : (⟨x.idx, x.fst, x.snd, x.adj⟩ : CliqueVar G k) = x := CliqueVar.ext rfl rfl rfl
        rw [hx', hx] at this; cases this
    have hmatch : ∀ i j : Fin k, i ≠ j →
        ∃ x : CliqueVar G k, x.idx = i ∧ x.fst = f i ∧ x.snd = f j ∧ α x = true := by
      intro i j hij
      let Xi := Finset.univ.filter fun x : CliqueVar G k ↦
        x.idx = i ∧ x.fst = f i ∧ α x = true
      let Ji := Finset.univ.filter fun l : Fin k ↦ l ≠ i
      have hJi_card : Ji.card = k - 1 := by
        rw [show Ji = Finset.univ.erase i by ext l; simp [Ji, ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      let g : CliqueVar G k → Fin k := fun x ↦
        if hx : α x = true then Classical.choose (hrev hx) else i
      have hg_maps : ∀ x ∈ Xi, g x ∈ Ji := fun x hx ↦ by
        have hxα : α x = true := (Finset.mem_filter.mp hx).2.2.2
        have hxi : x.idx = i := (Finset.mem_filter.mp hx).2.1
        simp only [g, hxα, ↓reduceDIte, Ji, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hxi ▸ (Classical.choose_spec (hrev hxα)).1
      have hg_inj : Set.InjOn g Xi := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have hα₁ : α x₁ = true := (Finset.mem_filter.mp hx₁).2.2.2
        have hα₂ : α x₂ = true := (Finset.mem_filter.mp hx₂).2.2.2
        simp only [g, hα₁, hα₂, ↓reduceDIte] at heq
        exact CliqueVar.ext
          ((Finset.mem_filter.mp hx₁).2.1.trans (Finset.mem_filter.mp hx₂).2.1.symm)
          ((Finset.mem_filter.mp hx₁).2.2.1.trans (Finset.mem_filter.mp hx₂).2.2.1.symm)
          ((Classical.choose_spec (hrev hα₁)).2.1.symm.trans
            ((congrArg f heq).trans (Classical.choose_spec (hrev hα₂)).2.1))
      have himg_eq : Xi.image g = Ji := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hg_maps)
        (by rw [Finset.card_image_of_injOn hg_inj, (hf_spec i).1, hJi_card])
      have hj_mem : j ∈ Xi.image g := by
        rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
      rcases Finset.mem_image.mp hj_mem with ⟨x, hx, hgx⟩
      have hx_mem := Finset.mem_filter.mp hx
      have hxα : α x = true := hx_mem.2.2.2
      simp only [g, hxα, ↓reduceDIte] at hgx
      exact ⟨x, hx_mem.2.1, hx_mem.2.2.1,
        hgx ▸ (Classical.choose_spec (hrev hxα)).2.1.symm, hxα⟩
    have hadj_all : ∀ ⦃i j : Fin k⦄, i ≠ j → G.Adj (f i) (f j) := fun i j hij ↦ by
      obtain ⟨x, _, hxf, hxs, _⟩ := hmatch i j hij; exact hxf ▸ hxs ▸ x.adj
    let S : OrderedClique G k := ⟨f, fun i j hij ↦ by by_contra hne; exact (hadj_all hne).ne hij,
      hadj_all⟩
    refine ⟨S, funext fun x ↦ Bool.eq_iff_iff.mpr ?_⟩
    rw [OrderedClique.toAssignment_eq_true_iff]
    refine ⟨fun hx ↦ ⟨(hfst_eq hx).symm, ?_⟩, ?_⟩
    · obtain ⟨j, _, hjs, _⟩ := hrev hx
      exact ⟨j, hjs⟩
    rintro ⟨hxf, j, hxs⟩
    obtain ⟨y, hyi, hyf, hys, hyα⟩ :=
      hmatch x.idx j (fun heq ↦ x.adj.ne (by rw [← hxf, ← hxs, heq]))
    have hyx : y = x := CliqueVar.ext hyi (hyf.trans hxf) (hys.trans hxs)
    rw [← hyx]; exact hyα
  · rintro ⟨S, rfl⟩; exact cliqueAssignment_satisfies S

/-- For `2 ≤ k`, the model count of `F_{K_n, k}` equals `n.descFactorial k`. -/
theorem cliqueSystem_completeGraph_modelCount (n : ℕ) (hk : 2 ≤ k) :
    (cliqueSystem (SimpleGraph.completeGraph (Fin n)) k).modelCount = n.descFactorial k := by
  classical
  let G := SimpleGraph.completeGraph (Fin n)
  rw [ConstraintSystem.modelCount_def, Nat.card_eq_fintype_card]
  have e1 : OrderedClique G k ≃ (Fin k ↪ Fin n) :=
    { toFun := fun S ↦ ⟨S.toFun, S.injective⟩
      invFun := fun f ↦ ⟨f, f.injective, fun _ _ h ↦ f.injective.ne h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hbij : Function.Bijective
      (fun S : OrderedClique G k ↦
        (⟨S.toAssignment, cliqueAssignment_satisfies S⟩ :
          {α : CliqueVar G k → Bool // (cliqueSystem G k).satisfies α})) := by
    refine ⟨fun S T h ↦ OrderedClique.toAssignment_injective hk (congrArg Subtype.val h), ?_⟩
    rintro ⟨α, hα⟩
    obtain ⟨S, rfl⟩ := (satisfies_cliqueSystem_iff α).mp hα
    exact ⟨S, rfl⟩
  rw [← Fintype.card_congr (e1.symm.trans (Equiv.ofBijective _ hbij)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

end CliqueModels

end OrderedCliques

end CliqueSystem

section CliqueSlimness

section AutomatonOBDD

private noncomputable def automatonOBDD {V S : Type*} [Fintype S] {N : ℕ} (π : Fin N ≃ V)
    (init : S) (step : S → V → Bool → S) (accept : S → Bool) : CompleteOBDD V π :=
  let e := Fintype.equivFin S
  { levelWidth := fun _ ↦ Fintype.card S
    root :=
      if h : (0 : Fin (N + 1)).val < N then OBDDNode.ofFin h (e init)
      else OBDDNode.ofBool h (accept init)
    low := fun j idx ↦
      let s' := step (e.symm idx) (π j) false
      if h : j.succ.val < N then OBDDNode.ofFin h (e s')
      else OBDDNode.ofBool h (accept s')
    high := fun j idx ↦
      let s' := step (e.symm idx) (π j) true
      if h : j.succ.val < N then OBDDNode.ofFin h (e s')
      else OBDDNode.ofBool h (accept s') }

private lemma automatonOBDD_width_le {V S : Type*} [Fintype S] {N : ℕ} (π : Fin N ≃ V)
    (init : S) (step : S → V → Bool → S) (accept : S → Bool) :
    (automatonOBDD π init step accept).width ≤ Fintype.card S := by
  rw [CompleteOBDD.width_def]; exact Finset.sup_le fun _ _ ↦ le_rfl

private lemma automatonOBDD_reachNode {V S : Type*} [Fintype S] {N : ℕ} (π : Fin N ≃ V)
    (init : S) (step : S → V → Bool → S) (accept : S → Bool)
    (α : V → Bool) (inv : ℕ → S) (h0 : inv 0 = init)
    (hstep : ∀ j : Fin N, inv (j.val + 1) = step (inv j.val) (π j) (α (π j)))
    (m : Fin (N + 1)) :
    (automatonOBDD π init step accept).reachNode α m =
      if h : m.val < N then OBDDNode.ofFin h (Fintype.equivFin S (inv m.val))
      else OBDDNode.ofBool h (accept (inv m.val)) := by
  induction m using Fin.induction with
  | zero =>
    rw [CompleteOBDD.reachNode_zero]; dsimp only [automatonOBDD]
    have hz : inv ((0 : Fin (N + 1)).val) = init := by simpa using h0
    split_ifs with h0'
    · exact congrArg (OBDDNode.ofFin h0') (congrArg (Fintype.equivFin S) hz.symm)
    · exact congrArg (OBDDNode.ofBool h0') (congrArg accept hz.symm)
  | succ j ih =>
    rw [CompleteOBDD.reachNode_succ, ih]
    simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
    have hinv : inv j.succ.val = step (inv j.val) (π j) (α (π j)) := by
      rw [Fin.val_succ]; exact hstep j
    cases hα : α (π j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [automatonOBDD]
      simp only [OBDDNode.toFin_ofFin, Equiv.symm_apply_apply]
      split_ifs with hs
      · exact congrArg (OBDDNode.ofFin hs) (congrArg (Fintype.equivFin S) (by rw [hinv, hα]))
      · exact congrArg (OBDDNode.ofBool hs) (congrArg accept (by rw [hinv, hα]))
    · simp only [↓reduceIte]
      dsimp only [automatonOBDD]
      simp only [OBDDNode.toFin_ofFin, Equiv.symm_apply_apply]
      split_ifs with hs
      · exact congrArg (OBDDNode.ofFin hs) (congrArg (Fintype.equivFin S) (by rw [hinv, hα]))
      · exact congrArg (OBDDNode.ofBool hs) (congrArg accept (by rw [hinv, hα]))

private lemma eval_automatonOBDD {V S : Type*} [Fintype S] {N : ℕ} (π : Fin N ≃ V)
    (init : S) (step : S → V → Bool → S) (accept : S → Bool)
    (α : V → Bool) (inv : ℕ → S) (h0 : inv 0 = init)
    (hstep : ∀ j : Fin N, inv (j.val + 1) = step (inv j.val) (π j) (α (π j))) :
    (automatonOBDD π init step accept).eval α = accept (inv N) := by
  rw [CompleteOBDD.eval_eq_toBool_reachNode_last,
    automatonOBDD_reachNode π init step accept α inv h0 hstep (Fin.last N)]
  simp

private lemma filter_lt_succ {N : ℕ} (j : Fin N) (p : Fin N → Prop) [DecidablePred p] :
    (Finset.univ.filter fun l : Fin N ↦ l.val < j.val + 1 ∧ p l) =
      if p j then insert j (Finset.univ.filter fun l : Fin N ↦ l.val < j.val ∧ p l)
      else Finset.univ.filter fun l : Fin N ↦ l.val < j.val ∧ p l := by
  split_ifs with hp
  · ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨hlt, hpl⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim
      (fun h ↦ .inr ⟨h, hpl⟩) (fun h ↦ .inl (Fin.ext h)),
      fun h ↦ h.elim (fun h ↦ by rw [h]; exact ⟨Nat.lt_succ_self _, hp⟩)
        fun ⟨hlt, hpl⟩ ↦ ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), hpl⟩⟩
  · ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hlt, hpl⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim
      (fun h ↦ ⟨h, hpl⟩) (fun h ↦ (hp ((Fin.ext h : l = j) ▸ hpl)).elim),
      fun ⟨hlt, hpl⟩ ↦ ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), hpl⟩⟩

end AutomatonOBDD

section EdgeOBDD

private def edgeState (c1 c2 : ℕ) : Fin 5 :=
  if c1 = 0 ∧ c2 = 0 then 0
  else if c1 = 1 ∧ c2 = 0 then 1
  else if c1 = 0 ∧ c2 = 1 then 2
  else if c1 = 1 ∧ c2 = 1 then 3
  else 4

private def edgeStep {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (u v : V) (s : Fin 5) (x : CliqueVar G k) (b : Bool) : Fin 5 :=
  if b then
    if x.fst = u ∧ x.snd = v then
      match s with | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 4 | 4 => 4
    else if x.fst = v ∧ x.snd = u then
      match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 4 | 4 => 4
    else s
  else s

private lemma edgeState_succ_left (c1 c2 : ℕ) :
    edgeState (c1 + 1) c2 =
      match edgeState c1 c2 with | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 4 | 4 => 4 := by
  dsimp [edgeState]
  rcases c1 with _ | _ | _ <;> rcases c2 with _ | _ | _ <;> rfl

private lemma edgeState_succ_right (c1 c2 : ℕ) :
    edgeState c1 (c2 + 1) =
      match edgeState c1 c2 with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 4 | 4 => 4 := by
  dsimp [edgeState]
  rcases c1 with _ | _ | _ <;> rcases c2 with _ | _ | _ <;> rfl

private def prefixEdgeState {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k N : ℕ}
    (u v : V) (π : Fin N ≃ CliqueVar G k) (α : CliqueVar G k → Bool) (m : ℕ) : Fin 5 :=
  edgeState
    (Finset.univ.filter fun j : Fin N ↦
      j.val < m ∧ (π j).fst = u ∧ (π j).snd = v ∧ α (π j) = true).card
    (Finset.univ.filter fun j : Fin N ↦
      j.val < m ∧ (π j).fst = v ∧ (π j).snd = u ∧ α (π j) = true).card

private lemma prefixEdgeState_succ {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k N : ℕ}
    (u v : V) (huv : u ≠ v) (π : Fin N ≃ CliqueVar G k)
    (α : CliqueVar G k → Bool) (j : Fin N) :
    prefixEdgeState u v π α (j.val + 1) =
      edgeStep u v (prefixEdgeState u v π α j.val) (π j) (α (π j)) := by
  classical
  dsimp only [prefixEdgeState]
  let A₁ := Finset.univ.filter fun l : Fin N ↦
    l.val < j.val ∧ (π l).fst = u ∧ (π l).snd = v ∧ α (π l) = true
  let A₂ := Finset.univ.filter fun l : Fin N ↦
    l.val < j.val ∧ (π l).fst = v ∧ (π l).snd = u ∧ α (π l) = true
  have hj1 : j ∉ A₁ := by simp [A₁]
  have hj2 : j ∉ A₂ := by simp [A₂]
  have hb1 : (Finset.univ.filter fun l : Fin N ↦
      l.val < j.val + 1 ∧ (π l).fst = u ∧ (π l).snd = v ∧ α (π l) = true) =
      if (π j).fst = u ∧ (π j).snd = v ∧ α (π j) = true then insert j A₁ else A₁ :=
    filter_lt_succ j (fun l ↦ (π l).fst = u ∧ (π l).snd = v ∧ α (π l) = true)
  have hb2 : (Finset.univ.filter fun l : Fin N ↦
      l.val < j.val + 1 ∧ (π l).fst = v ∧ (π l).snd = u ∧ α (π l) = true) =
      if (π j).fst = v ∧ (π j).snd = u ∧ α (π j) = true then insert j A₂ else A₂ :=
    filter_lt_succ j (fun l ↦ (π l).fst = v ∧ (π l).snd = u ∧ α (π l) = true)
  rw [hb1, hb2]
  change edgeState _ _ = edgeStep u v (edgeState A₁.card A₂.card) (π j) (α (π j))
  cases hα : α (π j)
  · simp [edgeStep]
  · by_cases h1 : (π j).fst = u ∧ (π j).snd = v
    · simp [h1, huv, huv.symm, Finset.card_insert_of_notMem hj1,
        edgeState_succ_left, edgeStep]
    · by_cases h2 : (π j).fst = v ∧ (π j).snd = u
      · simp [h2, huv, huv.symm, Finset.card_insert_of_notMem hj2,
          edgeState_succ_right, edgeStep]
      · simp [h1, h2, edgeStep]

end EdgeOBDD

/-- Every edge constraint `χ_e` of `F_{G, k}` admits a complete `π`-OBDD of width at most `5`
for every variable ordering `π`. -/
theorem hasCompleteOBDDWidthLe_chiEdge_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {N : ℕ} (e : G.edgeSet)
    (π : Fin N ≃ CliqueVar G k) :
    HasCompleteOBDDWidthLe (chiEdge G k e) π 5 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    let B := automatonOBDD π 0 (edgeStep u v) (fun s ↦ s == 0 || s == 3)
    refine ⟨B, (automatonOBDD_width_le π _ _ _).trans (by simp), fun α ↦ ?_⟩
    rw [eval_automatonOBDD π 0 (edgeStep u v) (fun s ↦ s == 0 || s == 3) α
      (prefixEdgeState u v π α) (by simp [prefixEdgeState, edgeState])
      (prefixEdgeState_succ u v hadj.ne π α)]
    rw [chiEdge_mk G k hadj, chiEdgeDir_def]
    have card_dir : ∀ {a b : V} (hab : G.Adj a b),
        (Finset.univ.filter fun j : Fin N ↦
          j.val < N ∧ (π j).fst = a ∧ (π j).snd = b ∧ α (π j) = true).card =
        (Finset.univ.filter fun i : Fin k ↦ α ⟨i, a, b, hab⟩ = true).card := by
      intro a b hab
      refine Finset.card_bij (fun j _ ↦ (π j).idx) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ hij ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hx : (⟨(π j).idx, a, b, hab⟩ : CliqueVar G k) = π j :=
          CliqueVar.ext rfl hj.2.1.symm hj.2.2.1.symm
        simpa [hx] using hj.2.2.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact π.injective (CliqueVar.ext hij (hj₁.2.1.trans hj₂.2.1.symm)
          (hj₁.2.2.1.trans hj₂.2.2.1.symm))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨π.symm ⟨i, a, b, hab⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (π.symm _).isLt, ?_, ?_, ?_⟩, ?_⟩ <;> simp [hi]
    dsimp only [prefixEdgeState, edgeState]
    rw [card_dir hadj, card_dir hadj.symm]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, forall_and]
    set a := (Finset.univ.filter fun i : Fin k ↦ α ⟨i, u, v, hadj⟩ = true).card
    set b := (Finset.univ.filter fun i : Fin k ↦ α ⟨i, v, u, hadj.symm⟩ = true).card
    have ha0 : a = 0 ↔ ∀ i : Fin k, α ⟨i, u, v, hadj⟩ = false := by
      simp only [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_imp_iff, Bool.not_eq_true]
    have hb0 : b = 0 ↔ ∀ i : Fin k, α ⟨i, v, u, hadj.symm⟩ = false := by
      simp only [b, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_imp_iff, Bool.not_eq_true]
    rw [← ha0, ← hb0]
    split_ifs with h00 h10 h01 h11
    · simp [h00.1, h00.2]
    · simp [h10.1, h10.2]
    · simp [h01.1, h01.2]
    · simp [h11.1, h11.2]
    · exact iff_of_false (by decide) (fun h ↦ h.elim (fun ha ↦ h11 ha) (fun hb ↦ h00 hb))

/-- Every edge constraint `χ_e` of `F_{G, k}` admits a complete `π`-OBDD of width at most `8`
for every variable ordering `π`. -/
theorem hasCompleteOBDDWidthLe_chiEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {N : ℕ} (e : G.edgeSet)
    (π : Fin N ≃ CliqueVar G k) :
    HasCompleteOBDDWidthLe (chiEdge G k e) π 8 :=
  (hasCompleteOBDDWidthLe_chiEdge_five G k e π).mono (by decide)

section VertexOBDD

private def vertexStep {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (i : Fin k) (s : Unit ⊕ Unit ⊕ (V × Fin k)) (x : CliqueVar G k) (b : Bool) :
    Unit ⊕ Unit ⊕ (V × Fin k) :=
  if b && x.idx == i then
    match s with
    | .inl () => if h : 1 < k then .inr (.inr (x.fst, ⟨0, by omega⟩)) else .inr (.inl ())
    | .inr (.inl ()) => .inr (.inl ())
    | .inr (.inr (u, c)) =>
      if h : x.fst = u ∧ c.val + 1 < k - 1 then .inr (.inr (u, ⟨c.val + 1, by omega⟩))
      else .inr (.inl ())
  else s

private def vertexAccept (V : Type*) [Fintype V] (k : ℕ) : Unit ⊕ Unit ⊕ (V × Fin k) → Bool
  | .inl () => decide (k ≤ 1 ∧ 0 < Fintype.card V)
  | .inr (.inl ()) => false
  | .inr (.inr (_, c)) => decide (c.val + 1 = k - 1)

private noncomputable def vertexStateOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (k : ℕ) {N : ℕ} (π : Fin N ≃ CliqueVar G k) (S : Finset (Fin N)) :
    Unit ⊕ Unit ⊕ (V × Fin k) :=
  if h0 : S.card = 0 then .inl ()
  else if h1 : ∃ u : V, (∀ j ∈ S, (π j).fst = u) ∧ S.card ≤ k - 1 then
    .inr (.inr (Classical.choose h1, ⟨S.card - 1, by
      have hs := (Classical.choose_spec h1).2
      have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
      omega⟩))
  else .inr (.inl ())

private lemma vertexStateOf_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (k : ℕ) {N : ℕ} (i : Fin k) (π : Fin N ≃ CliqueVar G k)
    (A : Finset (Fin N)) (j : Fin N) (hjA : j ∉ A) (hji : (π j).idx = i) :
    vertexStateOf k π (insert j A) =
      vertexStep i (vertexStateOf k π A) (π j) true := by
  have hB_ne : (insert j A).card ≠ 0 := by rw [Finset.card_insert_of_notMem hjA]; omega
  dsimp only [vertexStateOf, vertexStep]
  simp only [hB_ne, hji, Bool.true_and, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
  by_cases hA0 : A.card = 0
  · have hB_eq : insert j A = {j} := by rw [Finset.card_eq_zero.mp hA0]; rfl
    have hB1 : (insert j A).card = 1 := by rw [hB_eq, Finset.card_singleton]
    simp only [hA0, ↓reduceDIte]
    by_cases hk : 1 < k
    · have hex : ∃ u : V, (∀ l ∈ insert j A, (π l).fst = u) ∧ (insert j A).card ≤ k - 1 :=
        ⟨(π j).fst, fun l hl ↦ by rw [hB_eq, Finset.mem_singleton] at hl; rw [hl], by omega⟩
      have hu : Classical.choose hex = (π j).fst :=
        ((Classical.choose_spec hex).1 j (hB_eq ▸ Finset.mem_singleton_self j)).symm
      simp only [hex, hk, ↓reduceDIte]
      exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Prod.ext hu (Fin.ext (by simp [hB1])))
    · have hno : ¬ ∃ u : V, (∀ l ∈ insert j A, (π l).fst = u) ∧ (insert j A).card ≤ k - 1 :=
        fun ⟨_, _, hle⟩ ↦ by omega
      simp only [hno, hk, ↓reduceDIte]
  · have hA_pos : 0 < A.card := Nat.pos_of_ne_zero hA0
    simp only [hA0, ↓reduceDIte]
    by_cases hA1 : ∃ u : V, (∀ l ∈ A, (π l).fst = u) ∧ A.card ≤ k - 1
    · simp only [hA1, ↓reduceDIte]
      let u := Classical.choose hA1
      have hu_spec : (∀ l ∈ A, (π l).fst = u) ∧ A.card ≤ k - 1 := Classical.choose_spec hA1
      by_cases hstep : (π j).fst = Classical.choose hA1 ∧ (A.card - 1) + 1 < k - 1
      · have hexB : ∃ w : V, (∀ l ∈ insert j A, (π l).fst = w) ∧ (insert j A).card ≤ k - 1 := by
          refine ⟨u, fun l hl ↦ ?_, by rw [Finset.card_insert_of_notMem hjA]; omega⟩
          rw [Finset.mem_insert] at hl
          exact hl.elim (fun h ↦ h ▸ hstep.1) (hu_spec.1 l)
        simp only [hexB, hstep, ↓reduceDIte]
        obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hA_pos
        have huB : Classical.choose hexB = Classical.choose hA1 :=
          ((Classical.choose_spec hexB).1 l₀ (Finset.mem_insert_of_mem hl₀)).symm.trans
            (hu_spec.1 l₀ hl₀)
        have hpair : (Classical.choose hexB, (⟨(insert j A).card - 1, by
            have := (Classical.choose_spec hexB).2; omega⟩ : Fin k)) =
            (Classical.choose hA1, ⟨(A.card - 1) + 1, by omega⟩) := by
          refine Prod.ext huB (Fin.ext ?_)
          change (insert j A).card - 1 = (A.card - 1) + 1
          rw [Finset.card_insert_of_notMem hjA]; omega
        exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) hpair
      · have hnoB : ¬ ∃ w : V, (∀ l ∈ insert j A, (π l).fst = w) ∧ (insert j A).card ≤ k - 1 := by
          rintro ⟨w, hw, hle⟩
          obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hA_pos
          have hwu : w = u :=
            (hw l₀ (Finset.mem_insert_of_mem hl₀)).symm.trans (hu_spec.1 l₀ hl₀)
          rw [Finset.card_insert_of_notMem hjA] at hle
          exact hstep ⟨(hw j (Finset.mem_insert_self j A)).trans hwu, by omega⟩
        simp only [hnoB, hstep, ↓reduceDIte]
    · have hnoB : ¬ ∃ w : V, (∀ l ∈ insert j A, (π l).fst = w) ∧ (insert j A).card ≤ k - 1 := by
        rintro ⟨w, hw, hle⟩
        refine hA1 ⟨w, fun l hl ↦ hw l (Finset.mem_insert_of_mem hl), ?_⟩
        rw [Finset.card_insert_of_notMem hjA] at hle; omega
      simp only [hA1, hnoB, ↓reduceDIte]

private noncomputable def prefixVertexState {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k N : ℕ} (i : Fin k) (π : Fin N ≃ CliqueVar G k)
    (α : CliqueVar G k → Bool) (m : ℕ) : Unit ⊕ Unit ⊕ (V × Fin k) :=
  vertexStateOf k π
    (Finset.univ.filter fun j : Fin N ↦ j.val < m ∧ (π j).idx = i ∧ α (π j) = true)

private lemma prefixVertexState_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k N : ℕ} (i : Fin k) (π : Fin N ≃ CliqueVar G k)
    (α : CliqueVar G k → Bool) (j : Fin N) :
    prefixVertexState i π α (j.val + 1) =
      vertexStep i (prefixVertexState i π α j.val) (π j) (α (π j)) := by
  dsimp only [prefixVertexState]
  rw [filter_lt_succ j (fun l ↦ (π l).idx = i ∧ α (π l) = true)]
  by_cases hp : (π j).idx = i ∧ α (π j) = true
  · simp only [hp, and_self, ↓reduceIte]
    exact vertexStateOf_insert k i π _ j (by simp) hp.1
  · simp only [hp, ↓reduceIte]
    have hcond : (α (π j) && ((π j).idx == i)) = false := by
      cases hα : α (π j) <;> cases hidx : ((π j).idx == i) <;> simp_all
    dsimp only [vertexStep]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

end VertexOBDD

/-- Every vertex constraint `χ_i` of `F_{G, k}` admits a complete `π`-OBDD of width at most
`Fintype.card V * k + 2` for every variable ordering `π`. -/
theorem hasCompleteOBDDWidthLe_chiVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {N : ℕ} (i : Fin k)
    (π : Fin N ≃ CliqueVar G k) :
    HasCompleteOBDDWidthLe (chiVertex G k i) π (Fintype.card V * k + 2) := by
  let B := automatonOBDD π (.inl ()) (vertexStep i) (vertexAccept V k)
  have hw : B.width ≤ Fintype.card V * k + 2 := by
    refine (automatonOBDD_width_le π _ _ _).trans ?_
    simp [Fintype.card_sum, Fintype.card_prod]
    omega
  refine ⟨B, hw, fun α ↦ ?_⟩
  rw [eval_automatonOBDD π (.inl ()) (vertexStep i) (vertexAccept V k) α
    (prefixVertexState i π α) (by simp [prefixVertexState, vertexStateOf])
    (prefixVertexState_succ i π α)]
  let S := Finset.univ.filter fun j : Fin N ↦ j.val < N ∧ (π j).idx = i ∧ α (π j) = true
  let T := Finset.univ.filter fun x : CliqueVar G k ↦ x.idx = i ∧ α x = true
  have hcard_ST : S.card = T.card :=
    Finset.card_bij (fun j _ ↦ π j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun x hx ↦ ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.symm x).isLt, by
        simpa using (Finset.mem_filter.mp hx).2⟩, π.apply_symm_apply x⟩)
  rw [chiVertex_def]; dsimp only [prefixVertexState, vertexStateOf]
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
  change (vertexAccept V k (if h0 : S.card = 0 then _ else _) = true) ↔ _
  split_ifs with h0 h1
  · have hT0 : T.card = 0 := hcard_ST ▸ h0
    simp only [vertexAccept, decide_eq_true_eq]
    refine ⟨fun ⟨hk1, hV⟩ ↦ ?_, fun ⟨u, _, hTcard⟩ ↦ ⟨by rw [hT0] at hTcard; omega,
      Fintype.card_pos_iff.mpr ⟨u⟩⟩⟩
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp hV
    have hk_eq : k - 1 = 0 := by have := Fin.pos i; omega
    refine ⟨u, ?_, hk_eq ▸ hT0⟩
    rw [hk_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hxi, _, hα⟩
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hα⟩
    rw [Finset.card_eq_zero.mp hT0] at hxT
    exact (Finset.notMem_empty _ hxT).elim
  · simp only [vertexAccept, decide_eq_true_eq]
    have hu1 : ∀ j ∈ S, (π j).fst = Classical.choose h1 := (Classical.choose_spec h1).1
    refine ⟨fun hc ↦ ⟨Classical.choose h1, ?_, ?_⟩, fun ⟨_, _, hTcard⟩ ↦ ?_⟩
    · have hScard : S.card = k - 1 := by
        have hc' : S.card - 1 + 1 = k - 1 := hc
        have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
        omega
      have hsub : (Finset.univ.filter fun x : CliqueVar G k ↦
          x.idx = i ∧ x.fst = Classical.choose h1 ∧ α x = true) = T := by
        ext x; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨hxi, hα⟩ ↦ ⟨hxi, by
          simpa using hu1 (π.symm x) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (π.symm x).isLt, by simp [hxi, hα]⟩), hα⟩⟩
      rw [hsub, ← hcard_ST, hScard]
    · have hc' : S.card - 1 + 1 = k - 1 := hc
      have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
      rw [← hcard_ST]; omega
    · have hScard : S.card = k - 1 := hcard_ST.trans hTcard
      have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
      change S.card - 1 + 1 = k - 1; omega
  · simp only [vertexAccept]
    refine ⟨fun hf ↦ absurd hf Bool.false_ne_true, ?_⟩
    rintro ⟨u, hcard1, hcard2⟩
    exfalso; apply h1
    have heq : (Finset.univ.filter fun x : CliqueVar G k ↦
        x.idx = i ∧ x.fst = u ∧ α x = true) = T :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, hx.2.2⟩)
        (by rw [hcard1, hcard2])
    refine ⟨u, fun j hj ↦ ?_, (hcard_ST ▸ hcard2).le⟩
    have hjT : π j ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
    rw [← heq] at hjT
    exact (Finset.mem_filter.mp hjT).2.2.1

end CliqueSlimness

section CliqueTreewidth

private def starGraph {I : Type*} (e₀ : I) : SimpleGraph I where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁ = e₀ ∨ e₂ = e₀)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isTree_starGraph {I : Type*} (e₀ : I) : (starGraph e₀).IsTree := by
  refine ⟨?_, ?_⟩
  · have hreach : ∀ e : I, (starGraph e₀).Reachable e₀ e := fun e ↦ by
      by_cases h : e = e₀
      · rw [h]
      · exact SimpleGraph.Adj.reachable ⟨Ne.symm h, .inl rfl⟩
    exact (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨e₀⟩⟩
  · intro a c hc
    by_cases ha : a = e₀
    · subst ha
      have hlen := hc.three_le_length
      have hadj1 : (starGraph a).Adj a (c.getVert 1) := by
        simpa using c.adj_getVert_succ (i := 0) (by omega)
      have hadj2 : (starGraph a).Adj (c.getVert 1) (c.getVert 2) :=
        c.adj_getVert_succ (i := 1) (by omega)
      rcases hadj2 with ⟨_, h1 | h2⟩
      · exact hadj1.1.symm h1
      · have heq := (hc.getVert_endpoint_iff (i := 2) (by omega)).mp h2; omega
    · have hsnd : c.snd = e₀ :=
        (c.adj_snd hc.not_nil).2.elim (fun h ↦ (ha h).elim) id
      have hpen : c.penultimate = e₀ :=
        (c.adj_penultimate hc.not_nil).symm.2.elim (fun h ↦ (ha h).elim) id
      exact hc.snd_ne_penultimate (hsnd.trans hpen.symm)

private def starLeavesGraph {I V : Type*} (e₀ : I) (eOf : V → I) : SimpleGraph (I ⊕ V) where
  Adj
    | .inl e₁, .inl e₂ => (starGraph e₀).Adj e₁ e₂
    | .inl e, .inr v => e = eOf v
    | .inr v, .inl e => e = eOf v
    | .inr _, .inr _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by rintro (x | x) h <;> [exact (starGraph e₀).loopless.irrefl x h; exact h]⟩

private lemma isTree_starLeavesGraph {I V : Type*} (e₀ : I) (eOf : V → I) :
    (starLeavesGraph e₀ eOf).IsTree := by
  classical
  let T := starLeavesGraph e₀ eOf
  have hS := isTree_starGraph e₀
  refine ⟨?_, ?_⟩
  · have to_e₀ : ∀ z : I ⊕ V, T.Reachable (.inl e₀) z
      | .inl e => (hS.connected e₀ e).map ⟨Sum.inl, fun h ↦ h⟩
      | .inr v => ((hS.connected e₀ (eOf v)).map ⟨Sum.inl, fun h ↦ h⟩).trans
          (SimpleGraph.Adj.reachable (rfl : T.Adj (.inl (eOf v)) (.inr v)))
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun a b ↦ (to_e₀ a).symm.trans (to_e₀ b), ⟨.inl e₀⟩⟩
  · intro a c hc
    by_cases hleaf : ∃ v : V, Sum.inr v ∈ c.support
    · obtain ⟨v, hv⟩ := hleaf
      have hc' := hc.rotate hv
      let cr := c.rotate (.inr v) hv
      have hadj1 : T.Adj (.inr v) cr.snd := cr.adj_snd hc'.not_nil
      have hadj2 : T.Adj (.inr v) cr.penultimate := (cr.adj_penultimate hc'.not_nil).symm
      have hsnd : cr.snd = .inl (eOf v) := by
        rcases hs : cr.snd with e | w <;> rw [hs] at hadj1
        · exact congrArg Sum.inl hadj1.symm
        · exact False.elim hadj1
      have hpen : cr.penultimate = .inl (eOf v) := by
        rcases hp : cr.penultimate with e | w <;> rw [hp] at hadj2
        · exact congrArg Sum.inl hadj2.symm
        · exact False.elim hadj2
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · push Not at hleaf
      let S : Set (I ⊕ V) := Set.range Sum.inl
      have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
        cases z with | inl e => exact ⟨e, rfl⟩ | inr v => exact (hleaf v hz).elim
      let cS := c.induce S hsub
      have hcS : cS.IsCycle :=
        SimpleGraph.Walk.IsCycle.of_map ((SimpleGraph.Walk.map_induce c hsub).symm ▸ hc)
      let f : T.induce S →g starGraph e₀ :=
        { toFun := fun z ↦ match z with
            | ⟨.inl e, _⟩ => e
            | ⟨.inr _, h⟩ => absurd h (by simp [S])
          map_rel' := by
            rintro ⟨_ | _, h₁⟩ ⟨_ | _, h₂⟩ hadj
            exacts [hadj, absurd h₂ (by simp [S]), absurd h₁ (by simp [S]),
              absurd h₁ (by simp [S])] }
      have hfinj : Function.Injective f := by
        rintro ⟨_ | _, h₁⟩ ⟨_ | _, h₂⟩ heq
        exacts [Subtype.ext (congrArg Sum.inl heq), absurd h₂ (by simp [S]),
          absurd h₁ (by simp [S]), absurd h₁ (by simp [S])]
      exact hS.isAcyclic (cS.map f) (hcS.map hfinj)

private lemma cliqueSystem_mem_scope_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : CliqueVar G k) (c : CliqueCon G k) :
    x ∈ (cliqueSystem G k).scope c ↔ c = .vertex x.idx ∨ c = .edge x.edge := by
  cases c with
  | vertex i => simp [cliqueSystem_scope_vertex, eq_comm]
  | edge e => simp [cliqueSystem_scope_edge, eq_comm]

private lemma ncard_range_fin_le {α : Type*} {k : ℕ} (f : Fin k → α) :
    (Set.range f).ncard ≤ k := by
  classical
  rw [show Set.range f = ↑(Finset.univ.image f) by ext x; simp]
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- The dual treewidth of `F_{G, k}` is at most `k`. -/
theorem dualTreewidth_cliqueSystem_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (cliqueSystem G k).dualTreewidth ≤ k := by
  classical
  rw [ConstraintSystem.dualTreewidth_def, SimpleGraph.treewidth_le_iff]
  by_cases hE : Nonempty G.edgeSet
  · obtain ⟨e₀⟩ := hE
    let T := starGraph e₀
    let X : G.edgeSet → Set (CliqueCon G k) :=
      fun e ↦ insert (.edge e) (Set.range fun i : Fin k ↦ .vertex i)
    refine SimpleGraph.HasTreewidthLe.of_finite (T := T) (X := X)
      ⟨⟨isTree_starGraph e₀, ?_, ?_, ?_⟩, ?_⟩
    · ext c
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases c with | vertex i => exact ⟨e₀, .inr ⟨i, rfl⟩⟩ | edge e => exact ⟨e, .inl rfl⟩
    · intro c₁ c₂ hadj
      rw [ConstraintSystem.dualGraph_adj] at hadj
      obtain ⟨_, x, hx1, hx2⟩ := hadj
      rw [cliqueSystem_mem_scope_iff] at hx1 hx2
      exact ⟨x.edge, hx1.elim (fun h ↦ h ▸ .inr ⟨x.idx, rfl⟩) (fun h ↦ h ▸ .inl rfl),
        hx2.elim (fun h ↦ h ▸ .inr ⟨x.idx, rfl⟩) (fun h ↦ h ▸ .inl rfl)⟩
    · rintro (i | e)
      · have hset : {t : G.edgeSet | CliqueCon.vertex i ∈ X t} = Set.univ := by
          ext t; simp [X]
        rw [hset]
        let φ : starGraph e₀ →g T.induce Set.univ :=
          { toFun := fun z ↦ ⟨z, trivial⟩, map_rel' := fun h ↦ h }
        exact fun ⟨a, _⟩ ⟨b, _⟩ ↦ ((isTree_starGraph e₀).connected a b).map φ
      · have hset : {t : G.edgeSet | CliqueCon.edge e ∈ X t} = {e} := by
          ext t; simp [X]
        rw [hset]; exact SimpleGraph.Preconnected.of_subsingleton
    · intro e
      refine ⟨Set.toFinite _, ?_⟩
      dsimp only [X]
      have h1 := ncard_range_fin_le (fun i : Fin k ↦ (CliqueCon.vertex i : CliqueCon G k))
      have h2 := Set.ncard_insert_le (CliqueCon.edge e : CliqueCon G k)
        (Set.range fun i : Fin k ↦ (CliqueCon.vertex i : CliqueCon G k))
      omega
  · have hbot : (cliqueSystem G k).dualGraph = ⊥ := by
      ext c₁ c₂
      simp only [ConstraintSystem.dualGraph_adj, SimpleGraph.bot_adj, iff_false, not_and,
        not_exists]
      intro _ x _ _; exact hE ⟨x.edge⟩
    rw [← SimpleGraph.treewidth_le_iff, hbot, SimpleGraph.treewidth_bot]
    exact Nat.zero_le k

/-- The incidence treewidth of `F_{G, k}` is at most `k + 1` (via `tw_i ≤ tw_d + 1`). -/
theorem incidenceTreewidth_cliqueSystem_le_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (cliqueSystem G k).incidenceTreewidth ≤ k + 1 := by
  rw [ConstraintSystem.incidenceTreewidth_def]
  have h1 := (cliqueSystem G k).incidenceTreewidth_le_dualTreewidth_add_one
  have h2 := dualTreewidth_cliqueSystem_le G k
  rw [ConstraintSystem.dualTreewidth_def] at h2
  omega

/-- For `2 ≤ k`, the incidence treewidth of `F_{G, k}` is at most `k`. -/
theorem incidenceTreewidth_cliqueSystem_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    (cliqueSystem G k).incidenceTreewidth ≤ k := by
  classical
  rw [ConstraintSystem.incidenceTreewidth_def, SimpleGraph.treewidth_le_iff]
  by_cases hE : Nonempty G.edgeSet
  · obtain ⟨e₀⟩ := hE
    let T := starLeavesGraph e₀ (fun x : CliqueVar G k ↦ x.edge)
    let Y : G.edgeSet ⊕ CliqueVar G k → Set (CliqueVar G k ⊕ CliqueCon G k) := fun
      | .inl e => insert (.inr (.edge e)) (Set.range fun i : Fin k ↦ .inr (.vertex i))
      | .inr x => {.inl x, .inr (.vertex x.idx), .inr (.edge x.edge)}
    refine SimpleGraph.HasTreewidthLe.of_finite (T := T) (X := Y)
      ⟨⟨isTree_starLeavesGraph e₀ _, ?_, ?_, ?_⟩, ?_⟩
    · ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases z with x | (i | e)
      exacts [⟨.inr x, by simp [Y]⟩, ⟨.inl e₀, .inr ⟨i, rfl⟩⟩, ⟨.inl e, .inl rfl⟩]
    · rintro (x | c) (y | d) hadj
      · exact ((cliqueSystem G k).incidenceGraph_adj_inl_inl x y hadj).elim
      · rw [ConstraintSystem.incidenceGraph_adj_inl_inr, cliqueSystem_mem_scope_iff] at hadj
        exact ⟨.inr x, by simp [Y], hadj.elim (fun h ↦ h ▸ by simp [Y]) (fun h ↦ h ▸ by simp [Y])⟩
      · rw [ConstraintSystem.incidenceGraph_adj_inr_inl, cliqueSystem_mem_scope_iff] at hadj
        exact ⟨.inr y, hadj.elim (fun h ↦ h ▸ by simp [Y]) (fun h ↦ h ▸ by simp [Y]), by simp [Y]⟩
      · exact ((cliqueSystem G k).incidenceGraph_adj_inr_inr c d hadj).elim
    · rintro (x | (i | e))
      · have hset : {z : G.edgeSet ⊕ CliqueVar G k | Sum.inl x ∈ Y z} = {.inr x} := by
          ext (e | y) <;> simp [Y, eq_comm]
        rw [hset]; exact SimpleGraph.Preconnected.of_subsingleton
      · let Fset := {z : G.edgeSet ⊕ CliqueVar G k | Sum.inr (.vertex i) ∈ Y z}
        have h_inl : ∀ e : G.edgeSet, Sum.inl e ∈ Fset := fun e ↦ by
          simp only [Fset, Set.mem_ofPred_eq, Y, Set.mem_insert_iff, Set.mem_range]
          exact .inr ⟨i, rfl⟩
        let φ : starGraph e₀ →g T.induce Fset :=
          { toFun := fun u ↦ ⟨.inl u, h_inl u⟩, map_rel' := fun h ↦ h }
        have to_e₀ : ∀ z : Fset, (T.induce Fset).Reachable ⟨.inl e₀, h_inl e₀⟩ z := by
          rintro ⟨e | y, hz⟩
          · exact ((isTree_starGraph e₀).connected e₀ e).map φ
          · have hadj : (T.induce Fset).Adj ⟨.inl y.edge, h_inl y.edge⟩ ⟨.inr y, hz⟩ := by rfl
            exact (((isTree_starGraph e₀).connected e₀ y.edge).map φ).trans hadj.reachable
        exact fun a b ↦ (to_e₀ a).symm.trans (to_e₀ b)
      · let Fset := {z : G.edgeSet ⊕ CliqueVar G k | Sum.inr (.edge e) ∈ Y z}
        have h_inl : Sum.inl e ∈ Fset := by simp [Fset, Y]
        have to_e : ∀ z : Fset, (T.induce Fset).Reachable ⟨.inl e, h_inl⟩ z := by
          rintro ⟨e' | y, hz⟩
          · have hee' : e' = e := by
              simp only [Fset, Set.mem_ofPred_eq, Y, Set.mem_insert_iff, Sum.inr.injEq,
                CliqueCon.edge.injEq, Set.mem_range] at hz
              rcases hz with h | ⟨_, h⟩
              · exact h.symm
              · cases h
            subst hee'; exact SimpleGraph.Reachable.refl _
          · have hye : y.edge = e := by
              simp only [Fset, Set.mem_ofPred_eq, Y, Set.mem_insert_iff, Set.mem_singleton_iff,
                Sum.inr.injEq, CliqueCon.edge.injEq, reduceCtorEq] at hz
              rcases hz with h | h | h
              · cases h
              · cases h
              · exact h.symm
            exact (show (T.induce Fset).Adj ⟨.inl e, h_inl⟩ ⟨.inr y, hz⟩ from hye.symm).reachable
        exact fun a b ↦ (to_e a).symm.trans (to_e b)
    · rintro (e | x)
      · refine ⟨Set.toFinite _, ?_⟩; dsimp only [Y]
        have h1 := ncard_range_fin_le
          (fun i : Fin k ↦ (Sum.inr (.vertex i) : CliqueVar G k ⊕ CliqueCon G k))
        have h2 := Set.ncard_insert_le (Sum.inr (.edge e) : CliqueVar G k ⊕ CliqueCon G k)
          (Set.range fun i : Fin k ↦ (Sum.inr (.vertex i) : CliqueVar G k ⊕ CliqueCon G k))
        omega
      · refine ⟨Set.toFinite _, ?_⟩; dsimp only [Y]
        have h1 := Set.ncard_insert_le (Sum.inl x : CliqueVar G k ⊕ CliqueCon G k)
          {Sum.inr (.vertex x.idx), Sum.inr (.edge x.edge)}
        have h2 := Set.ncard_insert_le (Sum.inr (.vertex x.idx) : CliqueVar G k ⊕ CliqueCon G k)
          {Sum.inr (.edge x.edge)}
        rw [Set.ncard_singleton] at h2; omega
  · have hbot : (cliqueSystem G k).incidenceGraph = ⊥ := by
      ext (x | c) (y | d)
      · simp
      · exact iff_of_false (fun _ ↦ hE ⟨x.edge⟩) (by simp)
      · exact iff_of_false (fun _ ↦ hE ⟨y.edge⟩) (by simp)
      · simp
    rw [← SimpleGraph.treewidth_le_iff, hbot, SimpleGraph.treewidth_bot]
    exact Nat.zero_le k

/-- Witness showing sharpness of `2 ≤ k` in `incidenceTreewidth_cliqueSystem_le`: for `k = 1`
and `G = K_2`, the incidence graph of `F_{K_2, 1}` contains a `4`-cycle and has treewidth `> 1`. -/
theorem incidenceTreewidth_cliqueSystem_fin2_one :
    1 < (cliqueSystem (SimpleGraph.completeGraph (Fin 2)) 1).incidenceTreewidth := by
  classical
  let G := SimpleGraph.completeGraph (Fin 2)
  let F := cliqueSystem G 1
  have hadj01 : G.Adj 0 1 := by decide
  let x01 : CliqueVar G 1 := ⟨0, 0, 1, hadj01⟩
  let x10 : CliqueVar G 1 := ⟨0, 1, 0, hadj01.symm⟩
  let e : G.edgeSet := ⟨s(0, 1), hadj01⟩
  let v0 : CliqueVar G 1 ⊕ CliqueCon G 1 := .inr (.vertex 0)
  let v1 : CliqueVar G 1 ⊕ CliqueCon G 1 := .inl x01
  let v2 : CliqueVar G 1 ⊕ CliqueCon G 1 := .inr (.edge e)
  let v3 : CliqueVar G 1 ⊕ CliqueCon G 1 := .inl x10
  have a01 : F.incidenceGraph.Adj v0 v1 := by
    rw [ConstraintSystem.incidenceGraph_adj_inr_inl, cliqueSystem_mem_scope_iff]; exact .inl rfl
  have a12 : F.incidenceGraph.Adj v1 v2 := by
    rw [ConstraintSystem.incidenceGraph_adj_inl_inr, cliqueSystem_mem_scope_iff]; exact .inr rfl
  have a23 : F.incidenceGraph.Adj v2 v3 := by
    rw [ConstraintSystem.incidenceGraph_adj_inr_inl, cliqueSystem_mem_scope_iff]
    exact .inr (congrArg CliqueCon.edge (Subtype.ext Sym2.eq_swap))
  have a30 : F.incidenceGraph.Adj v3 v0 := by
    rw [ConstraintSystem.incidenceGraph_adj_inl_inr, cliqueSystem_mem_scope_iff]; exact .inl rfl
  let w : F.incidenceGraph.Walk v0 v0 :=
    .cons a01 (.cons a12 (.cons a23 (.cons a30 .nil)))
  have hnot : ¬ F.incidenceGraph.IsAcyclic := fun hacyc ↦ by
    have hxne : x01 ≠ x10 := fun h ↦ by cases congrArg CliqueVar.fst h
    have hene : CliqueCon.vertex (G := G) (k := 1) 0 ≠ .edge e := fun h ↦ by cases h
    have hnv01 : v0 ≠ v1 := by simp [v0, v1]
    have hnv02 : v0 ≠ v2 := by simp [v0, v2, hene]
    have hnv03 : v0 ≠ v3 := by simp [v0, v3]
    have hnv12 : v1 ≠ v2 := by simp [v1, v2]
    have hnv13 : v1 ≠ v3 := by simp [v1, v3, hxne]
    have hnv23 : v2 ≠ v3 := by simp [v2, v3]
    refine hacyc w ?_
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, (fun h ↦ by have := congrArg SimpleGraph.Walk.length h; simp [w] at this), ?_⟩
    · change ([s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v0)] : List (Sym2 _)).Nodup
      simp [hnv01, hnv02, hnv03, hnv12, hnv13, hnv23, hnv01.symm, hnv02.symm, hnv03.symm]
    · change ([v1, v2, v3, v0] : List (CliqueVar G 1 ⊕ CliqueCon G 1)).Nodup
      simp [hnv01.symm, hnv02.symm, hnv03.symm, hnv12, hnv13, hnv23]
  rw [ConstraintSystem.incidenceTreewidth_def]
  by_contra! hle
  exact hnot (SimpleGraph.treewidth_le_one_iff_isAcyclic.mp hle)

end CliqueTreewidth

end Papers.arxiv_2502_00434
