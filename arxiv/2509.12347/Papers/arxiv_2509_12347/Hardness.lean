module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2509_12347.GraphGuarantees

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# W[1]-Hardness of `(n/2 - k)`-Coloring on Graphs Whose Complement Has a Perfect Matching

This module formalizes the parameterized lower bound of Shyan Akmal and Tomohiro Koana,
"Graph Coloring Below Guarantees via Co-Triangle Packing" (`arXiv:2509.12347`):

* **Claim (`claim:reduction`, `main.tex:934-964`)**: given a `k`-partite graph `G` with `k` parts
  of size `n` (`k ≥ 1`, `n ≥ 1`), the auxiliary graph `reductionGraph G` on `N = 2kn + 2`
  vertices has a perfect matching (`reductionGraph_hasPerfectMatching`) and admits a clique cover
  of size `ℓ = k(n - 1) + 2` if and only if `G` contains a `k`-clique (`claim_reduction`).
* **Theorem (`thm:hardness`, `main.tex:269-273`, proof `main.tex:890-971`)**: `(n/2 - k)`-Coloring
  is `W[1]`-hard parameterized by `k` on graphs whose complement has a perfect matching
  (`halfDualColoring_wHard`), established via a polynomial-time FPT reduction from `Clique`
  through `k`-Colored Clique and `(n/2 - k)`-Clique Cover on graphs with a perfect matching
  (`halfDualCliqueCover_wHard`).
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM

/-! ### Combinatorial Reduction Graph and Claim (`claim:reduction`) -/

section CombinatorialReduction

/-- Vertex set of the auxiliary graph built from a `k`-partite graph on `Fin k × Fin n`:
* `Sum.inl (i, j)` represents `v_{i,j}` (`i ∈ Fin k`, `j ∈ Fin n`),
* `Sum.inr (Sum.inl a)` represents `u_a` (`a ∈ Fin (k + 2)`),
* `Sum.inr (Sum.inr (i, r))` represents `w_{i,r}` (`i ∈ Fin k`, `r ∈ Fin (n - 1)`). -/
abbrev ReductionVert (k n : ℕ) : Type :=
  (Fin k × Fin n) ⊕ Fin (k + 2) ⊕ (Fin k × Fin (n - 1))

private lemma mul_sub_one_add_self (k n : ℕ) (hn : 1 ≤ n) : k * (n - 1) + k = k * n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.mul_succ]

/-- Cardinality of `ReductionVert k n`: for `n ≥ 1`, `|V| = 2kn + 2` (`main.tex:931`). -/
lemma card_reductionVert {k n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ReductionVert k n) = 2 * k * n + 2 := by
  simp only [ReductionVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := mul_sub_one_add_self k n hn
  have h2 : 2 * k * n = 2 * (k * n) := by ring
  omega

/-- Adjacency predicate of the reduction graph (`main.tex:907-915`). -/
def reductionAdj {k n : ℕ} (G : SimpleGraph (Fin k × Fin n)) :
    ReductionVert k n → ReductionVert k n → Prop
  | .inl v₁, .inl v₂ => G.Adj v₁ v₂
  | .inr (.inl a), .inr (.inl b) => a ≠ b
  | .inr (.inl a), .inl (i, j) => a.val = i.val ∧ j.val = 0
  | .inl (i, j), .inr (.inl a) => a.val = i.val ∧ j.val = 0
  | .inr (.inr (i, r)), .inl (i', j) => i = i' ∧ (j.val = r.val ∨ j.val = r.val + 1)
  | .inl (i', j), .inr (.inr (i, r)) => i = i' ∧ (j.val = r.val ∨ j.val = r.val + 1)
  | _, _ => False

/-- The auxiliary graph (`main.tex:907-915`) constructed from a `k`-partite graph `G` on
`Fin k × Fin n`. -/
def reductionGraph {k n : ℕ} (G : SimpleGraph (Fin k × Fin n)) :
    SimpleGraph (ReductionVert k n) where
  Adj := reductionAdj G
  symm := ⟨by
    rintro (v₁ | a | w₁) (v₂ | b | w₂) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact False.elim h
    · exact h
    · exact False.elim h
    · exact False.elim h⟩
  loopless := ⟨by
    rintro (v | a | w) h
    · exact G.loopless.irrefl v h
    · exact h rfl
    · exact h⟩

/-- Fixed-point-free involution witnessing the perfect matching of the reduction graph
(`main.tex:929`):
* `u_i ↔ v_{i,0}` for `i < k`,
* `u_k ↔ u_{k+1}`,
* `w_{i,r} ↔ v_{i,r+1}` for `i < k`, `r < n - 1`. -/
private def reductionMate {k n : ℕ} (hn : 1 ≤ n) : ReductionVert k n → ReductionVert k n
  | .inl (i, j) =>
      if hj : j.val = 0 then .inr (.inl ⟨i.val, by omega⟩)
      else .inr (.inr (i, ⟨j.val - 1, by omega⟩))
  | .inr (.inl a) =>
      if ha : a.val < k then .inl (⟨a.val, ha⟩, ⟨0, hn⟩)
      else if ha' : a.val = k then .inr (.inl ⟨k + 1, by omega⟩)
      else .inr (.inl ⟨k, by omega⟩)
  | .inr (.inr (i, r)) => .inl (i, ⟨r.val + 1, by omega⟩)

private lemma reductionMate_involutive {k n : ℕ} (hn : 1 ≤ n) (x : ReductionVert k n) :
    reductionMate hn (reductionMate hn x) = x := by
  rcases x with ⟨i, j⟩ | a | ⟨i, r⟩
  · by_cases hj : j.val = 0
    · simp only [reductionMate, hj, ↓reduceDIte, i.isLt]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext hj.symm))
    · simp only [reductionMate, hj, ↓reduceDIte]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
  · by_cases ha : a.val < k
    · simp only [reductionMate, ha, ↓reduceDIte]
    · by_cases ha' : a.val = k
      · have hk : ¬ (k < k) := Nat.lt_irrefl k
        have h1 : ¬ (k + 1 < k) := by omega
        have h2 : ¬ (k + 1 = k) := by omega
        have hstep : reductionMate hn (.inr (.inl a)) = .inr (.inl ⟨k + 1, by omega⟩) := by
          simp only [reductionMate, ha', hk, ↓reduceDIte]
        rw [hstep]
        simp only [reductionMate, h1, h2, ↓reduceDIte]
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ha'.symm)
      · have h1 : ¬ (k < k) := by omega
        have hstep : reductionMate hn (.inr (.inl a)) = .inr (.inl ⟨k, by omega⟩) := by
          simp only [reductionMate, ha, ha', ↓reduceDIte]
        rw [hstep]
        simp only [reductionMate, h1, ↓reduceDIte]
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
  · simp only [reductionMate, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

private lemma reductionMate_adj {k n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin k × Fin n))
    (x : ReductionVert k n) : (reductionGraph G).Adj x (reductionMate hn x) := by
  rcases x with ⟨i, j⟩ | a | ⟨i, r⟩
  · simp only [reductionMate]
    split_ifs with hj
    · exact ⟨rfl, hj⟩
    · exact ⟨rfl, Or.inr (by dsimp only; omega)⟩
  · simp only [reductionMate]
    split_ifs with ha ha'
    · exact ⟨rfl, rfl⟩
    · intro hEq
      have hval : a.val = k + 1 := congrArg Fin.val hEq
      omega
    · intro hEq
      have hval : a.val = k := congrArg Fin.val hEq
      omega
  · exact ⟨rfl, Or.inr rfl⟩

/-- The auxiliary graph contains a perfect matching (`main.tex:929`). -/
theorem reductionGraph_hasPerfectMatching {k n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin k × Fin n)) :
    ∃ M : (reductionGraph G).Subgraph, M.IsPerfectMatching := by
  let M : (reductionGraph G).Subgraph :=
    { verts := Set.univ
      Adj := fun x y => y = reductionMate hn x
      adj_sub := by rintro x y rfl; exact reductionMate_adj hn G x
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        rintro x y rfl
        exact (reductionMate_involutive hn x).symm⟩ }
  refine ⟨M, ?_, fun _ => Set.mem_univ _⟩
  intro x _
  exact ⟨reductionMate hn x, rfl, fun _ hy => hy⟩

/-- **Claim (`claim:reduction`, `main.tex:934-964`)**: for a `k`-partite graph `G` on `k` parts of
size `n` (`k ≥ 1`, `n ≥ 1`), `G` has a `k`-clique if and only if `reductionGraph G` admits a
clique cover of size `k * (n - 1) + 2`. -/
theorem claim_reduction {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin k × Fin n)}
    (hpart : ∀ i : Fin k, ∀ j₁ j₂ : Fin n, ¬ G.Adj (i, j₁) (i, j₂)) :
    (∃ S : Finset (Fin k × Fin n), G.IsNClique k S) ↔
      IsCliqueCoverable (reductionGraph G) (k * (n - 1) + 2) := by
  classical
  constructor
  · -- Forward direction: a k-clique in G gives a clique cover of size k(n - 1) + 2
    rintro ⟨S, hS⟩
    have hpart_inj : Set.InjOn Prod.fst (S : Set (Fin k × Fin n)) := by
      intro x hx y hy hxy
      by_contra hne
      have hadj := hS.isClique hx hy hne
      rcases x with ⟨i, j₁⟩
      rcases y with ⟨i', j₂⟩
      dsimp only at hxy
      subst hxy
      exact hpart i j₁ j₂ hadj
    have himg_card : (S.image Prod.fst).card = k := by
      rw [Finset.card_image_of_injOn hpart_inj, hS.card_eq]
    have himg_univ : S.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [himg_card, Fintype.card_fin])
    have hex_part : ∀ i : Fin k, ∃ j : Fin n, (i, j) ∈ S := by
      intro i
      have hi : i ∈ S.image Prod.fst := himg_univ ▸ Finset.mem_univ i
      obtain ⟨⟨i', j⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j, hmem⟩
    let sel : Fin k → Fin n := fun i => (hex_part i).choose
    have hsel_mem : ∀ i, (i, sel i) ∈ S := fun i => (hex_part i).choose_spec
    let Colors := (Fin k × Fin (n - 1)) ⊕ Fin 2
    have hCcard : Fintype.card Colors = k * (n - 1) + 2 := by
      simp only [Colors, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    let c : ReductionVert k n → Colors := fun x =>
      match x with
      | .inr (.inl _) => Sum.inr 0
      | .inr (.inr (i, r)) => Sum.inl (i, r)
      | .inl (i, j) =>
          if hj : j.val < (sel i).val then
            Sum.inl (i, ⟨j.val, by omega⟩)
          else if hj' : (sel i).val < j.val then
            Sum.inl (i, ⟨j.val - 1, by omega⟩)
          else
            Sum.inr 1
    rw [isCliqueCoverable_iff_compl_colorable]
    have hc_valid : ∀ {x y : ReductionVert k n},
        (reductionGraph G)ᶜ.Adj x y → c x ≠ c y := by
      intro x y hxy hEq
      have hne : x ≠ y := hxy.1
      have hna : ¬ (reductionGraph G).Adj x y := hxy.2
      rcases x with ⟨i, j⟩ | a | ⟨i, r⟩ <;> rcases y with ⟨i', j'⟩ | b | ⟨i', r'⟩
      · by_cases h1 : j.val < (sel i).val <;> by_cases h2 : j'.val < (sel i').val
        · simp only [c, h1, h2, ↓reduceDIte] at hEq
          have hpair := Sum.inl.inj hEq
          have hi : i = i' := congrArg Prod.fst hpair
          have hj : j.val = j'.val := congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
          exact hne (congrArg Sum.inl (Prod.ext hi (Fin.ext hj)))
        · by_cases h2' : (sel i').val < j'.val
          · simp only [c, h1, h2, h2', ↓reduceDIte] at hEq
            have hpair := Sum.inl.inj hEq
            have hi : i = i' := congrArg Prod.fst hpair
            subst hi
            have hj : j.val = j'.val - 1 :=
              congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
            omega
          · simp only [c, h1, h2, h2', ↓reduceDIte] at hEq
            exact Sum.inl_ne_inr hEq
        · by_cases h1' : (sel i).val < j.val
          · simp only [c, h1, h1', h2, ↓reduceDIte] at hEq
            have hpair := Sum.inl.inj hEq
            have hi : i = i' := congrArg Prod.fst hpair
            subst hi
            have hj : j.val - 1 = j'.val :=
              congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
            omega
          · simp only [c, h1, h1', h2, ↓reduceDIte] at hEq
            exact Sum.inr_ne_inl hEq
        · by_cases h1' : (sel i).val < j.val <;> by_cases h2' : (sel i').val < j'.val
          · simp only [c, h1, h1', h2, h2', ↓reduceDIte] at hEq
            have hpair := Sum.inl.inj hEq
            have hi : i = i' := congrArg Prod.fst hpair
            have hj : j.val - 1 = j'.val - 1 :=
              congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
            have hj_eq : j.val = j'.val := by omega
            exact hne (congrArg Sum.inl (Prod.ext hi (Fin.ext hj_eq)))
          · simp only [c, h1, h1', h2, h2', ↓reduceDIte] at hEq
            exact Sum.inl_ne_inr hEq
          · simp only [c, h1, h1', h2, h2', ↓reduceDIte] at hEq
            exact Sum.inr_ne_inl hEq
          · have hj : j = sel i := Fin.ext (by omega)
            have hj' : j' = sel i' := Fin.ext (by omega)
            subst hj hj'
            have hvne : (i, sel i) ≠ (i', sel i') := fun h => hne (congrArg Sum.inl h)
            exact hna (hS.isClique (hsel_mem i) (hsel_mem i') hvne)
      · by_cases h1 : j.val < (sel i).val
        · simp only [c, h1, ↓reduceDIte] at hEq
          exact Sum.inl_ne_inr hEq
        · by_cases h1' : (sel i).val < j.val
          · simp only [c, h1, h1', ↓reduceDIte] at hEq
            exact Sum.inl_ne_inr hEq
          · simp only [c, h1, h1', ↓reduceDIte] at hEq
            exact absurd (Sum.inr.inj hEq) (by decide)
      · by_cases h1 : j.val < (sel i).val
        · simp only [c, h1, ↓reduceDIte] at hEq
          have hpair := Sum.inl.inj hEq
          have hi : i = i' := congrArg Prod.fst hpair
          have hr : j.val = r'.val := congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
          exact hna ⟨hi.symm, Or.inl hr⟩
        · by_cases h1' : (sel i).val < j.val
          · simp only [c, h1, h1', ↓reduceDIte] at hEq
            have hpair := Sum.inl.inj hEq
            have hi : i = i' := congrArg Prod.fst hpair
            have hr : j.val - 1 = r'.val :=
              congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
            exact hna ⟨hi.symm, Or.inr (by omega)⟩
          · simp only [c, h1, h1', ↓reduceDIte] at hEq
            exact Sum.inr_ne_inl hEq
      · by_cases h2 : j'.val < (sel i').val
        · simp only [c, h2, ↓reduceDIte] at hEq
          exact Sum.inr_ne_inl hEq
        · by_cases h2' : (sel i').val < j'.val
          · simp only [c, h2, h2', ↓reduceDIte] at hEq
            exact Sum.inr_ne_inl hEq
          · simp only [c, h2, h2', ↓reduceDIte] at hEq
            exact absurd (Sum.inr.inj hEq) (by decide)
      · exact hna (fun hab => hne (congrArg (Sum.inr ∘ Sum.inl) hab))
      · exact Sum.inr_ne_inl hEq
      · by_cases h2 : j'.val < (sel i').val
        · simp only [c, h2, ↓reduceDIte] at hEq
          have hpair := Sum.inl.inj hEq
          have hi : i = i' := congrArg Prod.fst hpair
          have hr : r.val = j'.val := congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
          exact hna ⟨hi, Or.inl hr.symm⟩
        · by_cases h2' : (sel i').val < j'.val
          · simp only [c, h2, h2', ↓reduceDIte] at hEq
            have hpair := Sum.inl.inj hEq
            have hi : i = i' := congrArg Prod.fst hpair
            have hr : r.val = j'.val - 1 :=
              congrArg (fun p : Fin k × Fin (n - 1) => p.2.val) hpair
            exact hna ⟨hi, Or.inr (by omega)⟩
          · simp only [c, h2, h2', ↓reduceDIte] at hEq
            exact Sum.inl_ne_inr hEq
      · exact Sum.inl_ne_inr hEq
      · have hpair := Sum.inl.inj hEq
        exact hne (congrArg (Sum.inr ∘ Sum.inr) hpair)
    let eqv := Fintype.equivFinOfCardEq hCcard
    exact ⟨SimpleGraph.Coloring.mk (fun v => eqv (c v)) fun huv h =>
      hc_valid huv (eqv.injective h)⟩
  · -- Converse direction: a clique cover of size ℓ = k(n - 1) + 2 yields a k-clique in G
    rintro ⟨P, hcl, -, hcov⟩
    let ℓ := k * (n - 1) + 2
    let idxOf : ReductionVert k n → Fin ℓ := fun x => (hcov x).choose
    have hmem_idx : ∀ x, x ∈ P (idxOf x) := fun x => (hcov x).choose_spec
    let wIdx : Fin k × Fin (n - 1) → Fin ℓ := fun w => idxOf (.inr (.inr w))
    have hwIdx_inj : Function.Injective wIdx := by
      intro w₁ w₂ hw
      by_contra hne
      have h1 := hmem_idx (.inr (.inr w₁))
      have h2 : (Sum.inr (Sum.inr w₂) : ReductionVert k n) ∈ P (wIdx w₁) :=
        hw ▸ hmem_idx (.inr (.inr w₂))
      have hadj : (reductionGraph G).Adj (.inr (.inr w₁)) (.inr (.inr w₂)) :=
        hcl (wIdx w₁) h1 h2 (fun h => hne (Sum.inr.inj (Sum.inr.inj h)))
      exact hadj
    let CW : Finset (Fin ℓ) := Finset.univ.image wIdx
    have hCW_card : CW.card = k * (n - 1) := by
      rw [Finset.card_image_of_injective _ hwIdx_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hV_le_one : ∀ w : Fin k × Fin (n - 1),
        (Finset.univ.filter fun v : Fin k × Fin n =>
          (Sum.inl v : ReductionVert k n) ∈ P (wIdx w)).card ≤ 1 := by
      intro ⟨i, r⟩
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      by_contra hne
      have hv₁' : (Sum.inl v₁ : ReductionVert k n) ∈ P (wIdx (i, r)) :=
        (Finset.mem_filter.mp hv₁).2
      have hv₂' : (Sum.inl v₂ : ReductionVert k n) ∈ P (wIdx (i, r)) :=
        (Finset.mem_filter.mp hv₂).2
      have hw_mem : (Sum.inr (Sum.inr (i, r)) : ReductionVert k n) ∈ P (wIdx (i, r)) :=
        hmem_idx (.inr (.inr (i, r)))
      have hadj1 : (reductionGraph G).Adj (.inr (.inr (i, r))) (.inl v₁) :=
        hcl _ hw_mem hv₁' (by simp)
      have hadj2 : (reductionGraph G).Adj (.inr (.inr (i, r))) (.inl v₂) :=
        hcl _ hw_mem hv₂' (by simp)
      rcases v₁ with ⟨i₁, j₁⟩
      rcases v₂ with ⟨i₂, j₂⟩
      obtain ⟨rfl, -⟩ := hadj1
      obtain ⟨rfl, -⟩ := hadj2
      have hadj12 : G.Adj (i, j₁) (i, j₂) :=
        hcl _ hv₁' hv₂' (fun h => hne (Sum.inl.inj h))
      exact hpart i j₁ j₂ hadj12
    let V_in_CW : Finset (Fin k × Fin n) :=
      Finset.univ.filter fun v => idxOf (.inl v) ∈ CW
    have hV_in_CW_sub : V_in_CW ⊆
        Finset.univ.biUnion fun w : Fin k × Fin (n - 1) =>
          Finset.univ.filter fun v : Fin k × Fin n =>
            (Sum.inl v : ReductionVert k n) ∈ P (wIdx w) := by
      intro v hv
      have hvCW : idxOf (.inl v) ∈ CW := (Finset.mem_filter.mp hv).2
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hvCW
      rw [Finset.mem_biUnion]
      refine ⟨w, Finset.mem_univ w, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
      rw [hw]
      exact hmem_idx (.inl v)
    have hV_in_CW_card : V_in_CW.card ≤ k * (n - 1) := by
      calc V_in_CW.card
          ≤ (Finset.univ.biUnion fun w : Fin k × Fin (n - 1) =>
              Finset.univ.filter fun v : Fin k × Fin n =>
                (Sum.inl v : ReductionVert k n) ∈ P (wIdx w)).card :=
            Finset.card_le_card hV_in_CW_sub
        _ ≤ ∑ w : Fin k × Fin (n - 1),
              (Finset.univ.filter fun v : Fin k × Fin n =>
                (Sum.inl v : ReductionVert k n) ∈ P (wIdx w)).card := Finset.card_biUnion_le
        _ ≤ ∑ _w : Fin k × Fin (n - 1), 1 := Finset.sum_le_sum fun w _ => hV_le_one w
        _ = k * (n - 1) := by simp [Fintype.card_prod]
    let V_rem : Finset (Fin k × Fin n) := Finset.univ \ V_in_CW
    have hV_rem_card : k ≤ V_rem.card := by
      have hcard : V_rem.card = k * n - V_in_CW.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      have hkn := mul_sub_one_add_self k n hn
      omega
    let uLast : ReductionVert k n := .inr (.inl ⟨k + 1, by omega⟩)
    let cU : Fin ℓ := idxOf uLast
    have hcU_not_CW : cU ∉ CW := by
      intro hmem
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
      have hu_mem : uLast ∈ P (wIdx w) := hw ▸ hmem_idx uLast
      have hw_mem : (Sum.inr (Sum.inr w) : ReductionVert k n) ∈ P (wIdx w) :=
        hmem_idx (.inr (.inr w))
      have hadj : (reductionGraph G).Adj uLast (.inr (.inr w)) :=
        hcl _ hu_mem hw_mem (by simp [uLast])
      exact hadj
    have hV_not_cU : ∀ v : Fin k × Fin n, idxOf (.inl v) ≠ cU := by
      intro v hEq
      have hv_mem : (Sum.inl v : ReductionVert k n) ∈ P cU := hEq ▸ hmem_idx (.inl v)
      have hu_mem : uLast ∈ P cU := hmem_idx uLast
      have hadj : (reductionGraph G).Adj uLast (.inl v) := hcl _ hu_mem hv_mem (by simp [uLast])
      rcases v with ⟨i, j⟩
      have hi : k + 1 = i.val := hadj.1
      omega
    let remIdx : Finset (Fin ℓ) := Finset.univ \ insert cU CW
    have hremIdx_card : remIdx.card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hcU_not_CW, hCW_card]
      omega
    obtain ⟨cV, hcV⟩ := Finset.card_eq_one.mp hremIdx_card
    have hV_rem_in_cV : ∀ v ∈ V_rem, (Sum.inl v : ReductionVert k n) ∈ P cV := by
      intro v hv
      have hv_not_CW : idxOf (.inl v) ∉ CW := by
        have h := (Finset.mem_sdiff.mp hv).2
        simpa only [V_in_CW, Finset.mem_filter, Finset.mem_univ, true_and] using h
      have hv_in_rem : idxOf (.inl v) ∈ remIdx := by
        simp only [remIdx, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
        exact ⟨hV_not_cU v, hv_not_CW⟩
      rw [hcV, Finset.mem_singleton] at hv_in_rem
      exact hv_in_rem ▸ hmem_idx (.inl v)
    have hV_rem_clique : G.IsClique (V_rem : Set (Fin k × Fin n)) := by
      intro v₁ hv₁ v₂ hv₂ hne
      exact hcl cV (hV_rem_in_cV v₁ hv₁) (hV_rem_in_cV v₂ hv₂) (fun h => hne (Sum.inl.inj h))
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hV_rem_card
    exact ⟨S, hV_rem_clique.subset hSsub, hScard⟩

end CombinatorialReduction

/-! ### Parameterized Complexity Formulation and Theorem (`thm:hardness`) -/

section ComplexityHardness

/-- An instance `(graph, param)` for a below-guarantee parameterized coloring/clique-cover
problem (`(n - k)`-Coloring, `(n/2 - k)`-Coloring, etc.). -/
@[ext]
structure DualParamInstance where
  /-- The input graph. -/
  graph : Graph
  /-- The below-guarantee parameter `k`. -/
  param : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `DualParamInstance` as a framed pair `(graph, param)`. -/
enc_structure encDualParam : DualParamInstance where
  graph : encGraph,
  param : encNat

attribute [local fun_prop] encDualParam_graph_polyTime encDualParam_param_polyTime
  encDualParam_mk_polyTime

/-- A `Graph` has a perfect matching iff its induced `SimpleGraph` admits a perfect matching. -/
@[expose] def HasPerfectMatching (G : Graph) : Prop :=
  ∃ M : G.induced.Subgraph, M.IsPerfectMatching

/-- A `Graph` has a complement with a perfect matching iff `G.compl.induced` (equivalently
`G.inducedᶜ`) admits a perfect matching. -/
@[expose] def HasComplPerfectMatching (G : Graph) : Prop :=
  HasPerfectMatching G.compl

/-- The **`(n/2 - k)`-Clique Cover** problem restricted to graphs containing a perfect matching
(`main.tex:893`). -/
@[expose] def HalfDualCliqueCover : Set DualParamInstance :=
  {x | HasPerfectMatching x.graph ∧
    IsCliqueCoverable x.graph.induced (x.graph.distinctVertices.length / 2 - x.param)}

/-- The **`(n/2 - k)`-Coloring** problem restricted to graphs whose complement contains a perfect
matching (`thm:hardness`, `main.tex:269-273`). -/
@[expose] def HalfDualColoring : Set DualParamInstance :=
  {x | HasComplPerfectMatching x.graph ∧
    x.graph.induced.Colorable (x.graph.distinctVertices.length / 2 - x.param)}

/-- Complementing the graph maps `HalfDualCliqueCover` bijectively to `HalfDualColoring`. -/
lemma mem_HalfDualCliqueCover_iff_compl_mem_HalfDualColoring (x : DualParamInstance) :
    x ∈ HalfDualCliqueCover ↔
      (⟨x.graph.compl, x.param⟩ : DualParamInstance) ∈ HalfDualColoring := by
  rcases x with ⟨G, k⟩
  have hdv : G.compl.distinctVertices.length = G.distinctVertices.length := by
    rw [Graph.length_distinctVertices, Graph.length_distinctVertices]
    rfl
  have hpm : HasPerfectMatching G ↔ HasComplPerfectMatching G.compl := by
    simp only [HasComplPerfectMatching, HasPerfectMatching]
    have hcomp : (G.compl.compl.induced : SimpleGraph {v // v ∈ G.vertices}) = G.induced := by
      have h1 : (G.compl.induced : SimpleGraph {v // v ∈ G.vertices}) = G.inducedᶜ :=
        Graph.induced_compl G
      have h2 : (G.compl.compl.induced : SimpleGraph {v // v ∈ G.compl.vertices}) =
          G.compl.inducedᶜ := Graph.induced_compl G.compl
      exact h2.trans ((congrArg Compl.compl h1).trans (compl_compl G.induced))
    exact Iff.of_eq (congrArg
      (fun H : SimpleGraph {v // v ∈ G.vertices} => ∃ M : H.Subgraph, M.IsPerfectMatching)
      hcomp.symm)
  have hcol : IsCliqueCoverable G.induced (G.distinctVertices.length / 2 - k) ↔
      G.compl.induced.Colorable (G.compl.distinctVertices.length / 2 - k) := by
    rw [hdv, isCliqueCoverable_iff_compl_colorable]
    exact Iff.of_eq (congrArg
      (fun H : SimpleGraph {v // v ∈ G.vertices} =>
        H.Colorable (G.distinctVertices.length / 2 - k))
      (Graph.induced_compl G).symm)
  exact and_congr hpm hcol

/-- Fixed YES instance of `HalfDualCliqueCover`: `K₂` with `param = 0` (`2 / 2 - 0 = 1`). -/
private def yesHalfDualCC : DualParamInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

/-- Fixed NO instance of `HalfDualCliqueCover`: `K₂ ⊔ K₂` with `param = 1` (`4 / 2 - 1 = 1`). -/
private def noHalfDualCC : DualParamInstance :=
  ⟨⟨[0, 1, 2, 3], [(0, 1), (2, 3)]⟩, 1⟩

private lemma yesHalfDualCC_mem : yesHalfDualCC ∈ HalfDualCliqueCover := by
  refine ⟨?_, ?_⟩
  · let G := yesHalfDualCC.graph
    let mate : {v // v ∈ G.vertices} → {v // v ∈ G.vertices} := fun v =>
      if v.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let M : G.induced.Subgraph :=
      { verts := Set.univ
        Adj := fun u v => v = mate u
        adj_sub := by
          rintro u v rfl
          rcases u with ⟨u, hu⟩
          simp only [yesHalfDualCC, G, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;>
            simp [mate, Graph.induced, Graph.toSimpleGraph, yesHalfDualCC, G]
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨by
          rintro u v rfl
          rcases u with ⟨u, hu⟩
          simp only [yesHalfDualCC, G, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [mate]⟩ }
    exact ⟨M, fun u _ => ⟨mate u, rfl, fun _ h => h⟩, fun _ => Set.mem_univ _⟩
  · have hlen : yesHalfDualCC.graph.distinctVertices.length / 2 - yesHalfDualCC.param = 1 := by
      decide
    rw [hlen, isCliqueCoverable_iff_compl_colorable]
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv _
    simp only [yesHalfDualCC, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv.1 rfl
    · exact huv.2 (by simp [Graph.induced, Graph.toSimpleGraph, yesHalfDualCC])
    · exact huv.2 (by simp [Graph.induced, Graph.toSimpleGraph, yesHalfDualCC])
    · exact huv.1 rfl

private lemma noHalfDualCC_not_mem : noHalfDualCC ∉ HalfDualCliqueCover := by
  intro ⟨_, hcov⟩
  have hlen : noHalfDualCC.graph.distinctVertices.length / 2 - noHalfDualCC.param = 1 := by
    decide
  rw [hlen, isCliqueCoverable_iff_compl_colorable] at hcov
  obtain ⟨c⟩ := hcov
  have hadj : noHalfDualCC.graph.inducedᶜ.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨by decide, ?_⟩
    simp [Graph.induced, Graph.toSimpleGraph, noHalfDualCC]
  have hne := c.valid hadj
  exact hne (Subsingleton.elim _ _)

/-- Concrete vertex tags for `Graph.ofAdj`: `(0, i, j)` for `v_{i,j}`, `(1, i, 0)` for `u_i`,
`(2, i, j)` for `w_{i,j}`. -/
private def redVertList (k n : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  ((List.range k).flatMap fun i => (List.range n).map fun j => (0, (i, j))) ++
  ((List.range (k + 2)).map fun i => (1, (i, 0))) ++
  ((List.range k).flatMap fun i => (List.range (n - 1)).map fun j => (2, (i, j)))

/-- Concrete Boolean adjacency test on tagged vertices for the reduction graph constructed from a
general graph `G₀` (combining `Clique → ColoredClique` and
`ColoredClique → HalfDualCliqueCover`). -/
private def redAdjBool (vs₀ : List ℕ) (G₀ : Graph) (a b : ℕ × (ℕ × ℕ)) : Bool :=
  if a.1 = 0 ∧ b.1 = 0 then
    decide (a.2.1 ≠ b.2.1) && G₀.adjBool (vs₀.getD a.2.2 0) (vs₀.getD b.2.2 0)
  else if a.1 = 1 ∧ b.1 = 1 then
    decide (a.2.1 ≠ b.2.1)
  else if a.1 = 1 ∧ b.1 = 0 then
    decide (a.2.1 = b.2.1 ∧ b.2.2 = 0)
  else if a.1 = 0 ∧ b.1 = 1 then
    decide (b.2.1 = a.2.1 ∧ a.2.2 = 0)
  else if a.1 = 2 ∧ b.1 = 0 then
    decide (a.2.1 = b.2.1 ∧ (b.2.2 = a.2.2 ∨ b.2.2 = a.2.2 + 1))
  else if a.1 = 0 ∧ b.1 = 2 then
    decide (b.2.1 = a.2.1 ∧ (a.2.2 = b.2.2 ∨ a.2.2 = b.2.2 + 1))
  else false

/-- Concrete polynomial-time reduction from `Clique` to `HalfDualCliqueCover`. -/
def cliqueToHalfDualCC (x : CliqueInstance) : DualParamInstance :=
  let vs₀ := x.graph.distinctVertices
  let n := vs₀.length
  if x.m = 0 then yesHalfDualCC
  else if n < x.m then noHalfDualCC
  else
    let k := min n x.m
    ⟨Graph.ofAdj (redVertList k n) (redAdjBool vs₀ x.graph), k - 1⟩

/-- Concrete polynomial-time reduction from `Clique` to `HalfDualColoring`. -/
def cliqueToHalfDualColoring (x : CliqueInstance) : DualParamInstance :=
  let y := cliqueToHalfDualCC x
  ⟨y.graph.compl, y.param⟩

private lemma length_redVertList {k n : ℕ} (hn : 1 ≤ n) :
    (redVertList k n).length = 2 * k * n + 2 := by
  simp only [redVertList, List.length_append, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have h := mul_sub_one_add_self k n hn
  have h2 : 2 * k * n = 2 * (k * n) := by ring
  omega

/-- Index of a `ReductionVert k n` inside `redVertList k n`. -/
private def redVertIdx {k n : ℕ} : ReductionVert k n → ℕ
  | .inl (i, j) => i.val * n + j.val
  | .inr (.inl a) => k * n + a.val
  | .inr (.inr (i, r)) => k * n + (k + 2) + i.val * (n - 1) + r.val

private lemma redVertIdx_lt {k n : ℕ} (hn : 1 ≤ n) (v : ReductionVert k n) :
    redVertIdx v < (redVertList k n).length := by
  rw [length_redVertList hn]
  have hkn := mul_sub_one_add_self k n hn
  have h2kn : 2 * k * n = 2 * (k * n) := by ring
  rcases v with ⟨i, j⟩ | a | ⟨i, r⟩
  · dsimp only [redVertIdx]
    have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.isLt
    have h2 : i.val * n + j.val < (i.val + 1) * n := by nlinarith [j.isLt]
    omega
  · dsimp only [redVertIdx]; omega
  · dsimp only [redVertIdx]
    have h1 : (i.val + 1) * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right (n - 1) i.isLt
    have h2 : i.val * (n - 1) + r.val < (i.val + 1) * (n - 1) := by nlinarith [r.isLt]
    omega

private lemma redVertIdx_injective {k n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (redVertIdx (k := k) (n := n)) := by
  intro x y hEq
  have hkn := mul_sub_one_add_self k n hn
  have hlt1 : ∀ (i : Fin k) (j : Fin n), i.val * n + j.val < k * n := fun i j => by
    have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.isLt
    nlinarith [j.isLt]
  rcases x with ⟨i₁, j₁⟩ | a₁ | ⟨i₁, r₁⟩ <;> rcases y with ⟨i₂, j₂⟩ | a₂ | ⟨i₂, r₂⟩
  · dsimp only [redVertIdx] at hEq
    have hi : i₁.val = i₂.val := by
      have hdiv := congrArg (· / n) hEq
      have hn0 : 0 < n := hn
      rw [mul_comm i₁.val n, mul_comm i₂.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt j₁.isLt,
        Nat.add_zero, Nat.mul_add_div hn0, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero] at hdiv
      exact hdiv
    have hj : j₁.val = j₂.val := by rw [hi] at hEq; omega
    exact congrArg Sum.inl (Prod.ext (Fin.ext hi) (Fin.ext hj))
  · dsimp only [redVertIdx] at hEq
    have := hlt1 i₁ j₁; omega
  · dsimp only [redVertIdx] at hEq
    have := hlt1 i₁ j₁; omega
  · dsimp only [redVertIdx] at hEq
    have := hlt1 i₂ j₂; omega
  · dsimp only [redVertIdx] at hEq
    exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · dsimp only [redVertIdx] at hEq; omega
  · dsimp only [redVertIdx] at hEq
    have := hlt1 i₂ j₂; omega
  · dsimp only [redVertIdx] at hEq; omega
  · dsimp only [redVertIdx] at hEq
    have hnm1 : 0 < n - 1 := by omega
    have hEq' : i₁.val * (n - 1) + r₁.val = i₂.val * (n - 1) + r₂.val := by omega
    have hi : i₁.val = i₂.val := by
      have hdiv := congrArg (· / (n - 1)) hEq'
      rw [mul_comm i₁.val (n - 1), mul_comm i₂.val (n - 1), Nat.mul_add_div hnm1,
        Nat.div_eq_of_lt r₁.isLt, Nat.add_zero, Nat.mul_add_div hnm1, Nat.div_eq_of_lt r₂.isLt,
        Nat.add_zero] at hdiv
      exact hdiv
    have hr : r₁.val = r₂.val := by rw [hi] at hEq'; omega
    exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext hi) (Fin.ext hr))

private lemma getElem?_flatMap_range {α : Type*} (k m : ℕ) (f : ℕ → ℕ → α)
    {i j : ℕ} (hi : i < k) (hj : j < m) :
    ((List.range k).flatMap fun a => (List.range m).map (f a))[i * m + j]? = some (f i j) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_l : ((List.range k).flatMap fun a => (List.range m).map (f a)).length = k * m := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    by_cases hik : i < k
    · have hlt' : i * m + j <
          ((List.range k).flatMap fun a => (List.range m).map (f a)).length := by
        rw [hlen_l]
        have : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m hik
        nlinarith
      rw [List.getElem?_append_left hlt']
      exact ih hik
    · have hi_eq : i = k := by omega
      subst hi_eq
      rw [List.getElem?_append_right (by rw [hlen_l]; omega)]
      simp only [hlen_l, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj,
        Option.map_some]

private lemma getElem_flatMap_range {α : Type*} (k m : ℕ) (f : ℕ → ℕ → α)
    {i j : ℕ} (hi : i < k) (hj : j < m)
    (hlt : i * m + j < ((List.range k).flatMap fun a => (List.range m).map (f a)).length) :
    ((List.range k).flatMap fun a => (List.range m).map (f a))[i * m + j] = f i j := by
  have h := getElem?_flatMap_range k m f hi hj
  rw [List.getElem?_eq_getElem hlt] at h
  exact Option.some.inj h

/-- Tag corresponding to each `ReductionVert k n`. -/
private def redVertTag {k n : ℕ} : ReductionVert k n → ℕ × (ℕ × ℕ)
  | .inl (i, j) => (0, (i.val, j.val))
  | .inr (.inl a) => (1, (a.val, 0))
  | .inr (.inr (i, r)) => (2, (i.val, r.val))

private lemma getElem_redVertList {k n : ℕ} (hn : 1 ≤ n) (v : ReductionVert k n) :
    (redVertList k n)[redVertIdx v]'(redVertIdx_lt hn v) = redVertTag v := by
  have hlen0 : ((List.range k).flatMap fun i =>
      (List.range n).map fun j => (0, (i, j))).length = k * n := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlen1 : ((List.range (k + 2)).map fun i => (1, (i, 0))).length = k + 2 := by simp
  rcases v with ⟨i, j⟩ | a | ⟨i, r⟩
  · have hlt0 : i.val * n + j.val < ((List.range k).flatMap fun a =>
        (List.range n).map fun b => (0, (a, b))).length := by
      rw [hlen0]
      have : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.isLt
      nlinarith [j.isLt]
    simp only [redVertList, redVertIdx, redVertTag]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left hlt0]
    exact getElem_flatMap_range k n (fun a b => (0, (a, b))) i.isLt j.isLt hlt0
  · simp only [redVertList, redVertIdx, redVertTag]
    rw [List.getElem_append_left (by simp only [List.length_append, hlen0, hlen1]; omega),
      List.getElem_append_right (by rw [hlen0]; omega)]
    simp only [hlen0, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
  · simp only [redVertList, redVertIdx, redVertTag]
    have hge : ((List.range k).flatMap fun a => (List.range n).map fun b => (0, (a, b))).length +
        ((List.range (k + 2)).map fun a => (1, (a, 0))).length ≤
        k * n + (k + 2) + i.val * (n - 1) + r.val := by
      rw [hlen0, hlen1]; omega
    rw [List.getElem_append_right (by simpa only [List.length_append] using hge)]
    have hidx : k * n + (k + 2) + i.val * (n - 1) + r.val -
        (((List.range k).flatMap fun a => (List.range n).map fun b => (0, (a, b))).length +
          ((List.range (k + 2)).map fun a => (1, (a, 0))).length) =
        i.val * (n - 1) + r.val := by
      rw [hlen0, hlen1]; omega
    have hlt2 : i.val * (n - 1) + r.val < ((List.range k).flatMap fun a =>
        (List.range (n - 1)).map fun b => (2, (a, b))).length := by
      simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have : (i.val + 1) * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right (n - 1) i.isLt
      nlinarith [r.isLt]
    simp only [List.length_append, hidx]
    exact getElem_flatMap_range k (n - 1) (fun a b => (2, (a, b))) i.isLt r.isLt hlt2

/-- The `k`-partite graph built from `G₀` on `Fin k × Fin n` (`n = G₀.distinctVertices.length`)
by connecting `(i, a)` and `(j, b)` whenever `i ≠ j` and the `a`-th and `b`-th distinct vertices
of `G₀` are adjacent. -/
private def coloredCliqueGraph (G₀ : Graph) (k : ℕ) :
    SimpleGraph (Fin k × Fin G₀.distinctVertices.length) where
  Adj p q := p.1 ≠ q.1 ∧
    G₀.toSimpleGraph.Adj (G₀.distinctVertices.getD p.2.val 0) (G₀.distinctVertices.getD q.2.val 0)
  symm := ⟨fun _ _ ⟨hne, hadj⟩ => ⟨hne.symm, G₀.toSimpleGraph.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `Clique → k-Colored Clique` correctness: `G₀` has a `k`-clique iff `coloredCliqueGraph G₀ k`
has a `k`-clique. -/
private lemma mem_Clique_iff_coloredCliqueGraph (G₀ : Graph) (k : ℕ) :
    (⟨G₀, k⟩ : CliqueInstance) ∈ Clique ↔
      ∃ S : Finset (Fin k × Fin G₀.distinctVertices.length),
        (coloredCliqueGraph G₀ k).IsNClique k S := by
  classical
  rw [mem_Clique_iff_mk]
  let vs := G₀.distinctVertices
  constructor
  · rintro ⟨S, hSmem, hScl⟩
    have hidx : ∀ v ∈ S, ∃ j : Fin vs.length, vs.getD j.val 0 = v := by
      intro v hv
      have hmv : v ∈ vs := G₀.mem_distinctVertices.mpr (hSmem v hv)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmv
      exact ⟨⟨j, hj⟩, by simp [List.getD, hj]⟩
    let eqv : Fin k ≃ S :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScl.card_eq])).symm
    let emb : Fin k → Fin k × Fin vs.length := fun i => (i, (hidx (eqv i).1 (eqv i).2).choose)
    have hemb_inj : Function.Injective emb := fun i₁ i₂ h => congrArg Prod.fst h
    refine ⟨Finset.univ.image emb, ?_, by rw [Finset.card_image_of_injective _ hemb_inj,
      Finset.card_fin]⟩
    intro p hp q hq hpq
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hq
    have hi : i₁ ≠ i₂ := fun h => hpq (congrArg emb h)
    have hvne : (eqv i₁).1 ≠ (eqv i₂).1 := fun h => hi (eqv.injective (Subtype.ext h))
    refine ⟨hi, ?_⟩
    rw [(hidx (eqv i₁).1 (eqv i₁).2).choose_spec, (hidx (eqv i₂).1 (eqv i₂).2).choose_spec]
    exact hScl.isClique (eqv i₁).2 (eqv i₂).2 hvne
  · rintro ⟨S, hScl⟩
    let proj : Fin k × Fin vs.length → ℕ := fun p => vs.getD p.2.val 0
    have hproj_inj : Set.InjOn proj (S : Set (Fin k × Fin vs.length)) := by
      intro p hp q hq hpq
      by_contra hne
      have hadj : G₀.toSimpleGraph.Adj (proj p) (proj q) := (hScl.isClique hp hq hne).2
      rw [hpq] at hadj
      exact G₀.toSimpleGraph.loopless.irrefl (proj q) hadj
    refine ⟨S.image proj, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hv
      have hget : proj p = vs[p.2.val]'p.2.isLt := by
        simp [proj, List.getD]
      rw [hget]
      exact G₀.mem_distinctVertices.mp (List.getElem_mem p.2.isLt)
    · intro u hu v hv huv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      have hpq : p ≠ q := fun h => huv (congrArg proj h)
      exact (hScl.isClique hp hq hpq).2
    · rw [Finset.card_image_of_injOn hproj_inj, hScl.card_eq]

/-- Graph isomorphism between `reductionGraph (coloredCliqueGraph G₀ k)` and the concrete
`Graph.ofAdj` graph in `cliqueToHalfDualCC`. -/
private noncomputable def reductionGraphIso (G₀ : Graph) {k : ℕ}
    (hn : 1 ≤ G₀.distinctVertices.length) :
    reductionGraph (coloredCliqueGraph G₀ k) ≃g
      (Graph.ofAdj (redVertList k G₀.distinctVertices.length)
        (redAdjBool G₀.distinctVertices G₀)).induced := by
  let n := G₀.distinctVertices.length
  let G_red := Graph.ofAdj (redVertList k n) (redAdjBool G₀.distinctVertices G₀)
  have hlen : (redVertList k n).length = 2 * k * n + 2 := length_redVertList hn
  have hcard1 : Fintype.card (ReductionVert k n) = 2 * k * n + 2 := card_reductionVert hn
  have hcard2 : Fintype.card {v // v ∈ G_red.vertices} = 2 * k * n + 2 := by
    rw [Graph.card_vertexSubtype]
    have hv : G_red.vertices = List.range (redVertList k n).length := rfl
    rw [hv, List.toFinset_card_of_nodup List.nodup_range, List.length_range, hlen]
  let f : ReductionVert k n → {v // v ∈ G_red.vertices} :=
    fun v => ⟨redVertIdx v, List.mem_range.mpr (redVertIdx_lt hn v)⟩
  have hf_inj : Function.Injective f := fun x y h =>
    redVertIdx_injective hn (congrArg Subtype.val h)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard1.trans hcard2.symm⟩
  refine
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := ?_ }
  intro x y
  change G_red.induced.Adj (f x) (f y) ↔ (reductionGraph (coloredCliqueGraph G₀ k)).Adj x y
  rw [Graph.induced_adj, Graph.ofAdj_adj]
  have hxlt : (f x).val < (redVertList k n).length := redVertIdx_lt hn x
  have hylt : (f y).val < (redVertList k n).length := redVertIdx_lt hn y
  have hxget : (redVertList k n)[(f x).val]'hxlt = redVertTag x := getElem_redVertList hn x
  have hyget : (redVertList k n)[(f y).val]'hylt = redVertTag y := getElem_redVertList hn y
  have hiff : ((f x).val ≠ (f y).val ∧
      ∃ (hi : (f x).val < (redVertList k n).length) (hj : (f y).val < (redVertList k n).length),
        (redAdjBool G₀.distinctVertices G₀ (redVertList k n)[(f x).val]
          (redVertList k n)[(f y).val] ||
        redAdjBool G₀.distinctVertices G₀ (redVertList k n)[(f y).val]
          (redVertList k n)[(f x).val]) = true) ↔
      (x ≠ y ∧
        (redAdjBool G₀.distinctVertices G₀ (redVertTag x) (redVertTag y) ||
        redAdjBool G₀.distinctVertices G₀ (redVertTag y) (redVertTag x)) = true) := by
    constructor
    · rintro ⟨hne, _, _, hadj⟩
      rw [hxget, hyget] at hadj
      exact ⟨fun h => hne (congrArg (fun z => (f z).val) h), hadj⟩
    · rintro ⟨hne, hadj⟩
      refine ⟨fun h => hne (hf_inj (Subtype.ext h)), hxlt, hylt, ?_⟩
      rwa [hxget, hyget]
  rw [hiff]
  rcases x with ⟨i₁, j₁⟩ | a₁ | ⟨i₁, r₁⟩ <;> rcases y with ⟨i₂, j₂⟩ | a₂ | ⟨i₂, r₂⟩
  · simp only [redVertTag, redAdjBool, and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      Graph.adjBool_eq_true_iff, reductionGraph, reductionAdj, coloredCliqueGraph]
    constructor
    · rintro ⟨-, ⟨hi, hadj⟩ | ⟨hi, hadj⟩⟩
      · exact ⟨fun h => of_decide_eq_true hi (congrArg Fin.val h), hadj⟩
      · exact ⟨fun h => of_decide_eq_true hi (congrArg Fin.val h.symm),
          G₀.toSimpleGraph.adj_symm hadj⟩
    · rintro ⟨hi, hadj⟩
      exact ⟨fun h => hi (congrArg Prod.fst (Sum.inl.inj h)),
        Or.inl ⟨decide_eq_true fun h => hi (Fin.ext h), hadj⟩⟩
  · simp only [redVertTag, redAdjBool, reductionGraph, reductionAdj, and_false, false_and,
      ↓reduceIte, and_self, Bool.or_self, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact decide_eq_true_iff
  · simp only [redVertTag, redAdjBool, reductionGraph, reductionAdj, OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, and_false, false_and, ↓reduceIte, and_self,
      Bool.or_self, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · intro h
      obtain ⟨hi, hj⟩ := of_decide_eq_true h
      exact ⟨Fin.ext hi, hj⟩
    · rintro ⟨hi, hj⟩
      exact decide_eq_true ⟨congrArg Fin.val hi, hj⟩
  · simp only [redVertTag, redAdjBool, reductionGraph, reductionAdj, and_false, false_and,
      ↓reduceIte, and_self, Bool.or_self, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact decide_eq_true_iff
  · simp only [redVertTag, redAdjBool, reductionGraph, reductionAdj, Nat.one_ne_zero, and_self,
      ↓reduceIte, Bool.or_eq_true]
    constructor
    · rintro ⟨hne, _⟩ hab
      exact hne (congrArg (Sum.inr ∘ Sum.inl) hab)
    · intro hne
      exact ⟨fun h => hne (Sum.inl.inj (Sum.inr.inj h)),
        Or.inl (decide_eq_true fun h => hne (Fin.ext h))⟩
  · simp [redVertTag, redAdjBool, reductionGraph, reductionAdj]
  · simp only [redVertTag, redAdjBool, reductionGraph, reductionAdj, OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, and_false, false_and, ↓reduceIte, and_self,
      Bool.or_self, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · intro h
      obtain ⟨hi, hj⟩ := of_decide_eq_true h
      exact ⟨Fin.ext hi, hj⟩
    · rintro ⟨hi, hj⟩
      exact decide_eq_true ⟨congrArg Fin.val hi, hj⟩
  · simp [redVertTag, redAdjBool, reductionGraph, reductionAdj]
  · simp [redVertTag, redAdjBool, reductionGraph, reductionAdj]

/-- Correctness of `cliqueToHalfDualCC`:
`x ∈ Clique ↔ cliqueToHalfDualCC x ∈ HalfDualCliqueCover`. -/
theorem cliqueToHalfDualCC_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToHalfDualCC x ∈ HalfDualCliqueCover := by
  rcases x with ⟨G₀, m⟩
  dsimp only [cliqueToHalfDualCC]
  split_ifs with hm0 hmn
  · subst hm0
    refine ⟨fun _ => yesHalfDualCC_mem, fun _ => ?_⟩
    rw [mem_Clique_iff_mk]
    exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  · refine ⟨fun hmem => False.elim ?_, fun h => absurd h noHalfDualCC_not_mem⟩
    rw [mem_Clique_iff_mk] at hmem
    obtain ⟨S, hSmem, hScl⟩ := hmem
    have hsub : S ⊆ G₀.vertices.toFinset := fun v hv => List.mem_toFinset.mpr (hSmem v hv)
    have hle : S.card ≤ G₀.distinctVertices.length := by
      rw [G₀.length_distinctVertices]
      exact Finset.card_le_card hsub
    rw [hScl.card_eq] at hle
    omega
  · set n := G₀.distinctVertices.length
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    have hmin : min n m = m := Nat.min_eq_right (by omega)
    rw [hmin]
    let e := reductionGraphIso G₀ (k := m) hn1
    let G_red := Graph.ofAdj (redVertList m n) (redAdjBool G₀.distinctVertices G₀)
    have hdv_len : G_red.distinctVertices.length = 2 * m * n + 2 := by
      rw [Graph.length_distinctVertices]
      have hv : G_red.vertices = List.range (redVertList m n).length := rfl
      rw [hv, List.toFinset_card_of_nodup List.nodup_range, List.length_range,
        length_redVertList hn1]
    have htarget : G_red.distinctVertices.length / 2 - (m - 1) = m * (n - 1) + 2 := by
      rw [hdv_len]
      have hmn' := mul_sub_one_add_self m n hn1
      have h2mn : 2 * m * n = 2 * (m * n) := by ring
      omega
    have hpm : HasPerfectMatching G_red := by
      obtain ⟨M, hM⟩ := reductionGraph_hasPerfectMatching hn1 (coloredCliqueGraph G₀ m)
      let M' : G_red.induced.Subgraph :=
        { verts := Set.univ
          Adj := fun u v => M.Adj (e.symm u) (e.symm v)
          adj_sub := fun huv => by
            have := e.map_rel_iff.mpr (M.adj_sub huv)
            simpa only [RelIso.apply_symm_apply] using this
          edge_vert := fun _ => Set.mem_univ _
          symm := ⟨fun _ _ huv => M.adj_symm huv⟩ }
      refine ⟨M', ?_, fun _ => Set.mem_univ _⟩
      intro u _
      obtain ⟨w, hw, huniq⟩ := hM.1 (hM.2 (e.symm u))
      refine ⟨e w, by simpa only [M', RelIso.symm_apply_apply] using hw, fun v hv => ?_⟩
      have hvw : e.symm v = w := huniq (e.symm v) hv
      exact (e.apply_symm_apply v).symm.trans (congrArg e hvw)
    rw [mem_Clique_iff_coloredCliqueGraph G₀ m,
      claim_reduction hm1 hn1 (fun i j₁ j₂ (h : (coloredCliqueGraph G₀ m).Adj (i, j₁) (i, j₂)) =>
        h.1 rfl)]
    simp only [HalfDualCliqueCover, Set.mem_ofPred_eq]
    change IsCliqueCoverable (reductionGraph (coloredCliqueGraph G₀ m)) (m * (n - 1) + 2) ↔
      HasPerfectMatching G_red ∧
        IsCliqueCoverable G_red.induced (G_red.distinctVertices.length / 2 - (m - 1))
    rw [htarget, isCliqueCoverable_congr e]
    exact ⟨fun hc => ⟨hpm, hc⟩, fun h => h.2⟩

/-- Encoding of tagged reduction vertices `(tag, (i, j))` in unary (all coordinates are bounded by
`n + 1`). -/
private abbrev encTag : ℕ × (ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Polynomial-time computability of `redVertList`. -/
private theorem computableInPolyTime_redVertList :
    ComputableInPolyTime (fun p : ℕ × ℕ => redVertList p.1 p.2)
      (encPair encUnary encUnary) (encList encTag) := by
  unfold redVertList
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        (List.range p.2).map fun j => (0, (i, j)))
      (encPair encUnary encUnary) (encList encTag) := by
    have hinner : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (List.range q.1.2).map fun j => (0, (q.2, j)))
        (encPair (encPair encUnary encUnary) encUnary) (encList encTag) := by
      fun_prop
    exact ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encTag)
      (by fun_prop) hinner
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (p.1 + 2)).map fun i => (1, (i, 0)))
      (encPair encUnary encUnary) (encList encTag) := by
    fun_prop
  have h3 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        (List.range (p.2 - 1)).map fun j => (2, (i, j)))
      (encPair encUnary encUnary) (encList encTag) := by
    have hinner : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (List.range (q.1.2 - 1)).map fun j => (2, (q.2, j)))
        (encPair (encPair encUnary encUnary) encUnary) (encList encTag) := by
      fun_prop
    exact ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encTag)
      (by fun_prop) hinner
  have h12 : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range p.1).flatMap fun i => (List.range p.2).map fun j => (0, (i, j))) ++
        ((List.range (p.1 + 2)).map fun i => (1, (i, 0))))
      (encPair encUnary encUnary) (encList encTag) :=
    (ComputableInPolyTime.listAppend encTag).comp (h1.prod h2)
  exact (ComputableInPolyTime.listAppend encTag).comp (h12.prod h3)

/-- Polynomial-time computability of `redAdjBool`. -/
private theorem computableInPolyTime_redAdjBool :
    ComputableInPolyTime
      (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        redAdjBool q.1.graph.distinctVertices q.1.graph q.2.1 q.2.2)
      (encPair encCliqueInstance (encPair encTag encTag))
      encBool := by
  let encQ := encPair encCliqueInstance (encPair encTag encTag)
  change ComputableInPolyTime
      (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        redAdjBool q.1.graph.distinctVertices q.1.graph q.2.1 q.2.2) encQ encBool
  have hG : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.1.graph) encQ encGraph := by fun_prop
  have hvs : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.1.graph.distinctVertices) encQ (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have ha1 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.2.1.1) encQ encUnary := by fun_prop
  have ha21 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.2.1.2.1) encQ encUnary := by fun_prop
  have ha22 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.2.1.2.2) encQ encUnary := by fun_prop
  have hb1 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.2.2.1) encQ encUnary := by fun_prop
  have hb21 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.2.2.2.1) encQ encUnary := by fun_prop
  have hb22 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      q.2.2.2.2) encQ encUnary := by fun_prop
  have ha_get : ComputableInPolyTime
      (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        q.1.graph.distinctVertices.getD q.2.1.2.2 0) encQ encNat := by fun_prop
  have hb_get : ComputableInPolyTime
      (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        q.1.graph.distinctVertices.getD q.2.2.2.2 0) encQ encNat := by fun_prop
  have hadj : ComputableInPolyTime
      (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        q.1.graph.adjBool (q.1.graph.distinctVertices.getD q.2.1.2.2 0)
          (q.1.graph.distinctVertices.getD q.2.2.2.2 0)) encQ encBool :=
    Graph.computableInPolyTime_adjBool_comp hG ha_get hb_get
  have h00 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.1 = 0 ∧ q.2.2.1 = 0)) encQ encBool := by fun_prop
  have h11 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.1 = 1 ∧ q.2.2.1 = 1)) encQ encBool := by fun_prop
  have h10 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.1 = 1 ∧ q.2.2.1 = 0)) encQ encBool := by fun_prop
  have h01 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.1 = 0 ∧ q.2.2.1 = 1)) encQ encBool := by fun_prop
  have h20 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.1 = 2 ∧ q.2.2.1 = 0)) encQ encBool := by fun_prop
  have h02 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.1 = 0 ∧ q.2.2.1 = 2)) encQ encBool := by fun_prop
  have hb00 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.2.1 ≠ q.2.2.2.1) &&
        q.1.graph.adjBool (q.1.graph.distinctVertices.getD q.2.1.2.2 0)
          (q.1.graph.distinctVertices.getD q.2.2.2.2 0)) encQ encBool :=
    ComputableInPolyTime.bool_and' (by fun_prop) hadj
  have hb11 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.2.1 ≠ q.2.2.2.1)) encQ encBool := by fun_prop
  have hb10 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.2.1 = q.2.2.2.1 ∧ q.2.2.2.2 = 0)) encQ encBool := by fun_prop
  have hb01 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.2.2.1 = q.2.1.2.1 ∧ q.2.1.2.2 = 0)) encQ encBool := by fun_prop
  have hb20 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.1.2.1 = q.2.2.2.1 ∧
        (q.2.2.2.2 = q.2.1.2.2 ∨ q.2.2.2.2 = q.2.1.2.2 + 1))) encQ encBool := by fun_prop
  have hb02 : ComputableInPolyTime (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
      decide (q.2.2.2.1 = q.2.1.2.1 ∧
        (q.2.1.2.2 = q.2.2.2.2 ∨ q.2.1.2.2 = q.2.2.2.2 + 1))) encQ encBool := by fun_prop
  have hite := h00.ite hb00 (h11.ite hb11 (h10.ite hb10
    (h01.ite hb01 (h20.ite hb20 (h02.ite hb02 (ComputableInPolyTime.const false))))))
  have hfun :
      (fun x : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        if decide (x.2.1.1 = 0 ∧ x.2.2.1 = 0) = true then
          decide (x.2.1.2.1 ≠ x.2.2.2.1) &&
            x.1.graph.adjBool (x.1.graph.distinctVertices.getD x.2.1.2.2 0)
              (x.1.graph.distinctVertices.getD x.2.2.2.2 0)
        else if decide (x.2.1.1 = 1 ∧ x.2.2.1 = 1) = true then
          decide (x.2.1.2.1 ≠ x.2.2.2.1)
        else if decide (x.2.1.1 = 1 ∧ x.2.2.1 = 0) = true then
          decide (x.2.1.2.1 = x.2.2.2.1 ∧ x.2.2.2.2 = 0)
        else if decide (x.2.1.1 = 0 ∧ x.2.2.1 = 1) = true then
          decide (x.2.2.2.1 = x.2.1.2.1 ∧ x.2.1.2.2 = 0)
        else if decide (x.2.1.1 = 2 ∧ x.2.2.1 = 0) = true then
          decide (x.2.1.2.1 = x.2.2.2.1 ∧
            (x.2.2.2.2 = x.2.1.2.2 ∨ x.2.2.2.2 = x.2.1.2.2 + 1))
        else if decide (x.2.1.1 = 0 ∧ x.2.2.1 = 2) = true then
          decide (x.2.2.2.1 = x.2.1.2.1 ∧
            (x.2.1.2.2 = x.2.2.2.2 ∨ x.2.1.2.2 = x.2.2.2.2 + 1))
        else false) =
      (fun q : CliqueInstance × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        redAdjBool q.1.graph.distinctVertices q.1.graph q.2.1 q.2.2) := by
    funext q
    simp only [redAdjBool, decide_eq_true_iff]
  rwa [hfun] at hite

private def cliqueToHalfDualCCMain (x : CliqueInstance) : DualParamInstance :=
  let vs₀ := x.graph.distinctVertices
  let n := vs₀.length
  let k := min n x.m
  ⟨Graph.ofAdj (redVertList k n) (redAdjBool vs₀ x.graph), k - 1⟩

private theorem computableInPolyTime_min_unary_bin :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  have h := ComputableInPolyTime.binary_min_unary
  have heq : (fun p : ℕ × ℕ => @Min.min ℕ _ p.1 p.2) = (fun p : ℕ × ℕ => min p.1 p.2) := by
    funext ⟨a, b⟩
    simp only [min_def]
  rwa [heq] at h

private def redVertsOf (x : CliqueInstance) : List (ℕ × (ℕ × ℕ)) :=
  redVertList (min x.graph.distinctVertices.length x.m) x.graph.distinctVertices.length

private theorem polyTime_clique_n :
    ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by
  have hG : ComputableInPolyTime (fun x : CliqueInstance => x.graph)
      encCliqueInstance encGraph := by fun_prop
  exact (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hG)

private theorem polyTime_clique_k :
    ComputableInPolyTime (fun x : CliqueInstance => min x.graph.distinctVertices.length x.m)
      encCliqueInstance encUnary := by
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m)
      encCliqueInstance encNat := by fun_prop
  exact ComputableInPolyTime.comp' computableInPolyTime_min_unary_bin (polyTime_clique_n.prod hm)

private theorem computableInPolyTime_redVerts :
    ComputableInPolyTime redVertsOf encCliqueInstance (encList encTag) := by
  have hcomp := ComputableInPolyTime.comp' computableInPolyTime_redVertList
    (polyTime_clique_k.prod polyTime_clique_n)
  have heq :
      (fun x : CliqueInstance =>
        redVertList (min x.graph.distinctVertices.length x.m) x.graph.distinctVertices.length) =
      redVertsOf := funext fun _ => rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_redGraph :
    ComputableInPolyTime
      (fun x : CliqueInstance =>
        Graph.ofAdj (redVertsOf x) (fun a b => redAdjBool x.graph.distinctVertices x.graph a b))
      encCliqueInstance encGraph :=
  Graph.computableInPolyTime_ofAdj (encV := encTag)
    (vs := redVertsOf)
    (adj := fun x a b => redAdjBool x.graph.distinctVertices x.graph a b)
    computableInPolyTime_redVerts computableInPolyTime_redAdjBool

private theorem computableInPolyTime_cliqueToHalfDualCCMain :
    ComputableInPolyTime cliqueToHalfDualCCMain encCliqueInstance encDualParam := by
  have hparam : ComputableInPolyTime
      (fun x : CliqueInstance => min x.graph.distinctVertices.length x.m - 1)
      encCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_sub' polyTime_clique_k (ComputableInPolyTime.const 1))
  have hmk : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (⟨Graph.ofAdj (redVertsOf x) (fun a b => redAdjBool x.graph.distinctVertices x.graph a b),
          min x.graph.distinctVertices.length x.m - 1⟩ : DualParamInstance))
      encCliqueInstance encDualParam :=
    encDualParam_mk_polyTime computableInPolyTime_redGraph hparam
  have hfun :
      (fun x : CliqueInstance =>
        (⟨Graph.ofAdj (redVertsOf x) (fun a b => redAdjBool x.graph.distinctVertices x.graph a b),
          min x.graph.distinctVertices.length x.m - 1⟩ : DualParamInstance)) =
      cliqueToHalfDualCCMain := by
    funext x
    rfl
  rwa [hfun] at hmk

/-- `cliqueToHalfDualCC` is polynomial-time computable. -/
theorem computableInPolyTime_cliqueToHalfDualCC :
    ComputableInPolyTime cliqueToHalfDualCC encCliqueInstance encDualParam := by
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m)
      encCliqueInstance encNat := by fun_prop
  have hcond1 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m < 1))
      encCliqueInstance encBool :=
    ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 1)
  have hn_bin : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encNat := ComputableInPolyTime.unary_to_binary.comp polyTime_clique_n
  have hcond2 : ComputableInPolyTime
      (fun x : CliqueInstance => decide (x.graph.distinctVertices.length < x.m))
      encCliqueInstance encBool :=
    ComputableInPolyTime.binary_lt' hn_bin hm
  have hinner : ComputableInPolyTime
      (fun x : CliqueInstance =>
        if decide (x.graph.distinctVertices.length < x.m) then noHalfDualCC
        else cliqueToHalfDualCCMain x)
      encCliqueInstance encDualParam :=
    ComputableInPolyTime.ite' hcond2 (ComputableInPolyTime.const noHalfDualCC)
      computableInPolyTime_cliqueToHalfDualCCMain
  have hfull : ComputableInPolyTime
      (fun x : CliqueInstance =>
        if decide (x.m < 1) then yesHalfDualCC
        else if decide (x.graph.distinctVertices.length < x.m) then noHalfDualCC
        else cliqueToHalfDualCCMain x)
      encCliqueInstance encDualParam :=
    ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const yesHalfDualCC) hinner
  have hfun :
      (fun x : CliqueInstance =>
        if decide (x.m < 1) then yesHalfDualCC
        else if decide (x.graph.distinctVertices.length < x.m) then noHalfDualCC
        else cliqueToHalfDualCCMain x) = cliqueToHalfDualCC := by
    funext x
    simp only [cliqueToHalfDualCC, cliqueToHalfDualCCMain, decide_eq_true_iff, Nat.lt_one_iff]
  rwa [hfun] at hfull

/-- `Clique` FPT-reduces to `HalfDualCliqueCover` (`main.tex:893-970`). -/
theorem fptReducible_Clique_HalfDualCliqueCover :
    FPTReducible encCliqueInstance encDualParam (·.m) DualParamInstance.param
      Clique HalfDualCliqueCover := by
  refine FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToHalfDualCC
    (h := fun k => k + 1) ?_ cliqueToHalfDualCC_mem_iff
  intro x
  dsimp only [cliqueToHalfDualCC]
  split_ifs
  · dsimp only [yesHalfDualCC]; omega
  · dsimp only [noHalfDualCC]; omega
  · dsimp only; omega

/-- `HalfDualCliqueCover` FPT-reduces to `HalfDualColoring` via graph complementation
(`obs:clique-cover`, `main.tex:892-893`). -/
theorem fptReducible_HalfDualCliqueCover_HalfDualColoring :
    FPTReducible encDualParam encDualParam DualParamInstance.param DualParamInstance.param
      HalfDualCliqueCover HalfDualColoring := by
  refine FPTReducible.of_computableInPolyTime (f := fun x => ⟨x.graph.compl, x.param⟩) ?_
    (h := id) (fun _ => le_rfl) mem_HalfDualCliqueCover_iff_compl_mem_HalfDualColoring
  have h1 : ComputableInPolyTime (fun x : DualParamInstance => x.graph)
      encDualParam encGraph := by fun_prop
  have h2 : ComputableInPolyTime (fun x : DualParamInstance => x.param)
      encDualParam encNat := by fun_prop
  exact encDualParam_mk_polyTime (Graph.computableInPolyTime_compl.comp h1) h2

/-- `(n/2 - k)`-Clique Cover on graphs containing a perfect matching is `W[1]`-hard
(`main.tex:893`). -/
theorem halfDualCliqueCover_wHard :
    WHard 1 encDualParam DualParamInstance.param HalfDualCliqueCover :=
  Clique_wHard.trans fptReducible_Clique_HalfDualCliqueCover

/-- **Theorem (`thm:hardness`, `main.tex:269-273`, `main.tex:890-971`)**:
the `(n/2 - k)`-Coloring problem is `W[1]`-hard in the parameter `k` on graphs with `n` vertices
whose complement has a perfect matching. -/
theorem halfDualColoring_wHard :
    WHard 1 encDualParam DualParamInstance.param HalfDualColoring :=
  halfDualCliqueCover_wHard.trans fptReducible_HalfDualCliqueCover_HalfDualColoring

end ComplexityHardness

end Papers.arxiv_2509_12347
