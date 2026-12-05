module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Impl
public import Papers.arxiv_2509_05157.ContractAlgorithm
public import Papers.arxiv_2509_05157.DynamicForests
public import Papers.arxiv_2509_05157.DynamicSampling
public import Papers.arxiv_2509_05157.KForestAlgorithm
public import Papers.arxiv_2509_05157.VotingSparsifier
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 4.3–4.4: Constructing and Dynamically Maintaining NMC Sparsifiers

This module formalizes Sections 4.3 and 4.4 of `main.tex`
(lines 102–112 and 516–568):

* **AVL-tree `O(log n)` membership realizer** (`avlMembershipImpl`, `avlBuild_correct`): realizes
  `membershipSpec n E_check` in worst-case `4 * Nat.log 2 n + 4` internal node visits using
  `Cslib.DataStructure.AVLTree.impl` over canonical integer edge codes `edgeCode n`.
* **Theorem `theorem:constructing-sparsifier`** (`theorem_constructing_sparsifier` and
  `theorem_constructing_sparsifier_amortized`, `main.tex:522–547`): combines Appendix A's dynamic
  2-out sampler, Algorithm 1's voting sparsifier (`theorem_contractedgraph`), `q = Θ_c(log n)`
  calls to Algorithm 2 (`proposition_kforests`), AVL tree construction, and explicit contraction
  (`proposition_contract`) to build an NMC sparsifier of `O(n / δ)` vertices and `O(n)` edges
  w.h.p. (`≥ 1 - 1 / n ^ c`) in `Õ(n * (U_SF + U_CS))` time while restoring DSF and DCS to `G`.
* **Theorem `theorem:main`** (`theorem_main`, `main.tex:102–112, 554–558`): fully dynamic
  simple-graph data structure (`dynamicGraphSpec`, `dynNMCModule`) maintaining DSF, DCS, and
  `DynamicAdjSampler` with zero cached query randomness (preserving adaptive-adversary guarantees)
  across all three regimes of `lemma_dyn_forest_datastructures`.
* **Corollary `corollary:ccNMC`** (`corollary_ccNMC`, `main.tex:562–567`): applying the NMC
  sparsifier construction individually to any connected component `C` of `G` (`n_C = |C|`) yields
  the same bounds with `n` replaced by `n_C`.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut Cslib.Probability Cslib.DataStructure

/-! ### AVL-tree `O(log n)` membership realizer (`main.tex:539–542`) -/

section AVLMembership

/-- Canonical injective encoding of undirected edges `Sym2 (Fin n)` into `ℕ`. -/
def edgeCode (n : ℕ) (e : Sym2 (Fin n)) : ℕ :=
  (edgeEndpoints e).1.val * n + (edgeEndpoints e).2.val

/-- `edgeCode n` is injective on `Sym2 (Fin n)`. -/
theorem edgeCode_injective (n : ℕ) : Function.Injective (edgeCode n) := by
  intro e₁ e₂ h
  unfold edgeCode at h
  have h1lt : (edgeEndpoints e₁).2.val < n := (edgeEndpoints e₁).2.isLt
  have h2lt : (edgeEndpoints e₂).2.val < n := (edgeEndpoints e₂).2.isLt
  have hdiv : (edgeEndpoints e₁).1.val = (edgeEndpoints e₂).1.val := by
    have hd1 : ((edgeEndpoints e₁).1.val * n + (edgeEndpoints e₁).2.val) / n =
        (edgeEndpoints e₁).1.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1lt, add_zero]
    have hd2 : ((edgeEndpoints e₂).1.val * n + (edgeEndpoints e₂).2.val) / n =
        (edgeEndpoints e₂).1.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2lt, add_zero]
    rw [← hd1, h, hd2]
  have hmod : (edgeEndpoints e₁).2.val = (edgeEndpoints e₂).2.val := by
    have hm1 : ((edgeEndpoints e₁).1.val * n + (edgeEndpoints e₁).2.val) % n =
        (edgeEndpoints e₁).2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
    have hm2 : ((edgeEndpoints e₂).1.val * n + (edgeEndpoints e₂).2.val) % n =
        (edgeEndpoints e₂).2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2lt]
    rw [← hm1, h, hm2]
  have hp1 : (edgeEndpoints e₁).1 = (edgeEndpoints e₂).1 := Fin.ext hdiv
  have hp2 : (edgeEndpoints e₁).2 = (edgeEndpoints e₂).2 := Fin.ext hmod
  rw [← edgeEndpoints_mk e₁, ← edgeEndpoints_mk e₂, hp1, hp2]

/-- Every set of encoded edges on `Fin n` has AVL per-operation visit bound `≤ 4 * log₂ n + 4`. -/
theorem avlCharge_le_four_log {n : ℕ} {s : Finset ℕ} (hcard : s.card ≤ n * n) :
    2 * Nat.log 2 (s.card + 1) ≤ 4 * Nat.log 2 n + 4 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : s.card = 0 := by omega
    rw [h0]; simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hsq : n * n < 2 ^ (2 * Nat.log 2 n + 2) := by
      have hmul : n * n < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) :=
        Nat.mul_lt_mul'' hlt hlt
      rw [← pow_add] at hmul
      have hexp : Nat.log 2 n + 1 + (Nat.log 2 n + 1) = 2 * Nat.log 2 n + 2 := by omega
      rwa [hexp] at hmul
    have hle : s.card + 1 ≤ 2 ^ (2 * Nat.log 2 n + 2) := by omega
    have hlog : Nat.log 2 (s.card + 1) ≤ 2 * Nat.log 2 n + 2 :=
      (Nat.log_mono_right hle).trans (by rw [Nat.log_pow (by norm_num)])
    omega

private theorem card_sym2_fin_le_sq (n : ℕ) : Fintype.card (Sym2 (Fin n)) ≤ n * n := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hle : (n + 1) * n ≤ 2 * (n * n) := by
      have : n + 1 ≤ 2 * n := by omega
      nlinarith
    exact Nat.div_le_of_le_mul hle

/-- Client that inserts every key in `xs` into an `OrderedSet.spec ℕ`. -/
@[expose] def avlInsertList : List ℕ → (OrderedSet.spec ℕ).Client Unit
  | [] => pure ()
  | x :: xs => do
    let _ ← (OrderedSet.spec ℕ).call (.insert x)
    avlInsertList xs

private theorem avlInsertList_runClient (n : ℕ) (xs : List ℕ) :
    ∀ {s : Finset ℕ}, (s ∪ xs.toFinset).card ≤ n * n →
      ((OrderedSet.spec ℕ).runClient s (avlInsertList xs)).2.1 = s ∪ xs.toFinset ∧
      (OrderedSet.spec ℕ).totalCost AVLTree.charge s
        ((OrderedSet.spec ℕ).runClient s (avlInsertList xs)).2.2 ≤
          xs.length * (4 * Nat.log 2 n + 4) := by
  induction xs with
  | nil =>
    intro s _
    simp [avlInsertList]
  | cons x xs ih =>
    intro s hcard
    have hcard_s : s.card ≤ n * n :=
      (Finset.card_le_card Finset.subset_union_left).trans hcard
    have hcard_next : (Insert.insert x s ∪ xs.toFinset).card ≤ n * n := by
      have heq : Insert.insert x s ∪ xs.toFinset = s ∪ (x :: xs).toFinset := by
        ext y; simp [List.toFinset_cons]
      rw [heq]; exact hcard
    obtain ⟨hfin, hcost⟩ := ih hcard_next
    have hstep :
        (OrderedSet.spec ℕ).runClient s (avlInsertList (x :: xs)) =
          let r := (OrderedSet.spec ℕ).runClient (Insert.insert x s) (avlInsertList xs)
          (r.1, r.2.1, OrderedSet.Op.insert x :: r.2.2) := by
      rfl
    rw [hstep]
    dsimp only
    constructor
    · rw [hfin]
      ext y; simp [List.toFinset_cons]
    · simp only [StateTransitionSpec.totalCost, List.length_cons]
      change AVLTree.charge s (.insert x) +
          (OrderedSet.spec ℕ).totalCost AVLTree.charge (Insert.insert x s)
            ((OrderedSet.spec ℕ).runClient (Insert.insert x s) (avlInsertList xs)).2.2 ≤
          (xs.length + 1) * (4 * Nat.log 2 n + 4)
      have h1 : AVLTree.charge s (.insert x) ≤ 4 * Nat.log 2 n + 4 :=
        avlCharge_le_four_log hcard_s
      have hmul : (xs.length + 1) * (4 * Nat.log 2 n + 4) =
          (4 * Nat.log 2 n + 4) + xs.length * (4 * Nat.log 2 n + 4) := by ring
      omega

/-- Build an AVL tree encoding a list `L` of edges on `Fin n`, returning the final tree and exact
internal node visits. -/
def avlBuild (n : ℕ) (L : List (Sym2 (Fin n))) : AVLTree ℕ × ℕ :=
  let r := AVLTree.run .nil (avlInsertList (L.map (edgeCode n)))
  (r.state, total id r.traces)

/-- Building the AVL tree for `L` yields a valid `AVLTree.Rep` of `L.toFinset.image (edgeCode n)`
in at most `L.length * (4 * Nat.log 2 n + 4)` internal node visits. -/
theorem avlBuild_correct (n : ℕ) (L : List (Sym2 (Fin n))) :
    AVLTree.Rep (L.toFinset.image (edgeCode n)) (avlBuild n L).1 ∧
    (avlBuild n L).2 ≤ L.length * (4 * Nat.log 2 n + 4) := by
  have himg : (L.map (edgeCode n)).toFinset = L.toFinset.image (edgeCode n) := by
    ext x; simp
  have hcard : (∅ ∪ (L.map (edgeCode n)).toFinset).card ≤ n * n := by
    rw [Finset.empty_union, himg]
    exact (Finset.card_image_le.trans (Finset.card_le_univ _)).trans (card_sym2_fin_le_sq n)
  have hrc := AVLTree.run_correct (avlInsertList (L.map (edgeCode n)))
    (s := (∅ : Finset ℕ)) (t := .nil) AVLTree.rep_empty
  obtain ⟨hfin, hcost⟩ := avlInsertList_runClient n (L.map (edgeCode n)) hcard
  have hfin' : ((OrderedSet.spec ℕ).runClient ∅ (avlInsertList (L.map (edgeCode n)))).2.1 =
      L.toFinset.image (edgeCode n) := by
    rw [hfin, Finset.empty_union, himg]
  refine ⟨?_, ?_⟩
  · simpa only [avlBuild, hfin'] using hrc.2.1
  · have hlen : (L.map (edgeCode n)).length = L.length := List.length_map (edgeCode n)
    exact hrc.2.2.trans (by rw [← hlen]; exact hcost)

/-- Native execution of `membershipSpec n E_check` via `AVLTree.Exec` on encoded edge keys. -/
@[expose] def avlMembershipExec (n : ℕ) (E_check : Finset (Sym2 (Fin n))) :
    Execution (membershipSpec n E_check) (AVLTree ℕ) ℕ
  | t, e, ans, t', visits =>
    AVLTree.Exec t (.contains (edgeCode n e)) ans t' visits

/-- Concrete `StateTransitionImpl` of `membershipSpec n E_check` backed by `AVLTree ℕ`. -/
def avlMembershipImpl (n : ℕ) (E_check : Finset (Sym2 (Fin n))) :
    StateTransitionImpl (membershipSpec n E_check) (avlMembershipExec n E_check) where
  rep _ t := AVLTree.Rep (E_check.image (edgeCode n)) t
  total {_ t} e hr _ := AVLTree.impl.total (.contains (edgeCode n e)) hr trivial
  correct {_ t e a t' visits} hr _ he := by
    obtain ⟨s', hstep, hr'⟩ := AVLTree.impl.correct hr trivial he
    rcases Prod.mk.inj hstep with ⟨hs', ha⟩
    refine ⟨(), ?_, hs' ▸ hr'⟩
    let e₀ : Sym2 (Fin n) := e
    let a₀ : Bool := a
    have ha₀ : a₀ = decide (edgeCode n e₀ ∈ E_check.image (edgeCode n)) := ha
    change a₀ = true ↔ e₀ ∈ E_check
    rw [ha₀, decide_eq_true_iff]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e', he', heq⟩
      exact (edgeCode_injective n heq) ▸ he'
    · intro he
      exact ⟨e₀, he, rfl⟩

/-- Representation characterization for `avlMembershipImpl`. -/
theorem avlMembershipImpl_rep_iff (n : ℕ) (E_check : Finset (Sym2 (Fin n))) (t : AVLTree ℕ) :
    (avlMembershipImpl n E_check).rep () t ↔ AVLTree.Rep (E_check.image (edgeCode n)) t := by
  unfold avlMembershipImpl; rfl

/-- Every membership query on `avlMembershipImpl n E_check` visits at most `4 * Nat.log 2 n + 4`
internal AVL tree nodes (`O(log n)` worst-case time). -/
theorem avlMembershipImpl_bound (n : ℕ) (E_check : Finset (Sym2 (Fin n))) :
    Bound (avlMembershipImpl n E_check) id (fun _ _ => 4 * Nat.log 2 n + 4) := by
  intro _ t e a t' visits hr _ he
  have hb : visits ≤ AVLTree.charge (E_check.image (edgeCode n)) (.contains (edgeCode n e)) :=
    AVLTree.nodeVisitBound hr trivial he
  have hcard : (E_check.image (edgeCode n)).card ≤ n * n :=
    (Finset.card_image_le.trans (Finset.card_le_univ _)).trans (card_sym2_fin_le_sq n)
  exact hb.trans (avlCharge_le_four_log hcard)

end AVLMembership

/-! ### Section 4.3: Constructing an NMC Sparsifier (`theorem:constructing-sparsifier`) -/

section ConstructingSparsifier

/-- Explicit polylogarithmic factor `Õ_c(1)` governing the query time
`sparsifierQueryFactor c n * n * (U_SF + U_CS + 1)` of `theorem_constructing_sparsifier`. -/
def sparsifierQueryFactor (c n : ℕ) : ℕ :=
  (votingNumSamples n c + 1) * (8200 * (1045 + 2 * c) + 20) * (Nat.log 2 n + 1)

/-- Exact formula for `sparsifierQueryFactor c n`. -/
theorem sparsifierQueryFactor_eq (c n : ℕ) :
    sparsifierQueryFactor c n =
      (votingNumSamples n c + 1) * (8200 * (1045 + 2 * c) + 20) * (Nat.log 2 n + 1) := by
  unfold sparsifierQueryFactor; rfl

/-- For every reliability parameter `c`, `sparsifierQueryFactor c` is polylogarithmic (`Õ(1)`). -/
theorem isPolyLog_sparsifierQueryFactor (c : ℕ) : IsPolyLog (sparsifierQueryFactor c) := by
  unfold sparsifierQueryFactor
  exact ((isPolyLog_votingNumSamples c).add (isPolyLog_const 1)).mul
    (isPolyLog_const (8200 * (1045 + 2 * c) + 20)) |>.mul isPolyLog_log

private theorem iterate_kforests_worstCase {n U_CS k B_nH B_e : ℕ} {C τ : Type}
    {exec_CS : Execution (dcsSpec n) C τ}
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS) {w_CS : τ → ℕ}
    (B_CS : Bound R_CS w_CS (fun _ _ => U_CS)) :
    ∀ {m : ℕ} {s₀ : DCSState n} {c₀ : C} (E_con : Fin m → Finset (Sym2 (Fin n))),
      R_CS.rep s₀ c₀ → s₀.forest = ∅ →
      (∀ i, E_con i ⊆ s₀.edges) →
      (∀ i, ∀ [Fintype (Quotient (joinsSetoid id (E_con i : Set (Sym2 (Fin n)))))],
        Fintype.card (Quotient (joinsSetoid id (E_con i : Set (Sym2 (Fin n))))) ≤ B_nH) →
      (∀ i, (E_con i).card ≤ B_e) →
      ∃ (F : Fin m → Fin k → Finset (Sym2 (Fin n))) (s' : DCSState n) (c' : C) (cost : ℕ),
        s'.edges = s₀.edges ∧ s'.forest = ∅ ∧ R_CS.rep s' c' ∧
        (∀ i, IsKForestDecomposition
          (Sym2.map (contractMap id (E_con i : Set (Sym2 (Fin n))))) s₀.edges k (F i)) ∧
        cost ≤ m * ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) := by
  intro m
  induction m with
  | zero =>
    intro s₀ c₀ _ hr₀ hF _ _ _
    exact ⟨Fin.elim0, s₀, c₀, 0, rfl, hF, hr₀, fun i => i.elim0, Nat.zero_le _⟩
  | succ m ih =>
    intro s₀ c₀ E_con hr₀ hF hsub hnH hcard
    classical
    obtain ⟨F₀, s₁, c₁, cost₀, hE₁, hF₁, hr₁, hdec₀, hcost₀⟩ :=
      proposition_kforests R_CS B_CS hr₀ hF (hsub 0) k
    have hnH₀ := hnH 0
    have hcard₀ := hcard 0
    obtain ⟨Frest, s', c', costR, hE', hF', hr', hdecR, hcostR⟩ :=
      ih (fun i : Fin m => E_con i.succ) hr₁ hF₁ (fun i => hE₁.symm ▸ hsub i.succ)
        (fun i => hnH i.succ) (fun i => hcard i.succ)
    refine ⟨Fin.cons F₀ Frest, s', c', cost₀ + costR, hE'.trans hE₁, hF', hr', fun i => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simpa using hdec₀
      · intro j; simpa [hE₁] using hdecR j
    · have hc₀ : cost₀ ≤ (2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3) := by
        have h1 : 5 * k *
            Fintype.card (Quotient (joinsSetoid id (E_con 0 : Set (Sym2 (Fin n))))) ≤
            5 * k * B_nH := Nat.mul_le_mul_left (5 * k) hnH₀
        have h2 : (2 * n + 5 * k *
            Fintype.card (Quotient (joinsSetoid id (E_con 0 : Set (Sym2 (Fin n)))))) *
            U_CS ≤ (2 * n + 5 * k * B_nH) * U_CS :=
          Nat.mul_le_mul_right U_CS (Nat.add_le_add_left h1 _)
        have h3 : (E_con 0).card * (2 * Nat.log 2 n + 3) ≤ B_e * (2 * Nat.log 2 n + 3) :=
          Nat.mul_le_mul_right _ hcard₀
        exact hcost₀.trans (Nat.add_le_add h2 h3)
      have hsucc : (m + 1) * ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) =
          ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) +
            m * ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) := by ring
      omega

private theorem iterate_kforests_amortized {n U_CS k B_nH B_e : ℕ} {C τ : Type}
    {exec_CS : Execution (dcsSpec n) C τ}
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS) {w_CS : τ → ℕ}
    {Φ_CS : DCSState n → C → ℕ}
    (A_CS : Amortized R_CS w_CS Φ_CS (fun _ _ => U_CS)) :
    ∀ {m : ℕ} {s₀ : DCSState n} {c₀ : C} (E_con : Fin m → Finset (Sym2 (Fin n))),
      R_CS.rep s₀ c₀ → s₀.forest = ∅ →
      (∀ i, E_con i ⊆ s₀.edges) →
      (∀ i, ∀ [Fintype (Quotient (joinsSetoid id (E_con i : Set (Sym2 (Fin n)))))],
        Fintype.card (Quotient (joinsSetoid id (E_con i : Set (Sym2 (Fin n))))) ≤ B_nH) →
      (∀ i, (E_con i).card ≤ B_e) →
      ∃ (F : Fin m → Fin k → Finset (Sym2 (Fin n))) (s' : DCSState n) (c' : C) (cost : ℕ),
        s'.edges = s₀.edges ∧ s'.forest = ∅ ∧ R_CS.rep s' c' ∧
        (∀ i, IsKForestDecomposition
          (Sym2.map (contractMap id (E_con i : Set (Sym2 (Fin n))))) s₀.edges k (F i)) ∧
        cost + Φ_CS s' c' ≤
          m * ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) + Φ_CS s₀ c₀ := by
  intro m
  induction m with
  | zero =>
    intro s₀ c₀ _ hr₀ hF _ _ _
    exact ⟨Fin.elim0, s₀, c₀, 0, rfl, hF, hr₀, fun i => i.elim0, by simp⟩
  | succ m ih =>
    intro s₀ c₀ E_con hr₀ hF hsub hnH hcard
    classical
    obtain ⟨F₀, s₁, c₁, cost₀, hE₁, hF₁, hr₁, hdec₀, hcost₀⟩ :=
      proposition_kforests_amortized R_CS A_CS hr₀ hF (hsub 0) k
    have hnH₀ := hnH 0
    have hcard₀ := hcard 0
    obtain ⟨Frest, s', c', costR, hE', hF', hr', hdecR, hcostR⟩ :=
      ih (fun i : Fin m => E_con i.succ) hr₁ hF₁ (fun i => hE₁.symm ▸ hsub i.succ)
        (fun i => hnH i.succ) (fun i => hcard i.succ)
    refine ⟨Fin.cons F₀ Frest, s', c', cost₀ + costR, hE'.trans hE₁, hF', hr', fun i => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simpa using hdec₀
      · intro j; simpa [hE₁] using hdecR j
    · have hc₀ : cost₀ + Φ_CS s₁ c₁ ≤
          (2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3) + Φ_CS s₀ c₀ := by
        have h1 : 5 * k *
            Fintype.card (Quotient (joinsSetoid id (E_con 0 : Set (Sym2 (Fin n))))) ≤
            5 * k * B_nH := Nat.mul_le_mul_left (5 * k) hnH₀
        have h2 : (2 * n + 5 * k *
            Fintype.card (Quotient (joinsSetoid id (E_con 0 : Set (Sym2 (Fin n)))))) *
            U_CS ≤ (2 * n + 5 * k * B_nH) * U_CS :=
          Nat.mul_le_mul_right U_CS (Nat.add_le_add_left h1 _)
        have h3 : (E_con 0).card * (2 * Nat.log 2 n + 3) ≤ B_e * (2 * Nat.log 2 n + 3) :=
          Nat.mul_le_mul_right _ hcard₀
        exact hcost₀.trans (Nat.add_le_add_right (Nat.add_le_add h2 h3) _)
      have hsucc : (m + 1) * ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) =
          ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) +
            m * ((2 * n + 5 * k * B_nH) * U_CS + B_e * (2 * Nat.log 2 n + 3)) := by ring
      omega

private theorem total_sparsifier_cost_le {n δ c U_SF U_CS : ℕ} :
    let q := votingNumSamples n c
    let C_c := 1045 + 2 * c
    let L := Nat.log 2 n + 1
    q * (2 * n * L) +
      q * ((2 * n + 5 * (δ + 1) * (C_c * (n / δ))) * U_CS + 2 * n * (2 * Nat.log 2 n + 3)) +
      (1024 * C_c * n) * (4 * Nat.log 2 n + 4) +
      (n * (4 * Nat.log 2 n + 4) + (1024 * C_c * n) * (2 * U_SF + (4 * Nat.log 2 n + 4))) ≤
    sparsifierQueryFactor c n * n * (U_SF + U_CS + 1) := by
  intro q C_c L
  have hmul_div : (δ + 1) * (n / δ) ≤ 2 * n := by
    have h1 : δ * (n / δ) ≤ n := Nat.mul_div_le n δ
    have h2 : n / δ ≤ n := Nat.div_le_self n δ
    nlinarith
  have h5k : 5 * (δ + 1) * (C_c * (n / δ)) ≤ 10 * C_c * n := by
    calc 5 * (δ + 1) * (C_c * (n / δ))
        = 5 * C_c * ((δ + 1) * (n / δ)) := by ring
      _ ≤ 5 * C_c * (2 * n) := Nat.mul_le_mul_left (5 * C_c) hmul_div
      _ = 10 * C_c * n := by ring
  have hlog_eq : 4 * Nat.log 2 n + 4 = 4 * L := by dsimp only [L]; omega
  have hlog2 : 2 * Nat.log 2 n + 3 ≤ 3 * L := by dsimp only [L]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hstep1 :
      q * ((2 * n + 5 * (δ + 1) * (C_c * (n / δ))) * U_CS + 2 * n * (2 * Nat.log 2 n + 3)) ≤
        q * ((2 + 10 * C_c) * n * U_CS + 6 * L * n) := by
    refine Nat.mul_le_mul_left q (Nat.add_le_add ?_ ?_)
    · have hadd : 2 * n + 5 * (δ + 1) * (C_c * (n / δ)) ≤ (2 + 10 * C_c) * n := by nlinarith
      exact Nat.mul_le_mul_right U_CS hadd
    · calc 2 * n * (2 * Nat.log 2 n + 3) ≤ 2 * n * (3 * L) := Nat.mul_le_mul_left _ hlog2
        _ = 6 * L * n := by ring
  have hfac_eq : sparsifierQueryFactor c n = (q + 1) * (8200 * C_c + 20) * L := rfl
  rw [hfac_eq, hlog_eq]
  have hq_u : q * (2 + 10 * C_c) ≤ (q + 1) * (8200 * C_c + 20) * L := by
    have h1 : 2 + 10 * C_c ≤ 8200 * C_c + 20 := by omega
    calc q * (2 + 10 * C_c) ≤ (q + 1) * (8200 * C_c + 20) :=
          Nat.mul_le_mul (Nat.le_succ q) h1
      _ ≤ (q + 1) * (8200 * C_c + 20) * L := Nat.le_mul_of_pos_right _ hL1
  have hsf_u : 2048 * C_c ≤ (q + 1) * (8200 * C_c + 20) * L := by
    have h1 : 2048 * C_c ≤ 8200 * C_c + 20 := by omega
    calc 2048 * C_c ≤ 1 * (8200 * C_c + 20) := by omega
      _ ≤ (q + 1) * (8200 * C_c + 20) := Nat.mul_le_mul_right _ (Nat.succ_pos q)
      _ ≤ (q + 1) * (8200 * C_c + 20) * L := Nat.le_mul_of_pos_right _ hL1
  have hconst_u : (8 * q + 8192 * C_c + 4) * L ≤ (q + 1) * (8200 * C_c + 20) * L := by
    refine Nat.mul_le_mul_right L ?_
    nlinarith
  have hsum_lhs :
      q * (2 * n * L) +
        q * ((2 + 10 * C_c) * n * U_CS + 6 * L * n) +
        (1024 * C_c * n) * (4 * L) +
        (n * (4 * L) + (1024 * C_c * n) * (2 * U_SF + 4 * L)) =
      (2048 * C_c) * n * U_SF +
        (q * (2 + 10 * C_c)) * n * U_CS +
        ((8 * q + 8192 * C_c + 4) * L) * n := by ring
  have hsum_rhs :
      (q + 1) * (8200 * C_c + 20) * L * n * (U_SF + U_CS + 1) =
        ((q + 1) * (8200 * C_c + 20) * L) * n * U_SF +
          ((q + 1) * (8200 * C_c + 20) * L) * n * U_CS +
          ((q + 1) * (8200 * C_c + 20) * L) * n := by ring
  have hA : (2048 * C_c) * n * U_SF ≤ ((q + 1) * (8200 * C_c + 20) * L) * n * U_SF :=
    Nat.mul_le_mul_right U_SF (Nat.mul_le_mul_right n hsf_u)
  have hB : (q * (2 + 10 * C_c)) * n * U_CS ≤ ((q + 1) * (8200 * C_c + 20) * L) * n * U_CS :=
    Nat.mul_le_mul_right U_CS (Nat.mul_le_mul_right n hq_u)
  have hC : ((8 * q + 8192 * C_c + 4) * L) * n ≤ ((q + 1) * (8200 * C_c + 20) * L) * n :=
    Nat.mul_le_mul_right n hconst_u
  omega

/-- Size and cut-preservation guarantee of a contracted NMC sparsifier `(E_con, E_out)` for a
simple graph `G` on `Fin n` with minimum degree `δ` and reliability `c`:
`E_out` has at most `1024 * (1045 + 2 * c) * n` edges, the contracted quotient has at most
`2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)` vertices, and `E_out` realizes an NMC sparsifier of
`G` matching `contractedWeight`. -/
def IsContractedNMCSparsifier {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (δ c : ℕ) (E_con E_out : Finset (Sym2 (Fin n))) : Prop :=
  E_out.card ≤ 1024 * (1045 + 2 * c) * n ∧
  (∀ [Fintype (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))],
    Fintype.card (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n))))) ≤
      2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)) ∧
  (∀ [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))],
    IsNMCSparsifier (adjWeight G) (contractMap id (E_con : Set (Sym2 (Fin n))))
      (contractedWeight id G.edgeFinset (E_con : Set (Sym2 (Fin n)))) ∧
    multigraphWeight (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n))))) E_out =
      contractedWeight id G.edgeFinset (E_con : Set (Sym2 (Fin n))))

/-- Edge-count bound extracted from `IsContractedNMCSparsifier`. -/
theorem IsContractedNMCSparsifier.card_edges_le {n δ c : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {E_con E_out : Finset (Sym2 (Fin n))}
    (h : IsContractedNMCSparsifier G δ c E_con E_out) :
    E_out.card ≤ 1024 * (1045 + 2 * c) * n :=
  h.1

/-- Contracted vertex-count bound extracted from `IsContractedNMCSparsifier`. -/
theorem IsContractedNMCSparsifier.card_verts_le {n δ c : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {E_con E_out : Finset (Sym2 (Fin n))}
    (h : IsContractedNMCSparsifier G δ c E_con E_out)
    [Fintype (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    Fintype.card (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n))))) ≤
      2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ) :=
  h.2.1

/-- NMC cut-preservation guarantee extracted from `IsContractedNMCSparsifier`. -/
theorem IsContractedNMCSparsifier.isNMCSparsifier {n δ c : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {E_con E_out : Finset (Sym2 (Fin n))}
    (h : IsContractedNMCSparsifier G δ c E_con E_out)
    [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    IsNMCSparsifier (adjWeight G) (contractMap id (E_con : Set (Sym2 (Fin n))))
      (contractedWeight id G.edgeFinset (E_con : Set (Sym2 (Fin n)))) :=
  h.2.2.1

/-- Multigraph weight equality extracted from `IsContractedNMCSparsifier`. -/
theorem IsContractedNMCSparsifier.multigraphWeight_eq {n δ c : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {E_con E_out : Finset (Sym2 (Fin n))}
    (h : IsContractedNMCSparsifier G δ c E_con E_out)
    [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    multigraphWeight (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n))))) E_out =
      contractedWeight id G.edgeFinset (E_con : Set (Sym2 (Fin n))) :=
  h.2.2.2

/-- **Theorem `theorem:constructing-sparsifier` (Worst-Case,
`main.tex`, lines 522–547)**:
Let `G` be a simple graph on `Fin n` (`n ≥ 2`) with minimum degree `δ = G.minDegree ≥ 1`,
maintained in worst-case DSF (`U_SF`), DCS (`U_CS`), and dynamic adjacency sampler (`S_adj`) data
structures. With probability at least `1 - 1 / n ^ c`, we construct an NMC sparsifier of `G` with
at most `2 * (1 + 2048 * (1045 + 2 * c)) * (n / δ)` vertices and `1024 * (1045 + 2 * c) * n` edges,
restoring DSF and DCS to `G`, in total time at most
`sparsifierQueryFactor c n * n * (U_SF + U_CS + 1)` (`Õ_c(n * (U_SF + U_CS))`). -/
theorem theorem_constructing_sparsifier {n δ c U_SF U_CS : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hδ_eq : G.minDegree = δ) (hc : 1 ≤ c)
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec n) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS)
    {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    (B_SF : Bound R_SF w_SF (fun _ _ => U_SF))
    (B_CS : Bound R_CS w_CS (fun _ _ => U_CS))
    {s_SF : DSFState n} {c_SF : C_SF} (hr_SF : R_SF.rep s_SF c_SF)
    (hE_SF : s_SF.edges = G.edgeFinset)
    {s_CS : DCSState n} {c_CS : C_CS} (hr_CS : R_CS.rep s_CS c_CS)
    (hE_CS : s_CS.edges = G.edgeFinset) (hF_CS : s_CS.forest = ∅)
    {S_adj : DynamicAdjSampler n} (hS_adj : S_adj.Represents G) :
    let hmin : ∀ v : Fin n, δ ≤ G.degree v := fun v => hδ_eq ▸ G.minDegree_le_degree v
    (PMF.iid (twoOutPMF G hδ hmin) (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G,
      VotingSparsifierGood G δ c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin n))) (s_SF' : DSFState n) (c_SF' : C_SF)
        (s_CS' : DCSState n) (c_CS' : C_CS) (cost : ℕ),
        E_con ⊆ G.edgeFinset ∧
        E_out = preservedEdges id G.edgeFinset (E_con : Set (Sym2 (Fin n))) ∧
        s_SF'.edges = G.edgeFinset ∧ R_SF.rep s_SF' c_SF' ∧
        s_CS'.edges = G.edgeFinset ∧ s_CS'.forest = ∅ ∧ R_CS.rep s_CS' c_CS' ∧
        IsContractedNMCSparsifier G δ c E_con E_out ∧
        cost ≤ sparsifierQueryFactor c n * n * (U_SF + U_CS + 1)) := by
  classical
  intro hmin
  obtain ⟨hprob, hdet⟩ := theorem_contractedgraph hn hδ hδ_eq c hc
  refine ⟨hprob, fun ω hgood => ?_⟩
  obtain ⟨hcomp, _⟩ := (votingSparsifierGood_iff G δ c ω).mp hgood
  -- Phase 1: sampling cost for `q` 2-out samples via `DynamicAdjSampler`.
  let sampleCost : ℕ :=
    votingNumSamples n c *
      ∑ v : Fin n, (((S_adj.adj v).treeLookup 1).2 + ((S_adj.adj v).treeLookup 1).2)
  have hsample : sampleCost ≤ votingNumSamples n c * (2 * n * (Nat.log 2 n + 1)) := by
    refine Nat.mul_le_mul_left _ (DynamicAdjSampler.sampleTwoOut_steps_le hS_adj
      (fun _ => 1) (fun _ => 1) (fun v => ⟨le_rfl, hδ.trans (hmin v)⟩)
      (fun v => ⟨le_rfl, hδ.trans (hmin v)⟩))
  -- Phase 2: `q` calls to Algorithm 2 (`proposition_kforests`) with `k = δ + 1`.
  obtain ⟨F, s_CS', c_CS', cost_CS, hE_CS', hF_CS', hr_CS', hdec, hcost_CS⟩ :=
    iterate_kforests_worstCase (k := δ + 1) (B_nH := (1045 + 2 * c) * (n / δ)) (B_e := 2 * n)
      R_CS B_CS (fun i => twoOutEdges G (ω i)) hr_CS hF_CS
      (fun i => hE_CS.symm ▸ twoOutEdges_subset G (ω i))
      (fun i _ => by rw [← twoOutCompCount_eq_card G (ω i)]; exact hcomp i)
      (fun i => card_twoOutEdges_le G (ω i))
  have hdec' : ∀ i, IsKForestDecomposition
      (Sym2.map (contractMap id (twoOutEdges G (ω i) : Set (Sym2 (Fin n)))))
      G.edgeFinset (δ + 1) (F i) := fun i => hE_CS ▸ hdec i
  obtain ⟨hedge_ge, hverts, hnmc⟩ := hdet ω hgood F hdec'
  let E_ge := votingPreservedEdges G (votingThreshold n c) F
  let E_lt := votingContractEdges G (votingThreshold n c) F
  -- Phase 3: build AVL tree for `E_ge`.
  obtain ⟨havl_rep, havl_cost⟩ := avlBuild_correct n E_ge.toList
  have havl_rep' : (avlMembershipImpl n E_ge).rep () (avlBuild n E_ge.toList).1 := by
    rw [avlMembershipImpl_rep_iff]
    simpa [Finset.toList_toFinset] using havl_rep
  have havl_cost' : (avlBuild n E_ge.toList).2 ≤ (1024 * (1045 + 2 * c) * n) *
      (4 * Nat.log 2 n + 4) := by
    rw [Finset.length_toList] at havl_cost
    exact havl_cost.trans (Nat.mul_le_mul_right _ hedge_ge)
  -- Phase 4: explicit contraction via `proposition_contract`.
  have hdisj_ge_lt : Disjoint E_ge E_lt := by
    rw [Finset.disjoint_left]
    intro e he_ge he_lt
    exact ((mem_votingContractEdges_iff G (votingThreshold n c) F e).mp he_lt).2 he_ge
  have hpre_sub : preservedEdges id s_SF.edges (E_lt : Set (Sym2 (Fin n))) ⊆ E_ge := by
    rw [hE_SF]
    exact preservedEdges_votingContract_subset G (votingThreshold n c) F
  obtain ⟨E_out, s_SF', c_SF', cost_SF, hE_SF', hr_SF', hEout_eq, hW_eq, hcost_SF⟩ :=
    proposition_contract R_SF (avlMembershipImpl n E_ge) B_SF (avlMembershipImpl_bound n E_ge)
      hr_SF havl_rep' (hE_SF.symm ▸ votingContractEdges_subset G (votingThreshold n c) F)
      hpre_sub hdisj_ge_lt
  have hEout_G : E_out = preservedEdges id G.edgeFinset (E_lt : Set (Sym2 (Fin n))) :=
    hE_SF ▸ hEout_eq
  have hEout_card : E_out.card ≤ 1024 * (1045 + 2 * c) * n := by
    rw [hEout_G]
    exact (Finset.card_le_card (preservedEdges_votingContract_subset G _ F)).trans hedge_ge
  have hcost_SF' : cost_SF ≤ n * (4 * Nat.log 2 n + 4) +
      (1024 * (1045 + 2 * c) * n) * (2 * U_SF + (4 * Nat.log 2 n + 4)) :=
    hcost_SF.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hedge_ge) _)
  refine ⟨E_lt, E_out, s_SF', c_SF', s_CS', c_CS',
    sampleCost + cost_CS + (avlBuild n E_ge.toList).2 + cost_SF,
    votingContractEdges_subset G (votingThreshold n c) F, hEout_G,
    hE_SF'.trans hE_SF, hr_SF', hE_CS'.trans hE_CS, hF_CS', hr_CS',
    ⟨hEout_card, hverts, ⟨hnmc, ?_⟩⟩, ?_⟩
  · have hW' := filter_preservedEdges_and_contractedWeight (E_all := G.edgeFinset) (E_con := E_lt)
      (L := E_out) (F_con := E_lt) (fun _ _ => Iff.rfl)
      (by rw [hEout_G]) (hEout_G ▸ preservedEdges_subset id G.edgeFinset _)
    have hfilt_eq : (E_out.filter fun e =>
        ¬Joins id (E_lt : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2) = E_out :=
      hW'.1.trans hEout_G.symm
    simpa [hfilt_eq] using hW'.2
  · have htot := total_sparsifier_cost_le (n := n) (δ := δ) (c := c) (U_SF := U_SF) (U_CS := U_CS)
    omega

/-- **Theorem `theorem:constructing-sparsifier` (Amortized,
`main.tex`, lines 522–547)**:
Amortized counterpart where DSF and DCS carry native `Amortized` certificates `(Φ_SF, U_SF)` and
`(Φ_CS, U_CS)`. The total construction cost telescopes cleanly against the combined potential
`Φ_SF + Φ_CS`. -/
theorem theorem_constructing_sparsifier_amortized {n δ c U_SF U_CS : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hδ_eq : G.minDegree = δ) (hc : 1 ≤ c)
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec n) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS)
    {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    {Φ_SF : DSFState n → C_SF → ℕ} {Φ_CS : DCSState n → C_CS → ℕ}
    (A_SF : Amortized R_SF w_SF Φ_SF (fun _ _ => U_SF))
    (A_CS : Amortized R_CS w_CS Φ_CS (fun _ _ => U_CS))
    {s_SF : DSFState n} {c_SF : C_SF} (hr_SF : R_SF.rep s_SF c_SF)
    (hE_SF : s_SF.edges = G.edgeFinset)
    {s_CS : DCSState n} {c_CS : C_CS} (hr_CS : R_CS.rep s_CS c_CS)
    (hE_CS : s_CS.edges = G.edgeFinset) (hF_CS : s_CS.forest = ∅)
    {S_adj : DynamicAdjSampler n} (hS_adj : S_adj.Represents G) :
    let hmin : ∀ v : Fin n, δ ≤ G.degree v := fun v => hδ_eq ▸ G.minDegree_le_degree v
    (PMF.iid (twoOutPMF G hδ hmin) (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G,
      VotingSparsifierGood G δ c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin n))) (s_SF' : DSFState n) (c_SF' : C_SF)
        (s_CS' : DCSState n) (c_CS' : C_CS) (cost : ℕ),
        E_con ⊆ G.edgeFinset ∧
        E_out = preservedEdges id G.edgeFinset (E_con : Set (Sym2 (Fin n))) ∧
        s_SF'.edges = G.edgeFinset ∧ R_SF.rep s_SF' c_SF' ∧
        s_CS'.edges = G.edgeFinset ∧ s_CS'.forest = ∅ ∧ R_CS.rep s_CS' c_CS' ∧
        IsContractedNMCSparsifier G δ c E_con E_out ∧
        cost + Φ_SF s_SF' c_SF' + Φ_CS s_CS' c_CS' ≤
          sparsifierQueryFactor c n * n * (U_SF + U_CS + 1) +
            Φ_SF s_SF c_SF + Φ_CS s_CS c_CS) := by
  classical
  intro hmin
  obtain ⟨hprob, hdet⟩ := theorem_contractedgraph hn hδ hδ_eq c hc
  refine ⟨hprob, fun ω hgood => ?_⟩
  obtain ⟨hcomp, _⟩ := (votingSparsifierGood_iff G δ c ω).mp hgood
  let sampleCost : ℕ :=
    votingNumSamples n c *
      ∑ v : Fin n, (((S_adj.adj v).treeLookup 1).2 + ((S_adj.adj v).treeLookup 1).2)
  have hsample : sampleCost ≤ votingNumSamples n c * (2 * n * (Nat.log 2 n + 1)) :=
    Nat.mul_le_mul_left _ (DynamicAdjSampler.sampleTwoOut_steps_le hS_adj
      (fun _ => 1) (fun _ => 1) (fun v => ⟨le_rfl, hδ.trans (hmin v)⟩)
      (fun v => ⟨le_rfl, hδ.trans (hmin v)⟩))
  obtain ⟨F, s_CS', c_CS', cost_CS, hE_CS', hF_CS', hr_CS', hdec, hcost_CS⟩ :=
    iterate_kforests_amortized (k := δ + 1) (B_nH := (1045 + 2 * c) * (n / δ)) (B_e := 2 * n)
      R_CS A_CS (fun i => twoOutEdges G (ω i)) hr_CS hF_CS
      (fun i => hE_CS.symm ▸ twoOutEdges_subset G (ω i))
      (fun i _ => by rw [← twoOutCompCount_eq_card G (ω i)]; exact hcomp i)
      (fun i => card_twoOutEdges_le G (ω i))
  have hdec' : ∀ i, IsKForestDecomposition
      (Sym2.map (contractMap id (twoOutEdges G (ω i) : Set (Sym2 (Fin n)))))
      G.edgeFinset (δ + 1) (F i) := fun i => hE_CS ▸ hdec i
  obtain ⟨hedge_ge, hverts, hnmc⟩ := hdet ω hgood F hdec'
  let E_ge := votingPreservedEdges G (votingThreshold n c) F
  let E_lt := votingContractEdges G (votingThreshold n c) F
  obtain ⟨havl_rep, havl_cost⟩ := avlBuild_correct n E_ge.toList
  have havl_rep' : (avlMembershipImpl n E_ge).rep () (avlBuild n E_ge.toList).1 := by
    rw [avlMembershipImpl_rep_iff]
    simpa [Finset.toList_toFinset] using havl_rep
  have havl_cost' : (avlBuild n E_ge.toList).2 ≤ (1024 * (1045 + 2 * c) * n) *
      (4 * Nat.log 2 n + 4) := by
    rw [Finset.length_toList] at havl_cost
    exact havl_cost.trans (Nat.mul_le_mul_right _ hedge_ge)
  have hdisj_ge_lt : Disjoint E_ge E_lt := by
    rw [Finset.disjoint_left]
    intro e he_ge he_lt
    exact ((mem_votingContractEdges_iff G (votingThreshold n c) F e).mp he_lt).2 he_ge
  have hpre_sub : preservedEdges id s_SF.edges (E_lt : Set (Sym2 (Fin n))) ⊆ E_ge := by
    rw [hE_SF]
    exact preservedEdges_votingContract_subset G (votingThreshold n c) F
  obtain ⟨E_out, s_SF', c_SF', cost_SF, hE_SF', hr_SF', hEout_eq, hW_eq, hcost_SF⟩ :=
    proposition_contract_amortized R_SF (avlMembershipImpl n E_ge) A_SF
      (avlMembershipImpl_bound n E_ge) hr_SF havl_rep'
      (hE_SF.symm ▸ votingContractEdges_subset G (votingThreshold n c) F)
      hpre_sub hdisj_ge_lt
  have hEout_G : E_out = preservedEdges id G.edgeFinset (E_lt : Set (Sym2 (Fin n))) :=
    hE_SF ▸ hEout_eq
  have hEout_card : E_out.card ≤ 1024 * (1045 + 2 * c) * n := by
    rw [hEout_G]
    exact (Finset.card_le_card (preservedEdges_votingContract_subset G _ F)).trans hedge_ge
  have hcost_SF' : cost_SF + Φ_SF s_SF' c_SF' ≤ n * (4 * Nat.log 2 n + 4) +
      (1024 * (1045 + 2 * c) * n) * (2 * U_SF + (4 * Nat.log 2 n + 4)) + Φ_SF s_SF c_SF :=
    hcost_SF.trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hedge_ge) _) _)
  refine ⟨E_lt, E_out, s_SF', c_SF', s_CS', c_CS',
    sampleCost + cost_CS + (avlBuild n E_ge.toList).2 + cost_SF,
    votingContractEdges_subset G (votingThreshold n c) F, hEout_G,
    hE_SF'.trans hE_SF, hr_SF', hE_CS'.trans hE_CS, hF_CS', hr_CS',
    ⟨hEout_card, hverts, ⟨hnmc, ?_⟩⟩, ?_⟩
  · have hW' := filter_preservedEdges_and_contractedWeight (E_all := G.edgeFinset) (E_con := E_lt)
      (L := E_out) (F_con := E_lt) (fun _ _ => Iff.rfl)
      (by rw [hEout_G]) (hEout_G ▸ preservedEdges_subset id G.edgeFinset _)
    have hfilt_eq : (E_out.filter fun e =>
        ¬Joins id (E_lt : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2) = E_out :=
      hW'.1.trans hEout_G.symm
    simpa [hfilt_eq] using hW'.2
  · have htot := total_sparsifier_cost_le (n := n) (δ := δ) (c := c) (U_SF := U_SF) (U_CS := U_CS)
    omega

end ConstructingSparsifier

/-! ### Section 4.4: Fully Dynamic Simple Graphs (`theorem:main` & `corollary:ccNMC`) -/

section FullyDynamic

/-- Abstract state of a fully dynamic simple graph on `Fin n`: a loopless finite edge set. -/
@[ext]
structure DynamicGraphState (n : ℕ) where
  /-- Current edge set of the simple graph. -/
  edges : Finset (Sym2 (Fin n))
  /-- No self-loops are present. -/
  loopless : ∀ e ∈ edges, ¬e.IsDiag

namespace DynamicGraphState

/-- Empty dynamic graph on `Fin n`. -/
def empty (n : ℕ) : DynamicGraphState n :=
  ⟨∅, by simp⟩

/-- View a `DynamicGraphState n` as a `SimpleGraph (Fin n)`. -/
def toSimpleGraph {n : ℕ} (G : DynamicGraphState n) : SimpleGraph (Fin n) where
  Adj u v := s(u, v) ∈ G.edges
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => G.loopless s(u, u) h (Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Decidable adjacency for `G.toSimpleGraph`. -/
instance instDecidableRelToSimpleGraph {n : ℕ} (G : DynamicGraphState n) :
    DecidableRel G.toSimpleGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (s(u, v) ∈ G.edges))

/-- The `edgeFinset` of `G.toSimpleGraph` is identically `G.edges`. -/
theorem toSimpleGraph_edgeFinset {n : ℕ} (G : DynamicGraphState n) :
    G.toSimpleGraph.edgeFinset = G.edges := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset]
    rfl

/-- `empty n` corresponds to the empty graph `⊥`. -/
theorem toSimpleGraph_empty (n : ℕ) : (empty n).toSimpleGraph = ⊥ := by
  ext u v; simp [toSimpleGraph, empty]

end DynamicGraphState

/-- Operations on a fully dynamic simple graph on `Fin n`. -/
inductive DynamicGraphOp (n : ℕ) where
  /-- Insert a new non-loop undirected edge `e`. -/
  | insertEdge (e : Sym2 (Fin n))
  /-- Delete an existing undirected edge `e`. -/
  | deleteEdge (e : Sym2 (Fin n))
  deriving DecidableEq

/-- `StateTransitionSpec` for fully dynamic edge insertions and deletions on `Fin n`. -/
@[expose] def dynamicGraphSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := DynamicGraphState n
  Op := DynamicGraphOp n
  Result _ := Unit
  valid G
    | .insertEdge e => ¬e.IsDiag ∧ e ∉ G.edges
    | .deleteEdge e => e ∈ G.edges
  step G
    | .insertEdge e => fun G' _ => G'.edges = Insert.insert e G.edges
    | .deleteEdge e => fun G' _ => G'.edges = G.edges.erase e

/-- Native execution of `dynamicGraphSpec n` on `DynamicAdjSampler n` counting pointer ops. -/
@[expose] def adjSamplerExec (n : ℕ) :
    Execution (dynamicGraphSpec n) (DynamicAdjSampler n) ℕ
  | S, .insertEdge e, (), S', steps =>
    let r := S.insertEdge (edgeEndpoints e).1 (edgeEndpoints e).2
    S' = r.1 ∧ steps = r.2
  | S, .deleteEdge e, (), S', steps =>
    let r := S.deleteEdge (edgeEndpoints e).1 (edgeEndpoints e).2
    S' = r.1 ∧ steps = r.2

/-- Concrete `StateTransitionImpl` of `dynamicGraphSpec n` by `DynamicAdjSampler n`. -/
def adjSamplerImpl (n : ℕ) :
    StateTransitionImpl (dynamicGraphSpec n) (adjSamplerExec n) where
  rep (G : DynamicGraphState n) S := S.Represents G.toSimpleGraph
  total {_ S} o _ _ := by
    cases o with
    | insertEdge e => exact ⟨(), (S.insertEdge _ _).1, (S.insertEdge _ _).2, rfl, rfl⟩
    | deleteEdge e => exact ⟨(), (S.deleteEdge _ _).1, (S.deleteEdge _ _).2, rfl, rfl⟩
  correct {G S o a S' steps} hr hv he := by
    let G₀ : DynamicGraphState n := G
    have hr₀ : S.Represents G₀.toSimpleGraph := hr
    cases o with
    | insertEdge e =>
      rcases he with ⟨rfl, rfl⟩
      have hnd : ¬e.IsDiag := hv.1
      have huv : (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 := by
        intro h
        exact hnd (by rw [← edgeEndpoints_mk e, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      let G' : DynamicGraphState n :=
        ⟨Insert.insert e G₀.edges, fun g hg => by
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact hnd
          · exact G₀.loopless g hg'⟩
      refine ⟨G', rfl, hr₀.insertEdge huv fun a b => ?_⟩
      change s(a, b) ∈ Insert.insert e G₀.edges ↔
        s(a, b) ∈ G₀.edges ∨ s(a, b) = s((edgeEndpoints e).1, (edgeEndpoints e).2)
      rw [edgeEndpoints_mk e, Finset.mem_insert, or_comm]
    | deleteEdge e =>
      rcases he with ⟨rfl, rfl⟩
      have hnd : ¬e.IsDiag := G₀.loopless e hv
      have huv : (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 := by
        intro h
        exact hnd (by rw [← edgeEndpoints_mk e, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      let G' : DynamicGraphState n :=
        ⟨G₀.edges.erase e, fun g hg => G₀.loopless g (Finset.mem_of_mem_erase hg)⟩
      refine ⟨G', rfl, hr₀.deleteEdge huv fun a b => ?_⟩
      change s(a, b) ∈ G₀.edges.erase e ↔
        s(a, b) ∈ G₀.edges ∧ s(a, b) ≠ s((edgeEndpoints e).1, (edgeEndpoints e).2)
      rw [edgeEndpoints_mk e, Finset.mem_erase, and_comm]

/-- Representation characterization for `adjSamplerImpl`. -/
theorem adjSamplerImpl_rep_iff {n : ℕ} (G : DynamicGraphState n) (S : DynamicAdjSampler n) :
    (adjSamplerImpl n).rep G S ↔ S.Represents G.toSimpleGraph := by
  unfold adjSamplerImpl; rfl

/-- `DynamicAdjSampler.empty n` represents `DynamicGraphState.empty n`. -/
theorem adjSamplerImpl_rep_empty (n : ℕ) :
    (adjSamplerImpl n).rep (DynamicGraphState.empty n) (DynamicAdjSampler.empty n) := by
  rw [adjSamplerImpl_rep_iff]
  have hbot : (DynamicGraphState.empty n).toSimpleGraph = ⊥ :=
    DynamicGraphState.toSimpleGraph_empty n
  have h := DynamicAdjSampler.Represents.empty n
  convert h using 1

/-- `adjSamplerImpl n` handles every edge insertion and deletion in worst-case `≤ 12` steps. -/
theorem adjSamplerImpl_bound (n : ℕ) :
    Bound (adjSamplerImpl n) id (fun _ _ => 12) := by
  intro _ S o _ _ _ _ _ he
  cases o with
  | insertEdge e =>
    rcases he with ⟨_, rfl⟩
    exact S.insertEdge_steps_le _ _
  | deleteEdge e =>
    rcases he with ⟨_, rfl⟩
    exact S.deleteEdge_steps_le _ _

/-- Combined backend specification for `theorem:main`: `(DSF, (DCS, DynamicAdjSampler))`. -/
@[expose] def dynNMCBackendSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  specProd (dsfSpec n) (specProd (dcsSpec n) (dynamicGraphSpec n))

/-- Backend representation invariant: DSF and DCS maintain the exact edge set of `G` (with empty
user forest in DCS) and the adjacency sampler matches `G`. No query randomness is stored. -/
def dynNMCRep {n : ℕ} (G : DynamicGraphState n) (st : (dynNMCBackendSpec n).State) : Prop :=
  st.1.edges = G.edges ∧ st.2.1.edges = G.edges ∧ st.2.1.forest = ∅ ∧ st.2.2 = G

/-- Lockstep update methods of `dynNMCModule`: forward every graph edge update to DSF, DCS, and the
dynamic adjacency sampler (`main.tex:556`). -/
@[expose] def dynNMCMethods {n : ℕ} :
    (o : DynamicGraphOp n) → (dynNMCBackendSpec n).Client Unit
  | .insertEdge e => do
    let _ ← (dynNMCBackendSpec n).call (.inl (.insert e))
    let _ ← (dynNMCBackendSpec n).call (.inr (.inl (.insertG e)))
    let _ ← (dynNMCBackendSpec n).call (.inr (.inr (.insertEdge e)))
    pure ()
  | .deleteEdge e => do
    let _ ← (dynNMCBackendSpec n).call (.inl (.delete e))
    let _ ← (dynNMCBackendSpec n).call (.inr (.inl (.deleteG e)))
    let _ ← (dynNMCBackendSpec n).call (.inr (.inr (.deleteEdge e)))
    pure ()

/-- Evaluation of `dynNMCMethods` on `insertEdge`. -/
theorem dynNMCMethods_insertEdge {n : ℕ} (e : Sym2 (Fin n)) :
    dynNMCMethods (.insertEdge e) = (do
      let _ ← (dynNMCBackendSpec n).call (.inl (.insert e))
      let _ ← (dynNMCBackendSpec n).call (.inr (.inl (.insertG e)))
      let _ ← (dynNMCBackendSpec n).call (.inr (.inr (.insertEdge e)))
      pure ()) := rfl

/-- Evaluation of `dynNMCMethods` on `deleteEdge`. -/
theorem dynNMCMethods_deleteEdge {n : ℕ} (e : Sym2 (Fin n)) :
    dynNMCMethods (.deleteEdge e) = (do
      let _ ← (dynNMCBackendSpec n).call (.inl (.delete e))
      let _ ← (dynNMCBackendSpec n).call (.inr (.inl (.deleteG e)))
      let _ ← (dynNMCBackendSpec n).call (.inr (.inr (.deleteEdge e)))
      pure ()) := rfl

private theorem dynNMC_clientRun_call_bind {n : ℕ} {β : Type}
    {st st' : (dynNMCBackendSpec n).State} {o : (dynNMCBackendSpec n).Op}
    {k : (dynNMCBackendSpec n).Result o → (dynNMCBackendSpec n).Client β} {b : β}
    {tr : (dynNMCBackendSpec n).Transcript}
    (h : (dynNMCBackendSpec n).ClientRun st
      ((dynNMCBackendSpec n).call o >>= k) b st' tr) :
    ∃ (a : (dynNMCBackendSpec n).Result o) (st₁ : (dynNMCBackendSpec n).State)
      (tr₁ : (dynNMCBackendSpec n).Transcript),
      (dynNMCBackendSpec n).step st o st₁ a ∧
      (dynNMCBackendSpec n).ClientRun st₁ (k a) b st' tr₁ ∧
      tr = ⟨o, a, st₁⟩ :: tr₁ := by
  obtain ⟨a, st₁, tr₀, tr₁, hcall, hk, rfl⟩ := StateTransitionSpec.clientRun_bind_iff.mp h
  cases hcall with
  | liftBind =>
    rename_i hstep hrest
    cases hrest
    exact ⟨a, st₁, tr₁, hstep, hk, rfl⟩

/-- Semantic `Module` lifting `(DSF, DCS, DynamicAdjSampler)` to `dynamicGraphSpec n`. -/
def dynNMCModule (n : ℕ) : Module (dynamicGraphSpec n) (dynNMCBackendSpec n) where
  rep := dynNMCRep
  methods := dynNMCMethods
  valid {G st} o hrep hv := by
    obtain ⟨hSF, hCS, hF, hAdj⟩ := hrep
    cases o with
    | insertEdge e =>
      dsimp only [dynNMCMethods]
      refine .liftBind _ _ (by change ¬e.IsDiag ∧ e ∉ st.1.edges; rw [hSF]; exact hv)
        fun st₁ _ ⟨h1SF, h1R⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _
        (by change ¬e.IsDiag ∧ e ∉ st₁.2.1.edges; rw [h1R, hCS]; exact hv)
        fun st₂ _ ⟨_, h2CS, h2Adj⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _
        (by change ¬e.IsDiag ∧ e ∉ st₂.2.2.edges; rw [h2Adj, h1R, hAdj]; exact hv)
        fun _ _ _ => .pure _ _
    | deleteEdge e =>
      dsimp only [dynNMCMethods]
      refine .liftBind _ _ (by change e ∈ st.1.edges; rw [hSF]; exact hv)
        fun st₁ _ ⟨h1SF, h1R⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _ (by change e ∈ st₁.2.1.edges; rw [h1R, hCS]; exact hv)
        fun st₂ _ ⟨_, h2CS, h2Adj⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _ (by change e ∈ st₂.2.2.edges; rw [h2Adj, h1R, hAdj]; exact hv)
        fun _ _ _ => .pure _ _
  correct {G st} o {a st' tr} hrep hv hrun := by
    obtain ⟨hSF, hCS, hF, hAdj⟩ := hrep
    cases o with
    | insertEdge e =>
      dsimp only [dynNMCMethods] at hrun
      obtain ⟨_, st₁, tr₁, ⟨h1SF, h1R⟩, hrun₁, rfl⟩ := dynNMC_clientRun_call_bind hrun
      obtain ⟨_, st₂, tr₂, ⟨h2SF, h2CS, h2Adj⟩, hrun₂, rfl⟩ := dynNMC_clientRun_call_bind hrun₁
      obtain ⟨_, st₃, tr₃, ⟨h3SF, h3CS, h3Adj⟩, hrun₃, rfl⟩ := dynNMC_clientRun_call_bind hrun₂
      cases hrun₃
      refine ⟨st'.2.2, ?_, ?_, ?_, ?_, rfl⟩
      · change st'.2.2.edges = Insert.insert e G.edges
        rw [h3Adj, h2Adj, h1R, hAdj]
      · rw [h3SF, h2SF, h1SF.1, hSF, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.1, h1R, hCS, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.2, h1R, hF]
    | deleteEdge e =>
      dsimp only [dynNMCMethods] at hrun
      obtain ⟨_, st₁, tr₁, ⟨h1SF, h1R⟩, hrun₁, rfl⟩ := dynNMC_clientRun_call_bind hrun
      obtain ⟨_, st₂, tr₂, ⟨h2SF, h2CS, h2Adj⟩, hrun₂, rfl⟩ := dynNMC_clientRun_call_bind hrun₁
      obtain ⟨_, st₃, tr₃, ⟨h3SF, h3CS, h3Adj⟩, hrun₃, rfl⟩ := dynNMC_clientRun_call_bind hrun₂
      cases hrun₃
      refine ⟨st'.2.2, ?_, ?_, ?_, ?_, rfl⟩
      · change st'.2.2.edges = G.edges.erase e
        rw [h3Adj, h2Adj, h1R, hAdj]
      · rw [h3SF, h2SF, h1SF.1, hSF, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.1, h1R, hCS, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.2, h1R, hF]
        simp

/-- Every `dynNMCMethods` update executes three backend calls of total cost `≤ U_SF + U_CS + 12`. -/
theorem dynNMC_cost_le {n U_SF U_CS : ℕ}
    {st st' : (dynNMCBackendSpec n).State} (o : DynamicGraphOp n) {a : Unit}
    {tr : (dynNMCBackendSpec n).Transcript}
    (hrun : (dynNMCBackendSpec n).ClientRun st (dynNMCMethods o) a st' tr) :
    (dynNMCBackendSpec n).totalCostTranscript
      (sumCharge (fun _ _ => U_SF) (sumCharge (fun _ _ => U_CS) (fun _ _ => 12))) st tr ≤
      U_SF + U_CS + 12 := by
  have h1 : ∀ (s : (dynNMCBackendSpec n).State) (x : DSFOp n),
      sumCharge (D := dsfSpec n) (E := specProd (dcsSpec n) (dynamicGraphSpec n))
        (fun _ _ => U_SF) (sumCharge (fun _ _ => U_CS) (fun _ _ => 12)) s (.inl x) = U_SF :=
    fun _ _ => rfl
  have h2 : ∀ (s : (dynNMCBackendSpec n).State) (x : DCSOp n),
      sumCharge (D := dsfSpec n) (E := specProd (dcsSpec n) (dynamicGraphSpec n))
        (fun _ _ => U_SF) (sumCharge (fun _ _ => U_CS) (fun _ _ => 12)) s (.inr (.inl x)) =
        U_CS :=
    fun _ _ => rfl
  have h3 : ∀ (s : (dynNMCBackendSpec n).State) (x : DynamicGraphOp n),
      sumCharge (D := dsfSpec n) (E := specProd (dcsSpec n) (dynamicGraphSpec n))
        (fun _ _ => U_SF) (sumCharge (fun _ _ => U_CS) (fun _ _ => 12)) s (.inr (.inr x)) = 12 :=
    fun _ _ => rfl
  cases o <;> (
    dsimp only [dynNMCMethods] at hrun
    obtain ⟨_, st₁, tr₁, _, hrun₁, rfl⟩ := dynNMC_clientRun_call_bind hrun
    obtain ⟨_, st₂, tr₂, _, hrun₂, rfl⟩ := dynNMC_clientRun_call_bind hrun₁
    obtain ⟨_, st₃, tr₃, _, hrun₃, rfl⟩ := dynNMC_clientRun_call_bind hrun₂
    cases hrun₃
    simp only [StateTransitionSpec.totalCostTranscript, h1, h2, h3]
    omega)

/-- Query-correctness predicate for a worst-case fully dynamic NMC sparsifier structure on `Fin n`
with reliability `c ≥ 1` and query budget `Q_budget`. Every query executes freshly from the current
concrete state `c_cur` (storing no query randomness) and restores the dynamic structure to a valid
representation of the same graph `G`. -/
def SupportsNMCQueryWorstCase {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c Q_budget : ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C} {δ : ℕ},
    R.rep G c_cur → (hδ : 1 ≤ δ) → (hδ_eq : G.toSimpleGraph.minDegree = δ) →
    let hmin : ∀ v : Fin n, δ ≤ G.toSimpleGraph.degree v :=
      fun v => hδ_eq ▸ G.toSimpleGraph.minDegree_le_degree v
    (PMF.iid (twoOutPMF G.toSimpleGraph hδ hmin)
        (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G.toSimpleGraph δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G.toSimpleGraph,
      VotingSparsifierGood G.toSimpleGraph δ c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin n))) (c' : C) (cost : ℕ),
        E_con ⊆ G.edges ∧
        E_out = preservedEdges id G.edges (E_con : Set (Sym2 (Fin n))) ∧
        R.rep G c' ∧
        IsContractedNMCSparsifier G.toSimpleGraph δ c E_con E_out ∧
        cost ≤ Q_budget)

/-- Eliminator for `SupportsNMCQueryWorstCase`. -/
theorem SupportsNMCQueryWorstCase.query {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec} {c Q_budget : ℕ}
    (h : SupportsNMCQueryWorstCase R c Q_budget)
    {G : DynamicGraphState n} {c_cur : C} {δ : ℕ}
    (hr : R.rep G c_cur) (hδ : 1 ≤ δ) (hδ_eq : G.toSimpleGraph.minDegree = δ) :
    let hmin : ∀ v : Fin n, δ ≤ G.toSimpleGraph.degree v :=
      fun v => hδ_eq ▸ G.toSimpleGraph.minDegree_le_degree v
    (PMF.iid (twoOutPMF G.toSimpleGraph hδ hmin)
        (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G.toSimpleGraph δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G.toSimpleGraph,
      VotingSparsifierGood G.toSimpleGraph δ c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin n))) (c' : C) (cost : ℕ),
        E_con ⊆ G.edges ∧
        E_out = preservedEdges id G.edges (E_con : Set (Sym2 (Fin n))) ∧
        R.rep G c' ∧
        IsContractedNMCSparsifier G.toSimpleGraph δ c E_con E_out ∧
        cost ≤ Q_budget) :=
  h hr hδ hδ_eq

/-- Amortized counterpart of `SupportsNMCQueryWorstCase`: queries telescope cleanly with the same
potential `Φ` used by updates. -/
def SupportsNMCQueryAmortized {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec)
    (Φ : DynamicGraphState n → C → ℕ) (c Q_budget : ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C} {δ : ℕ},
    R.rep G c_cur → (hδ : 1 ≤ δ) → (hδ_eq : G.toSimpleGraph.minDegree = δ) →
    let hmin : ∀ v : Fin n, δ ≤ G.toSimpleGraph.degree v :=
      fun v => hδ_eq ▸ G.toSimpleGraph.minDegree_le_degree v
    (PMF.iid (twoOutPMF G.toSimpleGraph hδ hmin)
        (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G.toSimpleGraph δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G.toSimpleGraph,
      VotingSparsifierGood G.toSimpleGraph δ c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin n))) (c' : C) (cost : ℕ),
        E_con ⊆ G.edges ∧
        E_out = preservedEdges id G.edges (E_con : Set (Sym2 (Fin n))) ∧
        R.rep G c' ∧
        IsContractedNMCSparsifier G.toSimpleGraph δ c E_con E_out ∧
        cost + Φ G c' ≤ Q_budget + Φ G c_cur)

/-- Eliminator for `SupportsNMCQueryAmortized`. -/
theorem SupportsNMCQueryAmortized.query {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec}
    {Φ : DynamicGraphState n → C → ℕ} {c Q_budget : ℕ}
    (h : SupportsNMCQueryAmortized R Φ c Q_budget)
    {G : DynamicGraphState n} {c_cur : C} {δ : ℕ}
    (hr : R.rep G c_cur) (hδ : 1 ≤ δ) (hδ_eq : G.toSimpleGraph.minDegree = δ) :
    let hmin : ∀ v : Fin n, δ ≤ G.toSimpleGraph.degree v :=
      fun v => hδ_eq ▸ G.toSimpleGraph.minDegree_le_degree v
    (PMF.iid (twoOutPMF G.toSimpleGraph hδ hmin)
        (votingNumSamples n c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G.toSimpleGraph δ c ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G.toSimpleGraph,
      VotingSparsifierGood G.toSimpleGraph δ c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin n))) (c' : C) (cost : ℕ),
        E_con ⊆ G.edges ∧
        E_out = preservedEdges id G.edges (E_con : Set (Sym2 (Fin n))) ∧
        R.rep G c' ∧
        IsContractedNMCSparsifier G.toSimpleGraph δ c E_con E_out ∧
        cost + Φ G c' ≤ Q_budget + Φ G c_cur) :=
  h hr hδ hδ_eq

private theorem dynNMC_build_worstCase {n c U_SF U_CS : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec n) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS)
    {c₀_SF : C_SF} {c₀_CS : C_CS} {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    (hr₀_SF : R_SF.rep (dsfEmpty n) c₀_SF) (hr₀_CS : R_CS.rep (dcsEmpty n) c₀_CS)
    (B_SF : Bound R_SF w_SF (fun _ _ => U_SF)) (B_CS : Bound R_CS w_CS (fun _ _ => U_CS)) :
    ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
      (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
      R.rep (DynamicGraphState.empty n) c₀ ∧
      Bound R w (fun _ _ => U_SF + U_CS + 12) ∧
      SupportsNMCQueryWorstCase R c
        (sparsifierQueryFactor c n * n * (U_SF + U_CS + 1)) := by
  let R_b := implProd R_SF (implProd R_CS (adjSamplerImpl n))
  let w_b := sumWeight w_SF (sumWeight w_CS id)
  let R := (dynNMCModule n).realize R_b
  let c₀ := (c₀_SF, (c₀_CS, DynamicAdjSampler.empty n))
  have B_b : Bound R_b w_b (sumCharge (fun _ _ => U_SF)
      (sumCharge (fun _ _ => U_CS) (fun _ _ => 12))) :=
    boundProd B_SF (boundProd B_CS (adjSamplerImpl_bound n))
  have B_R : Bound R (total w_b) (fun _ _ => U_SF + U_CS + 12) := by
    intro G c_cur o a c' ts hr hv hm
    obtain ⟨st, hM, hR⟩ := hr
    obtain ⟨st', tr, hrun, _, _, hcost⟩ := B_b.demonic hR ((dynNMCModule n).valid o hM hv) hm
    dsimp only [dynNMCModule] at hrun
    exact hcost.trans (dynNMC_cost_le o hrun)
  have hr₀_b : R_b.rep (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) c₀ :=
    (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_SF,
      (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_CS, adjSamplerImpl_rep_empty n⟩⟩
  have hr₀_R : R.rep (DynamicGraphState.empty n) c₀ :=
    ⟨(dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)), by
      change dynNMCRep _ _
      exact ⟨dsfEmpty_edges n, (dcsEmpty_edges n).1, (dcsEmpty_edges n).2, rfl⟩, hr₀_b⟩
  refine ⟨_, _, _, R, c₀, total w_b, hr₀_R, B_R, ?_⟩
  intro G c_cur δ hr hδ hδ_eq
  obtain ⟨⟨s_SF, s_CS, G_adj⟩, hM_cur, hr_b⟩ := hr
  obtain ⟨hE_SF, hE_CS, hF_CS, hG_eq⟩ : dynNMCRep G (s_SF, (s_CS, G_adj)) := hM_cur
  have hG_adj : G_adj = G := hG_eq
  obtain ⟨hr_SF, hr_rest⟩ := (implProd_rep_iff _ _ _ _).mp hr_b
  obtain ⟨hr_CS, hr_adj⟩ := (implProd_rep_iff _ _ _ _).mp hr_rest
  have hr_adj' : (adjSamplerImpl n).rep G c_cur.2.2 := hG_adj ▸ hr_adj
  have hS_adj : c_cur.2.2.Represents G.toSimpleGraph := (adjSamplerImpl_rep_iff G _).mp hr_adj'
  have hts := theorem_constructing_sparsifier hn hδ hδ_eq hc R_SF R_CS B_SF B_CS
    hr_SF (hE_SF.trans G.toSimpleGraph_edgeFinset.symm)
    hr_CS (hE_CS.trans G.toSimpleGraph_edgeFinset.symm) hF_CS hS_adj
  refine ⟨hts.1, fun ω hgood => ?_⟩
  obtain ⟨E_con, E_out, s_SF', c_SF', s_CS', c_CS', cost, hcon, hout, hESF', hrSF',
    hECS', hFCS', hrCS', hsp, hcost⟩ := hts.2 ω hgood
  rw [G.toSimpleGraph_edgeFinset] at hcon hout hESF' hECS'
  have hr_b' : R_b.rep (s_SF', (s_CS', G)) (c_SF', (c_CS', c_cur.2.2)) :=
    (implProd_rep_iff _ _ _ _).mpr ⟨hrSF', (implProd_rep_iff _ _ _ _).mpr ⟨hrCS', hr_adj'⟩⟩
  have hM' : (dynNMCModule n).rep G (s_SF', (s_CS', G)) := by
    change dynNMCRep _ _
    exact ⟨hESF', hECS', hFCS', rfl⟩
  exact ⟨E_con, E_out, (c_SF', (c_CS', c_cur.2.2)), cost, hcon, hout,
    ⟨(s_SF', (s_CS', G)), hM', hr_b'⟩, hsp, hcost⟩

private theorem dynNMC_build_amortized {n c U_SF U_CS : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec n) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS)
    {c₀_SF : C_SF} {c₀_CS : C_CS} {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    {Φ_SF : DSFState n → C_SF → ℕ} {Φ_CS : DCSState n → C_CS → ℕ}
    (hr₀_SF : R_SF.rep (dsfEmpty n) c₀_SF) (hΦ₀_SF : Φ_SF (dsfEmpty n) c₀_SF = 0)
    (hr₀_CS : R_CS.rep (dcsEmpty n) c₀_CS) (hΦ₀_CS : Φ_CS (dcsEmpty n) c₀_CS = 0)
    (A_SF : Amortized R_SF w_SF Φ_SF (fun _ _ => U_SF))
    (A_CS : Amortized R_CS w_CS Φ_CS (fun _ _ => U_CS)) :
    ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
      (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ)
      (Φ : DynamicGraphState n → C → ℕ),
      R.rep (DynamicGraphState.empty n) c₀ ∧
      Φ (DynamicGraphState.empty n) c₀ = 0 ∧
      Amortized R w Φ (fun _ _ => U_SF + U_CS + 12) ∧
      SupportsNMCQueryAmortized R Φ c
        (sparsifierQueryFactor c n * n * (U_SF + U_CS + 1)) := by
  let R_b := implProd R_SF (implProd R_CS (adjSamplerImpl n))
  let w_b := sumWeight w_SF (sumWeight w_CS id)
  let R := (dynNMCModule n).realize R_b
  let c₀ := (c₀_SF, (c₀_CS, DynamicAdjSampler.empty n))
  let A_adj : Amortized (adjSamplerImpl n) id (fun _ _ => 0) (fun _ _ => 12) :=
    { step := fun hr hv he => by
        obtain ⟨s', hst, hr'⟩ := (adjSamplerImpl n).correct hr hv he
        exact ⟨s', hst, hr', by simpa using adjSamplerImpl_bound n hr hv he⟩ }
  let A_b := amortizedProd A_SF (amortizedProd A_CS A_adj)
  let Φ_b : (dynNMCBackendSpec n).State → C_SF × (C_CS × DynamicAdjSampler n) → ℕ :=
    fun st cc => Φ_SF st.1 cc.1 + (Φ_CS st.2.1 cc.2.1 + 0)
  let Φ := liftPotential (dynNMCModule n) R_b Φ_b
  have A_R : Amortized R (total w_b) Φ (fun _ _ => U_SF + U_CS + 12) :=
    module_amortized_lift (dynNMCModule n) R_b A_b (fun _ _ => U_SF + U_CS + 12)
      fun {_ _} o {_ _ _} _ _ hrun => by
        dsimp only [dynNMCModule] at hrun
        exact dynNMC_cost_le o hrun
  have hr₀_b : R_b.rep (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) c₀ :=
    (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_SF,
      (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_CS, adjSamplerImpl_rep_empty n⟩⟩
  have hM₀ : (dynNMCModule n).rep (DynamicGraphState.empty n)
      (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) := by
    change dynNMCRep _ _
    exact ⟨dsfEmpty_edges n, (dcsEmpty_edges n).1, (dcsEmpty_edges n).2, rfl⟩
  have hΦ₀ : Φ (DynamicGraphState.empty n) c₀ = 0 := by
    have hle := liftPotential_le (dynNMCModule n) R_b Φ_b hM₀ hr₀_b
    dsimp only [Φ, Φ_b, c₀] at hle ⊢
    omega
  refine ⟨_, _, _, R, c₀, total w_b, Φ, ⟨_, hM₀, hr₀_b⟩, hΦ₀, A_R, ?_⟩
  intro G c_cur δ hr hδ hδ_eq
  obtain ⟨⟨s_SF, s_CS, G_adj⟩, hM_cur, hr_b, hΦ_eq⟩ :=
    liftPotential_exists_witness (dynNMCModule n) R_b Φ_b hr
  obtain ⟨hE_SF, hE_CS, hF_CS, hG_eq⟩ : dynNMCRep G (s_SF, (s_CS, G_adj)) := hM_cur
  have hG_adj : G_adj = G := hG_eq
  have hΦ_cur : Φ G c_cur = Φ_SF s_SF c_cur.1 + Φ_CS s_CS c_cur.2.1 := by
    dsimp only [Φ, Φ_b] at hΦ_eq ⊢
    omega
  obtain ⟨hr_SF, hr_rest⟩ := (implProd_rep_iff _ _ _ _).mp hr_b
  obtain ⟨hr_CS, hr_adj⟩ := (implProd_rep_iff _ _ _ _).mp hr_rest
  have hr_adj' : (adjSamplerImpl n).rep G c_cur.2.2 := hG_adj ▸ hr_adj
  have hS_adj : c_cur.2.2.Represents G.toSimpleGraph :=
    (adjSamplerImpl_rep_iff G _).mp hr_adj'
  have hts := theorem_constructing_sparsifier_amortized hn hδ hδ_eq hc R_SF R_CS A_SF A_CS
    hr_SF (hE_SF.trans G.toSimpleGraph_edgeFinset.symm)
    hr_CS (hE_CS.trans G.toSimpleGraph_edgeFinset.symm) hF_CS hS_adj
  refine ⟨hts.1, fun ω hgood => ?_⟩
  obtain ⟨E_con, E_out, s_SF', c_SF', s_CS', c_CS', cost, hcon, hout, hESF', hrSF',
    hECS', hFCS', hrCS', hsp, hcost⟩ := hts.2 ω hgood
  rw [G.toSimpleGraph_edgeFinset] at hcon hout hESF' hECS'
  have hr_b' : R_b.rep (s_SF', (s_CS', G)) (c_SF', (c_CS', c_cur.2.2)) :=
    (implProd_rep_iff _ _ _ _).mpr ⟨hrSF', (implProd_rep_iff _ _ _ _).mpr ⟨hrCS', hr_adj'⟩⟩
  have hM' : (dynNMCModule n).rep G (s_SF', (s_CS', G)) := by
    change dynNMCRep _ _
    exact ⟨hESF', hECS', hFCS', rfl⟩
  have hΦ' : Φ G (c_SF', (c_CS', c_cur.2.2)) ≤ Φ_SF s_SF' c_SF' + Φ_CS s_CS' c_CS' := by
    have hle := liftPotential_le (dynNMCModule n) R_b Φ_b hM' hr_b'
    dsimp only [Φ, Φ_b] at hle ⊢
    omega
  exact ⟨E_con, E_out, (c_SF', (c_CS', c_cur.2.2)), cost, hcon, hout, ⟨_, hM', hr_b'⟩,
    hsp, by dsimp only at hcost; omega⟩

/-- **Main Theorem `theorem:main` (`main.tex`, lines 102–112 and
554–558)**:
For any fully dynamic simple graph on `Fin n` (`n ≥ 2`) and any reliability parameter `c ≥ 1`,
given polylogarithmic Sleator–Tarjan dynamic trees (`T_ST`) and Euler-tour trees (`T_ET`), the
lockstep `(DSF, DCS, DynamicAdjSampler)` data structure answers NMC sparsifier queries w.h.p.
(`≥ 1 - 1 / n ^ c`) with `O_c(n / δ)` vertices and `O_c(n)` edges while storing zero query
randomness across updates, achieving all three regimes:
1. Worst-case `n^{o(1)}` (`IsSubPoly`) update and `n^{1+o(1)}` query (adaptive adversary);
2. Amortized `Õ(1)` (`IsPolyLog`) update and `Õ(n)` query (adaptive adversary, native `Amortized`);
3. Worst-case `Õ(1)` (`IsPolyLog`) update and `Õ(n)` query (oblivious adversary). -/
theorem theorem_main {U_Tree : ℕ → ℕ} (hTreeLog : IsPolyLog U_Tree)
    (T_ST : DynamicTreeFamily U_Tree) (T_ET : EulerTourFamily U_Tree)
    {c : ℕ} (hc : 1 ≤ c) :
    -- (1) Worst-case `n^{o(1)}` update and `n^{1+o(1)}` query (`theorem:main-worst-case-adaptive`)
    (∀ {U_MSF : ℕ → ℕ}, IsSubPoly U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsSubPoly U_upd ∧ IsSubPoly Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Bound R w (fun _ _ => U_upd n) ∧
            SupportsNMCQueryWorstCase R c (Q_fac n * n)) ∧
    -- (2) Amortized `Õ(1)` update and `Õ(n)` query (`theorem:main-amortized-adaptive`)
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFAmortizedFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ)
            (Φ : DynamicGraphState n → C → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Φ (DynamicGraphState.empty n) c₀ = 0 ∧
            Amortized R w Φ (fun _ _ => U_upd n) ∧
            SupportsNMCQueryAmortized R Φ c (Q_fac n * n)) ∧
    -- (3) Worst-case `Õ(1)` update and `Õ(n)` query (`theorem:main-worst-case-oblivious`)
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Bound R w (fun _ _ => U_upd n) ∧
            SupportsNMCQueryWorstCase R c (Q_fac n * n)) := by
  obtain ⟨hR1, hR2, hR3⟩ := lemma_dyn_forest_datastructures hTreeLog T_ST T_ET
  have hqf_pl : IsPolyLog (sparsifierQueryFactor c) := isPolyLog_sparsifierQueryFactor c
  refine ⟨?_, ?_, ?_⟩
  · intro U_MSF hsub M
    obtain ⟨U_CS, U_SF, hCS, hSF, hDCS, hDSF⟩ := hR1 hsub M
    let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
    let Q_fac : ℕ → ℕ := fun n => sparsifierQueryFactor c n * (U_SF n + U_CS n + 1)
    have hU_sp : IsSubPoly U_upd := (hSF.add hCS).add (isPolyLog_const 12).isSubPoly
    have hQ_sp : IsSubPoly Q_fac :=
      hqf_pl.isSubPoly.mul ((hSF.add hCS).add (isPolyLog_const 1).isSubPoly)
    refine ⟨U_upd, Q_fac, hU_sp, hQ_sp, fun {n} hn => ?_⟩
    obtain ⟨_, _, _, R_CS, c₀_CS, w_CS, hr₀_CS, B_CS⟩ := hDCS n
    obtain ⟨_, _, _, R_SF, c₀_SF, w_SF, hr₀_SF, B_SF⟩ := hDSF n
    have hmul : sparsifierQueryFactor c n * n * (U_SF n + U_CS n + 1) = Q_fac n * n := by
      dsimp only [Q_fac]; ring
    rw [← hmul]
    exact dynNMC_build_worstCase hn hc R_SF R_CS hr₀_SF hr₀_CS B_SF B_CS
  · intro U_MSF hpl M
    obtain ⟨U_CS, U_SF, hCS, hSF, hDCS, hDSF⟩ := hR2 hpl M
    let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
    let Q_fac : ℕ → ℕ := fun n => sparsifierQueryFactor c n * (U_SF n + U_CS n + 1)
    have hU_pl : IsPolyLog U_upd := (hSF.add hCS).add (isPolyLog_const 12)
    have hQ_pl : IsPolyLog Q_fac := hqf_pl.mul ((hSF.add hCS).add (isPolyLog_const 1))
    refine ⟨U_upd, Q_fac, hU_pl, hQ_pl, fun {n} hn => ?_⟩
    obtain ⟨_, _, _, R_CS, c₀_CS, w_CS, Φ_CS, hr₀_CS, hΦ₀_CS, A_CS⟩ := hDCS n
    obtain ⟨_, _, _, R_SF, c₀_SF, w_SF, Φ_SF, hr₀_SF, hΦ₀_SF, A_SF⟩ := hDSF n
    have hmul : sparsifierQueryFactor c n * n * (U_SF n + U_CS n + 1) = Q_fac n * n := by
      dsimp only [Q_fac]; ring
    rw [← hmul]
    exact dynNMC_build_amortized hn hc R_SF R_CS hr₀_SF hΦ₀_SF hr₀_CS hΦ₀_CS A_SF A_CS
  · intro U_MSF hpl M
    obtain ⟨U_CS, U_SF, hCS, hSF, hDCS, hDSF⟩ := hR3 hpl M
    let U_upd : ℕ → ℕ := fun n => U_SF n + U_CS n + 12
    let Q_fac : ℕ → ℕ := fun n => sparsifierQueryFactor c n * (U_SF n + U_CS n + 1)
    have hU_pl : IsPolyLog U_upd := (hSF.add hCS).add (isPolyLog_const 12)
    have hQ_pl : IsPolyLog Q_fac := hqf_pl.mul ((hSF.add hCS).add (isPolyLog_const 1))
    refine ⟨U_upd, Q_fac, hU_pl, hQ_pl, fun {n} hn => ?_⟩
    obtain ⟨_, _, _, R_CS, c₀_CS, w_CS, hr₀_CS, B_CS⟩ := hDCS n
    obtain ⟨_, _, _, R_SF, c₀_SF, w_SF, hr₀_SF, B_SF⟩ := hDSF n
    have hmul : sparsifierQueryFactor c n * n * (U_SF n + U_CS n + 1) = Q_fac n * n := by
      dsimp only [Q_fac]; ring
    rw [← hmul]
    exact dynNMC_build_worstCase hn hc R_SF R_CS hr₀_SF hr₀_CS B_SF B_CS

/-! ### Component-local NMC sparsifier (`corollary:ccNMC`, `main.tex:562–567`) -/

/-- Canonical equivalence indexing a finite vertex subset `C : Finset (Fin n)` by `Fin C.card`. -/
noncomputable def compEquiv {n : ℕ} (C : Finset (Fin n)) : Fin C.card ≃ C :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm

/-- Induced simple graph `G[C]` transported to `Fin C.card` via `compEquiv C`. -/
noncomputable def inducedGraphOnFin {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    SimpleGraph (Fin C.card) where
  Adj i j := G.Adj (compEquiv C i).1 (compEquiv C j).1
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun i h => G.loopless.irrefl (compEquiv C i).1 h⟩

/-- Adjacency characterization of `inducedGraphOnFin`. -/
theorem inducedGraphOnFin_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (i j : Fin C.card) :
    (inducedGraphOnFin G C).Adj i j ↔ G.Adj (compEquiv C i).1 (compEquiv C j).1 := by
  unfold inducedGraphOnFin; rfl

/-- Transporting an `IsNMCSparsifier` of `inducedGraphOnFin G C` back through `(compEquiv C).symm`
yields an exact `IsNMCSparsifier` of `inducedWeight (adjWeight G) C`. -/
theorem isNMCSparsifier_transport_comp {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (C : Finset (Fin n)) [DecidableRel (inducedGraphOnFin G C).Adj]
    {U : Type*} [DecidableEq U]
    {π : Fin C.card → U} {W' : U → U → ℕ}
    (hnmc : IsNMCSparsifier (adjWeight (inducedGraphOnFin G C)) π W') :
    IsNMCSparsifier (inducedWeight (adjWeight G) C) (π ∘ (compEquiv C).symm) W' := by
  classical
  let e : C ≃ Fin C.card := (compEquiv C).symm
  have hW_eq : ∀ u v : C,
      inducedWeight (adjWeight G) C u v = adjWeight (inducedGraphOnFin G C) (e u) (e v) := by
    intro u v
    rw [inducedWeight_eq]
    have h1 : (compEquiv C (e u)).1 = u.1 := congrArg Subtype.val ((compEquiv C).apply_symm_apply u)
    have h2 : (compEquiv C (e v)).1 = v.1 := congrArg Subtype.val ((compEquiv C).apply_symm_apply v)
    have hadj_iff : G.Adj u.1 v.1 ↔ (inducedGraphOnFin G C).Adj (e u) (e v) := by
      change G.Adj u.1 v.1 ↔ G.Adj (compEquiv C (e u)).1 (compEquiv C (e v)).1
      rw [h1, h2]
    by_cases h : G.Adj u.1 v.1
    · rw [adjWeight_of_adj h, adjWeight_of_adj (hadj_iff.mp h)]
    · rw [adjWeight_of_not_adj h, adjWeight_of_not_adj (mt hadj_iff.mpr h)]
  have hsdiff_map : ∀ S : Finset C,
      Finset.univ \ S.map e.toEmbedding = (Finset.univ \ S).map e.toEmbedding := by
    intro S; ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun hni => ⟨e.symm i, fun hm => hni ⟨e.symm i, hm, e.apply_symm_apply i⟩,
        e.apply_symm_apply i⟩,
      fun ⟨v, hnv, heq⟩ ⟨w, hw, heq'⟩ => hnv (e.injective (heq'.trans heq.symm) ▸ hw)⟩
  have hcut_eq : ∀ S : Finset C,
      cutWeight (inducedWeight (adjWeight G) C) S =
        cutWeight (adjWeight (inducedGraphOnFin G C)) (S.map e.toEmbedding) := by
    intro S
    rw [cutWeight, cutWeight, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hsdiff_map S, Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ => hW_eq u v
  have hmc_eq : minCut (inducedWeight (adjWeight G) C) =
      minCut (adjWeight (inducedGraphOnFin G C)) := by
    by_cases hC2 : 2 ≤ C.card
    · have hCcard : 2 ≤ Fintype.card C := by rw [Fintype.card_coe]; exact hC2
      have hFcard : 2 ≤ Fintype.card (Fin C.card) := by rw [Fintype.card_fin]; exact hC2
      apply le_antisymm
      · refine (le_minCut_iff hFcard _ _).mpr fun T hT => ?_
        let S := T.map e.symm.toEmbedding
        have hmap : S.map e.toEmbedding = T := by ext i; simp [S, e]
        have hSnt : IsNonTrivialCut S := ⟨hT.1.map, fun huniv => hT.2 (by
          rw [← hmap, huniv]; ext i; simp [e])⟩
        rw [← hmap, ← hcut_eq S]
        exact minCut_le_cutWeight _ hSnt
      · refine (le_minCut_iff hCcard _ _).mpr fun S hS => ?_
        have hTnt : IsNonTrivialCut (S.map e.toEmbedding) := ⟨hS.1.map, fun huniv => hS.2 (by
          ext u
          have hu : e u ∈ S.map e.toEmbedding := huniv ▸ Finset.mem_univ (e u)
          obtain ⟨v, hv, hev⟩ := Finset.mem_map.mp hu
          simpa [e.injective hev] using hv)⟩
        rw [hcut_eq S]
        exact minCut_le_cutWeight _ hTnt
    · have hno1 : ∀ S : Finset C, ¬IsNonTrivialCut S := fun S hS => by
        have h1 := (isNonTrivialCut_iff_card S).mp hS
        rw [Fintype.card_coe] at h1; omega
      have hno2 : ∀ T : Finset (Fin C.card), ¬IsNonTrivialCut T := fun T hT => by
        have h1 := (isNonTrivialCut_iff_card T).mp hT
        rw [Fintype.card_fin] at h1; omega
      have hs1 : {k | ∃ S : Finset C, IsNonTrivialCut S ∧
          cutWeight (inducedWeight (adjWeight G) C) S = k} = ∅ := by
        ext k; simp [hno1]
      have hs2 : {k | ∃ T : Finset (Fin C.card), IsNonTrivialCut T ∧
          cutWeight (adjWeight (inducedGraphOnFin G C)) T = k} = ∅ := by
        ext k; simp [hno2]
      simp [minCut, hs1, hs2]
  refine ⟨⟨hnmc.isContraction.surj.comp e.surjective, hnmc.isContraction.multigraph, ?_⟩, ?_⟩
  · intro a b hab
    rw [hnmc.isContraction.offDiag a b hab]
    have hfilt : ∀ x : U, Finset.univ.filter (fun i : Fin C.card => π i = x) =
        (Finset.univ.filter (fun u : C => (π ∘ e) u = x)).map e.toEmbedding := by
      intro x; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, Function.comp_apply]
      exact ⟨fun h => ⟨e.symm i, by simpa using h, e.apply_symm_apply i⟩,
        fun ⟨u, hu, heu⟩ => heu ▸ hu⟩
    rw [hfilt a, hfilt b, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ => (hW_eq u v).symm
  · intro S hS
    have hSm : IsNonTrivialMinCut (adjWeight (inducedGraphOnFin G C)) (S.map e.toEmbedding) := by
      rw [isNonTrivialMinCut_iff] at hS ⊢
      have hSnt := isNonTrivialVertexCut_iff.mp hS.1
      have hcard_sdiff : (Finset.univ \ S.map e.toEmbedding).card = (Finset.univ \ S).card := by
        rw [hsdiff_map S, Finset.card_map]
      refine ⟨isNonTrivialVertexCut_iff.mpr
        ⟨by rw [Finset.card_map]; exact hSnt.1, by rw [hcard_sdiff]; exact hSnt.2⟩,
        by rw [← hcut_eq S, ← hmc_eq]; exact hS.2⟩
    obtain ⟨B, hB⟩ := hnmc.preserves_nonTrivialMinCut (S.map e.toEmbedding) hSm
    refine ⟨B, ?_⟩
    ext u
    have hu_iff : e u ∈ pullbackCut π B ↔ e u ∈ S.map e.toEmbedding := by rw [hB]
    simp only [mem_pullbackCut, Function.comp_apply, Finset.mem_map,
      Equiv.toEmbedding_apply] at hu_iff ⊢
    rw [hu_iff]
    exact ⟨fun ⟨v, hv, hev⟩ => e.injective hev ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩

/-- **Corollary `corollary:ccNMC` (`main.tex`, lines 562–567)**:
Given a simple graph `G` on `Fin n` and a connected component (or induced subgraph) `C : Finset
(Fin n)` with `n_C = C.card ≥ 2` vertices and induced minimum degree `δ_C ≥ 1`, applying the NMC
sparsifier construction on `C` (indexed by `Fin n_C` via `compEquiv C`) produces w.h.p.
(`≥ 1 - 1 / n_C ^ c`) an NMC sparsifier of `G[C]` (`inducedWeight (adjWeight G) C`) with at most
`2 * (1 + 2048 * (1045 + 2 * c)) * (n_C / δ_C)` vertices and `1024 * (1045 + 2 * c) * n_C` edges,
achieving the same three dynamic regimes as `theorem_main` with `n` replaced by `n_C`. -/
theorem corollary_ccNMC {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (hnC : 2 ≤ C.card) {δ_C : ℕ} (hδ : 1 ≤ δ_C)
    [DecidableRel (inducedGraphOnFin G C).Adj]
    (hδ_eq : (inducedGraphOnFin G C).minDegree = δ_C)
    {c U_SF U_CS : ℕ} (hc : 1 ≤ c)
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec C.card) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec C.card) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec C.card) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec C.card) exec_CS)
    {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    (B_SF : Bound R_SF w_SF (fun _ _ => U_SF))
    (B_CS : Bound R_CS w_CS (fun _ _ => U_CS))
    {s_SF : DSFState C.card} {c_SF : C_SF} (hr_SF : R_SF.rep s_SF c_SF)
    (hE_SF : s_SF.edges = (inducedGraphOnFin G C).edgeFinset)
    {s_CS : DCSState C.card} {c_CS : C_CS} (hr_CS : R_CS.rep s_CS c_CS)
    (hE_CS : s_CS.edges = (inducedGraphOnFin G C).edgeFinset) (hF_CS : s_CS.forest = ∅)
    {S_adj : DynamicAdjSampler C.card} (hS_adj : S_adj.Represents (inducedGraphOnFin G C)) :
    let G_C := inducedGraphOnFin G C
    let hmin : ∀ v : Fin C.card, δ_C ≤ G_C.degree v := fun v => hδ_eq ▸ G_C.minDegree_le_degree v
    (PMF.iid (twoOutPMF G_C hδ hmin) (votingNumSamples C.card c)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G_C δ_C c ω} ≤
      (1 : ℝ≥0∞) / ((C.card ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples C.card c) → TwoOutChoice G_C,
      VotingSparsifierGood G_C δ_C c ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin C.card))) (s_SF' : DSFState C.card) (c_SF' : C_SF)
        (s_CS' : DCSState C.card) (c_CS' : C_CS) (cost : ℕ),
        E_con ⊆ G_C.edgeFinset ∧
        E_out = preservedEdges id G_C.edgeFinset (E_con : Set (Sym2 (Fin C.card))) ∧
        s_SF'.edges = G_C.edgeFinset ∧ R_SF.rep s_SF' c_SF' ∧
        s_CS'.edges = G_C.edgeFinset ∧ s_CS'.forest = ∅ ∧ R_CS.rep s_CS' c_CS' ∧
        E_out.card ≤ 1024 * (1045 + 2 * c) * C.card ∧
        (∀ [Fintype (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin C.card)))))],
          Fintype.card (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin C.card))))) ≤
            2 * (1 + 2048 * (1045 + 2 * c)) * (C.card / δ_C)) ∧
        (∀ [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin C.card)))))],
          IsNMCSparsifier (inducedWeight (adjWeight G) C)
            (contractMap id (E_con : Set (Sym2 (Fin C.card))) ∘ (compEquiv C).symm)
            (contractedWeight id G_C.edgeFinset (E_con : Set (Sym2 (Fin C.card))))) ∧
        cost ≤ sparsifierQueryFactor c C.card * C.card * (U_SF + U_CS + 1)) := by
  classical
  intro G_C hmin
  have hts := theorem_constructing_sparsifier hnC hδ hδ_eq hc R_SF R_CS B_SF B_CS
    hr_SF hE_SF hr_CS hE_CS hF_CS hS_adj
  refine ⟨hts.1, fun ω hgood => ?_⟩
  obtain ⟨E_con, E_out, s_SF', c_SF', s_CS', c_CS', cost, hcon, hout, hESF', hrSF',
    hECS', hFCS', hrCS', hsp, hcost⟩ := hts.2 ω hgood
  exact ⟨E_con, E_out, s_SF', c_SF', s_CS', c_CS', cost, hcon, hout, hESF', hrSF',
    hECS', hFCS', hrCS', hsp.card_edges_le, fun [_] => hsp.card_verts_le,
    fun [_] => isNMCSparsifier_transport_comp C hsp.isNMCSparsifier, hcost⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_main`: instantiating all
three dynamic regimes with the concrete finite-graph families (`families_nonempty`) yields valid
initialized dynamic data structures for every `n ≥ 2` and `c ≥ 1` (e.g., `K₄` on `Fin 4`, `δ = 3`).
-/
theorem theorem_main_nonempty_witness :
    ∃ (U_upd Q_fac : ℕ → ℕ), IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
      ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec 4) C τ)
        (R : StateTransitionImpl (dynamicGraphSpec 4) exec) (c₀ : C) (w : τ → ℕ),
        R.rep (DynamicGraphState.empty 4) c₀ ∧
        Bound R w (fun _ _ => U_upd 4) ∧
        SupportsNMCQueryWorstCase R 1 (Q_fac 4 * 4) := by
  obtain ⟨⟨M_wc⟩, _, ⟨T_ST⟩, ⟨T_ET⟩⟩ := families_nonempty
  obtain ⟨_, _, hR3⟩ := theorem_main (isPolyLog_const 1) T_ST T_ET (c := 1) le_rfl
  obtain ⟨U_upd, Q_fac, hU, hQ, hinst⟩ := hR3 (isPolyLog_const 1) M_wc
  exact ⟨U_upd, Q_fac, hU, hQ, hinst (by omega)⟩

end FullyDynamic

end Papers.arxiv_2509_05157
