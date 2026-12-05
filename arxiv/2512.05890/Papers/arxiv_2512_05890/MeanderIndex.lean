module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Meander Graphs, Cycles, Paths, and Combinatorial Index

This module formalizes the meander simple graph, connected components, cycle and path counts,
combinatorial seaweed index `2c + p`, acyclicity, kernel-reducible component counting via minimum
component representatives, and the Section 1 figure verification (`\frac{5|3}{2|1|2|1|2}`) from
Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with restricted part sizes*
(`arXiv:2512.05890v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.Meander.meanderGraph`,
  `Papers.arxiv_2512_05890.Meander.IsCycleComponent`,
  `Papers.arxiv_2512_05890.Meander.IsPathComponent`: underlying simple graph and cycle/path
  connected-component predicates.
- `Papers.arxiv_2512_05890.Meander.cycleCount`,
  `Papers.arxiv_2512_05890.Meander.pathCount`,
  `Papers.arxiv_2512_05890.Meander.meanderIndex`,
  `Papers.arxiv_2512_05890.Meander.IsAcyclic`: cycle count `c`, path count `p`, index `2c + p`,
  and acyclicity.
- `Papers.arxiv_2512_05890.Meander.reachBool`,
  `Papers.arxiv_2512_05890.Meander.compCycleCount`,
  `Papers.arxiv_2512_05890.Meander.compPathCount`,
  `Papers.arxiv_2512_05890.Meander.compIndex`: kernel-reducible `Bool`/`List` reachability and
  index evaluation, proved equal to `cycleCount`, `pathCount`, and `meanderIndex`.
- `Papers.arxiv_2512_05890.example11Meander`,
  `Papers.arxiv_2512_05890.example_1_1_verification`: verification of `\frac{5|3}{2|1|2|1|2}`.

## Source correspondence

- Section 1 (`lines 117–180`, `214–216`): `Meander.meanderGraph`,
  `Meander.cycleCount`, `Meander.pathCount`, `Meander.meanderIndex`, `example11Meander`,
  `example_1_1_verification`.
- Section 3 (`line 433`): `Meander.IsAcyclic`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Meander graph, connected components, cycles, paths, and combinatorial index -/

/-- Underlying vertex-connectivity simple graph of `M : Meander n`: two distinct nodes `u, v` are
adjacent iff they are paired by an upper arc or by a lower arc. -/
def Meander.meanderGraph {n : ℕ} (M : Meander n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (M.upperArc u = v ∨ M.lowerArc u = v)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hne, hu | hl⟩
    · refine ⟨hne.symm, Or.inl ?_⟩
      rw [← hu, M.upperArc_apply_apply]
    · refine ⟨hne.symm, Or.inr ?_⟩
      rw [← hl, M.lowerArc_apply_apply]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem Meander.meanderGraph_adj {n : ℕ} (M : Meander n) (u v : Fin n) :
    M.meanderGraph.Adj u v ↔ u ≠ v ∧ (M.upperArc u = v ∨ M.lowerArc u = v) := by
  rfl

/-- Decidable adjacency instance for `M.meanderGraph`. -/
instance Meander.instDecidableRelMeanderGraphAdj {n : ℕ} (M : Meander n) :
    DecidableRel M.meanderGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (M.upperArc u = v ∨ M.lowerArc u = v)))

/-- Every node is reachable in `M.meanderGraph` from its upper-arc partner. -/
theorem Meander.reachable_upperArc {n : ℕ} (M : Meander n) (v : Fin n) :
    M.meanderGraph.Reachable v (M.upperArc v) := by
  by_cases hv : v = M.upperArc v
  · rw [← hv]
  · exact SimpleGraph.Adj.reachable ⟨hv, Or.inl rfl⟩

/-- Every node is reachable in `M.meanderGraph` from its lower-arc partner. -/
theorem Meander.reachable_lowerArc {n : ℕ} (M : Meander n) (v : Fin n) :
    M.meanderGraph.Reachable v (M.lowerArc v) := by
  by_cases hv : v = M.lowerArc v
  · rw [← hv]
  · exact SimpleGraph.Adj.reachable ⟨hv, Or.inr rfl⟩

/-- A connected component `C` of `M : Meander n` is a cycle component iff every node in `C` is
incident to both an upper arc (`M.upperArc v ≠ v`) and a lower arc (`M.lowerArc v ≠ v`). -/
def Meander.IsCycleComponent {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) : Prop :=
  ∀ v ∈ C.supp, M.upperArc v ≠ v ∧ M.lowerArc v ≠ v

/-- A connected component `C` of `M : Meander n` is a path component (including an isolated node)
iff some node in `C` lacks an upper arc (`M.upperArc v = v`) or lacks a lower arc
(`M.lowerArc v = v`). -/
def Meander.IsPathComponent {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) : Prop :=
  ∃ v ∈ C.supp, M.upperArc v = v ∨ M.lowerArc v = v

theorem Meander.isCycleComponent_def {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) :
    M.IsCycleComponent C ↔ ∀ v ∈ C.supp, M.upperArc v ≠ v ∧ M.lowerArc v ≠ v := by
  rfl

theorem Meander.isPathComponent_def {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) :
    M.IsPathComponent C ↔ ∃ v ∈ C.supp, M.upperArc v = v ∨ M.lowerArc v = v := by
  rfl

@[simp]
theorem Meander.isPathComponent_iff_not_isCycleComponent {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) :
    M.IsPathComponent C ↔ ¬ M.IsCycleComponent C := by
  rw [Meander.isPathComponent_def, Meander.isCycleComponent_def]
  constructor
  · rintro ⟨v, hv, hu | hl⟩ hcyc
    · exact (hcyc v hv).1 hu
    · exact (hcyc v hv).2 hl
  · intro hnot
    by_contra! h
    exact hnot h

/-- Number `c` of cycles in the meander `M`. -/
noncomputable def Meander.cycleCount {n : ℕ} (M : Meander n) : ℕ := by
  classical
  exact (Finset.univ.filter M.IsCycleComponent).card

/-- Number `p` of paths (including isolated nodes) in the meander `M`. -/
noncomputable def Meander.pathCount {n : ℕ} (M : Meander n) : ℕ := by
  classical
  exact (Finset.univ.filter M.IsPathComponent).card

/-- Combinatorial index `\mathrm{ind}(\frac{\lambda}{\mu}) = 2c + p` of the seaweed algebra
associated to the meander `M`. -/
noncomputable def Meander.meanderIndex {n : ℕ} (M : Meander n) : ℕ :=
  2 * M.cycleCount + M.pathCount

theorem Meander.meanderIndex_def {n : ℕ} (M : Meander n) :
    M.meanderIndex = 2 * M.cycleCount + M.pathCount := by
  rfl

theorem Meander.cycleCount_def {n : ℕ} (M : Meander n)
    [DecidablePred M.IsCycleComponent] :
    M.cycleCount = (Finset.univ.filter M.IsCycleComponent).card := by
  classical
  unfold Meander.cycleCount
  convert rfl

theorem Meander.pathCount_def {n : ℕ} (M : Meander n)
    [DecidablePred M.IsPathComponent] :
    M.pathCount = (Finset.univ.filter M.IsPathComponent).card := by
  classical
  unfold Meander.pathCount
  convert rfl

/-- A meander is acyclic if it contains no cycles. -/
def Meander.IsAcyclic {n : ℕ} (M : Meander n) : Prop :=
  M.cycleCount = 0

theorem Meander.isAcyclic_iff {n : ℕ} {M : Meander n} :
    M.IsAcyclic ↔ M.cycleCount = 0 := by
  rfl

/-- A meander is acyclic iff every connected component is a path component. -/
theorem Meander.isAcyclic_iff_forall_path {n : ℕ} {M : Meander n} :
    M.IsAcyclic ↔ ∀ C : M.meanderGraph.ConnectedComponent, M.IsPathComponent C := by
  classical
  rw [Meander.IsAcyclic, Meander.cycleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Meander.isPathComponent_iff_not_isCycleComponent]

/-- The sum of `M.cycleCount` and `M.pathCount` is the total number of connected components of
`M.meanderGraph`. -/
theorem Meander.cycleCount_add_pathCount {n : ℕ} (M : Meander n) :
    M.cycleCount + M.pathCount = Fintype.card M.meanderGraph.ConnectedComponent := by
  classical
  unfold Meander.cycleCount Meander.pathCount
  simp_rw [Meander.isPathComponent_iff_not_isCycleComponent]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset M.meanderGraph.ConnectedComponent)) M.IsCycleComponent
  simpa using h

/-- Reformulation of `M.meanderIndex` as `card ConnectedComponent + M.cycleCount`. -/
theorem Meander.meanderIndex_eq_card_components_add_cycleCount {n : ℕ} (M : Meander n) :
    M.meanderIndex = Fintype.card M.meanderGraph.ConnectedComponent + M.cycleCount := by
  have h := M.cycleCount_add_pathCount
  have hdef := M.meanderIndex_def
  omega

/-- For an acyclic meander, `M.meanderIndex = M.pathCount`. -/
theorem Meander.meanderIndex_of_isAcyclic {n : ℕ} {M : Meander n} (hM : M.IsAcyclic) :
    M.meanderIndex = M.pathCount := by
  rw [Meander.meanderIndex_def, Meander.isAcyclic_iff.mp hM, Nat.mul_zero, zero_add]

/-! ### Kernel-reducible `Bool`/`List` reachability and minimum-representative counting -/

/-- One step of Boolean arc-neighborhood expansion on `Fin n → Bool`. -/
@[expose] def Meander.stepBool {n : ℕ} (M : Meander n) (f : Fin n → Bool) (v : Fin n) : Bool :=
  f v || f (M.upperArc v) || f (M.lowerArc v)

/-- Kernel-reducible reachability predicate in `M.meanderGraph`. -/
@[expose] def Meander.reachBool {n : ℕ} (M : Meander n) (u : Fin n) : Fin n → Bool :=
  (M.stepBool)^[n] (fun v ↦ v == u)

/-- Kernel-reducible check that `u` is the minimum node of its connected component. -/
@[expose] def Meander.isMinInCompBool {n : ℕ} (M : Meander n) (u : Fin n) : Bool :=
  (List.finRange n).all fun w ↦ !(M.reachBool u w) || decide (u ≤ w)

/-- Kernel-reducible check that every node reachable from `u` has non-trivial upper and lower
arcs. -/
@[expose] def Meander.isCycleAtBool {n : ℕ} (M : Meander n) (u : Fin n) : Bool :=
  (List.finRange n).all fun w ↦
    !(M.reachBool u w) || (decide (M.upperArc w ≠ w) && decide (M.lowerArc w ≠ w))

/-- Kernel-reducible cycle count of `M`. -/
@[expose] def Meander.compCycleCount {n : ℕ} (M : Meander n) : ℕ :=
  (List.finRange n).countP fun u ↦ M.isMinInCompBool u && M.isCycleAtBool u

/-- Kernel-reducible path count of `M`. -/
@[expose] def Meander.compPathCount {n : ℕ} (M : Meander n) : ℕ :=
  (List.finRange n).countP fun u ↦ M.isMinInCompBool u && !(M.isCycleAtBool u)

/-- Kernel-reducible combinatorial index `2 * compCycleCount + compPathCount`. -/
@[expose] def Meander.compIndex {n : ℕ} (M : Meander n) : ℕ :=
  2 * M.compCycleCount + M.compPathCount

theorem Meander.isMinInCompBool_def {n : ℕ} (M : Meander n) (u : Fin n) :
    M.isMinInCompBool u =
      (List.finRange n).all fun w ↦ !(M.reachBool u w) || decide (u ≤ w) :=
  rfl

theorem Meander.isCycleAtBool_def {n : ℕ} (M : Meander n) (u : Fin n) :
    M.isCycleAtBool u =
      (List.finRange n).all fun w ↦
        !(M.reachBool u w) || (decide (M.upperArc w ≠ w) && decide (M.lowerArc w ≠ w)) :=
  rfl

theorem Meander.compCycleCount_def {n : ℕ} (M : Meander n) :
    M.compCycleCount =
      (List.finRange n).countP fun u ↦ M.isMinInCompBool u && M.isCycleAtBool u :=
  rfl

theorem Meander.compPathCount_def {n : ℕ} (M : Meander n) :
    M.compPathCount =
      (List.finRange n).countP fun u ↦ M.isMinInCompBool u && !(M.isCycleAtBool u) :=
  rfl

theorem Meander.compIndex_def {n : ℕ} (M : Meander n) :
    M.compIndex = 2 * M.compCycleCount + M.compPathCount :=
  rfl

private lemma stepBool_mono {n : ℕ} (M : Meander n) (f : Fin n → Bool) (v : Fin n)
    (hv : f v = true) : M.stepBool f v = true := by
  simp [Meander.stepBool, hv]

private lemma reachable_of_iterate_stepBool {n : ℕ} (M : Meander n) (u : Fin n) :
    ∀ (k : ℕ) {v : Fin n},
      (M.stepBool)^[k] (fun x ↦ x == u) v = true → M.meanderGraph.Reachable u v
  | 0, v, hv => by
    simp only [Function.iterate_zero, id_eq, beq_iff_eq] at hv
    rw [hv]
  | k + 1, v, hv => by
    rw [Function.iterate_succ_apply'] at hv
    simp only [Meander.stepBool, Bool.or_eq_true] at hv
    rcases hv with (hv | hu) | hl
    · exact reachable_of_iterate_stepBool M u k hv
    · have hr := reachable_of_iterate_stepBool M u k hu
      have ha := M.reachable_upperArc v
      exact hr.trans ha.symm
    · have hr := reachable_of_iterate_stepBool M u k hl
      have ha := M.reachable_lowerArc v
      exact hr.trans ha.symm

private lemma iterate_eq_of_fix {α : Type*} (g : α → α) {x : α} (hx : g x = x) :
    ∀ m : ℕ, g^[m] x = x
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_eq_of_fix g hx m, hx]

private lemma stepBool_stabilizes {n : ℕ} (M : Meander n) (u : Fin n) :
    M.stepBool (M.reachBool u) = M.reachBool u := by
  let S : ℕ → Finset (Fin n) := fun k ↦
    Finset.univ.filter fun v ↦ (M.stepBool)^[k] (fun x ↦ x == u) v = true
  have hsub : ∀ k, S k ⊆ S (k + 1) := by
    intro k v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [Function.iterate_succ_apply']
    exact stepBool_mono M _ v hv
  have hfn_eq_iff : ∀ k₁ k₂,
      (M.stepBool)^[k₁] (fun x ↦ x == u) = (M.stepBool)^[k₂] (fun x ↦ x == u) ↔ S k₁ = S k₂ := by
    intro k₁ k₂
    constructor
    · intro h
      simp [S, h]
    · intro h
      funext v
      have hv : v ∈ S k₁ ↔ v ∈ S k₂ := by rw [h]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      cases h1 : (M.stepBool)^[k₁] (fun x ↦ x == u) v <;>
        cases h2 : (M.stepBool)^[k₂] (fun x ↦ x == u) v <;> simp_all
  by_contra hne
  have hstrict : ∀ k ≤ n, k + 1 ≤ (S k).card := by
    intro k hk
    induction k with
    | zero =>
      have hu : u ∈ S 0 := by simp [S]
      exact Finset.card_pos.mpr ⟨u, hu⟩
    | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      have ihk := ih (le_of_lt hklt)
      have hneq : S k ≠ S (k + 1) := by
        intro heq
        apply hne
        have hfk : M.stepBool ((M.stepBool)^[k] (fun x ↦ x == u)) =
            (M.stepBool)^[k] (fun x ↦ x == u) := by
          rw [← Function.iterate_succ_apply' M.stepBool k]
          exact (hfn_eq_iff (k + 1) k).mpr heq.symm
        have hn_eq : M.reachBool u = (M.stepBool)^[k] (fun x ↦ x == u) := by
          have hiter : ∀ m, (M.stepBool)^[m + k] (fun x ↦ x == u) =
              (M.stepBool)^[k] (fun x ↦ x == u) := fun m ↦ by
            rw [Function.iterate_add_apply]
            exact iterate_eq_of_fix M.stepBool hfk m
          simpa [Meander.reachBool, Nat.sub_add_cancel (le_of_lt hklt)] using hiter (n - k)
        rw [hn_eq, hfk]
      have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hsub k) hneq)
      omega
  have h1 := hstrict n le_rfl
  have h2 : (S n).card ≤ n := by simpa using Finset.card_le_univ (S n)
  omega

/-- Exact equivalence between `M.reachBool u v = true` and `M.meanderGraph.Reachable u v`. -/
@[simp]
theorem Meander.reachBool_eq_true_iff {n : ℕ} (M : Meander n) (u v : Fin n) :
    M.reachBool u v = true ↔ M.meanderGraph.Reachable u v := by
  constructor
  · exact reachable_of_iterate_stepBool M u n
  · intro hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl =>
      have h0 : ∀ k, (M.stepBool)^[k] (fun x ↦ x == u) u = true := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact stepBool_mono M _ u ih
      exact h0 n
    | @tail b c _ hadj ih =>
      have hstab := congr_fun (stepBool_stabilizes M u) c
      rw [← hstab]
      rcases hadj with ⟨_, hu | hl⟩
      · have hu' : M.upperArc c = b := by rw [← hu, M.upperArc_apply_apply]
        simp only [Meander.stepBool, Bool.or_eq_true]
        exact Or.inl (Or.inr (by rwa [hu']))
      · have hl' : M.lowerArc c = b := by rw [← hl, M.lowerArc_apply_apply]
        simp only [Meander.stepBool, Bool.or_eq_true]
        exact Or.inr (by rwa [hl'])

/-- Computable decidability of reachability in `M.meanderGraph`. -/
instance Meander.instDecidableRelReachable {n : ℕ} (M : Meander n) :
    DecidableRel M.meanderGraph.Reachable :=
  fun u v ↦ decidable_of_iff (M.reachBool u v = true) (M.reachBool_eq_true_iff u v)

private lemma isMinInCompBool_eq_true_iff {n : ℕ} (M : Meander n) (u : Fin n) :
    M.isMinInCompBool u = true ↔ ∀ w : Fin n, M.meanderGraph.Reachable u w → u ≤ w := by
  simp only [Meander.isMinInCompBool, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h w hr
    rcases h w with hfalse | hle
    · rw [← M.reachBool_eq_true_iff] at hr
      rw [hfalse] at hr
      contradiction
    · exact hle
  · intro h w
    by_cases hr : M.reachBool u w = true
    · exact Or.inr (h w ((M.reachBool_eq_true_iff u w).mp hr))
    · simp [hr]

private lemma isCycleAtBool_eq_true_iff {n : ℕ} (M : Meander n) (u : Fin n) :
    M.isCycleAtBool u = true ↔
      M.IsCycleComponent (M.meanderGraph.connectedComponentMk u) := by
  simp only [Meander.isCycleAtBool, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    Meander.isCycleComponent_def, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h w hwu
    have huw : M.reachBool u w = true := (M.reachBool_eq_true_iff u w).mpr hwu.symm
    rcases h w with hfalse | hboth
    · rw [hfalse] at huw
      contradiction
    · exact hboth
  · intro h w
    by_cases hr : M.reachBool u w = true
    · exact Or.inr (h w ((M.reachBool_eq_true_iff u w).mp hr).symm)
    · simp [hr]

private lemma countP_nodup_eq_card_toFinset_filter {α : Type*} [DecidableEq α] (p : α → Bool) :
    ∀ {L : List α}, L.Nodup →
      L.countP p = (L.toFinset.filter fun u ↦ p u = true).card
  | [], _ => by simp
  | a :: as, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    rw [countP_nodup_eq_card_toFinset_filter p hnd']
    by_cases hpa : p a = true
    · have hnot : a ∉ as.toFinset.filter fun u ↦ p u = true := by
        rw [Finset.mem_filter, List.mem_toFinset]
        exact fun h ↦ ha h.1
      simp [hpa, Finset.card_insert_of_notMem hnot]
    · simp [hpa]

private lemma countP_finRange_eq_card_filter {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun u : Fin n ↦ p u = true).card := by
  rw [countP_nodup_eq_card_toFinset_filter p (List.nodup_finRange n)]
  have huniv : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext u
    simp
  rw [huniv]

private noncomputable def compMinNode {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) : Fin n := by
  classical
  let S := Finset.univ.filter fun w : Fin n ↦ w ∈ C.supp
  have hne : S.Nonempty := by
    rcases C.nonempty_supp with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  exact S.min' hne

private lemma compMinNode_mem_supp {n : ℕ} (M : Meander n)
    (C : M.meanderGraph.ConnectedComponent) : compMinNode M C ∈ C.supp := by
  classical
  let S := Finset.univ.filter fun w : Fin n ↦ w ∈ C.supp
  have hne : S.Nonempty := by
    rcases C.nonempty_supp with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hm : compMinNode M C ∈ S := Finset.min'_mem S hne
  exact (Finset.mem_filter.mp hm).2

private lemma compMinNode_mk {n : ℕ} (M : Meander n) (C : M.meanderGraph.ConnectedComponent) :
    M.meanderGraph.connectedComponentMk (compMinNode M C) = C := by
  simpa using compMinNode_mem_supp M C

private lemma compMinNode_le {n : ℕ} (M : Meander n) (C : M.meanderGraph.ConnectedComponent)
    {w : Fin n} (hw : w ∈ C.supp) : compMinNode M C ≤ w := by
  classical
  let S := Finset.univ.filter fun x : Fin n ↦ x ∈ C.supp
  have hwS : w ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hw
  exact Finset.min'_le S w hwS

/-- `M.cycleCount` agrees with the kernel-reducible `M.compCycleCount`. -/
theorem Meander.cycleCount_eq_compCycleCount {n : ℕ} (M : Meander n) :
    M.cycleCount = M.compCycleCount := by
  classical
  unfold Meander.cycleCount Meander.compCycleCount
  rw [countP_finRange_eq_card_filter]
  apply Finset.card_bij (fun C _ ↦ compMinNode M C)
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hC ⊢
    refine ⟨(isMinInCompBool_eq_true_iff M _).mpr ?_, ?_⟩
    · intro w hr
      apply compMinNode_le M C
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← compMinNode_mk M C,
        SimpleGraph.ConnectedComponent.eq]
      exact hr.symm
    · rw [isCycleAtBool_eq_true_iff, compMinNode_mk M C]
      exact hC
  · intro C₁ _ C₂ _ h12
    rw [← compMinNode_mk M C₁, ← compMinNode_mk M C₂, h12]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu
    let C := M.meanderGraph.connectedComponentMk u
    refine ⟨C, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isCycleAtBool_eq_true_iff M u).mp hu.2
    · apply le_antisymm
      · exact compMinNode_le M C (by simp [C])
      · apply (isMinInCompBool_eq_true_iff M u).mp hu.1
        have hm := compMinNode_mem_supp M C
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hm
        exact hm.symm

/-- `M.pathCount` agrees with the kernel-reducible `M.compPathCount`. -/
theorem Meander.pathCount_eq_compPathCount {n : ℕ} (M : Meander n) :
    M.pathCount = M.compPathCount := by
  classical
  unfold Meander.pathCount Meander.compPathCount
  rw [countP_finRange_eq_card_filter]
  apply Finset.card_bij (fun C _ ↦ compMinNode M C)
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      Bool.not_eq_true'] at hC ⊢
    refine ⟨(isMinInCompBool_eq_true_iff M _).mpr ?_, ?_⟩
    · intro w hr
      apply compMinNode_le M C
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← compMinNode_mk M C,
        SimpleGraph.ConnectedComponent.eq]
      exact hr.symm
    · by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      rw [isCycleAtBool_eq_true_iff, compMinNode_mk M C] at htrue
      exact (M.isPathComponent_iff_not_isCycleComponent C).mp hC htrue
  · intro C₁ _ C₂ _ h12
    rw [← compMinNode_mk M C₁, ← compMinNode_mk M C₂, h12]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      Bool.not_eq_true'] at hu
    let C := M.meanderGraph.connectedComponentMk u
    refine ⟨C, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Meander.isPathComponent_iff_not_isCycleComponent]
      intro hcyc
      have htrue := (isCycleAtBool_eq_true_iff M u).mpr hcyc
      rw [hu.2] at htrue
      contradiction
    · apply le_antisymm
      · exact compMinNode_le M C (by simp [C])
      · apply (isMinInCompBool_eq_true_iff M u).mp hu.1
        have hm := compMinNode_mem_supp M C
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hm
        exact hm.symm

/-- `M.meanderIndex` agrees with the kernel-reducible `M.compIndex`. -/
theorem Meander.meanderIndex_eq_compIndex {n : ℕ} (M : Meander n) :
    M.meanderIndex = M.compIndex := by
  rw [Meander.meanderIndex_def, Meander.compIndex, M.cycleCount_eq_compCycleCount,
    M.pathCount_eq_compPathCount]

/-- Computable characterization of `M.IsAcyclic` via `M.compCycleCount = 0`. -/
theorem Meander.isAcyclic_iff_compCycleCount_eq_zero {n : ℕ} {M : Meander n} :
    M.IsAcyclic ↔ M.compCycleCount = 0 := by
  rw [Meander.isAcyclic_iff, M.cycleCount_eq_compCycleCount]

@[simp]
theorem Meander.cycleCount_zero (M : Meander 0) : M.cycleCount = 0 := by
  rw [M.cycleCount_eq_compCycleCount]
  rfl

@[simp]
theorem Meander.pathCount_zero (M : Meander 0) : M.pathCount = 0 := by
  rw [M.pathCount_eq_compPathCount]
  rfl

@[simp]
theorem Meander.meanderIndex_zero (M : Meander 0) : M.meanderIndex = 0 := by
  simp [Meander.meanderIndex_def]

/-- Every nonempty meander (`1 ≤ n`) has strictly positive index (`1 ≤ M.meanderIndex`). -/
theorem Meander.one_le_meanderIndex {n : ℕ} (M : Meander n) (hn : 1 ≤ n) :
    1 ≤ M.meanderIndex := by
  classical
  rw [M.meanderIndex_eq_card_components_add_cycleCount]
  have hne : Nonempty M.meanderGraph.ConnectedComponent :=
    ⟨M.meanderGraph.connectedComponentMk ⟨0, hn⟩⟩
  have hpos : 0 < Fintype.card M.meanderGraph.ConnectedComponent := Fintype.card_pos
  omega

/-- Upper bound `M.meanderIndex ≤ n`: each cycle component has at least two distinct nodes (its
minimum node `u` and `M.upperArc u > u`) and each path component has at least one node. -/
theorem Meander.meanderIndex_le {n : ℕ} (M : Meander n) :
    M.meanderIndex ≤ n := by
  classical
  rw [M.meanderIndex_eq_compIndex, Meander.compIndex, Meander.compCycleCount,
    Meander.compPathCount, countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
  set Cmin := Finset.univ.filter fun u : Fin n ↦
    (M.isMinInCompBool u && M.isCycleAtBool u) = true
  set Pmin := Finset.univ.filter fun u : Fin n ↦
    (M.isMinInCompBool u && !(M.isCycleAtBool u)) = true
  let Cpartner := Cmin.image M.upperArc
  have hdisj_CP : Disjoint Cmin Pmin := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    cases M.isMinInCompBool u <;> cases M.isCycleAtBool u <;> simp_all
  have hnotMem_min : ∀ u ∈ Cmin, ¬ M.isMinInCompBool (M.upperArc u) = true := by
    intro u hu hmin_partner
    simp only [Cmin, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu
    have hne : M.upperArc u ≠ u :=
      (((isCycleAtBool_eq_true_iff M u).mp hu.2) u (by simp)).1
    have hle1 : u ≤ M.upperArc u :=
      (isMinInCompBool_eq_true_iff M u).mp hu.1 _ (M.reachable_upperArc u)
    have hle2 : M.upperArc u ≤ u :=
      (isMinInCompBool_eq_true_iff M (M.upperArc u)).mp hmin_partner u
        (M.reachable_upperArc u).symm
    exact hne (le_antisymm hle2 hle1)
  have hdisj_CC : Disjoint Cmin Cpartner := by
    rw [Finset.disjoint_left]
    intro v hv_min hv_img
    rcases Finset.mem_image.mp hv_img with ⟨u, hu, rfl⟩
    have hm : M.isMinInCompBool (M.upperArc u) = true := by
      simp only [Cmin, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv_min
      exact hv_min.1
    exact hnotMem_min u hu hm
  have hdisj_PC : Disjoint Pmin Cpartner := by
    rw [Finset.disjoint_left]
    intro v hv_p hv_img
    rcases Finset.mem_image.mp hv_img with ⟨u, hu, rfl⟩
    have hm : M.isMinInCompBool (M.upperArc u) = true := by
      simp only [Pmin, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv_p
      exact hv_p.1
    exact hnotMem_min u hu hm
  have hcard_partner : Cpartner.card = Cmin.card :=
    Finset.card_image_of_injective Cmin M.upperArc.injective
  have hunion : (Cmin ∪ Cpartner ∪ Pmin).card ≤ n := by
    simpa using Finset.card_le_univ (Cmin ∪ Cpartner ∪ Pmin)
  have hdisj_union : Disjoint (Cmin ∪ Cpartner) Pmin :=
    Finset.disjoint_union_left.mpr ⟨hdisj_CP, hdisj_PC.symm⟩
  rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_union_of_disjoint hdisj_CC,
    hcard_partner] at hunion
  omega

/-- Graph isomorphism between `M.meanderGraph` and `M.swap.meanderGraph`. -/
def Meander.swapGraphIso {n : ℕ} (M : Meander n) : M.meanderGraph ≃g M.swap.meanderGraph where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by
    simp [Meander.meanderGraph_adj, or_comm]

@[simp]
theorem Meander.reachBool_swap {n : ℕ} (M : Meander n) (u v : Fin n) :
    M.swap.reachBool u v = M.reachBool u v := by
  have hiff : M.swap.reachBool u v = true ↔ M.reachBool u v = true := by
    rw [M.swap.reachBool_eq_true_iff, M.reachBool_eq_true_iff]
    exact ⟨fun h ↦ (SimpleGraph.Iso.reachable_iff (φ := M.swapGraphIso)).mp h,
      fun h ↦ (SimpleGraph.Iso.reachable_iff (φ := M.swapGraphIso)).mpr h⟩
  cases h1 : M.swap.reachBool u v <;> cases h2 : M.reachBool u v <;> simp_all

private lemma isCycleAtBool_swap {n : ℕ} (M : Meander n) (u : Fin n) :
    M.swap.isCycleAtBool u = M.isCycleAtBool u := by
  unfold Meander.isCycleAtBool
  congr 1
  funext w
  rw [M.reachBool_swap, M.swap_upperArc, M.swap_lowerArc, Bool.and_comm]

@[simp]
theorem Meander.cycleCount_swap {n : ℕ} (M : Meander n) :
    M.swap.cycleCount = M.cycleCount := by
  rw [M.swap.cycleCount_eq_compCycleCount, M.cycleCount_eq_compCycleCount]
  unfold Meander.compCycleCount
  congr 1
  funext u
  have hmin : M.swap.isMinInCompBool u = M.isMinInCompBool u := by
    simp [Meander.isMinInCompBool]
  rw [hmin, isCycleAtBool_swap]

@[simp]
theorem Meander.pathCount_swap {n : ℕ} (M : Meander n) :
    M.swap.pathCount = M.pathCount := by
  rw [M.swap.pathCount_eq_compPathCount, M.pathCount_eq_compPathCount]
  unfold Meander.compPathCount
  congr 1
  funext u
  have hmin : M.swap.isMinInCompBool u = M.isMinInCompBool u := by
    simp [Meander.isMinInCompBool]
  rw [hmin, isCycleAtBool_swap]

@[simp]
theorem Meander.meanderIndex_swap {n : ℕ} (M : Meander n) :
    M.swap.meanderIndex = M.meanderIndex := by
  simp [Meander.meanderIndex_def]

@[simp]
theorem Meander.isAcyclic_swap_iff {n : ℕ} (M : Meander n) :
    M.swap.IsAcyclic ↔ M.IsAcyclic := by
  simp [Meander.IsAcyclic]

@[simp]
theorem Meander.cycleCount_cast {m n : ℕ} (M : Meander m) (hmn : m = n) :
    (M.cast hmn).cycleCount = M.cycleCount := by
  subst hmn
  rw [M.cast_rfl]

@[simp]
theorem Meander.pathCount_cast {m n : ℕ} (M : Meander m) (hmn : m = n) :
    (M.cast hmn).pathCount = M.pathCount := by
  subst hmn
  rw [M.cast_rfl]

@[simp]
theorem Meander.meanderIndex_cast {m n : ℕ} (M : Meander m) (hmn : m = n) :
    (M.cast hmn).meanderIndex = M.meanderIndex := by
  subst hmn
  rw [M.cast_rfl]

/-! ### Verification of Section 1 Example (`\frac{5|3}{2|1|2|1|2}`, Figure 1) -/

/-- Upper composition `5 | 3` of `8` in Figure 1. -/
@[expose] def example11Upper : Composition 8 :=
  compOfList [5, 3] (by decide)

/-- Lower composition `2 | 1 | 2 | 1 | 2` of `8` in Figure 1. -/
@[expose] def example11Lower : Composition 8 :=
  compOfList [2, 1, 2, 1, 2] (by decide)

/-- The meander `\frac{5|3}{2|1|2|1|2}` of length `8` in Figure 1. -/
@[expose] def example11Meander : Meander 8 :=
  ⟨example11Upper, example11Lower⟩

/-- Concrete verification of the Section 1 example (`lines 129–180`):
the meander `\frac{5|3}{2|1|2|1|2}` has `1` cycle (`0–4–3–1–0`), `2` paths (`2` isolated and
`5–7–6`), and index `4`. -/
theorem example_1_1_verification :
    example11Meander.cycleCount = 1 ∧
      example11Meander.pathCount = 2 ∧
      example11Meander.meanderIndex = 4 := by
  rw [example11Meander.cycleCount_eq_compCycleCount,
    example11Meander.pathCount_eq_compPathCount,
    example11Meander.meanderIndex_eq_compIndex]
  decide

end Papers.arxiv_2512_05890
end
