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

public import Papers.arxiv_2512_20180.ApplicationsGP2P
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Parameterized Steiner Tree Algorithms (All-Subsets Dreyfus–Wagner DP)

Self-contained exact parameterized Steiner tree DP and combinatorial bounds used in Sections 5–6
(`main.tex:950-1166`) of `arXiv:2512.20180`:

* **Steiner spanning subgraphs and minimal trees**: `IsSteinerSpanning`, `IsOptimalSteinerTree`,
  existence of inclusion-minimal optimal Steiner trees, tree structure and edge-count bound
  (`H.card < |V|`), and branch-splitting of minimal Steiner trees (`minimal_steiner_split`).
* **All-subsets terminal-avoiding Dreyfus–Wagner DP (`dwAvoidCost`)**: computes exact minimum
  Steiner tree costs in `G \ (T \ S)` for all nonempty `S ⊆ T` simultaneously for arbitrary
  nonnegative real edge weights in `O(|V| · 3^τ + |V|^2 · 2^τ)` DP transitions (`dwAvoidCost_sound`,
  `dwAvoidCost_complete`, `dw_ops_bound`).
* **Combinatorial running-time identities**: `sum_choose_mul_two_pow` (`main.tex:963`),
  `sum_powerset_two_pow`, and `two_pow_add_le_three_pow` (`main.tex:1129-1130`).

## Main definitions

* `IsSteinerSpanning`, `IsOptimalSteinerTree`: feasible and minimum-cost Steiner subgraphs.
* `optLE`, `optAdd`, `optMin`, `optMinFinset`: `Option ℝ` extended-real arithmetic (`none = ∞`).
* `avoidDist`, `dwAvoidCost`, `dwSteinerCost`: terminal-avoiding all-subsets Dreyfus–Wagner DP.

## Main results

* `exists_minimal_optimal_steinerTree`, `minimal_steinerSpanning_isTree`.
* `dwAvoidCost_sound`, `dwAvoidCost_complete`, `dwSteinerCost_spec`, `dw_ops_bound`.
* `sum_choose_mul_two_pow`, `sum_powerset_two_pow`, `two_pow_add_le_three_pow`.
-/

namespace Papers.arxiv_2512_20180

public section

section CombinatorialBounds

/-- Binomial identity (`main.tex:963`): `∑_{k=1}^τ (τ choose k) · 2^k = 3^τ - 1`. -/
theorem sum_choose_mul_two_pow (τ : ℕ) :
    ∑ k ∈ Finset.Icc 1 τ, τ.choose k * 2 ^ k = 3 ^ τ - 1 := by
  have hbin : ∑ k ∈ Finset.range (τ + 1), τ.choose k * 2 ^ k = 3 ^ τ := by
    have h := add_pow (2 : ℕ) 1 τ
    simp only [one_pow, mul_one] at h
    rw [show (2 + 1 : ℕ) = 3 by norm_num] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => by simp only [Nat.cast_id]; ring
  have hsplit : Finset.range (τ + 1) = insert 0 (Finset.Icc 1 τ) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 τ := by simp
  rw [hsplit, Finset.sum_insert h0] at hbin
  simp only [Nat.choose_zero_right, pow_zero, mul_one] at hbin
  omega

/-- Subset-pair identity: `∑_{S ⊆ T} 2^{|S|} = 3^{|T|}`. -/
theorem sum_powerset_two_pow {α : Type*} (T : Finset α) :
    ∑ S ∈ T.powerset, 2 ^ S.card = 3 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h2 : ∑ x ∈ s.powerset, 2 ^ (insert a x).card = 2 * ∑ x ∈ s.powerset, 2 ^ x.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ']
        rw [h2, ih, Finset.card_insert_of_notMem ha, pow_succ']
        omega
      · intro x hx y hy hEq
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun u => u.erase a) hEq
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx₂
      exact ha (Finset.mem_powerset.mp hx₁ (Finset.mem_insert_self a y))

/-- Whenever `2 * p ≤ τ` (`main.tex:1129-1130`), `2 ^ (2 * (p + τ)) ≤ 3 ^ (2 * τ)` (equivalently
`2^{p + τ} ≤ 3^τ`, since `8^τ ≤ 9^τ`). -/
theorem two_pow_add_le_three_pow {p τ : ℕ} (h : 2 * p ≤ τ) :
    2 ^ (2 * (p + τ)) ≤ 3 ^ (2 * τ) := by
  calc 2 ^ (2 * (p + τ))
      ≤ 2 ^ (3 * τ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ 3) ^ τ := by rw [pow_mul]
    _ ≤ (3 ^ 2) ^ τ := Nat.pow_le_pow_left (by norm_num) τ
    _ = 3 ^ (2 * τ) := by rw [← pow_mul]

end CombinatorialBounds

section OptionRealArithmetic

/-- Extended-real ordering on `Option ℝ` where `none` represents `+∞`. -/
def optLE : Option ℝ → Option ℝ → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Extended-real addition on `Option ℝ` (`none` is absorbing `+∞`). -/
def optAdd : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (a + b)
  | _, _ => none

/-- Extended-real minimum on `Option ℝ`. -/
noncomputable def optMin : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

theorem optLE_refl (x : Option ℝ) : optLE x x := by
  cases x <;> simp [optLE]

theorem optLE_trans {x y z : Option ℝ} (h1 : optLE x y) (h2 : optLE y z) : optLE x z := by
  cases x <;> cases y <;> cases z <;> simp_all [optLE]
  linarith

theorem optLE_antisymm {x y : Option ℝ} (h1 : optLE x y) (h2 : optLE y x) : x = y := by
  cases x <;> cases y <;> simp_all [optLE]
  linarith

theorem optAdd_mono {x₁ x₂ y₁ y₂ : Option ℝ} (hx : optLE x₁ x₂) (hy : optLE y₁ y₂) :
    optLE (optAdd x₁ y₁) (optAdd x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all [optLE, optAdd]
  linarith

theorem optAdd_le_assoc {a b c d : Option ℝ} (h : optLE b (optAdd c d)) :
    optLE (optAdd a b) (optAdd (optAdd a c) d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [optLE, optAdd]
  linarith

theorem optMin_comm (x y : Option ℝ) : optMin x y = optMin y x := by
  cases x <;> cases y <;> simp [optMin, min_comm]

theorem optMin_assoc (x y z : Option ℝ) : optMin (optMin x y) z = optMin x (optMin y z) := by
  cases x <;> cases y <;> cases z <;> simp [optMin, min_assoc]

theorem optMin_le_left (x y : Option ℝ) : optLE (optMin x y) x := by
  cases x <;> cases y <;> simp [optMin, optLE]

theorem optMin_le_right (x y : Option ℝ) : optLE (optMin x y) y := by
  cases x <;> cases y <;> simp [optMin, optLE]

theorem optLE_optMin {x y z : Option ℝ} (h1 : optLE z x) (h2 : optLE z y) :
    optLE z (optMin x y) := by
  cases x <;> cases y <;> cases z <;> simp_all [optMin, optLE]

theorem optLE_some_some {a b : ℝ} : optLE (some a) (some b) ↔ a ≤ b := by rfl

theorem optLE_none_some {b : ℝ} : optLE none (some b) ↔ False := by rfl

theorem optLE_none_right (x : Option ℝ) : optLE x none := by cases x <;> trivial

theorem optAdd_some_some (a b : ℝ) : optAdd (some a) (some b) = some (a + b) := by rfl

theorem optAdd_none_left (y : Option ℝ) : optAdd none y = none := by rfl

theorem optAdd_none_right (x : Option ℝ) : optAdd x none = none := by cases x <;> rfl

theorem optMin_eq_some_or {x y : Option ℝ} {d : ℝ} (h : optMin x y = some d) :
    x = some d ∨ y = some d := by
  cases x with
  | none => right; simpa [optMin] using h
  | some a =>
    cases y with
    | none => left; simpa [optMin] using h
    | some b =>
      simp only [optMin, Option.some.injEq] at h
      rcases min_choice a b with hm | hm
      · left; exact congrArg some (hm.symm.trans h)
      · right; exact congrArg some (hm.symm.trans h)

/-- Minimum of `f : α → Option ℝ` over a finset `s` (returning `none` when `s = ∅`). -/
noncomputable def optMinFinset {α : Type*} (s : Finset α) (f : α → Option ℝ) : Option ℝ :=
  @Finset.fold α (Option ℝ) optMin ⟨optMin_comm⟩ ⟨optMin_assoc⟩ none f s

theorem optMinFinset_le {α : Type*} {s : Finset α} {f : α → Option ℝ} {a : α} (ha : a ∈ s) :
    optLE (optMinFinset s f) (f a) := by
  classical
  let _ : Std.Commutative optMin := ⟨optMin_comm⟩
  let _ : Std.Associative optMin := ⟨optMin_assoc⟩
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty a ha).elim
  | insert x t hx ih =>
    rw [optMinFinset, Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact optMin_le_left _ _
    · exact optLE_trans (optMin_le_right _ _) (ih hat)

theorem optLE_optMinFinset {α : Type*} {s : Finset α} {f : α → Option ℝ} {z : Option ℝ}
    (h : ∀ a ∈ s, optLE z (f a)) : optLE z (optMinFinset s f) := by
  classical
  let _ : Std.Commutative optMin := ⟨optMin_comm⟩
  let _ : Std.Associative optMin := ⟨optMin_assoc⟩
  induction s using Finset.induction_on with
  | empty => simp [optMinFinset, optLE]
  | insert x t hx ih =>
    rw [optMinFinset, Finset.fold_insert hx]
    exact optLE_optMin (h x (Finset.mem_insert_self x t))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem exists_mem_of_optMinFinset_eq_some {α : Type*} {s : Finset α} {f : α → Option ℝ} {d : ℝ}
    (h : optMinFinset s f = some d) : ∃ a ∈ s, f a = some d := by
  classical
  let _ : Std.Commutative optMin := ⟨optMin_comm⟩
  let _ : Std.Associative optMin := ⟨optMin_assoc⟩
  induction s using Finset.induction_on with
  | empty => simp [optMinFinset] at h
  | insert x t hx ih =>
    rw [optMinFinset, Finset.fold_insert hx] at h
    cases hfx : f x with
    | none =>
      rw [hfx] at h
      simp only [optMin] at h
      obtain ⟨a, hat, hfa⟩ := ih h
      exact ⟨a, Finset.mem_insert_of_mem hat, hfa⟩
    | some a₁ =>
      cases hft : optMinFinset t f with
      | none =>
        change optMin (f x) (optMinFinset t f) = some d at h
        rw [hfx, hft] at h
        simp only [optMin, Option.some.injEq] at h
        exact ⟨x, Finset.mem_insert_self x t, hfx.trans (congrArg some h)⟩
      | some a₂ =>
        change optMin (f x) (optMinFinset t f) = some d at h
        rw [hfx, hft] at h
        simp only [optMin, Option.some.injEq] at h
        rcases min_choice a₁ a₂ with hm | hm
        · rw [hm] at h
          exact ⟨x, Finset.mem_insert_self x t, hfx.trans (congrArg some h)⟩
        · rw [hm] at h
          obtain ⟨a, hat, hfa⟩ := ih (hft.trans (congrArg some h))
          exact ⟨a, Finset.mem_insert_of_mem hat, hfa⟩

end OptionRealArithmetic

section SteinerTrees

variable {V : Type*}

/-- An edge set `H ⊆ E(G)` is a **Steiner spanning subgraph** for terminal set `S` if all vertices
of `S` lie in the same connected component of `(V, H)`. -/
def IsSteinerSpanning (G : SimpleGraph V) (S : Finset V) (H : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ H, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∈ S, (edgeGraph H).Reachable u v

/-- An edge set `H` is an **optimal Steiner tree** (minimum-cost Steiner spanning subgraph) for
terminal set `S` in `(G, c)`. -/
def IsOptimalSteinerTree (G : SimpleGraph V) (c : Sym2 V → ℝ) (S : Finset V)
    (H : Finset (Sym2 V)) : Prop :=
  IsSteinerSpanning G S H ∧ ∀ H', IsSteinerSpanning G S H' → edgeSetCost c H ≤ edgeSetCost c H'

/-- An edge set `H` is an **inclusion-minimal** Steiner spanning subgraph for `S` in `G`. -/
def IsMinimalSteinerSpanning (G : SimpleGraph V) (S : Finset V) (H : Finset (Sym2 V)) : Prop :=
  IsSteinerSpanning G S H ∧ ∀ H' ⊂ H, ¬ IsSteinerSpanning G S H'

theorem isSteinerSpanning_iff {G : SimpleGraph V} {S : Finset V} {H : Finset (Sym2 V)} :
    IsSteinerSpanning G S H ↔
      (∀ e ∈ H, e ∈ G.edgeSet) ∧ ∀ u ∈ S, ∀ v ∈ S, (edgeGraph H).Reachable u v := Iff.rfl

theorem isOptimalSteinerTree_iff {G : SimpleGraph V} {c : Sym2 V → ℝ} {S : Finset V}
    {H : Finset (Sym2 V)} :
    IsOptimalSteinerTree G c S H ↔
      IsSteinerSpanning G S H ∧
        ∀ H', IsSteinerSpanning G S H' → edgeSetCost c H ≤ edgeSetCost c H' := Iff.rfl

theorem isMinimalSteinerSpanning_iff {G : SimpleGraph V} {S : Finset V} {H : Finset (Sym2 V)} :
    IsMinimalSteinerSpanning G S H ↔
      IsSteinerSpanning G S H ∧ ∀ H' ⊂ H, ¬ IsSteinerSpanning G S H' := Iff.rfl

/-- Every feasible Steiner spanning subgraph contains an inclusion-minimal one of no greater
cost. -/
theorem exists_minimal_subset_steinerSpanning {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {S : Finset V} {H : Finset (Sym2 V)}
    (hH : IsSteinerSpanning G S H) :
    ∃ H₀ ⊆ H, IsMinimalSteinerSpanning G S H₀ ∧ edgeSetCost c H₀ ≤ edgeSetCost c H := by
  classical
  let subs : Finset (Finset (Sym2 V)) := H.powerset.filter (fun H' => IsSteinerSpanning G S H')
  have hne : subs.Nonempty :=
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl H), hH⟩⟩
  obtain ⟨H₀, hH₀_mem, hH₀_min⟩ := Finset.exists_min_image subs Finset.card hne
  have hH₀_sub : H₀ ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hH₀_mem).1
  have hH₀_sp : IsSteinerSpanning G S H₀ := (Finset.mem_filter.mp hH₀_mem).2
  refine ⟨H₀, hH₀_sub, ⟨hH₀_sp, fun H' hss hsp' => ?_⟩, edgeSetCost_mono hc hH₀_sub⟩
  have hH'_mem : H' ∈ subs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hss.subset.trans hH₀_sub), hsp'⟩
  have hcard_le := hH₀_min H' hH'_mem
  have hcard_lt := Finset.card_lt_card hss
  omega

/-- Every feasible Steiner tree instance on a finite graph with nonnegative edge costs admits an
inclusion-minimal optimal Steiner tree. -/
theorem exists_minimal_optimal_steinerTree [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {S : Finset V} (hfeas : ∃ H, IsSteinerSpanning G S H) :
    ∃ H, IsOptimalSteinerTree G c S H ∧ IsMinimalSteinerSpanning G S H := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let allFeas : Finset (Finset (Sym2 V)) :=
    Finset.univ.filter (fun H => IsSteinerSpanning G S H)
  have hne : allFeas.Nonempty := by
    obtain ⟨H, hH⟩ := hfeas; exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩⟩
  obtain ⟨H₁, hH₁_mem, hH₁_min⟩ := Finset.exists_min_image allFeas (edgeSetCost c) hne
  have hH₁_sp : IsSteinerSpanning G S H₁ := (Finset.mem_filter.mp hH₁_mem).2
  obtain ⟨H₀, hsub, hmin, hle⟩ := exists_minimal_subset_steinerSpanning hc hH₁_sp
  refine ⟨H₀, ⟨hmin.1, fun H' hH' => ?_⟩, hmin⟩
  exact hle.trans (hH₁_min H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩))

/-- Every edge in an inclusion-minimal Steiner spanning subgraph `H` is a bridge of `edgeGraph H`,
and in particular `edgeGraph H` is acyclic and every edge of `H` lies inside the connected
component of any `s₀ ∈ S`. -/
theorem minimal_steinerSpanning_isTree [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {H : Finset (Sym2 V)} (hmin : IsMinimalSteinerSpanning G S H)
    {s₀ : V} (hs₀ : s₀ ∈ S) :
    let C := compVerts H ((edgeGraph H).connectedComponentMk s₀)
    (∀ e ∈ H, ∀ x ∈ e, x ∈ C) ∧
    ((edgeGraph H).induce (C : Set V)).IsTree ∧
    H.card + 1 = C.card := by
  classical
  obtain ⟨⟨hHG, hSconn⟩, hmin'⟩ := isMinimalSteinerSpanning_iff.mp hmin
  let C := compVerts H ((edgeGraph H).connectedComponentMk s₀)
  have hSsubC : S ⊆ C := fun v hv =>
    mem_compVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (hSconn v hv s₀ hs₀))
  have hEdgeInC : ∀ e ∈ H, ∀ x ∈ e, x ∈ C := by
    intro e he x hxe
    by_contra hxC
    -- Deleting `e` does not disconnect any two vertices of `C`
    have hno : ∀ u ∈ C, ∀ v ∈ C, (edgeGraph (H.erase e)).Reachable u v := by
      intro u hu v hv
      have hr : (edgeGraph H).Reachable u v :=
        SimpleGraph.ConnectedComponent.exact
          ((mem_compVerts_iff.mp hu).trans (mem_compVerts_iff.mp hv).symm)
      obtain ⟨p⟩ := hr
      have hwalk : ∀ {a b : V} (q : (edgeGraph H).Walk a b), a ∈ C →
          (edgeGraph (H.erase e)).Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ d₁ hab₁ _ ih =>
          intro ha₁
          have hb₁ : b₁ ∈ C := mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hab₁.reachable).symm.trans
              (mem_compVerts_iff.mp ha₁))
          have hne_e : s(a₁, b₁) ≠ e := by
            intro hEq
            have hx_in : x ∈ s(a₁, b₁) := hEq ▸ hxe
            rcases Sym2.mem_iff.mp hx_in with rfl | rfl
            · exact hxC ha₁
            · exact hxC hb₁
          have hadj' : (edgeGraph (H.erase e)).Adj a₁ b₁ :=
            edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr ⟨hne_e, (edgeGraph_adj_iff.mp hab₁).1⟩,
              hab₁.ne⟩
          exact hadj'.reachable.trans (ih hb₁)
      exact hwalk p hu
    have hsp' : IsSteinerSpanning G S (H.erase e) :=
      ⟨fun e' he' => hHG e' (Finset.mem_of_mem_erase he'),
        fun u hu v hv => hno u (hSsubC hu) v (hSsubC hv)⟩
    exact hmin' (H.erase e) (Finset.erase_ssubset he) hsp'
  have hbridge : ∀ u v : V, (edgeGraph H).Adj u v →
      ¬ (edgeGraph (H.erase s(u, v))).Reachable u v := by
    intro u v huv hreach_uv
    have heH : s(u, v) ∈ H := (edgeGraph_adj_iff.mp huv).1
    have hwalk : ∀ {a b : V} (p : (edgeGraph H).Walk a b),
        (edgeGraph (H.erase s(u, v))).Reachable a b := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        by_cases hEq : s(x, y) = s(u, v)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach_uv.trans ih
          · exact hreach_uv.symm.trans ih
        · have hadj' : (edgeGraph (H.erase s(u, v))).Adj x y :=
            edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, (edgeGraph_adj_iff.mp hxy).1⟩, hxy.ne⟩
          exact hadj'.reachable.trans ih
    have hsp' : IsSteinerSpanning G S (H.erase s(u, v)) :=
      ⟨fun e' he' => hHG e' (Finset.mem_of_mem_erase he'), fun a ha b hb => by
        obtain ⟨p⟩ := hSconn a ha b hb; exact hwalk p⟩
    exact hmin' (H.erase s(u, v)) (Finset.erase_ssubset heH) hsp'
  let K := (edgeGraph H).induce (C : Set V)
  have hconnK : K.Connected := by
    let _ : Nonempty (C : Set V) := ⟨⟨s₀, hSsubC hs₀⟩⟩
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    have hr : (edgeGraph H).Reachable x.1 y.1 :=
      SimpleGraph.ConnectedComponent.exact
        ((mem_compVerts_iff.mp x.2).trans (mem_compVerts_iff.mp y.2).symm)
    obtain ⟨p⟩ := hr
    have hlift : ∀ {a b : V} (q : (edgeGraph H).Walk a b) (ha : a ∈ C) (hb : b ∈ C),
        K.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ d₁ hab₁ _ ih =>
        intro ha₁ hd₁
        have hb₁ : b₁ ∈ C := mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hab₁.reachable).symm.trans
            (mem_compVerts_iff.mp ha₁))
        have hadjK : K.Adj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ := hab₁
        exact hadjK.reachable.trans (ih hb₁ hd₁)
    exact hlift p x.2 y.2
  have hacycK : K.IsAcyclic := by
    intro x p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ y _ hxy q =>
      have hne_e :
          s(x.1, y.1) ∉ (q.map (SimpleGraph.Embedding.induce (C : Set V)).toHom).edges := by
        intro hmem
        have hnot := hp.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnot
        have hmem_q : s(x, y) ∈ q.edges := by
          rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
          obtain ⟨e', he'q, hmap⟩ := hmem
          have hinj : Function.Injective
              (Sym2.map (SimpleGraph.Embedding.induce (G := edgeGraph H) (C : Set V)).toHom) :=
            Sym2.map.injective Subtype.val_injective
          have : e' = s(x, y) := hinj hmap
          exact this ▸ he'q
        exact hnot.1 hmem_q
      have hreach_erase : (edgeGraph (H.erase s(x.1, y.1))).Reachable y.1 x.1 := by
        have hmap_edges : ∀ {a b : (C : Set V)} (r : K.Walk a b),
            s(x.1, y.1) ∉ (r.map (SimpleGraph.Embedding.induce (C : Set V)).toHom).edges →
            (edgeGraph (H.erase s(x.1, y.1))).Reachable a.1 b.1 := by
          intro a b r
          induction r with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons u₁ v₁ w₁ huv₁ r' ih =>
            intro hnm
            rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.mem_cons] at hnm
            push Not at hnm
            have hadj' : (edgeGraph (H.erase s(x.1, y.1))).Adj u₁.1 v₁.1 :=
              edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr
                ⟨Ne.symm hnm.1, (edgeGraph_adj_iff.mp huv₁).1⟩,
                fun h => huv₁.ne (Subtype.ext h)⟩
            exact hadj'.reachable.trans (ih hnm.2)
        exact hmap_edges q hne_e
      exact hbridge x.1 y.1 hxy hreach_erase.symm
  have hTreeK : K.IsTree := ⟨hconnK, hacycK⟩
  have hcard_eq : H.card + 1 = C.card := by
    have hK_edges : K.edgeFinset.card = H.card := by
      refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b => exact (edgeGraph_adj_iff.mp he).1
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.val_injective hEq
      · intro e heH
        have heG := hHG e heH
        induction e using Sym2.ind with
        | _ u v =>
          have huC : u ∈ C := hEdgeInC s(u, v) heH u (Sym2.mem_mk_left u v)
          have hvC : v ∈ C := hEdgeInC s(u, v) heH v (Sym2.mem_mk_right u v)
          have huv_ne : u ≠ v := G.ne_of_adj heG
          exact ⟨s(⟨u, huC⟩, ⟨v, hvC⟩),
            SimpleGraph.mem_edgeFinset.mpr (edgeGraph_adj_iff.mpr ⟨heH, huv_ne⟩), rfl⟩
    have htree_card := hTreeK.card_edgeFinset
    have hcard_C : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
    omega
  exact ⟨hEdgeInC, hTreeK, hcard_eq⟩

/-- **Branch-splitting lemma for minimal Steiner trees**: if `H` is an inclusion-minimal Steiner
spanning subgraph for `insert v S` with `v ∉ S`, `2 ≤ S.card`, and `2 ≤ edgeDeg H v`, then `S`
partitions into nonempty `S₁, S₂` and `H` partitions into edge-disjoint `H₁, H₂` such that `H₁`
spans `insert v S₁` (avoiding `S₂`) and `H₂` spans `insert v S₂` (avoiding `S₁`). -/
theorem minimal_steiner_split [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {v : V} {H : Finset (Sym2 V)}
    (hmin : IsMinimalSteinerSpanning G (insert v S) H) (hvS : v ∉ S)
    (hdeg : 2 ≤ edgeDeg H v) :
    ∃ S₁ S₂ : Finset V, ∃ H₁ H₂ : Finset (Sym2 V),
      S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      Disjoint H₁ H₂ ∧ H₁ ∪ H₂ = H ∧
      IsSteinerSpanning G (insert v S₁) H₁ ∧ IsSteinerSpanning G (insert v S₂) H₂ ∧
      (∀ e ∈ H₁, ∀ x ∈ e, x ∉ S₂) ∧ (∀ e ∈ H₂, ∀ x ∈ e, x ∉ S₁) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨⟨hHG, hSconn⟩, hmin'⟩ := isMinimalSteinerSpanning_iff.mp hmin
  have hdeg_pos : 0 < (H.filter (fun e => v ∈ e)).card := by
    rw [← edgeDeg_eq_card]; omega
  obtain ⟨e₁, he₁_filt⟩ := Finset.card_pos.mp hdeg_pos
  have he₁H : e₁ ∈ H := (Finset.mem_filter.mp he₁_filt).1
  have hve₁ : v ∈ e₁ := (Finset.mem_filter.mp he₁_filt).2
  have he₁G : e₁ ∈ G.edgeSet := hHG e₁ he₁H
  obtain ⟨w₁, hw₁_eq⟩ : ∃ w₁, e₁ = s(v, w₁) := by
    induction e₁ using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve₁ with rfl | rfl
      · exact ⟨b, rfl⟩
      · exact ⟨a, Sym2.eq_swap⟩
  subst hw₁_eq
  have hvw₁_ne : v ≠ w₁ := G.ne_of_adj he₁G
  have hvw₁_adj : (edgeGraph H).Adj v w₁ := edgeGraph_adj_iff.mpr ⟨he₁H, hvw₁_ne⟩
  -- Pick a second edge `e₂ ∈ H` incident to `v` distinct from `s(v, w₁)`
  have hcard2 : 2 ≤ (H.filter (fun e => v ∈ e)).card := by rw [← edgeDeg_eq_card]; exact hdeg
  obtain ⟨e₂, he₂_filt, he₂_ne⟩ : ∃ e₂ ∈ H.filter (fun e => v ∈ e), e₂ ≠ s(v, w₁) := by
    have hpos2 : 0 < ((H.filter (fun e => v ∈ e)).erase s(v, w₁)).card := by
      rw [Finset.card_erase_of_mem he₁_filt]; omega
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hpos2
    exact ⟨e₂, Finset.mem_of_mem_erase he₂, (Finset.mem_erase.mp he₂).1⟩
  have he₂H : e₂ ∈ H := (Finset.mem_filter.mp he₂_filt).1
  have hve₂ : v ∈ e₂ := (Finset.mem_filter.mp he₂_filt).2
  -- Delete `s(v, w₁)`: it is a bridge of `edgeGraph H`
  let H' := H.erase s(v, w₁)
  have hnot_reach : ¬ (edgeGraph H').Reachable v w₁ := by
    intro hreach
    have hwalk : ∀ {a b : V} (p : (edgeGraph H).Walk a b), (edgeGraph H').Reachable a b := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        by_cases hEq : s(x, y) = s(v, w₁)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact (hx ▸ hy ▸ hreach).trans ih
          · exact (hx ▸ hy ▸ hreach.symm).trans ih
        · have hadj' : (edgeGraph H').Adj x y :=
            edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, (edgeGraph_adj_iff.mp hxy).1⟩, hxy.ne⟩
          exact hadj'.reachable.trans ih
    have hsp' : IsSteinerSpanning G (insert v S) H' :=
      ⟨fun e he => hHG e (Finset.mem_of_mem_erase he), fun a ha b hb => by
        obtain ⟨p⟩ := hSconn a ha b hb; exact hwalk p⟩
    exact hmin' H' (Finset.erase_ssubset he₁H) hsp'
  let C := compVerts H ((edgeGraph H).connectedComponentMk v)
  let C₁ := compVerts H' ((edgeGraph H').connectedComponentMk w₁)
  let C₂ := compVerts H' ((edgeGraph H').connectedComponentMk v)
  have hdisjC : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hr1 : (edgeGraph H').Reachable x w₁ :=
      SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx₁)
    have hr2 : (edgeGraph H').Reachable x v :=
      SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx₂)
    exact hnot_reach (hr2.symm.trans hr1)
  have hCsub : C ⊆ C₁ ∪ C₂ := by
    intro x hx
    have hr : (edgeGraph H).Reachable v x :=
      (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)).symm
    obtain ⟨p⟩ := hr
    have haux : ∀ {a b : V} (q : (edgeGraph H).Walk a b),
        (edgeGraph H').Reachable v a ∨ (edgeGraph H').Reachable w₁ a →
        (edgeGraph H').Reachable v b ∨ (edgeGraph H').Reachable w₁ b := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x₁ y₁ z₁ hxy _ ih =>
        intro hstart
        apply ih
        by_cases hEq : s(x₁, y₁) = s(v, w₁)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, hy⟩ | ⟨_, hy⟩
          · rw [hy]; exact Or.inr (SimpleGraph.Reachable.refl w₁)
          · rw [hy]; exact Or.inl (SimpleGraph.Reachable.refl v)
        · have hadj' : (edgeGraph H').Adj x₁ y₁ :=
            edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, (edgeGraph_adj_iff.mp hxy).1⟩, hxy.ne⟩
          exact hstart.imp (fun h => h.trans hadj'.reachable) (fun h => h.trans hadj'.reachable)
    rcases haux p (Or.inl (SimpleGraph.Reachable.refl v)) with hvx | hw₁x
    · exact Finset.mem_union_right _ (mem_compVerts_iff.mpr
        (SimpleGraph.ConnectedComponent.eq.mpr hvx.symm))
    · exact Finset.mem_union_left _ (mem_compVerts_iff.mpr
        (SimpleGraph.ConnectedComponent.eq.mpr hw₁x.symm))
  have hEdgeInC := (minimal_steinerSpanning_isTree hmin (Finset.mem_insert_self v S)).1
  let H₁' := H'.filter (fun e => ∀ x ∈ e, x ∈ C₁)
  let H₁ := insert s(v, w₁) H₁'
  let H₂ := H'.filter (fun e => ∀ x ∈ e, x ∈ C₂)
  have hpartH' : ∀ e ∈ H', (∀ x ∈ e, x ∈ C₁) ∨ (∀ x ∈ e, x ∈ C₂) := by
    intro e he'
    have heH : e ∈ H := Finset.mem_of_mem_erase he'
    induction e using Sym2.ind with
    | _ a b =>
      have haC : a ∈ C := hEdgeInC s(a, b) heH a (Sym2.mem_mk_left a b)
      have hab_adj : (edgeGraph H').Adj a b :=
        edgeGraph_adj_iff.mpr ⟨he', G.ne_of_adj (hHG s(a, b) heH)⟩
      rcases Finset.mem_union.mp (hCsub haC) with ha₁ | ha₂
      · left; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ha₁
        · exact mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hab_adj.reachable).symm.trans
              (mem_compVerts_iff.mp ha₁))
      · right; intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ha₂
        · exact mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hab_adj.reachable).symm.trans
              (mem_compVerts_iff.mp ha₂))
  have hdisjH : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he₂' : e ∈ H' := (Finset.mem_filter.mp he₂).1
    have he₂C₂ : ∀ x ∈ e, x ∈ C₂ := (Finset.mem_filter.mp he₂).2
    rcases Finset.mem_insert.mp he₁ with rfl | he₁_in
    · exact (Finset.mem_erase.mp he₂').1 rfl
    · have he₁C₁ : ∀ x ∈ e, x ∈ C₁ := (Finset.mem_filter.mp he₁_in).2
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp hdisjC (he₁C₁ a (Sym2.mem_mk_left a b))
          (he₂C₂ a (Sym2.mem_mk_left a b))
  have hunionH : H₁ ∪ H₂ = H := by
    ext e
    simp only [H₁, H₁', H₂, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ((rfl | ⟨he', _⟩) | ⟨he', _⟩)
      · exact he₁H
      · exact Finset.mem_of_mem_erase he'
      · exact Finset.mem_of_mem_erase he'
    · intro heH
      by_cases hEq : e = s(v, w₁)
      · exact Or.inl (Or.inl hEq)
      · have he' : e ∈ H' := Finset.mem_erase.mpr ⟨hEq, heH⟩
        rcases hpartH' e he' with h1 | h2
        · exact Or.inl (Or.inr ⟨he', h1⟩)
        · exact Or.inr ⟨he', h2⟩
  let S₁ := S ∩ C₁
  let S₂ := S ∩ C₂
  have hSsubC : S ⊆ C := fun u hu => mem_compVerts_iff.mpr
    (SimpleGraph.ConnectedComponent.eq.mpr (hSconn u (Finset.mem_insert_of_mem hu) v
      (Finset.mem_insert_self v S)))
  have hdisjS : Disjoint S₁ S₂ := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    hdisjC
  have hunionS : S₁ ∪ S₂ = S := by
    ext u
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      rcases Finset.mem_union.mp (hCsub (hSsubC hu)) with h1 | h2
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ⟨hu, h2⟩
  -- Reachability inside `H₁` and `H₂`
  have hH₁_reach : ∀ x ∈ C₁, (edgeGraph H₁).Reachable v x := by
    intro x hx
    have hr : (edgeGraph H').Reachable w₁ x :=
      (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)).symm
    have hw₁_H₁ : (edgeGraph H₁).Adj v w₁ :=
      edgeGraph_adj_iff.mpr ⟨Finset.mem_insert_self _ _, hvw₁_ne⟩
    have hr1 : (edgeGraph H₁).Reachable w₁ x := by
      obtain ⟨p⟩ := hr
      have haux : ∀ {a b : V} (q : (edgeGraph H').Walk a b), a ∈ C₁ →
          (edgeGraph H₁).Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ d₁ hab₁ _ ih =>
          intro ha₁
          have hb₁ : b₁ ∈ C₁ := mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hab₁.reachable).symm.trans
              (mem_compVerts_iff.mp ha₁))
          have hmem : s(a₁, b₁) ∈ H₁ := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨(edgeGraph_adj_iff.mp hab₁).1, fun z hz => by
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩)
          exact (edgeGraph_adj_iff.mpr ⟨hmem, hab₁.ne⟩).reachable.trans (ih hb₁)
      exact haux p (mem_compVerts_iff.mpr rfl)
    exact hw₁_H₁.reachable.trans hr1
  have hH₂_reach : ∀ x ∈ C₂, (edgeGraph H₂).Reachable v x := by
    intro x hx
    have hr : (edgeGraph H').Reachable v x :=
      (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hx)).symm
    obtain ⟨p⟩ := hr
    have haux : ∀ {a b : V} (q : (edgeGraph H').Walk a b), a ∈ C₂ →
        (edgeGraph H₂).Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ d₁ hab₁ _ ih =>
        intro ha₁
        have hb₁ : b₁ ∈ C₂ := mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hab₁.reachable).symm.trans
            (mem_compVerts_iff.mp ha₁))
        have hmem : s(a₁, b₁) ∈ H₂ := Finset.mem_filter.mpr
          ⟨(edgeGraph_adj_iff.mp hab₁).1, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
        exact (edgeGraph_adj_iff.mpr ⟨hmem, hab₁.ne⟩).reachable.trans (ih hb₁)
    exact haux p (mem_compVerts_iff.mpr rfl)
  have hH₁_sp : IsSteinerSpanning G (insert v S₁) H₁ := by
    refine ⟨fun e he => hHG e (hunionH ▸ Finset.mem_union_left H₂ he), fun a ha b hb => ?_⟩
    have hra : (edgeGraph H₁).Reachable v a := by
      rcases Finset.mem_insert.mp ha with rfl | ha₁
      · exact SimpleGraph.Reachable.refl _
      · exact hH₁_reach a (Finset.mem_inter.mp ha₁).2
    have hrb : (edgeGraph H₁).Reachable v b := by
      rcases Finset.mem_insert.mp hb with rfl | hb₁
      · exact SimpleGraph.Reachable.refl _
      · exact hH₁_reach b (Finset.mem_inter.mp hb₁).2
    exact hra.symm.trans hrb
  have hH₂_sp : IsSteinerSpanning G (insert v S₂) H₂ := by
    refine ⟨fun e he => hHG e (hunionH ▸ Finset.mem_union_right H₁ he), fun a ha b hb => ?_⟩
    have hra : (edgeGraph H₂).Reachable v a := by
      rcases Finset.mem_insert.mp ha with rfl | ha₂
      · exact SimpleGraph.Reachable.refl _
      · exact hH₂_reach a (Finset.mem_inter.mp ha₂).2
    have hrb : (edgeGraph H₂).Reachable v b := by
      rcases Finset.mem_insert.mp hb with rfl | hb₂
      · exact SimpleGraph.Reachable.refl _
      · exact hH₂_reach b (Finset.mem_inter.mp hb₂).2
    exact hra.symm.trans hrb
  -- Both `S₁` and `S₂` are nonempty by minimality of `H`
  have hS₁_ne : S₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS₂_eq : S₂ = S := by rw [← hunionS, hemp, Finset.empty_union]
    have hH₂_ss : H₂ ⊂ H := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun e he => hunionH ▸ Finset.mem_union_right H₁ he, fun hEq => ?_⟩
      have : s(v, w₁) ∈ H₂ := hEq.symm ▸ he₁H
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp this).1).1 rfl
    exact hmin' H₂ hH₂_ss (hS₂_eq ▸ hH₂_sp)
  have hS₂_ne : S₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS₁_eq : S₁ = S := by rw [← hunionS, hemp, Finset.union_empty]
    have he₂_in_H₂ : e₂ ∈ H₂ := by
      have he₂' : e₂ ∈ H' := Finset.mem_erase.mpr ⟨he₂_ne, he₂H⟩
      refine Finset.mem_filter.mpr ⟨he₂', ?_⟩
      rcases hpartH' e₂ he₂' with h1 | h2
      · exfalso
        exact Finset.disjoint_left.mp hdisjC (h1 v hve₂) (mem_compVerts_iff.mpr rfl)
      · exact h2
    have hH₁_ss : H₁ ⊂ H := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun e he => hunionH ▸ Finset.mem_union_left H₂ he, fun hEq => ?_⟩
      exact Finset.disjoint_left.mp hdisjH (hEq.symm ▸ he₂H) he₂_in_H₂
    exact hmin' H₁ hH₁_ss (hS₁_eq ▸ hH₁_sp)
  refine ⟨S₁, S₂, H₁, H₂, hS₁_ne, hS₂_ne, hdisjS, hunionS, hdisjH, hunionH, hH₁_sp, hH₂_sp, ?_, ?_⟩
  · intro e he x hxe hxS₂
    have hxC₂ : x ∈ C₂ := (Finset.mem_inter.mp hxS₂).2
    rcases Finset.mem_insert.mp he with rfl | he₁'
    · rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hvS (Finset.mem_inter.mp hxS₂).1
      · exact Finset.disjoint_left.mp hdisjC (mem_compVerts_iff.mpr rfl) hxC₂
    · exact Finset.disjoint_left.mp hdisjC ((Finset.mem_filter.mp he₁').2 x hxe) hxC₂
  · intro e he x hxe hxS₁
    exact Finset.disjoint_left.mp hdisjC (Finset.mem_inter.mp hxS₁).2
      ((Finset.mem_filter.mp he).2 x hxe)

end SteinerTrees

section DreyfusWagnerDP

variable {V : Type*}

/-- Minimum cost of a subgraph connecting `u` and `v` in `G` while avoiding all internal vertices
in `T \ {u, v}` (equivalent to shortest path distance in `G \ (T \ {u, v})`). -/
noncomputable def avoidDist [Finite V] [DecidableEq V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (T : Finset V) (u v : V) : Option ℝ := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let feas : Finset (Finset (Sym2 V)) := Finset.univ.filter fun H =>
    IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H
  exact if h : feas.Nonempty then
    some (edgeSetCost c (Finset.exists_min_image feas (edgeSetCost c) h).choose)
  else none

/-- Exact specification of `avoidDist`:
1. If `avoidDist G c T u v = some d`, there exists an edge set `H ⊆ E(G \ (T \ {u, v}))`
   connecting `{u, v}` of cost `≤ d`.
2. For any `H` spanning `{u, v}` in `G \ (T \ {u, v})`, `avoidDist G c T u v ≤ some (cost H)`. -/
theorem avoidDist_spec [Finite V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (T : Finset V) (u v : V) :
    (∀ d, avoidDist G c T u v = some d →
      ∃ H : Finset (Sym2 V),
        IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H ∧
        edgeSetCost c H ≤ d) ∧
    (∀ H : Finset (Sym2 V),
      IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H →
        optLE (avoidDist G c T u v) (some (edgeSetCost c H))) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let feas : Finset (Finset (Sym2 V)) := Finset.univ.filter fun H =>
    IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H
  constructor
  · intro d hd
    unfold avoidDist at hd
    dsimp only at hd
    split_ifs at hd with h
    simp only [Option.some.injEq] at hd
    have hmem := (Finset.exists_min_image _ (edgeSetCost c) h).choose_spec.1
    exact ⟨_, (Finset.mem_filter.mp hmem).2, hd.le⟩
  · intro H hH
    unfold avoidDist
    dsimp only
    have hHmem : H ∈ Finset.univ.filter (fun H =>
        IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩
    have hne : (Finset.univ.filter (fun H =>
        IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H)).Nonempty :=
      ⟨H, hHmem⟩
    simp only [hne, ↓reduceDIte, optLE]
    exact (Finset.exists_min_image _ (edgeSetCost c) hne).choose_spec.2 H hHmem

theorem avoidDist_self [Finite V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) (T : Finset V) (u : V) : avoidDist G c T u u = some 0 := by
  have hemp_sp : IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase u)) {u, u} ∅ := by
    refine ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun a ha b hb => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact SimpleGraph.Reachable.refl _
  have h1 := (avoidDist_spec (G := G) (c := c) T u u).2 ∅ hemp_sp
  rw [edgeSetCost_empty] at h1
  cases hd : avoidDist G c T u u with
  | none => rw [hd] at h1; exact h1.elim
  | some d =>
    rw [hd] at h1
    obtain ⟨H, _, hle⟩ := (avoidDist_spec (G := G) (c := c) T u u).1 d hd
    have hnn : 0 ≤ d := (edgeSetCost_nonneg hc H).trans hle
    exact congrArg some (le_antisymm h1 hnn)

theorem avoidDist_triangle_of_notMem [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V} {u w v : V} (hw : w ∉ T)
    (hadj : G.Adj w v) :
    optLE (avoidDist G c T u v) (optAdd (avoidDist G c T u w) (some (c s(w, v)))) := by
  cases hd : avoidDist G c T u w with
  | none => simp [optAdd, optLE]
  | some d =>
    obtain ⟨H, hH_sp, hH_cost⟩ := (avoidDist_spec (G := G) (c := c) T u w).1 d hd
    let H' := insert s(w, v) H
    have hH'_sp : IsSteinerSpanning (deleteVertsGraph G ((T.erase u).erase v)) {u, v} H' := by
      refine ⟨fun e he => ?_, fun a ha b hb => ?_⟩
      · rw [mem_deleteVertsGraph_edgeSet_iff]
        rcases Finset.mem_insert.mp he with rfl | heH
        · refine ⟨G.mem_edgeSet.mpr hadj, fun z hz hze => ?_⟩
          rcases Sym2.mem_iff.mp hze with rfl | rfl
          · exact hw (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          · exact (Finset.mem_erase.mp hz).1 rfl
        · have hab' := mem_deleteVertsGraph_edgeSet_iff.mp (hH_sp.1 e heH)
          refine ⟨hab'.1, fun z hz hze => hab'.2 z ?_ hze⟩
          have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
          exact Finset.mem_erase.mpr ⟨fun h => hw (h ▸ hzT), Finset.mem_erase.mpr ⟨hzu, hzT⟩⟩
      · have hreach_uw : (edgeGraph H').Reachable u w := by
          obtain ⟨p⟩ := hH_sp.2 u (Finset.mem_insert_self _ _) w
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact ⟨p.map (SimpleGraph.Hom.ofLE (fun x y hxy =>
            edgeGraph_adj_iff.mpr ⟨Finset.mem_insert_of_mem (edgeGraph_adj_iff.mp hxy).1, hxy.ne⟩))⟩
        have hreach_wv : (edgeGraph H').Reachable w v :=
          (edgeGraph_adj_iff.mpr ⟨Finset.mem_insert_self _ _, hadj.ne⟩).reachable
        have hreach_uv : (edgeGraph H').Reachable u v := hreach_uw.trans hreach_wv
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hreach_uv
        · exact hreach_uv.symm
        · exact SimpleGraph.Reachable.refl _
    have hle := (avoidDist_spec (G := G) (c := c) T u v).2 H' hH'_sp
    refine optLE_trans hle ?_
    simp only [optAdd, optLE]
    have hcost_H' : edgeSetCost c H' ≤ edgeSetCost c H + c s(w, v) := by
      rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
      dsimp only [H']
      by_cases hmem : s(w, v) ∈ H
      · rw [Finset.insert_eq_of_mem hmem]; linarith [hc s(w, v)]
      · rw [Finset.sum_insert hmem]; linarith
    linarith

variable [Fintype V] [DecidableEq V]

/-- **All-subsets terminal-avoiding Dreyfus–Wagner DP** (`dwAvoidCost G c T S v`):
exact minimum cost of a Steiner tree spanning `insert v S` in `G \ (T \ insert v S)`, defined by
strong recursion on `S.card` across all nonempty subsets `S ⊆ T` and vertices `v : V`. -/
noncomputable def dwAvoidCost (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V)
    (S : Finset V) (v : V) : Option ℝ :=
  if hne : S.Nonempty then
    if h1 : S.card = 1 then
      avoidDist G c T hne.choose v
    else
      let properSubs := S.powerset.filter (fun S₁ => S₁.Nonempty ∧ S₁ ≠ S)
      let merge := fun u => optMinFinset properSubs.attach (fun S₁ =>
        have hlt₁ : S₁.1.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp S₁.2).1, (Finset.mem_filter.mp S₁.2).2.2⟩)
        have hlt₂ : (S \ S₁.1).card < S.card := by
          have hsub : S \ S₁.1 ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
            intro hEq
            obtain ⟨x, hx⟩ := (Finset.mem_filter.mp S₁.2).2.1
            have hxS : x ∈ S := Finset.mem_powerset.mp (Finset.mem_filter.mp S₁.2).1 hx
            rw [← hEq] at hxS
            exact (Finset.mem_sdiff.mp hxS).2 hx⟩
          exact Finset.card_lt_card hsub
        optAdd (dwAvoidCost G c T S₁.1 u) (dwAvoidCost G c T (S \ S₁.1) u))
      optMinFinset (Finset.univ.filter (fun u => u ∉ T \ insert v S))
        (fun u => optAdd (merge u) (avoidDist G c T u v))
  else none
termination_by S.card

/-- **Soundness of `dwAvoidCost`**: whenever `dwAvoidCost G c T S v = some d` (with `S ⊆ T`,
`S.Nonempty`), there exists an edge set `H` spanning `insert v S` in
`deleteVertsGraph G (T \ insert v S)` of cost `≤ d`. -/
theorem dwAvoidCost_sound {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {T : Finset V} :
    ∀ {n : ℕ} {S : Finset V} {v : V} {d : ℝ}, S.card = n → S ⊆ T → S.Nonempty →
      dwAvoidCost G c T S v = some d →
      ∃ H : Finset (Sym2 V),
        IsSteinerSpanning (deleteVertsGraph G (T \ insert v S)) (insert v S) H ∧
        edgeSetCost c H ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S v d hcard hST hne hd
    rw [dwAvoidCost] at hd
    simp only [hne, ↓reduceDIte] at hd
    by_cases h1 : S.card = 1
    · simp only [h1, ↓reduceDIte] at hd
      obtain ⟨t, htS⟩ := Finset.card_eq_one.mp h1
      have hch : hne.choose = t := Finset.mem_singleton.mp (htS ▸ hne.choose_spec)
      rw [hch] at hd
      obtain ⟨H, hH_sp, hH_cost⟩ := (avoidDist_spec (G := G) (c := c) T t v).1 d hd
      have hdel_eq : (T.erase t).erase v = T \ insert v S := by
        ext x; rw [htS]; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]; tauto
      have hins_eq : ({t, v} : Finset V) = insert v S := by
        ext x; rw [htS]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hdel_eq, hins_eq] at hH_sp
      exact ⟨H, hH_sp, hH_cost⟩
    · simp only [h1, ↓reduceDIte] at hd
      obtain ⟨u, hu_filt, hu_eq⟩ := exists_mem_of_optMinFinset_eq_some hd
      have hu_nTS : u ∉ T \ insert v S := (Finset.mem_filter.mp hu_filt).2
      cases hm : optMinFinset _ _ with
      | none => rw [hm] at hu_eq; simp [optAdd] at hu_eq
      | some dm =>
        cases hduv : avoidDist G c T u v with
        | none => rw [hm, hduv] at hu_eq; simp [optAdd] at hu_eq
        | some d₃ =>
          rw [hm, hduv] at hu_eq
          simp only [optAdd, Option.some.injEq] at hu_eq
          obtain ⟨S₁, _, hS₁_eq⟩ := exists_mem_of_optMinFinset_eq_some hm
          have hS₁_sub : S₁.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp S₁.2).1
          have hS₁_ne : S₁.1.Nonempty := (Finset.mem_filter.mp S₁.2).2.1
          have hS₁_neq : S₁.1 ≠ S := (Finset.mem_filter.mp S₁.2).2.2
          have hS₂_ne : (S \ S₁.1).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hS₁_neq (Finset.Subset.antisymm hS₁_sub hemp)
          have hlt₁ : S₁.1.card < n := hcard ▸ Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hS₁_sub, hS₁_neq⟩)
          have hlt₂ : (S \ S₁.1).card < n := hcard ▸ Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => by
              obtain ⟨x, hx⟩ := hS₁_ne
              have hxS := hS₁_sub hx; rw [← hEq] at hxS
              exact (Finset.mem_sdiff.mp hxS).2 hx⟩)
          cases hd1 : dwAvoidCost G c T S₁.1 u with
          | none => rw [hd1] at hS₁_eq; simp [optAdd] at hS₁_eq
          | some d₁ =>
            cases hd2 : dwAvoidCost G c T (S \ S₁.1) u with
            | none => rw [hd1, hd2] at hS₁_eq; simp [optAdd] at hS₁_eq
            | some d₂ =>
              rw [hd1, hd2] at hS₁_eq
              simp only [optAdd, Option.some.injEq] at hS₁_eq
              obtain ⟨H₁, hH₁_sp, hH₁_cost⟩ :=
                ih S₁.1.card hlt₁ rfl (hS₁_sub.trans hST) hS₁_ne hd1
              obtain ⟨H₂, hH₂_sp, hH₂_cost⟩ :=
                ih (S \ S₁.1).card hlt₂ rfl (Finset.sdiff_subset.trans hST) hS₂_ne hd2
              obtain ⟨H₃, hH₃_sp, hH₃_cost⟩ := (avoidDist_spec (G := G) (c := c) T u v).1 d₃ hduv
              let H := H₁ ∪ H₂ ∪ H₃
              have hmono : ∀ {D₁ D₂ : Finset V}, D₂ ⊆ D₁ → ∀ e,
                  e ∈ (deleteVertsGraph G D₁).edgeSet → e ∈ (deleteVertsGraph G D₂).edgeSet := by
                intro D₁ D₂ hsub e he
                rw [mem_deleteVertsGraph_edgeSet_iff] at he ⊢
                exact ⟨he.1, fun z hz => he.2 z (hsub hz)⟩
              have hD1 : T \ insert v S ⊆ T \ insert u S₁.1 := by
                intro z hz
                obtain ⟨hzT, hzn⟩ := Finset.mem_sdiff.mp hz
                refine Finset.mem_sdiff.mpr ⟨hzT, fun h => ?_⟩
                rcases Finset.mem_insert.mp h with rfl | hzS₁
                · exact hu_nTS (Finset.mem_sdiff.mpr ⟨hzT, hzn⟩)
                · exact hzn (Finset.mem_insert_of_mem (hS₁_sub hzS₁))
              have hD2 : T \ insert v S ⊆ T \ insert u (S \ S₁.1) := by
                intro z hz
                obtain ⟨hzT, hzn⟩ := Finset.mem_sdiff.mp hz
                refine Finset.mem_sdiff.mpr ⟨hzT, fun h => ?_⟩
                rcases Finset.mem_insert.mp h with rfl | hzS₂
                · exact hu_nTS (Finset.mem_sdiff.mpr ⟨hzT, hzn⟩)
                · exact hzn (Finset.mem_insert_of_mem (Finset.sdiff_subset hzS₂))
              have hD3 : T \ insert v S ⊆ (T.erase u).erase v := by
                intro z hz
                obtain ⟨hzT, hzn⟩ := Finset.mem_sdiff.mp hz
                have hzv : z ≠ v := fun h => hzn (h ▸ Finset.mem_insert_self v S)
                have hzu : z ≠ u := fun h => hu_nTS (h ▸ hz)
                exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzT⟩⟩
              have hHG : ∀ e ∈ H, e ∈ (deleteVertsGraph G (T \ insert v S)).edgeSet := by
                intro e he
                rcases Finset.mem_union.mp he with h12 | h3
                · rcases Finset.mem_union.mp h12 with h1 | h2
                  · exact hmono hD1 e (hH₁_sp.1 e h1)
                  · exact hmono hD2 e (hH₂_sp.1 e h2)
                · exact hmono hD3 e (hH₃_sp.1 e h3)
              have hreach_sub : ∀ {A : Finset (Sym2 V)}, A ⊆ H →
                  ∀ {x y : V}, (edgeGraph A).Reachable x y → (edgeGraph H).Reachable x y := by
                intro A hA x y ⟨p⟩
                exact ⟨p.map (SimpleGraph.Hom.ofLE (fun a b hab =>
                  edgeGraph_adj_iff.mpr ⟨hA (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
              have hreach_u : ∀ x ∈ insert v S, (edgeGraph H).Reachable u x := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxS
                · exact hreach_sub Finset.subset_union_right
                    (hH₃_sp.2 u (Finset.mem_insert_self _ _) x
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                · by_cases hx1 : x ∈ S₁.1
                  · exact hreach_sub (Finset.subset_union_left.trans Finset.subset_union_left)
                      (hH₁_sp.2 u (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx1))
                  · exact hreach_sub (Finset.subset_union_right.trans Finset.subset_union_left)
                      (hH₂_sp.2 u (Finset.mem_insert_self _ _) x
                        (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxS, hx1⟩)))
              refine ⟨H, ⟨hHG, fun a ha b hb => (hreach_u a ha).symm.trans (hreach_u b hb)⟩, ?_⟩
              have hc1 := edgeSetCost_union_le hc (H₁ ∪ H₂) H₃
              have hc2 := edgeSetCost_union_le hc H₁ H₂
              linarith

/-- **Completeness (optimality) of `dwAvoidCost`**: for every nonempty `S ⊆ T`, vertex `v`, and
Steiner spanning subgraph `H` of `insert v S` in `deleteVertsGraph G (T \ insert v S)`,
`dwAvoidCost G c T S v ≤ some (edgeSetCost c H)`. -/
theorem dwAvoidCost_complete {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {T : Finset V} :
    ∀ {n : ℕ} {S : Finset V}, S.card = n → S ⊆ T → S.Nonempty →
      ∀ {m : ℕ} {v : V} {H : Finset (Sym2 V)}, H.card = m →
        IsSteinerSpanning (deleteVertsGraph G (T \ insert v S)) (insert v S) H →
        optLE (dwAvoidCost G c T S v) (some (edgeSetCost c H)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihS =>
    intro S hScard hST hSne m
    induction m using Nat.strong_induction_on with
    | ind m ihH =>
      intro v H hHcard hHsp
      -- Pass to an inclusion-minimal subset `H₀ ⊆ H`
      obtain ⟨H₀, hH₀_sub, hH₀_min, hH₀_cost⟩ := exists_minimal_subset_steinerSpanning hc hHsp
      suffices hmain : optLE (dwAvoidCost G c T S v) (some (edgeSetCost c H₀)) by
        exact optLE_trans hmain hH₀_cost
      have hH₀_card_le : H₀.card ≤ m := hHcard ▸ Finset.card_le_card hH₀_sub
      obtain ⟨hH₀_G, hH₀_conn⟩ := hH₀_min.1
      rw [dwAvoidCost]
      simp only [hSne, ↓reduceDIte]
      by_cases h1 : S.card = 1
      · simp only [h1, ↓reduceDIte]
        obtain ⟨t, htS⟩ := Finset.card_eq_one.mp h1
        have hch : hSne.choose = t := Finset.mem_singleton.mp (htS ▸ hSne.choose_spec)
        rw [hch]
        have hdel_eq : T \ insert v S = (T.erase t).erase v := by
          ext x; rw [htS]; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]; tauto
        have hins_eq : insert v S = ({t, v} : Finset V) := by
          ext x; rw [htS]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hH₀_tv : IsSteinerSpanning (deleteVertsGraph G ((T.erase t).erase v)) {t, v} H₀ := by
          rw [← hdel_eq, ← hins_eq]; exact hH₀_min.1
        exact (avoidDist_spec (G := G) (c := c) T t v).2 H₀ hH₀_tv
      · simp only [h1, ↓reduceDIte]
        have hS2 : 2 ≤ S.card := by have := hSne.card_pos; omega
        let properSubs := S.powerset.filter (fun S₁ => S₁.Nonempty ∧ S₁ ≠ S)
        let merge := fun u => optMinFinset properSubs.attach (fun S₁ =>
          optAdd (dwAvoidCost G c T S₁.1 u) (dwAvoidCost G c T (S \ S₁.1) u))
        have hgoal_eq : optMinFinset (Finset.univ.filter (fun u => u ∉ T \ insert v S))
            (fun u => optAdd (merge u) (avoidDist G c T u v)) =
            optMinFinset (Finset.univ.filter (fun u => u ∉ T \ insert v S)) (fun u =>
              optAdd (optMinFinset properSubs.attach (fun S₁ =>
                optAdd (dwAvoidCost G c T S₁.1 u) (dwAvoidCost G c T (S \ S₁.1) u)))
                (avoidDist G c T u v)) := rfl
        -- Helper to bound the goal via a chosen `u ∉ T \ insert v S`
        have hstep_u : ∀ u : V, u ∉ T \ insert v S →
            optLE (optMinFinset (Finset.univ.filter (fun u => u ∉ T \ insert v S))
              (fun u => optAdd (merge u) (avoidDist G c T u v)))
              (optAdd (merge u) (avoidDist G c T u v)) := fun u hu =>
          optMinFinset_le (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
        have hmerge_le : ∀ (u : V) (S₁ : Finset V), S₁ ⊆ S → S₁.Nonempty → S₁ ≠ S →
            optLE (merge u) (optAdd (dwAvoidCost G c T S₁ u) (dwAvoidCost G c T (S \ S₁) u)) := by
          intro u S₁ hsub hne₁ hneq
          have hmem : S₁ ∈ properSubs :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hne₁, hneq⟩
          exact optMinFinset_le (a := ⟨S₁, hmem⟩) (Finset.mem_attach _ _)
        -- Case 1: `v ∈ S`
        by_cases hvS : v ∈ S
        · have hv_n : v ∉ T \ insert v S := fun h =>
            (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v S)
          have hS1_sub : ({v} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hvS
          have hS1_ne : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
          have hS1_neq : ({v} : Finset V) ≠ S := fun h => by
            have := congrArg Finset.card h; simp at this; omega
          have hS2_eq : S \ {v} = S.erase v := by ext x; simp [and_comm]
          have hS2_card : (S \ {v}).card < n := by
            rw [hS2_eq, Finset.card_erase_of_mem hvS]; omega
          have hS2_ne : (S \ {v}).Nonempty := by
            rw [← Finset.card_pos, hS2_eq, Finset.card_erase_of_mem hvS]; omega
          have hdw1 : dwAvoidCost G c T {v} v = some 0 := by
            rw [dwAvoidCost]
            have hne1 : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
            have hc1 : ({v} : Finset V).card = 1 := Finset.card_singleton v
            simp only [hne1, hc1, ↓reduceDIte]
            have hch : hne1.choose = v := Finset.mem_singleton.mp hne1.choose_spec
            rw [hch]
            exact avoidDist_self hc T v
          have hins_eq : insert v (S \ {v}) = S := by
            ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hxv : x = v <;> simp [hxv, hvS]
          have hins_vS : insert v S = S := Finset.insert_eq_of_mem hvS
          have hH₀_sp2 : IsSteinerSpanning (deleteVertsGraph G (T \ insert v (S \ {v})))
              (insert v (S \ {v})) H₀ := by
            rw [hins_eq]; rw [hins_vS] at hH₀_min; exact hH₀_min.1
          have hdw2 := ihS (S \ {v}).card hS2_card rfl (Finset.sdiff_subset.trans hST) hS2_ne
            rfl hH₀_sp2
          have h1_le := hstep_u v hv_n
          have h2_le := hmerge_le v {v} hS1_sub hS1_ne hS1_neq
          have h3_le := optAdd_mono h2_le (optLE_refl (avoidDist G c T v v))
          rw [hdw1, avoidDist_self hc T v] at h3_le
          rw [avoidDist_self hc T v] at h1_le
          have h4_le := optAdd_mono (optAdd_mono (optLE_refl (some 0)) hdw2)
            (optLE_refl (some 0))
          have hfinal := optLE_trans h1_le (optLE_trans h3_le h4_le)
          simpa [merge, properSubs, optAdd, optLE] using hfinal
        -- Case 2: `v ∉ S`
        · -- `v` must be incident to at least one edge of `H₀` (since `S.Nonempty` and `v ∉ S`)
          have ⟨s₀, hs₀⟩ := hSne
          have hvs₀_ne : s₀ ≠ v := fun h => hvS (h ▸ hs₀)
          have hreach_vs : (edgeGraph H₀).Reachable s₀ v :=
            hH₀_conn s₀ (Finset.mem_insert_of_mem hs₀) v (Finset.mem_insert_self v S)
          obtain ⟨e₀, he₀H, hve₀⟩ := exists_edge_inc_of_reachable_ne hreach_vs hvs₀_ne.symm
          have hdeg_pos : 1 ≤ edgeDeg H₀ v := by
            rw [edgeDeg_eq_card]
            exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀H, hve₀⟩⟩
          -- Subcase 2a: `2 ≤ edgeDeg H₀ v` (branching vertex -> `minimal_steiner_split`)
          by_cases hdeg2 : 2 ≤ edgeDeg H₀ v
          · obtain ⟨S₁, S₂, H₁, H₂, hS₁_ne, hS₂_ne, hdisjS, hunionS, hdisjH, hunionH,
              hH₁_sp, hH₂_sp, hH₁_av, hH₂_av⟩ := minimal_steiner_split hH₀_min hvS hdeg2
            have hS₁_sub : S₁ ⊆ S := by rw [← hunionS]; exact Finset.subset_union_left
            have hS₂_sub : S₂ ⊆ S := by rw [← hunionS]; exact Finset.subset_union_right
            have hS₂_eq : S \ S₁ = S₂ := by
              rw [← hunionS, Finset.union_sdiff_cancel_left hdisjS]
            have hS₁_neq : S₁ ≠ S := by
              intro hEq; obtain ⟨x, hx⟩ := hS₂_ne
              exact Finset.disjoint_left.mp hdisjS
                (hEq.symm ▸ (hunionS ▸ Finset.mem_union_right S₁ hx)) hx
            have hS₁_card : S₁.card < n := hScard ▸ Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hS₁_sub, hS₁_neq⟩)
            have hS₂_card : S₂.card < n := by
              have hS₂_neq : S₂ ≠ S := by
                intro hEq; obtain ⟨x, hx⟩ := hS₁_ne
                exact Finset.disjoint_left.mp hdisjS hx
                  (hEq.symm ▸ (hunionS ▸ Finset.mem_union_left S₂ hx))
              exact hScard ▸ Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hS₂_sub, hS₂_neq⟩)
            have hH₁_del : IsSteinerSpanning (deleteVertsGraph G (T \ insert v S₁))
                (insert v S₁) H₁ := by
              refine ⟨fun e he => ?_, hH₁_sp.2⟩
              have he_del := mem_deleteVertsGraph_edgeSet_iff.mp (hH₁_sp.1 e he)
              rw [mem_deleteVertsGraph_edgeSet_iff]
              refine ⟨he_del.1, fun z hz hze => ?_⟩
              obtain ⟨hzT, hzn1⟩ := Finset.mem_sdiff.mp hz
              by_cases hz2 : z ∈ S₂
              · exact hH₁_av e he z hze hz2
              · exact he_del.2 z (Finset.mem_sdiff.mpr ⟨hzT, fun h => by
                  rcases Finset.mem_insert.mp h with hEq | hzS
                  · exact hzn1 (hEq ▸ Finset.mem_insert_self v S₁)
                  · rw [← hunionS] at hzS
                    rcases Finset.mem_union.mp hzS with h1' | h2'
                    · exact hzn1 (Finset.mem_insert_of_mem h1')
                    · exact hz2 h2'⟩) hze
            have hH₂_del : IsSteinerSpanning (deleteVertsGraph G (T \ insert v S₂))
                (insert v S₂) H₂ := by
              refine ⟨fun e he => ?_, hH₂_sp.2⟩
              have he_del := mem_deleteVertsGraph_edgeSet_iff.mp (hH₂_sp.1 e he)
              rw [mem_deleteVertsGraph_edgeSet_iff]
              refine ⟨he_del.1, fun z hz hze => ?_⟩
              obtain ⟨hzT, hzn2⟩ := Finset.mem_sdiff.mp hz
              by_cases hz1 : z ∈ S₁
              · exact hH₂_av e he z hze hz1
              · exact he_del.2 z (Finset.mem_sdiff.mpr ⟨hzT, fun h => by
                  rcases Finset.mem_insert.mp h with hEq | hzS
                  · exact hzn2 (hEq ▸ Finset.mem_insert_self v S₂)
                  · rw [← hunionS] at hzS
                    rcases Finset.mem_union.mp hzS with h1' | h2'
                    · exact hz1 h1'
                    · exact hzn2 (Finset.mem_insert_of_mem h2')⟩) hze
            have hdw1 := ihS S₁.card hS₁_card rfl (hS₁_sub.trans hST) hS₁_ne rfl hH₁_del
            have hdw2 := ihS S₂.card hS₂_card rfl (hS₂_sub.trans hST) hS₂_ne rfl hH₂_del
            rw [← hS₂_eq] at hdw2
            have hv_n : v ∉ T \ insert v S := fun h =>
              (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v S)
            have h1_le := hstep_u v hv_n
            have h2_le := hmerge_le v S₁ hS₁_sub hS₁_ne hS₁_neq
            have h3_le := optAdd_mono h2_le (optLE_refl (avoidDist G c T v v))
            rw [avoidDist_self hc T v] at h3_le h1_le
            have h4_le := optAdd_mono (optAdd_mono hdw1 hdw2) (optLE_refl (some 0))
            have hcost_eq : edgeSetCost c H₁ + edgeSetCost c H₂ = edgeSetCost c H₀ := by
              rw [← edgeSetCost_union_of_disjoint c hdisjH, hunionH]
            have hfinal := optLE_trans h1_le (optLE_trans h3_le h4_le)
            simpa [merge, properSubs, optAdd, optLE, hcost_eq] using hfinal
          -- Subcase 2b: `edgeDeg H₀ v = 1`
          · have hdeg1 : edgeDeg H₀ v = 1 := by omega
            have he₀G := hH₀_G e₀ he₀H
            obtain ⟨w, hw_eq⟩ : ∃ w, e₀ = s(v, w) := by
              induction e₀ using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hve₀ with rfl | rfl
                · exact ⟨b, rfl⟩
                · exact ⟨a, Sym2.eq_swap⟩
            subst hw_eq
            have hvw_ne : v ≠ w := (deleteVertsGraph G (T \ insert v S)).ne_of_adj he₀G
            have hvw_G : G.Adj v w := G.mem_edgeSet.mp (mem_deleteVertsGraph_edgeSet_iff.mp he₀G).1
            have hw_not_forb : w ∉ T \ insert v S := fun hw =>
              (mem_deleteVertsGraph_edgeSet_iff.mp he₀G).2 w hw (Sym2.mem_mk_right v w)
            have hw_not_TS : w ∉ T \ S := fun hw => by
              obtain ⟨hwT, hwS⟩ := Finset.mem_sdiff.mp hw
              exact hw_not_forb (Finset.mem_sdiff.mpr ⟨hwT, fun h => by
                rcases Finset.mem_insert.mp h with hEq | hS
                · exact hvw_ne hEq.symm
                · exact hwS hS⟩)
            -- `s(v, w)` is the ONLY edge of `H₀` incident to `v`
            have huniq_v : ∀ e ∈ H₀, v ∈ e → e = s(v, w) := by
              intro e he hve
              have hcard1 : (H₀.filter (fun e => v ∈ e)).card = 1 := by
                rw [← edgeDeg_eq_card]; exact hdeg1
              obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hcard1
              have h1' : e ∈ ({e'} : Finset (Sym2 V)) :=
                he'_eq ▸ Finset.mem_filter.mpr ⟨he, hve⟩
              have h2' : s(v, w) ∈ ({e'} : Finset (Sym2 V)) :=
                he'_eq ▸ Finset.mem_filter.mpr ⟨he₀H, Sym2.mem_mk_left v w⟩
              exact (Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm
            let H' := H₀.erase s(v, w)
            have hH'_no_v : ∀ e ∈ H', v ∉ e := fun e he hve =>
              (Finset.mem_erase.mp he).1 (huniq_v e (Finset.mem_of_mem_erase he) hve)
            have hH'_card_lt : H'.card < m := by
              rw [Finset.card_erase_of_mem he₀H]
              have : 0 < H₀.card := Finset.card_pos.mpr ⟨s(v, w), he₀H⟩
              omega
            have hH'_cost_eq : edgeSetCost c H' + c s(v, w) = edgeSetCost c H₀ := by
              rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, add_comm,
                Finset.add_sum_erase H₀ c he₀H]
            -- `H'` spans `insert w S` since paths in `H₀` between vertices `≠ v` avoid `v`
            have hH'_reach : ∀ a ∈ insert w S, ∀ b ∈ insert w S, (edgeGraph H').Reachable a b := by
              have havoid_v : ∀ a b : V, a ≠ v → b ≠ v → (edgeGraph H₀).Reachable a b →
                  (edgeGraph H').Reachable a b := by
                intro a b hav hbv hr
                obtain ⟨p, hp⟩ := hr.exists_isPath
                -- A path in `edgeGraph H₀` with endpoints `≠ v` cannot pass through `v`
                -- (since `v` has degree `1` in `H₀`)
                have hno_vw : s(v, w) ∉ p.edges := by
                  intro hmem
                  have hv_supp : v ∈ p.support :=
                    SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
                  -- In a path `p` with `a ≠ v` and `b ≠ v`, `v` is an internal vertex so two
                  -- distinct edges of `p` are incident to `v`, contradicting `huniq_v`!
                  have hdeg_ge2 : ∀ {x y : V} (q : (edgeGraph H₀).Walk x y), q.IsPath →
                      x ≠ v → y ≠ v → v ∈ q.support → False := by
                    intro x y q
                    induction q with
                    | nil => intro _ hxv _ hv; simp at hv; exact hxv hv.symm
                    | @cons x₁ y₁ z₁ hxy r ih =>
                      intro hqp hx₁ hz₁ hv
                      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                      rcases hv with rfl | hvr
                      · exact hx₁ rfl
                      · by_cases hy₁v : y₁ = v
                        · subst hy₁v
                          cases r with
                          | nil => exact hz₁ rfl
                          | @cons _ y₂ _ hvy₂ r' =>
                            have he1 : s(x₁, y₁) = s(y₁, w) :=
                              huniq_v s(x₁, y₁) (edgeGraph_adj_iff.mp hxy).1 (Sym2.mem_mk_right _ _)
                            have he2 : s(y₁, y₂) = s(y₁, w) :=
                              huniq_v s(y₁, y₂) (edgeGraph_adj_iff.mp hvy₂).1 (Sym2.mem_mk_left _ _)
                            have hnd := hqp.edges_nodup
                            rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
                              List.nodup_cons] at hnd
                            exact hnd.1 (List.mem_cons.mpr (Or.inl (he1.trans he2.symm)))
                        · exact ih hqp.of_cons hy₁v hz₁ hvr
                  exact hdeg_ge2 p hp hav hbv hv_supp
                have hwalk : ∀ {x y : V} (q : (edgeGraph H₀).Walk x y), s(v, w) ∉ q.edges →
                    (edgeGraph H').Reachable x y := by
                  intro x y q
                  induction q with
                  | nil => intro _; exact SimpleGraph.Reachable.refl _
                  | @cons x₁ y₁ z₁ hxy r ih =>
                    intro hnm
                    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnm
                    push Not at hnm
                    have hadj' : (edgeGraph H').Adj x₁ y₁ :=
                      edgeGraph_adj_iff.mpr ⟨Finset.mem_erase.mpr
                        ⟨Ne.symm hnm.1, (edgeGraph_adj_iff.mp hxy).1⟩, hxy.ne⟩
                    exact hadj'.reachable.trans (ih hnm.2)
                exact hwalk p hno_vw
              have hw_in_H₀ : (edgeGraph H₀).Reachable v w :=
                (edgeGraph_adj_iff.mpr ⟨he₀H, hvw_ne⟩).reachable
              intro a ha b hb
              have hav : a ≠ v := by
                rcases Finset.mem_insert.mp ha with rfl | haS
                · exact hvw_ne.symm
                · exact fun h => hvS (h ▸ haS)
              have hbv : b ≠ v := by
                rcases Finset.mem_insert.mp hb with rfl | hbS
                · exact hvw_ne.symm
                · exact fun h => hvS (h ▸ hbS)
              have hra : (edgeGraph H₀).Reachable v a := by
                rcases Finset.mem_insert.mp ha with rfl | haS
                · exact hw_in_H₀
                · exact hH₀_conn v (Finset.mem_insert_self v S) a (Finset.mem_insert_of_mem haS)
              have hrb : (edgeGraph H₀).Reachable v b := by
                rcases Finset.mem_insert.mp hb with rfl | hbS
                · exact hw_in_H₀
                · exact hH₀_conn v (Finset.mem_insert_self v S) b (Finset.mem_insert_of_mem hbS)
              exact havoid_v a b hav hbv (hra.symm.trans hrb)
            have hH'_G_TS : ∀ e ∈ H', e ∈ (deleteVertsGraph G (T \ S)).edgeSet := by
              intro e he
              have he_del := mem_deleteVertsGraph_edgeSet_iff.mp
                (hH₀_G e (Finset.mem_of_mem_erase he))
              rw [mem_deleteVertsGraph_edgeSet_iff]
              refine ⟨he_del.1, fun z hz hze => ?_⟩
              by_cases hzv : z = v
              · exact hH'_no_v e he (hzv ▸ hze)
              · exact he_del.2 z (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h => by
                  rcases Finset.mem_insert.mp h with rfl | hzS
                  · exact hzv rfl
                  · exact (Finset.mem_sdiff.mp hz).2 hzS⟩) hze
            have havoid_wv : optLE (avoidDist G c T w v) (some (c s(v, w))) := by
              have hsp_e : IsSteinerSpanning (deleteVertsGraph G ((T.erase w).erase v)) {w, v}
                  {s(v, w)} := by
                refine ⟨fun e he => ?_, fun a ha b hb => ?_⟩
                · rw [Finset.mem_singleton] at he; subst he
                  rw [mem_deleteVertsGraph_edgeSet_iff]
                  refine ⟨G.mem_edgeSet.mpr hvw_G, fun z hz hze => ?_⟩
                  rcases Sym2.mem_iff.mp hze with rfl | rfl
                  · exact (Finset.mem_erase.mp hz).1 rfl
                  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 rfl
                · have hadj_e : (edgeGraph {s(v, w)}).Adj w v :=
                    edgeGraph_adj_iff.mpr ⟨by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _,
                      hvw_ne.symm⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact SimpleGraph.Reachable.refl _
                  · exact hadj_e.reachable
                  · exact hadj_e.symm.reachable
                  · exact SimpleGraph.Reachable.refl _
              have hle := (avoidDist_spec (G := G) (c := c) T w v).2 {s(v, w)} hsp_e
              have hcost : edgeSetCost c {s(v, w)} = c s(v, w) := by
                rw [edgeSetCost_eq_sum, Finset.sum_singleton]
              rwa [hcost] at hle
            -- Split on `w ∈ S` vs `w ∉ S` (hence `w ∉ T`)!
            by_cases hwS : w ∈ S
            · have hS1_sub : ({w} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hwS
              have hS1_ne : ({w} : Finset V).Nonempty := Finset.singleton_nonempty w
              have hS1_neq : ({w} : Finset V) ≠ S := fun h => by
                have := congrArg Finset.card h; simp at this; omega
              have hS2_eq : S \ {w} = S.erase w := by ext x; simp [and_comm]
              have hS2_card : (S \ {w}).card < n := by
                rw [hS2_eq, Finset.card_erase_of_mem hwS]; omega
              have hS2_ne : (S \ {w}).Nonempty := by
                rw [← Finset.card_pos, hS2_eq, Finset.card_erase_of_mem hwS]; omega
              have hins_eq : insert w (S \ {w}) = S := by
                ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
                by_cases hxw : x = w <;> simp [hxw, hwS]
              have hH'_sp2 : IsSteinerSpanning (deleteVertsGraph G (T \ insert w (S \ {w})))
                  (insert w (S \ {w})) H' := by
                rw [hins_eq]
                exact ⟨hH'_G_TS, fun a ha b hb =>
                  hH'_reach a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
              have hdw1 : dwAvoidCost G c T {w} w = some 0 := by
                rw [dwAvoidCost]
                have hne1 : ({w} : Finset V).Nonempty := Finset.singleton_nonempty w
                have hc1 : ({w} : Finset V).card = 1 := Finset.card_singleton w
                simp only [hne1, hc1, ↓reduceDIte]
                have hch : hne1.choose = w := Finset.mem_singleton.mp hne1.choose_spec
                rw [hch]
                exact avoidDist_self hc T w
              have hdw2 := ihS (S \ {w}).card hS2_card rfl (Finset.sdiff_subset.trans hST) hS2_ne
                rfl hH'_sp2
              have h1_le := hstep_u w hw_not_forb
              have h2_le := hmerge_le w {w} hS1_sub hS1_ne hS1_neq
              rw [hdw1] at h2_le
              have h3_le := optAdd_mono (optLE_trans h2_le
                (optAdd_mono (optLE_refl (some 0)) hdw2)) havoid_wv
              have hfinal := optLE_trans h1_le h3_le
              simpa [merge, properSubs, optAdd, optLE, hH'_cost_eq] using hfinal
            · -- `w ∉ S`, so `w ∉ T`!
              have hwT : w ∉ T := fun hw => hw_not_TS (Finset.mem_sdiff.mpr ⟨hw, hwS⟩)
              have hT_eq : T \ insert w S = T \ S := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
                exact ⟨fun ⟨hxT, hxn⟩ => ⟨hxT, fun hxS => hxn (Or.inr hxS)⟩,
                  fun ⟨hxT, hxS⟩ => ⟨hxT, fun h => by
                    rcases h with rfl | hS
                    · exact hwT hxT
                    · exact hxS hS⟩⟩
              have hH'_sp : IsSteinerSpanning (deleteVertsGraph G (T \ insert w S))
                  (insert w S) H' := by
                rw [hT_eq]; exact ⟨hH'_G_TS, hH'_reach⟩
              have hdw_w := ihH H'.card hH'_card_lt rfl hH'_sp
              -- Unfold `dwAvoidCost G c T S w` to extract the achieving `u*`
              cases hdw_val : dwAvoidCost G c T S w with
              | none => rw [hdw_val] at hdw_w; exact hdw_w.elim
              | some dw =>
                rw [hdw_val] at hdw_w
                rw [dwAvoidCost] at hdw_val
                simp only [hSne, h1, ↓reduceDIte] at hdw_val
                obtain ⟨u_star, hu_star_filt, hu_star_eq⟩ :=
                  exists_mem_of_optMinFinset_eq_some hdw_val
                have hu_star_n : u_star ∉ T \ insert w S := (Finset.mem_filter.mp hu_star_filt).2
                rw [hT_eq] at hu_star_n
                have hu_star_n' : u_star ∉ T \ insert v S := fun h =>
                  hu_star_n (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hS =>
                    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hS)⟩)
                have htri := avoidDist_triangle_of_notMem hc (u := u_star) hwT hvw_G.symm
                have h1_le := hstep_u u_star hu_star_n'
                have h2_le : optLE (optAdd (merge u_star) (avoidDist G c T u_star v))
                    (optAdd (optAdd (merge u_star) (avoidDist G c T u_star w))
                      (some (c s(w, v)))) := optAdd_le_assoc htri
                have h3_le : optLE (optAdd (optAdd (merge u_star) (avoidDist G c T u_star w))
                    (some (c s(w, v)))) (some (edgeSetCost c H₀)) := by
                  have hmu :
                      optAdd (merge u_star) (avoidDist G c T u_star w) = some dw := hu_star_eq
                  rw [hmu]
                  simp only [optAdd, optLE]
                  rw [Sym2.eq_swap]
                  change dw ≤ edgeSetCost c H' at hdw_w
                  linarith
                have hfinal := optLE_trans h1_le (optLE_trans h2_le h3_le)
                exact hfinal

/-- Exact minimum Steiner tree cost `smt(S)` in `G \ (T \ S)` computed directly from the
all-subsets Dreyfus–Wagner table `dwAvoidCost`. -/
noncomputable def dwSteinerCost (G : SimpleGraph V) (c : Sym2 V → ℝ) (T S : Finset V) : Option ℝ :=
  if hne : S.Nonempty then dwAvoidCost G c T S hne.choose else some 0

/-- **Exactness of `dwSteinerCost`**: for every `S ⊆ T`:
1. If `dwSteinerCost G c T S = some d`, there exists a Steiner tree `H` spanning `S` in
   `deleteVertsGraph G (T \ S)` with `edgeSetCost c H ≤ d`.
2. For every `H` spanning `S` in `deleteVertsGraph G (T \ S)`,
   `dwSteinerCost G c T S ≤ some (edgeSetCost c H)`. -/
theorem dwSteinerCost_spec {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {T S : Finset V} (hST : S ⊆ T) :
    (∀ d, dwSteinerCost G c T S = some d →
      ∃ H : Finset (Sym2 V),
        IsSteinerSpanning (deleteVertsGraph G (T \ S)) S H ∧ edgeSetCost c H ≤ d) ∧
    (∀ H : Finset (Sym2 V),
      IsSteinerSpanning (deleteVertsGraph G (T \ S)) S H →
        optLE (dwSteinerCost G c T S) (some (edgeSetCost c H))) := by
  unfold dwSteinerCost
  by_cases hne : S.Nonempty
  · simp only [hne, ↓reduceDIte]
    have hins : insert hne.choose S = S := Finset.insert_eq_of_mem hne.choose_spec
    constructor
    · intro d hd
      obtain ⟨H, hsp, hcost⟩ := dwAvoidCost_sound hc rfl hST hne hd
      rw [hins] at hsp
      exact ⟨H, hsp, hcost⟩
    · intro H hH
      rw [← hins] at hH
      exact dwAvoidCost_complete hc rfl hST hne rfl hH
  · simp only [hne, ↓reduceDIte]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    constructor
    · intro d hd
      simp only [Option.some.injEq] at hd
      refine ⟨∅, ⟨fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩, ?_⟩
      rw [edgeSetCost_empty, ← hd]
    · intro H _
      exact edgeSetCost_nonneg hc H

/-- **Operation-count bound for all-subsets Dreyfus–Wagner DP**: the total number of `(S, S₁, u)`
merge transitions plus `(S, u, v)` extension transitions over all `S ⊆ T` and `u, v ∈ V` is at
most `|V| · 3^|T| + |V|^2 · 2^|T|`. -/
def dwTotalTransitions (T : Finset V) : ℕ :=
  (∑ S ∈ T.powerset, Fintype.card V * (S.powerset.filter (fun S₁ => S₁.Nonempty ∧ S₁ ≠ S)).card) +
    (∑ _S ∈ T.powerset, Fintype.card V * Fintype.card V)

theorem dw_ops_bound (T : Finset V) :
    dwTotalTransitions T ≤
      Fintype.card V * 3 ^ T.card + (Fintype.card V) ^ 2 * 2 ^ T.card := by
  unfold dwTotalTransitions
  have h1 : ∑ S ∈ T.powerset,
      Fintype.card V * (S.powerset.filter (fun S₁ => S₁.Nonempty ∧ S₁ ≠ S)).card ≤
      Fintype.card V * 3 ^ T.card := by
    rw [← Finset.mul_sum, ← sum_powerset_two_pow T]
    refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S _ => ?_)
    calc (S.powerset.filter (fun S₁ => S₁.Nonempty ∧ S₁ ≠ S)).card
        ≤ S.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ S.card := Finset.card_powerset S
  have h2 : ∑ _S ∈ T.powerset, Fintype.card V * Fintype.card V =
      (Fintype.card V) ^ 2 * 2 ^ T.card := by
    rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
    ring
  omega

end DreyfusWagnerDP

end

end Papers.arxiv_2512_20180

