module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25023.Completeness
public import Papers.arxiv_2509_25023.RigidAlignedSoundness
public import Papers.arxiv_2509_25023.RigidCompleteness
public import Papers.arxiv_2509_25023.RigidX

/-!
# Worked Examples from the Paper

This module formalizes concrete worked examples from Baumgartner and Kutsia (`arXiv:2509.25023`)
on concrete ground nominal signatures (`Atom = Func = IVar = HVar = ℕ`):

## Main results

- `ex_sec3_generalization_chain` & `moreGeneral_not_wellFounded`: Section 3 (`main.tex:387-390`)
  strict generalization chain and non-well-foundedness of `≺`.
- `ex_equi_general`: Section 4 Example 2 (`main.tex:583-614`) equi-generality `T ≃ U`.
- `ex_simple_two_lggs_branch1` & `ex_simple_two_lggs_branch2`: Example 1 (`ex:simple-two-lggs`,
  `main.tex:535-581`) and Section 5 `rlcs` revisit (`main.tex:1006-1010`).
- `rlcsMinLen` & `ex_sec6_narH`: minimum-length `rlcs` rigidity filter (`main.tex:1051`) and
  Section 6 `Nar-H` example (`main.tex:1094-1096`).
-/

public section

namespace Papers.arxiv_2509_25023

section Examples

/-! ### Worked Examples from `main.tex` -/

/-- **Section 3 Example (`main.tex:387-390`)**: for `T = ⟨∅, f(a, b, a, b)⟩`,
`U = ⟨∅, f(c, c)⟩`, and `Γ₀ = {b # x, a # X, c # X}`, the terms-in-context
`G₁ = ⟨∅, f(X, X)⟩`, `G₂ = ⟨Γ₀, f(x, X, x, X)⟩`, and `G₃ = ⟨{d # X} ∪ Γ₀, f(x, X, x, X)⟩`
are generalizations of `T` and `U` with `G₁ ≺ G₂ ≺ G₃` (whereas `⟨Γ₀, f(X, X)⟩` is not a
generalization of `T` and `U` because `a # X ∈ Γ₀` conflicts with `X ↦ (a, b)`). -/
public theorem ex_sec3_generalization_chain :
    let T : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨∅, [.term (.app 0 [.term (.atom 0), .term (.atom 1),
        .term (.atom 0), .term (.atom 1)])]⟩
    let U : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨∅, [.term (.app 0 [.term (.atom 2), .term (.atom 2)])]⟩
    let Γ₀ : FreshCtx ℕ ℕ ℕ := {(1, .ivar 0), (0, .hvar 0), (2, .hvar 0)}
    let G₁ : TermInCtx ℕ ℕ ℕ ℕ := ⟨∅, [.term (.app 0 [.hvar 1 0, .hvar 1 0])]⟩
    let G₂ : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨Γ₀, [.term (.app 0 [.term (.ivar 1 0), .hvar 1 0, .term (.ivar 1 0), .hvar 1 0])]⟩
    let G₃ : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨insert (3, .hvar 0) Γ₀,
        [.term (.app 0 [.term (.ivar 1 0), .hvar 1 0, .term (.ivar 1 0), .hvar 1 0])]⟩
    IsGeneralization T U G₁ ∧ IsGeneralization T U G₂ ∧ IsGeneralization T U G₃ ∧
    StrictlyMoreGeneral G₁ G₂ ∧ StrictlyMoreGeneral G₂ G₃ ∧
    ¬ IsGeneralization T U ⟨Γ₀, [.term (.app 0 [.hvar 1 0, .hvar 1 0])]⟩ := by
  intro T U Γ₀ G₁ G₂ G₃
  have hG₃_gen : IsGeneralization T U G₃ := by
    rw [isGeneralization_iff]
    refine ⟨?_, ?_⟩
    · rw [moreGeneral_iff]
      let σT : Subst ℕ ℕ ℕ ℕ :=
        (Subst.singleIVar 0 (.atom 0)).comp (Subst.singleHVar 0 [.term (.atom 1)])
      refine ⟨σT, fun p hp ↦ ?_, by simp [G₃, T, σT, alphaEqHedge_refl]⟩
      simp only [G₃, Γ₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [σT, T]
    · rw [moreGeneral_iff]
      let σU : Subst ℕ ℕ ℕ ℕ :=
        (Subst.singleIVar 0 (.atom 2)).comp (Subst.singleHVar 0 [])
      refine ⟨σU, fun p hp ↦ ?_, by simp [G₃, U, σU, alphaEqHedge_refl]⟩
      simp only [G₃, Γ₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [σU, U]
  have h12_le : MoreGeneral G₁ G₂ := by
    rw [moreGeneral_iff]
    exact ⟨Subst.singleHVar 0 [.term (.ivar 1 0), .hvar 1 0], fun p hp ↦ by simp [G₁] at hp,
      by simp [G₁, G₂, alphaEqHedge_refl]⟩
  have h23_le : MoreGeneral G₂ G₃ := by
    rw [moreGeneral_iff]
    refine ⟨Subst.id, fun p hp ↦ ?_, by simp [G₂, G₃, alphaEqHedge_refl]⟩
    simp only [G₂, Γ₀, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [G₃, Γ₀]
  have h21_not : ¬ MoreGeneral G₂ G₁ := by
    intro h
    rcases moreGeneral_iff.mp h with ⟨σ, _, heq⟩
    simp only [G₂, G₁, Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_app,
      Subst.applyTerm_ivar, Subst.applyElem_hvar, Subst.applyHedge_nil, List.append_nil,
      permActTerm_one, permActHedge_one, alphaEqHedge_cons_cons, alphaEqElem_term_term,
      alphaEqTerm_app_app, alphaEqHedge_nil_nil, true_and, and_true] at heq
    have hlen := alphaEqHedge_length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hXlen : (σ.hvarMap 0).length = 0 := by omega
    have hXnil : σ.hvarMap 0 = [] := List.eq_nil_of_length_eq_zero hXlen
    rw [hXnil] at heq
    simp only [List.append_nil, List.nil_append, List.singleton_append,
      alphaEqHedge_cons_cons] at heq
    exact (by simp : ¬ AlphaEqElem ∅ (.term (σ.ivarMap 0)) (.hvar 1 0)) heq.1
  have h32_not : ¬ MoreGeneral G₃ G₂ := by
    intro h
    rcases moreGeneral_iff.mp h with ⟨σ, hfr, heq⟩
    simp only [G₃, G₂, Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_app,
      Subst.applyTerm_ivar, Subst.applyElem_hvar, Subst.applyHedge_nil, List.append_nil,
      permActTerm_one, permActHedge_one, alphaEqHedge_cons_cons, alphaEqElem_term_term,
      alphaEqTerm_app_app, alphaEqHedge_nil_nil, true_and, and_true] at heq
    have hlen := alphaEqHedge_length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hXlen : (σ.hvarMap 0).length = 1 := by omega
    rcases List.length_eq_one_iff.mp hXlen with ⟨r, hr⟩
    rw [hr] at heq
    simp only [List.cons_append, List.nil_append, alphaEqHedge_cons_cons] at heq
    cases r with
    | term _ => simp at heq
    | hvar π Y =>
      have hY0 : Y = 0 := by
        have h2 := heq.2.1
        simp only [alphaEqElem_hvar_hvar] at h2
        exact h2.1
      subst hY0
      have hfr3 := hfr (3, .hvar 0) (by simp [G₃])
      simp only [Subst.applyVar_hvar, hr, freshHedge_cons, freshElem_hvar, freshHedge_nil,
        and_true, G₂, Γ₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hfr3
      have hds := (alphaEqElem_hvar_hvar (Δ := Γ₀) (π₁ := π) (π₂ := 1) (X₁ := 0) (X₂ := 0)).mp
        heq.2.1 |>.2
      have h3fix : AtomPerm.apply π⁻¹ 3 = 3 := by
        by_contra hne
        have h3ds : 3 ∈ AtomPerm.ds π 1 := AtomPerm.mem_ds.mpr (by
          intro h3
          have h1 : AtomPerm.apply π⁻¹ (AtomPerm.apply π 3) = AtomPerm.apply π⁻¹ 3 :=
            congrArg (AtomPerm.apply π⁻¹) (by simpa using h3)
          simp only [AtomPerm.apply_inv_apply] at h1
          exact hne h1.symm)
        have hmem := hds 3 h3ds
        simp [Γ₀] at hmem
      simp [h3fix] at hfr3
  have hnotLit : ¬ IsGeneralization T U ⟨Γ₀, [.term (.app 0 [.hvar 1 0, .hvar 1 0])]⟩ := by
    intro h
    rcases moreGeneral_iff.mp (isGeneralization_iff.mp h).1 with ⟨σ, hfr, heq⟩
    simp only [T, Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_app,
      Subst.applyElem_hvar, Subst.applyHedge_nil, List.append_nil, permActHedge_one,
      alphaEqHedge_cons_cons, alphaEqElem_term_term, alphaEqTerm_app_app,
      alphaEqHedge_nil_nil, true_and, and_true] at heq
    have hlen := alphaEqHedge_length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have h2 : (σ.hvarMap 0).length = 2 := by omega
    rcases List.length_eq_two.mp h2 with ⟨r₁, r₂, hr⟩
    rw [hr] at heq
    simp only [List.cons_append, List.nil_append, alphaEqHedge_cons_cons] at heq
    have hfr0 := hfr (0, .hvar 0) (by simp [Γ₀])
    simp only [Subst.applyVar_hvar, hr, freshHedge_cons, freshHedge_nil, and_true] at hfr0
    cases r₁ with
    | hvar _ _ => simp at heq
    | term t₁ =>
      simp only [alphaEqElem_term_term] at heq
      have ht₁ := alphaEqTerm_eq_atom (alphaEqTerm_symm heq.1)
      subst ht₁
      simp [T] at hfr0
  have hG₂_gen : IsGeneralization T U G₂ :=
    isGeneralization_iff.mpr ⟨moreGeneral_trans h23_le (isGeneralization_iff.mp hG₃_gen).1,
      moreGeneral_trans h23_le (isGeneralization_iff.mp hG₃_gen).2⟩
  have hG₁_gen : IsGeneralization T U G₁ :=
    isGeneralization_iff.mpr ⟨moreGeneral_trans h12_le (isGeneralization_iff.mp hG₂_gen).1,
      moreGeneral_trans h12_le (isGeneralization_iff.mp hG₂_gen).2⟩
  exact ⟨hG₁_gen, hG₂_gen, hG₃_gen,
    strictlyMoreGeneral_iff.mpr ⟨h12_le, h21_not⟩,
    strictlyMoreGeneral_iff.mpr ⟨h23_le, h32_not⟩, hnotLit⟩

/-- **Non-well-foundedness of `≺` (`main.tex:389`)**: adding fresh atoms `k + 3 # X` one by one
produces a strictly ascending infinite chain `G 0 ≺ G 1 ≺ G 2 ≺ ...` of generalizations of
`⟨∅, f(a, b, a, b)⟩` and `⟨∅, f(c, c)⟩`, so the unrestricted ordering `≺` has no lgg. -/
public theorem moreGeneral_not_wellFounded :
    let T : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨∅, [.term (.app 0 [.term (.atom 0), .term (.atom 1),
        .term (.atom 0), .term (.atom 1)])]⟩
    let U : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨∅, [.term (.app 0 [.term (.atom 2), .term (.atom 2)])]⟩
    let Γ₀ : FreshCtx ℕ ℕ ℕ := {(1, .ivar 0), (0, .hvar 0), (2, .hvar 0)}
    let G : ℕ → TermInCtx ℕ ℕ ℕ ℕ := fun n ↦
      ⟨Γ₀ ∪ (Finset.range n).image (fun k ↦ (k + 3, .hvar 0)),
        [.term (.app 0 [.term (.ivar 1 0), .hvar 1 0, .term (.ivar 1 0), .hvar 1 0])]⟩
    (∀ n, IsGeneralization T U (G n)) ∧
    (∀ n, StrictlyMoreGeneral (G n) (G (n + 1))) ∧
    ¬ WellFounded (fun a b : TermInCtx ℕ ℕ ℕ ℕ ↦ StrictlyMoreGeneral b a) := by
  intro T U Γ₀ G
  have hgen : ∀ n, IsGeneralization T U (G n) := fun n ↦ by
    rw [isGeneralization_iff]
    refine ⟨?_, ?_⟩
    · rw [moreGeneral_iff]
      let σT : Subst ℕ ℕ ℕ ℕ :=
        (Subst.singleIVar 0 (.atom 0)).comp (Subst.singleHVar 0 [.term (.atom 1)])
      refine ⟨σT, fun p hp ↦ ?_, by simp [G, T, σT, alphaEqHedge_refl]⟩
      simp only [G, Γ₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range] at hp
      rcases hp with (rfl | rfl | rfl) | ⟨k, _, rfl⟩ <;> simp [σT, T]
    · rw [moreGeneral_iff]
      let σU : Subst ℕ ℕ ℕ ℕ :=
        (Subst.singleIVar 0 (.atom 2)).comp (Subst.singleHVar 0 [])
      refine ⟨σU, fun p hp ↦ ?_, by simp [G, U, σU, alphaEqHedge_refl]⟩
      simp only [G, Γ₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range] at hp
      rcases hp with (rfl | rfl | rfl) | ⟨k, _, rfl⟩ <;> simp [σU, U]
  have hstrict : ∀ n, StrictlyMoreGeneral (G n) (G (n + 1)) := fun n ↦ by
    rw [strictlyMoreGeneral_iff]
    refine ⟨?_, ?_⟩
    · rw [moreGeneral_iff]
      refine ⟨Subst.id, fun p hp ↦ ?_, by simp [G, alphaEqHedge_refl]⟩
      simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
      have hp' : p ∈ (G (n + 1)).ctx := by
        simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rcases hp with h | ⟨k, hk, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, rfl⟩
      rcases p with ⟨a, v⟩
      cases v <;> simpa using hp'
    · intro h
      rcases moreGeneral_iff.mp h with ⟨σ, hfr, heq⟩
      simp only [G, Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_app,
        Subst.applyTerm_ivar, Subst.applyElem_hvar, Subst.applyHedge_nil, List.append_nil,
        permActTerm_one, permActHedge_one, alphaEqHedge_cons_cons, alphaEqElem_term_term,
        alphaEqTerm_app_app, alphaEqHedge_nil_nil, true_and, and_true] at heq
      have hlen := alphaEqHedge_length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hXlen : (σ.hvarMap 0).length = 1 := by omega
      rcases List.length_eq_one_iff.mp hXlen with ⟨r, hr⟩
      rw [hr] at heq
      simp only [List.cons_append, List.nil_append, alphaEqHedge_cons_cons] at heq
      cases r with
      | term _ => simp at heq
      | hvar π Y =>
        have hY0 : Y = 0 := ((alphaEqElem_hvar_hvar ..).mp heq.2.1).1
        subst hY0
        have hds := ((alphaEqElem_hvar_hvar ..).mp heq.2.1).2
        have hmem_ctx : ∀ a : ℕ, (a, Var.hvar 0) ∈ (G n).ctx → a < n + 3 := by
          intro a ha
          simp only [G, Γ₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at ha
          rcases ha with (⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨k, hk, rfl, _⟩
          · cases h
          · omega
          · omega
          · omega
        have hfix : AtomPerm.apply π⁻¹ (n + 3) = n + 3 := by
          by_contra hne
          have hds_n : n + 3 ∈ AtomPerm.ds π 1 := AtomPerm.mem_ds.mpr (by
            intro h3
            have h1 : AtomPerm.apply π⁻¹ (AtomPerm.apply π (n + 3)) =
                AtomPerm.apply π⁻¹ (n + 3) := congrArg (AtomPerm.apply π⁻¹) (by simpa using h3)
            simp only [AtomPerm.apply_inv_apply] at h1
            exact hne h1.symm)
          have hlt := hmem_ctx (n + 3) (hds (n + 3) hds_n)
          omega
        have hfr_n := hfr (n + 3, .hvar 0) (by
          simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩)
        simp only [Subst.applyVar_hvar, hr, freshHedge_cons, freshElem_hvar, freshHedge_nil,
          and_true, hfix] at hfr_n
        have hlt := hmem_ctx (n + 3) hfr_n
        omega
  refine ⟨hgen, hstrict, fun hwf ↦ ?_⟩
  have hacc : ∀ x, Acc (fun a b : TermInCtx ℕ ℕ ℕ ℕ ↦ StrictlyMoreGeneral b a) x →
      ∀ k, x = G k → False := by
    intro x h
    induction h with
    | intro y _ ih =>
      rintro k rfl
      exact ih (G (k + 1)) (hstrict k) (k + 1) rfl
  exact hacc (G 0) (hwf.apply (G 0)) 0 rfl

/-- **Section 4 Example 2 (`main.tex:583-614`)**: `T = ⟨∅, f(Y, (a b)·Y)⟩` and
`U = ⟨{a # Z₂}, f(Z₁, Z₂, (a b)·Z₁, (a b)·Z₂)⟩` are equi-general (`T ≃ U`). -/
public theorem ex_equi_general :
    let π : AtomPerm ℕ := AtomPerm.swap 0 1
    let T : TermInCtx ℕ ℕ ℕ ℕ := ⟨∅, [.term (.app 0 [.hvar 1 0, .hvar π 0])]⟩
    let U : TermInCtx ℕ ℕ ℕ ℕ :=
      ⟨{(0, .hvar 2)}, [.term (.app 0 [.hvar 1 1, .hvar 1 2, .hvar π 1, .hvar π 2])]⟩
    EquiGeneral T U := by
  intro π T U
  rw [equiGeneral_iff]
  refine ⟨?_, ?_⟩
  · rw [moreGeneral_iff]
    refine ⟨Subst.singleHVar 0 [.hvar 1 1, .hvar 1 2], fun p hp ↦ by simp [T] at hp, ?_⟩
    simp [T, U, alphaEqHedge_refl]
  · rw [moreGeneral_iff]
    let σ : Subst ℕ ℕ ℕ ℕ :=
      (Subst.singleHVar 1 [.hvar 1 0]).comp (Subst.singleHVar 2 [])
    refine ⟨σ, fun p hp ↦ ?_, ?_⟩
    · simp only [U, Finset.mem_singleton] at hp
      subst hp
      simp [σ]
    · simp [T, U, σ, alphaEqHedge_refl]

private theorem state_init_eq_cons (s t : Hedge ℕ ℕ ℕ ℕ) :
    State.init (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (HVar := ℕ) 0 s t =
      ⟨(∅ : Finset _).cons ⟨.hvar 0, s, t⟩ (Finset.notMem_empty _), ∅, ∅, Subst.id⟩ := by
  ext <;> simp

/-- **Example 1 Branch 1 (`ex:simple-two-lggs`, `main.tex:535-559`) and Section 5 `rlcs` revisit
(`main.tex:1006-1010`)**: for `s = c.f(a, c)`, `t = b.f(b, c)`, `A = {a, b, c}`, `Δ = ∅`,
the rigid calculus `VNAU_R` with `R = rlcs` (and hence also `VNAU`) derives a final state
computing `⟨{b # V, c # V, a # W, b # W}, b.f(V, b, W)⟩`, which is an `A`-based
`rlcs`-generalization of `⟨∅, s⟩` and `⟨∅, t⟩`. -/
public theorem ex_simple_two_lggs_branch1 :
    let A : Finset ℕ := {0, 1, 2}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let s : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 2 (.app 0 [.term (.atom 0), .term (.atom 2)]))]
    let t : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 2)]))]
    ∃ (V W : ℕ) (S : Finset (AUP ℕ ℕ ℕ ℕ)) (Γ : FreshCtx ℕ ℕ ℕ)
      (σR σU : Subst ℕ ℕ ℕ ℕ),
      V ≠ W ∧
      VNAURDerivPlus A rlcs Δ (State.init 0 s t) ⟨∅, S, Γ, σR⟩ ∧
      VNAUDerivPlus A Δ (State.init 0 s t) ⟨∅, S, Γ, σU⟩ ∧
      IsFinalStateR A rlcs Δ ⟨∅, S, Γ, σR⟩ ∧
      IsFinalState A Δ ⟨∅, S, Γ, σU⟩ ∧
      σR.hvarMap 0 = [.term (.abs 1 (.app 0 [.hvar 1 V, .term (.atom 1), .hvar 1 W]))] ∧
      σU.hvarMap 0 = [.term (.abs 1 (.app 0 [.hvar 1 V, .term (.atom 1), .hvar 1 W]))] ∧
      Γ = {(1, .hvar V), (2, .hvar V), (0, .hvar W), (1, .hvar W)} ∧
      IsRGeneralization A rlcs ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σR.hvarMap 0⟩ := by
  classical
  intro A Δ s t
  -- Step 1: Abs-T with c = 1
  have hmem0 : ⟨.hvar 0, s, t⟩ ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hinit_eq := state_init_eq_cons s t
  let st0 : State ℕ ℕ ℕ ℕ := ⟨(∅ : Finset _).cons ⟨.hvar 0, s, t⟩ hmem0, ∅, ∅, Subst.id⟩
  obtain ⟨y, hfy⟩ : ∃ y : ℕ, Var.ivar y ∉ State.usedVars Δ st0 :=
    ⟨freshIVar _, freshIVar_notMem _⟩
  have hy_not : ⟨.ivar y,
      [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
      [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩ ∉
      (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have h1c : (1 : ℕ) ∈ A := by simp [A]
  have hf1 : FreshTerm Δ 1 (.abs 2 (.app 0 [.term (.atom 0), .term (.atom 2)])) := by simp
  have hf2 : FreshTerm Δ 1 (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 2)])) := by simp
  have hstep1R : VNAURStep A rlcs Δ st0
      ⟨(∅ : Finset _).cons ⟨.ivar y,
        [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
        [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩
        hy_not, ∅, ∅, Subst.id.comp (Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y)))⟩ :=
    VNAURStep.absT hmem0 h1c hf1 hf2 hfy hy_not
  have hstep1U : VNAUStep A Δ st0
      ⟨(∅ : Finset _).cons ⟨.ivar y,
        [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
        [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩
        hy_not, ∅, ∅, Subst.id.comp (Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y)))⟩ :=
    VNAUStep.absT hmem0 h1c hf1 hf2 hfy hy_not
  have hsw1 : permActTerm (AtomPerm.swap 1 2)
      (.app 0 [.term (.atom 0), .term (.atom 2)] : Term ℕ ℕ ℕ ℕ) =
      .app 0 [.term (.atom 0), .term (.atom 1)] := by
    simp [AtomPerm.apply_swap_of_ne]
  let σ1 : Subst ℕ ℕ ℕ ℕ := Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y))
  have hy_not' : (⟨.ivar y, [.term (.app 0 [.term (.atom 0), .term (.atom 1)])],
      [.term (.app 0 [.term (.atom 1), .term (.atom 2)])]⟩ : AUP ℕ ℕ ℕ ℕ) ∉ (∅ : Finset _) :=
    Finset.notMem_empty _
  let st1 : State ℕ ℕ ℕ ℕ :=
    ⟨(∅ : Finset _).cons ⟨.ivar y, [.term (.app 0 [.term (.atom 0), .term (.atom 1)])],
      [.term (.app 0 [.term (.atom 1), .term (.atom 2)])]⟩ hy_not', ∅, ∅, σ1⟩
  have hst1_eq : (⟨(∅ : Finset _).cons ⟨.ivar y,
      [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
      [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩
      hy_not, ∅, ∅, Subst.id.comp σ1⟩ : State ℕ ℕ ℕ ℕ) = st1 := by
    simp [st1, hsw1]
  rw [hst1_eq] at hstep1R hstep1U
  -- Step 2: Dec-T
  obtain ⟨Z, hfZ⟩ : ∃ Z : ℕ, Var.hvar Z ∉ State.usedVars Δ st1 :=
    ⟨freshHVar _, freshHVar_notMem _⟩
  have hZ_not : (⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
      [.term (.atom 1), .term (.atom 2)]⟩ : AUP ℕ ℕ ℕ ℕ) ∉ (∅ : Finset _) := Finset.notMem_empty _
  let σ2 : Subst ℕ ℕ ℕ ℕ := σ1.comp (Subst.singleVarTerm (.ivar y) (.app 0 [.hvar 1 Z]))
  let st2 : State ℕ ℕ ℕ ℕ :=
    ⟨(∅ : Finset _).cons ⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
      [.term (.atom 1), .term (.atom 2)]⟩ hZ_not, ∅, ∅, σ2⟩
  have hstep2R : VNAURStep A rlcs Δ st1 st2 := VNAURStep.decT hy_not' hfZ hZ_not
  have hstep2U : VNAUStep A Δ st1 st2 := VNAUStep.decT hy_not' hfZ hZ_not
  -- Step 3: alignment `[(1, 0)] ∈ rlcs`
  have hal_mem : [(1, 0)] ∈ rlcs.aligns
      (hseq ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ))
      (hseq ([.term (.atom 1), .term (.atom 2)] : Hedge ℕ ℕ ℕ ℕ)) := by
    rw [mem_rlcs_iff]
    have hal1 : IsAlignment (hseq ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ))
        (hseq ([.term (.atom 1), .term (.atom 2)] : Hedge ℕ ℕ ℕ ℕ)) [(1, 0)] := by
      rw [isAlignment_iff]
      refine ⟨by simp, by simp, fun p hp ↦ ?_⟩
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp,
        by simp⟩
    refine ⟨hal1, by simp, ?_⟩
    have hle := alignment_length_le_lcsLength hal1
    rcases exists_alignment_length_eq_lcsLength
        (hseq ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ))
        (hseq ([.term (.atom 1), .term (.atom 2)] : Hedge ℕ ℕ ℕ ℕ)) with ⟨al', hal', hlen'⟩
    have hval' := isAlignment_iff.mp hal'
    have hle1 : al'.length ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ al'.length := by omega
      rcases al' with _ | ⟨p0, _ | ⟨p1, rest⟩⟩
      · simp at hge2
      · simp at hge2
      · rcases hval'.2.2 p0 (by simp) with ⟨hp0_1, hp0_2, hheq, _⟩
        rcases hval'.2.2 p1 (by simp) with ⟨hp1_1, hp1_2, _, _⟩
        have hlt1 : p0.1 < p1.1 := by
          have h := hval'.1; simp only [List.map_cons, List.pairwise_cons] at h
          exact h.1 p1.1 (by simp)
        have hlt2 : p0.2 < p1.2 := by
          have h := hval'.2.1; simp only [List.map_cons, List.pairwise_cons] at h
          exact h.1 p1.2 (by simp)
        simp only [length_hseq, List.length_cons, List.length_nil] at hp0_1 hp0_2 hp1_1 hp1_2
        have hp0_eq : p0 = (0, 0) := Prod.ext (by omega) (by omega)
        simp only [hp0_eq, hseq_cons, hseq_nil, List.getElem_cons_zero, headElem_term,
          headTerm_atom] at hheq
        cases hheq
    simp only [List.length_cons, List.length_nil] at hle ⊢
    omega
  -- Choose `V, V'` fresh for `st2` (forming `st2a`), then `W', W` fresh for `st2 ∪ st2a`.
  obtain ⟨V, hV_fr⟩ : ∃ V : ℕ, Var.hvar V ∉ State.usedVars Δ st2 :=
    ⟨freshHVar _, freshHVar_notMem _⟩
  obtain ⟨V', hV'_fr, hVV'⟩ : ∃ V' : ℕ, Var.hvar V' ∉ State.usedVars Δ st2 ∧ V ≠ V' :=
    ⟨freshHVar (insert (Var.hvar V) (State.usedVars Δ st2)),
      fun h ↦ freshHVar_notMem _ (Finset.mem_insert_of_mem h),
      fun h ↦ freshHVar_notMem (insert (Var.hvar V) (State.usedVars Δ st2))
        (by rw [← h]; exact Finset.mem_insert_self _ _)⟩
  let eV : AUP ℕ ℕ ℕ ℕ := ⟨.hvar V, [.term (.atom 0)], []⟩
  let eV' : AUP ℕ ℕ ℕ ℕ := ⟨.hvar V', [.term (.atom 1)], [.term (.atom 1), .term (.atom 2)]⟩
  have heV'_not : eV' ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have heV_not_V' : eV ∉ (∅ : Finset _).cons eV' heV'_not := by simp [eV, eV', hVV']
  let σ2a : Subst ℕ ℕ ℕ ℕ := σ2.comp (Subst.singleHVar Z [.hvar 1 V, .hvar 1 V'])
  let st2a : State ℕ ℕ ℕ ℕ := ⟨((∅ : Finset _).cons eV' heV'_not).cons eV heV_not_V', ∅, ∅, σ2a⟩
  have hstep3Ua : VNAUStep A Δ st2 st2a :=
    VNAUStep.decH (s₁ := [.term (.atom 0)]) (s₂ := [.term (.atom 1)])
      (q₁ := []) (q₂ := [.term (.atom 1), .term (.atom 2)])
      hZ_not (Or.inl rfl) (by simp) hV_fr hV'_fr hVV' heV'_not heV_not_V'
  obtain ⟨W', hW'_not_u⟩ : ∃ W' : ℕ,
      Var.hvar W' ∉ State.usedVars Δ st2 ∪ State.usedVars Δ st2a :=
    ⟨freshHVar _, freshHVar_notMem _⟩
  obtain ⟨W, hW_not_u, hW'W⟩ : ∃ W : ℕ,
      Var.hvar W ∉ State.usedVars Δ st2 ∪ State.usedVars Δ st2a ∧ W' ≠ W :=
    ⟨freshHVar (insert (Var.hvar W') (State.usedVars Δ st2 ∪ State.usedVars Δ st2a)),
      fun h ↦ freshHVar_notMem _ (Finset.mem_insert_of_mem h),
      fun h ↦ freshHVar_notMem (insert (Var.hvar W') (State.usedVars Δ st2 ∪ State.usedVars Δ st2a))
        (by rw [← h]; exact Finset.mem_insert_self _ _)⟩
  have hV_in_st2a : Var.hvar V ∈ State.usedVars Δ st2a :=
    State.mem_usedVars_iff.mpr
      (Or.inl ⟨eV, Finset.mem_cons_self (h := heV_not_V') _ _, AUP.var_mem_vars eV⟩)
  have hVW' : V ≠ W' := fun h ↦
    hW'_not_u (Finset.mem_union_right _ (h ▸ hV_in_st2a))
  have hVW : V ≠ W := fun h ↦
    hW_not_u (Finset.mem_union_right _ (h ▸ hV_in_st2a))
  have hW'_fr2 : Var.hvar W' ∉ State.usedVars Δ st2 := fun h ↦
    hW'_not_u (Finset.mem_union_left _ h)
  have hW_fr2 : Var.hvar W ∉ State.usedVars Δ st2 := fun h ↦
    hW_not_u (Finset.mem_union_left _ h)
  have hW'_fr2a : Var.hvar W' ∉ State.usedVars Δ st2a := fun h ↦
    hW'_not_u (Finset.mem_union_right _ h)
  have hW_fr2a : Var.hvar W ∉ State.usedVars Δ st2a := fun h ↦
    hW_not_u (Finset.mem_union_right _ h)
  let eW' : AUP ℕ ℕ ℕ ℕ := ⟨.hvar W', [.term (.atom 1)], [.term (.atom 1)]⟩
  let eW : AUP ℕ ℕ ℕ ℕ := ⟨.hvar W, [], [.term (.atom 2)]⟩
  have hdecAUPs : decRAUPs [V, W', W] [(1, 0)] [.term (.atom 0), .term (.atom 1)]
      [.term (.atom 1), .term (.atom 2)] = [eV, eW', eW] := by
    have hlen_d : (decRAUPs [V, W', W] [(1, 0)]
        ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ)
        ([.term (.atom 1), .term (.atom 2)] : Hedge ℕ ℕ ℕ ℕ)).length = 3 :=
      decRAUPs_length (s := ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ))
        (q := ([.term (.atom 1), .term (.atom 2)] : Hedge ℕ ℕ ℕ ℕ)) rfl
    apply List.ext_getElem (by simp [hlen_d])
    intro k h1 _
    have hk : k < 2 * ([(1, 0)] : List (ℕ × ℕ)).length + 1 := by simp at h1 ⊢; omega
    have hg := decRAUPs_getElem (Ys := [V, W', W]) (al := [(1, 0)])
      (s := ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ))
      (q := ([.term (.atom 1), .term (.atom 2)] : Hedge ℕ ℕ ℕ ℕ)) rfl k hk
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk012 with rfl | rfl | rfl <;>
      simpa [alignPieces_eq_aux, eV, eW', eW] using hg
  have hW_not : eW ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hV_not : eV ∉ (∅ : Finset _).cons eW hW_not := by
    simp [eV, eW, hVW]
  have hW'_not : eW' ∉ ((∅ : Finset _).cons eW hW_not).cons eV hV_not := by
    simp [eW', eV, eW, hVW'.symm, hW'W]
  let P3 : Finset (AUP ℕ ℕ ℕ ℕ) := (((∅ : Finset _).cons eW hW_not).cons eV hV_not).cons eW' hW'_not
  let σ3 : Subst ℕ ℕ ℕ ℕ :=
    σ2.comp (Subst.singleHVar Z [.hvar 1 V, .hvar 1 W', .hvar 1 W])
  let st3 : State ℕ ℕ ℕ ℕ := ⟨P3, ∅, ∅, σ3⟩
  have hstep3R : VNAURStep A rlcs Δ st2 st3 := by
    have hP3 : ∀ e, e ∈ P3 ↔ e ∈ (∅ : Finset _) ∨
        e ∈ decRAUPs [V, W', W] [(1, 0)] [.term (.atom 0), .term (.atom 1)]
          [.term (.atom 1), .term (.atom 2)] := by
      intro e; rw [hdecAUPs]
      simp only [P3, Finset.mem_cons, Finset.notMem_empty, List.mem_cons, List.not_mem_nil,
        or_false, false_or]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    have hnd : ([V, W', W] : List ℕ).Nodup := by simp [hVW', hVW, hW'W]
    have hfrY : ∀ Y ∈ ([V, W', W] : List ℕ), Var.hvar Y ∉ State.usedVars Δ st2 := by
      intro Y hY; simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
      rcases hY with rfl | rfl | rfl
      · exact hV_fr
      · exact hW'_fr2
      · exact hW_fr2
    have hstep := VNAURStep.decR (A := A) (R := rlcs) (Δ := Δ) (Ys := [V, W', W])
      hZ_not (by simp) hal_mem (by simp) rfl hnd hfrY hP3
    exact hstep
  have hV'_not_eV : eV' ∉ ({eV} : Finset (AUP ℕ ℕ ℕ ℕ)) := by simp [eV, eV', hVV'.symm]
  have hP2a_eq : ((∅ : Finset _).cons eV' heV'_not).cons eV heV_not_V' =
      ({eV} : Finset _).cons eV' hV'_not_eV := by
    ext x; simp only [Finset.mem_cons, Finset.mem_singleton, Finset.notMem_empty, or_false]
    exact or_comm
  have hW'_not_eV : eW ∉ ({eV} : Finset (AUP ℕ ℕ ℕ ℕ)) := by simp [eW, eV, hVW.symm]
  have hW'_not_cons : eW' ∉ ({eV} : Finset _).cons eW hW'_not_eV := by
    simp [eW', eV, eW, hVW'.symm, hW'W]
  have hP3_eq : (({eV} : Finset _).cons eW hW'_not_eV).cons eW' hW'_not_cons = P3 := by
    ext x
    simp only [P3, Finset.mem_cons, Finset.mem_singleton, Finset.notMem_empty, or_false]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  let σ3U : Subst ℕ ℕ ℕ ℕ := σ2a.comp (Subst.singleHVar V' [.hvar 1 W', .hvar 1 W])
  have hstep3Ub : VNAUStep A Δ st2a ⟨P3, ∅, ∅, σ3U⟩ := by
    have hW'_fr_cons : Var.hvar W' ∉ State.usedVars Δ
        ⟨({eV} : Finset _).cons eV' hV'_not_eV, ∅, ∅, σ2a⟩ := by
      rwa [← hP2a_eq]
    have hW_fr_cons : Var.hvar W ∉ State.usedVars Δ
        ⟨({eV} : Finset _).cons eV' hV'_not_eV, ∅, ∅, σ2a⟩ := by
      rwa [← hP2a_eq]
    have hst := VNAUStep.decH (A := A) (Δ := Δ) (S := ∅) (Γ := ∅) (σ := σ2a)
      (s₁ := [.term (.atom 1)]) (s₂ := [])
      (q₁ := [.term (.atom 1)]) (q₂ := [.term (.atom 2)])
      hV'_not_eV (Or.inr ⟨rfl, rfl⟩) (by simp)
      hW'_fr_cons hW_fr_cons
      hW'W hW'_not_eV hW'_not_cons
    dsimp only [st2a, σ3U]
    rw [hP2a_eq, ← hP3_eq]
    exact hst
  -- Common tail from `P3` with any `σ_base`: Tri-T(W'), Sol-R/Sol-H(V), Sol-R/Sol-H(W)
  let Γ_final : FreshCtx ℕ ℕ ℕ := {(1, .hvar V), (2, .hvar V), (0, .hvar W), (1, .hvar W)}
  let S_final : Finset (AUP ℕ ℕ ℕ ℕ) := {eV, eW}
  have hsolV_eq : solFreshCtx (Func := ℕ) A Δ (.hvar V) [.term (.atom 0)] [] =
      {(1, .hvar V), (2, .hvar V)} := by
    ext ⟨a, v⟩
    simp only [mem_solFreshCtx, A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, ha, hfL, _⟩
      rcases ha with rfl | rfl | rfl
      · simp at hfL
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hsolW_eq : solFreshCtx (Func := ℕ) A Δ (.hvar W) [] [.term (.atom 2)] =
      {(0, .hvar W), (1, .hvar W)} := by
    ext ⟨a, v⟩
    simp only [mem_solFreshCtx, A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, ha, _, hfR⟩
      rcases ha with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · simp at hfR
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hΓ_union : solFreshCtx (Func := ℕ) A Δ (.hvar W) [] [.term (.atom 2)] ∪
      (solFreshCtx (Func := ℕ) A Δ (.hvar V) [.term (.atom 0)] [] ∪ ∅) = Γ_final := by
    rw [hsolW_eq, hsolV_eq]
    ext x; simp [Γ_final]; tauto
  have htailR : ∀ σ_b : Subst ℕ ℕ ℕ ℕ,
      VNAURDerivPlus A rlcs Δ ⟨P3, ∅, ∅, σ_b⟩
        ⟨∅, S_final, Γ_final, σ_b.comp (Subst.singleVarTerm (.hvar W') (.atom 1))⟩ := by
    intro σ_b
    let σ_b' := σ_b.comp (Subst.singleVarTerm (.hvar W') (.atom 1))
    have h4 : VNAURStep A rlcs Δ ⟨P3, ∅, ∅, σ_b⟩
        ⟨((∅ : Finset _).cons eW hW_not).cons eV hV_not, ∅, ∅, σ_b'⟩ :=
      VNAURStep.triT hW'_not
    have hcondV : SolRCond rlcs [.term (.atom 0)] ([] : Hedge ℕ ℕ ℕ ℕ) := by
      rw [solRCond_iff]
      refine ⟨by simp, by simp, fun al hal ↦ ?_⟩
      have hval := isAlignment_iff.mp (rlcs.valid _ _ al hal)
      rcases al with _ | ⟨p, _⟩
      · rfl
      · have hp := hval.2.2 p (by simp); simp at hp
    have hcondW : SolRCond rlcs ([] : Hedge ℕ ℕ ℕ ℕ) [.term (.atom 2)] := by
      rw [solRCond_iff]
      refine ⟨by simp, by simp, fun al hal ↦ ?_⟩
      have hval := isAlignment_iff.mp (rlcs.valid _ _ al hal)
      rcases al with _ | ⟨p, _⟩
      · rfl
      · have hp := hval.2.2 p (by simp); simp at hp
    have h5 : VNAURStep A rlcs Δ
        ⟨((∅ : Finset _).cons eW hW_not).cons eV hV_not, ∅, ∅, σ_b'⟩
        ⟨(∅ : Finset _).cons eW hW_not, {eV},
          solFreshCtx (Func := ℕ) A Δ (.hvar V) [.term (.atom 0)] [] ∪ ∅, σ_b'⟩ :=
      VNAURStep.solR hV_not hcondV (fun e ↦ by simp [eV])
    have h6 : VNAURStep A rlcs Δ
        ⟨(∅ : Finset _).cons eW hW_not, {eV},
          solFreshCtx (Func := ℕ) A Δ (.hvar V) [.term (.atom 0)] [] ∪ ∅, σ_b'⟩
        ⟨∅, S_final, Γ_final, σ_b'⟩ := by
      rw [← hΓ_union]
      exact VNAURStep.solR hW_not hcondW (fun e ↦ by simp [S_final, eW, or_comm])
    exact Relation.TransGen.head h4 (Relation.TransGen.head h5 (Relation.TransGen.single h6))
  have htailU : ∀ σ_b : Subst ℕ ℕ ℕ ℕ,
      VNAUDerivPlus A Δ ⟨P3, ∅, ∅, σ_b⟩
        ⟨∅, S_final, Γ_final, σ_b.comp (Subst.singleVarTerm (.hvar W') (.atom 1))⟩ := by
    intro σ_b
    let σ_b' := σ_b.comp (Subst.singleVarTerm (.hvar W') (.atom 1))
    have h4 : VNAUStep A Δ ⟨P3, ∅, ∅, σ_b⟩
        ⟨((∅ : Finset _).cons eW hW_not).cons eV hV_not, ∅, ∅, σ_b'⟩ :=
      VNAUStep.triT hW'_not
    have h5 : VNAUStep A Δ
        ⟨((∅ : Finset _).cons eW hW_not).cons eV hV_not, ∅, ∅, σ_b'⟩
        ⟨(∅ : Finset _).cons eW hW_not, {eV},
          solFreshCtx (Func := ℕ) A Δ (.hvar V) [.term (.atom 0)] [] ∪ ∅, σ_b'⟩ :=
      VNAUStep.solH hV_not rfl (fun e ↦ by simp [eV])
    have h6 : VNAUStep A Δ
        ⟨(∅ : Finset _).cons eW hW_not, {eV},
          solFreshCtx (Func := ℕ) A Δ (.hvar V) [.term (.atom 0)] [] ∪ ∅, σ_b'⟩
        ⟨∅, S_final, Γ_final, σ_b'⟩ := by
      rw [← hΓ_union]
      exact VNAUStep.solH hW_not rfl (fun e ↦ by simp [S_final, eW, or_comm])
    exact Relation.TransGen.head h4 (Relation.TransGen.head h5 (Relation.TransGen.single h6))
  let σR : Subst ℕ ℕ ℕ ℕ := σ3.comp (Subst.singleVarTerm (.hvar W') (.atom 1))
  let σU : Subst ℕ ℕ ℕ ℕ := σ3U.comp (Subst.singleVarTerm (.hvar W') (.atom 1))
  have hderivR : VNAURDerivPlus A rlcs Δ (State.init 0 s t) ⟨∅, S_final, Γ_final, σR⟩ := by
    rw [hinit_eq]
    exact Relation.TransGen.head hstep1R
      (Relation.TransGen.head hstep2R (Relation.TransGen.head hstep3R (htailR σ3)))
  have hderivU : VNAUDerivPlus A Δ (State.init 0 s t) ⟨∅, S_final, Γ_final, σU⟩ := by
    rw [hinit_eq]
    exact Relation.TransGen.head hstep1U
      (Relation.TransGen.head hstep2U
        (Relation.TransGen.head hstep3Ua (Relation.TransGen.head hstep3Ub (htailU σ3U))))
  have hfinal_any : ∀ σ_any : Subst ℕ ℕ ℕ ℕ, IsFinalState A Δ ⟨∅, S_final, Γ_final, σ_any⟩ := by
    intro σ_any
    rw [isFinalState_iff]
    intro st' hst
    generalize hst_eq : (⟨∅, S_final, Γ_final, σ_any⟩ : State ℕ ℕ ℕ ℕ) = st at hst
    cases hst with
    | triT hm | triH hm | decT hm _ _ | decH hm _ _ _ _ _ _ _ | absT hm _ _ _ _ _
    | solT hm _ _ | solH hm _ _ =>
      have hP := (congrArg State.P hst_eq).symm
      simp at hP
    | @mer _ S₀ _ _ e₁ e₂ π h₁ h₂ _ _ heqL _ =>
      have hEq : (S₀.cons e₁ h₁).cons e₂ h₂ = S_final := (congrArg State.S hst_eq).symm
      have he1 : e₁ ∈ S_final := by
        rw [← hEq]; exact Finset.mem_cons_of_mem (Finset.mem_cons_self _ _)
      have he2 : e₂ ∈ S_final := by
        rw [← hEq]; exact Finset.mem_cons_self _ _
      have hne12 : e₁ ≠ e₂ := fun h ↦ h₂ (h ▸ Finset.mem_cons_self _ _)
      have hlenL := alphaEqHedge_length heqL
      simp only [length_permActHedge] at hlenL
      simp only [S_final, Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
      · exact hne12 rfl
      · simp [eV, eW] at hlenL
      · simp [eV, eW] at hlenL
      · exact hne12 rfl
    | @narT _ S₀ _ _ X₀ t₁ t₂ _ hmem _ _ =>
      have hEq : S₀.cons ⟨.hvar X₀, [.term t₁], [.term t₂]⟩ hmem = S_final :=
        (congrArg State.S hst_eq).symm
      have hmem' : ⟨.hvar X₀, [.term t₁], [.term t₂]⟩ ∈ S_final := by
        rw [← hEq]; exact Finset.mem_cons_self _ _
      simp only [S_final, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h | h <;> simp [eV, eW] at h
  have hfinalU : IsFinalState A Δ ⟨∅, S_final, Γ_final, σU⟩ := hfinal_any σU
  have hfinalR : IsFinalStateR A rlcs Δ ⟨∅, S_final, Γ_final, σR⟩ :=
    (isFinalStateR_iff_isFinalState_of_emptyP rfl).mpr (hfinal_any σR)
  have hVneW' : (Var.hvar V : Var ℕ ℕ) ≠ Var.hvar W' := fun h ↦ hVW' (Var.hvar.inj h)
  have hWneW' : (Var.hvar W : Var ℕ ℕ) ≠ Var.hvar W' := fun h ↦ hW'W (Var.hvar.inj h).symm
  have hy1 : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (HVar := ℕ) (.ivar y)
      (.app 0 [.hvar 1 Z])).ivarMap y = .app 0 [.hvar 1 Z] := by
    have := Subst.singleVarTerm_applyVar_self (Atom := ℕ) (Func := ℕ) (HVar := ℕ)
      (.ivar y) (.app 0 [.hvar 1 Z])
    simpa only [Subst.applyVar_ivar, Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq,
      and_true] using this
  have hV' : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (.hvar W') (.atom 1)).hvarMap
      V = [.hvar 1 V] := by
    simpa only [Subst.applyVar_hvar, Hedge.ofVar_hvar] using
      Subst.singleVarTerm_applyVar_ne (Func := ℕ) hVneW' (.atom 1)
  have hW'' : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (.hvar W') (.atom 1)).hvarMap
      W' = [.term (.atom 1)] := by
    simpa only [Subst.applyVar_hvar] using
      Subst.singleVarTerm_applyVar_self (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (.hvar W') (.atom 1)
  have hW'2 : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (.hvar W') (.atom 1)).hvarMap
      W = [.hvar 1 W] := by
    simpa only [Subst.applyVar_hvar, Hedge.ofVar_hvar] using
      Subst.singleVarTerm_applyVar_ne (Func := ℕ) hWneW' (.atom 1)
  have hσR0 : σR.hvarMap 0 =
      [.term (.abs 1 (.app 0 [.hvar 1 V, .term (.atom 1), .hvar 1 W]))] := by
    simp only [σR, σ3, σ2, σ1, Subst.comp_hvarMap]
    rw [← Subst.applyVar_hvar (Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y))) 0,
      Subst.singleVarTerm_applyVar_self]
    simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
      Subst.applyTerm_ivar, permActTerm_one, Subst.applyHedge_nil, List.append_nil, hy1,
      Subst.applyTerm_app, Subst.applyElem_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
      permActHedge_one, hV', hW'', hW'2, List.cons_append, List.nil_append]
  have hσU0 : σU.hvarMap 0 =
      [.term (.abs 1 (.app 0 [.hvar 1 V, .term (.atom 1), .hvar 1 W]))] := by
    simp only [σU, σ3U, σ2a, σ2, σ1, Subst.comp_hvarMap]
    rw [← Subst.applyVar_hvar (Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y))) 0,
      Subst.singleVarTerm_applyVar_self]
    simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
      Subst.applyTerm_ivar, permActTerm_one, Subst.applyHedge_nil, List.append_nil, hy1,
      Subst.applyTerm_app, Subst.applyElem_hvar, Subst.singleHVar_hvarMap, ↓reduceIte, hVV',
      permActHedge_one, hV', hW'', hW'2, List.cons_append, List.nil_append]
  have hsA : Hedge.IsBasedOn A s := by
    rw [Hedge.isBasedOn_iff]
    intro a ha
    simp only [s, atomsHedge_cons, atomsElem_term, atomsTerm_abs, atomsTerm_app, atomsTerm_atom,
      atomsHedge_nil, Finset.union_empty, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [A, Finset.mem_insert, Finset.mem_singleton] <;>
      decide
  have htA : Hedge.IsBasedOn A t := by
    rw [Hedge.isBasedOn_iff]
    intro a ha
    simp only [t, atomsHedge_cons, atomsElem_term, atomsTerm_abs, atomsTerm_app, atomsTerm_atom,
      atomsHedge_nil, Finset.union_empty, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [A, Finset.mem_insert, Finset.mem_singleton] <;>
      decide
  have hnoBlocked : ∀ e ∈ S_final, ¬ (∃ a t₁ b t₂,
      e.lhs = [.term (.abs a t₁)] ∧ e.rhs = [.term (.abs b t₂)]) := by
    intro e he ⟨_, _, _, _, hL, hR⟩
    simp only [S_final, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [eV, eW] at hL hR
  have hRgen : IsRGeneralization A rlcs ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ_final, σR.hvarMap 0⟩ :=
    vnaur_rigid_soundness rlcs_isMaximal hsA htA (by simp [s]) (by simp [t]) hderivR hnoBlocked
  exact ⟨V, W, S_final, Γ_final, σR, σU, hVW, hderivR, hderivU, hfinalR, hfinalU,
    hσR0, hσU0, rfl, hRgen⟩

/-- **Example 1 Branch 2 (`ex:simple-two-lggs`, `main.tex:560-578`)**: for `s = c.f(a, c)`,
`t = b.f(b, c)`, `A = {a, b, c}`, `Δ = ∅`, the second `VNAU` branch derives a final state
computing `⟨{c # z}, b.f(z, (b a)(c b)·z)⟩` via `Abs-T`, `Dec-T`, `Dec-H`, `Sol-T` (×2),
`Mer`, and `Nar-T`. -/
public theorem ex_simple_two_lggs_branch2 :
    let A : Finset ℕ := {0, 1, 2}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let s : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 2 (.app 0 [.term (.atom 0), .term (.atom 2)]))]
    let t : Hedge ℕ ℕ ℕ ℕ := [.term (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 2)]))]
    let π : AtomPerm ℕ := AtomPerm.swap 1 0 * AtomPerm.swap 2 1
    ∃ (z : ℕ) (S : Finset (AUP ℕ ℕ ℕ ℕ)) (Γ : FreshCtx ℕ ℕ ℕ) (σ : Subst ℕ ℕ ℕ ℕ),
      VNAUDerivPlus A Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
      IsFinalState A Δ ⟨∅, S, Γ, σ⟩ ∧
      σ.hvarMap 0 = [.term (.abs 1 (.app 0 [.term (.ivar 1 z), .term (.ivar π z)]))] ∧
      Γ = {(2, .ivar z)} ∧
      IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩ := by
  classical
  intro A Δ s t π
  -- Steps 1 & 2: Abs-T (c = 1) and Dec-T
  have hmem0 : ⟨.hvar 0, s, t⟩ ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hinit_eq := state_init_eq_cons s t
  let st0 : State ℕ ℕ ℕ ℕ := ⟨(∅ : Finset _).cons ⟨.hvar 0, s, t⟩ hmem0, ∅, ∅, Subst.id⟩
  obtain ⟨y, hfy⟩ : ∃ y : ℕ, Var.ivar y ∉ State.usedVars Δ st0 :=
    ⟨freshIVar _, freshIVar_notMem _⟩
  have hy_not : ⟨.ivar y,
      [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
      [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩ ∉
      (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hstep1 : VNAUStep A Δ st0
      ⟨(∅ : Finset _).cons ⟨.ivar y,
        [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
        [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩
        hy_not, ∅, ∅, Subst.id.comp (Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y)))⟩ :=
    VNAUStep.absT hmem0 (by simp [A]) (by simp) (by simp) hfy hy_not
  have hsw1 : permActTerm (AtomPerm.swap 1 2)
      (.app 0 [.term (.atom 0), .term (.atom 2)] : Term ℕ ℕ ℕ ℕ) =
      .app 0 [.term (.atom 0), .term (.atom 1)] := by
    simp [AtomPerm.apply_swap_of_ne]
  let σ1 : Subst ℕ ℕ ℕ ℕ := Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y))
  have hy_not' : (⟨.ivar y, [.term (.app 0 [.term (.atom 0), .term (.atom 1)])],
      [.term (.app 0 [.term (.atom 1), .term (.atom 2)])]⟩ : AUP ℕ ℕ ℕ ℕ) ∉ (∅ : Finset _) :=
    Finset.notMem_empty _
  let st1 : State ℕ ℕ ℕ ℕ :=
    ⟨(∅ : Finset _).cons ⟨.ivar y, [.term (.app 0 [.term (.atom 0), .term (.atom 1)])],
      [.term (.app 0 [.term (.atom 1), .term (.atom 2)])]⟩ hy_not', ∅, ∅, σ1⟩
  have hst1_eq : (⟨(∅ : Finset _).cons ⟨.ivar y,
      [.term (permActTerm (AtomPerm.swap 1 2) (.app 0 [.term (.atom 0), .term (.atom 2)]))],
      [.term (permActTerm (AtomPerm.swap 1 1) (.app 0 [.term (.atom 1), .term (.atom 2)]))]⟩
      hy_not, ∅, ∅, Subst.id.comp σ1⟩ : State ℕ ℕ ℕ ℕ) = st1 := by
    simp [st1, hsw1]
  rw [hst1_eq] at hstep1
  obtain ⟨Z, hfZ⟩ : ∃ Z : ℕ, Var.hvar Z ∉ State.usedVars Δ st1 :=
    ⟨freshHVar _, freshHVar_notMem _⟩
  have hZ_not : (⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
      [.term (.atom 1), .term (.atom 2)]⟩ : AUP ℕ ℕ ℕ ℕ) ∉ (∅ : Finset _) := Finset.notMem_empty _
  let σ2 : Subst ℕ ℕ ℕ ℕ := σ1.comp (Subst.singleVarTerm (.ivar y) (.app 0 [.hvar 1 Z]))
  let st2 : State ℕ ℕ ℕ ℕ :=
    ⟨(∅ : Finset _).cons ⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
      [.term (.atom 1), .term (.atom 2)]⟩ hZ_not, ∅, ∅, σ2⟩
  have hstep2 : VNAUStep A Δ st1 st2 := VNAUStep.decT hy_not' hfZ hZ_not
  -- Step 3: Dec-H splitting (0, 1) and (1, 2) into Z₁ : 0 ≜ 1 and Z₂ : 1 ≜ 2
  obtain ⟨Z₁, Z₂, hfZ₁, hfZ₂, hZ₁₂⟩ :
      ∃ Z₁ Z₂ : ℕ, Var.hvar Z₁ ∉ State.usedVars Δ st2 ∧
        Var.hvar Z₂ ∉ State.usedVars Δ st2 ∧ Z₁ ≠ Z₂ :=
    ⟨freshHVar _, freshHVar₂ _, freshHVar_notMem _, freshHVar₂_notMem _,
      (freshHVar₂_ne _).symm⟩
  let e1 : AUP ℕ ℕ ℕ ℕ := ⟨.hvar Z₁, [.term (.atom 0)], [.term (.atom 1)]⟩
  let e2 : AUP ℕ ℕ ℕ ℕ := ⟨.hvar Z₂, [.term (.atom 1)], [.term (.atom 2)]⟩
  have he2_not : e2 ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have he1_not : e1 ∉ (∅ : Finset _).cons e2 he2_not := by simp [e1, e2, hZ₁₂]
  let σ3 : Subst ℕ ℕ ℕ ℕ := σ2.comp (Subst.singleHVar Z [.hvar 1 Z₁, .hvar 1 Z₂])
  let st3 : State ℕ ℕ ℕ ℕ := ⟨((∅ : Finset _).cons e2 he2_not).cons e1 he1_not, ∅, ∅, σ3⟩
  have hstep3 : VNAUStep A Δ st2 st3 :=
    VNAUStep.decH (s₁ := [.term (.atom 0)]) (s₂ := [.term (.atom 1)])
      (q₁ := [.term (.atom 1)]) (q₂ := [.term (.atom 2)])
      hZ_not (Or.inr ⟨rfl, rfl⟩) (by simp) hfZ₁ hfZ₂ hZ₁₂ he2_not he1_not
  -- Steps 4 & 5: Sol-T on Z₁ and Z₂
  have hsol1 : SolTCond (Func := ℕ) A Δ (.term (.atom 0)) (.term (.atom 1)) :=
    solTCond_iff.mpr (Or.inr (Or.inl (by simp)))
  have hsol2 : SolTCond (Func := ℕ) A Δ (.term (.atom 1)) (.term (.atom 2)) :=
    solTCond_iff.mpr (Or.inr (Or.inl (by simp)))
  have hctx1 : solFreshCtx (Func := ℕ) A Δ (.hvar Z₁) [.term (.atom 0)] [.term (.atom 1)] =
      {(2, .hvar Z₁)} := by
    ext ⟨a, v⟩
    simp only [mem_solFreshCtx, A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, ha, hfL, hfR⟩
      rcases ha with rfl | rfl | rfl
      · simp at hfL
      · simp at hfR
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; simp
  have hctx2 : solFreshCtx (Func := ℕ) A Δ (.hvar Z₂) [.term (.atom 1)] [.term (.atom 2)] =
      {(0, .hvar Z₂)} := by
    ext ⟨a, v⟩
    simp only [mem_solFreshCtx, A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, ha, hfL, hfR⟩
      rcases ha with rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp at hfL
      · simp at hfR
    · rintro ⟨rfl, rfl⟩; simp
  have he1_S : e1 ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have he2_S : e2 ∉ (∅ : Finset _).cons e1 he1_S := by simp [e1, e2, hZ₁₂.symm]
  let st4 : State ℕ ℕ ℕ ℕ :=
    ⟨(∅ : Finset _).cons e2 he2_not, (∅ : Finset _).cons e1 he1_S, {(2, .hvar Z₁)}, σ3⟩
  have hstep4 : VNAUStep A Δ st3 st4 := by
    have h := VNAUStep.solT (A := A) (Δ := Δ) (S := ∅) (Γ := ∅) (σ := σ3)
      (S' := (∅ : Finset _).cons e1 he1_S) he1_not hsol1 (fun e ↦ by simp [e1])
    simpa [st3, st4, hctx1] using h
  let Γ5 : FreshCtx ℕ ℕ ℕ := {(0, .hvar Z₂), (2, .hvar Z₁)}
  let st5 : State ℕ ℕ ℕ ℕ := ⟨∅, ((∅ : Finset _).cons e1 he1_S).cons e2 he2_S, Γ5, σ3⟩
  have hstep5 : VNAUStep A Δ st4 st5 := by
    have h := VNAUStep.solT (A := A) (Δ := Δ) (S := (∅ : Finset _).cons e1 he1_S)
      (Γ := {(2, .hvar Z₁)}) (σ := σ3)
      (S' := ((∅ : Finset _).cons e1 he1_S).cons e2 he2_S)
      he2_not hsol2 (fun e ↦ by simp [e2])
    have hU : solFreshCtx (Func := ℕ) A Δ (.hvar Z₂) [.term (.atom 1)] [.term (.atom 2)] ∪
        {(2, .hvar Z₁)} = Γ5 := by rw [hctx2]; ext x; simp [Γ5]
    simpa [st4, st5, hU] using h
  -- Step 6: Mer with π = swap 1 0 * swap 2 1
  have hπA : AtomPerm.IsBasedOn A π :=
    AtomPerm.isBasedOn_mul (AtomPerm.isBasedOn_swap (by simp [A]) (by simp [A]))
      (AtomPerm.isBasedOn_swap (by simp [A]) (by simp [A]))
  have hπ0 : AtomPerm.apply π 0 = 1 := by simp [π, AtomPerm.apply_swap_of_ne]
  have hπ1 : AtomPerm.apply π 1 = 2 := by simp [π, AtomPerm.apply_swap_of_ne]
  have hπinv0 : AtomPerm.apply π⁻¹ 0 = 2 := by
    simp [π]
  have hsc12 : SortCompat (Var.hvar Z₁ : Var ℕ ℕ) (Var.hvar Z₂) := by
    rw [sortCompat_iff]; intro _ h; cases h
  have hne12 : (Var.hvar Z₁ : Var ℕ ℕ) ≠ Var.hvar Z₂ := fun h ↦ hZ₁₂ (Var.hvar.inj h)
  have hmer_ctx : instCtx Γ5 (Subst.merSubst (Func := ℕ) (.hvar Z₁) (.hvar Z₂) π) =
      {(2, .hvar Z₁)} := by
    let θm : Subst ℕ ℕ ℕ ℕ := Subst.merSubst (.hvar Z₁) (.hvar Z₂) π
    have hm1 : θm.applyVar (.hvar Z₁) = [.hvar 1 Z₁] := by
      simpa using Subst.merSubst_applyVar_ne (Func := ℕ) (χ₁ := .hvar Z₁) hne12 π
    have hm2 : θm.applyVar (.hvar Z₂) = [.hvar π Z₁] := by
      simpa using Subst.merSubst_applyVar_self (Func := ℕ) hsc12 π
    have hfr_all : ∀ p ∈ Γ5,
        FreshHedge ({(2, .hvar Z₁)} : FreshCtx ℕ ℕ ℕ) p.1 (θm.applyVar p.2) := by
      intro p hp
      simp only [Γ5, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [hm2]; simp [hπinv0]
      · rw [hm1]; simp
    apply Finset.Subset.antisymm (instCtx_subset_of_forall_fresh hfr_all)
    intro q hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    have hres : RespectsCtx Γ5 θm := (respectsCtx_and_instCtx_subset_iff.mpr hfr_all).1
    have hf := freshHedge_instCtx hres (2, .hvar Z₁) (by simp [Γ5])
    rw [hm1] at hf
    simpa using hf
  let σ6 : Subst ℕ ℕ ℕ ℕ := σ3.comp (Subst.merSubst (.hvar Z₁) (.hvar Z₂) π)
  let st6 : State ℕ ℕ ℕ ℕ := ⟨∅, (∅ : Finset _).cons e1 he1_S, {(2, .hvar Z₁)}, σ6⟩
  have hstep6 : VNAUStep A Δ st5 st6 := by
    have h := VNAUStep.mer (A := A) (Δ := Δ) (P := ∅) (Γ := Γ5) (σ := σ3)
      he1_S he2_S hsc12 hπA
      (by simp [e1, e2, hπ0, alphaEqHedge_refl]) (by simp [e1, e2, hπ1, alphaEqHedge_refl])
    simpa [st5, st6, σ6, e1, e2, hmer_ctx] using h
  -- Step 7: Nar-T replacing Z₁ by fresh individual variable z
  obtain ⟨z, hfz⟩ : ∃ z : ℕ, Var.ivar z ∉ State.usedVars Δ st6 :=
    ⟨freshIVar _, freshIVar_notMem _⟩
  let ez : AUP ℕ ℕ ℕ ℕ := ⟨.ivar z, [.term (.atom 0)], [.term (.atom 1)]⟩
  have hez_not : ez ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hnar_ctx : instCtx ({(2, .hvar Z₁)} : FreshCtx ℕ ℕ ℕ)
      (Subst.singleHVar (Func := ℕ) Z₁ [.term (.ivar 1 z)]) = {(2, .ivar z)} := by
    let θn : Subst ℕ ℕ ℕ ℕ := Subst.singleHVar Z₁ [.term (.ivar 1 z)]
    have hfr_all : ∀ p ∈ ({(2, .hvar Z₁)} : FreshCtx ℕ ℕ ℕ),
        FreshHedge ({(2, .ivar z)} : FreshCtx ℕ ℕ ℕ) p.1 (θn.applyVar p.2) := by
      intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      simp [θn]
    apply Finset.Subset.antisymm (instCtx_subset_of_forall_fresh hfr_all)
    intro q hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    have hres : RespectsCtx ({(2, .hvar Z₁)} : FreshCtx ℕ ℕ ℕ) θn :=
      (respectsCtx_and_instCtx_subset_iff.mpr hfr_all).1
    have hf := freshHedge_instCtx hres (2, .hvar Z₁) (by simp)
    simpa [θn] using hf
  let σ7 : Subst ℕ ℕ ℕ ℕ := σ6.comp (Subst.singleHVar Z₁ [.term (.ivar 1 z)])
  let st7 : State ℕ ℕ ℕ ℕ := ⟨∅, (∅ : Finset _).cons ez hez_not, {(2, .ivar z)}, σ7⟩
  have hstep7 : VNAUStep A Δ st6 st7 := by
    have h := VNAUStep.narT (A := A) (Δ := Δ) he1_S hfz hez_not
    simpa [st6, st7, σ7, e1, ez, hnar_ctx] using h
  have hderiv : VNAUDerivPlus A Δ (State.init 0 s t) st7 := by
    rw [hinit_eq]
    exact Relation.TransGen.head hstep1
      (Relation.TransGen.head hstep2
        (Relation.TransGen.head hstep3
          (Relation.TransGen.head hstep4
            (Relation.TransGen.head hstep5
              (Relation.TransGen.head hstep6 (Relation.TransGen.single hstep7))))))
  have hfinal : IsFinalState A Δ st7 := by
    rw [isFinalState_iff]
    intro st' hst
    generalize hst7 : st7 = st at hst
    cases hst with
    | triT hm | triH hm | decT hm _ _ | decH hm _ _ _ _ _ _ _ | absT hm _ _ _ _ _
    | solT hm _ _ | solH hm _ _ =>
      have hP := (congrArg State.P hst7).symm
      simp [st7] at hP
    | @mer _ S₀ _ _ ea eb _ h₁ h₂ _ _ _ _ =>
      have hS := congrArg State.S hst7
      have hcard := congrArg Finset.card hS
      simp only [st7, Finset.card_cons, Finset.card_empty] at hcard
      omega
    | @narT _ S₀ _ _ X₀ t₁ t₂ _ hmem _ _ =>
      have hS : S₀.cons ⟨.hvar X₀, [.term t₁], [.term t₂]⟩ hmem =
          (∅ : Finset _).cons ez hez_not := (congrArg State.S hst7).symm
      have hmem' : ⟨.hvar X₀, [.term t₁], [.term t₂]⟩ ∈ (∅ : Finset _).cons ez hez_not := by
        rw [← hS]; exact Finset.mem_cons_self _ _
      simp [ez] at hmem'
  have hσ70 : σ7.hvarMap 0 =
      [.term (.abs 1 (.app 0 [.term (.ivar 1 z), .term (.ivar π z)]))] := by
    simp only [σ7, σ6, σ3, σ2, σ1, Subst.comp_hvarMap]
    rw [← Subst.applyVar_hvar (Subst.singleVarTerm (.hvar 0) (.abs 1 (.ivar 1 y))) 0,
      Subst.singleVarTerm_applyVar_self]
    simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
      Subst.applyTerm_ivar, permActTerm_one, Subst.applyHedge_nil, List.append_nil]
    have hy1 : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (.ivar y)
        (.app 0 [.hvar 1 Z])).ivarMap y = .app 0 [.hvar 1 Z] := by
      simpa using Subst.singleVarTerm_applyVar_self (Atom := ℕ) (Func := ℕ) (HVar := ℕ)
        (.ivar y) (.app 0 [.hvar 1 Z])
    rw [hy1]
    simp only [Subst.applyTerm_app, Subst.applyHedge_cons, Subst.applyElem_hvar,
      Subst.singleHVar_hvarMap, ↓reduceIte, permActHedge_one, Subst.applyHedge_nil,
      List.append_nil]
    have hm1 : (Subst.merSubst (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (.hvar Z₁) (.hvar Z₂) π).hvarMap
        Z₁ = [.hvar 1 Z₁] := by
      simpa using Subst.merSubst_applyVar_ne (Func := ℕ) (χ₁ := .hvar Z₁) hne12 π
    have hm2 : (Subst.merSubst (Atom := ℕ) (Func := ℕ) (IVar := ℕ) (.hvar Z₁) (.hvar Z₂) π).hvarMap
        Z₂ = [.hvar π Z₁] := by
      simpa using Subst.merSubst_applyVar_self (Func := ℕ) hsc12 π
    simp [hm1, hm2]
  have hsA : Hedge.IsBasedOn A s := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [s, A] at ha ⊢; tauto
  have htA : Hedge.IsBasedOn A t := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [t, A] at ha ⊢; tauto
  have hgen : IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨{(2, .ivar z)}, σ7.hvarMap 0⟩ :=
    vnau_soundness hsA htA (by simp [s]) (by simp [t]) hderiv
  exact ⟨z, (∅ : Finset _).cons ez hez_not, {(2, .ivar z)}, σ7, hderiv, hfinal, hσ70, rfl, hgen⟩

/-- Rigidity function filtering `rlcs` to alignments of length at least `k` on non-singleton
hedges, while preserving singleton rigid matches (`main.tex:1051`). -/
public def rlcsMinLen {Atom Func IVar HVar : Type*} [DecidableEq Atom] [DecidableEq Func]
    [DecidableEq IVar] [DecidableEq HVar] (k : ℕ) : RigidityFn Atom Func IVar HVar where
  aligns w₁ w₂ :=
    {al ∈ rlcs.aligns w₁ w₂ | (w₁.length = 1 ∧ w₂.length = 1) ∨ k ≤ al.length}
  valid _ _ _ hal := rlcs.valid _ _ _ hal.1

private theorem rlcsMinLen_singleton_mem {Atom Func IVar HVar : Type*}
    [DecidableEq Atom] [DecidableEq Func] [DecidableEq IVar] [DecidableEq HVar] (k : ℕ)
    {h : HeadSym Atom Func IVar HVar} (hrig : h.isRigid) :
    [(0, 0)] ∈ (rlcsMinLen k).aligns [h] [h] := by
  refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
  rw [mem_rlcs_iff]
  have hal1 : IsAlignment [h] [h] [(0, 0)] := by
    rw [isAlignment_iff]
    refine ⟨by simp, by simp, fun p hp ↦ ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by simp, by simp, rfl, hrig⟩
  refine ⟨hal1, by simp, ?_⟩
  have hle := alignment_length_le_lcsLength hal1
  rcases exists_alignment_length_eq_lcsLength [h] [h] with ⟨al', hal', hlen'⟩
  have hval := isAlignment_iff.mp hal'
  have hle1 : al'.length ≤ 1 := by
    rcases al' with _ | ⟨p0, _ | ⟨p1, rest⟩⟩
    · simp
    · simp
    · rcases hval.2.2 p1 (by simp) with ⟨hp1_lt, _⟩
      have hlt : p0.1 < p1.1 := by
        have h1 := hval.1; simp only [List.map_cons, List.pairwise_cons] at h1
        exact h1.1 p1.1 (by simp)
      simp only [List.length_cons, List.length_nil] at hp1_lt
      omega
  simp only [List.length_cons, List.length_nil] at hle ⊢
  omega

private theorem isRXXAlignedWith_singleton_app
    {A : Finset ℕ} {R : RigidityFn ℕ ℕ ℕ ℕ} {Δ : FreshCtx ℕ ℕ ℕ}
    {σ₁ σ₂ : Subst ℕ ℕ ℕ ℕ} {f : ℕ} {s' q' w' : Hedge ℕ ℕ ℕ ℕ}
    (hal : [(0, 0)] ∈ R.aligns [HeadSym.func f] [HeadSym.func f])
    (hsub : IsRXXAlignedWith A R Δ Δ σ₁ σ₂ s' q' w')
    (h1 : AlphaEqHedge Δ (σ₁.applyHedge w') s')
    (h2 : AlphaEqHedge Δ (σ₂.applyHedge w') q') :
    IsRXXAlignedWith A R Δ Δ σ₁ σ₂
      [.term (.app f s')] [.term (.app f q')] [.term (.app f w')] := by
  refine IsRXXAlignedWith.aligned [.term (.app f s')] [.term (.app f q')] [.term (.app f w')]
    [(0, 0)] (by simpa using hal) (by simp) (by simp) ?_ ?_ ?_ ?_
  · intro k hk
    have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hk01 with rfl | rfl <;>
      simp [splitByRigid_eq_aux, alignPieces_eq_aux, alphaEqHedge_refl]
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    refine ⟨by simp, by simp, by simp, by simpa using h1,
      by simpa using h2, fun f' w_k hEq ↦ ?_, fun _ _ hEq ↦ by simp at hEq⟩
    simp only [stripSusp_cons_app, List.getElem_cons_zero, Term.app.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨s', q', rfl, rfl⟩
  · intro k hk _ _ f' w_k s_k q_k ht hs hq
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [stripSusp_cons_app, List.getElem_cons_zero, Term.app.injEq] at ht
    simp only [List.getElem_cons_zero, HedgeElem.term.injEq, Term.app.injEq] at hs hq
    rcases ht with ⟨rfl, rfl⟩; rcases hs with ⟨_, rfl⟩; rcases hq with ⟨_, rfl⟩
    exact hsub
  · intro k hk _ _ _ _ _ _ _ _ ht _ _
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp at ht

private theorem isRXXAlignedWith_singleton_abs
    {A : Finset ℕ} {R : RigidityFn ℕ ℕ ℕ ℕ} {Δ : FreshCtx ℕ ℕ ℕ}
    {σ₁ σ₂ : Subst ℕ ℕ ℕ ℕ} {a : ℕ} {s' q' w' : Term ℕ ℕ ℕ ℕ}
    (hal : [(0, 0)] ∈ R.aligns [HeadSym.abs] [HeadSym.abs])
    (hsub : IsRXXAlignedWith A R Δ Δ σ₁ σ₂ [.term s'] [.term q'] [.term w'])
    (h1 : AlphaEqTerm Δ (σ₁.applyTerm w') s')
    (h2 : AlphaEqTerm Δ (σ₂.applyTerm w') q') :
    IsRXXAlignedWith A R Δ Δ σ₁ σ₂
      [.term (.abs a s')] [.term (.abs a q')] [.term (.abs a w')] := by
  refine IsRXXAlignedWith.aligned [.term (.abs a s')] [.term (.abs a q')] [.term (.abs a w')]
    [(0, 0)] (by simpa using hal) (by simp) (by simp) ?_ ?_ ?_ ?_
  · intro k hk
    have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hk01 with rfl | rfl <;>
      simp [splitByRigid_eq_aux, alignPieces_eq_aux, alphaEqHedge_refl]
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    refine ⟨by simp, by simp, by simp, by simpa using h1,
      by simpa using h2, fun _ _ hEq ↦ by simp at hEq, fun a' w_k hEq ↦ ?_⟩
    simp only [stripSusp_cons_abs, List.getElem_cons_zero, Term.abs.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨a, a, s', q', rfl, rfl⟩
  · intro k hk _ _ _ _ _ _ ht _ _
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp at ht
  · intro k hk _ _ a' b b' w_k s_k q_k ht hs hq
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [stripSusp_cons_abs, List.getElem_cons_zero, Term.abs.injEq] at ht
    simp only [List.getElem_cons_zero, HedgeElem.term.injEq, Term.abs.injEq] at hs hq
    rcases ht with ⟨rfl, rfl⟩; rcases hs with ⟨rfl, rfl⟩; rcases hq with ⟨rfl, rfl⟩
    simpa using hsub

/-- **Section 6 Example (`main.tex:1094-1096`)**: under `R = rlcsMinLen 2` (filtering out
length-1 alignments, as in `main.tex:1051`), for `s = a.b.f(a, b)` and `t = a.b.f(b, a)` with
`A = {a, b}`, `VNAU_R^x̃` derives `a.b.f(x, (a b)·x)` using `Abs-T`, `Abs-T`, `Dec-T`, `Sol-R`,
`Nar-H`, and `Mer`, satisfying `IsABasedGeneralization`, `NoConsecHVarSusp`, and
`IsRXXGeneralization`. -/
public theorem ex_sec6_narH :
    let A : Finset ℕ := {0, 1}
    let Δ : FreshCtx ℕ ℕ ℕ := ∅
    let s : Hedge ℕ ℕ ℕ ℕ :=
      [.term (.abs 0 (.abs 1 (.app 0 [.term (.atom 0), .term (.atom 1)])))]
    let t : Hedge ℕ ℕ ℕ ℕ :=
      [.term (.abs 0 (.abs 1 (.app 0 [.term (.atom 1), .term (.atom 0)])))]
    let π : AtomPerm ℕ := AtomPerm.swap 0 1
    let R : RigidityFn ℕ ℕ ℕ ℕ := rlcsMinLen 2
    ∃ (x : ℕ) (S : Finset (AUP ℕ ℕ ℕ ℕ)) (Γ : FreshCtx ℕ ℕ ℕ) (σ : Subst ℕ ℕ ℕ ℕ),
      VNAURXDerivPlus A R Δ (State.init 0 s t) ⟨∅, S, Γ, σ⟩ ∧
      σ.hvarMap 0 =
        [.term (.abs 0 (.abs 1 (.app 0 [.term (.ivar 1 x), .term (.ivar π x)])))] ∧
      Γ = ∅ ∧
      IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩ ∧
      NoConsecHVarSusp (σ.hvarMap 0) ∧
      IsRXXGeneralization A R ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨Γ, σ.hvarMap 0⟩ := by
  classical
  intro A Δ s t π R
  -- Step 1: Abs-T (c = 0)
  have hmem0 : ⟨.hvar 0, s, t⟩ ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hinit_eq := state_init_eq_cons s t
  let st0 : State ℕ ℕ ℕ ℕ := ⟨(∅ : Finset _).cons ⟨.hvar 0, s, t⟩ hmem0, ∅, ∅, Subst.id⟩
  let y1 : ℕ := freshIVar (State.usedVars Δ st0)
  have hfy1 : Var.ivar y1 ∉ State.usedVars Δ st0 := freshIVar_notMem _
  let t1L : Term ℕ ℕ ℕ ℕ := .abs 1 (.app 0 [.term (.atom 0), .term (.atom 1)])
  let t1R : Term ℕ ℕ ℕ ℕ := .abs 1 (.app 0 [.term (.atom 1), .term (.atom 0)])
  have hy1_not : ⟨.ivar y1, [.term t1L], [.term t1R]⟩ ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) :=
    Finset.notMem_empty _
  let σ1 : Subst ℕ ℕ ℕ ℕ := Subst.singleVarTerm (.hvar 0) (.abs 0 (.ivar 1 y1))
  let st1 : State ℕ ℕ ℕ ℕ := ⟨(∅ : Finset _).cons ⟨.ivar y1, [.term t1L], [.term t1R]⟩ hy1_not,
    ∅, ∅, σ1⟩
  have hstep1 : VNAURXStep A R Δ st0 st1 := by
    have h := VNAURStep.absT (A := A) (R := R) (Δ := Δ) (c := 0) hmem0 (by simp [A]) (by simp)
      (by simp) hfy1 (by simp)
    exact VNAURXStep.ofR (by simpa [st0, st1, σ1, t1L, t1R] using h)
  -- Step 2: Abs-T (c = 1)
  let y2 : ℕ := freshIVar (State.usedVars Δ st1)
  have hfy2 : Var.ivar y2 ∉ State.usedVars Δ st1 := freshIVar_notMem _
  let t2L : Term ℕ ℕ ℕ ℕ := .app 0 [.term (.atom 0), .term (.atom 1)]
  let t2R : Term ℕ ℕ ℕ ℕ := .app 0 [.term (.atom 1), .term (.atom 0)]
  have hy2_not : ⟨.ivar y2, [.term t2L], [.term t2R]⟩ ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) :=
    Finset.notMem_empty _
  let σ2 : Subst ℕ ℕ ℕ ℕ := σ1.comp (Subst.singleVarTerm (.ivar y1) (.abs 1 (.ivar 1 y2)))
  let st2 : State ℕ ℕ ℕ ℕ := ⟨(∅ : Finset _).cons ⟨.ivar y2, [.term t2L], [.term t2R]⟩ hy2_not,
    ∅, ∅, σ2⟩
  have hstep2 : VNAURXStep A R Δ st1 st2 := by
    have h := VNAURStep.absT (A := A) (R := R) (Δ := Δ) (c := 1) hy1_not (by simp [A]) (by simp)
      (by simp) hfy2 (by simp)
    exact VNAURXStep.ofR (by simpa [st1, st2, σ2, t1L, t1R, t2L, t2R] using h)
  -- Step 3: Dec-T
  let Z : ℕ := freshHVar (State.usedVars Δ st2)
  have hfZ : Var.hvar Z ∉ State.usedVars Δ st2 := freshHVar_notMem _
  have hZ_not : (⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
      [.term (.atom 1), .term (.atom 0)]⟩ : AUP ℕ ℕ ℕ ℕ) ∉ (∅ : Finset _) := Finset.notMem_empty _
  let σ3 : Subst ℕ ℕ ℕ ℕ := σ2.comp (Subst.singleVarTerm (.ivar y2) (.app 0 [.hvar 1 Z]))
  let st3 : State ℕ ℕ ℕ ℕ :=
    ⟨(∅ : Finset _).cons ⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
      [.term (.atom 1), .term (.atom 0)]⟩ hZ_not, ∅, ∅, σ3⟩
  have hstep3 : VNAURXStep A R Δ st2 st3 := VNAURXStep.ofR (VNAURStep.decT hy2_not hfZ hZ_not)
  -- Step 4: Sol-R under R = rlcsMinLen 2 (no alignment of length ≥ 2 between [0,1] and [1,0])
  have hR_empty : R.aligns (hseq ([.term (.atom 0), .term (.atom 1)] : Hedge ℕ ℕ ℕ ℕ))
      (hseq ([.term (.atom 1), .term (.atom 0)] : Hedge ℕ ℕ ℕ ℕ)) = ∅ := by
    ext al
    simp only [R, rlcsMinLen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hal hcond
    rcases hcond with ⟨h1, _⟩ | hge2
    · simp at h1
    · have hval := isAlignment_iff.mp (rlcs.valid _ _ _ hal)
      rcases al with _ | ⟨p0, _ | ⟨p1, rest⟩⟩
      · simp at hge2
      · simp at hge2
      · rcases hval.2.2 p0 (by simp) with ⟨hp0_1, hp0_2, hheq, _⟩
        rcases hval.2.2 p1 (by simp) with ⟨hp1_1, hp1_2, _, _⟩
        have hlt1 : p0.1 < p1.1 := by
          have h := hval.1; simp only [List.map_cons, List.pairwise_cons] at h
          exact h.1 p1.1 (by simp)
        have hlt2 : p0.2 < p1.2 := by
          have h := hval.2.1; simp only [List.map_cons, List.pairwise_cons] at h
          exact h.1 p1.2 (by simp)
        simp only [length_hseq, List.length_cons, List.length_nil] at hp0_1 hp0_2 hp1_1 hp1_2
        have hp0_eq : p0 = (0, 0) := Prod.ext (by omega) (by omega)
        simp only [hp0_eq, hseq_cons, hseq_nil, List.getElem_cons_zero, headElem_term,
          headTerm_atom] at hheq
        cases hheq
  have hsolR : SolRCond R [.term (.atom 0), .term (.atom 1)]
      [.term (.atom 1), .term (.atom 0)] := by
    rw [solRCond_iff]
    refine ⟨by simp, by simp, fun al hal ↦ ?_⟩
    rw [hR_empty] at hal; cases hal
  have hctx_empty : solFreshCtx (Func := ℕ) A Δ (.hvar Z) [.term (.atom 0), .term (.atom 1)]
      [.term (.atom 1), .term (.atom 0)] = ∅ := by
    ext ⟨a, v⟩
    simp only [mem_solFreshCtx, A, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro _ (rfl | rfl) hfL _ <;> simp at hfL
  let eZ : AUP ℕ ℕ ℕ ℕ := ⟨.hvar Z, [.term (.atom 0), .term (.atom 1)],
    [.term (.atom 1), .term (.atom 0)]⟩
  have heZ_S : eZ ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  let st4 : State ℕ ℕ ℕ ℕ := ⟨∅, (∅ : Finset _).cons eZ heZ_S, ∅, σ3⟩
  have hstep4 : VNAURXStep A R Δ st3 st4 := by
    have h := VNAURStep.solR (A := A) (R := R) (Δ := Δ) (S := ∅) (Γ := ∅) (σ := σ3)
      (S' := (∅ : Finset _).cons eZ heZ_S) hZ_not hsolR (fun e ↦ by simp [eZ])
    exact VNAURXStep.ofR (by simpa [st3, st4, hctx_empty] using h)
  -- Step 5: Nar-H splitting Z into fresh individual variables [x₁, x₂]
  let xs := freshIVarList (State.usedVars Δ st4) 2
  have hxs_len : xs.length = 2 := freshIVarList_length _ _
  have hxs_nodup : xs.Nodup := freshIVarList_nodup _ _
  have hxs_fr : ∀ x ∈ xs, Var.ivar x ∉ State.usedVars Δ st4 := freshIVarList_notMem _ _
  rcases List.length_eq_two.mp hxs_len with ⟨x₁, x₂, hxs_eq⟩
  have hx12 : x₁ ≠ x₂ := by rw [hxs_eq] at hxs_nodup; simpa using hxs_nodup
  let ex1 : AUP ℕ ℕ ℕ ℕ := ⟨.ivar x₁, [.term (.atom 0)], [.term (.atom 1)]⟩
  let ex2 : AUP ℕ ℕ ℕ ℕ := ⟨.ivar x₂, [.term (.atom 1)], [.term (.atom 0)]⟩
  have hex1_not : ex1 ∉ (∅ : Finset (AUP ℕ ℕ ℕ ℕ)) := Finset.notMem_empty _
  have hex2_not : ex2 ∉ (∅ : Finset _).cons ex1 hex1_not := by simp [ex1, ex2, hx12.symm]
  let σ5 : Subst ℕ ℕ ℕ ℕ := σ3.comp (Subst.singleHVar Z [.term (.ivar 1 x₁), .term (.ivar 1 x₂)])
  let st5 : State ℕ ℕ ℕ ℕ := ⟨∅, ((∅ : Finset _).cons ex1 hex1_not).cons ex2 hex2_not, ∅, σ5⟩
  have hinst_empty : ∀ τ : Subst ℕ ℕ ℕ ℕ, instCtx (∅ : FreshCtx ℕ ℕ ℕ) τ = ∅ := fun τ ↦
    Finset.subset_empty.mp (instCtx_subset_of_forall_fresh (fun _ h ↦ by cases h))
  have hstep5 : VNAURXStep A R Δ st4 st5 := by
    have hS5 : ∀ e, e ∈ ((∅ : Finset _).cons ex1 hex1_not).cons ex2 hex2_not ↔
        e ∈ (∅ : Finset _) ∨ e ∈ narHAUPs xs [.atom 0, .atom 1] [.atom 1, .atom 0] := by
      intro e; simp [hxs_eq, ex1, ex2, or_comm]
    have h := VNAURXStep.narH (A := A) (R := R) (Δ := Δ) (ts := [.atom 0, .atom 1])
      (ss := [.atom 1, .atom 0]) (xs := xs) heZ_S rfl (by simp) hxs_len hxs_nodup hxs_fr hS5
    simpa [st4, st5, σ5, hxs_eq, hinst_empty] using h
  -- Step 6: Mer merging x₂ into (0 1)·x₁
  have hπA : AtomPerm.IsBasedOn A π :=
    AtomPerm.isBasedOn_swap (by simp [A]) (by simp [A])
  have hscx : SortCompat (Var.ivar x₁ : Var ℕ ℕ) (Var.ivar x₂) := by
    rw [sortCompat_iff]; intro _ _; exact ⟨x₁, rfl⟩
  let σ6 : Subst ℕ ℕ ℕ ℕ := σ5.comp (Subst.merSubst (.ivar x₁) (.ivar x₂) π)
  let st6 : State ℕ ℕ ℕ ℕ := ⟨∅, (∅ : Finset _).cons ex1 hex1_not, ∅, σ6⟩
  have hstep6 : VNAURXStep A R Δ st5 st6 := by
    have h := VNAURStep.mer (A := A) (R := R) (Δ := Δ) (P := ∅) (Γ := ∅) (σ := σ5)
      hex1_not hex2_not hscx hπA
      (by simp [ex1, ex2, π, alphaEqHedge_refl]) (by simp [ex1, ex2, π, alphaEqHedge_refl])
    exact VNAURXStep.ofR (by simpa [st5, st6, σ6, ex1, ex2, hinst_empty] using h)
  have hderiv : VNAURXDerivPlus A R Δ (State.init 0 s t) st6 := by
    rw [hinit_eq]
    exact Relation.TransGen.head hstep1
      (Relation.TransGen.head hstep2
        (Relation.TransGen.head hstep3
          (Relation.TransGen.head hstep4
            (Relation.TransGen.head hstep5 (Relation.TransGen.single hstep6)))))
  have hσ60 : σ6.hvarMap 0 =
      [.term (.abs 0 (.abs 1 (.app 0 [.term (.ivar 1 x₁), .term (.ivar π x₁)])))] := by
    simp only [σ6, σ5, σ3, σ2, σ1, Subst.comp_hvarMap]
    rw [← Subst.applyVar_hvar (Subst.singleVarTerm (.hvar 0) (.abs 0 (.ivar 1 y1))) 0,
      Subst.singleVarTerm_applyVar_self]
    simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
      Subst.applyTerm_ivar, permActTerm_one, Subst.applyHedge_nil, List.append_nil]
    have hy1 : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (HVar := ℕ) (.ivar y1)
        (.abs 1 (.ivar 1 y2))).ivarMap y1 = .abs 1 (.ivar 1 y2) := by
      simpa using Subst.singleVarTerm_applyVar_self (Atom := ℕ) (Func := ℕ) (HVar := ℕ)
        (.ivar y1) (.abs 1 (.ivar 1 y2))
    have hy2 : (Subst.singleVarTerm (Atom := ℕ) (Func := ℕ) (.ivar y2)
        (.app 0 [.hvar 1 Z])).ivarMap y2 = .app 0 [.hvar 1 Z] := by
      simpa using Subst.singleVarTerm_applyVar_self (Atom := ℕ) (Func := ℕ) (HVar := ℕ)
        (.ivar y2) (.app 0 [.hvar 1 Z])
    rw [hy1]
    simp only [Subst.applyTerm_abs, Subst.applyTerm_ivar, permActTerm_one, hy2,
      Subst.applyTerm_app, Subst.applyHedge_cons, Subst.applyElem_hvar,
      Subst.singleHVar_hvarMap, ↓reduceIte, permActHedge_one, Subst.applyHedge_nil,
      List.append_nil]
    have hm1 : (Subst.merSubst (Atom := ℕ) (Func := ℕ) (HVar := ℕ) (.ivar x₁) (.ivar x₂) π).ivarMap
        x₁ = .ivar 1 x₁ := by
      have hne : (Var.ivar x₁ : Var ℕ ℕ) ≠ Var.ivar x₂ := fun h ↦ hx12 (Var.ivar.inj h)
      simpa using
        Subst.merSubst_applyVar_ne (Func := ℕ) (HVar := ℕ) (χ₁ := .ivar x₁) hne π
    have hm2 : (Subst.merSubst (Atom := ℕ) (Func := ℕ) (HVar := ℕ) (.ivar x₁) (.ivar x₂) π).ivarMap
        x₂ = .ivar π x₁ := by
      simpa using Subst.merSubst_applyVar_self (Func := ℕ) (HVar := ℕ) hscx π
    simp [hm1, hm2]
  have hsA : Hedge.IsBasedOn A s := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [s, A] at ha ⊢; tauto
  have htA : Hedge.IsBasedOn A t := by
    rw [Hedge.isBasedOn_iff]; intro a ha; simp [t, A] at ha ⊢; tauto
  have hgen : IsABasedGeneralization A ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨∅, σ6.hvarMap 0⟩ :=
    vnaurx_soundness hsA htA (by simp [s]) (by simp [t]) hderiv
  have hnoConsec : NoConsecHVarSusp (σ6.hvarMap 0) := by
    rw [hσ60]; simp
  have hRXX : IsRXXGeneralization A R ⟨Δ, s⟩ ⟨Δ, t⟩ ⟨∅, σ6.hvarMap 0⟩ := by
    rw [hσ60, isRXXGeneralization_iff]
    refine ⟨TermInCtx.isBasedOn_iff.mpr ⟨by simp [FreshCtx.isBasedOn_iff], ?_⟩,
      Subst.singleIVar x₁ (.atom 0), Subst.singleIVar x₁ (.atom 1),
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
    · rw [Hedge.isBasedOn_iff]
      intro a ha
      simp only [atomsHedge_cons, atomsElem_term, atomsTerm_abs, atomsTerm_app, atomsTerm_ivar,
        atomsHedge_nil, Finset.union_empty, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with rfl | rfl | ha'
      · simp [A]
      · simp [A]
      · simp only [AtomPerm.supp_one, Finset.notMem_empty, false_or] at ha'
        exact AtomPerm.isBasedOn_iff.mp hπA ha'
    · have hinner : IsRXXAlignedWith A R Δ Δ (Subst.singleIVar x₁ (.atom 0))
          (Subst.singleIVar x₁ (.atom 1))
          [.term (.atom 0), .term (.atom 1)] [.term (.atom 1), .term (.atom 0)]
          [.term (.ivar 1 x₁), .term (.ivar π x₁)] :=
        IsRXXAlignedWith.empty _ _ _
          (fun al hal ↦ by rw [hR_empty] at hal; cases hal)
          (by rw [noConsecHVarSusp_cons_cons]; simp) (by simp)
          (by simp [π, alphaEqHedge_refl]) (by simp [π, alphaEqHedge_refl])
      have happ : IsRXXAlignedWith A R Δ Δ (Subst.singleIVar x₁ (.atom 0))
          (Subst.singleIVar x₁ (.atom 1))
          [.term (.app 0 [.term (.atom 0), .term (.atom 1)])]
          [.term (.app 0 [.term (.atom 1), .term (.atom 0)])]
          [.term (.app 0 [.term (.ivar 1 x₁), .term (.ivar π x₁)])] :=
        isRXXAlignedWith_singleton_app (rlcsMinLen_singleton_mem 2 (by simp))
          hinner (by simp [π, alphaEqHedge_refl]) (by simp [π, alphaEqHedge_refl])
      have habs1 := isRXXAlignedWith_singleton_abs
        (a := 1) (rlcsMinLen_singleton_mem 2 (by simp)) happ
        (by simp [π, alphaEqTerm_refl]) (by simp [π, alphaEqTerm_refl])
      exact isRXXAlignedWith_singleton_abs
        (a := 0) (rlcsMinLen_singleton_mem 2 (by simp)) habs1
        (by simp [π, alphaEqTerm_refl]) (by simp [π, alphaEqTerm_refl])
  exact ⟨x₁, (∅ : Finset _).cons ex1 hex1_not, ∅, σ6, hderiv, hσ60, rfl, hgen, hnoConsec, hRXX⟩

end Examples

end Papers.arxiv_2509_25023
