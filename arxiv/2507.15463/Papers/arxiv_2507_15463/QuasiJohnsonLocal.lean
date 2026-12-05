module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15463.QuasiJohnsonHamilton

/-!
# Multi-Level Local Paired 2-Disjoint Path Covers in Quasi-Johnson Graphs

This module formalizes the multi-level local paired 2-disjoint path cover (`P2C`) constructions for
quasi-Johnson graphs `quasiJohnsonGraph V B` in `arXiv:2507.15463v1` under standard Lean axioms:

1. **Boundary-step `P2C` cover predicate (`HasBoundaryP2C`)**: paired 2-disjoint path covers on
   `quasiJohnsonGraph V B` traversing at least one intra-level edge at `B.min'` and at least one
   intra-level edge at `B.max'`, with terminal-reversal symmetries, pair-swap symmetry, and
   complement duality along `quasiJohnsonGraphComplIso`.
2. **Threshold bridging combinators**: lower and upper Hamiltonian walk-bridging helpers across
   `quasiJohnsonGraphLeEmb` and `quasiJohnsonGraphGtEmb` that introduce boundary steps at `B.min'`
   or `B.max'` while preserving interior boundary-step witnesses.
3. **Two-level, three-level, and four-level local `P2C` covers**: complete case analysis across two
   occupied boundary levels (`hasBoundaryP2C_case_two_two`, `hasBoundaryP2C_two_levels`), three
   occupied levels (`hasBoundaryP2C_three_levels`), and four distinct occupied levels
   (`hasBoundaryP2C_four_levels`), unified in `hasBoundaryP2C_of_min_lt_max`.

## Main declarations

- `Papers.arxiv_2507_15463.HasBoundaryP2C`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_def`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_iff`,
  `Papers.arxiv_2507_15463.HasBoundaryP2C.symm_left`,
  `Papers.arxiv_2507_15463.HasBoundaryP2C.symm_right`,
  `Papers.arxiv_2507_15463.HasBoundaryP2C.swap`,
  `Papers.arxiv_2507_15463.HasBoundaryP2C.hasP2C`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_iff_complIso`
- `Papers.arxiv_2507_15463.hasBoundaryP2C_case_two_two`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_two_levels`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_three_levels`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_four_levels`,
  `Papers.arxiv_2507_15463.hasBoundaryP2C_of_min_lt_max`

## Source correspondence

- Section 2, proof of Lemma 8, Cases 2, 3, and 4 (`arXiv:2507.15463v1`):
  `hasBoundaryP2C_case_two_two`, `hasBoundaryP2C_two_levels`, `hasBoundaryP2C_three_levels`,
  `hasBoundaryP2C_four_levels`, `hasBoundaryP2C_of_min_lt_max`.

## Formalization Notes

None in Cases 2, 3, and 4 of Lemma 8 formalized in this module.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Boundary-Step `P2C` Cover Predicate and Symmetries -/

section BoundaryP2C

/-- `HasBoundaryP2C hB_ne u v x y` holds when `quasiJohnsonGraph V B` admits paired 2-disjoint path
cover walks `p : u ↝ v` and `q : x ↝ y` such that at least one walk traverses an intra-level edge at
`B.min' hB_ne` and at least one walk traverses an intra-level edge at `B.max' hB_ne`. -/
def HasBoundaryP2C {V : Type*} [DecidableEq V] {B : Finset ℕ} (hB_ne : B.Nonempty)
    (u v x y : QuasiJohnsonVertex V B) : Prop :=
  ∃ (p : (quasiJohnsonGraph V B).Walk u v) (q : (quasiJohnsonGraph V B).Walk x y),
    IsP2CPaths p q ∧
    (HasStepIn {w | w.1.card = B.min' hB_ne} p ∨ HasStepIn {w | w.1.card = B.min' hB_ne} q) ∧
    (HasStepIn {w | w.1.card = B.max' hB_ne} p ∨ HasStepIn {w | w.1.card = B.max' hB_ne} q)

/-- Definitional unfolding of `HasBoundaryP2C`. -/
theorem hasBoundaryP2C_def {V : Type*} [DecidableEq V] {B : Finset ℕ} (hB_ne : B.Nonempty)
    (u v x y : QuasiJohnsonVertex V B) :
    HasBoundaryP2C hB_ne u v x y =
      ∃ (p : (quasiJohnsonGraph V B).Walk u v) (q : (quasiJohnsonGraph V B).Walk x y),
        IsP2CPaths p q ∧
        (HasStepIn {w | w.1.card = B.min' hB_ne} p ∨ HasStepIn {w | w.1.card = B.min' hB_ne} q) ∧
        (HasStepIn {w | w.1.card = B.max' hB_ne} p ∨ HasStepIn {w | w.1.card = B.max' hB_ne} q) :=
  rfl

/-- Logical characterization of `HasBoundaryP2C`. -/
@[grind =]
theorem hasBoundaryP2C_iff {V : Type*} [DecidableEq V] {B : Finset ℕ} {hB_ne : B.Nonempty}
    {u v x y : QuasiJohnsonVertex V B} :
    HasBoundaryP2C hB_ne u v x y ↔
      ∃ (p : (quasiJohnsonGraph V B).Walk u v) (q : (quasiJohnsonGraph V B).Walk x y),
        IsP2CPaths p q ∧
        (HasStepIn {w | w.1.card = B.min' hB_ne} p ∨ HasStepIn {w | w.1.card = B.min' hB_ne} q) ∧
        (HasStepIn {w | w.1.card = B.max' hB_ne} p ∨ HasStepIn {w | w.1.card = B.max' hB_ne} q) :=
  Iff.rfl

/-- Every `HasBoundaryP2C` cover yields an underlying `HasP2C` cover. -/
theorem HasBoundaryP2C.hasP2C {V : Type*} [DecidableEq V] {B : Finset ℕ} {hB_ne : B.Nonempty}
    {u v x y : QuasiJohnsonVertex V B} (h : HasBoundaryP2C hB_ne u v x y) :
    HasP2C (quasiJohnsonGraph V B) u v x y :=
  let ⟨p, q, hpq, _, _⟩ := h
  ⟨p, q, hpq⟩

/-- Reversing the first terminal pair `(u, v)` preserves `HasBoundaryP2C`. -/
theorem HasBoundaryP2C.symm_left {V : Type*} [DecidableEq V] {B : Finset ℕ} {hB_ne : B.Nonempty}
    {u v x y : QuasiJohnsonVertex V B} (h : HasBoundaryP2C hB_ne u v x y) :
    HasBoundaryP2C hB_ne v u x y := by
  obtain ⟨p, q, hpq, hlo, hhi⟩ := h
  exact ⟨p.reverse, q, hpq.symm_left, hlo.imp HasStepIn.reverse id, hhi.imp HasStepIn.reverse id⟩

/-- Reversing the second terminal pair `(x, y)` preserves `HasBoundaryP2C`. -/
theorem HasBoundaryP2C.symm_right {V : Type*} [DecidableEq V] {B : Finset ℕ} {hB_ne : B.Nonempty}
    {u v x y : QuasiJohnsonVertex V B} (h : HasBoundaryP2C hB_ne u v x y) :
    HasBoundaryP2C hB_ne u v y x := by
  obtain ⟨p, q, hpq, hlo, hhi⟩ := h
  exact ⟨p, q.reverse, hpq.symm_right, hlo.imp id HasStepIn.reverse, hhi.imp id HasStepIn.reverse⟩

/-- Swapping `(u, v)` with `(x, y)` preserves `HasBoundaryP2C`. -/
theorem HasBoundaryP2C.swap {V : Type*} [DecidableEq V] {B : Finset ℕ} {hB_ne : B.Nonempty}
    {u v x y : QuasiJohnsonVertex V B} (h : HasBoundaryP2C hB_ne u v x y) :
    HasBoundaryP2C hB_ne x y u v := by
  obtain ⟨p, q, hpq, hlo, hhi⟩ := h
  exact ⟨q, p, hpq.swap, hlo.symm, hhi.symm⟩

private lemma min'_image_sub_eq {n : ℕ} {B : Finset ℕ} (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, b ≤ n) :
    (B.image (n - ·)).min' (hB_ne.image _) = n - B.max' hB_ne := by
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, B.max'_mem hB_ne, rfl⟩))
    (Finset.le_min' _ _ _ fun c hc ↦ ?_)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  have hb_le := B.le_max' b hb; have hmax_le := hB _ (B.max'_mem hB_ne); omega

private lemma max'_image_sub_eq {n : ℕ} {B : Finset ℕ} (hB_ne : B.Nonempty) :
    (B.image (n - ·)).max' (hB_ne.image _) = n - B.min' hB_ne := by
  refine le_antisymm (Finset.max'_le _ _ _ fun c hc ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨_, B.min'_mem hB_ne, rfl⟩))
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  have hmin_le := B.min'_le b hb; omega

private lemma hasBoundaryP2C_map_complIso {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hB_ne : B.Nonempty) (hB : ∀ b ∈ B, b ≤ Fintype.card V)
    {u v x y : QuasiJohnsonVertex V B} (h : HasBoundaryP2C hB_ne u v x y) :
    HasBoundaryP2C (hB_ne.image (Fintype.card V - ·))
      (quasiJohnsonGraphComplIso hB u) (quasiJohnsonGraphComplIso hB v)
      (quasiJohnsonGraphComplIso hB x) (quasiJohnsonGraphComplIso hB y) := by
  let e := quasiJohnsonGraphComplIso hB
  obtain ⟨p, q, hpq, hlo, hhi⟩ := h
  have hstep_to (k : ℕ) {z₁ z₂ : QuasiJohnsonVertex V B} {r : (quasiJohnsonGraph V B).Walk z₁ z₂}
      (hr : HasStepIn {w | w.1.card = k} r) :
      HasStepIn {w | w.1.card = Fintype.card V - k} (r.map e.toHom) :=
    hr.map e.toHom fun z hz ↦ by
      change (e z).1.card = Fintype.card V - k
      rw [quasiJohnsonGraphComplIso_apply_val, Finset.card_compl, hz]
  refine ⟨p.map e.toHom, q.map e.toHom, hpq.map e.toHom e.bijective, ?_, ?_⟩
  · rw [min'_image_sub_eq hB_ne hB]
    exact hhi.imp (hstep_to _) (hstep_to _)
  · rw [max'_image_sub_eq hB_ne]
    exact hlo.imp (hstep_to _) (hstep_to _)

/-- Complement duality for `HasBoundaryP2C`: applying `quasiJohnsonGraphComplIso` swaps the minimum
and maximum boundary levels of `B` and therefore preserves `HasBoundaryP2C`. -/
theorem hasBoundaryP2C_iff_complIso {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hB_ne : B.Nonempty) (hB : ∀ b ∈ B, b ≤ Fintype.card V)
    {u v x y : QuasiJohnsonVertex V B} :
    HasBoundaryP2C hB_ne u v x y ↔
      HasBoundaryP2C (hB_ne.image (Fintype.card V - ·))
        (quasiJohnsonGraphComplIso hB u) (quasiJohnsonGraphComplIso hB v)
        (quasiJohnsonGraphComplIso hB x) (quasiJohnsonGraphComplIso hB y) := by
  let e := quasiJohnsonGraphComplIso hB
  refine ⟨hasBoundaryP2C_map_complIso hB_ne hB, fun h ↦ ?_⟩
  obtain ⟨p, q, hpq, hlo, hhi⟩ := h
  have hstep_back {k : ℕ} (hk : k ≤ Fintype.card V)
      {z₁ z₂ : QuasiJohnsonVertex V (B.image (Fintype.card V - ·))}
      {r : (quasiJohnsonGraph V (B.image (Fintype.card V - ·))).Walk z₁ z₂}
      (hr : HasStepIn {w | w.1.card = Fintype.card V - k} r) :
      HasStepIn {w | w.1.card = k} (r.map e.symm.toHom) :=
    hr.map e.symm.toHom fun z hz ↦ by
      change (e.symm z).1.card = k
      have hz' : z.1.card = Fintype.card V - k := hz
      rw [quasiJohnsonGraphComplIso_symm_apply_val, Finset.card_compl, hz']
      omega
  rw [min'_image_sub_eq hB_ne hB] at hlo
  rw [max'_image_sub_eq hB_ne] at hhi
  have hmin_le : B.min' hB_ne ≤ Fintype.card V := hB _ (B.min'_mem hB_ne)
  have hmax_le : B.max' hB_ne ≤ Fintype.card V := hB _ (B.max'_mem hB_ne)
  have hm := hpq.map e.symm.toHom e.symm.bijective
  let p' := (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
  let q' := (q.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)
  have hcopy_step {k : ℕ} {z₁ z₂ z₁' z₂' : QuasiJohnsonVertex V B}
      {r : (quasiJohnsonGraph V B).Walk z₁ z₂} (h₁ : z₁ = z₁') (h₂ : z₂ = z₂')
      (hr : HasStepIn {w | w.1.card = k} r) :
      HasStepIn {w | w.1.card = k} (r.copy h₁ h₂) := by
    subst h₁; subst h₂; exact hr
  rcases hm with ⟨hp_path, hq_path, hdisj, hcov⟩
  refine ⟨p', q', ⟨by simpa [p'] using hp_path, by simpa [q'] using hq_path,
    by simpa [p', q'] using hdisj, fun w ↦ by simpa [p', q'] using hcov w⟩, ?_, ?_⟩
  · exact (hhi.imp (hstep_back hmin_le) (hstep_back hmin_le)).imp
      (hcopy_step _ _) (hcopy_step _ _)
  · exact (hlo.imp (hstep_back hmax_le) (hstep_back hmax_le)).imp
      (hcopy_step _ _) (hcopy_step _ _)

end BoundaryP2C

/-! ### 2. Cardinality, Level-Selection, and Threshold-Bridging Helpers -/

section InternalHelpers

private def quasiJohnsonGraphCongrIso {V : Type*} [DecidableEq V] {A B : Finset ℕ} (h : A = B) :
    quasiJohnsonGraph V A ≃g quasiJohnsonGraph V B where
  toFun u := ⟨u.1, h ▸ u.2⟩
  invFun w := ⟨w.1, h.symm ▸ w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    subst h
    intro _ _
    rfl

private def quasiJohnsonGraphIsoJohnsonOfEqSingleton {V : Type*} [DecidableEq V] {A : Finset ℕ}
    {b : ℕ} (hA : A = {b}) :
    quasiJohnsonGraph V A ≃g SimpleGraph.johnsonGraph V b :=
  (quasiJohnsonGraphCongrIso hA).trans (quasiJohnsonGraphSingletonIso V b)

private lemma le_choose_of_pos_of_lt :
    ∀ {m r : ℕ}, 1 ≤ r → r < m → m ≤ m.choose r
  | _, 0, hr, _ => absurd hr (by omega)
  | m, 1, _, _ => by simp
  | 0, _ + 2, _, hrm => absurd hrm (by omega)
  | m + 1, r + 2, _, hrm => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hrm) with rfl | hlt
    · rw [Nat.choose_succ_self_right]
    · rw [Nat.choose_succ_succ]
      have h1 : 1 ≤ m.choose (r + 1) := Nat.choose_pos (by omega)
      have h2 : m ≤ m.choose ((r + 1).succ) := le_choose_of_pos_of_lt (by omega) hlt
      omega

private lemma four_le_card_level {V : Type*} [Fintype V] (hn : 4 ≤ Fintype.card V) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card V - 1) :
    4 ≤ Fintype.card {s : Finset V // s.card = k} := by
  rw [SimpleGraph.card_finset_card_eq]
  exact le_trans hn (le_choose_of_pos_of_lt hk₁ (by omega))

private lemma two_le_length_of_isHamiltonian {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {x y : W} {p : H.Walk x y}
    (hp : p.IsHamiltonian) (hcard : 3 ≤ Fintype.card W) : 2 ≤ p.length := by
  have hsub : (Finset.univ : Finset W) ⊆ p.support.toFinset :=
    fun z _ ↦ List.mem_toFinset.mpr (hp.mem_support z)
  have h1 : Fintype.card W ≤ p.support.toFinset.card := Finset.card_le_card hsub
  have h2 : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le p.support
  rw [SimpleGraph.Walk.length_support] at h2
  omega

private lemma isHamiltonian_reverse {W : Type*} [DecidableEq W] {H : SimpleGraph W} {u v : W}
    {p : H.Walk u v} (hp : p.IsHamiltonian) : p.reverse.IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support] at hp ⊢
  exact ⟨hp.1.reverse, fun w ↦ by simpa using hp.2 w⟩

private lemma exists_levelFinset {V : Type*} [Fintype V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) {k : ℕ} (hkB : k ∈ B) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V - 1) :
    ∃ S : Finset (QuasiJohnsonVertex V B), 4 ≤ S.card ∧ ∀ a ∈ S, a.1.card = k := by
  classical
  let emb := quasiJohnsonLevelEmb V hkB
  refine ⟨Finset.univ.image emb, ?_, fun a ha ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
    exact four_le_card_level hn hk₁ hk₂
  · obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp ha; exact a₀.2

/-- Pick a vertex in level `k ∈ B` distinct from `s`. -/
private lemma exists_level_ne {V : Type*} [Fintype V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) {k : ℕ} (hkB : k ∈ B) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V - 1) (s : QuasiJohnsonVertex V B) :
    ∃ a : QuasiJohnsonVertex V B, a.1.card = k ∧ a ≠ s := by
  classical
  obtain ⟨S, hS_card, hS_lvl⟩ := exists_levelFinset hn hkB hk₁ hk₂
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := s)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase s).card)
  obtain ⟨has, haS⟩ := Finset.mem_erase.mp ha
  exact ⟨a, hS_lvl a haS, has⟩

/-- Pick a vertex in level `k ∈ B` avoiding three vertices `s₁, s₂, s₃`. -/
private lemma exists_level_ne_three {V : Type*} [Fintype V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) {k : ℕ} (hkB : k ∈ B) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V - 1) (s₁ s₂ s₃ : QuasiJohnsonVertex V B) :
    ∃ a : QuasiJohnsonVertex V B, a.1.card = k ∧ a ≠ s₁ ∧ a ≠ s₂ ∧ a ≠ s₃ := by
  classical
  obtain ⟨S, hS_card, hS_lvl⟩ := exists_levelFinset hn hkB hk₁ hk₂
  let T := ((S.erase s₁).erase s₂).erase s₃
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := s₁)
  have h2 := Finset.pred_card_le_card_erase (s := S.erase s₁) (a := s₂)
  have h3 := Finset.pred_card_le_card_erase (s := (S.erase s₁).erase s₂) (a := s₃)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by dsimp only [T]; omega : 0 < T.card)
  obtain ⟨ha₃, ha'⟩ := Finset.mem_erase.mp ha
  obtain ⟨ha₂, ha''⟩ := Finset.mem_erase.mp ha'
  obtain ⟨ha₁, haS⟩ := Finset.mem_erase.mp ha''
  exact ⟨a, hS_lvl a haS, ha₁, ha₂, ha₃⟩

/-- Pick two distinct vertices `a ≠ b` in level `k ∈ B` avoiding `s₁` and `s₂`. -/
private lemma exists_level_pair_ne_two {V : Type*} [Fintype V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) {k : ℕ} (hkB : k ∈ B) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V - 1) (s₁ s₂ : QuasiJohnsonVertex V B) :
    ∃ a b : QuasiJohnsonVertex V B,
      a.1.card = k ∧ b.1.card = k ∧ a ≠ b ∧ a ≠ s₁ ∧ a ≠ s₂ ∧ b ≠ s₁ ∧ b ≠ s₂ := by
  classical
  obtain ⟨S, hS_card, hS_lvl⟩ := exists_levelFinset hn hkB hk₁ hk₂
  let T := (S.erase s₁).erase s₂
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := s₁)
  have h2 := Finset.pred_card_le_card_erase (s := S.erase s₁) (a := s₂)
  obtain ⟨U, hU_sub, hU_card⟩ := T.exists_subset_card_eq (by dsimp only [T]; omega : 2 ≤ T.card)
  obtain ⟨a, b, hab, hU_eq⟩ := Finset.card_eq_two.mp hU_card
  have haT : a ∈ T := hU_sub (hU_eq ▸ Finset.mem_insert_self a {b})
  have hbT : b ∈ T := hU_sub (hU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  obtain ⟨ha₂, ha'⟩ := Finset.mem_erase.mp haT
  obtain ⟨ha₁, haS⟩ := Finset.mem_erase.mp ha'
  obtain ⟨hb₂, hb'⟩ := Finset.mem_erase.mp hbT
  obtain ⟨hb₁, hbS⟩ := Finset.mem_erase.mp hb'
  exact ⟨a, b, hS_lvl a haS, hS_lvl b hbS, hab, ha₁, ha₂, hb₁, hb₂⟩

private lemma card_quasiJohnsonVertex_ge_of_mem {V : Type*} [Fintype V] {A : Finset ℕ} {b : ℕ}
    (hb : b ∈ A) (hb_pos : 1 ≤ b) (hb_lt : b < Fintype.card V) :
    Fintype.card V ≤ Fintype.card (QuasiJohnsonVertex V A) := by
  rw [card_quasiJohnsonVertex]
  have h1 : Fintype.card V ≤ (Fintype.card V).choose b := le_choose_of_pos_of_lt hb_pos hb_lt
  have h2 : (Fintype.card V).choose b ≤ ∑ a ∈ A, (Fintype.card V).choose a :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb
  exact le_trans h1 h2

/-- `P2C` paths on a singleton quasi-Johnson graph `A = {k}` (`1 ≤ k ≤ card V - 1`), with
intra-level steps on both paths. -/
private lemma exists_isP2CPaths_singleton_level {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hn : 4 ≤ Fintype.card V) {k : ℕ} (hA : A = {k}) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V - 1) {u v x y : QuasiJohnsonVertex V A}
    (hq : IsDisjointTerminalQuadruple u v x y) :
    ∃ (p : (quasiJohnsonGraph V A).Walk u v) (q : (quasiJohnsonGraph V A).Walk x y),
      IsP2CPaths p q ∧
      HasStepIn {w | w.1.card = k} p ∧
      HasStepIn {w | w.1.card = k} q := by
  let iso := quasiJohnsonGraphIsoJohnsonOfEqSingleton (V := V) hA
  have hp2c : IsPairedTwoCoverable (quasiJohnsonGraph V A) :=
    (isPairedTwoCoverable_iff_of_iso iso.symm).mp
      (isPairedTwoCoverable_johnsonGraph hn hk₁ (by omega))
  obtain ⟨p, q, hpq⟩ := hp2c.2 hq
  have hall (w : QuasiJohnsonVertex V A) : w.1.card = k := Finset.mem_singleton.mp (hA ▸ w.2)
  exact ⟨p, q, hpq,
    (hasStepIn_univ_of_ne hq.1 p).mono_set fun w _ ↦ hall w,
    (hasStepIn_univ_of_ne hq.2.2.2.2.2 q).mono_set fun w _ ↦ hall w⟩

private lemma min'_filter_le_eq {B : Finset ℕ} (hB_ne : B.Nonempty) {k : ℕ}
    (hk : B.min' hB_ne ≤ k) :
    (B.filter (· ≤ k)).min' ⟨B.min' hB_ne, Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hk⟩⟩ =
      B.min' hB_ne := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hk⟩)
  · exact Finset.le_min' _ _ _ fun c hc ↦ B.min'_le c (Finset.filter_subset _ B hc)

private lemma max'_filter_gt_eq {B : Finset ℕ} (hB_ne : B.Nonempty) {k : ℕ}
    (hk : k < B.max' hB_ne) :
    (B.filter (k < ·)).max' ⟨B.max' hB_ne, Finset.mem_filter.mpr ⟨B.max'_mem hB_ne, hk⟩⟩ =
      B.max' hB_ne := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun c hc ↦ B.le_max' c (Finset.filter_subset _ B hc)
  · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨B.max'_mem hB_ne, hk⟩)

private lemma filter_gt_max_sub_one_eq {B : Finset ℕ} (hB_ne : B.Nonempty)
    (hpos : 1 ≤ B.max' hB_ne) :
    B.filter (B.max' hB_ne - 1 < ·) = {B.max' hB_ne} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hc, hgt⟩ ↦ ?_, fun hc ↦ ⟨hc ▸ B.max'_mem hB_ne, by omega⟩⟩
  have hle := B.le_max' c hc
  omega

private lemma filter_le_min_eq {B : Finset ℕ} (hB_ne : B.Nonempty) :
    B.filter (· ≤ B.min' hB_ne) = {B.min' hB_ne} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hc, hle⟩ ↦ le_antisymm hle (B.min'_le c hc),
    fun hc ↦ ⟨hc ▸ B.min'_mem hB_ne, le_of_eq hc⟩⟩

private lemma consecutiveIn_filter_le_max {B : Finset ℕ} {k : ℕ} (hk_pos : 1 ≤ k)
    (hlow_ne : (B.filter (· ≤ k - 1)).Nonempty) (hkB : k ∈ B) :
    ConsecutiveIn B ((B.filter (· ≤ k - 1)).max' hlow_ne) k := by
  let prev := (B.filter (· ≤ k - 1)).max' hlow_ne
  obtain ⟨hprev_B, hprev_le⟩ := Finset.mem_filter.mp ((B.filter (· ≤ k - 1)).max'_mem hlow_ne)
  rw [consecutiveIn_iff]
  refine ⟨hprev_B, hkB, by omega, fun c hc ⟨hc₁, hc₂⟩ ↦ ?_⟩
  have hc_low : c ∈ B.filter (· ≤ k - 1) := Finset.mem_filter.mpr ⟨hc, by omega⟩
  exact absurd (lt_of_le_of_lt ((B.filter (· ≤ k - 1)).le_max' c hc_low) hc₁) (Nat.lt_irrefl c)

private lemma consecutiveIn_filter_gt_min {B : Finset ℕ} {k : ℕ} (hkB : k ∈ B)
    (hgt_ne : (B.filter (k < ·)).Nonempty) :
    ConsecutiveIn B k ((B.filter (k < ·)).min' hgt_ne) := by
  let nxt := (B.filter (k < ·)).min' hgt_ne
  obtain ⟨hnxt_B, hlt⟩ := Finset.mem_filter.mp ((B.filter (k < ·)).min'_mem hgt_ne)
  rw [consecutiveIn_iff]
  refine ⟨hkB, hnxt_B, hlt, fun c hc ⟨hc₁, hc₂⟩ ↦ ?_⟩
  have hc_gt : c ∈ B.filter (k < ·) := Finset.mem_filter.mpr ⟨hc, hc₁⟩
  exact absurd (lt_of_lt_of_le hc₂ ((B.filter (k < ·)).min'_le c hc_gt)) (Nat.lt_irrefl c)

/-- Bridge a lower Hamiltonian walk `u_low ↝ a'_low` on `B.filter (· ≤ k)` onto the start of the
first walk in a `P2C` cover `(p, q)` of `B.filter (k < ·)`, introducing a step at `B.min'` while
preserving any step at level `m` from `(p, q)`. -/
private lemma bridge_lower_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1) {k : ℕ} (hk : B.min' hB_ne ≤ k)
    {u_low a'_low : QuasiJohnsonVertex V (B.filter (· ≤ k))} (hlow_ne : u_low ≠ a'_low)
    {a_up v_up x_up y_up : QuasiJohnsonVertex V (B.filter (k < ·))}
    {p : (quasiJohnsonGraph V (B.filter (k < ·))).Walk a_up v_up}
    {q : (quasiJohnsonGraph V (B.filter (k < ·))).Walk x_up y_up}
    (hpq : IsP2CPaths p q)
    (hadj : (quasiJohnsonGraph V B).Adj
      (quasiJohnsonGraphLeEmb V B k a'_low) (quasiJohnsonGraphGtEmb V B k a_up)) :
    ∃ (p' : (quasiJohnsonGraph V B).Walk
        (quasiJohnsonGraphLeEmb V B k u_low) (quasiJohnsonGraphGtEmb V B k v_up))
      (q' : (quasiJohnsonGraph V B).Walk
        (quasiJohnsonGraphGtEmb V B k x_up) (quasiJohnsonGraphGtEmb V B k y_up)),
      IsP2CPaths p' q' ∧
      HasStepIn {w | w.1.card = B.min' hB_ne} p' ∧
      ∀ m : ℕ,
        (HasStepIn {w | w.1.card = m} p ∨ HasStepIn {w | w.1.card = m} q) →
        (HasStepIn {w | w.1.card = m} p' ∨ HasStepIn {w | w.1.card = m} q') := by
  let B_le := B.filter (· ≤ k)
  have hB_le_ne : B_le.Nonempty := ⟨B.min' hB_ne, Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hk⟩⟩
  have hB_le_bounds : ∀ b ∈ B_le, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B hb)
  obtain ⟨r, hr, hr_min, -⟩ :=
    exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn hB_le_ne hB_le_bounds hlow_ne
  let f_up := (quasiJohnsonGraphGtEmb V B k).toHom
  let f_le := (quasiJohnsonGraphLeEmb V B k).toHom
  have hf_up : Function.Injective f_up := (quasiJohnsonGraphGtEmb V B k).injective
  have hf_le : Function.Injective f_le := (quasiJohnsonGraphLeEmb V B k).injective
  have hdisj := (disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V B k).symm
  have hcov (w : QuasiJohnsonVertex V B) := (mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V B k w).symm
  refine ⟨(r.map f_le).append (SimpleGraph.Walk.cons hadj (p.map f_up)), q.map f_up,
    isP2CPaths_bridge_one f_up f_le hf_up hf_le hdisj hcov hpq hr hadj, ?_, fun m hm ↦ ?_⟩
  · rw [← min'_filter_le_eq hB_ne hk]
    exact (hr_min.map f_le fun z hz ↦ hz).append_left _
  · rcases hm with hp_m | hq_m
    · exact Or.inl (((hp_m.map f_up fun z hz ↦ hz).cons_right hadj).append_right (r.map f_le))
    · exact Or.inr (hq_m.map f_up fun z hz ↦ hz)

/-- Bridge an upper Hamiltonian walk `b'_gt ↝ v_gt` on `B.filter (k < ·)` onto the end of the first
walk in a `P2C` cover `(p, q)` of `B.filter (· ≤ k)`, introducing a step at `B.max'` while
preserving any step at level `m` from `(p, q)`. -/
private lemma bridge_upper_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 3 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1) {k : ℕ} (hk : k < B.max' hB_ne)
    {u_le a_le x_le y_le : QuasiJohnsonVertex V (B.filter (· ≤ k))}
    {p : (quasiJohnsonGraph V (B.filter (· ≤ k))).Walk u_le a_le}
    {q : (quasiJohnsonGraph V (B.filter (· ≤ k))).Walk x_le y_le}
    (hpq : IsP2CPaths p q)
    {b'_gt v_gt : QuasiJohnsonVertex V (B.filter (k < ·))} (hgt_ne : b'_gt ≠ v_gt)
    (hadj : (quasiJohnsonGraph V B).Adj
      (quasiJohnsonGraphLeEmb V B k a_le) (quasiJohnsonGraphGtEmb V B k b'_gt)) :
    ∃ (p' : (quasiJohnsonGraph V B).Walk
        (quasiJohnsonGraphLeEmb V B k u_le) (quasiJohnsonGraphGtEmb V B k v_gt))
      (q' : (quasiJohnsonGraph V B).Walk
        (quasiJohnsonGraphLeEmb V B k x_le) (quasiJohnsonGraphLeEmb V B k y_le)),
      IsP2CPaths p' q' ∧
      HasStepIn {w | w.1.card = B.max' hB_ne} p' ∧
      ∀ m : ℕ,
        (HasStepIn {w | w.1.card = m} p ∨ HasStepIn {w | w.1.card = m} q) →
        (HasStepIn {w | w.1.card = m} p' ∨ HasStepIn {w | w.1.card = m} q') := by
  let B_gt := B.filter (k < ·)
  have hB_gt_ne : B_gt.Nonempty := ⟨B.max' hB_ne, Finset.mem_filter.mpr ⟨B.max'_mem hB_ne, hk⟩⟩
  have hB_gt_bounds : ∀ b ∈ B_gt, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B hb)
  obtain ⟨r, hr, -, hr_max⟩ :=
    exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn hB_gt_ne hB_gt_bounds hgt_ne
  let f_le := (quasiJohnsonGraphLeEmb V B k).toHom
  let f_gt := (quasiJohnsonGraphGtEmb V B k).toHom
  have hf_le : Function.Injective f_le := (quasiJohnsonGraphLeEmb V B k).injective
  have hf_gt : Function.Injective f_gt := (quasiJohnsonGraphGtEmb V B k).injective
  have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V B k
  have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V B k
  have hpq_rev := isP2CPaths_bridge_one f_le f_gt hf_le hf_gt hdisj hcov
    hpq.symm_left (isHamiltonian_reverse hr) hadj.symm
  let w_rev :=
    (r.reverse.map f_gt).append (SimpleGraph.Walk.cons hadj.symm (p.reverse.map f_le))
  refine ⟨w_rev.reverse, q.map f_le, hpq_rev.symm_left, ?_, fun m hm ↦ ?_⟩
  · rw [← max'_filter_gt_eq hB_ne hk]
    exact ((hr_max.reverse.map f_gt fun z hz ↦ hz).append_left _).reverse
  · rcases hm with hp_m | hq_m
    · exact Or.inl ((((hp_m.reverse.map f_le fun z hz ↦ hz).cons_right hadj.symm).append_right
        (r.reverse.map f_gt)).reverse)
    · exact Or.inr (hq_m.map f_le fun z hz ↦ hz)

private lemma max'_filter_le_of_mem {B : Finset ℕ} {k : ℕ} (hkB : k ∈ B) :
    (B.filter (· ≤ k)).max' ⟨k, Finset.mem_filter.mpr ⟨hkB, le_rfl⟩⟩ = k := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun c hc ↦ (Finset.mem_filter.mp hc).2
  · exact (B.filter (· ≤ k)).le_max' k (Finset.mem_filter.mpr ⟨hkB, le_rfl⟩)

/-- Independent Hamiltonian walks across the threshold `k` (`B.min' ≤ k < B.max'`) yield a
`HasBoundaryP2C` cover whenever `u, v` have cardinality `≤ k` and `x, y` have cardinality `> k`. -/
private lemma hasBoundaryP2C_of_threshold_split {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn3 : 3 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {k : ℕ} (hk_lo : B.min' hB_ne ≤ k) (hk_hi : k < B.max' hB_ne)
    {u v x y : QuasiJohnsonVertex V B} (huv : u ≠ v) (hxy : x ≠ y)
    (hu : u.1.card ≤ k) (hv : v.1.card ≤ k) (hx : k < x.1.card) (hy : k < y.1.card) :
    HasBoundaryP2C hB_ne u v x y := by
  let B_le := B.filter (· ≤ k)
  let B_gt := B.filter (k < ·)
  have hB_le_ne : B_le.Nonempty := ⟨B.min' hB_ne, Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hk_lo⟩⟩
  have hB_gt_ne : B_gt.Nonempty := ⟨B.max' hB_ne, Finset.mem_filter.mpr ⟨B.max'_mem hB_ne, hk_hi⟩⟩
  have hB_le_bounds : ∀ b ∈ B_le, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B hb)
  have hB_gt_bounds : ∀ b ∈ B_gt, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B hb)
  let f_le := (quasiJohnsonGraphLeEmb V B k).toHom
  let f_gt := (quasiJohnsonGraphGtEmb V B k).toHom
  have hf_le : Function.Injective f_le := (quasiJohnsonGraphLeEmb V B k).injective
  have hf_gt : Function.Injective f_gt := (quasiJohnsonGraphGtEmb V B k).injective
  have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V B k
  have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V B k
  let u_le : QuasiJohnsonVertex V B_le := ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu⟩⟩
  let v_le : QuasiJohnsonVertex V B_le := ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hv⟩⟩
  let x_gt : QuasiJohnsonVertex V B_gt := ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩
  let y_gt : QuasiJohnsonVertex V B_gt := ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩⟩
  have huv_le : u_le ≠ v_le := fun h ↦ huv (congrArg f_le h)
  have hxy_gt : x_gt ≠ y_gt := fun h ↦ hxy (congrArg f_gt h)
  obtain ⟨p, hp, hp_lo, -⟩ :=
    exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn3 hB_le_ne hB_le_bounds huv_le
  obtain ⟨q, hq_ham, -, hq_hi⟩ :=
    exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph hn3 hB_gt_ne hB_gt_bounds hxy_gt
  refine ⟨p.map f_le, q.map f_gt,
    isP2CPaths_of_two_hamiltonian f_le f_gt hf_le hf_gt hdisj hcov hp hq_ham, ?_, ?_⟩
  · rw [← min'_filter_le_eq hB_ne hk_lo]
    exact Or.inl (hp_lo.map f_le fun z hz ↦ hz)
  · rw [← max'_filter_gt_eq hB_ne hk_hi]
    exact Or.inr (hq_hi.map f_gt fun z hz ↦ hz)

/-- Extend `P2C` paths `(p₁, q₁)` on `B.filter (· ≤ k)` (`p₁ : s₁ ↝ b`, `q₁ : s₂ ↝ t₂`) with
`b.1.card = k < B.max'` and `k < t₁.1.card` to `HasBoundaryP2C hB_ne s₁ t₁ s₂ t₂` by choosing an
inter-level neighbor `b'` of `b` avoiding `t₁` and bridging an upper Hamiltonian walk `b' ↝ t₁`. -/
private lemma bridge_le_to_top {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ c ∈ B, 1 ≤ c ∧ c ≤ Fintype.card V - 1)
    {k : ℕ} (hk_hi : k < B.max' hB_ne)
    {s₁ t₁ s₂ t₂ b : QuasiJohnsonVertex V B}
    (hs₁ : s₁.1.card ≤ k) (hb : b.1.card = k) (ht₁ : k < t₁.1.card)
    (hs₂ : s₂.1.card ≤ k) (ht₂ : t₂.1.card ≤ k)
    {p₁ : (quasiJohnsonGraph V (B.filter (· ≤ k))).Walk
      ⟨s₁.1, Finset.mem_filter.mpr ⟨s₁.2, hs₁⟩⟩
      ⟨b.1, Finset.mem_filter.mpr ⟨b.2, le_of_eq hb⟩⟩}
    {q₁ : (quasiJohnsonGraph V (B.filter (· ≤ k))).Walk
      ⟨s₂.1, Finset.mem_filter.mpr ⟨s₂.2, hs₂⟩⟩
      ⟨t₂.1, Finset.mem_filter.mpr ⟨t₂.2, ht₂⟩⟩}
    (hpq₁ : IsP2CPaths p₁ q₁)
    (hlo₁ : HasStepIn {w | w.1.card = B.min' hB_ne} p₁ ∨
      HasStepIn {w | w.1.card = B.min' hB_ne} q₁) :
    HasBoundaryP2C hB_ne s₁ t₁ s₂ t₂ := by
  let B_gt := B.filter (k < ·)
  have hB_gt_ne : B_gt.Nonempty := ⟨B.max' hB_ne, Finset.mem_filter.mpr ⟨B.max'_mem hB_ne, hk_hi⟩⟩
  let nxt := B_gt.min' hB_gt_ne
  have hcons_nxt : ConsecutiveIn B k nxt := consecutiveIn_filter_gt_min (hb ▸ b.2) hB_gt_ne
  obtain ⟨b', hb'_card, hb't₁, hadj_b⟩ :=
    exists_adj_quasiJohnsonGraph_succ_ne hn hB hcons_nxt hb t₁
  have hk_lt_nxt : k < nxt := (Finset.mem_filter.mp (B_gt.min'_mem hB_gt_ne)).2
  let b'_gt : QuasiJohnsonVertex V B_gt :=
    ⟨b'.1, Finset.mem_filter.mpr ⟨b'.2, hb'_card ▸ hk_lt_nxt⟩⟩
  let t₁_gt : QuasiJohnsonVertex V B_gt := ⟨t₁.1, Finset.mem_filter.mpr ⟨t₁.2, ht₁⟩⟩
  have hb't₁_gt : b'_gt ≠ t₁_gt := fun h ↦ hb't₁ (Subtype.ext (Subtype.mk.inj h))
  obtain ⟨p', q', hpq', hp'_hi, hpres⟩ :=
    bridge_upper_hamiltonian (by omega) hB_ne hB hk_hi hpq₁ hb't₁_gt hadj_b
  exact ⟨p', q', hpq', hpres (B.min' hB_ne) hlo₁, Or.inl hp'_hi⟩

private lemma bridge_mid_to_le {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ c ∈ B, 1 ≤ c ∧ c ≤ Fintype.card V - 1)
    {k₁ k₂ : ℕ} (hk₁_lo : B.min' hB_ne < k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂B : k₂ ∈ B)
    {u t₁ s₂ t₂ a : QuasiJohnsonVertex V B}
    (hu : u.1.card < k₁) (ha : a.1.card = k₁)
    (ht₁ : k₁ ≤ t₁.1.card ∧ t₁.1.card ≤ k₂)
    (hs₂ : k₁ ≤ s₂.1.card ∧ s₂.1.card ≤ k₂)
    (ht₂ : k₁ ≤ t₂.1.card ∧ t₂.1.card ≤ k₂)
    (hp2c : HasP2C (quasiJohnsonGraph V ((B.filter (· ≤ k₂)).filter (k₁ - 1 < ·)))
      ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a.2, ha ▸ hk₁₂⟩, by omega⟩⟩
      ⟨t₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₁.2, ht₁.2⟩, by omega⟩⟩
      ⟨s₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₂.2, hs₂.2⟩, by omega⟩⟩
      ⟨t₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₂.2, ht₂.2⟩, by omega⟩⟩) :
    ∃ (p₁ : (quasiJohnsonGraph V (B.filter (· ≤ k₂))).Walk
        ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by omega⟩⟩
        ⟨t₁.1, Finset.mem_filter.mpr ⟨t₁.2, ht₁.2⟩⟩)
      (q₁ : (quasiJohnsonGraph V (B.filter (· ≤ k₂))).Walk
        ⟨s₂.1, Finset.mem_filter.mpr ⟨s₂.2, hs₂.2⟩⟩
        ⟨t₂.1, Finset.mem_filter.mpr ⟨t₂.2, ht₂.2⟩⟩),
      IsP2CPaths p₁ q₁ ∧ HasStepIn {w | w.1.card = B.min' hB_ne} p₁ := by
  let lo := B.min' hB_ne
  have hk₁_B : k₁ ∈ B := ha ▸ a.2
  have hk₁_pos : 1 ≤ k₁ := (hB k₁ hk₁_B).1
  let B_le := B.filter (· ≤ k₂)
  have hB_le_ne : B_le.Nonempty := ⟨k₂, Finset.mem_filter.mpr ⟨hk₂B, le_rfl⟩⟩
  have hB_le_bounds : ∀ c ∈ B_le, 1 ≤ c ∧ c ≤ Fintype.card V - 1 :=
    fun c hc ↦ hB c (Finset.filter_subset _ B hc)
  have hmin_le : B_le.min' hB_le_ne = lo := min'_filter_le_eq hB_ne (by omega)
  let B_low := B_le.filter (· ≤ k₁ - 1)
  have hlo_le_sub : lo ≤ k₁ - 1 := by omega
  have hB_low_ne : B_low.Nonempty :=
    ⟨lo, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, by omega⟩, hlo_le_sub⟩⟩
  let prev := B_low.max' hB_low_ne
  have hcons_prev : ConsecutiveIn B_le prev k₁ :=
    consecutiveIn_filter_le_max hk₁_pos hB_low_ne (Finset.mem_filter.mpr ⟨hk₁_B, hk₁₂⟩)
  let u_le : QuasiJohnsonVertex V B_le := ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by omega⟩⟩
  let a_le : QuasiJohnsonVertex V B_le := ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ha ▸ hk₁₂⟩⟩
  have ha_le_card : a_le.1.card = k₁ := ha
  obtain ⟨a'_le, ha'_card, ha'u_le, hadj_a⟩ :=
    exists_adj_quasiJohnsonGraph_pred_ne hn hB_le_bounds hcons_prev ha_le_card u_le
  obtain ⟨p₀, q₀, hpq₀⟩ := hp2c
  have hprev_le : prev ≤ k₁ - 1 := (Finset.mem_filter.mp (B_low.max'_mem hB_low_ne)).2
  let u_low : QuasiJohnsonVertex V B_low := ⟨u.1, Finset.mem_filter.mpr ⟨u_le.2, by omega⟩⟩
  let a'_low : QuasiJohnsonVertex V B_low :=
    ⟨a'_le.1, Finset.mem_filter.mpr ⟨a'_le.2, ha'_card ▸ hprev_le⟩⟩
  have hua'_low : u_low ≠ a'_low := fun h ↦ ha'u_le (Subtype.ext (Subtype.mk.inj h).symm)
  have hadj_a' : (quasiJohnsonGraph V B_le).Adj
      (quasiJohnsonGraphLeEmb V B_le (k₁ - 1) a'_low)
      (quasiJohnsonGraphGtEmb V B_le (k₁ - 1)
        ⟨a.1, Finset.mem_filter.mpr ⟨a_le.2, by omega⟩⟩) := hadj_a.symm
  obtain ⟨p₁, q₁, hpq₁, hp₁_lo, -⟩ :=
    bridge_lower_hamiltonian (by omega) hB_le_ne hB_le_bounds (hmin_le ▸ hlo_le_sub) hua'_low
      hpq₀ hadj_a'
  rw [hmin_le] at hp₁_lo
  exact ⟨p₁, q₁, hpq₁, hp₁_lo⟩

private lemma bridge_ternary_same_walk {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {k₁ k₂ : ℕ} (hk₁_lo : B.min' hB_ne < k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂_hi : k₂ < B.max' hB_ne)
    {u v x y a b : QuasiJohnsonVertex V B}
    (hu : u.1.card < k₁) (hv : k₂ < v.1.card)
    (ha : a.1.card = k₁) (hb : b.1.card = k₂)
    (hx : k₁ ≤ x.1.card ∧ x.1.card ≤ k₂) (hy : k₁ ≤ y.1.card ∧ y.1.card ≤ k₂)
    (hp2c : HasP2C (quasiJohnsonGraph V ((B.filter (· ≤ k₂)).filter (k₁ - 1 < ·)))
      ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a.2, ha ▸ hk₁₂⟩, by omega⟩⟩
      ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨b.2, le_of_eq hb⟩, by omega⟩⟩
      ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.2, hx.2⟩, by omega⟩⟩
      ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨y.2, hy.2⟩, by omega⟩⟩) :
    HasBoundaryP2C hB_ne u v x y := by
  obtain ⟨p₁, q₁, hpq₁, hp₁_lo⟩ := bridge_mid_to_le hn hB_ne hB hk₁_lo hk₁₂ (hb ▸ b.2)
    hu ha ⟨hb ▸ hk₁₂, le_of_eq hb⟩ hx hy hp2c
  exact bridge_le_to_top hn hB_ne hB hk₂_hi (by omega) hb hv hx.2 hy.2 hpq₁ (Or.inl hp₁_lo)

private lemma bridge_ternary_split_walks {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {k₁ k₂ : ℕ} (hk₁_lo : B.min' hB_ne < k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂_hi : k₂ < B.max' hB_ne)
    {u v x y a b : QuasiJohnsonVertex V B}
    (hu : u.1.card < k₁) (hy : k₂ < y.1.card)
    (ha : a.1.card = k₁) (hb : b.1.card = k₂)
    (hv : k₁ ≤ v.1.card ∧ v.1.card ≤ k₂) (hx : k₁ ≤ x.1.card ∧ x.1.card ≤ k₂)
    (hp2c : HasP2C (quasiJohnsonGraph V ((B.filter (· ≤ k₂)).filter (k₁ - 1 < ·)))
      ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a.2, ha ▸ hk₁₂⟩, by omega⟩⟩
      ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨v.2, hv.2⟩, by omega⟩⟩
      ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.2, hx.2⟩, by omega⟩⟩
      ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨b.2, le_of_eq hb⟩, by omega⟩⟩) :
    HasBoundaryP2C hB_ne u v x y := by
  obtain ⟨p₁, q₁, hpq₁, hp₁_lo⟩ := bridge_mid_to_le hn hB_ne hB hk₁_lo hk₁₂ (hb ▸ b.2)
    hu ha hv hx ⟨hb ▸ hk₁₂, le_of_eq hb⟩ hp2c
  exact (bridge_le_to_top hn hB_ne hB hk₂_hi hx.2 hb hy (by omega) hv.2 hpq₁.swap
    (Or.inr hp₁_lo)).swap

end InternalHelpers

/-! ### 3. Case 2: Terminals in Two Occupied Boundary Levels -/

section TwoLevels

private lemma hasBoundaryP2C_case_two_one {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hlt : B.min' hB_ne < B.max' hB_ne)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = B.min' hB_ne)
    (hx : x.1.card = B.max' hB_ne) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y :=
  hasBoundaryP2C_of_threshold_split (by omega) hB_ne hB (k := B.max' hB_ne - 1)
    (by omega) (by omega) hq.1 hq.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega)

private lemma hasBoundaryP2C_case_two_two_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hlt : B.min' hB_ne < B.max' hB_ne) (hhi_lt : B.max' hB_ne < Fintype.card V - 1)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = B.max' hB_ne)
    (hx : x.1.card = B.min' hB_ne) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne
  let hi := B.max' hB_ne
  have hlo_le : lo ≤ hi - 1 := by omega
  have hhi_bounds := hB hi (B.max'_mem hB_ne)
  let B_low := B.filter (· ≤ hi - 1)
  let B_hi := B.filter (hi - 1 < ·)
  have hB_low_ne : B_low.Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hlo_le⟩⟩
  have hB_low_bounds : ∀ b ∈ B_low, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B hb)
  have hB_hi_eq : B_hi = {hi} := filter_gt_max_sub_one_eq hB_ne hhi_bounds.1
  let prev := B_low.max' hB_low_ne
  have hcons : ConsecutiveIn B prev hi :=
    consecutiveIn_filter_le_max hhi_bounds.1 hB_low_ne (B.max'_mem hB_ne)
  let f_low := (quasiJohnsonGraphLeEmb V B (hi - 1)).toHom
  let f_hi := (quasiJohnsonGraphGtEmb V B (hi - 1)).toHom
  have hf_low : Function.Injective f_low := (quasiJohnsonGraphLeEmb V B (hi - 1)).injective
  have hf_hi : Function.Injective f_hi := (quasiJohnsonGraphGtEmb V B (hi - 1)).injective
  have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V B (hi - 1)
  have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V B (hi - 1)
  let u_low : QuasiJohnsonVertex V B_low := ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu ▸ hlo_le⟩⟩
  let x_low : QuasiJohnsonVertex V B_low := ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx ▸ hlo_le⟩⟩
  let v_hi : QuasiJohnsonVertex V B_hi := ⟨v.1, Finset.mem_filter.mpr ⟨v.2, by omega⟩⟩
  let y_hi : QuasiJohnsonVertex V B_hi := ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by omega⟩⟩
  obtain ⟨P₁, hP₁, hP₁_min, hP₁_prev⟩ := exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph
    (by omega) hB_low_ne hB_low_bounds (fun h : u_low = x_low ↦ hq.2.1 (congrArg f_low h))
  have hmin_eq : B_low.min' hB_low_ne = lo := min'_filter_le_eq hB_ne hlo_le
  rw [hmin_eq] at hP₁_min
  obtain ⟨a, b, hab, p₁, p₂, ha_card, hb_card, rfl⟩ := hP₁_prev
  have hp_lo_rem : HasStepIn {w | w.1.card = lo} p₁ ∨ HasStepIn {w | w.1.card = lo} p₂ := by
    rcases eq_or_lt_of_le (hmin_eq ▸ B_low.min'_le prev (B_low.max'_mem hB_low_ne)) with
      hlo_eq | hlo_lt_prev
    · have hlo_mem : lo ∈ B_low := Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hlo_le⟩
      have hlen := two_le_length_of_isHamiltonian hP₁ (le_trans (by omega : 3 ≤ Fintype.card V)
        (card_quasiJohnsonVertex_ge_of_mem hlo_mem (hB_low_bounds lo hlo_mem).1 (by omega)))
      have hall_lo (z : QuasiJohnsonVertex V B_low) : z.1.card = lo :=
        le_antisymm (hlo_eq ▸ B_low.le_max' z.1.card z.2) (hmin_eq ▸ B_low.min'_le z.1.card z.2)
      exact (hasStepIn_left_or_right_of_split hP₁.isPath hlen).imp
        (fun h ↦ h.mono_set fun z _ ↦ hall_lo z) (fun h ↦ h.mono_set fun z _ ↦ hall_lo z)
    · exact hP₁_min.of_append_cons_of_notMem
        (by change a.1.card ≠ lo; rw [ha_card]; exact ne_of_gt hlo_lt_prev)
  obtain ⟨a', b', ha'_card, hb'_card, ha'v, ha'y, hb'v, hb'y, ha'b', hadj_a, hadj_b⟩ :=
    exists_adj_quasiJohnsonGraph_succ_ne_pair_of_lt hn hcons hhi_lt (ha_card : (f_low a).1.card = _)
      (hb_card : (f_low b).1.card = _) (hf_low.ne hab.ne) v y
  let a'_hi : QuasiJohnsonVertex V B_hi := ⟨a'.1, Finset.mem_filter.mpr ⟨a'.2, by omega⟩⟩
  let b'_hi : QuasiJohnsonVertex V B_hi := ⟨b'.1, Finset.mem_filter.mpr ⟨b'.2, by omega⟩⟩
  have hq_hi : IsDisjointTerminalQuadruple a'_hi v_hi b'_hi y_hi :=
    ⟨fun h ↦ ha'v (congrArg f_hi h), fun h ↦ ha'b' (congrArg f_hi h),
      fun h ↦ ha'y (congrArg f_hi h), fun h ↦ hb'v (congrArg f_hi h).symm,
      fun h ↦ hq.2.2.2.2.1 (congrArg f_hi h), fun h ↦ hb'y (congrArg f_hi h)⟩
  obtain ⟨q₁, q₂, hq₁₂, hq₁_hi, -⟩ :=
    exists_isP2CPaths_singleton_level hn hB_hi_eq hhi_bounds.1 hhi_bounds.2 hq_hi
  refine ⟨_, _, isP2CPaths_hamiltonian_splice_p2c f_low f_hi hf_low hf_hi hdisj hcov hP₁ hq₁₂
      hadj_a hadj_b, ?_,
      Or.inl (((hq₁_hi.map f_hi fun z hz ↦ hz).cons_right hadj_a).append_right (p₁.map f_low))⟩
  rcases hp_lo_rem with hp₁_lo | hp₂_lo
  · exact Or.inl ((hp₁_lo.map f_low fun z hz ↦ hz).append_left _)
  · exact Or.inr ((hp₂_lo.reverse.map f_low fun z hz ↦ hz).append_left _)

/-- Case 2.2 of the multi-level local `P2C` construction: when `B.min' < B.max'`, `u` and `x` lie
in `B.min'`, and `v` and `y` lie in `B.max'`, `quasiJohnsonGraph V B` admits a `HasBoundaryP2C`
cover for `(u, v, x, y)`. -/
theorem hasBoundaryP2C_case_two_two {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hlt : B.min' hB_ne < B.max' hB_ne)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = B.max' hB_ne)
    (hx : x.1.card = B.min' hB_ne) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  have hhi_bounds := hB hi (B.max'_mem hB_ne)
  rcases lt_or_eq_of_le hhi_bounds.2 with hhi_lt | hhi_eq
  · exact hasBoundaryP2C_case_two_two_of_lt hn hB_ne hB hq hlt hhi_lt hu hv hx hy
  · have hlo_le : lo ≤ hi - 1 := by omega
    let B_low := B.filter (· ≤ hi - 1); let B_hi := B.filter (hi - 1 < ·)
    have hB_low_ne : B_low.Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hlo_le⟩⟩
    have hB_low_bounds : ∀ b ∈ B_low, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
      fun b hb ↦ hB b (Finset.filter_subset _ B hb)
    have hB_hi_eq : B_hi = {hi} := filter_gt_max_sub_one_eq hB_ne hhi_bounds.1
    let prev := B_low.max' hB_low_ne
    have hcons : ConsecutiveIn B prev hi :=
      consecutiveIn_filter_le_max hhi_bounds.1 hB_low_ne (B.max'_mem hB_ne)
    let f_low := (quasiJohnsonGraphLeEmb V B (hi - 1)).toHom
    let f_hi := (quasiJohnsonGraphGtEmb V B (hi - 1)).toHom
    have hf_low : Function.Injective f_low := (quasiJohnsonGraphLeEmb V B (hi - 1)).injective
    have hf_hi : Function.Injective f_hi := (quasiJohnsonGraphGtEmb V B (hi - 1)).injective
    have hdisj := disjoint_range_quasiJohnsonGraphLeEmb_gtEmb V B (hi - 1)
    have hcov := mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V B (hi - 1)
    let u_low : QuasiJohnsonVertex V B_low := ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu ▸ hlo_le⟩⟩
    let x_low : QuasiJohnsonVertex V B_low := ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx ▸ hlo_le⟩⟩
    let v_hi : QuasiJohnsonVertex V B_hi := ⟨v.1, Finset.mem_filter.mpr ⟨v.2, by omega⟩⟩
    let y_hi : QuasiJohnsonVertex V B_hi := ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by omega⟩⟩
    have hvy_hi : v_hi ≠ y_hi := fun h ↦ hq.2.2.2.2.1 (congrArg f_hi h)
    let iso := quasiJohnsonGraphIsoJohnsonOfEqSingleton (V := V) hB_hi_eq
    obtain ⟨P₂, hP₂⟩ := ((isHamiltonConnected_iff_of_iso iso.symm).mp
      (isHamiltonConnected_johnsonGraph (by omega))).exists_isHamiltonian hvy_hi
    have hlen := two_le_length_of_isHamiltonian hP₂ (le_trans (by omega : 3 ≤ Fintype.card V)
      (card_quasiJohnsonVertex_ge_of_mem (hB_hi_eq ▸ Finset.mem_singleton_self hi)
        hhi_bounds.1 (by omega)))
    obtain ⟨c, d, hcd, p₁, p₂, -, -, rfl⟩ := hasStepIn_univ_of_ne hvy_hi P₂
    have hall_hi (z : QuasiJohnsonVertex V B_hi) : z.1.card = hi :=
      Finset.mem_singleton.mp (hB_hi_eq ▸ z.2)
    have hp_hi_rem : HasStepIn {w | w.1.card = hi} p₁ ∨ HasStepIn {w | w.1.card = hi} p₂ :=
      (hasStepIn_left_or_right_of_split hP₂.isPath hlen).imp
        (fun h ↦ h.mono_set fun z _ ↦ hall_hi z) (fun h ↦ h.mono_set fun z _ ↦ hall_hi z)
    obtain ⟨c', d', hc'_card, hd'_card, hc'u, hc'x, hd'u, hd'x, hc'd', hadj_c, hadj_d⟩ :=
      exists_adj_quasiJohnsonGraph_pred_card_sub_one_ne_pair hn hB (hhi_eq ▸ hcons)
        ((hall_hi c).trans hhi_eq) ((hall_hi d).trans hhi_eq) (hf_hi.ne hcd.ne) u x
    have hprev_le : prev ≤ hi - 1 := (Finset.mem_filter.mp (B_low.max'_mem hB_low_ne)).2
    let c'_low : QuasiJohnsonVertex V B_low :=
      ⟨c'.1, Finset.mem_filter.mpr ⟨c'.2, hc'_card ▸ hprev_le⟩⟩
    let d'_low : QuasiJohnsonVertex V B_low :=
      ⟨d'.1, Finset.mem_filter.mpr ⟨d'.2, hd'_card ▸ hprev_le⟩⟩
    have hq_low : IsDisjointTerminalQuadruple c'_low u_low d'_low x_low :=
      ⟨fun h ↦ hc'u (congrArg f_low h), fun h ↦ hc'd' (congrArg f_low h),
        fun h ↦ hc'x (congrArg f_low h), fun h ↦ hd'u (congrArg f_low h).symm,
        fun h ↦ hq.2.1 (congrArg f_low h), fun h ↦ hd'x (congrArg f_low h)⟩
    have hmin_eq : B_low.min' hB_low_ne = lo := min'_filter_le_eq hB_ne hlo_le
    have hQ_ex : ∃ (q₁ : (quasiJohnsonGraph V B_low).Walk c'_low u_low)
        (q₂ : (quasiJohnsonGraph V B_low).Walk d'_low x_low),
        IsP2CPaths q₁ q₂ ∧
        (HasStepIn {w | w.1.card = lo} q₁ ∨ HasStepIn {w | w.1.card = lo} q₂) := by
      rcases eq_or_lt_of_le (hmin_eq ▸ B_low.min'_le prev (B_low.max'_mem hB_low_ne)) with
        hlo_eq | hlo_lt_prev
      · have hB_low_eq : B_low = {lo} := by
          ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz ↦ le_antisymm (hlo_eq ▸ B_low.le_max' z hz) (hmin_eq ▸ B_low.min'_le z hz),
            fun hz ↦ hz ▸ Finset.mem_filter.mpr ⟨B.min'_mem hB_ne, hlo_le⟩⟩
        obtain ⟨q₁, q₂, hq₁₂, hq₁_lo, -⟩ := exists_isP2CPaths_singleton_level hn hB_low_eq
          (hB lo (B.min'_mem hB_ne)).1 (hB lo (B.min'_mem hB_ne)).2 hq_low
        exact ⟨q₁, q₂, hq₁₂, Or.inl hq₁_lo⟩
      · obtain ⟨q₁, q₂, hq₁₂, hlo_step, -⟩ := (hasBoundaryP2C_case_two_two_of_lt hn hB_low_ne
          hB_low_bounds hq_low.symm_left.symm_right (hmin_eq.symm ▸ hlo_lt_prev) (by omega)
          (hu.trans hmin_eq.symm) hc'_card (hx.trans hmin_eq.symm) hd'_card).symm_left.symm_right
        rw [hmin_eq] at hlo_step; exact ⟨q₁, q₂, hq₁₂, hlo_step⟩
    obtain ⟨q₁, q₂, hq₁₂, hlo_step⟩ := hQ_ex
    have hvuyx : HasBoundaryP2C hB_ne v u y x := by
      refine ⟨_, _, isP2CPaths_hamiltonian_splice_p2c f_hi f_low hf_hi hf_low hdisj.symm
          (fun w ↦ (hcov w).symm) hP₂ hq₁₂ hadj_c hadj_d, ?_, ?_⟩
      · rcases hlo_step with hq₁_lo | hq₂_lo
        · exact Or.inl (((hq₁_lo.map f_low fun z hz ↦ hz).cons_right hadj_c).append_right _)
        · exact Or.inr (((hq₂_lo.map f_low fun z hz ↦ hz).cons_right hadj_d).append_right _)
      · rcases hp_hi_rem with hp₁_hi | hp₂_hi
        · exact Or.inl ((hp₁_hi.map f_hi fun z hz ↦ hz).append_left _)
        · exact Or.inr ((hp₂_hi.reverse.map f_hi fun z hz ↦ hz).append_left _)
    exact hvuyx.symm_left.symm_right

private lemma hasBoundaryP2C_case_two_three_lo {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hlt : B.min' hB_ne < B.max' hB_ne)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = B.min' hB_ne)
    (hx : x.1.card = B.min' hB_ne) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne
  have hlo_bounds := hB lo (B.min'_mem hB_ne)
  obtain ⟨a, ha_card, hau, hav, hax⟩ :=
    exists_level_ne_three hn (B.min'_mem hB_ne) hlo_bounds.1 hlo_bounds.2 u v x
  have hq_le : IsDisjointTerminalQuadruple
      (⟨x.1, Finset.mem_filter.mpr ⟨x.2, le_of_eq hx⟩⟩ :
        QuasiJohnsonVertex V (B.filter (· ≤ lo)))
      ⟨a.1, Finset.mem_filter.mpr ⟨a.2, le_of_eq ha_card⟩⟩
      ⟨u.1, Finset.mem_filter.mpr ⟨u.2, le_of_eq hu⟩⟩
      ⟨v.1, Finset.mem_filter.mpr ⟨v.2, le_of_eq hv⟩⟩ :=
    ⟨fun h ↦ hax (Subtype.ext (Subtype.mk.inj h)).symm,
      fun h ↦ hq.2.1 (Subtype.ext (Subtype.mk.inj h)).symm,
      fun h ↦ hq.2.2.2.1 (Subtype.ext (Subtype.mk.inj h)).symm,
      fun h ↦ hau (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hav (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.1 (Subtype.ext (Subtype.mk.inj h))⟩
  obtain ⟨p₀, q₀, hpq₀, -, hq₀_lo⟩ :=
    exists_isP2CPaths_singleton_level hn (filter_le_min_eq hB_ne) hlo_bounds.1 hlo_bounds.2 hq_le
  exact (bridge_le_to_top hn hB_ne hB hlt (le_of_eq hx) ha_card (hy ▸ hlt)
    (le_of_eq hu) (le_of_eq hv) hpq₀ (Or.inr hq₀_lo)).swap

private lemma compl_bounds_of_bounds {n : ℕ} {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ n - 1) :
    ∀ b' ∈ B.image (n - ·), 1 ≤ b' ∧ b' ≤ n - 1 := by
  intro b' hb'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  have hbb := hB b hb; omega

private lemma hasBoundaryP2C_case_two_three_hi {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hlt : B.min' hB_ne < B.max' hB_ne)
    (hu : u.1.card = B.max' hB_ne) (hv : v.1.card = B.max' hB_ne)
    (hx : x.1.card = B.max' hB_ne) (hy : y.1.card = B.min' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  have hB_le : ∀ b ∈ B, b ≤ Fintype.card V := fun b hb ↦ le_trans (hB b hb).2 (Nat.sub_le _ 1)
  let e := quasiJohnsonGraphComplIso hB_le
  have hB'_ne : (B.image (Fintype.card V - ·)).Nonempty := hB_ne.image _
  have hmin' := min'_image_sub_eq hB_ne hB_le
  have hmax' := max'_image_sub_eq (n := Fintype.card V) hB_ne
  have hhi_le := hB_le _ (B.max'_mem hB_ne)
  have hq' : IsDisjointTerminalQuadruple (e u) (e v) (e x) (e y) := by
    simp only [isDisjointTerminalQuadruple_iff, e.injective.ne_iff]; exact hq
  have hc (z : QuasiJohnsonVertex V B) : (e z).1.card = Fintype.card V - z.1.card := by
    rw [quasiJohnsonGraphComplIso_apply_val, Finset.card_compl]
  exact (hasBoundaryP2C_iff_complIso hB_ne hB_le).mpr
    (hasBoundaryP2C_case_two_three_lo hn hB'_ne (compl_bounds_of_bounds hB) hq'
      (by rw [hmin', hmax']; omega)
      (by rw [hc, hu, hmin']) (by rw [hc, hv, hmin'])
      (by rw [hc, hx, hmin']) (by rw [hc, hy, hmax']))

/-- Complete Case 2 theorem: when `B.min' < B.max'` and the four terminal cardinalities occupy
precisely the two boundary levels `{B.min', B.max'}`, `quasiJohnsonGraph V B` admits a
`HasBoundaryP2C` cover for `(u, v, x, y)`. -/
theorem hasBoundaryP2C_two_levels {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hlt : B.min' hB_ne < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, B.max' hB_ne}) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne
  let hi := B.max' hB_ne
  have hmem (z : QuasiJohnsonVertex V B)
      (hz : z.1.card ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ)) :
      z.1.card = lo ∨ z.1.card = hi := by rw [hS] at hz; simpa [lo, hi] using hz
  have hu := hmem u (by simp); have hv := hmem v (by simp)
  have hx := hmem x (by simp); have hy := hmem y (by simp)
  have hlo_in : lo ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) := by rw [hS]; simp [lo]
  have hhi_in : hi ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) := by rw [hS]; simp [hi]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlo_in hhi_in
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    rcases hx with hx | hx <;> rcases hy with hy | hy
  · exfalso; rcases hhi_in with h | h | h | h <;> omega
  · exact hasBoundaryP2C_case_two_three_lo hn hB_ne hB hq hlt hu hv hx hy
  · exact (hasBoundaryP2C_case_two_three_lo hn hB_ne hB hq.symm_right hlt hu hv hy hx).symm_right
  · exact hasBoundaryP2C_case_two_one hn hB_ne hB hq hlt hu hv hx hy
  · exact (hasBoundaryP2C_case_two_three_lo hn hB_ne hB hq.swap hlt hx hy hu hv).swap
  · exact hasBoundaryP2C_case_two_two hn hB_ne hB hq hlt hu hv hx hy
  · exact (hasBoundaryP2C_case_two_two hn hB_ne hB hq.symm_right hlt hu hv hy hx).symm_right
  · exact (hasBoundaryP2C_case_two_three_hi hn hB_ne hB
      hq.swap.symm_right hlt hx hy hv hu).symm_right.swap
  · exact (hasBoundaryP2C_case_two_three_lo hn hB_ne hB
      hq.symm_left.swap hlt hx hy hv hu).swap.symm_left
  · exact (hasBoundaryP2C_case_two_two hn hB_ne hB hq.symm_left hlt hv hu hx hy).symm_left
  · exact (hasBoundaryP2C_case_two_two hn hB_ne hB
      hq.symm_left.symm_right hlt hv hu hy hx).symm_right.symm_left
  · exact (hasBoundaryP2C_case_two_three_hi hn hB_ne hB hq.swap hlt hx hy hu hv).swap
  · exact (hasBoundaryP2C_case_two_one hn hB_ne hB hq.swap hlt hx hy hu hv).swap
  · exact (hasBoundaryP2C_case_two_three_hi hn hB_ne hB hq.symm_right hlt hu hv hy hx).symm_right
  · exact hasBoundaryP2C_case_two_three_hi hn hB_ne hB hq hlt hu hv hx hy
  · exfalso; rcases hlo_in with h | h | h | h <;> omega

end TwoLevels

/-! ### 4. Case 3: Terminals in Three Occupied Levels -/

section ThreeLevels

private lemma hasBoundaryP2C_case_three_one_one {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hn3 : 3 ≤ Fintype.card V) {mid : ℕ}
    (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = B.min' hB_ne)
    (hx : x.1.card = mid) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y :=
  hasBoundaryP2C_of_threshold_split hn3 hB_ne hB le_rfl (lt_trans hlo_mid hmid_hi)
    hq.1 hq.2.2.2.2.2 (le_of_eq hu) (le_of_eq hv) (hx ▸ hlo_mid)
    (hy ▸ lt_trans hlo_mid hmid_hi)

private lemma hasBoundaryP2C_case_three_one_two {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = mid)
    (hx : x.1.card = B.min' hB_ne) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  have hmid_B : mid ∈ B := hv ▸ v.2
  have hmid_bounds := hB mid hmid_B
  let B_le := B.filter (· ≤ mid)
  have hB_le_ne : B_le.Nonempty := ⟨mid, Finset.mem_filter.mpr ⟨hmid_B, le_rfl⟩⟩
  have hB_le_bounds : ∀ b ∈ B_le, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B hb)
  have hmin_le : B_le.min' hB_le_ne = B.min' hB_ne := min'_filter_le_eq hB_ne (le_of_lt hlo_mid)
  have hmax_le : B_le.max' hB_le_ne = mid := max'_filter_le_of_mem hmid_B
  obtain ⟨a, ha_card, hav⟩ := exists_level_ne hn hmid_B hmid_bounds.1 hmid_bounds.2 v
  let u_le : QuasiJohnsonVertex V B_le :=
    ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu ▸ le_of_lt hlo_mid⟩⟩
  let v_le : QuasiJohnsonVertex V B_le := ⟨v.1, Finset.mem_filter.mpr ⟨v.2, le_of_eq hv⟩⟩
  let x_le : QuasiJohnsonVertex V B_le :=
    ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx ▸ le_of_lt hlo_mid⟩⟩
  let a_le : QuasiJohnsonVertex V B_le := ⟨a.1, Finset.mem_filter.mpr ⟨a.2, le_of_eq ha_card⟩⟩
  have hau : u_le ≠ a_le := fun h ↦ by
    have hc := congrArg (fun z : QuasiJohnsonVertex V B_le ↦ z.1.card) h
    change u.1.card = a.1.card at hc; omega
  have hax : x_le ≠ a_le := fun h ↦ by
    have hc := congrArg (fun z : QuasiJohnsonVertex V B_le ↦ z.1.card) h
    change x.1.card = a.1.card at hc; omega
  have hq_le : IsDisjointTerminalQuadruple u_le v_le x_le a_le :=
    ⟨fun h ↦ hq.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.2.1 (Subtype.ext (Subtype.mk.inj h)), hau,
      fun h ↦ hq.2.2.2.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hav (Subtype.ext (Subtype.mk.inj h)).symm, hax⟩
  have hlt_le : B_le.min' hB_le_ne < B_le.max' hB_le_ne := by
    rw [hmin_le, hmax_le]; exact hlo_mid
  obtain ⟨p₀, q₀, hpq₀, hlo₀, -⟩ := hasBoundaryP2C_case_two_two hn hB_le_ne hB_le_bounds hq_le
    hlt_le (hu.trans hmin_le.symm) (hv.trans hmax_le.symm)
    (hx.trans hmin_le.symm) (ha_card.trans hmax_le.symm)
  rw [hmin_le] at hlo₀
  exact (bridge_le_to_top hn hB_ne hB hmid_hi (hx ▸ le_of_lt hlo_mid) ha_card (hy ▸ hmid_hi)
    (hu ▸ le_of_lt hlo_mid) (le_of_eq hv) hpq₀.swap hlo₀.symm).swap

private lemma hasP2C_mid_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1) {mid : ℕ}
    {s₁ t₁ s₂ t₂ : QuasiJohnsonVertex V B}
    (hs₁ : s₁.1.card = mid) (ht₁ : t₁.1.card = mid)
    (hs₂ : s₂.1.card = mid) (ht₂ : t₂.1.card = mid)
    (hq : IsDisjointTerminalQuadruple s₁ t₁ s₂ t₂)
    (hpos : 1 ≤ mid) :
    HasP2C (quasiJohnsonGraph V ((B.filter (· ≤ mid)).filter (mid - 1 < ·)))
      ⟨s₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₁.2, le_of_eq hs₁⟩, by omega⟩⟩
      ⟨t₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₁.2, le_of_eq ht₁⟩, by omega⟩⟩
      ⟨s₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₂.2, le_of_eq hs₂⟩, by omega⟩⟩
      ⟨t₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₂.2, le_of_eq ht₂⟩, by omega⟩⟩ := by
  have hmid_B : mid ∈ B := hs₁ ▸ s₁.2
  have hmid_bounds := hB mid hmid_B
  let B_mid := (B.filter (· ≤ mid)).filter (mid - 1 < ·)
  have hB_mid_eq : B_mid = {mid} := by
    have hB_le_ne : (B.filter (· ≤ mid)).Nonempty :=
      ⟨mid, Finset.mem_filter.mpr ⟨hmid_B, le_rfl⟩⟩
    have hmax := max'_filter_le_of_mem hmid_B
    have h := filter_gt_max_sub_one_eq hB_le_ne (by rw [hmax]; exact hpos)
    simpa [B_mid, hmax] using h
  have hq_mid : IsDisjointTerminalQuadruple
      (⟨s₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₁.2, le_of_eq hs₁⟩, by omega⟩⟩ :
        QuasiJohnsonVertex V B_mid)
      ⟨t₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₁.2, le_of_eq ht₁⟩, by omega⟩⟩
      ⟨s₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₂.2, le_of_eq hs₂⟩, by omega⟩⟩
      ⟨t₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₂.2, le_of_eq ht₂⟩, by omega⟩⟩ :=
    ⟨fun h ↦ hq.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.2.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.2.2.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.2.2.2.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.2.2.2.2.1 (Subtype.ext (Subtype.mk.inj h)),
      fun h ↦ hq.2.2.2.2.2 (Subtype.ext (Subtype.mk.inj h))⟩
  obtain ⟨p₀, q₀, hpq₀, -, -⟩ :=
    exists_isP2CPaths_singleton_level hn hB_mid_eq hpos hmid_bounds.2 hq_mid
  exact ⟨p₀, q₀, hpq₀⟩

private lemma hasBoundaryP2C_case_three_two_one {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hu : u.1.card = B.min' hB_ne) (hv : v.1.card = B.max' hB_ne)
    (hx : x.1.card = mid) (hy : y.1.card = mid) :
    HasBoundaryP2C hB_ne u v x y := by
  have hmid_B : mid ∈ B := hx ▸ x.2
  have hmid_bounds := hB mid hmid_B
  obtain ⟨a, b, ha_card, hb_card, hab, hax, hay, hbx, hby⟩ :=
    exists_level_pair_ne_two hn hmid_B hmid_bounds.1 hmid_bounds.2 x y
  exact bridge_ternary_same_walk hn hB_ne hB hlo_mid le_rfl hmid_hi
    (hu ▸ hlo_mid) (hv ▸ hmid_hi) ha_card hb_card ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (hasP2C_mid_singleton hn hB ha_card hb_card hx hy
      ⟨hab, hax, hay, hbx, hby, hq.2.2.2.2.2⟩ hmid_bounds.1)

private lemma hasBoundaryP2C_case_three_two_two {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hu : u.1.card = mid) (hv : v.1.card = B.min' hB_ne)
    (hx : x.1.card = mid) (hy : y.1.card = B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  have hmid_B : mid ∈ B := hu ▸ u.2
  have hmid_bounds := hB mid hmid_B
  obtain ⟨a, b, ha_card, hb_card, hab, hau, hax, hbu, hbx⟩ :=
    exists_level_pair_ne_two hn hmid_B hmid_bounds.1 hmid_bounds.2 u x
  exact (bridge_ternary_split_walks hn hB_ne hB hlo_mid le_rfl hmid_hi
    (hv ▸ hlo_mid) (hy ▸ hmid_hi) ha_card hb_card ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (hasP2C_mid_singleton hn hB ha_card hu hx hb_card
      ⟨hau, hax, hab, hq.2.1, hbu.symm, hbx.symm⟩ hmid_bounds.1)).symm_left

private lemma hasBoundaryP2C_of_pair_at {V : Type*} [DecidableEq V] {B : Finset ℕ}
    (hB_ne : B.Nonempty) {c : ℕ} {T : Finset ℕ}
    (hsame : ∀ {a b d e : QuasiJohnsonVertex V B},
      IsDisjointTerminalQuadruple a b d e →
      ({a.1.card, b.1.card, d.1.card, e.1.card} : Finset ℕ) = T →
      a.1.card = c → b.1.card = c → HasBoundaryP2C hB_ne a b d e)
    (hcross : ∀ {a b d e : QuasiJohnsonVertex V B},
      IsDisjointTerminalQuadruple a b d e →
      ({a.1.card, b.1.card, d.1.card, e.1.card} : Finset ℕ) = T →
      a.1.card = c → d.1.card = c → HasBoundaryP2C hB_ne a b d e)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) = T)
    (hpair : (u.1.card = c ∧ v.1.card = c) ∨ (x.1.card = c ∧ y.1.card = c) ∨
      (u.1.card = c ∧ x.1.card = c) ∨ (v.1.card = c ∧ x.1.card = c) ∨
      (u.1.card = c ∧ y.1.card = c) ∨ (v.1.card = c ∧ y.1.card = c)) :
    HasBoundaryP2C hB_ne u v x y := by
  have hperm {a b d e : ℕ}
      (heq : ({a, b, d, e} : Finset ℕ) = {u.1.card, v.1.card, x.1.card, y.1.card}) :
      ({a, b, d, e} : Finset ℕ) = T := heq.trans hS
  rcases hpair with ⟨hu, hv⟩ | ⟨hx, hy⟩ | ⟨hu, hx⟩ | ⟨hv, hx⟩ | ⟨hu, hy⟩ | ⟨hv, hy⟩
  · exact hsame hq hS hu hv
  · exact (hsame hq.swap (hperm (by ext; simp; tauto)) hx hy).swap
  · exact hcross hq hS hu hx
  · exact (hcross hq.symm_left (hperm (by ext; simp; tauto)) hv hx).symm_left
  · exact (hcross hq.symm_right (hperm (by ext; simp; tauto)) hu hy).symm_right
  · exact (hcross hq.symm_left.symm_right
      (hperm (by ext; simp; tauto)) hv hy).symm_right.symm_left

private lemma hasBoundaryP2C_three_levels_two_lo {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, mid, B.max' hB_ne})
    (hpair : (u.1.card = B.min' hB_ne ∧ v.1.card = B.min' hB_ne) ∨
      (x.1.card = B.min' hB_ne ∧ y.1.card = B.min' hB_ne) ∨
      (u.1.card = B.min' hB_ne ∧ x.1.card = B.min' hB_ne) ∨
      (v.1.card = B.min' hB_ne ∧ x.1.card = B.min' hB_ne) ∨
      (u.1.card = B.min' hB_ne ∧ y.1.card = B.min' hB_ne) ∨
      (v.1.card = B.min' hB_ne ∧ y.1.card = B.min' hB_ne)) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  refine hasBoundaryP2C_of_pair_at hB_ne (fun {a b c d} hq' hS' ha hb ↦ ?_)
    (fun {a b c d} hq' hS' ha hc ↦ ?_) hq hS hpair
  · have hm : mid ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp
    have hh : hi ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp [hi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hh
    rcases (by omega : (c.1.card = mid ∧ d.1.card = hi) ∨
        (c.1.card = hi ∧ d.1.card = mid)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact hasBoundaryP2C_case_three_one_one hB_ne hB hq' (by omega) hlo_mid hmid_hi ha hb hc hd
    · exact (hasBoundaryP2C_case_three_one_one hB_ne hB hq'.symm_right (by omega) hlo_mid hmid_hi
        ha hb hd hc).symm_right
  · have hm : mid ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp
    have hh : hi ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp [hi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hh
    rcases (by omega : (b.1.card = mid ∧ d.1.card = hi) ∨
        (b.1.card = hi ∧ d.1.card = mid)) with ⟨hb, hd⟩ | ⟨hb, hd⟩
    · exact hasBoundaryP2C_case_three_one_two hn hB_ne hB hq' hlo_mid hmid_hi ha hb hc hd
    · exact (hasBoundaryP2C_case_three_one_two hn hB_ne hB hq'.swap hlo_mid hmid_hi
        hc hd ha hb).swap

private lemma hasBoundaryP2C_three_levels_two_hi {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, mid, B.max' hB_ne})
    (hpair : (u.1.card = B.max' hB_ne ∧ v.1.card = B.max' hB_ne) ∨
      (x.1.card = B.max' hB_ne ∧ y.1.card = B.max' hB_ne) ∨
      (u.1.card = B.max' hB_ne ∧ x.1.card = B.max' hB_ne) ∨
      (v.1.card = B.max' hB_ne ∧ x.1.card = B.max' hB_ne) ∨
      (u.1.card = B.max' hB_ne ∧ y.1.card = B.max' hB_ne) ∨
      (v.1.card = B.max' hB_ne ∧ y.1.card = B.max' hB_ne)) :
    HasBoundaryP2C hB_ne u v x y := by
  have hB_le : ∀ b ∈ B, b ≤ Fintype.card V := fun b hb ↦ le_trans (hB b hb).2 (Nat.sub_le _ 1)
  let e := quasiJohnsonGraphComplIso hB_le
  let B' := B.image (Fintype.card V - ·)
  have hB'_ne : B'.Nonempty := hB_ne.image _
  have hmin' : B'.min' hB'_ne = Fintype.card V - B.max' hB_ne := min'_image_sub_eq hB_ne hB_le
  have hmax' : B'.max' hB'_ne = Fintype.card V - B.min' hB_ne := max'_image_sub_eq hB_ne
  have hhi_le : B.max' hB_ne ≤ Fintype.card V := hB_le _ (B.max'_mem hB_ne)
  let mid' := Fintype.card V - mid
  have hq' : IsDisjointTerminalQuadruple (e u) (e v) (e x) (e y) := by
    simp only [isDisjointTerminalQuadruple_iff, e.injective.ne_iff]; exact hq
  have hcard_e (z : QuasiJohnsonVertex V B) : (e z).1.card = Fintype.card V - z.1.card := by
    rw [quasiJohnsonGraphComplIso_apply_val, Finset.card_compl]
  have hS' : ({(e u).1.card, (e v).1.card, (e x).1.card, (e y).1.card} : Finset ℕ) =
      {B'.min' hB'_ne, mid', B'.max' hB'_ne} := by
    have himg := congrArg (Finset.image (Fintype.card V - ·)) hS
    simp only [Finset.image_insert, Finset.image_singleton] at himg
    rw [hcard_e u, hcard_e v, hcard_e x, hcard_e y, himg, hmin', hmax']
    ext c; simp only [Finset.mem_insert, Finset.mem_singleton, mid']; tauto
  have hto_min {z : QuasiJohnsonVertex V B} (hz : z.1.card = B.max' hB_ne) :
      (e z).1.card = B'.min' hB'_ne := by rw [hcard_e, hz, hmin']
  have hpair' : ((e u).1.card = B'.min' hB'_ne ∧ (e v).1.card = B'.min' hB'_ne) ∨
      ((e x).1.card = B'.min' hB'_ne ∧ (e y).1.card = B'.min' hB'_ne) ∨
      ((e u).1.card = B'.min' hB'_ne ∧ (e x).1.card = B'.min' hB'_ne) ∨
      ((e v).1.card = B'.min' hB'_ne ∧ (e x).1.card = B'.min' hB'_ne) ∨
      ((e u).1.card = B'.min' hB'_ne ∧ (e y).1.card = B'.min' hB'_ne) ∨
      ((e v).1.card = B'.min' hB'_ne ∧ (e y).1.card = B'.min' hB'_ne) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hto_min h1, hto_min h2⟩
    · exact Or.inr (Or.inl ⟨hto_min h1, hto_min h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hto_min h1, hto_min h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hto_min h1, hto_min h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hto_min h1, hto_min h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hto_min h1, hto_min h2⟩))))
  exact (hasBoundaryP2C_iff_complIso hB_ne hB_le).mpr
    (hasBoundaryP2C_three_levels_two_lo hn hB'_ne (compl_bounds_of_bounds hB) hq'
      (by rw [hmin']; omega) (by rw [hmax']; omega) hS' hpair')

private lemma hasBoundaryP2C_three_levels_two_mid {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, mid, B.max' hB_ne})
    (hpair : (u.1.card = mid ∧ v.1.card = mid) ∨
      (x.1.card = mid ∧ y.1.card = mid) ∨
      (u.1.card = mid ∧ x.1.card = mid) ∨
      (v.1.card = mid ∧ x.1.card = mid) ∨
      (u.1.card = mid ∧ y.1.card = mid) ∨
      (v.1.card = mid ∧ y.1.card = mid)) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  refine hasBoundaryP2C_of_pair_at hB_ne (fun {a b c d} hq' hS' ha hb ↦ ?_)
    (fun {a b c d} hq' hS' ha hc ↦ ?_) hq hS hpair
  · have hl : lo ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp [lo]
    have hh : hi ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp [hi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hh
    rcases (by omega : (c.1.card = lo ∧ d.1.card = hi) ∨
        (c.1.card = hi ∧ d.1.card = lo)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact (hasBoundaryP2C_case_three_two_one hn hB_ne hB hq'.swap hlo_mid hmid_hi
        hc hd ha hb).swap
    · exact (hasBoundaryP2C_case_three_two_one hn hB_ne hB hq'.swap.symm_left hlo_mid hmid_hi
        hd hc ha hb).symm_left.swap
  · have hl : lo ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp [lo]
    have hh : hi ∈ ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) := by rw [hS']; simp [hi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hh
    rcases (by omega : (b.1.card = lo ∧ d.1.card = hi) ∨
        (b.1.card = hi ∧ d.1.card = lo)) with ⟨hb, hd⟩ | ⟨hb, hd⟩
    · exact hasBoundaryP2C_case_three_two_two hn hB_ne hB hq' hlo_mid hmid_hi ha hb hc hd
    · exact (hasBoundaryP2C_case_three_two_two hn hB_ne hB hq'.swap hlo_mid hmid_hi
        hc hd ha hb).swap

/-- Complete Case 3 theorem: when `B.min' < mid < B.max'` and the four terminal cardinalities
occupy precisely `{B.min', mid, B.max'}`, `quasiJohnsonGraph V B` admits a `HasBoundaryP2C` cover
for `(u, v, x, y)`. -/
theorem hasBoundaryP2C_three_levels {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {mid : ℕ} (hlo_mid : B.min' hB_ne < mid) (hmid_hi : mid < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, mid, B.max' hB_ne}) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  have hmem (z : QuasiJohnsonVertex V B)
      (hz : z.1.card ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ)) :
      z.1.card = lo ∨ z.1.card = mid ∨ z.1.card = hi := by
    rw [hS] at hz; simpa [lo, hi] using hz
  have hu := hmem u (by simp); have hv := hmem v (by simp)
  have hx := hmem x (by simp); have hy := hmem y (by simp)
  have hpig : ∃ c : ℕ, (c = lo ∨ c = mid ∨ c = hi) ∧
      ((u.1.card = c ∧ v.1.card = c) ∨ (x.1.card = c ∧ y.1.card = c) ∨
       (u.1.card = c ∧ x.1.card = c) ∨ (v.1.card = c ∧ x.1.card = c) ∨
       (u.1.card = c ∧ y.1.card = c) ∨ (v.1.card = c ∧ y.1.card = c)) := by
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    all_goals first
      | exact ⟨lo, Or.inl rfl, by omega⟩
      | exact ⟨mid, Or.inr (Or.inl rfl), by omega⟩
      | exact ⟨hi, Or.inr (Or.inr rfl), by omega⟩
  obtain ⟨c, rfl | rfl | rfl, hpair⟩ := hpig
  · exact hasBoundaryP2C_three_levels_two_lo hn hB_ne hB hq hlo_mid hmid_hi hS hpair
  · exact hasBoundaryP2C_three_levels_two_mid hn hB_ne hB hq hlo_mid hmid_hi hS hpair
  · exact hasBoundaryP2C_three_levels_two_hi hn hB_ne hB hq hlo_mid hmid_hi hS hpair

end ThreeLevels

/-! ### 5. Case 4 and Unified Master Multi-Level Local `P2C` Theorem -/

section FourLevelsAndMaster

private lemma hasP2C_mid_interval_two_two {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {l₂ l₃ : ℕ} (hl₂_pos : 1 ≤ l₂) (hl₂₃ : l₂ < l₃)
    {s₁ t₁ s₂ t₂ : QuasiJohnsonVertex V B}
    (hs₁ : s₁.1.card = l₂) (ht₁ : t₁.1.card = l₃)
    (hs₂ : s₂.1.card = l₂) (ht₂ : t₂.1.card = l₃)
    (hs₁₂ : s₁ ≠ s₂) (ht₁₂ : t₁ ≠ t₂) :
    HasP2C (quasiJohnsonGraph V ((B.filter (· ≤ l₃)).filter (l₂ - 1 < ·)))
      ⟨s₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₁.2, hs₁ ▸ le_of_lt hl₂₃⟩, by omega⟩⟩
      ⟨t₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₁.2, le_of_eq ht₁⟩, by omega⟩⟩
      ⟨s₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₂.2, hs₂ ▸ le_of_lt hl₂₃⟩, by omega⟩⟩
      ⟨t₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₂.2, le_of_eq ht₂⟩, by omega⟩⟩ := by
  let B_mid := (B.filter (· ≤ l₃)).filter (l₂ - 1 < ·)
  have hl₂_B : l₂ ∈ B := hs₁ ▸ s₁.2
  have hl₃_B : l₃ ∈ B := ht₁ ▸ t₁.2
  have hl₂_mid : l₂ ∈ B_mid :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hl₂_B, le_of_lt hl₂₃⟩, by omega⟩
  have hl₃_mid : l₃ ∈ B_mid :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hl₃_B, le_rfl⟩, by omega⟩
  have hB_mid_ne : B_mid.Nonempty := ⟨l₂, hl₂_mid⟩
  have hB_mid_bounds : ∀ b ∈ B_mid, 1 ≤ b ∧ b ≤ Fintype.card V - 1 :=
    fun b hb ↦ hB b (Finset.filter_subset _ B (Finset.filter_subset _ _ hb))
  have hmin_mid : B_mid.min' hB_mid_ne = l₂ :=
    le_antisymm (B_mid.min'_le l₂ hl₂_mid)
      (Finset.le_min' _ _ _ fun c hc ↦ by have h := (Finset.mem_filter.mp hc).2; omega)
  have hmax_mid : B_mid.max' hB_mid_ne = l₃ :=
    le_antisymm
      (Finset.max'_le _ _ _ fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
      (B_mid.le_max' l₃ hl₃_mid)
  have hne_cross {w₁ w₂ : QuasiJohnsonVertex V B_mid}
      (hw₁ : w₁.1.card = l₂) (hw₂ : w₂.1.card = l₃) : w₁ ≠ w₂ := fun h ↦ by
    have hc := congrArg (fun z : QuasiJohnsonVertex V B_mid ↦ z.1.card) h
    change w₁.1.card = w₂.1.card at hc; omega
  have hq_mid : IsDisjointTerminalQuadruple
      (⟨s₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₁.2, hs₁ ▸ le_of_lt hl₂₃⟩, by omega⟩⟩ :
        QuasiJohnsonVertex V B_mid)
      ⟨t₁.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₁.2, le_of_eq ht₁⟩, by omega⟩⟩
      ⟨s₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s₂.2, hs₂ ▸ le_of_lt hl₂₃⟩, by omega⟩⟩
      ⟨t₂.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t₂.2, le_of_eq ht₂⟩, by omega⟩⟩ :=
    ⟨hne_cross hs₁ ht₁, fun h ↦ hs₁₂ (Subtype.ext (Subtype.mk.inj h)),
      hne_cross hs₁ ht₂, (hne_cross hs₂ ht₁).symm,
      fun h ↦ ht₁₂ (Subtype.ext (Subtype.mk.inj h)), hne_cross hs₂ ht₂⟩
  have hlt_mid : B_mid.min' hB_mid_ne < B_mid.max' hB_mid_ne := by
    rw [hmin_mid, hmax_mid]; exact hl₂₃
  exact (hasBoundaryP2C_case_two_two hn hB_mid_ne hB_mid_bounds hq_mid hlt_mid
    (hs₁.trans hmin_mid.symm) (ht₁.trans hmax_mid.symm)
    (hs₂.trans hmin_mid.symm) (ht₂.trans hmax_mid.symm)).hasP2C

private lemma hasBoundaryP2C_four_levels_ordered {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset ℕ} (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {l₂ l₃ : ℕ} (h12 : B.min' hB_ne < l₂) (h23 : l₂ < l₃) (h34 : l₃ < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, l₂, l₃, B.max' hB_ne})
    (hu : u.1.card = B.min' hB_ne) (hxy_lt : x.1.card < y.1.card) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  have hmem (z : QuasiJohnsonVertex V B)
      (hz : z.1.card ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ)) :
      z.1.card = lo ∨ z.1.card = l₂ ∨ z.1.card = l₃ ∨ z.1.card = hi := by
    rw [hS] at hz; simpa [lo, hi] using hz
  have hv_m := hmem v (by simp); have hx_m := hmem x (by simp); have hy_m := hmem y (by simp)
  have hl₂_in : l₂ ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) := by rw [hS]; simp
  have hl₃_in : l₃ ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) := by rw [hS]; simp
  have hhi_in : hi ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) := by rw [hS]; simp [hi]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₂_in hl₃_in hhi_in
  rcases (by omega : (v.1.card = l₂ ∧ x.1.card = l₃ ∧ y.1.card = hi) ∨
      (v.1.card = l₃ ∧ x.1.card = l₂ ∧ y.1.card = hi) ∨
      (v.1.card = hi ∧ x.1.card = l₂ ∧ y.1.card = l₃)) with
    ⟨hv, hx, hy⟩ | ⟨hv, hx, hy⟩ | ⟨hv, hx, hy⟩
  · exact hasBoundaryP2C_of_threshold_split (by omega) hB_ne hB (k := l₂)
      (by omega) (by omega) hq.1 hq.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega)
  · have hl₂_B : l₂ ∈ B := hx ▸ x.2; have hl₃_B : l₃ ∈ B := hv ▸ v.2
    obtain ⟨a, ha, hax⟩ := exists_level_ne hn hl₂_B (hB l₂ hl₂_B).1 (hB l₂ hl₂_B).2 x
    obtain ⟨b, hb, hbv⟩ := exists_level_ne hn hl₃_B (hB l₃ hl₃_B).1 (hB l₃ hl₃_B).2 v
    exact bridge_ternary_split_walks hn hB_ne hB h12 (le_of_lt h23) h34
      (hu ▸ h12) (hy ▸ h34) ha hb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (hasP2C_mid_interval_two_two hn hB (hB l₂ hl₂_B).1 h23 ha hv hx hb hax hbv.symm)
  · have hl₂_B : l₂ ∈ B := hx ▸ x.2; have hl₃_B : l₃ ∈ B := hy ▸ y.2
    obtain ⟨a, ha, hax⟩ := exists_level_ne hn hl₂_B (hB l₂ hl₂_B).1 (hB l₂ hl₂_B).2 x
    obtain ⟨b, hb, hby⟩ := exists_level_ne hn hl₃_B (hB l₃ hl₃_B).1 (hB l₃ hl₃_B).2 y
    exact bridge_ternary_same_walk hn hB_ne hB h12 (le_of_lt h23) h34
      (hu ▸ h12) (hv ▸ h34) ha hb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (hasP2C_mid_interval_two_two hn hB (hB l₂ hl₂_B).1 h23 ha hb hx hy hax hby)

/-- Complete Case 4 theorem: when `B.min' < l₂ < l₃ < B.max'` and the four terminal cardinalities
occupy four distinct levels `{B.min', l₂, l₃, B.max'}`, `quasiJohnsonGraph V B` admits a
`HasBoundaryP2C` cover for `(u, v, x, y)`. -/
theorem hasBoundaryP2C_four_levels {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    {l₂ l₃ : ℕ} (h12 : B.min' hB_ne < l₂) (h23 : l₂ < l₃) (h34 : l₃ < B.max' hB_ne)
    (hS : ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) =
      {B.min' hB_ne, l₂, l₃, B.max' hB_ne}) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  have hu_lo_case {a b c d : QuasiJohnsonVertex V B}
      (hq' : IsDisjointTerminalQuadruple a b c d)
      (hS' : ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) = {lo, l₂, l₃, hi})
      (ha : a.1.card = lo) :
      HasBoundaryP2C hB_ne a b c d := by
    have hcard4 : ({lo, l₂, l₃, hi} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hcd_ne : c.1.card ≠ d.1.card := fun hcd ↦ by
      have heq_set : ({a.1.card, b.1.card, c.1.card, d.1.card} : Finset ℕ) =
          {a.1.card, b.1.card, c.1.card} := by ext z; simp [hcd]
      have hle3 : ({a.1.card, b.1.card, c.1.card} : Finset ℕ).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_of_eq (Finset.card_singleton _)))))
      rw [← heq_set, hS', hcard4] at hle3; omega
    rcases lt_or_gt_of_ne hcd_ne with hlt_cd | hgt_cd
    · exact hasBoundaryP2C_four_levels_ordered hn hB_ne hB hq' h12 h23 h34 hS' ha hlt_cd
    · exact (hasBoundaryP2C_four_levels_ordered hn hB_ne hB hq'.symm_right h12 h23 h34
        (by convert hS' using 1; ext; simp; tauto) ha hgt_cd).symm_right
  have hlo_in : lo ∈ ({u.1.card, v.1.card, x.1.card, y.1.card} : Finset ℕ) := by rw [hS]; simp [lo]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlo_in
  have hperm {a b c d : ℕ}
      (heq : ({a, b, c, d} : Finset ℕ) = {u.1.card, v.1.card, x.1.card, y.1.card}) :
      ({a, b, c, d} : Finset ℕ) = {lo, l₂, l₃, hi} := heq.trans hS
  rcases hlo_in with hu | hv | hx | hy
  · exact hu_lo_case hq hS hu.symm
  · exact (hu_lo_case hq.symm_left (hperm (by ext; simp; tauto)) hv.symm).symm_left
  · exact (hu_lo_case hq.swap (hperm (by ext; simp; tauto)) hx.symm).swap
  · exact (hu_lo_case hq.swap.symm_left (hperm (by ext; simp; tauto)) hy.symm).symm_left.swap

/-- Unified master local `P2C` theorem for multi-level intervals: whenever `4 ≤ Fintype.card V`,
`B ⊆ [1, Fintype.card V - 1]` has `B.min' < B.max'`, and a disjoint terminal quadruple
`(u, v, x, y)` attains minimum terminal cardinality `B.min'` and maximum terminal cardinality
`B.max'`, `quasiJohnsonGraph V B` admits a `HasBoundaryP2C` cover for `(u, v, x, y)`. -/
theorem hasBoundaryP2C_of_min_lt_max
    {V : Type*} [Fintype V] [DecidableEq V] {B : Finset ℕ}
    (hn : 4 ≤ Fintype.card V) (hB_ne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ Fintype.card V - 1)
    {u v x y : QuasiJohnsonVertex V B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hmin : min (min u.1.card v.1.card) (min x.1.card y.1.card) = B.min' hB_ne)
    (hmax : max (max u.1.card v.1.card) (max x.1.card y.1.card) = B.max' hB_ne)
    (hlt : B.min' hB_ne < B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y := by
  let lo := B.min' hB_ne; let hi := B.max' hB_ne
  let S : Finset ℕ := {u.1.card, v.1.card, x.1.card, y.1.card}
  have hlo_S : lo ∈ S := by simp only [S, Finset.mem_insert, Finset.mem_singleton, lo]; omega
  have hhi_S : hi ∈ S := by simp only [S, Finset.mem_insert, Finset.mem_singleton, hi]; omega
  have hsub_B : S ⊆ B := by
    intro c hc; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl; exacts [u.2, v.2, x.2, y.2]
  have hpair_sub : ({lo, hi} : Finset ℕ) ⊆ S := by
    intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hlo_S
    · exact Finset.mem_singleton.mp hc' ▸ hhi_S
  let R := S \ {lo, hi}
  have hR_add : R.card + 2 = S.card := by
    have h := Finset.card_sdiff_add_card_eq_card hpair_sub
    rwa [Finset.card_pair (ne_of_lt hlt)] at h
  have hS_le4 : S.card ≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_of_eq (Finset.card_singleton _)))))))
  have hR_bounds {c : ℕ} (hc : c ∈ R) : lo < c ∧ c < hi := by
    obtain ⟨hcS, hc_not⟩ := Finset.mem_sdiff.mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
    exact ⟨lt_of_le_of_ne (B.min'_le c (hsub_B hcS)) (Ne.symm hc_not.1),
      lt_of_le_of_ne (B.le_max' c (hsub_B hcS)) hc_not.2⟩
  have hS_union : S = R ∪ {lo, hi} := (Finset.sdiff_union_of_subset hpair_sub).symm
  rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2) with hR0 | hR1 | hR2
  · have hR_emp : R = ∅ := Finset.card_eq_zero.mp hR0
    exact hasBoundaryP2C_two_levels hn hB_ne hB hq hlt
      (by change S = _; rw [hS_union, hR_emp, Finset.empty_union])
  · obtain ⟨mid, hR_eq⟩ := Finset.card_eq_one.mp hR1
    obtain ⟨hlo_mid, hmid_hi⟩ := hR_bounds (hR_eq ▸ Finset.mem_singleton_self mid)
    exact hasBoundaryP2C_three_levels hn hB_ne hB hq hlo_mid hmid_hi (by
      change S = _; rw [hS_union, hR_eq]; ext c; simp only [Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; tauto)
  · obtain ⟨c, d, hcd, hR_eq⟩ := Finset.card_eq_two.mp hR2
    obtain ⟨hc1, hc2⟩ := hR_bounds (hR_eq ▸ Finset.mem_insert_self c {d})
    obtain ⟨hd1, hd2⟩ :=
      hR_bounds (hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    let l₂ := min c d; let l₃ := max c d
    have hS_eq : S = {lo, l₂, l₃, hi} := by
      rw [hS_union, hR_eq]; ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, l₂, l₃]
      rcases le_total c d with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; tauto
      · rw [min_eq_right hle, max_eq_left hle]; tauto
    exact hasBoundaryP2C_four_levels hn hB_ne hB hq (by dsimp only [l₂]; omega)
      (by dsimp only [l₂, l₃]; omega) (by dsimp only [l₃]; omega) hS_eq

/-- `Fin n` specialization of `hasBoundaryP2C_of_min_lt_max`. -/
theorem hasBoundaryP2C_fin_of_min_lt_max {n : ℕ} {B : Finset ℕ}
    (hn : 4 ≤ n) (hB_ne : B.Nonempty) (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ n - 1)
    {u v x y : QuasiJohnsonVertex (Fin n) B} (hq : IsDisjointTerminalQuadruple u v x y)
    (hmin : min (min u.1.card v.1.card) (min x.1.card y.1.card) = B.min' hB_ne)
    (hmax : max (max u.1.card v.1.card) (max x.1.card y.1.card) = B.max' hB_ne)
    (hlt : B.min' hB_ne < B.max' hB_ne) :
    HasBoundaryP2C hB_ne u v x y :=
  hasBoundaryP2C_of_min_lt_max ((Fintype.card_fin n).symm ▸ hn) hB_ne
    (fun b hb ↦ (Fintype.card_fin n).symm ▸ hB b hb) hq hmin hmax hlt

/-- Intended-domain non-vacuity witness exercising the 4-level local `P2C` construction on
`quasiJohnsonGraph (Fin 5) {1, 2, 3, 4}` (30 vertices across four consecutive subset-cardinality
levels). -/
theorem hasBoundaryP2C_fin_five_four_levels_witness :
    HasBoundaryP2C (V := Fin 5) (B := {1, 2, 3, 4}) (by decide)
      ⟨{0}, by decide⟩ ⟨{0, 1, 2}, by decide⟩
      ⟨{0, 1}, by decide⟩ ⟨{0, 1, 2, 3}, by decide⟩ :=
  hasBoundaryP2C_fin_of_min_lt_max (by decide) (by decide) (by decide)
    (by rw [isDisjointTerminalQuadruple_iff]; decide) (by decide) (by decide) (by decide)

end FourLevelsAndMaster

end Papers.arxiv_2507_15463
