module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.WindScaling
public import Mathlib.Tactic.Ring

/-!
# Orientation Reversal (`C⁻¹` and `D⁻¹`) and Negative-Wind Reduction (`Remark 1.4`)

This module formalizes orientation reversal for reflexive digraph cycles (`revStr`,
`revCycleIso`) and proves `remark_1_4_reverse_wind` (`main.tex:218, 339`): reversing the
orientation of `C` or `D` yields a digraph isomorphism `Hom_w(C, D) ≃g Hom_{-w}(C⁻¹, D)`
(resp. `Hom_{-w}(C, D⁻¹)`) that preserves cyclic components (`IsCyclicSubgraph`), strictly
inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Orientation Symbol Flip and Cycle Reversal `C⁻¹` -/

/-- Orientation reversal on edge symbols: swaps `.fwd` and `.bwd`, fixes `.sym`. -/
def OrientationSym.flip : OrientationSym → OrientationSym
  | .fwd => .bwd
  | .bwd => .fwd
  | .sym => .sym

@[simp] theorem OrientationSym.flip_flip (a : OrientationSym) : a.flip.flip = a := by
  cases a <;> rfl

@[simp] theorem OrientationSym.flip_eq_fwd (a : OrientationSym) :
    a.flip = .fwd ↔ a = .bwd := by
  cases a <;> decide

@[simp] theorem OrientationSym.flip_eq_bwd (a : OrientationSym) :
    a.flip = .bwd ↔ a = .fwd := by
  cases a <;> decide

@[simp] theorem OrientationSym.flip_eq_sym (a : OrientationSym) :
    a.flip = .sym ↔ a = .sym := by
  cases a <;> decide

theorem OrientationSym.flip_leStar_flip (a b : OrientationSym) :
    a.flip.leStar b.flip ↔ a.leStar b := by
  cases a <;> cases b <;> decide

/-- Reversed orientation string `s⁻¹` of `s : ZMod n → OrientationSym`. -/
def revStr {n : ℕ} (y : ZMod n → OrientationSym) : ZMod n → OrientationSym :=
  fun j ↦ (y (-1 - j)).flip

@[simp] theorem revStr_apply {n : ℕ} (y : ZMod n → OrientationSym) (j : ZMod n) :
    revStr y j = (y (-1 - j)).flip := rfl

@[simp] theorem revStr_revStr {n : ℕ} (y : ZMod n → OrientationSym) :
    revStr (revStr y) = y := by
  ext j
  simp only [revStr_apply, OrientationSym.flip_flip]
  rw [show -1 - (-1 - j) = j by ring]

theorem revStr_directed_iff {m : ℕ} (x : ZMod m → OrientationSym) :
    ((∀ i, revStr x i = .fwd) ∨ (∀ i, revStr x i = .bwd)) ↔
      ((∀ i, x i = .fwd) ∨ (∀ i, x i = .bwd)) := by
  have h1 : (∀ i, revStr x i = .fwd) ↔ (∀ j, x j = .bwd) := by
    constructor <;> intro h k
    · have := h (-1 - k)
      rw [revStr_apply, OrientationSym.flip_eq_fwd] at this
      rwa [show -1 - (-1 - k) = k by ring] at this
    · rw [revStr_apply, OrientationSym.flip_eq_fwd]
      exact h (-1 - k)
  have h2 : (∀ i, revStr x i = .bwd) ↔ (∀ j, x j = .fwd) := by
    constructor <;> intro h k
    · have := h (-1 - k)
      rw [revStr_apply, OrientationSym.flip_eq_bwd] at this
      rwa [show -1 - (-1 - k) = k by ring] at this
    · rw [revStr_apply, OrientationSym.flip_eq_bwd]
      exact h (-1 - k)
  rw [h1, h2, or_comm]

theorem revStr_strongNC_iff {n : ℕ} (y : ZMod n → OrientationSym) :
    (4 ≤ n ∨ (n = 3 ∧ ((∀ j, revStr y j = .fwd) ∨ (∀ j, revStr y j = .bwd)))) ↔
      (4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd)))) := by
  simp only [revStr_directed_iff]

/-- Digraph isomorphism `reflexiveCycle n y ≃g reflexiveCycle n (revStr y)` via `j ↦ -j`. -/
def revCycleIso {n : ℕ} (y : ZMod n → OrientationSym) :
    (reflexiveCycle n y).Iso (reflexiveCycle n (revStr y)) where
  toFun j := -j
  invFun j := -j
  left_inv j := neg_neg j
  right_inv j := neg_neg j
  map_rel_iff' {u v} := by
    change (reflexiveCycle n (revStr y)).Adj (-u) (-v) ↔ (reflexiveCycle n y).Adj u v
    simp only [reflexiveCycle_adj, revStr_apply]
    have hneg1 : ∀ a b : ZMod n, -b = -a + 1 ↔ a = b + 1 := by
      intro a b
      constructor <;> intro h
      · apply eq_of_sub_eq_zero
        calc a - (b + 1) = (-b) - (-a + 1) := by ring
          _ = 0 := sub_eq_zero.mpr h
      · apply eq_of_sub_eq_zero
        calc (-b) - (-a + 1) = a - (b + 1) := by ring
          _ = 0 := sub_eq_zero.mpr h
    have heq_neg : (-u = -v) ↔ (u = v) := neg_inj
    constructor
    · rintro (h0 | ⟨h1, hy1⟩ | ⟨h2, hy2⟩)
      · exact .inl (heq_neg.mp h0)
      · have huv := (hneg1 u v).mp h1
        have hind : -1 - (-u) = v := by rw [huv]; ring
        rw [hind, ne_eq, OrientationSym.flip_eq_bwd] at hy1
        exact .inr (.inr ⟨huv, hy1⟩)
      · have hvu := (hneg1 v u).mp h2
        have hind : -1 - (-v) = u := by rw [hvu]; ring
        rw [hind, ne_eq, OrientationSym.flip_eq_fwd] at hy2
        exact .inr (.inl ⟨hvu, hy2⟩)
    · rintro (h0 | ⟨h1, hy1⟩ | ⟨h2, hy2⟩)
      · exact .inl (heq_neg.mpr h0)
      · have hvu := (hneg1 v u).mpr h1
        have hind : -1 - (-v) = u := by rw [h1]; ring
        exact .inr (.inr ⟨hvu, by rw [hind, ne_eq, OrientationSym.flip_eq_fwd]; exact hy1⟩)
      · have huv := (hneg1 u v).mpr h2
        have hind : -1 - (-u) = v := by rw [h2]; ring
        exact .inr (.inl ⟨huv, by rw [hind, ne_eq, OrientationSym.flip_eq_bwd]; exact hy2⟩)

@[simp] theorem revCycleIso_apply {n : ℕ} (y : ZMod n → OrientationSym) (j : ZMod n) :
    revCycleIso y j = -j := rfl

/-! ### Domain Reversal `C⁻¹ → D` and Codomain Reversal `C → D⁻¹` -/

private lemma homIncrease_congr_fun {m n n' : ℕ} [NeZero m] [NeZero n]
    {x x' : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {y' : ZMod n' → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (ψ : (reflexiveCycle m x').Hom (reflexiveCycle n' y'))
    (hn : n = n')
    (h : ∀ i : ZMod m, (φ i).val = (ψ i).val) :
    homIncrease φ = homIncrease ψ := by
  subst hn
  have hfun : ∀ i : ZMod m, φ i = ψ i := fun i ↦ ZMod.val_injective n (h i)
  rw [homIncrease_def, homIncrease_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfun i, hfun (i + 1)]

/-- Pullback of `φ : C → D` to `revDomainHom φ : C⁻¹ → D` (`i ↦ φ (-i)`). -/
def revDomainHom {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n y) where
  toFun i := φ (-i)
  map_rel' {u v} huv := by
    have h' : (reflexiveCycle m (revStr x)).Adj (revCycleIso x (-u)) (revCycleIso x (-v)) := by
      simpa using huv
    exact φ.map_rel (((revCycleIso x).map_rel_iff).mp h')

@[simp] theorem revDomainHom_apply {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (i : ZMod m) : revDomainHom φ i = φ (-i) := rfl

/-- Pushforward of `φ : C → D` to `revCodomainHom φ : C → D⁻¹` (`i ↦ -(φ i)`). -/
def revCodomainHom {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    (reflexiveCycle m x).Hom (reflexiveCycle n (revStr y)) where
  toFun u := -(φ u)
  map_rel' huv := ((revCycleIso y).map_rel_iff).mpr (φ.map_rel huv)

@[simp] theorem revCodomainHom_apply {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (i : ZMod m) : revCodomainHom φ i = -(φ i) := rfl

private lemma cycleStepSign_swap_of_step {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    {a b : ZMod n} (h : (reflexiveCycle n y).Adj a b ∨ (reflexiveCycle n y).Adj b a) :
    cycleStepSign b a = - cycleStepSign a b := by
  rcases reflexiveCycle_step_cases y h with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hn, neg_zero]
  · rw [h1, cycleStepSign_pred hn, cycleStepSign_succ]
  · rw [h2, cycleStepSign_succ, cycleStepSign_pred hn]; norm_num

private lemma cycleStepSign_neg_both_of_step {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    {a b : ZMod n} (h : (reflexiveCycle n y).Adj a b ∨ (reflexiveCycle n y).Adj b a) :
    cycleStepSign (-a) (-b) = - cycleStepSign a b := by
  rcases reflexiveCycle_step_cases y h with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hn, cycleStepSign_self hn, neg_zero]
  · rw [h1, cycleStepSign_succ]
    have heq : -a = -(a + 1) + 1 := by ring
    conv_lhs => rw [heq]
    exact cycleStepSign_pred hn (-(a + 1))
  · rw [h2, cycleStepSign_pred hn]
    have heq : -b = -(b + 1) + 1 := by ring
    conv_lhs => rw [heq]
    rw [cycleStepSign_succ]; norm_num

theorem homIncrease_revDomainHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homIncrease (revDomainHom φ) = - homIncrease φ := by
  rw [homIncrease_def, homIncrease_def]
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun i ↦ -(i + 1)
      invFun := fun j ↦ -(j + 1)
      left_inv := fun i ↦ by ring
      right_inv := fun j ↦ by ring }
  have he : ∀ i : ZMod m, e i + 1 = -i := fun i ↦ by simp [e]
  calc ∑ i : ZMod m, cycleStepSign (revDomainHom φ i) (revDomainHom φ (i + 1))
      = ∑ i : ZMod m, cycleStepSign (φ (e i + 1)) (φ (e i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [revDomainHom_apply]
          rw [he i]; rfl
    _ = ∑ i : ZMod m, (- cycleStepSign (φ (e i)) (φ (e i + 1))) := by
          refine Finset.sum_congr rfl fun i _ ↦ cycleStepSign_swap_of_step hn y ?_
          exact (reflexiveCycle_adj_succ_or_pred m x (e i)).elim (fun h ↦ .inl (φ.map_rel h))
            (fun h ↦ .inr (φ.map_rel h))
    _ = ∑ j : ZMod m, (- cycleStepSign (φ j) (φ (j + 1))) :=
          e.sum_comp (fun j ↦ - cycleStepSign (φ j) (φ (j + 1)))
    _ = - ∑ j : ZMod m, cycleStepSign (φ j) (φ (j + 1)) := by
          rw [Finset.sum_neg_distrib]

theorem homWind_revDomainHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homWind (revDomainHom φ) = - homWind φ := by
  have h1 := homIncrease_eq_homWind_mul hn (revDomainHom φ)
  have h2 := homIncrease_eq_homWind_mul hn φ
  rw [homIncrease_revDomainHom hn φ, h2] at h1
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  nlinarith

theorem homIncrease_revCodomainHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homIncrease (revCodomainHom φ) = - homIncrease φ := by
  rw [homIncrease_def, homIncrease_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [revCodomainHom_apply]
  exact cycleStepSign_neg_both_of_step hn y
    ((reflexiveCycle_adj_succ_or_pred m x i).elim (fun h ↦ .inl (φ.map_rel h))
      (fun h ↦ .inr (φ.map_rel h)))

theorem homWind_revCodomainHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homWind (revCodomainHom φ) = - homWind φ := by
  have h1 := homIncrease_eq_homWind_mul hn (revCodomainHom φ)
  have h2 := homIncrease_eq_homWind_mul hn φ
  rw [homIncrease_revCodomainHom hn φ, h2] at h1
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  nlinarith

/-- Pullback along domain orientation reversal `i ↦ -i` from `C⁻¹ → D` to `C → D`. -/
def revDomainBackHom {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    (ψ : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n y)) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) where
  toFun i := ψ (-i)
  map_rel' huv := ψ.map_rel (((revCycleIso x).map_rel_iff).mpr huv)

@[simp] theorem revDomainBackHom_apply {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    (ψ : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n y)) (i : ZMod m) :
    revDomainBackHom ψ i = ψ (-i) := rfl

/-- Pullback along codomain orientation reversal `j ↦ -j` from `C → D⁻¹` to `C → D`. -/
def revCodomainBackHom {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    (ψ : (reflexiveCycle m x).Hom (reflexiveCycle n (revStr y))) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) where
  toFun u := -(ψ u)
  map_rel' huv := ((revCycleIso y).map_rel_iff (a := -(ψ _)) (b := -(ψ _))).mp (by
    simpa using ψ.map_rel huv)

@[simp] theorem revCodomainBackHom_apply {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    (ψ : (reflexiveCycle m x).Hom (reflexiveCycle n (revStr y))) (u : ZMod m) :
    revCodomainBackHom ψ u = -(ψ u) := rfl

private lemma homWindSubgraph_adj_iff {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℤ}
    {φ₁ φ₂ : {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w}} :
    (homWindSubgraph x y w).Adj φ₁ φ₂ ↔
      ∀ ⦃u v : ZMod m⦄, (reflexiveCycle m x).Adj u v →
        (reflexiveCycle n y).Adj (φ₁.1 u) (φ₂.1 v) :=
  Digraph.induce_adj.trans (homGraph_adj _ _ φ₁.1 φ₂.1)

/-- Digraph isomorphism `Hom_w(C, D) ≃g Hom_{-w}(C⁻¹, D)`. -/
def revDomainWindIso {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w : ℤ) :
    (homWindSubgraph x y w).Iso (homWindSubgraph (revStr x) y (-w)) where
  toFun φ := ⟨revDomainHom φ.1, by rw [homWind_revDomainHom hn, φ.2]⟩
  invFun ψ :=
    ⟨revDomainBackHom ψ.1, by
      have hinc : homIncrease (revDomainBackHom ψ.1) = homIncrease (revDomainHom ψ.1) :=
        homIncrease_congr_fun (revDomainBackHom ψ.1) (revDomainHom ψ.1) rfl (fun _ ↦ rfl)
      rw [homWind_def, hinc, ← homWind_def, homWind_revDomainHom hn ψ.1, ψ.2, neg_neg]⟩
  left_inv φ := Subtype.ext (RelHom.ext fun i ↦ by simp [revDomainBackHom, revDomainHom_apply])
  right_inv ψ := Subtype.ext (RelHom.ext fun i ↦ by simp [revDomainBackHom, revDomainHom_apply])
  map_rel_iff' {φ₁ φ₂} := by
    rw [homWindSubgraph_adj_iff, homWindSubgraph_adj_iff]
    constructor
    · intro hadj u v huv
      have h' : (reflexiveCycle m (revStr x)).Adj (-u) (-v) :=
        ((revCycleIso x).map_rel_iff).mpr huv
      simpa [revDomainHom_apply] using hadj h'
    · intro hadj u v huv
      have h' : (reflexiveCycle m x).Adj (-u) (-v) :=
        ((revCycleIso x).map_rel_iff).mp (by simpa using huv)
      exact hadj h'

/-- Digraph isomorphism `Hom_w(C, D) ≃g Hom_{-w}(C, D⁻¹)`. -/
def revCodomainWindIso {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w : ℤ) :
    (homWindSubgraph x y w).Iso (homWindSubgraph x (revStr y) (-w)) where
  toFun φ := ⟨revCodomainHom φ.1, by rw [homWind_revCodomainHom hn, φ.2]⟩
  invFun ψ :=
    ⟨revCodomainBackHom ψ.1, by
      have hinc : homIncrease (revCodomainBackHom ψ.1) = homIncrease (revCodomainHom ψ.1) :=
        homIncrease_congr_fun (revCodomainBackHom ψ.1) (revCodomainHom ψ.1) rfl (fun _ ↦ rfl)
      rw [homWind_def, hinc, ← homWind_def, homWind_revCodomainHom hn ψ.1, ψ.2, neg_neg]⟩
  left_inv φ := Subtype.ext (RelHom.ext fun i ↦ by simp [revCodomainBackHom, revCodomainHom_apply])
  right_inv ψ := Subtype.ext (RelHom.ext fun i ↦ by simp [revCodomainBackHom, revCodomainHom_apply])
  map_rel_iff' {φ₁ φ₂} := by
    rw [homWindSubgraph_adj_iff, homWindSubgraph_adj_iff]
    constructor
    · intro hadj u v huv
      exact ((revCycleIso y).map_rel_iff).mp (hadj huv)
    · intro hadj u v huv
      exact ((revCycleIso y).map_rel_iff).mpr (hadj huv)

theorem isUpEdge_revDomainHom_iff {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    IsUpEdge (revDomainHom φ) (revDomainHom ψ) ↔ IsUpEdge φ ψ := by
  have hne : revDomainHom φ ≠ revDomainHom ψ ↔ φ ≠ ψ := by
    constructor <;> intro h heq
    · apply h; rw [heq]
    · apply h; ext i; have := congrArg (fun f ↦ f (-i)) heq; simpa using this
  have hadj : (homGraph (reflexiveCycle m (revStr x)) (reflexiveCycle n y)).Adj
      (revDomainHom φ) (revDomainHom ψ) ↔
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ ψ := by
    constructor <;> intro h u v huv
    · simpa using h (((revCycleIso x).map_rel_iff).mpr huv)
    · exact h (((revCycleIso x).map_rel_iff).mp (by simpa using huv))
  have hadj_sym : (homGraph (reflexiveCycle m (revStr x)) (reflexiveCycle n y)).Adj
      (revDomainHom ψ) (revDomainHom φ) ↔
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj ψ φ := by
    constructor <;> intro h u v huv
    · simpa using h (((revCycleIso x).map_rel_iff).mpr huv)
    · exact h (((revCycleIso x).map_rel_iff).mp (by simpa using huv))
  have hinc : (∀ u : ZMod m, revDomainHom ψ u = revDomainHom φ u ∨
      revDomainHom ψ u = revDomainHom φ u + 1) ↔
      (∀ u : ZMod m, ψ u = φ u ∨ ψ u = φ u + 1) := by
    constructor <;> intro h u
    · simpa using h (-u)
    · exact h (-u)
  exact ⟨fun ⟨⟨hn, ha⟩, hs⟩ ↦ ⟨⟨hne.mp hn, ha.elim (fun h ↦ .inl (hadj.mp h))
        (fun h ↦ .inr (hadj_sym.mp h))⟩, hinc.mp hs⟩,
    fun ⟨⟨hn, ha⟩, hs⟩ ↦ ⟨⟨hne.mpr hn, ha.elim (fun h ↦ .inl (hadj.mpr h))
        (fun h ↦ .inr (hadj_sym.mpr h))⟩, hinc.mpr hs⟩⟩

theorem isUpEdge_revCodomainHom_iff {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    IsUpEdge (revCodomainHom ψ) (revCodomainHom φ) ↔ IsUpEdge φ ψ := by
  have hne : revCodomainHom ψ ≠ revCodomainHom φ ↔ φ ≠ ψ := by
    constructor <;> intro h heq
    · apply h; rw [heq]
    · apply h; ext i; have := congrArg (fun f ↦ -(f i)) heq; simpa using this.symm
  have hadj1 : (homGraph (reflexiveCycle m x) (reflexiveCycle n (revStr y))).Adj
      (revCodomainHom ψ) (revCodomainHom φ) ↔
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj ψ φ := by
    constructor <;> intro h u v huv
    · exact ((revCycleIso y).map_rel_iff).mp (h huv)
    · exact ((revCycleIso y).map_rel_iff).mpr (h huv)
  have hadj2 : (homGraph (reflexiveCycle m x) (reflexiveCycle n (revStr y))).Adj
      (revCodomainHom φ) (revCodomainHom ψ) ↔
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ ψ := by
    constructor <;> intro h u v huv
    · exact ((revCycleIso y).map_rel_iff).mp (h huv)
    · exact ((revCycleIso y).map_rel_iff).mpr (h huv)
  have hstep : ∀ u : ZMod m,
      (-(φ u) = -(ψ u) ∨ -(φ u) = -(ψ u) + 1) ↔ (ψ u = φ u ∨ ψ u = φ u + 1) := by
    intro u
    have h1 : -(φ u) = -(ψ u) ↔ ψ u = φ u := by
      constructor <;> intro h
      · exact (neg_inj.mp h).symm
      · rw [h]
    have h2 : -(φ u) = -(ψ u) + 1 ↔ ψ u = φ u + 1 := by
      constructor <;> intro h
      · apply eq_of_sub_eq_zero
        calc ψ u - (φ u + 1) = (-(φ u)) - (-(ψ u) + 1) := by ring
          _ = 0 := sub_eq_zero.mpr h
      · apply eq_of_sub_eq_zero
        calc (-(φ u)) - (-(ψ u) + 1) = ψ u - (φ u + 1) := by ring
          _ = 0 := sub_eq_zero.mpr h
    rw [h1, h2]
  constructor
  · rintro ⟨⟨hn, ha⟩, hs⟩
    refine ⟨⟨hne.mp hn, ?_⟩, fun u ↦ (hstep u).mp (hs u)⟩
    rcases ha with h | h
    · exact .inr (hadj1.mp h)
    · exact .inl (hadj2.mp h)
  · rintro ⟨⟨hn, ha⟩, hs⟩
    refine ⟨⟨hne.mpr hn, ?_⟩, fun u ↦ (hstep u).mpr (hs u)⟩
    rcases ha with h | h
    · exact .inr (hadj2.mpr h)
    · exact .inl (hadj1.mpr h)

private lemma transGen_map {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → R' (f a) (f b)) {a b : α} (h : Relation.TransGen R a b) :
    Relation.TransGen R' (f a) (f b) := by
  induction h with
  | single hab => exact .single (hf _ _ hab)
  | tail _ hbc ih => exact .tail ih (hf _ _ hbc)

private lemma transGen_flip_map {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → R' (f b) (f a)) {a b : α} (h : Relation.TransGen R a b) :
    Relation.TransGen R' (f b) (f a) := by
  induction h with
  | single hab => exact .single (hf _ _ hab)
  | tail _ hbc ih => exact .head (hf _ _ hbc) ih

theorem homWind_revDomainBackHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (ψ : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n y)) :
    homWind (revDomainBackHom ψ) = - homWind ψ := by
  have hinc : homIncrease (revDomainBackHom ψ) = homIncrease (revDomainHom ψ) :=
    homIncrease_congr_fun (revDomainBackHom ψ) (revDomainHom ψ) rfl (fun _ ↦ rfl)
  rw [homWind_def, hinc, ← homWind_def, homWind_revDomainHom hn ψ]

theorem homWind_revCodomainBackHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (ψ : (reflexiveCycle m x).Hom (reflexiveCycle n (revStr y))) :
    homWind (revCodomainBackHom ψ) = - homWind ψ := by
  have hinc : homIncrease (revCodomainBackHom ψ) = homIncrease (revCodomainHom ψ) :=
    homIncrease_congr_fun (revCodomainBackHom ψ) (revCodomainHom ψ) rfl (fun _ ↦ rfl)
  rw [homWind_def, hinc, ← homWind_def, homWind_revCodomainHom hn ψ]

theorem isUpEdge_revDomainBackHom {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    {φ ψ : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n y)}
    (hup : IsUpEdge φ ψ) : IsUpEdge (revDomainBackHom φ) (revDomainBackHom ψ) := by
  refine ⟨⟨fun h ↦ hup.1.1 (RelHom.ext fun i ↦ by
      have hi := congrArg (fun f ↦ f (-i)) h
      simpa [revDomainBackHom_apply] using hi), ?_⟩,
    fun u ↦ by simpa [revDomainBackHom_apply] using hup.2 (-u)⟩
  rcases hup.1.2 with h | h
  · exact .inl fun {u v} (huv : (reflexiveCycle m x).Adj u v) ↦ by
      simpa [revDomainBackHom_apply] using h (((revCycleIso x).map_rel_iff (a := u) (b :=
        v)).mpr huv)
  · exact .inr fun {u v} (huv : (reflexiveCycle m x).Adj u v) ↦ by
      simpa [revDomainBackHom_apply] using h (((revCycleIso x).map_rel_iff (a := u) (b :=
        v)).mpr huv)

theorem isUpEdge_revCodomainBackHom {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n (revStr y))}
    (hup : IsUpEdge φ ψ) : IsUpEdge (revCodomainBackHom ψ) (revCodomainBackHom φ) := by
  have hne : revCodomainBackHom ψ ≠ revCodomainBackHom φ := by
    intro h; apply hup.1.1; ext i
    have hi := congrArg (fun f ↦ -(f i)) h
    simpa [revCodomainBackHom_apply] using hi.symm
  refine ⟨⟨hne, ?_⟩, fun u ↦ ?_⟩
  · rcases hup.1.2 with h | h
    · exact .inr fun {u v} (huv : (reflexiveCycle m x).Adj u v) ↦
        ((revCycleIso y).map_rel_iff (a := -(φ u)) (b := -(ψ v))).mp (by simpa using h huv)
    · exact .inl fun {u v} (huv : (reflexiveCycle m x).Adj u v) ↦
        ((revCycleIso y).map_rel_iff (a := -(ψ u)) (b := -(φ v))).mp (by simpa using h huv)
  · rcases hup.2 u with h | h
    · left; change -(φ u) = -(ψ u); rw [h]
    · right; change -(φ u) = -(ψ u) + 1; rw [h]; ring

/-- **Remark 1.4 (`main.tex:218, 339`)**: Reversing the orientation of `C` (`revStr x`) or of `D`
(`revStr y`) multiplies `homWind` by `-1`, induces a digraph isomorphism `Hom_w(C, D) ≃g
Hom_{-w}(C⁻¹, D)` (resp. `Hom_{-w}(C, D⁻¹)`), and preserves cyclic components
(`IsCyclicSubgraph`). -/
theorem remark_1_4_reverse_wind {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w : ℤ) :
    (∀ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      homWind (revDomainHom φ) = - homWind φ ∧ homWind (revCodomainHom φ) = - homWind φ) ∧
    Nonempty ((homWindSubgraph x y w).Iso (homWindSubgraph (revStr x) y (-w))) ∧
    Nonempty ((homWindSubgraph x y w).Iso (homWindSubgraph x (revStr y) (-w))) ∧
    (IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} ↔
      IsCyclicSubgraph
        {ψ : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n y) | homWind ψ = -w}) ∧
    (IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} ↔
      IsCyclicSubgraph
        {ψ : (reflexiveCycle m x).Hom (reflexiveCycle n (revStr y)) | homWind ψ = -w}) := by
  refine ⟨fun φ ↦ ⟨homWind_revDomainHom hn φ, homWind_revCodomainHom hn φ⟩,
    ⟨revDomainWindIso hn x y w⟩, ⟨revCodomainWindIso hn x y w⟩, ?_, ?_⟩
  · constructor
    · intro hcyc φ' hφ' ψ' hψ'
      let φ := revDomainBackHom φ'
      let ψ := revDomainBackHom ψ'
      have hφ'w : homWind φ' = -w := hφ'
      have hψ'w : homWind ψ' = -w := hψ'
      have hφ : homWind φ = w := by rw [homWind_revDomainBackHom hn, hφ'w, neg_neg]
      have hψ : homWind ψ = w := by rw [homWind_revDomainBackHom hn, hψ'w, neg_neg]
      have hφ_eq : revDomainHom φ = φ' := RelHom.ext fun i ↦ by simp [φ]
      have hψ_eq : revDomainHom ψ = ψ' := RelHom.ext fun i ↦ by simp [ψ]
      rw [← hφ_eq, ← hψ_eq]
      exact transGen_map revDomainHom (fun a b hab ↦
        ⟨show homWind (revDomainHom a) = -w by rw [homWind_revDomainHom hn, hab.1],
         show homWind (revDomainHom b) = -w by rw [homWind_revDomainHom hn, hab.2.1],
         (isUpEdge_revDomainHom_iff a b).mpr hab.2.2⟩) (hcyc φ hφ ψ hψ)
    · intro hcyc φ hφ ψ hψ
      have hφw : homWind φ = w := hφ
      have hψw : homWind ψ = w := hψ
      have hφ_eq : revDomainBackHom (revDomainHom φ) = φ := RelHom.ext fun i ↦ by simp
      have hψ_eq : revDomainBackHom (revDomainHom ψ) = ψ := RelHom.ext fun i ↦ by simp
      rw [← hφ_eq, ← hψ_eq]
      exact transGen_map revDomainBackHom (fun a b hab ↦
        ⟨show homWind (revDomainBackHom a) = w by rw [homWind_revDomainBackHom hn, hab.1, neg_neg],
         show homWind (revDomainBackHom b) =
           w by rw [homWind_revDomainBackHom hn, hab.2.1, neg_neg],
         isUpEdge_revDomainBackHom hab.2.2⟩)
        (hcyc (revDomainHom φ) (show homWind (revDomainHom φ) = -w by
            rw [homWind_revDomainHom hn, hφw])
          (revDomainHom ψ) (show homWind (revDomainHom ψ) = -w by
            rw [homWind_revDomainHom hn, hψw]))
  · constructor
    · intro hcyc φ' hφ' ψ' hψ'
      let φ := revCodomainBackHom φ'
      let ψ := revCodomainBackHom ψ'
      have hφ'w : homWind φ' = -w := hφ'
      have hψ'w : homWind ψ' = -w := hψ'
      have hφ : homWind φ = w := by rw [homWind_revCodomainBackHom hn, hφ'w, neg_neg]
      have hψ : homWind ψ = w := by rw [homWind_revCodomainBackHom hn, hψ'w, neg_neg]
      have hφ_eq : revCodomainHom φ = φ' := RelHom.ext fun i ↦ by simp [φ]
      have hψ_eq : revCodomainHom ψ = ψ' := RelHom.ext fun i ↦ by simp [ψ]
      rw [← hφ_eq, ← hψ_eq]
      exact transGen_flip_map revCodomainHom (fun a b hab ↦
        ⟨show homWind (revCodomainHom b) = -w by rw [homWind_revCodomainHom hn, hab.2.1],
         show homWind (revCodomainHom a) = -w by rw [homWind_revCodomainHom hn, hab.1],
         (isUpEdge_revCodomainHom_iff a b).mpr hab.2.2⟩) (hcyc ψ hψ φ hφ)
    · intro hcyc φ hφ ψ hψ
      have hφw : homWind φ = w := hφ
      have hψw : homWind ψ = w := hψ
      have hφ_eq : revCodomainBackHom (revCodomainHom φ) = φ := RelHom.ext fun i ↦ by simp
      have hψ_eq : revCodomainBackHom (revCodomainHom ψ) = ψ := RelHom.ext fun i ↦ by simp
      rw [← hφ_eq, ← hψ_eq]
      exact transGen_flip_map revCodomainBackHom (fun a b hab ↦
        ⟨show homWind (revCodomainBackHom b) = w by
            rw [homWind_revCodomainBackHom hn, hab.2.1, neg_neg],
         show homWind (revCodomainBackHom a) = w by
            rw [homWind_revCodomainBackHom hn, hab.1, neg_neg],
         isUpEdge_revCodomainBackHom hab.2.2⟩)
        (hcyc (revCodomainHom ψ) (show homWind (revCodomainHom ψ) = -w by
            rw [homWind_revCodomainHom hn, hψw])
          (revCodomainHom φ) (show homWind (revCodomainHom φ) = -w by
            rw [homWind_revCodomainHom hn, hφw]))

end Papers.arxiv_2501_01599
