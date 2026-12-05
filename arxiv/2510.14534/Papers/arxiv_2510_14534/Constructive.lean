module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "A Non-Constructive Proof of
   Cantor's Theorem", arXiv:2510.14534, https://arxiv.org/abs/2510.14534. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Preorder.Chain

/-!
# Constructive Diagonal Arguments and the Boolos / Karimi-Salehi Construction

Formalizes the constructive anti-diagonal constructions and the non-injectivity argument discussed
in Saeed Salehi's "A Non-Constructive Proof of Cantor's Theorem" (`arXiv:2510.14534`), prior to
introducing Salehi's partition-based non-constructive proof.

## Main declarations

* `cantorDiagSet`, `cantorDiagSet_notMem_range`, `not_surjective_of_cantorDiagSet`: Cantor's
  anti-diagonal set $\{a \in A \mid a \notin f(a)\}$ and non-surjectivity of
  $f : A \to \mathscr{P}(A)$.
* `quineRel`, `HasQuineCycle`, `quineDiagSet`, `hasQuineCycle_iff_tuple`,
  `quineDiagSet_zero_eq_cantorDiagSet`, `quineDiagSet_eq_of_pos`, `quineDiagSet_notMem_range`,
  `not_surjective_of_quineDiagSet`: Quine's $n$-step cyclic anti-diagonal set
  $\{a \in A \mid \neg \exists x_1,\dots,x_n,\, a \mathcal{R} x_1 \mathcal{R}
  \cdots \mathcal{R} x_n \mathcal{R} a\}$.
* `HasRajaChain`, `rajaDiagSet`, `rajaDiagSet_notMem_range`, `not_surjective_of_rajaDiagSet`:
  Raja's infinite-chain anti-diagonal set $\{a \in A \mid \neg \exists (x_i)_{i \ge 1},\,
  a \mathcal{R} x_1 \mathcal{R} x_2 \mathcal{R} \cdots\}$.
* `boolos_karimi_salehi_counterexample`, `boolos_counterexample`,
  `not_injective_of_boolos_karimi_salehi`, `not_surjective_of_not_injective_powerset`,
  `cantor_via_boolos_karimi_salehi`: the constructive Boolos / Karimi-Salehi construction
  producing subsets $B \subsetneq C$ with $h(B) = h(C) \in C \setminus B$ for any
  $h : \mathscr{P}(A) \to A$, together with the Choice-dependent bridge from non-injectivity
  $\mathscr{P}(A) \to A$ to non-surjectivity $A \to \mathscr{P}(A)$.

## Source correspondence

* `Non-Constr--Cantor-arxiv.tex`:
  - Lines 85-87: `cantorDiagSet`, `cantorDiagSet_notMem_range`, `not_surjective_of_cantorDiagSet`.
  - Lines 88-91: `quineRel`, `HasQuineCycle`, `quineDiagSet`, `hasQuineCycle_iff_tuple`,
    `quineDiagSet_zero_eq_cantorDiagSet`, `quineDiagSet_eq_of_pos`, `quineDiagSet_notMem_range`,
    `not_surjective_of_quineDiagSet`.
  - Lines 91-93: `HasRajaChain`, `rajaDiagSet`, `rajaDiagSet_notMem_range`,
    `not_surjective_of_rajaDiagSet`.
  - Lines 94-96: `boolos_karimi_salehi_counterexample`, `boolos_counterexample`,
    `not_injective_of_boolos_karimi_salehi`, `not_surjective_of_not_injective_powerset`,
    `cantor_via_boolos_karimi_salehi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_14534

universe u

section CantorDiag

variable {α : Type u}

/-- Cantor's anti-diagonal subset $\{a \in \alpha \mid a \notin f(a)\}$ associated to
`f : α → Set α`. -/
def cantorDiagSet (f : α → Set α) : Set α :=
  {a | a ∉ f a}

/-- Definitional unfolding of `cantorDiagSet`. -/
theorem cantorDiagSet_def (f : α → Set α) : cantorDiagSet f = {a | a ∉ f a} :=
  (rfl)

/-- Membership characterization for `cantorDiagSet`. -/
@[simp, grind =]
theorem mem_cantorDiagSet_iff (f : α → Set α) (a : α) :
    a ∈ cantorDiagSet f ↔ a ∉ f a :=
  (Iff.rfl)

/-- Cantor's anti-diagonal set does not belong to the range of `f : α → Set α`. -/
theorem cantorDiagSet_notMem_range (f : α → Set α) : cantorDiagSet f ∉ Set.range f := by
  rintro ⟨a, ha⟩
  have hiff : a ∈ cantorDiagSet f ↔ a ∉ cantorDiagSet f := by
    conv_lhs => rw [mem_cantorDiagSet_iff, ha]
  exact iff_not_self hiff

/-- No function `f : α → Set α` is surjective, proved via `cantorDiagSet`. -/
theorem not_surjective_of_cantorDiagSet (f : α → Set α) : ¬ Function.Surjective f :=
  fun hsurj ↦ cantorDiagSet_notMem_range f (hsurj (cantorDiagSet f))

end CantorDiag

section QuineDiag

variable {α : Type u}

/-- The membership relation $x \mathcal{R}_f y \iff y \in f(x)$ induced by `f : α → Set α`. -/
def quineRel (f : α → Set α) (x y : α) : Prop :=
  y ∈ f x

/-- Definitional unfolding of `quineRel`. -/
theorem quineRel_def (f : α → Set α) (x y : α) : quineRel f x y = (y ∈ f x) :=
  (rfl)

/-- Logical equivalence unfolding `quineRel`. -/
@[simp, grind =]
theorem quineRel_iff (f : α → Set α) (x y : α) : quineRel f x y ↔ y ∈ f x :=
  (Iff.rfl)

/-- Existence of a closed `(n + 1)`-cycle $a \mathcal{R}_f x_1 \mathcal{R}_f \cdots
\mathcal{R}_f x_n \mathcal{R}_f a$ starting at `a`. -/
def HasQuineCycle (f : α → Set α) (n : ℕ) (a : α) : Prop :=
  ∃ p : Fin (n + 1) → α, p 0 = a ∧ ∀ i : Fin (n + 1), quineRel f (p i) (p (i + 1))

/-- Definitional unfolding of `HasQuineCycle`. -/
theorem hasQuineCycle_def (f : α → Set α) (n : ℕ) (a : α) :
    HasQuineCycle f n a =
      ∃ p : Fin (n + 1) → α, p 0 = a ∧ ∀ i : Fin (n + 1), quineRel f (p i) (p (i + 1)) :=
  (rfl)

/-- Logical equivalence unfolding `HasQuineCycle`. -/
@[grind =]
theorem hasQuineCycle_iff (f : α → Set α) (n : ℕ) (a : α) :
    HasQuineCycle f n a ↔
      ∃ p : Fin (n + 1) → α, p 0 = a ∧ ∀ i : Fin (n + 1), quineRel f (p i) (p (i + 1)) :=
  (Iff.rfl)

/-- When `n = 0`, `HasQuineCycle f 0 a` reduces to `a ∈ f a`. -/
@[simp]
theorem hasQuineCycle_zero_iff (f : α → Set α) (a : α) :
    HasQuineCycle f 0 a ↔ a ∈ f a := by
  constructor
  · rintro ⟨p, hp0, hrel⟩
    have h0 := hrel 0
    rwa [show (0 : Fin 1) + 1 = 0 from rfl, hp0, quineRel_iff] at h0
  · intro ha
    refine ⟨fun _ ↦ a, rfl, fun _ ↦ ?_⟩
    exact (quineRel_iff f a a).mpr ha

/-- For `n > 0`, `HasQuineCycle f n a` is equivalent to the existence of an `n`-tuple
`x : Fin n → α` forming the chain $a \mathcal{R}_f x_1 \mathcal{R}_f \cdots \mathcal{R}_f x_n
\mathcal{R}_f a$. -/
theorem hasQuineCycle_iff_tuple (f : α → Set α) {n : ℕ} (hn : 0 < n) (a : α) :
    HasQuineCycle f n a ↔
      ∃ x : Fin n → α,
        quineRel f a (x ⟨0, hn⟩) ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n), quineRel f (x i) (x ⟨i.1 + 1, hi⟩)) ∧
        quineRel f (x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) a := by
  constructor
  · rintro ⟨p, hp0, hrel⟩
    refine ⟨fun i ↦ p ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩, ?_, ?_, ?_⟩
    · have h0 := hrel 0
      have h01 : (0 : Fin (n + 1)) + 1 = ⟨1, Nat.succ_lt_succ hn⟩ := by
        ext
        simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)]
      simpa [hp0, h01] using h0
    · intro i hi
      have hstep := hrel ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩
      have hlt : i.1 + 1 + 1 < n + 1 := Nat.add_lt_add_right hi 1
      have hsucc : (⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ : Fin (n + 1)) + 1 =
          ⟨i.1 + 1 + 1, hlt⟩ := by
        ext
        rw [Fin.val_add]
        have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)
        rw [h1, Nat.mod_eq_of_lt hlt]
      simpa [hsucc] using hstep
    · have hlast := hrel ⟨n, Nat.lt_succ_self n⟩
      have hwrap : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) + 1 = 0 := by
        ext
        rw [Fin.val_add]
        simp
      have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
      simpa [hwrap, hp0, hn_eq] using hlast
  · rintro ⟨x, hx0, hxstep, hxlast⟩
    let p : Fin (n + 1) → α := Fin.cases a x
    refine ⟨p, by simp [p], fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero =>
      have h01 : (0 : Fin (n + 1)) + 1 = Fin.succ ⟨0, hn⟩ := by
        ext
        rw [Fin.val_add]
        simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)]
      simpa [p, h01] using hx0
    | succ j =>
      by_cases hj : j.1 + 1 < n
      · have hlt : j.1 + 1 + 1 < n + 1 := Nat.add_lt_add_right hj 1
        have hsucc : j.succ + 1 = Fin.succ ⟨j.1 + 1, hj⟩ := by
          ext
          rw [Fin.val_add]
          simp [Nat.mod_eq_of_lt hlt]
        simpa [p, hsucc] using hxstep j hj
      · have hj_val : j.1 + 1 = n := by
          have hlt := j.isLt
          omega
        have hj_eq : j = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
          ext
          exact Nat.eq_sub_of_add_eq hj_val
        have hwrap : j.succ + 1 = 0 := by
          ext
          rw [Fin.val_add]
          simp [hj_val]
        rw [hwrap]
        simpa [p, hj_eq] using hxlast

/-- Quine's `n`-cycle anti-diagonal set
$\mathcal{D}_n(f) = \{a \in \alpha \mid \neg \mathrm{HasQuineCycle}\, f\, n\, a\}$. -/
def quineDiagSet (f : α → Set α) (n : ℕ) : Set α :=
  {a | ¬ HasQuineCycle f n a}

/-- Definitional unfolding of `quineDiagSet`. -/
theorem quineDiagSet_def (f : α → Set α) (n : ℕ) :
    quineDiagSet f n = {a | ¬ HasQuineCycle f n a} :=
  (rfl)

/-- Membership characterization for `quineDiagSet`. -/
@[simp, grind =]
theorem mem_quineDiagSet_iff (f : α → Set α) (n : ℕ) (a : α) :
    a ∈ quineDiagSet f n ↔ ¬ HasQuineCycle f n a :=
  (Iff.rfl)

/-- For `n = 0`, Quine's anti-diagonal set coincides with Cantor's anti-diagonal set. -/
theorem quineDiagSet_zero_eq_cantorDiagSet (f : α → Set α) :
    quineDiagSet f 0 = cantorDiagSet f := by
  ext a
  simp

/-- For `n > 0`, Quine's anti-diagonal set `quineDiagSet f n` equals the set of elements `a`
admitting no `n`-tuple $x_1, \dots, x_n$ with $a \mathcal{R}_f x_1 \mathcal{R}_f \cdots
\mathcal{R}_f x_n \mathcal{R}_f a$. -/
theorem quineDiagSet_eq_of_pos (f : α → Set α) {n : ℕ} (hn : 0 < n) :
    quineDiagSet f n =
      {a | ¬ ∃ x : Fin n → α,
        quineRel f a (x ⟨0, hn⟩) ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n), quineRel f (x i) (x ⟨i.1 + 1, hi⟩)) ∧
        quineRel f (x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) a} := by
  ext a
  simp [hasQuineCycle_iff_tuple f hn a]

/-- Quine's `n`-cycle anti-diagonal set is not in the range of `f : α → Set α`
(in particular for every positive `n`). -/
theorem quineDiagSet_notMem_range (f : α → Set α) (n : ℕ) :
    quineDiagSet f n ∉ Set.range f := by
  rintro ⟨a₀, ha₀⟩
  by_cases ha : a₀ ∈ quineDiagSet f n
  · have ha_rel : quineRel f a₀ a₀ := by
      rw [quineRel_iff, ha₀]
      exact ha
    have hcyc : HasQuineCycle f n a₀ := ⟨fun _ ↦ a₀, rfl, fun _ ↦ ha_rel⟩
    exact (mem_quineDiagSet_iff f n a₀).mp ha hcyc
  · have hcyc : HasQuineCycle f n a₀ := not_not.mp ((mem_quineDiagSet_iff f n a₀).not.mp ha)
    rcases hcyc with ⟨p, hp0, hrel⟩
    let a₁ := p (0 + 1)
    have ha₁_mem : a₁ ∈ quineDiagSet f n := by
      rw [← ha₀, ← quineRel_iff, ← hp0]
      exact hrel 0
    have hcyc₁ : HasQuineCycle f n a₁ := by
      refine ⟨fun j ↦ p (j + 1), ?_, fun j ↦ ?_⟩
      · simp [a₁]
      · have hshift : j + 1 + 1 = (j + 1) + 1 := rfl
        have hassoc : (j + (1 : Fin (n + 1))) + 1 = j + 1 + 1 := rfl
        simpa [hshift, hassoc] using hrel (j + 1)
    exact (mem_quineDiagSet_iff f n a₁).mp ha₁_mem hcyc₁

/-- Non-surjectivity of `f : α → Set α` derived from Quine's anti-diagonal set `quineDiagSet`
(for any `n : ℕ`, in particular `n > 0`). -/
theorem not_surjective_of_quineDiagSet (f : α → Set α) (n : ℕ) :
    ¬ Function.Surjective f :=
  fun hsurj ↦ quineDiagSet_notMem_range f n (hsurj (quineDiagSet f n))

end QuineDiag

section RajaDiag

variable {α : Type u}

/-- Existence of an infinite $\mathcal{R}_f$-chain $a \mathcal{R}_f x_0 \mathcal{R}_f x_1
\mathcal{R}_f \cdots$ starting at `a`. -/
def HasRajaChain (f : α → Set α) (a : α) : Prop :=
  ∃ x : ℕ → α, quineRel f a (x 0) ∧ ∀ k : ℕ, quineRel f (x k) (x (k + 1))

/-- Definitional unfolding of `HasRajaChain`. -/
theorem hasRajaChain_def (f : α → Set α) (a : α) :
    HasRajaChain f a =
      ∃ x : ℕ → α, quineRel f a (x 0) ∧ ∀ k : ℕ, quineRel f (x k) (x (k + 1)) :=
  (rfl)

/-- Logical equivalence unfolding `HasRajaChain`. -/
@[grind =]
theorem hasRajaChain_iff (f : α → Set α) (a : α) :
    HasRajaChain f a ↔
      ∃ x : ℕ → α, quineRel f a (x 0) ∧ ∀ k : ℕ, quineRel f (x k) (x (k + 1)) :=
  (Iff.rfl)

/-- Raja's infinite-chain anti-diagonal set
$\mathcal{D}_\infty(f) = \{a \in \alpha \mid \neg \mathrm{HasRajaChain}\, f\, a\}$. -/
def rajaDiagSet (f : α → Set α) : Set α :=
  {a | ¬ HasRajaChain f a}

/-- Definitional unfolding of `rajaDiagSet`. -/
theorem rajaDiagSet_def (f : α → Set α) : rajaDiagSet f = {a | ¬ HasRajaChain f a} :=
  (rfl)

/-- Membership characterization for `rajaDiagSet`. -/
@[simp, grind =]
theorem mem_rajaDiagSet_iff (f : α → Set α) (a : α) :
    a ∈ rajaDiagSet f ↔ ¬ HasRajaChain f a :=
  (Iff.rfl)

/-- Raja's infinite-chain anti-diagonal set does not belong to the range of `f : α → Set α`. -/
theorem rajaDiagSet_notMem_range (f : α → Set α) : rajaDiagSet f ∉ Set.range f := by
  rintro ⟨a₀, ha₀⟩
  by_cases ha : a₀ ∈ rajaDiagSet f
  · have ha_rel : quineRel f a₀ a₀ := by
      rw [quineRel_iff, ha₀]
      exact ha
    have hchain : HasRajaChain f a₀ := ⟨fun _ ↦ a₀, ha_rel, fun _ ↦ ha_rel⟩
    exact (mem_rajaDiagSet_iff f a₀).mp ha hchain
  · have hchain : HasRajaChain f a₀ := not_not.mp ((mem_rajaDiagSet_iff f a₀).not.mp ha)
    rcases hchain with ⟨x, hx0, hxstep⟩
    have hx0_mem : x 0 ∈ rajaDiagSet f := by
      rw [← ha₀, ← quineRel_iff]
      exact hx0
    have hchain₀ : HasRajaChain f (x 0) := ⟨fun k ↦ x (k + 1), hxstep 0, fun k ↦ hxstep (k + 1)⟩
    exact (mem_rajaDiagSet_iff f (x 0)).mp hx0_mem hchain₀

/-- Non-surjectivity of `f : α → Set α` derived from Raja's anti-diagonal set `rajaDiagSet`. -/
theorem not_surjective_of_rajaDiagSet (f : α → Set α) : ¬ Function.Surjective f :=
  fun hsurj ↦ rajaDiagSet_notMem_range f (hsurj (rajaDiagSet f))

end RajaDiag

section BoolosKarimiSalehi

variable {α : Type u}

/-- Inductive Zermelo/Bourbaki-Witt chain generated from `∅` by `s ↦ insert (h s) s` when
`h s ∉ s` and unions of `⊆`-chains. -/
private inductive Tower (h : Set α → α) : Set α → Prop
  | succ {s : Set α} : Tower h s → h s ∉ s → Tower h (insert (h s) s)
  | chain_sUnion {S : Set (Set α)} :
      (∀ s ∈ S, Tower h s) → IsChain (· ⊆ ·) S → Tower h (⋃₀ S)

private theorem tower_succ_or_subset_aux (h : Set α → α) {s : Set α}
    (hclosed : ∀ t, Tower h t → t ⊂ s → insert (h t) t ⊆ s) :
    ∀ t, Tower h t → t ⊆ s ∨ insert (h s) s ⊆ t := by
  intro t ht
  induction ht with
  | @succ u hu hnu ih =>
    rcases ih with hus | hsu
    · by_cases heq : u = s
      · right
        rw [heq]
      · left
        exact hclosed u hu (Set.ssubset_iff_subset_ne.mpr ⟨hus, heq⟩)
    · right
      exact hsu.trans (Set.subset_insert (h u) u)
  | @chain_sUnion T _ _ ih =>
    by_cases hall : ∀ u ∈ T, u ⊆ s
    · left
      exact Set.sUnion_subset hall
    · push Not at hall
      rcases hall with ⟨u, huT, hnu⟩
      right
      have hsu : insert (h s) s ⊆ u := (ih u huT).resolve_left hnu
      exact hsu.trans (Set.subset_sUnion_of_mem huT)

private theorem tower_isGood (h : Set α → α) {s : Set α} (hs : Tower h s) :
    (∀ t, Tower h t → t ⊆ s ∨ s ⊆ t) ∧
    (∀ t, Tower h t → t ⊂ s → insert (h t) t ⊆ s) := by
  induction hs with
  | @succ s hs hns ih =>
    have hsplit := tower_succ_or_subset_aux h ih.2
    refine ⟨fun t ht ↦ ?_, fun t ht htsub ↦ ?_⟩
    · rcases hsplit t ht with hts | hst
      · exact Or.inl (hts.trans (Set.subset_insert (h s) s))
      · exact Or.inr hst
    · rcases hsplit t ht with hts | hst
      · by_cases heq : t = s
        · rw [heq]
        · exact (ih.2 t ht (Set.ssubset_iff_subset_ne.mpr ⟨hts, heq⟩)).trans
            (Set.subset_insert (h s) s)
      · exact False.elim (htsub.not_subset hst)
  | @chain_sUnion S _ hch ih =>
    have hcomp : ∀ t, Tower h t → t ⊆ ⋃₀ S ∨ ⋃₀ S ⊆ t := by
      intro t ht
      by_cases hall : ∀ u ∈ S, u ⊆ t
      · exact Or.inr (Set.sUnion_subset hall)
      · push Not at hall
        rcases hall with ⟨u, huS, hnu⟩
        left
        exact ((ih u huS).1 t ht).resolve_right hnu |>.trans (Set.subset_sUnion_of_mem huS)
    refine ⟨hcomp, fun t ht htsub ↦ ?_⟩
    have hnotsub : ¬ ⋃₀ S ⊆ t := htsub.not_subset
    have hex : ∃ u ∈ S, ¬ u ⊆ t := by
      by_contra hcon
      push Not at hcon
      exact hnotsub (Set.sUnion_subset hcon)
    rcases hex with ⟨u, huS, hnu⟩
    have htu : t ⊆ u := ((ih u huS).1 t ht).resolve_right hnu
    by_cases heq : t = u
    · subst heq
      have hnu_union : ¬ ⋃₀ S ⊆ t := htsub.not_subset
      have hex' : ∃ u' ∈ S, ¬ u' ⊆ t := by
        by_contra hcon
        push Not at hcon
        exact hnu_union (Set.sUnion_subset hcon)
      rcases hex' with ⟨u', hu'S, hnu'⟩
      have hne' : t ≠ u' := fun h ↦ hnu' (h ▸ Set.Subset.rfl)
      have htu' : t ⊆ u' := (hch huS hu'S hne').resolve_right hnu'
      exact ((ih u' hu'S).2 t ht (Set.ssubset_iff_subset_ne.mpr ⟨htu', hne'⟩)).trans
        (Set.subset_sUnion_of_mem hu'S)
    · exact ((ih u huS).2 t ht (Set.ssubset_iff_subset_ne.mpr ⟨htu, heq⟩)).trans
        (Set.subset_sUnion_of_mem huS)

private theorem tower_notMem_of_ssubset (h : Set α → α) {s t : Set α}
    (hs : Tower h s) (ht : Tower h t) (hts : t ⊂ s) : h t ∉ t := by
  induction hs generalizing t with
  | @succ u hu hnu ih =>
    have hsplit := tower_succ_or_subset_aux h (tower_isGood h hu).2 t ht
    rcases hsplit with htu | hut
    · by_cases heq : t = u
      · rwa [heq]
      · exact ih ht (Set.ssubset_iff_subset_ne.mpr ⟨htu, heq⟩)
    · exact False.elim (hts.not_subset hut)
  | @chain_sUnion S hS hch ih =>
    have hnotsub : ¬ ⋃₀ S ⊆ t := hts.not_subset
    have hex : ∃ u ∈ S, ¬ u ⊆ t := by
      by_contra hcon
      push Not at hcon
      exact hnotsub (Set.sUnion_subset hcon)
    rcases hex with ⟨u, huS, hnu⟩
    have htu : t ⊆ u := ((tower_isGood h (hS u huS)).1 t ht).resolve_right hnu
    by_cases heq : t = u
    · subst heq
      have hnu_union : ¬ ⋃₀ S ⊆ t := hts.not_subset
      have hex' : ∃ u' ∈ S, ¬ u' ⊆ t := by
        by_contra hcon
        push Not at hcon
        exact hnu_union (Set.sUnion_subset hcon)
      rcases hex' with ⟨u', hu'S, hnu'⟩
      have hne' : t ≠ u' := fun h ↦ hnu' (h ▸ Set.Subset.rfl)
      have htu' : t ⊆ u' := (hch huS hu'S hne').resolve_right hnu'
      exact ih u' hu'S ht (Set.ssubset_iff_subset_ne.mpr ⟨htu', hne'⟩)
    · exact ih u huS ht (Set.ssubset_iff_subset_ne.mpr ⟨htu, heq⟩)

private theorem tower_chain (h : Set α → α) : IsChain (· ⊆ ·) {s | Tower h s} := by
  intro s hs t ht _
  exact ((tower_isGood h hs).1 t ht).symm

/-- Constructive Boolos / Karimi-Salehi theorem: for every map `h : Set α → α`, there exist
subsets `B ⊂ C` with `h B = h C` and `h B ∈ C \ B`. -/
theorem boolos_karimi_salehi_counterexample (h : Set α → α) :
    ∃ B C : Set α, B ⊂ C ∧ h B = h C ∧ h B ∈ C \ B := by
  let U : Set α := ⋃₀ {s | Tower h s}
  have hU : Tower h U := Tower.chain_sUnion (fun _ hs ↦ hs) (tower_chain h)
  have hU_mem : h U ∈ U := by
    by_contra hnot
    have hU' : Tower h (insert (h U) U) := Tower.succ hU hnot
    have hsub : insert (h U) U ⊆ U := Set.subset_sUnion_of_mem hU'
    exact hnot (hsub (Set.mem_insert (h U) U))
  let S₀ : Set (Set α) := {s | Tower h s ∧ h U ∉ s}
  have hS₀_chain : IsChain (· ⊆ ·) S₀ :=
    (tower_chain h).mono (fun _ hs ↦ hs.1)
  let B : Set α := ⋃₀ S₀
  have hB : Tower h B := Tower.chain_sUnion (fun _ hs ↦ hs.1) hS₀_chain
  have hU_notMem_B : h U ∉ B := by
    rintro ⟨s, hs, hmem⟩
    exact hs.2 hmem
  have hBU_sub : B ⊆ U := Set.sUnion_subset (fun _ hs ↦ Set.subset_sUnion_of_mem hs.1)
  have hBU : B ⊂ U := ⟨hBU_sub, fun hsub ↦ hU_notMem_B (hsub hU_mem)⟩
  have hB_notMem : h B ∉ B := tower_notMem_of_ssubset h hU hB hBU
  have hB_succ : Tower h (insert (h B) B) := Tower.succ hB hB_notMem
  have hU_mem_succ : h U ∈ insert (h B) B := by
    by_contra hnot
    have hsub : insert (h B) B ⊆ B := Set.subset_sUnion_of_mem ⟨hB_succ, hnot⟩
    exact hB_notMem (hsub (Set.mem_insert (h B) B))
  have heq : h B = h U := by
    rcases (Set.mem_insert_iff).mp hU_mem_succ with h_eq | h_in
    · exact h_eq.symm
    · exact False.elim (hU_notMem_B h_in)
  refine ⟨B, U, hBU, heq, ?_⟩
  rw [heq]
  exact ⟨hU_mem, hU_notMem_B⟩

/-- Boolos's counterexample form: for every map `h : Set α → α`, there exist distinct subsets
`B ≠ C` with `h B = h C`. -/
theorem boolos_counterexample (h : Set α → α) :
    ∃ B C : Set α, B ≠ C ∧ h B = h C := by
  obtain ⟨B, C, hBC, heq, -⟩ := boolos_karimi_salehi_counterexample h
  exact ⟨B, C, hBC.ne, heq⟩

/-- There is no injection `h : Set α → α`, deduced constructively from
`boolos_karimi_salehi_counterexample`. -/
theorem not_injective_of_boolos_karimi_salehi (h : Set α → α) : ¬ Function.Injective h := by
  intro hinj
  rcases boolos_karimi_salehi_counterexample h with ⟨B, C, hBC, heq, -⟩
  exact hBC.ne (hinj heq)

/-- Assuming the Axiom of Choice (to choose a right inverse `Function.surjInv` of a surjection),
the nonexistence of injections `Set α → α` implies the nonexistence of surjections
`α → Set α`. -/
theorem not_surjective_of_not_injective_powerset
    (h_no_inj : ∀ h : Set α → α, ¬ Function.Injective h)
    (f : α → Set α) : ¬ Function.Surjective f := by
  intro hsurj
  let g : Set α → α := Function.surjInv hsurj
  have hg_inj : Function.Injective g := by
    intro s t hst
    have hright := Function.rightInverse_surjInv hsurj
    calc
      s = f (g s) := (hright s).symm
      _ = f (g t) := congrArg f hst
      _ = t := hright t
  exact h_no_inj g hg_inj

/-- Non-surjectivity of `f : α → Set α` combining the Boolos / Karimi-Salehi construction with
the Axiom of Choice right-inverse bridge. -/
theorem cantor_via_boolos_karimi_salehi (f : α → Set α) : ¬ Function.Surjective f :=
  not_surjective_of_not_injective_powerset not_injective_of_boolos_karimi_salehi f

end BoolosKarimiSalehi

section Examples

/-- Concrete non-vacuity check on `ℕ`: for `f n = {k | k < n}`, none of
`cantorDiagSet f`, `quineDiagSet f 2`, or `rajaDiagSet f` is in `Set.range f`. -/
theorem diag_constructions_nat_witness :
    let f : ℕ → Set ℕ := fun n ↦ {k | k < n}
    cantorDiagSet f ∉ Set.range f ∧
    quineDiagSet f 2 ∉ Set.range f ∧
    rajaDiagSet f ∉ Set.range f :=
  ⟨cantorDiagSet_notMem_range _, quineDiagSet_notMem_range _ 2, rajaDiagSet_notMem_range _⟩

/-- Concrete non-vacuity check for `boolos_karimi_salehi_counterexample` on `ℕ`:
for a non-constant indicator map `h : Set ℕ → ℕ`, a pair `B ⊂ C` with `h B = h C ∈ C \ B`
exists. -/
theorem boolos_nat_witness :
    ∃ (h : Set ℕ → ℕ) (B C : Set ℕ),
      (∀ s, (0 ∈ s → h s = 1) ∧ (0 ∉ s → h s = 0)) ∧
      B ⊂ C ∧ h B = h C ∧ h B ∈ C \ B := by
  classical
  let h : Set ℕ → ℕ := fun s ↦ if 0 ∈ s then 1 else 0
  obtain ⟨B, C, hBC, heq, hmem⟩ := boolos_karimi_salehi_counterexample h
  exact ⟨h, B, C, fun s ↦ ⟨fun hs ↦ by simp [h, hs], fun hs ↦ by simp [h, hs]⟩, hBC, heq, hmem⟩

end Examples

end Papers.arxiv_2510_14534
