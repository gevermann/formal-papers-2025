module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "Cuntz algebra automorphisms:
   transpositions", arXiv:2507.18358, https://arxiv.org/abs/2507.18358. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Prod

import Mathlib.GroupTheory.Perm.Support

/-!
# Basic Word-Permutation Infrastructure for Cuntz Algebra Automorphisms

This module provides the foundational finite-word permutation machinery used in formalizing
Junyao Pan, "Cuntz algebra automorphisms: transpositions" (`arXiv:2507.18358`), formalized in
standard Lean axioms.

## Main declarations

- `wordSplitEquiv`: equivalence `(Fin (t + r) → α) ≃ (Fin t → α) × (Fin r → α)`.
- `castPerm`: transport of `Equiv.Perm (Fin m → α)` along `m = n`.
- `wordTensor`: tensor product `u ⊗ v` of permutations on `Fin t → α` and `Fin r → α`.
- `wordTensor_swap_one_finOne`, `wordTensor_swap_one_finTwo`: explicit disjoint transposition
  product expansions for `u ⊗ 1` and `u ⊗ 1 ⊗ 1`.
- `blockPerm`, `blockPermHom`: embedding of `Equiv.Perm (Fin t → α)` on a contiguous slice
  `[m, m + t)` of `Fin N → α`.
- `psi`: the Brenti–Conti–Nenashev sequence $\Psi_k(u)$ on words of length `t + k`.
- `IsStablePerm`, `IsStablePermOfRankLE`, `IsStablePermOfRank`, `InTensorRightOne`:
  stability and rank predicates for word permutations.

## Source correspondence

- `Trans6.tex` Section 1 (lines 145–157): tensor product `u ⊗ v`, sequence $\Psi_k(u)$,
  stability, and rank.
- `Trans6.tex` Section 2, Lemma `pan2-11` (lines 195–203): explicit transposition product
  formulas `wordTensor_swap_one_finOne` and `wordTensor_swap_one_finTwo`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_18358

open scoped Function

section WordSplit

variable (t r : ℕ) (α : Type*)

/-- Equivalence splitting a word of length `t + r` into its length-`t` prefix and
length-`r` suffix, with inverse `Fin.append`. -/
def wordSplitEquiv : (Fin (t + r) → α) ≃ (Fin t → α) × (Fin r → α) where
  toFun w := (fun i ↦ w (Fin.castAdd r i), fun j ↦ w (Fin.natAdd t j))
  invFun p := Fin.append p.1 p.2
  left_inv _ := by exact Fin.append_castAdd_natAdd
  right_inv p := by
    exact Prod.ext
      (funext fun i ↦ Fin.append_left p.1 p.2 i)
      (funext fun j ↦ Fin.append_right p.1 p.2 j)

variable {t r α}

@[simp, grind =]
theorem wordSplitEquiv_apply (w : Fin (t + r) → α) :
    wordSplitEquiv t r α w = (fun i ↦ w (Fin.castAdd r i), fun j ↦ w (Fin.natAdd t j)) :=
  rfl

@[simp, grind =]
theorem wordSplitEquiv_symm_apply (p : (Fin t → α) × (Fin r → α)) :
    (wordSplitEquiv t r α).symm p = Fin.append p.1 p.2 :=
  rfl

@[grind =]
theorem wordSplitEquiv_symm_append (a : Fin t → α) (b : Fin r → α) :
    wordSplitEquiv t r α (Fin.append a b) = (a, b) :=
  (wordSplitEquiv t r α).apply_symm_apply (a, b)

end WordSplit

section CastPerm

variable {m n k : ℕ} {α : Type*}

/-- Transport of permutations on `Fin m → α` along an equality `m = n`. -/
def castPerm (h : m = n) : Equiv.Perm (Fin m → α) ≃* Equiv.Perm (Fin n → α) :=
  Equiv.permCongrHom (Equiv.piCongrLeft (fun _ ↦ α) (finCongr h))

theorem castPerm_apply (h : m = n) (u : Equiv.Perm (Fin m → α)) (w : Fin n → α) :
    castPerm h u w = u (w ∘ Fin.cast h) ∘ Fin.cast h.symm := by
  subst h
  rfl

@[simp]
theorem castPerm_rfl (u : Equiv.Perm (Fin m → α)) : castPerm (rfl : m = m) u = u := by
  ext w i
  simp [castPerm_apply]

theorem castPerm_trans (h₁ : m = n) (h₂ : n = k) (u : Equiv.Perm (Fin m → α)) :
    castPerm (h₁.trans h₂) u = castPerm h₂ (castPerm h₁ u) := by
  subst h₁ h₂
  rfl

@[simp]
theorem castPerm_symm (h : m = n) :
    (castPerm (α := α) h).symm = castPerm h.symm := by
  subst h
  ext u w i
  simp [castPerm]

theorem castPerm_proof_irrel (h₁ h₂ : m = n) (u : Equiv.Perm (Fin m → α)) :
    castPerm h₁ u = castPerm h₂ u :=
  rfl

end CastPerm

section WordTensor

variable {t r s : ℕ} {α : Type*}

/-- Tensor product `u ⊗ v` of permutations `u` on `Fin t → α` and `v` on `Fin r → α`,
acting componentwise on concatenated words `Fin.append a b`. -/
def wordTensor (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α)) :
    Equiv.Perm (Fin (t + r) → α) :=
  (wordSplitEquiv t r α).symm.permCongr (Equiv.prodCongr u v)

theorem wordTensor_def (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α)) :
    wordTensor u v = (wordSplitEquiv t r α).symm.permCongr (Equiv.prodCongr u v) :=
  rfl

@[simp, grind =]
theorem wordTensor_apply_append (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α))
    (a : Fin t → α) (b : Fin r → α) :
    wordTensor u v (Fin.append a b) = Fin.append (u a) (v b) := by
  simp [wordTensor, Equiv.permCongr_apply]

theorem wordTensor_apply_castAdd (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α))
    (w : Fin (t + r) → α) (i : Fin t) :
    wordTensor u v w (Fin.castAdd r i) = u (fun i' ↦ w (Fin.castAdd r i')) i := by
  simp [wordTensor, Equiv.permCongr_apply]

theorem wordTensor_apply_natAdd (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α))
    (w : Fin (t + r) → α) (j : Fin r) :
    wordTensor u v w (Fin.natAdd t j) = v (fun j' ↦ w (Fin.natAdd t j')) j := by
  simp [wordTensor, Equiv.permCongr_apply]

@[simp, grind =]
theorem wordTensor_one_one :
    wordTensor (1 : Equiv.Perm (Fin t → α)) (1 : Equiv.Perm (Fin r → α)) = 1 := by
  ext w i
  rw [← Fin.append_castAdd_natAdd (f := w), wordTensor_apply_append]
  simp

theorem wordTensor_mul (u₁ u₂ : Equiv.Perm (Fin t → α))
    (v₁ v₂ : Equiv.Perm (Fin r → α)) :
    wordTensor (u₁ * u₂) (v₁ * v₂) = wordTensor u₁ v₁ * wordTensor u₂ v₂ := by
  ext w i
  rw [Equiv.Perm.mul_apply, ← Fin.append_castAdd_natAdd (f := w)]
  simp [Equiv.Perm.mul_apply]

theorem wordTensor_inv (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α)) :
    (wordTensor u v)⁻¹ = wordTensor u⁻¹ v⁻¹ := by
  apply inv_eq_iff_mul_eq_one.mpr
  rw [← wordTensor_mul, mul_inv_cancel, mul_inv_cancel, wordTensor_one_one]

theorem wordTensor_assoc (u : Equiv.Perm (Fin t → α)) (v : Equiv.Perm (Fin r → α))
    (w : Equiv.Perm (Fin s → α)) :
    wordTensor (wordTensor u v) w =
      castPerm (Nat.add_assoc t r s).symm (wordTensor u (wordTensor v w)) := by
  ext x i
  rw [castPerm_apply]
  dsimp only [Function.comp_apply]
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left a =>
      have hcast : Fin.cast (Nat.add_assoc t r s) (Fin.castAdd s (Fin.castAdd r a)) =
          Fin.castAdd (r + s) a := Fin.ext (by simp)
      rw [wordTensor_apply_castAdd, wordTensor_apply_castAdd, hcast, wordTensor_apply_castAdd]
      exact congrArg (fun f ↦ u f a) (funext fun a' ↦ congrArg x (Fin.ext (by simp)))
    | right b =>
      have hcast : Fin.cast (Nat.add_assoc t r s) (Fin.castAdd s (Fin.natAdd t b)) =
          Fin.natAdd t (Fin.castAdd s b) := Fin.ext (by simp)
      rw [wordTensor_apply_castAdd, wordTensor_apply_natAdd, hcast, wordTensor_apply_natAdd,
        wordTensor_apply_castAdd]
      exact congrArg (fun f ↦ v f b) (funext fun b' ↦ congrArg x (Fin.ext (by simp)))
  | right c =>
    have hcast : Fin.cast (Nat.add_assoc t r s) (Fin.natAdd (t + r) c) =
        Fin.natAdd t (Fin.natAdd r c) := Fin.ext (by simp [Nat.add_assoc])
    rw [wordTensor_apply_natAdd, hcast, wordTensor_apply_natAdd, wordTensor_apply_natAdd]
    exact congrArg (fun f ↦ w f c) (funext fun c' ↦ congrArg x (Fin.ext (by simp [Nat.add_assoc])))

end WordTensor

section SwapTensor

private lemma fin_append_inj_left {t r : ℕ} {α : Type*}
    {a₁ a₂ : Fin t → α} {b₁ b₂ : Fin r → α}
    (h : Fin.append a₁ b₁ = Fin.append a₂ b₂) : a₁ = a₂ := by
  ext i
  have := congrFun h (Fin.castAdd r i)
  simpa using this

private lemma fin_append_inj_right {t r : ℕ} {α : Type*}
    {a₁ a₂ : Fin t → α} {b₁ b₂ : Fin r → α}
    (h : Fin.append a₁ b₁ = Fin.append a₂ b₂) : b₁ = b₂ := by
  ext j
  have := congrFun h (Fin.natAdd t j)
  simpa using this

private lemma pairwise_commute_swap_append {t r : ℕ} {α : Type*} [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) (s : Set (Fin r → α)) :
    s.Pairwise (Commute on fun x : Fin r → α ↦
      Equiv.swap (Fin.append a x) (Fin.append b x)) := by
  intro x _ y _ hxy
  refine Equiv.Perm.Disjoint.commute ?_
  rw [Equiv.Perm.disjoint_iff_eq_or_eq]
  intro w
  by_cases h1 : w = Fin.append a x
  · subst h1; right
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hxy (fin_append_inj_right h)) (fun h ↦ hab (fin_append_inj_left h))
  · by_cases h2 : w = Fin.append b x
    · subst h2; right
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hab.symm (fin_append_inj_left h)) (fun h ↦ hxy (fin_append_inj_right h))
    · left; exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma noncommProd_swap_append_apply {t r : ℕ} {α : Type*} [DecidableEq α]
    {a b : Fin t → α} (s : Finset (Fin r → α))
    (hs : (s : Set (Fin r → α)).Pairwise (Commute on fun x : Fin r → α ↦
      Equiv.swap (Fin.append a x) (Fin.append b x)))
    (c : Fin t → α) (x₀ : Fin r → α) :
    (s.noncommProd (fun x ↦ Equiv.swap (Fin.append a x) (Fin.append b x)) hs)
        (Fin.append c x₀) =
      if x₀ ∈ s then Fin.append (Equiv.swap a b c) x₀ else Fin.append c x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hs' := hs.mono (Finset.coe_subset.mpr (Finset.subset_insert y s))
    rw [Finset.noncommProd_insert_of_notMem s y _ hs hy, Equiv.Perm.mul_apply, ih hs']
    by_cases hyx : y = x₀
    · subst hyx
      simp only [Finset.mem_insert, true_or, ↓reduceIte, hy]
      by_cases hca : c = a
      · subst hca; simp
      · by_cases hcb : c = b
        · subst hcb; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
          exact Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hca (fin_append_inj_left h)) (fun h ↦ hcb (fin_append_inj_left h))
    · by_cases hxs : x₀ ∈ s
      · have hxins : x₀ ∈ insert y s := Finset.mem_insert_of_mem hxs
        simp only [hxs, hxins, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hyx (fin_append_inj_right h).symm)
          (fun h ↦ hyx (fin_append_inj_right h).symm)
      · have hxins : x₀ ∉ insert y s := by
          rw [Finset.mem_insert]; push Not; exact ⟨Ne.symm hyx, hxs⟩
        simp only [hxs, hxins, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hyx (fin_append_inj_right h).symm)
          (fun h ↦ hyx (fin_append_inj_right h).symm)

private lemma noncommProd_map_equiv {ι κ M : Type*} [Monoid M]
    (e : ι ≃ κ) (s : Finset ι) (f : κ → M)
    (hs : (s : Set ι).Pairwise (Commute on (f ∘ e)))
    (hs' : ((s.map e.toEmbedding : Finset κ) : Set κ).Pairwise (Commute on f)) :
    s.noncommProd (f ∘ e) hs = (s.map e.toEmbedding).noncommProd f hs' := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.noncommProd_empty, Finset.map_empty]
  | cons x s hx ih =>
    have hs₁ : (s : Set ι).Pairwise (Commute on (f ∘ e)) :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_cons hx))
    have hnot : e x ∉ s.map e.toEmbedding := by simp [hx]
    have hs₂ : ((s.map e.toEmbedding : Finset κ) : Set κ).Pairwise (Commute on f) :=
      hs'.mono (Finset.coe_subset.mpr (by
        rw [Finset.map_cons]
        exact Finset.subset_cons hnot))
    rw [Finset.noncommProd_cons, ih hs₁ hs₂]
    symm
    refine (Finset.noncommProd_congr (Finset.map_cons e.toEmbedding x s hx)
      (fun _ _ ↦ rfl) _).trans ?_
    exact Finset.noncommProd_cons (s.map e.toEmbedding) (e x) f hnot _

/-- Tensoring the inverse of a transposition `Equiv.swap a b` on the right with the identity
permutation on `Fin r → α` equals tensoring `Equiv.swap a b` with the identity. -/
theorem wordTensor_swap_inv_one {t r : ℕ} {α : Type*} [DecidableEq α]
    (a b : Fin t → α) :
    wordTensor (Equiv.swap a b)⁻¹ (1 : Equiv.Perm (Fin r → α)) =
      wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin r → α)) := by
  rw [Equiv.swap_inv]

/-- When `a ≠ b`, the transpositions `Equiv.swap (Fin.append a x) (Fin.append b x)` indexed by
suffixes `x : Fin r → α` commute pairwise. -/
theorem wordTensor_swap_one_commute {t r : ℕ} {α : Type*} [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    (Set.univ : Set (Fin r → α)).Pairwise (Commute on fun x : Fin r → α ↦
      Equiv.swap (Fin.append a x) (Fin.append b x)) :=
  pairwise_commute_swap_append hab Set.univ

/-- When `a ≠ b`, `wordTensor (Equiv.swap a b) 1` decomposes as the product over `x : Fin r → α`
of the pairwise commuting transpositions `Equiv.swap (Fin.append a x) (Fin.append b x)`. -/
theorem wordTensor_swap_one {t r : ℕ} {α : Type*} [DecidableEq α]
    [Fintype (Fin r → α)] {a b : Fin t → α} (hab : a ≠ b) :
    wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin r → α)) =
      Finset.univ.noncommProd
        (fun x : Fin r → α ↦ Equiv.swap (Fin.append a x) (Fin.append b x))
        ((wordTensor_swap_one_commute hab).mono (Set.subset_univ _)) := by
  ext w i
  rw [← Fin.append_castAdd_natAdd (f := w), wordTensor_apply_append,
    noncommProd_swap_append_apply Finset.univ _ _ _]
  simp

/-- When `a ≠ b`, the transpositions `Equiv.swap (Fin.append a ![x]) (Fin.append b ![x])`
indexed by `x : α` commute pairwise. -/
theorem wordTensor_swap_one_finOne_commute {t : ℕ} {α : Type*} [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    (Set.univ : Set α).Pairwise (Commute on fun x : α ↦
      Equiv.swap (Fin.append a ![x]) (Fin.append b ![x])) := by
  intro x _ y _ hxy
  apply wordTensor_swap_one_commute hab (Set.mem_univ ![x]) (Set.mem_univ ![y])
  intro h
  exact hxy (congrFun h 0)

/-- When `a ≠ b`, tensoring `Equiv.swap a b` on the right with the identity on `Fin 1 → α`
equals the product over `x : α` of the pairwise commuting transpositions
`Equiv.swap (Fin.append a ![x]) (Fin.append b ![x])`. -/
theorem wordTensor_swap_one_finOne {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)) =
      Finset.univ.noncommProd
        (fun x : α ↦ Equiv.swap (Fin.append a ![x]) (Fin.append b ![x]))
        ((wordTensor_swap_one_finOne_commute hab).mono (Set.subset_univ _)) := by
  let e : α ≃ (Fin 1 → α) :=
    { toFun := fun x ↦ ![x]
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; rw [Fin.eq_zero i]; rfl }
  rw [wordTensor_swap_one hab]
  have huniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset (Fin 1 → α)) := by
    ext f
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm f, e.apply_symm_apply f⟩
  have hmap := noncommProd_map_equiv e Finset.univ
    (fun x : Fin 1 → α ↦ Equiv.swap (Fin.append a x) (Fin.append b x))
    ((wordTensor_swap_one_finOne_commute hab).mono (Set.subset_univ _))
    (by rw [huniv]; exact (wordTensor_swap_one_commute hab).mono (Set.subset_univ _))
  exact (Finset.noncommProd_congr huniv.symm (fun _ _ ↦ rfl) _).trans hmap.symm

/-- When `a ≠ b`, the transpositions
`Equiv.swap (Fin.append a ![p.1, p.2]) (Fin.append b ![p.1, p.2])` indexed by `p : α × α` commute
pairwise. -/
theorem wordTensor_swap_one_finTwo_commute {t : ℕ} {α : Type*} [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    (Set.univ : Set (α × α)).Pairwise (Commute on fun p : α × α ↦
      Equiv.swap (Fin.append a ![p.1, p.2]) (Fin.append b ![p.1, p.2])) := by
  intro p _ q _ hpq
  apply wordTensor_swap_one_commute hab (Set.mem_univ ![p.1, p.2]) (Set.mem_univ ![q.1, q.2])
  intro h
  apply hpq
  ext
  · exact congrFun h 0
  · exact congrFun h 1

/-- When `a ≠ b`, iterating `wordTensor · 1` twice on `Equiv.swap a b` over `Fin 1 → α` equals
the product over `p : α × α` of the pairwise commuting transpositions
`Equiv.swap (Fin.append a ![p.1, p.2]) (Fin.append b ![p.1, p.2])`. -/
theorem wordTensor_swap_one_finTwo {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    wordTensor (wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)))
        (1 : Equiv.Perm (Fin 1 → α)) =
      Finset.univ.noncommProd
        (fun p : α × α ↦ Equiv.swap (Fin.append a ![p.1, p.2]) (Fin.append b ![p.1, p.2]))
        ((wordTensor_swap_one_finTwo_commute hab).mono (Set.subset_univ _)) := by
  have hassoc :
      wordTensor (wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)))
          (1 : Equiv.Perm (Fin 1 → α)) =
        wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 2 → α)) := by
    ext w i
    induction i using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left a' =>
        rw [wordTensor_apply_castAdd, wordTensor_apply_castAdd]
        have hcast : Fin.castAdd 1 (Fin.castAdd 1 a') = Fin.castAdd 2 a' := Fin.ext (by simp)
        rw [hcast, wordTensor_apply_castAdd]
        exact congrArg (fun f ↦ Equiv.swap a b f a')
          (funext fun k ↦ congrArg w (Fin.ext (by simp)))
      | right b' =>
        rw [wordTensor_apply_castAdd, wordTensor_apply_natAdd, Equiv.Perm.one_apply]
        have hcast : Fin.castAdd 1 (Fin.natAdd t b') = Fin.natAdd t (Fin.castAdd 1 b') :=
          Fin.ext (by simp)
        rw [hcast, wordTensor_apply_natAdd, Equiv.Perm.one_apply]
    | right c' =>
      rw [wordTensor_apply_natAdd, Equiv.Perm.one_apply]
      have hcast : Fin.natAdd (t + 1) c' = Fin.natAdd t (Fin.natAdd 1 c') := Fin.ext (by simp)
      rw [hcast, wordTensor_apply_natAdd, Equiv.Perm.one_apply]
  rw [hassoc, wordTensor_swap_one hab]
  let e : α × α ≃ (Fin 2 → α) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl }
  have huniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset (Fin 2 → α)) := by
    ext f
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm f, e.apply_symm_apply f⟩
  have hmap := noncommProd_map_equiv e Finset.univ
    (fun x : Fin 2 → α ↦ Equiv.swap (Fin.append a x) (Fin.append b x))
    ((wordTensor_swap_one_finTwo_commute hab).mono (Set.subset_univ _))
    (by rw [huniv]; exact (wordTensor_swap_one_commute hab).mono (Set.subset_univ _))
  exact (Finset.noncommProd_congr huniv.symm (fun _ _ ↦ rfl) _).trans hmap.symm

/-- When `a ≠ b` and `x : α` is fixed, the transpositions
`Equiv.swap (Fin.append (Fin.append a ![x]) ![y]) (Fin.append (Fin.append b ![x]) ![y])` indexed
by `y : α` commute pairwise. -/
theorem wordTensor_swap_one_finTwo_inner_commute {t : ℕ} {α : Type*} [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) (x : α) :
    (Set.univ : Set α).Pairwise (Commute on fun y : α ↦
      Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
        (Fin.append (Fin.append b ![x]) ![y])) := by
  intro y₁ _ y₂ _ hy
  apply wordTensor_swap_one_commute (t := t + 1) (r := 1)
    (a := Fin.append a ![x]) (b := Fin.append b ![x])
    (fun h ↦ hab (fin_append_inj_left h))
    (Set.mem_univ ![y₁]) (Set.mem_univ ![y₂])
  intro h
  exact hy (congrFun h 0)

/-- When `a ≠ b`, the inner products over `y : α` of transpositions
`Equiv.swap (Fin.append (Fin.append a ![x]) ![y]) (Fin.append (Fin.append b ![x]) ![y])` commute
pairwise across `x : α`. -/
theorem wordTensor_swap_one_finTwo_outer_commute {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    (Set.univ : Set α).Pairwise (Commute on fun x : α ↦
      Finset.univ.noncommProd
        (fun y : α ↦ Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
          (Fin.append (Fin.append b ![x]) ![y]))
        ((wordTensor_swap_one_finTwo_inner_commute hab x).mono (Set.subset_univ _))) := by
  have happ : ∀ (c : Fin t → α) (x y : α),
      Fin.append (Fin.append c ![x]) ![y] = Fin.append c ![x, y] := by
    intro c x y
    ext i
    induction i using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left a' =>
        have h1 : Fin.castAdd 1 (Fin.castAdd 1 a') = Fin.castAdd 2 a' := Fin.ext (by simp)
        conv_rhs => rw [h1]
        rw [Fin.append_left, Fin.append_left, Fin.append_left]
      | right b' =>
        rw [Fin.eq_zero b']
        have h1 : Fin.castAdd 1 (Fin.natAdd t (0 : Fin 1)) = Fin.natAdd t (0 : Fin 2) :=
          Fin.ext (by simp)
        conv_rhs => rw [h1]
        rw [Fin.append_left, Fin.append_right, Fin.append_right]; rfl
    | right c' =>
      rw [Fin.eq_zero c']
      have h1 : Fin.natAdd (t + 1) (0 : Fin 1) = Fin.natAdd t (1 : Fin 2) := Fin.ext (by simp)
      conv_rhs => rw [h1]
      rw [Fin.append_right, Fin.append_right]; rfl
  intro x₁ _ x₂ _ hx
  refine Finset.noncommProd_commute _ _ _ _ fun y₁ _ ↦ ?_
  symm
  refine Finset.noncommProd_commute _ _ _ _ fun y₂ _ ↦ ?_
  simp only [happ]
  exact wordTensor_swap_one_finTwo_commute hab (Set.mem_univ (x₂, y₁)) (Set.mem_univ (x₁, y₂))
    (fun h ↦ hx (congrArg Prod.fst h).symm)

private lemma noncommProd_nested_apply {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) (s : Finset α)
    (hs : (s : Set α).Pairwise (Commute on fun x : α ↦
      Finset.univ.noncommProd
        (fun y : α ↦ Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
          (Fin.append (Fin.append b ![x]) ![y]))
        ((wordTensor_swap_one_finTwo_inner_commute hab x).mono (Set.subset_univ _))))
    (c : Fin t → α) (x₀ y₀ : α) :
    (s.noncommProd (fun x : α ↦
      Finset.univ.noncommProd
        (fun y : α ↦ Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
          (Fin.append (Fin.append b ![x]) ![y]))
        ((wordTensor_swap_one_finTwo_inner_commute hab x).mono (Set.subset_univ _))) hs)
        (Fin.append (Fin.append c ![x₀]) ![y₀]) =
      if x₀ ∈ s then Fin.append (Fin.append (Equiv.swap a b c) ![x₀]) ![y₀]
      else Fin.append (Fin.append c ![x₀]) ![y₀] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.noncommProd_empty, Equiv.Perm.one_apply, Finset.notMem_empty,
      ↓reduceIte]
  | @insert x s hx ih =>
    have hs' := hs.mono (Finset.coe_subset.mpr (Finset.subset_insert x s))
    rw [Finset.noncommProd_insert_of_notMem s x _ hs hx, Equiv.Perm.mul_apply, ih hs']
    have hinner : ∀ c' : Fin t → α,
        (Finset.univ.noncommProd
          (fun y : α ↦ Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
            (Fin.append (Fin.append b ![x]) ![y]))
          ((wordTensor_swap_one_finTwo_inner_commute hab x).mono (Set.subset_univ _)))
            (Fin.append (Fin.append c' ![x₀]) ![y₀]) =
          if x = x₀ then Fin.append (Fin.append (Equiv.swap a b c') ![x₀]) ![y₀]
          else Fin.append (Fin.append c' ![x₀]) ![y₀] := by
      intro c'
      rw [← wordTensor_swap_one_finOne (t := t + 1)
        (fun h ↦ hab (fin_append_inj_left h)), wordTensor_apply_append, Equiv.Perm.one_apply]
      split_ifs with hxx
      · subst hxx
        by_cases hca : c' = a
        · subst hca; simp
        · by_cases hcb : c' = b
          · subst hcb; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
            rw [Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ hca (fin_append_inj_left h)) (fun h ↦ hcb (fin_append_inj_left h))]
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hxx (congrFun (fin_append_inj_right h) 0).symm)
          (fun h ↦ hxx (congrFun (fin_append_inj_right h) 0).symm)]
    by_cases hxx : x = x₀
    · subst hxx; simp [hx, hinner]
    · by_cases hxs : x₀ ∈ s
      · have hxins : x₀ ∈ insert x s := Finset.mem_insert_of_mem hxs
        simp [hxs, hxins, hinner, hxx]
      · have hxins : x₀ ∉ insert x s := by
          rw [Finset.mem_insert]; push Not; exact ⟨Ne.symm hxx, hxs⟩
        simp [hxs, hxins, hinner, hxx]

/-- When `a ≠ b`, iterating `wordTensor · 1` twice on `Equiv.swap a b` over `Fin 1 → α` equals
the nested noncommutative product over `x, y : α` of
`Equiv.swap (Fin.append (Fin.append a ![x]) ![y]) (Fin.append (Fin.append b ![x]) ![y])`. -/
theorem wordTensor_swap_one_finTwo_nested {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    wordTensor (wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)))
        (1 : Equiv.Perm (Fin 1 → α)) =
      Finset.univ.noncommProd
        (fun x : α ↦
          Finset.univ.noncommProd
            (fun y : α ↦ Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
              (Fin.append (Fin.append b ![x]) ![y]))
            ((wordTensor_swap_one_finTwo_inner_commute hab x).mono (Set.subset_univ _)))
        ((wordTensor_swap_one_finTwo_outer_commute hab).mono (Set.subset_univ _)) := by
  ext w i
  have hw : w = Fin.append
      (Fin.append (fun j ↦ w (Fin.castAdd 1 (Fin.castAdd 1 j)))
        (fun j ↦ w (Fin.castAdd 1 (Fin.natAdd t j))))
      (fun j ↦ w (Fin.natAdd (t + 1) j)) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := w),
      ← Fin.append_castAdd_natAdd (f := fun j ↦ w (Fin.castAdd 1 j))]
  have h1 : (fun j : Fin 1 ↦ w (Fin.castAdd 1 (Fin.natAdd t j))) =
      ![w (Fin.castAdd 1 (Fin.natAdd t 0))] := by ext j; rw [Fin.eq_zero j]; rfl
  have h2 : (fun j : Fin 1 ↦ w (Fin.natAdd (t + 1) j)) =
      ![w (Fin.natAdd (t + 1) 0)] := by ext j; rw [Fin.eq_zero j]; rfl
  conv_lhs => rw [hw, h1, h2]
  conv_rhs => rw [hw, h1, h2]
  rw [wordTensor_apply_append, wordTensor_apply_append, Equiv.Perm.one_apply,
    Equiv.Perm.one_apply, noncommProd_nested_apply hab Finset.univ]
  simp

end SwapTensor

section BlockPerm

/-- Equivalence splitting `Fin N → α` into the contiguous slice `[m, m + t)` and its
complement coordinates. -/
def blockSplitEquiv {N t : ℕ} (m : ℕ) (hm : m + t ≤ N) (α : Type*) :
    (Fin N → α) ≃ (Fin t → α) × ({ i : Fin N // i.1 < m ∨ m + t ≤ i.1 } → α) where
  toFun w := (fun j ↦ w ⟨m + j.1, by omega⟩, fun i ↦ w i.1)
  invFun p i :=
    if h : m ≤ i.1 ∧ i.1 < m + t then
      p.1 ⟨i.1 - m, by omega⟩
    else
      p.2 ⟨i, by omega⟩
  left_inv w := by
    ext i; dsimp only; split_ifs with h
    · exact congrArg w (Fin.ext (by dsimp; omega))
    · rfl
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · dsimp only; split_ifs with h
      · exact congrArg p.1 (Fin.ext (by dsimp; omega))
      · exfalso; have hj := j.isLt; omega
    · dsimp only; split_ifs with h
      · exfalso; rcases j.2 with hlt | hge <;> omega
      · rfl

/-- Group homomorphism embedding `Equiv.Perm (Fin t → α)` into `Equiv.Perm (Fin N → α)`
by acting on the contiguous coordinate block `[m, m + t)` and fixing all other coordinates. -/
def blockPermHom {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N) :
    Equiv.Perm (Fin t → α) →* Equiv.Perm (Fin N → α) where
  toFun u := (blockSplitEquiv m hm α).symm.permCongr (Equiv.prodCongr u 1)
  map_one' := by ext w i; simp [Equiv.permCongr_apply]
  map_mul' u v := by ext w i; simp [Equiv.permCongr_apply]; rfl

/-- Embedding of `u : Equiv.Perm (Fin t → α)` into `Equiv.Perm (Fin N → α)` acting on the
contiguous coordinate slice `[m, m + t)` and leaving all other coordinates unchanged. -/
def blockPerm {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) : Equiv.Perm (Fin N → α) :=
  blockPermHom m hm u

@[simp, grind =]
theorem blockPerm_one {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N) :
    blockPerm (α := α) m hm 1 = 1 :=
  (blockPermHom m hm).map_one

theorem blockPerm_mul {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u v : Equiv.Perm (Fin t → α)) :
    blockPerm m hm (u * v) = blockPerm m hm u * blockPerm m hm v :=
  (blockPermHom m hm).map_mul u v

theorem blockPerm_inv {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) :
    (blockPerm m hm u)⁻¹ = blockPerm m hm u⁻¹ :=
  ((blockPermHom m hm).map_inv u).symm

theorem blockPerm_apply {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) (w : Fin N → α) (i : Fin N) :
    blockPerm m hm u w i =
      if h : m ≤ i.1 ∧ i.1 < m + t then
        u (fun j : Fin t ↦ w ⟨m + j.1, by omega⟩) ⟨i.1 - m, by omega⟩
      else
        w i := by
  simp [blockPerm, blockPermHom, Equiv.permCongr_apply, blockSplitEquiv]

theorem blockPerm_apply_of_lt {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) (w : Fin N → α) {i : Fin N} (hi : i.1 < m) :
    blockPerm m hm u w i = w i := by
  rw [blockPerm_apply]; split_ifs with h <;> first | omega | rfl

theorem blockPerm_apply_of_ge {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) (w : Fin N → α) {i : Fin N} (hi : m + t ≤ i.1) :
    blockPerm m hm u w i = w i := by
  rw [blockPerm_apply]; split_ifs with h <;> first | omega | rfl

theorem blockPerm_apply_slice {N t : ℕ} {α : Type*} (m : ℕ) (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) (w : Fin N → α) (j : Fin t) :
    blockPerm m hm u w ⟨m + j.1, by omega⟩ =
      u (fun j' : Fin t ↦ w ⟨m + j'.1, by omega⟩) j := by
  rw [blockPerm_apply]; split_ifs with h
  · exact congrArg (u _) (Fin.ext (by dsimp; omega))
  · exfalso; have hj := j.isLt; dsimp at h; omega

/-- Block permutations acting on disjoint contiguous intervals `[m₁, m₁ + t₁)` and
`[m₂, m₂ + t₂)` commute. -/
theorem commute_blockPerm_of_disjoint {N t₁ t₂ : ℕ} {α : Type*}
    {m₁ m₂ : ℕ} (h₁ : m₁ + t₁ ≤ N) (h₂ : m₂ + t₂ ≤ N)
    (u₁ : Equiv.Perm (Fin t₁ → α)) (u₂ : Equiv.Perm (Fin t₂ → α))
    (hdisj : m₁ + t₁ ≤ m₂ ∨ m₂ + t₂ ≤ m₁) :
    Commute (blockPerm m₁ h₁ u₁) (blockPerm m₂ h₂ u₂) := by
  ext w i
  simp only [Equiv.Perm.mul_apply]
  have hslice₁ : (fun j : Fin t₁ ↦ blockPerm m₂ h₂ u₂ w ⟨m₁ + j.1, by omega⟩) =
      fun j : Fin t₁ ↦ w ⟨m₁ + j.1, by omega⟩ := by
    ext j; have hj := j.isLt
    rcases hdisj with hle | hge
    · exact blockPerm_apply_of_lt m₂ h₂ u₂ w (by dsimp; omega)
    · exact blockPerm_apply_of_ge m₂ h₂ u₂ w (by dsimp; omega)
  have hslice₂ : (fun j : Fin t₂ ↦ blockPerm m₁ h₁ u₁ w ⟨m₂ + j.1, by omega⟩) =
      fun j : Fin t₂ ↦ w ⟨m₂ + j.1, by omega⟩ := by
    ext j; have hj := j.isLt
    rcases hdisj with hle | hge
    · exact blockPerm_apply_of_ge m₁ h₁ u₁ w (by dsimp; omega)
    · exact blockPerm_apply_of_lt m₁ h₁ u₁ w (by dsimp; omega)
  by_cases hi₁ : m₁ ≤ i.1 ∧ i.1 < m₁ + t₁
  · have hi₂ : ¬(m₂ ≤ i.1 ∧ i.1 < m₂ + t₂) := by rcases hdisj with hle | hge <;> omega
    rw [blockPerm_apply m₁ h₁ u₁ (blockPerm m₂ h₂ u₂ w) i,
      dite_eq_left_of_eq_true (eq_true hi₁), hslice₁,
      blockPerm_apply m₂ h₂ u₂ (blockPerm m₁ h₁ u₁ w) i,
      dite_eq_right_of_eq_false (eq_false hi₂),
      blockPerm_apply m₁ h₁ u₁ w i, dite_eq_left_of_eq_true (eq_true hi₁)]
  · by_cases hi₂ : m₂ ≤ i.1 ∧ i.1 < m₂ + t₂
    · rw [blockPerm_apply m₁ h₁ u₁ (blockPerm m₂ h₂ u₂ w) i,
        dite_eq_right_of_eq_false (eq_false hi₁),
        blockPerm_apply m₂ h₂ u₂ w i, dite_eq_left_of_eq_true (eq_true hi₂),
        blockPerm_apply m₂ h₂ u₂ (blockPerm m₁ h₁ u₁ w) i,
        dite_eq_left_of_eq_true (eq_true hi₂), hslice₂]
    · rw [blockPerm_apply m₁ h₁ u₁ (blockPerm m₂ h₂ u₂ w) i,
        dite_eq_right_of_eq_false (eq_false hi₁),
        blockPerm_apply m₂ h₂ u₂ w i, dite_eq_right_of_eq_false (eq_false hi₂),
        blockPerm_apply m₂ h₂ u₂ (blockPerm m₁ h₁ u₁ w) i,
        dite_eq_right_of_eq_false (eq_false hi₂),
        blockPerm_apply m₁ h₁ u₁ w i, dite_eq_right_of_eq_false (eq_false hi₁)]

theorem blockPerm_zero_eq_wordTensor {t r : ℕ} {α : Type*} (u : Equiv.Perm (Fin t → α)) :
    blockPerm (N := t + r) 0 (by omega) u = wordTensor u (1 : Equiv.Perm (Fin r → α)) := by
  ext w i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · have hcast : Fin.castAdd r j = ⟨0 + j.1, by omega⟩ := Fin.ext (by simp)
    rw [hcast, blockPerm_apply_slice, ← hcast, wordTensor_apply_castAdd]
    exact congrArg (fun f ↦ u f j) (funext fun j' ↦ congrArg w (Fin.ext (by simp)))
  · rw [blockPerm_apply_of_ge 0 (by omega) u w (by simp), wordTensor_apply_natAdd,
      Equiv.Perm.one_apply]

theorem blockPerm_add_self_eq_wordTensor {m t : ℕ} {α : Type*}
    (u : Equiv.Perm (Fin t → α)) :
    blockPerm (N := m + t) m (le_refl (m + t)) u =
      wordTensor (1 : Equiv.Perm (Fin m → α)) u := by
  ext w i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · rw [blockPerm_apply_of_lt m (le_refl _) u w (by simp), wordTensor_apply_castAdd,
      Equiv.Perm.one_apply]
  · have hnat : Fin.natAdd m k = ⟨m + k.1, by omega⟩ := Fin.ext (by simp)
    rw [hnat, blockPerm_apply_slice, ← hnat, wordTensor_apply_natAdd]
    exact congrArg (fun f ↦ u f k) (funext fun k' ↦ congrArg w (Fin.ext (by simp)))

theorem blockPerm_add_eq_wordTensor {N m t : ℕ} {α : Type*} (h : m + t = N)
    (u : Equiv.Perm (Fin t → α)) :
    blockPerm m (by omega) u =
      castPerm h (wordTensor (1 : Equiv.Perm (Fin m → α)) u) := by
  subst h
  simp [blockPerm_add_self_eq_wordTensor]

theorem wordTensor_blockPerm_one_general {N t r : ℕ} {α : Type*} {m : ℕ} (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) :
    wordTensor (blockPerm m hm u) (1 : Equiv.Perm (Fin r → α)) =
      blockPerm (N := N + r) m (by omega) u := by
  ext w i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun j ↦ ?_) i
  · rw [wordTensor_apply_castAdd, blockPerm_apply, blockPerm_apply]
    simp only [Fin.val_castAdd]
    split_ifs with h
    · exact congrArg (fun f ↦ u f _) (funext fun j' ↦ congrArg w (Fin.ext (by simp)))
    · rfl
  · rw [wordTensor_apply_natAdd, Equiv.Perm.one_apply, blockPerm_apply_of_ge]
    simp only [Fin.val_natAdd]
    omega

theorem wordTensor_blockPerm_one {N t : ℕ} {α : Type*} {m : ℕ} (hm : m + t ≤ N)
    (u : Equiv.Perm (Fin t → α)) :
    wordTensor (blockPerm m hm u) (1 : Equiv.Perm (Fin 1 → α)) =
      blockPerm (N := N + 1) m (by omega) u :=
  wordTensor_blockPerm_one_general hm u

theorem blockPerm_add_assoc {m t r : ℕ} {α : Type*} (u : Equiv.Perm (Fin t → α)) :
    blockPerm (N := m + t + r) m (by omega) u =
      castPerm (Nat.add_assoc m t r).symm
        (wordTensor (1 : Equiv.Perm (Fin m → α))
          (wordTensor u (1 : Equiv.Perm (Fin r → α)))) := by
  rw [← wordTensor_blockPerm_one_general (le_refl (m + t)) u,
    blockPerm_add_self_eq_wordTensor, wordTensor_assoc]

end BlockPerm

section Psi

variable {t : ℕ} {α : Type*}

/-- The Brenti–Conti–Nenashev sequence of permutations $\Psi_k(u)$ on words of length `t + k`,
with $\Psi_0(u) = u^{-1}$ and $\Psi_k(u)$ for $k \ge 1$ given by the product of shifted copies
of $u^{-1}$ followed by shifted copies of $u$. -/
def psi (u : Equiv.Perm (Fin t → α)) : (k : ℕ) → Equiv.Perm (Fin (t + k) → α)
  | 0 => u⁻¹
  | k + 1 =>
    ((List.finRange (k + 2)).map
        (fun i ↦ blockPerm (k + 1 - i.1) (by omega) u⁻¹)).prod *
      ((List.finRange (k + 1)).map
        (fun i ↦ blockPerm (i.1 + 1) (by have := i.isLt; omega) u)).prod

@[simp]
theorem psi_zero (u : Equiv.Perm (Fin t → α)) : psi u 0 = u⁻¹ :=
  rfl

private lemma wordTensor_list_prod_one {N r : ℕ} {β : Type*}
    (l : List (Equiv.Perm (Fin N → β))) :
    wordTensor l.prod (1 : Equiv.Perm (Fin r → β)) =
      (l.map (fun g ↦ wordTensor g (1 : Equiv.Perm (Fin r → β)))).prod := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    conv_lhs => rw [← mul_one (1 : Equiv.Perm (Fin r → β))]
    rw [wordTensor_mul]

private lemma map_finRange_succ_last {β : Type*} :
    ∀ (n : ℕ) (f : Fin (n + 1) → β),
      (List.finRange (n + 1)).map f =
        (List.finRange n).map (f ∘ Fin.castSucc) ++ [f (Fin.last n)]
  | 0, f => rfl
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.map_map, map_finRange_succ_last n (f ∘ Fin.succ),
      List.finRange_succ, List.map_cons, List.cons_append]
    congr 2
    ext1
    simp only [List.map_map, Function.comp_def, Fin.succ_castSucc]

private lemma blockPerm_congr_idx {N t : ℕ} {β : Type*} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (h₁ : m₁ + t ≤ N) (h₂ : m₂ + t ≤ N) (u : Equiv.Perm (Fin t → β)) :
    blockPerm m₁ h₁ u = blockPerm m₂ h₂ u := by
  subst hm
  rfl

/-- Recurrence expressing `psi u (k + 1)` as
`blockPerm (k + 1) _ u⁻¹ * wordTensor (psi u k) 1 * blockPerm (k + 1) _ u`. -/
theorem psi_succ (u : Equiv.Perm (Fin t → α)) (k : ℕ) :
    psi u (k + 1) =
      blockPerm (k + 1) (by omega) u⁻¹ *
        wordTensor (psi u k) (1 : Equiv.Perm (Fin 1 → α)) *
        blockPerm (k + 1) (by omega) u := by
  cases k with
  | zero =>
    simp only [psi, Nat.reduceAdd, List.finRange_succ, List.finRange_zero, List.map_cons,
      List.map_nil, Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.sub_self, zero_add,
      List.prod_cons, List.prod_nil, mul_one]
    rw [blockPerm_zero_eq_wordTensor]
  | succ m =>
    rw [psi.eq_2, psi.eq_2]
    conv_rhs => rw [← mul_one (1 : Equiv.Perm (Fin 1 → α))]
    rw [wordTensor_mul, wordTensor_list_prod_one, List.map_map,
      wordTensor_list_prod_one, List.map_map]
    have hA :
        ((List.finRange (m + 2)).map
          ((fun g : Equiv.Perm (Fin (t + (m + 1)) → α) ↦
              wordTensor g (1 : Equiv.Perm (Fin 1 → α))) ∘
            (fun i ↦ blockPerm (N := t + (m + 1)) (m + 1 - i.1) (by omega) u⁻¹))).prod =
        ((List.finRange (m + 2)).map
          (fun i ↦ blockPerm (N := t + (m + 2)) (m + 1 - i.1) (by omega) u⁻¹)).prod := by
      congr 1
      exact List.map_congr_left fun i _ ↦ wordTensor_blockPerm_one _ u⁻¹
    have hB :
        ((List.finRange (m + 1)).map
          ((fun g : Equiv.Perm (Fin (t + (m + 1)) → α) ↦
              wordTensor g (1 : Equiv.Perm (Fin 1 → α))) ∘
            (fun i ↦ blockPerm (N := t + (m + 1)) (i.1 + 1)
              (by have := i.isLt; omega) u))).prod =
        ((List.finRange (m + 1)).map
          (fun i ↦ blockPerm (N := t + (m + 2)) (i.1 + 1)
            (by have := i.isLt; omega) u)).prod := by
      congr 1
      exact List.map_congr_left fun i _ ↦ wordTensor_blockPerm_one _ u
    rw [hA, hB]
    have hL :
        ((List.finRange (m + 3)).map
          (fun i ↦ blockPerm (N := t + (m + 2)) (m + 2 - i.1) (by omega) u⁻¹)).prod =
        blockPerm (N := t + (m + 2)) (m + 2) (by omega) u⁻¹ *
          ((List.finRange (m + 2)).map
            (fun i ↦ blockPerm (N := t + (m + 2)) (m + 1 - i.1) (by omega) u⁻¹)).prod := by
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      congr 2
      refine List.map_congr_left fun i _ ↦ ?_
      exact blockPerm_congr_idx (by have := Fin.val_succ i; dsimp; omega) _ _ _
    have hR :
        ((List.finRange (m + 2)).map
          (fun i ↦ blockPerm (N := t + (m + 2)) (i.1 + 1)
            (by have := i.isLt; omega) u)).prod =
        ((List.finRange (m + 1)).map
          (fun i ↦ blockPerm (N := t + (m + 2)) (i.1 + 1)
            (by have := i.isLt; omega) u)).prod *
          blockPerm (N := t + (m + 2)) (m + 2) (by omega) u :=
      by rw [map_finRange_succ_last, List.prod_append, List.prod_singleton]; rfl
    rw [hL, hR]
    simp only [mul_assoc]

/-- Explicit formula expressing `psi u 1` as
`blockPerm 1 _ u⁻¹ * wordTensor u⁻¹ 1 * blockPerm 1 _ u`. -/
theorem psi_one (u : Equiv.Perm (Fin t → α)) :
    psi u 1 =
      blockPerm 1 (by omega) u⁻¹ *
        wordTensor u⁻¹ (1 : Equiv.Perm (Fin 1 → α)) *
        blockPerm 1 (by omega) u := by
  simpa using psi_succ u 0

/-- Explicit formula expressing `psi u 2` as
`blockPerm 2 _ u⁻¹ * wordTensor (psi u 1) 1 * blockPerm 2 _ u`. -/
theorem psi_two (u : Equiv.Perm (Fin t → α)) :
    psi u 2 =
      blockPerm 2 (by omega) u⁻¹ *
        wordTensor (psi u 1) (1 : Equiv.Perm (Fin 1 → α)) *
        blockPerm 2 (by omega) u :=
  psi_succ u 1

end Psi

section Stability

variable {t : ℕ} {α : Type*}

/-- A permutation `u` on `Fin t → α` is stable of rank at most `k` if there exists `1 ≤ m ≤ k`
such that `psi u (m + l)` equals `psi u (m - 1)` tensored on the right with `l + 1` copies of
the identity for all `l`. -/
def IsStablePermOfRankLE (u : Equiv.Perm (Fin t → α)) (k : ℕ) : Prop :=
  ∃ m : ℕ, ∃ _ : 1 ≤ m, m ≤ k ∧ ∀ l : ℕ,
    psi u (m + l) = castPerm (by omega)
      (wordTensor (psi u (m - 1)) (1 : Equiv.Perm (Fin (l + 1) → α)))

/-- A permutation `u` on `Fin t → α` is stable if there exists `k ≥ 1` such that
`psi u (k + l)` equals `psi u (k - 1)` tensored on the right with `l + 1` copies of the
identity for all `l`. -/
def IsStablePerm (u : Equiv.Perm (Fin t → α)) : Prop :=
  ∃ k : ℕ, ∃ _ : 1 ≤ k, ∀ l : ℕ,
    psi u (k + l) = castPerm (by omega)
      (wordTensor (psi u (k - 1)) (1 : Equiv.Perm (Fin (l + 1) → α)))

/-- A permutation `u` on `Fin t → α` is stable of rank `k` if `k ≥ 1` is the least positive
integer witnessing stability of `u`. -/
def IsStablePermOfRank (u : Equiv.Perm (Fin t → α)) (k : ℕ) : Prop :=
  ∃ _ : 1 ≤ k,
    (∀ l : ℕ, psi u (k + l) = castPerm (by omega)
      (wordTensor (psi u (k - 1)) (1 : Equiv.Perm (Fin (l + 1) → α)))) ∧
    ∀ m : ℕ, ∀ _ : 1 ≤ m,
      (∀ l : ℕ, psi u (m + l) = castPerm (by omega)
        (wordTensor (psi u (m - 1)) (1 : Equiv.Perm (Fin (l + 1) → α)))) →
      k ≤ m

theorem isStablePermOfRankLE_def (u : Equiv.Perm (Fin t → α)) (k : ℕ) :
    IsStablePermOfRankLE u k ↔
      ∃ m : ℕ, ∃ _ : 1 ≤ m, m ≤ k ∧ ∀ l : ℕ,
        psi u (m + l) = castPerm (by omega)
          (wordTensor (psi u (m - 1)) (1 : Equiv.Perm (Fin (l + 1) → α))) :=
  Iff.rfl

theorem isStablePermOfRankLE_iff (u : Equiv.Perm (Fin t → α)) (k : ℕ) :
    IsStablePermOfRankLE u k ↔
      ∃ m : ℕ, m + 1 ≤ k ∧ ∀ l : ℕ,
        psi u ((m + 1) + l) = castPerm (by omega)
          (wordTensor (psi u m) (1 : Equiv.Perm (Fin (l + 1) → α))) := by
  constructor
  · rintro ⟨m, hm, hmk, hl⟩
    rcases m with _ | m
    · omega
    · exact ⟨m, hmk, hl⟩
  · rintro ⟨m, hmk, hl⟩
    exact ⟨m + 1, by omega, hmk, hl⟩

theorem isStablePerm_def (u : Equiv.Perm (Fin t → α)) :
    IsStablePerm u ↔
      ∃ k : ℕ, ∃ _ : 1 ≤ k, ∀ l : ℕ,
        psi u (k + l) = castPerm (by omega)
          (wordTensor (psi u (k - 1)) (1 : Equiv.Perm (Fin (l + 1) → α))) :=
  Iff.rfl

theorem isStablePerm_iff (u : Equiv.Perm (Fin t → α)) :
    IsStablePerm u ↔
      ∃ k : ℕ, ∀ l : ℕ,
        psi u ((k + 1) + l) = castPerm (by omega)
          (wordTensor (psi u k) (1 : Equiv.Perm (Fin (l + 1) → α))) := by
  constructor
  · rintro ⟨k, hk, hl⟩
    rcases k with _ | k
    · omega
    · exact ⟨k, hl⟩
  · rintro ⟨k, hl⟩
    exact ⟨k + 1, by omega, hl⟩

theorem isStablePermOfRank_def (u : Equiv.Perm (Fin t → α)) (k : ℕ) :
    IsStablePermOfRank u k ↔
      ∃ _ : 1 ≤ k,
        (∀ l : ℕ, psi u (k + l) = castPerm (by omega)
          (wordTensor (psi u (k - 1)) (1 : Equiv.Perm (Fin (l + 1) → α)))) ∧
        ∀ m : ℕ, ∀ _ : 1 ≤ m,
          (∀ l : ℕ, psi u (m + l) = castPerm (by omega)
            (wordTensor (psi u (m - 1)) (1 : Equiv.Perm (Fin (l + 1) → α)))) →
          k ≤ m :=
  Iff.rfl

theorem isStablePermOfRank_iff_succ (u : Equiv.Perm (Fin t → α)) (k : ℕ) :
    IsStablePermOfRank u (k + 1) ↔
      (∀ l : ℕ, psi u ((k + 1) + l) = castPerm (by omega)
        (wordTensor (psi u k) (1 : Equiv.Perm (Fin (l + 1) → α)))) ∧
      ∀ m : ℕ,
        (∀ l : ℕ, psi u ((m + 1) + l) = castPerm (by omega)
          (wordTensor (psi u m) (1 : Equiv.Perm (Fin (l + 1) → α)))) →
        k ≤ m := by
  constructor
  · rintro ⟨_, hk, hmin⟩
    exact ⟨hk, fun m hm ↦ by have := hmin (m + 1) (by omega) hm; omega⟩
  · rintro ⟨hk, hmin⟩
    refine ⟨by omega, hk, fun m hm₁ hm ↦ ?_⟩
    rcases m with _ | m
    · omega
    · have := hmin m hm; omega

theorem IsStablePermOfRank.isStablePerm {u : Equiv.Perm (Fin t → α)} {k : ℕ}
    (h : IsStablePermOfRank u k) : IsStablePerm u := ⟨k, h.1, h.2.1⟩

theorem IsStablePermOfRank.isStablePermOfRankLE {u : Equiv.Perm (Fin t → α)} {k : ℕ}
    (h : IsStablePermOfRank u k) : IsStablePermOfRankLE u k := ⟨k, h.1, le_rfl, h.2.1⟩

theorem isStablePerm_iff_exists_rank (u : Equiv.Perm (Fin t → α)) :
    IsStablePerm u ↔ ∃ k : ℕ, IsStablePermOfRank u k := by
  classical
  refine ⟨fun h ↦ ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun m hm₁ hm ↦ Nat.find_min' h ⟨hm₁, hm⟩⟩, fun ⟨_, hk⟩ ↦ hk.isStablePerm⟩

theorem isStablePermOfRank_one_iff_forall (u : Equiv.Perm (Fin t → α)) :
    IsStablePermOfRank u 1 ↔
      ∀ l : ℕ, psi u (1 + l) = castPerm (by omega)
        (wordTensor (psi u 0) (1 : Equiv.Perm (Fin (l + 1) → α))) :=
  ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, fun _ hm _ ↦ hm⟩⟩

/-- Predicate stating that `σ : Equiv.Perm (Fin N → α)` lies in the subgroup
`S([n]^m) ⊗ 1^{⊗ r}` (with `m + r = N`). -/
def InTensorRightOne {N m r : ℕ} {α : Type*} (h : m + r = N)
    (σ : Equiv.Perm (Fin N → α)) : Prop :=
  ∃ v : Equiv.Perm (Fin m → α),
    σ = castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α)))

theorem inTensorRightOne_def {N m r : ℕ} {α : Type*} (h : m + r = N)
    (σ : Equiv.Perm (Fin N → α)) :
    InTensorRightOne h σ ↔
      ∃ v : Equiv.Perm (Fin m → α),
        σ = castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α))) :=
  Iff.rfl

theorem inTensorRightOne_iff {N m r : ℕ} {α : Type*} (h : m + r = N)
    (σ : Equiv.Perm (Fin N → α)) :
    InTensorRightOne h σ ↔
      ∃ v : Equiv.Perm (Fin m → α),
        σ = castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α))) :=
  Iff.rfl

end Stability

end Papers.arxiv_2507_18358
