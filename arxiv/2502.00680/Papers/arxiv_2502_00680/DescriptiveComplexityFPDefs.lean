module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.DescriptiveComplexityDefs
public import Papers.arxiv_2502_00680.BSS
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Fixed-Point Logic `FFP^0` and `FP^0` on Ranked Discrete `ℝ`-Structures

This module formalizes partial real arithmetic with `undef` (`Option ℝ`), the iterative fixed-point
operator `fpIter` and its stabilization bound (Definition 8), and functional fixed-point logic
`FFP^0` and `FP^0` on ranked discrete `ℝ`-structures (Definition 9) of Meer and Wurm
(`arXiv:2502.00680`, Section 3).

## Main definitions

* `Papers.arxiv_2502_00680.optAdd`, `optSub`, `optMul`, `optDiv`, `optSg`, `optMax`,
  `optCoalesce`, `optMaxList`: partial real arithmetic on `Option ℝ` with `0 * undef = 0`,
  `0 / undef = 0`, and `x / 0 = undef`.
* `Papers.arxiv_2502_00680.fpIter`, `fpFixpoint`: iterative fixed-point operator
  (**Definition 8**).
* `Papers.arxiv_2502_00680.DiscreteFO`: purely discrete first-order formulas on ranked discrete
  `ℝ`-structures (characteristic predicates `real(χ[φ])`).
* `Papers.arxiv_2502_00680.FFP0Term`, `FFP0`, `FFP0Total`, `FP0`: functional fixed-point logic
  (**Definition 9**).
* `Papers.arxiv_2502_00680.PolyTimeBSSPartialFunc`, `PolyTimeBSSFunc`: functions computable in
  polynomial time by constant-free (`ℚ`-constant, oracle-free) BSS machines.

## Main results

* `Papers.arxiv_2502_00680.fpIter_stabilizes`: saturation of `fpIter` in at most `|A|^r` steps
  (**Definition 8**).
* `Papers.arxiv_2502_00680.DiscreteFO.eval_toFO0`: equivalence of `DiscreteFO` with `FO0Formula`
  over `discreteSig`.
* `Papers.arxiv_2502_00680.optMaxList_readAt_eq`: sign-split maximization recovers arbitrary
  real values from a unique active index.
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Partial real arithmetic with `undef` (`Option ℝ`) -/

/-- Addition extended to `Option ℝ` (`r + undef = undef + r = undef`). -/
@[expose] def optAdd : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (a + b)
  | _, _ => none

/-- Subtraction extended to `Option ℝ` (`r - undef = undef - r = undef`). -/
@[expose] def optSub : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (a - b)
  | _, _ => none

/-- Multiplication extended to `Option ℝ` with `0 * undef = undef * 0 = 0`. -/
@[expose] noncomputable def optMul : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none

/-- Division extended to `Option ℝ` with `0 / undef = 0`, `r / undef = undef` (`r ≠ 0`),
`undef / r = undef`, and `r / 0 = undef`. -/
@[expose] noncomputable def optDiv : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => if b = 0 then none else some (a / b)
  | some a, none => if a = 0 then some 0 else none
  | none, _ => none

/-- Sign function extended to `Option ℝ` (`sg(undef) = undef`, `sg(r) = 1` if `0 ≤ r` else `0`). -/
@[expose] noncomputable def optSg : Option ℝ → Option ℝ
  | some a => some (realSg a)
  | none => none

/-- Binary maximum extended to `Option ℝ` (strict in `none`). -/
@[expose] noncomputable def optMax : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (max a b)
  | _, _ => none

/-- Left-biased coalescing (`some a` kept, `none` replaced by fallback `b`). -/
@[expose] def optCoalesce : Option ℝ → Option ℝ → Option ℝ
  | some a, _ => some a
  | none, b => b

/-- Maximum over a list of `Option ℝ` values (returns `none` on empty list or any `none` entry). -/
@[expose] noncomputable def optMaxList : List (Option ℝ) → Option ℝ
  | [] => none
  | [x] => x
  | x :: y :: rest => optMax x (optMaxList (y :: rest))

@[simp] theorem optAdd_some_some (a b : ℝ) : optAdd (some a) (some b) = some (a + b) := rfl
@[simp] theorem optAdd_none_left (b : Option ℝ) : optAdd none b = none := by cases b <;> rfl
@[simp] theorem optAdd_none_right (a : Option ℝ) : optAdd a none = none := by cases a <;> rfl

@[simp] theorem optSub_some_some (a b : ℝ) : optSub (some a) (some b) = some (a - b) := rfl
@[simp] theorem optSub_none_left (b : Option ℝ) : optSub none b = none := by cases b <;> rfl
@[simp] theorem optSub_none_right (a : Option ℝ) : optSub a none = none := by cases a <;> rfl

@[simp] theorem optMul_some_some (a b : ℝ) : optMul (some a) (some b) = some (a * b) := rfl
@[simp] theorem optMul_some_none (a : ℝ) :
    optMul (some a) none = if a = 0 then some 0 else none := rfl
@[simp] theorem optMul_none_some (b : ℝ) :
    optMul none (some b) = if b = 0 then some 0 else none := rfl
@[simp] theorem optMul_none_none : optMul none none = none := rfl

@[simp] theorem optDiv_some_some (a b : ℝ) :
    optDiv (some a) (some b) = if b = 0 then none else some (a / b) := rfl
@[simp] theorem optDiv_some_none (a : ℝ) :
    optDiv (some a) none = if a = 0 then some 0 else none := rfl
@[simp] theorem optDiv_none_left (b : Option ℝ) : optDiv none b = none := by cases b <;> rfl

@[simp] theorem optSg_some (a : ℝ) : optSg (some a) = some (realSg a) := rfl
@[simp] theorem optSg_none : optSg none = none := rfl

@[simp] theorem optMax_some_some (a b : ℝ) : optMax (some a) (some b) = some (max a b) := rfl
@[simp] theorem optMax_none_left (b : Option ℝ) : optMax none b = none := by cases b <;> rfl
@[simp] theorem optMax_none_right (a : Option ℝ) : optMax a none = none := by cases a <;> rfl

@[simp] theorem optCoalesce_some (a : ℝ) (b : Option ℝ) : optCoalesce (some a) b = some a := rfl
@[simp] theorem optCoalesce_none (b : Option ℝ) : optCoalesce none b = b := rfl

@[simp] theorem optMaxList_nil : optMaxList [] = none := rfl
@[simp] theorem optMaxList_singleton (x : Option ℝ) : optMaxList [x] = x := rfl
@[simp] theorem optMaxList_cons_cons (x y : Option ℝ) (rest : List (Option ℝ)) :
    optMaxList (x :: y :: rest) = optMax x (optMaxList (y :: rest)) := rfl

@[simp] theorem optMul_zero_left (y : Option ℝ) : optMul (some 0) y = some 0 := by
  cases y <;> simp [optMul]

@[simp] theorem optMul_zero_right (x : Option ℝ) : optMul x (some 0) = some 0 := by
  cases x <;> simp [optMul]

@[simp] theorem optMul_one_left (y : Option ℝ) : optMul (some 1) y = y := by
  cases y <;> simp [optMul]

@[simp] theorem optMul_one_right (x : Option ℝ) : optMul x (some 1) = x := by
  cases x <;> simp [optMul]

@[simp] theorem optAdd_zero_left (y : Option ℝ) : optAdd (some 0) y = y := by
  cases y <;> simp [optAdd]

@[simp] theorem optAdd_zero_right (x : Option ℝ) : optAdd x (some 0) = x := by
  cases x <;> simp [optAdd]

private theorem optMaxList_isSome_of_all {l : List (Option ℝ)} (hne : l ≠ [])
    (h : ∀ z ∈ l, z.isSome) : ∃ m', optMaxList l = some m' := by
  induction l with
  | nil => exact absurd rfl hne
  | cons u us ihu =>
    cases us with
    | nil =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h u (by simp))
      exact ⟨v, by simp [optMaxList, hv]⟩
    | cons v vs =>
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (h u (by simp))
      obtain ⟨b', hb'⟩ := ihu (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact ⟨max a' b', by simp [optMaxList, ha', hb', optMax]⟩

theorem optMaxList_some_iff {l : List (Option ℝ)} {m : ℝ} :
    optMaxList l = some m ↔
      (∀ x ∈ l, x.isSome) ∧ (some m ∈ l) ∧ (∀ r : ℝ, some r ∈ l → r ≤ m) := by
  induction l generalizing m with
  | nil => simp [optMaxList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [optMaxList, List.mem_singleton, forall_eq]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl, fun _ hr => le_of_eq (Option.some.inj hr)⟩
      · rintro ⟨_, rfl, _⟩; rfl
    | cons y rest =>
      simp only [optMaxList]
      cases x with
      | none =>
        simp only [optMax, reduceCtorEq, false_iff, not_and]
        intro hall; have := hall none (by simp); simp at this
      | some a =>
        cases htail : optMaxList (y :: rest) with
        | none =>
          simp only [optMax, reduceCtorEq, false_iff, not_and]
          intro hall
          obtain ⟨m', hm'⟩ := optMaxList_isSome_of_all (l := y :: rest) (by simp)
            (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          rw [htail] at hm'; cases hm'
        | some b =>
          obtain ⟨hAllT, hMemT, hLeT⟩ := (ih (m := b)).mp htail
          simp only [optMax, Option.some.injEq]
          constructor
          · intro hm
            refine ⟨fun z hz => ?_, ?_, fun r hr => ?_⟩
            · rcases List.mem_cons.mp hz with rfl | hz'
              · rfl
              · exact hAllT z hz'
            · rcases max_choice a b with hmax | hmax
              · rw [← hm, hmax]; exact List.mem_cons_self
              · rw [← hm, hmax]; exact List.mem_cons_of_mem _ hMemT
            · rcases List.mem_cons.mp hr with hEq | hr'
              · cases hEq; rw [← hm]; exact le_max_left a b
              · rw [← hm]; exact (hLeT r hr').trans (le_max_right a b)
          · rintro ⟨_, hMem, hLe⟩
            have ha : a ≤ m := hLe a List.mem_cons_self
            have hb : b ≤ m := hLe b (List.mem_cons_of_mem _ hMemT)
            have hge : m ≤ max a b := by
              rcases List.mem_cons.mp hMem with hEq | hMem'
              · have heq' : m = a := Option.some.inj hEq
                rw [heq']; exact le_max_left a b
              · exact (hLeT m hMem').trans (le_max_right a b)
            exact le_antisymm (max_le ha hb) hge

theorem optMaxList_append (l₁ l₂ : List (Option ℝ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    optMaxList (l₁ ++ l₂) = optMax (optMaxList l₁) (optMaxList l₂) := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons y ys => simp [optMaxList]
    | cons y ys =>
      have hne : y :: ys ≠ [] := by simp
      simp only [List.cons_append, optMaxList]
      rw [← List.cons_append, ih hne]
      cases x <;> cases optMaxList (y :: ys) <;> cases optMaxList l₂ <;>
        simp [optMax, max_assoc]

/-- Canonical enumeration of all `k`-tuples in `Fin k → Fin n`. -/
@[expose] def enumTuples (n : ℕ) : (k : ℕ) → List (Fin k → Fin n)
  | 0 => [Fin.elim0]
  | k + 1 => (List.finRange n).flatMap fun a => (enumTuples n k).map fun u => Fin.cons a u

@[simp] theorem enumTuples_zero (n : ℕ) : enumTuples n 0 = [Fin.elim0] := rfl

theorem enumTuples_succ (n k : ℕ) :
    enumTuples n (k + 1) =
      (List.finRange n).flatMap fun a => (enumTuples n k).map fun u => Fin.cons a u := rfl

theorem enumTuples_length (n k : ℕ) : (enumTuples n k).length = n ^ k := by
  induction k with
  | zero => simp [enumTuples]
  | succ k ih =>
    simp only [enumTuples, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_finRange, smul_eq_mul, pow_succ']

theorem mem_enumTuples {n k : ℕ} (u : Fin k → Fin n) : u ∈ enumTuples n k := by
  induction k with
  | zero =>
    simp only [enumTuples, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [enumTuples, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨u 0, Fin.tail u, ih (Fin.tail u), ?_⟩
    exact Fin.cons_self_tail u

/-- If `f` takes value `some v` (`0 ≤ v`) at a unique tuple `u₀` and `some 0` everywhere else,
then `optMaxList ((enumTuples n k).map f) = some v`. -/
theorem optMaxList_enumTuples_unique {n k : ℕ} (u₀ : Fin k → Fin n)
    {f : (Fin k → Fin n) → Option ℝ} {v : ℝ} (hv : 0 ≤ v)
    (h0 : f u₀ = some v) (hother : ∀ u, u ≠ u₀ → f u = some 0) :
    optMaxList ((enumTuples n k).map f) = some v := by
  rw [optMaxList_some_iff]
  refine ⟨fun x hx => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    by_cases hu : u = u₀
    · rw [hu, h0]; rfl
    · rw [hother u hu]; rfl
  · exact List.mem_map.mpr ⟨u₀, mem_enumTuples u₀, h0⟩
  · obtain ⟨u, _, hfu⟩ := List.mem_map.mp hr
    by_cases hu : u = u₀
    · rw [hu, h0] at hfu; cases hfu; exact le_rfl
    · rw [hother u hu] at hfu; cases hfu; exact hv

/-- Sign-split maximization recovers any real `v` (positive, zero, or negative) from a unique
selected index `u₀`, even if `val u = none` for `u ≠ u₀`. -/
theorem optMaxList_readAt_eq {n k : ℕ} (u₀ : Fin k → Fin n)
    {sel val : (Fin k → Fin n) → Option ℝ} {v : ℝ}
    (hsel : ∀ u, sel u = some (if u = u₀ then 1 else 0)) (hval : val u₀ = some v) :
    optSub
      (optMaxList ((enumTuples n k).map fun u =>
        optMul (sel u) (optMul (optSg (val u)) (val u))))
      (optMaxList ((enumTuples n k).map fun u =>
        optMul (sel u) (optMul (optSub (some 1) (optSg (val u))) (optSub (some 0) (val u))))) =
    some v := by
  have hpos : optMaxList ((enumTuples n k).map fun u =>
      optMul (sel u) (optMul (optSg (val u)) (val u))) = some (max v 0) := by
    refine optMaxList_enumTuples_unique u₀ (le_max_right v 0) ?_ fun u hu => ?_
    · rw [hsel u₀, hval]
      simp only [↓reduceIte, optSg, optMul]
      by_cases h : 0 ≤ v
      · simp [realSg_of_nonneg h, max_eq_left h]
      · simp [realSg_of_not_nonneg h, max_eq_right (le_of_not_ge h)]
    · rw [hsel u]; simp [hu]
  have hneg : optMaxList ((enumTuples n k).map fun u =>
      optMul (sel u) (optMul (optSub (some 1) (optSg (val u))) (optSub (some 0) (val u)))) =
      some (max (-v) 0) := by
    refine optMaxList_enumTuples_unique u₀ (le_max_right (-v) 0) ?_ fun u hu => ?_
    · rw [hsel u₀, hval]
      simp only [↓reduceIte, optSg, optSub, optMul]
      by_cases h : 0 ≤ v
      · simp [realSg_of_nonneg h, max_eq_right (by linarith : -v ≤ 0)]
      · simp [realSg_of_not_nonneg h, max_eq_left (by linarith : 0 ≤ -v)]
    · rw [hsel u]; simp [hu]
  rw [hpos, hneg]
  simp only [optSub, Option.some.injEq]
  by_cases h : 0 ≤ v
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring

/-! ### Definition 8: Fixed-point operator `fpIter` and stabilization bound -/

/-- **Definition 8**: the `k`-th iterate `Z^{(k)}` of the fixed-point operator associated with
`F(Z, x)`. Initially `Z^{(0)} ≡ undef`, and once `Z^{(k)}(x)` becomes defined it never changes. -/
@[expose] def fpIter {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) :
    ℕ → (Fin r → Fin n) → Option ℝ
  | 0, _ => none
  | k + 1, x => optCoalesce (fpIter F k x) (F (fpIter F k) x)

@[simp] theorem fpIter_zero {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) (x : Fin r → Fin n) :
    fpIter F 0 x = none := rfl

theorem fpIter_succ {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) (k : ℕ) (x : Fin r → Fin n) :
    fpIter F (k + 1) x = optCoalesce (fpIter F k x) (F (fpIter F k) x) := rfl

/-- Once `fpIter F k x = some v`, all subsequent iterates preserve `some v`. -/
theorem fpIter_preserved {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ)
    {k : ℕ} {x : Fin r → Fin n} {v : ℝ} (h : fpIter F k x = some v) :
    ∀ j, k ≤ j → fpIter F j x = some v := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [fpIter, ih (Nat.le_add_right k d), optCoalesce]

/-- If `fpIter F k = fpIter F (k + 1)`, then `fpIter` remains constant for all `j ≥ k`. -/
theorem fpIter_eq_of_step_eq {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ)
    {k : ℕ} (h : fpIter F k = fpIter F (k + 1)) :
    ∀ j, k ≤ j → fpIter F j = fpIter F k := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    funext x
    simp only [fpIter, ih (Nat.le_add_right k d)]
    exact (congrFun h x).symm

/-- **Definition 8 (stabilization theorem)**: for every operator `F` on `r`-ary partial functions
over a finite universe of size `n`, the iteration `fpIter F` saturates within at most `n ^ r`
steps, so `fpIter F (n ^ r) = fpIter F (n ^ r + 1)`. -/
theorem fpIter_stabilizes {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) :
    fpIter F (n ^ r) = fpIter F (n ^ r + 1) := by
  let defSet (k : ℕ) : Finset (Fin r → Fin n) :=
    Finset.univ.filter fun x => (fpIter F k x).isSome
  have hSub : ∀ k, defSet k ⊆ defSet (k + 1) := by
    intro k x hx
    simp only [defSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    rw [fpIter_preserved F hv (k + 1) (Nat.le_succ k)]
    rfl
  have hStrict : ∀ k, fpIter F k ≠ fpIter F (k + 1) → (defSet k).card < (defSet (k + 1)).card := by
    intro k hne
    refine Finset.card_lt_card ⟨hSub k, ?_⟩
    intro hsub'
    apply hne
    funext x
    cases hx : fpIter F k x with
    | some v => simp [fpIter, hx, optCoalesce]
    | none =>
      cases hx1 : fpIter F (k + 1) x with
      | none => rfl
      | some v =>
        have hmem1 : x ∈ defSet (k + 1) := by
          simp [defSet, hx1]
        have hmem0 := hsub' hmem1
        simp [defSet, hx] at hmem0
  have hCardLe : ∀ k, (defSet k).card ≤ n ^ r := by
    intro k
    calc (defSet k).card ≤ (Finset.univ : Finset (Fin r → Fin n)).card := Finset.card_le_univ _
      _ = Fintype.card (Fin r → Fin n) := Finset.card_univ
      _ = n ^ r := by simp
  by_contra hne
  have hAllNe : ∀ k ≤ n ^ r, fpIter F k ≠ fpIter F (k + 1) := by
    intro k hk heq
    exact hne (by
      rw [fpIter_eq_of_step_eq F heq (n ^ r) hk,
        fpIter_eq_of_step_eq F heq (n ^ r + 1) (by omega)])
  have hGrow : ∀ k ≤ n ^ r + 1, k ≤ (defSet k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hStrict k (hAllNe k (by omega))
      omega
  have hContradict := hGrow (n ^ r + 1) le_rfl
  have hBound := hCardLe (n ^ r + 1)
  omega

/-- The saturated fixed point `Z^∞` of `F` (**Definition 8**), obtained at step `n ^ r`. -/
@[expose] def fpFixpoint {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) :
    (Fin r → Fin n) → Option ℝ :=
  fpIter F (n ^ r)

theorem fpFixpoint_apply {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) (x : Fin r → Fin n) :
    fpFixpoint F x = fpIter F (n ^ r) x := rfl

theorem fpFixpoint_eq_step {r n : ℕ}
    (F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ) (x : Fin r → Fin n) :
    fpFixpoint F x = optCoalesce (fpFixpoint F x) (F (fpFixpoint F) x) :=
  congrFun (fpIter_stabilizes F) x

/-! ### Discrete first-order formulas for characteristic terms `real(χ[φ])` -/

/-- Purely discrete first-order formulas over the discrete part `(A, P, <)` of a discrete
`ℝ`-structure, used to form characteristic number terms `real(χ[φ]) ∈ {0, 1}` in `FFP^0`. -/
inductive DiscreteFO : ℕ → Type where
  /-- Input bit predicate `P(v)` (`w[v] = true`). -/
  | bit {d} : Fin d → DiscreteFO d
  /-- Strict linear order `u < v`. -/
  | lt {d} : Fin d → Fin d → DiscreteFO d
  /-- Index equality `u = v`. -/
  | eq {d} : Fin d → Fin d → DiscreteFO d
  /-- Boolean negation. -/
  | not {d} : DiscreteFO d → DiscreteFO d
  /-- Boolean conjunction. -/
  | and {d} : DiscreteFO d → DiscreteFO d → DiscreteFO d
  /-- Boolean disjunction. -/
  | or {d} : DiscreteFO d → DiscreteFO d → DiscreteFO d
  /-- Existential quantification over the finite universe `A`. -/
  | existsVar {d} : DiscreteFO (d + 1) → DiscreteFO d
  /-- Universal quantification over the finite universe `A`. -/
  | forallVar {d} : DiscreteFO (d + 1) → DiscreteFO d
  deriving DecidableEq

/-- Boolean evaluation of a `DiscreteFO` formula on the discrete part of `DiscreteRStructure w`. -/
@[expose] def DiscreteFO.eval (w : List Bool) :
    {d : ℕ} → DiscreteFO d → (Fin d → Fin w.length) → Bool
  | _, .bit v, ρ => w[(ρ v).val]'(ρ v).isLt
  | _, .lt u v, ρ => decide ((ρ u).val < (ρ v).val)
  | _, .eq u v, ρ => decide (ρ u = ρ v)
  | _, .not φ, ρ => !(φ.eval w ρ)
  | _, .and φ ψ, ρ => φ.eval w ρ && ψ.eval w ρ
  | _, .or φ ψ, ρ => φ.eval w ρ || ψ.eval w ρ
  | _, .existsVar φ, ρ => (List.finRange w.length).any fun a => φ.eval w (Fin.snoc ρ a)
  | _, .forallVar φ, ρ => (List.finRange w.length).all fun a => φ.eval w (Fin.snoc ρ a)

@[simp] theorem DiscreteFO.eval_bit {d : ℕ} (w : List Bool) (v : Fin d) (ρ : Fin d → Fin w.length) :
    (DiscreteFO.bit v).eval w ρ = w[(ρ v).val]'(ρ v).isLt := rfl
@[simp] theorem DiscreteFO.eval_lt {d : ℕ} (w : List Bool) (u v : Fin d)
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.lt u v).eval w ρ = decide ((ρ u).val < (ρ v).val) := rfl
@[simp] theorem DiscreteFO.eval_eq {d : ℕ} (w : List Bool) (u v : Fin d)
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.eq u v).eval w ρ = decide (ρ u = ρ v) := rfl
@[simp] theorem DiscreteFO.eval_not {d : ℕ} (w : List Bool) (φ : DiscreteFO d)
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.not φ).eval w ρ = !(φ.eval w ρ) := rfl
@[simp] theorem DiscreteFO.eval_and {d : ℕ} (w : List Bool) (φ ψ : DiscreteFO d)
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.and φ ψ).eval w ρ = (φ.eval w ρ && ψ.eval w ρ) := rfl
@[simp] theorem DiscreteFO.eval_or {d : ℕ} (w : List Bool) (φ ψ : DiscreteFO d)
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.or φ ψ).eval w ρ = (φ.eval w ρ || ψ.eval w ρ) := rfl
@[simp] theorem DiscreteFO.eval_existsVar {d : ℕ} (w : List Bool) (φ : DiscreteFO (d + 1))
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.existsVar φ).eval w ρ =
      (List.finRange w.length).any fun a => φ.eval w (Fin.snoc ρ a) := rfl
@[simp] theorem DiscreteFO.eval_forallVar {d : ℕ} (w : List Bool) (φ : DiscreteFO (d + 1))
    (ρ : Fin d → Fin w.length) :
    (DiscreteFO.forallVar φ).eval w ρ =
      (List.finRange w.length).all fun a => φ.eval w (Fin.snoc ρ a) := rfl

/-- Embedding of `DiscreteFO d` into `FO0Formula discreteSig d`. -/
@[expose] def DiscreteFO.toFO0 : {d : ℕ} → DiscreteFO d → FO0Formula discreteSig d
  | _, .bit v => .rel ⟨0, by decide⟩ fun _ => .var v
  | _, .lt u v => foLt ⟨1, by decide⟩ rfl (.var u) (.var v)
  | _, .eq u v => .idxEq (.var u) (.var v)
  | _, .not φ => .not φ.toFO0
  | _, .and φ ψ => .and φ.toFO0 ψ.toFO0
  | _, .or φ ψ => .or φ.toFO0 ψ.toFO0
  | _, .existsVar φ => .existsVar φ.toFO0
  | _, .forallVar φ => .forallVar φ.toFO0

/-- `DiscreteFO.eval` agrees with `FO0Formula.eval` on `DiscreteRStructure w`. -/
theorem DiscreteFO.eval_toFO0 (w : List Bool) :
    ∀ {d : ℕ} (φ : DiscreteFO d) (ρ : Fin d → Fin w.length),
      φ.toFO0.eval (DiscreteRStructure w) ρ ↔ φ.eval w ρ = true
  | _, .bit v, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.bit v).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_rel, FO0IdxTerm.eval_var]
    exact DiscreteRStructure_relInterp_zero w (fun _ => ρ v)
  | _, .lt u v, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.lt u v).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    dsimp only [DiscreteFO.toFO0, DiscreteFO.eval]
    exact (evalFO0_foLt (hasStdOrder_discreteRStructure w) ρ' (.var u) (.var v)).trans (by
      simp only [FO0IdxTerm.eval_var, decide_eq_true_eq]; rfl)
  | _, .eq u v, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.eq u v).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_idxEq, FO0IdxTerm.eval_var,
      decide_eq_true_eq]
    rfl
  | _, .not φ, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.not φ).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_not, Bool.not_eq_true']
    rw [DiscreteFO.eval_toFO0 w φ ρ]; simp
  | _, .and φ ψ, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.and φ ψ).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_and, Bool.and_eq_true]
    rw [DiscreteFO.eval_toFO0 w φ ρ, DiscreteFO.eval_toFO0 w ψ ρ]
  | _, .or φ ψ, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.or φ ψ).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_or, Bool.or_eq_true]
    rw [DiscreteFO.eval_toFO0 w φ ρ, DiscreteFO.eval_toFO0 w ψ ρ]
  | _, .existsVar φ, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.existsVar φ).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_existsVar, List.any_eq_true,
      List.mem_finRange, true_and]
    exact exists_congr fun a => DiscreteFO.eval_toFO0 w φ (Fin.snoc ρ a)
  | _, .forallVar φ, ρ => by
    let ρ' : Fin _ → Fin (DiscreteRStructure w).size := ρ
    change (DiscreteFO.forallVar φ).toFO0.eval (DiscreteRStructure w) ρ' ↔ _
    simp only [DiscreteFO.toFO0, DiscreteFO.eval, FO0Formula.eval_forallVar, List.all_eq_true,
      List.mem_finRange, true_imp_iff]
    exact forall_congr' fun a => DiscreteFO.eval_toFO0 w φ (Fin.snoc ρ a)

/-- `DiscreteFO` constant truth. -/
@[expose] def DiscreteFO.top {d : ℕ} : DiscreteFO d :=
  .not (.existsVar (.lt (Fin.last d) (Fin.last d)))

/-- `DiscreteFO` constant falsity. -/
@[expose] def DiscreteFO.bot {d : ℕ} : DiscreteFO d := .not .top

/-- `DiscreteFO` conjunction of a list of formulas. -/
@[expose] def DiscreteFO.bigAnd {d : ℕ} : List (DiscreteFO d) → DiscreteFO d
  | [] => .top
  | [φ] => φ
  | φ :: rest => .and φ (DiscreteFO.bigAnd rest)

/-- `DiscreteFO` disjunction of a list of formulas. -/
@[expose] def DiscreteFO.bigOr {d : ℕ} : List (DiscreteFO d) → DiscreteFO d
  | [] => .bot
  | [φ] => φ
  | φ :: rest => .or φ (DiscreteFO.bigOr rest)

@[simp] theorem DiscreteFO.eval_top {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) :
    (DiscreteFO.top (d := d)).eval w ρ = true := by
  simp [DiscreteFO.top, DiscreteFO.eval]

@[simp] theorem DiscreteFO.eval_bot {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) :
    (DiscreteFO.bot (d := d)).eval w ρ = false := by
  simp [DiscreteFO.bot]

theorem DiscreteFO.eval_bigAnd {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length)
    (l : List (DiscreteFO d)) :
    (DiscreteFO.bigAnd l).eval w ρ = true ↔ ∀ φ ∈ l, φ.eval w ρ = true := by
  induction l with
  | nil => simp [DiscreteFO.bigAnd]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [DiscreteFO.bigAnd]
    | cons ψ qs =>
      simp only [DiscreteFO.bigAnd, DiscreteFO.eval, Bool.and_eq_true, ih, List.mem_cons,
        forall_eq_or_imp]

theorem DiscreteFO.eval_bigOr {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length)
    (l : List (DiscreteFO d)) :
    (DiscreteFO.bigOr l).eval w ρ = true ↔ ∃ φ ∈ l, φ.eval w ρ = true := by
  induction l with
  | nil => simp [DiscreteFO.bigOr]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [DiscreteFO.bigOr]
    | cons ψ qs =>
      simp only [DiscreteFO.bigOr, DiscreteFO.eval, Bool.or_eq_true, ih, List.mem_cons,
        exists_eq_or_imp]

/-- `DiscreteFO` formula asserting `v` is the minimum element `0` of `A`. -/
@[expose] def dfoIsMin {d : ℕ} (v : Fin d) : DiscreteFO d :=
  .forallVar (.not (.lt (Fin.last d) v.castSucc))

/-- `DiscreteFO` formula asserting `v` is the maximum element `|A| - 1` of `A`. -/
@[expose] def dfoIsMax {d : ℕ} (v : Fin d) : DiscreteFO d :=
  .forallVar (.not (.lt v.castSucc (Fin.last d)))

/-- `DiscreteFO` formula asserting `b = a + 1` in `Fin |A|`. -/
@[expose] def dfoSucc {d : ℕ} (a b : Fin d) : DiscreteFO d :=
  .and (.lt a b)
    (.forallVar (.not (.and (.lt a.castSucc (Fin.last d))
      (.lt (Fin.last d) b.castSucc))))

theorem eval_dfoIsMin {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) (v : Fin d) :
    (dfoIsMin v).eval w ρ = true ↔ (ρ v).val = 0 := by
  simp only [dfoIsMin, DiscreteFO.eval, List.all_eq_true, List.mem_finRange, true_imp_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, Fin.snoc_last, Fin.snoc_castSucc, not_lt]
  constructor
  · intro h
    have h0 : (ρ v).val ≤ 0 := h ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ v).isLt⟩
    omega
  · intro hv a; omega

theorem eval_dfoIsMax {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) (v : Fin d) :
    (dfoIsMax v).eval w ρ = true ↔ (ρ v).val + 1 = w.length := by
  simp only [dfoIsMax, DiscreteFO.eval, List.all_eq_true, List.mem_finRange, true_imp_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, Fin.snoc_last, Fin.snoc_castSucc, not_lt]
  constructor
  · intro h
    have hlt := (ρ v).isLt
    have hmax : w.length - 1 ≤ (ρ v).val := h ⟨w.length - 1, by omega⟩
    omega
  · intro hv a; have := a.isLt; omega

theorem eval_dfoSucc {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) (a b : Fin d) :
    (dfoSucc a b).eval w ρ = true ↔ (ρ b).val = (ρ a).val + 1 := by
  simp only [dfoSucc, DiscreteFO.eval, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_imp_iff, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Fin.snoc_castSucc, Fin.snoc_last, not_lt]
  constructor
  · rintro ⟨hlt, hmid⟩
    by_contra hne
    have h1 : (ρ a).val + 1 < (ρ b).val := by omega
    have hlt_w : (ρ a).val + 1 < w.length := lt_trans h1 (ρ b).isLt
    rcases hmid ⟨(ρ a).val + 1, hlt_w⟩ with hle | hge
    · have hle' : (ρ a).val + 1 ≤ (ρ a).val := hle; omega
    · have hge' : (ρ b).val ≤ (ρ a).val + 1 := hge; omega
  · intro heq
    refine ⟨by omega, fun c => ?_⟩
    by_cases h : c.val ≤ (ρ a).val
    · left; exact h
    · right; omega

private theorem tupleVal_eq_zero_iff' {n m : ℕ} (u : Fin m → Fin n) :
    tupleVal u = 0 ↔ ∀ i : Fin m, (u i).val = 0 := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (u 0).isLt
    have hpow : 0 < n ^ m' := Nat.pow_pos hn
    simp only [tupleVal_succ, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      show n ^ m' ≠ 0 by omega, or_false, ih (Fin.tail u)]
    constructor
    · rintro ⟨ht, h0⟩ i
      refine Fin.cases h0 (fun i' => ht i') i
    · intro h; exact ⟨fun i' => h i'.succ, h 0⟩

private theorem tupleVal_eq_max_iff' {n m : ℕ} (u : Fin m → Fin n) :
    tupleVal u + 1 = n ^ m ↔ ∀ i : Fin m, (u i).val + 1 = n := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (u 0).isLt
    have hlt : tupleVal (Fin.tail u) < n ^ m' := tupleVal_lt _
    have h0lt : (u 0).val < n := (u 0).isLt
    simp only [tupleVal_succ]
    rw [pow_succ']
    constructor
    · intro heq i
      have h0 : (u 0).val + 1 = n := by
        by_contra hne
        have hle : (u 0).val + 2 ≤ n := by omega
        have hmul := Nat.mul_le_mul_right (n ^ m') hle
        nlinarith
      have htail : tupleVal (Fin.tail u) + 1 = n ^ m' := by
        have : n * n ^ m' = ((u 0).val + 1) * n ^ m' := by rw [h0]
        nlinarith
      refine Fin.cases h0 (fun i' => (ih (Fin.tail u)).mp htail i') i
    · intro h
      have h0 := h 0
      have htail := (ih (Fin.tail u)).mpr (fun i' => h i'.succ)
      have : n * n ^ m' = ((u 0).val + 1) * n ^ m' := by rw [h0]
      nlinarith

/-- `DiscreteFO` formula asserting `tupleVal u = 0`. -/
@[expose] def dfoTupleIsMin {d m : ℕ} (u : Fin m → Fin d) : DiscreteFO d :=
  DiscreteFO.bigAnd ((List.finRange m).map fun i => dfoIsMin (u i))

/-- `DiscreteFO` formula asserting `tupleVal b = tupleVal a + 1` in base `|A|`. -/
@[expose] def dfoTupleSucc {d m : ℕ} : (Fin m → Fin d) → (Fin m → Fin d) → DiscreteFO d :=
  match m with
  | 0 => fun _ _ => .bot
  | m' + 1 => fun a b =>
    .or
      (.and (.eq (a 0) (b 0)) (dfoTupleSucc (fun i => a i.succ) (fun i => b i.succ)))
      (.and (dfoSucc (a 0) (b 0))
        (.and (DiscreteFO.bigAnd ((List.finRange m').map fun i => dfoIsMax (a i.succ)))
          (DiscreteFO.bigAnd ((List.finRange m').map fun i => dfoIsMin (b i.succ)))))

theorem eval_dfoTupleIsMin {d m : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length)
    (u : Fin m → Fin d) :
    (dfoTupleIsMin u).eval w ρ = true ↔ tupleVal (fun i => ρ (u i)) = 0 := by
  simp only [dfoTupleIsMin, DiscreteFO.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, eval_dfoIsMin]
  exact (tupleVal_eq_zero_iff' (fun i => ρ (u i))).symm

theorem eval_dfoTupleSucc {d m : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length)
    (a b : Fin m → Fin d) :
    (dfoTupleSucc a b).eval w ρ = true ↔
      tupleVal (fun i => ρ (b i)) = tupleVal (fun i => ρ (a i)) + 1 := by
  induction m with
  | zero => simp [dfoTupleSucc]
  | succ m' ih =>
    simp only [dfoTupleSucc, DiscreteFO.eval, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      ih, eval_dfoSucc, DiscreteFO.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, eval_dfoIsMax, eval_dfoIsMin]
    have hta : tupleVal (fun i => ρ (a i)) =
        (ρ (a 0)).val * w.length ^ m' + tupleVal (fun i : Fin m' => ρ (a i.succ)) := by
      rw [tupleVal_succ, Nat.add_comm]; rfl
    have htb : tupleVal (fun i => ρ (b i)) =
        (ρ (b 0)).val * w.length ^ m' + tupleVal (fun i : Fin m' => ρ (b i.succ)) := by
      rw [tupleVal_succ, Nat.add_comm]; rfl
    have ha_lt := tupleVal_lt (fun i : Fin m' => ρ (a i.succ))
    have hb_lt := tupleVal_lt (fun i : Fin m' => ρ (b i.succ))
    have hmax_iff : (∀ i : Fin m', (ρ (a i.succ)).val + 1 = w.length) ↔
        tupleVal (fun i : Fin m' => ρ (a i.succ)) + 1 = w.length ^ m' :=
      (tupleVal_eq_max_iff' (fun i : Fin m' => ρ (a i.succ))).symm
    have hmin_iff : (∀ i : Fin m', (ρ (b i.succ)).val = 0) ↔
        tupleVal (fun i : Fin m' => ρ (b i.succ)) = 0 :=
      (tupleVal_eq_zero_iff' (fun i : Fin m' => ρ (b i.succ))).symm
    rw [hmax_iff, hmin_iff, hta, htb]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨h0, hmax, hmin⟩)
      · rw [h0, htail]; omega
      · rw [h0, hmin, Nat.add_mul, one_mul]; omega
    · intro heq
      by_cases h0 : (ρ (a 0)).val = (ρ (b 0)).val
      · left; exact ⟨Fin.ext h0, by rw [h0] at heq; linarith⟩
      · right
        have hlt : (ρ (a 0)).val < (ρ (b 0)).val := by
          by_contra hge
          have h1 : (ρ (b 0)).val + 1 ≤ (ρ (a 0)).val := by omega
          have hmul := Nat.mul_le_mul_right (w.length ^ m') h1
          linarith
        have hsucc : (ρ (b 0)).val = (ρ (a 0)).val + 1 := by
          by_contra hne
          have h2 : (ρ (a 0)).val + 2 ≤ (ρ (b 0)).val := by omega
          have hmul := Nat.mul_le_mul_right (w.length ^ m') h2
          linarith
        rw [hsucc, Nat.add_mul, one_mul] at heq
        exact ⟨hsucc, by omega, by omega⟩

/-- `DiscreteFO` sentence asserting `w = []`. -/
@[expose] def dfoIsEmpty {d : ℕ} : DiscreteFO d :=
  .not (.existsVar .top)

/-- `DiscreteFO` sentence asserting `w = [false]`. -/
@[expose] def dfoIsSingle0 {d : ℕ} : DiscreteFO d :=
  .and (.existsVar (.forallVar (.eq (⟨d, by omega⟩ : Fin (d + 1 + 1)) (Fin.last (d + 1)))))
    (.forallVar (.not (.bit (Fin.last d))))

/-- `DiscreteFO` sentence asserting `w = [true]`. -/
@[expose] def dfoIsSingle1 {d : ℕ} : DiscreteFO d :=
  .and (.existsVar (.forallVar (.eq (⟨d, by omega⟩ : Fin (d + 1 + 1)) (Fin.last (d + 1)))))
    (.forallVar (.bit (Fin.last d)))

/-- `DiscreteFO` sentence asserting `2 ≤ w.length`. -/
@[expose] def dfoHasTwo {d : ℕ} : DiscreteFO d :=
  .existsVar (.existsVar (.lt (⟨d, by omega⟩ : Fin (d + 1 + 1)) (Fin.last (d + 1))))

theorem eval_dfoIsEmpty {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) :
    (dfoIsEmpty (d := d)).eval w ρ = true ↔ w = [] := by
  simp only [dfoIsEmpty, DiscreteFO.eval, DiscreteFO.eval_top, Bool.not_eq_true',
    List.any_eq_false, List.mem_finRange, true_imp_iff]
  cases w with
  | nil => simp
  | cons b t =>
    simp only [reduceCtorEq, iff_false, not_forall]
    exact ⟨⟨0, by simp⟩, by simp⟩

private theorem fin_snoc_snoc_prev {d n : ℕ} (ρ : Fin d → Fin n) (a b : Fin n) :
    Fin.snoc (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) ρ a) b
      (⟨d, by omega⟩ : Fin (d + 1 + 1)) = a := by
  have h1 : (⟨d, by omega⟩ : Fin (d + 1 + 1)) = (Fin.last d).castSucc := rfl
  rw [h1, Fin.snoc_castSucc, Fin.snoc_last]

theorem eval_dfoIsSingle0 {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) :
    (dfoIsSingle0 (d := d)).eval w ρ = true ↔ w = [false] := by
  simp only [dfoIsSingle0, DiscreteFO.eval, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true, List.mem_finRange, true_and, true_imp_iff, decide_eq_true_eq,
    Bool.not_eq_true', Fin.snoc_last, fin_snoc_snoc_prev]
  cases w with
  | nil => simp
  | cons b t =>
    cases t with
    | nil =>
      cases b
      · refine ⟨fun _ => rfl, fun _ => ⟨⟨⟨0, by simp⟩, fun a => by fin_cases a; rfl⟩,
          fun a => by fin_cases a; rfl⟩⟩
      · simp only [List.cons.injEq, Bool.true_eq_false, and_true, iff_false, not_and]
        intro _ h; have h0 := h ⟨0, by simp⟩; simp at h0
    | cons b2 t2 =>
      simp only [List.cons.injEq, reduceCtorEq, and_false, iff_false, not_and]
      rintro ⟨a, ha⟩ _
      have h0 := ha ⟨0, by simp⟩
      have h1 := ha ⟨1, by simp⟩
      have := h0.symm.trans h1
      simp at this

theorem eval_dfoIsSingle1 {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) :
    (dfoIsSingle1 (d := d)).eval w ρ = true ↔ w = [true] := by
  simp only [dfoIsSingle1, DiscreteFO.eval, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true, List.mem_finRange, true_and, true_imp_iff, decide_eq_true_eq, Fin.snoc_last,
    fin_snoc_snoc_prev]
  cases w with
  | nil => simp
  | cons b t =>
    cases t with
    | nil =>
      cases b
      · simp only [List.cons.injEq, Bool.false_eq_true, and_true, iff_false, not_and]
        intro _ h; have h0 := h ⟨0, by simp⟩; simp at h0
      · refine ⟨fun _ => rfl, fun _ => ⟨⟨⟨0, by simp⟩, fun a => by fin_cases a; rfl⟩,
          fun a => by fin_cases a; rfl⟩⟩
    | cons b2 t2 =>
      simp only [List.cons.injEq, reduceCtorEq, and_false, iff_false, not_and]
      rintro ⟨a, ha⟩ _
      have h0 := ha ⟨0, by simp⟩
      have h1 := ha ⟨1, by simp⟩
      have := h0.symm.trans h1
      simp at this

theorem eval_dfoHasTwo {d : ℕ} (w : List Bool) (ρ : Fin d → Fin w.length) :
    (dfoHasTwo (d := d)).eval w ρ = true ↔ 2 ≤ w.length := by
  simp only [dfoHasTwo, DiscreteFO.eval, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, Fin.snoc_last, fin_snoc_snoc_prev]
  constructor
  · rintro ⟨a, b, hlt⟩; have := b.isLt; omega
  · intro hw; exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

/-! ### Definition 9: Functional fixed-point logic `FFP^0` and `FP^0` -/

/-- Partial real-function environment for bound fixed-point variables of arities `γ : List ℕ`
over a finite universe of size `n`. -/
inductive FFP0Env (n : ℕ) : List ℕ → Type where
  /-- Empty environment. -/
  | nil : FFP0Env n []
  /-- Extend environment by a partial `r`-ary real function. -/
  | cons {r : ℕ} {γ : List ℕ} : ((Fin r → Fin n) → Option ℝ) → FFP0Env n γ → FFP0Env n (r :: γ)

/-- Look up the `idx`-th bound fixed-point function in `FFP0Env n γ`. -/
@[expose] def FFP0Env.get {n : ℕ} :
    {γ : List ℕ} → FFP0Env n γ → (idx : Fin γ.length) → (Fin (γ[idx.val]'idx.isLt) → Fin n) →
      Option ℝ
  | _ :: _, .cons f _, ⟨0, _⟩ => f
  | _ :: _, .cons _ env, ⟨i + 1, hi⟩ => env.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem FFP0Env.get_zero {n r : ℕ} {γ : List ℕ}
    (f : (Fin r → Fin n) → Option ℝ) (env : FFP0Env n γ) :
    (FFP0Env.cons f env).get ⟨0, Nat.zero_lt_succ _⟩ = f := rfl

@[simp] theorem FFP0Env.get_succ {n r : ℕ} {γ : List ℕ}
    (f : (Fin r → Fin n) → Option ℝ) (env : FFP0Env n γ) (i : ℕ) (hi : i + 1 < (r :: γ).length) :
    (FFP0Env.cons f env).get ⟨i + 1, hi⟩ = env.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := rfl

/-- **Definition 9**: Terms of functional fixed-point logic `FFP^0` on ranked discrete
`ℝ`-structures, closed under rational constants, the ranking function `rank : A → ℝ`, discrete
characteristic functions `real(χ[φ])`, partial arithmetic (`+`, `-`, `*`, `/`, `sg`),
maximization (`maxOver`), and iterative fixed points (`fixpoint`). -/
inductive FFP0Term : List ℕ → ℕ → Type where
  /-- Rational constant `q ∈ ℚ`. -/
  | rat {γ d} : ℚ → FFP0Term γ d
  /-- Ranking function `real(v) = (v.val : ℝ)` on a ranked discrete `ℝ`-structure. -/
  | rank {γ d} : Fin d → FFP0Term γ d
  /-- Characteristic value `real(χ[φ]) ∈ {0, 1}` of a discrete first-order formula `φ`. -/
  | chi {γ d} : DiscreteFO d → FFP0Term γ d
  /-- Partial addition. -/
  | add {γ d} : FFP0Term γ d → FFP0Term γ d → FFP0Term γ d
  /-- Partial subtraction. -/
  | sub {γ d} : FFP0Term γ d → FFP0Term γ d → FFP0Term γ d
  /-- Partial multiplication (`0 * undef = 0`). -/
  | mul {γ d} : FFP0Term γ d → FFP0Term γ d → FFP0Term γ d
  /-- Partial division (`0 / undef = 0`, `x / 0 = undef`). -/
  | div {γ d} : FFP0Term γ d → FFP0Term γ d → FFP0Term γ d
  /-- Partial sign function (`sg(x) = 1` if `0 ≤ x` else `0`). -/
  | sg {γ d} : FFP0Term γ d → FFP0Term γ d
  /-- Maximization `max_{s ∈ A^k} body(ρ, s)` over `k` fresh index variables. -/
  | maxOver {γ d} (k : ℕ) : FFP0Term γ (d + k) → FFP0Term γ d
  /-- Application of a bound fixed-point function symbol `Z_idx` to index variables `args`. -/
  | fpApp {γ d} (idx : Fin γ.length) (args : Fin (γ[idx.val]'idx.isLt) → Fin d) : FFP0Term γ d
  /-- Fixed-point term `Z^∞(args)` where `Z` has arity `r` and defining body `body(Z, ρ, x)`. -/
  | fixpoint {γ d} (r : ℕ) (body : FFP0Term (r :: γ) (d + r)) (args : Fin r → Fin d) : FFP0Term γ d

/-- Partial real evaluation of an `FFP0Term` on the ranked discrete `ℝ`-structure for `w`. -/
@[expose] noncomputable def FFP0Term.eval (w : List Bool) :
    {γ : List ℕ} → {d : ℕ} → FFP0Term γ d → FFP0Env w.length γ → (Fin d → Fin w.length) → Option ℝ
  | _, _, .rat q, _, _ => some (q : ℝ)
  | _, _, .rank v, _, ρ => some ((ρ v).val : ℝ)
  | _, _, .chi φ, _, ρ => some (if φ.eval w ρ then 1 else 0)
  | _, _, .add a b, env, ρ => optAdd (a.eval w env ρ) (b.eval w env ρ)
  | _, _, .sub a b, env, ρ => optSub (a.eval w env ρ) (b.eval w env ρ)
  | _, _, .mul a b, env, ρ => optMul (a.eval w env ρ) (b.eval w env ρ)
  | _, _, .div a b, env, ρ => optDiv (a.eval w env ρ) (b.eval w env ρ)
  | _, _, .sg a, env, ρ => optSg (a.eval w env ρ)
  | _, _, .maxOver k body, env, ρ =>
    optMaxList ((enumTuples w.length k).map fun s => body.eval w env (Fin.append ρ s))
  | _, _, .fpApp idx args, env, ρ => env.get idx (fun i => ρ (args i))
  | _, _, .fixpoint _ body args, env, ρ =>
    fpFixpoint (fun Z x => body.eval w (.cons Z env) (Fin.append ρ x)) (fun i => ρ (args i))

@[simp] theorem FFP0Term.eval_rat {γ : List ℕ} {d : ℕ} (w : List Bool) (q : ℚ)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.rat q).eval w env ρ = some (q : ℝ) := rfl
@[simp] theorem FFP0Term.eval_rank {γ : List ℕ} {d : ℕ} (w : List Bool) (v : Fin d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.rank v).eval w env ρ = some ((ρ v).val : ℝ) := rfl
@[simp] theorem FFP0Term.eval_chi {γ : List ℕ} {d : ℕ} (w : List Bool) (φ : DiscreteFO d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.chi φ).eval w env ρ = some (if φ.eval w ρ then 1 else 0) := rfl
@[simp] theorem FFP0Term.eval_add {γ : List ℕ} {d : ℕ} (w : List Bool) (a b : FFP0Term γ d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.add a b).eval w env ρ = optAdd (a.eval w env ρ) (b.eval w env ρ) := rfl
@[simp] theorem FFP0Term.eval_sub {γ : List ℕ} {d : ℕ} (w : List Bool) (a b : FFP0Term γ d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.sub a b).eval w env ρ = optSub (a.eval w env ρ) (b.eval w env ρ) := rfl
@[simp] theorem FFP0Term.eval_mul {γ : List ℕ} {d : ℕ} (w : List Bool) (a b : FFP0Term γ d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.mul a b).eval w env ρ = optMul (a.eval w env ρ) (b.eval w env ρ) := rfl
@[simp] theorem FFP0Term.eval_div {γ : List ℕ} {d : ℕ} (w : List Bool) (a b : FFP0Term γ d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.div a b).eval w env ρ = optDiv (a.eval w env ρ) (b.eval w env ρ) := rfl
@[simp] theorem FFP0Term.eval_sg {γ : List ℕ} {d : ℕ} (w : List Bool) (a : FFP0Term γ d)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.sg a).eval w env ρ = optSg (a.eval w env ρ) := rfl
@[simp] theorem FFP0Term.eval_maxOver {γ : List ℕ} {d : ℕ} (w : List Bool) (k : ℕ)
    (body : FFP0Term γ (d + k)) (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (FFP0Term.maxOver k body).eval w env ρ =
      optMaxList ((enumTuples w.length k).map fun s => body.eval w env (Fin.append ρ s)) := rfl
@[simp] theorem FFP0Term.eval_fpApp {γ : List ℕ} {d : ℕ} (w : List Bool) (idx : Fin γ.length)
    (args : Fin (γ[idx.val]'idx.isLt) → Fin d) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) :
    (FFP0Term.fpApp idx args).eval w env ρ = env.get idx (fun i => ρ (args i)) := rfl
@[simp] theorem FFP0Term.eval_fixpoint {γ : List ℕ} {d : ℕ} (w : List Bool) (r : ℕ)
    (body : FFP0Term (r :: γ) (d + r)) (args : Fin r → Fin d) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) :
    (FFP0Term.fixpoint r body args).eval w env ρ =
      fpFixpoint (fun Z x => body.eval w (.cons Z env) (Fin.append ρ x))
        (fun i => ρ (args i)) := rfl

/-- **Definition 9 (`FFP^0`)**: partial real-valued functions on ranked discrete `ℝ`-structures
definable by a closed `FFP^0` term. -/
@[expose] def FFP0 : Set (List Bool → Option ℝ) :=
  {f | ∃ t : FFP0Term [] 0, ∀ w : List Bool, t.eval w .nil Fin.elim0 = f w}

/-- Total real-valued functions on ranked discrete `ℝ`-structures definable in `FFP^0`. -/
@[expose] def FFP0Total : Set (List Bool → ℝ) :=
  {f | (fun w => some (f w)) ∈ FFP0}

/-- **Definition 9 (`FP^0`)**: decision problems on `{0, 1}^*` whose characteristic functions
(`w ↦ 1` if `w ∈ L` else `0`) are definable in `FFP^0`. -/
@[expose] def FP0 : Set (Set (List Bool)) :=
  {L | ∃ t : FFP0Term [] 0, ∀ w : List Bool,
    (w ∈ L → t.eval w .nil Fin.elim0 = some 1) ∧
    (w ∉ L → t.eval w .nil Fin.elim0 = some 0)}

/-! ### Polynomial-time computable functions in the constant-free BSS model (`P_R^0`) -/

/-- Partial real-valued output of an oracle-free `RationalBSSMachine` run deterministically
(with empty witness `[]`) for `T` steps: `some (regs 0)` if halted accepting, `none` otherwise. -/
@[expose] noncomputable def BSSMachine.outputAt (M : RealBSSMachine) (y : List ℝ) (T : ℕ) :
    Option ℝ :=
  let cfg := M.run ∅ y [] T
  match cfg.halted with
  | some true => some (cfg.regs 0)
  | _ => none

/-- Output when halted accepting at step `T`. -/
theorem BSSMachine.outputAt_of_halted_true {M : RealBSSMachine} {y : List ℝ} {T : ℕ}
    (h : (M.run ∅ y [] T).halted = some true) :
    M.outputAt y T = some ((M.run ∅ y [] T).regs 0) := by
  unfold BSSMachine.outputAt; dsimp only; rw [h]

/-- Output when halted rejecting at step `T`. -/
theorem BSSMachine.outputAt_of_halted_false {M : RealBSSMachine} {y : List ℝ} {T : ℕ}
    (h : (M.run ∅ y [] T).halted = some false) :
    M.outputAt y T = none := by
  unfold BSSMachine.outputAt; dsimp only; rw [h]

/-- Output when not yet halted at step `T`. -/
theorem BSSMachine.outputAt_of_halted_none {M : RealBSSMachine} {y : List ℝ} {T : ℕ}
    (h : (M.run ∅ y [] T).halted = none) :
    M.outputAt y T = none := by
  unfold BSSMachine.outputAt; dsimp only; rw [h]

/-- Partial real-valued functions `List Bool → Option ℝ` computable in polynomial time by an
oracle-free constant-free (`ℚ`-constant) BSS machine (halting on every input within `p(|w|)` steps,
outputting `some (regs 0)` when accepting and `none` when rejecting). -/
@[expose] def PolyTimeBSSPartialFunc : Set (List Bool → Option ℝ) :=
  {f | ∃ (M : RationalBSSMachine) (_ : M.IsOracleFree) (p : Polynomial ℕ),
    ∀ w : List Bool,
      (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted.isSome ∧
      M.toReal.outputAt (bitsToReals w) (p.eval w.length) = f w}

/-- Total real-valued functions `List Bool → ℝ` computable in polynomial time by an oracle-free
constant-free (`ℚ`-constant) BSS machine. -/
@[expose] def PolyTimeBSSFunc : Set (List Bool → ℝ) :=
  {f | (fun w => some (f w)) ∈ PolyTimeBSSPartialFunc}

/-- Helper: every deterministic run of an oracle-free `RationalBSSMachine` on a bitstring input
produces rational values in all registers and tape cells. -/
theorem deterministic_rationalBSS_values_rat (M : RationalBSSMachine) (hfree : M.IsOracleFree)
    (w : List Bool) (k : ℕ) :
    (∀ r : ℕ, ∃ q : ℚ, (M.toReal.run ∅ (bitsToReals w) [] k).regs r = (q : ℝ)) ∧
    (∀ h : ℕ, ∃ q : ℚ, (M.toReal.run ∅ (bitsToReals w) [] k).tape h = (q : ℝ)) := by
  induction k with
  | zero =>
    constructor
    · intro r; exact ⟨0, by simp [BSSMachine.run_zero]⟩
    · intro h
      rw [BSSMachine.run_zero, BSSConfig.init_tape_apply]
      split_ifs with h0 hlt
      · exact ⟨w.length, by simp⟩
      · rw [bitsToReals_getElem w hlt]
        have hlt' : h - 1 < w.length := by simpa [length_bitsToReals] using hlt
        cases w[h - 1]
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨ihR, ihT⟩ := ih
    rw [BSSMachine.run_succ]
    set cfg := M.toReal.run ∅ (bitsToReals w) [] k
    cases hhalt : cfg.halted with
    | some b =>
      rw [BSSMachine.step_of_halted hhalt]
      exact ⟨ihR, ihT⟩
    | none =>
      cases hcode : M.code[cfg.pc]? with
      | none =>
        have hnone : M.toReal.code[cfg.pc]? = none := by
          rw [BSSMachine.toReal_code_getElem?, hcode]; rfl
        rw [BSSMachine.step_of_none hhalt hnone]
        exact ⟨ihR, ihT⟩
      | some inst =>
        have hsome : M.toReal.code[cfg.pc]? = some (inst.map ((↑) : ℚ → ℝ)) := by
          rw [BSSMachine.toReal_code_getElem?, hcode]; rfl
        have hifree := hfree inst (List.mem_of_getElem? hcode)
        cases inst with
        | const r c next =>
          rw [BSSMachine.step_const hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = r
          · subst h; exact ⟨c, by simp⟩
          · simpa [Function.update_of_ne h] using ihR r'
        | copy d s next =>
          rw [BSSMachine.step_copy hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = d
          · subst h; simpa using ihR s
          · simpa [Function.update_of_ne h] using ihR r'
        | add d a b next =>
          rw [BSSMachine.step_add hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = d
          · subst h
            obtain ⟨qa, hqa⟩ := ihR a
            obtain ⟨qb, hqb⟩ := ihR b
            exact ⟨qa + qb, by simp [hqa, hqb]⟩
          · simpa [Function.update_of_ne h] using ihR r'
        | sub d a b next =>
          rw [BSSMachine.step_sub hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = d
          · subst h
            obtain ⟨qa, hqa⟩ := ihR a
            obtain ⟨qb, hqb⟩ := ihR b
            exact ⟨qa - qb, by simp [hqa, hqb]⟩
          · simpa [Function.update_of_ne h] using ihR r'
        | mul d a b next =>
          rw [BSSMachine.step_mul hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = d
          · subst h
            obtain ⟨qa, hqa⟩ := ihR a
            obtain ⟨qb, hqb⟩ := ihR b
            exact ⟨qa * qb, by simp [hqa, hqb]⟩
          · simpa [Function.update_of_ne h] using ihR r'
        | div d a b next =>
          rw [BSSMachine.step_div hhalt (by simpa using hsome)]
          split_ifs with hb0
          · exact ⟨ihR, ihT⟩
          · refine ⟨fun r' => ?_, ihT⟩
            by_cases h : r' = d
            · subst h
              obtain ⟨qa, hqa⟩ := ihR a
              obtain ⟨qb, hqb⟩ := ihR b
              exact ⟨qa / qb, by simp [hqa, hqb]⟩
            · simpa [Function.update_of_ne h] using ihR r'
        | load r next =>
          rw [BSSMachine.step_load hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = r
          · subst h; simpa using ihT cfg.head
          · simpa [Function.update_of_ne h] using ihR r'
        | loadWitness r next =>
          rw [BSSMachine.step_loadWitness hhalt (by simpa using hsome)]
          refine ⟨fun r' => ?_, ihT⟩
          by_cases h : r' = r
          · subst h
            have hwit : cfg.wit cfg.head = 0 := by
              rw [BSSMachine.run_wit M.toReal ∅ (bitsToReals w) [] k]
              exact BSSConfig.init_wit_of_ge (bitsToReals w) [] (Nat.zero_le _)
            exact ⟨0, by simp [hwit]⟩
          · simpa [Function.update_of_ne h] using ihR r'
        | store r next =>
          rw [BSSMachine.step_store hhalt (by simpa using hsome)]
          refine ⟨ihR, fun h' => ?_⟩
          by_cases h : h' = cfg.head
          · subst h; simpa using ihR r
          · simpa [Function.update_of_ne h] using ihT h'
        | moveLeft _ =>
          rw [BSSMachine.step_moveLeft hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | moveRight _ =>
          rw [BSSMachine.step_moveRight hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | branchGe _ _ _ =>
          rw [BSSMachine.step_branchGe hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | queryClear _ =>
          rw [BSSMachine.step_queryClear hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | queryPush _ _ =>
          rw [BSSMachine.step_queryPush hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | accept =>
          rw [BSSMachine.step_accept hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | reject =>
          rw [BSSMachine.step_reject hhalt (by simpa using hsome)]; exact ⟨ihR, ihT⟩
        | queryOracle _ _ => exact False.elim hifree

end Papers.arxiv_2502_00680
