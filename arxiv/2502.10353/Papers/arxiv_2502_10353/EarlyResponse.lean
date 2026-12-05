module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10353.Defs

/-!
# Early Response Monotonicity (`arXiv:2502.10353v3`, Proposition 1)

This module formalizes Proposition 1 (`prop:early-response`, `sections/model.tex` Section 3.2 and
`appendix/early_response_proof.tex`) showing that offline menus incentivize early patient response
under standard Lean axioms:

1. **Repositioned arrival order**: `arrivalOrderAt σ i t` removes patient $i$ from `permList σ` and
   reinserts $i$ at position $t$, together with the induced permutation `insertAtPerm σ i t`
   satisfying `permList (insertAtPerm σ i t) = arrivalOrderAt σ i t`.
2. **Trajectory prefix coupling and monotone capacity depletion**: for $t \le t'$, the prefix
   entering position $t$ coincides under `arrivalOrderAt σ i t` and `arrivalOrderAt σ i t'`, so
   provider capacities are weakly lower and patient $i$'s feasible option set is weakly smaller at
   position $t'$ than at position $t$.
3. **Early-response monotonicity**: pointwise utility monotonicity (`prop_early_response_pointwise`)
   and expected utility monotonicity (`prop_early_response`) for any permutation distribution
   $\mathcal{D}$.

## Source correspondence

* `sections/model.tex`, lines 101–118 (`\label{prop:early-response}`) and
  `appendix/early_response_proof.tex`, lines 1–38 (`\label{app:early_response_proof}`) in
  `arXiv:2502.10353v3`.
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

/-! ## Section 1: Repositioned Arrival Orders -/

private theorem insertIdx_eq_take_drop {α : Type*} :
    ∀ (l : List α) (n : ℕ) (a : α), n ≤ l.length →
      l.insertIdx n a = l.take n ++ a :: l.drop n
  | [], 0, a, _ => rfl
  | [], _ + 1, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | x :: xs, n + 1, a, h => by
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      exact congrArg (x :: ·) (insertIdx_eq_take_drop xs n a h)

/-- Arrival list obtained from permutation $\sigma$ by moving patient $i$ to position $t$ while
preserving the relative order of all other patients. -/
def arrivalOrderAt {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) : List (Fin N) :=
  ((permList σ).erase i).insertIdx t.1 i

theorem arrivalOrderAt_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    arrivalOrderAt σ i t = ((permList σ).erase i).insertIdx t.1 i := by
  unfold arrivalOrderAt; rfl

private theorem length_erase_permList {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ((permList σ).erase i).length = N - 1 := by
  rw [List.length_erase_of_mem (mem_permList σ i), length_permList]

private theorem fin_val_le_length_erase_permList {N : ℕ} (σ : Equiv.Perm (Fin N))
    (i : Fin N) (t : Fin N) : t.1 ≤ ((permList σ).erase i).length := by
  rw [length_erase_permList]
  omega

/-- Splitting `arrivalOrderAt σ i t` at position $t$ into its prefix of length $t$, patient $i$,
and the remaining suffix. -/
theorem arrivalOrderAt_split {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    arrivalOrderAt σ i t =
      ((permList σ).erase i).take t.1 ++ i :: ((permList σ).erase i).drop t.1 := by
  rw [arrivalOrderAt_def]
  exact insertIdx_eq_take_drop ((permList σ).erase i) t.1 i
    (fin_val_le_length_erase_permList σ i t)

@[simp]
theorem length_arrivalOrderAt {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    (arrivalOrderAt σ i t).length = N := by
  have hle := fin_val_le_length_erase_permList σ i t
  have hlen := length_erase_permList σ i
  rw [arrivalOrderAt_split, List.length_append, List.length_cons, List.length_take,
    List.length_drop, Nat.min_eq_left hle]
  omega

theorem nodup_arrivalOrderAt {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    (arrivalOrderAt σ i t).Nodup := by
  have hnd : ((permList σ).erase i).Nodup := (nodup_permList σ).erase i
  have hnotMem : i ∉ (permList σ).erase i := by
    intro hmem
    have hnd_orig := nodup_permList σ
    have hcount := (List.nodup_iff_count_le_one.mp hnd_orig) i
    have hcount_erase : ((permList σ).erase i).count i = (permList σ).count i - 1 := by
      simp [List.count_erase_self]
    have hpos : 0 < ((permList σ).erase i).count i := List.count_pos_iff.mpr hmem
    omega
  rw [arrivalOrderAt_split]
  have hsplit : ((permList σ).erase i).take t.1 ++ ((permList σ).erase i).drop t.1 =
      (permList σ).erase i := List.take_append_drop t.1 _
  have hnd_app : (((permList σ).erase i).take t.1 ++ ((permList σ).erase i).drop t.1).Nodup := by
    rw [hsplit]; exact hnd
  rw [List.nodup_append] at hnd_app ⊢
  refine ⟨hnd_app.1, List.nodup_cons.mpr ⟨?_, hnd_app.2.1⟩, ?_⟩
  · intro hi
    exact hnotMem (hsplit ▸ List.mem_append_right _ hi)
  · intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · intro hEq
      subst hEq
      exact hnotMem (hsplit ▸ List.mem_append_left _ ha)
    · exact hnd_app.2.2 a ha b hb'

theorem mem_arrivalOrderAt {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N)
    (j : Fin N) : j ∈ arrivalOrderAt σ i t := by
  rw [arrivalOrderAt_split]
  by_cases hji : j = i
  · subst hji
    exact List.mem_append_right _ List.mem_cons_self
  · have hj_erase : j ∈ (permList σ).erase i :=
      (List.mem_erase_of_ne hji).mpr (mem_permList σ j)
    have hsplit : ((permList σ).erase i).take t.1 ++ ((permList σ).erase i).drop t.1 =
        (permList σ).erase i := List.take_append_drop t.1 _
    rw [← hsplit, List.mem_append] at hj_erase
    rcases hj_erase with hL | hR
    · exact List.mem_append_left _ hL
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)

theorem take_arrivalOrderAt {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    (arrivalOrderAt σ i t).take t.1 = ((permList σ).erase i).take t.1 := by
  have hlen : (((permList σ).erase i).take t.1).length = t.1 := by
    rw [List.length_take, Nat.min_eq_left (fin_val_le_length_erase_permList σ i t)]
  rw [arrivalOrderAt_split, List.take_append_of_le_length (le_of_eq hlen.symm),
    List.take_of_length_le (le_of_eq hlen)]

theorem getElem?_arrivalOrderAt {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    (arrivalOrderAt σ i t)[t.1]? = some i := by
  have hlen : (((permList σ).erase i).take t.1).length = t.1 := by
    rw [List.length_take, Nat.min_eq_left (fin_val_le_length_erase_permList σ i t)]
  rw [arrivalOrderAt_split, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
  rfl

private def insertAtFun {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    Fin N → Fin N :=
  fun k ↦ (arrivalOrderAt σ i t)[k.1]'(by rw [length_arrivalOrderAt]; exact k.2)

private theorem insertAtFun_injective {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    Function.Injective (insertAtFun σ i t) := by
  intro k₁ k₂ hEq
  dsimp [insertAtFun] at hEq
  have hnd := nodup_arrivalOrderAt σ i t
  have hval : k₁.1 = k₂.1 := (List.Nodup.getElem_inj_iff hnd).mp hEq
  exact Fin.ext hval

/-- Permutation $\sigma_{i:t}$ placing patient $i$ at arrival position $t$ while keeping all other
patients in their relative order from $\sigma$. -/
def insertAtPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (insertAtFun σ i t)
    (Finite.injective_iff_bijective.mp (insertAtFun_injective σ i t))

@[simp]
theorem permList_insertAtPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (t : Fin N) :
    permList (insertAtPerm σ i t) = arrivalOrderAt σ i t := by
  refine List.ext_getElem ?_ ?_
  · rw [length_permList, length_arrivalOrderAt]
  · intro k hk₁ hk₂
    have hkN : k < N := by rw [length_permList] at hk₁; exact hk₁
    rw [permList_getElem (insertAtPerm σ i t) k hkN]
    rfl

/-! ## Section 2: Utility at Position $t$ and Early-Response Monotonicity -/

/-- Utility $U_i(t; \sigma, \mathbf{X})$ realized by patient $i$ when responding at position $t$
while the remaining patients preserve their relative order from $\sigma$. -/
def playerUtilityAt {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) (t : Fin N) : ℝ :=
  θ i (finalChoice tie θ X cBar (insertAtPerm σ i t) i)

theorem playerUtilityAt_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) (t : Fin N) :
    playerUtilityAt tie θ X cBar σ i t =
      θ i (finalChoice tie θ X cBar (insertAtPerm σ i t) i) := by
  unfold playerUtilityAt; rfl

/-- For $t \le t'$, positions before $t$ are occupied by the same patients in the same order under
$\sigma_{i:t}$ and $\sigma_{i:t'}$. -/
theorem take_arrivalOrderAt_eq_of_le {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N)
    {t t' : Fin N} (ht : t ≤ t') :
    (arrivalOrderAt σ i t').take t.1 = (arrivalOrderAt σ i t).take t.1 := by
  have hle : t.1 ≤ t'.1 := ht
  have htake : (arrivalOrderAt σ i t').take t.1 =
      ((arrivalOrderAt σ i t').take t'.1).take t.1 := by
    rw [List.take_take, Nat.min_eq_left hle]
  rw [htake, take_arrivalOrderAt, take_arrivalOrderAt, List.take_take, Nat.min_eq_left hle]

/-- Capacity and assignment state entering position $t$ coincides under $\sigma_{i:t}$ and
$\sigma_{i:t'}$ whenever $t \le t'$. -/
theorem runList_take_arrivalOrderAt_eq {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) {t t' : Fin N} (ht : t ≤ t') :
    runList tie θ X cBar ((arrivalOrderAt σ i t').take t.1) =
      runList tie θ X cBar ((arrivalOrderAt σ i t).take t.1) := by
  rw [take_arrivalOrderAt_eq_of_le σ i ht]

/-- Monotone capacity depletion along the trajectory: for $t \le t'$, remaining provider capacity
entering position $t'$ under $\sigma_{i:t'}$ is at most the capacity entering position $t$ under
$\sigma_{i:t}$. -/
theorem cap_arrivalOrderAt_antitone {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) {t t' : Fin N} (ht : t ≤ t')
    (j : Fin M) :
    (runList tie θ X cBar ((arrivalOrderAt σ i t').take t'.1)).cap j ≤
      (runList tie θ X cBar ((arrivalOrderAt σ i t).take t.1)).cap j := by
  have hle : t.1 ≤ t'.1 := ht
  have hsplit : (arrivalOrderAt σ i t').take t'.1 =
      (arrivalOrderAt σ i t).take t.1 ++ ((arrivalOrderAt σ i t').take t'.1).drop t.1 := by
    have h1 := (List.take_append_drop t.1 ((arrivalOrderAt σ i t').take t'.1)).symm
    rw [List.take_take, Nat.min_eq_left hle, take_arrivalOrderAt_eq_of_le σ i ht] at h1
    exact h1
  rw [hsplit]
  exact runList_append_cap_le tie θ X cBar _ _ j

/-- Feasible option set inclusion: for $t \le t'$, patient $i$'s available options at position $t'$
under $\sigma_{i:t'}$ are contained in those at position $t$ under $\sigma_{i:t}$. -/
theorem availOptions_arrivalOrderAt_antitone {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) {t t' : Fin N} (ht : t ≤ t') :
    availOptions X (runList tie θ X cBar ((arrivalOrderAt σ i t').take t'.1)).cap i ⊆
      availOptions X (runList tie θ X cBar ((arrivalOrderAt σ i t).take t.1)).cap i :=
  availOptions_mono_cap X (cap_arrivalOrderAt_antitone tie θ X cBar σ i ht) i

/-- **Proposition 1 (Pointwise Early-Response Monotonicity)**: for every fixed ordering $\sigma$,
patient $i$, menu $\mathbf{X}$, and positions $t \le t'$, responding at position $t$ yields weakly
higher realized utility than responding at position $t'$. -/
theorem prop_early_response_pointwise {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) {t t' : Fin N} (ht : t ≤ t') :
    playerUtilityAt tie θ X cBar σ i t' ≤ playerUtilityAt tie θ X cBar σ i t := by
  have hchoice : ∀ u : Fin N,
      finalChoice tie θ X cBar (insertAtPerm σ i u) i =
        selectOption tie θ X (runList tie θ X cBar ((arrivalOrderAt σ i u).take u.1)).cap i := by
    intro u
    rw [take_arrivalOrderAt]
    exact finalChoice_eq_selectOption_of_split tie θ X cBar (insertAtPerm σ i u)
      ((permList_insertAtPerm σ i u).trans (arrivalOrderAt_split σ i u))
  rw [playerUtilityAt_def, playerUtilityAt_def, hchoice t', hchoice t,
    utility_selectOption_eq_max tie θ X, utility_selectOption_eq_max tie θ X]
  exact maxOptionUtility_mono (θ i) _ _
    (availOptions_arrivalOrderAt_antitone tie θ X cBar σ i ht)

/-- **Proposition 1 (Offline Menus Incentivize Early Response)**: under any arrival-order
distribution $\mathcal{D}$ and fixed deterministic tie-breaking rule, patient $i$'s expected utility
weakly decreases with later response positions ($t < t'$). -/
theorem prop_early_response {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (D : PMF (Equiv.Perm (Fin N))) (i : Fin N)
    {t t' : Fin N} (ht : t < t') :
    (∑ σ : Equiv.Perm (Fin N), (D σ).toReal * playerUtilityAt tie θ X cBar σ i t') ≤
      ∑ σ : Equiv.Perm (Fin N), (D σ).toReal * playerUtilityAt tie θ X cBar σ i t :=
  Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left
      (prop_early_response_pointwise tie θ X cBar σ i ht.le)
      ENNReal.toReal_nonneg

end
end Papers.arxiv_2502_10353
