module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_22308.Ensembles
public import Papers.arxiv_2510_22308.Hypermaps

import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Laguerre Unitary Ensemble Moments and Bipartite Orientable Ribbon Graphs

Formalization of the Laguerre unitary ensemble (LUE) moment genus expansion from Section 1.1,
its Section 3 `1/N²` asymptotic expansion, and exact low-order evaluations and
non-vacuity witnesses from Rahman, Munoz George, and Mingo (`arXiv:2510.22308`, 2025-10-25).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `lueMoment`, `lueMoment_def`, `lueMoment_zero`: LUE matrix moments `E[Tr(W ^ n)]` and `n = 0`
  evaluation.
- `bipartiteOrientableMatchingEquivPerm`, `bipartiteOrientableMatchingEquivPerm_apply`,
  `bipartiteOrientableMatchingEquivPerm_symm_apply_even`,
  `bipartiteOrientableMatchingEquivPerm_symm_apply_odd`,
  `mem_bipartiteOrientableRibbonGraphs_iff_perm`: canonical bijection between bipartite orientable
  matchings on `Fin (2 * n)` and `Equiv.Perm (Fin n)` compatible with orientable hypermaps.
- `lueMoment_eq_sum_perm`, `lueMoment_eq_sum_bipartiteOrientable`, `lueMoment_genus_expansion`,
  `lueMoment_asymptotic_expansion`: cycle-power expansion, bivariate polynomial expansion, genus
  expansion, and Section 3 `1/N²` `Asymptotics.IsBigO` expansion.
- `lueMoment_one`, `lueMoment_two`, `lueMoment_fin_two_witness`: exact `n = 1` and `n = 2` LUE
  moments and `M = 2, N = 2` non-vacuity witness.

## Source correspondence

- `AnnularPairings.tex`:
  - Section 1.1 (lines 222–243), `\label{prop3}`: `lueMoment`,
    `lueMoment_eq_sum_bipartiteOrientable`, `lueMoment_genus_expansion`.
  - Section 3 (`\label{s3}`, lines 859–866): `lueMoment_asymptotic_expansion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset MeasureTheory TauCeti
open scoped BigOperators

/-! ### Cycle-Invariance Counting and Asymptotic Tail Helpers -/

section Helpers

private lemma zpow_invariance_of_apply {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (k : ℤ) (x : α) : f ((σ ^ k) x) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
  | pred k ih =>
    have hstep : f (σ⁻¹ x) = f x := by
      have h := hf (σ⁻¹ x)
      simpa using h.symm
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, ← Equiv.Perm.inv_def, ih, hstep]

private lemma sum_ite_forall_cycle_eq_pow {α 𝕂 : Type*} [Fintype α] [DecidableEq α]
    [Semiring 𝕂] (σ : Equiv.Perm α) (R : ℕ)
    [DecidablePred fun f : α → Fin R ↦ ∀ u : α, f (σ u) = f u] :
    (∑ f : α → Fin R, if ∀ u : α, f (σ u) = f u then (1 : 𝕂) else 0) =
      (R : 𝕂) ^ (TauCeti.orbitCount σ) := by
  classical
  have hsub :
      (∑ f : α → Fin R, if ∀ u : α, f (σ u) = f u then (1 : 𝕂) else 0) =
        ((Finset.univ.filter fun f : α → Fin R ↦ ∀ u : α, f (σ u) = f u).card : 𝕂) := by
    rw [Finset.sum_boole]
  rw [hsub]
  let e : {f : α → Fin R // ∀ u : α, f (σ u) = f u} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin R) :=
    { toFun := fun f ↦ Quotient.lift f.1 fun a b ⟨k, hk⟩ ↦ by
        subst hk
        exact (zpow_invariance_of_apply σ f.1 f.2 k a).symm
      invFun := fun g ↦ ⟨fun u ↦ g (Quotient.mk _ u), fun u ↦
        (congrArg g (Quotient.sound (⟨1, rfl⟩ : σ.SameCycle u (σ u)))).symm⟩
      left_inv := fun f ↦ Subtype.ext rfl
      right_inv := fun g ↦ funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  have hcard :
      (Finset.univ.filter fun f : α → Fin R ↦ ∀ u : α, f (σ u) = f u).card =
        R ^ TauCeti.orbitCount σ := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  rw [hcard, Nat.cast_pow]

private lemma isBigO_tail_zpow {𝕜 : Type*} [RCLike 𝕜] (s : Finset ℕ) (coeff : ℕ → 𝕜)
    (exp : ℕ → ℤ) (B : ℤ) (hB : ∀ k ∈ s, exp k ≤ B) :
    (fun N : ℕ ↦ ∑ k ∈ s, coeff k * (N : 𝕜) ^ (exp k)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ B := by
  refine Asymptotics.IsBigO.of_bound (∑ k ∈ s, ‖coeff k‖) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ B := by positivity
  calc
    ‖∑ k ∈ s, coeff k * (N : 𝕜) ^ (exp k)‖
        ≤ ∑ k ∈ s, ‖coeff k * (N : 𝕜) ^ (exp k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ s, ‖coeff k‖ * (N : ℝ) ^ (exp k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, norm_zpow, RCLike.norm_natCast]
    _ ≤ ∑ k ∈ s, ‖coeff k‖ * (N : ℝ) ^ B := by
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact zpow_le_zpow_right₀ hN1 (hB k hk)
    _ = (∑ k ∈ s, ‖coeff k‖) * (N : ℝ) ^ B := (Finset.sum_mul _ _ _).symm
    _ = (∑ k ∈ s, ‖coeff k‖) * ‖(N : ℝ) ^ B‖ := by rw [Real.norm_of_nonneg hN0]

private lemma val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 = m then 0 else i.1 + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    by_cases h : i.1 + 1 = k + 1
    · have hl : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hl, finRotate_last]
      simp
    · have hlt : i.1 < k := by omega
      have heq : (⟨i.1, hlt.trans_le k.le_succ⟩ : Fin (k + 1)) = i := rfl
      rw [← heq, finRotate_of_lt hlt]
      simp
      omega

private lemma evenFinEquiv_val {n : ℕ} (k : Fin n) :
    ((evenFinEquiv n k).1 : ℕ) = 2 * k.1 := rfl

private lemma oddFinEquiv_val {n : ℕ} (k : Fin n) :
    ((oddFinEquiv n k).1 : ℕ) = 2 * k.1 + 1 := rfl

private lemma finRotate_evenFinEquiv {n : ℕ} (k : Fin n) :
    finRotate (2 * n) (evenFinEquiv n k).1 = (oddFinEquiv n k).1 := by
  apply Fin.ext
  have hk := k.isLt
  rw [val_finRotate_eq_ite, evenFinEquiv_val, oddFinEquiv_val]
  split_ifs <;> omega

private lemma inv_eq_self_of_isPerfectMatching {α : Type*} {π : Equiv.Perm α}
    (hπ : TauCeti.IsPerfectMatching π) : π⁻¹ = π :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hπ.apply_apply x])

private lemma ite_and_one_zero {𝕂 : Type*} [MulZeroOneClass 𝕂] (P Q : Prop) [Decidable P]
    [Decidable Q] [Decidable (P ∧ Q)] :
    (if P ∧ Q then (1 : 𝕂) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

end Helpers

/-! ### Section 1: LUE Moments and Bipartite Orientable Ribbon Graphs -/

section LUE

/-- The `n`-th moment `E[Tr(W ^ n)]` of the `(M, N)` Laguerre unitary ensemble (`lueMeasure M N`).
-/
@[expose] noncomputable def lueMoment (M N n : ℕ) : ℂ :=
  ∫ W : Matrix (Fin N) (Fin N) ℂ, (W ^ n).trace ∂(lueMeasure M N)

/-- Definitional formula for `lueMoment`. -/
theorem lueMoment_def (M N n : ℕ) :
    lueMoment M N n = ∫ W : Matrix (Fin N) (Fin N) ℂ, (W ^ n).trace ∂(lueMeasure M N) :=
  rfl

/-- At `n = 0`, `lueMoment M N 0 = N` since `Tr(I_N) = N` and `lueMeasure M N` is a probability
measure. -/
@[simp]
theorem lueMoment_zero (M N : ℕ) : lueMoment M N 0 = (N : ℂ) := by
  simp [lueMoment, Matrix.trace_one]

private def permToBipartiteFn {n : ℕ} (π' : Equiv.Perm (Fin n)) (a : Fin (2 * n)) : Fin (2 * n) :=
  if h : Even a.1 then (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩))).1
  else (evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩))).1

private theorem permToBipartiteFn_involutive {n : ℕ} (π' : Equiv.Perm (Fin n)) :
    Function.Involutive (permToBipartiteFn π') := fun a ↦ by
  by_cases h : Even a.1
  · have h1 : permToBipartiteFn π' a =
        (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩))).1 := dite_eq_left h
    have hodd : ¬ Even (permToBipartiteFn π' a).1 := by
      rw [h1]
      exact Nat.not_even_iff_odd.2 (oddFinEquiv n _).2
    have h2 : permToBipartiteFn π' (permToBipartiteFn π' a) =
        (evenFinEquiv n (π' ((oddFinEquiv n).symm
          ⟨permToBipartiteFn π' a, Nat.not_even_iff_odd.1 hodd⟩))).1 := dite_eq_right hodd
    have hsub : (⟨permToBipartiteFn π' a, Nat.not_even_iff_odd.1 hodd⟩ :
        {x : Fin (2 * n) // Odd x.1}) = oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩)) :=
      Subtype.ext h1
    rw [h2, hsub, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply π' π'⁻¹, mul_inv_cancel,
      Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  · have h1 : permToBipartiteFn π' a =
        (evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩))).1 :=
      dite_eq_right h
    have hev : Even (permToBipartiteFn π' a).1 := by
      rw [h1]
      exact (evenFinEquiv n _).2
    have h2 : permToBipartiteFn π' (permToBipartiteFn π' a) =
        (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨permToBipartiteFn π' a, hev⟩))).1 :=
      dite_eq_left hev
    have hsub : (⟨permToBipartiteFn π' a, hev⟩ : {x : Fin (2 * n) // Even x.1}) =
        evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩)) :=
      Subtype.ext h1
    rw [h2, hsub, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply π'⁻¹ π', inv_mul_cancel,
      Equiv.Perm.one_apply, Equiv.apply_symm_apply]

/-- Canonical bijection between bipartite perfect matchings on `Fin (2 * n)` (mapping odd 0-based
indices to even 0-based indices) and permutations `Equiv.Perm (Fin n)`. -/
def bipartiteOrientableMatchingEquivPerm (n : ℕ) :
    {π : Equiv.Perm (Fin (2 * n)) //
      TauCeti.IsPerfectMatching π ∧ ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1} ≃
      Equiv.Perm (Fin n) where
  toFun π := (evenFinEquiv n).symm.permCongr
    ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
      (even_inv_mul_finRotate_iff_of_odd π.2.2))
  invFun π' :=
    ⟨(permToBipartiteFn_involutive π').toPerm (permToBipartiteFn π'),
      TauCeti.isPerfectMatching_iff.2 ⟨permToBipartiteFn_involutive π', fun a ha ↦ by
        by_cases h : Even a.1
        · have h1 : (permToBipartiteFn_involutive π').toPerm (permToBipartiteFn π') a =
              (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩))).1 := dite_eq_left h
          have hodd : Odd ((permToBipartiteFn_involutive π').toPerm
              (permToBipartiteFn π') a).1 := h1 ▸ (oddFinEquiv n _).2
          rw [ha] at hodd
          exact Nat.not_even_iff_odd.2 hodd h
        · have h1 : (permToBipartiteFn_involutive π').toPerm (permToBipartiteFn π') a =
              (evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩))).1 :=
            dite_eq_right h
          have hev : Even ((permToBipartiteFn_involutive π').toPerm
              (permToBipartiteFn π') a).1 := h1 ▸ (evenFinEquiv n _).2
          rw [ha] at hev
          exact h hev⟩,
      fun a ha ↦ by
        have hnot : ¬ Even a.1 := Nat.not_even_iff_odd.2 ha
        change Even (permToBipartiteFn π' a).1
        rw [permToBipartiteFn, dite_eq_right hnot]
        exact (evenFinEquiv n _).2⟩
  left_inv π := by
    apply Subtype.ext
    ext1 a
    have hpm := π.2.1
    have hinvπ : π.1⁻¹ = π.1 := inv_eq_self_of_isPerfectMatching hpm
    set π' := (evenFinEquiv n).symm.permCongr
      ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
        (even_inv_mul_finRotate_iff_of_odd π.2.2))
    have hπ'k : ∀ k : Fin n, (evenFinEquiv n (π' k)).1 = π.1 (oddFinEquiv n k).1 := fun k ↦ by
      simp only [π', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinvπ, finRotate_evenFinEquiv]
    change permToBipartiteFn π' a = π.1 a
    by_cases h : Even a.1
    · rw [permToBipartiteFn, dite_eq_left h]
      let k := (evenFinEquiv n).symm ⟨a, h⟩
      have h2 := congrArg π.1 (hπ'k (π'⁻¹ k))
      rw [← Equiv.Perm.mul_apply π' π'⁻¹, mul_inv_cancel, Equiv.Perm.one_apply,
        hpm.apply_apply] at h2
      have hka : (evenFinEquiv n k).1 = a :=
        congrArg Subtype.val ((evenFinEquiv n).apply_symm_apply ⟨a, h⟩)
      exact (hka ▸ h2).symm
    · rw [permToBipartiteFn, dite_eq_right h]
      let k := (oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩
      have hka : (oddFinEquiv n k).1 = a :=
        congrArg Subtype.val ((oddFinEquiv n).apply_symm_apply ⟨a, Nat.not_even_iff_odd.1 h⟩)
      rw [hπ'k k, hka]
  right_inv π' := by
    ext1 k
    apply (evenFinEquiv n).injective
    apply Subtype.ext
    have hinv : ((permToBipartiteFn_involutive π').toPerm (permToBipartiteFn π'))⁻¹ =
        (permToBipartiteFn_involutive π').toPerm (permToBipartiteFn π') :=
      inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦
        by simpa using permToBipartiteFn_involutive π' x)
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinv, finRotate_evenFinEquiv]
    have hnot : ¬ Even ((oddFinEquiv n k).1 : Fin (2 * n)).1 :=
      Nat.not_even_iff_odd.2 (oddFinEquiv n k).2
    change permToBipartiteFn π' (oddFinEquiv n k).1 = _
    rw [permToBipartiteFn, dite_eq_right hnot]
    have hsub : (⟨(oddFinEquiv n k).1, Nat.not_even_iff_odd.1 hnot⟩ :
        {x : Fin (2 * n) // Odd x.1}) = oddFinEquiv n k := rfl
    rw [hsub, Equiv.symm_apply_apply]

/-- Evaluation of `bipartiteOrientableMatchingEquivPerm` on `k : Fin n`. -/
@[simp, grind =]
theorem bipartiteOrientableMatchingEquivPerm_apply {n : ℕ}
    (π : {π : Equiv.Perm (Fin (2 * n)) //
      TauCeti.IsPerfectMatching π ∧ ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1})
    (k : Fin n) :
    ((bipartiteOrientableMatchingEquivPerm n π k : ℕ)) =
      (π.1 ⟨2 * k.1 + 1, by omega⟩ : ℕ) / 2 := by
  have hinv := inv_eq_self_of_isPerfectMatching π.2.1
  change ((evenFinEquiv n).symm ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
    (even_inv_mul_finRotate_iff_of_odd π.2.2) (evenFinEquiv n k))).1 = _
  simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinv, finRotate_evenFinEquiv]
  change (π.1 (oddFinEquiv n k).1 : ℕ) / 2 = (π.1 ⟨2 * k.1 + 1, _⟩ : ℕ) / 2
  congr 2

/-- Inverse evaluation of `bipartiteOrientableMatchingEquivPerm` on an even index `2 * k`. -/
@[simp, grind =]
theorem bipartiteOrientableMatchingEquivPerm_symm_apply_even {n : ℕ}
    (π' : Equiv.Perm (Fin n)) (k : Fin n) :
    (((bipartiteOrientableMatchingEquivPerm n).symm π').1 ⟨2 * k.1, by omega⟩ : ℕ) =
      2 * (π'⁻¹ k : ℕ) + 1 := by
  change (permToBipartiteFn π' (evenFinEquiv n k).1 : ℕ) = _
  rw [permToBipartiteFn, dite_eq_left (evenFinEquiv n k).2]
  have hsub : (⟨(evenFinEquiv n k).1, (evenFinEquiv n k).2⟩ : {x : Fin (2 * n) // Even x.1}) =
      evenFinEquiv n k := rfl
  rw [hsub, Equiv.symm_apply_apply]
  rfl

/-- Inverse evaluation of `bipartiteOrientableMatchingEquivPerm` on an odd index `2 * k + 1`. -/
@[simp, grind =]
theorem bipartiteOrientableMatchingEquivPerm_symm_apply_odd {n : ℕ}
    (π' : Equiv.Perm (Fin n)) (k : Fin n) :
    (((bipartiteOrientableMatchingEquivPerm n).symm π').1 ⟨2 * k.1 + 1, by omega⟩ : ℕ) =
      2 * (π' k : ℕ) := by
  change (permToBipartiteFn π' (oddFinEquiv n k).1 : ℕ) = _
  have hnot : ¬ Even ((oddFinEquiv n k).1 : Fin (2 * n)).1 :=
    Nat.not_even_iff_odd.2 (oddFinEquiv n k).2
  rw [permToBipartiteFn, dite_eq_right hnot]
  have hsub : (⟨(oddFinEquiv n k).1, Nat.not_even_iff_odd.1 hnot⟩ :
      {x : Fin (2 * n) // Odd x.1}) = oddFinEquiv n k := rfl
  rw [hsub, Equiv.symm_apply_apply]
  rfl

/-- A bipartite orientable matching on `Fin (2 * n)` belongs to `bipartiteOrientableRibbonGraphs
g p n` if and only if its corresponding hyperedge permutation belongs to `orientableHypermaps
g p n`. -/
theorem mem_bipartiteOrientableRibbonGraphs_iff_perm {g p n : ℕ}
    (π : {π : Equiv.Perm (Fin (2 * n)) //
      TauCeti.IsPerfectMatching π ∧ ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1}) :
    π.1 ∈ bipartiteOrientableRibbonGraphs g p n ↔
      bipartiteOrientableMatchingEquivPerm n π ∈ orientableHypermaps g p n := by
  have heq_perm : ∀ (σ : bipartiteOrientableRibbonGraphs g p n),
      (bipartiteOrientableEquivHypermap g p n σ).1 =
        bipartiteOrientableMatchingEquivPerm n
          ⟨σ.1, ((mem_bipartiteOrientableRibbonGraphs_iff).1 σ.2).1.1,
            ((mem_bipartiteOrientableRibbonGraphs_iff).1 σ.2).2.1⟩ := by
    intro σ
    ext1 k
    apply Fin.ext
    rw [bipartiteOrientableEquivHypermap_apply, bipartiteOrientableMatchingEquivPerm_apply]
  constructor
  · intro h
    rw [← heq_perm ⟨π.1, h⟩]
    exact (bipartiteOrientableEquivHypermap g p n ⟨π.1, h⟩).2
  · intro h
    let σ := (bipartiteOrientableEquivHypermap g p n).symm
      ⟨bipartiteOrientableMatchingEquivPerm n π, h⟩
    have hσmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 σ.2
    let σ' : {x : Equiv.Perm (Fin (2 * n)) //
        TauCeti.IsPerfectMatching x ∧ ∀ a : Fin (2 * n), Odd a.1 → Even (x a).1} :=
      ⟨σ.1, hσmem.1.1, hσmem.2.1⟩
    have heq : bipartiteOrientableMatchingEquivPerm n σ' =
        bipartiteOrientableMatchingEquivPerm n π := by
      rw [← heq_perm σ]
      exact congrArg Subtype.val ((bipartiteOrientableEquivHypermap g p n).apply_symm_apply
        ⟨bipartiteOrientableMatchingEquivPerm n π, h⟩)
    have hσeq : σ' = π := (bipartiteOrientableMatchingEquivPerm n).injective heq
    have h1 : σ.1 = π.1 := congrArg Subtype.val hσeq
    exact h1 ▸ σ.2

private lemma exists_unique_orientableHypermaps_of_pos {n : ℕ} (hn : 0 < n)
    (π : Equiv.Perm (Fin n)) :
    ∃! gp : ℕ × ℕ, π ∈ orientableHypermaps gp.1 gp.2 n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrot : TauCeti.orbitCount (finRotate n) = 1 := by
    simp [TauCeti.orbitCount_finRotate, hn.ne']
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have htop : permToFinpartition (finRotate n) = ⊤ :=
    (Finpartition.card_parts_eq_one_iff hne).1 (by rw [card_parts_permToFinpartition, hrot])
  have hcard1 :
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, finRotate n}) (Fin n)) = 1 := by
    rw [← sup_permToFinpartition_eq_top_iff_card_orbits, htop, sup_top_eq]
  have hineq := hypermap_euler_ineq_natCard π (finRotate n)
  have heven := even_eulerDefect_natCard π (finRotate n)
  rw [hcard1, hrot, Fintype.card_fin] at hineq heven
  rcases heven with ⟨g, hg⟩
  refine ⟨(g, TauCeti.orbitCount π), ⟨rfl, by omega⟩, fun ⟨g', p'⟩ ⟨hp', hg'⟩ ↦ ?_⟩
  ext <;> dsimp only <;> omega

private lemma mem_orientableHypermaps_bounds {g p n : ℕ} (hn : 0 < n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ orientableHypermaps g p n) :
    g ≤ n / 2 ∧ 1 ≤ p ∧ p ≤ n ∧ p + 2 * g ≤ n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp1 : 1 ≤ TauCeti.orbitCount π := Equiv.Perm.orbitCount_pos π
  have hpn : TauCeti.orbitCount π ≤ n := by
    simpa [Nat.card_eq_fintype_card] using π.orbitCount_le_card
  have hrot1 : 1 ≤ TauCeti.orbitCount (π⁻¹ * finRotate n) :=
    Equiv.Perm.orbitCount_pos (π⁻¹ * finRotate n)
  rcases hπ with ⟨rfl, hg⟩
  omega

/-- For `0 < n`, `lueMoment M N n` equals the cycle-power sum over `Equiv.Perm (Fin n)`. -/
theorem lueMoment_eq_sum_perm (M N : ℕ) {n : ℕ} (hn : 0 < n) :
    lueMoment M N n =
      ∑ π : Equiv.Perm (Fin n),
        (M : ℂ) ^ (TauCeti.orbitCount π) * (N : ℂ) ^ (TauCeti.orbitCount (π⁻¹ * finRotate n)) := by
  classical
  rw [lueMoment_def]
  have htrace : (fun W : Matrix (Fin N) (Fin N) ℂ ↦ (W ^ n).trace) =
      fun W ↦ ∑ i : Fin n → Fin N, ∏ u : Fin n, W (i u) (i (finRotate n u)) := by
    ext W
    exact Matrix.trace_pow_eq_sum_prod W hn.ne'
  rw [htrace, integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_lue_entry M N Finset.univ i (fun u ↦ i (finRotate n u))]
  simp_rw [integral_prod_lue_entry_rotate]
  have hcomm1 : ∀ i : Fin n → Fin N,
      (∑ j : Fin n → Fin M, ∑ π : Equiv.Perm (Fin n),
        if ∀ u : Fin n, j u = j (π u) ∧ i u = i (finRotate n (π u)) then (1 : ℂ) else 0) =
      ∑ π : Equiv.Perm (Fin n), ∑ j : Fin n → Fin M,
        if ∀ u : Fin n, j u = j (π u) ∧ i u = i (finRotate n (π u)) then (1 : ℂ) else 0 :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hcomm1]
  rw [Finset.sum_comm]
  have hcomm2 : ∀ π : Equiv.Perm (Fin n),
      (∑ i : Fin n → Fin N, ∑ j : Fin n → Fin M,
        if ∀ u : Fin n, j u = j (π u) ∧ i u = i (finRotate n (π u)) then (1 : ℂ) else 0) =
      ∑ j : Fin n → Fin M, ∑ i : Fin n → Fin N,
        if ∀ u : Fin n, j u = j (π u) ∧ i u = i (finRotate n (π u)) then (1 : ℂ) else 0 :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hcomm2]
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π ↦ ?_).symm
  simp only [Equiv.inv_apply]
  have hsplit : (∑ j : Fin n → Fin M, ∑ i : Fin n → Fin N,
      if ∀ u : Fin n, j u = j (π⁻¹ u) ∧ i u = i (finRotate n (π⁻¹ u)) then (1 : ℂ) else 0) =
      (∑ j : Fin n → Fin M, if ∀ u : Fin n, j (π u) = j u then (1 : ℂ) else 0) *
        (∑ i : Fin n → Fin N,
          if ∀ u : Fin n, i ((finRotate n * π⁻¹) u) = i u then (1 : ℂ) else 0) := by
    have hj_iff (j : Fin n → Fin M) :
        (∀ u : Fin n, j u = j (π⁻¹ u)) ↔ (∀ u : Fin n, j (π u) = j u) :=
      ⟨fun h u ↦ by
        have h1 := h (π u)
        simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h1
        exact h1,
       fun h u ↦ by
        have h1 := h (π⁻¹ u)
        simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
        exact h1⟩
    have hi_iff (i : Fin n → Fin N) :
        (∀ u : Fin n, i u = i (finRotate n (π⁻¹ u))) ↔
          (∀ u : Fin n, i ((finRotate n * π⁻¹) u) = i u) :=
      ⟨fun h u ↦ (h u).symm, fun h u ↦ (h u).symm⟩
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj :
        (∀ u : Fin n, j u = j (π⁻¹ u) ∧ i u = i (finRotate n (π⁻¹ u))) ↔
          (∀ u : Fin n, j (π u) = j u) ∧ (∀ u : Fin n, i ((finRotate n * π⁻¹) u) = i u) :=
      forall_and.trans (and_congr (hj_iff j) (hi_iff i))
    rw [if_congr hconj rfl rfl]
    exact ite_and_one_zero _ _
  rw [hsplit, sum_ite_forall_cycle_eq_pow (𝕂 := ℂ) π M,
    sum_ite_forall_cycle_eq_pow (𝕂 := ℂ) (finRotate n * π⁻¹) N, TauCeti.orbitCount_mul_comm]

/-- Bivariate polynomial expansion of `lueMoment M N n` for `0 < n` in terms of bipartite
orientable ribbon graphs `bipartiteOrientableRibbonGraphs g p n` (`\tilde{a}_{g,p}(n)`). -/
theorem lueMoment_eq_sum_bipartiteOrientable (M N : ℕ) {n : ℕ} (hn : 0 < n) :
    lueMoment M N n =
      ∑ g ∈ Finset.range (n / 2 + 1), ∑ p ∈ Finset.Icc 1 n,
        (M : ℂ) ^ p * (N : ℂ) ^ (n + 1 - p - 2 * g) *
          (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ) := by
  classical
  rw [lueMoment_eq_sum_perm M N hn]
  have hgp : ∀ π : Equiv.Perm (Fin n),
      ∃! gp : (g : Finset.range (n / 2 + 1)) × Finset.Icc 1 n,
        π ∈ orientableHypermaps gp.1.1 gp.2.1 n := fun π ↦ by
    obtain ⟨⟨g, p⟩, hmem, huniq⟩ := exists_unique_orientableHypermaps_of_pos hn π
    obtain ⟨hg, hp1, hpn, _⟩ := mem_orientableHypermaps_bounds hn hmem
    refine ⟨⟨⟨g, Finset.mem_range.2 (by omega)⟩, ⟨p, Finset.mem_Icc.2 ⟨hp1, hpn⟩⟩⟩, hmem, ?_⟩
    rintro ⟨⟨g', hg'⟩, ⟨p', hp'⟩⟩ hmem'
    have heq := huniq (g', p') hmem'
    exact Sigma.ext (Subtype.ext (congrArg Prod.fst heq))
      (heq_of_eq (Subtype.ext (congrArg Prod.snd heq)))
  have hreidx :
      (∑ π : Equiv.Perm (Fin n),
          (M : ℂ) ^ (TauCeti.orbitCount π) * (N : ℂ) ^ (TauCeti.orbitCount (π⁻¹ * finRotate n))) =
        ∑ gp : (g : Finset.range (n / 2 + 1)) × Finset.Icc 1 n,
          ∑ π : orientableHypermaps gp.1.1 gp.2.1 n,
            (M : ℂ) ^ (TauCeti.orbitCount π.1) *
              (N : ℂ) ^ (TauCeti.orbitCount (π.1⁻¹ * finRotate n)) := by
    let f : (Σ gp : (g : Finset.range (n / 2 + 1)) × Finset.Icc 1 n,
        orientableHypermaps gp.1.1 gp.2.1 n) → Equiv.Perm (Fin n) := fun x ↦ x.2.1
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun π ↦ ?_⟩
      · have hy : x.2.1 ∈ orientableHypermaps y.1.1.1 y.1.2.1 n := by
          change f x ∈ _; rw [hxy]; exact y.2.2
        have heq := (hgp x.2.1).unique x.2.2 hy
        rcases x with ⟨gpx, ⟨πx, hx⟩⟩
        rcases y with ⟨gpy, ⟨πy, hy'⟩⟩
        dsimp only at heq hxy
        subst heq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxy))
      · obtain ⟨gp, hmem, _⟩ := hgp π
        exact ⟨⟨gp, ⟨π, hmem⟩⟩, rfl⟩
    rw [← Fintype.sum_sigma']
    exact (Fintype.sum_bijective f hbij _ _ fun _ ↦ rfl).symm
  rw [hreidx, Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.range (n / 2 + 1))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_coe_sort (Finset.Icc 1 n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconst : ∀ π : orientableHypermaps g.1 p.1 n,
      (M : ℂ) ^ (TauCeti.orbitCount π.1) *
          (N : ℂ) ^ (TauCeti.orbitCount (π.1⁻¹ * finRotate n)) =
        (M : ℂ) ^ p.1 * (N : ℂ) ^ (n + 1 - p.1 - 2 * g.1) := fun π ↦ by
    obtain ⟨_, _, _, hle⟩ := mem_orientableHypermaps_bounds hn π.2
    obtain ⟨hp_eq, hg_eq⟩ := (mem_orientableHypermaps_iff_sub (by omega)).1 π.2
    rw [hp_eq, hg_eq]
  rw [Finset.sum_congr rfl fun π _ ↦ hconst π, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm, Fintype.card_congr (bipartiteOrientableEquivHypermap g.1 p.1 n)]

/-- **Proposition 3 (LUE moment genus expansion)**: for `0 < n` and `(M : ℂ) = c * (N : ℂ)`,
`lueMoment M N n = N ^ n * ∑ g ≤ ⌊n/2⌋, ∑ p = 1..n, c ^ p * N ^ (1 - 2g) * |ã_{g,p}(n)|`. -/
theorem lueMoment_genus_expansion {M N n : ℕ} (hn : 0 < n) (c : ℂ)
    (hc : (M : ℂ) = c * (N : ℂ)) :
    lueMoment M N n =
      (N : ℂ) ^ n * ∑ g ∈ Finset.range (n / 2 + 1), ∑ p ∈ Finset.Icc 1 n,
        c ^ p * (N : ℂ) ^ (1 - 2 * (g : ℤ)) *
          (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ) := by
  classical
  rw [lueMoment_eq_sum_bipartiteOrientable M N hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
  by_cases hN : N = 0
  · subst hN
    have hM0 : M = 0 := by exact_mod_cast (by simpa using hc : (M : ℂ) = 0)
    subst hM0
    rw [Nat.cast_zero, zero_pow (by omega : p ≠ 0), zero_pow hn.ne']
    ring
  · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
    by_cases hempty : IsEmpty (bipartiteOrientableRibbonGraphs g p n)
    · have hcard0 : Fintype.card (bipartiteOrientableRibbonGraphs g p n) = 0 :=
        Fintype.card_eq_zero
      rw [hcard0, Nat.cast_zero, mul_zero, mul_zero, mul_zero]
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨π, hπ⟩ := hempty
      have hπ' := (bipartiteOrientableEquivHypermap g p n ⟨π, hπ⟩).2
      obtain ⟨_, _, _, hle⟩ := mem_orientableHypermaps_bounds hn hπ'
      rw [hc, mul_pow]
      have hexp1 : ((N : ℂ) ^ p) * ((N : ℂ) ^ (n + 1 - p - 2 * g)) =
          (N : ℂ) ^ (n + 1 - 2 * g) := by
        rw [← pow_add, show p + (n + 1 - p - 2 * g) = n + 1 - 2 * g by omega]
      have hexp2 : (N : ℂ) ^ n * (N : ℂ) ^ (1 - 2 * (g : ℤ)) = (N : ℂ) ^ (n + 1 - 2 * g) := by
        rw [← zpow_natCast, ← zpow_add₀ hNc, show (n : ℤ) + (1 - 2 * (g : ℤ)) =
          ((n + 1 - 2 * g : ℕ) : ℤ) by omega, zpow_natCast]
      calc
        (c ^ p * (N : ℂ) ^ p) * (N : ℂ) ^ (n + 1 - p - 2 * g) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)
            = c ^ p * ((N : ℂ) ^ p * (N : ℂ) ^ (n + 1 - p - 2 * g)) *
                (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ) := by ring
        _ = c ^ p * (N : ℂ) ^ (n + 1 - 2 * g) *
              (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ) := by rw [hexp1]
        _ = (N : ℂ) ^ n * (c ^ p * (N : ℂ) ^ (1 - 2 * (g : ℤ)) *
              (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)) := by
            rw [← hexp2]; ring

private lemma card_bipartiteOrientableRibbonGraphs_eq_zero_of_le {g p n : ℕ} (hn : 0 < n)
    (hg : n ≤ 2 * g) : Fintype.card (bipartiteOrientableRibbonGraphs g p n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_⟩
  obtain ⟨_, _, _, hle⟩ :=
    mem_orientableHypermaps_bounds hn (bipartiteOrientableEquivHypermap g p n ⟨π, hπ⟩).2
  omega

private lemma lueMoment_zpow_split {M N n : ℕ} (hn : 0 < n) (hN : 1 ≤ N) (c : ℂ)
    (hc : (M : ℂ) = c * (N : ℂ)) :
    lueMoment M N n -
      ((∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 0 p n) : ℂ)) * (N : ℂ) ^ (n + 1) +
       (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) : ℂ)) *
         (N : ℂ) ^ ((n : ℤ) - 1)) =
      ∑ g ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·),
        (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)) *
          (N : ℂ) ^ ((n : ℤ) + 1 - 2 * (g : ℤ)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [lueMoment_genus_expansion hn c hc, Finset.mul_sum]
  have hterm (g : ℕ) :
      (N : ℂ) ^ n * ∑ p ∈ Finset.Icc 1 n,
          c ^ p * (N : ℂ) ^ (1 - 2 * (g : ℤ)) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ) =
        (∑ p ∈ Finset.Icc 1 n,
            c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)) *
          (N : ℂ) ^ ((n : ℤ) + 1 - 2 * (g : ℤ)) := by
    have hz : (N : ℂ) ^ n * (N : ℂ) ^ (1 - 2 * (g : ℤ)) =
        (N : ℂ) ^ ((n : ℤ) + 1 - 2 * (g : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hNc]
      ring_nf
    calc
      (N : ℂ) ^ n * ∑ p ∈ Finset.Icc 1 n,
          c ^ p * (N : ℂ) ^ (1 - 2 * (g : ℤ)) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)
          = (∑ p ∈ Finset.Icc 1 n,
              c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)) *
              ((N : ℂ) ^ n * (N : ℂ) ^ (1 - 2 * (g : ℤ))) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = _ := by rw [hz]
  simp_rw [hterm]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (n / 2 + 1)) (2 ≤ ·)
    fun g ↦ (∑ p ∈ Finset.Icc 1 n,
      c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)) *
      (N : ℂ) ^ ((n : ℤ) + 1 - 2 * (g : ℤ))).symm
  rw [hsplit]
  have hlt2 : (Finset.range (n / 2 + 1)).filter (fun g ↦ ¬ 2 ≤ g) =
      if 1 ≤ n / 2 then {0, 1} else {0} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    split_ifs with h1 <;> simp <;> omega
  have h0exp : ((n : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) := by omega
  have h1exp : ((n : ℤ) + 1 - 2 * ((1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
  have hlt2_sum :
      (∑ g ∈ (Finset.range (n / 2 + 1)).filter (fun g ↦ ¬ 2 ≤ g),
          (∑ p ∈ Finset.Icc 1 n,
            c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ)) *
            (N : ℂ) ^ ((n : ℤ) + 1 - 2 * (g : ℤ))) =
        (∑ p ∈ Finset.Icc 1 n,
            c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 0 p n) : ℂ)) *
            (N : ℂ) ^ (n + 1) +
         (∑ p ∈ Finset.Icc 1 n,
            c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) : ℂ)) *
            (N : ℂ) ^ ((n : ℤ) - 1) := by
    rw [hlt2]
    split_ifs with h1
    · rw [Finset.sum_pair (by omega), h0exp, h1exp, zpow_natCast]
    · have hn1 : n < 2 := by omega
      have hcard0 : ∀ p, Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) = 0 := fun p ↦
        card_bipartiteOrientableRibbonGraphs_eq_zero_of_le hn (by omega)
      rw [Finset.sum_singleton, h0exp, zpow_natCast]
      simp [hcard0]
  rw [hlt2_sum]
  ring

/-- **Section 3 (LUE `1/N²` expansion)**: for `0 < n` and `M N` satisfying `(M N : ℂ) = c * N`
eventually, `lueMoment (M N) N n` expands as leading `N ^ (n + 1)` and subleading `N ^ (n - 1)`
terms with remainder `O(N ^ (n - 3))`. -/
theorem lueMoment_asymptotic_expansion {n : ℕ} (hn : 0 < n) (M : ℕ → ℕ) (c : ℂ)
    (hc : ∀ᶠ N in Filter.atTop, (M N : ℂ) = c * (N : ℂ)) :
    (fun N : ℕ ↦ lueMoment (M N) N n -
      ((∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 0 p n) : ℂ)) *
          (N : ℂ) ^ (n + 1) +
       (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) : ℂ)) *
         (N : ℂ) ^ ((n : ℤ) - 1))) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ((n : ℤ) - 3) := by
  have htail := isBigO_tail_zpow (𝕜 := ℂ) ((Finset.range (n / 2 + 1)).filter (2 ≤ ·))
    (fun g ↦ ∑ p ∈ Finset.Icc 1 n,
      c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℂ))
    (fun g ↦ (n : ℤ) + 1 - 2 * (g : ℤ)) ((n : ℤ) - 3) (fun g hg ↦ by
      have hg2 : 2 ≤ g := (Finset.mem_filter.1 hg).2
      omega)
  refine htail.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hc, Filter.eventually_ge_atTop 1] with N hMN hN1
  exact (lueMoment_zpow_split hn hN1 c hMN).symm

end LUE

/-! ### Exact Low-Order LUE Evaluations (`n = 1`, `n = 2`) and Non-Vacuity Witness -/

section NonVacuity

private lemma card_bipartiteOrientable_one_zero_one :
    Fintype.card (bipartiteOrientableRibbonGraphs 0 1 1) = 1 := by
  rw [Fintype.card_congr (bipartiteOrientableEquivHypermap 0 1 1)]
  refine Fintype.card_eq_one_iff.2 ⟨⟨1, by decide⟩, fun x ↦ ?_⟩
  exact Subtype.ext (Subsingleton.elim _ _)

/-- Exact first LUE moment: `lueMoment M N 1 = M * N`. -/
theorem lueMoment_one (M N : ℕ) : lueMoment M N 1 = (M : ℂ) * (N : ℂ) := by
  rw [lueMoment_eq_sum_bipartiteOrientable M N one_pos, show 1 / 2 + 1 = 1 by omega,
    Finset.sum_range_one, Finset.Icc_self, Finset.sum_singleton,
    card_bipartiteOrientable_one_zero_one]
  simp

private lemma card_bipartiteOrientable_two_zero_one :
    Fintype.card (bipartiteOrientableRibbonGraphs 0 1 2) = 1 := by
  rw [Fintype.card_congr (bipartiteOrientableEquivHypermap 0 1 2)]
  decide

private lemma card_bipartiteOrientable_two_zero_two :
    Fintype.card (bipartiteOrientableRibbonGraphs 0 2 2) = 1 := by
  rw [Fintype.card_congr (bipartiteOrientableEquivHypermap 0 2 2)]
  decide

/-- Exact second LUE moment (Figure 3): `lueMoment M N 2 = M ^ 2 * N + M * N ^ 2`. -/
theorem lueMoment_two (M N : ℕ) :
    lueMoment M N 2 = (M : ℂ) ^ 2 * (N : ℂ) + (M : ℂ) * (N : ℂ) ^ 2 := by
  rw [lueMoment_eq_sum_bipartiteOrientable M N (by omega)]
  have h1 : ∀ p, Fintype.card (bipartiteOrientableRibbonGraphs 1 p 2) = 0 := fun p ↦
    card_bipartiteOrientableRibbonGraphs_eq_zero_of_le (by omega) (by omega)
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [show 2 / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one, hIcc,
    Finset.sum_pair (by omega), Finset.sum_pair (by omega), h1 1, h1 2,
    card_bipartiteOrientable_two_zero_one, card_bipartiteOrientable_two_zero_two]
  simp only [pow_one, Nat.reduceAdd, Nat.reduceSub, mul_zero, Nat.cast_one, mul_one,
    Nat.cast_zero, add_zero]
  ring

/-- Non-vacuity witness for Proposition 3 (`M = 2, N = 2, n = 2, c = 1`):
`lueMoment 2 2 2 = 16 ≠ 0`, agreeing with `lueMoment_genus_expansion`. -/
theorem lueMoment_fin_two_witness :
    lueMoment 2 2 2 = 16 ∧ lueMoment 2 2 2 ≠ 0 ∧
      lueMoment 2 2 2 =
        (2 : ℂ) ^ 2 * ∑ g ∈ Finset.range (2 / 2 + 1), ∑ p ∈ Finset.Icc 1 2,
          (1 : ℂ) ^ p * (2 : ℂ) ^ (1 - 2 * (g : ℤ)) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g p 2) : ℂ) := by
  refine ⟨?_, ?_, lueMoment_genus_expansion (by omega) (1 : ℂ) (by norm_num)⟩
  · rw [lueMoment_two]
    norm_num
  · rw [lueMoment_two]
    norm_num

end NonVacuity

end Papers.arxiv_2510_22308
