module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22142.PropDuality

import Mathlib.Tactic.LinearCombination

/-!
# Main Coefficient Formulas for Exterior and Interior Polynomials (`arxiv-2509.22142`)

Formalizes Lemma `\ref{coefficients-12}` (`L210–216`) and Theorem `\ref{connected-exterior2}`
(i)–(ii) (`L291–407`, including Claims 1 and 2) from Guan–Jin–Ma–Yang (`arXiv:2509.22142`).
In Claim 2(ii) (`L326`), the source writes `H_j(P) \ H^t_j(P)` instead of
`{(H \ {t}) | H ∈ H_j(P) \ H^t_j(P)}` (as used in `L365`), stated here via `Finset.erase t`.

## Main declarations

- `coeff_zero_exteriorPoly_toBasePolymatroid`, `coeff_one_exteriorPoly_toBasePolymatroid`,
  `coeff_one_exteriorPoly_toBasePolymatroid_eq_r_sub_sum`: Lemma `\ref{coefficients-12}` (i)–(ii).
- `coeff_exteriorPoly_eq_of_r_eq_zero`, `coeff_exteriorPoly_eq_of_r_eq_one`: base cases `P.r ≤ 1`.
- `card_hyperplanesOfCorank_one_le_one`, `exists_rk_sdiff_singleton_eq_r`,
  `card_hyperplanesOfCorank_eraseSlice_add_avoiding`,
  `card_hyperplanesOfCorank_delete_add_avoiding`: Claims 1 and 2 (`L313`, `L323–327`).
- `coeff_exteriorPoly_eq_of_lt_eRCut`, `coeff_exteriorPoly_eq_of_lt_rCut`: Theorem
  `\ref{connected-exterior2}`(i) for `[y^i] X_P(y)` (`i < r_2(P)`).
- `coeff_interiorPoly_eq_of_lt_eRPrimeCut`, `coeff_interiorPoly_eq_of_lt_rPrimeCut`: Theorem
  `\ref{connected-exterior2}`(ii) for `[x^i] I_P(x)` (`i < r'_2(P)`).
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2509_22142

section Main
variable {α : Type*}

/-- Lemma `\ref{coefficients-12}`(i) (`L213`): `[y^0] X_P(y) = 1`. -/
theorem coeff_zero_exteriorPoly_toBasePolymatroid (P : Polymatroid α) :
    P.toBasePolymatroid.exteriorPoly.coeff 0 = 1 := P.toBasePolymatroid.coeff_zero_exteriorPoly

/-- Excess-sum form of Lemma `\ref{coefficients-12}`(ii):
`[y] X_P(y) = P.r - ∑_{i ∈ E} (P.r - P.rk (E \ {i}))`. -/
theorem coeff_one_exteriorPoly_toBasePolymatroid_eq_r_sub_sum (P : Polymatroid α) :
    P.toBasePolymatroid.exteriorPoly.coeff 1 =
      (P.r : ℤ) - ∑ i ∈ P.finite_ground.toFinset, ((P.r - P.rk (P.E \ {i}) : ℕ) : ℤ) := by
  rcases P.finite_ground.toFinset.eq_empty_or_nonempty with hemp | _
  · have hEB : P.toBasePolymatroid.E = ∅ := by rw [Polymatroid.toBasePolymatroid_E, hemp]
    have hE : P.E = ∅ := by rw [← P.finite_ground.coe_toFinset, hemp, Finset.coe_empty]
    rw [BasePolymatroid.coeff_one_exteriorPoly_of_E_eq_empty hEB, hemp, Finset.sum_empty,
      Polymatroid.r_def, hE, P.rk_empty]; simp
  · rw [BasePolymatroid.coeff_one_exteriorPoly_eq_rk_sub_sum_minCoord
        (by rwa [Polymatroid.toBasePolymatroid_E]), Polymatroid.toBasePolymatroid_E,
      Polymatroid.toBasePolymatroid_rk, Set.Finite.coe_toFinset, P.rk_ground]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
      rw [← cast_polyMinCoord_eq_minCoord, polyMinCoord_def]

/-- Lemma `\ref{coefficients-12}`(ii) (`L214`):
`[y] X_P(y) = ∑_{i ∈ E} P.rk (E \ {i}) - (|E| - 1) P.r`. -/
theorem coeff_one_exteriorPoly_toBasePolymatroid (P : Polymatroid α) :
    P.toBasePolymatroid.exteriorPoly.coeff 1 =
      (∑ i ∈ P.finite_ground.toFinset, (P.rk (P.E \ {i}) : ℤ)) -
        ((P.finite_ground.toFinset.card : ℤ) - 1) * (P.r : ℤ) := by
  rw [coeff_one_exteriorPoly_toBasePolymatroid_eq_r_sub_sum, show ∑ i ∈ P.finite_ground.toFinset,
    ((P.r - P.rk (P.E \ {i}) : ℕ) : ℤ) = ∑ i ∈ P.finite_ground.toFinset,
      ((P.r : ℤ) - (P.rk (P.E \ {i}) : ℤ)) from Finset.sum_congr rfl fun i _ ↦
        Nat.cast_sub (P.rk_ground ▸ P.rk_mono Set.sdiff_subset),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring

private lemma sdiff_insert_eq (A B : Set α) (t : α) : A \ insert t B = (A \ {t}) \ B := by
  ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma insert_sdiff_insert_eq {A B : Set α} {t : α} (htA : t ∈ A) (htB : t ∉ B) :
    insert t (A \ insert t B) = A \ B := by
  classical
  ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun hxt ↦ ⟨hxt ▸ htA, hxt ▸ htB⟩)
      (fun ⟨hxA, hx⟩ ↦ ⟨hxA, fun h ↦ hx (Or.inr h)⟩),
    fun ⟨hxA, hxB⟩ ↦ if hxt : x = t then Or.inl hxt else Or.inr ⟨hxA, fun h ↦ h.elim hxt hxB⟩⟩

private lemma sdiff_erase_eq_insert [DecidableEq α] {A : Set α} {I : Finset α} {e : α}
    (heA : e ∈ A) : A \ ((I.erase e : Finset α) : Set α) = insert e (A \ (I : Set α)) := by
  ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase, Set.mem_insert_iff]
  exact ⟨fun ⟨hxA, hx⟩ ↦ if hxe : x = e then Or.inl hxe else Or.inr ⟨hxA, fun h ↦ hx ⟨hxe, h⟩⟩,
    fun h ↦ h.elim (fun hxe ↦ ⟨hxe ▸ heA, fun h ↦ h.1 hxe⟩) fun ⟨hxA, hx⟩ ↦ ⟨hxA, hx ∘ And.right⟩⟩

private lemma sdiff_insert_erase_eq [DecidableEq α] {A : Set α} {I : Finset α} {t e : α}
    (heA : e ∈ A) (het : e ≠ t) :
    A \ insert t ((I.erase e : Finset α) : Set α) = insert e (A \ insert t (I : Set α)) := by
  rw [sdiff_insert_eq, sdiff_insert_eq, sdiff_erase_eq_insert (show e ∈ A \ {t} from ⟨heA, het⟩)]

private lemma insert_sdiff_erase_complement [DecidableEq α] {E H : Finset α} {t : α}
    (htE : t ∈ E) (hH : H ⊆ E.erase t) : insert t H = E \ (E.erase t \ H) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun hxt ↦ ⟨hxt ▸ htE, fun h ↦ h.1.1 hxt⟩)
      (fun hxH ↦ ⟨(Finset.mem_erase.mp (hH hxH)).2, fun h ↦ h.2 hxH⟩),
    fun ⟨hxE, hx⟩ ↦ if hxt : x = t then Or.inl hxt
      else Or.inr (by by_contra hxH; exact hx ⟨⟨hxt, hxE⟩, hxH⟩)⟩

private lemma erase_sdiff_complement_eq_erase [DecidableEq α] {E H : Finset α} {t : α}
    (hH : H ⊆ E) : E.erase t \ (E \ H) = H.erase t := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun ⟨⟨hxt, hxE⟩, hx⟩ ↦ ⟨hxt, by by_contra hxH; exact hx ⟨hxE, hxH⟩⟩,
    fun ⟨hxt, hxH⟩ ↦ ⟨⟨hxt, hH hxH⟩, fun h ↦ h.2 hxH⟩⟩

private noncomputable def exteriorCoeffFormula (P : Polymatroid α) (i : ℕ) : ℤ :=
  (Nat.choose (P.r + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
    (Nat.choose (P.r + i - 1 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ)

/-- Base case `P.r = 0` of Theorem `\ref{connected-exterior2}`(i) for all `i : ℕ`. -/
theorem coeff_exteriorPoly_eq_of_r_eq_zero {P : Polymatroid α} (hr : P.r = 0) (i : ℕ) :
    P.toBasePolymatroid.exteriorPoly.coeff i = (Nat.choose (P.r + i - 1) i : ℤ) -
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (P.r + i - 1 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) := by
  have hhyp : ∀ j : ℕ, hyperplanesOfCorank P j = ∅ := fun j ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ by
      have := (mem_hyperplanesOfCorank_iff.mp hH).2.2.1; omega
  have hrkE : P.toBasePolymatroid.rk P.toBasePolymatroid.E = 0 := by
    rw [Polymatroid.toBasePolymatroid_E, Polymatroid.toBasePolymatroid_rk,
      Set.Finite.coe_toFinset, ← Polymatroid.r_def, hr]; rfl
  have htop : P.toBasePolymatroid = BasePolymatroid.uniformTop P.toBasePolymatroid.E 0 le_rfl := by
    convert BasePolymatroid.eq_uniformTop_of_rk_eq_ground (by rw [hrkE]) fun I hI _ ↦ ?_ using 2
    · exact hrkE.symm
    · have := P.toBasePolymatroid_isNonneg.rk_nonneg I
      have := P.toBasePolymatroid_isNonneg.rk_mono hI; omega
  rw [htop, BasePolymatroid.uniformTop_zero_exteriorPoly, hr]
  simp only [hhyp, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero,
    zero_add]
  cases i with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero]

private lemma coeff_exteriorPoly_of_isNonneg_rk_eq_one :
    ∀ (k : ℕ) (Q : BasePolymatroid α), Q.IsNonneg → Q.rk Q.E = 1 →
      (Q.E.filter (fun e ↦ Q.rk {e} ≠ 1)).card = k → ∀ i : ℕ,
        Q.exteriorPoly.coeff i = if i < (Q.E.filter (fun e ↦ Q.rk {e} = 1)).card then 1 else 0
  | 0, Q, hQ, hrk1, hk0, i => by
    classical
    have hall : ∀ e ∈ Q.E, Q.rk {e} = 1 := fun e he ↦ by
      by_contra hne
      exact Finset.notMem_empty e (Finset.card_eq_zero.mp hk0 ▸ Finset.mem_filter.mpr ⟨he, hne⟩)
    have hEne : Q.E.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, Q.rk_empty] at hrk1; omega
    have htop : Q = BasePolymatroid.uniformTop Q.E 1 zero_le_one := by
      convert BasePolymatroid.eq_uniformTop_of_rk_eq_ground (by rw [hrk1]; exact zero_le_one)
        fun I hI hIne ↦ ?_ using 2
      · exact hrk1.symm
      · obtain ⟨e, heI⟩ := hIne; have := hQ.rk_mono (Finset.singleton_subset_iff.mpr heI)
        have := hQ.rk_mono hI; rw [hall e (hI heI)] at *; omega
    have hEcard : (BasePolymatroid.uniformTop Q.E 1 zero_le_one).E.card = Q.E.card := rfl
    rw [Finset.filter_true_of_mem hall, htop,
      BasePolymatroid.coeff_uniformTop_exteriorPoly zero_le_one hEne i, hEcard]
    split_ifs with hi
    · cases i with
      | zero => simp
      | succ m =>
        rw [show (1 : ℤ) + ((m + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
          Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    · rfl
  | k + 1, Q, hQ, hrk1, hk, i => by
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (Q.E.filter (fun x ↦ Q.rk {x} ≠ 1)).card)
    obtain ⟨heE, herkne⟩ := Finset.mem_filter.mp he
    have herk0 : Q.rk {e} = 0 := by
      have := hQ.rk_nonneg {e}; have := hQ.rk_mono (Finset.singleton_subset_iff.mpr heE); omega
    have hdeg : Q.maxCoord e = Q.minCoord e := by
      have := hQ.minCoord_nonneg heE; have := BasePolymatroid.minCoord_le_maxCoord Q heE
      rw [BasePolymatroid.maxCoord_def] at *; omega
    have hdel_rk : (Q.delete {e}).rk (Q.delete {e}).E = 1 := by
      rw [BasePolymatroid.delete_E, BasePolymatroid.delete_rk, Finset.sdiff_idem]
      have hsub := Q.rk_submod (Q.E \ {e}) {e}
      rw [Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr heE),
        show (Q.E \ {e}) ∩ {e} = ∅ by ext x; simp, Q.rk_empty] at hsub
      have := hQ.rk_mono (Finset.sdiff_subset : Q.E \ {e} ⊆ Q.E); omega
    have hdel_sing : ∀ x, x ≠ e → (Q.delete {e}).rk {x} = Q.rk {x} := fun x hxe ↦ by
      rw [BasePolymatroid.delete_rk]; congr 1; ext y
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨And.left, fun hy ↦ ⟨hy, fun h ↦ hxe (hy.symm.trans h)⟩⟩
    have hflt1 : (Q.delete {e}).E.filter (fun x ↦ (Q.delete {e}).rk {x} = 1) =
        Q.E.filter (fun x ↦ Q.rk {x} = 1) := by
      ext x; simp only [Finset.mem_filter, BasePolymatroid.delete_E, Finset.mem_sdiff,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨hxE, hxe⟩, hrk⟩ ↦ ⟨hxE, hdel_sing x hxe ▸ hrk⟩, fun ⟨hxE, hrk⟩ ↦
        ⟨⟨hxE, fun h ↦ by subst h; omega⟩, by rwa [hdel_sing x (fun h ↦ by subst h; omega)]⟩⟩
    have hflt2 : (Q.delete {e}).E.filter (fun x ↦ (Q.delete {e}).rk {x} ≠ 1) =
        (Q.E.filter (fun x ↦ Q.rk {x} ≠ 1)).erase e := by
      ext x; simp only [Finset.mem_filter, BasePolymatroid.delete_E, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun ⟨⟨hxE, hxe⟩, hrk⟩ ↦ ⟨hxe, hxE, by rwa [hdel_sing x hxe] at hrk⟩,
        fun ⟨hxe, hxE, hrk⟩ ↦ ⟨⟨hxE, hxe⟩, by rwa [hdel_sing x hxe]⟩⟩
    rw [Q.exteriorPoly_eq_delete_of_maxCoord_eq_minCoord heE hdeg,
      coeff_exteriorPoly_of_isNonneg_rk_eq_one k (Q.delete {e}) (hQ.delete {e}) hdel_rk
        (by rw [hflt2, Finset.card_erase_of_mem he]; omega) i, hflt1]

/-- Base case `P.r = 1` of Theorem `\ref{connected-exterior2}`(i) for all `i : ℕ`. -/
theorem coeff_exteriorPoly_eq_of_r_eq_one {P : Polymatroid α} (hr : P.r = 1) (i : ℕ) :
    P.toBasePolymatroid.exteriorPoly.coeff i = (Nat.choose (P.r + i - 1) i : ℤ) -
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (P.r + i - 1 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) := by
  classical
  let E := P.finite_ground.toFinset; let S := E.filter (fun e ↦ P.rk {e} = 1)
  have hrk_iff : ∀ X : Set α, X ⊆ P.E → (P.rk X = 1 ↔ ∃ e ∈ X, P.rk {e} = 1) := fun X hXE ↦
    ⟨fun hX1 ↦ by
      by_contra hnone; push Not at hnone; have hXfin := P.finite_ground.subset hXE
      have hle := P.rk_le_sum_singleton hXfin
      have hsum0 : ∑ e ∈ hXfin.toFinset, P.rk {e} = 0 := Finset.sum_eq_zero fun e he ↦ by
        have heX := hXfin.mem_toFinset.mp he
        have := P.rk_ground ▸ P.rk_mono (Set.singleton_subset_iff.mpr (hXE heX))
        have := hnone e heX; omega
      omega,
     fun ⟨e, heX, he1⟩ ↦ by
      have := P.rk_mono (Set.singleton_subset_iff.mpr heX)
      have := P.rk_ground ▸ P.rk_mono hXE; omega⟩
  have hhyp_eq : ∀ j : ℕ, hyperplanesOfCorank P j = if j = S.card then {E \ S} else ∅ := by
    intro j; ext H
    have hH_iff : H ∈ hyperplanesOfCorank P j ↔ H = E \ S ∧ j = S.card :=
      ⟨fun hH ↦ by
        obtain ⟨hHE, hflatH, hrkH, hcard⟩ := mem_hyperplanesOfCorank_iff.mp hH
        have hHeq : H = E \ S := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, S, E]
          refine ⟨fun heH ↦ ⟨P.finite_ground.mem_toFinset.mpr (hHE heH), fun ⟨_, he1⟩ ↦ ?_⟩,
            fun ⟨heE, hne1⟩ ↦ ?_⟩
          · have := (hrk_iff (H : Set α) hHE).mpr ⟨e, Finset.mem_coe.mpr heH, he1⟩; omega
          · by_contra heH
            have heEH : e ∈ P.E \ (H : Set α) := ⟨P.finite_ground.mem_toFinset.mp heE, heH⟩
            have hlt := (isFlat_iff_forall.mp hflatH).2 e heEH
            have hle := P.rk_ground ▸ P.rk_mono (Set.insert_subset heEH.1 hHE)
            obtain ⟨x, hx, hx1⟩ := (hrk_iff _ (Set.insert_subset heEH.1 hHE)).mp (by omega)
            rcases Set.mem_insert_iff.mp hx with rfl | hxH
            · exact hne1 ⟨heE, hx1⟩
            · have := (hrk_iff (H : Set α) hHE).mpr ⟨x, hxH, hx1⟩; omega
        have hcardS := Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (fun e ↦ P.rk {e} = 1) E)
        subst hHeq; dsimp only [S, E] at hcard hcardS ⊢; exact ⟨rfl, by omega⟩,
       by
        rintro ⟨rfl, rfl⟩
        rw [mem_hyperplanesOfCorank_iff_sdiff (Finset.filter_subset (fun e ↦ P.rk {e} = 1) E)]
        change P.rk (P.E \ (S : Set α)) + 1 = P.r ∧ _ ∧ S.card = S.card
        have hrk0 : P.rk (P.E \ (S : Set α)) = 0 := by
          by_contra hne0
          have := P.rk_ground ▸ P.rk_mono (Set.sdiff_subset : P.E \ (S : Set α) ⊆ P.E)
          obtain ⟨e, he, he1⟩ := (hrk_iff (P.E \ (S : Set α)) Set.sdiff_subset).mp (by omega)
          exact he.2 ((Finset.mem_filter.mpr ⟨P.finite_ground.mem_toFinset.mpr he.1, he1⟩ : e ∈ S))
        refine ⟨by omega, fun e heS ↦ ?_, rfl⟩
        obtain ⟨heEmem, he1⟩ := Finset.mem_filter.mp (show e ∈ E.filter _ from heS)
        have heE := P.finite_ground.mem_toFinset.mp heEmem
        rw [sdiff_erase_eq_insert heE, hrk0, (hrk_iff _
          (Set.insert_subset heE Set.sdiff_subset)).mpr ⟨e, Set.mem_insert _ _, he1⟩]
        exact Nat.zero_lt_one⟩
    rw [hH_iff]; split_ifs with hj <;> simp [hj]
  have hrkB1 : P.toBasePolymatroid.rk P.toBasePolymatroid.E = 1 := by
    rw [Polymatroid.toBasePolymatroid_E, Polymatroid.toBasePolymatroid_rk,
      Set.Finite.coe_toFinset, ← Polymatroid.r_def, hr]; rfl
  have hfltB : P.toBasePolymatroid.E.filter (fun e ↦ P.toBasePolymatroid.rk {e} = 1) = S := by
    ext e; simp [Polymatroid.toBasePolymatroid_E, Polymatroid.toBasePolymatroid_rk, S, E]
  rw [coeff_exteriorPoly_of_isNonneg_rk_eq_one _ P.toBasePolymatroid
    P.toBasePolymatroid_isNonneg hrkB1 rfl i, hfltB, hr]
  have hcongr : ∀ j ∈ Finset.range (i + 1),
      (Nat.choose (1 + i - 1 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) =
        if j = S.card then 1 else 0 := fun j _ ↦ by
    rw [hhyp_eq j]; split_ifs with hj
    · rw [Finset.card_singleton, Nat.cast_one, mul_one, show 1 + i - 1 - j = i - j by omega,
        Nat.choose_self, Nat.cast_one]
    · simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', show 1 + i - 1 = i by omega,
    Nat.choose_self, Nat.cast_one]
  simp only [Finset.mem_range, Nat.lt_succ_iff]; split_ifs <;> omega

/-- Claim 1 (`L313`): when `(2 : ℕ∞) < eRCut P 2`, `|H_1(P)| ≤ 1`. -/
theorem card_hyperplanesOfCorank_one_le_one (P : Polymatroid α)
    (hlt : (2 : ℕ∞) < eRCut P 2) : (hyperplanesOfCorank P 1).card ≤ 1 := by
  classical
  by_contra hgt
  obtain ⟨H₁, hH₁, H₂, hH₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (hyperplanesOfCorank P 1).card)
  obtain ⟨x₁, hx₁E, rfl, hrk₁⟩ := hyperplane_one_eq_erase hH₁
  obtain ⟨x₂, hx₂E, rfl, hrk₂⟩ := hyperplane_one_eq_erase hH₂
  have hxne : x₁ ≠ x₂ := fun h ↦ hne (by subst h; rfl)
  have hsub := P.rk_submod (P.E \ {x₁}) (P.E \ {x₂})
  have hu : (P.E \ {x₁}) ∪ (P.E \ {x₂}) = P.E := by
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim And.left And.left, fun heE ↦
      if he1 : e = x₁ then Or.inr ⟨heE, he1 ▸ hxne⟩ else Or.inl ⟨heE, he1⟩⟩
  have hint : (P.E \ {x₁}) ∩ (P.E \ {x₂}) = P.E \ ({x₁, x₂} : Set α) := by
    ext e; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hu, hint, P.rk_ground] at hsub
  have hcut := r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut
    (Set.insert_subset (P.finite_ground.mem_toFinset.mp hx₁E)
      (Set.singleton_subset_iff.mpr (P.finite_ground.mem_toFinset.mp hx₂E)))
    (by rw [Set.ncard_pair hxne]; exact hlt)
  omega

/-- Existence of a non-coloop element `t ∈ P.E` (`P.rk (P.E \ {t}) = P.r`) whenever `2 ≤ P.r` and
`(2 : ℕ∞) < eRCut P 2` (`L317–320`). -/
theorem exists_rk_sdiff_singleton_eq_r (P : Polymatroid α) (hr : 2 ≤ P.r)
    (hlt : (2 : ℕ∞) < eRCut P 2) : ∃ t ∈ P.E, P.rk (P.E \ {t}) = P.r := by
  classical
  have hnc := ENat.natCast_lt_natCast.mp (lt_of_lt_of_le hlt (eRCut_le_ncard_of_le P hr))
  rw [Set.ncard_eq_toFinset_card P.E P.finite_ground] at hnc
  have h1 := card_hyperplanesOfCorank_one_le_one P hlt
  have hsum := card_hyperplanesOfCorank_one_eq_sum P (lt_trans (by norm_num) hlt)
  by_contra hnone; push Not at hnone
  have hge3 : (3 : ℤ) ≤ ∑ i ∈ P.finite_ground.toFinset, ((P.r - P.rk (P.E \ {i}) : ℕ) : ℤ) :=
    calc (3 : ℤ) ≤ (P.finite_ground.toFinset.card : ℤ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hnc)
      _ = ∑ _ ∈ P.finite_ground.toFinset, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ P.finite_ground.toFinset, ((P.r - P.rk (P.E \ {i}) : ℕ) : ℤ) :=
        Finset.sum_le_sum fun i hi ↦ by
          have := P.rk_ground ▸ P.rk_mono (Set.sdiff_subset : P.E \ {i} ⊆ P.E)
          have := hnone i (P.finite_ground.mem_toFinset.mp hi); omega
  omega

private lemma loop_contract_step {P : Polymatroid α} {t : α} (ht : t ∈ P.E) (ht0 : P.rk {t} = 0) :
    P.toBasePolymatroid.exteriorPoly = (P.contract {t}).toBasePolymatroid.exteriorPoly ∧
      (P.contract {t}).r = P.r ∧ (∀ j : ℕ,
        (hyperplanesOfCorank (P.contract {t}) j).card = (hyperplanesOfCorank P j).card) := by
  classical
  have hrk_ins : ∀ X : Set α, P.rk (insert t X) = P.rk X := fun X ↦ by
    have : P.rk (insert t X) ≤ P.rk X + P.rk {t} := by
      rw [← Set.singleton_union]; exact (P.rk_union_le_add {t} X).trans_eq (add_comm _ _)
    have := P.rk_mono (Set.subset_insert t X); omega
  have hcon_r : (P.contract {t}).r = P.r := by
    rw [Polymatroid.r_def, Polymatroid.contract_ground, Polymatroid.contract_rk,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr ht), P.rk_ground, ht0, Nat.sub_zero]
  have hdeg : P.toBasePolymatroid.maxCoord t = P.toBasePolymatroid.minCoord t := by
    have htB := P.finite_ground.mem_toFinset.mpr ht
    have := P.toBasePolymatroid_isNonneg.minCoord_nonneg htB
    have hle := P.toBasePolymatroid.minCoord_le_maxCoord htB
    rw [← cast_polyMaxCoord_eq_maxCoord, polyMaxCoord_def, ht0, Nat.cast_zero] at hle ⊢; omega
  refine ⟨by rw [P.toBasePolymatroid.exteriorPoly_eq_contract_of_maxCoord_eq_minCoord
      (P.finite_ground.mem_toFinset.mpr ht) hdeg, ← Finset.coe_singleton,
      Polymatroid.toBasePolymatroid_contract], hcon_r, fun j ↦ ?_⟩
  have havoid : avoidingHyperplanes P t j = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ by
      obtain ⟨hHm, htH⟩ := mem_avoidingHyperplanes_iff.mp hH
      have hlt := (isFlat_iff_forall.mp (mem_hyperplanesOfCorank_iff.mp hHm).2.1).2 t ⟨ht, htH⟩
      rw [hrk_ins] at hlt; omega
  rw [card_hyperplanesOfCorank_eq_card_sdiff_avoiding_of_rank_shift ht 0 j
    (Polymatroid.contract_ground P {t}) (by omega) (fun I hI _ ↦ by
      rw [Polymatroid.contract_rk, Set.union_singleton,
        insert_sdiff_insert_eq ht fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl,
        ht0, Nat.sub_zero, Nat.add_zero]), havoid, Finset.sdiff_empty]

/-- Claim 2(i) (`L325`): hyperplane count identity for `eraseSlicePolymatroid P ht hj` when
`1 ≤ j ≤ P.rk {t}`. -/
theorem card_hyperplanesOfCorank_eraseSlice_add_avoiding {P : Polymatroid α} {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) (hj1 : 1 ≤ j) {q : ℕ}
    (hq : j = (P.rk {t} : ℤ) ∨ ((q + 1 : ℕ) : ℕ∞) < eRCut P 2) :
    (hyperplanesOfCorank (eraseSlicePolymatroid P ht hj) q).card +
      (avoidingHyperplanes P t q).card = (hyperplanesOfCorank P q).card := by
  classical
  let Q := eraseSlicePolymatroid P ht hj; let k := j.toNat
  have hkle : k ≤ P.rk {t} := by
    have hmax := (mem_polyCoordRange_iff.mp hj).2; rw [polyMaxCoord_def] at hmax; omega
  have hkr : k ≤ P.r := hkle.trans (P.rk_ground ▸ P.rk_mono (Set.singleton_subset_iff.mpr ht))
  have hQr : Q.r + k = P.r := by have := eraseSlicePolymatroid_r P ht hj; dsimp only [Q, k]; omega
  rw [card_hyperplanesOfCorank_eq_card_sdiff_avoiding_of_rank_shift ht k q
    (eraseSlicePolymatroid_ground P ht hj) hQr (fun I hI hIcard ↦ by
      have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
      have hIE : (I : Set α) ⊆ P.E := fun x hx ↦
        P.finite_ground.mem_toFinset.mp (Finset.mem_of_mem_erase (hI (Finset.mem_coe.mp hx)))
      have hk_le : k ≤ P.rk (P.E \ (I : Set α)) :=
        hkle.trans (P.rk_mono (Set.singleton_subset_iff.mpr ⟨ht, htI⟩))
      have hbound : P.rk (P.E \ (I : Set α)) ≤ P.rk (P.E \ insert t (I : Set α)) + k := by
        rcases hq with hjeq | hlt
        · rw [show k = P.rk {t} by omega, ← insert_sdiff_insert_eq ht htI, ← Set.singleton_union]
          exact (P.rk_union_le_add {t} _).trans_eq (add_comm _ _)
        · have hnc : (insert t (I : Set α)).ncard ≤ q + 1 := by
            rw [Set.ncard_insert_of_notMem htI (Finset.finite_toSet I), Set.ncard_coe_finset]; omega
          have hcut := r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut (Set.insert_subset ht hIE)
            (lt_of_le_of_lt (Nat.cast_le.mpr hnc) hlt)
          have := P.rk_ground ▸ P.rk_mono (Set.sdiff_subset : P.E \ (I : Set α) ⊆ P.E); omega
      have hsubI : P.E \ insert t (I : Set α) ⊆ P.E \ {t} := by
        rw [sdiff_insert_eq]; exact Set.sdiff_subset
      have hrkQ := eraseSlicePolymatroid_rk_of_subset P ht hj hsubI
      rw [insert_sdiff_insert_eq ht htI] at hrkQ; dsimp only [Q, k] at hrkQ ⊢; omega),
    card_sdiff_add_card_avoidingHyperplanes]

/-- Claim 2(ii) (`L326`): hyperplane count identity for `P.delete {t}` when
`P.rk (P.E \ {t}) = P.r` and `(q + 1 : ℕ∞) < eRCut P 2`. -/
theorem card_hyperplanesOfCorank_delete_add_avoiding {P : Polymatroid α} {t : α} (ht : t ∈ P.E)
    (htr : P.rk (P.E \ {t}) = P.r) {q : ℕ} (hq : ((q + 1 : ℕ) : ℕ∞) < eRCut P 2) :
    (hyperplanesOfCorank (P.delete {t}) q).card + (avoidingHyperplanes P t q).card =
      (hyperplanesOfCorank P q).card + (avoidingHyperplanes P t (q + 1)).card := by
  classical
  let E := P.finite_ground.toFinset; have htE : t ∈ E := P.finite_ground.mem_toFinset.mpr ht
  have hdel_r : (P.delete {t}).r = P.r := by
    rw [Polymatroid.r_def, Polymatroid.delete_ground,
      Polymatroid.delete_rk_of_subset P Set.Subset.rfl, htr]
  have htoDel : (P.delete {t}).finite_ground.toFinset = E.erase t := by
    ext e; simp [E, Polymatroid.delete_ground, and_comm]
  have hmem_del : ∀ I : Finset α, I ⊆ E.erase t →
      ((P.delete {t}).finite_ground.toFinset \ I ∈ hyperplanesOfCorank (P.delete {t}) q ↔
        P.rk (P.E \ insert t (I : Set α)) + 1 = P.r ∧
          (∀ e ∈ I, P.rk (P.E \ insert t (I : Set α)) <
            P.rk (P.E \ insert t ((I.erase e : Finset α) : Set α))) ∧ I.card = q) := fun I hI ↦ by
    rw [hyperplane_minor_sdiff_iff (Polymatroid.delete_ground P {t}) hI, hdel_r,
      Polymatroid.delete_rk_of_subset P (by rw [sdiff_insert_eq]; exact Set.sdiff_subset)]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun e _ ↦ by
      rw [Polymatroid.delete_rk_of_subset P (by rw [sdiff_insert_eq]; exact Set.sdiff_subset)]
  let A := (hyperplanesOfCorank P q \ avoidingHyperplanes P t q).image (fun H ↦ H.erase t)
  let B := avoidingHyperplanes P t (q + 1)
  have ht_of_mem : ∀ H ∈ hyperplanesOfCorank P q \ avoidingHyperplanes P t q, t ∈ H := fun H hH ↦ by
    by_contra hnot
    exact (Finset.mem_sdiff.mp hH).2
      (mem_avoidingHyperplanes_iff.mpr ⟨(Finset.mem_sdiff.mp hH).1, hnot⟩)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun K hKA hKB ↦ by
    obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hKA
    obtain ⟨_, _, hrkH', _⟩ := mem_hyperplanesOfCorank_iff.mp (Finset.mem_sdiff.mp hH').1
    obtain ⟨hKB_mem, htK⟩ := mem_avoidingHyperplanes_iff.mp hKB
    obtain ⟨_, hflatK, hrkK, _⟩ := mem_hyperplanesOfCorank_iff.mp hKB_mem
    have hins : insert t ((H'.erase t : Finset α) : Set α) = (H' : Set α) := by
      rw [Finset.coe_erase, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem (Finset.mem_coe.mpr (ht_of_mem H' hH'))]
    have hlt := (isFlat_iff_forall.mp hflatK).2 t ⟨ht, htK⟩; rw [hins] at hlt; omega
  have hunion : hyperplanesOfCorank (P.delete {t}) q = A ∪ B := by
    ext K; rw [Finset.mem_union]; refine ⟨fun hK ↦ ?_, ?_⟩
    · have hKE : (K : Set α) ⊆ P.E \ {t} :=
        Polymatroid.delete_ground P {t} ▸ (mem_hyperplanesOfCorank_iff.mp hK).1
      have hKsub : K ⊆ E.erase t := fun x hx ↦
        Finset.mem_erase.mpr ⟨(hKE hx).2, P.finite_ground.mem_toFinset.mpr (hKE hx).1⟩
      let I := E.erase t \ K
      obtain ⟨hrkK, hflatK, hqI⟩ := (hmem_del I Finset.sdiff_subset).mp
        (by rw [htoDel, Finset.sdiff_sdiff_eq_self hKsub]; exact hK)
      have hIsubP : I ⊆ E := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
      have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (Finset.sdiff_subset h)).1 rfl
      have hle := insert_sdiff_insert_eq ht htI ▸
        P.rk_mono (Set.subset_insert t (P.E \ insert t (I : Set α)))
      have hle_r := P.rk_ground ▸ P.rk_mono (Set.sdiff_subset : P.E \ (I : Set α) ⊆ P.E)
      rcases eq_or_lt_of_le hle with heq | hlt
      · refine Or.inl (Finset.mem_image.mpr ⟨insert t K, ?_,
          Finset.erase_insert fun h ↦ (Finset.mem_erase.mp (hKsub h)).1 rfl⟩)
        have hins_eq := insert_sdiff_erase_complement htE hKsub
        rw [Finset.mem_sdiff, mem_avoidingHyperplanes_iff, hins_eq,
          mem_hyperplanesOfCorank_iff_sdiff hIsubP]
        refine ⟨⟨by omega, fun e heI ↦ ?_, hqI⟩,
          fun hnot ↦ hnot.2 (hins_eq ▸ Finset.mem_insert_self t K)⟩
        have heE := P.finite_ground.mem_toFinset.mp (hIsubP heI)
        have het : e ≠ t := (Finset.mem_erase.mp (Finset.sdiff_subset heI)).1
        have hlt := hflatK e heI; rw [sdiff_insert_erase_eq heE het] at hlt
        have hle_ins := P.rk_mono (Set.insert_subset_insert (a := e)
          (Set.sdiff_subset_sdiff_right (Set.subset_insert t (I : Set α)) :
            P.E \ insert t (I : Set α) ⊆ P.E \ (I : Set α)))
        rw [sdiff_erase_eq_insert heE]; omega
      · refine Or.inr (mem_avoidingHyperplanes_iff.mpr ⟨?_,
          fun h ↦ (Finset.mem_erase.mp (hKsub h)).1 rfl⟩)
        have hK_eq : K = E \ insert t I := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, I]
          exact ⟨fun hxK ↦ ⟨(Finset.mem_erase.mp (hKsub hxK)).2, fun h ↦
              h.elim (fun hxt ↦ (Finset.mem_erase.mp (hKsub hxK)).1 hxt) (fun h ↦ h.2 hxK)⟩,
            fun ⟨hxE, hx⟩ ↦ by
              by_contra hxK; exact hx (Or.inr ⟨⟨fun hxt ↦ hx (Or.inl hxt), hxE⟩, hxK⟩)⟩
        rw [hK_eq, mem_hyperplanesOfCorank_iff_sdiff (Finset.insert_subset_iff.mpr ⟨htE, hIsubP⟩),
          Finset.coe_insert]
        refine ⟨by omega, fun e he ↦ ?_, by rw [Finset.card_insert_of_notMem htI, hqI]⟩
        rcases Finset.mem_insert.mp he with rfl | heI
        · rw [Finset.erase_insert htI]; exact hlt
        · have heE := P.finite_ground.mem_toFinset.mp (hIsubP heI)
          have het : e ≠ t := (Finset.mem_erase.mp (Finset.sdiff_subset heI)).1
          have her : (insert t I).erase e = insert t (I.erase e) := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert]
            exact ⟨fun ⟨hxe, h⟩ ↦ h.elim Or.inl (fun hxI ↦ Or.inr ⟨hxe, hxI⟩),
              fun h ↦ h.elim (fun hxt ↦ ⟨hxt ▸ het.symm, Or.inl hxt⟩)
                (fun ⟨hxe, hxI⟩ ↦ ⟨hxe, Or.inr hxI⟩)⟩
          have hlt' := hflatK e heI; rw [sdiff_insert_erase_eq heE het] at hlt'
          rw [her, Finset.coe_insert, sdiff_insert_erase_eq heE het]; omega
    · rintro (hKA | hKB)
      · obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hKA
        have htH' := ht_of_mem H' hH'
        have hH'sub : H' ⊆ E := fun x hx ↦ P.finite_ground.mem_toFinset.mpr
          ((mem_hyperplanesOfCorank_iff.mp (Finset.mem_sdiff.mp hH').1).1 hx)
        let I := E \ H'
        obtain ⟨hrkH', hflatH', hqI⟩ := (mem_hyperplanesOfCorank_iff_sdiff Finset.sdiff_subset).mp
          (by rw [Finset.sdiff_sdiff_eq_self hH'sub]; exact (Finset.mem_sdiff.mp hH').1)
        change P.rk (P.E \ (I : Set α)) + 1 = P.r at hrkH'; change I.card = q at hqI
        have hIsub : I ⊆ E.erase t := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxt ↦ (Finset.mem_sdiff.mp hx).2 (hxt ▸ htH'),
            (Finset.mem_sdiff.mp hx).1⟩
        have htI : t ∉ I := fun h ↦ (Finset.mem_sdiff.mp h).2 htH'
        have hnc : (insert t (I : Set α)).ncard ≤ q + 1 := by
          rw [Set.ncard_insert_of_notMem htI (Finset.finite_toSet I), Set.ncard_coe_finset]; omega
        have hcut := r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut
          (Set.insert_subset ht fun x hx ↦
            P.finite_ground.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1)
          (lt_of_le_of_lt (Nat.cast_le.mpr hnc) hq)
        change P.r + 1 ≤ P.rk (P.E \ insert t (I : Set α)) + 2 at hcut
        have hle_sdiff := P.rk_mono (show P.E \ insert t (I : Set α) ⊆ P.E \ (I : Set α) from
          Set.sdiff_subset_sdiff_right (Set.subset_insert t (I : Set α)))
        have herI : (P.delete {t}).finite_ground.toFinset \ I = H'.erase t := by
          rw [htoDel]; exact erase_sdiff_complement_eq_erase hH'sub
        rw [← herI, hmem_del I hIsub]; refine ⟨by omega, fun e heI ↦ ?_, hqI⟩
        have heE := P.finite_ground.mem_toFinset.mp (Finset.sdiff_subset heI)
        have het : e ≠ t := fun hxt ↦ htI (hxt ▸ heI)
        have hlt := hflatH' e heI
        change P.rk (P.E \ (I : Set α)) < P.rk (P.E \ ((I.erase e : Finset α) : Set α)) at hlt
        rw [sdiff_erase_eq_insert heE] at hlt; rw [sdiff_insert_erase_eq heE het]
        have hsub := P.rk_submod (P.E \ (I : Set α)) (insert e (P.E \ insert t (I : Set α)))
        have hu : (P.E \ (I : Set α)) ∪ insert e (P.E \ insert t (I : Set α)) =
            insert e (P.E \ (I : Set α)) := by
          ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]; tauto
        have hint : (P.E \ (I : Set α)) ∩ insert e (P.E \ insert t (I : Set α)) =
            P.E \ insert t (I : Set α) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff]
          exact ⟨fun ⟨⟨_, hxI⟩, h⟩ ↦
              h.elim (fun hxe ↦ absurd (hxe ▸ Finset.mem_coe.mpr heI) hxI) id,
            fun ⟨hxE, hx⟩ ↦ ⟨⟨hxE, fun h ↦ hx (Or.inr h)⟩, Or.inr ⟨hxE, hx⟩⟩⟩
        rw [hu, hint] at hsub; omega
      · obtain ⟨hKB_mem, htK⟩ := mem_avoidingHyperplanes_iff.mp hKB
        obtain ⟨hKE', hflatK, hrkK, _⟩ := mem_hyperplanesOfCorank_iff.mp hKB_mem
        have hKE₀ : (K : Set α) ⊆ P.E \ {t} := fun x hx ↦
          ⟨hKE' hx, fun hxt ↦ htK (hxt ▸ Finset.mem_coe.mp hx)⟩
        have hKE : (K : Set α) ⊆ (P.delete {t}).E := by rwa [Polymatroid.delete_ground]
        rw [mem_hyperplanesOfCorank_iff, Polymatroid.delete_rk_of_subset P hKE₀, hdel_r]
        refine ⟨hKE, isFlat_iff_forall.mpr ⟨hKE, fun e he ↦ ?_⟩, hrkK, ?_⟩
        · rw [Polymatroid.delete_ground] at he; rw [Polymatroid.delete_rk_of_subset P hKE₀,
            Polymatroid.delete_rk_of_subset P (Set.insert_subset he.1 hKE₀)]
          exact (isFlat_iff_forall.mp hflatK).2 e ⟨he.1.1, he.2⟩
        · rw [htoDel, Finset.card_erase_of_mem htE]
          dsimp only [E] at *; have := Finset.card_pos.mpr ⟨t, htE⟩; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn fun H₁ hH₁ H₂ hH₂ h ↦ by
      rw [← Finset.insert_erase (ht_of_mem H₁ hH₁), ← Finset.insert_erase (ht_of_mem H₂ hH₂), h]]
  have := card_sdiff_add_card_avoidingHyperplanes P t q; dsimp only [B]; omega

private lemma choose_hockey_stick_nat (a : ℕ) :
    ∀ (c b : ℕ), (Nat.choose (a + b) (b + 1) : ℤ) +
        ∑ k ∈ Finset.range c, (Nat.choose ((a + c - k) + b - 1) b : ℤ) =
      (Nat.choose ((a + c) + b) (b + 1) : ℤ)
  | 0, _ => by simp
  | c + 1, b => by
    rw [Finset.sum_range_succ, ← add_assoc, Finset.sum_congr rfl fun k hk ↦ show
      (Nat.choose ((a + (c + 1) - k) + b - 1) b : ℤ) =
        (Nat.choose (((a + 1) + c - k) + b - 1) b : ℤ) by
          rw [Finset.mem_range] at hk; congr 2; omega,
      show (a + (c + 1) - c) + b - 1 = a + b by omega, add_right_comm,
      show (Nat.choose (a + b) (b + 1) : ℤ) + (Nat.choose (a + b) b : ℤ) =
        (Nat.choose ((a + 1) + b) (b + 1) : ℤ) by
          rw [show (a + 1) + b = (a + b) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add,
            add_comm],
      choose_hockey_stick_nat (a + 1) c b]
    congr 2; omega

private lemma telescoping_avoiding_sum (P : Polymatroid α) (t : α) (m : ℕ) :
    ∑ q ∈ Finset.range (m + 1),
        (Nat.choose (P.r + m - q) (m + 1 - q) : ℤ) * ((avoidingHyperplanes P t q).card : ℤ) -
      ∑ q ∈ Finset.range (m + 1),
        (Nat.choose (P.r + m - 1 - q) (m - q) : ℤ) *
          ((avoidingHyperplanes P t (q + 1)).card : ℤ) =
      -((avoidingHyperplanes P t (m + 1)).card : ℤ) := by
  have h1 : ∑ q ∈ Finset.range (m + 1),
      (Nat.choose (P.r + m - q) (m + 1 - q) : ℤ) * ((avoidingHyperplanes P t q).card : ℤ) =
      ∑ q ∈ Finset.range m,
        (Nat.choose (P.r + m - (q + 1)) (m - q) : ℤ) *
          ((avoidingHyperplanes P t (q + 1)).card : ℤ) := by rw [Finset.sum_range_succ']; simp
  rw [h1, Finset.sum_congr rfl fun q _ ↦ show
    (Nat.choose (P.r + m - (q + 1)) (m - q) : ℤ) * ((avoidingHyperplanes P t (q + 1)).card : ℤ) =
      (Nat.choose (P.r + m - 1 - q) (m - q) : ℤ) * ((avoidingHyperplanes P t (q + 1)).card : ℤ) by
        rw [show P.r + m - (q + 1) = P.r + m - 1 - q by omega],
    Finset.sum_range_succ]; simp

private lemma exteriorCoeffFormula_step {P : Polymatroid α} {t : α} (ht : t ∈ P.E)
    (htr : P.rk (P.E \ {t}) = P.r) (htpos : 0 < P.rk {t}) {m : ℕ}
    (hi : ((m + 1 + 1 : ℕ) : ℕ∞) < eRCut P 2)
    (hkmem : ∀ k : ℕ, k ≤ P.rk {t} → (k : ℤ) ∈ polyCoordRange P t) :
    exteriorCoeffFormula (P.contract {t}) (m + 1 + 1) +
      ∑ k ∈ Finset.range (P.rk {t}), (if hk : k ≤ P.rk {t} then
        exteriorCoeffFormula (eraseSlicePolymatroid P ht (hkmem k hk)) (m + 1) else 0) =
      exteriorCoeffFormula P (m + 1 + 1) := by
  let c := P.rk {t}; let C : ℕ → ℕ → ℤ := fun a b ↦ (Nat.choose a b : ℤ)
  let H : ℕ → ℤ := fun q ↦ ((hyperplanesOfCorank P q).card : ℤ)
  let A : ℕ → ℤ := fun q ↦ ((avoidingHyperplanes P t q).card : ℤ)
  let sl : ℕ → Polymatroid α := fun k ↦
    eraseSlicePolymatroid P ht (hkmem (min k c) (Nat.min_le_right k c))
  have hc1 : 1 ≤ c := htpos
  have hcr : c ≤ P.r := P.rk_ground ▸ P.rk_mono (Set.singleton_subset_iff.mpr ht)
  have hsl_eq : ∀ k (hk : k ≤ c), sl k = eraseSlicePolymatroid P ht (hkmem k hk) := fun k hk ↦ by
    dsimp only [sl]; congr 1; exact Nat.cast_inj.mpr (Nat.min_eq_left hk)
  have hsl_r : ∀ k ≤ c, (sl k).r = P.r - k := fun k hk ↦ by
    rw [hsl_eq k hk, eraseSlicePolymatroid_r P ht]; simp
  have hcon_r : (P.contract {t}).r = P.r - c := by
    rw [Polymatroid.r_def, Polymatroid.contract_ground, Polymatroid.contract_rk,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr ht), P.rk_ground]
  have hcon_hyp : ∀ q, ((hyperplanesOfCorank (P.contract {t}) q).card : ℤ) = H q - A q := fun q ↦ by
    have hce : eraseSlicePolymatroid P ht (hkmem c le_rfl) = P.contract {t} := by
      convert eraseSlicePolymatroid_maxCoord_eq_contract P ht using 2; rw [polyMaxCoord_def]
    have hcard := card_hyperplanesOfCorank_eraseSlice_add_avoiding ht (hkmem c le_rfl) (by omega)
      (Or.inl rfl) (q := q)
    rw [hce] at hcard; dsimp only [H, A]; omega
  have hdel_hyp : ∀ q ∈ Finset.range (m + 1 + 1),
      ((hyperplanesOfCorank (sl 0) q).card : ℤ) = H q - A q + A (q + 1) := fun q hq ↦ by
    have h0 : sl 0 = P.delete {t} := by
      rw [hsl_eq 0 (Nat.zero_le c)]; convert eraseSlicePolymatroid_minCoord_eq_delete P ht using 2
      rw [polyMinCoord_def, htr, Nat.sub_self, Nat.cast_zero]
    have hcard := card_hyperplanesOfCorank_delete_add_avoiding ht htr
      (lt_of_le_of_lt (Nat.cast_le.mpr (by have := Finset.mem_range.mp hq; omega)) hi) (q := q)
    rw [h0]; dsimp only [H, A]; omega
  have hmid_hyp : ∀ k ∈ Finset.range (c - 1), ∀ q ∈ Finset.range (m + 1 + 1),
      ((hyperplanesOfCorank (sl (k + 1)) q).card : ℤ) = H q - A q := fun k hk q hq ↦ by
    have hk' := Finset.mem_range.mp hk; rw [hsl_eq (k + 1) (by omega)]
    have hcard := card_hyperplanesOfCorank_eraseSlice_add_avoiding ht (hkmem (k + 1) (by omega))
      (by omega) (Or.inr (lt_of_le_of_lt (Nat.cast_le.mpr (by
        have := Finset.mem_range.mp hq; omega)) hi)) (q := q)
    dsimp only [H, A]; omega
  have hrc : Finset.range c = Finset.range ((c - 1) + 1) := by congr 1; omega
  have hhs_all : ∀ b : ℕ, C ((P.r - c) + b) (b + 1) + (C (P.r + b - 1) b +
      ∑ k ∈ Finset.range (c - 1), C ((P.r - (k + 1)) + b - 1) b) = C (P.r + b) (b + 1) :=
    fun b ↦ by
      have h0 := choose_hockey_stick_nat (P.r - c) c b
      rw [show (P.r - c) + c = P.r by dsimp only [c] at *; omega, hrc, Finset.sum_range_succ',
        add_comm _ ((Nat.choose _ _ : ℕ) : ℤ), ← add_assoc, add_assoc, Nat.sub_zero] at h0
      exact h0
  have hsum_split : ∑ k ∈ Finset.range c, (if hk : k ≤ c then
      exteriorCoeffFormula (eraseSlicePolymatroid P ht (hkmem k hk)) (m + 1) else 0) =
      exteriorCoeffFormula (sl 0) (m + 1) +
        ∑ k ∈ Finset.range (c - 1), exteriorCoeffFormula (sl (k + 1)) (m + 1) := by
    rw [hrc, Finset.sum_range_succ', add_comm,
      dite_eq_left_of_eq_true (eq_true (Nat.zero_le c)), hsl_eq 0 (Nat.zero_le c)]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [dite_eq_left_of_eq_true (eq_true (by omega)), hsl_eq (k + 1) (by omega)]
  dsimp only [c] at hsum_split ⊢; rw [hsum_split]
  simp only [exteriorCoeffFormula, hcon_r, hsl_r 0 (Nat.zero_le c), Nat.sub_zero,
    Finset.sum_range_succ (n := m + 1 + 1), hcon_hyp (m + 1 + 1), Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.sum_sub_distrib]
  let Scon := ∑ q ∈ Finset.range (m + 1 + 1),
    C ((P.r - c) + (m + 1 - q)) ((m + 1 - q) + 1) * (H q - A q)
  let S0 := ∑ q ∈ Finset.range (m + 1 + 1),
    C (P.r + (m + 1) - 1 - q) (m + 1 - q) * (H q - A q + A (q + 1))
  let Smid := ∑ q ∈ Finset.range (m + 1 + 1),
    (∑ k ∈ Finset.range (c - 1), C ((P.r - (k + 1)) + (m + 1) - 1 - q) (m + 1 - q)) * (H q - A q)
  let Stot := ∑ q ∈ Finset.range (m + 1 + 1), C (P.r + (m + 1 + 1) - 1 - q) (m + 1 + 1 - q) * H q
  have hmid_rw : ∑ k ∈ Finset.range (c - 1), ∑ q ∈ Finset.range (m + 1 + 1),
      C ((sl (k + 1)).r + (m + 1) - 1 - q) (m + 1 - q) *
        ((hyperplanesOfCorank (sl (k + 1)) q).card : ℤ) = Smid := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk; rw [hsl_r (k + 1) (by omega), hmid_hyp k hk q hq]
  have h0_rw : ∑ q ∈ Finset.range (m + 1 + 1),
      C (P.r + (m + 1) - 1 - q) (m + 1 - q) * ((hyperplanesOfCorank (sl 0) q).card : ℤ) = S0 :=
    Finset.sum_congr rfl fun q hq ↦ by rw [hdel_hyp q hq]
  have hcon_rw : ∑ q ∈ Finset.range (m + 1 + 1),
      C ((P.r - c) + (m + 1 + 1) - 1 - q) (m + 1 + 1 - q) *
        ((hyperplanesOfCorank (P.contract {t}) q).card : ℤ) = Scon :=
    Finset.sum_congr rfl fun q hq ↦ by
      have := Finset.mem_range.mp hq; rw [hcon_hyp q]; dsimp only [C]; congr 3 <;> omega
  dsimp only [C, H, A]; rw [hmid_rw, h0_rw, hcon_rw]
  have hcomb : Scon + (S0 + Smid) = Stot + A (m + 1 + 1) := by
    have htel := congrArg Neg.neg (telescoping_avoiding_sum P t (m + 1))
    simp only [neg_sub, neg_neg] at htel; dsimp only [Scon, S0, Smid, Stot, C, A]
    rw [← htel, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← add_assoc,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_range.mp hq
    have hhs : C ((P.r - c) + (m + 1 - q)) ((m + 1 - q) + 1) +
        (C (P.r + (m + 1) - 1 - q) (m + 1 - q) +
          ∑ k ∈ Finset.range (c - 1), C ((P.r - (k + 1)) + (m + 1) - 1 - q) (m + 1 - q)) =
        C (P.r + (m + 1) - q) (m + 1 + 1 - q) := by
      have h0 := hhs_all (m + 1 - q); dsimp only [C] at h0 ⊢
      rw [show P.r + (m + 1) - 1 - q = P.r + (m + 1 - q) - 1 by omega,
        show P.r + (m + 1) - q = P.r + (m + 1 - q) by omega,
        show m + 1 + 1 - q = m + 1 - q + 1 by omega]
      convert h0 using 3; refine Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
    rw [show P.r + (m + 1 + 1) - 1 - q = P.r + (m + 1) - q by omega]
    linear_combination hhs * (H q - A q)
  have hbin_sum : ∑ k ∈ Finset.range (c - 1), C ((sl (k + 1)).r + (m + 1) - 1) (m + 1) =
      ∑ k ∈ Finset.range (c - 1), C ((P.r - (k + 1)) + (m + 1) - 1) (m + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk; rw [hsl_r (k + 1) (by omega)]
  have hmain' : C ((P.r - c) + (m + 1 + 1) - 1) (m + 1 + 1) +
      (C (P.r + (m + 1) - 1) (m + 1) +
        ∑ k ∈ Finset.range (c - 1), C ((P.r - (k + 1)) + (m + 1) - 1) (m + 1)) =
      C (P.r + (m + 1 + 1) - 1) (m + 1 + 1) := by
    simpa only [C, ← Nat.add_assoc, Nat.add_sub_cancel] using hhs_all (m + 1)
  linear_combination hmain' + hbin_sum - hcomb

private lemma coeff_exteriorPoly_eq_of_lt_eRCut_aux :
    ∀ (n : ℕ) (P : Polymatroid α), P.finite_ground.toFinset.card = n → ∀ (i : ℕ),
      (i : ℕ∞) < eRCut P 2 →
        P.toBasePolymatroid.exteriorPoly.coeff i = exteriorCoeffFormula P i := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hcard i hi
    rcases Nat.lt_or_ge P.r 2 with hrlt2 | hr2
    · exact if hr0 : P.r = 0 then coeff_exteriorPoly_eq_of_r_eq_zero hr0 i
        else coeff_exteriorPoly_eq_of_r_eq_one (by omega) i
    · cases i with
      | zero =>
        rw [coeff_zero_exteriorPoly_toBasePolymatroid, exteriorCoeffFormula, Finset.sum_range_one]
        simp
      | succ idx =>
        cases idx with
        | zero =>
          rw [coeff_one_exteriorPoly_toBasePolymatroid_eq_r_sub_sum,
            ← card_hyperplanesOfCorank_one_eq_sum P hi, exteriorCoeffFormula, Finset.sum_range_succ,
            Finset.sum_range_one]; simp
        | succ m =>
          obtain ⟨t, ht, htr⟩ := exists_rk_sdiff_singleton_eq_r P hr2
            (lt_of_le_of_lt (Nat.cast_le.mpr (by omega : 2 ≤ m + 1 + 1)) hi)
          have ht_card : ∀ (Q : Polymatroid α),
              Q.finite_ground.toFinset = P.finite_ground.toFinset.erase t →
              Q.finite_ground.toFinset.card < n := fun Q hQ ↦ by
            rw [hQ, Finset.card_erase_of_mem (P.finite_ground.mem_toFinset.mpr ht)]
            have := Finset.card_pos.mpr ⟨t, P.finite_ground.mem_toFinset.mpr ht⟩; omega
          have hcon_ih := ih _ (ht_card (P.contract {t})
            (by ext e; simp [Polymatroid.contract_ground, and_comm]))
            (P.contract {t}) rfl (m + 1 + 1) (lt_eRCut_contract_singleton ht hi)
          rcases Nat.eq_zero_or_pos (P.rk {t}) with ht0 | htpos
          · obtain ⟨hpoly, hcon_r, hcon_hyp⟩ := loop_contract_step ht ht0
            rw [hpoly, hcon_ih]; simp only [exteriorCoeffFormula, hcon_r, hcon_hyp]
          · have hmin' : (polyMinCoord P t : ℤ) = 0 := by
              rw [polyMinCoord_def, htr, Nat.sub_self, Nat.cast_zero]
            have hmax' : (polyMaxCoord P t : ℤ) = (P.rk {t} : ℤ) := by rw [polyMaxCoord_def]
            have hkmem : ∀ k : ℕ, k ≤ P.rk {t} → (k : ℤ) ∈ polyCoordRange P t := fun k hk ↦
              mem_polyCoordRange_iff.mpr
                ⟨by rw [hmin']; exact Int.natCast_nonneg k, by rw [hmax']; exact Nat.cast_le.mpr hk⟩
            have hsum_Ico :
                ∑ j ∈ (Finset.Ico (polyMinCoord P t : ℤ) (polyMaxCoord P t : ℤ)).attach,
                  (eraseSlicePolymatroid P ht (mem_polyCoordRange_iff.mpr
                    ⟨(Finset.mem_Ico.mp j.2).1,
                      (Finset.mem_Ico.mp j.2).2.le⟩)).toBasePolymatroid.exteriorPoly.coeff (m + 1) =
                ∑ k ∈ Finset.range (P.rk {t}), (if hk : k ≤ P.rk {t} then
                  exteriorCoeffFormula (eraseSlicePolymatroid P ht (hkmem k hk)) (m + 1) else 0) :=
              Finset.sum_bij (fun j _ ↦ j.1.toNat)
                (fun j _ ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp j.2; omega))
                (fun j₁ _ j₂ _ h ↦ Subtype.ext (by
                  have := Finset.mem_Ico.mp j₁.2; have := Finset.mem_Ico.mp j₂.2; omega))
                (fun k hk ↦ ⟨⟨(k : ℤ), Finset.mem_Ico.mpr
                  ⟨by rw [hmin']; exact Int.natCast_nonneg k,
                   by rw [hmax']; exact Nat.cast_lt.mpr (Finset.mem_range.mp hk)⟩⟩,
                  Finset.mem_attach _ _, Int.toNat_natCast k⟩) fun j _ ↦ by
                have hj := Finset.mem_Ico.mp j.2; have hkle : j.1.toNat ≤ P.rk {t} := by omega
                rw [dite_eq_left_of_eq_true (eq_true hkle), show eraseSlicePolymatroid P ht
                  (mem_polyCoordRange_iff.mpr ⟨hj.1, hj.2.le⟩) =
                  eraseSlicePolymatroid P ht (hkmem j.1.toNat hkle) by congr 1; omega]
                exact ih _ (ht_card _ (by ext e; simp [and_comm])) _ rfl (m + 1)
                  (lt_eRCut_eraseSlicePolymatroid ht (hkmem j.1.toNat hkle) (by omega) hi)
            rw [coeff_succ_exteriorPoly_toBasePolymatroid P ht (m + 1), hcon_ih, hsum_Ico]
            exact exteriorCoeffFormula_step ht htr htpos hi hkmem

/-- Theorem `\ref{connected-exterior2}`(i) (`L294`): for every polymatroid `P` and every `i : ℕ`
with `(i : ℕ∞) < eRCut P 2`,
`[y^i] X_P(y) = \binom{P.r + i - 1}{i} - \sum_{j=0}^i \binom{P.r + i - 1 - j}{i - j} |H_j(P)|`. -/
theorem coeff_exteriorPoly_eq_of_lt_eRCut (P : Polymatroid α) {i : ℕ} (hi : (i : ℕ∞) < eRCut P 2) :
    P.toBasePolymatroid.exteriorPoly.coeff i = (Nat.choose (P.r + i - 1) i : ℤ) -
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (P.r + i - 1 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) :=
  coeff_exteriorPoly_eq_of_lt_eRCut_aux P.finite_ground.toFinset.card P rfl i hi

/-- Natural-number guarded form of Theorem `\ref{connected-exterior2}`(i) when `2 ≤ P.r`. -/
theorem coeff_exteriorPoly_eq_of_lt_rCut (P : Polymatroid α) (hr : 2 ≤ P.r) {i : ℕ}
    (hi : i < rCut P 2) :
    P.toBasePolymatroid.exteriorPoly.coeff i = (Nat.choose (P.r + i - 1) i : ℤ) -
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (P.r + i - 1 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) :=
  coeff_exteriorPoly_eq_of_lt_eRCut P ((lt_rCut_iff hr).mp hi |> fun h ↦ lt_eRCut_iff.mpr h)

/-- Theorem `\ref{connected-exterior2}`(ii) (`L295`): for every polymatroid `P` and every `i : ℕ`
with `(i : ℕ∞) < eRPrimeCut P 2`,
`[x^i] I_P(x) = \binom{g + i - 1}{i} - \sum_{j=0}^i \binom{g + i - 1 - j}{i - j} |C_j(P)|`
where `g = excess P`. -/
theorem coeff_interiorPoly_eq_of_lt_eRPrimeCut (P : Polymatroid α) {i : ℕ}
    (hi : (i : ℕ∞) < eRPrimeCut P 2) :
    P.toBasePolymatroid.interiorPoly.coeff i = (Nat.choose (excess P + i - 1) i : ℤ) -
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (excess P + i - 1 - j) (i - j) : ℤ) * ((circuitsOfCard P j).card : ℤ) := by
  have h := coeff_exteriorPoly_eq_of_lt_eRCut P.dual (eRPrimeCut_eq_eRCut_dual P 2 ▸ hi)
  rw [dual_exteriorPoly_eq_interiorPoly, ← excess_eq_dual_r] at h
  simpa only [← card_circuitsOfCard_eq_card_hyperplanesOfCorank_dual] using h

/-- Natural-number guarded form of Theorem `\ref{connected-exterior2}`(ii) when `2 ≤ excess P`. -/
theorem coeff_interiorPoly_eq_of_lt_rPrimeCut (P : Polymatroid α) (hg : 2 ≤ excess P) {i : ℕ}
    (hi : i < rPrimeCut P 2) :
    P.toBasePolymatroid.interiorPoly.coeff i = (Nat.choose (excess P + i - 1) i : ℤ) -
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (excess P + i - 1 - j) (i - j) : ℤ) * ((circuitsOfCard P j).card : ℤ) :=
  coeff_interiorPoly_eq_of_lt_eRPrimeCut P
    ((lt_rPrimeCut_iff hg).mp hi |> fun h ↦ lt_eRPrimeCut_iff.mpr h)

end Main

end Papers.arxiv_2509_22142
