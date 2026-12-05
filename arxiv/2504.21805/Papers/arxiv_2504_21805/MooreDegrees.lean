module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.MooreEvaluation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degree Formulas for Specialized Moore Determinants and Dickson Quotients

This module formalizes Bullet 4 of Section 3 and Lemma 3.1 from Xiang-dong Hou and
Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse
Function"* (`arXiv:2504.21805`):

1. **Lemma 3.1 (`lemma_3_1`)**: when $u_0, \dots, u_{l-1} \in K$ ($l \ge 1$) is a basis of a
   non zero-sum $\mathbb{F}_2$-subspace of $K$, $\Delta_1(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$
   is nonzero and has total degree $2^{k + l + 1} - 2^{l + 1}$.
2. **Total and partial degrees of $F_{k, l}$ (`totalDegree_fklPoly`, `degreeOf_fklPoly`)**:
   $\deg F_{k, l} = 2^{k + l} - 2^l$ and $\deg_{X_j} F_{k, l} = 2^{k + l - 1}$ for all $j < k$.
3. **Partial degree bounds (`degreeOf_deltaSpec`, `degreeOf_deltaSkipSpec_le`)**:
   $\deg_{X_{k-1}} \Delta(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1}) = 2^{k + l - 1}$ and
   $\deg_{X_j} \Delta_i(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1}) \le 2^{k + l}$.

## Main declarations

* `Papers.arxiv_2504_21805.lemma_3_1`
* `Papers.arxiv_2504_21805.totalDegree_fklPoly`
* `Papers.arxiv_2504_21805.degreeOf_deltaSpec`
* `Papers.arxiv_2504_21805.degreeOf_deltaSkipSpec_le`
* `Papers.arxiv_2504_21805.degreeOf_fklPoly`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 3, Bullet 4 and Lemma 3.1:
    `lemma_3_1`, `totalDegree_fklPoly`, `degreeOf_fklPoly`.

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2504_21805

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact False.elim (hc rfl)
  · rfl

private lemma perm_sign_smul_charTwo {α R : Type*} [Fintype α] [DecidableEq α] [Ring R] [CharP R 2]
    (σ : Equiv.Perm α) (x : R) :
    Equiv.Perm.sign σ • x = x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma val_succAbove_one {n : ℕ} (hn : 1 ≤ n) (q : Fin n) :
    ((⟨1, Nat.succ_le_succ hn⟩ : Fin (n + 1)).succAbove q : ℕ) =
      if (q : ℕ) = 0 then 0 else (q : ℕ) + 1 := by
  let p : Fin (n + 1) := ⟨1, Nat.succ_le_succ hn⟩
  by_cases hq : (q : ℕ) = 0
  · rw [ite_eq_left hq]
    have hlt : q.castSucc < p := by
      change (q : ℕ) < 1
      omega
    rw [Fin.succAbove_of_castSucc_lt p q hlt]
    exact hq
  · rw [ite_eq_right hq]
    have hle : p ≤ q.castSucc := by
      change 1 ≤ (q : ℕ)
      omega
    rw [Fin.succAbove_of_le_castSucc p q hle]
    rfl

private lemma nat_pow_two_sub_sum {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, 2 ^ i = 2 ^ b - 2 ^ a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hab', ih hab', pow_succ]
      have hle : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hab'
      omega

private lemma prod_ne_zero_and_totalDegree_eq_sum {ι σ K : Type*} [Field K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) ≠ 0 ∧ (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha0 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨mul_ne_zero ha0 hs.1,
      (totalDegree_mul_of_isDomain ha0 hs.1).trans (congrArg ((f a).totalDegree + ·) hs.2)⟩

private lemma finset_sum_pow_two_le_Ico {k l : ℕ} (S : Finset ℕ)
    (hsub : S ⊆ Finset.range (k + l + 1)) (hcard : S.card = k) :
    ∑ e ∈ S, 2 ^ e ≤ 2 ^ (k + l + 1) - 2 ^ (l + 1) := by
  let I : Finset ℕ := Finset.Ico (l + 1) (k + l + 1)
  have hI_card : I.card = k := by simp [I]
  have hI_sum : ∑ e ∈ I, 2 ^ e = 2 ^ (k + l + 1) - 2 ^ (l + 1) :=
    nat_pow_two_sub_sum (by omega)
  rw [← hI_sum]
  have hdecomp_S : S = (S ∩ I) ∪ (S \ I) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdecomp_I : I = (S ∩ I) ∪ (I \ S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_S : Disjoint (S ∩ I) (S \ I) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj_I : Disjoint (S ∩ I) (I \ S) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  rw [hdecomp_S, Finset.sum_union hdisj_S]
  conv_rhs => rw [hdecomp_I, Finset.sum_union hdisj_I]
  refine Nat.add_le_add_left ?_ _
  have hcard_eq : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S I
    have h2 := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm] at h2
    omega
  by_cases hne : (S \ I).Nonempty
  · have hSI_sub : S \ I ⊆ Finset.range (l + 1) := fun e he ↦ by
      have heS := hsub (Finset.sdiff_subset he)
      have heI : e ∉ I := (Finset.mem_sdiff.mp he).2
      rw [Finset.mem_range] at heS ⊢
      simp only [I, Finset.mem_Ico, not_and, not_lt] at heI
      by_contra! hge
      exact (heI hge).not_gt heS
    have hlt1 : ∑ e ∈ S \ I, 2 ^ e < 2 ^ (l + 1) := by
      calc
        ∑ e ∈ S \ I, 2 ^ e ≤ ∑ e ∈ Finset.range (l + 1), 2 ^ e :=
          Finset.sum_le_sum_of_subset hSI_sub
        _ = ∑ e ∈ Finset.Ico 0 (l + 1), 2 ^ e := by rw [← Nat.Ico_zero_eq_range]
        _ = 2 ^ (l + 1) - 1 := by rw [nat_pow_two_sub_sum (Nat.zero_le _), pow_zero]
        _ < 2 ^ (l + 1) := Nat.sub_lt (Nat.two_pow_pos (l + 1)) zero_lt_one
    have hIS_ne : (I \ S).Nonempty := Finset.card_pos.mp (by rw [← hcard_eq]; exact hne.card_pos)
    obtain ⟨e₀, he₀⟩ := hIS_ne
    have he₀_ge : 2 ^ (l + 1) ≤ 2 ^ e₀ :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Finset.mem_Ico.mp (Finset.sdiff_subset he₀)).1
    have hle2 : 2 ^ (l + 1) ≤ ∑ e ∈ I \ S, 2 ^ e :=
      he₀_ge.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he₀)
    exact (hlt1.trans_le hle2).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    exact Nat.zero_le _

/-! ### 1. Lemma 3.1 and Total Degree of `fklPoly` -/

section Lemma31

private lemma coeff_d0_deltaSkipSpec_ne_zero {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (k : ℕ) {l : ℕ} (hl : 1 ≤ l) {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u))) :
    let idx₁ : Fin (k + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
    let d₀ : Fin k →₀ ℕ := ∑ j : Fin k, Finsupp.single j (2 ^ (l + 1 + (j : ℕ)))
    (deltaSkipSpec k l idx₁ u).coeff d₀ ≠ 0 := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  intro idx₁ d₀
  let M := deltaSkipMatrix k l idx₁ u
  have hdet_eq : deltaSkipSpec k l idx₁ u = M.det := deltaSkipSpec_eq_det k l idx₁ u
  have hterm_eq : ∀ σ : Equiv.Perm (Fin (k + l)),
      (∏ c : Fin (k + l), M (σ c) c) =
        monomial (∑ j : Fin k, Finsupp.single j (2 ^ (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ)))
          (∏ s : Fin l, u s ^ (2 ^ (idx₁.succAbove (σ (Fin.natAdd k s)) : ℕ))) := fun σ ↦ by
    rw [Fin.prod_univ_add]
    have hleft :
        (∏ j : Fin k, M (σ (Fin.castAdd l j)) (Fin.castAdd l j)) =
          monomial (∑ j : Fin k, Finsupp.single j (2 ^ (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ)))
            (1 : K) := by
      have hsingle : ∀ j : Fin k,
          M (σ (Fin.castAdd l j)) (Fin.castAdd l j) =
            monomial (Finsupp.single j (2 ^ (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ)))
              (1 : K) := fun j ↦ by
        simp [M, X_pow_eq_monomial]
      simp_rw [hsingle]
      clear hsingle
      induction (Finset.univ : Finset (Fin k)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
    have hright :
        (∏ s : Fin l, M (σ (Fin.natAdd k s)) (Fin.natAdd k s)) =
          C (∏ s : Fin l, u s ^ (2 ^ (idx₁.succAbove (σ (Fin.natAdd k s)) : ℕ))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ ↦ by simp [M]
    rw [hleft, hright, mul_comm, C_mul_monomial, mul_one]
  let idx_l : Fin (l + 1) := ⟨1, Nat.succ_le_succ hl⟩
  have hcoeff_d₀ : (deltaSkipSpec k l idx₁ u).coeff d₀ =
      MvPolynomial.aeval u (mooreDeltaSkip l idx_l) := by
    rw [hdet_eq, Matrix.det_apply, coeff_sum]
    have hinj_pow : Function.Injective (fun m : ℕ ↦ 2 ^ m) :=
      Nat.pow_right_injective (by decide : 1 < 2)
    have hterm_coeff : ∀ σ : Equiv.Perm (Fin (k + l)),
        (Equiv.Perm.sign σ • ∏ c : Fin (k + l), M (σ c) c).coeff d₀ =
          if ∀ j : Fin k, σ (Fin.castAdd l j) = ⟨l + (j : ℕ), by omega⟩ then
            ∏ s : Fin l, u s ^ (2 ^ (idx₁.succAbove (σ (Fin.natAdd k s)) : ℕ))
          else 0 := fun σ ↦ by
      rw [hterm_eq σ, smul_monomial, coeff_monomial, perm_sign_smul_charTwo]
      have hd_iff :
          (∑ j : Fin k, Finsupp.single j (2 ^ (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ))) = d₀ ↔
            ∀ j : Fin k, σ (Fin.castAdd l j) = ⟨l + (j : ℕ), by omega⟩ := by
        constructor
        · intro hd j
          have hj := DFunLike.congr_fun hd j
          rw [finsupp_finset_sum_apply, finsupp_finset_sum_apply] at hj
          simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte] at hj
          have hexp : (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ) = l + 1 + (j : ℕ) :=
            hinj_pow hj
          rw [val_succAbove_one (by omega)] at hexp
          by_cases h0 : (σ (Fin.castAdd l j) : ℕ) = 0
          · rw [ite_eq_left h0] at hexp
            omega
          · rw [ite_eq_right h0] at hexp
            exact Fin.ext (by simp; omega)
        · intro h
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h j]
          let q : Fin (k + l) := ⟨l + (j : ℕ), by omega⟩
          change Finsupp.single j (2 ^ (idx₁.succAbove q : ℕ)) = _
          rw [val_succAbove_one (by omega)]
          have hne0 : (q : ℕ) ≠ 0 := by simp [q]; omega
          rw [ite_eq_right hne0]
          congr 1
          simp [q]
          omega
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 (hd_iff.mp h1))
      · exact False.elim (h1 (hd_iff.mpr h2))
      · rfl
    simp_rw [hterm_coeff]
    let eKL : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv
    let eLK : Fin l ⊕ Fin k ≃ Fin (l + k) := finSumFinEquiv
    let eAdd : Fin (l + k) ≃ Fin (k + l) := finCongr (Nat.add_comm l k)
    let emb : Equiv.Perm (Fin l) → Equiv.Perm (Fin (k + l)) := fun τ ↦
      eKL.symm.trans
        ((Equiv.sumComm (Fin k) (Fin l)).trans
          ((τ.sumCongr (Equiv.refl (Fin k))).trans (eLK.trans eAdd)))
    have hemb_castAdd : ∀ (τ : Equiv.Perm (Fin l)) (j : Fin k),
        emb τ (Fin.castAdd l j) = ⟨l + (j : ℕ), by omega⟩ := fun τ j ↦ by
      have h1 : Fin.castAdd l j = eKL (Sum.inl j) := rfl
      rw [h1]
      simp [emb, eLK]
      rfl
    have hemb_natAdd : ∀ (τ : Equiv.Perm (Fin l)) (s : Fin l),
        emb τ (Fin.natAdd k s) = ⟨(τ s : ℕ), by omega⟩ := fun τ s ↦ by
      have h1 : Fin.natAdd k s = eKL (Sum.inr s) := rfl
      rw [h1]
      simp [emb, eLK]
      rfl
    let proj : ∀ (σ : Equiv.Perm (Fin (k + l))),
        (∀ j : Fin k, σ (Fin.castAdd l j) = ⟨l + (j : ℕ), by omega⟩) → Equiv.Perm (Fin l) :=
      fun σ hfix ↦
        have hlt_l : ∀ s : Fin l, (σ (Fin.natAdd k s) : ℕ) < l := fun s ↦ by
          by_contra! hge
          obtain ⟨j, hj⟩ : ∃ j : Fin k, σ (Fin.natAdd k s) = ⟨l + (j : ℕ), by omega⟩ :=
            ⟨⟨(σ (Fin.natAdd k s) : ℕ) - l, by omega⟩, Fin.ext (by simp; omega)⟩
          have heq := σ.injective (hj.trans (hfix j).symm)
          have : k + (s : ℕ) = (j : ℕ) := by simpa using congrArg Fin.val heq
          omega
        let f_to : Fin l → Fin l := fun s ↦ ⟨σ (Fin.natAdd k s), hlt_l s⟩
        have hf_inj : Function.Injective f_to := fun s₁ s₂ h ↦ Fin.ext (by
          have hval : (f_to s₁ : ℕ) = (f_to s₂ : ℕ) := congrArg Fin.val h
          dsimp only [f_to] at hval
          have heq := σ.injective (Fin.ext hval)
          simpa using congrArg Fin.val heq)
        Equiv.ofBijective f_to
          ((Fintype.bijective_iff_injective_and_card f_to).mpr ⟨hf_inj, rfl⟩)
    have hsum_emb :
        (∑ σ : Equiv.Perm (Fin (k + l)),
            if ∀ j : Fin k, σ (Fin.castAdd l j) = ⟨l + (j : ℕ), by omega⟩ then
              ∏ s : Fin l, u s ^ (2 ^ (idx₁.succAbove (σ (Fin.natAdd k s)) : ℕ))
            else 0) =
          ∑ τ : Equiv.Perm (Fin l),
            ∏ s : Fin l, u s ^ (2 ^ (idx_l.succAbove (τ s) : ℕ)) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij'
        (s := Finset.univ)
        (t := Finset.univ.filter fun σ : Equiv.Perm (Fin (k + l)) ↦
          ∀ j : Fin k, σ (Fin.castAdd l j) = ⟨l + (j : ℕ), by omega⟩)
        (fun τ _ ↦ emb τ)
        (fun σ hσ ↦ proj σ (Finset.mem_filter.mp hσ).2)
        (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_castAdd τ⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun τ _ ↦ Equiv.ext fun s ↦ Fin.ext (by
          change ((emb τ (Fin.natAdd k s) : Fin (k + l)) : ℕ) = (τ s : ℕ)
          rw [hemb_natAdd]))
        (fun σ hσ ↦ Equiv.ext fun i ↦ by
          have hfix := (Finset.mem_filter.mp hσ).2
          rcases lt_or_ge (i : ℕ) k with h | h
          · have hi : i = Fin.castAdd l ⟨i, h⟩ := Fin.ext rfl
            rw [hi, hemb_castAdd, hfix]
          · obtain ⟨s, hs⟩ : ∃ s : Fin l, (i : ℕ) = k + (s : ℕ) :=
              ⟨⟨(i : ℕ) - k, by omega⟩, by simp; omega⟩
            have hi : i = Fin.natAdd k s := Fin.ext (by simp [hs])
            rw [hi, hemb_natAdd]
            rfl)
        (fun τ _ ↦ by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [hemb_natAdd]
          congr 2
          change (idx_l.succAbove (τ s) : ℕ) =
            (idx₁.succAbove (⟨(τ s : ℕ), by omega⟩ : Fin (k + l)) : ℕ)
          rw [val_succAbove_one hl, val_succAbove_one (by omega)])).symm
    rw [hsum_emb, mooreDeltaSkip_def, ← AlgHom.coe_toRingHom (MvPolynomial.aeval u),
      RingHom.map_det, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow]
    rw [perm_sign_smul_charTwo]
    simp
  rw [hcoeff_d₀]
  exact (nonZeroSumBasis_iff_aeval_mooreDeltaSkip_ne_zero (by omega) u).mp ⟨hu_li, hu_nz⟩

/-- **Lemma 3.1**: if $u_0, \dots, u_{l-1} \in K$ ($l \ge 1$) is a basis of a non
zero-sum subspace of $K$, then $\Delta_1(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$ is nonzero
and has total degree $2^{k + l + 1} - 2^{l + 1}$. -/
theorem lemma_3_1 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (k : ℕ) {l : ℕ} (hl : 1 ≤ l) {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u))) :
    let idx₁ : Fin (k + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
    deltaSkipSpec k l idx₁ u ≠ 0 ∧
      (deltaSkipSpec k l idx₁ u).totalDegree = 2 ^ (k + l + 1) - 2 ^ (l + 1) := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  intro idx₁
  let M := deltaSkipMatrix k l idx₁ u
  have hdet_eq : deltaSkipSpec k l idx₁ u = M.det := deltaSkipSpec_eq_det k l idx₁ u
  have hupper : (deltaSkipSpec k l idx₁ u).totalDegree ≤ 2 ^ (k + l + 1) - 2 ^ (l + 1) := by
    rw [hdet_eq, Matrix.det_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    rw [perm_sign_smul_charTwo, Fin.prod_univ_add]
    refine (totalDegree_mul _ _).trans ?_
    have hleft :
        (∏ j : Fin k, M (σ (Fin.castAdd l j)) (Fin.castAdd l j)).totalDegree ≤
          2 ^ (k + l + 1) - 2 ^ (l + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      have hdeg_j : ∀ j : Fin k,
          (M (σ (Fin.castAdd l j)) (Fin.castAdd l j)).totalDegree ≤
            2 ^ (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ) := fun j ↦ by
        simp only [M, deltaSkipMatrix_apply, Fin.addCases_left]
        exact (totalDegree_pow _ _).trans (by simp)
      refine (Finset.sum_le_sum fun j _ ↦ hdeg_j j).trans ?_
      let S : Finset ℕ := Finset.univ.image fun j : Fin k ↦
        (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ)
      have hinj : Function.Injective (fun j : Fin k ↦
          (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ)) := fun j₁ j₂ h ↦ Fin.ext (by
        have heq := σ.injective (Fin.succAbove_right_injective (Fin.ext h))
        simpa using congrArg Fin.val heq)
      have hsum_S :
          (∑ j : Fin k, 2 ^ (idx₁.succAbove (σ (Fin.castAdd l j)) : ℕ)) = ∑ e ∈ S, 2 ^ e :=
        (Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)).symm
      rw [hsum_S]
      refine finset_sum_pow_two_le_Ico S (fun e he ↦ ?_) ?_
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_range.mpr (idx₁.succAbove (σ (Fin.castAdd l j))).is_lt
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hright :
        (∏ s : Fin l, M (σ (Fin.natAdd k s)) (Fin.natAdd k s)).totalDegree = 0 := by
      have hC : (∏ s : Fin l, M (σ (Fin.natAdd k s)) (Fin.natAdd k s)) =
          C (∏ s : Fin l, u s ^ (2 ^ (idx₁.succAbove (σ (Fin.natAdd k s)) : ℕ))) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun s _ ↦ by simp [M]
      rw [hC, totalDegree_C]
    omega
  let d₀ : Fin k →₀ ℕ := ∑ j : Fin k, Finsupp.single j (2 ^ (l + 1 + (j : ℕ)))
  have hd₀_sum : d₀.sum (fun _ n ↦ n) = 2 ^ (k + l + 1) - 2 ^ (l + 1) := by
    have hsum_Ico :
        (∑ j : Fin k, 2 ^ (l + 1 + (j : ℕ))) = ∑ e ∈ Finset.Ico (l + 1) (k + l + 1), 2 ^ e := by
      refine Finset.sum_bij (fun (j : Fin k) _ ↦ l + 1 + (j : ℕ))
        (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
        (fun e he ↦ ⟨⟨e - (l + 1), by have := Finset.mem_Ico.mp he; omega⟩,
          Finset.mem_univ _, by
            have := Finset.mem_Ico.mp he
            change l + 1 + (e - (l + 1)) = e
            omega⟩)
        (fun _ _ ↦ rfl)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hpt : ∀ j : Fin k, d₀ j = 2 ^ (l + 1 + (j : ℕ)) := fun j ↦ by
      dsimp only [d₀]
      rw [finsupp_finset_sum_apply]
      simp [Finsupp.single_apply]
    simp_rw [hpt]
    rw [hsum_Ico, nat_pow_two_sub_sum (by omega)]
  have hcoeff_ne : (deltaSkipSpec k l idx₁ u).coeff d₀ ≠ 0 :=
    coeff_d0_deltaSkipSpec_ne_zero k hl hu_li hu_nz
  have hne : deltaSkipSpec k l idx₁ u ≠ 0 := fun h0 ↦ by
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  have hlower : 2 ^ (k + l + 1) - 2 ^ (l + 1) ≤ (deltaSkipSpec k l idx₁ u).totalDegree := by
    rw [← hd₀_sum]
    exact MvPolynomial.le_totalDegree (mem_support_iff.mpr hcoeff_ne)
  exact ⟨hne, le_antisymm hupper hlower⟩

/-- **Section 3, Bullet 4 (total degree)**: if $u_0, \dots, u_{l-1} \in K$ ($l \ge 1$) is a basis
of a non zero-sum subspace of $K$, then $F_{k, l}$ is nonzero and has total degree
$2^{k + l} - 2^l$. -/
theorem totalDegree_fklPoly {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u))) :
    fklPoly k l hk u ≠ 0 ∧ (fklPoly k l hk u).totalDegree = 2 ^ (k + l) - 2 ^ l := by
  have hfac := deltaSkipSpec_one_eq k l hk u
  obtain ⟨hΔ_ne, hΔ_deg⟩ := totalDegree_deltaSpec k l hu_li
  obtain ⟨hΔ1_ne, hΔ1_deg⟩ := lemma_3_1 k hl hu_li hu_nz
  have hF_ne : fklPoly k l hk u ≠ 0 := right_ne_zero_of_mul (hfac ▸ hΔ1_ne)
  have hmul_deg := totalDegree_mul_of_isDomain hΔ_ne hF_ne
  rw [← hfac, hΔ1_deg, hΔ_deg] at hmul_deg
  have hle1 : 2 ^ l ≤ 2 ^ (k + l) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left l k)
  have hle2 : 2 ^ (l + 1) ≤ 2 ^ (k + l + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hpow1 : 2 ^ (k + l + 1) = 2 * 2 ^ (k + l) := by rw [pow_succ, mul_comm]
  have hpow2 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ, mul_comm]
  rw [hpow1, hpow2] at hmul_deg
  exact ⟨hF_ne, by omega⟩

end Lemma31

/-! ### 2. Individual Variable Degrees (Section 3, Bullet 4) -/

section IndividualDegrees

private lemma degreeOf_finsetProd_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (j : σ) :
    (∏ i ∈ s, f i).degreeOf j ≤ ∑ i ∈ s, (f i).degreeOf j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degreeOf_mul_le j _ _).trans (Nat.add_le_add_left ih _)

private lemma degreeOf_specAlgHom_X_of_ne {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) (jlast : Fin k) {i : Fin (k + l)}
    (hi : (i : ℕ) ≠ (jlast : ℕ)) :
    (specAlgHom k l u (X i)).degreeOf jlast = 0 := by
  rcases lt_or_ge (i : ℕ) k with hik | hik
  · have hi_eq : i = Fin.castAdd l ⟨i, hik⟩ := Fin.ext rfl
    have hne : (⟨i, hik⟩ : Fin k) ≠ jlast := fun h ↦ hi (congrArg Fin.val h)
    rw [hi_eq, specAlgHom_X_castAdd, degreeOf_X_of_ne hne.symm]
  · obtain ⟨s, hs⟩ : ∃ s : Fin l, (i : ℕ) = k + (s : ℕ) :=
      ⟨⟨(i : ℕ) - k, by omega⟩, by simp; omega⟩
    have hi_eq : i = Fin.natAdd k s := Fin.ext (by simp [hs])
    rw [hi_eq, specAlgHom_X_natAdd, degreeOf_C]

private lemma degreeOf_deltaSpec_factor {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (l : ℕ) (u : Fin l → K)
    (m : Fin (k + l)) (v : Fin m → ZMod 2) :
    let jlast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let L : MvPolynomial (Fin k) K :=
      specAlgHom k l u (X m + ∑ j : Fin m, v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))
    L.degreeOf jlast =
      if (m : ℕ) = k - 1 then 1
      else if h : k - 1 < (m : ℕ) then (if v ⟨k - 1, h⟩ = 0 then 0 else 1)
      else 0 := by
  classical
  intro jlast L
  have hterm0 : ∀ (m' : Fin (k + l)) (v' : Fin m' → ZMod 2) (j : Fin m'), (j : ℕ) ≠ k - 1 →
      (specAlgHom k l u (v' j • X (Fin.castLT j (j.is_lt.trans m'.is_lt)))).degreeOf jlast = 0 :=
    fun m' v' j hj ↦ by
      rw [map_smul, Algebra.smul_def, algebraMap_apply]
      refine Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans (le_of_eq ?_))
      exact degreeOf_specAlgHom_X_of_ne k l u jlast (by simpa [jlast] using hj)
  rcases lt_trichotomy (m : ℕ) (k - 1) with hlt | heq | hgt
  · have hm_ne : (m : ℕ) ≠ k - 1 := Nat.ne_of_lt hlt
    have hnot : ¬ k - 1 < (m : ℕ) := Nat.not_lt.mpr (le_of_lt hlt)
    rw [ite_eq_right hm_ne, dite_eq_right hnot]
    dsimp only [L]
    rw [map_add, map_sum]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
    · exact le_of_eq (degreeOf_specAlgHom_X_of_ne k l u jlast (by simpa [jlast] using hm_ne))
    · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      exact le_of_eq (hterm0 m v j (by omega))
  · rw [ite_eq_left heq]
    have hm_eq : m = Fin.castAdd l jlast := Fin.ext (by simp [jlast, heq])
    subst hm_eq
    dsimp only [L]
    rw [map_add, map_sum, specAlgHom_X_castAdd]
    have hlt1 :
        (∑ j : Fin (Fin.castAdd l jlast),
            specAlgHom k l u
              (v j • X (Fin.castLT j (j.is_lt.trans (Fin.castAdd l jlast).is_lt)))).degreeOf
            jlast <
          (X jlast : MvPolynomial (Fin k) K).degreeOf jlast := by
      rw [degreeOf_X_self]
      refine (degreeOf_sum_le _ _ _).trans_lt ?_
      rcases Finset.eq_empty_or_nonempty
          (Finset.univ : Finset (Fin (Fin.castAdd l jlast))) with hempty | _
      · simp [hempty]
      · rw [Finset.sup_lt_iff zero_lt_one]
        intro j _
        rw [hterm0 _ v j (by have := j.is_lt; simp [jlast] at this; omega)]
        exact zero_lt_one
    rw [degreeOf_add_eq_of_degreeOf_lt hlt1, degreeOf_X_self]
  · have hm_ne : (m : ℕ) ≠ k - 1 := Nat.ne_of_gt hgt
    rw [ite_eq_right hm_ne, dite_eq_left hgt]
    let j₀ : Fin m := ⟨k - 1, hgt⟩
    have hj₀_cast : Fin.castLT j₀ (j₀.is_lt.trans m.is_lt) = Fin.castAdd l jlast :=
      Fin.ext (by simp [j₀, jlast])
    dsimp only [L]
    rw [map_add, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest0 :
        (specAlgHom k l u (X m) +
            ∑ j ∈ Finset.univ.erase j₀,
              specAlgHom k l u (v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))).degreeOf jlast =
          0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · exact le_of_eq (degreeOf_specAlgHom_X_of_ne k l u jlast (by simpa [jlast] using hm_ne))
      · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj ↦ ?_)
        have hne_j₀ : (j : ℕ) ≠ k - 1 := fun h ↦
          Finset.ne_of_mem_erase hj (Fin.ext (by simpa [j₀] using h))
        exact le_of_eq (hterm0 m v j hne_j₀)
    by_cases hv0 : v j₀ = 0
    · rw [ite_eq_left hv0]
      have hj₀_term0 :
          specAlgHom k l u (v j₀ • X (Fin.castLT j₀ (j₀.is_lt.trans m.is_lt))) = 0 := by
        rw [hv0, zero_smul, map_zero]
      rw [hj₀_term0, zero_add]
      exact hrest0
    · rw [ite_eq_right hv0]
      have hv1 : v j₀ = 1 := zmod_two_eq_one_of_ne_zero hv0
      have hj₀_term1 :
          specAlgHom k l u (v j₀ • X (Fin.castLT j₀ (j₀.is_lt.trans m.is_lt))) = X jlast := by
        rw [hv1, one_smul, hj₀_cast, specAlgHom_X_castAdd]
      rw [show specAlgHom k l u (X m) +
            (specAlgHom k l u (v j₀ • X (Fin.castLT j₀ (j₀.is_lt.trans m.is_lt))) +
              ∑ j ∈ Finset.univ.erase j₀,
                specAlgHom k l u (v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))) =
          X jlast +
            (specAlgHom k l u (X m) +
              ∑ j ∈ Finset.univ.erase j₀,
                specAlgHom k l u (v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))) by
        rw [hj₀_term1]; ring]
      rw [degreeOf_add_eq_of_degreeOf_lt (by rw [hrest0, degreeOf_X_self]; exact zero_lt_one),
        degreeOf_X_self]

/-- Partial degree of $\Delta(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$ with respect to the last
variable $X_{k-1}$. -/
theorem degreeOf_deltaSpec {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (l : ℕ) {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u) :
    let jlast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    (deltaSpec k l u).degreeOf jlast = 2 ^ (k + l - 1) := by
  classical
  intro jlast
  let L : ∀ (m : Fin (k + l)), (Fin m → ZMod 2) → MvPolynomial (Fin k) K := fun m v ↦
    specAlgHom k l u (X m + ∑ j : Fin m, v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))
  have hprod_eq : deltaSpec k l u = ∏ m : Fin (k + l), ∏ v : Fin m → ZMod 2, L m v := by
    rw [deltaSpec_def, mooreDelta_def, MvPolynomial.mooreDetPoly_eq_prod (ZMod 2) (k + l), map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ map_prod _ _ _
  have hprod_ne : (∏ m : Fin (k + l), ∏ v : Fin m → ZMod 2, L m v) ≠ 0 := by
    rw [← hprod_eq]
    exact (totalDegree_deltaSpec k l hu).1
  have hinner_ne : ∀ m : Fin (k + l), (∏ v : Fin m → ZMod 2, L m v) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp hprod_ne) m (Finset.mem_univ m)
  have hfac_ne : ∀ (m : Fin (k + l)) (v : Fin m → ZMod 2), L m v ≠ 0 := fun m v ↦
    (Finset.prod_ne_zero_iff.mp (hinner_ne m)) v (Finset.mem_univ v)
  have hinner_deg : ∀ m : Fin (k + l),
      (∏ v : Fin m → ZMod 2, L m v).degreeOf jlast =
        ∑ v : Fin m → ZMod 2, (L m v).degreeOf jlast :=
    fun m ↦ degreeOf_prod_eq _ _ (fun v _ ↦ hfac_ne m v)
  have hfac_deg : ∀ (m : Fin (k + l)) (v : Fin m → ZMod 2),
      (L m v).degreeOf jlast =
        if (m : ℕ) = k - 1 then 1
        else if h : k - 1 < (m : ℕ) then (if v ⟨k - 1, h⟩ = 0 then 0 else 1)
        else 0 :=
    fun m v ↦ degreeOf_deltaSpec_factor hk l u m v
  rw [hprod_eq, degreeOf_prod_eq _ _ (fun m _ ↦ hinner_ne m)]
  simp_rw [hinner_deg, hfac_deg]
  rw [Fin.sum_univ_add]
  have hleft :
      (∑ j : Fin k, ∑ v : Fin (Fin.castAdd l j) → ZMod 2,
          if ((Fin.castAdd l j : Fin (k + l)) : ℕ) = k - 1 then 1
          else if h : k - 1 < ((Fin.castAdd l j : Fin (k + l)) : ℕ) then
            (if v ⟨k - 1, h⟩ = 0 then 0 else 1)
          else 0) =
        2 ^ (k - 1) := by
    rw [Finset.sum_eq_single jlast]
    · simp [jlast]
    · intro j _ hne
      have hne_val : (j : ℕ) ≠ k - 1 := fun h ↦ hne (Fin.ext (by simpa [jlast] using h))
      have hj_lt : (j : ℕ) < k - 1 := by
        have := j.is_lt
        omega
      simp only [Fin.val_castAdd, ite_eq_right hne_val,
        dite_eq_right (Nat.not_lt.mpr (le_of_lt hj_lt)), Finset.sum_const_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hright :
      (∑ s : Fin l, ∑ v : Fin (Fin.natAdd k s) → ZMod 2,
          if ((Fin.natAdd k s : Fin (k + l)) : ℕ) = k - 1 then 1
          else if h : k - 1 < ((Fin.natAdd k s : Fin (k + l)) : ℕ) then
            (if v ⟨k - 1, h⟩ = 0 then 0 else 1)
          else 0) =
        2 ^ (k - 1) * (2 ^ l - 1) := by
    have hterm : ∀ s : Fin l,
        (∑ v : Fin (Fin.natAdd k s) → ZMod 2,
            if ((Fin.natAdd k s : Fin (k + l)) : ℕ) = k - 1 then 1
            else if h : k - 1 < ((Fin.natAdd k s : Fin (k + l)) : ℕ) then
              (if v ⟨k - 1, h⟩ = 0 then 0 else 1)
            else 0) =
          2 ^ (k - 1) * 2 ^ (s : ℕ) := fun s ↦ by
      have hgt : k - 1 < ((Fin.natAdd k s : Fin (k + l)) : ℕ) := by simp; omega
      have hne : ((Fin.natAdd k s : Fin (k + l)) : ℕ) ≠ k - 1 := Nat.ne_of_gt hgt
      simp only [hne, ↓reduceIte, hgt, ↓reduceDIte]
      let j₀ : Fin (Fin.natAdd k s : ℕ) := ⟨k - 1, hgt⟩
      let e2 : (Fin (Fin.natAdd k s : ℕ) → ZMod 2) ≃
          ZMod 2 × ({r : Fin (Fin.natAdd k s : ℕ) // r ≠ j₀} → ZMod 2) :=
        { toFun := fun v ↦ (v j₀, fun r ↦ v r.1)
          invFun := fun cw i ↦ if h : i = j₀ then cw.1 else cw.2 ⟨i, h⟩
          left_inv := fun v ↦ funext fun i ↦ by by_cases h : i = j₀ <;> simp [h]
          right_inv := fun cw ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.2]) }
      refine (Fintype.sum_equiv e2 _
        (fun cw : ZMod 2 × ({r : Fin (Fin.natAdd k s : ℕ) // r ≠ j₀} → ZMod 2) ↦
          if cw.1 = 0 then 0 else 1) (fun _ ↦ rfl)).trans ?_
      have hcard_ne : Fintype.card {r : Fin (Fin.natAdd k s : ℕ) // r ≠ j₀} = k - 1 + (s : ℕ) := by
        have h1 : Fintype.card {r : Fin (Fin.natAdd k s : ℕ) // r ≠ j₀} =
            (Finset.univ.filter (· ≠ j₀)).card := Fintype.card_subtype _
        have h2 : Finset.univ.filter (· ≠ j₀) = Finset.univ.erase j₀ := by
          ext r
          simp [Finset.mem_erase]
        rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Fin.val_natAdd]
        omega
      rw [Fintype.sum_prod_type]
      have hinner_eq : ∀ x : ZMod 2,
          (∑ _ : ({r : Fin (Fin.natAdd k s : ℕ) // r ≠ j₀} → ZMod 2),
            if x = 0 then (0 : ℕ) else 1) =
            (if x = 0 then (0 : ℕ) else 1) * 2 ^ (k - 1 + (s : ℕ)) := fun x ↦ by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, hcard_ne, ZMod.card,
          mul_comm]
      rw [Finset.sum_congr rfl (fun x _ ↦ hinner_eq x)]
      have hz2 : (∑ x : ZMod 2, if x = 0 then (0 : ℕ) else 1) = 1 := by decide
      rw [← Finset.sum_mul, hz2, one_mul, pow_add]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hsum_range : (∑ s : Fin l, 2 ^ (s : ℕ)) = ∑ i ∈ Finset.Ico 0 l, 2 ^ i := by
      refine Finset.sum_bij (fun (s : Fin l) _ ↦ (s : ℕ))
        (fun s _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, s.is_lt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_range, nat_pow_two_sub_sum (Nat.zero_le l), pow_zero]
  rw [hleft, hright]
  have h2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  zify [h2l]
  rw [show k + l - 1 = (k - 1) + l by omega, pow_add]
  ring

/-- Upper bound on the partial degree of $\Delta_i(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$ in
each variable $X_j$. -/
theorem degreeOf_deltaSkipSpec_le {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) (j : Fin k) :
    (deltaSkipSpec k l i u).degreeOf j ≤ 2 ^ (k + l) := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  rw [deltaSkipSpec_eq_det k l i u, Matrix.det_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  rw [perm_sign_smul_charTwo, Fin.prod_univ_add]
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hleft :
      (∏ j' : Fin k,
          deltaSkipMatrix k l i u (σ (Fin.castAdd l j')) (Fin.castAdd l j')).degreeOf j ≤
        2 ^ (k + l) := by
    refine (degreeOf_finsetProd_le Finset.univ
      (fun j' : Fin k ↦ deltaSkipMatrix k l i u (σ (Fin.castAdd l j')) (Fin.castAdd l j'))
      j).trans ?_
    rw [Finset.sum_eq_single j]
    · simp only [deltaSkipMatrix_apply, Fin.addCases_left, degreeOf_X_self_pow]
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (Nat.le_of_lt_succ (i.succAbove (σ (Fin.castAdd l j))).is_lt)
    · intro j' _ hne
      simp only [deltaSkipMatrix_apply, Fin.addCases_left]
      exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le j _ _).trans
        (by rw [degreeOf_X_of_ne hne.symm, mul_zero]))
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hright :
      (∏ s : Fin l,
          deltaSkipMatrix k l i u (σ (Fin.natAdd k s)) (Fin.natAdd k s)).degreeOf j = 0 := by
    have hC :
        (∏ s : Fin l, deltaSkipMatrix k l i u (σ (Fin.natAdd k s)) (Fin.natAdd k s)) =
          C (∏ s : Fin l, u s ^ (2 ^ (i.succAbove (σ (Fin.natAdd k s)) : ℕ))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ ↦ by simp [deltaSkipMatrix_apply]
    rw [hC, degreeOf_C]
  omega

/-- **Section 3, Bullet 4 (individual variable degree)**: under the hypotheses of Lemma 3.1,
$\deg_{X_j} F_{k, l} = 2^{k + l - 1}$ for every $0 \le j < k$. -/
theorem degreeOf_fklPoly {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u)))
    (j : Fin k) :
    (fklPoly k l hk u).degreeOf j = 2 ^ (k + l - 1) := by
  classical
  let jlast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hsym : ∀ (P : MvPolynomial (Fin k) K),
      rename (Equiv.swap j jlast) P = P → P.degreeOf j = P.degreeOf jlast := fun P hP ↦ by
    have h := congrArg (fun Q : MvPolynomial (Fin k) K ↦
      Q.degreeOf ((Equiv.swap j jlast) jlast)) hP
    rw [degreeOf_rename_of_injective (Equiv.injective _), Equiv.swap_apply_right] at h
    exact h.symm
  rw [hsym (fklPoly k l hk u) (rename_fklPoly k l hk u _)]
  let idx₁ : Fin (k + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
  have hdeg_Δ1 : (deltaSkipSpec k l idx₁ u).degreeOf jlast = 2 ^ (k + l) := by
    have hle := degreeOf_deltaSkipSpec_le k l idx₁ u jlast
    have hge : 2 ^ (k + l) ≤ (deltaSkipSpec k l idx₁ u).degreeOf jlast := by
      let d₀ : Fin k →₀ ℕ := ∑ j' : Fin k, Finsupp.single j' (2 ^ (l + 1 + (j' : ℕ)))
      have hd₀_jlast : d₀ jlast = 2 ^ (k + l) := by
        dsimp only [d₀]
        rw [finsupp_finset_sum_apply]
        simp [Finsupp.single_apply, jlast, show l + 1 + (k - 1) = k + l by omega]
      rw [← hd₀_jlast]
      exact MvPolynomial.monomial_le_degreeOf jlast
        (mem_support_iff.mpr (coeff_d0_deltaSkipSpec_ne_zero k hl hu_li hu_nz))
    exact le_antisymm hle hge
  have hfac := deltaSkipSpec_one_eq k l hk u
  have hΔ_ne := (totalDegree_deltaSpec k l hu_li).1
  have hF_ne := (totalDegree_fklPoly hk hl hu_li hu_nz).1
  have hmul := degreeOf_mul_eq (n := jlast) hΔ_ne hF_ne
  rw [← hfac, hdeg_Δ1, degreeOf_deltaSpec hk l hu_li] at hmul
  have hadd : 2 ^ (k + l - 1) + 2 ^ (k + l - 1) = 2 ^ (k + l) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  omega

end IndividualDegrees

end Papers.arxiv_2504_21805
