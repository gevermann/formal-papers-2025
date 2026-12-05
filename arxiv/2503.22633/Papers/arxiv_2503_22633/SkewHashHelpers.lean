module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Linear-Algebraic Helpers for `skewTensor3` Hashing

This module provides support properties of `skewTensor3`, Boolean-cube fiber bounds on lines and
planes, low-rank dot-product kernel bounds, and arithmetic inequalities needed in `SkewHash`.
-/

public section

namespace Papers.arxiv_2503_22633

/-! ### Support Properties of `skewTensor3` -/

/-- Entry `(x, y, z)` of `skewTensor3` is nonzero iff `x, y, z : Fin 3` are pairwise distinct. -/
theorem skewTensor3_ne_zero_iff (x y z : Fin 3) :
    skewTensor3 x y z ≠ 0 ↔ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [skewTensor3_apply]

/-- Support triples of `skewTensor3` are permutations of `(0, 1, 2)` and satisfy `x + y + z = 3`. -/
theorem skewTensor3_support_props (x y z : Fin 3) (h : skewTensor3 x y z ≠ 0) :
    x.1 + y.1 + z.1 = 3 ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [skewTensor3_apply] at h ⊢

/-- In `skewTensor3`, two coordinates uniquely determine the third nonzero coordinate. -/
theorem skewTensor3_unique3 (x y z₁ z₂ : Fin 3)
    (h₁ : skewTensor3 x y z₁ ≠ 0) (h₂ : skewTensor3 x y z₂ ≠ 0) : z₁ = z₂ := by
  have hs1 := (skewTensor3_support_props x y z₁ h₁).1
  have hs2 := (skewTensor3_support_props x y z₂ h₂).1
  exact Fin.ext (by omega)

/-- In `skewTensor3`, the outer two coordinates uniquely determine the middle coordinate. -/
theorem skewTensor3_unique2 (x y₁ y₂ z : Fin 3)
    (h₁ : skewTensor3 x y₁ z ≠ 0) (h₂ : skewTensor3 x y₂ z ≠ 0) : y₁ = y₂ := by
  have hs1 := (skewTensor3_support_props x y₁ z h₁).1
  have hs2 := (skewTensor3_support_props x y₂ z h₂).1
  exact Fin.ext (by omega)

private lemma fin3_third_eq {a x y z : Fin 3} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : a ≠ x) (h2 : a ≠ y) : a = z := by
  apply Fin.ext
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hxy' : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
  have hyz' : y.1 ≠ z.1 := Fin.val_ne_of_ne hyz
  have hxz' : x.1 ≠ z.1 := Fin.val_ne_of_ne hxz
  have h1' : a.1 ≠ x.1 := Fin.val_ne_of_ne h1
  have h2' : a.1 ≠ y.1 := Fin.val_ne_of_ne h2
  omega

/-! ### Local Boolean-Cube Bounds and Kernel Counting Lemmas -/

/-- At most 2 points on a non-axis Boolean cube fiber lie in a 1-dimensional subspace of `K^3`. -/
lemma local_fiber_card_line {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Δ₁ Δ₂ Δ₃ : K) (h₁ : Δ₁ ≠ 0) (h₂ : Δ₂ ≠ 0) (h₃ : Δ₃ ≠ 0)
    (v : Fin 3 → K) :
    (Finset.univ.filter fun b : Bool × Bool × Bool =>
      ∃ c : K, (fun i : Fin 3 =>
        if i = 0 then (if b.1 then Δ₁ else 0)
        else if i = 1 then (if b.2.1 then Δ₂ else 0)
        else (if b.2.2 then Δ₃ else 0)) = c • v).card ≤ 2 := by
  let vecOf : Bool × Bool × Bool → Fin 3 → K := fun b i =>
    if i = 0 then (if b.1 then Δ₁ else 0)
    else if i = 1 then (if b.2.1 then Δ₂ else 0)
    else (if b.2.2 then Δ₃ else 0)
  let S := Finset.univ.filter fun b : Bool × Bool × Bool => ∃ c : K, vecOf b = c • v
  let S_ne := S.erase (false, false, false)
  have hS_sub : S ⊆ insert (false, false, false) S_ne := fun x hx => by
    by_cases hx0 : x = (false, false, false)
    · subst hx0; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx0, hx⟩)
  have hne_le1 : S_ne.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro b hb b' hb'
    rcases Finset.mem_erase.mp hb with ⟨hb_ne, hbS⟩
    rcases Finset.mem_erase.mp hb' with ⟨hb'_ne, hb'S⟩
    dsimp only [S] at hbS hb'S
    rw [Finset.mem_filter] at hbS hb'S
    rcases hbS.2 with ⟨c, hc⟩
    rcases hb'S.2 with ⟨c', hc'⟩
    have hc0 : c ≠ 0 := by
      intro hcz
      subst hcz
      rw [zero_smul] at hc
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      have h2 := congr_fun hc 2
      simp only [vecOf, Pi.zero_apply] at h0 h1 h2
      have hb1 : b.1 = false := by
        cases h : b.1 with
        | false => rfl
        | true => rw [h] at h0; simp [h₁] at h0
      have hb2 : b.2.1 = false := by
        cases h : b.2.1 with
        | false => rfl
        | true => rw [h] at h1; simp [h₂] at h1
      have hb3 : b.2.2 = false := by
        cases h : b.2.2 with
        | false => rfl
        | true => rw [h] at h2; simp [h₃] at h2
      exact hb_ne (Prod.ext hb1 (Prod.ext hb2 hb3))
    have hc'0 : c' ≠ 0 := by
      intro hcz
      subst hcz
      rw [zero_smul] at hc'
      have h0 := congr_fun hc' 0
      have h1 := congr_fun hc' 1
      have h2 := congr_fun hc' 2
      simp only [vecOf, Pi.zero_apply] at h0 h1 h2
      have hb1 : b'.1 = false := by
        cases h : b'.1 with
        | false => rfl
        | true => rw [h] at h0; simp [h₁] at h0
      have hb2 : b'.2.1 = false := by
        cases h : b'.2.1 with
        | false => rfl
        | true => rw [h] at h1; simp [h₂] at h1
      have hb3 : b'.2.2 = false := by
        cases h : b'.2.2 with
        | false => rfl
        | true => rw [h] at h2; simp [h₃] at h2
      exact hb'_ne (Prod.ext hb1 (Prod.ext hb2 hb3))
    have h0 := congr_fun hc 0
    have h0' := congr_fun hc' 0
    have h1 := congr_fun hc 1
    have h1' := congr_fun hc' 1
    have h2 := congr_fun hc 2
    have h2' := congr_fun hc' 2
    simp only [vecOf, Pi.smul_apply, smul_eq_mul] at h0 h0' h1 h1' h2 h2'
    have eq1 : b.1 = b'.1 := by
      by_cases hv0 : v 0 = 0
      · cases ha : b.1 <;> cases ha' : b'.1 <;> simp_all
      · have hnz : c * v 0 ≠ 0 := mul_ne_zero hc0 hv0
        have hnz' : c' * v 0 ≠ 0 := mul_ne_zero hc'0 hv0
        cases ha : b.1 <;> cases ha' : b'.1 <;> simp_all
    have eq2 : b.2.1 = b'.2.1 := by
      by_cases hv1 : v 1 = 0
      · cases ha : b.2.1 <;> cases ha' : b'.2.1 <;> simp_all
      · have hnz : c * v 1 ≠ 0 := mul_ne_zero hc0 hv1
        have hnz' : c' * v 1 ≠ 0 := mul_ne_zero hc'0 hv1
        cases ha : b.2.1 <;> cases ha' : b'.2.1 <;> simp_all
    have eq3 : b.2.2 = b'.2.2 := by
      by_cases hv2 : v 2 = 0
      · cases ha : b.2.2 <;> cases ha' : b'.2.2 <;> simp_all
      · have hnz : c * v 2 ≠ 0 := mul_ne_zero hc0 hv2
        have hnz' : c' * v 2 ≠ 0 := mul_ne_zero hc'0 hv2
        cases ha : b.2.2 <;> cases ha' : b'.2.2 <;> simp_all
    exact Prod.ext eq1 (Prod.ext eq2 eq3)
  calc
    S.card ≤ (insert (false, false, false) S_ne).card := Finset.card_le_card hS_sub
    _ ≤ S_ne.card + 1 := Finset.card_insert_le _ _
    _ ≤ 2 := by omega

/-- At most 4 points on a non-axis Boolean cube fiber satisfy a nontrivial linear equation. -/
lemma local_fiber_card_plane {K : Type*} [Field K] [DecidableEq K]
    (Δ₁ Δ₂ Δ₃ : K) (h₁ : Δ₁ ≠ 0) (h₂ : Δ₂ ≠ 0) (h₃ : Δ₃ ≠ 0)
    (n : Fin 3 → K) (hn : n ≠ 0) :
    (Finset.univ.filter fun b : Bool × Bool × Bool =>
      n 0 * (if b.1 then Δ₁ else 0) + n 1 * (if b.2.1 then Δ₂ else 0) +
        n 2 * (if b.2.2 then Δ₃ else 0) = 0).card ≤ 4 := by
  let S := Finset.univ.filter fun b : Bool × Bool × Bool =>
    n 0 * (if b.1 then Δ₁ else 0) + n 1 * (if b.2.1 then Δ₂ else 0) +
      n 2 * (if b.2.2 then Δ₃ else 0) = 0
  have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    ext i; fin_cases i <;> simp [h]
  rcases hne with hn0 | hn1 | hn2
  · have hinj : Set.InjOn (fun b : Bool × Bool × Bool => (b.2.1, b.2.2)) S := by
      intro b hb b' hb' heq
      dsimp only [S] at hb hb'
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      have h21 : b.2.1 = b'.2.1 := (Prod.ext_iff.mp heq).1
      have h22 : b.2.2 = b'.2.2 := (Prod.ext_iff.mp heq).2
      have hb1 : b.1 = b'.1 := by
        have hd : n 0 * ((if b.1 then Δ₁ else 0) - (if b'.1 then Δ₁ else 0)) = 0 := by
          have := sub_eq_zero.mpr (hb.2.trans hb'.2.symm)
          rw [h21, h22] at this
          linear_combination this
        rcases mul_eq_zero.mp hd with hz | hd
        · exact absurd hz hn0
        · cases h : b.1 <;> cases h' : b'.1
          · rfl
          · exfalso
            simp only [h, h', Bool.false_eq_true, ↓reduceIte, zero_sub, neg_eq_zero] at hd
            exact h₁ hd
          · exfalso
            simp only [h, h', Bool.false_eq_true, ↓reduceIte, sub_zero] at hd
            exact h₁ hd
          · rfl
      exact Prod.ext hb1 (Prod.ext h21 h22)
    have hcard := Finset.card_le_card_of_injOn (fun b : Bool × Bool × Bool => (b.2.1, b.2.2))
      (fun _ _ => Finset.mem_univ _) hinj
    exact hcard.trans (by simp)
  · have hinj : Set.InjOn (fun b : Bool × Bool × Bool => (b.1, b.2.2)) S := by
      intro b hb b' hb' heq
      dsimp only [S] at hb hb'
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      have h1 : b.1 = b'.1 := (Prod.ext_iff.mp heq).1
      have h22 : b.2.2 = b'.2.2 := (Prod.ext_iff.mp heq).2
      have hb21 : b.2.1 = b'.2.1 := by
        have hd : n 1 * ((if b.2.1 then Δ₂ else 0) - (if b'.2.1 then Δ₂ else 0)) = 0 := by
          have := sub_eq_zero.mpr (hb.2.trans hb'.2.symm)
          rw [h1, h22] at this
          linear_combination this
        rcases mul_eq_zero.mp hd with hz | hd
        · exact absurd hz hn1
        · cases h : b.2.1 <;> cases h' : b'.2.1
          · rfl
          · exfalso
            simp only [h, h', Bool.false_eq_true, ↓reduceIte, zero_sub, neg_eq_zero] at hd
            exact h₂ hd
          · exfalso
            simp only [h, h', Bool.false_eq_true, ↓reduceIte, sub_zero] at hd
            exact h₂ hd
          · rfl
      exact Prod.ext h1 (Prod.ext hb21 h22)
    have hcard := Finset.card_le_card_of_injOn (fun b : Bool × Bool × Bool => (b.1, b.2.2))
      (fun _ _ => Finset.mem_univ _) hinj
    exact hcard.trans (by simp)
  · have hinj : Set.InjOn (fun b : Bool × Bool × Bool => (b.1, b.2.1)) S := by
      intro b hb b' hb' heq
      dsimp only [S] at hb hb'
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      have h1 : b.1 = b'.1 := (Prod.ext_iff.mp heq).1
      have h21 : b.2.1 = b'.2.1 := (Prod.ext_iff.mp heq).2
      have hb22 : b.2.2 = b'.2.2 := by
        have hd : n 2 * ((if b.2.2 then Δ₃ else 0) - (if b'.2.2 then Δ₃ else 0)) = 0 := by
          have := sub_eq_zero.mpr (hb.2.trans hb'.2.symm)
          rw [h1, h21] at this
          linear_combination this
        rcases mul_eq_zero.mp hd with hz | hd
        · exact absurd hz hn2
        · cases h : b.2.2 <;> cases h' : b'.2.2
          · rfl
          · exfalso
            simp only [h, h', Bool.false_eq_true, ↓reduceIte, zero_sub, neg_eq_zero] at hd
            exact h₃ hd
          · exfalso
            simp only [h, h', Bool.false_eq_true, ↓reduceIte, sub_zero] at hd
            exact h₃ hd
          · rfl
      exact Prod.ext h1 (Prod.ext h21 hb22)
    have hcard := Finset.card_le_card_of_injOn (fun b : Bool × Bool × Bool => (b.1, b.2.1))
      (fun _ _ => Finset.mem_univ _) hinj
    exact hcard.trans (by simp)

private lemma dot_kernel_injOn_of_coeff_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ} (col : Fin N → Fin 3 → K) (P : Fin N → Prop)
    (hstep : ∀ d d' : Fin N → K,
      (∀ i : Fin 3, (∑ ℓ : Fin N, d ℓ * col ℓ i) = 0) →
      (∀ i : Fin 3, (∑ ℓ : Fin N, d' ℓ * col ℓ i) = 0) →
      (∀ r : {ℓ : Fin N // P ℓ}, d r.1 = d' r.1) →
      ∀ ℓ : Fin N, ¬ P ℓ → d ℓ = d' ℓ) :
    Set.InjOn (fun (d : Fin N → K) (r : {ℓ : Fin N // P ℓ}) => d r.1)
      (Finset.univ.filter fun d : Fin N → K =>
        ∀ i : Fin 3, (∑ ℓ : Fin N, d ℓ * col ℓ i) = 0) := by
  classical
  intro d hd d' hd' heq
  rw [Finset.mem_coe, Finset.mem_filter] at hd hd'
  ext ℓ
  by_cases hP : P ℓ
  · exact congr_fun heq ⟨ℓ, hP⟩
  · exact hstep d d' hd.2 hd'.2 (fun r => congr_fun heq r) ℓ hP

/-- Kernel bound when at least one column `col ℓ₀` is nonzero: size ≤ `|K| ^ (N - 1)`. -/
lemma dot_kernel_card_le_1 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ} (col : Fin N → Fin 3 → K) (ℓ₀ : Fin N) (h0 : col ℓ₀ ≠ 0) :
    (Finset.univ.filter fun d : Fin N → K =>
      ∀ i : Fin 3, (∑ ℓ : Fin N, d ℓ * col ℓ i) = 0).card ≤
      (Fintype.card K) ^ (N - 1) := by
  have hi₀ : ∃ i₀ : Fin 3, col ℓ₀ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  rcases hi₀ with ⟨i₀, hi₀⟩
  let P : Fin N → Prop := fun ℓ => ℓ ≠ ℓ₀
  have hinj := dot_kernel_injOn_of_coeff_eq col P fun d d' hd hd' heq ℓ hP => by
    have hℓ : ℓ = ℓ₀ := not_ne_iff.mp hP
    subst hℓ
    have heq_other : ∀ ℓ' ∈ (Finset.univ.erase ℓ : Finset (Fin N)),
        d ℓ' * col ℓ' i₀ = d' ℓ' * col ℓ' i₀ := fun ℓ' hmem => by
      have hne : ℓ' ≠ ℓ := (Finset.mem_erase.mp hmem).1
      have hdℓ' : d ℓ' = d' ℓ' := heq ⟨ℓ', hne⟩
      rw [hdℓ']
    have hsum_d := Finset.add_sum_erase Finset.univ (fun ℓ' => d ℓ' * col ℓ' i₀)
      (Finset.mem_univ ℓ)
    have hsum_d' := Finset.add_sum_erase Finset.univ (fun ℓ' => d' ℓ' * col ℓ' i₀)
      (Finset.mem_univ ℓ)
    rw [hd i₀] at hsum_d
    rw [hd' i₀] at hsum_d'
    have hrest : (∑ ℓ' ∈ Finset.univ.erase ℓ, d ℓ' * col ℓ' i₀) =
        ∑ ℓ' ∈ Finset.univ.erase ℓ, d' ℓ' * col ℓ' i₀ :=
      Finset.sum_congr rfl heq_other
    have hmul : d ℓ * col ℓ i₀ = d' ℓ * col ℓ i₀ := by
      linear_combination hsum_d - hsum_d' - hrest
    exact mul_right_cancel₀ hi₀ hmul
  have hcard := Finset.card_le_card_of_injOn
    (fun (d : Fin N → K) (r : {ℓ : Fin N // P ℓ}) => d r.1)
    (fun _ _ => Finset.mem_univ _) hinj
  have hcard_R : Fintype.card {ℓ : Fin N // P ℓ} = N - 1 := by
    rw [Fintype.card_subtype_compl]; simp [Fintype.card_fin]
  simpa [Fintype.card_fun, hcard_R] using hcard

/-- Kernel bound when two columns `col ℓ₁, col ℓ₂` are linearly independent: ≤ `|K| ^ (N - 2)`. -/
lemma dot_kernel_card_le_2 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ} (col : Fin N → Fin 3 → K) (ℓ₁ ℓ₂ : Fin N) (hne : ℓ₁ ≠ ℓ₂)
    (hlin : ∀ a b : K, a • col ℓ₁ + b • col ℓ₂ = 0 → a = 0 ∧ b = 0) :
    (Finset.univ.filter fun d : Fin N → K =>
      ∀ i : Fin 3, (∑ ℓ : Fin N, d ℓ * col ℓ i) = 0).card ≤
      (Fintype.card K) ^ (N - 2) := by
  let P : Fin N → Prop := fun ℓ => ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₂
  have hinj := dot_kernel_injOn_of_coeff_eq col P fun d d' hd hd' heq ℓ _ => by
    have hvec_zero : (d ℓ₁ - d' ℓ₁) • col ℓ₁ + (d ℓ₂ - d' ℓ₂) • col ℓ₂ = 0 := by
      ext i
      have hdiff : ∑ ℓ' : Fin N, (d ℓ' - d' ℓ') * col ℓ' i = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hd i, hd' i, sub_self]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₁)] at hdiff
      have hmem2 : ℓ₂ ∈ Finset.univ.erase ℓ₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase ℓ₁) _ hmem2] at hdiff
      have hrest0 : ∑ ℓ' ∈ (Finset.univ.erase ℓ₁).erase ℓ₂, (d ℓ' - d' ℓ') * col ℓ' i = 0 :=
        Finset.sum_eq_zero fun ℓ' hℓ' => by
          rw [Finset.mem_erase, Finset.mem_erase] at hℓ'
          simp [heq ⟨ℓ', hℓ'.2.1, hℓ'.1⟩]
      rw [hrest0, add_zero] at hdiff
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hdiff
    obtain ⟨ha, hb⟩ := hlin _ _ hvec_zero
    by_cases h1 : ℓ = ℓ₁
    · subst h1; exact sub_eq_zero.mp ha
    · have h2 : ℓ = ℓ₂ := by tauto
      subst h2; exact sub_eq_zero.mp hb
  have hcard := Finset.card_le_card_of_injOn
    (fun (d : Fin N → K) (r : {ℓ : Fin N // P ℓ}) => d r.1)
    (fun _ _ => Finset.mem_univ _) hinj
  have hcard_R : Fintype.card {ℓ : Fin N // P ℓ} = N - 2 := by
    have hset : (Finset.univ.filter fun ℓ : Fin N => ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₂) =
        (Finset.univ.erase ℓ₁).erase ℓ₂ := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  simpa [Fintype.card_fun, hcard_R] using hcard

/-- Kernel bound when three columns `col ℓ₁, col ℓ₂, col ℓ₃` are independent: ≤ `|K| ^ (N - 3)`. -/
lemma dot_kernel_card_le_3 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ} (col : Fin N → Fin 3 → K) (ℓ₁ ℓ₂ ℓ₃ : Fin N)
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hlin : ∀ a b c : K, a • col ℓ₁ + b • col ℓ₂ + c • col ℓ₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    (Finset.univ.filter fun d : Fin N → K =>
      ∀ i : Fin 3, (∑ ℓ : Fin N, d ℓ * col ℓ i) = 0).card ≤
      (Fintype.card K) ^ (N - 3) := by
  let P : Fin N → Prop := fun ℓ => ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₂ ∧ ℓ ≠ ℓ₃
  have hinj := dot_kernel_injOn_of_coeff_eq col P fun d d' hd hd' heq ℓ _ => by
    have hvec_zero : (d ℓ₁ - d' ℓ₁) • col ℓ₁ + (d ℓ₂ - d' ℓ₂) • col ℓ₂ +
        (d ℓ₃ - d' ℓ₃) • col ℓ₃ = 0 := by
      ext i
      have hdiff : ∑ ℓ' : Fin N, (d ℓ' - d' ℓ') * col ℓ' i = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hd i, hd' i, sub_self]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₁)] at hdiff
      have hmem2 : ℓ₂ ∈ Finset.univ.erase ℓ₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase ℓ₁) _ hmem2] at hdiff
      have hmem3 : ℓ₃ ∈ (Finset.univ.erase ℓ₁).erase ℓ₂ :=
        Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase ((Finset.univ.erase ℓ₁).erase ℓ₂) _ hmem3] at hdiff
      have hrest0 : ∑ ℓ' ∈ ((Finset.univ.erase ℓ₁).erase ℓ₂).erase ℓ₃,
          (d ℓ' - d' ℓ') * col ℓ' i = 0 :=
        Finset.sum_eq_zero fun ℓ' hℓ' => by
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hℓ'
          simp [heq ⟨ℓ', hℓ'.2.2.1, hℓ'.2.1, hℓ'.1⟩]
      rw [hrest0, add_zero] at hdiff
      have hdiff' : (d ℓ₁ - d' ℓ₁) * col ℓ₁ i + (d ℓ₂ - d' ℓ₂) * col ℓ₂ i +
          (d ℓ₃ - d' ℓ₃) * col ℓ₃ i = 0 := by linear_combination hdiff
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hdiff'
    obtain ⟨ha, hb, hc⟩ := hlin _ _ _ hvec_zero
    by_cases h1 : ℓ = ℓ₁
    · subst h1; exact sub_eq_zero.mp ha
    · by_cases h2 : ℓ = ℓ₂
      · subst h2; exact sub_eq_zero.mp hb
      · have h3 : ℓ = ℓ₃ := by tauto
        subst h3; exact sub_eq_zero.mp hc
  have hcard := Finset.card_le_card_of_injOn
    (fun (d : Fin N → K) (r : {ℓ : Fin N // P ℓ}) => d r.1)
    (fun _ _ => Finset.mem_univ _) hinj
  have hcard_R : Fintype.card {ℓ : Fin N // P ℓ} = N - 3 := by
    have hset : (Finset.univ.filter fun ℓ : Fin N => ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₂ ∧ ℓ ≠ ℓ₃) =
        ((Finset.univ.erase ℓ₁).erase ℓ₂).erase ℓ₃ := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    have hmem2 : ℓ₂ ∈ Finset.univ.erase ℓ₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
    have hmem3 : ℓ₃ ∈ (Finset.univ.erase ℓ₁).erase ℓ₂ :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem hmem3,
      Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  simpa [Fintype.card_fun, hcard_R] using hcard

/-- The cross product of two linearly independent vectors in `K^3` is nonzero and orthogonal to
both vectors. -/
lemma cross_perp_of_indep {K : Type*} [Field K] (v w : Fin 3 → K)
    (hlin : ∀ a b : K, a • v + b • w = 0 → a = 0 ∧ b = 0) :
    let n : Fin 3 → K := fun i =>
      if i = 0 then v 1 * w 2 - v 2 * w 1
      else if i = 1 then v 2 * w 0 - v 0 * w 2
      else v 0 * w 1 - v 1 * w 0
    n ≠ 0 ∧ (n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0) ∧
      (n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0) := by
  intro n
  have hn0' : n 0 = v 1 * w 2 - v 2 * w 1 := rfl
  have hn1' : n 1 = v 2 * w 0 - v 0 * w 2 := rfl
  have hn2' : n 2 = v 0 * w 1 - v 1 * w 0 := rfl
  have hpv : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0 := by rw [hn0', hn1', hn2']; ring
  have hpw : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0 := by rw [hn0', hn1', hn2']; ring
  refine ⟨?_, hpv, hpw⟩
  intro hn0
  have h0 : v 1 * w 2 - v 2 * w 1 = 0 := by simpa [hn0'] using congr_fun hn0 0
  have h1 : v 2 * w 0 - v 0 * w 2 = 0 := by simpa [hn1'] using congr_fun hn0 1
  have h2 : v 0 * w 1 - v 1 * w 0 = 0 := by simpa [hn2'] using congr_fun hn0 2
  by_cases hv : v = 0
  · exact absurd (hlin 1 0 (by simp [hv])).1 one_ne_zero
  · have hvi : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext hc)
    rcases hvi with ⟨i₀, hi₀⟩
    have hdep : (w i₀) • v + (-v i₀) • w = 0 := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      fin_cases i₀ <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · ring
      · linear_combination -h2
      · linear_combination h1
      · linear_combination h2
      · ring
      · linear_combination -h0
      · linear_combination -h1
      · linear_combination h0
      · ring
    exact hi₀ (neg_eq_zero.mp (hlin (w i₀) (-v i₀) hdep).2)

private lemma coord_fiber_injOn {K : Type*} [Field K]
    (P1 : Finset (Fin 3 × Fin 3 × Fin 3))
    (hP1 : ∀ q ∈ P1, skewTensor3 q.1 q.2.1 q.2.2 ≠ 0)
    (pred : (Fin 3 → K) → Bool) (x₁ y₂ z₃ : Fin 3) (hxyz : (x₁, y₂, z₃) ∈ P1) :
    let vecDiff :
        (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) →
        Fin 3 → K := fun q i =>
      if i = 0 then (q.2.1.1.1 : K) - q.1.1.1
      else if i = 1 then (q.2.1.2.1.1 : K) - q.1.2.1.1
      else (q.2.2.1.1 : K) - q.1.1.1
    let S := Finset.univ.filter fun q :
        (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) =>
      q.1 ∈ P1 ∧ q.2.1 ∈ P1 ∧ q.2.2 ∈ P1 ∧ (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ P1 ∧
      pred (vecDiff q) = true
    let φ : ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) →
        Bool × Bool × Bool := fun q =>
      (decide (q.2.1.1 ≠ x₁), decide (q.1.2.1 ≠ y₂), decide (q.2.2.1 ≠ x₁))
    Set.InjOn φ (S.filter fun q => (q.1.1, q.2.1.2.1, q.2.2.2.2) = (x₁, y₂, z₃)) ∧
    ∀ q ∈ S.filter (fun q => (q.1.1, q.2.1.2.1, q.2.2.2.2) = (x₁, y₂, z₃)),
      pred (fun i : Fin 3 =>
        if i = 0 then (if (φ q).1 then (z₃.1 : K) - x₁.1 else 0)
        else if i = 1 then (if (φ q).2.1 then (y₂.1 : K) - z₃.1 else 0)
        else (if (φ q).2.2 then (y₂.1 : K) - x₁.1 else 0)) = true := by
  intro vecDiff S φ
  have hps := skewTensor3_support_props x₁ y₂ z₃ (hP1 _ hxyz)
  constructor
  · intro q hq q' hq' heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hq hq'
    rcases hq with ⟨⟨_, hqS⟩, hfq⟩
    rcases hq' with ⟨⟨_, hq'S⟩, hfq'⟩
    have h11 : q.1.1 = x₁ := (Prod.ext_iff.mp hfq).1
    have h221 : q.2.1.2.1 = y₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp hfq).2).1
    have h322 : q.2.2.2.2 = z₃ := (Prod.ext_iff.mp (Prod.ext_iff.mp hfq).2).2
    have h11' : q'.1.1 = x₁ := (Prod.ext_iff.mp hfq').1
    have h221' : q'.2.1.2.1 = y₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp hfq').2).1
    have h322' : q'.2.2.2.2 = z₃ := (Prod.ext_iff.mp (Prod.ext_iff.mp hfq').2).2
    have hpq1 := skewTensor3_support_props _ _ _ (hP1 _ hqS.1)
    have hpq2 := skewTensor3_support_props _ _ _ (hP1 _ hqS.2.1)
    have hpq3 := skewTensor3_support_props _ _ _ (hP1 _ hqS.2.2.1)
    have hpq1' := skewTensor3_support_props _ _ _ (hP1 _ hq'S.1)
    have hpq2' := skewTensor3_support_props _ _ _ (hP1 _ hq'S.2.1)
    have hpq3' := skewTensor3_support_props _ _ _ (hP1 _ hq'S.2.2.1)
    have hb1 : q.2.1.1 = q'.2.1.1 := by
      have hf1 := congrArg Prod.fst heq
      dsimp only [φ] at hf1
      by_cases hc : q.2.1.1 = x₁
      · have hc' : q'.2.1.1 = x₁ := not_ne_iff.mp (of_decide_eq_false (by rw [← hf1]; simp [hc]))
        exact hc.trans hc'.symm
      · have hz1 : q.2.1.1 = z₃ :=
          fin3_third_eq hps.2.1 hps.2.2.1 hps.2.2.2 hc (h221 ▸ hpq2.2.1)
        have hc' : q'.2.1.1 ≠ x₁ := of_decide_eq_true (by rw [← hf1]; simp [hc])
        have hz1' : q'.2.1.1 = z₃ :=
          fin3_third_eq hps.2.1 hps.2.2.1 hps.2.2.2 hc' (h221' ▸ hpq2'.2.1)
        exact hz1.trans hz1'.symm
    have hb2 : q.1.2.1 = q'.1.2.1 := by
      have hf2 := congrArg (fun p => p.2.1) heq
      dsimp only [φ] at hf2
      by_cases hc : q.1.2.1 = y₂
      · have hc' : q'.1.2.1 = y₂ := not_ne_iff.mp (of_decide_eq_false (by rw [← hf2]; simp [hc]))
        exact hc.trans hc'.symm
      · have hz1 : q.1.2.1 = z₃ :=
          fin3_third_eq hps.2.1 hps.2.2.1 hps.2.2.2 (h11 ▸ hpq1.2.1).symm hc
        have hc' : q'.1.2.1 ≠ y₂ := of_decide_eq_true (by rw [← hf2]; simp [hc])
        have hz1' : q'.1.2.1 = z₃ :=
          fin3_third_eq hps.2.1 hps.2.2.1 hps.2.2.2 (h11' ▸ hpq1'.2.1).symm hc'
        exact hz1.trans hz1'.symm
    have hb3 : q.2.2.1 = q'.2.2.1 := by
      have hf3 := congrArg (fun p => p.2.2) heq
      dsimp only [φ] at hf3
      by_cases hc : q.2.2.1 = x₁
      · have hc' : q'.2.2.1 = x₁ := not_ne_iff.mp (of_decide_eq_false (by rw [← hf3]; simp [hc]))
        exact hc.trans hc'.symm
      · have hz1 : q.2.2.1 = y₂ :=
          fin3_third_eq hps.2.2.2 hps.2.2.1.symm hps.2.1 hc (h322 ▸ hpq3.2.2.2)
        have hc' : q'.2.2.1 ≠ x₁ := of_decide_eq_true (by rw [← hf3]; simp [hc])
        have hz1' : q'.2.2.1 = y₂ :=
          fin3_third_eq hps.2.2.2 hps.2.2.1.symm hps.2.1 hc' (h322' ▸ hpq3'.2.2.2)
        exact hz1.trans hz1'.symm
    have hz12 : q.1.2.2 = q'.1.2.2 :=
      skewTensor3_unique3 x₁ q.1.2.1 q.1.2.2 q'.1.2.2
        (by rw [← h11]; exact hP1 _ hqS.1)
        (by rw [← h11', hb2]; exact hP1 _ hq'S.1)
    have hz22 : q.2.1.2.2 = q'.2.1.2.2 :=
      skewTensor3_unique3 q.2.1.1 y₂ q.2.1.2.2 q'.2.1.2.2
        (by rw [← h221]; exact hP1 _ hqS.2.1)
        (by rw [hb1, ← h221']; exact hP1 _ hq'S.2.1)
    have hy31 : q.2.2.2.1 = q'.2.2.2.1 :=
      skewTensor3_unique2 q.2.2.1 q.2.2.2.1 q'.2.2.2.1 z₃
        (by rw [← h322]; exact hP1 _ hqS.2.2.1)
        (by rw [hb3, ← h322']; exact hP1 _ hq'S.2.2.1)
    exact Prod.ext (Prod.ext (h11.trans h11'.symm) (Prod.ext hb2 hz12))
      (Prod.ext (Prod.ext hb1 (Prod.ext (h221.trans h221'.symm) hz22))
        (Prod.ext hb3 (Prod.ext hy31 (h322.trans h322'.symm))))
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_filter] at hq
    rcases hq with ⟨⟨_, hqS⟩, hfq⟩
    have h11 : q.1.1 = x₁ := (Prod.ext_iff.mp hfq).1
    have h221 : q.2.1.2.1 = y₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp hfq).2).1
    have h322 : q.2.2.2.2 = z₃ := (Prod.ext_iff.mp (Prod.ext_iff.mp hfq).2).2
    have hpq1 := skewTensor3_support_props _ _ _ (hP1 _ hqS.1)
    have hpq2 := skewTensor3_support_props _ _ _ (hP1 _ hqS.2.1)
    have hpq3 := skewTensor3_support_props _ _ _ (hP1 _ hqS.2.2.1)
    have hdiff1 : (if (φ q).1 then (z₃.1 : K) - x₁.1 else 0) = (q.2.1.1.1 : K) - q.1.1.1 := by
      rw [h11]; dsimp only [φ]
      by_cases hc : q.2.1.1 = x₁
      · simp [hc]
      · have hz1 : q.2.1.1 = z₃ :=
          fin3_third_eq hps.2.1 hps.2.2.1 hps.2.2.2 hc (h221 ▸ hpq2.2.1)
        simp [hz1, hps.2.2.2.symm]
    have hdiff2 : (if (φ q).2.1 then (y₂.1 : K) - z₃.1 else 0) =
        (q.2.1.2.1.1 : K) - q.1.2.1.1 := by
      rw [h221]; dsimp only [φ]
      by_cases hc : q.1.2.1 = y₂
      · simp [hc]
      · have hz1 : q.1.2.1 = z₃ :=
          fin3_third_eq hps.2.1 hps.2.2.1 hps.2.2.2 (h11 ▸ hpq1.2.1).symm hc
        simp [hz1, hps.2.2.1.symm]
    have hdiff3 : (if (φ q).2.2 then (y₂.1 : K) - x₁.1 else 0) =
        (q.2.2.1.1 : K) - q.1.1.1 := by
      rw [h11]; dsimp only [φ]
      by_cases hc : q.2.2.1 = x₁
      · simp [hc]
      · have hz1 : q.2.2.1 = y₂ :=
          fin3_third_eq hps.2.2.2 hps.2.2.1.symm hps.2.1 hc (h322 ▸ hpq3.2.2.2)
        simp [hz1, hps.2.1.symm]
    have hfun : (fun i : Fin 3 =>
        if i = 0 then (if (φ q).1 then (z₃.1 : K) - x₁.1 else 0)
        else if i = 1 then (if (φ q).2.1 then (y₂.1 : K) - z₃.1 else 0)
        else (if (φ q).2.2 then (y₂.1 : K) - x₁.1 else 0)) = vecDiff q := by
      ext i; fin_cases i <;> simp [vecDiff, hdiff1, hdiff2, hdiff3]
    rw [hfun]
    exact hqS.2.2.2.2

/-- Local coordinate bound reducing a predicate on bad-triple columns to a Boolean-cube fiber bound
`m` per support triple `(x₁, y₂, z₃) ∈ P1`. -/
lemma coord_triple_card_bound {K : Type*} [Field K]
    (P1 : Finset (Fin 3 × Fin 3 × Fin 3))
    (hP1 : ∀ q ∈ P1, skewTensor3 q.1 q.2.1 q.2.2 ≠ 0)
    (pred : (Fin 3 → K) → Bool) (m : ℕ)
    (hbound : ∀ x₁ y₂ z₃ : Fin 3, (x₁, y₂, z₃) ∈ P1 →
      (Finset.univ.filter fun b : Bool × Bool × Bool =>
        pred (fun i : Fin 3 =>
          if i = 0 then (if b.1 then (z₃.1 : K) - x₁.1 else 0)
          else if i = 1 then (if b.2.1 then (y₂.1 : K) - z₃.1 else 0)
          else (if b.2.2 then (y₂.1 : K) - x₁.1 else 0)) = true).card ≤ m) :
    (Finset.univ.filter fun q :
        (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) =>
      q.1 ∈ P1 ∧ q.2.1 ∈ P1 ∧ q.2.2 ∈ P1 ∧ (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ P1 ∧
      pred (fun i : Fin 3 =>
        if i = 0 then (q.2.1.1.1 : K) - q.1.1.1
        else if i = 1 then (q.2.1.2.1.1 : K) - q.1.2.1.1
        else (q.2.2.1.1 : K) - q.1.1.1) = true).card ≤ P1.card * m := by
  let vecDiff :
      (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) →
      Fin 3 → K := fun q i =>
    if i = 0 then (q.2.1.1.1 : K) - q.1.1.1
    else if i = 1 then (q.2.1.2.1.1 : K) - q.1.2.1.1
    else (q.2.2.1.1 : K) - q.1.1.1
  let S := Finset.univ.filter fun q :
      (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) =>
    q.1 ∈ P1 ∧ q.2.1 ∈ P1 ∧ q.2.2 ∈ P1 ∧ (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ P1 ∧
    pred (vecDiff q) = true
  have hrew :
      S.card = ∑ xyz ∈ P1, (S.filter fun q => (q.1.1, q.2.1.2.1, q.2.2.2.2) = xyz).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext q; simp [S]; tauto
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqx hqy
      rw [Finset.mem_filter] at hqx hqy
      exact hxy (hqx.2.symm.trans hqy.2)
  rw [hrew]
  have hfib : ∀ xyz ∈ P1,
      (S.filter fun q => (q.1.1, q.2.1.2.1, q.2.2.2.2) = xyz).card ≤ m := fun xyz hxyz => by
    rcases xyz with ⟨x₁, y₂, z₃⟩
    let φ : ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) →
        Bool × Bool × Bool := fun q =>
      (decide (q.2.1.1 ≠ x₁), decide (q.1.2.1 ≠ y₂), decide (q.2.2.1 ≠ x₁))
    obtain ⟨hinj, himg⟩ := coord_fiber_injOn P1 hP1 pred x₁ y₂ z₃ hxyz
    have himg' : ∀ q ∈ S.filter (fun q => (q.1.1, q.2.1.2.1, q.2.2.2.2) = (x₁, y₂, z₃)),
        φ q ∈ Finset.univ.filter (fun b : Bool × Bool × Bool =>
          pred (fun i : Fin 3 =>
            if i = 0 then (if b.1 then (z₃.1 : K) - x₁.1 else 0)
            else if i = 1 then (if b.2.1 then (y₂.1 : K) - z₃.1 else 0)
            else (if b.2.2 then (y₂.1 : K) - x₁.1 else 0)) = true) := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg q hq⟩
    exact (Finset.card_le_card_of_injOn φ himg' hinj).trans (hbound x₁ y₂ z₃ hxyz)
  calc
    ∑ xyz ∈ P1, (S.filter fun q => (q.1.1, q.2.1.2.1, q.2.2.2.2) = xyz).card
        ≤ ∑ _xyz ∈ P1, m := Finset.sum_le_sum hfib
    _ = P1.card * m := by simp [Finset.sum_const, smul_eq_mul]

/-- The number of functions `Fin N → α` taking all values in `L` is at most `L.card ^ N`. -/
lemma pi_filter_card_le {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset α) :
    (Finset.univ.filter fun f : Fin N → α => ∀ ℓ : Fin N, f ℓ ∈ L).card ≤ L.card ^ N := by
  let P : Finset (Fin N → α) := Fintype.piFinset (fun _ => L)
  have hsub : (Finset.univ.filter fun f : Fin N → α => ∀ ℓ : Fin N, f ℓ ∈ L) ⊆ P := by
    intro f hf
    rw [Finset.mem_filter] at hf
    exact Fintype.mem_piFinset.mpr fun ℓ => hf.2 ℓ
  calc
    (Finset.univ.filter fun f : Fin N → α => ∀ ℓ : Fin N, f ℓ ∈ L).card
        ≤ P.card := Finset.card_le_card hsub
    _ = L.card ^ N := by simp [P, Fintype.card_piFinset]

/-- Auxiliary numeric bound `16000000 * (k + 5) * 4^k ≤ 9 * 81^k` for `k ≥ 10`. -/
lemma asymp_numeric_ineq : ∀ k : ℕ, 10 ≤ k → 16000000 * (k + 5) * 4 ^ k ≤ 9 * 81 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 16000000 * (k + 1 + 5) * 4 ^ (k + 1) ≤ 81 * (16000000 * (k + 5) * 4 ^ k) := by
      have h5 : (k + 6) * 4 ≤ 81 * (k + 5) := by omega
      calc
        16000000 * (k + 1 + 5) * 4 ^ (k + 1)
            = 16000000 * ((k + 6) * 4) * 4 ^ k := by rw [pow_succ]; ring
        _ ≤ 16000000 * (81 * (k + 5)) * 4 ^ k := by gcongr
        _ = 81 * (16000000 * (k + 5) * 4 ^ k) := by ring
    calc
      16000000 * (k + 1 + 5) * 4 ^ (k + 1)
          ≤ 81 * (16000000 * (k + 5) * 4 ^ k) := hstep
      _ ≤ 81 * (9 * 81 ^ k) := Nat.mul_le_mul_left 81 ih
      _ = 9 * 81 ^ (k + 1) := by rw [pow_succ']; ring

end Papers.arxiv_2503_22633
