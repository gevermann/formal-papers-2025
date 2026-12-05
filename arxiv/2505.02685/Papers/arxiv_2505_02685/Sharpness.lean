module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2505_02685.Defs

import Papers.arxiv_2505_02685.MainTheorems
import Papers.arxiv_2505_02685.MonotoneFKG

/-!
# Tightness and Sharpness Witnesses for Censored Spectral Expansion

Sharpness and intended-domain witnesses accompanying the two-sided spectral-gap characterization
$(1 + \delta(A))/n \le \gamma(H_A) \le 1 + \delta(A)$ and the approximate FKG inequality of
`arXiv:2505.02685v2`: exact evaluation $\gamma(H_n) = 1/n$ on the full Boolean hypercube, exact
spectral gap $\gamma(H_{A_n}) = 1/(2n)$ and constant-factor upper-bound tightness on the monotone
top-star family $A_n = \{x \in \{0, 1\}^n : |\{i \mid x_i = \mathrm{false}\}| \le 1\}$, and exact
equality in both the approximate FKG inequality and the robust Poincaré inequality on the proper
monotone subset $A_2 = \{01, 10, 11\} \subset \{0, 1\}^2$.

## Main declarations

- `censoredSpectralGap_univ`: exact spectral gap $\gamma(H_n) = 1/n$ for $n > 0$, showing
  exact tightness of $(1 + \delta(A))/n \le \gamma(H_A)$ at $A = H_n$.
- `topStar`, `mem_topStar_iff`, `isUpperSet_topStar`, `card_topStar`: the monotone top-star upper
  set $A_n$ of cardinality $n + 1$ (upper-set dual of $\{x \in \{0, 1\}^n : |x| \le 1\}$).
- `censoredSpectralGap_topStar`: exact spectral gap $\gamma(H_{A_n}) = 1/(2n)$ for $n \ge 2$.
- `one_add_approxFKGRatio_topStar_two_mul_le`, `topStar_upper_bound_tight`:
  $1 + \delta(A_{2k}) \le 1/(k + 1)$ and
  $\frac{1}{4}(1 + \delta(A_{2k})) \le \gamma(H_{A_{2k}}) \le 1 + \delta(A_{2k})$ for $k \ge 1$.
- `approxFKGRatio_topStar_two`, `censoredSpectralGap_topStar_two`: exact sharpness
  $\delta(A_2) = -1/2 = -\sqrt{1 - \mu(A_2)}$ and
  $\gamma(H_{A_2}) = 1/4 = (1 + \delta(A_2))/2 = (1 - \sqrt{1 - \mu(A_2)})/2$.

## Source correspondence

- Section 1.4 Remark (`main.tex`, lines 367–369): exact lower-bound
  tightness on $A = H_n$ (`censoredSpectralGap_univ`) and constant-factor upper-bound tightness on
  the star monotone subset (`topStar_upper_bound_tight`).
- Section 1.1 (`\label{thm:main}`) and Section 1.3 (`\label{thm:approximate-FKG}`): non-trivial
  proper-subset equality witness (`approxFKGRatio_topStar_two`, `censoredSpectralGap_topStar_two`).
-/

public section

namespace Papers.arxiv_2505_02685

open BooleanFunction
open scoped BigOperators

/-! ### Exact Tightness on the Full Boolean Hypercube $H_n$ -/

/-- Exact spectral gap of the full Boolean hypercube $H_n$ for $n > 0$:
$\gamma(H_n) = 1 / n$, witnessing exact tightness of $(1 + \delta(H_n))/n \le \gamma(H_n)$. -/
theorem censoredSpectralGap_univ {n : ℕ} (hn : 0 < n) :
    censoredSpectralGap (Finset.univ : Finset (Fin n → Bool)) = 1 / (n : ℝ) := by
  have hmono : IsUpperSet ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simp [isUpperSet_univ]
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have hA2 : 2 ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [hcard]; exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn)
  have hlo : 1 / (n : ℝ) ≤ censoredSpectralGap (Finset.univ : Finset (Fin n → Bool)) := by
    have h := one_add_approxFKGRatio_div_le_censoredSpectralGap hmono hA2
    rwa [approxFKGRatio_univ hn, add_zero] at h
  refine le_antisymm ?_ hlo
  let i₀ : Fin n := ⟨0, hn⟩
  let f : ↥(Finset.univ : Finset (Fin n → Bool)) → ℝ := fun x ↦ if x.1 i₀ then 1 else -1
  have hA : (Finset.univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  have hf_nc : ¬ IsConstOnSubset f := by
    rintro ⟨c, hc⟩
    have h0 := hc ⟨fun _ ↦ false, Finset.mem_univ _⟩
    have h1 := hc ⟨fun _ ↦ true, Finset.mem_univ _⟩
    simp [f] at h0 h1; linarith
  have hexp : subsetExpect (Finset.univ : Finset (Fin n → Bool)) f = 0 := by
    rw [subsetExpect_def]
    have hsum : (∑ x : ↥(Finset.univ : Finset (Fin n → Bool)), f x) = 0 := by
      let e : ↥(Finset.univ : Finset (Fin n → Bool)) ≃
          ↥(Finset.univ : Finset (Fin n → Bool)) :=
        { toFun := fun x ↦ ⟨flipCoord i₀ x.1, Finset.mem_univ _⟩
          invFun := fun x ↦ ⟨flipCoord i₀ x.1, Finset.mem_univ _⟩
          left_inv := fun x ↦ Subtype.ext (flipCoord_flipCoord i₀ x.1)
          right_inv := fun x ↦ Subtype.ext (flipCoord_flipCoord i₀ x.1) }
      have hflip : (∑ x : ↥(Finset.univ : Finset (Fin n → Bool)), f (e x)) =
          ∑ x : ↥(Finset.univ : Finset (Fin n → Bool)), f x :=
        Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl)
      have hneg : ∀ x : ↥(Finset.univ : Finset (Fin n → Bool)), f (e x) = -f x := fun x ↦ by
        simp only [e, Equiv.coe_fn_mk, f, flipCoord_same]
        cases x.1 i₀ <;> norm_num
      simp_rw [hneg, Finset.sum_neg_distrib] at hflip
      linarith
    rw [hsum, zero_div]
  have hvar : subsetVar (Finset.univ : Finset (Fin n → Bool)) f = 1 := by
    rw [subsetVar_eq_subsetExpect_sq_sub hA, hexp, sq, mul_zero, sub_zero]
    have h1 : (fun x : ↥(Finset.univ : Finset (Fin n → Bool)) ↦ f x ^ 2) = fun _ ↦ 1 := by
      funext x; simp only [f]; cases x.1 i₀ <;> norm_num
    rw [h1, subsetExpect_const hA]
  have hE : censoredEnergy (Finset.univ : Finset (Fin n → Bool)) f = 1 := by
    rw [censoredEnergy_def]
    have hinner : (fun x : ↥(Finset.univ : Finset (Fin n → Bool)) ↦
        ∑ i : Fin n, if h : flipCoord i x.1 ∈ (Finset.univ : Finset (Fin n → Bool)) then
          (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0) = fun _ ↦ 4 := by
      funext x
      rw [Finset.sum_eq_single i₀]
      · simp only [Finset.mem_univ, ↓reduceDIte, f, flipCoord_same]
        cases x.1 i₀ <;> norm_num
      · intro i _ hi
        simp only [Finset.mem_univ, ↓reduceDIte, f, flipCoord_of_ne _ hi.symm, sub_self,
          zero_pow two_ne_zero]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hinner, subsetExpect_const hA]; norm_num
  have hup := censoredSpectralGap_le_of_not_isConstOnSubset hf_nc
  rwa [hE, hvar, div_one, mul_one] at hup

/-! ### Monotone Top-Star Family and Upper-Bound / Exact Sharpness Witnesses -/

/-- Monotone top-star upper set
$A_n = \{x \in \{0, 1\}^n : |\{i \mid x_i = \mathrm{false}\}| \le 1\}$,
consisting of the all-`true` vertex and its $n$ single-coordinate neighbors (the upper-set dual of
$\{x \in \{0, 1\}^n : |x| \le 1\}$). -/
@[expose] def topStar (n : ℕ) : Finset (Fin n → Bool) :=
  insert (fun _ ↦ true) (Finset.univ.image fun i : Fin n ↦ setCoord i false (fun _ ↦ true))

lemma topStar_def (n : ℕ) :
    topStar n =
      insert (fun _ ↦ true)
        (Finset.univ.image fun i : Fin n ↦ setCoord i false (fun _ ↦ true)) :=
  rfl

@[simp] theorem mem_topStar_iff {n : ℕ} {x : Fin n → Bool} :
    x ∈ topStar n ↔
      x = (fun _ ↦ true) ∨ ∃ i : Fin n, setCoord i false (fun _ ↦ true) = x := by
  simp [topStar_def]

private lemma topStar_leaf_ne_top {n : ℕ} (i : Fin n) :
    setCoord i false (fun _ ↦ true) ≠ fun _ ↦ true := fun h ↦ by
  have hi := congr_fun h i; simp at hi

private lemma topStar_leaf_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ setCoord i false (fun _ ↦ true)) := by
  intro i j hij
  by_contra hne
  have hi := congr_fun hij i
  simp [setCoord_of_ne _ _ hne] at hi

/-- `topStar n` is a monotone upper set in $\{0, 1\}^n$. -/
theorem isUpperSet_topStar (n : ℕ) :
    IsUpperSet ((topStar n : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
  intro x y hxy hx
  rw [Finset.mem_coe, mem_topStar_iff] at hx ⊢
  rcases hx with rfl | ⟨i, rfl⟩
  · left; ext j
    have hle : true ≤ y j := hxy j
    cases hy : y j
    · rw [hy] at hle; exact Bool.noConfusion (le_antisymm hle (Bool.false_le _))
    · rfl
  · by_cases hyi : y i = true
    · left; ext j
      by_cases hji : j = i
      · subst hji; exact hyi
      · have hle := hxy j; rw [setCoord_of_ne _ _ hji] at hle
        cases hy : y j
        · rw [hy] at hle; exact Bool.noConfusion (le_antisymm hle (Bool.false_le _))
        · rfl
    · right; refine ⟨i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [Bool.eq_false_iff.mpr hyi]
      · have hle := hxy j; rw [setCoord_of_ne _ _ hji] at hle
        rw [setCoord_of_ne _ _ hji]
        cases hy : y j
        · rw [hy] at hle; exact Bool.noConfusion (le_antisymm hle (Bool.false_le _))
        · rfl

/-- Cardinality of `topStar n` is $n + 1$. -/
theorem card_topStar (n : ℕ) : (topStar n).card = n + 1 := by
  rw [topStar_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (topStar_leaf_injective n), Finset.card_univ,
    Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun i ↦ topStar_leaf_ne_top i

private lemma sum_topStar {n : ℕ} (F : topStar n → ℝ) :
    (∑ x : topStar n, F x) =
      F ⟨fun _ ↦ true, mem_topStar_iff.mpr (Or.inl rfl)⟩ +
        ∑ i : Fin n, F ⟨setCoord i false (fun _ ↦ true),
          mem_topStar_iff.mpr (Or.inr ⟨i, rfl⟩)⟩ := by
  have hmem_top : (fun _ : Fin n ↦ true) ∈ topStar n := mem_topStar_iff.mpr (Or.inl rfl)
  have hmem_leaf : ∀ i : Fin n, setCoord i false (fun _ ↦ true) ∈ topStar n := fun i ↦
    mem_topStar_iff.mpr (Or.inr ⟨i, rfl⟩)
  let G : (Fin n → Bool) → ℝ := fun x ↦ if hx : x ∈ topStar n then F ⟨x, hx⟩ else 0
  have h1 : (∑ x : topStar n, F x) = ∑ x ∈ topStar n, G x := by
    rw [← Finset.sum_coe_sort (topStar n) G]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [G]; rw [dite_eq_left x.2]
  have h2 : (∑ x ∈ topStar n, G x) =
      G (fun _ ↦ true) + ∑ i : Fin n, G (setCoord i false (fun _ ↦ true)) := by
    rw [show topStar n = insert (fun _ ↦ true)
        (Finset.univ.image fun i : Fin n ↦ setCoord i false (fun _ ↦ true)) from topStar_def n,
      Finset.sum_insert (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun i ↦ topStar_leaf_ne_top i),
      Finset.sum_image (fun a _ b _ h ↦ topStar_leaf_injective n h)]
  rw [h1, h2]
  dsimp only [G]
  rw [dite_eq_left hmem_top]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left (hmem_leaf i)

private lemma flipCoord_topStar_leaf_notMem {n : ℕ} {i j : Fin n} (hji : j ≠ i) :
    flipCoord j (setCoord i false (fun _ ↦ true)) ∉ topStar n := by
  rw [mem_topStar_iff]
  rintro (heq | ⟨k, hk⟩)
  · have hi := congr_fun heq i; simp [flipCoord_of_ne _ hji.symm] at hi
  · by_cases hki : k = i
    · subst hki
      have hj := congr_fun hk j
      simp [flipCoord_same, setCoord_of_ne _ _ hji] at hj
    · have hi := congr_fun hk i
      simp [setCoord_of_ne _ _ (Ne.symm hki), flipCoord_of_ne _ hji.symm] at hi

private lemma censoredEnergy_topStar {n : ℕ} (f : topStar n → ℝ) :
    censoredEnergy (topStar n) f =
      (1 / (2 * ((n : ℝ) + 1))) *
        ∑ i : Fin n, (f ⟨setCoord i false (fun _ ↦ true),
            mem_topStar_iff.mpr (Or.inr ⟨i, rfl⟩)⟩ -
          f ⟨fun _ ↦ true, mem_topStar_iff.mpr (Or.inl rfl)⟩) ^ 2 := by
  have hmem_top : (fun _ : Fin n ↦ true) ∈ topStar n := mem_topStar_iff.mpr (Or.inl rfl)
  have hmem_leaf : ∀ i : Fin n, setCoord i false (fun _ ↦ true) ∈ topStar n := fun i ↦
    mem_topStar_iff.mpr (Or.inr ⟨i, rfl⟩)
  rw [censoredEnergy_def, subsetExpect_def, sum_topStar, card_topStar]
  have htop_term : (∑ i : Fin n,
      if h : flipCoord i (fun _ : Fin n ↦ true) ∈ topStar n then
        (f ⟨fun _ ↦ true, hmem_top⟩ - f ⟨flipCoord i (fun _ ↦ true), h⟩) ^ 2
      else 0) =
      ∑ i : Fin n, (f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ -
        f ⟨fun _ ↦ true, hmem_top⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfl : flipCoord i (fun _ : Fin n ↦ true) = setCoord i false (fun _ ↦ true) := by
      rw [← setCoord_not_self]; rfl
    have hmem : flipCoord i (fun _ : Fin n ↦ true) ∈ topStar n := by rw [hfl]; exact hmem_leaf i
    rw [dite_eq_left hmem]
    have hsub : (⟨flipCoord i (fun _ ↦ true), hmem⟩ : topStar n) =
        ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ := Subtype.ext hfl
    rw [hsub]; ring
  have hleaf_term : ∀ i : Fin n,
      (∑ j : Fin n,
        if h : flipCoord j (setCoord i false (fun _ ↦ true)) ∈ topStar n then
          (f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ -
            f ⟨flipCoord j (setCoord i false (fun _ ↦ true)), h⟩) ^ 2
        else 0) =
      (f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ - f ⟨fun _ ↦ true, hmem_top⟩) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · have hfl : flipCoord i (setCoord i false (fun _ ↦ true)) = fun _ ↦ true := by
        ext k; by_cases hki : k = i
        · subst hki; simp [flipCoord_same]
        · simp [flipCoord_of_ne _ hki, setCoord_of_ne _ _ hki]
      have hmem : flipCoord i (setCoord i false (fun _ ↦ true)) ∈ topStar n := by
        rw [hfl]; exact hmem_top
      rw [dite_eq_left hmem]
      have hsub : (⟨flipCoord i (setCoord i false (fun _ ↦ true)), hmem⟩ : topStar n) =
          ⟨fun _ ↦ true, hmem_top⟩ := Subtype.ext hfl
      rw [hsub]
    · intro j _ hji
      rw [dite_eq_right (flipCoord_topStar_leaf_notMem hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htop_term]
  simp_rw [hleaf_term]
  push_cast
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']; ring

/-- Exact spectral gap of the monotone top-star $A_n$ for $n \ge 2$:
$\gamma(H_{A_n}) = \frac{1}{2n}$. -/
theorem censoredSpectralGap_topStar {n : ℕ} (hn : 2 ≤ n) :
    censoredSpectralGap (topStar n) = 1 / (2 * (n : ℝ)) := by
  have hA2 : 2 ≤ (topStar n).card := by rw [card_topStar]; omega
  have hA : (topStar n).Nonempty := Finset.card_pos.mp (by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmem_top : (fun _ : Fin n ↦ true) ∈ topStar n := mem_topStar_iff.mpr (Or.inl rfl)
  have hmem_leaf : ∀ i : Fin n, setCoord i false (fun _ ↦ true) ∈ topStar n := fun i ↦
    mem_topStar_iff.mpr (Or.inr ⟨i, rfl⟩)
  have hlo : 1 / (2 * (n : ℝ)) ≤ censoredSpectralGap (topStar n) := by
    rw [le_censoredSpectralGap_iff hA2]
    intro f
    have hvar := subsetVar_le_subsetL2Norm_sub_sq hA f (f ⟨fun _ ↦ true, hmem_top⟩)
    rw [subsetL2Norm_sq, subsetExpect_def, sum_topStar, card_topStar] at hvar
    simp only [sub_self, zero_pow two_ne_zero, zero_add] at hvar
    rw [censoredEnergy_topStar]
    push_cast at hvar ⊢
    have hmul : (1 / (2 * (n : ℝ))) * (n : ℝ) * subsetVar (topStar n) f =
        (1 / 2 : ℝ) * subsetVar (topStar n) f := by field_simp [hnR.ne']
    rw [hmul]
    calc
      (1 / 2 : ℝ) * subsetVar (topStar n) f
          ≤ (1 / 2 : ℝ) * ((∑ i : Fin n,
              (f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ -
                f ⟨fun _ ↦ true, hmem_top⟩) ^ 2) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hvar (by norm_num)
      _ = (1 / (2 * ((n : ℝ) + 1))) * ∑ i : Fin n,
            (f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ -
              f ⟨fun _ ↦ true, hmem_top⟩) ^ 2 := by
            have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp [hden.ne']
  refine le_antisymm ?_ hlo
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
  let f : topStar n → ℝ := fun x ↦
    if x.1 = setCoord i₀ false (fun _ ↦ true) then 1
    else if x.1 = setCoord i₁ false (fun _ ↦ true) then -1 else 0
  have hf_top : f ⟨fun _ ↦ true, hmem_top⟩ = 0 := by
    simp [f, (topStar_leaf_ne_top i₀).symm, (topStar_leaf_ne_top i₁).symm]
  have hf_leaf : ∀ i : Fin n, f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ =
      if i = i₀ then 1 else if i = i₁ then -1 else 0 := fun i ↦ by
    simp only [f, (topStar_leaf_injective n).eq_iff]
  have hf_nc : ¬ IsConstOnSubset f := by
    rintro ⟨c, hc⟩
    have h0 := hc ⟨setCoord i₀ false (fun _ ↦ true), hmem_leaf i₀⟩
    have h1 := hc ⟨fun _ ↦ true, hmem_top⟩
    rw [hf_leaf i₀] at h0; simp only [↓reduceIte] at h0; rw [hf_top] at h1; linarith
  have hexp : subsetExpect (topStar n) f = 0 := by
    rw [subsetExpect_def, sum_topStar, hf_top, zero_add]
    simp_rw [hf_leaf]
    have hsum : (∑ i : Fin n, (if i = i₀ then (1 : ℝ) else if i = i₁ then -1 else 0)) = 0 := by
      rw [Finset.sum_eq_add i₀ i₁ h01]
      · simp [h01.symm]
      · intro j _ hj; simp [hj.1, hj.2]
      · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro h; exact absurd (Finset.mem_univ i₁) h
    rw [hsum, zero_div]
  have hsq_sum : (∑ i : Fin n, (f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ -
      f ⟨fun _ ↦ true, hmem_top⟩) ^ 2) = 2 := by
    simp_rw [hf_top, sub_zero, hf_leaf]
    rw [Finset.sum_eq_add i₀ i₁ h01]
    · simp [h01.symm]; norm_num
    · intro j _ hj; simp [hj.1, hj.2]
    · intro h; exact absurd (Finset.mem_univ i₀) h
    · intro h; exact absurd (Finset.mem_univ i₁) h
  have hvar : subsetVar (topStar n) f = 2 / ((n : ℝ) + 1) := by
    rw [subsetVar_eq_subsetExpect_sq_sub hA, hexp, sq, mul_zero, sub_zero, subsetExpect_def,
      sum_topStar, hf_top, zero_pow two_ne_zero, zero_add, card_topStar]
    have hsq2 : (∑ i : Fin n, f ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ ^ 2) = 2 := by
      simpa [hf_top] using hsq_sum
    rw [hsq2]; push_cast; rfl
  have hE : censoredEnergy (topStar n) f = 1 / ((n : ℝ) + 1) := by
    rw [censoredEnergy_topStar, hsq_sum]
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hden.ne']
  have hup := censoredSpectralGap_le_of_not_isConstOnSubset hf_nc
  rw [hE, hvar] at hup
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact hup.trans_eq (by field_simp [hnR.ne', hden.ne'])

/-- Upper bound on $1 + \delta(A_{2k})$ for the even-dimensional monotone top-star $A_{2k}$
($k \ge 1$): $1 + \delta(A_{2k}) \le \frac{1}{k + 1}$. -/
theorem one_add_approxFKGRatio_topStar_two_mul_le {k : ℕ} (hk : 1 ≤ k) :
    1 + approxFKGRatio (topStar (2 * k)) ≤ 1 / ((k : ℝ) + 1) := by
  have hmem_top : (fun _ : Fin (2 * k) ↦ true) ∈ topStar (2 * k) := mem_topStar_iff.mpr (Or.inl rfl)
  have hmem_leaf : ∀ i : Fin (2 * k), setCoord i false (fun _ ↦ true) ∈ topStar (2 * k) :=
    fun i ↦ mem_topStar_iff.mpr (Or.inr ⟨i, rfl⟩)
  have hA : (topStar (2 * k)).Nonempty := ⟨_, hmem_top⟩
  let g : topStar (2 * k) → ℝ := fun x ↦
    if ∃ i : Fin (2 * k), i.1 < k ∧ x.1 = setCoord i false (fun _ ↦ true) then 0 else 1
  let h : topStar (2 * k) → ℝ := fun x ↦
    if ∃ i : Fin (2 * k), k ≤ i.1 ∧ x.1 = setCoord i false (fun _ ↦ true) then 0 else 1
  have hg_top : g ⟨fun _ ↦ true, hmem_top⟩ = 1 := by
    simp only [g, ite_eq_right_iff, forall_exists_index, and_imp]
    intro i _ heq; exact absurd heq.symm (topStar_leaf_ne_top i)
  have hh_top : h ⟨fun _ ↦ true, hmem_top⟩ = 1 := by
    simp only [h, ite_eq_right_iff, forall_exists_index, and_imp]
    intro i _ heq; exact absurd heq.symm (topStar_leaf_ne_top i)
  have hg_leaf : ∀ i : Fin (2 * k), g ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ =
      if i.1 < k then 0 else 1 := fun i ↦ by
    simp only [g]
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceIte]
      exact ite_eq_left ⟨i, hi, rfl⟩
    · simp only [hi, ↓reduceIte]
      exact ite_eq_right (by
        rintro ⟨j, hj, hji⟩; rw [topStar_leaf_injective _ hji] at hi; exact hi hj)
  have hh_leaf : ∀ i : Fin (2 * k), h ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ =
      if k ≤ i.1 then 0 else 1 := fun i ↦ by
    simp only [h]
    by_cases hi : k ≤ i.1
    · simp only [hi, ↓reduceIte]
      exact ite_eq_left ⟨i, hi, rfl⟩
    · simp only [hi, ↓reduceIte]
      exact ite_eq_right (by
        rintro ⟨j, hj, hji⟩; rw [topStar_leaf_injective _ hji] at hi; exact hi hj)
  have hleaf_le : ∀ {x y : topStar (2 * k)}, x ≤ y →
      x = y ∨ y.1 = fun _ ↦ true := by
    intro x y hxy
    have hy := mem_topStar_iff.mp y.2
    rcases hy with hy_top | ⟨j, hy_leaf⟩
    · exact Or.inr hy_top
    · left
      have hx := mem_topStar_iff.mp x.2
      rcases hx with hx_top | ⟨i, hx_leaf⟩
      · exfalso
        have hj := hxy j; rw [hx_top, ← hy_leaf, setCoord_same] at hj
        exact Bool.noConfusion (le_antisymm hj (Bool.false_le _))
      · apply Subtype.ext; rw [← hx_leaf, ← hy_leaf]
        by_cases hij : i = j
        · rw [hij]
        · exfalso
          have hj := hxy j
          rw [← hx_leaf, ← hy_leaf, setCoord_same, setCoord_of_ne _ _ (Ne.symm hij)] at hj
          exact Bool.noConfusion (le_antisymm hj (Bool.false_le _))
  have hg_mono : Monotone g := fun x y hxy ↦ by
    rcases hleaf_le hxy with rfl | hy_top
    · exact le_rfl
    · have hy : y = ⟨fun _ ↦ true, hmem_top⟩ := Subtype.ext hy_top
      rw [hy, hg_top]; dsimp only [g]; split_ifs <;> norm_num
  have hh_mono : Monotone h := fun x y hxy ↦ by
    rcases hleaf_le hxy with rfl | hy_top
    · exact le_rfl
    · have hy : y = ⟨fun _ ↦ true, hmem_top⟩ := Subtype.ext hy_top
      rw [hy, hh_top]; dsimp only [h]; split_ifs <;> norm_num
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩
  let i₁ : Fin (2 * k) := ⟨k, by omega⟩
  have hg_nc : ¬ IsConstOnSubset g := by
    rintro ⟨c, hc⟩
    have h0 := hc ⟨setCoord i₀ false (fun _ ↦ true), hmem_leaf i₀⟩
    have h1 := hc ⟨fun _ ↦ true, hmem_top⟩
    have hi0 : i₀.1 < k := by dsimp [i₀]; omega
    rw [hg_leaf i₀, ite_eq_left hi0] at h0; rw [hg_top] at h1; linarith
  have hh_nc : ¬ IsConstOnSubset h := by
    rintro ⟨c, hc⟩
    have h0 := hc ⟨setCoord i₁ false (fun _ ↦ true), hmem_leaf i₁⟩
    have h1 := hc ⟨fun _ ↦ true, hmem_top⟩
    have hi1 : k ≤ i₁.1 := le_rfl
    rw [hh_leaf i₁, ite_eq_left hi1] at h0; rw [hh_top] at h1; linarith
  have hcard_lt : (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k).card = k := by
    have hbij : (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k) =
        Finset.univ.image (fun j : Fin k ↦ (⟨j.1, by omega⟩ : Fin (2 * k))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by simpa using hab)),
      Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter fun i : Fin (2 * k) ↦ k ≤ i.1).card = k := by
    have hdisj := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k)))) (p := fun i : Fin (2 * k) ↦ i.1 < k)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin, hcard_lt] at hdisj
    omega
  have hsum_g : (∑ i : Fin (2 * k), if i.1 < k then (0 : ℝ) else 1) = (k : ℝ) := by
    have heq : (∑ i : Fin (2 * k), if i.1 < k then (0 : ℝ) else 1) =
        ∑ i : Fin (2 * k), if k ≤ i.1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < k <;> simp [hi, not_lt.mp, not_le.mpr]
    rw [heq, Finset.sum_boole, hcard_ge]
  have hsum_h : (∑ i : Fin (2 * k), if k ≤ i.1 then (0 : ℝ) else 1) = (k : ℝ) := by
    have heq : (∑ i : Fin (2 * k), if k ≤ i.1 then (0 : ℝ) else 1) =
        ∑ i : Fin (2 * k), if i.1 < k then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : k ≤ i.1 <;> simp [hi, not_le.mp, not_lt.mpr]
    rw [heq, Finset.sum_boole, hcard_lt]
  have hEg : subsetExpect (topStar (2 * k)) g = ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    rw [subsetExpect_def, sum_topStar, hg_top, card_topStar]
    simp_rw [hg_leaf]; rw [hsum_g]; push_cast; ring
  have hEh : subsetExpect (topStar (2 * k)) h = ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    rw [subsetExpect_def, sum_topStar, hh_top, card_topStar]
    simp_rw [hh_leaf]; rw [hsum_h]; push_cast; ring
  have hVg : subsetVar (topStar (2 * k)) g =
      (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
    rw [subsetVar_eq_subsetExpect_sq_sub hA]
    have hsq : (fun x : topStar (2 * k) ↦ g x ^ 2) = g := by
      funext x; dsimp only [g]; split_ifs <;> norm_num
    rw [hsq, hEg]
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hVh : subsetVar (topStar (2 * k)) h =
      (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
    rw [subsetVar_eq_subsetExpect_sq_sub hA]
    have hsq : (fun x : topStar (2 * k) ↦ h x ^ 2) = h := by
      funext x; dsimp only [h]; split_ifs <;> norm_num
    rw [hsq, hEh]
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hEgh : subsetExpect (topStar (2 * k)) (fun x ↦ g x * h x) = 1 / (2 * (k : ℝ) + 1) := by
    rw [subsetExpect_def, sum_topStar, hg_top, hh_top, mul_one, card_topStar]
    have hzero : (∑ i : Fin (2 * k),
        g ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩ *
          h ⟨setCoord i false (fun _ ↦ true), hmem_leaf i⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hg_leaf, hh_leaf]
      by_cases hi : i.1 < k
      · simp [hi]
      · simp [hi, not_lt.mp hi]
    rw [hzero, add_zero]; push_cast; rfl
  have hCov : subsetCov (topStar (2 * k)) g h = -((k : ℝ) ^ 2) / (2 * (k : ℝ) + 1) ^ 2 := by
    rw [subsetCov_eq_sub hA, hEgh, hEg, hEh]
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hCorr : subsetCorr (topStar (2 * k)) g h = -(k : ℝ) / ((k : ℝ) + 1) := by
    rw [subsetCorr_def, hCov, hVg, hVh, Real.sqrt_mul_self (by positivity)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hden1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hden2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk_pos.ne', hden1, hden2]
  have hδ_le := approxFKGRatio_le_subsetCorr hg_mono hg_nc hh_mono hh_nc
  rw [hCorr] at hδ_le
  have hden2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h1 : 1 + -(k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by field_simp [hden2]; ring
  linarith

/-- Constant-factor tightness of the upper bound $\gamma(H_A) \le 1 + \delta(A)$ on the monotone
top-star family $A_{2k}$ for $k \ge 1$:
$\frac{1}{4}(1 + \delta(A_{2k})) \le \gamma(H_{A_{2k}}) \le 1 + \delta(A_{2k})$. -/
theorem topStar_upper_bound_tight {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) * (1 + approxFKGRatio (topStar (2 * k))) ≤
        censoredSpectralGap (topStar (2 * k)) ∧
      censoredSpectralGap (topStar (2 * k)) ≤ 1 + approxFKGRatio (topStar (2 * k)) := by
  have h2k : 2 ≤ 2 * k := by omega
  have hA2 : 2 ≤ (topStar (2 * k)).card := by rw [card_topStar]; omega
  refine ⟨?_, censoredSpectralGap_le_one_add_approxFKGRatio (isUpperSet_topStar (2 * k)) hA2⟩
  rw [censoredSpectralGap_topStar h2k]
  have hle := one_add_approxFKGRatio_topStar_two_mul_le hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkp1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  calc
    (1 / 4 : ℝ) * (1 + approxFKGRatio (topStar (2 * k)))
        ≤ (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) := by linarith
    _ ≤ (1 / 4 : ℝ) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hk_pos hkp1) (by norm_num)
    _ = 1 / (2 * ((2 * k : ℕ) : ℝ)) := by push_cast; ring

/-- Exact sharpness of the approximate FKG inequality on the proper monotone subset
$A_2 = \{01, 10, 11\} \subset \{0, 1\}^2$ (with $\mu(A_2) = 3/4$):
$\delta(A_2) = -1/2 = -\sqrt{1 - \mu(A_2)}$. -/
theorem approxFKGRatio_topStar_two :
    approxFKGRatio (topStar 2) = -(1 / 2 : ℝ) ∧
      approxFKGRatio (topStar 2) = -Real.sqrt (1 - cubeDensity (topStar 2)) := by
  have hA2 : 2 ≤ (topStar 2).card := by rw [card_topStar]; norm_num
  have hμ : cubeDensity (topStar 2) = 3 / 4 := by
    rw [cubeDensity_def, card_topStar]; norm_num
  have hsqrt : Real.sqrt (1 - cubeDensity (topStar 2)) = 1 / 2 := by
    rw [hμ, show (1 - 3 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlo := neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio (isUpperSet_topStar 2) hA2
  rw [hsqrt] at hlo
  have hhi := one_add_approxFKGRatio_topStar_two_mul_le (k := 1) le_rfl
  norm_num at hhi
  have heq : approxFKGRatio (topStar 2) = -(1 / 2 : ℝ) := by linarith
  exact ⟨heq, by rw [heq, hsqrt]⟩

/-- Exact sharpness of the robust Poincaré and FKG-to-spectral-gap inequalities on the proper
monotone subset $A_2 = \{01, 10, 11\} \subset \{0, 1\}^2$:
$\gamma(H_{A_2}) = 1/4 = \frac{1 + \delta(A_2)}{2} = \frac{1 - \sqrt{1 - \mu(A_2)}}{2}$. -/
theorem censoredSpectralGap_topStar_two :
    censoredSpectralGap (topStar 2) = 1 / 4 ∧
      censoredSpectralGap (topStar 2) = (1 + approxFKGRatio (topStar 2)) / 2 ∧
      censoredSpectralGap (topStar 2) = (1 - Real.sqrt (1 - cubeDensity (topStar 2))) / 2 := by
  have hgap := censoredSpectralGap_topStar (n := 2) le_rfl
  have ⟨hδ1, hδ2⟩ := approxFKGRatio_topStar_two
  norm_num at hgap
  have hsqrt : Real.sqrt (1 - cubeDensity (topStar 2)) = 1 / 2 := by linarith
  refine ⟨hgap, ?_, ?_⟩
  · rw [hgap, hδ1]; norm_num
  · rw [hgap, hsqrt]; norm_num

end Papers.arxiv_2505_02685
