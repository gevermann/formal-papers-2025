module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_21292.CodePlaceX

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Lemmas

/-!
# Fiber-Sum Principality for Abdón–Torres Algebraic Geometry Codes

Establishes Lemma 5.6 of `arXiv:2511.21292v1`
under standard Lean axioms:

- **Fiber-sum class-group vanishing (`picZeroMap_fiber_sum_eq_zero`, `exists_perm_fiber_x_eq`)**:
  If a permutation `e : Equiv.Perm ι` of an enumeration `P : ι → Place k F` of all finite rational
  places preserves `C_L(P, m P_∞)` with `2^n + 1 ≤ m ≤ ((2^n)^3 - 3 * 2^n - 2) / 2`, then for
  every `a : k` the image in `Pic⁰(F)` of the permuted fiber sum
  `∑ i with x(P i) = a, P (e i)` vanishes, so the divisor is linearly equivalent to
  `2^(n-1) P_∞` and equals the zero divisor of `x - a'` for a unique `a' : k`.

## Main declarations

- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.picZeroMap_fiber_sum_eq_zero`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.exists_perm_fiber_x_eq`:
  Lemma `\label{lem:5.6}`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5, Lemma `\label{lem:5.6}` (`\label{lem:key_AG_Code}`,
  `L963–1074`).

## Formalization Notes

- Proof of Lemma `\label{lem:5.6}` (`L993`): Case 1 writes `m = s * (q/2) + t * (q+1)` with
  `0 ≤ s ≤ q^2 - q - 2` for `m ≤ (q^3 - 3q - 2) / 2`, though when `(q^3 - q^2 - 2q) / 2 < m`
  and `t = 0` one can have `s > q^2 - q - 2` (e.g. `q = 4, m = 24, s = 12 > 10`); dualizing
  `C_m = C'_m` to `C_{M - m} = C'_{M - m}` via `C_m^⊥ = C_{M - m}` when
  `m > (q^3 + 2q^2 - 4q - 6) / 4` proves the full statement on the entire claimed interval.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

section Lemma56

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

private lemma exists_fixedPoint_avoiding_pair (a₁ a₂ : k) :
    ∃ c : k, c ≠ 0 ∧ c ^ (2 ^ n) = c ∧ c ≠ a₁ ^ (2 ^ n + 1) ∧ c ≠ a₂ ^ (2 ^ n + 1) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have h1lt : 1 < 2 ^ n := by have := two_pow_ge_four h.two_le; omega
  have h1le : 1 ≤ 2 ^ n := by omega
  have h1le_sq : 1 ≤ (2 ^ n) ^ 2 := by nlinarith
  set Fq : Finset k := Finset.univ.filter fun c : k ↦ c ^ (2 ^ n) = c
  have hFq_card : Fq.card = 2 ^ n := by
    have hpoly : (X ^ (2 ^ n) - X : k[X]).roots.toFinset = Fq := by
      ext c; simp only [Fq, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
      have hne : (X ^ (2 ^ n) - X : k[X]) ≠ 0 := fun h0 ↦ by
        have hdeg := congrArg natDegree h0
        rw [natDegree_sub_eq_left_of_natDegree_lt
            (by rw [natDegree_X, natDegree_X_pow]; exact h1lt),
          natDegree_X_pow, natDegree_zero] at hdeg
        exact (Nat.two_pow_pos n).ne' hdeg
      rw [mem_roots hne, IsRoot.def, eval_sub, eval_X_pow, eval_X, sub_eq_zero]
    have hle : Fq.card ≤ 2 ^ n := by
      rw [← hpoly]; exact (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (by
          rw [natDegree_sub_eq_left_of_natDegree_lt
            (by rw [natDegree_X, natDegree_X_pow]; exact h1lt), natDegree_X_pow]))
    have hge : 2 ^ n ≤ Fq.card := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
      have hord_g : orderOf g = (2 ^ n) ^ 2 - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
          Fintype.card_eq_nat_card, hk]
      set ζ : kˣ := g ^ (2 ^ n + 1)
      have hord_ζ : orderOf ζ = 2 ^ n - 1 := by
        have hfac : (2 ^ n) ^ 2 - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
          zify [h1le, h1le_sq]; ring
        rw [orderOf_pow, hord_g, hfac, Nat.gcd_eq_right (dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ (by omega)]
      let φ : Fin (2 ^ n - 1) → k := fun j ↦ ((ζ ^ (j : ℕ) : kˣ) : k)
      have hφ_mem : ∀ j, φ j ∈ Fq := fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [φ]
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (j : ℕ), pow_mul]
        have hζ2n : ζ ^ (2 ^ n) = ζ := by
          have : ζ ^ (2 ^ n - 1) = 1 := hord_ζ ▸ pow_orderOf_eq_one ζ
          rw [← Nat.sub_add_cancel h1le, pow_succ, this, one_mul]
        rw [hζ2n]⟩
      have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ Fin.ext <| by
        have hmod := pow_inj_mod.mp (Units.ext heq : ζ ^ (j₁ : ℕ) = ζ ^ (j₂ : ℕ))
        rwa [hord_ζ, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
      have h0 : (0 : k) ∈ Fq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_pow (by positivity)⟩
      have hdisj : (0 : k) ∉ Finset.univ.image φ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; exact (ζ ^ (j : ℕ)).ne_zero hj
      have hsub := Finset.card_le_card (Finset.insert_subset h0
        (show (Finset.univ : Finset (Fin (2 ^ n - 1))).image φ ⊆ Fq from fun _ hx ↦ by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hφ_mem j))
      rw [Finset.card_insert_of_notMem hdisj, Finset.card_image_of_injective _ hφ_inj,
        Finset.card_univ, Fintype.card_fin] at hsub
      omega
    exact le_antisymm hle hge
  have h4 := two_pow_ge_four h.two_le
  have hlt : ({0, a₁ ^ (2 ^ n + 1), a₂ ^ (2 ^ n + 1)} : Finset k).card < Fq.card := by
    have : ({0, a₁ ^ (2 ^ n + 1), a₂ ^ (2 ^ n + 1)} : Finset k).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  obtain ⟨c, hcFq, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
  exact ⟨c, hcnot.1, (Finset.mem_filter.mp hcFq).2, hcnot.2.1, hcnot.2.2⟩

omit [Finite k] hk in
private lemma exists_low_pole_decomposed {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m)
    (hm2 : m ≤ ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4) :
    ∃ s t : ℕ, (s = 0 → 1 ≤ t) ∧ s ≤ (2 ^ n) ^ 2 - 2 ^ n - 2 ∧ t < 2 ^ (n - 1) ∧
      s * 2 ^ (n - 1) + t * (2 ^ n + 1) ≤ m ∧
      (∀ w ∈ AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ), w ≤ m →
        w ≤ s * 2 ^ (n - 1) + t * (2 ^ n + 1)) := by
  classical
  set S : Finset ℕ := (Finset.Iic m).filter fun w ↦
    w ∈ AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ)
  have hne : S.Nonempty := ⟨2 ^ n + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr hm1, AddSubmonoid.subset_closure (by simp)⟩⟩
  set m₀ := S.max' hne
  have hm₀_mem := Finset.max'_mem S hne
  rw [Finset.mem_filter, Finset.mem_Iic] at hm₀_mem
  have hm₀_ge : 2 ^ n + 1 ≤ m₀ := Finset.le_max' S _ (Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr hm1, AddSubmonoid.subset_closure (by simp)⟩)
  obtain ⟨s₀, t₀, hm₀_eq⟩ : ∃ s₀ t₀ : ℕ, m₀ = s₀ * 2 ^ (n - 1) + t₀ * (2 ^ n + 1) := by
    have hcl : ∀ w ∈ AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ),
        ∃ s₀ t₀ : ℕ, w = s₀ * 2 ^ (n - 1) + t₀ * (2 ^ n + 1) := by
      intro w hw
      induction hw using AddSubmonoid.closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add z₁ z₂ _ _ ih₁ ih₂ =>
        obtain ⟨s₁, t₁, rfl⟩ := ih₁; obtain ⟨s₂, t₂, rfl⟩ := ih₂
        exact ⟨s₁ + s₂, t₁ + t₂, by ring⟩
    exact hcl m₀ hm₀_mem.2
  set A := 2 ^ (n - 1); set B := 2 ^ n + 1
  set s := s₀ + (t₀ / A) * B
  set t := t₀ % A
  have hA_pos : 0 < A := Nat.two_pow_pos _
  have hm₀_st : m₀ = s * A + t * B := by
    rw [hm₀_eq]; dsimp only [s, t]
    conv_lhs => rw [← Nat.div_add_mod t₀ A]
    ring
  have ht_lt : t < A := Nat.mod_lt _ hA_pos
  have hs_le : s ≤ (2 ^ n) ^ 2 - 2 ^ n - 2 := by
    have h4 := two_pow_ge_four h.two_le
    have h2n := h.two_pow_eq_two_mul
    have hmul_ub : s * A ≤ m := by
      have hle : m₀ ≤ m := hm₀_mem.1
      rw [hm₀_st] at hle; exact (Nat.le_add_right _ _).trans hle
    have hmul4 : s * 2 * 2 ^ n ≤ (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6 := by
      have hsub1 := hmul_ub.trans hm2
      have hsub2 : 4 * (s * A) ≤ (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6 :=
        (Nat.mul_le_mul_left 4 hsub1).trans (Nat.mul_div_le _ 4)
      rw [show 4 * (s * A) = s * 2 * (2 * A) by ring, ← h2n] at hsub2
      exact hsub2
    have h2q : s * 2 ≤ (2 ^ n) ^ 2 + 2 * 2 ^ n - 4 := by
      by_contra! hgt
      have h1 : (2 ^ n) ^ 2 + 2 * 2 ^ n - 3 ≤ s * 2 := by omega
      have h2 := Nat.mul_le_mul_right (2 ^ n) h1
      have hsub3 : ((2 ^ n) ^ 2 + 2 * 2 ^ n - 3) * 2 ^ n =
          (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 3 * 2 ^ n := by
        zify [show 3 ≤ (2 ^ n) ^ 2 + 2 * 2 ^ n by nlinarith,
          show 3 * 2 ^ n ≤ (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 by nlinarith]; ring
      rw [hsub3] at h2
      have : (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6 <
          (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 3 * 2 ^ n := by
        zify [show 4 * 2 ^ n + 6 ≤ (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 by nlinarith,
          show 3 * 2 ^ n ≤ (2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 by nlinarith]; omega
      omega
    have hq2 : s ≤ ((2 ^ n) ^ 2 / 2) + 2 ^ n - 2 := by
      have : (2 ^ n) ^ 2 = 2 * ((2 ^ n) ^ 2 / 2) := by rw [h2n]; ring_nf; omega
      omega
    have : ((2 ^ n) ^ 2 / 2) + 2 ^ n - 2 ≤ (2 ^ n) ^ 2 - 2 ^ n - 2 := by
      have : 2 * 2 ^ n ≤ (2 ^ n) ^ 2 / 2 := by
        have hA2 : 2 ≤ A := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
          simpa [A, pow_add] using Nat.mul_le_mul_left 2 (Nat.two_pow_pos r)
        have hsq : (2 ^ n) ^ 2 / 2 = 2 * A ^ 2 := by
          rw [h2n, show (2 * A) ^ 2 = 2 * (2 * A ^ 2) by ring, Nat.mul_div_right _ (by decide)]
        rw [hsq, show 2 * 2 ^ n = 4 * A by rw [h2n]; ring]
        nlinarith
      omega
    omega
  refine ⟨s, t, fun hs0 ↦ ?_, hs_le, ht_lt, hm₀_st ▸ hm₀_mem.1, fun w hw hwm ↦ ?_⟩
  · rw [hs0, zero_mul, zero_add] at hm₀_st
    by_contra ht0; have : t = 0 := by omega
    rw [this, zero_mul] at hm₀_st
    have : 2 ^ n + 1 ≤ 0 := hm₀_st ▸ hm₀_ge
    omega
  · exact hm₀_st ▸ Finset.le_max' S w (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hwm, hw⟩)

private lemma mem_artinSchreierImage_of_fiber_point (β a b : k)
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    b + β ^ 2 * a ^ 2 + β * a ∈ artinSchreierImage k := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two
  set γ : k := b + β ^ 2 * a ^ 2 + β * a
  have hpoly_γ : (abdonTorresPoly k n).eval γ =
      (a + β ^ (2 ^ n)) ^ (2 ^ n + 1) + β ^ (2 ^ n + 1) := by
    dsimp only [γ]
    rw [add_assoc, eval_abdonTorresPoly_add, hb,
      show β ^ 2 * a ^ 2 + β * a = (β * a) ^ 2 + β * a by ring,
      eval_abdonTorresPoly_sq_add_self h.one_le,
      pow_succ (a + β ^ (2 ^ n)), add_pow_expChar_pow _ _ 2 n,
      ← pow_mul, ← sq, pow_card_sq_local hk β]
    calc a ^ (2 ^ n + 1) + ((β * a) ^ (2 ^ n) + β * a)
        = a ^ (2 ^ n + 1) + (β ^ (2 ^ n) * a ^ (2 ^ n) + β * a) := by rw [mul_pow]
      _ = (a ^ (2 ^ n) + β) * (a + β ^ (2 ^ n)) + β ^ (2 ^ n + 1) := by
          rw [pow_succ a (2 ^ n), pow_succ' β (2 ^ n)]; ring_nf; simp [CharTwo.two_eq_zero]
  have htr : ((abdonTorresPoly k n).eval γ) ^ (2 ^ n) + (abdonTorresPoly k n).eval γ = 0 := by
    rw [hpoly_γ, add_pow_expChar_pow _ _ 2 n,
      CharTwo.add_eq_zero.mp (pow_succ_two_pow_pow_add_self hk (a + β ^ (2 ^ n))),
      CharTwo.add_eq_zero.mp (pow_succ_two_pow_pow_add_self hk β)]
    exact CharTwo.add_self_eq_zero _
  have hsum_tr : (abdonTorresPoly k (2 * n)).eval γ = 0 := by
    rw [eval_abdonTorresPoly]
    have hsplit : Finset.range (2 * n) =
        Finset.range n ∪ (Finset.range n).image (· + n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        by_cases hjn : j < n
        · exact Or.inl hjn
        · exact Or.inr ⟨j - n, by omega, by omega⟩
      · rintro (hj | ⟨i, hi, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range n) ((Finset.range n).image (· + n)) :=
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj₂
        rw [Finset.mem_range] at hj₁; omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ heq ↦ add_right_cancel heq), ← eval_abdonTorresPoly]
    have h2sum : (∑ i ∈ Finset.range n, γ ^ (2 ^ (i + n))) =
        ((abdonTorresPoly k n).eval γ) ^ (2 ^ n) := by
      rw [eval_abdonTorresPoly, sum_pow_two_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, ← pow_add]
    rw [h2sum, add_comm, htr]
  set K : Finset k := Finset.univ.filter fun u : k ↦ (abdonTorresPoly k (2 * n)).eval u = 0
  have hsub : artinSchreierImage k ⊆ K := fun u hu ↦ by
    obtain ⟨δ, rfl⟩ := mem_artinSchreierImage_iff.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [eval_abdonTorresPoly_sq_add_self (by have := h.one_le; omega),
      show 2 ^ (2 * n) = (2 ^ n) ^ 2 by rw [mul_comm, pow_mul, sq],
      pow_card_sq_local hk δ, CharTwo.add_self_eq_zero]
  have hK_card : K.card ≤ (2 ^ n) ^ 2 / 2 := by
    have h2n1 : 1 ≤ 2 * n := by have := h.one_le; omega
    have hroots : K.val ≤ (abdonTorresPoly k (2 * n)).roots :=
      (Multiset.le_iff_subset K.nodup).mpr fun u hu ↦
        (mem_roots (monic_abdonTorresPoly h2n1).ne_zero).mpr <| by
          simpa [IsRoot.def] using (Finset.mem_filter.mp hu).2
    have hle := (Multiset.card_le_card hroots).trans (card_roots' _)
    rw [Finset.card_val, natDegree_abdonTorresPoly h2n1] at hle
    have hdiv : 2 ^ (2 * n - 1) = (2 ^ n) ^ 2 / 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, pow_succ',
        show (2 ^ (r + 1)) ^ 2 = 2 * (2 * 2 ^ (2 * r)) by ring_nf]
      omega
    omega
  have heq : artinSchreierImage k = K :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_artinSchreierImage hk]; exact hK_card)
  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_tr⟩

private lemma card_sdiff_fiber_artinSchreier [DecidableEq k] (β : k) :
    (artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1))).card =
      (2 ^ n) ^ 2 / 2 - 2 ^ (n - 1) := by
  have := h.char_two
  rw [Finset.card_sdiff_of_subset (abdonTorresFiber_pow_subset_artinSchreierImage h.one_le hk β),
    card_artinSchreierImage hk, card_abdonTorresFiber_pow h.one_le hk β]

private lemma card_sdiff_fiber_gt [DecidableEq k] {t : ℕ} (ht : t < 2 ^ (n - 1)) (β : k) :
    (t - 1) * (2 ^ n + 1) <
      (artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1))).card := by
  rw [h.card_sdiff_fiber_artinSchreier hk β]
  have h2n := h.two_pow_eq_two_mul
  have hm2 : 2 ≤ 2 ^ (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    simpa [pow_add] using Nat.mul_le_mul_left 2 (Nat.two_pow_pos r)
  set m := 2 ^ (n - 1)
  have hsq : (2 ^ n) ^ 2 / 2 = 2 * m ^ 2 := by
    rw [h2n, show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  rw [hsq, show 2 ^ n + 1 = 2 * m + 1 by rw [h2n]]
  have ht1 : t ≤ m - 1 := by omega
  have hmul : (t - 1) * (2 * m + 1) ≤ (m - 2) * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
  have hge : (m - 2) * (2 * m + 1) < 2 * m ^ 2 - m := by
    zify [hm2, show m ≤ 2 * m ^ 2 by nlinarith]; nlinarith
  omega

omit [Finite k] hk in
private lemma two_pow_pred_add_le_half_sq_sub {t : ℕ} (ht : t < 2 ^ (n - 1)) :
    t + 2 ≤ (2 ^ n) ^ 2 / 2 - 2 ^ (n - 1) := by
  have h2n := h.two_pow_eq_two_mul
  have hm2 : 2 ≤ 2 ^ (n - 1) := two_le_two_pow_pred h.two_le
  set m_A := 2 ^ (n - 1)
  have hsq : (2 ^ n) ^ 2 / 2 = 2 * m_A ^ 2 := by
    rw [h2n, show (2 * m_A) ^ 2 = 2 * (2 * m_A ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  rw [hsq]
  have : 2 * m_A ^ 2 - m_A ≥ m_A + 1 := by
    zify [show m_A ≤ 2 * m_A ^ 2 by nlinarith]; nlinarith
  omega

private lemma card_shiftedY_sub_C_filter_eq {ι : Type*} [Fintype ι] [DecidableEq k]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (β γ : k) (hγ : γ ∈ artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1))) :
    (Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β - algebraMap k F γ)).card =
      2 ^ n + 1 := by
  classical
  rw [Finset.mem_sdiff] at hγ
  obtain ⟨S, hScard, hSrat, hprinc⟩ := h.principal_shiftedY_sub_C_of_mem_sdiff hk hγ.1 hγ.2
  have heq_set : (Finset.univ.filter fun i : ι ↦
      0 < (P i).ord (h.shiftedY β - algebraMap k F γ)) =
      Finset.univ.filter fun i : ι ↦ P i ∈ S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff (P i)) hprinc
    rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_add,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero, zero_add,
      show (∑ Q ∈ S, WeilDivisor.ofPoint Q).coeff (P i) =
        ∑ Q ∈ S, (WeilDivisor.ofPoint Q).coeff (P i) by
        change (∑ Q ∈ S, WeilDivisor.ofPoint Q) (P i) =
          ∑ Q ∈ S, (WeilDivisor.ofPoint Q) (P i)
        rw [Finsupp.finsetSum_apply]] at hc
    by_cases hiS : P i ∈ S
    · rw [Finset.sum_eq_single (P i)
        (fun Q _ hQ ↦ WeilDivisor.coeff_ofPoint_of_ne hQ.symm) (fun hn ↦ absurd hiS hn),
        WeilDivisor.coeff_ofPoint_self] at hc
      exact iff_of_true (by omega) hiS
    · rw [Finset.sum_eq_zero fun Q hQ ↦
        WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hiS (by rwa [heq]))] at hc
      exact iff_of_false (by omega) hiS
  rw [heq_set]
  refine (Finset.card_bij (fun i _ ↦ P i)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ heq ↦ hPinj heq)
    fun Q hQ ↦ by
      obtain ⟨i, hi⟩ := hPsurj Q (hSrat Q hQ).1 (hSrat Q hQ).2
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hQ⟩, hi⟩).trans hScard

omit [Finite k] hk in
private lemma disjoint_shiftedY_sub_C_filter {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (β : k) {γ₁ γ₂ : k} (hne : γ₁ ≠ γ₂) :
    Disjoint
      (Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β - algebraMap k F γ₁))
      (Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β - algebraMap k F γ₂)) := by
  classical
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rw [Finset.mem_filter] at hi₁ hi₂
  set Q := P i
  have h1 : Q.valuation (h.shiftedY β - algebraMap k F γ₁) < 1 :=
    (Q.valuation_lt_one_iff_ord_pos (h.shiftedY_sub_C_ne_zero β γ₁)).mpr hi₁.2
  have h2 : Q.valuation (h.shiftedY β - algebraMap k F γ₂) < 1 :=
    (Q.valuation_lt_one_iff_ord_pos (h.shiftedY_sub_C_ne_zero β γ₂)).mpr hi₂.2
  have hsub : Q.valuation (algebraMap k F (γ₂ - γ₁)) < 1 := by
    rw [map_sub, show algebraMap k F γ₂ - algebraMap k F γ₁ =
      (h.shiftedY β - algebraMap k F γ₁) - (h.shiftedY β - algebraMap k F γ₂) by ring]
    exact Valuation.map_sub_lt _ h1 h2
  rw [Q.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
    ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hne)))] at hsub
  exact lt_irrefl _ hsub

private lemma fiber_shiftedY_same_beta {ι : Type*} [Fintype ι] [DecidableEq k] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < 2 ^ (n - 1))
    (hcode_m : ∀ {K : Finset ι}, K.card = t * (2 ^ n + 1) → ∀ {w : F},
      w ∈ riemannRochSpace (((t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) →
      w ≠ 0 → (∀ i ∈ K, 0 < (P i).ord w) →
      h.picZeroMap (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = 0)
    (β : k) {γ₁ γ₂ : k}
    (hγ₁ : γ₁ ∈ artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1)))
    (hγ₂ : γ₂ ∈ artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1))) :
    h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦
        0 < (P i).ord (h.shiftedY β - algebraMap k F γ₁), WeilDivisor.ofPoint (P (e i))) =
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦
        0 < (P i).ord (h.shiftedY β - algebraMap k F γ₂), WeilDivisor.ofPoint (P (e i))) := by
  classical
  have := h.char_two
  rcases eq_or_ne γ₁ γ₂ with rfl | hne12; · rfl
  set Dβ := artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1))
  have hcard_Dβ : t - 1 ≤ (Dβ \ {γ₁, γ₂}).card := by
    rw [Finset.card_sdiff]
    have hsub_le : (({γ₁, γ₂} : Finset k) ∩ Dβ).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
    have hDβ_card : Dβ.card = (2 ^ n) ^ 2 / 2 - 2 ^ (n - 1) :=
      h.card_sdiff_fiber_artinSchreier hk β
    have hge := h.two_pow_pred_add_le_half_sq_sub ht
    omega
  obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hcard_Dβ
  have hV_Dβ : ∀ γ ∈ V, γ ∈ Dβ := fun γ hγ ↦ (Finset.mem_sdiff.mp (hV_sub hγ)).1
  have hV_ne1 : γ₁ ∉ V := fun h1 ↦ (Finset.mem_sdiff.mp (hV_sub h1)).2 (by simp)
  have hV_ne2 : γ₂ ∉ V := fun h2 ↦ (Finset.mem_sdiff.mp (hV_sub h2)).2 (by simp)
  let Z : k → Finset ι := fun γ ↦
    Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β - algebraMap k F γ)
  have hsum_eq : ∀ (γ₀ : k), γ₀ ∈ Dβ → γ₀ ∉ V →
      h.picZeroMap (∑ i ∈ Z γ₀, WeilDivisor.ofPoint (P (e i))) +
        ∑ γ ∈ V, h.picZeroMap (∑ i ∈ Z γ, WeilDivisor.ofPoint (P (e i))) = 0 := by
    intro γ₀ hγ₀ hγ₀V
    set K := insert γ₀ V
    have hK_card : K.card = t := by rw [Finset.card_insert_of_notMem hγ₀V, hV_card]; omega
    have hZ_disj : Set.PairwiseDisjoint (K : Set k) Z :=
      fun x _ y _ hxy ↦ h.disjoint_shiftedY_sub_C_filter β hxy
    have hZK_card : (K.biUnion Z).card = t * (2 ^ n + 1) := by
      rw [Finset.card_biUnion hZ_disj]
      have hterm : ∀ γ ∈ K, (Z γ).card = 2 ^ n + 1 := fun γ hγ ↦ by
        rcases Finset.mem_insert.mp hγ with rfl | hγV
        · exact h.card_shiftedY_sub_C_filter_eq hk hPinj hPne hPsurj β _ hγ₀
        · exact h.card_shiftedY_sub_C_filter_eq hk hPinj hPne hPsurj β γ (hV_Dβ γ hγV)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hK_card]
    set w : F := ∏ γ ∈ K, (h.shiftedY β - algebraMap k F γ)
    have hw_rr : w ∈ riemannRochSpace
        (((t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      rw [← hK_card]
      exact h.riemannRochSpace_prod_mem K (2 ^ n + 1)
        (fun γ ↦ h.shiftedY β - algebraMap k F γ) fun γ _ ↦ h.shiftedY_sub_C_mem_rr β γ
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun γ _ ↦ h.shiftedY_sub_C_ne_zero β γ
    have hKw : ∀ i ∈ K.biUnion Z, 0 < (P i).ord w := fun i hi ↦ by
      obtain ⟨γ, hγK, hiZ⟩ := Finset.mem_biUnion.mp hi
      exact ord_prod_pos_of_mem K (fun γ ↦ h.shiftedY β - algebraMap k F γ) (P i)
        (fun γ' _ ↦ (P i).mem_integers_iff_ord_nonneg.mp
          (h.shiftedY_sub_C_mem_integers (hPne i) β γ'))
        ⟨γ, hγK, (Finset.mem_filter.mp hiZ).2⟩
        fun γ' _ ↦ h.shiftedY_sub_C_ne_zero β γ'
    have hpic0 := hcode_m hZK_card hw_rr hw0 hKw
    rw [Finset.sum_biUnion hZ_disj, map_sum, Finset.sum_insert hγ₀V] at hpic0
    exact hpic0
  exact add_right_cancel ((hsum_eq γ₁ hγ₁ hV_ne1).trans (hsum_eq γ₂ hγ₂ hV_ne2).symm)

private lemma fiber_shiftedY_any_beta {ι : Type*} [Fintype ι] [DecidableEq k] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < 2 ^ (n - 1))
    (hcode_m : ∀ {K : Finset ι}, K.card = t * (2 ^ n + 1) → ∀ {w : F},
      w ∈ riemannRochSpace (((t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) →
      w ≠ 0 → (∀ i ∈ K, 0 < (P i).ord w) →
      h.picZeroMap (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = 0)
    (β₁ β₂ : k) {γ₁ γ₂ : k}
    (hγ₁ : γ₁ ∈ artinSchreierImage k \ abdonTorresFiber k n (β₁ ^ (2 ^ n + 1)))
    (hγ₂ : γ₂ ∈ artinSchreierImage k \ abdonTorresFiber k n (β₂ ^ (2 ^ n + 1))) :
    h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦
        0 < (P i).ord (h.shiftedY β₁ - algebraMap k F γ₁), WeilDivisor.ofPoint (P (e i))) =
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦
        0 < (P i).ord (h.shiftedY β₂ - algebraMap k F γ₂), WeilDivisor.ofPoint (P (e i))) := by
  classical
  have := h.char_two
  by_cases hβ : β₁ = β₂
  · subst hβ
    exact h.fiber_shiftedY_same_beta hk hPinj hPne hPsurj e ht1 ht hcode_m β₁ hγ₁ hγ₂
  · set Z₁ : k → Finset ι := fun γ ↦
      Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β₁ - algebraMap k F γ)
    set D₁ := artinSchreierImage k \ abdonTorresFiber k n (β₁ ^ (2 ^ n + 1))
    have hD₁_card : t - 1 ≤ (D₁ \ {γ₁}).card := by
      rw [Finset.card_sdiff]
      have hsub_le : (({γ₁} : Finset k) ∩ D₁).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      have hD₁c : D₁.card = (2 ^ n) ^ 2 / 2 - 2 ^ (n - 1) :=
        h.card_sdiff_fiber_artinSchreier hk β₁
      have hge := h.two_pow_pred_add_le_half_sq_sub ht
      omega
    obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hD₁_card
    have hV_D₁ : ∀ γ ∈ V, γ ∈ D₁ := fun γ hγ ↦ (Finset.mem_sdiff.mp (hV_sub hγ)).1
    have hV_ne1 : γ₁ ∉ V := fun h1 ↦ (Finset.mem_sdiff.mp (hV_sub h1)).2 (by simp)
    set U : Finset ι := V.biUnion Z₁
    have hU_card : U.card = (t - 1) * (2 ^ n + 1) := by
      rw [Finset.card_biUnion (fun x _ y _ hxy ↦ h.disjoint_shiftedY_sub_C_filter β₁ hxy)]
      have hterm : ∀ γ ∈ V, (Z₁ γ).card = 2 ^ n + 1 := fun γ hγ ↦
        h.card_shiftedY_sub_C_filter_eq hk hPinj hPne hPsurj β₁ γ (hV_D₁ γ hγ)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hV_card]
    set D₂ := artinSchreierImage k \ abdonTorresFiber k n (β₂ ^ (2 ^ n + 1))
    set bad : Finset k :=
      D₂.filter fun γ' ↦ ∃ i ∈ U, 0 < (P i).ord (h.shiftedY β₂ - algebraMap k F γ')
    have hbad_le : bad.card ≤ U.card := by
      let f : U → D₂ := fun i ↦
        if hex : ∃ γ' ∈ D₂, 0 < (P i.1).ord (h.shiftedY β₂ - algebraMap k F γ') then
          ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
        else ⟨γ₂, hγ₂⟩
      have hf_surj : bad ⊆ Finset.univ.image (fun u : U ↦ (f u : k)) := fun γ' hγ' ↦ by
        obtain ⟨hγ'D₂, i, hiU, hi_pos⟩ := Finset.mem_filter.mp hγ'
        refine Finset.mem_image.mpr ⟨⟨i, hiU⟩, Finset.mem_univ _, ?_⟩
        have hex : ∃ γ'' ∈ D₂, 0 < (P i).ord (h.shiftedY β₂ - algebraMap k F γ'') :=
          ⟨γ', hγ'D₂, hi_pos⟩
        dsimp only [f]
        split
        · next hex' =>
            set γ'' := Classical.choose hex'
            have hγ''_pos := (Classical.choose_spec hex').2
            by_contra hne
            have h1 : (P i).valuation (h.shiftedY β₂ - algebraMap k F γ'') < 1 :=
              ((P i).valuation_lt_one_iff_ord_pos (h.shiftedY_sub_C_ne_zero β₂ γ'')).mpr hγ''_pos
            have h2 : (P i).valuation (h.shiftedY β₂ - algebraMap k F γ') < 1 :=
              ((P i).valuation_lt_one_iff_ord_pos (h.shiftedY_sub_C_ne_zero β₂ γ')).mpr hi_pos
            have hsub : (P i).valuation (algebraMap k F (γ' - γ'')) < 1 := by
              rw [map_sub, show algebraMap k F γ' - algebraMap k F γ'' =
                (h.shiftedY β₂ - algebraMap k F γ'') - (h.shiftedY β₂ - algebraMap k F γ') by ring]
              exact Valuation.map_sub_lt _ h1 h2
            rw [(P i).valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
              ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hne)))] at hsub
            exact lt_irrefl _ hsub
        · next hnot => exact absurd hex hnot
      exact (Finset.card_le_card hf_surj).trans ((Finset.card_image_le).trans (by simp))
    have hlt_bad : bad.card < D₂.card :=
      hbad_le.trans_lt (hU_card ▸ h.card_sdiff_fiber_gt hk ht β₂)
    obtain ⟨γ', hγ'D₂, hγ'not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_bad
    have hγ'_disj : ∀ i ∈ U, ¬ 0 < (P i).ord (h.shiftedY β₂ - algebraMap k F γ') :=
      fun i hiU hpos ↦ hγ'not (Finset.mem_filter.mpr ⟨hγ'D₂, i, hiU, hpos⟩)
    set Z₂ : Finset ι :=
      Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β₂ - algebraMap k F γ')
    have hdisj_U : Disjoint Z₂ U := Finset.disjoint_left.mpr fun i hi₂ hiU ↦
      hγ'_disj i hiU (Finset.mem_filter.mp hi₂).2
    have hsum_V : ∀ (Z₀ : Finset ι), Disjoint Z₀ U → Z₀.card = 2 ^ n + 1 →
        ∀ (w₀ : F),
          w₀ ∈ riemannRochSpace (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) →
        w₀ ≠ 0 → (∀ i ∈ Z₀, 0 < (P i).ord w₀) →
        h.picZeroMap (∑ i ∈ Z₀, WeilDivisor.ofPoint (P (e i))) +
          ∑ γ ∈ V, h.picZeroMap (∑ i ∈ Z₁ γ, WeilDivisor.ofPoint (P (e i))) = 0 := by
      intro Z₀ hdisjZ hZ₀_card w₀ hw₀_rr hw₀_ne hZ₀_pos
      set K := Z₀ ∪ U
      have hK_card : K.card = t * (2 ^ n + 1) := by
        rw [Finset.card_union_of_disjoint hdisjZ, hZ₀_card, hU_card]
        have : (t - 1) + 1 = t := Nat.sub_add_cancel ht1
        nlinarith
      set w : F := w₀ * ∏ γ ∈ V, (h.shiftedY β₁ - algebraMap k F γ)
      have hw_prod_rr : (∏ γ ∈ V, (h.shiftedY β₁ - algebraMap k F γ)) ∈
          riemannRochSpace (((V.card * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
        h.riemannRochSpace_prod_mem V (2 ^ n + 1) (fun γ ↦ h.shiftedY β₁ - algebraMap k F γ)
          fun γ _ ↦ h.shiftedY_sub_C_mem_rr β₁ γ
      have hw_rr : w ∈ riemannRochSpace
          (((t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
        have hmul := h.riemannRochSpace_mul_mem hw₀_rr hw_prod_rr
        rwa [hV_card, show (2 ^ n + 1) + (t - 1) * (2 ^ n + 1) = t * (2 ^ n + 1) by
          have : 1 + (t - 1) = t := by omega
          nlinarith] at hmul
      have hw0 : w ≠ 0 := mul_ne_zero hw₀_ne
        (Finset.prod_ne_zero_iff.mpr fun γ _ ↦ h.shiftedY_sub_C_ne_zero β₁ γ)
      have hKw : ∀ i ∈ K, 0 < (P i).ord w := fun i hi ↦ by
        rw [(P i).ord_mul hw₀_ne
          (Finset.prod_ne_zero_iff.mpr fun γ _ ↦ h.shiftedY_sub_C_ne_zero β₁ γ)]
        have hnn_w₀ : 0 ≤ (P i).ord w₀ := (P i).mem_integers_iff_ord_nonneg.mp
          (Divisor.mem_integers_of_mem_riemannRochSpace
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero])
            hw₀_rr)
        have hnn_prod : 0 ≤ (P i).ord (∏ γ ∈ V, (h.shiftedY β₁ - algebraMap k F γ)) :=
          (P i).mem_integers_iff_ord_nonneg.mp (prod_mem fun γ _ ↦
            h.shiftedY_sub_C_mem_integers (hPne i) β₁ γ)
        rcases Finset.mem_union.mp hi with hi0 | hiU
        · have := hZ₀_pos i hi0; omega
        · obtain ⟨γ, hγV, hiZ⟩ := Finset.mem_biUnion.mp hiU
          have := ord_prod_pos_of_mem V (fun γ' ↦ h.shiftedY β₁ - algebraMap k F γ') (P i)
            (fun γ' _ ↦ (P i).mem_integers_iff_ord_nonneg.mp
              (h.shiftedY_sub_C_mem_integers (hPne i) β₁ γ'))
            ⟨γ, hγV, (Finset.mem_filter.mp hiZ).2⟩
            (fun γ' _ ↦ h.shiftedY_sub_C_ne_zero β₁ γ')
          omega
      have hpic0 := hcode_m hK_card hw_rr hw0 hKw
      rw [Finset.sum_union hdisjZ, map_add,
        show ∑ i ∈ U, WeilDivisor.ofPoint (P (e i)) =
          ∑ γ ∈ V, ∑ i ∈ Z₁ γ, WeilDivisor.ofPoint (P (e i)) from
          Finset.sum_biUnion fun x _ y _ hxy ↦ h.disjoint_shiftedY_sub_C_filter β₁ hxy,
        show h.picZeroMap (∑ γ ∈ V, ∑ i ∈ Z₁ γ, WeilDivisor.ofPoint (P (e i))) =
          ∑ γ ∈ V, h.picZeroMap (∑ i ∈ Z₁ γ, WeilDivisor.ofPoint (P (e i))) from map_sum _ _ _]
        at hpic0
      exact hpic0
    have hdisj_1U : Disjoint (Z₁ γ₁) U := Finset.disjoint_left.mpr fun i hi1 hiU ↦ by
      obtain ⟨γ, hγV, hiγ⟩ := Finset.mem_biUnion.mp hiU
      have hne : γ₁ ≠ γ := by rintro rfl; exact hV_ne1 hγV
      exact Finset.disjoint_left.mp (h.disjoint_shiftedY_sub_C_filter (P := P) β₁ hne) hi1 hiγ
    have hs1 := hsum_V (Z₁ γ₁) hdisj_1U
      (h.card_shiftedY_sub_C_filter_eq hk hPinj hPne hPsurj β₁ γ₁ hγ₁)
      (h.shiftedY β₁ - algebraMap k F γ₁) (h.shiftedY_sub_C_mem_rr β₁ γ₁)
      (h.shiftedY_sub_C_ne_zero β₁ γ₁) fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hs2 := hsum_V Z₂ hdisj_U
      (h.card_shiftedY_sub_C_filter_eq hk hPinj hPne hPsurj β₂ γ' hγ'D₂)
      (h.shiftedY β₂ - algebraMap k F γ') (h.shiftedY_sub_C_mem_rr β₂ γ')
      (h.shiftedY_sub_C_ne_zero β₂ γ') fun i hi ↦ (Finset.mem_filter.mp hi).2
    have heq_γ' := add_right_cancel (hs1.trans hs2.symm)
    exact heq_γ'.trans
      (h.fiber_shiftedY_same_beta hk hPinj hPne hPsurj e ht1 ht hcode_m β₂ hγ'D₂ hγ₂)

private lemma exists_perm_fiber_x_eq_s_zero {ι : Type*} [Fintype ι] [DecidableEq k]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < 2 ^ (n - 1))
    (hcode_m : ∀ {K : Finset ι}, K.card = t * (2 ^ n + 1) → ∀ {w : F},
      w ∈ riemannRochSpace (((t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) →
      w ≠ 0 → (∀ i ∈ K, 0 < (P i).ord w) →
      h.picZeroMap (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = 0)
    (a₁ a₂ : k) :
    h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₁,
        WeilDivisor.ofPoint (P (e i))) =
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₂,
        WeilDivisor.ofPoint (P (e i))) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : k, β₁ ^ (2 ^ n) = a₁ := ⟨a₁ ^ (2 ^ n), by
    rw [← pow_mul, ← sq, pow_card_sq_local hk a₁]⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂ : k, β₂ ^ (2 ^ n) = a₂ := ⟨a₂ ^ (2 ^ n), by
    rw [← pow_mul, ← sq, pow_card_sq_local hk a₂]⟩
  have hsum_all (β a : k) (hβ : β ^ (2 ^ n) = a) :
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = a,
        WeilDivisor.ofPoint (P (e i))) +
      ∑ γ ∈ artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1)),
        h.picZeroMap (∑ i ∈ Finset.univ.filter fun i : ι ↦
          0 < (P i).ord (h.shiftedY β - algebraMap k F γ),
          WeilDivisor.ofPoint (P (e i))) = 0 := by
    set Dβ := artinSchreierImage k \ abdonTorresFiber k n (β ^ (2 ^ n + 1))
    set F_a := Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = a
    let Z : k → Finset ι := fun γ ↦
      Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (h.shiftedY β - algebraMap k F γ)
    have ha_pow : a ^ (2 ^ n) = β := by rw [← hβ, ← pow_mul, ← sq, pow_card_sq_local hk β]
    have hdisj_F : Disjoint F_a (Dβ.biUnion Z) := by
      rw [Finset.disjoint_left]; intro i hiF hiU
      obtain ⟨γ, hγD, hiZ⟩ := Finset.mem_biUnion.mp hiU
      obtain ⟨b, hb, hPi⟩ := h.placeX_spec hk hP hPne i
      have hxa : h.placeX hk hP hPne i = a := (Finset.mem_filter.mp hiF).2
      have hba : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1) := by rwa [← hxa]
      have hord := (Finset.mem_filter.mp hiZ).2
      rw [hPi] at hord
      have h0 : (h.affinePlace hb).valuation (h.shiftedY β - algebraMap k F γ) < 1 :=
        ((h.affinePlace hb).valuation_lt_one_iff_ord_pos (h.shiftedY_sub_C_ne_zero β γ)).mpr hord
      have hmem := h.shiftedY_sub_C_mem_integers (h.affinePlace_ne_inftyPlace hb) β γ
      have hev := ((h.affinePlace hb).evalAtRational_eq_zero_iff_valuation_lt_one
        (h.degree_affinePlace hk hb) ⟨h.shiftedY β - algebraMap k F γ, hmem⟩).mpr h0
      rw [h.eval_shiftedY_sub_C_eq hk hb, hxa] at hev
      have hγ_eq : γ = b + β ^ 2 * a ^ 2 + β * a := by
        rw [CharTwo.sub_eq_add] at hev; exact (CharTwo.add_eq_zero.mp hev).symm
      have hmem_fib : γ ∈ abdonTorresFiber k n (β ^ (2 ^ n + 1)) := by
        rw [mem_abdonTorresFiber, hγ_eq, add_assoc, eval_abdonTorresPoly_add, hba,
          show β ^ 2 * a ^ 2 + β * a = (β * a) ^ 2 + β * a by ring,
          eval_abdonTorresPoly_sq_add_self h.one_le, pow_succ a (2 ^ n), pow_succ β (2 ^ n),
          mul_pow, hβ, ha_pow]
        have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
        linear_combination (β * a) * h2
      exact (Finset.mem_sdiff.mp hγD).2 hmem_fib
    have hdisj_D : Set.PairwiseDisjoint (Dβ : Set k) Z :=
      fun γ₁ _ γ₂ _ h12 ↦ h.disjoint_shiftedY_sub_C_filter β h12
    have hunion_univ : F_a ∪ Dβ.biUnion Z = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨b, hb, hPi⟩ := h.placeX_spec hk hP hPne i
      set a₀ := h.placeX hk hP hPne i
      by_cases ha₀ : a₀ = a
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩)
      · refine Or.inr ⟨b + β ^ 2 * a₀ ^ 2 + β * a₀, Finset.mem_sdiff.mpr
          ⟨h.mem_artinSchreierImage_of_fiber_point hk β a₀ b hb, fun hmem ↦ ha₀ ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hPi ▸ h.ord_shiftedY_sub_C_pos_of_mem hb rfl⟩⟩
        rw [mem_abdonTorresFiber, add_assoc, eval_abdonTorresPoly_add, hb,
          show β ^ 2 * a₀ ^ 2 + β * a₀ = (β * a₀) ^ 2 + β * a₀ by ring,
          eval_abdonTorresPoly_sq_add_self h.one_le] at hmem
        exact eq_of_shiftedY_fiber_pow hβ ha_pow hmem
    have htot_zero : h.picZeroMap (∑ i : ι, WeilDivisor.ofPoint (P (e i))) = 0 := by
      have htot_card : (Finset.univ : Finset ι).card = (2 ^ n) ^ 3 / 2 := by
        rw [Finset.card_univ]; exact h.card_enum_eq hk hPinj hP hPne hPsurj
      have hdeg_tot : Divisor.degree (∑ i : ι, WeilDivisor.ofPoint (P (e i))) =
          (((2 ^ n) ^ 3 / 2 : ℕ) : ℤ) := by
        rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by
            rw [Divisor.degree_ofPoint, hP (e i), Nat.cast_one],
          Finset.sum_const, nsmul_eq_mul, mul_one, htot_card]
      rw [h.picZeroMap_eq_zero_iff]
      refine ⟨Units.mk0 (x ^ (2 ^ n) ^ 2 - x) (h.x_pow_card_sub_x_ne_zero hk), ?_⟩
      rw [h.principal_x_pow_card_sub_x hk hPinj hP hPne hPsurj, hdeg_tot,
        Equiv.sum_comp e (fun i ↦ WeilDivisor.ofPoint (P i)), ← Divisor.goppaEvalDivisor_def]
    have hsplit : (∑ i : ι, WeilDivisor.ofPoint (P (e i))) =
        (∑ i ∈ F_a, WeilDivisor.ofPoint (P (e i))) +
          ∑ γ ∈ Dβ, ∑ i ∈ Z γ, WeilDivisor.ofPoint (P (e i)) := by
      rw [← Finset.sum_biUnion hdisj_D, ← Finset.sum_union hdisj_F, hunion_univ]
    have hsum_Z : h.picZeroMap (∑ γ ∈ Dβ, ∑ i ∈ Z γ, WeilDivisor.ofPoint (P (e i))) =
        ∑ γ ∈ Dβ, h.picZeroMap (∑ i ∈ Z γ, WeilDivisor.ofPoint (P (e i))) := map_sum _ _ _
    rw [hsplit, map_add, hsum_Z] at htot_zero
    exact htot_zero
  set D₁ := artinSchreierImage k \ abdonTorresFiber k n (β₁ ^ (2 ^ n + 1))
  set D₂ := artinSchreierImage k \ abdonTorresFiber k n (β₂ ^ (2 ^ n + 1))
  have hD_card : D₁.card = D₂.card :=
    (h.card_sdiff_fiber_artinSchreier hk β₁).trans (h.card_sdiff_fiber_artinSchreier hk β₂).symm
  obtain ⟨γ₁₀, hγ₁₀⟩ : D₁.Nonempty := by
    rw [← Finset.card_pos, h.card_sdiff_fiber_artinSchreier hk β₁]
    have hge := h.two_pow_pred_add_le_half_sq_sub (Nat.two_pow_pos (n - 1))
    omega
  set v₀ := h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦
    0 < (P i).ord (h.shiftedY β₁ - algebraMap k F γ₁₀), WeilDivisor.ofPoint (P (e i)))
  have hsum1_eq : (∑ γ ∈ D₁, h.picZeroMap (∑ i ∈ Finset.univ.filter fun i : ι ↦
      0 < (P i).ord (h.shiftedY β₁ - algebraMap k F γ), WeilDivisor.ofPoint (P (e i)))) =
      D₁.card • v₀ := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun γ hγ ↦
      h.fiber_shiftedY_any_beta hk hPinj hPne hPsurj e ht1 ht hcode_m β₁ β₁ hγ hγ₁₀
  have hsum2_eq : (∑ γ ∈ D₂, h.picZeroMap (∑ i ∈ Finset.univ.filter fun i : ι ↦
      0 < (P i).ord (h.shiftedY β₂ - algebraMap k F γ), WeilDivisor.ofPoint (P (e i)))) =
      D₁.card • v₀ := by
    rw [hD_card, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun γ hγ ↦
      h.fiber_shiftedY_any_beta hk hPinj hPne hPsurj e ht1 ht hcode_m β₂ β₁ hγ hγ₁₀
  have hs1 := hsum_all β₁ a₁ hβ₁; rw [hsum1_eq] at hs1
  have hs2 := hsum_all β₂ a₂ hβ₂; rw [hsum2_eq] at hs2
  exact add_right_cancel (hs1.trans hs2.symm)

private lemma exists_perm_fiber_x_eq_s_pos {ι : Type*} [Fintype ι] [DecidableEq k]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {s t : ℕ} (hs1 : 1 ≤ s) (hs_le : s ≤ (2 ^ n) ^ 2 - 2 ^ n - 2)
    (ht : t < 2 ^ (n - 1))
    (hcode_m : ∀ {K : Finset ι}, K.card = s * 2 ^ (n - 1) + t * (2 ^ n + 1) → ∀ {w : F},
      w ∈ riemannRochSpace (((s * 2 ^ (n - 1) + t * (2 ^ n + 1) : ℕ) : ℤ) •
        WeilDivisor.ofPoint h.inftyPlace) →
      w ≠ 0 → (∀ i ∈ K, 0 < (P i).ord w) →
      h.picZeroMap (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = 0)
    (a₁ a₂ : k) :
    h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₁,
        WeilDivisor.ofPoint (P (e i))) =
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₂,
        WeilDivisor.ofPoint (P (e i))) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two
  rcases eq_or_ne a₁ a₂ with rfl | ha12; · rfl
  obtain ⟨c, hc0, hcfix, hc1, hc2⟩ := h.exists_fixedPoint_avoiding_pair hk a₁ a₂
  have hTc_card : (abdonTorresFiber k n c).card = 2 ^ (n - 1) :=
    card_abdonTorresFiber_of_pow_add_self_eq_zero h.one_le hk (CharTwo.add_eq_zero.mpr hcfix)
  have ht_lt_Tc : t ≤ (abdonTorresFiber k n c).card := by rw [hTc_card]; omega
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq ht_lt_Tc
  set U_c : Finset k := Finset.univ.filter fun a : k ↦ a ^ (2 ^ n + 1) = c
  have hUc_card : U_c.card = 2 ^ n + 1 := h.card_pow_succ_eq_local hk hc0 hcfix
  have hK_avail : s - 1 ≤ ((Finset.univ : Finset k) \ (insert a₁ (insert a₂ U_c))).card := by
    rw [Finset.card_sdiff]
    have hinter_le : ((insert a₁ (insert a₂ U_c) : Finset k) ∩ Finset.univ).card ≤ 2 ^ n + 3 := by
      rw [Finset.inter_univ]
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hUc_card.le)))
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hk]
    omega
  obtain ⟨K_a, hKa_sub, hKa_card⟩ := Finset.exists_subset_card_eq hK_avail
  have hKa_ne1 : a₁ ∉ K_a := fun h1 ↦ (Finset.mem_sdiff.mp (hKa_sub h1)).2 (by simp)
  have hKa_ne2 : a₂ ∉ K_a := fun h2 ↦ (Finset.mem_sdiff.mp (hKa_sub h2)).2 (by simp)
  have hKa_notUc : ∀ a ∈ K_a, a ∉ U_c := fun a ha hUc ↦
    (Finset.mem_sdiff.mp (hKa_sub ha)).2 (by simp [hUc])
  let Z_x : k → Finset ι := fun a ↦ Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = a
  let Z_y : k → Finset ι := fun b ↦
    Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (y - algebraMap k F b)
  have hsum_pair : ∀ (a₀ : k), a₀ ∉ K_a → a₀ ^ (2 ^ n + 1) ≠ c →
      h.picZeroMap (∑ i ∈ Z_x a₀, WeilDivisor.ofPoint (P (e i))) +
        (∑ a ∈ K_a, h.picZeroMap (∑ i ∈ Z_x a, WeilDivisor.ofPoint (P (e i))) +
          ∑ b ∈ J, h.picZeroMap (∑ i ∈ Z_y b, WeilDivisor.ofPoint (P (e i)))) = 0 := by
    intro a₀ ha₀_Ka ha₀_c
    set K' := insert a₀ K_a
    have hK'_card : K'.card = s := by rw [Finset.card_insert_of_notMem ha₀_Ka, hKa_card]; omega
    have hZx_disj : Set.PairwiseDisjoint (K' : Set k) Z_x := fun x _ y _ hxy ↦
      Finset.disjoint_left.mpr fun i hx hy ↦
        hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have hZy_disj : Set.PairwiseDisjoint (J : Set k) Z_y := fun b₁ _ b₂ _ hb12 ↦
      Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
        obtain ⟨b', hb', hPi⟩ := h.placeX_spec hk hP hPne i
        have h1 := (Finset.mem_filter.mp hi₁).2; rw [hPi] at h1
        have h2 := (Finset.mem_filter.mp hi₂).2; rw [hPi] at h2
        exact hb12
          (((h.ord_y_sub_C_pos_iff hb').mp h1).symm.trans ((h.ord_y_sub_C_pos_iff hb').mp h2))
    have hdisj_xy : Disjoint (K'.biUnion Z_x) (J.biUnion Z_y) := by
      rw [Finset.disjoint_left]; intro i hiX hiY
      obtain ⟨a, haK', hix⟩ := Finset.mem_biUnion.mp hiX
      obtain ⟨b, hbJ, hiy⟩ := Finset.mem_biUnion.mp hiY
      obtain ⟨b', hb', hPi⟩ := h.placeX_spec hk hP hPne i
      have hxa : h.placeX hk hP hPne i = a := (Finset.mem_filter.mp hix).2
      have hb'_a : (abdonTorresPoly k n).eval b' = a ^ (2 ^ n + 1) := by rwa [← hxa]
      have hord := (Finset.mem_filter.mp hiy).2; rw [hPi] at hord
      have hbb' : b' = b := (h.ord_y_sub_C_pos_iff hb').mp hord
      have hac_eq : a ^ (2 ^ n + 1) = c := by
        rw [← hb'_a, hbb']; exact mem_abdonTorresFiber.mp (hJ_sub hbJ)
      rcases Finset.mem_insert.mp haK' with rfl | haKa
      · exact ha₀_c hac_eq
      · exact hKa_notUc a haKa (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac_eq⟩)
    set K_tot := (K'.biUnion Z_x) ∪ (J.biUnion Z_y)
    have hK_tot_card : K_tot.card = s * 2 ^ (n - 1) + t * (2 ^ n + 1) := by
      rw [Finset.card_union_of_disjoint hdisj_xy, Finset.card_biUnion hZx_disj,
        Finset.card_biUnion hZy_disj]
      have hx_term : ∀ a ∈ K', (Z_x a).card = 2 ^ (n - 1) := fun a _ ↦
        h.card_filter_placeX_eq hk hPinj hP hPne hPsurj a
      have hy_term : ∀ b ∈ J, (Z_y b).card = 2 ^ n + 1 := fun b hbJ ↦
        h.card_filter_y_eq hk hPinj hP hPne hPsurj hc0 hcfix (hJ_sub hbJ)
      rw [Finset.sum_congr rfl hx_term, Finset.sum_const, smul_eq_mul, hK'_card,
        Finset.sum_congr rfl hy_term, Finset.sum_const, smul_eq_mul, hJ_card]
    set wx : F := ∏ a ∈ K', (x - algebraMap k F a)
    set wy : F := ∏ b ∈ J, (y - algebraMap k F b)
    have hwx_rr : wx ∈ riemannRochSpace
        (((s * 2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      rw [← hK'_card]
      exact h.riemannRochSpace_prod_mem K' (2 ^ (n - 1))
        (fun a ↦ x - algebraMap k F a) fun a _ ↦ h.x_sub_C_mem_rr a
    have hwy_rr : wy ∈ riemannRochSpace
        (((t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      rw [← hJ_card]
      exact h.riemannRochSpace_prod_mem J (2 ^ n + 1)
        (fun b ↦ y - algebraMap k F b) fun b _ ↦ h.y_sub_C_mem_rr b
    have hw_rr : wx * wy ∈ riemannRochSpace
        (((s * 2 ^ (n - 1) + t * (2 ^ n + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      h.riemannRochSpace_mul_mem hwx_rr hwy_rr
    have hwx0 : wx ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦
      h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
    have hwy0 : wy ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ h0 ↦
      h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b)
    have hw0 : wx * wy ≠ 0 := mul_ne_zero hwx0 hwy0
    have hKw : ∀ i ∈ K_tot, 0 < (P i).ord (wx * wy) := fun i hi ↦ by
      rw [(P i).ord_mul hwx0 hwy0]
      have hnn_wx : 0 ≤ (P i).ord wx := (P i).mem_integers_iff_ord_nonneg.mp
        (prod_mem fun a _ ↦ sub_mem (h.x_mem_integers_of_ne_inftyPlace (hPne i))
          ((P i).algebraMap_mem_integers a))
      have hnn_wy : 0 ≤ (P i).ord wy := (P i).mem_integers_iff_ord_nonneg.mp
        (prod_mem fun b _ ↦ sub_mem (h.y_mem_integers_of_ne_inftyPlace (hPne i))
          ((P i).algebraMap_mem_integers b))
      rcases Finset.mem_union.mp hi with hiX | hiY
      · obtain ⟨a, haK', hix⟩ := Finset.mem_biUnion.mp hiX
        obtain ⟨b, hb, hPi⟩ := h.placeX_spec hk hP hPne i
        have hxa : h.placeX hk hP hPne i = a := (Finset.mem_filter.mp hix).2
        have hpos_x : 0 < (P i).ord wx := ord_prod_pos_of_mem K'
          (fun a' ↦ x - algebraMap k F a') (P i)
          (fun a' _ ↦ (P i).mem_integers_iff_ord_nonneg.mp (sub_mem
            (h.x_mem_integers_of_ne_inftyPlace (hPne i)) ((P i).algebraMap_mem_integers a')))
          ⟨a, haK', by rw [hPi, ← hxa, h.ord_affinePlace_x_sub_C hb]; decide⟩
          fun a' _ h0 ↦ h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a')
        omega
      · obtain ⟨b, hbJ, hiy⟩ := Finset.mem_biUnion.mp hiY
        have hpos_y : 0 < (P i).ord wy := ord_prod_pos_of_mem J
          (fun b' ↦ y - algebraMap k F b') (P i)
          (fun b' _ ↦ (P i).mem_integers_iff_ord_nonneg.mp (sub_mem
            (h.y_mem_integers_of_ne_inftyPlace (hPne i)) ((P i).algebraMap_mem_integers b')))
          ⟨b, hbJ, (Finset.mem_filter.mp hiy).2⟩
          fun b' _ h0 ↦ h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b')
        omega
    have hpic0 := hcode_m hK_tot_card hw_rr hw0 hKw
    have hsum1 : h.picZeroMap (∑ a ∈ K_a, ∑ i ∈ Z_x a, WeilDivisor.ofPoint (P (e i))) =
        ∑ a ∈ K_a, h.picZeroMap (∑ i ∈ Z_x a, WeilDivisor.ofPoint (P (e i))) := map_sum _ _ _
    have hsum2 : h.picZeroMap (∑ b ∈ J, ∑ i ∈ Z_y b, WeilDivisor.ofPoint (P (e i))) =
        ∑ b ∈ J, h.picZeroMap (∑ i ∈ Z_y b, WeilDivisor.ofPoint (P (e i))) := map_sum _ _ _
    rw [Finset.sum_union hdisj_xy, Finset.sum_biUnion hZx_disj, Finset.sum_biUnion hZy_disj,
      Finset.sum_insert ha₀_Ka, add_assoc, map_add, map_add, hsum1, hsum2] at hpic0
    exact hpic0
  exact add_right_cancel
    ((hsum_pair a₁ hKa_ne1 hc1.symm).trans (hsum_pair a₂ hKa_ne2 hc2.symm).symm)

private lemma exists_perm_fiber_x_eq_low {ι : Type*} [Fintype ι] [DecidableEq k] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m)
    (hm2 : m ≤ ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4)
    (hcode : h.onePointCode hP hPne (m : ℤ) =
      h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ)) :
    ∀ a₁ a₂ : k,
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₁,
          WeilDivisor.ofPoint (P (e i))) =
        h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₂,
          WeilDivisor.ofPoint (P (e i))) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨s, t, hst_nz, hs_le, ht_lt, hm₀_le, hm₀_max⟩ := h.exists_low_pole_decomposed hm1 hm2
  have hm_le_card : s * 2 ^ (n - 1) + t * (2 ^ n + 1) ≤ (2 ^ n) ^ 3 / 2 :=
    hm₀_le.trans (hm2.trans (mid_div_four_le_half_cube h.two_le))
  have hcode_m : ∀ {K : Finset ι} (hK : K.card = s * 2 ^ (n - 1) + t * (2 ^ n + 1)) {w : F},
      w ∈ riemannRochSpace (((s * 2 ^ (n - 1) + t * (2 ^ n + 1) : ℕ) : ℤ) •
        WeilDivisor.ofPoint h.inftyPlace) →
      w ≠ 0 → (∀ i ∈ K, 0 < (P i).ord w) →
      h.picZeroMap (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = 0 := by
    intro K hK w hw hw0 hKw
    set m₀ := s * 2 ^ (n - 1) + t * (2 ^ n + 1)
    have hcode_m₀ : h.onePointCode hP hPne (m₀ : ℤ) =
        h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m₀ : ℤ) := by
      have hrr_eq : riemannRochSpace ((m₀ : ℤ) • WeilDivisor.ofPoint h.inftyPlace) =
          riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
        refine le_antisymm (h.riemannRochSpace_zsmul_mono hm₀_le) ?_
        rw [← h.hasWeightedMonomialBasis_inftyPlace.span_eq m,
          ← h.hasWeightedMonomialBasis_inftyPlace.span_eq m₀, Submodule.span_le]
        rintro _ ⟨⟨⟨i, j⟩, hj, hij⟩, rfl⟩
        refine Submodule.subset_span ⟨⟨(i, j), hj, hm₀_max _ ?_ hij⟩, rfl⟩
        rw [show i * 2 ^ (n - 1) + j * (2 ^ n + 1) =
          i • 2 ^ (n - 1) + j • (2 ^ n + 1) by simp [smul_eq_mul]]
        exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp)) i)
          (nsmul_mem (AddSubmonoid.subset_closure (by simp)) j)
      have hcode_sub (P' : ι → Place k F) (hP' : ∀ i, (P' i).degree = 1)
          (hP'ne : ∀ i, P' i ≠ h.inftyPlace) :
          h.onePointCode hP' hP'ne (m₀ : ℤ) = h.onePointCode hP' hP'ne (m : ℤ) := by
        ext v; simp only [onePointCode_def, Divisor.mem_goppaEvalCode_iff]
        constructor
        · rintro ⟨f, rfl⟩
          refine ⟨⟨f.1, hrr_eq ▸ f.2⟩, funext fun i ↦ by
            simp only [Divisor.goppaEvalLinearMap_apply]⟩
        · rintro ⟨f, rfl⟩
          refine ⟨⟨f.1, hrr_eq.symm ▸ f.2⟩, funext fun i ↦ by
            simp only [Divisor.goppaEvalLinearMap_apply]⟩
      rw [hcode_sub P hP hPne, hcode, ← hcode_sub (P ∘ e) (fun i ↦ hP (e i))
        (fun i ↦ hPne (e i))]
    exact h.picZeroMap_sum_of_goppaEvalCode_eq hk hPinj hP hPne hPsurj e hm_le_card hcode_m₀
      hK hw hw0 hKw
  by_cases hs0 : s = 0
  · subst hs0
    have ht1 : 1 ≤ t := hst_nz rfl
    simp only [zero_mul, zero_add] at hcode_m
    exact h.exists_perm_fiber_x_eq_s_zero hk hPinj hP hPne hPsurj e ht1 ht_lt hcode_m
  · exact h.exists_perm_fiber_x_eq_s_pos hk hPinj hP hPne hPsurj e (Nat.pos_of_ne_zero hs0)
      hs_le ht_lt hcode_m

/-- **Lemma 5.6 (Class-group vanishing of permuted fiber sums)**:
If `e : Equiv.Perm ι` preserves `C_L(P, m P_∞)` with `2^n + 1 ≤ m ≤ ((2^n)^3 - 3 * 2^n - 2) / 2`,
then for every `a : k` the image in `Pic⁰(F)` of the permuted fiber sum
`∑ i with x(P i) = a, P (e i)` is zero. -/
theorem picZeroMap_fiber_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq k] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m)
    (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2)
    (hcode : h.onePointCode hP hPne (m : ℤ) =
      h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ)) (a : k) :
    h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a,
        WeilDivisor.ofPoint (P (e i))) = 0 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two
  have hconst : ∀ a₁ a₂ : k,
      h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₁,
          WeilDivisor.ofPoint (P (e i))) =
        h.picZeroMap (∑ i ∈ Finset.univ.filter fun i ↦ h.placeX hk hP hPne i = a₂,
          WeilDivisor.ofPoint (P (e i))) := by
    by_cases hm_low : m ≤ ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4
    · exact h.exists_perm_fiber_x_eq_low hk hPinj hP hPne hPsurj e hm1 hm_low hcode
    · set m' := dualParam n - m
      have h2n := two_pow_eq_two_mul_pred h.two_le
      set A := 2 ^ (n - 1)
      have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
      have hA_sq4 : 4 ≤ A ^ 2 := by nlinarith
      have hA_cubed : 4 * A ≤ A ^ 3 := by nlinarith
      have hA_sq : 2 * A ≤ A ^ 2 := by nlinarith
      have hA_sq2 : 2 * A + 2 ≤ 2 * A ^ 2 := by nlinarith
      have hM : dualParam n = 4 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 :=
        dualParam_eq_of_two_le h.two_le
      have hub_eq : ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2 = 4 * A ^ 3 - 3 * A - 1 :=
        ub_div_two_eq h.two_le
      have hmid_eq : ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4 =
          2 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 := mid_div_four_eq h.two_le
      rw [hub_eq] at hm2
      rw [hmid_eq] at hm_low
      have hM_ge : m ≤ dualParam n := by rw [hM]; omega
      have hm'_lo : 2 ^ n + 1 ≤ m' := by
        dsimp only [m']; rw [hM, h2n]
        have : A + 1 ≤ 2 * A ^ 2 := by nlinarith
        omega
      have hm'_hi : m' ≤ ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4 := by
        dsimp only [m']; rw [hM, hmid_eq]; omega
      have hdual_code : h.onePointCode hP hPne (m' : ℤ) =
          h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m' : ℤ) := by
        have hP'surj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P (e i) = Q := by
          intro Q hQ hQne; obtain ⟨i, hi⟩ := hPsurj Q hQ hQne; exact ⟨e.symm i, by simpa using hi⟩
        have hm'_cast : (m' : ℤ) = (dualParam n : ℤ) - (m : ℤ) := by
          dsimp only [m']; exact Nat.cast_sub hM_ge
        rw [hm'_cast, ← h.euclideanDual_onePointCode hk hPinj hP hPne hPsurj (m : ℤ),
          ← h.euclideanDual_onePointCode hk (hPinj.comp e.injective) (fun i ↦ hP (e i))
            (fun i ↦ hPne (e i)) hP'surj (m : ℤ), hcode]
      exact h.exists_perm_fiber_x_eq_low hk hPinj hP hPne hPsurj e hm'_lo hm'_hi hdual_code
  set F_set : k → Finset ι := fun b ↦ Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = b
  have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset k) F_set := fun b₁ _ b₂ _ h12 ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      h12 ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hF_univ : (Finset.univ : Finset k).biUnion F_set = Finset.univ := by
    ext i; simp [F_set]
  set v := h.picZeroMap (∑ i ∈ F_set a, WeilDivisor.ofPoint (P (e i)))
  have hsum_v : ((2 ^ n) ^ 2) • v = 0 := by
    have htot_zero : h.picZeroMap (∑ i : ι, WeilDivisor.ofPoint (P (e i))) = 0 := by
      have htot_card : (Finset.univ : Finset ι).card = (2 ^ n) ^ 3 / 2 := by
        rw [Finset.card_univ]; exact h.card_enum_eq hk hPinj hP hPne hPsurj
      have hdeg_tot : Divisor.degree (∑ i : ι, WeilDivisor.ofPoint (P (e i))) =
          (((2 ^ n) ^ 3 / 2 : ℕ) : ℤ) := by
        rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by
            rw [Divisor.degree_ofPoint, hP (e i), Nat.cast_one],
          Finset.sum_const, nsmul_eq_mul, mul_one, htot_card]
      rw [h.picZeroMap_eq_zero_iff]
      refine ⟨Units.mk0 (x ^ (2 ^ n) ^ 2 - x) (h.x_pow_card_sub_x_ne_zero hk), ?_⟩
      rw [h.principal_x_pow_card_sub_x hk hPinj hP hPne hPsurj, hdeg_tot,
        Equiv.sum_comp e (fun i ↦ WeilDivisor.ofPoint (P i)), ← Divisor.goppaEvalDivisor_def]
    rw [← hF_univ, Finset.sum_biUnion hF_disj, map_sum] at htot_zero
    have hsum_eq : ∑ b : k, h.picZeroMap (∑ i ∈ F_set b, WeilDivisor.ofPoint (P (e i))) =
        ((2 ^ n) ^ 2) • v := by
      have hcongr : ∀ b ∈ (Finset.univ : Finset k),
          h.picZeroMap (∑ i ∈ F_set b, WeilDivisor.ofPoint (P (e i))) = v :=
        fun b _ ↦ hconst b a
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ,
        Fintype.card_eq_nat_card, hk]
    exact hsum_eq.symm.trans htot_zero
  have htors_v : (2 ^ n + 1) • v = 0 := by
    dsimp only [v]
    rw [map_sum]
    induction F_set a using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, nsmul_add, ih, add_zero]
        exact h.succ_two_pow_nsmul_picZeroMap_ofPoint hk (hP (e i))
  have hcop : ((2 ^ n) ^ 2).Coprime (2 ^ n + 1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 ^ n))).pow_left 2
  have h1 : (1 : ℤ) = (((2 ^ n) ^ 2 : ℕ) : ℤ) * Nat.gcdA ((2 ^ n) ^ 2) (2 ^ n + 1) +
      ((2 ^ n + 1 : ℕ) : ℤ) * Nat.gcdB ((2 ^ n) ^ 2) (2 ^ n + 1) := by
    have hg := Nat.gcd_eq_gcd_ab ((2 ^ n) ^ 2) (2 ^ n + 1)
    rwa [show Nat.gcd ((2 ^ n) ^ 2) (2 ^ n + 1) = 1 from hcop, Nat.cast_one] at hg
  calc v = (1 : ℤ) • v := (one_zsmul v).symm
    _ = (Nat.gcdA ((2 ^ n) ^ 2) (2 ^ n + 1) * (((2 ^ n) ^ 2 : ℕ) : ℤ) +
          Nat.gcdB ((2 ^ n) ^ 2) (2 ^ n + 1) * ((2 ^ n + 1 : ℕ) : ℤ)) • v := by
        rw [mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _), ← h1]
    _ = 0 := by
        rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hsum_v, htors_v,
          smul_zero, smul_zero, add_zero]

/-- **Lemma 5.6 (Zero-divisor conclusion)**:
Under the hypotheses of `picZeroMap_fiber_sum_eq_zero`, for each `a : k` there exists a unique
`a' : k` such that `{i | x(P i) = a}` maps under `e` onto `{j | x(P j) = a'}`, equivalently
`∀ i, P (e i)` has `x`-coordinate depending solely on `x(P i)` (`x(P (e i)) = a'`). -/
theorem exists_perm_fiber_x_eq {ι : Type*} [Finite ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m)
    (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2)
    (hcode : h.onePointCode hP hPne (m : ℤ) =
      h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ)) (a : k) :
    ∃! a' : k, ∀ i : ι, h.placeX hk hP hPne i = a → h.placeX hk hP hPne (e i) = a' := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have := h.char_two
  set F_a := Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = a
  have hF_card : F_a.card = 2 ^ (n - 1) := h.card_filter_placeX_eq hk hPinj hP hPne hPsurj a
  have hpic := h.picZeroMap_fiber_sum_eq_zero hk hPinj hP hPne hPsurj e hm1 hm2 hcode a
  rw [h.picZeroMap_eq_zero_iff] at hpic
  obtain ⟨u, hu⟩ := hpic
  have hdegF : Divisor.degree (∑ i ∈ F_a, WeilDivisor.ofPoint (P (e i))) = (2 ^ (n - 1) : ℤ) := by
    rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [Divisor.degree_ofPoint, hP (e i), Nat.cast_one], Finset.sum_const, nsmul_eq_mul,
      mul_one, hF_card]
    rfl
  rw [hdegF] at hu
  have hinf_zero : (∑ i ∈ F_a, WeilDivisor.ofPoint (P (e i))).coeff h.inftyPlace = 0 := by
    change (∑ i ∈ F_a, WeilDivisor.ofPoint (P (e i))) h.inftyPlace = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ ↦
      show (WeilDivisor.ofPoint (P (e i))) h.inftyPlace = 0 from
        WeilDivisor.coeff_ofPoint_of_ne (hPne (e i)).symm
  have hu_rr : (u : F) ∈
      riemannRochSpace (((2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    rw [mem_riemannRochSpace_zsmul_ofPoint_iff u.ne_zero]
    refine ⟨?_, fun Q hQ ↦ ?_⟩
    · have hc := congrArg (fun D : Divisor k F ↦ D.coeff h.inftyPlace) hu
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_self, mul_one, hinf_zero, zero_sub] at hc
      rw [hc]; push_cast; rfl
    · have hc := congrArg (fun D : Divisor k F ↦ D.coeff Q) hu
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, sub_zero] at hc
      rw [hc]; change 0 ≤ (∑ i ∈ F_a, WeilDivisor.ofPoint (P (e i))) Q
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun i _ ↦
        WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg (P (e i))) Q
  have hlt2n : 2 ^ (n - 1) < 2 ^ n := by
    rw [h.two_pow_eq_two_mul]; have := Nat.two_pow_pos (n - 1); omega
  obtain ⟨c₁, c₀, huc⟩ := (h.mem_riemannRochSpace_inftyPlace_half_iff le_rfl hlt2n).mp hu_rr
  have hc₁ : c₁ ≠ 0 := fun hc0 ↦ by
    rw [hc0, map_zero, zero_mul, zero_add] at huc
    have hinf_ord : h.inftyPlace.ord (u : F) = 0 := by
      rw [huc]; exact h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap c₀)
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff h.inftyPlace) hu
    rw [Divisor.coeff_principal, hinf_ord, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, mul_one, hinf_zero, zero_sub] at hc
    have hpos : (0 : ℤ) < 2 ^ (n - 1) := by positivity
    omega
  set a' : k := -(c₁⁻¹ * c₀)
  have hux : (u : F) = algebraMap k F c₁ * (x - algebraMap k F a') := by
    rw [huc, mul_sub, ← map_mul, show c₁ * a' = -c₀ by dsimp only [a']; field_simp,
      map_neg, sub_neg_eq_add]
  have ha'_of_mem : ∀ i ∈ F_a, h.placeX hk hP hPne (e i) = a' := by
    intro i hiF
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff (P (e i))) hu
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (hPne (e i)), mul_zero, sub_zero] at hc
    have hpos_ord : 0 < (P (e i)).ord (u : F) := by
      rw [hc]
      change 0 < (∑ j ∈ F_a, WeilDivisor.ofPoint (P (e j))) (P (e i))
      rw [Finsupp.finsetSum_apply]
      have hle := Finset.single_le_sum
        (f := fun j ↦ (WeilDivisor.ofPoint (P (e j))).coeff (P (e i)))
        (fun j _ ↦ WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg _) _) hiF
      rw [WeilDivisor.coeff_ofPoint_self] at hle
      exact lt_of_lt_of_le one_pos hle
    have hdx0 : x - algebraMap k F a' ≠ 0 := fun h0 ↦
      h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a')
    rw [hux, (P (e i)).ord_mul ((_root_.map_ne_zero _).mpr hc₁) hdx0,
      (P (e i)).ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap c₁), zero_add] at hpos_ord
    obtain ⟨b, hb, hPei⟩ := h.placeX_spec hk hP hPne (e i)
    rw [hPei] at hpos_ord
    have hx_eq := (h.ord_x_sub_C_pos_iff hb).mp hpos_ord
    have hb' : (abdonTorresPoly k n).eval b = a' ^ (2 ^ n + 1) := by rwa [← hx_eq]
    have hPei' : P (e i) = h.affinePlace hb' :=
      hPei.trans ((h.affinePlace_inj hb hb').mpr ⟨hx_eq, rfl⟩)
    exact (h.placeX_eq_iff hk hP hPne (e i) a').mpr ⟨b, hb', hPei'⟩
  refine ⟨a', fun i hi ↦ ha'_of_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
    fun a'' ha'' ↦ ?_⟩
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by
    rw [card_abdonTorresFiber_pow h.one_le hk a]; exact Nat.two_pow_pos _ :
    0 < (abdonTorresFiber k n (a ^ (2 ^ n + 1))).card)
  obtain ⟨i₀, hi₀⟩ := hPsurj _ (h.degree_affinePlace hk (mem_abdonTorresFiber.mp hb₀))
    (h.affinePlace_ne_inftyPlace (mem_abdonTorresFiber.mp hb₀))
  have hi₀_a : h.placeX hk hP hPne i₀ = a :=
    (h.placeX_eq_iff hk hP hPne i₀ a).mpr ⟨b₀, mem_abdonTorresFiber.mp hb₀, hi₀⟩
  exact (ha'' i₀ hi₀_a).symm.trans
    (ha'_of_mem i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_a⟩))

end Lemma56

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
