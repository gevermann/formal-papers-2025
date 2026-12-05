module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Schmutz, Michael Tait, "Cardinalities
   of $g$-difference sets", arXiv:2501.11736 (v1), https://arxiv.org/abs/2501.11736v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2501_11736.Basic
public import Papers.arxiv_2501_11736.BoseChowla

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Bounded Difference Representations and Asymptotics for `\alpha_g(n)`

Section 4 and Theorem 3 of Eric
Schmutz and Michael Tait, *Cardinalities of $g$-difference sets* (`arXiv:2501.11736v1`), proved in
standard Lean axioms (building on `Papers/arxiv_2501_11736/BoseChowla.lean` for the
Bose–Chowla quotient construction).

## Main declarations

* `card_le_lindstrom_of_lt`, `alphaInt_le_lindstrom`, `limsup_alphaInt_div_sqrt_le_one`,
  `exists_tendsto_zero_alphaInt_upper`: the Lindström difference-sum upper bound on
  $g$-bounded-difference sets in $\{1, \dots, n\}$ and the upper asymptotic
  $\alpha_g(n) \le (1 + o_g(1)) \sqrt{g n}$.
* `exists_prime_modEq_one_mem_Icc_sqrt`, `exists_isBoundedDiffSet_seq_asymptotic`,
  `one_le_liminf_alphaInt_div_sqrt`: primes $q \equiv 1 \pmod{g}$ in short intervals via
  Dirichlet's theorem on primes in arithmetic progressions, yielding sets of size
  $(1 - o(1))\sqrt{g n}$ and $\liminf_{n \to \infty} \alpha_g(n) / \sqrt{g n} \ge 1$.
* `tendsto_alphaInt_div_sqrt`, `exists_delta_alphaInt_asymptotic`: convergence
  $\alpha_g(n) / \sqrt{g n} \to 1$ as $n \to \infty$.
* `isBoundedDiffSet_two_Icc_one_three`, `alphaInt_two_three_eq`, `alphaInt_one_three_eq`:
  concrete finite sanity checks on `{1, 2, 3}`.

## Source correspondence

* Section 1 (`arXiv:2501.11736v1`, lines 154–165):
  `tendsto_alphaInt_div_sqrt`, `exists_delta_alphaInt_asymptotic`.
* Section 4.1 (`arXiv:2501.11736v1`, lines 593–671):
  `card_le_lindstrom_of_lt`, `alphaInt_le_lindstrom`, `limsup_alphaInt_div_sqrt_le_one`,
  `exists_tendsto_zero_alphaInt_upper`.
* Section 4.2 (`arXiv:2501.11736v1`, lines 673–711):
  `exists_prime_modEq_one_mem_Icc_sqrt`, `exists_isBoundedDiffSet_seq_asymptotic`,
  `one_le_liminf_alphaInt_div_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_11736

open Finset

section LindstromUpperBound

private lemma two_mul_sum_Icc_sub (M : ℕ) :
    2 * ∑ m ∈ Finset.Icc 1 M, (M + 1 - m) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hsplit : ∑ m ∈ Finset.Icc 1 M, (M + 1 + 1 - m) =
        ∑ m ∈ Finset.Icc 1 M, ((M + 1 - m) + 1) :=
      Finset.sum_congr rfl fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega
    rw [show M + 1 + 1 - (M + 1) = 1 by omega, hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Icc, smul_eq_mul, mul_one, show M + 1 - 1 = M by omega]
    nlinarith

private lemma two_mul_sum_Icc_id (ℓ : ℕ) : 2 * ∑ t ∈ Finset.Icc 1 ℓ, t = ℓ * (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ + 1)]; nlinarith

private lemma card_sq_le_two_mul_sum_of_fiber_le {α : Type*} (P : Finset α) (f : α → ℕ)
    {g : ℕ} (hg : 1 ≤ g) (hf_pos : ∀ p ∈ P, 1 ≤ f p)
    (hf_fib : ∀ m : ℕ, 1 ≤ m → #(P.filter fun p ↦ f p = m) ≤ g) :
    #P ^ 2 ≤ 2 * g * ∑ p ∈ P, f p := by
  classical
  let s := #P; let M := s / g
  have hpt : ∀ p ∈ P,
      min (f p) (M + 1) + ∑ m ∈ Finset.Icc 1 M, (if f p = m then M + 1 - m else 0) = M + 1 := by
    intro p hp; have hfp : 1 ≤ f p := hf_pos p hp
    by_cases hle : f p ≤ M
    · have hmem : f p ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hfp, hle⟩
      rw [Finset.sum_eq_single (f p) (fun m _ hm ↦ by split_ifs <;> simp_all)
        (fun hnot ↦ absurd hmem hnot)]
      split_ifs <;> omega
    · rw [Finset.sum_eq_zero fun m hm ↦ by rw [Finset.mem_Icc] at hm; split_ifs <;> omega]
      omega
  have hsum_eq : (∑ p ∈ P, min (f p) (M + 1)) +
      ∑ m ∈ Finset.Icc 1 M, #(P.filter fun p ↦ f p = m) * (M + 1 - m) = (M + 1) * s := by
    have h1 := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, smul_eq_mul, mul_comm s] at h1
    have h2 : ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ P, (if f p = m then M + 1 - m else 0) =
        ∑ m ∈ Finset.Icc 1 M, #(P.filter fun p ↦ f p = m) * (M + 1 - m) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rwa [h2] at h1
  have hsum_fib_le : ∑ m ∈ Finset.Icc 1 M, #(P.filter fun p ↦ f p = m) * (M + 1 - m) ≤
      g * ∑ m ∈ Finset.Icc 1 M, (M + 1 - m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_right _ (hf_fib m (Finset.mem_Icc.mp hm).1)
  have hT_le : ∑ p ∈ P, min (f p) (M + 1) ≤ ∑ p ∈ P, f p :=
    Finset.sum_le_sum fun p _ ↦ min_le_left _ _
  have hbound : 2 * g * ((M + 1) * s) ≤ 2 * g * (∑ p ∈ P, f p) + g ^ 2 * (M * (M + 1)) := by
    calc 2 * g * ((M + 1) * s)
        = 2 * g * ((∑ p ∈ P, min (f p) (M + 1)) +
            ∑ m ∈ Finset.Icc 1 M, #(P.filter fun p ↦ f p = m) * (M + 1 - m)) := by rw [hsum_eq]
      _ ≤ 2 * g * ((∑ p ∈ P, f p) + g * ∑ m ∈ Finset.Icc 1 M, (M + 1 - m)) := by gcongr
      _ = 2 * g * (∑ p ∈ P, f p) + g ^ 2 * (2 * ∑ m ∈ Finset.Icc 1 M, (M + 1 - m)) := by ring
      _ = 2 * g * (∑ p ∈ P, f p) + g ^ 2 * (M * (M + 1)) := by rw [two_mul_sum_Icc_sub M]
  have hgm_le : g * M ≤ s := Nat.mul_div_le s g
  have hs_lt : s < g * (M + 1) := Nat.lt_mul_div_succ s hg
  zify at hbound hgm_le hs_lt ⊢
  have hid : (s : ℤ) ^ 2 + (g : ℤ) * ((M : ℤ) + 1) * ((s : ℤ) - (g : ℤ) * M) +
      (s : ℤ) * ((g : ℤ) * ((M : ℤ) + 1) - s) =
      2 * (g : ℤ) * ((M : ℤ) + 1) * s - (g : ℤ) ^ 2 * M * (M + 1) := by ring
  nlinarith

private lemma lindstrom_pair_sq_bound {g n ℓ : ℕ} {A : Finset ℤ}
    (hg : 1 ≤ g) (hℓk : ℓ < #A) (hA : IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) A) :
    (#A * ℓ - ℓ * (ℓ + 1) / 2) ^ 2 ≤ g * n * ℓ * (ℓ + 1) := by
  let k := #A; let a : Fin k ↪o ℤ := A.orderEmbOfFin rfl
  let aN : ℕ → ℤ := fun i ↦ if h : i < k then a ⟨i, h⟩ else 0
  let P : Finset (ℕ × ℕ) := ((Finset.Icc 1 ℓ) ×ˢ (Finset.range k)).filter fun p ↦ p.1 ≤ p.2
  let f : ℕ × ℕ → ℕ := fun p ↦ (aN p.2 - aN (p.2 - p.1)).toNat
  have haN_mem : ∀ {i : ℕ}, i < k → aN i ∈ A := fun {i} hi ↦ by
    dsimp [aN]; split_ifs; exact A.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have haN_Icc : ∀ {i : ℕ}, i < k → 1 ≤ aN i ∧ aN i ≤ (n : ℤ) := fun {i} hi ↦
    Set.mem_Icc.mp (hA.1 (haN_mem hi))
  have hP_card_eq : #P = ∑ t ∈ Finset.Icc 1 ℓ, (k - t) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfil : (Finset.range k).filter (t ≤ ·) = Finset.Ico t k := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfil, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hP_card : #P = k * ℓ - ℓ * (ℓ + 1) / 2 := by
    have hadd : #P + ∑ t ∈ Finset.Icc 1 ℓ, t = ℓ * k := by
      rw [hP_card_eq, ← Finset.sum_add_distrib]
      calc ∑ t ∈ Finset.Icc 1 ℓ, (k - t + t)
          = ∑ _ ∈ Finset.Icc 1 ℓ, k := Finset.sum_congr rfl fun t ht ↦ by
            have := (Finset.mem_Icc.mp ht).2.trans_lt hℓk; omega
        _ = ℓ * k := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have heven := Nat.mul_div_cancel' (Nat.even_mul_succ_self ℓ).two_dvd
    have hsum_id := two_mul_sum_Icc_id ℓ
    have h2 : 2 * #P + ℓ * (ℓ + 1) = 2 * (k * ℓ) := by nlinarith
    omega
  have hf_pos : ∀ p ∈ P, 1 ≤ f p := by
    rintro ⟨t, i⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    rcases hp with ⟨⟨⟨ht1, _⟩, hik⟩, hti⟩
    have ha_lt : a ⟨i - t, by omega⟩ < a ⟨i, hik⟩ := a.strictMono (by simp [Fin.lt_def]; omega)
    dsimp [f, aN]; split_ifs <;> omega
  have hf_fib : ∀ m : ℕ, 1 ≤ m → #(P.filter fun p ↦ f p = m) ≤ g := by
    intro m hm; let φ : ℕ × ℕ → ℤ × ℤ := fun p ↦ (aN p.2, aN (p.2 - p.1))
    have hinj : Set.InjOn φ ((P.filter fun p ↦ f p = m) : Set (ℕ × ℕ)) := by
      rintro ⟨t₁, i₁⟩ h₁ ⟨t₂, i₂⟩ h₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at h₁ h₂
      rcases h₁ with ⟨⟨⟨_, hi₁k⟩, hti₁⟩, _⟩; rcases h₂ with ⟨⟨⟨_, hi₂k⟩, hti₂⟩, _⟩
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      dsimp [aN] at h1 h2; split_ifs at h1 h2 <;> try omega
      have hi_eq : i₁ = i₂ := congrArg Fin.val (a.injective h1)
      have hit_eq : i₁ - t₁ = i₂ - t₂ := congrArg Fin.val (a.injective h2)
      exact Prod.ext (by omega) hi_eq
    have hsub : (P.filter fun p ↦ f p = m).image φ ⊆
        (A ×ˢ A).filter fun q ↦ q.1 - q.2 = (m : ℤ) := by
      rintro q hq; rw [Finset.mem_image] at hq; rcases hq with ⟨⟨t, i⟩, hti, rfl⟩
      simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hti
      rcases hti with ⟨⟨⟨ht, hik⟩, hti⟩, hfm⟩
      have hpos : 1 ≤ f (t, i) := hf_pos (t, i) (Finset.mem_filter.mpr
        ⟨Finset.mk_mem_product (Finset.mem_Icc.mpr ht) (Finset.mem_range.mpr hik), hti⟩)
      simp only [Finset.mem_filter, Finset.mem_product, φ]
      refine ⟨⟨haN_mem hik, haN_mem (by omega)⟩, ?_⟩; dsimp [f] at hfm; omega
    calc #(P.filter fun p ↦ f p = m)
        = #((P.filter fun p ↦ f p = m).image φ) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #((A ×ˢ A).filter fun q ↦ q.1 - q.2 = (m : ℤ)) := Finset.card_le_card hsub
      _ = diffRep A (m : ℤ) := (diffRep_eq_card_filter A (m : ℤ)).symm
      _ ≤ g := hA.2 (m : ℤ) (by omega)
  have hlower := card_sq_le_two_mul_sum_of_fiber_le P f hg hf_pos hf_fib
  have htele : ∀ t ∈ Finset.Icc 1 ℓ,
      (∑ i ∈ Finset.Ico t k, (aN i - aN (i - t))) ≤ (t : ℤ) * n := by
    intro t ht; rw [Finset.mem_Icc] at ht
    let U₁ := Finset.Ico t k; let U₂ := Finset.Ico 0 (k - t)
    have hreindex : ∑ i ∈ U₁, aN (i - t) = ∑ j ∈ U₂, aN j :=
      Finset.sum_nbij' (fun i ↦ i - t) (fun j ↦ j + t)
        (fun i hi ↦ by simp only [U₁, U₂, Finset.mem_Ico] at hi ⊢; omega)
        (fun j hj ↦ by simp only [U₁, U₂, Finset.mem_Ico] at hj ⊢; omega)
        (fun i hi ↦ by simp only [U₁, Finset.mem_Ico] at hi; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    rw [Finset.sum_sub_distrib, hreindex]
    have hs₁ := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := U₁) (s₂ := U₂)) (f := aN)
    have hs₂ := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := U₁) (s₂ := U₂)) (f := aN)
    rw [Finset.sdiff_inter_self_left] at hs₁; rw [Finset.sdiff_inter_self_right] at hs₂
    have hU₂_nonneg : 0 ≤ ∑ j ∈ U₂ \ U₁, aN j := Finset.sum_nonneg fun j hj ↦ by
      have hj₁ := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hj).1).2
      have h1 := (haN_Icc (hj₁.trans_le (Nat.sub_le k t))).1; omega
    have hU₁_sub : U₁ \ U₂ ⊆ Finset.Ico (k - t) k := fun i hi ↦ by
      simp only [Finset.mem_sdiff, U₁, U₂, Finset.mem_Ico] at hi ⊢; omega
    have hU₁_le : ∑ i ∈ U₁ \ U₂, aN i ≤ (t : ℤ) * n := calc
      ∑ i ∈ U₁ \ U₂, aN i ≤ ∑ _ ∈ U₁ \ U₂, (n : ℤ) := Finset.sum_le_sum fun i hi ↦
        (haN_Icc (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1).2).2
      _ = ((#(U₁ \ U₂) : ℕ) : ℤ) * n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℤ) * n := by
        gcongr
        exact_mod_cast ((Finset.card_le_card hU₁_sub).trans (by rw [Nat.card_Ico]; omega))
    linarith
  have hsum_cast : ((∑ p ∈ P, f p : ℕ) : ℤ) =
      ∑ t ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.Ico t k, (aN i - aN (i - t)) := by
    rw [Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hfil : (Finset.range k).filter (t ≤ ·) = Finset.Ico t k := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfil]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos := hf_pos (t, i) (by
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product ht (Finset.mem_range.mpr hi.2), hi.1⟩)
    dsimp [f] at hpos ⊢; omega
  have hupper_Z : (2 : ℤ) * (∑ p ∈ P, f p : ℕ) ≤ (ℓ : ℤ) * (ℓ + 1) * n := by
    rw [hsum_cast]
    have hle := (Finset.sum_le_sum htele).trans_eq (Finset.sum_mul _ _ _).symm
    have hidZ : (2 : ℤ) * ∑ t ∈ Finset.Icc 1 ℓ, (t : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) + 1) := by
      simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) (two_mul_sum_Icc_id ℓ)
    nlinarith
  have hupper : 2 * ∑ p ∈ P, f p ≤ ℓ * (ℓ + 1) * n := by exact_mod_cast hupper_Z
  rw [hP_card] at hlower
  have hgn_mul : 2 * g * ∑ p ∈ P, f p ≤ g * n * ℓ * (ℓ + 1) := by nlinarith
  exact hlower.trans hgn_mul

/-- Lindström upper bound on any bounded-difference subset `A ⊆ {1, ..., n}` when `ℓ < #A`. -/
theorem card_le_lindstrom_of_lt {g n ℓ : ℕ} {A : Finset ℤ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hℓA : ℓ < #A) (hA : IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) A) :
    (#A : ℝ) ≤ Real.sqrt ((g : ℝ) * n * (1 + 1 / (ℓ : ℝ))) + ((ℓ : ℝ) + 1) / 2 := by
  have hsq_nat := lindstrom_pair_sq_bound hg hℓA hA
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hdiv2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self ℓ).two_dvd
  have hle_mul : ℓ * (ℓ + 1) ≤ 2 * (#A * ℓ) := by nlinarith
  have hcast : ((#A * ℓ - ℓ * (ℓ + 1) / 2 : ℕ) : ℝ) =
      (#A : ℝ) * ℓ - (ℓ : ℝ) * (ℓ + 1) / 2 := by
    have hmulR := congrArg (Nat.cast : ℕ → ℝ) (by omega : 2 * (#A * ℓ - ℓ * (ℓ + 1) / 2) =
      2 * (#A * ℓ) - ℓ * (ℓ + 1))
    rw [Nat.cast_sub hle_mul] at hmulR; push_cast at hmulR; linarith
  have hsqrt : (#A : ℝ) * ℓ - (ℓ : ℝ) * (ℓ + 1) / 2 ≤
      Real.sqrt ((g : ℝ) * n * ℓ * (ℓ + 1)) :=
    Real.le_sqrt_of_sq_le (by rw [← hcast]; exact_mod_cast hsq_nat)
  have hsqrt_eq : Real.sqrt ((g : ℝ) * n * ℓ * (ℓ + 1)) / (ℓ : ℝ) =
      Real.sqrt ((g : ℝ) * n * (1 + 1 / (ℓ : ℝ))) := by
    rw [← Real.sqrt_sq hℓ_pos.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq hℓ_pos.le]
    congr 1; field_simp
  have hdiv := div_le_div_of_nonneg_right hsqrt hℓ_pos.le
  rw [hsqrt_eq] at hdiv
  have hleft : ((#A : ℝ) * ℓ - (ℓ : ℝ) * (ℓ + 1) / 2) / (ℓ : ℝ) =
      (#A : ℝ) - ((ℓ : ℝ) + 1) / 2 := by field_simp
  linarith

/-- Unconditional finite-`n` Lindström upper bound on `alphaInt g n` for every `1 ≤ ℓ`. -/
theorem alphaInt_le_lindstrom {g n ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) :
    (alphaInt g n : ℝ) ≤ Real.sqrt ((g : ℝ) * n * (1 + 1 / (ℓ : ℝ))) + (ℓ : ℝ) := by
  by_cases hlt : ℓ < alphaInt g n
  · obtain ⟨A, hA, hcard⟩ := exists_isBoundedDiffSet_card_eq_alphaInt g n
    have hbound := card_le_lindstrom_of_lt hg hℓ (hcard.symm ▸ hlt) hA
    rw [hcard] at hbound
    have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  · have : (alphaInt g n : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
    linarith [Real.sqrt_nonneg ((g : ℝ) * n * (1 + 1 / (ℓ : ℝ)))]

private lemma alphaInt_div_sqrt_eventually_le_upper {g : ℕ} (hg : 1 ≤ g) :
    ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 1) ∧
      ∀ n : ℕ, 1 ≤ n →
        (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)) ≤ u n := by
  let ℓ : ℕ → ℕ := fun n ↦ max 1 ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊
  let u : ℕ → ℝ := fun n ↦
    Real.sqrt (1 + 1 / (ℓ n : ℝ)) + (ℓ n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))
  have hℓ_atTop : Filter.Tendsto (fun n : ℕ ↦ (ℓ n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    let M : ℝ := max 0 B + 1
    refine ⟨Nat.ceil (M ^ 4), fun n hn ↦ ?_⟩
    have hn_real : M ^ 4 ≤ (n : ℝ) := Nat.ceil_le.mp hn
    have hM_nonneg : 0 ≤ M := by positivity
    have hsqrt2 : M ^ 2 ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith [show (M ^ 2) ^ 2 = M ^ 4 by ring])
    have hsqrt1 : M ≤ Real.sqrt (Real.sqrt (n : ℝ)) := Real.le_sqrt_of_sq_le hsqrt2
    have hfloor : M - 1 < (⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).trans_le' (by linarith)
    exact (by dsimp [M]; linarith [le_max_right 0 B] : B ≤ M - 1).trans
      (hfloor.le.trans (by exact_mod_cast le_max_right 1 _))
  have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / (ℓ n : ℝ))) Filter.atTop (nhds 1) := by
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hℓ_atTop)
    rw [add_zero] at hadd
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hadd
  have hdiv_atTop : Filter.Tendsto
      (fun n : ℕ ↦ (ℓ n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))) Filter.atTop (nhds 0) := by
    have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    have hss : Filter.Tendsto
        (fun n : ℕ ↦ 1 / Real.sqrt ((g : ℝ) * Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦
        ⟨Nat.ceil ((max 0 B ^ 2 / (g : ℝ)) ^ 2), fun n hn ↦ by
          have h1' : max 0 B ^ 2 / (g : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.le_sqrt_of_sq_le (Nat.ceil_le.mp hn)
          have h2' : max 0 B ^ 2 ≤ (g : ℝ) * Real.sqrt (n : ℝ) := by
            simpa [mul_comm] using (div_le_iff₀ hg0).mp h1'
          exact (le_max_right 0 B).trans (Real.le_sqrt_of_sq_le h2')⟩)
    have hinv_sqrt : Filter.Tendsto
        (fun n : ℕ ↦ 1 / Real.sqrt ((g : ℝ) * (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦
        ⟨Nat.ceil (max 0 B ^ 2 / (g : ℝ)), fun n hn ↦ by
          have h1' : max 0 B ^ 2 ≤ (g : ℝ) * (n : ℝ) := by
            simpa [mul_comm] using (div_le_iff₀ hg0).mp (Nat.ceil_le.mp hn)
          exact (le_max_right 0 B).trans (Real.le_sqrt_of_sq_le h1')⟩)
    have hlim : Filter.Tendsto (fun n : ℕ ↦
        1 / Real.sqrt ((g : ℝ) * (n : ℝ)) +
          1 / Real.sqrt ((g : ℝ) * Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using hinv_sqrt.add hss
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hℓ_le : (ℓ n : ℝ) ≤ 1 + Real.sqrt (Real.sqrt (n : ℝ)) := by
      have hfloor := Nat.floor_le (Real.sqrt_nonneg (Real.sqrt (n : ℝ)))
      rcases le_total 1 ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ with hle | hle
      · rw [show ℓ n = ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ from max_eq_right hle]; linarith
      · rw [show ℓ n = 1 from max_eq_left hle]; simp
    have hsq_id : Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt ((g : ℝ) * (n : ℝ)) =
        1 / Real.sqrt ((g : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [div_eq_div_iff hgn_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne', one_mul,
        ← Real.sqrt_mul (by positivity)]
      congr 1; rw [mul_left_comm, Real.mul_self_sqrt hn0.le]
    exact (div_le_div_of_nonneg_right hℓ_le hgn_pos.le).trans_eq (by rw [add_div, hsq_id])
  refine ⟨u, by have hu := h1.add hdiv_atTop; rwa [add_zero] at hu, fun n hn ↦ ?_⟩
  have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right
    (alphaInt_le_lindstrom (g := g) (n := n) (ℓ := ℓ n) hg (le_max_left 1 _)) hgn_pos.le
  have hfac : Real.sqrt ((g : ℝ) * (n : ℝ) * (1 + 1 / (ℓ n : ℝ))) /
      Real.sqrt ((g : ℝ) * (n : ℝ)) = Real.sqrt (1 + 1 / (ℓ n : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), mul_div_cancel_left₀ _ hgn_pos.ne']
  rwa [add_div, hfac] at hdiv

/-- Asymptotic Lindström upper bound: `\limsup_{n \to \infty} \alpha_g(n) / \sqrt{g n} \le 1`. -/
theorem limsup_alphaInt_div_sqrt_le_one {g : ℕ} (hg : 1 ≤ g) :
    Filter.limsup (fun n : ℕ ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)))
      Filter.atTop ≤ 1 := by
  obtain ⟨u, hu, hbound⟩ := alphaInt_div_sqrt_eventually_le_upper hg
  have hle_ev := (Filter.eventually_ge_atTop 1).mono hbound
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))) :=
    Filter.isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ)) Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ by positivity)
  exact (Filter.limsup_le_limsup hle_ev hcob hu.isBoundedUnder_le).trans_eq hu.limsup_eq

/-- Asymptotic upper bound `\alpha_g(n) \le (1 + \varepsilon(n))\sqrt{g n}` with
`\varepsilon(n) \to 0`. -/
theorem exists_tendsto_zero_alphaInt_upper {g : ℕ} (hg : 1 ≤ g) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, (alphaInt g n : ℝ) ≤ (1 + ε n) * Real.sqrt ((g : ℝ) * (n : ℝ)) := by
  obtain ⟨u, hu, hbound⟩ := alphaInt_div_sqrt_eventually_le_upper hg
  let f : ℕ → ℝ := fun n ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))
  let ε : ℕ → ℝ := fun n ↦ max 0 (f n - 1)
  refine ⟨ε, ?_, fun n ↦ ?_⟩
  · have hlim_hi : Filter.Tendsto (fun n ↦ max 0 (u n - 1)) Filter.atTop (nhds 0) := by
      have hsub := hu.sub_const 1; rw [sub_self] at hsub
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ le_max_left 0 _) ?_ hlim_hi
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact max_le (le_max_left 0 _) (le_trans (sub_le_sub_right (hbound n hn) 1) (le_max_right 0 _))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsqrt_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hf : (alphaInt g n : ℝ) = f n * Real.sqrt ((g : ℝ) * (n : ℝ)) := by
        dsimp [f]; rw [div_mul_cancel₀ _ hsqrt_pos.ne']
      rw [hf]; gcongr; dsimp [ε]; linarith [le_max_right (0 : ℝ) (f n - 1)]

end LindstromUpperBound

section PrimesAndLowerBound

open scoped NumberField

/-- Existence of a prime `q ≡ 1 [MOD g]` in `[\sqrt{(1 - \varepsilon) g n + 1}, \sqrt{g n + 1}]`
for all sufficiently large `n`. -/
theorem exists_prime_modEq_one_mem_Icc_sqrt {g : ℕ} (hg : 1 ≤ g) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD g] ∧
        Real.sqrt ((1 - ε) * (g : ℝ) * (n : ℝ) + 1) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt ((g : ℝ) * (n : ℝ) + 1) := by
  have : NeZero g := ⟨by omega⟩
  let S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | Ideal.absNorm v.asIdeal % g = 1 % g}
  have hpi : Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.primeCount ℚ S x / (x / Real.log x))
      Filter.atTop (nhds ((Nat.totient g : ℝ)⁻¹)) :=
    NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp
      (NumberField.Set.hasNaturalDensity_iff_isLittleO_logIntegral.mpr
        (NumberField.Chebotarev.primeCount_primesCongruent_sub_mul_logIntegral_isLittleO
          g 1 (by simp)))
  let b : ℕ → ℝ := fun n ↦ Real.sqrt ((g : ℝ) * (n : ℝ) + 1)
  let a : ℕ → ℝ := fun n ↦ Real.sqrt ((1 - ε) * (g : ℝ) * (n : ℝ) + 1)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have tendsto_sqrt_lin : ∀ {c : ℝ}, 0 < c →
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * (n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    fun {c} hc ↦ Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max 0 B ^ 2 / c), fun n hn ↦ by
      have := (div_le_iff₀ hc).mp (Nat.ceil_le.mp hn)
      exact (le_max_right 0 B).trans (Real.le_sqrt_of_sq_le (by linarith))⟩
  have hb_atTop := tendsto_sqrt_lin hg_pos
  have ha_atTop := tendsto_sqrt_lin (by nlinarith : (0 : ℝ) < (1 - ε) * (g : ℝ))
  have hratio : Filter.Tendsto (fun n : ℕ ↦ a n / b n) Filter.atTop (nhds (Real.sqrt (1 - ε))) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinner : Filter.Tendsto
        (fun n : ℕ ↦ ((1 - ε) * (g : ℝ) + (n : ℝ)⁻¹) / ((g : ℝ) + (n : ℝ)⁻¹))
        Filter.atTop (nhds (1 - ε)) := by
      have hnum : Filter.Tendsto (fun n : ℕ ↦ (1 - ε) * (g : ℝ) + (n : ℝ)⁻¹)
          Filter.atTop (nhds ((1 - ε) * (g : ℝ))) := by
        simpa using (tendsto_const_nhds (x := (1 - ε) * (g : ℝ))).add hinv
      have hden : Filter.Tendsto (fun n : ℕ ↦ (g : ℝ) + (n : ℝ)⁻¹)
          Filter.atTop (nhds (g : ℝ)) := by simpa using (tendsto_const_nhds (x := (g : ℝ))).add hinv
      have hdiv := hnum.div hden hg_pos.ne'
      rwa [mul_div_cancel_right₀ _ hg_pos.ne'] at hdiv
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [Function.comp_def, a, b]
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  have hlog_ratio : Filter.Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log (b n))
      Filter.atTop (nhds 1) := by
    have hsqrt_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
    have hprod : Filter.Tendsto (fun n : ℕ ↦ 1 + Real.log (a n / b n) / Real.log (b n))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (((Real.continuousAt_log hsqrt_pos.ne').tendsto.comp hratio).div_atTop
          (Real.tendsto_log_atTop.comp hb_atTop))
    refine hprod.congr' ?_
    filter_upwards [ha_atTop.eventually_gt_atTop 1, hb_atTop.eventually_gt_atTop 1] with n ha1 hb1
    have hlog_b_ne : Real.log (b n) ≠ 0 := (Real.log_pos hb1).ne'
    have hlog_eq : Real.log (a n) = Real.log (b n) + Real.log (a n / b n) := by
      rw [Real.log_div (by linarith) (by linarith)]; ring
    rw [hlog_eq, add_div, div_self hlog_b_ne]
  have hpi_a : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.primeCount ℚ S (a n) / (b n / Real.log (b n)))
      Filter.atTop (nhds ((Nat.totient g : ℝ)⁻¹ * Real.sqrt (1 - ε))) := by
    have hpi_a_comp : Filter.Tendsto
        (fun n : ℕ ↦ TauCeti.primeCount ℚ S (a n) / (a n / Real.log (a n)))
        Filter.atTop (nhds ((Nat.totient g : ℝ)⁻¹)) := hpi.comp ha_atTop
    have hmul := hpi_a_comp.mul (hratio.div hlog_ratio one_ne_zero)
    rw [div_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [ha_atTop.eventually_gt_atTop 1, hb_atTop.eventually_gt_atTop 1] with n ha1 hb1
    have hlog_a_ne : Real.log (a n) ≠ 0 := (Real.log_pos ha1).ne'
    have hlog_b_ne : Real.log (b n) ≠ 0 := (Real.log_pos hb1).ne'
    have ha_ne : a n ≠ 0 := (by linarith : 0 < a n).ne'
    have hb_ne : b n ≠ 0 := (by linarith : 0 < b n).ne'
    dsimp only [Pi.mul_apply, Pi.div_apply]; field_simp
  have hdiff_lim : Filter.Tendsto
      (fun n : ℕ ↦ (TauCeti.primeCount ℚ S (b n) - TauCeti.primeCount ℚ S (a n)) /
        (b n / Real.log (b n)))
      Filter.atTop (nhds ((Nat.totient g : ℝ)⁻¹ * (1 - Real.sqrt (1 - ε)))) := by
    have hpi_b_comp : Filter.Tendsto
        (fun n : ℕ ↦ TauCeti.primeCount ℚ S (b n) / (b n / Real.log (b n)))
        Filter.atTop (nhds ((Nat.totient g : ℝ)⁻¹)) := hpi.comp hb_atTop
    have hsub := hpi_b_comp.sub hpi_a
    rw [show (Nat.totient g : ℝ)⁻¹ - (Nat.totient g : ℝ)⁻¹ * Real.sqrt (1 - ε) =
      (Nat.totient g : ℝ)⁻¹ * (1 - Real.sqrt (1 - ε)) by ring] at hsub
    exact hsub.congr' (Filter.Eventually.of_forall fun n ↦ by dsimp only [Pi.sub_apply]; ring)
  have hlim_pos : 0 < (Nat.totient g : ℝ)⁻¹ * (1 - Real.sqrt (1 - ε)) :=
    mul_pos (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hg))
      (sub_pos.mpr (by rw [Real.sqrt_lt' one_pos]; linarith))
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.primeCount ℚ S (a n) < TauCeti.primeCount ℚ S (b n) := by
    filter_upwards [hdiff_lim.eventually (lt_mem_nhds hlim_pos),
      hb_atTop.eventually_gt_atTop 1] with n hpos hb1
    have hscale_pos : 0 < b n / Real.log (b n) := div_pos (by linarith) (Real.log_pos hb1)
    by_contra hle
    have : (TauCeti.primeCount ℚ S (b n) - TauCeti.primeCount ℚ S (a n)) /
        (b n / Real.log (b n)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hscale_pos.le
    linarith
  rw [Filter.eventually_atTop] at hev_lt
  rcases hev_lt with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [TauCeti.primeCount_eq_card, TauCeti.primeCount_eq_card, Nat.cast_lt] at hlt
  have hsub : (TauCeti.primesLE ℚ (a n)).filter (· ∈ S) ⊆
      (TauCeti.primesLE ℚ (b n)).filter (· ∈ S) := by
    have hgn : (0 : ℝ) ≤ (g : ℝ) * (n : ℝ) := by positivity
    exact Finset.filter_subset_filter _ (TauCeti.normLE_mono _ (Real.sqrt_le_sqrt (by nlinarith)))
  obtain ⟨v, hv_b, hv_a⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hlt; omega⟩)
  rw [Finset.mem_filter] at hv_b hv_a
  have hle_b : (Ideal.absNorm v.asIdeal : ℝ) ≤ b n :=
    (TauCeti.mem_normLE (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦
      Ideal.absNorm w.asIdeal)).mp hv_b.1
  have hgt_a : a n < (Ideal.absNorm v.asIdeal : ℝ) := by
    by_contra hle_a
    exact hv_a ⟨(TauCeti.mem_normLE (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦
      Ideal.absNorm w.asIdeal)).mpr (not_lt.mp hle_a), hv_b.2⟩
  refine ⟨Ideal.absNorm v.asIdeal, ?_, hv_b.2, hgt_a.le, hle_b⟩
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator v

private noncomputable def goodModPrimes (g n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (g * n + 1)).filter fun q ↦ q.Prime ∧ q ≡ 1 [MOD g] ∧ (q ^ 2 - 1) / g ≤ n

private noncomputable def bcLowerSeq (g n : ℕ) : Finset ℤ :=
  if h : (goodModPrimes g n).Nonempty then boseChowlaIntSet ((goodModPrimes g n).max' h) g
  else if 1 ≤ n then {1} else ∅

/-- Explicit bounded-difference set sequence `A n ⊆ {1, ..., n}` of cardinality
`(1 - o(1))\sqrt{g n}`. -/
theorem exists_isBoundedDiffSet_seq_asymptotic {g : ℕ} (hg : 1 ≤ g) :
    ∃ (A : ℕ → Finset ℤ) (ε : ℕ → ℝ),
      (∀ n : ℕ, IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) (A n)) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n → (#(A n) : ℝ) = (1 - ε n) * Real.sqrt ((g : ℝ) * (n : ℝ)) := by
  let A : ℕ → Finset ℤ := bcLowerSeq g
  let ε : ℕ → ℝ := fun n ↦ 1 - (#(A n) : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))
  refine ⟨A, ε, fun n ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp [A, bcLowerSeq]
    split_ifs with hne hn1
    · have hq_mem := (goodModPrimes g n).max'_mem hne
      simp only [goodModPrimes, Finset.mem_filter, Finset.mem_Icc] at hq_mem
      exact isBoundedDiffSet_boseChowlaIntSet hg hq_mem.2.1.isPrimePow hq_mem.2.2.1
        hq_mem.2.2.2
    · rw [isBoundedDiffSet_iff]
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_singleton] at hy; subst hy
        exact ⟨le_rfl, by exact_mod_cast hn1⟩
      · have h0 : diffRep ({1} : Finset ℤ) x = 0 := by
          rw [diffRep_eq_zero_iff]; intro a ha b hb
          rw [Finset.mem_singleton] at ha hb; subst ha hb; simpa using hx.symm
        rw [h0]; exact Nat.zero_le g
    · exact isBoundedDiffSet_empty g (Set.Icc (1 : ℤ) n)
  · have hlim_ratio : Filter.Tendsto
        (fun n : ℕ ↦ (#(A n) : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))) Filter.atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      let δ₀ : ℝ := min (1 / 2) (δ / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ)
      have hδ₀_lt : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      obtain ⟨N₁, hN₁⟩ := exists_prime_modEq_one_mem_Icc_sqrt hg hδ₀_pos hδ₀_lt
      have hsqrt_lo : 1 - δ < Real.sqrt (1 - δ₀) := by
        have : 1 - δ₀ ≥ 1 - δ / 2 := by dsimp [δ₀]; linarith [min_le_right (1 / 2) (δ / 2)]
        rcases le_or_gt (1 - δ) 0 with h0 | hpos
        · exact lt_of_le_of_lt h0 (Real.sqrt_pos.mpr (by linarith))
        · rw [Real.lt_sqrt hpos.le]; nlinarith
      let N₂ : ℕ := Nat.ceil (1 / ((g : ℝ) * (δ * (2 + δ)))) + 1
      refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      obtain ⟨q, hq_prime, hq_mod, hq_lo, hq_hi⟩ := hN₁ n hnN₁
      have hq_sq_le : q ^ 2 ≤ g * n + 1 := by
        have hreal : (q : ℝ) ^ 2 ≤ (g : ℝ) * (n : ℝ) + 1 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_hi 2
          rwa [Real.sq_sqrt (by positivity)] at this
        exact_mod_cast hreal
      have hq_div_le : (q ^ 2 - 1) / g ≤ n := by
        have h1 := Nat.mul_div_cancel' (dvd_sq_sub_one_of_modEq hq_prime.isPrimePow hq_mod)
        have hq2 : 1 ≤ q ^ 2 := by have := hq_prime.two_le; nlinarith
        exact Nat.le_of_mul_le_mul_left (by omega : g * ((q ^ 2 - 1) / g) ≤ g * n) hg
      have hq_mem : q ∈ goodModPrimes g n := by
        have : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
        simp only [goodModPrimes, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq_prime.two_le, by omega⟩, hq_prime, hq_mod, hq_div_le⟩
      have hne : (goodModPrimes g n).Nonempty := ⟨q, hq_mem⟩
      let q_max := (goodModPrimes g n).max' hne
      have hqmax_mem := (goodModPrimes g n).max'_mem hne
      simp only [goodModPrimes, Finset.mem_filter, Finset.mem_Icc] at hqmax_mem
      have hA_card : #(A n) = q_max := by
        dsimp [A, bcLowerSeq]; split_ifs
        exact card_boseChowlaIntSet hg hqmax_mem.2.1.isPrimePow hqmax_mem.2.2.1
      have hqmax_sq : q_max ^ 2 ≤ g * n + 1 := by
        have h1 : g * ((q_max ^ 2 - 1) / g) = q_max ^ 2 - 1 := Nat.mul_div_cancel'
          (dvd_sq_sub_one_of_modEq hqmax_mem.2.1.isPrimePow hqmax_mem.2.2.1)
        have hq_two : 2 ≤ q_max := hqmax_mem.2.1.two_le
        have hq2 : 1 ≤ q_max ^ 2 := by nlinarith
        have : g * ((q_max ^ 2 - 1) / g) ≤ g * n := Nat.mul_le_mul_left g hqmax_mem.2.2.2
        omega
      have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hlo_ratio : 1 - δ < (#(A n) : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)) := by
        have h1 : Real.sqrt (1 - δ₀) * Real.sqrt ((g : ℝ) * (n : ℝ)) ≤ (q : ℝ) := by
          rw [← Real.sqrt_mul (by linarith)]; exact (Real.sqrt_le_sqrt (by linarith)).trans hq_lo
        have h2 : Real.sqrt (1 - δ₀) ≤ (#(A n) : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)) := by
          rw [le_div_iff₀ hgn_pos, hA_card]
          exact h1.trans (by exact_mod_cast (goodModPrimes g n).le_max' q hq_mem)
        exact lt_of_lt_of_le hsqrt_lo h2
      have hhi_ratio : (#(A n) : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)) < 1 + δ := by
        have h1 : (q_max : ℝ) ≤ Real.sqrt ((g : ℝ) * (n : ℝ) + 1) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast hqmax_sq)
        have h2 : Real.sqrt ((g : ℝ) * (n : ℝ) + 1) < (1 + δ) * Real.sqrt ((g : ℝ) * (n : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + δ), ← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_lt_sqrt (by positivity)
          have hltN : Nat.ceil (1 / ((g : ℝ) * (δ * (2 + δ)))) < n := by
            dsimp [N₂] at hnN₂; omega
          have hn_gt : 1 / ((g : ℝ) * (δ * (2 + δ))) < (n : ℝ) :=
            (Nat.ceil_le.mp le_rfl).trans_lt (by exact_mod_cast hltN)
          have := (div_lt_iff₀ (by positivity : 0 < (g : ℝ) * (δ * (2 + δ)))).mp hn_gt
          linarith
        rw [div_lt_iff₀ hgn_pos, hA_card]; exact lt_of_le_of_lt h1 h2
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_ratio
    rw [sub_self] at hsub; exact hsub
  · have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    dsimp [ε]; rw [sub_sub_cancel, div_mul_cancel₀ _ hgn_pos.ne']

/-- Asymptotic Bose–Chowla lower bound: `1 ≤ \liminf_{n \to \infty} \alpha_g(n) / \sqrt{g n}`. -/
theorem one_le_liminf_alphaInt_div_sqrt {g : ℕ} (hg : 1 ≤ g) :
    1 ≤ Filter.liminf (fun n : ℕ ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)))
      Filter.atTop := by
  obtain ⟨A, ε, hA, hε, hcard⟩ := exists_isBoundedDiffSet_seq_asymptotic hg
  let f : ℕ → ℝ := fun n ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ))
  have hlo : ∀ᶠ n : ℕ in Filter.atTop, 1 - ε n ≤ f n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hle : (#(A n) : ℝ) ≤ (alphaInt g n : ℝ) := by exact_mod_cast card_le_alphaInt (hA n)
    rw [← div_le_div_iff_of_pos_right hgn_pos, hcard n hn,
      mul_div_cancel_right₀ _ hgn_pos.ne'] at hle
    exact hle
  have hlim_lo : Filter.Tendsto (fun n ↦ 1 - ε n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
  obtain ⟨u, hu, hbound⟩ := alphaInt_div_sqrt_eventually_le_upper hg
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f := by
    obtain ⟨B, hB⟩ := hu.isBoundedUnder_le
    refine Filter.isCoboundedUnder_ge_of_eventually_le (x := B) Filter.atTop ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hB] with n hn huB
    exact (hbound n hn).trans huB
  exact hlim_lo.liminf_eq ▸ Filter.liminf_le_liminf hlo hlim_lo.isBoundedUnder_ge hcob

end PrimesAndLowerBound

section MainTheoremAndChecks

/-- Convergence of `\alpha_g(n) / \sqrt{g n}` to `1` as `n \to \infty` for every `1 ≤ g`. -/
theorem tendsto_alphaInt_div_sqrt {g : ℕ} (hg : 1 ≤ g) :
    Filter.Tendsto (fun n : ℕ ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)))
      Filter.atTop (nhds 1) := by
  obtain ⟨ε₁, hε₁, hup⟩ := exists_tendsto_zero_alphaInt_upper hg
  obtain ⟨A, ε₂, hA, hε₂, hcard⟩ := exists_isBoundedDiffSet_seq_asymptotic hg
  have hlim_lo : Filter.Tendsto (fun n ↦ 1 - ε₂ n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε₂
  have hlim_hi : Filter.Tendsto (fun n ↦ 1 + ε₁ n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hle : (#(A n) : ℝ) ≤ (alphaInt g n : ℝ) := by exact_mod_cast card_le_alphaInt (hA n)
    rw [hcard n hn] at hle
    exact (div_le_div_iff_of_pos_right hgn_pos).mpr hle |>.trans_eq'
      (mul_div_cancel_right₀ _ hgn_pos.ne')
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hgn_pos : 0 < Real.sqrt ((g : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    exact (div_le_iff₀ hgn_pos).mpr (hup n)

/-- Explicit `o_g(1)` formulation: there exists `\delta : \mathbb{N} \to \mathbb{N} \to \mathbb{R}`
such that `\alpha_g(n) / \sqrt{g n} = 1 + \delta(g, n)` for all `1 \le g, 1 \le n`, and
`\delta(g, n) \to 0` as `n \to \infty` for every `1 \le g`. -/
theorem exists_delta_alphaInt_asymptotic :
    ∃ δ : ℕ → ℕ → ℝ,
      (∀ g n : ℕ, 1 ≤ g → 1 ≤ n →
        (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)) = 1 + δ g n) ∧
      (∀ g : ℕ, 1 ≤ g → Filter.Tendsto (δ g) Filter.atTop (nhds 0)) := by
  refine ⟨fun g n ↦ (alphaInt g n : ℝ) / Real.sqrt ((g : ℝ) * (n : ℝ)) - 1,
    fun _ _ _ _ ↦ by ring, fun g hg ↦ ?_⟩
  simpa using (tendsto_alphaInt_div_sqrt hg).sub_const 1

/-- Intended-domain non-vacuity witness: `{1, 2, 3}` is a `2`-bounded-difference subset of
`{1, 2, 3}`. -/
theorem isBoundedDiffSet_two_Icc_one_three :
    IsBoundedDiffSet 2 (Set.Icc (1 : ℤ) 3) ({1, 2, 3} : Finset ℤ) := by
  change IsBoundedDiffSet 2 (Set.Icc (1 : ℤ) (3 : ℕ)) ({1, 2, 3} : Finset ℤ)
  rw [isBoundedDiffSet_Icc_iff]
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  · rw [Set.mem_Icc] at hx; rcases hx with ⟨hx1, hx3⟩
    interval_cases x <;> rw [diffRep_eq_card_filter] <;> decide

/-- Exact value check on a non-degenerate finite instance: `alphaInt 2 3 = 3`. -/
theorem alphaInt_two_three_eq : alphaInt 2 3 = 3 :=
  le_antisymm (alphaInt_le_self 2 3)
    (by simpa using card_le_alphaInt isBoundedDiffSet_two_Icc_one_three)

/-- Exact value check on a non-degenerate Sidon instance: `alphaInt 1 3 = 2`. -/
theorem alphaInt_one_three_eq : alphaInt 1 3 = 2 := by
  have h12 : IsBoundedDiffSet 1 (Set.Icc (1 : ℤ) 3) ({1, 2} : Finset ℤ) := by
    change IsBoundedDiffSet 1 (Set.Icc (1 : ℤ) (3 : ℕ)) ({1, 2} : Finset ℤ)
    rw [isBoundedDiffSet_Icc_iff]
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact ⟨by omega, by omega⟩
    · rw [Set.mem_Icc] at hx; rcases hx with ⟨hx1, hx3⟩
      interval_cases x <;> rw [diffRep_eq_card_filter] <;> decide
  have hlo : 2 ≤ alphaInt 1 3 := by simpa using card_le_alphaInt h12
  have hhi : alphaInt 1 3 ≤ 2 := by
    obtain ⟨A, hA, hcard⟩ := exists_isBoundedDiffSet_card_eq_alphaInt 1 3
    rw [← hcard]; by_contra hlt; have hge3 : 3 ≤ #A := by omega
    have hsub : A ⊆ Finset.Icc (1 : ℤ) 3 := fun a ha ↦ Finset.mem_Icc.mpr (hA.1 ha)
    have hA_eq : A = Finset.Icc (1 : ℤ) 3 := Finset.eq_of_subset_of_card_le hsub
      (by rw [show #(Finset.Icc (1 : ℤ) 3) = 3 by decide]; exact hge3)
    have hrep1 : diffRep A 1 ≤ 1 := hA.2 1 one_ne_zero
    have hrep_val : diffRep (Finset.Icc (1 : ℤ) 3) 1 = 2 := by
      rw [diffRep_eq_card_filter]; decide
    rw [hA_eq, hrep_val] at hrep1; omega
  exact le_antisymm hhi hlo

end MainTheoremAndChecks

end Papers.arxiv_2501_11736
