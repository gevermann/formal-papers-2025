module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sriram, A. David Christopher,
   "Congruences Relating Regular Partition Functions, a Genearalised Tau Function and Partition
   Function Weighted Composition Sums", arXiv:2509.26559, https://arxiv.org/abs/2509.26559.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26559.Defs

import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Congruences for Ramanujan's Tau Function and $9$-Regular Partitions

This module formalizes the congruences for Ramanujan's tau function $\tau(n)$ modulo
$3, 5, 7, 11, 13, 17, 19, 23$, and $25$, together with the recursive congruence properties of the
$9$-regular partition function $R_9(n)$ modulo $3$, from S. Sriram and A. David Christopher,
*Congruences Relating Regular Partition Functions, a Genearalised Tau Function and Partition
Function Weighted Composition Sums* (`arXiv:2509.26559`), proved unconditionally in Lean with
standard axioms:

1. **Classical divisor-sum and $2$-adic congruences for $\tau(n)$**:
   Ramanujan's congruence $\tau(n) \equiv n\,\sigma_1(n) \pmod{3}$, Ewell's congruence
   $\tau(4n) \equiv \tau(n) \pmod{3}$, and Wilton's congruence
   $\tau(n) \equiv n\,\sigma_1(n) \pmod{5}$, all proved unconditionally in Lean with standard
   axioms from Jacobi's cube identity, logarithmic derivatives of formal power series, and
   Ramanujan's differential equation $D E_2 = (E_2^2 - E_4)/12$.
2. **Congruences for $\tau(n + 1)$ modulo $3, 5, 7, 11, 13, 17, 19, 23, 25$**:
   reductions of $\prod_{m=1}^{\infty} (1 - X^m)^{24}$ in $(\mathbb{Z}/m\mathbb{Z})\llbracket X
   \rrbracket$ expressing $\tau(n + 1)$ in terms of $R_9(n/3)$ modulo $3$, $R_{25}(n)$ modulo $5$,
   convolutions over triangular and generalized pentagonal numbers modulo $7, 11, 23$, convolutions
   with $\tau_{11}, \tau_7, \tau_5$ modulo $13, 17, 19$, and a joint convolution of $R_5$ with
   triangular and generalized pentagonal numbers modulo $25$, together with the corollaries
   $\tau(3n) \equiv 0 \pmod{3}$, $R_9(n) \equiv \sigma_1(3n + 1) \pmod{3}$, and
   $R_{25}(n) \equiv (n + 1)\,\sigma_1(n + 1) \pmod{5}$.
3. **Recursive modulo-$3$ congruences for $R_9(n)$**:
   $R_9(4n + 1) \equiv R_9(n) \pmod{3}$, the closed-form geometric-progression congruence
   $R_9((r - 1) 4^{s-1} + (4^s - 1)/3) \equiv R_9(r) \pmod{3}$ for $r, s \ge 1$, and its
   specializations at $r = 1, 2, 3$.

## Main declarations

- `Papers.«arxiv-2509.26559».ramanujanTau_modEq_mul_sigma_three`,
  `Papers.«arxiv-2509.26559».ramanujanTau_four_mul_modEq_three`,
  `Papers.«arxiv-2509.26559».ramanujanTau_modEq_mul_sigma_five`:
  Ramanujan's modulo-$3$ congruence, Ewell's modulo-$3$ congruence, and Wilton's modulo-$5$
  congruence for $\tau(n)$.
- `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_three`,
  `Papers.«arxiv-2509.26559».ramanujanTau_three_mul_modEq_zero`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_nine_modEq_sigma`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_five`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_twentyFive_modEq_sigma`:
  modulo-$3$ and modulo-$5$ partition congruences for $\tau(n + 1)$, $R_9(n)$, and $R_{25}(n)$.
- `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_seven`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_eleven`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_twentyThree`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_twentyFive`:
  triangular, pentagonal, and $5$-regular partition congruences for $\tau(n + 1)$ modulo
  $7, 11, 23$, and $25$.
- `Papers.«arxiv-2509.26559».not_ramanujanTau_succ_modEq_thirteen_unshifted`,
  `Papers.«arxiv-2509.26559».not_ramanujanTau_succ_modEq_seventeen_unshifted`,
  `Papers.«arxiv-2509.26559».not_ramanujanTau_succ_modEq_nineteen_unshifted`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_thirteen`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_thirteen_shifted_sum`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_seventeen`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_seventeen_shifted_sum`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_nineteen`,
  `Papers.«arxiv-2509.26559».ramanujanTau_succ_modEq_nineteen_shifted_sum`:
  counterexamples at $n = 1$ to the unshifted $\tau_k(s)$ formulas modulo $13, 17, 19$ and the
  corresponding repaired congruences in both $\tau_k(s + 1)$ and $(n + 1)$-sum forms.
- `Papers.«arxiv-2509.26559».regularPartitionCount_nine_four_mul_add_one`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_nine_geom_recurrence`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_nine_geom_one`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_nine_geom_two`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_nine_geom_three`:
  recursive and closed-form congruences for $R_9(n)$ modulo $3$.

## Source correspondence

Source file: `manuscript-new.tex`:

- Subsection 3.2, Theorem 3.12 (`\label{taumodulo3}`, lines 424–460) and Corollaries 3.13–3.14
  (lines 461–497): `ramanujanTau_modEq_mul_sigma_three`, `ramanujanTau_succ_modEq_three`,
  `ramanujanTau_three_mul_modEq_zero`, `regularPartitionCount_nine_modEq_sigma`.
- Subsection 3.2, Theorem 3.15 (`\label{taumodulo5}`, lines 498–523) and Corollary 3.16
  (lines 524–540): `ramanujanTau_modEq_mul_sigma_five`, `ramanujanTau_succ_modEq_five`,
  `regularPartitionCount_twentyFive_modEq_sigma`.
- Subsection 3.2, Theorem 3.17 (`\label{taumodulo7}`, lines 541–583):
  `ramanujanTau_succ_modEq_seven`.
- Subsection 3.2, Theorem 3.18 (modulo $11$, lines 584–610):
  `ramanujanTau_succ_modEq_eleven`.
- Subsection 3.2, Theorems 3.19, 3.20, and 3.21 (modulo $13$, $17$, and $19$, lines 611–689):
  `not_ramanujanTau_succ_modEq_thirteen_unshifted`, `ramanujanTau_succ_modEq_thirteen`,
  `ramanujanTau_succ_modEq_thirteen_shifted_sum`,
  `not_ramanujanTau_succ_modEq_seventeen_unshifted`, `ramanujanTau_succ_modEq_seventeen`,
  `ramanujanTau_succ_modEq_seventeen_shifted_sum`,
  `not_ramanujanTau_succ_modEq_nineteen_unshifted`, `ramanujanTau_succ_modEq_nineteen`,
  `ramanujanTau_succ_modEq_nineteen_shifted_sum`.
- Subsection 3.2, Theorem 3.22 (modulo $23$, lines 700–729):
  `ramanujanTau_succ_modEq_twentyThree`.
- Subsection 3.2, Theorem 3.23 (modulo $25$, lines 730–764):
  `ramanujanTau_succ_modEq_twentyFive`.
- Subsection 3.4, Theorem 3.30 (`\label{nine-regular}`, lines 908–930) and Corollary 3.31
  (Eq. `\eqref{r9}`, lines 931–956):
  `ramanujanTau_four_mul_modEq_three`, `regularPartitionCount_nine_four_mul_add_one`,
  `regularPartitionCount_nine_geom_recurrence`, `regularPartitionCount_nine_one`,
  `regularPartitionCount_nine_two`, `regularPartitionCount_nine_three`,
  `regularPartitionCount_nine_geom_one`, `regularPartitionCount_nine_geom_two`,
  `regularPartitionCount_nine_geom_three`.
-/

public section

open scoped ArithmeticFunction.sigma Finset PowerSeries

namespace Papers.arxiv_2509_26559

/-! ### 1. Power-Series Mapping, Coefficient Extraction, and Convolution Helpers -/

private lemma eq_zero_zmod_ps {m : ℕ} (a : ℕ) [a.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = 0) : (OfNat.ofNat a : (ZMod m)⟦X⟧) = 0 := by
  rw [← map_ofNat (PowerSeries.C (R := ZMod m)) a, h, map_zero]

private lemma eq_one_zmod_ps {m : ℕ} (a : ℕ) [a.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = 1) : (OfNat.ofNat a : (ZMod m)⟦X⟧) = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := ZMod m)) a, h, map_one]

private lemma eq_two_zmod_ps {m : ℕ} (a : ℕ) [a.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = 2) : (OfNat.ofNat a : (ZMod m)⟦X⟧) = 2 := by
  rw [← map_ofNat (PowerSeries.C (R := ZMod m)) a, h, map_ofNat]

private lemma coeff_X_mul_derivative {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    (PowerSeries.X * PowerSeries.derivative f).coeff n = (n : R) * f.coeff n := by
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]; push_cast; ring

private lemma derivative_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R⟦X⟧) : PowerSeries.derivative (f.map φ) = (PowerSeries.derivative f).map φ := by
  ext n; simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma map_jacobiCubeSeries_intCast (R : Type*) [CommRing R] :
    (PowerSeries.jacobiCubeSeries ℤ).map (Int.castRingHom R) = PowerSeries.jacobiCubeSeries R := by
  rw [← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries,
    ← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries, map_pow,
      PowerSeries.map_pentagonalSeries]

private lemma map_divisorSumSeries_intCast (R : Type*) [CommRing R] (k : ℕ) :
    (TauCeti.divisorSumSeries (R := ℤ) k).map (Int.castRingHom R) =
      TauCeti.divisorSumSeries (R := R) k := by
  ext n; simp [PowerSeries.coeff_map, TauCeti.coeff_divisorSumSeries]

private lemma ramanujanTau_succ_zmod_eq (m n : ℕ) :
    (ModularForm.ramanujanTau (n + 1) : ZMod m) =
      ((PowerSeries.pentagonalSeries (ZMod m)) ^ 24).coeff n := by
  have hZ : ModularForm.ramanujanTau (n + 1) = ((PowerSeries.pentagonalSeries ℤ) ^ 24).coeff n := by
    rw [← tauGen_twentyFour, tauGen_succ, show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl,
      tauGenUnitSeries_natCast]
  change (Int.castRingHom (ZMod m)) (ModularForm.ramanujanTau (n + 1)) = _
  rw [hZ, ← PowerSeries.coeff_map, map_pow, PowerSeries.map_pentagonalSeries]

private lemma two_mul_intCast_triangular (m : ℕ) :
    (2 : ℤ) * (triangular m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  rw [triangular_def]
  exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma coeff_jacobiCubeSeries_triangular (k : ℕ) :
    (PowerSeries.jacobiCubeSeries ℤ).coeff (triangular k) = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) := by
  rw [triangular_def, PowerSeries.coeff_jacobiCubeSeries_tri]

private lemma coeff_jacobiCubeSeries_eq_zero_of_ne_triangular {n : ℕ}
    (h : ∀ k : ℕ, triangular k ≠ n) : (PowerSeries.jacobiCubeSeries ℤ).coeff n = 0 :=
  PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ h k (triangular_def k ▸ hk)

private lemma exists_triangular_of_coeff_jacobiCubeSeries_ne_zero {n : ℕ}
    (h : (PowerSeries.jacobiCubeSeries ℤ).coeff n ≠ 0) : ∃ k : ℕ, triangular k = n := by
  by_contra! hno; exact h (coeff_jacobiCubeSeries_eq_zero_of_ne_triangular hno)

private lemma exists_pentagonal_of_coeff_pentagonalSeries_ne_zero {n : ℕ}
    (h : (PowerSeries.pentagonalSeries ℤ).coeff n ≠ 0) : ∃ r : ℤ, pentagonal r = n := by
  by_contra hno; exact h (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hno)

private lemma coeff_expand_jacobiCubeSeries_mul {c : ℕ} (hc : c ≠ 0) (k : ℕ) :
    (PowerSeries.expand c hc (PowerSeries.jacobiCubeSeries ℤ)).coeff (c * triangular k) =
      (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) := by
  rw [PowerSeries.coeff_expand_mul, coeff_jacobiCubeSeries_triangular]

private lemma exists_mul_triangular_of_coeff_expand_ne_zero {c n : ℕ} (hc : c ≠ 0)
    (h : (PowerSeries.expand c hc (PowerSeries.jacobiCubeSeries ℤ)).coeff n ≠ 0) :
    ∃ k : ℕ, c * triangular k = n := by
  rw [PowerSeries.coeff_expand] at h
  split_ifs at h with hdvd
  · obtain ⟨k, hk⟩ := exists_triangular_of_coeff_jacobiCubeSeries_ne_zero h
    exact ⟨k, by rw [hk, Nat.mul_div_cancel' hdvd]⟩
  · exact absurd rfl h

private lemma coeff_expand_pentagonalSeries_mul {c : ℕ} (hc : c ≠ 0) (r : ℤ) :
    (PowerSeries.expand c hc (PowerSeries.pentagonalSeries ℤ)).coeff (c * pentagonal r) =
      Int.negOnePow r := by
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]

private lemma exists_mul_pentagonal_of_coeff_expand_ne_zero {c n : ℕ} (hc : c ≠ 0)
    (h : (PowerSeries.expand c hc (PowerSeries.pentagonalSeries ℤ)).coeff n ≠ 0) :
    ∃ r : ℤ, c * pentagonal r = n := by
  rw [PowerSeries.coeff_expand] at h
  split_ifs at h with hdvd
  · obtain ⟨r, hr⟩ := exists_pentagonal_of_coeff_pentagonalSeries_ne_zero h
    exact ⟨r, by rw [hr, Nat.mul_div_cancel' hdvd]⟩
  · exact absurd rfl h

private lemma sum_eq_of_embed {α β : Type*}
    (S : Finset α) (T : Finset β) (ι : α → β) (g : β → ℤ) (f : α → ℤ)
    (hsub : ∀ x ∈ S, ι x ∈ T)
    (hzero : ∀ y ∈ T, (∀ x ∈ S, ι x ≠ y) → g y = 0)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ι x₁ = ι x₂ → x₁ = x₂)
    (hval : ∀ x ∈ S, g (ι x) = f x) :
    ∑ y ∈ T, g y = ∑ x ∈ S, f x := by
  classical
  have hsub' : S.image ι ⊆ T := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hsub x hx
  have hzero' : ∀ y ∈ T, y ∉ S.image ι → g y = 0 := fun y hy hnot ↦
    hzero y hy fun x hx heq ↦ hnot (Finset.mem_image.mpr ⟨x, hx, heq⟩)
  rw [← Finset.sum_subset hsub' hzero', Finset.sum_image hinj]
  exact Finset.sum_congr rfl hval

private lemma coeff_mul_eq_sum_filter_Iic {R : Type*} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    (f * g).coeff n =
      ∑ uv ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun uv ↦ uv.1 + uv.2 = n),
        f.coeff uv.1 * g.coeff uv.2 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨u, v⟩; simp; omega

private lemma coeff_mul_three_eq_sum_filter_Iic {R : Type*} [Semiring R] (f g h : R⟦X⟧) (n : ℕ) :
    ((f * g) * h).coeff n =
      ∑ u ∈ ((Finset.Iic n ×ˢ Finset.Iic n) ×ˢ Finset.Iic n).filter
          (fun u ↦ u.1.1 + u.1.2 + u.2 = n),
        f.coeff u.1.1 * g.coeff u.1.2 * h.coeff u.2 := by
  rw [coeff_mul_eq_sum_filter_Iic]
  set S₂ := (Finset.Iic n ×ˢ Finset.Iic n).filter (fun w ↦ w.1 + w.2 = n)
  let F₂ : ℕ × ℕ → Finset (ℕ × ℕ) := fun w ↦
    (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ab ↦ ab.1 + ab.2 = w.1)
  have hinner : ∀ w ∈ S₂,
      (f * g).coeff w.1 * h.coeff w.2 =
        ∑ ab ∈ F₂ w, f.coeff ab.1 * g.coeff ab.2 * h.coeff w.2 := fun w hw ↦ by
    simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hw
    rw [coeff_mul_eq_sum_filter_Iic, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨a, b⟩; simp only [F₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]; omega
  rw [Finset.sum_congr rfl hinner,
    ← Finset.sum_sigma S₂ F₂ (fun p ↦ f.coeff p.2.1 * g.coeff p.2.2 * h.coeff p.1.2)]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [S₂, F₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Iic] at hp ⊢
    exact ⟨⟨⟨hp.2.1.1, hp.2.1.2⟩, hp.1.1.2⟩, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S₂, F₂, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := (Prod.mk.inj heq).1
    exact Sigma.ext (Prod.ext (by rw [← hp₁.2.2, ← hp₂.2.2, h2]) (Prod.mk.inj heq).2)
      (heq_of_eq h2)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hu
    refine ⟨⟨(u.1.1 + u.1.2, u.2), u.1⟩, ?_, rfl⟩
    simp only [S₂, F₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨⟨by omega, hu.1.2⟩, hu.2⟩, ⟨hu.1.1, trivial⟩⟩

private lemma coeff_mul_four_eq_sum_filter_Iic {R : Type*} [Semiring R] (f₁ f₂ f₃ f₄ : R⟦X⟧)
    (n : ℕ) :
    ((f₁ * f₂) * (f₃ * f₄)).coeff n =
      ∑ u ∈ ((Finset.Iic n ×ˢ Finset.Iic n) ×ˢ (Finset.Iic n ×ˢ Finset.Iic n)).filter
          (fun u ↦ u.1.1 + u.1.2 + u.2.1 + u.2.2 = n),
        f₁.coeff u.1.1 * f₂.coeff u.1.2 * f₃.coeff u.2.1 * f₄.coeff u.2.2 := by
  rw [coeff_mul_eq_sum_filter_Iic]
  set S₂ := (Finset.Iic n ×ˢ Finset.Iic n).filter (fun w ↦ w.1 + w.2 = n)
  let F₄ : ℕ × ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun w ↦
    ((Finset.Iic n ×ˢ Finset.Iic n).filter (fun ab ↦ ab.1 + ab.2 = w.1)) ×ˢ
      ((Finset.Iic n ×ˢ Finset.Iic n).filter (fun cd ↦ cd.1 + cd.2 = w.2))
  have hinner : ∀ w ∈ S₂,
      (f₁ * f₂).coeff w.1 * (f₃ * f₄).coeff w.2 =
        ∑ q ∈ F₄ w, f₁.coeff q.1.1 * f₂.coeff q.1.2 * f₃.coeff q.2.1 * f₄.coeff q.2.2 :=
    fun w hw ↦ by
      simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hw
      rw [coeff_mul_eq_sum_filter_Iic f₁ f₂, coeff_mul_eq_sum_filter_Iic f₃ f₄,
        Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr ?_ fun _ _ ↦ by simp only [mul_assoc]
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [F₄, Finset.mem_product, Finset.mem_filter, Finset.mem_Iic]; omega
  rw [Finset.sum_congr rfl hinner,
    ← Finset.sum_sigma S₂ F₄
      (fun p ↦ f₁.coeff p.2.1.1 * f₂.coeff p.2.1.2 * f₃.coeff p.2.2.1 * f₄.coeff p.2.2.2)]
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [S₂, F₄, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
      Finset.mem_Iic] at hp ⊢
    exact ⟨⟨hp.2.1.1, hp.2.2.1⟩, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S₂, F₄, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    exact Sigma.ext (Prod.ext (by rw [← hp₁.2.1.2, ← hp₂.2.1.2, heq])
      (by rw [← hp₁.2.2.2, ← hp₂.2.2.2, heq])) (heq_of_eq heq)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hu
    refine ⟨⟨(u.1.1 + u.1.2, u.2.1 + u.2.2), u⟩, ?_, rfl⟩
    simp only [S₂, F₄, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨hu.1.1, trivial⟩, ⟨hu.1.2, trivial⟩⟩⟩

/-! ### 2. Ramanujan's Mod $3$, Ewell's Mod $3$, and Wilton's Mod $5$ Congruences -/

private lemma three_dvd_intCast_mul_two_add_one (k : ℕ) :
    (3 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by
  set q : ℕ := k / 3
  set r : ℕ := k % 3
  have hk : (k : ℤ) = 3 * (q : ℤ) + (r : ℤ) := by exact_mod_cast (Nat.div_add_mod k 3).symm
  have hr : r < 3 := Nat.mod_lt k (by decide)
  rw [hk]
  interval_cases r
  · exact ⟨(q : ℤ) * (3 * (q : ℤ) + 1) * (6 * (q : ℤ) + 1), by ring⟩
  · exact ⟨(3 * (q : ℤ) + 1) * (3 * (q : ℤ) + 2) * (2 * (q : ℤ) + 1), by ring⟩
  · exact ⟨(3 * (q : ℤ) + 2) * ((q : ℤ) + 1) * (6 * (q : ℤ) + 5), by ring⟩

private lemma three_dvd_triangular_mul_odd (k : ℕ) :
    (3 : ℤ) ∣ (triangular k : ℤ) * (2 * (k : ℤ) + 1) := by
  set x : ℤ := (triangular k : ℤ) * (2 * (k : ℤ) + 1)
  have h2x : (3 : ℤ) ∣ 2 * x := by
    have hrew : 2 * x = (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by
      dsimp only [x]; linear_combination (2 * (k : ℤ) + 1) * two_mul_intCast_triangular k
    exact hrew ▸ three_dvd_intCast_mul_two_add_one k
  have hsub : 3 * x - 2 * x = x := by ring
  exact hsub ▸ dvd_sub (dvd_mul_right (3 : ℤ) x) h2x

private lemma three_dvd_coeff_X_mul_derivative_jacobi (n : ℕ) :
    (3 : ℤ) ∣
      (PowerSeries.X * PowerSeries.derivative (PowerSeries.jacobiCubeSeries ℤ)).coeff n := by
  rw [coeff_X_mul_derivative]
  by_cases htri : ∃ k : ℕ, triangular k = n
  · obtain ⟨k, rfl⟩ := htri
    rw [coeff_jacobiCubeSeries_triangular]
    obtain ⟨u, hu⟩ := three_dvd_triangular_mul_odd k
    exact ⟨(-1 : ℤ) ^ k * u, by linear_combination (-1 : ℤ) ^ k * hu⟩
  · push Not at htri
    rw [coeff_jacobiCubeSeries_eq_zero_of_ne_triangular htri, mul_zero]
    exact dvd_zero 3

private noncomputable def jacobiDerivDivThree : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (PowerSeries.X * PowerSeries.derivative (PowerSeries.jacobiCubeSeries ℤ)).coeff n / 3

private lemma three_mul_jacobiDerivDivThree :
    3 * jacobiDerivDivThree =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.jacobiCubeSeries ℤ) := by
  ext n
  rw [PowerSeries.coeff_ofNat_mul, jacobiDerivDivThree, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (three_dvd_coeff_X_mul_derivative_jacobi n)

private lemma jacobiDerivDivThree_eq :
    jacobiDerivDivThree =
      -TauCeti.divisorSumSeries (R := ℤ) 1 * PowerSeries.jacobiCubeSeries ℤ := by
  have hJ : tauGenUnitSeries 3 = PowerSeries.jacobiCubeSeries ℤ := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, tauGenUnitSeries_natCast,
      PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  have hder := X_mul_derivative_tauGenUnitSeries 3
  rw [hJ, zsmul_eq_mul, Int.cast_ofNat] at hder
  have h3eq : 3 * jacobiDerivDivThree =
      3 * (-TauCeti.divisorSumSeries (R := ℤ) 1 * PowerSeries.jacobiCubeSeries ℤ) := by
    rw [three_mul_jacobiDerivDivThree, hder]; ring
  ext n
  have hn := congrArg (PowerSeries.coeff n) h3eq
  rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul] at hn
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hn

private lemma triangular_nine_mul_add_one (m : ℕ) :
    triangular (9 * m + 1) = 27 * pentagonal (-(m : ℤ)) + 1 := by
  apply Nat.cast_injective (R := ℤ)
  have h1 := two_mul_intCast_triangular (9 * m + 1)
  have h2 := two_mul_natCast_pentagonal_neg (m : ℤ)
  push_cast at h1 ⊢; linarith

private lemma triangular_nine_mul_add_seven (m : ℕ) :
    triangular (9 * m + 7) = 27 * pentagonal ((m + 1 : ℕ) : ℤ) + 1 := by
  apply Nat.cast_injective (R := ℤ)
  have h1 := two_mul_intCast_triangular (9 * m + 7)
  have h2 := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
  push_cast at h1 h2 ⊢; linarith

private lemma exists_k_mod_nine_of_pentagonal (z : ℤ) :
    ∃ k : ℕ, (k % 9 = 1 ∨ k % 9 = 7) ∧ triangular k = 27 * pentagonal z + 1 := by
  rcases le_or_gt z 0 with hz0 | hz0
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
    have hzm : z = -(m : ℤ) := by omega
    exact ⟨9 * m + 1, Or.inl (by omega), hzm ▸ triangular_nine_mul_add_one m⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z - 1)
    have hzm : z = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
    exact ⟨9 * m + 7, Or.inr (by omega), hzm ▸ triangular_nine_mul_add_seven m⟩

private lemma neg_X_mul_deriv_jacobiDerivDivThree_coeff_triangular_zmod (k : ℕ) :
    ((-(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)).coeff (triangular k) :
        ZMod 3) =
      if k % 9 = 1 then (Int.negOnePow (-((k / 9 : ℕ) : ℤ)) : ZMod 3)
      else if k % 9 = 7 then (Int.negOnePow ((k / 9 + 1 : ℕ) : ℤ) : ZMod 3)
      else 0 := by
  set t : ℕ := triangular k
  set qk : ℤ := ((t : ℤ) * (2 * (k : ℤ) + 1)) / 3
  have h3qk : 3 * qk = (t : ℤ) * (2 * (k : ℤ) + 1) :=
    Int.mul_ediv_cancel' (three_dvd_triangular_mul_odd k)
  have hcoeff_div : jacobiDerivDivThree.coeff t = (-1 : ℤ) ^ k * qk := by
    rw [jacobiDerivDivThree, PowerSeries.coeff_mk, coeff_X_mul_derivative,
      coeff_jacobiCubeSeries_triangular]
    have hmul : (t : ℤ) * ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) = 3 * ((-1 : ℤ) ^ k * qk) := by
      linear_combination (-1 : ℤ) ^ k * h3qk.symm
    rw [hmul, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  have hcoeff_lhs :
      (-(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)).coeff t =
        -(t : ℤ) * ((-1 : ℤ) ^ k * qk) := by
    rw [map_neg, coeff_X_mul_derivative, hcoeff_div, neg_mul]
  have h3_two_qk : 3 * (2 * qk) = (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by
    calc 3 * (2 * qk) = (2 * (t : ℤ)) * (2 * (k : ℤ) + 1) := by linear_combination 2 * h3qk
      _ = (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by rw [two_mul_intCast_triangular]
  set m : ℕ := k / 9
  set r : ℕ := k % 9
  have hk_nat : k = 9 * m + r := (Nat.div_add_mod k 9).symm
  have hk_int : (k : ℤ) = 9 * (m : ℤ) + (r : ℤ) := by exact_mod_cast hk_nat
  have hlhs_zmod :
      ((-(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)).coeff t : ZMod 3) =
        -((r : ZMod 3) * ((r : ZMod 3) + 1)) * ((-1 : ZMod 3) ^ k * ((2 * qk : ℤ) : ZMod 3)) := by
    have h2t_mod : (2 : ZMod 3) * (t : ZMod 3) = (r : ZMod 3) * ((r : ZMod 3) + 1) := by
      have h2t := congrArg (Int.cast (R := ZMod 3)) (two_mul_intCast_triangular k)
      rw [hk_int] at h2t; push_cast at h2t
      rw [show (9 : ZMod 3) = 0 by decide, zero_mul, zero_add] at h2t
      exact h2t
    rw [hcoeff_lhs]; push_cast
    calc -(t : ZMod 3) * ((-1 : ZMod 3) ^ k * (qk : ZMod 3))
      _ = 4 * (-(t : ZMod 3) * ((-1 : ZMod 3) ^ k * (qk : ZMod 3))) := by
          rw [show (4 : ZMod 3) = 1 by decide, one_mul]
      _ = -((2 : ZMod 3) * (t : ZMod 3)) * ((-1 : ZMod 3) ^ k * (2 * (qk : ZMod 3))) := by ring
      _ = -((r : ZMod 3) * ((r : ZMod 3) + 1)) * ((-1 : ZMod 3) ^ k * (2 * (qk : ZMod 3))) := by
          rw [h2t_mod]
  rw [hlhs_zmod]
  change _ = if r = 1 then (Int.negOnePow (-(m : ℤ)) : ZMod 3)
    else if r = 7 then (Int.negOnePow ((m + 1 : ℕ) : ℤ) : ZMod 3)
    else 0
  have hr : r < 9 := Nat.mod_lt k (by decide)
  interval_cases r
  · simp
  · simp only [↓reduceIte]
    have h2qk : 2 * qk = (9 * (m : ℤ) + 1) * (9 * (m : ℤ) + 2) * (6 * (m : ℤ) + 1) :=
      mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by rw [h3_two_qk, hk_int]; ring)
    have h2qk_mod : ((2 * qk : ℤ) : ZMod 3) = 2 := by
      rw [h2qk]; push_cast
      rw [show (9 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]
      simp only [zero_mul, zero_add]; decide
    have hsign : (-1 : ZMod 3) ^ k = -((-1 : ZMod 3) ^ m) := by
      rw [hk_nat, show 9 * m + 1 = 2 * (4 * m) + m + 1 by omega, pow_add, pow_add, pow_mul]
      norm_num
    rw [h2qk_mod, hsign, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
    push_cast
    have hc : -((1 : ZMod 3) * (1 + 1)) * (-((-1 : ZMod 3) ^ m) * 2) =
        (4 : ZMod 3) * (-1 : ZMod 3) ^ m := by ring
    rw [hc, show (4 : ZMod 3) = 1 by decide, one_mul]
  · rw [show ((2 : ℕ) : ZMod 3) * ((2 : ℕ) + 1) = 0 by decide]; simp
  · rw [show ((3 : ℕ) : ZMod 3) * ((3 : ℕ) + 1) = 0 by decide]; simp
  · have h2qk : 2 * qk = 3 * ((9 * (m : ℤ) + 4) * (9 * (m : ℤ) + 5) * (2 * (m : ℤ) + 1)) :=
      mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by rw [h3_two_qk, hk_int]; ring)
    rw [h2qk, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul]; simp
  · rw [show ((5 : ℕ) : ZMod 3) * ((5 : ℕ) + 1) = 0 by decide]; simp
  · rw [show ((6 : ℕ) : ZMod 3) * ((6 : ℕ) + 1) = 0 by decide]; simp
  · simp only [show (7 = 1) = False by decide, ↓reduceIte]
    have h2qk : 2 * qk = (9 * (m : ℤ) + 7) * (9 * (m : ℤ) + 8) * (6 * (m : ℤ) + 5) :=
      mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by rw [h3_two_qk, hk_int]; ring)
    have h2qk_mod : ((2 * qk : ℤ) : ZMod 3) = 1 := by
      rw [h2qk]; push_cast
      rw [show (9 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]
      simp only [zero_mul, zero_add]; decide
    have hsign : (-1 : ZMod 3) ^ k = (-1 : ZMod 3) ^ (m + 1) := by
      rw [hk_nat, show 9 * m + 7 = 2 * (4 * m + 3) + (m + 1) by omega, pow_add, pow_mul]
      norm_num
    rw [h2qk_mod, hsign, Int.coe_negOnePow_natCast]
    push_cast
    have hc : -((7 : ZMod 3) * (7 + 1)) * ((-1 : ZMod 3) ^ (m + 1) * 1) =
        (-((7 : ZMod 3) * 8)) * (-1 : ZMod 3) ^ (m + 1) := by ring
    rw [hc, show -((7 : ZMod 3) * 8) = 1 by decide, one_mul]
  · rw [show ((8 : ℕ) : ZMod 3) * ((8 : ℕ) + 1) = 0 by decide]; simp

private lemma map_neg_X_mul_deriv_jacobiDerivDivThree_zmod :
    (-(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)).map
        (Int.castRingHom (ZMod 3)) =
      PowerSeries.X *
        PowerSeries.expand 27 (by decide) (PowerSeries.pentagonalSeries (ZMod 3)) := by
  ext n
  rw [PowerSeries.coeff_map]
  change ((-(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)).coeff n : ZMod 3) = _
  rcases n with _ | d
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    by_cases htri : ∃ k : ℕ, triangular k = d + 1
    · obtain ⟨k, hk⟩ := htri
      rw [← hk, neg_X_mul_deriv_jacobiDerivDivThree_coeff_triangular_zmod k]
      by_cases h1 : k % 9 = 1
      · rw [ite_eq_left h1]
        have hd_eq : d = 27 * pentagonal (-((k / 9 : ℕ) : ℤ)) := by
          have ht := triangular_nine_mul_add_one (k / 9)
          rw [show 9 * (k / 9) + 1 = k by omega, hk] at ht; omega
        rw [hd_eq, ite_eq_left (dvd_mul_right 27 _),
          Nat.mul_div_cancel_left _ (by decide : 0 < 27),
          PowerSeries.coeff_pentagonalSeries_pentagonal]
      · rw [ite_eq_right h1]
        by_cases h7 : k % 9 = 7
        · rw [ite_eq_left h7]
          have hd_eq : d = 27 * pentagonal ((k / 9 + 1 : ℕ) : ℤ) := by
            have ht := triangular_nine_mul_add_seven (k / 9)
            rw [show 9 * (k / 9) + 7 = k by omega, hk] at ht; omega
          rw [hd_eq, ite_eq_left (dvd_mul_right 27 _),
            Nat.mul_div_cancel_left _ (by decide : 0 < 27),
            PowerSeries.coeff_pentagonalSeries_pentagonal]
        · rw [ite_eq_right h7]
          split_ifs with hdvd
          · symm
            refine PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) ?_
            rintro ⟨z, hz⟩
            obtain ⟨k', hk'_mod, hk'_tri⟩ := exists_k_mod_nine_of_pentagonal z
            have hd_z : triangular k = triangular k' := by
              have := Nat.mul_div_cancel' hdvd; omega
            rcases triangular_injective hd_z ▸ hk'_mod with hc | hc <;> contradiction
          · rfl
    · push Not at htri
      have hlhs : (-(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)).coeff (d + 1) =
          0 := by
        rw [map_neg, coeff_X_mul_derivative, jacobiDerivDivThree, PowerSeries.coeff_mk,
          coeff_X_mul_derivative, coeff_jacobiCubeSeries_eq_zero_of_ne_triangular htri, mul_zero,
          Int.zero_ediv, mul_zero, neg_zero]
      rw [hlhs, Int.cast_zero]
      split_ifs with hdvd
      · symm
        refine PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) ?_
        rintro ⟨z, hz⟩
        obtain ⟨k', _, hk'_tri⟩ := exists_k_mod_nine_of_pentagonal z
        have := Nat.mul_div_cancel' hdvd
        exact htri k' (by omega)
      · rfl

/-- Ramanujan's modulo-$3$ congruence for the modular discriminant coefficients:
$\tau(n) \equiv n\,\sigma_1(n) \pmod{3}$ for every $n \in \mathbb{N}$. -/
theorem ramanujanTau_modEq_mul_sigma_three (n : ℕ) :
    ModularForm.ramanujanTau n ≡ (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) [ZMOD 3] := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set S₁ : ℤ⟦X⟧ := TauCeti.divisorSumSeries (R := ℤ) 1
  set J : ℤ⟦X⟧ := PowerSeries.jacobiCubeSeries ℤ
  set DXS₁ : ℤ⟦X⟧ := PowerSeries.X * PowerSeries.derivative S₁
  have hleib :
      -(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree) =
        DXS₁ * J + 3 * (S₁ * jacobiDerivDivThree) := by
    have hd := (PowerSeries.derivative : Derivation ℤ ℤ⟦X⟧ ℤ⟦X⟧).leibniz (-S₁) J
    simp only [smul_eq_mul, map_neg] at hd
    calc -(PowerSeries.X * PowerSeries.derivative jacobiDerivDivThree)
      _ = -(PowerSeries.X * PowerSeries.derivative (-S₁ * J)) := by rw [jacobiDerivDivThree_eq]
      _ = DXS₁ * J + S₁ * (PowerSeries.X * PowerSeries.derivative J) := by
          dsimp only [DXS₁]; rw [hd]; ring
      _ = DXS₁ * J + 3 * (S₁ * jacobiDerivDivThree) := by
          rw [← three_mul_jacobiDerivDivThree]; ring
  let φ := Int.castRingHom (ZMod 3)
  set P₃ : (ZMod 3)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 3)
  have hmap := congrArg (PowerSeries.map φ) hleib
  have h3_0 : (3 : (ZMod 3)⟦X⟧) = 0 := eq_zero_zmod_ps 3 (by decide)
  rw [map_neg_X_mul_deriv_jacobiDerivDivThree_zmod, map_add, map_mul (PowerSeries.map φ) DXS₁ J,
    map_mul (PowerSeries.map φ) 3, map_ofNat, h3_0, zero_mul, add_zero,
    map_jacobiCubeSeries_intCast,
    ← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries (ZMod 3)] at hmap
  have hexp27 : PowerSeries.expand 27 (by decide) P₃ = P₃ ^ 27 := by
    simpa using (pentagonalSeries_pow_prime_pow_zmod 3 3 (by decide)).symm
  rw [hexp27, show PowerSeries.X * P₃ ^ 27 = (PowerSeries.X * P₃ ^ 24) * P₃ ^ 3 by ring] at hmap
  have hseries : DXS₁.map φ = PowerSeries.X * P₃ ^ 24 :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 3)).pow 3).mul_right_cancel hmap.symm
  have htau_map : (tauGenSeries 24).map φ = PowerSeries.X * P₃ ^ 24 := by
    rw [tauGenSeries_def, show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl, tauGenUnitSeries_natCast,
      map_mul, PowerSeries.map_X, map_pow, PowerSeries.map_pentagonalSeries]
  have hc := congrArg (PowerSeries.coeff n) (htau_map.trans hseries.symm)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← tauGen_def, tauGen_twentyFour] at hc
  dsimp only [DXS₁, S₁] at hc
  rw [coeff_X_mul_derivative, TauCeti.coeff_divisorSumSeries] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 3).mp hc

private lemma sigma_one_four_mul_modEq_three (n : ℕ) :
    ArithmeticFunction.sigma 1 (4 * n) ≡ ArithmeticFunction.sigma 1 n [MOD 3] := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · obtain ⟨a, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have h4 : 4 * (2 ^ a * m) = 2 ^ (a + 2) * m := by ring
    have hcop : Nat.Coprime 2 m := hm_odd.coprime_two_left
    rw [h4, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (a + 2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a)]
    have hpow : ArithmeticFunction.sigma 1 (2 ^ (a + 2)) =
        ArithmeticFunction.sigma 1 (2 ^ a) + 3 * 2 ^ (a + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
        ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
        show a + 2 + 1 = (a + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    refine Nat.ModEq.mul_right _ ?_
    rw [hpow, ← Int.natCast_modEq_iff]
    exact Int.modEq_iff_dvd.mpr ⟨-(2 ^ (a + 1) : ℤ), by push_cast; ring⟩

/-- Ewell's modulo-$3$ congruence for Ramanujan's tau function:
$\tau(4n) \equiv \tau(n) \pmod{3}$ for every $n \in \mathbb{N}$. -/
theorem ramanujanTau_four_mul_modEq_three (n : ℕ) :
    ModularForm.ramanujanTau (4 * n) ≡ ModularForm.ramanujanTau n [ZMOD 3] := by
  have h1 := ramanujanTau_modEq_mul_sigma_three (4 * n)
  have h2 := ramanujanTau_modEq_mul_sigma_three n
  have h4n : ((4 * n : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD 3] :=
    Int.modEq_iff_dvd.mpr ⟨-(n : ℤ), by push_cast; ring⟩
  have hsig : (ArithmeticFunction.sigma 1 (4 * n) : ℤ) ≡
      (ArithmeticFunction.sigma 1 n : ℤ) [ZMOD 3] :=
    Int.natCast_modEq_iff.mpr (sigma_one_four_mul_modEq_three n)
  exact h1.trans ((h4n.mul hsig).trans h2.symm)

private lemma five_mul_divisorSumSeries_three :
    5 * TauCeti.divisorSumSeries (R := ℤ) 3 =
      6 * (PowerSeries.X * PowerSeries.derivative (TauCeti.divisorSumSeries (R := ℤ) 1)) -
        TauCeti.divisorSumSeries (R := ℤ) 1 +
        12 * TauCeti.divisorSumSeries (R := ℤ) 1 ^ 2 := by
  have hE2per : Function.Periodic (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    simp only [EisensteinSeries.E2_eq_tsum_cexp, UpperHalfPlane.coe_vadd, Complex.ofReal_one, hexp]
  have hE2an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hE2per
      E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
  have hE2sq_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (EisensteinSeries.E2 ^ 2)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE2an.continuousAt 2]; exact hE2an.pow 2
  have hE4an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ModularForm.E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos one_mem_strictPeriods_SL
  have hsub_an :
      AnalyticAt ℂ
        (UpperHalfPlane.cuspFunction 1 (EisensteinSeries.E2 ^ 2 - ⇑ModularForm.E₄)) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hE2sq_an.continuousAt hE4an.continuousAt]
    exact hE2sq_an.sub hE4an
  have hq := congrArg (UpperHalfPlane.qExpansion 1) Derivative.normalizedDerivOfComplex_E₂
  rw [ModularForm.qExpansion_normalizedDerivOfComplex hE2per E2_mdifferentiable
      EisensteinSeries.isBoundedAtImInfty_E2,
    UpperHalfPlane.qExpansion_smul hsub_an, UpperHalfPlane.qExpansion_sub hE2sq_an hE4an,
    TauCeti.UpperHalfPlane.qExpansion_pow hE2an 2, ModularForm.qExpansion_E2,
    TauCeti.ModularForm.qExpansion_E₄_eq] at hq
  set S₁ : ℤ⟦X⟧ := TauCeti.divisorSumSeries (R := ℤ) 1
  set A : ℤ⟦X⟧ := TauCeti.divisorSumSeries (R := ℤ) 3
  let ψ := Int.castRingHom ℂ
  have hE2_map : (1 - 24 * TauCeti.divisorSumSeries (R := ℂ) 1 : ℂ⟦X⟧) = (1 - 24 * S₁).map ψ := by
    simp [map_sub, map_one, map_mul, map_ofNat, map_divisorSumSeries_intCast, ψ, S₁]
  have hlin_deriv : PowerSeries.X * PowerSeries.derivative (1 - 24 * S₁) =
      -24 * (PowerSeries.X * PowerSeries.derivative S₁) := by
    ext m
    rw [coeff_X_mul_derivative, neg_mul, map_neg, PowerSeries.coeff_ofNat_mul,
      coeff_X_mul_derivative, map_sub, PowerSeries.coeff_ofNat_mul]
    rcases m with _ | d <;> simp; ring
  rw [hE2_map, derivative_map_ringHom, ← PowerSeries.map_X ψ, ← map_mul, hlin_deriv, ← map_pow,
    ← map_sub] at hq
  have hringZ : ((1 - 24 * S₁) ^ 2 - (1 + 240 * A)) -
      12 * (-24 * (PowerSeries.X * PowerSeries.derivative S₁)) =
      -48 * (5 * A - (6 * (PowerSeries.X * PowerSeries.derivative S₁) - S₁ + 12 * S₁ ^ 2)) := by
    ring
  ext m
  have hm := congrArg (PowerSeries.coeff m) hq
  rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul] at hm
  have hmC : ψ (((1 - 24 * S₁) ^ 2 - (1 + 240 * A) -
      12 * (-24 * (PowerSeries.X * PowerSeries.derivative S₁))).coeff m) = 0 := by
    rw [map_sub, PowerSeries.coeff_ofNat_mul, map_sub, map_mul, map_ofNat]
    linear_combination -12 * hm
  rw [hringZ, neg_mul, map_neg, PowerSeries.coeff_ofNat_mul, map_neg, map_mul, map_ofNat] at hmC
  have hm0 : (5 * A - (6 * (PowerSeries.X * PowerSeries.derivative S₁) - S₁ +
      12 * S₁ ^ 2)).coeff m = 0 := by
    have h48 : (48 : ℂ) ≠ 0 := by norm_num
    have h0 : ψ ((5 * A - (6 * (PowerSeries.X * PowerSeries.derivative S₁) - S₁ +
        12 * S₁ ^ 2)).coeff m) = 0 := by
      have := neg_eq_zero.mp hmC
      exact (mul_eq_zero.mp this).resolve_left h48
    exact Int.cast_eq_zero.mp h0
  rwa [map_sub, sub_eq_zero] at hm0

/-- Wilton's modulo-$5$ congruence for Ramanujan's tau function:
$\tau(n) \equiv n\,\sigma_1(n) \pmod{5}$ for every $n \in \mathbb{N}$. -/
theorem ramanujanTau_modEq_mul_sigma_five (n : ℕ) :
    ModularForm.ramanujanTau n ≡ (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) [ZMOD 5] := by
  set S₁ : ℤ⟦X⟧ := TauCeti.divisorSumSeries (R := ℤ) 1
  set A : ℤ⟦X⟧ := TauCeti.divisorSumSeries (R := ℤ) 3
  set B : ℤ⟦X⟧ := TauCeti.divisorSumSeries (R := ℤ) 5
  set C : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ ((5 * σ 3 m + 7 * σ 5 m) / 12 : ℕ)
  set DXS₁ : ℤ⟦X⟧ := PowerSeries.X * PowerSeries.derivative S₁
  have hC : 12 * C = 5 * A + 7 * B := by
    ext m
    have hdvd := Nat.mul_div_cancel'
      (TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two (k := 3) (by norm_num) m)
    simp only [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_mk,
      TauCeti.coeff_divisorSumSeries, C, A, B]
    exact_mod_cast hdvd
  set P : ℤ⟦X⟧ := C + 100 * A ^ 2 + 8000 * A ^ 3 - 147 * B ^ 2
  have htauP : tauGenSeries 24 = P := by
    let ψ := PowerSeries.map (Int.castRingHom ℂ)
    have hE₄ : UpperHalfPlane.qExpansion 1 ModularForm.E₄ = 1 + 240 * ψ A := by
      simp only [TauCeti.ModularForm.qExpansion_E₄_eq, map_add, map_mul, map_one, map_ofNat, ψ, A]
    have hE₆ : UpperHalfPlane.qExpansion 1 ModularForm.E₆ = 1 - 504 * ψ B := by
      simp only [TauCeti.ModularForm.qExpansion_E₆_eq, map_sub, map_mul, map_one, map_ofNat, ψ, B]
    have h1728 : (1 + 240 * ψ A) ^ 3 - (1 - 504 * ψ B) ^ 2 = 1728 * ψ P := by
      have hZ : (1 + 240 * A) ^ 3 - (1 - 504 * B) ^ 2 = 1728 * P := by
        linear_combination (-144) * hC
      simpa only [map_sub, map_pow, map_add, map_mul, map_one, map_ofNat] using congrArg ψ hZ
    ext m
    rw [← tauGen_def, tauGen_twentyFour]
    apply Int.cast_injective (α := ℂ)
    rw [ModularForm.coe_ramanujanTau,
      TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq, hE₄, hE₆, h1728,
      PowerSeries.coeff_smul, PowerSeries.coeff_ofNat_mul, smul_eq_mul,
      inv_mul_cancel_left₀ (by norm_num)]
    simp [ψ]
  let φ := PowerSeries.map (Int.castRingHom (ZMod 5))
  have hB_eq_S₁ : φ B = φ S₁ := by
    ext m
    have hsig : (σ 5 m : ZMod 5) = (σ 1 m : ZMod 5) := by
      rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply, Nat.cast_sum,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Nat.cast_pow, pow_one]
      exact (by decide : ∀ x : ZMod 5, x ^ 5 = x) (d : ZMod 5)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    dsimp only [B, S₁]
    rw [TauCeti.coeff_divisorSumSeries, TauCeti.coeff_divisorSumSeries]
    exact_mod_cast hsig
  have h5_0 : (5 : (ZMod 5)⟦X⟧) = 0 := eq_zero_zmod_ps 5 (by decide)
  have h6_1 : (6 : (ZMod 5)⟦X⟧) = 1 := eq_one_zmod_ps 6 (by decide)
  have h7_2 : (7 : (ZMod 5)⟦X⟧) = 2 := eq_two_zmod_ps 7 (by decide)
  have h12_2 : (12 : (ZMod 5)⟦X⟧) = 2 := eq_two_zmod_ps 12 (by decide)
  have hC_mod : φ C = φ S₁ := by
    have hm := congrArg φ hC
    simp only [map_mul, map_add, map_ofNat, hB_eq_S₁] at hm
    rw [h12_2, h5_0, zero_mul, zero_add, h7_2] at hm
    have h32 : (3 : (ZMod 5)⟦X⟧) * 2 = 1 := by
      rw [show (3 : (ZMod 5)⟦X⟧) * 2 = (6 : (ZMod 5)⟦X⟧) by norm_num, h6_1]
    calc φ C = ((3 : (ZMod 5)⟦X⟧) * 2) * φ C := by rw [h32, one_mul]
      _ = 3 * (2 * φ S₁) := by rw [mul_assoc, hm]
      _ = φ S₁ := by rw [← mul_assoc, h32, one_mul]
  have hA_mod : φ DXS₁ = φ S₁ - 2 * φ S₁ ^ 2 := by
    have hid : 5 * A = 6 * DXS₁ - S₁ + 12 * S₁ ^ 2 := five_mul_divisorSumSeries_three
    have hm := congrArg φ hid
    rw [map_mul φ 5 A, map_add, map_sub, map_mul φ 6 DXS₁, map_mul φ 12 (S₁ ^ 2), map_pow,
      map_ofNat, map_ofNat, map_ofNat, h5_0, zero_mul, h6_1, one_mul, h12_2] at hm
    linear_combination -hm
  have htau_mod : φ (tauGenSeries 24) = φ DXS₁ := by
    rw [htauP, hA_mod]
    simp only [P, map_sub, map_add, map_mul, map_pow, map_ofNat, hC_mod, hB_eq_S₁]
    rw [eq_zero_zmod_ps 100 (by decide), eq_zero_zmod_ps 8000 (by decide),
      eq_two_zmod_ps 147 (by decide)]
    ring
  have hc := congrArg (PowerSeries.coeff n) htau_mod
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← tauGen_def, tauGen_twentyFour] at hc
  dsimp only [DXS₁, S₁] at hc
  rw [coeff_X_mul_derivative, TauCeti.coeff_divisorSumSeries] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 5).mp hc

/-! ### 3. Congruences for $\tau(n + 1)$ Modulo $3$ and $5$ -/

/-- Modulo-$3$ congruence expressing $\tau(n + 1)$ in terms of the $9$-regular partition function:
$\tau(n + 1) \equiv R_9(n / 3) \pmod{3}$ if $3 \mid n$, and $\tau(n + 1) \equiv 0 \pmod{3}$
otherwise. -/
theorem ramanujanTau_succ_modEq_three (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      (if 3 ∣ n then (Nat.Partition.regularPartitionCount 9 (n / 3) : ℤ) else 0) [ZMOD 3] := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set P₃ : (ZMod 3)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 3)
  have hR9 : Nat.Partition.regularPartitionSeries (ZMod 3) 9 * P₃ = P₃ ^ 9 := by
    rw [Nat.Partition.regularPartitionSeries_mul_pentagonalSeries (ZMod 3) (by decide)]
    simpa using (pentagonalSeries_pow_prime_pow_zmod 3 2 (by decide)).symm
  have hexp3 :
      PowerSeries.expand 3 (by decide) (Nat.Partition.regularPartitionSeries (ZMod 3) 9) * P₃ ^ 3 =
        P₃ ^ 24 * P₃ ^ 3 := by
    have hm := congrArg (PowerSeries.expand 3 (by decide)) hR9
    rw [map_mul, map_pow,
      ← PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 3)] at hm
    exact hm.trans (by ring)
  have hP24 : P₃ ^ 24 =
      PowerSeries.expand 3 (by decide) (Nat.Partition.regularPartitionSeries (ZMod 3) 9) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 3)).pow 3).mul_right_cancel hexp3.symm
  refine (ZMod.intCast_eq_intCast_iff _ _ 3).mp ?_
  rw [ramanujanTau_succ_zmod_eq 3 n]
  change (P₃ ^ 24).coeff n = _
  rw [hP24, PowerSeries.coeff_expand]; split_ifs <;> simp

/-- Ramanujan's divisibility congruence $\tau(3n) \equiv 0 \pmod{3}$ for every
$n \in \mathbb{N}$. -/
theorem ramanujanTau_three_mul_modEq_zero (n : ℕ) :
    ModularForm.ramanujanTau (3 * n) ≡ 0 [ZMOD 3] := by
  rcases n with _ | m
  · simp
  · have h := ramanujanTau_succ_modEq_three (3 * m + 2)
    rwa [show 3 * m + 2 + 1 = 3 * (m + 1) by omega, ite_eq_right (by omega)] at h

/-- Modulo-$3$ divisor-sum congruence for $9$-regular partitions:
$R_9(n) \equiv \sigma_1(3n + 1) \pmod{3}$ for every $n \in \mathbb{N}$. -/
theorem regularPartitionCount_nine_modEq_sigma (n : ℕ) :
    (Nat.Partition.regularPartitionCount 9 n : ℤ) ≡
      (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ) [ZMOD 3] := by
  have h1 := ramanujanTau_succ_modEq_three (3 * n)
  rw [ite_eq_left (dvd_mul_right 3 n), Nat.mul_div_cancel_left n (by decide : 0 < 3)] at h1
  have h2 := ramanujanTau_modEq_mul_sigma_three (3 * n + 1)
  have h3n1 : ((3 * n + 1 : ℕ) : ℤ) ≡ 1 [ZMOD 3] :=
    Int.modEq_iff_dvd.mpr ⟨-(n : ℤ), by push_cast; ring⟩
  have hmul : ((3 * n + 1 : ℕ) : ℤ) * (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ) ≡
      (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ) [ZMOD 3] := by
    simpa only [one_mul] using h3n1.mul_right (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ)
  exact h1.symm.trans (h2.trans hmul)

/-- Modulo-$5$ congruence relating Ramanujan's tau function to $25$-regular partitions:
$\tau(n + 1) \equiv R_{25}(n) \pmod{5}$ for every $n \in \mathbb{N}$. -/
theorem ramanujanTau_succ_modEq_five (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      (Nat.Partition.regularPartitionCount 25 n : ℤ) [ZMOD 5] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set P₅ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
  have hR25 : Nat.Partition.regularPartitionSeries (ZMod 5) 25 * P₅ = P₅ ^ 24 * P₅ := by
    rw [Nat.Partition.regularPartitionSeries_mul_pentagonalSeries (ZMod 5) (by decide)]
    have hexp : PowerSeries.expand 25 (by decide) P₅ = P₅ ^ 25 := by
      simpa using (pentagonalSeries_pow_prime_pow_zmod 5 2 (by decide)).symm
    rw [hexp]; ring
  have hP24 : P₅ ^ 24 = Nat.Partition.regularPartitionSeries (ZMod 5) 25 :=
    (PowerSeries.isUnit_pentagonalSeries (ZMod 5)).mul_right_cancel hR25.symm
  refine (ZMod.intCast_eq_intCast_iff _ _ 5).mp ?_
  rw [ramanujanTau_succ_zmod_eq 5 n]
  change (P₅ ^ 24).coeff n = _
  rw [hP24, Nat.Partition.coeff_regularPartitionSeries, Int.cast_natCast]

/-- Modulo-$5$ divisor-sum congruence for $25$-regular partitions:
$R_{25}(n) \equiv (n + 1)\,\sigma_1(n + 1) \pmod{5}$ for every $n \in \mathbb{N}$. -/
theorem regularPartitionCount_twentyFive_modEq_sigma (n : ℕ) :
    (Nat.Partition.regularPartitionCount 25 n : ℤ) ≡
      ((n + 1 : ℕ) : ℤ) * (ArithmeticFunction.sigma 1 (n + 1) : ℤ) [ZMOD 5] :=
  (ramanujanTau_succ_modEq_five n).symm.trans (ramanujanTau_modEq_mul_sigma_five (n + 1))

/-! ### 4. Congruences for $\tau(n + 1)$ Modulo $7$ and $11$ -/

/-- Modulo-$7$ triangular-number convolution for Ramanujan's tau function:
$\tau(n + 1) \equiv \sum_{m(m+1)/2 + 7 r(r+1)/2 = n} (-1)^{m+r} (2m + 1)(2r + 1) \pmod{7}$. -/
theorem ramanujanTau_succ_modEq_seven (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ mr ∈ (triangularLeFinset n ×ˢ triangularLeFinset n).filter
          (fun mr ↦ triangular mr.1 + 7 * triangular mr.2 = n),
        (-1 : ℤ) ^ (mr.1 + mr.2) * (2 * (mr.1 : ℤ) + 1) * (2 * (mr.2 : ℤ) + 1) [ZMOD 7] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  set P₇ : (ZMod 7)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 7)
  set Jℤ : ℤ⟦X⟧ := PowerSeries.jacobiCubeSeries ℤ
  have hP24 : P₇ ^ 24 =
      (Jℤ * PowerSeries.expand 7 (by decide) Jℤ).map (Int.castRingHom (ZMod 7)) := by
    calc P₇ ^ 24 = P₇ ^ 3 * (P₇ ^ 7) ^ 3 := by ring
      _ = P₇ ^ 3 * (PowerSeries.expand 7 (by decide) P₇) ^ 3 := by
          rw [PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 7)]
      _ = PowerSeries.jacobiCubeSeries (ZMod 7) *
            PowerSeries.expand 7 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 7)) := by
          rw [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
      _ = (Jℤ * PowerSeries.expand 7 (by decide) Jℤ).map (Int.castRingHom (ZMod 7)) := by
          rw [map_mul, PowerSeries.map_expand, map_jacobiCubeSeries_intCast]
  suffices hZ : (Jℤ * PowerSeries.expand 7 (by decide) Jℤ).coeff n =
      ∑ mr ∈ (triangularLeFinset n ×ˢ triangularLeFinset n).filter
          (fun mr ↦ triangular mr.1 + 7 * triangular mr.2 = n),
        (-1 : ℤ) ^ (mr.1 + mr.2) * (2 * (mr.1 : ℤ) + 1) * (2 * (mr.2 : ℤ) + 1) by
    refine (ZMod.intCast_eq_intCast_iff _ _ 7).mp ?_
    rw [ramanujanTau_succ_zmod_eq 7 n]
    change (P₇ ^ 24).coeff n = _
    rw [hP24, PowerSeries.coeff_map, hZ]
    rfl
  rw [coeff_mul_eq_sum_filter_Iic]
  refine sum_eq_of_embed _ _ (fun mr ↦ (triangular mr.1, 7 * triangular mr.2)) _ _ ?_ ?_ ?_ ?_
  · intro mr hmr
    simp only [Finset.mem_filter, Finset.mem_product, mem_triangularLeFinset,
      Finset.mem_Iic] at hmr ⊢
    exact ⟨⟨by omega, by omega⟩, hmr.2⟩
  · intro ⟨u, v⟩ huv hno
    by_contra hne
    obtain ⟨m, rfl⟩ := exists_triangular_of_coeff_jacobiCubeSeries_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨r, rfl⟩ :=
      exists_mul_triangular_of_coeff_expand_ne_zero (by decide) (right_ne_zero_of_mul hne)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at huv
    exact hno (m, r) (by
      simp only [Finset.mem_filter, Finset.mem_product, mem_triangularLeFinset]
      exact ⟨⟨by omega, by omega⟩, huv.2⟩) rfl
  · intro x₁ _ x₂ _ h
    exact Prod.ext (triangular_injective (Prod.mk.inj h).1)
      (triangular_injective (Nat.mul_left_cancel (by decide : 0 < 7) (Prod.mk.inj h).2))
  · intro mr _
    dsimp only [Jℤ]
    rw [coeff_jacobiCubeSeries_triangular, coeff_expand_jacobiCubeSeries_mul, pow_add]; ring

/-- Modulo-$11$ four-fold pentagonal convolution for Ramanujan's tau function:
$\tau(n + 1) \equiv \sum (-1)^{l+m+s+r} \pmod{11}$ over generalized pentagonal quadruples satisfying
$\mathrm{pentagonal}(l) + \mathrm{pentagonal}(m) + 11\,\mathrm{pentagonal}(s) +
11\,\mathrm{pentagonal}(r) = n$. -/
theorem ramanujanTau_succ_modEq_eleven (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ lmsr ∈ ((pentagonalLeFinset n ×ˢ pentagonalLeFinset n) ×ˢ
          (pentagonalLeFinset n ×ˢ pentagonalLeFinset n)).filter
          (fun q ↦ pentagonal q.1.1 + pentagonal q.1.2 +
            11 * pentagonal q.2.1 + 11 * pentagonal q.2.2 = n),
        (Int.negOnePow (lmsr.1.1 + lmsr.1.2 + lmsr.2.1 + lmsr.2.2) : ℤ) [ZMOD 11] := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  set P₁₁ : (ZMod 11)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 11)
  set Pℤ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set Qℤ : ℤ⟦X⟧ := PowerSeries.expand 11 (by decide) Pℤ
  have hP24 : P₁₁ ^ 24 = ((Pℤ * Pℤ) * (Qℤ * Qℤ)).map (Int.castRingHom (ZMod 11)) := by
    calc P₁₁ ^ 24 = P₁₁ ^ 2 * (P₁₁ ^ 11) ^ 2 := by ring
      _ = (P₁₁ * P₁₁) * (PowerSeries.expand 11 (by decide) P₁₁ *
            PowerSeries.expand 11 (by decide) P₁₁) := by
          rw [PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 11), sq, sq]
      _ = ((Pℤ * Pℤ) * (Qℤ * Qℤ)).map (Int.castRingHom (ZMod 11)) := by
          dsimp only [P₁₁, Pℤ, Qℤ]
          simp only [map_mul, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  suffices hZ : ((Pℤ * Pℤ) * (Qℤ * Qℤ)).coeff n =
      ∑ lmsr ∈ ((pentagonalLeFinset n ×ˢ pentagonalLeFinset n) ×ˢ
          (pentagonalLeFinset n ×ˢ pentagonalLeFinset n)).filter
          (fun q ↦ pentagonal q.1.1 + pentagonal q.1.2 +
            11 * pentagonal q.2.1 + 11 * pentagonal q.2.2 = n),
        (Int.negOnePow (lmsr.1.1 + lmsr.1.2 + lmsr.2.1 + lmsr.2.2) : ℤ) by
    refine (ZMod.intCast_eq_intCast_iff _ _ 11).mp ?_
    rw [ramanujanTau_succ_zmod_eq 11 n]
    change (P₁₁ ^ 24).coeff n = _
    rw [hP24, PowerSeries.coeff_map, hZ]
    rfl
  rw [coeff_mul_four_eq_sum_filter_Iic]
  refine sum_eq_of_embed _ _
    (fun q ↦ ((pentagonal q.1.1, pentagonal q.1.2),
      (11 * pentagonal q.2.1, 11 * pentagonal q.2.2))) _ _ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset,
      Finset.mem_Iic] at hq ⊢
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hq.2⟩
  · intro ⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩⟩ hu hno
    by_contra hne
    have h123 : Pℤ.coeff u₁ * Pℤ.coeff u₂ * Qℤ.coeff u₃ ≠ 0 := left_ne_zero_of_mul hne
    have h12 : Pℤ.coeff u₁ * Pℤ.coeff u₂ ≠ 0 := left_ne_zero_of_mul h123
    obtain ⟨l, rfl⟩ :=
      exists_pentagonal_of_coeff_pentagonalSeries_ne_zero (left_ne_zero_of_mul h12)
    obtain ⟨m, rfl⟩ :=
      exists_pentagonal_of_coeff_pentagonalSeries_ne_zero (right_ne_zero_of_mul h12)
    obtain ⟨s, rfl⟩ :=
      exists_mul_pentagonal_of_coeff_expand_ne_zero (by decide) (right_ne_zero_of_mul h123)
    obtain ⟨r, rfl⟩ :=
      exists_mul_pentagonal_of_coeff_expand_ne_zero (by decide) (right_ne_zero_of_mul hne)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hu
    exact hno ((l, m), (s, r)) (by
      simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hu.2⟩) rfl
  · intro q₁ _ q₂ _ h
    exact Prod.ext
      (Prod.ext (pentagonal_injective (Prod.mk.inj (Prod.mk.inj h).1).1)
        (pentagonal_injective (Prod.mk.inj (Prod.mk.inj h).1).2))
      (Prod.ext
        (pentagonal_injective
          (Nat.mul_left_cancel (by decide : 0 < 11) (Prod.mk.inj (Prod.mk.inj h).2).1))
        (pentagonal_injective
          (Nat.mul_left_cancel (by decide : 0 < 11) (Prod.mk.inj (Prod.mk.inj h).2).2)))
  · intro q _
    dsimp only [Pℤ, Qℤ]
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, coeff_expand_pentagonalSeries_mul,
      coeff_expand_pentagonalSeries_mul, Int.cast_id, Int.cast_id]
    simp only [Int.negOnePow_add, Units.val_mul]

/-! ### 5. Modulo $13$, $17$, and $19$: Counterexamples at $n = 1$ and Repaired Congruences -/

private lemma filter_prime_pentagonal_add_eq_one {p : ℕ} (hp : 2 ≤ p) :
    (pentagonalLeFinset 1 ×ˢ Finset.Iic 1).filter (fun rs ↦ p * pentagonal rs.1 + rs.2 = 1) =
      {(0, 1)} := by
  ext ⟨r, s⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset, Finset.mem_Iic,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hsum⟩
    have hp0 : pentagonal r = 0 := by
      rcases eq_or_ne (pentagonal r) 0 with h0 | hne
      · exact h0
      · have := Nat.mul_le_mul hp (Nat.pos_of_ne_zero hne); omega
    rw [hp0, mul_zero, zero_add] at hsum
    exact ⟨pentagonal_injective (by simpa [pentagonal_def] using hp0), hsum⟩
  · rintro ⟨rfl, rfl⟩
    have hp0 : pentagonal 0 = 0 := by simp [pentagonal_def]
    simp [hp0]

private lemma not_ramanujanTau_succ_modEq_prime_unshifted {p : ℕ} (hp : 2 ≤ p)
    (hndvd : ¬ ((p : ℤ) ∣ 25)) (k : ℤ) :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ModularForm.ramanujanTau (n + 1) ≡
        ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
            (fun rs ↦ p * pentagonal rs.1 + rs.2 = n),
          Int.negOnePow rs.1 * tauGen k rs.2 [ZMOD (p : ℤ)] := by
  intro h
  have h1 := h 1 (le_refl 1)
  rw [filter_prime_pentagonal_add_eq_one hp, Finset.sum_singleton, Int.negOnePow_zero,
    Units.val_one, one_mul, tauGen_one, show 1 + 1 = 2 from rfl, ModularForm.ramanujanTau_two,
    Int.modEq_iff_dvd] at h1
  exact hndvd (by simpa using h1)

/-- Disproof at $n = 1$ of the unshifted modulo-$13$ statement writing $\tau_{11}(s)$ instead of
$\tau_{11}(s + 1)$: at $n = 1$, $\tau(2) = -24$ while the unshifted sum equals $1$, and
$13 \nmid 25$. -/
theorem not_ramanujanTau_succ_modEq_thirteen_unshifted :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ModularForm.ramanujanTau (n + 1) ≡
        ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
            (fun rs ↦ 13 * pentagonal rs.1 + rs.2 = n),
          Int.negOnePow rs.1 * tauGen 11 rs.2 [ZMOD 13] :=
  not_ramanujanTau_succ_modEq_prime_unshifted (p := 13) (by decide) (by norm_num) 11

/-- Disproof at $n = 1$ of the unshifted modulo-$17$ statement writing $\tau_7(s)$ instead of
$\tau_7(s + 1)$: at $n = 1$, $\tau(2) = -24$ while the unshifted sum equals $1$, and
$17 \nmid 25$. -/
theorem not_ramanujanTau_succ_modEq_seventeen_unshifted :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ModularForm.ramanujanTau (n + 1) ≡
        ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
            (fun rs ↦ 17 * pentagonal rs.1 + rs.2 = n),
          Int.negOnePow rs.1 * tauGen 7 rs.2 [ZMOD 17] :=
  not_ramanujanTau_succ_modEq_prime_unshifted (p := 17) (by decide) (by norm_num) 7

/-- Disproof at $n = 1$ of the unshifted modulo-$19$ statement writing $\tau_5(s)$ instead of
$\tau_5(s + 1)$: at $n = 1$, $\tau(2) = -24$ while the unshifted sum equals $1$, and
$19 \nmid 25$. -/
theorem not_ramanujanTau_succ_modEq_nineteen_unshifted :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ModularForm.ramanujanTau (n + 1) ≡
        ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
            (fun rs ↦ 19 * pentagonal rs.1 + rs.2 = n),
          Int.negOnePow rs.1 * tauGen 5 rs.2 [ZMOD 19] :=
  not_ramanujanTau_succ_modEq_prime_unshifted (p := 19) (by decide) (by norm_num) 5

private lemma ramanujanTau_succ_modEq_prime_complement {p k : ℕ} [Fact p.Prime]
    (hpk : p + k = 24) (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
          (fun rs ↦ p * pentagonal rs.1 + rs.2 = n),
        Int.negOnePow rs.1 * tauGen (k : ℤ) (rs.2 + 1) [ZMOD (p : ℤ)] := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set Pp : (ZMod p)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod p)
  set Qℤ : ℤ⟦X⟧ := PowerSeries.expand p hp0 (PowerSeries.pentagonalSeries ℤ)
  have hP24 : Pp ^ 24 = (Qℤ * tauGenUnitSeries (k : ℤ)).map (Int.castRingHom (ZMod p)) := by
    rw [← hpk, pow_add, PowerSeries.pentagonalSeries_pow_prime_zmod (Fact.out : p.Prime),
      tauGenUnitSeries_natCast, map_mul, PowerSeries.map_expand, map_pow,
      PowerSeries.map_pentagonalSeries]
  suffices hZ : (Qℤ * tauGenUnitSeries (k : ℤ)).coeff n =
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
          (fun rs ↦ p * pentagonal rs.1 + rs.2 = n),
        Int.negOnePow rs.1 * tauGen (k : ℤ) (rs.2 + 1) by
    refine (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_
    rw [ramanujanTau_succ_zmod_eq p n]
    change (Pp ^ 24).coeff n = _
    rw [hP24, PowerSeries.coeff_map, hZ]
    rfl
  rw [coeff_mul_eq_sum_filter_Iic]
  refine sum_eq_of_embed _ _ (fun rs ↦ (p * pentagonal rs.1, rs.2)) _ _ ?_ ?_ ?_ ?_
  · intro rs hrs
    simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset,
      Finset.mem_Iic] at hrs ⊢
    exact ⟨⟨by omega, hrs.1.2⟩, hrs.2⟩
  · intro ⟨u, v⟩ huv hno
    by_contra hne
    obtain ⟨r, rfl⟩ :=
      exists_mul_pentagonal_of_coeff_expand_ne_zero hp0 (left_ne_zero_of_mul hne)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at huv
    have hpr_le : pentagonal r ≤ n := by
      have := Nat.mul_le_mul_right (pentagonal r) hp_pos; omega
    exact hno (r, v) (by
      simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset, Finset.mem_Iic]
      exact ⟨⟨hpr_le, huv.1.2⟩, huv.2⟩) rfl
  · intro x₁ _ x₂ _ h
    exact Prod.ext (pentagonal_injective (Nat.mul_left_cancel hp_pos (Prod.mk.inj h).1))
      (Prod.mk.inj h).2
  · intro rs _
    dsimp only [Qℤ]; rw [coeff_expand_pentagonalSeries_mul, ← tauGen_succ]

private lemma sum_tauGen_succ_eq_sum_shifted {p : ℕ} (hp : 1 ≤ p) (k : ℤ) (n : ℕ) :
    ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
        (fun rs ↦ p * pentagonal rs.1 + rs.2 = n),
      (Int.negOnePow rs.1 : ℤ) * tauGen k (rs.2 + 1) =
    ∑ rs ∈ (pentagonalLeFinset (n + 1) ×ˢ Finset.Iic (n + 1)).filter
        (fun rs ↦ p * pentagonal rs.1 + rs.2 = n + 1),
      (Int.negOnePow rs.1 : ℤ) * tauGen k rs.2 := by
  symm
  refine sum_eq_of_embed _ _ (fun rs ↦ (rs.1, rs.2 + 1)) _ _ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro rs hrs
    simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset,
      Finset.mem_Iic] at hrs ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro ⟨r, s⟩ huv hno
    rcases s with _ | s'
    · rw [tauGen_zero, mul_zero]
    · exfalso
      simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset,
        Finset.mem_Iic] at huv
      have hr_le : pentagonal r ≤ n := by
        have := Nat.mul_le_mul_right (pentagonal r) hp; omega
      exact hno (r, s') (by
        simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset, Finset.mem_Iic]
        exact ⟨⟨hr_le, by omega⟩, by omega⟩) rfl
  · intro x₁ _ x₂ _ h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)

/-- Repaired modulo-$13$ congruence for Ramanujan's tau function:
$\tau(n + 1) \equiv \sum_{13\,\mathrm{pentagonal}(r) + s = n} (-1)^r \tau_{11}(s + 1) \pmod{13}$. -/
theorem ramanujanTau_succ_modEq_thirteen (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
          (fun rs ↦ 13 * pentagonal rs.1 + rs.2 = n),
        Int.negOnePow rs.1 * tauGen 11 (rs.2 + 1) [ZMOD 13] := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ramanujanTau_succ_modEq_prime_complement (p := 13) (k := 11) (by decide) n

/-- Equivalent $(n + 1)$-sum formulation of the modulo-$13$ congruence for $\tau(n + 1)$:
$\tau(n + 1) \equiv \sum_{13\,\mathrm{pentagonal}(r) + s = n + 1} (-1)^r \tau_{11}(s) \pmod{13}$. -/
theorem ramanujanTau_succ_modEq_thirteen_shifted_sum (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset (n + 1) ×ˢ Finset.Iic (n + 1)).filter
          (fun rs ↦ 13 * pentagonal rs.1 + rs.2 = n + 1),
        Int.negOnePow rs.1 * tauGen 11 rs.2 [ZMOD 13] := by
  rw [← sum_tauGen_succ_eq_sum_shifted (by decide : 1 ≤ 13) 11 n]
  exact ramanujanTau_succ_modEq_thirteen n

/-- Repaired modulo-$17$ congruence for Ramanujan's tau function:
$\tau(n + 1) \equiv \sum_{17\,\mathrm{pentagonal}(r) + s = n} (-1)^r \tau_7(s + 1) \pmod{17}$. -/
theorem ramanujanTau_succ_modEq_seventeen (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
          (fun rs ↦ 17 * pentagonal rs.1 + rs.2 = n),
        Int.negOnePow rs.1 * tauGen 7 (rs.2 + 1) [ZMOD 17] := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ramanujanTau_succ_modEq_prime_complement (p := 17) (k := 7) (by decide) n

/-- Equivalent $(n + 1)$-sum formulation of the modulo-$17$ congruence for $\tau(n + 1)$:
$\tau(n + 1) \equiv \sum_{17\,\mathrm{pentagonal}(r) + s = n + 1} (-1)^r \tau_7(s) \pmod{17}$. -/
theorem ramanujanTau_succ_modEq_seventeen_shifted_sum (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset (n + 1) ×ˢ Finset.Iic (n + 1)).filter
          (fun rs ↦ 17 * pentagonal rs.1 + rs.2 = n + 1),
        Int.negOnePow rs.1 * tauGen 7 rs.2 [ZMOD 17] := by
  rw [← sum_tauGen_succ_eq_sum_shifted (by decide : 1 ≤ 17) 7 n]
  exact ramanujanTau_succ_modEq_seventeen n

/-- Repaired modulo-$19$ congruence for Ramanujan's tau function:
$\tau(n + 1) \equiv \sum_{19\,\mathrm{pentagonal}(r) + s = n} (-1)^r \tau_5(s + 1) \pmod{19}$. -/
theorem ramanujanTau_succ_modEq_nineteen (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ Finset.Iic n).filter
          (fun rs ↦ 19 * pentagonal rs.1 + rs.2 = n),
        Int.negOnePow rs.1 * tauGen 5 (rs.2 + 1) [ZMOD 19] := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact ramanujanTau_succ_modEq_prime_complement (p := 19) (k := 5) (by decide) n

/-- Equivalent $(n + 1)$-sum formulation of the modulo-$19$ congruence for $\tau(n + 1)$:
$\tau(n + 1) \equiv \sum_{19\,\mathrm{pentagonal}(r) + s = n + 1} (-1)^r \tau_5(s) \pmod{19}$. -/
theorem ramanujanTau_succ_modEq_nineteen_shifted_sum (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset (n + 1) ×ˢ Finset.Iic (n + 1)).filter
          (fun rs ↦ 19 * pentagonal rs.1 + rs.2 = n + 1),
        Int.negOnePow rs.1 * tauGen 5 rs.2 [ZMOD 19] := by
  rw [← sum_tauGen_succ_eq_sum_shifted (by decide : 1 ≤ 19) 5 n]
  exact ramanujanTau_succ_modEq_nineteen n

/-! ### 6. Congruences for $\tau(n + 1)$ Modulo $23$ and $25$ -/

/-- Modulo-$23$ generalized pentagonal convolution for Ramanujan's tau function:
$\tau(n + 1) \equiv \sum_{\mathrm{pentagonal}(r) + 23\,\mathrm{pentagonal}(s) = n} (-1)^{r+s}
\pmod{23}$. -/
theorem ramanujanTau_succ_modEq_twentyThree (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ pentagonal rs.1 + 23 * pentagonal rs.2 = n),
        (Int.negOnePow (rs.1 + rs.2) : ℤ) [ZMOD 23] := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  set P₂₃ : (ZMod 23)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 23)
  set Pℤ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set Qℤ : ℤ⟦X⟧ := PowerSeries.expand 23 (by decide) Pℤ
  have hP24 : P₂₃ ^ 24 = (Pℤ * Qℤ).map (Int.castRingHom (ZMod 23)) := by
    calc P₂₃ ^ 24 = P₂₃ * P₂₃ ^ 23 := by ring
      _ = P₂₃ * PowerSeries.expand 23 (by decide) P₂₃ := by
          rw [PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 23)]
      _ = (Pℤ * Qℤ).map (Int.castRingHom (ZMod 23)) := by
          dsimp only [P₂₃, Pℤ, Qℤ]
          simp only [map_mul, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  suffices hZ : (Pℤ * Qℤ).coeff n =
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ pentagonal rs.1 + 23 * pentagonal rs.2 = n),
        (Int.negOnePow (rs.1 + rs.2) : ℤ) by
    refine (ZMod.intCast_eq_intCast_iff _ _ 23).mp ?_
    rw [ramanujanTau_succ_zmod_eq 23 n]
    change (P₂₃ ^ 24).coeff n = _
    rw [hP24, PowerSeries.coeff_map, hZ]
    rfl
  rw [coeff_mul_eq_sum_filter_Iic]
  refine sum_eq_of_embed _ _ (fun rs ↦ (pentagonal rs.1, 23 * pentagonal rs.2)) _ _ ?_ ?_ ?_ ?_
  · intro rs hrs
    simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset,
      Finset.mem_Iic] at hrs ⊢
    exact ⟨⟨by omega, by omega⟩, hrs.2⟩
  · intro ⟨u, v⟩ huv hno
    by_contra hne
    obtain ⟨r, rfl⟩ :=
      exists_pentagonal_of_coeff_pentagonalSeries_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨s, rfl⟩ :=
      exists_mul_pentagonal_of_coeff_expand_ne_zero (by decide) (right_ne_zero_of_mul hne)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at huv
    exact hno (r, s) (by
      simp only [Finset.mem_filter, Finset.mem_product, mem_pentagonalLeFinset]
      exact ⟨⟨by omega, by omega⟩, huv.2⟩) rfl
  · intro x₁ _ x₂ _ h
    exact Prod.ext (pentagonal_injective (Prod.mk.inj h).1)
      (pentagonal_injective (Nat.mul_left_cancel (by decide : 0 < 23) (Prod.mk.inj h).2))
  · intro rs _
    dsimp only [Pℤ, Qℤ]
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, coeff_expand_pentagonalSeries_mul,
      Int.cast_id, Int.negOnePow_add, Units.val_mul]

private lemma pentagonalSeries_pow_twentyFive_zmod :
    (PowerSeries.pentagonalSeries (ZMod 25)) ^ 25 =
      (PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 25))) ^ 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set Pℤ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set E₅ : ℤ⟦X⟧ := PowerSeries.expand 5 (by decide) Pℤ
  have hdvd : ∀ m : ℕ, (5 : ℤ) ∣ (Pℤ ^ 5 - E₅).coeff m := fun m ↦ by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
    have hm5 : ((Pℤ ^ 5 - E₅).map (Int.castRingHom (ZMod 5))).coeff m = 0 := by
      rw [map_sub, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
        PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 5),
        sub_self, map_zero]
    rw [PowerSeries.coeff_map] at hm5
    exact hm5
  let H : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ (Pℤ ^ 5 - E₅).coeff m / 5
  have hH : Pℤ ^ 5 = E₅ + 5 * H := by
    have hsub : 5 * H = Pℤ ^ 5 - E₅ := by
      ext m; rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mk]
      exact Int.mul_ediv_cancel' (hdvd m)
    linear_combination -hsub
  have h25Z : Pℤ ^ 25 =
      E₅ ^ 5 + 25 * (E₅ ^ 4 * H + 10 * E₅ ^ 3 * H ^ 2 + 50 * E₅ ^ 2 * H ^ 3 +
        125 * E₅ * H ^ 4 + 125 * H ^ 5) := by
    calc Pℤ ^ 25 = (Pℤ ^ 5) ^ 5 := by ring
      _ = (E₅ + 5 * H) ^ 5 := by rw [hH]
      _ = E₅ ^ 5 + 25 * (E₅ ^ 4 * H + 10 * E₅ ^ 3 * H ^ 2 + 50 * E₅ ^ 2 * H ^ 3 +
            125 * E₅ * H ^ 4 + 125 * H ^ 5) := by ring
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod 25))) h25Z
  have h25_0 : (25 : (ZMod 25)⟦X⟧) = 0 := eq_zero_zmod_ps 25 (by decide)
  simpa only [Pℤ, E₅, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries, h25_0, zero_mul, add_zero] using hmap

/-- Modulo-$25$ joint convolution for Ramanujan's tau function combining $5$-regular partitions,
triangular numbers, and generalized pentagonal numbers:
$\tau(n + 1) \equiv \sum_{r + 5 s(s+1)/2 + 5\,\mathrm{pentagonal}(t) = n}
(-1)^{s+t} (2s + 1) R_5(r) \pmod{25}$. -/
theorem ramanujanTau_succ_modEq_twentyFive (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡
      ∑ rst ∈ ((Finset.Iic n ×ˢ triangularLeFinset n) ×ˢ pentagonalLeFinset n).filter
          (fun q ↦ q.1.1 + 5 * triangular q.1.2 + 5 * pentagonal q.2 = n),
        (-1 : ℤ) ^ rst.1.2 * Int.negOnePow rst.2 * (2 * (rst.1.2 : ℤ) + 1) *
          (Nat.Partition.regularPartitionCount 5 rst.1.1 : ℤ) [ZMOD 25] := by
  set P₂₅ : (ZMod 25)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 25)
  set R₅ℤ : ℤ⟦X⟧ := Nat.Partition.regularPartitionSeries ℤ 5
  set J₅ℤ : ℤ⟦X⟧ := PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries ℤ)
  set P₅ℤ : ℤ⟦X⟧ := PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ)
  have hP24 : P₂₅ ^ 24 = ((R₅ℤ * J₅ℤ) * P₅ℤ).map (Int.castRingHom (ZMod 25)) := by
    have hmul : P₂₅ ^ 24 * P₂₅ =
        (Nat.Partition.regularPartitionSeries (ZMod 25) 5 *
          (PowerSeries.expand 5 (by decide) P₂₅) ^ 4) * P₂₅ := by
      calc P₂₅ ^ 24 * P₂₅ = P₂₅ ^ 25 := by ring
        _ = (PowerSeries.expand 5 (by decide) P₂₅) ^ 4 *
              PowerSeries.expand 5 (by decide) P₂₅ := by
            rw [pentagonalSeries_pow_twentyFive_zmod]; ring
        _ = (Nat.Partition.regularPartitionSeries (ZMod 25) 5 *
              (PowerSeries.expand 5 (by decide) P₂₅) ^ 4) * P₂₅ := by
            rw [← Nat.Partition.regularPartitionSeries_mul_pentagonalSeries (ZMod 25) (by decide)]
            ring
    have hcancel := (PowerSeries.isUnit_pentagonalSeries (ZMod 25)).mul_right_cancel hmul
    rw [hcancel]
    have hexp4 : (PowerSeries.expand 5 (by decide) P₂₅) ^ 4 =
        PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 25)) *
          PowerSeries.expand 5 (by decide) P₂₅ := by
      calc (PowerSeries.expand 5 (by decide) P₂₅) ^ 4 =
            (PowerSeries.expand 5 (by decide) P₂₅) ^ 3 *
              PowerSeries.expand 5 (by decide) P₂₅ := by ring
        _ = PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 25)) *
              PowerSeries.expand 5 (by decide) P₂₅ := by
            rw [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
    rw [hexp4]
    dsimp only [P₂₅, R₅ℤ, J₅ℤ, P₅ℤ]
    simp only [map_mul, Nat.Partition.map_regularPartitionSeries, PowerSeries.map_expand,
      map_jacobiCubeSeries_intCast, PowerSeries.map_pentagonalSeries, mul_assoc]
  suffices hZ : ((R₅ℤ * J₅ℤ) * P₅ℤ).coeff n =
      ∑ rst ∈ ((Finset.Iic n ×ˢ triangularLeFinset n) ×ˢ pentagonalLeFinset n).filter
          (fun q ↦ q.1.1 + 5 * triangular q.1.2 + 5 * pentagonal q.2 = n),
        (-1 : ℤ) ^ rst.1.2 * Int.negOnePow rst.2 * (2 * (rst.1.2 : ℤ) + 1) *
          (Nat.Partition.regularPartitionCount 5 rst.1.1 : ℤ) by
    refine (ZMod.intCast_eq_intCast_iff _ _ 25).mp ?_
    rw [ramanujanTau_succ_zmod_eq 25 n]
    change (P₂₅ ^ 24).coeff n = _
    rw [hP24, PowerSeries.coeff_map, hZ]
    rfl
  rw [coeff_mul_three_eq_sum_filter_Iic]
  refine sum_eq_of_embed _ _ (fun q ↦ ((q.1.1, 5 * triangular q.1.2), 5 * pentagonal q.2)) _ _
    ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, mem_triangularLeFinset,
      mem_pentagonalLeFinset, Finset.mem_Iic] at hq ⊢
    exact ⟨⟨⟨hq.1.1.1, by omega⟩, by omega⟩, hq.2⟩
  · intro ⟨⟨u₁, u₂⟩, u₃⟩ hu hno
    by_contra hne
    have h12 : R₅ℤ.coeff u₁ * J₅ℤ.coeff u₂ ≠ 0 := left_ne_zero_of_mul hne
    obtain ⟨s, rfl⟩ :=
      exists_mul_triangular_of_coeff_expand_ne_zero (by decide) (right_ne_zero_of_mul h12)
    obtain ⟨t, rfl⟩ :=
      exists_mul_pentagonal_of_coeff_expand_ne_zero (by decide) (right_ne_zero_of_mul hne)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hu
    exact hno ((u₁, s), t) (by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, mem_triangularLeFinset,
        mem_pentagonalLeFinset]
      exact ⟨⟨⟨hu.1.1.1, by omega⟩, by omega⟩, hu.2⟩) rfl
  · intro q₁ _ q₂ _ h
    exact Prod.ext
      (Prod.ext (congrArg (fun x ↦ x.1.1) h)
        (triangular_injective
          (Nat.mul_left_cancel (by decide : 0 < 5) (congrArg (fun x ↦ x.1.2) h))))
      (pentagonal_injective (Nat.mul_left_cancel (by decide : 0 < 5) (congrArg Prod.snd h)))
  · intro q _
    dsimp only [R₅ℤ, J₅ℤ, P₅ℤ]
    rw [Nat.Partition.coeff_regularPartitionSeries, coeff_expand_jacobiCubeSeries_mul,
      coeff_expand_pentagonalSeries_mul]
    ring

/-! ### 7. Recursive Modulo-$3$ Congruences for $R_9(n)$ -/

/-- Recursive modulo-$3$ congruence for the $9$-regular partition function:
$R_9(4n + 1) \equiv R_9(n) \pmod{3}$ for every $n \in \mathbb{N}$. -/
theorem regularPartitionCount_nine_four_mul_add_one (n : ℕ) :
    Nat.Partition.regularPartitionCount 9 (4 * n + 1) ≡
      Nat.Partition.regularPartitionCount 9 n [MOD 3] := by
  rw [← Int.natCast_modEq_iff]
  have h1 := ramanujanTau_succ_modEq_three (3 * (4 * n + 1))
  rw [ite_eq_left (dvd_mul_right 3 _), Nat.mul_div_cancel_left _ (by decide : 0 < 3),
    show 3 * (4 * n + 1) + 1 = 4 * (3 * n + 1) by ring] at h1
  have h2 := ramanujanTau_four_mul_modEq_three (3 * n + 1)
  have h3 := ramanujanTau_succ_modEq_three (3 * n)
  rw [ite_eq_left (dvd_mul_right 3 n), Nat.mul_div_cancel_left n (by decide : 0 < 3)] at h3
  exact h1.symm.trans (h2.trans h3)

private lemma exists_four_pow_eq_three_mul_add_one (k : ℕ) :
    ∃ m : ℕ, 4 ^ k = 3 * m + 1 := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih => obtain ⟨m, hm⟩ := ih; exact ⟨4 * m + 1, by rw [pow_succ', hm]; ring⟩

private lemma four_pow_succ_sub_one_div_three (k : ℕ) :
    (4 ^ (k + 1) - 1) / 3 = 4 * ((4 ^ k - 1) / 3) + 1 := by
  obtain ⟨m, hm⟩ := exists_four_pow_eq_three_mul_add_one k
  have hm1 : 4 ^ (k + 1) = 3 * (4 * m + 1) + 1 := by rw [pow_succ', hm]; ring
  rw [hm, hm1]; omega

/-- Closed-form modulo-$3$ congruence along the affine iteration $a_{s} = 4 a_{s-1} + 1$ ($a_1 = r$)
for $9$-regular partitions: for all integers $r \ge 1$ and $s \ge 1$,
$R_9\bigl((r - 1) 4^{s-1} + (4^s - 1)/3\bigr) \equiv R_9(r) \pmod{3}$. -/
theorem regularPartitionCount_nine_geom_recurrence {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nat.Partition.regularPartitionCount 9 ((r - 1) * 4 ^ (s - 1) + (4 ^ s - 1) / 3) ≡
      Nat.Partition.regularPartitionCount 9 r [MOD 3] := by
  induction s, hs using Nat.le_induction with
  | base =>
    have hbase : (r - 1) * 4 ^ (1 - 1) + (4 ^ 1 - 1) / 3 = r := by
      simpa using Nat.sub_add_cancel hr
    rw [hbase]
  | succ k hk ih =>
    have hstep : (r - 1) * 4 ^ (k + 1 - 1) + (4 ^ (k + 1) - 1) / 3 =
        4 * ((r - 1) * 4 ^ (k - 1) + (4 ^ k - 1) / 3) + 1 := by
      have hk_pow : 4 ^ k = 4 * 4 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [Nat.add_sub_cancel, four_pow_succ_sub_one_div_three, hk_pow]; ring
    rw [hstep]
    exact (regularPartitionCount_nine_four_mul_add_one _).trans ih

/-- Value of the $9$-regular partition function at $1$: $R_9(1) = 1$. -/
theorem regularPartitionCount_nine_one : Nat.Partition.regularPartitionCount 9 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1)
    (Nat.Partition.regularPartitionSeries_mul_pentagonalSeries ℤ (l := 9) (by decide))
  rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by decide), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.Partition.coeff_regularPartitionSeries, ← eulerOmega_def] at h
  norm_num [eulerOmega_zero, eulerOmega_one] at h
  exact Nat.cast_injective (R := ℤ) (by omega)

/-- Value of the $9$-regular partition function at $2$: $R_9(2) = 2$. -/
theorem regularPartitionCount_nine_two : Nat.Partition.regularPartitionCount 9 2 = 2 := by
  have h := congrArg (PowerSeries.coeff 2)
    (Nat.Partition.regularPartitionSeries_mul_pentagonalSeries ℤ (l := 9) (by decide))
  rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by decide), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.Partition.coeff_regularPartitionSeries, ← eulerOmega_def,
    regularPartitionCount_nine_one] at h
  norm_num [eulerOmega_zero, eulerOmega_one, eulerOmega_two] at h
  exact Nat.cast_injective (R := ℤ) (by omega)

/-- Value of the $9$-regular partition function at $3$: $R_9(3) = 3$. -/
theorem regularPartitionCount_nine_three : Nat.Partition.regularPartitionCount 9 3 = 3 := by
  have h := congrArg (PowerSeries.coeff 3)
    (Nat.Partition.regularPartitionSeries_mul_pentagonalSeries ℤ (l := 9) (by decide))
  rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by decide), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.Partition.coeff_regularPartitionSeries, ← eulerOmega_def,
    regularPartitionCount_nine_one, regularPartitionCount_nine_two] at h
  norm_num [eulerOmega_zero, eulerOmega_one, eulerOmega_two, eulerOmega_three] at h
  exact Nat.cast_injective (R := ℤ) (by omega)

/-- Specialization of the $R_9$ geometric-progression congruence at $r = 1$:
for every $s \ge 1$, $R_9\bigl((4^s - 1)/3\bigr) \equiv 1 \pmod{3}$. -/
theorem regularPartitionCount_nine_geom_one {s : ℕ} (hs : 1 ≤ s) :
    Nat.Partition.regularPartitionCount 9 ((4 ^ s - 1) / 3) ≡ 1 [MOD 3] := by
  simpa [regularPartitionCount_nine_one] using
    regularPartitionCount_nine_geom_recurrence (le_refl 1) hs

/-- Specialization of the $R_9$ geometric-progression congruence at $r = 2$:
for every $s \ge 1$, $R_9\bigl(4^{s-1} + (4^s - 1)/3\bigr) \equiv 2 \pmod{3}$. -/
theorem regularPartitionCount_nine_geom_two {s : ℕ} (hs : 1 ≤ s) :
    Nat.Partition.regularPartitionCount 9 (4 ^ (s - 1) + (4 ^ s - 1) / 3) ≡ 2 [MOD 3] := by
  simpa [regularPartitionCount_nine_two] using
    regularPartitionCount_nine_geom_recurrence (by decide : 1 ≤ 2) hs

/-- Specialization of the $R_9$ geometric-progression congruence at $r = 3$:
for every $s \ge 1$, $R_9\bigl(2 \cdot 4^{s-1} + (4^s - 1)/3\bigr) \equiv 0 \pmod{3}$. -/
theorem regularPartitionCount_nine_geom_three {s : ℕ} (hs : 1 ≤ s) :
    Nat.Partition.regularPartitionCount 9 (2 * 4 ^ (s - 1) + (4 ^ s - 1) / 3) ≡ 0 [MOD 3] := by
  have h := regularPartitionCount_nine_geom_recurrence (by decide : 1 ≤ 3) hs
  rw [show 3 - 1 = 2 from rfl, regularPartitionCount_nine_three] at h
  exact h.trans (by decide : 3 ≡ 0 [MOD 3])

end Papers.arxiv_2509_26559
