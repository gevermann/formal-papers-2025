module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, "Stochastic
   Diagonal Estimation Based on Matrix Quadratic Form Oracles", arXiv:2506.15360,
   https://arxiv.org/abs/2506.15360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15360.GaussianMoments
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Quadratic Form Expectations and Fourth-Order Gaussian Moments

Formalization of the unbiasedness identity `\label{eq:E}` and Appendix C (`\label{eq:uAu}` through
`\label{lem:3a}`) from Ye and Chang (`arXiv:2506.15360`), proved unconditionally under standard
Lean axioms via `IsStdGaussianVec.integral_prod_pow`:

- Quadratic form `quadForm A u = ∑ i, ∑ j, A i j * u i * u j` (`= dotProduct u (A.mulVec u)`).
- First-order expectations: $\mathbb{E}[u^\top A u] = \mathrm{tr}(A)$,
  $\mathbb{E}[(u^\top A u) u_p^2] = \mathrm{tr}(A) + 2 A_{p,p}$, and
  $\frac{1}{2}\mathbb{E}[(u^\top A u) u_p^2 - u^\top A u] = A_{p,p}$.
- Diagonal/off-diagonal orthogonal decomposition.
- Diagonal second-moment identities.
- Off-diagonal second-moment identities.
- Exact fourth-order moments $\mathbb{E}[((u^\top A u) u_p^n)^2]$ for $n = 0, 1, 2$
  (`\label{lem:3a}`, equations `\label{eq:a}`).

## Main declarations
- `Papers.arxiv_2506_15360.quadForm`
- `Papers.arxiv_2506_15360.integral_quadForm`
- `Papers.arxiv_2506_15360.integral_quadForm_mul_coord_sq`
- `Papers.arxiv_2506_15360.integral_half_quadForm_mul_coord_sq_sub`
- `Papers.arxiv_2506_15360.integral_quadForm_mul_coord_pow_sq_decomp`
- `Papers.arxiv_2506_15360.integral_quadForm_sq`
- `Papers.arxiv_2506_15360.integral_quadForm_mul_coord_sq_n1`
- `Papers.arxiv_2506_15360.integral_quadForm_mul_coord_sq_n2`
-/

public section

namespace Papers.arxiv_2506_15360

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal

/-- Real matrix quadratic form $u^\top A u = \sum_{i,j} A_{i,j} u_i u_j$. -/
@[expose] def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * u i * u j

theorem quadForm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    quadForm A = fun u ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * u i * u j :=
  rfl

@[simp]
theorem quadForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    quadForm A u = ∑ i : Fin d, ∑ j : Fin d, A i j * u i * u j :=
  rfl

theorem quadForm_eq_dotProduct_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    quadForm A u = dotProduct u (A.mulVec u) := by
  simp only [quadForm_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Private Monomial, Bochner-Sum & Finset Helpers -/

private def singleIdx {d : ℕ} (i : Fin d) (m : ℕ) : Fin d → ℕ :=
  fun k ↦ if k = i then m else 0

private def monom {d : ℕ} (u : Fin d → ℝ) (e : Fin d → ℕ) : ℝ :=
  ∏ k : Fin d, u k ^ e k

private theorem monom_single {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (m : ℕ) :
    monom x (singleIdx i m) = x i ^ m := by
  unfold monom
  rw [Finset.prod_eq_single i]
  · simp [singleIdx]
  · intro k _ hki; simp [singleIdx, hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem monom_add {d : ℕ} (x : Fin d → ℝ) (e₁ e₂ : Fin d → ℕ) :
    monom x (e₁ + e₂) = monom x e₁ * monom x e₂ := by
  unfold monom
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ by simp [pow_add]

private theorem sum_congr_eq {α : Type*} (s : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) :
    (∑ x ∈ s, f x) = ∑ x ∈ s, g x :=
  Finset.sum_congr rfl h

private theorem finset_sum_mul_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) :
    (∑ x ∈ s, f x) * (∑ y ∈ t, g y) = ∑ x ∈ s, ∑ y ∈ t, f x * g y := by
  rw [Finset.sum_mul]
  exact sum_congr_eq s fun x _ ↦ Finset.mul_sum t g (f x)

private theorem finset_sum2_mul_sum2 {α β γ δ : Type*}
    (s₁ : Finset α) (s₂ : α → Finset β) (t₁ : Finset γ) (t₂ : γ → Finset δ)
    (f : α → β → ℝ) (g : γ → δ → ℝ) :
    (∑ x ∈ s₁, ∑ y ∈ s₂ x, f x y) * (∑ z ∈ t₁, ∑ w ∈ t₂ z, g z w) =
      ∑ x ∈ s₁, ∑ y ∈ s₂ x, ∑ z ∈ t₁, ∑ w ∈ t₂ z, f x y * g z w := by
  rw [finset_sum_mul_sum]
  refine sum_congr_eq s₁ fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr_eq t₁ fun z _ ↦ ?_
  rw [finset_sum_mul_sum]

private theorem integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]; exact h1.add h2

private theorem integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integrable_const_mul_monom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (c : ℝ) (e : Fin d → ℕ) :
    Integrable (fun ω ↦ c * monom (u ω) e) P :=
  (hu.integrable_prod_pow e).const_mul c

private theorem integrable_sum_monom {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (s : Finset ι) (c : ι → ℝ) (e : ι → Fin d → ℕ) :
    Integrable (fun ω ↦ ∑ x ∈ s, c x * monom (u ω) (e x)) P :=
  integrable_finset_sum' s fun x _ ↦ integrable_const_mul_monom hu (c x) (e x)

private theorem integrable_sum_mul_sum_monom {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (e₁ : ι₁ → Fin d → ℕ) (e₂ : ι₂ → Fin d → ℕ) :
    Integrable (fun ω ↦
      (∑ x ∈ s₁, a x * monom (u ω) (e₁ x)) * (∑ y ∈ s₂, b y * monom (u ω) (e₂ y))) P := by
  have heq : (fun ω ↦
      (∑ x ∈ s₁, a x * monom (u ω) (e₁ x)) * (∑ y ∈ s₂, b y * monom (u ω) (e₂ y))) =
      fun ω ↦ ∑ x ∈ s₁, ∑ y ∈ s₂, (a x * b y) * monom (u ω) (e₁ x + e₂ y) := by
    ext ω; rw [finset_sum_mul_sum]
    refine sum_congr_eq s₁ fun x _ ↦ sum_congr_eq s₂ fun y _ ↦ ?_
    rw [monom_add]; ring
  rw [heq]
  exact integrable_finset_sum' s₁ fun x _ ↦ integrable_finset_sum' s₂ fun y _ ↦
    integrable_const_mul_monom hu (a x * b y) (e₁ x + e₂ y)

private theorem integral_monom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (e : Fin d → ℕ) :
    (∫ ω, monom (u ω) e ∂P) = ∏ k : Fin d, ∫ x : ℝ, x ^ e k ∂(gaussianReal 0 1) :=
  hu.integral_prod_pow e

private theorem integral_monom_eq_zero_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    {e : Fin d → ℕ} (hodd : ∃ r : Fin d, Odd (e r)) :
    (∫ ω, monom (u ω) e ∂P) = 0 := by
  rw [integral_monom hu]
  obtain ⟨r, m, hm⟩ := hodd
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  rw [hm, integral_pow_two_mul_add_one_gaussianReal]

private theorem int_g0 : (∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) = 1 := by simp
private theorem int_g2 : (∫ x : ℝ, x ^ (0 + 2) ∂(gaussianReal 0 1)) = 1 := by
  simpa using integral_pow_two_gaussianReal
private theorem int_g2_1 : (∫ x : ℝ, x ^ (2 * 1) ∂(gaussianReal 0 1)) = 1 := by
  simpa using integral_pow_two_gaussianReal
private theorem int_g4 : (∫ x : ℝ, x ^ (0 + 4) ∂(gaussianReal 0 1)) = 3 := by
  simpa using integral_pow_four_gaussianReal
private theorem int_g4_1 : (∫ x : ℝ, x ^ (2 * 1 + 2) ∂(gaussianReal 0 1)) = 3 := by
  simpa using integral_pow_four_gaussianReal
private theorem int_g4_2 : (∫ x : ℝ, x ^ (2 * 2) ∂(gaussianReal 0 1)) = 3 := by
  simpa using integral_pow_four_gaussianReal
private theorem int_g6_1 : (∫ x : ℝ, x ^ (2 * 1 + 4) ∂(gaussianReal 0 1)) = 15 := by
  simpa using integral_pow_six_gaussianReal
private theorem int_g6_2 : (∫ x : ℝ, x ^ (2 * 2 + 2) ∂(gaussianReal 0 1)) = 15 := by
  simpa using integral_pow_six_gaussianReal
private theorem int_g8_2 : (∫ x : ℝ, x ^ (2 * 2 + 4) ∂(gaussianReal 0 1)) = 105 := by
  simpa using integral_pow_eight_gaussianReal

private theorem even_singleIdx_two_mul {d : ℕ} (p r : Fin d) (n : ℕ) :
    Even (singleIdx p (2 * n) r) := by
  unfold singleIdx; split_ifs
  · exact ⟨n, by ring⟩
  · exact ⟨0, rfl⟩

private theorem odd_three_idx {d : ℕ} {i j : Fin d} (hij : i ≠ j) (p : Fin d) (m : ℕ) :
    ∃ r : Fin d, Odd ((singleIdx i 1 + singleIdx j 1 + singleIdx p (2 * m)) r) := by
  refine ⟨i, ?_⟩
  have hi : singleIdx i 1 i = 1 := by simp [singleIdx]
  have hj : singleIdx j 1 i = 0 := by simp [singleIdx, hij]
  simp only [Pi.add_apply, hi, hj, add_zero]
  obtain ⟨k, hk⟩ := even_singleIdx_two_mul p i m; exact ⟨k, by omega⟩

private theorem odd_four_idx_of_ne_pair {d : ℕ} {i j k l : Fin d}
    (hij : i ≠ j) (hne1 : (i, j) ≠ (k, l)) (hne2 : (i, j) ≠ (l, k))
    (p : Fin d) (n : ℕ) :
    ∃ r : Fin d, Odd ((singleIdx i 1 + singleIdx j 1 + singleIdx k 1 +
      singleIdx l 1 + singleIdx p (2 * n)) r) := by
  by_cases hik : i = k
  · have hjl : j ≠ l := fun h ↦ hne1 (Prod.ext hik h)
    refine ⟨j, ?_⟩
    have h1 : singleIdx i 1 j = 0 := by simp [singleIdx, hij.symm]
    have h2 : singleIdx j 1 j = 1 := by simp [singleIdx]
    have h3 : singleIdx k 1 j = 0 := by simp [singleIdx, hik ▸ hij.symm]
    have h4 : singleIdx l 1 j = 0 := by simp [singleIdx, hjl]
    simp only [Pi.add_apply, h1, h2, h3, h4, zero_add, add_zero]
    obtain ⟨m, hm⟩ := even_singleIdx_two_mul p j n; exact ⟨m, by omega⟩
  · by_cases hil : i = l
    · have hjk : j ≠ k := fun h ↦ hne2 (Prod.ext hil h)
      refine ⟨j, ?_⟩
      have h1 : singleIdx i 1 j = 0 := by simp [singleIdx, hij.symm]
      have h2 : singleIdx j 1 j = 1 := by simp [singleIdx]
      have h3 : singleIdx k 1 j = 0 := by simp [singleIdx, hjk]
      have h4 : singleIdx l 1 j = 0 := by simp [singleIdx, hil ▸ hij.symm]
      simp only [Pi.add_apply, h1, h2, h3, h4, zero_add, add_zero]
      obtain ⟨m, hm⟩ := even_singleIdx_two_mul p j n; exact ⟨m, by omega⟩
    · refine ⟨i, ?_⟩
      have h1 : singleIdx i 1 i = 1 := by simp [singleIdx]
      have h2 : singleIdx j 1 i = 0 := by simp [singleIdx, hij]
      have h3 : singleIdx k 1 i = 0 := by simp [singleIdx, hik]
      have h4 : singleIdx l 1 i = 0 := by simp [singleIdx, hil]
      simp only [Pi.add_apply, h1, h2, h3, h4, add_zero]
      obtain ⟨m, hm⟩ := even_singleIdx_two_mul p i n; exact ⟨m, by omega⟩

private theorem prod_gaussian_single {d : ℕ} (a : Fin d) (m : ℕ) :
    (∏ r : Fin d, ∫ x : ℝ, x ^ (singleIdx a m r) ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, x ^ m ∂(gaussianReal 0 1) := by
  rw [Finset.prod_eq_single a]
  · simp [singleIdx]
  · intro r _ hra; simp [singleIdx, hra]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem prod_gaussian_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (m₁ m₂ : ℕ) :
    (∏ r : Fin d, ∫ x : ℝ, x ^ ((singleIdx a m₁ + singleIdx b m₂) r) ∂(gaussianReal 0 1)) =
      (∫ x : ℝ, x ^ m₁ ∂(gaussianReal 0 1)) * (∫ x : ℝ, x ^ m₂ ∂(gaussianReal 0 1)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), ← mul_assoc]
  have ha : (singleIdx a m₁ + singleIdx b m₂) a = m₁ := by simp [singleIdx, hab]
  have hb : (singleIdx a m₁ + singleIdx b m₂) b = m₂ := by simp [singleIdx, hab.symm]
  rw [ha, hb]
  have hrest : (∏ r ∈ (Finset.univ.erase a).erase b,
      ∫ x : ℝ, x ^ ((singleIdx a m₁ + singleIdx b m₂) r) ∂(gaussianReal 0 1)) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
    have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hr0 : (singleIdx a m₁ + singleIdx b m₂) r = 0 := by simp [singleIdx, hra, hrb]
    simp [hr0]
  rw [hrest, mul_one]

private theorem prod_gaussian_triple {d : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (m₁ m₂ m₃ : ℕ) :
    (∏ r : Fin d, ∫ x : ℝ, x ^ ((singleIdx a m₁ + singleIdx b m₂ + singleIdx c m₃) r)
      ∂(gaussianReal 0 1)) =
      (∫ x : ℝ, x ^ m₁ ∂(gaussianReal 0 1)) * (∫ x : ℝ, x ^ m₂ ∂(gaussianReal 0 1)) *
        (∫ x : ℝ, x ^ m₃ ∂(gaussianReal 0 1)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.mul_prod_erase ((Finset.univ.erase a).erase b) _
      (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
    ← mul_assoc, ← mul_assoc]
  have ha : (singleIdx a m₁ + singleIdx b m₂ + singleIdx c m₃) a = m₁ := by
    simp [singleIdx, hab, hac]
  have hb : (singleIdx a m₁ + singleIdx b m₂ + singleIdx c m₃) b = m₂ := by
    simp [singleIdx, hab.symm, hbc]
  have hc : (singleIdx a m₁ + singleIdx b m₂ + singleIdx c m₃) c = m₃ := by
    simp [singleIdx, hac.symm, hbc.symm]
  rw [ha, hb, hc]
  have hrest : (∏ r ∈ ((Finset.univ.erase a).erase b).erase c,
      ∫ x : ℝ, x ^ ((singleIdx a m₁ + singleIdx b m₂ + singleIdx c m₃) r)
        ∂(gaussianReal 0 1)) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrc : r ≠ c := (Finset.mem_erase.mp hr).1
    have hrb : r ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
    have hr0 : (singleIdx a m₁ + singleIdx b m₂ + singleIdx c m₃) r = 0 := by
      simp [singleIdx, hra, hrb, hrc]
    simp [hr0]
  rw [hrest, mul_one]

private theorem integral_sq_sq_pow_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (i j p : Fin d) (n : ℕ) :
    (∫ ω, u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) =
      if i = j then
        if i = p then ∫ x : ℝ, x ^ (2 * n + 4) ∂(gaussianReal 0 1)
        else 3 * ∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)
      else
        if i = p then ∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)
        else if j = p then ∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)
        else ∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1) := by
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p
    · subst hip
      have heq : (fun ω ↦ u ω i ^ 2 * u ω i ^ 2 * u ω i ^ (2 * n)) =
          fun ω ↦ monom (u ω) (singleIdx i (2 * n + 4)) := by
        ext ω; rw [monom_single]; ring
      simp only [↓reduceIte, heq]; rw [integral_monom hu, prod_gaussian_single]
    · have heq : (fun ω ↦ u ω i ^ 2 * u ω i ^ 2 * u ω p ^ (2 * n)) =
          fun ω ↦ monom (u ω) (singleIdx i 4 + singleIdx p (2 * n)) := by
        ext ω; rw [monom_add, monom_single, monom_single]; ring
      simp only [↓reduceIte, hip, heq]
      rw [integral_monom hu, prod_gaussian_pair hip, integral_pow_four_gaussianReal]
  · by_cases hip : i = p
    · subst hip
      have heq : (fun ω ↦ u ω i ^ 2 * u ω j ^ 2 * u ω i ^ (2 * n)) =
          fun ω ↦ monom (u ω) (singleIdx j 2 + singleIdx i (2 * n + 2)) := by
        ext ω; rw [monom_add, monom_single, monom_single]; ring
      simp only [hij, ↓reduceIte, heq]
      rw [integral_monom hu, prod_gaussian_pair (Ne.symm hij),
        integral_pow_two_gaussianReal, one_mul]
    · by_cases hjp : j = p
      · subst hjp
        have heq : (fun ω ↦ u ω i ^ 2 * u ω j ^ 2 * u ω j ^ (2 * n)) =
            fun ω ↦ monom (u ω) (singleIdx i 2 + singleIdx j (2 * n + 2)) := by
          ext ω; rw [monom_add, monom_single, monom_single]; ring
        simp only [hij, ↓reduceIte, heq]
        rw [integral_monom hu, prod_gaussian_pair hij,
          integral_pow_two_gaussianReal, one_mul]
      · have heq : (fun ω ↦ u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) =
            fun ω ↦ monom (u ω) (singleIdx i 2 + singleIdx j 2 + singleIdx p (2 * n)) := by
          ext ω; rw [monom_add, monom_add, monom_single, monom_single, monom_single]
        simp only [hij, hip, hjp, ↓reduceIte, heq]
        rw [integral_monom hu, prod_gaussian_triple hij hip hjp,
          integral_pow_two_gaussianReal, one_mul, one_mul]

private theorem sum_diag_offDiag {d : ℕ} (f : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, f i j) =
      (∑ i : Fin d, f i i) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), f i j := by
  rw [← Finset.sum_add_distrib]
  refine sum_congr_eq Finset.univ fun i _ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ i = j) (f i)]
  congr 1
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact absurd hj hji.symm
  · intro hi; simp at hi

private theorem sum_offDiag_lower_upper {d : ℕ} (f : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), f i j) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j := by
  rw [← Finset.sum_add_distrib]
  refine sum_congr_eq Finset.univ fun i _ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j ↦ i ≠ j)) (fun j ↦ j < i) (f i)]
  refine congrArg₂ (· + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private theorem sum_five_split {d : ℕ} (p : Fin d) (g : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, g i j) =
      g p p + (∑ j ∈ Finset.univ.erase p, g p j) + (∑ i ∈ Finset.univ.erase p, g i p) +
        (∑ i ∈ Finset.univ.erase p, g i i) +
        ∑ i ∈ Finset.univ.erase p, ∑ j ∈ (Finset.univ.erase p).erase i, g i j := by
  set S := Finset.univ.erase p
  have houter : (∑ i : Fin d, ∑ j : Fin d, g i j) =
      (∑ j : Fin d, g p j) + ∑ i ∈ S, ∑ j : Fin d, g i j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hp : (∑ j : Fin d, g p j) = g p p + ∑ j ∈ S, g p j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hinner : (∑ i ∈ S, ∑ j : Fin d, g i j) =
      (∑ i ∈ S, g i p) + (∑ i ∈ S, g i i) + ∑ i ∈ S, ∑ j ∈ S.erase i, g i j := by
    have hstep : ∀ i ∈ S, (∑ j : Fin d, g i j) =
        g i p + (g i i + ∑ j ∈ S.erase i, g i j) := fun i hi ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase S _ hi]
    rw [sum_congr_eq S hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc]
  rw [houter, hp, hinner]; ring

private theorem quadForm_mul_coord_pow_eq_sum_monom {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (p : Fin d) (n : ℕ) :
    quadForm A u * u p ^ n =
      ∑ ij ∈ Finset.univ ×ˢ Finset.univ,
        A ij.1 ij.2 * monom u (singleIdx ij.1 1 + singleIdx ij.2 1 + singleIdx p n) := by
  simp only [quadForm_apply, Finset.sum_mul, Finset.sum_product,
    monom_add, monom_single, pow_one]
  refine sum_congr_eq Finset.univ fun i _ ↦ sum_congr_eq Finset.univ fun j _ ↦ by ring

private theorem diag_sum_eq_sum_monom {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (p : Fin d) (n : ℕ) :
    (∑ i : Fin d, A i i * u i ^ 2 * u p ^ n) =
      ∑ i ∈ Finset.univ, A i i * monom u (singleIdx i 2 + singleIdx p n) := by
  refine sum_congr_eq Finset.univ fun i _ ↦ ?_
  rw [monom_add, monom_single, monom_single]; ring

private theorem triangular_sum_eq_sum_monom {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (p : Fin d) (n : ℕ)
    (rel : Fin d → Fin d → Prop) [DecidableRel rel] :
    (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
      A i j * u i * u j * u p ^ n) =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij ↦ rel ij.1 ij.2),
        A ij.1 ij.2 * monom u (singleIdx ij.1 1 + singleIdx ij.2 1 + singleIdx p n) := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine sum_congr_eq Finset.univ fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine sum_congr_eq Finset.univ fun j _ ↦ ?_
  split_ifs
  · rw [monom_add, monom_add, monom_single, monom_single, monom_single, pow_one, pow_one]; ring
  · rfl

/-! ### Integrability of Quadratic Form Polynomials -/

/-- The quadratic form $u^\top A u$ is integrable under `IsStdGaussianVec`. -/
theorem integrable_quadForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun ω ↦ quadForm A (u ω)) P := by
  have heq : (fun ω ↦ quadForm A (u ω)) = fun ω ↦
      ∑ i : Fin d, ∑ j : Fin d, A i j * monom (u ω) (singleIdx i 1 + singleIdx j 1) := by
    ext ω
    simp only [quadForm_apply, monom_add, monom_single, pow_one]
    refine sum_congr_eq Finset.univ fun i _ ↦ sum_congr_eq Finset.univ fun j _ ↦ by ring
  rw [heq]
  exact integrable_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
    integrable_const_mul_monom hu (A i j) _

/-- The product $(u^\top A u) u_p^2$ is integrable under `IsStdGaussianVec`. -/
theorem integrable_quadForm_mul_coord_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    Integrable (fun ω ↦ quadForm A (u ω) * u ω p ^ 2) P := by
  have heq : (fun ω ↦ quadForm A (u ω) * u ω p ^ 2) = fun ω ↦
      ∑ ij ∈ Finset.univ ×ˢ Finset.univ,
        A ij.1 ij.2 * monom (u ω) (singleIdx ij.1 1 + singleIdx ij.2 1 + singleIdx p 2) :=
    funext fun ω ↦ quadForm_mul_coord_pow_eq_sum_monom A (u ω) p 2
  rw [heq]; exact integrable_sum_monom hu _ _ _

/-- For every $n \in \mathbb{N}$, $((u^\top A u) u_p^n)^2$ is integrable under `IsStdGaussianVec`.
-/
theorem integrable_quadForm_mul_coord_pow_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    Integrable (fun ω ↦ (quadForm A (u ω) * u ω p ^ n) ^ 2) P := by
  have heq : (fun ω ↦ (quadForm A (u ω) * u ω p ^ n) ^ 2) = fun ω ↦
      (∑ ij ∈ Finset.univ ×ˢ Finset.univ,
        A ij.1 ij.2 * monom (u ω) (singleIdx ij.1 1 + singleIdx ij.2 1 + singleIdx p n)) *
      (∑ kl ∈ Finset.univ ×ˢ Finset.univ,
        A kl.1 kl.2 * monom (u ω) (singleIdx kl.1 1 + singleIdx kl.2 1 + singleIdx p n)) := by
    ext ω
    have hq := quadForm_mul_coord_pow_eq_sum_monom A (u ω) p n
    rw [sq, hq]
  rw [heq]; exact integrable_sum_mul_sum_monom hu _ _ _ _ _ _

/-! ### Unbiasedness Identity -/

private theorem integral_quadForm_mul_coord_sq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (m : ℕ) :
    (∫ ω, quadForm A (u ω) * u ω p ^ (2 * m) ∂P) =
      (∫ x : ℝ, x ^ (2 * m + 2) ∂(gaussianReal 0 1)) * A p p +
        (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) * ∑ i ∈ Finset.univ.erase p, A i i := by
  have hsum : (fun ω ↦ quadForm A (u ω) * u ω p ^ (2 * m)) = fun ω ↦
      ∑ i : Fin d, ∑ j : Fin d,
        A i j * monom (u ω) (singleIdx i 1 + singleIdx j 1 + singleIdx p (2 * m)) := by
    ext ω; rw [quadForm_mul_coord_pow_eq_sum_monom, Finset.sum_product]
  rw [hsum, integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
    integrable_const_mul_monom hu (A i j) _]
  simp_rw [integral_finset_sum' _ fun j _ ↦ integrable_const_mul_monom hu (A _ j) _,
    integral_const_mul]
  rw [sum_diag_offDiag]
  have hoff : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * ∫ ω, monom (u ω)
        (singleIdx i 1 + singleIdx j 1 + singleIdx p (2 * m)) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2
    rw [integral_monom_eq_zero_of_odd hu (odd_three_idx hij p m), mul_zero]
  rw [hoff, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hp : (∫ ω, monom (u ω) (singleIdx p 1 + singleIdx p 1 + singleIdx p (2 * m)) ∂P) =
      ∫ x : ℝ, x ^ (2 * m + 2) ∂(gaussianReal 0 1) := by
    have heq : (fun ω ↦ monom (u ω) (singleIdx p 1 + singleIdx p 1 + singleIdx p (2 * m))) =
        fun ω ↦ monom (u ω) (singleIdx p (2 * m + 2)) := by
      ext ω; simp only [monom_add, monom_single]; ring
    rw [heq, integral_monom hu, prod_gaussian_single]
  have hrest : (∑ i ∈ Finset.univ.erase p,
      A i i * ∫ ω, monom (u ω) (singleIdx i 1 + singleIdx i 1 + singleIdx p (2 * m)) ∂P) =
      (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) * ∑ i ∈ Finset.univ.erase p, A i i := by
    rw [Finset.mul_sum]; refine sum_congr_eq _ fun i hi ↦ ?_
    have hip : i ≠ p := (Finset.mem_erase.mp hi).1
    have heq : (fun ω ↦ monom (u ω) (singleIdx i 1 + singleIdx i 1 + singleIdx p (2 * m))) =
        fun ω ↦ monom (u ω) (singleIdx i 2 + singleIdx p (2 * m)) := by
      ext ω; simp only [monom_add, monom_single]; ring
    rw [heq, integral_monom hu, prod_gaussian_pair hip, integral_pow_two_gaussianReal, one_mul]
    ring
  rw [hp, hrest]; ring

/-- Expectation of a standard Gaussian quadratic form:
$\mathbb{E}[u^\top A u] = \mathrm{tr}(A)$. -/
theorem integral_quadForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, quadForm A (u ω) ∂P) = Matrix.trace A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · let p : Fin d := ⟨0, hd⟩
    have h := integral_quadForm_mul_coord_sq_general hu A p 0
    simp only [mul_zero, pow_zero, mul_one] at h
    rw [h, int_g0, int_g2]
    change 1 * A p p + 1 * ∑ i ∈ Finset.univ.erase p, A i i = ∑ i : Fin d, A i i
    rw [one_mul, one_mul, Finset.add_sum_erase Finset.univ (fun i ↦ A i i) (Finset.mem_univ p)]

/-- Second-order coordinate-weighted expectation (`\label{eq:E}`, first step):
$\mathbb{E}[(u^\top A u) u_p^2] = \mathrm{tr}(A) + 2 A_{p,p}$. -/
theorem integral_quadForm_mul_coord_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, quadForm A (u ω) * u ω p ^ 2 ∂P) = Matrix.trace A + 2 * A p p := by
  have h := integral_quadForm_mul_coord_sq_general hu A p 1
  simp only [mul_one] at h
  rw [h, int_g2_1, int_g4_1]
  change 3 * A p p + 1 * ∑ i ∈ Finset.univ.erase p, A i i = (∑ i : Fin d, A i i) + 2 * A p p
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i i) (Finset.mem_univ p)]
  ring

/-- Difference form of `\label{eq:E}`:
$\mathbb{E}[(u^\top A u) u_p^2 - u^\top A u] = 2 A_{p,p}$. -/
theorem integral_quadForm_mul_coord_sq_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) ∂P) = 2 * A p p := by
  rw [integral_sub (integrable_quadForm_mul_coord_sq hu A p) (integrable_quadForm hu A),
    integral_quadForm_mul_coord_sq hu A p, integral_quadForm hu A]
  ring

/-- Unbiasedness of the quadratic-form diagonal estimator:
$\frac{1}{2} \mathbb{E}[(u^\top A u) u_p^2 - u^\top A u] = A_{p,p}$. -/
theorem integral_half_quadForm_mul_coord_sq_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (1 / 2 : ℝ) * (∫ ω, (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) ∂P) = A p p := by
  rw [integral_quadForm_mul_coord_sq_sub hu A p]; ring

/-- Integrand-scaled version of `\label{eq:E}`:
$\mathbb{E}[\frac{1}{2}((u^\top A u) u_p^2 - u^\top A u)] = A_{p,p}$. -/
theorem integral_half_quadForm_mul_coord_sq_sub' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (1 / 2 : ℝ) * (quadForm A (u ω) * u ω p ^ 2 - quadForm A (u ω)) ∂P) = A p p := by
  rw [integral_const_mul, integral_half_quadForm_mul_coord_sq_sub hu A p]

/-! ### Appendix C: Diagonal / Off-Diagonal Decomposition -/

private theorem integrable_diag_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    Integrable (fun ω ↦ (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2) P := by
  have heq : (fun ω ↦ (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2) = fun ω ↦
      (∑ i ∈ Finset.univ, A i i * monom (u ω) (singleIdx i 2 + singleIdx p n)) *
      (∑ j ∈ Finset.univ, A j j * monom (u ω) (singleIdx j 2 + singleIdx p n)) := by
    ext ω; rw [sq, diag_sum_eq_sum_monom]
  rw [heq]; exact integrable_sum_mul_sum_monom hu _ _ _ _ _ _

private theorem integrable_triangular_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ)
    (rel : Fin d → Fin d → Prop) [DecidableRel rel] :
    Integrable (fun ω ↦ (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2) P := by
  have heq : (fun ω ↦ (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2) = fun ω ↦
      (∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij ↦ rel ij.1 ij.2),
        A ij.1 ij.2 * monom (u ω) (singleIdx ij.1 1 + singleIdx ij.2 1 + singleIdx p n)) *
      (∑ kl ∈ (Finset.univ ×ˢ Finset.univ).filter (fun kl ↦ rel kl.1 kl.2),
        A kl.1 kl.2 * monom (u ω) (singleIdx kl.1 1 + singleIdx kl.2 1 + singleIdx p n)) := by
    ext ω; rw [sq, triangular_sum_eq_sum_monom]
  rw [heq]; exact integrable_sum_mul_sum_monom hu _ _ _ _ _ _

/-- Orthogonal decomposition of $\mathbb{E}[((u^\top A u) u_p^n)^2]$ into diagonal and
off-diagonal second moments. -/
theorem integral_quadForm_mul_coord_pow_sq_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, (quadForm A (u ω) * u ω p ^ n) ^ 2 ∂P) =
      (∫ ω, (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2 ∂P) +
        (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
          A i j * u ω i * u ω j * u ω p ^ n) ^ 2 ∂P) := by
  have hsplit : ∀ ω, quadForm A (u ω) * u ω p ^ n =
      (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
          A i j * u ω i * u ω j * u ω p ^ n) := by
    intro ω
    simp only [quadForm_apply, Finset.sum_mul]
    rw [sum_diag_offDiag (fun i j ↦ A i j * u ω i * u ω j * u ω p ^ n)]
    refine congrArg (· + _) (sum_congr_eq (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_)
    ring
  have h1 := integrable_diag_sq hu A p n
  have h2 := integrable_triangular_sq hu A p n (fun i j ↦ i ≠ j)
  have h12 : Integrable (fun ω ↦
      (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2 +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
          A i j * u ω i * u ω j * u ω p ^ n) ^ 2) P := h1.add h2
  have h30 : Integrable (fun ω ↦
      (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) *
        (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k ≠ l),
          A k l * u ω k * u ω l * u ω p ^ n)) P := by
    have heq : (fun ω ↦
        (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) *
          (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k ≠ l),
            A k l * u ω k * u ω l * u ω p ^ n)) = fun ω ↦
        (∑ i ∈ Finset.univ, A i i * monom (u ω) (singleIdx i 2 + singleIdx p n)) *
        (∑ kl ∈ (Finset.univ ×ˢ Finset.univ).filter (fun kl ↦ kl.1 ≠ kl.2),
          A kl.1 kl.2 * monom (u ω) (singleIdx kl.1 1 + singleIdx kl.2 1 + singleIdx p n)) := by
      ext ω; rw [diag_sum_eq_sum_monom, triangular_sum_eq_sum_monom]
    rw [heq]; exact integrable_sum_mul_sum_monom hu _ _ _ _ _ _
  have hexp : (fun ω ↦ (quadForm A (u ω) * u ω p ^ n) ^ 2) = fun ω ↦
      ((∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2 +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
          A i j * u ω i * u ω j * u ω p ^ n) ^ 2) +
        2 * ((∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) *
          (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k ≠ l),
            A k l * u ω k * u ω l * u ω p ^ n)) := by
    ext ω; rw [hsplit ω]; ring
  rw [hexp, integral_add h12 (h30.const_mul 2), integral_add h1 h2, integral_const_mul]
  have hcross : (∫ ω, (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) *
      (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k ≠ l),
        A k l * u ω k * u ω l * u ω p ^ n) ∂P) = 0 := by
    have hsum : (fun ω ↦ (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) *
        (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k ≠ l),
          A k l * u ω k * u ω l * u ω p ^ n)) = fun ω ↦
        ∑ i : Fin d, ∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k ≠ l),
          (A i i * A k l) * monom (u ω)
            (singleIdx i 2 + singleIdx k 1 + singleIdx l 1 + singleIdx p (2 * n)) := by
      ext ω
      rw [finset_sum_mul_sum]
      refine sum_congr_eq Finset.univ fun i _ ↦ sum_congr_eq Finset.univ fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_congr_eq _ fun l _ ↦ ?_
      simp only [monom_add, monom_single, pow_one, pow_mul]; ring
    rw [hsum, integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun k _ ↦
      integrable_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finset_sum' _ fun k _ ↦ integrable_finset_sum' _ fun l _ ↦
      integrable_const_mul_monom hu _ _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hkl : k ≠ l := (Finset.mem_filter.mp hl).2
    rw [integral_const_mul]
    have hodd : ∃ r : Fin d, Odd ((singleIdx i 2 + singleIdx k 1 +
        singleIdx l 1 + singleIdx p (2 * n)) r) := by
      refine ⟨k, ?_⟩
      have hk : singleIdx k 1 k = 1 := by simp [singleIdx]
      have hl0 : singleIdx l 1 k = 0 := by simp [singleIdx, hkl]
      simp only [Pi.add_apply, hk, hl0, add_zero]
      obtain ⟨m1, hm1⟩ := even_singleIdx_two_mul i k 1
      obtain ⟨m2, hm2⟩ := even_singleIdx_two_mul p k n
      simp only [Nat.mul_one] at hm1
      exact ⟨m1 + m2, by omega⟩
    rw [integral_monom_eq_zero_of_odd hu hodd, mul_zero]
  rw [hcross, mul_zero, add_zero]

/-! ### Appendix C.1: Diagonal Second Moments -/

private theorem integral_diag_quadForm_mul_coord_pow_sq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2 ∂P) =
      (∫ x : ℝ, x ^ (2 * n + 4) ∂(gaussianReal 0 1)) * A p p ^ 2 +
        2 * (∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)) *
          (∑ i ∈ Finset.univ.erase p, A i i * A p p) +
        3 * (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)) *
          (∑ i ∈ Finset.univ.erase p, A i i ^ 2) +
        (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)) *
          ∑ i ∈ Finset.univ.erase p, ∑ j ∈ (Finset.univ.erase p).erase i, A i i * A j j := by
  have hexp : (fun ω ↦ (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ n) ^ 2) = fun ω ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (A i i * A j j) * (u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) := by
    ext ω; rw [sq, finset_sum_mul_sum]
    refine sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦ ?_
    rw [pow_mul]; ring
  have hint : ∀ i j : Fin d, Integrable
      (fun ω ↦ (A i i * A j j) * (u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n))) P := fun i j ↦ by
    have heq : (fun ω ↦ (A i i * A j j) * (u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n))) =
        fun ω ↦ (A i i * A j j) * monom (u ω)
          (singleIdx i 2 + singleIdx j 2 + singleIdx p (2 * n)) := by
      ext ω; simp only [monom_add, monom_single]
    rw [heq]; exact integrable_const_mul_monom hu _ _
  rw [hexp, integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦ hint i j]
  simp_rw [integral_finset_sum' _ fun j _ ↦ hint _ j, integral_const_mul]
  rw [sum_five_split p]
  have hpp : A p p * A p p * ∫ ω, u ω p ^ 2 * u ω p ^ 2 * u ω p ^ (2 * n) ∂P =
      (∫ x : ℝ, x ^ (2 * n + 4) ∂(gaussianReal 0 1)) * A p p ^ 2 := by
    rw [integral_sq_sq_pow_two_mul hu p p p n]; simp only [↓reduceIte]; ring
  have hpj : (∑ j ∈ Finset.univ.erase p,
      A p p * A j j * ∫ ω, u ω p ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) =
      (∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)) *
        ∑ i ∈ Finset.univ.erase p, A i i * A p p := by
    rw [Finset.mul_sum]; refine sum_congr_eq _ fun j hj ↦ ?_
    have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
    rw [integral_sq_sq_pow_two_mul hu p j p n]; simp only [hjp.symm, ↓reduceIte]; ring
  have hip : (∑ i ∈ Finset.univ.erase p,
      A i i * A p p * ∫ ω, u ω i ^ 2 * u ω p ^ 2 * u ω p ^ (2 * n) ∂P) =
      (∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)) *
        ∑ i ∈ Finset.univ.erase p, A i i * A p p := by
    rw [Finset.mul_sum]; refine sum_congr_eq _ fun i hi ↦ ?_
    have hip' : i ≠ p := (Finset.mem_erase.mp hi).1
    rw [integral_sq_sq_pow_two_mul hu i p p n]; simp only [hip', ↓reduceIte]; ring
  have hii : (∑ i ∈ Finset.univ.erase p,
      A i i * A i i * ∫ ω, u ω i ^ 2 * u ω i ^ 2 * u ω p ^ (2 * n) ∂P) =
      3 * (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)) *
        ∑ i ∈ Finset.univ.erase p, A i i ^ 2 := by
    rw [Finset.mul_sum]; refine sum_congr_eq _ fun i hi ↦ ?_
    have hip' : i ≠ p := (Finset.mem_erase.mp hi).1
    rw [integral_sq_sq_pow_two_mul hu i i p n]; simp only [hip', ↓reduceIte]; ring
  have hij : (∑ i ∈ Finset.univ.erase p, ∑ j ∈ (Finset.univ.erase p).erase i,
      A i i * A j j * ∫ ω, u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) =
      (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)) *
        ∑ i ∈ Finset.univ.erase p, ∑ j ∈ (Finset.univ.erase p).erase i, A i i * A j j := by
    rw [Finset.mul_sum]; refine sum_congr_eq _ fun i hi ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr_eq _ fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hip' : i ≠ p := (Finset.mem_erase.mp hi).1
    rw [integral_sq_sq_pow_two_mul hu i j p n]
    simp only [hji.symm, hip', hjp, ↓reduceIte]; ring
  rw [hpp, hpj, hip, hii, hij]; ring

private theorem trace_sq_five_split {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (Matrix.trace A) ^ 2 =
      A p p ^ 2 + 2 * (∑ i ∈ Finset.univ.erase p, A i i * A p p) +
        (∑ i ∈ Finset.univ.erase p, A i i ^ 2) +
        ∑ i ∈ Finset.univ.erase p, ∑ j ∈ (Finset.univ.erase p).erase i, A i i * A j j := by
  have htr : (Matrix.trace A) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i i * A j j := by
    change (∑ i : Fin d, A i i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i i * A j j
    rw [sq, finset_sum_mul_sum]
  rw [htr, sum_five_split p]
  have hsym : (∑ j ∈ Finset.univ.erase p, A p p * A j j) =
      ∑ i ∈ Finset.univ.erase p, A i i * A p p :=
    sum_congr_eq _ fun _ _ ↦ mul_comm _ _
  rw [hsym]; simp only [← sq]; ring

private theorem sum_diag_sq_split {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∑ i : Fin d, A i i ^ 2) = A p p ^ 2 + ∑ i ∈ Finset.univ.erase p, A i i ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i i ^ 2) (Finset.mem_univ p)]

private theorem diag_mul_trace_split {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    A p p * Matrix.trace A = A p p ^ 2 + ∑ i ∈ Finset.univ.erase p, A i i * A p p := by
  change A p p * (∑ i : Fin d, A i i) = A p p ^ 2 + ∑ i ∈ Finset.univ.erase p, A i i * A p p
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i i) (Finset.mem_univ p)]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact sum_congr_eq _ fun _ _ ↦ mul_comm _ _

/-- Diagonal second moment for $n = 0$:
$\mathbb{E}[(\sum_i A_{i,i} u_i^2)^2] = \mathrm{tr}(A)^2 + 2 \sum_i A_{i,i}^2$. -/
theorem integral_diag_quadForm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (∑ i : Fin d, A i i * u ω i ^ 2) ^ 2 ∂P) =
      (Matrix.trace A) ^ 2 + 2 * ∑ i : Fin d, A i i ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · let p : Fin d := ⟨0, hd⟩
    have h0 := integral_diag_quadForm_mul_coord_pow_sq_general hu A p 0
    simp only [mul_zero, pow_zero, mul_one] at h0
    rw [h0, trace_sq_five_split A p, sum_diag_sq_split A p]
    rw [int_g0, int_g2, int_g4]; ring

/-- Diagonal second moment for $n = 1$:
$\mathbb{E}[(\sum_i A_{i,i} u_i^2 u_p)^2] = \mathrm{tr}(A)^2 + 4 A_{p,p} \mathrm{tr}(A)
+ 2 \sum_i A_{i,i}^2 + 8 A_{p,p}^2$. -/
theorem integral_diag_quadForm_mul_coord_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p) ^ 2 ∂P) =
      (Matrix.trace A) ^ 2 + 4 * A p p * Matrix.trace A +
        2 * (∑ i : Fin d, A i i ^ 2) + 8 * A p p ^ 2 := by
  have h1 := integral_diag_quadForm_mul_coord_pow_sq_general hu A p 1
  simp only [pow_one] at h1
  rw [h1, trace_sq_five_split A p, sum_diag_sq_split A p, mul_assoc 4, diag_mul_trace_split A p]
  rw [int_g2_1, int_g4_1, int_g6_1]; ring

/-- Diagonal second moment for $n = 2$:
$\mathbb{E}[(\sum_i A_{i,i} u_i^2 u_p^2)^2] = 3 \mathrm{tr}(A)^2 + 6 \sum_i A_{i,i}^2 +
24 A_{p,p} \mathrm{tr}(A) + 72 A_{p,p}^2$. -/
theorem integral_diag_quadForm_mul_coord_sq_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, A i i * u ω i ^ 2 * u ω p ^ 2) ^ 2 ∂P) =
      3 * (Matrix.trace A) ^ 2 + 6 * (∑ i : Fin d, A i i ^ 2) +
        24 * A p p * Matrix.trace A + 72 * A p p ^ 2 := by
  rw [integral_diag_quadForm_mul_coord_pow_sq_general hu A p 2,
    trace_sq_five_split A p, sum_diag_sq_split A p, mul_assoc 24, diag_mul_trace_split A p]
  rw [int_g4_2, int_g6_2, int_g8_2]; ring

/-! ### Appendix C.2: Off-Diagonal Second Moments (`\label{lem:sqr}` through `\label{eq:Auu}`) -/

private theorem integral_strictTriangular_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) (rel : Fin d → Fin d → Prop)
    [DecidableRel rel] (hirr : ∀ a b, rel a b → a ≠ b)
    (hasym : ∀ a b, rel a b → ¬ rel b a) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2 ∂P) =
      ∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
        A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P := by
  have hexp : (fun ω ↦ (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2) = fun ω ↦
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
        ∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ rel k l),
          (A i j * A k l) * monom (u ω)
            (singleIdx i 1 + singleIdx j 1 + singleIdx k 1 +
              singleIdx l 1 + singleIdx p (2 * n)) := by
    ext ω; rw [sq, finset_sum2_mul_sum2]
    refine sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦
      sum_congr_eq _ fun k _ ↦ sum_congr_eq _ fun l _ ↦ ?_
    simp only [monom_add, monom_single, pow_one, pow_mul]; ring
  have hrhs : (fun ω ↦ ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) = fun ω ↦
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ rel i j),
        (A i j * A i j) * monom (u ω)
          (singleIdx i 1 + singleIdx j 1 + singleIdx i 1 +
            singleIdx j 1 + singleIdx p (2 * n)) := by
    ext ω; simp only [monom_add, monom_single, pow_one]
    refine sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦ by ring
  rw [hexp, hrhs, integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
    integrable_finset_sum' _ fun k _ ↦ integrable_finset_sum' _ fun l _ ↦
      integrable_const_mul_monom hu _ _,
    integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
      integrable_const_mul_monom hu _ _]
  refine sum_congr_eq _ fun i _ ↦ ?_
  rw [integral_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun k _ ↦
    integrable_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _,
    integral_finset_sum' _ fun j _ ↦ integrable_const_mul_monom hu _ _]
  refine sum_congr_eq _ fun j hj ↦ ?_
  have hrel_ij : rel i j := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := hirr i j hrel_ij
  rw [integral_finset_sum' _ fun k _ ↦ integrable_finset_sum' _ fun l _ ↦
    integrable_const_mul_monom hu _ _,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag_i : (∫ ω, ∑ l ∈ Finset.univ.filter (fun l ↦ rel i l),
      (A i j * A i l) * monom (u ω)
        (singleIdx i 1 + singleIdx j 1 + singleIdx i 1 +
          singleIdx l 1 + singleIdx p (2 * n)) ∂P) =
      (A i j * A i j) * ∫ ω, monom (u ω)
        (singleIdx i 1 + singleIdx j 1 + singleIdx i 1 +
          singleIdx j 1 + singleIdx p (2 * n)) ∂P := by
    rw [integral_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _,
      ← Finset.add_sum_erase _ _ hj, integral_const_mul]
    have hzero : (∑ l ∈ (Finset.univ.filter (fun l ↦ rel i l)).erase j,
        ∫ ω, (A i j * A i l) * monom (u ω)
          (singleIdx i 1 + singleIdx j 1 + singleIdx i 1 +
            singleIdx l 1 + singleIdx p (2 * n)) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hrel_il : rel i l := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
      have hil : i ≠ l := hirr i l hrel_il
      have hne1 : (i, j) ≠ (i, l) := fun h ↦ hlj (congrArg Prod.snd h).symm
      have hne2 : (i, j) ≠ (l, i) := fun h ↦ by
        have hfl : i = l := congrArg Prod.fst h
        have hsj : j = i := congrArg Prod.snd h
        exact hasym i l hrel_il (hfl ▸ hsj ▸ hrel_ij)
      rw [integral_const_mul,
        integral_monom_eq_zero_of_odd hu (odd_four_idx_of_ne_pair hij hne1 hne2 p n),
        mul_zero]
    rw [hzero, add_zero]
  have hoff_i : (∑ k ∈ Finset.univ.erase i,
      ∫ ω, ∑ l ∈ Finset.univ.filter (fun l ↦ rel k l),
        (A i j * A k l) * monom (u ω)
          (singleIdx i 1 + singleIdx j 1 + singleIdx k 1 +
            singleIdx l 1 + singleIdx p (2 * n)) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [integral_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hrel_kl : rel k l := (Finset.mem_filter.mp hl).2
    have hne1 : (i, j) ≠ (k, l) := fun h ↦ hki (congrArg Prod.fst h).symm
    have hne2 : (i, j) ≠ (l, k) := fun h ↦ by
      have hfl : i = l := congrArg Prod.fst h
      have hsk : j = k := congrArg Prod.snd h
      exact hasym k l hrel_kl (hfl ▸ hsk ▸ hrel_ij)
    rw [integral_const_mul,
      integral_monom_eq_zero_of_odd hu (odd_four_idx_of_ne_pair hij hne1 hne2 p n),
      mul_zero]
  rw [hdiag_i, hoff_i, add_zero, integral_const_mul]

/-- Strict lower-triangular square expectation (`\label{lem:sqr}`, first identity). -/
theorem integral_strictLower_quadForm_mul_coord_pow_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2 ∂P) =
      ∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P :=
  integral_strictTriangular_sq hu A p n (fun i j ↦ j < i)
    (fun _ _ h ↦ ne_of_gt h) (fun _ _ h1 h2 ↦ lt_asymm h1 h2)

/-- Strict upper-triangular square expectation (`\label{lem:sqr}`, second identity). -/
theorem integral_strictUpper_quadForm_mul_coord_pow_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2 ∂P) =
      ∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P :=
  integral_strictTriangular_sq hu A p n (fun i j ↦ i < j)
    (fun _ _ h ↦ ne_of_lt h) (fun _ _ h1 h2 ↦ lt_asymm h1 h2)

/-- Off-diagonal triangular decomposition. -/
theorem integral_offDiag_quadForm_mul_coord_pow_sq_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2 ∂P) =
      (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) +
      (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) +
      2 * ∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j * u ω i * u ω j * u ω p ^ n) *
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          A i j * u ω i * u ω j * u ω p ^ n) ∂P := by
  have hsplit : ∀ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * u ω i * u ω j * u ω p ^ n) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j * u ω i * u ω j * u ω p ^ n) +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j * u ω i * u ω j * u ω p ^ n) :=
    fun ω ↦ sum_offDiag_lower_upper (fun i j ↦ A i j * u ω i * u ω j * u ω p ^ n)
  have hlow := integrable_triangular_sq hu A p n (fun i j ↦ j < i)
  have hupp := integrable_triangular_sq hu A p n (fun i j ↦ i < j)
  have hlu : Integrable (fun ω ↦
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j * u ω i * u ω j * u ω p ^ n) ^ 2 +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j * u ω i * u ω j * u ω p ^ n) ^ 2) P := hlow.add hupp
  have hcross0 : Integrable (fun ω ↦
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j * u ω i * u ω j * u ω p ^ n) *
        (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
          A k l * u ω k * u ω l * u ω p ^ n)) P := by
    have heq : (fun ω ↦
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
          A i j * u ω i * u ω j * u ω p ^ n) *
          (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
            A k l * u ω k * u ω l * u ω p ^ n)) = fun ω ↦
        (∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij ↦ ij.2 < ij.1),
          A ij.1 ij.2 * monom (u ω) (singleIdx ij.1 1 + singleIdx ij.2 1 + singleIdx p n)) *
        (∑ kl ∈ (Finset.univ ×ˢ Finset.univ).filter (fun kl ↦ kl.1 < kl.2),
          A kl.1 kl.2 * monom (u ω) (singleIdx kl.1 1 + singleIdx kl.2 1 + singleIdx p n)) := by
      ext ω; rw [triangular_sum_eq_sum_monom, triangular_sum_eq_sum_monom]
    rw [heq]; exact integrable_sum_mul_sum_monom hu _ _ _ _ _ _
  have hexp : (fun ω ↦ (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * u ω i * u ω j * u ω p ^ n) ^ 2) = fun ω ↦
      ((∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j * u ω i * u ω j * u ω p ^ n) ^ 2 +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j * u ω i * u ω j * u ω p ^ n) ^ 2) +
      2 * ((∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A i j * u ω i * u ω j * u ω p ^ n) *
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          A i j * u ω i * u ω j * u ω p ^ n)) := by
    ext ω; rw [hsplit ω]; ring
  rw [hexp, integral_add hlu (hcross0.const_mul 2), integral_add hlow hupp,
    integral_const_mul, integral_strictLower_quadForm_mul_coord_pow_sq hu A p n,
    integral_strictUpper_quadForm_mul_coord_pow_sq hu A p n]

private theorem sum_strictLower_ite {d : ℕ} (W : Fin d → Fin d → ℝ) (p : Fin d)
    (c₁ c₂ c₃ : ℝ) :
    (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      W i j * (if j = p then c₂ else if i = p then c₃ else c₁)) =
      c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), W i j) +
        (c₂ - c₁) * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), W i p) +
        (c₃ - c₁) * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), W p j) := by
  have hterm : ∀ i : Fin d, ∀ j ∈ Finset.univ.filter (fun j ↦ j < i),
      W i j * (if j = p then c₂ else if i = p then c₃ else c₁) =
        c₁ * W i j + (if j = p then (c₂ - c₁) * W i p else 0) +
          (if i = p then (c₃ - c₁) * W p j else 0) := by
    intro i j hj
    have hji : j < i := (Finset.mem_filter.mp hj).2
    by_cases hjp : j = p
    · subst hjp; have hip : i ≠ j := ne_of_gt hji; simp [hip]; ring
    · by_cases hip : i = p
      · subst hip; simp [hjp]; ring
      · simp [hjp, hip]; ring
  have hsum_eq : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      W i j * (if j = p then c₂ else if i = p then c₃ else c₁)) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), c₁ * W i j) +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        if j = p then (c₂ - c₁) * W i p else 0) +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        if i = p then (c₃ - c₁) * W p j else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine sum_congr_eq Finset.univ fun i _ ↦ sum_congr_eq _ fun j hj ↦ hterm i j hj
  rw [hsum_eq]
  have h1 : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), c₁ * W i j) =
      c₁ * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), W i j := by
    simp only [Finset.mul_sum]
  have h2 : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      if j = p then (c₂ - c₁) * W i p else 0) =
      (c₂ - c₁) * ∑ i ∈ Finset.univ.filter (fun i ↦ p < i), W i p := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine sum_congr_eq _ fun i _ ↦ ?_
    by_cases hpi : p < i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpi h), Finset.sum_eq_single p]
      · simp only [↓reduceIte]
      · intro j _ hjp; simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp)]
      · intro hp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpi⟩) hp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpi)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      have hjp : j ≠ p := fun h ↦ hpi (h ▸ hji)
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp)]
  have h3 : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      if i = p then (c₃ - c₁) * W p j else 0) =
      (c₃ - c₁) * ∑ j ∈ Finset.univ.filter (fun j ↦ j < p), W p j := by
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · exact sum_congr_eq _ fun j _ ↦ by simp only [↓reduceIte]
    · intro i _ hip
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hip)
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [h1, h2, h3]

private theorem integral_strictLower_weighted_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (W : Fin d → Fin d → ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      W i j * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) =
      (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)) *
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), W i j) +
      ((∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)) -
        (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1))) *
        (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), W i p) +
      ((∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)) -
        (∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1))) *
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), W p j) := by
  have hint : ∀ i j : Fin d, Integrable
      (fun ω ↦ W i j * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) P := fun i j ↦ by
    have heq : (fun ω ↦ W i j * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) =
        fun ω ↦ W i j * monom (u ω)
          (singleIdx i 2 + singleIdx j 2 + singleIdx p (2 * n)) := by
      ext ω; simp only [monom_add, monom_single]; ring
    rw [heq]; exact integrable_const_mul_monom hu _ _
  rw [integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦ hint i j]
  have heval : (∑ i : Fin d, ∫ ω, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      W i j * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        W i j * (if j = p then ∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)
          else if i = p then ∫ x : ℝ, x ^ (2 * n + 2) ∂(gaussianReal 0 1)
          else ∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)) := by
    refine sum_congr_eq _ fun i _ ↦ ?_
    rw [integral_finset_sum' _ fun j _ ↦ hint i j]
    refine sum_congr_eq _ fun j hj ↦ ?_
    have hji : j < i := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := ne_of_gt hji
    have hassoc : (fun ω ↦ W i j * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) =
        fun ω ↦ W i j * (u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) := funext fun ω ↦ by ring
    rw [hassoc, integral_const_mul, integral_sq_sq_pow_two_mul hu i j p n]
    simp only [hij, ↓reduceIte]
    by_cases hjp : j = p
    · subst hjp; simp [hij]
    · by_cases hip : i = p
      · subst hip; simp [hjp]
      · simp [hjp, hip]
  rw [heval, sum_strictLower_ite]

private theorem integral_strictUpper_sq_eq_strictLower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (u : Ω → Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P) =
      ∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        A j i ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P := by
  congr 1; ext ω
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr_eq _ fun j _ ↦ sum_congr_eq _ fun i _ ↦ ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]

/-- Strict lower-triangular weighted moment (`\label{lem:A_ij}`, $n = 0$). -/
theorem integral_strictLower_sq_moment_n0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 ∂P) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j ^ 2 := by
  have h0 := integral_strictLower_weighted_general hu (fun i j ↦ A i j ^ 2) p 0
  simp only [mul_zero, pow_zero, mul_one] at h0
  rw [h0, int_g0, int_g2]; ring

/-- Strict lower-triangular weighted moment (`\label{lem:A_ij}`, $n = 1$). -/
theorem integral_strictLower_sq_moment_n1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ 2 ∂P) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j ^ 2) +
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A i p ^ 2) +
        2 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A p j ^ 2) := by
  have h1 := integral_strictLower_weighted_general hu (fun i j ↦ A i j ^ 2) p 1
  simp only [mul_one] at h1
  rw [h1, int_g2_1, int_g4_1]; ring

/-- Strict lower-triangular weighted moment (`\label{lem:A_ij}`, $n = 2$). -/
theorem integral_strictLower_sq_moment_n2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ 4 ∂P) =
      3 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j ^ 2) +
        12 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A i p ^ 2) +
        12 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A p j ^ 2) := by
  have h2 := integral_strictLower_weighted_general hu (fun i j ↦ A i j ^ 2) p 2
  rw [h2, int_g4_2, int_g6_2]; ring

/-- Strict upper-triangular weighted moment (`\label{lem:A_ij}`, second part, $n = 0$). -/
theorem integral_strictUpper_sq_moment_n0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 ∂P) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A j i ^ 2 := by
  have h := integral_strictUpper_sq_eq_strictLower P u A p 0
  simp only [mul_zero, pow_zero, mul_one] at h
  rw [h]; exact integral_strictLower_sq_moment_n0 hu A.transpose p

/-- Strict upper-triangular weighted moment (`\label{lem:A_ij}`, second part, $n = 1$). -/
theorem integral_strictUpper_sq_moment_n1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ 2 ∂P) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A j i ^ 2) +
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A p i ^ 2) +
        2 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A j p ^ 2) := by
  have h := integral_strictUpper_sq_eq_strictLower P u A p 1
  simp only [mul_one] at h
  rw [h]; exact integral_strictLower_sq_moment_n1 hu A.transpose p

/-- Strict upper-triangular weighted moment (`\label{lem:A_ij}`, second part, $n = 2$). -/
theorem integral_strictUpper_sq_moment_n2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      A i j ^ 2 * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ 4 ∂P) =
      3 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A j i ^ 2) +
        12 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A p i ^ 2) +
        12 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A j p ^ 2) := by
  have h := integral_strictUpper_sq_eq_strictLower P u A p 2
  rw [h]; exact integral_strictLower_sq_moment_n2 hu A.transpose p

private theorem integral_strictLower_strictUpper_cross_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) (n : ℕ) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j * u ω i * u ω j * u ω p ^ n) *
      (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        A k l * u ω k * u ω l * u ω p ^ n) ∂P) =
      ∫ ω, ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        (A i j * A j i) * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n) ∂P := by
  have hexp : (fun ω ↦ (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j * u ω i * u ω j * u ω p ^ n) *
      (∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        A k l * u ω k * u ω l * u ω p ^ n)) = fun ω ↦
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        ∑ k : Fin d, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
          (A i j * A k l) * monom (u ω)
            (singleIdx i 1 + singleIdx j 1 + singleIdx k 1 +
              singleIdx l 1 + singleIdx p (2 * n)) := by
    ext ω; rw [finset_sum2_mul_sum2]
    refine sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦
      sum_congr_eq _ fun k _ ↦ sum_congr_eq _ fun l _ ↦ ?_
    simp only [monom_add, monom_single, pow_one, pow_mul]; ring
  have hrhs : (fun ω ↦ ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      (A i j * A j i) * u ω i ^ 2 * u ω j ^ 2 * u ω p ^ (2 * n)) = fun ω ↦
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
        (A i j * A j i) * monom (u ω)
          (singleIdx i 1 + singleIdx j 1 + singleIdx j 1 +
            singleIdx i 1 + singleIdx p (2 * n)) := by
    ext ω; simp only [monom_add, monom_single, pow_one]
    refine sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦ by ring
  rw [hexp, hrhs, integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
    integrable_finset_sum' _ fun k _ ↦ integrable_finset_sum' _ fun l _ ↦
      integrable_const_mul_monom hu _ _,
    integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
      integrable_const_mul_monom hu _ _]
  refine sum_congr_eq _ fun i _ ↦ ?_
  rw [integral_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun k _ ↦
    integrable_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _,
    integral_finset_sum' _ fun j _ ↦ integrable_const_mul_monom hu _ _]
  refine sum_congr_eq _ fun j hj ↦ ?_
  have hji : j < i := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := ne_of_gt hji
  rw [integral_finset_sum' _ fun k _ ↦ integrable_finset_sum' _ fun l _ ↦
    integrable_const_mul_monom hu _ _,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hmatch_k : (∫ ω, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
      (A i j * A j l) * monom (u ω)
        (singleIdx i 1 + singleIdx j 1 + singleIdx j 1 +
          singleIdx l 1 + singleIdx p (2 * n)) ∂P) =
      (A i j * A j i) * ∫ ω, monom (u ω)
        (singleIdx i 1 + singleIdx j 1 + singleIdx j 1 +
          singleIdx i 1 + singleIdx p (2 * n)) ∂P := by
    have hi_mem : i ∈ Finset.univ.filter (fun l ↦ j < l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩
    rw [integral_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _,
      ← Finset.add_sum_erase _ _ hi_mem, integral_const_mul]
    have hzero : (∑ l ∈ (Finset.univ.filter (fun l ↦ j < l)).erase i,
        ∫ ω, (A i j * A j l) * monom (u ω)
          (singleIdx i 1 + singleIdx j 1 + singleIdx j 1 +
            singleIdx l 1 + singleIdx p (2 * n)) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      have hjl : j < l := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
      have hne1 : (i, j) ≠ (j, l) := fun h ↦ by
        have h1 : i.1 = j.1 := congrArg (fun x ↦ x.1.1) h
        have h2 : j.1 = l.1 := congrArg (fun x ↦ x.2.1) h
        have hji' : j.1 < i.1 := hji
        have hjl' : j.1 < l.1 := hjl
        omega
      have hne2 : (i, j) ≠ (l, j) := fun h ↦ hli (congrArg Prod.fst h).symm
      rw [integral_const_mul,
        integral_monom_eq_zero_of_odd hu
          (odd_four_idx_of_ne_pair hij hne1 hne2 p n), mul_zero]
    rw [hzero, add_zero]
  have hoff_k : (∑ k ∈ Finset.univ.erase j,
      ∫ ω, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        (A i j * A k l) * monom (u ω)
          (singleIdx i 1 + singleIdx j 1 + singleIdx k 1 +
            singleIdx l 1 + singleIdx p (2 * n)) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    rw [integral_finset_sum' _ fun l _ ↦ integrable_const_mul_monom hu _ _]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hkl : k < l := (Finset.mem_filter.mp hl).2
    have hne1 : (i, j) ≠ (k, l) := fun h ↦ by
      have h1 : i.1 = k.1 := congrArg (fun x ↦ x.1.1) h
      have h2 : j.1 = l.1 := congrArg (fun x ↦ x.2.1) h
      have hji' : j.1 < i.1 := hji
      have hkl' : k.1 < l.1 := hkl
      omega
    have hne2 : (i, j) ≠ (l, k) := fun h ↦ hkj (congrArg Prod.snd h).symm
    rw [integral_const_mul,
      integral_monom_eq_zero_of_odd hu
        (odd_four_idx_of_ne_pair hij hne1 hne2 p n), mul_zero]
  rw [hmatch_k, hoff_k, add_zero, integral_const_mul]

/-- Cross-term expectation between strict lower and strict upper triangles (`\label{lem:cross}`,
$n = 0$). -/
theorem integral_strictLower_strictUpper_cross_n0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j * u ω i * u ω j) *
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), A i j * u ω i * u ω j) ∂P) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j * A j i := by
  have h := integral_strictLower_strictUpper_cross_eq hu A p 0
  have h0 := integral_strictLower_weighted_general hu (fun i j ↦ A i j * A j i) p 0
  simp only [mul_zero, pow_zero, mul_one] at h h0
  rw [h, h0, int_g0, int_g2]; ring

/-- Cross-term expectation between strict lower and strict upper triangles (`\label{lem:cross}`,
$n = 1$). -/
theorem integral_strictLower_strictUpper_cross_n1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j * u ω i * u ω j * u ω p) *
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j * u ω i * u ω j * u ω p) ∂P) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j * A j i) +
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A i p * A p i) +
        2 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A p j * A j p) := by
  have h := integral_strictLower_strictUpper_cross_eq hu A p 1
  have h1 := integral_strictLower_weighted_general hu (fun i j ↦ A i j * A j i) p 1
  simp only [pow_one, mul_one] at h h1
  rw [h, h1, int_g2_1, int_g4_1]; ring

/-- Cross-term expectation between strict lower and strict upper triangles (`\label{lem:cross}`,
$n = 2$). -/
theorem integral_strictLower_strictUpper_cross_n2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
      A i j * u ω i * u ω j * u ω p ^ 2) *
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        A i j * u ω i * u ω j * u ω p ^ 2) ∂P) =
      3 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j * A j i) +
        12 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A i p * A p i) +
        12 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A p j * A j p) := by
  have h := integral_strictLower_strictUpper_cross_eq hu A p 2
  have h2 := integral_strictLower_weighted_general hu (fun i j ↦ A i j * A j i) p 2
  rw [h, h2, int_g4_2, int_g6_2]; ring

/-- Off-diagonal second moment for $n = 0$:
$\mathbb{E}[(\sum_{i \neq j} A_{i,j} u_i u_j)^2] = \sum_{i > j} (A_{i,j} + A_{j,i})^2$. -/
theorem integral_offDiag_quadForm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * u ω i * u ω j) ^ 2 ∂P) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · let p : Fin d := ⟨0, hd⟩
    have hdec := integral_offDiag_quadForm_mul_coord_pow_sq_decomp hu A p 0
    simp only [mul_zero, pow_zero, mul_one] at hdec
    rw [hdec, integral_strictLower_sq_moment_n0 hu A p,
      integral_strictUpper_sq_moment_n0 hu A p,
      integral_strictLower_strictUpper_cross_n0 hu A p]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦ by ring

private theorem sum_sq_combine {ι : Type*} (s : Finset ι) (c : ℝ) (f g : ι → ℝ) :
    c * (∑ i ∈ s, f i ^ 2) + c * (∑ i ∈ s, g i ^ 2) + 2 * (c * (∑ i ∈ s, f i * g i)) =
      c * (∑ i ∈ s, (f i + g i) ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr_eq s fun i _ ↦ by ring

private theorem combine_offDiag_sums {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d)
    (c₁ c₂ : ℝ) :
    c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j ^ 2) +
      c₂ * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A i p ^ 2) +
      c₂ * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A p j ^ 2) +
    (c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A j i ^ 2) +
      c₂ * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A p i ^ 2) +
      c₂ * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A j p ^ 2)) +
    2 * (c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j * A j i) +
      c₂ * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), A i p * A p i) +
      c₂ * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), A p j * A j p)) =
    c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
      c₂ * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) +
      c₂ * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) := by
  have h1 : c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j ^ 2) +
      c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A j i ^ 2) +
      2 * (c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A i j * A j i)) =
      c₁ * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr_eq _ fun i _ ↦ sum_congr_eq _ fun j _ ↦ by ring
  have h2 := sum_sq_combine (Finset.univ.filter (fun i ↦ p < i)) c₂ (A · p) (A p ·)
  have h3 := sum_sq_combine (Finset.univ.filter (fun j ↦ j < p)) c₂ (A p ·) (A · p)
  linarith

/-- Off-diagonal second moment for $n = 1$:
$\mathbb{E}[(\sum_{i \neq j} A_{i,j} u_i u_j u_p)^2] = \sum_{i > j} (A_{i,j} + A_{j,i})^2 +
2 \sum_{i > p} (A_{i,p} + A_{p,i})^2 + 2 \sum_{j < p} (A_{p,j} + A_{j,p})^2$. -/
theorem integral_offDiag_quadForm_mul_coord_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * u ω i * u ω j * u ω p) ^ 2 ∂P) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) +
        2 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) := by
  have hdec := integral_offDiag_quadForm_mul_coord_pow_sq_decomp hu A p 1
  simp only [pow_one, mul_one] at hdec
  rw [hdec, integral_strictLower_sq_moment_n1 hu A p,
    integral_strictUpper_sq_moment_n1 hu A p,
    integral_strictLower_strictUpper_cross_n1 hu A p]
  simpa only [one_mul] using combine_offDiag_sums A p 1 2

/-- Off-diagonal second moment for $n = 2$:
$\mathbb{E}[(\sum_{i \neq j} A_{i,j} u_i u_j u_p^2)^2] = 3 \sum_{i > j} (A_{i,j} + A_{j,i})^2 +
12 \sum_{i > p} (A_{i,p} + A_{p,i})^2 + 12 \sum_{j < p} (A_{p,j} + A_{j,p})^2$. -/
theorem integral_offDiag_quadForm_mul_coord_sq_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      A i j * u ω i * u ω j * u ω p ^ 2) ^ 2 ∂P) =
      3 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
        12 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) +
        12 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) := by
  have hdec := integral_offDiag_quadForm_mul_coord_pow_sq_decomp hu A p 2
  rw [hdec, integral_strictLower_sq_moment_n2 hu A p,
    integral_strictUpper_sq_moment_n2 hu A p,
    integral_strictLower_strictUpper_cross_n2 hu A p]
  exact combine_offDiag_sums A p 3 12

/-! ### Fourth-Order Moments (`\label{lem:3a}`: `\label{eq:a}`) -/

/-- Exact fourth-order moment for $n = 0$:
$\mathbb{E}[(u^\top A u)^2] = \mathrm{tr}(A)^2 + 2 \sum_i A_{i,i}^2 +
\sum_{i > j} (A_{i,j} + A_{j,i})^2$. -/
theorem integral_quadForm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (quadForm A (u ω)) ^ 2 ∂P) =
      (Matrix.trace A) ^ 2 + 2 * (∑ i : Fin d, A i i ^ 2) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · let p : Fin d := ⟨0, hd⟩
    have hdec := integral_quadForm_mul_coord_pow_sq_decomp hu A p 0
    simp only [pow_zero, mul_one] at hdec
    rw [hdec, integral_diag_quadForm_sq hu A, integral_offDiag_quadForm_sq hu A]

/-- Exact fourth-order moment for $n = 1$:
$\mathbb{E}[((u^\top A u) u_p)^2] = \mathrm{tr}(A)^2 + 4 A_{p,p} \mathrm{tr}(A) +
2 \sum_i A_{i,i}^2 + 8 A_{p,p}^2 + \sum_{i > j} (A_{i,j} + A_{j,i})^2 +
2 \sum_{i > p} (A_{i,p} + A_{p,i})^2 + 2 \sum_{j < p} (A_{p,j} + A_{j,p})^2$. -/
theorem integral_quadForm_mul_coord_sq_n1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (quadForm A (u ω) * u ω p) ^ 2 ∂P) =
      (Matrix.trace A) ^ 2 + 4 * A p p * Matrix.trace A +
        2 * (∑ i : Fin d, A i i ^ 2) + 8 * A p p ^ 2 +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) +
        2 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) := by
  have hdec := integral_quadForm_mul_coord_pow_sq_decomp hu A p 1
  simp only [pow_one] at hdec
  rw [hdec, integral_diag_quadForm_mul_coord_sq hu A p,
    integral_offDiag_quadForm_mul_coord_sq hu A p]
  ring

/-- Exact fourth-order moment for $n = 2$:
$\mathbb{E}[((u^\top A u) u_p^2)^2] = 3 \mathrm{tr}(A)^2 + 6 \sum_i A_{i,i}^2 +
24 A_{p,p} \mathrm{tr}(A) + 72 A_{p,p}^2 + 3 \sum_{i > j} (A_{i,j} + A_{j,i})^2 +
12 \sum_{i > p} (A_{i,p} + A_{p,i})^2 + 12 \sum_{j < p} (A_{p,j} + A_{j,p})^2$. -/
theorem integral_quadForm_mul_coord_sq_n2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u : Ω → Fin d → ℝ} (hu : IsStdGaussianVec u P)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    (∫ ω, (quadForm A (u ω) * u ω p ^ 2) ^ 2 ∂P) =
      3 * (Matrix.trace A) ^ 2 + 6 * (∑ i : Fin d, A i i ^ 2) +
        24 * A p p * Matrix.trace A + 72 * A p p ^ 2 +
        3 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (A i j + A j i) ^ 2) +
        12 * (∑ i ∈ Finset.univ.filter (fun i ↦ p < i), (A i p + A p i) ^ 2) +
        12 * (∑ j ∈ Finset.univ.filter (fun j ↦ j < p), (A p j + A j p) ^ 2) := by
  have hdec := integral_quadForm_mul_coord_pow_sq_decomp hu A p 2
  rw [hdec, integral_diag_quadForm_mul_coord_sq_sq hu A p,
    integral_offDiag_quadForm_mul_coord_sq_sq hu A p]
  ring

end Papers.arxiv_2506_15360

end
