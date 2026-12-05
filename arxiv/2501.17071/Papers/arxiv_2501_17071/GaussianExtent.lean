module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.GaussianMeasurement
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import Mathlib.Algebra.BigOperators.Pi

/-!
# Gaussian Extent, Sparsification (Lemma 5), and Approximate Sampling (Corollary 6)

This module formalizes Appendix C (`sec:rank-extent`, `main.tex:383-509`), proving unconditionally
under standard Lean axioms:

1. **Hilbert-space sparsification** ([Bravyi et al. 2019, Lemma 6], `main.tex:396-408`): any
   normalized linear combination `Ψ = ∑_{k=0}^{r-1} c_k ω_k` of unit vectors admits, for every
   integer `χ ≥ 1`, an unnormalized `χ`-term average `Ω = (‖c‖₁ / χ) ∑_{j=0}^{χ-1} ψ_j` (each `ψ_j`
   a phase-adjusted `ω_{f(j)}`) with `‖Ψ - Ω‖^2 ≤ (‖c‖₁^2 - 1) / χ`.
2. **Equations (414), (440), (456)** (`main.tex:412-458`): `|1 - ‖Ω‖| ≤ ε`,
   `‖Ψ - Ω / ‖Ω‖‖ ≤ 2ε`, and `‖c'‖₂^2 ≤ ε^2 / (2 (1 - ε)^2) ≤ 2ε^2` for `ε < 1/2`.
3. **Gaussian extent `ξ(Ψ)` and Lemma 5 (`lem:sparsificationmodified`, `main.tex:460-476`)**:
   canonical definition `gaussianExtent : BosonicSpace N → ℝ≥0∞` as the infimum of `‖c‖₁^2` over
   finite pure-Gaussian decompositions, with `1 ≤ gaussianExtent Ψ` for unit states,
   `gaussianExtent (gaussianPureState Γ d) = 1`, and the strict-inequality sparsification theorem
   for every `χ > 2 ξ(Ψ) / ε^2`.
4. **Total-variation `L₁`-norm identity and POVM perturbation (`main.tex:488-507`)**: proves
   `‖μ - ν‖₁ = 2 sup_{X ∈ Σ} |μ(X) - ν(X)|` from Mathlib's `SignedMeasure.toJordanDecomposition`
   and `‖μ^M_Ψ - μ^M_{Ψ'}‖₁ ≤ 4 ‖Ψ - Ψ'‖ ≤ 8ε`.
5. **Corollary 6 (`cor:gaussiansuperpositionsampling_extent`, `main.tex:480-509`)**: running
   Corollary 1 on an `ε`-sparsification of `Ψ` produces a sample from a distribution `8ε`-close to
   `μ^{het}_Ψ` in `L₁`-norm with success probability `≥ 1 - δ` and runtime
   `O(N^3 ξ(Ψ)^3 ε^{-4} log(1/δ))`.

## Main definitions

* `Papers.arxiv_2501_17071.IsGaussianDecomposition`: finite decomposition of `Ψ ∈ L²(ℝ^N)` into
  canonically phased pure Gaussian states.
* `Papers.arxiv_2501_17071.gaussianExtent`: the Gaussian extent `ξ(Ψ) ∈ ℝ≥0∞`.
* `Papers.arxiv_2501_17071.measureL1Dist`: `L₁` (total-variation) distance between finite
  measures via `SignedMeasure.totalVariation`.
* `Papers.arxiv_2501_17071.IsEpsSparsification`: `ε`-sparsification of `Ψ` (`main.tex:477-479`).

## Main results

* `Papers.arxiv_2501_17071.hilbert_sparsification`: Bravyi et al. sparsification variance bound
  in any complex Hilbert space.
* `Papers.arxiv_2501_17071.lemma_5_gaussian_sparsification`: Lemma 5
  (`lem:sparsificationmodified`).
* `Papers.arxiv_2501_17071.measureL1Dist_eq_two_mul_iSup`: `‖μ - ν‖₁ = 2 sup_X |μ(X) - ν(X)|`.
* `Papers.arxiv_2501_17071.measureL1Dist_outcomeMeasure_le`: `‖μ^M_Ψ - μ^M_{Ψ'}‖₁ ≤ 4 ‖Ψ - Ψ'‖`.
* `Papers.arxiv_2501_17071.exists_isEpsSparsification`: existence of an `ε`-sparsification.
* `Papers.arxiv_2501_17071.corollary_6_gaussian_extent_sampling`: Corollary 6.
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

section HilbertSparsification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact finite-product marginal sum identity for coordinate `i`:
`∑ f : Fin χ → Fin r, (∏ t, p (f t)) * g (f i) = ∑ k, p k * g k` whenever `∑ k, p k = 1`. -/
private lemma sum_pi_prod_mul_single {χ r : ℕ} {p : Fin r → ℝ} (hp : ∑ k : Fin r, p k = 1)
    (i : Fin χ) (g : Fin r → ℝ) :
    ∑ f : Fin χ → Fin r, (∏ t : Fin χ, p (f t)) * g (f i) = ∑ k : Fin r, p k * g k := by
  classical
  have hfactor : ∀ f : Fin χ → Fin r,
      (∏ t : Fin χ, p (f t)) * g (f i) =
        ∏ t : Fin χ, (if t = i then p (f t) * g (f t) else p (f t)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ if t = i then p (f t) * g (f t) else p (f t))
      (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun t ↦ p (f t))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∏ t ∈ Finset.univ.erase i,
        (if t = i then p (f t) * g (f t) else p (f t)) =
        ∏ t ∈ Finset.univ.erase i, p (f t) :=
      Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
    rw [hrest]
    ring
  simp_rw [hfactor]
  have hpi := (Fintype.prod_sum (fun (t : Fin χ) (k : Fin r) ↦
    if t = i then p k * g k else p k)).symm
  rw [hpi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hones : ∏ t ∈ Finset.univ.erase i,
      (∑ k : Fin r, if t = i then p k * g k else p k) = 1 := by
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have hne : t ≠ i := (Finset.mem_erase.mp ht).1
    simpa [hne] using hp
  rw [hones, mul_one]

/-- Exact finite-product pair-marginal sum identity for distinct coordinates `i ≠ j`:
`∑ f, (∏ t, p (f t)) * (g₁ (f i) * g₂ (f j)) = (∑ k, p k * g₁ k) * (∑ k, p k * g₂ k)`. -/
private lemma sum_pi_prod_mul_pair {χ r : ℕ} {p : Fin r → ℝ} (hp : ∑ k : Fin r, p k = 1)
    {i j : Fin χ} (hij : i ≠ j) (g₁ g₂ : Fin r → ℝ) :
    ∑ f : Fin χ → Fin r, (∏ t : Fin χ, p (f t)) * (g₁ (f i) * g₂ (f j)) =
      (∑ k : Fin r, p k * g₁ k) * (∑ k : Fin r, p k * g₂ k) := by
  classical
  have hfactor : ∀ f : Fin χ → Fin r,
      (∏ t : Fin χ, p (f t)) * (g₁ (f i) * g₂ (f j)) =
        ∏ t : Fin χ,
          if t = i then p (f t) * g₁ (f t)
          else if t = j then p (f t) * g₂ (f t)
          else p (f t) := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ
          (fun t ↦ if t = i then p (f t) * g₁ (f t)
            else if t = j then p (f t) * g₂ (f t) else p (f t)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
        ← Finset.mul_prod_erase Finset.univ (fun t ↦ p (f t)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun t ↦ p (f t)) hj_mem]
    simp only [↓reduceIte, hij.symm]
    have hrest : ∏ t ∈ (Finset.univ.erase i).erase j,
        (if t = i then p (f t) * g₁ (f t)
         else if t = j then p (f t) * g₂ (f t) else p (f t)) =
        ∏ t ∈ (Finset.univ.erase i).erase j, p (f t) := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have h1 : t ≠ j := (Finset.mem_erase.mp ht).1
      have h2 : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp [h1, h2]
    rw [hrest]
    ring
  simp_rw [hfactor]
  have hpi := (Fintype.prod_sum (fun (t : Fin χ) (k : Fin r) ↦
    if t = i then p k * g₁ k else if t = j then p k * g₂ k else p k)).symm
  rw [hpi]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  simp only [↓reduceIte, hij.symm]
  have hones : ∏ t ∈ (Finset.univ.erase i).erase j,
      (∑ k : Fin r, if t = i then p k * g₁ k else if t = j then p k * g₂ k else p k) = 1 := by
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have h1 : t ≠ j := (Finset.mem_erase.mp ht).1
    have h2 : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simpa [h1, h2] using hp
  rw [hones, mul_one]

/-- **Sparsification lemma** ([Bravyi et al. 2019, Lemma 6], `main.tex:396-408`):
Given any unit vector `Ψ = ∑_{k=0}^{r-1} c_k ω_k` in a complex Hilbert space with `‖ω_k‖ = 1` and
any `χ ≥ 1`, there exist indices `f : Fin χ → Fin r` and unit phases `θ : Fin χ → ℂ` (`‖θ j‖ = 1`)
such that `Ω := ((∑_k ‖c_k‖) / χ) • ∑_{j=0}^{χ-1} (θ j • ω (f j))` satisfies
`‖Ψ - Ω‖^2 ≤ ((∑_k ‖c_k‖)^2 - 1) / χ`. -/
theorem hilbert_sparsification {r χ : ℕ} (hχ : 0 < χ) {c : Fin r → ℂ} {ω : Fin r → H}
    (hω : ∀ k, ‖ω k‖ = 1) (hΨ : ‖∑ k : Fin r, c k • ω k‖ = 1) :
    let Ψ := ∑ k : Fin r, c k • ω k
    let L₁ := ∑ k : Fin r, ‖c k‖
    ∃ (f : Fin χ → Fin r) (θ : Fin χ → ℂ),
      (∀ j, ‖θ j‖ = 1) ∧
      ‖Ψ - (((L₁ / (χ : ℝ)) : ℝ) : ℂ) • ∑ j : Fin χ, θ j • ω (f j)‖ ^ 2 ≤
        (L₁ ^ 2 - 1) / (χ : ℝ) := by
  classical
  intro Ψ L₁
  have hL₁_ge1 : 1 ≤ L₁ := by
    calc (1 : ℝ) = ‖∑ k : Fin r, c k • ω k‖ := hΨ.symm
      _ ≤ ∑ k : Fin r, ‖c k • ω k‖ := norm_sum_le _ _
      _ = ∑ k : Fin r, ‖c k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, hω k, mul_one]
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁_ge1
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  -- Phase-absorbed unit vectors `u k = φ k • ω k` and probability weights `p k = ‖c k‖ / L₁`.
  let φ : Fin r → ℂ := fun k ↦ if c k = 0 then 1 else c k / (‖c k‖ : ℂ)
  have hφ_norm : ∀ k, ‖φ k‖ = 1 := fun k ↦ by
    dsimp [φ]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  let u : Fin r → H := fun k ↦ φ k • ω k
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by rw [norm_smul, hφ_norm k, hω k, mul_one]
  let p : Fin r → ℝ := fun k ↦ ‖c k‖ / L₁
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ div_nonneg (norm_nonneg _) hL₁_pos.le
  have hp_sum : ∑ k : Fin r, p k = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hL₁_pos.ne'
  have hmean : ∑ k : Fin r, (p k : ℂ) • ((L₁ : ℂ) • u k - Ψ) = 0 := by
    have hterm : ∀ k : Fin r, (p k : ℂ) • ((L₁ : ℂ) • u k) = c k • ω k := fun k ↦ by
      rw [smul_smul, smul_smul]
      congr 1
      dsimp [p, φ]
      split_ifs with h0
      · simp [h0]
      · have hLne : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁_pos.ne'
        have hcne : (‖c k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        push_cast
        field_simp [hLne, hcne]
    simp_rw [smul_sub, Finset.sum_sub_distrib, hterm, ← Finset.sum_smul]
    have hsum_c : (∑ k : Fin r, (p k : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
    rw [hsum_c, one_smul, sub_self]
  -- Define product weights `w f = ∏ i, p (f i)` and candidate vectors `Ω f`.
  let w : (Fin χ → Fin r) → ℝ := fun f ↦ ∏ i : Fin χ, p (f i)
  have hw_nn : ∀ f, 0 ≤ w f := fun f ↦ Finset.prod_nonneg fun i _ ↦ hp_nn (f i)
  have hw_sum : ∑ f : Fin χ → Fin r, w f = 1 := by
    have := (Fintype.prod_sum (fun (_ : Fin χ) (k : Fin r) ↦ p k)).symm
    simpa [w, hp_sum] using this
  let Z : Fin r → H := fun k ↦ (L₁ : ℂ) • u k - Ψ
  let Ω : (Fin χ → Fin r) → H := fun f ↦ (((L₁ / (χ : ℝ)) : ℝ) : ℂ) • ∑ j : Fin χ, u (f j)
  -- Express `Ω f - Ψ = (1 / χ) • ∑ j, Z (f j)` and compute `∑ f, w f * ‖Ω f - Ψ‖^2`.
  have hdiff_eq : ∀ f : Fin χ → Fin r,
      Ω f - Ψ = (((χ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j : Fin χ, Z (f j) := by
    intro f
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, ← Finset.smul_sum, smul_smul, Ω]
    congr 1
    · congr 1; push_cast; ring
    · have hne : (χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hχ.ne'
      push_cast
      rw [inv_mul_cancel₀ hne, one_smul]
  have hnorm_expand : ∀ f : Fin χ → Fin r,
      ‖Ω f - Ψ‖ ^ 2 =
        (χ : ℝ)⁻¹ ^ 2 *
          (∑ i : Fin χ, ∑ j : Fin χ, (⟪Z (f i), Z (f j)⟫_ℂ).re) := by
    intro f
    rw [hdiff_eq f, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hχ_pos.le),
      mul_pow]
    congr 1
    have hsq : ‖∑ j : Fin χ, Z (f j)‖ ^ 2 =
      (⟪∑ i : Fin χ, Z (f i), ∑ j : Fin χ, Z (f j)⟫_ℂ).re := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ j : Fin χ, Z (f j))).symm
    rw [hsq, sum_inner]
    simp_rw [inner_sum, Complex.re_sum]
  -- Compute exact expectation of cross terms `i ≠ j` (0!) and diagonal terms `i = j` (`L₁^2 - 1`!).
  have hcross_zero : ∀ {i j : Fin χ}, i ≠ j →
      ∑ f : Fin χ → Fin r, w f * (⟪Z (f i), Z (f j)⟫_ℂ).re = 0 := by
    intro i j hij
    -- Evaluate `∑ f, w f * ⟪Z (f i), Z (f j)⟫_ℂ` in `ℂ` by taking `re` of `0`!
    -- Even cleaner: write `Re ⟪a, b⟫ = Re a_0 ...` — no, just use `sum_pi_prod_mul_pair` on `re`
    -- and `im` of `⟪Z k, v⟫`?
    -- Wait: prove the complex identity directly via `Fintype.prod_sum` on `Fin χ → Fin r → ℂ`!
    have hC : ∑ f : Fin χ → Fin r, (w f : ℂ) * ⟪Z (f i), Z (f j)⟫_ℂ = 0 := by
      have hsub : ∀ f : Fin χ → Fin r,
          (w f : ℂ) * ⟪Z (f i), Z (f j)⟫_ℂ =
            (∏ t ∈ (Finset.univ.erase i).erase j, (p (f t) : ℂ)) *
              ⟪(p (f i) : ℂ) • Z (f i), (p (f j) : ℂ) • Z (f j)⟫_ℂ := by
        intro f
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        dsimp [w]
        rw [Complex.ofReal_prod,
          ← Finset.mul_prod_erase Finset.univ (fun t ↦ (p (f t) : ℂ)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun t ↦ (p (f t) : ℂ)) hj_mem]
        ring
      simp_rw [hsub]
      -- Split `Fin χ → Fin r` by values at `i`, `j`, and the remaining coordinates!
      -- Even simpler: group by `a = f i`, `b = f j` using `Finset.sum_fiberwise` / indicator!
      have hgroup :
          ∑ f : Fin χ → Fin r,
              (∏ t ∈ (Finset.univ.erase i).erase j, (p (f t) : ℂ)) *
                ⟪(p (f i) : ℂ) • Z (f i), (p (f j) : ℂ) • Z (f j)⟫_ℂ =
            ∑ a : Fin r, ∑ b : Fin r,
              (∑ f : Fin χ → Fin r,
                (if f i = a ∧ f j =
                  b then ∏ t ∈ (Finset.univ.erase i).erase j, (p (f t) : ℂ) else 0)) *
                ⟪(p a : ℂ) • Z a, (p b : ℂ) • Z b⟫_ℂ := by
        simp_rw [Finset.sum_mul]
        conv_rhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_eq_single (f i)]
        · rw [Finset.sum_eq_single (f j)]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hj'; exact False.elim (hj' (Finset.mem_univ _))
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
        · intro hi'; exact False.elim (hi' (Finset.mem_univ _))
      have hinner_prod : ∀ a b : Fin r,
          ∑ f : Fin χ → Fin r,
            (if f i = a ∧ f j = b then ∏ t ∈ (Finset.univ.erase i).erase j, (p (f t) : ℂ) else 0) =
            1 := by
        intro a b
        have hterm : ∀ f : Fin χ → Fin r,
            (if f i = a ∧ f j = b then
                ∏ t ∈ (Finset.univ.erase i).erase j, (p (f t) : ℂ) else 0) =
              ∏ t : Fin χ,
                if t = i then (if f t = a then (1 : ℂ) else 0)
                else if t = j then (if f t = b then (1 : ℂ) else 0)
                else (p (f t) : ℂ) := by
          intro f
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
          simp only [↓reduceIte, hij.symm]
          have hrest : ∏ t ∈ (Finset.univ.erase i).erase j,
              (if t = i then (if f t = a then (1 : ℂ) else 0)
               else if t = j then (if f t = b then (1 : ℂ) else 0)
               else (p (f t) : ℂ)) =
              ∏ t ∈ (Finset.univ.erase i).erase j, (p (f t) : ℂ) := by
            refine Finset.prod_congr rfl fun t ht ↦ ?_
            have h1 : t ≠ j := (Finset.mem_erase.mp ht).1
            have h2 : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            simp [h1, h2]
          rw [hrest]
          by_cases hfa : f i = a <;> by_cases hfb : f j = b <;> simp [hfa, hfb]
        simp_rw [hterm]
        let g : Fin χ → Fin r → ℂ := fun t v ↦
          if t = i then (if v = a then 1 else 0)
          else if t = j then (if v = b then 1 else 0)
          else (p v : ℂ)
        change ∑ x : Fin χ → Fin r, ∏ t : Fin χ, g t (x t) = 1
        rw [← Fintype.prod_sum g]
        refine Finset.prod_eq_one fun t _ ↦ ?_
        by_cases h1 : t = i
        · simp [g, h1]
        · by_cases h2 : t = j
          · simp [g, h2]
          · simp [g, h1, h2, ← Complex.ofReal_sum, hp_sum]
      rw [hgroup]
      simp_rw [hinner_prod, one_mul, ← inner_sum, ← sum_inner]
      change ⟪∑ x : Fin r, (p x : ℂ) • ((L₁ : ℂ) • u x - Ψ), _⟫_ℂ = 0
      rw [hmean, inner_zero_left]
    have hre := congrArg Complex.re hC
    simpa [Complex.re_sum, Complex.re_ofReal_mul] using hre
  have hdiag_val : ∀ i : Fin χ,
      ∑ f : Fin χ → Fin r, w f * (⟪Z (f i), Z (f i)⟫_ℂ).re = L₁ ^ 2 - 1 := by
    intro i
    rw [sum_pi_prod_mul_single hp_sum i fun k ↦ (⟪Z k, Z k⟫_ℂ).re]
    have hZ_sq : ∀ k : Fin r, (⟪Z k, Z k⟫_ℂ).re =
        L₁ ^ 2 - 2 * (⟪(L₁ : ℂ) • u k, Ψ⟫_ℂ).re + 1 := by
      intro k
      have h1 : (⟪Z k, Z k⟫_ℂ).re = ‖(L₁ : ℂ) • u k - Ψ‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) (Z k)
      rw [h1, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hL₁_pos.le, hu_norm k, mul_one, hΨ, one_pow]
      rfl
    simp_rw [hZ_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]
    have hcross_mean : ∑ k : Fin r, p k * (2 * (⟪(L₁ : ℂ) • u k, Ψ⟫_ℂ).re) = 2 := by
      have hlin : ∑ k : Fin r, (p k : ℂ) • ((L₁ : ℂ) • u k) = Ψ := by
        have h := hmean
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h
        have h1 : (∑ k : Fin r, (p k : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
        rw [h1, one_smul, sub_eq_zero] at h
        exact h
      have hinner1 : (⟪∑ k : Fin r, (p k : ℂ) • ((L₁ : ℂ) • u k), Ψ⟫_ℂ).re = 1 := by
        rw [hlin]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) Ψ).trans (by rw [hΨ, one_pow])
      rw [sum_inner, Complex.re_sum] at hinner1
      have hterm : ∀ k : Fin r,
          p k * (2 * (⟪(L₁ : ℂ) • u k, Ψ⟫_ℂ).re) =
            2 * (⟪(p k : ℂ) • ((L₁ : ℂ) • u k), Ψ⟫_ℂ).re := fun k ↦ by
        simp only [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum, hinner1, mul_one]
    rw [hcross_mean]
    ring
  -- Combine into the exact average `∑ f, w f * ‖Ω f - Ψ‖^2 = (L₁^2 - 1) / χ`!
  have havg : ∑ f : Fin χ → Fin r, w f * ‖Ω f - Ψ‖ ^ 2 = (L₁ ^ 2 - 1) / (χ : ℝ) := by
    simp_rw [hnorm_expand]
    have hrearr :
        ∑ f : Fin χ → Fin r,
            w f * ((χ : ℝ)⁻¹ ^ 2 * ∑ i : Fin χ, ∑ j : Fin χ, (⟪Z (f i), Z (f j)⟫_ℂ).re) =
          (χ : ℝ)⁻¹ ^ 2 *
            ∑ i : Fin χ, ∑ j : Fin χ, ∑ f : Fin χ → Fin r, w f * (⟪Z (f i), Z (f j)⟫_ℂ).re := by
      calc ∑ f : Fin χ → Fin r,
            w f * ((χ : ℝ)⁻¹ ^ 2 * ∑ i : Fin χ, ∑ j : Fin χ, (⟪Z (f i), Z (f j)⟫_ℂ).re)
          = (χ : ℝ)⁻¹ ^ 2 *
              ∑ f : Fin χ → Fin r, ∑ i : Fin χ, ∑ j : Fin χ,
                w f * (⟪Z (f i), Z (f j)⟫_ℂ).re := by
            simp_rw [mul_left_comm (w _), ← Finset.mul_sum]
        _ = (χ : ℝ)⁻¹ ^ 2 *
              ∑ i : Fin χ, ∑ j : Fin χ, ∑ f : Fin χ → Fin r,
                w f * (⟪Z (f i), Z (f j)⟫_ℂ).re := by
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hrearr]
    have hinner_sum : ∀ i : Fin χ,
        ∑ j : Fin χ, ∑ f : Fin χ → Fin r, w f * (⟪Z (f i), Z (f j)⟫_ℂ).re = L₁ ^ 2 - 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · exact hdiag_val i
      · intro j _ hji; exact hcross_zero (Ne.symm hji)
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hχ_pos.ne']
  -- Finite weighted pigeonhole: there exists `f` with `‖Ω f - Ψ‖^2 ≤ (L₁^2 - 1) / χ`!
  have hex : ∃ f : Fin χ → Fin r, ‖Ω f - Ψ‖ ^ 2 ≤ (L₁ ^ 2 - 1) / (χ : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : (L₁ ^ 2 - 1) / (χ : ℝ) < ∑ f : Fin χ → Fin r, w f * ‖Ω f - Ψ‖ ^ 2 := by
      have hpos_f : ∃ f : Fin χ → Fin r, 0 < w f := by
        by_contra h0
        push Not at h0
        have hzero : ∀ f, w f = 0 := fun f ↦ le_antisymm (h0 f) (hw_nn f)
        have : (1 : ℝ) = 0 := by rw [← hw_sum]; exact Finset.sum_eq_zero fun f _ ↦ hzero f
        norm_num at this
      obtain ⟨f₀, hf₀⟩ := hpos_f
      calc (L₁ ^ 2 - 1) / (χ : ℝ)
          = ∑ f : Fin χ → Fin r, w f * ((L₁ ^ 2 - 1) / (χ : ℝ)) := by
              rw [← Finset.sum_mul, hw_sum, one_mul]
        _ < ∑ f : Fin χ → Fin r, w f * ‖Ω f - Ψ‖ ^ 2 :=
            Finset.sum_lt_sum (fun f _ ↦ mul_le_mul_of_nonneg_left (hall f).le (hw_nn f))
              ⟨f₀, Finset.mem_univ f₀, mul_lt_mul_of_pos_left (hall f₀) hf₀⟩
    linarith
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, fun j ↦ φ (f j), fun j ↦ hφ_norm (f j), ?_⟩
  rw [norm_sub_rev]
  exact hf

omit [InnerProductSpace ℂ H] in
/-- Eq. (`eq:normbounddist`, `main.tex:414`): if `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε`, then
`|1 - ‖Ω‖| ≤ ε`. -/
lemma abs_one_sub_norm_le {Ψ Ω : H} {ε : ℝ} (hΨ : ‖Ψ‖ = 1) (hdiff : ‖Ψ - Ω‖ ≤ ε) :
    |1 - ‖Ω‖| ≤ ε := by
  rw [← hΨ]
  exact (abs_norm_sub_norm_le Ψ Ω).trans hdiff

/-- Eq. (`eq:psipsiprimedif`, `main.tex:440`): for `‖Ψ‖ = 1`, `‖Ψ - Ω‖ ≤ ε`, and `‖Ω‖ > 0`, the
normalized state `Ψ' = ‖Ω‖⁻¹ • Ω` satisfies `‖Ψ - Ψ'‖ ≤ 2ε`. -/
lemma norm_sub_normalized_le_two_mul {Ψ Ω : H} {ε : ℝ} (hΨ : ‖Ψ‖ = 1) (hdiff : ‖Ψ - Ω‖ ≤ ε)
    (hΩ : 0 < ‖Ω‖) :
    ‖Ψ - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω)‖ ≤ 2 * ε := by
  have h1 : |1 - ‖Ω‖| ≤ ε := abs_one_sub_norm_le hΨ hdiff
  have h2 : ‖Ω - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω)‖ = |‖Ω‖ - 1| := by
    have hfac : Ω - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω) = (((1 - ‖Ω‖⁻¹ : ℝ) : ℂ) • Ω) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |1 - ‖Ω‖⁻¹| * ‖Ω‖ = |1 - ‖Ω‖⁻¹| * |‖Ω‖| := by rw [abs_of_pos hΩ]
      _ = |(1 - ‖Ω‖⁻¹) * ‖Ω‖| := (abs_mul _ _).symm
      _ = |‖Ω‖ - 1| := by congr 1; field_simp [hΩ.ne']
  calc ‖Ψ - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω)‖
      = ‖(Ψ - Ω) + (Ω - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω))‖ := by abel_nf
    _ ≤ ‖Ψ - Ω‖ + ‖Ω - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω)‖ := norm_add_le _ _
    _ = ‖Ψ - Ω‖ + |1 - ‖Ω‖| := by rw [h2, abs_sub_comm]
    _ ≤ ε + ε := add_le_add hdiff h1
    _ = 2 * ε := by ring

/-- Eq. (`eq:cprimenormbound`, `main.tex:450-456`): if `2 L₁^2 / ε^2 ≤ χ`, `|1 - ‖Ω‖| ≤ ε`, and
`0 < ε < 1/2`, then `L₁^2 / (χ * ‖Ω‖^2) ≤ ε^2 / (2 (1 - ε)^2) ≤ 2 ε^2`. -/
lemma sparsified_coeffNormSq_le {L₁ χ_r normΩ ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hχ_ge : 2 * L₁ ^ 2 / ε ^ 2 ≤ χ_r) (hχ_pos : 0 < χ_r) (hnorm : |1 - normΩ| ≤ ε) :
    L₁ ^ 2 / (χ_r * normΩ ^ 2) ≤ ε ^ 2 / (2 * (1 - ε) ^ 2) ∧
      ε ^ 2 / (2 * (1 - ε) ^ 2) ≤ 2 * ε ^ 2 := by
  have h1m_pos : 0 < 1 - ε := by linarith
  have hnorm_ge : 1 - ε ≤ normΩ := by linarith [(abs_le.mp hnorm).2]
  have hnorm_pos : 0 < normΩ := lt_of_lt_of_le h1m_pos hnorm_ge
  have h1 : L₁ ^ 2 / (χ_r * normΩ ^ 2) ≤ ε ^ 2 / (2 * (1 - ε) ^ 2) := by
    have hL_le : L₁ ^ 2 / χ_r ≤ ε ^ 2 / 2 := by
      rw [div_le_iff₀ hχ_pos]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hχ_ge
      linarith
    have hsq_le : (1 - ε) ^ 2 ≤ normΩ ^ 2 := by nlinarith
    calc L₁ ^ 2 / (χ_r * normΩ ^ 2)
        = (L₁ ^ 2 / χ_r) / normΩ ^ 2 := by rw [div_mul_eq_div_div]
      _ ≤ (ε ^ 2 / 2) / (1 - ε) ^ 2 :=
          div_le_div₀ (by positivity) hL_le (sq_pos_of_pos h1m_pos) hsq_le
      _ = ε ^ 2 / (2 * (1 - ε) ^ 2) := by rw [div_div]
  have h2 : ε ^ 2 / (2 * (1 - ε) ^ 2) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hge : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ε]
  exact ⟨h1, h2⟩

end HilbertSparsification

section GaussianExtentAndLemma5

variable {N : ℕ}

/-- A finite decomposition of `Ψ ∈ BosonicSpace N` into canonically phased pure Gaussian states
(`main.tex:387, 460`). -/
def IsGaussianDecomposition (Ψ : BosonicSpace N) (r : ℕ) (c : Fin r → ℂ)
    (Γ : Fin r → PureGaussianCovariance N) (d : Fin r → PhaseSpace N) : Prop :=
  Ψ = ∑ j : Fin r, c j • gaussianPureState (Γ j) (d j)

/-- **The Gaussian extent `ξ(Ψ)`** (`main.tex:460`): the infimum of `‖c‖₁^2 = (∑_j |c_j|)^2` over
all finite decompositions `Ψ = ∑_{j=0}^{r-1} c_j |ψ_{Γ_j, d_j}⟩` into pure Gaussian states (taking
value `∞` if `Ψ` has no finite Gaussian decomposition). -/
noncomputable def gaussianExtent (Ψ : BosonicSpace N) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ (r : ℕ) (c : Fin r → ℂ) (Γ : Fin r → PureGaussianCovariance N)
      (d : Fin r → PhaseSpace N),
    IsGaussianDecomposition Ψ r c Γ d ∧ t = ENNReal.ofReal ((∑ j : Fin r, ‖c j‖) ^ 2)}

/-- Every finite Gaussian decomposition gives an upper bound on `gaussianExtent Ψ`. -/
lemma gaussianExtent_le_of_eq {Ψ : BosonicSpace N} {r : ℕ} (c : Fin r → ℂ)
    (Γ : Fin r → PureGaussianCovariance N) (d : Fin r → PhaseSpace N)
    (hdec : Ψ = ∑ j : Fin r, c j • gaussianPureState (Γ j) (d j)) :
    gaussianExtent Ψ ≤ ENNReal.ofReal ((∑ j : Fin r, ‖c j‖) ^ 2) := by
  exact sInf_le ⟨r, c, Γ, d, hdec, rfl⟩

/-- For every normalized state `‖Ψ‖ = 1`, `1 ≤ gaussianExtent Ψ`. -/
lemma one_le_gaussianExtent {Ψ : BosonicSpace N} (hΨ : ‖Ψ‖ = 1) :
    1 ≤ gaussianExtent Ψ := by
  refine le_sInf ?_
  rintro t ⟨r, c, Γ, d, hdec, rfl⟩
  have h1 : (1 : ℝ) ≤ ∑ j : Fin r, ‖c j‖ := by
    calc (1 : ℝ) = ‖Ψ‖ := hΨ.symm
      _ = ‖∑ j : Fin r, c j • gaussianPureState (Γ j) (d j)‖ := by rw [hdec]
      _ ≤ ∑ j : Fin r, ‖c j • gaussianPureState (Γ j) (d j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin r, ‖c j‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, norm_gaussianPureState, mul_one]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Every pure Gaussian state has Gaussian extent `ξ(|ψ_{Γ, d}⟩) = 1`. -/
lemma gaussianExtent_gaussianPureState (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    gaussianExtent (gaussianPureState Γ d) = 1 := by
  refine le_antisymm ?_ (one_le_gaussianExtent (norm_gaussianPureState Γ d))
  refine sInf_le ?_
  refine ⟨1, fun _ ↦ 1, fun _ ↦ Γ, fun _ ↦ d, ?_, ?_⟩
  · simp [IsGaussianDecomposition]
  · simp

/-- **Lemma 5** (`lem:sparsificationmodified`, `main.tex:462-476`):
Let `|Ψ⟩ ∈ L²(ℝ^N)` be a unit state, `0 < ε < 1/2`, and `χ : ℕ` satisfy the strict inequality
`2 ξ(Ψ) / ε^2 < χ` (in `ℝ≥0∞`, which in particular implies `ξ(Ψ) < ∞`). Then there exist
`c' : Fin χ → ℂ` and pure Gaussian parameters `(Γ', d')` such that the normalized state
`|Ψ'⟩ = ∑_{j=0}^{χ-1} c'_j |ψ_{Γ'_j, d'_j}⟩` satisfies `‖Ψ - Ψ'‖ ≤ 2ε` and
`‖c'‖₂ ≤ √2 ε` (equivalently `‖c'‖₂^2 ≤ 2 ε^2`). -/
theorem lemma_5_gaussian_sparsification {Ψ : BosonicSpace N} (hΨ : ‖Ψ‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) {χ : ℕ}
    (hχ_gt : ENNReal.ofReal (2 / ε ^ 2) * gaussianExtent Ψ < (χ : ℝ≥0∞)) :
    ∃ (c' : Fin χ → ℂ) (Γ' : Fin χ → PureGaussianCovariance N) (d' : Fin χ → PhaseSpace N),
      ‖∑ j : Fin χ, c' j • gaussianPureState (Γ' j) (d' j)‖ = 1 ∧
      ‖Ψ - ∑ j : Fin χ, c' j • gaussianPureState (Γ' j) (d' j)‖ ≤ 2 * ε ∧
      coeffNormSq c' ≤ 2 * ε ^ 2 ∧
      Real.sqrt (coeffNormSq c') ≤ Real.sqrt 2 * ε := by
  -- From the strict inequality `2 / ε^2 * sInf S < χ`, pick a decomposition with `2 L₁^2 / ε^2 ≤
  -- χ`.
  have h2ε_pos : 0 < 2 / ε ^ 2 := div_pos two_pos (sq_pos_of_pos hε0)
  have h2ε_ne0 : ENNReal.ofReal (2 / ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr h2ε_pos).ne'
  have h2ε_top : ENNReal.ofReal (2 / ε ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hχ_pos : 0 < χ := by
    by_contra h0
    have hχ0 : χ = 0 := Nat.eq_zero_of_not_pos h0
    subst hχ0
    simp at hχ_gt
  have hlt_ext : gaussianExtent Ψ < (χ : ℝ≥0∞) / ENNReal.ofReal (2 / ε ^ 2) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl h2ε_ne0) (Or.inl h2ε_top), mul_comm]
    exact hχ_gt
  obtain ⟨t, ⟨r, c, Γ, d, hdec, rfl⟩, ht_lt⟩ := sInf_lt_iff.mp hlt_ext
  set L₁ : ℝ := ∑ k : Fin r, ‖c k‖
  have hL₁_ge1 : 1 ≤ L₁ := by
    calc (1 : ℝ) = ‖Ψ‖ := hΨ.symm
      _ = ‖∑ k : Fin r, c k • gaussianPureState (Γ k) (d k)‖ := by rw [hdec]
      _ ≤ ∑ k : Fin r, ‖c k • gaussianPureState (Γ k) (d k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin r, ‖c k‖ := Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_smul, norm_gaussianPureState, mul_one]
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁_ge1
  have hχ_ge : 2 * L₁ ^ 2 / ε ^ 2 ≤ (χ : ℝ) := by
    have hmul_lt : ENNReal.ofReal (2 / ε ^ 2) * ENNReal.ofReal (L₁ ^ 2) < (χ : ℝ≥0∞) := by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl h2ε_ne0) (Or.inl h2ε_top), mul_comm] at ht_lt
    rw [← ENNReal.ofReal_mul h2ε_pos.le, ← ENNReal.ofReal_natCast] at hmul_lt
    have hreal := (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hχ_pos)).mp hmul_lt
    linarith [show 2 / ε ^ 2 * L₁ ^ 2 = 2 * L₁ ^ 2 / ε ^ 2 by ring]
  -- Apply `hilbert_sparsification` to the decomposition `hdec`!
  have hΨ_sum : ‖∑ k : Fin r, c k • gaussianPureState (Γ k) (d k)‖ = 1 := by rwa [← hdec]
  obtain ⟨f, θ, hθ_norm, hdiff_sq⟩ := hilbert_sparsification hχ_pos
    (fun k ↦ norm_gaussianPureState (Γ k) (d k)) hΨ_sum
  rw [← hdec] at hdiff_sq
  set Ω : BosonicSpace N :=
    (((L₁ / (χ : ℝ)) : ℝ) : ℂ) • ∑ j : Fin χ, θ j • gaussianPureState (Γ (f j)) (d (f j))
  have hdiff_le : ‖Ψ - Ω‖ ≤ ε := by
    have hχ_r_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ_pos
    have hsq_le : ‖Ψ - Ω‖ ^ 2 ≤ ε ^ 2 := by
      calc ‖Ψ - Ω‖ ^ 2 ≤ (L₁ ^ 2 - 1) / (χ : ℝ) := hdiff_sq
        _ ≤ L₁ ^ 2 / (χ : ℝ) := div_le_div_of_nonneg_right (by linarith) hχ_r_pos.le
        _ ≤ ε ^ 2 / 2 := by
            rw [div_le_iff₀ hχ_r_pos]
            have hmul := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hχ_ge
            linarith
        _ ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    nlinarith [norm_nonneg (Ψ - Ω)]
  have hnorm_abs : |1 - ‖Ω‖| ≤ ε := abs_one_sub_norm_le hΨ hdiff_le
  have hΩ_pos : 0 < ‖Ω‖ := by linarith [(abs_le.mp hnorm_abs).2]
  have hΨ'_diff : ‖Ψ - (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω)‖ ≤ 2 * ε :=
    norm_sub_normalized_le_two_mul hΨ hdiff_le hΩ_pos
  -- Absorb the unit phases `θ j` into `c' j = (L₁ / (χ * ‖Ω‖)) * θ j` (`|c' j| = L₁ / (χ * ‖Ω‖)`)!
  let c' : Fin χ → ℂ := fun j ↦ (((L₁ / ((χ : ℝ) * ‖Ω‖)) : ℝ) : ℂ) * θ j
  let Γ' : Fin χ → PureGaussianCovariance N := fun j ↦ Γ (f j)
  let d' : Fin χ → PhaseSpace N := fun j ↦ d (f j)
  have hΨ'_eq : ∑ j : Fin χ, c' j • gaussianPureState (Γ' j) (d' j) =
      (((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω) := by
    simp only [Ω, c', Γ', d', smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    ring
  have hΨ'_norm : ‖∑ j : Fin χ, c' j • gaussianPureState (Γ' j) (d' j)‖ = 1 := by
    rw [hΨ'_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΩ_pos.le),
      inv_mul_cancel₀ hΩ_pos.ne']
  have hc'_normSq : coeffNormSq c' = L₁ ^ 2 / ((χ : ℝ) * ‖Ω‖ ^ 2) := by
    rw [coeffNormSq_eq_sum]
    have hterm : ∀ j : Fin χ, ‖c' j‖ ^ 2 = (L₁ / ((χ : ℝ) * ‖Ω‖)) ^ 2 := fun j ↦ by
      simp only [c', norm_mul, Complex.norm_real, Real.norm_eq_abs, hθ_norm j, mul_one, sq_abs]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hχ_ne : (χ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hχ_pos).ne'
    field_simp [hχ_ne, hΩ_pos.ne']
  have hc'_le : coeffNormSq c' ≤ 2 * ε ^ 2 := by
    rw [hc'_normSq]
    have hsp := sparsified_coeffNormSq_le hε0 hε_half hχ_ge (Nat.cast_pos.mpr hχ_pos) hnorm_abs
    exact hsp.1.trans hsp.2
  have hsqrt_le : Real.sqrt (coeffNormSq c') ≤ Real.sqrt 2 * ε := by
    calc Real.sqrt (coeffNormSq c')
        ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hc'_le
      _ = Real.sqrt 2 * Real.sqrt (ε ^ 2) := Real.sqrt_mul two_pos.le _
      _ = Real.sqrt 2 * ε := by rw [Real.sqrt_sq hε0.le]
  exact ⟨c', Γ', d', hΨ'_norm, hΨ'_eq ▸ hΨ'_diff, hc'_le, hsqrt_le⟩

end GaussianExtentAndLemma5

section TotalVariationAndCorollary6

/-- The `L₁` (total-variation) distance `‖μ - ν‖₁ = |μ - ν|(Ω)` between two finite measures,
defined canonically via Mathlib's `SignedMeasure.totalVariation`. -/
noncomputable def measureL1Dist {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ≥0∞ :=
  (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ

/-- **Scheffé / Jordan `L₁`-norm identity (`main.tex:504-505`)**:
for any two probability measures `μ, ν` on `(Ω, Σ)`,
`‖μ - ν‖₁ = 2 * sup_{X ∈ Σ} |μ(X) - ν(X)|`. -/
theorem measureL1Dist_eq_two_mul_iSup {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureL1Dist μ ν =
      2 * ⨆ (X : Set Ω) (_ : MeasurableSet X), ENNReal.ofReal |μ.real X - ν.real X| := by
  set s : SignedMeasure Ω := μ.toSignedMeasure - ν.toSignedMeasure
  have hs_apply : ∀ {X : Set Ω}, MeasurableSet X → s X = μ.real X - ν.real X := by
    intro X hX
    simp [s, hX]
  have hs_univ : s Set.univ = 0 := by
    rw [hs_apply MeasurableSet.univ, probReal_univ, probReal_univ, sub_self]
  obtain ⟨P, hP_meas, hP_pos, hP_neg, hpos_eq, hneg_eq⟩ := s.toJordanDecomposition_spec
  have hpos_sub : ∀ {A : Set Ω}, A ⊆ P → 0 ≤ s A := fun hAP ↦
    VectorMeasure.nonneg_of_zero_le_restrict s
      (VectorMeasure.restrict_le_restrict_subset _ _ hP_meas hP_pos hAP)
  have hneg_sub : ∀ {A : Set Ω}, A ⊆ Pᶜ → s A ≤ 0 := fun hAP ↦
    VectorMeasure.nonpos_of_restrict_le_zero s
      (VectorMeasure.restrict_le_restrict_subset _ _ hP_meas.compl hP_neg hAP)
  have hsP_nonneg : 0 ≤ s P := hpos_sub (Set.Subset.refl P)
  have hsPc_eq : s Pᶜ = -s P := by
    have hadd : s P + s Pᶜ = s Set.univ := by
      rw [← VectorMeasure.of_union disjoint_compl_right hP_meas hP_meas.compl, Set.union_compl_self]
    linarith
  have hpos_univ : s.toJordanDecomposition.posPart Set.univ = ENNReal.ofReal (s P) := by
    rw [hpos_eq, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ MeasurableSet.univ,
      ← ENNReal.ofReal_coe_nnreal]
    simp
  have hneg_univ : s.toJordanDecomposition.negPart Set.univ = ENNReal.ofReal (s P) := by
    rw [hneg_eq, SignedMeasure.toMeasureOfLEZero_apply _ _ _ MeasurableSet.univ,
      ← ENNReal.ofReal_coe_nnreal]
    simp [hsPc_eq]
  have htv : measureL1Dist μ ν = 2 * ENNReal.ofReal (s P) := by
    rw [measureL1Dist, SignedMeasure.totalVariation, add_apply, hpos_univ, hneg_univ,
      two_mul]
  rw [htv]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iSup_of_le P (le_iSup_of_le hP_meas ?_)
    rw [← hs_apply hP_meas, abs_of_nonneg hsP_nonneg]
  · refine iSup₂_le fun X hX ↦ ?_
    have hsplit : s X = s (X ∩ P) + s (X ∩ Pᶜ) := by
      have hunion : (X ∩ P) ∪ (X ∩ Pᶜ) = X := Set.inter_union_compl X P
      conv_lhs => rw [← hunion]
      exact VectorMeasure.of_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        disjoint_compl_right) (hX.inter hP_meas) (hX.inter hP_meas.compl)
    have h1_nn : 0 ≤ s (X ∩ P) := hpos_sub Set.inter_subset_right
    have h1_le : s (X ∩ P) ≤ s P := by
      have hdiff : s (P \ (X ∩ P)) ≥ 0 := hpos_sub Set.sdiff_subset
      have hunion : (X ∩ P) ∪ (P \ (X ∩ P)) = P := Set.union_sdiff_cancel Set.inter_subset_right
      have hsum : s (X ∩ P) + s (P \ (X ∩ P)) = s P := by
        rw [← VectorMeasure.of_union disjoint_sdiff_self_right (hX.inter hP_meas)
          (hP_meas.diff (hX.inter hP_meas)), hunion]
      linarith
    have h2_np : s (X ∩ Pᶜ) ≤ 0 := hneg_sub Set.inter_subset_right
    have h2_ge : -s P ≤ s (X ∩ Pᶜ) := by
      have hdiff : s (Pᶜ \ (X ∩ Pᶜ)) ≤ 0 := hneg_sub Set.sdiff_subset
      have hunion : (X ∩ Pᶜ) ∪ (Pᶜ \ (X ∩ Pᶜ)) = Pᶜ :=
        Set.union_sdiff_cancel Set.inter_subset_right
      have hsum : s (X ∩ Pᶜ) + s (Pᶜ \ (X ∩ Pᶜ)) = s Pᶜ := by
        rw [← VectorMeasure.of_union disjoint_sdiff_self_right (hX.inter hP_meas.compl)
          (hP_meas.compl.diff (hX.inter hP_meas.compl)), hunion]
      linarith
    have habs : |μ.real X - ν.real X| ≤ s P := by
      rw [← hs_apply hX, hsplit, abs_le]
      constructor <;> linarith
    exact ENNReal.ofReal_le_ofReal habs

/-- POVM outcome perturbation bound (`main.tex:489-499`):
for any POVM `M`, any unit states `Ψ, Ψ'`, and any measurable `X`,
`|μ^M_Ψ(X) - μ^M_{Ψ'}(X)| ≤ 2 ‖Ψ - Ψ'‖`. -/
theorem povm_outcomeMeasure_real_sub_le {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace Ω]
    (M : POVM H Ω) {Ψ Ψ' : H} (hΨ : ‖Ψ‖ = 1) (hΨ' : ‖Ψ'‖ = 1)
    {X : Set Ω} (hX : MeasurableSet X) :
    |(M.outcomeMeasure Ψ).real X - (M.outcomeMeasure Ψ').real X| ≤ 2 * ‖Ψ - Ψ'‖ := by
  have hr1 : (M.outcomeMeasure Ψ).real X = (⟪Ψ, M.effect X Ψ⟫_ℂ).re := by
    rw [Measure.real, M.outcomeMeasure_apply Ψ hX,
      ENNReal.toReal_ofReal (M.inner_effect_nonneg hX Ψ)]
  have hr2 : (M.outcomeMeasure Ψ').real X = (⟪Ψ', M.effect X Ψ'⟫_ℂ).re := by
    rw [Measure.real, M.outcomeMeasure_apply Ψ' hX,
      ENNReal.toReal_ofReal (M.inner_effect_nonneg hX Ψ')]
  rw [hr1, hr2]
  have hnormM : ‖M.effect X‖ ≤ 1 := M.norm_effect_le_one hX
  have hdiff_c : ⟪Ψ, M.effect X Ψ⟫_ℂ - ⟪Ψ', M.effect X Ψ'⟫_ℂ =
      ⟪Ψ, M.effect X (Ψ - Ψ')⟫_ℂ + ⟪Ψ - Ψ', M.effect X Ψ'⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]; ring
  have h1 : ‖⟪Ψ, M.effect X (Ψ - Ψ')⟫_ℂ‖ ≤ ‖Ψ - Ψ'‖ := by
    calc ‖⟪Ψ, M.effect X (Ψ - Ψ')⟫_ℂ‖
        ≤ ‖Ψ‖ * ‖M.effect X (Ψ - Ψ')‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖M.effect X‖ * ‖Ψ - Ψ'‖) := by
            rw [hΨ, one_mul, one_mul]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (1 * ‖Ψ - Ψ'‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnormM (norm_nonneg _)) zero_le_one
      _ = ‖Ψ - Ψ'‖ := by ring
  have h2 : ‖⟪Ψ - Ψ', M.effect X Ψ'⟫_ℂ‖ ≤ ‖Ψ - Ψ'‖ := by
    calc ‖⟪Ψ - Ψ', M.effect X Ψ'⟫_ℂ‖
        ≤ ‖Ψ - Ψ'‖ * ‖M.effect X Ψ'‖ := norm_inner_le_norm _ _
      _ ≤ ‖Ψ - Ψ'‖ * (‖M.effect X‖ * ‖Ψ'‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖Ψ - Ψ'‖ * (1 * 1) := by
            rw [hΨ']
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnormM zero_le_one) (norm_nonneg _)
      _ = ‖Ψ - Ψ'‖ := by ring
  calc |(⟪Ψ, M.effect X Ψ⟫_ℂ).re - (⟪Ψ', M.effect X Ψ'⟫_ℂ).re|
      = |(⟪Ψ, M.effect X Ψ⟫_ℂ - ⟪Ψ', M.effect X Ψ'⟫_ℂ).re| := by rw [Complex.sub_re]
    _ ≤ ‖⟪Ψ, M.effect X Ψ⟫_ℂ - ⟪Ψ', M.effect X Ψ'⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ = ‖⟪Ψ, M.effect X (Ψ - Ψ')⟫_ℂ + ⟪Ψ - Ψ', M.effect X Ψ'⟫_ℂ‖ := by rw [hdiff_c]
    _ ≤ ‖⟪Ψ, M.effect X (Ψ - Ψ')⟫_ℂ‖ + ‖⟪Ψ - Ψ', M.effect X Ψ'⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖Ψ - Ψ'‖ + ‖Ψ - Ψ'‖ := add_le_add h1 h2
    _ = 2 * ‖Ψ - Ψ'‖ := by ring

/-- `L₁`-norm POVM perturbation bound (`main.tex:504-506`):
`‖μ^M_Ψ - μ^M_{Ψ'}‖₁ ≤ 4 ‖Ψ - Ψ'‖` for any unit states `Ψ, Ψ'`. -/
theorem measureL1Dist_outcomeMeasure_le {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace Ω]
    (M : POVM H Ω) {Ψ Ψ' : H} (hΨ : ‖Ψ‖ = 1) (hΨ' : ‖Ψ'‖ = 1) :
    have : IsProbabilityMeasure (M.outcomeMeasure Ψ) := M.outcomeMeasure_isProbabilityMeasure hΨ
    have : IsProbabilityMeasure (M.outcomeMeasure Ψ') := M.outcomeMeasure_isProbabilityMeasure hΨ'
    measureL1Dist (M.outcomeMeasure Ψ) (M.outcomeMeasure Ψ') ≤
      ENNReal.ofReal (4 * ‖Ψ - Ψ'‖) := by
  have : IsProbabilityMeasure (M.outcomeMeasure Ψ) := M.outcomeMeasure_isProbabilityMeasure hΨ
  have : IsProbabilityMeasure (M.outcomeMeasure Ψ') := M.outcomeMeasure_isProbabilityMeasure hΨ'
  rw [measureL1Dist_eq_two_mul_iSup]
  have hsup : (⨆ (X : Set Ω) (_ : MeasurableSet X),
      ENNReal.ofReal |(M.outcomeMeasure Ψ).real X - (M.outcomeMeasure Ψ').real X|) ≤
      ENNReal.ofReal (2 * ‖Ψ - Ψ'‖) :=
    iSup₂_le fun X hX ↦ ENNReal.ofReal_le_ofReal (povm_outcomeMeasure_real_sub_le M hΨ hΨ' hX)
  calc 2 * (⨆ (X : Set Ω) (_ : MeasurableSet X),
        ENNReal.ofReal |(M.outcomeMeasure Ψ).real X - (M.outcomeMeasure Ψ').real X|)
      ≤ 2 * ENNReal.ofReal (2 * ‖Ψ - Ψ'‖) := mul_le_mul_of_nonneg_left hsup zero_le
    _ = ENNReal.ofReal (4 * ‖Ψ - Ψ'‖) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le]
        ring_nf

/-- An `ε`-sparsification `|Ψ'⟩ = ∑_{j=0}^{χ-1} c'_j |ψ_{Γ_j, d_j}⟩` of `|Ψ⟩ ∈ L²(ℝ^N)`
(`main.tex:477-479`): normalized, `2ε`-close to `|Ψ⟩`, with `‖c'‖₂^2 ≤ 2ε^2`, and integer rank
`χ ≤ ⌈3 ξ(Ψ) / ε^2⌉` (so `χ ≤ 3 ξ(Ψ) / ε^2 + 1`). -/
structure IsEpsSparsification {N χ : ℕ} (Ψ : BosonicSpace N) (ε : ℝ)
    (c' : Fin χ → ℂ) (Γ : Fin χ → PureGaussianCovariance N) (d : Fin χ → PhaseSpace N) : Prop where
  /-- The sparsified state `|Ψ'⟩` is normalized. -/
  norm_eq_one : ‖∑ j : Fin χ, c' j • gaussianPureState (Γ j) (d j)‖ = 1
  /-- Distance bound `‖Ψ - Ψ'‖ ≤ 2ε`. -/
  dist_le : ‖Ψ - ∑ j : Fin χ, c' j • gaussianPureState (Γ j) (d j)‖ ≤ 2 * ε
  /-- Coefficient `ℓ₂`-norm bound `‖c'‖₂^2 ≤ 2ε^2`. -/
  coeffNormSq_le : coeffNormSq c' ≤ 2 * ε ^ 2
  /-- Rank bound `χ ≤ 3 ξ(Ψ) / ε^2 + 1` (integer ceiling counterpart of `χ = 3 ξ(Ψ) / ε^2`). -/
  rank_le : (χ : ℝ≥0∞) ≤ ENNReal.ofReal (3 / ε ^ 2) * gaussianExtent Ψ + 1

/-- Every unit state `Ψ` with finite Gaussian extent admits an `ε`-sparsification for every
`0 < ε < 1/2` (`main.tex:477`), with `χ = ⌈3 ξ(Ψ) / ε^2⌉`. -/
theorem exists_isEpsSparsification {N : ℕ} {Ψ : BosonicSpace N} (hΨ : ‖Ψ‖ = 1)
    (hfin : gaussianExtent Ψ ≠ ∞) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    let χ : ℕ := Nat.ceil (3 * (gaussianExtent Ψ).toReal / ε ^ 2)
    ∃ (c' : Fin χ → ℂ) (Γ : Fin χ → PureGaussianCovariance N) (d : Fin χ → PhaseSpace N),
      IsEpsSparsification Ψ ε c' Γ d := by
  intro χ
  have hξ1 : 1 ≤ (gaussianExtent Ψ).toReal := by
    have h1 := one_le_gaussianExtent hΨ
    have := ENNReal.toReal_mono hfin h1
    simpa using this
  have hξ_pos : 0 < (gaussianExtent Ψ).toReal := lt_of_lt_of_le zero_lt_one hξ1
  have hgt : ENNReal.ofReal (2 / ε ^ 2) * gaussianExtent Ψ < (χ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (div_nonneg two_pos.le (sq_nonneg ε)),
      ← ENNReal.ofReal_natCast]
    have hlt_r : 2 / ε ^ 2 * (gaussianExtent Ψ).toReal < (χ : ℝ) := by
      have hceil : 3 * (gaussianExtent Ψ).toReal / ε ^ 2 ≤ (χ : ℝ) := Nat.le_ceil _
      have hpos : 0 < (gaussianExtent Ψ).toReal / ε ^ 2 := div_pos hξ_pos (sq_pos_of_pos hε0)
      linarith [show 2 / ε ^ 2 * (gaussianExtent Ψ).toReal =
        2 * ((gaussianExtent Ψ).toReal / ε ^ 2) by ring,
        show 3 * (gaussianExtent Ψ).toReal / ε ^ 2 =
          3 * ((gaussianExtent Ψ).toReal / ε ^ 2) by ring]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hlt_r) |>.mpr hlt_r
  obtain ⟨c', Γ, d, hnorm, hdist, hc2, _⟩ := lemma_5_gaussian_sparsification hΨ hε0 hε_half hgt
  refine ⟨c', Γ, d, hnorm, hdist, hc2, ?_⟩
  have hceil_le : (χ : ℝ) ≤ 3 * (gaussianExtent Ψ).toReal / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) (sq_nonneg ε)),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 3 / ε ^ 2 * (gaussianExtent Ψ).toReal =
    3 * (gaussianExtent Ψ).toReal / ε ^ 2 by ring])

/-- **Corollary 6** (`cor:gaussiansuperpositionsampling_extent`, `main.tex:480-509`):
Given a unit state `|Ψ⟩ ∈ L²(ℝ^N)`, accuracy `0 < ε < 1/2`, failure tolerance `0 < δ < 1`, and an
`ε`-sparsification `{(c'_j, Γ_j, d_j)}_{j=0}^{χ-1}` of `|Ψ⟩` (guaranteed to exist by
`exists_isEpsSparsification`), running Corollary 1's algorithm on `(c', Γ, d)`:
1. fails (`none`) with probability at most `δ` (succeeds with probability `≥ 1 - δ`),
2. conditioned on succeeding (`isSome`), produces a sample from `μ^{het}_{Ψ'}` which is `8ε`-close
   to `μ^{het}_Ψ` in `L₁`-norm (`measureL1Dist ≤ ENNReal.ofReal (8 * ε)`), and
3. for `0 < δ ≤ 1/2` and finite Gaussian extent `ξ(Ψ) < ∞`, has arithmetic runtime bounded by
   `128 * (1 + 1 / log 2) * N^3 * ξ(Ψ)^3 * ε^{-4} * log(1/δ)` (`O(N^3 ξ(Ψ)^3 ε^{-4} log(1/δ))`). -/
theorem corollary_6_gaussian_extent_sampling {N χ : ℕ} {Ψ : BosonicSpace N} (hΨ : ‖Ψ‖ = 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c' : Fin χ → ℂ} {Γ : Fin χ → PureGaussianCovariance N} {d : Fin χ → PhaseSpace N}
    (hsp : IsEpsSparsification Ψ ε c' Γ d) :
    let ψ : Fin χ → BosonicSpace N := fun j ↦ gaussianPureState (Γ j) (d j)
    let Ψ' : BosonicSpace N := ∑ j : Fin χ, c' j • ψ j
    let n : ℕ := gaussianSuperpositionTrials χ c' δ
    let hψ : ∀ j, ‖ψ j‖ = 1 := fun j ↦ norm_gaussianPureState (Γ j) (d j)
    let P := superpositionAlgorithmMeasure (heterodynePOVM N) hψ hsp.norm_eq_one n
    have : IsProbabilityMeasure ((heterodynePOVM N).toPOVM.outcomeMeasure Ψ) :=
      (heterodynePOVM N).toPOVM.outcomeMeasure_isProbabilityMeasure hΨ
    have : IsProbabilityMeasure ((heterodynePOVM N).toPOVM.outcomeMeasure Ψ') :=
      (heterodynePOVM N).toPOVM.outcomeMeasure_isProbabilityMeasure hsp.norm_eq_one
    P {ω | superpositionAlgorithmOutput ω = none} ≤ ENNReal.ofReal δ ∧
      (∀ A : Set (PhaseSpace N), MeasurableSet A →
        P[{ω | ∃ x ∈ A, superpositionAlgorithmOutput ω = some x} |
          {ω | (superpositionAlgorithmOutput ω).isSome}] =
        (heterodynePOVM N).toPOVM.outcomeMeasure Ψ' A) ∧
      measureL1Dist ((heterodynePOVM N).toPOVM.outcomeMeasure Ψ')
        ((heterodynePOVM N).toPOVM.outcomeMeasure Ψ) ≤ ENNReal.ofReal (8 * ε) ∧
      (δ ≤ 1 / 2 → gaussianExtent Ψ ≠ ∞ →
        ((n * (N ^ 3 * χ ^ 2) : ℕ) : ℝ) ≤
          128 * (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 * (gaussianExtent Ψ).toReal ^ 3 *
            ε ^ (-4 : ℤ) * Real.log (1 / δ)) := by
  intro ψ Ψ' n hψ P
  have : IsProbabilityMeasure ((heterodynePOVM N).toPOVM.outcomeMeasure Ψ) :=
    (heterodynePOVM N).toPOVM.outcomeMeasure_isProbabilityMeasure hΨ
  have : IsProbabilityMeasure ((heterodynePOVM N).toPOVM.outcomeMeasure Ψ') :=
    (heterodynePOVM N).toPOVM.outcomeMeasure_isProbabilityMeasure hsp.norm_eq_one
  obtain ⟨_, hfail, hcond, hrun⟩ :=
    corollary_1_gaussian_superposition_sampling c' Γ d hsp.norm_eq_one hδ0 hδ1
  refine ⟨hfail, hcond, ?_, ?_⟩
  · -- `L₁`-closeness `≤ 8ε`:
    have hl1 := measureL1Dist_outcomeMeasure_le (heterodynePOVM N).toPOVM hsp.norm_eq_one hΨ
    have h4 : 4 * ‖Ψ' - Ψ‖ ≤ 8 * ε := by
      rw [norm_sub_rev]
      linarith [hsp.dist_le]
    exact hl1.trans (ENNReal.ofReal_le_ofReal h4)
  · -- Runtime bound `O(N^3 ξ(Ψ)^3 ε^{-4} log(1/δ))`:
    intro hδ_half hfin
    have hrun1 := hrun hδ_half
    have hξ1 : 1 ≤ (gaussianExtent Ψ).toReal := by
      simpa using ENNReal.toReal_mono hfin (one_le_gaussianExtent hΨ)
    have hξ_pos : 0 < (gaussianExtent Ψ).toReal := lt_of_lt_of_le zero_lt_one hξ1
    have hχ_le_r : (χ : ℝ) ≤ 4 * (gaussianExtent Ψ).toReal / ε ^ 2 := by
      have htop_rhs : ENNReal.ofReal (3 / ε ^ 2) * gaussianExtent Ψ + 1 ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, ENNReal.one_ne_top⟩
      have htoReal := ENNReal.toReal_mono htop_rhs hsp.rank_le
      rw [ENNReal.toReal_natCast, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ENNReal.one_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (by norm_num) (sq_nonneg ε)),
        ENNReal.toReal_one] at htoReal
      have h1_le : (1 : ℝ) ≤ (gaussianExtent Ψ).toReal / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε0)]
        nlinarith
      linarith [show 3 / ε ^ 2 * (gaussianExtent Ψ).toReal =
        3 * ((gaussianExtent Ψ).toReal / ε ^ 2) by ring,
        show 4 * (gaussianExtent Ψ).toReal / ε ^ 2 =
        4 * ((gaussianExtent Ψ).toReal / ε ^ 2) by ring]
    have hχ3_le : (χ : ℝ) ^ 3 ≤ 64 * (gaussianExtent Ψ).toReal ^ 3 / ε ^ 6 := by
      calc (χ : ℝ) ^ 3 ≤ (4 * (gaussianExtent Ψ).toReal / ε ^ 2) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg χ) hχ_le_r 3
        _ = 64 * (gaussianExtent Ψ).toReal ^ 3 / ε ^ 6 := by ring
    have hprod_le : (χ : ℝ) ^ 3 * coeffNormSq c' ≤
        128 * (gaussianExtent Ψ).toReal ^ 3 * ε ^ (-4 : ℤ) := by
      have h1 : (χ : ℝ) ^ 3 * coeffNormSq c' ≤
          (64 * (gaussianExtent Ψ).toReal ^ 3 / ε ^ 6) * (2 * ε ^ 2) :=
        mul_le_mul hχ3_le hsp.coeffNormSq_le (coeffNormSq_nonneg c') (by positivity)
      refine h1.trans_eq ?_
      rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
      field_simp [hε0.ne']
      ring
    have hlog_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hconst_nn : 0 ≤ (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    calc ((n * (N ^ 3 * χ ^ 2) : ℕ) : ℝ)
        ≤ (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 * (χ : ℝ) ^ 3 * coeffNormSq c' * Real.log (1 / δ) :=
          hrun1
      _ = ((1 + 1 / Real.log 2) * (N : ℝ) ^ 3) * ((χ : ℝ) ^ 3 * coeffNormSq c') *
            Real.log (1 / δ) := by ring
      _ ≤ ((1 + 1 / Real.log 2) * (N : ℝ) ^ 3) *
            (128 * (gaussianExtent Ψ).toReal ^ 3 * ε ^ (-4 : ℤ)) * Real.log (1 / δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hconst_nn) hlog_nn
      _ = 128 * (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 * (gaussianExtent Ψ).toReal ^ 3 *
            ε ^ (-4 : ℤ) * Real.log (1 / δ) := by ring

end TotalVariationAndCorollary6

end Papers.arxiv_2501_17071
