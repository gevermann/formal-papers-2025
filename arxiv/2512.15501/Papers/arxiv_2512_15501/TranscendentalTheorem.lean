module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2512_15501.IndependentModel

import PaperLib.Probability.Moments.CumulantPartition
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Algebraic.Basic
import Papers.arxiv_2512_15501.Transcendental

/-!
# Theorem A: Asymptotic Cumulants for Transcendental Ratio Limits

This module formalizes the probabilistic lemmas from Section 2 and the main theorem (Theorem A)
from Section 3 of Aistleitner, Kabluchko, and Prochno (`arXiv:2512.15501v1`), showing that when
$a_{k+1} / a_k \to \eta > 1$ for a transcendental number $\eta$, the cumulants of the lacunary
cosine sum $S_n(\omega) = \sum_{k=1}^n \cos(2 \pi a_k \omega)$ behave asymptotically like those
of the independent model $\widetilde{S}_n$:

1. **Higher-order uncorrelation and independent-model moment agreement** (Lemmas 2.2 and 2.3):
   for every order $m \in \mathbb{N}$, there exists a cutoff $\ell \ge 1$ such that for all
   $u + v \le m$ and all $n \in \mathbb{N}$,
   $\mathbb{E}[S_{1,\ell}^u S_{\ell+1,n}^v] = \mathbb{E}[S_{1,\ell}^u]\,\mathbb{E}[S_{\ell+1,n}^v]$,
   and for all $u \le m$ and all $n \in \mathbb{N}$,
   $\mathbb{E}[S_{\ell+1,n}^u] = \mathbb{E}[\widetilde{S}_{\ell+1,n}^u]$.
2. **Cumulant additivity across uncorrelated blocks** (`cumulant_add_of_integral_pow_mul_pow_eq`
   and `cumulant_lacunarySum_eq_add_split`): via independent copies on the product space
   $\mu \otimes \mu$ and moment determination, higher-order uncorrelation through order $m$ implies
   $\kappa_m(X + Y) = \kappa_m(X) + \kappa_m(Y)$, yielding
   $\kappa_m(S_n) = \kappa_m(S_{1,\ell}) + (n - \ell) \widetilde{\kappa}_m$ for $n \ge \ell$.
3. **Theorem A (`cumulant_lacunarySum_sub_isBigO` and `tendsto_cumulant_lacunarySum_div`)**: for
   every $m \ge 1$, $\kappa_m(S_n) - n \widetilde{\kappa}_m = \mathcal{O}(1)$ and
   $\kappa_m(S_n) / n \to \widetilde{\kappa}_m$ as $n \to \infty$ (proved both under
   `Transcendental ℤ η` and `Transcendental ℚ η`).
4. **Non-vacuity witness**: constructs the concrete sequence
   $a_k = \lfloor (2 + L)^k \rfloor$ using Liouville's constant $L = \sum_{i=0}^\infty 2^{-i!}$,
   verifying all hypotheses and conclusions of Theorem A on a genuine lacunary integer sequence.

## Main declarations

- `Papers.arxiv_2512_15501.exists_cutoff_moment_factor_and_indep`,
  `Papers.arxiv_2512_15501.exists_cutoff_moment_factor_and_indep_of_transcendental_rat`
- `Papers.arxiv_2512_15501.exists_cutoff_moment_factor`,
  `Papers.arxiv_2512_15501.moment_lacunarySumRange_eq_indepCosSum`
- `Papers.arxiv_2512_15501.cumulant_add_of_integral_pow_mul_pow_eq`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_eq_add_split`,
  `Papers.arxiv_2512_15501.exists_cutoff_cumulant_lacunarySum_eq`
- `Papers.arxiv_2512_15501.cumulant_lacunarySum_sub_isBigO`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_sub_isBigO_of_transcendental_rat`,
  `Papers.arxiv_2512_15501.tendsto_cumulant_lacunarySum_div`,
  `Papers.arxiv_2512_15501.tendsto_cumulant_lacunarySum_div_of_transcendental_rat`
- `Papers.arxiv_2512_15501.transcendental_two_add_liouvilleNumber`,
  `Papers.arxiv_2512_15501.exists_transcendental_ratio_lacunary_seq`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_natFloor_liouville_isBigO`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_natFloor_liouville_tendsto`

## Source correspondence

- `Cumulants.tex` (`arXiv:2512.15501v1`):
  - Section 2:
    `exists_cutoff_moment_factor_and_indep`, `exists_cutoff_moment_factor`.
  - Section 2:
    `exists_cutoff_moment_factor_and_indep`, `moment_lacunarySumRange_eq_indepCosSum`.
  - Section 3:
    `cumulant_add_of_integral_pow_mul_pow_eq`, `cumulant_lacunarySum_eq_add_split`,
    `exists_cutoff_cumulant_lacunarySum_eq`.
  - Section 1.2 & Section 3 (`\label{th1}`, Theorem A):
    `cumulant_lacunarySum_sub_isBigO`, `cumulant_lacunarySum_sub_isBigO_of_transcendental_rat`,
    `tendsto_cumulant_lacunarySum_div`, `tendsto_cumulant_lacunarySum_div_of_transcendental_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open Asymptotics Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ProbabilityTheory Topology

/-! ### Section 2: Higher-order uncorrelation and independent-model moments -/

private lemma signInt_bool_cases (b : Bool) :
    (if b then (1 : ℤ) else -1) = 1 ∨ (if b then (1 : ℤ) else -1) = -1 := by
  cases b <;> simp

private lemma sum_grouped_by_Icc {u p q : ℕ} (a : ℕ → ℕ) (k : Fin u → ℕ)
    (hk : ∀ r : Fin u, k r ∈ Finset.Icc p q) (ε : Fin u → ℤ) :
    ∑ r : Fin u, ε r * (a (k r) : ℤ) =
      ∑ x ∈ Finset.Icc p q,
        (∑ r ∈ Finset.univ.filter (fun r ↦ k r = x), ε r) * (a x : ℤ) := by
  have hcongr :
      ∑ x ∈ Finset.Icc p q,
          (∑ r ∈ Finset.univ.filter (fun r ↦ k r = x), ε r) * (a x : ℤ) =
        ∑ x ∈ Finset.Icc p q,
          ∑ r ∈ Finset.univ.filter (fun r ↦ k r = x), ε r * (a (k r) : ℤ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  exact (Finset.sum_fiberwise_of_maps_to (fun r _ ↦ hk r) _).symm.trans hcongr.symm

/-- Simultaneous cutoff theorem combining higher-order block uncorrelation across `ℓ` and
moment agreement with the independent model above `ℓ` for a strictly increasing positive integer
sequence with transcendental ratio limit `η > 1`. -/
theorem exists_cutoff_moment_factor_and_indep {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1,
      (∀ (u v : ℕ), u + v ≤ m → ∀ (n : ℕ),
        ∫ ω, lacunarySumRange a 1 ℓ ω ^ u * lacunarySumRange a (ℓ + 1) n ω ^ v
            ∂(uniformMeasure 0 1) =
          (∫ ω, lacunarySumRange a 1 ℓ ω ^ u ∂(uniformMeasure 0 1)) *
            (∫ ω, lacunarySumRange a (ℓ + 1) n ω ^ v ∂(uniformMeasure 0 1))) ∧
      (∀ (u : ℕ), u ≤ m → ∀ (n : ℕ),
        moment (lacunarySumRange a (ℓ + 1) n) u (uniformMeasure 0 1) =
          moment (indepCosSum a (ℓ + 1) n) u indepUniformMeasure) := by
  obtain ⟨ℓ, hℓ1, hsplit, htriv⟩ :=
    exists_cutoff_diophantine_split_and_trivial hη1 hη hpos hinc hlim m
  refine ⟨ℓ, hℓ1, ?_, ?_⟩
  · intro u v huv n
    rw [integral_lacunarySumRange_pow_mul_pow a 1 ℓ (ℓ + 1) n u v]
    change _ =
      moment (lacunarySumRange a 1 ℓ) u (uniformMeasure 0 1) *
        moment (lacunarySumRange a (ℓ + 1) n) v (uniformMeasure 0 1)
    rw [moment_lacunarySumRange a 1 ℓ u, moment_lacunarySumRange a (ℓ + 1) n v]
    have hpow :
        (1 / (2 : ℝ) ^ (u + v)) = (1 / (2 : ℝ) ^ u) * (1 / (2 : ℝ) ^ v) := by
      rw [pow_add, one_div_mul_one_div]
    let S₁ := Fintype.piFinset (fun _ : Fin u ↦ Finset.Icc 1 ℓ) ×ˢ
      (Finset.univ : Finset (Fin u → Bool))
    let S₂ := Fintype.piFinset (fun _ : Fin v ↦ Finset.Icc (ℓ + 1) n) ×ˢ
      (Finset.univ : Finset (Fin v → Bool))
    let Z₁ : (Fin u → ℕ) × (Fin u → Bool) → ℤ :=
      fun T ↦ ∑ r : Fin u, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ)
    let Z₂ : (Fin v → ℕ) × (Fin v → Bool) → ℤ :=
      fun T ↦ ∑ r : Fin v, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ)
    have hset :
        ((S₁ ×ˢ S₂).filter fun T ↦ Z₁ T.1 + Z₂ T.2 = 0) =
          (S₁.filter fun T₁ ↦ Z₁ T₁ = 0) ×ˢ (S₂.filter fun T₂ ↦ Z₂ T₂ = 0) := by
      ext ⟨T₁, T₂⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hT₁, hT₂⟩, hsum⟩
        have hk₁ : ∀ i : Fin u, 1 ≤ T₁.1 i ∧ T₁.1 i ≤ ℓ := fun i ↦
          Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hT₁).1 i)
        have hk₂ : ∀ j : Fin v, ℓ < T₂.1 j := fun j ↦ by
          have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hT₂).1 j)
          omega
        have hres := hsplit u v huv T₁.1 T₂.1 hk₁ hk₂
          (fun i ↦ if T₁.2 i then (1 : ℤ) else -1)
          (fun j ↦ if T₂.2 j then (1 : ℤ) else -1)
          (fun i ↦ signInt_bool_cases (T₁.2 i))
          (fun j ↦ signInt_bool_cases (T₂.2 j)) hsum
        exact ⟨⟨hT₁, hres.1⟩, ⟨hT₂, hres.2⟩⟩
      · rintro ⟨⟨hT₁, hZ₁⟩, ⟨hT₂, hZ₂⟩⟩
        exact ⟨⟨hT₁, hT₂⟩, by rw [hZ₁, hZ₂, add_zero]⟩
    change (1 / (2 : ℝ) ^ (u + v)) *
        (((S₁ ×ˢ S₂).filter fun T ↦ Z₁ T.1 + Z₂ T.2 = 0).card : ℝ) =
      ((1 / (2 : ℝ) ^ u) * ((S₁.filter fun T₁ ↦ Z₁ T₁ = 0).card : ℝ)) *
        ((1 / (2 : ℝ) ^ v) * ((S₂.filter fun T₂ ↦ Z₂ T₂ = 0).card : ℝ))
    rw [hset, Finset.card_product, Nat.cast_mul, hpow]
    ring
  · intro u hu n
    have ha : ∀ k ∈ Finset.Icc (ℓ + 1) n, 1 ≤ a k := fun k hk ↦ by
      have hk1 : k ≥ 1 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      exact hpos k hk1
    rw [moment_lacunarySumRange a (ℓ + 1) n u, moment_indepCosSum ha u]
    let S := Fintype.piFinset (fun _ : Fin u ↦ Finset.Icc (ℓ + 1) n) ×ˢ
      (Finset.univ : Finset (Fin u → Bool))
    have hset :
        (S.filter fun T ↦ ∑ r : Fin u, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ) = 0) =
          (S.filter fun T ↦ ∀ k ∈ Finset.Icc (ℓ + 1) n,
            ∑ r ∈ Finset.univ.filter (fun r ↦ T.1 r = k),
              (if T.2 r then (1 : ℤ) else -1) = 0) := by
      ext T
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hT, hsum⟩
        have hk : ∀ r : Fin u, ℓ < T.1 r := fun r ↦ by
          have hr := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hT).1 r)
          omega
        exact ⟨hT, fun k _ ↦ htriv u hu T.1 hk (fun r ↦ if T.2 r then (1 : ℤ) else -1)
          (fun r ↦ signInt_bool_cases (T.2 r)) hsum k⟩
      · rintro ⟨hT, hfib⟩
        refine ⟨hT, ?_⟩
        have hk : ∀ r : Fin u, T.1 r ∈ Finset.Icc (ℓ + 1) n := fun r ↦
          Fintype.mem_piFinset.mp (Finset.mem_product.mp hT).1 r
        rw [sum_grouped_by_Icc a T.1 hk (fun r ↦ if T.2 r then (1 : ℤ) else -1)]
        exact Finset.sum_eq_zero fun k hk_mem ↦ by rw [hfib k hk_mem, zero_mul]
    change (1 / (2 : ℝ) ^ u) *
        ((S.filter fun T ↦
          ∑ r : Fin u, (if T.2 r then (1 : ℤ) else -1) * (a (T.1 r) : ℤ) = 0).card : ℝ) =
      (1 / (2 : ℝ) ^ u) *
        ((S.filter fun T ↦ ∀ k ∈ Finset.Icc (ℓ + 1) n,
          ∑ r ∈ Finset.univ.filter (fun r ↦ T.1 r = k),
            (if T.2 r then (1 : ℤ) else -1) = 0).card : ℝ)
    rw [hset]

/-- Version of `exists_cutoff_moment_factor_and_indep` assuming `Transcendental ℚ η`. -/
theorem exists_cutoff_moment_factor_and_indep_of_transcendental_rat {a : ℕ → ℕ} {η : ℝ}
    (hη1 : 1 < η) (hη : Transcendental ℚ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1,
      (∀ (u v : ℕ), u + v ≤ m → ∀ (n : ℕ),
        ∫ ω, lacunarySumRange a 1 ℓ ω ^ u * lacunarySumRange a (ℓ + 1) n ω ^ v
            ∂(uniformMeasure 0 1) =
          (∫ ω, lacunarySumRange a 1 ℓ ω ^ u ∂(uniformMeasure 0 1)) *
            (∫ ω, lacunarySumRange a (ℓ + 1) n ω ^ v ∂(uniformMeasure 0 1))) ∧
      (∀ (u : ℕ), u ≤ m → ∀ (n : ℕ),
        moment (lacunarySumRange a (ℓ + 1) n) u (uniformMeasure 0 1) =
          moment (indepCosSum a (ℓ + 1) n) u indepUniformMeasure) :=
  exists_cutoff_moment_factor_and_indep hη1
    (hη.restrictScalars (algebraMap ℤ ℚ).injective_int) hpos hinc hlim m

/-- **Higher-order uncorrelation across a cutoff `ℓ`**: for every order `m : ℕ`, there exists
`ℓ ≥ 1` such that `E[S_{1,ℓ}^u S_{ℓ+1,n}^v] = E[S_{1,ℓ}^u] E[S_{ℓ+1,n}^v]` for all
`u + v ≤ m` and all `n : ℕ`. -/
theorem exists_cutoff_moment_factor {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1, ∀ (u v : ℕ), u + v ≤ m → ∀ (n : ℕ),
      ∫ ω, lacunarySumRange a 1 ℓ ω ^ u * lacunarySumRange a (ℓ + 1) n ω ^ v
          ∂(uniformMeasure 0 1) =
        (∫ ω, lacunarySumRange a 1 ℓ ω ^ u ∂(uniformMeasure 0 1)) *
          (∫ ω, lacunarySumRange a (ℓ + 1) n ω ^ v ∂(uniformMeasure 0 1)) := by
  obtain ⟨ℓ, hℓ1, hfac, _⟩ :=
    exists_cutoff_moment_factor_and_indep hη1 hη hpos hinc hlim m
  exact ⟨ℓ, hℓ1, hfac⟩

/-- **Independent-model moment agreement above `ℓ`**: for every order `m : ℕ`, there exists
`ℓ ≥ 1` such that `E[S_{ℓ+1,n}^u] = E[\widetilde{S}_{ℓ+1,n}^u]` for all `u ≤ m` and all
`n : ℕ`. -/
theorem moment_lacunarySumRange_eq_indepCosSum {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1, ∀ (u : ℕ), u ≤ m → ∀ (n : ℕ),
      moment (lacunarySumRange a (ℓ + 1) n) u (uniformMeasure 0 1) =
        moment (indepCosSum a (ℓ + 1) n) u indepUniformMeasure := by
  obtain ⟨ℓ, hℓ1, _, hind⟩ :=
    exists_cutoff_moment_factor_and_indep hη1 hη hpos hinc hlim m
  exact ⟨ℓ, hℓ1, hind⟩

/-- Unit-frequency form of `moment_lacunarySumRange_eq_indepCosSum` comparing
$S_{\ell+1,n}$ against $\widetilde{S}_{\ell+1,n} = \sum_{k=\ell+1}^n \cos(2 \pi U_k)$. -/
theorem moment_lacunarySumRange_eq_indepCosSum_unit {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1, ∀ (u : ℕ), u ≤ m → ∀ (n : ℕ),
      moment (lacunarySumRange a (ℓ + 1) n) u (uniformMeasure 0 1) =
        moment (indepCosSum (fun _ ↦ 1) (ℓ + 1) n) u indepUniformMeasure := by
  obtain ⟨ℓ, hℓ1, _, hind⟩ :=
    exists_cutoff_moment_factor_and_indep hη1 hη hpos hinc hlim m
  refine ⟨ℓ, hℓ1, fun u hu n ↦ ?_⟩
  rw [hind u hu n]
  have ha : ∀ k ∈ Finset.Icc (ℓ + 1) n, 1 ≤ a k := fun k hk ↦
    hpos k (le_trans (by omega) (Finset.mem_Icc.mp hk).1)
  rw [moment_indepCosSum ha u, moment_indepCosSum (fun _ _ ↦ le_rfl) u]

/-! ### Section 3: Cumulant additivity under higher-order uncorrelation -/

private lemma integrableExpSet_eq_of_identDistrib {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (h : IdentDistrib f g μ ν) :
    integrableExpSet f μ = integrableExpSet g ν := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  exact (h.comp (measurable_const_mul t).exp).integrable_iff

private lemma integrable_pow_mul_pow_of_zero_mem_interior {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (u v : ℕ) :
    Integrable (fun ω ↦ X ω ^ u * Y ω ^ v) μ := by
  have hXint := integrable_pow_of_zero_mem_interior_integrableExpSet hX (2 * u)
  have hYint := integrable_pow_of_zero_mem_interior_integrableExpSet hY (2 * v)
  have hXaem := aemeasurable_of_mem_interior_integrableExpSet hX
  have hYaem := aemeasurable_of_mem_interior_integrableExpSet hY
  refine (hXint.add hYint).mono'
    ((hXaem.aestronglyMeasurable.pow u).mul (hYaem.aestronglyMeasurable.pow v)) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  have h2u : X ω ^ (2 * u) = (X ω ^ u) ^ 2 := by rw [mul_comm, pow_mul]
  have h2v : Y ω ^ (2 * v) = (Y ω ^ v) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h2u, h2v]
  nlinarith [sq_nonneg (|X ω ^ u| - |Y ω ^ v|), sq_nonneg (X ω ^ u), sq_nonneg (Y ω ^ v),
    sq_abs (X ω ^ u), sq_abs (Y ω ^ v)]

/-- **Cumulant additivity from higher-order uncorrelation**: on a probability space `(Ω, μ)`, if
`X` and `Y` and `X + Y` have exponential moments around `0` and
`E[X^u Y^v] = E[X^u] E[Y^v]` for all `u + v ≤ m`, then
`κ_m(X + Y) = κ_m(X) + κ_m(Y)`. -/
theorem cumulant_add_of_integral_pow_mul_pow_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {m : ℕ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (hXY : (0 : ℝ) ∈ interior (integrableExpSet (X + Y) μ))
    (hfac : ∀ u v : ℕ, u + v ≤ m →
      ∫ ω, X ω ^ u * Y ω ^ v ∂μ = (∫ ω, X ω ^ u ∂μ) * (∫ ω, Y ω ^ v ∂μ)) :
    cumulant (X + Y) m μ = cumulant X m μ + cumulant Y m μ := by
  let X' : Ω × Ω → ℝ := fun p ↦ X p.1
  let Y' : Ω × Ω → ℝ := fun p ↦ Y p.2
  have hXaem : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet hX
  have hYaem : AEMeasurable Y μ := aemeasurable_of_mem_interior_integrableExpSet hY
  have hX'_ident : IdentDistrib X' X (μ.prod μ) μ :=
    { aemeasurable_fst := hXaem.comp_fst
      aemeasurable_snd := hXaem
      map_eq := by
        change (μ.prod μ).map (X ∘ Prod.fst) = μ.map X
        have hXfst : AEMeasurable X ((μ.prod μ).map Prod.fst) := by
          rw [measurePreserving_fst.map_eq]
          exact hXaem
        rw [← AEMeasurable.map_map_of_aemeasurable hXfst measurable_fst.aemeasurable,
          measurePreserving_fst.map_eq] }
  have hY'_ident : IdentDistrib Y' Y (μ.prod μ) μ :=
    { aemeasurable_fst := hYaem.comp_snd
      aemeasurable_snd := hYaem
      map_eq := by
        change (μ.prod μ).map (Y ∘ Prod.snd) = μ.map Y
        have hYsnd : AEMeasurable Y ((μ.prod μ).map Prod.snd) := by
          rw [measurePreserving_snd.map_eq]
          exact hYaem
        rw [← AEMeasurable.map_map_of_aemeasurable hYsnd measurable_snd.aemeasurable,
          measurePreserving_snd.map_eq] }
  have h_indep : X' ⟂ᵢ[μ.prod μ] Y' := indepFun_prod₀ hXaem hYaem
  have hX' : (0 : ℝ) ∈ interior (integrableExpSet X' (μ.prod μ)) := by
    rwa [integrableExpSet_eq_of_identDistrib hX'_ident]
  have hY' : (0 : ℝ) ∈ interior (integrableExpSet Y' (μ.prod μ)) := by
    rwa [integrableExpSet_eq_of_identDistrib hY'_ident]
  have hX'Y' : (0 : ℝ) ∈ interior (integrableExpSet (X' + Y') (μ.prod μ)) :=
    h_indep.zero_mem_interior_integrableExpSet_add hX' hY'
  have hm_eq : ∀ w ≤ m, moment (X + Y) w μ = moment (X' + Y') w (μ.prod μ) := by
    intro w hw
    rw [moment_def, moment_def]
    change (∫ ω, (X ω + Y ω) ^ w ∂μ) = ∫ p, (X' p + Y' p) ^ w ∂(μ.prod μ)
    have hbin₁ : (fun ω ↦ (X ω + Y ω) ^ w) =
        fun ω ↦ ∑ u ∈ Finset.range (w + 1), (w.choose u : ℝ) * (X ω ^ u * Y ω ^ (w - u)) := by
      ext ω
      rw [add_pow]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    have hbin₂ : (fun p ↦ (X' p + Y' p) ^ w) =
        fun p ↦ ∑ u ∈ Finset.range (w + 1), (w.choose u : ℝ) * (X' p ^ u * Y' p ^ (w - u)) := by
      ext p
      rw [add_pow]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hbin₁, hbin₂,
      integral_finsetSum _ (fun u _ ↦
        (integrable_pow_mul_pow_of_zero_mem_interior hX hY u (w - u)).const_mul _),
      integral_finsetSum _ (fun u _ ↦
        (integrable_pow_mul_pow_of_zero_mem_interior hX' hY' u (w - u)).const_mul _)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huw : u ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [integral_const_mul, integral_const_mul]
    congr 1
    have hind_uv : (fun p ↦ X' p ^ u) ⟂ᵢ[μ.prod μ] (fun p ↦ Y' p ^ (w - u)) :=
      h_indep.comp (measurable_id.pow_const u) (measurable_id.pow_const (w - u))
    have hprod_int :
        ∫ p, X' p ^ u * Y' p ^ (w - u) ∂(μ.prod μ) =
          (∫ p, X' p ^ u ∂(μ.prod μ)) * (∫ p, Y' p ^ (w - u) ∂(μ.prod μ)) :=
      hind_uv.integral_fun_mul_eq_mul_integral
        (hX'_ident.aemeasurable_fst.aestronglyMeasurable.pow u)
        (hY'_ident.aemeasurable_fst.aestronglyMeasurable.pow (w - u))
    rw [hprod_int, hX'_ident.pow.integral_eq, hY'_ident.pow.integral_eq,
      hfac u (w - u) (by omega)]
  calc cumulant (X + Y) m μ
      = cumulant (X' + Y') m (μ.prod μ) :=
        PaperLib.ProbabilityTheory.cumulant_eq_of_forall_moment_eq hXY hX'Y' hm_eq
    _ = cumulant X' m (μ.prod μ) + cumulant Y' m (μ.prod μ) :=
        h_indep.cumulant_add hX' hY' m
    _ = cumulant X m μ + cumulant Y m μ := by
        rw [cumulant_congr_identDistrib hX'_ident m, cumulant_congr_identDistrib hY'_ident m]

/-- **Block additivity of lacunary cumulants**: whenever `ℓ ≤ n` and `S_{1,ℓ}` and `S_{ℓ+1,n}`
satisfy higher-order uncorrelation up to order `m`,
`κ_m(S_n) = κ_m(S_{1,ℓ}) + κ_m(S_{ℓ+1,n})`. -/
theorem cumulant_lacunarySum_eq_add_split {a : ℕ → ℕ} {ℓ n m : ℕ} (hℓn : ℓ ≤ n)
    (hfac : ∀ u v : ℕ, u + v ≤ m →
      ∫ ω, lacunarySumRange a 1 ℓ ω ^ u * lacunarySumRange a (ℓ + 1) n ω ^ v
          ∂(uniformMeasure 0 1) =
        (∫ ω, lacunarySumRange a 1 ℓ ω ^ u ∂(uniformMeasure 0 1)) *
          (∫ ω, lacunarySumRange a (ℓ + 1) n ω ^ v ∂(uniformMeasure 0 1))) :
    cumulant (lacunarySum a n) m (uniformMeasure 0 1) =
      cumulant (lacunarySumRange a 1 ℓ) m (uniformMeasure 0 1) +
        cumulant (lacunarySumRange a (ℓ + 1) n) m (uniformMeasure 0 1) := by
  have hsplit : lacunarySum a n = lacunarySumRange a 1 ℓ + lacunarySumRange a (ℓ + 1) n := by
    ext ω
    exact lacunarySum_eq_add_split a hℓn ω
  rw [hsplit]
  exact cumulant_add_of_integral_pow_mul_pow_eq
    (zero_mem_interior_integrableExpSet_lacunarySumRange a 1 ℓ)
    (zero_mem_interior_integrableExpSet_lacunarySumRange a (ℓ + 1) n)
    (hsplit ▸ zero_mem_interior_integrableExpSet_lacunarySum a n)
    hfac

/-- **Exact cutoff decomposition of `κ_m(S_n)`**: under the transcendental ratio-limit
assumptions, for every `m : ℕ` there exists `ℓ ≥ 1` such that for all `n ≥ ℓ`,
`κ_m(S_n) = κ_m(S_{1,ℓ}) + (n - ℓ) \widetilde{κ}_m`. -/
theorem exists_cutoff_cumulant_lacunarySum_eq {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1, ∀ n ≥ ℓ,
      cumulant (lacunarySum a n) m (uniformMeasure 0 1) =
        cumulant (lacunarySumRange a 1 ℓ) m (uniformMeasure 0 1) +
          ((n : ℝ) - (ℓ : ℝ)) * indepModelCumulant m := by
  obtain ⟨ℓ, hℓ1, hfac, hind⟩ :=
    exists_cutoff_moment_factor_and_indep hη1 hη hpos hinc hlim m
  refine ⟨ℓ, hℓ1, fun n hℓn ↦ ?_⟩
  rw [cumulant_lacunarySum_eq_add_split hℓn (fun u v huv ↦ hfac u v huv n)]
  have hcum_tail :
      cumulant (lacunarySumRange a (ℓ + 1) n) m (uniformMeasure 0 1) =
        cumulant (indepCosSum a (ℓ + 1) n) m indepUniformMeasure :=
    PaperLib.ProbabilityTheory.cumulant_eq_of_forall_moment_eq
      (zero_mem_interior_integrableExpSet_lacunarySumRange a (ℓ + 1) n)
      (zero_mem_interior_integrableExpSet_indepCosSum a (ℓ + 1) n)
      (fun u hu ↦ hind u hu n)
  have ha : ∀ k ∈ Finset.Icc (ℓ + 1) n, 1 ≤ a k := fun k hk ↦
    hpos k (le_trans (by omega) (Finset.mem_Icc.mp hk).1)
  have hcard : ((Finset.Icc (ℓ + 1) n).card : ℝ) = (n : ℝ) - (ℓ : ℝ) := by
    rw [Nat.card_Icc]
    have hsub : n + 1 - (ℓ + 1) = n - ℓ := by omega
    rw [hsub, Nat.cast_sub hℓn]
  rw [hcum_tail, cumulant_indepCosSum ha m, hcard]

/-! ### Theorem A: Asymptotic equivalence with the independent model -/

/-- **Bounded cumulant discrepancy for transcendental ratio limits**: if $(a_k)_{k \ge 1}$ is
strictly increasing in $\mathbb{N}_{>0}$ with $a_{k+1}/a_k \to \eta > 1$ for some transcendental
$\eta$ over $\mathbb{Z}$, then for every $m \in \mathbb{N}$,
$\kappa_m(S_n) - n \widetilde{\kappa}_m = \mathcal{O}(1)$ as $n \to \infty$. -/
theorem cumulant_lacunarySum_sub_isBigO {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    (fun n : ℕ ↦ ProbabilityTheory.cumulant (lacunarySum a n) m
        (TauCeti.Probability.uniformMeasure 0 1) -
      (n : ℝ) * indepModelCumulant m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨ℓ, _, hformula⟩ :=
    exists_cutoff_cumulant_lacunarySum_eq hη1 hη hpos hinc hlim m
  let C : ℝ :=
    cumulant (lacunarySumRange a 1 ℓ) m (uniformMeasure 0 1) - (ℓ : ℝ) * indepModelCumulant m
  have hev :
      (fun n : ℕ ↦ cumulant (lacunarySum a n) m (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant m) =ᶠ[atTop]
        fun _ : ℕ ↦ C := by
    refine eventually_atTop.mpr ⟨ℓ, fun n hn ↦ ?_⟩
    dsimp only
    rw [hformula n hn]
    dsimp only [C]
    ring
  exact (isBigO_const_one ℝ C atTop).congr' hev.symm EventuallyEq.rfl

/-- Version of `cumulant_lacunarySum_sub_isBigO` assuming `Transcendental ℚ η`. -/
theorem cumulant_lacunarySum_sub_isBigO_of_transcendental_rat {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℚ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    (fun n : ℕ ↦ ProbabilityTheory.cumulant (lacunarySum a n) m
        (TauCeti.Probability.uniformMeasure 0 1) -
      (n : ℝ) * indepModelCumulant m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  cumulant_lacunarySum_sub_isBigO hη1
    (hη.restrictScalars (algebraMap ℤ ℚ).injective_int) hpos hinc hlim m

/-- **Asymptotic cumulant ratio limit**: under the hypotheses of `cumulant_lacunarySum_sub_isBigO`,
$\kappa_m(S_n) / n \to \widetilde{\kappa}_m$ as $n \to \infty$ for every $m \in \mathbb{N}$. -/
theorem tendsto_cumulant_lacunarySum_div {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.cumulant (lacunarySum a n) m
        (TauCeti.Probability.uniformMeasure 0 1) / (n : ℝ))
      atTop (𝓝 (indepModelCumulant m)) := by
  have hO := cumulant_lacunarySum_sub_isBigO hη1 hη hpos hinc hlim m
  have hOinv :
      (fun n : ℕ ↦ (cumulant (lacunarySum a n) m (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant m) * (n : ℝ)⁻¹) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    simpa only [one_mul] using hO.mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)
  have ht_rhs : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht_err :
      Tendsto (fun n : ℕ ↦ (cumulant (lacunarySum a n) m (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant m) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
    hOinv.trans_tendsto ht_rhs
  have ht_add :
      Tendsto (fun n : ℕ ↦ (cumulant (lacunarySum a n) m (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant m) * (n : ℝ)⁻¹ + indepModelCumulant m)
        atTop (𝓝 (indepModelCumulant m)) := by
    simpa only [zero_add] using ht_err.add tendsto_const_nhds
  refine ht_add.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

/-- Version of `tendsto_cumulant_lacunarySum_div` assuming `Transcendental ℚ η`. -/
theorem tendsto_cumulant_lacunarySum_div_of_transcendental_rat {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℚ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.cumulant (lacunarySum a n) m
        (TauCeti.Probability.uniformMeasure 0 1) / (n : ℝ))
      atTop (𝓝 (indepModelCumulant m)) :=
  tendsto_cumulant_lacunarySum_div hη1
    (hη.restrictScalars (algebraMap ℤ ℚ).injective_int) hpos hinc hlim m

/-! ### Non-vacuity witness: `a_k = ⌊(2 + L)^k⌋` with Liouville's constant `L` -/

/-- `2 + liouvilleNumber 2` is strictly greater than `2` and transcendental over `ℤ`. -/
theorem transcendental_two_add_liouvilleNumber :
    2 < 2 + liouvilleNumber 2 ∧ Transcendental ℤ (2 + liouvilleNumber 2) := by
  have hpos : 0 < liouvilleNumber 2 := by
    have hs : Summable fun i : ℕ ↦ 1 / (2 : ℝ) ^ Nat.factorial i :=
      LiouvilleNumber.summable (by norm_num : (1 : ℝ) < 2)
    exact hs.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  have htrans : Transcendental ℤ (2 + liouvilleNumber 2) := by
    have hdeg : (Polynomial.X + Polynomial.C (2 : ℤ)).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_add_C]
      exact one_ne_zero
    have hlc : (Polynomial.X + Polynomial.C (2 : ℤ)).leadingCoeff ∈ nonZeroDivisors ℤ := by
      rw [(Polynomial.monic_X_add_C (2 : ℤ)).leadingCoeff]
      exact Submonoid.one_mem _
    have h := (transcendental_liouvilleNumber (m := 2) le_rfl).aeval
      (Polynomial.X + Polynomial.C (2 : ℤ)) hdeg hlc
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, Int.cast_ofNat, add_comm] at h
    exact h
  exact ⟨by linarith, htrans⟩

private lemma natFloor_pow_pos {η : ℝ} (hη2 : 2 < η) (k : ℕ) :
    0 < Nat.floor (η ^ k) := by
  have h1 : (1 : ℝ) ≤ η ^ k := one_le_pow₀ (by linarith)
  exact Nat.floor_pos.mpr h1

private lemma natFloor_pow_strictMono {η : ℝ} (hη2 : 2 < η) (k : ℕ) :
    Nat.floor (η ^ k) < Nat.floor (η ^ (k + 1)) := by
  have hη_nn : 0 ≤ η := by linarith
  have h1 : (1 : ℝ) ≤ η ^ k := one_le_pow₀ (by linarith)
  have hfl_ge1 : 1 ≤ Nat.floor (η ^ k) := Nat.floor_pos.mpr h1
  have hfl_le : (Nat.floor (η ^ k) : ℝ) ≤ η ^ k := Nat.floor_le (pow_nonneg hη_nn k)
  have hstep : ((Nat.floor (η ^ k) + 1 : ℕ) : ℝ) ≤ η ^ (k + 1) := by
    push_cast
    have hge1 : (1 : ℝ) ≤ (Nat.floor (η ^ k) : ℝ) := by exact_mod_cast hfl_ge1
    calc (Nat.floor (η ^ k) : ℝ) + 1
        ≤ 2 * (Nat.floor (η ^ k) : ℝ) := by linarith
      _ ≤ η * η ^ k := by nlinarith
      _ = η ^ (k + 1) := by rw [pow_succ']
  exact Nat.lt_of_succ_le (Nat.le_floor hstep)

private lemma tendsto_natFloor_pow_ratio {η : ℝ} (hη1 : 1 < η) :
    Tendsto (fun k : ℕ ↦ ((Nat.floor (η ^ (k + 1)) : ℝ) / (Nat.floor (η ^ k) : ℝ)))
      atTop (𝓝 η) := by
  have hη0 : 0 < η := lt_trans zero_lt_one hη1
  have hpow_top : Tendsto (fun k : ℕ ↦ η ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hη1
  have hpow_inv : Tendsto (fun k : ℕ ↦ (η ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow_top
  have hinv : Tendsto (fun k : ℕ ↦ 1 - (η ^ k)⁻¹) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hpow_inv
    rwa [sub_zero] at h
  have hnorm : Tendsto (fun k : ℕ ↦ (Nat.floor (η ^ k) : ℝ) / η ^ k) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have hpow_pos : 0 < η ^ k := pow_pos hη0 k
      have hsub := Nat.sub_one_lt_floor (η ^ k)
      have hdiv : (η ^ k - 1) / η ^ k ≤ (Nat.floor (η ^ k) : ℝ) / η ^ k :=
        div_le_div_of_nonneg_right hsub.le hpow_pos.le
      rwa [sub_div, div_self hpow_pos.ne', one_div] at hdiv
    · refine Eventually.of_forall fun k ↦ ?_
      have hpow_pos : 0 < η ^ k := pow_pos hη0 k
      exact (div_le_one hpow_pos).mpr (Nat.floor_le hpow_pos.le)
  have hnorm_succ :
      Tendsto (fun k : ℕ ↦ (Nat.floor (η ^ (k + 1)) : ℝ) / η ^ (k + 1)) atTop (𝓝 1) :=
    hnorm.comp (tendsto_add_atTop_nat 1)
  have hquot :
      Tendsto (fun k : ℕ ↦
          η * (((Nat.floor (η ^ (k + 1)) : ℝ) / η ^ (k + 1)) /
            ((Nat.floor (η ^ k) : ℝ) / η ^ k)))
        atTop (𝓝 η) := by
    have h := tendsto_const_nhds (x := η) |>.mul (hnorm_succ.div hnorm one_ne_zero)
    rwa [div_one, mul_one] at h
  refine hquot.congr' (Eventually.of_forall fun k ↦ ?_)
  have hpow_ne : η ^ k ≠ 0 := (pow_pos hη0 k).ne'
  have hfl_ne : (Nat.floor (η ^ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr (one_le_pow₀ hη1.le)).ne'
  let num : ℝ := (Nat.floor (η ^ (k + 1)) : ℝ)
  let den : ℝ := (Nat.floor (η ^ k) : ℝ)
  change η * (num / η ^ (k + 1) / (den / η ^ k)) = num / den
  rw [pow_succ']
  field_simp [hη0.ne', hpow_ne, hfl_ne]

/-- **Non-vacuity witness for transcendental ratio-limit sequences**: there exists a strictly
increasing sequence of positive integers `a : ℕ → ℕ` whose consecutive ratios `a (k + 1) / a k`
converge to a transcendental number `η > 1`. -/
theorem exists_transcendental_ratio_lacunary_seq :
    ∃ (a : ℕ → ℕ) (η : ℝ), 1 < η ∧ Transcendental ℤ η ∧
      (∀ k ≥ 1, 0 < a k) ∧ (∀ k ≥ 1, a k < a (k + 1)) ∧
      Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η) := by
  obtain ⟨hgt2, htrans⟩ := transcendental_two_add_liouvilleNumber
  let η : ℝ := 2 + liouvilleNumber 2
  let a : ℕ → ℕ := fun k ↦ Nat.floor (η ^ k)
  exact ⟨a, η, by linarith, htrans,
    fun k _ ↦ natFloor_pow_pos hgt2 k,
    fun k _ ↦ natFloor_pow_strictMono hgt2 k,
    tendsto_natFloor_pow_ratio (by linarith)⟩

/-- Concrete $\mathcal{O}(1)$ cumulant-asymptotic witness on
`a_k = ⌊(2 + liouvilleNumber 2)^k⌋`: for every `m ∈ ℕ`,
`κ_m(S_n) - n \widetilde{κ}_m = \mathcal{O}(1)` as `n → ∞`. -/
theorem cumulant_lacunarySum_natFloor_liouville_isBigO (m : ℕ) :
    (fun n : ℕ ↦
        cumulant (lacunarySum (fun k ↦ Nat.floor ((2 + liouvilleNumber 2) ^ k)) n) m
          (uniformMeasure 0 1) -
        (n : ℝ) * indepModelCumulant m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨hgt2, htrans⟩ := transcendental_two_add_liouvilleNumber
  exact cumulant_lacunarySum_sub_isBigO (by linarith) htrans
    (fun k _ ↦ natFloor_pow_pos hgt2 k)
    (fun k _ ↦ natFloor_pow_strictMono hgt2 k)
    (tendsto_natFloor_pow_ratio (by linarith)) m

/-- Concrete ratio-limit witness on `a_k = ⌊(2 + liouvilleNumber 2)^k⌋`: for every `m ∈ ℕ`,
`κ_m(S_n) / n → \widetilde{κ}_m` as `n → ∞`. -/
theorem cumulant_lacunarySum_natFloor_liouville_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ ↦
        cumulant (lacunarySum (fun k ↦ Nat.floor ((2 + liouvilleNumber 2) ^ k)) n) m
          (uniformMeasure 0 1) / (n : ℝ))
      atTop (𝓝 (indepModelCumulant m)) := by
  obtain ⟨hgt2, htrans⟩ := transcendental_two_add_liouvilleNumber
  exact tendsto_cumulant_lacunarySum_div (by linarith) htrans
    (fun k _ ↦ natFloor_pow_pos hgt2 k)
    (fun k _ ↦ natFloor_pow_strictMono hgt2 k)
    (tendsto_natFloor_pow_ratio (by linarith)) m

end Papers.arxiv_2512_15501

end
