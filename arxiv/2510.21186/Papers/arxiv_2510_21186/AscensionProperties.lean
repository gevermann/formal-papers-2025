module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v4, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.AscensionRecursion

import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Section 3.2: Properties of Ascension Functions and Descension Inverse (`arXiv:2510.21186v4`)

This module formalizes Section 3.2 of Benoît Collins and Sho Matsumoto, *"Weingarten Calculus with
Virtual Isometries"* (`arXiv:2510.21186v4`, *SIGMA* 22 (2026), 077):
- Natural-parameter invertibility and inverse relations for the Gram function $G_{k,n}$ and
  Weingarten function $\mathrm{Wg}_{k,n}$;
- **Equation (3.1)** (`ascensionFun_eq_permConv_gramFun_weingartenFun`),
  $\mathrm{as}_{k,n} = G_{k,n-1} * \mathrm{Wg}_{k,n} = \mathrm{Wg}_{k,n} * G_{k,n-1}$;
- **Equation (3.2)** (`gramFun_char_expansion`, `weingartenFun_char_expansion`) and Specht
  character convolution orthogonality (`spechtChar_permConv_orthogonality`);
- The Durfee-square character expansion of $\mathrm{as}_{k,n}$
  (`partitionContentProd_ratio_durfee`, `ascensionFun_char_expansion`), together with the sharpness
  check `ascensionFun_char_expansion_paper_minus_sign_counterexample` at $k = 2, n = 3, \sigma = 1$;
- Complex-parameter sign symmetries (`gramFun_neg_eq_sign`, `weingartenFun_neg_eq_sign`), the
  invertibility criterion $z \notin \{-(k - 1), \dots, k - 1\}$ for $G_{k,z}$
  (`isUnit_gramFun_complex_iff`) with the singularity check `not_isUnit_gramFun_two_neg_one` at
  $k = 2, z = -1$, the complex convolution identity
  `permConv_gramFun_weingartenFun_eq_complexAscensionFun`, and the complex invertibility criterion
  `isUnit_toMonoidAlgebra_complexAscensionFun_iff` ($z \notin \{1, \dots, k\}$ off the poles);
- **Proposition 3.7** and **Equation (3.3)** (`sign_mul_complexAscensionFun_neg_eq_descensionFun`,
  `permConv_ascensionFun_descensionFun`, `weingartenFun_eq_permConv_descensionFun`).

## Main declarations

- `isUnit_toMonoidAlgebra_gramFun_natCast_iff`, `permConv_gramFun_weingartenFun_natCast`:
  Gram invertibility and inverse at natural parameters.
- `ascensionFun_eq_permConv_gramFun_weingartenFun`: Equation (3.1).
- `gramFun_char_expansion`, `weingartenFun_char_expansion`, `spechtChar_permConv_orthogonality`:
  Equation (3.2) and character orthogonality.
- `partitionContentProd_ratio_durfee`, `ascensionFun_char_expansion`,
  `ascensionFun_char_expansion_paper_minus_sign_counterexample`: Durfee-square character expansion
  of $\mathrm{as}_{k,n}$ and sharpness check.
- `gramFun_neg_eq_sign`, `weingartenFun_neg_eq_sign`, `isUnit_gramFun_complex_iff`,
  `not_isUnit_gramFun_two_neg_one`, `permConv_gramFun_weingartenFun_eq_complexAscensionFun`,
  `isUnit_toMonoidAlgebra_complexAscensionFun_iff`: complex extensions and invertibility.
- `sign_mul_complexAscensionFun_neg_eq_descensionFun`, `permConv_ascensionFun_descensionFun`,
  `weingartenFun_eq_permConv_descensionFun`: Proposition 3.7 and Equation (3.3).

## Source correspondence

- `sigma26-077.tex`, §3.2 (Eq. (3.1)):
  `isUnit_toMonoidAlgebra_gramFun_natCast_iff`, `permConv_gramFun_weingartenFun_natCast`,
  `ascensionFun_eq_permConv_gramFun_weingartenFun`.
- `sigma26-077.tex`, §3.2 (Eq. (3.2) and character expansion of $\mathrm{as}_{k,n}$):
  `gramFun_char_expansion`, `weingartenFun_char_expansion`, `spechtChar_permConv_orthogonality`,
  `partitionContentProd_ratio_durfee`, `ascensionFun_char_expansion`,
  `ascensionFun_char_expansion_paper_minus_sign_counterexample`.
- `sigma26-077.tex`, §3.2 (Definition 3.6, Proposition 3.7, Eq. (3.3)):
  `gramFun_neg_eq_sign`, `weingartenFun_neg_eq_sign`, `isUnit_gramFun_complex_iff`,
  `not_isUnit_gramFun_two_neg_one`, `permConv_gramFun_weingartenFun_eq_complexAscensionFun`,
  `isUnit_toMonoidAlgebra_complexAscensionFun_iff`,
  `sign_mul_complexAscensionFun_neg_eq_descensionFun`, `permConv_ascensionFun_descensionFun`,
  `weingartenFun_eq_permConv_descensionFun`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Gram Inversion, Equations (3.1)–(3.2), and Durfee Character Expansion -/

private lemma sum_smul_spechtIdempotent_mul {k : ℕ} (a b : k.Partition → ℂ) :
    (∑ μ : k.Partition, a μ • spechtCentralIdempotent ℂ μ) *
      (∑ ν : k.Partition, b ν • spechtCentralIdempotent ℂ ν) =
    ∑ μ : k.Partition, (a μ * b μ) • spechtCentralIdempotent ℂ μ := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]
  have hite : ∀ ν : k.Partition,
      (a μ • spechtCentralIdempotent ℂ μ) * (b ν • spechtCentralIdempotent ℂ ν) =
        if μ = ν then (a μ * b μ) • spechtCentralIdempotent ℂ μ else 0 := by
    intro ν
    rw [smul_mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
    split_ifs with hμν
    · subst hμν; rfl
    · rw [smul_zero]
  simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Natural-parameter invertibility criterion for $G_{k,n}$ in $\mathbb{C}[\mathfrak{S}_k]$
(`sigma26-077.tex`, §3.2): $G_{k,n}$ is invertible if and only if $k \le n$. -/
theorem isUnit_toMonoidAlgebra_gramFun_natCast_iff (k n : ℕ) :
    IsUnit (toMonoidAlgebra (gramFun (k := k) (n : ℂ))) ↔ k ≤ n := by
  rw [isUnit_toMonoidAlgebra_gramFun_iff]
  constructor
  · intro h
    by_contra hlt
    have hn_lt : (n : ℤ) < (k : ℤ) := by omega
    have habs : |(n : ℤ)| < (k : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      exact hn_lt
    exact h (n : ℤ) habs (by norm_cast)
  · intro hle j hj heq
    rw [abs_lt] at hj
    have hne : (n : ℤ) ≠ j := by omega
    exact hne (Int.cast_injective (α := ℂ) (by simpa using heq))

/-- Convolution inverse identity $G_{k,n} * \mathrm{Wg}_{k,n} = \mathrm{Wg}_{k,n} * G_{k,n} =
\delta_{e_k}$ for $k \le n$ (`sigma26-077.tex`, §3.2). -/
theorem permConv_gramFun_weingartenFun_natCast {k n : ℕ} (hk : k ≤ n) :
    permConv (gramFun (k := k) (n : ℂ)) (weingartenFun (n : ℂ)) = permDelta ∧
      permConv (weingartenFun (k := k) (n : ℂ)) (gramFun (n : ℂ)) = permDelta :=
  ⟨permConv_gramFun_weingartenFun_natCast_eq_permDelta hk,
    permConv_weingartenFun_gramFun_natCast_eq_permDelta hk⟩

/-- **Equation (3.1)** (`sigma26-077.tex`, §3.2): for $1 \le k$ and $k + 1 \le n$,
$\mathrm{as}_{k,n} = G_{k,n-1} * \mathrm{Wg}_{k,n} = \mathrm{Wg}_{k,n} * G_{k,n-1}$. -/
theorem ascensionFun_eq_permConv_gramFun_weingartenFun {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ascensionFun k n = permConv (gramFun ((n - 1 : ℕ) : ℂ)) (weingartenFun (n : ℂ)) ∧
      ascensionFun k n = permConv (weingartenFun (n : ℂ)) (gramFun ((n - 1 : ℕ) : ℂ)) := by
  have hle : k ≤ n - 1 := by omega
  have hrhs : ascensionFun k n = permConv (weingartenFun (n : ℂ)) (gramFun ((n - 1 : ℕ) : ℂ)) := by
    rw [weingartenFun_eq_permConv_ascensionFun hk hkn, permConv_assoc,
      permConv_weingartenFun_gramFun_natCast_eq_permDelta hle, permConv_permDelta]
  refine ⟨?_, hrhs⟩
  rw [permConv_comm_of_isClassFun (gramFun_conj _) _, hrhs]

/-- **Equation (3.2), Gram part** (`sigma26-077.tex`, §3.2):
$G_{k,n}(\sigma) = \frac{1}{k!} \sum_{\lambda \vdash k} f^\lambda (n \uparrow \lambda)
\chi^\lambda(\sigma)$, with $f^\lambda = \chi^\lambda(e_k)$. -/
theorem gramFun_char_expansion (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    gramFun (n : ℂ) σ =
      (1 / (k.factorial : ℂ)) * ∑ μ : k.Partition,
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
          partitionContentProd (n : ℂ) μ * (spechtChar μ σ : ℂ) := by
  simpa [one_div] using gramFun_eq_sum_spechtChar (n : ℂ) σ

/-- **Equation (3.2), Weingarten part** (`sigma26-077.tex`, §3.2): for $k \le n$,
$\mathrm{Wg}_{k,n}(\sigma) = \frac{1}{k!}
\sum_{\lambda \vdash k} \frac{f^\lambda}{(n \uparrow \lambda)} \chi^\lambda(\sigma)$. -/
theorem weingartenFun_char_expansion {k n : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) σ =
      (1 / (k.factorial : ℂ)) * ∑ μ : k.Partition,
        ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / partitionContentProd (n : ℂ) μ) *
          (spechtChar μ σ : ℂ) := by
  rw [weingartenFun_def, one_div]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [ite_eq_right (partitionContentProd_ne_zero_of_le hk μ)]

/-- Character convolution orthogonality $\chi^\mu * \chi^\nu = \delta_{\mu,\nu} \frac{k!}{f^\mu}
\chi^\mu$ (`sigma26-077.tex`, §3.2). -/
theorem spechtChar_permConv_orthogonality {k : ℕ} (μ ν : k.Partition) :
    permConv (fun σ ↦ (spechtChar μ σ : ℂ)) (fun σ ↦ (spechtChar ν σ : ℂ)) =
      if μ = ν then
        ((k.factorial : ℂ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ)) •
          (fun σ ↦ (spechtChar μ σ : ℂ))
      else 0 :=
  permConv_spechtChar μ ν

/-- Durfee-square content-polynomial ratio (`sigma26-077.tex`, §3.2): for $1 \le n$ and $k \le n$,
$\frac{((n - 1) \uparrow \mu)}{(n \uparrow \mu)} = \prod_{i < d(\mu)}
\frac{n - 1 - (\mu'_i - (i + 1))}{n + (\mu_i - (i + 1))}$. -/
theorem partitionContentProd_ratio_durfee {k n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (μ : k.Partition) :
    partitionContentProd ((n - 1 : ℕ) : ℂ) μ / partitionContentProd (n : ℂ) μ =
      ∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
        ((n : ℂ) - 1 - (((YoungDiagram.ofPartition μ.conjugate).rowLen i : ℂ) -
            ((i + 1 : ℕ) : ℂ))) /
          ((n : ℂ) + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) := by
  have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast, partitionContentProd_sub_one_div (partitionContentProd_ne_zero_of_le hk μ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]

/-- Character expansion of $\mathrm{as}_{k,n}$ (`sigma26-077.tex`, §3.2): for $1 \le k$ and
$k + 1 \le n$, the character expansion of $\mathrm{as}_{k,n}$ has Durfee-square denominator
$(n : \mathbb{C}) + (\lambda_{i+1} - (i + 1))$. -/
theorem ascensionFun_char_expansion {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (σ : Equiv.Perm (Fin k)) :
    ascensionFun k n σ =
      (1 / (k.factorial : ℂ)) * ∑ μ : k.Partition,
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
          (∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
            ((n : ℂ) - 1 - (((YoungDiagram.ofPartition μ.conjugate).rowLen i : ℂ) -
                ((i + 1 : ℕ) : ℂ))) /
              ((n : ℂ) + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)))) *
          (spechtChar μ σ : ℂ) := by
  have hn1 : 1 ≤ n := by omega
  have hkn_le : k ≤ n := Nat.le_of_succ_le hkn
  have hidemp : toMonoidAlgebra (ascensionFun k n) =
      ∑ μ : k.Partition,
        (partitionContentProd ((n - 1 : ℕ) : ℂ) μ / partitionContentProd (n : ℂ) μ) •
          spechtCentralIdempotent ℂ μ := by
    rw [(ascensionFun_eq_permConv_gramFun_weingartenFun hk hkn).1, toMonoidAlgebra_permConv,
      toMonoidAlgebra_gramFun, toMonoidAlgebra_weingartenFun, sum_smul_spechtIdempotent_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [ite_eq_right (partitionContentProd_ne_zero_of_le hkn_le μ), div_eq_mul_inv]
  have hcoeff := congrArg (fun x ↦ x.coeff σ) hidemp
  rw [toMonoidAlgebra_coeff] at hcoeff
  rw [hcoeff, Finset.mul_sum]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    spechtCentralIdempotent_coeff, map_div₀, map_natCast]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [partitionContentProd_ratio_durfee hn1 hkn_le μ]
  ring

/-- Sharpness check for the sign in the Durfee denominator of `ascensionFun_char_expansion` at
$k = 2 \ge 1$, $n = 3 \ge k + 1$, $\sigma = 1 \in \mathfrak{S}_2$: $\mathrm{as}_{2,3}(1) = 5 / 12$,
whereas flipping the denominator sign to $n - (\lambda_i - i)$ evaluates to $2 / 3 \ne 5 / 12$. -/
theorem ascensionFun_char_expansion_paper_minus_sign_counterexample :
    let rhs : ℂ :=
      (1 / ((2 : ℕ).factorial : ℂ)) * ∑ μ : _root_.Nat.Partition 2,
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
          (∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
            ((3 : ℂ) - 1 - (((YoungDiagram.ofPartition μ.conjugate).rowLen i : ℂ) -
                ((i + 1 : ℕ) : ℂ))) /
              ((3 : ℂ) - (((YoungDiagram.ofPartition μ).rowLen i : ℂ) -
                ((i + 1 : ℕ) : ℂ)))) *
          (spechtChar μ (1 : Equiv.Perm (Fin 2)) : ℂ)
    ascensionFun 2 3 (1 : Equiv.Perm (Fin 2)) = 5 / 12 ∧
      rhs = 2 / 3 ∧
      ascensionFun 2 3 (1 : Equiv.Perm (Fin 2)) ≠ rhs := by
  intro rhs
  have has : ascensionFun 2 3 (1 : Equiv.Perm (Fin 2)) = 5 / 12 := by
    rw [ascensionFun_one 2 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [risingFactorial_zero, risingFactorial_succ]
    norm_num
  have htwo : ∀ μ : _root_.Nat.Partition 2,
      μ = _root_.Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := fun μ ↦ by
    by_cases h2 : 2 ∈ μ.parts
    · left; apply _root_.Nat.Partition.ext; rw [_root_.Nat.Partition.indiscrete_parts (by decide)]
      have hsum : (μ.parts.erase 2).sum = 0 := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
        rw [Multiset.sum_cons, μ.parts_sum] at hs; omega
      have herase : μ.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
        have hp := μ.parts_pos (Multiset.erase_subset 2 _ hx)
        have hle := Multiset.le_sum_of_mem hx; omega
      simpa [herase] using (Multiset.cons_erase h2).symm
    · right; apply _root_.Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
      have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun a ha ↦ by
          have hp := μ.parts_pos ha; have hle := μ.le_of_mem_parts ha
          have ha2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha); omega
      have hcard : μ.parts.card = 2 := by
        have hs := congrArg Multiset.sum hrep
        rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; exact hs.symm
      rwa [hcard] at hrep
  have hne_part : _root_.Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun h ↦ by
    have hc := congrArg (fun p : _root_.Nat.Partition 2 ↦ p.parts.card) h
    rw [_root_.Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have huniv : ({_root_.Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} :
      Finset (_root_.Nat.Partition 2)) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun μ ↦ by rcases htwo μ with rfl | rfl <;> simp
  set D₂ := YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 2)
  set D₁₁ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)
  have hcol₂ : D₂.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, _root_.Nat.Partition.indiscrete_parts (by decide)]
    simp
  have hrow₂ : D₂.rowLen 0 = 2 := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one (by omega : D₂.colLen 0 ≤ 1),
      YoungDiagram.card_ofPartition]
  have hdurf₂ : D₂.durfee = 1 := le_antisymm
    (by by_contra hgt
        have hm : (1, 1) ∈ D₂ := YoungDiagram.lt_durfee_iff.mp (by omega : 1 < D₂.durfee)
        have hlt := YoungDiagram.mem_iff_lt_colLen.mp hm
        have hle := D₂.colLen_anti 0 1 (by decide); omega)
    (Nat.succ_le_of_lt (YoungDiagram.lt_durfee_iff.mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < D₂.colLen 0))))
  have hcol₁₁ : D₁₁.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts]; simp
  have hrow₁₁ : D₁₁.rowLen 0 = 1 := by
    have hle : D₁₁.rowLen 0 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one 2 0
    have hgt : 0 < D₁₁.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < D₁₁.colLen 0))
    omega
  have hdurf₁₁ : D₁₁.durfee = 1 := le_antisymm
    (by by_contra hgt
        have hm : (1, 1) ∈ D₁₁ :=
          YoungDiagram.lt_durfee_iff.mp (by omega : 1 < D₁₁.durfee)
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hm
        have hle := D₁₁.rowLen_anti 0 1 (by decide); omega)
    (Nat.succ_le_of_lt (YoungDiagram.lt_durfee_iff.mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < D₁₁.colLen 0))))
  have hwrong : rhs = 2 / 3 := by
    dsimp only [rhs]
    simp_rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
    rw [← huniv, Finset.sum_insert (by simp [hne_part]), Finset.sum_singleton]
    change (1 / ((2 : ℕ).factorial : ℂ)) *
      ((Module.finrank ℚ (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete 2)) : ℂ) *
        (∏ i ∈ Finset.range (YoungDiagram.durfee D₂),
          ((3 : ℂ) - 1 - ((D₂.colLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) /
            ((3 : ℂ) - ((D₂.rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)))) *
        (spechtChar (_root_.Nat.Partition.indiscrete 2) 1 : ℂ) +
      (Module.finrank ℚ (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones 2)) : ℂ) *
        (∏ i ∈ Finset.range (YoungDiagram.durfee D₁₁),
          ((3 : ℂ) - 1 - ((D₁₁.colLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) /
            ((3 : ℂ) - ((D₁₁.rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)))) *
        (spechtChar (TauCeti.Nat.Partition.ones 2) 1 : ℂ)) = 2 / 3
    rw [hdurf₂, hdurf₁₁, Finset.prod_range_one, Finset.prod_range_one, hcol₂, hrow₂, hcol₁₁,
      hrow₁₁, finrank_spechtModule_indiscrete, finrank_spechtModule_ones, spechtChar_indiscrete,
      spechtChar_ones, Equiv.Perm.sign_one, Nat.factorial_two]
    norm_num
  refine ⟨has, hwrong, ?_⟩
  rw [has, hwrong]
  norm_num

/-! ### 2. Complex Parameters, Singularity Check, and Proposition 3.7 -/

/-- Sign-reflection symmetries $G_{k,-z}(\sigma) = (-1)^{\kappa(\sigma)} G_{k,z}(\sigma) =
(-1)^k (\mathrm{sgn}\,\sigma) G_{k,z}(\sigma)$ (`sigma26-077.tex`, §3.2). -/
theorem gramFun_neg_eq_sign {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    gramFun (-z) σ = (-1 : ℂ) ^ orbitCount σ * gramFun z σ ∧
      gramFun (-z) σ = (-1 : ℂ) ^ k * ((Equiv.Perm.sign σ : ℤ) : ℂ) * gramFun z σ := by
  refine ⟨?_, gramFun_neg z σ⟩
  rw [gramFun_def, gramFun_def, neg_eq_neg_one_mul, mul_pow]

/-- Sign-reflection symmetry $\mathrm{Wg}_{k,-z}(\sigma) = (-1)^k (\mathrm{sgn}\,\sigma)
\mathrm{Wg}_{k,z}(\sigma)$ (`sigma26-077.tex`, §3.2). -/
theorem weingartenFun_neg_eq_sign {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    weingartenFun (-z) σ = (-1 : ℂ) ^ k * ((Equiv.Perm.sign σ : ℤ) : ℂ) * weingartenFun z σ :=
  weingartenFun_neg z σ

/-- Complex invertibility criterion for $G_{k,z}$ in $\mathbb{C}[\mathfrak{S}_k]$
(`sigma26-077.tex`, §3.2): $G_{k,z}$ is invertible if and only if
$z \notin \{-(k - 1), \dots, k - 1\}$. -/
theorem isUnit_gramFun_complex_iff (k : ℕ) (z : ℂ) :
    IsUnit (toMonoidAlgebra (gramFun (k := k) z)) ↔
      ∀ j : ℕ, j < k → z ≠ (j : ℂ) ∧ z ≠ -(j : ℂ) := by
  rw [isUnit_toMonoidAlgebra_gramFun_iff]
  constructor
  · intro h j hj
    refine ⟨?_, ?_⟩
    · have habs : |(j : ℤ)| < (k : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg j)]
        exact_mod_cast hj
      simpa using h (j : ℤ) habs
    · have habs : |-(j : ℤ)| < (k : ℤ) := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
        exact_mod_cast hj
      simpa using h (-(j : ℤ)) habs
  · intro h j hj
    rw [abs_lt] at hj
    by_cases hj0 : 0 ≤ j
    · have hlt : j.toNat < k := by omega
      have hcast : ((j.toNat : ℕ) : ℂ) = (j : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hj0
      rw [← hcast]
      exact (h j.toNat hlt).1
    · have hlt : (-j).toNat < k := by omega
      have hcast : -(((-j).toNat : ℕ) : ℂ) = (j : ℂ) := by
        have h1 : (((-j).toNat : ℕ) : ℂ) = (-j : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -j)
        rw [h1]
        ring
      rw [← hcast]
      exact (h (-j).toNat hlt).2

/-- Singularity check at $k = 2$ and $z = -1$ (`sigma26-077.tex`, §3.2, proof of Proposition 3.7):
$-1 \notin \{0, 1\}$ yet $G_{2,-1}$ is not invertible in $\mathbb{C}[\mathfrak{S}_2]$. -/
theorem not_isUnit_gramFun_two_neg_one :
    (-1 : ℂ) ∉ ({0, 1} : Finset ℂ) ∧
      ¬ IsUnit (toMonoidAlgebra (gramFun (k := 2) (-1 : ℂ))) := by
  refine ⟨by norm_num, ?_⟩
  rw [isUnit_gramFun_complex_iff]
  intro h
  exact (h 1 (by decide)).2 (by norm_num)

private def durfeeEigenvalue {k : ℕ} (z : ℂ) (μ : k.Partition) : ℂ :=
  ∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
    (z - 1 - (((YoungDiagram.ofPartition μ).colLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) /
      (z + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)))

private lemma rowLen_le_card (D : YoungDiagram) (i : ℕ) : D.rowLen i ≤ D.card := by
  have hsub : (Finset.range (D.rowLen i)).image (fun j ↦ (i, j)) ⊆ D.cells := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  have hcard : ((Finset.range (D.rowLen i)).image (fun j ↦ (i, j))).card = D.rowLen i := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h, Finset.card_range]
  have hle := Finset.card_le_card hsub
  rwa [hcard] at hle

private lemma colLen_le_card (D : YoungDiagram) (j : ℕ) : D.colLen j ≤ D.card := by
  simpa [YoungDiagram.rowLen_transpose] using rowLen_le_card D.transpose j

private lemma toMonoidAlgebra_complexAscensionFun {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ∀ j : ℕ, j < k → z ≠ -(j : ℂ)) :
    toMonoidAlgebra (complexAscensionFun k z) =
      ∑ μ : k.Partition, durfeeEigenvalue z μ • spechtCentralIdempotent ℂ μ := by
  refine MonoidAlgebra.ext (Finsupp.ext fun σ ↦ ?_)
  rw [toMonoidAlgebra_coeff]
  have hrising_ne : ∀ w : ℂ, (∀ j : ℕ, j < k → w ≠ -(j : ℂ)) → risingFactorial w k ≠ 0 := by
    intro w hw
    rw [risingFactorial_def, Finset.prod_ne_zero_iff]
    intro j hj h0
    exact hw j (Finset.mem_range.mp hj) (eq_neg_of_add_eq_zero_left h0)
  let Plhs : Polynomial ℂ :=
    ∑ t ∈ Finset.range (fixedCount σ + 1),
      Polynomial.C ((-1 : ℂ) ^ (k - t) * (Nat.choose (fixedCount σ) t : ℂ)) *
        ∏ j ∈ Finset.range t, (Polynomial.X + Polynomial.C ((k - t + j : ℕ) : ℂ))
  have heval_Plhs : ∀ w : ℂ, (∀ j : ℕ, j < k → w ≠ -(j : ℂ)) →
      Polynomial.eval w Plhs = risingFactorial w k * complexAscensionFun k w σ := by
    intro w hw
    dsimp only [Plhs]
    rw [← Polynomial.coe_evalRingHom]
    simp only [map_sum, map_mul, map_prod, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [complexAscensionFun_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htle : t ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans (fixedCount_le σ)
    have hsplit : risingFactorial w k =
        risingFactorial w (k - t) * risingFactorial (w + ((k - t : ℕ) : ℂ)) t := by
      conv_lhs => rw [← Nat.sub_add_cancel htle]
      exact risingFactorial_add w (k - t) t
    have hden_ne : risingFactorial w (k - t) ≠ 0 :=
      left_ne_zero_of_mul (hsplit ▸ hrising_ne w hw)
    have hprod_t : (∏ j ∈ Finset.range t, (w + ((k - t + j : ℕ) : ℂ))) =
        risingFactorial (w + ((k - t : ℕ) : ℂ)) t := by
      rw [risingFactorial_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hprod_t, hsplit]
    field_simp [hden_ne]
  have hshift_mem : ∀ (μ : k.Partition) (i : ℕ),
      i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)) →
      (YoungDiagram.ofPartition μ).rowLen i - (i + 1) ∈ Finset.range k := by
    intro μ i hi
    have hii := YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi)
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hii
    have hle := rowLen_le_card (YoungDiagram.ofPartition μ) i
    rw [YoungDiagram.card_ofPartition] at hle
    exact Finset.mem_range.mpr (by omega)
  have hshift_inj : ∀ μ : k.Partition,
      Set.InjOn (fun i ↦ (YoungDiagram.ofPartition μ).rowLen i - (i + 1))
        (Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ))) := by
    intro μ i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    have hr₁ := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi₁))
    have hr₂ := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi₂))
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hanti := (YoungDiagram.ofPartition μ).rowLen_anti i₁ i₂ hlt.le; omega
    · rfl
    · have hanti := (YoungDiagram.ofPartition μ).rowLen_anti i₂ i₁ hgt.le; omega
  let shiftSet : k.Partition → Finset ℕ := fun μ ↦
    (Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ))).image
      (fun i ↦ (YoungDiagram.ofPartition μ).rowLen i - (i + 1))
  let Prhs : Polynomial ℂ :=
    ∑ μ : k.Partition,
      Polynomial.C ((spechtCentralIdempotent ℂ μ).coeff σ) *
        (∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
          (Polynomial.X - Polynomial.C (1 + (((YoungDiagram.ofPartition μ).colLen i : ℂ) -
            ((i + 1 : ℕ) : ℂ))))) *
        (∏ j ∈ Finset.range k \ shiftSet μ, (Polynomial.X + Polynomial.C (j : ℂ)))
  have heval_Prhs : ∀ w : ℂ, (∀ j : ℕ, j < k → w ≠ -(j : ℂ)) →
      Polynomial.eval w Prhs =
        risingFactorial w k *
          (∑ μ : k.Partition, durfeeEigenvalue w μ • spechtCentralIdempotent ℂ μ).coeff σ := by
    intro w hw
    dsimp only [Prhs]
    rw [← Polynomial.coe_evalRingHom]
    simp only [map_sum, map_mul, map_prod, map_sub, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hsub : shiftSet μ ⊆ Finset.range k := fun m hm ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm; exact hshift_mem μ i hi
    have hrf_split : risingFactorial w k =
        (∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
          (w + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)))) *
        (∏ j ∈ Finset.range k \ shiftSet μ, (w + (j : ℂ))) := by
      rw [risingFactorial_def, ← Finset.prod_sdiff hsub, mul_comm]
      congr 1
      rw [Finset.prod_image (hshift_inj μ)]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi)))]
    have hden_ne : (∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
        (w + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)))) ≠ 0 :=
      left_ne_zero_of_mul (hrf_split ▸ hrising_ne w hw)
    rw [hrf_split, durfeeEigenvalue, Finset.prod_div_distrib]
    have hnum_eq :
        (∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
          (w - (1 + (((YoungDiagram.ofPartition μ).colLen i : ℂ) - ((i + 1 : ℕ) : ℂ))))) =
        ∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
          (w - 1 - (((YoungDiagram.ofPartition μ).colLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hnum_eq]
    field_simp [hden_ne]
  have hinf : Set.Infinite {w : ℂ | Polynomial.eval w Plhs = Polynomial.eval w Prhs} := by
    have hinj : Function.Injective (fun m : ℕ ↦ ((k + 1 + m : ℕ) : ℂ)) :=
      fun a b h ↦ by have := Nat.cast_injective h; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩
    set n := k + 1 + m
    have hkn : k + 1 ≤ n := by omega
    have hn_no_pole : ∀ j : ℕ, j < k → (n : ℂ) ≠ -(j : ℂ) := fun j _ heq ↦ by
      have hZ : (n : ℤ) = -(j : ℤ) := by exact_mod_cast heq
      omega
    rw [Set.mem_ofPred_eq, heval_Plhs (n : ℂ) hn_no_pole, heval_Prhs (n : ℂ) hn_no_pole,
      complexAscensionFun_natCast]
    congr 1
    rw [ascensionFun_char_expansion hk hkn σ]
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      spechtCentralIdempotent_coeff, map_div₀, map_natCast, Finset.mul_sum, durfeeEigenvalue]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp_rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
    ring
  have hpoly_eq : Plhs = Prhs := Polynomial.eq_of_infinite_eval_eq Plhs Prhs hinf
  have heval_z := congrArg (Polynomial.eval z) hpoly_eq
  rw [heval_Plhs z hz, heval_Prhs z hz] at heval_z
  exact mul_left_cancel₀ (hrising_ne z hz) heval_z

/-- Complex convolution formula $\mathrm{as}_{k,z} = G_{k,z-1} * \mathrm{Wg}_{k,z}$ off the poles
$z \notin \{-(k - 1), \dots, k - 1\}$ (`sigma26-077.tex`, §3.2). -/
theorem permConv_gramFun_weingartenFun_eq_complexAscensionFun {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ∀ j : ℤ, |j| < (k : ℤ) → z ≠ (j : ℂ)) :
    permConv (gramFun (k := k) (z - 1)) (weingartenFun z) = complexAscensionFun k z := by
  have hz_neg : ∀ j : ℕ, j < k → z ≠ -(j : ℂ) := fun j hj ↦ by
    have habs : |-(j : ℤ)| < (k : ℤ) := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast hj
    simpa using hz (-(j : ℤ)) habs
  have hall := (partitionContentProd_ne_zero_iff (k := k) z).mpr hz
  apply toMonoidAlgebra_injective
  rw [toMonoidAlgebra_permConv, toMonoidAlgebra_gramFun, toMonoidAlgebra_weingartenFun,
    toMonoidAlgebra_complexAscensionFun hk hz_neg, sum_smul_spechtIdempotent_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [ite_eq_right (hall μ), ← div_eq_mul_inv, partitionContentProd_sub_one_div (hall μ)]
  rfl

/-- Complex invertibility criterion for $\mathrm{as}_{k,z}$ on its pole-free domain
$z \notin \{-(k - 1), \dots, 0\}$ (`sigma26-077.tex`, §3.2): for $1 \le k$,
$\mathrm{as}_{k,z}$ is invertible in $\mathbb{C}[\mathfrak{S}_k]$ if and only if
$z \notin \{1, \dots, k\}$. -/
theorem isUnit_toMonoidAlgebra_complexAscensionFun_iff {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ∀ j : ℕ, j < k → z ≠ -(j : ℂ)) :
    IsUnit (toMonoidAlgebra (complexAscensionFun k z)) ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ k → z ≠ (m : ℂ) := by
  have heig_ne_iff : (∀ μ : k.Partition, durfeeEigenvalue z μ ≠ 0) ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ k → z ≠ (m : ℂ) := by
    constructor
    · intro hall m hm1 hmk heq
      let parts : Multiset ℕ := (k - m + 1) ::ₘ Multiset.replicate (m - 1) 1
      have hpos : ∀ {a : ℕ}, a ∈ parts → 0 < a := fun {a} ha ↦ by
        rcases Multiset.mem_cons.mp ha with rfl | hmem
        · omega
        · rw [Multiset.eq_of_mem_replicate hmem]; decide
      have hsum : parts.sum = k := by
        simp only [parts, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
      let μ : k.Partition := ⟨parts, hpos, hsum⟩
      have hcol0 : (YoungDiagram.ofPartition μ).colLen 0 = m := by
        rw [YoungDiagram.colLen_zero_ofPartition]
        simp only [μ, parts, Multiset.card_cons, Multiset.card_replicate]; omega
      have hd0 : 0 < YoungDiagram.durfee (YoungDiagram.ofPartition μ) :=
        YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_colLen.mpr
          (by omega : 0 < (YoungDiagram.ofPartition μ).colLen 0))
      have hzero : durfeeEigenvalue z μ = 0 := by
        rw [durfeeEigenvalue]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hd0) ?_
        rw [heq, hcol0]; simp
      exact hall μ hzero
    · intro hne μ hzero
      rw [durfeeEigenvalue, Finset.prod_eq_zero_iff] at hzero
      obtain ⟨i, hi, hfac⟩ := hzero
      have hii : (i, i) ∈ YoungDiagram.ofPartition μ :=
        YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi)
      have hrow_lt := YoungDiagram.mem_iff_lt_rowLen.mp hii
      have hrow_le := rowLen_le_card (YoungDiagram.ofPartition μ) i
      rw [YoungDiagram.card_ofPartition] at hrow_le
      have hden_ne :
          z + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)) ≠ 0 := by
        intro h0
        have hcast : (((YoungDiagram.ofPartition μ).rowLen i - (i + 1) : ℕ) : ℂ) =
            ((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ) :=
          Nat.cast_sub hrow_lt
        rw [← hcast] at h0
        exact hz ((YoungDiagram.ofPartition μ).rowLen i - (i + 1)) (by omega)
          (eq_neg_of_add_eq_zero_left h0)
      have hnum0 :
          z - 1 - (((YoungDiagram.ofPartition μ).colLen i : ℂ) - ((i + 1 : ℕ) : ℂ)) = 0 :=
        (div_eq_zero_iff.mp hfac).resolve_right hden_ne
      have hcol_lt := YoungDiagram.mem_iff_lt_colLen.mp hii
      have hcol_le := colLen_le_card (YoungDiagram.ofPartition μ) i
      rw [YoungDiagram.card_ofPartition] at hcol_le
      let m : ℕ := (YoungDiagram.ofPartition μ).colLen i - i
      have hm_cast : (m : ℂ) = ((YoungDiagram.ofPartition μ).colLen i : ℂ) - (i : ℂ) :=
        Nat.cast_sub hcol_lt.le
      have hz_eq : z = (m : ℂ) := by
        rw [hm_cast]
        push_cast at hnum0
        linear_combination hnum0
      exact hne m (by omega) (by omega) hz_eq
  rw [← heig_ne_iff, toMonoidAlgebra_complexAscensionFun hk hz]
  constructor
  · rintro ⟨u, hu⟩ μ hzero
    have hmul :
        spechtCentralIdempotent ℂ μ *
          ∑ ν : k.Partition, durfeeEigenvalue z ν • spechtCentralIdempotent ℂ ν = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
      split_ifs with hμν
      · subst hμν; rw [hzero, zero_smul]
      · rw [smul_zero]
    have hbot : spechtCentralIdempotent ℂ μ = 0 := by
      calc spechtCentralIdempotent ℂ μ
          = spechtCentralIdempotent ℂ μ * 1 := (mul_one _).symm
        _ = spechtCentralIdempotent ℂ μ *
            ((∑ ν : k.Partition, durfeeEigenvalue z ν • spechtCentralIdempotent ℂ ν) *
              (u⁻¹ : _)) := by rw [← hu, Units.mul_inv]
        _ = (spechtCentralIdempotent ℂ μ *
              ∑ ν : k.Partition, durfeeEigenvalue z ν • spechtCentralIdempotent ℂ ν) *
              (u⁻¹ : _) := by rw [mul_assoc]
        _ = 0 := by rw [hmul, zero_mul]
    exact spechtCentralIdempotent_ne_zero ℂ μ hbot
  · intro hall
    let w : MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
      ∑ μ : k.Partition, (durfeeEigenvalue z μ)⁻¹ • spechtCentralIdempotent ℂ μ
    have hleft :
        (∑ μ : k.Partition, durfeeEigenvalue z μ • spechtCentralIdempotent ℂ μ) * w = 1 := by
      rw [sum_smul_spechtIdempotent_mul]
      refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans (sum_spechtCentralIdempotent ℂ k)
      rw [mul_inv_cancel₀ (hall μ), one_smul]
    have hright :
        w * (∑ μ : k.Partition, durfeeEigenvalue z μ • spechtCentralIdempotent ℂ μ) = 1 := by
      rw [sum_smul_spechtIdempotent_mul]
      refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans (sum_spechtCentralIdempotent ℂ k)
      rw [inv_mul_cancel₀ (hall μ), one_smul]
    exact isUnit_iff_exists.mpr ⟨w, hleft, hright⟩

/-- Sign-reflection identity $(\mathrm{sgn}\,\sigma) \mathrm{as}_{k,-n}(\sigma) =
\mathrm{ds}_{k,n}(\sigma)$ (`sigma26-077.tex`, §3.2). -/
theorem sign_mul_complexAscensionFun_neg_eq_descensionFun {k n : ℕ} (hk : k ≤ n)
    (σ : Equiv.Perm (Fin k)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * complexAscensionFun k (-(n : ℂ)) σ = descensionFun k n σ := by
  rw [complexAscensionFun_def, descensionFun_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfall_ne : fallingFactorial n (k - t) ≠ 0 := fallingFactorial_ne_zero (by omega)
  have hsign_ne : (-1 : ℂ) ^ (k - t) ≠ 0 := pow_ne_zero (k - t) (by norm_num)
  rw [risingFactorial_neg_natCast]
  field_simp [hfall_ne, hsign_ne]

private lemma permConv_sign_mul {k : ℕ} (f g : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    permConv (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * f σ)
      (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * g σ) π =
    ((Equiv.Perm.sign π : ℤ) : ℂ) * permConv f g π := by
  rw [permConv_def, permConv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hmul : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℂ) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) (map_mul Equiv.Perm.sign σ (σ⁻¹ * π))
    simp only [mul_inv_cancel_left, Units.val_mul, Int.cast_mul] at h
    exact h.symm
  calc
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * f σ) *
        (((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℂ) * g (σ⁻¹ * π))
      = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℂ)) *
          (f σ * g (σ⁻¹ * π)) := by ring
    _ = ((Equiv.Perm.sign π : ℤ) : ℂ) * (f σ * g (σ⁻¹ * π)) := by rw [hmul]

/-- **Proposition 3.7, part 1** (**Equation (3.3)**, `sigma26-077.tex`, §3.2): for $1 \le k$ and
$k \le n$, the descension function $\mathrm{ds}_{k,n}$ is the convolution inverse of
$\mathrm{as}_{k,n+1}$ in $\mathbb{C}[\mathfrak{S}_k]$. -/
theorem permConv_ascensionFun_descensionFun {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    permConv (ascensionFun k (n + 1)) (descensionFun k n) = permDelta ∧
      permConv (descensionFun k n) (ascensionFun k (n + 1)) = permDelta := by
  have hz_no_pole : ∀ j : ℤ, |j| < (k : ℤ) → -(n : ℂ) ≠ (j : ℂ) := by
    intro j hj heq
    rw [abs_lt] at hj
    have hZ : -(n : ℤ) = j := by exact_mod_cast heq
    omega
  have hds_eq : descensionFun k n =
      permConv (gramFun ((n + 1 : ℕ) : ℂ)) (weingartenFun (n : ℂ)) := by
    funext π
    rw [← sign_mul_complexAscensionFun_neg_eq_descensionFun hkn π,
      ← permConv_gramFun_weingartenFun_eq_complexAscensionFun hk hz_no_pole]
    have hsub : -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    have hsign_sq : ∀ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := fun σ ↦ by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hpow_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hg_neg : gramFun (k := k) (-(n : ℂ) - 1) =
        fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (((-1 : ℂ) ^ k • gramFun ((n + 1 : ℕ) : ℂ)) σ) := by
      funext σ
      rw [hsub, gramFun_neg, Pi.smul_apply, smul_eq_mul]
      ring
    have hw_neg : weingartenFun (k := k) (-(n : ℂ)) =
        fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (((-1 : ℂ) ^ k • weingartenFun (n : ℂ)) σ) := by
      funext σ
      rw [weingartenFun_neg, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hg_neg, hw_neg, permConv_sign_mul, ← mul_assoc, hsign_sq π, one_mul,
      permConv_smul_left, permConv_smul_right, smul_smul, hpow_sq, one_smul]
  have has_eq := (ascensionFun_eq_permConv_gramFun_weingartenFun hk (by omega : k + 1 ≤ n + 1)).1
  simp only [Nat.add_sub_cancel] at has_eq
  have hleft : permConv (ascensionFun k (n + 1)) (descensionFun k n) = permDelta := by
    rw [has_eq, hds_eq, permConv_assoc,
      ← permConv_assoc (weingartenFun ((n + 1 : ℕ) : ℂ)) (gramFun ((n + 1 : ℕ) : ℂ)),
      permConv_weingartenFun_gramFun_natCast_eq_permDelta (by omega : k ≤ n + 1),
      permDelta_permConv, permConv_gramFun_weingartenFun_natCast_eq_permDelta hkn]
  refine ⟨hleft, ?_⟩
  rw [permConv_comm_of_isClassFun (descensionFun_conj k n), hleft]

/-- **Proposition 3.7, part 2** (`sigma26-077.tex`, §3.2): for $1 \le k$ and $k \le n$, the
downward dimension recursion $\mathrm{Wg}_{k,n} = \mathrm{ds}_{k,n} * \mathrm{Wg}_{k,n+1}$
holds. -/
theorem weingartenFun_eq_permConv_descensionFun {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    weingartenFun (k := k) (n : ℂ) =
      permConv (descensionFun k n) (weingartenFun ((n + 1 : ℕ) : ℂ)) := by
  have hup := weingartenFun_eq_permConv_ascensionFun hk (by omega : k + 1 ≤ n + 1)
  simp only [Nat.add_sub_cancel] at hup
  rw [hup, ← permConv_assoc, (permConv_ascensionFun_descensionFun hk hkn).2, permDelta_permConv]

end Papers.arxiv_2510_21186

end
