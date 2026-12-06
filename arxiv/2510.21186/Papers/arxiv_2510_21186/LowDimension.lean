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

public import Papers.arxiv_2510_21186.AscensionProperties

import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Section 3.3: Weingarten Functions in Low Dimensions and Sequential Expansion
(`arXiv:2510.21186v4`)

This module formalizes Section 3.3 of Benoît Collins and Sho Matsumoto, *"Weingarten Calculus with
Virtual Isometries"* (`arXiv:2510.21186v4`, *SIGMA* 22 (2026), 077):
- **Equation (3.4)** (`unitaryWeingarten_formula_generalized`,
  `generalized_weingarten_unique_of_le`, `generalized_weingarten_nonunique_of_gt`): generalized
  Weingarten class functions satisfying
  $G_{k,n} * w_{k,n} * G_{k,n} = G_{k,n}$, validity of the unitary Weingarten integral formula for
  any such $w_{k,n}$, uniqueness when $k \le n$, and non-uniqueness when $n < k$;
- **Remark 3.9** (`weingartenFun_is_moorePenrose_inverse`, `moorePenrose_weingarten_unique`,
  `moorePenrose_weingarten_char_sum`): uniqueness under the additional reflexive condition
  $w_{k,n} * G_{k,n} * w_{k,n} = w_{k,n}$ among class functions, and the explicit character
  expansion restricted to partitions with $\ell(\lambda) \le n$;
- **Equation (3.5) sharpness counterexample** (`ascension_recursion_fails_at_two`):
  failure of Theorem 3.3 at $k = n = 2$, showing $\mathrm{Wg}_{2,2}(e_2) = 1/3$ while
  $(\mathrm{as}_{2,2} * w_{2,1})(e_2) = 1/12$ for *every* generalized inverse $w_{2,1}$ satisfying
  $G_{2,1} * w_{2,1} * G_{2,1} = G_{2,1}$;
- **Theorem 3.10** and **Equation (3.6)** (`equalDegreeKernel_eq_sphere_moment`,
  `weingarten_dim_eq_degree`): the equal-degree dimension recursion
  $\mathrm{Wg}_{n,n}(\pi) = \sum_{\tau \in \mathfrak{S}_{n-1}} a_n(\pi, \tau)
  \mathrm{Wg}_{n-1,n-1}(\tau)$ for $n \ge 1$, together with the worked $n = 2$ ($1/3$) and $n = 3$
  ($7/120$) evaluations (`weingarten_two_two_one_via_equalDegree`,
  `weingarten_three_three_one_via_equalDegree`);
- **Proposition 3.11** (`weingarten_iterated_ascension`, `weingarten_iterated_equalDegree`,
  `weingarten_sequential_expansion`) and **Example 3.12** (`weingartenFun_three_four_eq_sum`,
  `weingarten_three_four_example_3_12`): sequential expansion of $\mathrm{Wg}_{k,n}(\pi)$ for
  $1 \le k \le n$ in terms of $\mathrm{as}_{k,*}$ and $a_*$, the $12$-term specialization at
  $k = 3, n = 4$ with evaluations $\frac{7}{360}, -\frac{1}{180}, \frac{1}{360}$ agreeing with
  Eq. (3.2), plus a joint intended-domain witness
  (`nonvacuity_weingarten_virtual_isometry_summary`).

## Main declarations

- `unitaryWeingarten_formula_generalized`, `generalized_weingarten_unique_of_le`,
  `generalized_weingarten_nonunique_of_gt`: Equation (3.4).
- `weingartenFun_is_moorePenrose_inverse`, `moorePenrose_weingarten_unique`,
  `moorePenrose_weingarten_char_sum`: Remark 3.9.
- `ascension_recursion_fails_at_two`: Equation (3.5) sharpness counterexample.
- `equalDegreeKernel_eq_sphere_moment`, `weingarten_dim_eq_degree`,
  `weingarten_two_two_one_via_equalDegree`, `weingarten_three_three_one_via_equalDegree`:
  Theorem 3.10, Equation (3.6), and worked examples.
- `ascensionChainPerm`, `equalDegreeChainPerm`, `weingarten_iterated_ascension`,
  `weingarten_iterated_equalDegree`, `weingarten_sequential_expansion`: Proposition 3.11.
- `weingartenFun_three_four_eq_sum`, `weingarten_three_four_example_3_12`: Example 3.12.
- `nonvacuity_weingarten_virtual_isometry_summary`: concrete intended-domain joint witness at
  $k = 3, n = 4$.

## Source correspondence

- `sigma26-077.tex:1227-1236, 1253`:
  `unitaryWeingarten_formula_generalized`, `generalized_weingarten_unique_of_le`,
  `generalized_weingarten_nonunique_of_gt`.
- `sigma26-077.tex:1237-1255` (Remark 3.9): `weingartenFun_is_moorePenrose_inverse`,
  `moorePenrose_weingarten_unique`, `moorePenrose_weingarten_char_sum`.
- `sigma26-077.tex:1257-1269`:
  `ascension_recursion_fails_at_two`.
- `sigma26-077.tex:1274-1354`:
  `equalDegreeKernel_eq_sphere_moment`, `weingarten_dim_eq_degree`,
  `weingarten_two_two_one_via_equalDegree`, `weingarten_three_three_one_via_equalDegree`.
- `sigma26-077.tex:1356-1386`:
  `ascensionChainPerm`, `equalDegreeChainPerm`, `weingarten_iterated_ascension`,
  `weingarten_iterated_equalDegree`, `weingarten_sequential_expansion`.
- `sigma26-077.tex:1391-1404` (Example 3.12):
  `weingartenFun_three_four_eq_sum`, `weingarten_three_four_example_3_12`.

## Formalization Notes

None in Section 3.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Generalized Weingarten Functions, Equation (3.4), and Remark 3.9 -/

/-- Unitary Weingarten calculus for arbitrary dimensions (`sigma26-077.tex:1229-1233, 1253`):
for any $n, k \in \mathbb{N}$ and any class function $w : \mathfrak{S}_k \to \mathbb{C}$
satisfying Eq. (3.4) (`G_{k,n} * w * G_{k,n} = G_{k,n}`), the balanced Haar moment formula holds
with $w$. -/
theorem unitaryWeingarten_formula_generalized {n k : ℕ} {w : Equiv.Perm (Fin k) → ℂ}
    (hconj : ∀ σ τ : Equiv.Perm (Fin k), w (τ * σ * τ⁻¹) = w σ)
    (hpseudo : permConv (permConv (gramFun (n : ℂ)) w) (gramFun (n : ℂ)) = gramFun (n : ℂ))
    (i j i' j' : Fin k → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.1 (i r) (j r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.1 (i' r) (j' r)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (∏ r : Fin k, if i (σ r) = i' r then (1 : ℂ) else 0) *
          (∏ r : Fin k, if j (τ r) = j' r then (1 : ℂ) else 0) * w (σ * τ⁻¹) :=
  integral_prod_mul_conj_unitaryGroup_haarProb_of_isClassFun hconj hpseudo i j i' j'

/-- Uniqueness of generalized Weingarten functions when $k \le n$
(`sigma26-077.tex:1235`): any function $w : \mathfrak{S}_k \to \mathbb{C}$ satisfying
Eq. (3.4) (`G_{k,n} * w * G_{k,n} = G_{k,n}`) equals `weingartenFun (n : ℂ)`. -/
theorem generalized_weingarten_unique_of_le {k n : ℕ} (hk : k ≤ n)
    {w : Equiv.Perm (Fin k) → ℂ}
    (hpseudo : permConv (permConv (gramFun (n : ℂ)) w) (gramFun (n : ℂ)) = gramFun (n : ℂ)) :
    w = weingartenFun (n : ℂ) := by
  have hleft := permConv_weingartenFun_gramFun_natCast_eq_permDelta (k := k) hk
  have hright := permConv_gramFun_weingartenFun_natCast_eq_permDelta (k := k) hk
  calc
    w = permConv (permConv permDelta w) permDelta := by
          rw [permDelta_permConv, permConv_permDelta]
    _ = permConv (permConv (permConv (weingartenFun (n : ℂ)) (gramFun (n : ℂ))) w)
          (permConv (gramFun (n : ℂ)) (weingartenFun (n : ℂ))) := by
          rw [hleft, hright]
    _ = permConv (weingartenFun (n : ℂ))
          (permConv (permConv (permConv (gramFun (n : ℂ)) w) (gramFun (n : ℂ)))
            (weingartenFun (n : ℂ))) := by
          simp only [permConv_assoc]
    _ = permConv (weingartenFun (n : ℂ))
          (permConv (gramFun (n : ℂ)) (weingartenFun (n : ℂ))) := by
          rw [hpseudo]
    _ = weingartenFun (n : ℂ) := by
          rw [hright, permConv_permDelta]

private lemma permConv_gramFun_sign_eq_zero_of_lt {k n : ℕ} (hgt : n < k) :
    permConv (gramFun (k := k) (n : ℂ)) (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
  have hsign_char : (fun σ : Equiv.Perm (Fin k) ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) =
      fun σ ↦ (spechtChar (TauCeti.Nat.Partition.ones k) σ : ℂ) := by
    funext σ
    rw [spechtChar_ones]
  have hgram_sum : gramFun (k := k) (n : ℂ) =
      ∑ μ : k.Partition,
        ((k.factorial : ℂ)⁻¹ * (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
            partitionContentProd (n : ℂ) μ) •
          fun σ ↦ (spechtChar μ σ : ℂ) := by
    funext σ
    rw [gramFun_eq_sum_spechtChar (n : ℂ) σ, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hones_zero : partitionContentProd (n : ℂ) (TauCeti.Nat.Partition.ones k) = 0 := by
    rw [partitionContentProd_ones]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (sub_self _)
  funext π
  rw [hsign_char, hgram_sum, permConv_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hconv := congrFun (permConv_spechtChar μ (TauCeti.Nat.Partition.ones k)) π
  rw [permConv_def] at hconv
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hconv]
  by_cases hμ : μ = TauCeti.Nat.Partition.ones k
  · subst hμ
    simp [hones_zero]
  · simp [hμ]

/-- Non-uniqueness of generalized Weingarten class functions when $n < k$
(`sigma26-077.tex:1234`): there exist distinct class functions $w_1 \ne w_2$ on
$\mathfrak{S}_k$ both satisfying Eq. (3.4) (`G_{k,n} * w * G_{k,n} = G_{k,n}`). -/
theorem generalized_weingarten_nonunique_of_gt {k n : ℕ} (hgt : n < k) :
    ∃ w₁ w₂ : Equiv.Perm (Fin k) → ℂ,
      w₁ ≠ w₂ ∧
      (∀ σ τ : Equiv.Perm (Fin k), w₁ (τ * σ * τ⁻¹) = w₁ σ) ∧
      (∀ σ τ : Equiv.Perm (Fin k), w₂ (τ * σ * τ⁻¹) = w₂ σ) ∧
      permConv (permConv (gramFun (n : ℂ)) w₁) (gramFun (n : ℂ)) = gramFun (n : ℂ) ∧
      permConv (permConv (gramFun (n : ℂ)) w₂) (gramFun (n : ℂ)) = gramFun (n : ℂ) := by
  let sgn : Equiv.Perm (Fin k) → ℂ := fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)
  refine ⟨weingartenFun (n : ℂ), weingartenFun (n : ℂ) + sgn, ?_, weingartenFun_conj (n : ℂ),
    ?_, permConv_gramFun_weingartenFun_gramFun (n : ℂ), ?_⟩
  · intro heq
    have h1 := congrFun heq (1 : Equiv.Perm (Fin k))
    simp [sgn] at h1
  · intro σ τ
    have hsgn : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    simp [sgn, hsgn, weingartenFun_conj]
  · rw [permConv_add_right, permConv_gramFun_sign_eq_zero_of_lt hgt, add_zero]
    exact permConv_gramFun_weingartenFun_gramFun (n : ℂ)

/-- **Remark 3.9, existence** (`sigma26-077.tex:1237-1255`): `weingartenFun (n : ℂ)`
is a class function satisfying both Moore–Penrose convolution equations
$G_{k,n} * W_{k,n} * G_{k,n} = G_{k,n}$ and $W_{k,n} * G_{k,n} * W_{k,n} = W_{k,n}$. -/
theorem weingartenFun_is_moorePenrose_inverse (k n : ℕ) :
    (∀ σ τ : Equiv.Perm (Fin k),
      weingartenFun (n : ℂ) (τ * σ * τ⁻¹) = weingartenFun (n : ℂ) σ) ∧
    permConv (permConv (gramFun (k := k) (n : ℂ)) (weingartenFun (n : ℂ))) (gramFun (n : ℂ)) =
      gramFun (n : ℂ) ∧
    permConv (permConv (weingartenFun (k := k) (n : ℂ)) (gramFun (n : ℂ)))
        (weingartenFun (n : ℂ)) = weingartenFun (n : ℂ) :=
  ⟨weingartenFun_conj (n : ℂ), permConv_gramFun_weingartenFun_gramFun (n : ℂ),
    permConv_weingartenFun_gramFun_weingartenFun (n : ℂ)⟩

/-- **Remark 3.9, uniqueness** (`sigma26-077.tex:1237-1245`): any class function
$w : \mathfrak{S}_k \to \mathbb{C}$ satisfying both $G_{k,n} * w * G_{k,n} = G_{k,n}$ and
$w * G_{k,n} * w = w$ coincides with $W_{k,n} = \mathrm{weingartenFun}\,(n : \mathbb{C})$. -/
theorem moorePenrose_weingarten_unique {k n : ℕ} {w : Equiv.Perm (Fin k) → ℂ}
    (hconj : ∀ σ τ : Equiv.Perm (Fin k), w (τ * σ * τ⁻¹) = w σ)
    (hpseudo : permConv (permConv (gramFun (n : ℂ)) w) (gramFun (n : ℂ)) = gramFun (n : ℂ))
    (hrefl : permConv (permConv w (gramFun (n : ℂ))) w = w) :
    w = weingartenFun (n : ℂ) :=
  eq_weingartenFun_of_pseudoInverse (n : ℂ) hconj hpseudo hrefl

/-- **Remark 3.9, explicit character expansion** (`sigma26-077.tex:1246-1252`): for
all $k, n \in \mathbb{N}$, $W_{k,n}(\sigma) = \frac{1}{k!} \sum_{\lambda \vdash k,\,
\ell(\lambda) \le n} \frac{f^\lambda}{(n \uparrow \lambda)} \chi^\lambda(\sigma)$, where
$\ell(\lambda) = |\lambda.\mathrm{parts}|$ and $f^\lambda = \chi^\lambda(e_k)$. -/
theorem moorePenrose_weingarten_char_sum (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) σ =
      (1 / (k.factorial : ℂ)) *
        ∑ μ ∈ Finset.univ.filter (fun μ : k.Partition ↦ μ.parts.card ≤ n),
          ((spechtChar μ 1 : ℂ) / partitionContentProd (n : ℂ) μ) * (spechtChar μ σ : ℂ) := by
  rw [weingartenFun_def, one_div, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hzero_iff : partitionContentProd (n : ℂ) μ = 0 ↔ ¬ μ.parts.card ≤ n := by
    rw [partitionContentProd_natCast_eq_zero_iff, YoungDiagram.colLen_zero_ofPartition, not_le]
  have hf : (spechtChar μ (1 : Equiv.Perm (Fin k)) : ℂ) =
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) := by
    exact_mod_cast spechtChar_one μ
  by_cases hle : μ.parts.card ≤ n
  · have hne : partitionContentProd (n : ℂ) μ ≠ 0 := fun h0 ↦ (hzero_iff.mp h0) hle
    rw [ite_eq_right hne, ite_eq_left hle, hf]
  · have h0 : partitionContentProd (n : ℂ) μ = 0 := hzero_iff.mpr hle
    rw [ite_eq_left h0, ite_eq_right hle, zero_mul]

/-! ### 2. Sharpness Counterexample at $k = n = 2$ -/

private lemma sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    (∑ π : Equiv.Perm (Fin 2), f π) = f 1 + f (Equiv.swap 0 1) := by
  have huniv : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [← huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]

/-- Sharpness of $k < n$ in Theorem 3.3 (`Eq. (3.5)`, `sigma26-077.tex:1257-1269`): at
$k = n = 2$, $\mathrm{Wg}_{2,2}(e_2) = 1/3$ and
$\mathrm{as}_{2,2}(\pi) = 1/6$ for all $\pi \in \mathfrak{S}_2$, whereas for *every* generalized
inverse $w_{2,1} : \mathfrak{S}_2 \to \mathbb{C}$ satisfying
$G_{2,1} * w_{2,1} * G_{2,1} = G_{2,1}$, one has
$\sum_{\pi \in \mathfrak{S}_2} w_{2,1}(\pi) = 1/2$ and
$(\mathrm{as}_{2,2} * w_{2,1})(e_2) = 1/12 \ne \mathrm{Wg}_{2,2}(e_2)$. -/
theorem ascension_recursion_fails_at_two :
    weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) = 1 / 3 ∧
    (∀ π : Equiv.Perm (Fin 2), ascensionFun 2 2 π = 1 / 6) ∧
    ∀ w₂₁ : Equiv.Perm (Fin 2) → ℂ,
      permConv (permConv (gramFun (1 : ℂ)) w₂₁) (gramFun (1 : ℂ)) = gramFun (1 : ℂ) →
        permConv (ascensionFun 2 2) w₂₁ (1 : Equiv.Perm (Fin 2)) =
          (∑ π : Equiv.Perm (Fin 2), ascensionFun 2 2 π * w₂₁ π) ∧
        (∑ π : Equiv.Perm (Fin 2), w₂₁ π) = 1 / 2 ∧
        permConv (ascensionFun 2 2) w₂₁ (1 : Equiv.Perm (Fin 2)) = 1 / 12 ∧
        weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) ≠
          permConv (ascensionFun 2 2) w₂₁ (1 : Equiv.Perm (Fin 2)) := by
  have hwg22 : weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) = 1 / 3 := by
    rw [weingartenFun_two_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have has1 : ascensionFun 2 2 (1 : Equiv.Perm (Fin 2)) = 1 / 6 := by
    rw [ascensionFun_one 2 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [risingFactorial_zero, risingFactorial_succ]
    norm_num
  have has_swap : ascensionFun 2 2 (Equiv.swap (0 : Fin 2) 1) = 1 / 6 := by
    have hf0 : fixedCount (Equiv.swap (0 : Fin 2) 1) = 0 := by rw [fixedCount_def]; decide
    rw [ascensionFun_of_fixedCount_eq_zero 2 hf0, risingFactorial_succ, risingFactorial_succ,
      risingFactorial_zero]
    norm_num
  have has_all : ∀ π : Equiv.Perm (Fin 2), ascensionFun 2 2 π = 1 / 6 := by
    have hcases : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
    intro π
    rcases hcases π with rfl | rfl
    · exact has1
    · exact has_swap
  refine ⟨hwg22, has_all, fun w₂₁ hpseudo ↦ ?_⟩
  have hinv_two : ∀ π : Equiv.Perm (Fin 2), π⁻¹ = π := by decide
  have hconv_eq : permConv (ascensionFun 2 2) w₂₁ (1 : Equiv.Perm (Fin 2)) =
      ∑ π : Equiv.Perm (Fin 2), ascensionFun 2 2 π * w₂₁ π := by
    rw [permConv_def]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [mul_one, hinv_two π]
  have hG1 : ∀ σ : Equiv.Perm (Fin 2), gramFun (1 : ℂ) σ = 1 := fun σ ↦ by
    rw [gramFun_def, one_pow]
  have hGw : ∀ τ : Equiv.Perm (Fin 2),
      permConv (gramFun (1 : ℂ)) w₂₁ τ = ∑ π : Equiv.Perm (Fin 2), w₂₁ π := fun τ ↦ by
    rw [permConv_def]
    simp_rw [hG1, one_mul]
    exact Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin 2))).trans (Equiv.mulRight τ)) w₂₁
  have heval1 := congrFun hpseudo (1 : Equiv.Perm (Fin 2))
  rw [permConv_def] at heval1
  simp_rw [hGw, hG1, mul_one] at heval1
  rw [sum_perm_fin_two] at heval1
  have hsum_w : (∑ π : Equiv.Perm (Fin 2), w₂₁ π) = 1 / 2 := by
    linear_combination (1 / 2 : ℂ) * heval1
  have hval : permConv (ascensionFun 2 2) w₂₁ (1 : Equiv.Perm (Fin 2)) = 1 / 12 := by
    rw [hconv_eq]
    simp_rw [has_all, ← Finset.mul_sum, hsum_w]
    norm_num
  refine ⟨hconv_eq, hsum_w, hval, ?_⟩
  rw [hwg22, hval]
  norm_num

/-! ### 3. Theorem 3.10: Equal-Degree Dimension Recursion -/

private def extendPermLast {d : ℕ} (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases (Fin.last d) (fun i ↦ (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last d) (fun i ↦ (τ.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp
    · simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp
    · simp

private lemma mul_conj_eq_norm_sq' (z : ℂ) :
    z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma continuous_prod_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) =
        fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℂ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hs), ih hs]

/-- Sphere-moment representation of the equal-degree kernel $a_n(\pi, \tau)$
(`sigma26-077.tex:1333-1353`): for $n \ge 1$, $\pi \in \mathfrak{S}_n$, and
$\tau \in \mathfrak{S}_{n-1}$, $a_n(\pi, \tau)$ equals the uniform sphere expectation
$\mathbb{E}\big[\big(\prod_{i=1}^{n-1} (\delta_{i, \pi(\tau(i))} - x_i
\overline{x_{\pi(\tau(i))}})\big) x_n \overline{x_{\pi(n)}}\big]$. -/
theorem equalDegreeKernel_eq_sphere_moment {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin (n - 1))) :
    equalDegreeKernel n π τ =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ((∏ i : Fin (n - 1),
          ((if Fin.castLE (Nat.sub_le n 1) i = π (Fin.castLE (Nat.sub_le n 1) (τ i))
              then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE (Nat.sub_le n 1) i) *
              starRingEnd ℂ
                ((x : EuclideanSpace ℂ (Fin n)) (π (Fin.castLE (Nat.sub_le n 1) (τ i)))))) *
          ((x : EuclideanSpace ℂ (Fin n)) (lastIndex hn) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (π (lastIndex hn)))))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hcast : ∀ i : Fin d, Fin.castLE (Nat.sub_le (d + 1) 1) i = i.castSucc := fun _ ↦ rfl
  have hlast : lastIndex hn = Fin.last d := lastIndex_succ d
  let σ : Equiv.Perm (Fin (d + 1)) := π * extendPermLast (d := d) τ
  have hσ_cast : ∀ i : Fin d, σ i.castSucc = π (τ i).castSucc := fun i ↦ by
    simp [σ, extendPermLast, Equiv.Perm.mul_apply]
  have hσ_last : σ (Fin.last d) = π (Fin.last d) := by
    simp [σ, extendPermLast, Equiv.Perm.mul_apply]
  let fixSub : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ π (τ i).castSucc = i.castSucc
  let nonFixSub : Finset (Fin d) :=
    Finset.univ.filter fun i : Fin d ↦ ¬ π (τ i).castSucc = i.castSucc
  let F : Finset (Fin (d + 1)) := fixSub.map Fin.castSuccEmb
  let F' : Finset (Fin (d + 1)) := Finset.univ \ F
  have hdisj_sub : Disjoint fixSub nonFixSub := Finset.disjoint_filter_filter_not _ _ _
  have hunion_sub : fixSub ∪ nonFixSub = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_F : F.card = pairFixedCount π τ := by
    rw [Finset.card_map, pairFixedCount_def]
    rfl
  have hmem_F : ∀ j : Fin (d + 1), j ∈ F ↔ j ≠ Fin.last d ∧ σ j = j := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [F]
    · simp [F, fixSub, hσ_cast, eq_comm]
  have hF'_eq : F' = insert (Fin.last d) (nonFixSub.map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [F', F]
    · simp [F', F, fixSub, nonFixSub]
  have hlast_not_mem : Fin.last d ∉ nonFixSub.map Fin.castSuccEmb := by simp
  have hσ_F' : ∀ j ∈ F', σ j ∈ F' := by
    intro j hj
    rw [Finset.mem_sdiff] at hj ⊢
    refine ⟨Finset.mem_univ _, fun hmem ↦ hj.2 ?_⟩
    have hfix := ((hmem_F (σ j)).mp hmem).2
    have hjeq : σ j = j := σ.injective hfix
    rw [← hjeq]
    exact hmem
  have hcard_F' : F'.card = d + 1 - F.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hintegrand : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
      ((∏ i : Fin d,
        ((if Fin.castLE (Nat.sub_le (d + 1) 1) i =
            π (Fin.castLE (Nat.sub_le (d + 1) 1) (τ i)) then (1 : ℂ) else 0) -
          (x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.castLE (Nat.sub_le (d + 1) 1) i) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1)))
              (π (Fin.castLE (Nat.sub_le (d + 1) 1) (τ i)))))) *
        ((x : EuclideanSpace ℂ (Fin (d + 1))) (lastIndex hn) *
          starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (lastIndex hn))))) =
      ∑ S ∈ F.powerset,
        (-1 : ℂ) ^ (d + (F.card - S.card)) *
          ∏ j ∈ S ∪ F', ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2) := by
    intro x
    simp_rw [hcast, hlast, ← hσ_cast, ← hσ_last]
    rw [← hunion_sub, Finset.prod_union hdisj_sub]
    have hfix_prod :
        (∏ i ∈ fixSub,
          ((if i.castSucc = σ i.castSucc then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ i.castSucc)))) =
        (-1 : ℂ) ^ fixSub.card *
          ∑ S ∈ F.powerset, (-1 : ℂ) ^ (F.card - S.card) *
            ∏ j ∈ S, ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2) := by
      have hmap : (∏ i ∈ fixSub,
            ((if i.castSucc = σ i.castSucc then (1 : ℂ) else 0) -
              (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
                 starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ i.castSucc)))) =
          ∏ j ∈ F, ((if j = σ j then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) j *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j))) :=
        (Finset.prod_map fixSub Fin.castSuccEmb (fun j ↦
          (if j = σ j then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) j *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j)))).symm
      rw [hmap]
      have hterm : ∀ j ∈ F,
          ((if j = σ j then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) j *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j))) =
          (-1 : ℂ) * (((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2) + (-1 : ℂ)) := by
        intro j hj
        have heq : σ j = j := ((hmem_F j).mp hj).2
        rw [heq, ite_eq_left rfl, mul_conj_eq_norm_sq']
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_map, Finset.prod_add]
      congr 1
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hsub : S ⊆ F := Finset.mem_powerset.mp hS
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_map, mul_comm]
    have hF'_prod :
        (∏ i ∈ nonFixSub,
          ((if i.castSucc = σ i.castSucc then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ i.castSucc)))) *
          ((x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ (Fin.last d)))) =
        (-1 : ℂ) ^ nonFixSub.card *
          ∏ j ∈ F', ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2) := by
      have hterm : ∀ i ∈ nonFixSub,
          ((if i.castSucc = σ i.castSucc then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ i.castSucc))) =
          (-1 : ℂ) * ((x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ i.castSucc))) := by
        intro i hi
        have hne : i.castSucc ≠ σ i.castSucc := by
          rw [hσ_cast]
          exact fun h ↦ (Finset.mem_filter.mp hi).2 h.symm
        rw [ite_eq_right hne]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
      congr 1
      have hmap : (∏ i ∈ nonFixSub,
            (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ i.castSucc))) =
          ∏ j ∈ nonFixSub.map Fin.castSuccEmb,
            (x : EuclideanSpace ℂ (Fin (d + 1))) j *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j)) :=
        (Finset.prod_map nonFixSub Fin.castSuccEmb (fun j ↦
          (x : EuclideanSpace ℂ (Fin (d + 1))) j *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j)))).symm
      have hins :
          ((x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ (Fin.last d)))) *
          (∏ j ∈ nonFixSub.map Fin.castSuccEmb,
            (x : EuclideanSpace ℂ (Fin (d + 1))) j *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j))) =
          ∏ j ∈ insert (Fin.last d) (nonFixSub.map Fin.castSuccEmb),
            (x : EuclideanSpace ℂ (Fin (d + 1))) j *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j)) :=
        (Finset.prod_insert (f := fun j ↦
          (x : EuclideanSpace ℂ (Fin (d + 1))) j *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j))) hlast_not_mem).symm
      rw [hmap, mul_comm, hins, ← hF'_eq, Finset.prod_mul_distrib]
      have hbij : (∏ j ∈ F', starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (σ j))) =
          ∏ j ∈ F', starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) j) := by
        refine Finset.prod_bij (fun j _ ↦ σ j) hσ_F' (fun _ _ _ _ h ↦ σ.injective h) ?_
          (fun _ _ ↦ rfl)
        intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        rw [Finset.mem_sdiff] at hj ⊢
        refine ⟨Finset.mem_univ _, fun hmem ↦ hj.2 ?_⟩
        have hfix := ((hmem_F (σ.symm j)).mp hmem).2
        have hjeq : j = σ.symm j := by simpa [σ.apply_symm_apply] using hfix
        rw [hjeq]
        exact hmem
      rw [hbij, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ mul_conj_eq_norm_sq' _
    rw [mul_assoc, hfix_prod, hF'_prod]
    have hcard_sum : fixSub.card + nonFixSub.card = d := by
      rw [← Finset.card_union_of_disjoint hdisj_sub, hunion_sub, Finset.card_univ,
        Fintype.card_fin]
    have hpow : (-1 : ℂ) ^ fixSub.card * (-1 : ℂ) ^ nonFixSub.card = (-1 : ℂ) ^ d := by
      rw [← pow_add, hcard_sum]
    have hcomm : ∀ a b c e : ℂ, (a * b) * (c * e) = (a * c) * (b * e) := fun _ _ _ _ ↦ by ring
    rw [hcomm, hpow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hdisjS : Disjoint S F' :=
      Disjoint.mono_left (Finset.mem_powerset.mp hS) disjoint_sdiff_self_right
    rw [mul_assoc, ← Finset.prod_union hdisjS, pow_add, ← mul_assoc]
  have hintegral_eq :
      (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        ((∏ i : Fin (d + 1 - 1),
          ((if Fin.castLE (Nat.sub_le (d + 1) 1) i =
              π (Fin.castLE (Nat.sub_le (d + 1) 1) (τ i)) then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.castLE (Nat.sub_le (d + 1) 1) i) *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1)))
                (π (Fin.castLE (Nat.sub_le (d + 1) 1) (τ i)))))) *
          ((x : EuclideanSpace ℂ (Fin (d + 1))) (lastIndex hn) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (lastIndex hn)))))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1)))) =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        (∑ S ∈ F.powerset,
          (-1 : ℂ) ^ (d + (F.card - S.card)) *
            ∏ j ∈ S ∪ F', ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1))) :=
    integral_congr_ae (Filter.Eventually.of_forall hintegrand)
  rw [hintegral_eq]
  have hint : ∀ S ∈ F.powerset,
      Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        (-1 : ℂ) ^ (d + (F.card - S.card)) *
          ∏ j ∈ S ∪ F', ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2))
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1)))) := by
    intro S _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_prod_finset _ fun j _ ↦ ?_)
    have hcoord : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        (x : EuclideanSpace ℂ (Fin (d + 1))) j :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℂ) j).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp hcoord.norm).pow 2
  rw [integral_sum_finset _ hint]
  have hmom : ∀ S ∈ F.powerset,
      (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        (-1 : ℂ) ^ (d + (F.card - S.card)) *
          (∏ j ∈ S ∪ F', ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1)))) =
      (-1 : ℂ) ^ (d + (pairFixedCount π τ - S.card)) *
        (1 / risingFactorial ((d + 1 : ℕ) : ℂ) (S.card + (d + 1 - pairFixedCount π τ))) := by
    intro S hS
    rw [integral_const_mul, hcard_F]
    congr 1
    let m : Fin (d + 1) → ℕ := fun j ↦ if j ∈ S ∪ F' then 1 else 0
    have hprod_eq : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        (∏ j ∈ S ∪ F', ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ) ^ 2)) =
        ∏ j : Fin (d + 1), (((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ)) ^ (2 * m j)) := by
      intro x
      rw [← Finset.prod_subset (Finset.subset_univ (S ∪ F'))]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [m, ite_eq_left hj, mul_one]
      · intro j _ hj
        simp only [m, ite_eq_right hj, mul_zero, pow_zero]
    simp_rw [hprod_eq]
    rw [sphere_monomial_norm_sq_moment (Nat.succ_pos d) m]
    have hfac1 : (∏ j : Fin (d + 1), ((m j).factorial : ℂ)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        by_cases hj : j ∈ S ∪ F'
        · simp only [m, ite_eq_left hj, Nat.factorial_one, Nat.cast_one]
        · simp only [m, ite_eq_right hj, Nat.factorial_zero, Nat.cast_one]
    have hsum_m : (∑ j : Fin (d + 1), m j) = S.card + (d + 1 - pairFixedCount π τ) := by
      have hdisjS : Disjoint S F' :=
        Disjoint.mono_left (Finset.mem_powerset.mp hS) disjoint_sdiff_self_right
      have hm_card : (∑ j : Fin (d + 1), m j) = (S ∪ F').card := by
        simp only [m, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      rw [hm_card, Finset.card_union_of_disjoint hdisjS, hcard_F', hcard_F]
    rw [hfac1, hsum_m]
  rw [Finset.sum_congr rfl hmom, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.pairwise_disjoint_powersetCard F hij]
  have hgroup :
      (∑ s ∈ Finset.range (F.card + 1),
        ∑ S ∈ F.powersetCard s,
          (-1 : ℂ) ^ (d + (pairFixedCount π τ - S.card)) *
            (1 / risingFactorial ((d + 1 : ℕ) : ℂ)
              (S.card + (d + 1 - pairFixedCount π τ)))) =
      ∑ s ∈ Finset.range (pairFixedCount π τ + 1),
        (Nat.choose (pairFixedCount π τ) s : ℂ) *
          ((-1 : ℂ) ^ (d + (pairFixedCount π τ - s)) *
            (1 / risingFactorial ((d + 1 : ℕ) : ℂ)
              (s + (d + 1 - pairFixedCount π τ)))) := by
    rw [hcard_F]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∀ S ∈ F.powersetCard s,
        (-1 : ℂ) ^ (d + (pairFixedCount π τ - S.card)) *
          (1 / risingFactorial ((d + 1 : ℕ) : ℂ)
            (S.card + (d + 1 - pairFixedCount π τ))) =
        (-1 : ℂ) ^ (d + (pairFixedCount π τ - s)) *
          (1 / risingFactorial ((d + 1 : ℕ) : ℂ)
            (s + (d + 1 - pairFixedCount π τ))) := fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hcard_F,
      nsmul_eq_mul]
  rw [hgroup, ← Finset.sum_range_reflect, equalDegreeKernel_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htle : t ≤ pairFixedCount π τ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hfle : pairFixedCount π τ ≤ d := pairFixedCount_le π τ
  have hsub1 : pairFixedCount π τ - (pairFixedCount π τ - t) = t := Nat.sub_sub_self htle
  have hsub2 : pairFixedCount π τ - t + (d + 1 - pairFixedCount π τ) = d + 1 - t := by omega
  have hsign : (-1 : ℂ) ^ (d + t) = (-1 : ℂ) ^ (d + 1 - t + 1) := by
    have heq1 : d + t = (d - t) + 2 * t := by omega
    have heq2 : d + 1 - t + 1 = (d - t) + 2 * 1 := by omega
    rw [heq1, heq2, pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow]
  rw [Nat.add_sub_cancel, hsub1, hsub2, Nat.choose_symm htle, hsign]
  ring

private lemma reflection_row_inner_castSucc' {d : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) (i j : Fin (d + 1)) :
    (∑ p : Fin d,
      Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) i p.castSucc *
        starRingEnd ℂ (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) j p.castSucc)) =
      (if i = j then (1 : ℂ) else 0) -
        (x : EuclideanSpace ℂ (Fin (d + 1))) i *
          starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) j) := by
  have hx : ‖(x : EuclideanSpace ℂ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hU := Matrix.mem_unitaryGroup_iff.mp (Matrix.reflectionMat_mem_unitaryGroup hx)
  have hij := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ ↦ M i j) hU
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply] at hij
  rw [Fin.sum_univ_castSucc, Matrix.reflectionMat_apply_last hx i,
    Matrix.reflectionMat_apply_last hx j] at hij
  exact eq_sub_of_add_eq hij

/-- **Theorem 3.10** (`sigma26-077.tex:1274-1287, 1307-1354`): for $1 \le n$ and
$\pi \in \mathfrak{S}_n$, $\mathrm{Wg}_{n,n}(\pi) = \sum_{\tau \in \mathfrak{S}_{n-1}}
a_n(\pi, \tau) \mathrm{Wg}_{n-1,n-1}(\tau)$. -/
theorem weingarten_dim_eq_degree {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    weingartenFun (n : ℂ) π =
      ∑ τ : Equiv.Perm (Fin (n - 1)),
        equalDegreeKernel n π τ * weingartenFun ((n - 1 : ℕ) : ℂ) τ := by
  rw [weingarten_eq_haar_col_moment le_rfl π]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Fin.castLE_refl]
  have hentry_lt : ∀ (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)
      (V : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin (d + 1)) (r : Fin d),
      (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V).1 i r.castSucc =
        ∑ p : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) i p.castSucc *
          V.1 p r := by
    intro x V i r
    change (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) *
      (Matrix.unitaryBlockDiagOne V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) i r.castSucc = _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.unitaryBlockDiagOne_apply_last_castSucc, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.unitaryBlockDiagOne_apply_castSucc_castSucc]
  have hentry_last : ∀ (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)
      (V : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin (d + 1)),
      (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V).1 i (Fin.last d) =
        (x : EuclideanSpace ℂ (Fin (d + 1))) i := by
    intro x V i
    rw [← Matrix.lastColSphere_apply,
      Matrix.reflectionUnitary_mul_unitaryBlockDiagOne_lastColSphere]
  let F : Matrix.unitaryGroup (Fin (d + 1)) ℂ → ℂ := fun U ↦
    (∏ r : Fin (d + 1), U.1 r r) * (∏ r : Fin (d + 1), starRingEnd ℂ (U.1 (π r) r))
  have hF_int : Integrable F (haarProb (Matrix.unitaryGroup (Fin (d + 1)) ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (continuous_prod_finset _ fun r _ ↦ ?_).mul
      (continuous_prod_finset _ fun r _ ↦ Complex.continuous_conj.comp ?_)
    · exact (continuous_apply r).comp ((continuous_apply r).comp continuous_subtype_val)
    · exact (continuous_apply r).comp ((continuous_apply (π r)).comp continuous_subtype_val)
  change ∫ U, F U ∂haarProb (Matrix.unitaryGroup (Fin (d + 1)) ℂ) = _
  rw [integral_unitaryGroup_haarProb_eq_integral_integral hF_int]
  have hinner : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        F (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V)
        ∂haarProb (Matrix.unitaryGroup (Fin d) ℂ)) =
      ∑ τ : Equiv.Perm (Fin d),
        (((∏ i : Fin d,
          ((if i.castSucc = π (τ i).castSucc then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (τ i).castSucc)))) *
          ((x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (Fin.last d))))) *
          weingartenFun (d : ℂ) τ) := by
    intro x
    let cLast : ℂ :=
      (x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) *
        starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (Fin.last d)))
    have hexpV : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
        F (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V) =
          ∑ pq : (Fin d → Fin d) × (Fin d → Fin d),
            (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                r.castSucc (pq.1 r).castSucc) *
              (∏ r : Fin d, starRingEnd ℂ
                (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                  (π r.castSucc) (pq.2 r).castSucc)) * cLast) *
            ((∏ r : Fin d, V.1 (pq.1 r) r) *
              (∏ r : Fin d, starRingEnd ℂ (V.1 (pq.2 r) r)))) := by
      intro V
      dsimp only [F, cLast]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp_rw [hentry_lt x V, hentry_last x V, map_sum, map_mul]
      have hrearr : ∀ a b c e : ℂ, (a * b) * (c * e) = (a * c) * (b * e) := fun _ _ _ _ ↦ by ring
      rw [hrearr, Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Finset.sum_product',
        Finset.sum_mul]
      simp only [Finset.univ_product_univ]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    simp_rw [hexpV]
    have hintV : ∀ pq ∈ (Finset.univ : Finset ((Fin d → Fin d) × (Fin d → Fin d))),
        Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
          (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              r.castSucc (pq.1 r).castSucc) *
            (∏ r : Fin d, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (π r.castSucc) (pq.2 r).castSucc)) * cLast) *
          ((∏ r : Fin d, V.1 (pq.1 r) r) *
            (∏ r : Fin d, starRingEnd ℂ (V.1 (pq.2 r) r)))))
          (haarProb (Matrix.unitaryGroup (Fin d) ℂ)) := by
      intro pq _
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine continuous_const.mul ((continuous_prod_finset _ fun r _ ↦ ?_).mul
        (continuous_prod_finset _ fun r _ ↦ Complex.continuous_conj.comp ?_))
      · exact (continuous_apply r).comp ((continuous_apply (pq.1 r)).comp continuous_subtype_val)
      · exact (continuous_apply r).comp ((continuous_apply (pq.2 r)).comp continuous_subtype_val)
    rw [integral_sum_finset _ hintV]
    have hwgV : ∀ pq : (Fin d → Fin d) × (Fin d → Fin d),
        (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              r.castSucc (pq.1 r).castSucc) *
            (∏ r : Fin d, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (π r.castSucc) (pq.2 r).castSucc)) * cLast) *
          ((∏ r : Fin d, V.1 (pq.1 r) r) *
            (∏ r : Fin d, starRingEnd ℂ (V.1 (pq.2 r) r))))
          ∂haarProb (Matrix.unitaryGroup (Fin d) ℂ)) =
        (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
            r.castSucc (pq.1 r).castSucc) *
          (∏ r : Fin d, starRingEnd ℂ
            (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              (π r.castSucc) (pq.2 r).castSucc)) * cLast) *
          ∑ σ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
            (∏ r : Fin d, if pq.1 (σ r) = pq.2 r then (1 : ℂ) else 0) *
              (∏ r : Fin d, if (id : Fin d → Fin d) (ρ r) = id r then (1 : ℂ) else 0) *
              weingartenFun (d : ℂ) (σ * ρ⁻¹)) := fun pq ↦ by
      rw [integral_const_mul]
      congr 1
      exact unitaryWeingarten_formula d d pq.1 id pq.2 id
    rw [Finset.sum_congr rfl fun pq _ ↦ hwgV pq]
    have hrho_collapse : ∀ (p q : Fin d → Fin d) (σ : Equiv.Perm (Fin d)),
        (∑ ρ : Equiv.Perm (Fin d),
          (∏ r : Fin d, if p (σ r) = q r then (1 : ℂ) else 0) *
            (∏ r : Fin d, if (id : Fin d → Fin d) (ρ r) = id r then (1 : ℂ) else 0) *
            weingartenFun (d : ℂ) (σ * ρ⁻¹)) =
        (∏ r : Fin d, if p (σ r) = q r then (1 : ℂ) else 0) * weingartenFun (d : ℂ) σ := by
      intro p q σ
      rw [Finset.sum_eq_single 1]
      · simp
      · intro ρ _ hρ
        have hex : ∃ r : Fin d, ρ r ≠ r := not_forall.mp fun hall ↦ hρ (Equiv.ext hall)
        obtain ⟨r₀, hr₀⟩ := hex
        have hzero : (∏ r : Fin d,
            if (id : Fin d → Fin d) (ρ r) = id r then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
        rw [hzero, mul_zero, zero_mul]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    have hcollapse_sum : ∀ pq : (Fin d → Fin d) × (Fin d → Fin d),
        (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
            r.castSucc (pq.1 r).castSucc) *
          (∏ r : Fin d, starRingEnd ℂ
            (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              (π r.castSucc) (pq.2 r).castSucc)) * cLast) *
          ∑ σ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
            (∏ r : Fin d, if pq.1 (σ r) = pq.2 r then (1 : ℂ) else 0) *
              (∏ r : Fin d, if (id : Fin d → Fin d) (ρ r) = id r then (1 : ℂ) else 0) *
              weingartenFun (d : ℂ) (σ * ρ⁻¹)) =
        ∑ σ : Equiv.Perm (Fin d),
          (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              r.castSucc (pq.1 r).castSucc) *
            (∏ r : Fin d, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (π r.castSucc) (pq.2 r).castSucc)) * cLast) *
            ((∏ r : Fin d, if pq.1 (σ r) = pq.2 r then (1 : ℂ) else 0) *
              weingartenFun (d : ℂ) σ)) := fun pq ↦ by
      simp_rw [hrho_collapse, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun pq _ ↦ hcollapse_sum pq]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d)))]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have hq_collapse : ∀ p : Fin d → Fin d,
        (∑ q : Fin d → Fin d,
          (((∏ r : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              r.castSucc (p r).castSucc) *
            (∏ r : Fin d, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (π r.castSucc) (q r).castSucc)) * cLast) *
          ((∏ r : Fin d, if p (τ⁻¹ r) = q r then (1 : ℂ) else 0) *
            weingartenFun (d : ℂ) τ⁻¹))) =
        (((∏ r : Fin d,
          Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) r.castSucc (p r).castSucc *
            starRingEnd ℂ (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              (π (τ r).castSucc) (p r).castSucc)) * cLast) *
          weingartenFun (d : ℂ) τ) := by
      intro p
      rw [Finset.sum_eq_single (fun r ↦ p (τ⁻¹ r))]
      · have hreindex :
            (∏ r : Fin d, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (π r.castSucc) (p (τ⁻¹ r)).castSucc)) =
            ∏ s : Fin d, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (π (τ s).castSucc) (p s).castSucc) := by
          refine Fintype.prod_equiv τ⁻¹ _ _ fun r ↦ ?_
          simp
        simp only [↓reduceIte, Finset.prod_const_one, one_mul, weingartenFun_inv]
        rw [hreindex, ← Finset.prod_mul_distrib]
      · intro q _ hq
        have hex : ∃ r : Fin d, p (τ⁻¹ r) ≠ q r :=
          not_forall.mp fun hall ↦ hq (funext hall).symm
        obtain ⟨r₀, hr₀⟩ := hex
        have hzero : (∏ r : Fin d, if p (τ⁻¹ r) = q r then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
        rw [hzero, zero_mul, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine (Finset.sum_congr rfl fun p _ ↦ hq_collapse p).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    refine (Fintype.prod_sum fun (r : Fin d) (p : Fin d) ↦
      Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) r.castSucc p.castSucc *
        starRingEnd ℂ (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
          (π (τ r).castSucc) p.castSucc)).symm.trans ?_
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact reflection_row_inner_castSucc' x r.castSucc (π (τ r).castSucc)
  simp_rw [hinner]
  have hintX : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        (((∏ i : Fin d,
          ((if i.castSucc = π (τ i).castSucc then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) i.castSucc *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (τ i).castSucc)))) *
          ((x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (π (Fin.last d))))) *
          weingartenFun (d : ℂ) τ))
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1)))) := by
    intro τ _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hcoord : ∀ j : Fin (d + 1),
        Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
          (x : EuclideanSpace ℂ (Fin (d + 1))) j := fun j ↦
      (PiLp.continuous_apply 2 (fun _ ↦ ℂ) j).comp continuous_subtype_val
    refine ((continuous_prod_finset _ fun i _ ↦ continuous_const.sub
      ((hcoord i.castSucc).mul (Complex.continuous_conj.comp (hcoord (π (τ i).castSucc))))).mul
      ((hcoord (Fin.last d)).mul
        (Complex.continuous_conj.comp (hcoord (π (Fin.last d)))))).mul continuous_const
  rw [integral_sum_finset _ hintX]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_mul_const]
  congr 1
  have hmom := equalDegreeKernel_eq_sphere_moment hn π τ
  have hlast : lastIndex hn = Fin.last d := lastIndex_succ d
  rw [hlast] at hmom
  exact hmom.symm

/-- Worked $n = 2$ evaluation via Theorem 3.10 (`sigma26-077.tex:1291-1295`):
$\mathrm{Wg}_{2,2}(e_2) = a_2(e_2, e_1) \mathrm{Wg}_{1,1}(e_1) = 1/3$, correcting Eq. (3.5). -/
theorem weingarten_two_two_one_via_equalDegree :
    weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) =
      equalDegreeKernel 2 (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 1)) *
        weingartenFun (1 : ℂ) (1 : Equiv.Perm (Fin 1)) ∧
    equalDegreeKernel 2 (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 1)) = 1 / 3 ∧
    weingartenFun (1 : ℂ) (1 : Equiv.Perm (Fin 1)) = 1 ∧
    weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) = 1 / 3 := by
  have hrec : weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) =
      ∑ τ : Equiv.Perm (Fin 1),
        equalDegreeKernel 2 (1 : Equiv.Perm (Fin 2)) τ * weingartenFun (1 : ℂ) τ := by
    simpa using weingarten_dim_eq_degree (by decide : 1 ≤ 2) (1 : Equiv.Perm (Fin 2))
  rw [Fintype.sum_unique] at hrec
  have huniq : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  rw [huniq] at hrec
  have ha2 : equalDegreeKernel 2 (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 1)) = 1 / 3 := by
    have hfix : pairFixedCount (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 1)) = 1 := by
      rw [pairFixedCount_def]; decide
    rw [equalDegreeKernel_def, hfix, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [risingFactorial_zero, risingFactorial_succ]
    norm_num
  have hwg1 : weingartenFun (1 : ℂ) (1 : Equiv.Perm (Fin 1)) = 1 := by
    simp
  refine ⟨hrec, ha2, hwg1, ?_⟩
  rw [hrec, ha2, hwg1, mul_one]

/-- Worked $n = 3$ evaluation via Theorem 3.10 (`sigma26-077.tex:1296-1305`):
$\mathrm{Wg}_{3,3}(e_3) = a_3(e_3, e_2) \mathrm{Wg}_{2,2}(e_2) +
a_3(e_3, (1\,2)) \mathrm{Wg}_{2,2}((1\,2)) = \frac{11}{60} \cdot \frac{1}{3} +
\frac{1}{60} \cdot (-\frac{1}{6}) = \frac{7}{120}$. -/
theorem weingarten_three_three_one_via_equalDegree :
    weingartenFun (3 : ℂ) (1 : Equiv.Perm (Fin 3)) =
      equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 2)) *
          weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) +
        equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) *
          weingartenFun (2 : ℂ) (Equiv.swap (0 : Fin 2) 1) ∧
    equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 2)) = 11 / 60 ∧
    equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 1 / 60 ∧
    weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) = 1 / 3 ∧
    weingartenFun (2 : ℂ) (Equiv.swap (0 : Fin 2) 1) = -1 / 6 ∧
    weingartenFun (3 : ℂ) (1 : Equiv.Perm (Fin 3)) = 7 / 120 := by
  have hrec : weingartenFun (3 : ℂ) (1 : Equiv.Perm (Fin 3)) =
      ∑ τ : Equiv.Perm (Fin 2),
        equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) τ * weingartenFun (2 : ℂ) τ := by
    simpa using weingarten_dim_eq_degree (by decide : 1 ≤ 3) (1 : Equiv.Perm (Fin 3))
  rw [sum_perm_fin_two] at hrec
  have ha3_id :
      equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 2)) = 11 / 60 := by
    have hfix : pairFixedCount (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 2)) = 2 := by
      rw [pairFixedCount_def]; decide
    rw [equalDegreeKernel_def, hfix, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [risingFactorial_zero, risingFactorial_succ]
    norm_num
  have ha3_swap :
      equalDegreeKernel 3 (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 1 / 60 := by
    have hfix : pairFixedCount (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 0 := by
      rw [pairFixedCount_def]; decide
    rw [equalDegreeKernel_def, hfix, Finset.sum_range_one]
    simp only [risingFactorial_zero, risingFactorial_succ]
    norm_num
  have hwg2_id : weingartenFun (2 : ℂ) (1 : Equiv.Perm (Fin 2)) = 1 / 3 := by
    rw [weingartenFun_two_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hwg2_swap : weingartenFun (2 : ℂ) (Equiv.swap (0 : Fin 2) 1) = -1 / 6 := by
    rw [weingartenFun_two_swap (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hrec, ha3_id, ha3_swap, hwg2_id, hwg2_swap, ?_⟩
  rw [hrec, ha3_id, ha3_swap, hwg2_id, hwg2_swap]
  norm_num

/-! ### 4. Proposition 3.11: Sequential Expansion -/

/-- State sequence $(\pi, \sigma_{n-1}, \sigma_{n-2}, \dots, \sigma_k)$ of length $n - k + 1$ in
$\mathfrak{S}_k$ associated to $\pi \in \mathfrak{S}_k$ and
$\sigma : \mathrm{Fin}\,(n - k) \to \mathfrak{S}_k$ (`sigma26-077.tex:1357-1364`). -/
@[nolint defsWithUnderscore]
def ascensionChainPerm {k n : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Fin (n - k) → Equiv.Perm (Fin k)) (r : Fin (n - k + 1)) : Equiv.Perm (Fin k) :=
  if hr : r.1 = 0 then π else σ ⟨r.1 - 1, by omega⟩

theorem ascensionChainPerm_def {k n : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Fin (n - k) → Equiv.Perm (Fin k)) (r : Fin (n - k + 1)) :
    ascensionChainPerm π σ r = if hr : r.1 = 0 then π else σ ⟨r.1 - 1, by omega⟩ := by
  rfl

@[simp]
theorem ascensionChainPerm_zero {k n : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Fin (n - k) → Equiv.Perm (Fin k)) :
    ascensionChainPerm π σ 0 = π := by
  rfl

@[simp]
theorem ascensionChainPerm_succ {k n : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Fin (n - k) → Equiv.Perm (Fin k)) (r : Fin (n - k)) :
    ascensionChainPerm π σ r.succ = σ r := by
  simp [ascensionChainPerm_def]

/-- Level-$l$ permutation in the downward equal-degree sequence
$(\sigma_k, \tau_{k-1}, \dots, \tau_2, e_1)$ (`sigma26-077.tex:1365-1370`), returning $\sigma_k$
at $l = k$, $\tau_l \in \mathfrak{S}_l$ for $2 \le l < k$, and $e_1 = 1$ at $l = 1$. -/
@[nolint defsWithUnderscore]
def equalDegreeChainPerm {k : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : (m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2))) (l : ℕ) : Equiv.Perm (Fin l) :=
  if hlk : l = k then
    Equiv.permCongr (finCongr hlk.symm) σ
  else if hl : 2 ≤ l ∧ l < k then
    Equiv.permCongr (finCongr (by omega : (l - 2) + 2 = l)) (τ ⟨l - 2, by omega⟩)
  else
    1

theorem equalDegreeChainPerm_def {k : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : (m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2))) (l : ℕ) :
    equalDegreeChainPerm σ τ l =
      if hlk : l = k then
        Equiv.permCongr (finCongr hlk.symm) σ
      else if hl : 2 ≤ l ∧ l < k then
        Equiv.permCongr (finCongr (by omega : (l - 2) + 2 = l)) (τ ⟨l - 2, by omega⟩)
      else
        1 := by
  rfl

@[simp]
theorem equalDegreeChainPerm_self {k : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : (m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2))) :
    equalDegreeChainPerm σ τ k = σ := by
  ext i
  simp [equalDegreeChainPerm_def]

@[simp]
theorem equalDegreeChainPerm_one {k : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : (m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2))) :
    equalDegreeChainPerm σ τ 1 = 1 :=
  Subsingleton.elim _ _

theorem equalDegreeChainPerm_mid {k : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : (m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2))) (m : Fin (k - 2)) :
    equalDegreeChainPerm σ τ (m.1 + 2) = τ m := by
  have hne : m.1 + 2 ≠ k := by omega
  have hlt : 2 ≤ m.1 + 2 ∧ m.1 + 2 < k := ⟨by omega, by omega⟩
  rw [equalDegreeChainPerm_def, dite_eq_right hne, dite_eq_left hlt]
  ext i
  simp
  congr 1

/-- Iterated upward ascension expansion (`sigma26-077.tex:1356-1364`): for
$1 \le k \le n$ and $\pi \in \mathfrak{S}_k$, iterating Theorem 3.3 $(n - k)$ times expresses
$\mathrm{Wg}_{k,n}(\pi)$ as a sum over $(\sigma_{n-1}, \dots, \sigma_k) \in \mathfrak{S}_k^{n-k}$
ending in $\mathrm{Wg}_{k,k}(\sigma_k)$. -/
theorem weingarten_iterated_ascension {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) π =
      ∑ σ : Fin (n - k) → Equiv.Perm (Fin k),
        (∏ r : Fin (n - k),
          ascensionFun k (n - r.1)
            (ascensionChainPerm π σ r.castSucc * (ascensionChainPerm π σ r.succ)⁻¹)) *
          weingartenFun (k : ℂ) (ascensionChainPerm π σ (Fin.last (n - k))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction m generalizing π with
  | zero =>
    have : IsEmpty (Fin (k + 0 - k)) := ⟨fun r ↦ absurd r.2 (by omega)⟩
    rw [Fintype.sum_unique]
    simp [ascensionChainPerm_def]
  | succ m ih =>
    have hstep :=
      weingartenFun_eq_permConv_ascensionFun_apply hk (by omega : k + 1 ≤ k + (m + 1)) π
    have hsub_pred : k + (m + 1) - 1 = k + m := by omega
    rw [hstep, hsub_pred, permConv_def]
    let ePerm : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
      { toFun := fun σ₀ ↦ π * σ₀⁻¹
        invFun := fun ρ ↦ ρ⁻¹ * π
        left_inv := fun σ₀ ↦ by simp [mul_assoc]
        right_inv := fun ρ ↦ by simp }
    rw [← Equiv.sum_comp ePerm]
    have hreidx : ∀ σ₀ : Equiv.Perm (Fin k), (ePerm σ₀)⁻¹ * π = σ₀ := fun σ₀ ↦ by
      simp [ePerm, mul_assoc]
    simp_rw [hreidx, ih]
    have hlen : k + (m + 1) - k = (k + m - k) + 1 := by omega
    let eSeq : (Equiv.Perm (Fin k) × (Fin (k + m - k) → Equiv.Perm (Fin k))) ≃
        (Fin (k + (m + 1) - k) → Equiv.Perm (Fin k)) :=
      (Fin.consEquiv (fun _ ↦ Equiv.Perm (Fin k))).trans
        (Equiv.piCongrLeft' (fun _ ↦ Equiv.Perm (Fin k)) (finCongr hlen.symm))
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eSeq]
    refine Finset.sum_congr rfl fun ⟨σ₀, σtail⟩ _ ↦ ?_
    dsimp only
    have heSeq0 : ∀ i : Fin ((k + m - k) + 1),
        eSeq (σ₀, σtail) (finCongr hlen.symm i) =
          @Fin.cons _ (fun _ ↦ Equiv.Perm (Fin k)) σ₀ σtail i := fun i ↦ by
      simp [eSeq]
    have hprod_split :
        (∏ r : Fin (k + (m + 1) - k),
          ascensionFun k (k + (m + 1) - r.1)
            (ascensionChainPerm π (eSeq (σ₀, σtail)) r.castSucc *
              (ascensionChainPerm π (eSeq (σ₀, σtail)) r.succ)⁻¹)) =
        ascensionFun k (k + (m + 1)) (ePerm σ₀) *
          ∏ r : Fin (k + m - k),
            ascensionFun k (k + m - r.1)
              (ascensionChainPerm σ₀ σtail r.castSucc *
                (ascensionChainPerm σ₀ σtail r.succ)⁻¹) := by
      rw [← Equiv.prod_comp (finCongr hlen.symm), Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hdim : k + (m + 1) - (finCongr hlen.symm r.succ).1 = k + m - r.1 := by
        simp only [finCongr_apply, Fin.val_cast, Fin.val_succ]
        omega
      have hleft : ascensionChainPerm π (eSeq (σ₀, σtail))
          (finCongr hlen.symm r.succ).castSucc =
          ascensionChainPerm σ₀ σtail r.castSucc := by
        have hc : (finCongr hlen.symm r.succ).castSucc =
            (finCongr hlen.symm r.castSucc).succ := by ext; simp
        rw [hc, ascensionChainPerm_succ, heSeq0 r.castSucc, ascensionChainPerm_def]
        simp only [Fin.val_castSucc]
        by_cases hr0 : r.1 = 0
        · have hr_zero : r.castSucc = 0 := by ext; exact hr0
          rw [dite_eq_left hr0, hr_zero, Fin.cons_zero]
        · have hr_succ : r.castSucc = (⟨r.1 - 1, by omega⟩ : Fin (k + m - k)).succ := by
            ext; simp; omega
          rw [dite_eq_right hr0]
          conv_lhs => rw [hr_succ, Fin.cons_succ]
      have hright : ascensionChainPerm π (eSeq (σ₀, σtail))
          (finCongr hlen.symm r.succ).succ =
          ascensionChainPerm σ₀ σtail r.succ := by
        rw [ascensionChainPerm_succ, ascensionChainPerm_succ]
        simpa using heSeq0 r.succ
      rw [hdim, hleft, hright]
    have hlast_eq :
        ascensionChainPerm π (eSeq (σ₀, σtail)) (Fin.last (k + (m + 1) - k)) =
          ascensionChainPerm σ₀ σtail (Fin.last (k + m - k)) := by
      by_cases hm0 : m = 0
      · subst hm0
        simp only [ascensionChainPerm_def, Fin.val_last, Nat.add_sub_cancel_left,
          Nat.succ_ne_zero, Nat.sub_self, ↓reduceDIte]
        have h0 : (⟨0, by omega⟩ : Fin (k + (0 + 1) - k)) = finCongr hlen.symm 0 := rfl
        rw [h0, heSeq0 0]
        rfl
      · have hpos1 : k + (m + 1) - k ≠ 0 := by omega
        have hpos2 : k + m - k ≠ 0 := by omega
        simp only [ascensionChainPerm_def, Fin.val_last, hpos1, hpos2, ↓reduceDIte]
        have hidx : (⟨k + (m + 1) - k - 1, by omega⟩ : Fin (k + (m + 1) - k)) =
            finCongr hlen.symm (⟨k + m - k - 1, by omega⟩ : Fin (k + m - k)).succ := by
          ext; simp; omega
        rw [hidx, heSeq0, Fin.cons_succ]
    rw [hprod_split, hlast_eq, mul_assoc]

/-- Iterated equal-degree kernel expansion (`sigma26-077.tex:1365-1370`): for
$1 \le k$ and $\sigma \in \mathfrak{S}_k$, iterating Theorem 3.10 down to $\mathfrak{S}_1$
expresses $\mathrm{Wg}_{k,k}(\sigma)$ as a sum over
$(\tau_{k-1}, \dots, \tau_2) \in \mathfrak{S}_{k-1} \times \cdots \times \mathfrak{S}_2$ of
$a_k(\sigma, \tau_{k-1}) \cdots a_2(\tau_2, e_1)$. -/
theorem weingarten_iterated_equalDegree {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    weingartenFun (k : ℂ) σ =
      ∑ τ : (m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2)),
        ∏ j : Fin (k - 1),
          equalDegreeKernel (k - j.1)
            (equalDegreeChainPerm σ τ (k - j.1))
            (equalDegreeChainPerm σ τ (k - j.1 - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction d with
  | zero =>
    have : IsEmpty (Fin (0 + 1 - 2)) := ⟨fun r ↦ absurd r.2 (by omega)⟩
    rw [Fintype.sum_unique]
    simp
  | succ d ih =>
    cases d with
    | zero =>
      have : IsEmpty (Fin (0 + 1 + 1 - 2)) := ⟨fun r ↦ absurd r.2 (by omega)⟩
      have hrec : weingartenFun (2 : ℂ) σ =
          ∑ τ : Equiv.Perm (Fin 1),
            equalDegreeKernel 2 σ τ * weingartenFun (1 : ℂ) τ := by
        simpa using weingarten_dim_eq_degree (by decide : 1 ≤ 2) σ
      rw [Fintype.sum_unique] at hrec ⊢
      have huniq : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
      change weingartenFun (2 : ℂ) σ = _
      rw [hrec, huniq]
      simp
    | succ d =>
      let k₀ := d + 1 + 1
      have hrec : weingartenFun (((k₀ + 1 : ℕ) : ℂ)) σ =
          ∑ τ : Equiv.Perm (Fin k₀),
            equalDegreeKernel (k₀ + 1) σ τ * weingartenFun (k₀ : ℂ) τ := by
        simpa [k₀] using weingarten_dim_eq_degree (by omega : 1 ≤ d + 1 + 1 + 1) σ
      rw [hrec]
      have hih : ∀ τ : Equiv.Perm (Fin k₀),
          weingartenFun (k₀ : ℂ) τ =
            ∑ τ₁ : (m : Fin d) → Equiv.Perm (Fin (m.1 + 2)),
              ∏ j : Fin (d + 1),
                equalDegreeKernel (k₀ - j.1)
                  (equalDegreeChainPerm τ τ₁ (k₀ - j.1))
                  (equalDegreeChainPerm τ τ₁ (k₀ - j.1 - 1)) := ih
      simp_rw [hih]
      let α : Fin (d + 1) → Type := fun m ↦ Equiv.Perm (Fin (m.1 + 2))
      let eTau : (Equiv.Perm (Fin k₀) × ((m : Fin d) → Equiv.Perm (Fin (m.1 + 2)))) ≃
          ((m : Fin (d + 1)) → Equiv.Perm (Fin (m.1 + 2))) :=
        Fin.snocEquiv α
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      change _ = ∑ τ : (m : Fin (d + 1)) → Equiv.Perm (Fin (m.1 + 2)),
        ∏ j : Fin (d + 2),
          equalDegreeKernel (k₀ + 1 - j.1)
            (equalDegreeChainPerm σ τ (k₀ + 1 - j.1))
            (equalDegreeChainPerm σ τ (k₀ + 1 - j.1 - 1))
      rw [← Equiv.sum_comp eTau]
      refine Finset.sum_congr rfl fun ⟨τtop, τinit⟩ _ ↦ ?_
      dsimp only
      have heTau_last : eTau (τtop, τinit) (Fin.last d) = τtop := by
        simp [eTau]
      have heTau_cast : ∀ m : Fin d, eTau (τtop, τinit) m.castSucc = τinit m := fun m ↦ by
        simp [eTau]
      have hchain_le : ∀ l : ℕ, l ≤ k₀ →
          equalDegreeChainPerm σ (eTau (τtop, τinit)) l =
            equalDegreeChainPerm τtop τinit l := by
        intro l hl
        by_cases hlk : l = k₀
        · subst hlk
          rw [equalDegreeChainPerm_self]
          have hmid := equalDegreeChainPerm_mid σ (eTau (τtop, τinit)) (Fin.last d)
          simpa [heTau_last] using hmid
        · by_cases hl2 : 2 ≤ l
          · have hlt_k₀ : l < k₀ := Nat.lt_of_le_of_ne hl hlk
            let m : Fin d := ⟨l - 2, by omega⟩
            have hml : m.1 + 2 = l := by simp [m]; omega
            rw [← hml]
            have h1 := equalDegreeChainPerm_mid σ (eTau (τtop, τinit)) m.castSucc
            have h2 := equalDegreeChainPerm_mid τtop τinit m
            dsimp only [Fin.val_castSucc] at h1
            rw [h1, heTau_cast m, ← h2]
          · have hne1 : l ≠ k₀ + 1 := by omega
            have hnot1 : ¬ (2 ≤ l ∧ l < k₀ + 1) := fun h ↦ hl2 h.1
            have hnot2 : ¬ (2 ≤ l ∧ l < k₀) := fun h ↦ hl2 h.1
            rw [equalDegreeChainPerm_def, dite_eq_right hne1, dite_eq_right hnot1,
              equalDegreeChainPerm_def, dite_eq_right hlk, dite_eq_right hnot2]
      conv_rhs => rw [Fin.prod_univ_succ]
      congr 1
      · simp only [Fin.val_zero, Nat.sub_zero]
        have htop1 : equalDegreeChainPerm σ (eTau (τtop, τinit)) (k₀ + 1) = σ :=
          equalDegreeChainPerm_self σ (eTau (τtop, τinit))
        have htop2 : equalDegreeChainPerm σ (eTau (τtop, τinit)) (k₀ + 1 - 1) = τtop :=
          (hchain_le k₀ le_rfl).trans (equalDegreeChainPerm_self τtop τinit)
        rw [htop1, htop2]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hdim : k₀ + 1 - j.succ.1 = k₀ - j.1 := by simp
        rw [hdim, hchain_le (k₀ - j.1) (Nat.sub_le _ _),
          hchain_le (k₀ - j.1 - 1) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))]

/-- **Proposition 3.11** (`sigma26-077.tex:1373-1386`): for positive integers $1 \le k \le n$ and
any $\pi \in \mathfrak{S}_k$, $\mathrm{Wg}_{k,n}(\pi)$
equals the sequential sum over all tuples
$(\sigma_{n-1}, \dots, \sigma_k, \tau_{k-1}, \dots, \tau_2) \in \mathfrak{S}_k^{n-k} \times
\mathfrak{S}_{k-1} \times \cdots \times \mathfrak{S}_2$ of
$\mathrm{as}_{k,n}(\pi \sigma_{n-1}^{-1}) \cdots \mathrm{as}_{k,k+1}(\sigma_{k+1} \sigma_k^{-1})
a_k(\sigma_k, \tau_{k-1}) \cdots a_2(\tau_2, e_1)$. -/
theorem weingarten_sequential_expansion {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) π =
      ∑ seq : (Fin (n - k) → Equiv.Perm (Fin k)) ×
          ((m : Fin (k - 2)) → Equiv.Perm (Fin (m.1 + 2))),
        (∏ r : Fin (n - k),
          ascensionFun k (n - r.1)
            (ascensionChainPerm π seq.1 r.castSucc *
              (ascensionChainPerm π seq.1 r.succ)⁻¹)) *
        (∏ j : Fin (k - 1),
          equalDegreeKernel (k - j.1)
            (equalDegreeChainPerm (ascensionChainPerm π seq.1 (Fin.last (n - k))) seq.2 (k - j.1))
            (equalDegreeChainPerm (ascensionChainPerm π seq.1 (Fin.last (n - k))) seq.2
              (k - j.1 - 1))) := by
  rw [weingarten_iterated_ascension hk hkn π]
  simp_rw [weingarten_iterated_equalDegree hk, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']

/-! ### 5. Example 3.12 and Concrete Intended-Domain Joint Non-Vacuity Summary -/

/-- **Example 3.12, Proposition 3.11 specialization** (`sigma26-077.tex:1391-1397`): for $k = 3$
and $n = 4$, $\mathrm{Wg}_{3,4}(\pi) = \sum_{\sigma_3 \in \mathfrak{S}_3} \sum_{\tau_2 \in
\mathfrak{S}_2} \mathrm{as}_{3,4}(\pi \sigma_3^{-1}) a_3(\sigma_3, \tau_2) a_2(\tau_2, e_1)$,
a sum of $12$ terms. -/
theorem weingartenFun_three_four_eq_sum (π : Equiv.Perm (Fin 3)) :
    Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) = 12 ∧
    weingartenFun (4 : ℂ) π =
      ∑ σ₃ : Equiv.Perm (Fin 3), ∑ τ₂ : Equiv.Perm (Fin 2),
        ascensionFun 3 4 (π * σ₃⁻¹) *
          equalDegreeKernel 3 σ₃ τ₂ *
          equalDegreeKernel 2 τ₂ (1 : Equiv.Perm (Fin 1)) := by
  refine ⟨by decide, ?_⟩
  have hconv := weingartenFun_eq_permConv_ascensionFun_apply (by decide : 1 ≤ 3)
    (by decide : 3 + 1 ≤ 4) π
  norm_num at hconv
  rw [hconv, permConv_def]
  rw [Fintype.sum_equiv
    ⟨fun ρ ↦ ρ⁻¹ * π, fun σ₃ ↦ π * σ₃⁻¹, fun ρ ↦ by simp, fun σ₃ ↦ by simp⟩ _
    (fun σ₃ ↦ ascensionFun 3 4 (π * σ₃⁻¹) * weingartenFun (3 : ℂ) σ₃)
    fun ρ ↦ by simp]
  refine Finset.sum_congr rfl fun σ₃ _ ↦ ?_
  have hwg3 := weingarten_dim_eq_degree (by decide : 1 ≤ 3) σ₃
  norm_num at hwg3
  rw [hwg3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  have hwg2 : weingartenFun (2 : ℂ) τ₂ =
      ∑ τ₁ : Equiv.Perm (Fin 1), equalDegreeKernel 2 τ₂ τ₁ * weingartenFun (1 : ℂ) τ₁ := by
    simpa using weingarten_dim_eq_degree (by decide : 1 ≤ 2) τ₂
  rw [hwg2, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1,
    weingarten_two_two_one_via_equalDegree.2.2.1, mul_one, mul_assoc]

private lemma weingartenFun_three_four_expand (π : Equiv.Perm (Fin 3)) :
    let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    weingartenFun (4 : ℂ) π =
      ascensionFun 3 4 (π * (1 : Equiv.Perm (Fin 3))⁻¹) * (7 / 120) +
      ascensionFun 3 4 (π * (Equiv.swap (0 : Fin 3) 1)⁻¹) * (-1 / 40) +
      ascensionFun 3 4 (π * (Equiv.swap (0 : Fin 3) 2)⁻¹) * (-1 / 40) +
      ascensionFun 3 4 (π * (Equiv.swap (1 : Fin 3) 2)⁻¹) * (-1 / 40) +
      ascensionFun 3 4 (π * c₁⁻¹) * (1 / 60) +
      ascensionFun 3 4 (π * c₂⁻¹) * (1 / 60) := by
  intro c₁ c₂
  have hstep : weingartenFun (4 : ℂ) π =
      ∑ σ : Equiv.Perm (Fin 3), ascensionFun 3 4 (π * σ⁻¹) * weingartenFun (3 : ℂ) σ := by
    have hconv := weingartenFun_eq_permConv_ascensionFun_apply (by decide : 1 ≤ 3)
      (by decide : 3 + 1 ≤ 4) π
    norm_num at hconv
    rw [hconv, permConv_def]
    exact Fintype.sum_equiv
      ⟨fun ρ ↦ ρ⁻¹ * π, fun σ ↦ π * σ⁻¹, fun ρ ↦ by simp, fun σ ↦ by simp⟩ _ _
      fun ρ ↦ by simp
  have huniv3 : ({1, Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2, c₁, c₂} :
      Finset (Equiv.Perm (Fin 3))) = Finset.univ := by decide
  have hwg3 : ∀ σ : Equiv.Perm (Fin 3),
      weingartenFun (3 : ℂ) σ =
        equalDegreeKernel 3 σ 1 * (1 / 3) +
          equalDegreeKernel 3 σ (Equiv.swap 0 1) * (-1 / 6) := fun σ ↦ by
    have hrec : weingartenFun (3 : ℂ) σ =
        ∑ τ : Equiv.Perm (Fin 2), equalDegreeKernel 3 σ τ * weingartenFun (2 : ℂ) τ := by
      simpa using weingarten_dim_eq_degree (by decide : 1 ≤ 3) σ
    rw [hrec, sum_perm_fin_two, weingarten_three_three_one_via_equalDegree.2.2.2.1,
      weingarten_three_three_one_via_equalDegree.2.2.2.2.1]
  have hwg3_s01 : weingartenFun (3 : ℂ) (Equiv.swap (0 : Fin 3) 1) = -1 / 40 := by
    rw [hwg3, equalDegreeKernel_def, equalDegreeKernel_def,
      show pairFixedCount (Equiv.swap (0 : Fin 3) 1) (1 : Equiv.Perm (Fin 2)) = 0 by
        rw [pairFixedCount_def]; decide,
      show pairFixedCount (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 0 1) = 2 by
        rw [pairFixedCount_def]; decide]
    simp only [Finset.sum_range_succ, risingFactorial_zero, risingFactorial_succ]; norm_num
  have hwg3_c1 : weingartenFun (3 : ℂ) c₁ = 1 / 60 := by
    rw [hwg3, equalDegreeKernel_def, equalDegreeKernel_def,
      show pairFixedCount c₁ (1 : Equiv.Perm (Fin 2)) = 0 by rw [pairFixedCount_def]; decide,
      show pairFixedCount c₁ (Equiv.swap 0 1) = 1 by rw [pairFixedCount_def]; decide]
    simp only [Finset.sum_range_succ, risingFactorial_zero, risingFactorial_succ]; norm_num
  rw [hstep, ← huniv3]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, weingarten_three_three_one_via_equalDegree.2.2.2.2.2,
    ← show Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ =
      Equiv.swap 0 2 by decide,
    ← show Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ =
      Equiv.swap 1 2 by decide,
    weingartenFun_conj, weingartenFun_conj, hwg3_s01,
    ← show c₁⁻¹ = c₂ by decide, weingartenFun_inv, hwg3_c1]
  ring

/-- **Example 3.12** (`sigma26-077.tex:1391-1404`): for $k = 3$ and $n = 4$, evaluating the
$12$-term Proposition 3.11 sum yields $\mathrm{Wg}_{3,4}(e_3) = \frac{7}{360}$,
$\mathrm{Wg}_{3,4}((1\,2)) = -\frac{1}{180}$, and $\mathrm{Wg}_{3,4}((1\,2\,3)) = \frac{1}{360}$,
in agreement with the character expansion Eq. (3.2). -/
theorem weingarten_three_four_example_3_12 :
    let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    weingartenFun (4 : ℂ) (1 : Equiv.Perm (Fin 3)) = 7 / 360 ∧
    weingartenFun (4 : ℂ) (Equiv.swap (0 : Fin 3) 1) = -1 / 180 ∧
    weingartenFun (4 : ℂ) c₁ = 1 / 360 ∧
    (∀ π : Equiv.Perm (Fin 3),
      weingartenFun (4 : ℂ) π =
        (1 / ((3 : ℕ).factorial : ℂ)) * ∑ μ : _root_.Nat.Partition 3,
          ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) /
            partitionContentProd (4 : ℂ) μ) *
          (spechtChar μ π : ℂ)) := by
  intro c₁
  have has34_id : ∀ σ : Equiv.Perm (Fin 3), fixedCount σ = 3 →
      ascensionFun 3 4 σ = 47 / 120 := fun σ hf ↦ by
    rw [ascensionFun_def, hf]
    simp only [Finset.sum_range_succ, risingFactorial_zero, risingFactorial_succ]; norm_num
  have has34_tr : ∀ σ : Equiv.Perm (Fin 3), fixedCount σ = 1 →
      ascensionFun 3 4 σ = 1 / 24 := fun σ hf ↦ by
    rw [ascensionFun_def, hf]
    simp only [Finset.sum_range_succ, risingFactorial_zero, risingFactorial_succ]; norm_num
  have has34_cy : ∀ σ : Equiv.Perm (Fin 3), fixedCount σ = 0 →
      ascensionFun 3 4 σ = -1 / 120 := fun σ hf ↦ by
    rw [ascensionFun_of_fixedCount_eq_zero 4 hf]
    simp only [risingFactorial_zero, risingFactorial_succ]; norm_num
  have h1 : weingartenFun (4 : ℂ) (1 : Equiv.Perm (Fin 3)) = 7 / 360 := by
    rw [weingartenFun_three_four_expand 1,
      has34_id _ (by rw [fixedCount_def]; decide),
      has34_tr _ (by rw [fixedCount_def]; decide), has34_tr _ (by rw [fixedCount_def]; decide),
      has34_tr _ (by rw [fixedCount_def]; decide), has34_cy _ (by rw [fixedCount_def]; decide),
      has34_cy _ (by rw [fixedCount_def]; decide)]
    norm_num
  have hs01 : weingartenFun (4 : ℂ) (Equiv.swap (0 : Fin 3) 1) = -1 / 180 := by
    rw [weingartenFun_three_four_expand (Equiv.swap 0 1),
      has34_tr _ (by rw [fixedCount_def]; decide), has34_id _ (by rw [fixedCount_def]; decide),
      has34_cy _ (by rw [fixedCount_def]; decide), has34_cy _ (by rw [fixedCount_def]; decide),
      has34_tr _ (by rw [fixedCount_def]; decide), has34_tr _ (by rw [fixedCount_def]; decide)]
    norm_num
  have hc1 : weingartenFun (4 : ℂ) c₁ = 1 / 360 := by
    rw [weingartenFun_three_four_expand c₁,
      has34_cy _ (by rw [fixedCount_def]; decide), has34_tr _ (by rw [fixedCount_def]; decide),
      has34_tr _ (by rw [fixedCount_def]; decide), has34_tr _ (by rw [fixedCount_def]; decide),
      has34_id _ (by rw [fixedCount_def]; decide), has34_cy _ (by rw [fixedCount_def]; decide)]
    norm_num
  exact ⟨h1, hs01, hc1, fun π ↦ weingartenFun_char_expansion (by decide : 3 ≤ 4) π⟩

/-- Concrete intended-domain joint witness instantiating the unitary Haar moment formula,
equal-degree sphere moment, Proposition 3.11 sequential expansion, and low-dimension generalized
Weingarten non-uniqueness at non-trivial dimensions ($k = 3, n = 4$, non-identity permutation
$\pi = (0\,1) \in \mathfrak{S}_3$, complex sphere $S^7 \subset \mathbb{C}^4$, and unitary group
$\mathrm{U}(4)$). -/
theorem nonvacuity_weingarten_virtual_isometry_summary :
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let hk : 3 ≤ 4 := by decide
    π ≠ 1 ∧
    (∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
        (∏ r : Fin 3, U.1 (Fin.castLE hk r) (Fin.castLE hk r)) *
          (∏ r : Fin 3, starRingEnd ℂ (U.1 (Fin.castLE hk (π r)) (Fin.castLE hk r)))
        ∂haarProb (Matrix.unitaryGroup (Fin 4) ℂ)) = -1 / 180 ∧
    (∑ seq : (Fin (4 - 3) → Equiv.Perm (Fin 3)) ×
          ((m : Fin (3 - 2)) → Equiv.Perm (Fin (m.1 + 2))),
        (∏ r : Fin (4 - 3),
          ascensionFun 3 (4 - r.1)
            (ascensionChainPerm π seq.1 r.castSucc *
              (ascensionChainPerm π seq.1 r.succ)⁻¹)) *
        (∏ j : Fin (3 - 1),
          equalDegreeKernel (3 - j.1)
            (equalDegreeChainPerm (ascensionChainPerm π seq.1 (Fin.last (4 - 3))) seq.2 (3 - j.1))
            (equalDegreeChainPerm (ascensionChainPerm π seq.1 (Fin.last (4 - 3))) seq.2
              (3 - j.1 - 1)))) = -1 / 180 ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1,
        ((∏ i : Fin 3,
          ((if Fin.castLE (Nat.sub_le 4 1) i =
              (Equiv.swap (0 : Fin 4) 1) (Fin.castLE (Nat.sub_le 4 1) i)
              then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin 4)) (Fin.castLE (Nat.sub_le 4 1) i) *
              starRingEnd ℂ
                ((x : EuclideanSpace ℂ (Fin 4))
                  ((Equiv.swap (0 : Fin 4) 1) (Fin.castLE (Nat.sub_le 4 1) i))))) *
          ((x : EuclideanSpace ℂ (Fin 4)) (lastIndex (by decide : 1 ≤ 4)) *
            starRingEnd ℂ
              ((x : EuclideanSpace ℂ (Fin 4))
                ((Equiv.swap (0 : Fin 4) 1) (lastIndex (by decide : 1 ≤ 4))))))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 4))) = 1 / 140 ∧
    ∃ w₁ w₂ : Equiv.Perm (Fin 4) → ℂ,
      w₁ ≠ w₂ ∧
      (∀ σ τ : Equiv.Perm (Fin 4), w₁ (τ * σ * τ⁻¹) = w₁ σ) ∧
      (∀ σ τ : Equiv.Perm (Fin 4), w₂ (τ * σ * τ⁻¹) = w₂ σ) ∧
      permConv (permConv (gramFun (3 : ℂ)) w₁) (gramFun (3 : ℂ)) = gramFun (3 : ℂ) ∧
      permConv (permConv (gramFun (3 : ℂ)) w₂) (gramFun (3 : ℂ)) = gramFun (3 : ℂ) := by
  intro π hk
  refine ⟨by decide, ?_, ?_, ?_, generalized_weingarten_nonunique_of_gt (by decide : 3 < 4)⟩
  · rw [← weingarten_eq_haar_col_moment hk π]; exact weingarten_three_four_example_3_12.2.1
  · rw [← weingarten_sequential_expansion (by decide : 1 ≤ 3) hk π]
    exact weingarten_three_four_example_3_12.2.1
  · have hmom := equalDegreeKernel_eq_sphere_moment (by decide : 1 ≤ 4)
      (Equiv.swap (0 : Fin 4) 1) (1 : Equiv.Perm (Fin 3))
    simp only [Equiv.Perm.one_apply] at hmom
    refine hmom.symm.trans ?_
    rw [equalDegreeKernel_def, show pairFixedCount (Equiv.swap (0 : Fin 4) 1)
        (1 : Equiv.Perm (Fin 3)) = 1 by rw [pairFixedCount_def]; decide,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [risingFactorial_zero, risingFactorial_succ]; norm_num

end Papers.arxiv_2510_21186

end
