module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01604.UnitaryAST

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nondegenerate-Base Intersection Numbers of the AST from $U(3, q^2)$

This module determines the intersection numbers $p_{ijk}^\ell$ of the association scheme on
triples `unitaryRel T` arising from the $2$-transitive action of $U(3, q^2)$ on the projective
Hermitian quadratic cone $\mathbb{P}C$ when the base relation $R_\ell$ lies in the generic
nondegenerate stratum ($\ell \ge 5$, represented by
$([u], [v], [b_\ell u + v + c_\ell w]) \in R_\ell$ with $b_\ell + \sigma(b_\ell) \ne 0$ and
$b_\ell + \sigma(b_\ell) + c_\ell \sigma(c_\ell) = 0$) under standard Lean axioms:

1. **Hermitian pairings, triple ratios, and trace identities on $\Omega'$**:
   For $z_\ell = b_\ell u + v + c_\ell w$ and $\zeta = b u + v + c w$ with
   $\Delta = B(z_\ell, \zeta) = \sigma(b) + b_\ell + \sigma(c) c_\ell$, we evaluate
   $\kappa(u, \zeta, z_\ell) = \Delta$ and $\kappa(\zeta, v, z_\ell) = b_\ell / (\Delta b)$, and
   prove the characteristic-free trace identities
   $\Delta + \sigma(\Delta) = -(c - c_\ell)\sigma(c - c_\ell)$ and
   $M + \sigma(M) = -(b c_\ell - b_\ell c)\sigma(b c_\ell - b_\ell c)$ for
   $M = b \Delta \sigma(b_\ell)$.
2. **Vanishing and $\{0, 1\}$-valued intersection numbers**:
   $p_{i44}^\ell = p_{4j4}^\ell = p_{44k}^\ell = p_{444}^\ell = 0$ and explicit $\{0, 1\}$
   formulas for $p_{4jk}^\ell$, $p_{i4k}^\ell$, and $p_{ij4}^\ell$ ($i, j, k, \ell \ge 5$).
3. **General nondegenerate intersection numbers $p_{ijk}^\ell$ and nonvanishing criterion**:
   Vertex-fiber and triple-subset cardinality formulas for $p_{ijk}^\ell$ ($i, j, k, \ell \ge 5$),
   and the multiplicative $F_0^\times$-necessary condition
   $b_i b_j b_k b_\ell^{-1} \in F_0^\times$ whenever $p_{ijk}^\ell \ne 0$.

## Main declarations

* `hermitianForm_vecOmegaPrime_pair`, `tripleKappa_vecU_vecOmegaPrime_pair`,
  `tripleKappa_vecOmegaPrime_vecV_vecOmegaPrime`, `omegaPrime_delta_add_map_eq`,
  `omegaPrime_delta_add_map_eq_zero_iff`, `omegaPrime_scaled_delta_add_map_eq`,
  `omegaPrime_scaled_delta_add_map_eq_zero_iff`
* `intersectionNumber_unitaryRel_i_four_four_l`, `intersectionNumber_unitaryRel_four_j_four_l`,
  `intersectionNumber_unitaryRel_four_four_k_l`, `intersectionNumber_unitaryRel_four_four_four_l`
* `intersectionNumber_unitaryRel_four_j_k_l_of_mem`, `intersectionNumber_unitaryRel_four_j_k_l`,
  `intersectionNumber_unitaryRel_i_four_k_l_of_mem`, `intersectionNumber_unitaryRel_i_four_k_l`,
  `intersectionNumber_unitaryRel_i_j_four_l_of_mem`, `intersectionNumber_unitaryRel_i_j_four_l`,
  `intersectionNumber_unitaryRel_i_j_four_l_eq_one_iff`
* `intersectionNumber_unitaryRel_i_j_k_l_of_mem`, `intersectionNumber_unitaryRel_i_j_k_l`,
  `intersectionNumber_unitaryRel_i_j_k_l_triple_of_mem`,
  `intersectionNumber_unitaryRel_i_j_k_l_triple`,
  `exists_of_intersectionNumber_unitaryRel_ne_zero`,
  `inF0Units_mul_of_intersectionNumber_ne_zero`

## Source correspondence

From `current.tex`, Theorem 3.2, Table 1:
* Row 9: `intersectionNumber_unitaryRel_i_four_four_l`,
  `intersectionNumber_unitaryRel_four_j_four_l`, `intersectionNumber_unitaryRel_four_four_k_l`,
  `intersectionNumber_unitaryRel_four_four_four_l`
* Row 10: `intersectionNumber_unitaryRel_four_j_k_l_of_mem`,
  `intersectionNumber_unitaryRel_four_j_k_l`
* Row 11: `intersectionNumber_unitaryRel_i_four_k_l_of_mem`,
  `intersectionNumber_unitaryRel_i_four_k_l`
* Row 12: `intersectionNumber_unitaryRel_i_j_four_l_of_mem`,
  `intersectionNumber_unitaryRel_i_j_four_l`,
  `intersectionNumber_unitaryRel_i_j_four_l_eq_one_iff`
* Row 13: `intersectionNumber_unitaryRel_i_j_k_l_of_mem`,
  `intersectionNumber_unitaryRel_i_j_k_l`,
  `intersectionNumber_unitaryRel_i_j_k_l_triple_of_mem`,
  `intersectionNumber_unitaryRel_i_j_k_l_triple`,
  `exists_of_intersectionNumber_unitaryRel_ne_zero`,
  `inF0Units_mul_of_intersectionNumber_ne_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01604

open AssociationScheme.Triple
open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Hermitian Pairings, Triple Ratios, and Relative-Trace Identities on $\Omega'$ -/

section AlgebraicIdentities

/-- Hermitian inner product of two normalized isotropic-cone vectors
`b_l • u + v + c_l • w` and `b • u + v + c • w`. -/
theorem hermitianForm_vecOmegaPrime_pair {F : Type*} [Field F] (σ : F →+* F) (b_l c_l b c : F) :
    hermitianForm σ (b_l • vecU F + vecV F + c_l • vecW F)
      (b • vecU F + vecV F + c • vecW F) = σ b + b_l + σ c * c_l := by
  simp only [hermitianForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecU_zero, vecU_one,
    vecU_two, vecV_zero, vecV_one, vecV_two, vecW_zero, vecW_one, vecW_two, map_one, map_zero,
    map_add, map_mul]
  ring

/-- Evaluation of `tripleKappa` on `(u, b • u + v + c • w, b_l • u + v + c_l • w)`. -/
theorem tripleKappa_vecU_vecOmegaPrime_pair {F : Type*} [Field F] (σ : F →+* F)
    (b c b_l c_l : F) :
    tripleKappa σ (vecU F) (b • vecU F + vecV F + c • vecW F)
      (b_l • vecU F + vecV F + c_l • vecW F) = σ b + b_l + σ c * c_l := by
  rw [tripleKappa_def, hermitianForm_vecOmegaPrime_pair]
  have hzu : hermitianForm σ (b_l • vecU F + vecV F + c_l • vecW F) (vecU F) = 1 := by
    simp [hermitianForm_def]
  have huy : hermitianForm σ (vecU F) (b • vecU F + vecV F + c • vecW F) = 1 := by
    simp [hermitianForm_def]
  rw [hzu, huy, mul_one, div_one]

/-- Evaluation of `tripleKappa` on `(b • u + v + c • w, v, b_l • u + v + c_l • w)`. -/
theorem tripleKappa_vecOmegaPrime_vecV_vecOmegaPrime {F : Type*} [Field F] (σ : F →+* F)
    (b c b_l c_l : F) :
    tripleKappa σ (b • vecU F + vecV F + c • vecW F) (vecV F)
      (b_l • vecU F + vecV F + c_l • vecW F) = b_l / ((σ b + b_l + σ c * c_l) * b) := by
  rw [tripleKappa_def, hermitianForm_vecOmegaPrime_pair]
  have hzv : hermitianForm σ (b_l • vecU F + vecV F + c_l • vecW F) (vecV F) = b_l := by
    simp [hermitianForm_def]
  have hxv : hermitianForm σ (b • vecU F + vecV F + c • vecW F) (vecV F) = b := by
    simp [hermitianForm_def]
  rw [hzv, hxv]

/-- First relative-trace identity for two solutions `(b, c)` and `(b_l, c_l)` of the isotropy
equation `x + σ x + y * σ y = 0`: the relative trace of `Δ = σ b + b_l + σ c * c_l` equals
`-(c - c_l) * σ (c - c_l)` in arbitrary characteristic. -/
theorem omegaPrime_delta_add_map_eq {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {b c b_l c_l : F}
    (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    (σ b + b_l + σ c * c_l) + σ (σ b + b_l + σ c * c_l) = -(c - c_l) * σ (c - c_l) := by
  rw [map_add, map_add, map_mul, map_sub, hσ b, hσ c]
  linear_combination hbc + hbc_l

/-- Vanishing criterion for the relative trace of `σ b + b_l + σ c * c_l` on two solutions of
the isotropy equation: the trace vanishes if and only if `c = c_l`. -/
theorem omegaPrime_delta_add_map_eq_zero_iff {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {b c b_l c_l : F}
    (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    (σ b + b_l + σ c * c_l) + σ (σ b + b_l + σ c * c_l) = 0 ↔ c = c_l := by
  rw [omegaPrime_delta_add_map_eq hσ hbc hbc_l, neg_mul, neg_eq_zero, mul_eq_zero,
    map_eq_zero_iff σ σ.injective, or_self, sub_eq_zero]

/-- Second relative-trace identity for two solutions `(b, c)` and `(b_l, c_l)` of the isotropy
equation `x + σ x + y * σ y = 0`: the relative trace of
`b * (σ b + b_l + σ c * c_l) * σ b_l` equals
`-(b * c_l - b_l * c) * σ (b * c_l - b_l * c)` in arbitrary characteristic. -/
theorem omegaPrime_scaled_delta_add_map_eq {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {b c b_l c_l : F}
    (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    b * (σ b + b_l + σ c * c_l) * σ b_l + σ (b * (σ b + b_l + σ c * c_l) * σ b_l) =
      -(b * c_l - b_l * c) * σ (b * c_l - b_l * c) := by
  rw [map_mul, map_mul, map_add, map_add, map_mul, map_sub, map_mul, map_mul, hσ b, hσ c, hσ b_l]
  linear_combination (b_l * σ b_l) * hbc + (b * σ b) * hbc_l

/-- Vanishing criterion for the relative trace of `b * (σ b + b_l + σ c * c_l) * σ b_l` on two
solutions of the isotropy equation: the trace vanishes if and only if `b_l * c = b * c_l`. -/
theorem omegaPrime_scaled_delta_add_map_eq_zero_iff {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {b c b_l c_l : F}
    (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    b * (σ b + b_l + σ c * c_l) * σ b_l + σ (b * (σ b + b_l + σ c * c_l) * σ b_l) = 0 ↔
      b_l * c = b * c_l := by
  rw [omegaPrime_scaled_delta_add_map_eq hσ hbc hbc_l, neg_mul, neg_eq_zero, mul_eq_zero,
    map_eq_zero_iff σ σ.injective, or_self, sub_eq_zero, eq_comm]

end AlgebraicIdentities

/-! ### 2. Fiber Membership Characterizations Relative to a Nondegenerate Base Triple -/

section FiberCharacterizations

private lemma ptOmega0_eq_ptOmegaPrime' {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    ptOmega0 ha0 ha = ptOmegaPrime (b := a) (c := 0) (by simpa using ha) := by
  rw [ptOmega0_def, ptOmegaPrime_def, lineMk_eq_lineMk_iff']; exact ⟨1, by simp⟩

private lemma ptOmegaPrime_ne_ptV_iff_b_ne_zero {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) : ptOmegaPrime hbc ≠ ptV F σ ↔ b ≠ 0 := by
  rw [ne_eq, ptOmegaPrime_eq_ptV_iff]
  refine ⟨fun h hb0 ↦ h ⟨hb0, ?_⟩, fun hb0 ⟨hb, _⟩ ↦ hb0 hb⟩
  have hc0 : c * σ c = 0 := by simpa [hb0] using hbc
  exact (mul_eq_zero.mp hc0).elim id (map_eq_zero_iff σ σ.injective).mp

private lemma natCard_eq_ite_of_subsingleton {α : Type*} {P : α → Prop}
    (hsub : ∀ x y, P x → P y → x = y) :
    Nat.card {x : α // P x} = (by classical exact if ∃ x, P x then 1 else 0) := by
  classical
  split_ifs with hex
  · obtain ⟨x₀, hx₀⟩ := hex
    let _ : Unique {x : α // P x} :=
      ⟨⟨⟨x₀, hx₀⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hsub x x₀ hx hx₀)⟩
    exact Nat.card_unique
  · push Not at hex
    have _ : IsEmpty {x : α // P x} := ⟨fun ⟨x, hx⟩ ↦ hex x hx⟩
    exact Nat.card_of_isEmpty

private lemma nonempty_of_natCard_ne_zero {α : Type*} (h : Nat.card α ≠ 0) : Nonempty α := by
  by_contra hemp; rw [not_nonempty_iff] at hemp; exact h Nat.card_of_isEmpty

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [hσ : FiniteField.IsQuadraticInvolution σ]

private lemma ptU_ptV_ptOmegaPrime_mem_transversal (T : UnitaryTransversal F σ)
    {l : Fin (qParam F σ + 4 + 1)} (hl : 5 ≤ l.val) :
    (ptU F σ, ptV F σ, ptOmegaPrime (T.hbc (toTransversalIdx hl))) ∈ unitaryRel T l :=
  (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hl _).mpr (sameF0Coset_refl σ _)

private lemma trace_ne_zero_of_mem_unitaryRel_of_five_le (T : UnitaryTransversal F σ)
    {l : Fin (qParam F σ + 4 + 1)} (hl : 5 ≤ l.val) {b c : F} (hbc : b + σ b + c * σ c = 0)
    (hmem : (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T l) : b + σ b ≠ 0 :=
  (add_map_ne_zero_iff_of_sameF0Coset
    ((ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hl hbc).mp hmem)).mpr
    (T.hb_trace (toTransversalIdx hl))

private lemma delta_ne_zero_iff_ptOmegaPrime_ne {b c b_l c_l : F}
    (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    σ b + b_l + σ c * c_l ≠ 0 ↔ ptOmegaPrime hbc ≠ ptOmegaPrime hbc_l := by
  rw [← hermitianForm_vecOmegaPrime_pair σ b_l c_l b c, ptOmegaPrime_def hbc,
    ptOmegaPrime_def hbc_l, hermitianForm_ne_zero_iff_lineMk_ne (vecOmegaPrime_ne_zero b_l c_l)
      (vecOmegaPrime_ne_zero b c) (hermitianForm_vecOmegaPrime hbc_l)
      (hermitianForm_vecOmegaPrime hbc), ne_comm]

private lemma ptU_ptOmegaPrime_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ)
    {b c b_l c_l : F} (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    (ptU F σ, ptOmegaPrime hbc, ptOmegaPrime hbc_l) ∈ unitaryRel T 4 ↔
      σ b + b_l + σ c * c_l ≠ 0 ∧ c = c_l := by
  have hptU : ptU F σ = lineMk (vecU_ne_zero F) (hermitianForm_vecU_vecU σ) := rfl
  rw [hptU, ptOmegaPrime_def hbc, ptOmegaPrime_def hbc_l,
    mem_unitaryRel_four_iff_tripleKappa T (vecU_ne_zero F) (vecOmegaPrime_ne_zero b c)
      (vecOmegaPrime_ne_zero b_l c_l) (hermitianForm_vecU_vecU σ)
      (hermitianForm_vecOmegaPrime hbc) (hermitianForm_vecOmegaPrime hbc_l),
    ← hptU, ← ptOmegaPrime_def hbc, ← ptOmegaPrime_def hbc_l, tripleKappa_vecU_vecOmegaPrime_pair,
    omegaPrime_delta_add_map_eq_zero_iff hσ.involutive hbc hbc_l,
    ← delta_ne_zero_iff_ptOmegaPrime_ne hbc hbc_l]
  exact ⟨fun ⟨_, hΔ, _, hc⟩ ↦ ⟨hΔ, hc⟩,
    fun ⟨hΔ, hc⟩ ↦ ⟨(ptOmegaPrime_ne_ptU hbc).symm, hΔ, (ptOmegaPrime_ne_ptU hbc_l).symm, hc⟩⟩

private lemma ptOmegaPrime_ptV_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ)
    {b c b_l c_l : F} (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hb_l_tr : b_l + σ b_l ≠ 0) :
    (ptOmegaPrime hbc, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T 4 ↔
      b ≠ 0 ∧ σ b + b_l + σ c * c_l ≠ 0 ∧ b_l * c = b * c_l := by
  have hptV : ptV F σ = lineMk (vecV_ne_zero F) (hermitianForm_vecV_vecV σ) := rfl
  rw [ptOmegaPrime_def hbc, hptV, ptOmegaPrime_def hbc_l,
    mem_unitaryRel_four_iff_tripleKappa T (vecOmegaPrime_ne_zero b c) (vecV_ne_zero F)
      (vecOmegaPrime_ne_zero b_l c_l) (hermitianForm_vecOmegaPrime hbc)
      (hermitianForm_vecV_vecV σ) (hermitianForm_vecOmegaPrime hbc_l),
    ← ptOmegaPrime_def hbc, ← hptV, ← ptOmegaPrime_def hbc_l,
    ptOmegaPrime_ne_ptV_iff_b_ne_zero hbc, ← delta_ne_zero_iff_ptOmegaPrime_ne hbc hbc_l,
    tripleKappa_vecOmegaPrime_vecV_vecOmegaPrime]
  have hv_ne : ptV F σ ≠ ptOmegaPrime hbc_l := (ptOmegaPrime_ne_ptV hb_l_tr hbc_l).symm
  let Δ : F := σ b + b_l + σ c * c_l
  have hrew : b_l * σ (Δ * b) + Δ * b * σ b_l = b * Δ * σ b_l + σ (b * Δ * σ b_l) := by
    rw [map_mul, map_mul, map_mul, hσ.involutive b_l]; ring
  constructor
  · rintro ⟨hb0, _, hΔ, htr⟩
    have hΔb : Δ * b ≠ 0 := mul_ne_zero hΔ hb0
    have hσΔb : σ (Δ * b) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hΔb
    rw [map_div₀, div_add_div _ _ hΔb hσΔb, div_eq_zero_iff] at htr
    have hM := hrew.symm.trans (htr.resolve_right (mul_ne_zero hΔb hσΔb))
    exact ⟨hb0, hΔ, (omegaPrime_scaled_delta_add_map_eq_zero_iff hσ.involutive hbc hbc_l).mp hM⟩
  · rintro ⟨hb0, hΔ, hmul⟩
    have hΔb : Δ * b ≠ 0 := mul_ne_zero hΔ hb0
    have hσΔb : σ (Δ * b) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hΔb
    have hnum := hrew.trans
      ((omegaPrime_scaled_delta_add_map_eq_zero_iff hσ.involutive hbc hbc_l).mpr hmul)
    exact ⟨hb0, hv_ne, hΔ, by rw [map_div₀, div_add_div _ _ hΔb hσΔb, hnum, zero_div]⟩

private lemma ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {j : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val)
    {b c b_l c_l : F} (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0) :
    (ptU F σ, ptOmegaPrime hbc, ptOmegaPrime hbc_l) ∈ unitaryRel T j ↔
      inF0Units σ (T.b (toTransversalIdx hj) * (σ b + b_l + σ c * c_l)⁻¹) := by
  have hptU : ptU F σ = lineMk (vecU_ne_zero F) (hermitianForm_vecU_vecU σ) := rfl
  rw [hptU, ptOmegaPrime_def hbc, ptOmegaPrime_def hbc_l,
    mem_unitaryRel_of_five_le_iff_tripleKappa T hj (vecU_ne_zero F) (vecOmegaPrime_ne_zero b c)
      (vecOmegaPrime_ne_zero b_l c_l) (hermitianForm_vecU_vecU σ)
      (hermitianForm_vecOmegaPrime hbc) (hermitianForm_vecOmegaPrime hbc_l),
    ← hptU, ← ptOmegaPrime_def hbc, ← ptOmegaPrime_def hbc_l,
    ← delta_ne_zero_iff_ptOmegaPrime_ne hbc hbc_l, tripleKappa_vecU_vecOmegaPrime_pair]
  constructor
  · rintro ⟨_, hΔ, _, hcoset⟩
    have hdiv := (sameF0Coset_iff_div hΔ).mp (sameF0Coset_symm hcoset)
    rwa [div_eq_mul_inv] at hdiv
  · intro hin
    have hΔ : σ b + b_l + σ c * c_l ≠ 0 := inv_eq_zero.not.mp (right_ne_zero_of_mul hin.1)
    have hdiv : inF0Units σ (T.b (toTransversalIdx hj) / (σ b + b_l + σ c * c_l)) := by
      rwa [div_eq_mul_inv]
    exact ⟨(ptOmegaPrime_ne_ptU hbc).symm, hΔ, (ptOmegaPrime_ne_ptU hbc_l).symm,
      sameF0Coset_symm ((sameF0Coset_iff_div hΔ).mpr hdiv)⟩

private lemma ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val)
    {b c b_l c_l : F} (hbc : b + σ b + c * σ c = 0) (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hb_l_tr : b_l + σ b_l ≠ 0) :
    (ptOmegaPrime hbc, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T i ↔
      inF0Units σ (T.b (toTransversalIdx hi) * b * b_l⁻¹ * (σ b + b_l + σ c * c_l)) := by
  have hptV : ptV F σ = lineMk (vecV_ne_zero F) (hermitianForm_vecV_vecV σ) := rfl
  rw [ptOmegaPrime_def hbc, hptV, ptOmegaPrime_def hbc_l,
    mem_unitaryRel_of_five_le_iff_tripleKappa T hi (vecOmegaPrime_ne_zero b c) (vecV_ne_zero F)
      (vecOmegaPrime_ne_zero b_l c_l) (hermitianForm_vecOmegaPrime hbc)
      (hermitianForm_vecV_vecV σ) (hermitianForm_vecOmegaPrime hbc_l),
    ← ptOmegaPrime_def hbc, ← hptV, ← ptOmegaPrime_def hbc_l,
    ptOmegaPrime_ne_ptV_iff_b_ne_zero hbc, ← delta_ne_zero_iff_ptOmegaPrime_ne hbc hbc_l,
    tripleKappa_vecOmegaPrime_vecV_vecOmegaPrime]
  have hb_l0 : b_l ≠ 0 := ne_zero_of_add_map_ne_zero hb_l_tr
  have hv_ne : ptV F σ ≠ ptOmegaPrime hbc_l := (ptOmegaPrime_ne_ptV hb_l_tr hbc_l).symm
  have hrat : T.b (toTransversalIdx hi) / (b_l / ((σ b + b_l + σ c * c_l) * b)) =
      T.b (toTransversalIdx hi) * b * b_l⁻¹ * (σ b + b_l + σ c * c_l) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]; ring
  constructor
  · rintro ⟨hb0, _, hΔ, hcoset⟩
    have hκ0 : b_l / ((σ b + b_l + σ c * c_l) * b) ≠ 0 := div_ne_zero hb_l0 (mul_ne_zero hΔ hb0)
    have hdiv := (sameF0Coset_iff_div hκ0).mp (sameF0Coset_symm hcoset)
    rwa [hrat] at hdiv
  · intro hin
    have hΔ : σ b + b_l + σ c * c_l ≠ 0 := right_ne_zero_of_mul hin.1
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hin.1))
    have hκ0 : b_l / ((σ b + b_l + σ c * c_l) * b) ≠ 0 := div_ne_zero hb_l0 (mul_ne_zero hΔ hb0)
    have hdiv : inF0Units σ
        (T.b (toTransversalIdx hi) / (b_l / ((σ b + b_l + σ c * c_l) * b))) := by rwa [hrat]
    exact ⟨hb0, hv_ne, hΔ, sameF0Coset_symm ((sameF0Coset_iff_div hκ0).mpr hdiv)⟩

private lemma intersectionNumber_eq_zero_of_not_mem_commonSet (T : UnitaryTransversal F σ)
    {α β γ l : Fin (qParam F σ + 4 + 1)} (hl : 5 ≤ l.val)
    (h : ∀ w : IsotropicCone F σ,
      (w, ptV F σ, ptOmegaPrime (T.hbc (toTransversalIdx hl))) ∈ unitaryRel T α →
      (ptU F σ, w, ptOmegaPrime (T.hbc (toTransversalIdx hl))) ∈ unitaryRel T β →
      (ptU F σ, ptV F σ, w) ∈ unitaryRel T γ → False) :
    intersectionNumber (unitaryRel T) α β γ l = 0 := by
  rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard α β γ l
    (ptU_ptV_ptOmegaPrime_mem_transversal T hl)]
  have _ : IsEmpty (commonSet (unitaryRel T) α β γ (ptU F σ) (ptV F σ)
      (ptOmegaPrime (T.hbc (toTransversalIdx hl)))) :=
    ⟨fun ⟨w, hw⟩ ↦ let ⟨h1, h2, h3⟩ := mem_commonSet_iff.mp hw; h w h1 h2 h3⟩
  exact Nat.card_of_isEmpty

private lemma intersectionNumber_eq_ite_of_commonSet_iff (T : UnitaryTransversal F σ)
    {α β γ l : Fin (qParam F σ + 4 + 1)} {z_l : IsotropicCone F σ}
    (hmem_l : (ptU F σ, ptV F σ, z_l) ∈ unitaryRel T l)
    {P : Prop} (hsub : ∀ w₁ w₂ : IsotropicCone F σ,
      w₁ ∈ commonSet (unitaryRel T) α β γ (ptU F σ) (ptV F σ) z_l →
      w₂ ∈ commonSet (unitaryRel T) α β γ (ptU F σ) (ptV F σ) z_l → w₁ = w₂)
    (hiff : (∃ w, w ∈ commonSet (unitaryRel T) α β γ (ptU F σ) (ptV F σ) z_l) ↔ P) :
    intersectionNumber (unitaryRel T) α β γ l = (by classical exact if P then 1 else 0) := by
  classical
  rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard α β γ l hmem_l]
  change Nat.card {w : IsotropicCone F σ // w ∈ commonSet (unitaryRel T) α β γ
    (ptU F σ) (ptV F σ) z_l} = _
  rw [natCard_eq_ite_of_subsingleton hsub]
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ### 3. Vanishing Intersection Numbers with Two or Three $R_4$ Indices -/

/-- For all relation indices `i, l` with `5 ≤ i.val` and `5 ≤ l.val`, the intersection number
$p_{i44}^\ell$ of `unitaryRel T` vanishes. -/
theorem intersectionNumber_unitaryRel_i_four_four_l (T : UnitaryTransversal F σ)
    {i l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) i 4 4 l = 0 := by
  refine intersectionNumber_eq_zero_of_not_mem_commonSet T hl fun w hw_i hw_j hw_k ↦ ?_
  obtain ⟨g, hg0, hg, rfl⟩ := mem_omega0_iff.mp ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hw_k)
  rw [ptOmega0_eq_ptOmegaPrime' hg0 hg] at hw_i hw_j
  have hin := (ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi _
    (T.hbc (toTransversalIdx hl)) (T.hb_trace (toTransversalIdx hl))).mp hw_i
  have hc := (ptU_ptOmegaPrime_mem_unitaryRel_four_iff T _ (T.hbc (toTransversalIdx hl))).mp hw_j
  exact hin.1 (absurd hc.2.symm (T.c_ne_zero (toTransversalIdx hl)))

/-- For all relation indices `j, l` with `5 ≤ j.val` and `5 ≤ l.val`, the intersection number
$p_{4j4}^\ell$ of `unitaryRel T` vanishes. -/
theorem intersectionNumber_unitaryRel_four_j_four_l (T : UnitaryTransversal F σ)
    {j l : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) 4 j 4 l = 0 := by
  refine intersectionNumber_eq_zero_of_not_mem_commonSet T hl fun w hw_i hw_j hw_k ↦ ?_
  obtain ⟨g, hg0, hg, rfl⟩ := mem_omega0_iff.mp ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hw_k)
  rw [ptOmega0_eq_ptOmegaPrime' hg0 hg] at hw_i hw_j
  have hin :=
    (ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj _ (T.hbc (toTransversalIdx hl))).mp hw_j
  obtain ⟨_, _, hmul⟩ := (ptOmegaPrime_ptV_mem_unitaryRel_four_iff T _
    (T.hbc (toTransversalIdx hl)) (T.hb_trace (toTransversalIdx hl))).mp hw_i
  rw [mul_zero] at hmul
  exact hin.1 (absurd hmul.symm (mul_ne_zero hg0 (T.c_ne_zero (toTransversalIdx hl))))

/-- For all relation indices `k, l` with `5 ≤ k.val` and `5 ≤ l.val`, the intersection number
$p_{44k}^\ell$ of `unitaryRel T` vanishes. -/
theorem intersectionNumber_unitaryRel_four_four_k_l (T : UnitaryTransversal F σ)
    {k l : Fin (qParam F σ + 4 + 1)} (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) 4 4 k l = 0 := by
  refine intersectionNumber_eq_zero_of_not_mem_commonSet T hl fun w hw_i hw_j hw_k ↦ ?_
  let idx := toTransversalIdx hl
  obtain ⟨b, c, _, hbc, rfl, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hw_k
  obtain ⟨hΔ, rfl⟩ := (ptU_ptOmegaPrime_mem_unitaryRel_four_iff T hbc (T.hbc idx)).mp hw_j
  obtain ⟨_, _, hmul⟩ :=
    (ptOmegaPrime_ptV_mem_unitaryRel_four_iff T hbc (T.hbc idx) (T.hb_trace idx)).mp hw_i
  have hb_eq : b = T.b idx := mul_right_cancel₀ (T.c_ne_zero idx) hmul.symm
  exact ((delta_ne_zero_iff_ptOmegaPrime_ne hbc (T.hbc idx)).mp hΔ)
    ((ptOmegaPrime_eq_ptOmegaPrime_iff hbc (T.hbc idx)).mpr ⟨hb_eq, rfl⟩)

/-- For every relation index `l` with `5 ≤ l.val`, the intersection number $p_{444}^\ell$ of
`unitaryRel T` vanishes. -/
theorem intersectionNumber_unitaryRel_four_four_four_l (T : UnitaryTransversal F σ)
    {l : Fin (qParam F σ + 4 + 1)} (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) 4 4 4 l = 0 := by
  refine intersectionNumber_eq_zero_of_not_mem_commonSet T hl fun w _ hw_j hw_k ↦ ?_
  obtain ⟨g, hg0, hg, rfl⟩ := mem_omega0_iff.mp ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hw_k)
  rw [ptOmega0_eq_ptOmegaPrime' hg0 hg] at hw_j
  obtain ⟨_, hc⟩ :=
    (ptU_ptOmegaPrime_mem_unitaryRel_four_iff T _ (T.hbc (toTransversalIdx hl))).mp hw_j
  exact T.c_ne_zero (toTransversalIdx hl) hc.symm

/-! ### 4. $\{0, 1\}$-Valued Intersection Numbers with a Single $R_4$ Index -/

/-- Formula for the intersection number $p_{4jk}^\ell$ (`5 ≤ j, k, l`) evaluated on an arbitrary
representative `([u], [v], [b_l u + v + c_l w]) ∈ R_l`. -/
theorem intersectionNumber_unitaryRel_four_j_k_l_of_mem (T : UnitaryTransversal F σ)
    {j k l : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) (hk : 5 ≤ k.val) (hl : 5 ≤ l.val)
    {b_l c_l : F} (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hmem_l : (ptU F σ, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T l) :
    intersectionNumber (unitaryRel T) 4 j k l = (by
      classical
      exact if ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ b + b_l + σ c * c_l)⁻¹) ∧
            b_l * c = b * c_l
        then 1 else 0) := by
  have hb_l_tr : b_l + σ b_l ≠ 0 := trace_ne_zero_of_mem_unitaryRel_of_five_le T hl hbc_l hmem_l
  have hb_l0 : b_l ≠ 0 := ne_zero_of_add_map_ne_zero hb_l_tr
  have hmem_iff (w : IsotropicCone F σ) :
      w ∈ commonSet (unitaryRel T) 4 j k (ptU F σ) (ptV F σ) (ptOmegaPrime hbc_l) ↔
        ∃ (b c : F) (hbc : b + σ b + c * σ c = 0), w = ptOmegaPrime hbc ∧
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
          inF0Units σ (T.b (toTransversalIdx hj) * (σ b + b_l + σ c * c_l)⁻¹) ∧
          b_l * c = b * c_l := by
    rw [mem_commonSet_iff]; constructor
    · rintro ⟨hw_i, hw_j, hw_k⟩
      obtain ⟨b, c, _, hbc, rfl, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hw_k
      exact ⟨b, c, hbc, rfl, hw_k,
        (ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj hbc hbc_l).mp hw_j,
        ((ptOmegaPrime_ptV_mem_unitaryRel_four_iff T hbc hbc_l hb_l_tr).mp hw_i).2.2⟩
    · rintro ⟨b, c, hbc, rfl, hw_k, hin_j, hmul⟩
      have hb_tr := trace_ne_zero_of_mem_unitaryRel_of_five_le T hk hbc hw_k
      have hΔ : σ b + b_l + σ c * c_l ≠ 0 := inv_eq_zero.not.mp (right_ne_zero_of_mul hin_j.1)
      exact ⟨(ptOmegaPrime_ptV_mem_unitaryRel_four_iff T hbc hbc_l hb_l_tr).mpr
          ⟨ne_zero_of_add_map_ne_zero hb_tr, hΔ, hmul⟩,
        (ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj hbc hbc_l).mpr hin_j, hw_k⟩
  refine intersectionNumber_eq_ite_of_commonSet_iff T hmem_l (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
    ⟨fun ⟨w, hw⟩ ↦ let ⟨b, c, hbc, _, hk_mem, hin_j, hmul⟩ := (hmem_iff w).mp hw;
      ⟨b, c, hbc, hk_mem, hin_j, hmul⟩,
     fun ⟨b, c, hbc, hk_mem, hin_j, hmul⟩ ↦
      ⟨ptOmegaPrime hbc, (hmem_iff _).mpr ⟨b, c, hbc, rfl, hk_mem, hin_j, hmul⟩⟩⟩
  obtain ⟨b, c, hbc, rfl, hk₁, _, hmul₁⟩ := (hmem_iff w₁).mp hw₁
  obtain ⟨b₀, c₀, hbc₀, rfl, hk₂, _, hmul₂⟩ := (hmem_iff w₂).mp hw₂
  obtain ⟨y, hy, hb_eq⟩ := sameF0Coset_trans
    ((ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc).mp hk₁)
    (sameF0Coset_symm ((ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc₀).mp hk₂))
  have hb₀_tr := trace_ne_zero_of_mem_unitaryRel_of_five_le T hk hbc₀ hk₂
  have hc_eq : c = y * c₀ := mul_left_cancel₀ hb_l0 (by
    calc b_l * c = b * c_l := hmul₁
      _ = y * (b₀ * c_l) := by rw [hb_eq, mul_assoc]
      _ = y * (b_l * c₀) := by rw [hmul₂]
      _ = b_l * (y * c₀) := by ring)
  have hbc' := hbc; rw [hb_eq, hc_eq, map_mul, map_mul, hy.2] at hbc'
  have hfac : y * (1 - y) * (b₀ + σ b₀) = 0 := by linear_combination hbc' - y ^ 2 * hbc₀
  have hy1 : y = 1 := by
    have h1y := (mul_eq_zero.mp (mul_eq_zero.mp hfac |>.resolve_right hb₀_tr)).resolve_left hy.1
    linear_combination -h1y
  exact (ptOmegaPrime_eq_ptOmegaPrime_iff hbc hbc₀).mpr
    ⟨by rw [hb_eq, hy1, one_mul], by rw [hc_eq, hy1, one_mul]⟩

/-- Formula for the intersection number $p_{4jk}^\ell$ (`5 ≤ j, k, l`) in terms of the
transversal parameters of `T`. -/
theorem intersectionNumber_unitaryRel_four_j_k_l (T : UnitaryTransversal F σ)
    {j k l : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) 4 j k l = (by
      classical
      exact if ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hj) *
              (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))⁻¹) ∧
            T.b (toTransversalIdx hl) * c = b * T.c (toTransversalIdx hl)
        then 1 else 0) :=
  intersectionNumber_unitaryRel_four_j_k_l_of_mem T hj hk hl (T.hbc (toTransversalIdx hl))
    (ptU_ptV_ptOmegaPrime_mem_transversal T hl)

/-- Formula for the intersection number $p_{i4k}^\ell$ (`5 ≤ i, k, l`) evaluated on an arbitrary
representative `([u], [v], [b_l u + v + c_l w]) ∈ R_l`. -/
theorem intersectionNumber_unitaryRel_i_four_k_l_of_mem (T : UnitaryTransversal F σ)
    {i k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hk : 5 ≤ k.val) (hl : 5 ≤ l.val)
    {b_l c_l : F} (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hmem_l : (ptU F σ, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T l) :
    intersectionNumber (unitaryRel T) i 4 k l = (by
      classical
      exact if ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * b_l⁻¹ *
              (σ b + b_l + σ c * c_l)) ∧
            c = c_l
        then 1 else 0) := by
  have hb_l_tr : b_l + σ b_l ≠ 0 := trace_ne_zero_of_mem_unitaryRel_of_five_le T hl hbc_l hmem_l
  have hmem_iff (w : IsotropicCone F σ) :
      w ∈ commonSet (unitaryRel T) i 4 k (ptU F σ) (ptV F σ) (ptOmegaPrime hbc_l) ↔
        ∃ (b c : F) (hbc : b + σ b + c * σ c = 0), w = ptOmegaPrime hbc ∧
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
          inF0Units σ (T.b (toTransversalIdx hi) * b * b_l⁻¹ * (σ b + b_l + σ c * c_l)) ∧
          c = c_l := by
    rw [mem_commonSet_iff]; constructor
    · rintro ⟨hw_i, hw_j, hw_k⟩
      obtain ⟨b, c, _, hbc, rfl, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hw_k
      exact ⟨b, c, hbc, rfl, hw_k,
        (ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi hbc hbc_l hb_l_tr).mp hw_i,
        ((ptU_ptOmegaPrime_mem_unitaryRel_four_iff T hbc hbc_l).mp hw_j).2⟩
    · rintro ⟨b, c, hbc, rfl, hw_k, hin_i, hc⟩
      have hΔ : σ b + b_l + σ c * c_l ≠ 0 := right_ne_zero_of_mul hin_i.1
      exact ⟨(ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi hbc hbc_l hb_l_tr).mpr hin_i,
        (ptU_ptOmegaPrime_mem_unitaryRel_four_iff T hbc hbc_l).mpr ⟨hΔ, hc⟩, hw_k⟩
  refine intersectionNumber_eq_ite_of_commonSet_iff T hmem_l (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
    ⟨fun ⟨w, hw⟩ ↦ let ⟨b, c, hbc, _, hk_mem, hin_i, hc⟩ := (hmem_iff w).mp hw;
      ⟨b, c, hbc, hk_mem, hin_i, hc⟩,
     fun ⟨b, c, hbc, hk_mem, hin_i, hc⟩ ↦
      ⟨ptOmegaPrime hbc, (hmem_iff _).mpr ⟨b, c, hbc, rfl, hk_mem, hin_i, hc⟩⟩⟩
  obtain ⟨b, c, hbc, rfl, hk₁, _, rfl⟩ := (hmem_iff w₁).mp hw₁
  obtain ⟨b₀, c₀, hbc₀, rfl, hk₂, _, hc₀⟩ := (hmem_iff w₂).mp hw₂
  subst hc₀
  obtain ⟨y, hy, hb_eq⟩ := sameF0Coset_trans
    ((ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc).mp hk₁)
    (sameF0Coset_symm ((ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc₀).mp hk₂))
  have hb₀_tr := trace_ne_zero_of_mem_unitaryRel_of_five_le T hk hbc₀ hk₂
  have hbc' := hbc; rw [hb_eq, map_mul, hy.2] at hbc'
  have hfac : (y - 1) * (b₀ + σ b₀) = 0 := by linear_combination hbc' - hbc₀
  have hy1 : y = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hb₀_tr)
  exact (ptOmegaPrime_eq_ptOmegaPrime_iff hbc hbc₀).mpr ⟨by rw [hb_eq, hy1, one_mul], rfl⟩

/-- Formula for the intersection number $p_{i4k}^\ell$ (`5 ≤ i, k, l`) in terms of the
transversal parameters of `T`. -/
theorem intersectionNumber_unitaryRel_i_four_k_l (T : UnitaryTransversal F σ)
    {i k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) i 4 k l = (by
      classical
      exact if ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * (T.b (toTransversalIdx hl))⁻¹ *
              (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))) ∧
            c = T.c (toTransversalIdx hl)
        then 1 else 0) :=
  intersectionNumber_unitaryRel_i_four_k_l_of_mem T hi hk hl (T.hbc (toTransversalIdx hl))
    (ptU_ptV_ptOmegaPrime_mem_transversal T hl)

/-- Formula for the intersection number $p_{ij4}^\ell$ (`5 ≤ i, j, l`) evaluated on an arbitrary
representative `([u], [v], [b_l u + v + c_l w]) ∈ R_l`. -/
theorem intersectionNumber_unitaryRel_i_j_four_l_of_mem (T : UnitaryTransversal F σ)
    {i j l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hl : 5 ≤ l.val)
    {b_l c_l : F} (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hmem_l : (ptU F σ, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T l) :
    intersectionNumber (unitaryRel T) i j 4 l = (by
      classical
      exact if ∃ (g : F) (hg0 : g ≠ 0) (hg : g + σ g = 0),
          (ptU F σ, ptV F σ, ptOmega0 hg0 hg) ∈ unitaryRel T 4 ∧
            inF0Units σ (T.b (toTransversalIdx hi) * (σ g + b_l) * g * b_l⁻¹) ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ g + b_l)⁻¹)
        then 1 else 0) := by
  have hb_l_tr : b_l + σ b_l ≠ 0 := trace_ne_zero_of_mem_unitaryRel_of_five_le T hl hbc_l hmem_l
  have hrew_i (g : F) : T.b (toTransversalIdx hi) * g * b_l⁻¹ * (σ g + b_l + σ 0 * c_l) =
      T.b (toTransversalIdx hi) * (σ g + b_l) * g * b_l⁻¹ := by
    simp only [map_zero, zero_mul, add_zero]; ring
  have hmem_iff (w : IsotropicCone F σ) :
      w ∈ commonSet (unitaryRel T) i j 4 (ptU F σ) (ptV F σ) (ptOmegaPrime hbc_l) ↔
        ∃ (g : F) (hg0 : g ≠ 0) (hg : g + σ g = 0), w = ptOmega0 hg0 hg ∧
          (ptU F σ, ptV F σ, ptOmega0 hg0 hg) ∈ unitaryRel T 4 ∧
          inF0Units σ (T.b (toTransversalIdx hi) * (σ g + b_l) * g * b_l⁻¹) ∧
          inF0Units σ (T.b (toTransversalIdx hj) * (σ g + b_l)⁻¹) := by
    rw [mem_commonSet_iff]; constructor
    · rintro ⟨hw_i, hw_j, hw_k⟩
      obtain ⟨g, hg0, hg, rfl⟩ :=
        mem_omega0_iff.mp ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hw_k)
      have hgc : g + σ g + 0 * σ 0 = 0 := by simpa using hg
      rw [ptOmega0_eq_ptOmegaPrime' hg0 hg] at hw_i hw_j
      have hin_i :=
        (ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi hgc hbc_l hb_l_tr).mp hw_i
      have hin_j := (ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj hgc hbc_l).mp hw_j
      rw [hrew_i g] at hin_i; simp only [map_zero, zero_mul, add_zero] at hin_j
      exact ⟨g, hg0, hg, rfl, hw_k, hin_i, hin_j⟩
    · rintro ⟨g, hg0, hg, rfl, hw_k, hin_i, hin_j⟩
      have hgc : g + σ g + 0 * σ 0 = 0 := by simpa using hg
      refine ⟨?_, ?_, hw_k⟩
      · rw [ptOmega0_eq_ptOmegaPrime' hg0 hg,
          ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi hgc hbc_l hb_l_tr, hrew_i g]
        exact hin_i
      · rw [ptOmega0_eq_ptOmegaPrime' hg0 hg,
          ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj hgc hbc_l]
        simpa using hin_j
  refine intersectionNumber_eq_ite_of_commonSet_iff T hmem_l (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
    ⟨fun ⟨w, hw⟩ ↦ let ⟨g, hg0, hg, _, h4_mem, hin_i, hin_j⟩ := (hmem_iff w).mp hw;
      ⟨g, hg0, hg, h4_mem, hin_i, hin_j⟩,
     fun ⟨g, hg0, hg, h4_mem, hin_i, hin_j⟩ ↦
      ⟨ptOmega0 hg0 hg, (hmem_iff _).mpr ⟨g, hg0, hg, rfl, h4_mem, hin_i, hin_j⟩⟩⟩
  obtain ⟨g, hg0, hg, rfl, _, _, hin₁⟩ := (hmem_iff w₁).mp hw₁
  obtain ⟨g₀, hg₀0, hg₀, rfl, _, _, hin₂⟩ := (hmem_iff w₂).mp hw₂
  let b_j : F := T.b (toTransversalIdx hj)
  have hb_j0 : b_j ≠ 0 := T.b_ne_zero (toTransversalIdx hj)
  have hd₀ : σ g₀ + b_l ≠ 0 := inv_eq_zero.not.mp (right_ne_zero_of_mul hin₂.1)
  let u : F := (b_j * (σ g₀ + b_l)⁻¹) * (b_j * (σ g + b_l)⁻¹)⁻¹
  have hu : inF0Units σ u := inF0Units_mul hin₂ (inF0Units_inv hin₁)
  have hd_eq : σ g + b_l = u * (σ g₀ + b_l) := by
    dsimp [u]; rw [mul_inv, inv_inv]
    calc σ g + b_l
        = (b_j * b_j⁻¹) * ((σ g₀ + b_l)⁻¹ * (σ g₀ + b_l)) * (σ g + b_l) := by
            rw [mul_inv_cancel₀ hb_j0, inv_mul_cancel₀ hd₀, one_mul, one_mul]
      _ = b_j * (σ g₀ + b_l)⁻¹ * (b_j⁻¹ * (σ g + b_l)) * (σ g₀ + b_l) := by ring
  have hσd_eq := congrArg σ hd_eq
  rw [map_add, map_mul, map_add, hu.2, hσ.involutive g, hσ.involutive g₀] at hσd_eq
  have htr : (u - 1) * (b_l + σ b_l) = 0 := by linear_combination -hd_eq - hσd_eq + hg - u * hg₀
  have hu1 : u = 1 := sub_eq_zero.mp ((mul_eq_zero.mp htr).resolve_right hb_l_tr)
  rw [hu1, one_mul] at hd_eq
  exact (ptOmega0_eq_ptOmega0_iff hg0 hg hg₀0 hg₀).mpr (σ.injective (add_right_cancel hd_eq))

/-- Formula for the intersection number $p_{ij4}^\ell$ (`5 ≤ i, j, l`) in terms of the
transversal parameters of `T`. -/
theorem intersectionNumber_unitaryRel_i_j_four_l (T : UnitaryTransversal F σ)
    {i j l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) i j 4 l = (by
      classical
      exact if ∃ (g : F) (hg0 : g ≠ 0) (hg : g + σ g = 0),
          (ptU F σ, ptV F σ, ptOmega0 hg0 hg) ∈ unitaryRel T 4 ∧
            inF0Units σ (T.b (toTransversalIdx hi) * (σ g + T.b (toTransversalIdx hl)) * g *
              (T.b (toTransversalIdx hl))⁻¹) ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ g + T.b (toTransversalIdx hl))⁻¹)
        then 1 else 0) :=
  intersectionNumber_unitaryRel_i_j_four_l_of_mem T hi hj hl (T.hbc (toTransversalIdx hl))
    (ptU_ptV_ptOmegaPrime_mem_transversal T hl)

/-- Criterion for $p_{ij4}^\ell = 1$ (`5 ≤ i, j, l`) without the automatic `unitaryRel T 4`
membership witness. -/
theorem intersectionNumber_unitaryRel_i_j_four_l_eq_one_iff (T : UnitaryTransversal F σ)
    {i j l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) i j 4 l = 1 ↔
      ∃ g : F, g + σ g = 0 ∧
        inF0Units σ (T.b (toTransversalIdx hi) * (σ g + T.b (toTransversalIdx hl)) * g *
          (T.b (toTransversalIdx hl))⁻¹) ∧
        inF0Units σ (T.b (toTransversalIdx hj) * (σ g + T.b (toTransversalIdx hl))⁻¹) := by
  classical
  rw [intersectionNumber_unitaryRel_i_j_four_l T hi hj hl, ite_eq_left_iff]
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hin_i, hin_j⟩ hnot ↦ ?_⟩
  · by_contra hnot
    exact Nat.zero_ne_one (h fun ⟨g, _, hg, _, hin_i, hin_j⟩ ↦ hnot ⟨g, hg, hin_i, hin_j⟩)
  · have hg0 : g ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hin_i.1)
    exact absurd ⟨g, hg0, hg,
      (ptU_ptV_mem_unitaryRel_four_iff T _).mpr (ptOmega0_mem_omega0 hg0 hg), hin_i, hin_j⟩ hnot

/-! ### 5. General Nondegenerate Intersection Numbers $p_{ijk}^\ell$ and Nonvanishing Criterion -/

/-- Vertex-fiber cardinality formula for $p_{ijk}^\ell$ (`5 ≤ i, j, k, l`) evaluated on an
arbitrary representative `([u], [v], [b_l u + v + c_l w]) ∈ R_l`. -/
theorem intersectionNumber_unitaryRel_i_j_k_l_of_mem (T : UnitaryTransversal F σ)
    {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) {b_l c_l : F}
    (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hmem_l : (ptU F σ, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T l) :
    intersectionNumber (unitaryRel T) i j k l =
      Nat.card {w : IsotropicCone F σ |
        (ptU F σ, ptV F σ, w) ∈ unitaryRel T k ∧
          ∃ (b c : F) (hbc : b + σ b + c * σ c = 0), w = ptOmegaPrime hbc ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * b_l⁻¹ * (σ b + b_l + σ c * c_l)) ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ b + b_l + σ c * c_l)⁻¹)} := by
  have hb_l_tr : b_l + σ b_l ≠ 0 := trace_ne_zero_of_mem_unitaryRel_of_five_le T hl hbc_l hmem_l
  rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard i j k l hmem_l]
  congr 2; ext w; rw [mem_commonSet_iff]; constructor
  · rintro ⟨hw_i, hw_j, hw_k⟩
    obtain ⟨b, c, _, hbc, rfl, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hw_k
    exact ⟨hw_k, b, c, hbc, rfl,
      (ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi hbc hbc_l hb_l_tr).mp hw_i,
      (ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj hbc hbc_l).mp hw_j⟩
  · rintro ⟨hw_k, b, c, hbc, rfl, hin_i, hin_j⟩
    exact ⟨(ptOmegaPrime_ptV_mem_unitaryRel_of_five_le_iff T hi hbc hbc_l hb_l_tr).mpr hin_i,
      (ptU_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj hbc hbc_l).mpr hin_j, hw_k⟩

/-- Vertex-fiber cardinality formula for $p_{ijk}^\ell$ (`5 ≤ i, j, k, l`) in terms of the
transversal parameters of `T`. -/
theorem intersectionNumber_unitaryRel_i_j_k_l (T : UnitaryTransversal F σ)
    {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) i j k l =
      Nat.card {w : IsotropicCone F σ |
        (ptU F σ, ptV F σ, w) ∈ unitaryRel T k ∧
          ∃ (b c : F) (hbc : b + σ b + c * σ c = 0), w = ptOmegaPrime hbc ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * (T.b (toTransversalIdx hl))⁻¹ *
              (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))) ∧
            inF0Units σ (T.b (toTransversalIdx hj) *
              (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))⁻¹)} :=
  intersectionNumber_unitaryRel_i_j_k_l_of_mem T hi hj hk hl (T.hbc (toTransversalIdx hl))
    (ptU_ptV_ptOmegaPrime_mem_transversal T hl)

/-- Triple-subset cardinality formula for $p_{ijk}^\ell$ (`5 ≤ i, j, k, l`) evaluated on an
arbitrary representative `([u], [v], [b_l u + v + c_l w]) ∈ R_l`. -/
theorem intersectionNumber_unitaryRel_i_j_k_l_triple_of_mem (T : UnitaryTransversal F σ)
    {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) {b_l c_l : F}
    (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hmem_l : (ptU F σ, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T l) :
    intersectionNumber (unitaryRel T) i j k l =
      Nat.card {t : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ |
        t ∈ unitaryRel T k ∧
          ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
            t = (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * b_l⁻¹ * (σ b + b_l + σ c * c_l)) ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ b + b_l + σ c * c_l)⁻¹)} := by
  rw [intersectionNumber_unitaryRel_i_j_k_l_of_mem T hi hj hk hl hbc_l hmem_l]
  refine Nat.card_congr
    { toFun := fun w ↦ ⟨(ptU F σ, ptV F σ, w.1), by
        obtain ⟨hw_k, b, c, hbc, hw_eq, hin_i, hin_j⟩ := w.2
        exact ⟨hw_k, b, c, hbc, by rw [hw_eq], hin_i, hin_j⟩⟩
      invFun := fun t ↦ ⟨t.1.2.2, by
        obtain ⟨ht_k, b, c, hbc, ht_eq, hin_i, hin_j⟩ := t.2
        exact ⟨by simpa [ht_eq] using ht_k, b, c, hbc, by simp [ht_eq], hin_i, hin_j⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext; obtain ⟨_, _, _, _, rfl, _, _⟩ := ht; rfl }

/-- Triple-subset cardinality formula for $p_{ijk}^\ell$ (`5 ≤ i, j, k, l`) in terms of the
transversal parameters of `T`. -/
theorem intersectionNumber_unitaryRel_i_j_k_l_triple (T : UnitaryTransversal F σ)
    {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) i j k l =
      Nat.card {t : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ |
        t ∈ unitaryRel T k ∧
          ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
            t = (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * (T.b (toTransversalIdx hl))⁻¹ *
              (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))) ∧
            inF0Units σ (T.b (toTransversalIdx hj) *
              (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))⁻¹)} :=
  intersectionNumber_unitaryRel_i_j_k_l_triple_of_mem T hi hj hk hl (T.hbc (toTransversalIdx hl))
    (ptU_ptV_ptOmegaPrime_mem_transversal T hl)

/-- If $p_{ijk}^\ell \ne 0$ for `5 ≤ i, j, k, l`, then for every representative
`([u], [v], [b_l u + v + c_l w]) ∈ R_l` there exists a representative
`([u], [v], [b u + v + c w]) ∈ R_k` satisfying both $F_0^\times$-conditions. -/
theorem exists_of_intersectionNumber_unitaryRel_ne_zero (T : UnitaryTransversal F σ)
    {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) (hne : intersectionNumber (unitaryRel T) i j k l ≠ 0)
    {b_l c_l : F} (hbc_l : b_l + σ b_l + c_l * σ c_l = 0)
    (hmem_l : (ptU F σ, ptV F σ, ptOmegaPrime hbc_l) ∈ unitaryRel T l) :
    ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
      (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
        inF0Units σ (T.b (toTransversalIdx hi) * b * b_l⁻¹ * (σ b + b_l + σ c * c_l)) ∧
        inF0Units σ (T.b (toTransversalIdx hj) * (σ b + b_l + σ c * c_l)⁻¹) := by
  rw [intersectionNumber_unitaryRel_i_j_k_l_of_mem T hi hj hk hl hbc_l hmem_l] at hne
  obtain ⟨⟨_, hw_k, b, c, hbc, rfl, hin_i, hin_j⟩⟩ := nonempty_of_natCard_ne_zero hne
  exact ⟨b, c, hbc, hw_k, hin_i, hin_j⟩

/-- Multiplicative $F_0^\times$-necessary condition for $p_{ijk}^\ell \ne 0$ (`5 ≤ i, j, k, l`):
the product `b_i * b_j * b_k * b_l⁻¹` belongs to $F_0^\times$. -/
theorem inF0Units_mul_of_intersectionNumber_ne_zero (T : UnitaryTransversal F σ)
    {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) (hne : intersectionNumber (unitaryRel T) i j k l ≠ 0) :
    inF0Units σ (T.b (toTransversalIdx hi) * T.b (toTransversalIdx hj) *
      T.b (toTransversalIdx hk) * (T.b (toTransversalIdx hl))⁻¹) := by
  obtain ⟨b, c, hbc, hk_mem, hin_i, hin_j⟩ :=
    exists_of_intersectionNumber_unitaryRel_ne_zero T hi hj hk hl hne
      (T.hbc (toTransversalIdx hl)) (ptU_ptV_ptOmegaPrime_mem_transversal T hl)
  obtain ⟨r, hr, rfl⟩ := (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc).mp hk_mem
  have hΔ : σ (r * T.b (toTransversalIdx hk)) + T.b (toTransversalIdx hl) +
      σ c * T.c (toTransversalIdx hl) ≠ 0 := inv_eq_zero.not.mp (right_ne_zero_of_mul hin_j.1)
  have hprod := inF0Units_mul (inF0Units_mul hin_i hin_j) (inF0Units_inv hr)
  let Δ : F := σ (r * T.b (toTransversalIdx hk)) + T.b (toTransversalIdx hl) +
    σ c * T.c (toTransversalIdx hl)
  have heq : (T.b (toTransversalIdx hi) * (r * T.b (toTransversalIdx hk)) *
        (T.b (toTransversalIdx hl))⁻¹ * Δ) * (T.b (toTransversalIdx hj) * Δ⁻¹) * r⁻¹ =
      T.b (toTransversalIdx hi) * T.b (toTransversalIdx hj) *
        T.b (toTransversalIdx hk) * (T.b (toTransversalIdx hl))⁻¹ := by
    calc (T.b (toTransversalIdx hi) * (r * T.b (toTransversalIdx hk)) *
            (T.b (toTransversalIdx hl))⁻¹ * Δ) * (T.b (toTransversalIdx hj) * Δ⁻¹) * r⁻¹
        = (Δ * Δ⁻¹) * (r * r⁻¹) * (T.b (toTransversalIdx hi) * T.b (toTransversalIdx hj) *
            T.b (toTransversalIdx hk) * (T.b (toTransversalIdx hl))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hΔ, mul_inv_cancel₀ hr.1, one_mul, one_mul]
  rwa [heq] at hprod

end FiberCharacterizations

end Papers.arxiv_2511_01604
