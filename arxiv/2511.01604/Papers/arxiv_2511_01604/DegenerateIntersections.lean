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

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degenerate and $R_4$-Fiber Intersection Numbers of the AST from $U(3, q^2)$

This module determines all nontrivial intersection numbers $p_{ijk}^\ell$ of `unitaryRel T` from
the $2$-transitive action of $U(3, q^2)$ on $\mathbb{P}C$ when $\ell \in \{1, 2, 3, 4\}$, under
standard Lean axioms:

1. **Parametric isotropy**: `conj_hbc`, `inv_hbc`, and `conjInv_hbc` establish isotropy for
   $[\sigma(b_t) u + v + c_t w]$, $[b_t^{-1} u + v + (b_t^{-1} c_t) w]$, and
   $[\sigma(b_t^{-1}) u + v + (b_t^{-1} c_t) w]$.
2. **Degenerate fibers ($\ell \in \{1, 2, 3\}$)**: $p_{144}^1 = p_{424}^2 = p_{443}^3 = q - 1$,
   vanishing of the six mixed parameters with $R_4$, and orbit-equality and $F_0^\times$-coset
   formulas for $p_{1ji}^1$, $p_{j2i}^2$, and $p_{ji3}^3$ ($i, j \ge 5$).
3. **$R_4$-fibers ($\ell = 4$)**: $p_{444}^4 = q - 2$, vanishing of the six mixed parameters, and
   $p_{ijk}^4 \in \{q + 1, 0\}$ ($i, j, k \ge 5$) via unitary-map, scalar-equation, and
   $F_0^\times$-unit characterizations, coset uniqueness, and the $(q + 1)$-element norm fiber.

## Main declarations

* `conj_hbc`, `inv_hbc`, `conjInv_hbc`: isotropy identities for transformed parameters.
* `intersectionNumber_unitaryRel_one_four_four_one`,
  `intersectionNumber_unitaryRel_four_two_four_two`,
  `intersectionNumber_unitaryRel_four_four_three_three`, and the six vanishing theorems
  `intersectionNumber_unitaryRel_{one_four_i_one,one_i_four_one,four_two_i_two,i_two_four_two,
  four_i_three_three,i_four_three_three}`: degenerate parameters with $R_4$.
* `unitaryRel_eq_orbit_conj_iff`, `intersectionNumber_unitaryRel_one_j_i_one`,
  `intersectionNumber_unitaryRel_one_j_i_one_of_coset`, `unitaryRel_eq_orbit_inv_iff`,
  `intersectionNumber_unitaryRel_j_two_i_two`,
  `intersectionNumber_unitaryRel_j_two_i_two_of_coset`, `orbit_conj_eq_orbit_conjInv_iff`,
  `intersectionNumber_unitaryRel_j_i_three_three`,
  `intersectionNumber_unitaryRel_j_i_three_three_of_coset`: $p_{1ji}^1$, $p_{j2i}^2$, $p_{ji3}^3$.
* `intersectionNumber_unitaryRel_four_four_four_four` and the six vanishing theorems
  `intersectionNumber_unitaryRel_{i_four_four_four,four_j_four_four,four_four_k_four,
  i_j_four_four,i_four_k_four,four_j_k_four}`: $p_{444}^4$ and vanishing $R_4$-fiber parameters.
* `mem_unitaryRel_of_five_le_iff_exists_unitary_mulVec`,
  `exists_scalars_mul_inv_add_iff_inF0Units`, `ptU_ptOmegaPrime_ptOmega0_mem_unitaryRel_iff`,
  `ptOmegaPrime_ptV_ptOmega0_mem_unitaryRel_iff`, `eq_one_of_inF0Units_mul_traceZero`,
  `intersectionNumber_unitaryRel_i_j_k_four_of_traceZero`,
  `intersectionNumber_unitaryRel_i_j_k_four`: intermediate characterizations and $p_{ijk}^4$.

## Source correspondence

* `current.tex`, Theorem 3.2, Table 1 rows 1–8 (lines 563–590), and proof of row 8
  (`\label{eq:case-8}`, lines 631–696).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01604

open AssociationScheme.Triple
open scoped LinearAlgebra.Projectivization Matrix

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [hσ : FiniteField.IsQuadraticInvolution σ]

/-! ### 1. Parametric Isotropy Identities and Preliminary Helpers -/

/-- Conjugating $b_t$ preserves $\sigma(b_t) + \sigma(\sigma(b_t)) + c_t \sigma(c_t) = 0$. -/
theorem conj_hbc (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) :
    σ (T.b t) + σ (σ (T.b t)) + T.c t * σ (T.c t) = 0 := by
  rw [hσ.involutive (T.b t), add_comm (σ (T.b t)) (T.b t)]; exact T.hbc t

omit [Finite F] hσ in
/-- Inverting $b_t$ and scaling $c_t$ to $b_t^{-1} c_t$ preserves the isotropy relation
$b_t^{-1} + \sigma(b_t^{-1}) + (b_t^{-1} c_t) \sigma(b_t^{-1} c_t) = 0$. -/
theorem inv_hbc (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) :
    (T.b t)⁻¹ + σ ((T.b t)⁻¹) + ((T.b t)⁻¹ * T.c t) * σ ((T.b t)⁻¹ * T.c t) = 0 := by
  have hb0 : T.b t ≠ 0 := T.b_ne_zero t
  have hσb0 : σ (T.b t) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hb0
  rw [map_mul, map_inv₀]; field_simp; linear_combination T.hbc t

/-- Applying $\sigma$ to $b_t^{-1}$ with companion $b_t^{-1} c_t$ preserves the isotropy relation
$\sigma(b_t^{-1}) + \sigma(\sigma(b_t^{-1})) + (b_t^{-1} c_t) \sigma(b_t^{-1} c_t) = 0$. -/
theorem conjInv_hbc (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) :
    σ ((T.b t)⁻¹) + σ (σ ((T.b t)⁻¹)) + ((T.b t)⁻¹ * T.c t) * σ ((T.b t)⁻¹ * T.c t) = 0 := by
  rw [hσ.involutive ((T.b t)⁻¹), add_comm (σ ((T.b t)⁻¹)) ((T.b t)⁻¹)]; exact inv_hbc T t

private lemma conj_hb_trace (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) :
    σ (T.b t) + σ (σ (T.b t)) ≠ 0 := by
  rw [hσ.involutive (T.b t), add_comm]; exact T.hb_trace t

private lemma val_four (q : ℕ) : (4 : Fin (q + 4 + 1)).val = 4 :=
  Nat.mod_eq_of_lt (show 4 < q + 4 + 1 by omega)

private lemma natCard_eq_zero_of_forall_notMem {α : Type*} {s : Set α} (h : ∀ x, x ∉ s) :
    Nat.card s = 0 := by
  have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr h; simp [hs]

section FieldOnlyHelpers
omit [Finite F] hσ

private lemma inv_hb_trace (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) :
    (T.b t)⁻¹ + σ ((T.b t)⁻¹) ≠ 0 := by
  have hb0 : T.b t ≠ 0 := T.b_ne_zero t
  have hσb0 : σ (T.b t) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hb0
  rw [map_inv₀, inv_add_inv hb0 hσb0]
  exact div_ne_zero (T.hb_trace t) (mul_ne_zero hb0 hσb0)

private lemma ptU_eq_lineMk' :
    ptU F σ = lineMk (vecU_ne_zero F) (hermitianForm_vecU_vecU σ) := rfl

private lemma ptV_eq_lineMk' :
    ptV F σ = lineMk (vecV_ne_zero F) (hermitianForm_vecV_vecV σ) := rfl

private lemma ptU_ptV_ptV_mem_one (T : UnitaryTransversal F σ) :
    (ptU F σ, ptV F σ, ptV F σ) ∈ unitaryRel T 1 := by
  rw [unitaryRel_one]; exact ⟨rfl, ptU_ne_ptV F σ⟩

private lemma ptU_ptV_ptU_mem_two (T : UnitaryTransversal F σ) :
    (ptU F σ, ptV F σ, ptU F σ) ∈ unitaryRel T 2 := by
  rw [unitaryRel_two]; exact ⟨rfl, ptU_ne_ptV F σ⟩

private lemma ptU_ptU_ptV_mem_three (T : UnitaryTransversal F σ) :
    (ptU F σ, ptU F σ, ptV F σ) ∈ unitaryRel T 3 := by
  rw [unitaryRel_three]; exact ⟨rfl, ptU_ne_ptV F σ⟩

end FieldOnlyHelpers

private lemma not_mem_four_and_of_five_le (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) {x y z : IsotropicCone F σ}
    (h4 : (x, y, z) ∈ unitaryRel T 4) (hmem : (x, y, z) ∈ unitaryRel T i) : False := by
  have hv := congrArg Fin.val ((isTripleAssociationScheme_unitaryRel T).eq_of_mem_of_mem h4 hmem)
  rw [val_four] at hv; omega

private lemma intersectionNumber_eq_valency_of_iff (T : UnitaryTransversal F σ)
    (i j k l r : Fin (qParam F σ + 4 + 1)) {x y z : IsotropicCone F σ}
    (hl : (x, y, z) ∈ unitaryRel T l)
    (hiff : ∀ w, w ∈ commonSet (unitaryRel T) i j k x y z ↔
      (ptU F σ, ptV F σ, w) ∈ unitaryRel T r) :
    intersectionNumber (unitaryRel T) i j k l = valency (unitaryRel T) r := by
  have hR := isTripleAssociationScheme_unitaryRel T
  rw [hR.intersectionNumber_eq_natCard i j k l hl,
    Nat.card_congr (Equiv.subtypeEquivRight hiff), ← hR.valency_eq_natCard r (ptU_ne_ptV F σ)]

private lemma intersectionNumber_eq_zero_of_notMem (T : UnitaryTransversal F σ)
    (i j k l : Fin (qParam F σ + 4 + 1)) {x y z : IsotropicCone F σ}
    (hl : (x, y, z) ∈ unitaryRel T l)
    (h : ∀ w, (w, y, z) ∈ unitaryRel T i → (x, w, z) ∈ unitaryRel T j →
      (x, y, w) ∈ unitaryRel T k → False) :
    intersectionNumber (unitaryRel T) i j k l = 0 := by
  rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard i j k l hl]
  exact natCard_eq_zero_of_forall_notMem fun w hw ↦
    let ⟨hi, hj, hk⟩ := mem_commonSet_iff.mp hw; h w hi hj hk

/-! ### 2. Degenerate Intersection Numbers Involving $R_4$ -/

/-- The intersection number $p_{144}^1$ of `unitaryRel T` equals $q - 1$. -/
theorem intersectionNumber_unitaryRel_one_four_four_one (T : UnitaryTransversal F σ) :
    intersectionNumber (unitaryRel T) 1 4 4 1 = qParam F σ - 1 := by
  have h4le : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  rw [intersectionNumber_eq_valency_of_iff T 1 4 4 1 4 (ptU_ptV_ptV_mem_one T) fun w ↦ ?_,
    valency_unitaryRel_four]
  rw [mem_commonSet_iff, unitaryRel_one, swap_yz_mem_unitaryRel_four_iff]
  exact ⟨fun h ↦ h.2.2, fun hw ↦ ⟨⟨rfl,
    ((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4le hw).2.1.symm⟩, hw, hw⟩⟩

/-- The intersection number $p_{424}^2$ of `unitaryRel T` equals $q - 1$. -/
theorem intersectionNumber_unitaryRel_four_two_four_two (T : UnitaryTransversal F σ) :
    intersectionNumber (unitaryRel T) 4 2 4 2 = qParam F σ - 1 := by
  have h4le : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  rw [intersectionNumber_eq_valency_of_iff T 4 2 4 2 4 (ptU_ptV_ptU_mem_two T) fun w ↦ ?_,
    valency_unitaryRel_four]
  rw [mem_commonSet_iff, unitaryRel_two, swap_xz_mem_unitaryRel_four_iff]
  exact ⟨fun h ↦ h.2.2, fun hw ↦ ⟨hw, ⟨rfl,
    ((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4le hw).2.2⟩, hw⟩⟩

/-- The intersection number $p_{443}^3$ of `unitaryRel T` equals $q - 1$. -/
theorem intersectionNumber_unitaryRel_four_four_three_three (T : UnitaryTransversal F σ) :
    intersectionNumber (unitaryRel T) 4 4 3 3 = qParam F σ - 1 := by
  have h4le : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  rw [intersectionNumber_eq_valency_of_iff T 4 4 3 3 4 (ptU_ptU_ptV_mem_three T) fun w ↦ ?_,
    valency_unitaryRel_four]
  rw [mem_commonSet_iff, unitaryRel_three, swap_xy_mem_unitaryRel_four_iff,
    swap_yz_mem_unitaryRel_four_iff]
  exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, hw, rfl,
    ((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4le hw).2.2⟩⟩

/-- For every relation index $i \ge 5$, the intersection number $p_{14i}^1$ vanishes. -/
theorem intersectionNumber_unitaryRel_one_four_i_one (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) 1 4 i 1 = 0 :=
  intersectionNumber_eq_zero_of_notMem T 1 4 i 1 (ptU_ptV_ptV_mem_one T) fun _ _ hj hk ↦
    not_mem_four_and_of_five_le T hi ((swap_yz_mem_unitaryRel_four_iff T _ _ _).mp hj) hk

/-- For every relation index $i \ge 5$, the intersection number $p_{1i4}^1$ vanishes. -/
theorem intersectionNumber_unitaryRel_one_i_four_one (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) 1 i 4 1 = 0 :=
  intersectionNumber_eq_zero_of_notMem T 1 i 4 1 (ptU_ptV_ptV_mem_one T) fun _ _ hj hk ↦
    not_mem_four_and_of_five_le T hi ((swap_yz_mem_unitaryRel_four_iff T _ _ _).mpr hk) hj

/-- For every relation index $i \ge 5$, the intersection number $p_{42i}^2$ vanishes. -/
theorem intersectionNumber_unitaryRel_four_two_i_two (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) 4 2 i 2 = 0 :=
  intersectionNumber_eq_zero_of_notMem T 4 2 i 2 (ptU_ptV_ptU_mem_two T) fun _ hw _ hk ↦
    not_mem_four_and_of_five_le T hi ((swap_xz_mem_unitaryRel_four_iff T _ _ _).mp hw) hk

/-- For every relation index $i \ge 5$, the intersection number $p_{i24}^2$ vanishes. -/
theorem intersectionNumber_unitaryRel_i_two_four_two (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) i 2 4 2 = 0 :=
  intersectionNumber_eq_zero_of_notMem T i 2 4 2 (ptU_ptV_ptU_mem_two T) fun _ hw _ hk ↦
    not_mem_four_and_of_five_le T hi ((swap_xz_mem_unitaryRel_four_iff T _ _ _).mpr hk) hw

/-- For every relation index $i \ge 5$, the intersection number $p_{4i3}^3$ vanishes. -/
theorem intersectionNumber_unitaryRel_four_i_three_three (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) 4 i 3 3 = 0 :=
  intersectionNumber_eq_zero_of_notMem T 4 i 3 3 (ptU_ptU_ptV_mem_three T) fun _ hw hj _ ↦
    not_mem_four_and_of_five_le T hi ((swap_xy_mem_unitaryRel_four_iff T _ _ _).mp hw) hj

/-- For every relation index $i \ge 5$, the intersection number $p_{i43}^3$ vanishes. -/
theorem intersectionNumber_unitaryRel_i_four_three_three (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) i 4 3 3 = 0 :=
  intersectionNumber_eq_zero_of_notMem T i 4 3 3 (ptU_ptU_ptV_mem_three T) fun _ hw hj _ ↦
    not_mem_four_and_of_five_le T hi ((swap_xy_mem_unitaryRel_four_iff T _ _ _).mpr hj) hw

/-! ### 3. Degenerate Intersection Numbers $p_{1ji}^1$, $p_{j2i}^2$, and $p_{ji3}^3$ -/

/-- For $i, j \ge 5$, `unitaryRel T j` equals the $U(3, q^2)$-orbit of
$([u], [v], [\sigma(b_i) u + v + c_i w])$ iff $\sigma(b_i)$ and $b_j$ share an
$F_0^\times$-coset. -/
theorem unitaryRel_eq_orbit_conj_iff (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    unitaryRel T j = MulAction.orbit (UnitaryGroup3 F σ)
        (ptU F σ, ptV F σ, ptOmegaPrime (conj_hbc T (toTransversalIdx hi))) ↔
      sameF0Coset σ (σ (T.b (toTransversalIdx hi))) (T.b (toTransversalIdx hj)) := by
  conv_lhs => rw [unitaryRel_of_five_le T hj, eq_comm, MulAction.orbit_eq_iff,
    ← unitaryRel_of_five_le T hj]
  exact ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj (conj_hbc T (toTransversalIdx hi))

/-- Coset formula for $p_{1ji}^1$ ($5 \le i, j$): $q^2 - 1$ if $\sigma(b_i)$ and $b_j$ share an
$F_0^\times$-coset, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_one_j_i_one_of_coset (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) 1 j i 1 =
      @ite _ (sameF0Coset σ (σ (T.b (toTransversalIdx hi))) (T.b (toTransversalIdx hj)))
        (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 := by
  have hi4 : 4 ≤ i.val := by omega
  split_ifs with hcoset
  · rw [intersectionNumber_eq_valency_of_iff T 1 j i 1 i (ptU_ptV_ptV_mem_one T) fun w ↦ ?_,
      valency_unitaryRel_of_five_le T hi]
    rw [mem_commonSet_iff, unitaryRel_one]
    exact ⟨fun h ↦ h.2.2, fun hw ↦ ⟨⟨rfl,
      ((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le hi4 hw).2.1.symm⟩,
      (swap_yz_mem_unitaryRel_of_five_le_iff T hi hj hw).mpr hcoset, hw⟩⟩
  · exact intersectionNumber_eq_zero_of_notMem T 1 j i 1 (ptU_ptV_ptV_mem_one T) fun _ _ hjw hiw ↦
      hcoset ((swap_yz_mem_unitaryRel_of_five_le_iff T hi hj hiw).mp hjw)

/-- Orbit formula for $p_{1ji}^1$ ($5 \le i, j$): $q^2 - 1$ when
$R_j = ([u], [v], [\sigma(b_i) u + v + c_i w])^{U(3, q^2)}$, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_one_j_i_one (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) 1 j i 1 =
      @ite _ (unitaryRel T j = MulAction.orbit (UnitaryGroup3 F σ)
          (ptU F σ, ptV F σ, ptOmegaPrime (conj_hbc T (toTransversalIdx hi))))
        (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 := by
  classical
  rw [intersectionNumber_unitaryRel_one_j_i_one_of_coset T hi hj]
  simp only [unitaryRel_eq_orbit_conj_iff T hi hj]

/-- For $i, j \ge 5$, `unitaryRel T j` equals the $U(3, q^2)$-orbit of
$([u], [v], [b_i^{-1} u + v + (b_i^{-1} c_i) w])$ iff $b_i^{-1}$ and $b_j$ share an
$F_0^\times$-coset. -/
theorem unitaryRel_eq_orbit_inv_iff (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    unitaryRel T j = MulAction.orbit (UnitaryGroup3 F σ)
        (ptU F σ, ptV F σ, ptOmegaPrime (inv_hbc T (toTransversalIdx hi))) ↔
      sameF0Coset σ (T.b (toTransversalIdx hi))⁻¹ (T.b (toTransversalIdx hj)) := by
  conv_lhs => rw [unitaryRel_of_five_le T hj, eq_comm, MulAction.orbit_eq_iff,
    ← unitaryRel_of_five_le T hj]
  exact ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj (inv_hbc T (toTransversalIdx hi))

/-- Coset formula for $p_{j2i}^2$ ($5 \le i, j$): $q^2 - 1$ if $b_i^{-1}$ and $b_j$ share an
$F_0^\times$-coset, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_j_two_i_two_of_coset (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) j 2 i 2 =
      @ite _ (sameF0Coset σ (T.b (toTransversalIdx hi))⁻¹ (T.b (toTransversalIdx hj)))
        (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 := by
  have hi4 : 4 ≤ i.val := by omega
  split_ifs with hcoset
  · rw [intersectionNumber_eq_valency_of_iff T j 2 i 2 i (ptU_ptV_ptU_mem_two T) fun w ↦ ?_,
      valency_unitaryRel_of_five_le T hi]
    rw [mem_commonSet_iff, unitaryRel_two]
    exact ⟨fun h ↦ h.2.2, fun hw ↦ ⟨(swap_xz_mem_unitaryRel_of_five_le_iff T hi hj hw).mpr hcoset,
      ⟨rfl, ((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le hi4 hw).2.2⟩, hw⟩⟩
  · exact intersectionNumber_eq_zero_of_notMem T j 2 i 2 (ptU_ptV_ptU_mem_two T) fun _ hjw _ hiw ↦
      hcoset ((swap_xz_mem_unitaryRel_of_five_le_iff T hi hj hiw).mp hjw)

/-- Orbit formula for $p_{j2i}^2$ ($5 \le i, j$): $q^2 - 1$ when
$R_j = ([u], [v], [b_i^{-1} u + v + (b_i^{-1} c_i) w])^{U(3, q^2)}$, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_j_two_i_two (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) j 2 i 2 =
      @ite _ (unitaryRel T j = MulAction.orbit (UnitaryGroup3 F σ)
          (ptU F σ, ptV F σ, ptOmegaPrime (inv_hbc T (toTransversalIdx hi))))
        (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 := by
  classical
  rw [intersectionNumber_unitaryRel_j_two_i_two_of_coset T hi hj]
  simp only [unitaryRel_eq_orbit_inv_iff T hi hj]

/-- For $i, j \ge 5$, the two-point stabilizer orbits of $[\sigma(b_i) u + v + c_i w]$ and
$[\sigma(b_j^{-1}) u + v + (b_j^{-1} c_j) w]$ coincide iff $\sigma(b_i)$ and $\sigma(b_j^{-1})$
share an $F_0^\times$-coset. -/
theorem orbit_conj_eq_orbit_conjInv_iff (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    MulAction.orbit (unitaryTwoPointStab F σ)
        (ptOmegaPrime (conj_hbc T (toTransversalIdx hi))) =
      MulAction.orbit (unitaryTwoPointStab F σ)
        (ptOmegaPrime (conjInv_hbc T (toTransversalIdx hj))) ↔
      sameF0Coset σ (σ (T.b (toTransversalIdx hi))) (σ ((T.b (toTransversalIdx hj))⁻¹)) := by
  rw [MulAction.orbit_eq_iff, ptOmegaPrime_mem_orbit_iff]

private lemma ptU_mid_ptV_mem_unitaryRel_iff_orbit (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (w : IsotropicCone F σ) :
    (ptU F σ, w, ptV F σ) ∈ unitaryRel T i ↔
      w ∈ MulAction.orbit (unitaryTwoPointStab F σ)
        (ptOmegaPrime (conj_hbc T (toTransversalIdx hi))) := by
  let ti := toTransversalIdx hi
  obtain ⟨t₁, ht₁⟩ := T.hb_cover (σ (T.b ti)) (conj_hb_trace T ti)
  obtain ⟨r, hr, hrt₁⟩ := sameF0Coset_symm ht₁
  have ht₁' : sameF0Coset σ (σ (T.b t₁)) (T.b ti) :=
    ⟨σ r, inF0Units_apply hr, by rw [hrt₁, map_mul, hσ.involutive]⟩
  have horb_eq : unitaryRel T (idxOfFive t₁) = MulAction.orbit (UnitaryGroup3 F σ)
      (ptU F σ, ptV F σ, ptOmegaPrime (conj_hbc T ti)) :=
    (unitaryRel_eq_orbit_conj_iff T hi (five_le_idxOfFive t₁)).mpr (by simpa using ht₁)
  rw [← mem_orbit_triple_iff_mem_orbit_twoPointStab, ← horb_eq]
  exact ⟨fun hw ↦ (swap_yz_mem_unitaryRel_of_five_le_iff T hi (five_le_idxOfFive t₁) hw).mpr
      (by simpa using ht₁),
    fun hw ↦ (swap_yz_mem_unitaryRel_of_five_le_iff T (five_le_idxOfFive t₁) hi hw).mpr
      (by simpa using ht₁')⟩

private lemma left_ptU_ptV_mem_unitaryRel_iff_orbit (T : UnitaryTransversal F σ)
    {j : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) (w : IsotropicCone F σ) :
    (w, ptU F σ, ptV F σ) ∈ unitaryRel T j ↔
      w ∈ MulAction.orbit (unitaryTwoPointStab F σ)
        (ptOmegaPrime (conjInv_hbc T (toTransversalIdx hj))) := by
  let tj := toTransversalIdx hj
  obtain ⟨s, hs⟩ := T.hb_cover ((T.b tj)⁻¹) (inv_hb_trace T tj)
  obtain ⟨r, hr, hrs⟩ := sameF0Coset_symm hs
  have hs' : sameF0Coset σ (T.b s)⁻¹ (T.b tj) :=
    ⟨r⁻¹, inF0Units_inv hr, by rw [hrs, mul_inv, inv_inv]⟩
  have horb_s : MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime (conj_hbc T s)) =
      MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime (conjInv_hbc T tj)) := by
    rw [MulAction.orbit_eq_iff, ptOmegaPrime_mem_orbit_iff]
    exact ⟨σ r, inF0Units_apply hr, by rw [hrs, map_mul]⟩
  have hmid := ptU_mid_ptV_mem_unitaryRel_iff_orbit T (five_le_idxOfFive s) w
  rw [toTransversalIdx_idxOfFive] at hmid
  rw [← horb_s, ← hmid]
  exact ⟨fun hw ↦ (swap_xy_mem_unitaryRel_of_five_le_iff T hj (five_le_idxOfFive s) hw).mpr
      (by simpa using hs),
    fun hw ↦ (swap_xy_mem_unitaryRel_of_five_le_iff T (five_le_idxOfFive s) hj hw).mpr
      (by simpa using hs')⟩

/-- Orbit formula for $p_{ji3}^3$ ($5 \le i, j$): $q^2 - 1$ when the two-point stabilizer orbits
of $[\sigma(b_i) u + v + c_i w]$ and $[\sigma(b_j^{-1}) u + v + (b_j^{-1} c_j) w]$ coincide, and
$0$ otherwise. -/
theorem intersectionNumber_unitaryRel_j_i_three_three (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) j i 3 3 =
      @ite _ (MulAction.orbit (unitaryTwoPointStab F σ)
            (ptOmegaPrime (conj_hbc T (toTransversalIdx hi))) =
          MulAction.orbit (unitaryTwoPointStab F σ)
            (ptOmegaPrime (conjInv_hbc T (toTransversalIdx hj))))
        (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 := by
  classical
  let ti := toTransversalIdx hi
  let orb₁ := MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime (conj_hbc T ti))
  let orb₂ := MulAction.orbit (unitaryTwoPointStab F σ)
    (ptOmegaPrime (conjInv_hbc T (toTransversalIdx hj)))
  change _ = @ite _ (orb₁ = orb₂) (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0
  split_ifs with horb
  · rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard j i 3 3
      (ptU_ptU_ptV_mem_three T)]
    have hiff (w : IsotropicCone F σ) :
        w ∈ commonSet (unitaryRel T) j i 3 (ptU F σ) (ptU F σ) (ptV F σ) ↔ w ∈ orb₁ := by
      rw [mem_commonSet_iff, ptU_mid_ptV_mem_unitaryRel_iff_orbit T hi,
        left_ptU_ptV_mem_unitaryRel_iff_orbit T hj, unitaryRel_three]
      change (w ∈ orb₂ ∧ w ∈ orb₁ ∧ (ptU F σ = ptU F σ ∧ ptU F σ ≠ w)) ↔ w ∈ orb₁
      rw [← horb]; refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, hw, rfl, ?_⟩⟩
      obtain ⟨g, rfl⟩ := hw
      have hmem := smul_mem_omegaPrime g.2
        (ptOmegaPrime_mem_omegaPrime (conj_hb_trace T ti) (conj_hbc T ti))
      exact fun heq ↦ ptU_notMem_omegaPrime F σ (heq ▸ hmem)
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact natCard_orbit_ptOmegaPrime (conj_hb_trace T ti) (conj_hbc T ti)
  · exact intersectionNumber_eq_zero_of_notMem T j i 3 3 (ptU_ptU_ptV_mem_three T)
      fun w hwj hwi _ ↦ horb <|
        (MulAction.orbit_eq_iff.mpr ((ptU_mid_ptV_mem_unitaryRel_iff_orbit T hi w).mp hwi)).symm
          |>.trans (MulAction.orbit_eq_iff.mpr
            ((left_ptU_ptV_mem_unitaryRel_iff_orbit T hj w).mp hwj))

/-- Coset formula for $p_{ji3}^3$ ($5 \le i, j$): $q^2 - 1$ if $\sigma(b_i)$ and
$\sigma(b_j^{-1})$ share an $F_0^\times$-coset, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_j_i_three_three_of_coset (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) j i 3 3 =
      @ite _ (sameF0Coset σ (σ (T.b (toTransversalIdx hi))) (σ ((T.b (toTransversalIdx hj))⁻¹)))
        (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 := by
  classical
  rw [intersectionNumber_unitaryRel_j_i_three_three T hi hj]
  simp only [orbit_conj_eq_orbit_conjInv_iff T hi hj]

/-! ### 4. Intersection Numbers $p_{444}^4$ and Vanishing $R_4$-Fiber Parameters -/

omit [Finite F] hσ in
private lemma tripleKappa_vecU_vecOmegaPrime_vecOmega0 (a b c : F) :
    tripleKappa σ (vecU F) (b • vecU F + vecV F + c • vecW F) (a • vecU F + vecV F) =
      σ b + a := by
  simp only [tripleKappa_def, hermitianForm_def, Pi.add_apply, Pi.smul_apply, vecU_zero, vecU_one,
    vecU_two, vecV_zero, vecV_one, vecV_two, vecW_zero, vecW_one, vecW_two, smul_eq_mul, map_zero,
    map_one, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]; ring

omit [Finite F] hσ in
private lemma tripleKappa_vecOmegaPrime_vecV_vecOmega0 (a b c : F) :
    tripleKappa σ (b • vecU F + vecV F + c • vecW F) (vecV F) (a • vecU F + vecV F) =
      a / ((σ b + a) * b) := by
  simp only [tripleKappa_def, hermitianForm_def, Pi.add_apply, Pi.smul_apply, vecU_zero, vecU_one,
    vecU_two, vecV_zero, vecV_one, vecV_two, vecW_zero, vecW_one, vecW_two, smul_eq_mul, map_zero,
    map_one, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]; congr 1; ring

private lemma ptU_ptV_ptOmega0_mem_four (T : UnitaryTransversal F σ) :
    (ptU F σ, ptV F σ, ptOmega0 T.ha_ne T.ha_trace) ∈ unitaryRel T 4 :=
  (ptU_ptV_mem_unitaryRel_four_iff T _).mpr (ptOmega0_mem_omega0 T.ha_ne T.ha_trace)

private lemma ptU_omega0_ptOmega0_mem_four (T : UnitaryTransversal F σ) {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) {w : IsotropicCone F σ} (hw : w ∈ omega0 F σ)
    (hne : w ≠ ptOmega0 ha0 ha) : (ptU F σ, w, ptOmega0 ha0 ha) ∈ unitaryRel T 4 := by
  obtain ⟨d, hd0, hd, rfl⟩ := mem_omega0_iff.mp hw
  have hdist := And.intro (ptOmega0_ne_ptU hd0 hd).symm
    (And.intro hne (ptOmega0_ne_ptU ha0 ha).symm)
  rw [ptU_eq_lineMk', ptOmega0_def hd0 hd, ptOmega0_def ha0 ha] at hdist ⊢
  refine (mem_unitaryRel_four_iff_tripleKappa T (vecU_ne_zero F) (vecOmega0_ne_zero d)
    (vecOmega0_ne_zero a) (hermitianForm_vecU_vecU σ) (hermitianForm_vecOmega0 hd)
    (hermitianForm_vecOmega0 ha)).mpr ⟨hdist.1, hdist.2.1, hdist.2.2, ?_⟩
  have hκ : tripleKappa σ (vecU F) (d • vecU F + vecV F) (a • vecU F + vecV F) = σ d + a := by
    simpa using tripleKappa_vecU_vecOmegaPrime_vecOmega0 (σ := σ) a d 0
  rw [hκ, map_add, hσ.involutive d]; linear_combination ha + hd

private lemma omega0_ptV_ptOmega0_mem_four (T : UnitaryTransversal F σ) {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) {w : IsotropicCone F σ} (hw : w ∈ omega0 F σ)
    (hne : w ≠ ptOmega0 ha0 ha) : (w, ptV F σ, ptOmega0 ha0 ha) ∈ unitaryRel T 4 := by
  obtain ⟨d, hd0, hd, rfl⟩ := mem_omega0_iff.mp hw
  have hdist := And.intro (ptOmega0_ne_ptV hd0 hd) (And.intro (ptOmega0_ne_ptV ha0 ha).symm hne)
  rw [ptV_eq_lineMk', ptOmega0_def hd0 hd, ptOmega0_def ha0 ha] at hdist ⊢
  refine (mem_unitaryRel_four_iff_tripleKappa T (vecOmega0_ne_zero d) (vecV_ne_zero F)
    (vecOmega0_ne_zero a) (hermitianForm_vecOmega0 hd) (hermitianForm_vecV_vecV σ)
    (hermitianForm_vecOmega0 ha)).mpr ⟨hdist.1, hdist.2.1, hdist.2.2, ?_⟩
  have hκ : tripleKappa σ (d • vecU F + vecV F) (vecV F) (a • vecU F + vecV F) =
      a / ((σ d + a) * d) := by
    simpa using tripleKappa_vecOmegaPrime_vecV_vecOmega0 (σ := σ) a d 0
  rw [hκ, map_div₀, map_mul, map_add, hσ.involutive d, eq_neg_of_add_eq_zero_right ha,
    eq_neg_of_add_eq_zero_right hd, show (d + -a) * -d = (-d + a) * d by ring]; ring

/-- The intersection number $p_{444}^4$ of `unitaryRel T` equals $q - 2$. -/
theorem intersectionNumber_unitaryRel_four_four_four_four (T : UnitaryTransversal F σ) :
    intersectionNumber (unitaryRel T) 4 4 4 4 = qParam F σ - 2 := by
  classical
  let z₀ : IsotropicCone F σ := ptOmega0 T.ha_ne T.ha_trace
  have h4le : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard 4 4 4 4
    (ptU_ptV_ptOmega0_mem_four T)]
  have hiff (w : IsotropicCone F σ) :
      w ∈ commonSet (unitaryRel T) 4 4 4 (ptU F σ) (ptV F σ) z₀ ↔ w ∈ omega0 F σ ∧ w ≠ z₀ := by
    rw [mem_commonSet_iff, ptU_ptV_mem_unitaryRel_four_iff]
    exact ⟨fun ⟨_, hwz, hw0⟩ ↦
      ⟨hw0, ((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4le hwz).2.1⟩,
      fun ⟨hw0, hne⟩ ↦ ⟨omega0_ptV_ptOmega0_mem_four T T.ha_ne T.ha_trace hw0 hne,
        ptU_omega0_ptOmega0_mem_four T T.ha_ne T.ha_trace hw0 hne, hw0⟩⟩
  let q₀ : omega0 F σ := ⟨z₀, ptOmega0_mem_omega0 T.ha_ne T.ha_trace⟩
  have e : {w : IsotropicCone F σ // w ∈ omega0 F σ ∧ w ≠ z₀} ≃ {x : omega0 F σ // x ≠ q₀} :=
    ⟨fun ⟨w, hw0, hne⟩ ↦ ⟨⟨w, hw0⟩, fun h ↦ hne (congrArg Subtype.val h)⟩,
     fun ⟨x, hne⟩ ↦ ⟨x.1, x.2, fun h ↦ hne (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsplit : Nat.card (omega0 F σ) = 1 + Nat.card {x : omega0 F σ // x ≠ q₀} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun x : omega0 F σ ↦ x = q₀)), Nat.card_sum]
    let _ : Unique {x : omega0 F σ // x = q₀} := ⟨⟨q₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    rw [Nat.card_unique]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_congr e]
  rw [natCard_omega0 F σ] at hsplit; omega

private lemma ptU_ptOmegaPrime_ptOmega0_notMem_four (T : UnitaryTransversal F σ) {a b c : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) :
    (ptU F σ, ptOmegaPrime hbc, ptOmega0 ha0 ha) ∉ unitaryRel T 4 := fun h4 ↦ by
  rw [ptU_eq_lineMk', ptOmegaPrime_def, ptOmega0_def] at h4
  obtain ⟨_, _, _, htr⟩ :=
    (mem_unitaryRel_four_iff_tripleKappa T (vecU_ne_zero F) (vecOmegaPrime_ne_zero b c)
      (vecOmega0_ne_zero a) (hermitianForm_vecU_vecU σ) (hermitianForm_vecOmegaPrime hbc)
      (hermitianForm_vecOmega0 ha)).mp h4
  rw [tripleKappa_vecU_vecOmegaPrime_vecOmega0, map_add, hσ.involutive b] at htr
  exact hb (by linear_combination htr - ha)

private lemma map_add_traceZero_ne_zero {a b : F} (ha : a + σ a = 0) (hb : b + σ b ≠ 0) :
    σ b + a ≠ 0 := fun h0 ↦ hb <| by
  have hσ0 : b + σ a = 0 := by simpa [map_add, hσ.involutive b] using congrArg σ h0
  linear_combination h0 + hσ0 - ha

private lemma ptOmegaPrime_ptV_ptOmega0_notMem_four (T : UnitaryTransversal F σ) {a b c : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) :
    (ptOmegaPrime hbc, ptV F σ, ptOmega0 ha0 ha) ∉ unitaryRel T 4 := fun h4 ↦ by
  rw [ptV_eq_lineMk', ptOmegaPrime_def, ptOmega0_def] at h4
  obtain ⟨_, _, _, htr⟩ :=
    (mem_unitaryRel_four_iff_tripleKappa T (vecOmegaPrime_ne_zero b c) (vecV_ne_zero F)
      (vecOmega0_ne_zero a) (hermitianForm_vecOmegaPrime hbc) (hermitianForm_vecV_vecV σ)
      (hermitianForm_vecOmega0 ha)).mp h4
  rw [tripleKappa_vecOmegaPrime_vecV_vecOmega0, map_div₀, map_mul, map_add, hσ.involutive b,
    eq_neg_of_add_eq_zero_right ha] at htr
  have hD₁ : (σ b + a) * b ≠ 0 :=
    mul_ne_zero (map_add_traceZero_ne_zero ha hb) (ne_zero_of_add_map_ne_zero hb)
  have hD₂ : (b + -a) * σ b ≠ 0 := by
    have hm : σ ((σ b + a) * b) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hD₁
    rwa [map_mul, map_add, hσ.involutive b, eq_neg_of_add_eq_zero_right ha] at hm
  rw [div_add_div a (-a) hD₁ hD₂, div_eq_zero_iff] at htr
  have hnum := htr.resolve_right (mul_ne_zero hD₁ hD₂)
  exact mul_ne_zero (mul_ne_zero ha0 ha0) hb (by linear_combination -hnum)

/-- For every relation index $i \ge 5$, the intersection number $p_{i44}^4$ vanishes. -/
theorem intersectionNumber_unitaryRel_i_four_four_four (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    intersectionNumber (unitaryRel T) i 4 4 4 = 0 := by
  have h4 : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  exact intersectionNumber_eq_zero_of_notMem T i 4 4 4 (ptU_ptV_ptOmega0_mem_four T)
    fun w hwi hwj hwk ↦ not_mem_four_and_of_five_le T hi (omega0_ptV_ptOmega0_mem_four T T.ha_ne
      T.ha_trace ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hwk)
      (((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4 hwj).2.1)) hwi

/-- For every relation index $j \ge 5$, the intersection number $p_{4j4}^4$ vanishes. -/
theorem intersectionNumber_unitaryRel_four_j_four_four (T : UnitaryTransversal F σ)
    {j : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) 4 j 4 4 = 0 := by
  have h4 : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  exact intersectionNumber_eq_zero_of_notMem T 4 j 4 4 (ptU_ptV_ptOmega0_mem_four T)
    fun w hwi hwj hwk ↦ not_mem_four_and_of_five_le T hj (ptU_omega0_ptOmega0_mem_four T T.ha_ne
      T.ha_trace ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hwk)
      (((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4 hwi).2.2)) hwj

/-- For all relation indices $i, j \ge 5$, the intersection number $p_{ij4}^4$ vanishes. -/
theorem intersectionNumber_unitaryRel_i_j_four_four (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    intersectionNumber (unitaryRel T) i j 4 4 = 0 := by
  have hj4 : 4 ≤ j.val := by omega
  exact intersectionNumber_eq_zero_of_notMem T i j 4 4 (ptU_ptV_ptOmega0_mem_four T)
    fun w hwi hwj hwk ↦ not_mem_four_and_of_five_le T hi (omega0_ptV_ptOmega0_mem_four T T.ha_ne
      T.ha_trace ((ptU_ptV_mem_unitaryRel_four_iff T w).mp hwk)
      (((isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le hj4 hwj).2.1)) hwi

/-- For every relation index $k \ge 5$, the intersection number $p_{44k}^4$ vanishes. -/
theorem intersectionNumber_unitaryRel_four_four_k_four (T : UnitaryTransversal F σ)
    {k : Fin (qParam F σ + 4 + 1)} (hk : 5 ≤ k.val) :
    intersectionNumber (unitaryRel T) 4 4 k 4 = 0 :=
  intersectionNumber_eq_zero_of_notMem T 4 4 k 4 (ptU_ptV_ptOmega0_mem_four T) fun w _ hwj hwk ↦
    let ⟨_, _, hb, hbc, heq, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hwk
    ptU_ptOmegaPrime_ptOmega0_notMem_four T T.ha_ne T.ha_trace hb hbc (heq ▸ hwj)

/-- For all relation indices $i, k \ge 5$, the intersection number $p_{i4k}^4$ vanishes. -/
theorem intersectionNumber_unitaryRel_i_four_k_four (T : UnitaryTransversal F σ)
    {i k : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hk : 5 ≤ k.val) :
    intersectionNumber (unitaryRel T) i 4 k 4 = 0 :=
  have _ := hi
  intersectionNumber_eq_zero_of_notMem T i 4 k 4 (ptU_ptV_ptOmega0_mem_four T) fun w _ hwj hwk ↦
    let ⟨_, _, hb, hbc, heq, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hwk
    ptU_ptOmegaPrime_ptOmega0_notMem_four T T.ha_ne T.ha_trace hb hbc (heq ▸ hwj)

/-- For all relation indices $j, k \ge 5$, the intersection number $p_{4jk}^4$ vanishes. -/
theorem intersectionNumber_unitaryRel_four_j_k_four (T : UnitaryTransversal F σ)
    {j k : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) (hk : 5 ≤ k.val) :
    intersectionNumber (unitaryRel T) 4 j k 4 = 0 :=
  have _ := hj
  intersectionNumber_eq_zero_of_notMem T 4 j k 4 (ptU_ptV_ptOmega0_mem_four T) fun w hwi _ hwk ↦
    let ⟨_, _, hb, hbc, heq, _⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hwk
    ptOmegaPrime_ptV_ptOmega0_notMem_four T T.ha_ne T.ha_trace hb hbc (heq ▸ hwi)

/-! ### 5. Intersection Number $p_{ijk}^4$ for $5 \le i, j, k$ -/

omit [Finite F] hσ in
/-- Vector-level unitary-action characterization of membership in `unitaryRel T i` ($i \ge 5$):
$([x], [y], [z]) \in R_i$ holds iff some $g \in U(3, q^2)$ and nonzero scalars $r, s, t \in F$
send $(u, v, b_i u + v + c_i w)$ to $(r x, s y, t z)$. -/
theorem mem_unitaryRel_of_five_le_iff_exists_unitary_mulVec (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) {x y z : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hx_iso : hermitianForm σ x x = 0)
    (hy_iso : hermitianForm σ y y = 0) (hz_iso : hermitianForm σ z z = 0) :
    (lineMk hx hx_iso, lineMk hy hy_iso, lineMk hz hz_iso) ∈ unitaryRel T i ↔
      ∃ (g : UnitaryGroup3 F σ) (r s t : F), r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧
        g.1.1 *ᵥ vecU F = r • x ∧ g.1.1 *ᵥ vecV F = s • y ∧
        g.1.1 *ᵥ (T.b (toTransversalIdx hi) • vecU F + vecV F +
          T.c (toTransversalIdx hi) • vecW F) = t • z := by
  let ti := toTransversalIdx hi
  rw [unitaryRel_of_five_le T hi, MulAction.mem_orbit_iff]
  simp only [smul_triple, Prod.mk.injEq, ptU_eq_lineMk', ptV_eq_lineMk',
    ptOmegaPrime_def (T.hbc ti), smul_lineMk, lineMk_eq_lineMk_iff]
  refine ⟨fun ⟨g, ⟨ru, hru⟩, ⟨sv, hsv⟩, ⟨tw, htw⟩⟩ ↦
      ⟨g, ru, sv, tw, ru.ne_zero, sv.ne_zero, tw.ne_zero, hru.symm, hsv.symm, htw.symm⟩,
    fun ⟨g, r, s, t, hr, hs, ht, hru, hsv, htw⟩ ↦
      ⟨g, ⟨Units.mk0 r hr, hru.symm⟩, ⟨Units.mk0 s hs, hsv.symm⟩, ⟨Units.mk0 t ht, htw.symm⟩⟩⟩

/-- Equivalence between the scalar-equation system
$0 = \sigma(s_1) r_1 - 1 = s_1 - t_1 = c \sigma(c) s_1 + b_j r_1 + b s_1 - a t_1$
($r_1, s_1, t_1 \in F^\times$) and $b_j (\sigma(b) + a)^{-1} \in F_0^\times$ when
$b + \sigma(b) + c \sigma(c) = 0$ and $\sigma(b) + a \ne 0$. -/
theorem exists_scalars_mul_inv_add_iff_inF0Units {a b c bj : F}
    (hbc : b + σ b + c * σ c = 0) (hba : σ b + a ≠ 0) :
    (∃ r₁ s₁ t₁ : F, r₁ ≠ 0 ∧ s₁ ≠ 0 ∧ t₁ ≠ 0 ∧ σ s₁ * r₁ - 1 = 0 ∧ s₁ - t₁ = 0 ∧
        c * σ c * s₁ + bj * r₁ + b * s₁ - a * t₁ = 0) ↔
      inF0Units σ (bj * (σ b + a)⁻¹) := by
  constructor
  · rintro ⟨r₁, s₁, t₁, _, hs₁, _, hsr, hst, heq⟩
    have hbj : bj = s₁ * σ s₁ * (σ b + a) := by
      linear_combination σ s₁ * heq - (σ s₁ * s₁) * hbc - bj * hsr - (σ s₁ * a) * hst
    rw [hbj, mul_inv_cancel_right₀ hba]; exact relNorm_mem_inF0Units hσ.involutive hs₁
  · intro hin
    obtain ⟨s₁, hs₁, hs_eq⟩ := (inF0Units_iff_exists_mul_map (σ := σ)).mp hin
    have hσs₁ : σ s₁ ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs₁
    have hbj : bj = s₁ * σ s₁ * (σ b + a) := by
      rw [← inv_mul_cancel_right₀ hba bj, hs_eq]
    refine ⟨(σ s₁)⁻¹, s₁, s₁, inv_ne_zero hσs₁, hs₁, hs₁, ?_, sub_self s₁, ?_⟩
    · rw [mul_inv_cancel₀ hσs₁, sub_self]
    · rw [hbj, mul_assoc (s₁ * σ s₁), mul_comm (σ b + a), ← mul_assoc,
        mul_assoc s₁ (σ s₁) (σ s₁)⁻¹, mul_inv_cancel₀ hσs₁, mul_one]
      linear_combination s₁ * hbc

/-- For $j \ge 5$, $a \ne 0$ with $a + \sigma(a) = 0$, and $[b u + v + c w] \in \Omega'$, the
triple $([u], [b u + v + c w], [a u + v])$ lies in `unitaryRel T j` iff
$b_j (\sigma(b) + a)^{-1} \in F_0^\times$. -/
theorem ptU_ptOmegaPrime_ptOmega0_mem_unitaryRel_iff (T : UnitaryTransversal F σ)
    {j : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val) {a b c : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) :
    (ptU F σ, ptOmegaPrime hbc, ptOmega0 ha0 ha) ∈ unitaryRel T j ↔
      inF0Units σ (T.b (toTransversalIdx hj) * (σ b + a)⁻¹) := by
  have hba : σ b + a ≠ 0 := map_add_traceZero_ne_zero ha hb
  have hdist := And.intro (ptOmegaPrime_ne_ptU hbc).symm
    (And.intro (ptOmegaPrime_ne_ptOmega0 ha0 ha hb hbc) (ptOmega0_ne_ptU ha0 ha).symm)
  rw [ptU_eq_lineMk', ptOmegaPrime_def, ptOmega0_def] at hdist ⊢
  rw [mem_unitaryRel_of_five_le_iff_tripleKappa T hj (vecU_ne_zero F) (vecOmegaPrime_ne_zero b c)
    (vecOmega0_ne_zero a) (hermitianForm_vecU_vecU σ) (hermitianForm_vecOmegaPrime hbc)
    (hermitianForm_vecOmega0 ha), tripleKappa_vecU_vecOmegaPrime_vecOmega0, ← div_eq_mul_inv]
  exact ⟨fun ⟨_, _, _, hcos⟩ ↦ (sameF0Coset_iff_div hba).mp (sameF0Coset_symm hcos),
    fun hin ↦
      ⟨hdist.1, hdist.2.1, hdist.2.2, sameF0Coset_symm ((sameF0Coset_iff_div hba).mpr hin)⟩⟩

/-- For $i \ge 5$, $a \ne 0$ with $a + \sigma(a) = 0$, and $[b u + v + c w] \in \Omega'$, the
triple $([b u + v + c w], [v], [a u + v])$ lies in `unitaryRel T i` iff
$b_i b (\sigma(b) + a) a^{-1} \in F_0^\times$. -/
theorem ptOmegaPrime_ptV_ptOmega0_mem_unitaryRel_iff (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) {a b c : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) :
    (ptOmegaPrime hbc, ptV F σ, ptOmega0 ha0 ha) ∈ unitaryRel T i ↔
      inF0Units σ (T.b (toTransversalIdx hi) * b * (σ b + a) * a⁻¹) := by
  have hb0 : b ≠ 0 := ne_zero_of_add_map_ne_zero hb
  have hba : σ b + a ≠ 0 := map_add_traceZero_ne_zero ha hb
  have hκ0 : a / ((σ b + a) * b) ≠ 0 := div_ne_zero ha0 (mul_ne_zero hba hb0)
  have hdiv : T.b (toTransversalIdx hi) / (a / ((σ b + a) * b)) =
      T.b (toTransversalIdx hi) * b * (σ b + a) * a⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
  have hdist := And.intro (ptOmegaPrime_ne_ptV hb hbc)
    (And.intro (ptOmega0_ne_ptV ha0 ha).symm (ptOmegaPrime_ne_ptOmega0 ha0 ha hb hbc))
  rw [ptV_eq_lineMk', ptOmegaPrime_def, ptOmega0_def] at hdist ⊢
  rw [mem_unitaryRel_of_five_le_iff_tripleKappa T hi (vecOmegaPrime_ne_zero b c) (vecV_ne_zero F)
    (vecOmega0_ne_zero a) (hermitianForm_vecOmegaPrime hbc) (hermitianForm_vecV_vecV σ)
    (hermitianForm_vecOmega0 ha), tripleKappa_vecOmegaPrime_vecV_vecOmega0, ← hdiv]
  exact ⟨fun ⟨_, _, _, hcos⟩ ↦ (sameF0Coset_iff_div hκ0).mp (sameF0Coset_symm hcos),
    fun hin ↦
      ⟨hdist.1, hdist.2.1, hdist.2.2, sameF0Coset_symm ((sameF0Coset_iff_div hκ0).mpr hin)⟩⟩

/-- Uniqueness of the $F_0^\times$-coset scalar in the $R_4$-fiber count: if $a \ne 0$ satisfies
$a + \sigma(a) = 0$, $b + \sigma(b) \ne 0$, $y \in F_0^\times$, and both
$b_i b (\sigma(b) + a) a^{-1}$ and $b_i (b y) (\sigma(b y) + a) a^{-1}$ belong to $F_0^\times$,
then $y = 1$. -/
theorem eq_one_of_inF0Units_mul_traceZero {a b bi y : F} (ha0 : a ≠ 0) (ha : a + σ a = 0)
    (hb : b + σ b ≠ 0) (hy : inF0Units σ y)
    (hu₁ : inF0Units σ (bi * b * (σ b + a) * a⁻¹))
    (hu₂ : inF0Units σ (bi * (b * y) * (σ (b * y) + a) * a⁻¹)) : y = 1 := by
  let z : F := (bi * b * (σ b + a) * a⁻¹) / (bi * (b * y) * (σ (b * y) + a) * a⁻¹)
  have hz : inF0Units σ z := inF0Units_div hu₁ hu₂
  have hbi_b_a : bi * b * a⁻¹ ≠ 0 := fun h0 ↦ hu₁.1 <| by
    rw [show bi * b * (σ b + a) * a⁻¹ = bi * b * a⁻¹ * (σ b + a) by ring, h0, zero_mul]
  have hz_mul : z * (bi * (b * y) * (σ (b * y) + a) * a⁻¹) = bi * b * (σ b + a) * a⁻¹ :=
    div_mul_cancel₀ _ hu₂.1
  rw [map_mul, hy.2] at hz_mul
  have hcancel : z * (y * (σ b * y + a)) = σ b + a :=
    mul_left_cancel₀ hbi_b_a (by linear_combination hz_mul)
  have heq1 : (z * y - 1) * a = (1 - z * y ^ 2) * σ b := by linear_combination hcancel
  have heq2 : (z * y - 1) * (-a) = (1 - z * y ^ 2) * b := by
    simpa only [map_mul, map_sub, map_one, map_pow, hz.2, hy.2, hσ.involutive b,
      eq_neg_of_add_eq_zero_right ha] using congrArg σ heq1
  have hzy2 : 1 - z * y ^ 2 = 0 :=
    (mul_eq_zero.mp (show (1 - z * y ^ 2) * (b + σ b) = 0 by linear_combination -heq1 - heq2))
      |>.resolve_right hb
  have hzy1 : z * y - 1 = 0 :=
    (mul_eq_zero.mp (by rw [heq1, hzy2, zero_mul] : (z * y - 1) * a = 0)).resolve_right ha0
  exact sub_eq_zero.mp (show y - 1 = 0 by linear_combination -hzy2 - y * hzy1)

/-- General trace-zero parameter formula for $p_{ijk}^4$ ($5 \le i, j, k$): for any $a \ne 0$ with
$a + \sigma(a) = 0$, $p_{ijk}^4$ equals $q + 1$ when some $([u], [v], [b u + v + c w]) \in R_k$
satisfies $b_j (\sigma(b) + a)^{-1} \in F_0^\times$ and
$b_i b (\sigma(b) + a) a^{-1} \in F_0^\times$, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_i_j_k_four_of_traceZero (T : UnitaryTransversal F σ)
    {i j k : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hk : 5 ≤ k.val)
    {a : F} (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    intersectionNumber (unitaryRel T) i j k 4 =
      @ite _ (∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ b + a)⁻¹) ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * (σ b + a) * a⁻¹))
        (Classical.propDecidable _) (qParam F σ + 1) 0 := by
  let z₀ : IsotropicCone F σ := ptOmega0 ha0 ha
  have hz₀ : (ptU F σ, ptV F σ, z₀) ∈ unitaryRel T 4 :=
    (ptU_ptV_mem_unitaryRel_four_iff T z₀).mpr (ptOmega0_mem_omega0 ha0 ha)
  rw [(isTripleAssociationScheme_unitaryRel T).intersectionNumber_eq_natCard i j k 4 hz₀]
  have hmem_iff (w : IsotropicCone F σ) :
      w ∈ commonSet (unitaryRel T) i j k (ptU F σ) (ptV F σ) z₀ ↔
        ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          w = ptOmegaPrime hbc ∧ (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ b + a)⁻¹) ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * (σ b + a) * a⁻¹) := by
    rw [mem_commonSet_iff]
    refine ⟨fun ⟨hwi, hwj, hwk⟩ ↦ ?_, fun ⟨b, c, hbc, heq, hwk, hin_j, hin_i⟩ ↦ ?_⟩
    · obtain ⟨b, c, hb, hbc, rfl, hcos⟩ := (ptU_ptV_mem_unitaryRel_of_five_le_iff T hk w).mp hwk
      exact ⟨b, c, hbc, rfl,
        (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc).mpr hcos,
        (ptU_ptOmegaPrime_ptOmega0_mem_unitaryRel_iff T hj ha0 ha hb hbc).mp hwj,
        (ptOmegaPrime_ptV_ptOmega0_mem_unitaryRel_iff T hi ha0 ha hb hbc).mp hwi⟩
    · subst heq
      have hcos := (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc).mp hwk
      have hb := (add_map_ne_zero_iff_of_sameF0Coset hcos).mpr (T.hb_trace (toTransversalIdx hk))
      exact ⟨(ptOmegaPrime_ptV_ptOmega0_mem_unitaryRel_iff T hi ha0 ha hb hbc).mpr hin_i,
        (ptU_ptOmegaPrime_ptOmega0_mem_unitaryRel_iff T hj ha0 ha hb hbc).mpr hin_j, hwk⟩
  split_ifs with hex
  · obtain ⟨b₀, c₀, hbc₀, hwk₀, hin_j₀, hin_i₀⟩ := hex
    have hcos₀ := (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbc₀).mp hwk₀
    have hb₀ := (add_map_ne_zero_iff_of_sameF0Coset hcos₀).mpr (T.hb_trace (toTransversalIdx hk))
    let f : {e : F // b₀ + σ b₀ + e * σ e = 0} →
        commonSet (unitaryRel T) i j k (ptU F σ) (ptV F σ) z₀ :=
      fun ⟨e, hbe⟩ ↦ ⟨ptOmegaPrime hbe, (hmem_iff _).mpr ⟨b₀, e, hbe, rfl,
        (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hbe).mpr hcos₀, hin_j₀, hin_i₀⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ heq ↦ Subtype.ext
          ((ptOmegaPrime_eq_ptOmegaPrime_iff h₁ h₂).mp (congrArg Subtype.val heq)).2,
        fun ⟨w, hw⟩ ↦ ?_⟩
      obtain ⟨d, e, hde, rfl, hwk_d, _, hin_id⟩ := (hmem_iff w).mp hw
      have hcos_d := (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hk hde).mp hwk_d
      obtain ⟨y, hy, hd_eq⟩ := sameF0Coset_trans hcos_d (sameF0Coset_symm hcos₀)
      have hd_mul : d = b₀ * y := by rw [hd_eq, mul_comm]
      have hy1 : y = 1 := eq_one_of_inF0Units_mul_traceZero ha0 ha hb₀ hy hin_i₀ (hd_mul ▸ hin_id)
      have hd_b₀ : d = b₀ := by rw [hd_mul, hy1, mul_one]
      subst hd_b₀; exact ⟨⟨e, hde⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), natCard_norm_eq_neg_trace hb₀]
  · refine natCard_eq_zero_of_forall_notMem fun w hw ↦ hex ?_
    obtain ⟨b, c, hbc, _, hwk, hin_j, hin_i⟩ := (hmem_iff w).mp hw
    exact ⟨b, c, hbc, hwk, hin_j, hin_i⟩

/-- Formula for $p_{ijk}^4$ ($5 \le i, j, k$) using `T.a`: $p_{ijk}^4 = q + 1$ if some
$([u], [v], [b u + v + c w]) \in R_k$ satisfies $b_j (\sigma(b) + a)^{-1} \in F_0^\times$ and
$b_i b (\sigma(b) + a) a^{-1} \in F_0^\times$, and $0$ otherwise. -/
theorem intersectionNumber_unitaryRel_i_j_k_four (T : UnitaryTransversal F σ)
    {i j k : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) (hk : 5 ≤ k.val) :
    intersectionNumber (unitaryRel T) i j k 4 =
      @ite _ (∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
          (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
            inF0Units σ (T.b (toTransversalIdx hj) * (σ b + T.a)⁻¹) ∧
            inF0Units σ (T.b (toTransversalIdx hi) * b * (σ b + T.a) * T.a⁻¹))
        (Classical.propDecidable _) (qParam F σ + 1) 0 :=
  intersectionNumber_unitaryRel_i_j_k_four_of_traceZero T hi hj hk T.ha_ne T.ha_trace

end Papers.arxiv_2511_01604
