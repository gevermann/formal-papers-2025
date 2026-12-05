module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FourierEnergyBound
public import PaperLib.Combinatorics.Additive.Kneser
public import Papers.arxiv_2505_07378.Defs
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Computability.Primrec.List

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Linear-Form Systems, Quantum Densities, and the Pinpointing Gadget

Formalization of Section 1 (subset-density and additive-energy polynomial inequalities, systems of
linear forms, formal products / quantum systems, and Examples (i)–(iii)) and Section 2.1 (signed
linear-form systems, primitive recursive inclusion–exclusion compilation, conditional slice
densities, anchor gluing, and the pinpointing gadget Lemma 4 with its product-group coset
specialization) of Yaqiao Li, *Undecidability of Polynomial Inequalities in Subset Densities and
Additive Energies* (`arXiv:2505.07378v1`). Core types and basic algebraic operations are imported
from `Papers.arxiv_2505_07378.Defs`. All declarations are proved unconditionally under standard
Lean axioms.

## Main declarations

* `doublingRatio`, `card_sq_le_addEnergy`, `addEnergy_le_card_pow_three`,
  `subsetDensity_kneser_nonneg`, `subsetDensity_plunneckeRuzsa_nonneg`,
  `sum_addConvolution_self_eq_sq`, `sum_addConvolution_self_sq_eq_addEnergy`,
  `inv_doublingRatio_le_addEnergy_div_card_pow_three`,
  `normAddEnergy_mul_subsetDensity_add_sub_pow_four_nonneg`: Section 1 inequalities.
* `LinearForm.pinpointFormNeg`, `LinearForm.pinpointFormDiff`, `LinearForm.pinpointCoordForm`.
* `LinearFormSystem.density`, `LinearFormSystem.singletonIdSystem`,
  `LinearFormSystem.density_singletonIdSystem`, `LinearFormSystem.sumTripleSystem`,
  `LinearFormSystem.density_sumTripleSystem`, `LinearFormSystem.additiveQuadrupleSystem`,
  `LinearFormSystem.density_additiveQuadrupleSystem`.
* `QuantumLinearForm.density`, `QuantumLinearForm.density_append`.
* `SignedLinearFormSystem.exists_holdsIn_nontrivial`, `SignedLinearFormSystem.density`,
  `SignedLinearFormSystem.density_eq_sum_powerset`, `SignedLinearFormSystem.expandSignedList`,
  `SignedLinearFormSystem.primrec₂_expandSignedList`,
  `SignedLinearFormSystem.sum_map_expandSignedList_density`, `SignedLinearFormSystem.sliceDensity`,
  `SignedLinearFormSystem.density_eq_sum_sliceDensity_div`, `SignedLinearFormSystem.glueAnchor`,
  `SignedLinearFormSystem.sliceDensity_glueAnchor`.
* `SignedLinearFormSystem.pinpointSystemL`, `SignedLinearFormSystem.pinpointSystemM`,
  `SignedLinearFormSystem.pinpointSystemSubst`, `SignedLinearFormSystem.pinpointTargetSet`,
  `SignedLinearFormSystem.pinpoint_L_eq_smul`,
  `SignedLinearFormSystem.pinpoint_L_ne_zero_of_isPrimePow`,
  `SignedLinearFormSystem.exists_pinpoint_L_zero_coord_five`,
  `SignedLinearFormSystem.exists_pinpoint_L_zero_coord_nine`,
  `SignedLinearFormSystem.pinpoint_M_eq`, `SignedLinearFormSystem.productPinpointSet`,
  `SignedLinearFormSystem.holdsIn_pinpointSystemM_productPinpointSet_iff`,
  `SignedLinearFormSystem.holdsIn_pinpointSystemSubst_productPinpointSet_snoc_iff`.

## Source correspondence

Corresponds to Sections 1 and 2.1 of `main.tex`
(`arXiv:2505.07378v1`), in `namespace Papers.arxiv_2505_07378`:

* `eq:def_addEnergy`: `card_sq_le_addEnergy`, `addEnergy_le_card_pow_three`
* `eq:Kneser`: `subsetDensity_kneser_nonneg`
* `eq:Plunnecke-Ruzsa`: `subsetDensity_plunneckeRuzsa_nonneg`
* `eq:def_r_Ax`: `doublingRatio`, `sum_addConvolution_self_eq_sq`,
  `sum_addConvolution_self_sq_eq_addEnergy`, `inv_doublingRatio_le_addEnergy_div_card_pow_three`
* `eq:poly-energy-vs-doubling`: `normAddEnergy_mul_subsetDensity_add_sub_pow_four_nonneg`
* `def:t-L-A`: `LinearFormSystem.density`, `LinearFormSystem.singletonIdSystem`,
  `LinearFormSystem.density_singletonIdSystem`, `LinearFormSystem.sumTripleSystem`,
  `LinearFormSystem.density_sumTripleSystem`, `LinearFormSystem.additiveQuadrupleSystem`,
  `LinearFormSystem.density_additiveQuadrupleSystem`, `QuantumLinearForm.density`,
  `QuantumLinearForm.density_append`
* `eqn:mcL`: `LinearForm.pinpointFormNeg`, `LinearForm.pinpointFormDiff`,
  `SignedLinearFormSystem.pinpointSystemL`
* `eqn:mcM`: `LinearForm.pinpointCoordForm`, `SignedLinearFormSystem.pinpointSystemM`
* `eqn:mcL-z`: `SignedLinearFormSystem.pinpointSystemSubst`
* `lem:pinpoint`: `SignedLinearFormSystem.pinpoint_L_eq_smul`,
  `SignedLinearFormSystem.pinpoint_L_ne_zero_of_isPrimePow`,
  `SignedLinearFormSystem.exists_pinpoint_L_zero_coord_five`,
  `SignedLinearFormSystem.exists_pinpoint_L_zero_coord_nine`,
  `SignedLinearFormSystem.pinpoint_M_eq`
* `eq:compute_B_C`: `SignedLinearFormSystem.productPinpointSet`,
  `SignedLinearFormSystem.holdsIn_pinpointSystemM_productPinpointSet_iff`,
  `SignedLinearFormSystem.holdsIn_pinpointSystemSubst_productPinpointSet_snoc_iff`

## Formalization notes

* **Lemma 4, first bullet (`g_j ≠ 0` for `2 ≤ j ≤ k`)**: For
  `S = {0, 1, ..., k} ⊆ ZMod ((k + 1) ^ 2)`, `L(g) ∈ S` unconditionally forces `g_1 ≠ 0` and
  `g_j = j • g_1` (`SignedLinearFormSystem.pinpoint_L_eq_smul`), and forces `g_j ≠ 0` for all `j`
  whenever `k + 1` is a prime power (`SignedLinearFormSystem.pinpoint_L_ne_zero_of_isPrimePow`).
  When `k + 1` has at least two distinct prime factors, `g_j = 0` can occur for `j ≥ 2` (`k = 5`
  witness `SignedLinearFormSystem.exists_pinpoint_L_zero_coord_five`; `k = 9 ≥ 6` witness
  `SignedLinearFormSystem.exists_pinpoint_L_zero_coord_nine`). Both Lemma 4 bullet 2 (`M(g) ∈ S ⇒
  g_j = j`, `SignedLinearFormSystem.pinpoint_M_eq`) and the product-group coset pinpointing identity
  (`\label{eq:compute_B_C}`,
  `SignedLinearFormSystem.holdsIn_pinpointSystemSubst_productPinpointSet_snoc_iff`) hold
  unconditionally for all `k ≥ 1` and `k ≥ 2`, respectively.
-/

@[expose] public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators Finset Pointwise Combinatorics.Additive

/-! ### Section 1: Subset-Density and Additive-Energy Polynomial Inequalities -/

section Magma

variable {G : Type*} [Add G] [DecidableEq G]

/-- Doubling constant `σ(A) = #(A + A) / #A` of a finite subset `A` of an additive magma `G`. -/
noncomputable def doublingRatio (A : Finset G) : ℝ := (#(A + A) : ℝ) / (#A : ℝ)

/-- Definitional unfolding of `doublingRatio`. -/
theorem doublingRatio_def (A : Finset G) : doublingRatio A = (#(A + A) : ℝ) / (#A : ℝ) := rfl

@[simp, grind =]
theorem doublingRatio_empty : doublingRatio (∅ : Finset G) = 0 := by simp [doublingRatio]

/-- The doubling ratio of any finset is nonnegative. -/
theorem doublingRatio_nonneg (A : Finset G) : 0 ≤ doublingRatio A := by
  rw [doublingRatio]; positivity

/-- Small doubling implies high additive energy: `(σ(A))⁻¹ ≤ E[A] / #A ^ 3` for nonempty `A`. -/
theorem inv_doublingRatio_le_addEnergy_div_card_pow_three {A : Finset G} (hA : A.Nonempty) :
    (doublingRatio A)⁻¹ ≤ (E[A] : ℝ) / (#A : ℝ) ^ 3 := by
  have ⟨a, ha⟩ := hA
  have hAA : (A + A).Nonempty := ⟨a + a, Finset.add_mem_add ha ha⟩
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hAApos : (0 : ℝ) < #(A + A) := Nat.cast_pos.mpr hAA.card_pos
  rw [doublingRatio_def, inv_div, div_le_div_iff₀ hAApos (pow_pos hApos 3)]
  have hcs : (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ (#(A + A) : ℝ) * (E[A] : ℝ) := by
    exact_mod_cast Finset.le_card_add_mul_addEnergy A A
  linarith [show (#A : ℝ) * (#A : ℝ) ^ 3 = (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 by ring,
    show (E[A] : ℝ) * (#(A + A) : ℝ) = (#(A + A) : ℝ) * (E[A] : ℝ) by ring]

/-- Polynomial energy-doubling inequality `0 ≤ e(A) * α(A + A) - α(A) ^ 4`. -/
theorem normAddEnergy_mul_subsetDensity_add_sub_pow_four_nonneg [Fintype G] (A : Finset G) :
    0 ≤ A.normAddEnergy * (A + A).subsetDensity - A.subsetDensity ^ 4 :=
  sub_nonneg.mpr (Finset.subsetDensity_pow_four_le_normAddEnergy_mul_subsetDensity_add A)

end Magma

section AddGroup

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- Trivial lower bound `#A ^ 2 ≤ E[A]` on additive energy in an additive group. -/
theorem card_sq_le_addEnergy (A : Finset G) : #A ^ 2 ≤ E[A] := Finset.le_addEnergy_self

/-- Trivial cubic upper bound `E[A] ≤ #A ^ 3` on additive energy in an additive group. -/
theorem addEnergy_le_card_pow_three (A : Finset G) : E[A] ≤ #A ^ 3 := by
  rw [show #A ^ 3 = #((A ×ˢ A) ×ˢ A) by rw [Finset.card_product, Finset.card_product]; ring]
  refine Finset.card_le_card_of_injOn (fun q : (G × G) × (G × G) ↦ ((q.1.1, q.1.2), q.2.1))
    (fun q hq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨hq.1.1, hq.1.2.1⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
  rcases Prod.mk.inj heq with ⟨h1, h21⟩; rcases Prod.mk.inj h1 with ⟨h11, h12⟩
  have h22 : q₁.2.2 = q₂.2.2 := add_left_cancel (a := q₁.1.2)
    (hq₁.2.symm.trans ((by rw [h11, h21] : q₁.1.1 + q₁.2.1 = q₂.1.1 + q₂.2.1).trans
      (hq₂.2.trans (by rw [h12]))))
  exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)

/-- Double-counting identity `∑ x ∈ A + A, r_A(x) = #A ^ 2` for self-convolution. -/
theorem sum_addConvolution_self_eq_sq (A : Finset G) :
    ∑ x ∈ A + A, A.addConvolution A x = #A ^ 2 := by
  simp_rw [← Finset.card_add_eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_eq_self.mpr fun ab hab ↦
      Finset.add_mem_add (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab).2,
    Finset.card_product, sq]

/-- Second-moment identity `∑ x ∈ A + A, r_A(x) ^ 2 = E[A]` for self-convolution. -/
theorem sum_addConvolution_self_sq_eq_addEnergy (A : Finset G) :
    ∑ x ∈ A + A, A.addConvolution A x ^ 2 = E[A] := (Finset.addEnergy_eq_sum_sq' A A).symm

end AddGroup

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Kneser's theorem in polynomial subset-density form:
`0 ≤ α(A + B) - α(A) - α(B) + α((A + B).addStabilizer)`. -/
theorem subsetDensity_kneser_nonneg {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ (A + B).subsetDensity - A.subsetDensity - B.subsetDensity +
      (A + B).addStabilizer.subsetDensity := by
  have hk : (#A : ℝ) + (#B : ℝ) ≤ (#(A + B) : ℝ) + (#(A + B).addStabilizer : ℝ) := by
    exact_mod_cast Finset.card_add_card_le_card_add_add_card_stabilizer hA hB
  simp only [Finset.subsetDensity_def]
  have hdiv := div_le_div_of_nonneg_right hk (Nat.cast_nonneg (Fintype.card G))
  linarith [add_div (#A : ℝ) (#B : ℝ) (Fintype.card G : ℝ),
    add_div (#(A + B) : ℝ) (#(A + B).addStabilizer : ℝ) (Fintype.card G : ℝ)]

/-- Plünnecke–Ruzsa inequality in polynomial subset-density form:
`0 ≤ α(A + B) ^ (r + s) - α(A) ^ (r + s - 1) * α(r • B - s • B)`. -/
theorem subsetDensity_plunneckeRuzsa_nonneg {A B : Finset G} (hA : A.Nonempty)
    {r s : ℕ} (hrs : 1 ≤ r + s) :
    0 ≤ (A + B).subsetDensity ^ (r + s) -
      A.subsetDensity ^ (r + s - 1) * (r • B - s • B).subsetDensity := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B r s
  have hA0 : (#A : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hpowQ : (#A : ℚ≥0) ^ (r + s - 1) * (#A : ℚ≥0) = (#A : ℚ≥0) ^ (r + s) := by
    rw [← pow_succ, Nat.sub_add_cancel hrs]
  have hmulQ : (#A : ℚ≥0) ^ (r + s - 1) * (#(r • B - s • B) : ℚ≥0) ≤
      (#(A + B) : ℚ≥0) ^ (r + s) := by
    have hm := mul_le_mul_of_nonneg_left hpr (by positivity : (0 : ℚ≥0) ≤ (#A : ℚ≥0) ^ (r + s - 1))
    have hrhs : (#A : ℚ≥0) ^ (r + s - 1) * (((#(A + B) : ℚ≥0) / (#A : ℚ≥0)) ^ (r + s) * (#A : ℚ≥0))
        = (#(A + B) : ℚ≥0) ^ (r + s) := by
      rw [div_pow, ← mul_assoc, mul_comm ((#A : ℚ≥0) ^ (r + s - 1)), mul_assoc, hpowQ,
        div_mul_cancel₀ _ (pow_ne_zero _ hA0)]
    rwa [hrhs] at hm
  have hcard : (#A : ℝ) ^ (r + s - 1) * (#(r • B - s • B) : ℝ) ≤ (#(A + B) : ℝ) ^ (r + s) := by
    have hnat : #A ^ (r + s - 1) * #(r • B - s • B) ≤ #(A + B) ^ (r + s) := by exact_mod_cast hmulQ
    exact_mod_cast hnat
  have hpowG : (Fintype.card G : ℝ) ^ (r + s) =
      (Fintype.card G : ℝ) ^ (r + s - 1) * (Fintype.card G : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hrs]
  rw [sub_nonneg]; simp only [Finset.subsetDensity_def, div_pow, div_mul_div_comm, ← hpowG]
  exact div_le_div_of_nonneg_right hcard (by positivity)

end AddCommGroup

/-! ### Linear Forms on Finite Tuples -/

namespace LinearForm

/-- Negative pinpointing linear form `(k + 1) g_1` (`0` when `k = 0`). -/
def pinpointFormNeg (k : ℕ) : LinearForm k := fun i ↦ if i.1 = 0 then (k + 1 : ℤ) else 0

/-- Definitional unfolding of `LinearForm.pinpointFormNeg`. -/
theorem pinpointFormNeg_def (k : ℕ) :
    pinpointFormNeg k = fun i ↦ if i.1 = 0 then (k + 1 : ℤ) else 0 := rfl

/-- Evaluation of `LinearForm.pinpointFormNeg` for `1 ≤ k`. -/
theorem eval_pinpointFormNeg {k : ℕ} (hk : 1 ≤ k) {G : Type*} [AddCommGroup G] (g : Fin k → G) :
    (pinpointFormNeg k).eval g = (k + 1) • g ⟨0, hk⟩ := by
  have heq : pinpointFormNeg k = Pi.single ⟨0, hk⟩ ((k + 1 : ℕ) : ℤ) := by
    ext ⟨i, hi⟩; by_cases h0 : i = 0 <;> simp [pinpointFormNeg, h0, Fin.ext_iff]
  rw [heq, eval_single, natCast_zsmul]

/-- Difference pinpointing linear form `p * (g_j - (j + 1) g_1)`. -/
def pinpointFormDiff (k : ℕ) (p : ℕ) (j : Fin k) : LinearForm k :=
  (p : ℤ) • (Pi.single j 1 - ((j.1 + 1 : ℕ) : ℤ) • Pi.single ⟨0, Nat.zero_lt_of_lt j.2⟩ 1)

/-- Definitional unfolding of `LinearForm.pinpointFormDiff`. -/
theorem pinpointFormDiff_def (k : ℕ) (p : ℕ) (j : Fin k) :
    pinpointFormDiff k p j =
      (p : ℤ) • (Pi.single j 1 - ((j.1 + 1 : ℕ) : ℤ) • Pi.single ⟨0, Nat.zero_lt_of_lt j.2⟩ 1) :=
  rfl

@[simp, grind =]
theorem eval_pinpointFormDiff {k : ℕ} (p : ℕ) (j : Fin k) {G : Type*} [AddCommGroup G]
    (g : Fin k → G) :
    (pinpointFormDiff k p j).eval g = p • (g j - (j.1 + 1) • g ⟨0, Nat.zero_lt_of_lt j.2⟩) := by
  rw [pinpointFormDiff, eval_zsmul, eval_sub, eval_zsmul, eval_single, eval_single, one_zsmul,
    one_zsmul, natCast_zsmul, natCast_zsmul]

/-- Coordinate projection linear form `g ↦ g j`. -/
def pinpointCoordForm (k : ℕ) (j : Fin k) : LinearForm k := Pi.single j 1

/-- Definitional unfolding of `LinearForm.pinpointCoordForm`. -/
theorem pinpointCoordForm_def (k : ℕ) (j : Fin k) : pinpointCoordForm k j = Pi.single j 1 := rfl

@[simp, grind =]
theorem eval_pinpointCoordForm {k : ℕ} (j : Fin k) {G : Type*} [AddCommGroup G] (g : Fin k → G) :
    (pinpointCoordForm k j).eval g = g j := by simp [pinpointCoordForm]

end LinearForm

/-! ### Unsigned Systems of Linear Forms and Examples (i)–(iii) -/

namespace LinearFormSystem

section Density

variable {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Uniform probability `t(L, A) = Pr_{g ∈ G^k}[L(g) ∈ A]`. -/
noncomputable def density (L : LinearFormSystem k) (A : Finset G) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun g : Fin k → G ↦ HoldsIn L A g) : ℝ) / (Fintype.card G : ℝ) ^ k

/-- Definitional unfolding of `LinearFormSystem.density`. -/
theorem density_def (L : LinearFormSystem k) (A : Finset G) :
    density L A =
      (by classical exact
        (#(Finset.univ.filter fun g : Fin k → G ↦ HoldsIn L A g) : ℝ) / (Fintype.card G : ℝ) ^ k) :=
  rfl

@[simp, grind =]
theorem density_eq_card_filter_div [DecidableEq G] (L : LinearFormSystem k) (A : Finset G) :
    density L A =
      (#(Finset.univ.filter fun g : Fin k → G ↦ HoldsIn L A g) : ℝ) / (Fintype.card G : ℝ) ^ k := by
  rw [density_def]; congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- `LinearFormSystem.density` is nonnegative. -/
theorem density_nonneg (L : LinearFormSystem k) (A : Finset G) : 0 ≤ density L A := by
  classical rw [density_eq_card_filter_div]; positivity

/-- `LinearFormSystem.density` is at most `1`. -/
theorem density_le_one (L : LinearFormSystem k) (A : Finset G) : density L A ≤ 1 := by
  classical
  rw [density_eq_card_filter_div]; refine div_le_one_of_le₀ ?_ (by positivity)
  have hle : #(Finset.univ.filter fun g : Fin k → G ↦ HoldsIn L A g) ≤ Fintype.card G ^ k := by
    simpa [Fintype.card_pi] using
      (Finset.univ.filter fun g : Fin k → G ↦ HoldsIn L A g).card_le_univ
  exact_mod_cast hle

@[simp, grind =]
theorem density_empty (A : Finset G) : density (∅ : LinearFormSystem k) A = 1 := by
  classical
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [density_eq_card_filter_div]
  simp only [holdsIn_empty, Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
  exact div_self (pow_ne_zero k hpos.ne')

end Density

/-- `t(L, A)` is invariant under additive group equivalences `e : G₁ ≃+ G₂`. -/
@[grind =]
theorem density_map_addEquiv {k : ℕ} {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃+ G₂) (L : LinearFormSystem k) (A : Finset G₁) :
    density L (A.map e.toEmbedding) = density L A := by
  classical
  rw [density_eq_card_filter_div, density_eq_card_filter_div, Fintype.card_congr e.toEquiv]
  congr 2
  refine Finset.card_nbij' (fun g ↦ e.symm ∘ g) (fun g ↦ e ∘ g) ?_ ?_
    (fun g _ ↦ by ext i; simp) (fun g _ ↦ by ext i; simp)
  · intro g hg
    have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hf ↦ ?_⟩)
    rcases Finset.mem_map.mp (hg' f hf) with ⟨a, ha, haeq⟩
    rw [LinearForm.eval_map_addEquiv e.symm f g]; exact (e.symm_apply_eq.mpr haeq.symm) ▸ ha
  · intro g hg
    have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hf ↦ ?_⟩)
    rw [LinearForm.eval_map_addEquiv e f g]; exact Finset.mem_map_of_mem e.toEmbedding (hg' f hf)

/-- Example (i): `L = {g ↦ g}` on `1` variable. -/
def singletonIdSystem : LinearFormSystem 1 := {![1]}

/-- Example (i): `density singletonIdSystem A = A.subsetDensity`. -/
@[simp, grind =]
theorem density_singletonIdSystem {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    density singletonIdSystem A = A.subsetDensity := by
  classical
  rw [density_eq_card_filter_div, Finset.subsetDensity_def, pow_one]; congr 2
  refine Finset.card_nbij' (fun g ↦ g 0) (fun a _ ↦ a) ?_ ?_
    (fun g _ ↦ by ext i; rw [Fin.eq_zero i]) (fun _ _ ↦ rfl) <;>
  · intro x hx; simpa [singletonIdSystem, LinearForm.eval_def, Fin.sum_univ_one] using hx

/-- Example (ii): `L = {g, h, g + h}` on `2` variables. -/
def sumTripleSystem : LinearFormSystem 2 := {![1, 0], ![0, 1], ![1, 1]}

/-- Example (ii): `density sumTripleSystem A = (∑ x ∈ A, A.addConvolution A x) / |G| ^ 2`. -/
theorem density_sumTripleSystem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    density sumTripleSystem A =
      (∑ x ∈ A, (A.addConvolution A x : ℝ)) / (Fintype.card G : ℝ) ^ 2 := by
  rw [density_eq_card_filter_div]; congr 1
  have hbij : #(Finset.univ.filter fun g : Fin 2 → G ↦ HoldsIn sumTripleSystem A g) =
      #{ab ∈ A ×ˢ A | ab.1 + ab.2 ∈ A} := by
    refine Finset.card_nbij' (fun g ↦ (g 0, g 1)) (fun ab ↦ ![ab.1, ab.2]) ?_ ?_
      (fun g _ ↦ by ext i; fin_cases i <;> rfl) (fun ⟨_, _⟩ _ ↦ rfl)
    · intro g hg
      simp only [sumTripleSystem, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        holdsIn_insert, holdsIn_singleton, LinearForm.eval_def, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_zsmul, zero_zsmul,
        add_zero, zero_add, Finset.mem_product] at hg ⊢
      exact ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩
    · intro ab hab
      simp only [sumTripleSystem, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, holdsIn_insert, holdsIn_singleton, LinearForm.eval_def,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_zsmul, zero_zsmul, add_zero, zero_add] at hab ⊢
      exact ⟨hab.1.1, hab.1.2, hab.2⟩
  have hfib : #{ab ∈ A ×ˢ A | ab.1 + ab.2 ∈ A} = ∑ x ∈ A, A.addConvolution A x := by
    simp_rw [← Finset.card_add_eq]
    exact (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) A fun ab ↦ ab.1 + ab.2).symm
  rw [hbij, hfib, Nat.cast_sum]

/-- Example (iii): `L = {g, h, k, g + h - k}` on `3` variables. -/
def additiveQuadrupleSystem : LinearFormSystem 3 :=
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, -1]}

private lemma holdsIn_additiveQuadrupleSystem_iff {G : Type*} [AddCommGroup G]
    (A : Finset G) (g : Fin 3 → G) :
    HoldsIn additiveQuadrupleSystem A g ↔
      g 0 ∈ A ∧ g 1 ∈ A ∧ g 2 ∈ A ∧ g 0 + g 1 - g 2 ∈ A := by
  have hev : LinearForm.eval ![1, 1, -1] g = g 0 + g 1 - g 2 := by
    simp only [LinearForm.eval_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_zsmul]
    abel_nf
  simp only [additiveQuadrupleSystem, holdsIn_insert, holdsIn_singleton, hev]
  simp [LinearForm.eval_def, Fin.sum_univ_three]

/-- Example (iii): `density additiveQuadrupleSystem A = A.normAddEnergy`. -/
@[simp, grind =]
theorem density_additiveQuadrupleSystem {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    density additiveQuadrupleSystem A = A.normAddEnergy := by
  classical
  rw [density_eq_card_filter_div, Finset.normAddEnergy_eq_addEnergy_div]; congr 2
  refine Finset.card_nbij'
    (fun g : Fin 3 → G ↦ ((g 0, g 2), (g 1, g 0 + g 1 - g 2)))
    (fun q : (G × G) × (G × G) ↦ ![q.1.1, q.2.1, q.1.2]) ?_ ?_
    (fun g _ ↦ by ext i; fin_cases i <;> rfl) ?_
  · intro g hg
    have h := (holdsIn_additiveQuadrupleSystem_iff A g).mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.2.1⟩,
        Finset.mem_product.mpr ⟨h.2.1, h.2.2.2⟩⟩, by dsimp; abel⟩)
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hprod, heq⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hp1 with ⟨ha₁, ha₂⟩
    rcases Finset.mem_product.mp hp2 with ⟨hb₁, hb₂⟩
    have hb₂_eq : a₁ + b₁ - a₂ = b₂ := sub_eq_zero.mp (Eq.trans (by abel) (sub_eq_zero.mpr heq))
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (holdsIn_additiveQuadrupleSystem_iff A ![a₁, b₁, a₂]).mpr ⟨ha₁, hb₁, ha₂, hb₂_eq.symm ▸ hb₂⟩⟩)
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    have hb₂ : a₁ + b₁ - a₂ = b₂ := sub_eq_zero.mp (Eq.trans (by abel) (sub_eq_zero.mpr hq.2))
    ext <;> simp [hb₂]

end LinearFormSystem

/-! ### Formal Products / Quantum Linear-Form Systems -/

namespace QuantumLinearForm

section Density

variable {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Product density `t(L_1 · ... · L_r, A) = ∏_i t(L_i, A)`. -/
noncomputable def density (Q : QuantumLinearForm k) (A : Finset G) : ℝ :=
  (Q.map fun L ↦ LinearFormSystem.density L A).prod

/-- Definitional unfolding of `QuantumLinearForm.density`. -/
theorem density_def (Q : QuantumLinearForm k) (A : Finset G) :
    density Q A = (Q.map fun L ↦ LinearFormSystem.density L A).prod := rfl

@[simp, grind =]
theorem density_nil (A : Finset G) : density ([] : QuantumLinearForm k) A = 1 := rfl

@[simp, grind =]
theorem density_cons (L : LinearFormSystem k) (Q : QuantumLinearForm k) (A : Finset G) :
    density (L :: Q) A = LinearFormSystem.density L A * density Q A := rfl

/-- Singleton product density `[L].density A = L.density A`. -/
@[grind =]
theorem density_singleton (L : LinearFormSystem k) (A : Finset G) :
    density [L] A = LinearFormSystem.density L A := by simp [density]

/-- Multiplicativity of formal products: `t(Q₁ · Q₂, A) = t(Q₁, A) * t(Q₂, A)`. -/
@[simp, grind =]
theorem density_append (Q₁ Q₂ : QuantumLinearForm k) (A : Finset G) :
    density (Q₁ ++ Q₂) A = density Q₁ A * density Q₂ A := by simp [density, List.prod_append]

/-- `QuantumLinearForm.density` is nonnegative. -/
theorem density_nonneg (Q : QuantumLinearForm k) (A : Finset G) : 0 ≤ density Q A := by
  induction Q with
  | nil => exact zero_le_one
  | cons L Q ih => exact mul_nonneg (LinearFormSystem.density_nonneg L A) ih

/-- `QuantumLinearForm.density` is at most `1`. -/
theorem density_le_one (Q : QuantumLinearForm k) (A : Finset G) : density Q A ≤ 1 := by
  induction Q with
  | nil => exact le_rfl
  | cons L Q ih =>
    exact (mul_le_mul (LinearFormSystem.density_le_one L A) ih
      (density_nonneg Q A) zero_le_one).trans_eq (one_mul 1)

end Density

/-- `QuantumLinearForm.density` is invariant under additive group equivalences `e : G₁ ≃+ G₂`. -/
@[grind =]
theorem density_map_addEquiv {k : ℕ} {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃+ G₂) (Q : QuantumLinearForm k) (A : Finset G₁) :
    density Q (A.map e.toEmbedding) = density Q A := by
  induction Q with
  | nil => rfl
  | cons L Q ih => rw [density_cons, density_cons, LinearFormSystem.density_map_addEquiv, ih]

end QuantumLinearForm

/-! ### Signed Systems of Linear Forms, Inclusion–Exclusion, and Anchor Gluing -/

namespace SignedLinearFormSystem

/-- Non-vacuity witness for `SignedLinearFormSystem.HoldsIn` with nonempty positive and negated
form sets on a proper nonempty subset `A ⊆ ZMod 5`. -/
theorem exists_holdsIn_nontrivial :
    ∃ (S : SignedLinearFormSystem 2) (A : Finset (ZMod 5)) (g : Fin 2 → ZMod 5),
      S.pos.Nonempty ∧ S.neg.Nonempty ∧ A.Nonempty ∧ A ≠ Finset.univ ∧ S.HoldsIn A g :=
  ⟨⟨{![1, 0], ![1, 1]}, {![1, -1]}⟩, {0, 1, 2}, ![0, 1], by decide⟩

section Density

variable {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Uniform probability `t(S, A) = Pr_{g ∈ G^k}[S.HoldsIn A g]`. -/
noncomputable def density (S : SignedLinearFormSystem k) (A : Finset G) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun g : Fin k → G ↦ S.HoldsIn A g) : ℝ) / (Fintype.card G : ℝ) ^ k

/-- Definitional unfolding of `SignedLinearFormSystem.density`. -/
theorem density_def (S : SignedLinearFormSystem k) (A : Finset G) :
    S.density A =
      (by classical exact
        (#(Finset.univ.filter fun g : Fin k → G ↦ S.HoldsIn A g) : ℝ) / (Fintype.card G : ℝ) ^ k) :=
  rfl

@[simp, grind =]
theorem density_eq_card_filter_div [DecidableEq G] (S : SignedLinearFormSystem k) (A : Finset G) :
    S.density A =
      (#(Finset.univ.filter fun g : Fin k → G ↦ S.HoldsIn A g) : ℝ) / (Fintype.card G : ℝ) ^ k := by
  rw [density_def]; congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- `SignedLinearFormSystem.density` is nonnegative. -/
theorem density_nonneg (S : SignedLinearFormSystem k) (A : Finset G) : 0 ≤ S.density A := by
  classical rw [density_eq_card_filter_div]; positivity

/-- `SignedLinearFormSystem.density` is at most `1`. -/
theorem density_le_one (S : SignedLinearFormSystem k) (A : Finset G) : S.density A ≤ 1 := by
  classical
  rw [density_eq_card_filter_div]; refine div_le_one_of_le₀ ?_ (by positivity)
  have hle : #(Finset.univ.filter fun g : Fin k → G ↦ S.HoldsIn A g) ≤ Fintype.card G ^ k := by
    simpa [Fintype.card_pi] using
      (Finset.univ.filter fun g : Fin k → G ↦ S.HoldsIn A g).card_le_univ
  exact_mod_cast hle

@[simp, grind =]
theorem density_empty_neg (L : LinearFormSystem k) (A : Finset G) :
    (⟨L, ∅⟩ : SignedLinearFormSystem k).density A = LinearFormSystem.density L A := by
  classical
  rw [density_eq_card_filter_div, LinearFormSystem.density_eq_card_filter_div]; congr 2
  exact congrArg Finset.card (Finset.filter_congr fun g _ ↦ holdsIn_empty_neg L A g)

end Density

/-- `SignedLinearFormSystem.density` is invariant under additive group equivalences `e : G₁ ≃+ G₂`.
-/
@[grind =]
theorem density_map_addEquiv {k : ℕ} {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃+ G₂) (S : SignedLinearFormSystem k) (A : Finset G₁) :
    S.density (A.map e.toEmbedding) = S.density A := by
  classical
  rw [density_eq_card_filter_div, density_eq_card_filter_div, Fintype.card_congr e.toEquiv]; congr 2
  refine Finset.card_nbij' (fun g ↦ e.symm ∘ g) (fun g ↦ e ∘ g) ?_ ?_
    (fun g _ ↦ by ext i; simp) (fun g _ ↦ by ext i; simp)
  · intro g hg
    have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun f hf ↦ ?_, fun f hf h ↦ ?_⟩)
    · rcases Finset.mem_map.mp (hg'.1 f hf) with ⟨a, ha, haeq⟩
      rw [LinearForm.eval_map_addEquiv e.symm f g]; exact (e.symm_apply_eq.mpr haeq.symm) ▸ ha
    · rw [LinearForm.eval_map_addEquiv e.symm f g] at h
      exact hg'.2 f hf (by simpa using Finset.mem_map_of_mem e.toEmbedding h)
  · intro g hg
    have hg' := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun f hf ↦ ?_, fun f hf h ↦ ?_⟩)
    · rw [LinearForm.eval_map_addEquiv e f g]
      exact Finset.mem_map_of_mem e.toEmbedding (hg'.1 f hf)
    · rw [LinearForm.eval_map_addEquiv e f g] at h
      exact hg'.2 f hf ((Finset.mem_map' e.toEmbedding).mp h)

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ #t) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hsub : ∑ x ∈ s.powerset, (-1 : ℝ) ^ #(insert a x) =
          -∑ x ∈ s.powerset, (-1 : ℝ) ^ #x := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.card_insert_of_notMem fun h ↦ has (Finset.mem_powerset.mp hx h), pow_succ]; ring
      simp only [hsub, Finset.insert_ne_empty a s, ↓reduceIte]; ring
    · intro x hx y hy hxy
      have := congrArg (·.erase a) hxy
      rwa [Finset.erase_insert fun h ↦ has (Finset.mem_powerset.mp hx h),
        Finset.erase_insert fun h ↦ has (Finset.mem_powerset.mp hy h)] at this
    · refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      rcases Finset.mem_image.mp ht2 with ⟨x, _, rfl⟩
      exact has (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a x))

/-- Inclusion–exclusion identity expanding `S.density A` over subsets `T ⊆ S.neg`. -/
theorem density_eq_sum_powerset {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (S : SignedLinearFormSystem k) (A : Finset G) :
    S.density A =
      ∑ T ∈ S.neg.powerset, (-1 : ℝ) ^ #T * LinearFormSystem.density (S.pos ∪ T) A := by
  classical
  simp_rw [density_eq_card_filter_div, LinearFormSystem.density_eq_card_filter_div, ← mul_div_assoc,
    ← Finset.sum_div]; congr 1
  have hind : ∀ g : Fin k → G, (if S.HoldsIn A g then (1 : ℝ) else 0) =
      ∑ T ∈ S.neg.powerset,
        (-1 : ℝ) ^ #T * if LinearFormSystem.HoldsIn (S.pos ∪ T) A g then 1 else 0 := fun g ↦ by
    by_cases hpos : LinearFormSystem.HoldsIn S.pos A g
    · let T₀ : Finset (LinearForm k) := S.neg.filter fun f ↦ f.eval g ∈ A
      have hsub : ∀ T ∈ S.neg.powerset,
          (LinearFormSystem.HoldsIn (S.pos ∪ T) A g ↔ T ∈ T₀.powerset) := fun T hT ↦ by
        rw [LinearFormSystem.holdsIn_union, and_iff_right hpos, Finset.mem_powerset]
        exact ⟨fun h f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hT hf, h f hf⟩,
          fun h f hf ↦ (Finset.mem_filter.mp (h hf)).2⟩
      have hsub0 : T₀.powerset ⊆ S.neg.powerset :=
        Finset.powerset_mono.mpr (Finset.filter_subset _ S.neg)
      have hsum_eq : (∑ T ∈ S.neg.powerset,
            (-1 : ℝ) ^ #T * if LinearFormSystem.HoldsIn (S.pos ∪ T) A g then 1 else 0) =
          ∑ T ∈ T₀.powerset, (-1 : ℝ) ^ #T := by
        rw [← Finset.sum_subset hsub0]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          simp only [(hsub T (hsub0 hT)).mpr hT, ↓reduceIte, mul_one]
        · intro T hT hnot
          simp only [show ¬ LinearFormSystem.HoldsIn (S.pos ∪ T) A g from
            fun h ↦ hnot ((hsub T hT).mp h), ↓reduceIte, mul_zero]
      rw [hsum_eq, sum_powerset_neg_one_pow]
      have hT₀ : T₀ = ∅ ↔ S.HoldsIn A g := by
        dsimp only [T₀]
        rw [Finset.filter_eq_empty_iff, holdsIn_def,
          and_iff_right (show ∀ f ∈ S.pos, f.eval g ∈ A from hpos)]
      split_ifs <;> tauto
    · simp only [show ¬ S.HoldsIn A g from fun h ↦ hpos h.1, ↓reduceIte]
      refine (Finset.sum_eq_zero fun T _ ↦ ?_).symm
      simp only [show ¬ LinearFormSystem.HoldsIn (S.pos ∪ T) A g from
        fun h ↦ hpos ((LinearFormSystem.holdsIn_union _ _ _ _).mp h).1, ↓reduceIte, mul_zero]
  calc
    (#(Finset.univ.filter fun g : Fin k → G ↦ S.HoldsIn A g) : ℝ)
      = ∑ g : Fin k → G, ∑ T ∈ S.neg.powerset,
          (-1 : ℝ) ^ #T * if LinearFormSystem.HoldsIn (S.pos ∪ T) A g then 1 else 0 := by
        rw [← Finset.sum_congr rfl fun g _ ↦ hind g]; simp
    _ = ∑ T ∈ S.neg.powerset, (-1 : ℝ) ^ #T *
          (#(Finset.univ.filter fun g : Fin k → G ↦
            LinearFormSystem.HoldsIn (S.pos ∪ T) A g) : ℝ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun T _ ↦ by rw [← Finset.mul_sum]; simp

/-- Computable list-level inclusion–exclusion compiler expanding positive and negated lists of
linear forms into a signed `ℤ`-weighted list of unsigned linear-form lists. -/
def expandSignedList {k : ℕ} (pos neg : List (LinearForm k)) : List (ℤ × List (LinearForm k)) :=
  neg.foldl (fun acc h ↦ acc ++ acc.map fun p ↦ (if p.1 = 1 then -1 else 1, h :: p.2)) [(1, pos)]

/-- Definitional unfolding of `SignedLinearFormSystem.expandSignedList`. -/
theorem expandSignedList_def {k : ℕ} (pos neg : List (LinearForm k)) :
    expandSignedList pos neg =
      neg.foldl (fun acc h ↦ acc ++ acc.map fun p ↦ (if p.1 = 1 then -1 else 1, h :: p.2))
        [(1, pos)] := rfl

/-- `SignedLinearFormSystem.expandSignedList` is primitive recursive in `(pos, neg)`. -/
theorem primrec₂_expandSignedList (k : ℕ) : Primrec₂ (@expandSignedList k) := by
  let E := List (LinearForm k); let T := List (ℤ × E)
  let P := (E × E) × T × LinearForm k; let Q := P × (ℤ × E)
  have h2 : Primrec (fun p : E × E ↦ p.2) := Primrec.snd
  have hinit : Primrec (fun p : E × E ↦ ([(1, p.1)] : T)) :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.const (1 : ℤ)) Primrec.fst)
      (Primrec.const ([] : T))
  have hacc : Primrec (fun x : P ↦ x.2.1) :=
    Primrec.fst.comp (Primrec.snd (α := E × E) (β := T × LinearForm k))
  have hh : Primrec (fun x : P ↦ x.2.2) :=
    Primrec.snd.comp (Primrec.snd (α := E × E) (β := T × LinearForm k))
  have hmap_body : Primrec (fun y : Q ↦
      (if y.2.1 = 1 then (-1 : ℤ) else 1, y.1.2.2 :: y.2.2)) :=
    Primrec.pair
      (Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd (α := P) (β := ℤ × E)))
          (Primrec.const (1 : ℤ)))
        (Primrec.const (-1 : ℤ)) (Primrec.const (1 : ℤ)))
      (Primrec.list_cons.comp (hh.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd (α := P) (β := ℤ × E))))
  have hstep_body : Primrec (fun x : P ↦
      x.2.1 ++ x.2.1.map fun p ↦ (if p.1 = 1 then (-1 : ℤ) else 1, x.2.2 :: p.2)) :=
    Primrec.list_append.comp hacc (Primrec.list_map hacc (Primrec.to₂ hmap_body))
  exact (Primrec.list_foldl h2 hinit (Primrec.to₂ hstep_body)).of_eq fun ⟨_, _⟩ ↦ rfl

/-- Evaluating `expandSignedList pos neg` on unsigned system densities recovers the exact density
of `SignedLinearFormSystem.mk pos.toFinset neg.toFinset`. -/
theorem sum_map_expandSignedList_density {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (pos neg : List (LinearForm k)) (A : Finset G) :
    ((expandSignedList pos neg).map fun p ↦
      (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A).sum =
      (SignedLinearFormSystem.mk pos.toFinset neg.toFinset).density A := by
  classical
  let termVal (g : Fin k → G) (p : ℤ × List (LinearForm k)) : ℝ :=
    (p.1 : ℝ) * if LinearFormSystem.HoldsIn p.2.toFinset A g then 1 else 0
  let step (acc : List (ℤ × List (LinearForm k))) (h : LinearForm k) :=
    acc ++ acc.map fun p ↦ (if p.1 = 1 then (-1 : ℤ) else 1, h :: p.2)
  have hneg_sum : ∀ l : List ℝ, (l.map fun x ↦ -x).sum = -l.sum := fun l ↦ by
    induction l with | nil => simp | cons x l ih => simp [ih]; ring
  have hstep_inv : ∀ (l : List (LinearForm k)) (acc : List (ℤ × List (LinearForm k))),
      (∀ p ∈ acc, p.1 = 1 ∨ p.1 = -1) → ∀ g : Fin k → G,
        ((l.foldl step acc).map (termVal g)).sum =
          (acc.map (termVal g)).sum * if ∀ h ∈ l, h.eval g ∉ A then 1 else 0 := by
    intro l; induction l with
    | nil => intro acc _ g; simp
    | cons h rest ih =>
      intro acc hacc g
      have hacc' : ∀ p ∈ step acc h, p.1 = 1 ∨ p.1 = -1 := fun p hp ↦ by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hacc p hp1
        · rcases List.mem_map.mp hp2 with ⟨q, _, rfl⟩; by_cases hq1 : q.1 = 1 <;> simp [hq1]
      have hone : ((step acc h).map (termVal g)).sum =
          (acc.map (termVal g)).sum * if h.eval g ∉ A then 1 else 0 := by
        dsimp only [step]; rw [List.map_append, List.sum_append, List.map_map]
        by_cases hmem : h.eval g ∈ A
        · have heq : acc.map (termVal g ∘ fun p ↦ (if p.1 = 1 then -1 else 1, h :: p.2)) =
              (acc.map (termVal g)).map (fun x ↦ -x) := by
            rw [List.map_map]; refine List.map_congr_left fun p hp ↦ ?_
            have hsign : ((if p.1 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = -(p.1 : ℝ) := by
              rcases hacc p hp with hp1 | hp1 <;> simp [hp1]
            simp only [Function.comp_apply, termVal, List.toFinset_cons,
              LinearFormSystem.holdsIn_insert, hmem, true_and, hsign, neg_mul]
          rw [heq, hneg_sum]; simp [hmem]
        · have hzero : (acc.map (termVal g ∘ fun p ↦ (if p.1 = 1 then -1 else 1, h :: p.2))).sum =
              0 := List.sum_eq_zero fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
            simp [Function.comp_apply, termVal, List.toFinset_cons, hmem]
          rw [hzero, add_zero]; simp [hmem]
      rw [List.foldl_cons, ih (step acc h) hacc' g, hone, mul_assoc]; congr 1
      by_cases hh : h.eval g ∉ A <;> simp [hh]
  have hlist_div : ∀ l : List (ℤ × List (LinearForm k)),
      (l.map fun p ↦ (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A).sum =
        (∑ g : Fin k → G, (l.map (termVal g)).sum) / (Fintype.card G : ℝ) ^ k := fun l ↦ by
    induction l with
    | nil => simp
    | cons p l ihl =>
      rw [List.map_cons, List.sum_cons, ihl, LinearFormSystem.density_eq_card_filter_div,
        ← mul_div_assoc, ← add_div]; congr 1
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, termVal, ← Finset.mul_sum]
      simp
  rw [hlist_div, density_eq_card_filter_div]; congr 1
  have hpt : ∀ g : Fin k → G, ((expandSignedList pos neg).map (termVal g)).sum =
      if (SignedLinearFormSystem.mk pos.toFinset neg.toFinset).HoldsIn A g then 1 else 0 := by
    intro g; have h := hstep_inv neg [(1, pos)] (by simp) g
    change ((expandSignedList pos neg).map (termVal g)).sum = _ at h
    rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termVal,
      Int.cast_one, one_mul, holdsIn_def, LinearFormSystem.holdsIn_def, List.mem_toFinset,
      boole_mul, ← ite_and]
  rw [Finset.sum_congr rfl fun g _ ↦ hpt g]; simp

section SliceAndGlue

variable {k r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Conditional slice density `Pr_{z ∈ G^r}[S.HoldsIn A (Fin.append g z)]` at fixed anchor `g`. -/
noncomputable def sliceDensity (S : SignedLinearFormSystem (k + r)) (A : Finset G)
    (g : Fin k → G) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun z : Fin r → G ↦ S.HoldsIn A (Fin.append g z)) : ℝ) /
    (Fintype.card G : ℝ) ^ r

/-- Definitional unfolding of `SignedLinearFormSystem.sliceDensity`. -/
theorem sliceDensity_def (S : SignedLinearFormSystem (k + r)) (A : Finset G) (g : Fin k → G) :
    S.sliceDensity A g =
      (by classical exact
        (#(Finset.univ.filter fun z : Fin r → G ↦ S.HoldsIn A (Fin.append g z)) : ℝ) /
          (Fintype.card G : ℝ) ^ r) := rfl

@[simp, grind =]
theorem sliceDensity_eq_card_filter_div [DecidableEq G] (S : SignedLinearFormSystem (k + r))
    (A : Finset G) (g : Fin k → G) :
    S.sliceDensity A g =
      (#(Finset.univ.filter fun z : Fin r → G ↦ S.HoldsIn A (Fin.append g z)) : ℝ) /
        (Fintype.card G : ℝ) ^ r := by
  rw [sliceDensity_def]; congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- `SignedLinearFormSystem.sliceDensity` is nonnegative. -/
theorem sliceDensity_nonneg (S : SignedLinearFormSystem (k + r)) (A : Finset G) (g : Fin k → G) :
    0 ≤ S.sliceDensity A g := by classical rw [sliceDensity_eq_card_filter_div]; positivity

/-- `SignedLinearFormSystem.sliceDensity` is at most `1`. -/
theorem sliceDensity_le_one (S : SignedLinearFormSystem (k + r)) (A : Finset G) (g : Fin k → G) :
    S.sliceDensity A g ≤ 1 := by
  classical
  rw [sliceDensity_eq_card_filter_div]; refine div_le_one_of_le₀ ?_ (by positivity)
  have hle : #(Finset.univ.filter fun z : Fin r → G ↦ S.HoldsIn A (Fin.append g z)) ≤
      Fintype.card G ^ r := by
    simpa [Fintype.card_pi] using
      (Finset.univ.filter fun z : Fin r → G ↦ S.HoldsIn A (Fin.append g z)).card_le_univ
  exact_mod_cast hle

/-- Law of total probability: averaging `S.sliceDensity A g` over `g : Fin k → G` gives
`S.density A`. -/
theorem density_eq_sum_sliceDensity_div (S : SignedLinearFormSystem (k + r)) (A : Finset G) :
    S.density A = (∑ g : Fin k → G, S.sliceDensity A g) / (Fintype.card G : ℝ) ^ k := by
  classical
  simp_rw [density_eq_card_filter_div, sliceDensity_eq_card_filter_div, ← Finset.sum_div,
    div_div, ← pow_add, add_comm r k]; congr 1
  have hcard : #(Finset.univ.filter fun h : Fin (k + r) → G ↦ S.HoldsIn A h) =
      ∑ g : Fin k → G, #(Finset.univ.filter fun z : Fin r → G ↦ S.HoldsIn A (Fin.append g z)) := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij'
      (fun h ↦ ⟨fun i ↦ h (Fin.castAdd r i), fun u ↦ h (Fin.natAdd k u)⟩)
      (fun p ↦ Fin.append p.1 p.2) ?_ (fun ⟨_, _⟩ hp ↦ by simpa using hp)
      (fun h _ ↦ by ext x; exact Fin.addCases (fun i ↦ by simp) (fun u ↦ by simp) x)
      (fun ⟨_, _⟩ _ ↦ by ext <;> simp)
    intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sigma] at hh ⊢
    have heq : (Fin.append (fun i ↦ h (Fin.castAdd r i)) fun u ↦ h (Fin.natAdd k u)) = h := by
      ext x; exact Fin.addCases (fun i ↦ by simp) (fun u ↦ by simp) x
    rwa [heq]
  exact_mod_cast hcard

end SliceAndGlue

/-- Glues `S₁ : SignedLinearFormSystem (k + r₁)` and `S₂ : SignedLinearFormSystem (k + r₂)` along
their shared `k` anchor variables while keeping their `r₁` and `r₂` auxiliary variables disjoint. -/
def glueAnchor {k r₁ r₂ : ℕ} (S₁ : SignedLinearFormSystem (k + r₁))
    (S₂ : SignedLinearFormSystem (k + r₂)) : SignedLinearFormSystem (k + (r₁ + r₂)) :=
  (S₁.reindex (Fin.addCases (Fin.castAdd (r₁ + r₂)) fun u ↦ Fin.natAdd k (Fin.castAdd r₂ u))).union
    (S₂.reindex (Fin.addCases (Fin.castAdd (r₁ + r₂)) fun v ↦ Fin.natAdd k (Fin.natAdd r₁ v)))

/-- Definitional unfolding of `SignedLinearFormSystem.glueAnchor`. -/
theorem glueAnchor_def {k r₁ r₂ : ℕ} (S₁ : SignedLinearFormSystem (k + r₁))
    (S₂ : SignedLinearFormSystem (k + r₂)) :
    S₁.glueAnchor S₂ =
      (S₁.reindex (Fin.addCases (Fin.castAdd (r₁ + r₂))
        fun u ↦ Fin.natAdd k (Fin.castAdd r₂ u))).union
      (S₂.reindex (Fin.addCases (Fin.castAdd (r₁ + r₂))
        fun v ↦ Fin.natAdd k (Fin.natAdd r₁ v))) := rfl

@[simp, grind =]
theorem holdsIn_glueAnchor {k r₁ r₂ : ℕ} {G : Type*} [AddCommGroup G]
    (S₁ : SignedLinearFormSystem (k + r₁)) (S₂ : SignedLinearFormSystem (k + r₂))
    (A : Finset G) (g : Fin k → G) (z₁ : Fin r₁ → G) (z₂ : Fin r₂ → G) :
    (S₁.glueAnchor S₂).HoldsIn A (Fin.append g (Fin.append z₁ z₂)) ↔
      S₁.HoldsIn A (Fin.append g z₁) ∧ S₂.HoldsIn A (Fin.append g z₂) := by
  rw [glueAnchor, holdsIn_union, holdsIn_reindex, holdsIn_reindex]
  have h1 : Fin.append g (Fin.append z₁ z₂) ∘
      Fin.addCases (Fin.castAdd (r₁ + r₂)) (fun u ↦ Fin.natAdd k (Fin.castAdd r₂ u)) =
      Fin.append g z₁ := by ext x; exact Fin.addCases (fun i ↦ by simp) (fun u ↦ by simp) x
  have h2 : Fin.append g (Fin.append z₁ z₂) ∘
      Fin.addCases (Fin.castAdd (r₁ + r₂)) (fun v ↦ Fin.natAdd k (Fin.natAdd r₁ v)) =
      Fin.append g z₂ := by ext x; exact Fin.addCases (fun i ↦ by simp) (fun v ↦ by simp) x
  rw [h1, h2]

/-- Conditional independence of disjoint auxiliary blocks at any fixed anchor `g : Fin k → G`. -/
@[simp, grind =]
theorem sliceDensity_glueAnchor {k r₁ r₂ : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (S₁ : SignedLinearFormSystem (k + r₁)) (S₂ : SignedLinearFormSystem (k + r₂))
    (A : Finset G) (g : Fin k → G) :
    (S₁.glueAnchor S₂).sliceDensity A g = S₁.sliceDensity A g * S₂.sliceDensity A g := by
  classical
  simp_rw [sliceDensity_eq_card_filter_div, div_mul_div_comm, ← pow_add]; congr 1
  have hcard : #(Finset.univ.filter fun z : Fin (r₁ + r₂) → G ↦
        (S₁.glueAnchor S₂).HoldsIn A (Fin.append g z)) =
      #(Finset.univ.filter fun z₁ : Fin r₁ → G ↦ S₁.HoldsIn A (Fin.append g z₁)) *
        #(Finset.univ.filter fun z₂ : Fin r₂ → G ↦ S₂.HoldsIn A (Fin.append g z₂)) := by
    rw [← Finset.card_product]
    refine Finset.card_nbij'
      (fun z ↦ (fun u ↦ z (Fin.castAdd r₂ u), fun v ↦ z (Fin.natAdd r₁ v)))
      (fun p ↦ Fin.append p.1 p.2) ?_ ?_
      (fun z _ ↦ by ext x; exact Fin.addCases (fun u ↦ by simp) (fun v ↦ by simp) x)
      (fun ⟨_, _⟩ _ ↦ by ext <;> simp)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hz ⊢
      have heq : Fin.append (fun u ↦ z (Fin.castAdd r₂ u)) (fun v ↦ z (Fin.natAdd r₁ v)) = z := by
        ext x; exact Fin.addCases (fun u ↦ by simp) (fun v ↦ by simp) x
      rwa [← heq, holdsIn_glueAnchor] at hz
    · rintro ⟨z₁, z₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact (holdsIn_glueAnchor S₁ S₂ A g z₁ z₂).mpr hp
  exact_mod_cast hcard

/-! ### Pinpointing Gadget and Lemma 4 -/

/-- Pinpointing signed system `L(g)`. -/
def pinpointSystemL (k : ℕ) : SignedLinearFormSystem k where
  pos := ((Finset.Icc 1 (k + 2)) ×ˢ (Finset.univ.filter fun j : Fin k ↦ 1 ≤ j.1)).image
    fun pj ↦ LinearForm.pinpointFormDiff k pj.1 pj.2
  neg := if 1 ≤ k then {LinearForm.pinpointFormNeg k} else ∅

/-- Augmented pinpointing signed system `M(g) = L(g) ∪ {g_1, ..., g_k}`. -/
def pinpointSystemM (k : ℕ) : SignedLinearFormSystem k where
  pos := (pinpointSystemL k).pos ∪ Finset.univ.image (LinearForm.pinpointCoordForm k)
  neg := (pinpointSystemL k).neg

/-- Substituted pinpointing system `L(g_1, ..., g_{j-1}, z, g_{j+1}, ..., g_k)`. -/
def pinpointSystemSubst (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 1) :=
  (pinpointSystemL k).reindex fun i ↦ if i = j then Fin.last k else i.castSucc

@[simp, grind =]
theorem holdsIn_pinpointSystemSubst_snoc {k : ℕ} {G : Type*} [AddCommGroup G] (j : Fin k)
    (A : Finset G) (g : Fin k → G) (z : G) :
    (pinpointSystemSubst k j).HoldsIn A (Fin.snoc g z) ↔
      (pinpointSystemL k).HoldsIn A (Function.update g j z) := by
  rw [pinpointSystemSubst, holdsIn_reindex]
  have heq : (Fin.snoc g z ∘ fun i : Fin k ↦ if i = j then Fin.last k else i.castSucc) =
      Function.update g j z := by ext i; by_cases hij : i = j <;> simp [hij]
  rw [heq]

/-- Target interval `S = {0, 1, ..., k} ⊆ ZMod ((k + 1) ^ 2)` of Lemma 4. -/
def pinpointTargetSet (k : ℕ) : Finset (ZMod ((k + 1) ^ 2)) := (Finset.range (k + 1)).image Nat.cast

private lemma mem_pinpointTargetSet_iff {k : ℕ} {x : ZMod ((k + 1) ^ 2)} :
    x ∈ pinpointTargetSet k ↔ x.val ≤ k := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  rw [pinpointTargetSet, Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x.val, Finset.mem_range.mpr (by omega), ZMod.natCast_zmod_val x⟩⟩
  rintro ⟨r, hr, rfl⟩; rw [Finset.mem_range] at hr
  rw [ZMod.val_natCast_of_lt (by nlinarith : r < (k + 1) ^ 2)]; omega

private lemma card_pinpointTargetSet (k : ℕ) : #(pinpointTargetSet k) = k + 1 := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  rw [pinpointTargetSet, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have h1 := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at h1

private lemma smul_succ_mem_pinpointTargetSet_iff {k : ℕ} (x : ZMod ((k + 1) ^ 2)) :
    (k + 1) • x ∈ pinpointTargetSet k ↔ (k + 1) • x = 0 := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  rw [mem_pinpointTargetSet_iff]
  refine ⟨fun hle ↦ ?_, fun h0 ↦ by rw [h0, ZMod.val_zero]; omega⟩
  have hval : ((k + 1) • x).val = ((k + 1) * x.val) % ((k + 1) ^ 2) :=
    calc ((k + 1) • x).val
      _ = (((k + 1) * x.val : ℕ) : ZMod ((k + 1) ^ 2)).val := by
          congr 1; rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
      _ = ((k + 1) * x.val) % ((k + 1) ^ 2) := ZMod.val_natCast (n := (k + 1) ^ 2) _
  have hdvd : (k + 1) ∣ ((k + 1) • x).val := by
    rw [hval]; exact (Nat.dvd_mod_iff ⟨k + 1, sq (k + 1)⟩).mpr (dvd_mul_right (k + 1) x.val)
  exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (by omega))

/-- First part of Lemma 4: for `1 ≤ k`, `L(g) ∈ S` implies `g_1 ≠ 0` and `g_j = j • g_1`. -/
theorem pinpoint_L_eq_smul {k : ℕ} (hk : 1 ≤ k) {g : Fin k → ZMod ((k + 1) ^ 2)}
    (hg : (pinpointSystemL k).HoldsIn (pinpointTargetSet k) g) :
    g ⟨0, hk⟩ ≠ 0 ∧ ∀ j : Fin k, g j = (j.1 + 1) • g ⟨0, hk⟩ := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  have hneg : (k + 1) • g ⟨0, hk⟩ ∉ pinpointTargetSet k := by
    simpa [LinearForm.eval_pinpointFormNeg hk] using
      hg.2 _ (by simp [pinpointSystemL, hk] : LinearForm.pinpointFormNeg k ∈ _)
  refine ⟨fun h0 ↦ hneg (by rw [h0, smul_zero, mem_pinpointTargetSet_iff, ZMod.val_zero]; omega),
    fun j ↦ ?_⟩
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, hk⟩ := Fin.ext hj0; subst hjeq; simp
  · have hj1 : 1 ≤ j.1 := by omega
    let δ : ZMod ((k + 1) ^ 2) := g j - (j.1 + 1) • g ⟨0, hk⟩
    have hmaps : ∀ p ∈ Finset.Icc 1 (k + 2), p • δ ∈ pinpointTargetSet k := fun p hp ↦ by
      simpa [δ] using hg.1 _ (Finset.mem_image.mpr ⟨(p, j),
        Finset.mem_product.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩⟩, rfl⟩)
    have hlt : #(pinpointTargetSet k) < #(Finset.Icc 1 (k + 2)) := by
      rw [card_pinpointTargetSet, Nat.card_Icc]; omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hpeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    rw [Finset.mem_Icc] at hp₁ hp₂
    have ⟨q, hq1, hq2, hq0⟩ : ∃ q : ℕ, 1 ≤ q ∧ q ≤ k + 1 ∧ q • δ = 0 := by
      rcases lt_or_gt_of_ne hpne with h12 | h21
      · refine ⟨p₂ - p₁, by omega, by omega, add_right_cancel (b := p₁ • δ) ?_⟩
        rw [← add_nsmul, Nat.sub_add_cancel h12.le, zero_add, hpeq]
      · refine ⟨p₁ - p₂, by omega, by omega, add_right_cancel (b := p₂ • δ) ?_⟩
        rw [← add_nsmul, Nat.sub_add_cancel h21.le, zero_add, hpeq]
    have hδS : δ.val ≤ k :=
      mem_pinpointTargetSet_iff.mp (by simpa using hmaps 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hdvd : (k + 1) ^ 2 ∣ q * δ.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hq0
    have hmul0 : q * δ.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by nlinarith)
    have hδval : δ.val = 0 := by
      rcases Nat.mul_eq_zero.mp hmul0 with hq_zero | h0
      · omega
      · exact h0
    exact sub_eq_zero.mp ((ZMod.val_eq_zero δ).mp hδval)

private lemma prime_pow_dvd_of_mul_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {m n b a : ℕ}, p ^ (m + n) ∣ b * a → ¬ p ^ m ∣ b → p ^ (n + 1) ∣ a
  | 0, _, _, _, _, hnb => absurd (one_dvd _) hnb
  | m + 1, n, b, a, hdiv, hnb => by
    by_cases hpb : p ∣ b
    · rcases hpb with ⟨b', rfl⟩
      have hdiv' : p ^ (m + n) ∣ b' * a := (Nat.mul_dvd_mul_iff_left hp.pos).mp
        (by rw [Nat.succ_add, pow_succ'] at hdiv; simpa [mul_assoc] using hdiv)
      exact prime_pow_dvd_of_mul_dvd hp hdiv'
        (fun h ↦ hnb (by simpa [pow_succ'] using mul_dvd_mul_left p h))
    · exact (pow_dvd_pow p (by omega : n + 1 ≤ m + 1 + n)).trans
        (((hp.coprime_iff_not_dvd.mpr hpb).pow_left _).dvd_of_dvd_mul_left hdiv)

/-- Prime-power repair of Lemma 4 bullet 1: when `k + 1` is a prime power, `L(g) ∈ S` implies
`g j ≠ 0` for every `j : Fin k`. -/
theorem pinpoint_L_ne_zero_of_isPrimePow {k : ℕ} (hk : 1 ≤ k) (hkp : IsPrimePow (k + 1))
    {g : Fin k → ZMod ((k + 1) ^ 2)}
    (hg : (pinpointSystemL k).HoldsIn (pinpointTargetSet k) g) (j : Fin k) : g j ≠ 0 := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  obtain ⟨_, hsmul⟩ := pinpoint_L_eq_smul hk hg
  obtain ⟨p, e, hp_prime, _, hpe⟩ := hkp
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  intro hj0
  set a : ℕ := (g ⟨0, hk⟩).val
  have hmul0 : (((j.1 + 1) * a : ℕ) : ZMod ((k + 1) ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, ← hsmul j, hj0]
  have hd : (k + 1) ^ 2 ∣ (j.1 + 1) * a := (ZMod.natCast_eq_zero_iff _ _).mp hmul0
  have hdvd : p ^ (e + e) ∣ (j.1 + 1) * a := by rwa [← hpe, ← pow_mul, mul_two] at hd
  have hndvd : ¬ p ^ e ∣ (j.1 + 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  have ha_dvd : k + 1 ∣ a := by
    rw [← hpe]; exact (pow_dvd_pow p (Nat.le_succ e)).trans (prime_pow_dvd_of_mul_dvd hp hdvd hndvd)
  rcases ha_dvd with ⟨c, hc⟩
  have hmul_c : (k + 1) * a = (k + 1) ^ 2 * c := by rw [hc]; ring
  have hneg0 : (k + 1) • g ⟨0, hk⟩ = 0 := by
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (g ⟨0, hk⟩), show (g ⟨0, hk⟩).val = a from rfl,
      ← Nat.cast_mul, hmul_c, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  exact hg.2 _ (by simp [pinpointSystemL, hk] : LinearForm.pinpointFormNeg k ∈ _)
    (by rw [LinearForm.eval_pinpointFormNeg hk, hneg0, mem_pinpointTargetSet_iff, ZMod.val_zero]
        omega)

private lemma holdsIn_pinpointSystemL_of_smul {k : ℕ} (hk : 1 ≤ k) (a : ZMod ((k + 1) ^ 2))
    (ha : (k + 1) • a ∉ pinpointTargetSet k) :
    (pinpointSystemL k).HoldsIn (pinpointTargetSet k) (fun j : Fin k ↦ (j.1 + 1) • a) := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · rcases Finset.mem_image.mp hf with ⟨⟨p, j⟩, _, rfl⟩
    simp [LinearForm.eval_pinpointFormDiff, mem_pinpointTargetSet_iff]
  · simp only [pinpointSystemL, hk, ↓reduceIte, Finset.mem_singleton] at hf; subst hf
    simpa [LinearForm.eval_pinpointFormNeg hk] using ha

/-- Statement-discrepancy witness at `k = 5` (`(k + 1) ^ 2 = 36`, composite `k + 1 = 6`). -/
theorem exists_pinpoint_L_zero_coord_five :
    ∃ g : Fin 5 → ZMod ((5 + 1) ^ 2),
      (pinpointSystemL 5).HoldsIn (pinpointTargetSet 5) g ∧ g ⟨3, by omega⟩ = 0 :=
  ⟨fun j ↦ (j.1 + 1) • (9 : ZMod 36),
    holdsIn_pinpointSystemL_of_smul (by omega) 9 (by rw [mem_pinpointTargetSet_iff]; decide),
    by decide⟩

/-- Statement-discrepancy witness at `k = 9 ≥ 6` (`(k + 1) ^ 2 = 100`, composite `k + 1 = 10`). -/
theorem exists_pinpoint_L_zero_coord_nine :
    ∃ g : Fin 9 → ZMod ((9 + 1) ^ 2),
      (pinpointSystemL 9).HoldsIn (pinpointTargetSet 9) g ∧
        g ⟨3, by omega⟩ = 0 ∧ g ⟨7, by omega⟩ = 0 :=
  ⟨fun j ↦ (j.1 + 1) • (25 : ZMod 100),
    holdsIn_pinpointSystemL_of_smul (by omega) 25 (by rw [mem_pinpointTargetSet_iff]; decide),
    by decide, by decide⟩

/-- Refutation of the unrestricted non-vanishing conclusion in Lemma 4 bullet 1
(`\label{lem:pinpoint}`, `main.tex` line 295): for composite `k + 1` (already at `k = 5` and
`k = 9 ≥ 6`), `(pinpointSystemL k).HoldsIn (pinpointTargetSet k) g` does not imply `g j ≠ 0`
for all `j : Fin k`. -/
theorem not_forall_pinpoint_L_ne_zero :
    ¬ ∀ k : ℕ, 1 ≤ k → ∀ g : Fin k → ZMod ((k + 1) ^ 2),
      (pinpointSystemL k).HoldsIn (pinpointTargetSet k) g → ∀ j : Fin k, g j ≠ 0 := by
  intro h
  obtain ⟨g, hg, h0, _⟩ := exists_pinpoint_L_zero_coord_nine
  exact h 9 (by omega) g hg ⟨3, by omega⟩ h0

/-- Second bullet of Lemma 4 (unconditional for all `1 ≤ k`): `M(g) ∈ S` implies `g j = j + 1`. -/
theorem pinpoint_M_eq {k : ℕ} (hk : 1 ≤ k) {g : Fin k → ZMod ((k + 1) ^ 2)}
    (hg : (pinpointSystemM k).HoldsIn (pinpointTargetSet k) g) (j : Fin k) :
    g j = ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  obtain ⟨hg0_ne, hsmul⟩ := pinpoint_L_eq_smul hk
    ⟨fun f hf ↦ hg.1 f (Finset.mem_union_left _ hf), hg.2⟩
  have hcoord : ∀ i : Fin k, (g i).val ≤ k := fun i ↦ mem_pinpointTargetSet_iff.mp (by
    simpa using hg.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  set r := (g ⟨0, hk⟩).val
  have hr_le : r ≤ k := hcoord ⟨0, hk⟩
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ hg0_ne ((ZMod.val_eq_zero _).mp h0)
  have hr1 : r = 1 := by
    by_contra hr_ne; have hr2 : 2 ≤ r := by omega
    set j₀ : ℕ := k / r + 1
    have hj₀_pos : 1 ≤ j₀ := Nat.le_add_left 1 _
    have hj₀_le : j₀ ≤ k := by have := Nat.div_lt_self (by omega : 0 < k) hr2; omega
    have hj₀_gt : k < j₀ * r := by
      have := Nat.div_add_mod k r; have := Nat.mod_lt k (by omega : 0 < r)
      have hj₀_def : j₀ = k / r + 1 := rfl; nlinarith
    let i₀ : Fin k := ⟨j₀ - 1, by omega⟩
    have hi₀_eq : g i₀ = ((j₀ * r : ℕ) : ZMod ((k + 1) ^ 2)) := by
      rw [hsmul i₀, show i₀.1 + 1 = j₀ by dsimp [i₀]; omega, nsmul_eq_mul, Nat.cast_mul,
        ZMod.natCast_zmod_val]
    have hval_i₀ : (g i₀).val = j₀ * r := by
      rw [hi₀_eq, ZMod.val_natCast_of_lt (by nlinarith : j₀ * r < (k + 1) ^ 2)]
    have := hcoord i₀; omega
  have hg0_one : g ⟨0, hk⟩ = 1 := by
    rw [← ZMod.natCast_zmod_val (g ⟨0, hk⟩), show (g ⟨0, hk⟩).val = 1 from hr1, Nat.cast_one]
  rw [hsmul j, hg0_one, nsmul_one]

/-- Product-group subset `A = ({0} × H) ∪ ⋃_{j=1}^k ({j} × D_j) ⊆ ZMod ((k + 1) ^ 2) × H`. -/
def productPinpointSet {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) : Finset (ZMod ((k + 1) ^ 2) × H) :=
  ({0} ×ˢ Finset.univ) ∪
    Finset.univ.biUnion fun j : Fin k ↦ {((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2))} ×ˢ D j

private lemma mem_productPinpointSet_fst {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    {D : Fin k → Finset H} {x : ZMod ((k + 1) ^ 2) × H} (hx : x ∈ productPinpointSet D) :
    x.1 ∈ pinpointTargetSet k := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  rcases Finset.mem_union.mp hx with hx0 | hxj
  · rw [Finset.mem_product, Finset.mem_singleton] at hx0
    rw [hx0.1, mem_pinpointTargetSet_iff, ZMod.val_zero]; omega
  · rcases Finset.mem_biUnion.mp hxj with ⟨j, _, hxj'⟩
    rw [Finset.mem_product, Finset.mem_singleton] at hxj'
    rw [hxj'.1, mem_pinpointTargetSet_iff, ZMod.val_natCast_of_lt (by nlinarith [j.2])]; omega

private lemma zero_mk_mem_productPinpointSet {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) (y : H) : ((0 : ZMod ((k + 1) ^ 2)), y) ∈ productPinpointSet D :=
  Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ y⟩)

private lemma coord_mk_mem_productPinpointSet_iff {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) (j : Fin k) (y : H) :
    (((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)), y) ∈ productPinpointSet D ↔ y ∈ D j := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  rw [productPinpointSet, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_biUnion]
  have hne0 : ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by nlinarith [j.2]), ZMod.val_zero] at hv; omega
  refine ⟨?_, fun hy ↦ Or.inr ⟨j, Finset.mem_univ j,
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hy⟩⟩⟩
  rintro (⟨h0, _⟩ | ⟨i, _, hi⟩)
  · exact absurd h0 hne0
  · rw [Finset.mem_product, Finset.mem_singleton] at hi
    have hval := congrArg ZMod.val hi.1
    rw [ZMod.val_natCast_of_lt (by nlinarith [j.2]),
      ZMod.val_natCast_of_lt (by nlinarith [i.2])] at hval
    exact (Fin.ext (by omega) : j = i) ▸ hi.2

private lemma eval_fst_eq {k : ℕ} {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (f : LinearForm k) (g : Fin k → A₁ × A₂) :
    (f.eval g).1 = f.eval fun i ↦ (g i).1 := by simp [LinearForm.eval_def, Prod.fst_sum]

private lemma holdsIn_pinpointSystemL_fst {k : ℕ} (hk : 1 ≤ k)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {D : Fin k → Finset H} {g : Fin k → ZMod ((k + 1) ^ 2) × H}
    (hg : (pinpointSystemL k).HoldsIn (productPinpointSet D) g) :
    (pinpointSystemL k).HoldsIn (pinpointTargetSet k) (fun i ↦ (g i).1) := by
  refine ⟨fun f hf ↦ by rw [← eval_fst_eq]; exact mem_productPinpointSet_fst (hg.1 f hf),
    fun f hf hmem ↦ ?_⟩
  simp only [pinpointSystemL, hk, ↓reduceIte, Finset.mem_singleton] at hf; subst hf
  rw [LinearForm.eval_pinpointFormNeg hk, smul_succ_mem_pinpointTargetSet_iff] at hmem
  have hfst0 : ((LinearForm.pinpointFormNeg k).eval g).1 = 0 := by
    rw [eval_fst_eq, LinearForm.eval_pinpointFormNeg hk]; exact hmem
  have heq_p : (LinearForm.pinpointFormNeg k).eval g =
      (0, ((LinearForm.pinpointFormNeg k).eval g).2) := Prod.ext hfst0 rfl
  exact hg.2 _ (by simp [pinpointSystemL, hk]) (heq_p ▸ zero_mk_mem_productPinpointSet D _)

private lemma holdsIn_pinpointSystemL_productPinpointSet_of_fst {k : ℕ} (hk : 1 ≤ k)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) {g : Fin k → ZMod ((k + 1) ^ 2) × H}
    (hg1 : ∀ i : Fin k, (g i).1 = ((i.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2))) :
    (pinpointSystemL k).HoldsIn (productPinpointSet D) g := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  refine ⟨fun f hf ↦ ?_, fun f hf hin ↦ ?_⟩
  · rcases Finset.mem_image.mp hf with ⟨⟨p, i⟩, _, rfl⟩
    have hfst0 : ((LinearForm.pinpointFormDiff k p i).eval g).1 = 0 := by
      rw [eval_fst_eq, LinearForm.eval_pinpointFormDiff, hg1 i, hg1 ⟨0, hk⟩,
        Nat.zero_add, Nat.cast_one, nsmul_one, sub_self, smul_zero]
    have heq_p : (LinearForm.pinpointFormDiff k p i).eval g =
        (0, ((LinearForm.pinpointFormDiff k p i).eval g).2) := Prod.ext hfst0 rfl
    exact heq_p ▸ zero_mk_mem_productPinpointSet D _
  · simp only [pinpointSystemL, hk, ↓reduceIte, Finset.mem_singleton] at hf; subst hf
    have hmemS := mem_productPinpointSet_fst hin
    rw [eval_fst_eq, LinearForm.eval_pinpointFormNeg hk, hg1 ⟨0, hk⟩, Nat.zero_add,
      Nat.cast_one, nsmul_one, mem_pinpointTargetSet_iff,
      ZMod.val_natCast_of_lt (by nlinarith : k + 1 < (k + 1) ^ 2)] at hmemS
    omega

/-- Product-group pinpointing for `M(g)` (unconditional for all `1 ≤ k`):
`M(g) ∈ productPinpointSet D ↔ ∀ j, (g j).1 = j + 1 ∧ (g j).2 ∈ D j`. -/
theorem holdsIn_pinpointSystemM_productPinpointSet_iff {k : ℕ} (hk : 1 ≤ k)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) (g : Fin k → ZMod ((k + 1) ^ 2) × H) :
    (pinpointSystemM k).HoldsIn (productPinpointSet D) g ↔
      ∀ j : Fin k, (g j).1 = ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) ∧ (g j).2 ∈ D j := by
  refine ⟨fun hg j ↦ ?_, fun hg ↦ ?_⟩
  · have hgL : (pinpointSystemL k).HoldsIn (productPinpointSet D) g :=
      ⟨fun f hf ↦ hg.1 f (Finset.mem_union_left _ hf), hg.2⟩
    have hg₁ : (pinpointSystemM k).HoldsIn (pinpointTargetSet k) (fun i ↦ (g i).1) :=
      ⟨fun f hf ↦ by rw [← eval_fst_eq]; exact mem_productPinpointSet_fst (hg.1 f hf),
        (holdsIn_pinpointSystemL_fst hk hgL).2⟩
    have hfst := pinpoint_M_eq hk hg₁ j
    have hin : g j ∈ productPinpointSet D := by
      simpa using hg.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact ⟨hfst, (coord_mk_mem_productPinpointSet_iff D j (g j).2).mp (hfst ▸ Prod.eta (g j) ▸ hin)⟩
  · have hL := holdsIn_pinpointSystemL_productPinpointSet_of_fst hk D fun i ↦ (hg i).1
    refine ⟨fun f hf ↦ ?_, hL.2⟩
    rcases Finset.mem_union.mp hf with hfL | hfC
    · exact hL.1 f hfL
    · rcases Finset.mem_image.mp hfC with ⟨j, _, rfl⟩
      rw [LinearForm.eval_pinpointCoordForm]
      have hgj : g j = (((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)), (g j).2) := Prod.ext (hg j).1 rfl
      rw [hgj]; exact (coord_mk_mem_productPinpointSet_iff D j (g j).2).mpr (hg j).2

/-- Product-group coset pinpointing for `L(g, j, z)` (unconditional for all `2 ≤ k`): whenever
`M(g) ∈ productPinpointSet D`, `L(g, j, z) ∈ productPinpointSet D ↔ z.1 = j + 1`. -/
theorem holdsIn_pinpointSystemSubst_productPinpointSet_snoc_iff {k : ℕ} (hk : 2 ≤ k)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) {g : Fin k → ZMod ((k + 1) ^ 2) × H}
    (hg : (pinpointSystemM k).HoldsIn (productPinpointSet D) g)
    (j : Fin k) (z : ZMod ((k + 1) ^ 2) × H) :
    (pinpointSystemSubst k j).HoldsIn (productPinpointSet D) (Fin.snoc g z) ↔
      z.1 = ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) := by
  have hk1 : 1 ≤ k := by omega
  have hgM := (holdsIn_pinpointSystemM_productPinpointSet_iff hk1 D g).mp hg
  rw [holdsIn_pinpointSystemSubst_snoc]; set g' := Function.update g j z
  refine ⟨fun hg' ↦ ?_, fun hz1 ↦ holdsIn_pinpointSystemL_productPinpointSet_of_fst hk1 D fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa [g'] using hz1
    · simpa [g', Function.update_of_ne hij] using (hgM i).1⟩
  obtain ⟨_, hsmul⟩ := pinpoint_L_eq_smul hk1 (holdsIn_pinpointSystemL_fst hk1 hg')
  by_cases hj0 : j = ⟨0, hk1⟩
  · subst hj0
    have hz_eq : (g' ⟨0, hk1⟩).1 = z.1 := by simp [g']
    have hi1_ne : (⟨1, hk⟩ : Fin k) ≠ ⟨0, hk1⟩ := by simp [Fin.ext_iff]
    have h2eq : (2 : ZMod ((k + 1) ^ 2)) = 2 • z.1 := by
      have h := hsmul ⟨1, hk⟩; rw [hz_eq] at h
      simpa [g', Function.update_of_ne hi1_ne, (hgM ⟨1, hk⟩).1] using h
    by_cases hk2 : k = 2
    · subst hk2
      have h9 : (2 : ZMod 9) * (z.1 - 1) = 0 := by
        rw [nsmul_eq_mul] at h2eq; linear_combination h2eq.symm
      have h1 : z.1 - 1 = 0 := calc z.1 - 1
        _ = (5 : ZMod 9) * ((2 : ZMod 9) * (z.1 - 1)) := by
            rw [← mul_assoc, show (5 : ZMod 9) * 2 = 1 by decide, one_mul]
        _ = 0 := by rw [h9, mul_zero]
      simpa using sub_eq_zero.mp h1
    · have hk3 : 3 ≤ k := by omega
      have hi2_ne : (⟨2, hk3⟩ : Fin k) ≠ ⟨0, hk1⟩ := by simp [Fin.ext_iff]
      have h3eq : (3 : ZMod ((k + 1) ^ 2)) = 3 • z.1 := by
        have h := hsmul ⟨2, hk3⟩; rw [hz_eq] at h
        simpa [g', Function.update_of_ne hi2_ne, (hgM ⟨2, hk3⟩).1] using h
      rw [nsmul_eq_mul] at h2eq h3eq; simp only [Nat.zero_add, Nat.cast_one]
      linear_combination h3eq.symm - h2eq.symm
  · have hg0 : (g' ⟨0, hk1⟩).1 = 1 := by
      simpa [g', Function.update_of_ne (Ne.symm hj0)] using (hgM ⟨0, hk1⟩).1
    have hj_eq := hsmul j; rw [hg0, nsmul_one] at hj_eq; simpa [g'] using hj_eq

end SignedLinearFormSystem

end Papers.arxiv_2505_07378

end
