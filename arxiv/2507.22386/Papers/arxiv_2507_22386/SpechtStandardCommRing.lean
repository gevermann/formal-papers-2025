module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_22386/README.md.
-/

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison
public import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
public import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem
public import TauCeti.RepresentationTheory.Symmetric.Transpose
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Swap
import TauCeti.Algebra.Order.BigOperators.Sum.LtSum

/-!
# Specht Module Standard Basis, Integer Straightening, and Sign-Transpose over Commutative Rings

This module extends the Specht module theory from `ℚ` to an arbitrary commutative ring `R`:

1. **Linear independence over any `[CommRing R]`** (`linearIndependent_polytabloid_commRing`).
2. **Integer & `[CommRing R]` Garnir straightening** with uniform denominator
   `(μ.card !)^straightPowerBound μ` (`factorial_pow_smul_polytabloid_mem_span_standard_int`,
   `polytabloid_mem_span_polytabloid_standard_commRing`).
3. **Standard basis & rank over `[CommRing R]`** when `IsUnit ((n ! : ℕ) : R)`:
   `spechtSubrepresentationStandardBasisCommRing`, `spechtModuleStandardBasisCommRing`, and
   `finrank_spechtModule_commRing`.
4. **Young-symmetrizer ideal and sign-transpose equivalence over `[CommRing R]`**: lifting
   `c_t^2 = H_μ • c_t` and `b_t c_t {t} = H_μ • e_t` from `ℚ` via `ℤ` to `R`, building
   `spechtIdealEquivSubrepCommRing`, `spechtIdealSignTransposeEquivCommRing`, and
   `spechtModuleCharTwistEquivCommRing`.

## Source correspondence

* `rooksn.tex`: Section 2.9 (`thm.IJ.rep`, `cor.num-avoid`,
  `thm.TJ.rep`, `prop.AW.dual-A`), using the standard basis of `S^μ`, its free rank `f^μ`, and
  `(S^μ)^sign ≃ S^{μᵗ}` over a commutative ring `k` with `n!` a unit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open TauCeti TauCeti.YoungTableau
open scoped BigOperators

section LinearIndependence

/-- **The standard polytabloids are linearly independent over any commutative ring `R`.** -/
theorem linearIndependent_polytabloid_commRing (R : Type*) [CommRing R] (μ : YoungDiagram) :
    LinearIndependent R fun T : StandardYoungTableau μ ↦
      polytabloid (R := R) T.toTableau := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum T₁ hT₁
  by_contra hg
  let S : Finset (StandardYoungTableau μ) := s.filter fun T ↦ g T ≠ 0
  let r (a b : S) : Prop := TabloidDominates a.1.toTableau b.1.toTableau ∧ a ≠ b
  have htrans : IsTrans S r := ⟨fun a b c hab hbc ↦ ⟨hab.1.trans hbc.1, fun hac ↦ by
    subst hac; exact hbc.2 (Subtype.ext (StandardYoungTableau.rowIndex_injective μ
      (tabloid_eq_iff_rowIndex_eq.mp (hbc.1.antisymm hab.1))))⟩⟩
  have hirr : Std.Irrefl r := ⟨fun _ h ↦ h.2 rfl⟩
  obtain ⟨⟨T₀, hT₀⟩, -, hmax⟩ :=
    (@Finite.wellFounded_of_trans_of_irrefl S inferInstance r htrans hirr).has_min Set.univ
      ⟨⟨T₁, Finset.mem_filter.mpr ⟨hT₁, hg⟩⟩, trivial⟩
  obtain ⟨hT₀s, hg₀⟩ := Finset.mem_filter.mp hT₀
  have hzero : ∀ T ∈ s, T ≠ T₀ →
      (g T • polytabloid (R := R) T.toTableau).coeff (tabloid T₀.toTableau) = 0 := by
    intro T hTs hTne
    rcases eq_or_ne (g T) 0 with h0 | h0
    · simp [h0]
    have hvanish : (polytabloid (R := R) T.toTableau).coeff (tabloid T₀.toTableau) = 0 := by
      refine polytabloid_coeff_eq_zero_of_forall_ne _ fun q hq hcontra ↦ ?_
      have hdom : TabloidDominates T.toTableau T₀.toTableau :=
        (tabloidDominates_congr rfl (by rw [tabloid_relabel, hcontra])).mp
          (tabloidDominates_relabel_of_mem_colSubgroup T hq)
      exact hmax ⟨T, Finset.mem_filter.mpr ⟨hTs, h0⟩⟩ trivial
        ⟨hdom, fun h ↦ hTne (congrArg Subtype.val h)⟩
    simp [hvanish]
  have hcoeff :
      (∑ T ∈ s, g T • polytabloid (R := R) T.toTableau).coeff (tabloid T₀.toTableau) = 0 := by
    rw [hsum]; simp
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem T₀ hT₀s hzero] at hcoeff
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, polytabloid_coeff_tabloid,
    smul_eq_mul, mul_one] at hcoeff
  exact hg₀ hcoeff

end LinearIndependence

section Straightening

/-- Coefficientwise `Int.castAddHom` maps the integral polytabloid `polytabloid (R := ℤ) t` to
`polytabloid (R := R) t` over any commutative ring `R`. -/
theorem map_intCast_polytabloid (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    MonoidAlgebra.map (Int.castAddHom R) (polytabloid (R := ℤ) t) =
      polytabloid (R := R) t := by
  simp [polytabloid_eq_sum, MonoidAlgebra.map_sum, MonoidAlgebra.smul_single,
    MonoidAlgebra.map_single]

private theorem map_intCast_zsmul {M R : Type*} [CommRing R] (z : ℤ)
    (x : MonoidAlgebra ℤ M) :
    MonoidAlgebra.map (Int.castAddHom R) (z • x) =
      (z : R) • MonoidAlgebra.map (Int.castAddHom R) x := by ext m; simp

private theorem map_nsmul' {M R S : Type*} [Ring R] [Ring S] (f : R →+ S)
    (n : ℕ) (x : MonoidAlgebra R M) :
    MonoidAlgebra.map f (n • x) = n • MonoidAlgebra.map f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, MonoidAlgebra.map_add, ih]

/-- The Garnir element relation lifted from `ℚ` to `ℤ`. -/
theorem card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero_int
    {μ : YoungDiagram} (t : YoungTableau μ) {X : Finset (Fin μ.card)} {r : ℕ}
    (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card)
    [DecidablePred fun σ : Equiv.Perm (Fin μ.card) ↦ ∀ k ∉ X, σ k = k]
    [DecidablePred (· ∈ colSubgroup t)] :
    ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t} :
        Finset (Equiv.Perm (Fin μ.card))).card • polytabloid (R := ℤ) t +
      ∑ σ ∈ ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t} :
          Finset (Equiv.Perm (Fin μ.card))),
        (Equiv.Perm.sign σ : ℤ) • polytabloid (R := ℤ) (relabel σ t) = 0 := by
  apply MonoidAlgebra.map_injective (Int.castAddHom ℚ) Int.cast_injective
  rw [MonoidAlgebra.map_zero, MonoidAlgebra.map_add, map_nsmul', map_intCast_polytabloid,
    MonoidAlgebra.map_sum]
  simp_rw [map_intCast_zsmul, map_intCast_polytabloid]
  convert card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero t hX hcard

/-- The Garnir element relation lifted from `ℤ` to any commutative ring `R`. -/
theorem card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero_commRing
    (R : Type*) [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ}
    (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card)
    [DecidablePred fun σ : Equiv.Perm (Fin μ.card) ↦ ∀ k ∉ X, σ k = k]
    [DecidablePred (· ∈ colSubgroup t)] :
    ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t} :
        Finset (Equiv.Perm (Fin μ.card))).card • polytabloid (R := R) t +
      ∑ σ ∈ ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t} :
          Finset (Equiv.Perm (Fin μ.card))),
        ((Equiv.Perm.sign σ : ℤ) : R) • polytabloid (R := R) (relabel σ t) = 0 := by
  simpa only [MonoidAlgebra.map_zero, MonoidAlgebra.map_add, map_nsmul', map_intCast_polytabloid,
    MonoidAlgebra.map_sum, map_intCast_zsmul] using
    congrArg (MonoidAlgebra.map (Int.castAddHom R))
      (card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero_int t hX hcard)

/-- The permutations supported in `X` and preserving the columns of `t` form the subgroup
`fixingSubgroup (Equiv.Perm (Fin μ.card)) (Xᶜ) ⊓ colSubgroup t`, so their count divides
`μ.card !`. -/
theorem card_fixing_inter_colSubgroup_dvd_factorial {μ : YoungDiagram} (t : YoungTableau μ)
    (X : Finset (Fin μ.card))
    [DecidablePred fun σ : Equiv.Perm (Fin μ.card) ↦ ∀ k ∉ X, σ k = k]
    [DecidablePred (· ∈ colSubgroup t)] :
    ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t} :
        Finset (Equiv.Perm (Fin μ.card))).card ∣ μ.card.factorial := by
  let H : Subgroup (Equiv.Perm (Fin μ.card)) :=
    fixingSubgroup (Equiv.Perm (Fin μ.card)) ((X : Set (Fin μ.card))ᶜ) ⊓ colSubgroup t
  have hmem : ∀ σ, σ ∈ ({σ : Equiv.Perm (Fin μ.card) |
        (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t} : Finset _) ↔ σ ∈ H := fun σ ↦ by
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_inf,
      mem_fixingSubgroup_iff, Set.mem_compl_iff, Finset.mem_coe, Equiv.Perm.smul_def]
  have hcard : ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t} :
        Finset (Equiv.Perm (Fin μ.card))).card = Nat.card H := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun σ ↦ ⟨σ.1, (hmem σ.1).mp σ.2⟩,
      fun σ ↦ ⟨σ.1, (hmem σ.1).mpr σ.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa only [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin μ.card)),
    Fintype.card_perm, Fintype.card_fin, hcard] using Subgroup.card_subgroup_dvd_card H

/-- Integral Garnir straightening step: `μ.card ! • polytabloid (R := ℤ) t` lies in the `ℤ`-span
of `polytabloid (R := ℤ) (relabel σ t)` for permutations `σ` supported in `X` outside
`colSubgroup t`. -/
theorem factorial_smul_polytabloid_mem_span_polytabloid_relabel_int {μ : YoungDiagram}
    (t : YoungTableau μ) {X : Finset (Fin μ.card)} {r : ℕ}
    (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card) :
    (μ.card.factorial : ℤ) • polytabloid (R := ℤ) t ∈ Submodule.span ℤ
      ((fun σ ↦ polytabloid (R := ℤ) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t}) := by
  classical
  set S : Finset (Equiv.Perm (Fin μ.card)) :=
    {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t}
  have hrel := card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero_int t hX hcard
  have hmemS : S.card • polytabloid (R := ℤ) t ∈ Submodule.span ℤ
      ((fun σ ↦ polytabloid (R := ℤ) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t}) := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact neg_mem (Submodule.sum_mem _ fun σ hσ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, (Finset.mem_filter.mp hσ).2, rfl⟩))
  obtain ⟨q, hq⟩ := card_fixing_inter_colSubgroup_dvd_factorial t X
  rw [hq, Nat.cast_mul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  exact Submodule.smul_mem _ (q : ℤ) hmemS

/-- Integral Garnir straightening step at a Garnir set `garnirSet t i j`. -/
theorem factorial_smul_polytabloid_mem_span_polytabloid_relabel_garnirSet_int
    {μ : YoungDiagram} (t : YoungTableau μ) {i j : ℕ} (h : (i, j + 1) ∈ μ) :
    (μ.card.factorial : ℤ) • polytabloid (R := ℤ) t ∈ Submodule.span ℤ
      ((fun σ ↦ polytabloid (R := ℤ) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
          (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j}) := by
  convert factorial_smul_polytabloid_mem_span_polytabloid_relabel_int t
    (fun _ hk ↦ colLen_colIndex_le_colLen_of_mem_garnirSet hk)
    (by rw [card_garnirSet t h]; exact Nat.lt_succ_self _) using 3
  ext σ
  exact (and_congr_right fun hσ ↦ not_congr (mem_colSubgroup_iff_image_garnirSetLeft_eq hσ)).symm

private def colMoment {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  ∑ k : Fin μ.card, colIndex t k * (k : ℕ)

private def rowMoment {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  ∑ k : Fin μ.card, rowIndex t k * (k : ℕ)

private def straightWeight {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  (μ.card ^ 3 + 1) * colMoment t + rowMoment t

private def straightBound (μ : YoungDiagram) : ℕ := (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3

private theorem rowIndex_le_card {μ : YoungDiagram} (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex t k ≤ μ.card :=
  le_of_lt ((rowIndex_lt_colLen_zero t k).trans_le (by
    rw [YoungDiagram.colLen_eq_card]; exact Finset.card_le_card (Finset.filter_subset _ _)))

private theorem colIndex_le_card {μ : YoungDiagram} (t : YoungTableau μ) (k : Fin μ.card) :
    colIndex t k ≤ μ.card :=
  le_of_lt ((colIndex_lt_rowLen t k).trans_le (by
    rw [YoungDiagram.rowLen_eq_card]; exact Finset.card_le_card (Finset.filter_subset _ _)))

private theorem colMoment_le {μ : YoungDiagram} (t : YoungTableau μ) : colMoment t ≤ μ.card ^ 3 :=
  (Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (colIndex_le_card t k)
    (le_of_lt k.isLt)).trans_eq (by simp [pow_three])

private theorem rowMoment_le {μ : YoungDiagram} (t : YoungTableau μ) : rowMoment t ≤ μ.card ^ 3 :=
  (Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (rowIndex_le_card t k)
    (le_of_lt k.isLt)).trans_eq (by simp [pow_three])

private theorem straightWeight_le {μ : YoungDiagram} (t : YoungTableau μ) :
    straightWeight t ≤ straightBound μ :=
  Nat.add_le_add (Nat.mul_le_mul le_rfl (colMoment_le t)) (rowMoment_le t)

private theorem colMoment_relabel {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) :
    colMoment (relabel σ t) = ∑ k : Fin μ.card, colIndex t k * ((σ k : Fin μ.card) : ℕ) := by
  simp only [colMoment, colIndex_relabel]
  rw [← Equiv.sum_comp σ fun k ↦ colIndex t (σ⁻¹ k) * (k : ℕ)]; simp

private theorem rowMoment_relabel {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) :
    rowMoment (relabel σ t) = ∑ k : Fin μ.card, rowIndex t k * ((σ k : Fin μ.card) : ℕ) := by
  simp only [rowMoment, rowIndex_relabel]
  rw [← Equiv.sum_comp σ fun k ↦ rowIndex t (σ⁻¹ k) * (k : ℕ)]; simp

private theorem straightWeight_lt_of_colMoment_lt {μ : YoungDiagram} {t t' : YoungTableau μ}
    (h : colMoment t < colMoment t') : straightWeight t < straightWeight t' := by
  have hr := rowMoment_le t
  have hc := Nat.mul_le_mul_left (μ.card ^ 3 + 1) h; rw [Nat.mul_succ] at hc
  unfold straightWeight; omega

private theorem straightWeight_lt_of_swap {μ : YoungDiagram} {t : YoungTableau μ}
    {x y : Fin μ.card} (hcol : colIndex t x = colIndex t y)
    (hrow : rowIndex t x < rowIndex t y) (hyx : y < x) :
    straightWeight t < straightWeight (relabel (Equiv.swap x y) t) := by
  have hc := sum_swap_apply_add (fun k l ↦ colIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  have hr := sum_swap_apply_add (fun k l ↦ rowIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  rw [hcol] at hc
  have hcol' : colMoment (relabel (Equiv.swap x y) t) = colMoment t := by
    rw [colMoment_relabel, colMoment]
    exact Nat.add_right_cancel (m := colIndex t y * (x : ℕ) + colIndex t y * (y : ℕ))
      (by rw [hc]; ring)
  have hrow' : rowMoment t < rowMoment (relabel (Equiv.swap x y) t) := by
    rw [rowMoment_relabel]
    have hstep := Nat.add_lt_add_left (mul_add_mul_lt_mul_add_mul hrow (Fin.lt_def.mp hyx))
      (rowMoment t)
    rw [rowMoment, ← hr] at hstep; exact lt_of_add_lt_add_right hstep
  rw [straightWeight, straightWeight, hcol']; exact Nat.add_lt_add_left hrow' _

private theorem lt_of_mem_garnirSet {μ : YoungDiagram} {t : YoungTableau μ} {i j : ℕ}
    {x y : Fin μ.card}
    (hinc : ∀ p q : Fin μ.card, colIndex t p = colIndex t q → rowIndex t p < rowIndex t q → p < q)
    (hxr : rowIndex t x = i) (hxc : colIndex t x = j) (hyr : rowIndex t y = i)
    (hyc : colIndex t y = j + 1) (hyx : y < x) {a b : Fin μ.card}
    (ha : a ∈ garnirSetLeft t i j) (hb : b ∈ garnirSet t i j \ garnirSetLeft t i j) :
    b < a := by
  obtain ⟨hac, hai⟩ := mem_garnirSetLeft.mp ha
  obtain ⟨hbmem, hbnot⟩ := Finset.mem_sdiff.mp hb
  have hbc := colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft hbmem hbnot
  have hbi : rowIndex t b ≤ i := by
    rcases mem_garnirSet.mp hbmem with h | h
    · exact absurd h.1 (by omega)
    · exact h.2
  have hxa : x ≤ a := by
    rcases eq_or_lt_of_le hai with h | h
    · exact le_of_eq (rowIndex_colIndex_injective t (Prod.ext (hxr.trans h) (hxc.trans hac.symm)))
    · exact le_of_lt (hinc x a (by rw [hxc, hac]) (by omega))
  have hby : b ≤ y := by
    rcases eq_or_lt_of_le hbi with h | h
    · exact le_of_eq
        (rowIndex_colIndex_injective t (Prod.ext (h.trans hyr.symm) (hbc.trans hyc.symm)))
    · exact le_of_lt (hinc b y (by rw [hbc, hyc]) (by omega))
  exact lt_of_le_of_lt hby (lt_of_lt_of_le hyx hxa)

private theorem sum_colIndex_garnirSet {μ : YoungDiagram} (t : YoungTableau μ) (i j : ℕ)
    (g : Fin μ.card → ℕ) :
    ∑ k ∈ garnirSet t i j, colIndex t k * g k =
      j * (∑ k ∈ garnirSet t i j, g k) + ∑ k ∈ garnirSet t i j \ garnirSetLeft t i j, g k := by
  classical
  have hAX := garnirSetLeft_subset_garnirSet t i j
  have hBc : ∀ k ∈ garnirSet t i j \ garnirSetLeft t i j, colIndex t k * g k = (j + 1) * g k :=
    fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
      rw [colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft hk1 hk2]
  have hAc : ∀ k ∈ garnirSetLeft t i j, colIndex t k * g k = j * g k :=
    fun k hk ↦ by rw [(mem_garnirSetLeft.mp hk).1]
  rw [← Finset.sum_sdiff hAX, ← Finset.sum_sdiff (f := g) hAX, Finset.sum_congr rfl hBc,
    Finset.sum_congr rfl hAc, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private theorem colMoment_lt_of_garnir {μ : YoungDiagram} {t : YoungTableau μ} {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ garnirSet t i j, σ k = k)
    (himg : (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j)
    (hlt : ∀ a ∈ garnirSetLeft t i j, ∀ b ∈ garnirSet t i j \ garnirSetLeft t i j,
      (b : ℕ) < (a : ℕ)) :
    colMoment t < colMoment (relabel σ t) := by
  classical
  have hAX := garnirSetLeft_subset_garnirSet t i j
  have hmemX : ∀ k ∈ garnirSet t i j, σ k ∈ garnirSet t i j := fun k hk ↦ by
    by_contra hnot
    have heq : σ k = k := σ.injective (hfix _ hnot); rw [heq] at hnot; exact hnot hk
  have hXimg : (garnirSet t i j).image σ = garnirSet t i j :=
    Finset.eq_of_subset_of_card_le
      (fun _ hz ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz; exact hmemX k hk)
      (le_of_eq (Finset.card_image_of_injective _ σ.injective).symm)
  have hout : ∀ k ∈ (garnirSet t i j)ᶜ,
      colIndex t k * ((σ k : Fin μ.card) : ℕ) = colIndex t k * (k : ℕ) :=
    fun k hk ↦ by rw [hfix k (Finset.mem_compl.mp hk)]
  have hsum : ∀ g : Fin μ.card → ℕ, ∑ k : Fin μ.card, colIndex t k * g k =
      (∑ k ∈ garnirSet t i j, colIndex t k * g k) +
        ∑ k ∈ (garnirSet t i j)ᶜ, colIndex t k * g k :=
    fun g ↦ (Finset.sum_add_sum_compl _ _).symm
  have himage : ∑ k ∈ garnirSet t i j \ garnirSetLeft t i j, ((σ k : Fin μ.card) : ℕ) =
      ∑ z ∈ (garnirSet t i j \ garnirSetLeft t i j).image σ, (z : ℕ) :=
    (Finset.sum_image fun _ _ _ _ hxy ↦ σ.injective hxy).symm
  have hfull : ∑ k ∈ garnirSet t i j, ((σ k : Fin μ.card) : ℕ) =
      ∑ k ∈ garnirSet t i j, (k : ℕ) := by
    have h := Finset.sum_image (f := fun z : Fin μ.card ↦ (z : ℕ))
      (s := garnirSet t i j) (g := σ) (fun _ _ _ _ hxy ↦ σ.injective hxy)
    rw [hXimg] at h; exact h.symm
  have hkey := sum_lt_sum_image_sdiff Fin.val hAX hXimg himg hlt
  rw [colMoment_relabel, colMoment, hsum fun k ↦ ((σ k : Fin μ.card) : ℕ),
    hsum fun k ↦ (k : ℕ), Finset.sum_congr rfl hout,
    sum_colIndex_garnirSet t i j fun k ↦ ((σ k : Fin μ.card) : ℕ),
    sum_colIndex_garnirSet t i j fun k ↦ (k : ℕ), hfull, himage]; omega

private theorem exists_adjacent_row_inversion {μ : YoungDiagram} (t : YoungTableau μ) :
    ∀ (n : ℕ) (x y : Fin μ.card), colIndex t y - colIndex t x ≤ n →
      rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → y < x →
      ∃ u v : Fin μ.card,
        rowIndex t u = rowIndex t v ∧ colIndex t v = colIndex t u + 1 ∧ v < u := by
  intro n; induction n with
  | zero => intro x y hn _ hcol _; omega
  | succ n ih =>
    intro x y hn hrow hcol hyx
    by_cases hadj : colIndex t y = colIndex t x + 1
    · exact ⟨x, y, hrow, hadj, hyx⟩
    · have hcell : (rowIndex t x, colIndex t y) ∈ μ := by
        rw [hrow]; exact rowIndex_colIndex_mem t y
      have hmem : (rowIndex t x, colIndex t x + 1) ∈ μ := μ.up_left_mem le_rfl hcol hcell
      obtain ⟨z, hzr, hzc⟩ := exists_rowIndex_colIndex t hmem
      rcases lt_trichotomy z x with hzx | hzx | hzx
      · exact ⟨x, z, hzr.symm, hzc, hzx⟩
      · exact absurd hzc (by rw [hzx]; omega)
      · refine ih z y (by omega) (by rw [hzr, hrow]) (by omega) (hyx.trans hzx)

private theorem factorial_smul_polytabloid_mem_span_of_lt_int {μ : YoungDiagram}
    (t : YoungTableau μ)
    (hns : ¬ ((∀ x y : Fin μ.card,
          colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y) ∧
        ∀ x y : Fin μ.card, rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y)) :
    (μ.card.factorial : ℤ) • polytabloid (R := ℤ) t ∈ Submodule.span ℤ
      {v | ∃ t' : YoungTableau μ,
        straightWeight t < straightWeight t' ∧ v = polytabloid (R := ℤ) t'} := by
  classical
  by_cases hinc : ∀ x y : Fin μ.card,
      colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y
  · have hrowfail : ¬ ∀ x y : Fin μ.card,
        rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y := fun h ↦ hns ⟨hinc, h⟩
    push Not at hrowfail; obtain ⟨x, y, hrow, hcol, hyx⟩ := hrowfail
    have hne : x ≠ y := fun h ↦ absurd (congrArg (colIndex t) h) hcol.ne
    obtain ⟨u, v, huv, hadj, hvu⟩ := exists_adjacent_row_inversion t _ x y le_rfl hrow hcol
      (lt_of_le_of_ne hyx (Ne.symm hne))
    have hcell : (rowIndex t u, colIndex t u + 1) ∈ μ := by
      have h := rowIndex_colIndex_mem t v; rwa [← huv, hadj] at h
    refine (Submodule.span_le.mpr ?_)
      (factorial_smul_polytabloid_mem_span_polytabloid_relabel_garnirSet_int t hcell)
    rintro _ ⟨σ, ⟨hfix, himg⟩, rfl⟩
    refine Submodule.subset_span ⟨relabel σ t, straightWeight_lt_of_colMoment_lt
      (colMoment_lt_of_garnir hfix himg fun a ha b hb ↦
        Fin.lt_def.mp (lt_of_mem_garnirSet hinc rfl rfl huv.symm hadj hvu ha hb)), rfl⟩
  · push Not at hinc; obtain ⟨x, y, hcol, hrow, hyx⟩ := hinc
    have hne : x ≠ y := fun h ↦ absurd (congrArg (rowIndex t) h) hrow.ne
    have hswap : Equiv.swap x y ∈ colSubgroup t := by
      rw [mem_colSubgroup]; intro k
      rcases eq_or_ne k x with rfl | hkx; · rw [Equiv.swap_apply_left, hcol]
      rcases eq_or_ne k y with rfl | hky; · rw [Equiv.swap_apply_right, hcol]
      · rw [Equiv.swap_apply_of_ne_of_ne hkx hky]
    have hsign : polytabloid (R := ℤ) (relabel (Equiv.swap x y) t) = -polytabloid (R := ℤ) t := by
      rw [polytabloid_relabel_of_mem_colSubgroup hswap, Equiv.Perm.sign_swap hne]; simp
    have hmem' : polytabloid (R := ℤ) (relabel (Equiv.swap x y) t) ∈ Submodule.span ℤ
        {v | ∃ t' : YoungTableau μ,
          straightWeight t < straightWeight t' ∧ v = polytabloid (R := ℤ) t'} :=
      Submodule.subset_span
        ⟨_, straightWeight_lt_of_swap hcol hrow (lt_of_le_of_ne hyx (Ne.symm hne)), rfl⟩
    rw [hsign] at hmem'; exact Submodule.smul_mem _ _ (by simpa using neg_mem hmem')

/-- Upper bound `(μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3` on straightening steps, giving
a uniform denominator power `(μ.card !)^straightPowerBound μ` for integral straightening. -/
@[expose] def straightPowerBound (μ : YoungDiagram) : ℕ :=
  (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3

theorem straightPowerBound_eq (μ : YoungDiagram) :
    straightPowerBound μ = (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3 := rfl

/-- **Integral Garnir straightening with denominator bound**: multiplying any integral polytabloid
by `(μ.card !)^straightPowerBound μ` puts it in the `ℤ`-span of the standard polytabloids. -/
theorem factorial_pow_smul_polytabloid_mem_span_standard_int {μ : YoungDiagram}
    (t : YoungTableau μ) :
    ((μ.card.factorial : ℤ) ^ straightPowerBound μ) • polytabloid (R := ℤ) t ∈
      Submodule.span ℤ
        (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := ℤ) T.toTableau) := by
  classical
  set S : Submodule ℤ (permutationModule (R := ℤ) (shapePartition μ)).V :=
    Submodule.span ℤ
      (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := ℤ) T.toTableau)
  suffices H : ∀ (N : ℕ) (t : YoungTableau μ), straightBound μ - straightWeight t ≤ N →
      ((μ.card.factorial : ℤ) ^ N) • polytabloid (R := ℤ) t ∈ S from
    H (straightPowerBound μ) t (Nat.sub_le _ _)
  intro N; induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t ht
    by_cases hstd : (∀ x y : Fin μ.card,
          colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y) ∧
        ∀ x y : Fin μ.card, rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y
    · obtain ⟨T, rfl⟩ := (exists_standardYoungTableau_toTableau_eq_iff t).mpr hstd
      exact S.smul_mem _ (Submodule.subset_span ⟨T, rfl⟩)
    · have hstep := factorial_smul_polytabloid_mem_span_of_lt_int t hstd
      cases N with
      | zero =>
        have hempty : {v | ∃ t' : YoungTableau μ,
            straightWeight t < straightWeight t' ∧ v = polytabloid (R := ℤ) t'} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_exists, not_and]
          intro t' hlt _; have hw := straightWeight_le t'; omega
        rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hstep
        rw [(smul_eq_zero.mp hstep).resolve_left
          (Int.natCast_ne_zero.mpr μ.card.factorial_ne_zero), smul_zero]; exact S.zero_mem
      | succ M =>
        have hpow_mem : ∀ v ∈ Submodule.span ℤ {v | ∃ t' : YoungTableau μ,
            straightWeight t < straightWeight t' ∧ v = polytabloid (R := ℤ) t'},
            ((μ.card.factorial : ℤ) ^ M) • v ∈ S := by
          intro v hv; induction hv using Submodule.span_induction with
          | mem _ hv =>
            obtain ⟨t', hlt, rfl⟩ := hv
            refine ih M (Nat.lt_succ_self M) t' ?_; have hw := straightWeight_le t'; omega
          | zero => rw [smul_zero]; exact S.zero_mem
          | add _ _ _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
          | smul c _ _ hx => rw [smul_comm]; exact S.smul_mem c hx
        have hmul := hpow_mem _ hstep; rwa [smul_smul, ← pow_succ] at hmul

/-- **Straightening over any commutative ring `R` in which `μ.card !` is a unit**: every
polytabloid lies in the `R`-span of the standard polytabloids. -/
theorem polytabloid_mem_span_polytabloid_standard_commRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ) :
    polytabloid (R := R) t ∈ Submodule.span R
      (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
  have hmap_mem : ∀ v ∈ Submodule.span ℤ
      (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := ℤ) T.toTableau),
      MonoidAlgebra.map (Int.castAddHom R) v ∈ Submodule.span R
        (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
    intro v hv; induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨T, rfl⟩ := hx; rw [map_intCast_polytabloid]; exact Submodule.subset_span ⟨T, rfl⟩
    | zero => rw [MonoidAlgebra.map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [MonoidAlgebra.map_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [map_intCast_zsmul]; exact Submodule.smul_mem _ _ hx
  have hmap := hmap_mem _ (factorial_pow_smul_polytabloid_mem_span_standard_int t)
  rw [map_intCast_zsmul, map_intCast_polytabloid] at hmap
  have hpow : IsUnit ((((μ.card.factorial : ℤ) ^ straightPowerBound μ : ℤ) : R)) := by
    simpa using hfac.pow (straightPowerBound μ)
  have hinv : ((hpow.unit⁻¹ : Rˣ) : R) *
      ((((μ.card.factorial : ℤ) ^ straightPowerBound μ : ℤ) : R)) = 1 := by
    nth_rw 2 [← hpow.unit_spec]; simp
  have hsmul := Submodule.smul_mem _ ((hpow.unit⁻¹ : Rˣ) : R) hmap
  rwa [smul_smul, hinv, one_smul] at hsmul

end Straightening

section StandardBasis

/-- **The standard polytabloids span `S^μ` over any commutative ring `R` with `μ.card !` a unit.**
-/
theorem spechtSubrepresentation_eq_span_standard_commRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) :
    (spechtSubrepresentation (R := R) μ).toSubmodule =
      Submodule.span R
        (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [spechtSubrepresentation_toSubmodule]
    refine Submodule.span_le.mpr ?_; rintro _ ⟨t, rfl⟩
    exact polytabloid_mem_span_polytabloid_standard_commRing R hfac t
  · rintro _ ⟨T, rfl⟩; exact polytabloid_mem_spechtSubrepresentation _

/-- **The standard basis of `spechtSubrepresentation (R := R) μ` over `[CommRing R]`** when
`μ.card !` is a unit in `R`. -/
noncomputable def spechtSubrepresentationStandardBasisCommRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) :
    Module.Basis (StandardYoungTableau μ) R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  (Module.Basis.span (linearIndependent_polytabloid_commRing R μ)).map
    (LinearEquiv.ofEq _ _ (spechtSubrepresentation_eq_span_standard_commRing R hfac).symm)

@[simp] theorem coe_spechtSubrepresentationStandardBasisCommRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R))
    (T : StandardYoungTableau μ) :
    (dsimp% only (spechtSubrepresentationStandardBasisCommRing R hfac T :
        (permutationModule (R := R) (shapePartition μ)).V)) =
      polytabloid (R := R) T.toTableau := by simp [spechtSubrepresentationStandardBasisCommRing]

/-- **The standard basis of `spechtModule (R := R) μ` over `[CommRing R]`** when `n!` is a unit in
`R`. -/
noncomputable def spechtModuleStandardBasisCommRing (R : Type*) [CommRing R] {n : ℕ}
    (hfac : IsUnit ((n.factorial : ℕ) : R)) (μ : n.Partition) :
    Module.Basis (StandardYoungTableau (YoungDiagram.ofPartition μ)) R
      (spechtModule (R := R) μ) :=
  spechtSubrepresentationStandardBasisCommRing R (by rwa [YoungDiagram.card_ofPartition μ])

@[simp] theorem coe_spechtModuleStandardBasisCommRing (R : Type*) [CommRing R] {n : ℕ}
    (hfac : IsUnit ((n.factorial : ℕ) : R)) (μ : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (dsimp% only [FGModuleCat.of_carrier]
        (spechtModuleStandardBasisCommRing R hfac μ T :
          (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).V)) =
      polytabloid (R := R) T.toTableau :=
  coe_spechtSubrepresentationStandardBasisCommRing R (by rwa [YoungDiagram.card_ofPartition μ]) T

/-- **The rank of `spechtSubrepresentation (R := R) μ` is `f^μ`** when `μ.card !` is a unit. -/
theorem finrank_spechtSubrepresentation_commRing (R : Type*) [CommRing R] [StrongRankCondition R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) :
    Module.finrank R (spechtSubrepresentation (R := R) μ).toSubmodule = standardCount μ := by
  rw [standardCount_def]
  exact Module.finrank_eq_card_basis (spechtSubrepresentationStandardBasisCommRing R hfac)

/-- **The rank of `spechtModule (R := R) μ` is `f^μ`** when `n!` is a unit in `R`. -/
theorem finrank_spechtModule_commRing (R : Type*) [CommRing R] [StrongRankCondition R] {n : ℕ}
    (hfac : IsUnit ((n.factorial : ℕ) : R)) (μ : n.Partition) :
    Module.finrank R (spechtModule (R := R) μ) = standardCount (YoungDiagram.ofPartition μ) :=
  finrank_spechtSubrepresentation_commRing R (by rwa [YoungDiagram.card_ofPartition μ])

end StandardBasis

section IdealAndSignTranspose

/-- The principal left ideal `R[S_n] c_t` generated by the Young symmetrizer of `t` over a
commutative ring `R`. -/
noncomputable def spechtIdealCommRing (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) : Ideal (MonoidAlgebra R (Equiv.Perm (Fin μ.card))) :=
  Ideal.span {youngSymmetrizer (R := R) t}

@[simp] theorem mem_spechtIdealCommRing_iff (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) :
    x ∈ spechtIdealCommRing R t ↔
      ∃ a : MonoidAlgebra R (Equiv.Perm (Fin μ.card)), a * youngSymmetrizer (R := R) t = x := by
  rw [spechtIdealCommRing, Ideal.mem_span_singleton']

/-- The representation of `Equiv.Perm (Fin μ.card)` carried by `spechtIdealCommRing R t`. -/
noncomputable abbrev spechtIdealRepCommRing (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) : Representation R (Equiv.Perm (Fin μ.card)) (spechtIdealCommRing R t) :=
  Representation.ofModule' (spechtIdealCommRing R t)

@[simp] theorem spechtIdealRepCommRing_apply_coe (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (g : Equiv.Perm (Fin μ.card)) (x : spechtIdealCommRing R t) :
    ((spechtIdealRepCommRing R t g x : spechtIdealCommRing R t) :
        MonoidAlgebra R (Equiv.Perm (Fin μ.card))) =
      MonoidAlgebra.single g 1 * (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) := by
  rw [TauCeti.Representation.ofModule'_apply, Submodule.coe_smul, smul_eq_mul]

private theorem mapRingHom_rowSymmetrizer {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {μ : YoungDiagram} (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) f (rowSymmetrizer (R := R) t) =
      rowSymmetrizer (R := S) t := by
  rw [rowSymmetrizer_def, rowSymmetrizer_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single]

private theorem mapRingHom_columnAntisymmetrizer {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {μ : YoungDiagram} (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) f (columnAntisymmetrizer (R := R) t) =
      columnAntisymmetrizer (R := S) t := by
  rw [columnAntisymmetrizer_def, columnAntisymmetrizer_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, MonoidAlgebra.mapRingHom_single]

private theorem mapRingHom_youngSymmetrizer {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {μ : YoungDiagram} (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) f (youngSymmetrizer (R := R) t) =
      youngSymmetrizer (R := S) t := by
  rw [youngSymmetrizer_def, youngSymmetrizer_def, map_mul, mapRingHom_rowSymmetrizer,
    mapRingHom_columnAntisymmetrizer]

private theorem map_asAlgebraHom_permutationModule {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {μ : YoungDiagram} (a : MonoidAlgebra R (Equiv.Perm (Fin μ.card)))
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    MonoidAlgebra.map f.toAddMonoidHom
        ((permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom a v) =
      (permutationModule (R := S) (shapePartition μ)).ρ.asAlgebraHom
        (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) f a)
        (MonoidAlgebra.map f.toAddMonoidHom v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, MonoidAlgebra.map_add, hx, hy, map_add,
      LinearMap.add_apply]
  | single g r =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hv₁ hv₂ =>
      rw [map_add, MonoidAlgebra.map_add, hv₁, hv₂, MonoidAlgebra.map_add, map_add]
    | single q s =>
      simp [Representation.asAlgebraHom_single, Representation.ofMulAction_single,
        MonoidAlgebra.smul_single, map_mul]

/-- **Essential idempotence of the Young symmetrizer over any commutative ring `R`**, lifted from
`ℚ` through `ℤ`: `c_t * c_t = (∏_{c ∈ μ} hookLength μ c) • c_t`. -/
theorem youngSymmetrizer_sq_eq_prod_hookLength_commRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    youngSymmetrizer (R := R) t * youngSymmetrizer (R := R) t =
      (∏ c ∈ μ.cells, μ.hookLength c) • youngSymmetrizer (R := R) t := by
  have hZ : youngSymmetrizer (R := ℤ) t * youngSymmetrizer (R := ℤ) t =
      (∏ c ∈ μ.cells, μ.hookLength c) • youngSymmetrizer (R := ℤ) t := by
    apply MonoidAlgebra.map_injective (Int.castRingHom ℚ : ℤ →+ ℚ) Int.cast_injective
    change MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) (Int.castRingHom ℚ) _ =
      MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) (Int.castRingHom ℚ) _
    rw [map_mul, map_nsmul, mapRingHom_youngSymmetrizer, youngSymmetrizer_sq_eq_prod_hookLength,
      ← Nat.cast_prod, Nat.cast_smul_eq_nsmul]
  have hR := congrArg (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin μ.card)) (Int.castRingHom R)) hZ
  rwa [map_mul, map_nsmul, mapRingHom_youngSymmetrizer] at hR

private theorem asAlgebraHom_colAntisymm_mul_youngSymmetrizer_tabloid_rat {μ : YoungDiagram}
    (t : YoungTableau μ) :
    (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := ℚ) t * youngSymmetrizer (R := ℚ) t)
        (MonoidAlgebra.single (tabloid t) 1) =
      (∏ c ∈ μ.cells, μ.hookLength c) • polytabloid (R := ℚ) t := by
  obtain ⟨κ, hκ⟩ := exists_eq_smul_polytabloid t
    ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
      (youngSymmetrizer (R := ℚ) t) (MonoidAlgebra.single (tabloid t) 1))
  have hact : (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
      (columnAntisymmetrizer (R := ℚ) t * youngSymmetrizer (R := ℚ) t)
      (MonoidAlgebra.single (tabloid t) 1) = κ • polytabloid (R := ℚ) t := by
    rw [map_mul, mul_apply_eq_comp]; exact hκ
  have hrow := congrArg
    ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom (rowSymmetrizer (R := ℚ) t))
    hact
  rw [polytabloid_def] at hrow
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, ← youngSymmetrizer_def,
    youngSymmetrizer_sq_eq_prod_hookLength, map_smul, LinearMap.smul_apply, map_smul,
    ← mul_apply_eq_comp, ← map_mul, ← youngSymmetrizer_def] at hrow
  have hcoeff := congrArg (fun x : (permutationModule (R := ℚ) (shapePartition μ)).V ↦
    x.coeff (tabloid t)) hrow
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, youngSymmetrizer_smul_tabloid_coeff_tabloid] at hcoeff
  have hrow_ne : (Nat.card (rowSubgroup t) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  have hκeq : κ = ∏ c ∈ μ.cells, (μ.hookLength c : ℚ) := (mul_right_cancel₀ hrow_ne hcoeff).symm
  rw [hact, hκeq, ← Nat.cast_prod, Nat.cast_smul_eq_nsmul]

private theorem map_colAntisymm_youngSymm_tabloid (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    MonoidAlgebra.map (Int.castAddHom R)
        ((permutationModule (R := ℤ) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := ℤ) t * youngSymmetrizer (R := ℤ) t)
          (MonoidAlgebra.single (tabloid t) 1)) =
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t * youngSymmetrizer (R := R) t)
        (MonoidAlgebra.single (tabloid t) 1) := by
  change MonoidAlgebra.map (Int.castRingHom R).toAddMonoidHom _ = _
  rw [map_asAlgebraHom_permutationModule, map_mul, mapRingHom_columnAntisymmetrizer,
    mapRingHom_youngSymmetrizer, MonoidAlgebra.map_single,
    show (Int.castRingHom R).toAddMonoidHom 1 = (1 : R) by simp]

/-- Acting by `b_t * c_t` on `{t}` yields `(∏_{c ∈ μ} hookLength μ c) • e_t` over any
commutative ring `R`. -/
theorem asAlgebraHom_colAntisymm_mul_youngSymmetrizer_tabloid_commRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t * youngSymmetrizer (R := R) t)
        (MonoidAlgebra.single (tabloid t) 1) =
      (∏ c ∈ μ.cells, μ.hookLength c) • polytabloid (R := R) t := by
  have hZ : (permutationModule (R := ℤ) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := ℤ) t * youngSymmetrizer (R := ℤ) t)
        (MonoidAlgebra.single (tabloid t) 1) =
      (∏ c ∈ μ.cells, μ.hookLength c) • polytabloid (R := ℤ) t := by
    apply MonoidAlgebra.map_injective (Int.castAddHom ℚ) Int.cast_injective
    rw [map_colAntisymm_youngSymm_tabloid, map_nsmul', map_intCast_polytabloid]
    exact asAlgebraHom_colAntisymm_mul_youngSymmetrizer_tabloid_rat t
  have hR := congrArg (MonoidAlgebra.map (Int.castAddHom R)) hZ
  rwa [map_colAntisymm_youngSymm_tabloid, map_nsmul', map_intCast_polytabloid] at hR

/-- If `μ.card !` is a unit in `R`, then the product of the hook lengths of `μ` is also a unit
in `R`. -/
theorem isUnit_prod_hookLength_of_isUnit_factorial (R : Type*) [CommRing R] {μ : YoungDiagram}
    (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) :
    IsUnit ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) := by
  obtain ⟨k, hk⟩ := YoungDiagram.prod_hookLength_dvd_factorial μ
  rw [hk, Nat.cast_mul] at hfac; exact isUnit_of_mul_isUnit_left hfac

private theorem asAlgebraHom_mem_spechtSubrepresentation (R : Type*) [CommRing R]
    {μ : YoungDiagram} (a : MonoidAlgebra R (Equiv.Perm (Fin μ.card)))
    {v : (permutationModule (R := R) (shapePartition μ)).V}
    (hv : v ∈ spechtSubrepresentation (R := R) μ) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom a v ∈
      spechtSubrepresentation (R := R) μ :=
  Representation.asAlgebraHom_mem_of_forall_mem _
    (spechtSubrepresentation (R := R) μ).toSubmodule
    (fun g _ hx ↦ (spechtSubrepresentation (R := R) μ).apply_mem_toSubmodule g hx) _ hv a

private theorem youngSymmetrizer_tabloid_mem_commRing (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom (youngSymmetrizer (R := R) t)
        (MonoidAlgebra.single (tabloid t) 1) ∈ spechtSubrepresentation (R := R) μ := by
  rw [youngSymmetrizer_def, map_mul, mul_apply_eq_comp, ← polytabloid_def]
  exact asAlgebraHom_mem_spechtSubrepresentation R _ (polytabloid_mem_spechtSubrepresentation t)

private theorem spechtIdealCommRing_apply_tabloid_mem (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (x : spechtIdealCommRing R t) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) (MonoidAlgebra.single (tabloid t) 1) ∈
      spechtSubrepresentation (R := R) μ := by
  obtain ⟨a, ha⟩ := (mem_spechtIdealCommRing_iff R t x).mp x.property
  rw [← ha, map_mul, mul_apply_eq_comp]
  exact asAlgebraHom_mem_spechtSubrepresentation R a (youngSymmetrizer_tabloid_mem_commRing R t)

private noncomputable def spechtIdealToSubrepCommRing (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    (spechtIdealRepCommRing R t).IntertwiningMap
      (spechtSubrepresentation (R := R) μ).toRepresentation where
  toLinearMap :=
    { toFun := fun x ↦ ⟨(permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) (MonoidAlgebra.single (tabloid t) 1),
        spechtIdealCommRing_apply_tabloid_mem R t x⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp }
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      spechtIdealRepCommRing_apply_coe, map_mul, Representation.asAlgebraHom_single_one,
      mul_apply_eq_comp]; rfl

private noncomputable def tabloidToSpechtIdealSingle (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (q : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    spechtIdealCommRing R t :=
  ⟨MonoidAlgebra.single (q.out * (rowYoungConjugator t)⁻¹) 1 * youngSymmetrizer (R := R) t,
    (mem_spechtIdealCommRing_iff R t _).mpr ⟨_, rfl⟩⟩

private theorem tabloidToSpechtIdealSingle_smul_tabloid (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) (g : Equiv.Perm (Fin μ.card)) :
    (tabloidToSpechtIdealSingle R t (g • tabloid t) :
        MonoidAlgebra R (Equiv.Perm (Fin μ.card))) =
      MonoidAlgebra.single g 1 * youngSymmetrizer (R := R) t := by
  let q := g • tabloid t
  let g' := q.out * (rowYoungConjugator t)⁻¹
  have htab : g' • tabloid t = g • tabloid t := by
    nth_rw 1 [tabloid_def]
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel_right]; exact Quotient.out_eq' q
  have hrow : g⁻¹ * g' ∈ rowSubgroup t := smul_tabloid_eq_iff.mp htab.symm
  have hmul : g' = g * (g⁻¹ * g') := by simp
  change MonoidAlgebra.single g' 1 * youngSymmetrizer (R := R) t = _
  rw [hmul]; nth_rw 1 [show (1 : R) = 1 * 1 from (one_mul 1).symm]
  rw [← MonoidAlgebra.single_mul_single, mul_assoc, mul_youngSymmetrizer_left t ⟨g⁻¹ * g', hrow⟩]

private noncomputable def permModuleToSpechtIdealCommRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ) :
    (permutationModule (R := R) (shapePartition μ)).ρ.IntertwiningMap
      (spechtIdealRepCommRing R t) :=
  let invH : R := (((isUnit_prod_hookLength_of_isUnit_factorial R hfac).unit⁻¹ : Rˣ) : R)
  let b := permutationModuleBasis (R := R) (shapePartition μ)
  { toLinearMap := invH • b.constr R (tabloidToSpechtIdealSingle R t)
    isIntertwining' := fun g ↦ b.ext fun q ↦ by
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
      set h := σ * (rowYoungConjugator t)⁻¹
      have hq : (QuotientGroup.mk σ :
          Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) = h • tabloid t := by
        rw [tabloid_def, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel_right]
      rw [hq]
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [MonoidAlgebra.basis_apply R (h • tabloid t), Representation.ofMulAction_single,
        ← MonoidAlgebra.basis_apply R (g • (h • tabloid t)),
        ← MonoidAlgebra.basis_apply R (h • tabloid t)]
      change invH • (b.constr R (tabloidToSpechtIdealSingle R t)) (b (g • (h • tabloid t))) =
        (spechtIdealRepCommRing R t g)
          (invH • (b.constr R (tabloidToSpechtIdealSingle R t)) (b (h • tabloid t)))
      rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower, spechtIdealRepCommRing_apply_coe, mul_smul_comm]
      congr 1
      rw [← mul_smul g h (tabloid t), tabloidToSpechtIdealSingle_smul_tabloid,
        tabloidToSpechtIdealSingle_smul_tabloid]
      nth_rw 1 [show (1 : R) = 1 * 1 from (one_mul 1).symm]
      rw [← MonoidAlgebra.single_mul_single, mul_assoc] }

private theorem permModuleToSpechtIdealCommRing_smul_tabloid (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ)
    (g : Equiv.Perm (Fin μ.card)) :
    (permModuleToSpechtIdealCommRing R hfac t (MonoidAlgebra.single (g • tabloid t) 1) :
        MonoidAlgebra R (Equiv.Perm (Fin μ.card))) =
      (((isUnit_prod_hookLength_of_isUnit_factorial R hfac).unit⁻¹ : Rˣ) : R) •
        (MonoidAlgebra.single g 1 * youngSymmetrizer (R := R) t) := by
  rw [← MonoidAlgebra.basis_apply R (g • tabloid t)]
  simp only [permModuleToSpechtIdealCommRing, Representation.IntertwiningMap.coe_mk,
    LinearMap.smul_apply, Submodule.coe_smul_of_tower]
  erw [Module.Basis.constr_basis]; rw [tabloidToSpechtIdealSingle_smul_tabloid]

/-- **Comparing the Young-symmetrizer ideal and the polytabloid Specht module over
`[CommRing R]`** when `μ.card !` is a unit in `R`. -/
noncomputable def spechtIdealEquivSubrepCommRing (R : Type*) [CommRing R] {μ : YoungDiagram}
    (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ) :
    (spechtIdealRepCommRing R t).Equiv (spechtSubrepresentation (R := R) μ).toRepresentation :=
  let fwd := spechtIdealToSubrepCommRing R t
  let bwd : (spechtSubrepresentation (R := R) μ).toRepresentation.IntertwiningMap
      (spechtIdealRepCommRing R t) :=
    (permModuleToSpechtIdealCommRing R hfac t).comp (spechtSubrepresentation (R := R) μ).subtype
  let hH := isUnit_prod_hookLength_of_isUnit_factorial R hfac
  let invH : R := ((hH.unit⁻¹ : Rˣ) : R)
  have hinv : invH * ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) = 1 := by
    rw [← hH.unit_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hbwde : bwd ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ =
      invH • ⟨columnAntisymmetrizer (R := R) t * youngSymmetrizer (R := R) t,
        (mem_spechtIdealCommRing_iff R t _).mpr ⟨_, rfl⟩⟩ := by
    have h1 : (bwd ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
        MonoidAlgebra R (Equiv.Perm (Fin μ.card))) =
        permModuleToSpechtIdealCommRing R hfac t (polytabloid (R := R) t) := by simp [bwd]
    nth_rw 2 [polytabloid_def] at h1
    rw [(permModuleToSpechtIdealCommRing R hfac t).apply_asAlgebraHom] at h1
    have htab : (permModuleToSpechtIdealCommRing R hfac t (MonoidAlgebra.single (tabloid t) 1) :
        MonoidAlgebra R (Equiv.Perm (Fin μ.card))) = invH • youngSymmetrizer (R := R) t := by
      rw [← one_smul (Equiv.Perm (Fin μ.card)) (tabloid t),
        permModuleToSpechtIdealCommRing_smul_tabloid, ← MonoidAlgebra.one_def, one_mul]
    apply Subtype.ext; rw [h1, Submodule.coe_smul_of_tower]
    rw [TauCeti.Representation.asAlgebraHom_ofModule'_apply, Submodule.coe_smul, smul_eq_mul,
      htab, mul_smul_comm]
  have hleft : ∀ x : spechtIdealCommRing R t, bwd (fwd x) = x := by
    intro x; obtain ⟨a, ha⟩ := (mem_spechtIdealCommRing_iff R t x).mp x.property
    let gen : spechtIdealCommRing R t :=
      ⟨youngSymmetrizer (R := R) t, (mem_spechtIdealCommRing_iff R t _).mpr ⟨1, one_mul _⟩⟩
    have hx : x = (spechtIdealRepCommRing R t).asAlgebraHom a gen := Subtype.ext <| by
      rw [TauCeti.Representation.asAlgebraHom_ofModule'_apply, Submodule.coe_smul, smul_eq_mul,
        ha]
    suffices hgen : bwd (fwd gen) = gen by
      rw [hx, fwd.apply_asAlgebraHom, bwd.apply_asAlgebraHom, hgen]
    apply Subtype.ext
    have hfwd : (fwd gen : (spechtSubrepresentation (R := R) μ).toSubmodule) =
        (spechtSubrepresentation (R := R) μ).toRepresentation.asAlgebraHom
          (rowSymmetrizer (R := R) t)
          ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
      apply Subtype.ext; rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
      change (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (youngSymmetrizer (R := R) t) (MonoidAlgebra.single (tabloid t) 1) =
        (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (rowSymmetrizer (R := R) t) (polytabloid (R := R) t)
      rw [youngSymmetrizer_def, map_mul, mul_apply_eq_comp, polytabloid_def]
    change (bwd (fwd gen) : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) =
      youngSymmetrizer (R := R) t
    rw [hfwd, bwd.apply_asAlgebraHom, hbwde, map_smul,
      TauCeti.Representation.asAlgebraHom_ofModule'_apply, Submodule.coe_smul_of_tower,
      Submodule.coe_smul, smul_eq_mul, ← mul_assoc, ← youngSymmetrizer_def,
      youngSymmetrizer_sq_eq_prod_hookLength_commRing, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      hinv, one_smul]
  have hright : ∀ v : (spechtSubrepresentation (R := R) μ).toSubmodule, fwd (bwd v) = v := by
    have hspan : Submodule.span R (Set.range fun σ : Equiv.Perm (Fin μ.card) ↦
        (spechtSubrepresentation (R := R) μ).toRepresentation σ
          ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) = ⊤ :=
      spechtSubrepresentation_span_orbit_polytabloid_eq_top t
    intro v
    have hv : v ∈ (⊤ : Submodule R (spechtSubrepresentation (R := R) μ).toSubmodule) := trivial
    rw [← hspan] at hv
    induction hv using Submodule.span_induction with
    | mem _ hσ =>
      obtain ⟨σ, rfl⟩ := hσ
      rw [Representation.IntertwiningMap.isIntertwining _ _ bwd σ,
        Representation.IntertwiningMap.isIntertwining _ _ fwd σ]
      refine congrArg ((spechtSubrepresentation (R := R) μ).toRepresentation σ) (Subtype.ext ?_)
      rw [hbwde, map_smul, Submodule.coe_smul_of_tower]
      change invH • (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t * youngSymmetrizer (R := R) t)
          (MonoidAlgebra.single (tabloid t) 1) = polytabloid (R := R) t
      rw [asAlgebraHom_colAntisymm_mul_youngSymmetrizer_tabloid_commRing,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, hinv, one_smul]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
    (LinearMap.ext hright) (LinearMap.ext hleft)) fwd.isIntertwining'

@[simp]
theorem coe_spechtIdealEquivSubrepCommRing_apply (R : Type*) [CommRing R] {μ : YoungDiagram}
    (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ)
    (x : spechtIdealCommRing R t) :
    ((spechtIdealEquivSubrepCommRing R hfac t x :
        (spechtSubrepresentation (R := R) μ).toSubmodule) :
        (permutationModule (R := R) (shapePartition μ)).V) =
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) (MonoidAlgebra.single (tabloid t) 1) :=
  (rfl)

private theorem signTransposeAlgEquiv_mul_columnAntisymmetrizer_mem_commRing (R : Type*)
    [CommRing R] {μ : YoungDiagram} {t : YoungTableau μ}
    {x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))} (hx : x ∈ spechtIdealCommRing R t) :
    signTransposeAlgEquiv R μ x * columnAntisymmetrizer (R := R) (transpose t) ∈
      spechtIdealCommRing R (transpose t) := by
  obtain ⟨a, rfl⟩ := (mem_spechtIdealCommRing_iff R t x).mp hx
  rw [mem_spechtIdealCommRing_iff]
  refine ⟨signTransposeAlgEquiv R μ a * columnAntisymmetrizer (R := R) (transpose t), ?_⟩
  rw [map_mul, signTransposeAlgEquiv_youngSymmetrizer, youngSymmetrizer_def]
  simp only [mul_assoc]

private noncomputable def spechtIdealSignTransposeCommRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    (Representation.charTwist (signLinearCharacter R (Fin μ.card))
        (spechtIdealRepCommRing R t)).IntertwiningMap
      ((spechtIdealRepCommRing R (transpose t)).comp
        (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) where
  toLinearMap :=
    { toFun := fun x ↦
        ⟨signTransposeAlgEquiv R μ (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) *
            columnAntisymmetrizer (R := R) (transpose t),
          signTransposeAlgEquiv_mul_columnAntisymmetrizer_mem_commRing R x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_mul]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp }
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, Representation.charTwist_apply_apply, Submodule.coe_smul_of_tower,
      spechtIdealRepCommRing_apply_coe, coe_signLinearCharacter_apply, map_smul, map_mul,
      signTransposeAlgEquiv_single, mul_one, mul_assoc]
    rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one]

/-- **The sign-transpose equivalence of Young-symmetrizer ideals over `[CommRing R]`.** -/
noncomputable def spechtIdealSignTransposeEquivCommRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ) :
    (Representation.charTwist (signLinearCharacter R (Fin μ.card))
        (spechtIdealRepCommRing R t)).Equiv
      ((spechtIdealRepCommRing R (transpose t)).comp
        (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) :=
  let hH := isUnit_prod_hookLength_of_isUnit_factorial R hfac
  let invH : R := ((hH.unit⁻¹ : Rˣ) : R)
  have hinv : invH * ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) = 1 := by
    rw [← hH.unit_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let D := MonoidAlgebra.domCongr R R
    (finCongr ((YoungDiagram.card_transpose μ).symm.trans
      (YoungDiagram.card_transpose μ.transpose).symm)).permCongrHom
  have hD_young : D (youngSymmetrizer (R := R) t) =
      youngSymmetrizer (R := R) (transpose (transpose t)) := by
    rw [← signTransposeAlgEquiv_transpose_apply, signTransposeAlgEquiv_youngSymmetrizer,
      map_mul, signTransposeAlgEquiv_columnAntisymmetrizer,
      signTransposeAlgEquiv_rowSymmetrizer, youngSymmetrizer_def]
  have hmem_inv : ∀ z ∈ spechtIdealCommRing R (transpose (transpose t)),
      D.symm z ∈ spechtIdealCommRing R t := by
    intro z hz
    obtain ⟨b, rfl⟩ := (mem_spechtIdealCommRing_iff R (transpose (transpose t)) z).mp hz
    exact (mem_spechtIdealCommRing_iff R t _).mpr
      ⟨D.symm b, by rw [map_mul, ← hD_young, AlgEquiv.symm_apply_apply]⟩
  let G : spechtIdealCommRing R (transpose t) →ₗ[R] spechtIdealCommRing R t :=
    { toFun := fun y ↦
        invH • ⟨D.symm (spechtIdealSignTransposeCommRing R (transpose t) y :
            MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.transpose.card))),
          hmem_inv _ (spechtIdealSignTransposeCommRing R (transpose t) y).property⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        change invH • D.symm _ = invH • D.symm _ + invH • D.symm _
        rw [map_add, Submodule.coe_add, map_add, smul_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        change invH • D.symm _ = _ • (invH • D.symm _)
        rw [map_smul, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_comm] }
  have hleft : ∀ x : spechtIdealCommRing R t, G (spechtIdealSignTransposeCommRing R t x) = x := by
    intro x; obtain ⟨a, ha⟩ := (mem_spechtIdealCommRing_iff R t x).mp x.property
    have hmul : (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) * youngSymmetrizer (R := R) t =
        ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) •
          (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) := by
      rw [← ha, mul_assoc, youngSymmetrizer_sq_eq_prod_hookLength_commRing,
        ← Nat.cast_smul_eq_nsmul R, mul_smul_comm]
    have hcomp : (spechtIdealSignTransposeCommRing R (transpose t)
          (spechtIdealSignTransposeCommRing R t x) :
          MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.transpose.card))) =
        ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) •
          D (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) := by
      rw [← map_smul, ← hmul, map_mul, ← signTransposeAlgEquiv_transpose_apply,
        ← signTransposeAlgEquiv_transpose_apply]
      change signTransposeAlgEquiv R μ.transpose
          (signTransposeAlgEquiv R μ (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) *
            columnAntisymmetrizer (R := R) (transpose t)) *
          columnAntisymmetrizer (R := R) (transpose (transpose t)) = _
      simp [mul_assoc]
    apply Subtype.ext; change invH • D.symm _ = _
    rw [hcomp, map_smul, AlgEquiv.symm_apply_apply, smul_smul, hinv, one_smul]
  have hright : ∀ y : spechtIdealCommRing R (transpose t),
      spechtIdealSignTransposeCommRing R t (G y) = y := by
    intro y
    have hy1 : signTransposeAlgEquiv R μ
          (D.symm (spechtIdealSignTransposeCommRing R (transpose t) y :
            MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.transpose.card)))) =
        (y : MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.card))) *
          rowSymmetrizer (R := R) (transpose t) := by
      have hy0 : (spechtIdealSignTransposeCommRing R (transpose t) y :
            MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.transpose.card))) =
          signTransposeAlgEquiv R μ.transpose
            ((y : MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.card))) *
              rowSymmetrizer (R := R) (transpose t)) := by
        rw [map_mul, signTransposeAlgEquiv_rowSymmetrizer]; rfl
      apply (signTransposeAlgEquiv R μ.transpose).injective
      rw [signTransposeAlgEquiv_transpose_apply, AlgEquiv.apply_symm_apply, hy0]
    obtain ⟨a, ha⟩ := (mem_spechtIdealCommRing_iff R (transpose t) y).mp y.property
    have hmul : (y : MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.card))) *
        youngSymmetrizer (R := R) (transpose t) =
        ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) •
          (y : MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.card))) := by
      rw [← ha, mul_assoc, youngSymmetrizer_sq_eq_prod_hookLength_commRing,
        YoungDiagram.prod_hookLength_transpose, ← Nat.cast_smul_eq_nsmul R, mul_smul_comm]
    apply Subtype.ext
    change signTransposeAlgEquiv R μ (invH • D.symm _) *
        columnAntisymmetrizer (R := R) (transpose t) = _
    rw [map_smul, hy1, smul_mul_assoc, mul_assoc, ← youngSymmetrizer_def, hmul, smul_smul, hinv,
      one_smul]
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (spechtIdealSignTransposeCommRing R t).toLinearMap G
      (LinearMap.ext hright) (LinearMap.ext hleft))
    (spechtIdealSignTransposeCommRing R t).isIntertwining'

@[simp] theorem coe_spechtIdealSignTransposeEquivCommRing_apply (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ)
    (x : spechtIdealCommRing R t) :
    ((spechtIdealSignTransposeEquivCommRing R hfac t x :
        spechtIdealCommRing R (transpose t)) :
        MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.card))) =
      signTransposeAlgEquiv R μ (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) *
        columnAntisymmetrizer (R := R) (transpose t) := (rfl)

private def charTwistEquiv {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (χ : G →* kˣ) (e : ρ.Equiv σ) :
    (Representation.charTwist χ ρ).Equiv (Representation.charTwist χ σ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, Representation.charTwist_apply_apply, map_smul]
    exact congrArg ((χ g : k) • ·) (DFunLike.congr_fun (e.isIntertwining' g) v)

/-- **The sign twist of `spechtSubrepresentation (R := R) μ` is equivalent to `μ.transpose`.** -/
noncomputable def spechtSubrepresentationCharTwistEquivCommRing (R : Type*) [CommRing R]
    {μ : YoungDiagram} (hfac : IsUnit ((μ.card.factorial : ℕ) : R)) (t : YoungTableau μ) :
    (Representation.charTwist (signLinearCharacter R (Fin μ.card))
        (spechtSubrepresentation (R := R) μ).toRepresentation).Equiv
      ((spechtSubrepresentation (R := R) μ.transpose).toRepresentation.comp
        (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) :=
  (charTwistEquiv _ (spechtIdealEquivSubrepCommRing R hfac t).symm).trans
    ((spechtIdealSignTransposeEquivCommRing R hfac t).trans
      ((spechtIdealEquivSubrepCommRing R (by rwa [YoungDiagram.card_transpose])
        (transpose t)).res _))

/-- **The sign twist of `spechtModule (R := R) μ` is equivalent to `μ.conjugate`.** -/
noncomputable def spechtModuleCharTwistEquivCommRing (R : Type*) [CommRing R] {n : ℕ}
    (hfac : IsUnit ((n.factorial : ℕ) : R)) (μ : n.Partition) :
    (Representation.charTwist (signLinearCharacter R (Fin n)) (spechtModule (R := R) μ).ρ).Equiv
      (spechtModule (R := R) μ.conjugate).ρ :=
  let D := YoungDiagram.ofPartition μ
  let hD : n = D.card := (YoungDiagram.card_ofPartition μ).symm
  let f : Equiv.Perm (Fin n) →* Equiv.Perm (Fin D.card) := (finCongr hD).permCongrHom.toMonoidHom
  let e0 : (Representation.charTwist (signLinearCharacter R (Fin n))
        (spechtModule (R := R) μ).ρ).Equiv
      ((Representation.charTwist (signLinearCharacter R (Fin D.card))
        (spechtSubrepresentation (R := R) D).toRepresentation).comp f) :=
    Representation.Equiv.mk (LinearEquiv.refl R _) fun g ↦ LinearMap.ext fun v ↦ by
      have hsign : signLinearCharacter R (Fin D.card) (f g) = signLinearCharacter R (Fin n) g :=
        DFunLike.congr_fun (signLinearCharacter_comp_permCongrHom (finCongr hD)) g
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Representation.charTwist_apply_apply]
      rw [hsign]; rfl
  e0.trans (((spechtSubrepresentationCharTwistEquivCommRing R (by rwa [← hD])
      (StandardYoungTableau.rowSuperstandard D).toTableau).res f).trans
    (spechtSubrepresentationCongr (YoungDiagram.ofPartition_conjugate μ).symm
      (hD.trans (YoungDiagram.card_transpose D).symm)
      (YoungDiagram.card_ofPartition μ.conjugate).symm))

end IdealAndSignTranspose

end Papers.arxiv_2507_22386
