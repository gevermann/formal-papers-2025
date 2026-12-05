module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Roichman, "A note on polynomials for
   character degrees", arXiv:2509.13190 (v1), https://arxiv.org/abs/2509.13190. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.SkewCharacter
public import Papers.arxiv_2509_13190.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Induced Characters of Symmetric Groups on Cycle-Type Partitions

This module formalizes the cycle-type evaluation formula for outer tensor induction of symmetric
group class functions from Young subgroups $S_m \times S_{n - m} \le S_n$, together with every
step of Yuval Roichman's self-contained centralizer-ratio proof.

## Main declarations

* `Papers.«arxiv-2509.13190».evalCyclePartition`: evaluates a class function on $S_n$ at $\alpha$.
* `Papers.«arxiv-2509.13190».indClassFunction_eq_inv_card_mul_sum_conj`,
  `Papers.«arxiv-2509.13190».indClassFunction_eq_centralizer_div_card_mul_sum`,
  `Papers.«arxiv-2509.13190».indClassFunction_eq_sum_conjClasses_centralizer_ratio`: Serre's
  centralizer-ratio formula for induced class functions.
* `Papers.«arxiv-2509.13190».zPart_eq_prod_choose_mul_zPart_mul_zPart`,
  `Papers.«arxiv-2509.13190».natCard_centralizer_finSumPermRangeEquiv`: centralizer identities.
* `Papers.«arxiv-2509.13190».evalCyclePartition_outerIndProd`,
  `Papers.«arxiv-2509.13190».outerIndProd_evalCyclePartition_sub`: cycle-type evaluation of outer
  induced class functions over any commutative ring $R$.

## Source correspondence

* `Note_on_Rasala_polynomials_250915.tex`, lines 252--312,
  Lemma 3.1 (`arXiv:2509.13190v1`).
-/

public section

namespace Papers.arxiv_2509_13190

open Equiv (Perm)
open TauCeti (ClassFunction partMultiplicity partitionEquivConjClasses spechtCharValue
  spechtModule zPart)

/-! ### Cycle-partition evaluation of symmetric group class functions -/

private lemma mk_eq_partitionEquivConjClasses_of_parts_eq {n : ℕ} {π : Perm (Fin n)}
    {α : n.Partition} (hπ : π.partition.parts = α.parts) :
    ConjClasses.mk π = partitionEquivConjClasses n α :=
  (partitionEquivConjClasses n).symm.injective <| by
    rw [Equiv.symm_apply_apply]
    exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk n π).trans hπ)

private lemma exists_perm_partition_parts_eq {n : ℕ} (α : n.Partition) :
    ∃ π : Perm (Fin n), π.partition.parts = α.parts := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_partition_eq (α := Fin n)
    (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm) α)
  exact ⟨π, by rw [hπ, TauCeti.parts_equivCast (Fintype.card_fin n).symm]⟩

/-- Evaluate an $R$-valued class function $\chi$ on $S_n$ at the conjugacy class of $\alpha$. -/
noncomputable def evalCyclePartition {R : Type*} [CommRing R] {n : ℕ}
    (χ : ClassFunction R (Perm (Fin n))) (α : n.Partition) : R :=
  ClassFunction.toConjClasses χ (partitionEquivConjClasses n α)

/-- Definitional expansion of `evalCyclePartition` via `TauCeti.ClassFunction.toConjClasses`. -/
theorem evalCyclePartition_def {R : Type*} [CommRing R] {n : ℕ}
    (χ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition χ α = ClassFunction.toConjClasses χ (partitionEquivConjClasses n α) := (rfl)

/-- `evalCyclePartition χ α` agrees with `χ.1 π` whenever `π.partition.parts = α.parts`. -/
theorem evalCyclePartition_eq_apply {R : Type*} [CommRing R] {n : ℕ}
    (χ : ClassFunction R (Perm (Fin n))) {α : n.Partition} {π : Perm (Fin n)}
    (hπ : π.partition.parts = α.parts) : evalCyclePartition χ α = χ.1 π := by
  rw [evalCyclePartition_def, ← mk_eq_partitionEquivConjClasses_of_parts_eq hπ,
    ClassFunction.toConjClasses_mk]

/-- Pointwise evaluation `χ.1 π` equals `evalCyclePartition χ` on the class partition of `π`. -/
theorem apply_eq_evalCyclePartition {R : Type*} [CommRing R] {n : ℕ}
    (χ : ClassFunction R (Perm (Fin n))) (π : Perm (Fin n)) :
    χ.1 π = evalCyclePartition χ ((partitionEquivConjClasses n).symm (ConjClasses.mk π)) := by
  rw [evalCyclePartition_def, Equiv.apply_symm_apply, ClassFunction.toConjClasses_mk]

/-- `evalCyclePartition` is additive in the class function argument. -/
@[simp, grind =] theorem evalCyclePartition_add {R : Type*} [CommRing R] {n : ℕ}
    (χ₁ χ₂ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition (χ₁ + χ₂) α = evalCyclePartition χ₁ α + evalCyclePartition χ₂ α := by
  obtain ⟨π, hπ⟩ := exists_perm_partition_parts_eq α; simp [evalCyclePartition_eq_apply _ hπ]

/-- `evalCyclePartition` commutes with scalar multiplication. -/
@[simp, grind =] theorem evalCyclePartition_smul {R : Type*} [CommRing R] {n : ℕ} (r : R)
    (χ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition (r • χ) α = r * evalCyclePartition χ α := by
  obtain ⟨π, hπ⟩ := exists_perm_partition_parts_eq α; simp [evalCyclePartition_eq_apply _ hπ]

private noncomputable def evalCyclePartitionLinear (R : Type*) [CommRing R] {n : ℕ}
    (α : n.Partition) : ClassFunction R (Perm (Fin n)) →ₗ[R] R where
  toFun χ := evalCyclePartition χ α
  map_add' χ₁ χ₂ := evalCyclePartition_add χ₁ χ₂ α
  map_smul' _ _ := by simp [evalCyclePartition_smul]

/-- Evaluating the zero class function on any cycle-type partition yields `0`. -/
@[simp, grind =] theorem evalCyclePartition_zero {R : Type*} [CommRing R] {n : ℕ}
    (α : n.Partition) : evalCyclePartition (0 : ClassFunction R (Perm (Fin n))) α = 0 :=
  map_zero (evalCyclePartitionLinear R α)

/-- `evalCyclePartition` commutes with negation of class functions. -/
@[simp, grind =] theorem evalCyclePartition_neg {R : Type*} [CommRing R] {n : ℕ}
    (χ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition (-χ) α = -evalCyclePartition χ α := map_neg (evalCyclePartitionLinear R α) χ

/-- `evalCyclePartition` commutes with subtraction of class functions. -/
@[simp, grind =] theorem evalCyclePartition_sub {R : Type*} [CommRing R] {n : ℕ}
    (χ₁ χ₂ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition (χ₁ - χ₂) α = evalCyclePartition χ₁ α - evalCyclePartition χ₂ α :=
  map_sub (evalCyclePartitionLinear R α) χ₁ χ₂

/-- Finite sums of class functions commute with `evalCyclePartition`. -/
theorem evalCyclePartition_sum {R ι : Type*} [CommRing R] {n : ℕ} (s : Finset ι)
    (f : ι → ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition (∑ i ∈ s, f i) α = ∑ i ∈ s, evalCyclePartition (f i) α :=
  map_sum (evalCyclePartitionLinear R α) f s

/-- `evalCyclePartition` commutes with ring homomorphisms via `TauCeti.ClassFunction.map`. -/
@[simp, grind =] theorem evalCyclePartition_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (χ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    evalCyclePartition (ClassFunction.map φ χ) α = φ (evalCyclePartition χ α) := by
  obtain ⟨π, hπ⟩ := exists_perm_partition_parts_eq α
  rw [evalCyclePartition_eq_apply _ hπ, evalCyclePartition_eq_apply _ hπ, ClassFunction.map_apply]

/-- Applying `φ : R →+* S` commutes with `evalCyclePartition` via `TauCeti.ClassFunction.map`. -/
theorem map_evalCyclePartition {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (χ : ClassFunction R (Perm (Fin n))) (α : n.Partition) :
    φ (evalCyclePartition χ α) = evalCyclePartition (ClassFunction.map φ χ) α :=
  (evalCyclePartition_map φ χ α).symm

/-- Evaluating the integer Specht class function at `α` gives `TauCeti.spechtCharValue lam α`. -/
@[simp, grind =] theorem evalCyclePartition_intClassFunction_spechtModule {n : ℕ}
    (lam α : n.Partition) :
    evalCyclePartition (FDRep.intClassFunction (spechtModule (R := ℚ) lam)) α =
      spechtCharValue lam α := by
  rw [evalCyclePartition_def, ← TauCeti.spechtCharConjClasses_def, ← TauCeti.spechtCharValue_def]

/-- Cycle-partition evaluation of the integer Specht class function equals `spechtCharValue`. -/
theorem evalCyclePartition_spechtModule_int {n : ℕ} (lam α : n.Partition) :
    evalCyclePartition (ClassFunction.map (Int.castRingHom ℤ)
      (FDRep.intClassFunction (spechtModule (R := ℚ) lam))) α = spechtCharValue lam α := by simp

/-- Cycle-partition evaluation of the trivial Specht character $\chi^{(n)}$ equals `1`. -/
theorem evalCyclePartition_indiscrete_int {n : ℕ} (α : n.Partition) :
    evalCyclePartition (ClassFunction.map (Int.castRingHom ℤ)
      (FDRep.intClassFunction (spechtModule (R := ℚ) (Nat.Partition.indiscrete n)))) α = 1 := by
  rw [evalCyclePartition_spechtModule_int, TauCeti.spechtCharValue_indiscrete]

/-- Evaluating the $R$-valued skew Specht class function at `α` casts `skewSpechtCharValue`. -/
@[simp, grind =] theorem evalCyclePartition_skewSpechtClassFunction (R : Type*) [CommRing R]
    (inner outer : YoungDiagram) (α : (outer.card - inner.card).Partition) :
    evalCyclePartition (YoungDiagram.skewSpechtClassFunction R inner outer) α =
      (YoungDiagram.skewSpechtCharValue inner outer α : R) := by
  obtain ⟨π, hπ⟩ := exists_perm_partition_parts_eq α
  rw [evalCyclePartition_eq_apply _ hπ, YoungDiagram.skewSpechtClassFunction_apply,
    YoungDiagram.skewSpechtCharValue_eq_skewSpechtChar α hπ]

/-- Cycle-partition evaluation of the integer skew Specht class function equals
`YoungDiagram.skewSpechtCharValue inner outer α`. -/
theorem evalCyclePartition_skewSpechtClassFunction_int (inner outer : YoungDiagram)
    (α : (outer.card - inner.card).Partition) :
    evalCyclePartition (YoungDiagram.skewSpechtClassFunction ℤ inner outer) α =
      YoungDiagram.skewSpechtCharValue inner outer α := by simp

/-! ### Serre's centralizer-ratio formula for induced class functions -/

/-- Averaged conjugation sum formula for an induced class function over a characteristic-zero field:
$(\mathrm{Ind}_H^G \chi)(x) = |H|^{-1} \sum_{g \in G,\, g x g^{-1} \in H} \chi(g x g^{-1})$. -/
theorem indClassFunction_eq_inv_card_mul_sum_conj
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {K : Type*} [Field K] [CharZero K] (χ : ClassFunction K H) (x : G) :
    (Subgroup.indClassFunction H χ).1 x =
      (Nat.card H : K)⁻¹ * ∑ g : G, if h : g * x * g⁻¹ ∈ H then χ.1 ⟨g * x * g⁻¹, h⟩ else 0 := by
  have hH_fin : Finite H := Subtype.finite
  have hH_unit : IsUnit (Nat.card H : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  rw [Subgroup.indClassFunction_apply, Subgroup.indClassFun_eq_natCard_inv_mul_sum H hH_unit χ.2 x]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  have heq : (Equiv.inv G) g = g⁻¹ := rfl
  simp only [heq, inv_inv]
  by_cases h : g⁻¹ * x * g ∈ H <;> simp [h]

private lemma card_conj_eq_filter {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x z : G) :
    (Finset.univ.filter fun g : G ↦ g * x * g⁻¹ = z).card =
      if IsConj x z then Nat.card (Subgroup.centralizer {x}) else 0 := by
  split_ifs with hconj
  · obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hconj
    have he : Nat.card (Subgroup.centralizer {x}) = Nat.card {g : G // g * x * g⁻¹ = z} :=
      Nat.card_congr
        { toFun := fun c ↦ ⟨g₀ * c.1, by
            have hc := Subgroup.mem_centralizer_singleton_iff.mp c.2
            calc (g₀ * c.1) * x * (g₀ * c.1)⁻¹ = g₀ * (c.1 * x) * c.1⁻¹ * g₀⁻¹ := by group
              _ = z := by rw [hc, ← hg₀]; group⟩
          invFun := fun g ↦ ⟨g₀⁻¹ * g.1, Subgroup.mem_centralizer_singleton_iff.mpr <| by
            calc (g₀⁻¹ * g.1) * x = g₀⁻¹ * (g.1 * x * g.1⁻¹) * g.1 := by group
              _ = x * (g₀⁻¹ * g.1) := by rw [g.2.trans hg₀.symm]; group⟩
          left_inv := fun c ↦ Subtype.ext (inv_mul_cancel_left g₀ c.1)
          right_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left g₀ g.1) }
    rw [he, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun g _ hg ↦ hconj (isConj_iff.mpr ⟨g, hg⟩)

/-- Fiberwise centralizer formula for an induced class function: for $H \le G$ and $x \in G$,
$(\mathrm{Ind}_H^G \chi)(x) = (|\mathrm{Cent}_G(x)| / |H|) \sum_{y \in H,\, y \sim_G x} \chi(y)$. -/
theorem indClassFunction_eq_centralizer_div_card_mul_sum
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    {K : Type*} [Field K] [CharZero K] (χ : ClassFunction K H) (x : G) :
    (Subgroup.indClassFunction H χ).1 x =
      ((Nat.card (Subgroup.centralizer {x}) : K) / (Nat.card H : K)) *
        ∑ y : H, if IsConj x (y : G) then χ.1 y else 0 := by
  classical
  rw [indClassFunction_eq_inv_card_mul_sum_conj H χ x]
  have hterm (g : G) : (if h : g * x * g⁻¹ ∈ H then χ.1 ⟨g * x * g⁻¹, h⟩ else 0) =
      ∑ y : H, if g * x * g⁻¹ = (y : G) then χ.1 y else 0 := by
    by_cases h : g * x * g⁻¹ ∈ H
    · rw [dite_eq_left h]; symm
      exact (Finset.sum_eq_single (M := K) (⟨g * x * g⁻¹, h⟩ : H)
        (fun y _ hy ↦ ite_eq_right fun (heq : g * x * g⁻¹ = (y : G)) ↦ hy (Subtype.ext heq.symm))
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)).trans (ite_eq_left rfl)
    · rw [dite_eq_right h]; symm
      exact Finset.sum_eq_zero (M := K) fun y _ ↦
        ite_eq_right fun (heq : g * x * g⁻¹ = (y : G)) ↦ h (heq ▸ y.2)
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hsum : (∑ y : H, ∑ g : G, if g * x * g⁻¹ = (y : G) then χ.1 y else 0) =
      (Nat.card (Subgroup.centralizer {x}) : K) *
        ∑ y : H, if IsConj x (y : G) then χ.1 y else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_conj_eq_filter x (y : G)]
    by_cases hconj : IsConj x (y : G)
    · rw [ite_eq_left hconj, ite_eq_left hconj]
    · rw [ite_eq_right hconj, ite_eq_right hconj]; simp
  rw [hsum]; ring

private lemma card_carrier_mul_card_centralizer {H : Type*} [Group H] [Finite H] (r : H) :
    Nat.card (ConjClasses.mk r).carrier * Nat.card (Subgroup.centralizer {r}) = Nat.card H := by
  classical
  cases nonempty_fintype H
  have hstab : Nat.card (Subgroup.centralizer {r}) =
      Nat.card (MulAction.stabilizer (ConjAct H) r) :=
    Nat.card_congr
      { toFun := fun h ↦ ⟨ConjAct.toConjAct h.1, by
          rw [MulAction.mem_stabilizer_iff, ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul]
          exact Subgroup.mem_centralizer_singleton_iff.mp h.2⟩
        invFun := fun u ↦ ⟨ConjAct.ofConjAct u.1, Subgroup.mem_centralizer_singleton_iff.mpr <| by
          have hu := MulAction.mem_stabilizer_iff.mp u.2
          rwa [ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at hu⟩
        left_inv := fun h ↦ Subtype.ext (ConjAct.ofConjAct_toConjAct h.1)
        right_inv := fun u ↦ Subtype.ext (ConjAct.toConjAct_ofConjAct u.1) }
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := ConjAct H) r
  simp only [← Nat.card_eq_fintype_card] at horb
  rwa [ConjAct.orbit_eq_carrier_conjClasses, ← hstab,
    Nat.card_congr ConjAct.ofConjAct.toEquiv] at horb

/-- Serre's centralizer-ratio formula for induced class functions:
$(\mathrm{Ind}_H^G \chi)(x) = \sum_{c} (|\mathrm{Cent}_G(x)| / |\mathrm{Cent}_H(r_c)|) \chi(c)$. -/
theorem indClassFunction_eq_sum_conjClasses_centralizer_ratio
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    {K : Type*} [Field K] [CharZero K] (χ : ClassFunction K H) (x : G) :
    (Subgroup.indClassFunction H χ).1 x =
      ∑ c : ConjClasses H, if IsConj x ((Quotient.out c : H) : G) then
        ((Nat.card (Subgroup.centralizer {x}) : K) /
          (Nat.card (Subgroup.centralizer {Quotient.out c}) : K)) *
          ClassFunction.toConjClasses χ c else 0 := by
  rw [indClassFunction_eq_centralizer_div_card_mul_sum H χ x]
  let χ' : ClassFunction K H :=
    ⟨fun y ↦ if IsConj x (y : G) then χ.1 y else 0, ClassFunction.mem_iff.mpr fun y h ↦ by
      have hconjG := H.subtype.map_isConj (isConj_iff.mpr ⟨h⁻¹, by group⟩ : IsConj (h * y * h⁻¹) y)
      have hiff : IsConj x ((h * y * h⁻¹ : H) : G) ↔ IsConj x (y : G) :=
        ⟨fun hx ↦ hx.trans hconjG, fun hx ↦ hx.trans hconjG.symm⟩
      simp only [hiff, ClassFunction.mem_iff.mp χ.2 y h]⟩
  change ((Nat.card (Subgroup.centralizer {x}) : K) / (Nat.card H : K)) * ∑ y : H, χ'.1 y = _
  rw [ClassFunction.sum_eq_sum_conjClasses χ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  set r : H := Quotient.out c; have hmk : ConjClasses.mk r = c := Quotient.out_eq c
  have hval : ClassFunction.toConjClasses χ' c =
      if IsConj x (r : G) then ClassFunction.toConjClasses χ c else 0 := by
    rw [← hmk, ClassFunction.toConjClasses_mk, ClassFunction.toConjClasses_mk]
  rw [hval]; split_ifs with hconj
  · have hmul : (Nat.card c.carrier : K) * (Nat.card (Subgroup.centralizer {r}) : K) =
        (Nat.card H : K) := by exact_mod_cast (hmk ▸ card_carrier_mul_card_centralizer r)
    have hH_ne : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'
    have hC_ne : (Nat.card (Subgroup.centralizer {r}) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := Subgroup.centralizer {r})).ne'
    have hc_ne : (Nat.card c.carrier : K) ≠ 0 := fun h0 ↦ hH_ne (by rw [← hmul, h0, zero_mul])
    rw [← hmul]; field_simp
  · simp

/-! ### Centralizer orders and binomial ratios for Young subgroups -/

private lemma parts_toFinset_subset_Icc {n : ℕ} (μ : n.Partition) :
    μ.parts.toFinset ⊆ Finset.Icc 1 n := fun _ hi ↦
  Finset.mem_Icc.mpr ⟨μ.parts_pos (Multiset.mem_toFinset.mp hi),
    μ.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩

/-- Multiplicative centralizer-order identity for sub-partitions:
$z_\alpha = \left(\prod_{i=1}^n \binom{a_i}{b_i}\right) (z_\beta \cdot z_{\alpha - \beta})$. -/
theorem zPart_eq_prod_choose_mul_zPart_mul_zPart {n m : ℕ} (α : n.Partition) (β : m.Partition)
    (h : β.parts ≤ α.parts) :
    zPart α = (∏ i ∈ Finset.Icc 1 n, (partMultiplicity α i).choose (partMultiplicity β i)) *
      (zPart β * zPart (subPartition α β h)) := by
  have hα := parts_toFinset_subset_Icc α
  have hβ : β.parts.toFinset ⊆ Finset.Icc 1 n := fun _ hi ↦
    hα (Multiset.mem_toFinset.mpr (Multiset.mem_of_le h (Multiset.mem_toFinset.mp hi)))
  have hsub : (subPartition α β h).parts.toFinset ⊆ Finset.Icc 1 n := fun _ hi ↦ by
    have hmem := Multiset.mem_toFinset.mp hi; rw [parts_subPartition] at hmem
    exact hα (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem))
  rw [TauCeti.zPart_eq_prod_of_subset α hα, TauCeti.zPart_eq_prod_of_subset β hβ,
    TauCeti.zPart_eq_prod_of_subset (subPartition α β h) hsub, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle := (parts_le_iff_forall_partMultiplicity_le α β).mp h i
  rw [← TauCeti.partMultiplicity_eq_count, ← TauCeti.partMultiplicity_eq_count,
    ← TauCeti.partMultiplicity_eq_count, partMultiplicity_subPartition]
  set a := partMultiplicity α i; set b := partMultiplicity β i
  calc i ^ a * a.factorial
      = (i ^ b * i ^ (a - b)) * (a.choose b * b.factorial * (a - b).factorial) := by
        rw [← pow_add, Nat.add_sub_of_le hle, Nat.choose_mul_factorial_mul_factorial hle]
    _ = a.choose b * (i ^ b * b.factorial * (i ^ (a - b) * (a - b).factorial)) := by ring

/-- Centralizer-weight ratio $z_\alpha / (z_\beta z_{\alpha - \beta})$ in characteristic zero. -/
theorem zPart_div_zPart_mul_zPart {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (α : n.Partition) (β : m.Partition) (h : β.parts ≤ α.parts) :
    (zPart α : K) / ((zPart β * zPart (subPartition α β h) : ℕ) : K) =
      ∏ i ∈ Finset.Icc 1 n, ((partMultiplicity α i).choose (partMultiplicity β i) : K) := by
  rw [div_eq_iff (Nat.cast_ne_zero.mpr
    (mul_pos (TauCeti.zPart_pos β) (TauCeti.zPart_pos (subPartition α β h))).ne')]
  exact_mod_cast zPart_eq_prod_choose_mul_zPart_mul_zPart α β h

private lemma natCard_centralizer_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (x : G₁) :
    Nat.card (Subgroup.centralizer {e x}) = Nat.card (Subgroup.centralizer {x}) :=
  Nat.card_congr
    { toFun := fun h ↦ ⟨e.symm h.1, Subgroup.mem_centralizer_singleton_iff.mpr <| e.injective <| by
        simpa [map_mul] using (Subgroup.mem_centralizer_singleton_iff.mp h.2).eq⟩
      invFun := fun g ↦ ⟨e g.1, Subgroup.mem_centralizer_singleton_iff.mpr <|
        show e g.1 * e x = e x * e g.1 by
          simpa [map_mul] using congrArg e (Subgroup.mem_centralizer_singleton_iff.mp g.2).eq⟩
      left_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.1)
      right_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1) }

private lemma natCard_centralizer_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] (x₁ : G₁) (x₂ : G₂) :
    Nat.card (Subgroup.centralizer {(x₁, x₂)}) =
      Nat.card (Subgroup.centralizer {x₁}) * Nat.card (Subgroup.centralizer {x₂}) :=
  (Nat.card_congr
    ({
      toFun := fun g ↦ (⟨g.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
          (show g.1.1 * x₁ = x₁ * g.1.1 from
            (Prod.ext_iff.mp (Subgroup.mem_centralizer_singleton_iff.mp g.2).eq).1)⟩,
        ⟨g.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
          (show g.1.2 * x₂ = x₂ * g.1.2 from
            (Prod.ext_iff.mp (Subgroup.mem_centralizer_singleton_iff.mp g.2).eq).2)⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), Subgroup.mem_centralizer_singleton_iff.mpr <|
        show (p.1.1, p.2.1) * (x₁, x₂) = (x₁, x₂) * (p.1.1, p.2.1) from
          Prod.ext (Subgroup.mem_centralizer_singleton_iff.mp p.1.2).eq
            (Subgroup.mem_centralizer_singleton_iff.mp p.2.2).eq⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) } :
        Subgroup.centralizer {(x₁, x₂)} ≃
          Subgroup.centralizer {x₁} × Subgroup.centralizer {x₂})).trans (Nat.card_prod _ _)

private lemma natCard_centralizer_of_isConj {H : Type*} [Group H] {a b : H} (h : IsConj a b) :
    Nat.card (Subgroup.centralizer {a}) = Nat.card (Subgroup.centralizer {b}) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact (natCard_centralizer_mulEquiv (MulAut.conj g) a).symm

/-- Centralizer order in $H_{m, d} \le S_{m + d}$ of the block image of $(\sigma_1, \sigma_2)$. -/
theorem natCard_centralizer_finSumPermRangeEquiv {m d : ℕ} (σ₁ : Perm (Fin m)) (σ₂ : Perm (Fin d)) :
    Nat.card (Subgroup.centralizer {Perm.finSumPermRangeEquiv m d (σ₁, σ₂)}) =
      zPart σ₁.partition * zPart σ₂.partition := by
  rw [natCard_centralizer_mulEquiv (Perm.finSumPermRangeEquiv m d) (σ₁, σ₂),
    natCard_centralizer_prod σ₁ σ₂, TauCeti.nat_card_centralizer_eq_zPart,
    TauCeti.nat_card_centralizer_eq_zPart]

/-! ### Cycle-type formula for outer induction over $\mathbb{Q}$, $\mathbb{Z}$, and general rings -/

private noncomputable def blockConjClassesEquiv (m d : ℕ) :
    m.Partition × d.Partition ≃ ConjClasses (Perm.finBlockSubgroup m d) :=
  ((partitionEquivConjClasses m).prodCongr (partitionEquivConjClasses d)).trans
    (({ toFun := fun p ↦ Quotient.lift₂ (s₁ := IsConj.setoid _) (s₂ := IsConj.setoid _)
          (fun a₁ a₂ ↦ ConjClasses.mk (a₁, a₂)) (fun _ _ _ _ h₁ h₂ ↦ by
            obtain ⟨c₁, rfl⟩ := isConj_iff.mp h₁; obtain ⟨c₂, rfl⟩ := isConj_iff.mp h₂
            exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(c₁, c₂), rfl⟩)) p.1 p.2
        invFun := fun c ↦ (ConjClasses.map (MonoidHom.fst _ _) c,
          ConjClasses.map (MonoidHom.snd _ _) c)
        left_inv := fun ⟨c₁, c₂⟩ ↦ by
          obtain ⟨a₁, rfl⟩ := ConjClasses.mk_surjective c₁
          obtain ⟨a₂, rfl⟩ := ConjClasses.mk_surjective c₂; rfl
        right_inv := fun c ↦ by obtain ⟨⟨a₁, a₂⟩, rfl⟩ := ConjClasses.mk_surjective c; rfl } :
          ConjClasses (Perm (Fin m)) × ConjClasses (Perm (Fin d)) ≃
            ConjClasses (Perm (Fin m) × Perm (Fin d))).trans
      { toFun := ConjClasses.map (Perm.finSumPermRangeEquiv m d).toMonoidHom
        invFun := ConjClasses.map (Perm.finSumPermRangeEquiv m d).symm.toMonoidHom
        left_inv := ConjClasses.forall_isConj.mpr fun g ↦
          congrArg ConjClasses.mk ((Perm.finSumPermRangeEquiv m d).symm_apply_apply g)
        right_inv := ConjClasses.forall_isConj.mpr fun g ↦
          congrArg ConjClasses.mk ((Perm.finSumPermRangeEquiv m d).apply_symm_apply g) })

private lemma blockConjClassesEquiv_of_parts_eq {m d : ℕ} {β : m.Partition} {γ : d.Partition}
    {σ₁ : Perm (Fin m)} {σ₂ : Perm (Fin d)}
    (hσ₁ : σ₁.partition.parts = β.parts) (hσ₂ : σ₂.partition.parts = γ.parts) :
    blockConjClassesEquiv m d (β, γ) = ConjClasses.mk (Perm.finSumPermRangeEquiv m d (σ₁, σ₂)) := by
  simp only [blockConjClassesEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_fn_mk, ← mk_eq_partitionEquivConjClasses_of_parts_eq hσ₁,
    ← mk_eq_partitionEquivConjClasses_of_parts_eq hσ₂]; rfl

private lemma evalCyclePartition_outerIndProd_rat {m d : ℕ}
    (ψ : ClassFunction ℚ (Perm (Fin m))) (φ : ClassFunction ℚ (Perm (Fin d)))
    (α : (m + d).Partition) :
    evalCyclePartition (ClassFunction.outerIndProd ψ φ) α =
      ∑ β : m.Partition, if h : β.parts ≤ α.parts then
        (∏ i ∈ Finset.Icc 1 (m + d), ((partMultiplicity α i).choose (partMultiplicity β i) : ℚ)) *
          evalCyclePartition ψ β * evalCyclePartition φ
            (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel_left m d)) (subPartition α β h))
      else 0 := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_partition_parts_eq α
  rw [evalCyclePartition_eq_apply _ hπ, ClassFunction.outerIndProd_def,
    indClassFunction_eq_sum_conjClasses_centralizer_ratio,
    ← Fintype.sum_equiv (blockConjClassesEquiv m d) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hterm (γ : d.Partition) :
      (let c := blockConjClassesEquiv m d (β, γ)
       if IsConj π ((Quotient.out c : Perm.finBlockSubgroup m d) : Perm (Fin (m + d))) then
         ((Nat.card (Subgroup.centralizer {π}) : ℚ) /
             (Nat.card (Subgroup.centralizer {Quotient.out c}) : ℚ)) *
           ClassFunction.toConjClasses (ClassFunction.comap
             (Perm.finSumPermRangeEquiv m d).symm.toMonoidHom (ClassFunction.externalProd ψ φ)) c
       else 0) =
        if β.parts + γ.parts = α.parts then ((zPart α : ℚ) / ((zPart β * zPart γ : ℕ) : ℚ)) *
          (evalCyclePartition ψ β * evalCyclePartition φ γ) else 0 := by
    obtain ⟨σ₁, hσ₁⟩ := exists_perm_partition_parts_eq β
    obtain ⟨σ₂, hσ₂⟩ := exists_perm_partition_parts_eq γ
    set h₀ := Perm.finSumPermRangeEquiv m d (σ₁, σ₂); set c := blockConjClassesEquiv m d (β, γ)
    have hc : c = ConjClasses.mk h₀ := blockConjClassesEquiv_of_parts_eq hσ₁ hσ₂
    have hout := ConjClasses.mk_eq_mk_iff_isConj.mp ((Quotient.out_eq c).trans hc)
    have houtG := (Perm.finBlockSubgroup m d).subtype.map_isConj hout
    have hconj_iff : IsConj π ((Quotient.out c : Perm.finBlockSubgroup m d) : Perm (Fin (m + d))) ↔
        β.parts + γ.parts = α.parts := by
      have h1 : IsConj π ((Quotient.out c : Perm.finBlockSubgroup m d) : Perm (Fin (m + d))) ↔
          IsConj π (h₀ : Perm (Fin (m + d))) :=
        ⟨fun hx ↦ hx.trans houtG, fun hx ↦ hx.trans houtG.symm⟩
      rw [h1, Perm.coe_finSumPermRangeEquiv_apply, Perm.partition_eq_of_isConj,
        Nat.Partition.ext_iff, hπ, Perm.parts_partition_finSumPerm, hσ₁, hσ₂, eq_comm]
    dsimp only; rw [if_congr hconj_iff rfl rfl]; split_ifs with hparts
    · rw [TauCeti.nat_card_centralizer_eq_zPart, TauCeti.zPart_congr hπ,
        natCard_centralizer_of_isConj hout, natCard_centralizer_finSumPermRangeEquiv,
        TauCeti.zPart_congr hσ₁, TauCeti.zPart_congr hσ₂, hc,
        ClassFunction.toConjClasses_mk, ClassFunction.comap_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, ClassFunction.externalProd_apply,
        evalCyclePartition_eq_apply ψ hσ₁, evalCyclePartition_eq_apply φ hσ₂]
    · rfl
  simp_rw [hterm]
  by_cases h : β.parts ≤ α.parts
  · rw [dite_eq_left h]
    let γ₀ := Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel_left m d)) (subPartition α β h)
    have hγ₀_sub := TauCeti.parts_equivCast (Nat.add_sub_cancel_left m d) (subPartition α β h)
    have hγ₀_parts : γ₀.parts = α.parts - β.parts := hγ₀_sub.trans (parts_subPartition α β h)
    refine (Finset.sum_eq_single γ₀ (fun γ _ hne ↦ ?_)
      (fun hmem ↦ absurd (Finset.mem_univ γ₀) hmem)).trans ?_
    · refine ite_eq_right fun (hadd : β.parts + γ.parts = α.parts) ↦ hne (Nat.Partition.ext ?_)
      rw [hγ₀_parts, ← hadd, add_tsub_cancel_left]
    · have hadd : β.parts + γ₀.parts = α.parts := by rw [hγ₀_parts, add_tsub_cancel_of_le h]
      rw [ite_eq_left hadd, TauCeti.zPart_congr hγ₀_sub, zPart_div_zPart_mul_zPart α β h, mul_assoc]
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun γ _ ↦ ite_eq_right fun (hadd : β.parts + γ.parts = α.parts) ↦
      h (hadd ▸ Multiset.le_add_right β.parts γ.parts)

private lemma linearMap_eq_of_intCast {R G : Type*} [CommRing R] [Group G] [Finite G]
    (L₁ L₂ : ClassFunction R G →ₗ[R] R)
    (h : ∀ χ₀ : ClassFunction ℤ G,
      L₁ (ClassFunction.map (Int.castRingHom R) χ₀) = L₂ (ClassFunction.map (Int.castRingHom R) χ₀))
    (χ : ClassFunction R G) : L₁ χ = L₂ χ := by
  classical
  cases nonempty_fintype G
  let ind (c : ConjClasses G) : ClassFunction ℤ G :=
    ClassFunction.ofConjClasses fun c' ↦ if c' = c then 1 else 0
  have hexp : χ = ∑ c : ConjClasses G,
      ClassFunction.toConjClasses χ c • ClassFunction.map (Int.castRingHom R) (ind c) := by
    ext g; rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ClassFunction.map_apply,
      ind, ClassFunction.ofConjClasses_apply]; symm
    refine (Finset.sum_eq_single (ConjClasses.mk g) (fun c _ hc ↦ by simp [hc.symm])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)).trans ?_
    simp [ClassFunction.toConjClasses_mk]
  rw [hexp, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, map_smul, h]

private noncomputable def externalProdBilin (R : Type*) [CommRing R] (m d : ℕ) :
    ClassFunction R (Perm (Fin m)) →ₗ[R] ClassFunction R (Perm (Fin d)) →ₗ[R]
      ClassFunction R (Perm (Fin m) × Perm (Fin d)) :=
  LinearMap.mk₂ R ClassFunction.externalProd
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [mul_assoc])
    (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp [mul_left_comm])

/-- Cycle-type evaluation formula for the outer induction product $\psi \circledast \varphi$ on
$S_{m + d}$ over any commutative ring $R$: for $\alpha = (1^{a_1}, \dots) \vdash m + d$,
$(\psi \circledast \varphi)(\alpha)$ sums $\left(\prod_{i=1}^{m + d} \binom{a_i}{b_i}\right)
\psi(\beta) \varphi(\alpha - \beta)$ over $\beta \vdash m$ with $\beta \subseteq \alpha$. -/
theorem evalCyclePartition_outerIndProd {R : Type*} [CommRing R] {m d : ℕ}
    (ψ : ClassFunction R (Perm (Fin m))) (φ : ClassFunction R (Perm (Fin d)))
    (α : (m + d).Partition) :
    evalCyclePartition (ClassFunction.outerIndProd ψ φ) α =
      ∑ β : m.Partition, if h : β.parts ≤ α.parts then
        (∏ i ∈ Finset.Icc 1 (m + d), ((partMultiplicity α i).choose (partMultiplicity β i) : R)) *
          evalCyclePartition ψ β * evalCyclePartition φ
            (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel_left m d)) (subPartition α β h))
      else 0 := by
  let coeff (β : m.Partition) : R :=
    ∏ i ∈ Finset.Icc 1 (m + d), ((partMultiplicity α i).choose (partMultiplicity β i) : R)
  let subCast (β : m.Partition) (h : β.parts ≤ α.parts) : d.Partition :=
    Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel_left m d)) (subPartition α β h)
  let lhsBilin : ClassFunction R (Perm (Fin m)) →ₗ[R] ClassFunction R (Perm (Fin d)) →ₗ[R] R :=
    (externalProdBilin R m d).compr₂ ((evalCyclePartitionLinear R α).comp
      ((Subgroup.indClassFunction (Perm.finBlockSubgroup m d)).comp
        (ClassFunction.comap (Perm.finSumPermRangeEquiv m d).symm.toMonoidHom)))
  let rhsBilin : ClassFunction R (Perm (Fin m)) →ₗ[R] ClassFunction R (Perm (Fin d)) →ₗ[R] R :=
    ∑ β : m.Partition, if h : β.parts ≤ α.parts then
      coeff β • ((LinearMap.mul R R).comp (evalCyclePartitionLinear R β)).compl₂
        (evalCyclePartitionLinear R (subCast β h)) else 0
  have hrhs (ψ' : ClassFunction R (Perm (Fin m))) (φ' : ClassFunction R (Perm (Fin d))) :
      rhsBilin ψ' φ' = ∑ β : m.Partition, if h : β.parts ≤ α.parts then
        coeff β * evalCyclePartition ψ' β * evalCyclePartition φ' (subCast β h) else 0 := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs with h
    · simp only [LinearMap.smul_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        LinearMap.mul_apply', smul_eq_mul, evalCyclePartitionLinear, LinearMap.coe_mk,
        AddHom.coe_mk]; ring
    · rfl
  rw [ClassFunction.outerIndProd_def, ← hrhs ψ φ]; change lhsBilin ψ φ = rhsBilin ψ φ
  exact linearMap_eq_of_intCast (lhsBilin.flip φ) (rhsBilin.flip φ)
    (fun ψ₀ ↦ linearMap_eq_of_intCast (lhsBilin _) (rhsBilin _)
      (fun φ₀ ↦ by
        have hint : evalCyclePartition (ClassFunction.outerIndProd ψ₀ φ₀) α =
            ∑ β : m.Partition, if h : β.parts ≤ α.parts then
              (∏ i ∈ Finset.Icc 1 (m + d),
                ((partMultiplicity α i).choose (partMultiplicity β i) : ℤ)) *
                evalCyclePartition ψ₀ β * evalCyclePartition φ₀ (subCast β h) else 0 := by
          refine Int.cast_injective (α := ℚ) ?_
          have hrat := evalCyclePartition_outerIndProd_rat
            (ClassFunction.map (Int.castRingHom ℚ) ψ₀)
            (ClassFunction.map (Int.castRingHom ℚ) φ₀) α
          rw [← ClassFunction.map_outerIndProd, evalCyclePartition_map] at hrat
          simpa [subCast, Int.cast_sum, apply_dite (Int.cast : ℤ → ℚ), Int.cast_mul,
            Int.cast_prod] using hrat
        change evalCyclePartition (Subgroup.indClassFunction _
          (ClassFunction.comap _ (ClassFunction.externalProd _ _))) α = rhsBilin _ _
        rw [← ClassFunction.outerIndProd_def, ← ClassFunction.map_outerIndProd,
          evalCyclePartition_map, hrhs]
        simpa [coeff, subCast, apply_dite (Int.castRingHom R)] using
          congrArg (Int.castRingHom R) hint) φ) ψ

/-- Pointwise evaluation of $\psi \circledast \varphi$ at any permutation $\pi \in S_{m + d}$
whose cycle partition has parts $\alpha.\mathrm{parts}$. -/
theorem outerIndProd_apply_of_parts_eq {R : Type*} [CommRing R] {m d : ℕ}
    (ψ : ClassFunction R (Perm (Fin m))) (φ : ClassFunction R (Perm (Fin d)))
    {π : Perm (Fin (m + d))} {α : (m + d).Partition} (hπ : π.partition.parts = α.parts) :
    (ClassFunction.outerIndProd ψ φ).1 π =
      ∑ β : m.Partition, if h : β.parts ≤ α.parts then
        (∏ i ∈ Finset.Icc 1 (m + d), ((partMultiplicity α i).choose (partMultiplicity β i) : R)) *
          evalCyclePartition ψ β * evalCyclePartition φ
            (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel_left m d)) (subPartition α β h))
      else 0 := by
  rw [← evalCyclePartition_eq_apply _ hπ, evalCyclePartition_outerIndProd]

/-- Cycle-type evaluation formula for outer induction from $S_m \times S_{n - m}$ to $S_n$ when
$m \le n$, over any commutative ring $R$: for $\alpha = (1^{a_1}, \dots, n^{a_n}) \vdash n$,
$(\psi \circledast \varphi)(\alpha) = \sum_{\beta \vdash m,\, \forall i\, b_i \le a_i}
\left(\prod_{i=1}^n \binom{a_i}{b_i}\right) \psi(\beta)\, \varphi(\alpha - \beta)$. -/
theorem outerIndProd_evalCyclePartition_sub {R : Type*} [CommRing R] {n m : ℕ} (hmn : m ≤ n)
    (ψ : ClassFunction R (Perm (Fin m))) (φ : ClassFunction R (Perm (Fin (n - m))))
    (α : n.Partition) :
    evalCyclePartition (ClassFunction.outerIndProd ψ φ)
        (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_of_le hmn).symm) α) =
      ∑ β : m.Partition, if h : β.parts ≤ α.parts then
        (∏ i ∈ Finset.Icc 1 n, ((partMultiplicity α i).choose (partMultiplicity β i) : R)) *
          evalCyclePartition ψ β * evalCyclePartition φ (subPartition α β h)
      else 0 := by
  have hcast : ∀ {d : ℕ} (hd : m + d = n) (φ' : ClassFunction R (Perm (Fin d))),
      evalCyclePartition (ClassFunction.outerIndProd ψ φ')
        (Equiv.cast (congrArg Nat.Partition hd.symm) α) =
        ∑ β : m.Partition, if h : β.parts ≤ α.parts then
          (∏ i ∈ Finset.Icc 1 n, ((partMultiplicity α i).choose (partMultiplicity β i) : R)) *
            evalCyclePartition ψ β * evalCyclePartition φ'
              (Equiv.cast (congrArg Nat.Partition (by omega)) (subPartition α β h))
        else 0 := by rintro d rfl φ'; simpa using evalCyclePartition_outerIndProd ψ φ' α
  rw [hcast (Nat.add_sub_of_le hmn) φ]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs with h <;> rfl

end Papers.arxiv_2509_13190
