module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import Mathlib.Basic.Complex.Basic
import TauCeti.Combinatorics.Enumerative.Partition.BoxMove
import Mathlib.Data.List.Sort

/-!
# Partition Combinatorics, Lemma 35, and Finite `FDRep` Direct Sums (Section 4)

Supporting combinatorial and representation-theoretic foundations for Section 4 of Kaski and
Michałek (ITCS 2025):

- Partitions with at most `d` parts (`partLe`), `λ!` (`partFactorial`), `D(λ)` (`dFactor`), and
  tuple frequency profiles.
- **Lemma 35**: `K_{α, μ} ≠ 0 ↔ α ⊵ μ`, and in particular `μ ∈ I(p, d)` with `K_{α, μ} ≠ 0`
  implies `α ∈ I(p, d)`.
- Finite direct sums `piFDRep` and multiplicity representations `multFDRep` in `FDRep ℂ G`,
  together with characters and `Hom`-space dimension identities.
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace Papers.lipics_itcs_2025_64

/-! ### Part 1: Partitions with at most `d` parts and tuple profiles -/

section PartitionCombinatorics

/-- The finite set `I(p, d)` of integer partitions of `p` with at most `d` parts. -/
def partLe (p d : ℕ) : Finset p.Partition :=
  Finset.univ.filter fun lam => lam.parts.card ≤ d

/-- `λ! = ∏_j λ_j!` for a partition `λ` of `p`. -/
def partFactorial {p : ℕ} (lam : p.Partition) : ℕ :=
  (lam.parts.map Nat.factorial).prod

/-- `D(λ) = (d - k)! ∏_{ℓ=1}^p (|{j ∈ [k] : λ_j = ℓ}|)!` for a partition `λ` of `p` into `k`
parts. -/
def dFactor (d : ℕ) {p : ℕ} (lam : p.Partition) : ℕ :=
  (d - lam.parts.card).factorial * ∏ ℓ ∈ Finset.Icc 1 p, (lam.parts.count ℓ).factorial

theorem dFactor_pos (d : ℕ) {p : ℕ} (lam : p.Partition) : 0 < dFactor d lam := by
  unfold dFactor
  refine Nat.mul_pos (Nat.factorial_pos _) ?_
  exact Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- The frequency profile `c(a) = |{ℓ ∈ [p] : I ℓ = a}|` of a tuple `I : Fin p → Fin d`. -/
def tupleProfile {d p : ℕ} (I : Fin p → Fin d) (a : Fin d) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin p => I ℓ = a).card

/-- The sum of the frequency profile of `I : Fin p → Fin d` is `p`. -/
theorem sum_tupleProfile {d p : ℕ} (I : Fin p → Fin d) :
    ∑ a : Fin d, tupleProfile I a = p := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset (Fin d))) (f := I)
    (fun _ _ => Finset.mem_univ _)
  simpa [tupleProfile] using h.symm

/-- The partition of `p` obtained from the positive entries of `tupleProfile I`. -/
def tuplePartition {d p : ℕ} (I : Fin p → Fin d) : p.Partition :=
  Nat.Partition.ofSums p ((Finset.univ : Finset (Fin d)).val.map (tupleProfile I)) (by
    change ∑ a : Fin d, tupleProfile I a = p
    exact sum_tupleProfile I)

theorem tuplePartition_parts {d p : ℕ} (I : Fin p → Fin d) :
    (tuplePartition I).parts =
      ((Finset.univ : Finset (Fin d)).val.map (tupleProfile I)).filter (· ≠ 0) := by
  rfl

/-- `tuplePartition I` has at most `d` parts. -/
theorem tuplePartition_mem_partLe {d p : ℕ} (I : Fin p → Fin d) :
    tuplePartition I ∈ partLe p d := by
  rw [partLe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  change (((Finset.univ : Finset (Fin d)).val.map (tupleProfile I)).filter (· ≠ 0)).card ≤ d
  calc (((Finset.univ : Finset (Fin d)).val.map (tupleProfile I)).filter (· ≠ 0)).card
      ≤ ((Finset.univ : Finset (Fin d)).val.map (tupleProfile I)).card :=
        Multiset.card_le_card (Multiset.filter_le _ _)
    _ = d := by simp

/-- The set of frequency profiles `c : Fin d → ℕ` whose nonzero values form `μ.parts`. -/
def profileSet (d : ℕ) {p : ℕ} (μ : p.Partition) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (p + 1)).filter fun c =>
    ((Finset.univ : Finset (Fin d)).val.map c).filter (· ≠ 0) = μ.parts

theorem mem_profileSet_iff {d p : ℕ} {μ : p.Partition} {c : Fin d → ℕ} :
    c ∈ profileSet d μ ↔ ((Finset.univ : Finset (Fin d)).val.map c).filter (· ≠ 0) = μ.parts := by
  rw [profileSet, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun a => ?_, h⟩
    rw [Finset.mem_range]
    by_cases h0 : c a = 0
    · omega
    · have hmem : c a ∈ μ.parts := by
        rw [← h, Multiset.mem_filter]
        exact ⟨Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr (Finset.mem_univ a), rfl⟩, h0⟩
      exact Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hmem)

theorem tupleProfile_mem_profileSet {d p : ℕ} (I : Fin p → Fin d) :
    tupleProfile I ∈ profileSet d (tuplePartition I) :=
  mem_profileSet_iff.mpr rfl

/-- Every part of a partition of `p` lies in `[1, p]`. -/
private theorem mem_Icc_of_mem_parts {p : ℕ} {μ : p.Partition} {x : ℕ} (hx : x ∈ μ.parts) :
    x ∈ Finset.Icc 1 p := by
  rw [Finset.mem_Icc]
  exact ⟨μ.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩

/-- For `c ∈ profileSet d μ` (`μ ∈ partLe p d`), the multiset of values of `c` is determined by
`μ` alone: `count 0 = d - μ.parts.card` and `count v = μ.parts.count v` for `v ≠ 0`. -/
private theorem card_filter_eq_of_mem_profileSet {d p : ℕ} {μ : p.Partition}
    (hμ : μ ∈ partLe p d) {c : Fin d → ℕ} (hc : c ∈ profileSet d μ) :
    (Finset.univ.filter fun a : Fin d => c a = 0).card = d - μ.parts.card ∧
    ∀ v : ℕ, v ≠ 0 → (Finset.univ.filter fun a : Fin d => c a = v).card = μ.parts.count v := by
  have hfilt : ((Finset.univ : Finset (Fin d)).val.map c).filter (· ≠ 0) = μ.parts :=
    mem_profileSet_iff.mp hc
  have hle : μ.parts.card ≤ d := (Finset.mem_filter.mp hμ).2
  have hnz : ∀ v : ℕ, v ≠ 0 →
      (Finset.univ.filter fun a : Fin d => c a = v).card = μ.parts.count v := by
    intro v hv
    rw [← hfilt, Multiset.count_filter, ite_eq_left hv, Multiset.count_map]
    simp only [Finset.card, Finset.filter_val, eq_comm]
  have hpos_card : (Finset.univ.filter fun a : Fin d => ¬c a = 0).card = μ.parts.card := by
    rw [← hfilt, Multiset.filter_map, Multiset.card_map]
    rfl
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d))) (p := fun a => c a = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact ⟨by omega, hnz⟩

/-- The canonical profile `c₀` associated to `μ ∈ partLe p d`. -/
def canonicalProfile (d : ℕ) {p : ℕ} (μ : p.Partition) : Fin d → ℕ :=
  fun a => (μ.parts.sort (· ≥ ·)).getD a.val 0

theorem canonicalProfile_mem_profileSet {d p : ℕ} {μ : p.Partition}
    (hμ : μ ∈ partLe p d) : canonicalProfile d μ ∈ profileSet d μ := by
  have hle : μ.parts.card ≤ d := (Finset.mem_filter.mp hμ).2
  rw [mem_profileSet_iff]
  set L := μ.parts.sort (· ≥ ·)
  have hlen : L.length = μ.parts.card := Multiset.length_sort _
  have hLpos : ∀ x ∈ L, x ≠ 0 := fun x hx =>
    (μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)).ne'
  ext v
  by_cases hv : v = 0
  · subst hv
    rw [Multiset.count_filter]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact (Multiset.count_eq_zero.mpr fun h => (μ.parts_pos h).ne' rfl).symm
  · rw [Multiset.count_filter, ite_eq_left hv, Multiset.count_map]
    have hcount_L : μ.parts.count v = L.count v := by
      have := μ.parts.sort_eq (· ≥ ·)
      rw [← this, Multiset.coe_count]
    rw [hcount_L]
    have h1 : (Multiset.filter (fun a : Fin d => v = canonicalProfile d μ a)
        (Finset.univ : Finset (Fin d)).val).card =
        (Finset.univ.filter fun a : Fin d => L.getD a.val 0 = v).card := by
      simp only [canonicalProfile, L, Finset.card, Finset.filter_val, eq_comm]
      rfl
    rw [h1]
    have h2 : (Finset.univ.filter fun a : Fin d => L.getD a.val 0 = v).card =
        (Finset.univ.filter fun i : Fin L.length => L[i.val] = v).card := by
      refine Finset.card_bij (fun a ha => ⟨a.val, by
        have hav : L.getD a.val 0 = v := (Finset.mem_filter.mp ha).2
        by_contra hge
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hav
        exact hv hav.symm⟩) ?_ ?_ ?_
      · intro a ha
        have hav : L.getD a.val 0 = v := (Finset.mem_filter.mp ha).2
        have hlt : a.val < L.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hav
          exact hv hav.symm
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [← List.getD_eq_getElem _ 0 hlt]⟩
      · intro a₁ _ a₂ _ h
        exact Fin.ext (congrArg (fun x : Fin L.length => x.val) h)
      · intro i hi
        have hil : i.val < d := i.isLt.trans_le (hlen.symm ▸ hle)
        refine ⟨⟨i.val, hil⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [List.getD_eq_getElem _ 0 i.isLt]
        exact (Finset.mem_filter.mp hi).2
    rw [h2, List.count_eq_countP]
    have h3 : ∀ (M : List ℕ), M.countP (· == v) =
        (Finset.univ.filter fun i : Fin M.length => M[i.val] = v).card := fun M => by
      induction M with
      | nil => simp
      | cons a t ih =>
        rw [List.countP_cons, ih]
        have hsucc := Fin.card_filter_univ_succ
          (fun i : Fin (t.length + 1) => (a :: t)[i.val] = v)
        simp only [List.length_cons] at hsucc ⊢
        rw [hsucc]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          beq_iff_eq]
        split_ifs <;> omega
    exact (h3 L).symm

/-- Two profiles in `profileSet d μ` differ by a permutation of `Fin d`. -/
private theorem exists_perm_of_mem_profileSet {d p : ℕ} {μ : p.Partition} (hμ : μ ∈ partLe p d)
    {c₁ c₂ : Fin d → ℕ} (hc₁ : c₁ ∈ profileSet d μ) (hc₂ : c₂ ∈ profileSet d μ) :
    ∃ π : Equiv.Perm (Fin d), c₂ ∘ π = c₁ := by
  have h1 := card_filter_eq_of_mem_profileSet hμ hc₁
  have h2 := card_filter_eq_of_mem_profileSet hμ hc₂
  have hfib : ∀ v : ℕ, Fintype.card {a : Fin d // c₁ a = v} =
      Fintype.card {a : Fin d // c₂ a = v} := fun v => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hv : v = 0
    · subst hv; rw [h1.1, h2.1]
    · rw [h1.2 v hv, h2.2 v hv]
  let π : Equiv.Perm (Fin d) := Equiv.ofFiberEquiv fun v => Fintype.equivOfCardEq (hfib v)
  refine ⟨π, funext fun a => ?_⟩
  change c₂ (π a) = c₁ a
  exact Equiv.ofFiberEquiv_map (fun v => Fintype.equivOfCardEq (hfib v)) a

/-- **Profile counting identity:** for `μ ∈ I(p, d)`, `|profileSet d μ| * D(μ) = d!`. -/
theorem card_profileSet_mul_dFactor {d p : ℕ} {μ : p.Partition} (hμ : μ ∈ partLe p d) :
    (profileSet d μ).card * dFactor d μ = d.factorial := by
  let c₀ := canonicalProfile d μ
  have hc₀ : c₀ ∈ profileSet d μ := canonicalProfile_mem_profileSet hμ
  let H : Subgroup (Equiv.Perm (Fin d)) := TauCeti.fiberSubgroup c₀
  have hcardH : Nat.card H = dFactor d μ := by
    rw [Nat.card_congr (TauCeti.fiberSubgroupMulEquivPiPerm c₀).toEquiv]
    -- The nontrivial fibers are at `v ∈ insert 0 (Icc 1 p)`
    let S : Finset ℕ := insert 0 (Finset.Icc 1 p)
    have hrange : ∀ a : Fin d, c₀ a ∈ S := fun a => by
      by_cases h0 : c₀ a = 0
      · rw [h0]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (@mem_Icc_of_mem_parts p μ (c₀ a) ?_)
        have hf := mem_profileSet_iff.mp hc₀
        rw [← hf, Multiset.mem_filter]
        exact ⟨Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr (Finset.mem_univ a), rfl⟩, h0⟩
    have heq_sub : (∀ v : ℕ, Equiv.Perm {a : Fin d // c₀ a = v}) ≃
        (∀ v : S, Equiv.Perm {a : Fin d // c₀ a = v.1}) :=
      { toFun := fun f v => f v.1
        invFun := fun f v => if hv : v ∈ S then f ⟨v, hv⟩ else 1
        left_inv := fun f => funext fun v => by
          by_cases hv : v ∈ S
          · simp [hv]
          · simp only [hv, ↓reduceDIte]
            ext ⟨a, ha⟩
            exact absurd (ha ▸ hrange a) hv
        right_inv := fun f => funext fun ⟨v, hv⟩ => by simp [hv] }
    rw [Nat.card_congr heq_sub, Nat.card_pi]
    simp only [Nat.card_perm]
    have hfib := card_filter_eq_of_mem_profileSet hμ hc₀
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 p := by simp
    rw [Finset.prod_coe_sort S (fun v => (Nat.card {a : Fin d // c₀ a = v}).factorial),
      Finset.prod_insert h0not]
    have h0c : Nat.card {a : Fin d // c₀ a = 0} = d - μ.parts.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hfib.1
    rw [h0c, dFactor]
    congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have hℓ0 : ℓ ≠ 0 := by
      have := (Finset.mem_Icc.mp hℓ).1; omega
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfib.2 ℓ hℓ0]
  -- Bijection `(Perm (Fin d) ⧸ H) ≃ profileSet d μ` via `πH ↦ (fun a => c₀ (π⁻¹ a))`
  have hquot : (Equiv.Perm (Fin d) ⧸ H) ≃ profileSet d μ := by
    refine Equiv.ofBijective
      (fun q => Quotient.liftOn' q (fun π => ⟨fun a => c₀ (π⁻¹ a), by
        rw [mem_profileSet_iff]
        have hmap : (Finset.univ : Finset (Fin d)).val.map (fun a => c₀ (π⁻¹ a)) =
            (Finset.univ : Finset (Fin d)).val.map c₀ := by
          have : (Finset.univ : Finset (Fin d)).val.map (fun a => c₀ (π⁻¹ a)) =
              ((Finset.univ : Finset (Fin d)).val.map (fun a => π⁻¹ a)).map c₀ := by
            rw [Multiset.map_map]; rfl
          rw [this]
          congr 1
          exact congrArg Finset.val (Finset.map_univ_equiv π⁻¹)
        rw [hmap]
        exact mem_profileSet_iff.mp hc₀⟩) (fun π₁ π₂ hrel => Subtype.ext (funext fun a => by
          have hmem : π₁⁻¹ * π₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
          have hf := TauCeti.mem_fiberSubgroup.mp hmem (π₂⁻¹ a)
          simpa [Equiv.Perm.mul_apply] using hf))) ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using QuotientGroup.induction_on with
      | H π₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H π₂ =>
          apply QuotientGroup.eq.mpr
          rw [TauCeti.mem_fiberSubgroup]
          intro a
          have h := congrFun (congrArg Subtype.val hq) (π₂ a)
          simpa [Equiv.Perm.mul_apply] using h
    · rintro ⟨c, hc⟩
      obtain ⟨π, hπ⟩ := exists_perm_of_mem_profileSet hμ hc hc₀
      refine ⟨QuotientGroup.mk π⁻¹, Subtype.ext (funext fun a => ?_)⟩
      change c₀ ((π⁻¹)⁻¹ a) = c a
      rw [inv_inv]
      exact congrFun hπ a
  have hcard_q : Nat.card (Equiv.Perm (Fin d) ⧸ H) = (profileSet d μ).card := by
    rw [Nat.card_congr hquot, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hlag := Subgroup.index_mul_card H
  rw [Subgroup.index_eq_card, hcard_q, hcardH, Nat.card_perm, Nat.card_fin] at hlag
  exact hlag

theorem dFactor_dvd_factorial {d p : ℕ} {μ : p.Partition} (hμ : μ ∈ partLe p d) :
    dFactor d μ ∣ d.factorial :=
  ⟨(profileSet d μ).card, (mul_comm _ _).trans (card_profileSet_mul_dFactor hμ) |>.symm⟩

theorem card_profileSet_eq_div {d p : ℕ} {μ : p.Partition} (hμ : μ ∈ partLe p d) :
    (profileSet d μ).card = d.factorial / dFactor d μ :=
  Nat.eq_div_of_mul_eq_left (dFactor_pos d μ).ne' (card_profileSet_mul_dFactor hμ)

/-- For `μ ∈ I(p, d)` and any `c ∈ profileSet d μ`, the fiber `{I : Fin p → Fin d | tupleProfile I =
c}` with the `S_p`-action `σ • I = I ∘ σ⁻¹` has the same fixed-point count as `S_p ⧸ H_μ`. -/
theorem card_fixed_fiber_eq_fixed_tabloids {d p : ℕ} {μ : p.Partition} (hμ : μ ∈ partLe p d)
    {c : Fin d → ℕ} (hc : c ∈ profileSet d μ) (σ : Equiv.Perm (Fin p)) :
    Nat.card {I : Fin p → Fin d // tupleProfile I = c ∧ I ∘ σ = I} =
      Nat.card {q : Equiv.Perm (Fin p) ⧸ TauCeti.youngSubgroup μ // σ • q = q} := by
  have hle : μ.parts.card ≤ d := (Finset.mem_filter.mp hμ).2
  have hlen : (μ.parts.sort (· ≥ ·)).length = μ.parts.card := Multiset.length_sort _
  obtain ⟨π, hπ⟩ := exists_perm_of_mem_profileSet hμ (canonicalProfile_mem_profileSet hμ) hc
  -- Build a base tuple `I₀ : Fin p → Fin d` with `tupleProfile I₀ = c` and `stabilizer = H_μ`
  let blockToFin : Fin (μ.parts.sort (· ≥ ·)).length → Fin d :=
    fun i => π ⟨i.val, i.isLt.trans_le (hlen.symm ▸ hle)⟩
  have hblock_inj : Function.Injective blockToFin := fun i j hij =>
    Fin.ext (by simpa using congrArg Fin.val (π.injective hij))
  let I₀ : Fin p → Fin d := fun ℓ => blockToFin (TauCeti.youngBlock μ ℓ)
  have hI₀_prof : tupleProfile I₀ = c := by
    funext a
    rw [tupleProfile]
    have ha_eq : c a = canonicalProfile d μ (π⁻¹ a) := by
      have := congrFun hπ (π⁻¹ a)
      simpa using this
    rw [ha_eq, canonicalProfile]
    by_cases hlt : (π⁻¹ a).val < (μ.parts.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ 0 hlt]
      let i : Fin (μ.parts.sort (· ≥ ·)).length := ⟨(π⁻¹ a).val, hlt⟩
      have heq_f : (Finset.univ.filter fun ℓ : Fin p => I₀ ℓ = a) =
          Finset.univ.filter fun ℓ : Fin p => TauCeti.youngBlock μ ℓ = i := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, I₀, blockToFin]
        constructor
        · intro h
          have h1 := π.injective (h.trans (π.apply_symm_apply a).symm)
          exact Fin.ext (by simpa [i] using congrArg Fin.val h1)
        · intro h
          rw [h]
          exact π.apply_symm_apply a
      rw [heq_f, ← Fintype.card_subtype]
      rw [← Fintype.card_congr (TauCeti.youngBlockEquiv μ i), Fintype.card_fin]
    · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt hlt)]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ℓ _ heq
      have h1 := π.injective (heq.trans (π.apply_symm_apply a).symm)
      have := (TauCeti.youngBlock μ ℓ).isLt
      have hv : (TauCeti.youngBlock μ ℓ).val = (π⁻¹ a).val := congrArg Fin.val h1
      omega
  -- Bijection `(S_p ⧸ H_μ) ≃ {I // tupleProfile I = c}` sending `gH ↦ fun ℓ => I₀ (g⁻¹ ℓ)`
  let e : (Equiv.Perm (Fin p) ⧸ TauCeti.youngSubgroup μ) ≃
      {I : Fin p → Fin d // tupleProfile I = c} :=
    Equiv.ofBijective
      (fun q => Quotient.liftOn' q (fun g => ⟨fun ℓ => I₀ (g⁻¹ ℓ), by
        funext a
        rw [← hI₀_prof, tupleProfile, tupleProfile]
        refine Finset.card_bij (fun ℓ _ => g⁻¹ ℓ) ?_ ?_ ?_
        · intro ℓ hℓ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
        · intro ℓ₁ _ ℓ₂ _ h; exact g⁻¹.injective h
        · intro ℓ hℓ
          exact ⟨g ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hℓ).2⟩, by simp⟩⟩)
        (fun g₁ g₂ hrel => Subtype.ext (funext fun ℓ => by
          have hmem : g₁⁻¹ * g₂ ∈ TauCeti.youngSubgroup μ := QuotientGroup.leftRel_apply.mp hrel
          have hblk := congrFun (TauCeti.mem_youngSubgroup_iff μ _ |>.mp hmem) (g₂⁻¹ ℓ)
          change I₀ (g₁⁻¹ ℓ) = I₀ (g₂⁻¹ ℓ)
          simpa [I₀, Equiv.Perm.mul_apply] using congrArg blockToFin hblk)))
      ⟨by
        intro q₁ q₂ hq
        induction q₁ using QuotientGroup.induction_on with
        | H g₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H g₂ =>
            apply QuotientGroup.eq.mpr
            rw [TauCeti.mem_youngSubgroup_iff]
            funext ℓ
            have h : I₀ (g₁⁻¹ (g₂ ℓ)) = I₀ (g₂⁻¹ (g₂ ℓ)) :=
              congrFun (congrArg Subtype.val hq) (g₂ ℓ)
            simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
            exact hblock_inj h,
       by
        rintro ⟨I, hI⟩
        have hfib : ∀ a : Fin d, Fintype.card {ℓ : Fin p // I ℓ = a} =
            Fintype.card {ℓ : Fin p // I₀ ℓ = a} := fun a => by
          rw [Fintype.card_subtype, Fintype.card_subtype]
          exact (congrFun hI a).trans (congrFun hI₀_prof a).symm
        let gInv : Equiv.Perm (Fin p) := Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hfib a)
        refine ⟨QuotientGroup.mk gInv⁻¹, Subtype.ext (funext fun ℓ => ?_)⟩
        change I₀ ((gInv⁻¹)⁻¹ ℓ) = I ℓ
        rw [inv_inv]
        exact Equiv.ofFiberEquiv_map (fun a => Fintype.equivOfCardEq (hfib a)) ℓ⟩
  -- `e` intertwines `σ • q` with `(fun ℓ => (e q).1 (σ⁻¹ ℓ))`
  have he_smul : ∀ (q : Equiv.Perm (Fin p) ⧸ TauCeti.youngSubgroup μ),
      (e (σ • q)).1 = fun ℓ => (e q).1 (σ⁻¹ ℓ) := fun q => by
    induction q using QuotientGroup.induction_on with
    | H g =>
      funext ℓ
      change I₀ ((σ * g)⁻¹ ℓ) = I₀ (g⁻¹ (σ⁻¹ ℓ))
      simp [mul_inv_rev]
  -- Fixed points under `σ` coincide (`I ∘ σ = I ↔ I ∘ σ⁻¹ = I`)
  have hfix : {I : Fin p → Fin d // tupleProfile I = c ∧ I ∘ σ = I} ≃
      {q : Equiv.Perm (Fin p) ⧸ TauCeti.youngSubgroup μ // σ • q = q} :=
    { toFun := fun ⟨I, hIc, hIσ⟩ => ⟨e.symm ⟨I, hIc⟩, by
        apply e.injective
        apply Subtype.ext
        rw [he_smul, e.apply_symm_apply]
        funext ℓ
        have := congrFun hIσ (σ⁻¹ ℓ)
        simpa using this.symm⟩
      invFun := fun ⟨q, hq⟩ => ⟨(e q).1, (e q).2, by
        have h1 : (e (σ • q)).1 = (e q).1 := congrArg (fun x => (e x).1) hq
        rw [he_smul] at h1
        funext ℓ
        have := congrFun h1 (σ ℓ)
        simpa using this.symm⟩
      left_inv := fun ⟨I, hIc, _⟩ => by
        apply Subtype.ext
        simp
      right_inv := fun ⟨q, _⟩ => Subtype.ext (e.symm_apply_apply q) }
  exact Nat.card_congr hfix

end PartitionCombinatorics

/-! ### Part 2: Lemma 35 (Kostka positivity ↔ dominance, restriction to `≤ d` parts) -/

section Lemma35

/-- Column-sets filling of a partition `ξ` with total content `w`: `S j` is the set of entries in
column `j`, of size `(ofPartition ξ).colLen j`, and each value `v` appears `w v` times across all
columns `j : Fin p`. -/
private def HasColumnSets {p : ℕ} (ξ : p.Partition) (w : ℕ → ℕ) : Prop :=
  ∃ S : Fin p → Finset ℕ,
    (∀ j : Fin p, (S j).card = (YoungDiagram.ofPartition ξ).colLen j.val) ∧
    (∀ v : ℕ, (Finset.univ.filter fun j : Fin p => v ∈ S j).card = w v)

/-- Base case: `μ` admits a column-sets filling of content `(ofPartition μ).rowLen`. -/
private theorem hasColumnSets_self {p : ℕ} (μ : p.Partition) :
    HasColumnSets μ (YoungDiagram.ofPartition μ).rowLen := by
  refine ⟨fun j => Finset.range ((YoungDiagram.ofPartition μ).colLen j.val),
    fun j => Finset.card_range _, fun v => ?_⟩
  have hrow_le : (YoungDiagram.ofPartition μ).rowLen v ≤ p := by
    rw [YoungDiagram.rowLen_ofPartition]
    by_cases hv : v < (μ.parts.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ 0 hv]
      exact Nat.Partition.le_of_mem_parts ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hv))
    · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt hv)]; exact Nat.zero_le p
  have hfilt : (Finset.univ.filter fun j : Fin p =>
      v ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen j.val)) =
      Finset.univ.filter fun j : Fin p => j.val < (YoungDiagram.ofPartition μ).rowLen v := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  rw [hfilt]
  have hbij : (Finset.univ.filter fun j : Fin p =>
      j.val < (YoungDiagram.ofPartition μ).rowLen v).card =
      (Finset.range ((YoungDiagram.ofPartition μ).rowLen v)).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      have hlt := Finset.mem_range.mp hk
      exact ⟨⟨k, hlt.trans_le hrow_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Box-move step: if `ξ` admits a column-sets filling of content `w` and `ξ.IsBoxMove ξ'`, then
`ξ'` also admits a column-sets filling of the same content `w`. -/
private theorem hasColumnSets_of_isBoxMove {p : ℕ} {ξ ξ' : p.Partition} {w : ℕ → ℕ}
    (hS : HasColumnSets ξ w) (hmove : ξ.IsBoxMove ξ') : HasColumnSets ξ' w := by
  obtain ⟨S, hScard, hScont⟩ := hS
  obtain ⟨a, b, hba, heq⟩ := Nat.Partition.isBoxMove_iff.mp hmove
  have ha1_mem : a + 1 ∈ ξ'.parts := by
    have hmem : a + 1 ∈ ξ'.parts + {a, b + 1} := by
      rw [heq]
      refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨?_, Nat.succ_ne_zero a⟩))
      simp
    rcases Multiset.mem_add.mp hmem with h1 | h2
    · exact h1
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
      omega
  have hb1_mem : b + 1 ∈ ξ.parts := by
    have hmem : b + 1 ∈ ξ.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) := by
      rw [← heq]
      exact Multiset.mem_add.mpr (Or.inr (by simp))
    rcases Multiset.mem_add.mp hmem with h1 | h2
    · exact h1
    · have h2' := (Multiset.mem_filter.mp h2).1
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2'
      omega
  have hap : a < p := Nat.lt_of_succ_le (Nat.Partition.le_of_mem_parts ha1_mem)
  have hbp : b < p := hba.trans hap
  -- Exact column-length effect of the box move
  have hcol : ∀ j : ℕ,
      (YoungDiagram.ofPartition ξ').colLen j + (if j = b then 1 else 0) =
      (YoungDiagram.ofPartition ξ).colLen j + (if j = a then 1 else 0) := fun j => by
    have hf := congrArg (fun m : Multiset ℕ => (m.filter (j < ·)).card) heq
    have hright : ((({a + 1, b} : Multiset ℕ).filter (· ≠ 0)).filter (j < ·)).card =
        (if j < a + 1 then 1 else 0) + (if j < b then 1 else 0) := by
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · have hfilt : (({a + 1, 0} : Multiset ℕ).filter (· ≠ 0)) = {a + 1} := by
          simp [Multiset.insert_eq_cons, Multiset.filter_singleton]
        rw [hfilt, Multiset.filter_singleton]
        split_ifs <;> simp <;> omega
      · have hfilt : (({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) = {a + 1, b} := by
          simp [Multiset.insert_eq_cons, hbpos.ne']
        rw [hfilt]
        simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
        split_ifs <;> simp
    simp only [Multiset.filter_add, Multiset.card_add, hright,
      ← YoungDiagram.colLen_ofPartition] at hf
    have hleft : (({a, b + 1} : Multiset ℕ).filter (j < ·)).card =
        (if j < a then 1 else 0) + (if j < b + 1 then 1 else 0) := by
      simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
      split_ifs <;> simp
    rw [hleft] at hf
    split_ifs at hf ⊢ <;> omega
  -- `colLen ξ a < colLen ξ b` because `b + 1 ∈ ξ.parts` exceeds `b` but not `a`
  have hcol_lt : (YoungDiagram.ofPartition ξ).colLen a < (YoungDiagram.ofPartition ξ).colLen b := by
    rw [YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition]
    have hsub : ξ.parts.filter (a < ·) + {b + 1} ≤ ξ.parts.filter (b < ·) := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = b + 1
      · subst hx
        rw [Multiset.count_add, Multiset.count_singleton_self,
          Multiset.count_filter_of_neg (by omega), Multiset.count_filter_of_pos (by omega),
          zero_add]
        exact Multiset.count_pos.mpr hb1_mem
      · rw [Multiset.count_add, Multiset.count_singleton, ite_eq_right hx, add_zero]
        by_cases hxa : a < x
        · rw [Multiset.count_filter_of_pos hxa, Multiset.count_filter_of_pos (by omega)]
        · rw [Multiset.count_filter_of_neg hxa]; exact Nat.zero_le _
    have hcard := Multiset.card_le_card hsub
    simp only [Multiset.card_add, Multiset.card_singleton] at hcard
    omega
  let ja : Fin p := ⟨a, hap⟩
  let jb : Fin p := ⟨b, hbp⟩
  have hlt_card : (S ja).card < (S jb).card := by
    rw [hScard ja, hScard jb]; exact hcol_lt
  have hsdiff : (S jb \ S ja).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact absurd (Finset.card_le_card hemp) (not_le_of_gt hlt_card)
  obtain ⟨x, hx⟩ := hsdiff
  have hxb : x ∈ S jb := (Finset.mem_sdiff.mp hx).1
  have hxa : x ∉ S ja := (Finset.mem_sdiff.mp hx).2
  let S' : Fin p → Finset ℕ := fun j =>
    if j = ja then insert x (S ja) else if j = jb then (S jb).erase x else S j
  refine ⟨S', fun j => ?_, fun v => ?_⟩
  · have hcj := hcol j.val
    by_cases hja : j = ja
    · subst hja
      simp only [S', ↓reduceIte, Finset.card_insert_of_notMem hxa, hScard ja, ja]
      have hne : a ≠ b := hba.ne'
      simp only [ja, hne, ↓reduceIte] at hcj
      omega
    · by_cases hjb : j = jb
      · subst hjb
        simp only [S', hja, ↓reduceIte, Finset.card_erase_of_mem hxb, hScard jb, jb]
        have hne : b ≠ a := hba.ne
        simp only [jb, hne, ↓reduceIte] at hcj
        omega
      · simp only [S', hja, hjb, ↓reduceIte, hScard j]
        have hnea : j.val ≠ a := fun h => hja (Fin.ext h)
        have hneb : j.val ≠ b := fun h => hjb (Fin.ext h)
        simp only [hnea, hneb, ↓reduceIte] at hcj
        omega
  · rw [← hScont v]
    by_cases hvx : v = x
    · subst v
      have h1 : (Finset.univ.filter fun j : Fin p => x ∈ S' j) =
          insert ja ((Finset.univ.filter fun j : Fin p => x ∈ S j).erase jb) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, S']
        by_cases hja : j = ja
        · subst hja; simp
        · by_cases hjb : j = jb
          · subst hjb; simp [hja]
          · simp [hja, hjb]
      rw [h1]
      have hja_not : ja ∉ (Finset.univ.filter fun j : Fin p => x ∈ S j).erase jb := by
        simp [hxa]
      have hjb_mem : jb ∈ Finset.univ.filter fun j : Fin p => x ∈ S j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
      rw [Finset.card_insert_of_notMem hja_not, Finset.card_erase_of_mem hjb_mem]
      have hpos : 1 ≤ (Finset.univ.filter fun j : Fin p => x ∈ S j).card :=
        Finset.card_pos.mpr ⟨jb, hjb_mem⟩
      omega
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
      split_ifs with hja hjb
      · subst hja; simp [Finset.mem_insert, hvx]
      · subst hjb; simp [Finset.mem_erase, hvx]
      · rfl

private theorem list_countP_eq_card_fin (L : List ℕ) (P : ℕ → Bool) :
    L.countP P = (Finset.univ.filter fun k : Fin L.length => P L[k.val] = true).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ih]
    have hsucc := Fin.card_filter_univ_succ (fun k : Fin (t.length + 1) => P (a :: t)[k.val] = true)
    simp only [List.length_cons] at hsucc ⊢
    rw [hsucc]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    cases hPa : P a <;> simp

/-- Row-sorting a column-sets filling produces a valid `SemistandardYoungTableau` of shape
`ofPartition α` and content `w`. -/
private theorem exists_ssyt_of_hasColumnSets {p : ℕ} {α : p.Partition} {w : ℕ → ℕ}
    (hS : HasColumnSets α w) :
    ∃ T : SemistandardYoungTableau (YoungDiagram.ofPartition α),
      ⇑(SemistandardYoungTableau.content T) = w := by
  obtain ⟨S, hScard, hScont⟩ := hS
  let D := YoungDiagram.ofPartition α
  have hrow_le_p : ∀ i : ℕ, D.rowLen i ≤ p := fun i => by
    rw [YoungDiagram.rowLen_ofPartition]
    by_cases hi : i < (α.parts.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ 0 hi]
      exact Nat.Partition.le_of_mem_parts ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt hi)]; exact Nat.zero_le p
  -- Raw column-strict filling `U i j`: the `i`-th smallest element of `S j`
  let U : ℕ → ℕ → ℕ := fun i j =>
    if hj : j < p then
      if hi : i < ((S ⟨j, hj⟩).sort (· ≤ ·)).length then
        ((S ⟨j, hj⟩).sort (· ≤ ·))[i]
      else 0
    else 0
  have hU_col_strict : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ D → U i₁ j < U i₂ j := by
    intro i₁ i₂ j hi hcell
    have hjp : j < p := (YoungDiagram.mem_iff_lt_rowLen.mp hcell).trans_le (hrow_le_p i₂)
    have hlen : ((S ⟨j, hjp⟩).sort (· ≤ ·)).length = D.colLen j := by
      rw [Finset.length_sort, hScard ⟨j, hjp⟩]
    have hi₂ : i₂ < ((S ⟨j, hjp⟩).sort (· ≤ ·)).length := by
      rw [hlen]; exact YoungDiagram.mem_iff_lt_colLen.mp hcell
    have hi₁ : i₁ < ((S ⟨j, hjp⟩).sort (· ≤ ·)).length := hi.trans hi₂
    simp only [U, hjp, hi₁, hi₂, ↓reduceDIte]
    have hle : ((S ⟨j, hjp⟩).sort (· ≤ ·))[i₁] ≤ ((S ⟨j, hjp⟩).sort (· ≤ ·))[i₂] :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort (S ⟨j, hjp⟩) (· ≤ ·)) i₁ i₂ hi₁ hi₂ hi
    have hne : ((S ⟨j, hjp⟩).sort (· ≤ ·))[i₁] ≠ ((S ⟨j, hjp⟩).sort (· ≤ ·))[i₂] := by
      intro heq
      have hnd := (S ⟨j, hjp⟩).sort_nodup (· ≤ ·)
      exact hi.ne ((List.Nodup.getElem_inj_iff hnd).mp heq)
    exact lt_of_le_of_ne hle hne
  -- Sort each row `i` weakly increasingly
  let rawRow (i : ℕ) : List ℕ := (List.range (D.rowLen i)).map (fun j => U i j)
  let sortedRow (i : ℕ) : List ℕ := (rawRow i).mergeSort (· ≤ ·)
  have hlen_sorted : ∀ i, (sortedRow i).length = D.rowLen i := fun i => by
    simp [sortedRow, rawRow]
  have hperm_sorted : ∀ i, (sortedRow i).Perm (rawRow i) := fun i =>
    List.mergeSort_perm (rawRow i) (· ≤ ·)
  have hpair_sorted : ∀ i, (sortedRow i).Pairwise (· ≤ ·) := fun i =>
    List.pairwise_mergeSort' (· ≤ ·) (rawRow i)
  let T : SemistandardYoungTableau D :=
    { entry := fun i j =>
        if h : (i, j) ∈ D then
          (sortedRow i)[j]'(by rw [hlen_sorted]; exact YoungDiagram.mem_iff_lt_rowLen.mp h)
        else 0
      row_weak' := fun {i j₁ j₂} hj hcell => by
        have hcell₁ : (i, j₁) ∈ D := D.up_left_mem le_rfl hj.le hcell
        simp only [hcell, hcell₁, ↓reduceDIte]
        exact List.pairwise_iff_getElem.mp (hpair_sorted i) j₁ j₂ _ _ hj
      col_strict' := fun {i₁ i₂ j} hi hcell => by
        have hcell₁ : (i₁, j) ∈ D := D.up_left_mem hi.le le_rfl hcell
        simp only [hcell, hcell₁, ↓reduceDIte]
        set x := (sortedRow i₂)[j]'(by
          rw [hlen_sorted]; exact YoungDiagram.mem_iff_lt_rowLen.mp hcell)
        -- Count entries ≤ x in `sortedRow i₂`: at least `j + 1`
        have hle_count : j + 1 ≤ (sortedRow i₂).countP (fun y => decide (y ≤ x)) := by
          have hj_lt : j < (sortedRow i₂).length := by
            rw [hlen_sorted]; exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
          rw [list_countP_eq_card_fin]
          have hsub : (Finset.univ.filter fun k : Fin (sortedRow i₂).length => k.val ≤ j) ⊆
              Finset.univ.filter fun k : Fin (sortedRow i₂).length =>
                decide ((sortedRow i₂)[k.val] ≤ x) = true := by
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            refine ⟨Finset.mem_univ _, decide_eq_true ?_⟩
            rcases eq_or_lt_of_le hk.2 with hkj | hkj
            · simp [x, hkj]
            · exact List.pairwise_iff_getElem.mp (hpair_sorted i₂) k.val j k.isLt hj_lt hkj
          have hcard_le : (Finset.univ.filter fun k : Fin (sortedRow i₂).length => k.val ≤ j).card =
              j + 1 := by
            have hbij : (Finset.univ.filter fun k : Fin (sortedRow i₂).length => k.val ≤ j).card =
                (Finset.range (j + 1)).card := by
              refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
              · intro a _ b _ h; exact Fin.ext h
              · intro m hm
                have hmlt := Finset.mem_range.mp hm
                exact ⟨⟨m, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ j by omega⟩, rfl⟩
            rw [hbij, Finset.card_range]
          exact hcard_le ▸ Finset.card_le_card hsub
        -- Transfer to `rawRow i₂` via permutation, then compare entrywise with `rawRow i₁`
        have hlt_raw1 : j + 1 ≤ (rawRow i₁).countP (fun y => decide (y < x)) := by
          rw [(hperm_sorted i₂).countP_eq] at hle_count
          have hcount_raw : ∀ (i : ℕ) (P : ℕ → Bool),
              (rawRow i).countP P =
                ((Finset.range (D.rowLen i)).filter (fun c => P (U i c) = true)).card := by
            intro i P
            simp only [rawRow, List.countP_map]
            have hrange_c : ∀ (n : ℕ) (q : ℕ → Bool),
                (List.range n).countP q = ((Finset.range n).filter (fun c => q c = true)).card := by
              intro n q
              induction n with
              | zero => simp
              | succ n ih =>
                rw [List.range_succ, List.countP_append, List.countP_singleton, ih,
                  Finset.range_add_one, Finset.filter_insert]
                cases hqn : q n
                · simp
                · have hnm : n ∉ (Finset.range n).filter (fun c => q c = true) := by simp
                  simp only [↓reduceIte, Finset.card_insert_of_notMem hnm]
            exact hrange_c _ _
          rw [hcount_raw] at hle_count ⊢
          refine hle_count.trans (Finset.card_le_card fun c hc => ?_)
          rw [Finset.mem_filter, Finset.mem_range] at hc ⊢
          have hcell_c : (i₂, c) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr hc.1
          have hcell_c1 : (i₁, c) ∈ D := D.up_left_mem hi.le le_rfl hcell_c
          refine ⟨YoungDiagram.mem_iff_lt_rowLen.mp hcell_c1, ?_⟩
          have hle_c : U i₂ c ≤ x := of_decide_eq_true hc.2
          exact decide_eq_true (lt_of_lt_of_le (hU_col_strict hi hcell_c) hle_c)
        -- Transfer back to `sortedRow i₁`: at least `j + 1` entries `< x` forces `(sortedRow i₁)[j]
        -- < x`
        rw [← (hperm_sorted i₁).countP_eq] at hlt_raw1
        by_contra hge
        push Not at hge
        have hj1_lt : j < (sortedRow i₁).length := by
          rw [hlen_sorted]; exact YoungDiagram.mem_iff_lt_rowLen.mp hcell₁
        rw [list_countP_eq_card_fin] at hlt_raw1
        have hsub : (Finset.univ.filter fun k : Fin (sortedRow i₁).length =>
            decide ((sortedRow i₁)[k.val] < x) = true) ⊆
            Finset.univ.filter fun k : Fin (sortedRow i₁).length => k.val < j := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hlt_k : (sortedRow i₁)[k.val] < x := of_decide_eq_true hk.2
          by_contra hkj
          push Not at hkj
          have hle_jk : (sortedRow i₁)[j] ≤ (sortedRow i₁)[k.val] := by
            rcases eq_or_lt_of_le hkj with hjk | hjk
            · simp [hjk]
            · exact List.pairwise_iff_getElem.mp (hpair_sorted i₁) j k.val hj1_lt k.isLt hjk
          omega
        have hcard_lt : (Finset.univ.filter fun k : Fin (sortedRow i₁).length => k.val < j).card =
          j := by
          have hbij : (Finset.univ.filter fun k : Fin (sortedRow i₁).length => k.val < j).card =
              (Finset.range j).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm
              have hmlt := Finset.mem_range.mp hm
              exact ⟨⟨m, hmlt.trans hj1_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have hbound := Finset.card_le_card hsub
        omega
      zeros' := fun h => dite_eq_right h }
  refine ⟨T, funext fun v => ?_⟩
  rw [SemistandardYoungTableau.content_apply, ← hScont v]
  -- Split cells of `D` by row `i < D.colLen 0`
  have hrow_split : (D.cells.filter fun c => T c.1 c.2 = v).card =
      ∑ i ∈ Finset.range (D.colLen 0), (sortedRow i).count v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (D.colLen 0)) (by
      intro c hc
      rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc
      rw [Finset.mem_coe, Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
      exact D.up_left_mem le_rfl (Nat.zero_le _) hc.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.count_eq_countP, list_countP_eq_card_fin]
    refine Finset.card_bij (fun c hc => ⟨c.2, by
      rw [hlen_sorted, ← YoungDiagram.mem_iff_lt_rowLen]
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      have h2 := (Finset.mem_filter.mp hc).2
      rw [← h2]; exact (YoungDiagram.mem_cells _).mp h1⟩) ?_ ?_ ?_
    · intro c hc
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
      have h2 : c.1 = i := (Finset.mem_filter.mp hc).2
      have hmem : (i, c.2) ∈ D := h2 ▸ (YoungDiagram.mem_cells _).mp h1.1
      have hval : T i c.2 = v := h2 ▸ h1.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (if h : (i, c.2) ∈ D then
        (sortedRow i)[c.2]'(by rw [hlen_sorted]; exact YoungDiagram.mem_iff_lt_rowLen.mp h)
        else 0) = v at hval
      simp only [hmem, ↓reduceDIte] at hval
      simpa [beq_iff_eq] using hval
    · intro c₁ hc₁ c₂ hc₂ heq
      exact Prod.ext ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm)
        (congrArg Fin.val heq)
    · intro k hk
      have hk_lt : k.val < D.rowLen i := (hlen_sorted i) ▸ k.isLt
      have hmem : (i, k.val) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr hk_lt
      have hval : (sortedRow i)[k.val] = v := by
        simpa [beq_iff_eq] using (Finset.mem_filter.mp hk).2
      refine ⟨(i, k.val), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(YoungDiagram.mem_cells _).mpr hmem, ?_⟩, rfl⟩, rfl⟩
      change (if h : (i, k.val) ∈ D then
        (sortedRow i)[k.val]'k.isLt
        else 0) = v
      simp only [hmem, ↓reduceDIte]
      exact hval
  rw [hrow_split]
  -- Replace `sortedRow i` by `rawRow i` via permutation, then swap sums to count column by column
  have hper_row : ∑ i ∈ Finset.range (D.colLen 0), (sortedRow i).count v =
      ∑ i ∈ Finset.range (D.colLen 0), (rawRow i).count v :=
    Finset.sum_congr rfl fun i _ => (hperm_sorted i).count_eq v
  rw [hper_row]
  have hraw_eq : ∀ i ∈ Finset.range (D.colLen 0),
      (rawRow i).count v = (Finset.univ.filter fun j : Fin p => (i, j.val) ∈ D ∧
        U i j.val = v).card := by
    intro i _
    dsimp only [rawRow]
    rw [List.count_eq_countP, List.countP_map]
    have hrc : ∀ (n : ℕ) (q : ℕ → Bool),
        (List.range n).countP q = ((Finset.range n).filter (fun c => q c = true)).card := by
      intro n q
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.countP_append, List.countP_singleton, ih,
          Finset.range_add_one, Finset.filter_insert]
        cases hqn : q n
        · simp
        · have hnm : n ∉ (Finset.range n).filter (fun c => q c = true) := by simp
          simp only [↓reduceIte, Finset.card_insert_of_notMem hnm]
    rw [hrc]
    refine Finset.card_bij (fun c hc => ⟨c,
      (Finset.mem_range.mp (Finset.mem_filter.mp hc).1).trans_le
      (hrow_le_p i)⟩) ?_ ?_ ?_
    · intro c hc
      have h1 := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp h1.1), ?_⟩
      simpa [beq_iff_eq] using h1.2
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro j hj
      have h1 := (Finset.mem_filter.mp hj).2
      refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (YoungDiagram.mem_iff_lt_rowLen.mp h1.1), by simpa [beq_iff_eq] using h1.2⟩, rfl⟩
  rw [Finset.sum_congr rfl hraw_eq]
  -- Swap sums over `i` and `j : Fin p`
  have hswap : ∑ i ∈ Finset.range (D.colLen 0),
      (Finset.univ.filter fun j : Fin p => (i, j.val) ∈ D ∧ U i j.val = v).card =
      ∑ j : Fin p, ((Finset.range (D.colLen 0)).filter fun i => (i, j.val) ∈ D ∧
        U i j.val = v).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hcol_v : ∀ j : Fin p,
      ((Finset.range (D.colLen 0)).filter fun i => (i, j.val) ∈ D ∧ U i j.val = v).card =
      if v ∈ S j then 1 else 0 := fun j => by
    have hlen : ((S j).sort (· ≤ ·)).length = D.colLen j.val := by
      rw [Finset.length_sort, hScard j]
    have hcol_le : D.colLen j.val ≤ D.colLen 0 := D.colLen_anti 0 j.val (Nat.zero_le _)
    have hset : ((Finset.range (D.colLen 0)).filter fun i => (i, j.val) ∈ D ∧ U i j.val = v).card =
        ((S j).sort (· ≤ ·)).count v := by
      rw [List.count_eq_countP, list_countP_eq_card_fin]
      refine Finset.card_bij (fun i hi => ⟨i, by
        rw [hlen, ← YoungDiagram.mem_iff_lt_colLen]
        exact (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have hilt : i < ((S j).sort (· ≤ ·)).length := by
          rw [hlen]; exact YoungDiagram.mem_iff_lt_colLen.mp h1.1
        have hU : U i j.val = ((S j).sort (· ≤ ·))[i] := by
          simp only [U, j.isLt, hilt, ↓reduceDIte]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [beq_iff_eq, hU] using h1.2⟩
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro k hk
        have hlt_col : k.val < D.colLen j.val := hlen ▸ k.isLt
        have hkD : (k.val, j.val) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr hlt_col
        have hU : U k.val j.val = ((S j).sort (· ≤ ·))[k.val] := by
          simp only [U, j.isLt, k.isLt, ↓reduceDIte]
        have hkv : ((S j).sort (· ≤ ·))[k.val] = v := by
          simpa [beq_iff_eq] using (Finset.mem_filter.mp hk).2
        refine ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (hlt_col.trans_le hcol_le), hkD, hU.trans hkv⟩, rfl⟩
    rw [hset]
    have hnd := (S j).sort_nodup (· ≤ ·)
    by_cases hvj : v ∈ S j
    · have hmem : v ∈ (S j).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvj
      rw [ite_eq_left hvj, List.Nodup.count hnd, ite_eq_left hmem]
    · have hmem : v ∉ (S j).sort (· ≤ ·) := fun h => hvj ((Finset.mem_sort (· ≤ ·)).mp h)
      rw [ite_eq_right hvj, List.count_eq_zero.mpr hmem]
  simp_rw [hcol_v]
  rw [← Finset.card_filter]

/-- **Lemma 35 (part 1):** For partitions `α, μ` of `p`, the Kostka number `K_{α, μ}` is nonzero
if and only if `α` dominates `μ`. -/
theorem lemma35_kostkaNumber_ne_zero_iff {p : ℕ} {α μ : p.Partition} :
    TauCeti.kostkaNumber α μ ≠ 0 ↔ α.Dominates μ := by
  constructor
  · exact TauCeti.dominates_of_kostkaNumber_ne_zero
  · intro hdom
    rw [TauCeti.kostkaNumber_ne_zero_iff]
    have hrt := Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp hdom
    have hcs : HasColumnSets α (YoungDiagram.ofPartition μ).rowLen := by
      clear hdom
      induction hrt with
      | refl => exact hasColumnSets_self μ
      | tail _ hmove ih => exact hasColumnSets_of_isBoxMove ih hmove
    exact exists_ssyt_of_hasColumnSets hcs

/-- **Lemma 35 (part 2):** If `μ ∈ I(p, d)` and `K_{α, μ} ≠ 0`, then `α ∈ I(p, d)`. -/
theorem lemma35_card_parts_le {p d : ℕ} {α μ : p.Partition}
    (hμ : μ.parts.card ≤ d) (hK : TauCeti.kostkaNumber α μ ≠ 0) : α.parts.card ≤ d := by
  have hdom : α.Dominates μ := TauCeti.dominates_of_kostkaNumber_ne_zero hK
  have htake := Nat.Partition.dominates_iff.mp hdom d
  have hμ_len : (μ.parts.sort (· ≥ ·)).length ≤ d := by rwa [Multiset.length_sort]
  rw [List.take_of_length_le hμ_len, Nat.Partition.sum_sort_parts] at htake
  by_contra hgt
  push Not at hgt
  have hα_len : d < (α.parts.sort (· ≥ ·)).length := by rwa [Multiset.length_sort]
  have hsplit : ((α.parts.sort (· ≥ ·)).take d).sum + ((α.parts.sort (· ≥ ·)).drop d).sum = p := by
    rw [← List.sum_append, List.take_append_drop, Nat.Partition.sum_sort_parts]
  have hdrop_pos : 0 < ((α.parts.sort (· ≥ ·)).drop d).sum := by
    have hne : (α.parts.sort (· ≥ ·)).drop d ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
    rw [hxs, List.sum_cons]
    have hxmem : x ∈ α.parts.sort (· ≥ ·) := by
      have : x ∈ (α.parts.sort (· ≥ ·)).drop d := by rw [hxs]; simp
      exact List.mem_of_mem_drop this
    have hxpos : 0 < x := α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hxmem)
    omega
  omega

/-- Equivalent form of Lemma 35(2): `K_{α, μ} = 0` for `μ ∈ I(p, d)` and `α ∉ I(p, d)`. -/
theorem lemma35_kostkaNumber_eq_zero_of_not_mem_partLe {p d : ℕ} {α μ : p.Partition}
    (hμ : μ ∈ partLe p d) (hα : α ∉ partLe p d) : TauCeti.kostkaNumber α μ = 0 := by
  by_contra hne
  exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lemma35_card_parts_le (Finset.mem_filter.mp hμ).2 hne⟩)

end Lemma35

/-! ### Part 3: Finite direct sums in `FDRep ℂ G` -/

section FiniteDirectSum

variable {G : Type} [Group G]

/-- Finite direct sum `⨁_{i : ι} F i` as a concrete object of `FDRep ℂ G` carried by
`∀ i : ι, (F i)`. -/
@[expose] noncomputable def piFDRep {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G) : FDRep ℂ G :=
  FDRep.of
    ({ toFun := fun g => LinearMap.pi fun i => (F i).ρ g ∘ₗ LinearMap.proj i
       map_one' := by
         ext f i
         simp
       map_mul' := fun g h => by
         ext f i
         simp } : Representation ℂ G (∀ i : ι, (F i : Type)))

@[simp]
theorem piFDRep_ρ_apply {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G) (g : G)
    (f : ∀ i : ι, (F i : Type)) (i : ι) : (piFDRep F).ρ g f i = (F i).ρ g (f i) :=
  rfl

/-- Character of `piFDRep F` is the sum of the characters of `F i`. -/
theorem character_piFDRep {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G) (g : G) :
    (piFDRep F).character g = ∑ i : ι, (F i).character g := by
  -- Induct via `Fintype.equivFin ι` using `Representation.char_prod`
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let F' : Fin n → FDRep ℂ G := fun k => F (e.symm k)
  have heq_rep : Representation.Equiv (piFDRep F).ρ (piFDRep F').ρ :=
    Representation.Equiv.mk
      { toFun := fun (f : ∀ i : ι, (F i : Type)) (k : Fin n) => f (e.symm k)
        invFun := fun (f : ∀ k : Fin n, (F' k : Type)) (i : ι) =>
          cast (congrArg (fun x => (F x : Type)) (e.symm_apply_apply i)) (f (e i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun (f : ∀ i : ι, (F i : Type)) => funext fun i =>
          eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (e.symm_apply_apply i)))
        right_inv := fun (f : ∀ k : Fin n, (F' k : Type)) => funext fun k =>
          eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (e.apply_symm_apply k))) }
      (fun g => LinearMap.ext fun f => funext fun k => rfl)
  have hchar_eq : (piFDRep F).character g = (piFDRep F').character g :=
    congrFun (Representation.char_iso heq_rep) g
  rw [hchar_eq]
  suffices hfin : ∀ (m : ℕ) (H : Fin m → FDRep ℂ G),
      (piFDRep H).character g = ∑ k : Fin m, (H k).character g by
    rw [hfin n F']
    exact (Fintype.sum_equiv e (fun i => (F i).character g) (fun k => (F' k).character g)
      (fun i => by simp [F'])).symm
  intro m
  induction m with
  | zero =>
    intro H
    have : Subsingleton (piFDRep H) := inferInstanceAs (Subsingleton (∀ k : Fin 0, (H k : Type)))
    rw [← FDRep.character_ρ, Representation.character, Subsingleton.elim ((piFDRep H).ρ g) 0,
      map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    intro H
    let H' : Fin m → FDRep ℂ G := fun k => H k.succ
    have hprod : Representation.Equiv (piFDRep H).ρ
        (Representation.prod (H 0).ρ (piFDRep H').ρ) :=
      Representation.Equiv.mk
        { toFun := fun (f : ∀ k : Fin (m + 1), (H k : Type)) => (f 0, fun k => f k.succ)
          invFun := fun (p : (H 0 : Type) × (∀ k : Fin m, (H' k : Type))) (k : Fin (m + 1)) =>
            Fin.cases p.1 (fun j => p.2 j) k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun (f : ∀ k : Fin (m + 1), (H k : Type)) => funext fun k => by
            cases k using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
        (fun g => LinearMap.ext fun f => rfl)
    have hc := congrFun (Representation.char_iso hprod) g
    rw [← FDRep.character_ρ, hc, Representation.char_prod, FDRep.character_ρ, FDRep.character_ρ,
      ih H', Fin.sum_univ_succ]

/-- Multiplicity direct sum `⨁_{i : ι} m_i • F_i` as a concrete object of `FDRep ℂ G`. -/
@[expose] noncomputable def multFDRep {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G)
    (m : ι → ℕ) : FDRep ℂ G :=
  piFDRep (fun x : Σ i : ι, Fin (m i) => F x.1)

/-- Character of `multFDRep F m` is `∑ i, m i * χ_{F i}`. -/
theorem character_multFDRep {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G) (m : ι → ℕ) (g : G) :
    (multFDRep F m).character g = ∑ i : ι, (m i : ℂ) * (F i).character g := by
  rw [multFDRep, character_piFDRep, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ _y : Fin (m i), (F i).character g = (m i : ℂ) * (F i).character g
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The `x`-th inclusion `F x ⟶ piFDRep F` (equivariant linear map). -/
@[expose] noncomputable def piFDRepIncl {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → FDRep ℂ G)
    (x : ι) : (F x : Type) →ₗ[ℂ] (piFDRep F : Type) :=
  LinearMap.single ℂ (fun i => (F i : Type)) x

/-- The `x`-th projection `piFDRep F ⟶ F x` (equivariant linear map). -/
@[expose] noncomputable def piFDRepProj {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G)
    (x : ι) : (piFDRep F : Type) →ₗ[ℂ] (F x : Type) :=
  LinearMap.proj x

theorem piFDRepIncl_comm {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → FDRep ℂ G)
    (x : ι) (g : G) (v : F x) :
    (piFDRep F).ρ g (piFDRepIncl F x v) = piFDRepIncl F x ((F x).ρ g v) := by
  change (fun i => (F i).ρ g ((Pi.single x v : ∀ i : ι, (F i : Type)) i)) =
    (Pi.single x ((F x).ρ g v) : ∀ i : ι, (F i : Type))
  funext i
  by_cases hi : i = x
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

theorem piFDRepProj_comm {ι : Type} [Fintype ι] (F : ι → FDRep ℂ G)
    (x : ι) (g : G) (v : piFDRep F) :
    (F x).ρ g (piFDRepProj F x v) = piFDRepProj F x ((piFDRep F).ρ g v) :=
  rfl

theorem piFDRepProj_comp_incl {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → FDRep ℂ G)
    (x : ι) (v : F x) : piFDRepProj F x (piFDRepIncl F x v) = v := by
  change (Pi.single x v : ∀ i : ι, (F i : Type)) x = v
  simp

theorem sum_piFDRepIncl_proj {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → FDRep ℂ G)
    (v : piFDRep F) : ∑ x : ι, piFDRepIncl F x (piFDRepProj F x v) = v := by
  change (∑ x : ι, (Pi.single x (v x) : ∀ i : ι, (F i : Type))) = v
  funext i
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro x hx
    simp [Pi.single_eq_of_ne (Ne.symm hx)]

/-- Dimension of `Hom(𝟙_, X)` equals `finrank ℂ (Representation.invariants X.ρ)`. -/
theorem finrank_hom_unit_eq_finrank_invariants (X : FDRep ℂ G) :
    Module.finrank ℂ (𝟙_ (FDRep ℂ G) ⟶ X) = Module.finrank ℂ (Representation.invariants X.ρ) := by
  let e : (𝟙_ (FDRep ℂ G) ⟶ X) ≃ₗ[ℂ] Representation.invariants X.ρ :=
    { toFun := fun φ => ⟨φ.hom.hom.hom (1 : ℂ), fun g => by
        have hc := congrFun (congrArg DFunLike.coe (FDRep.hom_hom_hom_comm φ g)) (1 : ℂ)
        change φ.hom.hom.hom ((𝟙_ (FDRep ℂ G)).ρ g (1 : ℂ)) = X.ρ g (φ.hom.hom.hom (1 : ℂ)) at hc
        rw [FDRep.tensorUnit_ρ] at hc
        exact hc.symm⟩
      invFun := fun v =>
        { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X v.1)
          comm := fun g => FGModuleCat.hom_ext (LinearMap.ext fun (c : ℂ) => by
            change (c • v.1) = X.ρ g (c • v.1)
            rw [map_smul, v.2 g]) }
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      left_inv := fun φ => by
        ext1
        refine FGModuleCat.hom_ext (LinearMap.ext fun (c : ℂ) => ?_)
        change c • φ.hom.hom.hom (1 : ℂ) = φ.hom.hom.hom c
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun v => Subtype.ext (by
        change (1 : ℂ) • v.1 = v.1
        rw [one_smul]) }
  exact e.finrank_eq

end FiniteDirectSum


end Papers.lipics_itcs_2025_64
