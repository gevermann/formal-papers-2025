module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14568.GardenOfEden

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Group Subshift DCC and Subgroup/Quotient Theorems for Expansivity & Mixing

Proves Kitchens' finite-type and descending chain condition (DCC) theorems for closed
shift-invariant subgroups of `ℤ → A` and shift-surjective closed subgroups of `ℕ → A`
(for a finite group `A`), and deduces:

## Main results

- `GCA.isExpansive_iff_restrict_and_quotient` (**Theorem `expansive`**, `main.tex:995-1007`):
  an injective GCA `F` preserving `H^ℤ` (`H ◁ G`) is expansive iff both `F̄_H` and `F̃_H`
  are expansive (proving the Glöckner–Raja reduction unconditionally under standard Lean axioms).
- `GCA.isPositivelyExpansive_iff_restrict_and_quotient`: the exact analogue for positive
  expansivity of arbitrary GCAs (used in Theorem `su_ab`).
- `GCA.isTopologicallyMixing_of_restrict_and_quotient`: topological mixing lifts across
  extensions `1 → H^ℤ → G^ℤ → (G/H)^ℤ → 1` (used in Theorem `espimplicatrans`).
-/

public section

namespace Papers.arxiv_2510_14568

open Set

private theorem quotientMk_eq_one_iff {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {g : G} :
    (QuotientGroup.mk g : G ⧸ H) = 1 ↔ g ∈ H := by
  change (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) ↔ g ∈ H
  rw [QuotientGroup.eq]
  simp

private theorem exists_antitone_nat_min (f : ℕ → ℕ) (hanti : Antitone f) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, f m = f m₀ := by
  classical
  have hex : ∃ v : ℕ, ∃ m : ℕ, f m = v := ⟨f 0, 0, rfl⟩
  let v₀ := Nat.find hex
  obtain ⟨m₀, hm₀⟩ := Nat.find_spec hex
  refine ⟨m₀, fun m hm ↦ ?_⟩
  apply le_antisymm
  · exact hanti hm
  · rw [hm₀]
    exact Nat.find_min' hex ⟨m, rfl⟩

/-! ### Kitchens SFT and DCC for two-sided group subshifts `ℤ → A` -/

section TwoSidedGroupSubshift

variable {A : Type*} [Group A]

private def followerSubgroup (K : Subgroup (ℤ → A)) (r : ℕ) : Subgroup A where
  carrier := { a : A | ∃ x ∈ K, (∀ j : ℕ, j < r → x (-((j + 1 : ℕ) : ℤ)) = 1) ∧ x 0 = a }
  mul_mem' := by
    rintro a b ⟨x, hxK, hx0, rfl⟩ ⟨y, hyK, hy0, rfl⟩
    refine ⟨x * y, K.mul_mem hxK hyK, fun j hj ↦ ?_, rfl⟩
    simp only [Pi.mul_apply, hx0 j hj, hy0 j hj, mul_one]
  one_mem' := ⟨1, K.one_mem, fun _ _ ↦ rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨x, hxK, hx0, rfl⟩
    refine ⟨x⁻¹, K.inv_mem hxK, fun j hj ↦ ?_, rfl⟩
    simp only [Pi.inv_apply, hx0 j hj, inv_one]

private theorem followerSubgroup_antitone (K : Subgroup (ℤ → A)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    followerSubgroup K r₂ ≤ followerSubgroup K r₁ := by
  rintro a ⟨x, hxK, hx, rfl⟩
  exact ⟨x, hxK, fun j hj ↦ hx j (lt_of_lt_of_le hj h), rfl⟩

private theorem exists_followerSubgroup_stable [Finite A] (K : Subgroup (ℤ → A)) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, followerSubgroup K r = followerSubgroup K r₀ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let S : ℕ → Finset A := fun r ↦ Finset.univ.filter (· ∈ followerSubgroup K r)
  have hS_anti : Antitone (fun r ↦ (S r).card) := fun r₁ r₂ hle ↦
    Finset.card_le_card fun a ha ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact followerSubgroup_antitone K hle ha
  obtain ⟨r₀, hr₀⟩ := exists_antitone_nat_min (fun r ↦ (S r).card) hS_anti
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hsub : S r ⊆ S r₀ := fun a ha ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact followerSubgroup_antitone K hr ha
  have heq : S r = S r₀ := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hr₀ r hr).symm)
  ext a
  have hmem := Finset.ext_iff.mp heq a
  simpa [S] using hmem

/-- Kitchens' SFT lemma for closed shift-invariant subgroups of `ℤ → A`. -/
private theorem mem_of_forall_window_twoSided [Finite A] {K : Subgroup (ℤ → A)}
    (hclosed : let : TopologicalSpace A := ⊥; IsClosed (K : Set (ℤ → A)))
    (hshift : ∀ (z : ℤ) (x : ℤ → A), x ∈ K → shiftZ z x ∈ K) :
    ∃ r₀ : ℕ, ∀ x : ℤ → A,
      (∀ i : ℤ, ∃ y ∈ K, ∀ j : Fin (r₀ + 1), y (i + (j : ℤ)) = x (i + (j : ℤ))) → x ∈ K := by
  obtain ⟨r₀, hr₀⟩ := exists_followerSubgroup_stable K
  refine ⟨r₀, fun x hx ↦ ?_⟩
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hprefix : ∀ (x' : ℤ → A),
      (∀ i : ℤ, ∃ y ∈ K, ∀ j : Fin (r₀ + 1), y (i + (j : ℤ)) = x' (i + (j : ℤ))) →
      ∀ m : ℕ, r₀ ≤ m → ∃ y ∈ K, ∀ t : ℕ, t ≤ m → y (t : ℤ) = x' (t : ℤ) := by
    intro x' hx' m hm
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨y, hyK, hy⟩ := hx' 0
      refine ⟨y, hyK, fun t ht ↦ ?_⟩
      simpa using hy ⟨t, Nat.lt_succ_of_le ht⟩
    | succ m hm ih =>
      obtain ⟨y, hyK, hy⟩ := ih
      obtain ⟨z, hzK, hz⟩ := hx' ((m + 1 - r₀ : ℕ) : ℤ)
      let w : ℤ → A := y⁻¹ * z
      have hwK : w ∈ K := K.mul_mem (K.inv_mem hyK) hzK
      have hw_zero : ∀ j : ℕ, j < r₀ → shiftZ ((m + 1 : ℕ) : ℤ) w (-((j + 1 : ℕ) : ℤ)) = 1 := by
        intro j hj
        simp only [shiftZ_apply, w, Pi.mul_apply, Pi.inv_apply]
        have hidx : -((j + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m - j : ℕ) : ℤ) := by omega
        rw [hidx, hy (m - j) (Nat.sub_le m j)]
        let j' : Fin (r₀ + 1) := ⟨r₀ - 1 - j, by omega⟩
        have hidx2 : ((m + 1 - r₀ : ℕ) : ℤ) + (j' : ℤ) = ((m - j : ℕ) : ℤ) := by
          change ((m + 1 - r₀ : ℕ) : ℤ) + ((r₀ - 1 - j : ℕ) : ℤ) = ((m - j : ℕ) : ℤ)
          omega
        have hzj := hz j'
        rw [hidx2] at hzj
        rw [hzj, inv_mul_cancel]
      have hw_mem : w ((m + 1 : ℕ) : ℤ) ∈ followerSubgroup K r₀ := by
        refine ⟨shiftZ ((m + 1 : ℕ) : ℤ) w, hshift _ _ hwK, hw_zero, ?_⟩
        simp [shiftZ_apply]
      rw [← hr₀ (m + 1) (by omega)] at hw_mem
      obtain ⟨u', hu'K, hu'0, hu'end⟩ := hw_mem
      let u : ℤ → A := shiftZ (-((m + 1 : ℕ) : ℤ)) u'
      have huK : u ∈ K := hshift _ _ hu'K
      refine ⟨y * u, K.mul_mem hyK huK, fun t ht ↦ ?_⟩
      by_cases hlt : t ≤ m
      · simp only [Pi.mul_apply, hy t hlt, u, shiftZ_apply]
        have hidx : (t : ℤ) + -((m + 1 : ℕ) : ℤ) = -(((m - t) + 1 : ℕ) : ℤ) := by omega
        rw [hidx, hu'0 (m - t) (by omega), mul_one]
      · have hteq : t = m + 1 := by omega
        subst hteq
        simp only [Pi.mul_apply, u, shiftZ_apply]
        have h0 : ((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) = 0 := by omega
        rw [h0, hu'end]
        simp only [w, Pi.mul_apply, Pi.inv_apply]
        let jlast : Fin (r₀ + 1) := ⟨r₀, Nat.lt_succ_self r₀⟩
        have hidx2 : ((m + 1 - r₀ : ℕ) : ℤ) + (jlast : ℤ) = ((m + 1 : ℕ) : ℤ) := by
          change ((m + 1 - r₀ : ℕ) : ℤ) + (r₀ : ℤ) = ((m + 1 : ℕ) : ℤ)
          omega
        have hzlast := hz jlast
        rw [hidx2] at hzlast
        rw [hzlast, mul_inv_cancel_left]
  change x ∈ (K : Set (ℤ → A))
  rw [← hclosed.closure_eq, mem_closure_iff]
  intro U hUo hxU
  rw [isOpen_pi_iff] at hUo
  obtain ⟨I, s, hs, hsub⟩ := hUo x hxU
  let L : ℕ := max (I.sup Int.natAbs) r₀
  have hx_shift : ∀ i : ℤ, ∃ y ∈ K,
      ∀ j : Fin (r₀ + 1), y (i + (j : ℤ)) = shiftZ (-(L : ℤ)) x (i + (j : ℤ)) := by
    intro i
    obtain ⟨y, hyK, hy⟩ := hx (i - (L : ℤ))
    refine ⟨shiftZ (-(L : ℤ)) y, hshift _ _ hyK, fun j ↦ ?_⟩
    simp only [shiftZ_apply]
    have heq : i + (j : ℤ) + -(L : ℤ) = (i - (L : ℤ)) + (j : ℤ) := by omega
    rw [heq, hy j]
  obtain ⟨y, hyK, hy⟩ := hprefix (shiftZ (-(L : ℤ)) x) hx_shift (2 * L) (by omega)
  refine ⟨shiftZ (L : ℤ) y, hsub fun i hi ↦ ?_, hshift _ _ hyK⟩
  have hiabs : i.natAbs ≤ L := le_trans (Finset.le_sup (f := Int.natAbs) hi) (le_max_left _ _)
  have hi1 : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
  have hbd : -(L : ℤ) ≤ i ∧ i ≤ (L : ℤ) := abs_le.mp (by omega)
  have ht_le : (i + (L : ℤ)).toNat ≤ 2 * L := by omega
  have hval := hy (i + (L : ℤ)).toNat ht_le
  have hidx : ((i + (L : ℤ)).toNat : ℤ) = i + (L : ℤ) := by omega
  rw [hidx] at hval
  simp only [shiftZ_apply] at hval ⊢
  have hback : i + (L : ℤ) + -(L : ℤ) = i := by omega
  rw [hback] at hval
  rw [hval]
  exact (hs i hi).2

/-- Kitchens' Descending Chain Condition (DCC) for closed shift-invariant subgroups of `ℤ → A`. -/
theorem dcc_twoSided [Finite A] (K : ℕ → Subgroup (ℤ → A)) (hanti : Antitone K)
    (hclosed : ∀ m, let : TopologicalSpace A := ⊥; IsClosed (K m : Set (ℤ → A)))
    (hshift : ∀ m (z : ℤ) (x : ℤ → A), x ∈ K m → shiftZ z x ∈ K m) :
    ∃ m₀ : ℕ, K m₀ = ⨅ m, K m := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : CompactSpace (ℤ → A) := Pi.compactSpace
  let Kinf : Subgroup (ℤ → A) := ⨅ m, K m
  have hclosed_inf : IsClosed (Kinf : Set (ℤ → A)) := by
    have hset : (Kinf : Set (ℤ → A)) = ⋂ m, (K m : Set (ℤ → A)) := by
      ext x; simp [Kinf]
    rw [hset]
    exact isClosed_iInter hclosed
  have hshift_inf : ∀ (z : ℤ) (x : ℤ → A), x ∈ Kinf → shiftZ z x ∈ Kinf := fun z x hx ↦
    Subgroup.mem_iInf.mpr fun m ↦ hshift m z x (Subgroup.mem_iInf.mp hx m)
  obtain ⟨r₀, hr₀⟩ := mem_of_forall_window_twoSided hclosed_inf hshift_inf
  let W : ℕ → Finset (Fin (r₀ + 1) → A) := fun m ↦
    Finset.univ.filter fun p ↦ ∃ y ∈ K m, ∀ j : Fin (r₀ + 1), y (j : ℤ) = p j
  have hW_anti : Antitone W := fun m₁ m₂ hle p hp ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨y, hy, hp⟩ := hp
    exact ⟨y, hanti hle hy, hp⟩
  obtain ⟨m₀, hm₀⟩ := exists_antitone_nat_min (fun m ↦ (W m).card)
    (fun m₁ m₂ hle ↦ Finset.card_le_card (hW_anti hle))
  have hW_eq : ∀ m ≥ m₀, W m = W m₀ := fun m hm ↦
    Finset.eq_of_subset_of_card_le (hW_anti hm) (le_of_eq (hm₀ m hm).symm)
  refine ⟨m₀, le_antisymm ?_ (iInf_le K m₀)⟩
  intro x hx
  apply hr₀
  intro i
  let p : Fin (r₀ + 1) → A := fun j ↦ x (i + (j : ℤ))
  have hp_mem : p ∈ W m₀ := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨shiftZ i x, hshift m₀ i x hx, fun j ↦ by simp [p, shiftZ_apply, add_comm]⟩
  let C : ℕ → Set (ℤ → A) := fun m ↦
    (K (m₀ + m) : Set (ℤ → A)) ∩ { y : ℤ → A | ∀ j : Fin (r₀ + 1), y (j : ℤ) = p j }
  have hC_closed : ∀ m, IsClosed (C m) := fun m ↦ by
    refine (hclosed (m₀ + m)).inter ?_
    have hset : { y : ℤ → A | ∀ j : Fin (r₀ + 1), y (j : ℤ) = p j } =
        ⋂ j : Fin (r₀ + 1), (fun y : ℤ → A ↦ y (j : ℤ)) ⁻¹' {p j} := by
      ext y; simp
    rw [hset]
    exact isClosed_iInter fun j ↦ (isClosed_discrete {p j}).preimage (continuous_apply (j : ℤ))
  have hC_ne : ∀ m, (C m).Nonempty := fun m ↦ by
    have hpm : p ∈ W (m₀ + m) := by rwa [hW_eq (m₀ + m) (Nat.le_add_right m₀ m)]
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hpm
    obtain ⟨y, hyK, hyp⟩ := hpm
    exact ⟨y, hyK, hyp⟩
  have hC_anti : Antitone C := fun m₁ m₂ hle y ⟨hyK, hyp⟩ ↦
    ⟨hanti (Nat.add_le_add_left hle m₀) hyK, hyp⟩
  have hinter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C (fun m ↦ hC_anti (Nat.le_succ m)) hC_ne (hC_closed 0).isCompact hC_closed
  obtain ⟨y, hy⟩ := hinter
  have hy_inf : y ∈ Kinf := by
    rw [Subgroup.mem_iInf]
    intro m
    by_cases hm : m ≤ m₀
    · exact hanti hm (Set.mem_iInter.mp hy 0).1
    · have hm' : m₀ + (m - m₀) = m := by omega
      have hmem := (Set.mem_iInter.mp hy (m - m₀)).1
      rwa [hm'] at hmem
  have hyp : ∀ j : Fin (r₀ + 1), y (j : ℤ) = p j := (Set.mem_iInter.mp hy 0).2
  refine ⟨shiftZ (-i) y, hshift_inf (-i) y hy_inf, fun j ↦ ?_⟩
  simp only [shiftZ_apply]
  have harg : i + (j : ℤ) + -i = (j : ℤ) := by omega
  rw [harg, hyp j]

end TwoSidedGroupSubshift

/-! ### Kitchens SFT and DCC for one-sided surjective group subshifts `ℕ → A` -/

section OneSidedGroupSubshift

/-- The one-sided shift `x ↦ (n ↦ x (n + 1))` on `ℕ → A`. -/
@[expose]
def shiftNat {A : Type*} (x : ℕ → A) : ℕ → A := fun n ↦ x (n + 1)

private theorem iterate_shiftNat_apply {A : Type*} (n : ℕ) (x : ℕ → A) (j : ℕ) :
    shiftNat^[n] x j = x (j + n) := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftNat, ih]
    congr 1; omega

variable {A : Type*} [Group A]

private def followerNat (K : Subgroup (ℕ → A)) (r : ℕ) : Subgroup A where
  carrier := { a : A | ∃ x ∈ K, (∀ j : ℕ, j < r → x j = 1) ∧ x r = a }
  mul_mem' := by
    rintro a b ⟨x, hxK, hx0, rfl⟩ ⟨y, hyK, hy0, rfl⟩
    refine ⟨x * y, K.mul_mem hxK hyK, fun j hj ↦ ?_, rfl⟩
    simp only [Pi.mul_apply, hx0 j hj, hy0 j hj, mul_one]
  one_mem' := ⟨1, K.one_mem, fun _ _ ↦ rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨x, hxK, hx0, rfl⟩
    refine ⟨x⁻¹, K.inv_mem hxK, fun j hj ↦ ?_, rfl⟩
    simp only [Pi.inv_apply, hx0 j hj, inv_one]

private theorem followerNat_antitone {K : Subgroup (ℕ → A)}
    (hsh : ∀ x ∈ K, shiftNat x ∈ K) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    followerNat K r₂ ≤ followerNat K r₁ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    rintro a ⟨x, hxK, hx0, rfl⟩
    refine ⟨shiftNat x, hsh x hxK, fun j hj ↦ ?_, rfl⟩
    exact hx0 (j + 1) (Nat.succ_lt_succ hj)

private theorem exists_followerNat_stable [Finite A] {K : Subgroup (ℕ → A)}
    (hsh : ∀ x ∈ K, shiftNat x ∈ K) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, followerNat K r = followerNat K r₀ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let S : ℕ → Finset A := fun r ↦ Finset.univ.filter (· ∈ followerNat K r)
  have hS_anti : Antitone (fun r ↦ (S r).card) := fun r₁ r₂ hle ↦
    Finset.card_le_card fun a ha ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact followerNat_antitone hsh hle ha
  obtain ⟨r₀, hr₀⟩ := exists_antitone_nat_min (fun r ↦ (S r).card) hS_anti
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hsub : S r ⊆ S r₀ := fun a ha ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact followerNat_antitone hsh hr ha
  have heq : S r = S r₀ := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hr₀ r hr).symm)
  ext a
  have hmem := Finset.ext_iff.mp heq a
  simpa [S] using hmem

private theorem mem_of_forall_window_oneSided [Finite A] {K : Subgroup (ℕ → A)}
    (hclosed : let : TopologicalSpace A := ⊥; IsClosed (K : Set (ℕ → A)))
    (hsh : ∀ x ∈ K, shiftNat x ∈ K)
    (hsurj : ∀ y ∈ K, ∃ x ∈ K, shiftNat x = y) :
    ∃ r₀ : ℕ, ∀ x : ℕ → A,
      (∀ i : ℕ, ∃ y ∈ K, ∀ j : Fin (r₀ + 1), y j = x (i + j)) → x ∈ K := by
  obtain ⟨r₀, hr₀⟩ := exists_followerNat_stable hsh
  have hpull : ∀ (n : ℕ) (y : ℕ → A), y ∈ K → ∃ z ∈ K, ∀ j : ℕ, z (j + n) = y j := by
    intro n
    induction n with
    | zero => intro y hy; exact ⟨y, hy, fun _ ↦ rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨y', hy'K, hy'eq⟩ := hsurj y hy
      obtain ⟨z, hzK, hzeq⟩ := ih y' hy'K
      refine ⟨z, hzK, fun j ↦ ?_⟩
      have := hzeq (j + 1)
      have harg : j + 1 + n = j + (n + 1) := by omega
      rw [harg] at this
      rw [this, ← hy'eq]; rfl
  refine ⟨r₀, fun x hx ↦ ?_⟩
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hprefix : ∀ m : ℕ, r₀ ≤ m → ∃ y ∈ K, ∀ t : ℕ, t ≤ m → y t = x t := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨y, hyK, hy⟩ := hx 0
      refine ⟨y, hyK, fun t ht ↦ ?_⟩
      simpa using hy ⟨t, Nat.lt_succ_of_le ht⟩
    | succ m hm ih =>
      obtain ⟨y, hyK, hy⟩ := ih
      obtain ⟨z₀, hz₀K, hz₀⟩ := hx (m + 1 - r₀)
      obtain ⟨z, hzK, hzeq⟩ := hpull (m + 1 - r₀) z₀ hz₀K
      let w : ℕ → A := y⁻¹ * z
      have hwK : w ∈ K := K.mul_mem (K.inv_mem hyK) hzK
      have hsh_iter : ∀ n : ℕ, ∀ v ∈ K, shiftNat^[n] v ∈ K := by
        intro n
        induction n with
        | zero => intro v hv; exact hv
        | succ n ihn =>
          intro v hv
          rw [Function.iterate_succ_apply']
          exact hsh _ (ihn v hv)
      have hw_mem : w (m + 1) ∈ followerNat K r₀ := by
        refine ⟨shiftNat^[m + 1 - r₀] w, hsh_iter _ _ hwK, fun j hj ↦ ?_, ?_⟩
        · rw [iterate_shiftNat_apply]
          simp only [w, Pi.mul_apply, Pi.inv_apply]
          have hle_m : j + (m + 1 - r₀) ≤ m := by omega
          rw [hy _ hle_m, hzeq j]
          have hzj := hz₀ ⟨j, by omega⟩
          have harg : m + 1 - r₀ + j = j + (m + 1 - r₀) := by omega
          rw [hzj, harg, inv_mul_cancel]
        · rw [iterate_shiftNat_apply]
          congr 1; omega
      rw [← hr₀ (m + 1) (by omega)] at hw_mem
      obtain ⟨u, huK, hu0, huend⟩ := hw_mem
      refine ⟨y * u, K.mul_mem hyK huK, fun t ht ↦ ?_⟩
      by_cases hlt : t ≤ m
      · simp only [Pi.mul_apply, hy t hlt, hu0 t (by omega), mul_one]
      · have hteq : t = m + 1 := by omega
        subst hteq
        simp only [Pi.mul_apply, huend, w, Pi.inv_apply]
        have harg : r₀ + (m + 1 - r₀) = m + 1 := by omega
        have hzlast : z (m + 1) = x (m + 1) := by
          rw [← harg, hzeq r₀]
          have h1 := hz₀ ⟨r₀, Nat.lt_succ_self r₀⟩
          simpa [Nat.add_comm] using h1
        rw [hzlast, mul_inv_cancel_left]
  change x ∈ (K : Set (ℕ → A))
  rw [← hclosed.closure_eq, mem_closure_iff]
  intro U hUo hxU
  rw [isOpen_pi_iff] at hUo
  obtain ⟨I, s, hs, hsub⟩ := hUo x hxU
  let M : ℕ := max (I.sup _root_.id) r₀
  obtain ⟨y, hyK, hy⟩ := hprefix M (le_max_right _ _)
  refine ⟨y, hsub fun i hi ↦ ?_, hyK⟩
  have hle : i ≤ M := le_trans (Finset.le_sup (f := _root_.id) hi) (le_max_left _ _)
  rw [hy i hle]
  exact (hs i hi).2

/-- Kitchens' DCC for antitone closed `shiftNat`-invariant subgroups of `ℕ → A` whose
intersection is `shiftNat`-surjective. -/
theorem dcc_oneSided [Finite A] (K : ℕ → Subgroup (ℕ → A)) (hanti : Antitone K)
    (hclosed : ∀ m, let : TopologicalSpace A := ⊥; IsClosed (K m : Set (ℕ → A)))
    (hsh : ∀ m (x : ℕ → A), x ∈ K m → shiftNat x ∈ K m)
    (hsurj_inf : ∀ y ∈ (⨅ m, K m), ∃ x ∈ (⨅ m, K m), shiftNat x = y) :
    ∃ m₀ : ℕ, K m₀ = ⨅ m, K m := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : CompactSpace (ℕ → A) := Pi.compactSpace
  let Kinf : Subgroup (ℕ → A) := ⨅ m, K m
  have hclosed_inf : IsClosed (Kinf : Set (ℕ → A)) := by
    have hset : (Kinf : Set (ℕ → A)) = ⋂ m, (K m : Set (ℕ → A)) := by
      ext x; simp [Kinf]
    rw [hset]
    exact isClosed_iInter hclosed
  have hsh_inf : ∀ x ∈ Kinf, shiftNat x ∈ Kinf := fun x hx ↦
    Subgroup.mem_iInf.mpr fun m ↦ hsh m x (Subgroup.mem_iInf.mp hx m)
  obtain ⟨r₀, hr₀⟩ := mem_of_forall_window_oneSided hclosed_inf hsh_inf hsurj_inf
  let W : ℕ → Finset (Fin (r₀ + 1) → A) := fun m ↦
    Finset.univ.filter fun p ↦ ∃ y ∈ K m, ∀ j : Fin (r₀ + 1), y j = p j
  have hW_anti : Antitone W := fun m₁ m₂ hle p hp ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨y, hy, hp⟩ := hp
    exact ⟨y, hanti hle hy, hp⟩
  obtain ⟨m₀, hm₀⟩ := exists_antitone_nat_min (fun m ↦ (W m).card)
    (fun m₁ m₂ hle ↦ Finset.card_le_card (hW_anti hle))
  have hW_eq : ∀ m ≥ m₀, W m = W m₀ := fun m hm ↦
    Finset.eq_of_subset_of_card_le (hW_anti hm) (le_of_eq (hm₀ m hm).symm)
  have hsh_iter : ∀ (m n : ℕ) (x : ℕ → A), x ∈ K m → shiftNat^[n] x ∈ K m := by
    intro m n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hsh m _ (ih x hx)
  refine ⟨m₀, le_antisymm ?_ (iInf_le K m₀)⟩
  intro x hx
  apply hr₀
  intro i
  let p : Fin (r₀ + 1) → A := fun j ↦ x (i + j)
  have hp_mem : p ∈ W m₀ := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨shiftNat^[i] x, hsh_iter m₀ i x hx, fun j ↦ by
      rw [iterate_shiftNat_apply, Nat.add_comm]⟩
  let C : ℕ → Set (ℕ → A) := fun m ↦
    (K (m₀ + m) : Set (ℕ → A)) ∩ { y : ℕ → A | ∀ j : Fin (r₀ + 1), y j = p j }
  have hC_closed : ∀ m, IsClosed (C m) := fun m ↦ by
    refine (hclosed (m₀ + m)).inter ?_
    have hset : { y : ℕ → A | ∀ j : Fin (r₀ + 1), y j = p j } =
        ⋂ j : Fin (r₀ + 1), (fun y : ℕ → A ↦ y j) ⁻¹' {p j} := by
      ext y; simp
    rw [hset]
    exact isClosed_iInter fun j ↦ (isClosed_discrete {p j}).preimage (continuous_apply (j : ℕ))
  have hC_ne : ∀ m, (C m).Nonempty := fun m ↦ by
    have hpm : p ∈ W (m₀ + m) := by rwa [hW_eq (m₀ + m) (Nat.le_add_right m₀ m)]
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hpm
    obtain ⟨y, hyK, hyp⟩ := hpm
    exact ⟨y, hyK, hyp⟩
  have hC_anti : Antitone C := fun m₁ m₂ hle y ⟨hyK, hyp⟩ ↦
    ⟨hanti (Nat.add_le_add_left hle m₀) hyK, hyp⟩
  have hinter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C (fun m ↦ hC_anti (Nat.le_succ m)) hC_ne (hC_closed 0).isCompact hC_closed
  obtain ⟨y, hy⟩ := hinter
  refine ⟨y, Subgroup.mem_iInf.mpr fun m ↦ ?_, (Set.mem_iInter.mp hy 0).2⟩
  by_cases hm : m ≤ m₀
  · exact hanti hm (Set.mem_iInter.mp hy 0).1
  · have hm' : m₀ + (m - m₀) = m := by omega
    have hmem := (Set.mem_iInter.mp hy (m - m₀)).1
    rwa [hm'] at hmem

end OneSidedGroupSubshift

/-! ### Theorem `expansive` (`main.tex:995`), Positive Expansivity Quotient, and Mixing Lift -/

namespace GCA

variable {G : Type*} [Group G]

/-- **Theorem `expansive`** (`main.tex:995-1007`, citing Glöckner–Raja 2017):
for a finite group `G`, a normal subgroup `H ◁ G`, and an injective GCA `F` on `G` with
`F(H^ℤ) ⊆ H^ℤ`, `F` is expansive if and only if both `F̄_H` and `F̃_H` are expansive. -/
theorem isExpansive_iff_restrict_and_quotient [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (H : Subgroup G) [H.Normal] (hinv : F.PreservesSubgroup H) :
    F.IsExpansive ↔
      (F.restrict H hinv).IsExpansive ∧ (F.quotient H hinv).IsExpansive := by
  have : Finite (G ⧸ H) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  have hpair := (F.injective_iff_restrict_and_quotient H hinv).mp hinj
  have hres_inj := hpair.1
  have hq_inj := hpair.2
  rw [F.isExpansive_iff_exists_window_zpow hinj,
    (F.restrict H hinv).isExpansive_iff_exists_window_zpow hres_inj,
    (F.quotient H hinv).isExpansive_iff_exists_window_zpow hq_inj]
  constructor
  · rintro ⟨M, hM⟩
    have hres_exp : ∃ M₁ : ℕ, ∀ c : ℤ → H,
        (∀ n j : ℤ, |j| ≤ M₁ → (F.restrict H hinv).zpow hres_inj n c j = 1) → c = 1 := by
      refine ⟨M, fun c hc ↦ ?_⟩
      have hG : (fun j ↦ (c j : G)) = 1 := hM (fun j ↦ (c j : G)) fun n j hj ↦ by
        rw [← restrict_zpow_coe F hinj H hinv n c j, hc n j hj]
        rfl
      ext j
      exact congrFun hG j
    refine ⟨hres_exp, ?_⟩
    let A := Fin (2 * M + 1) → G
    let τ : (ℤ → G) →* (ℤ → A) :=
      { toFun := fun c n k ↦ F.zpow hinj n c ((k : ℤ) - (M : ℤ))
        map_one' := by
          ext n k
          change F.zpow hinj n 1 ((k : ℤ) - (M : ℤ)) = 1
          rw [map_one]; rfl
        map_mul' := fun c₁ c₂ ↦ by
          ext n k
          change F.zpow hinj n (c₁ * c₂) ((k : ℤ) - (M : ℤ)) =
            F.zpow hinj n c₁ ((k : ℤ) - (M : ℤ)) * F.zpow hinj n c₂ ((k : ℤ) - (M : ℤ))
          rw [map_mul]; rfl }
    have hτ_inj : Function.Injective τ := by
      intro c₁ c₂ h
      have hdiff : c₂⁻¹ * c₁ = 1 := hM (c₂⁻¹ * c₁) fun n j hj ↦ by
        have hbd := abs_le.mp hj
        let k : Fin (2 * M + 1) := ⟨(j + M).toNat, by omega⟩
        have hk : (k : ℤ) - (M : ℤ) = j := by
          change ((j + M).toNat : ℤ) - (M : ℤ) = j
          omega
        have hnk := congrFun (congrFun h n) k
        change F.zpow hinj n c₁ ((k : ℤ) - (M : ℤ)) = F.zpow hinj n c₂ ((k : ℤ) - (M : ℤ)) at hnk
        rw [hk] at hnk
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hnk, inv_mul_cancel]
      exact (inv_mul_eq_one.mp hdiff).symm
    have hτ_cont :
        let : TopologicalSpace G := ⊥
        let : TopologicalSpace A := ⊥
        Continuous τ := by
      let tG : TopologicalSpace G := ⊥
      have hdG : @DiscreteTopology G tG := ⟨rfl⟩
      have hdA : @DiscreteTopology A (@Pi.topologicalSpace _ (fun _ ↦ G) (fun _ ↦ tG)) :=
        Pi.discreteTopology
      have htop_eq :
          (@Pi.topologicalSpace _ (fun _ ↦ G) (fun _ ↦ tG)) = (⊥ : TopologicalSpace A) :=
        @DiscreteTopology.eq_bot A _ hdA
      let : TopologicalSpace G := ⊥
      let : TopologicalSpace A := ⊥
      refine continuous_pi fun n ↦ ?_
      have hcoord :
          @Continuous (ℤ → G) A (@Pi.topologicalSpace _ _ (fun _ ↦ tG))
            (@Pi.topologicalSpace _ _ (fun _ ↦ tG)) (fun c ↦ τ c n) := by
        let : TopologicalSpace G := ⊥
        refine continuous_pi fun k ↦ ?_
        exact (continuous_apply ((k : ℤ) - (M : ℤ))).comp (F.zpow hinj n).continuous_toFun
      rwa [htop_eq] at hcoord
    have hτ_shift : ∀ (z : ℤ) (c : ℤ → G), shiftZ z (τ c) = τ (F.zpow hinj z c) := by
      intro z c
      ext n k
      simp only [shiftZ_apply]
      change F.zpow hinj (n + z) c ((k : ℤ) - (M : ℤ)) =
        F.zpow hinj n (F.zpow hinj z c) ((k : ℤ) - (M : ℤ))
      rw [F.zpow_add hinj n z c]
    let Z : ℕ → Subgroup (ℤ → G) := fun m ↦
      { carrier := { c : ℤ → G | ∀ n j : ℤ, |j| ≤ m → F.zpow hinj n c j ∈ H }
        one_mem' := fun n j _ ↦ by rw [map_one]; exact H.one_mem
        mul_mem' := fun ha hb n j hj ↦ by
          rw [map_mul]; exact H.mul_mem (ha n j hj) (hb n j hj)
        inv_mem' := fun ha n j hj ↦ by
          rw [map_inv]; exact H.inv_mem (ha n j hj) }
    have hZ_closed : ∀ m, let : TopologicalSpace G := ⊥; IsClosed (Z m : Set (ℤ → G)) := by
      intro m
      let : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      have hset : (Z m : Set (ℤ → G)) =
          ⋂ n : ℤ, ⋂ j : { j : ℤ // |j| ≤ m },
            (fun c : ℤ → G ↦ F.zpow hinj n c j.1) ⁻¹' (H : Set G) := by
        ext c; simp [Z]
      rw [hset]
      refine isClosed_iInter fun n ↦ isClosed_iInter fun j ↦ ?_
      exact (isClosed_discrete (H : Set G)).preimage
        ((continuous_apply j.1).comp (F.zpow hinj n).continuous_toFun)
    let K : ℕ → Subgroup (ℤ → A) := fun m ↦ (Z m).map τ
    have hK_anti : Antitone K := fun m₁ m₂ hle ↦ by
      apply Subgroup.map_mono
      intro c hc n j hj
      exact hc n j (le_trans hj (by exact_mod_cast hle))
    have hK_closed : ∀ m, let : TopologicalSpace A := ⊥; IsClosed (K m : Set (ℤ → A)) := by
      intro m
      let : TopologicalSpace G := ⊥
      let : TopologicalSpace A := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      have : DiscreteTopology A := ⟨rfl⟩
      have : CompactSpace (ℤ → G) := Pi.compactSpace
      have : T2Space (ℤ → A) := Pi.t2Space
      have hcomp : IsCompact (Z m : Set (ℤ → G)) := (hZ_closed m).isCompact
      simpa [K, Subgroup.coe_map] using (hcomp.image hτ_cont).isClosed
    have hK_shift : ∀ m (z : ℤ) (y : ℤ → A), y ∈ K m → shiftZ z y ∈ K m := by
      rintro m z _ ⟨c, hc, rfl⟩
      rw [hτ_shift]
      refine ⟨F.zpow hinj z c, fun n j hj ↦ ?_, rfl⟩
      rw [← F.zpow_add hinj n z c]
      exact hc (n + z) j hj
    obtain ⟨m₀, hm₀⟩ := dcc_twoSided K hK_anti hK_closed hK_shift
    refine ⟨m₀, fun q hq ↦ ?_⟩
    let c : ℤ → G := fun j ↦ Quotient.out (q j)
    have hq_eq : q = fun j ↦ QuotientGroup.mk (c j) := by
      ext j; exact (QuotientGroup.out_eq' (q j)).symm
    have hc_mem : c ∈ Z m₀ := fun n j hj ↦ by
      have h1 := hq n j hj
      rw [hq_eq, quotient_zpow_mk F hinj H hinv n c j] at h1
      exact quotientMk_eq_one_iff.mp h1
    have hτc_inf : τ c ∈ ⨅ m, K m := by
      rw [← hm₀]
      exact Subgroup.mem_map_of_mem τ hc_mem
    have hc_all : ∀ j : ℤ, c j ∈ H := fun j ↦ by
      have hmem := Subgroup.mem_iInf.mp hτc_inf j.natAbs
      rcases hmem with ⟨c', hc', heq⟩
      have hcc' : c' = c := hτ_inj heq
      subst hcc'
      have h0 := hc' 0 j (by rw [Int.natCast_natAbs])
      simpa using h0
    rw [hq_eq]
    ext j
    exact quotientMk_eq_one_iff.mpr (hc_all j)
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    refine ⟨max M₁ M₂, fun c hc ↦ ?_⟩
    have hq1 : (fun j ↦ (QuotientGroup.mk (c j) : G ⧸ H)) = 1 :=
      hM₂ (fun j ↦ QuotientGroup.mk (c j)) fun n j hj ↦ by
        rw [quotient_zpow_mk F hinj H hinv n c j]
        have hj' : |j| ≤ max M₁ M₂ := le_trans hj (by exact_mod_cast le_max_right M₁ M₂)
        rw [hc n j hj']
        rfl
    have hcH : ∀ j : ℤ, c j ∈ H := fun j ↦
      quotientMk_eq_one_iff.mp (congrFun hq1 j)
    let cH : ℤ → H := fun j ↦ ⟨c j, hcH j⟩
    have hcH1 : cH = 1 := hM₁ cH fun n j hj ↦ by
      ext
      rw [restrict_zpow_coe F hinj H hinv n cH j]
      have hj' : |j| ≤ max M₁ M₂ := le_trans hj (by exact_mod_cast le_max_left M₁ M₂)
      exact hc n j hj'
    ext j
    exact congrArg Subtype.val (congrFun hcH1 j)

/-- Positive expansivity analogue of Theorem `expansive`:
for a finite group `G`, `H ◁ G`, and any GCA `F` on `G` with `F(H^ℤ) ⊆ H^ℤ`,
`F` is positively expansive iff both `F̄_H` and `F̃_H` are positively expansive. -/
theorem isPositivelyExpansive_iff_restrict_and_quotient [Finite G] (F : GCA G)
    (H : Subgroup G) [H.Normal] (hinv : F.PreservesSubgroup H) :
    F.IsPositivelyExpansive ↔
      (F.restrict H hinv).IsPositivelyExpansive ∧ (F.quotient H hinv).IsPositivelyExpansive := by
  have : Finite (G ⧸ H) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  rw [F.isPositivelyExpansive_iff_exists_window,
    (F.restrict H hinv).isPositivelyExpansive_iff_exists_window,
    (F.quotient H hinv).isPositivelyExpansive_iff_exists_window]
  constructor
  · rintro ⟨M, hM⟩
    have hres_pe : ∃ M₁ : ℕ, ∀ c : ℤ → H,
        (∀ n : ℕ, ∀ j : ℤ, |j| ≤ M₁ → (F.restrict H hinv)^[n] c j = 1) → c = 1 := by
      refine ⟨M, fun c hc ↦ ?_⟩
      have hG : (fun j ↦ (c j : G)) = 1 := hM (fun j ↦ (c j : G)) fun n j hj ↦ by
        rw [← restrict_iterate_coe F H hinv n c j, hc n j hj]
        rfl
      ext j
      exact congrFun hG j
    have hres_surj : Function.Surjective (F.restrict H hinv) :=
      (F.restrict H hinv).surjective_of_isPositivelyExpansive
        (((F.restrict H hinv).isPositivelyExpansive_iff_exists_window).mpr hres_pe)
    refine ⟨hres_pe, ?_⟩
    let A := Fin (2 * M + 1) → G
    let τ : (ℤ → G) →* (ℕ → A) :=
      { toFun := fun c n k ↦ F^[n] c ((k : ℤ) - (M : ℤ))
        map_one' := by
          ext n k
          change F^[n] 1 ((k : ℤ) - (M : ℤ)) = 1
          rw [← F.pow_apply, map_one]; rfl
        map_mul' := fun c₁ c₂ ↦ by
          ext n k
          change F^[n] (c₁ * c₂) ((k : ℤ) - (M : ℤ)) =
            F^[n] c₁ ((k : ℤ) - (M : ℤ)) * F^[n] c₂ ((k : ℤ) - (M : ℤ))
          rw [← F.pow_apply, map_mul, F.pow_apply, F.pow_apply]; rfl }
    have hτ_inj : Function.Injective τ := by
      intro c₁ c₂ h
      have hdiff : c₂⁻¹ * c₁ = 1 := hM (c₂⁻¹ * c₁) fun n j hj ↦ by
        have hbd := abs_le.mp hj
        let k : Fin (2 * M + 1) := ⟨(j + M).toNat, by omega⟩
        have hk : (k : ℤ) - (M : ℤ) = j := by
          change ((j + M).toNat : ℤ) - (M : ℤ) = j
          omega
        have hnk := congrFun (congrFun h n) k
        change F^[n] c₁ ((k : ℤ) - (M : ℤ)) = F^[n] c₂ ((k : ℤ) - (M : ℤ)) at hnk
        rw [hk] at hnk
        rw [← F.pow_apply, map_mul, map_inv, F.pow_apply, F.pow_apply, Pi.mul_apply,
          Pi.inv_apply, hnk, inv_mul_cancel]
      exact (inv_mul_eq_one.mp hdiff).symm
    have hτ_cont :
        let : TopologicalSpace G := ⊥
        let : TopologicalSpace A := ⊥
        Continuous τ := by
      let tG : TopologicalSpace G := ⊥
      have hdG : @DiscreteTopology G tG := ⟨rfl⟩
      have hdA : @DiscreteTopology A (@Pi.topologicalSpace _ (fun _ ↦ G) (fun _ ↦ tG)) :=
        Pi.discreteTopology
      have htop_eq :
          (@Pi.topologicalSpace _ (fun _ ↦ G) (fun _ ↦ tG)) = (⊥ : TopologicalSpace A) :=
        @DiscreteTopology.eq_bot A _ hdA
      let : TopologicalSpace G := ⊥
      let : TopologicalSpace A := ⊥
      refine continuous_pi fun n ↦ ?_
      have hcoord :
          @Continuous (ℤ → G) A (@Pi.topologicalSpace _ _ (fun _ ↦ tG))
            (@Pi.topologicalSpace _ _ (fun _ ↦ tG)) (fun c ↦ τ c n) := by
        refine @continuous_pi _ _ _ (@Pi.topologicalSpace _ _ (fun _ ↦ tG))
          (fun _ ↦ tG) _ fun k ↦ ?_
        have hFn : @Continuous (ℤ → G) (ℤ → G) (@Pi.topologicalSpace _ _ (fun _ ↦ tG))
            (@Pi.topologicalSpace _ _ (fun _ ↦ tG)) (F.pow n) := (F.pow n).continuous_toFun
        have hc : @Continuous (ℤ → G) G (@Pi.topologicalSpace _ _ (fun _ ↦ tG)) tG
            (fun c : ℤ → G ↦ (F.pow n) c ((k : ℤ) - (M : ℤ))) :=
          (@continuous_apply ℤ (fun _ ↦ G) (fun _ ↦ tG) ((k : ℤ) - (M : ℤ))).comp hFn
        have heq : (fun c : ℤ → G ↦ (F.pow n) c ((k : ℤ) - (M : ℤ))) = (fun c ↦ τ c n k) := by
          ext c; exact congrFun (F.pow_apply n c) ((k : ℤ) - (M : ℤ))
        rwa [heq] at hc
      rwa [htop_eq] at hcoord
    have hτ_shift : ∀ c : ℤ → G, shiftNat (τ c) = τ (F c) := by
      intro c
      ext n k
      simp only [shiftNat]
      change F^[n + 1] c ((k : ℤ) - (M : ℤ)) = F^[n] (F c) ((k : ℤ) - (M : ℤ))
      rw [Function.iterate_succ_apply]
    let Z : ℕ → Subgroup (ℤ → G) := fun m ↦
      { carrier := { c : ℤ → G | ∀ n : ℕ, ∀ j : ℤ, |j| ≤ m → F^[n] c j ∈ H }
        one_mem' := fun n j _ ↦ by rw [← F.pow_apply, map_one]; exact H.one_mem
        mul_mem' := fun ha hb n j hj ↦ by
          rw [← F.pow_apply, map_mul, F.pow_apply, F.pow_apply]
          exact H.mul_mem (ha n j hj) (hb n j hj)
        inv_mem' := fun ha n j hj ↦ by
          rw [← F.pow_apply, map_inv, F.pow_apply]
          exact H.inv_mem (ha n j hj) }
    have hZ_closed : ∀ m, let : TopologicalSpace G := ⊥; IsClosed (Z m : Set (ℤ → G)) := by
      intro m
      let : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      have hset : (Z m : Set (ℤ → G)) =
          ⋂ n : ℕ, ⋂ j : { j : ℤ // |j| ≤ m },
            (fun c : ℤ → G ↦ (F.pow n) c j.1) ⁻¹' (H : Set G) := by
        ext c; simp [Z, F.pow_apply]
      rw [hset]
      refine isClosed_iInter fun n ↦ isClosed_iInter fun j ↦ ?_
      exact (isClosed_discrete (H : Set G)).preimage
        ((continuous_apply j.1).comp (F.pow n).continuous_toFun)
    let K : ℕ → Subgroup (ℕ → A) := fun m ↦ (Z m).map τ
    have hK_anti : Antitone K := fun m₁ m₂ hle ↦ by
      apply Subgroup.map_mono
      intro c hc n j hj
      exact hc n j (le_trans hj (by exact_mod_cast hle))
    have hK_closed : ∀ m, let : TopologicalSpace A := ⊥; IsClosed (K m : Set (ℕ → A)) := by
      intro m
      let : TopologicalSpace G := ⊥
      let : TopologicalSpace A := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      have : DiscreteTopology A := ⟨rfl⟩
      have : CompactSpace (ℤ → G) := Pi.compactSpace
      have : T2Space (ℕ → A) := Pi.t2Space
      have hcomp : IsCompact (Z m : Set (ℤ → G)) := (hZ_closed m).isCompact
      simpa [K, Subgroup.coe_map] using (hcomp.image hτ_cont).isClosed
    have hK_sh : ∀ m (y : ℕ → A), y ∈ K m → shiftNat y ∈ K m := by
      rintro m _ ⟨c, hc, rfl⟩
      rw [hτ_shift]
      refine ⟨F c, fun n j hj ↦ ?_, rfl⟩
      rw [← Function.iterate_succ_apply]
      exact hc (n + 1) j hj
    have hKinf_surj : ∀ y ∈ (⨅ m, K m), ∃ x ∈ (⨅ m, K m), shiftNat x = y := by
      intro y hy
      rcases Subgroup.mem_iInf.mp hy 0 with ⟨c, _, rfl⟩
      have hcH : ∀ j : ℤ, c j ∈ H := fun j ↦ by
        rcases Subgroup.mem_iInf.mp hy j.natAbs with ⟨c', hc', heq⟩
        have hcc' : c' = c := hτ_inj heq
        subst hcc'
        have h0 := hc' 0 j (by rw [Int.natCast_natAbs])
        simpa using h0
      obtain ⟨xH, hxH⟩ := hres_surj (fun j ↦ ⟨c j, hcH j⟩)
      let x : ℤ → G := fun j ↦ (xH j : G)
      have hFx : F x = c := by
        ext j
        have hj := congrArg Subtype.val (congrFun hxH j)
        rwa [restrict_apply_coe] at hj
      refine ⟨τ x, Subgroup.mem_iInf.mpr fun m ↦ ⟨x, fun n j _ ↦ ?_, rfl⟩, ?_⟩
      · have : F^[n] x j = ((F.restrict H hinv)^[n] xH j : G) :=
          (restrict_iterate_coe F H hinv n xH j).symm
        rw [this]
        exact ((F.restrict H hinv)^[n] xH j).2
      · rw [hτ_shift, hFx]
    obtain ⟨m₀, hm₀⟩ := dcc_oneSided K hK_anti hK_closed hK_sh hKinf_surj
    refine ⟨m₀, fun q hq ↦ ?_⟩
    let c : ℤ → G := fun j ↦ Quotient.out (q j)
    have hq_eq : q = fun j ↦ QuotientGroup.mk (c j) := by
      ext j; exact (QuotientGroup.out_eq' (q j)).symm
    have hc_mem : c ∈ Z m₀ := fun n j hj ↦ by
      have h1 := hq n j hj
      rw [hq_eq, quotient_iterate_mk F H hinv n c j] at h1
      exact quotientMk_eq_one_iff.mp h1
    have hτc_inf : τ c ∈ ⨅ m, K m := by
      rw [← hm₀]
      exact Subgroup.mem_map_of_mem τ hc_mem
    have hc_all : ∀ j : ℤ, c j ∈ H := fun j ↦ by
      rcases Subgroup.mem_iInf.mp hτc_inf j.natAbs with ⟨c', hc', heq⟩
      have hcc' : c' = c := hτ_inj heq
      subst hcc'
      have h0 := hc' 0 j (by rw [Int.natCast_natAbs])
      simpa using h0
    rw [hq_eq]
    ext j
    exact quotientMk_eq_one_iff.mpr (hc_all j)
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    refine ⟨max M₁ M₂, fun c hc ↦ ?_⟩
    have hq1 : (fun j ↦ (QuotientGroup.mk (c j) : G ⧸ H)) = 1 :=
      hM₂ (fun j ↦ QuotientGroup.mk (c j)) fun n j hj ↦ by
        rw [quotient_iterate_mk F H hinv n c j]
        have hj' : |j| ≤ max M₁ M₂ := le_trans hj (by exact_mod_cast le_max_right M₁ M₂)
        rw [hc n j hj']
        rfl
    have hcH : ∀ j : ℤ, c j ∈ H := fun j ↦
      quotientMk_eq_one_iff.mp (congrFun hq1 j)
    let cH : ℤ → H := fun j ↦ ⟨c j, hcH j⟩
    have hcH1 : cH = 1 := hM₁ cH fun n j hj ↦ by
      ext
      rw [restrict_iterate_coe F H hinv n cH j]
      have hj' : |j| ≤ max M₁ M₂ := le_trans hj (by exact_mod_cast le_max_left M₁ M₂)
      exact hc n j hj'
    ext j
    exact congrArg Subtype.val (congrFun hcH1 j)

/-- **Topological Mixing Extension Lemma**: if `F` preserves `H^ℤ` (`H ◁ G`, `G` finite) and
both `F̄_H` and `F̃_H` are topologically mixing, then `F` is topologically mixing. -/
theorem isTopologicallyMixing_of_restrict_and_quotient [Finite G] (F : GCA G)
    (H : Subgroup G) [H.Normal] (hinv : F.PreservesSubgroup H)
    (hres : (F.restrict H hinv).IsTopologicallyMixing)
    (hquot : (F.quotient H hinv).IsTopologicallyMixing) :
    F.IsTopologicallyMixing := by
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [F.isTopologicallyMixing_iff_cylinders]
  rw [(F.restrict H hinv).isTopologicallyMixing_iff_cylinders] at hres
  rw [(F.quotient H hinv).isTopologicallyMixing_iff_cylinders] at hquot
  intro R u v
  obtain ⟨N₁, hN₁⟩ := hquot R (fun j ↦ QuotientGroup.mk (u j)) (fun j ↦ QuotientGroup.mk (v j))
  let padH : (Fin (2 * R + 1) → H) → (ℤ → H) := fun w j ↦
    if h : -(R : ℤ) ≤ j ∧ j ≤ (R : ℤ) then w ⟨(j + R).toNat, by omega⟩ else 1
  have hN_each : ∀ w : Fin (2 * R + 1) → H,
      ∃ N : ℕ, ∀ n ≥ N, ∃ h : ℤ → H,
        (∀ j : ℤ, |j| ≤ R → h j = 1) ∧
        (∀ j : ℤ, |j| ≤ R → (F.restrict H hinv)^[n] h j = padH w j) :=
    fun w ↦ hres R 1 (padH w)
  choose N_w hN_w using hN_each
  let N₂ : ℕ := Finset.univ.sup N_w
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨q, hqu, hqv⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  let x : ℤ → G := fun j ↦ if |j| ≤ R then u j else Quotient.out (q j)
  have hqx : (fun j ↦ (QuotientGroup.mk (x j) : G ⧸ H)) = q := by
    ext j
    dsimp only [x]
    split_ifs with hj
    · exact (hqu j hj).symm
    · exact QuotientGroup.out_eq' (q j)
  have hdiff_H : ∀ j : ℤ, |j| ≤ R → (F^[n] x j)⁻¹ * v j ∈ H := fun j hj ↦ by
    apply QuotientGroup.eq.mp
    rw [← quotient_iterate_mk F H hinv n x j, hqx]
    exact hqv j hj
  let w : Fin (2 * R + 1) → H := fun k ↦
    ⟨(F^[n] x ((k : ℤ) - (R : ℤ)))⁻¹ * v ((k : ℤ) - (R : ℤ)),
      hdiff_H ((k : ℤ) - (R : ℤ)) (by
        have hk : (k : ℤ) < 2 * R + 1 := by exact_mod_cast k.isLt
        have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast k.val.zero_le
        rw [abs_le]; omega)⟩
  have hnw : N_w w ≤ n := le_trans (Finset.le_sup (Finset.mem_univ w))
    (le_trans (le_max_right _ _) hn)
  obtain ⟨h, hh1, hhw⟩ := hN_w w n hnw
  refine ⟨x * (fun j ↦ (h j : G)), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [Pi.mul_apply, x, hj, ↓reduceIte, hh1 j hj, OneMemClass.coe_one, mul_one]
  · rw [← F.pow_apply, map_mul, F.pow_apply, F.pow_apply, Pi.mul_apply,
      ← restrict_iterate_coe F H hinv n h j, hhw j hj]
    have hbd : -(R : ℤ) ≤ j ∧ j ≤ (R : ℤ) := abs_le.mp hj
    simp only [padH, hbd, and_self, ↓reduceDIte, w]
    have harg : (((j + R).toNat : ℤ) - (R : ℤ)) = j := by omega
    rw [harg, mul_inv_cancel_left]

end GCA

end Papers.arxiv_2510_14568
