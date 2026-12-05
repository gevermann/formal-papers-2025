module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "A Non-Constructive Proof of
   Cantor's Theorem", arXiv:2510.14534, https://arxiv.org/abs/2510.14534. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2510_14534.Constructive

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Salehi's Non-Constructive Partition Proof of Cantor's Theorem

Formalizes the main proof and remarks of Saeed Salehi's "A Non-Constructive Proof of Cantor's
Theorem" (`arXiv:2510.14534`):

1. **Finite case**: by induction on `n = |A|`, the powerset of an `n`-element set has `2 ^ n`
   elements and `n < 2 ^ n`, so by the pigeonhole principle no surjection `A → 𝒫(A)` exists.
2. **Partition-diagonalization step**: given any partition `A = ⋃ i, A i` into nonempty pairwise
   disjoint finite subsets and any `f : A → 𝒫(A)`, restricting `f` to `f_i(x) = f(x) ∩ A_i` on
   each finite part, choosing a subset `B_i ⊆ A_i` outside `range f_i`, and taking
   `B = ⋃ i, B_i` yields a subset outside `range f`.
3. **Infinite case via parts of size `> 1`**: every infinite type admits a partition into finite
   parts each of cardinality `2 > 1`, yielding a non-constructive proof of Cantor's theorem.
4. **Singleton vs. non-singleton parts**: when every part is a singleton `{a}`, the unique subset
   of `{a}` missed by `f_a` is `{a} \ f a`, and `B` recovers Cantor's anti-diagonal set
   `cantorDiagSet f`; whenever a finite part has cardinality `> 1`, at least two distinct subsets
   are missed (`2 ≤ 2 ^ n - n`), requiring Choice to select `B_i`.

## Main declarations

* `card_powerset_finset_eq_two_pow`, `lt_two_pow_by_induction`, `card_set_eq_two_pow`:
  inductive powerset cardinality and strict growth `n < 2 ^ n`.
* `finite_exists_notMem_range`, `finite_not_surjective`, `finite_subset_exists_notMem_range`:
  finite case of Cantor's theorem via the pigeonhole principle.
* `pieceMap`, `image_pieceMap_eq_inter`: restriction `f_i(x) = f(x) ∩ A_i` on a part.
* `partition_exists_notMem_range`, `partition_powerset_exists_notMem_range`,
  `isPartition_exists_notMem_range`: Salehi's partition diagonalization construction.
* `infinite_exists_pair_partition`, `infinite_exists_isPartition_gt_one`: existence of a finite
  partition with parts of cardinality `2 > 1` on any infinite type.
* `cantor_not_surjective`, `cantor_theorem`, `cantor_theorem_set`, `cantor_theorem_powerset`:
  Cantor's theorem proved via Salehi's finite/infinite partition argument.
* `singletonPartition`, `singleton_unique_missed`, `singleton_map_unique_missed`,
  `singleton_partition_recovers_cantor`, `iUnion_singleton_sdiff_eq_cantorDiagSet`,
  `two_le_two_pow_sub`, `exists_two_missed_of_one_lt_card`: comparison between singleton
  partitions (recovering $\mathcal{D}_0$) and partitions with parts of size `> 1`.

## Source correspondence

* `Non-Constr--Cantor-arxiv.tex`:
  - Lines 78-81: `cantor_not_surjective`, `cantor_theorem`, `cantor_theorem_set`,
    `cantor_theorem_powerset`.
  - Line 104: `card_powerset_finset_eq_two_pow`, `lt_two_pow_by_induction`, `card_set_eq_two_pow`,
    `finite_exists_notMem_range`, `finite_not_surjective`, `finite_subset_exists_notMem_range`.
  - Lines 105-110: `pieceMap`, `image_pieceMap_eq_inter`, `partition_exists_notMem_range`,
    `partition_powerset_exists_notMem_range`, `isPartition_exists_notMem_range`,
    `infinite_exists_pair_partition`, `infinite_exists_isPartition_gt_one`.
  - Lines 112-115: `singletonPartition`, `singleton_unique_missed`, `singleton_map_unique_missed`,
    `singleton_partition_recovers_cantor`, `iUnion_singleton_sdiff_eq_cantorDiagSet`,
    `two_le_two_pow_sub`, `exists_two_missed_of_one_lt_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_14534

universe u v

section FiniteCase

variable {α : Type u}

/-- By induction on `n`, the powerset of an `n`-element finset has `2 ^ n` elements. -/
theorem card_powerset_finset_eq_two_pow :
    ∀ (n : ℕ) (s : Finset α), s.card = n → s.powerset.card = 2 ^ n
  | 0, s, hs => by
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    subst hempty
    simp
  | n + 1, s, hs => by
    classical
    obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp hs
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro u hu huimg
      rw [Finset.mem_powerset] at hu
      rw [Finset.mem_image] at huimg
      rcases huimg with ⟨v, _, rfl⟩
      exact hat (hu (Finset.mem_insert_self a v))
    have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := by
      intro u hu v hv huv
      have hu' : u ⊆ t := Finset.mem_powerset.mp (Finset.mem_coe.mp hu)
      have hv' : v ⊆ t := Finset.mem_powerset.mp (Finset.mem_coe.mp hv)
      have hau : a ∉ u := fun h ↦ hat (hu' h)
      have hav : a ∉ v := fun h ↦ hat (hv' h)
      calc
        u = (insert a u).erase a := (Finset.erase_insert hau).symm
        _ = (insert a v).erase a := congrArg (·.erase a) huv
        _ = v := Finset.erase_insert hav
    rw [Finset.powerset_insert, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj, card_powerset_finset_eq_two_pow n t ht, pow_succ', two_mul]

/-- By induction on `n`, every natural number satisfies `n < 2 ^ n`. -/
theorem lt_two_pow_by_induction : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_by_induction n
    rw [pow_succ']
    omega

/-- The powerset `Set α` of a finite type `α` has cardinality `2 ^ Fintype.card α`. -/
theorem card_set_eq_two_pow (α : Type u) [Fintype α] :
    Fintype.card (Set α) = 2 ^ Fintype.card α := by
  classical
  let e : Set α ≃ Finset α :=
    { toFun := fun s ↦ Finset.univ.filter (· ∈ s)
      invFun := fun t ↦ (t : Set α)
      left_inv := fun s ↦ by
        ext x
        simp
      right_inv := fun t ↦ by
        ext x
        simp }
  calc
    Fintype.card (Set α) = Fintype.card (Finset α) := Fintype.card_congr e
    _ = (Finset.univ : Finset (Finset α)).card := rfl
    _ = (Finset.univ : Finset α).powerset.card := by rw [Finset.powerset_univ]
    _ = 2 ^ (Finset.univ : Finset α).card :=
      card_powerset_finset_eq_two_pow (Finset.univ : Finset α).card Finset.univ rfl
    _ = 2 ^ Fintype.card α := rfl

/-- On any finite type `α`, no map `f : α → Set α` is surjective, proved via the pigeonhole
principle and `card_set_eq_two_pow`. -/
theorem finite_not_surjective [Finite α] (f : α → Set α) : ¬ Function.Surjective f := by
  classical
  have := Fintype.ofFinite α
  intro hsurj
  let g : Set α → α := Function.surjInv hsurj
  have hlt : Fintype.card α < Fintype.card (Set α) := by
    rw [card_set_eq_two_pow]
    exact lt_two_pow_by_induction (Fintype.card α)
  obtain ⟨B₁, B₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hright := Function.rightInverse_surjInv hsurj
  have hfeq : f (g B₁) = f (g B₂) := congrArg f heq
  rw [hright B₁, hright B₂] at hfeq
  exact hne hfeq

/-- Every map `f : α → Set α` on a finite type `α` omits at least one subset `B : Set α`. -/
theorem finite_exists_notMem_range [Finite α] (f : α → Set α) :
    ∃ B : Set α, B ∉ Set.range f := by
  classical
  have := Fintype.ofFinite α
  let missed : Finset (Set α) := Finset.univ \ Finset.univ.image f
  have himg_le : (Finset.univ.image f).card ≤ Fintype.card α :=
    Finset.card_image_le
  have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Set α)).card := by
    refine lt_of_le_of_lt himg_le ?_
    change Fintype.card α < Fintype.card (Set α)
    rw [card_set_eq_two_pow]
    exact lt_two_pow_by_induction (Fintype.card α)
  have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (Set α)) := Finset.subset_univ _
  have hpos : 0 < missed.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos
  refine ⟨B, ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_image] at hB
  rintro ⟨a, ha⟩
  exact hB.2 ⟨a, Finset.mem_univ a, ha⟩

/-- Subset version of `finite_exists_notMem_range` for any finite subset `S : Set α`. -/
theorem finite_subset_exists_notMem_range {S : Set α} (hS : S.Finite) (g : ↥S → Set ↥S) :
    ∃ B : Set ↥S, B ∉ Set.range g :=
  let _ : Finite ↥S := hS
  finite_exists_notMem_range g

end FiniteCase

section PartitionDiagonalization

variable {α : Type u}

/-- Restriction $f_i(x) = f(x) \cap A_i$ (represented in `Set ↥S`) of `f : α → Set α` to a
part `S : Set α`. -/
def pieceMap (f : α → Set α) (S : Set α) (x : ↥S) : Set ↥S :=
  Subtype.val ⁻¹' f x.1

/-- Definitional unfolding of `pieceMap`. -/
theorem pieceMap_def (f : α → Set α) (S : Set α) :
    pieceMap f S = fun x ↦ Subtype.val ⁻¹' f x.1 :=
  (rfl)

/-- Pointwise evaluation of `pieceMap`. -/
@[grind =]
theorem pieceMap_apply (f : α → Set α) (S : Set α) (x : ↥S) :
    pieceMap f S x = Subtype.val ⁻¹' f x.1 :=
  (rfl)

/-- Membership characterization for `pieceMap`. -/
@[simp, grind =]
theorem mem_pieceMap_iff (f : α → Set α) (S : Set α) (x y : ↥S) :
    y ∈ pieceMap f S x ↔ y.1 ∈ f x.1 :=
  (Iff.rfl)

/-- The image of `pieceMap f S x` in `α` is literally `f x.1 ∩ S`. -/
theorem image_pieceMap_eq_inter (f : α → Set α) (S : Set α) (x : ↥S) :
    Subtype.val '' pieceMap f S x = f x.1 ∩ S := by
  ext z
  simp only [Set.mem_image, mem_pieceMap_iff, Set.mem_inter_iff, Subtype.exists]
  constructor
  · rintro ⟨w, hwS, hwf, rfl⟩
    exact ⟨hwf, hwS⟩
  · rintro ⟨hzf, hzS⟩
    exact ⟨z, hzS, hzf, rfl⟩

/-- Salehi's partition-diagonalization construction: given an `IndexedPartition A` into finite
parts and any `f : α → Set α`, choosing a missed subset `B_i ⊆ A_i` for each `pieceMap f (A i)`
produces `B = ⋃ i, B_i` outside `Set.range f`. -/
theorem partition_exists_notMem_range {ι : Type v} {A : ι → Set α}
    (P : IndexedPartition A) (hfin : ∀ i, (A i).Finite) (f : α → Set α) :
    ∃ B : Set α, B ∉ Set.range f := by
  have hsub : ∀ i : ι, ∃ b : Set ↥(A i), b ∉ Set.range (pieceMap f (A i)) :=
    fun i ↦ finite_subset_exists_notMem_range (hfin i) (pieceMap f (A i))
  let bSub : ∀ i : ι, Set ↥(A i) := fun i ↦ (hsub i).choose
  let B_part : ι → Set α := fun i ↦ Subtype.val '' bSub i
  let B : Set α := ⋃ i : ι, B_part i
  refine ⟨B, ?_⟩
  rintro ⟨a₀, ha₀⟩
  let κ : ι := P.index a₀
  have ha₀κ : a₀ ∈ A κ := P.mem_index a₀
  have hB_inter : B ∩ A κ = B_part κ := by
    ext z
    constructor
    · rintro ⟨hzB, hzκ⟩
      rw [Set.mem_iUnion] at hzB
      rcases hzB with ⟨i, y, hy, rfl⟩
      have hiκ : i = κ := P.eq_of_mem y.2 hzκ
      subst hiκ
      exact ⟨y, hy, rfl⟩
    · intro hz
      refine ⟨Set.mem_iUnion_of_mem κ hz, ?_⟩
      exact (Subtype.coe_image_subset (A κ) (bSub κ)) hz
  have hf_inter : f a₀ ∩ A κ = Subtype.val '' pieceMap f (A κ) ⟨a₀, ha₀κ⟩ :=
    (image_pieceMap_eq_inter f (A κ) ⟨a₀, ha₀κ⟩).symm
  have himg_eq : Subtype.val '' pieceMap f (A κ) ⟨a₀, ha₀κ⟩ = Subtype.val '' bSub κ := by
    calc
      Subtype.val '' pieceMap f (A κ) ⟨a₀, ha₀κ⟩ = f a₀ ∩ A κ := hf_inter.symm
      _ = B ∩ A κ := congrArg (· ∩ A κ) ha₀
      _ = B_part κ := hB_inter
      _ = Subtype.val '' bSub κ := rfl
  have hpiece_eq : pieceMap f (A κ) ⟨a₀, ha₀κ⟩ = bSub κ :=
    Subtype.coe_injective.image_injective himg_eq
  exact (hsub κ).choose_spec ⟨⟨a₀, ha₀κ⟩, hpiece_eq⟩

/-- Direct powerset-carrier version of `partition_exists_notMem_range`: restricting `f` to each
part `A i` via $f_i(x) = f(x) \cap A_i \in \mathscr{P}(A_i)$ and selecting a subset
$B_i \subseteq A_i$ outside `Set.range f_i` yields $B = \bigcup_i B_i \notin \mathrm{range}(f)$
with $B \cap A_\kappa = B_\kappa$. -/
theorem partition_powerset_exists_notMem_range {ι : Type v} {A : ι → Set α}
    (P : IndexedPartition A) (hfin : ∀ i, (A i).Finite) (f : α → Set α) :
    ∃ (B_part : ι → Set α) (hsub : ∀ i, B_part i ⊆ A i),
      (∀ i, (⟨B_part i, hsub i⟩ : ↥(Set.powerset (A i))) ∉
        Set.range (fun x : ↥(A i) ↦ (⟨f x.1 ∩ A i, Set.inter_subset_right⟩ :
          ↥(Set.powerset (A i))))) ∧
      (∀ κ, (⋃ i, B_part i) ∩ A κ = B_part κ) ∧
      (⋃ i, B_part i) ∉ Set.range f := by
  have hex : ∀ i : ι, ∃ b : Set ↥(A i), b ∉ Set.range (pieceMap f (A i)) :=
    fun i ↦ finite_subset_exists_notMem_range (hfin i) (pieceMap f (A i))
  let bSub : ∀ i : ι, Set ↥(A i) := fun i ↦ (hex i).choose
  let B_part : ι → Set α := fun i ↦ Subtype.val '' bSub i
  have hsub : ∀ i, B_part i ⊆ A i := fun i ↦ Subtype.coe_image_subset (A i) (bSub i)
  have hnot : ∀ i, (⟨B_part i, hsub i⟩ : ↥(Set.powerset (A i))) ∉
      Set.range (fun x : ↥(A i) ↦ (⟨f x.1 ∩ A i, Set.inter_subset_right⟩ :
        ↥(Set.powerset (A i)))) := by
    rintro i ⟨x, hx⟩
    have hval : f x.1 ∩ A i = B_part i := congrArg Subtype.val hx
    have himg : Subtype.val '' pieceMap f (A i) x = Subtype.val '' bSub i :=
      (image_pieceMap_eq_inter f (A i) x).trans hval
    exact (hex i).choose_spec ⟨x, Subtype.coe_injective.image_injective himg⟩
  have hB_inter : ∀ κ, (⋃ i, B_part i) ∩ A κ = B_part κ := by
    intro κ
    ext z
    constructor
    · rintro ⟨hzB, hzκ⟩
      rw [Set.mem_iUnion] at hzB
      rcases hzB with ⟨i, y, hy, rfl⟩
      have hiκ : i = κ := P.eq_of_mem y.2 hzκ
      subst hiκ
      exact ⟨y, hy, rfl⟩
    · intro hz
      exact ⟨Set.mem_iUnion_of_mem κ hz, hsub κ hz⟩
  refine ⟨B_part, hsub, hnot, hB_inter, ?_⟩
  rintro ⟨a₀, ha₀⟩
  let κ : ι := P.index a₀
  have ha₀κ : a₀ ∈ A κ := P.mem_index a₀
  apply hnot κ
  refine ⟨⟨a₀, ha₀κ⟩, Subtype.ext ?_⟩
  calc
    f a₀ ∩ A κ = (⋃ i, B_part i) ∩ A κ := congrArg (· ∩ A κ) ha₀
    _ = B_part κ := hB_inter κ

/-- `Setoid.IsPartition` formulation of `partition_exists_notMem_range`: any partition of `α`
into finite subsets yields a subset `B : Set α` not in `Set.range f`. -/
theorem isPartition_exists_notMem_range {c : Set (Set α)} (hc : Setoid.IsPartition c)
    (hfin : ∀ s ∈ c, s.Finite) (f : α → Set α) : ∃ B : Set α, B ∉ Set.range f := by
  let P : IndexedPartition (Subtype.val : ↥c → Set α) :=
    IndexedPartition.mk' Subtype.val
      (fun i j hij ↦ hc.pairwiseDisjoint i.2 j.2 (fun h ↦ hij (Subtype.ext h)))
      (fun i ↦ Setoid.nonempty_of_mem_partition hc i.2)
      (fun x ↦ let ⟨s, hs, _⟩ := hc.2 x; ⟨⟨s, hs.1⟩, hs.2⟩)
  exact partition_exists_notMem_range P (fun i ↦ hfin i.1 i.2) f

end PartitionDiagonalization

section InfinitePartitionAndMainTheorem

variable {α : Type u}

/-- Every infinite type `α` admits an indexed partition into nonempty finite subsets each having
cardinality `2` (in particular, strictly greater than `1`). -/
theorem infinite_exists_pair_partition [Infinite α] :
    ∃ (A : α → Set α) (_ : IndexedPartition A), (∀ i, (A i).Finite) ∧ ∀ i, (A i).encard = 2 := by
  have hcard : Cardinal.mk (α × Bool) = Cardinal.mk α := by
    simp [mul_two, Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let A : α → Set α := fun i ↦ {e (i, false), e (i, true)}
  have hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with hx | hx
    · exact hij (congrArg Prod.fst (e.injective hx))
    · exact hij (congrArg Prod.fst (e.injective hx))
    · exact hij (congrArg Prod.fst (e.injective hx))
    · exact hij (congrArg Prod.fst (e.injective hx))
  have hne : ∀ i, (A i).Nonempty := fun i ↦ ⟨e (i, false), by simp [A]⟩
  have hex : ∀ x, ∃ i, x ∈ A i := by
    intro x
    refine ⟨(e.symm x).1, ?_⟩
    cases hb : (e.symm x).2 with
    | false =>
      left
      calc
        x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = e ((e.symm x).1, false) := congrArg e (Prod.ext rfl hb)
    | true =>
      right
      calc
        x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = e ((e.symm x).1, true) := congrArg e (Prod.ext rfl hb)
  refine ⟨A, IndexedPartition.mk' A hdisj hne hex, ?_, ?_⟩
  · intro i
    exact (Set.finite_singleton (e (i, true))).insert (e (i, false))
  · intro i
    have hpair_ne : e (i, false) ≠ e (i, true) := by
      intro heq
      exact Bool.false_ne_true (congrArg Prod.snd (e.injective heq))
    exact Set.encard_pair hpair_ne

/-- `Setoid.IsPartition` formulation of `infinite_exists_pair_partition`: every infinite type
`α` admits a partition into nonempty finite subsets each of cardinality strictly greater than
`1`. -/
theorem infinite_exists_isPartition_gt_one [Infinite α] :
    ∃ c : Set (Set α), Setoid.IsPartition c ∧ ∀ s ∈ c, s.Finite ∧ 1 < s.encard := by
  obtain ⟨A, P, hAfin, hAcard⟩ := infinite_exists_pair_partition (α := α)
  refine ⟨Set.range A, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    have hmem := P.some_mem i
    rw [hi] at hmem
    exact hmem
  · intro x
    refine ⟨A (P.index x), ⟨⟨P.index x, rfl⟩, P.mem_index x⟩, ?_⟩
    rintro s ⟨⟨i, rfl⟩, hxs⟩
    exact congrArg A (P.eq_of_mem hxs (P.mem_index x))
  · rintro s ⟨i, rfl⟩
    exact ⟨hAfin i, by rw [hAcard i]; exact_mod_cast Nat.one_lt_two⟩

/-- **Cantor's Theorem** (Salehi's non-constructive proof): there is no surjection
`f : α → Set α`, proved by splitting into the finite case (induction + pigeonhole) and the
infinite case (partition into `2`-element subsets + Choice). -/
theorem cantor_not_surjective (f : α → Set α) : ¬ Function.Surjective f := by
  rcases finite_or_infinite α with hfin | hinf
  · exact finite_not_surjective f
  · obtain ⟨_, P, hAfin, -⟩ := infinite_exists_pair_partition (α := α)
    obtain ⟨B, hB⟩ := partition_exists_notMem_range P hAfin f
    exact fun hsurj ↦ hB (hsurj B)

/-- **Cantor's Theorem** (`¬ ∃ f : α → Set α, Surjective f`). -/
theorem cantor_theorem (α : Type u) : ¬ ∃ f : α → Set α, Function.Surjective f :=
  fun ⟨f, hf⟩ ↦ cantor_not_surjective f hf

/-- Set-level formulation of **Cantor's Theorem**: for any subset `A : Set α`, there is no
surjection from `A` onto its powerset `{S : Set α // S ⊆ A}`. -/
theorem cantor_theorem_set (A : Set α) :
    ¬ ∃ f : ↥A → {S : Set α // S ⊆ A}, Function.Surjective f := by
  rintro ⟨f, hf⟩
  let g : ↥A → Set ↥A := fun x ↦ Subtype.val ⁻¹' (f x).1
  apply cantor_not_surjective g
  intro T
  obtain ⟨x, hx⟩ := hf ⟨Subtype.val '' T, Subtype.coe_image_subset A T⟩
  refine ⟨x, ?_⟩
  have hval : (f x).1 = Subtype.val '' T := congrArg Subtype.val hx
  calc
    g x = Subtype.val ⁻¹' (f x).1 := rfl
    _ = Subtype.val ⁻¹' (Subtype.val '' T) := congrArg (Subtype.val ⁻¹' ·) hval
    _ = T := Set.preimage_image_eq T Subtype.coe_injective

/-- Powerset-carrier formulation of **Cantor's Theorem** using Mathlib's `Set.powerset`: for any
subset `A : Set α`, there is no surjection from `A` onto `Set.powerset A`. -/
theorem cantor_theorem_powerset (A : Set α) :
    ¬ ∃ f : ↥A → ↥(Set.powerset A), Function.Surjective f :=
  cantor_theorem_set A

end InfinitePartitionAndMainTheorem

section SingletonComparison

variable {α : Type u}

/-- The constructive singleton partition `a ↦ {a}` of `α`. -/
def singletonPartition (α : Type u) : IndexedPartition (fun a : α ↦ ({a} : Set α)) where
  eq_of_mem hxi hxj := (Set.mem_singleton_iff.mp hxi).symm.trans (Set.mem_singleton_iff.mp hxj)
  some a := a
  some_mem _ := Set.mem_singleton _
  index a := a
  mem_index _ := Set.mem_singleton _

/-- For an arbitrary map `g : ↥({a} : Set α) → Set ↥({a} : Set α)` on a singleton, the unique
subset of `{a}` not in `Set.range g` is the complement of `g ⟨a, rfl⟩` (equivalently `{a} \
g(a)`). -/
theorem singleton_map_unique_missed (a : α) (g : ↥({a} : Set α) → Set ↥({a} : Set α))
    (B : Set ↥({a} : Set α)) :
    B ∉ Set.range g ↔ B = (g ⟨a, Set.mem_singleton a⟩)ᶜ := by
  have hsub : Subsingleton ↥({a} : Set α) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    exact (Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm
  constructor
  · intro hnot
    ext x
    have hx_eq : x = ⟨a, Set.mem_singleton a⟩ := Subsingleton.elim x _
    subst hx_eq
    constructor
    · intro hxB hxg
      apply hnot
      refine ⟨⟨a, Set.mem_singleton a⟩, ?_⟩
      ext y
      have hy : y = ⟨a, Set.mem_singleton a⟩ := Subsingleton.elim y _
      subst hy
      exact ⟨fun h ↦ by simpa [h] using hxB, fun h ↦ by simpa [h] using hxg⟩
    · intro hxnc
      by_contra hxnB
      apply hnot
      refine ⟨⟨a, Set.mem_singleton a⟩, ?_⟩
      ext y
      have hy : y = ⟨a, Set.mem_singleton a⟩ := Subsingleton.elim y _
      subst hy
      exact ⟨fun h ↦ False.elim (hxnc h), fun h ↦ False.elim (hxnB h)⟩
  · rintro rfl ⟨x, hx⟩
    have hx_eq : x = ⟨a, Set.mem_singleton a⟩ := Subsingleton.elim x _
    subst hx_eq
    have hpt : (⟨a, Set.mem_singleton a⟩ : ↥({a} : Set α)) ∈
        g ⟨a, Set.mem_singleton a⟩ ↔
        (⟨a, Set.mem_singleton a⟩ : ↥({a} : Set α)) ∉ g ⟨a, Set.mem_singleton a⟩ := by
      conv_lhs => rw [hx]
      rfl
    exact iff_not_self hpt

/-- On a singleton `{a}`, the unique subset of `{a}` missed by `pieceMap f {a}` has image
`{a} \ f a`. -/
theorem singleton_unique_missed (f : α → Set α) (a : α) (B : Set ↥({a} : Set α)) :
    B ∉ Set.range (pieceMap f {a}) ↔ Subtype.val '' B = {a} \ f a := by
  rw [singleton_map_unique_missed a (pieceMap f {a}) B]
  constructor
  · intro hB
    rw [hB]
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff, mem_pieceMap_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Subtype.exists]
    constructor
    · rintro ⟨w, hw, hwf, rfl⟩
      exact ⟨hw, hwf⟩
    · rintro ⟨rfl, hzf⟩
      exact ⟨z, rfl, hzf, rfl⟩
  · intro himg
    ext ⟨z, hz⟩
    have hz_eq : z = a := Set.mem_singleton_iff.mp hz
    subst hz_eq
    have hmem : z ∈ Subtype.val '' B ↔ z ∈ ({z} \ f z : Set α) := by rw [himg]
    simpa using hmem

/-- Taking the singleton partition `A a = {a}` in Salehi's construction uniquely recovers
Cantor's anti-diagonal set `cantorDiagSet f` ($\mathcal{D}_0$). -/
theorem singleton_partition_recovers_cantor (f : α → Set α)
    (B : ∀ a : α, Set ↥({a} : Set α))
    (hB : ∀ a : α, B a ∉ Set.range (pieceMap f {a})) :
    (⋃ a : α, Subtype.val '' B a) = cantorDiagSet f := by
  ext x
  simp only [Set.mem_iUnion, mem_cantorDiagSet_iff]
  constructor
  · rintro ⟨a, ha⟩
    have himg := (singleton_unique_missed f a (B a)).mp (hB a)
    rw [himg] at ha
    rcases ha with ⟨rfl, hxf⟩
    exact hxf
  · intro hxf
    refine ⟨x, ?_⟩
    have himg := (singleton_unique_missed f x (B x)).mp (hB x)
    rw [himg]
    exact ⟨Set.mem_singleton x, hxf⟩

/-- Explicit union identity recovering Cantor's anti-diagonal set from singleton differences:
$\mathcal{D}_0(f) = \bigcup_{a \in \alpha} (\{a\} \setminus f(a))$. -/
theorem iUnion_singleton_sdiff_eq_cantorDiagSet (f : α → Set α) :
    (⋃ a : α, ({a} \ f a : Set α)) = cantorDiagSet f := by
  ext x
  simp

/-- Whenever `1 < n`, at least `2` subsets remain outside any `n`-element image: `2 ≤ 2 ^ n - n`.
-/
theorem two_le_two_pow_sub : ∀ n : ℕ, 1 < n → 2 ≤ 2 ^ n - n
  | 0, hn => by omega
  | 1, hn => by omega
  | n + 2, _ => by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ']
      omega

/-- On any finite set `S` of cardinality `1 < S.encard`, any map `g : ↥S → Set ↥S` misses at least
two distinct subsets of `S`, showing why non-singleton partitions lose uniqueness and require
Choice. -/
theorem exists_two_missed_of_one_lt_card {S : Set α} (hfin : S.Finite) (hcard : 1 < S.encard)
    (g : ↥S → Set ↥S) :
    ∃ B₁ B₂ : Set ↥S, B₁ ≠ B₂ ∧ B₁ ∉ Set.range g ∧ B₂ ∉ Set.range g := by
  classical
  have := hfin.fintype
  have henc : S.encard = (Fintype.card ↥S : ℕ∞) := by
    rw [hfin.encard_eq_coe_toFinset_card, Set.Finite.toFinset_eq_toFinset, Set.toFinset_card]
  have h1lt : 1 < Fintype.card ↥S := by
    rw [henc] at hcard
    exact Nat.cast_lt.mp hcard
  let missed : Finset (Set ↥S) := Finset.univ \ Finset.univ.image g
  have himg_le : (Finset.univ.image g).card ≤ Fintype.card ↥S :=
    Finset.card_image_le
  have hsub : Finset.univ.image g ⊆ (Finset.univ : Finset (Set ↥S)) := Finset.subset_univ _
  have hcard_univ : (Finset.univ : Finset (Set ↥S)).card = 2 ^ Fintype.card ↥S :=
    card_set_eq_two_pow ↥S
  have htwo_le : 2 ≤ missed.card := by
    rw [Finset.card_sdiff_of_subset hsub, hcard_univ]
    have hpow := two_le_two_pow_sub (Fintype.card ↥S) h1lt
    omega
  obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := Finset.one_lt_card.mp (Nat.one_lt_two.trans_le htwo_le)
  refine ⟨B₁, B₂, hne, ?_, ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_image] at hB₁
    rintro ⟨x, hx⟩
    exact hB₁.2 ⟨x, Finset.mem_univ x, hx⟩
  · rw [Finset.mem_sdiff, Finset.mem_image] at hB₂
    rintro ⟨x, hx⟩
    exact hB₂.2 ⟨x, Finset.mem_univ x, hx⟩

end SingletonComparison

section Examples

/-- Non-vacuity check on the infinite type `ℕ`: `infinite_exists_pair_partition` yields finite
parts of size `2 > 1`, every part misses at least two distinct subsets under `pieceMap`, and
`cantor_not_surjective` rules out any surjection `ℕ → Set ℕ`. -/
theorem infinite_pair_partition_nat_witness (f : ℕ → Set ℕ) :
    ∃ (A : ℕ → Set ℕ) (_ : IndexedPartition A),
      (∀ i, (A i).Finite) ∧
      (∀ i, 1 < (A i).encard) ∧
      (∀ i, ∃ B₁ B₂ : Set ↥(A i), B₁ ≠ B₂ ∧
        B₁ ∉ Set.range (pieceMap f (A i)) ∧ B₂ ∉ Set.range (pieceMap f (A i))) ∧
      ¬ Function.Surjective f := by
  obtain ⟨A, P, hAfin, hAcard⟩ := infinite_exists_pair_partition (α := ℕ)
  have h1lt : ∀ i, 1 < (A i).encard := fun i ↦ by
    rw [hAcard i]
    exact_mod_cast Nat.one_lt_two
  refine ⟨A, P, hAfin, h1lt, ?_, cantor_not_surjective f⟩
  intro i
  exact exists_two_missed_of_one_lt_card (hAfin i) (h1lt i) (pieceMap f (A i))

/-- Non-vacuity check on `Fin 3` (`n = 3 > 1`) and `Fin 0` (empty boundary): powerset
cardinalities `2 ^ 3 = 8 > 3` and `2 ^ 0 = 1 > 0` hold and no surjections onto their powersets
exist. -/
theorem finite_cantor_witness :
    Fintype.card (Set (Fin 3)) = 8 ∧
    Fintype.card (Set (Fin 0)) = 1 ∧
    (¬ ∃ f : Fin 3 → Set (Fin 3), Function.Surjective f) ∧
    (¬ ∃ f : Fin 0 → Set (Fin 0), Function.Surjective f) := by
  refine ⟨?_, ?_, cantor_theorem (Fin 3), cantor_theorem (Fin 0)⟩
  · rw [card_set_eq_two_pow]; decide
  · rw [card_set_eq_two_pow]; decide

end Examples

end Papers.arxiv_2510_14534
