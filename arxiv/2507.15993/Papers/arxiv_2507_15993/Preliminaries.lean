module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan and Shubh N. Singh,
"On prime coprime graphs of certain finite groups", arXiv:2507.15993 (v1),
https://arxiv.org/abs/2507.15993v1 (DOI: 10.22049/cco.2026.30921.2661).
Original paper copyright (c) 2025 Ravi Ranjan and Shubh N. Singh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2507_15993/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KLPartition
public import Papers.arxiv_2507_15993.PrimeCoprimeGraph

/-!
# Preliminaries, Dominating-Set Counts, and Join Decompositions for Prime Coprime Graphs

This module formalizes the number-theoretic, group-theoretic, and graph-theoretic preliminaries of
Ravi Ranjan and Shubh N. Singh, *"On prime coprime graphs of certain finite groups"*,
`arXiv:2507.15993v1`, together with reusable structural decompositions and cardinality formulas for
cyclic groups `Multiplicative (ZMod n)`, dihedral groups `DihedralGroup n`, and generalized
quaternion (dicyclic) groups `QuaternionGroup n`:

1. **Order-slice counts in cyclic groups and Euler's totient product formula**:
   - Exact element counts `{g : G | orderOf g = d}.ncard = d.totient` in finite cyclic groups and
     in `Multiplicative (ZMod n)`, together with emptiness when `¬ d ∣ n`.
   - Canonical prime-power product formulas for `Nat.totient` over `n.primeFactors` and over
     indexed families of distinct primes.
2. **Element orders and dominating-set cardinalities**:
   - Order formulas and divisibility in `Multiplicative (ZMod n)`, and exact cardinalities of
     `Group.primeCoprimeDomSet` and `Group.primeCoprimeNonDomSet` on finite cyclic groups,
     `Multiplicative (ZMod n)`, `DihedralGroup n`, and `QuaternionGroup n`.
   - Canonical injective rotation homomorphisms `DihedralGroup.rotHom` and
     `QuaternionGroup.rotHom` identifying the cyclic rotation subgroups with
     `Multiplicative (ZMod n)` and `Multiplicative (ZMod (2 * n))`.
3. **Induced subgraphs and complete-join decompositions**:
   - Induced subgraph isomorphisms `DihedralGroup.primeCoprimeGraphInduceRangeR` and
     `QuaternionGroup.primeCoprimeGraphInduceRangeA` on the cyclic rotation subgroups.
   - Complete-join isomorphism `DihedralGroup.primeCoprimeGraphJoinIso` identifying
     `Group.primeCoprimeGraph (DihedralGroup n)` with the join of
     `Group.primeCoprimeGraph (Multiplicative (ZMod n))` and `⊤ : SimpleGraph (Fin n)`.
   - Complete-join isomorphism `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd` for odd `n`
     identifying `Group.primeCoprimeGraph (QuaternionGroup n)` with the join of
     `Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))` and `⊥ : SimpleGraph (Fin (2 * n))`.
4. **Substitution-join helpers for `(r, 1)`-graphs**:
   - Recognition that `H`-substitutions with `⊤` at vertex `0` and `⊥` elsewhere are
     `(r, 1)`-graphs, and explicit graph isomorphisms absorbing a joined `⊤` into the universal
     clique fiber `0` or appending a joined `⊥` as a new universal independent fiber at
     `Fin.last (r + 1)`.

## Main declarations

- `Nat.totient_eq_prod_primeFactors_pow_sub`, `Nat.totient_eq_prod_prime_pow_sub`.
- `Group.orderOf_multiplicative_ofAdd_zmod`, `Group.orderOf_multiplicative_zmod_pos`,
  `Group.orderOf_multiplicative_zmod_dvd`, `Group.ncard_orderSlice_multiplicative_zmod`,
  `Group.orderSlice_multiplicative_zmod_eq_empty_of_not_dvd`,
  `IsCyclic.ncard_orderSlice_eq_totient`,
  `Group.ncard_primeCoprimeDomSet_of_isCyclic`,
  `Group.ncard_primeCoprimeDomSet_multiplicative_zmod`,
  `Group.ncard_primeCoprimeNonDomSet_multiplicative_zmod`.
- `DihedralGroup.rotHom`, `DihedralGroup.rotHom_def`, `DihedralGroup.rotHom_ofAdd`,
  `DihedralGroup.rotHom_injective`, `DihedralGroup.range_rotHom`, `DihedralGroup.orderOf_r_eq`,
  `DihedralGroup.sr_mem_primeCoprimeDomSet`, `DihedralGroup.r_mem_primeCoprimeDomSet_iff`,
  `DihedralGroup.ncard_primeCoprimeDomSet`,
  `DihedralGroup.primeCoprimeGraphInduceRangeR`,
  `DihedralGroup.primeCoprimeGraphInduceRangeR_apply`,
  `DihedralGroup.primeCoprimeGraphInduceRangeR_symm_apply`,
  `DihedralGroup.primeCoprimeGraphJoinIso`, `DihedralGroup.primeCoprimeGraphJoinIso_r`,
  `DihedralGroup.primeCoprimeGraphJoinIso_sr`, `DihedralGroup.primeCoprimeGraphJoinIso_symm_inl`,
  `DihedralGroup.primeCoprimeGraphJoinIso_symm_inr`,
  `DihedralGroup.nonempty_primeCoprimeGraph_join_iso`.
- `QuaternionGroup.rotHom`, `QuaternionGroup.rotHom_def`, `QuaternionGroup.rotHom_ofAdd`,
  `QuaternionGroup.rotHom_injective`, `QuaternionGroup.range_rotHom`,
  `QuaternionGroup.orderOf_a_eq`, `QuaternionGroup.xa_notMem_primeCoprimeDomSet`,
  `QuaternionGroup.a_mem_primeCoprimeDomSet_iff`, `QuaternionGroup.ncard_primeCoprimeDomSet`,
  `QuaternionGroup.primeCoprimeGraphInduceRangeA`,
  `QuaternionGroup.primeCoprimeGraphInduceRangeA_apply`,
  `QuaternionGroup.primeCoprimeGraphInduceRangeA_symm_apply`,
  `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd`,
  `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd_a`,
  `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd_xa`,
  `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd_symm_inl`,
  `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd_symm_inr`,
  `QuaternionGroup.nonempty_primeCoprimeGraph_join_iso_of_odd`.
- `SimpleGraph.isKLGraph_subst_top_zero_bot`, `SimpleGraph.substTopZeroJoinTopIso`,
  `SimpleGraph.substTopZeroJoinBotIso`.

## Source correspondence

Corresponds to `arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`):
- Section 2 (`Preliminaries and Notation`):
  - `\label{th_numb-of-elem-cyclic-grp}`: `IsCyclic.ncard_orderSlice_eq_totient`,
    `Group.ncard_orderSlice_multiplicative_zmod`,
    `Group.orderSlice_multiplicative_zmod_eq_empty_of_not_dvd`.
  - `\label{th_euler-phi-formula}`: `Nat.totient_eq_prod_primeFactors_pow_sub`,
    `Nat.totient_eq_prod_prime_pow_sub`.
  - `\label{th_singletion-dominating-set}`: `Group.isUniversal_primeCoprimeGraph_iff`
    (established in `Papers.arxiv_2507_15993.PrimeCoprimeGraph`).
  - `\label{th_group-EPO-iff-complete}`:
    `Group.nonempty_primeCoprimeGraph_iso_top_iff_isEPOGroup`
    (established in `Papers.arxiv_2507_15993.PrimeCoprimeGraph`).
- Section 3 (`(k, 1)-graphs`) and Section 5 (`Clique Number`):
  - `\label{le_join-for-Dn}`: `DihedralGroup.primeCoprimeGraphJoinIso`,
    `DihedralGroup.nonempty_primeCoprimeGraph_join_iso`.
  - Supporting order-slice, dominating-set cardinality, subgroup-induction, odd-index dicyclic
    join, and `H`-join substitution lemmas used across Sections 3–6:
    `Group.ncard_primeCoprimeDomSet_of_isCyclic`,
    `Group.ncard_primeCoprimeDomSet_multiplicative_zmod`,
    `Group.ncard_primeCoprimeNonDomSet_multiplicative_zmod`,
    `DihedralGroup.ncard_primeCoprimeDomSet`,
    `DihedralGroup.primeCoprimeGraphInduceRangeR`,
    `QuaternionGroup.ncard_primeCoprimeDomSet`,
    `QuaternionGroup.primeCoprimeGraphInduceRangeA`,
    `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd`,
    `SimpleGraph.isKLGraph_subst_top_zero_bot`,
    `SimpleGraph.substTopZeroJoinTopIso`,
    `SimpleGraph.substTopZeroJoinBotIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_15993

/-! ### 1. Euler's Totient Product Formulas -/

namespace Nat

/-- Product formula for Euler's totient function over the distinct prime factors of a nonzero
natural number `n`:
`n.totient = ∏ p ∈ n.primeFactors, (p ^ n.factorization p - p ^ (n.factorization p - 1))`. -/
theorem totient_eq_prod_primeFactors_pow_sub {n : ℕ} (hn : n ≠ 0) :
    n.totient = ∏ p ∈ n.primeFactors, (p ^ n.factorization p - p ^ (n.factorization p - 1)) := by
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hk_pos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hk_pos]

/-- Product formula for Euler's totient function on a product `∏ i, p i ^ k i` of prime powers
with pairwise distinct primes `p i` and positive exponents `0 < k i`. -/
theorem totient_eq_prod_prime_pow_sub {t : ℕ} {p k : Fin t → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) (hk : ∀ i, 0 < k i) :
    (∏ i, p i ^ k i).totient = ∏ i, (p i ^ k i - p i ^ (k i - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hcop : (p 0 ^ k 0).Coprime (∏ j : Fin t, p j.succ ^ k j.succ) := by
      refine Finset.prod_induction _ (fun m ↦ (p 0 ^ k 0).Coprime m)
        (fun _ _ ↦ Nat.Coprime.mul_right) (Nat.coprime_one_right _) fun j _ ↦ ?_
      exact Nat.Coprime.pow (k 0) (k j.succ)
        ((Nat.coprime_primes (hp 0) (hp j.succ)).mpr fun h ↦
          Fin.succ_ne_zero j (hp_inj h.symm))
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow (hp 0) (hk 0),
      ih (p := fun j ↦ p j.succ) (k := fun j ↦ k j.succ) (hp_inj.comp (Fin.succ_injective t))
        (fun j ↦ hp j.succ) (fun j ↦ hk j.succ)]
    congr 1
    rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel (hk 0)]

end Nat

/-! ### 2. Element Orders, Order Slices, and Dominating-Set Counts in Cyclic Groups -/

namespace Group
open Papers.arxiv_2507_15993.Group

/-- In `Multiplicative (ZMod n)` with `n ≠ 0`, the multiplicative order of
`Multiplicative.ofAdd x` equals `n / n.gcd x.val`. -/
theorem orderOf_multiplicative_ofAdd_zmod {n : ℕ} [NeZero n] (x : ZMod n) :
    orderOf (Multiplicative.ofAdd x) = n / n.gcd x.val := by
  conv_lhs =>
    rw [orderOf_ofAdd_eq_addOrderOf, ← ZMod.natCast_zmod_val x,
      ZMod.addOrderOf_coe x.val (NeZero.ne n)]

/-- Every element of `Multiplicative (ZMod n)` (`n ≠ 0`) has positive order. -/
theorem orderOf_multiplicative_zmod_pos {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    0 < orderOf g :=
  orderOf_pos g

/-- The order of every element of `Multiplicative (ZMod n)` (`n ≠ 0`) divides `n`. -/
theorem orderOf_multiplicative_zmod_dvd {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    orderOf g ∣ n := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [orderOf_multiplicative_ofAdd_zmod]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n x.val)

/-- For every positive divisor `d` of `n` (`n ≠ 0`), the number of elements of order `d` in
`Multiplicative (ZMod n)` equals `d.totient`. -/
theorem ncard_orderSlice_multiplicative_zmod {n d : ℕ} [NeZero n]
    (hd_pos : 0 < d) (hd : d ∣ n) :
    {g : Multiplicative (ZMod n) | orderOf g = d}.ncard = d.totient := by
  have hn_pos : 0 < n := NeZero.pos n
  have hbij : Set.BijOn (fun x : Multiplicative (ZMod n) ↦ (Multiplicative.toAdd x).val)
      {g : Multiplicative (ZMod n) | orderOf g = d}
      (↑(Finset.filter (fun k ↦ n.gcd k = n / d) (Finset.range n)) : Set ℕ) := by
    refine ⟨fun g hg ↦ ?_, fun g₁ _ g₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · change orderOf g = d at hg
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
      rw [orderOf_multiplicative_ofAdd_zmod] at hg
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, toAdd_ofAdd]
      refine ⟨ZMod.val_lt x, ?_⟩
      have hmul : n.gcd x.val * d = n := by
        rw [← hg]
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n x.val)
      calc
        n.gcd x.val = (d * n.gcd x.val) / d := (Nat.mul_div_right _ hd_pos).symm
        _ = n / d := by rw [mul_comm, hmul]
    · exact Multiplicative.toAdd.injective (ZMod.val_injective n heq)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨Multiplicative.ofAdd (k : ZMod n), ?_, ?_⟩
      · change orderOf (Multiplicative.ofAdd (k : ZMod n)) = d
        rw [orderOf_multiplicative_ofAdd_zmod, ZMod.val_natCast_of_lt hk.1, hk.2]
        exact Nat.div_div_self hd hn_pos.ne'
      · simp [ZMod.val_natCast_of_lt hk.1]
  rw [hbij.ncard_eq, Set.ncard_coe_finset, ← Nat.totient_div_of_dvd (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hn_pos.ne']

/-- When `d` does not divide `n`, the exact-order slice
`{g : Multiplicative (ZMod n) | orderOf g = d}` is empty. -/
theorem orderSlice_multiplicative_zmod_eq_empty_of_not_dvd {n d : ℕ} (hd : ¬ d ∣ n) :
    {g : Multiplicative (ZMod n) | orderOf g = d} = ∅ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact False.elim (hd (dvd_zero d))
  · have : NeZero n := ⟨hn⟩
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hd (orderOf_multiplicative_zmod_dvd g)

end Group

namespace IsCyclic
open _root_.IsCyclic

/-- In any finite cyclic group `G`, for every positive divisor `d` of `Nat.card G`, the number of
elements of order `d` equals `d.totient`. -/
theorem ncard_orderSlice_eq_totient {G : Type*} [Group G] [IsCyclic G] [Finite G] {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Nat.card G) :
    {g : G | orderOf g = d}.ncard = d.totient := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) :=
    (zmodMulEquivOfGenerator hgen rfl).symm
  have himg : e '' {g : G | orderOf g = d} =
      {x : Multiplicative (ZMod (Nat.card G)) | orderOf x = d} := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      simpa [e.orderOf_eq] using hg
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simpa [e.symm.orderOf_eq] using hx
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  exact Group.ncard_orderSlice_multiplicative_zmod hd_pos hd

end IsCyclic

namespace Group
open Papers.arxiv_2507_15993.Group

/-- In any finite cyclic group `G`, the cardinality of the dominating set
`Group.primeCoprimeDomSet G` equals `1 + ∑ p ∈ (Nat.card G).primeFactors, (p - 1)`. -/
theorem ncard_primeCoprimeDomSet_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G] :
    (primeCoprimeDomSet G).ncard = 1 + ∑ p ∈ (Nat.card G).primeFactors, (p - 1) := by
  let _ := Fintype.ofFinite G
  classical
  have hc_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have htoFinset : (primeCoprimeDomSet G).toFinset =
      ({(1 : G)} : Finset G) ∪
        (Nat.card G).primeFactors.biUnion (fun p ↦ {g : G | orderOf g = p}.toFinset) := by
    ext g
    simp only [Set.mem_toFinset, mem_primeCoprimeDomSet_iff, orderOf_eq_one_iff, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Set.mem_ofPred_eq]
    refine or_congr_right ⟨fun hp ↦ ⟨orderOf g, ?_, rfl⟩, fun ⟨p, hp, hord⟩ ↦ hord ▸
      Nat.prime_of_mem_primeFactors hp⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, orderOf_dvd_natCard g, hc_ne⟩
  have hdisj_one : Disjoint ({(1 : G)} : Finset G)
      ((Nat.card G).primeFactors.biUnion (fun p ↦ {g : G | orderOf g = p}.toFinset)) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_ofPred_eq, orderOf_one, not_exists]
    rintro p ⟨hp, h1⟩
    exact (Nat.prime_of_mem_primeFactors hp).ne_one h1.symm
  have hdisj_primes : ((Nat.card G).primeFactors : Set ℕ).PairwiseDisjoint
      (fun p ↦ {g : G | orderOf g = p}.toFinset) := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne ?_
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hg₁ hg₂
    exact hg₁.symm.trans hg₂
  rw [Set.ncard_eq_toFinset_card', htoFinset, Finset.card_union_of_disjoint hdisj_one,
    Finset.card_singleton, Finset.card_biUnion hdisj_primes]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp
  rw [← Set.ncard_eq_toFinset_card', IsCyclic.ncard_orderSlice_eq_totient hp_prime.pos hp_dvd,
    Nat.totient_prime hp_prime]

/-- For `n ≠ 0`, the cardinality of `Group.primeCoprimeDomSet (Multiplicative (ZMod n))` equals
`1 + ∑ p ∈ n.primeFactors, (p - 1)`. -/
theorem ncard_primeCoprimeDomSet_multiplicative_zmod (n : ℕ) [NeZero n] :
    (primeCoprimeDomSet (Multiplicative (ZMod n))).ncard =
      1 + ∑ p ∈ n.primeFactors, (p - 1) := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), Nat.card_zmod]
  simpa [hcard] using ncard_primeCoprimeDomSet_of_isCyclic (G := Multiplicative (ZMod n))

/-- For `n ≠ 0`, the cardinality of `Group.primeCoprimeNonDomSet (Multiplicative (ZMod n))` equals
`n - (1 + ∑ p ∈ n.primeFactors, (p - 1))`. -/
theorem ncard_primeCoprimeNonDomSet_multiplicative_zmod (n : ℕ) [NeZero n] :
    (primeCoprimeNonDomSet (Multiplicative (ZMod n))).ncard =
      n - (1 + ∑ p ∈ n.primeFactors, (p - 1)) := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), Nat.card_zmod]
  rw [primeCoprimeNonDomSet_def, Set.ncard_compl, hcard,
    ncard_primeCoprimeDomSet_multiplicative_zmod]

end Group

/-! ### 3. Dihedral Groups: Rotation Homomorphism, Dominating Set, and Join Decomposition -/

namespace DihedralGroup
open _root_.DihedralGroup

/-- Canonical group homomorphism `Multiplicative (ZMod n) →* DihedralGroup n` sending
`Multiplicative.ofAdd i` to the rotation `DihedralGroup.r i`. -/
def rotHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun x := r (Multiplicative.toAdd x)
  map_one' := r_zero
  map_mul' x y := (r_mul_r (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm

/-- Definitional expansion of `DihedralGroup.rotHom`. -/
theorem rotHom_def (n : ℕ) :
    rotHom n =
      { toFun := fun x ↦ r (Multiplicative.toAdd x)
        map_one' := r_zero
        map_mul' := fun x y ↦
          (r_mul_r (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm } :=
  rfl

/-- Evaluation of `DihedralGroup.rotHom` on `Multiplicative.ofAdd i`. -/
@[simp, grind =]
theorem rotHom_ofAdd (n : ℕ) (i : ZMod n) :
    rotHom n (Multiplicative.ofAdd i) = r i :=
  rfl

/-- `DihedralGroup.rotHom n` is injective for every `n : ℕ`. -/
theorem rotHom_injective (n : ℕ) : Function.Injective (rotHom n) := fun _ _ h ↦
  Multiplicative.toAdd.injective (r.inj h)

/-- The range of `DihedralGroup.rotHom n` coincides with `Set.range DihedralGroup.r`. -/
theorem range_rotHom (n : ℕ) : Set.range (rotHom n) = Set.range (r (n := n)) := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Multiplicative.toAdd x, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd i, rfl⟩

/-- The order of the rotation `DihedralGroup.r i` equals the order of `Multiplicative.ofAdd i` in
`Multiplicative (ZMod n)`. -/
theorem orderOf_r_eq (n : ℕ) (i : ZMod n) :
    orderOf (r i) = orderOf (Multiplicative.ofAdd i) := by
  rw [← rotHom_ofAdd n i, orderOf_injective (rotHom n) (rotHom_injective n)]

/-- Every reflection `DihedralGroup.sr i` belongs to
`Group.primeCoprimeDomSet (DihedralGroup n)`. -/
theorem sr_mem_primeCoprimeDomSet (n : ℕ) (i : ZMod n) :
    sr i ∈ Group.primeCoprimeDomSet (DihedralGroup n) := by
  rw [Group.mem_primeCoprimeDomSet_iff, orderOf_sr]
  exact Or.inr Nat.prime_two

/-- A rotation `DihedralGroup.r i` belongs to `Group.primeCoprimeDomSet (DihedralGroup n)` if and
only if `Multiplicative.ofAdd i` belongs to
`Group.primeCoprimeDomSet (Multiplicative (ZMod n))`. -/
theorem r_mem_primeCoprimeDomSet_iff (n : ℕ) (i : ZMod n) :
    r i ∈ Group.primeCoprimeDomSet (DihedralGroup n) ↔
      Multiplicative.ofAdd i ∈ Group.primeCoprimeDomSet (Multiplicative (ZMod n)) := by
  simp [Group.mem_primeCoprimeDomSet_iff, orderOf_r_eq]

/-- For `n ≠ 0`, the cardinality of `Group.primeCoprimeDomSet (DihedralGroup n)` equals
`n + (1 + ∑ p ∈ n.primeFactors, (p - 1))`. -/
theorem ncard_primeCoprimeDomSet (n : ℕ) [NeZero n] :
    (Group.primeCoprimeDomSet (DihedralGroup n)).ncard =
      n + (1 + ∑ p ∈ n.primeFactors, (p - 1)) := by
  have hdecomp : Group.primeCoprimeDomSet (DihedralGroup n) =
      Set.range (sr (n := n)) ∪
        rotHom n '' Group.primeCoprimeDomSet (Multiplicative (ZMod n)) := by
    ext g
    rcases g with i | i
    · simp only [r_mem_primeCoprimeDomSet_iff, Set.mem_union, Set.mem_range, reduceCtorEq,
        exists_false, false_or, Set.mem_image]
      refine ⟨fun hi ↦ ⟨Multiplicative.ofAdd i, hi, rfl⟩, ?_⟩
      rintro ⟨x, hx, heq⟩
      obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
      cases r.inj heq
      exact hx
    · simp only [sr_mem_primeCoprimeDomSet, Set.mem_union, Set.mem_range, exists_apply_eq_apply,
        true_or]
  have hdisj : Disjoint (Set.range (sr (n := n)))
      (rotHom n '' Group.primeCoprimeDomSet (Multiplicative (ZMod n))) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨x, _, heq⟩
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
    cases heq
  have hsr_card : (Set.range (sr (n := n))).ncard = n := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ sr.inj h), Nat.card_zmod]
  rw [hdecomp, Set.ncard_union_eq hdisj, hsr_card,
    Set.ncard_image_of_injective _ (rotHom_injective n),
    Group.ncard_primeCoprimeDomSet_multiplicative_zmod]

/-- Canonical graph isomorphism between the subgraph of `Group.primeCoprimeGraph (DihedralGroup n)`
induced on the rotation set `Set.range DihedralGroup.r` and
`Group.primeCoprimeGraph (Multiplicative (ZMod n))`. -/
def primeCoprimeGraphInduceRangeR (n : ℕ) :
    (Group.primeCoprimeGraph (DihedralGroup n)).induce (Set.range (r (n := n))) ≃g
      Group.primeCoprimeGraph (Multiplicative (ZMod n)) where
  toFun x := match x.1, x.2 with
    | r i, _ => Multiplicative.ofAdd i
    | sr _, h => False.elim (by rcases h with ⟨_, hj⟩; cases hj)
  invFun y := ⟨rotHom n y, Multiplicative.toAdd y, rfl⟩
  left_inv := by
    rintro ⟨x, hi⟩
    rcases x with i | i
    · rfl
    · rcases hi with ⟨_, hj⟩; cases hj
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨x, hi⟩ ⟨y, hj⟩
    rcases x with i | i <;> rcases y with j | j
    · change (Group.primeCoprimeGraph _).Adj
          (Multiplicative.ofAdd i) (Multiplicative.ofAdd j) ↔
        (Group.primeCoprimeGraph _).Adj (r i) (r j)
      simp only [Group.primeCoprimeGraph_adj, ne_eq,
        Multiplicative.ofAdd.injective.eq_iff, r.injEq, orderOf_r_eq]
    · rcases hj with ⟨_, h⟩; cases h
    · rcases hi with ⟨_, h⟩; cases h
    · rcases hi with ⟨_, h⟩; cases h

/-- Forward evaluation of `DihedralGroup.primeCoprimeGraphInduceRangeR` on a rotation `r i`. -/
@[simp]
theorem primeCoprimeGraphInduceRangeR_apply (n : ℕ) (i : ZMod n)
    (hi : r i ∈ Set.range (r (n := n))) :
    primeCoprimeGraphInduceRangeR n ⟨r i, hi⟩ = Multiplicative.ofAdd i :=
  rfl

/-- Inverse evaluation of `DihedralGroup.primeCoprimeGraphInduceRangeR`. -/
@[simp]
theorem primeCoprimeGraphInduceRangeR_symm_apply (n : ℕ) (x : Multiplicative (ZMod n)) :
    (primeCoprimeGraphInduceRangeR n).symm x = ⟨rotHom n x, Multiplicative.toAdd x, rfl⟩ :=
  rfl

/-- Complete-join decomposition of `Group.primeCoprimeGraph (DihedralGroup n)` (`n ≠ 0`):
rotations `r i` map to `Sum.inl (Multiplicative.ofAdd i)` in
`Group.primeCoprimeGraph (Multiplicative (ZMod n))` and reflections `sr i` map to
`Sum.inr ((ZMod.finEquiv n).symm i)` in `⊤ : SimpleGraph (Fin n)`. -/
def primeCoprimeGraphJoinIso (n : ℕ) [NeZero n] :
    Group.primeCoprimeGraph (DihedralGroup n) ≃g
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).join
        (⊤ : SimpleGraph (Fin n)) where
  toFun
    | r i => Sum.inl (Multiplicative.ofAdd i)
    | sr i => Sum.inr ((ZMod.finEquiv n).symm i)
  invFun
    | Sum.inl x => rotHom n x
    | Sum.inr j => sr (ZMod.finEquiv n j)
  left_inv
    | r _ => rfl
    | sr i => congrArg sr ((ZMod.finEquiv n).apply_symm_apply i)
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr j => congrArg Sum.inr ((ZMod.finEquiv n).symm_apply_apply j)
  map_rel_iff' {u v} := by
    rcases u with i | i <;> rcases v with j | j
    · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inl, Group.primeCoprimeGraph_adj,
        ne_eq, Multiplicative.ofAdd.injective.eq_iff, r.injEq, orderOf_r_eq]
    · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inl_inr, true_iff]
      exact ((Group.isUniversal_primeCoprimeGraph_iff (sr j)).mpr
        (sr_mem_primeCoprimeDomSet n j) (by simp)).symm
    · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inr_inl, true_iff]
      exact (Group.isUniversal_primeCoprimeGraph_iff (sr i)).mpr
        (sr_mem_primeCoprimeDomSet n i) (by simp)
    · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inr, SimpleGraph.top_adj, ne_eq,
        (ZMod.finEquiv n).symm.injective.eq_iff, Group.primeCoprimeGraph_adj, sr.injEq,
        orderOf_sr, Nat.gcd_self]
      exact ⟨fun hne ↦ ⟨hne, Or.inr Nat.prime_two⟩, And.left⟩

/-- Evaluation of `DihedralGroup.primeCoprimeGraphJoinIso` on a rotation `r i`. -/
@[simp]
theorem primeCoprimeGraphJoinIso_r (n : ℕ) [NeZero n] (i : ZMod n) :
    primeCoprimeGraphJoinIso n (r i) = Sum.inl (Multiplicative.ofAdd i) :=
  rfl

/-- Evaluation of `DihedralGroup.primeCoprimeGraphJoinIso` on a reflection `sr i`. -/
@[simp]
theorem primeCoprimeGraphJoinIso_sr (n : ℕ) [NeZero n] (i : ZMod n) :
    primeCoprimeGraphJoinIso n (sr i) = Sum.inr ((ZMod.finEquiv n).symm i) :=
  rfl

/-- Inverse evaluation of `DihedralGroup.primeCoprimeGraphJoinIso` on `Sum.inl x`. -/
@[simp]
theorem primeCoprimeGraphJoinIso_symm_inl (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) :
    (primeCoprimeGraphJoinIso n).symm (Sum.inl x) = rotHom n x :=
  rfl

/-- Inverse evaluation of `DihedralGroup.primeCoprimeGraphJoinIso` on `Sum.inr j`. -/
@[simp]
theorem primeCoprimeGraphJoinIso_symm_inr (n : ℕ) [NeZero n] (j : Fin n) :
    (primeCoprimeGraphJoinIso n).symm (Sum.inr j) = sr (ZMod.finEquiv n j) :=
  rfl

/-- For `n ≠ 0`, `Group.primeCoprimeGraph (DihedralGroup n)` is isomorphic to the complete join of
`Group.primeCoprimeGraph (Multiplicative (ZMod n))` and `⊤ : SimpleGraph (Fin n)`. -/
theorem nonempty_primeCoprimeGraph_join_iso (n : ℕ) [NeZero n] :
    Nonempty (Group.primeCoprimeGraph (DihedralGroup n) ≃g
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).join (⊤ : SimpleGraph (Fin n))) :=
  ⟨primeCoprimeGraphJoinIso n⟩

end DihedralGroup

/-! ### 4. Generalized Quaternion Groups: Rotation Homomorphism, Dominating Set, and Odd Join -/

namespace QuaternionGroup
open _root_.QuaternionGroup

/-- Canonical group homomorphism `Multiplicative (ZMod (2 * n)) →* QuaternionGroup n` sending
`Multiplicative.ofAdd i` to `QuaternionGroup.a i`. -/
def rotHom (n : ℕ) : Multiplicative (ZMod (2 * n)) →* QuaternionGroup n where
  toFun x := a (Multiplicative.toAdd x)
  map_one' := a_zero
  map_mul' x y := (a_mul_a (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm

/-- Definitional expansion of `QuaternionGroup.rotHom`. -/
theorem rotHom_def (n : ℕ) :
    rotHom n =
      { toFun := fun x ↦ a (Multiplicative.toAdd x)
        map_one' := a_zero
        map_mul' := fun x y ↦
          (a_mul_a (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm } :=
  rfl

/-- Evaluation of `QuaternionGroup.rotHom` on `Multiplicative.ofAdd i`. -/
@[simp, grind =]
theorem rotHom_ofAdd (n : ℕ) (i : ZMod (2 * n)) :
    rotHom n (Multiplicative.ofAdd i) = a i :=
  rfl

/-- `QuaternionGroup.rotHom n` is injective for every `n : ℕ`. -/
theorem rotHom_injective (n : ℕ) : Function.Injective (rotHom n) := fun _ _ h ↦
  Multiplicative.toAdd.injective (a.inj h)

/-- The range of `QuaternionGroup.rotHom n` coincides with `Set.range QuaternionGroup.a`. -/
theorem range_rotHom (n : ℕ) : Set.range (rotHom n) = Set.range (a (n := n)) := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Multiplicative.toAdd x, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd i, rfl⟩

/-- The order of `QuaternionGroup.a i` equals the order of `Multiplicative.ofAdd i` in
`Multiplicative (ZMod (2 * n))`. -/
theorem orderOf_a_eq (n : ℕ) (i : ZMod (2 * n)) :
    orderOf (a i) = orderOf (Multiplicative.ofAdd i) := by
  rw [← rotHom_ofAdd n i, orderOf_injective (rotHom n) (rotHom_injective n)]

/-- For `n ≠ 0`, no element `QuaternionGroup.xa i` belongs to
`Group.primeCoprimeDomSet (QuaternionGroup n)`, since `orderOf (xa i) = 4`. -/
theorem xa_notMem_primeCoprimeDomSet (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    xa i ∉ Group.primeCoprimeDomSet (QuaternionGroup n) := by
  rw [Group.mem_primeCoprimeDomSet_iff, orderOf_xa]
  decide

/-- An element `QuaternionGroup.a i` belongs to `Group.primeCoprimeDomSet (QuaternionGroup n)` if
and only if `Multiplicative.ofAdd i` belongs to
`Group.primeCoprimeDomSet (Multiplicative (ZMod (2 * n)))`. -/
theorem a_mem_primeCoprimeDomSet_iff (n : ℕ) (i : ZMod (2 * n)) :
    a i ∈ Group.primeCoprimeDomSet (QuaternionGroup n) ↔
      Multiplicative.ofAdd i ∈ Group.primeCoprimeDomSet (Multiplicative (ZMod (2 * n))) := by
  simp [Group.mem_primeCoprimeDomSet_iff, orderOf_a_eq]

/-- For `n ≠ 0`, the cardinality of `Group.primeCoprimeDomSet (QuaternionGroup n)` equals
`1 + ∑ p ∈ (2 * n).primeFactors, (p - 1)`. -/
theorem ncard_primeCoprimeDomSet (n : ℕ) [NeZero n] :
    (Group.primeCoprimeDomSet (QuaternionGroup n)).ncard =
      1 + ∑ p ∈ (2 * n).primeFactors, (p - 1) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have himg : Group.primeCoprimeDomSet (QuaternionGroup n) =
      rotHom n '' Group.primeCoprimeDomSet (Multiplicative (ZMod (2 * n))) := by
    ext g
    rcases g with i | i
    · simp only [a_mem_primeCoprimeDomSet_iff, Set.mem_image]
      refine ⟨fun hi ↦ ⟨Multiplicative.ofAdd i, hi, rfl⟩, ?_⟩
      rintro ⟨x, hx, heq⟩
      obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
      cases a.inj heq
      exact hx
    · simp only [xa_notMem_primeCoprimeDomSet, Set.mem_image, false_iff, not_exists]
      rintro x ⟨_, heq⟩
      obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
      cases heq
  rw [himg, Set.ncard_image_of_injective _ (rotHom_injective n),
    Group.ncard_primeCoprimeDomSet_multiplicative_zmod]

/-- Canonical graph isomorphism between the subgraph of
`Group.primeCoprimeGraph (QuaternionGroup n)` induced on `Set.range QuaternionGroup.a` and
`Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))`. -/
def primeCoprimeGraphInduceRangeA (n : ℕ) :
    (Group.primeCoprimeGraph (QuaternionGroup n)).induce (Set.range (a (n := n))) ≃g
      Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n))) where
  toFun x := match x.1, x.2 with
    | a i, _ => Multiplicative.ofAdd i
    | xa _, h => False.elim (by rcases h with ⟨_, hj⟩; cases hj)
  invFun y := ⟨rotHom n y, Multiplicative.toAdd y, rfl⟩
  left_inv := by
    rintro ⟨x, hi⟩
    rcases x with i | i
    · rfl
    · rcases hi with ⟨_, hj⟩; cases hj
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨x, hi⟩ ⟨y, hj⟩
    rcases x with i | i <;> rcases y with j | j
    · change (Group.primeCoprimeGraph _).Adj
          (Multiplicative.ofAdd i) (Multiplicative.ofAdd j) ↔
        (Group.primeCoprimeGraph _).Adj (a i) (a j)
      simp only [Group.primeCoprimeGraph_adj, ne_eq,
        Multiplicative.ofAdd.injective.eq_iff, a.injEq, orderOf_a_eq]
    · rcases hj with ⟨_, h⟩; cases h
    · rcases hi with ⟨_, h⟩; cases h
    · rcases hi with ⟨_, h⟩; cases h

/-- Forward evaluation of `QuaternionGroup.primeCoprimeGraphInduceRangeA` on `a i`. -/
@[simp]
theorem primeCoprimeGraphInduceRangeA_apply (n : ℕ) (i : ZMod (2 * n))
    (hi : a i ∈ Set.range (a (n := n))) :
    primeCoprimeGraphInduceRangeA n ⟨a i, hi⟩ = Multiplicative.ofAdd i :=
  rfl

/-- Inverse evaluation of `QuaternionGroup.primeCoprimeGraphInduceRangeA`. -/
@[simp]
theorem primeCoprimeGraphInduceRangeA_symm_apply (n : ℕ)
    (x : Multiplicative (ZMod (2 * n))) :
    (primeCoprimeGraphInduceRangeA n).symm x = ⟨rotHom n x, Multiplicative.toAdd x, rfl⟩ :=
  rfl

private lemma gcd_orderOf_a_four_eq_one_or_prime_of_odd {n : ℕ} (hn : Odd n)
    (i : ZMod (2 * n)) :
    Nat.gcd (orderOf (a i)) 4 = 1 ∨ Nat.Prime (Nat.gcd (orderOf (a i)) 4) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero hn.pos.ne'⟩
  have hdvd_2n : orderOf (a i) ∣ 2 * n := by
    rw [orderOf_a_eq]
    exact Group.orderOf_multiplicative_zmod_dvd (Multiplicative.ofAdd i)
  have hnot_four : ¬ 4 ∣ orderOf (a i) := by
    intro h4
    have h4_2n : 2 * 2 ∣ 2 * n := h4.trans hdvd_2n
    exact hn.not_two_dvd_nat ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h4_2n)
  set g := Nat.gcd (orderOf (a i)) 4
  have hdvd_ord : g ∣ orderOf (a i) := Nat.gcd_dvd_left (orderOf (a i)) 4
  have hdvd_four : g ∣ 4 := Nat.gcd_dvd_right (orderOf (a i)) 4
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right (orderOf (a i)) (by decide)
  have hle : g ≤ 4 := Nat.le_of_dvd (by decide) hdvd_four
  interval_cases g
  · exact Or.inl rfl
  · exact Or.inr Nat.prime_two
  · exact False.elim ((by decide : ¬ 3 ∣ 4) hdvd_four)
  · exact False.elim (hnot_four hdvd_ord)

/-- Complete-join decomposition of `Group.primeCoprimeGraph (QuaternionGroup n)` when `n` is odd:
elements `a i` map to `Sum.inl (Multiplicative.ofAdd i)` in
`Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))` and elements `xa i` (all of order `4`,
whose gcd with any divisor of `2 * n` is `1` or `2`) map to `Sum.inr ⟨i.val, _⟩` in the edgeless
graph `⊥ : SimpleGraph (Fin (2 * n))`. -/
def primeCoprimeGraphJoinIsoOfOdd {n : ℕ} (hn : Odd n) :
    Group.primeCoprimeGraph (QuaternionGroup n) ≃g
      (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join
        (⊥ : SimpleGraph (Fin (2 * n))) :=
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hne2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero hn.pos.ne'⟩
  { toFun
      | a i => Sum.inl (Multiplicative.ofAdd i)
      | xa i => Sum.inr ⟨i.val, @ZMod.val_lt (2 * n) hne2n i⟩
    invFun
      | Sum.inl x => rotHom n x
      | Sum.inr j => xa j.val
    left_inv
      | a _ => rfl
      | xa i => congrArg xa (@ZMod.natCast_zmod_val (2 * n) hne2n i)
    right_inv
      | Sum.inl _ => rfl
      | Sum.inr j => congrArg Sum.inr (Fin.ext (ZMod.val_natCast_of_lt j.isLt))
    map_rel_iff' {u v} := by
      rcases u with i | i <;> rcases v with j | j
      · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inl, Group.primeCoprimeGraph_adj,
          ne_eq, Multiplicative.ofAdd.injective.eq_iff, a.injEq, orderOf_a_eq]
      · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inl_inr,
          Group.primeCoprimeGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, orderOf_xa,
          true_and, true_iff]
        exact gcd_orderOf_a_four_eq_one_or_prime_of_odd hn i
      · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inr_inl,
          Group.primeCoprimeGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, orderOf_xa,
          Nat.gcd_comm 4, true_and, true_iff]
        exact gcd_orderOf_a_four_eq_one_or_prime_of_odd hn j
      · simp only [Equiv.coe_fn_mk, SimpleGraph.join_adj_inr, SimpleGraph.bot_adj,
          Group.primeCoprimeGraph_adj, orderOf_xa, Nat.gcd_self, false_iff, not_and]
        intro _
        decide }

/-- Evaluation of `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd` on `a i`. -/
@[simp]
theorem primeCoprimeGraphJoinIsoOfOdd_a {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    primeCoprimeGraphJoinIsoOfOdd hn (a i) = Sum.inl (Multiplicative.ofAdd i) :=
  rfl

/-- Evaluation of `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd` on `xa i`. -/
@[simp]
theorem primeCoprimeGraphJoinIsoOfOdd_xa {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    primeCoprimeGraphJoinIsoOfOdd hn (xa i) =
      Sum.inr ⟨i.val, @ZMod.val_lt (2 * n) ⟨mul_ne_zero two_ne_zero hn.pos.ne'⟩ i⟩ :=
  rfl

/-- Inverse evaluation of `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd` on `Sum.inl x`. -/
@[simp]
theorem primeCoprimeGraphJoinIsoOfOdd_symm_inl {n : ℕ} (hn : Odd n)
    (x : Multiplicative (ZMod (2 * n))) :
    (primeCoprimeGraphJoinIsoOfOdd hn).symm (Sum.inl x) = rotHom n x :=
  rfl

/-- Inverse evaluation of `QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd` on `Sum.inr j`. -/
@[simp]
theorem primeCoprimeGraphJoinIsoOfOdd_symm_inr {n : ℕ} (hn : Odd n) (j : Fin (2 * n)) :
    (primeCoprimeGraphJoinIsoOfOdd hn).symm (Sum.inr j) = xa j.val :=
  rfl

/-- When `n` is odd, `Group.primeCoprimeGraph (QuaternionGroup n)` is isomorphic to the complete
join of `Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))` and
`⊥ : SimpleGraph (Fin (2 * n))`. -/
theorem nonempty_primeCoprimeGraph_join_iso_of_odd {n : ℕ} (hn : Odd n) :
    Nonempty (Group.primeCoprimeGraph (QuaternionGroup n) ≃g
      (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join
        (⊥ : SimpleGraph (Fin (2 * n)))) :=
  ⟨primeCoprimeGraphJoinIsoOfOdd hn⟩

end QuaternionGroup

/-! ### 5. Combinatorial Substitution-Join Helpers for `(r, 1)`-Graphs -/

namespace SimpleGraph
open _root_.SimpleGraph

/-- Any graph substitution `H.subst Γ` on `Fin (r + 1)` with positive fiber sizes `0 < ns i`,
complete `0`-th fiber `⊤`, and edgeless remaining fibers `⊥` (`i ≠ 0`) is an `(r, 1)`-graph. -/
theorem isKLGraph_subst_top_zero_bot {r : ℕ} (H : SimpleGraph (Fin (r + 1)))
    {ns : Fin (r + 1) → ℕ} (hns : ∀ i, 0 < ns i) :
    (H.subst (fun i : Fin (r + 1) ↦
      if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
      else (⊥ : SimpleGraph (Fin (ns i))))).IsKLGraph r 1 := by
  have hV : ∀ i : Fin (r + 1), Nonempty (Fin (ns i)) :=
    fun i ↦ Fin.pos_iff_nonempty.mp (hns i)
  let ind : Finset (Fin (r + 1)) := Finset.univ.erase 0
  have hk : ind.card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, Nat.add_sub_cancel]
  have hcompl : Finset.univ \ ind = ({0} : Finset (Fin (r + 1))) := by
    ext i
    simp [ind]
  have hℓ : (Finset.univ \ ind).card = 1 := by
    rw [hcompl, Finset.card_singleton]
  refine isKLGraph_subst_of_finset H _ hV ind hk hℓ (Nat.succ_pos r) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [hi0]
  · have hj0 : j = 0 := by simpa [ind] using hj
    simp [hj0]

private lemma isUniversal_subst_top_zero_of_isUniversal {r : ℕ}
    {H : SimpleGraph (Fin (r + 1))} (h0_univ : H.IsUniversal 0)
    (ns : Fin (r + 1) → ℕ) (x : Fin (ns 0)) :
    (H.subst (fun i : Fin (r + 1) ↦
      if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
      else (⊥ : SimpleGraph (Fin (ns i))))).IsUniversal ⟨0, x⟩ := by
  rintro ⟨i, y⟩ hne
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [subst_adj_mk_same]
    simp only [↓reduceIte, top_adj]
    exact fun hxy ↦ hne (congrArg (Sigma.mk 0) hxy)
  · rw [subst_adj_mk_of_ne hi0.symm]
    exact h0_univ hi0.symm

/-- Joining `⊤ : SimpleGraph (Fin n)` to an `H`-substitution whose `0`-th vertex is universal in
`H` and carries a complete fiber `⊤` (with edgeless fibers `⊥` elsewhere) is isomorphic to the
`H`-substitution obtained by enlarging the `0`-th clique fiber from `ns 0` to `ns' 0 = n + ns 0`
while keeping all successor fibers `ns' j.succ = ns j.succ`. -/
def substTopZeroJoinTopIso {r n : ℕ} (H : SimpleGraph (Fin (r + 1))) (h0_univ : H.IsUniversal 0)
    {ns ns' : Fin (r + 1) → ℕ} (h0 : ns' 0 = n + ns 0)
    (hsucc : ∀ j : Fin r, ns' j.succ = ns j.succ) :
    ((H.subst (fun i : Fin (r + 1) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))).join (⊤ : SimpleGraph (Fin n))) ≃g
      H.subst (fun i : Fin (r + 1) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
        else (⊥ : SimpleGraph (Fin (ns' i)))) :=
  let eqv : (Σ i : Fin (r + 1), Fin (ns i)) ⊕ Fin n ≃ Σ i : Fin (r + 1), Fin (ns' i) :=
    { toFun
        | Sum.inr y => ⟨0, Fin.cast h0.symm (finSumFinEquiv (Sum.inl y))⟩
        | Sum.inl ⟨i, x⟩ =>
          Fin.cases
            (motive := fun i ↦ Fin (ns i) → Σ k : Fin (r + 1), Fin (ns' k))
            (fun x₀ ↦ ⟨0, Fin.cast h0.symm (finSumFinEquiv (Sum.inr x₀))⟩)
            (fun j xⱼ ↦ ⟨j.succ, Fin.cast (hsucc j).symm xⱼ⟩)
            i x
      invFun := fun ⟨k, z⟩ ↦
        Fin.cases
          (motive := fun k ↦ Fin (ns' k) → (Σ i : Fin (r + 1), Fin (ns i)) ⊕ Fin n)
          (fun z₀ ↦ (finSumFinEquiv.symm (Fin.cast h0 z₀)).elim Sum.inr
            (fun x₀ ↦ Sum.inl ⟨0, x₀⟩))
          (fun j zⱼ ↦ Sum.inl ⟨j.succ, Fin.cast (hsucc j) zⱼ⟩)
          k z
      left_inv := by
        rintro (⟨i, x⟩ | y)
        · induction i using Fin.cases with
          | zero => simp
          | succ j => simp
        · simp
      right_inv := by
        rintro ⟨k, z⟩
        induction k using Fin.cases with
        | zero =>
          dsimp only [Fin.cases_zero]
          rcases h : finSumFinEquiv.symm (Fin.cast h0 z) with y | x₀
          · have hz : finSumFinEquiv (Sum.inl y) = Fin.cast h0 z :=
              finSumFinEquiv.eq_symm_apply.mp h.symm
            dsimp only [Sum.elim_inl]
            rw [hz, Fin.cast_cast, Fin.cast_eq_self]
          · have hz : finSumFinEquiv (Sum.inr x₀) = Fin.cast h0 z :=
              finSumFinEquiv.eq_symm_apply.mp h.symm
            dsimp only [Sum.elim_inr, Fin.cases_zero]
            rw [hz, Fin.cast_cast, Fin.cast_eq_self]
        | succ j => simp }
  { toEquiv := eqv
    map_rel_iff' {u v} := by
      rcases eq_or_ne u v with rfl | huv
      · simp
      have heqv_ne : eqv u ≠ eqv v := eqv.injective.ne huv
      rcases u with ⟨i₁, x₁⟩ | y₁
      · induction i₁ using Fin.cases with
        | zero =>
          have hu_univ : ((H.subst (fun i : Fin (r + 1) ↦
              if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
              else (⊥ : SimpleGraph (Fin (ns i))))).join (⊤ : SimpleGraph (Fin n))).Adj
              (Sum.inl ⟨0, x₁⟩) v := by
            rcases v with v' | _
            · exact isUniversal_subst_top_zero_of_isUniversal h0_univ ns x₁
                (Sum.inl_injective.ne_iff.mp huv)
            · exact join_adj_inl_inr _ _
          have heu_univ : (H.subst (fun i : Fin (r + 1) ↦
              if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
              else (⊥ : SimpleGraph (Fin (ns' i))))).Adj (eqv (Sum.inl ⟨0, x₁⟩)) (eqv v) :=
            isUniversal_subst_top_zero_of_isUniversal h0_univ ns' _ heqv_ne
          exact iff_of_true heu_univ hu_univ
        | succ j₁ =>
          rcases v with ⟨i₂, x₂⟩ | y₂
          · induction i₂ using Fin.cases with
            | zero =>
              have hv_univ : ((H.subst (fun i : Fin (r + 1) ↦
                  if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
                  else (⊥ : SimpleGraph (Fin (ns i))))).join (⊤ : SimpleGraph (Fin n))).Adj
                  (Sum.inl ⟨j₁.succ, x₁⟩) (Sum.inl ⟨0, x₂⟩) :=
                (isUniversal_subst_top_zero_of_isUniversal h0_univ ns x₂
                  (Sum.inl_injective.ne_iff.mp huv.symm)).symm
              have hev_univ : (H.subst (fun i : Fin (r + 1) ↦
                  if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
                  else (⊥ : SimpleGraph (Fin (ns' i))))).Adj
                  (eqv (Sum.inl ⟨j₁.succ, x₁⟩)) (eqv (Sum.inl ⟨0, x₂⟩)) :=
                (isUniversal_subst_top_zero_of_isUniversal h0_univ ns' _ heqv_ne.symm).symm
              exact iff_of_true hev_univ hv_univ
            | succ j₂ =>
              simp only [eqv, Equiv.coe_fn_mk, Fin.cases_succ, join_adj_inl]
              rcases eq_or_ne j₁ j₂ with rfl | hj
              · simp [subst_adj_mk_same, Fin.succ_ne_zero]
              · have hjsucc : j₁.succ ≠ j₂.succ := (Fin.succ_injective r).ne hj
                rw [subst_adj_mk_of_ne hjsucc, subst_adj_mk_of_ne hjsucc]
          · have hev_univ : (H.subst (fun i : Fin (r + 1) ↦
                if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
                else (⊥ : SimpleGraph (Fin (ns' i))))).Adj
                (eqv (Sum.inl ⟨j₁.succ, x₁⟩)) (eqv (Sum.inr y₂)) :=
              (isUniversal_subst_top_zero_of_isUniversal h0_univ ns' _ heqv_ne.symm).symm
            exact iff_of_true hev_univ (join_adj_inl_inr _ _)
      · have hu_adj : ((H.subst (fun i : Fin (r + 1) ↦
            if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
            else (⊥ : SimpleGraph (Fin (ns i))))).join (⊤ : SimpleGraph (Fin n))).Adj
            (Sum.inr y₁) v := by
          rcases v with _ | y₂
          · exact join_adj_inr_inl _ _
          · exact join_adj_inr.mpr (Sum.inr_injective.ne_iff.mp huv)
        have heu_univ : (H.subst (fun i : Fin (r + 1) ↦
            if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
            else (⊥ : SimpleGraph (Fin (ns' i))))).Adj (eqv (Sum.inr y₁)) (eqv v) :=
          isUniversal_subst_top_zero_of_isUniversal h0_univ ns' _ heqv_ne
        exact iff_of_true heu_univ hu_adj }

/-- Joining `⊥ : SimpleGraph (Fin m)` to an `H`-substitution on `Fin (r + 1)` (with `⊤` at `0` and
`⊥` elsewhere) is isomorphic to the `H'`-substitution on `Fin (r + 2)` when `H'` restricts to `H`
along `Fin.castSucc`, has `Fin.last (r + 1)` universal, and assigns fiber sizes
`ns' i.castSucc = ns i` and `ns' (Fin.last (r + 1)) = m`. -/
def substTopZeroJoinBotIso {r m : ℕ} (H : SimpleGraph (Fin (r + 1)))
    (H' : SimpleGraph (Fin (r + 2)))
    (hadj : ∀ i j : Fin (r + 1), H'.Adj i.castSucc j.castSucc ↔ H.Adj i j)
    (hlast : H'.IsUniversal (Fin.last (r + 1)))
    {ns : Fin (r + 1) → ℕ} {ns' : Fin (r + 2) → ℕ}
    (hcast : ∀ i : Fin (r + 1), ns' i.castSucc = ns i)
    (hm : ns' (Fin.last (r + 1)) = m) :
    ((H.subst (fun i : Fin (r + 1) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))).join (⊥ : SimpleGraph (Fin m))) ≃g
      H'.subst (fun i : Fin (r + 2) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
        else (⊥ : SimpleGraph (Fin (ns' i)))) :=
  let eqv : (Σ i : Fin (r + 1), Fin (ns i)) ⊕ Fin m ≃ Σ i : Fin (r + 2), Fin (ns' i) :=
    { toFun
        | Sum.inl ⟨i, x⟩ => ⟨i.castSucc, Fin.cast (hcast i).symm x⟩
        | Sum.inr y => ⟨Fin.last (r + 1), Fin.cast hm.symm y⟩
      invFun := fun ⟨k, z⟩ ↦
        Fin.lastCases
          (motive := fun k ↦ Fin (ns' k) → (Σ i : Fin (r + 1), Fin (ns i)) ⊕ Fin m)
          (fun zₗ ↦ Sum.inr (Fin.cast hm zₗ))
          (fun i zᵢ ↦ Sum.inl ⟨i, Fin.cast (hcast i) zᵢ⟩)
          k z
      left_inv := by
        rintro (⟨i, x⟩ | y) <;> simp
      right_inv := by
        rintro ⟨k, z⟩
        induction k using Fin.lastCases with
        | last => simp
        | cast i => simp }
  { toEquiv := eqv
    map_rel_iff' {u v} := by
      rcases u with ⟨i, x⟩ | x <;> rcases v with ⟨j, y⟩ | y
      · simp only [eqv, Equiv.coe_fn_mk, join_adj_inl]
        rcases eq_or_ne i j with rfl | hij
        · rw [subst_adj_mk_same, subst_adj_mk_same]
          by_cases hi0 : i = 0
          · subst hi0
            rw [ite_eq_left Fin.castSucc_zero, ite_eq_left rfl, top_adj, top_adj]
            simp only [ne_eq, Fin.ext_iff, Fin.val_cast]
          · have hcast0 : i.castSucc ≠ 0 := by rwa [ne_eq, Fin.castSucc_eq_zero_iff]
            simp [hi0, hcast0]
        · have hcast_ne : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective _).ne hij
          rw [subst_adj_mk_of_ne hcast_ne, subst_adj_mk_of_ne hij, hadj i j]
      · simp only [eqv, Equiv.coe_fn_mk, join_adj_inl_inr, iff_true]
        rw [subst_adj_mk_of_ne (Fin.castSucc_lt_last i).ne]
        exact (hlast (Fin.castSucc_lt_last i).ne.symm).symm
      · simp only [eqv, Equiv.coe_fn_mk, join_adj_inr_inl, iff_true]
        rw [subst_adj_mk_of_ne (Fin.castSucc_lt_last j).ne.symm]
        exact hlast (Fin.castSucc_lt_last j).ne.symm
      · simp only [eqv, Equiv.coe_fn_mk, join_adj_inr, bot_adj, subst_adj_mk_same]
        have hlast0 : Fin.last (r + 1) ≠ 0 := Fin.last_pos.ne'
        simp [hlast0] }

end SimpleGraph

end Papers.arxiv_2507_15993
