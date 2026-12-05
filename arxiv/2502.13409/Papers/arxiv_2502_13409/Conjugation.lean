module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, Yang Zhao, "On Bass' conjecture of the small Davenport constant", arXiv:2502.13409,
https://arxiv.org/abs/2502.13409 (DOI: https://doi.org/10.1016/j.jnt.2025.06.009).
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.SmallDavenport
public import Papers.arxiv_2502_13409.Group

import PaperLib.Combinatorics.Additive.KempermanProduct

/-!
# Conjugation Product-Set Bounds in $G_{m,n}^\star$

This module establishes the conjugation orbit, coset insertion, and product-one-free subsequence
product lower bounds for sequences over the split metacyclic group `BassMetacyclicGroup m n s hs`
under the prime-divisor multiplicative order condition $\mathrm{ord}_q(s) = m$ for all primes
$q \mid n$:

1. Quotient-projection product-one criterion `isProdOne_map_quotientHom_iff` and minimal
   product-one length bound `card_le_of_isMinimalProdOne_map` relative to
   $G_{m,n} / N \cong C_m$.
2. Pairwise distinctness of $s$-power conjugates in $\pi(T)$ and the coset product lower bound
   $|\pi(T) M| \ge |T| \cdot |M|$ when $\varphi(T)$ is a minimal product-one sequence over
   $G_{m,n} / N$ (`exists_injOn_zpow_pow_mem_prodSet`,
   `card_le_ncard_prodSet_of_isMinimalProdOne_map`, `card_mul_le_ncard_prodSet_mul_subgroup`).
3. Insertion of an element $u \in N$ into an $m$-term sequence from a coprime coset $x^a N$,
   producing $\bigcup_{i < m} \pi(T) \{u^{s^i}\} \subseteq \pi(u \cdot T)$
   (`mul_zpow_pow_mem_prodSet_cons`, `iUnion_prodSet_mul_zpow_pow_subset_prodSet_cons`).
4. Lower bound $|\Pi(S) \cap N| \ge |S|$ for any product-one-free sequence $S$ over $G_{m,n}$
   whose image $\varphi(S)$ is a product-one sequence over $G_{m,n} / N$
   (`card_le_ncard_subseqProdSet_inter_normalSubgroup`).
5. Concrete non-abelian intended-domain witnesses in $G_{2,3}$, $G_{2,9}$, and $G_{3,7}$.

## Main declarations

* `BassMetacyclicGroup.isProdOne_map_quotientHom_iff`,
  `BassMetacyclicGroup.prodSet_subset_normalSubgroup_of_isProdOne_map`,
  `BassMetacyclicGroup.card_le_of_isMinimalProdOne_map`: quotient product-one inclusion into
  `normalSubgroup` and minimal product-one cardinality bound.
* `BassMetacyclicGroup.exists_injOn_zpow_pow_mem_prodSet`,
  `BassMetacyclicGroup.card_le_ncard_prodSet_of_mem_prodSet_ne_one`,
  `BassMetacyclicGroup.card_le_ncard_prodSet_of_isMinimalProdOne_map`,
  `BassMetacyclicGroup.card_mul_le_ncard_prodSet_mul_subgroup`: conjugation orbit separation in
  `T.prodSet` and subgroup coset cardinality lower bound.
* `BassMetacyclicGroup.mul_zpow_pow_mem_prodSet_cons`,
  `BassMetacyclicGroup.iUnion_prodSet_mul_zpow_pow_subset_prodSet_cons`: coset insertion union
  inclusion into `(u ::ₘ T).prodSet`.
* `BassMetacyclicGroup.card_le_ncard_subseqProdSet_inter_normalSubgroup`: subsequence-product
  intersection cardinality bound in `normalSubgroup`.
* `BassMetacyclicGroup.exists_conj_witness_g23`,
  `BassMetacyclicGroup.exists_coset_mul_witness_g29`,
  `BassMetacyclicGroup.exists_subseqProd_witness_g37`: concrete non-abelian intended-domain
  witnesses.

## Source correspondence

* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  `arXiv:2502.13409`:
  * `\label{conjugationone}`: `BassMetacyclicGroup.prodSet_subset_normalSubgroup_of_isProdOne_map`,
    `BassMetacyclicGroup.card_le_of_isMinimalProdOne_map`,
    `BassMetacyclicGroup.exists_injOn_zpow_pow_mem_prodSet`,
    `BassMetacyclicGroup.card_le_ncard_prodSet_of_mem_prodSet_ne_one`,
    `BassMetacyclicGroup.card_le_ncard_prodSet_of_isMinimalProdOne_map`,
    `BassMetacyclicGroup.card_mul_le_ncard_prodSet_mul_subgroup`.
  * `\label{conjugationtwo}`: `BassMetacyclicGroup.mul_zpow_pow_mem_prodSet_cons`,
    `BassMetacyclicGroup.iUnion_prodSet_mul_zpow_pow_subset_prodSet_cons`.
  * `\label{PIS}`: `BassMetacyclicGroup.card_le_ncard_subseqProdSet_inter_normalSubgroup`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2502_13409

namespace BassMetacyclicGroup

/-! ### 1. Combinatorial and Group-Theoretic Helpers -/

section Helpers

private lemma prodSet_finite {G : Type*} [Monoid G] (S : Multiset G) : S.prodSet.Finite := by
  classical
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  refine ((l.permutations.map List.prod).toFinset.finite_toSet).subset ?_
  intro g hg
  obtain ⟨l', hl', rfl⟩ := Multiset.mem_prodSet.mp hg
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_permutations]
  exact ⟨l', Multiset.coe_eq_coe.mp hl', rfl⟩

private lemma subseqProdSet_finite {G : Type*} [Monoid G] (S : Multiset G) :
    S.subseqProdSet.Finite := by
  classical
  refine (S.powerset.toFinset.finite_toSet.biUnion fun T _ ↦ prodSet_finite T).subset ?_
  intro g hg
  obtain ⟨T, hTS, -, hgT⟩ := Multiset.mem_subseqProdSet.mp hg
  exact Set.mem_biUnion (Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hTS)) hgT

private lemma list_take_eq_take_append {α : Type*} (l : List α) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ l.length) :
    l.take j = l.take i ++ (l.drop i).take (j - i) := by
  have h1 : (l.take i ++ l.drop i).take j = l.take j :=
    congrArg (List.take j) (List.take_append_drop i l)
  rw [List.take_append, List.take_take, Nat.min_eq_right hij,
    List.length_take, Nat.min_eq_left (hij.trans hj)] at h1
  exact h1.symm

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, Multiset.map_zero f⟩
  | cons b T' ih =>
    rcases Multiset.mem_map.mp (Multiset.mem_of_le h (Multiset.mem_cons_self b T')) with
      ⟨a, ha, rfl⟩
    rcases Multiset.exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, Multiset.cons_le_cons a hT₁, by simp [hmap]⟩

private lemma exists_list_sum_eq_of_sum_eq_map {α β : Type*} (f : α → β)
    {S : Multiset α} {L' : List (Multiset β)} (h : L'.sum = S.map f) :
    ∃ L : List (Multiset α), L.sum = S ∧ L.map (Multiset.map f) = L' := by
  induction L' generalizing S with
  | nil =>
    rw [List.sum_nil] at h
    have hS0 : S = 0 := Multiset.map_eq_zero.mp h.symm
    exact ⟨[], by simp [hS0], rfl⟩
  | cons V tl ih =>
    rw [List.sum_cons] at h
    have hVle : V ≤ S.map f := h ▸ Multiset.le_add_right V tl.sum
    obtain ⟨U, hUS, hUmap⟩ := exists_le_of_le_map f hVle
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hUS
    rw [Multiset.map_add, hUmap] at h
    have htl : tl.sum = R.map f := add_left_cancel h
    obtain ⟨L_tl, hRsum, hLmap⟩ := ih htl
    exact ⟨U :: L_tl, by rw [List.sum_cons, hRsum], by rw [List.map_cons, hUmap, hLmap]⟩

private lemma multiset_le_sum_of_mem {α : Type*} {L : List (Multiset α)} {U : Multiset α}
    (h : U ∈ L) : U ≤ L.sum := by
  induction L with
  | nil => cases h
  | cons V tl ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Multiset.le_add_right U tl.sum
    · exact (ih htl).trans (Multiset.le_add_left tl.sum V)

private lemma multiset_card_list_sum {α : Type*} (L : List (Multiset α)) :
    L.sum.card = (L.map Multiset.card).sum := by
  induction L with
  | nil => simp
  | cons U tl ih => rw [List.sum_cons, Multiset.card_add, List.map_cons, List.sum_cons, ih]

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℕ)
    (hfg : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg a List.mem_cons_self)
      (ih fun b hb ↦ hfg b (List.mem_cons_of_mem a hb))

private lemma finset_list_prod_subset_subgroup {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) (B : List (Finset G)) (hB : ∀ X ∈ B, (X : Set G) ⊆ (H : Set G)) :
    (B.prod : Set G) ⊆ (H : Set G) := by
  induction B with
  | nil =>
    intro g hg
    rw [List.prod_nil, Finset.coe_one, Set.mem_one] at hg
    exact hg ▸ H.one_mem
  | cons X tl ih =>
    intro g hg
    rw [List.prod_cons, Finset.coe_mul] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    exact H.mul_mem (hB X List.mem_cons_self ha)
      (ih (fun Y hY ↦ hB Y (List.mem_cons_of_mem X hY)) hb)

private lemma sublistProd_subset_subgroup {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) (B : List (Finset G)) (hB : ∀ X ∈ B, (X : Set G) ⊆ (H : Set G)) :
    (B.sublistProd : Set G) ⊆ (H : Set G) := by
  intro g hg
  obtain ⟨S, hSL, -, hgS⟩ := List.mem_sublistProd_iff.mp (Finset.mem_coe.mp hg)
  exact finset_list_prod_subset_subgroup H S (fun X hX ↦ hB X (hSL.subset hX))
    (Finset.mem_coe.mpr hgS)

private lemma sublistProd_prodSet_subset_subseqProdSet {G : Type*} [Monoid G] [DecidableEq G]
    (L : List (Multiset G)) (hL : ∀ U ∈ L, U ≠ 0) :
    ((L.map fun U ↦ (prodSet_finite U).toFinset).sublistProd : Set G) ⊆
      L.sum.subseqProdSet := by
  induction L with
  | nil => simp
  | cons U tl ih =>
    have hUne : U ≠ 0 := hL U List.mem_cons_self
    have htl : ∀ V ∈ tl, V ≠ 0 := fun V hV ↦ hL V (List.mem_cons_of_mem U hV)
    have ih_tl := ih htl
    intro g hg
    rw [List.map_cons, List.sublistProd_cons, Finset.coe_union, Finset.coe_union,
      Finset.coe_mul, Set.Finite.coe_toFinset] at hg
    rw [List.sum_cons]
    rcases hg with (hgU | hgtl) | hgmul
    · exact Multiset.subseqProdSet_mono (Multiset.le_add_right U tl.sum)
        (Multiset.prodSet_subset_subseqProdSet hUne hgU)
    · exact Multiset.subseqProdSet_mono (Multiset.le_add_left tl.sum U) (ih_tl hgtl)
    · obtain ⟨a, haU, b, hbtl, rfl⟩ := Set.mem_mul.mp hgmul
      exact Multiset.mul_mem_subseqProdSet_add
        (Multiset.prodSet_subset_subseqProdSet hUne haU) (ih_tl hbtl)

private lemma conj_x_pow_mul_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {u h : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (hh : h ∈ normalSubgroup m n s hs) (k : ℕ) :
    (x m n s hs ^ k * h)⁻¹ * u * (x m n s hs ^ k * h) = u ^ (s ^ k) := by
  calc (x m n s hs ^ k * h)⁻¹ * u * (x m n s hs ^ k * h)
      = h⁻¹ * ((x m n s hs ^ k)⁻¹ * u * x m n s hs ^ k) * h := by group
    _ = h⁻¹ * u ^ (s ^ k) * h := by rw [conj_x_pow_mem_normalSubgroup hu k]
    _ = h⁻¹ * (h * u ^ (s ^ k)) := by
        rw [mul_assoc, mem_normalSubgroup_comm (Subgroup.zpow_mem _ hu _) hh]
    _ = u ^ (s ^ k) := inv_mul_cancel_left h _

private lemma prod_list_coset {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (a : ℕ) (L : List (BassMetacyclicGroup m n s hs))
    (hL : ∀ g ∈ L, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h) :
    ∃ h' ∈ normalSubgroup m n s hs, L.prod = x m n s hs ^ (L.length * a) * h' := by
  induction L with
  | nil => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | cons g tl ih =>
    obtain ⟨h, hh, rfl⟩ := hL g List.mem_cons_self
    obtain ⟨h', hh', hprod⟩ := ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)
    refine ⟨h ^ (s ^ (tl.length * a)) * h',
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ hh _) hh', ?_⟩
    rw [List.prod_cons, hprod, List.length_cons]
    calc x m n s hs ^ a * h * (x m n s hs ^ (tl.length * a) * h')
        = x m n s hs ^ a * (h * x m n s hs ^ (tl.length * a)) * h' := by group
      _ = x m n s hs ^ a * (x m n s hs ^ (tl.length * a) * h ^ (s ^ (tl.length * a))) * h' := by
          rw [mul_x_pow_eq hh (tl.length * a)]
      _ = x m n s hs ^ ((tl.length + 1) * a) * (h ^ (s ^ (tl.length * a)) * h') := by
          rw [add_mul, one_mul, add_comm, pow_add]; group

private lemma zpow_pow_mod_eq {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ normalSubgroup m n s hs) (k : ℕ) :
    u ^ (s ^ k) = u ^ (s ^ (k % m)) := by
  let r : ℕ := k % m
  have hk : k = m * (k / m) + r := (Nat.div_add_mod k m).symm
  have hmod : ((s ^ k - s ^ r : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [hk, pow_add, pow_mul, hs, one_pow, one_mul, sub_self]
  have hdvd : (n : ℤ) ∣ s ^ k - s ^ r :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (s ^ k - s ^ r) n).mp hmod
  obtain ⟨t, ht⟩ := hdvd
  have hsk : s ^ k = s ^ r + (n : ℤ) * t := by linarith
  have hun : u ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]; exact pow_n_eq_one_of_mem_normalSubgroup hu
  change u ^ (s ^ k) = u ^ (s ^ r)
  rw [hsk, zpow_add, zpow_mul, hun, one_zpow, mul_one]

end Helpers

/-! ### 2. Quotient Product-One Criteria and Conjugation Orbit Bounds -/

section ConjugationOne

/-- A multiset `T` over `BassMetacyclicGroup m n s hs` projects to a product-one sequence in the
quotient `G_{m,n} ⧸ N` if and only if every product of `T` lies in `normalSubgroup m n s hs`. -/
theorem isProdOne_map_quotientHom_iff {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {T : Multiset (BassMetacyclicGroup m n s hs)} :
    (T.map (quotientHom m n s hs)).IsProdOne ↔
      T.prodSet ⊆ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
  constructor
  · intro hT u hu
    let U : Multiset (Multiplicative (ZMod m)) :=
      (T.map (quotientHom m n s hs)).map (quotientEquiv m n s hs)
    have hU1 : U.IsProdOne := hT.map (quotientEquiv m n s hs)
    have hUprod : U.prod = 1 := Multiset.isProdOne_iff_prod_eq_one.mp hU1
    have hmem : quotientEquiv m n s hs (quotientHom m n s hs u) ∈ U.prodSet :=
      Multiset.map_mem_prodSet (quotientEquiv m n s hs)
        (Multiset.map_mem_prodSet (quotientHom m n s hs) hu)
    rw [Multiset.prodSet_eq_singleton, hUprod, Set.mem_singleton_iff] at hmem
    have hq1 : quotientHom m n s hs u = 1 :=
      (map_eq_one_iff (quotientEquiv m n s hs) (quotientEquiv m n s hs).injective).mp hmem
    exact (quotientHom_eq_one_iff u).mp hq1
  · intro hsub
    obtain ⟨u, hu⟩ := T.prodSet_nonempty
    have hq1 : quotientHom m n s hs u = 1 := (quotientHom_eq_one_iff u).mpr (hsub hu)
    rw [Multiset.isProdOne_iff_mem_prodSet, ← hq1]
    exact Multiset.map_mem_prodSet (quotientHom m n s hs) hu

/-- If the quotient projection `T.map (quotientHom m n s hs)` is a product-one sequence over
`G_{m,n} ⧸ N`, then `T.prodSet` is contained in `normalSubgroup m n s hs`. -/
theorem prodSet_subset_normalSubgroup_of_isProdOne_map {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {T : Multiset (BassMetacyclicGroup m n s hs)}
    (hT : (T.map (quotientHom m n s hs)).IsProdOne) :
    T.prodSet ⊆ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) :=
  isProdOne_map_quotientHom_iff.mp hT

/-- If `T.map (quotientHom m n s hs)` is a minimal product-one sequence over `G_{m,n} ⧸ N`, then
`T.card ≤ m`. -/
theorem card_le_of_isMinimalProdOne_map {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {T : Multiset (BassMetacyclicGroup m n s hs)}
    (hT : (T.map (quotientHom m n s hs)).IsMinimalProdOne) :
    T.card ≤ m := by
  have hmin : ((T.map (quotientHom m n s hs)).map (quotientEquiv m n s hs)).IsMinimalProdOne :=
    (Multiset.isMinimalProdOne_map_mulEquiv_iff (quotientEquiv m n s hs)).mpr hT
  have hle := hmin.card_le_natCard
  rw [Multiset.card_map, Multiset.card_map, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod] at hle
  exact hle

/-- If `T.map (quotientHom m n s hs)` is a minimal product-one sequence over `G_{m,n} ⧸ N` and
`u ∈ T.prodSet` is a nonidentity element, then `u ∈ normalSubgroup m n s hs`, `T.card ≤ m`, and
there exist exponents `r : Fin T.card → ℕ` strictly less than `m` such that the conjugates
`u ^ (s ^ r i)` (`i : Fin T.card`) all belong to `T.prodSet` and are pairwise distinct. -/
theorem exists_injOn_zpow_pow_mem_prodSet {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {T : Multiset (BassMetacyclicGroup m n s hs)}
    (hT : (T.map (quotientHom m n s hs)).IsMinimalProdOne)
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ T.prodSet) (hu1 : u ≠ 1) :
    u ∈ normalSubgroup m n s hs ∧ T.card ≤ m ∧
      ∃ r : Fin T.card → ℕ, (∀ i, r i < m) ∧ (∀ i, u ^ (s ^ r i) ∈ T.prodSet) ∧
        Function.Injective (fun i ↦ u ^ (s ^ r i)) := by
  have huN : u ∈ normalSubgroup m n s hs :=
    prodSet_subset_normalSubgroup_of_isProdOne_map hT.isProdOne hu
  have hcard_le : T.card ≤ m := card_le_of_isMinimalProdOne_map hT
  obtain ⟨l, hlT, hlprod⟩ := Multiset.mem_prodSet.mp hu
  have hlen : l.length = T.card := by
    simpa only [Multiset.coe_card] using congrArg Multiset.card hlT
  let P : Fin T.card → BassMetacyclicGroup m n s hs := fun i ↦ (l.take i.1).prod
  choose r hr h hh hP using fun i : Fin T.card ↦ exists_x_pow_mul_mem_normalSubgroup (P i)
  have hmem_prodSet : ∀ i : Fin T.card, u ^ (s ^ r i) ∈ T.prodSet := by
    intro i
    have hsplit : l = l.take i.1 ++ l.drop i.1 := (List.take_append_drop i.1 l).symm
    have hu_split : u = P i * (l.drop i.1).prod := by
      rw [← hlprod]; conv_lhs => rw [hsplit]
      rw [List.prod_append]
    have hrot_eq : (l.drop i.1 ++ l.take i.1).prod = (P i)⁻¹ * u * P i := by
      rw [List.prod_append, hu_split]; dsimp only [P]; group
    have hconj : (P i)⁻¹ * u * P i = u ^ (s ^ r i) := by
      rw [hP i, conj_x_pow_mul_normalSubgroup huN (hh i) (r i)]
    have hcoe : ((l.drop i.1 ++ l.take i.1 : List _) : Multiset _) = T :=
      (Multiset.coe_eq_coe.mpr (List.perm_append_comm.trans (by rw [← hsplit]))).trans hlT
    exact Multiset.mem_prodSet.mpr ⟨l.drop i.1 ++ l.take i.1, hcoe, hrot_eq.trans hconj⟩
  have hinj : Function.Injective (fun i : Fin T.card ↦ u ^ (s ^ r i)) := by
    have hlt_absurd : ∀ i j : Fin T.card, i < j → r i = r j → False := by
      intro i j hij hrij
      let mij : List (BassMetacyclicGroup m n s hs) := (l.drop i.1).take (j.1 - i.1)
      have hjlen : j.1 < l.length := by have := j.isLt; omega
      have htake : l.take j.1 = l.take i.1 ++ mij :=
        list_take_eq_take_append l hij.le hjlen.le
      have hmij_prod : P j = P i * mij.prod := by
        dsimp only [P]; rw [htake, List.prod_append]
      have hmij_eq : mij.prod = (h i)⁻¹ * h j := by
        have h1 : (P i)⁻¹ * P j = mij.prod := by rw [hmij_prod, inv_mul_cancel_left]
        rw [← h1, hP i, hP j, hrij]; group
      have hmij_N : mij.prod ∈ normalSubgroup m n s hs := by
        rw [hmij_eq]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hh i)) (hh j)
      have hmij_len : mij.length = j.1 - i.1 := by
        simp only [mij, List.length_take, List.length_drop]
        omega
      let T' : Multiset (Multiplicative (ZMod m)) :=
        (T.map (quotientHom m n s hs)).map (quotientEquiv m n s hs)
      let U' : Multiset (Multiplicative (ZMod m)) :=
        ((mij : Multiset _).map (quotientHom m n s hs)).map (quotientEquiv m n s hs)
      have hT'min : T'.IsMinimalProdOne :=
        (Multiset.isMinimalProdOne_map_mulEquiv_iff (quotientEquiv m n s hs)).mpr hT
      have hU'le : U' ≤ T' := by
        have hsub : List.Sublist mij l :=
          (List.take_sublist _ _).trans (List.drop_sublist _ _)
        have hleT : (mij : Multiset _) ≤ T :=
          (Multiset.coe_le.mpr hsub.subperm).trans (le_of_eq hlT)
        exact Multiset.map_le_map (Multiset.map_le_map hleT)
      have hU'card : U'.card = j.1 - i.1 := by
        rw [Multiset.card_map, Multiset.card_map, Multiset.coe_card, hmij_len]
      have hT'card : T'.card = T.card := by rw [Multiset.card_map, Multiset.card_map]
      have hU'pos : 0 < U' := by
        refine lt_of_le_of_ne (Multiset.zero_le U') ?_
        intro h0
        have hc : U'.card = 0 := by rw [← h0, Multiset.card_zero]
        have hij_val : i.1 < j.1 := hij
        omega
      have hU'lt : U' < T' := by
        refine lt_of_le_of_ne hU'le ?_
        intro heq
        have hc : U'.card = T'.card := congrArg Multiset.card heq
        have hjlt : j.1 < T.card := j.isLt
        omega
      have hU'1 : U'.IsProdOne := by
        have hq1 : quotientHom m n s hs mij.prod = 1 :=
          (quotientHom_eq_one_iff mij.prod).mpr hmij_N
        have h1 : ((mij : Multiset _).map (quotientHom m n s hs)).IsProdOne := by
          rw [Multiset.isProdOne_iff_mem_prodSet, ← hq1]
          exact Multiset.map_mem_prodSet (quotientHom m n s hs)
            (Multiset.list_prod_mem_prodSet mij)
        exact h1.map (quotientEquiv m n s hs)
      exact hT'min.not_isProdOne_of_lt hU'pos hU'lt hU'1
    intro i j heq
    have hrij : r i = r j :=
      injOn_zpow_pow_of_ne_one hord_q huN hu1 (hr i) (hr j) heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hlt_absurd i j hlt hrij)
    · rfl
    · exact False.elim (hlt_absurd j i hgt hrij.symm)
  exact ⟨huN, hcard_le, r, hr, hmem_prodSet, hinj⟩

/-- If `T.map (quotientHom m n s hs)` is a minimal product-one sequence over `G_{m,n} ⧸ N` and
`T.prodSet` contains a nonidentity element `u`, then `T.card ≤ T.prodSet.ncard`. -/
theorem card_le_ncard_prodSet_of_mem_prodSet_ne_one {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {T : Multiset (BassMetacyclicGroup m n s hs)}
    (hT : (T.map (quotientHom m n s hs)).IsMinimalProdOne)
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ T.prodSet) (hu1 : u ≠ 1) :
    T.card ≤ T.prodSet.ncard := by
  obtain ⟨-, -, r, -, hmem, hinj⟩ := exists_injOn_zpow_pow_mem_prodSet hord_q hT hu hu1
  let f : Fin T.card → BassMetacyclicGroup m n s hs := fun i ↦ u ^ (s ^ r i)
  have hsub : Set.range f ⊆ T.prodSet := by
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hle := Set.ncard_le_ncard hsub (prodSet_finite T)
  rwa [Set.ncard_range_of_injective hinj, Nat.card_fin] at hle

/-- If `T.map (quotientHom m n s hs)` is a minimal product-one sequence over `G_{m,n} ⧸ N` and
`1 ∉ T.prodSet`, then `T.card ≤ T.prodSet.ncard`. -/
theorem card_le_ncard_prodSet_of_isMinimalProdOne_map {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {T : Multiset (BassMetacyclicGroup m n s hs)}
    (hT : (T.map (quotientHom m n s hs)).IsMinimalProdOne)
    (h1 : (1 : BassMetacyclicGroup m n s hs) ∉ T.prodSet) :
    T.card ≤ T.prodSet.ncard := by
  obtain ⟨u, hu⟩ := T.prodSet_nonempty
  have hu1 : u ≠ 1 := fun heq ↦ h1 (heq ▸ hu)
  exact card_le_ncard_prodSet_of_mem_prodSet_ne_one hord_q hT hu hu1

/-- If `T.map (quotientHom m n s hs)` is a minimal product-one sequence over `G_{m,n} ⧸ N` and
`T.prodSet` is disjoint from a subgroup `M` of `BassMetacyclicGroup m n s hs`, then
`T.card * Nat.card M ≤ (T.prodSet * (M : Set (BassMetacyclicGroup m n s hs))).ncard`. -/
theorem card_mul_le_ncard_prodSet_mul_subgroup {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {T : Multiset (BassMetacyclicGroup m n s hs)}
    (hT : (T.map (quotientHom m n s hs)).IsMinimalProdOne)
    {M : Subgroup (BassMetacyclicGroup m n s hs)}
    (hdisj : Disjoint T.prodSet (M : Set (BassMetacyclicGroup m n s hs))) :
    T.card * Nat.card M ≤ (T.prodSet * (M : Set (BassMetacyclicGroup m n s hs))).ncard := by
  have : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  obtain ⟨u, hu⟩ := T.prodSet_nonempty
  have huM : u ∉ M := Set.disjoint_left.mp hdisj hu
  have hu1 : u ≠ 1 := fun heq ↦ huM (heq ▸ M.one_mem)
  obtain ⟨huN, -, r, hr, hmem, hinj⟩ := exists_injOn_zpow_pow_mem_prodSet hord_q hT hu hu1
  let Φ : Fin T.card × M → BassMetacyclicGroup m n s hs :=
    fun p ↦ u ^ (s ^ r p.1) * p.2.1
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ heq
    dsimp only [Φ] at heq
    have hij : i = j := by
      by_contra hne
      have hrij : r i ≠ r j :=
        fun hr_eq ↦ hne (hinj (congrArg (fun k ↦ u ^ (s ^ k)) hr_eq))
      have hcoset : (u ^ (s ^ r i))⁻¹ * u ^ (s ^ r j) = a.1 * b.1⁻¹ := by
        calc (u ^ (s ^ r i))⁻¹ * u ^ (s ^ r j)
            = (u ^ (s ^ r i))⁻¹ * (u ^ (s ^ r j) * b.1) * b.1⁻¹ := by group
          _ = (u ^ (s ^ r i))⁻¹ * (u ^ (s ^ r i) * a.1) * b.1⁻¹ := by rw [← heq]
          _ = a.1 * b.1⁻¹ := by group
      have hmemM : (u ^ (s ^ r i))⁻¹ * u ^ (s ^ r j) ∈ M := by
        rw [hcoset]; exact M.mul_mem a.2 (M.inv_mem b.2)
      exact huM (mem_of_same_coset_zpow_pow hord_q huN (hr i) (hr j) hrij hmemM)
    subst hij
    have hab : a.1 = b.1 := mul_left_cancel heq
    exact Prod.ext rfl (Subtype.ext hab)
  have hsub : Set.range Φ ⊆ T.prodSet * (M : Set (BassMetacyclicGroup m n s hs)) := by
    rintro _ ⟨⟨i, a⟩, rfl⟩
    exact Set.mul_mem_mul (hmem i) a.2
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_range_of_injective hΦ_inj, Nat.card_prod, Nat.card_fin] at hle

end ConjugationOne

/-! ### 3. Coset Insertion Union Inclusion -/

section ConjugationTwo

/-- If `T` is a multiset of cardinality `m` whose elements all lie in the coset `x ^ a * N` with
`Nat.Coprime a m`, then for every `u ∈ normalSubgroup m n s hs`, `v ∈ T.prodSet`, and `i : ℕ`,
the product `v * u ^ (s ^ i)` belongs to `(u ::ₘ T).prodSet`. -/
theorem mul_zpow_pow_mem_prodSet_cons {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {a : ℕ} (ha : Nat.Coprime a m)
    {T : Multiset (BassMetacyclicGroup m n s hs)} (hcard : T.card = m)
    (hT : ∀ g ∈ T, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h)
    {u v : BassMetacyclicGroup m n s hs} (hu : u ∈ normalSubgroup m n s hs)
    (hv : v ∈ T.prodSet) (i : ℕ) :
    v * u ^ (s ^ i) ∈ (u ::ₘ T).prodSet := by
  obtain ⟨l, hlT, rfl⟩ := Multiset.mem_prodSet.mp hv
  have hlen : l.length = m :=
    (Multiset.coe_card l).symm.trans ((congrArg Multiset.card hlT).trans hcard)
  have hja_mem : ∀ j ≤ m, l.prod * u ^ (s ^ (j * a)) ∈ (u ::ₘ T).prodSet := by
    intro j hj
    let l₁ := l.take (m - j)
    let l₂ := l.drop (m - j)
    have hsplit : l₁ ++ l₂ = l := List.take_append_drop (m - j) l
    have hl₂_len : l₂.length = j := by
      simp only [l₂, List.length_drop, hlen]
      omega
    have hl₂_coset : ∀ g ∈ l₂, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h := by
      intro g hg
      exact hT g (hlT ▸ Multiset.mem_coe.mpr (List.mem_of_mem_drop hg))
    obtain ⟨h', hh', hl₂_prod⟩ := prod_list_coset a l₂ hl₂_coset
    rw [hl₂_len] at hl₂_prod
    have hconj : l₂.prod⁻¹ * u * l₂.prod = u ^ (s ^ (j * a)) := by
      rw [hl₂_prod, conj_x_pow_mul_normalSubgroup hu hh' (j * a)]
    have hins_prod : (l₁ ++ u :: l₂).prod = l.prod * u ^ (s ^ (j * a)) := by
      rw [List.prod_append, List.prod_cons, ← hsplit, List.prod_append, ← hconj]
      group
    have hins_coe : ((l₁ ++ u :: l₂ : List _) : Multiset _) = u ::ₘ T := by
      rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons, Multiset.coe_add,
        hsplit, hlT]
    exact Multiset.mem_prodSet.mpr ⟨l₁ ++ u :: l₂, hins_coe, hins_prod⟩
  let ua : (ZMod m)ˣ := ZMod.unitOfCoprime a ha
  let b : ZMod m := ((ua⁻¹ : (ZMod m)ˣ) : ZMod m) * (i : ZMod m)
  let j : ℕ := b.val
  have hj_lt : j < m := b.val_lt
  have hmod_zmod : ((j * a : ℕ) : ZMod m) = (i : ZMod m) := by
    have hua : (ua : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a ha
    rw [Nat.cast_mul, ZMod.natCast_zmod_val b, ← hua]
    dsimp only [b]
    rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hmod_eq : (j * a) % m = i % m :=
    (ZMod.natCast_eq_natCast_iff (j * a) i m).mp hmod_zmod
  have hu_pow : u ^ (s ^ i) = u ^ (s ^ (j * a)) := by
    rw [zpow_pow_mod_eq hu i, zpow_pow_mod_eq hu (j * a), hmod_eq]
  rw [hu_pow]
  exact hja_mem j hj_lt.le

/-- Set-union form of coset insertion: if `T` is an `m`-element multiset in the coset `x ^ a * N`
with `Nat.Coprime a m`, then for every `u ∈ normalSubgroup m n s hs`,
`⋃ i ∈ Set.Iio m, T.prodSet * {u ^ (s ^ i)} ⊆ (u ::ₘ T).prodSet`. -/
theorem iUnion_prodSet_mul_zpow_pow_subset_prodSet_cons {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {a : ℕ} (ha : Nat.Coprime a m)
    {T : Multiset (BassMetacyclicGroup m n s hs)} (hcard : T.card = m)
    (hT : ∀ g ∈ T, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h)
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ normalSubgroup m n s hs) :
    (⋃ i ∈ Set.Iio m, T.prodSet * ({u ^ (s ^ i)} : Set (BassMetacyclicGroup m n s hs))) ⊆
      (u ::ₘ T).prodSet := by
  refine Set.iUnion₂_subset fun i _ ↦ ?_
  rintro _ ⟨v, hv, _, rfl, rfl⟩
  exact mul_zpow_pow_mem_prodSet_cons ha hcard hT hu hv i

end ConjugationTwo

/-! ### 4. Product-One-Free Subsequence Product Bound in $N$ -/

section SubseqProdBound

/-- If `S` is a product-one-free multiset over `BassMetacyclicGroup m n s hs` whose quotient
projection `S.map (quotientHom m n s hs)` is a product-one sequence over `G_{m,n} ⧸ N`, then
`S.card ≤ (S.subseqProdSet ∩ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard`.
-/
theorem card_le_ncard_subseqProdSet_inter_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Multiset (BassMetacyclicGroup m n s hs)}
    (hS_free : S.IsProdOneFree)
    (hS_map : (S.map (quotientHom m n s hs)).IsProdOne) :
    S.card ≤
      (S.subseqProdSet ∩ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard := by
  classical
  obtain ⟨L', hL'sum, hL'min⟩ := hS_map.exists_minimalProdOne_list
  obtain ⟨L, hLsum, hLmap⟩ := exists_list_sum_eq_of_sum_eq_map (quotientHom m n s hs) hL'sum
  have hU_min : ∀ U ∈ L, (U.map (quotientHom m n s hs)).IsMinimalProdOne := by
    intro U hU
    apply hL'min
    rw [← hLmap]
    exact List.mem_map_of_mem hU
  have hU_ne : ∀ U ∈ L, U ≠ 0 := by
    intro U hU h0
    exact (hU_min U hU).ne_zero (by rw [h0, Multiset.map_zero])
  have hU_card : ∀ U ∈ L, U.card ≤ (prodSet_finite U).toFinset.card := by
    intro U hU
    have hUS : U ≤ S := hLsum ▸ multiset_le_sum_of_mem hU
    have hUfree : U.IsProdOneFree := hS_free.mono hUS
    have h1not : (1 : BassMetacyclicGroup m n s hs) ∉ U.prodSet :=
      Multiset.isProdOne_iff_mem_prodSet.not.mp (hUfree.not_isProdOne_of_ne_zero (hU_ne U hU))
    rw [← Set.ncard_eq_toFinset_card _ (prodSet_finite U)]
    exact card_le_ncard_prodSet_of_isMinimalProdOne_map hord_q (hU_min U hU) h1not
  let A : List (Finset (BassMetacyclicGroup m n s hs)) :=
    L.map fun U ↦ (prodSet_finite U).toFinset
  have hsum_le_A : S.card ≤ (A.map Finset.card).sum := by
    rw [← hLsum, multiset_card_list_sum, List.map_map]
    exact list_sum_map_le L Multiset.card (fun U ↦ (prodSet_finite U).toFinset.card) hU_card
  have hA_sub_S : (A.sublistProd : Set (BassMetacyclicGroup m n s hs)) ⊆ S.subseqProdSet := by
    rw [← hLsum]
    exact sublistProd_prodSet_subset_subseqProdSet L hU_ne
  have hA_sub_N :
      (A.sublistProd : Set (BassMetacyclicGroup m n s hs)) ⊆
        (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
    refine sublistProd_subset_subgroup (normalSubgroup m n s hs) A ?_
    intro X hX
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
    rw [Set.Finite.coe_toFinset]
    exact prodSet_subset_normalSubgroup_of_isProdOne_map (hU_min U hU).isProdOne
  have hA_sub :
      (A.sublistProd : Set (BassMetacyclicGroup m n s hs)) ⊆
        S.subseqProdSet ∩ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) :=
    Set.subset_inter hA_sub_S hA_sub_N
  have h1_notMem_A : (1 : BassMetacyclicGroup m n s hs) ∉ A.sublistProd := by
    intro h1
    exact Multiset.isProdOneFree_iff.mp hS_free (hA_sub_S (Finset.mem_coe.mpr h1))
  have hkem : (A.map Finset.card).sum ≤ A.sublistProd.card :=
    List.sum_card_le_card_sublistProd_of_one_notMem h1_notMem_A
  have hncard :
      A.sublistProd.card ≤
        (S.subseqProdSet ∩
          (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard := by
    rw [← Set.ncard_coe_finset A.sublistProd]
    exact Set.ncard_le_ncard hA_sub ((subseqProdSet_finite S).inter_of_left _)
  exact hsum_le_A.trans (hkem.trans hncard)

end SubseqProdBound

/-! ### 5. Concrete Non-Abelian Intended-Domain Witnesses -/

section Witnesses

private lemma isMinimalProdOne_pair_ne_one {Q : Type*} [CommGroup Q] {q : Q}
    (hq1 : q ≠ 1) (hq2 : q ^ 2 = 1) :
    ({q, q} : Multiset Q).IsMinimalProdOne := by
  have hcard2 : ({q, q} : Multiset Q).card = 2 := rfl
  have hprod1 : ({q, q} : Multiset Q).IsProdOne := by
    rw [Multiset.isProdOne_iff_prod_eq_one, Multiset.insert_eq_cons, Multiset.prod_cons,
      Multiset.prod_singleton, ← sq, hq2]
  refine Multiset.isMinimalProdOne_iff.mpr ⟨by simp, hprod1, fun U V hUV hU1 _ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hU0, hV0⟩ := hnot
  have hUpos : 0 < U.card := Multiset.card_pos.mpr hU0
  have hVpos : 0 < V.card := Multiset.card_pos.mpr hV0
  have hsum_card : U.card + V.card = 2 := by
    rw [← Multiset.card_add, ← hUV, hcard2]
  have hUc1 : U.card = 1 := by omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hUc1
  have ha_mem : a ∈ ({q, q} : Multiset Q) := by
    rw [hUV]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self a))
  have haq : a = q := by simpa using ha_mem
  subst haq
  exact hq1 (Multiset.isProdOne_singleton.mp hU1)

private lemma perm_pair_cases {α : Type*} {a b : α} {l : List α} (h : l.Perm [a, b]) :
    l = [a, b] ∨ l = [b, a] := by
  have hlen : l.length = 2 := h.length_eq
  rcases l with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have hu : u = a ∨ u = b := by
      have hm := h.subset List.mem_cons_self
      simpa using hm
    rcases hu with rfl | rfl
    · left
      have hv : [v].Perm [b] := h.cons_inv
      rw [List.perm_singleton.mp hv]
    · right
      have hv : [v].Perm [a] := (h.trans (List.Perm.swap u a [])).cons_inv
      rw [List.perm_singleton.mp hv]
  · simp at hlen

/-- Joint non-vacuity witness in the non-abelian group `G23` ($(m, n, s) = (2, 3, -1)$): the
two-element sequence `T = {x, x * y}` from the coset `x * N` projects to a minimal product-one
sequence in `G23 ⧸ N`, contains the nonidentity element `y ∈ T.prodSet`, and satisfies both the
conjugation orbit separation conclusion and the coset insertion inclusion. -/
theorem exists_conj_witness_g23 :
    let hs : ((-1 : ℤ) : ZMod 3) ^ 2 = 1 := by decide
    ∃ (T : Multiset (BassMetacyclicGroup 2 3 (-1) hs))
      (u : BassMetacyclicGroup 2 3 (-1) hs),
      ¬ IsMulCommutative (BassMetacyclicGroup 2 3 (-1) hs) ∧
      T.card = 2 ∧
      (T.map (quotientHom 2 3 (-1) hs)).IsMinimalProdOne ∧
      (∀ g ∈ T, ∃ h ∈ normalSubgroup 2 3 (-1) hs,
        g = x 2 3 (-1) hs ^ 1 * h) ∧
      u ∈ T.prodSet ∧ u ≠ 1 ∧
      2 ≤ T.prodSet.ncard ∧
      (⋃ i ∈ Set.Iio 2,
        T.prodSet * ({u ^ ((-1 : ℤ) ^ i)} : Set (BassMetacyclicGroup 2 3 (-1) hs))) ⊆
          (u ::ₘ T).prodSet := by
  intro hs
  let gx : BassMetacyclicGroup 2 3 (-1) hs := x 2 3 (-1) hs
  let gy : BassMetacyclicGroup 2 3 (-1) hs := y 2 3 (-1) hs
  let T : Multiset (BassMetacyclicGroup 2 3 (-1) hs) := gx ::ₘ {gx * gy}
  have hnoncomm : ¬ IsMulCommutative (BassMetacyclicGroup 2 3 (-1) hs) := by
    intro hcomm
    have hxy : gx * gy = gy * gx := hcomm.is_comm.comm gx gy
    have hcomm_conj : gx⁻¹ * gy * gx = gy := by rw [mul_assoc, ← hxy, inv_mul_cancel_left]
    have hconj : gx⁻¹ * gy * gx = gy ^ (-1 : ℤ) := inv_x_mul_y_mul_x 2 3 (-1) hs
    have hinv : gy⁻¹ = gy := (zpow_neg_one gy).symm.trans (hconj.symm.trans hcomm_conj)
    have hy2 : gy ^ 2 = 1 := by
      calc gy ^ 2 = gy * gy := sq gy
        _ = gy * gy⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel gy
    have hdvd : orderOf gy ∣ 2 := orderOf_dvd_of_pow_eq_one hy2
    rw [orderOf_y] at hdvd
    omega
  have hmin : (T.map (quotientHom 2 3 (-1) hs)).IsMinimalProdOne := by
    rw [← Multiset.isMinimalProdOne_map_mulEquiv_iff (quotientEquiv 2 3 (-1) hs)]
    have hqxy : quotientEquiv 2 3 (-1) hs (quotientHom 2 3 (-1) hs (gx * gy)) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [map_mul, quotientHom_y_eq_one, mul_one, quotientEquiv_quotientHom, right_x]
    have hqx : quotientEquiv 2 3 (-1) hs (quotientHom 2 3 (-1) hs gx) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [quotientEquiv_quotientHom, right_x]
    have hmap_eq : ((T.map (quotientHom 2 3 (-1) hs)).map (quotientEquiv 2 3 (-1) hs)) =
        {Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)} := by
      dsimp only [T]
      rw [Multiset.map_cons, Multiset.map_singleton, Multiset.map_cons, Multiset.map_singleton,
        hqx, hqxy, Multiset.insert_eq_cons]
    rw [hmap_eq]
    exact isMinimalProdOne_pair_ne_one (by decide) (by decide)
  have hcoset : ∀ g ∈ T, ∃ h ∈ normalSubgroup 2 3 (-1) hs, g = gx ^ 1 * h := by
    intro g hg
    simp only [T, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨1, (normalSubgroup 2 3 (-1) hs).one_mem, by simp⟩
    · exact ⟨gy, y_mem_normalSubgroup 2 3 (-1) hs, by simp⟩
  have hy_mem : gy ∈ T.prodSet := by
    refine Multiset.mem_prodSet.mpr ⟨[gx, gx * gy], rfl, ?_⟩
    calc [gx, gx * gy].prod = gx ^ 2 * gy := by simp [sq, mul_assoc]
      _ = gy := by rw [x_pow_m, one_mul]
  have hy_ne1 : gy ≠ 1 := by
    intro h1
    have ho : orderOf gy = 1 := by rw [h1, orderOf_one]
    rw [orderOf_y] at ho
    omega
  refine ⟨T, gy, hnoncomm, rfl, hmin, hcoset, hy_mem, hy_ne1, ?_, ?_⟩
  · exact card_le_ncard_prodSet_of_mem_prodSet_ne_one witness23_orderOf_prime hmin hy_mem hy_ne1
  · exact iUnion_prodSet_mul_zpow_pow_subset_prodSet_cons (a := 1) (by decide) rfl hcoset
      (y_mem_normalSubgroup 2 3 (-1) hs)

/-- Nontrivial-subgroup non-vacuity witness for `card_mul_le_ncard_prodSet_mul_subgroup` in the
non-abelian group $G_{2,9}$ ($(m, n, s) = (2, 9, -1)$): taking `T = {x, x * y}` and the order-`3`
subgroup `M = Subgroup.zpowers (y ^ 3) ≤ N` satisfies `Disjoint T.prodSet M`, `1 < Nat.card M`,
and `6 ≤ (T.prodSet * M).ncard`. -/
theorem exists_coset_mul_witness_g29 :
    let hs : ((-1 : ℤ) : ZMod 9) ^ 2 = 1 := by decide
    ∃ (T : Multiset (BassMetacyclicGroup 2 9 (-1) hs))
      (M : Subgroup (BassMetacyclicGroup 2 9 (-1) hs)),
      T.card = 2 ∧
      M ≤ normalSubgroup 2 9 (-1) hs ∧
      Nat.card M = 3 ∧
      (T.map (quotientHom 2 9 (-1) hs)).IsMinimalProdOne ∧
      Disjoint T.prodSet (M : Set (BassMetacyclicGroup 2 9 (-1) hs)) ∧
      6 ≤ (T.prodSet * (M : Set (BassMetacyclicGroup 2 9 (-1) hs))).ncard := by
  intro hs
  have : Finite (BassMetacyclicGroup 2 9 (-1) hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; decide)
  let gx : BassMetacyclicGroup 2 9 (-1) hs := x 2 9 (-1) hs
  let gy : BassMetacyclicGroup 2 9 (-1) hs := y 2 9 (-1) hs
  let T : Multiset (BassMetacyclicGroup 2 9 (-1) hs) := gx ::ₘ {gx * gy}
  let M : Subgroup (BassMetacyclicGroup 2 9 (-1) hs) := Subgroup.zpowers (gy ^ 3)
  have hMN : M ≤ normalSubgroup 2 9 (-1) hs := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (y_mem_normalSubgroup 2 9 (-1) hs) 3
  have hcardM : Nat.card M = 3 := by
    rw [Nat.card_zpowers, orderOf_pow gy, orderOf_y]
    decide
  have hmin : (T.map (quotientHom 2 9 (-1) hs)).IsMinimalProdOne := by
    rw [← Multiset.isMinimalProdOne_map_mulEquiv_iff (quotientEquiv 2 9 (-1) hs)]
    have hqx : quotientEquiv 2 9 (-1) hs (quotientHom 2 9 (-1) hs gx) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [quotientEquiv_quotientHom, right_x]
    have hqxy : quotientEquiv 2 9 (-1) hs (quotientHom 2 9 (-1) hs (gx * gy)) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [map_mul, quotientHom_y_eq_one, mul_one, hqx]
    have hmap_eq : ((T.map (quotientHom 2 9 (-1) hs)).map (quotientEquiv 2 9 (-1) hs)) =
        {Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)} := by
      dsimp only [T]
      rw [Multiset.map_cons, Multiset.map_singleton, Multiset.map_cons, Multiset.map_singleton,
        hqx, hqxy, Multiset.insert_eq_cons]
    rw [hmap_eq]
    exact isMinimalProdOne_pair_ne_one (by decide) (by decide)
  have hdisj : Disjoint T.prodSet (M : Set (BassMetacyclicGroup 2 9 (-1) hs)) := by
    rw [Set.disjoint_left]
    rintro g ⟨l, hl, rfl⟩ hgM
    have hperm : l.Perm [gx, gx * gy] := Multiset.coe_eq_coe.mp hl
    have hy_not_M : gy ∉ M := by
      intro hyM
      have hle : Subgroup.zpowers gy ≤ M := Subgroup.zpowers_le.mpr hyM
      have hcard_le : Nat.card (Subgroup.zpowers gy) ≤ Nat.card M :=
        Subgroup.card_le_of_le hle
      rw [Nat.card_zpowers, orderOf_y, hcardM] at hcard_le
      omega
    rcases perm_pair_cases hperm with rfl | rfl
    · have hp : [gx, gx * gy].prod = gy := by
        calc [gx, gx * gy].prod = gx ^ 2 * gy := by simp [sq, mul_assoc]
          _ = gy := by rw [x_pow_m, one_mul]
      exact hy_not_M (hp ▸ hgM)
    · have hp : [gx * gy, gx].prod = gy⁻¹ := by
        calc [gx * gy, gx].prod = gx * gy * gx := by simp
          _ = gx ^ 2 * (gx⁻¹ * gy * gx) := by
              rw [sq]; group
          _ = gy ^ (-1 : ℤ) := by rw [x_pow_m, one_mul, inv_x_mul_y_mul_x]
          _ = gy⁻¹ := zpow_neg_one gy
      exact hy_not_M (M.inv_mem_iff.mp (hp ▸ hgM))
  refine ⟨T, M, rfl, hMN, hcardM, hmin, hdisj, ?_⟩
  have hbound := card_mul_le_ncard_prodSet_mul_subgroup witness29_orderOf_prime hmin hdisj
  have hcT : T.card = 2 := rfl
  rw [hcT, hcardM] at hbound
  exact hbound

/-- Non-vacuity witness for `card_le_ncard_subseqProdSet_inter_normalSubgroup` in the non-dihedral
non-abelian group $G_{3,7}$ ($(m, n, s) = (3, 7, 2)$): the sequence `S = {x, x, x * y}` is
product-one-free, projects to a product-one sequence in $G_{3,7} \mathbin{\!/\!} N$, and satisfies
`3 ≤ (S.subseqProdSet ∩ N).ncard`. -/
theorem exists_subseqProd_witness_g37 :
    let hs : ((2 : ℤ) : ZMod 7) ^ 3 = 1 := by decide
    ∃ S : Multiset (BassMetacyclicGroup 3 7 2 hs),
      S.card = 3 ∧
      S.IsProdOneFree ∧
      (S.map (quotientHom 3 7 2 hs)).IsProdOne ∧
      3 ≤ (S.subseqProdSet ∩
        (normalSubgroup 3 7 2 hs : Set (BassMetacyclicGroup 3 7 2 hs))).ncard := by
  intro hs
  let gx : BassMetacyclicGroup 3 7 2 hs := x 3 7 2 hs
  let gy : BassMetacyclicGroup 3 7 2 hs := y 3 7 2 hs
  let S : Multiset (BassMetacyclicGroup 3 7 2 hs) := gx ::ₘ gx ::ₘ {gx * gy}
  have hqx_all : ∀ g ∈ S, quotientEquiv 3 7 2 hs (quotientHom 3 7 2 hs g) =
      Multiplicative.ofAdd (1 : ZMod 3) := by
    intro g hg
    simp only [S, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · simp [gx]
    · simp [gx]
    · rw [map_mul, map_mul, quotientHom_y_eq_one, map_one, mul_one]; simp [gx]
  have hmap : (S.map (quotientHom 3 7 2 hs)).IsProdOne := by
    rw [← Multiset.isProdOne_map_mulEquiv_iff (quotientEquiv 3 7 2 hs),
      Multiset.isProdOne_iff_prod_eq_one]
    have hmap_eq : ((S.map (quotientHom 3 7 2 hs)).map (quotientEquiv 3 7 2 hs)) =
        Multiset.replicate 3 (Multiplicative.ofAdd (1 : ZMod 3)) := by
      have h1 : quotientEquiv 3 7 2 hs (quotientHom 3 7 2 hs gx) =
          Multiplicative.ofAdd (1 : ZMod 3) := hqx_all gx (by simp [S])
      have h2 : quotientEquiv 3 7 2 hs (quotientHom 3 7 2 hs (gx * gy)) =
          Multiplicative.ofAdd (1 : ZMod 3) := hqx_all (gx * gy) (by simp [S])
      dsimp only [S]
      rw [Multiset.map_map]
      simp only [Function.comp_apply, Multiset.map_cons, Multiset.map_singleton, h1, h2]
      rfl
    rw [hmap_eq, Multiset.prod_replicate]
    decide
  have hfree : S.IsProdOneFree := by
    rw [Multiset.isProdOneFree_iff_forall_subseq]
    intro U hUS hUne hU1
    have hUcard_le : U.card ≤ 3 := Multiset.card_le_card hUS
    have hUcard_pos : 0 < U.card := Multiset.card_pos.mpr hUne
    have hU_div3 : U.card = 3 := by
      have hqU : ((U.map (quotientHom 3 7 2 hs)).map (quotientEquiv 3 7 2 hs)) =
          Multiset.replicate U.card (Multiplicative.ofAdd (1 : ZMod 3)) := by
        rw [Multiset.map_map]
        refine Multiset.eq_replicate.mpr ⟨by simp, fun z hz ↦ ?_⟩
        obtain ⟨g, hgU, rfl⟩ := Multiset.mem_map.mp hz
        exact hqx_all g (Multiset.mem_of_le hUS hgU)
      have h1 : (Multiset.replicate U.card (Multiplicative.ofAdd (1 : ZMod 3))).prod = 1 := by
        rw [← hqU, ← Multiset.isProdOne_iff_prod_eq_one]
        exact (hU1.map _).map _
      rw [Multiset.prod_replicate] at h1
      have hdvd : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) ∣ U.card :=
        orderOf_dvd_of_pow_eq_one h1
      have hord3 : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
        change addOrderOf (1 : ZMod 3) = 3
        exact ZMod.addOrderOf_one 3
      rw [hord3] at hdvd
      omega
    have hUeq : U = S := Multiset.eq_of_le_of_card_le hUS (by simp [S, hU_div3])
    subst hUeq
    obtain ⟨l, hlS, hl1⟩ := Multiset.isProdOne_iff.mp hU1
    have hxy_mem : gx * gy ∈ l := Multiset.mem_coe.mp (hlS ▸ by simp [S])
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hxy_mem
    have hlen_l : (l₁ ++ (gx * gy) :: l₂).length = 3 := by
      have hc := congrArg Multiset.card hlS; simpa [S] using hc
    have hgx_rest : ∀ z ∈ l₁ ++ l₂, z = gx := by
      intro z hz
      have hcoe : (gx * gy) ::ₘ ((l₁ ++ l₂ : List _) : Multiset _) =
          (gx * gy) ::ₘ gx ::ₘ {gx} := by
        calc (gx * gy) ::ₘ ((l₁ ++ l₂ : List _) : Multiset _)
            = ((l₁ ++ (gx * gy) :: l₂ : List _) : Multiset _) := by
                simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons]
          _ = S := hlS
          _ = (gx * gy) ::ₘ gx ::ₘ {gx} := by
                dsimp only [S]
                rw [← Multiset.cons_zero (gx * gy), ← Multiset.cons_zero gx,
                  Multiset.cons_swap gx (gx * gy), Multiset.cons_swap gx (gx * gy)]
      have hmem_pair : z ∈ (gx ::ₘ {gx} : Multiset _) := by
        have h2 := (Multiset.cons_inj_right (gx * gy)).mp hcoe
        rw [← h2]; exact Multiset.mem_coe.mpr hz
      simpa using hmem_pair
    have hl₁₂_len : (l₁ ++ l₂).length = 2 := by
      simp only [List.length_append, List.length_cons] at hlen_l
      rw [List.length_append]; omega
    have hrot1 : ((gx * gy) :: (l₂ ++ l₁)).prod = 1 := by
      have hrot := List.prod_rotate_eq_one_of_prod_eq_one hl1 l₁.length
      have hle_len : l₁.length ≤ (l₁ ++ (gx * gy) :: l₂).length := by simp
      rwa [List.rotate_eq_drop_append_take hle_len, List.drop_left, List.take_left] at hrot
    have hl₂₁_eq : l₂ ++ l₁ = [gx, gx] := by
      change l₂ ++ l₁ = List.replicate 2 gx
      refine List.eq_replicate_iff.mpr ⟨?_, fun z hz ↦ hgx_rest z ?_⟩
      · rw [List.length_append, add_comm, ← List.length_append, hl₁₂_len]
      · exact List.mem_append.mpr (List.mem_append.mp hz).symm
    rw [hl₂₁_eq] at hrot1
    have hprod_calc : [(gx * gy), gx, gx].prod = gy ^ 4 := by
      calc [(gx * gy), gx, gx].prod
          = gx * (gy * gx ^ 2) := by simp [sq, mul_assoc]
        _ = gx * (gx ^ 2 * gy ^ ((2 : ℤ) ^ 2)) := by
            rw [mul_x_pow_eq (y_mem_normalSubgroup 3 7 2 hs) 2]
        _ = (gx * gx ^ 2) * gy ^ 4 := by
            have h22 : ((2 : ℤ) ^ 2) = (4 : ℕ) := by norm_num
            rw [h22, zpow_natCast, ← mul_assoc]
        _ = gx ^ 3 * gy ^ 4 := by rw [← pow_succ']
        _ = gy ^ 4 := by rw [x_pow_m, one_mul]
    have hy4 : gy ^ 4 = 1 := hprod_calc.symm.trans hrot1
    have hdvd : orderOf gy ∣ 4 := orderOf_dvd_of_pow_eq_one hy4
    rw [orderOf_y] at hdvd
    omega
  refine ⟨S, rfl, hfree, hmap, ?_⟩
  exact card_le_ncard_subseqProdSet_inter_normalSubgroup witness37_orderOf_prime hfree hmap

end Witnesses

end BassMetacyclicGroup

end Papers.arxiv_2502_13409

end
