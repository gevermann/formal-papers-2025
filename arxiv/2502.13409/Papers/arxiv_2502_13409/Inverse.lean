module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, Yang Zhao, "On Bass' conjecture of the small Davenport constant", arXiv:2502.13409,
https://arxiv.org/abs/2502.13409 (DOI: https://doi.org/10.1016/j.jnt.2025.06.009).
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_13409.Group
public import PaperLib.Combinatorics.Additive.SmallDavenport

import Papers.arxiv_2502_13409.Conjugation
import Papers.arxiv_2502_13409.Direct
import Papers.arxiv_2502_13409.Reduction
import PaperLib.Combinatorics.Additive.KempermanProduct
import PaperLib.Combinatorics.Additive.Kneser

/-!
# Small Davenport Constant and Extremal Inverse Theorem for $G_{m,n}^\star$

This module establishes Bass' conjecture on the small Davenport constant
$\mathsf{d}(G_{m,n}^\star) = m + n - 2$ and solves the associated inverse problem characterizing
all product-one-free sequences of extremal length $m + n - 2$ over the split metacyclic group
$$G_{m,n}^\star = \langle x, y \mid x^m = y^n = 1,\; x^{-1} y x = y^s \rangle$$
under the prime-divisor multiplicative order condition $\mathrm{ord}_q(s) = m$ for every prime
divisor $q$ of $n$:

1. **Exact small Davenport constant**:
   `BassMetacyclicGroup.smallDavenport_eq` and
   `BassMetacyclicGroup.presentedGroup_smallDavenport_eq` prove
   $\mathsf{d}(G_{m,n}^\star) = m + n - 2$ both on `BassMetacyclicGroup m n s hs` and on the
   defining presentation `PresentedGroup (relators m n s)`.
2. **Extremal quotient decomposition and vanishing of $S_N$ when $k \ge 1$**:
   `BassMetacyclicGroup.extremal_prodOneFree_decomposition` decomposes any product-one-free
   sequence $S$ of length $m + n - 2$ ($m, n \ge 2$) into $S = W + S_N$ with $S_N$ in
   $N = \langle y \rangle$ and $W$ of length $k m + m - 1$ in a generating coset $x^a N$
   ($\gcd(a, m) = 1$); `BassMetacyclicGroup.claimA_of_k_ge_one` proves that $k \ge 1$ forces
   $S_N = 0$, $S = W$, $|S| = (k + 1) m - 1$, and $n = k m + 1$.
3. **Complete inverse characterization**:
   `BassMetacyclicGroup.isProdOneFree_form_a_iff`,
   `BassMetacyclicGroup.isProdOneFree_g23_iff`,
   `BassMetacyclicGroup.isProdOneFree_iff_of_card_eq`, and
   `BassMetacyclicGroup.presentedGroup_isProdOneFree_iff_of_card_eq` characterize all
   product-one-free sequences of length $m + n - 2$ in the general case
   $G_{m,n}^\star \not\cong G_{2,3}$ and in the exceptional case $G_{m,n}^\star \cong G_{2,3}$,
   together with concrete intended-domain instantiations on $(2, 3, -1)$, $(3, 7, 2)$,
   $(2, 9, -1)$, and $(3, 133, 11)$.

## Main declarations

* `BassMetacyclicGroup.smallDavenport_le`, `BassMetacyclicGroup.smallDavenport_eq`,
  `BassMetacyclicGroup.presentedGroup_smallDavenport_eq`: exact evaluation
  $\mathsf{d}(G_{m,n}^\star) = m + n - 2$ on `BassMetacyclicGroup` and `PresentedGroup`.
* `BassMetacyclicGroup.extremal_prodOneFree_decomposition`,
  `BassMetacyclicGroup.claimA_of_k_ge_one`: maximal product-one quotient decomposition
  $S = W + S_N$ and elimination of $S_N \neq 0$ when $k \ge 1$.
* `BassMetacyclicGroup.isProdOneFree_form_a_iff`,
  `BassMetacyclicGroup.isProdOneFree_g23_iff`,
  `BassMetacyclicGroup.isProdOneFree_iff_of_card_eq`,
  `BassMetacyclicGroup.presentedGroup_isProdOneFree_iff_of_card_eq`: full inverse characterization
  of product-one-free sequences of length $\mathsf{d}(G_{m,n}^\star) = m + n - 2$.
* `BassMetacyclicGroup.witness23_smallDavenport_eq`,
  `BassMetacyclicGroup.witness37_smallDavenport_eq`,
  `BassMetacyclicGroup.witness29_smallDavenport_eq`,
  `BassMetacyclicGroup.witness3_133_smallDavenport_eq`,
  `BassMetacyclicGroup.witness23_inverse_reflections`,
  `BassMetacyclicGroup.witness3_133_inverse_form_a`: concrete non-abelian intended-domain
  instantiations across prime, prime-power, and composite moduli.

## Source correspondence

* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  `arXiv:2502.13409`:
  * `\label{d(Gmnstar)}`, `\label{equation 1 notin Pi(S)}`:
    `BassMetacyclicGroup.smallDavenport_le`, `BassMetacyclicGroup.smallDavenport_eq`,
    `BassMetacyclicGroup.presentedGroup_smallDavenport_eq`.
  * `\label{equation length|S|=m+n-2}`, `\label{equation ST-1=m-1}`,
    `\label{equation gcdam=1}`, `\label{equation all terms from N or}`,
    `\label{equation form of W}`, `\label{equation t=length of W}`:
    `BassMetacyclicGroup.extremal_prodOneFree_decomposition`.
  * Claim A (`main.tex`, lines 373–425; `\label{equation length T1=m}`,
    `\label{equation card pi(T1) geq T1}`, `\label{equation piprowith1uetc}`,
    `\label{equation cadpi(T1u)geq 2m}`, `\label{equation length T2=(k-1)m}`,
    `\label{equation pi SnuT2capNgeq}`):
    `BassMetacyclicGroup.claimA_of_k_ge_one`.
  * `\label{equation factorization of W}`, `\label{equation 1 geq m}`,
    `\label{equation 2 geq (k-1)m}`, `\label{equation car Pim(T0)=m}`,
    `\label{inversed(G)}`:
    `BassMetacyclicGroup.isProdOneFree_form_a_iff`,
    `BassMetacyclicGroup.isProdOneFree_g23_iff`,
    `BassMetacyclicGroup.isProdOneFree_iff_of_card_eq`,
    `BassMetacyclicGroup.presentedGroup_isProdOneFree_iff_of_card_eq`.
-/

public section

open scoped Pointwise Finset

namespace Papers.arxiv_2502_13409

namespace BassMetacyclicGroup

/-! ### 1. Combinatorial Helpers -/

section Helpers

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

private lemma exists_submultiset_of_le_card {α : Type*} {S : Multiset α} {k : ℕ}
    (hk : k ≤ S.card) : ∃ T ≤ S, T.card = k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hkl : k ≤ l.length := hk
  exact ⟨(l.take k : List α), Multiset.coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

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

private lemma multiset_sub_eq_of_add_eq {α : Type*} [DecidableEq α] {A B C : Multiset α}
    (h : A + B = C) : C - A = B := by
  ext x
  have hx := congrArg (Multiset.count x) h
  rw [Multiset.count_add] at hx
  rw [Multiset.count_sub]
  omega

private lemma exists_max_card_isProdOne_map_quotient {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} (S : Multiset (BassMetacyclicGroup m n s hs)) :
    ∃ T ≤ S, (T.map (quotientHom m n s hs)).IsProdOne ∧
      (∀ U ≤ S, (U.map (quotientHom m n s hs)).IsProdOne → U.card ≤ T.card) ∧
      ((S - T).map (quotientHom m n s hs)).IsProdOneFree ∧
      (S - T).card ≤ m - 1 := by
  classical
  have : Finite (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_quotient]; exact NeZero.ne m)
  obtain ⟨T', hT'le, hT'1, hT'max, hR'free⟩ :=
    Multiset.exists_max_card_isProdOne_subseq (S.map (quotientHom m n s hs))
  obtain ⟨T, hTS, hTmap⟩ := exists_le_of_le_map (quotientHom m n s hs) hT'le
  have hsub_map : (S - T).map (quotientHom m n s hs) = S.map (quotientHom m n s hs) - T' := by
    have hadd : T' + (S - T).map (quotientHom m n s hs) = S.map (quotientHom m n s hs) := by
      rw [← hTmap, ← Multiset.map_add, add_tsub_cancel_of_le hTS]
    exact (multiset_sub_eq_of_add_eq hadd).symm
  have hRfree : ((S - T).map (quotientHom m n s hs)).IsProdOneFree := by
    rwa [hsub_map]
  have hd_quot :
      Group.smallDavenport (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) = m - 1 := by
    rw [Group.smallDavenport_eq_card_sub_one_of_isCyclic, natCard_quotient]
  have hRcard : (S - T).card ≤ m - 1 := by
    have hle := Group.card_le_smallDavenport_of_isProdOneFree hRfree
    rwa [Multiset.card_map, hd_quot] at hle
  refine ⟨T, hTS, hTmap.symm ▸ hT'1, fun U hUS hU1 ↦ ?_, hRfree, hRcard⟩
  have hle := hT'max (U.map (quotientHom m n s hs)) (Multiset.map_le_map hUS) hU1
  rwa [← hTmap, Multiset.card_map, Multiset.card_map] at hle

private lemma ncard_subseqProdSet_inter_normalSubgroup_le_sub_one {m n : ℕ} {s : ℤ}
    [NeZero m] [NeZero n] {hs : (s : ZMod n) ^ m = 1}
    {T : Multiset (BassMetacyclicGroup m n s hs)} (hT : T.IsProdOneFree) :
    (T.subseqProdSet ∩
      (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard ≤ n - 1 := by
  have : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  have hsub :
      T.subseqProdSet ∩ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) ⊆
        (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) \ {1} := by
    rintro g ⟨hgT, hgN⟩
    exact ⟨hgN, fun h1 ↦ Multiset.isProdOneFree_iff.mp hT (h1 ▸ hgT)⟩
  have hN_card : ((normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) \ {1}).ncard =
      n - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem
        (show (1 : BassMetacyclicGroup m n s hs) ∈
          (normalSubgroup m n s hs : Set _) from (normalSubgroup m n s hs).one_mem),
      ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (natCard_normalSubgroup m n s hs)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hN_card

private lemma isMinimalProdOne_map_of_coset_card {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {a : ℕ} (ha : Nat.Coprime a m)
    {T : Multiset (BassMetacyclicGroup m n s hs)} (hcard : T.card = m)
    (hcoset : ∀ g ∈ T, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a)) :
    (T.map (quotientHom m n s hs)).IsMinimalProdOne := by
  rw [← Multiset.isMinimalProdOne_map_mulEquiv_iff (quotientEquiv m n s hs)]
  let z : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m) ^ a
  have hord_z : orderOf z = m := by
    have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
      change addOrderOf (1 : ZMod m) = m
      exact ZMod.addOrderOf_one m
    rw [orderOf_pow, hord1, ha.symm.gcd_eq_one, Nat.div_one]
  have hmap_eq : ((T.map (quotientHom m n s hs)).map (quotientEquiv m n s hs)) =
      Multiset.replicate m z := by
    rw [Multiset.map_map]
    refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun w hw ↦ ?_⟩
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hw
    change quotientEquiv m n s hs (quotientHom m n s hs g) = z
    rw [hcoset g hg, map_pow, map_pow, quotientEquiv_quotientHom, right_x]
  rw [hmap_eq]
  have hm_ne : Multiset.replicate m z ≠ 0 := by
    intro h0
    have hc := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at hc
    exact NeZero.ne m hc
  have hprod1 : (Multiset.replicate m z).IsProdOne := by
    rw [Multiset.isProdOne_replicate, ← orderOf_dvd_iff_pow_eq_one]
    exact dvd_of_eq hord_z
  refine Multiset.isMinimalProdOne_iff.mpr ⟨hm_ne, hprod1, fun U V hUV hU1 hV1 ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hU0, hV0⟩ := hnot
  have hUpos : 0 < U.card := Multiset.card_pos.mpr hU0
  have hVpos : 0 < V.card := Multiset.card_pos.mpr hV0
  have hsum : U.card + V.card = m := by
    have hc := congrArg Multiset.card hUV
    rw [Multiset.card_replicate, Multiset.card_add] at hc
    exact hc.symm
  have hUrep : U = Multiset.replicate U.card z := by
    refine Multiset.eq_replicate.mpr ⟨rfl, fun u hu ↦ ?_⟩
    have hmem : u ∈ Multiset.replicate m z := by
      rw [hUV]; exact Multiset.mem_add.mpr (Or.inl hu)
    exact Multiset.eq_of_mem_replicate hmem
  rw [hUrep, Multiset.isProdOne_replicate] at hU1
  have hdvd : m ∣ U.card := (dvd_of_eq hord_z.symm).trans (orderOf_dvd_of_pow_eq_one hU1)
  have hge : m ≤ U.card := Nat.le_of_dvd hUpos hdvd
  omega

private lemma isProdOne_map_of_coset_mul_card {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {a k : ℕ}
    {T : Multiset (BassMetacyclicGroup m n s hs)} (hcard : T.card = k * m)
    (hcoset : ∀ g ∈ T, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a)) :
    (T.map (quotientHom m n s hs)).IsProdOne := by
  rw [← Multiset.isProdOne_map_mulEquiv_iff (quotientEquiv m n s hs),
    Multiset.isProdOne_iff_prod_eq_one]
  let z : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m) ^ a
  have hzm : z ^ m = 1 := by
    dsimp only [z]
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 : Multiplicative.ofAdd (1 : ZMod m) ^ m = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one]
      have ho : orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
        change addOrderOf (1 : ZMod m) = m
        exact ZMod.addOrderOf_one m
      exact dvd_of_eq ho
    rw [h1, one_pow]
  have hmap_eq : ((T.map (quotientHom m n s hs)).map (quotientEquiv m n s hs)) =
      Multiset.replicate (k * m) z := by
    rw [Multiset.map_map]
    refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun w hw ↦ ?_⟩
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hw
    change quotientEquiv m n s hs (quotientHom m n s hs g) = z
    rw [hcoset g hg, map_pow, map_pow, quotientEquiv_quotientHom, right_x]
  rw [hmap_eq, Multiset.prod_replicate, mul_comm, pow_mul, hzm, one_pow]

private lemma exists_fin_map_y_pow_of_coset {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1} {a : ℕ} {W : Multiset (BassMetacyclicGroup m n s hs)}
    (hcard : W.card = m - 1)
    (hcoset : ∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h) :
    ∃ b : Fin (m - 1) → ℕ,
      W = Finset.univ.val.map (fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) := by
  obtain ⟨l, hW_eq⟩ := Quot.exists_rep W
  have hW_coe : W = (l : Multiset (BassMetacyclicGroup m n s hs)) := hW_eq.symm
  have hlen : l.length = m - 1 := by
    rw [← Multiset.coe_card, ← hW_coe, hcard]
  have hex_b : ∀ i : Fin (m - 1), ∃ bi : ℕ,
      l.get (i.cast hlen.symm) = x m n s hs ^ a * y m n s hs ^ bi := by
    intro i
    have hg_mem : l.get (i.cast hlen.symm) ∈ W := by
      rw [hW_coe]
      exact Multiset.mem_coe.mpr (List.get_mem l _)
    obtain ⟨h, hh, hgeq⟩ := hcoset (l.get (i.cast hlen.symm)) hg_mem
    let c : ℕ := (Multiplicative.toAdd h.left).val
    have hyc : y m n s hs ^ c = h := by
      rw [y_pow_eq_inl]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [c])) hh.symm
    exact ⟨c, by rw [hgeq, hyc]⟩
  choose b hb using hex_b
  refine ⟨b, ?_⟩
  have hl_eq : l = List.ofFn (fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) := by
    apply List.ext_get (by simp [hlen])
    intro i hi1 hi2
    rw [List.get_ofFn]
    have hi_lt : i < m - 1 := by simpa using hi2
    exact hb ⟨i, hi_lt⟩
  rw [hW_coe, hl_eq, List.ofFn_eq_map, ← Multiset.map_coe]
  rfl

end Helpers

/-! ### 2. Exact Small Davenport Constant (Theorem 1.1) -/

section SmallDavenport

/-- Upper bound $\mathsf{d}(G_{m,n}^\star) \le m + n - 2$: under the prime-divisor order condition
$\mathrm{ord}_q(s) = m$ for all primes $q \mid n$, every product-one-free sequence over
`BassMetacyclicGroup m n s hs` has cardinality at most $m + n - 2$. -/
theorem smallDavenport_le {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    Group.smallDavenport (BassMetacyclicGroup m n s hs) ≤ m + n - 2 := by
  have : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  rw [Group.smallDavenport_le_iff]
  intro S hS
  by_contra hgt
  have hScard_ge : m + n - 1 ≤ S.card := by omega
  obtain ⟨T, hTS, hT1, -, -, hRcard⟩ := exists_max_card_isProdOne_map_quotient S
  have hTfree : T.IsProdOneFree := hS.mono hTS
  have hTcard_le : T.card ≤ n - 1 :=
    (card_le_ncard_subseqProdSet_inter_normalSubgroup hord_q hTfree hT1).trans
      (ncard_subseqProdSet_inter_normalSubgroup_le_sub_one hTfree)
  have hsum : T.card + (S - T).card = S.card := by
    rw [← Multiset.card_add, add_tsub_cancel_of_le hTS]
  have hm_pos : 1 ≤ m := NeZero.pos m
  have hn_pos : 1 ≤ n := NeZero.pos n
  omega

/-- **Bass' conjecture for $G_{m,n}^\star$**: for any positive integers $m, n$ and integer $s$ with
$s^m \equiv 1 \pmod n$ such that $s$ has multiplicative order $m$ modulo every prime divisor $q$ of
$n$, the small Davenport constant of `BassMetacyclicGroup m n s hs` equals $m + n - 2$. -/
theorem smallDavenport_eq {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    Group.smallDavenport (BassMetacyclicGroup m n s hs) = m + n - 2 :=
  le_antisymm (smallDavenport_le hord_q) (le_smallDavenport m n s hs)

/-- Presentation form of Bass' conjecture on `PresentedGroup (relators m n s)`: under the
prime-divisor order condition $\mathrm{ord}_q(s) = m$ for all primes $q \mid n$,
$\mathsf{d}(\langle x, y \mid x^m = y^n = 1, x^{-1} y x = y^s \rangle) = m + n - 2$. -/
theorem presentedGroup_smallDavenport_eq {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1)
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    Group.smallDavenport (PresentedGroup (relators m n s)) = m + n - 2 := by
  have : Finite (PresentedGroup (relators m n s)) := presentedFinite m n s
  have : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  rw [Group.smallDavenport_congr (presentedEquiv m n s hs)]
  exact smallDavenport_eq hord_q

end SmallDavenport

/-! ### 3. Extremal Decomposition and Claim A -/

section ClaimA

/-- **Extremal quotient decomposition**: if $m, n \ge 2$ and $S$ is a product-one-free sequence of
length $m + n - 2$ over `BassMetacyclicGroup m n s hs` (under $\mathrm{ord}_q(s) = m$ for all
primes $q \mid n$), then $S$ splits uniquely into $S = W + S_N$ where $S_N$ consists of elements of
`normalSubgroup m n s hs` and $W$ has length $k * m + m - 1$ ($k * m \le n - 1$) inside a single
generating coset $x^a N$ ($1 \le a \le m - 1$, $\gcd(a, m) = 1$). -/
theorem extremal_prodOneFree_decomposition {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Multiset (BassMetacyclicGroup m n s hs)}
    (hS : S.IsProdOneFree) (hcard : S.card = m + n - 2) :
    ∃ (a k : ℕ) (W S_N : Multiset (BassMetacyclicGroup m n s hs)),
      1 ≤ a ∧ a ≤ m - 1 ∧ Nat.Coprime a m ∧
      k * m ≤ n - 1 ∧
      S = W + S_N ∧
      (∀ u ∈ S_N, u ∈ normalSubgroup m n s hs) ∧
      (∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h) ∧
      W.card = k * m + m - 1 := by
  classical
  have hfin_Q : Finite (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_quotient]; exact NeZero.ne m)
  obtain ⟨T, hTS, hT1, hTmax, hRfree, hRcard_le⟩ := exists_max_card_isProdOne_map_quotient S
  have hTfree : T.IsProdOneFree := hS.mono hTS
  have hTcard_le : T.card ≤ n - 1 :=
    (card_le_ncard_subseqProdSet_inter_normalSubgroup hord_q hTfree hT1).trans
      (ncard_subseqProdSet_inter_normalSubgroup_le_sub_one hTfree)
  have hsum_ST : T.card + (S - T).card = m + n - 2 := by
    rw [← Multiset.card_add, add_tsub_cancel_of_le hTS, hcard]
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hRcard : (S - T).card = m - 1 := by omega
  have hTcard : T.card = n - 1 := by omega
  let φ := quotientHom m n s hs
  have hQ_ge2 : 2 ≤ Nat.card (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) := by
    rw [natCard_quotient]; exact hm
  have hRmap_card :
      ((S - T).map φ).card =
        Nat.card (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) - 1 := by
    rw [Multiset.card_map, hRcard, natCard_quotient]
  have hR_rep_ex :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m - 1 ∧ Nat.Coprime k m ∧
        (S - T).map φ = Multiset.replicate (m - 1) (φ (x m n s hs) ^ k) := by
    obtain ⟨a, ha1, ha_le, ha_cop, hrep⟩ :=
      Multiset.exists_replicate_pow_of_isProdOneFree_isCyclic hQ_ge2
        (zpowers_quotientHom_x m n s hs) hRfree hRmap_card
    rw [natCard_quotient] at ha_le ha_cop hrep
    exact ⟨a, ha1, ha_le, ha_cop, hrep⟩
  obtain ⟨a, ha1, ha_le, ha_cop, hR_rep⟩ := hR_rep_ex
  have hsupp : ∀ g ∈ S, φ g = 1 ∨ φ g = φ (x m n s hs ^ a) := by
    let _ : CommGroup (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) :=
      { (inferInstance : Group (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs)) with
        mul_comm := isMulCommutative_quotient m n s hs |>.is_comm.comm }
    intro g hgS
    by_cases hg1 : φ g = 1
    · exact Or.inl hg1
    · right
      have hsub_map : S.map φ - T.map φ = (S - T).map φ :=
        multiset_sub_eq_of_add_eq (by rw [← Multiset.map_add, add_tsub_cancel_of_le hTS])
      have hd_quot :
          Group.smallDavenport (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) =
            m - 1 := by
        rw [Group.smallDavenport_eq_card_sub_one_of_isCyclic, natCard_quotient]
      have hmax_map : ∀ U' ≤ S.map φ, U'.IsProdOne → U'.card ≤ (T.map φ).card := by
        intro U' hU' hU'1
        obtain ⟨U, hUS, rfl⟩ := exists_le_of_le_map φ hU'
        simpa using hTmax U hUS hU'1
      have hcard_gz :
          (T.map φ).card +
            Group.smallDavenport (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) =
          (S.map φ).card := by
        rw [Multiset.card_map, Multiset.card_map, hd_quot, hTcard, hcard]
        omega
      have hmem_sub : φ g ∈ S.map φ - T.map φ :=
        Multiset.mem_sub_of_max_card_isProdOne (Multiset.map_le_map hTS) hT1 hmax_map hcard_gz hg1
          (Multiset.mem_map_of_mem φ hgS)
      rw [hsub_map, hR_rep, ← map_pow] at hmem_sub
      exact Multiset.eq_of_mem_replicate hmem_sub
  let S_N := S.filter (fun g ↦ g ∈ normalSubgroup m n s hs)
  let W := S.filter (fun g ↦ g ∉ normalSubgroup m n s hs)
  have hSW : S = W + S_N := by
    rw [add_comm]
    exact (Multiset.filter_add_not (fun g ↦ g ∈ normalSubgroup m n s hs) S).symm
  have hS_N_mem : ∀ u ∈ S_N, u ∈ normalSubgroup m n s hs :=
    fun _ hu ↦ (Multiset.mem_filter.mp hu).2
  have hW_coset_φ : ∀ g ∈ W, φ g = φ (x m n s hs ^ a) := by
    intro g hgW
    obtain ⟨hgS, hgnotN⟩ := Multiset.mem_filter.mp hgW
    rcases hsupp g hgS with h1 | hxa
    · exact absurd ((quotientHom_eq_one_iff g).mp h1) hgnotN
    · exact hxa
  have hW_coset : ∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h := by
    intro g hgW
    have hφ : φ ((x m n s hs ^ a)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hW_coset_φ g hgW, inv_mul_cancel]
    exact ⟨(x m n s hs ^ a)⁻¹ * g, (quotientHom_eq_one_iff _).mp hφ, by group⟩
  have hR_le_W : S - T ≤ W := by
    have hR_le_S : S - T ≤ S := Multiset.sub_le_self S T
    rw [Multiset.le_iff_count]
    intro g
    by_cases hgN : g ∈ normalSubgroup m n s hs
    · have hnotR : g ∉ S - T := by
        intro hgR
        have hmem_map : φ g ∈ (S - T).map φ := Multiset.mem_map_of_mem φ hgR
        rw [hR_rep, ← map_pow] at hmem_map
        have hφ_eq : φ g = φ (x m n s hs ^ a) := Multiset.eq_of_mem_replicate hmem_map
        have h1 : φ g = 1 := (quotientHom_eq_one_iff g).mpr hgN
        have hxa1 : (φ (x m n s hs)) ^ a = 1 := by rw [← map_pow, ← hφ_eq, h1]
        have hdvd : m ∣ a := by
          rw [← orderOf_quotientHom_x m n s hs]
          exact orderOf_dvd_of_pow_eq_one hxa1
        have hm1 : m ∣ 1 := by
          rw [← ha_cop.gcd_eq_one]
          exact Nat.dvd_gcd hdvd (dvd_refl m)
        have := Nat.le_of_dvd Nat.one_pos hm1
        omega
      rw [Multiset.count_eq_zero.mpr hnotR]
      exact Nat.zero_le _
    · have hW_cnt : W.count g = S.count g :=
        Multiset.count_filter_of_pos (p := fun z ↦ z ∉ normalSubgroup m n s hs) hgN
      rw [hW_cnt]
      exact Multiset.count_le_of_le g hR_le_S
  have hW_ge : m - 1 ≤ W.card := by
    rw [← hRcard]
    exact Multiset.card_le_card hR_le_W
  let k : ℕ := W.card / m
  have hW_mod_eq : W.card = k * m + m - 1 := by
    let r : ℕ := W.card % m
    have hdiv : W.card = k * m + r := by
      have := Nat.div_add_mod W.card m
      dsimp only [k, r]
      linarith
    have hr_lt : r < m := Nat.mod_lt W.card (NeZero.pos m)
    obtain ⟨W₀, hW₀_le, hW₀_card⟩ :=
      exists_submultiset_of_le_card (S := W) (k := k * m) (by omega)
    have hU_le_S : W₀ + S_N ≤ S := by
      rw [hSW]
      exact add_le_add hW₀_le le_rfl
    have hW₀_map1 : (W₀.map φ).IsProdOne :=
      isProdOne_map_of_coset_mul_card hW₀_card
        (fun g hg ↦ hW_coset_φ g (Multiset.mem_of_le hW₀_le hg))
    have hSN_map1 : (S_N.map φ).IsProdOne := by
      have hrep1 : S_N.map φ = Multiset.replicate S_N.card 1 := by
        refine Multiset.eq_replicate.mpr ⟨Multiset.card_map φ S_N, fun z hz ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hz
        exact (quotientHom_eq_one_iff u).mpr (hS_N_mem u hu)
      rw [hrep1, Multiset.isProdOne_replicate, one_pow]
    have hU_map1 : ((W₀ + S_N).map φ).IsProdOne := by
      rw [Multiset.map_add]
      exact hW₀_map1.add hSN_map1
    have hU_le_T : (W₀ + S_N).card ≤ T.card := hTmax (W₀ + S_N) hU_le_S hU_map1
    have hSW_card : W.card + S_N.card = m + n - 2 := by
      rw [← Multiset.card_add, ← hSW, hcard]
    rw [Multiset.card_add, hW₀_card, hTcard] at hU_le_T
    have hr_ge : m - 1 ≤ r := by omega
    have hr_eq : r = m - 1 := by omega
    omega
  have hkm_le : k * m ≤ n - 1 := by
    have hSW_card : W.card + S_N.card = m + n - 2 := by
      rw [← Multiset.card_add, ← hSW, hcard]
    omega
  exact ⟨a, k, W, S_N, ha1, ha_le, ha_cop, hkm_le, hSW, hS_N_mem, hW_coset, hW_mod_eq⟩

private lemma two_mul_le_ncard_subseqProdSet_inter_cons {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {a : ℕ} (ha : Nat.Coprime a m)
    {T₁ : Multiset (BassMetacyclicGroup m n s hs)} (hT₁_card : T₁.card = m)
    (hT₁_coset : ∀ g ∈ T₁, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h)
    {u : BassMetacyclicGroup m n s hs} (huN : u ∈ normalSubgroup m n s hs)
    (hfree : (u ::ₘ T₁).IsProdOneFree) :
    2 * m ≤
      ((u ::ₘ T₁).subseqProdSet ∩
        (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard := by
  classical
  have hfin_G : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  have hT₁_free : T₁.IsProdOneFree := hfree.mono (Multiset.le_cons_self T₁ u)
  have hu_ne1 : u ≠ 1 := hfree.ne_one_of_mem (Multiset.mem_cons_self u T₁)
  have hT₁_coset_φ :
      ∀ g ∈ T₁, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a) := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := hT₁_coset g hg
    rw [map_mul, (quotientHom_eq_one_iff h).mpr hh, mul_one]
  have hT₁_min : (T₁.map (quotientHom m n s hs)).IsMinimalProdOne :=
    isMinimalProdOne_map_of_coset_card ha hT₁_card hT₁_coset_φ
  have hT₁_sub_N :
      T₁.prodSet ⊆ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) :=
    prodSet_subset_normalSubgroup_of_isProdOne_map hT₁_min.isProdOne
  have h1_not_T₁ : (1 : BassMetacyclicGroup m n s hs) ∉ T₁.prodSet := by
    intro h1
    exact (hT₁_free.not_isProdOne_of_ne_zero
      (Multiset.card_pos.mp (by omega : 0 < T₁.card))) (Multiset.isProdOne_iff_mem_prodSet.mpr h1)
  have hT₁_prod_ge : m ≤ T₁.prodSet.ncard := by
    have := card_le_ncard_prodSet_of_isMinimalProdOne_map hord_q hT₁_min h1_not_T₁
    rwa [hT₁_card] at this
  let e := normalSubgroupMulEquiv m n s hs
  let inl : Multiplicative (ZMod n) →* BassMetacyclicGroup m n s hs :=
    (normalSubgroup m n s hs).subtype.comp e.symm.toMonoidHom
  have hinl_inj : Function.Injective inl :=
    (normalSubgroup m n s hs).subtype_injective.comp e.symm.injective
  have hinl_eq : ∀ {g : BassMetacyclicGroup m n s hs} (hg : g ∈ normalSubgroup m n s hs),
      inl (e ⟨g, hg⟩) = g :=
    fun hg ↦ congrArg Subtype.val (e.symm_apply_apply ⟨_, hg⟩)
  let A : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter (fun z ↦ inl z ∈ T₁.prodSet)
  let Uorb : Finset (Multiplicative (ZMod n)) :=
    insert 1 ((Finset.range m).image (fun i ↦ e ⟨u, huN⟩ ^ (s ^ i)))
  have hA_coe : inl '' (A : Set (Multiplicative (ZMod n))) = T₁.prodSet := by
    ext g
    simp only [Set.mem_image, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hg ↦ ⟨e ⟨g, hT₁_sub_N hg⟩, ?_, hinl_eq _⟩⟩
    rwa [hinl_eq]
  have hA_card : m ≤ #A := by
    have hc : (inl '' (A : Set _)).ncard = #A := by
      rw [Set.ncard_image_of_injective _ hinl_inj, Set.ncard_coe_finset]
    rw [hA_coe] at hc
    exact hc ▸ hT₁_prod_ge
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hU_ne : Uorb.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hU_card : #Uorb = m + 1 := by
    have h1_not : (1 : Multiplicative (ZMod n)) ∉
        (Finset.range m).image (fun i ↦ e ⟨u, huN⟩ ^ (s ^ i)) := by
      rw [Finset.mem_image]
      rintro ⟨i, hi, hi1⟩
      have hu_i1 : u ^ (s ^ i) = 1 := by
        have := congrArg inl hi1
        rwa [map_zpow, hinl_eq huN, map_one] at this
      exact zpow_pow_ne_one_of_ne_one huN hu_ne1 i (Finset.mem_range.mp hi) hu_i1
    rw [Finset.card_insert_of_notMem h1_not, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    apply injOn_zpow_pow_of_ne_one hord_q huN hu_ne1 (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj)
    have := congrArg inl hij
    simpa only [map_zpow, hinl_eq huN] using this
  have hAU_sub :
      inl '' ((A * Uorb : Finset _) : Set _) ⊆
        (u ::ₘ T₁).subseqProdSet ∩
          (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Finset.coe_mul] at hw
    obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := Set.mem_mul.mp hw
    rw [map_mul]
    have ha₀_prod : inl a₀ ∈ T₁.prodSet := by
      have := Finset.mem_coe.mp ha₀
      simpa [A] using this
    have hinl_memN : inl a₀ * inl b₀ ∈ normalSubgroup m n s hs := by
      rw [← map_mul]; exact (e.symm (a₀ * b₀)).2
    refine ⟨?_, hinl_memN⟩
    have hb₀_mem := Finset.mem_coe.mp hb₀
    simp only [Uorb, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hb₀_mem
    rcases hb₀_mem with rfl | ⟨i, hi, rfl⟩
    · rw [map_one, mul_one]
      exact Multiset.subseqProdSet_mono (Multiset.le_cons_self T₁ u)
        (Multiset.prodSet_subset_subseqProdSet
          (Multiset.card_pos.mp (by omega : 0 < T₁.card)) ha₀_prod)
    · rw [map_zpow, hinl_eq huN]
      have hcons_mem : inl a₀ * u ^ (s ^ i) ∈ (u ::ₘ T₁).prodSet :=
        mul_zpow_pow_mem_prodSet_cons ha hT₁_card hT₁_coset huN ha₀_prod i
      exact Multiset.prodSet_subset_subseqProdSet (Multiset.cons_ne_zero) hcons_mem
  have h1_not_AU : (1 : Multiplicative (ZMod n)) ∉ A * Uorb := by
    intro h1
    have hmem : (1 : BassMetacyclicGroup m n s hs) ∈
        (u ::ₘ T₁).subseqProdSet ∩ (normalSubgroup m n s hs : Set _) := by
      rw [← map_one inl]
      exact hAU_sub ⟨1, Finset.mem_coe.mpr h1, rfl⟩
    exact Multiset.isProdOneFree_iff.mp hfree hmem.1
  let K : Finset (Multiplicative (ZMod n)) := (A * Uorb).mulStabilizer
  have hAU_ge : 2 * m ≤ #(A * Uorb) := by
    by_cases hK1 : #K = 1
    · have hknes := Finset.card_add_card_le_card_mul_add_card_stabilizer hA_ne hU_ne
      change #A + #Uorb ≤ #(A * Uorb) + #K at hknes
      rw [hU_card, hK1] at hknes
      omega
    · have hK_pos : 0 < #K := Finset.card_mulStabilizer_pos (hA_ne.mul hU_ne)
      have hK_ge2 : 2 ≤ #K := by omega
      let Msub : Subgroup (BassMetacyclicGroup m n s hs) :=
        (MulAction.stabilizer (Multiplicative (ZMod n)) (A * Uorb)).map inl
      have hM_card : Nat.card Msub = #K := by
        rw [Finset.card_mulStabilizer_eq_natCard (hA_ne.mul hU_ne)]
        exact Subgroup.card_map_of_injective hinl_inj
      have hdisj_TM : Disjoint T₁.prodSet (Msub : Set (BassMetacyclicGroup m n s hs)) := by
        rw [Set.disjoint_left]
        rintro g hgT₁ ⟨z, hz, rfl⟩
        have hzK : z ∈ K :=
          (Finset.mem_mulStabilizer_iff_mem_stabilizer (hA_ne.mul hU_ne)).mpr hz
        have hzinvK : z⁻¹ ∈ K := Finset.inv_mem_mulStabilizer (hA_ne.mul hU_ne) hzK
        have hzA : z ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hgT₁
        have hzAU : z ∈ A * Uorb :=
          Finset.mem_mul.mpr ⟨z, hzA, 1, Finset.mem_insert_self 1 _, mul_one z⟩
        have h1_mem : (1 : Multiplicative (ZMod n)) ∈ A * Uorb := by
          have hmul : z * z⁻¹ ∈ (A * Uorb) * K := Finset.mul_mem_mul hzAU hzinvK
          rwa [mul_inv_cancel, Finset.mul_mulStabilizer_eq_self (hA_ne.mul hU_ne)] at hmul
        exact h1_not_AU h1_mem
      have hAK_ge : m * #K ≤ #(A * K) := by
        have hTM := card_mul_le_ncard_prodSet_mul_subgroup hord_q hT₁_min hdisj_TM
        rw [hT₁_card, hM_card] at hTM
        have himg_AK : inl '' ((A * K : Finset _) : Set _) =
            T₁.prodSet * (Msub : Set (BassMetacyclicGroup m n s hs)) := by
          rw [Finset.coe_mul, Set.image_mul inl, hA_coe]
          congr 1
          ext x
          simp only [Set.mem_image, K,
            Finset.mem_mulStabilizer_iff_mem_stabilizer (hA_ne.mul hU_ne), SetLike.mem_coe,
            Msub, Subgroup.mem_map]
        have hnc : (T₁.prodSet * (Msub : Set _)).ncard = #(A * K) := by
          rw [← himg_AK, Set.ncard_image_of_injective _ hinl_inj, Set.ncard_coe_finset]
        rwa [hnc] at hTM
      have hUK_ge : #K ≤ #(Uorb * K) := by
        calc #K = #((1 : Multiplicative (ZMod n)) • K) := by rw [one_smul]
          _ ≤ #(Uorb * K) := Finset.card_le_card fun z hz ↦ by
              obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_smul_finset.mp hz
              exact Finset.mem_mul.mpr ⟨1, Finset.mem_insert_self 1 _, k₀, hk₀, rfl⟩
      have hknes := Finset.kneser_mul hA_ne hU_ne
      change #(A * K) + #(Uorb * K) - #K ≤ #(A * Uorb) at hknes
      have h2m_le : 2 * m ≤ m * #K := by
        rw [mul_comm 2 m]
        exact Nat.mul_le_mul_left m hK_ge2
      omega
  have hncard_AU : (inl '' ((A * Uorb : Finset _) : Set _)).ncard = #(A * Uorb) := by
    rw [Set.ncard_image_of_injective _ hinl_inj, Set.ncard_coe_finset]
  exact hAU_ge.trans (hncard_AU ▸ Set.ncard_le_ncard hAU_sub (Set.toFinite _))

/-- **Claim A**: in the extremal decomposition $S = W + S_N$ of a product-one-free sequence $S$ of
length $m + n - 2$ ($m \ge 2$), whenever $k \ge 1$ (so $|W| = (k + 1) m - 1$), the subgroup part
$S_N$ vanishes: $S_N = 0$, $S = W$, $S.card = (k + 1) * m - 1$, and $n = k * m + 1$. -/
theorem claimA_of_k_ge_one {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {a k : ℕ} (ha : Nat.Coprime a m) (hk : 1 ≤ k)
    {S W S_N : Multiset (BassMetacyclicGroup m n s hs)}
    (hS : S.IsProdOneFree) (hcard : S.card = m + n - 2)
    (hSW : S = W + S_N)
    (hS_N : ∀ u ∈ S_N, u ∈ normalSubgroup m n s hs)
    (hW_coset : ∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h)
    (hW_card : W.card = k * m + m - 1) :
    S_N = 0 ∧ S = W ∧ S.card = (k + 1) * m - 1 ∧ n = k * m + 1 := by
  classical
  have hfin_G : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  have hSN_zero : S_N = 0 := by
    by_contra hSN_ne
    obtain ⟨u, hu_mem⟩ := Multiset.exists_mem_of_ne_zero hSN_ne
    obtain ⟨S_N', hSN_eq⟩ := Multiset.exists_cons_of_mem hu_mem
    have huN : u ∈ normalSubgroup m n s hs := hS_N u hu_mem
    have hW_ge_km : k * m ≤ W.card := by omega
    have hm_le_W : m ≤ W.card := by
      have : 1 * m ≤ k * m := Nat.mul_le_mul_right m hk
      omega
    obtain ⟨T₁, hT₁_le, hT₁_card⟩ := exists_submultiset_of_le_card hm_le_W
    have hrem_ge : (k - 1) * m ≤ (W - T₁).card := by
      rw [Multiset.card_sub hT₁_le, hW_card, hT₁_card]
      have : k * m = (k - 1) * m + m := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        ring
      omega
    obtain ⟨T₂, hT₂_rem, hT₂_card⟩ := exists_submultiset_of_le_card hrem_ge
    have hT₁₂_le_W : T₁ + T₂ ≤ W := by
      calc T₁ + T₂ ≤ T₁ + (W - T₁) := add_le_add_right hT₂_rem T₁
        _ = W := add_tsub_cancel_of_le hT₁_le
    have hpart_le_S : (u ::ₘ T₁) + (S_N' + T₂) ≤ S := by
      calc (u ::ₘ T₁) + (S_N' + T₂)
          = (T₁ + T₂) + (u ::ₘ S_N') := by
              rw [Multiset.cons_add, ← Multiset.singleton_add u S_N']
              simp only [← Multiset.singleton_add u]
              ac_rfl
        _ ≤ W + S_N := add_le_add hT₁₂_le_W (le_of_eq hSN_eq.symm)
        _ = S := hSW.symm
    have hT₁_coset : ∀ g ∈ T₁, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h :=
      fun g hg ↦ hW_coset g (Multiset.mem_of_le hT₁_le hg)
    have huT₁_free : (u ::ₘ T₁).IsProdOneFree :=
      hS.mono ((Multiset.le_add_right _ _).trans hpart_le_S)
    have hB₁_ge : 2 * m ≤
        ((u ::ₘ T₁).subseqProdSet ∩
          (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard :=
      two_mul_le_ncard_subseqProdSet_inter_cons hm hord_q ha hT₁_card hT₁_coset huN huT₁_free
    let U₂ := S_N' + T₂
    have hU₂_free : U₂.IsProdOneFree :=
      hS.mono ((Multiset.le_add_left _ _).trans hpart_le_S)
    have hU₂_map1 : (U₂.map (quotientHom m n s hs)).IsProdOne := by
      rw [Multiset.map_add]
      have hSN'_map1 : (S_N'.map (quotientHom m n s hs)).IsProdOne := by
        have hrep : S_N'.map (quotientHom m n s hs) = Multiset.replicate S_N'.card 1 := by
          refine Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, fun z hz ↦ ?_⟩
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
          exact (quotientHom_eq_one_iff w).mpr
            (hS_N w (hSN_eq ▸ Multiset.mem_cons_of_mem hw))
        rw [hrep, Multiset.isProdOne_replicate, one_pow]
      have hT₂_coset_φ :
          ∀ g ∈ T₂, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a) := by
        intro g hg
        have hgW : g ∈ W := Multiset.mem_of_le ((Multiset.le_add_left T₂ T₁).trans hT₁₂_le_W) hg
        obtain ⟨h, hh, rfl⟩ := hW_coset g hgW
        rw [map_mul, (quotientHom_eq_one_iff h).mpr hh, mul_one]
      exact hSN'_map1.add (isProdOne_map_of_coset_mul_card hT₂_card hT₂_coset_φ)
    have hB₂_ge : S_N'.card + (k - 1) * m ≤
        (U₂.subseqProdSet ∩
          (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard := by
      have h := card_le_ncard_subseqProdSet_inter_normalSubgroup hord_q hU₂_free hU₂_map1
      rwa [Multiset.card_add, hT₂_card] at h
    let fB₁ : Finset (BassMetacyclicGroup m n s hs) :=
      (Set.toFinite ((u ::ₘ T₁).subseqProdSet ∩ (normalSubgroup m n s hs : Set _))).toFinset
    let fB₂ : Finset (BassMetacyclicGroup m n s hs) :=
      (Set.toFinite (U₂.subseqProdSet ∩ (normalSubgroup m n s hs : Set _))).toFinset
    have hfB₁_card : 2 * m ≤ #fB₁ := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hfB₂_card : S_N'.card + (k - 1) * m ≤ #fB₂ := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hsub_SN :
        (([fB₁, fB₂] : List (Finset _)).sublistProd : Set (BassMetacyclicGroup m n s hs)) ⊆
          S.subseqProdSet ∩ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
      intro g hg
      rw [List.sublistProd_pair, Finset.coe_union, Finset.coe_union, Finset.coe_mul,
        Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at hg
      rcases hg with (hg₁ | hg₂) | hg₁₂
      · exact ⟨Multiset.subseqProdSet_mono ((Multiset.le_add_right _ _).trans hpart_le_S) hg₁.1,
          hg₁.2⟩
      · exact ⟨Multiset.subseqProdSet_mono ((Multiset.le_add_left _ _).trans hpart_le_S) hg₂.1,
          hg₂.2⟩
      · obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Set.mem_mul.mp hg₁₂
        refine ⟨Multiset.subseqProdSet_mono hpart_le_S
            (Multiset.mul_mem_subseqProdSet_add hg₁.1 hg₂.1),
          (normalSubgroup m n s hs).mul_mem hg₁.2 hg₂.2⟩
    have h1_not_B :
        (1 : BassMetacyclicGroup m n s hs) ∉ ([fB₁, fB₂] : List (Finset _)).sublistProd := by
      intro h1
      exact Multiset.isProdOneFree_iff.mp hS (hsub_SN (Finset.mem_coe.mpr h1)).1
    have hkem := List.sum_card_le_card_sublistProd_of_one_notMem h1_not_B
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hkem
    have hncard_S_le :
        (S.subseqProdSet ∩ (normalSubgroup m n s hs : Set _)).ncard ≤ n - 1 :=
      ncard_subseqProdSet_inter_normalSubgroup_le_sub_one hS
    have hncard_B_le : #([fB₁, fB₂] : List (Finset _)).sublistProd ≤ n - 1 := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub_SN (Set.toFinite _)).trans hncard_S_le
    have hSW_card : W.card + (S_N'.card + 1) = m + n - 2 := by
      have hc := congrArg Multiset.card hSW
      rw [hcard, Multiset.card_add, hSN_eq, Multiset.card_cons] at hc
      exact hc.symm
    have hkm_split : k * m = (k - 1) * m + m := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      ring
    omega
  have hS_eq_W : S = W := by rw [hSW, hSN_zero, add_zero]
  have hScard_eq : S.card = (k + 1) * m - 1 := by
    rw [hS_eq_W, hW_card]
    have : (k + 1) * m = k * m + m := by ring
    omega
  have hn_eq : n = k * m + 1 := by
    have hn_pos : 1 ≤ n := NeZero.pos n
    have h1 : m + n - 2 = k * m + m - 1 := hcard.symm.trans (hS_eq_W ▸ hW_card)
    omega
  exact ⟨hSN_zero, hS_eq_W, hScard_eq, hn_eq⟩

end ClaimA

/-! ### 4. Inverse Theorem for $\mathsf{d}(G_{m,n}^\star)$ (Theorem 1.2) -/

section InverseTheorem

private lemma subseqProdSetOfCard_le_of_claimA {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {a k : ℕ} (ha : Nat.Coprime a m) (hk : 1 ≤ k) (hn : n = k * m + 1)
    {W : Multiset (BassMetacyclicGroup m n s hs)}
    (hW : W.IsProdOneFree) (hW_card : W.card = (k + 1) * m - 1)
    (hW_coset : ∀ g ∈ W, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ a * h) :
    ∀ T₀ ≤ W, T₀.card = 2 * m - 1 → (T₀.subseqProdSetOfCard m).ncard ≤ m := by
  classical
  have hfin_G : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  intro T₀ hT₀_le hT₀_card
  let W_rem := W - T₀
  have hW_split : T₀ + W_rem = W := add_tsub_cancel_of_le hT₀_le
  have hW_rem_card : W_rem.card = (k - 1) * m := by
    have hc := congrArg Multiset.card hW_split
    rw [Multiset.card_add, hT₀_card, hW_card] at hc
    have hkm : (k + 1) * m = (k - 1) * m + 2 * m := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, add_mul]
    omega
  have hT₀_coset_φ :
      ∀ g ∈ T₀, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a) := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := hW_coset g (Multiset.mem_of_le hT₀_le hg)
    rw [map_mul, (quotientHom_eq_one_iff h).mpr hh, mul_one]
  have hC₁_sub_N :
      T₀.subseqProdSetOfCard m ⊆
        (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
    rintro g ⟨T', hT'T₀, hT'_card, hgT'⟩
    have hmin := isMinimalProdOne_map_of_coset_card ha hT'_card
      (fun w hw ↦ hT₀_coset_φ w (Multiset.mem_of_le hT'T₀ hw))
    exact prodSet_subset_normalSubgroup_of_isProdOne_map hmin.isProdOne hgT'
  by_cases hk1 : k = 1
  · subst hk1
    have hn_m1 : n - 1 = m := by omega
    have hsub : T₀.subseqProdSetOfCard m ⊆
        W.subseqProdSet ∩ (normalSubgroup m n s hs : Set _) := by
      intro g hg
      exact ⟨Multiset.subseqProdSet_mono hT₀_le
        (Multiset.subseqProdSetOfCard_subset_subseqProdSet (by omega) T₀ hg), hC₁_sub_N hg⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((ncard_subseqProdSet_inter_normalSubgroup_le_sub_one hW).trans_eq hn_m1)
  · have hk_ge2 : 2 ≤ k := by omega
    have hW_rem_free : W_rem.IsProdOneFree :=
      hW.mono (hW_split ▸ Multiset.le_add_left W_rem T₀)
    have hW_rem_coset_φ :
        ∀ g ∈ W_rem, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a) := by
      intro g hg
      have hgW : g ∈ W := Multiset.mem_of_le (hW_split ▸ Multiset.le_add_left W_rem T₀) hg
      obtain ⟨h, hh, rfl⟩ := hW_coset g hgW
      rw [map_mul, (quotientHom_eq_one_iff h).mpr hh, mul_one]
    have hW_rem_map1 : (W_rem.map (quotientHom m n s hs)).IsProdOne :=
      isProdOne_map_of_coset_mul_card hW_rem_card hW_rem_coset_φ
    have hC₂_ge : (k - 1) * m ≤
        (W_rem.subseqProdSet ∩
          (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs))).ncard := by
      have h := card_le_ncard_subseqProdSet_inter_normalSubgroup hord_q hW_rem_free hW_rem_map1
      rwa [hW_rem_card] at h
    let fC₁ : Finset (BassMetacyclicGroup m n s hs) :=
      (Set.toFinite (T₀.subseqProdSetOfCard m)).toFinset
    let fC₂ : Finset (BassMetacyclicGroup m n s hs) :=
      (Set.toFinite (W_rem.subseqProdSet ∩ (normalSubgroup m n s hs : Set _))).toFinset
    have hfC₁_card : #fC₁ = (T₀.subseqProdSetOfCard m).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hfC₂_card : (k - 1) * m ≤ #fC₂ := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hsub_WN :
        (([fC₁, fC₂] : List (Finset _)).sublistProd : Set (BassMetacyclicGroup m n s hs)) ⊆
          W.subseqProdSet ∩ (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
      intro g hg
      rw [List.sublistProd_pair, Finset.coe_union, Finset.coe_union, Finset.coe_mul,
        Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at hg
      rcases hg with (hg₁ | hg₂) | hg₁₂
      · exact ⟨Multiset.subseqProdSet_mono hT₀_le
            (Multiset.subseqProdSetOfCard_subset_subseqProdSet (by omega) T₀ hg₁),
          hC₁_sub_N hg₁⟩
      · exact ⟨Multiset.subseqProdSet_mono (hW_split ▸ Multiset.le_add_left W_rem T₀) hg₂.1,
          hg₂.2⟩
      · obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Set.mem_mul.mp hg₁₂
        have hg₁_sub : g₁ ∈ T₀.subseqProdSet :=
          Multiset.subseqProdSetOfCard_subset_subseqProdSet (by omega) T₀ hg₁
        refine ⟨hW_split ▸ Multiset.mul_mem_subseqProdSet_add hg₁_sub hg₂.1,
          (normalSubgroup m n s hs).mul_mem (hC₁_sub_N hg₁) hg₂.2⟩
    have h1_not_C :
        (1 : BassMetacyclicGroup m n s hs) ∉ ([fC₁, fC₂] : List (Finset _)).sublistProd := by
      intro h1
      exact Multiset.isProdOneFree_iff.mp hW (hsub_WN (Finset.mem_coe.mpr h1)).1
    have hkem := List.sum_card_le_card_sublistProd_of_one_notMem h1_not_C
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hkem
    have hncard_C_le : #([fC₁, fC₂] : List (Finset _)).sublistProd ≤ k * m := by
      rw [← Set.ncard_coe_finset]
      have h1 := (Set.ncard_le_ncard hsub_WN (Set.toFinite _)).trans
        (ncard_subseqProdSet_inter_normalSubgroup_le_sub_one hW)
      omega
    have hkm_eq : (k - 1) * m + m = k * m := by
      have : (k - 1) + 1 = k := by omega
      calc (k - 1) * m + m = ((k - 1) + 1) * m := by ring
        _ = k * m := by rw [this]
    omega

private lemma exists_replicate_y_pow_of_isProdOneFree_normalSubgroup {m n : ℕ} {s : ℤ}
    [NeZero m] [NeZero n] {hs : (s : ZMod n) ^ m = 1}
    {S_N : Multiset (BassMetacyclicGroup m n s hs)}
    (hS_N_mem : ∀ u ∈ S_N, u ∈ normalSubgroup m n s hs)
    (hS_N_free : S_N.IsProdOneFree) (hS_N_card : S_N.card = n - 1) :
    ∃ c : ℕ, Nat.Coprime c n ∧ S_N = Multiset.replicate (n - 1) (y m n s hs ^ c) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : S_N = 0 := Multiset.card_eq_zero.mp hS_N_card
    exact ⟨1, Nat.coprime_one_right 1, by simp [h0]⟩
  · have hn_ge2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hfin_N : Finite (normalSubgroup m n s hs) :=
      Nat.finite_of_card_ne_zero (by rw [natCard_normalSubgroup]; exact NeZero.ne n)
    obtain ⟨l, hSN_eq⟩ := Quot.exists_rep S_N
    have hSN_coe : S_N = (l : Multiset (BassMetacyclicGroup m n s hs)) := hSN_eq.symm
    let lN : List (normalSubgroup m n s hs) :=
      l.pmap Subtype.mk (fun g hg ↦ hS_N_mem g (hSN_coe ▸ Multiset.mem_coe.mpr hg))
    let U : Multiset (normalSubgroup m n s hs) := (lN : Multiset _)
    have hU_map : U.map (normalSubgroup m n s hs).subtype = S_N := by
      dsimp only [U, lN]
      rw [Multiset.map_coe, List.map_pmap]
      simpa using hSN_coe.symm
    have hU_free : U.IsProdOneFree :=
      (Multiset.isProdOneFree_map_iff_of_injective
        (normalSubgroup m n s hs).subtype_injective).mp (hU_map.symm ▸ hS_N_free)
    have hU_card : U.card = Nat.card (normalSubgroup m n s hs) - 1 := by
      have hc := congrArg Multiset.card hU_map
      rw [Multiset.card_map, hS_N_card] at hc
      rw [natCard_normalSubgroup, hc]
    let gyN : normalSubgroup m n s hs := ⟨y m n s hs, y_mem_normalSubgroup m n s hs⟩
    have hgyN_top : Subgroup.zpowers gyN = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨g, hg⟩ -
      have hg_zp : g ∈ Subgroup.zpowers (y m n s hs) := by
        rwa [← normalSubgroup_eq_zpowers_y]
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_zp
      refine Subgroup.mem_zpowers_iff.mpr ⟨z, Subtype.ext ?_⟩
      exact Subgroup.coe_zpow _ _ z
    have hN_ge2 : 2 ≤ Nat.card (normalSubgroup m n s hs) := by
      rwa [natCard_normalSubgroup]
    obtain ⟨c, -, -, hc_cop, hU_rep⟩ :=
      Multiset.exists_replicate_pow_of_isProdOneFree_isCyclic hN_ge2 hgyN_top hU_free hU_card
    rw [natCard_normalSubgroup] at hc_cop hU_rep
    refine ⟨c, hc_cop, ?_⟩
    rw [← hU_map, hU_rep, Multiset.map_replicate]
    rfl

private lemma inverse_core_disjunction {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Multiset (BassMetacyclicGroup m n s hs)}
    (hS : S.IsProdOneFree) (hcard : S.card = m + n - 2) :
    (∃ (a c : ℕ) (b : Fin (m - 1) → ℕ),
      Nat.Coprime a m ∧ Nat.Coprime c n ∧
      S = (Finset.univ.val.map fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) +
        Multiset.replicate (n - 1) (y m n s hs ^ c)) ∨
    (m = 2 ∧ n = 3 ∧ (s : ZMod n) = -1 ∧
      S = x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ (x m n s hs * y m n s hs ^ 2) ::ₘ 0) := by
  by_cases hm1 : m = 1
  · subst hm1
    left
    have hS_N_mem : ∀ u ∈ S, u ∈ normalSubgroup 1 n s hs := by
      intro u _
      rw [mem_normalSubgroup_iff]
      exact Subsingleton.elim u.right 1
    have hScard' : S.card = n - 1 := by omega
    obtain ⟨c, hc_cop, hS_rep⟩ :=
      exists_replicate_y_pow_of_isProdOneFree_normalSubgroup hS_N_mem hS hScard'
    refine ⟨1, c, Fin.elim0, Nat.coprime_one_right 1, hc_cop, ?_⟩
    simpa using hS_rep
  · have hm_ge2 : 2 ≤ m := by have := NeZero.pos m; omega
    by_cases hn1 : n = 1
    · subst hn1
      left
      have hfin_Q : Finite (BassMetacyclicGroup m 1 s hs ⧸ normalSubgroup m 1 s hs) :=
        Nat.finite_of_card_ne_zero (by rw [natCard_quotient]; exact NeZero.ne m)
      have hφ_inj : Function.Injective (quotientHom m 1 s hs) := by
        rw [← MonoidHom.ker_eq_bot_iff]
        ext g
        simp only [MonoidHom.mem_ker, quotientHom_eq_one_iff, Subgroup.mem_bot]
        refine ⟨fun hg ↦ SemidirectProduct.ext (Subsingleton.elim g.left 1) hg,
          fun hg ↦ hg ▸ (normalSubgroup m 1 s hs).one_mem⟩
      have hmap_free : (S.map (quotientHom m 1 s hs)).IsProdOneFree :=
        (Multiset.isProdOneFree_map_iff_of_injective hφ_inj).mpr hS
      have hQ_ge2 : 2 ≤ Nat.card (BassMetacyclicGroup m 1 s hs ⧸ normalSubgroup m 1 s hs) := by
        rw [natCard_quotient]; exact hm_ge2
      have hmap_card :
          (S.map (quotientHom m 1 s hs)).card =
            Nat.card (BassMetacyclicGroup m 1 s hs ⧸ normalSubgroup m 1 s hs) - 1 := by
        rw [Multiset.card_map, natCard_quotient]
        omega
      obtain ⟨a, -, -, ha_cop, hmap_rep⟩ :=
        Multiset.exists_replicate_pow_of_isProdOneFree_isCyclic hQ_ge2
          (zpowers_quotientHom_x m 1 s hs) hmap_free hmap_card
      rw [natCard_quotient] at ha_cop hmap_rep
      have hS_rep : S = Multiset.replicate (m - 1) (x m 1 s hs ^ a) := by
        apply Multiset.map_injective hφ_inj
        rw [hmap_rep, Multiset.map_replicate, map_pow]
      refine ⟨a, 1, fun _ ↦ 0, ha_cop, Nat.coprime_one_right 1, ?_⟩
      simp [hS_rep]
    · obtain ⟨a, k, W, S_N, _, _, ha_cop, _, hSW, hS_N_mem, hW_coset, hW_card⟩ :=
        extremal_prodOneFree_decomposition hm_ge2 hord_q hS hcard
      by_cases hk0 : k = 0
      · subst hk0
        left
        have hW_card' : W.card = m - 1 := by simpa using hW_card
        have hSN_card : S_N.card = n - 1 := by
          have hc := congrArg Multiset.card hSW
          rw [hcard, Multiset.card_add, hW_card'] at hc
          have hn_pos : 1 ≤ n := NeZero.pos n
          omega
        have hSN_free : S_N.IsProdOneFree :=
          hS.mono (hSW ▸ Multiset.le_add_left S_N W)
        obtain ⟨b, hb⟩ := exists_fin_map_y_pow_of_coset hW_card' hW_coset
        obtain ⟨c, hc_cop, hSN_rep⟩ :=
          exists_replicate_y_pow_of_isProdOneFree_normalSubgroup hS_N_mem hSN_free hSN_card
        exact ⟨a, c, b, ha_cop, hc_cop, by rw [hSW, hb, hSN_rep]⟩
      · right
        have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        obtain ⟨-, hS_eq_W, hScard_W, hn_eq⟩ :=
          claimA_of_k_ge_one hm_ge2 hord_q ha_cop hk_ge1 hS hcard hSW hS_N_mem hW_coset hW_card
        have hW_free : W.IsProdOneFree := hS_eq_W ▸ hS
        have hW_card' : W.card = (k + 1) * m - 1 := hS_eq_W ▸ hScard_W
        have hpi :=
          subseqProdSetOfCard_le_of_claimA hm_ge2 hord_q ha_cop hk_ge1 hn_eq hW_free hW_card'
            hW_coset
        obtain ⟨hm2, hn3, -, hs_neg, -, hW_eq⟩ :=
          eq_two_and_three_of_isProdOneFree_coset hm_ge2 hord_q ha_cop hk_ge1 hn_eq hW_free
            hW_card' hW_coset hpi
        exact ⟨hm2, hn3, hs_neg, hS_eq_W.trans hW_eq⟩

private lemma not_nonempty_mulEquiv_G23_iff_ne {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    ¬ Nonempty (BassMetacyclicGroup m n s hs ≃* G23) ↔ ¬ (m = 2 ∧ n = 3) := by
  constructor
  · rintro hnot ⟨rfl, rfl⟩
    have hord_3 : orderOf (s : ZMod 3) = 2 := hord_q 3 Nat.prime_three (dvd_refl 3)
    exact hnot ((nonempty_mulEquiv_G23_iff hs hord_3 hord_q).mpr ⟨rfl, rfl⟩)
  · rintro hne ⟨e⟩
    have hcard : m * n = 6 := by
      have hc := Nat.card_congr e.toEquiv
      rw [nat_card, nat_card] at hc
      exact hc
    have hn_gt1 : 1 < n := by
      by_contra hle1
      have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1
      have hm6 : m = 6 := by omega
      subst hm6
      have hcomm : IsMulCommutative (BassMetacyclicGroup 6 1 s hs) := by
        rw [SplitMetacyclicGroup.isMulCommutative_iff]
        exact Units.ext (Subsingleton.elim _ _)
      have hcommD : IsMulCommutative (DihedralGroup 3) :=
        ⟨⟨fun a b ↦ by
          let φ := e.trans g23MulEquivDihedralThree
          calc a * b = φ (φ.symm a) * φ (φ.symm b) := by
                rw [φ.apply_symm_apply, φ.apply_symm_apply]
            _ = φ (φ.symm a * φ.symm b) := (map_mul φ _ _).symm
            _ = φ (φ.symm b * φ.symm a) := by rw [hcomm.is_comm.comm]
            _ = φ (φ.symm b) * φ (φ.symm a) := map_mul φ _ _
            _ = b * a := by rw [φ.apply_symm_apply, φ.apply_symm_apply]⟩⟩
      exact DihedralGroup.not_commutative (by decide) (by decide) hcommD
    have hord_n : orderOf (s : ZMod n) = m := orderOf_zmod_eq_of_ord_prime hn_gt1 hs hord_q
    exact hne ((nonempty_mulEquiv_G23_iff hs hord_n hord_q).mp ⟨e⟩)

/-- **Inverse theorem for $G_{m,n}^\star \not\cong G_{2,3}$**: if
`BassMetacyclicGroup m n s hs` (satisfying $\mathrm{ord}_q(s) = m$ for all primes $q \mid n$) is
not isomorphic to $G_{2,3}$, then a sequence $S$ of length $m + n - 2$ is product-one-free if and
only if $S = (x^a y^{b_1}) \cdots (x^a y^{b_{m-1}}) \cdot (y^c)^{[n-1]}$ for some
$a, c \in \mathbb{N}$ with $\gcd(a, m) = \gcd(c, n) = 1$ and $b_1, \ldots, b_{m-1} \in \mathbb{N}$.
-/
theorem isProdOneFree_form_a_iff {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    (hnotG23 : ¬ Nonempty (BassMetacyclicGroup m n s hs ≃* G23))
    {S : Multiset (BassMetacyclicGroup m n s hs)} (hcard : S.card = m + n - 2) :
    S.IsProdOneFree ↔
      ∃ (a c : ℕ) (b : Fin (m - 1) → ℕ),
        Nat.Coprime a m ∧ Nat.Coprime c n ∧
        S = (Finset.univ.val.map fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) +
          Multiset.replicate (n - 1) (y m n s hs ^ c) := by
  constructor
  · intro hS
    rcases inverse_core_disjunction hord_q hS hcard with hformA | ⟨hm2, hn3, -, -⟩
    · exact hformA
    · exact False.elim (((not_nonempty_mulEquiv_G23_iff_ne hord_q).mp hnotG23) ⟨hm2, hn3⟩)
  · rintro ⟨a, c, b, ha, hc, rfl⟩
    exact isProdOneFree_form_a ha hc b

/-- **Inverse theorem for $G_{m,n}^\star \cong G_{2,3}$**: if
`BassMetacyclicGroup m n s hs` (satisfying $\mathrm{ord}_q(s) = m$ for all primes $q \mid n$) is
isomorphic to $G_{2,3}$, then $m = 2$, $n = 3$, and a sequence $S$ of length $m + n - 2 = 3$ is
product-one-free if and only if $S = x \cdot xy \cdot xy^2$ or $S = xy^b \cdot (y^c)^{[2]}$ for
some $b \le 2$ and $1 \le c \le 2$. -/
theorem isProdOneFree_g23_iff {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    (hG23 : Nonempty (BassMetacyclicGroup m n s hs ≃* G23))
    {S : Multiset (BassMetacyclicGroup m n s hs)} (hcard : S.card = m + n - 2) :
    S.IsProdOneFree ↔
      S = x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ (x m n s hs * y m n s hs ^ 2) ::ₘ 0 ∨
      ∃ b c : ℕ, b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
        S = (x m n s hs * y m n s hs ^ b) ::ₘ Multiset.replicate 2 (y m n s hs ^ c) := by
  have h23 : m = 2 ∧ n = 3 := by
    by_contra hne
    exact ((not_nonempty_mulEquiv_G23_iff_ne hord_q).mpr hne) hG23
  obtain ⟨rfl, rfl⟩ := h23
  have hord_3 : orderOf (s : ZMod 3) = 2 := hord_q 3 Nat.prime_three (dvd_refl 3)
  constructor
  · intro hS
    rcases inverse_core_disjunction hord_q hS hcard with ⟨a, c, b, ha, hc, rfl⟩ | ⟨-, -, -, hS_eq⟩
    · right
      have ha_odd : a % 2 = 1 := by
        by_contra heven
        have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
        have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2a (dvd_refl 2)
        rw [ha.gcd_eq_one] at this
        omega
      have hxa : x 2 3 s hs ^ a = x 2 3 s hs := by
        conv_lhs => rw [← Nat.div_add_mod a 2]
        rw [pow_add, pow_mul, x_pow_m, one_pow, one_mul, ha_odd, pow_one]
      let b₀ : ℕ := b 0 % 3
      let c₀ : ℕ := c % 3
      have hyb : y 2 3 s hs ^ b 0 = y 2 3 s hs ^ b₀ := by
        conv_lhs => rw [← Nat.div_add_mod (b 0) 3]
        rw [pow_add, pow_mul, y_pow_n, one_pow, one_mul]
      have hyc : y 2 3 s hs ^ c = y 2 3 s hs ^ c₀ := by
        conv_lhs => rw [← Nat.div_add_mod c 3]
        rw [pow_add, pow_mul, y_pow_n, one_pow, one_mul]
      have hc₀_ne0 : c₀ ≠ 0 := by
        intro hc0
        have h3c : 3 ∣ c := Nat.dvd_of_mod_eq_zero hc0
        have : 3 ∣ Nat.gcd c 3 := Nat.dvd_gcd h3c (dvd_refl 3)
        rw [hc.gcd_eq_one] at this
        omega
      have hb₀_le : b₀ ≤ 2 := by have := Nat.mod_lt (b 0) (by decide : 0 < 3); omega
      have hc₀_ge1 : 1 ≤ c₀ := Nat.pos_of_ne_zero hc₀_ne0
      have hc₀_le2 : c₀ ≤ 2 := by have := Nat.mod_lt c (by decide : 0 < 3); omega
      refine ⟨b₀, c₀, hb₀_le, hc₀_ge1, hc₀_le2, ?_⟩
      have huniv : (Finset.univ : Finset (Fin (2 - 1))).val = {0} := rfl
      have h3m1 : 3 - 1 = 2 := rfl
      rw [huniv, h3m1, Multiset.map_singleton, hxa, hyb, hyc, Multiset.singleton_add]
    · exact Or.inl hS_eq
  · intro hforms
    refine isProdOneFree_g23_forms_of_orderOf rfl rfl hord_3 ?_
    rcases hforms with hrefl | ⟨b, c, _, hc1, hc2, hcos⟩
    · exact Or.inl hrefl
    · right
      have hc_cop : Nat.Coprime c 3 := by
        interval_cases c <;> decide
      exact ⟨b, c, hc_cop, hcos⟩

/-- **Complete inverse characterization for $\mathsf{d}(G_{m,n}^\star)$**: let $S$ be a sequence
over `BassMetacyclicGroup m n s hs` (with $\mathrm{ord}_q(s) = m$ for every prime divisor $q$ of
$n$) of extremal length $S.card = m + n - 2$. Then $S$ is product-one-free if and only if:
* when $G_{m,n}^\star \not\cong G_{2,3}$,
  $S = (x^a y^{b_1}) \cdots (x^a y^{b_{m-1}}) \cdot (y^c)^{[n-1]}$ for some $a, c \in \mathbb{N}$
  with $\gcd(a, m) = \gcd(c, n) = 1$ and $b_1, \ldots, b_{m-1} \in \mathbb{N}$;
* when $G_{m,n}^\star \cong G_{2,3}$, either $S = x \cdot xy \cdot xy^2$ or
  $S = xy^b \cdot (y^c)^{[2]}$ with $b \in [0, 2]$ and $c \in [1, 2]$. -/
theorem isProdOneFree_iff_of_card_eq {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Multiset (BassMetacyclicGroup m n s hs)} (hcard : S.card = m + n - 2) :
    S.IsProdOneFree ↔
      (¬ Nonempty (BassMetacyclicGroup m n s hs ≃* G23) ∧
        ∃ (a c : ℕ) (b : Fin (m - 1) → ℕ),
          Nat.Coprime a m ∧ Nat.Coprime c n ∧
          S = (Finset.univ.val.map fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) +
            Multiset.replicate (n - 1) (y m n s hs ^ c)) ∨
      (Nonempty (BassMetacyclicGroup m n s hs ≃* G23) ∧
        (S = x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ (x m n s hs * y m n s hs ^ 2) ::ₘ 0 ∨
          ∃ b c : ℕ, b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
            S = (x m n s hs * y m n s hs ^ b) ::ₘ Multiset.replicate 2 (y m n s hs ^ c))) := by
  by_cases hG23 : Nonempty (BassMetacyclicGroup m n s hs ≃* G23)
  · simp only [hG23, not_true_eq_false, false_and, true_and, false_or]
    exact isProdOneFree_g23_iff hord_q hG23 hcard
  · simp only [hG23, not_false_eq_true, true_and, false_and, or_false]
    exact isProdOneFree_form_a_iff hord_q hG23 hcard

/-- Presentation form of the complete inverse theorem on `PresentedGroup (relators m n s)` with
canonical generators `x̄ = PresentedGroup.of false` and `ȳ = PresentedGroup.of true`. -/
theorem presentedGroup_isProdOneFree_iff_of_card_eq {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1)
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {S : Multiset (PresentedGroup (relators m n s))} (hcard : S.card = m + n - 2) :
    S.IsProdOneFree ↔
      (¬ Nonempty (PresentedGroup (relators m n s) ≃* G23) ∧
        ∃ (a c : ℕ) (b : Fin (m - 1) → ℕ),
          Nat.Coprime a m ∧ Nat.Coprime c n ∧
          S = (Finset.univ.val.map fun i : Fin (m - 1) ↦
                PresentedGroup.of false ^ a * PresentedGroup.of true ^ b i) +
            Multiset.replicate (n - 1) (PresentedGroup.of true ^ c)) ∨
      (Nonempty (PresentedGroup (relators m n s) ≃* G23) ∧
        (S = PresentedGroup.of false ::ₘ
              (PresentedGroup.of false * PresentedGroup.of true) ::ₘ
              (PresentedGroup.of false * PresentedGroup.of true ^ 2) ::ₘ 0 ∨
          ∃ b c : ℕ, b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
            S = (PresentedGroup.of false * PresentedGroup.of true ^ b) ::ₘ
              Multiset.replicate 2 (PresentedGroup.of true ^ c))) := by
  let e := presentedEquiv m n s hs
  have hcard_map : (S.map e).card = m + n - 2 := by rw [Multiset.card_map, hcard]
  have hiso_iff : Nonempty (PresentedGroup (relators m n s) ≃* G23) ↔
      Nonempty (BassMetacyclicGroup m n s hs ≃* G23) :=
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  rw [← Multiset.isProdOneFree_map_mulEquiv_iff e, isProdOneFree_iff_of_card_eq hord_q hcard_map,
    hiso_iff]
  have hmap_eq_iff : ∀ T : Multiset (PresentedGroup (relators m n s)),
      S.map e = T.map e ↔ S = T :=
    fun T ↦ ⟨fun h ↦ Multiset.map_injective e.injective h, congrArg (Multiset.map e)⟩
  have hformA_map : ∀ (a c : ℕ) (b : Fin (m - 1) → ℕ),
      (Finset.univ.val.map fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) +
          Multiset.replicate (n - 1) (y m n s hs ^ c) =
        ((Finset.univ.val.map fun i : Fin (m - 1) ↦
            PresentedGroup.of (rels := relators m n s) false ^ a *
              PresentedGroup.of true ^ b i) +
          Multiset.replicate (n - 1) (PresentedGroup.of true ^ c)).map e := by
    intro a c b
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate]
    refine congrArg₂ (· + ·) ?_ (by simp [e])
    refine congrArg (fun f ↦ Finset.univ.val.map f) ?_
    funext i
    simp [e]
  have hrefl_map :
      x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ (x m n s hs * y m n s hs ^ 2) ::ₘ 0 =
        (PresentedGroup.of (rels := relators m n s) false ::ₘ
          (PresentedGroup.of false * PresentedGroup.of true) ::ₘ
          (PresentedGroup.of false * PresentedGroup.of true ^ 2) ::ₘ 0).map e := by
    simp [e]
  have hcos_map : ∀ b c : ℕ,
      (x m n s hs * y m n s hs ^ b) ::ₘ Multiset.replicate 2 (y m n s hs ^ c) =
        ((PresentedGroup.of (rels := relators m n s) false * PresentedGroup.of true ^ b) ::ₘ
          Multiset.replicate 2 (PresentedGroup.of true ^ c)).map e := by
    intro b c
    simp [e]
  simp only [hformA_map, hrefl_map, hcos_map, hmap_eq_iff]

end InverseTheorem

/-! ### 5. Concrete Intended-Domain Instantiations -/

section Witnesses

/-- Exact small Davenport constant $\mathsf{d}(G_{2,3}) = 3$ on the canonical group `G23`. -/
theorem witness23_smallDavenport_eq : Group.smallDavenport G23 = 3 :=
  smallDavenport_eq witness23_orderOf_prime

/-- Exact small Davenport constant $\mathsf{d}(G_{3,7}^\star) = 8$ on $(m, n, s) = (3, 7, 2)$. -/
theorem witness37_smallDavenport_eq :
    Group.smallDavenport
      (BassMetacyclicGroup 3 7 2 (pow_eq_one_of_orderOf_eq witness37_orderOf_n)) = 8 :=
  smallDavenport_eq witness37_orderOf_prime

/-- Exact small Davenport constant $\mathsf{d}(G_{2,9}^\star) = 9$ on the prime-power group
$(m, n, s) = (2, 9, -1)$. -/
theorem witness29_smallDavenport_eq :
    Group.smallDavenport
      (BassMetacyclicGroup 2 9 (-1) (pow_eq_one_of_orderOf_eq witness29_orderOf_n)) = 9 :=
  smallDavenport_eq witness29_orderOf_prime

/-- Exact small Davenport constant $\mathsf{d}(G_{3,133}^\star) = 134$ on the composite-modulus
group $(m, n, s) = (3, 133, 11)$ ($133 = 7 \cdot 19$). -/
theorem witness3_133_smallDavenport_eq :
    Group.smallDavenport
      (BassMetacyclicGroup 3 133 11 (pow_eq_one_of_orderOf_eq witness3_133_orderOf_n)) = 134 :=
  smallDavenport_eq witness3_133_orderOf_prime

/-- Concrete instantiation of the exceptional branch of `isProdOneFree_iff_of_card_eq` on `G23`
verifying the reflection triple $x \cdot xy \cdot xy^2$. -/
theorem witness23_inverse_reflections :
    let S : Multiset G23 :=
      x 2 3 (-1) (by decide) ::ₘ
        (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide)) ::ₘ
        (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide) ^ 2) ::ₘ 0
    S.card = 3 ∧ S.IsProdOneFree ∧ Nonempty (G23 ≃* G23) := by
  intro S
  have hcard : S.card = 2 + 3 - 2 := rfl
  refine ⟨rfl, ?_, ⟨MulEquiv.refl G23⟩⟩
  rw [isProdOneFree_iff_of_card_eq witness23_orderOf_prime hcard]
  exact Or.inr ⟨⟨MulEquiv.refl G23⟩, Or.inl rfl⟩

/-- Concrete instantiation of the general branch of `isProdOneFree_iff_of_card_eq` on the
non-dihedral composite-modulus group $(m, n, s) = (3, 133, 11)$
($G_{3,133}^\star \not\cong G_{2,3}$) with $a = 2$, $c = 5$, and varying coset exponents
$b = (17, 83)$. -/
theorem witness3_133_inverse_form_a :
    let hs := pow_eq_one_of_orderOf_eq witness3_133_orderOf_n
    let S : Multiset (BassMetacyclicGroup 3 133 11 hs) :=
      (Finset.univ.val.map fun i : Fin 2 ↦
          x 3 133 11 hs ^ 2 * y 3 133 11 hs ^ (if i.val = 0 then 17 else 83)) +
        Multiset.replicate 132 (y 3 133 11 hs ^ 5)
    S.card = 134 ∧ S.IsProdOneFree ∧
      ¬ Nonempty (BassMetacyclicGroup 3 133 11 hs ≃* G23) := by
  intro hs S
  have hcard : S.card = 3 + 133 - 2 := by
    simp [S]
  refine ⟨hcard, ?_, witness3_133_not_mulEquiv_G23⟩
  rw [isProdOneFree_iff_of_card_eq witness3_133_orderOf_prime hcard]
  exact Or.inl ⟨witness3_133_not_mulEquiv_G23, 2, 5, (fun i ↦ if i.val = 0 then 17 else 83),
    by decide, by decide, rfl⟩

end Witnesses

end BassMetacyclicGroup

end Papers.arxiv_2502_13409

end
