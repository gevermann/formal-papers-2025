module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Sarkar, Kalyan Hansda, Makhan Maji,
   "Linear Codes Derived from the Structure of Unit Graphs Over $\mathbb{Z}_n$",
   arXiv:2503.03421 (v1), https://arxiv.org/abs/2503.03421. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.DiamBound
public import PaperLib.Combinatorics.SimpleGraph.UnitGraph
public import Mathlib.Data.ZMod.Defs

import Papers.arxiv_2503_03421.Preliminaries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Structural Properties of Unit Graphs Over Direct Products of Modular Rings

This module formalizes Theorems 2.3, 2.4, 2.5, and 2.8 of Sarkar, Hansda, and Maji,
*"Linear Codes Derived from the Structure of Unit Graphs Over $\mathbb{Z}_n$"*
(`arXiv:2503.03421v1`):

1. **Edge count**: exact edge cardinality of
   `unitGraph (∀ i, ZMod (n i))` for arbitrary positive integers `n i ≥ 1`.
2. **Bipartiteness**: bipartiteness of `unitGraph (∀ i, ZMod (n i))` when
   at least one (in particular, a unique) modulus `n i` is even.
3. **Odd prime-power products**: connectedness, diameter bound `diam ≤ 2`,
   minimum degree `∏ i, φ(p i ^ n i) - 1`, and global edge connectivity for
   `unitGraph (∀ i, ZMod (p i ^ n i))` with odd primes `p i` and `n i ≥ 1`, `r ≥ 1`.
4. **Mixed odd and `2`-power products**: connectedness, diameter bound `diam ≤ 3`,
   minimum degree `2 ^ (m - 1) * ∏ i, φ(p i ^ n i)`, and global edge connectivity for
   `unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` with odd primes `p i`, `n i ≥ 1`, and
   `m ≥ 1`.

## Main results

* `Papers.arxiv_2503_03421.two_mul_card_edgeFinset_unitGraph_pi_zmod_of_all_odd`
* `Papers.arxiv_2503_03421.card_edgeFinset_unitGraph_pi_zmod_of_all_odd`
* `Papers.arxiv_2503_03421.two_mul_card_edgeFinset_unitGraph_pi_zmod_of_exists_even`
* `Papers.arxiv_2503_03421.card_edgeFinset_unitGraph_pi_zmod_of_exists_even`
* `Papers.arxiv_2503_03421.isBipartite_unitGraph_pi_zmod_of_exists_even`
* `Papers.arxiv_2503_03421.isBipartite_unitGraph_pi_zmod_of_existsUnique_even`
* `Papers.arxiv_2503_03421.ediam_unitGraph_pi_odd_prime_pow_le_two`
* `Papers.arxiv_2503_03421.connected_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.diam_unitGraph_pi_odd_prime_pow_le_two`
* `Papers.arxiv_2503_03421.minDegree_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.edgeConnectivity_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.edgeConnectivity_toNat_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.ediam_unitGraph_pi_odd_prod_two_pow_le_three`
* `Papers.arxiv_2503_03421.connected_unitGraph_pi_odd_prod_two_pow`
* `Papers.arxiv_2503_03421.diam_unitGraph_pi_odd_prod_two_pow_le_three`
* `Papers.arxiv_2503_03421.isBipartite_unitGraph_pi_odd_prod_two_pow`
* `Papers.arxiv_2503_03421.minDegree_unitGraph_pi_odd_prod_two_pow`
* `Papers.arxiv_2503_03421.edgeConnectivity_unitGraph_pi_odd_prod_two_pow`
* `Papers.arxiv_2503_03421.edgeConnectivity_toNat_unitGraph_pi_odd_prod_two_pow`

## Source correspondence

`Apurba_1.tex` (Section 2):
* Theorem 2.3 (`Apurba_1.tex:149-152`):
  `two_mul_card_edgeFinset_unitGraph_pi_zmod_of_all_odd`,
  `card_edgeFinset_unitGraph_pi_zmod_of_all_odd`,
  `two_mul_card_edgeFinset_unitGraph_pi_zmod_of_exists_even`,
  `card_edgeFinset_unitGraph_pi_zmod_of_exists_even`.
* Theorem 2.4 (`Apurba_1.tex:155-161`):
  `isBipartite_unitGraph_pi_zmod_of_exists_even`,
  `isBipartite_unitGraph_pi_zmod_of_existsUnique_even`.
* Theorem 2.5 (`Apurba_1.tex:176-186`) (1)--(3):
  `ediam_unitGraph_pi_odd_prime_pow_le_two`,
  `connected_unitGraph_pi_odd_prime_pow`,
  `diam_unitGraph_pi_odd_prime_pow_le_two`,
  `minDegree_unitGraph_pi_odd_prime_pow`,
  `edgeConnectivity_unitGraph_pi_odd_prime_pow`,
  `edgeConnectivity_toNat_unitGraph_pi_odd_prime_pow`.
* Theorem 2.8 (`Apurba_1.tex:253-262`) (1)--(3):
  `ediam_unitGraph_pi_odd_prod_two_pow_le_three`,
  `connected_unitGraph_pi_odd_prod_two_pow`,
  `diam_unitGraph_pi_odd_prod_two_pow_le_three`,
  `isBipartite_unitGraph_pi_odd_prod_two_pow`,
  `minDegree_unitGraph_pi_odd_prod_two_pow`,
  `edgeConnectivity_unitGraph_pi_odd_prod_two_pow`,
  `edgeConnectivity_toNat_unitGraph_pi_odd_prod_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_03421

open SimpleGraph

/-! ### Edge Count and Bipartiteness of `G(ℤ_{n_1} ⊕ ⋯ ⊕ ℤ_{n_r})` -/

section ProductZMod

private lemma isUnit_pi_iff {ι : Type*} {α : ι → Type*} [∀ i, Monoid (α i)]
    {x : ∀ i, α i} : IsUnit x ↔ ∀ i, IsUnit (x i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨⟨u.1 i, u⁻¹.1 i, congrFun u.mul_inv i, congrFun u.inv_mul i⟩, congrFun hu i⟩
  · refine ⟨⟨fun i ↦ (h i).unit.1, fun i ↦ (h i).unit⁻¹.1,
      funext fun i ↦ (h i).unit.mul_inv, funext fun i ↦ (h i).unit.inv_mul⟩,
      funext fun i ↦ (h i).unit_spec⟩

private instance instDecidablePredIsUnitPi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Monoid (α i)] [∀ i, DecidablePred (IsUnit : α i → Prop)] :
    DecidablePred (IsUnit : (∀ i, α i) → Prop) :=
  fun _ ↦ decidable_of_iff' _ isUnit_pi_iff

private instance instDecidableRelUnitGraphProd {R S : Type*} [Ring R] [Ring S]
    [DecidableEq R] [DecidableEq S]
    [DecidablePred (IsUnit : R → Prop)] [DecidablePred (IsUnit : S → Prop)] :
    DecidableRel (unitGraph (R × S)).Adj :=
  fun a b ↦ decidable_of_iff' (a ≠ b ∧ IsUnit (a.1 + b.1) ∧ IsUnit (a.2 + b.2))
    (by rw [unitGraph_adj, Prod.isUnit_iff]; rfl)

private lemma isBipartite_unitGraph_of_ringHom_zmod_two {R : Type*} [Ring R]
    (f : R →+* ZMod 2) : (unitGraph R).IsBipartite := by
  let col : R → Fin 2 := fun x ↦ ⟨(f x).val, (f x).val_lt⟩
  refine ⟨Coloring.mk col fun {x y} hadj hcol ↦ ?_⟩
  have hu : IsUnit (f x + f y) := by
    rw [← map_add]
    exact hadj.2.map f
  have hne0 : (f x + f y).val ≠ 0 :=
    fun h0 ↦ hu.ne_zero (ZMod.val_injective 2 (by simpa using h0))
  have hval : (f x).val = (f y).val := Fin.ext_iff.mp hcol
  rw [ZMod.val_add, hval] at hne0
  have hxlt := (f y).val_lt
  omega

private lemma minDegree_congr_inst {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (instF1 instF2 : Fintype V) (instD1 instD2 : DecidableRel G.Adj) :
    @SimpleGraph.minDegree V G instF1 instD1 = @SimpleGraph.minDegree V G instF2 instD2 := by
  let f1 (v : V) : Fintype (G.neighborSet v) :=
    @Subtype.fintype V (· ∈ G.neighborSet v) (instD1 v) instF1
  let f2 (v : V) : Fintype (G.neighborSet v) :=
    @Subtype.fintype V (· ∈ G.neighborSet v) (instD2 v) instF2
  have hdeg : ∀ v : V,
      @SimpleGraph.degree V G v (f1 v) = @SimpleGraph.degree V G v (f2 v) := by
    intro v
    rw [← @SimpleGraph.card_neighborFinset_eq_degree V G v (f1 v),
      ← @SimpleGraph.card_neighborFinset_eq_degree V G v (f2 v)]
    refine Finset.card_bij
      (s := @SimpleGraph.neighborFinset V G v (f1 v))
      (t := @SimpleGraph.neighborFinset V G v (f2 v))
      (fun w _ ↦ w)
      (fun w hw ↦ (@SimpleGraph.mem_neighborFinset V G v (f2 v) w).mpr
        ((@SimpleGraph.mem_neighborFinset V G v (f1 v) w).mp hw))
      (fun _ _ _ _ h ↦ h)
      (fun w hw ↦ ⟨w, (@SimpleGraph.mem_neighborFinset V G v (f1 v) w).mpr
        ((@SimpleGraph.mem_neighborFinset V G v (f2 v) w).mp hw), rfl⟩)
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := @SimpleGraph.exists_minimal_degree_vertex V G instF2 instD2 _
    have hle := @SimpleGraph.minDegree_le_degree V G instF1 instD1 v
    rw [hv]
    exact hle.trans_eq (hdeg v)
  · obtain ⟨v, hv⟩ := @SimpleGraph.exists_minimal_degree_vertex V G instF1 instD1 _
    have hle := @SimpleGraph.minDegree_le_degree V G instF2 instD2 v
    rw [hv]
    exact hle.trans_eq (hdeg v).symm

private lemma card_units_pi_zmod {r : ℕ} {n : Fin r → ℕ} [∀ i, NeZero (n i)] :
    Fintype.card (∀ i, ZMod (n i))ˣ = ∏ i, (n i).totient := by
  classical
  let e₁ : (∀ i, ZMod (n i))ˣ ≃ {x : ∀ i, ZMod (n i) // ∀ i, IsUnit (x i)} :=
    { toFun := fun u ↦ ⟨u.1, isUnit_pi_iff.mp u.isUnit⟩
      invFun := fun x ↦ (isUnit_pi_iff.mpr x.2).unit
      left_inv := fun u ↦ Units.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  let e₂ : (∀ i, {a : ZMod (n i) // IsUnit a}) ≃ ∀ i, (ZMod (n i))ˣ :=
    Equiv.piCongrRight fun _ ↦
      { toFun := fun a ↦ a.2.unit
        invFun := fun u ↦ ⟨u.1, u.isUnit⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Units.ext rfl }
  let e₃ : {x : ∀ i, ZMod (n i) // ∀ i, IsUnit (x i)} ≃ ∀ i, {a : ZMod (n i) // IsUnit a} :=
    Equiv.subtypePiEquivPi
  rw [Fintype.card_congr (e₁.trans (e₃.trans e₂)), Fintype.card_pi]
  simp [ZMod.card_units_eq_totient]

private lemma isUnit_two_pi_zmod_iff {r : ℕ} {n : Fin r → ℕ} :
    IsUnit (2 : ∀ i, ZMod (n i)) ↔ ∀ i, Odd (n i) := by
  rw [isUnit_pi_iff]
  refine forall_congr' fun i ↦ ?_
  have hcast : (2 : ZMod (n i)) = ((2 : ℕ) : ZMod (n i)) := Nat.cast_ofNat
  rw [Pi.ofNat_apply, hcast, ZMod.isUnit_iff_coprime, Nat.coprime_two_left]

private lemma edgeFinset_card_congr_inst {V : Type*} (G : SimpleGraph V)
    (inst1 inst2 : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset V G inst1).card = (@SimpleGraph.edgeFinset V G inst2).card := by
  rw [Subsingleton.elim inst1 inst2]

/-- Twice the number of edges in `unitGraph (∀ i, ZMod (n i))` when all `n i ≥ 1` are odd. -/
theorem two_mul_card_edgeFinset_unitGraph_pi_zmod_of_all_odd {r : ℕ} {n : Fin r → ℕ}
    [∀ i, NeZero (n i)] (hodd : ∀ i, Odd (n i)) :
    2 * (unitGraph (∀ i, ZMod (n i))).edgeFinset.card =
      ((∏ i, n i) - 1) * ∏ i, (n i).totient := by
  rw [edgeFinset_card_congr_inst _ _ _,
    two_mul_card_edgeFinset_unitGraph_of_isUnit_two (isUnit_two_pi_zmod_iff.mpr hodd),
    Nat.card_eq_fintype_card, Fintype.card_pi, card_units_pi_zmod]
  simp [ZMod.card]

/-- Exact number of edges in `unitGraph (∀ i, ZMod (n i))` when all `n i ≥ 1` are odd. -/
theorem card_edgeFinset_unitGraph_pi_zmod_of_all_odd {r : ℕ} {n : Fin r → ℕ}
    [∀ i, NeZero (n i)] (hodd : ∀ i, Odd (n i)) :
    (unitGraph (∀ i, ZMod (n i))).edgeFinset.card =
      ((∏ i, n i) - 1) * (∏ i, (n i).totient) / 2 := by
  have h := two_mul_card_edgeFinset_unitGraph_pi_zmod_of_all_odd hodd
  omega

/-- Twice the number of edges in `unitGraph (∀ i, ZMod (n i))` when at least one `n i ≥ 1` is
even. -/
theorem two_mul_card_edgeFinset_unitGraph_pi_zmod_of_exists_even {r : ℕ} {n : Fin r → ℕ}
    [∀ i, NeZero (n i)] (heven : ∃ i, Even (n i)) :
    2 * (unitGraph (∀ i, ZMod (n i))).edgeFinset.card =
      (∏ i, n i) * ∏ i, (n i).totient := by
  have hnot2 : ¬ IsUnit (2 : ∀ i, ZMod (n i)) := by
    rw [isUnit_two_pi_zmod_iff]
    intro hall
    obtain ⟨i, hi⟩ := heven
    exact Nat.not_odd_iff_even.mpr hi (hall i)
  rw [edgeFinset_card_congr_inst _ _ _,
    two_mul_card_edgeFinset_unitGraph_of_not_isUnit_two hnot2,
    Nat.card_eq_fintype_card, Fintype.card_pi, card_units_pi_zmod]
  simp [ZMod.card]

/-- Exact number of edges in `unitGraph (∀ i, ZMod (n i))` when at least one `n i ≥ 1` is even.
-/
theorem card_edgeFinset_unitGraph_pi_zmod_of_exists_even {r : ℕ} {n : Fin r → ℕ}
    [∀ i, NeZero (n i)] (heven : ∃ i, Even (n i)) :
    (unitGraph (∀ i, ZMod (n i))).edgeFinset.card =
      (∏ i, n i) * (∏ i, (n i).totient) / 2 := by
  have h := two_mul_card_edgeFinset_unitGraph_pi_zmod_of_exists_even heven
  omega

/-- Whenever at least one modulus `n i` is even, `unitGraph (∀ i, ZMod (n i))` is bipartite via
parity on that coordinate. -/
theorem isBipartite_unitGraph_pi_zmod_of_exists_even {r : ℕ} {n : Fin r → ℕ}
    (heven : ∃ i, Even (n i)) :
    (unitGraph (∀ i, ZMod (n i))).IsBipartite := by
  obtain ⟨i₀, hi₀⟩ := heven
  let proj : (∀ i, ZMod (n i)) →+* ZMod 2 :=
    (ZMod.castHom (even_iff_two_dvd.mp hi₀) (ZMod 2)).comp (Pi.evalRingHom _ i₀)
  exact isBipartite_unitGraph_of_ringHom_zmod_two proj

/-- When a unique modulus among `n_1, …, n_r` is even, `unitGraph (∀ i, ZMod (n i))` is
bipartite. -/
theorem isBipartite_unitGraph_pi_zmod_of_existsUnique_even {r : ℕ} {n : Fin r → ℕ}
    (huniq : ∃! i, Even (n i)) :
    (unitGraph (∀ i, ZMod (n i))).IsBipartite :=
  isBipartite_unitGraph_pi_zmod_of_exists_even huniq.exists

end ProductZMod

/-! ### Odd Prime-Power Products: Connectivity, Diameter `≤ 2`, and Edge Connectivity -/

section OddPrimePowerProduct

private lemma zmod_prime_pow_isUnit_iff_cast_ne_zero {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (a : ZMod (p ^ n)) :
    IsUnit a ↔ ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p) a ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hcast :
      ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p) a = (a.val : ZMod p) := by
    rw [← map_natCast (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)),
      ZMod.natCast_zmod_val]
  rw [isUnit_zmod_prime_pow_iff hp hn a, ne_eq, hcast, ZMod.natCast_eq_zero_iff]

private lemma exists_zmod_odd_prime_pow_sum_units {p n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) (a b : ZMod (p ^ n)) :
    ∃ c : ZMod (p ^ n), IsUnit (a + c) ∧ IsUnit (c + b) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let f : ZMod (p ^ n) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hcard : 2 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  have hsub_lt : ({-f a, -f b} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_two hcard
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  let c : ZMod (p ^ n) := (u.val : ZMod (p ^ n))
  have hfc : f c = u := by
    change ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
      ((u.val : ℕ) : ZMod (p ^ n)) = u
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨c, ?_, ?_⟩
  · rw [zmod_prime_pow_isUnit_iff_cast_ne_zero hn, map_add, hfc]
    intro hzero
    exact hu.1 (eq_neg_of_add_eq_zero_right hzero)
  · rw [zmod_prime_pow_isUnit_iff_cast_ne_zero hn, map_add, hfc]
    intro hzero
    exact hu.2 (eq_neg_of_add_eq_zero_left hzero)

private lemma exists_zmod_odd_prime_pow_common_neighbor {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) {a b : ZMod (p ^ n)} (hnot_adj : ¬ (unitGraph (ZMod (p ^ n))).Adj a b) :
    ∃ c : ZMod (p ^ n), a ≠ c ∧ c ≠ b ∧ IsUnit (a + c) ∧ IsUnit (c + b) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hgt1 : 1 < p ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) hp.one_lt
  have : Nontrivial (ZMod (p ^ n)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt hgt1)
  let f : ZMod (p ^ n) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
  by_cases hab : a = b
  · subst hab
    by_cases ha : IsUnit a
    · refine ⟨0, ha.ne_zero, ha.ne_zero.symm, ?_, ?_⟩
      · rwa [add_zero]
      · rwa [zero_add]
    · refine ⟨1, fun h1 ↦ ha (h1 ▸ isUnit_one), fun h1 ↦ ha (h1.symm ▸ isUnit_one), ?_, ?_⟩
      · rw [add_comm]
        exact unit_add_nonUnit_isUnit hp isUnit_one ha
      · exact unit_add_nonUnit_isUnit hp isUnit_one ha
  · have hnot_u : ¬ IsUnit (a + b) := fun hu ↦ hnot_adj ⟨hab, hu⟩
    have hfab : f b = -f a := by
      have h0 : f (a + b) = 0 := by
        by_contra hne
        exact hnot_u ((zmod_prime_pow_isUnit_iff_cast_ne_zero hn (a + b)).mpr hne)
      rw [map_add] at h0
      exact eq_neg_of_add_eq_zero_right h0
    by_cases ha : IsUnit a
    · have hfa0 : f a ≠ 0 := (zmod_prime_pow_isUnit_iff_cast_ne_zero hn a).mp ha
      have hfb0 : f b ≠ 0 := by
        rw [hfab, neg_ne_zero]
        exact hfa0
      have hb : IsUnit b := (zmod_prime_pow_isUnit_iff_cast_ne_zero hn b).mpr hfb0
      refine ⟨0, ha.ne_zero, hb.ne_zero.symm, ?_, ?_⟩
      · rwa [add_zero]
      · rwa [zero_add]
    · refine ⟨1, fun h1 ↦ ha (h1 ▸ isUnit_one), ?_, ?_, ?_⟩
      · intro h1
        apply hnot_u
        rw [← h1]
        exact nonUnit_add_unit_isUnit hp ha isUnit_one
      · rw [add_comm]
        exact unit_add_nonUnit_isUnit hp isUnit_one ha
      · have hfa0 : f a = 0 := by
          by_contra hne
          exact ha ((zmod_prime_pow_isUnit_iff_cast_ne_zero hn a).mpr hne)
        have hb : ¬ IsUnit b := by
          intro hbu
          have hfb0 : f b ≠ 0 := (zmod_prime_pow_isUnit_iff_cast_ne_zero hn b).mp hbu
          rw [hfab, hfa0, neg_zero] at hfb0
          exact hfb0 rfl
        exact unit_add_nonUnit_isUnit hp isUnit_one hb

/-- For odd primes `p_1, …, p_r` (`r ≥ 1`) and exponents `n_1, …, n_r ≥ 1`, the unit graph
`unitGraph (∀ i, ZMod (p i ^ n i))` has extended diameter at most `2`. -/
theorem ediam_unitGraph_pi_odd_prime_pow_le_two {r : ℕ} {p n : Fin r → ℕ} (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).ediam ≤ 2 := by
  classical
  refine ediam_le_of_edist_le fun a b ↦ ?_
  by_cases hadj : (unitGraph (∀ i, ZMod (p i ^ n i))).Adj a b
  · exact (edist_le hadj.toWalk).trans (by simp)
  · have hcoord : ∃ i₀ : Fin r, ¬ (unitGraph (ZMod (p i₀ ^ n i₀))).Adj (a i₀) (b i₀) := by
      by_contra hall
      push Not at hall
      apply hadj
      let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
      refine ⟨fun hab ↦ (hall i₀).1 (congrFun hab i₀), ?_⟩
      rw [isUnit_pi_iff]
      exact fun i ↦ (hall i).2
    obtain ⟨i₀, hi₀⟩ := hcoord
    obtain ⟨c₀, hac₀, hc₀b, huac₀, huc₀b⟩ :=
      exists_zmod_odd_prime_pow_common_neighbor (hp i₀).1 (hn i₀) hi₀
    have hex : ∀ i : Fin r, ∃ c_i : ZMod (p i ^ n i),
        IsUnit (a i + c_i) ∧ IsUnit (c_i + b i) :=
      fun i ↦ exists_zmod_odd_prime_pow_sum_units (hp i).1 (hp i).2 (hn i) (a i) (b i)
    choose c' hc' using hex
    let c : ∀ i, ZMod (p i ^ n i) := Function.update c' i₀ c₀
    have hac : (unitGraph (∀ i, ZMod (p i ^ n i))).Adj a c := by
      refine ⟨fun heq ↦ hac₀ (by simpa [c] using congrFun heq i₀), ?_⟩
      rw [isUnit_pi_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        simpa [c] using huac₀
      · simpa [c, hi] using (hc' i).1
    have hcb : (unitGraph (∀ i, ZMod (p i ^ n i))).Adj c b := by
      refine ⟨fun heq ↦ hc₀b (by simpa [c] using congrFun heq i₀), ?_⟩
      rw [isUnit_pi_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        simpa [c] using huc₀b
      · simpa [c, hi] using (hc' i).2
    let w := Walk.cons hac hcb.toWalk
    exact (edist_le w).trans (Nat.cast_le.mpr (by simp [w]))

/-- For odd primes `p_1, …, p_r` (`r ≥ 1`) and exponents `n_1, …, n_r ≥ 1`,
`unitGraph (∀ i, ZMod (p i ^ n i))` is connected. -/
theorem connected_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).Connected :=
  connected_iff_ediam_ne_top.mpr
    (lt_of_le_of_lt (ediam_unitGraph_pi_odd_prime_pow_le_two hr hp hn) (ENat.natCast_lt_top 2)).ne

/-- For odd primes `p_1, …, p_r` (`r ≥ 1`) and exponents `n_1, …, n_r ≥ 1`,
`unitGraph (∀ i, ZMod (p i ^ n i))` has diameter at most `2`. -/
theorem diam_unitGraph_pi_odd_prime_pow_le_two {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).diam ≤ 2 := by
  have hed_ne : (unitGraph (∀ i, ZMod (p i ^ n i))).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp (connected_unitGraph_pi_odd_prime_pow hr hp hn)
  have hcast : ((unitGraph (∀ i, ZMod (p i ^ n i))).diam : ℕ∞) ≤ (2 : ℕ) := by
    rw [natCast_diam_eq_ediam_iff.mpr hed_ne]
    exact ediam_unitGraph_pi_odd_prime_pow_le_two hr hp hn
  exact Nat.cast_le.mp hcast

private lemma nontrivial_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ} (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    Nontrivial (∀ i, ZMod (p i ^ n i)) := by
  let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  have hgt1 : 1 < p i₀ ^ n i₀ :=
    Nat.one_lt_pow (Nat.ne_of_gt (hn i₀)) (hp i₀).1.one_lt
  have : NeZero (p i₀ ^ n i₀) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hgt1)⟩
  have : Nontrivial (ZMod (p i₀ ^ n i₀)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt hgt1)
  refine ⟨⟨fun _ ↦ 0, fun i ↦ if i = i₀ then 1 else 0, fun h ↦ ?_⟩⟩
  have h0 := congrFun h i₀
  simp only [↓reduceIte] at h0
  exact zero_ne_one h0

/-- Minimum degree of `unitGraph (∀ i, ZMod (p i ^ n i))` for odd primes `p_1, …, p_r` (`r ≥ 1`)
and exponents `n_1, …, n_r ≥ 1`. -/
theorem minDegree_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).minDegree =
      (∏ i, (p i ^ n i).totient) - 1 := by
  have : Nontrivial (∀ i, ZMod (p i ^ n i)) := nontrivial_pi_odd_prime_pow hr hp hn
  have h2 : IsUnit (2 : ∀ i, ZMod (p i ^ n i)) :=
    isUnit_two_pi_zmod_iff.mpr fun i ↦ (hp i).2.pow
  rw [minDegree_congr_inst _ _ _ _ _, minDegree_unitGraph_of_isUnit_two h2,
    Nat.card_eq_fintype_card, card_units_pi_zmod]

/-- Extended global edge connectivity of `unitGraph (∀ i, ZMod (p i ^ n i))` for odd primes
`p_1, …, p_r` (`r ≥ 1`) and exponents `n_1, …, n_r ≥ 1`. -/
theorem edgeConnectivity_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).edgeConnectivity =
      ((∏ i, (p i ^ n i).totient) - 1 : ℕ) := by
  have : Nontrivial (∀ i, ZMod (p i ^ n i)) := nontrivial_pi_odd_prime_pow hr hp hn
  rw [edgeConnectivity_eq_minDegree_of_ediam_le_two _
      (ediam_unitGraph_pi_odd_prime_pow_le_two hr hp hn),
    minDegree_congr_inst _ _ _ _ _,
    minDegree_unitGraph_pi_odd_prime_pow hr hp hn]

/-- Natural-number global edge connectivity of `unitGraph (∀ i, ZMod (p i ^ n i))` for odd primes
`p_1, …, p_r` (`r ≥ 1`) and exponents `n_1, …, n_r ≥ 1`. -/
theorem edgeConnectivity_toNat_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).edgeConnectivity.toNat =
      (∏ i, (p i ^ n i).totient) - 1 := by
  rw [edgeConnectivity_unitGraph_pi_odd_prime_pow hr hp hn, ENat.toNat_natCast]

end OddPrimePowerProduct

/-! ### Mixed Odd and `2`-Power Products: Connectivity, Diameter `≤ 3`, and Edge Connectivity -/

section OddProdTwoPow

private lemma exists_pi_odd_prime_pow_sum_units {r : ℕ} {p n : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) (a b : ∀ i, ZMod (p i ^ n i)) :
    ∃ c : ∀ i, ZMod (p i ^ n i), IsUnit (a + c) ∧ IsUnit (c + b) := by
  have hex : ∀ i : Fin r, ∃ c_i : ZMod (p i ^ n i), IsUnit (a i + c_i) ∧ IsUnit (c_i + b i) :=
    fun i ↦ exists_zmod_odd_prime_pow_sum_units (hp i).1 (hp i).2 (hn i) (a i) (b i)
  choose c hc using hex
  refine ⟨c, ?_, ?_⟩
  · rw [isUnit_pi_iff]
    exact fun i ↦ (hc i).1
  · rw [isUnit_pi_iff]
    exact fun i ↦ (hc i).2

/-- For odd primes `p_1, …, p_r`, exponents `n_1, …, n_r ≥ 1`, and `m ≥ 1`, the unit graph
`unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` has extended diameter at most `3`. -/
theorem ediam_unitGraph_pi_odd_prod_two_pow_le_three {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).ediam ≤ 3 := by
  have h2m_gt1 : 1 < 2 ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm) (by decide)
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one h2m_gt1)⟩
  have : Nontrivial (ZMod (2 ^ m)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt h2m_gt1)
  refine ediam_le_of_edist_le fun ⟨a₁, t₁⟩ ⟨b₁, t₂⟩ ↦ ?_
  by_cases ht₁ : IsUnit t₁
  · by_cases ht₂ : IsUnit t₂
    · obtain ⟨c₁, hac₁, hc₁b⟩ := exists_pi_odd_prime_pow_sum_units hp hn a₁ b₁
      have hadj1 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (a₁, t₁) (c₁, 0) :=
        ⟨fun h ↦ ht₁.ne_zero (congrArg Prod.snd h),
          Prod.isUnit_iff.mpr ⟨hac₁, show IsUnit (t₁ + 0) by rw [add_zero]; exact ht₁⟩⟩
      have hadj2 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (c₁, 0) (b₁, t₂) :=
        ⟨fun h ↦ ht₂.ne_zero (congrArg Prod.snd h).symm,
          Prod.isUnit_iff.mpr ⟨hc₁b, show IsUnit (0 + t₂) by rw [zero_add]; exact ht₂⟩⟩
      exact (edist_le (Walk.cons hadj1 hadj2.toWalk)).trans (Nat.cast_le.mpr (by simp))
    · obtain ⟨c₁, hac₁, _⟩ := exists_pi_odd_prime_pow_sum_units hp hn a₁ b₁
      obtain ⟨d₁, hc₁d, hd₁b⟩ := exists_pi_odd_prime_pow_sum_units hp hn c₁ b₁
      have hadj1 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (a₁, t₁) (c₁, t₂) :=
        ⟨fun h ↦ by
            have hs : t₁ = t₂ := congrArg Prod.snd h
            exact ht₂ (hs ▸ ht₁),
          Prod.isUnit_iff.mpr ⟨hac₁, unit_add_nonUnit_isUnit Nat.prime_two ht₁ ht₂⟩⟩
      have hadj2 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (c₁, t₂) (d₁, 1) :=
        ⟨fun h ↦ by
            have hs : t₂ = 1 := congrArg Prod.snd h
            exact ht₂ (hs ▸ isUnit_one),
          Prod.isUnit_iff.mpr ⟨hc₁d, nonUnit_add_unit_isUnit Nat.prime_two ht₂ isUnit_one⟩⟩
      have hadj3 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (d₁, 1) (b₁, t₂) :=
        ⟨fun h ↦ by
            have hs : (1 : ZMod (2 ^ m)) = t₂ := congrArg Prod.snd h
            exact ht₂ (hs ▸ isUnit_one),
          Prod.isUnit_iff.mpr ⟨hd₁b, unit_add_nonUnit_isUnit Nat.prime_two isUnit_one ht₂⟩⟩
      exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 hadj3.toWalk))).trans
        (Nat.cast_le.mpr (by simp))
  · by_cases ht₂ : IsUnit t₂
    · obtain ⟨c₁, hac₁, _⟩ := exists_pi_odd_prime_pow_sum_units hp hn a₁ b₁
      obtain ⟨d₁, hc₁d, hd₁b⟩ := exists_pi_odd_prime_pow_sum_units hp hn c₁ b₁
      have hadj1 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (a₁, t₁) (c₁, 1) :=
        ⟨fun h ↦ by
            have hs : t₁ = 1 := congrArg Prod.snd h
            exact ht₁ (hs ▸ isUnit_one),
          Prod.isUnit_iff.mpr ⟨hac₁, nonUnit_add_unit_isUnit Nat.prime_two ht₁ isUnit_one⟩⟩
      have hadj2 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (c₁, 1) (d₁, t₁) :=
        ⟨fun h ↦ by
            have hs : (1 : ZMod (2 ^ m)) = t₁ := congrArg Prod.snd h
            exact ht₁ (hs ▸ isUnit_one),
          Prod.isUnit_iff.mpr ⟨hc₁d, unit_add_nonUnit_isUnit Nat.prime_two isUnit_one ht₁⟩⟩
      have hadj3 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (d₁, t₁) (b₁, t₂) :=
        ⟨fun h ↦ by
            have hs : t₁ = t₂ := congrArg Prod.snd h
            exact ht₁ (hs ▸ ht₂),
          Prod.isUnit_iff.mpr ⟨hd₁b, nonUnit_add_unit_isUnit Nat.prime_two ht₁ ht₂⟩⟩
      exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 hadj3.toWalk))).trans
        (Nat.cast_le.mpr (by simp))
    · obtain ⟨c₁, hac₁, hc₁b⟩ := exists_pi_odd_prime_pow_sum_units hp hn a₁ b₁
      have hadj1 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (a₁, t₁) (c₁, 1) :=
        ⟨fun h ↦ by
            have hs : t₁ = 1 := congrArg Prod.snd h
            exact ht₁ (hs ▸ isUnit_one),
          Prod.isUnit_iff.mpr ⟨hac₁, nonUnit_add_unit_isUnit Nat.prime_two ht₁ isUnit_one⟩⟩
      have hadj2 :
          (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj (c₁, 1) (b₁, t₂) :=
        ⟨fun h ↦ by
            have hs : (1 : ZMod (2 ^ m)) = t₂ := congrArg Prod.snd h
            exact ht₂ (hs ▸ isUnit_one),
          Prod.isUnit_iff.mpr ⟨hc₁b, unit_add_nonUnit_isUnit Nat.prime_two isUnit_one ht₂⟩⟩
      exact (edist_le (Walk.cons hadj1 hadj2.toWalk)).trans (Nat.cast_le.mpr (by simp))

/-- For odd primes `p_1, …, p_r`, exponents `n_1, …, n_r ≥ 1`, and `m ≥ 1`,
`unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` is connected. -/
theorem connected_unitGraph_pi_odd_prod_two_pow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Connected :=
  connected_iff_ediam_ne_top.mpr
    (lt_of_le_of_lt (ediam_unitGraph_pi_odd_prod_two_pow_le_three hp hn hm)
      (ENat.natCast_lt_top 3)).ne

/-- For odd primes `p_1, …, p_r`, exponents `n_1, …, n_r ≥ 1`, and `m ≥ 1`,
`unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` has diameter at most `3`. -/
theorem diam_unitGraph_pi_odd_prod_two_pow_le_three {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).diam ≤ 3 := by
  have hed_ne : (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp (connected_unitGraph_pi_odd_prod_two_pow hp hn hm)
  have hcast : ((unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).diam : ℕ∞) ≤ (3 : ℕ) := by
    rw [natCast_diam_eq_ediam_iff.mpr hed_ne]
    exact ediam_unitGraph_pi_odd_prod_two_pow_le_three hp hn hm
  exact Nat.cast_le.mp hcast

/-- Bipartiteness of `unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` for `m ≥ 1`. -/
theorem isBipartite_unitGraph_pi_odd_prod_two_pow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ} (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).IsBipartite := by
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (Nat.ne_of_gt hm)
  let proj : ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m)) →+* ZMod 2 :=
    (ZMod.castHom hdvd (ZMod 2)).comp (RingHom.snd _ _)
  exact isBipartite_unitGraph_of_ringHom_zmod_two proj

private lemma not_isUnit_two_pi_odd_prod_two_pow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsUnit (2 : (∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m)) := by
  intro h
  have h2 : IsUnit (2 : ZMod (2 ^ m)) := (Prod.isUnit_iff.mp h).2
  have hcast : (2 : ZMod (2 ^ m)) = ((2 : ℕ) : ZMod (2 ^ m)) := Nat.cast_ofNat
  rw [hcast, ZMod.isUnit_iff_coprime, Nat.coprime_two_left] at h2
  have hev : Even (2 ^ m) := Nat.even_pow.mpr ⟨even_two, Nat.ne_of_gt hm⟩
  exact Nat.not_odd_iff_even.mpr hev h2

/-- Minimum degree of `unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` for `m ≥ 1`. -/
theorem minDegree_unitGraph_pi_odd_prod_two_pow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    [∀ i, NeZero (p i ^ n i)]
    [DecidableRel (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).Adj]
    (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).minDegree =
      2 ^ (m - 1) * ∏ i, (p i ^ n i).totient := by
  classical
  rw [minDegree_congr_inst _ _ _ _ _,
    minDegree_unitGraph_of_not_isUnit_two (not_isUnit_two_pi_odd_prod_two_pow hm),
    Nat.card_eq_fintype_card,
    Fintype.card_congr MulEquiv.prodUnits.toEquiv, Fintype.card_prod,
    card_units_pi_zmod, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_two hm]
  simp [mul_comm]

/-- Extended global edge connectivity of `unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))`
for odd primes `p_1, …, p_r`, exponents `n_1, …, n_r ≥ 1`, and `m ≥ 1`. -/
theorem edgeConnectivity_unitGraph_pi_odd_prod_two_pow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).edgeConnectivity =
      (2 ^ (m - 1) * ∏ i, (p i ^ n i).totient : ℕ) := by
  have h2m_gt1 : 1 < 2 ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm) (by decide)
  have : Nontrivial (ZMod (2 ^ m)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt h2m_gt1)
  have : Nontrivial ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m)) :=
    ⟨⟨(0, 0), (0, 1), fun h ↦ zero_ne_one (congrArg Prod.snd h)⟩⟩
  classical
  rw [IsBipartite.edgeConnectivity_eq_minDegree_of_ediam_le_three _
      (isBipartite_unitGraph_pi_odd_prod_two_pow hm)
      (ediam_unitGraph_pi_odd_prod_two_pow_le_three hp hn hm),
    minDegree_unitGraph_pi_odd_prod_two_pow hm]

/-- Natural-number global edge connectivity of
`unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))`. -/
theorem edgeConnectivity_toNat_unitGraph_pi_odd_prod_two_pow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) (hm : 1 ≤ m) :
    (unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))).edgeConnectivity.toNat =
      2 ^ (m - 1) * ∏ i, (p i ^ n i).totient := by
  rw [edgeConnectivity_unitGraph_pi_odd_prod_two_pow hp hn hm, ENat.toNat_natCast]

end OddProdTwoPow

end Papers.arxiv_2503_03421
