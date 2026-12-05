module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring

/-!
# Index-Realizable Triples and Basic Group-Theoretic Constructions

This module defines index-realizability and compositum-feasibility for triples of positive
integers, proves equivalence with finite-group and arbitrary-universe realizations, and establishes
the elementary divisibility, product, and family results from the first two sections of
`arXiv:2511.22750`.

## Main declarations

- `Papers.arxiv_2511_22750.IndexRealizable`: predicate for a triple `(a, b, c)` of positive
  integers realized as `([G : H], [G : K], [G : H ∩ K])`.
- `Papers.arxiv_2511_22750.CompositumFeasibleOver`: predicate for `(a, b, c)` realized as
  `([E : k], [F : k], [EF : k])` over a field `k`.
- `Papers.arxiv_2511_22750.indexRealizable_iff_exists_finite_group`: reduction to finite groups.
- `Papers.arxiv_2511_22750.indexRealizable_of_group`: universe-polymorphic realization criterion.
- `Papers.arxiv_2511_22750.necessary_conditions`: `lcm a b ∣ c ∧ c ≤ a * b`.
- `Papers.arxiv_2511_22750.indexRealizable_mul`: closure under componentwise products.
- `Papers.arxiv_2511_22750.indexRealizable_mul_right`: realization of `(a, b, a * b)`.
- `Papers.arxiv_2511_22750.indexRealizable_of_lcm_dvd_of_dvd_mul`: realization when
  `lcm a b ∣ c` and `c ∣ a * b`.
- `Papers.arxiv_2511_22750.indexRealizable_sub_one_mul`: realization of `(n, n, n * (n - 1))`.
- `Papers.arxiv_2511_22750.indexRealizable_mul_prime_of_dvd_totient`: realization of
  `(n, n, n * p)` for primes `p ∣ φ(n)`.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`):
  - `\label{def: Index-Realizable}`: `IndexRealizable`,
    `indexRealizable_iff_exists_finite_group`.
  - Section 1 (`Compositum-feasible`): `CompositumFeasibleOver`.
  - `\label{prop: Necessary Conditions}`: `necessary_conditions`.
  - `\label{prop: Products of Triples}`: `indexRealizable_mul`.
  - `\label{lem: (a, b, ab)}`: `indexRealizable_mul_right`.
  - `\label{prop: (a, b, c) with lcm(a, b) dividing c dividing ab}`:
    `indexRealizable_of_lcm_dvd_of_dvd_mul`.
  - `\label{lem: (n, n, n(n-1))}`: `indexRealizable_sub_one_mul`.
  - `\label{lem: (n, n, np) if p divides phi(n)}`: `indexRealizable_mul_prime_of_dvd_totient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22750

open Subgroup

/-- A triple `(a, b, c)` of positive integers is index-realizable if there exists a group `G`
with finite-index subgroups `H` and `K` satisfying `[G : H] = a`, `[G : K] = b`, and
`[G : H ∩ K] = c`. -/
def IndexRealizable (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    ∃ (G : Type) (_ : Group G) (H K : Subgroup G),
      H.FiniteIndex ∧ K.FiniteIndex ∧ H.index = a ∧ K.index = b ∧ (H ⊓ K).index = c

/-- Definitional characterization of `IndexRealizable`. -/
theorem indexRealizable_def (a b c : ℕ) :
    IndexRealizable a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        ∃ (G : Type) (_ : Group G) (H K : Subgroup G),
          H.FiniteIndex ∧ K.FiniteIndex ∧ H.index = a ∧ K.index = b ∧ (H ⊓ K).index = c :=
  Iff.rfl

/-- Symmetry of `IndexRealizable` in the first two coordinates. -/
theorem indexRealizable_comm {a b c : ℕ} : IndexRealizable a b c ↔ IndexRealizable b a c := by
  constructor <;> rintro ⟨ha, hb, hc, G, hG, H, K, hHf, hKf, hHi, hKi, hHK⟩ <;>
    exact ⟨hb, ha, hc, G, hG, K, H, hKf, hHf, hKi, hHi, by rw [inf_comm]; exact hHK⟩

/-- Extract positivity of the entries of an index-realizable triple. -/
theorem IndexRealizable.pos {a b c : ℕ} (h : IndexRealizable a b c) :
    0 < a ∧ 0 < b ∧ 0 < c :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every group (in an arbitrary universe) with finite-index subgroups realizing `(a, b, c)`
establishes `IndexRealizable a b c`, by quotienting by the normal core of `H ⊓ K` and embedding
into a finite symmetric group. -/
theorem indexRealizable_of_group {G : Type*} [Group G] {H K : Subgroup G}
    [H.FiniteIndex] [K.FiniteIndex] {a b c : ℕ}
    (ha : H.index = a) (hb : K.index = b) (hc : (H ⊓ K).index = c) :
    IndexRealizable a b c := by
  have : (H ⊓ K).FiniteIndex := inferInstance
  have hapos : 0 < a := ha ▸ H.index_pos
  have hbpos : 0 < b := hb ▸ K.index_pos
  have hcpos : 0 < c := hc ▸ (H ⊓ K).index_pos
  refine ⟨hapos, hbpos, hcpos, ?_⟩
  let N := (H ⊓ K).normalCore
  have : N.Normal := Subgroup.normalCore_normal (H ⊓ K)
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore (H ⊓ K)
  let φ : G →* Equiv.Perm (G ⧸ (H ⊓ K)) := MulAction.toPermHom G (G ⧸ (H ⊓ K))
  have hker : φ.ker = N := (Subgroup.normalCore_eq_ker (H ⊓ K)).symm
  have : Finite (G ⧸ (H ⊓ K)) := (H ⊓ K).finite_quotient_of_finiteIndex
  let e : G ⧸ (H ⊓ K) ≃ Fin c :=
    Finite.equivFinOfCardEq (by rw [← Subgroup.index_eq_card, hc])
  let ψ : G →* Equiv.Perm (Fin c) := (Equiv.permCongrHom e).toMonoidHom.comp φ
  have hψker : ψ.ker = N := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (Equiv.permCongrHom e).injective,
      ← MonoidHom.mem_ker, hker]
  let q : G →* ψ.range := ψ.rangeRestrict
  have hqsurj : Function.Surjective q := ψ.rangeRestrict_surjective
  have hqker : q.ker = N := by
    ext x
    simp [q, MonoidHom.mem_ker, ← hψker]
  have hNH : q.ker ≤ H := by rw [hqker]; exact (H ⊓ K).normalCore_le.trans inf_le_left
  have hNK : q.ker ≤ K := by rw [hqker]; exact (H ⊓ K).normalCore_le.trans inf_le_right
  have hNHK : q.ker ≤ H ⊓ K := by rw [hqker]; exact (H ⊓ K).normalCore_le
  have hmap_inf : (H ⊓ K).map q = H.map q ⊓ K.map q := by
    apply le_antisymm
    · exact le_inf (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right)
    · rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxeq⟩⟩
      have hx : x₁⁻¹ * x₂ ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hxeq, inv_mul_cancel]
      have hx₁_mem : x₂ ∈ H := by
        have hmem := mul_mem hx₁ (hNH hx)
        simpa [mul_assoc] using hmem
      exact ⟨x₂, ⟨hx₁_mem, hx₂⟩, hxeq⟩
  refine ⟨↥ψ.range, inferInstance, H.map q, K.map q,
    Subgroup.finiteIndex_of_finite, Subgroup.finiteIndex_of_finite, ?_, ?_, ?_⟩
  · rw [H.index_map_eq hqsurj hNH, ha]
  · rw [K.index_map_eq hqsurj hNK, hb]
  · rw [← hmap_inf, (H ⊓ K).index_map_eq hqsurj hNHK, hc]

/-- A triple `(a, b, c)` is index-realizable if and only if it is realized by a finite group `G`
in `Type` with subgroups `H` and `K`. -/
theorem indexRealizable_iff_exists_finite_group (a b c : ℕ) :
    IndexRealizable a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        ∃ (G : Type) (_ : Group G) (_ : Finite G) (H K : Subgroup G),
          H.index = a ∧ K.index = b ∧ (H ⊓ K).index = c := by
  constructor
  · rintro ⟨ha, hb, hc, G, hG, H, K, hHf, hKf, hHi, hKi, hHK⟩
    let N := (H ⊓ K).normalCore
    have : (H ⊓ K).FiniteIndex := inferInstance
    have : N.Normal := Subgroup.normalCore_normal (H ⊓ K)
    have : N.FiniteIndex := Subgroup.finiteIndex_normalCore (H ⊓ K)
    let q := QuotientGroup.mk' N
    have hqsurj : Function.Surjective q := QuotientGroup.mk'_surjective N
    have hqker : q.ker = N := QuotientGroup.ker_mk' N
    have hNH : q.ker ≤ H := by rw [hqker]; exact (H ⊓ K).normalCore_le.trans inf_le_left
    have hNK : q.ker ≤ K := by rw [hqker]; exact (H ⊓ K).normalCore_le.trans inf_le_right
    have hNHK : q.ker ≤ H ⊓ K := by rw [hqker]; exact (H ⊓ K).normalCore_le
    have hmap_inf : (H ⊓ K).map q = H.map q ⊓ K.map q := by
      apply le_antisymm
      · exact le_inf (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right)
      · rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxeq⟩⟩
        have hx : x₁⁻¹ * x₂ ∈ q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hxeq, inv_mul_cancel]
        have hx₁_mem : x₂ ∈ H := by
          have hmem := mul_mem hx₁ (hNH hx)
          simpa [mul_assoc] using hmem
        exact ⟨x₂, ⟨hx₁_mem, hx₂⟩, hxeq⟩
    refine ⟨ha, hb, hc, G ⧸ N, inferInstance, N.finite_quotient_of_finiteIndex,
      H.map q, K.map q, ?_, ?_, ?_⟩
    · rw [H.index_map_eq hqsurj hNH, hHi]
    · rw [K.index_map_eq hqsurj hNK, hKi]
    · rw [← hmap_inf, (H ⊓ K).index_map_eq hqsurj hNHK, hHK]
  · rintro ⟨ha, hb, hc, G, hG, hfin, H, K, hHi, hKi, hHK⟩
    exact ⟨ha, hb, hc, G, hG, H, K,
      Subgroup.finiteIndex_of_finite, Subgroup.finiteIndex_of_finite, hHi, hKi, hHK⟩

/-- A triple `(a, b, c)` of positive integers is compositum-feasible over a field `k` if there
exist an ambient extension `L / k` and finite intermediate fields `E, F ≤ L` with `[E : k] = a`,
`[F : k] = b`, and `[EF : k] = c`. -/
def CompositumFeasibleOver.{u} (k : Type u) [Field k] (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (E F : IntermediateField k L),
      FiniteDimensional k E ∧ FiniteDimensional k F ∧
        Module.finrank k E = a ∧ Module.finrank k F = b ∧ Module.finrank k ↥(E ⊔ F) = c

/-- Definitional characterization of `CompositumFeasibleOver`. -/
theorem compositumFeasibleOver_iff.{u} (k : Type u) [Field k] (a b c : ℕ) :
    CompositumFeasibleOver k a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (E F : IntermediateField k L),
          FiniteDimensional k E ∧ FiniteDimensional k F ∧
            Module.finrank k E = a ∧ Module.finrank k F = b ∧ Module.finrank k ↥(E ⊔ F) = c :=
  Iff.rfl

/-- Necessary conditions for index-realizability: `lcm a b ∣ c` and `c ≤ a * b`. -/
theorem necessary_conditions {a b c : ℕ} (h : IndexRealizable a b c) :
    Nat.lcm a b ∣ c ∧ c ≤ a * b := by
  obtain ⟨_, _, _, G, hG, H, K, -, -, rfl, rfl, rfl⟩ := h
  refine ⟨Nat.lcm_dvd ?_ ?_, Subgroup.index_inf_le (H := H) (K := K)⟩
  · rw [← Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)]
    exact dvd_mul_left _ _
  · rw [← Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)]
    exact dvd_mul_left _ _

/-- Componentwise products of index-realizable triples are index-realizable. -/
theorem indexRealizable_mul {a b c a' b' c' : ℕ}
    (h : IndexRealizable a b c) (h' : IndexRealizable a' b' c') :
    IndexRealizable (a * a') (b * b') (c * c') := by
  obtain ⟨ha, hb, hc, G, hG, H, K, hHf, hKf, hHi, hKi, hHK⟩ := h
  obtain ⟨ha', hb', hc', G', hG', H', K', hH'f, hK'f, hH'i, hK'i, hHK'⟩ := h'
  have hprod_inf : (H.prod H') ⊓ (K.prod K') = (H ⊓ K).prod (H' ⊓ K') := by
    ext ⟨x, y⟩
    simp [Subgroup.mem_inf, Subgroup.mem_prod, and_and_and_comm]
  refine ⟨Nat.mul_pos ha ha', Nat.mul_pos hb hb', Nat.mul_pos hc hc', G × G', inferInstance,
    H.prod H', K.prod K', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_prod]
    exact mul_ne_zero (hHi ▸ ha.ne') (hH'i ▸ ha'.ne')
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_prod]
    exact mul_ne_zero (hKi ▸ hb.ne') (hK'i ▸ hb'.ne')
  · rw [Subgroup.index_prod, hHi, hH'i]
  · rw [Subgroup.index_prod, hKi, hK'i]
  · rw [hprod_inf, Subgroup.index_prod, hHK, hHK']

/-- For any positive integers `a` and `b`, the triple `(a, b, a * b)` is index-realizable. -/
theorem indexRealizable_mul_right {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IndexRealizable a b (a * b) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  let H : Subgroup (Multiplicative (ZMod a) × Multiplicative (ZMod b)) :=
    (⊥ : Subgroup (Multiplicative (ZMod a))).prod ⊤
  let K : Subgroup (Multiplicative (ZMod a) × Multiplicative (ZMod b)) :=
    (⊤ : Subgroup (Multiplicative (ZMod a))).prod ⊥
  have hHK : H ⊓ K = ⊥ := by
    ext ⟨x, y⟩
    simp [H, K, Subgroup.mem_inf, Subgroup.mem_prod, Prod.ext_iff]
  refine indexRealizable_of_group (G := Multiplicative (ZMod a) × Multiplicative (ZMod b))
    (H := H) (K := K) ?_ ?_ ?_
  · rw [Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_top, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  · rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, one_mul,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  · rw [hHK, Subgroup.index_bot, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_multiplicative,
      ZMod.card, ZMod.card]

/-- Any triple `(a, b, c)` of positive integers satisfying `lcm a b ∣ c` and `c ∣ a * b` is
index-realizable. -/
theorem indexRealizable_of_lcm_dvd_of_dvd_mul {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hlcm : Nat.lcm a b ∣ c) (hdvd : c ∣ a * b) :
    IndexRealizable a b c := by
  let d := Nat.gcd a b
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left a b
  obtain ⟨n, hn⟩ := Nat.gcd_dvd_right a b
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; omega
    · exact h
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn; omega
    · exact h
  have hlcm_eq : Nat.lcm a b = d * m * n := by
    have hmul : d * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
    have hdm : d * (d * m * n) = d * Nat.lcm a b := by
      calc
        d * (d * m * n) = (d * m) * (d * n) := by ring
        _ = a * b := by rw [← hm, ← hn]
        _ = d * Nat.lcm a b := hmul.symm
    exact (Nat.mul_left_cancel hdpos hdm).symm
  obtain ⟨e, he⟩ := hlcm_eq ▸ hlcm
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at he; omega
    · exact h
  have hedvd : e ∣ d := by
    have hab : a * b = (d * m * n) * d := by
      calc
        a * b = (d * m) * (d * n) := by rw [← hm, ← hn]
        _ = (d * m * n) * d := by ring
    have hdvd' : (d * m * n) * e ∣ (d * m * n) * d := by
      rw [← he, ← hab]
      exact hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.mul_pos hdpos hmpos) hnpos) hdvd'
  obtain ⟨f, hf⟩ := hedvd
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with rfl | h
    · simp at hf; omega
    · exact h
  have h_e : IndexRealizable e e (e * e) := indexRealizable_mul_right hepos hepos
  have h_mn : IndexRealizable m n (m * n) := indexRealizable_mul_right hmpos hnpos
  have h_f : IndexRealizable f f f := by
    have : NeZero f := ⟨hfpos.ne'⟩
    refine indexRealizable_of_group (G := Multiplicative (ZMod f)) (H := ⊥) (K := ⊥) ?_ ?_ ?_ <;>
      simp [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hprod := indexRealizable_mul (indexRealizable_mul h_e h_f) h_mn
  have ha_eq : e * f * m = a := by rw [← hf, ← hm]
  have hb_eq : e * f * n = b := by rw [← hf, ← hn]
  have hc_eq : e * e * f * (m * n) = c := by
    calc
      e * e * f * (m * n) = (e * f) * m * n * e := by ring
      _ = d * m * n * e := by rw [← hf]
      _ = c := he.symm
  rwa [ha_eq, hb_eq, hc_eq] at hprod

/-- For every integer `n > 1`, the triple `(n, n, n * (n - 1))` is index-realizable via `Sₙ`. -/
theorem indexRealizable_sub_one_mul {n : ℕ} (hn : 1 < n) :
    IndexRealizable n n (n * (n - 1)) := by
  let G := Equiv.Perm (Fin n)
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, hn⟩
  have hxne : x₀ ≠ x₁ := by simp [Fin.ext_iff, x₀, x₁]
  let H : Subgroup G := MulAction.stabilizer G x₀
  let K : Subgroup G := MulAction.stabilizer G x₁
  have hpreG : MulAction.IsPretransitive G (Fin n) :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  have hH : H.index = n := by
    rw [@MulAction.index_stabilizer_of_transitive G (Fin n) _ _ x₀ hpreG, Nat.card_fin]
  have hK : K.index = n := by
    rw [@MulAction.index_stabilizer_of_transitive G (Fin n) _ _ x₁ hpreG, Nat.card_fin]
  have hHK_rel : (H ⊓ K).relIndex H = n - 1 := by
    let α : Type := {y : Fin n // y ≠ x₀}
    let act : MulAction H α :=
      { smul := fun σ y ↦ ⟨(σ : G) y.1, fun h ↦ y.2 ((σ : G).injective (h.trans σ.2.symm))⟩
        one_smul := fun y ↦ by ext; rfl
        mul_smul := fun σ τ y ↦ by ext; rfl }
    let y₁ : α := ⟨x₁, hxne.symm⟩
    have hpreH : @MulAction.IsPretransitive H α act.toSMul := by
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
      let σ : G := Equiv.swap u v
      have hσ0 : σ x₀ = x₀ := Equiv.swap_apply_of_ne_of_ne hu.symm hv.symm
      exact ⟨⟨σ, hσ0⟩, Subtype.ext (Equiv.swap_apply_left u v)⟩
    have hstab : @MulAction.stabilizer H α _ act y₁ = (H ⊓ K).subgroupOf H := by
      ext ⟨σ, hσ⟩
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
        Subtype.ext_iff]
      change (σ : G) x₁ = x₁ ↔ σ ∈ H ∧ σ ∈ K
      simp only [K, MulAction.mem_stabilizer_iff]
      exact ⟨fun h ↦ ⟨hσ, h⟩, fun h ↦ h.2⟩
    have hcard_α : Nat.card α = n - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq x₀]
    rw [Subgroup.relIndex, ← hstab,
      @MulAction.index_stabilizer_of_transitive H α _ act y₁ hpreH, hcard_α]
  have hHK : (H ⊓ K).index = n * (n - 1) := by
    rw [← Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H), hHK_rel, hH, mul_comm]
  exact indexRealizable_of_group (G := G) (H := H) (K := K) hH hK hHK

private noncomputable def zmodAutOfUnit {n : ℕ} (u : (ZMod n)ˣ) :
    MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd ((u⁻¹ : (ZMod n)ˣ) * Multiplicative.toAdd x)
  left_inv x := by
    simp [← mul_assoc]
  right_inv x := by
    simp [← mul_assoc]
  map_mul' x y := by
    simp only [toAdd_mul, mul_add, ofAdd_add]

private noncomputable def zmodUnitActionHom {n p : ℕ} (hp : 0 < p) (u : (ZMod n)ˣ)
    (hu : u ^ p = 1) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod n)) where
  toFun k := zmodAutOfUnit (u ^ (Multiplicative.toAdd k).val)
  map_one' := by
    ext x
    simp [zmodAutOfUnit]
  map_mul' a b := by
    have : NeZero p := ⟨hp.ne'⟩
    have hpow : u ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) =
        u ^ (Multiplicative.toAdd a).val * u ^ (Multiplicative.toAdd b).val := by
      rw [ZMod.val_add]
      have h1 : u ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % p) =
          u ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) := by
        calc
          u ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % p) =
              (u ^ p) ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / p) *
                u ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % p) := by
            rw [hu, one_pow, one_mul]
          _ = u ^ (p * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / p) +
                ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % p) := by
            rw [← pow_mul, ← pow_add]
          _ = u ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) := by
            rw [Nat.div_add_mod]
      rw [h1, pow_add]
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (zmodAutOfUnit (u ^ (Multiplicative.toAdd (a * b)).val) x) =
      Multiplicative.toAdd (zmodAutOfUnit (u ^ (Multiplicative.toAdd a).val)
        (zmodAutOfUnit (u ^ (Multiplicative.toAdd b).val) x))
    simp only [toAdd_mul, zmodAutOfUnit, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      toAdd_ofAdd, hpow, Units.val_mul, mul_assoc]

/-- For every positive integer `n` and prime `p ∣ φ(n)`, the triple `(n, n, n * p)` is
index-realizable via a non-trivial semidirect product `ℤ/n ⋊ ℤ/p`. -/
theorem indexRealizable_mul_prime_of_dvd_totient {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hdvd : p ∣ Nat.totient n) :
    IndexRealizable n n (n * p) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdvd_card : p ∣ Fintype.card (ZMod n)ˣ := by
    rwa [ZMod.card_units_eq_totient]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hdvd_card
  let φ := zmodUnitActionHom hp.pos u (hu ▸ pow_orderOf_eq_one u)
  have hGcard : Nat.card (Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod p)) = n * p := by
    rw [Nat.card_congr (SemidirectProduct.equivProd), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card, ZMod.card]
  let H : Subgroup (Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod p)) :=
    SemidirectProduct.inr.range
  have hHcard : Nat.card H = p := by
    have hbij : Function.Bijective (SemidirectProduct.inr.rangeRestrict :
        Multiplicative (ZMod p) → H) :=
      ⟨fun a b h ↦ SemidirectProduct.inr_injective (congrArg Subtype.val h),
        SemidirectProduct.inr.rangeRestrict_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  have hHidx : H.index = n := by
    have hmul := H.index_mul_card
    rw [hHcard, hGcard] at hmul
    exact Nat.mul_right_cancel hp.pos hmul
  let g : Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod p) :=
    SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod n))
  let K : Subgroup (Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod p)) :=
    H.map (MulAut.conj g : _ →* _)
  have hKidx : K.index = n := by
    rw [Subgroup.index_map_equiv, hHidx]
  have hHK_bot : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxH, hxK⟩
    obtain ⟨k, rfl⟩ := hxH
    obtain ⟨y, ⟨k', rfl⟩, hy⟩ := hxK
    change (MulAut.conj g) (SemidirectProduct.inr k') = SemidirectProduct.inr k at hy
    dsimp only [g] at hy
    rw [MulAut.conj_apply] at hy
    have hright : k' = k := by
      have hr := congrArg SemidirectProduct.right hy
      simpa using hr
    subst hright
    have hleft := congrArg SemidirectProduct.left hy
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, MulAut.one_apply,
      mul_one, one_mul, inv_one] at hleft
    have hleft_add := congrArg Multiplicative.toAdd hleft
    have h1 : (1 : ZMod n) + (u ^ (Multiplicative.toAdd k').val : (ZMod n)ˣ) * (-1 : ZMod n) =
        0 := by
      simpa only [φ, zmodUnitActionHom, zmodAutOfUnit, MonoidHom.coe_mk, OneHom.coe_mk,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one]
        using hleft_add
    have hu1 : (u ^ (Multiplicative.toAdd k').val : ZMod n) = 1 := by
      have h2 : (1 : ZMod n) - (u ^ (Multiplicative.toAdd k').val : ZMod n) = 0 := by
        simpa [sub_eq_add_neg] using h1
      exact (sub_eq_zero.mp h2).symm
    have huk : u ^ (Multiplicative.toAdd k').val = 1 := Units.ext hu1
    have hdvd_k : p ∣ (Multiplicative.toAdd k').val := by
      have hord := orderOf_dvd_iff_pow_eq_one.mpr huk
      rwa [hu] at hord
    have hlt_k : (Multiplicative.toAdd k').val < p := ZMod.val_lt _
    have hk0 : (Multiplicative.toAdd k').val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_k hlt_k
    have hk_one : k' = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      exact (ZMod.val_eq_zero _).mp hk0
    rw [hk_one, map_one, Subgroup.mem_bot]
  have hHKidx : (H ⊓ K).index = n * p := by
    rw [hHK_bot, Subgroup.index_bot, hGcard]
  have : Finite (Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hGcard ▸ (mul_pos hn hp.pos).ne')
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite
  exact indexRealizable_of_group (H := H) (K := K) hHidx hKidx hHKidx

end Papers.arxiv_2511_22750
