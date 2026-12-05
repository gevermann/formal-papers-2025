module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaresh Mahato, Sampad Das, and Manasi
   Mandal, "A Study of S-primary Ideals in Commutative Semirings", arXiv:2512.24800 (v1),
   https://arxiv.org/abs/2512.24800v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24800.Defs

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Arithmetic
import TauCeti.RingTheory.HahnSeries.Valuation

/-!
# Counterexamples for Lemma 1, Theorem 2 (`k`-Closure), and Existence Theorem

This module proves complete, standard-axioms counterexamples in `Papers.arxiv_2512_24800`:

* `exists_forall_isSStationary_not_isSNoetherian`: disproves the uncountable `(2) → (1)` and
  `(2) → (3)` implications of Lemma 1 (`\label{1}`, `main.tex:159–170`) over a commutative ring `R`
  with a proper multiplicative submonoid `S` (`(0 : R) ∉ S`), using the trivial square-zero
  extension `A ⋉ (K / A)` of a valuation subring `A` of `HahnSeries (Lex (ι →₀ ℤ)) ℚ` with
  `ι = (Cardinal.aleph 1).ord.ToTypeᵒᵈ` and `S = nonZeroDivisors A`.
* `not_exists_finset_isSKPrimary_inf_eq_of_not_isCancelAdd`: disproves the Existence Theorem
  (`main.tex:242–244`) without additive cancellation and yokedness, using a 6-element finite
  zerosumfree commutative semiring with `S = ⊥` (`(0 : R) ∉ S`) and `I = ⊥`.
* `exists_not_subtractiveClosure_inf_eq_of_isYoked`: refutes the `k`-closure distribution step in
  the proof of Theorem 2 (`main.tex:218`), constructing an additively cancellative, zerosumfree,
  yoked commutative semiring `R` and ideals `I, J, A` with `A` subtractive and `1 * (I ⊓ J) ⊆ A`,
  yet `I.subtractiveClosure ⊓ J.subtractiveClosure ≠ (I ⊓ J).subtractiveClosure` and
  `¬ ∀ x ∈ I.subtractiveClosure ⊓ J.subtractiveClosure, (1 : R) * x ∈ A`.
-/

public section

namespace Papers.arxiv_2512_24800

/-! ### Part 1: Uncountable Lemma 1 counterexample -/

section UncountableLemma1

private abbrev AlephOneOrd : Type := (Cardinal.aleph 1).ord.ToType

private abbrev DualIdx : Type := AlephOneOrdᵒᵈ

private abbrev ValGrp : Type := Lex (DualIdx →₀ ℤ)

private abbrev HahnK : Type := HahnSeries ValGrp ℚ

private noncomputable abbrev ValA : ValuationSubring HahnK :=
  (HahnSeries.valuation ValGrp ℚ).valuationSubring

private lemma mem_valA_iff {f : HahnK} : f ∈ ValA ↔ 0 ≤ f.orderTop := by
  rw [Valuation.mem_valuationSubring_iff, ← WithZero.exp_zero, ← neg_zero,
    HahnSeries.valuation_le_exp_neg_iff]
  rfl

private lemma mem_valA_of_ne_zero {f : HahnK} (hf : f ≠ 0) : f ∈ ValA ↔ 0 ≤ f.order := by
  rw [mem_valA_iff, ← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_nonneg]

private abbrev ModM : Type :=
  HahnK ⧸ LinearMap.range (Algebra.linearMap ValA HahnK)

private noncomputable instance instModuleOpModM : Module (↥ValA)ᵐᵒᵖ ModM :=
  Module.compHom ModM ((RingHom.id ValA).fromOpposite fun x y ↦ .all x y)

private instance instIsCentralScalarModM : IsCentralScalar ValA ModM :=
  ⟨fun b n ↦ MulAction.compHom_smul_def
    ((RingHom.id ValA).fromOpposite fun x y ↦ .all x y).toMonoidHom (.op b) n⟩

private lemma mem_modM_zero_iff {y : HahnK} :
    (Submodule.Quotient.mk y : ModM) = 0 ↔ y ∈ ValA := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

private abbrev RingR : Type := TrivSqZeroExt ValA ModM

private noncomputable def multS : Submonoid RingR :=
  Submonoid.map (TrivSqZeroExt.inlHom ValA ModM) (nonZeroDivisors ValA)

private lemma zero_notMem_multS : (0 : RingR) ∉ multS := by
  rintro ⟨a, ha_nzd, ha0⟩
  have ha_eq : a = 0 := by simpa using congrArg TrivSqZeroExt.fst ha0
  exact nonZeroDivisors.ne_zero ha_nzd ha_eq

private lemma uncountable_alephOneOrd : Uncountable AlephOneOrd := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_toType, Cardinal.card_ord]
  exact Cardinal.aleph0_lt_aleph_one

private lemma countable_Iic_alephOneOrd (c : AlephOneOrd) : (Set.Iic c).Countable := by
  have hio : (Set.Iio c).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    have hcard :
        Cardinal.mk (Set.Iio c) =
          ((Ordinal.typein (α := (Cardinal.aleph 1).ord.ToType)
            (· < ·)).toRelEmbedding c).card :=
      (Ordinal.card_typein (α := (Cardinal.aleph 1).ord.ToType) (r := (· < ·)) c).symm
    rw [hcard, ← Cardinal.lt_ord]
    exact Ordinal.typein_lt_self (o := (Cardinal.aleph 1).ord) c
  have hsub : Set.Iic c = Set.Iio c ∪ {c} := by
    ext x
    simp [le_iff_lt_or_eq]
  exact hsub ▸ (hio.union (Set.countable_singleton c))

private lemma exists_gt_support_sequence (u : ℕ → ValGrp) :
    ∃ β : AlephOneOrd, ∀ n : ℕ, ∀ i ∈ (ofLex (u n)).support, OrderDual.ofDual i < β := by
  let bad : Set AlephOneOrd :=
    ⋃ n : ℕ, ⋃ i ∈ (ofLex (u n)).support, Set.Iic (OrderDual.ofDual i)
  have hbad : bad.Countable := by
    refine Set.countable_iUnion fun n ↦ ?_
    exact (ofLex (u n)).support.countable_toSet.biUnion fun i _ ↦
      countable_Iic_alephOneOrd (OrderDual.ofDual i)
  have hne : bad ≠ Set.univ := fun h ↦ by
    have huniv : (Set.univ : Set AlephOneOrd).Countable := h ▸ hbad
    rw [Set.countable_univ_iff] at huniv
    exact uncountable_alephOneOrd.not_countable huniv
  obtain ⟨β, hβ⟩ := Set.nonempty_compl.mpr hne
  refine ⟨β, fun n i hi ↦ ?_⟩
  have hnot : β ∉ Set.Iic (OrderDual.ofDual i) := fun hmem ↦
    hβ (Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion hi hmem⟩)
  exact lt_of_not_ge hnot

private noncomputable instance instNonemptyAlephOneOrd : Nonempty AlephOneOrd :=
  ⟨(exists_gt_support_sequence (fun _ ↦ 0)).choose⟩

private lemma exists_pos_gt_sequence (u : ℕ → ValGrp) :
    ∃ γ : ValGrp, 0 < γ ∧ ∀ n : ℕ, u n < γ := by
  obtain ⟨β, hβ⟩ := exists_gt_support_sequence u
  let j : DualIdx := OrderDual.toDual β
  let γ : ValGrp := toLex (Finsupp.single j (1 : ℤ))
  refine ⟨γ, ?_, fun n ↦ ?_⟩
  · refine Finsupp.Lex.lt_iff.mpr ⟨j, fun k hk ↦ ?_, ?_⟩
    · simp [γ, hk.ne]
    · simp [γ]
  · refine Finsupp.Lex.lt_iff.mpr ⟨j, fun k hk ↦ ?_, ?_⟩
    · have hk_not : k ∉ (ofLex (u n)).support := fun hmem ↦
        lt_asymm hk (hβ n k hmem)
      simp [γ, Finsupp.notMem_support_iff.mp hk_not, hk.ne]
    · have hj_not : j ∉ (ofLex (u n)).support := fun hmem ↦
        lt_irrefl _ (hβ n j hmem)
      simp [γ, Finsupp.notMem_support_iff.mp hj_not]

private lemma smul_mk_eq_zero_of_le_order {y : HahnK} (hy : y ∉ ValA) {s : ValA} (hs : s ≠ 0)
    (hle : -y.order ≤ (s : HahnK).order) :
    s • (Submodule.Quotient.mk y : ModM) = 0 := by
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ ValA.zero_mem)
  have hs0 : (s : HahnK) ≠ 0 := Subtype.coe_ne_coe.mpr hs
  have hmul : (s : HahnK) * y ∈ ValA := by
    rw [mem_valA_of_ne_zero (mul_ne_zero hs0 hy0), HahnSeries.order_mul hs0 hy0]
    have hadd := add_le_add_right hle y.order
    rw [add_neg_cancel] at hadd
    rw [add_comm]
    exact hadd
  rw [← Submodule.Quotient.mk_smul, mem_modM_zero_iff]
  exact hmul

private lemma mk_eq_smul_of_order_le {y z : HahnK} (hy : y ≠ 0) (hle : y.order ≤ z.order) :
    ∃ c : ValA, (Submodule.Quotient.mk z : ModM) = c • (Submodule.Quotient.mk y : ModM) := by
  have hdiv : z / y ∈ ValA := by
    by_cases hz : z = 0
    · simp [hz]
    · have hzy0 : z / y ≠ 0 := div_ne_zero hz hy
      rw [mem_valA_of_ne_zero hzy0]
      have hadd : (z / y).order + y.order = z.order := by
        rw [← HahnSeries.order_mul hzy0 hy, div_mul_cancel₀ z hy]
      rw [← sub_eq_iff_eq_add.mpr hadd.symm]
      exact sub_nonneg.mpr hle
  refine ⟨⟨z / y, hdiv⟩, ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  exact (div_mul_cancel₀ z hy).symm

private lemma nonZeroDivisors_valA (a : ValA) (ha : a ≠ 0) : a ∈ nonZeroDivisors ValA :=
  mem_nonZeroDivisors_iff_ne_zero.mpr ha

private lemma exists_s_mem_of_ne_zero {a : ValA} (ha : a ≠ 0) :
    TrivSqZeroExt.inlHom ValA ModM a ∈ multS :=
  ⟨a, nonZeroDivisors_valA a ha, rfl⟩

private lemma stationary_of_mem_fst_ne_zero (f : ℕ →o Ideal RingR)
    (h : ∃ n₀ : ℕ, ∃ x ∈ f n₀, x.fst ≠ 0) :
    IsSStationary multS f := by
  obtain ⟨n₀, x, hx, hxfst⟩ := h
  let a : ValA := x.fst
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 hxfst
  refine ⟨n₀, TrivSqZeroExt.inlHom ValA ModM (a ^ 2), exists_s_mem_of_ne_zero ha2,
    fun k _ y _ ↦ ?_⟩
  have hs_mem : TrivSqZeroExt.inlHom ValA ModM (a ^ 2) ∈ f n₀ := by
    have heq : TrivSqZeroExt.inlHom ValA ModM (a ^ 2) =
        x * (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (-x.snd)) := by
      ext <;> simp [a, sq]
    rw [heq]
    exact (f n₀).mul_mem_right _ hx
  exact (f n₀).mul_mem_right y hs_mem

private lemma stationary_of_all_fst_zero (f : ℕ →o Ideal RingR)
    (hfst : ∀ n : ℕ, ∀ x ∈ f n, x.fst = 0) :
    IsSStationary multS f := by
  by_cases hfull : ∃ n₀ : ℕ, ∀ m : ModM, TrivSqZeroExt.inr m ∈ f n₀
  · obtain ⟨n₀, hn₀⟩ := hfull
    refine ⟨n₀, 1, multS.one_mem, fun k _ y hy ↦ ?_⟩
    have hy_fst : y.fst = 0 := hfst k y hy
    have hy_eq : y = TrivSqZeroExt.inr y.snd := by
      ext <;> simp [hy_fst]
    rw [one_mul, hy_eq]
    exact hn₀ y.snd
  · push Not at hfull
    have hy : ∀ n : ℕ, ∃ y : HahnK, TrivSqZeroExt.inr (Submodule.Quotient.mk y : ModM) ∉ f n := by
      intro n
      obtain ⟨m, hm⟩ := hfull n
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact ⟨y, hm⟩
    choose y hy_notMem using hy
    have hy_notA : ∀ n : ℕ, y n ∉ ValA := fun n hmem ↦ by
      have h0 : (Submodule.Quotient.mk (y n) : ModM) = 0 := mem_modM_zero_iff.mpr hmem
      exact hy_notMem n (by simp [h0])
    obtain ⟨γ, hγ_pos, hγ_gt⟩ := exists_pos_gt_sequence (fun n ↦ -(y n).order)
    let s₀_K : HahnK := HahnSeries.single γ (1 : ℚ)
    have hs₀_mem : s₀_K ∈ ValA := by
      rw [mem_valA_iff, HahnSeries.orderTop_single one_ne_zero, WithTop.coe_nonneg]
      exact hγ_pos.le
    let s₀ : ValA := ⟨s₀_K, hs₀_mem⟩
    have hs₀_ne0 : s₀ ≠ 0 := fun h ↦ by
      have hcoe : s₀_K = 0 := congrArg Subtype.val h
      have h1 : (1 : ℚ) = 0 := by
        simpa [s₀_K] using congrArg (fun p : HahnK ↦ p.coeff γ) hcoe
      exact one_ne_zero h1
    have hs₀_ord : (s₀ : HahnK).order = γ := HahnSeries.order_single one_ne_zero
    refine ⟨0, TrivSqZeroExt.inlHom ValA ModM s₀, exists_s_mem_of_ne_zero hs₀_ne0,
      fun k _ x hx ↦ ?_⟩
    have hxfst : x.fst = 0 := hfst k x hx
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ x.snd
    have hx_eq : x = TrivSqZeroExt.inr (Submodule.Quotient.mk z : ModM) := by
      ext <;> simp [hxfst, hz]
    have hprod_zero : TrivSqZeroExt.inlHom ValA ModM s₀ * x = 0 := by
      rw [hx_eq]
      have hsmul : s₀ • (Submodule.Quotient.mk z : ModM) = 0 := by
        by_cases hzA : z ∈ ValA
        · have h0 : (Submodule.Quotient.mk z : ModM) = 0 := mem_modM_zero_iff.mpr hzA
          rw [h0, smul_zero]
        · have hord_lt : (y k).order < z.order := by
            by_contra! hle
            have hz0 : z ≠ 0 := fun h ↦ hzA (h ▸ ValA.zero_mem)
            obtain ⟨c, hc⟩ := mk_eq_smul_of_order_le hz0 hle
            have hmem_z : TrivSqZeroExt.inr (Submodule.Quotient.mk z : ModM) ∈ f k := hx_eq ▸ hx
            have hmem_y : TrivSqZeroExt.inr (Submodule.Quotient.mk (y k) : ModM) ∈ f k := by
              have heq : TrivSqZeroExt.inr (Submodule.Quotient.mk (y k) : ModM) =
                  TrivSqZeroExt.inlHom ValA ModM c *
                    TrivSqZeroExt.inr (Submodule.Quotient.mk z : ModM) := by
                ext <;> simp [hc]
              rw [heq]
              exact (f k).mul_mem_left _ hmem_z
            exact hy_notMem k hmem_y
          have hle_neg : -z.order ≤ (s₀ : HahnK).order := by
            rw [hs₀_ord]
            exact (neg_lt_neg hord_lt).le.trans (hγ_gt k).le
          exact smul_mk_eq_zero_of_le_order hzA hs₀_ne0 hle_neg
      ext <;> simp [hsmul]
    rw [hprod_zero]
    exact (f 0).zero_mem

private lemma orderTop_sum_gt {ι : Type*} (t : Finset ι) (g : ι → HahnK) (γ : ValGrp)
    (hterm : ∀ x ∈ t, (↑γ : WithTop ValGrp) < (g x).orderTop) :
    (↑γ : WithTop ValGrp) < (∑ x ∈ t, g x).orderTop := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    refine lt_of_lt_of_le (lt_min (hterm x (Finset.mem_insert_self x s))
      (ih (fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy)))) ?_
    exact HahnSeries.min_orderTop_le_orderTop_add

private lemma not_isSNoetherian_ringR : ¬ IsSNoetherian RingR multS := by
  classical
  intro hNoeth
  let I : Ideal RingR := Ideal.span (Set.range fun m : ModM ↦ TrivSqZeroExt.inr m)
  obtain ⟨s, hs, J, ⟨t, ht⟩, hJI, hmul⟩ := hNoeth.sFinite I
  obtain ⟨a, ha_nzd, rfl⟩ := hs
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha_nzd
  have hmemI_iff : ∀ x : RingR, x ∈ I → x.fst = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨m, rfl⟩ := h; rfl
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hz : ∀ x : RingR, ∃ z : HahnK, (Submodule.Quotient.mk z : ModM) = x.snd :=
    fun x ↦ Submodule.Quotient.mk_surjective _ x.snd
  choose z_of hz_of using hz
  let S_fin : Finset ValGrp := insert 0 (t.image fun x ↦ -(z_of x).order)
  let γ₀ : ValGrp := S_fin.max' (Finset.insert_nonempty _ _) +
    (toLex (Finsupp.single (OrderDual.toDual (Classical.arbitrary AlephOneOrd)) 1))
  have hpos_unit : (0 : ValGrp) <
      toLex (Finsupp.single (OrderDual.toDual (Classical.arbitrary AlephOneOrd)) (1 : ℤ)) := by
    refine Finsupp.Lex.lt_iff.mpr
      ⟨OrderDual.toDual (Classical.arbitrary AlephOneOrd), fun k hk ↦ ?_, ?_⟩
    · simp [hk.ne]
    · simp
  have hγ₀_pos : 0 < γ₀ :=
    lt_of_le_of_lt (S_fin.le_max' 0 (Finset.mem_insert_self _ _)) (lt_add_of_pos_right _ hpos_unit)
  have hγ₀_gt : ∀ x ∈ t, -(z_of x).order < γ₀ := fun x hx ↦
    lt_of_le_of_lt
      (S_fin.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      (lt_add_of_pos_right _ hpos_unit)
  let y : HahnK := HahnSeries.single (-((a : HahnK).order + γ₀)) (1 : ℚ)
  have hy_memI : TrivSqZeroExt.inr (Submodule.Quotient.mk y : ModM) ∈ I :=
    Ideal.subset_span ⟨_, rfl⟩
  have hprod_memJ : TrivSqZeroExt.inlHom ValA ModM a *
      TrivSqZeroExt.inr (Submodule.Quotient.mk y : ModM) ∈ J :=
    hmul _ hy_memI
  have hspan_rep : ∀ w ∈ Ideal.span (t : Set RingR),
      ∃ r : RingR → ValA, w.snd =
        (Submodule.Quotient.mk (∑ x ∈ t, ((r x) : HahnK) * z_of x) : ModM) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      refine ⟨fun u ↦ if u = x then 1 else 0, ?_⟩
      have hsum : (∑ u ∈ t, ((if u = x then (1 : ValA) else 0 : ValA) : HahnK) * z_of u) =
          z_of x := by
        have hite : ∀ u ∈ t,
            ((if u = x then (1 : ValA) else 0 : ValA) : HahnK) * z_of u =
              if u = x then z_of x else 0 := fun u _ ↦ by
          split_ifs with hux
          · subst hux; simp
          · simp
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hx) h]
      rw [hsum, hz_of x]
    | zero =>
      refine ⟨fun _ ↦ 0, ?_⟩
      simp
    | add u v _ _ hu hv =>
      obtain ⟨ru, hru⟩ := hu
      obtain ⟨rv, hrv⟩ := hv
      refine ⟨fun x ↦ ru x + rv x, ?_⟩
      have hsum : (∑ x ∈ t, ((ru x + rv x : ValA) : HahnK) * z_of x) =
          (∑ x ∈ t, ((ru x : ValA) : HahnK) * z_of x) +
            (∑ x ∈ t, ((rv x : ValA) : HahnK) * z_of x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        push_cast
        ring
      rw [TrivSqZeroExt.snd_add, hru, hrv, hsum, Submodule.Quotient.mk_add]
    | smul c u hu hcu =>
      obtain ⟨ru, hru⟩ := hcu
      have hufst : u.fst = 0 := hmemI_iff u (hJI (ht ▸ hu))
      refine ⟨fun x ↦ c.fst * ru x, ?_⟩
      have hsum : (∑ x ∈ t, ((c.fst * ru x : ValA) : HahnK) * z_of x) =
          (c.fst : HahnK) * (∑ x ∈ t, ((ru x : ValA) : HahnK) * z_of x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        push_cast
        ring
      rw [smul_eq_mul, TrivSqZeroExt.snd_mul, hufst, MulOpposite.op_zero, zero_smul, add_zero, hru,
        hsum, ← Submodule.Quotient.mk_smul]
      rfl
  obtain ⟨r, hsnd_lhs⟩ := hspan_rep _ (ht ▸ hprod_memJ)
  have hsnd_rhs : (TrivSqZeroExt.inlHom ValA ModM a *
      TrivSqZeroExt.inr (Submodule.Quotient.mk y : ModM)).snd =
      (Submodule.Quotient.mk ((a : HahnK) * y) : ModM) := by
    simp
    rfl
  have hsnd : (Submodule.Quotient.mk ((a : HahnK) * y) : ModM) =
      (Submodule.Quotient.mk (∑ x ∈ t, ((r x : ValA) : HahnK) * z_of x) : ModM) :=
    hsnd_rhs.symm.trans hsnd_lhs
  have hdiff : (a : HahnK) * y - ∑ x ∈ t, ((r x : ValA) : HahnK) * z_of x ∈ ValA := by
    rw [← mem_modM_zero_iff, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hsnd
  have haK0 : (a : HahnK) ≠ 0 := Subtype.coe_ne_coe.mpr ha0
  have hay_ord : ((a : HahnK) * y).orderTop = ↑(-γ₀) := by
    have hy0 : y ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero haK0 hy0),
      HahnSeries.order_mul haK0 hy0, HahnSeries.order_single one_ne_zero]
    congr 1
    rw [neg_add, add_neg_cancel_left]
  have hsum_ord : (↑(-γ₀) : WithTop ValGrp) <
      (∑ x ∈ t, ((r x : ValA) : HahnK) * z_of x).orderTop := by
    refine orderTop_sum_gt t (fun x ↦ ((r x : ValA) : HahnK) * z_of x) (-γ₀) fun x hx ↦ ?_
    by_cases hr0 : r x = 0
    · simp only [hr0, ZeroMemClass.coe_zero, zero_mul, HahnSeries.orderTop_zero,
        WithTop.coe_lt_top]
    · by_cases hz0 : z_of x = 0
      · simp only [hz0, mul_zero, HahnSeries.orderTop_zero, WithTop.coe_lt_top]
      · have hrK0 : ((r x : ValA) : HahnK) ≠ 0 := Subtype.coe_ne_coe.mpr hr0
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hrK0 hz0),
          HahnSeries.order_mul hrK0 hz0, WithTop.coe_lt_coe]
        have hr_nonneg : 0 ≤ ((r x : ValA) : HahnK).order :=
          (mem_valA_of_ne_zero hrK0).mp (r x).2
        have hgt : -γ₀ < (z_of x).order := neg_lt.mp (hγ₀_gt x hx)
        simpa only [zero_add] using add_lt_add_of_le_of_lt hr_nonneg hgt
  have hdiff_ord :
      ((a : HahnK) * y - ∑ x ∈ t, ((r x : ValA) : HahnK) * z_of x).orderTop = ↑(-γ₀) := by
    rw [sub_eq_add_neg, ← hay_ord]
    refine HahnSeries.orderTop_add_eq_left ?_
    rw [hay_ord, HahnSeries.orderTop_neg]
    exact hsum_ord
  have hnonneg : (0 : WithTop ValGrp) ≤ ↑(-γ₀) := hdiff_ord ▸ mem_valA_iff.mp hdiff
  rw [WithTop.coe_nonneg] at hnonneg
  exact not_lt_of_ge (neg_nonneg.mp hnonneg) hγ₀_pos

private lemma not_inl_mul_gen_mem_span_gen (a : ValA) (ha0 : a ≠ 0) (β β' : AlephOneOrd)
    (hβ_lt : β < β')
    (hβ'_gt : ∀ i ∈ (ofLex (a : HahnK).order).support, OrderDual.ofDual i < β') :
    TrivSqZeroExt.inlHom ValA ModM a *
        TrivSqZeroExt.inr (Submodule.Quotient.mk
          (HahnSeries.single (toLex (Finsupp.single (OrderDual.toDual β') (-1 : ℤ)))
            (1 : ℚ)) : ModM) ∉
      Ideal.span ({TrivSqZeroExt.inr (Submodule.Quotient.mk
        (HahnSeries.single (toLex (Finsupp.single (OrderDual.toDual β) (-1 : ℤ)))
          (1 : ℚ)) : ModM)} : Set RingR) := by
  intro hmem_sgen
  rw [Ideal.mem_span_singleton] at hmem_sgen
  obtain ⟨r, hr⟩ := hmem_sgen
  let j : DualIdx := OrderDual.toDual β
  let j' : DualIdx := OrderDual.toDual β'
  have hj'j : j' < j := OrderDual.toDual_lt_toDual.mpr hβ_lt
  let g : ValGrp := toLex (Finsupp.single j (-1 : ℤ))
  let g' : ValGrp := toLex (Finsupp.single j' (-1 : ℤ))
  have hsnd := congrArg TrivSqZeroExt.snd hr
  have h1 : (TrivSqZeroExt.inlHom ValA ModM a *
      TrivSqZeroExt.inr (Submodule.Quotient.mk (HahnSeries.single g' (1 : ℚ)) : ModM)).snd =
      (Submodule.Quotient.mk ((a : HahnK) * HahnSeries.single g' (1 : ℚ)) : ModM) := by
    simp
    rfl
  have h2 : (TrivSqZeroExt.inr (Submodule.Quotient.mk (HahnSeries.single g (1 : ℚ)) : ModM) *
      r).snd =
      (Submodule.Quotient.mk ((r.fst : HahnK) * HahnSeries.single g (1 : ℚ)) : ModM) := by
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, zero_add, op_smul_eq_smul]
    rfl
  change (TrivSqZeroExt.inlHom ValA ModM a *
      TrivSqZeroExt.inr (Submodule.Quotient.mk (HahnSeries.single g' (1 : ℚ)) : ModM)).snd =
      (TrivSqZeroExt.inr (Submodule.Quotient.mk (HahnSeries.single g (1 : ℚ)) : ModM) *
        r).snd at hsnd
  rw [h1, h2] at hsnd
  have hdiff : (a : HahnK) * HahnSeries.single g' (1 : ℚ) -
      (r.fst : HahnK) * HahnSeries.single g (1 : ℚ) ∈ ValA := by
    rw [← mem_modM_zero_iff, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hsnd
  have hord_lt_neg : ((a : HahnK).order + g') < g := by
    refine Finsupp.Lex.lt_iff.mpr ⟨j', fun k hk ↦ ?_, ?_⟩
    · have hk_not : k ∉ (ofLex (a : HahnK).order).support := fun hmem ↦
        lt_asymm hk (hβ'_gt k hmem)
      simp [g', g, Finsupp.notMem_support_iff.mp hk_not, hk.ne, (hk.trans hj'j).ne]
    · have hj'_not : j' ∉ (ofLex (a : HahnK).order).support := fun hmem ↦
        lt_irrefl _ (hβ'_gt j' hmem)
      simp [g', g, Finsupp.notMem_support_iff.mp hj'_not, hj'j.ne]
  have hord_neg : ((a : HahnK).order + g') < 0 := by
    refine lt_trans hord_lt_neg (Finsupp.Lex.lt_iff.mpr ⟨j, fun k hk ↦ ?_, ?_⟩)
    · simp [g, hk.ne]
    · simp [g]
  have haK0 : (a : HahnK) ≠ 0 := Subtype.coe_ne_coe.mpr ha0
  have hg'0 : HahnSeries.single g' (1 : ℚ) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hord1 : ((a : HahnK) * HahnSeries.single g' (1 : ℚ)).orderTop =
      ↑((a : HahnK).order + g') := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero haK0 hg'0),
      HahnSeries.order_mul haK0 hg'0, HahnSeries.order_single one_ne_zero]
  have hord_diff : ((a : HahnK) * HahnSeries.single g' (1 : ℚ) -
      (r.fst : HahnK) * HahnSeries.single g (1 : ℚ)).orderTop = ↑((a : HahnK).order + g') := by
    rw [sub_eq_add_neg, ← hord1]
    refine HahnSeries.orderTop_add_eq_left ?_
    rw [hord1, HahnSeries.orderTop_neg]
    by_cases hr0 : r.fst = 0
    · simp only [hr0, ZeroMemClass.coe_zero, zero_mul, HahnSeries.orderTop_zero,
        WithTop.coe_lt_top]
    · have hrK0 : (r.fst : HahnK) ≠ 0 := Subtype.coe_ne_coe.mpr hr0
      have hg0 : HahnSeries.single g (1 : ℚ) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hrK0 hg0),
        HahnSeries.order_mul hrK0 hg0, HahnSeries.order_single one_ne_zero, WithTop.coe_lt_coe]
      have hr_nonneg : 0 ≤ (r.fst : HahnK).order := (mem_valA_of_ne_zero hrK0).mp r.fst.2
      exact lt_of_lt_of_le hord_lt_neg (le_add_of_nonneg_left hr_nonneg)
  have hnonneg : (0 : WithTop ValGrp) ≤ ↑((a : HahnK).order + g') :=
    hord_diff ▸ mem_valA_iff.mp hdiff
  rw [WithTop.coe_nonneg] at hnonneg
  exact not_lt_of_ge hnonneg hord_neg

private lemma not_exists_sMaximalIn_family :
    ∃ F : Set (Ideal RingR), F.Nonempty ∧ ¬ ∃ M ∈ F, IsSMaximalIn M multS F := by
  let gen : AlephOneOrd → RingR := fun β ↦
    TrivSqZeroExt.inr (Submodule.Quotient.mk
      (HahnSeries.single (toLex (Finsupp.single (OrderDual.toDual β) (-1 : ℤ))) (1 : ℚ)) : ModM)
  let I : AlephOneOrd → Ideal RingR := fun β ↦ Ideal.span {gen β}
  let F : Set (Ideal RingR) := Set.range I
  refine ⟨F, ⟨I (Classical.arbitrary AlephOneOrd), ⟨_, rfl⟩⟩, ?_⟩
  rintro ⟨M, ⟨β, rfl⟩, _, s, hs, hmax⟩
  obtain ⟨a, ha_nzd, rfl⟩ := hs
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha_nzd
  let supp : Finset DualIdx := (ofLex (a : HahnK).order).support
  let bad : Set AlephOneOrd := (⋃ i ∈ supp, Set.Iic (OrderDual.ofDual i)) ∪ Set.Iic β
  have hbad : bad.Countable :=
    (supp.countable_toSet.biUnion fun i _ ↦ countable_Iic_alephOneOrd (OrderDual.ofDual i)).union
      (countable_Iic_alephOneOrd β)
  have hne : bad ≠ Set.univ := fun h ↦ by
    have huniv : (Set.univ : Set AlephOneOrd).Countable := h ▸ hbad
    rw [Set.countable_univ_iff] at huniv
    exact uncountable_alephOneOrd.not_countable huniv
  obtain ⟨β', hβ'⟩ := Set.nonempty_compl.mpr hne
  have hβ_lt : β < β' := lt_of_not_ge fun hle ↦ hβ' (Or.inr hle)
  have hβ'_gt : ∀ i ∈ supp, OrderDual.ofDual i < β' := fun i hi ↦
    lt_of_not_ge fun hle ↦ hβ' (Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi, hle⟩))
  let j : DualIdx := OrderDual.toDual β
  let j' : DualIdx := OrderDual.toDual β'
  have hj'j : j' < j := OrderDual.toDual_lt_toDual.mpr hβ_lt
  let g : ValGrp := toLex (Finsupp.single j (-1 : ℤ))
  let g' : ValGrp := toLex (Finsupp.single j' (-1 : ℤ))
  have hg'g : g' ≤ g := by
    refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨j', fun k hk ↦ ?_, ?_⟩)
    · simp [g', g, hk.ne, (hk.trans hj'j).ne]
    · simp [g', g, hj'j.ne]
  have hle_I : I β ≤ I β' := by
    rw [Ideal.span_singleton_le_iff_mem]
    let q : HahnK := HahnSeries.single (g - g') (1 : ℚ)
    have hq_mem : q ∈ ValA := by
      rw [mem_valA_iff, HahnSeries.orderTop_single one_ne_zero, WithTop.coe_nonneg]
      exact sub_nonneg.mpr hg'g
    have hgen : gen β = TrivSqZeroExt.inlHom ValA ModM ⟨q, hq_mem⟩ * gen β' := by
      have hmul : q * HahnSeries.single g' (1 : ℚ) = HahnSeries.single g (1 : ℚ) := by
        simp [q, HahnSeries.single_mul_single, sub_add_cancel]
      ext
      · simp [gen]
      · simp only [gen, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
          MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_inr]
        change (Submodule.Quotient.mk (HahnSeries.single g (1 : ℚ)) : ModM) =
          (⟨q, hq_mem⟩ : ValA) •
            (Submodule.Quotient.mk (HahnSeries.single g' (1 : ℚ)) : ModM)
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        exact hmul.symm
    rw [hgen]
    exact (I β').mul_mem_left _ (Ideal.mem_span_singleton_self (gen β'))
  have hmem_sgen : TrivSqZeroExt.inlHom ValA ModM a * gen β' ∈ I β :=
    hmax (I β') ⟨β', rfl⟩ hle_I (gen β') (Ideal.mem_span_singleton_self (gen β'))
  exact not_inl_mul_gen_mem_span_gen a ha0 β β' hβ_lt hβ'_gt hmem_sgen

end UncountableLemma1

/-- Disproves the uncountable `(2) → (1)` and `(2) → (3)` implications of Lemma 1 (`\label{1}`,
`main.tex:159–170`) over a commutative ring: there exist a commutative ring `R` and a proper
multiplicative submonoid `S` of `R` (`(0 : R) ∉ S`) such that every ascending chain in `Ideal R`
is `S`-stationary, yet `R` is not `S`-Noetherian and there exists a nonempty family of ideals
of `R` without an `S`-maximal element. -/
theorem exists_forall_isSStationary_not_isSNoetherian :
    ∃ (R : Type) (_ : CommRing R) (S : Submonoid R),
      (0 : R) ∉ S ∧
      (∀ f : ℕ →o Ideal R, IsSStationary S f) ∧
      ¬ IsSNoetherian R S ∧
      ∃ F : Set (Ideal R), F.Nonempty ∧ ¬ ∃ M ∈ F, IsSMaximalIn M S F := by
  refine ⟨RingR, inferInstance, multS, zero_notMem_multS, fun f ↦ ?_, not_isSNoetherian_ringR,
    not_exists_sMaximalIn_family⟩
  by_cases h : ∃ n₀ : ℕ, ∃ x ∈ f n₀, x.fst ≠ 0
  · exact stationary_of_mem_fst_ne_zero f h
  · push Not at h
    exact stationary_of_all_fst_zero f h

/-! ### Part 2: Finite non-cancellative counterexample to Existence Theorem -/

section NonCancellativeExistence

private inductive SixElemSemiring : Type
  | zero
  | infim
  | idemA
  | idemB
  | joinAB
  | one
  deriving DecidableEq

private def sixAdd : SixElemSemiring → SixElemSemiring → SixElemSemiring
  | .zero, y => y
  | x, .zero => x
  | .infim, y => y
  | x, .infim => x
  | .idemA, .idemA => .idemA
  | .idemA, .idemB => .joinAB
  | .idemA, .joinAB => .joinAB
  | .idemA, .one => .one
  | .idemB, .idemA => .joinAB
  | .idemB, .idemB => .idemB
  | .idemB, .joinAB => .joinAB
  | .idemB, .one => .one
  | .joinAB, .one => .one
  | .joinAB, _ => .joinAB
  | .one, _ => .one

private def sixMul : SixElemSemiring → SixElemSemiring → SixElemSemiring
  | .one, y => y
  | x, .one => x
  | .idemA, .idemA => .idemA
  | .idemA, .joinAB => .idemA
  | .joinAB, .idemA => .idemA
  | .idemB, .idemB => .idemB
  | .idemB, .joinAB => .idemB
  | .joinAB, .idemB => .idemB
  | .joinAB, .joinAB => .joinAB
  | _, _ => .zero

private instance instZeroSixElemSemiring : Zero SixElemSemiring := ⟨.zero⟩
private instance instOneSixElemSemiring : One SixElemSemiring := ⟨.one⟩
private instance instAddSixElemSemiring : Add SixElemSemiring := ⟨sixAdd⟩
private instance instMulSixElemSemiring : Mul SixElemSemiring := ⟨sixMul⟩

private instance instCommSemiringSixElemSemiring : CommSemiring SixElemSemiring where
  add := (· + ·)
  add_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  zero := 0
  zero_add := by rintro ⟨⟩ <;> rfl
  add_zero := by rintro ⟨⟩ <;> rfl
  nsmul := nsmulRec
  add_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl
  left_distrib := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  right_distrib := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  zero_mul := by rintro ⟨⟩ <;> rfl
  mul_zero := by rintro ⟨⟩ <;> rfl
  mul := (· * ·)
  mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  one := 1
  one_mul := by rintro ⟨⟩ <;> rfl
  mul_one := by rintro ⟨⟩ <;> rfl
  mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl

private instance instNontrivialSixElemSemiring : Nontrivial SixElemSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

private instance instIsZeroSumFreeSixElemSemiring : IsZeroSumFree SixElemSemiring where
  eq_zero_of_add_eq_zero_left := by rintro ⟨⟩ ⟨⟩ h <;> first | rfl | cases h
  eq_zero_of_add_eq_zero_right := by rintro ⟨⟩ ⟨⟩ h <;> first | rfl | cases h

private instance instIsSNoetherianSixElemSemiring (S : Submonoid SixElemSemiring) :
    IsSNoetherian SixElemSemiring S where
  sFinite I := by
    classical
    let elems : Finset SixElemSemiring := {.zero, .infim, .idemA, .idemB, .joinAB, .one}
    refine isSFinite_of_fg ⟨elems.filter (· ∈ I), le_antisymm ?_ fun x hx ↦ ?_⟩ S
    · exact Ideal.span_le.mpr fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨by cases x <;> simp [elems], hx⟩))

private lemma sixElem_idemB_pow_succ (k : ℕ) :
    SixElemSemiring.idemB ^ (k + 1) = SixElemSemiring.idemB := by
  induction k with
  | zero => exact pow_one _
  | succ k ih => rw [pow_succ, ih]; rfl

private lemma sixElem_idemB_pow_ne_zero (n : ℕ) :
    SixElemSemiring.idemB ^ n ≠ 0 := by
  rcases n with _ | k
  · decide
  · rw [sixElem_idemB_pow_succ]
    decide

private lemma infim_add_eq_of_ne_zero :
    ∀ x : SixElemSemiring, x ≠ 0 → SixElemSemiring.infim + x = x := by
  rintro ⟨⟩ hx
  · exact absurd rfl hx
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private lemma infim_mem_of_isSubtractive_ne_bot (Q : Ideal SixElemSemiring)
    (hQsub : Q.IsSubtractive) (hQbot : Q ≠ ⊥) :
    SixElemSemiring.infim ∈ Q := by
  have hne : ∃ x : SixElemSemiring, x ∈ Q ∧ x ≠ 0 := by
    by_contra! hzero
    apply hQbot
    rw [eq_bot_iff]
    intro x hx
    exact Ideal.mem_bot.mpr (hzero x hx)
  obtain ⟨x, hxQ, hx0⟩ := hne
  exact hQsub.mem_of_add_mem (by rw [infim_add_eq_of_ne_zero x hx0]; exact hxQ) hxQ

private lemma not_isSKPrimary_bot_sixElem :
    ¬ IsSKPrimary (⊥ : Ideal SixElemSemiring) (⊥ : Submonoid SixElemSemiring) := by
  rintro ⟨_, _, s, hs, hmul⟩
  rw [Submonoid.mem_bot] at hs
  subst hs
  have hprod : SixElemSemiring.idemA * SixElemSemiring.idemB ∈ (⊥ : Ideal SixElemSemiring) :=
    Ideal.mem_bot.mpr rfl
  rcases hmul hprod with ha | hb
  · rw [one_mul, Ideal.mem_bot] at ha
    exact absurd ha (by decide)
  · rw [one_mul, Ideal.mem_radical_iff] at hb
    obtain ⟨n, hn⟩ := hb
    rw [Ideal.mem_bot] at hn
    exact sixElem_idemB_pow_ne_zero n hn

end NonCancellativeExistence

/-- Proves that the Existence Theorem (`main.tex:242–244`) fails without the standing hypotheses
(`IsCancelAdd`, `IsYoked`) even for a finite zerosumfree commutative semiring with `S = ⊥`
(`(0 : R) ∉ S`) and `I = ⊥`. -/
theorem not_exists_finset_isSKPrimary_inf_eq_of_not_isCancelAdd :
    ∃ (R : Type) (_ : CommSemiring R) (_ : IsZeroSumFree R)
      (_ : IsSNoetherian R (⊥ : Submonoid R)) (I : Ideal R),
      (0 : R) ∉ (⊥ : Submonoid R) ∧ I ≠ ⊤ ∧ I.IsSubtractive ∧
      Disjoint (I : Set R) (⊥ : Submonoid R) ∧
      ¬ ∃ t : Finset (Ideal R), t.inf id = I ∧
        ∀ Q ∈ t, IsSKPrimary Q (⊥ : Submonoid R) := by
  refine ⟨SixElemSemiring, inferInstance, inferInstance, inferInstance, ⊥,
    ?_, bot_ne_top, inferInstance, ?_, ?_⟩
  · intro h0
    rw [Submonoid.mem_bot] at h0
    exact absurd h0 (by decide)
  · refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, Ideal.mem_bot] at hx
    rw [SetLike.mem_coe, Submonoid.mem_bot] at hxS
    exact absurd (hx.symm.trans hxS) (by decide)
  · rintro ⟨t, ht_inf, ht_prim⟩
    by_cases hbot_mem : (⊥ : Ideal SixElemSemiring) ∈ t
    · exact not_isSKPrimary_bot_sixElem (ht_prim ⊥ hbot_mem)
    · have hinfim_mem : SixElemSemiring.infim ∈ t.inf id := by
        refine Finset.inf_mem
          ({Q : Ideal SixElemSemiring | SixElemSemiring.infim ∈ Q} : Set (Ideal SixElemSemiring))
          (Submodule.mem_top : SixElemSemiring.infim ∈ (⊤ : Ideal SixElemSemiring))
          (fun _ hx _ hy ↦ ⟨hx, hy⟩) t id fun Q hQt ↦ ?_
        exact infim_mem_of_isSubtractive_ne_bot Q (ht_prim Q hQt).isSubtractive
          fun hbot ↦ hbot_mem (hbot ▸ hQt)
      rw [ht_inf, Ideal.mem_bot] at hinfim_mem
      exact absurd hinfim_mem (by decide)

/-! ### Part 3: Counterexample to `k`-closure distribution over intersections (`main.tex:218`) -/

section CounterexampleLine218

@[ext]
private structure LexDualIntSemiring : Type where
  b : ℤ
  a : ℤ
  nonneg : 0 < b ∨ (b = 0 ∧ 0 ≤ a)

private instance instZeroLexDualIntSemiring : Zero LexDualIntSemiring :=
  ⟨⟨0, 0, Or.inr ⟨rfl, le_rfl⟩⟩⟩

private instance instOneLexDualIntSemiring : One LexDualIntSemiring :=
  ⟨⟨1, 0, Or.inl zero_lt_one⟩⟩

private instance instAddLexDualIntSemiring : Add LexDualIntSemiring where
  add x y := ⟨x.b + y.b, x.a + y.a, by
    rcases x.nonneg with hx | ⟨hx1, hx2⟩ <;> rcases y.nonneg with hy | ⟨hy1, hy2⟩ <;> omega⟩

private def lexDualMul (x y : LexDualIntSemiring) : LexDualIntSemiring where
  b := x.b * y.b
  a := x.b * y.a + x.a * y.b
  nonneg := by
    rcases x.nonneg with hxb | ⟨hxb, hxa⟩ <;> rcases y.nonneg with hyb | ⟨hyb, hya⟩
    · exact Or.inl (mul_pos hxb hyb)
    · exact Or.inr ⟨by simp [hyb], by simpa [hyb] using mul_nonneg hxb.le hya⟩
    · exact Or.inr ⟨by simp [hxb], by simpa [hxb] using mul_nonneg hxa hyb.le⟩
    · exact Or.inr ⟨by simp [hxb], by simp [hxb, hyb]⟩

private instance instMulLexDualIntSemiring : Mul LexDualIntSemiring := ⟨lexDualMul⟩

@[simp] private lemma lexDual_zero_b : (0 : LexDualIntSemiring).b = 0 := rfl
@[simp] private lemma lexDual_zero_a : (0 : LexDualIntSemiring).a = 0 := rfl
@[simp] private lemma lexDual_one_b : (1 : LexDualIntSemiring).b = 1 := rfl
@[simp] private lemma lexDual_one_a : (1 : LexDualIntSemiring).a = 0 := rfl
@[simp] private lemma lexDual_add_b (x y : LexDualIntSemiring) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma lexDual_add_a (x y : LexDualIntSemiring) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma lexDual_mul_b (x y : LexDualIntSemiring) : (x * y).b = x.b * y.b := rfl
@[simp] private lemma lexDual_mul_a (x y : LexDualIntSemiring) :
    (x * y).a = x.b * y.a + x.a * y.b := rfl

private instance instCommSemiringLexDualIntSemiring : CommSemiring LexDualIntSemiring where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero := 0
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp [add_comm]
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul := (· * ·)
  mul_assoc x y z := by ext <;> simp <;> ring
  one := 1
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

private instance instIsCancelAddLexDualIntSemiring : IsCancelAdd LexDualIntSemiring where
  add_left_cancel x y z h := by
    ext
    · exact add_left_cancel (congrArg LexDualIntSemiring.b h)
    · exact add_left_cancel (congrArg LexDualIntSemiring.a h)
  add_right_cancel x y z h := by
    ext
    · exact add_right_cancel (congrArg LexDualIntSemiring.b h)
    · exact add_right_cancel (congrArg LexDualIntSemiring.a h)

private instance instIsZeroSumFreeLexDualIntSemiring : IsZeroSumFree LexDualIntSemiring where
  eq_zero_of_add_eq_zero_left {x y} h := by
    have hb : x.b + y.b = 0 := congrArg LexDualIntSemiring.b h
    have ha : x.a + y.a = 0 := congrArg LexDualIntSemiring.a h
    rcases x.nonneg with hxb | ⟨hxb, hxa⟩ <;> rcases y.nonneg with hyb | ⟨hyb, hya⟩
    · omega
    · omega
    · omega
    · ext <;> simp <;> omega
  eq_zero_of_add_eq_zero_right {x y} h := by
    have hb : x.b + y.b = 0 := congrArg LexDualIntSemiring.b h
    have ha : x.a + y.a = 0 := congrArg LexDualIntSemiring.a h
    rcases x.nonneg with hxb | ⟨hxb, hxa⟩ <;> rcases y.nonneg with hyb | ⟨hyb, hya⟩
    · omega
    · omega
    · omega
    · ext <;> simp <;> omega

private instance instIsYokedLexDualIntSemiring : IsYoked LexDualIntSemiring where
  add_yoked x y := by
    rcases lt_trichotomy x.b y.b with hlt | heq | hgt
    · exact Or.inl ⟨⟨y.b - x.b, y.a - x.a, Or.inl (by omega)⟩, by ext <;> simp⟩
    · rcases le_total x.a y.a with hale | hagt
      · exact Or.inl ⟨⟨0, y.a - x.a, Or.inr ⟨rfl, by omega⟩⟩, by ext <;> simp [heq]⟩
      · exact Or.inr ⟨⟨0, x.a - y.a, Or.inr ⟨rfl, by omega⟩⟩, by ext <;> simp [heq]⟩
    · exact Or.inr ⟨⟨x.b - y.b, x.a - y.a, Or.inl (by omega)⟩, by ext <;> simp⟩

end CounterexampleLine218

/-- Refutes the `k`-closure distribution step in the proof of Theorem 2 (`main.tex:218`): in an
additively cancellative, zerosumfree, yoked commutative semiring `R`, `k`-closure need not
distribute over finite intersections (`I.subtractiveClosure ⊓ J.subtractiveClosure ≠
(I ⊓ J).subtractiveClosure`), and `1 * (I ⊓ J) ⊆ A` need not imply
`1 * (I.subtractiveClosure ⊓ J.subtractiveClosure) ⊆ A` for a subtractive ideal `A`. -/
theorem exists_not_subtractiveClosure_inf_eq_of_isYoked :
    ∃ (R : Type) (_ : CommSemiring R) (_ : IsCancelAdd R)
      (_ : IsZerosumfree R) (_ : IsYoked R) (I J A : Ideal R),
      A.IsSubtractive ∧
      (∀ x ∈ I ⊓ J, (1 : R) * x ∈ A) ∧
      I.subtractiveClosure ⊓ J.subtractiveClosure ≠ (I ⊓ J).subtractiveClosure ∧
      ¬ ∀ x ∈ I.subtractiveClosure ⊓ J.subtractiveClosure, (1 : R) * x ∈ A := by
  let u₂ : LexDualIntSemiring := ⟨0, 2, Or.inr ⟨rfl, by omega⟩⟩
  let u₃ : LexDualIntSemiring := ⟨0, 3, Or.inr ⟨rfl, by omega⟩⟩
  let v₀ : LexDualIntSemiring := ⟨3, 0, Or.inl (by omega)⟩
  let v₁ : LexDualIntSemiring := ⟨3, 1, Or.inl (by omega)⟩
  let w : LexDualIntSemiring := ⟨0, 1, Or.inr ⟨rfl, by omega⟩⟩
  let I : Ideal LexDualIntSemiring := Ideal.span {u₂, u₃}
  let J : Ideal LexDualIntSemiring := Ideal.span {v₀, v₁}
  let A : Ideal LexDualIntSemiring := (I ⊓ J).subtractiveClosure
  have hwI : w ∈ I.subtractiveClosure := by
    have hu₂ : u₂ ∈ I := Ideal.subset_span (by simp)
    have hu₃ : u₃ ∈ I := Ideal.subset_span (by simp)
    have hwu₂ : w + u₂ = u₃ := by ext <;> simp [w, u₂, u₃]
    exact Ideal.mem_subtractiveClosure_iff.mpr ⟨u₂, hu₂, hwu₂ ▸ hu₃⟩
  have hwJ : w ∈ J.subtractiveClosure := by
    have hv₀ : v₀ ∈ J := Ideal.subset_span (by simp)
    have hv₁ : v₁ ∈ J := Ideal.subset_span (by simp)
    have hwv₀ : w + v₀ = v₁ := by ext <;> simp [w, v₀, v₁]
    exact Ideal.mem_subtractiveClosure_iff.mpr ⟨v₀, hv₀, hwv₀ ▸ hv₁⟩
  have hwIJ_clo : w ∈ I.subtractiveClosure ⊓ J.subtractiveClosure := ⟨hwI, hwJ⟩
  have hmemI : ∀ z ∈ I, z.b = 0 := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> rfl
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx =>
      change (r * x).b = 0
      simp [hx]
  have hmemJ : ∀ z ∈ J, (3 : ℤ) ∣ z.b ∧ (z.b = 0 → (3 : ℤ) ∣ z.a) := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨dvd_refl 3, fun h ↦ absurd h (by decide)⟩
      · exact ⟨dvd_refl 3, fun h ↦ absurd h (by decide)⟩
    | zero => exact ⟨dvd_zero 3, fun _ ↦ dvd_zero 3⟩
    | add x y _ _ hx hy =>
      refine ⟨dvd_add hx.1 hy.1, fun hxy ↦ ?_⟩
      have hxb0 : 0 ≤ x.b := by rcases x.nonneg with h | ⟨h, _⟩ <;> omega
      have hyb0 : 0 ≤ y.b := by rcases y.nonneg with h | ⟨h, _⟩ <;> omega
      have hxyb : x.b + y.b = 0 := hxy
      have hx0 : x.b = 0 := by omega
      have hy0 : y.b = 0 := by omega
      exact dvd_add (hx.2 hx0) (hy.2 hy0)
    | smul r x _ hx =>
      change (3 : ℤ) ∣ (r * x).b ∧ ((r * x).b = 0 → (3 : ℤ) ∣ (r * x).a)
      refine ⟨dvd_mul_of_dvd_right hx.1 r.b, fun hrx ↦ ?_⟩
      rw [lexDual_mul_b, mul_eq_zero] at hrx
      rw [lexDual_mul_a]
      rcases hrx with hr0 | hx0
      · rw [hr0, zero_mul, zero_add]
        exact dvd_mul_of_dvd_right hx.1 r.a
      · rw [hx0, mul_zero, add_zero]
        exact dvd_mul_of_dvd_right (hx.2 hx0) r.b
  have hmemIJ : ∀ z ∈ I ⊓ J, (3 : ℤ) ∣ z.a := fun z ⟨hzI, hzJ⟩ ↦
    (hmemJ z hzJ).2 (hmemI z hzI)
  have hwA : w ∉ A := by
    intro hw
    obtain ⟨y, hy, hwy⟩ := Ideal.mem_subtractiveClosure_iff.mp hw
    have hy3 : (3 : ℤ) ∣ y.a := hmemIJ y hy
    have hwy3 : (3 : ℤ) ∣ (w + y).a := hmemIJ (w + y) hwy
    have hsub : (3 : ℤ) ∣ (w + y).a - y.a := dvd_sub hwy3 hy3
    have h1 : (w + y).a - y.a = 1 := by simp [w]
    rw [h1] at hsub
    exact absurd hsub (by decide)
  refine ⟨LexDualIntSemiring, inferInstance, inferInstance, inferInstance, inferInstance,
    I, J, A, inferInstance, fun x hx ↦ ?_, fun heq ↦ ?_, fun hforall ↦ ?_⟩
  · rw [one_mul]
    exact Ideal.le_subtractiveClosure hx
  · have hwA' : w ∈ (I ⊓ J).subtractiveClosure := heq ▸ hwIJ_clo
    exact hwA hwA'
  · have h1w := hforall w hwIJ_clo
    rw [one_mul] at h1w
    exact hwA h1w

end Papers.arxiv_2512_24800
