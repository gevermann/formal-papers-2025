module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.RestrictedLowerCentral
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Papers.arxiv_2508_14169.RelAugmentation

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.GroupTheory.PGroup

/-!
# Jennings–Lazard Dimension Subgroup Theory and Frattini Quotient Basis

This module proves the Jennings–Lazard dimension-subgroup formula for finite $p$-groups over fields
of characteristic $p$, identifies the second dimension subgroup $D_{2,F}(G)$ with the Frattini
subgroup $\Phi(G)$, constructs the canonical $F$-linear isomorphism
$\Delta(FG)/\Delta(FG)^2 \simeq_{\mathrm{lin}} F \otimes_{\mathbb{Z}/p\mathbb{Z}} G/\Phi(G)$, and
deduces that minimal generating families of $G$ map to $F$-bases of $\Delta(FG)/\Delta(FG)^2$, all
proved under standard Lean axioms.

## Main declarations

* `dimSubgroup_eq_restrictedLowerPCentralSeries`, `dimSubgroup_eq_iSup_lowerCentralSeries_agemo`:
  Jennings–Lazard dimension subgroup theorem identifying $D_{n,F}(G)$ with Zassenhaus's restricted
  lower $p$-central series $\Gamma_n(G)$ and the Lazard supremum
  $\bigsqcup_{i \ge 1,\; i p^j \ge n} \mho_j(p, \gamma_i(G))$.
* `dimSubgroup_two_eq_frattini`: $D_{2,F}(G) = \Phi(G)$.
* `quotientFrattiniCommGroup`, `additiveQuotientFrattiniModule`,
  `augSquareQuot_linearEquiv_tensor_quotient_frattini`,
  `augSquareQuot_linearEquiv_tensor_quotient_frattini_augSquareClass`: canonical $F$-linear
  isomorphism $\Delta(FG)/\Delta(FG)^2 \simeq_{\mathrm{lin}}
  F \otimes_{\mathbb{Z}/p\mathbb{Z}} G/\Phi(G)$.
* `augSquareQuotBasis`, `augSquareQuotBasis_apply`: minimal generating families of $G$ map to
  $F$-bases of $\Delta(FG)/\Delta(FG)^2$.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * `\label{prop:JenningsTheory}` (lines 380–397): `dimSubgroup_eq_restrictedLowerPCentralSeries`,
    `dimSubgroup_eq_iSup_lowerCentralSeries_agemo`, `dimSubgroup_two_eq_frattini`,
    `augSquareQuot_linearEquiv_tensor_quotient_frattini`, `augSquareQuotBasis`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement TensorProduct

namespace Papers.arxiv_2508_14169

section JenningsTheory

private lemma map_mem_pow_of_map_mem {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    {I : Ideal A} {J : Ideal B} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ (k : ℕ) {x : A}, x ∈ I ^ k → φ x ∈ J ^ k
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, _, hx =>
    Submodule.mul_induction_on hx
      (fun a ha b hb ↦ by
        rw [map_mul, Submodule.pow_succ]
        exact Submodule.mul_mem_mul (map_mem_pow_of_map_mem φ hIJ k ha) (hIJ b hb))
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)

private lemma ideal_pow_antitone {A : Type*} [Semiring A] (I : Ideal A) :
    Antitone fun k : ℕ ↦ I ^ k :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ m => rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.smul_le_right

private lemma pow_mem_ideal_pow_mul {A : Type*} [Semiring A] {I : Ideal A} {x : A} {i : ℕ}
    (hx : x ∈ I ^ i) : ∀ m : ℕ, x ^ m ∈ I ^ (i * m)
  | 0 => by rw [mul_zero, pow_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | m + 1 => by
    cases i with
    | zero => rw [zero_mul, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ i' =>
      rw [Nat.mul_succ, I.pow_add i'.succ_ne_zero, pow_succ]
      exact Submodule.mul_mem_mul (pow_mem_ideal_pow_mul hx m) hx

private lemma single_sub_one_pow_char_pow {R G : Type*} [CommRing R] [Group G] (p : ℕ)
    [Fact p.Prime] [CharP R p] (g : G) (j : ℕ) :
    (MonoidAlgebra.single g (1 : R) - 1) ^ p ^ j =
      MonoidAlgebra.single (g ^ p ^ j) (1 : R) - 1 := by
  have hinj : Function.Injective (algebraMap R (MonoidAlgebra R G)) := fun a b hab ↦ by
    have h := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff 1) hab
    change (MonoidAlgebra.single 1 a : MonoidAlgebra R G).coeff 1 =
      (MonoidAlgebra.single 1 b : MonoidAlgebra R G).coeff 1 at h
    simpa using h
  have : CharP (MonoidAlgebra R G) p := charP_of_injective_algebraMap hinj p
  rw [sub_pow_char_pow_of_commute p j (Commute.one_right _), one_pow, MonoidAlgebra.single_pow,
    one_pow]

private lemma restrictedLowerPCentralSeries_eq_iSup_agemo {p : ℕ} (hp : p.Prime) (G : Type*)
    [Group G] (n : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p G n =
      ⨆ (i : ℕ) (_ : 1 ≤ i) (j : ℕ) (_ : n ≤ i * p ^ j),
        ((⊤ : Subgroup G).lowerCentralSeries (i - 1)).agemo p j := by
  rw [Subgroup.restrictedLowerPCentralSeries_eq_iSup_pow_lowerCentralSeries hp G n]
  refine iSup_congr fun i ↦ iSup_congr fun _ ↦ iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
  rw [Subgroup.agemo_def]; congr 1; ext g; simp [eq_comm]

private lemma restrictedLowerPCentralSeries_le_dimSubgroup {F : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] (G : Type*) [Group G] (n : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p G n ≤ dimSubgroup n F G := by
  rw [restrictedLowerPCentralSeries_eq_iSup_agemo (Fact.out : p.Prime) G n]
  refine iSup_le fun i ↦ iSup_le fun hi ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
  rw [Subgroup.agemo_le_iff]; intro x hx
  rw [mem_dimSubgroup_iff, ← single_sub_one_pow_char_pow p x j]
  exact ideal_pow_antitone (augIdeal F G) hij
    (pow_mem_ideal_pow_mul (mem_dimSubgroup_iff.mp (lowerCentralSeries_le_dimSubgroup hi hx))
      (p ^ j))

private lemma exists_augIdeal_pow_eq_bot {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ augIdeal F G ^ N₀ = ⊥ := by
  have hp : p.Prime := Fact.out
  suffices hmain : ∀ (c : ℕ) (H : Type _) [Group H] [Finite H],
      Nat.card H = c → IsPGroup p H → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ augIdeal F H ^ N₀ = ⊥ from
    hmain (Nat.card G) G rfl hG
  intro c; induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro H _ _ hc hH
    by_cases hnt : Nontrivial H
    · obtain ⟨z, hzc, hz⟩ := IsPGroup.exists_mem_center_orderOf_eq_prime hH
      let Z : Subgroup H := Subgroup.zpowers z
      have _ : Z.Normal := ⟨fun x hx g ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hcomm : g * z ^ k = z ^ k * g :=
          (Commute.zpow_right (Subgroup.mem_center_iff.mp hzc g) k).eq
        rw [hcomm, mul_inv_cancel_right]; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
      let π : H →* H ⧸ Z := QuotientGroup.mk' Z
      have hcard_mul := Z.card_mul_index
      rw [Z.index_eq_card, Nat.card_zpowers, hz, hc] at hcard_mul
      have hQ_pos : 0 < Nat.card (H ⧸ Z) := Nat.card_pos
      have hQ_lt : Nat.card (H ⧸ Z) < c := by have := hp.two_le; nlinarith
      have hQ_pgroup : IsPGroup p (H ⧸ Z) := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨k, hk⟩ := hH x; exact ⟨k, by rw [← QuotientGroup.mk_pow, hk, QuotientGroup.mk_one]⟩
      obtain ⟨m, hm1, hm_bot⟩ := ih (Nat.card (H ⧸ Z)) hQ_lt (H ⧸ Z) rfl hQ_pgroup
      let u : MonoidAlgebra F H := MonoidAlgebra.single z (1 : F) - 1
      have hu_comm : ∀ y : MonoidAlgebra F H, Commute y u := fun y ↦ by
        induction y using MonoidAlgebra.induction_linear with
        | zero => exact Commute.zero_left u
        | add _ _ ha hb => exact ha.add_left hb
        | single g s =>
          refine Commute.sub_right ?_ (Commute.one_right _)
          change MonoidAlgebra.single g s * MonoidAlgebra.single z 1 =
            MonoidAlgebra.single z 1 * MonoidAlgebra.single g s
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul,
            Subgroup.mem_center_iff.mp hzc g]
      have hu_pow : u ^ p = 0 := by
        have h := single_sub_one_pow_char_pow (R := F) p z 1
        rw [pow_one] at h; rw [h, ← hz, pow_orderOf_eq_one, ← MonoidAlgebra.one_def, sub_self]
      have hle_span : augIdeal F H ^ m ≤ Ideal.span {u} := fun x hx ↦ by
        have hmap0 : MonoidAlgebra.mapDomainRingHom F π x ∈ augIdeal F (H ⧸ Z) ^ m :=
          map_mem_pow_of_map_mem (MonoidAlgebra.mapDomainRingHom F π) (fun y hy ↦ by
            rw [mem_augIdeal_iff] at hy ⊢
            change ((MonoidAlgebra.augmentation F (H ⧸ Z)).comp
              (MonoidAlgebra.mapDomainRingHom F π)) y = 0
            rw [MonoidAlgebra.augmentation_comp_mapDomainRingHom F π]; exact hy) m hx
        rw [hm_bot, Submodule.mem_bot] at hmap0
        have hxker : x ∈ RingHom.ker (MonoidAlgebra.mapDomainRingHom F π) := hmap0
        rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span F π] at hxker
        refine (Ideal.span_le.mpr ?_) hxker; rintro _ ⟨k, rfl⟩
        have hkZ : (k : H) ∈ Subgroup.closure ({z} : Set H) := by
          rw [← Subgroup.zpowers_eq_closure]; exact (QuotientGroup.ker_mk' Z).le k.2
        simpa [Set.image_singleton] using
          TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure F hkZ
      have ha_mul : ∀ a ∈ Ideal.span ({u} : Set (MonoidAlgebra F H)),
          ∃ y : MonoidAlgebra F H, a = y * u := fun a ha ↦
        Submodule.span_induction (p := fun a _ ↦ ∃ y : MonoidAlgebra F H, a = y * u)
          (fun x hx ↦ by rw [Set.mem_singleton_iff] at hx; exact ⟨1, by rw [hx, one_mul]⟩)
          ⟨0, by rw [zero_mul]⟩
          (fun _ _ _ _ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, by rw [h₁, h₂, add_mul]⟩)
          (fun r _ _ ⟨y₁, h₁⟩ ↦ ⟨r * y₁, by rw [h₁, smul_eq_mul, mul_assoc]⟩) ha
      have hspan_pow : ∀ k : ℕ, ∀ w ∈ (Ideal.span ({u} : Set (MonoidAlgebra F H))) ^ k,
          ∃ y : MonoidAlgebra F H, w = y * u ^ k := fun k ↦ by
        induction k with
        | zero => exact fun w _ ↦ ⟨w, by rw [pow_zero, mul_one]⟩
        | succ k ihk =>
          intro w hw; rw [Submodule.pow_succ] at hw
          refine Submodule.mul_induction_on hw
            (fun b hb a ha ↦ by
              obtain ⟨y₁, rfl⟩ := ihk b hb; obtain ⟨y₂, rfl⟩ := ha_mul a ha
              refine ⟨y₁ * y₂, ?_⟩
              calc (y₁ * u ^ k) * (y₂ * u)
                _ = y₁ * (u ^ k * y₂) * u := by simp only [mul_assoc]
                _ = y₁ * (y₂ * u ^ k) * u := by rw [((hu_comm y₂).pow_right k).symm.eq]
                _ = (y₁ * y₂) * u ^ (k + 1) := by rw [pow_succ]; simp only [mul_assoc])
            (fun _ _ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, by rw [h₁, h₂, add_mul]⟩)
      have hpow_mul_le : ∀ k : ℕ, augIdeal F H ^ (m * k) ≤
          (Ideal.span ({u} : Set (MonoidAlgebra F H))) ^ k := fun k ↦ by
        induction k with
        | zero => rw [mul_zero, Submodule.pow_zero, Submodule.pow_zero]
        | succ k ihk =>
          rw [Nat.mul_succ, (augIdeal F H).pow_add (by omega : m ≠ 0), Submodule.pow_succ]
          exact Submodule.mul_le.mpr fun _ ha _ hb ↦ Submodule.mul_mem_mul (ihk ha) (hle_span hb)
      refine ⟨m * p, Nat.mul_pos hm1 hp.pos, le_bot_iff.mp fun x hx ↦ ?_⟩
      obtain ⟨y, rfl⟩ := hspan_pow p x (hpow_mul_le p hx)
      rw [hu_pow, mul_zero, Submodule.mem_bot]
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨1, le_rfl, le_bot_iff.mp fun x hx ↦ ?_⟩
      rw [Submodule.pow_one] at hx
      have hdecomp := sub_algebraMap_augmentation_eq_sum x
      rw [mem_augIdeal_iff.mp hx, map_zero, sub_zero] at hdecomp
      rw [hdecomp, Submodule.mem_bot]; dsimp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [Subsingleton.elim g 1, ← MonoidAlgebra.one_def, sub_self, mul_zero]

private lemma exists_restrictedLowerPCentralSeries_eq_bot {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ M : ℕ, 1 ≤ M ∧ Subgroup.restrictedLowerPCentralSeries p G M = ⊥ := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hG.isNilpotent
  obtain ⟨e, he⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hG
  refine ⟨(c + 1) * p ^ e + 1, by omega, le_bot_iff.mp ?_⟩
  rw [restrictedLowerPCentralSeries_eq_iSup_agemo hp G]
  refine iSup_le fun i ↦ iSup_le fun _ ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
  rw [Subgroup.agemo_le_iff]; intro x hx
  by_cases hic : c + 1 ≤ i
  · have hx1 := Subgroup.lowerCentralSeries_antitone ⊤ (by omega : c ≤ i - 1) hx
    rw [hc, Subgroup.mem_bot] at hx1; rw [hx1, one_pow]; exact one_mem ⊥
  · have hlt : p ^ e < p ^ j := by
      have h1 : i * p ^ e ≤ c * p ^ e := Nat.mul_le_mul_right _ (by omega)
      have h2 : c * p ^ e < (c + 1) * p ^ e + 1 := by have := pow_pos hp.pos e; nlinarith
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hij)) (by omega)
    have hej : e ≤ j := Nat.le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt)
    rw [← Nat.add_sub_cancel' hej, pow_add, pow_mul, he x, one_pow]; exact one_mem ⊥

private def prodPow {G : Type*} [Group G] {p r : ℕ} (g : Fin r → G) (e : Fin r → Fin p) : G :=
  (List.ofFn fun t : Fin r ↦ g t ^ (e t : ℕ)).prod

private lemma prodPow_zero {G : Type*} [Group G] {p r : ℕ} [NeZero p] (g : Fin r → G) :
    prodPow g (0 : Fin r → Fin p) = 1 :=
  List.prod_eq_one fun _ hx ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx; simp

private lemma prodPow_append {G : Type*} [Group G] {p d r' : ℕ} (b : Fin d → G) (g' : Fin r' → G)
    (e : Fin (d + r') → Fin p) :
    prodPow (Fin.append b g') e =
      prodPow b (e ∘ Fin.castAdd r') * prodPow g' (e ∘ Fin.natAdd d) := by
  unfold prodPow; rw [List.ofFn_add, List.prod_append]
  congr 1 <;> congr 1 <;> refine List.ext_getElem (by simp) fun i _ _ ↦ ?_ <;> simp [Fin.castAdd]

private lemma exists_linearEquiv_additive_zmod {p : ℕ} [Fact p.Prime] {Q : Type*}
    [CommGroup Q] [Finite Q] [Module (ZMod p) (Additive Q)] :
    ∃ (d : ℕ), Nonempty ((Fin d → ZMod p) ≃ₗ[ZMod p] Additive Q) := by
  have : Finite (Additive Q) := inferInstanceAs (Finite Q)
  have : Module.Finite (ZMod p) (Additive Q) := Module.Finite.of_finite
  let d := Module.finrank (ZMod p) (Additive Q)
  exact ⟨d, FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (R := ZMod p) (M := Fin d → ZMod p) (M' := Additive Q) (by simp [d])⟩

private lemma exists_jennings_generators {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ (M r : ℕ) (g : Fin r → G) (w : Fin r → ℕ),
      1 ≤ M ∧ (∀ t, 1 ≤ w t) ∧ (∀ t, w t ≤ M) ∧ Monotone w ∧
      (∀ t, g t ∈ Subgroup.restrictedLowerPCentralSeries p G (w t)) ∧
      Function.Bijective (prodPow (p := p) g) ∧
      (∀ (s : ℕ) (e : Fin r → Fin p),
        prodPow g e ∈ Subgroup.restrictedLowerPCentralSeries p G s ↔
          ∀ t, w t < s → e t = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨M, hM1, hKM⟩ := exists_restrictedLowerPCentralSeries_eq_bot hG
  let K := Subgroup.restrictedLowerPCentralSeries p G
  suffices hstep : ∀ k : ℕ, k ≤ M - 1 →
      let m := M - k
      ∃ (r : ℕ) (g : Fin r → G) (w : Fin r → ℕ),
        (∀ t, m ≤ w t) ∧ (∀ t, w t ≤ M) ∧ Monotone w ∧ (∀ t, g t ∈ K (w t)) ∧
        (∀ e : Fin r → Fin p, prodPow g e ∈ K m) ∧
        Set.BijOn (prodPow (p := p) g) Set.univ (K m : Set G) ∧
        (∀ s, m ≤ s → ∀ e : Fin r → Fin p, prodPow g e ∈ K s ↔ ∀ t, w t < s → e t = 0) by
    obtain ⟨r, g, w, hw1, hwM, hmono, hgK, _, hbij, hfilt⟩ := hstep (M - 1) le_rfl
    have hm1 : M - (M - 1) = 1 := by omega
    rw [hm1] at hw1 hbij hfilt
    have hbij' : Function.Bijective (prodPow (p := p) g) := by
      rw [← Set.bijOn_univ]
      have htop : (K 1 : Set G) = Set.univ := by
        change (Subgroup.restrictedLowerPCentralSeries p G 1 : Set G) = Set.univ
        rw [Subgroup.restrictedLowerPCentralSeries_one, Subgroup.coe_top]
      rwa [htop] at hbij
    refine ⟨M, r, g, w, hM1, hw1, hwM, hmono, hgK, hbij', fun s e ↦ ?_⟩
    cases s with
    | zero => simp [Subgroup.restrictedLowerPCentralSeries_zero]
    | succ s => exact hfilt (s + 1) (by omega) e
  intro k; induction k with
  | zero =>
    intro _
    refine ⟨0, Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, ?_, ?_, ?_⟩
    · intro _; rw [Nat.sub_zero]; change _ ∈ Subgroup.restrictedLowerPCentralSeries p G M
      rw [hKM]; exact one_mem ⊥
    · rw [Nat.sub_zero]
      change Set.BijOn _ Set.univ (Subgroup.restrictedLowerPCentralSeries p G M : Set G)
      rw [hKM, Subgroup.coe_bot]
      refine ⟨fun _ _ ↦ rfl, fun e₁ _ e₂ _ _ ↦ Subsingleton.elim e₁ e₂, fun x hx ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hx; exact ⟨Fin.elim0, Set.mem_univ _, hx.symm⟩
    · intro s hs e
      have hKs : K s = ⊥ :=
        le_bot_iff.mp (hKM ▸ Subgroup.restrictedLowerPCentralSeries_antitone p G (by omega))
      rw [hKs]; exact ⟨fun _ t ↦ Fin.elim0 t, fun _ ↦ one_mem ⊥⟩
  | succ k ih =>
    intro hkM
    obtain ⟨r', g', w', hw1', hwM', hmono', hgK', hmem', hbij', hfilt'⟩ := ih (by omega)
    let m := M - (k + 1)
    have hm_succ : M - k = m + 1 := by omega
    have hm_pos : 1 ≤ m := by omega
    rw [hm_succ] at hw1' hmem' hbij' hfilt'
    let Q := ↥(K m) ⧸ (K (m + 1)).subgroupOf (K m)
    have _ : IsMulCommutative Q :=
      Subgroup.isMulCommutative_quotient_restrictedLowerPCentralSeries hp G hm_pos
    let _ : CommGroup Q := open scoped IsMulCommutative in inferInstance
    let _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun x ↦ by
      rw [← ofMul_toMul x, ← ofMul_pow,
        Subgroup.quotient_restrictedLowerPCentralSeries_pow_prime_eq_one hp G hm_pos, ofMul_one]
    obtain ⟨d, ⟨ψ⟩⟩ := exists_linearEquiv_additive_zmod (p := p) (Q := Q)
    let ψFun : (Fin d → ZMod p) → Additive Q := ψ.toFun
    let ψInv : Additive Q → (Fin d → ZMod p) := ψ.invFun
    have hψ_add : ∀ x y, ψFun (x + y) = ψFun x + ψFun y := ψ.map_add'
    have hψ_smul : ∀ (r : ZMod p) x, ψFun (r • x) = r • ψFun x := ψ.map_smul'
    have hψ_zero : ψFun 0 = 0 := by have h := hψ_add 0 0; simpa using h
    have hψ_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Fin d → ZMod p),
        (∑ i ∈ s, ψFun (g i)) = ψFun (∑ i ∈ s, g i) := fun s g ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp [hψ_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, hψ_add]
    have hψ_inj : Function.Injective ψFun := ψ.left_inv.injective
    have hψ_right : ∀ y, ψFun (ψInv y) = y := ψ.right_inv
    let liftSub (i : Fin d) : ↥(K m) :=
      Classical.choose (QuotientGroup.mk_surjective (ψFun (Pi.single i 1)).toMul)
    have hliftSub (i : Fin d) :
        (QuotientGroup.mk (liftSub i) : Q) = (ψFun (Pi.single i 1)).toMul :=
      Classical.choose_spec (QuotientGroup.mk_surjective (ψFun (Pi.single i 1)).toMul)
    let b (i : Fin d) : G := (liftSub i).1
    have hb_mem (i : Fin d) : b i ∈ K m := (liftSub i).2
    let finToZMod : (Fin d → Fin p) ≃ (Fin d → ZMod p) :=
      Equiv.piCongrRight fun _ ↦
        { toFun := fun a ↦ (a : ℕ), invFun := fun z ↦ ⟨z.val, z.val_lt⟩
          left_inv := fun a ↦ Fin.ext (ZMod.val_natCast_of_lt a.isLt)
          right_inv := fun z ↦ ZMod.natCast_zmod_val z }
    have hb_prod_mem : ∀ c : Fin d → Fin p, prodPow b c ∈ K m := fun c ↦
      (K m).list_prod_mem fun _ hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (K m).pow_mem (hb_mem i) _
    have hmk_prod : ∀ c : Fin d → Fin p,
        Additive.ofMul (QuotientGroup.mk (⟨prodPow b c, hb_prod_mem c⟩ : ↥(K m)) : Q) =
          ψFun (finToZMod c) := fun c ↦ by
      let πQ : ↥(K m) →* Q := QuotientGroup.mk' ((K (m + 1)).subgroupOf (K m))
      have hsub_eq : (⟨prodPow b c, hb_prod_mem c⟩ : ↥(K m)) =
          (List.ofFn fun i : Fin d ↦ liftSub i ^ (c i : ℕ)).prod := by
        ext1; change prodPow b c = _
        rw [prodPow, SubmonoidClass.coe_list_prod, List.map_ofFn]; rfl
      rw [show (QuotientGroup.mk (⟨prodPow b c, hb_prod_mem c⟩ : ↥(K m)) : Q) =
          πQ ⟨prodPow b c, hb_prod_mem c⟩ from rfl,
        hsub_eq, map_list_prod, List.map_ofFn, ofMul_list_prod, List.map_ofFn]
      have hfn : (Additive.ofMul ∘ (πQ ∘ fun i : Fin d ↦ liftSub i ^ (c i : ℕ))) =
          fun i : Fin d ↦ ψFun (((c i : ℕ) : ZMod p) • Pi.single i 1) := by
        ext i; change Additive.ofMul (QuotientGroup.mk (liftSub i ^ (c i : ℕ)) : Q) = _
        rw [QuotientGroup.mk_pow, ofMul_pow, hliftSub i, ofMul_toMul, hψ_smul,
          Nat.cast_smul_eq_nsmul (ZMod p)]; rfl
      rw [hfn, List.sum_ofFn, hψ_sum]; congr 1; ext j; simp [finToZMod, Pi.single_apply]
    have hb_mem_succ_iff : ∀ c : Fin d → Fin p, prodPow b c ∈ K (m + 1) ↔ c = 0 := fun c ↦ by
      have hq : prodPow b c ∈ K (m + 1) ↔
          (QuotientGroup.mk (⟨prodPow b c, hb_prod_mem c⟩ : ↥(K m)) : Q) = 1 := by
        rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      rw [hq, ← Additive.ofMul.apply_eq_iff_eq, ofMul_one, hmk_prod,
        show ψFun (finToZMod c) = 0 ↔ finToZMod c = 0 from
          ⟨fun h ↦ hψ_inj (h.trans hψ_zero.symm), fun h ↦ h ▸ hψ_zero⟩]
      refine ⟨fun h0 ↦ finToZMod.injective ?_, fun hc0 ↦ ?_⟩
      · rw [h0]; ext i; simp [finToZMod]
      · subst hc0; ext i; simp [finToZMod]
    let g := Fin.append b g'; let w := Fin.append (fun _ : Fin d ↦ m) w'
    have hw_left : ∀ i : Fin d, w (Fin.castAdd r' i) = m := fun i ↦ Fin.append_left _ _ i
    have hw_right : ∀ j : Fin r', w (Fin.natAdd d j) = w' j := fun j ↦ Fin.append_right _ _ j
    refine ⟨d + r', g, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t ↦ Fin.addCases (fun i ↦ by rw [hw_left])
        (fun j ↦ by rw [hw_right]; exact Nat.le_of_succ_le (hw1' j)) t
    · exact fun t ↦ Fin.addCases (fun i ↦ by rw [hw_left]; omega)
        (fun j ↦ by rw [hw_right]; exact hwM' j) t
    · intro t₁ t₂ hle
      induction t₁ using Fin.addCases with
      | left i₁ =>
        induction t₂ using Fin.addCases with
        | left i₂ => rw [hw_left, hw_left]
        | right j₂ => rw [hw_left, hw_right]; exact Nat.le_of_succ_le (hw1' j₂)
      | right j₁ =>
        induction t₂ using Fin.addCases with
        | left i₂ =>
          exfalso; have h := Fin.le_def.mp hle
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h; omega
        | right j₂ =>
          rw [hw_right, hw_right]
          exact hmono' (Fin.le_def.mpr (by
            have h := Fin.le_def.mp hle; simp only [Fin.val_natAdd] at h; omega))
    · exact fun t ↦ Fin.addCases
        (fun i ↦ by dsimp only [g]; rw [Fin.append_left, hw_left]; exact hb_mem i)
        (fun j ↦ by dsimp only [g]; rw [Fin.append_right, hw_right]; exact hgK' j) t
    · intro e; rw [prodPow_append]
      exact (K m).mul_mem (hb_prod_mem _)
        (Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ m) (hmem' _))
    · refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun x hx ↦ ?_⟩
      · rw [SetLike.mem_coe, prodPow_append]
        exact (K m).mul_mem (hb_prod_mem _)
          (Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ m) (hmem' _))
      · rw [prodPow_append, prodPow_append] at heq
        let c₁ := e₁ ∘ Fin.castAdd r'; let c₂ := e₂ ∘ Fin.castAdd r'
        let u₁ := e₁ ∘ Fin.natAdd d; let u₂ := e₂ ∘ Fin.natAdd d
        have hmk1 : (QuotientGroup.mk (⟨prodPow g' u₁,
            Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ m) (hmem' u₁)⟩ :
              ↥(K m)) : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr (hmem' u₁)
        have hmk2 : (QuotientGroup.mk (⟨prodPow g' u₂,
            Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ m) (hmem' u₂)⟩ :
              ↥(K m)) : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr (hmem' u₂)
        have hQ_eq := congrArg (QuotientGroup.mk : ↥(K m) → Q)
          (Subtype.ext heq : (⟨prodPow b c₁, hb_prod_mem c₁⟩ : ↥(K m)) *
            ⟨prodPow g' u₁, Subgroup.restrictedLowerPCentralSeries_antitone p G
              (Nat.le_succ m) (hmem' u₁)⟩ =
            ⟨prodPow b c₂, hb_prod_mem c₂⟩ *
            ⟨prodPow g' u₂, Subgroup.restrictedLowerPCentralSeries_antitone p G
              (Nat.le_succ m) (hmem' u₂)⟩)
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hmk1, hmk2, mul_one, mul_one] at hQ_eq
        have hc_eq : c₁ = c₂ := finToZMod.injective <| hψ_inj <| by
          rw [← hmk_prod, ← hmk_prod, hQ_eq]
        have hu_prod : prodPow g' u₁ = prodPow g' u₂ := by
          change prodPow b c₁ * prodPow g' u₁ = prodPow b c₂ * prodPow g' u₂ at heq
          rw [hc_eq] at heq; exact mul_left_cancel heq
        have hu_eq : u₁ = u₂ := hbij'.injOn (Set.mem_univ _) (Set.mem_univ _) hu_prod
        ext t
        exact Fin.addCases (fun i ↦ congrArg Fin.val (congrFun hc_eq i))
          (fun j ↦ congrArg Fin.val (congrFun hu_eq j)) t
      · let qx : Additive Q := Additive.ofMul (QuotientGroup.mk (⟨x, hx⟩ : ↥(K m)) : Q)
        let c : Fin d → Fin p := finToZMod.symm (ψInv qx)
        have hmk_c : (QuotientGroup.mk (⟨prodPow b c, hb_prod_mem c⟩ : ↥(K m)) : Q) =
            QuotientGroup.mk (⟨x, hx⟩ : ↥(K m)) :=
          Additive.ofMul.injective <| by rw [hmk_prod, Equiv.apply_symm_apply, hψ_right]
        have hrem : (prodPow b c)⁻¹ * x ∈ K (m + 1) := by
          have h := QuotientGroup.eq.mp hmk_c; rwa [Subgroup.mem_subgroupOf] at h
        obtain ⟨u, -, hu⟩ := hbij'.surjOn hrem
        let e : Fin (d + r') → Fin p := Fin.append c u
        refine ⟨e, Set.mem_univ _, ?_⟩
        rw [prodPow_append, show e ∘ Fin.castAdd r' = c from funext fun i ↦ Fin.append_left c u i,
          show e ∘ Fin.natAdd d = u from funext fun j ↦ Fin.append_right c u j, hu,
          mul_inv_cancel_left]
    · intro s hs e
      by_cases hsm : s = m
      · subst hsm; refine ⟨fun _ t ht ↦ ?_, fun _ ↦ ?_⟩
        · have hle : m ≤ w t := Fin.addCases (fun i ↦ by rw [hw_left])
            (fun j ↦ by rw [hw_right]; exact Nat.le_of_succ_le (hw1' j)) t
          omega
        · rw [prodPow_append]
          exact (K m).mul_mem (hb_prod_mem _)
            (Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ m) (hmem' _))
      · have hs_succ : m + 1 ≤ s := by omega
        rw [prodPow_append]
        let c := e ∘ Fin.castAdd r'; let u := e ∘ Fin.natAdd d
        refine ⟨fun hmem_s ↦ ?_, fun hall ↦ ?_⟩
        · have hmem_m1 := Subgroup.restrictedLowerPCentralSeries_antitone p G hs_succ hmem_s
          have hbc_m1 : prodPow b c ∈ K (m + 1) := by
            change prodPow b c ∈ Subgroup.restrictedLowerPCentralSeries p G (m + 1)
            simpa [c, u, mul_assoc] using
              (K (m + 1)).mul_mem hmem_m1 ((K (m + 1)).inv_mem (hmem' u))
          have hc0 : c = 0 := (hb_mem_succ_iff c).mp hbc_m1
          have hgu_s : prodPow g' u ∈ K s := by
            change prodPow b c * prodPow g' u ∈ K s at hmem_s
            rwa [hc0, prodPow_zero, one_mul] at hmem_s
          have hu_filt := (hfilt' s hs_succ u).mp hgu_s
          exact fun t hwt ↦ Fin.addCases (fun i _ ↦ congrFun hc0 i)
            (fun j hwt' ↦ hu_filt j (by rwa [hw_right] at hwt')) t hwt
        · have hc0 : c = 0 := funext fun i ↦ hall (Fin.castAdd r' i) (by rw [hw_left]; omega)
          change prodPow b c * prodPow g' u ∈ K s
          rw [hc0, prodPow_zero, one_mul]
          exact (hfilt' s hs_succ u).mpr fun j hj ↦ hall (Fin.natAdd d j) (by rwa [hw_right])

private lemma list_prod_one_add_pow_eq_sum {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {p : ℕ} [Fact p.Prime] :
    ∀ {r : ℕ} (X : Fin r → A) (e : Fin r → Fin p),
      (List.ofFn fun t : Fin r ↦ (1 + X t) ^ (e t : ℕ)).prod =
        ∑ f : Fin r → Fin p,
          (∏ t : Fin r, ((e t : ℕ).choose (f t : ℕ) : F)) •
            (List.ofFn fun t : Fin r ↦ X t ^ (f t : ℕ)).prod
  | 0, X, e => by
    have huniq : (Finset.univ : Finset (Fin 0 → Fin p)) = {Fin.elim0} := by
      ext f; rw [Finset.mem_singleton]
      exact iff_of_true (Finset.mem_univ f) (Subsingleton.elim f _)
    rw [List.ofFn_zero, List.prod_nil, huniq, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, List.ofFn_zero, List.prod_nil, one_smul]
  | r + 1, X, e => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_one_add_pow_eq_sum (F := F) (fun t ↦ X t.succ)
      (fun t ↦ e t.succ)]
    have h1 : (1 + X 0) ^ (e 0 : ℕ) =
        ∑ a : Fin p, ((e 0 : ℕ).choose (a : ℕ) : F) • X 0 ^ (a : ℕ) := by
      rw [add_comm 1 (X 0), (Commute.one_right (X 0)).add_pow]
      have hsub : Finset.range ((e 0 : ℕ) + 1) = Finset.map Fin.valEmbedding
          (Finset.filter (fun a : Fin p ↦ (a : ℕ) ≤ (e 0 : ℕ)) Finset.univ) := by
        ext k; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.valEmbedding_apply]
        exact ⟨fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk (e 0).isLt⟩, Nat.lt_succ_iff.mp hk, rfl⟩,
          fun ⟨_, ha, h⟩ ↦ h ▸ Nat.lt_succ_of_le ha⟩
      rw [hsub, Finset.sum_map]
      have hconv : ∑ x ∈ Finset.filter (fun a : Fin p ↦ (a : ℕ) ≤ (e 0 : ℕ)) Finset.univ,
          X 0 ^ (x : ℕ) * 1 ^ ((e 0 : ℕ) - (x : ℕ)) * (e 0 : ℕ).choose (x : ℕ) =
          ∑ x ∈ Finset.filter (fun a : Fin p ↦ (a : ℕ) ≤ (e 0 : ℕ)) Finset.univ,
            ((e 0 : ℕ).choose (x : ℕ) : F) • X 0 ^ (x : ℕ) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [one_pow, mul_one, Algebra.smul_def, Algebra.commutes]; simp
      change ∑ x ∈ Finset.filter (fun a : Fin p ↦ (a : ℕ) ≤ (e 0 : ℕ)) Finset.univ,
        X 0 ^ (x : ℕ) * 1 ^ ((e 0 : ℕ) - (x : ℕ)) * (e 0 : ℕ).choose (x : ℕ) = _
      rw [hconv]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha
      rw [Nat.choose_eq_zero_of_lt ha, Nat.cast_zero, zero_smul]
    rw [h1, Finset.sum_mul_sum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin p)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun f' _ ↦ ?_
    let c₀ : F := ((e 0 : ℕ).choose (a : ℕ) : F)
    let c' : F := ∏ t : Fin r, ((e t.succ : ℕ).choose (f' t : ℕ) : F)
    let P' : A := (List.ofFn fun t : Fin r ↦ X t.succ ^ (f' t : ℕ)).prod
    have hsmul : (c₀ • X 0 ^ (a : ℕ)) * (c' • P') = (c₀ * c') • (X 0 ^ (a : ℕ) * P') := by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc,
        ← mul_assoc (X 0 ^ (a : ℕ)), ← Algebra.commutes c', mul_assoc, mul_assoc]
    rw [hsmul, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]; simp [Fin.consEquiv, c₀, c', P']

private def invCount {r : ℕ} : List (Fin r) → ℕ
  | [] => 0
  | u :: us => (us.filter (· < u)).length + invCount us

private lemma invCount_swap_adj {r : ℕ} (L₁ L₂ : List (Fin r)) {u v : Fin r} (hvu : v < u) :
    invCount (L₁ ++ v :: u :: L₂) + 1 = invCount (L₁ ++ u :: v :: L₂) := by
  induction L₁ with
  | nil =>
    have h1 := List.filter_cons_of_pos (l := L₂) (p := (· < u)) (decide_eq_true hvu)
    have h2 := List.filter_cons_of_neg (l := L₂) (a := u) (p := (· < v))
      (by simp [not_lt.mpr hvu.le])
    simp only [List.nil_append, invCount, h1, h2, List.length_cons]; omega
  | cons a as ih =>
    simp only [List.cons_append, invCount]
    have hlen := ((List.Perm.append_left as (List.Perm.swap u v L₂)).filter (· < a)).length_eq
    omega

private lemma exists_adj_inversion_or_sorted {r : ℕ} :
    ∀ L : List (Fin r),
      (∃ (L₁ L₂ : List (Fin r)) (u v : Fin r), v < u ∧ L = L₁ ++ u :: v :: L₂) ∨
        L.Pairwise (· ≤ ·)
  | [] => Or.inr List.Pairwise.nil
  | [u] => Or.inr (List.pairwise_singleton _ u)
  | u :: v :: rest => by
    by_cases hvu : v < u
    · exact Or.inl ⟨[], rest, u, v, hvu, rfl⟩
    · rcases exists_adj_inversion_or_sorted (v :: rest) with ⟨L₁, L₂, a, b, hba, heq⟩ | hpw
      · exact Or.inl ⟨u :: L₁, L₂, a, b, hba, congrArg (u :: ·) heq⟩
      · refine Or.inr (List.Pairwise.cons (fun x hx ↦ ?_) hpw)
        have hux : u ≤ v := not_lt.mp hvu
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hux
        · exact hux.trans (List.rel_of_pairwise_cons hpw hxr)

private lemma replicate_prefix_of_sorted {r : ℕ} (u : Fin r) :
    ∀ (k : ℕ) (as : List (Fin r)),
      (u :: as).Pairwise (· ≤ ·) → k ≤ (u :: as).count u → List.replicate k u <+: u :: as
  | 0, _, _, _ => List.nil_prefix
  | k + 1, as, hpw, hk => by
    rw [List.replicate_succ, List.cons_prefix_cons]; refine ⟨rfl, ?_⟩
    rw [List.count_cons_self] at hk
    have hk' : k ≤ as.count u := Nat.le_of_succ_le_succ hk
    cases k with
    | zero => exact List.nil_prefix
    | succ k' =>
      cases as with
      | nil => simp at hk'
      | cons b bs =>
        have hub : u ≤ b := List.rel_of_pairwise_cons hpw List.mem_cons_self
        have hmem : u ∈ b :: bs := List.count_pos_iff.mp (by omega)
        have hbu : b ≤ u := by
          rcases List.mem_cons.mp hmem with rfl | hbs
          · exact le_rfl
          · exact List.rel_of_pairwise_cons hpw.of_cons hbs
        obtain rfl : b = u := le_antisymm hbu hub
        exact replicate_prefix_of_sorted b (k' + 1) bs hpw.of_cons hk'

private lemma exists_replicate_infix_of_sorted_of_le_count {r : ℕ} :
    ∀ (L : List (Fin r)) {u : Fin r} {k : ℕ},
      L.Pairwise (· ≤ ·) → k ≤ L.count u →
      ∃ L₁ L₂ : List (Fin r), L = L₁ ++ List.replicate k u ++ L₂
  | L, _, 0, _, _ => ⟨[], L, by simp⟩
  | [], _, _ + 1, _, hk => by simp at hk
  | a :: as, u, k + 1, hpw, hk => by
    by_cases hau : a = u
    · subst hau
      obtain ⟨L₂, hEq⟩ := replicate_prefix_of_sorted a (k + 1) as hpw hk
      exact ⟨[], L₂, by simpa using hEq.symm⟩
    · rw [List.count_cons, beq_false_of_ne hau] at hk
      obtain ⟨L₁, L₂, heq⟩ := exists_replicate_infix_of_sorted_of_le_count as hpw.of_cons hk
      exact ⟨a :: L₁, L₂, by simp [heq]⟩

private def wordOfExp {r p : ℕ} (e : Fin r → Fin p) : List (Fin r) :=
  (List.finRange r).flatMap fun t ↦ List.replicate (e t : ℕ) t

private lemma count_wordOfExp {r p : ℕ} (e : Fin r → Fin p) (u : Fin r) :
    (wordOfExp e).count u = (e u : ℕ) := by
  have hmem : ∀ l : List (Fin r), l.Nodup →
      (l.flatMap fun t ↦ List.replicate (e t : ℕ) t).count u =
        if u ∈ l then (e u : ℕ) else 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
      by_cases hau : a = u
      · subst hau; simp [hl.1]
      · simp [hau, Ne.symm hau]
  unfold wordOfExp
  simpa [List.mem_finRange] using hmem (List.finRange r) (List.nodup_finRange r)

private lemma pairwise_wordOfExp {r p : ℕ} (e : Fin r → Fin p) :
    (wordOfExp e).Pairwise (· ≤ ·) := by
  have hgen : ∀ l : List (Fin r), l.Pairwise (· < ·) →
      (l.flatMap fun t ↦ List.replicate (e t : ℕ) t).Pairwise (· ≤ ·) := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hl.of_cons, fun x hx y hy ↦ ?_⟩
      rw [List.mem_replicate] at hx; rw [List.mem_flatMap] at hy
      obtain ⟨b, hb, hby⟩ := hy; rw [List.mem_replicate] at hby
      rw [hx.2, hby.2]; exact (List.rel_of_pairwise_cons hl hb).le
  exact hgen (List.finRange r) (List.pairwise_lt_finRange r)

private lemma length_wordOfExp {r p : ℕ} (e : Fin r → Fin p) :
    (wordOfExp e).length = ∑ t : Fin r, (e t : ℕ) := by
  have haux : ∀ l : List (Fin r),
      (l.flatMap fun t ↦ List.replicate (e t : ℕ) t).length =
        (l.map fun t ↦ (e t : ℕ)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [List.flatMap_cons, List.length_append, List.length_replicate, ih]; simp
  rw [wordOfExp, haux, ← List.sum_ofFn]; congr 2; simp [List.ofFn_eq_map]

private lemma map_prod_wordOfExp {A : Type*} [Monoid A] {r p : ℕ} (X : Fin r → A)
    (e : Fin r → Fin p) :
    ((wordOfExp e).map X).prod = (List.ofFn fun t : Fin r ↦ X t ^ (e t : ℕ)).prod := by
  have haux : ∀ l : List (Fin r),
      ((l.flatMap fun t ↦ List.replicate (e t : ℕ) t).map X).prod =
        (l.map fun t ↦ X t ^ (e t : ℕ)).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons]
  rw [wordOfExp, haux]; congr 1; simp [List.ofFn_eq_map]

private lemma map_sum_wordOfExp {r p : ℕ} (w : Fin r → ℕ) (e : Fin r → Fin p) :
    ((wordOfExp e).map w).sum = ∑ t : Fin r, (e t : ℕ) * w t := by
  have haux : ∀ l : List (Fin r),
      ((l.flatMap fun t ↦ List.replicate (e t : ℕ) t).map w).sum =
        (l.map fun t ↦ (e t : ℕ) * w t).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
        List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]
  rw [wordOfExp, haux, ← List.sum_ofFn]; congr 2; simp [List.ofFn_eq_map]

private noncomputable def jenningsX {F G : Type*} [Field F] [Group G] {r : ℕ}
    (g : Fin r → G) (t : Fin r) : MonoidAlgebra F G :=
  MonoidAlgebra.single (g t) (1 : F) - 1

private noncomputable def jenningsB {F G : Type*} [Field F] [Group G] {p r : ℕ}
    (g : Fin r → G) (e : Fin r → Fin p) : MonoidAlgebra F G :=
  (List.ofFn fun t : Fin r ↦ jenningsX (F := F) g t ^ (e t : ℕ)).prod

private def jenningsW {p r : ℕ} (w : Fin r → ℕ) (e : Fin r → Fin p) : ℕ :=
  ∑ t : Fin r, (e t : ℕ) * w t

private noncomputable def jenningsV {F G : Type*} [Field F] [Group G] {p r : ℕ}
    (g : Fin r → G) (w : Fin r → ℕ) (s : ℕ) : Submodule F (MonoidAlgebra F G) :=
  Submodule.span F {z : MonoidAlgebra F G |
    ∃ e : Fin r → Fin p, s ≤ jenningsW w e ∧ z = jenningsB (F := F) g e}

private lemma single_prodPow_eq_sum_jenningsB {F G : Type*} [Field F] [Group G] {p r : ℕ}
    [Fact p.Prime] (g : Fin r → G) (e : Fin r → Fin p) :
    MonoidAlgebra.single (prodPow g e) (1 : F) =
      ∑ f : Fin r → Fin p,
        (∏ t : Fin r, ((e t : ℕ).choose (f t : ℕ) : F)) • jenningsB (F := F) g f := by
  have hlhs : MonoidAlgebra.single (prodPow g e) (1 : F) =
      (List.ofFn fun t : Fin r ↦ (1 + jenningsX (F := F) g t) ^ (e t : ℕ)).prod := by
    unfold prodPow
    let ofHom := MonoidAlgebra.of F G
    change ofHom (List.ofFn fun t : Fin r ↦ g t ^ (e t : ℕ)).prod = _
    rw [map_list_prod, List.map_ofFn]; congr 1
    refine List.ext_getElem (by simp [List.length_ofFn]) fun i _ _ ↦ ?_
    simp [ofHom, jenningsX]
  rw [hlhs]; exact list_prod_one_add_pow_eq_sum (jenningsX (F := F) g) e

private lemma jenningsB_zero {F G : Type*} [Field F] [Group G] {p r : ℕ} [NeZero p]
    (g : Fin r → G) : jenningsB (F := F) g (0 : Fin r → Fin p) = 1 :=
  List.prod_eq_one fun _ hz ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz; simp

private lemma single_sub_one_exp_of_mem_K {F G : Type*} [Field F] [Group G] {p r : ℕ}
    [Fact p.Prime] {g : Fin r → G} {w : Fin r → ℕ}
    (hbij : Function.Bijective (prodPow (p := p) g))
    (hfilt : ∀ (s : ℕ) (e : Fin r → Fin p),
      prodPow g e ∈ Subgroup.restrictedLowerPCentralSeries p G s ↔ ∀ t, w t < s → e t = 0)
    {m : ℕ} {x : G} (hx : x ∈ Subgroup.restrictedLowerPCentralSeries p G m) :
    ∃ c : (Fin r → Fin p) → F,
      c 0 = 0 ∧ (∀ f, c f ≠ 0 → ∀ t, f t ≠ 0 → m ≤ w t) ∧
      MonoidAlgebra.single x (1 : F) - 1 = ∑ f : Fin r → Fin p, c f • jenningsB (F := F) g f := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e, rfl⟩ := hbij.surjective x
  have he_filt := (hfilt m e).mp hx
  let c : (Fin r → Fin p) → F := fun f ↦
    if f = 0 then 0 else ∏ t : Fin r, ((e t : ℕ).choose (f t : ℕ) : F)
  refine ⟨c, by simp [c], fun f hf t hft ↦ ?_, ?_⟩
  · by_contra hlt
    have he0 : e t = 0 := he_filt t (not_le.mp hlt)
    have hft_pos : 0 < (f t : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hft (Fin.ext h0)
    have hch0 : ((e t : ℕ).choose (f t : ℕ) : F) = 0 := by
      rw [he0, Fin.val_zero, Nat.choose_eq_zero_of_lt hft_pos, Nat.cast_zero]
    apply hf; dsimp only [c]; split_ifs
    · rfl
    · exact Finset.prod_eq_zero (Finset.mem_univ t) hch0
  · rw [single_prodPow_eq_sum_jenningsB,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → Fin p))]
    have h0 : (∏ t : Fin r, ((e t : ℕ).choose ((0 : Fin r → Fin p) t : ℕ) : F)) •
        jenningsB (F := F) (p := p) g (0 : Fin r → Fin p) = 1 := by simp [jenningsB_zero]
    rw [h0, add_sub_cancel_left]; symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → Fin p))]
    have hc0 : c 0 • jenningsB (F := F) g (0 : Fin r → Fin p) = 0 := by simp [c]
    rw [hc0, zero_add]
    exact Finset.sum_congr rfl fun f hf ↦ by simp [c, Finset.ne_of_mem_erase hf]

private lemma jennings_wordProd_mem_V {F G : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Group G] {N₀ M r : ℕ} {g : Fin r → G} {w : Fin r → ℕ}
    (hN₀_bot : augIdeal F G ^ N₀ = ⊥) (hM1 : 1 ≤ M)
    (hw_pos : ∀ t, 1 ≤ w t) (hw_le_M : ∀ t, w t ≤ M)
    (hgK : ∀ t, g t ∈ Subgroup.restrictedLowerPCentralSeries p G (w t))
    (hbij : Function.Bijective (prodPow (p := p) g))
    (hfilt : ∀ (s : ℕ) (e : Fin r → Fin p),
      prodPow g e ∈ Subgroup.restrictedLowerPCentralSeries p G s ↔ ∀ t, w t < s → e t = 0)
    (hV0 : jenningsV (F := F) (p := p) g w 0 = ⊤) :
    ∀ (s : ℕ) (L : List (Fin r)), s ≤ (L.map w).sum →
      (L.map (jenningsX (F := F) g)).prod ∈ jenningsV (F := F) (p := p) g w s := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let K := Subgroup.restrictedLowerPCentralSeries p G
  let X := jenningsX (F := F) g
  let B := jenningsB (F := F) (p := p) g
  let W := jenningsW (p := p) w
  let V := jenningsV (F := F) (p := p) g w
  let wordProd (L : List (Fin r)) : MonoidAlgebra F G := (L.map X).prod
  let wordWeight (L : List (Fin r)) : ℕ := (L.map w).sum
  have hV_anti : Antitone V := fun _ _ hs ↦
    Submodule.span_mono fun _ ⟨e, he, hEq⟩ ↦ ⟨e, hs.trans he, hEq⟩
  have hwordProd_append : ∀ L₁ L₂ : List (Fin r),
      wordProd (L₁ ++ L₂) = wordProd L₁ * wordProd L₂ := fun _ _ ↦ by
    simp [wordProd, List.map_append, List.prod_append]
  have hwordWeight_append : ∀ L₁ L₂ : List (Fin r),
      wordWeight (L₁ ++ L₂) = wordWeight L₁ + wordWeight L₂ := fun _ _ ↦ by
    simp [wordWeight, List.map_append, List.sum_append]
  have hword_top : ∀ L : List (Fin r), N₀ * M ≤ wordWeight L → wordProd L = 0 := fun L hL ↦ by
    have hle_M : ∀ l : List (Fin r), wordWeight l ≤ l.length * M := fun l ↦ by
      induction l with
      | nil => simp [wordWeight]
      | cons a tail ih =>
        simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons]
        have := hw_le_M a; change w a + wordWeight tail ≤ (tail.length + 1) * M; nlinarith
    have hlen : N₀ ≤ L.length := le_of_mul_le_mul_right (hL.trans (hle_M L)) (by omega)
    have hmem_pow : ∀ l : List (Fin r), wordProd l ∈ augIdeal F G ^ l.length := fun l ↦ by
      induction l with
      | nil =>
        dsimp only [wordProd, List.map_nil, List.prod_nil, List.length_nil]
        rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | cons a as ih =>
        cases as with
        | nil =>
          simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, List.length_singleton, Submodule.pow_one]
          exact single_sub_one_mem_augIdeal (g a)
        | cons b bs =>
          simp only [wordProd, List.map_cons, List.prod_cons, List.length_cons]
          rw [(augIdeal F G).pow_succ' bs.length.succ_ne_zero]
          exact Submodule.mul_mem_mul (single_sub_one_mem_augIdeal (g a)) ih
    have hmem_N₀ : wordProd L ∈ augIdeal F G ^ N₀ :=
      ideal_pow_antitone (augIdeal F G) hlen (hmem_pow L)
    rwa [hN₀_bot, Submodule.mem_bot] at hmem_N₀
  suffices hdown : ∀ d s : ℕ, N₀ * M - s = d →
      ∀ L : List (Fin r), s ≤ wordWeight L → wordProd L ∈ V s from
    fun s L hs ↦ hdown (N₀ * M - s) s rfl L hs
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih_outer =>
    intro s hds
    by_cases htop : N₀ * M ≤ s
    · intro L hs; rw [hword_top L (htop.trans hs)]; exact zero_mem _
    · by_cases hs0 : s = 0
      · subst hs0; intro _ _; rw [show V 0 = ⊤ from hV0]; exact Submodule.mem_top
      · have houter_next : ∀ L' : List (Fin r), s + 1 ≤ wordWeight L' → wordProd L' ∈ V s :=
          fun L' hL' ↦ hV_anti (Nat.le_succ s)
            (ih_outer (N₀ * M - (s + 1)) (by omega) (s + 1) rfl L' hL')
        let rel : List (Fin r) → List (Fin r) → Prop :=
          InvImage (Prod.Lex (· < ·) (· < ·)) fun L ↦ (L.length, invCount L)
        have hwf : WellFounded rel :=
          InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
        intro L; induction L using hwf.induction with
        | h L ih_inner =>
          intro hsL
          have hsplice_mem : ∀ (m : ℕ) (z : G) (L_pre L_suf : List (Fin r)),
              1 ≤ m → z ∈ K m →
              s ≤ wordWeight L_pre + m + wordWeight L_suf →
              (wordWeight L_pre + m + wordWeight L_suf = s →
                L_pre.length + 1 + L_suf.length < L.length) →
              wordProd L_pre * (MonoidAlgebra.single z (1 : F) - 1) * wordProd L_suf ∈ V s := by
            intro m z L_pre L_suf hm_pos hz_mem hwt_base hlen_drop
            obtain ⟨coeff, hcoeff0, hcoeff_wt, hz_exp⟩ :=
              single_sub_one_exp_of_mem_K (F := F) hbij hfilt hz_mem
            rw [hz_exp, Finset.mul_sum, Finset.sum_mul]
            refine sum_mem fun f _ ↦ ?_
            by_cases hcf : coeff f = 0
            · simp [hcf]
            · have hf_ne0 : f ≠ 0 := fun h0 ↦ hcf (h0 ▸ hcoeff0)
              obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, f t₀ ≠ 0 := by
                by_contra hall0; push Not at hall0; exact hf_ne0 (funext hall0)
              have hBf : B f = wordProd (wordOfExp f) := (map_prod_wordOfExp X f).symm
              have hWf : W f = wordWeight (wordOfExp f) := (map_sum_wordOfExp w f).symm
              have hpull : wordProd L_pre * (coeff f • B f) * wordProd L_suf =
                  coeff f • wordProd (L_pre ++ wordOfExp f ++ L_suf) := by
                rw [hBf, Algebra.smul_def, Algebra.smul_def, ← mul_assoc (wordProd L_pre),
                  ← Algebra.commutes (coeff f) (wordProd L_pre)]
                simp [hwordProd_append, mul_assoc]
              rw [hpull]; refine Submodule.smul_mem _ _ ?_
              have hWf_ge : m ≤ W f := by
                have h1 := hcoeff_wt f hcf t₀ ht₀
                have hpos : 1 ≤ (f t₀ : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ ht₀ (Fin.ext h0)
                have hle_sum : (f t₀ : ℕ) * w t₀ ≤ W f := Finset.single_le_sum
                  (f := fun t : Fin r ↦ (f t : ℕ) * w t) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ t₀)
                nlinarith
              have hnew_wt : wordWeight (L_pre ++ wordOfExp f ++ L_suf) =
                  wordWeight L_pre + W f + wordWeight L_suf := by
                simp [hwordWeight_append, hWf, add_assoc]
              by_cases hgt_s : s + 1 ≤ wordWeight L_pre + W f + wordWeight L_suf
              · exact houter_next _ (hnew_wt ▸ hgt_s)
              · have heq_s : wordWeight L_pre + m + wordWeight L_suf = s := by omega
                have hWf_eq : W f = m := by omega
                have hlen_f : (wordOfExp f).length ≤ 1 := by
                  rw [length_wordOfExp]
                  have hmul_le : (∑ t : Fin r, (f t : ℕ)) * m ≤ W f := by
                    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun t _ ↦ ?_
                    by_cases hft : f t = 0
                    · simp [hft]
                    · exact Nat.mul_le_mul_left _ (hcoeff_wt f hcf t hft)
                  nlinarith
                refine ih_inner (L_pre ++ wordOfExp f ++ L_suf) ?_ (by rw [hnew_wt]; omega)
                apply Prod.Lex.left; simp only [List.length_append]
                have := hlen_drop heq_s; omega
          by_cases hgt : s + 1 ≤ wordWeight L
          · exact houter_next L hgt
          · have hws : wordWeight L = s := by omega
            rcases exists_adj_inversion_or_sorted L with ⟨L₁, L₂, u, v, hvu, hL_eq⟩ | hpw
            · let c := ⁅(g u)⁻¹, (g v)⁻¹⁆
              have hc_mem : c ∈ K (w u + w v) :=
                Subgroup.commutator_restrictedLowerPCentralSeries_le hp G (w u) (w v)
                  (Subgroup.commutator_mem_commutator ((K (w u)).inv_mem (hgK u))
                    ((K (w v)).inv_mem (hgK v)))
              have hcomm_X : X u * X v = X v * X u +
                  (1 + X v + X u + X v * X u) * (MonoidAlgebra.single c (1 : F) - 1) := by
                have hgrp : g v * g u * c = g u * g v := by
                  simp [c, commutatorElement_def, mul_assoc]
                have h1 : (1 + X u) * (1 + X v) =
                    (1 + X v) * (1 + X u) * MonoidAlgebra.single c (1 : F) := by
                  simp only [X, jenningsX, add_sub_cancel, MonoidAlgebra.single_mul_single,
                    one_mul, hgrp]
                rw [show MonoidAlgebra.single c (1 : F) =
                    1 + (MonoidAlgebra.single c (1 : F) - 1) by abel] at h1
                have hexpL : (1 + X u) * (1 + X v) = (1 + X u + X v) + X u * X v := by
                  simp only [mul_add, add_mul, mul_one, one_mul]; abel
                have hexpR : (1 + X v) * (1 + X u) *
                    (1 + (MonoidAlgebra.single c (1 : F) - 1)) =
                    (1 + X u + X v) + (X v * X u + (1 + X v + X u + X v * X u) *
                      (MonoidAlgebra.single c (1 : F) - 1)) := by
                  simp only [mul_add, add_mul, mul_one, one_mul, mul_assoc]; abel
                rw [hexpL, hexpR] at h1; exact add_left_cancel h1
              have hL_wt : wordWeight L₁ + (w u + w v) + wordWeight L₂ = s := by
                rw [← hws, hL_eq, hwordWeight_append]
                change (L₁.map w).sum + (w u + w v) + (L₂.map w).sum =
                  (L₁.map w).sum + ((u :: v :: L₂).map w).sum
                simp only [List.map_cons, List.sum_cons]; omega
              have hL_len : L.length = L₁.length + 2 + L₂.length := by
                rw [hL_eq, List.length_append]; simp only [List.length_cons]; omega
              have hswap_mem : wordProd (L₁ ++ v :: u :: L₂) ∈ V s := by
                refine ih_inner (L₁ ++ v :: u :: L₂) ?_ ?_
                · rw [hL_eq]
                  have hlen_eq : (L₁ ++ v :: u :: L₂).length = (L₁ ++ u :: v :: L₂).length := by
                    simp
                  have hinv : invCount (L₁ ++ v :: u :: L₂) < invCount (L₁ ++ u :: v :: L₂) := by
                    have := invCount_swap_adj L₁ L₂ hvu; omega
                  change Prod.Lex (· < ·) (· < ·)
                    ((L₁ ++ v :: u :: L₂).length, invCount (L₁ ++ v :: u :: L₂))
                    ((L₁ ++ u :: v :: L₂).length, invCount (L₁ ++ u :: v :: L₂))
                  rw [hlen_eq]; exact Prod.Lex.right _ hinv
                · change s ≤ ((L₁ ++ v :: u :: L₂).map w).sum
                  rw [List.map_append, List.sum_append, List.map_cons, List.map_cons, List.sum_cons,
                    List.sum_cons]
                  dsimp only [wordWeight] at hL_wt; omega
              have hL_prod : wordProd L = wordProd (L₁ ++ v :: u :: L₂) +
                  ((wordProd (L₁ ++ []) * (MonoidAlgebra.single c 1 - 1) * wordProd L₂) +
                  (wordProd (L₁ ++ [v]) * (MonoidAlgebra.single c 1 - 1) * wordProd L₂) +
                  (wordProd (L₁ ++ [u]) * (MonoidAlgebra.single c 1 - 1) * wordProd L₂) +
                  (wordProd (L₁ ++ [v, u]) * (MonoidAlgebra.single c 1 - 1) * wordProd L₂)) := by
                rw [hL_eq, hwordProd_append, hwordProd_append]
                have hc1 : wordProd (u :: v :: L₂) = (X u * X v) * wordProd L₂ := by
                  simp [wordProd, mul_assoc]
                have hc2 : wordProd (v :: u :: L₂) = (X v * X u) * wordProd L₂ := by
                  simp [wordProd, mul_assoc]
                rw [hc1, hc2, hcomm_X]
                simp only [hwordProd_append, wordProd, List.map_nil, List.prod_nil,
                  List.map_cons, List.prod_cons, mul_add, add_mul, mul_one, one_mul, mul_assoc]
              rw [hL_prod]
              have hm_pos : 1 ≤ w u + w v := by have := hw_pos u; omega
              have hwt_sum : (L₁.map w).sum + (w u + w v) + (L₂.map w).sum = s := hL_wt
              have hsplice_cons : ∀ (a : Fin r) (ms : List (Fin r)),
                  wordProd (L₁ ++ (a :: ms)) * (MonoidAlgebra.single c 1 - 1) *
                    wordProd L₂ ∈ V s := fun a ms ↦
                hsplice_mem (w u + w v) c (L₁ ++ (a :: ms)) L₂ hm_pos hc_mem
                  (by rw [hwordWeight_append]; dsimp only [wordWeight]
                      simp only [List.map_cons, List.sum_cons]; have := hw_pos a; omega)
                  (fun hEq ↦ by
                    rw [hwordWeight_append] at hEq; dsimp only [wordWeight] at hEq
                    simp only [List.map_cons, List.sum_cons] at hEq; have := hw_pos a; omega)
              refine add_mem hswap_mem (add_mem (add_mem (add_mem ?_
                (hsplice_cons v [])) (hsplice_cons u [])) (hsplice_cons v [u]))
              exact hsplice_mem (w u + w v) c (L₁ ++ []) L₂ hm_pos hc_mem
                (by rw [List.append_nil]; exact hwt_sum.ge)
                (fun _ ↦ by simp only [List.append_nil]; rw [hL_len]; omega)
            · by_cases hbig : ∃ u : Fin r, p ≤ L.count u
              · obtain ⟨u, hu_cnt⟩ := hbig
                obtain ⟨L₁, L₂, hL_eq⟩ :=
                  exists_replicate_infix_of_sorted_of_le_count L hpw hu_cnt
                let z := g u ^ p
                have hz_mem : z ∈ K (p * w u) :=
                  Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp (hgK u)
                have hXp : wordProd (List.replicate p u) =
                    MonoidAlgebra.single z (1 : F) - 1 := by
                  dsimp only [wordProd, z]; rw [List.map_replicate, List.prod_replicate]
                  simpa [X, jenningsX] using single_sub_one_pow_char_pow (R := F) p (g u) 1
                have hL_wt : wordWeight L₁ + p * w u + wordWeight L₂ = s := by
                  rw [← hws, hL_eq, hwordWeight_append, hwordWeight_append]
                  simp [wordWeight, smul_eq_mul]
                rw [hL_eq, hwordProd_append, hwordProd_append, hXp]
                exact hsplice_mem (p * w u) z L₁ L₂ (Nat.mul_pos hp.pos (hw_pos u)) hz_mem
                  hL_wt.ge fun _ ↦ by
                    rw [hL_eq]; simp only [List.length_append, List.length_replicate]
                    have := hp.two_le; omega
              · push Not at hbig
                let e : Fin r → Fin p := fun t ↦ ⟨L.count t, hbig t⟩
                have hperm : L.Perm (wordOfExp e) :=
                  List.perm_iff_count.mpr fun u ↦ (count_wordOfExp e u).symm
                have hL_eq : L = wordOfExp e :=
                  hperm.eq_of_pairwise' hpw (pairwise_wordOfExp e)
                have hprod_eq : wordProd L = B e := hL_eq ▸ map_prod_wordOfExp X e
                have hwt_eq : W e = s := by
                  rw [← hws, hL_eq]; exact (map_sum_wordOfExp w e).symm
                exact Submodule.subset_span ⟨e, hwt_eq.ge, hprod_eq⟩

/-- **Jennings–Lazard dimension subgroup theorem** (Zassenhaus filtration form): for a finite
$p$-group $G$, field $F$ of characteristic $p$, and positive integer $n ≥ 1$, the $n$-th
dimension subgroup $D_{n,F}(G)$ equals Zassenhaus's restricted lower $p$-central series
$\Gamma_n(G)$. -/
theorem dimSubgroup_eq_restrictedLowerPCentralSeries {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {n : ℕ} (_hn : 1 ≤ n) :
    dimSubgroup n F G = Subgroup.restrictedLowerPCentralSeries p G n := by
  classical
  refine le_antisymm ?_ (restrictedLowerPCentralSeries_le_dimSubgroup G n)
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite G
  obtain ⟨N₀, _, hN₀_bot⟩ := exists_augIdeal_pow_eq_bot (F := F) hG
  obtain ⟨M, r, g, w, hM1, hw_pos, hw_le_M, _, hgK, hbij, hfilt⟩ := exists_jennings_generators hG
  let K := Subgroup.restrictedLowerPCentralSeries p G
  let X := jenningsX (F := F) g
  let B := jenningsB (F := F) (p := p) g
  let W := jenningsW (p := p) w
  let V := jenningsV (F := F) (p := p) g w
  have hB_zero : B 0 = 1 := jenningsB_zero g
  have hB_span : ⊤ ≤ Submodule.span F (Set.range B) := by
    rintro z -
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add _ _ ha hb => exact add_mem ha hb
    | single x c =>
      obtain ⟨e, rfl⟩ := hbij.surjective x
      have h1 : MonoidAlgebra.single (prodPow g e) (1 : F) ∈ Submodule.span F (Set.range B) := by
        rw [single_prodPow_eq_sum_jenningsB]
        exact sum_mem fun f _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
      have hc : MonoidAlgebra.single (prodPow g e) c =
          c • MonoidAlgebra.single (prodPow g e) (1 : F) := by
        rw [Algebra.smul_def]
        change _ = MonoidAlgebra.single 1 c * MonoidAlgebra.single (prodPow g e) 1
        rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
      rw [hc]; exact Submodule.smul_mem _ _ h1
  have hcard_eq : Fintype.card (Fin r → Fin p) = Module.finrank F (MonoidAlgebra F G) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G F), Fintype.card_of_bijective hbij]
  let bJennings : Module.Basis (Fin r → Fin p) F (MonoidAlgebra F G) :=
    basisOfTopLeSpanOfCardEqFinrank B hB_span hcard_eq
  have hbJennings_apply : ∀ f : Fin r → Fin p, bJennings f = B f := fun f ↦ by simp [bJennings]
  have hV_zero : V 0 = ⊤ := eq_top_iff.mpr (hB_span.trans (Submodule.span_mono fun _ ⟨f, hf⟩ ↦
    ⟨f, Nat.zero_le _, hf.symm⟩))
  have hword_mem_V := jennings_wordProd_mem_V hN₀_bot hM1 hw_pos hw_le_M hgK hbij hfilt hV_zero
  have hmul_V : ∀ {u v : ℕ} {x y : MonoidAlgebra F G},
      x ∈ V u → y ∈ V v → x * y ∈ V (u + v) := by
    intro u v x y hx hy
    induction hx using Submodule.span_induction with
    | mem _ hx_gen =>
      obtain ⟨e₁, he₁, rfl⟩ := hx_gen
      induction hy using Submodule.span_induction with
      | mem _ hy_gen =>
        obtain ⟨e₂, he₂, rfl⟩ := hy_gen
        have hprod : B e₁ * B e₂ = ((wordOfExp e₁ ++ wordOfExp e₂).map X).prod := by
          rw [List.map_append, List.prod_append, map_prod_wordOfExp, map_prod_wordOfExp]; rfl
        rw [hprod]; refine hword_mem_V (u + v) _ ?_
        rw [List.map_append, List.sum_append, map_sum_wordOfExp, map_sum_wordOfExp]
        exact Nat.add_le_add he₁ he₂
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
      | smul c y₁ _ ih₁ =>
        rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes c (B e₁), mul_assoc,
          ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ ih₁
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
    | smul _ _ _ ih₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih₁
  have haug_le_V1 : (augIdeal F G).restrictScalars F ≤ V 1 := by
    intro z hz
    rw [Submodule.restrictScalars_mem, augIdeal_def,
      TauCeti.MonoidAlgebra.ker_augmentation_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem _ hx_gen =>
      obtain ⟨y, rfl⟩ := hx_gen
      have hyK1 : y ∈ K 1 := by
        change y ∈ Subgroup.restrictedLowerPCentralSeries p G 1
        rw [Subgroup.restrictedLowerPCentralSeries_one]; exact Subgroup.mem_top y
      obtain ⟨coeff, hcoeff0, _, hy_exp⟩ := single_sub_one_exp_of_mem_K (F := F) hbij hfilt hyK1
      change MonoidAlgebra.single y (1 : F) - 1 ∈ V 1
      rw [hy_exp]; refine sum_mem fun f _ ↦ ?_
      by_cases hcf : coeff f = 0
      · simp [hcf]
      · have hf_ne0 : f ≠ 0 := fun h0 ↦ hcf (h0 ▸ hcoeff0)
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, f t₀ ≠ 0 := by
          by_contra hall0; push Not at hall0; exact hf_ne0 (funext hall0)
        have hWf1 : 1 ≤ W f := by
          have hpos : 1 ≤ (f t₀ : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ ht₀ (Fin.ext h0)
          have := hw_pos t₀
          have hle_sum : (f t₀ : ℕ) * w t₀ ≤ W f := Finset.single_le_sum
            (f := fun t : Fin r ↦ (f t : ℕ) * w t) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀)
          nlinarith
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hWf1, rfl⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | smul a _ _ ih₁ =>
      simpa [smul_eq_mul] using hmul_V (show a ∈ V 0 by rw [hV_zero]; exact Submodule.mem_top) ih₁
  have hpow_le_V : ∀ m : ℕ, (augIdeal F G ^ m).restrictScalars F ≤ V m := fun m ↦ by
    induction m with
    | zero => rw [hV_zero]; exact le_top
    | succ m ihm =>
      intro z hz
      rw [Submodule.restrictScalars_mem, Submodule.pow_succ] at hz
      exact Submodule.mul_induction_on hz
        (fun _ ha _ hb ↦ hmul_V (ihm ha) (haug_le_V1 hb)) (fun _ _ hu hv ↦ add_mem hu hv)
  have hrepr_zero_of_mem_V : ∀ {s : ℕ} {z : MonoidAlgebra F G}, z ∈ V s →
      ∀ f : Fin r → Fin p, W f < s → bJennings.repr z f = 0 := by
    intro s z hz f hf_lt
    induction hz using Submodule.span_induction with
    | mem _ hx_gen =>
      obtain ⟨e, he, rfl⟩ := hx_gen
      change bJennings.repr (B e) f = 0
      rw [← hbJennings_apply e, bJennings.repr_self, Finsupp.single_apply]
      have hne : e ≠ f := fun hEq ↦ by
        subst hEq; change W e < s at hf_lt; change s ≤ W e at he; omega
      simp [hne]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul _ _ _ ih₁ => simp [ih₁]
  intro x hx
  have hx_Vn : MonoidAlgebra.single x (1 : F) - 1 ∈ V n := hpow_le_V n (mem_dimSubgroup_iff.mp hx)
  obtain ⟨e, rfl⟩ := hbij.surjective x
  refine (hfilt n e).mpr fun k hwk ↦ ?_
  let fk : Fin r → Fin p := Pi.single k ⟨1, hp.one_lt⟩
  have hfk_ne0 : fk ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 k; simp [fk] at h1
  have hW_fk : W fk = w k := by
    dsimp only [W, jenningsW, fk]; rw [Finset.sum_eq_single k]
    · simp
    · intro t _ htk; simp [Pi.single_eq_of_ne htk]
    · simp
  have hcoord0 := hrepr_zero_of_mem_V hx_Vn fk (hW_fk.trans_lt hwk)
  have hsub_sum : MonoidAlgebra.single (prodPow g e) (1 : F) - 1 =
      ∑ f ∈ Finset.univ.erase (0 : Fin r → Fin p),
        (∏ t : Fin r, ((e t : ℕ).choose (f t : ℕ) : F)) • bJennings f := by
    rw [single_prodPow_eq_sum_jenningsB,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → Fin p))]
    have h0 : (∏ t : Fin r, ((e t : ℕ).choose ((0 : Fin r → Fin p) t : ℕ) : F)) • B 0 = 1 := by
      simp [hB_zero]
    rw [h0, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [hbJennings_apply]
  have hcoord_eq : bJennings.repr (MonoidAlgebra.single (prodPow g e) (1 : F) - 1) fk =
      ((e k : ℕ) : F) := by
    let projFk : MonoidAlgebra F G →ₗ[F] F := (Finsupp.lapply fk).comp bJennings.repr.toLinearMap
    change projFk (MonoidAlgebra.single (prodPow g e) (1 : F) - 1) = _
    rw [hsub_sum, map_sum, Finset.sum_eq_single fk]
    · dsimp only [projFk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, bJennings.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, Finset.prod_eq_single k]
      · simp [fk]
      · intro t _ htk; simp [fk, Pi.single_eq_of_ne htk]
      · simp
    · intro f _ hffk
      dsimp only [projFk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, bJennings.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hffk), smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hfk_ne0, Finset.mem_univ fk⟩) hnot
  rw [hcoord_eq] at hcoord0
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff F p (e k : ℕ)).mp hcoord0)
    (e k).isLt)

/-- **Jennings–Lazard dimension subgroup formula**: for a finite $p$-group $G$, field $F$ of
characteristic $p$, and positive integer $n ≥ 1$,
$D_{n,F}(G) = \bigsqcup_{i ≥ 1,\; i p^j ≥ n} \mho_j(p, \gamma_i(G))$. -/
theorem dimSubgroup_eq_iSup_lowerCentralSeries_agemo {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {n : ℕ} (hn : 1 ≤ n) :
    dimSubgroup n F G =
      ⨆ (i : ℕ) (_ : 1 ≤ i) (j : ℕ) (_ : n ≤ i * p ^ j),
        ((⊤ : Subgroup G).lowerCentralSeries (i - 1)).agemo p j := by
  rw [dimSubgroup_eq_restrictedLowerPCentralSeries hG hn,
    restrictedLowerPCentralSeries_eq_iSup_agemo (Fact.out : p.Prime) G n]

/-- Identification $D_{2,F}(G) = \Phi(G)$ for a finite $p$-group $G$ and field $F$ of
characteristic $p$. -/
theorem dimSubgroup_two_eq_frattini {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    dimSubgroup 2 F G = frattini G := by
  have hp : p.Prime := Fact.out
  rw [dimSubgroup_eq_iSup_lowerCentralSeries_agemo hG (by decide : 1 ≤ 2),
    hG.frattini_eq_top_agemo_sup_commutator]
  apply le_antisymm
  · refine iSup_le fun i ↦ iSup_le fun _ ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
    cases j with
    | zero =>
      have hi2 : 2 ≤ i := by simpa using hij
      rw [Subgroup.agemo_zero_right]
      have hle : (⊤ : Subgroup G).lowerCentralSeries (i - 1) ≤
          (⊤ : Subgroup G).lowerCentralSeries 1 :=
        Subgroup.lowerCentralSeries_antitone ⊤ (by omega)
      have hlcs1 : (⊤ : Subgroup G).lowerCentralSeries 1 = commutator G := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
          _root_.commutator_def]
      exact (hle.trans_eq hlcs1).trans le_sup_right
    | succ j =>
      exact ((Subgroup.agemo_mono le_top).trans
        (Subgroup.agemo_le_agemo_of_le (by omega : 1 ≤ j + 1))).trans le_sup_left
  · refine sup_le ?_ ?_
    · have h2p : 2 ≤ 1 * p ^ 1 := by simpa using hp.two_le
      rw [show (⊤ : Subgroup G) = (⊤ : Subgroup G).lowerCentralSeries (1 - 1) by simp]
      exact le_iSup_of_le 1 (le_iSup_of_le le_rfl (le_iSup_of_le 1 (le_iSup_of_le h2p le_rfl)))
    · have h22 : 2 ≤ 2 * p ^ 0 := by simp
      have hcomm : commutator G = ((⊤ : Subgroup G).lowerCentralSeries (2 - 1)).agemo p 0 := by
        change commutator G = ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 0
        rw [Subgroup.agemo_zero_right, Subgroup.lowerCentralSeries_succ,
          Subgroup.lowerCentralSeries_zero, _root_.commutator_def]
      rw [hcomm]
      exact le_iSup_of_le 2 (le_iSup_of_le (by decide) (le_iSup_of_le 0
        (le_iSup_of_le h22 le_rfl)))

/-- Commutative group structure on the Frattini quotient $G/\Phi(G)$ of a finite $p$-group $G$. -/
@[expose, instance_reducible]
def quotientFrattiniCommGroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) : CommGroup (G ⧸ frattini G) :=
  have := hG.isMulCommutative_quotient_frattini
  open scoped IsMulCommutative in inferInstance

/-- $(\mathbb{Z}/p\mathbb{Z})$-vector space structure on $\mathrm{Additive}(G/\Phi(G))$ for a
finite $p$-group $G$. -/
@[expose, instance_reducible]
def additiveQuotientFrattiniModule {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) :
    let _ := quotientFrattiniCommGroup hG
    Module (ZMod p) (Additive (G ⧸ frattini G)) :=
  let _ := quotientFrattiniCommGroup hG
  AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hG.quotient_frattini_pow_eq_one, ofMul_one]

private noncomputable def augSquareToTensorRaw {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    MonoidAlgebra F G →ₗ[F] TensorProduct (ZMod p) F (Additive (G ⧸ frattini G)) :=
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  (Finsupp.lsum F fun g : G ↦
    LinearMap.toSpanSingleton F (TensorProduct (ZMod p) F (Additive (G ⧸ frattini G)))
      ((1 : F) ⊗ₜ[ZMod p] Additive.ofMul (QuotientGroup.mk g : G ⧸ frattini G))).comp
    (MonoidAlgebra.coeffLinearEquiv F).toLinearMap

private lemma augSquareToTensorRaw_single {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (g : G) (c : F) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    augSquareToTensorRaw hG (MonoidAlgebra.single g c) =
      c ⊗ₜ[ZMod p] Additive.ofMul (QuotientGroup.mk g : G ⧸ frattini G) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  change (Finsupp.lsum F _) (Finsupp.single g c) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private lemma augSquareToTensorRaw_sq {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    (((augIdeal F G ^ 2).restrictScalars F).comap ((augIdeal F G).restrictScalars F).subtype) ≤
      LinearMap.ker ((augSquareToTensorRaw (F := F) hG).comp
        ((augIdeal F G).restrictScalars F).subtype) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  intro _ _ _ x hx
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
  generalize hx_val : (x : MonoidAlgebra F G) = z
  have hz : z ∈ augIdeal F G ^ 2 := hx_val ▸ hx
  rw [Submodule.pow_succ, Submodule.pow_one] at hz
  refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero])
  have ha_sum := sub_algebraMap_augmentation_eq_sum a
  have hb_sum := sub_algebraMap_augmentation_eq_sum b
  rw [mem_augIdeal_iff.mp ha, map_zero, sub_zero] at ha_sum
  rw [mem_augIdeal_iff.mp hb, map_zero, sub_zero] at hb_sum
  rw [ha_sum, hb_sum, Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun g₁ _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun g₂ _ ↦ ?_
  have hterm : (algebraMap F (MonoidAlgebra F G) (a.coeff g₁) * (MonoidAlgebra.single g₁ 1 - 1)) *
      (algebraMap F (MonoidAlgebra F G) (b.coeff g₂) * (MonoidAlgebra.single g₂ 1 - 1)) =
      (a.coeff g₁ * b.coeff g₂) •
        (MonoidAlgebra.single (g₁ * g₂) (1 : F) - MonoidAlgebra.single g₁ 1 -
          MonoidAlgebra.single g₂ 1 + MonoidAlgebra.single 1 1) := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [sub_mul, one_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.one_def]; abel
  rw [hterm, LinearMap.map_smul, map_add, map_sub, map_sub,
    augSquareToTensorRaw_single, augSquareToTensorRaw_single, augSquareToTensorRaw_single,
    augSquareToTensorRaw_single, QuotientGroup.mk_mul, QuotientGroup.mk_one, ofMul_mul,
    ofMul_one, TensorProduct.tmul_add, TensorProduct.tmul_zero]
  simp only [add_sub_cancel_left, sub_self, add_zero, smul_zero]

private noncomputable def augSquareToTensor {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    augSquareQuot F G →ₗ[F] TensorProduct (ZMod p) F (Additive (G ⧸ frattini G)) :=
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  Submodule.liftQ _ ((augSquareToTensorRaw (F := F) hG).comp
    ((augIdeal F G).restrictScalars F).subtype) (augSquareToTensorRaw_sq (F := F) hG)

private lemma augSquareToTensor_augSquareClass {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (g : G) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    augSquareToTensor hG (augSquareClass g) =
      (1 : F) ⊗ₜ[ZMod p] Additive.ofMul (QuotientGroup.mk g : G ⧸ frattini G) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  dsimp only
  let x : (augIdeal F G).restrictScalars F :=
    ⟨MonoidAlgebra.single g (1 : F) - 1, single_sub_one_mem_augIdeal g⟩
  have hmk : mkAugSquareQuot F G x = Submodule.Quotient.mk x := rfl
  have happ : augSquareToTensor hG (Submodule.Quotient.mk x) =
      ((augSquareToTensorRaw (F := F) hG).comp ((augIdeal F G).restrictScalars F).subtype) x :=
    Submodule.liftQ_apply _ _ x
  rw [augSquareClass_def, show ⟨MonoidAlgebra.single g (1 : F) - 1,
      single_sub_one_mem_augIdeal g⟩ = x from rfl,
    hmk, happ, LinearMap.comp_apply, Submodule.coe_subtype]
  change augSquareToTensorRaw hG (MonoidAlgebra.single g (1 : F) - 1) = _
  rw [MonoidAlgebra.one_def, map_sub, augSquareToTensorRaw_single, augSquareToTensorRaw_single,
    QuotientGroup.mk_one, ofMul_one, TensorProduct.tmul_zero, sub_zero]

/-- Canonical $F$-linear isomorphism
$\Delta(FG)/\Delta(FG)^2 \simeq_{\mathrm{lin}} F \otimes_{\mathbb{Z}/p\mathbb{Z}} G/\Phi(G)$ for a
finite $p$-group $G$ and field $F$ of characteristic $p$. -/
noncomputable def augSquareQuot_linearEquiv_tensor_quotient_frattini {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    augSquareQuot F G ≃ₗ[F] TensorProduct (ZMod p) F (Additive (G ⧸ frattini G)) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  let fwd := augSquareToTensor (F := F) hG
  let clsMulHom : G →* Multiplicative (augSquareQuot F G) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (augSquareClass (F := F) g)
      map_one' := by rw [augSquareClass_one, ofAdd_zero]
      map_mul' := fun g h ↦ by rw [augSquareClass_mul, ofAdd_add] }
  have hker_frat : frattini G ≤ clsMulHom.ker := by
    rw [← dimSubgroup_two_eq_frattini (F := F) hG]; intro g hg; rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (augSquareClass (F := F) g) = 1
    rw [ofAdd_eq_one, augSquareClass_def, mkAugSquareQuot_eq_zero_iff]
    exact mem_dimSubgroup_iff.mp hg
  let quotAddHom : Additive (G ⧸ frattini G) →+ augSquareQuot F G :=
    (QuotientGroup.lift (frattini G) clsMulHom hker_frat).toAdditive
  let _ : Module (ZMod p) (augSquareQuot F G) :=
    Module.compHom (augSquareQuot F G) (algebraMap (ZMod p) F)
  let _ : IsScalarTower (ZMod p) F (augSquareQuot F G) := ZMod.instIsScalarTower p F _
  let quotZModLin : Additive (G ⧸ frattini G) →ₗ[ZMod p] augSquareQuot F G :=
    quotAddHom.toZModLinearMap p
  let bil : F →ₗ[F] Additive (G ⧸ frattini G) →ₗ[ZMod p] augSquareQuot F G :=
    { toFun := fun c ↦
        { toFun := fun q ↦ c • quotZModLin q
          map_add' := fun q₁ q₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun z q ↦ by rw [RingHom.id_apply, quotZModLin.map_smul, smul_comm z c] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ add_smul c₁ c₂ _
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ mul_smul c₁ c₂ _ }
  let inv : TensorProduct (ZMod p) F (Additive (G ⧸ frattini G)) →ₗ[F] augSquareQuot F G :=
    TensorProduct.AlgebraTensorModule.lift bil
  have hinv_tmul : ∀ (c : F) (g : G),
      inv (c ⊗ₜ[ZMod p] Additive.ofMul (QuotientGroup.mk g : G ⧸ frattini G)) =
        c • augSquareClass (F := F) g := fun c g ↦ by
    change TensorProduct.AlgebraTensorModule.lift bil (c ⊗ₜ[ZMod p] _) = _
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
  have hleft : inv.comp fwd = LinearMap.id := by
    have hspan := span_augSquareClass_of_closure_eq_top (F := F) (G := G) (s := Set.univ) (by simp)
    rw [Set.image_univ] at hspan; refine LinearMap.ext fun x ↦ ?_
    have hx : x ∈ Submodule.span F (Set.range (augSquareClass (F := F) (G := G))) :=
      hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨g, rfl⟩ := hy
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd,
        augSquareToTensor_augSquareClass (F := F) hG g, hinv_tmul, one_smul]
    | zero => simp
    | add _ _ _ _ hu hv =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hu hv ⊢; rw [hu, hv]
    | smul _ _ _ hu =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.map_smul] at hu ⊢; rw [hu]
  have hright : fwd.comp inv = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun c q ↦ ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.toMul
    rw [show q = Additive.ofMul (QuotientGroup.mk g) by rw [hg, ofMul_toMul]]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hinv_tmul, LinearMap.map_smul, fwd,
      augSquareToTensor_augSquareClass (F := F) hG g, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  exact LinearEquiv.ofLinearMap fwd inv hright hleft

@[simp]
theorem augSquareQuot_linearEquiv_tensor_quotient_frattini_augSquareClass {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (g : G) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
    let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
    augSquareQuot_linearEquiv_tensor_quotient_frattini (F := F) hG (augSquareClass g) =
      (1 : F) ⊗ₜ[ZMod p] Additive.ofMul (QuotientGroup.mk g : G ⧸ frattini G) :=
  augSquareToTensor_augSquareClass (F := F) hG g

/-- Any minimal generating family $g_1, \dots, g_\ell$ of a finite $p$-group $G$ maps to an
$F$-basis $g_1 - 1, \dots, g_\ell - 1$ of $\Delta(FG)/\Delta(FG)^2$ over any field $F$ of
characteristic $p$. -/
noncomputable def augSquareQuotBasis {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {ℓ : ℕ} {g : Fin ℓ → G}
    (hinj : Function.Injective g)
    (hmin : Minimal (fun s : Set G ↦ Subgroup.closure s = ⊤) (Set.range g)) :
    Module.Basis (Fin ℓ) F (augSquareQuot F G) := by
  classical
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : CommGroup (G ⧸ frattini G) := quotientFrattiniCommGroup hG
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := additiveQuotientFrattiniModule hG
  let S : Finset G := Finset.univ.image g
  have hS_coe : (S : Set G) = Set.range g := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hS_min : Minimal (fun T : Finset G ↦ Subgroup.closure (T : Set G) = ⊤) S := by
    refine ⟨show Subgroup.closure (S : Set G) = ⊤ by rw [hS_coe]; exact hmin.prop,
      fun T hTcl hTS ↦ ?_⟩
    have hTS_set : (T : Set G) ⊆ Set.range g := hS_coe ▸ Finset.coe_subset.mpr hTS
    have heq_set : (T : Set G) = (S : Set G) := (hmin.eq_of_le hTcl hTS_set).trans hS_coe.symm
    exact (Finset.coe_inj.mp heq_set).symm.le
  have hℓ_eq : ℓ = Group.rank G := by
    have hcard : S.card = ℓ := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [← hcard, hG.card_eq_rank_of_minimal_closure_eq_top hS_min]
  let eQ := (hG.nonempty_quotient_frattini_mulEquiv).some
  let eAdd : Additive (G ⧸ frattini G) ≃+ (Fin (Group.rank G) → ZMod p) :=
    (MulEquiv.toAdditive eQ).trans (AddEquiv.additiveMultiplicative _)
  let eZMod : Additive (G ⧸ frattini G) ≃ₗ[ZMod p] (Fin (Group.rank G) → ZMod p) :=
    eAdd.toLinearEquiv (ZMod.map_smul eAdd)
  let bQ : Module.Basis (Fin (Group.rank G)) (ZMod p) (Additive (G ⧸ frattini G)) :=
    (Pi.basisFun (ZMod p) (Fin (Group.rank G))).map eZMod.symm
  let bAug : Module.Basis (Fin (Group.rank G)) F (augSquareQuot F G) :=
    (bQ.baseChange F).map (augSquareQuot_linearEquiv_tensor_quotient_frattini (F := F) hG).symm
  have _ : Module.Finite F (augSquareQuot F G) := Module.Finite.of_basis bAug
  have hfinrank : Fintype.card (Fin ℓ) = Module.finrank F (augSquareQuot F G) := by
    rw [Fintype.card_fin, Module.finrank_eq_card_basis bAug, Fintype.card_fin, hℓ_eq]
  have hspan : ⊤ ≤ Submodule.span F (Set.range fun i : Fin ℓ ↦ augSquareClass (F := F) (g i)) := by
    have h1 := span_augSquareClass_of_closure_eq_top (F := F) hmin.prop
    rw [← Set.range_comp] at h1; exact h1.ge
  exact basisOfTopLeSpanOfCardEqFinrank (fun i : Fin ℓ ↦ augSquareClass (F := F) (g i)) hspan
    hfinrank

@[simp]
theorem augSquareQuotBasis_apply {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {ℓ : ℕ} {g : Fin ℓ → G}
    (hinj : Function.Injective g)
    (hmin : Minimal (fun s : Set G ↦ Subgroup.closure s = ⊤) (Set.range g)) (i : Fin ℓ) :
    augSquareQuotBasis (F := F) hG hinj hmin i = augSquareClass (F := F) (g i) := by
  simp [augSquareQuotBasis]

end JenningsTheory

end Papers.arxiv_2508_14169
