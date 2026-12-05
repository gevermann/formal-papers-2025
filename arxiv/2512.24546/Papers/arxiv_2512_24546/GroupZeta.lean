module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.Order.Cover
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Nilpotent
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Group Zeta Functions, Coprime Product Multiplicativity, and Lattice Isomorphisms

This module formalizes the subgroup-order counting function $a_n(G)$ and the group zeta function
$\zeta_G(s) = \sum_{n=1}^{\infty} a_n(G) n^{-s}$ of a finite group $G$, together with their
Dirichlet-series uniqueness criterion, multiplicative decomposition over direct products of
coprime-order finite groups (Hironaka 2017), and invariance under subgroup-lattice isomorphisms for
finite $p$-groups, following Nogata (`arXiv:2512.24546`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24546.subgroupOrderCount`: the number $a_n(G) = \#\{H \le G \mid |H| = n\}$
  of subgroups of order $n$ in a finite group $G$.
* `Papers.arxiv_2512_24546.groupZeta`: the group zeta function
  $\zeta_G(s) = \sum_{n=1}^{\infty} a_n(G) n^{-s}$ defined via `LSeries`.
* `Papers.arxiv_2512_24546.groupZeta_eq_sum`: finite divisor sum representation
  $\zeta_G(s) = \sum_{n \mid |G|} a_n(G) / n^s$.
* `Papers.arxiv_2512_24546.groupZeta_eq_iff`,
  `Papers.arxiv_2512_24546.groupZeta_pgroup_eq_iff`: Dirichlet-series uniqueness criteria showing
  $\zeta_{G_1} = \zeta_{G_2}$ iff $a_n(G_1) = a_n(G_2)$ for all $n \ge 1$ (and iff
  $a_{p^t}(G_1) = a_{p^t}(G_2)$ for all $t \le \ell$ when $|G_1| = |G_2| = p^\ell$).
* `Papers.arxiv_2512_24546.subgroupOrderCount_prod_of_coprime`,
  `Papers.arxiv_2512_24546.groupZeta_prod_of_coprime`,
  `Papers.arxiv_2512_24546.groupZeta_prod_right_eq_of_not_dvd`,
  `Papers.arxiv_2512_24546.isEmpty_mulEquiv_prod_right_of_not_dvd`: coprime direct-product
  multiplicativity $\zeta_{G \times H}(s) = \zeta_G(s)\,\zeta_H(s)$ and preservation of
  isospectral non-isomorphic $p$-group pairs under direct products with $p'$-order groups.
* `Papers.arxiv_2512_24546.subgroup_covBy_iff_natCard_eq_mul`,
  `Papers.arxiv_2512_24546.natCard_map_eq_of_subgroupLatticeIso`,
  `Papers.arxiv_2512_24546.groupZeta_eq_of_subgroupLatticeIso`: cover-index characterization in
  finite $p$-groups and invariance of $\zeta_G$ under subgroup-lattice isomorphisms.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Definition 2.1:
    `subgroupOrderCount` ($a_n(G)$), `groupZeta` ($\zeta_G(s)$).
  * Section 3, Fact 3.8 (`\label{fac:coprime-product-multiplicativity}`, citing Hironaka 2017):
    `subgroupOrderCount_prod_of_coprime`, `groupZeta_prod_of_coprime`,
    `groupZeta_prod_right_eq_of_not_dvd`, `isEmpty_mulEquiv_prod_right_of_not_dvd`.
  * Section 3, Lemma 3.10:
    `subgroup_covBy_iff_natCard_eq_mul`, `natCard_map_eq_of_subgroupLatticeIso`,
    `groupZeta_eq_of_subgroupLatticeIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Subgroup Order Counts and Group Zeta Functions (Definition 2.1) -/

/-- The number $a_n(G) = \#\{H \in S(G) \mid |H| = n\}$ of subgroups of order `n` in a finite
group `G`. -/
noncomputable def subgroupOrderCount (G : Type*) [Group G] (n : ℕ) : ℕ :=
  {H : Subgroup G | Nat.card H = n}.ncard

/-- Unfolding equation for `subgroupOrderCount`. -/
theorem subgroupOrderCount_def (G : Type*) [Group G] (n : ℕ) :
    subgroupOrderCount G n = {H : Subgroup G | Nat.card H = n}.ncard :=
  rfl

/-- A finite group has no subgroups of order `0`. -/
@[simp, grind =]
theorem subgroupOrderCount_zero (G : Type*) [Group G] [Finite G] :
    subgroupOrderCount G 0 = 0 := by
  have hempty : {H : Subgroup G | Nat.card H = 0} = ∅ := by
    ext H
    simp [Nat.card_pos.ne']
  simp [subgroupOrderCount_def, hempty]

/-- Every group has a unique subgroup of order `1`, namely the trivial subgroup `⊥`. -/
@[simp, grind =]
theorem subgroupOrderCount_one (G : Type*) [Group G] :
    subgroupOrderCount G 1 = 1 := by
  have hsing : {H : Subgroup G | Nat.card H = 1} = {(⊥ : Subgroup G)} := by
    ext H
    simp [Subgroup.card_eq_one]
  rw [subgroupOrderCount_def, hsing, Set.ncard_singleton]

/-- By Lagrange's theorem, `subgroupOrderCount G n = 0` whenever `n` does not divide `|G|`. -/
theorem subgroupOrderCount_eq_zero_of_not_dvd {G : Type*} [Group G] {n : ℕ}
    (hn : ¬ n ∣ Nat.card G) :
    subgroupOrderCount G n = 0 := by
  have hempty : {H : Subgroup G | Nat.card H = n} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hn H.card_subgroup_dvd_card
  simp [subgroupOrderCount_def, hempty]

/-- Isomorphic groups have the same number of subgroups of every order `n`. -/
theorem subgroupOrderCount_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (n : ℕ) :
    subgroupOrderCount G₁ n = subgroupOrderCount G₂ n := by
  simp only [subgroupOrderCount_def]
  refine Set.ncard_congr (fun H _ ↦ H.map e.toMonoidHom) ?_ ?_ ?_
  · intro H hH
    rw [Set.mem_ofPred_eq] at hH ⊢
    exact (Nat.card_congr (H.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm.trans hH
  · intro H₁ _ H₂ _ hmap
    exact Subgroup.map_injective e.injective hmap
  · intro K hK
    refine ⟨K.comap e.toMonoidHom, ?_, Subgroup.map_comap_eq_self_of_surjective e.surjective K⟩
    rw [Set.mem_ofPred_eq] at hK ⊢
    have hmap : (K.comap e.toMonoidHom).map e.toMonoidHom = K :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective K
    have hcard : Nat.card ((K.comap e.toMonoidHom).map e.toMonoidHom) =
        Nat.card (K.comap e.toMonoidHom) :=
      (Nat.card_congr
        ((K.comap e.toMonoidHom).equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm
    rw [← hcard, hmap, hK]

/-- The group zeta function $\zeta_G(s) = \sum_{n=1}^\infty a_n(G) n^{-s}$ of a group `G`,
defined as the Dirichlet `LSeries` of `n ↦ subgroupOrderCount G n`. -/
noncomputable def groupZeta (G : Type*) [Group G] (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ ↦ (subgroupOrderCount G n : ℂ)) s

/-- Unfolding equation for `groupZeta`. -/
theorem groupZeta_def (G : Type*) [Group G] (s : ℂ) :
    groupZeta G s = LSeries (fun n : ℕ ↦ (subgroupOrderCount G n : ℂ)) s :=
  rfl

/-- Since `a_n(G) = 0` for `n ∤ |G|`, the group zeta function is a finite sum over the positive
divisors of `|G|`. -/
theorem groupZeta_eq_sum (G : Type*) [Group G] [Finite G] (s : ℂ) :
    groupZeta G s =
      ∑ n ∈ (Nat.card G).divisors, (subgroupOrderCount G n : ℂ) / (n : ℂ) ^ s := by
  rw [groupZeta_def, LSeries]
  rw [tsum_eq_sum (s := (Nat.card G).divisors)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact LSeries.term_of_ne_zero (Nat.pos_of_mem_divisors hn).ne' _ s
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact LSeries.term_zero _ s
    · have hndvd : ¬ n ∣ Nat.card G := by
        intro hdvd
        exact hn (Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩)
      simp [LSeries.term_of_ne_zero hn0, subgroupOrderCount_eq_zero_of_not_dvd hndvd]

/-- Because `n ↦ a_n(G)` has finite support, its L-series converges everywhere, so its abscissa
of absolute convergence is `⊥`. -/
theorem abscissaOfAbsConv_subgroupOrderCount_eq_bot (G : Type*) [Group G] [Finite G] :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (subgroupOrderCount G n : ℂ)) = ⊥ := by
  rw [eq_bot_iff]
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x _ ↦ ?_
  refine summable_of_ne_finset_zero (s := (Nat.card G).divisors) fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · exact LSeries.term_zero _ (x : ℂ)
  · have hndvd : ¬ n ∣ Nat.card G := fun hdvd ↦
      hn (Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩)
    simp [LSeries.term_of_ne_zero hn0, subgroupOrderCount_eq_zero_of_not_dvd hndvd]

/-- Two finite groups have the same group zeta function if and only if they have the same number
of subgroups of every positive order `n ≥ 1`. -/
theorem groupZeta_eq_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] :
    groupZeta G₁ = groupZeta G₂ ↔
      ∀ n ≥ 1, subgroupOrderCount G₁ n = subgroupOrderCount G₂ n := by
  have hconv₁ :
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (subgroupOrderCount G₁ n : ℂ)) < ⊤ := by
    simp [abscissaOfAbsConv_subgroupOrderCount_eq_bot]
  have hconv₂ :
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (subgroupOrderCount G₂ n : ℂ)) < ⊤ := by
    simp [abscissaOfAbsConv_subgroupOrderCount_eq_bot]
  change LSeries _ = LSeries _ ↔ _
  rw [LSeries_eq_iff_of_abscissaOfAbsConv_lt_top hconv₁ hconv₂]
  constructor
  · intro h n hn
    exact Nat.cast_injective (h n (Nat.one_le_iff_ne_zero.mp hn))
  · intro h n hn
    exact congrArg Nat.cast (h n (Nat.one_le_iff_ne_zero.mpr hn))

/-- Isomorphic groups have identical group zeta functions. -/
theorem groupZeta_eq_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    groupZeta G₁ = groupZeta G₂ := by
  funext s
  simp only [groupZeta_def, subgroupOrderCount_congr e]

/-- Two finite `p`-groups of order `p ^ ℓ` have the same group zeta function if and only if they
have the same number of subgroups of order `p ^ t` for every `0 ≤ t ≤ ℓ`. -/
theorem groupZeta_pgroup_eq_iff {p ℓ : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : Nat.card G₁ = p ^ ℓ) (hG₂ : Nat.card G₂ = p ^ ℓ) :
    groupZeta G₁ = groupZeta G₂ ↔
      ∀ t ≤ ℓ, subgroupOrderCount G₁ (p ^ t) = subgroupOrderCount G₂ (p ^ t) := by
  rw [groupZeta_eq_iff]
  constructor
  · intro h t _
    exact h (p ^ t) (Nat.one_le_pow t p hp.pos)
  · intro h n _
    by_cases hdvd : n ∣ p ^ ℓ
    · obtain ⟨t, ht, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact h t ht
    · have h1 : subgroupOrderCount G₁ n = 0 :=
        subgroupOrderCount_eq_zero_of_not_dvd (hG₁ ▸ hdvd)
      have h2 : subgroupOrderCount G₂ n = 0 :=
        subgroupOrderCount_eq_zero_of_not_dvd (hG₂ ▸ hdvd)
      rw [h1, h2]

/-! ### 2. Multiplicativity over Coprime Direct Products (Fact 3.8, Hironaka 2017) -/

private theorem subgroup_eq_prod_of_coprime {G H : Type*} [Group G] [Group H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (K : Subgroup (G × H)) :
    K = (K.map (MonoidHom.fst G H)).prod (K.map (MonoidHom.snd G H)) := by
  refine le_antisymm (Subgroup.le_prod_iff.mpr ⟨le_rfl, le_rfl⟩) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change x ∈ K.map (MonoidHom.fst G H) at hx
  change y ∈ K.map (MonoidHom.snd G H) at hy
  rw [Subgroup.mem_map] at hx hy
  obtain ⟨⟨x₁, y'⟩, hxy', rfl⟩ := hx
  obtain ⟨⟨x', y₁⟩, hx'y, rfl⟩ := hy
  have hxb : (x₁ ^ Nat.card H, (1 : H)) ∈ K := by
    have hp : (x₁, y') ^ Nat.card H ∈ K := K.pow_mem hxy' (Nat.card H)
    simpa [Prod.pow_mk, pow_card_eq_one] using hp
  have hya : ((1 : G), y₁ ^ Nat.card G) ∈ K := by
    have hp : (x', y₁) ^ Nat.card G ∈ K := K.pow_mem hx'y (Nat.card G)
    simpa [Prod.pow_mk, pow_card_eq_one] using hp
  have hxord : Nat.Coprime (Nat.card (Subgroup.zpowers x₁)) (Nat.card H) := by
    rw [Nat.card_zpowers]
    exact hcop.coprime_dvd_left (orderOf_dvd_natCard x₁)
  obtain ⟨⟨z, hz⟩, hpowx⟩ := (powCoprime hxord).surjective ⟨x₁, Subgroup.mem_zpowers x₁⟩
  obtain ⟨u, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hexpx : (x₁ ^ Nat.card H) ^ u = x₁ := by
    have h1 : (x₁ ^ u) ^ (Nat.card H : ℤ) = x₁ := by
      simpa using Subtype.ext_iff.mp hpowx
    rwa [← zpow_mul, mul_comm u (Nat.card H : ℤ), zpow_mul, zpow_natCast] at h1
  have hx1 : (x₁, (1 : H)) ∈ K := by
    have hpow : (x₁ ^ Nat.card H, (1 : H)) ^ u ∈ K := K.zpow_mem hxb u
    have heq : (x₁ ^ Nat.card H, (1 : H)) ^ u = (x₁, (1 : H)) :=
      Prod.ext (by simp [hexpx]) (by simp)
    rwa [heq] at hpow
  have hyord : Nat.Coprime (Nat.card (Subgroup.zpowers y₁)) (Nat.card G) := by
    rw [Nat.card_zpowers]
    exact hcop.symm.coprime_dvd_left (orderOf_dvd_natCard y₁)
  obtain ⟨⟨w, hw⟩, hpowy⟩ := (powCoprime hyord).surjective ⟨y₁, Subgroup.mem_zpowers y₁⟩
  obtain ⟨v, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have hexpy : (y₁ ^ Nat.card G) ^ v = y₁ := by
    have h1 : (y₁ ^ v) ^ (Nat.card G : ℤ) = y₁ := by
      simpa using Subtype.ext_iff.mp hpowy
    rwa [← zpow_mul, mul_comm v (Nat.card G : ℤ), zpow_mul, zpow_natCast] at h1
  have hy1 : ((1 : G), y₁) ∈ K := by
    have hpow : ((1 : G), y₁ ^ Nat.card G) ^ v ∈ K := K.zpow_mem hya v
    have heq : ((1 : G), y₁ ^ Nat.card G) ^ v = ((1 : G), y₁) :=
      Prod.ext (by simp) (by simp [hexpy])
    rwa [heq] at hpow
  have hmul : (x₁, (1 : H)) * ((1 : G), y₁) ∈ K := K.mul_mem hx1 hy1
  simpa using hmul

private theorem subgroup_prod_injective {G H : Type*} [Group G] [Group H]
    {K₁ L₁ : Subgroup G} {K₂ L₂ : Subgroup H}
    (h : K₁.prod K₂ = L₁.prod L₂) :
    K₁ = L₁ ∧ K₂ = L₂ := by
  constructor
  · ext x
    have hx : (x, (1 : H)) ∈ K₁.prod K₂ ↔ (x, (1 : H)) ∈ L₁.prod L₂ := by rw [h]
    simpa [Subgroup.mem_prod] using hx
  · ext y
    have hy : ((1 : G), y) ∈ K₁.prod K₂ ↔ ((1 : G), y) ∈ L₁.prod L₂ := by rw [h]
    simpa [Subgroup.mem_prod] using hy

private theorem natCard_subgroup_prod {G H : Type*} [Group G] [Group H]
    (K₁ : Subgroup G) (K₂ : Subgroup H) :
    Nat.card (K₁.prod K₂) = Nat.card K₁ * Nat.card K₂ := by
  rw [Nat.card_congr (K₁.prodEquiv K₂).toEquiv, Nat.card_prod]

/-- When `|G|` and `|H|` are coprime, every subgroup of `G × H` decomposes uniquely as `K₁.prod K₂`
with `K₁ ≤ G` and `K₂ ≤ H`, so `a_n(G × H)` is the Dirichlet convolution of `a_•(G)` and
`a_•(H)`. -/
theorem subgroupOrderCount_prod_of_coprime {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (n : ℕ) :
    subgroupOrderCount (G × H) n =
      ∑ p ∈ n.divisorsAntidiagonal, subgroupOrderCount G p.1 * subgroupOrderCount H p.2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hset : {K : Subgroup (G × H) | Nat.card K = n} =
        ⋃ p ∈ n.divisorsAntidiagonal,
          (fun q : Subgroup G × Subgroup H ↦ q.1.prod q.2) ''
            ({K₁ : Subgroup G | Nat.card K₁ = p.1} ×ˢ
              {K₂ : Subgroup H | Nat.card K₂ = p.2}) := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod,
        Nat.mem_divisorsAntidiagonal, Prod.exists]
      constructor
      · intro hK
        refine ⟨Nat.card (K.map (MonoidHom.fst G H)),
          Nat.card (K.map (MonoidHom.snd G H)), ⟨?_, hn⟩,
          K.map (MonoidHom.fst G H), K.map (MonoidHom.snd G H), ⟨rfl, rfl⟩, ?_⟩
        · rw [← natCard_subgroup_prod, ← subgroup_eq_prod_of_coprime hcop K, hK]
        · exact (subgroup_eq_prod_of_coprime hcop K).symm
      · rintro ⟨a, b, ⟨hab, _⟩, K₁, K₂, ⟨h1, h2⟩, rfl⟩
        rw [natCard_subgroup_prod, h1, h2, hab]
    have hdisj : (n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
        fun p ↦ (fun q : Subgroup G × Subgroup H ↦ q.1.prod q.2) ''
          ({K₁ : Subgroup G | Nat.card K₁ = p.1} ×ˢ
            {K₂ : Subgroup H | Nat.card K₂ = p.2}) := by
      intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩ ⟨⟨L₁, L₂⟩, ⟨hL₁, hL₂⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := subgroup_prod_injective heq
      apply hpq
      ext <;> simp_all
    rw [subgroupOrderCount_def, hset]
    simp_rw [← Finset.mem_coe]
    rw [n.divisorsAntidiagonal.finite_toSet.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
      finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Set.ncard_image_of_injective _ (fun q₁ q₂ hq ↦ by
      obtain ⟨h1, h2⟩ := subgroup_prod_injective hq
      exact Prod.ext h1 h2), Set.ncard_prod]
    rfl

/-- For finite groups `G` and `H` of coprime order, $\zeta_{G \times H}(s) = \zeta_G(s)\,\zeta_H(s)$
(Fact 3.8, Hironaka 2017). -/
theorem groupZeta_prod_of_coprime {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (s : ℂ) :
    groupZeta (G × H) s = groupZeta G s * groupZeta H s := by
  let f : ℕ → ℂ := fun n ↦ (subgroupOrderCount G n : ℂ)
  let g : ℕ → ℂ := fun n ↦ (subgroupOrderCount H n : ℂ)
  have hconv : (fun n : ℕ ↦ (subgroupOrderCount (G × H) n : ℂ)) =
      LSeries.convolution f g := by
    ext n
    rw [LSeries.convolution_def, subgroupOrderCount_prod_of_coprime hcop]
    push_cast
    rfl
  have hf : LSeriesSummable f s := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [abscissaOfAbsConv_subgroupOrderCount_eq_bot]
    exact EReal.bot_lt_coe s.re
  have hg : LSeriesSummable g s := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [abscissaOfAbsConv_subgroupOrderCount_eq_bot]
    exact EReal.bot_lt_coe s.re
  rw [groupZeta_def, hconv, LSeries_convolution' hf hg]
  rfl

/-- If `G` is a finite `p`-group and `p ∤ |P'|`, then `|G|` and `|P'|` are coprime. -/
theorem coprime_card_of_isPGroup_of_not_dvd {p : ℕ} (hp : p.Prime)
    {G P' : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hpP' : ¬ p ∣ Nat.card P') :
    Nat.Coprime (Nat.card G) (Nat.card P') := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  rw [hk]
  exact (hp.coprime_iff_not_dvd.mpr hpP').pow_left k

/-- If `G` and `G'` are finite `p`-groups with `groupZeta G = groupZeta G'` and `P'` is a finite
group with `p ∤ |P'|`, then `groupZeta (G × P') = groupZeta (G' × P')` (Fact 3.8). -/
theorem groupZeta_prod_right_eq_of_not_dvd {p : ℕ} (hp : p.Prime)
    {G G' P' : Type*} [Group G] [Finite G] [Group G'] [Finite G'] [Group P'] [Finite P']
    (hG : IsPGroup p G) (hG' : IsPGroup p G') (hpP' : ¬ p ∣ Nat.card P')
    (hzeta : groupZeta G = groupZeta G') :
    groupZeta (G × P') = groupZeta (G' × P') := by
  have hcop : Nat.Coprime (Nat.card G) (Nat.card P') :=
    coprime_card_of_isPGroup_of_not_dvd hp hG hpP'
  have hcop' : Nat.Coprime (Nat.card G') (Nat.card P') :=
    coprime_card_of_isPGroup_of_not_dvd hp hG' hpP'
  ext s
  rw [groupZeta_prod_of_coprime hcop, groupZeta_prod_of_coprime hcop', hzeta]

private theorem snd_apply_inl_eq_one_of_isPGroup {p : ℕ} (hp : p.Prime)
    {G G' P' : Type*} [Group G] [Group G'] [Group P']
    (hG : IsPGroup p G) (hpP' : ¬ p ∣ Nat.card P')
    (φ : G × P' →* G' × P') (g : G) :
    (φ (g, 1)).2 = 1 := by
  obtain ⟨k, hk⟩ := hG g
  have hpow : (φ (g, 1)).2 ^ p ^ k = 1 := by
    have h1 : φ ((g, (1 : P')) ^ p ^ k) = (φ (g, 1)) ^ p ^ k := φ.map_pow (g, 1) (p ^ k)
    have h2 : ((g, (1 : P')) ^ p ^ k) = 1 := by
      simp [Prod.pow_mk, hk]
    rw [h2, φ.map_one] at h1
    simpa [Prod.pow_mk] using congrArg Prod.snd h1.symm
  have hdvd₁ : orderOf (φ (g, 1)).2 ∣ p ^ k := orderOf_dvd_of_pow_eq_one hpow
  have hdvd₂ : orderOf (φ (g, 1)).2 ∣ Nat.card P' := orderOf_dvd_natCard (φ (g, 1)).2
  have hcop : Nat.Coprime (p ^ k) (Nat.card P') :=
    (hp.coprime_iff_not_dvd.mpr hpP').pow_left k
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd₁ hdvd₂)

private def mulEquivLeftOfProdMulEquiv {p : ℕ} (hp : p.Prime)
    {G G' P' : Type*} [Group G] [Group G'] [Group P']
    (hG : IsPGroup p G) (hG' : IsPGroup p G') (hpP' : ¬ p ∣ Nat.card P')
    (φ : G × P' ≃* G' × P') :
    G ≃* G' where
  toFun g := (φ (g, 1)).1
  invFun g' := (φ.symm (g', 1)).1
  left_inv g := by
    dsimp only
    have hsnd : (φ (g, 1)).2 = 1 :=
      snd_apply_inl_eq_one_of_isPGroup hp hG hpP' φ.toMonoidHom g
    have hpair : ((φ (g, 1)).1, (1 : P')) = φ (g, 1) := by
      ext <;> simp [hsnd]
    rw [hpair, φ.symm_apply_apply]
  right_inv g' := by
    dsimp only
    have hsnd : (φ.symm (g', 1)).2 = 1 :=
      snd_apply_inl_eq_one_of_isPGroup hp hG' hpP' φ.symm.toMonoidHom g'
    have hpair : ((φ.symm (g', 1)).1, (1 : P')) = φ.symm (g', 1) := by
      ext <;> simp [hsnd]
    rw [hpair, φ.apply_symm_apply]
  map_mul' g₁ g₂ := by
    have hmul : (g₁ * g₂, (1 : P')) = (g₁, 1) * (g₂, 1) := by
      ext <;> simp
    rw [hmul, φ.map_mul, Prod.fst_mul]

/-- If `G` and `G'` are non-isomorphic `p`-groups and `P'` is a group with
`p ∤ |P'|`, then `G × P'` and `G' × P'` are also non-isomorphic (Fact 3.8). -/
theorem isEmpty_mulEquiv_prod_right_of_not_dvd {p : ℕ} (hp : p.Prime)
    {G G' P' : Type*} [Group G] [Group G'] [Group P']
    (hG : IsPGroup p G) (hG' : IsPGroup p G') (hpP' : ¬ p ∣ Nat.card P')
    (hne : IsEmpty (G ≃* G')) :
    IsEmpty (G × P' ≃* G' × P') :=
  ⟨fun φ ↦ hne.false (mulEquivLeftOfProdMulEquiv hp hG hG' hpP' φ)⟩

/-! ### 3. Subgroup Lattice Isomorphisms of Finite $p$-Groups (Lemma 3.10) -/

private theorem covBy_iff_isCoatom_subgroupOf {G : Type*} [Group G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    H ⋖ K ↔ IsCoatom (H.subgroupOf K) := by
  rw [covBy_iff_lt_and_eq_or_eq]
  change _ ↔ H.subgroupOf K ≠ ⊤ ∧ ∀ M : Subgroup K, H.subgroupOf K < M → M = ⊤
  constructor
  · rintro ⟨hlt, hmax⟩
    refine ⟨?_, ?_⟩
    · intro htop
      rw [Subgroup.subgroupOf_eq_top] at htop
      exact not_le_of_gt hlt htop
    · intro M hM
      have hHM : H ≤ M.map K.subtype := by
        intro x hx
        exact Subgroup.mem_map.mpr ⟨⟨x, hHK hx⟩, le_of_lt hM hx, rfl⟩
      have hMK : M.map K.subtype ≤ K := Subgroup.map_subtype_le M
      rcases hmax (M.map K.subtype) hHM hMK with heq | heq
      · exfalso
        have hMeq : M = H.subgroupOf K := by
          ext ⟨x, hxK⟩
          simp only [Subgroup.mem_subgroupOf]
          constructor
          · intro hxM
            have : x ∈ M.map K.subtype := Subgroup.mem_map.mpr ⟨⟨x, hxK⟩, hxM, rfl⟩
            rwa [heq] at this
          · intro hxH
            have : x ∈ M.map K.subtype := heq ▸ hxH
            obtain ⟨⟨y, hyK⟩, hyM, rfl⟩ := Subgroup.mem_map.mp this
            exact hyM
        exact hM.ne' hMeq
      · ext ⟨x, hxK⟩
        simp only [Subgroup.mem_top, iff_true]
        have hxmap : x ∈ M.map K.subtype := by
          rw [heq]
          exact hxK
        obtain ⟨⟨y, hyK⟩, hyM, rfl⟩ := Subgroup.mem_map.mp hxmap
        exact hyM
  · rintro ⟨hne, hmax⟩
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne hHK fun heq ↦ hne ?_
      rw [Subgroup.subgroupOf_eq_top, heq]
    · intro L hHL hLK
      have hsub : H.subgroupOf K ≤ L.subgroupOf K := fun x hx ↦ hHL hx
      rcases eq_or_lt_of_le hsub with heq | hlt
      · left
        ext x
        constructor
        · intro hxL
          have : (⟨x, hLK hxL⟩ : K) ∈ L.subgroupOf K := hxL
          rw [← heq] at this
          exact this
        · exact fun hxH ↦ hHL hxH
      · right
        have htop : L.subgroupOf K = ⊤ := hmax (L.subgroupOf K) hlt
        rw [Subgroup.subgroupOf_eq_top] at htop
        exact le_antisymm hLK htop

/-- In a finite `p`-group `G`, for subgroups `H ≤ K ≤ G`, `K` covers `H` in the subgroup lattice
`Subgroup G` if and only if `[K : H] = p`, i.e., `Nat.card K = p * Nat.card H`. -/
theorem subgroup_covBy_iff_natCard_eq_mul {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {H K : Subgroup G} (hHK : H ≤ K) :
    H ⋖ K ↔ Nat.card K = p * Nat.card H := by
  have : Fact p.Prime := ⟨hp⟩
  have hK : IsPGroup p K := hG.to_subgroup K
  have : Group.IsNilpotent K := hK.isNilpotent
  rw [covBy_iff_isCoatom_subgroupOf hHK, hK.isCoatom_iff_index_eq_prime]
  have hcardH : Nat.card (H.subgroupOf K) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv
  have hlag : (H.subgroupOf K).index * Nat.card H = Nat.card K := by
    rw [← hcardH]
    exact (H.subgroupOf K).index_mul_card
  rw [← hlag]
  exact (mul_left_inj' (Nat.card_pos (α := H)).ne').symm

/-- Any order isomorphism `Φ : Subgroup G₁ ≃o Subgroup G₂` between the subgroup lattices of finite
`p`-groups preserves subgroup orders: `Nat.card (Φ H) = Nat.card H` for every `H : Subgroup G₁`. -/
theorem natCard_map_eq_of_subgroupLatticeIso {p : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : IsPGroup p G₁) (hG₂ : IsPGroup p G₂)
    (Φ : Subgroup G₁ ≃o Subgroup G₂) (H : Subgroup G₁) :
    Nat.card (Φ H) = Nat.card H := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card H = n := ⟨Nat.card H, rfl⟩
  induction n using Nat.strongRecOn generalizing H with
  | ind n ih =>
    subst hn
    by_cases hH : H = ⊥
    · subst hH
      rw [Φ.map_bot]
      simp
    · classical
      have : Fintype (Subgroup G₁) := Fintype.ofFinite (Subgroup G₁)
      let S : Finset (Subgroup G₁) := Finset.univ.filter (· < H)
      have hS : S.Nonempty :=
        ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hH⟩⟩
      obtain ⟨K, hKS, hKmax⟩ := Finset.exists_maximal hS
      have hKH : K < H := (Finset.mem_filter.mp hKS).2
      have hcov : K ⋖ H := by
        refine covBy_iff_lt_and_eq_or_eq.mpr ⟨hKH, fun L hKL hLH ↦ ?_⟩
        rcases eq_or_lt_of_le hLH with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl
            (le_antisymm (hKmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hKL) hKL)
      have hcardH : Nat.card H = p * Nat.card K :=
        (subgroup_covBy_iff_natCard_eq_mul hp hG₁ hcov.le).mp hcov
      have hltcard : Nat.card K < Nat.card H := by
        rw [hcardH]
        exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
      have ihK : Nat.card (Φ K) = Nat.card K := ih (Nat.card K) hltcard K rfl
      have hcovΦ : Φ K ⋖ Φ H := (apply_covBy_apply_iff Φ).mpr hcov
      have hcardΦH : Nat.card (Φ H) = p * Nat.card (Φ K) :=
        (subgroup_covBy_iff_natCard_eq_mul hp hG₂ hcovΦ.le).mp hcovΦ
      rw [hcardΦH, ihK, hcardH]

/-- Two finite `p`-groups of the same order with isomorphic subgroup lattices have the same group
zeta function (Lemma 3.10). -/
theorem groupZeta_eq_of_subgroupLatticeIso {p : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : IsPGroup p G₁) (hG₂ : IsPGroup p G₂)
    (hcard : Nat.card G₁ = Nat.card G₂)
    (hiso : Nonempty (Subgroup G₁ ≃o Subgroup G₂)) :
    groupZeta G₁ = groupZeta G₂ := by
  obtain ⟨Φ⟩ := hiso
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ℓ, hℓ₁⟩ := hG₁.exists_card_eq
  have hℓ₂ : Nat.card G₂ = p ^ ℓ := hcard.symm.trans hℓ₁
  refine (groupZeta_pgroup_eq_iff hp hℓ₁ hℓ₂).mpr fun t _ ↦ ?_
  simp only [subgroupOrderCount_def]
  refine Set.ncard_congr (fun H _ ↦ Φ H) ?_ ?_ ?_
  · intro H hH
    rw [Set.mem_ofPred_eq] at hH ⊢
    rw [natCard_map_eq_of_subgroupLatticeIso hp hG₁ hG₂ Φ H, hH]
  · intro H₁ _ H₂ _ hΦ
    exact Φ.injective hΦ
  · intro K hK
    refine ⟨Φ.symm K, ?_, Φ.apply_symm_apply K⟩
    rw [Set.mem_ofPred_eq] at hK ⊢
    have h := natCard_map_eq_of_subgroupLatticeIso hp hG₁ hG₂ Φ (Φ.symm K)
    rw [Φ.apply_symm_apply, hK] at h
    exact h.symm

end Papers.arxiv_2512_24546
