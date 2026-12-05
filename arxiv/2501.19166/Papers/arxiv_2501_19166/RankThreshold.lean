module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19166.CyclicLowerBound

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4 General Rank Threshold, Theorem 4.11, and Corollary 4.12

This module formalizes Theorem 4.11 and Corollary 4.12 of Igor Rystsov, *"Černý type automata
and rank conjecture"* (`arXiv:2501.19166`, `paper.md`).

- **Theorem 4.11 (Part 1)** (`cernyType_monoidRank_eq_index`): unconditionally,
  `monoidRank (cernyTypeMonoid f G) = cernyIndex hf hG = |G : ⟨y⟩|`.
- **Master Coset-Lifting Lemma** (`cernyType_rankThresholdOf_le_of_coset_collapse`): for any
  generating set `X` of `M = ⟨{f} ∪ G⟩` and any `w ∈ M` collapsing a single coset class to a
  singleton, `rankThresholdOf X M ≤ r * genLength X w + r.choose 2`.
- **Theorem 4.11 (Repaired general bound & exact bound under local-merge or `q = 2`)**:
  Because Eq. (29) (`paper.md:414`) inside the paper's proof of Theorem 4.11 is refuted in
  `ProductAndCounterexamples.lean` (`disproof_eq29`), we establish:
  - `cernyType_monoidRankThreshold_le_repaired`: unconditionally,
    `monoidRankThreshold M ≤ r * ((q - 2) * n + 1) + r.choose 2 = (n - r)^2 - r.choose 2`.
  - `cernyType_monoidRankThreshold_le_of_order_two`: unconditionally for `q = 2`,
    `monoidRankThreshold M ≤ (n - r)^2 / r + r.choose 2`.
  - `cernyType_rankThresholdOf_le_of_local_merge`: whenever `X` admits a single-coset collapsing
    word of length `≤ (q - 1)^2`, `rankThresholdOf X M ≤ (n - r)^2 / r + r.choose 2`.
- **Corollary 4.12** (`cernyType_satisfies_rankConjecture`): unconditionally, every Černý type
  monoid `M` satisfies the Rank Conjecture `monoidRankThreshold M ≤ (|S| - monoidRank M)^2`.

## Main definitions

- `cernyClass`, `cernyBaseClass`: equivalence classes of `cernyEquiv hf hG` and the base class
  `S₁ = ⟨y⟩ • e_f`.

## Main results

- `cernyOrder_mul_cernyIndex` (Eq. (26)): `q * r = n`.
- `cernyType_monoidRank_eq_index` (Theorem 4.11, Part 1): `rk(M) = |G : ⟨y⟩|`.
- `cernyType_monoidRankThreshold_le_repaired`: unconditional repaired bound.
- `cernyType_monoidRankThreshold_le_of_order_two` and `cernyType_rankThresholdOf_le_of_local_merge`:
  Theorem 4.11's sharper bound `(n - r)^2 / r + C_r^2`.
- `cernyType_satisfies_rankConjecture` (Corollary 4.12): Rank Conjecture for Černý type monoids.
- `cernyFunction_le_rankConjecture` and `cernyBounds_diff_eq`: `C_r(n) ≤ (n - r)^2` and the
  difference identity `paper.md:521`.
-/

public section

namespace Papers.arxiv_2501_19166

section CosetOrbitAndQuotient

variable {S : Type*}

/-- Image under a product in `Function.End S` is iterated image. -/
theorem end_mul_image (a b : Function.End S) (U : Set S) :
    (a * b) '' U = a '' (b '' U) := by
  ext s
  change (∃ t ∈ U, (a * b) t = s) ↔ ∃ u ∈ b '' U, a u = s
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨b t, ⟨t, ht, rfl⟩, end_mul_apply a b t⟩
  · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, end_mul_apply a b t⟩

/-- Image of a singleton under `a : Function.End S`. -/
theorem end_image_singleton (a : Function.End S) (x : S) :
    a '' {x} = {a x} := by
  ext s
  change (∃ t ∈ ({x} : Set S), a t = s) ↔ s = a x
  simp [eq_comm]

/-- The equivalence class of a coset `c` under `cernyEquiv hf hG`. -/
noncomputable def cernyClass {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) (c : Quotient (cernyEquiv hf hG)) :
    Set S :=
  { s : S | Quotient.mk (cernyEquiv hf hG) s = c }

/-- The base coset class `S₁ = ⟨y⟩ • e_f` of `cernyEquiv hf hG`. -/
noncomputable def cernyBaseClass {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) : Set S :=
  cernyClass hf hG (Quotient.mk (cernyEquiv hf hG) (excludedState hf))

theorem mem_cernyClass_iff {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {c : Quotient (cernyEquiv hf hG)} {s : S} :
    s ∈ cernyClass hf hG c ↔ Quotient.mk (cernyEquiv hf hG) s = c := by rfl

theorem cernyBaseClass_eq_orbit [Finite S] {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernyBaseClass hf hG =
      { s : S | ∃ i < orderOf (cernyGen hf hG),
        ((cernyGen hf hG) ^ i) (duplicateState hf) = s } := by
  set y := cernyGen hf hG
  set q := orderOf y
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  ext s
  change Quotient.mk (cernyEquiv hf hG) s = Quotient.mk (cernyEquiv hf hG) (excludedState hf) ↔ _
  rw [Quotient.eq]
  constructor
  · intro hr
    have hsym := (cernyEquiv hf hG).symm hr
    rcases (cernyEquiv_r_iff hf hG).1 hsym with ⟨g, hg, h, hh, hge, hgs⟩
    have hg1 : g = 1 := hG.eq_of_apply_eq hg G.one_mem (by simpa using hge)
    subst hg1
    rw [one_mul] at hgs
    rw [cernySubgroup_eq] at hh
    rcases Subgroup.mem_zpowers_iff.1 hh with ⟨m, rfl⟩
    let j : ℕ := ((m - 1) % (q : ℤ)).toNat
    have hj_lt : j < q := by
      have h1 : 0 ≤ (m - 1) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : (m - 1) % (q : ℤ) < q := Int.emod_lt_of_pos _ (by omega)
      omega
    have hjz : (j : ℤ) = (m - 1) % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hpow : y ^ (m - 1) = y ^ j := by
      rw [← zpow_natCast, hjz, zpow_mod_orderOf]
    refine ⟨j, hj_lt, ?_⟩
    rw [← hgs, ← cernyGen_apply_excludedState hf hG, ← Equiv.Perm.mul_apply, ← hpow,
      show y ^ (m - 1) * y = y ^ m by rw [← zpow_add_one y (m - 1), sub_add_cancel]]
  · rintro ⟨i, hi, rfl⟩
    apply (cernyEquiv hf hG).symm
    change (cernyEquiv hf hG).r (excludedState hf) ((y ^ i) (duplicateState hf))
    rw [cernyEquiv_r_iff]
    refine ⟨1, G.one_mem, y ^ (i + 1), ?_, rfl, ?_⟩
    · rw [cernySubgroup_eq]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers y) (i + 1)
    · rw [one_mul, pow_succ, Equiv.Perm.mul_apply, cernyGen_apply_excludedState hf hG]

/-- **Eq. (26)** (`paper.md:392`): `q * r = n`, where `q = |⟨y⟩| = orderOf y` and
`r = |G : ⟨y⟩|`. -/
theorem cernyOrder_mul_cernyIndex {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    orderOf (cernyGen hf hG) * cernyIndex hf hG = Nat.card S := by
  have : Nonempty S := ⟨excludedState hf⟩
  have hcard_H : Nat.card (cernySubgroup hf hG) = orderOf (cernyGen hf hG) := by
    rw [cernySubgroup_eq, Nat.card_zpowers]
  have hcard_sub : Nat.card ((cernySubgroup hf hG).subgroupOf G) = orderOf (cernyGen hf hG) := by
    rw [← hcard_H]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (cernySubgroup_le hf hG))
  have hmul := Subgroup.card_mul_index ((cernySubgroup hf hG).subgroupOf G)
  rw [hcard_sub, ← cernyIndex_eq hf hG, hG.card_eq] at hmul
  exact hmul

/-- **Eq. (27)** (`paper.md:399`): Every transformation `w ∈ cernyTypeMonoid f G` induces a
bijection on the quotient `Quotient (cernyEquiv hf hG)` of coset classes. -/
theorem quotientHom_cernyEquiv_bijective {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (w : cernyTypeMonoid f G) :
    Function.Bijective
      (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG) (cernyEquiv_isCongruence hf hG) w) := by
  rcases w with ⟨w, hw⟩
  rw [cernyTypeMonoid_eq] at hw
  have hbi : ∀ v
      (hv : v ∈ Submonoid.closure ({f} ∪ (permGroupToSubmonoid G : Set (Function.End S)))),
      Function.Bijective (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
        (cernyEquiv_isCongruence hf hG) ⟨v, by rwa [cernyTypeMonoid_eq]⟩) := by
    intro v hv
    refine Submonoid.closure_induction
      (motive := fun v hv ↦ Function.Bijective
        (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
          (cernyEquiv_isCongruence hf hG) ⟨v, by rwa [cernyTypeMonoid_eq]⟩))
      ?_ ?_ ?_ hv
    · intro x hx
      rcases hx with hxf | hxG
      · rw [Set.mem_singleton_iff] at hxf
        subst x
        have hid : (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
            (cernyEquiv_isCongruence hf hG) ⟨f, mem_cernyTypeMonoid_self f G⟩ :
            Quotient (cernyEquiv hf hG) → Quotient (cernyEquiv hf hG)) = id := by
          funext c
          refine Quotient.inductionOn c fun s ↦ ?_
          rw [quotientHom_apply]
          exact Quotient.sound (cernyEquiv_apply_simpleIdempotent hf hG s)
        rw [hid]
        exact Function.bijective_id
      · rcases mem_permGroupToSubmonoid_iff.1 hxG with ⟨g, hg, rfl⟩
        have hleft : Function.LeftInverse
            (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
              (cernyEquiv_isCongruence hf hG)
              ⟨permToEndHom g⁻¹, permToEndHom_mem_cernyTypeMonoid f (G.inv_mem hg)⟩)
            (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
              (cernyEquiv_isCongruence hf hG)
              ⟨permToEndHom g, permToEndHom_mem_cernyTypeMonoid f hg⟩) := by
          intro c
          refine Quotient.inductionOn c fun s ↦ ?_
          rw [quotientHom_apply, quotientHom_apply]
          dsimp only
          rw [permToEndHom_apply, permToEndHom_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        have hright : Function.RightInverse
            (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
              (cernyEquiv_isCongruence hf hG)
              ⟨permToEndHom g⁻¹, permToEndHom_mem_cernyTypeMonoid f (G.inv_mem hg)⟩)
            (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
              (cernyEquiv_isCongruence hf hG)
              ⟨permToEndHom g, permToEndHom_mem_cernyTypeMonoid f hg⟩) := by
          intro c
          refine Quotient.inductionOn c fun s ↦ ?_
          rw [quotientHom_apply, quotientHom_apply]
          dsimp only
          rw [permToEndHom_apply, permToEndHom_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        exact ⟨hleft.injective, hright.surjective⟩
    · have hid : (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
          (cernyEquiv_isCongruence hf hG) ⟨1, (cernyTypeMonoid f G).one_mem⟩ :
          Quotient (cernyEquiv hf hG) → Quotient (cernyEquiv hf hG)) = id := by
        funext c
        refine Quotient.inductionOn c fun s ↦ ?_
        exact quotientHom_apply (cernyEquiv_isCongruence hf hG)
          ⟨1, (cernyTypeMonoid f G).one_mem⟩ s
      rw [hid]
      exact Function.bijective_id
    · intro a b ha hb iha ihb
      have hcomp : (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
          (cernyEquiv_isCongruence hf hG) ⟨a * b, by
            rw [cernyTypeMonoid_eq]; exact (Submonoid.closure _).mul_mem ha hb⟩ :
          Quotient (cernyEquiv hf hG) → Quotient (cernyEquiv hf hG)) =
          (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
            (cernyEquiv_isCongruence hf hG) ⟨a, by rwa [cernyTypeMonoid_eq]⟩) ∘
          (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
            (cernyEquiv_isCongruence hf hG) ⟨b, by rwa [cernyTypeMonoid_eq]⟩) :=
        map_mul (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
          (cernyEquiv_isCongruence hf hG))
          ⟨a, by rwa [cernyTypeMonoid_eq]⟩ ⟨b, by rwa [cernyTypeMonoid_eq]⟩
      rw [hcomp]
      exact iha.comp ihb
  exact hbi w hw

/-- Image of a coset class `cernyClass hf hG c` under `w ∈ M` lies inside the quotient-mapped
class `cernyClass hf hG (φ w c)`. -/
theorem image_cernyClass_subset {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {w : Function.End S} (hw : w ∈ cernyTypeMonoid f G) (c : Quotient (cernyEquiv hf hG)) :
    w '' cernyClass hf hG c ⊆
      cernyClass hf hG (quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG)
        (cernyEquiv_isCongruence hf hG) ⟨w, hw⟩ c) := by
  rintro t ⟨s, hs, rfl⟩
  rw [mem_cernyClass_iff] at hs ⊢
  rw [← hs, quotientHom_apply]

/-- Every coset class `cernyClass hf hG c` is nonempty. -/
theorem cernyClass_nonempty {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) (c : Quotient (cernyEquiv hf hG)) :
    (cernyClass hf hG c).Nonempty := by
  refine Quotient.inductionOn c fun s ↦ ⟨s, rfl⟩

/-- BFS coset-distance ball bound (Eqs. (28) and (31), `paper.md:405–427`): for any generating
set `Y ⊆ permGroupToSubmonoid G` of `G` and any target coset class `c₀`, the set of coset classes
reachable to `c₀` by a permutation in `G` of `Y`-length at most `t` has cardinality at least
`min (t + 1) (cernyIndex hf hG)`. -/
theorem cernyCoset_ball_ncard_ge [Finite S] {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    {Y : Set (Function.End S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)))
    (hYgen : Submonoid.closure Y = permGroupToSubmonoid G)
    (c₀ : Quotient (cernyEquiv hf hG)) (t : ℕ) :
    min (t + 1) (cernyIndex hf hG) ≤
      { c : Quotient (cernyEquiv hf hG) |
        ∃ p, ∃ hp : p ∈ G, genLength Y (permToEndHom p) ≤ t ∧
          quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG) (cernyEquiv_isCongruence hf hG)
            ⟨permToEndHom p, permToEndHom_mem_cernyTypeMonoid f hp⟩ c = c₀ }.ncard := by
  set φ := quotientHom (cernyTypeMonoid f G) (cernyEquiv hf hG) (cernyEquiv_isCongruence hf hG)
  let B : ℕ → Set (Quotient (cernyEquiv hf hG)) := fun k ↦
    { c | ∃ p, ∃ hp : p ∈ G, genLength Y (permToEndHom p) ≤ k ∧
      φ ⟨permToEndHom p, permToEndHom_mem_cernyTypeMonoid f hp⟩ c = c₀ }
  change min (t + 1) (cernyIndex hf hG) ≤ (B t).ncard
  have hcard_Q : Nat.card (Quotient (cernyEquiv hf hG)) = cernyIndex hf hG := by
    rw [← equivRank_eq_card_quotient, equivRank_cernyEquiv hf hG]
  have hB_mono : ∀ k, B k ⊆ B (k + 1) := by
    rintro k c ⟨p, hp, hlen, hmap⟩
    exact ⟨p, hp, by omega, hmap⟩
  induction t with
  | zero =>
    have hc₀ : c₀ ∈ B 0 := by
      refine ⟨1, G.one_mem, ?_, ?_⟩
      · rw [map_one, genLength_one]
      · refine Quotient.inductionOn c₀ fun s ↦ ?_
        rw [quotientHom_apply]
        dsimp only
        rw [map_one]
        rfl
    have hpos : 1 ≤ (B 0).ncard := by
      have := (Set.ncard_pos (s := B 0) (Set.toFinite _)).2 ⟨c₀, hc₀⟩
      omega
    exact (Nat.min_le_left 1 _).trans hpos
  | succ t ih =>
    by_cases hfull : (B t).ncard ≥ cernyIndex hf hG
    · have hle : (B t).ncard ≤ (B (t + 1)).ncard :=
        Set.ncard_le_ncard (hB_mono t) (Set.toFinite _)
      exact (Nat.min_le_right _ _).trans (hfull.trans hle)
    · have hne_univ : B t ≠ Set.univ := by
        intro huniv
        have : (B t).ncard = cernyIndex hf hG := by
          rw [huniv, Set.ncard_univ, hcard_Q]
        omega
      have hex_out : ∃ c, c ∉ B t := by
        by_contra hall
        push Not at hall
        exact hne_univ (Set.eq_univ_iff_forall.2 hall)
      rcases hex_out with ⟨c_start, hc_start⟩
      rcases cernyClass_nonempty hf hG c_start with ⟨s_start, hs_start⟩
      rcases cernyClass_nonempty hf hG c₀ with ⟨s₀, hs₀⟩
      rcases hG.transitive s_start s₀ with ⟨g, hg, hgs⟩
      have hg_cl : permToEndHom g ∈ Submonoid.closure Y :=
        hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hg
      rcases mem_closure_iff_exists_list_prod.1 hg_cl with ⟨l, hlY, hlprod⟩
      have hcross : ∀ (l : List (Function.End S)), (∀ x ∈ l, x ∈ Y) →
          ∀ (p : Equiv.Perm S) (hp : p ∈ G), l.prod = permToEndHom p →
          ∀ c, c ∉ B t →
          φ ⟨permToEndHom p, permToEndHom_mem_cernyTypeMonoid f hp⟩ c ∈ B t →
          ∃ c_new, c_new ∉ B t ∧ c_new ∈ B (t + 1) := by
        intro l
        induction l with
        | nil =>
          intro _ p hp hprod c hnot hin
          have hp1 : p = 1 := permToEndHom_injective (by simpa using hprod.symm)
          subst hp1
          have hmap_id :
              φ ⟨permToEndHom 1, permToEndHom_mem_cernyTypeMonoid f G.one_mem⟩ c = c := by
            refine Quotient.inductionOn c fun s ↦ ?_
            rw [quotientHom_apply]
            dsimp only
            rw [map_one]
            rfl
          rw [hmap_id] at hin
          exact absurd hin hnot
        | cons x l' ihl =>
          intro hl p hp hprod c hnot hin
          have hxY : x ∈ Y := hl x List.mem_cons_self
          have hl'Y : ∀ y ∈ l', y ∈ Y := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
          rcases mem_permGroupToSubmonoid_iff.1 (hYG hxY) with ⟨qx, hqx, rfl⟩
          have hl'_mem : l'.prod ∈ permGroupToSubmonoid G :=
            (permGroupToSubmonoid G).list_prod_mem fun y hy ↦ hYG (hl'Y y hy)
          rcases mem_permGroupToSubmonoid_iff.1 hl'_mem with ⟨ql, hql, hql_eq⟩
          have hp_eq : p = qx * ql := by
            apply permToEndHom_injective
            rw [map_mul, ← hprod, List.prod_cons, hql_eq]
          set c_mid := φ ⟨permToEndHom ql, permToEndHom_mem_cernyTypeMonoid f hql⟩ c
          have hstep : φ ⟨permToEndHom qx, permToEndHom_mem_cernyTypeMonoid f hqx⟩ c_mid =
              φ ⟨permToEndHom p, permToEndHom_mem_cernyTypeMonoid f hp⟩ c := by
            dsimp [c_mid]
            refine Quotient.inductionOn c fun s ↦ ?_
            rw [quotientHom_apply, quotientHom_apply, quotientHom_apply]
            dsimp only
            rw [permToEndHom_apply, permToEndHom_apply, permToEndHom_apply, hp_eq,
              Equiv.Perm.mul_apply]
          by_cases hmid : c_mid ∈ B t
          · exact ihl hl'Y ql hql hql_eq.symm c hnot hmid
          · refine ⟨c_mid, hmid, ?_⟩
            rw [← hstep] at hin
            rcases hin with ⟨r, hrG, hrlen, hrmap⟩
            refine ⟨r * qx, G.mul_mem hrG hqx, ?_, ?_⟩
            · rw [map_mul]
              have hr_cl : permToEndHom r ∈ Submonoid.closure Y :=
                hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hrG
              have hqx_cl : permToEndHom qx ∈ Submonoid.closure Y := Submonoid.subset_closure hxY
              have h1 := genLength_mul_le hr_cl hqx_cl
              have h2 := genLength_le_one_of_mem hxY
              omega
            · rw [← hrmap]
              refine Quotient.inductionOn c_mid fun s ↦ ?_
              rw [quotientHom_apply, quotientHom_apply, quotientHom_apply]
              dsimp only
              rw [permToEndHom_apply, permToEndHom_apply, permToEndHom_apply,
                Equiv.Perm.mul_apply]
      have hc₀_in : φ ⟨permToEndHom g, permToEndHom_mem_cernyTypeMonoid f hg⟩ c_start ∈ B t := by
        have hmap : φ ⟨permToEndHom g, permToEndHom_mem_cernyTypeMonoid f hg⟩ c_start = c₀ := by
          rw [← hs_start, ← hs₀, quotientHom_apply]
          dsimp only
          rw [permToEndHom_apply, hgs]
        rw [hmap]
        have hc₀_0 : c₀ ∈ B 0 := by
          refine ⟨1, G.one_mem, by rw [map_one, genLength_one], ?_⟩
          refine Quotient.inductionOn c₀ fun s ↦ ?_
          rw [quotientHom_apply]
          dsimp only
          rw [map_one]
          rfl
        have hle0 : ∀ k, B 0 ⊆ B k := by
          intro k; induction k with
          | zero => exact Set.Subset.rfl
          | succ k ihk => exact ihk.trans (hB_mono k)
        exact hle0 t hc₀_0
      rcases hcross l hlY g hg hlprod c_start hc_start hc₀_in with ⟨c_new, hnot_t, hin_succ⟩
      have hssub : B t ⊂ B (t + 1) :=
        Set.ssubset_iff_subset_ne.2 ⟨hB_mono t, fun heq ↦ hnot_t (heq ▸ hin_succ)⟩
      have hstrict : (B t).ncard < (B (t + 1)).ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      omega

/-- **Master Coset-Lifting Lemma** (`paper.md:431–444`): Given a Černý type monoid
`M = cernyTypeMonoid f G`, any generating set `X` of `M`, any coset class `c₀`, and any `w ∈ M`
collapsing `cernyClass hf hG c₀` to a singleton, we have:
1. `monoidRank M = cernyIndex hf hG` (Theorem 4.11, Part 1), and
2. `rankThresholdOf X M ≤ r * genLength X w + r.choose 2`, where `r = cernyIndex hf hG`. -/
theorem cernyType_rankThresholdOf_le_of_coset_collapse [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {X : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hX : Submonoid.closure X = cernyTypeMonoid f G)
    (c₀ : Quotient (cernyEquiv hf hG)) {w : Function.End S}
    (hwM : w ∈ cernyTypeMonoid f G) (hw_col : (w '' cernyClass hf hG c₀).ncard = 1) :
    monoidRank (cernyTypeMonoid f G) = cernyIndex hf hG ∧
      rankThresholdOf X (cernyTypeMonoid f G) ≤
        cernyIndex hf hG * genLength X w + (cernyIndex hf hG).choose 2 := by
  set M := cernyTypeMonoid f G
  set r := cernyIndex hf hG
  set φ := quotientHom M (cernyEquiv hf hG) (cernyEquiv_isCongruence hf hG)
  let Y : Set (Function.End S) := X ∩ (permGroupToSubmonoid G : Set (Function.End S))
  have hY_sub_X : Y ⊆ X := Set.inter_subset_left
  have hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)) := Set.inter_subset_right
  have hYgen : Submonoid.closure Y = permGroupToSubmonoid G :=
    closure_perm_gens_eq_of_cernyType hf hX
  have hcard_Q : Nat.card (Quotient (cernyEquiv hf hG)) = r := by
    rw [← equivRank_eq_card_quotient, equivRank_cernyEquiv hf hG]
  have hr_pos : 1 ≤ r := by
    rw [← hcard_Q]
    have : Nonempty (Quotient (cernyEquiv hf hG)) := ⟨c₀⟩
    exact Nat.card_pos_iff.2 ⟨this, inferInstance⟩
  have hw_cl : w ∈ Submonoid.closure X := hX.symm ▸ hwM
  have hstep_ind : ∀ k, 1 ≤ k → k ≤ r →
      ∃ (wk : Function.End S) (D : Set (Quotient (cernyEquiv hf hG))),
        wk ∈ M ∧ D.ncard = k ∧
        (∀ c ∈ D, (wk '' cernyClass hf hG c).ncard = 1) ∧
        genLength X wk ≤ k * genLength X w + k.choose 2 := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      cases k with
      | zero =>
        intro _ _
        refine ⟨w, {c₀}, hwM, Set.ncard_singleton c₀, ?_, ?_⟩
        · intro c hc
          rw [Set.mem_singleton_iff.1 hc]
          exact hw_col
        · simp
      | succ k' =>
        intro _ hk_le
        rcases ih (by omega) (by omega) with ⟨wk, D, hwkM, hDcard, hDcol, hwklen⟩
        set E : Set (Quotient (cernyEquiv hf hG)) := φ ⟨wk, hwkM⟩ '' D
        have hbij_wk : Function.Bijective (φ ⟨wk, hwkM⟩) :=
          quotientHom_cernyEquiv_bijective hf hG ⟨wk, hwkM⟩
        have hEcard : E.ncard = k' + 1 := by
          rw [Set.ncard_image_of_injective _ hbij_wk.injective, hDcard]
        set B : Set (Quotient (cernyEquiv hf hG)) :=
          { c | ∃ p, ∃ hp : p ∈ G, genLength Y (permToEndHom p) ≤ k' + 1 ∧
            φ ⟨permToEndHom p, permToEndHom_mem_cernyTypeMonoid f hp⟩ c = c₀ }
        have hBcard : k' + 2 ≤ B.ncard := by
          have h := cernyCoset_ball_ncard_ge hf hG hYG hYgen c₀ (k' + 1)
          have hmin : min (k' + 1 + 1) r = k' + 2 := Nat.min_eq_left hk_le
          rwa [hmin] at h
        have hex_img : ∃ c_img ∈ B, c_img ∉ E := by
          by_contra hall
          push Not at hall
          have hsub : B ⊆ E := fun c hc ↦ hall c hc
          have hle := Set.ncard_le_ncard hsub (Set.toFinite E)
          omega
        rcases hex_img with ⟨c_img, ⟨p, hpG, hplen, hpmap⟩, hc_not_E⟩
        rcases hbij_wk.surjective c_img with ⟨c_new, hc_new_map⟩
        have hc_new_not_D : c_new ∉ D := fun hmem ↦ hc_not_E ⟨c_new, hmem, hc_new_map⟩
        set w_next : Function.End S := w * permToEndHom p * wk
        have hpM : permToEndHom p ∈ M := permToEndHom_mem_cernyTypeMonoid f hpG
        have hw_next_M : w_next ∈ M := M.mul_mem (M.mul_mem hwM hpM) hwkM
        refine ⟨w_next, insert c_new D, hw_next_M, ?_, ?_, ?_⟩
        · rw [Set.ncard_insert_of_notMem hc_new_not_D (Set.toFinite D), hDcard]
        · intro c hc
          rcases Set.mem_insert_iff.1 hc with hceq | hcD
          · subst c
            have hsub1 : wk '' cernyClass hf hG c_new ⊆ cernyClass hf hG c_img := by
              rw [← hc_new_map]
              exact image_cernyClass_subset hf hG hwkM c_new
            have hsub2 : (permToEndHom p * wk) '' cernyClass hf hG c_new ⊆
                cernyClass hf hG c₀ := by
              rw [← hpmap]
              rintro s ⟨t, ht, rfl⟩
              rw [end_mul_apply]
              exact image_cernyClass_subset hf hG hpM c_img ⟨wk t, hsub1 ⟨t, ht, rfl⟩, rfl⟩
            have hsub3 : w_next '' cernyClass hf hG c_new ⊆ w '' cernyClass hf hG c₀ := by
              rintro s ⟨t, ht, rfl⟩
              change w ((permToEndHom p * wk) t) ∈ w '' cernyClass hf hG c₀
              exact ⟨(permToEndHom p * wk) t, hsub2 ⟨t, ht, rfl⟩, rfl⟩
            have hne : (w_next '' cernyClass hf hG c_new).Nonempty :=
              (cernyClass_nonempty hf hG c_new).image w_next
            have hle1 : (w_next '' cernyClass hf hG c_new).ncard ≤ 1 := by
              rw [← hw_col]
              exact Set.ncard_le_ncard hsub3 (Set.toFinite _)
            have hpos1 : 0 < (w_next '' cernyClass hf hG c_new).ncard :=
              (Set.ncard_pos (Set.toFinite _)).2 hne
            omega
          · rcases Set.ncard_eq_one.1 (hDcol c hcD) with ⟨a, ha⟩
            have him : w_next '' cernyClass hf hG c = {(w * permToEndHom p) a} := by
              dsimp only [w_next]
              rw [end_mul_image, ha, end_image_singleton]
            rw [him, Set.ncard_singleton]
        · have hp_Y : permToEndHom p ∈ Submonoid.closure Y :=
            hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hpG
          have hp_cl : permToEndHom p ∈ Submonoid.closure X := Submonoid.closure_mono hY_sub_X hp_Y
          have hwk_cl : wk ∈ Submonoid.closure X := hX.symm ▸ hwkM
          have hplen_X : genLength X (permToEndHom p) ≤ k' + 1 :=
            (genLength_mono hY_sub_X hp_Y).trans hplen
          have hmul1 := genLength_mul_le ((Submonoid.closure X).mul_mem hw_cl hp_cl) hwk_cl
          have hmul2 := genLength_mul_le hw_cl hp_cl
          have hchoose : (k' + 1 + 1).choose 2 = (k' + 1).choose 2 + (k' + 1) := by
            rw [Nat.choose_succ_succ (k' + 1) 1, Nat.choose_one_right, Nat.add_comm]
          have hmul_k : (k' + 1 + 1) * genLength X w =
              (k' + 1) * genLength X w + genLength X w := by
            ring
          dsimp only [w_next]
          omega
  rcases hstep_ind r hr_pos le_rfl with ⟨wr, D, hwrM, hDcard, hDcol, hwrlen⟩
  have hD_univ : D = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ D)
      (by rw [Set.ncard_univ, hcard_Q, hDcard]) (Set.toFinite _)
  have hwr_rk_le : mapRank wr ≤ r := by
    have hchoose_val : ∀ c : Quotient (cernyEquiv hf hG), ∃ a : S, wr '' cernyClass hf hG c = {a} :=
      fun c ↦ Set.ncard_eq_one.1 (hDcol c (by rw [hD_univ]; trivial))
    choose a ha using hchoose_val
    have him_sub : mapImage wr ⊆ Set.range a := by
      intro s hs
      rcases mem_mapImage_iff.1 hs with ⟨t, rfl⟩
      let c := Quotient.mk (cernyEquiv hf hG) t
      have ht : wr t ∈ wr '' cernyClass hf hG c := ⟨t, rfl, rfl⟩
      rw [ha c, Set.mem_singleton_iff] at ht
      exact ⟨c, ht.symm⟩
    rw [mapRank_eq_ncard_mapImage]
    calc
      (mapImage wr).ncard ≤ (Set.range a).ncard := Set.ncard_le_ncard him_sub (Set.toFinite _)
      _ = (a '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Quotient (cernyEquiv hf hG))).ncard :=
        Set.ncard_image_le (Set.toFinite _)
      _ = r := by rw [Set.ncard_univ, hcard_Q]
  have hrk_ge : r ≤ monoidRank M := cernyIndex_le_monoidRank hf hG
  have hrk_le : monoidRank M ≤ r := (monoidRank_le hwrM).trans hwr_rk_le
  have hrk_eq : monoidRank M = r := le_antisymm hrk_le hrk_ge
  have hwr_rk : mapRank wr = monoidRank M := by
    have hge := monoidRank_le hwrM
    omega
  have hwr_ideal : wr ∈ minimalIdeal M := mem_minimalIdeal_iff.2 ⟨hwrM, hwr_rk⟩
  exact ⟨hrk_eq, (rankThresholdOf_le hwr_ideal).trans hwrlen⟩

end CosetOrbitAndQuotient

section SingleCosetCollapseAndCorollary412

variable {S : Type*}

/-- On the base coset `S₁ = { (y ^ i) d_f | i < q }` (`q = orderOf y`), the classical Černý word
`(f * y⁻¹) ^ (q - 2) * f` collapses `S₁` to `{d_f}`. -/
private theorem cernyWord_collapses_baseClass [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    let y := cernyGen hf hG
    let q := orderOf y
    ((f * permToEndHom y⁻¹) ^ (q - 2) * f) '' cernyBaseClass hf hG = {duplicateState hf} := by
  intro y q
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  have hy_inv_apply : ∀ i < q, y⁻¹ ((y ^ i) (duplicateState hf)) =
      (y ^ ((i + (q - 1)) % q)) (duplicateState hf) := by
    intro i hi
    apply y.injective
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
    conv_rhs => rw [pow_eq_pow_mod ((i + (q - 1)) % q + 1) (pow_orderOf_eq_one y)]
    congr 2
    change i = ((i + (q - 1)) % q + 1) % q
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (i + (q - 1)) + 1 = i + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have him_f : f '' cernyBaseClass hf hG =
      { s : S | ∃ i ≤ q - 2, (y ^ i) (duplicateState hf) = s } := by
    rw [cernyBaseClass_eq_orbit hf hG]
    ext s
    constructor
    · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
      change i < q at hi
      by_cases hi_end : i = q - 1
      · subst hi_end
        rw [cernyGen_pow_pred_apply_duplicateState hf hG, apply_excludedState hf]
        exact ⟨0, by omega, by simp⟩
      · have hne : (y ^ i) (duplicateState hf) ≠ excludedState hf := fun h ↦
          hi_end ((cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG hi).1 h)
        rw [apply_eq_self_of_ne_excludedState hf hne]
        exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hi_lt : i < orderOf (cernyGen hf hG) := by change i < q; omega
      have hne : (y ^ i) (duplicateState hf) ≠ excludedState hf := fun h ↦ by
        have heq := (cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG hi_lt).1 h
        change i = q - 1 at heq
        omega
      exact ⟨(y ^ i) (duplicateState hf), ⟨i, hi_lt, rfl⟩,
        apply_eq_self_of_ne_excludedState hf hne⟩
  have hstep : ∀ t ≤ q - 2,
      ((f * permToEndHom y⁻¹) ^ t * f) '' cernyBaseClass hf hG =
        { s : S | ∃ i ≤ q - 2 - t, (y ^ i) (duplicateState hf) = s } := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using him_f
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc, end_mul_image, ih (by omega)]
      ext s
      constructor
      · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
        rw [end_mul_apply, permToEndHom_apply, hy_inv_apply i (by omega)]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q),
            cernyGen_pow_pred_apply_duplicateState hf hG, apply_excludedState hf]
          exact ⟨0, by omega, by simp⟩
        · have hmod : (i + (q - 1)) % q = i - 1 := by
            have : i + (q - 1) = (i - 1) + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hlt : i - 1 < orderOf (cernyGen hf hG) := by change i - 1 < q; omega
          have hne : (y ^ (i - 1)) (duplicateState hf) ≠ excludedState hf := fun h ↦ by
            have heq := (cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG hlt).1 h
            change i - 1 = q - 1 at heq
            omega
          rw [apply_eq_self_of_ne_excludedState hf hne]
          exact ⟨i - 1, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨(y ^ (i + 1)) (duplicateState hf), ⟨i + 1, by omega, rfl⟩, ?_⟩
        rw [end_mul_apply, permToEndHom_apply, hy_inv_apply (i + 1) (by omega)]
        have hmod : (i + 1 + (q - 1)) % q = i := by
          have : i + 1 + (q - 1) = i + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hlt : i < orderOf (cernyGen hf hG) := by change i < q; omega
        have hne : (y ^ i) (duplicateState hf) ≠ excludedState hf := fun h ↦ by
          have heq := (cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG hlt).1 h
          change i = q - 1 at heq
          omega
        exact apply_eq_self_of_ne_excludedState hf hne
  rw [hstep (q - 2) le_rfl]
  ext s
  simp only [Nat.sub_self, Nat.le_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl, rfl⟩; simp
  · rintro rfl; exact ⟨0, rfl, by simp⟩

/-- **Theorem 4.11 (Part 1)** (`paper.md:409`): Every Černý type monoid `M = ⟨{f} ∪ G⟩` has rank
equal to the index `|G : ⟨y⟩|` of the cyclic subgroup `⟨y⟩` in `G`. -/
theorem cernyType_monoidRank_eq_index [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    monoidRank (cernyTypeMonoid f G) = cernyIndex hf hG := by
  set y := cernyGen hf hG
  set q := orderOf y
  set w : Function.End S := (f * permToEndHom y⁻¹) ^ (q - 2) * f
  have hwM : w ∈ cernyTypeMonoid f G :=
    (cernyTypeMonoid f G).mul_mem
      ((cernyTypeMonoid f G).pow_mem
        ((cernyTypeMonoid f G).mul_mem (mem_cernyTypeMonoid_self f G)
          (permToEndHom_mem_cernyTypeMonoid f (G.inv_mem (cernyGen_mem hf hG)))) _)
      (mem_cernyTypeMonoid_self f G)
  have hw_col : (w '' cernyBaseClass hf hG).ncard = 1 := by
    rw [cernyWord_collapses_baseClass hf hG, Set.ncard_singleton]
  exact (cernyType_rankThresholdOf_le_of_coset_collapse hf hG
    (Submonoid.closure_eq (cernyTypeMonoid f G))
    (Quotient.mk (cernyEquiv hf hG) (excludedState hf)) hwM hw_col).1

/-- On the base coset `S₁ = { (y ^ i) d_f | i < q }` (`q = orderOf y`), the two-stage word of
Theorem 4.7 built from `x = (f * y * f) ^ k` (`1 ≤ k % (q - 1) ≤ q - 2`) collapses `S₁` to a
singleton, even when `H < G` (`r ≥ 2`). -/
private theorem fyfWord_collapses_baseClass [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {k : ℕ} (hk : 1 ≤ k) (hmod_pos : 1 ≤ k % (orderOf (cernyGen hf hG) - 1)) :
    let y := cernyGen hf hG
    let q := orderOf y
    let r' := k % (q - 1)
    let x := (f * permToEndHom y * f) ^ k
    ((x * permToEndHom (y ^ (q - r'))) ^ r' *
      (x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') * x) '' cernyBaseClass hf hG =
      {(y ^ r') (duplicateState hf)} := by
  intro y q r' x
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  have hr'1 : 1 ≤ r' := hmod_pos
  have hr'_lt : r' < q - 1 := Nat.mod_lt k (by omega)
  have hr'_le : r' ≤ q - 2 := by omega
  have hx_orbit : ∀ i < q, x ((y ^ i) (duplicateState hf)) =
      (y ^ ((i + r') % (q - 1))) (duplicateState hf) := by
    intro i hi
    dsimp only [x]
    rw [fyf_pow_apply_orbit hf hG hk hi]
    congr 2
    change (i + k) % (q - 1) = (i + r') % (q - 1)
    dsimp only [r']
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have him_x : x '' cernyBaseClass hf hG =
      { s : S | ∃ i ≤ q - 2, (y ^ i) (duplicateState hf) = s } := by
    rw [cernyBaseClass_eq_orbit hf hG]
    ext s
    constructor
    · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
      rw [hx_orbit i hi]
      exact ⟨(i + r') % (q - 1), by have := Nat.mod_lt (i + r') (by omega : 0 < q - 1); omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      let j : ℕ := (i + (q - 1) - r') % (q - 1)
      have hj_lt : j < q := lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      refine ⟨(y ^ j) (duplicateState hf), ⟨j, hj_lt, rfl⟩, ?_⟩
      rw [hx_orbit j hj_lt]
      congr 1
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hstep1 : ∀ m, r' + 1 ≤ m → m ≤ q - 2 →
      (x * permToEndHom (y ^ (q - 1 - r'))) ''
          { s : S | ∃ i ≤ m, (y ^ i) (duplicateState hf) = s } =
        { s : S | ∃ i ≤ m - 1, (y ^ i) (duplicateState hf) = s } := by
    intro m hm1 hm2
    have happ : ∀ i ≤ m,
        (x * permToEndHom (y ^ (q - 1 - r'))) ((y ^ i) (duplicateState hf)) =
          if i ≤ r' then (y ^ i) (duplicateState hf) else (y ^ (i - 1)) (duplicateState hf) := by
      intro i hi
      rw [end_mul_apply, permToEndHom_apply, ← Equiv.Perm.mul_apply, ← pow_add,
        pow_eq_pow_mod (q - 1 - r' + i) (pow_orderOf_eq_one y),
        hx_orbit _ (Nat.mod_lt _ (by omega))]
      split_ifs with hir
      · rw [Nat.mod_eq_of_lt (by omega : q - 1 - r' + i < q),
          show q - 1 - r' + i + r' = i + (q - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmodq : (q - 1 - r' + i) % q = i - r' - 1 := by
          have : q - 1 - r' + i = (i - r' - 1) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmodq, show i - r' - 1 + r' = i - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    ext s
    constructor
    · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
      rw [happ i hi]
      split_ifs with hir
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨i - 1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hir : i ≤ r'
      · refine ⟨(y ^ i) (duplicateState hf), ⟨i, by omega, rfl⟩, ?_⟩
        rw [happ i (by omega)]; simp [hir]
      · refine ⟨(y ^ (i + 1)) (duplicateState hf), ⟨i + 1, by omega, rfl⟩, ?_⟩
        rw [happ (i + 1) (by omega)]
        have hnot : ¬ i + 1 ≤ r' := by omega
        simp [hnot]
  have hstage1 : ∀ t ≤ q - 2 - r',
      ((x * permToEndHom (y ^ (q - 1 - r'))) ^ t * x) '' cernyBaseClass hf hG =
        { s : S | ∃ i ≤ q - 2 - t, (y ^ i) (duplicateState hf) = s } := by
    intro t
    induction t with
    | zero => intro _; simpa using him_x
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc, end_mul_image, ih (by omega)]
      have h := hstep1 (q - 2 - t) (by omega) (by omega)
      have hsub : q - 2 - t - 1 = q - 2 - (t + 1) := by omega
      rwa [hsub] at h
  have him_w1 : ((x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') * x) ''
      cernyBaseClass hf hG =
      { s : S | ∃ i, 0 ≤ i ∧ i ≤ r' ∧ (y ^ i) (duplicateState hf) = s } := by
    rw [hstage1 (q - 2 - r') le_rfl, show q - 2 - (q - 2 - r') = r' by omega]
    ext s; simp
  have hstep2 : ∀ m < r',
      (x * permToEndHom (y ^ (q - r'))) ''
          { s : S | ∃ i, m ≤ i ∧ i ≤ r' ∧ (y ^ i) (duplicateState hf) = s } =
        { s : S | ∃ i, m + 1 ≤ i ∧ i ≤ r' ∧ (y ^ i) (duplicateState hf) = s } := by
    intro m hm
    have happ : ∀ i, m ≤ i → i ≤ r' →
        (x * permToEndHom (y ^ (q - r'))) ((y ^ i) (duplicateState hf)) =
          if i < r' then (y ^ (i + 1)) (duplicateState hf) else (y ^ r') (duplicateState hf) := by
      intro i _ hir
      rw [end_mul_apply, permToEndHom_apply, ← Equiv.Perm.mul_apply, ← pow_add,
        pow_eq_pow_mod (q - r' + i) (pow_orderOf_eq_one y),
        hx_orbit _ (Nat.mod_lt _ (by omega))]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt (by omega : q - r' + i < q),
          show q - r' + i + r' = (i + 1) + (q - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hieq : i = r' := by omega
        rw [hieq, show q - r' + r' = q by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]
    ext s
    constructor
    · rintro ⟨t, ⟨i, hmi, hir, rfl⟩, rfl⟩
      rw [happ i hmi hir]
      split_ifs with hlt
      · exact ⟨i + 1, by omega, by omega, rfl⟩
      · exact ⟨r', by omega, le_rfl, rfl⟩
    · rintro ⟨i, hmi, hir, rfl⟩
      refine ⟨(y ^ (i - 1)) (duplicateState hf), ⟨i - 1, by omega, by omega, rfl⟩, ?_⟩
      rw [happ (i - 1) (by omega) (by omega)]
      have hlt : i - 1 < r' := by omega
      simp [hlt, show i - 1 + 1 = i by omega]
  have hstage2 : ∀ t ≤ r',
      ((x * permToEndHom (y ^ (q - r'))) ^ t *
        ((x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') * x)) '' cernyBaseClass hf hG =
        { s : S | ∃ i, t ≤ i ∧ i ≤ r' ∧ (y ^ i) (duplicateState hf) = s } := by
    intro t
    induction t with
    | zero => intro _; simpa using him_w1
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc, end_mul_image, ih (by omega)]
      exact hstep2 t (by omega)
  rw [mul_assoc, hstage2 r' le_rfl]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, h1, h2, rfl⟩
    have : i = r' := by omega
    subst this; rfl
  · rintro rfl
    exact ⟨r', le_rfl, le_rfl, rfl⟩

/-- Every generating set `X` of a Černý type monoid `M = ⟨{f} ∪ G⟩` admits a single-coset
collapsing word `w ∈ M` of length `≤ (q - 2) * n + 1` (where `q = orderOf y`, `n = |S|`). -/
theorem exists_coset_collapse_word_le [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {X : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hX : Submonoid.closure X = cernyTypeMonoid f G) :
    ∃ (c₀ : Quotient (cernyEquiv hf hG)) (w : Function.End S),
      w ∈ cernyTypeMonoid f G ∧
      (w '' cernyClass hf hG c₀).ncard = 1 ∧
      genLength X w ≤ (orderOf (cernyGen hf hG) - 2) * Nat.card S + 1 := by
  have : Nonempty S := ⟨excludedState hf⟩
  set M := cernyTypeMonoid f G
  set y := cernyGen hf hG
  set q := orderOf y
  set n := Nat.card S
  have hn2 : 2 ≤ n := card_ge_two_of_isSimpleIdempotent hf
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  let Y : Set (Function.End S) := X ∩ (permGroupToSubmonoid G : Set (Function.End S))
  have hY_sub_X : Y ⊆ X := Set.inter_subset_left
  have hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)) := Set.inter_subset_right
  have hYgen : Submonoid.closure Y = permGroupToSubmonoid G :=
    closure_perm_gens_eq_of_cernyType hf hX
  have hlen_perm : ∀ g ∈ G, genLength X (permToEndHom g) ≤ n - 1 := by
    intro g hg
    have hgY : permToEndHom g ∈ Submonoid.closure Y :=
      hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hg
    exact (genLength_mono hY_sub_X hgY).trans
      ((genLength_perm_le_card_sub_one hYG hYgen hg).trans (by rw [hG.card_eq]))
  have hclass_g0 : ∀ g₀ ∈ G,
      (permToEndHom g₀) '' cernyClass hf hG
        (Quotient.mk (cernyEquiv hf hG) (g₀⁻¹ (excludedState hf))) = cernyBaseClass hf hG := by
    intro g₀ hg₀
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_cernyClass_iff] at ht
      change Quotient.mk (cernyEquiv hf hG) (permToEndHom g₀ t) =
        Quotient.mk (cernyEquiv hf hG) (excludedState hf)
      rw [permToEndHom_apply, Quotient.eq]
      have hrel : (cernyEquiv hf hG).r t (g₀⁻¹ (excludedState hf)) := Quotient.exact ht
      have hperm := cernyEquiv_perm hf hG hg₀ hrel
      simpa [Equiv.Perm.coe_inv] using hperm
    · intro hs
      refine ⟨g₀⁻¹ s, ?_, by rw [permToEndHom_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]⟩
      rw [mem_cernyClass_iff, Quotient.eq]
      have hrel : (cernyEquiv hf hG).r s (excludedState hf) := Quotient.exact hs
      exact cernyEquiv_perm hf hG (G.inv_mem hg₀) hrel
  have hcase_idemp : ∀ {z x : Function.End S} {g₀ g₁ : Equiv.Perm S},
      z ∈ X → g₀ ∈ G → g₁ ∈ G → z = permToEndHom g₁ * x * permToEndHom g₀ →
      (∀ s ∈ cernyBaseClass hf hG, x s = f s) →
      ∃ (c₀ : Quotient (cernyEquiv hf hG)) (w : Function.End S),
        w ∈ M ∧ (w '' cernyClass hf hG c₀).ncard = 1 ∧ genLength X w ≤ (q - 2) * n + 1 := by
    intro z x g₀ g₁ hzX hg₀ hg₁ hz_eq hx_eq
    have hz_cl : z ∈ Submonoid.closure X := Submonoid.subset_closure hzX
    set p : Equiv.Perm S := g₀⁻¹ * y⁻¹ * g₁⁻¹
    have hpG : p ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hg₀) (G.inv_mem (cernyGen_mem hf hG)))
      (G.inv_mem hg₁)
    have hp_cl : permToEndHom p ∈ Submonoid.closure X :=
      hX.symm ▸ permToEndHom_mem_cernyTypeMonoid f hpG
    have hzp_eq : z * permToEndHom p =
        permToEndHom g₁ * (x * permToEndHom y⁻¹) * permToEndHom g₁⁻¹ := by
      rw [hz_eq]
      dsimp [p]
      rw [map_mul, map_mul]
      calc
        permToEndHom g₁ * x * permToEndHom g₀ *
            (permToEndHom g₀⁻¹ * permToEndHom y⁻¹ * permToEndHom g₁⁻¹)
            = permToEndHom g₁ * x * (permToEndHom g₀ * permToEndHom g₀⁻¹) *
                permToEndHom y⁻¹ * permToEndHom g₁⁻¹ := by simp [mul_assoc]
        _ = permToEndHom g₁ * (x * permToEndHom y⁻¹) * permToEndHom g₁⁻¹ := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]; simp [mul_assoc]
    set w : Function.End S := (z * permToEndHom p) ^ (q - 2) * z
    have hzp_cl : z * permToEndHom p ∈ Submonoid.closure X :=
      (Submonoid.closure X).mul_mem hz_cl hp_cl
    have hw_cl : w ∈ Submonoid.closure X :=
      (Submonoid.closure X).mul_mem ((Submonoid.closure X).pow_mem hzp_cl _) hz_cl
    have hS1_inv_f : ∀ s ∈ cernyBaseClass hf hG, f s ∈ cernyBaseClass hf hG := by
      intro s hs
      have h1 : (cernyEquiv hf hG).r s (excludedState hf) := Quotient.exact hs
      have h2 := cernyEquiv_apply_simpleIdempotent hf hG s
      exact Quotient.sound ((cernyEquiv hf hG).trans h2 h1)
    have hS1_inv_yinv : ∀ s ∈ cernyBaseClass hf hG, y⁻¹ s ∈ cernyBaseClass hf hG := by
      intro s hs
      have h1 : (cernyEquiv hf hG).r s (excludedState hf) := Quotient.exact hs
      have h2 := cernyEquiv_perm hf hG (G.inv_mem (cernyGen_mem hf hG)) h1
      have hyinv_e : (cernyEquiv hf hG).r (y⁻¹ (excludedState hf)) (excludedState hf) := by
        rw [cernyEquiv_r_iff]
        refine ⟨y⁻¹, G.inv_mem (cernyGen_mem hf hG), y, ?_, rfl, by simp⟩
        rw [cernySubgroup_eq]; exact Subgroup.mem_zpowers y
      exact Quotient.sound ((cernyEquiv hf hG).trans h2 hyinv_e)
    have hpow_agree : ∀ m, ∀ s ∈ cernyBaseClass hf hG,
        ((x * permToEndHom y⁻¹) ^ m) s = ((f * permToEndHom y⁻¹) ^ m) s ∧
          ((f * permToEndHom y⁻¹) ^ m) s ∈ cernyBaseClass hf hG := by
      intro m
      induction m with
      | zero => intro s hs; exact ⟨rfl, hs⟩
      | succ m ih =>
        intro s hs
        rcases ih s hs with ⟨heq, hmem⟩
        rw [pow_succ', pow_succ', end_mul_apply, end_mul_apply, heq,
          end_mul_apply, end_mul_apply, permToEndHom_apply]
        have hmem_y : y⁻¹ (((f * permToEndHom y⁻¹) ^ m) s) ∈ cernyBaseClass hf hG :=
          hS1_inv_yinv _ hmem
        exact ⟨hx_eq _ hmem_y, hS1_inv_f _ hmem_y⟩
    have hw_eq_on : ∀ s ∈ cernyBaseClass hf hG,
        w (g₀⁻¹ s) = g₁ (((f * permToEndHom y⁻¹) ^ (q - 2) * f) s) := by
      intro s hs
      have hwf : w = permToEndHom g₁ * ((x * permToEndHom y⁻¹) ^ (q - 2) * x) *
          permToEndHom g₀ := by
        dsimp [w]
        rw [hzp_eq, conj_perm_pow, hz_eq]
        calc
          permToEndHom g₁ * (x * permToEndHom y⁻¹) ^ (q - 2) * permToEndHom g₁⁻¹ *
              (permToEndHom g₁ * x * permToEndHom g₀)
              = permToEndHom g₁ * (x * permToEndHom y⁻¹) ^ (q - 2) *
                  (permToEndHom g₁⁻¹ * permToEndHom g₁) * x * permToEndHom g₀ := by
                    simp [mul_assoc]
          _ = permToEndHom g₁ * ((x * permToEndHom y⁻¹) ^ (q - 2) * x) * permToEndHom g₀ := by
            rw [← map_mul, inv_mul_cancel, map_one, mul_one]; simp [mul_assoc]
      rw [hwf, end_mul_apply, end_mul_apply, permToEndHom_apply, permToEndHom_apply,
        Equiv.Perm.coe_inv, Equiv.apply_symm_apply, end_mul_apply, end_mul_apply, hx_eq s hs,
        (hpow_agree (q - 2) (f s) (hS1_inv_f s hs)).1]
    set c₀ := Quotient.mk (cernyEquiv hf hG) (g₀⁻¹ (excludedState hf))
    have him_w : w '' cernyClass hf hG c₀ = {g₁ (duplicateState hf)} := by
      have hcol := cernyWord_collapses_baseClass hf hG
      ext t
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hgu : g₀ u ∈ cernyBaseClass hf hG := by
          rw [← hclass_g0 g₀ hg₀]
          exact ⟨u, hu, permToEndHom_apply g₀ u⟩
        have hu_eq : u = g₀⁻¹ (g₀ u) := by rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rw [hu_eq, hw_eq_on (g₀ u) hgu]
        have hmem_sing : ((f * permToEndHom y⁻¹) ^ (q - 2) * f) (g₀ u) ∈
            ({duplicateState hf} : Set S) := by
          rw [← hcol]
          exact ⟨g₀ u, hgu, rfl⟩
        rw [Set.mem_singleton_iff.1 hmem_sing]
      · rintro rfl
        have he_mem : excludedState hf ∈ cernyBaseClass hf hG := rfl
        have hinv_mem : g₀⁻¹ (excludedState hf) ∈ cernyClass hf hG c₀ := rfl
        refine ⟨g₀⁻¹ (excludedState hf), hinv_mem, ?_⟩
        rw [hw_eq_on (excludedState hf) he_mem]
        have hmem_sing : ((f * permToEndHom y⁻¹) ^ (q - 2) * f) (excludedState hf) ∈
            ({duplicateState hf} : Set S) := by
          rw [← hcol]
          exact ⟨excludedState hf, he_mem, rfl⟩
        rw [Set.mem_singleton_iff.1 hmem_sing]
    have hlen_z : genLength X z ≤ 1 := genLength_le_one_of_mem hzX
    have hlen_zp : genLength X (z * permToEndHom p) ≤ n := by
      have h1 := genLength_mul_le hz_cl hp_cl
      have h2 := hlen_perm p hpG
      omega
    have hlen_w : genLength X w ≤ (q - 2) * n + 1 := by
      dsimp [w]
      have h1 := genLength_mul_le ((Submonoid.closure X).pow_mem hzp_cl (q - 2)) hz_cl
      have h2 := genLength_pow_le hzp_cl (q - 2)
      have h3 : (q - 2) * genLength X (z * permToEndHom p) ≤ (q - 2) * n :=
        Nat.mul_le_mul_left _ hlen_zp
      omega
    exact ⟨c₀, w, hX ▸ hw_cl, by rw [him_w, Set.ncard_singleton], hlen_w⟩
  rcases exists_simpleSingular_gen_of_cernyType hf hG hX with
    ⟨z, hzX, _, g₀, hg₀, g₁, hg₁, hz_f | ⟨k, hk1, hz_fyf⟩⟩
  · exact hcase_idemp hzX hg₀ hg₁ hz_f (fun _ _ ↦ rfl)
  · set r' : ℕ := k % (q - 1)
    by_cases hr'0 : r' = 0
    · refine hcase_idemp hzX hg₀ hg₁ hz_fyf ?_
      intro s hs
      rw [cernyBaseClass_eq_orbit hf hG] at hs
      rcases hs with ⟨i, hi, rfl⟩
      rw [fyf_pow_apply_orbit hf hG hk1 hi]
      have hmod : (i + k) % (q - 1) = i % (q - 1) := by
        rw [Nat.add_mod, show k % (q - 1) = 0 from hr'0, Nat.add_zero, Nat.mod_mod]
      rw [hmod]
      change i < q at hi
      by_cases hi_end : i = q - 1
      · subst hi_end
        rw [Nat.mod_self, pow_zero, Equiv.Perm.one_apply,
          cernyGen_pow_pred_apply_duplicateState hf hG, apply_excludedState hf]
      · have hne : (y ^ i) (duplicateState hf) ≠ excludedState hf := fun h ↦
          hi_end ((cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG hi).1 h)
        rw [Nat.mod_eq_of_lt (by omega : i < q - 1), apply_eq_self_of_ne_excludedState hf hne]
    · have hr'1 : 1 ≤ r' := by omega
      have hr'2 : r' ≤ q - 2 := by
        have := Nat.mod_lt k (by omega : 0 < q - 1)
        omega
      set x : Function.End S := (f * permToEndHom y * f) ^ k
      have hz_cl : z ∈ Submonoid.closure X := Submonoid.subset_closure hzX
      set p1 : Equiv.Perm S := g₀⁻¹ * y ^ (q - r') * g₁⁻¹
      set p2 : Equiv.Perm S := g₀⁻¹ * y ^ (q - 1 - r') * g₁⁻¹
      have hp1G : p1 ∈ G := G.mul_mem
        (G.mul_mem (G.inv_mem hg₀) (G.pow_mem (cernyGen_mem hf hG) _)) (G.inv_mem hg₁)
      have hp2G : p2 ∈ G := G.mul_mem
        (G.mul_mem (G.inv_mem hg₀) (G.pow_mem (cernyGen_mem hf hG) _)) (G.inv_mem hg₁)
      have hp1_cl : permToEndHom p1 ∈ Submonoid.closure X :=
        hX.symm ▸ permToEndHom_mem_cernyTypeMonoid f hp1G
      have hp2_cl : permToEndHom p2 ∈ Submonoid.closure X :=
        hX.symm ▸ permToEndHom_mem_cernyTypeMonoid f hp2G
      have hzp1_eq : z * permToEndHom p1 =
          permToEndHom g₁ * (x * permToEndHom (y ^ (q - r'))) * permToEndHom g₁⁻¹ := by
        rw [hz_fyf]
        dsimp [p1, x]
        rw [map_mul, map_mul]
        calc
          permToEndHom g₁ * (f * permToEndHom y * f) ^ k * permToEndHom g₀ *
              (permToEndHom g₀⁻¹ * permToEndHom (y ^ (q - r')) * permToEndHom g₁⁻¹)
              = permToEndHom g₁ * (f * permToEndHom y * f) ^ k *
                  (permToEndHom g₀ * permToEndHom g₀⁻¹) *
                  permToEndHom (y ^ (q - r')) * permToEndHom g₁⁻¹ := by simp [mul_assoc]
          _ = permToEndHom g₁ * ((f * permToEndHom y * f) ^ k * permToEndHom (y ^ (q - r'))) *
                permToEndHom g₁⁻¹ := by
              rw [← map_mul, mul_inv_cancel, map_one, mul_one]; simp [mul_assoc]
      have hzp2_eq : z * permToEndHom p2 =
          permToEndHom g₁ * (x * permToEndHom (y ^ (q - 1 - r'))) * permToEndHom g₁⁻¹ := by
        rw [hz_fyf]
        dsimp [p2, x]
        rw [map_mul, map_mul]
        calc
          permToEndHom g₁ * (f * permToEndHom y * f) ^ k * permToEndHom g₀ *
              (permToEndHom g₀⁻¹ * permToEndHom (y ^ (q - 1 - r')) * permToEndHom g₁⁻¹)
              = permToEndHom g₁ * (f * permToEndHom y * f) ^ k *
                  (permToEndHom g₀ * permToEndHom g₀⁻¹) *
                  permToEndHom (y ^ (q - 1 - r')) * permToEndHom g₁⁻¹ := by simp [mul_assoc]
          _ = permToEndHom g₁ * ((f * permToEndHom y * f) ^ k *
                permToEndHom (y ^ (q - 1 - r'))) * permToEndHom g₁⁻¹ := by
              rw [← map_mul, mul_inv_cancel, map_one, mul_one]; simp [mul_assoc]
      set u : Function.End S :=
        (x * permToEndHom (y ^ (q - r'))) ^ r' *
          (x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') * x
      set w : Function.End S :=
        (z * permToEndHom p1) ^ r' * (z * permToEndHom p2) ^ (q - 2 - r') * z
      have hw_eq : w = permToEndHom g₁ * u * permToEndHom g₀ := by
        dsimp [w, u]
        rw [hzp1_eq, hzp2_eq, conj_perm_pow, conj_perm_pow, hz_fyf]
        have hcancel : permToEndHom g₁⁻¹ * permToEndHom g₁ = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        calc
          permToEndHom g₁ * (x * permToEndHom (y ^ (q - r'))) ^ r' * permToEndHom g₁⁻¹ *
              (permToEndHom g₁ * (x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') *
                permToEndHom g₁⁻¹) * (permToEndHom g₁ * x * permToEndHom g₀)
              = permToEndHom g₁ * (x * permToEndHom (y ^ (q - r'))) ^ r' *
                  (permToEndHom g₁⁻¹ * permToEndHom g₁) *
                  (x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') *
                  (permToEndHom g₁⁻¹ * permToEndHom g₁) * x * permToEndHom g₀ := by
                    simp [mul_assoc]
          _ = permToEndHom g₁ *
                ((x * permToEndHom (y ^ (q - r'))) ^ r' *
                  (x * permToEndHom (y ^ (q - 1 - r'))) ^ (q - 2 - r') * x) *
                permToEndHom g₀ := by
              rw [hcancel, mul_one, mul_one]; simp [mul_assoc]
      set c₀ := Quotient.mk (cernyEquiv hf hG) (g₀⁻¹ (excludedState hf))
      have him_w : w '' cernyClass hf hG c₀ = {g₁ ((y ^ r') (duplicateState hf))} := by
        have hcol := fyfWord_collapses_baseClass hf hG hk1 hr'1
        rw [hw_eq, end_mul_image, end_mul_image, hclass_g0 g₀ hg₀, hcol,
          end_image_singleton, permToEndHom_apply]
      have hzp1_cl : z * permToEndHom p1 ∈ Submonoid.closure X :=
        (Submonoid.closure X).mul_mem hz_cl hp1_cl
      have hzp2_cl : z * permToEndHom p2 ∈ Submonoid.closure X :=
        (Submonoid.closure X).mul_mem hz_cl hp2_cl
      have hw_cl : w ∈ Submonoid.closure X :=
        (Submonoid.closure X).mul_mem
          ((Submonoid.closure X).mul_mem
            ((Submonoid.closure X).pow_mem hzp1_cl _)
            ((Submonoid.closure X).pow_mem hzp2_cl _))
          hz_cl
      have hlen_z : genLength X z ≤ 1 := genLength_le_one_of_mem hzX
      have hlen_zp1 : genLength X (z * permToEndHom p1) ≤ n := by
        have h1 := genLength_mul_le hz_cl hp1_cl
        have h2 := hlen_perm p1 hp1G
        omega
      have hlen_zp2 : genLength X (z * permToEndHom p2) ≤ n := by
        have h1 := genLength_mul_le hz_cl hp2_cl
        have h2 := hlen_perm p2 hp2G
        omega
      have hlen_w : genLength X w ≤ (q - 2) * n + 1 := by
        dsimp [w]
        have h1 := genLength_mul_le
          ((Submonoid.closure X).mul_mem
            ((Submonoid.closure X).pow_mem hzp1_cl r')
            ((Submonoid.closure X).pow_mem hzp2_cl (q - 2 - r')))
          hz_cl
        have h2 := genLength_mul_le
          ((Submonoid.closure X).pow_mem hzp1_cl r')
          ((Submonoid.closure X).pow_mem hzp2_cl (q - 2 - r'))
        have h3 := genLength_pow_le hzp1_cl r'
        have h4 := genLength_pow_le hzp2_cl (q - 2 - r')
        have h5 : r' * genLength X (z * permToEndHom p1) ≤ r' * n :=
          Nat.mul_le_mul_left r' hlen_zp1
        have h6 : (q - 2 - r') * genLength X (z * permToEndHom p2) ≤ (q - 2 - r') * n :=
          Nat.mul_le_mul_left (q - 2 - r') hlen_zp2
        have h7 : r' * n + (q - 2 - r') * n = (q - 2) * n := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hr'2]
        omega
      exact ⟨c₀, w, hX ▸ hw_cl, by rw [him_w, Set.ncard_singleton], hlen_w⟩

/-- **Theorem 4.11 (Repaired unconditional upper bound)**: For every Černý type monoid
`M = ⟨{f} ∪ G⟩` with `n = |S|`, `r = |G : ⟨y⟩| = rk(M)`, and `q = |⟨y⟩|`,
`rt(M) ≤ r * ((q - 2) * n + 1) + r.choose 2` and `rt(M) + r.choose 2 ≤ (n - r)^2`. -/
theorem cernyType_monoidRankThreshold_le_repaired [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    let n := Nat.card S
    let r := cernyIndex hf hG
    let q := orderOf (cernyGen hf hG)
    monoidRankThreshold (cernyTypeMonoid f G) ≤ r * ((q - 2) * n + 1) + r.choose 2 ∧
      r * ((q - 2) * n + 1) + r.choose 2 + r.choose 2 = (n - r) ^ 2 := by
  intro n r q
  have hqr : q * r = n := cernyOrder_mul_cernyIndex hf hG
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  have hr_pos : 1 ≤ r := by
    have : 2 ≤ n := card_ge_two_of_isSimpleIdempotent hf
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.mul_zero] at hqr
    omega
  constructor
  · apply monoidRankThreshold_le
    intro X _ hX
    rcases exists_coset_collapse_word_le hf hG hX with ⟨c₀, w, hwM, hw_col, hw_len⟩
    have hlift : rankThresholdOf X (cernyTypeMonoid f G) ≤ r * genLength X w + r.choose 2 :=
      (cernyType_rankThresholdOf_le_of_coset_collapse hf hG hX c₀ hwM hw_col).2
    have hw_len' : genLength X w ≤ (q - 2) * n + 1 := hw_len
    have hmul : r * genLength X w ≤ r * ((q - 2) * n + 1) := Nat.mul_le_mul_left r hw_len'
    omega
  · have h2choose : 2 * r.choose 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have hr_le_n : r ≤ n := by
      rw [← hqr]
      exact Nat.le_mul_of_pos_left r (by omega)
    zify [hq2, hr_pos, hr_le_n] at h2choose ⊢
    have hqr_z : (q : ℤ) * r = n := by exact_mod_cast hqr
    nlinarith

/-- **Corollary 4.12** (`paper.md:454`): Every Černý type monoid `M` satisfies the Rank
Conjecture (Conjecture 3.2): `rt(M) ≤ (|S| - rk(M))^2`. -/
theorem cernyType_satisfies_rankConjecture [Finite S] {M : Submonoid (Function.End S)}
    (hM : IsCernyType M) :
    monoidRankThreshold M ≤ (Nat.card S - monoidRank M) ^ 2 := by
  rcases isCernyType_iff.1 hM with ⟨f, G, hf, hG, rfl⟩
  rw [cernyType_monoidRank_eq_index hf hG]
  have hrep := cernyType_monoidRankThreshold_le_repaired hf hG
  omega

/-- **Theorem 4.11 (Exact bound `(n - r)^2 / r + C_r^2` under repaired local-merge hypothesis)**:
Whenever a generating set `X` of `M = ⟨{f} ∪ G⟩` admits a single-coset collapsing word `w ∈ M`
of length `≤ (q - 1)^2` (repairing the refuted Eq. (29)), we obtain
`rt_X(M) ≤ (n - r)^2 / r + r.choose 2`. -/
theorem cernyType_rankThresholdOf_le_of_local_merge [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {X : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hX : Submonoid.closure X = cernyTypeMonoid f G)
    (c₀ : Quotient (cernyEquiv hf hG)) {w : Function.End S}
    (hwM : w ∈ cernyTypeMonoid f G) (hw_col : (w '' cernyClass hf hG c₀).ncard = 1)
    (hw_len : genLength X w ≤ (orderOf (cernyGen hf hG) - 1) ^ 2) :
    rankThresholdOf X (cernyTypeMonoid f G) ≤
      (Nat.card S - cernyIndex hf hG) ^ 2 / cernyIndex hf hG + (cernyIndex hf hG).choose 2 := by
  set n := Nat.card S
  set r := cernyIndex hf hG
  set q := orderOf (cernyGen hf hG)
  have hqr : q * r = n := cernyOrder_mul_cernyIndex hf hG
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  have hr_pos : 1 ≤ r := by
    have : 2 ≤ n := card_ge_two_of_isSimpleIdempotent hf
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.mul_zero] at hqr
    omega
  have hdiv : (n - r) ^ 2 / r = r * (q - 1) ^ 2 := by
    have hnr : (n - r) ^ 2 = r * (r * (q - 1) ^ 2) := by
      have hr_le : r ≤ n := by rw [← hqr]; exact Nat.le_mul_of_pos_left r (by omega)
      zify [hq2, hr_le, show 1 ≤ q by omega]
      have hqr_z : (q : ℤ) * r = n := by exact_mod_cast hqr
      nlinarith
    rw [hnr, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  have hlift : rankThresholdOf X (cernyTypeMonoid f G) ≤ r * genLength X w + r.choose 2 :=
    (cernyType_rankThresholdOf_le_of_coset_collapse hf hG hX c₀ hwM hw_col).2
  have hmul : r * genLength X w ≤ r * (q - 1) ^ 2 := Nat.mul_le_mul_left r hw_len
  omega

/-- **Theorem 4.11 (Unconditional exact bound for `q = 2`)**: When `orderOf (cernyGen hf hG) = 2`,
the sharper bound `rt(M) ≤ (n - r)^2 / r + r.choose 2` holds unconditionally over all generating
sets `X`. -/
theorem cernyType_monoidRankThreshold_le_of_order_two [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hq2 : orderOf (cernyGen hf hG) = 2) :
    monoidRankThreshold (cernyTypeMonoid f G) ≤
      (Nat.card S - cernyIndex hf hG) ^ 2 / cernyIndex hf hG + (cernyIndex hf hG).choose 2 := by
  apply monoidRankThreshold_le
  intro X _ hX
  rcases exists_coset_collapse_word_le hf hG hX with ⟨c₀, w, hwM, hw_col, hw_len⟩
  rw [hq2] at hw_len
  exact cernyType_rankThresholdOf_le_of_local_merge hf hG hX c₀ hwM hw_col
    (by rw [hq2]; simpa using hw_len)

/-- Unconditional upper bound `C_r(n) ≤ (n - r)^2` from Corollary 4.12. -/
theorem cernyFunction_le_rankConjecture (r n : ℕ) :
    cernyFunction r n ≤ (n - r) ^ 2 := by
  apply cernyFunction_le
  intro M hCT hrk
  have h := cernyType_satisfies_rankConjecture hCT
  simpa [hrk, Nat.card_fin] using h

/-- **Difference identity** (`paper.md:521`): for `r ≥ 1`, the difference between Theorem 4.11's
claimed upper bound `(n - r)^2 / r + C_r^2` and the lower bound `(n - r)^2 / r + (r - 1)` equals
`(r - 1).choose 2`, independent of `n`. -/
theorem cernyBounds_diff_eq {n r : ℕ} (hr : 1 ≤ r) :
    ((n - r) ^ 2 / r + r.choose 2) - ((n - r) ^ 2 / r + (r - 1)) = (r - 1).choose 2 := by
  have hchoose : r.choose 2 = (r - 1).choose 2 + (r - 1) := by
    rcases Nat.exists_eq_add_of_le hr with ⟨m, rfl⟩
    rw [Nat.add_comm 1 m, Nat.choose_succ_succ m 1, Nat.choose_one_right,
      Nat.add_sub_cancel, Nat.add_comm]
  omega

end SingleCosetCollapseAndCorollary412

end Papers.arxiv_2501_19166
