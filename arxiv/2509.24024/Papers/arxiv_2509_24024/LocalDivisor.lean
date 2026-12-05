module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.WellFounded

/-!
# Diekert–Kufleitner Local Divisor and `PastLTLMod` Relativization Combinators

This module provides the finite-monoid algebraic infrastructure (`LocalMonoid`,
`IsAperiodicMonoid`, `EverySubgroupSolvable`, `LocalDivisor`, and preservation under surjective
homomorphisms and local divisors) together with `PastLTLMod` substitution (`subst`),
stop-relativization (`relAfterStop`), and subword-relativization (`relAt`) combinators used in
`Papers.arxiv_2509_24024.KampAndSolvable` and `Papers.arxiv_2509_24024.KampTheorem`.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Logic.WordMSO PastLTLMod

/-! ### Local submonoids, aperiodicity, solvable subgroups, and local divisors -/

/-- The local submonoid `e M e = { x ∈ M | e x = x ∧ x e = x }` at an idempotent `e ∈ M`. -/
@[ext]
structure LocalMonoid {M : Type*} [Monoid M] (e : M) (he : e * e = e) where
  /-- Underlying element of `M`. -/
  val : M
  /-- Left absorption by `e`. -/
  left_eq : e * val = val
  /-- Right absorption by `e`. -/
  right_eq : val * e = val

instance {M : Type*} [Monoid M] {e : M} {he : e * e = e} : Monoid (LocalMonoid e he) where
  one := ⟨e, he, he⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.left_eq], by rw [mul_assoc, y.right_eq]⟩
  one_mul x := LocalMonoid.ext x.left_eq
  mul_one x := LocalMonoid.ext x.right_eq
  mul_assoc x y z := LocalMonoid.ext (mul_assoc x.val y.val z.val)

instance {M : Type*} [Monoid M] [Finite M] {e : M} {he : e * e = e} :
    Finite (LocalMonoid e he) :=
  Finite.of_injective LocalMonoid.val fun _ _ h => LocalMonoid.ext h

/-- A monoid `M` is aperiodic if every element eventually stabilizes: `∀ x, ∃ n, x^(n+1) = x^n`. -/
@[expose]
def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ x : M, ∃ n : ℕ, x ^ (n + 1) = x ^ n

/-- Every maximal subgroup `(e M e)ˣ` of `M` is solvable. -/
@[expose]
def EverySubgroupSolvable (M : Type*) [Monoid M] : Prop :=
  ∀ (e : M) (he : e * e = e), Group.IsSolvable (Units (LocalMonoid e he))

private theorem localMonoid_pow_val {M : Type*} [Monoid M] {e : M} {he : e * e = e}
    (x : LocalMonoid e he) (k : ℕ) (hk : 0 < k) : (x ^ k).val = x.val ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp [pow_one]
    | succ m ih =>
      rw [pow_succ x, pow_succ x.val]
      change (x ^ (m + 1)).val * x.val = _
      rw [ih (Nat.succ_pos m)]

/-- In an aperiodic monoid, every maximal subgroup `(e M e)ˣ` is trivial (`Subsingleton`). -/
theorem IsAperiodicMonoid.subsingleton_localUnits {M : Type*} [Monoid M]
    (h : IsAperiodicMonoid M) (e : M) (he : e * e = e) :
    Subsingleton (Units (LocalMonoid e he)) := by
  refine ⟨fun u v => ?_⟩
  have hone : ∀ w : Units (LocalMonoid e he), w = 1 := by
    intro w
    obtain ⟨n, hn⟩ := h w.val.val
    have hpow : w ^ (n + 1) = w ^ n := by
      apply Units.ext
      apply LocalMonoid.ext
      change (w.val ^ (n + 1)).val = (w.val ^ n).val
      cases n with
      | zero =>
        simp only [zero_add, pow_one, pow_zero] at hn ⊢
        have h1 : w.val.val = e := by
          have := congrArg (e * ·) hn
          simpa [w.val.left_eq, mul_one] using this
        exact h1
      | succ k =>
        rw [localMonoid_pow_val _ _ (Nat.succ_pos _), localMonoid_pow_val _ _ (Nat.succ_pos _)]
        exact hn
    have := congrArg ((w ^ n)⁻¹ * ·) hpow
    simpa [pow_succ, inv_mul_cancel_left, inv_mul_cancel] using this
  rw [hone u, hone v]

/-- Every aperiodic monoid has all maximal subgroups solvable. -/
theorem IsAperiodicMonoid.everySubgroupSolvable {M : Type*} [Monoid M]
    (h : IsAperiodicMonoid M) : EverySubgroupSolvable M := fun e he => by
  have := h.subsingleton_localUnits e he
  infer_instance

/-- Every element of a finite semigroup has a positive idempotent power. -/
private theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ k : ℕ, 0 < k ∧ x ^ k * x ^ k = x ^ k := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ (n + 1))
  wlog hlt : a < b generalizing a b
  · exact this b a (Ne.symm hne) hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let p := b - a
  have hp : 0 < p := by omega
  have hstep : ∀ t : ℕ, x ^ (a + 1 + t * p) = x ^ (a + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have : a + 1 + (t + 1) * p = a + 1 + t * p + p := by ring
      rw [this, pow_add, ih, ← pow_add]
      have hbp : a + 1 + p = b + 1 := by omega
      rw [hbp, ← hab]
  have hge : ∀ m ≥ a + 1, x ^ (m + p) = x ^ m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h1 : x ^ (r + (a + 1) + p) = x ^ r * x ^ (a + 1 + p) := by
      rw [← pow_add]; congr 1; omega
    have h2 : a + 1 + p = b + 1 := by omega
    rw [h1, h2, ← hab, ← pow_add]
  have hmult : ∀ m ≥ a + 1, ∀ t : ℕ, x ^ (m + t * p) = x ^ m := by
    intro m hm t
    induction t with
    | zero => simp
    | succ t ih =>
      have : m + (t + 1) * p = (m + t * p) + p := by ring
      rw [this, hge _ (by omega), ih]
  refine ⟨(a + 1) * p, Nat.mul_pos (Nat.succ_pos a) hp, ?_⟩
  rw [← pow_add]
  have h1 : a + 1 ≤ (a + 1) * p := Nat.le_mul_of_pos_right _ hp
  exact hmult _ h1 (a + 1)

/-- In a finite monoid, if every maximal subgroup `(e M e)ˣ` is trivial, then `M` is aperiodic. -/
theorem isAperiodicMonoid_of_subsingleton_localUnits {M : Type*} [Monoid M] [Finite M]
    (h : ∀ (e : M) (he : e * e = e), Subsingleton (Units (LocalMonoid e he))) :
    IsAperiodicMonoid M := by
  intro x
  obtain ⟨k, hk, he⟩ := exists_idempotent_pow x
  let e := x ^ k
  have hee : e * e = e := he
  let y : LocalMonoid e hee := ⟨e * x, by rw [← mul_assoc, hee], by
    have hcomm : x * e = e * x := by
      change x * x ^ k = x ^ k * x
      rw [← pow_succ', ← pow_succ]
    rw [mul_assoc, hcomm, ← mul_assoc, hee]⟩
  have hy_pow : ∀ m : ℕ, (y ^ (m + 1)).val = e * x ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [y]
    | succ m ih =>
      rw [pow_succ]
      change (y ^ (m + 1)).val * (e * x) = _
      rw [ih]
      have hcomm : x ^ (m + 1) * e = e * x ^ (m + 1) := by
        change x ^ (m + 1) * x ^ k = x ^ k * x ^ (m + 1)
        rw [← pow_add, ← pow_add, add_comm]
      rw [← mul_assoc, mul_assoc e (x ^ (m + 1)) e, hcomm, ← mul_assoc, hee, mul_assoc, ← pow_succ]
  have hyk : y ^ k = 1 := by
    apply LocalMonoid.ext
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hy_pow m]
    exact hee
  let u : Units (LocalMonoid e hee) :=
    ⟨y, y ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel hk, hyk],
      by rw [← pow_succ, Nat.sub_add_cancel hk, hyk]⟩
  have hu1 : u = 1 := Subsingleton.elim u 1
  have hy1 : y.val = e := congrArg (fun z : Units (LocalMonoid e hee) => z.val.val) hu1
  refine ⟨k, ?_⟩
  rw [pow_succ]
  exact hy1

/-- Lifting a maximal subgroup through a surjective homomorphism of finite monoids:
for any surjective `π : S →* N` and idempotent `e ∈ N`, there exists an idempotent `f ∈ S` and
a subgroup `H ≤ (f S f)ˣ` mapping surjectively onto `(e N e)ˣ`. -/
private theorem exists_subgroup_surjective_of_surjective_hom {S N : Type*} [Monoid S] [Monoid N]
    [Finite S] [Finite N] (π : S →* N) (hsurj : Function.Surjective π)
    (e : N) (he : e * e = e) :
    ∃ (f : S) (hf : f * f = f) (H : Subgroup (Units (LocalMonoid f hf)))
      (φ : H →* Units (LocalMonoid e he)), Function.Surjective φ := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite N
  let Gset : Set N := Set.range (fun u : Units (LocalMonoid e he) => u.val.val)
  let Good (K : Finset S) : Prop :=
    K.Nonempty ∧
    (∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) ∧
    (∀ x ∈ K, π x ∈ Gset) ∧
    (∀ g ∈ Gset, ∃ x ∈ K, π x = g)
  let K₀ : Finset S := Finset.univ.filter (fun s => π s ∈ Gset)
  have hK₀ : Good K₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hsurj e
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, hs.symm⟩⟩⟩
    · intro x hx y hy
      obtain ⟨ux, hux⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨uy, huy⟩ := (Finset.mem_filter.mp hy).2
      dsimp only at hux huy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ux * uy, ?_⟩⟩
      change (ux.val.val) * (uy.val.val) = π (x * y)
      rw [hux, huy, map_mul]
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro g hg
      obtain ⟨s, hs⟩ := hsurj g
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hg⟩, hs⟩
  -- Pick a `Good` finset `I` of minimal cardinality.
  let P : ℕ → Prop := fun k => ∃ K : Finset S, Good K ∧ K.card = k
  have hP : ∃ k, P k := ⟨K₀.card, K₀, hK₀, rfl⟩
  let kmin := Nat.find hP
  obtain ⟨I, hI, hIcard⟩ := Nat.find_spec hP
  have hImin : ∀ K : Finset S, K ⊆ I → Good K → K = I := by
    intro K hsub hK
    have hle : kmin ≤ K.card := Nat.find_min' hP ⟨K, hK, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hpow_mem : ∀ x ∈ I, ∀ k : ℕ, 0 < k → x ^ k ∈ I := by
    intro x hx k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ]; exact hI.2.1 _ ih _ hx
  -- Every idempotent `f ∈ I` is a two-sided identity of `I`.
  have hidemp_id : ∀ f ∈ I, f * f = f → ∀ y ∈ I, f * y = y ∧ y * f = y := by
    intro f hf hff
    have hπf : π f = e := by
      obtain ⟨u, hu⟩ := hI.2.2.1 f hf
      dsimp only at hu
      have hu2 : u * u = u := by
        apply Units.ext; apply LocalMonoid.ext
        change u.val.val * u.val.val = u.val.val
        rw [hu, ← map_mul, hff]
      have hu1 : u = 1 := mul_right_cancel (b := u) (by simpa using hu2)
      rw [← hu, hu1]; rfl
    let I' : Finset S := I.image (fun y => f * y * f)
    have hI'sub : I' ⊆ I := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hI.2.1 _ (hI.2.1 _ hf _ hy) _ hf
    have hI'good : Good I' := by
      refine ⟨⟨f, Finset.mem_image.mpr ⟨f, hf, by rw [hff, hff]⟩⟩, ?_, ?_, ?_⟩
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        refine Finset.mem_image.mpr ⟨x * f * y, hI.2.1 _ (hI.2.1 _ hx _ hf) _ hy, ?_⟩
        simp only [mul_assoc]
        have : f * (x * (f * (f * (y * f)))) = f * (x * (f * (y * f))) := by
          rw [← mul_assoc f f, hff]
        simpa [mul_assoc] using this.symm
      · intro z hz; exact hI.2.2.1 z (hI'sub hz)
      · intro g hg
        obtain ⟨y, hy, hπy⟩ := hI.2.2.2 g hg
        obtain ⟨u, hu⟩ := hg
        refine ⟨f * y * f, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
        rw [map_mul, map_mul, hπf, hπy, ← hu]
        rw [u.val.left_eq, u.val.right_eq]
    have hI'eq : I' = I := hImin I' hI'sub hI'good
    intro y hy
    have hy' : y ∈ I' := hI'eq ▸ hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy'
    exact ⟨by rw [← mul_assoc, ← mul_assoc, hff], by rw [mul_assoc, hff]⟩
  -- Pick one idempotent `f ∈ I`; every `x ∈ I` has a positive power equal to `f`!
  obtain ⟨x₀, hx₀⟩ := hI.1
  obtain ⟨k₀, hk₀, hfk₀⟩ := exists_idempotent_pow x₀
  let f := x₀ ^ k₀
  have hf_mem : f ∈ I := hpow_mem x₀ hx₀ k₀ hk₀
  have hf_id : ∀ y ∈ I, f * y = y ∧ y * f = y := hidemp_id f hf_mem hfk₀
  have hx_pow_f : ∀ x ∈ I, ∃ m : ℕ, 0 < m ∧ x ^ m = f := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := exists_idempotent_pow x
    have hxm_mem : x ^ m ∈ I := hpow_mem x hx m hm
    have h1 := (hidemp_id _ hxm_mem hxm f hf_mem).2
    have h2 := (hf_id _ hxm_mem).1
    exact ⟨m, hm, by rw [← h2, h1]⟩
  -- Every `x ∈ I` yields a unit in `LocalMonoid f hfk₀`.
  let toLocal (x : S) (hx : x ∈ I) : LocalMonoid f hfk₀ :=
    ⟨x, (hf_id x hx).1, (hf_id x hx).2⟩
  let toUnit (x : S) (hx : x ∈ I) : Units (LocalMonoid f hfk₀) :=
    let m := (hx_pow_f x hx).choose
    have hm : 0 < m := (hx_pow_f x hx).choose_spec.1
    have hxm : x ^ m = f := (hx_pow_f x hx).choose_spec.2
    ⟨toLocal x hx, (toLocal x hx) ^ (m - 1),
      by
        apply LocalMonoid.ext
        rw [← pow_succ', Nat.sub_add_cancel hm, localMonoid_pow_val _ _ hm]
        exact hxm,
      by
        apply LocalMonoid.ext
        rw [← pow_succ, Nat.sub_add_cancel hm, localMonoid_pow_val _ _ hm]
        exact hxm⟩
  let H : Subgroup (Units (LocalMonoid f hfk₀)) :=
    { carrier := { u | u.val.val ∈ I }
      one_mem' := hf_mem
      mul_mem' := fun hx hy => hI.2.1 _ hx _ hy
      inv_mem' := by
        intro u hu
        have hu_eq : u = toUnit u.val.val hu := Units.ext (LocalMonoid.ext rfl)
        rw [hu_eq]
        change ((toLocal u.val.val hu) ^ ((hx_pow_f u.val.val hu).choose - 1)).val ∈ I
        cases hm : (hx_pow_f u.val.val hu).choose - 1 with
        | zero => exact hf_mem
        | succ k =>
          rw [localMonoid_pow_val _ _ (Nat.succ_pos k)]
          exact hpow_mem _ hu (k + 1) (Nat.succ_pos k) }
  have huniq_G : ∀ s ∈ I, ∃! u : Units (LocalMonoid e he), u.val.val = π s := by
    intro s hs
    obtain ⟨u, hu⟩ := hI.2.2.1 s hs
    exact ⟨u, hu, fun v hv => Units.ext (LocalMonoid.ext (hv.trans hu.symm))⟩
  let φfun : H → Units (LocalMonoid e he) := fun h => (huniq_G h.1.val.val h.2).choose
  have hφ_val : ∀ h : H, (φfun h).val.val = π h.1.val.val :=
    fun h => (huniq_G h.1.val.val h.2).choose_spec.1
  let φ : H →* Units (LocalMonoid e he) :=
    { toFun := φfun
      map_one' := by
        apply Units.ext; apply LocalMonoid.ext
        rw [hφ_val]
        change π f = e
        obtain ⟨u, hu⟩ := hI.2.2.1 f hf_mem
        dsimp only at hu
        have hu2 : u * u = u := by
          apply Units.ext; apply LocalMonoid.ext
          change u.val.val * u.val.val = u.val.val
          rw [hu, ← map_mul, hfk₀]
        have hu1 : u = 1 := mul_right_cancel (b := u) (by simpa using hu2)
        rw [← hu, hu1]; rfl
      map_mul' := fun a b => by
        apply Units.ext; apply LocalMonoid.ext
        change (φfun (a * b)).val.val = (φfun a).val.val * (φfun b).val.val
        rw [hφ_val, hφ_val, hφ_val]
        exact map_mul π a.1.val.val b.1.val.val }
  refine ⟨f, hfk₀, H, φ, ?_⟩
  intro u
  obtain ⟨s, hs, hπs⟩ := hI.2.2.2 u.val.val ⟨u, rfl⟩
  refine ⟨⟨toUnit s hs, hs⟩, ?_⟩
  apply Units.ext; apply LocalMonoid.ext
  change (φfun ⟨toUnit s hs, hs⟩).val.val = u.val.val
  rw [hφ_val]
  exact hπs

/-- `IsAperiodicMonoid` is preserved under surjective homomorphisms of finite monoids. -/
theorem isAperiodicMonoid_of_surjective_hom {S N : Type*} [Monoid S] [Monoid N]
    [Finite S] [Finite N] (π : S →* N) (hsurj : Function.Surjective π)
    (hS : IsAperiodicMonoid S) : IsAperiodicMonoid N := by
  refine isAperiodicMonoid_of_subsingleton_localUnits fun e he => ?_
  obtain ⟨f, hf, H, φ, hφ⟩ := exists_subgroup_surjective_of_surjective_hom π hsurj e he
  have := hS.subsingleton_localUnits f hf
  refine ⟨fun u v => ?_⟩
  obtain ⟨a, rfl⟩ := hφ u
  obtain ⟨b, rfl⟩ := hφ v
  congr 1
  exact Subtype.ext (Subsingleton.elim a.1 b.1)

/-- `EverySubgroupSolvable` is preserved under surjective homomorphisms of finite monoids. -/
theorem everySubgroupSolvable_of_surjective_hom {S N : Type*} [Monoid S] [Monoid N]
    [Finite S] [Finite N] (π : S →* N) (hsurj : Function.Surjective π)
    (hS : EverySubgroupSolvable S) : EverySubgroupSolvable N := by
  intro e he
  obtain ⟨f, hf, H, φ, hφ⟩ := exists_subgroup_surjective_of_surjective_hom π hsurj e he
  have := hS f hf
  exact Group.isSolvable_of_surjective hφ

/-- `IsAperiodicMonoid` is inherited by submonoids. -/
private theorem isAperiodicMonoid_submonoid {M : Type*} [Monoid M] (S : Submonoid M)
    (hM : IsAperiodicMonoid M) : IsAperiodicMonoid S := fun x => by
  obtain ⟨n, hn⟩ := hM x.1
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- `EverySubgroupSolvable` is inherited by submonoids. -/
private theorem everySubgroupSolvable_submonoid {M : Type*} [Monoid M] (S : Submonoid M)
    (hM : EverySubgroupSolvable M) : EverySubgroupSolvable S := fun e he => by
  have heM : e.1 * e.1 = e.1 := congrArg Subtype.val he
  have := hM e.1 heM
  let emb : Units (LocalMonoid e he) →* Units (LocalMonoid e.1 heM) :=
    Units.map
      { toFun := fun x => ⟨x.val.1, congrArg Subtype.val x.left_eq,
          congrArg Subtype.val x.right_eq⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective emb := fun u v h => by
    apply Units.ext; apply LocalMonoid.ext; apply Subtype.ext
    exact congrArg (fun z : Units (LocalMonoid e.1 heM) => z.val.val) h
  exact Group.isSolvable_of_isSolvable_injective hinj

/-- The Diekert–Kufleitner local divisor `M_c = c M ∩ M c` with identity `c` and multiplication
`(x' c) ⋆ (c y') = x' c y'`. -/
@[ext]
structure LocalDivisor {M : Type*} [Monoid M] (c : M) where
  /-- Underlying element of `M`. -/
  val : M
  /-- Membership in `c M`. -/
  mem_right : ∃ u : M, val = c * u
  /-- Membership in `M c`. -/
  mem_left : ∃ v : M, val = v * c

/-- Multiplication on the Diekert–Kufleitner local divisor `LocalDivisor c`. -/
@[expose] noncomputable def localDivisorMul {M : Type*} [Monoid M] {c : M}
    (x y : LocalDivisor c) : LocalDivisor c :=
  ⟨x.mem_left.choose * c * y.mem_right.choose,
    ⟨x.mem_right.choose * y.mem_right.choose, by
      have h1 : x.mem_left.choose * c = c * x.mem_right.choose :=
        x.mem_left.choose_spec.symm.trans x.mem_right.choose_spec
      rw [h1, mul_assoc]⟩,
    ⟨x.mem_left.choose * y.mem_left.choose, by
      have h2 : c * y.mem_right.choose = y.mem_left.choose * c :=
        y.mem_right.choose_spec.symm.trans y.mem_left.choose_spec
      rw [mul_assoc, h2, ← mul_assoc]⟩⟩

private theorem localDivisorMul_val {M : Type*} [Monoid M] {c : M}
    (a b : LocalDivisor c) {va ub : M} (hva : a.val = va * c) (hub : b.val = c * ub) :
    (localDivisorMul a b).val = va * c * ub := by
  change a.mem_left.choose * c * b.mem_right.choose = va * c * ub
  rw [← a.mem_left.choose_spec, hva, mul_assoc, ← b.mem_right.choose_spec, hub, mul_assoc]

noncomputable instance {M : Type*} [Monoid M] (c : M) : Monoid (LocalDivisor c) where
  one := ⟨c, ⟨1, (mul_one c).symm⟩, ⟨1, (one_mul c).symm⟩⟩
  mul := localDivisorMul
  one_mul y := by
    apply LocalDivisor.ext
    exact (localDivisorMul_val ⟨c, ⟨1, (mul_one c).symm⟩, ⟨1, (one_mul c).symm⟩⟩ y
        (one_mul c).symm y.mem_right.choose_spec).trans
      (by rw [one_mul]; exact y.mem_right.choose_spec.symm)
  mul_one x := by
    apply LocalDivisor.ext
    exact (localDivisorMul_val x ⟨c, ⟨1, (mul_one c).symm⟩, ⟨1, (one_mul c).symm⟩⟩
        x.mem_left.choose_spec (mul_one c).symm).trans
      (by rw [mul_one]; exact x.mem_left.choose_spec.symm)
  mul_assoc x y z := by
    apply LocalDivisor.ext
    have hxy : (localDivisorMul x y).val = (x.mem_left.choose * y.mem_left.choose) * c := by
      have h0 := localDivisorMul_val x y x.mem_left.choose_spec y.mem_right.choose_spec
      have hy : c * y.mem_right.choose = y.mem_left.choose * c :=
        y.mem_right.choose_spec.symm.trans y.mem_left.choose_spec
      rw [h0, mul_assoc, hy, ← mul_assoc]
    have hyz : (localDivisorMul y z).val = c * (y.mem_right.choose * z.mem_right.choose) := by
      have h0 := localDivisorMul_val y z y.mem_left.choose_spec z.mem_right.choose_spec
      have hy : y.mem_left.choose * c = c * y.mem_right.choose :=
        y.mem_left.choose_spec.symm.trans y.mem_right.choose_spec
      rw [h0, hy, mul_assoc]
    have hl := localDivisorMul_val (localDivisorMul x y) z hxy z.mem_right.choose_spec
    have hr := localDivisorMul_val x (localDivisorMul y z) x.mem_left.choose_spec hyz
    change (localDivisorMul (localDivisorMul x y) z).val =
      (localDivisorMul x (localDivisorMul y z)).val
    rw [hl, hr]
    have hy : y.mem_left.choose * c = c * y.mem_right.choose :=
      y.mem_left.choose_spec.symm.trans y.mem_right.choose_spec
    calc x.mem_left.choose * y.mem_left.choose * c * z.mem_right.choose
        = x.mem_left.choose * (y.mem_left.choose * c) * z.mem_right.choose := by
            simp only [mul_assoc]
      _ = x.mem_left.choose * (c * y.mem_right.choose) * z.mem_right.choose := by rw [hy]
      _ = x.mem_left.choose * c * (y.mem_right.choose * z.mem_right.choose) := by
          simp only [mul_assoc]

theorem localDivisor_mul_val {M : Type*} [Monoid M] {c : M}
    (x y : LocalDivisor c) {vx uy : M} (hx : x.val = vx * c) (hy : y.val = c * uy) :
    (x * y).val = vx * c * uy :=
  localDivisorMul_val x y hx hy

instance {M : Type*} [Monoid M] [Finite M] (c : M) : Finite (LocalDivisor c) :=
  Finite.of_injective LocalDivisor.val fun _ _ h => LocalDivisor.ext h

/-- When `c` is not a unit in `M`, `1 ∉ LocalDivisor c`, so `|LocalDivisor c| < |M|`. -/
theorem card_localDivisor_lt {M : Type*} [Monoid M] [Fintype M] (c : M)
    [Fintype (LocalDivisor c)] (hnu : ¬ IsUnit c) :
    Fintype.card (LocalDivisor c) < Fintype.card M := by
  classical
  have hnot1 : (1 : M) ∉ Set.range (LocalDivisor.val (c := c)) := by
    rintro ⟨⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩, h1⟩
    dsimp only at h1
    rw [h1] at hu hv
    have huv : v = u := by
      calc v = v * 1 := (mul_one v).symm
        _ = v * (c * u) := by rw [hu]
        _ = (v * c) * u := (mul_assoc v c u).symm
        _ = 1 * u := by rw [← hv]
        _ = u := one_mul u
    exact hnu ⟨⟨c, u, hu.symm, huv ▸ hv.symm⟩, rfl⟩
  have hlt : (Finset.univ.image (LocalDivisor.val (c := c))).card < (Finset.univ : Finset M).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
      have : (1 : M) ∈ Finset.univ.image (LocalDivisor.val (c := c)) := heq ▸ Finset.mem_univ 1
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp this
      exact hnot1 ⟨x, hx⟩⟩)
  rw [Finset.card_image_of_injective _ (fun _ _ h => LocalDivisor.ext h)] at hlt
  simpa using hlt

/-- Submonoid `S_c = { u ∈ M | c * u ∈ M c }` mapping surjectively onto `LocalDivisor c`. -/
private def localDivisorSubmonoid {M : Type*} [Monoid M] (c : M) : Submonoid M where
  carrier := { u | ∃ v, c * u = v * c }
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ =>
    ⟨v₁ * v₂, by rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]⟩

private noncomputable def localDivisorHom {M : Type*} [Monoid M] (c : M) :
    localDivisorSubmonoid c →* LocalDivisor c where
  toFun u := ⟨c * u.1, ⟨u.1, rfl⟩, u.2⟩
  map_one' := LocalDivisor.ext (mul_one c)
  map_mul' u v := by
    apply LocalDivisor.ext
    obtain ⟨vu, hvu⟩ := u.2
    rw [localDivisor_mul_val _ _ hvu rfl]
    change c * (u.1 * v.1) = vu * c * v.1
    rw [← hvu, mul_assoc]

private theorem localDivisorHom_surjective {M : Type*} [Monoid M] (c : M) :
    Function.Surjective (localDivisorHom c) := by
  rintro ⟨x, ⟨u, rfl⟩, ⟨v, hv⟩⟩
  exact ⟨⟨u, ⟨v, hv⟩⟩, LocalDivisor.ext rfl⟩

/-- `LocalDivisor c` inherits aperiodicity from `M`. -/
theorem isAperiodicMonoid_localDivisor {M : Type*} [Monoid M] [Finite M] (c : M)
    (hM : IsAperiodicMonoid M) : IsAperiodicMonoid (LocalDivisor c) :=
  isAperiodicMonoid_of_surjective_hom (localDivisorHom c) (localDivisorHom_surjective c)
    (isAperiodicMonoid_submonoid _ hM)

/-- `LocalDivisor c` inherits solvable maximal subgroups from `M`. -/
theorem everySubgroupSolvable_localDivisor {M : Type*} [Monoid M] [Finite M] (c : M)
    (hM : EverySubgroupSolvable M) : EverySubgroupSolvable (LocalDivisor c) :=
  everySubgroupSolvable_of_surjective_hom (localDivisorHom c) (localDivisorHom_surjective c)
    (everySubgroupSolvable_submonoid _ hM)

/-! ### `PastLTLMod` fragments, substitution, stop-relativization, and subword-relativization -/

/-- Modular Past-LTL without monadic predicates (all `modCount` moduli positive). -/
@[expose] def IsPureModPast {α : Type*} : PastLTLMod α → Prop
  | .letter _ => True
  | .mon _ => False
  | .falsum => True
  | .imp φ ψ => IsPureModPast φ ∧ IsPureModPast ψ
  | .prev φ => IsPureModPast φ
  | .since φ ψ => IsPureModPast φ ∧ IsPureModPast ψ
  | .modCount p _ φ => 0 < p ∧ IsPureModPast φ

/-- Fragment predicate toggling between `IsPurePast` (`false`) and `IsPureModPast` (`true`). -/
@[expose] def IsAllowed {α : Type*} (allowMod : Bool) (φ : PastLTLMod α) : Prop :=
  if allowMod then IsPureModPast φ else φ.IsPurePast

/-- Every `IsPureModPast` formula satisfies `IsModValid`. -/
theorem IsPureModPast.isModValid {α : Type*} {φ : PastLTLMod α} (h : IsPureModPast φ) :
    φ.IsModValid := by
  induction φ with
  | letter _ | falsum => trivial
  | mon _ => exact h.elim
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prev _ ih => exact ih h
  | since _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | modCount _ _ _ ih => exact ⟨h.1, ih h.2⟩

/-- Every `IsPurePast` formula satisfies `IsPureModPast`. -/
theorem IsPurePast.isPureModPast {α : Type*} {φ : PastLTLMod α} (h : φ.IsPurePast) :
    IsPureModPast φ := by
  induction φ with
  | letter _ | falsum => trivial
  | mon _ | modCount _ _ _ => exact h.elim
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prev _ ih => exact ih h
  | since _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Every `IsAllowed b` formula satisfies `IsPureModPast`. -/
theorem IsAllowed.isPureModPast {α : Type*} {b : Bool} {φ : PastLTLMod α} (h : IsAllowed b φ) :
    IsPureModPast φ := by
  cases b with
  | false => exact IsPurePast.isPureModPast h
  | true => exact h

/-- Negation preserves `IsAllowed`. -/
theorem IsAllowed.not {α : Type*} {b : Bool} {φ : PastLTLMod α} (h : IsAllowed b φ) :
    IsAllowed b (PastLTLMod.not φ) := by
  cases b <;> exact ⟨h, trivial⟩

/-- Truth preserves `IsAllowed`. -/
theorem IsAllowed.top {α : Type*} (b : Bool) : IsAllowed b (PastLTLMod.top : PastLTLMod α) := by
  cases b <;> exact ⟨trivial, trivial⟩

/-- Disjunction preserves `IsAllowed`. -/
theorem IsAllowed.or {α : Type*} {b : Bool} {φ ψ : PastLTLMod α}
    (h₁ : IsAllowed b φ) (h₂ : IsAllowed b ψ) : IsAllowed b (PastLTLMod.or φ ψ) := by
  cases b <;> exact ⟨⟨h₁, trivial⟩, h₂⟩

/-- Conjunction preserves `IsAllowed`. -/
theorem IsAllowed.and {α : Type*} {b : Bool} {φ ψ : PastLTLMod α}
    (h₁ : IsAllowed b φ) (h₂ : IsAllowed b ψ) : IsAllowed b (PastLTLMod.and φ ψ) := by
  cases b <;> exact ⟨⟨h₁, ⟨h₂, trivial⟩⟩, trivial⟩

/-- Strict-past `once` preserves `IsAllowed`. -/
theorem IsAllowed.once {α : Type*} {b : Bool} {φ : PastLTLMod α} (h : IsAllowed b φ) :
    IsAllowed b (PastLTLMod.once φ) := by
  cases b with
  | false => exact ⟨IsAllowed.top false, h⟩
  | true => exact ⟨IsAllowed.top true, h⟩

/-- List disjunction preserves `IsAllowed`. -/
theorem IsAllowed.anyList {α : Type*} {b : Bool} {l : List (PastLTLMod α)}
    (h : ∀ φ ∈ l, IsAllowed b φ) : IsAllowed b (PastLTLMod.anyList l) := by
  induction l with
  | nil => cases b <;> trivial
  | cons φ fs ih =>
    exact IsAllowed.or (h φ (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- Conjunction of a list of `PastLTLMod` formulas. -/
@[expose] def allList {α : Type*} : List (PastLTLMod α) → PastLTLMod α
  | [] => PastLTLMod.top
  | φ :: fs => PastLTLMod.and φ (allList fs)

/-- Semantics of `allList`. -/
theorem eval_allList {α : Type*} (w : List α) (l : List (PastLTLMod α))
    (i : Fin w.length) :
    (allList l).eval w i ↔ ∀ φ ∈ l, φ.eval w i := by
  induction l with
  | nil => simp [allList]
  | cons φ fs ih => simp [allList, ih]

/-- List conjunction preserves `IsAllowed`. -/
theorem IsAllowed.allList {α : Type*} {b : Bool} {l : List (PastLTLMod α)}
    (h : ∀ φ ∈ l, IsAllowed b φ) : IsAllowed b (allList l) := by
  induction l with
  | nil => exact IsAllowed.top b
  | cons φ fs ih =>
    exact IsAllowed.and (h φ (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- Letter substitution for `PastLTLMod` formulas. -/
@[expose] def subst {α β : Type*} (f : β → PastLTLMod α) : PastLTLMod β → PastLTLMod α
  | .letter b => f b
  | .mon U => .mon U
  | .falsum => .falsum
  | .imp φ ψ => .imp (subst f φ) (subst f ψ)
  | .prev φ => .prev (subst f φ)
  | .since φ ψ => .since (subst f φ) (subst f ψ)
  | .modCount p r φ => .modCount p r (subst f φ)

/-- Substitution preserves `IsAllowed`. -/
theorem isAllowed_subst {α β : Type*} {b : Bool} {f : β → PastLTLMod α}
    (hf : ∀ x, IsAllowed b (f x)) {φ : PastLTLMod β} (hφ : IsAllowed b φ) :
    IsAllowed b (subst f φ) := by
  induction φ with
  | letter x => exact hf x
  | mon _ => cases b <;> exact hφ.elim
  | falsum => cases b <;> trivial
  | imp _ _ ih₁ ih₂ => cases b <;> exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | prev _ ih => cases b <;> exact ih hφ
  | since _ _ ih₁ ih₂ => cases b <;> exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | modCount _ _ _ ih => cases b <;> first | exact hφ.elim | exact ⟨hφ.1, ih hφ.2⟩

/-- Substituting `IsMonPast` formulas into a pure past formula preserves `IsMonPast`. -/
theorem isMonPast_subst {α β : Type*} {f : β → PastLTLMod α}
    (hf : ∀ x, (f x).IsMonPast) {φ : PastLTLMod β} (hφ : φ.IsPurePast) :
    (subst f φ).IsMonPast := by
  induction φ with
  | letter x => exact hf x
  | mon _ | modCount _ _ _ => exact hφ.elim
  | falsum => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | prev _ ih => exact ih hφ
  | since _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

/-- Semantic correctness of `subst`. -/
theorem eval_subst {α β : Type*} (f : β → PastLTLMod α) (w : List α) (v : List β)
    (hlen : v.length = w.length)
    (hmatch : ∀ (b : β) (i : Fin w.length),
      (f b).eval w i ↔ v[Fin.cast hlen.symm i] = b)
    (φ : PastLTLMod β) (i : Fin w.length) :
    (subst f φ).eval w i ↔ φ.eval v (Fin.cast hlen.symm i) := by
  induction φ generalizing i with
  | letter b => exact hmatch b i
  | mon U => simp [subst, PastLTLMod.eval_mon]
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp only [subst, PastLTLMod.eval_imp, ih₁, ih₂]
  | prev φ ih =>
    simp only [subst, PastLTLMod.eval_prev, Fin.val_cast]
    constructor <;> rintro ⟨h, hφ⟩
    · refine ⟨h, ?_⟩; exact (ih ⟨i.val - 1, by omega⟩).mp hφ
    · refine ⟨h, ?_⟩; exact (ih ⟨i.val - 1, by omega⟩).mpr hφ
  | since φ ψ ih₁ ih₂ =>
    simp only [subst, PastLTLMod.eval_since]
    constructor
    · rintro ⟨j, hji, hψ, hall⟩
      refine ⟨Fin.cast hlen.symm j, hji, (ih₂ j).mp hψ, fun k hjk hki => ?_⟩
      exact (ih₁ (Fin.cast hlen k)).mp (hall (Fin.cast hlen k) hjk hki)
    · rintro ⟨j, hji, hψ, hall⟩
      refine ⟨Fin.cast hlen j, hji, (ih₂ (Fin.cast hlen j)).mpr hψ, fun k hjk hki => ?_⟩
      exact (ih₁ k).mpr (hall (Fin.cast hlen.symm k) hjk hki)
  | modCount p r φ ih =>
    classical
    simp only [subst, PastLTLMod.eval_modCount]
    let e : Fin w.length ≃ Fin v.length := finCongr hlen.symm
    have heq : (Finset.univ.filter (fun j : Fin w.length => j < i ∧ (subst f φ).eval w j)).map
        e.toEmbedding =
        Finset.univ.filter (fun j : Fin v.length => j < Fin.cast hlen.symm i ∧ φ.eval v j) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨k, ⟨hki, hkφ⟩, rfl⟩
        exact ⟨hki, (ih k).mp hkφ⟩
      · rintro ⟨hji, hjφ⟩
        refine ⟨e.symm j, ⟨hji, (ih (e.symm j)).mpr (by simpa [e] using hjφ)⟩, e.apply_symm_apply j⟩
    rw [← Finset.card_map e.toEmbedding, heq]

/-- Relativize a `PastLTLMod` formula to the factor strictly after the last `stop` position. -/
@[expose] def relAfterStop {α : Type*} (stop : PastLTLMod α) : PastLTLMod α → PastLTLMod α
  | .letter a => .letter a
  | .mon U => .mon U
  | .falsum => .falsum
  | .imp φ ψ => .imp (relAfterStop stop φ) (relAfterStop stop ψ)
  | .prev φ => .prev (PastLTLMod.and (PastLTLMod.not stop) (relAfterStop stop φ))
  | .since φ ψ =>
      .since (PastLTLMod.and (PastLTLMod.not stop) (relAfterStop stop φ))
        (PastLTLMod.and (PastLTLMod.not stop) (relAfterStop stop ψ))
  | .modCount p r φ =>
      let φ' := relAfterStop stop φ
      PastLTLMod.or
        (PastLTLMod.and (PastLTLMod.not (PastLTLMod.once stop)) (.modCount p r φ'))
        (PastLTLMod.anyList ((List.finRange p).map fun r₁ =>
          PastLTLMod.and (.modCount p ((r₁.val + r) % p) φ')
            (.since (PastLTLMod.not stop) (PastLTLMod.and stop
              (PastLTLMod.or
                (PastLTLMod.and φ' (.modCount p ((r₁.val + p - 1) % p) φ'))
                (PastLTLMod.and (PastLTLMod.not φ') (.modCount p r₁.val φ')))))))

/-- `relAfterStop` preserves `IsAllowed`. -/
theorem isAllowed_relAfterStop {α : Type*} {b : Bool} {stop φ : PastLTLMod α}
    (hstop : IsAllowed b stop) (hφ : IsAllowed b φ) :
    IsAllowed b (relAfterStop stop φ) := by
  induction φ with
  | letter _ => cases b <;> trivial
  | mon _ => cases b <;> exact hφ.elim
  | falsum => cases b <;> trivial
  | imp _ _ ih₁ ih₂ => cases b <;> exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | prev _ ih =>
    have := IsAllowed.and hstop.not (ih (by cases b <;> exact hφ))
    cases b <;> exact this
  | since _ _ ih₁ ih₂ =>
    have h1 := IsAllowed.and hstop.not (ih₁ (by cases b <;> exact hφ.1))
    have h2 := IsAllowed.and hstop.not (ih₂ (by cases b <;> exact hφ.2))
    cases b <;> exact ⟨h1, h2⟩
  | modCount p r φ ih =>
    cases b with
    | false => exact hφ.elim
    | true =>
      have hφ' : IsPureModPast (relAfterStop stop φ) := ih hφ.2
      refine IsAllowed.or (IsAllowed.and hstop.once.not ⟨hφ.1, hφ'⟩)
        (IsAllowed.anyList fun ψ hψ => ?_)
      obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hψ
      exact IsAllowed.and ⟨hφ.1, hφ'⟩
        ⟨hstop.not, IsAllowed.and hstop
          (IsAllowed.or (IsAllowed.and hφ' ⟨hφ.1, hφ'⟩)
            (IsAllowed.and (IsAllowed.not (b := true) hφ') ⟨hφ.1, hφ'⟩))⟩

/-- Correctness of `relAfterStop`: if `k ≤ i` is a cut index such that `stop` holds at `k - 1`
(when `k > 0`) and fails on `[k, i)`, then `(relAfterStop stop φ).eval w i` equals
`φ.eval (w.drop k) ⟨i - k, ...⟩`. -/
theorem eval_relAfterStop {α : Type*} (stop : PastLTLMod α) (w : List α) (k : ℕ)
    (hstop_prev : 0 < k → ∀ hlt : k - 1 < w.length, stop.eval w ⟨k - 1, hlt⟩)
    (φ : PastLTLMod α) :
    ∀ (i : Fin w.length) (_hki : k ≤ i.val),
      (∀ j : Fin w.length, k ≤ j.val → j < i → ¬ stop.eval w j) →
      IsPureModPast φ →
      ((relAfterStop stop φ).eval w i ↔
        φ.eval (w.drop k) ⟨i.val - k, by simp; omega⟩) := by
  induction φ with
  | letter a =>
    intro i hki _ _
    simp [relAfterStop, PastLTLMod.eval_letter, List.getElem_drop, Nat.add_sub_cancel' hki]
  | mon U =>
    intro _ _ _ hpure
    exact hpure.elim
  | falsum => intro _ _ _ _; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro i hki hno hv
    simp only [relAfterStop, PastLTLMod.eval_imp, ih₁ i hki hno hv.1, ih₂ i hki hno hv.2]
  | prev φ ih =>
    intro i hki hno hv
    simp only [relAfterStop, PastLTLMod.eval_prev, eval_and, eval_not]
    constructor
    · rintro ⟨hipos, hns, hφ⟩
      have hik : k < i.val := by
        by_contra hle
        have heq : k = i.val := by omega
        have hidx : (⟨i.val - 1, by omega⟩ : Fin w.length) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        exact hns (hidx ▸ hstop_prev (by omega) (by omega))
      refine ⟨by omega, ?_⟩
      have h1 := (ih ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
        (fun j hkj hji =>
          hno j hkj (lt_trans hji (Fin.lt_def.mpr (by dsimp only; omega)))) hv).mp hφ
      have heq_idx : (⟨(⟨i.val - 1, by omega⟩ : Fin w.length).val - k, by simp; omega⟩ :
          Fin (w.drop k).length) = ⟨i.val - k - 1, by simp; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [heq_idx] at h1
    · rintro ⟨hpos, hφ⟩
      refine ⟨by omega,
        hno ⟨i.val - 1, by omega⟩ (by dsimp only; omega) (Fin.lt_def.mpr (by dsimp only; omega)),
        ?_⟩
      have h1 := (ih ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
        (fun j hkj hji => hno j hkj (lt_trans hji (Fin.lt_def.mpr (by dsimp only; omega)))) hv).mpr
      have heq_idx : (⟨(⟨i.val - 1, by omega⟩ : Fin w.length).val - k, by simp; omega⟩ :
          Fin (w.drop k).length) = ⟨i.val - k - 1, by simp; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact h1 (by rwa [heq_idx])
  | since φ ψ ih₁ ih₂ =>
    intro i hki hno hv
    simp only [relAfterStop, PastLTLMod.eval_since, eval_and, eval_not]
    constructor
    · rintro ⟨j, hji, ⟨hnsj, hψ⟩, hall⟩
      have hkj : k ≤ j.val := by
        by_contra hlt
        have hkpos : 0 < k := by omega
        by_cases hjm : j.val = k - 1
        · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext hjm
          exact hnsj (hj_eq ▸ hstop_prev hkpos (by omega))
        · have hkm_gt : j < ⟨k - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp only; omega)
          have hkm_lt : ⟨k - 1, by omega⟩ < i := Fin.lt_def.mpr (by dsimp only; omega)
          exact (hall ⟨k - 1, by omega⟩ hkm_gt hkm_lt).1 (hstop_prev hkpos (by omega))
      refine ⟨⟨j.val - k, by simp; omega⟩,
        Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp hji; omega),
        (ih₂ j hkj (fun t hkt htj => hno t hkt (lt_trans htj hji)) hv.2).mp hψ,
        fun t hjt hti => ?_⟩
      let t' : Fin w.length := ⟨t.val + k, by have := t.isLt; simp at this; omega⟩
      have hjt' : j < t' :=
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hjt; dsimp only [t'] at *; omega)
      have ht'i : t' < i :=
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hti; dsimp only [t'] at *; omega)
      have h1 := (ih₁ t' (by dsimp only [t']; omega)
        (fun u hku hut => hno u hku (lt_trans hut ht'i)) hv.1).mp (hall t' hjt' ht'i).2
      have hteq : (⟨t'.val - k, by simp; omega⟩ : Fin (w.drop k).length) = t :=
        Fin.ext (by dsimp only [t']; omega)
      rwa [hteq] at h1
    · rintro ⟨j, hji, hψ, hall⟩
      let j' : Fin w.length := ⟨j.val + k, by have := j.isLt; simp at this; omega⟩
      have hj'i : j' < i :=
        Fin.lt_def.mpr (by have := Fin.lt_def.mp hji; dsimp only [j'] at *; omega)
      have hjeq : (⟨j'.val - k, by simp; omega⟩ : Fin (w.drop k).length) = j :=
        Fin.ext (by dsimp only [j']; omega)
      refine ⟨j', hj'i, ⟨hno j' (by dsimp only [j']; omega) hj'i,
        (ih₂ j' (by dsimp only [j']; omega)
          (fun t hkt htj => hno t hkt (lt_trans htj hj'i)) hv.2).mpr
          (hjeq.symm ▸ hψ)⟩, fun t hj't hti => ?_⟩
      have hkt : k ≤ t.val := by have := Fin.lt_def.mp hj't; dsimp only [j'] at this; omega
      refine ⟨hno t hkt hti,
        (ih₁ t hkt (fun u hku hut => hno u hku (lt_trans hut hti)) hv.1).mpr ?_⟩
      exact hall ⟨t.val - k, by simp; omega⟩
        (Fin.lt_def.mpr (by have := Fin.lt_def.mp hj't; dsimp only [j'] at this ⊢; omega))
        (Fin.lt_def.mpr (by have := Fin.lt_def.mp hti; dsimp only; omega))
  | modCount p r φ ih =>
    intro i hki hno hv
    classical
    obtain ⟨hp, hφv⟩ := hv
    set φ' := relAfterStop stop φ
    -- Relate the filter set on `w.drop k` to the range `[k, i)` in `w`.
    let S_drop := Finset.univ.filter (fun j : Fin (w.drop k).length =>
      j < ⟨i.val - k, by simp; omega⟩ ∧ φ.eval (w.drop k) j)
    let S_mid := Finset.univ.filter (fun j : Fin w.length =>
      k ≤ j.val ∧ j < i ∧ φ'.eval w j)
    have hcard_mid : S_mid.card = S_drop.card := by
      let emb : Fin (w.drop k).length ↪ Fin w.length :=
        ⟨fun j => ⟨j.val + k, by have := j.isLt; simp at this; omega⟩,
          fun a b hab => Fin.ext (by
            have hval := congrArg Fin.val hab
            dsimp only at hval
            omega)⟩
      have hemb : ∀ j, emb j = ⟨j.val + k, by have := j.isLt; simp at this; omega⟩ := fun _ => rfl
      have hmap : S_drop.map emb = S_mid := by
        ext j
        simp only [Finset.mem_map, S_drop, S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨hai, haφ⟩, rfl⟩
          rw [hemb]
          have haji : (⟨a.val + k, by have := a.isLt; simp at this; omega⟩ : Fin w.length) < i :=
            Fin.lt_def.mpr (by have := Fin.lt_def.mp hai; dsimp only at *; omega)
          refine ⟨by dsimp only; omega, haji, (ih _ (by dsimp only; omega)
            (fun t hkt hta => hno t hkt (lt_trans hta haji)) hφv).mpr ?_⟩
          have haeq : (⟨(⟨a.val + k,
              by have := a.isLt; simp at this; omega⟩ : Fin w.length).val - k,
              by simp only [List.length_drop]; have := a.isLt; simp at this; omega⟩ :
              Fin (w.drop k).length) = a := Fin.ext (by dsimp only; omega)
          rwa [haeq]
        · rintro ⟨hkj, hji, hjφ'⟩
          refine ⟨⟨j.val - k, by simp; omega⟩,
            ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp hji; dsimp only; omega),
              (ih j hkj (fun t hkt htj => hno t hkt (lt_trans htj hji)) hφv).mp hjφ'⟩, ?_⟩
          rw [hemb]; exact Fin.ext (by dsimp only; omega)
      rw [← hmap, Finset.card_map]
    simp only [relAfterStop, eval_or, eval_and, eval_not, eval_once, eval_anyList, List.mem_map,
      List.mem_finRange, true_and, PastLTLMod.eval_modCount]
    rw [← hcard_mid]
    by_cases hk0 : k = 0
    · subst hk0
      have hnostop_all : ¬ ∃ j : Fin w.length, j < i ∧ stop.eval w j := by
        rintro ⟨j, hji, hjs⟩; exact hno j (Nat.zero_le _) hji hjs
      have hSm_eq : S_mid = Finset.univ.filter (fun j : Fin w.length => j < i ∧ φ'.eval w j) := by
        ext j; simp [S_mid]
      rw [hSm_eq]
      constructor
      · rintro (⟨_, hmod⟩ | ⟨_, ⟨r₁, rfl⟩, hbody⟩)
        · exact hmod
        · simp only [eval_and, eval_or, eval_not, PastLTLMod.eval_modCount,
            PastLTLMod.eval_since] at hbody
          rcases hbody with ⟨_, j, hji, ⟨hjs, _⟩, _⟩
          exact (hnostop_all ⟨j, hji, hjs⟩).elim
      · intro hmod
        exact Or.inl ⟨hnostop_all, hmod⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let j₀ : Fin w.length := ⟨k - 1, by omega⟩
      have hj₀_lt : j₀ < i := Fin.lt_def.mpr (by dsimp only [j₀]; omega)
      have hj₀_stop : stop.eval w j₀ := hstop_prev hkpos (by omega)
      have hlast_uniq : ∀ j : Fin w.length,
          (j < i ∧ stop.eval w j ∧ ∀ t : Fin w.length, j < t → t < i → ¬ stop.eval w t) ↔
            j = j₀ := by
        intro j
        constructor
        · rintro ⟨hji, hjs, hall⟩
          by_contra hne
          rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : j.val ≠ j₀.val) with hlt | hgt
          · exact hall j₀ (Fin.lt_def.mpr hlt) hj₀_lt hj₀_stop
          · exact hno j (by dsimp only [j₀] at hgt; omega) hji hjs
        · rintro rfl
          exact ⟨hj₀_lt, hj₀_stop, fun t hjt hti =>
            hno t (by have := Fin.lt_def.mp hjt; dsimp only [j₀] at this; omega) hti⟩
      let S_all := Finset.univ.filter (fun j : Fin w.length => j < i ∧ φ'.eval w j)
      let S_le := Finset.univ.filter (fun j : Fin w.length => j.val < k ∧ φ'.eval w j)
      let S_lt0 := Finset.univ.filter (fun j : Fin w.length => j < j₀ ∧ φ'.eval w j)
      have hsplit : S_all.card = S_le.card + S_mid.card := by
        have hunion : S_all = S_le ∪ S_mid := by
          ext j
          simp only [S_all, S_le, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hji, hφ'⟩
            by_cases hjk : j.val < k
            · exact Or.inl ⟨hjk, hφ'⟩
            · exact Or.inr ⟨not_lt.mp hjk, hji, hφ'⟩
          · rintro (⟨hjk, hφ'⟩ | ⟨_, hji, hφ'⟩)
            · exact ⟨Fin.lt_def.mpr (by omega), hφ'⟩
            · exact ⟨hji, hφ'⟩
        have hdisj : Disjoint S_le S_mid := Finset.disjoint_left.mpr fun j hj1 hj2 => by
          have h1 := (Finset.mem_filter.mp hj1).2.1
          have h2 := (Finset.mem_filter.mp hj2).2.1
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hSle_card : S_le.card = S_lt0.card + (if φ'.eval w j₀ then 1 else 0) := by
        by_cases hφ0 : φ'.eval w j₀
        · have heq : S_le = insert j₀ S_lt0 := by
            ext j
            simp only [S_le, S_lt0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.lt_def]
            constructor
            · rintro ⟨hjk, hjφ⟩
              by_cases hj : j.val = k - 1
              · exact Or.inl (Fin.ext (by dsimp only [j₀]; omega))
              · exact Or.inr ⟨by dsimp only [j₀]; omega, hjφ⟩
            · rintro (rfl | ⟨hlt, hjφ⟩)
              · exact ⟨by dsimp only [j₀]; omega, hφ0⟩
              · exact ⟨by dsimp only [j₀] at hlt; omega, hjφ⟩
          have hnotmem : j₀ ∉ S_lt0 := by simp [S_lt0]
          rw [heq, Finset.card_insert_of_notMem hnotmem]
          simp only [hφ0, ↓reduceIte]
        · have heq : S_le = S_lt0 := by
            ext j
            simp only [S_le, S_lt0, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            constructor
            · rintro ⟨hjk, hjφ⟩
              refine ⟨?_, hjφ⟩
              by_contra hge
              have hjeq : j = j₀ := Fin.ext (by dsimp only [j₀] at hge ⊢; omega)
              exact hφ0 (hjeq ▸ hjφ)
            · rintro ⟨hlt, hjφ⟩; exact ⟨by dsimp only [j₀] at hlt; omega, hjφ⟩
          rw [heq]
          simp only [hφ0, ↓reduceIte, add_zero]
      have hcheck_le : ∀ r₁ : Fin p,
          ((φ'.eval w j₀ ∧ S_lt0.card % p = (r₁.val + p - 1) % p % p) ∨
            (¬ φ'.eval w j₀ ∧ S_lt0.card % p = r₁.val % p)) ↔ S_le.card % p = r₁.val := by
        intro r₁
        rw [hSle_card]
        by_cases hφ0 : φ'.eval w j₀
        · simp only [hφ0, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte,
            Nat.mod_mod]
          have hr₁ := r₁.isLt
          constructor <;> intro h
          · rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]
            have : r₁.val + p - 1 + 1 = r₁.val + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr₁]
          · have hsub : (S_lt0.card + 1 + (p - 1)) % p = (r₁.val + (p - 1)) % p := by
              calc (S_lt0.card + 1 + (p - 1)) % p
                  = ((S_lt0.card + 1) % p + (p - 1)) % p := (Nat.mod_add_mod _ _ _).symm
                _ = (r₁.val + (p - 1)) % p := by rw [h]
            have h1 : S_lt0.card + 1 + (p - 1) = S_lt0.card + p := by omega
            have h2 : r₁.val + (p - 1) = r₁.val + p - 1 := by omega
            rw [h1, Nat.add_mod_right, h2] at hsub
            exact hsub
        · simp only [hφ0, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte, add_zero,
            Nat.mod_eq_of_lt r₁.isLt]
      constructor
      · rintro (⟨hnoex, _⟩ | ⟨_, ⟨r₁, rfl⟩, hbody⟩)
        · exact (hnoex ⟨j₀, hj₀_lt, hj₀_stop⟩).elim
        · simp only [eval_and, eval_or, eval_not, PastLTLMod.eval_modCount,
            PastLTLMod.eval_since] at hbody
          rcases hbody with ⟨hall_mod, j, hji, ⟨hjs, hcond⟩, hall_ns⟩
          have hj_eq : j = j₀ := (hlast_uniq j).mp ⟨hji, hjs, hall_ns⟩
          subst hj_eq
          have hle_mod : S_le.card % p = r₁.val := (hcheck_le r₁).mp hcond
          have hadd : (r₁.val + S_mid.card) % p = (r₁.val + r) % p := by
            calc (r₁.val + S_mid.card) % p
                = (S_le.card % p + S_mid.card) % p := by rw [hle_mod]
              _ = (S_le.card + S_mid.card) % p := Nat.mod_add_mod _ _ _
              _ = S_all.card % p := by rw [← hsplit]
              _ = (r₁.val + r) % p := by simpa [Nat.mod_mod] using hall_mod
          have hcancel : ∀ a b : ℕ, (r₁.val + a) % p = (r₁.val + b) % p → a % p = b % p := by
            intro a b hab
            have h1 : (p - r₁.val % p + (r₁.val + a)) % p =
                (p - r₁.val % p + (r₁.val + b)) % p := by
              rw [Nat.add_mod, hab, ← Nat.add_mod]
            have hrem : r₁.val % p ≤ p := le_of_lt (Nat.mod_lt _ hp)
            have h2 : ∀ x, (p - r₁.val % p + (r₁.val + x)) % p = x % p := by
              intro x
              have heq : p - r₁.val % p + (r₁.val + x) =
                  (r₁.val / p + 1) * p + x := by
                have hd := Nat.div_add_mod r₁.val p
                have hm : (r₁.val / p + 1) * p = p * (r₁.val / p) + p := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                omega
              rw [heq, Nat.mul_add_mod_self_right]
            rwa [h2 a, h2 b] at h1
          exact hcancel _ _ hadd
      · intro hmid
        right
        let r₁ : Fin p := ⟨S_le.card % p, Nat.mod_lt _ hp⟩
        refine ⟨_, ⟨r₁, rfl⟩, ?_⟩
        simp only [eval_and, eval_or, eval_not, PastLTLMod.eval_modCount, PastLTLMod.eval_since]
        refine ⟨?_, j₀, hj₀_lt, ⟨hj₀_stop, (hcheck_le r₁).mpr rfl⟩,
          fun t hjt hti => hno t (by have := Fin.lt_def.mp hjt; dsimp only [j₀] at this; omega) hti⟩
        change S_all.card % p = (r₁.val + r) % p % p
        rw [Nat.mod_mod, hsplit, Nat.add_mod, hmid, ← Nat.add_mod, Nat.mod_add_mod]

/-- Relativize a `PastLTLMod β` formula to the subword of positions where `mask` holds,
interpreting each letter `b : β` via `letterOf b`. -/
@[expose] def relAt {α β : Type*} (mask : PastLTLMod α) (letterOf : β → PastLTLMod α) :
    PastLTLMod β → PastLTLMod α
  | .letter b => letterOf b
  | .mon U => .mon U
  | .falsum => .falsum
  | .imp φ ψ => .imp (relAt mask letterOf φ) (relAt mask letterOf ψ)
  | .prev φ => .since (PastLTLMod.not mask) (PastLTLMod.and mask (relAt mask letterOf φ))
  | .since φ ψ =>
      .since (.imp mask (relAt mask letterOf φ)) (PastLTLMod.and mask (relAt mask letterOf ψ))
  | .modCount p r φ => .modCount p r (PastLTLMod.and mask (relAt mask letterOf φ))

/-- `relAt` preserves `IsAllowed`. -/
theorem isAllowed_relAt {α β : Type*} {b : Bool} {mask : PastLTLMod α}
    {letterOf : β → PastLTLMod α} (hmask : IsAllowed b mask)
    (hlet : ∀ x, IsAllowed b (letterOf x)) {φ : PastLTLMod β} (hφ : IsAllowed b φ) :
    IsAllowed b (relAt mask letterOf φ) := by
  induction φ with
  | letter x => exact hlet x
  | mon _ => cases b <;> exact hφ.elim
  | falsum => cases b <;> trivial
  | imp _ _ ih₁ ih₂ => cases b <;> exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | prev _ ih =>
    have h1 := ih (by cases b <;> exact hφ)
    have h2 := IsAllowed.and hmask h1
    cases b <;> exact ⟨hmask.not, h2⟩
  | since _ _ ih₁ ih₂ =>
    have h1 := ih₁ (by cases b <;> exact hφ.1)
    have h2 := ih₂ (by cases b <;> exact hφ.2)
    have h3 := IsAllowed.and hmask h2
    cases b <;> exact ⟨⟨hmask, h1⟩, h3⟩
  | modCount _ _ _ ih =>
    cases b with
    | false => exact hφ.elim
    | true => exact ⟨hφ.1, IsAllowed.and (b := true) hmask (ih hφ.2)⟩

/-- Sorted list of positions in `w` satisfying `mask`. -/
@[expose] noncomputable def maskPositions {α : Type*} (w : List α) (mask : PastLTLMod α) :
    List (Fin w.length) := by
  classical
  exact (List.finRange w.length).filter (fun i => decide (mask.eval w i))

/-- `maskPositions w mask` is strictly increasing. -/
theorem maskPositions_pairwise_lt {α : Type*} (w : List α) (mask : PastLTLMod α) :
    (maskPositions w mask).Pairwise (· < ·) := by
  classical
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

/-- Indexing into `maskPositions` is strictly monotone. -/
theorem maskPositions_lt_iff {α : Type*} (w : List α) (mask : PastLTLMod α)
    {t₁ t₂ : Fin (maskPositions w mask).length} :
    (maskPositions w mask)[t₁] < (maskPositions w mask)[t₂] ↔ t₁ < t₂ := by
  have hp := List.pairwise_iff_getElem.mp (maskPositions_pairwise_lt w mask)
  constructor
  · intro hlt
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hp t₂.val t₁.val t₂.isLt t₁.isLt hgt)
  · intro hlt
    exact hp t₁.val t₂.val t₁.isLt t₂.isLt hlt

/-- Membership in `maskPositions w mask` equals `mask.eval w`. -/
theorem mem_maskPositions_iff {α : Type*} (w : List α) (mask : PastLTLMod α) (i : Fin w.length) :
    i ∈ maskPositions w mask ↔ mask.eval w i := by
  classical
  simp [maskPositions]

/-- Semantic correctness of `relAt` on the subword of `mask`-positions. -/
theorem eval_relAt {α β : Type*} (mask : PastLTLMod α) (letterOf : β → PastLTLMod α)
    (w : List α) (v : List β) (hlen : v.length = (maskPositions w mask).length)
    (hmatch : ∀ (b : β) (t : Fin v.length),
      (letterOf b).eval w (maskPositions w mask)[Fin.cast hlen t] ↔ v[t] = b)
    (φ : PastLTLMod β) (hpure : IsPureModPast φ) :
    ∀ t : Fin v.length,
      (relAt mask letterOf φ).eval w (maskPositions w mask)[Fin.cast hlen t] ↔ φ.eval v t := by
  set pos := maskPositions w mask
  have hpos_mem : ∀ u : Fin v.length, mask.eval w pos[Fin.cast hlen u] := fun u =>
    (mem_maskPositions_iff w mask _).mp (List.getElem_mem _)
  have hpos_surj : ∀ j : Fin w.length, mask.eval w j →
      ∃ u : Fin v.length, pos[Fin.cast hlen u] = j := fun j hj => by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_maskPositions_iff w mask j).mpr hj)
    exact ⟨⟨k, hlen.symm ▸ hk⟩, hget⟩
  induction φ with
  | letter b => intro t; exact hmatch b t
  | mon _ => exact hpure.elim
  | falsum => intro _; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro t
    simp only [relAt, PastLTLMod.eval_imp, ih₁ hpure.1 t, ih₂ hpure.2 t]
  | prev φ ih =>
    intro t
    simp only [relAt, PastLTLMod.eval_since, PastLTLMod.eval_prev, eval_and, eval_not]
    constructor
    · rintro ⟨j, hji, ⟨hjm, hjφ⟩, hall⟩
      obtain ⟨u, rfl⟩ := hpos_surj j hjm
      have hut : u < t :=
        Fin.lt_def.mpr (Fin.lt_def.mp
          ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen u) (t₂ := Fin.cast hlen t)).mp hji))
      have hsucc : u.val + 1 = t.val := by
        by_contra hne
        have hlt : u.val + 1 < t.val := by have := Fin.lt_def.mp hut; omega
        let mid : Fin v.length := ⟨u.val + 1, by omega⟩
        have h1 : pos[Fin.cast hlen u] < pos[Fin.cast hlen mid] :=
          (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (by dsimp only [Fin.cast, mid]; omega))
        have h2 : pos[Fin.cast hlen mid] < pos[Fin.cast hlen t] :=
          (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (by dsimp only [Fin.cast, mid]; omega))
        exact hall _ h1 h2 (hpos_mem mid)
      refine ⟨by omega, ?_⟩
      have hueq : u = ⟨t.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← hueq]
      exact (ih hpure u).mp hjφ
    · rintro ⟨htpos, hφ⟩
      let u : Fin v.length := ⟨t.val - 1, by omega⟩
      refine ⟨pos[Fin.cast hlen u],
        (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (by dsimp only [Fin.cast, u]; omega)),
        ⟨hpos_mem u, (ih hpure u).mpr hφ⟩, fun k h1 h2 hkm => ?_⟩
      obtain ⟨m, rfl⟩ := hpos_surj k hkm
      have hm1 : u.val < m.val :=
        Fin.lt_def.mp
          ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen u) (t₂ := Fin.cast hlen m)).mp h1)
      have hm2 : m.val < t.val :=
        Fin.lt_def.mp
          ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen m) (t₂ := Fin.cast hlen t)).mp h2)
      dsimp only [u] at hm1
      omega
  | since φ ψ ih₁ ih₂ =>
    intro t
    simp only [relAt, PastLTLMod.eval_since, PastLTLMod.eval_imp, eval_and]
    constructor
    · rintro ⟨j, hji, ⟨hjm, hjψ⟩, hall⟩
      obtain ⟨u, rfl⟩ := hpos_surj j hjm
      have hut : u < t :=
        Fin.lt_def.mpr (Fin.lt_def.mp
          ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen u) (t₂ := Fin.cast hlen t)).mp hji))
      refine ⟨u, hut, (ih₂ hpure.2 u).mp hjψ, fun m hum hmt => ?_⟩
      have h1 : pos[Fin.cast hlen u] < pos[Fin.cast hlen m] :=
        (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (Fin.lt_def.mp hum))
      have h2 : pos[Fin.cast hlen m] < pos[Fin.cast hlen t] :=
        (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (Fin.lt_def.mp hmt))
      exact (ih₁ hpure.1 m).mp (hall _ h1 h2 (hpos_mem m))
    · rintro ⟨u, hut, huψ, hall⟩
      refine ⟨pos[Fin.cast hlen u],
        (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (Fin.lt_def.mp hut)),
        ⟨hpos_mem u, (ih₂ hpure.2 u).mpr huψ⟩, fun k h1 h2 hkm => ?_⟩
      obtain ⟨m, rfl⟩ := hpos_surj k hkm
      have hm1 : u < m :=
        Fin.lt_def.mpr (Fin.lt_def.mp
          ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen u) (t₂ := Fin.cast hlen m)).mp h1))
      have hm2 : m < t :=
        Fin.lt_def.mpr (Fin.lt_def.mp
          ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen m) (t₂ := Fin.cast hlen t)).mp h2))
      exact (ih₁ hpure.1 m).mpr (hall m hm1 hm2)
  | modCount p r φ ih =>
    intro t
    classical
    simp only [relAt, PastLTLMod.eval_modCount, eval_and]
    let emb : Fin v.length ↪ Fin w.length :=
      ⟨fun u => pos[Fin.cast hlen u], fun a b hab => by
        dsimp only at hab
        by_contra hne
        rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : a.val ≠ b.val) with hlt | hgt
        · exact lt_irrefl _ (hab ▸ (maskPositions_lt_iff w mask
            (t₁ := Fin.cast hlen a) (t₂ := Fin.cast hlen b)).mpr hlt)
        · exact lt_irrefl _ (hab.symm ▸ (maskPositions_lt_iff w mask
            (t₁ := Fin.cast hlen b) (t₂ := Fin.cast hlen a)).mpr hgt)⟩
    have hemb : ∀ u, emb u = pos[Fin.cast hlen u] := fun _ => rfl
    have hmap : (Finset.univ.filter (fun u : Fin v.length => u < t ∧ φ.eval v u)).map emb =
        Finset.univ.filter (fun j : Fin w.length =>
          j < pos[Fin.cast hlen t] ∧ mask.eval w j ∧ (relAt mask letterOf φ).eval w j) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨hut, huφ⟩, rfl⟩
        rw [hemb]
        exact ⟨(maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (Fin.lt_def.mp hut)),
          hpos_mem u, (ih hpure.2 u).mpr huφ⟩
      · rintro ⟨hjt, hjm, hjφ⟩
        obtain ⟨u, rfl⟩ := hpos_surj j hjm
        have hut : u < t :=
          Fin.lt_def.mpr (Fin.lt_def.mp
            ((maskPositions_lt_iff w mask (t₁ := Fin.cast hlen u) (t₂ := Fin.cast hlen t)).mp hjt))
        exact ⟨u, ⟨hut, (ih hpure.2 u).mp hjφ⟩, hemb u⟩
    rw [← hmap, Finset.card_map]

theorem everySubgroupSolvable_iff {M : Type*} [Monoid M] :
    EverySubgroupSolvable M ↔
      ∀ (e : M) (he : e * e = e), Group.IsSolvable (Units (LocalMonoid e he)) := Iff.rfl

end Papers.arxiv_2509_24024
