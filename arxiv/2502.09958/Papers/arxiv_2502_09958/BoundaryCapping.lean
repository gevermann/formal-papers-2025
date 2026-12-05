module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09958.LocalPlanarity
public import Papers.arxiv_2502_09958.Orientability

import TauCeti.Combinatorics.Graph.Serre.Reduction

/-!
# Boundary Disk-Capping for Polygonal Surface Models

This module formalizes the boundary-capping construction of Section 4 of Alexandr Prishlyak,
*"Algorithms and topological invariants for dynamic systems. III. Algorithms for Recognition and
Classification of 2-Dimensional Surfaces"* (`arXiv:2502.09958v1`, `atids3.tex:226`):

## Main declarations

* `Papers.arxiv_2502_09958.existsUnique_other_boundaryGerm`: at any boundary vertex of a
  `TauCeti.SurfaceModel`, each boundary germ has a unique partner boundary germ.
* `Papers.arxiv_2502_09958.nextBoundaryDart`: the permutation advancing one step along each
  boundary cycle of a `TauCeti.SurfaceModel`.
* `Papers.arxiv_2502_09958.boundaryCycleLen`, `Papers.arxiv_2502_09958.capBoundaryComplex`,
  `Papers.arxiv_2502_09958.capBoundary`: gluing one `2`-disk along each boundary component of
  `S` produces a closed polygonal surface model on the same `1`-skeleton.
* `Papers.arxiv_2502_09958.capBoundary_isClosed`: `(capBoundary S).IsClosed`.
* `Papers.arxiv_2502_09958.capBoundary_eulerChar`:
  `(capBoundary S).eulerChar = S.eulerChar + boundaryComponentCount S`.
* `Papers.arxiv_2502_09958.capBoundary_isOrientable_iff`:
  `(capBoundary S).IsOrientable ↔ S.IsOrientable`.

## Source correspondence

* `atids3.tex`, Section 4 (`atids3.tex:226`): sealing each boundary
  component of a compact surface with a `2`-disk produces a closed surface of the same
  orientability whose Euler characteristic increases by the number of boundary components.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09958

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

universe u v w

section BoundaryCapping

variable (S : SurfaceModel.{u, v, w})

/-- At any boundary vertex `v`, given one boundary germ `e₀ ∈ S.boundaryGerms v`, there exists a
unique other boundary germ `e₁ ∈ S.boundaryGerms v` with `e₁ ≠ e₀`. -/
theorem existsUnique_other_boundaryGerm (v : S.graph.V) {e₀ : S.graph.E}
    (he₀ : e₀ ∈ S.boundaryGerms v) :
    ∃! e₁ : S.graph.E, e₁ ∈ S.boundaryGerms v ∧ e₁ ≠ e₀ := by
  classical
  have _ : Finite (S.boundaryGerms v) := Subtype.finite
  have _ : Fintype (S.boundaryGerms v) := Fintype.ofFinite _
  have hcard : (S.boundaryGerms v).ncard = 2 := S.ncard_boundaryGerms_eq_two ⟨e₀, he₀⟩
  rw [Set.ncard_eq_toFinset_card' (S.boundaryGerms v)] at hcard
  let s := (S.boundaryGerms v).toFinset
  have hmem : e₀ ∈ s := (Set.mem_toFinset).mpr he₀
  have hfilt : (s.filter (· ≠ e₀)).card = 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := s) (· = e₀)
    have h2 : (s.filter (· = e₀)).card = 1 := by
      have : s.filter (· = e₀) = {e₀} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
      rw [this, Finset.card_singleton]
    have h3 : s.filter (fun x ↦ ¬ x = e₀) = s.filter (· ≠ e₀) := rfl
    rw [hcard, h2, h3] at h1; omega
  obtain ⟨e₁, heq⟩ := Finset.card_eq_one.mp hfilt
  have he₁_mem : e₁ ∈ s.filter (· ≠ e₀) := heq ▸ Finset.mem_singleton_self e₁
  obtain ⟨he₁_s, he₁_ne⟩ := Finset.mem_filter.mp he₁_mem
  refine ⟨e₁, ⟨Set.mem_toFinset.mp he₁_s, he₁_ne⟩, fun e₂ ⟨he₂, he₂_ne⟩ ↦ ?_⟩
  have he₂_mem : e₂ ∈ s.filter (· ≠ e₀) :=
    Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr he₂, he₂_ne⟩
  rw [heq, Finset.mem_singleton] at he₂_mem
  exact he₂_mem

/-- The unique boundary dart starting at `S.graph.tgt d.1` other than `S.graph.rev d.1`, advancing
one step along the boundary cycle of `S`. -/
noncomputable def nextBoundaryDartFun (d : S.boundaryDarts) : S.boundaryDarts :=
  let h := existsUnique_other_boundaryGerm S (S.graph.tgt d.1)
    (S.mem_boundaryGerms_iff.mpr ⟨rev_mem_boundaryDarts_iff.mpr d.2, rfl⟩)
  ⟨Classical.choose h, (S.mem_boundaryGerms_iff.mp (Classical.choose_spec h).1.1).1⟩

private lemma src_nextBoundaryDartFun (d : S.boundaryDarts) :
    S.graph.src (nextBoundaryDartFun S d).1 = S.graph.tgt d.1 :=
  (S.mem_boundaryGerms_iff.mp
    (Classical.choose_spec (existsUnique_other_boundaryGerm S (S.graph.tgt d.1)
      (S.mem_boundaryGerms_iff.mpr ⟨rev_mem_boundaryDarts_iff.mpr d.2, rfl⟩))).1.1).2

private lemma nextBoundaryDartFun_ne_rev (d : S.boundaryDarts) :
    (nextBoundaryDartFun S d).1 ≠ S.graph.rev d.1 :=
  (Classical.choose_spec (existsUnique_other_boundaryGerm S (S.graph.tgt d.1)
    (S.mem_boundaryGerms_iff.mpr ⟨rev_mem_boundaryDarts_iff.mpr d.2, rfl⟩))).1.2

private lemma nextBoundaryDartFun_eq_iff (d d' : S.boundaryDarts) :
    nextBoundaryDartFun S d = d' ↔
      S.graph.src d'.1 = S.graph.tgt d.1 ∧ d'.1 ≠ S.graph.rev d.1 := by
  constructor
  · rintro rfl; exact ⟨src_nextBoundaryDartFun S d, nextBoundaryDartFun_ne_rev S d⟩
  · rintro ⟨hsrc, hne⟩
    apply Subtype.ext
    exact ((Classical.choose_spec (existsUnique_other_boundaryGerm S (S.graph.tgt d.1)
      (S.mem_boundaryGerms_iff.mpr ⟨rev_mem_boundaryDarts_iff.mpr d.2, rfl⟩))).2
      d'.1 ⟨S.mem_boundaryGerms_iff.mpr ⟨d'.2, hsrc⟩, hne⟩).symm

/-- Stepping along the boundary cycles of `S` defines a permutation `Equiv.Perm S.boundaryDarts`. -/
noncomputable def nextBoundaryDart : Equiv.Perm S.boundaryDarts where
  toFun := nextBoundaryDartFun S
  invFun d' :=
    let h := existsUnique_other_boundaryGerm S (S.graph.src d'.1)
      (S.mem_boundaryGerms_iff.mpr ⟨d'.2, rfl⟩)
    ⟨S.graph.rev (Classical.choose h),
      rev_mem_boundaryDarts_iff.mpr (S.mem_boundaryGerms_iff.mp (Classical.choose_spec h).1.1).1⟩
  left_inv d := by
    dsimp only
    set d' := nextBoundaryDartFun S d
    have hsrc : S.graph.src d'.1 = S.graph.tgt d.1 := src_nextBoundaryDartFun S d
    have hne : d'.1 ≠ S.graph.rev d.1 := nextBoundaryDartFun_ne_rev S d
    have huniq := (Classical.choose_spec (existsUnique_other_boundaryGerm S (S.graph.src d'.1)
      (S.mem_boundaryGerms_iff.mpr ⟨d'.2, rfl⟩))).2
      (S.graph.rev d.1) ⟨S.mem_boundaryGerms_iff.mpr
        ⟨rev_mem_boundaryDarts_iff.mpr d.2, hsrc.symm⟩, hne.symm⟩
    apply Subtype.ext
    dsimp only
    rw [← huniq, S.graph.rev_rev]
  right_inv d' := by
    dsimp only
    set h := existsUnique_other_boundaryGerm S (S.graph.src d'.1)
      (S.mem_boundaryGerms_iff.mpr ⟨d'.2, rfl⟩)
    rw [nextBoundaryDartFun_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [S.graph.tgt_rev]
      exact (S.mem_boundaryGerms_iff.mp (Classical.choose_spec h).1.1).2.symm
    · rw [S.graph.rev_rev]
      exact (Classical.choose_spec h).1.2.symm

private lemma nextBoundaryDart_apply (d : S.boundaryDarts) :
    nextBoundaryDart S d = nextBoundaryDartFun S d := rfl

/-- Reversing a boundary dart conjugates `nextBoundaryDart S` to its inverse. -/
theorem nextBoundaryDart_rev_nextBoundaryDart (d : S.boundaryDarts) :
    nextBoundaryDart S (S.boundaryDartRevEquiv (nextBoundaryDart S d)) =
      S.boundaryDartRevEquiv d := by
  rw [nextBoundaryDart_apply, nextBoundaryDart_apply, nextBoundaryDartFun_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [coe_boundaryDartRevEquiv_apply, coe_boundaryDartRevEquiv_apply, S.graph.tgt_rev,
      src_nextBoundaryDartFun]
    rfl
  · rw [coe_boundaryDartRevEquiv_apply, coe_boundaryDartRevEquiv_apply, S.graph.rev_rev]
    exact (nextBoundaryDartFun_ne_rev S d).symm

private lemma sameCycle_iff_exists_nat_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) (x y : α) :
    σ.SameCycle x y ↔ ∃ n : ℕ, (σ ^ n) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have hinf : ∃ a b : ℕ, a < b ∧ (σ ^ a) x = (σ ^ b) x := by
      obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (σ ^ n) x)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨a, b, hlt, hab⟩
      · exact absurd rfl hne
      · exact ⟨b, a, hgt, hab.symm⟩
    obtain ⟨a, b, hlt, hab⟩ := hinf
    have hper : (σ ^ (b - a)) x = x := by
      have h1 : (σ ^ b) x = (σ ^ a) ((σ ^ (b - a)) x) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [h1] at hab
      exact (σ ^ a).injective hab.symm
    have hpos : 0 < b - a := by omega
    let L := b - a
    let r : ℤ := k % (L : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
    refine ⟨r.toNat, ?_⟩
    have hpowL : ∀ (q : ℤ), (σ ^ ((L : ℤ) * q)) x = x := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have heq : (L : ℤ) * ((m : ℤ) + 1) = (L : ℤ) + (L : ℤ) * m := by ring
        rw [heq, zpow_add, Equiv.Perm.mul_apply, ih, zpow_natCast]
        exact hper
      | pred m ih =>
        have heq : (L : ℤ) * ((-m : ℤ) - 1) = (-(L : ℤ)) + (L : ℤ) * (-m : ℤ) := by ring
        rw [heq, zpow_add, zpow_neg, Equiv.Perm.mul_apply, ih,
          Equiv.Perm.inv_eq_iff_eq, zpow_natCast]
        exact hper.symm
    have hdiv : (L : ℤ) * (k / (L : ℤ)) + r = k := Int.mul_ediv_add_emod k (L : ℤ)
    rw [← zpow_natCast, Int.toNat_of_nonneg hr0, ← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply,
      hpowL]
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

/-- A boundary dart and its reversal lie in distinct `nextBoundaryDart S` cycles. -/
theorem not_sameCycle_nextBoundaryDart_rev (d : S.boundaryDarts) :
    ¬ (nextBoundaryDart S).SameCycle d (S.boundaryDartRevEquiv d) := by
  have _ : Finite S.boundaryDarts := Subtype.finite
  rw [sameCycle_iff_exists_nat_perm]
  rintro ⟨n, hn⟩
  have hrev_pow : ∀ (m : ℕ) (x : S.boundaryDarts),
      ((nextBoundaryDart S) ^ m) (S.boundaryDartRevEquiv (((nextBoundaryDart S) ^ m) x)) =
        S.boundaryDartRevEquiv x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      have h1 : ((nextBoundaryDart S) ^ (m + 1)) x =
          nextBoundaryDart S (((nextBoundaryDart S) ^ m) x) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      have h2 : ∀ y : S.boundaryDarts,
          ((nextBoundaryDart S) ^ (m + 1)) y =
            ((nextBoundaryDart S) ^ m) (nextBoundaryDart S y) := by
        intro y; rw [pow_succ, Equiv.Perm.mul_apply]
      rw [h1, h2, nextBoundaryDart_rev_nextBoundaryDart, ih x]
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp only [pow_zero, Equiv.Perm.one_apply] at hn
      exact S.boundaryDartRevEquiv_ne_self d hn.symm
    · rw [pow_one] at hn
      have hval : (nextBoundaryDartFun S d).1 = S.graph.rev d.1 :=
        (congrArg Subtype.val hn).trans (coe_boundaryDartRevEquiv_apply S d)
      exact nextBoundaryDartFun_ne_rev S d hval
    · have h1 : ((nextBoundaryDart S) ^ (m + 2)) d =
          ((nextBoundaryDart S) ^ (m + 1)) (nextBoundaryDart S d) := by
        rw [pow_succ, Equiv.Perm.mul_apply]
      rw [h1] at hn
      have hstep : ((nextBoundaryDart S) ^ m) (nextBoundaryDart S d) =
          S.boundaryDartRevEquiv (nextBoundaryDart S d) := by
        have h := hrev_pow 1 (((nextBoundaryDart S) ^ m) (nextBoundaryDart S d))
        simp only [pow_one] at h
        have hpowm : nextBoundaryDart S (((nextBoundaryDart S) ^ m) (nextBoundaryDart S d)) =
            ((nextBoundaryDart S) ^ (m + 1)) (nextBoundaryDart S d) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hpowm, hn, S.boundaryDartRevEquiv_apply_apply] at h
        have h' := congrArg S.boundaryDartRevEquiv h
        rw [S.boundaryDartRevEquiv_apply_apply] at h'
        exact h'.symm
      exact ih m (by omega) (nextBoundaryDart S d) hstep

/-- Two boundary darts lie in the same boundary component if and only if one lies in the
`nextBoundaryDart S` cycle of the other or its reversal. -/
theorem sameCycle_nextBoundaryDart_iff_geomEdge (d₁ d₂ : S.boundaryDarts) :
    (nextBoundaryDart S).SameCycle d₁ d₂ ∨
      (nextBoundaryDart S).SameCycle d₁ (S.boundaryDartRevEquiv d₂) ↔
      Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d₁) =
        Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d₂) := by
  have hsound : ∀ {u v : (boundarySerreGraph S).V} (_ : u ⟶ v),
      Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v :=
    fun {u v} f ↦ (Quiver.WeaklyConnectedComponent.eq u v).mpr
      ⟨Quiver.Hom.toPath (Sum.inl f : Quiver.Symmetrify.of.obj u ⟶ Quiver.Symmetrify.of.obj v)⟩
  have hsrc : ∀ (n : ℤ) (x : S.boundaryDarts),
      Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src
        (((nextBoundaryDart S) ^ n) x)) =
      Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src x) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      have heq : (m : ℤ) + 1 = 1 + (m : ℤ) := add_comm _ _
      rw [heq, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      set y := ((nextBoundaryDart S) ^ (m : ℤ)) x
      have harr : (boundarySerreGraph S).src y ⟶
          (boundarySerreGraph S).src (nextBoundaryDart S y) :=
        ⟨y, rfl, Subtype.ext (src_nextBoundaryDartFun S y).symm⟩
      exact (hsound harr).symm.trans (ih x)
    | pred m ih =>
      intro x
      have heq : -(m : ℤ) - 1 = (-1 : ℤ) + (-m : ℤ) := by ring
      rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      set z := ((nextBoundaryDart S) ^ (-m : ℤ)) x
      set y := (nextBoundaryDart S)⁻¹ z
      have hy : nextBoundaryDart S y = z := (nextBoundaryDart S).apply_symm_apply z
      have harr : (boundarySerreGraph S).src y ⟶ (boundarySerreGraph S).src z :=
        ⟨y, rfl, Subtype.ext (hy ▸ (src_nextBoundaryDartFun S y).symm)⟩
      exact (hsound harr).trans (ih x)
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · rw [← hk, hsrc k d₁]
    · have hrev_eq : (boundarySerreGraph S).rev d₂ = S.boundaryDartRevEquiv d₂ :=
        Subtype.ext (coe_boundaryDartRevEquiv_apply S d₂).symm
      have harr : (boundarySerreGraph S).src d₂ ⟶
          (boundarySerreGraph S).src (S.boundaryDartRevEquiv d₂) :=
        ⟨d₂, rfl, hrev_eq ▸ rfl⟩
      exact (hsrc k d₁).symm.trans
        ((congrArg (fun d : S.boundaryDarts ↦
          Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d)) hk).trans
          (hsound harr).symm)
  · intro hcomp
    have hat_same : ∀ (a b : S.boundaryDarts),
        (boundarySerreGraph S).src a = (boundarySerreGraph S).src b →
        (nextBoundaryDart S).SameCycle a b ∨
          (nextBoundaryDart S).SameCycle a (S.boundaryDartRevEquiv b) := by
      intro a b hab
      by_cases h : b = a
      · subst h; exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
      · let hgerm := existsUnique_other_boundaryGerm S ((boundarySerreGraph S).src a).1
          (S.mem_boundaryGerms_iff.mpr ⟨a.2, rfl⟩)
        have hb : b.1 = Classical.choose hgerm :=
          (Classical.choose_spec hgerm).2 b.1
            ⟨S.mem_boundaryGerms_iff.mpr ⟨b.2, (congrArg Subtype.val hab).symm⟩,
              fun heq ↦ h (Subtype.ext heq)⟩
        have hprev : (nextBoundaryDart S)⁻¹ a = S.boundaryDartRevEquiv b := by
          apply Subtype.ext
          rw [coe_boundaryDartRevEquiv_apply]
          change S.graph.rev (Classical.choose hgerm) = S.graph.rev b.1
          rw [← hb]
        exact Or.inr ⟨-1, by simpa using hprev⟩
    have hinv_nat : ∀ (m : ℕ) (z : S.boundaryDarts),
        ((nextBoundaryDart S) ^ m) (S.boundaryDartRevEquiv (((nextBoundaryDart S) ^ m) z)) =
          S.boundaryDartRevEquiv z := by
      intro m
      induction m with
      | zero => intro z; rfl
      | succ m ih' =>
        intro z
        have h1 : ((nextBoundaryDart S) ^ (m + 1)) z =
            nextBoundaryDart S (((nextBoundaryDart S) ^ m) z) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have h2 : ∀ y : S.boundaryDarts,
            ((nextBoundaryDart S) ^ (m + 1)) y =
              ((nextBoundaryDart S) ^ m) (nextBoundaryDart S y) := by
          intro y; rw [pow_succ, Equiv.Perm.mul_apply]
        rw [h1, h2, nextBoundaryDart_rev_nextBoundaryDart, ih' z]
    have hinv_int : ∀ (k : ℤ) (z : S.boundaryDarts),
        ((nextBoundaryDart S) ^ k) (S.boundaryDartRevEquiv (((nextBoundaryDart S) ^ k) z)) =
          S.boundaryDartRevEquiv z := by
      intro k z
      cases k with
      | ofNat m =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast]
        exact hinv_nat m z
      | negSucc m =>
        have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
        have h := hinv_nat (m + 1) (((nextBoundaryDart S) ^ (Int.negSucc m)) z)
        have hpow : ((nextBoundaryDart S) ^ (m + 1)) (((nextBoundaryDart S) ^ (Int.negSucc m)) z) =
            z := by
          rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, hneg, add_neg_cancel, zpow_zero,
            Equiv.Perm.one_apply]
        rw [hpow] at h
        apply ((nextBoundaryDart S) ^ (m + 1)).injective
        rw [h, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, hneg, add_neg_cancel, zpow_zero,
          Equiv.Perm.one_apply]
    have sameCycle_rev : ∀ {a b : S.boundaryDarts},
        (nextBoundaryDart S).SameCycle a b →
        (nextBoundaryDart S).SameCycle (S.boundaryDartRevEquiv a) (S.boundaryDartRevEquiv b) := by
      rintro a b ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      have h := congrArg ((nextBoundaryDart S) ^ (-k)) (hinv_int k a)
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply] at h
      exact h.symm
    have harrow : ∀ {x y : (boundarySerreGraph S).V} (_ : x ⟶ y) (du dv : S.boundaryDarts),
        (boundarySerreGraph S).src du = x → (boundarySerreGraph S).src dv = y →
        (nextBoundaryDart S).SameCycle du dv ∨
          (nextBoundaryDart S).SameCycle du (S.boundaryDartRevEquiv dv) := by
      intro x y harr du dv hdu hdv
      obtain ⟨e_raw, hsrc_e, hsrc_rev⟩ := harr
      let e : S.boundaryDarts := e_raw
      rcases hat_same du e (hdu.trans hsrc_e.symm) with h1 | h1
      · have hsrc_next : (boundarySerreGraph S).src (nextBoundaryDart S e) = y := by
          apply Subtype.ext
          change S.graph.src (nextBoundaryDartFun S e).1 = y.1
          rw [src_nextBoundaryDartFun]
          exact congrArg Subtype.val hsrc_rev
        have h1' : (nextBoundaryDart S).SameCycle du (nextBoundaryDart S e) :=
          h1.trans ⟨1, by simp⟩
        exact (hat_same (nextBoundaryDart S e) dv (hsrc_next.trans hdv.symm)).imp
          (h1'.trans ·) (h1'.trans ·)
      · have hsrc_r : (boundarySerreGraph S).src (S.boundaryDartRevEquiv e) = y := by
          apply Subtype.ext
          change S.graph.src (S.boundaryDartRevEquiv e).1 = y.1
          rw [coe_boundaryDartRevEquiv_apply]
          exact congrArg Subtype.val hsrc_rev
        exact (hat_same (S.boundaryDartRevEquiv e) dv (hsrc_r.trans hdv.symm)).imp
          (h1.trans ·) (h1.trans ·)
    obtain ⟨p⟩ := (Quiver.WeaklyConnectedComponent.eq _ _).mp hcomp
    have hpath : ∀ {u v : Quiver.Symmetrify (boundarySerreGraph S).V}
        (_ : Quiver.Path u v) (du dv : S.boundaryDarts),
        (boundarySerreGraph S).src du = u → (boundarySerreGraph S).src dv = v →
        (nextBoundaryDart S).SameCycle du dv ∨
          (nextBoundaryDart S).SameCycle du (S.boundaryDartRevEquiv dv) := by
      intro u v p
      induction p with
      | nil => intro du dv hdu hdv; exact hat_same du dv (hdu.trans hdv.symm)
      | @cons x y q harr ih =>
        intro du dv hdu hdv
        obtain ⟨ex, hex⟩ := exists_boundaryDart_in_component_aux x
        have h1 := ih du ex hdu hex
        have h2 : (nextBoundaryDart S).SameCycle ex dv ∨
            (nextBoundaryDart S).SameCycle ex (S.boundaryDartRevEquiv dv) := by
          rcases harr with f | f
          · exact harrow f ex dv hex hdv
          · rcases harrow f dv ex hdv hex with h | h
            · exact Or.inl h.symm
            · refine Or.inr ?_
              obtain ⟨k, hk⟩ := h
              refine ⟨k, ?_⟩
              have h' := hinv_int k dv
              rw [hk, S.boundaryDartRevEquiv_apply_apply] at h'
              exact h'
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (h1.trans (sameCycle_rev h2))
        · have h3 := sameCycle_rev h2
          rw [S.boundaryDartRevEquiv_apply_apply] at h3
          exact Or.inl (h1.trans h3)
    exact hpath p d₁ d₂ rfl rfl
where
  exists_boundaryDart_in_component_aux (v : (boundarySerreGraph S).V) :
      ∃ d : S.boundaryDarts, (boundarySerreGraph S).src d = v := by
    obtain ⟨e, he⟩ := v.2
    have hmem := S.mem_boundaryGerms_iff.mp he
    exact ⟨⟨e, hmem.1⟩, Subtype.ext hmem.2⟩

/-- Every weakly connected component of `boundarySerreGraph S` contains at least one boundary
dart. -/
theorem exists_boundaryDart_in_component
    (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :
    ∃ d : S.boundaryDarts,
      Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d) = q := by
  refine Quotient.inductionOn q fun v ↦ ?_
  obtain ⟨e, he⟩ := v.2
  have hmem := S.mem_boundaryGerms_iff.mp he
  refine ⟨⟨e, hmem.1⟩, congrArg Quiver.WeaklyConnectedComponent.mk (Subtype.ext hmem.2)⟩

/-- Chosen starting boundary dart on boundary component `q`. -/
noncomputable def baseBoundaryDart
    (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) : S.boundaryDarts :=
  Classical.choose (exists_boundaryDart_in_component S q)

/-- The chosen base dart of boundary component `q` lies in component `q`. -/
theorem baseBoundaryDart_component
    (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :
    Quiver.WeaklyConnectedComponent.mk
      ((boundarySerreGraph S).src (baseBoundaryDart S q)) = q :=
  Classical.choose_spec (exists_boundaryDart_in_component S q)

/-- Every boundary dart returns to itself after some positive iterate of `nextBoundaryDart S`. -/
theorem exists_pow_pos_eq_self (d₀ : S.boundaryDarts) :
    ∃ n : ℕ, 0 < n ∧ ((nextBoundaryDart S) ^ n) d₀ = d₀ := by
  have _ : Finite S.boundaryDarts := Subtype.finite
  obtain ⟨a, b, hne, hab⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ ((nextBoundaryDart S) ^ n) d₀)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have h1 : ((nextBoundaryDart S) ^ b) d₀ =
        ((nextBoundaryDart S) ^ a) (((nextBoundaryDart S) ^ (b - a)) d₀) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [h1] at hab
    exact ((nextBoundaryDart S) ^ a).injective hab.symm
  · exact absurd rfl hne
  · refine ⟨a - b, by omega, ?_⟩
    have h1 : ((nextBoundaryDart S) ^ a) d₀ =
        ((nextBoundaryDart S) ^ b) (((nextBoundaryDart S) ^ (a - b)) d₀) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]
    rw [h1] at hab
    exact ((nextBoundaryDart S) ^ b).injective hab

/-- Length (number of boundary edges) of boundary component `q`. -/
noncomputable def boundaryCycleLen
    (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) : ℕ := by
  classical
  exact Nat.find (exists_pow_pos_eq_self S (baseBoundaryDart S q))

/-- The boundary cycle length of every boundary component is strictly positive. -/
theorem boundaryCycleLen_pos
    (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :
    0 < boundaryCycleLen S q := by
  classical
  exact (Nat.find_spec (exists_pow_pos_eq_self S (baseBoundaryDart S q))).1

/-- Iterating `nextBoundaryDart S` by `boundaryCycleLen S q` returns `baseBoundaryDart S q` to
itself. -/
theorem pow_boundaryCycleLen_apply
    (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :
    ((nextBoundaryDart S) ^ (boundaryCycleLen S q)) (baseBoundaryDart S q) =
      baseBoundaryDart S q := by
  classical
  exact (Nat.find_spec (exists_pow_pos_eq_self S (baseBoundaryDart S q))).2

/-- Iterates of `nextBoundaryDart S` on `baseBoundaryDart S q` below `boundaryCycleLen S q` are
pairwise distinct. -/
theorem pow_inj_of_lt_boundaryCycleLen
    {q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V}
    {i j : ℕ} (hi : i < boundaryCycleLen S q) (hj : j < boundaryCycleLen S q)
    (heq : ((nextBoundaryDart S) ^ i) (baseBoundaryDart S q) =
      ((nextBoundaryDart S) ^ j) (baseBoundaryDart S q)) : i = j := by
  classical
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hper : ((nextBoundaryDart S) ^ (j - i)) (baseBoundaryDart S q) = baseBoundaryDart S q := by
      have h1 : ((nextBoundaryDart S) ^ j) (baseBoundaryDart S q) =
          ((nextBoundaryDart S) ^ i) (((nextBoundaryDart S) ^ (j - i)) (baseBoundaryDart S q)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [h1] at heq
      exact ((nextBoundaryDart S) ^ i).injective heq.symm
    have hmin := Nat.find_min' (exists_pow_pos_eq_self S (baseBoundaryDart S q)) ⟨by omega, hper⟩
    change boundaryCycleLen S q ≤ j - i at hmin
    omega
  · rfl
  · exfalso
    have hper : ((nextBoundaryDart S) ^ (i - j)) (baseBoundaryDart S q) = baseBoundaryDart S q := by
      have h1 : ((nextBoundaryDart S) ^ i) (baseBoundaryDart S q) =
          ((nextBoundaryDart S) ^ j) (((nextBoundaryDart S) ^ (i - j)) (baseBoundaryDart S q)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [h1] at heq
      exact ((nextBoundaryDart S) ^ j).injective heq
    have hmin := Nat.find_min' (exists_pow_pos_eq_self S (baseBoundaryDart S q)) ⟨by omega, hper⟩
    change boundaryCycleLen S q ≤ i - j at hmin
    omega

/-- Every boundary dart in the cycle of `baseBoundaryDart S q` is reached at a unique index
`i : Fin (boundaryCycleLen S q)`. -/
theorem existsUnique_lt_boundaryCycleLen_of_sameCycle
    {q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V}
    {x : S.boundaryDarts}
    (hsc : (nextBoundaryDart S).SameCycle (baseBoundaryDart S q) x) :
    ∃! i : Fin (boundaryCycleLen S q),
      ((nextBoundaryDart S) ^ i.1) (baseBoundaryDart S q) = x := by
  obtain ⟨k, rfl⟩ := hsc
  set L := boundaryCycleLen S q
  have hL : 0 < L := boundaryCycleLen_pos S q
  let r : ℤ := k % (L : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hrlt : r < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
  have hpowL : ∀ (m : ℤ),
      ((nextBoundaryDart S) ^ ((L : ℤ) * m)) (baseBoundaryDart S q) = baseBoundaryDart S q := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ a ih =>
      have heq : (L : ℤ) * ((a : ℤ) + 1) = (L : ℤ) * a + L := by ring
      rw [heq, add_comm ((L : ℤ) * a) L, zpow_add, Equiv.Perm.mul_apply, ih, zpow_natCast]
      exact pow_boundaryCycleLen_apply S q
    | pred a ih =>
      have heq : (L : ℤ) * ((-a : ℤ) - 1) = (L : ℤ) * (-a : ℤ) - L := by ring
      rw [heq, sub_eq_add_neg, add_comm ((L : ℤ) * (-a : ℤ)) (-L), zpow_add, zpow_neg,
        Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_eq_iff_eq, zpow_natCast]
      exact (pow_boundaryCycleLen_apply S q).symm
  have hdiv : (L : ℤ) * (k / (L : ℤ)) + r = k := Int.mul_ediv_add_emod k (L : ℤ)
  have hhit : ((nextBoundaryDart S) ^ r.toNat) (baseBoundaryDart S q) =
      ((nextBoundaryDart S) ^ k) (baseBoundaryDart S q) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hr0, ← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply,
      hpowL]
  refine ⟨⟨r.toNat, by omega⟩, hhit, fun j hj ↦ ?_⟩
  exact Fin.ext (pow_inj_of_lt_boundaryCycleLen S j.2 (by omega) (hj.trans hhit.symm))

/-- Underlying polygonal complex obtained by gluing one `2`-disk along each boundary cycle of
`S`. -/
noncomputable def capBoundaryComplex : PolygonalComplex.{u, v, max w u} where
  graph := S.graph
  Face := S.Face ⊕ Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V
  sides := Sum.elim S.sides (boundaryCycleLen S)
  sides_pos := Sum.rec S.sides_pos (boundaryCycleLen_pos S)
  side := Sum.rec S.side (fun q i ↦ (((nextBoundaryDart S) ^ i.1) (baseBoundaryDart S q)).1)
  tgt_side := by
    rintro (f | q) i
    · exact S.tgt_side f i
    · dsimp only
      let i' : Fin (boundaryCycleLen S q) := i
      have _ : NeZero (boundaryCycleLen S q) := ⟨(boundaryCycleLen_pos S q).ne'⟩
      by_cases hlast : i'.1 + 1 < boundaryCycleLen S q
      · have hrot : (finRotate (boundaryCycleLen S q) i').1 = i'.1 + 1 := by
          rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
          exact Nat.mod_eq_of_lt hlast
        change S.graph.tgt (((nextBoundaryDart S) ^ i'.1) (baseBoundaryDart S q)).1 =
          S.graph.src (((nextBoundaryDart S) ^ (finRotate (boundaryCycleLen S q) i').1)
            (baseBoundaryDart S q)).1
        rw [hrot, pow_succ', Equiv.Perm.mul_apply, nextBoundaryDart_apply, src_nextBoundaryDartFun]
      · have heq : i'.1 + 1 = boundaryCycleLen S q := by
          have hi := i'.2; omega
        have hrot : (finRotate (boundaryCycleLen S q) i').1 = 0 := by
          rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, heq]
          exact Nat.mod_self _
        change S.graph.tgt (((nextBoundaryDart S) ^ i'.1) (baseBoundaryDart S q)).1 =
          S.graph.src (((nextBoundaryDart S) ^ (finRotate (boundaryCycleLen S q) i').1)
            (baseBoundaryDart S q)).1
        rw [hrot, pow_zero, Equiv.Perm.one_apply]
        have hper := pow_boundaryCycleLen_apply S q
        have hstep : nextBoundaryDart S (((nextBoundaryDart S) ^ i'.1) (baseBoundaryDart S q)) =
            baseBoundaryDart S q := by
          have hp : ((nextBoundaryDart S) ^ (i'.1 + 1)) (baseBoundaryDart S q) =
              baseBoundaryDart S q := by
            rw [heq]
            exact hper
          rwa [pow_succ', Equiv.Perm.mul_apply] at hp
        rw [← congrArg (fun x : S.boundaryDarts ↦ S.graph.src x.1) hstep,
          nextBoundaryDart_apply, src_nextBoundaryDartFun]

private lemma capBoundaryComplex_sideCount_rev_add_sideCount (e : S.graph.E) :
    (capBoundaryComplex S).sideCount (S.graph.rev e) + (capBoundaryComplex S).sideCount e = 2 := by
  have _ : Finite (boundarySerreGraph S).V := Subtype.finite
  have _ : Finite (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
    Finite.of_surjective Quiver.WeaklyConnectedComponent.mk Quot.mk_surjective
  have _ : Finite (capBoundaryComplex S).Face := inferInstanceAs (Finite (S.Face ⊕ _))
  have hsplit : ∀ d : S.graph.E,
      (capBoundaryComplex S).sideCount d = S.sideCount d +
        Nat.card {p : Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
          Fin (boundaryCycleLen S q) //
          (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).1 = d} := by
    intro d
    rw [PolygonalComplex.sideCount_def (capBoundaryComplex S) d,
      PolygonalComplex.sideCount_def S.toPolygonalComplex d, ← Nat.card_sum]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨⟨f, i⟩, hi⟩ ↦ match f with
          | Sum.inl f₀ => Sum.inl ⟨⟨f₀, i⟩, by
              rw [PolygonalComplex.outgoing_def] at hi ⊢; exact hi⟩
          | Sum.inr q => Sum.inr ⟨⟨q, i⟩, by
              rw [PolygonalComplex.outgoing_def] at hi; exact hi⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨f₀, i⟩, hi⟩ => ⟨⟨Sum.inl f₀, i⟩, by
              rw [PolygonalComplex.outgoing_def] at hi ⊢; exact hi⟩
          | Sum.inr ⟨⟨q, i⟩, hi⟩ => ⟨⟨Sum.inr q, i⟩, by
              rw [PolygonalComplex.outgoing_def]; exact hi⟩
        left_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl
        right_inv := by rintro (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl }
  rw [hsplit (S.graph.rev e), hsplit e]
  by_cases he_bdry : e ∈ S.boundaryDarts
  · have hS1 : S.sideCount (S.graph.rev e) + S.sideCount e = 1 :=
      S.mem_boundaryDarts_iff.mp he_bdry
    let d : S.boundaryDarts := ⟨e, he_bdry⟩
    let q₀ : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V :=
      Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d)
    have hsum_new :
        Nat.card {p : Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
          Fin (boundaryCycleLen S q) //
          (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).1 = S.graph.rev e} +
        Nat.card {p : Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
          Fin (boundaryCycleLen S q) //
          (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).1 = e} = 1 := by
      rw [← Nat.card_sum]
      have _ : Finite S.boundaryDarts := Subtype.finite
      have _ : Fintype S.boundaryDarts := Fintype.ofFinite _
      have hmem_or :
          (nextBoundaryDart S).SameCycle (baseBoundaryDart S q₀) d ∨
          (nextBoundaryDart S).SameCycle (baseBoundaryDart S q₀)
            (S.boundaryDartRevEquiv d) :=
        (sameCycle_nextBoundaryDart_iff_geomEdge S (baseBoundaryDart S q₀) d).mpr
          (baseBoundaryDart_component S q₀)
      have huniq_hit : ∀ (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V)
          (i : Fin (boundaryCycleLen S q)) (x : S.boundaryDarts),
          ((nextBoundaryDart S) ^ i.1) (baseBoundaryDart S q) = x →
          (x = d ∨ x = S.boundaryDartRevEquiv d) → q = q₀ := by
        intro q i x hx hor
        have hsc : (nextBoundaryDart S).SameCycle (baseBoundaryDart S q) x :=
          ⟨(i.1 : ℤ), by simpa using hx⟩
        have hcomp : Quiver.WeaklyConnectedComponent.mk
            ((boundarySerreGraph S).src (baseBoundaryDart S q)) =
            Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d) := by
          rcases hor with rfl | rfl
          · exact (sameCycle_nextBoundaryDart_iff_geomEdge S
              (baseBoundaryDart S q) d).mp (Or.inl hsc)
          · exact (sameCycle_nextBoundaryDart_iff_geomEdge S
              (baseBoundaryDart S q) d).mp (Or.inr hsc)
        exact (baseBoundaryDart_component S q).symm.trans hcomp
      have hunique_pair :
          ∃! u : (Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
            Fin (boundaryCycleLen S q)) × Bool,
            (((nextBoundaryDart S) ^ u.1.2.1) (baseBoundaryDart S u.1.1)).1 =
              cond u.2 (S.graph.rev e) e := by
        rcases hmem_or with hcy | hcy
        · obtain ⟨i, hi, huniq_i⟩ :=
            existsUnique_lt_boundaryCycleLen_of_sameCycle S hcy
          refine ⟨((⟨q₀, i⟩), false), congrArg Subtype.val hi, ?_⟩
          rintro ⟨⟨q, j⟩, _ | _⟩ hj
          · dsimp only [cond] at hj
            have hj' : ((nextBoundaryDart S) ^ j.1) (baseBoundaryDart S q) = d :=
              Subtype.ext hj
            obtain rfl := huniq_hit q j _ hj' (Or.inl rfl)
            have hj_eq : j = i := huniq_i j hj'
            subst hj_eq; rfl
          · exfalso
            dsimp only [cond] at hj
            have hj' : ((nextBoundaryDart S) ^ j.1) (baseBoundaryDart S q) =
                S.boundaryDartRevEquiv d := by
              apply Subtype.ext; rw [coe_boundaryDartRevEquiv_apply]; exact hj
            obtain rfl := huniq_hit q j _ hj' (Or.inr rfl)
            have hsc_j : (nextBoundaryDart S).SameCycle (baseBoundaryDart S q₀)
                (S.boundaryDartRevEquiv d) := ⟨(j.1 : ℤ), by simpa using hj'⟩
            exact not_sameCycle_nextBoundaryDart_rev S d (hcy.symm.trans hsc_j)
        · obtain ⟨i, hi, huniq_i⟩ :=
            existsUnique_lt_boundaryCycleLen_of_sameCycle S hcy
          refine ⟨((⟨q₀, i⟩), true),
            (congrArg Subtype.val hi).trans (coe_boundaryDartRevEquiv_apply S d), ?_⟩
          rintro ⟨⟨q, j⟩, _ | _⟩ hj
          · exfalso
            dsimp only [cond] at hj
            have hj' : ((nextBoundaryDart S) ^ j.1) (baseBoundaryDart S q) = d :=
              Subtype.ext hj
            obtain rfl := huniq_hit q j _ hj' (Or.inl rfl)
            have hsc_j : (nextBoundaryDart S).SameCycle (baseBoundaryDart S q₀) d :=
              ⟨(j.1 : ℤ), by simpa using hj'⟩
            exact not_sameCycle_nextBoundaryDart_rev S d (hsc_j.symm.trans hcy)
          · dsimp only [cond] at hj
            have hj' : ((nextBoundaryDart S) ^ j.1) (baseBoundaryDart S q) =
                S.boundaryDartRevEquiv d := by
              apply Subtype.ext; rw [coe_boundaryDartRevEquiv_apply]; exact hj
            obtain rfl := huniq_hit q j _ hj' (Or.inr rfl)
            have hj_eq : j = i := huniq_i j hj'
            subst hj_eq; rfl
      obtain ⟨u₀, hu₀, hu₀_uniq⟩ := hunique_pair
      have hcard1 : Nat.card {u : (Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
          Fin (boundaryCycleLen S q)) × Bool //
          (((nextBoundaryDart S) ^ u.1.2.1) (baseBoundaryDart S u.1.1)).1 =
            cond u.2 (S.graph.rev e) e} = 1 := by
        have _ : Subsingleton {u : (Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
            Fin (boundaryCycleLen S q)) × Bool //
            (((nextBoundaryDart S) ^ u.1.2.1) (baseBoundaryDart S u.1.1)).1 =
              cond u.2 (S.graph.rev e) e} :=
          ⟨fun a b ↦ Subtype.ext ((hu₀_uniq a.1 a.2).trans (hu₀_uniq b.1 b.2).symm)⟩
        have _ : Nonempty {u : (Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
            Fin (boundaryCycleLen S q)) × Bool //
            (((nextBoundaryDart S) ^ u.1.2.1) (baseBoundaryDart S u.1.1)).1 =
              cond u.2 (S.graph.rev e) e} := ⟨⟨u₀, hu₀⟩⟩
        exact Nat.card_unique
      rw [← hcard1]
      refine Nat.card_congr ?_
      exact
        { toFun := fun s ↦ match s with
            | Sum.inl ⟨p, hp⟩ => ⟨(p, true), hp⟩
            | Sum.inr ⟨p, hp⟩ => ⟨(p, false), hp⟩
          invFun := fun ⟨⟨p, b⟩, hp⟩ ↦ match b with
            | true => Sum.inl ⟨p, hp⟩
            | false => Sum.inr ⟨p, hp⟩
          left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
          right_inv := by rintro ⟨⟨_, _ | _⟩, _⟩ <;> rfl }
    omega
  · have hS2 : S.sideCount (S.graph.rev e) + S.sideCount e = 2 :=
      S.notMem_boundaryDarts_iff.mp he_bdry
    have hempty1 : IsEmpty {p : Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
        Fin (boundaryCycleLen S q) //
        (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).1 = S.graph.rev e} :=
      ⟨fun ⟨p, hp⟩ ↦ he_bdry (rev_mem_boundaryDarts_iff.mp
        (hp ▸ (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).2))⟩
    have hempty2 : IsEmpty {p : Σ q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V,
        Fin (boundaryCycleLen S q) //
        (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).1 = e} :=
      ⟨fun ⟨p, hp⟩ ↦ he_bdry
        (hp ▸ (((nextBoundaryDart S) ^ p.2.1) (baseBoundaryDart S p.1)).2)⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
    omega

/-- **Boundary Disk-Capping (`atids3.tex:226`)**: Sealing each of the `b = boundaryComponentCount S`
boundary components of a polygonal surface model `S` with a `2`-disk produces a closed polygonal
surface model `capBoundary S` on the same `1`-skeleton `S.graph`, with `b` additional faces. -/
noncomputable def capBoundary : SurfaceModel.{u, v, max w u} where
  toPolygonalComplex := capBoundaryComplex S
  finite_face := by
    have _ : Finite (boundarySerreGraph S).V := Subtype.finite
    have _ : Finite (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
      Finite.of_surjective Quiver.WeaklyConnectedComponent.mk Quot.mk_surjective
    change Finite (S.Face ⊕ Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V)
    infer_instance
  connected := S.connected
  hasSurfaceLink := by
    intro v
    have _ : Finite (boundarySerreGraph S).V := Subtype.finite
    have _ : Finite (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
      Finite.of_surjective Quiver.WeaklyConnectedComponent.mk Quot.mk_surjective
    have _ : Finite (capBoundaryComplex S).Face :=
      inferInstanceAs (Finite (S.Face ⊕ Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V))
    rw [(capBoundaryComplex S).hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, Or.inl fun e _ ↦ ?_⟩
    · obtain ⟨_, hconn, _⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
      obtain ⟨⟨e₀⟩, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
      rw [((capBoundaryComplex S).vertexLink v).connected_iff]
      refine ⟨⟨e₀⟩, ?_⟩
      rw [SerreGraph.preconnected_iff]
      intro a b
      obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre a b
      induction p with
      | nil => exact ⟨Quiver.Path.nil⟩
      | @cons x y q harr ih =>
        obtain ⟨p'⟩ := ih
        obtain ⟨⟨⟨c, hc⟩, dir⟩, hsrc, htgt⟩ := harr
        have hc' : (capBoundaryComplex S).cornerVertex ⟨Sum.inl c.1, c.2⟩ = v := by
          rw [← (capBoundaryComplex S).src_outgoing, PolygonalComplex.outgoing_def]
          have h := hc
          rw [← S.src_outgoing, PolygonalComplex.outgoing_def] at h
          exact h
        let v₀ : S.toPolygonalComplex.graph.V := v
        let c' : {c : (capBoundaryComplex S).Corner //
          (capBoundaryComplex S).cornerVertex c = v} := ⟨⟨Sum.inl c.1, c.2⟩, hc'⟩
        let e' : ((capBoundaryComplex S).vertexLink v).E := (c', dir)
        have hsrc_v : (S.toPolygonalComplex.vertexLink v₀).src (⟨c, hc⟩, dir) = x := hsrc
        have htgt_v : (S.toPolygonalComplex.vertexLink v₀).src
            ((S.toPolygonalComplex.vertexLink v₀).rev (⟨c, hc⟩, dir)) = y := htgt
        have hsrc_val := congrArg Subtype.val hsrc_v
        have htgt_val := congrArg Subtype.val htgt_v
        have hsrc' : ((capBoundaryComplex S).vertexLink v).src e' = x := by
          apply Subtype.ext
          change (((capBoundaryComplex S).vertexLink v).src (c', dir)).1 = x.1
          cases dir <;>
            simp only [PolygonalComplex.vertexLink_src_false,
              PolygonalComplex.vertexLink_src_true, PolygonalComplex.incoming_def,
              PolygonalComplex.outgoing_def] at hsrc_val ⊢ <;>
            exact hsrc_val
        have htgt' : ((capBoundaryComplex S).vertexLink v).tgt e' = y := by
          apply Subtype.ext
          have hrev' : ((capBoundaryComplex S).vertexLink v).rev e' = (c', !dir) := rfl
          have hrev0 : (S.toPolygonalComplex.vertexLink v₀).rev (⟨c, hc⟩, dir) =
              (⟨c, hc⟩, !dir) := rfl
          change (((capBoundaryComplex S).vertexLink v).src
            (((capBoundaryComplex S).vertexLink v).rev e')).1 = y.1
          rw [hrev']
          rw [hrev0] at htgt_val
          cases dir <;>
            simp only [Bool.not_false, Bool.not_true,
              PolygonalComplex.vertexLink_src_false, PolygonalComplex.vertexLink_src_true,
              PolygonalComplex.incoming_def, PolygonalComplex.outgoing_def] at htgt_val ⊢ <;>
            exact htgt_val
        exact ⟨p'.cons ⟨e', hsrc', htgt'⟩⟩
    · rw [(capBoundaryComplex S).linkDegree_eq_sideCount_rev_add_sideCount]
      exact capBoundaryComplex_sideCount_rev_add_sideCount S e

/-- Sealing every boundary component of `S` with a `2`-disk produces a closed polygonal surface
model (`atids3.tex:226`). -/
theorem capBoundary_isClosed : (capBoundary S).IsClosed := by
  rw [isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two]
  intro e
  exact capBoundaryComplex_sideCount_rev_add_sideCount S e

/-- **Euler characteristic under boundary capping (`atids3.tex:226`)**:
`χ(capBoundary S) = χ(S) + b`, where `b = boundaryComponentCount S`. -/
theorem capBoundary_eulerChar :
    (capBoundary S).eulerChar = S.eulerChar + (boundaryComponentCount S : ℤ) := by
  have _ : Finite (boundarySerreGraph S).V := Subtype.finite
  have _ : Finite (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
    Finite.of_surjective Quiver.WeaklyConnectedComponent.mk Quot.mk_surjective
  rw [(capBoundary S).eulerChar_def, S.eulerChar_def, boundaryComponentCount]
  change (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge +
      Nat.card (S.Face ⊕ Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) =
    (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face +
      Nat.card (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V)
  rw [Nat.card_sum]
  push_cast
  ring

/-- A consistent orientation `σ` on `S` induces a coherent alignment direction along every step of
`nextBoundaryDart S`. -/
theorem capBoundary_orient_step (σ : S.Face → Bool)
    (hσ : IsConsistentOrientation S.toPolygonalComplex σ)
    (d : S.boundaryDarts)
    (c₁ c₂ : S.Corner)
    (h1 : S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d.1)
    (h2 : S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge (nextBoundaryDart S d).1) :
    (S.orientedSide σ c₁ = d.1) ↔ (S.orientedSide σ c₂ = (nextBoundaryDart S d).1) := by
  classical
  set v : S.graph.V := S.graph.tgt d.1
  set d' : S.boundaryDarts := nextBoundaryDart S d
  have hd_src : S.graph.src (S.graph.rev d.1) = v := S.graph.src_rev d.1
  have hd'_src : S.graph.src d'.1 = v := src_nextBoundaryDartFun S d
  let leavesAlong : (S.vertexLink v).E → Bool := fun x ↦ (σ x.1.1.1 == x.2)
  have hleaves_rev : ∀ x : (S.vertexLink v).E,
      leavesAlong ((S.vertexLink v).rev x) = !leavesAlong x := by
    rintro ⟨c, b⟩
    change (σ c.1.1 == !b) = !(σ c.1.1 == b)
    cases σ c.1.1 <;> cases b <;> rfl
  have hleaves_same_src : ∀ x₁ x₂ : (S.vertexLink v).E,
      x₁ ≠ x₂ → (S.vertexLink v).src x₁ = (S.vertexLink v).src x₂ →
      leavesAlong x₂ = !leavesAlong x₁ := by
    rintro ⟨⟨k₁, hk₁⟩, b₁⟩ ⟨⟨k₂, hk₂⟩, b₂⟩ hne hsrc
    have hsrc_val : ((S.vertexLink v).src (⟨k₁, hk₁⟩, b₁)).1 =
        ((S.vertexLink v).src (⟨k₂, hk₂⟩, b₂)).1 := congrArg Subtype.val hsrc
    let corOf : (S.Corner × Bool) → S.Corner := fun p ↦ if p.2 then p.1 else S.prevCorner p.1
    have hout_cor : ∀ (k : S.Corner) (hk : S.cornerVertex k = v) (b : Bool),
        S.outgoing (corOf (k, b)) =
          if b then ((S.vertexLink v).src (⟨k, hk⟩, b)).1
          else S.graph.rev ((S.vertexLink v).src (⟨k, hk⟩, b)).1 := by
      intro k hk b
      cases b
      · simp only [corOf, Bool.false_eq_true, ↓reduceIte, PolygonalComplex.vertexLink_src_false,
          S.graph.rev_rev, S.incoming_eq_outgoing_prevCorner]
      · simp only [corOf, ↓reduceIte, PolygonalComplex.vertexLink_src_true]
    have hcor_face : ∀ (k : S.Corner) (b : Bool), (corOf (k, b)).1 = k.1 := by
      intro k b; cases b <;> simp [corOf]
    have hcor_ne : corOf (k₁, b₁) ≠ corOf (k₂, b₂) := by
      intro heq
      cases b₁ <;> cases b₂
      · simp only [corOf, Bool.false_eq_true, ↓reduceIte] at heq
        have hk_eq : k₁ = k₂ := by
          have := congrArg S.nextCorner heq
          rwa [S.nextCorner_prevCorner, S.nextCorner_prevCorner] at this
        exact hne (Prod.ext (Subtype.ext hk_eq) rfl)
      · simp only [corOf, Bool.false_eq_true, ↓reduceIte] at heq
        have h1' := hout_cor k₁ hk₁ false
        have h2' := hout_cor k₂ hk₂ true
        simp only [corOf, Bool.false_eq_true, ↓reduceIte] at h1' h2'
        have heq_out : S.outgoing (S.prevCorner k₁) = S.outgoing k₂ := congrArg S.outgoing heq
        rw [h1', h2', hsrc_val] at heq_out
        exact S.graph.rev_ne _ heq_out
      · simp only [corOf, Bool.false_eq_true, ↓reduceIte] at heq
        have h1' := hout_cor k₁ hk₁ true
        have h2' := hout_cor k₂ hk₂ false
        simp only [corOf, Bool.false_eq_true, ↓reduceIte] at h1' h2'
        have heq_out : S.outgoing k₁ = S.outgoing (S.prevCorner k₂) := congrArg S.outgoing heq
        rw [h1', h2', hsrc_val] at heq_out
        exact S.graph.rev_ne _ heq_out.symm
      · simp only [corOf, ↓reduceIte] at heq
        exact hne (Prod.ext (Subtype.ext heq) rfl)
    have hgeom : S.graph.toGeomEdge (S.outgoing (corOf (k₁, b₁))) =
        S.graph.toGeomEdge (S.outgoing (corOf (k₂, b₂))) := by
      rw [hout_cor k₁ hk₁ b₁, hout_cor k₂ hk₂ b₂, hsrc_val]
      cases b₁ <;> cases b₂ <;> simp [S.graph.toGeomEdge_rev]
    have hside := hσ (corOf (k₁, b₁)) (corOf (k₂, b₂)) hcor_ne hgeom
    have hori_val : ∀ (k : S.Corner) (hk : S.cornerVertex k = v) (b : Bool),
        S.orientedSide σ (corOf (k, b)) =
          if (σ k.1 == b) then ((S.vertexLink v).src (⟨k, hk⟩, b)).1
          else S.graph.rev ((S.vertexLink v).src (⟨k, hk⟩, b)).1 := by
      intro k hk b
      have hf : σ (corOf (k, b)).1 = σ k.1 := by rw [hcor_face]
      cases hσk : σ k.1
      · rw [S.orientedSide_of_eq_false (hf.trans hσk), hout_cor k hk b]
        cases b <;> simp [S.graph.rev_rev]
      · rw [S.orientedSide_of_eq_true (hf.trans hσk), hout_cor k hk b]
        cases b <;> simp
    rw [hori_val k₁ hk₁ b₁, hori_val k₂ hk₂ b₂, hsrc_val] at hside
    change (σ k₂.1 == b₂) = !(σ k₁.1 == b₁)
    cases h1b : (σ k₁.1 == b₁) <;> cases h2b : (σ k₂.1 == b₂)
    · exfalso
      simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, S.graph.rev_rev] at hside
      exact S.graph.rev_ne _ hside
    · rfl
    · rfl
    · exfalso
      simp only [h1b, h2b, ↓reduceIte] at hside
      exact S.graph.rev_ne _ hside.symm
  have hconst_reduced : ∀ {a b : (S.vertexLink v).V} (p : (S.vertexLink v).Path a b),
      SerreGraph.Path.IsReduced (S.vertexLink v) p →
      ∀ d₁ ∈ SerreGraph.Path.darts (S.vertexLink v) p,
      ∀ d₂ ∈ SerreGraph.Path.darts (S.vertexLink v) p,
        leavesAlong d₁ = leavesAlong d₂ := by
    intro a b p hp
    have hchain := (SerreGraph.Path.isReduced_iff_isChain (S.vertexLink v) p).mp hp
    have hsrc_chain : ∀ {u w : (S.vertexLink v).V} (q : (S.vertexLink v).Path u w),
        (SerreGraph.Path.darts (S.vertexLink v) q).IsChain
          (fun e f ↦ (S.vertexLink v).tgt e = (S.vertexLink v).src f) := by
      intro u w q
      induction q with
      | nil => simp [SerreGraph.Path.darts_nil]
      | @cons x y q' e ih =>
        rw [SerreGraph.Path.darts_cons]
        exact List.IsChain.append ih (List.isChain_singleton e.1) fun a ha b hb ↦ by
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
          subst hb
          have ha_tgt : (S.vertexLink v).tgt a = x :=
            SerreGraph.Path.tgt_eq_of_mem_getLast?_darts (S.vertexLink v) q' ha
          exact ha_tgt.trans e.2.1.symm
    have hconst_list : ∀ (L : List (S.vertexLink v).E),
        L.IsChain (fun e f ↦ f ≠ (S.vertexLink v).rev e) →
        L.IsChain (fun e f ↦ (S.vertexLink v).tgt e = (S.vertexLink v).src f) →
        ∀ x ∈ L, ∀ y ∈ L, leavesAlong x = leavesAlong y := by
      intro L
      induction L with
      | nil => intro _ _ _ hx; simp at hx
      | cons e rest ih =>
        intro hred hadj
        have hstep_head : ∀ y ∈ rest, leavesAlong e = leavesAlong y := by
          cases rest with
          | nil => intro _ hy; simp at hy
          | cons f tail =>
            have hne_ef : f ≠ (S.vertexLink v).rev e := (List.isChain_cons_cons.mp hred).1
            have hsrc_ef : (S.vertexLink v).src ((S.vertexLink v).rev e) =
                (S.vertexLink v).src f := by
              rw [(S.vertexLink v).src_rev]
              exact (List.isChain_cons_cons.mp hadj).1
            have hsame : leavesAlong e = leavesAlong f := by
              have h := hleaves_same_src ((S.vertexLink v).rev e) f hne_ef.symm hsrc_ef
              rw [hleaves_rev, Bool.not_not] at h
              exact h.symm
            intro y hy
            exact hsame.trans
              (ih (List.IsChain.tail hred) (List.IsChain.tail hadj) f (by simp) y hy)
        intro x hx y hy
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact hstep_head y hy
        · exact (hstep_head x hx).symm
        · exact ih (List.IsChain.tail hred) (List.IsChain.tail hadj) x hx y hy
    exact hconst_list _ hchain (hsrc_chain p)
  obtain ⟨_, hconn, _⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
  obtain ⟨_, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
  let a₀ : (S.vertexLink v).V := ⟨S.graph.rev d.1, hd_src⟩
  let b₀ : (S.vertexLink v).V := ⟨d'.1, hd'_src⟩
  obtain ⟨p₀⟩ := (S.vertexLink v).preconnected_iff.mp hpre a₀ b₀
  let p := SerreGraph.Path.reduce (S.vertexLink v) p₀
  have hp_red : SerreGraph.Path.IsReduced (S.vertexLink v) p :=
    SerreGraph.Path.isReduced_reduce (S.vertexLink v) p₀
  have hab_ne : a₀ ≠ b₀ := fun h ↦
    (nextBoundaryDartFun_ne_rev S d) (congrArg Subtype.val h).symm
  have hdarts_ne : SerreGraph.Path.darts (S.vertexLink v) p ≠ [] := fun hnil ↦
    hab_ne (SerreGraph.Path.eq_of_darts_eq_nil (S.vertexLink v) p hnil)
  obtain ⟨x_first, hxf_head⟩ := Option.ne_none_iff_exists'.mp
    (List.head?_eq_none_iff.not.mpr hdarts_ne)
  obtain ⟨x_last, hxl_last⟩ := Option.ne_none_iff_exists'.mp
    (List.getLast?_eq_none_iff.not.mpr hdarts_ne)
  have hxf_mem : x_first ∈ SerreGraph.Path.darts (S.vertexLink v) p :=
    List.mem_of_head? hxf_head
  have hxl_mem : x_last ∈ SerreGraph.Path.darts (S.vertexLink v) p :=
    List.mem_of_getLast? hxl_last
  have hxf_src : (S.vertexLink v).src x_first = a₀ :=
    SerreGraph.Path.src_eq_of_mem_head?_darts (S.vertexLink v) p hxf_head
  have hxl_tgt : (S.vertexLink v).tgt x_last = b₀ :=
    SerreGraph.Path.tgt_eq_of_mem_getLast?_darts (S.vertexLink v) p hxl_last
  have heq_leaves : leavesAlong x_first = leavesAlong x_last :=
    hconst_reduced p hp_red x_first hxf_mem x_last hxl_mem
  have hlink_to_side : ∀ (x : (S.vertexLink v).E) (e : S.graph.E) (he : S.graph.src e = v)
      (c : S.Corner), (S.vertexLink v).src x = ⟨e, he⟩ →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge e →
      e ∈ S.boundaryDarts →
      (S.orientedSide σ c = e ↔ leavesAlong x = true) := by
    rintro ⟨⟨k, hk⟩, b⟩ e he c hx hcg he_bdry
    have hx_val : ((S.vertexLink v).src (⟨k, hk⟩, b)).1 = e := congrArg Subtype.val hx
    let k' : S.Corner := if b then k else S.prevCorner k
    have hk'_out : S.outgoing k' = if b then e else S.graph.rev e := by
      cases b
      · simp only [k', Bool.false_eq_true, ↓reduceIte, ← S.incoming_eq_outgoing_prevCorner]
        have := (S.vertexLink_src_false ⟨k, hk⟩).symm.trans hx_val
        have := congrArg S.graph.rev this
        rwa [S.graph.rev_rev] at this
      · simp only [k', ↓reduceIte]
        exact (S.vertexLink_src_true ⟨k, hk⟩).symm.trans hx_val
    have hk'_eq : c = k' := by
      have hsc1 : S.sideCount (S.graph.rev e) + S.sideCount e = 1 :=
        S.mem_boundaryDarts_iff.mp he_bdry
      have hcard_geom : Nat.card {u : S.Corner //
          S.graph.toGeomEdge (S.outgoing u) = S.graph.toGeomEdge e} = 1 := by
        rw [← hsc1, S.sideCount_def, S.sideCount_def, ← Nat.card_sum]
        refine Nat.card_congr
          { toFun := fun ⟨u, hu⟩ ↦
              if h : S.outgoing u = e then Sum.inr ⟨u, h⟩
              else Sum.inl ⟨u, (S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hu.symm).resolve_left h⟩
            invFun := fun s ↦ match s with
              | Sum.inl ⟨u, hu⟩ => ⟨u, by rw [hu, S.graph.toGeomEdge_rev]⟩
              | Sum.inr ⟨u, hu⟩ => ⟨u, by rw [hu]⟩
            left_inv := fun ⟨u, hu⟩ ↦ by
              by_cases h : S.outgoing u = e <;> simp [h]
            right_inv := fun s ↦ by
              rcases s with ⟨u, hu⟩ | ⟨u, hu⟩
              · have hne : S.outgoing u ≠ e := by rw [hu]; exact S.graph.rev_ne e
                simp [hne]
              · simp [hu] }
      have _ : Finite {u : S.Corner //
          S.graph.toGeomEdge (S.outgoing u) = S.graph.toGeomEdge e} := Subtype.finite
      have hsub : Subsingleton {u : S.Corner //
          S.graph.toGeomEdge (S.outgoing u) = S.graph.toGeomEdge e} :=
        (Nat.card_eq_one_iff_unique.mp hcard_geom).1
      have hk'_geom : S.graph.toGeomEdge (S.outgoing k') = S.graph.toGeomEdge e := by
        rw [hk'_out]; cases b <;> simp [S.graph.toGeomEdge_rev]
      exact congrArg Subtype.val (hsub.elim ⟨c, hcg⟩ ⟨k', hk'_geom⟩)
    subst hk'_eq
    have hf : σ k'.1 = σ k.1 := by cases b <;> simp [k']
    change S.orientedSide σ k' = e ↔ (σ k.1 == b) = true
    cases hσk : σ k.1
    · rw [S.orientedSide_of_eq_false (hf.trans hσk), hk'_out]
      cases b <;> simp [S.graph.rev_rev, S.graph.rev_ne e]
    · rw [S.orientedSide_of_eq_true (hf.trans hσk), hk'_out]
      cases b <;> simp [S.graph.rev_ne e]
  have h1_iff := hlink_to_side x_first (S.graph.rev d.1) hd_src c₁ hxf_src
    (h1.trans (S.graph.toGeomEdge_rev d.1).symm) (rev_mem_boundaryDarts_iff.mpr d.2)
  have h2_iff := hlink_to_side ((S.vertexLink v).rev x_last) d'.1 hd'_src c₂
    (by rw [(S.vertexLink v).src_rev]; exact hxl_tgt) h2 d'.2
  have hc1_or : S.orientedSide σ c₁ = d.1 ∨ S.orientedSide σ c₁ = S.graph.rev d.1 := by
    have hg : S.graph.toGeomEdge (S.orientedSide σ c₁) = S.graph.toGeomEdge d.1 := by
      cases h : σ c₁.1
      · rw [S.orientedSide_of_eq_false h, S.graph.toGeomEdge_rev, h1]
      · rw [S.orientedSide_of_eq_true h, h1]
    exact S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hg.symm
  have hc1_not_iff : (S.orientedSide σ c₁ = d.1) ↔ ¬ (S.orientedSide σ c₁ = S.graph.rev d.1) := by
    rcases hc1_or with h | h
    · rw [h]; exact ⟨fun _ h' ↦ S.graph.rev_ne d.1 h'.symm, fun _ ↦ rfl⟩
    · rw [h]; exact ⟨fun h' ↦ absurd h' (S.graph.rev_ne d.1), fun hn ↦ absurd rfl hn⟩
  rw [hc1_not_iff, h1_iff, h2_iff, hleaves_rev, ← heq_leaves]
  cases leavesAlong x_first <;> simp

/-- **Orientability Preservation under Boundary Capping (`atids3.tex:226`)**:
Sealing every boundary component of a polygonal surface model `S` with a `2`-disk preserves
orientability: `(capBoundary S).IsOrientable ↔ S.IsOrientable`. -/
theorem capBoundary_isOrientable_iff : (capBoundary S).IsOrientable ↔ S.IsOrientable := by
  classical
  have hout_inl : ∀ (f : S.Face) (i : Fin ((capBoundary S).sides (Sum.inl f))),
      (capBoundary S).outgoing ⟨Sum.inl f, i⟩ = S.outgoing ⟨f, i⟩ := fun _ _ ↦ by
    rw [outgoing_def, outgoing_def]; rfl
  have hout_inr : ∀ (q : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V)
      (i : Fin ((capBoundary S).sides (Sum.inr q))),
      (capBoundary S).outgoing ⟨Sum.inr q, i⟩ =
        (((nextBoundaryDart S) ^ i.1) (baseBoundaryDart S q)).1 := fun _ _ ↦ by
    rw [outgoing_def]; rfl
  have hori_inl : ∀ (σ_cap : (capBoundary S).Face → Bool) (f : S.Face)
      (i : Fin ((capBoundary S).sides (Sum.inl f))),
      (capBoundary S).orientedSide σ_cap ⟨Sum.inl f, i⟩ =
        S.orientedSide (fun x ↦ σ_cap (Sum.inl x)) ⟨f, i⟩ := fun σ_cap f i ↦ by
    cases h : σ_cap (Sum.inl f)
    · rw [(capBoundary S).orientedSide_of_eq_false h, S.orientedSide_of_eq_false h, hout_inl]; rfl
    · rw [(capBoundary S).orientedSide_of_eq_true h, S.orientedSide_of_eq_true h, hout_inl]
  constructor
  · intro hcap
    rw [isOrientable_iff_exists_isConsistentOrientation] at hcap ⊢
    obtain ⟨σ_cap, hσ_cap⟩ := hcap
    refine ⟨fun f ↦ σ_cap (Sum.inl f), fun c₁ c₂ hne hgeom ↦ ?_⟩
    rcases c₁ with ⟨f₁, i₁⟩; rcases c₂ with ⟨f₂, i₂⟩
    have hne' : (⟨Sum.inl f₁, i₁⟩ : (capBoundary S).Corner) ≠ ⟨Sum.inl f₂, i₂⟩ := by
      intro h
      apply hne
      cases h; rfl
    have hgeom' : (capBoundary S).graph.toGeomEdge ((capBoundary S).outgoing ⟨Sum.inl f₁, i₁⟩) =
        (capBoundary S).graph.toGeomEdge ((capBoundary S).outgoing ⟨Sum.inl f₂, i₂⟩) :=
      (congrArg S.graph.toGeomEdge (hout_inl f₁ i₁)).trans
        (hgeom.trans (congrArg S.graph.toGeomEdge (hout_inl f₂ i₂)).symm)
    have hres := hσ_cap ⟨Sum.inl f₁, i₁⟩ ⟨Sum.inl f₂, i₂⟩ hne' hgeom'
    exact (hori_inl σ_cap f₂ i₂).symm.trans
      (hres.trans (congrArg S.graph.rev (hori_inl σ_cap f₁ i₁)))
  · intro ho
    rw [isOrientable_iff_exists_isConsistentOrientation] at ho ⊢
    obtain ⟨σ, hσ⟩ := ho
    have hex_corner : ∀ d : S.boundaryDarts,
        ∃ c : S.Corner, S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.1 := by
      intro d
      obtain ⟨c, hc | hc⟩ := S.exists_outgoing_eq d.1
      · exact ⟨c, congrArg S.graph.toGeomEdge hc⟩
      · exact ⟨c, (congrArg S.graph.toGeomEdge hc).trans (S.graph.toGeomEdge_rev d.1)⟩
    let isAligned : S.boundaryDarts → Bool := fun d ↦
      decide (S.orientedSide σ (hex_corner d).choose = d.1)
    have hisAligned_spec : ∀ (d : S.boundaryDarts) (c : S.Corner),
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.1 →
        (S.orientedSide σ c = d.1 ↔ isAligned d = true) := by
      intro d c hc
      have hc' : S.graph.toGeomEdge (S.outgoing (hex_corner d).choose) =
          S.graph.toGeomEdge d.1 := (hex_corner d).choose_spec
      have heq_c : c = (hex_corner d).choose := by
        by_contra hne
        have hsc1 := S.mem_boundaryDarts_iff.mp d.2
        have hsum : S.sideCount (S.graph.rev d.1) + S.sideCount d.1 = 1 := hsc1
        have h2 : 2 ≤ S.sideCount (S.graph.rev d.1) + S.sideCount d.1 := by
          rw [S.sideCount_def, S.sideCount_def, ← Nat.card_sum]
          have _ : Finite {u : S.Corner // S.outgoing u = S.graph.rev d.1} := Subtype.finite
          have _ : Finite {u : S.Corner // S.outgoing u = d.1} := Subtype.finite
          have _ : Fintype ({u : S.Corner // S.outgoing u = S.graph.rev d.1} ⊕
              {u : S.Corner // S.outgoing u = d.1}) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          let mk : ∀ u : S.Corner, S.graph.toGeomEdge (S.outgoing u) = S.graph.toGeomEdge d.1 →
              {u : S.Corner // S.outgoing u = S.graph.rev d.1} ⊕
              {u : S.Corner // S.outgoing u = d.1} := fun u hu ↦
            if h : S.outgoing u = d.1 then Sum.inr ⟨u, h⟩
            else Sum.inl ⟨u, (S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hu.symm).resolve_left h⟩
          have hmne : mk c hc ≠ mk (hex_corner d).choose hc' := by
            intro hmk
            by_cases h1 : S.outgoing c = d.1 <;>
              by_cases h2 : S.outgoing (hex_corner d).choose = d.1 <;>
              simp only [mk, h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq,
                Subtype.mk.injEq, reduceCtorEq] at hmk
            · exact hne hmk
            · exact hne hmk
          exact Fintype.one_lt_card_iff.mpr ⟨_, _, hmne⟩
        omega
      rw [heq_c]
      simp [isAligned]
    have hisAligned_step : ∀ d : S.boundaryDarts,
        isAligned (nextBoundaryDart S d) = isAligned d := by
      intro d
      have hiff := capBoundary_orient_step S σ hσ d (hex_corner d).choose
        (hex_corner (nextBoundaryDart S d)).choose (hex_corner d).choose_spec
        (hex_corner (nextBoundaryDart S d)).choose_spec
      rw [hisAligned_spec d _ (hex_corner d).choose_spec,
        hisAligned_spec (nextBoundaryDart S d) _
          (hex_corner (nextBoundaryDart S d)).choose_spec] at hiff
      cases ha : isAligned d <;> cases hb : isAligned (nextBoundaryDart S d) <;>
        simp [ha, hb] at hiff ⊢
    have hisAligned_pow : ∀ (n : ℕ) (d : S.boundaryDarts),
        isAligned (((nextBoundaryDart S) ^ n) d) = isAligned d := by
      intro n
      induction n with
      | zero => intro d; rfl
      | succ n ih =>
        intro d
        rw [pow_succ', Equiv.Perm.mul_apply, hisAligned_step, ih]
    let σ_cap : (capBoundary S).Face → Bool :=
      Sum.elim σ (fun q ↦ !isAligned (baseBoundaryDart S q))
    refine ⟨σ_cap, fun c₁ c₂ hne hgeom ↦ ?_⟩
    rcases c₁ with ⟨f₁ | q₁, i₁⟩ <;> rcases c₂ with ⟨f₂ | q₂, i₂⟩
    · have hne' : (⟨f₁, i₁⟩ : S.Corner) ≠ ⟨f₂, i₂⟩ := fun h ↦ by
        apply hne
        cases h; rfl
      have hgeom' : S.graph.toGeomEdge (S.outgoing ⟨f₁, i₁⟩) =
          S.graph.toGeomEdge (S.outgoing ⟨f₂, i₂⟩) := by
        have h1 := hout_inl f₁ i₁
        have h2 := hout_inl f₂ i₂
        exact (congrArg S.graph.toGeomEdge h1).symm.trans
          (hgeom.trans (congrArg S.graph.toGeomEdge h2))
      rw [hori_inl, hori_inl]
      exact hσ ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ hne' hgeom'
    · set d : S.boundaryDarts := ((nextBoundaryDart S) ^ i₂.1) (baseBoundaryDart S q₂)
      have hgeom' : S.graph.toGeomEdge (S.outgoing ⟨f₁, i₁⟩) = S.graph.toGeomEdge d.1 :=
        (congrArg S.graph.toGeomEdge (hout_inl f₁ i₁)).symm.trans
          (hgeom.trans (congrArg S.graph.toGeomEdge (hout_inr q₂ i₂)))
      have halign : isAligned d = isAligned (baseBoundaryDart S q₂) := hisAligned_pow i₂.1 _
      have hori_f : S.orientedSide σ ⟨f₁, i₁⟩ =
          if isAligned d then d.1 else S.graph.rev d.1 := by
        have hor : S.orientedSide σ ⟨f₁, i₁⟩ = d.1 ∨
            S.orientedSide σ ⟨f₁, i₁⟩ = S.graph.rev d.1 := by
          have hg : S.graph.toGeomEdge (S.orientedSide σ ⟨f₁, i₁⟩) = S.graph.toGeomEdge d.1 := by
            cases h : σ f₁
            · rw [S.orientedSide_of_eq_false h, S.graph.toGeomEdge_rev, hgeom']
            · rw [S.orientedSide_of_eq_true h, hgeom']
          exact S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hg.symm
        cases ha : isAligned d
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne_d : S.orientedSide σ ⟨f₁, i₁⟩ ≠ d.1 := fun h ↦ by
            have := (hisAligned_spec d ⟨f₁, i₁⟩ hgeom').mp h
            rw [ha] at this; exact Bool.noConfusion this
          exact hor.resolve_left hne_d
        · simp only [↓reduceIte]
          exact (hisAligned_spec d ⟨f₁, i₁⟩ hgeom').mpr ha
      rw [hori_inl]
      change (capBoundary S).orientedSide σ_cap ⟨Sum.inr q₂, i₂⟩ =
        S.graph.rev (S.orientedSide σ ⟨f₁, i₁⟩)
      rw [hori_f]
      cases ha : isAligned (baseBoundaryDart S q₂)
      · rw [halign, ha]
        simp only [Bool.false_eq_true, ↓reduceIte, S.graph.rev_rev]
        rw [(capBoundary S).orientedSide_of_eq_true (by simp [σ_cap, ha]), hout_inr]
      · rw [halign, ha]
        simp only [↓reduceIte]
        rw [(capBoundary S).orientedSide_of_eq_false (by simp [σ_cap, ha]), hout_inr]
        rfl
    · set d : S.boundaryDarts := ((nextBoundaryDart S) ^ i₁.1) (baseBoundaryDart S q₁)
      have hgeom' : S.graph.toGeomEdge (S.outgoing ⟨f₂, i₂⟩) = S.graph.toGeomEdge d.1 :=
        (congrArg S.graph.toGeomEdge (hout_inl f₂ i₂)).symm.trans
          (hgeom.symm.trans (congrArg S.graph.toGeomEdge (hout_inr q₁ i₁)))
      have halign : isAligned d = isAligned (baseBoundaryDart S q₁) := hisAligned_pow i₁.1 _
      have hori_f : S.orientedSide σ ⟨f₂, i₂⟩ =
          if isAligned d then d.1 else S.graph.rev d.1 := by
        have hor : S.orientedSide σ ⟨f₂, i₂⟩ = d.1 ∨
            S.orientedSide σ ⟨f₂, i₂⟩ = S.graph.rev d.1 := by
          have hg : S.graph.toGeomEdge (S.orientedSide σ ⟨f₂, i₂⟩) = S.graph.toGeomEdge d.1 := by
            cases h : σ f₂
            · rw [S.orientedSide_of_eq_false h, S.graph.toGeomEdge_rev, hgeom']
            · rw [S.orientedSide_of_eq_true h, hgeom']
          exact S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hg.symm
        cases ha : isAligned d
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne_d : S.orientedSide σ ⟨f₂, i₂⟩ ≠ d.1 := fun h ↦ by
            have := (hisAligned_spec d ⟨f₂, i₂⟩ hgeom').mp h
            rw [ha] at this; exact Bool.noConfusion this
          exact hor.resolve_left hne_d
        · simp only [↓reduceIte]
          exact (hisAligned_spec d ⟨f₂, i₂⟩ hgeom').mpr ha
      rw [hori_inl]
      change S.orientedSide σ ⟨f₂, i₂⟩ =
        S.graph.rev ((capBoundary S).orientedSide σ_cap ⟨Sum.inr q₁, i₁⟩)
      rw [hori_f]
      cases ha : isAligned (baseBoundaryDart S q₁)
      · rw [halign, ha]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(capBoundary S).orientedSide_of_eq_true (by simp [σ_cap, ha]), hout_inr]
      · rw [halign, ha]
        simp only [↓reduceIte]
        rw [(capBoundary S).orientedSide_of_eq_false (by simp [σ_cap, ha]), hout_inr]
        exact (S.graph.rev_rev d.1).symm
    · exfalso
      set d₁ : S.boundaryDarts := ((nextBoundaryDart S) ^ i₁.1) (baseBoundaryDart S q₁)
      set d₂ : S.boundaryDarts := ((nextBoundaryDart S) ^ i₂.1) (baseBoundaryDart S q₂)
      have hgeom' : S.graph.toGeomEdge d₁.1 = S.graph.toGeomEdge d₂.1 :=
        (congrArg S.graph.toGeomEdge (hout_inr q₁ i₁)).symm.trans
          (hgeom.trans (congrArg S.graph.toGeomEdge (hout_inr q₂ i₂)))
      have hor : d₂ = d₁ ∨ d₂ = S.boundaryDartRevEquiv d₁ := by
        rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom' with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext (h.trans (coe_boundaryDartRevEquiv_apply S d₁).symm))
      have hsc1 : (nextBoundaryDart S).SameCycle (baseBoundaryDart S q₁) d₁ :=
        ⟨(i₁.1 : ℤ), by simp [d₁]⟩
      have hsc2 : (nextBoundaryDart S).SameCycle (baseBoundaryDart S q₂) d₂ :=
        ⟨(i₂.1 : ℤ), by simp [d₂]⟩
      have hq : q₁ = q₂ := by
        have hc1 := (sameCycle_nextBoundaryDart_iff_geomEdge S
          (baseBoundaryDart S q₁) d₁).mp (Or.inl hsc1)
        have hc2 := (sameCycle_nextBoundaryDart_iff_geomEdge S
          (baseBoundaryDart S q₂) d₂).mp (Or.inl hsc2)
        have h12 : Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d₁) =
            Quiver.WeaklyConnectedComponent.mk ((boundarySerreGraph S).src d₂) := by
          rcases hor with h | h
          · rw [h]
          · exact (sameCycle_nextBoundaryDart_iff_geomEdge S d₁ d₂).mp
              (Or.inr (by rw [h, S.boundaryDartRevEquiv_apply_apply]))
        exact (baseBoundaryDart_component S q₁).symm.trans
          (hc1.trans (h12.trans (hc2.symm.trans (baseBoundaryDart_component S q₂))))
      subst hq
      rcases hor with h | h
      · have hi : i₁ = i₂ :=
          Fin.ext (pow_inj_of_lt_boundaryCycleLen S i₁.2 i₂.2 h.symm)
        subst hi
        exact hne rfl
      · exact not_sameCycle_nextBoundaryDart_rev S d₁ (hsc1.symm.trans (h ▸ hsc2))

end BoundaryCapping

end Papers.arxiv_2502_09958
