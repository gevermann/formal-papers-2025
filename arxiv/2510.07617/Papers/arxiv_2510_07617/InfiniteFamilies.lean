module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Adjoining universal
   inverses to families of elements of free monoids", arXiv:2510.07617,
   https://arxiv.org/abs/2510.07617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07617.InvertibleElements
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Computability.RE
import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjoining Inverses to Arbitrary Families and Undecidable Overlap-Free Sets

This module formalizes Section 5 of George M. Bergman's paper on adjoining universal inverses to
families of elements of free monoids:

1. **Preimage of units under homomorphisms out of $\langle X\rangle$**:
   for any monoid homomorphism $f : \langle X\rangle \to^* M$, the submonoid
   $N = \{w \in \langle X\rangle \mid f(w) \in M^\times\}$ (`invPreimageSubmonoid f`) is free on its
   unique overlap-free generating set $T$ of indecomposable nonidentity elements
   (`invPreimageIndecomposable f`), and every overlap-free subset $T \subseteq \langle X\rangle
   \setminus \{1\}$ arises this way from `FreeAdjoinInv.of T`.
2. **Affine line counterexample**:
   the homomorphism $\langle x, y\rangle \to^* (\mathbb{R} \simeq^a_{\mathbb{R}} \mathbb{R})$
   sending $x \mapsto (t \mapsto t / 2)$ and $y \mapsto (t \mapsto (t + 1) / 2)$ is injective on the
   free monoid $\langle x, y\rangle$, whereas the induced homomorphism from the free group $F(x, y)$
   is not injective because the commutator subgroup of the affine group of $\mathbb{R}$ is abelian.
3. **Direct-limit finite support and arbitrary subsets $S \subseteq \langle X\rangle$**:
   every unit in $\langle X : \mathbf{i}(S)\rangle$ coming from $\langle X\rangle$ already becomes a
   unit in $\langle X : \mathbf{i}(F)\rangle$ for a finite subset $F \subseteq S$, yielding
   existence and uniqueness of the overlap-free subset $T$ inverse-equivalent to an arbitrary
   subset $S \subseteq \langle X\rangle$ together with the four equivalent characterizations
   `(i)`, `(ii)`, `(ii')`, and `(iii)` of membership in $T$.
4. **Infinite and undecidable overlap-free families over finite alphabets**:
   the overlap-free families $\{x y^i z \mid i \in A\} \subseteq \langle x, y, z\rangle$ and
   $\{x^i y^i \mid i \in A\} \subseteq \langle x, y\rangle$ ($A \subseteq \mathbb{N}$), showing
   that infinite overlap-free sets and non-computable overlap-free sets exist over finite
   alphabets.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_07617.invPreimageSubmonoid`,
  `Papers.arxiv_2510_07617.invPreimageIndecomposable`,
  `Papers.arxiv_2510_07617.submonoid_closure_invPreimageIndecomposable`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_invPreimageIndecomposable`,
  `Papers.arxiv_2510_07617.freeMonoidEquivInvPreimageSubmonoid`,
  `Papers.arxiv_2510_07617.invPreimageIndecomposable_unique_of_isOverlapFreeSet`,
  `Papers.arxiv_2510_07617.invPreimageSubmonoid_freeAdjoinInv_of`,
  `Papers.arxiv_2510_07617.invPreimageIndecomposable_freeAdjoinInv_of`.
- `Papers.arxiv_2510_07617.affineHalfShift`, `Papers.arxiv_2510_07617.affineMidShift`,
  `Papers.arxiv_2510_07617.affineFreeMonoidHom`,
  `Papers.arxiv_2510_07617.affineFreeGroupHom`,
  `Papers.arxiv_2510_07617.affineFreeMonoidHom_injective`,
  `Papers.arxiv_2510_07617.not_injective_affineFreeGroupHom`.
- `Papers.arxiv_2510_07617.exists_finset_subset_isUnit_freeAdjoinInv_of`,
  `Papers.arxiv_2510_07617.isInverseEquiv_indecomposableInvertibleWords`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_indecomposableInvertibleWords`,
  `Papers.arxiv_2510_07617.existsUnique_overlapFree_isInverseEquiv`,
  `Papers.arxiv_2510_07617.mem_indecomposableInvertibleWords_iff_not_leftInvertible_prefix`,
  `Papers.arxiv_2510_07617.mem_indecomposableInvertibleWords_iff_not_rightInvertible_suffix`,
  `Papers.arxiv_2510_07617.mem_indecomposableInvertibleWords_iff_eventually_finset`.
- `Papers.arxiv_2510_07617.xyPowZWord`, `Papers.arxiv_2510_07617.xyPowZWord_injective`,
  `Papers.arxiv_2510_07617.xyPowZFamily`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_xyPowZFamily`,
  `Papers.arxiv_2510_07617.infinite_xyPowZFamily`,
  `Papers.arxiv_2510_07617.not_computablePred_xyPowZFamily`,
  `Papers.arxiv_2510_07617.xPowYPowWord`, `Papers.arxiv_2510_07617.xPowYPowWord_injective`,
  `Papers.arxiv_2510_07617.xPowYPowFamily`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_xPowYPowFamily`,
  `Papers.arxiv_2510_07617.infinite_xPowYPowFamily`,
  `Papers.arxiv_2510_07617.not_computablePred_xPowYPowFamily`.

## Source correspondence

- `monoids_and_invs.tex`:
  - Section 5 (`\label{S.inf}`, lines 835–1020):
    - Proposition 5.1 and Displays `(5.2)`, `(5.3)`
      (`\label{d.T=}`, lines 844–893): `invPreimageSubmonoid`, `invPreimageIndecomposable`,
      `submonoid_closure_invPreimageIndecomposable`, `isOverlapFreeSet_invPreimageIndecomposable`,
      `freeMonoidEquivInvPreimageSubmonoid`,
      `invPreimageIndecomposable_unique_of_isOverlapFreeSet`,
      `invPreimageSubmonoid_freeAdjoinInv_of`, `invPreimageIndecomposable_freeAdjoinInv_of`
    - Lines 895–910: `affineHalfShift`, `affineMidShift`, `affineFreeMonoidHom`,
      `affineFreeGroupHom`, `affineFreeMonoidHom_injective`, `not_injective_affineFreeGroupHom`
    - Proposition 5.4 (`\label{P.inv_gen}`, lines 916–1002):
      `exists_finset_subset_isUnit_freeAdjoinInv_of`,
      `isInverseEquiv_indecomposableInvertibleWords`,
      `isOverlapFreeSet_indecomposableInvertibleWords`, `existsUnique_overlapFree_isInverseEquiv`,
      `mem_indecomposableInvertibleWords_iff_not_leftInvertible_prefix`,
      `mem_indecomposableInvertibleWords_iff_not_rightInvertible_suffix`,
      `mem_indecomposableInvertibleWords_iff_eventually_finset`
    - Lines 1004–1020: `xyPowZWord`, `xyPowZWord_injective`, `xyPowZFamily`,
      `isOverlapFreeSet_xyPowZFamily`, `infinite_xyPowZFamily`,
      `not_computablePred_xyPowZFamily`, `xPowYPowWord`, `xPowYPowWord_injective`,
      `xPowYPowFamily`, `isOverlapFreeSet_xPowYPowFamily`, `infinite_xPowYPowFamily`,
      `not_computablePred_xPowYPowFamily`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07617

universe u v

/-! ### 1. Preimage of Units under Homomorphisms out of Free Monoids -/

section UnitPreimage

variable {X : Type u} {M : Type v} [Monoid M]

private lemma eq_one_of_len_eq_zero' {α : Type*} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 :=
  FreeMonoid.ext (List.length_eq_zero_iff.mp h)

private lemma len_pos_of_ne_one' {α : Type*} {w : FreeMonoid α} (hw : w ≠ 1) :
    0 < w.toList.length :=
  Nat.pos_of_ne_zero fun h ↦ hw (eq_one_of_len_eq_zero' h)

/-- The submonoid $N = \{w \in \langle X\rangle \mid f(w) \in M^\times\}$ of words mapped to
two-sided units by a monoid homomorphism $f : \langle X\rangle \to^* M$. -/
@[expose] def invPreimageSubmonoid (f : FreeMonoid X →* M) : Submonoid (FreeMonoid X) where
  carrier := {w | IsUnit (f w)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := show IsUnit (f (a * b)) from map_mul f a b ▸ ha.mul hb

@[simp, grind =] lemma mem_invPreimageSubmonoid_iff {f : FreeMonoid X →* M} {w : FreeMonoid X} :
    w ∈ invPreimageSubmonoid f ↔ IsUnit (f w) := Iff.rfl

/-- The set $T = \{w \in N \setminus \{1\} \mid w \text{ is not a product of two nonidentity
elements of } N\}$ of indecomposable nonidentity words in `invPreimageSubmonoid f`. -/
@[expose] def invPreimageIndecomposable (f : FreeMonoid X →* M) : Set (FreeMonoid X) :=
  {w | w ∈ invPreimageSubmonoid f ∧ w ≠ 1 ∧
    ¬ ∃ a b : FreeMonoid X, a ∈ invPreimageSubmonoid f ∧ a ≠ 1 ∧
      b ∈ invPreimageSubmonoid f ∧ b ≠ 1 ∧ w = a * b}

lemma invPreimageIndecomposable_def (f : FreeMonoid X →* M) :
    invPreimageIndecomposable f =
      {w | w ∈ invPreimageSubmonoid f ∧ w ≠ 1 ∧
        ¬ ∃ a b : FreeMonoid X, a ∈ invPreimageSubmonoid f ∧ a ≠ 1 ∧
          b ∈ invPreimageSubmonoid f ∧ b ≠ 1 ∧ w = a * b} := rfl

@[simp, grind =] lemma mem_invPreimageIndecomposable_iff {f : FreeMonoid X →* M}
    {w : FreeMonoid X} :
    w ∈ invPreimageIndecomposable f ↔
      w ∈ invPreimageSubmonoid f ∧ w ≠ 1 ∧
        ¬ ∃ a b : FreeMonoid X, a ∈ invPreimageSubmonoid f ∧ a ≠ 1 ∧
          b ∈ invPreimageSubmonoid f ∧ b ≠ 1 ∧ w = a * b := Iff.rfl

private lemma mem_closure_invPreimageIndecomposable_of_len (f : FreeMonoid X →* M) :
    ∀ n : ℕ, ∀ w : FreeMonoid X, w.toList.length = n →
      w ∈ invPreimageSubmonoid f → w ∈ Submonoid.closure (invPreimageIndecomposable f)
  | 0, w, hlen, _ => eq_one_of_len_eq_zero' hlen ▸ Submonoid.one_mem _
  | n + 1, w, hlen, hw => by
    have hw_ne : w ≠ 1 := fun h0 ↦ by simp [h0] at hlen
    by_cases hdecomp : ∃ a b : FreeMonoid X, a ∈ invPreimageSubmonoid f ∧ a ≠ 1 ∧
        b ∈ invPreimageSubmonoid f ∧ b ≠ 1 ∧ w = a * b
    · rcases hdecomp with ⟨a, b, ha, ha_ne, hb, hb_ne, rfl⟩
      have ha_pos := len_pos_of_ne_one' ha_ne
      have hb_pos := len_pos_of_ne_one' hb_ne
      have hlt_a : a.toList.length < n + 1 := by
        rw [FreeMonoid.toList_mul, List.length_append] at hlen; omega
      have hlt_b : b.toList.length < n + 1 := by
        rw [FreeMonoid.toList_mul, List.length_append] at hlen; omega
      exact Submonoid.mul_mem _
        (mem_closure_invPreimageIndecomposable_of_len f _ a rfl ha)
        (mem_closure_invPreimageIndecomposable_of_len f _ b rfl hb)
    · exact Submonoid.subset_closure ⟨hw, hw_ne, hdecomp⟩
termination_by n => n
decreasing_by
  · exact hlt_a
  · exact hlt_b

/-- The indecomposable nonidentity elements `invPreimageIndecomposable f` generate
`invPreimageSubmonoid f`. -/
theorem submonoid_closure_invPreimageIndecomposable (f : FreeMonoid X →* M) :
    Submonoid.closure (invPreimageIndecomposable f) = invPreimageSubmonoid f :=
  le_antisymm (Submonoid.closure_le.mpr fun _ hw ↦ hw.1) fun w hw ↦
    mem_closure_invPreimageIndecomposable_of_len f _ w rfl hw

/-- For every monoid homomorphism $f : \langle X\rangle \to^* M$, the indecomposable generating set
`invPreimageIndecomposable f` is overlap-free. -/
theorem isOverlapFreeSet_invPreimageIndecomposable (f : FreeMonoid X →* M) :
    IsOverlapFreeSet (invPreimageIndecomposable f) := by
  refine ⟨fun _ hw ↦ hw.2.1, fun u hu v hv hov ↦ ?_⟩
  suffices hright : ∀ {x y : FreeMonoid X},
      x ∈ invPreimageIndecomposable f → y ∈ invPreimageIndecomposable f → ¬ OverlapsRight x y from
    hov.elim (hright hu hv) (hright hv hu)
  intro x y hx hy ⟨a, b, c, hb_ne, hac, hx_eq, hy_eq⟩
  have hfx_u : IsUnit (f (a * b)) := hx_eq ▸ hx.1
  have hfy_u : IsUnit (f (b * c)) := hy_eq ▸ hy.1
  have hfb_li : IsLeftInvertible (f b) :=
    (IsUnit.isLeftInvertible hfx_u).of_isRightDivisor ⟨f a, map_mul f a b⟩
  have hfb_ri : IsRightInvertible (f b) :=
    (IsUnit.isRightInvertible hfy_u).of_isLeftDivisor ⟨f c, map_mul f b c⟩
  have hfb_u : IsUnit (f b) := isUnit_of_isRightInvertible_of_isLeftInvertible hfb_ri hfb_li
  have hfa_u : IsUnit (f a) := by
    have ha_eq : f a = f (a * b) * ↑(hfb_u.unit⁻¹) := by
      rw [map_mul, mul_assoc, hfb_u.mul_val_inv, mul_one]
    exact ha_eq ▸ hfx_u.mul (Units.isUnit _)
  have hfc_u : IsUnit (f c) := by
    have hc_eq : f c = ↑(hfb_u.unit⁻¹) * f (b * c) := by
      rw [map_mul, ← mul_assoc, hfb_u.val_inv_mul, one_mul]
    exact hc_eq ▸ (Units.isUnit _).mul hfy_u
  rcases hac with ha_ne | hc_ne
  · exact hx.2.2 ⟨a, b, hfa_u, ha_ne, hfb_u, hb_ne, hx_eq⟩
  · exact hy.2.2 ⟨b, c, hfb_u, hb_ne, hfc_u, hc_ne, hy_eq⟩

/-- For any monoid homomorphism $f : \langle X\rangle \to^* M$, the submonoid
`invPreimageSubmonoid f` is canonically isomorphic to the free monoid on
`invPreimageIndecomposable f`. -/
noncomputable def freeMonoidEquivInvPreimageSubmonoid (f : FreeMonoid X →* M) :
    FreeMonoid (invPreimageIndecomposable f) ≃* invPreimageSubmonoid f :=
  (MulEquiv.ofBijective
    (MonoidHom.mrangeRestrict (freeMonoidLiftVal (invPreimageIndecomposable f)))
    ⟨fun _ _ hab ↦ freeMonoidLiftVal_injective (isOverlapFreeSet_invPreimageIndecomposable f)
      (congrArg Subtype.val hab),
     MonoidHom.mrangeRestrict_surjective _⟩).trans
    (MulEquiv.submonoidCongr (by
      rw [freeMonoidLiftVal_def, FreeMonoid.mrange_lift, Subtype.range_coe,
        submonoid_closure_invPreimageIndecomposable]))

@[simp, grind =] theorem coe_freeMonoidEquivInvPreimageSubmonoid_of (f : FreeMonoid X →* M)
    (t : invPreimageIndecomposable f) :
    ((freeMonoidEquivInvPreimageSubmonoid f (FreeMonoid.of t)) : FreeMonoid X) = t.1 :=
  freeMonoidLiftVal_of (invPreimageIndecomposable f) t

/-- Uniqueness of the overlap-free generating set of `invPreimageSubmonoid f`. -/
theorem invPreimageIndecomposable_unique_of_isOverlapFreeSet (f : FreeMonoid X →* M)
    {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (hgen : Submonoid.closure T = invPreimageSubmonoid f) :
    T = invPreimageIndecomposable f := by
  ext w
  constructor
  · intro hwT
    refine ⟨hgen ▸ Submonoid.subset_closure hwT, hT.ne_one hwT, ?_⟩
    rintro ⟨a, b, ha_mem, ha_ne, hb_mem, hb_ne, rfl⟩
    rw [← hgen, ← Subtype.range_coe (s := T), ← FreeMonoid.mrange_lift, ← freeMonoidLiftVal_def]
      at ha_mem hb_mem
    rcases ha_mem with ⟨ua, rfl⟩
    rcases hb_mem with ⟨ub, rfl⟩
    have hua_ne : ua ≠ 1 := fun h0 ↦ ha_ne (by simp [h0])
    have hub_ne : ub ≠ 1 := fun h0 ↦ hb_ne (by simp [h0])
    have hu_eq : ua * ub = FreeMonoid.of ⟨freeMonoidLiftVal T ua * freeMonoidLiftVal T ub, hwT⟩ :=
      freeMonoidLiftVal_injective hT (by rw [map_mul, freeMonoidLiftVal_of])
    have hlen := congrArg (fun z : FreeMonoid T ↦ z.toList.length) hu_eq
    have := len_pos_of_ne_one' hua_ne
    have := len_pos_of_ne_one' hub_ne
    simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
      List.length_singleton] at hlen; omega
  · rintro ⟨hw_mem, hw_ne, hindecomp⟩
    rw [← hgen, ← Subtype.range_coe (s := T), ← FreeMonoid.mrange_lift, ← freeMonoidLiftVal_def]
      at hw_mem
    rcases hw_mem with ⟨u, rfl⟩
    cases hu_list : u.toList with
    | nil => exact False.elim (hw_ne (by simp [FreeMonoid.ext hu_list]))
    | cons t tl =>
      cases tl with
      | nil =>
        have hu_eq : u = FreeMonoid.of t := FreeMonoid.ext hu_list
        rw [hu_eq, freeMonoidLiftVal_of]; exact t.2
      | cons t₂ tl' =>
        exfalso
        let b_u : FreeMonoid T := FreeMonoid.ofList (t₂ :: tl')
        have hu_split : u = FreeMonoid.of t * b_u := FreeMonoid.ext (by simp [hu_list, b_u])
        have hb_ne : freeMonoidLiftVal T b_u ≠ 1 := fun h0 ↦ by
          have hb_one : b_u = 1 := freeMonoidLiftVal_injective hT (h0.trans (map_one _).symm)
          have := congrArg FreeMonoid.toList hb_one
          simp [b_u] at this
        have ha_mem : t.1 ∈ invPreimageSubmonoid f := hgen ▸ Submonoid.subset_closure t.2
        have hrange : MonoidHom.mrange (freeMonoidLiftVal T) = Submonoid.closure T := by
          rw [freeMonoidLiftVal_def, FreeMonoid.mrange_lift, Subtype.range_coe]
        have hb_mem : freeMonoidLiftVal T b_u ∈ invPreimageSubmonoid f := by
          rw [← hgen, ← hrange]; exact ⟨b_u, rfl⟩
        exact hindecomp ⟨t.1, freeMonoidLiftVal T b_u, ha_mem, hT.ne_one t.2, hb_mem, hb_ne,
          by rw [hu_split, map_mul, freeMonoidLiftVal_of]⟩

/-- Conversely, for any overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$, the
unit preimage submonoid of `FreeAdjoinInv.of T : FreeMonoid X →* FreeAdjoinInv X T` equals
`Submonoid.closure T`. -/
theorem invPreimageSubmonoid_freeAdjoinInv_of {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    invPreimageSubmonoid (FreeAdjoinInv.of T) = Submonoid.closure T := by
  ext w
  rw [mem_invPreimageSubmonoid_iff, isUnit_freeAdjoinInv_of_iff hT]

/-- Conversely, for any overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$, the
indecomposable unit preimage set `invPreimageIndecomposable (FreeAdjoinInv.of T)` recovers $T$. -/
theorem invPreimageIndecomposable_freeAdjoinInv_of {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    invPreimageIndecomposable (FreeAdjoinInv.of T) = T := by
  have h := eq_indecomposableInvertibleWords_of_isOverlapFreeSet hT
  ext w
  rw [mem_invPreimageIndecomposable_iff, mem_invPreimageSubmonoid_iff]
  simp only [mem_invPreimageSubmonoid_iff]
  conv_rhs => rw [h]
  rw [mem_indecomposableInvertibleWords_iff]
  constructor
  · rintro ⟨hw_u, hw_ne, hno⟩
    exact ⟨hw_ne, hw_u, fun ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, hab⟩ ↦
      hno ⟨a, b, ha_u, ha_ne, hb_u, hb_ne, hab⟩⟩
  · rintro ⟨hw_ne, hw_u, hno⟩
    exact ⟨hw_u, hw_ne, fun ⟨a, b, ha_u, ha_ne, hb_u, hb_ne, hab⟩ ↦
      hno ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, hab⟩⟩

end UnitPreimage

/-! ### 2. Affine Line Counterexample -/

section AffineCounterexample

open scoped commutatorElement

/-- The affine bijection $t \mapsto t / 2$ of $\mathbb{R}$ onto itself. -/
@[expose] noncomputable def affineHalfShift : ℝ ≃ᵃ[ℝ] ℝ :=
  AffineEquiv.homothetyUnitsMulHom (0 : ℝ) (Units.mk0 (1 / 2 : ℝ) (by norm_num))

/-- The affine bijection $t \mapsto (t + 1) / 2$ of $\mathbb{R}$ onto itself. -/
@[expose] noncomputable def affineMidShift : ℝ ≃ᵃ[ℝ] ℝ :=
  (AffineEquiv.vaddConst ℝ (1 : ℝ)).trans affineHalfShift

@[simp, grind =] lemma affineHalfShift_apply (t : ℝ) : affineHalfShift t = t / 2 := by
  simp only [affineHalfShift, AffineEquiv.coe_homothetyUnitsMulHom_apply, Units.val_mk0,
    AffineMap.homothety_apply, vsub_eq_sub, sub_zero, smul_eq_mul, vadd_eq_add, add_zero]
  ring

@[simp, grind =] lemma affineMidShift_apply (t : ℝ) : affineMidShift t = (t + 1) / 2 := by
  simp only [affineMidShift, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add,
    affineHalfShift_apply]

/-- Monoid homomorphism $\langle x, y\rangle \to^* (\mathbb{R} \simeq^a_{\mathbb{R}} \mathbb{R})$
sending $x \mapsto (t \mapsto t / 2)$ and $y \mapsto (t \mapsto (t + 1) / 2)$. -/
@[expose] noncomputable def affineFreeMonoidHom : FreeMonoid (Fin 2) →* (ℝ ≃ᵃ[ℝ] ℝ) :=
  FreeMonoid.lift ![affineHalfShift, affineMidShift]

@[simp, grind =] lemma affineFreeMonoidHom_of_zero :
    affineFreeMonoidHom (FreeMonoid.of 0) = affineHalfShift := rfl

@[simp, grind =] lemma affineFreeMonoidHom_of_one :
    affineFreeMonoidHom (FreeMonoid.of 1) = affineMidShift := rfl

/-- Group homomorphism $F(x, y) \to^* (\mathbb{R} \simeq^a_{\mathbb{R}} \mathbb{R})$ induced by
sending $x \mapsto (t \mapsto t / 2)$ and $y \mapsto (t \mapsto (t + 1) / 2)$. -/
@[expose] noncomputable def affineFreeGroupHom : FreeGroup (Fin 2) →* (ℝ ≃ᵃ[ℝ] ℝ) :=
  FreeGroup.lift ![affineHalfShift, affineMidShift]

@[simp, grind =] lemma affineFreeGroupHom_of_zero :
    affineFreeGroupHom (FreeGroup.of 0) = affineHalfShift := by
  simp [affineFreeGroupHom]

@[simp, grind =] lemma affineFreeGroupHom_of_one :
    affineFreeGroupHom (FreeGroup.of 1) = affineMidShift := by
  simp [affineFreeGroupHom]

private lemma affineFreeMonoidHom_mem_Ioo (w : FreeMonoid (Fin 2)) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 < affineFreeMonoidHom w t ∧ affineFreeMonoidHom w t < 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => simpa using ⟨ht0, ht1⟩
  | of_mul i w' ih =>
    fin_cases i
    · change 0 < affineFreeMonoidHom (FreeMonoid.of 0 * w') t ∧
        affineFreeMonoidHom (FreeMonoid.of 0 * w') t < 1
      rw [map_mul, affineFreeMonoidHom_of_zero, AffineEquiv.coe_mul, Function.comp_apply,
        affineHalfShift_apply]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
    · change 0 < affineFreeMonoidHom (FreeMonoid.of 1 * w') t ∧
        affineFreeMonoidHom (FreeMonoid.of 1 * w') t < 1
      rw [map_mul, affineFreeMonoidHom_of_one, AffineEquiv.coe_mul, Function.comp_apply,
        affineMidShift_apply]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma affineFreeMonoidHom_half_eq_half :
    affineFreeMonoidHom 1 (1 / 2 : ℝ) = 1 / 2 := by
  simp

private lemma affineFreeMonoidHom_zero_mul_half_lt (w : FreeMonoid (Fin 2)) :
    affineFreeMonoidHom (FreeMonoid.of 0 * w) (1 / 2 : ℝ) < 1 / 2 := by
  rw [map_mul, affineFreeMonoidHom_of_zero, AffineEquiv.coe_mul, Function.comp_apply,
    affineHalfShift_apply]
  have h := (affineFreeMonoidHom_mem_Ioo w (t := 1 / 2) (by norm_num) (by norm_num)).2
  linarith

private lemma affineFreeMonoidHom_one_mul_half_gt (w : FreeMonoid (Fin 2)) :
    1 / 2 < affineFreeMonoidHom (FreeMonoid.of 1 * w) (1 / 2 : ℝ) := by
  rw [map_mul, affineFreeMonoidHom_of_one, AffineEquiv.coe_mul, Function.comp_apply,
    affineMidShift_apply]
  have h := (affineFreeMonoidHom_mem_Ioo w (t := 1 / 2) (by norm_num) (by norm_num)).1
  linarith

/-- The monoid homomorphism `affineFreeMonoidHom : FreeMonoid (Fin 2) →* (ℝ ≃ᵃ[ℝ] ℝ)` is
injective. -/
theorem affineFreeMonoidHom_injective : Function.Injective affineFreeMonoidHom := by
  intro u
  induction u using FreeMonoid.inductionOn' with
  | one =>
    intro v hv
    induction v using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul j v' _ =>
      exfalso
      have hval := congrArg (fun g : ℝ ≃ᵃ[ℝ] ℝ ↦ g (1 / 2 : ℝ)) hv
      fin_cases j
      · change affineFreeMonoidHom 1 (1 / 2 : ℝ) =
          affineFreeMonoidHom (FreeMonoid.of 0 * v') (1 / 2 : ℝ) at hval
        have := affineFreeMonoidHom_zero_mul_half_lt v'
        linarith [affineFreeMonoidHom_half_eq_half]
      · change affineFreeMonoidHom 1 (1 / 2 : ℝ) =
          affineFreeMonoidHom (FreeMonoid.of 1 * v') (1 / 2 : ℝ) at hval
        have := affineFreeMonoidHom_one_mul_half_gt v'
        linarith [affineFreeMonoidHom_half_eq_half]
  | of_mul i u' ih =>
    intro v hv
    induction v using FreeMonoid.inductionOn' with
    | one =>
      exfalso
      have hval := congrArg (fun g : ℝ ≃ᵃ[ℝ] ℝ ↦ g (1 / 2 : ℝ)) hv
      fin_cases i
      · change affineFreeMonoidHom (FreeMonoid.of 0 * u') (1 / 2 : ℝ) =
          affineFreeMonoidHom 1 (1 / 2 : ℝ) at hval
        have := affineFreeMonoidHom_zero_mul_half_lt u'
        linarith [affineFreeMonoidHom_half_eq_half]
      · change affineFreeMonoidHom (FreeMonoid.of 1 * u') (1 / 2 : ℝ) =
          affineFreeMonoidHom 1 (1 / 2 : ℝ) at hval
        have := affineFreeMonoidHom_one_mul_half_gt u'
        linarith [affineFreeMonoidHom_half_eq_half]
    | of_mul j v' _ =>
      have hval := congrArg (fun g : ℝ ≃ᵃ[ℝ] ℝ ↦ g (1 / 2 : ℝ)) hv
      fin_cases i <;> fin_cases j
      · simp only [map_mul] at hv
        rw [ih (mul_left_cancel hv)]
      · exfalso
        change affineFreeMonoidHom (FreeMonoid.of 0 * u') (1 / 2 : ℝ) =
          affineFreeMonoidHom (FreeMonoid.of 1 * v') (1 / 2 : ℝ) at hval
        have hlt := affineFreeMonoidHom_zero_mul_half_lt u'
        have hgt := affineFreeMonoidHom_one_mul_half_gt v'
        linarith
      · exfalso
        change affineFreeMonoidHom (FreeMonoid.of 1 * u') (1 / 2 : ℝ) =
          affineFreeMonoidHom (FreeMonoid.of 0 * v') (1 / 2 : ℝ) at hval
        have hgt := affineFreeMonoidHom_one_mul_half_gt u'
        have hlt := affineFreeMonoidHom_zero_mul_half_lt v'
        linarith
      · simp only [map_mul] at hv
        rw [ih (mul_left_cancel hv)]

private lemma linearEquiv_real_comm (A B : ℝ ≃ₗ[ℝ] ℝ) : A * B = B * A := by
  ext v
  change A (B v) = B (A v)
  have hA : ∀ x : ℝ, A x = x * A 1 := fun x ↦ by
    calc
      A x = A (x • (1 : ℝ)) := by simp
      _ = x * A 1 := by rw [A.map_smul, smul_eq_mul]
  have hB : ∀ x : ℝ, B x = x * B 1 := fun x ↦ by
    calc
      B x = B (x • (1 : ℝ)) := by simp
      _ = x * B 1 := by rw [B.map_smul, smul_eq_mul]
  rw [hB v, hA (v * B 1), hA v, hB (v * A 1)]
  ring

private lemma affineEquiv_commutator_linear_one (g h : ℝ ≃ᵃ[ℝ] ℝ) :
    ⁅g, h⁆.linear 1 = 1 := by
  have hcomm : ⁅AffineEquiv.linearHom g, AffineEquiv.linearHom h⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (linearEquiv_real_comm (AffineEquiv.linearHom g) (AffineEquiv.linearHom h))
  have hhom : AffineEquiv.linearHom ⁅g, h⁆ = 1 := by
    rw [map_commutatorElement, hcomm]
  exact congrArg (fun A : ℝ ≃ₗ[ℝ] ℝ ↦ A 1) hhom

private lemma affineEquiv_apply_of_linear_one {c : ℝ ≃ᵃ[ℝ] ℝ} (hc : c.linear 1 = 1) (t : ℝ) :
    c t = t + c 0 := by
  have hlin : c.linear t = t := by
    calc
      c.linear t = c.linear (t • (1 : ℝ)) := by simp
      _ = t * c.linear 1 := by rw [c.linear.map_smul, smul_eq_mul]
      _ = t := by rw [hc, mul_one]
  calc
    c t = c (t +ᵥ (0 : ℝ)) := by simp
    _ = c.linear t +ᵥ c 0 := c.map_vadd 0 t
    _ = t + c 0 := by rw [hlin, vadd_eq_add]

private lemma affineEquiv_commutator_eq_one_of_linear_one {c₁ c₂ : ℝ ≃ᵃ[ℝ] ℝ}
    (hc₁ : c₁.linear 1 = 1) (hc₂ : c₂.linear 1 = 1) : ⁅c₁, c₂⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  ext t
  change c₁ (c₂ t) = c₂ (c₁ t)
  rw [affineEquiv_apply_of_linear_one hc₂ t, affineEquiv_apply_of_linear_one hc₁ (t + c₂ 0),
    affineEquiv_apply_of_linear_one hc₁ t, affineEquiv_apply_of_linear_one hc₂ (t + c₁ 0)]
  ring

private lemma freeGroup_nested_commutator_ne_one :
    ⁅⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆,
      ⁅FreeGroup.of (0 : Fin 2) ^ 2, FreeGroup.of (1 : Fin 2)⁆⁆ ≠ 1 := by
  let ψ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) :=
    FreeGroup.lift ![Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 2 3 * Equiv.swap 3 4]
  intro h
  have hmap := congrArg ψ h
  simp only [ψ, map_commutatorElement, map_pow, FreeGroup.lift_apply_of, map_one] at hmap
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 5) ↦ σ 0) hmap
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, commutatorElement_def, sq, mul_inv_rev,
    Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
    Equiv.swap_apply_def] at h0
  revert h0
  decide

/-- Because the commutator subgroup of $\mathbb{R} \simeq^a_{\mathbb{R}} \mathbb{R}$ is abelian,
the induced group homomorphism `affineFreeGroupHom : FreeGroup (Fin 2) →* (ℝ ≃ᵃ[ℝ] ℝ)` is not
injective. -/
theorem not_injective_affineFreeGroupHom : ¬ Function.Injective affineFreeGroupHom := by
  intro hinj
  let g : FreeGroup (Fin 2) :=
    ⁅⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆,
      ⁅FreeGroup.of (0 : Fin 2) ^ 2, FreeGroup.of (1 : Fin 2)⁆⁆
  have hg_map : affineFreeGroupHom g = 1 := by
    dsimp only [g]
    rw [map_commutatorElement, map_commutatorElement, map_commutatorElement]
    exact affineEquiv_commutator_eq_one_of_linear_one
      (affineEquiv_commutator_linear_one _ _)
      (affineEquiv_commutator_linear_one _ _)
  exact freeGroup_nested_commutator_ne_one (hinj (hg_map.trans (map_one _).symm))

end AffineCounterexample

/-! ### 3. Direct-Limit Finite Support and Arbitrary Subsets $S \subseteq \langle X\rangle$ -/

section ArbitrarySubsets

variable {X : Type u}

private lemma coe_union_subset {α : Type*} [DecidableEq α] {F₁ F₂ : Finset α} {S : Set α}
    (h₁ : (F₁ : Set α) ⊆ S) (h₂ : (F₂ : Set α) ⊆ S) :
    ((F₁ ∪ F₂ : Finset α) : Set α) ⊆ S := by
  rw [Finset.coe_union]
  exact Set.union_subset h₁ h₂

private noncomputable def wordInrFinset {S : Set (FreeMonoid X)} :
    FreeMonoid (X ⊕ S) → Finset (FreeMonoid X) := by
  classical
  exact fun u ↦ (u.toList.filterMap fun
    | Sum.inl _ => none
    | Sum.inr s => some s.1).toFinset

private lemma wordInrFinset_subset {S : Set (FreeMonoid X)} (u : FreeMonoid (X ⊕ S)) :
    (wordInrFinset u : Set (FreeMonoid X)) ⊆ S := by
  classical
  intro w hw
  simp only [wordInrFinset, Finset.mem_coe, List.mem_toFinset, List.mem_filterMap] at hw
  rcases hw with ⟨g, _, hg⟩
  cases g with
  | inl _ => cases hg
  | inr s => cases hg; exact s.2

private lemma wordInrFinset_one {S : Set (FreeMonoid X)} :
    wordInrFinset (1 : FreeMonoid (X ⊕ S)) = ∅ := by
  classical
  simp [wordInrFinset]

private lemma wordInrFinset_mul_subset {S : Set (FreeMonoid X)}
    {u v : FreeMonoid (X ⊕ S)} {F : Finset (FreeMonoid X)} :
    wordInrFinset (u * v) ⊆ F ↔ wordInrFinset u ⊆ F ∧ wordInrFinset v ⊆ F := by
  simp only [wordInrFinset, Finset.subset_iff, List.mem_toFinset, List.mem_filterMap,
    FreeMonoid.toList_mul, List.mem_append]
  constructor
  · intro h
    exact ⟨fun w ⟨g, hg, hgw⟩ ↦ h ⟨g, Or.inl hg, hgw⟩,
      fun w ⟨g, hg, hgw⟩ ↦ h ⟨g, Or.inr hg, hgw⟩⟩
  · rintro ⟨hu, hv⟩ w ⟨g, hg | hg, hgw⟩
    · exact hu ⟨g, hg, hgw⟩
    · exact hv ⟨g, hg, hgw⟩

private noncomputable def liftToFinset {S : Set (FreeMonoid X)}
    {F : Finset (FreeMonoid X)} (_hF : (F : Set (FreeMonoid X)) ⊆ S) :
    FreeMonoid (X ⊕ S) →* FreeAdjoinInv X (F : Set (FreeMonoid X)) := by
  classical
  exact FreeMonoid.lift fun
    | Sum.inl x => FreeAdjoinInv.of (F : Set (FreeMonoid X)) (FreeMonoid.of x)
    | Sum.inr s =>
        if hs : s.1 ∈ F then FreeAdjoinInv.inv (F : Set (FreeMonoid X)) ⟨s.1, hs⟩ else 1

private lemma liftToFinset_embedWord {S : Set (FreeMonoid X)}
    {F : Finset (FreeMonoid X)} (hF : (F : Set (FreeMonoid X)) ⊆ S) (w : FreeMonoid X) :
    liftToFinset hF (embedWord X S w) = FreeAdjoinInv.of (F : Set (FreeMonoid X)) w := by
  classical
  have hhom : (liftToFinset hF).comp (embedWord X S) =
      FreeAdjoinInv.of (F : Set (FreeMonoid X)) :=
    FreeMonoid.hom_eq fun x ↦ by simp [liftToFinset]
  exact DFunLike.congr_fun hhom w

private lemma liftToFinset_invGen_of_mem {S : Set (FreeMonoid X)}
    {F : Finset (FreeMonoid X)} (hF : (F : Set (FreeMonoid X)) ⊆ S) {s : S} (hs : s.1 ∈ F) :
    liftToFinset hF (invGen S s) = FreeAdjoinInv.inv (F : Set (FreeMonoid X)) ⟨s.1, hs⟩ := by
  classical
  simp [liftToFinset, invGen_def, hs]

private lemma mapSubset_liftToFinset_of_subset {S : Set (FreeMonoid X)}
    {F₁ F₂ : Finset (FreeMonoid X)} (hF₁ : (F₁ : Set (FreeMonoid X)) ⊆ S)
    (hF₂ : (F₂ : Set (FreeMonoid X)) ⊆ S) (hsub : F₁ ⊆ F₂)
    {u : FreeMonoid (X ⊕ S)} (hsupp : wordInrFinset u ⊆ F₁) :
    FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr hsub) (liftToFinset hF₁ u) =
      liftToFinset hF₂ u := by
  classical
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul g u' ih =>
    rcases wordInrFinset_mul_subset.mp hsupp with ⟨hsupp_g, hsupp_u'⟩
    rw [map_mul, map_mul, map_mul, ih hsupp_u']
    congr 1
    cases g with
    | inl x =>
      simp [liftToFinset]
    | inr s =>
      have hs₁ : s.1 ∈ F₁ := hsupp_g (by simp [wordInrFinset])
      have hs₂ : s.1 ∈ F₂ := hsub hs₁
      simp [liftToFinset, hs₁, hs₂]

private lemma exists_finset_of_conGen_freeAdjoinInvRel {S : Set (FreeMonoid X)}
    {u v : FreeMonoid (X ⊕ S)} (h : conGen (freeAdjoinInvRel X S) u v) :
    ∃ F : Finset (FreeMonoid X), ∃ hF : (F : Set (FreeMonoid X)) ⊆ S,
      wordInrFinset u ⊆ F ∧ wordInrFinset v ⊆ F ∧
      liftToFinset hF u = liftToFinset hF v := by
  classical
  induction h with
  | of u v huv =>
    rcases freeAdjoinInvRel_iff.mp huv with ⟨s, hrel, rfl⟩
    let F := insert s.1 (wordInrFinset u)
    have hF : (F : Set (FreeMonoid X)) ⊆ S := by
      intro w hw
      rw [Finset.coe_insert, Set.mem_insert_iff] at hw
      rcases hw with rfl | hw
      · exact s.2
      · exact wordInrFinset_subset u hw
    have hs_mem : s.1 ∈ F := Finset.mem_insert_self _ _
    refine ⟨F, hF, Finset.subset_insert _ _, by simp [wordInrFinset_one], ?_⟩
    rcases hrel with rfl | rfl
    · rw [map_mul, liftToFinset_embedWord hF, liftToFinset_invGen_of_mem hF hs_mem,
        FreeAdjoinInv.of_mul_inv (F : Set (FreeMonoid X)) ⟨s.1, hs_mem⟩, map_one]
    · rw [map_mul, liftToFinset_embedWord hF, liftToFinset_invGen_of_mem hF hs_mem,
        FreeAdjoinInv.inv_mul_of (F : Set (FreeMonoid X)) ⟨s.1, hs_mem⟩, map_one]
  | refl u =>
    exact ⟨wordInrFinset u, wordInrFinset_subset u, Finset.Subset.rfl, Finset.Subset.rfl, rfl⟩
  | symm _ ih =>
    rcases ih with ⟨F, hF, hu, hv, heq⟩
    exact ⟨F, hF, hv, hu, heq.symm⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hF₁, hu₁, hv₁, heq₁⟩
    rcases ih₂ with ⟨F₂, hF₂, hv₂, hw₂, heq₂⟩
    refine ⟨F₁ ∪ F₂, coe_union_subset hF₁ hF₂,
      hu₁.trans Finset.subset_union_left, hw₂.trans Finset.subset_union_right, ?_⟩
    calc
      liftToFinset (coe_union_subset hF₁ hF₂) _
          = FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr Finset.subset_union_left)
              (liftToFinset hF₁ _) :=
            (mapSubset_liftToFinset_of_subset hF₁ _ Finset.subset_union_left hu₁).symm
      _ = FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr Finset.subset_union_left)
              (liftToFinset hF₁ _) := by rw [heq₁]
      _ = liftToFinset (coe_union_subset hF₁ hF₂) _ :=
            mapSubset_liftToFinset_of_subset hF₁ _ Finset.subset_union_left hv₁
      _ = FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr Finset.subset_union_right)
              (liftToFinset hF₂ _) :=
            (mapSubset_liftToFinset_of_subset hF₂ _ Finset.subset_union_right hv₂).symm
      _ = FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr Finset.subset_union_right)
              (liftToFinset hF₂ _) := by rw [heq₂]
      _ = liftToFinset (coe_union_subset hF₁ hF₂) _ :=
            mapSubset_liftToFinset_of_subset hF₂ _ Finset.subset_union_right hw₂
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hF₁, hu₁, hv₁, heq₁⟩
    rcases ih₂ with ⟨F₂, hF₂, hu₂, hv₂, heq₂⟩
    refine ⟨F₁ ∪ F₂, coe_union_subset hF₁ hF₂,
      wordInrFinset_mul_subset.mpr
        ⟨hu₁.trans Finset.subset_union_left, hu₂.trans Finset.subset_union_right⟩,
      wordInrFinset_mul_subset.mpr
        ⟨hv₁.trans Finset.subset_union_left, hv₂.trans Finset.subset_union_right⟩, ?_⟩
    rw [map_mul, map_mul,
      ← mapSubset_liftToFinset_of_subset hF₁ _ Finset.subset_union_left hu₁,
      ← mapSubset_liftToFinset_of_subset hF₁ _ Finset.subset_union_left hv₁, heq₁,
      ← mapSubset_liftToFinset_of_subset hF₂ _ Finset.subset_union_right hu₂,
      ← mapSubset_liftToFinset_of_subset hF₂ _ Finset.subset_union_right hv₂, heq₂]

/-- Direct-limit finite-support property for `FreeAdjoinInv`: if a word $w \in \langle X\rangle$
becomes a unit in $\langle X : \mathbf{i}(S)\rangle$, then there exists a finite subset
$F \subseteq S$ such that $w$ already becomes a unit in $\langle X : \mathbf{i}(F)\rangle$. -/
theorem exists_finset_subset_isUnit_freeAdjoinInv_of {S : Set (FreeMonoid X)}
    {w : FreeMonoid X} (hw : IsUnit (FreeAdjoinInv.of S w)) :
    ∃ F : Finset (FreeMonoid X), (F : Set (FreeMonoid X)) ⊆ S ∧
      IsUnit (FreeAdjoinInv.of (F : Set (FreeMonoid X)) w) := by
  classical
  rcases isUnit_iff_exists.mp hw with ⟨r, hwr, hrw⟩
  rcases FreeAdjoinInv.mk_surjective S r with ⟨z, rfl⟩
  have hcon_r : conGen (freeAdjoinInvRel X S) (embedWord X S w * z) 1 :=
    (FreeAdjoinInv.mk_eq_mk_iff).mp (by simpa [map_mul] using hwr)
  have hcon_l : conGen (freeAdjoinInvRel X S) (z * embedWord X S w) 1 :=
    (FreeAdjoinInv.mk_eq_mk_iff).mp (by simpa [map_mul] using hrw)
  rcases exists_finset_of_conGen_freeAdjoinInvRel hcon_r with ⟨F₁, hF₁, _, _, heq₁⟩
  rcases exists_finset_of_conGen_freeAdjoinInvRel hcon_l with ⟨F₂, hF₂, _, _, heq₂⟩
  let F := F₁ ∪ F₂
  have hF : (F : Set (FreeMonoid X)) ⊆ S := coe_union_subset hF₁ hF₂
  have hsub₁ : (F₁ : Set (FreeMonoid X)) ⊆ (F : Set (FreeMonoid X)) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  have hsub₂ : (F₂ : Set (FreeMonoid X)) ⊆ (F : Set (FreeMonoid X)) :=
    Finset.coe_subset.mpr Finset.subset_union_right
  have h1 : FreeAdjoinInv.of (F : Set (FreeMonoid X)) w *
      FreeAdjoinInv.mapSubset hsub₁ (liftToFinset hF₁ z) = 1 := by
    have hmap := congrArg (FreeAdjoinInv.mapSubset hsub₁) heq₁
    simp only [map_mul, liftToFinset_embedWord, FreeAdjoinInv.mapSubset_of, map_one] at hmap
    exact hmap
  have h2 : FreeAdjoinInv.mapSubset hsub₂ (liftToFinset hF₂ z) *
      FreeAdjoinInv.of (F : Set (FreeMonoid X)) w = 1 := by
    have hmap := congrArg (FreeAdjoinInv.mapSubset hsub₂) heq₂
    simp only [map_mul, liftToFinset_embedWord, FreeAdjoinInv.mapSubset_of, map_one] at hmap
    exact hmap
  exact ⟨F, hF, isUnit_of_isRightInvertible_of_isLeftInvertible ⟨_, h1⟩ ⟨_, h2⟩⟩

private lemma isUnit_of_indecomposableInvertibleWords_of_len (S : Set (FreeMonoid X)) :
    ∀ n : ℕ, ∀ w : FreeMonoid X, w.toList.length = n →
      IsUnit (FreeAdjoinInv.of S w) →
      IsUnit (FreeAdjoinInv.of (indecomposableInvertibleWords X S) w)
  | 0, w, hlen, _ => eq_one_of_len_eq_zero' hlen ▸ (by rw [map_one]; exact isUnit_one)
  | n + 1, w, hlen, hw => by
    have hw_ne : w ≠ 1 := fun h0 ↦ by simp [h0] at hlen
    by_cases hdecomp : ∃ a b : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧
        IsUnit (FreeAdjoinInv.of S a) ∧ IsUnit (FreeAdjoinInv.of S b) ∧ w = a * b
    · rcases hdecomp with ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, rfl⟩
      have ha_pos := len_pos_of_ne_one' ha_ne
      have hb_pos := len_pos_of_ne_one' hb_ne
      have hlt_a : a.toList.length < n + 1 := by
        rw [FreeMonoid.toList_mul, List.length_append] at hlen; omega
      have hlt_b : b.toList.length < n + 1 := by
        rw [FreeMonoid.toList_mul, List.length_append] at hlen; omega
      rw [map_mul]
      exact (isUnit_of_indecomposableInvertibleWords_of_len S _ a rfl ha_u).mul
        (isUnit_of_indecomposableInvertibleWords_of_len S _ b rfl hb_u)
    · exact FreeAdjoinInv.isUnit_of_mem _ (mem_indecomposableInvertibleWords_iff.mpr
        ⟨hw_ne, hw, hdecomp⟩)
termination_by n => n
decreasing_by
  · exact hlt_a
  · exact hlt_b

/-- For an arbitrary subset $S \subseteq \langle X\rangle$, the set of indecomposable invertible
words `indecomposableInvertibleWords X S` is inverse-equivalent to $S$. -/
theorem isInverseEquiv_indecomposableInvertibleWords (S : Set (FreeMonoid X)) :
    IsInverseEquiv (indecomposableInvertibleWords X S) S :=
  isInverseEquiv_freeMonoid_iff.mpr
    ⟨fun s hs ↦ isUnit_of_indecomposableInvertibleWords_of_len S _ s rfl
        (FreeAdjoinInv.isUnit_of_mem S hs),
     fun _ hw ↦ (mem_indecomposableInvertibleWords_iff.mp hw).2.1⟩

private lemma indecomposableInvertibleWords_eq_invPreimageIndecomposable
    (S : Set (FreeMonoid X)) :
    indecomposableInvertibleWords X S = invPreimageIndecomposable (FreeAdjoinInv.of S) := by
  ext w
  rw [mem_indecomposableInvertibleWords_iff, mem_invPreimageIndecomposable_iff,
    mem_invPreimageSubmonoid_iff]
  simp only [mem_invPreimageSubmonoid_iff]
  constructor
  · rintro ⟨hw_ne, hw_u, hno⟩
    exact ⟨hw_u, hw_ne, fun ⟨a, b, ha_u, ha_ne, hb_u, hb_ne, hab⟩ ↦
      hno ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, hab⟩⟩
  · rintro ⟨hw_u, hw_ne, hno⟩
    exact ⟨hw_ne, hw_u, fun ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, hab⟩ ↦
      hno ⟨a, b, ha_u, ha_ne, hb_u, hb_ne, hab⟩⟩

/-- For an arbitrary subset $S \subseteq \langle X\rangle$, the set of indecomposable invertible
words `indecomposableInvertibleWords X S` is overlap-free. -/
theorem isOverlapFreeSet_indecomposableInvertibleWords (S : Set (FreeMonoid X)) :
    IsOverlapFreeSet (indecomposableInvertibleWords X S) :=
  indecomposableInvertibleWords_eq_invPreimageIndecomposable S ▸
    isOverlapFreeSet_invPreimageIndecomposable (FreeAdjoinInv.of S)

/-- For every subset $S \subseteq \langle X\rangle$ (not necessarily finite), there exists a
unique overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$ inverse-equivalent
to $S$. -/
theorem existsUnique_overlapFree_isInverseEquiv (S : Set (FreeMonoid X)) :
    ∃! T : Set (FreeMonoid X), IsOverlapFreeSet T ∧ IsInverseEquiv T S :=
  ⟨indecomposableInvertibleWords X S,
    ⟨isOverlapFreeSet_indecomposableInvertibleWords S,
     isInverseEquiv_indecomposableInvertibleWords S⟩,
    fun _ ⟨hT_of, hTS⟩ ↦ overlapFree_unique_of_isInverseEquiv hT_of
      (isOverlapFreeSet_indecomposableInvertibleWords S) hTS
      (isInverseEquiv_indecomposableInvertibleWords S)⟩

/-- Equivalence `(i) ↔ (ii)` of Proposition 5.4: a nonidentity word $w \in \langle X\rangle$
belongs to the unique overlap-free subset inverse-equivalent to $S$ if and only if $w$ becomes
invertible in $\langle X : \mathbf{i}(S)\rangle$ and admits no proper nonidentity left divisor
that is left-invertible in $\langle X : \mathbf{i}(S)\rangle$. -/
theorem mem_indecomposableInvertibleWords_iff_not_leftInvertible_prefix
    {S : Set (FreeMonoid X)} {w : FreeMonoid X} (hw : w ≠ 1) :
    w ∈ indecomposableInvertibleWords X S ↔
      IsUnit (FreeAdjoinInv.of S w) ∧
        ¬ ∃ a b : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧ w = a * b ∧
          IsLeftInvertible (FreeAdjoinInv.of S a) := by
  rw [mem_indecomposableInvertibleWords_iff]
  refine ⟨fun ⟨_, hw_u, hindecomp⟩ ↦ ⟨hw_u, ?_⟩, fun ⟨hw_u, hno⟩ ↦ ⟨hw, hw_u, ?_⟩⟩
  · rintro ⟨a, b, ha_ne, hb_ne, rfl, ha_li⟩
    have ha_ri : IsRightInvertible (FreeAdjoinInv.of S a) :=
      (IsUnit.isRightInvertible hw_u).of_isLeftDivisor
        ⟨FreeAdjoinInv.of S b, map_mul (FreeAdjoinInv.of S) a b⟩
    have ha_u : IsUnit (FreeAdjoinInv.of S a) :=
      isUnit_of_isRightInvertible_of_isLeftInvertible ha_ri ha_li
    have hb_eq : FreeAdjoinInv.of S b = ↑(ha_u.unit⁻¹) * FreeAdjoinInv.of S (a * b) := by
      rw [map_mul, ← mul_assoc, ha_u.val_inv_mul, one_mul]
    have hb_u : IsUnit (FreeAdjoinInv.of S b) := hb_eq ▸ (Units.isUnit _).mul hw_u
    exact hindecomp ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, rfl⟩
  · rintro ⟨a, b, ha_ne, hb_ne, ha_u, _, hab⟩
    exact hno ⟨a, b, ha_ne, hb_ne, hab, IsUnit.isLeftInvertible ha_u⟩

/-- Equivalence `(i) ↔ (ii')` of Proposition 5.4: a nonidentity word $w \in \langle X\rangle$
belongs to the unique overlap-free subset inverse-equivalent to $S$ if and only if $w$ becomes
invertible in $\langle X : \mathbf{i}(S)\rangle$ and admits no proper nonidentity right divisor
that is right-invertible in $\langle X : \mathbf{i}(S)\rangle$. -/
theorem mem_indecomposableInvertibleWords_iff_not_rightInvertible_suffix
    {S : Set (FreeMonoid X)} {w : FreeMonoid X} (hw : w ≠ 1) :
    w ∈ indecomposableInvertibleWords X S ↔
      IsUnit (FreeAdjoinInv.of S w) ∧
        ¬ ∃ a b : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧ w = a * b ∧
          IsRightInvertible (FreeAdjoinInv.of S b) := by
  rw [mem_indecomposableInvertibleWords_iff]
  refine ⟨fun ⟨_, hw_u, hindecomp⟩ ↦ ⟨hw_u, ?_⟩, fun ⟨hw_u, hno⟩ ↦ ⟨hw, hw_u, ?_⟩⟩
  · rintro ⟨a, b, ha_ne, hb_ne, rfl, hb_ri⟩
    have hb_li : IsLeftInvertible (FreeAdjoinInv.of S b) :=
      (IsUnit.isLeftInvertible hw_u).of_isRightDivisor
        ⟨FreeAdjoinInv.of S a, map_mul (FreeAdjoinInv.of S) a b⟩
    have hb_u : IsUnit (FreeAdjoinInv.of S b) :=
      isUnit_of_isRightInvertible_of_isLeftInvertible hb_ri hb_li
    have ha_eq : FreeAdjoinInv.of S a = FreeAdjoinInv.of S (a * b) * ↑(hb_u.unit⁻¹) := by
      rw [map_mul, mul_assoc, hb_u.mul_val_inv, mul_one]
    have ha_u : IsUnit (FreeAdjoinInv.of S a) := ha_eq ▸ hw_u.mul (Units.isUnit _)
    exact hindecomp ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, rfl⟩
  · rintro ⟨a, b, ha_ne, hb_ne, _, hb_u, hab⟩
    exact hno ⟨a, b, ha_ne, hb_ne, hab, IsUnit.isRightInvertible hb_u⟩

/-- Equivalence `(i) ↔ (iii)` of Proposition 5.4: a nonidentity word $w \in \langle X\rangle$
belongs to the unique overlap-free subset inverse-equivalent to $S$ if and only if there exists a
finite subset $S' \subseteq S$ such that for every finite subset $S''$ with $S' \subseteq S''
\subseteq S$, $w$ belongs to the unique overlap-free subset inverse-equivalent to $S''$. -/
theorem mem_indecomposableInvertibleWords_iff_eventually_finset
    {S : Set (FreeMonoid X)} {w : FreeMonoid X} (hw : w ≠ 1) :
    w ∈ indecomposableInvertibleWords X S ↔
      ∃ S' : Finset (FreeMonoid X), (S' : Set (FreeMonoid X)) ⊆ S ∧
        ∀ S'' : Finset (FreeMonoid X), S' ⊆ S'' → (S'' : Set (FreeMonoid X)) ⊆ S →
          w ∈ indecomposableInvertibleWords X (S'' : Set (FreeMonoid X)) := by
  classical
  constructor
  · intro hwT
    rcases mem_indecomposableInvertibleWords_iff.mp hwT with ⟨_, hw_u, hindecomp⟩
    rcases exists_finset_subset_isUnit_freeAdjoinInv_of hw_u with ⟨S', hS'S, hw_S'⟩
    refine ⟨S', hS'S, fun S'' hS'S'' hS''S ↦ ?_⟩
    rw [mem_indecomposableInvertibleWords_iff]
    have hw_S'' : IsUnit (FreeAdjoinInv.of (S'' : Set (FreeMonoid X)) w) := by
      have hmap := hw_S'.map (FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr hS'S''))
      simpa only [FreeAdjoinInv.mapSubset_of] using hmap
    refine ⟨hw, hw_S'', ?_⟩
    rintro ⟨a, b, ha_ne, hb_ne, ha_S'', hb_S'', hab⟩
    have ha_S : IsUnit (FreeAdjoinInv.of S a) := by
      have hmap := ha_S''.map (FreeAdjoinInv.mapSubset hS''S)
      simpa only [FreeAdjoinInv.mapSubset_of] using hmap
    have hb_S : IsUnit (FreeAdjoinInv.of S b) := by
      have hmap := hb_S''.map (FreeAdjoinInv.mapSubset hS''S)
      simpa only [FreeAdjoinInv.mapSubset_of] using hmap
    exact hindecomp ⟨a, b, ha_ne, hb_ne, ha_S, hb_S, hab⟩
  · rintro ⟨S', hS'S, hev⟩
    have hw_S' : w ∈ indecomposableInvertibleWords X (S' : Set (FreeMonoid X)) :=
      hev S' Finset.Subset.rfl hS'S
    have hw_u : IsUnit (FreeAdjoinInv.of S w) := by
      have hmap := (mem_indecomposableInvertibleWords_iff.mp hw_S').2.1.map
        (FreeAdjoinInv.mapSubset hS'S)
      simpa only [FreeAdjoinInv.mapSubset_of] using hmap
    rw [mem_indecomposableInvertibleWords_iff]
    refine ⟨hw, hw_u, ?_⟩
    rintro ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, rfl⟩
    rcases exists_finset_subset_isUnit_freeAdjoinInv_of ha_u with ⟨S_a, hSaS, ha_Sa⟩
    rcases exists_finset_subset_isUnit_freeAdjoinInv_of hb_u with ⟨S_b, hSbS, hb_Sb⟩
    let S'' := S' ∪ (S_a ∪ S_b)
    have hS''S : (S'' : Set (FreeMonoid X)) ⊆ S :=
      coe_union_subset hS'S (coe_union_subset hSaS hSbS)
    have hw_S'' := hev S'' Finset.subset_union_left hS''S
    have ha_S'' : IsUnit (FreeAdjoinInv.of (S'' : Set (FreeMonoid X)) a) := by
      have hsub : S_a ⊆ S'' := Finset.subset_union_left.trans Finset.subset_union_right
      have hmap := ha_Sa.map (FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr hsub))
      simpa only [FreeAdjoinInv.mapSubset_of] using hmap
    have hb_S'' : IsUnit (FreeAdjoinInv.of (S'' : Set (FreeMonoid X)) b) := by
      have hsub : S_b ⊆ S'' := Finset.subset_union_right.trans Finset.subset_union_right
      have hmap := hb_Sb.map (FreeAdjoinInv.mapSubset (Finset.coe_subset.mpr hsub))
      simpa only [FreeAdjoinInv.mapSubset_of] using hmap
    exact (mem_indecomposableInvertibleWords_iff.mp hw_S'').2.2
      ⟨a, b, ha_ne, hb_ne, ha_S'', hb_S'', rfl⟩

end ArbitrarySubsets

/-! ### 4. Infinite and Algorithmically Undecidable Overlap-Free Families over Finite Alphabets -/

section InfiniteAndUndecidable

/-- Local `Primcodable` instance on `FreeMonoid α` transported from `List α`. -/
local instance instPrimcodableFreeMonoidInfiniteFamilies {α : Type*} [Primcodable α] :
    Primcodable (FreeMonoid α) :=
  Primcodable.ofEquiv (List α)
    { toFun := FreeMonoid.toList
      invFun := FreeMonoid.ofList
      left_inv := FreeMonoid.ofList_toList
      right_inv := FreeMonoid.toList_ofList }

private lemma primrec_freeMonoid_ofList {α : Type*} [Primcodable α] :
    Primrec (FreeMonoid.ofList : List α → FreeMonoid α) :=
  Nat.Primrec.of_eq (Primrec.id : Primrec (id : List α → List α)) fun n ↦ by
    cases Encodable.decode (α := List α) n <;> rfl

private lemma primrec_list_replicate_const {α : Type*} [Primcodable α] (a : α) :
    Primrec (fun i : ℕ ↦ List.replicate i a) := by
  have hrec : Primrec
      (Nat.rec (motive := fun _ ↦ List α) ([] : List α) fun _ acc ↦ a :: acc) :=
    Primrec.nat_rec₁ ([] : List α)
      (Primrec.list_cons.comp (Primrec.const a) Primrec.snd)
  refine hrec.of_eq fun i ↦ ?_
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ, ih]

private lemma not_computablePred_of_primrec_injective {α : Type*} [Primcodable α]
    {g : ℕ → α} (hg_prim : Primrec g) (hg_inj : Function.Injective g)
    {A : Set ℕ} (hA : ¬ ComputablePred (fun i : ℕ ↦ i ∈ A)) :
    ¬ ComputablePred (fun x : α ↦ x ∈ g '' A) := by
  intro hcomp
  rcases ComputablePred.computable_iff.mp hcomp with ⟨f, hf_comp, hf_eq⟩
  apply hA
  refine ComputablePred.computable_iff.mpr ⟨f ∘ g, hf_comp.comp hg_prim.to_comp, ?_⟩
  ext i
  have hmem : (i ∈ A) ↔ (g i ∈ g '' A) :=
    ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ ↦ hg_inj hji ▸ hj⟩
  rw [hmem, congrFun hf_eq (g i)]
  rfl

private lemma toList_of_pow {α : Type*} (a : α) (i : ℕ) :
    (FreeMonoid.of a ^ i).toList = List.replicate i a := by
  induction i with
  | zero => rfl
  | succ i ih => simp [pow_succ, List.replicate_succ', ih]

/-- The word $x y^i z \in \langle x, y, z\rangle$ over the 3-letter alphabet `Fin 3`. -/
@[expose] def xyPowZWord (i : ℕ) : FreeMonoid (Fin 3) :=
  FreeMonoid.of 0 * FreeMonoid.of 1 ^ i * FreeMonoid.of 2

lemma xyPowZWord_def (i : ℕ) :
    xyPowZWord i = FreeMonoid.of 0 * FreeMonoid.of 1 ^ i * FreeMonoid.of 2 := rfl

@[simp, grind =] lemma toList_xyPowZWord (i : ℕ) :
    (xyPowZWord i).toList = (0 : Fin 3) :: (List.replicate i (1 : Fin 3) ++ [(2 : Fin 3)]) := by
  simp [xyPowZWord_def, toList_of_pow]

/-- The map $i \mapsto x y^i z$ is injective. -/
theorem xyPowZWord_injective : Function.Injective xyPowZWord := by
  intro i j hij
  have hlen := congrArg (fun w : FreeMonoid (Fin 3) ↦ w.toList.length) hij
  simp only [toList_xyPowZWord, List.length_cons, List.length_append, List.length_replicate] at hlen
  omega

/-- The family $\{x y^i z \mid i \in A\} \subseteq \langle x, y, z\rangle$ associated to a subset
$A \subseteq \mathbb{N}$. -/
@[expose] def xyPowZFamily (A : Set ℕ) : Set (FreeMonoid (Fin 3)) :=
  xyPowZWord '' A

lemma xyPowZFamily_def (A : Set ℕ) : xyPowZFamily A = xyPowZWord '' A := rfl

@[simp, grind =] lemma mem_xyPowZFamily_iff {A : Set ℕ} {w : FreeMonoid (Fin 3)} :
    w ∈ xyPowZFamily A ↔ ∃ i ∈ A, xyPowZWord i = w := Iff.rfl

private lemma not_overlapsRight_xyPowZWord (i j : ℕ) :
    ¬ OverlapsRight (xyPowZWord i) (xyPowZWord j) := by
  rintro ⟨a, b, c, hb_ne, hac, hu, hv⟩
  have hb_nil : b.toList ≠ [] := fun hnil ↦ hb_ne (FreeMonoid.ext hnil)
  rcases List.exists_cons_of_ne_nil hb_nil with ⟨x₀, b_tl, hb_cons⟩
  have hvl := congrArg FreeMonoid.toList hv
  simp only [toList_xyPowZWord, FreeMonoid.toList_mul, hb_cons, List.cons_append,
    List.cons.injEq] at hvl
  rcases hvl with ⟨rfl, hvl⟩
  have hul := congrArg FreeMonoid.toList hu
  simp only [toList_xyPowZWord, FreeMonoid.toList_mul, hb_cons] at hul
  have ha_nil : a.toList = [] := by
    cases ha_l : a.toList with
    | nil => rfl
    | cons y ys =>
      exfalso
      rw [ha_l, List.cons_append, List.cons.injEq] at hul
      have h0_mem : (0 : Fin 3) ∈ List.replicate i 1 ++ [2] := hul.2 ▸ by simp
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at h0_mem
      rcases h0_mem with h01 | h02
      · cases h01.2
      · cases h02
  have ha_one : a = 1 := FreeMonoid.ext ha_nil
  have h2_mem_b : (2 : Fin 3) ∈ b.toList := by
    rw [ha_nil, List.nil_append] at hul
    rw [hb_cons, ← hul]
    simp
  have hc_nil : c.toList = [] := by
    by_contra hc_ne
    have hvl' : ((0 : Fin 3) :: List.replicate j 1) ++ [2] = b.toList ++ c.toList := by
      calc
        ((0 : Fin 3) :: List.replicate j 1) ++ [2] =
            (0 : Fin 3) :: (List.replicate j 1 ++ [2]) := rfl
        _ = (0 : Fin 3) :: (b_tl ++ c.toList) := by rw [hvl]
        _ = b.toList ++ c.toList := by rw [hb_cons, List.cons_append]
    have hrev := congrArg List.reverse hvl'
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append] at hrev
    have hc_rev_ne : c.toList.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hc_ne
    rcases List.exists_cons_of_ne_nil hc_rev_ne with ⟨z₀, c_rev_tl, hc_rev⟩
    simp only [hc_rev, List.cons_append, List.cons.injEq] at hrev
    have h2_mem_c : (2 : Fin 3) ∈ c.toList :=
      List.mem_reverse.mp (by rw [hc_rev, ← hrev.1]; exact List.mem_cons_self)
    have hcnt := congrArg (List.count (2 : Fin 3)) hvl'
    simp only [List.count_append, List.count_cons, List.count_replicate, List.count_nil] at hcnt
    have hpos_b : 1 ≤ b.toList.count (2 : Fin 3) := List.count_pos_iff.mpr h2_mem_b
    have hpos_c : 1 ≤ c.toList.count (2 : Fin 3) := List.count_pos_iff.mpr h2_mem_c
    have h20 : ((0 : Fin 3) == 2) = false := rfl
    have h21 : ((1 : Fin 3) == 2) = false := rfl
    simp only [beq_self_eq_true, h20, h21, Bool.false_eq_true, ↓reduceIte] at hcnt
    omega
  have hc_one : c = 1 := FreeMonoid.ext hc_nil
  rcases hac with ha_ne | hc_ne
  · exact ha_ne ha_one
  · exact hc_ne hc_one

/-- For every subset $A \subseteq \mathbb{N}$, the family $\{x y^i z \mid i \in A\}$ in
$\langle x, y, z\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_xyPowZFamily (A : Set ℕ) : IsOverlapFreeSet (xyPowZFamily A) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩ h1
    have hlen := congrArg (fun w : FreeMonoid (Fin 3) ↦ w.toList.length) h1
    simp at hlen
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hov
    exact hov.elim (not_overlapsRight_xyPowZWord i j) (not_overlapsRight_xyPowZWord j i)

/-- If $A \subseteq \mathbb{N}$ is infinite, then `xyPowZFamily A` is an infinite overlap-free
subset of $\langle \mathrm{Fin}\;3\rangle$. -/
theorem infinite_xyPowZFamily {A : Set ℕ} (hA : A.Infinite) : (xyPowZFamily A).Infinite :=
  hA.image xyPowZWord_injective.injOn

private lemma primrec_xyPowZWord : Primrec xyPowZWord := by
  have hl : Primrec (fun i : ℕ ↦ (0 : Fin 3) :: (List.replicate i (1 : Fin 3) ++ [(2 : Fin 3)])) :=
    Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.list_append.comp (primrec_list_replicate_const (1 : Fin 3))
        (Primrec.const [(2 : Fin 3)]))
  exact (primrec_freeMonoid_ofList.comp hl).of_eq fun i ↦ FreeMonoid.ext (by simp)

/-- If $A \subseteq \mathbb{N}$ is not computably decidable, then `xyPowZFamily A` is a
non-computable overlap-free subset of $\langle \mathrm{Fin}\;3\rangle$. -/
theorem not_computablePred_xyPowZFamily {A : Set ℕ}
    (hA : ¬ ComputablePred (fun i : ℕ ↦ i ∈ A)) :
    ¬ ComputablePred (fun w : FreeMonoid (Fin 3) ↦ w ∈ xyPowZFamily A) :=
  not_computablePred_of_primrec_injective primrec_xyPowZWord xyPowZWord_injective hA

/-- The word $x^i y^i \in \langle x, y\rangle$ over the 2-letter alphabet `Fin 2`. -/
@[expose] def xPowYPowWord (i : ℕ) : FreeMonoid (Fin 2) :=
  FreeMonoid.of 0 ^ i * FreeMonoid.of 1 ^ i

lemma xPowYPowWord_def (i : ℕ) :
    xPowYPowWord i = FreeMonoid.of 0 ^ i * FreeMonoid.of 1 ^ i := rfl

@[simp, grind =] lemma toList_xPowYPowWord (i : ℕ) :
    (xPowYPowWord i).toList = List.replicate i (0 : Fin 2) ++ List.replicate i (1 : Fin 2) := by
  simp [xPowYPowWord_def, toList_of_pow]

/-- The map $i \mapsto x^i y^i$ is injective. -/
theorem xPowYPowWord_injective : Function.Injective xPowYPowWord := by
  intro i j hij
  have hlen := congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.length) hij
  simp only [toList_xPowYPowWord, List.length_append, List.length_replicate] at hlen
  omega

/-- The family $\{x^i y^i \mid i \in A\} \subseteq \langle x, y\rangle$ associated to a subset
$A \subseteq \mathbb{N}$. -/
@[expose] def xPowYPowFamily (A : Set ℕ) : Set (FreeMonoid (Fin 2)) :=
  xPowYPowWord '' A

lemma xPowYPowFamily_def (A : Set ℕ) : xPowYPowFamily A = xPowYPowWord '' A := rfl

@[simp, grind =] lemma mem_xPowYPowFamily_iff {A : Set ℕ} {w : FreeMonoid (Fin 2)} :
    w ∈ xPowYPowFamily A ↔ ∃ i ∈ A, xPowYPowWord i = w := Iff.rfl

private lemma not_overlapsRight_xPowYPowWord {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ¬ OverlapsRight (xPowYPowWord i) (xPowYPowWord j) := by
  rintro ⟨a, b, c, hb_ne, hac, hu, hv⟩
  have hb_nil : b.toList ≠ [] := fun hnil ↦ hb_ne (FreeMonoid.ext hnil)
  have hul : a.toList ++ b.toList =
      List.replicate i (0 : Fin 2) ++ List.replicate i (1 : Fin 2) := by
    simpa [toList_xPowYPowWord] using (congrArg FreeMonoid.toList hu).symm
  have hvl : b.toList ++ c.toList =
      List.replicate j (0 : Fin 2) ++ List.replicate j (1 : Fin 2) := by
    simpa [toList_xPowYPowWord] using (congrArg FreeMonoid.toList hv).symm
  have h1_mem_b : (1 : Fin 2) ∈ b.toList := by
    rcases List.append_eq_append_iff.mp hul with ⟨s, _, hb_eq⟩ | ⟨s, _, hb_eq⟩
    · rw [hb_eq]
      exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    · rcases List.exists_mem_of_ne_nil b.toList hb_nil with ⟨x, hx⟩
      have hx1 : x ∈ List.replicate i (1 : Fin 2) := hb_eq ▸ List.mem_append_right _ hx
      rwa [(List.mem_replicate.mp hx1).2] at hx
  have h0_mem_b : (0 : Fin 2) ∈ b.toList := by
    rcases List.append_eq_append_iff.mp hvl with ⟨s, hb_eq, _⟩ | ⟨s, hb_eq, _⟩
    · rcases List.exists_mem_of_ne_nil b.toList hb_nil with ⟨x, hx⟩
      have hx0 : x ∈ List.replicate j (0 : Fin 2) := hb_eq ▸ List.mem_append_left _ hx
      rwa [(List.mem_replicate.mp hx0).2] at hx
    · rw [hb_eq]
      exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  have ha_zeros : a.toList = List.replicate a.toList.length (0 : Fin 2) := by
    rcases List.append_eq_append_iff.mp hul with ⟨s, ha_eq, _⟩ | ⟨s, _, hb_eq⟩
    · refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
      have hx0 : x ∈ List.replicate i (0 : Fin 2) := ha_eq ▸ List.mem_append_left _ hx
      exact (List.mem_replicate.mp hx0).2
    · exfalso
      have h0_in : (0 : Fin 2) ∈ List.replicate i (1 : Fin 2) :=
        hb_eq ▸ List.mem_append_right _ h0_mem_b
      cases (List.mem_replicate.mp h0_in).2
  have hc_ones : c.toList = List.replicate c.toList.length (1 : Fin 2) := by
    rcases List.append_eq_append_iff.mp hvl with ⟨s, hb_eq, _⟩ | ⟨s, _, hc_eq⟩
    · exfalso
      have h1_in : (1 : Fin 2) ∈ List.replicate j (0 : Fin 2) :=
        hb_eq ▸ List.mem_append_left _ h1_mem_b
      cases (List.mem_replicate.mp h1_in).2
    · refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
      have hx1 : x ∈ List.replicate j (1 : Fin 2) := hc_eq ▸ List.mem_append_right _ hx
      exact (List.mem_replicate.mp hx1).2
  have hc0_u := congrArg (List.count (0 : Fin 2)) hul
  have hc1_u := congrArg (List.count (1 : Fin 2)) hul
  have hc0_v := congrArg (List.count (0 : Fin 2)) hvl
  have hc1_v := congrArg (List.count (1 : Fin 2)) hvl
  rw [ha_zeros] at hc0_u hc1_u
  rw [hc_ones] at hc0_v hc1_v
  simp only [List.count_append, List.count_replicate] at hc0_u hc1_u hc0_v hc1_v
  have h01 : ((0 : Fin 2) == 1) = false := rfl
  have h10 : ((1 : Fin 2) == 0) = false := rfl
  simp only [beq_self_eq_true, h01, h10, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    at hc0_u hc1_u hc0_v hc1_v
  have ha_one : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  have hc_one : c = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  rcases hac with ha_ne | hc_ne
  · exact ha_ne ha_one
  · exact hc_ne hc_one

/-- For any subset $A \subseteq \mathbb{N}$ of positive integers ($1 \le i$ for all $i \in A$), the
family $\{x^i y^i \mid i \in A\}$ in $\langle x, y\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_xPowYPowFamily {A : Set ℕ} (hA : ∀ i ∈ A, 1 ≤ i) :
    IsOverlapFreeSet (xPowYPowFamily A) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ h1
    have hlen := congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.length) h1
    have := hA i hi
    simp at hlen; omega
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hov
    exact hov.elim (not_overlapsRight_xPowYPowWord (hA i hi) (hA j hj))
      (not_overlapsRight_xPowYPowWord (hA j hj) (hA i hi))

/-- If $A \subseteq \mathbb{N}$ is infinite, then `xPowYPowFamily A` is an infinite subset of
$\langle \mathrm{Fin}\;2\rangle$ (and overlap-free whenever $0 \notin A$). -/
theorem infinite_xPowYPowFamily {A : Set ℕ} (hA : A.Infinite) : (xPowYPowFamily A).Infinite :=
  hA.image xPowYPowWord_injective.injOn

private lemma primrec_xPowYPowWord : Primrec xPowYPowWord := by
  have hl : Primrec (fun i : ℕ ↦ List.replicate i (0 : Fin 2) ++ List.replicate i (1 : Fin 2)) :=
    Primrec.list_append.comp (primrec_list_replicate_const (0 : Fin 2))
      (primrec_list_replicate_const (1 : Fin 2))
  exact (primrec_freeMonoid_ofList.comp hl).of_eq fun i ↦ FreeMonoid.ext (by simp)

/-- If $A \subseteq \mathbb{N}$ is not computably decidable (with $1 \le i$ for all $i \in A$),
then `xPowYPowFamily A` is a non-computable overlap-free subset of
$\langle \mathrm{Fin}\;2\rangle$. -/
theorem not_computablePred_xPowYPowFamily {A : Set ℕ}
    (hA : ¬ ComputablePred (fun i : ℕ ↦ i ∈ A)) :
    ¬ ComputablePred (fun w : FreeMonoid (Fin 2) ↦ w ∈ xPowYPowFamily A) :=
  not_computablePred_of_primrec_injective primrec_xPowYPowWord xPowYPowWord_injective hA

end InfiniteAndUndecidable

end Papers.arxiv_2510_07617
