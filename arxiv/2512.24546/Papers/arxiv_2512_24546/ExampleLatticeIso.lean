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

public import Papers.arxiv_2512_24546.Examples

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Subgroup-Lattice Isomorphisms for $G(2, 5, 3, k)$ ($k \in \{1, 5, 9, 17\}$)

This module completes the formalization of Remark 3.11, Equation (3.18)
(`eq:非同型だが束同型一致クラス`) of Yuto Nogata, *"Non-isomorphic metacyclic $p$-groups of
split type with the same group zeta function"* (`arXiv:2512.24546`), under standard Lean axioms.

We prove that the four non-isomorphic groups $G(2, 5, 3, k)$ for $k \in \{1, 5, 9, 17\}$ have
isomorphic subgroup lattices, and combine this with the non-isomorphism results in
`Papers.arxiv_2512_24546.Examples` to obtain the complete partition of the eight isomorphism
representatives $\{1, 3, 5, 7, 9, 15, 17, 31\}$ into the five lattice-isomorphism classes
$\{1, 5, 9, 17\}$, $\{3\}$, $\{7\}$, $\{15\}$, and $\{31\}$.

## Method

Each lattice isomorphism $L(G(2, 5, 3, 1)) \simeq L(G(2, 5, 3, k))$ ($k \in \{5, 9, 17\}$) is
constructed explicitly from a fiberwise scaling bijection
$f_c(x, y) = (c(y) x, y)$ on $\mathbb{Z}/32\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$
(the identity $c \equiv 1$ for $k \in \{9, 17\}$, and an explicit unit-valued function $c$ for
$k = 5$) satisfying the two-variable power-product condition:
for every pair of elements, $f_c^{-1}(f_c(g_1) f_c(g_2)) = g_1^a g_2^b$ and
$f_c(f_c^{-1}(h_1) f_c^{-1}(h_2)) = h_1^a h_2^b$ for suitable $a, b \in \mathbb{N}$.
In finite groups, any identity-preserving bijection with this property maps subgroups onto subgroups
in both directions and therefore induces an order isomorphism of subgroup lattices.

## Main declarations

* `Papers.arxiv_2512_24546.splitMetacyclicGroup_253_subgroupLatticeIso_of_mem_1_5_9_17`:
  subgroup-lattice isomorphisms between the canonical `SplitMetacyclicGroup` models of
  $G(2, 5, 3, 1)$ and $G(2, 5, 3, k)$ for $k \in \{1, 5, 9, 17\}$.
* `Papers.arxiv_2512_24546.splitPresentation_2_5_3_subgroupLatticeIso_of_mem_1_5_9_17`:
  pairwise subgroup-lattice isomorphisms among $G(2, 5, 3, k)$ for $k \in \{1, 5, 9, 17\}$.
* `Papers.arxiv_2512_24546.splitPresentation_2_5_3_subgroupLattice_classes`:
  complete subgroup-lattice isomorphism partition of $\{1, 3, 5, 7, 9, 15, 17, 31\}$ into the five
  classes $\{1, 5, 9, 17\}$, $\{3\}$, $\{7\}$, $\{15\}$, and $\{31\}$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 3, Remark 3.11, Equation (3.18):
    `splitMetacyclicGroup_253_subgroupLatticeIso_of_mem_1_5_9_17`,
    `splitPresentation_2_5_3_subgroupLatticeIso_of_mem_1_5_9_17`,
    `splitPresentation_2_5_3_subgroupLattice_classes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Subgroup-Lattice Isomorphisms from Power-Product Bijections -/

private def mapSubgroupOfPowerProdEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₂]
    (f : G₁ ≃ G₂) (hf1 : f 1 = 1)
    (hf : ∀ g₁ g₂ : G₁, ∃ a b : ℕ, f.symm (f g₁ * f g₂) = g₁ ^ a * g₂ ^ b)
    (H : Subgroup G₁) : Subgroup G₂ :=
  let M : Submonoid G₂ :=
    { carrier := f '' (H : Set G₁)
      one_mem' := ⟨1, H.one_mem, hf1⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        obtain ⟨a, b, hab⟩ := hf g₁ g₂
        refine ⟨g₁ ^ a * g₂ ^ b, H.mul_mem (H.pow_mem hg₁ a) (H.pow_mem hg₂ b), ?_⟩
        rw [← hab, Equiv.apply_symm_apply] }
  { toSubmonoid := M
    inv_mem' := fun {x} hx ↦ by
      have hpow : x * x ^ (orderOf x - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
      rw [inv_eq_of_mul_eq_one_right hpow]
      exact M.pow_mem hx (orderOf x - 1) }

private def subgroupLatticeIsoOfPowerProdEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (f : G₁ ≃ G₂) (hf1 : f 1 = 1)
    (hf_fwd : ∀ g₁ g₂ : G₁, ∃ a b : ℕ, f.symm (f g₁ * f g₂) = g₁ ^ a * g₂ ^ b)
    (hf_bwd : ∀ h₁ h₂ : G₂, ∃ a b : ℕ, f (f.symm h₁ * f.symm h₂) = h₁ ^ a * h₂ ^ b) :
    Subgroup G₁ ≃o Subgroup G₂ :=
  have hf1_symm : f.symm 1 = 1 := by rw [← hf1, Equiv.symm_apply_apply]
  { toFun := mapSubgroupOfPowerProdEquiv f hf1 hf_fwd
    invFun := mapSubgroupOfPowerProdEquiv f.symm hf1_symm (by simpa using hf_bwd)
    left_inv := fun H ↦ by
      ext g
      change g ∈ f.symm '' (f '' (H : Set G₁)) ↔ g ∈ H
      rw [← Set.image_comp]; simp
    right_inv := fun K ↦ by
      ext h
      change h ∈ f '' (f.symm '' (K : Set G₂)) ↔ h ∈ K
      rw [← Set.image_comp]; simp
    map_rel_iff' := fun {H₁ H₂} ↦ by
      change f '' (H₁ : Set G₁) ⊆ f '' (H₂ : Set G₁) ↔ (H₁ : Set G₁) ⊆ (H₂ : Set G₁)
      exact Set.image_subset_image_iff f.injective }

/-! ### 2. Coordinate Arithmetic in `SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu` -/

private def powSum (u : ZMod (2 ^ 5)) (y : ZMod (2 ^ 3)) : ℕ → ZMod (2 ^ 5)
  | 0 => 0
  | a + 1 => 1 + u ^ y.val * powSum u y a

private lemma powSum_one (y : ZMod (2 ^ 3)) (a : ℕ) :
    powSum 1 y a = (a : ZMod (2 ^ 5)) := by
  induction a with
  | zero => simp [powSum]
  | succ a ih =>
    simp only [powSum, one_pow, one_mul, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma action_ofAdd_val {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    (y : ZMod (2 ^ 3)) (x : ZMod (2 ^ 5)) :
    SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu
        (Multiplicative.ofAdd y) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((u : ZMod (2 ^ 5)) ^ y.val * x) := by
  have hy : ((y.val : ℤ) : ZMod (2 ^ 3)) = y := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h := SplitMetacyclicGroup.action_ofAdd_intCast hu (y.val : ℤ) x
  rw [hy, zpow_natCast, Units.val_pow_eq_pow_val] at h
  exact h

private lemma splitMetacyclic_mul_coords {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    (x₁ x₂ : ZMod (2 ^ 5)) (y₁ y₂ : ZMod (2 ^ 3)) :
    (⟨Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⟩ :
        SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu) *
      ⟨Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂⟩ =
      ⟨Multiplicative.ofAdd (x₁ + (u : ZMod (2 ^ 5)) ^ y₁.val * x₂),
        Multiplicative.ofAdd (y₁ + y₂)⟩ := by
  refine SemidirectProduct.ext ?_ ?_
  · change Multiplicative.ofAdd x₁ *
        SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu
          (Multiplicative.ofAdd y₁) (Multiplicative.ofAdd x₂) = _
    rw [action_ofAdd_val, ← ofAdd_add]
  · change Multiplicative.ofAdd y₁ * Multiplicative.ofAdd y₂ = _
    rw [← ofAdd_add]

private lemma splitMetacyclic_pow_coords {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    (x : ZMod (2 ^ 5)) (y : ZMod (2 ^ 3)) (a : ℕ) :
    (⟨Multiplicative.ofAdd x, Multiplicative.ofAdd y⟩ :
        SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu) ^ a =
      ⟨Multiplicative.ofAdd (powSum (u : ZMod (2 ^ 5)) y a * x),
        Multiplicative.ofAdd ((a : ZMod (2 ^ 3)) * y)⟩ := by
  induction a with
  | zero =>
    ext
    · simp [powSum]
    · simp
  | succ a ih =>
    conv_lhs => rw [pow_succ']
    rw [ih, splitMetacyclic_mul_coords]
    ext
    · simp only [toAdd_ofAdd, powSum]
      ring
    · simp only [toAdd_ofAdd]
      push_cast
      ring

private def scaleEquiv {u₁ u₂ : (ZMod (2 ^ 5))ˣ}
    (hu₁ : u₁ ^ (2 ^ 3) = 1) (hu₂ : u₂ ^ (2 ^ 3) = 1)
    (c cinv : ZMod (2 ^ 3) → ZMod (2 ^ 5)) (hc : ∀ y, c y * cinv y = 1) :
    SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁ ≃
      SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂ where
  toFun g :=
    ⟨Multiplicative.ofAdd (c (Multiplicative.toAdd g.right) * Multiplicative.toAdd g.left),
      g.right⟩
  invFun h :=
    ⟨Multiplicative.ofAdd (cinv (Multiplicative.toAdd h.right) * Multiplicative.toAdd h.left),
      h.right⟩
  left_inv g := by
    ext
    · simp only [toAdd_ofAdd]
      rw [← mul_assoc, mul_comm (cinv _), hc, one_mul]
    · rfl
  right_inv h := by
    ext
    · simp only [toAdd_ofAdd]
      rw [← mul_assoc, hc, one_mul]
    · rfl

private lemma subgroupLatticeIso_of_scaleData {u₁ u₂ : (ZMod (2 ^ 5))ˣ}
    (hu₁ : u₁ ^ (2 ^ 3) = 1) (hu₂ : u₂ ^ (2 ^ 3) = 1)
    (hu₁_val : (u₁ : ZMod (2 ^ 5)) = 1) {uVal : ZMod (2 ^ 5)}
    (hu₂_val : (u₂ : ZMod (2 ^ 5)) = uVal)
    (c cinv : ZMod (2 ^ 3) → ZMod (2 ^ 5)) (hc : ∀ y, c y * cinv y = 1)
    (hfwd : ∀ y₁ y₂ : ZMod (2 ^ 3),
      ((cinv (y₁ + y₂) * c y₁).val : ZMod (2 ^ 3)) * y₁ +
        ((cinv (y₁ + y₂) * uVal ^ y₁.val * c y₂).val : ZMod (2 ^ 3)) * y₂ = y₁ + y₂)
    (hbwd : ∀ y₁ y₂ : ZMod (2 ^ 3),
      ∃ a : Fin 32,
        powSum uVal y₁ a.1 = c (y₁ + y₂) * cinv y₁ ∧
        ∃ b : Fin 32,
          uVal ^ ((a.1 : ZMod (2 ^ 3)) * y₁).val * powSum uVal y₂ b.1 =
            c (y₁ + y₂) * cinv y₂ ∧
          (a.1 : ZMod (2 ^ 3)) * y₁ + (b.1 : ZMod (2 ^ 3)) * y₂ = y₁ + y₂) :
    Nonempty (Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁) ≃o
      Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂)) := by
  have : Finite (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁) :=
    Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  have : Finite (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂) :=
    Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  let f := scaleEquiv hu₁ hu₂ c cinv hc
  have hf1 : f 1 = 1 := by
    refine SemidirectProduct.ext ?_ rfl
    change Multiplicative.ofAdd (c (Multiplicative.toAdd (1 : Multiplicative (ZMod (2 ^ 3)))) *
      Multiplicative.toAdd (1 : Multiplicative (ZMod (2 ^ 5)))) = 1
    simp
  refine ⟨subgroupLatticeIsoOfPowerProdEquiv f hf1 ?_ ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    obtain ⟨x₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
    obtain ⟨y₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
    obtain ⟨x₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
    obtain ⟨y₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
    refine ⟨(cinv (y₁ + y₂) * c y₁).val, (cinv (y₁ + y₂) * uVal ^ y₁.val * c y₂).val, ?_⟩
    have hlhs :
        f.symm (f ⟨Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⟩ *
          f ⟨Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂⟩) =
        ⟨Multiplicative.ofAdd (cinv (y₁ + y₂) * (c y₁ * x₁ + uVal ^ y₁.val * (c y₂ * x₂))),
          Multiplicative.ofAdd (y₁ + y₂)⟩ := by
      change f.symm (⟨Multiplicative.ofAdd (c y₁ * x₁), Multiplicative.ofAdd y₁⟩ *
        ⟨Multiplicative.ofAdd (c y₂ * x₂), Multiplicative.ofAdd y₂⟩) = _
      rw [splitMetacyclic_mul_coords, hu₂_val]
      ext <;> simp [f, scaleEquiv]
    rw [hlhs, splitMetacyclic_pow_coords, splitMetacyclic_pow_coords, splitMetacyclic_mul_coords,
      hu₁_val, powSum_one, powSum_one, one_pow, one_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hfwd y₁ y₂]
    ext
    · simp only [toAdd_ofAdd]; ring
    · rfl
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    obtain ⟨x₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
    obtain ⟨y₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
    obtain ⟨x₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
    obtain ⟨y₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
    obtain ⟨a, ha, b, hb, hy_eq⟩ := hbwd y₁ y₂
    refine ⟨a.1, b.1, ?_⟩
    have hlhs :
        f (f.symm ⟨Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⟩ *
          f.symm ⟨Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂⟩) =
        ⟨Multiplicative.ofAdd (c (y₁ + y₂) * (cinv y₁ * x₁ + cinv y₂ * x₂)),
          Multiplicative.ofAdd (y₁ + y₂)⟩ := by
      change f (⟨Multiplicative.ofAdd (cinv y₁ * x₁), Multiplicative.ofAdd y₁⟩ *
        ⟨Multiplicative.ofAdd (cinv y₂ * x₂), Multiplicative.ofAdd y₂⟩) = _
      rw [splitMetacyclic_mul_coords, hu₁_val, one_pow, one_mul]
      ext <;> simp [f, scaleEquiv]
    rw [hlhs, splitMetacyclic_pow_coords, splitMetacyclic_pow_coords, splitMetacyclic_mul_coords,
      hu₂_val, hy_eq]
    ext
    · simp only [toAdd_ofAdd]
      calc
        c (y₁ + y₂) * (cinv y₁ * x₁ + cinv y₂ * x₂)
            = (c (y₁ + y₂) * cinv y₁) * x₁ + (c (y₁ + y₂) * cinv y₂) * x₂ := by ring
        _ = powSum uVal y₁ a.1 * x₁ +
              (uVal ^ ((a.1 : ZMod (2 ^ 3)) * y₁).val * powSum uVal y₂ b.1) * x₂ := by
            rw [ha, hb]
        _ = powSum uVal y₁ a.1 * x₁ +
              uVal ^ ((a.1 : ZMod (2 ^ 3)) * y₁).val * (powSum uVal y₂ b.1 * x₂) := by ring
    · rfl

/-! ### 3. Explicit Scaling Data and Remark 3.11, Equation (3.18) -/

private def scale5 (y : ZMod (2 ^ 3)) : ZMod (2 ^ 5) :=
  match y.val with
  | 0 | 1 => 1 | 2 => 3 | 3 => 21 | 4 => 7 | 5 => 9 | 6 => 11 | _ => 29

private def scale5Inv (y : ZMod (2 ^ 3)) : ZMod (2 ^ 5) :=
  match y.val with
  | 0 | 1 => 1 | 2 => 11 | 3 => 29 | 4 => 23 | 5 => 25 | 6 => 3 | _ => 21

/-- For every $k \in \{1, 5, 9, 17\}$, the canonical semidirect-product model of $G(2, 5, 3, k)$
has subgroup lattice isomorphic to that of the abelian model $G(2, 5, 3, 1)$. -/
theorem splitMetacyclicGroup_253_subgroupLatticeIso_of_mem_1_5_9_17 {k : ℤ}
    (hk : k ∈ ({1, 5, 9, 17} : Finset ℤ)) :
    let hc₁ : ((1 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by decide
    let hcₖ : (k : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_1_5_9_17 hk
    let u₁ := splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₁
    let uₖ := splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hcₖ
    let hu₁ := splitPresentationUnit_pow Nat.prime_two (by decide : 1 ≤ 3) hc₁
    let huₖ := splitPresentationUnit_pow Nat.prime_two (by decide : 1 ≤ 3) hcₖ
    Nonempty (Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁) ≃o
      Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) uₖ huₖ)) := by
  intro hc₁ hcₖ u₁ uₖ hu₁ huₖ
  have hu₁_val : (u₁ : ZMod (2 ^ 5)) = 1 := by
    rw [val_splitPresentationUnit]; decide
  fin_cases hk
  · exact ⟨OrderIso.refl _⟩
  · have hu₅_val : (uₖ : ZMod (2 ^ 5)) = 5 := by
      rw [val_splitPresentationUnit]; decide
    exact subgroupLatticeIso_of_scaleData hu₁ huₖ hu₁_val hu₅_val
      scale5 scale5Inv (by decide) (by decide) (by decide)
  · have hu₉_val : (uₖ : ZMod (2 ^ 5)) = 9 := by
      rw [val_splitPresentationUnit]; decide
    exact subgroupLatticeIso_of_scaleData hu₁ huₖ hu₁_val hu₉_val
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_mul 1) (by decide) (by decide)
  · have hu₁₇_val : (uₖ : ZMod (2 ^ 5)) = 17 := by
      rw [val_splitPresentationUnit]; decide
    exact subgroupLatticeIso_of_scaleData hu₁ huₖ hu₁_val hu₁₇_val
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_mul 1) (by decide) (by decide)

/-- For all $k_1, k_2 \in \{1, 5, 9, 17\}$, the split metacyclic groups $G(2, 5, 3, k_1)$ and
$G(2, 5, 3, k_2)$ have isomorphic subgroup lattices. -/
theorem splitPresentation_2_5_3_subgroupLatticeIso_of_mem_1_5_9_17 :
    ∀ k₁ ∈ ({1, 5, 9, 17} : Finset ℤ),
      ∀ k₂ ∈ ({1, 5, 9, 17} : Finset ℤ),
        Nonempty (Subgroup (SplitMetacyclicPresentation 2 5 3 k₁) ≃o
          Subgroup (SplitMetacyclicPresentation 2 5 3 k₂)) := by
  intro k₁ hk₁ k₂ hk₂
  have hc₁ : (k₁ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_1_5_9_17 hk₁
  have hc₂ : (k₂ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_1_5_9_17 hk₂
  let e₁ := splitPresentationMulEquiv Nat.prime_two (by decide : 1 ≤ 3) hc₁
  let e₂ := splitPresentationMulEquiv Nat.prime_two (by decide : 1 ≤ 3) hc₂
  obtain ⟨Φ₁⟩ := splitMetacyclicGroup_253_subgroupLatticeIso_of_mem_1_5_9_17 hk₁
  obtain ⟨Φ₂⟩ := splitMetacyclicGroup_253_subgroupLatticeIso_of_mem_1_5_9_17 hk₂
  exact ⟨((e₁.mapSubgroup.trans Φ₁.symm).trans Φ₂).trans e₂.symm.mapSubgroup⟩

/-- Among the eight isomorphism representatives $\{1, 3, 5, 7, 9, 15, 17, 31\}$ of
$G(2, 5, 3, k)$, two groups have isomorphic subgroup lattices if and only if they belong to the
same class in the partition $\{1, 5, 9, 17\}$, $\{3\}$, $\{7\}$, $\{15\}$, $\{31\}$. -/
theorem splitPresentation_2_5_3_subgroupLattice_classes :
    ∀ k₁ ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ),
      ∀ k₂ ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ),
        Nonempty (Subgroup (SplitMetacyclicPresentation 2 5 3 k₁) ≃o
          Subgroup (SplitMetacyclicPresentation 2 5 3 k₂)) ↔
          (k₁ ∈ ({1, 5, 9, 17} : Finset ℤ) ∧ k₂ ∈ ({1, 5, 9, 17} : Finset ℤ)) ∨
            (k₁ = 3 ∧ k₂ = 3) ∨ (k₁ = 7 ∧ k₂ = 7) ∨
            (k₁ = 15 ∧ k₂ = 15) ∨ (k₁ = 31 ∧ k₂ = 31) := by
  intro k₁ hk₁ k₂ hk₂
  constructor
  · intro ⟨Φ⟩
    by_cases h1 : k₁ ∈ ({1, 5, 9, 17} : Finset ℤ) ∧ k₂ ∈ ({1, 5, 9, 17} : Finset ℤ)
    · exact Or.inl h1
    · by_cases h3 : k₁ = 3 ∧ k₂ = 3
      · exact Or.inr (Or.inl h3)
      · by_cases h7 : k₁ ∈ ({7, 15, 31} : Finset ℤ) ∧ k₂ ∈ ({7, 15, 31} : Finset ℤ)
        · obtain ⟨h7₁, h7₂⟩ := h7
          by_cases heq : k₁ = k₂
          · subst heq
            fin_cases h7₁
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact False.elim
              ((splitPresentation_2_5_3_not_subgroupLatticeIso_of_mem_7_15_31
                h7₁ h7₂ heq).false Φ)
        · have hdiff :
              ¬ ((k₁ ∈ ({1, 5, 9, 17} : Finset ℤ) ∧ k₂ ∈ ({1, 5, 9, 17} : Finset ℤ)) ∨
                (k₁ = 3 ∧ k₂ = 3) ∨
                (k₁ ∈ ({7, 15, 31} : Finset ℤ) ∧ k₂ ∈ ({7, 15, 31} : Finset ℤ))) := by
            rintro (h | h | h)
            · exact h1 h
            · exact h3 h
            · exact h7 h
          exact False.elim
            ((splitPresentation_2_5_3_not_subgroupLatticeIso_between_zeta_classes
              hk₁ hk₂ hdiff).false Φ)
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact splitPresentation_2_5_3_subgroupLatticeIso_of_mem_1_5_9_17 k₁ h1 k₂ h2
    · exact ⟨OrderIso.refl _⟩
    · exact ⟨OrderIso.refl _⟩
    · exact ⟨OrderIso.refl _⟩
    · exact ⟨OrderIso.refl _⟩

end Papers.arxiv_2512_24546
