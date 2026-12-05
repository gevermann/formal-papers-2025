module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Boris Khesin, Tanya Khovanova, "SET!
   From Groups to Games", arXiv:2507.11235 (v1), https://arxiv.org/abs/2507.11235v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11235.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Arithmetic-Progression Sets: Beaded Wires, OCTA Set, and A5SET

This module formalizes Section 3 (`sec:m2i`, Figure 2) and Section 4 (`sec:ap`, lines 255–329) of
Khesin and Khovanova, *SET! From Groups to Games* (`arXiv:2507.11235v1`), studying
product-to-identity and arithmetic-progression sets $b a^{-1} = c b^{-1}$ in non-abelian finite
groups.

## Main declarations

- Figure 2 (`sec:m2i`, lines 108–122): `beadedFourCard1`, `beadedFourCard2`, `beadedFourCard3`,
  `beadedFourCard4`, `beadedFourCards_isProdIdentityList`, `beadedFourCards_redDot_parity`.
- Figures 8–9 (`sec:ap`, lines 255–280): `isAPTriple_of_mul_step`,
  `isAPTriple_swap_first_two_iff`, `beadedCardA`, `beadedCardB`, `beadedCardA_sq`,
  `beadedCardA_inv`, `beadedCard_bab`, `beadedCard_isAPTriple`.
- Order-48 octahedral group presentations (`sec:ap`, lines 284–291): `card_wreathC2S3`,
  `card_octaDirectProduct`, `card_cubeOctaOrthogonalGroup`, `wreathC2S3MulEquivOctaDirect`,
  `wreathToOctaMatrix`, `wreathC2S3MulEquivCubeOctaOrthogonal`.
- Figure 10 (`sec:ap`, lines 293–322): `octaStep`, `octaCard1`, `octaCard2`, `octaCard3`,
  `orderOf_octaStep`, `octaCards_isAPTriple`, `cubeStep`, `cubeCard1`, `cubeCard2`, `cubeCard3`,
  `orderOf_cubeStep`, `cubeCards_isAPTriple`.
- Order distribution & collision probabilities (`sec:ap`, line 324): `octa_card_orderOf_1`,
  `octa_card_orderOf_2`, `octa_card_orderOf_3`, `octa_card_orderOf_4`, `octa_card_orderOf_6`,
  `octa_order2_pair_prob`, `octa_self_collision_pair_prob`.
- A5SET over $A_5$ (`sec:ap`, line 328): `card_a5set`, `a5set_nonabelian_ap_exists`.
-/

namespace Papers.arxiv_2507_11235

public section

/-- Scoped `Fintype` instance on $C_2 \wr S_3$ transported via `SemidirectProduct.equivProd`. -/
scoped instance instFintypeWreathC2S3 : Fintype WreathC2S3 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

open scoped Papers.arxiv_2507_11235 Matrix

/-! ### Torsor Invariance & Beaded-Wire Examples in $C_2 \wr S_3$ (`sec:m2i`, `sec:ap`) -/

/-- Any step $s \in G$ generates an arithmetic-progression triple $(g, s g, s^2 g)$ from any
starting card $g \in G$. -/
theorem isAPTriple_of_mul_step {G : Type*} [Group G] (s g : G) :
    IsAPTriple g (s * g) (s ^ 2 * g) := by
  rw [isAPTriple_iff, sq]
  group

/-- In any group, an arithmetic-progression triple $(a, b, c)$ remains an arithmetic-progression
triple under swapping the first two cards iff $(b a^{-1})^3 = 1$. -/
theorem isAPTriple_swap_first_two_iff {G : Type*} [Group G] {a b c : G} (h : IsAPTriple a b c) :
    IsAPTriple b a c ↔ (b * a⁻¹) ^ 3 = 1 := by
  rw [isAPTriple_iff] at h ⊢
  have hc : c = b * a⁻¹ * b := by
    calc
      c = c * b⁻¹ * b := by group
      _ = b * a⁻¹ * b := by rw [← h]
  subst hc
  have h1 : b * a⁻¹ * b * a⁻¹ = (b * a⁻¹) ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h1]
  constructor
  · intro hba
    calc
      (b * a⁻¹) ^ 3 = (b * a⁻¹) * (b * a⁻¹) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (b * a⁻¹) * (a * b⁻¹) := by rw [← hba]
      _ = 1 := by group
  · intro hcube
    apply mul_left_cancel (a := b * a⁻¹)
    calc
      (b * a⁻¹) * (a * b⁻¹) = 1 := by group
      _ = (b * a⁻¹) ^ 3 := hcube.symm
      _ = (b * a⁻¹) * (b * a⁻¹) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private theorem wreathC2S3_ext_iff (a b : WreathC2S3) :
    a = b ↔ (∀ i : Fin 3, a.left i = b.left i) ∧ (∀ i : Fin 3, a.right i = b.right i) := by
  rw [SemidirectProduct.ext_iff, funext_iff, Equiv.ext_iff]

/-- First beaded-wire card $a \in C_2 \wr S_3$ from Figure 8: top two wires cross with no beads. -/
def beadedCardA : WreathC2S3 :=
  ⟨1, Equiv.swap 0 1⟩

/-- Second beaded-wire card $b \in C_2 \wr S_3$ from Figure 8: 3-cycle $(0\,1\,2)$ with beads on
the first two output wires. -/
def beadedCardB : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 1, 0] i), Equiv.swap 0 1 * Equiv.swap 1 2⟩

/-- The card $a$ has order 2 in $C_2 \wr S_3$. -/
theorem beadedCardA_sq : beadedCardA ^ 2 = 1 := by
  rw [wreathC2S3_ext_iff]
  decide

/-- The card $a$ is its own inverse ($a^{-1} = a$). -/
theorem beadedCardA_inv : beadedCardA⁻¹ = beadedCardA :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using beadedCardA_sq)

/-- Computing $b a b$ in $C_2 \wr S_3$ yields the crossing of $a$ with beads on the first (`0`)
and third (`2`) wires (Figure 9). -/
theorem beadedCard_bab :
    beadedCardB * beadedCardA * beadedCardB =
      ⟨fun i ↦ Multiplicative.ofAdd (![1, 0, 1] i), Equiv.swap 0 1⟩ := by
  rw [wreathC2S3_ext_iff]
  decide

/-- The triple $(a, b, b a b)$ forms an arithmetic-progression set in $C_2 \wr S_3$. -/
theorem beadedCard_isAPTriple :
    IsAPTriple beadedCardA beadedCardB
      ⟨fun i ↦ Multiplicative.ofAdd (![1, 0, 1] i), Equiv.swap 0 1⟩ := by
  rw [isAPTriple_iff, beadedCardA_inv, ← beadedCard_bab]
  group

/-- First beaded-wire card in Figure 2: wire permutation `(0 2)` (odd, red dot) with beads on the
top two output wires (`0` and `1`). -/
def beadedFourCard1 : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 1, 0] i), Equiv.swap 0 2⟩

/-- Second beaded-wire card in Figure 2: wire permutation `(0 1)` (odd, red dot) with no beads. -/
def beadedFourCard2 : WreathC2S3 :=
  ⟨1, Equiv.swap 0 1⟩

/-- Third beaded-wire card in Figure 2: 3-cycle `(0 1 2)` (even, empty circle) with beads on the
top two output wires (`0` and `1`). -/
def beadedFourCard3 : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 1, 0] i), Equiv.swap 0 1 * Equiv.swap 1 2⟩

/-- Fourth beaded-wire card in Figure 2: identity wire permutation (even, empty circle) with beads
on the top and bottom output wires (`0` and `2`). -/
def beadedFourCard4 : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 0, 1] i), 1⟩

/-- The four beaded-wire cards in Figure 2 multiply to the identity in $C_2 \wr S_3$ under
right-to-left wire composition `[beadedFourCard4, beadedFourCard3, beadedFourCard2,
beadedFourCard1]`. -/
theorem beadedFourCards_isProdIdentityList :
    IsProdIdentityList [beadedFourCard4, beadedFourCard3, beadedFourCard2, beadedFourCard1] := by
  rw [isProdIdentityList_iff, wreathC2S3_ext_iff]
  decide

/-- The underlying wire permutations of the four cards in Figure 2 form a product-to-identity
list in $S_3$ containing $2$ odd permutations (red dots). -/
theorem beadedFourCards_redDot_parity :
    IsProdIdentityList
      [beadedFourCard4.right, beadedFourCard3.right,
        beadedFourCard2.right, beadedFourCard1.right] ∧
    [beadedFourCard4.right, beadedFourCard3.right,
      beadedFourCard2.right, beadedFourCard1.right].countP
        (fun σ ↦ Equiv.Perm.sign σ = -1) = 2 := by
  rw [isProdIdentityList_iff]
  decide

/-! ### Isomorphisms Among the Presentations of the Order-48 Octahedral Group -/

/-- The wreath product $C_2 \wr S_3$ has 48 elements. -/
theorem card_wreathC2S3 : Fintype.card WreathC2S3 = 48 := by
  rw [← Nat.card_eq_fintype_card, TauCeti.WreathProduct.card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, Fintype.card_fin]
  decide

/-- The direct product $C_2 \times S_4$ has 48 elements. -/
theorem card_octaDirectProduct : Fintype.card OctaDirectProduct = 48 := by
  rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, Fintype.card_perm,
    Fintype.card_fin]
  decide

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem vec3_eq_of_eval {u v : Fin 3 → ZMod 2}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

private def diagVec : Fin 4 → (Fin 3 → ZMod 2)
  | 0 => ![0, 0, 0]
  | 1 => ![0, 1, 1]
  | 2 => ![1, 0, 1]
  | 3 => ![1, 1, 0]

private def diagOfVec (w : Fin 3 → ZMod 2) : Fin 4 :=
  if w 0 + w 1 = 0 then
    if w 0 + w 2 = 0 then 0 else 3
  else
    if w 0 + w 2 = 0 then 2 else 1

private theorem diagOfVec_diagVec (k : Fin 4) : diagOfVec (diagVec k) = k := by
  fin_cases k <;> decide

private theorem diagOfVec_add_ones (w : Fin 3 → ZMod 2) :
    diagOfVec (fun i ↦ w i + 1) = diagOfVec w := by
  have hw : w = ![w 0, w 1, w 2] := vec3_eq_of_eval rfl rfl rfl
  rcases zmod2_cases (w 0) with h0 | h0 <;>
    rcases zmod2_cases (w 1) with h1 | h1 <;>
    rcases zmod2_cases (w 2) with h2 | h2 <;>
    · rw [hw, h0, h1, h2]; decide

private theorem vec_eq_diagVec_or_add_ones (w : Fin 3 → ZMod 2) :
    w = diagVec (diagOfVec w) ∨ w = fun i ↦ diagVec (diagOfVec w) i + 1 := by
  have hw : w = ![w 0, w 1, w 2] := vec3_eq_of_eval rfl rfl rfl
  rcases zmod2_cases (w 0) with h0 | h0 <;>
    rcases zmod2_cases (w 1) with h1 | h1 <;>
    rcases zmod2_cases (w 2) with h2 | h2 <;>
    · rw [hw, h0, h1, h2]; first | (left; decide) | (right; decide)

private abbrev cubeAct : WreathC2S3 →* Equiv.Perm (Fin 3 → ZMod 2) :=
  TauCeti.WreathProduct.productToPerm (Multiplicative (ZMod 2)) (Fin 3) (ZMod 2)

private theorem cubeAct_add_ones (x : WreathC2S3) (w : Fin 3 → ZMod 2) :
    cubeAct x (fun i ↦ w i + 1) = fun i ↦ cubeAct x w i + 1 := by
  ext i
  simp only [TauCeti.WreathProduct.productToPerm_apply]
  change Multiplicative.toAdd (x.left i) + (w (x.right⁻¹ i) + 1) =
    Multiplicative.toAdd (x.left i) + w (x.right⁻¹ i) + 1
  ring

private theorem diagOfVec_cubeAct (x : WreathC2S3) (w : Fin 3 → ZMod 2) :
    diagOfVec (cubeAct x w) = diagOfVec (cubeAct x (diagVec (diagOfVec w))) := by
  rcases vec_eq_diagVec_or_add_ones w with hw | hw
  · rw [← hw]
  · conv_lhs => rw [hw]
    rw [cubeAct_add_ones, diagOfVec_add_ones]

private def wreathDiagPerm (x : WreathC2S3) : Equiv.Perm (Fin 4) where
  toFun k := diagOfVec (cubeAct x (diagVec k))
  invFun k := diagOfVec (cubeAct x⁻¹ (diagVec k))
  left_inv k := by
    dsimp only
    rw [← diagOfVec_cubeAct, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply, diagOfVec_diagVec]
  right_inv k := by
    dsimp only
    rw [← diagOfVec_cubeAct, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply, diagOfVec_diagVec]

private def wreathDiagHom : WreathC2S3 →* Equiv.Perm (Fin 4) where
  toFun := wreathDiagPerm
  map_one' := by
    ext k
    simp [wreathDiagPerm, diagOfVec_diagVec]
  map_mul' x y := by
    ext k
    simp only [wreathDiagPerm, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, map_mul]
    rw [diagOfVec_cubeAct]

private def permParityZMod2 (σ : Equiv.Perm (Fin 3)) : ZMod 2 :=
  if Equiv.Perm.sign σ = 1 then 0 else 1

private theorem permParityZMod2_mul (σ τ : Equiv.Perm (Fin 3)) :
    permParityZMod2 (σ * τ) = permParityZMod2 σ + permParityZMod2 τ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
    simp only [permParityZMod2, map_mul, h1, h2] <;> decide

private theorem sum_perm_zmod2 (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → ZMod 2) :
    w (σ⁻¹ 0) + w (σ⁻¹ 1) + w (σ⁻¹ 2) = w 0 + w 1 + w 2 := by
  simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ⁻¹ w

private def wreathOrientHom : WreathC2S3 →* Multiplicative (ZMod 2) where
  toFun x :=
    Multiplicative.ofAdd
      (Multiplicative.toAdd (x.left 0) + Multiplicative.toAdd (x.left 1) +
        Multiplicative.toAdd (x.left 2) + permParityZMod2 x.right)
  map_one' := by simp [permParityZMod2]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, TauCeti.PermutationWreathProduct.mul_left,
      SemidirectProduct.mul_right, Equiv.Perm.smul_def, permParityZMod2_mul]
    have hsum := sum_perm_zmod2 x.right (fun i ↦ Multiplicative.toAdd (y.left i))
    linear_combination hsum

private def wreathToOctaDirectHom : WreathC2S3 →* OctaDirectProduct :=
  wreathOrientHom.prod wreathDiagHom

private theorem diagOfVec_eq_zero_iff (u : Fin 3 → ZMod 2) :
    diagOfVec u = 0 ↔ u = ![0, 0, 0] ∨ u = ![1, 1, 1] := by
  rcases vec_eq_diagVec_or_add_ones u with hu | hu
  · constructor
    · intro h0; rw [h0] at hu; exact Or.inl hu
    · rintro (rfl | rfl) <;> decide
  · constructor
    · intro h0; rw [h0] at hu; right; ext i; fin_cases i <;> simp [hu, diagVec]
    · rintro (rfl | rfl) <;> decide

private theorem perm_fix_of_diag_fix (σ : Equiv.Perm (Fin 3))
    (h1 : diagOfVec (fun i ↦ diagVec 1 (σ⁻¹ i)) = 1)
    (h2 : diagOfVec (fun i ↦ diagVec 2 (σ⁻¹ i)) = 2) : σ = 1 := by
  have hv : ∀ k : Fin 4, (fun i ↦ diagVec k (σ⁻¹ i)) =
      ![diagVec k (σ⁻¹ 0), diagVec k (σ⁻¹ 1), diagVec k (σ⁻¹ 2)] :=
    fun k ↦ vec3_eq_of_eval rfl rfl rfl
  rw [hv 1] at h1
  rw [hv 2] at h2
  rcases fin3_cases (σ⁻¹ 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ⁻¹ 1) with h1' | h1' | h1' <;>
    rcases fin3_cases (σ⁻¹ 2) with h2' | h2' | h2'
  all_goals
    try (rw [h0, h1', h2'] at h1; exact absurd h1 (by decide))
    try (rw [h0, h1', h2'] at h2; exact absurd h2 (by decide))
  have hinv : σ⁻¹ = 1 := by ext i; fin_cases i <;> simp [h0, h1', h2']
  exact inv_eq_one.mp hinv

private theorem wreathToOctaDirectHom_injective : Function.Injective wreathToOctaDirectHom := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : wreathOrientHom x = 1 := congrArg Prod.fst hx
  have h2 : wreathDiagHom x = 1 := congrArg Prod.snd hx
  set u : Fin 3 → ZMod 2 := fun i ↦ Multiplicative.toAdd (x.left i)
  have hcube_apply : ∀ (w : Fin 3 → ZMod 2) (i : Fin 3),
      cubeAct x w i = u i + w (x.right⁻¹ i) := by
    intro w i; simp [TauCeti.WreathProduct.productToPerm_apply, u]; rfl
  have hcube0 : cubeAct x 0 = u := by ext i; rw [hcube_apply, Pi.zero_apply, add_zero]
  have hd0 : diagOfVec u = 0 := by
    have h0 := DFunLike.congr_fun h2 0
    have hdv0 : diagVec 0 = 0 := by decide
    simpa [wreathDiagHom, wreathDiagPerm, hdv0, hcube0] using h0
  have hu : u = ![0, 0, 0] ∨ u = ![1, 1, 1] := (diagOfVec_eq_zero_iff u).mp hd0
  have hd_perm : ∀ w : Fin 3 → ZMod 2,
      diagOfVec (fun i ↦ w (x.right⁻¹ i)) = diagOfVec (cubeAct x w) := by
    intro w
    rcases hu with h0 | h1'
    · have hact : cubeAct x w = fun i ↦ w (x.right⁻¹ i) := by
        ext i; have hi : u i = 0 := by rw [h0]; fin_cases i <;> rfl
        rw [hcube_apply, hi, zero_add]
      rw [hact]
    · have hact : cubeAct x w = fun i ↦ w (x.right⁻¹ i) + 1 := by
        ext i; have hi : u i = 1 := by rw [h1']; fin_cases i <;> rfl
        rw [hcube_apply, hi, add_comm]
      rw [hact, diagOfVec_add_ones]
  have hd1 : diagOfVec (fun i ↦ diagVec 1 (x.right⁻¹ i)) = 1 := by
    rw [hd_perm]; exact DFunLike.congr_fun h2 1
  have hd2 : diagOfVec (fun i ↦ diagVec 2 (x.right⁻¹ i)) = 2 := by
    rw [hd_perm]; exact DFunLike.congr_fun h2 2
  have hσ : x.right = 1 := perm_fix_of_diag_fix x.right hd1 hd2
  have hor : u 0 + u 1 + u 2 = 0 := by
    simpa [wreathOrientHom, hσ, permParityZMod2, u] using congrArg Multiplicative.toAdd h1
  have hu0 : u = ![0, 0, 0] := by
    rcases hu with h0 | h1'
    · exact h0
    · rw [h1'] at hor; exact absurd hor (by decide)
  apply (wreathC2S3_ext_iff x 1).mpr
  refine ⟨fun i ↦ ?_, fun i ↦ by simp [hσ]⟩
  apply Multiplicative.toAdd.injective
  have hi : u i = 0 := by rw [hu0]; fin_cases i <;> rfl
  simpa [u] using hi

/-- Explicit group isomorphism $C_2 \wr S_3 \simeq^* C_2 \times S_4$ induced by the action of
cube symmetries on the 4 body diagonals paired with the orientation character. -/
noncomputable def wreathC2S3MulEquivOctaDirect : WreathC2S3 ≃* OctaDirectProduct :=
  MulEquiv.ofBijective wreathToOctaDirectHom
    ((Fintype.bijective_iff_injective_and_card wreathToOctaDirectHom).mpr
      ⟨wreathToOctaDirectHom_injective, by rw [card_wreathC2S3, card_octaDirectProduct]⟩)

private def signedPermMat (x : WreathC2S3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if x.right j = i then (-1 : ℤ) ^ (Multiplicative.toAdd (x.left i)).val else 0

private theorem zmod2_neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem signedPermMat_one : signedPermMat 1 = 1 := by
  ext i j
  by_cases hij : j = i
  · subst hij; simp [signedPermMat]
  · simp [signedPermMat, hij, Ne.symm hij]

private theorem signedPermMat_mul (x y : WreathC2S3) :
    signedPermMat (x * y) = signedPermMat x * signedPermMat y := by
  ext i k
  simp only [signedPermMat, Matrix.of_apply, TauCeti.PermutationWreathProduct.mul_left,
    SemidirectProduct.mul_right, Equiv.Perm.mul_apply, toAdd_mul,
    Equiv.Perm.smul_def, Equiv.Perm.inv_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x.right.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rw [zmod2_neg_one_pow_add]
    · exact absurd ((Equiv.eq_symm_apply x.right).mpr h1) h2
    · exact absurd ((Equiv.eq_symm_apply x.right).mp h2) h1
    · simp
  · intro j _ hj
    have hxj : x.right j ≠ i :=
      fun h ↦ hj (x.right.injective (h.trans (x.right.apply_symm_apply i).symm))
    simp [hxj]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem zmod2_neg_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private theorem signedPermMat_transpose (x : WreathC2S3) :
    (signedPermMat x)ᵀ = signedPermMat x⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, signedPermMat, Matrix.of_apply,
    TauCeti.PermutationWreathProduct.inv_left, SemidirectProduct.inv_right,
    Equiv.Perm.inv_def, Equiv.Perm.smul_def, toAdd_inv, zmod2_neg_self]
  split_ifs with h1 h2 h2
  · rw [h1]
  · exact absurd ((Equiv.eq_symm_apply x.right).mpr h1).symm h2
  · exact absurd ((Equiv.eq_symm_apply x.right).mp h2.symm) h1
  · rfl

private theorem star_int_mat (M : Matrix (Fin 3) (Fin 3) ℤ) : star M = Mᵀ := by
  ext i j
  rfl

private theorem signedPermMat_mem_orthogonalGroup (x : WreathC2S3) :
    signedPermMat x ∈ Matrix.orthogonalGroup (Fin 3) ℤ := by
  rw [Unitary.mem_iff, star_int_mat, signedPermMat_transpose, ← signedPermMat_mul,
    inv_mul_cancel, ← signedPermMat_mul, mul_inv_cancel, signedPermMat_one, and_self]

/-- Group homomorphism embedding $C_2 \wr S_3$ into the $3 \times 3$ integer orthogonal group as
signed permutation matrices. -/
def wreathToOctaMatrix : WreathC2S3 →* CubeOctaOrthogonalGroup where
  toFun x := ⟨signedPermMat x, signedPermMat_mem_orthogonalGroup x⟩
  map_one' := Subtype.ext signedPermMat_one
  map_mul' x y := Subtype.ext (signedPermMat_mul x y)

private theorem int_sq_sum_three_eq_one {a b c : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0 ∨
    a = 0 ∧ (b = 1 ∨ b = -1) ∧ c = 0 ∨
    a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1) := by
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  have hb1 : -1 ≤ b := by nlinarith
  have hb2 : b ≤ 1 := by nlinarith
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

private def orthoColRow (M : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) : Fin 3 :=
  if M 0 j ≠ 0 then 0 else if M 1 j ≠ 0 then 1 else 2

private theorem ortho_col_sq_sum (U : CubeOctaOrthogonalGroup) (j : Fin 3) :
    U.1 0 j ^ 2 + U.1 1 j ^ 2 + U.1 2 j ^ 2 = 1 := by
  have horth : U.1ᵀ * U.1 = 1 := by
    have h := (Unitary.mem_iff.mp U.2).1; rwa [star_int_mat] at h
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun horth j) j

private theorem ortho_row_sq_sum (U : CubeOctaOrthogonalGroup) (i : Fin 3) :
    U.1 i 0 ^ 2 + U.1 i 1 ^ 2 + U.1 i 2 ^ 2 = 1 := by
  have horth : U.1 * U.1ᵀ = 1 := by
    have h := (Unitary.mem_iff.mp U.2).2; rwa [star_int_mat] at h
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun horth i) i

private theorem orthoColRow_spec (U : CubeOctaOrthogonalGroup) (j : Fin 3) :
    (U.1 (orthoColRow U.1 j) j = 1 ∨ U.1 (orthoColRow U.1 j) j = -1) ∧
      ∀ i : Fin 3, i ≠ orthoColRow U.1 j → U.1 i j = 0 := by
  have hne : ∀ x : ℤ, x = 1 ∨ x = -1 → x ≠ 0 := by rintro x (rfl | rfl) <;> decide
  rcases int_sq_sum_three_eq_one (ortho_col_sq_sum U j) with
    ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have hrow : orthoColRow U.1 j = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (hne _ ha) h
    exact ⟨hrow ▸ ha, fun i hi ↦ by fin_cases i <;> simp_all⟩
  · have hrow : orthoColRow U.1 j = 1 := by simp [orthoColRow, ha, hne _ hb]
    exact ⟨hrow ▸ hb, fun i hi ↦ by fin_cases i <;> simp_all⟩
  · have hrow : orthoColRow U.1 j = 2 := by simp [orthoColRow, ha, hb]
    exact ⟨hrow ▸ hc, fun i hi ↦ by fin_cases i <;> simp_all⟩

private theorem orthoColRow_injective (U : CubeOctaOrthogonalGroup) :
    Function.Injective (orthoColRow U.1) := by
  intro j₁ j₂ hj
  have h1 := (orthoColRow_spec U j₁).1
  have h2 := (orthoColRow_spec U j₂).1
  rw [hj] at h1
  set r := orthoColRow U.1 j₂
  rcases int_sq_sum_three_eq_one (ortho_row_sq_sum U r) with
    ⟨_, hr1, hr2⟩ | ⟨hr0, _, hr2⟩ | ⟨hr0, hr1, _⟩ <;>
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

private noncomputable def orthoColPerm (U : CubeOctaOrthogonalGroup) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (orthoColRow U.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨orthoColRow_injective U, rfl⟩)

private noncomputable def octaMatrixToWreath (U : CubeOctaOrthogonalGroup) : WreathC2S3 :=
  let σ := orthoColPerm U
  ⟨fun i ↦ Multiplicative.ofAdd (if U.1 i (σ.symm i) = 1 then 0 else 1), σ⟩

private theorem octaMatrixToWreath_right_inv (U : CubeOctaOrthogonalGroup) :
    wreathToOctaMatrix (octaMatrixToWreath U) = U := by
  apply Subtype.ext
  ext i j
  simp only [wreathToOctaMatrix, octaMatrixToWreath, MonoidHom.coe_mk, OneHom.coe_mk,
    signedPermMat, Matrix.of_apply, toAdd_ofAdd]
  split_ifs with hσ h1
  · have hcol : (orthoColPerm U) j = i := hσ
    rw [← hσ, Equiv.symm_apply_apply] at h1
    rw [hcol] at h1
    rw [h1]
    decide
  · have hspec := (orthoColRow_spec U j).1
    have hcol : (orthoColPerm U) j = i := hσ
    have hcol' : orthoColRow U.1 j = i := hσ
    rw [← hσ, Equiv.symm_apply_apply] at h1
    rw [hcol] at h1
    rw [hcol'] at hspec
    rcases hspec with hpos | hneg
    · exact absurd hpos h1
    · rw [hneg]; decide
  · exact ((orthoColRow_spec U j).2 i (fun h ↦ hσ h.symm)).symm

private theorem octaMatrixToWreath_left_inv (x : WreathC2S3) :
    octaMatrixToWreath (wreathToOctaMatrix x) = x := by
  have hcol : orthoColPerm (wreathToOctaMatrix x) = x.right := by
    apply Equiv.ext
    intro j
    by_contra hne
    have h0 := (orthoColRow_spec (wreathToOctaMatrix x) j).2 (x.right j) (fun h ↦ hne h.symm)
    simp only [wreathToOctaMatrix, MonoidHom.coe_mk, OneHom.coe_mk, signedPermMat,
      Matrix.of_apply, ↓reduceIte] at h0
    rcases zmod2_cases (Multiplicative.toAdd (x.left (x.right j))) with h | h <;>
      simp [h] at h0
  apply (wreathC2S3_ext_iff _ _).mpr
  refine ⟨fun i ↦ ?_, fun j ↦ by simp [octaMatrixToWreath, hcol]⟩
  simp only [octaMatrixToWreath, hcol]
  have hentry : (wreathToOctaMatrix x).1 i (x.right.symm i) =
      (-1 : ℤ) ^ (Multiplicative.toAdd (x.left i)).val := by
    simp [wreathToOctaMatrix, signedPermMat]
  rw [hentry]
  apply Multiplicative.toAdd.injective
  rcases zmod2_cases (Multiplicative.toAdd (x.left i)) with h | h <;>
    · simp only [h]; decide

/-- Explicit group isomorphism $C_2 \wr S_3 \simeq^* O_3(\mathbb{Z})$ between the beaded-wire
wreath product and the $3 \times 3$ integer orthogonal group of the cube and regular
octahedron. -/
noncomputable def wreathC2S3MulEquivCubeOctaOrthogonal : WreathC2S3 ≃* CubeOctaOrthogonalGroup where
  toFun := wreathToOctaMatrix
  invFun := octaMatrixToWreath
  left_inv := octaMatrixToWreath_left_inv
  right_inv := octaMatrixToWreath_right_inv
  map_mul' := wreathToOctaMatrix.map_mul

/-- Scoped `Fintype` instance on $O_3(\mathbb{Z})$ transported from $C_2 \wr S_3$. -/
noncomputable scoped instance instFintypeCubeOctaOrthogonalGroup :
    Fintype CubeOctaOrthogonalGroup :=
  Fintype.ofEquiv WreathC2S3 wreathC2S3MulEquivCubeOctaOrthogonal.toEquiv

/-- The $3 \times 3$ integer orthogonal group of cube and octahedron symmetries has order 48. -/
theorem card_cubeOctaOrthogonalGroup : Fintype.card CubeOctaOrthogonalGroup = 48 := by
  rw [Fintype.card_congr wreathC2S3MulEquivCubeOctaOrthogonal.toEquiv.symm, card_wreathC2S3]

/-! ### Concrete OCTA Set Example (Figure 10) -/

private theorem orderOf_eq_four_of_pow {G : Type*} [Group G] {x : G}
    (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) (h1 : x ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf x := (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩).orderOf_pos
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd (orderOf_eq_one_iff.mp h) h1
  · have hp := pow_orderOf_eq_one x; rw [h] at hp; exact absurd hp h2
  · exact absurd hdvd (by decide)
  · rfl

/-- Step element $(1, (0\,1\,2\,3)) \in C_2 \times S_4$ of order 4 for Figure 10. -/
def octaStep : OctaDirectProduct :=
  (1, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)

/-- First OCTA Set card in $C_2 \times S_4$ (Figure 10). -/
def octaCard1 : OctaDirectProduct :=
  (1, 1)

/-- Second OCTA Set card in $C_2 \times S_4$ (Figure 10). -/
def octaCard2 : OctaDirectProduct :=
  (1, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)

/-- Third OCTA Set card in $C_2 \times S_4$ (Figure 10). -/
def octaCard3 : OctaDirectProduct :=
  (1, (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) ^ 2)

/-- The OCTA Set step `(1, (0 1 2 3))` has order 4. -/
theorem orderOf_octaStep : orderOf octaStep = 4 :=
  orderOf_eq_four_of_pow (by decide) (by decide) (by decide)

/-- The three cards in Figure 10 form an arithmetic-progression set in $C_2 \times S_4$. -/
theorem octaCards_isAPTriple : IsAPTriple octaCard1 octaCard2 octaCard3 := by
  rw [isAPTriple_iff]
  decide

/-- Dual cube step element in $C_2 \wr S_3$ of order 4 for Figure 10: swaps left and right
faces (`1` and `2`) while toggling hollowness on the right face (`2`). -/
def cubeStep : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![0, 0, 1] i), Equiv.swap 1 2⟩

/-- First cube card in $C_2 \wr S_3$ (Figure 10): green top hollow, blue left solid, red right
hollow. -/
def cubeCard1 : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 0, 1] i), 1⟩

/-- Second cube card in $C_2 \wr S_3$ (Figure 10): green top hollow, red left hollow, blue right
hollow. -/
def cubeCard2 : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 1, 1] i), Equiv.swap 1 2⟩

/-- Third cube card in $C_2 \wr S_3$ (Figure 10): green top hollow, blue left hollow, red right
solid. -/
def cubeCard3 : WreathC2S3 :=
  ⟨fun i ↦ Multiplicative.ofAdd (![1, 1, 0] i), 1⟩

/-- The cube rotation step in $C_2 \wr S_3$ has order 4. -/
theorem orderOf_cubeStep : orderOf cubeStep = 4 :=
  orderOf_eq_four_of_pow
    (by rw [wreathC2S3_ext_iff]; decide)
    (by rw [ne_eq, wreathC2S3_ext_iff]; decide)
    (by rw [ne_eq, wreathC2S3_ext_iff]; decide)

/-- The three cube cards in Figure 10 form an arithmetic-progression set in $C_2 \wr S_3$. -/
theorem cubeCards_isAPTriple : IsAPTriple cubeCard1 cubeCard2 cubeCard3 := by
  have h2 : cubeCard2 = cubeStep * cubeCard1 := by rw [wreathC2S3_ext_iff]; decide
  have h3 : cubeCard3 = cubeStep ^ 2 * cubeCard1 := by rw [wreathC2S3_ext_iff]; decide
  rw [h2, h3]
  exact isAPTriple_of_mul_step cubeStep cubeCard1

/-! ### Exact Element Order Distribution & Collision Probabilities (`sec:ap`, line 324) -/

private def octaOrder (g : OctaDirectProduct) : ℕ :=
  if g = 1 then 1
  else if g ^ 2 = 1 then 2
  else if g ^ 3 = 1 then 3
  else if g ^ 4 = 1 then 4
  else 6

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem perm_fin4_pow_four_or_six (σ : Equiv.Perm (Fin 4)) : σ ^ 4 = 1 ∨ σ ^ 6 = 1 := by
  rcases fin4_cases (σ 0) with h0 | h0 | h0 | h0 <;>
    rcases fin4_cases (σ 1) with h1 | h1 | h1 | h1 <;>
    rcases fin4_cases (σ 2) with h2 | h2 | h2 | h2 <;>
    rcases fin4_cases (σ 3) with h3 | h3 | h3 | h3
  all_goals
    first
    | exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    | exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
    | exact absurd (σ.injective (h0.trans h3.symm)) (by decide)
    | exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
    | exact absurd (σ.injective (h1.trans h3.symm)) (by decide)
    | exact absurd (σ.injective (h2.trans h3.symm)) (by decide)
    | (left; ext i; fin_cases i <;>
        simp [pow_succ, pow_zero, Equiv.Perm.mul_apply, h0, h1, h2, h3]; done)
    | (right; ext i; fin_cases i <;>
        simp [pow_succ, pow_zero, Equiv.Perm.mul_apply, h0, h1, h2, h3])

private theorem octa_pow_four_or_six (g : OctaDirectProduct) : g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  rcases g with ⟨ε, σ⟩
  have hε : ε ^ 2 = 1 := by fin_cases ε <;> rfl
  rcases perm_fin4_pow_four_or_six σ with h4 | h6
  · left; refine Prod.ext ?_ h4; calc ε ^ 4 = (ε ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [hε, one_pow]
  · right; refine Prod.ext ?_ h6; calc ε ^ 6 = (ε ^ 2) ^ 3 := by rw [← pow_mul]
      _ = 1 := by rw [hε, one_pow]

private theorem orderOf_eq_octaOrder (g : OctaDirectProduct) : orderOf g = octaOrder g := by
  have hmem : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 ∨ orderOf g = 6 := by
    rcases octa_pow_four_or_six g with h4 | h6
    · have hd := orderOf_dvd_of_pow_eq_one h4
      have hpos : 0 < orderOf g := (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩).orderOf_pos
      have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hd
      interval_cases h : orderOf g <;> simp_all
    · have hd := orderOf_dvd_of_pow_eq_one h6
      have hpos : 0 < orderOf g := (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, h6⟩).orderOf_pos
      have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hd
      interval_cases h : orderOf g <;> simp_all
  dsimp only [octaOrder]
  split_ifs with h1 h2 h3 h4
  · exact orderOf_eq_one_iff.mpr h1
  · have hne : orderOf g ≠ 1 := fun ho ↦ h1 (orderOf_eq_one_iff.mp ho)
    have hd := orderOf_dvd_of_pow_eq_one h2
    rcases hmem with h | h | h | h | h <;> simp_all
  · have hne1 : orderOf g ≠ 1 := fun ho ↦ h1 (orderOf_eq_one_iff.mp ho)
    have hne2 : orderOf g ≠ 2 := fun ho ↦ h2 (by have hp := pow_orderOf_eq_one g; rwa [ho] at hp)
    have hd := orderOf_dvd_of_pow_eq_one h3
    rcases hmem with h | h | h | h | h <;> simp_all
  · have hne1 : orderOf g ≠ 1 := fun ho ↦ h1 (orderOf_eq_one_iff.mp ho)
    have hne2 : orderOf g ≠ 2 := fun ho ↦ h2 (by have hp := pow_orderOf_eq_one g; rwa [ho] at hp)
    have hne3 : orderOf g ≠ 3 := fun ho ↦ h3 (by have hp := pow_orderOf_eq_one g; rwa [ho] at hp)
    have hd := orderOf_dvd_of_pow_eq_one h4
    rcases hmem with h | h | h | h | h <;> simp_all
  · have hne1 : orderOf g ≠ 1 := fun ho ↦ h1 (orderOf_eq_one_iff.mp ho)
    have hne2 : orderOf g ≠ 2 := fun ho ↦ h2 (by have hp := pow_orderOf_eq_one g; rwa [ho] at hp)
    have hne3 : orderOf g ≠ 3 := fun ho ↦ h3 (by have hp := pow_orderOf_eq_one g; rwa [ho] at hp)
    have hne4 : orderOf g ≠ 4 := fun ho ↦ h4 (by have hp := pow_orderOf_eq_one g; rwa [ho] at hp)
    rcases hmem with h | h | h | h | h <;> simp_all

/-- There is 1 element of order 1 in the octahedral group. -/
theorem octa_card_orderOf_1 :
    (Finset.univ.filter (fun g : OctaDirectProduct ↦ orderOf g = 1)).card = 1 := by
  simp_rw [orderOf_eq_octaOrder]
  decide

/-- There are 19 elements of order 2 in the octahedral group. -/
theorem octa_card_orderOf_2 :
    (Finset.univ.filter (fun g : OctaDirectProduct ↦ orderOf g = 2)).card = 19 := by
  simp_rw [orderOf_eq_octaOrder]
  decide

/-- There are 8 elements of order 3 in the octahedral group. -/
theorem octa_card_orderOf_3 :
    (Finset.univ.filter (fun g : OctaDirectProduct ↦ orderOf g = 3)).card = 8 := by
  simp_rw [orderOf_eq_octaOrder]
  decide

/-- There are 12 elements of order 4 in the octahedral group. -/
theorem octa_card_orderOf_4 :
    (Finset.univ.filter (fun g : OctaDirectProduct ↦ orderOf g = 4)).card = 12 := by
  simp_rw [orderOf_eq_octaOrder]
  decide

/-- There are 8 elements of order 6 in the octahedral group. -/
theorem octa_card_orderOf_6 :
    (Finset.univ.filter (fun g : OctaDirectProduct ↦ orderOf g = 6)).card = 8 := by
  simp_rw [orderOf_eq_octaOrder]
  decide

private def shearEquiv (G : Type*) [Group G] : G × G ≃ G × G where
  toFun p := (p.1, p.2 * p.1⁻¹)
  invFun q := (q.1, q.2 * q.1)
  left_inv p := by simp
  right_inv q := by simp

private theorem card_filter_ratio_eq {G : Type*} [Group G] [Fintype G]
    (P : G → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun p : G × G ↦ P (p.2 * p.1⁻¹))).card =
      Fintype.card G * (Finset.univ.filter P).card := by
  classical
  have hbij : (Finset.univ.filter (fun p : G × G ↦ P (p.2 * p.1⁻¹))).card =
      (Finset.univ.filter (fun q : G × G ↦ P q.2)).card :=
    Finset.card_bij (fun p _ ↦ shearEquiv G p)
      (fun p hp ↦ by simpa [shearEquiv] using hp)
      (fun _ _ _ _ h ↦ (shearEquiv G).injective h)
      (fun q hq ↦ ⟨(shearEquiv G).symm q, by simpa [shearEquiv] using hq,
        (shearEquiv G).apply_symm_apply q⟩)
  have hprod : Finset.univ.filter (fun q : G × G ↦ P q.2) =
      (Finset.univ : Finset G) ×ˢ (Finset.univ.filter P) := by ext q; simp
  rw [hbij, hprod, Finset.card_product, Finset.card_univ]

/-- The probability that an ordered pair $(a, b)$ in OCTA Set has step $b a^{-1}$ of order 2 is
$19/48$. -/
theorem octa_order2_pair_prob :
    ((Finset.univ.filter (fun p : OctaDirectProduct × OctaDirectProduct ↦
        orderOf (p.2 * p.1⁻¹) = 2)).card : ℚ) /
      (Fintype.card (OctaDirectProduct × OctaDirectProduct) : ℚ) = 19 / 48 := by
  classical
  rw [card_filter_ratio_eq (fun d : OctaDirectProduct ↦ orderOf d = 2)]
  have hcard : Fintype.card OctaDirectProduct = 48 := card_octaDirectProduct
  have hcard2 : Fintype.card (OctaDirectProduct × OctaDirectProduct) = 48 * 48 := by
    rw [Fintype.card_prod, hcard]
  have h19 : (Finset.univ.filter (fun d : OctaDirectProduct ↦ orderOf d = 2)).card = 19 := by
    convert octa_card_orderOf_2
  rw [hcard, hcard2, h19]
  norm_num

private theorem self_collision_iff_orderOf_le_two {G : Type*} [Group G] (d : G) :
    d ^ 2 = 1 ↔ orderOf d = 1 ∨ orderOf d = 2 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hdvd
    have hle : orderOf d ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf d
    · simp at hdvd
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h) <;> simp [h]

/-- The probability that an ordered pair $(a, b)$ in OCTA Set has completion $c = b a^{-1} b = a$
is $(1 + 19)/48 = 5/12$. -/
theorem octa_self_collision_pair_prob :
    ((Finset.univ.filter (fun p : OctaDirectProduct × OctaDirectProduct ↦
        p.2 * p.1⁻¹ * p.2 = p.1)).card : ℚ) /
      (Fintype.card (OctaDirectProduct × OctaDirectProduct) : ℚ) = 5 / 12 := by
  classical
  have heq : ∀ p : OctaDirectProduct × OctaDirectProduct,
      p.2 * p.1⁻¹ * p.2 = p.1 ↔ (p.2 * p.1⁻¹) ^ 2 = 1 := by
    intro p
    constructor
    · intro h
      calc
        (p.2 * p.1⁻¹) ^ 2 = (p.2 * p.1⁻¹ * p.2) * p.1⁻¹ := by simp only [sq, mul_assoc]
        _ = p.1 * p.1⁻¹ := by rw [h]
        _ = 1 := mul_inv_cancel p.1
    · intro h
      calc
        p.2 * p.1⁻¹ * p.2 = (p.2 * p.1⁻¹) ^ 2 * p.1 := by rw [sq]; group
        _ = p.1 := by rw [h, one_mul]
  simp_rw [heq, self_collision_iff_orderOf_le_two]
  rw [card_filter_ratio_eq (fun d : OctaDirectProduct ↦ orderOf d = 1 ∨ orderOf d = 2)]
  have hcard : Fintype.card OctaDirectProduct = 48 := card_octaDirectProduct
  have hcard2 : Fintype.card (OctaDirectProduct × OctaDirectProduct) = 48 * 48 := by
    rw [Fintype.card_prod, hcard]
  have hunion : (Finset.univ.filter (fun d : OctaDirectProduct ↦
      orderOf d = 1 ∨ orderOf d = 2)).card = 20 := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    have h1 : (Finset.univ.filter (fun d : OctaDirectProduct ↦ orderOf d = 1)).card = 1 := by
      convert octa_card_orderOf_1
    have h2 : (Finset.univ.filter (fun d : OctaDirectProduct ↦ orderOf d = 2)).card = 19 := by
      convert octa_card_orderOf_2
    omega
  rw [hcard, hcard2, hunion]
  norm_num

/-! ### A5SET over the Alternating Group $A_5$ (`sec:ap`, line 328) -/

/-- The alternating group $A_5$ underlying A5SET has 60 elements. -/
theorem card_a5set : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have h := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  have hf : Nat.factorial 5 = 120 := by decide
  omega

/-- Because $A_5$ is non-abelian, an arithmetic-progression triple $(a, b, c)$ of distinct cards
in A5SET does not in general remain an arithmetic-progression triple when $(a, b)$ are swapped. -/
theorem a5set_nonabelian_ap_exists :
    ∃ a b c : alternatingGroup (Fin 5),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ IsAPTriple a b c ∧ ¬ IsAPTriple b a c := by
  let s : alternatingGroup (Fin 5) :=
    ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2)⟩
  refine ⟨1, s, s ^ 2, ?_, ?_, ?_, by simpa using isAPTriple_of_mul_step s 1, ?_⟩
  · intro h; exact absurd (congrArg (fun g : alternatingGroup (Fin 5) ↦ g.1 0) h) (by decide)
  · intro h; exact absurd (congrArg (fun g : alternatingGroup (Fin 5) ↦ g.1 0) h) (by decide)
  · intro h; exact absurd (congrArg (fun g : alternatingGroup (Fin 5) ↦ g.1 0) h) (by decide)
  · intro hba; rw [isAPTriple_iff] at hba
    exact absurd (congrArg (fun g : alternatingGroup (Fin 5) ↦ g.1 0) hba) (by decide)

end

end Papers.arxiv_2507_11235
