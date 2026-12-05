module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coset.DoubleCoset.Commensurable
public import PaperLib.GroupTheory.Coset.DoubleCoset.Involution
public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.GroupTheory.DoubleCoset.Map

import Mathlib.GroupTheory.Perm.Fin

/-!
# Canonical Abelian Sylow $p$-Subgroups of $S_{pk}$ and Double-Coset Actions

This module constructs the canonical abelian Sylow $p$-subgroup
$H = \langle \eta_1, \dots, \eta_k \rangle \le S_{pk}$ (`sylowBlockSubgroup`), identifies it
with $(\mathbb{Z}/p\mathbb{Z})^k$ and packages it as a `Sylow p (Equiv.Perm (Fin (p * k)))` when
$p$ is prime and $k < p$, and develops the $H \times H$ double-coset action
$\sigma \mapsto h \sigma g^{-1}$, stabilizer identification $H \cap \sigma^{-1} H \sigma$, and
Sylow conjugation transfer.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `blockEquiv`, `finZModEquiv`, `blockPermHom`, `blockCycle`, `sylowBlockSubgroup`,
  `blockShiftHom`, `sylowBlockMulEquiv`, `card_sylowBlockSubgroup`, `sylowBlock`.
* `doubleCosetAction`, `orbit_doubleCosetAction`, `orbitRelQuotientEquivDoubleCoset`,
  `stabilizerEquivInterConj`, `card_doubleCoset_mul_card_inter_conj`, `card_doubleCoset_conj`,
  `conjDoubleCosetQuotientEquiv`, `card_quotToDoubleCoset_conj`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{eq:H-def}`, `\label{eq:H-form}`: `sylowBlockSubgroup`, `sylowBlockMulEquiv`,
  `sylowBlock`.
* `\label{eq:equiv}`: `stabilizer_doubleCosetAction_iff`, `stabilizerEquivInterConj`.
* Section 2.2 orbit-stabilizer double-coset identity: `card_doubleCoset_mul_card_inter_conj`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Block decomposition and the canonical Sylow `p`-subgroup of `S_{pk}` -/

section Blocks

variable (p k : ℕ)

/-- Canonical block-coordinate bijection `Fin k × Fin p ≃ Fin (p * k)` partitioning `Fin (p * k)`
into `k` contiguous blocks of size `p`. -/
def blockEquiv : Fin k × Fin p ≃ Fin (p * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k p))

theorem blockEquiv_def :
    blockEquiv p k = finProdFinEquiv.trans (finCongr (Nat.mul_comm k p)) := rfl

theorem blockEquiv_apply (x : Fin k × Fin p) :
    blockEquiv p k x = finCongr (Nat.mul_comm k p) (finProdFinEquiv x) := rfl

theorem blockEquiv_symm_apply (i : Fin (p * k)) :
    (blockEquiv p k).symm i = finProdFinEquiv.symm (finCongr (Nat.mul_comm p k) i) := rfl

/-- Diamond-free bijection `Fin p ≃ ZMod p` for `NeZero p`, avoiding local `Fin.CommRing`
instances. -/
def finZModEquiv [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

theorem finZModEquiv_def [NeZero p] :
    finZModEquiv p =
      { toFun := fun i ↦ (i.val : ZMod p)
        invFun := fun z ↦ ⟨z.val, z.val_lt⟩
        left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        right_inv := fun z ↦ ZMod.natCast_zmod_val z } := rfl

theorem finZModEquiv_apply [NeZero p] (i : Fin p) :
    finZModEquiv p i = (i.val : ZMod p) := rfl

@[simp, grind =]
theorem val_finZModEquiv_symm [NeZero p] (z : ZMod p) :
    ((finZModEquiv p).symm z).val = z.val := rfl

@[simp]
theorem finZModEquiv_zero [NeZero p] :
    finZModEquiv p (0 : Fin p) = 0 := by
  simp [finZModEquiv_apply]

theorem finZModEquiv_finRotate [NeZero p] (i : Fin p) :
    finZModEquiv p (finRotate p i) = finZModEquiv p i + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne p)
  rcases m with _ | m
  · exact @Subsingleton.elim (ZMod (0 + 1)) (inferInstanceAs (Subsingleton (Fin 1))) _ _
  · rw [finZModEquiv_apply, finZModEquiv_apply, finRotate_apply, Fin.val_add, Fin.val_one,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- Block-diagonal permutation homomorphism embedding `(Fin k → Equiv.Perm (Fin p))` into
`Equiv.Perm (Fin (p * k))` by acting within each `p`-block independently. -/
def blockPermHom : (Fin k → Equiv.Perm (Fin p)) →* Equiv.Perm (Fin (p * k)) where
  toFun f :=
    Equiv.permCongr (blockEquiv p k)
      ({ toFun := fun x ↦ (x.1, f x.1 x.2)
         invFun := fun x ↦ (x.1, (f x.1)⁻¹ x.2)
         left_inv := fun ⟨_, _⟩ ↦ by simp
         right_inv := fun ⟨_, _⟩ ↦ by simp } : Equiv.Perm (Fin k × Fin p))
  map_one' := by
    ext x
    obtain ⟨⟨j, i⟩, rfl⟩ := (blockEquiv p k).surjective x
    simp [Equiv.permCongr_apply]
  map_mul' f g := by
    ext x
    obtain ⟨⟨j, i⟩, rfl⟩ := (blockEquiv p k).surjective x
    simp [Equiv.permCongr_apply]

theorem blockPermHom_def (f : Fin k → Equiv.Perm (Fin p)) :
    blockPermHom p k f =
      Equiv.permCongr (blockEquiv p k)
        ({ toFun := fun x ↦ (x.1, f x.1 x.2)
           invFun := fun x ↦ (x.1, (f x.1)⁻¹ x.2)
           left_inv := fun ⟨_, _⟩ ↦ by simp
           right_inv := fun ⟨_, _⟩ ↦ by simp } : Equiv.Perm (Fin k × Fin p)) := rfl

@[simp, grind =]
theorem blockPermHom_apply_blockEquiv (f : Fin k → Equiv.Perm (Fin p)) (j : Fin k) (i : Fin p) :
    blockPermHom p k f (blockEquiv p k (j, i)) = blockEquiv p k (j, f j i) := by
  simp [blockPermHom_def, Equiv.permCongr_apply]

/-- `blockPermHom p k` is injective. -/
theorem blockPermHom_injective : Function.Injective (blockPermHom p k) := by
  intro f g hfg
  ext j i
  have h := Equiv.congr_fun hfg (blockEquiv p k (j, i))
  simp only [blockPermHom_apply_blockEquiv] at h
  exact congrArg (fun x ↦ (x.2 : ℕ)) ((blockEquiv p k).injective h)

/-- The cyclic permutation rotating the `j`-th `p`-block by one step and fixing all others. -/
def blockCycle (j : Fin k) : Equiv.Perm (Fin (p * k)) :=
  blockPermHom p k (Pi.mulSingle j (finRotate p))

theorem blockCycle_def (j : Fin k) :
    blockCycle p k j = blockPermHom p k (Pi.mulSingle j (finRotate p)) := rfl

@[simp, grind =]
theorem blockCycle_apply_same (j : Fin k) (i : Fin p) :
    blockCycle p k j (blockEquiv p k (j, i)) = blockEquiv p k (j, finRotate p i) := by
  simp [blockCycle_def]

@[simp, grind =]
theorem blockCycle_apply_ne {j b : Fin k} (hjb : b ≠ j) (i : Fin p) :
    blockCycle p k j (blockEquiv p k (b, i)) = blockEquiv p k (b, i) := by
  simp [blockCycle_def, hjb]

/-- The block cycles `blockCycle p k j₁` and `blockCycle p k j₂` commute for all `j₁, j₂`. -/
theorem blockCycle_commute (j₁ j₂ : Fin k) :
    Commute (blockCycle p k j₁) (blockCycle p k j₂) := by
  ext x
  obtain ⟨⟨b, i⟩, rfl⟩ := (blockEquiv p k).surjective x
  by_cases h1 : b = j₁ <;> by_cases h2 : b = j₂
  · subst h1; subst h2; rfl
  · subst h1
    simp [Equiv.Perm.mul_apply, h2]
  · subst h2
    simp [Equiv.Perm.mul_apply, h1]
  · simp [Equiv.Perm.mul_apply, h1, h2]

/-- Canonical abelian Sylow `p`-subgroup `H = ⟨η₁, ..., η_k⟩ ≤ Equiv.Perm (Fin (p * k))`. -/
def sylowBlockSubgroup : Subgroup (Equiv.Perm (Fin (p * k))) :=
  Subgroup.closure (Set.range (blockCycle p k))

theorem sylowBlockSubgroup_def :
    sylowBlockSubgroup p k = Subgroup.closure (Set.range (blockCycle p k)) := rfl

/-- Any two elements of `sylowBlockSubgroup p k` commute. -/
theorem sylowBlockSubgroup_comm (x y : sylowBlockSubgroup p k) : x * y = y * x := by
  ext : 1
  refine Subgroup.closure_induction
    (p := fun a _ ↦ a * (y : Equiv.Perm (Fin (p * k))) = (y : Equiv.Perm (Fin (p * k))) * a)
    (fun a ha ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
    (fun a _ ha ↦ by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_inv_cancel_right]) x.2
  rcases ha with ⟨j₁, rfl⟩
  refine Subgroup.closure_induction
    (p := fun b _ ↦ blockCycle p k j₁ * b = b * blockCycle p k j₁)
    (fun b hb ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
    (fun a _ ha ↦ by
      calc blockCycle p k j₁ * a⁻¹
          = a⁻¹ * (a * blockCycle p k j₁) * a⁻¹ := by simp
        _ = a⁻¹ * (blockCycle p k j₁ * a) * a⁻¹ := by rw [← ha]
        _ = a⁻¹ * blockCycle p k j₁ := by simp [mul_assoc]) y.2
  rcases hb with ⟨j₂, rfl⟩
  exact blockCycle_commute p k j₁ j₂

end Blocks

section BlockShift

variable (p k : ℕ) [NeZero p]

/-- Product-of-cyclic-groups representation `(Fin k → Multiplicative (ZMod p)) →* S_{pk}` sending
`v` to the permutation shifting each `p`-block `j` by `(v j).toAdd`. -/
def blockShiftHom : (Fin k → Multiplicative (ZMod p)) →* Equiv.Perm (Fin (p * k)) :=
  (blockPermHom p k).comp
    { toFun := fun v j ↦
        { toFun := fun i ↦ (finZModEquiv p).symm (finZModEquiv p i + (v j).toAdd)
          invFun := fun i ↦ (finZModEquiv p).symm (finZModEquiv p i - (v j).toAdd)
          left_inv := fun i ↦ by simp [add_sub_cancel_right]
          right_inv := fun i ↦ by simp [sub_add_cancel] }
      map_one' := by
        ext j i
        simp [Equiv.Perm.one_apply]
      map_mul' := fun v w ↦ by
        ext j i
        simp only [Pi.mul_apply, Equiv.coe_fn_mk, Equiv.Perm.mul_apply,
          (finZModEquiv p).apply_symm_apply, toAdd_mul]
        refine congrArg (fun x ↦ ((finZModEquiv p).symm x).val) ?_
        ring }

theorem blockShiftHom_def :
    blockShiftHom p k =
      (blockPermHom p k).comp
        { toFun := fun v j ↦
            { toFun := fun i ↦ (finZModEquiv p).symm (finZModEquiv p i + (v j).toAdd)
              invFun := fun i ↦ (finZModEquiv p).symm (finZModEquiv p i - (v j).toAdd)
              left_inv := fun i ↦ by simp [add_sub_cancel_right]
              right_inv := fun i ↦ by simp [sub_add_cancel] }
          map_one' := by ext j i; simp [Equiv.Perm.one_apply]
          map_mul' := fun v w ↦ by
            ext j i
            simp only [Pi.mul_apply, Equiv.coe_fn_mk, Equiv.Perm.mul_apply,
              (finZModEquiv p).apply_symm_apply, toAdd_mul]
            refine congrArg (fun x ↦ ((finZModEquiv p).symm x).val) ?_
            ring } := rfl

@[simp, grind =]
theorem blockShiftHom_apply_blockEquiv (v : Fin k → Multiplicative (ZMod p))
    (j : Fin k) (i : Fin p) :
    blockShiftHom p k v (blockEquiv p k (j, i)) =
      blockEquiv p k (j, (finZModEquiv p).symm (finZModEquiv p i + (v j).toAdd)) := by
  simp [blockShiftHom_def]

/-- `blockShiftHom p k` is injective. -/
theorem blockShiftHom_injective : Function.Injective (blockShiftHom p k) := by
  intro v w hvw
  ext j
  have h := Equiv.congr_fun hvw (blockEquiv p k (j, (0 : Fin p)))
  simp only [blockShiftHom_apply_blockEquiv] at h
  have h1 : finZModEquiv p 0 + (v j).toAdd = finZModEquiv p 0 + (w j).toAdd :=
    (finZModEquiv p).symm.injective (congrArg Prod.snd ((blockEquiv p k).injective h))
  exact Multiplicative.toAdd.injective (add_left_cancel (G := ZMod p) h1)

/-- Evaluating `blockShiftHom` on `Pi.mulSingle j (Multiplicative.ofAdd 1)` yields
`blockCycle p k j`. -/
@[simp, grind =]
theorem blockShiftHom_mulSingle_one (j : Fin k) :
    blockShiftHom p k (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p))) = blockCycle p k j := by
  ext x
  obtain ⟨⟨b, i⟩, rfl⟩ := (blockEquiv p k).surjective x
  by_cases hb : b = j
  · subst hb
    rw [blockShiftHom_apply_blockEquiv, Pi.mulSingle_eq_same, toAdd_ofAdd, blockCycle_apply_same,
      ← finZModEquiv_finRotate, (finZModEquiv p).symm_apply_apply]
  · rw [blockShiftHom_apply_blockEquiv, Pi.mulSingle_eq_of_ne hb, toAdd_one, add_zero,
      (finZModEquiv p).symm_apply_apply, blockCycle_apply_ne p k hb i]

private lemma blockShiftHom_restrict_mem (S : Finset (Fin k))
    (v : Fin k → Multiplicative (ZMod p)) :
    blockShiftHom p k (fun j ↦ if j ∈ S then v j else 1) ∈ sylowBlockSubgroup p k := by
  induction S using Finset.induction_on with
  | empty =>
    have hone : (fun _ : Fin k ↦ (1 : Multiplicative (ZMod p))) = 1 := rfl
    simp [hone]
  | @insert j s hj ih =>
    have hmul : (fun b ↦ if b ∈ insert j s then v b else 1) =
        (Pi.mulSingle j (v j) : Fin k → Multiplicative (ZMod p)) *
          (fun b ↦ if b ∈ s then v b else 1) := by
      ext b
      by_cases hbj : b = j
      · subst hbj; simp [hj]
      · simp [hbj]
    simp_rw [hmul, map_mul]
    refine Subgroup.mul_mem _ ?_ ih
    have hpow : (Pi.mulSingle j (v j) : Fin k → Multiplicative (ZMod p)) =
        (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p)) :
          Fin k → Multiplicative (ZMod p)) ^ (v j).toAdd.val := by
      ext b
      by_cases hb : b = j
      · subst hb
        simp [← ofAdd_nsmul]
      · simp [hb]
    rw [hpow, map_pow, blockShiftHom_mulSingle_one]
    exact (sylowBlockSubgroup p k).pow_mem (Subgroup.subset_closure (by exact ⟨j, rfl⟩)) _

/-- The canonical subgroup `sylowBlockSubgroup p k` coincides with the range of
`blockShiftHom p k`. -/
theorem sylowBlockSubgroup_eq_range :
    sylowBlockSubgroup p k = (blockShiftHom p k).range := by
  refine le_antisymm ?_ ?_
  · rw [sylowBlockSubgroup_def, Subgroup.closure_le]
    rintro σ ⟨j, rfl⟩
    exact ⟨Pi.mulSingle j (Multiplicative.ofAdd 1), blockShiftHom_mulSingle_one p k j⟩
  · rintro _ ⟨v, rfl⟩
    have hv := blockShiftHom_restrict_mem p k Finset.univ v
    simpa using hv

/-- Group isomorphism `(Fin k → Multiplicative (ZMod p)) ≃* sylowBlockSubgroup p k`. -/
noncomputable def sylowBlockMulEquiv :
    (Fin k → Multiplicative (ZMod p)) ≃* sylowBlockSubgroup p k :=
  (MonoidHom.ofInjective (blockShiftHom_injective p k)).trans
    (MulEquiv.subgroupCongr (sylowBlockSubgroup_eq_range p k).symm)

theorem sylowBlockMulEquiv_def :
    sylowBlockMulEquiv p k =
      (MonoidHom.ofInjective (blockShiftHom_injective p k)).trans
        (MulEquiv.subgroupCongr (sylowBlockSubgroup_eq_range p k).symm) := rfl

@[simp, grind =]
theorem coe_sylowBlockMulEquiv_apply (v : Fin k → Multiplicative (ZMod p)) :
    (sylowBlockMulEquiv p k v : Equiv.Perm (Fin (p * k))) = blockShiftHom p k v := rfl

@[simp, grind =]
theorem blockShiftHom_sylowBlockMulEquiv_symm (g : sylowBlockSubgroup p k) :
    blockShiftHom p k ((sylowBlockMulEquiv p k).symm g) = (g : Equiv.Perm (Fin (p * k))) :=
  congrArg Subtype.val ((sylowBlockMulEquiv p k).apply_symm_apply g)

/-- Cardinality of `sylowBlockSubgroup p k` equals `p ^ k`. -/
theorem card_sylowBlockSubgroup : Nat.card (sylowBlockSubgroup p k) = p ^ k := by
  rw [← Nat.card_congr (sylowBlockMulEquiv p k).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `sylowBlockSubgroup p k` is a `p`-group (`Nat.card = p ^ k`). -/
theorem isPGroup_sylowBlockSubgroup :
    IsPGroup p (sylowBlockSubgroup p k) :=
  IsPGroup.of_card (by rw [card_sylowBlockSubgroup])

end BlockShift

section SylowBlock

variable (p k : ℕ)

/-- For `p` prime and `k < p`, `padicValNat p (p * k)! = k`. -/
theorem padicValNat_factorial_mul_of_lt [hp : Fact p.Prime] (hk : k < p) :
    padicValNat p (Nat.factorial (p * k)) = k := by
  have hsub := PaperLib.PermutationWreathProduct.sub_one_mul_padicValNat_factorial_eq p (p * k)
  have hdig : (Nat.digits p (p * k)).sum = k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have hp1 : 1 < p := hp.out.one_lt
      rw [Nat.digits_def' hp1 (Nat.mul_pos hp.out.pos hk0), mul_comm p k, Nat.mul_mod_left,
        Nat.mul_div_cancel _ hp.out.pos, Nat.digits_of_lt p k hk0.ne' hk]
      simp
  rw [hdig] at hsub
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  apply Nat.eq_of_mul_eq_mul_left hp1
  rw [hsub]
  zify [hk.le, hp.out.one_lt.le, show k ≤ p * k from Nat.le_mul_of_pos_left k hp.out.pos]
  ring

/-- Canonical `Sylow p (Equiv.Perm (Fin (p * k)))` supported on `sylowBlockSubgroup p k`
for prime `p` and `k < p`. -/
def sylowBlock [hp : Fact p.Prime] (hk : k < p) : Sylow p (Equiv.Perm (Fin (p * k))) :=
  Sylow.ofCard (sylowBlockSubgroup p k) <| by
    rw [card_sylowBlockSubgroup, Nat.card_perm, Nat.card_fin,
      Nat.factorization_def (Nat.factorial (p * k)) hp.out, ← Nat.padicValNat_def,
      padicValNat_factorial_mul_of_lt p k hk]

@[simp, norm_cast]
theorem coe_sylowBlock [hp : Fact p.Prime] (hk : k < p) :
    (sylowBlock p k hk : Subgroup (Equiv.Perm (Fin (p * k)))) = sylowBlockSubgroup p k := rfl

end SylowBlock

/-! ### 2. Double-coset group action, stabilizers, and Sylow conjugation transfer -/

section DoubleCosetAction

variable {G : Type*} [Group G]

/-- Left action of `H × H` on `G` given by `(h, g) • σ = h * σ * g⁻¹`, whose orbits are
the `H`-double cosets `DoubleCoset.doubleCoset σ H H`. -/
scoped instance doubleCosetAction (H : Subgroup G) : MulAction (↥H × ↥H) G where
  smul x σ := (x.1 : G) * σ * (x.2 : G)⁻¹
  one_smul σ := show (1 : G) * σ * (1 : G)⁻¹ = σ by simp
  mul_smul x y σ :=
    show (x.1 * y.1 : G) * σ * (x.2 * y.2 : G)⁻¹ =
        (x.1 : G) * ((y.1 : G) * σ * (y.2 : G)⁻¹) * (x.2 : G)⁻¹ by
      simp [mul_assoc, mul_inv_rev]

@[simp, grind =]
theorem doubleCosetAction_smul (H : Subgroup G) (x : ↥H × ↥H) (σ : G) :
    x • σ = (x.1 : G) * σ * (x.2 : G)⁻¹ := rfl

/-- The orbits of `doubleCosetAction H` coincide with `DoubleCoset.doubleCoset σ H H`. -/
theorem orbit_doubleCosetAction (H : Subgroup G) (σ : G) :
    MulAction.orbit (↥H × ↥H) σ = DoubleCoset.doubleCoset σ (H : Set G) H := by
  ext τ
  rw [MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨⟨h, g⟩, rfl⟩
    exact ⟨h, h.2, (g⁻¹ : G), H.inv_mem g.2, rfl⟩
  · rintro ⟨h, hh, g, hg, rfl⟩
    exact ⟨(⟨h, hh⟩, ⟨g⁻¹, H.inv_mem hg⟩), by simp [mul_assoc]⟩

/-- Equivalence between `MulAction.orbitRel.Quotient (↥H × ↥H) G` and
`DoubleCoset.Quotient (H : Set G) H`. -/
def orbitRelQuotientEquivDoubleCoset (H : Subgroup G) :
    MulAction.orbitRel.Quotient (↥H × ↥H) G ≃ DoubleCoset.Quotient (H : Set G) H :=
  Quotient.congrRight fun σ τ ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.rel_iff]
    constructor
    · rintro ⟨⟨h, g⟩, rfl⟩
      exact ⟨h.1⁻¹, H.inv_mem h.2, g.1, g.2, by simp [mul_assoc]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a⁻¹, H.inv_mem ha⟩, ⟨b, hb⟩), by simp [mul_assoc]⟩

theorem orbitRelQuotientEquivDoubleCoset_def (H : Subgroup G) :
    orbitRelQuotientEquivDoubleCoset H =
      Quotient.congrRight fun σ τ ↦ by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.rel_iff]
        constructor
        · rintro ⟨⟨h, g⟩, rfl⟩
          exact ⟨h.1⁻¹, H.inv_mem h.2, g.1, g.2, by simp [mul_assoc]⟩
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact ⟨(⟨a⁻¹, H.inv_mem ha⟩, ⟨b, hb⟩), by simp [mul_assoc]⟩ := rfl

@[simp, grind =]
theorem orbitRelQuotientEquivDoubleCoset_mk (H : Subgroup G) (σ : G) :
    orbitRelQuotientEquivDoubleCoset H (Quotient.mk (MulAction.orbitRel (↥H × ↥H) G) σ) =
      DoubleCoset.mk H H σ := rfl

/-- Stabilizer characterization `(h, g) ∈ (H × H)_σ ↔ h = σ * g * σ⁻¹`. -/
theorem stabilizer_doubleCosetAction_iff (H : Subgroup G) (σ : G) (x : ↥H × ↥H) :
    x ∈ MulAction.stabilizer (↥H × ↥H) σ ↔ (x.1 : G) = σ * (x.2 : G) * σ⁻¹ := by
  rw [MulAction.mem_stabilizer_iff, doubleCosetAction_smul, eq_mul_inv_iff_mul_eq,
    mul_inv_eq_iff_eq_mul]

/-- Group isomorphism identifying `(H × H)_σ` with `H ⊓ (MulAut.conj σ⁻¹ • H)` (`H ∩ σ⁻¹ H σ`)
via `(σ g σ⁻¹, g) ↔ g`. -/
def stabilizerEquivInterConj (H : Subgroup G) (σ : G) :
    MulAction.stabilizer (↥H × ↥H) σ ≃* ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) where
  toFun x := ⟨(x.1.2 : G), x.1.2.2, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
    rw [← map_inv, inv_inv, MulAut.smul_def, MulAut.conj_apply]
    have hx := (stabilizer_doubleCosetAction_iff H σ x.1).mp x.2
    rw [← hx]
    exact x.1.1.2)⟩
  invFun g :=
    ⟨(⟨σ * (g : G) * σ⁻¹, by
        have hg : (g : G) ∈ MulAut.conj σ⁻¹ • H := g.2.2
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
          MulAut.conj_apply] at hg
        exact hg⟩,
      ⟨(g : G), g.2.1⟩),
     (stabilizer_doubleCosetAction_iff H σ _).mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext ((stabilizer_doubleCosetAction_iff H σ x.1).mp x.2).symm) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_stabilizerEquivInterConj_apply (H : Subgroup G) (σ : G)
    (x : MulAction.stabilizer (↥H × ↥H) σ) :
    (stabilizerEquivInterConj H σ x : G) = (x.1.2 : G) := rfl

/-- Orbit-stabilizer cardinality identity `|H σ H| * |H ∩ σ⁻¹ H σ| = |H| ^ 2` for finite `H`. -/
theorem card_doubleCoset_mul_card_inter_conj (H : Subgroup G) [Finite H] (σ : G) :
    Nat.card (DoubleCoset.doubleCoset σ (H : Set G) H) *
      Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) = (Nat.card H) ^ 2 := by
  classical
  have hrel : (MulAut.conj σ⁻¹ • H).relIndex H *
      Nat.card ((MulAut.conj σ⁻¹ • H).subgroupOf H) = Nat.card H := by
    rw [Subgroup.relIndex, mul_comm]
    exact Subgroup.card_mul_index ((MulAut.conj σ⁻¹ • H).subgroupOf H)
  have he : ↥((MulAut.conj σ⁻¹ • H).subgroupOf H) ≃ ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) :=
    { toFun := fun g ↦ ⟨g.1.1, g.1.2, g.2⟩
      invFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : Nat.card ((MulAut.conj σ⁻¹ • H).subgroupOf H) =
      Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) := Nat.card_congr he
  have hdc := PaperLib.DoubleCoset.card_doubleCoset_eq_relIndex_mul_card H H σ
  rw [PaperLib.DoubleCoset.relIndex_conj_self_eq_inv H σ] at hdc
  calc
    Nat.card (DoubleCoset.doubleCoset σ (H : Set G) H) * Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H))
        = (MulAut.conj σ⁻¹ • H).relIndex H * Nat.card H *
          Nat.card ((MulAut.conj σ⁻¹ • H).subgroupOf H) := by rw [hdc, hsub]
    _ = ((MulAut.conj σ⁻¹ • H).relIndex H * Nat.card ((MulAut.conj σ⁻¹ • H).subgroupOf H)) *
          Nat.card H := by ring
    _ = Nat.card H * Nat.card H := by rw [hrel]
    _ = (Nat.card H) ^ 2 := (sq _).symm

end DoubleCosetAction

section ConjugationTransfer

private lemma mem_conj_smul_iff {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]

/-- Conjugation by `g` maps `DoubleCoset.doubleCoset σ H H` onto
`DoubleCoset.doubleCoset (g * σ * g⁻¹) (g • H) (g • H)`. -/
theorem conj_doubleCoset_eq {G : Type*} [Group G] (H : Subgroup G) (g σ : G) :
    (fun x ↦ g * x * g⁻¹) '' DoubleCoset.doubleCoset σ (H : Set G) H =
      DoubleCoset.doubleCoset (g * σ * g⁻¹) (↑(MulAut.conj g • H) : Set G)
        ↑(MulAut.conj g • H) := by
  ext y
  simp only [Set.mem_image, DoubleCoset.mem_doubleCoset, SetLike.mem_coe, mem_conj_smul_iff]
  constructor
  · rintro ⟨x, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, rfl⟩
    refine ⟨g * h₁ * g⁻¹, ?_, g * h₂ * g⁻¹, ?_, ?_⟩
    · simpa [mul_assoc] using hh₁
    · simpa [mul_assoc] using hh₂
    · group
  · rintro ⟨h₁', hh₁', h₂', hh₂', rfl⟩
    refine ⟨(g⁻¹ * h₁' * g) * σ * (g⁻¹ * h₂' * g), ⟨g⁻¹ * h₁' * g, hh₁', g⁻¹ * h₂' * g, hh₂', rfl⟩,
      ?_⟩
    group

/-- Cardinality of double cosets is invariant under conjugation of both subgroup and element. -/
theorem card_doubleCoset_conj {G : Type*} [Group G] (H : Subgroup G) (g σ : G) :
    Nat.card (DoubleCoset.doubleCoset (g * σ * g⁻¹) (↑(MulAut.conj g • H) : Set G)
      ↑(MulAut.conj g • H)) = Nat.card (DoubleCoset.doubleCoset σ (H : Set G) H) := by
  rw [← conj_doubleCoset_eq]
  refine Nat.card_image_of_injective ?_ _
  intro a b hab
  exact mul_left_cancel (mul_right_cancel hab)

/-- Quotient equivalence `H \ G / H ≃ (g • H) \ G / (g • H)` via inner automorphism `MulAut.conj g`.
-/
def conjDoubleCosetQuotientEquiv {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    DoubleCoset.Quotient (H : Set G) H ≃
      DoubleCoset.Quotient (↑(MulAut.conj g • H) : Set G) ↑(MulAut.conj g • H) :=
  DoubleCoset.quotientCongr H H (MulAut.conj g)
    (Subgroup.ext fun x ↦ by
      rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
        MulAut.smul_def, MulAut.conj_apply, inv_inv]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [MulAut.conj_apply, mul_assoc] using hy
      · intro hx
        exact ⟨g⁻¹ * x * g, hx, by simp [MulAut.conj_apply, mul_assoc]⟩)
    (Subgroup.ext fun x ↦ by
      rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
        MulAut.smul_def, MulAut.conj_apply, inv_inv]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [MulAut.conj_apply, mul_assoc] using hy
      · intro hx
        exact ⟨g⁻¹ * x * g, hx, by simp [MulAut.conj_apply, mul_assoc]⟩)

theorem card_quotToDoubleCoset_conj {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (q : DoubleCoset.Quotient (H : Set G) H) :
    Nat.card (DoubleCoset.quotToDoubleCoset (MulAut.conj g • H) (MulAut.conj g • H)
      (conjDoubleCosetQuotientEquiv H g q)) =
      Nat.card (DoubleCoset.quotToDoubleCoset H H q) := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    change Nat.card (DoubleCoset.quotToDoubleCoset (MulAut.conj g • H) (MulAut.conj g • H)
      (conjDoubleCosetQuotientEquiv H g (DoubleCoset.mk H H σ))) =
      Nat.card (DoubleCoset.quotToDoubleCoset H H (DoubleCoset.mk H H σ))
    rw [conjDoubleCosetQuotientEquiv, DoubleCoset.quotientCongr_apply_mk,
      PaperLib.DoubleCoset.quotToDoubleCoset_mk, PaperLib.DoubleCoset.quotToDoubleCoset_mk,
      MulAut.conj_apply]
    exact card_doubleCoset_conj H g σ

end ConjugationTransfer

end Papers.arxiv_2511_01058
