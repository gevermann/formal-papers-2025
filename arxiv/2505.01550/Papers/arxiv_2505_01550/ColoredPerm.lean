module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Papers.arxiv_2505_01550.ClassicalStats
public import TauCeti.Data.ZMod.FinEquiv
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Colored Permutations, Wreath-Product Structure, and Colored Inversions

This module formalizes the group of colored permutations $G_{c,n}$ (`ColoredPerm c n`), its
equivariant permutation action on `Fin n × Fin c`, its canonical group isomorphisms with
`TauCeti.WreathProduct (Multiplicative (ZMod c)) (Fin n)`, `SignedPerm n` (at $c = 2$), and
`Equiv.Perm (Fin n)` (at $c = 1$), and the colored inversion statistic `coloredInv` of Arslan,
Altoum, and Zaarour.

## Main declarations

* `Papers.arxiv_2505_01550.ColoredPerm`: colored permutations $G_{c,n}$ with `card_eq`,
  `instGroup`, `toEquiv`, `toEquivSubgroupMulEquiv`, `wreathMulEquiv`,
  `imprimitiveToPerm_wreathMulEquiv`, `signedPermMulEquiv`, `permMulEquiv`.
* `Papers.arxiv_2505_01550.ColoredPerm.colorSum`, `coloredInv`, `coloredInvFinset`,
  `coloredMahonian`, `totalColoredInv`: colored statistics and Mahonian counts.
* `Papers.arxiv_2505_01550.ColoredPerm.piDefExample`: Section 1 example `\eqref{pi-def}` and
  line-158 fourth-color verification (`piDefExample_col_three`).

## Source correspondence

Section 1 of `main.tex` (`arXiv:2505.01550`), lines 132–200:
* Lines 132–161 (`G_{c,n}`, `\Sigma_{c,n}`, `\eqref{pi-def}`): `ColoredPerm`, `ColoredPerm.card_eq`,
  `ColoredPerm.toEquiv`, `ColoredPerm.toEquiv_equivariant`, `ColoredPerm.toEquivSubgroupMulEquiv`,
  `ColoredPerm.wreathMulEquiv`, `ColoredPerm.imprimitiveToPerm_wreathMulEquiv`,
  `ColoredPerm.signedPermMulEquiv`, `ColoredPerm.permMulEquiv`, `ColoredPerm.piDefExample`,
  `ColoredPerm.toEquiv_piDefExample`, `ColoredPerm.piDefExample_col_three`.
* Lines 164–200 (`\col`, `\eqref{maindef}`, `\I_c(n,k)`, `I_{c,n}`): `ColoredPerm.colorSum`,
  `ColoredPerm.coloredInv`, `ColoredPerm.coloredInv_eq_sum_filter`, `ColoredPerm.coloredInvFinset`,
  `ColoredPerm.coloredMahonian`, `ColoredPerm.totalColoredInv`, `ColoredPerm.colorSum_piDefExample`,
  `ColoredPerm.coloredInv_piDefExample`, `ColoredPerm.coloredInv_piDefExample_zeroLast`.

## Formalization Notes

* Line 158 prints $\mathrm{col}(\sigma_4) = 0$ for
  $\overline{3}\,2\,\overline{\overline{1}}\,\overline{4}$, whereas $\overline{4}$ has color $1$
  (`ColoredPerm.piDefExample_col_three`), matching $\mathrm{col}(\sigma) = 4$ and
  $\mathrm{inv}_3(\sigma) = 16$ (`ColoredPerm.coloredInv_piDefExample` vs.
  `ColoredPerm.coloredInv_piDefExample_zeroLast`).
-/

public section

namespace Papers.arxiv_2505_01550

/-- A $c$-colored permutation on `n` elements (element of $G_{c,n} \cong C_c \wr \mathfrak{S}_n$),
given by `perm : Equiv.Perm (Fin n)` and `col : Fin n → Fin c`. -/
@[ext]
structure ColoredPerm (c n : ℕ) where
  /-- The underlying permutation on `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The color assigned to position `i : Fin n` in `Fin c`. -/
  col : Fin n → Fin c

namespace ColoredPerm

section GroupAndActions

variable {c n : ℕ}

/-- Equivalence between `ColoredPerm c n` and `Equiv.Perm (Fin n) × (Fin n → Fin c)`. -/
def equivProd (c n : ℕ) : ColoredPerm c n ≃ Equiv.Perm (Fin n) × (Fin n → Fin c) where
  toFun σ := (σ.perm, σ.col)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (σ : ColoredPerm c n) :
    equivProd c n σ = (σ.perm, σ.col) := by rfl

@[simp, grind =] theorem equivProd_symm_apply (p : Equiv.Perm (Fin n) × (Fin n → Fin c)) :
    (equivProd c n).symm p = ⟨p.1, p.2⟩ := by rfl

instance instDecidableEq (c n : ℕ) : DecidableEq (ColoredPerm c n) :=
  fun a b ↦ decidable_of_iff (a.perm = b.perm ∧ a.col = b.col)
    ⟨fun ⟨hp, hc⟩ ↦ ColoredPerm.ext hp hc, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instFintype (c n : ℕ) : Fintype (ColoredPerm c n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → Fin c)) (equivProd c n).symm

/-- The cardinality of $G_{c,n}$ is $c^n n!$. -/
@[simp] theorem card_eq (c n : ℕ) : Fintype.card (ColoredPerm c n) = c ^ n * n.factorial := by
  rw [Fintype.card_congr (equivProd c n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

instance instGroup [NeZero c] : Group (ColoredPerm c n) where
  one := ⟨1, fun _ ↦ 0⟩
  mul a b := ⟨a.perm * b.perm, fun i ↦ a.col (b.perm i) + b.col i⟩
  inv a := ⟨a.perm⁻¹, fun i ↦ -a.col (a.perm⁻¹ i)⟩
  mul_assoc _ _ _ := ColoredPerm.ext (mul_assoc _ _ _) (funext fun _ ↦ add_assoc _ _ _)
  one_mul _ := ColoredPerm.ext (one_mul _) (funext fun _ ↦ zero_add _)
  mul_one _ := ColoredPerm.ext (mul_one _) (funext fun _ ↦ add_zero _)
  inv_mul_cancel a := ColoredPerm.ext (inv_mul_cancel a.perm) (funext fun i ↦ by
    change -a.col (a.perm⁻¹ (a.perm i)) + a.col i = 0; simp)

instance instInhabited [NeZero c] : Inhabited (ColoredPerm c n) := ⟨1⟩

lemma one_def [NeZero c] : (1 : ColoredPerm c n) = ⟨1, fun _ ↦ 0⟩ := by rfl
lemma mul_def [NeZero c] (a b : ColoredPerm c n) :
    a * b = ⟨a.perm * b.perm, fun i ↦ a.col (b.perm i) + b.col i⟩ := by rfl
lemma inv_def [NeZero c] (a : ColoredPerm c n) :
    a⁻¹ = ⟨a.perm⁻¹, fun i ↦ -a.col (a.perm⁻¹ i)⟩ := by rfl

@[simp, grind =] lemma one_perm [NeZero c] : (1 : ColoredPerm c n).perm = 1 := by rfl
@[simp, grind =] lemma one_col [NeZero c] (i : Fin n) : (1 : ColoredPerm c n).col i = 0 := by rfl
@[simp, grind =] lemma mul_perm [NeZero c] (a b : ColoredPerm c n) :
    (a * b).perm = a.perm * b.perm := by rfl
@[simp, grind =] lemma mul_col [NeZero c] (a b : ColoredPerm c n) (i : Fin n) :
    (a * b).col i = a.col (b.perm i) + b.col i := by rfl
@[simp, grind =] lemma inv_perm [NeZero c] (a : ColoredPerm c n) : a⁻¹.perm = a.perm⁻¹ := by rfl
@[simp, grind =] lemma inv_col [NeZero c] (a : ColoredPerm c n) (i : Fin n) :
    a⁻¹.col i = -a.col (a.perm⁻¹ i) := by rfl

/-- Canonical projection `ColoredPerm c n →* Equiv.Perm (Fin n)` forgetting the colors. -/
def permHom (c n : ℕ) [NeZero c] : ColoredPerm c n →* Equiv.Perm (Fin n) where
  toFun := ColoredPerm.perm; map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] lemma permHom_apply [NeZero c] (σ : ColoredPerm c n) :
    permHom c n σ = σ.perm := by rfl

/-- Action of a colored permutation on `Fin n × Fin c`, sending `(i, j)` to
`(σ.perm i, σ.col i + j)`. -/
def toEquiv [NeZero c] : ColoredPerm c n →* Equiv.Perm (Fin n × Fin c) where
  toFun σ :=
    { toFun := fun x ↦ (σ.perm x.1, σ.col x.1 + x.2)
      invFun := fun y ↦ (σ.perm⁻¹ y.1, y.2 - σ.col (σ.perm⁻¹ y.1))
      left_inv := fun ⟨i, j⟩ ↦ by simp [sub_eq_add_neg, add_comm]
      right_inv := fun ⟨i, j⟩ ↦ by simp [sub_eq_add_neg] }
  map_one' := by ext ⟨i, j⟩ <;> simp
  map_mul' a b := by ext ⟨i, j⟩ <;> simp [add_assoc]

@[simp, grind =] theorem toEquiv_apply [NeZero c] (σ : ColoredPerm c n) (x : Fin n × Fin c) :
    σ.toEquiv x = (σ.perm x.1, σ.col x.1 + x.2) := by rfl

theorem toEquiv_injective [NeZero c] : Function.Injective (toEquiv (c := c) (n := n)) := by
  intro a b hab; refine ColoredPerm.ext (Equiv.Perm.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · exact congrArg Prod.fst (DFunLike.congr_fun hab (i, 0))
  · simpa using congrArg Prod.snd (DFunLike.congr_fun hab (i, 0))

/-- Color-equivariance of `toEquiv`: $\sigma(i^{[j]}) = (\sigma(i))^{[j]}$. -/
theorem toEquiv_equivariant [NeZero c] (σ : ColoredPerm c n) (i : Fin n) (j : Fin c) :
    σ.toEquiv (i, j) = ((σ.toEquiv (i, 0)).1, (σ.toEquiv (i, 0)).2 + j) := by simp

/-- The subgroup of `Equiv.Perm (Fin n × Fin c)` consisting of color-equivariant permutations. -/
def toEquivSubgroup (c n : ℕ) [NeZero c] : Subgroup (Equiv.Perm (Fin n × Fin c)) where
  carrier := {π | ∀ (i : Fin n) (j : Fin c), π (i, j) = ((π (i, 0)).1, (π (i, 0)).2 + j)}
  one_mem' i j := by simp
  mul_mem' {a b} ha hb i j := by
    let x := b (i, 0); have hx := hb i j; have ha1 := ha x.1 (x.2 + j); have ha2 := ha x.1 x.2
    change a (b (i, j)) = ((a (b (i, 0))).1, (a (b (i, 0))).2 + j)
    rw [hx, ha1, show a (b (i, 0)) = a (x.1, x.2) from rfl, ha2, add_assoc]
  inv_mem' {a} ha i j := by
    let p := a.symm (i, 0); have hp : a p = (i, 0) := a.apply_symm_apply (i, 0)
    have hp0 := ha p.1 p.2; rw [Prod.mk.eta, hp] at hp0
    have h0 : a (p.1, 0) = (i, -p.2) := Prod.ext (congrArg Prod.fst hp0).symm
      (eq_neg_of_add_eq_zero_left (congrArg Prod.snd hp0).symm)
    have ha' : a (p.1, p.2 + j) = (i, j) := by rw [ha p.1 (p.2 + j), h0, neg_add_cancel_left]
    have hinv := congrArg a.symm ha'; rw [Equiv.symm_apply_apply] at hinv; exact hinv.symm

@[simp, grind =] theorem mem_toEquivSubgroup_iff [NeZero c] (π : Equiv.Perm (Fin n × Fin c)) :
    π ∈ toEquivSubgroup c n ↔
      ∀ (i : Fin n) (j : Fin c), π (i, j) = ((π (i, 0)).1, (π (i, 0)).2 + j) := by rfl

/-- Group isomorphism between `ColoredPerm c n` and the subgroup `toEquivSubgroup c n`. -/
def toEquivSubgroupMulEquiv (c n : ℕ) [NeZero c] : ColoredPerm c n ≃* toEquivSubgroup c n where
  toFun σ := ⟨σ.toEquiv, fun i j ↦ toEquiv_equivariant σ i j⟩
  invFun π :=
    { perm :=
        { toFun := fun i ↦ (π.1 (i, 0)).1
          invFun := fun i ↦ (π.1⁻¹ (i, 0)).1
          left_inv := fun i ↦ by
            have h0 : π.1 (i, -(π.1 (i, 0)).2) = ((π.1 (i, 0)).1, 0) := by
              rw [(mem_toEquivSubgroup_iff π.1).mp π.2 i (-(π.1 (i, 0)).2), add_neg_cancel]
            simpa using (congrArg (fun z ↦ (π.1⁻¹ z).1) h0).symm
          right_inv := fun i ↦ by
            have hinv_mem : π.1⁻¹ ∈ toEquivSubgroup c n := (toEquivSubgroup c n).inv_mem π.2
            have h0 : π.1⁻¹ (i, -(π.1⁻¹ (i, 0)).2) = ((π.1⁻¹ (i, 0)).1, 0) := by
              rw [(mem_toEquivSubgroup_iff π.1⁻¹).mp hinv_mem i (-(π.1⁻¹ (i, 0)).2),
                add_neg_cancel]
            simpa using (congrArg (fun z ↦ (π.1 z).1) h0).symm }
      col := fun i ↦ (π.1 (i, 0)).2 }
  left_inv σ := ColoredPerm.ext (Equiv.Perm.ext fun i ↦ by simp) (funext fun i ↦ by simp)
  right_inv π := Subtype.ext (Equiv.Perm.ext fun ⟨i, j⟩ ↦ by
    simp [(mem_toEquivSubgroup_iff π.1).mp π.2 i j])
  map_mul' a b := Subtype.ext (toEquiv.map_mul a b)

theorem toEquivSubgroup_eq_range (c n : ℕ) [NeZero c] :
    toEquivSubgroup c n = (toEquiv (c := c) (n := n)).range := by
  ext π; refine ⟨fun hπ ↦ ⟨(toEquivSubgroupMulEquiv c n).symm ⟨π, hπ⟩, ?_⟩,
    by rintro ⟨σ, rfl⟩; exact fun i j ↦ toEquiv_equivariant σ i j⟩
  exact congrArg Subtype.val ((toEquivSubgroupMulEquiv c n).apply_symm_apply ⟨π, hπ⟩)

@[simp, grind =] theorem toEquivSubgroupMulEquiv_apply_coe [NeZero c] (σ : ColoredPerm c n) :
    ((toEquivSubgroupMulEquiv c n σ : toEquivSubgroup c n) : Equiv.Perm (Fin n × Fin c)) =
      σ.toEquiv := by rfl

@[simp, grind =] theorem toEquivSubgroupMulEquiv_symm_apply [NeZero c]
    (π : toEquivSubgroup c n) :
    ((toEquivSubgroupMulEquiv c n).symm π).toEquiv = (π : Equiv.Perm (Fin n × Fin c)) :=
  congrArg Subtype.val ((toEquivSubgroupMulEquiv c n).apply_symm_apply π)

/-- Group isomorphism between `ColoredPerm c n` and the permutation wreath product
`TauCeti.WreathProduct (Multiplicative (ZMod c)) (Fin n)`. -/
def wreathMulEquiv [NeZero c] :
    ColoredPerm c n ≃* TauCeti.WreathProduct (Multiplicative (ZMod c)) (Fin n) where
  toFun σ := ⟨fun k ↦ Multiplicative.ofAdd (ZMod.finEquiv c (σ.col (σ.perm⁻¹ k))), σ.perm⟩
  invFun w := ⟨w.right, fun i ↦ (ZMod.finEquiv c).symm (Multiplicative.toAdd (w.left (w.right i)))⟩
  left_inv σ := ColoredPerm.ext rfl (funext fun i ↦ by
    dsimp only
    change (ZMod.finEquiv c).symm (ZMod.finEquiv c (σ.col (σ.perm.symm (σ.perm i)))) = σ.col i
    rw [Equiv.symm_apply_apply, RingEquiv.symm_apply_apply])
  right_inv w := SemidirectProduct.ext (funext fun k ↦ by
    dsimp only; change Multiplicative.ofAdd ((ZMod.finEquiv c) ((ZMod.finEquiv c).symm
      (Multiplicative.toAdd (w.left (w.right (w.right.symm k)))))) = w.left k
    rw [Equiv.apply_symm_apply, RingEquiv.apply_symm_apply]; rfl) rfl
  map_mul' a b := by
    refine SemidirectProduct.ext (funext fun k ↦ ?_) rfl
    rw [TauCeti.PermutationWreathProduct.mul_left]; dsimp only [mul_perm, mul_col]
    change Multiplicative.ofAdd (ZMod.finEquiv c (a.col (b.perm ((a.perm * b.perm).symm k)) +
        b.col ((a.perm * b.perm).symm k))) =
      Multiplicative.ofAdd (ZMod.finEquiv c (a.col (a.perm.symm k))) *
        Multiplicative.ofAdd (ZMod.finEquiv c (b.col (b.perm.symm (a.perm⁻¹ • k))))
    have hk : b.perm ((a.perm * b.perm).symm k) = a.perm.symm k := by
      change b.perm (b.perm.symm (a.perm.symm k)) = _; rw [Equiv.apply_symm_apply]
    have hinv : (a.perm * b.perm).symm k = b.perm.symm (a.perm⁻¹ • k) := rfl
    rw [hk, hinv, map_add, ofAdd_add]

@[simp] theorem wreathMulEquiv_apply_left [NeZero c] (σ : ColoredPerm c n) (k : Fin n) :
    (wreathMulEquiv σ).left k =
      Multiplicative.ofAdd (ZMod.finEquiv c (σ.col (σ.perm⁻¹ k))) := by rfl

@[simp] theorem wreathMulEquiv_apply_right [NeZero c] (σ : ColoredPerm c n) :
    (wreathMulEquiv σ).right = σ.perm := by rfl

@[simp] theorem wreathMulEquiv_symm_apply_perm [NeZero c]
    (w : TauCeti.WreathProduct (Multiplicative (ZMod c)) (Fin n)) :
    (wreathMulEquiv.symm w).perm = w.right := by rfl

@[simp] theorem wreathMulEquiv_symm_apply_col [NeZero c]
    (w : TauCeti.WreathProduct (Multiplicative (ZMod c)) (Fin n)) (i : Fin n) :
    (wreathMulEquiv.symm w).col i =
      (ZMod.finEquiv c).symm (Multiplicative.toAdd (w.left (w.right i))) := by rfl

/-- The imprimitive action of `wreathMulEquiv σ` on `Fin n × ZMod c` matches `σ.toEquiv`
transported along `ZMod.finEquiv c`. -/
theorem imprimitiveToPerm_wreathMulEquiv [NeZero c] (σ : ColoredPerm c n) :
    TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod c)) (Fin n) (ZMod c)
        (wreathMulEquiv σ) =
      (Equiv.prodCongr (Equiv.refl (Fin n)) (ZMod.finEquiv c).toEquiv).permCongr σ.toEquiv := by
  ext ⟨i, z⟩
  · simp [TauCeti.WreathProduct.imprimitiveToPerm_apply]
  · simp only [TauCeti.WreathProduct.imprimitiveToPerm_apply, wreathMulEquiv_apply_left,
      wreathMulEquiv_apply_right, Equiv.permCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.prodCongr_apply, Equiv.coe_refl, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, toEquiv_apply]
    change Multiplicative.ofAdd (ZMod.finEquiv c (σ.col (σ.perm.symm (σ.perm i)))) • z =
      ZMod.finEquiv c (σ.col i + (ZMod.finEquiv c).symm z)
    rw [Equiv.symm_apply_apply, ofAdd_smul, vadd_eq_add, map_add, RingEquiv.apply_symm_apply]

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Group isomorphism `ColoredPerm 2 n ≃* SignedPerm n` recovering the hyperoctahedral group at
`c = 2`. -/
def signedPermMulEquiv (n : ℕ) : ColoredPerm 2 n ≃* SignedPerm n where
  toFun σ := ⟨σ.perm, fun k ↦ decide (σ.col k = 1)⟩
  invFun a := ⟨a.perm, fun k ↦ if a.sign k then 1 else 0⟩
  left_inv σ := ColoredPerm.ext rfl (funext fun k ↦ by
    rcases fin_two_cases (σ.col k) with h | h <;> simp [h])
  right_inv a := SignedPerm.ext rfl (funext fun k ↦ by cases h : a.sign k <;> simp [h])
  map_mul' a b := SignedPerm.ext rfl (funext fun k ↦ by
    simp only [mul_col, SignedPerm.mul_sign]
    rcases fin_two_cases (a.col (b.perm k)) with ha | ha <;>
      rcases fin_two_cases (b.col k) with hb | hb <;> simp [ha, hb])

@[simp] theorem signedPermMulEquiv_apply_perm (σ : ColoredPerm 2 n) :
    (signedPermMulEquiv n σ).perm = σ.perm := by rfl

@[simp] theorem signedPermMulEquiv_apply_sign (σ : ColoredPerm 2 n) (k : Fin n) :
    (signedPermMulEquiv n σ).sign k = decide (σ.col k = 1) := by rfl

@[simp] theorem signedPermMulEquiv_symm_apply_perm (a : SignedPerm n) :
    ((signedPermMulEquiv n).symm a).perm = a.perm := by rfl

@[simp] theorem signedPermMulEquiv_symm_apply_col (a : SignedPerm n) (k : Fin n) :
    ((signedPermMulEquiv n).symm a).col k = if a.sign k then 1 else 0 := by rfl

/-- Group isomorphism `ColoredPerm 1 n ≃* Equiv.Perm (Fin n)` recovering $\mathfrak{S}_n$ at
`c = 1`. -/
def permMulEquiv (n : ℕ) : ColoredPerm 1 n ≃* Equiv.Perm (Fin n) where
  toFun σ := σ.perm; invFun σ := ⟨σ, fun _ ↦ 0⟩
  left_inv _ := ColoredPerm.ext rfl (funext fun _ ↦ Subsingleton.elim _ _)
  right_inv _ := rfl; map_mul' _ _ := rfl

@[simp] theorem permMulEquiv_apply (σ : ColoredPerm 1 n) : permMulEquiv n σ = σ.perm := by rfl

@[simp] theorem permMulEquiv_symm_apply (σ : Equiv.Perm (Fin n)) :
    (permMulEquiv n).symm σ = ⟨σ, fun _ ↦ 0⟩ := by rfl

end GroupAndActions

section ColoredInversions

variable {c n : ℕ}

/-- The color statistic $\mathrm{col}(\sigma) = \sum_i \mathrm{col}(\sigma_i)$. -/
def colorSum (σ : ColoredPerm c n) : ℕ := ∑ i : Fin n, (σ.col i).val

theorem colorSum_def (σ : ColoredPerm c n) : σ.colorSum = ∑ i : Fin n, (σ.col i).val := by rfl

@[simp, grind =] theorem colorSum_one [NeZero c] (n : ℕ) :
    (1 : ColoredPerm c n).colorSum = 0 := by simp [colorSum_def]

theorem colorSum_le (σ : ColoredPerm c n) : σ.colorSum ≤ (c - 1) * n := by
  rw [colorSum_def]
  calc (∑ i : Fin n, (σ.col i).val) ≤ ∑ _i : Fin n, (c - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (σ.col i).isLt
    _ = (c - 1) * n := by simp [mul_comm]

/-- The colored inversion statistic $\mathrm{inv}_c(\sigma)$ of Arslan, Altoum, and Zaarour. -/
def coloredInv (σ : ColoredPerm c n) : ℕ :=
  invCount σ.perm + σ.colorSum +
    c * (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card

theorem coloredInv_def (σ : ColoredPerm c n) :
    σ.coloredInv = invCount σ.perm + σ.colorSum +
      c * (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card := by rfl

/-- Expansion of `coloredInv` summing over nonzero-color positions `j`. -/
theorem coloredInv_eq_sum_filter (σ : ColoredPerm c n) :
    σ.coloredInv = invCount σ.perm + σ.colorSum +
      c * ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (σ.col j).val ≠ 0,
        (Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ.perm i < σ.perm j).card := by
  rw [coloredInv_def]; congr 2
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (σ.col j).val ≠ 0
  · rw [ite_eq_left hj, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [hj]
  · rw [ite_eq_right hj, Finset.sum_eq_zero]; intro i _; simp [hj]

@[simp, grind =] theorem coloredInv_one_left (σ : ColoredPerm 1 n) :
    σ.coloredInv = invCount σ.perm := by simp [coloredInv_def, colorSum_def]

@[simp, grind =] theorem coloredInv_one [NeZero c] (n : ℕ) :
    (1 : ColoredPerm c n).coloredInv = 0 := by simp [coloredInv_def]

@[simp, grind =] theorem coloredInv_zero (σ : ColoredPerm c 0) : σ.coloredInv = 0 := by
  simp [coloredInv_def, colorSum_def]

/-- The finset $\mathcal{I}_c(n, k)$ of colored permutations in $G_{c,n}$ with `k` colored
inversions. -/
def coloredInvFinset (c n k : ℕ) : Finset (ColoredPerm c n) :=
  Finset.univ.filter fun σ : ColoredPerm c n ↦ σ.coloredInv = k

theorem coloredInvFinset_def (c n k : ℕ) :
    coloredInvFinset c n k = Finset.univ.filter fun σ : ColoredPerm c n ↦ σ.coloredInv = k := by
  rfl

@[simp, grind =] theorem mem_coloredInvFinset_iff (c n k : ℕ) (σ : ColoredPerm c n) :
    σ ∈ coloredInvFinset c n k ↔ σ.coloredInv = k := by simp [coloredInvFinset_def]

/-- The colored Mahonian number $i_c(n, k) = |\mathcal{I}_c(n, k)|$. -/
def coloredMahonian (c n k : ℕ) : ℕ := (coloredInvFinset c n k).card

theorem coloredMahonian_def (c n k : ℕ) :
    coloredMahonian c n k = (coloredInvFinset c n k).card := by rfl

/-- The total number of colored inversions
$I_{c,n} = \sum_{\sigma \in G_{c,n}} \mathrm{inv}_c(\sigma)$. -/
def totalColoredInv (c n : ℕ) : ℕ := ∑ σ : ColoredPerm c n, σ.coloredInv

theorem totalColoredInv_def (c n : ℕ) :
    totalColoredInv c n = ∑ σ : ColoredPerm c n, σ.coloredInv := by rfl

end ColoredInversions

section PiDefExample

/-- The colored permutation $\sigma = \overline{3}\,2\,\overline{\overline{1}}\,\overline{4} \in
G_{3,4}$. -/
@[expose] def piDefExample : ColoredPerm 3 4 where
  perm := Equiv.swap 0 2; col := ![1, 0, 2, 1]

/-- Complete 12-entry verification of `piDefExample.toEquiv` on `Fin 4 × Fin 3`. -/
theorem toEquiv_piDefExample :
    piDefExample.toEquiv (0, 0) = (2, 1) ∧ piDefExample.toEquiv (1, 0) = (1, 0) ∧
      piDefExample.toEquiv (2, 0) = (0, 2) ∧ piDefExample.toEquiv (3, 0) = (3, 1) ∧
      piDefExample.toEquiv (0, 1) = (2, 2) ∧ piDefExample.toEquiv (1, 1) = (1, 1) ∧
      piDefExample.toEquiv (2, 1) = (0, 0) ∧ piDefExample.toEquiv (3, 1) = (3, 2) ∧
      piDefExample.toEquiv (0, 2) = (2, 0) ∧ piDefExample.toEquiv (1, 2) = (1, 2) ∧
      piDefExample.toEquiv (2, 2) = (0, 1) ∧ piDefExample.toEquiv (3, 2) = (3, 0) := by
  simp only [toEquiv_apply]; decide

theorem colorSum_piDefExample : piDefExample.colorSum = 4 := by rw [colorSum_def]; decide

theorem coloredInv_piDefExample : piDefExample.coloredInv = 16 := by
  rw [coloredInv_def, invCount_def, colorSum_def]; decide

/-- Verification that the fourth entry $\overline{4}$ of `piDefExample` has color `1 ≠ 0`. -/
theorem piDefExample_col_three :
    (piDefExample.col 3).val = 1 ∧ (piDefExample.col 3).val ≠ 0 := by decide

/-- Replacing the fourth color of `piDefExample` by `0` drops `coloredInv` from `16` to `6`. -/
theorem coloredInv_piDefExample_zeroLast :
    (⟨piDefExample.perm, ![1, 0, 2, 0]⟩ : ColoredPerm 3 4).coloredInv = 6 := by
  rw [coloredInv_def, invCount_def, colorSum_def]; decide

end PiDefExample

end ColoredPerm

end Papers.arxiv_2505_01550
