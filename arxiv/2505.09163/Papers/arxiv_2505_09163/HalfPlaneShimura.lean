module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Divisibility Projective Limits, Complex Half-Planes, and Shimura Curves

This module develops the divisibility poset `(ℕ+, ∣)`, projective limits of set-valued and
group-valued inverse systems, the complex lower and two-sided half-planes `ℍ⁻` and `ℍ±`, and the
modular and Shimura curve quotients `Y(N)`, `Y₁(N)`, `Y(N)±`, `Y₁(N)±` together with their
projective limits `H̃₁±` and `H̃±` for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse
limits of CM points on certain Shimura varieties* (`arXiv:2505.09163`).

## Main declarations

* `Papers.arxiv_2505_09163.DivPoset`, `Papers.arxiv_2505_09163.ProjLim`: positive integers
  ordered by divisibility and projective limits of set-valued or group-valued inverse systems.
* `Papers.arxiv_2505_09163.LowerHalfPlane`, `Papers.arxiv_2505_09163.UpperLowerHalfPlane`:
  the complex lower half-plane `ℍ⁻` and combined half-plane `ℍ± = {τ ∈ ℂ | Im(τ) ≠ 0}` with their
  `SL(2, ℤ)` Möbius actions and complex-conjugation involution.
* `Papers.arxiv_2505_09163.ModularCurveY`, `Papers.arxiv_2505_09163.ModularCurveY1`,
  `Papers.arxiv_2505_09163.ShimuraCurveYPM`, `Papers.arxiv_2505_09163.ShimuraCurveY1PM`,
  `Papers.arxiv_2505_09163.TildeH1PM`, `Papers.arxiv_2505_09163.TildeHPM`: modular curves,
  two-component Shimura curves `Y(N)±` and `Y₁(N)±`, covering maps, and projective limits `H̃₁±`
  and `H̃±`.

## Source correspondence

* `CM-points_0514_.tex`, lines 143–201 (`arXiv:2505.09163`):
  modular curves `Y(N)`, `Y₁(N)`, Shimura varieties `Y(N)±`, `Y₁(N)±`, divisibility poset, and
  projective limits `H̃₁±`, `H̃±`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate

/-! ### Divisibility Poset and Projective Limits -/

/-- Wrapper equipping positive integers `ℕ+` with the divisibility partial order `n ≼ m ↔ n ∣ m`. -/
@[ext]
structure DivPoset where
  /-- Underlying positive integer. -/
  val : ℕ+
  deriving DecidableEq

namespace DivPoset

/-- Coercion from `DivPoset` to `ℕ+`. -/
instance instCoePNat : CoeOut DivPoset ℕ+ := ⟨DivPoset.val⟩

/-- Construct an element of `DivPoset` from a positive natural number. -/
@[expose]
def ofNat (n : ℕ) (hn : 0 < n) : DivPoset := ⟨⟨n, hn⟩⟩

@[simp]
theorem val_ofNat (n : ℕ) (hn : 0 < n) : (ofNat n hn).val = ⟨n, hn⟩ := (rfl)

/-- Divisibility partial order `a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ)` on `DivPoset`. -/
instance instPartialOrder : PartialOrder DivPoset where
  le a b := (a.val : ℕ) ∣ (b.val : ℕ)
  le_refl a := dvd_refl (a.val : ℕ)
  le_trans _ _ _ hab hbc := dvd_trans hab hbc
  le_antisymm a b hab hba := by
    ext
    exact PNat.eq (Nat.dvd_antisymm hab hba)

@[simp]
theorem le_iff {a b : DivPoset} : a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ) := Iff.rfl

/-- `1` is the least element of `DivPoset` under divisibility. -/
instance instOrderBot : OrderBot DivPoset where
  bot := ⟨1⟩
  bot_le a := one_dvd (a.val : ℕ)

@[simp]
theorem val_bot : (⊥ : DivPoset).val = 1 := (rfl)

/-- Product of two positive integers provides a common divisibility upper bound. -/
@[expose]
def mulUpper (a b : DivPoset) : DivPoset := ⟨a.val * b.val⟩

theorem le_mulUpper_left (a b : DivPoset) : a ≤ mulUpper a b :=
  dvd_mul_right (a.val : ℕ) (b.val : ℕ)

theorem le_mulUpper_right (a b : DivPoset) : b ≤ mulUpper a b :=
  dvd_mul_left (b.val : ℕ) (a.val : ℕ)

/-- Divisibility makes `DivPoset` a directed poset. -/
instance instIsDirected : IsDirected DivPoset (· ≤ ·) where
  directed a b := ⟨mulUpper a b, le_mulUpper_left a b, le_mulUpper_right a b⟩

end DivPoset

/-- Projective (inverse) limit of an inverse system of types `X i` over a preordered index type `ι`
with transition maps `π h : X j → X i` for `h : i ≤ j`. -/
@[ext]
structure ProjLim {ι : Type*} [Preorder ι] (X : ι → Type*)
    (π : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i) where
  /-- Coordinate family across the index poset. -/
  coord : ∀ i : ι, X i
  /-- Compatibility of coordinates along every transition relation `i ≤ j`. -/
  compat : ∀ ⦃i j : ι⦄ (h : i ≤ j), π h (coord j) = coord i

namespace ProjLim

/-- Functorial equivalence between projective limits induced by levelwise equivalences commuting
with all transition maps. -/
def equivOfLevelEquiv {ι : Type*} [Preorder ι] {X Y : ι → Type*}
    {πX : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i} {πY : ∀ ⦃i j : ι⦄, i ≤ j → Y j → Y i}
    (e : ∀ i : ι, X i ≃ Y i)
    (hcomm : ∀ ⦃i j : ι⦄ (h : i ≤ j) (x : X j), e i (πX h x) = πY h (e j x)) :
    ProjLim X πX ≃ ProjLim Y πY where
  toFun x := ⟨fun i ↦ e i (x.coord i), fun _ _ h ↦ by rw [← hcomm h, x.compat h]⟩
  invFun y := ⟨fun i ↦ (e i).symm (y.coord i), fun i j h ↦ (e i).injective <| by
    rw [hcomm h, (e j).apply_symm_apply, (e i).apply_symm_apply, y.compat h]⟩
  left_inv x := by ext i; exact (e i).symm_apply_apply _
  right_inv y := by ext i; exact (e i).apply_symm_apply _

@[simp]
theorem equivOfLevelEquiv_coord {ι : Type*} [Preorder ι] {X Y : ι → Type*}
    {πX : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i} {πY : ∀ ⦃i j : ι⦄, i ≤ j → Y j → Y i}
    (e : ∀ i : ι, X i ≃ Y i)
    (hcomm : ∀ ⦃i j : ι⦄ (h : i ≤ j) (x : X j), e i (πX h x) = πY h (e j x))
    (x : ProjLim X πX) (i : ι) :
    (equivOfLevelEquiv e hcomm x).coord i = e i (x.coord i) := (rfl)

@[simp]
theorem equivOfLevelEquiv_symm_coord {ι : Type*} [Preorder ι] {X Y : ι → Type*}
    {πX : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i} {πY : ∀ ⦃i j : ι⦄, i ≤ j → Y j → Y i}
    (e : ∀ i : ι, X i ≃ Y i)
    (hcomm : ∀ ⦃i j : ι⦄ (h : i ≤ j) (x : X j), e i (πX h x) = πY h (e j x))
    (y : ProjLim Y πY) (i : ι) :
    ((equivOfLevelEquiv e hcomm).symm y).coord i = (e i).symm (y.coord i) := (rfl)

/-- Componentwise group structure on the projective limit of a system of groups and group
homomorphisms. -/
instance instGroup {ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (π : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i) :
    Group (ProjLim G fun _ _ h ↦ π h) where
  one := ⟨fun _ ↦ 1, fun _ _ h ↦ map_one (π h)⟩
  mul x y := ⟨fun i ↦ x.coord i * y.coord i,
    fun _ _ h ↦ by rw [map_mul, x.compat h, y.compat h]⟩
  inv x := ⟨fun i ↦ (x.coord i)⁻¹, fun _ _ h ↦ by rw [map_inv, x.compat h]⟩
  mul_assoc _ _ _ := by ext i; exact mul_assoc _ _ _
  one_mul _ := by ext i; exact one_mul _
  mul_one _ := by ext i; exact mul_one _
  inv_mul_cancel _ := by ext i; exact inv_mul_cancel _

@[simp]
theorem one_coord {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, Group (G i)]
    {π : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i} (i : ι) :
    (1 : ProjLim G fun _ _ h ↦ π h).coord i = 1 := (rfl)

@[simp]
theorem mul_coord {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, Group (G i)]
    {π : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i}
    (x y : ProjLim G fun _ _ h ↦ π h) (i : ι) :
    (x * y).coord i = x.coord i * y.coord i := (rfl)

@[simp]
theorem inv_coord {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, Group (G i)]
    {π : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i}
    (x : ProjLim G fun _ _ h ↦ π h) (i : ι) :
    x⁻¹.coord i = (x.coord i)⁻¹ := (rfl)

/-- Multiplicative isomorphism of group projective limits induced by levelwise `MulEquiv`s
commuting with the transition homomorphisms. -/
def mulEquivOfLevelMulEquiv {ι : Type*} [Preorder ι] {G H : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    {πG : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i} {πH : ∀ ⦃i j : ι⦄, i ≤ j → H j →* H i}
    (e : ∀ i : ι, G i ≃* H i)
    (hcomm : ∀ ⦃i j : ι⦄ (h : i ≤ j) (x : G j), e i (πG h x) = πH h (e j x)) :
    (ProjLim G fun _ _ h ↦ πG h) ≃* (ProjLim H fun _ _ h ↦ πH h) :=
  { equivOfLevelEquiv (fun i ↦ (e i).toEquiv) hcomm with
    map_mul' x y := by ext i; exact map_mul (e i) (x.coord i) (y.coord i) }

@[simp]
theorem mulEquivOfLevelMulEquiv_coord {ι : Type*} [Preorder ι] {G H : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    {πG : ∀ ⦃i j : ι⦄, i ≤ j → G j →* G i} {πH : ∀ ⦃i j : ι⦄, i ≤ j → H j →* H i}
    (e : ∀ i : ι, G i ≃* H i)
    (hcomm : ∀ ⦃i j : ι⦄ (h : i ≤ j) (x : G j), e i (πG h x) = πH h (e j x))
    (x : ProjLim G fun _ _ h ↦ πG h) (i : ι) :
    (mulEquivOfLevelMulEquiv e hcomm x).coord i = e i (x.coord i) := (rfl)

end ProjLim

/-! ### Complex Half-Planes and Modular / Shimura Curves -/

/-- The complex lower half-plane `ℍ⁻ = {τ ∈ ℂ | Im(τ) < 0}`. -/
abbrev LowerHalfPlane : Type := {τ : ℂ // τ.im < 0}

/-- The union of the complex upper and lower half-planes `ℍ± = {τ ∈ ℂ | Im(τ) ≠ 0}`. -/
abbrev UpperLowerHalfPlane : Type := {τ : ℂ // τ.im ≠ 0}

/-- Inclusion of the upper half-plane `ℍ` into `ℍ±`. -/
def ofUpper (z : ℍ) : UpperLowerHalfPlane := ⟨z.1, z.2.ne'⟩

@[simp]
theorem coe_ofUpper (z : ℍ) : (ofUpper z : ℂ) = (z : ℂ) := (rfl)

theorem ofUpper_injective : Function.Injective ofUpper := fun _ _ h ↦
  UpperHalfPlane.ext (congrArg Subtype.val h)

/-- Inclusion of the lower half-plane `ℍ⁻` into `ℍ±`. -/
def ofLower (z : LowerHalfPlane) : UpperLowerHalfPlane := ⟨z.1, z.2.ne⟩

@[simp]
theorem coe_ofLower (z : LowerHalfPlane) : (ofLower z : ℂ) = z.1 := (rfl)

theorem ofLower_injective : Function.Injective ofLower := fun _ _ h ↦ by
  ext
  simpa using congrArg Subtype.val h

/-- Complex conjugation involution on `ℍ±`, exchanging `ℍ` and `ℍ⁻`. -/
def conjHalfPlane : UpperLowerHalfPlane ≃ UpperLowerHalfPlane where
  toFun τ := ⟨conj τ.1, by simp [τ.2]⟩
  invFun τ := ⟨conj τ.1, by simp [τ.2]⟩
  left_inv τ := Subtype.ext (conj_conj τ.1)
  right_inv τ := Subtype.ext (conj_conj τ.1)

@[simp]
theorem coe_conjHalfPlane (τ : UpperLowerHalfPlane) :
    (conjHalfPlane τ : ℂ) = conj τ.1 := (rfl)

@[simp]
theorem conjHalfPlane_symm_apply (τ : UpperLowerHalfPlane) :
    conjHalfPlane.symm τ = conjHalfPlane τ := (rfl)

@[simp]
theorem conjHalfPlane_conjHalfPlane (τ : UpperLowerHalfPlane) :
    conjHalfPlane (conjHalfPlane τ) = τ :=
  conjHalfPlane.left_inv τ

/-- Disjoint-union decomposition `ℍ± ≃ ℍ ⊕ ℍ⁻`. -/
def upperLowerEquivSum : UpperLowerHalfPlane ≃ ℍ ⊕ LowerHalfPlane where
  toFun τ :=
    if h : 0 < τ.1.im then Sum.inl ⟨τ.1, h⟩
    else Sum.inr ⟨τ.1, lt_of_le_of_ne (not_lt.mp h) τ.2⟩
  invFun s := Sum.elim ofUpper ofLower s
  left_inv τ := by
    dsimp only
    split_ifs <;> rfl
  right_inv s := by
    rcases s with z | z
    · simp only [Sum.elim_inl, coe_ofUpper]
      split_ifs with h
      · rfl
      · exact False.elim (h z.2)
    · simp only [Sum.elim_inr, coe_ofLower]
      split_ifs with h
      · exact False.elim (not_lt_of_gt z.2 h)
      · rfl

/-- Fractional linear transformation `(a τ + b) / (c τ + d)` of `g ∈ SL(2, ℝ)` on `ℂ`. -/
def sl2Moebius (g : SL(2, ℝ)) (z : ℂ) : ℂ :=
  UpperHalfPlane.num (Matrix.SpecialLinearGroup.toGL g) z /
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL g) z

private theorem toGL_det_val_eq_one (g : SL(2, ℝ)) :
    (Matrix.SpecialLinearGroup.toGL g).det.val = 1 := by
  simp

theorem sl2Moebius_im (g : SL(2, ℝ)) (z : ℂ) :
    (sl2Moebius g z).im =
      z.im / Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL g) z) := by
  rw [sl2Moebius, UpperHalfPlane.moebius_im, toGL_det_val_eq_one, one_mul]

private theorem sl2Moebius_one (z : ℂ) : sl2Moebius 1 z = z := by
  simp [sl2Moebius, UpperHalfPlane.num, UpperHalfPlane.denom]

private theorem sl2Moebius_mul (g h : SL(2, ℝ)) {z : ℂ} (hz : z.im ≠ 0) :
    sl2Moebius (g * h) z = sl2Moebius g (sl2Moebius h z) := by
  have hd_h : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL h) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero_of_im _ hz
  rw [sl2Moebius, map_mul, UpperHalfPlane.denom_cocycle _ _ hz]
  change UpperHalfPlane.num (toGL g * toGL h) z /
    (UpperHalfPlane.denom (toGL g) (sl2Moebius h z) * UpperHalfPlane.denom (toGL h) z) =
    UpperHalfPlane.num (toGL g) (sl2Moebius h z) /
      UpperHalfPlane.denom (toGL g) (sl2Moebius h z)
  have hnum : UpperHalfPlane.num (toGL g * toGL h) z =
      UpperHalfPlane.num (toGL g) (sl2Moebius h z) * UpperHalfPlane.denom (toGL h) z := by
    rw [sl2Moebius]
    change _ = (_ * (_ / _) + _) * _
    field_simp [hd_h]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.succ_zero_eq_one, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hnum, mul_div_mul_right _ _ hd_h]

/-- Möbius action of `SL(2, ℝ)` on `ℍ±`. -/
scoped instance instMulActionSL2RUpperLower : MulAction SL(2, ℝ) UpperLowerHalfPlane where
  smul g τ := ⟨sl2Moebius g τ.1, by
    rw [sl2Moebius_im]
    exact div_ne_zero τ.2 (UpperHalfPlane.normSq_denom_ne_zero _ τ.2)⟩
  one_smul τ := by exact Subtype.ext (sl2Moebius_one τ.1)
  mul_smul g h τ := by exact Subtype.ext (sl2Moebius_mul g h τ.2)

/-- Möbius action of `SL(2, ℤ)` on `ℍ±`. -/
scoped instance instMulActionSL2ZUpperLower : MulAction SL(2, ℤ) UpperLowerHalfPlane :=
  MulAction.compHom UpperLowerHalfPlane (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

theorem coe_sl2z_smul (γ : SL(2, ℤ)) (τ : UpperLowerHalfPlane) :
    ((γ • τ : UpperLowerHalfPlane) : ℂ) =
      ((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ)) := by
  change sl2Moebius (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) τ.1 = _
  simp [sl2Moebius, UpperHalfPlane.num, UpperHalfPlane.denom]

theorem sl2z_denom_ne_zero (γ : SL(2, ℤ)) (τ : UpperLowerHalfPlane) :
    (γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero_of_im
    (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) τ.2
  simpa [UpperHalfPlane.denom] using h

theorem im_sl2z_smul_pos_iff (γ : SL(2, ℤ)) (τ : UpperLowerHalfPlane) :
    0 < (γ • τ).1.im ↔ 0 < τ.1.im := by
  change 0 < (sl2Moebius _ τ.1).im ↔ 0 < τ.1.im
  rw [sl2Moebius_im]
  exact div_pos_iff_of_pos_right (UpperHalfPlane.normSq_denom_pos _ τ.2)

theorem im_sl2z_smul_neg_iff (γ : SL(2, ℤ)) (τ : UpperLowerHalfPlane) :
    (γ • τ).1.im < 0 ↔ τ.1.im < 0 := by
  change (sl2Moebius _ τ.1).im < 0 ↔ τ.1.im < 0
  rw [sl2Moebius_im]
  have hp := UpperHalfPlane.normSq_denom_pos
    (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) τ.2
  exact ⟨fun h ↦ by nlinarith [div_mul_cancel₀ τ.1.im hp.ne'], fun h ↦ div_neg_of_neg_of_pos h hp⟩

/-- Möbius action of `SL(2, ℤ)` on `ℍ⁻`. -/
scoped instance instMulActionSL2ZLower : MulAction SL(2, ℤ) LowerHalfPlane where
  smul γ τ := ⟨(γ • ofLower τ).1,
    (im_sl2z_smul_neg_iff γ (ofLower τ)).mpr (by simpa [coe_ofLower] using τ.2)⟩
  one_smul τ := Subtype.ext <|
    (congrArg Subtype.val (one_smul SL(2, ℤ) (ofLower τ))).trans (coe_ofLower τ)
  mul_smul g h τ := Subtype.ext <| by
    have heq : ofLower ⟨(h • ofLower τ).1,
        (im_sl2z_smul_neg_iff h (ofLower τ)).mpr (by simpa [coe_ofLower] using τ.2)⟩ =
        h • ofLower τ := Subtype.ext (coe_ofLower _)
    change ((g * h) • ofLower τ).1 = (g • ofLower ⟨(h • ofLower τ).1, _⟩).1
    rw [heq, mul_smul]

theorem ofUpper_smul (γ : SL(2, ℤ)) (z : ℍ) : ofUpper (γ • z) = γ • ofUpper z := by
  apply Subtype.ext
  rw [coe_ofUpper, coe_sl2z_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

@[simp]
theorem ofLower_smul (γ : SL(2, ℤ)) (z : LowerHalfPlane) :
    ofLower (γ • z) = γ • ofLower z := by
  apply Subtype.ext
  rfl

@[simp]
theorem conjHalfPlane_smul (γ : SL(2, ℤ)) (τ : UpperLowerHalfPlane) :
    conjHalfPlane (γ • τ) = γ • conjHalfPlane τ := by
  apply Subtype.ext
  simp [coe_conjHalfPlane, coe_sl2z_smul]

/-- Orbit quotient `Γ \ ℍ±` of `ℍ±` by any subgroup `Γ` of `SL(2, ℤ)`. -/
abbrev HalfPlaneQuot (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient Γ UpperLowerHalfPlane

/-- Canonical projection `τ ↦ [τ]_Γ` from `ℍ±` to `Γ \ ℍ±`. -/
def halfPlaneMk (Γ : Subgroup SL(2, ℤ)) (τ : UpperLowerHalfPlane) : HalfPlaneQuot Γ :=
  Quotient.mk (MulAction.orbitRel Γ UpperLowerHalfPlane) τ

theorem halfPlaneMk_eq_iff (Γ : Subgroup SL(2, ℤ)) {τ₁ τ₂ : UpperLowerHalfPlane} :
    halfPlaneMk Γ τ₁ = halfPlaneMk Γ τ₂ ↔ ∃ γ ∈ Γ, γ • τ₂ = τ₁ := by
  rw [halfPlaneMk, halfPlaneMk, Quotient.eq (r := MulAction.orbitRel Γ UpperLowerHalfPlane)]
  exact ⟨fun ⟨⟨γ, hγ⟩, h⟩ ↦ ⟨γ, hγ, h⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩⟩

theorem halfPlaneMk_def (Γ : Subgroup SL(2, ℤ)) (τ : UpperLowerHalfPlane) :
    halfPlaneMk Γ τ = Quotient.mk (MulAction.orbitRel Γ UpperLowerHalfPlane) τ := (rfl)

theorem halfPlaneMk_surjective (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (halfPlaneMk Γ) :=
  Quotient.mk_surjective

/-- Lift a `Γ`-invariant function on `ℍ±` to the quotient `Γ \ ℍ±`. -/
def halfPlaneQuotLift {α : Type*} (Γ : Subgroup SL(2, ℤ)) (f : UpperLowerHalfPlane → α)
    (hf : ∀ τ₁ τ₂, (∃ γ ∈ Γ, γ • τ₂ = τ₁) → f τ₁ = f τ₂) : HalfPlaneQuot Γ → α :=
  Quotient.lift f fun τ₁ τ₂ ⟨⟨γ, hγ⟩, h⟩ ↦ hf τ₁ τ₂ ⟨γ, hγ, h⟩

@[simp]
theorem halfPlaneQuotLift_mk {α : Type*} (Γ : Subgroup SL(2, ℤ)) (f : UpperLowerHalfPlane → α)
    (hf : ∀ τ₁ τ₂, (∃ γ ∈ Γ, γ • τ₂ = τ₁) → f τ₁ = f τ₂) (τ : UpperLowerHalfPlane) :
    halfPlaneQuotLift Γ f hf (halfPlaneMk Γ τ) = f τ := (rfl)

theorem halfPlaneQuot_ind {Γ : Subgroup SL(2, ℤ)} {P : HalfPlaneQuot Γ → Prop}
    (h : ∀ τ, P (halfPlaneMk Γ τ)) (x : HalfPlaneQuot Γ) : P x :=
  Quotient.ind h x

/-- Natural covering map `Γ₁ \ ℍ± → Γ₂ \ ℍ±` associated to an inclusion `Γ₁ ≤ Γ₂`. -/
def halfPlaneQuotMap {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) :
    HalfPlaneQuot Γ₁ → HalfPlaneQuot Γ₂ :=
  Quotient.map (sa := MulAction.orbitRel Γ₁ UpperLowerHalfPlane)
    (sb := MulAction.orbitRel Γ₂ UpperLowerHalfPlane) id
    fun _ _ ⟨⟨γ, hγ⟩, hrel⟩ ↦ ⟨⟨γ, h hγ⟩, hrel⟩

@[simp]
theorem halfPlaneQuotMap_mk {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) (τ : UpperLowerHalfPlane) :
    halfPlaneQuotMap h (halfPlaneMk Γ₁ τ) = halfPlaneMk Γ₂ τ := (rfl)

theorem halfPlaneQuotMap_surjective {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) :
    Function.Surjective (halfPlaneQuotMap h) :=
  Quotient.ind fun τ ↦ ⟨halfPlaneMk Γ₁ τ, halfPlaneQuotMap_mk h τ⟩

theorem halfPlaneQuotMap_comp {Γ₁ Γ₂ Γ₃ : Subgroup SL(2, ℤ)} (h₁ : Γ₁ ≤ Γ₂) (h₂ : Γ₂ ≤ Γ₃)
    (x : HalfPlaneQuot Γ₁) :
    halfPlaneQuotMap h₂ (halfPlaneQuotMap h₁ x) = halfPlaneQuotMap (h₁.trans h₂) x := by
  refine Quotient.inductionOn x fun τ ↦ ?_
  change halfPlaneQuotMap h₂ (halfPlaneQuotMap h₁ (halfPlaneMk Γ₁ τ)) =
    halfPlaneQuotMap (h₁.trans h₂) (halfPlaneMk Γ₁ τ)
  simp

@[simp]
theorem halfPlaneQuotMap_id {Γ : Subgroup SL(2, ℤ)} (h : Γ ≤ Γ) (x : HalfPlaneQuot Γ) :
    halfPlaneQuotMap h x = x := by
  refine Quotient.inductionOn x fun τ ↦ ?_
  exact halfPlaneQuotMap_mk h τ

/-- Modular curve `Y(N) = Γ(N) \ ℍ`. -/
abbrev ModularCurveY (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma N) ℍ

/-- Modular curve `Y₁(N) = Γ₁(N) \ ℍ`. -/
abbrev ModularCurveY1 (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma1 N) ℍ

/-- Lower half-plane modular curve `Y(N)⁻ = Γ(N) \ ℍ⁻`. -/
abbrev ModularCurveYMinus (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma N) LowerHalfPlane

/-- Lower half-plane modular curve `Y₁(N)⁻ = Γ₁(N) \ ℍ⁻`. -/
abbrev ModularCurveY1Minus (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma1 N) LowerHalfPlane

/-- Two-component Shimura variety `Y(N)± = Γ(N) \ ℍ±`. -/
abbrev ShimuraCurveYPM (N : ℕ) : Type := HalfPlaneQuot (CongruenceSubgroup.Gamma N)

/-- Two-component Shimura variety `Y₁(N)± = Γ₁(N) \ ℍ±`. -/
abbrev ShimuraCurveY1PM (N : ℕ) : Type := HalfPlaneQuot (CongruenceSubgroup.Gamma1 N)

theorem gamma_le_gamma1 (N : ℕ) : CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma1 N := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  rw [CongruenceSubgroup.Gamma1_mem]
  exact ⟨hγ.1, hγ.2.2.2, hγ.2.2.1⟩

theorem gamma_anti_of_dvd {n m : ℕ} (h : n ∣ m) :
    CongruenceSubgroup.Gamma m ≤ CongruenceSubgroup.Gamma n := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  obtain ⟨h00, h01, h10, h11⟩ := hγ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (ZMod.castHom h (ZMod n)) h00
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_one] using this
  · have := congrArg (ZMod.castHom h (ZMod n)) h01
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_zero] using this
  · have := congrArg (ZMod.castHom h (ZMod n)) h10
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_zero] using this
  · have := congrArg (ZMod.castHom h (ZMod n)) h11
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_one] using this

theorem gamma1_anti_of_dvd {n m : ℕ} (h : n ∣ m) :
    CongruenceSubgroup.Gamma1 m ≤ CongruenceSubgroup.Gamma1 n := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma1_mem] at hγ ⊢
  obtain ⟨h00, h11, h10⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (ZMod.castHom h (ZMod n)) h00
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_one] using this
  · have := congrArg (ZMod.castHom h (ZMod n)) h11
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_one] using this
  · have := congrArg (ZMod.castHom h (ZMod n)) h10
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast h, map_zero] using this

/-- Natural forgetful surjection `Y(N)± → Y₁(N)±`. -/
def forgetShimuraPM (N : ℕ) : ShimuraCurveYPM N → ShimuraCurveY1PM N :=
  halfPlaneQuotMap (gamma_le_gamma1 N)

theorem forgetShimuraPM_def (N : ℕ) :
    forgetShimuraPM N = halfPlaneQuotMap (gamma_le_gamma1 N) := (rfl)

@[simp]
theorem forgetShimuraPM_mk (N : ℕ) (τ : UpperLowerHalfPlane) :
    forgetShimuraPM N (halfPlaneMk (Gamma N) τ) = halfPlaneMk (Gamma1 N) τ := (rfl)

theorem forgetShimuraPM_surjective (N : ℕ) : Function.Surjective (forgetShimuraPM N) :=
  halfPlaneQuotMap_surjective (gamma_le_gamma1 N)

/-- Natural covering map `Y(m)± → Y(n)±` for `n ∣ m`. -/
def coverShimuraYPM {n m : DivPoset} (h : n ≤ m) :
    ShimuraCurveYPM m.val → ShimuraCurveYPM n.val :=
  halfPlaneQuotMap (gamma_anti_of_dvd h)

/-- Natural covering map `Y₁(m)± → Y₁(n)±` for `n ∣ m`. -/
def coverShimuraY1PM {n m : DivPoset} (h : n ≤ m) :
    ShimuraCurveY1PM m.val → ShimuraCurveY1PM n.val :=
  halfPlaneQuotMap (gamma1_anti_of_dvd h)

theorem coverShimuraYPM_def {n m : DivPoset} (h : n ≤ m) :
    coverShimuraYPM h = halfPlaneQuotMap (gamma_anti_of_dvd h) := (rfl)

theorem coverShimuraY1PM_def {n m : DivPoset} (h : n ≤ m) :
    coverShimuraY1PM h = halfPlaneQuotMap (gamma1_anti_of_dvd h) := (rfl)

@[simp]
theorem coverShimuraYPM_mk {n m : DivPoset} (h : n ≤ m) (τ : UpperLowerHalfPlane) :
    coverShimuraYPM h (halfPlaneMk (Gamma m.val) τ) = halfPlaneMk (Gamma n.val) τ := (rfl)

@[simp]
theorem coverShimuraY1PM_mk {n m : DivPoset} (h : n ≤ m) (τ : UpperLowerHalfPlane) :
    coverShimuraY1PM h (halfPlaneMk (Gamma1 m.val) τ) = halfPlaneMk (Gamma1 n.val) τ := (rfl)

@[simp]
theorem coverShimuraYPM_refl {n : DivPoset} (h : n ≤ n) (x : ShimuraCurveYPM n.val) :
    coverShimuraYPM h x = x :=
  halfPlaneQuotMap_id (gamma_anti_of_dvd h) x

@[simp]
theorem coverShimuraY1PM_refl {n : DivPoset} (h : n ≤ n) (x : ShimuraCurveY1PM n.val) :
    coverShimuraY1PM h x = x :=
  halfPlaneQuotMap_id (gamma1_anti_of_dvd h) x

@[simp]
theorem coverShimuraYPM_comp {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : ShimuraCurveYPM k.val) :
    coverShimuraYPM h₁ (coverShimuraYPM h₂ x) = coverShimuraYPM (h₁.trans h₂) x :=
  halfPlaneQuotMap_comp (gamma_anti_of_dvd h₂) (gamma_anti_of_dvd h₁) x

@[simp]
theorem coverShimuraY1PM_comp {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : ShimuraCurveY1PM k.val) :
    coverShimuraY1PM h₁ (coverShimuraY1PM h₂ x) = coverShimuraY1PM (h₁.trans h₂) x :=
  halfPlaneQuotMap_comp (gamma1_anti_of_dvd h₂) (gamma1_anti_of_dvd h₁) x

theorem forgetShimuraPM_cover {n m : DivPoset} (h : n ≤ m) (x : ShimuraCurveYPM m.val) :
    coverShimuraY1PM h (forgetShimuraPM m.val x) =
      forgetShimuraPM n.val (coverShimuraYPM h x) := by
  refine Quotient.inductionOn x fun τ ↦ ?_
  change coverShimuraY1PM h (forgetShimuraPM m.val (halfPlaneMk (Gamma m.val) τ)) =
    forgetShimuraPM n.val (coverShimuraYPM h (halfPlaneMk (Gamma m.val) τ))
  simp

/-- Projective limit `H̃₁± = lim_{← N} Y₁(N)±` over positive integers ordered by divisibility. -/
abbrev TildeH1PM : Type := ProjLim (fun N : DivPoset ↦ ShimuraCurveY1PM N.val) @coverShimuraY1PM

/-- Projective limit `H̃± = lim_{← N} Y(N)±` over positive integers ordered by divisibility. -/
abbrev TildeHPM : Type := ProjLim (fun N : DivPoset ↦ ShimuraCurveYPM N.val) @coverShimuraYPM

/-- Forgetful projection `H̃± → H̃₁±` induced levelwise by `Y(N)± → Y₁(N)±`. -/
def forgetTildeHPM (x : TildeHPM) : TildeH1PM where
  coord N := forgetShimuraPM N.val (x.coord N)
  compat _ _ h := by
    rw [forgetShimuraPM_cover h, x.compat h]

@[simp]
theorem forgetTildeHPM_coord (x : TildeHPM) (N : DivPoset) :
    (forgetTildeHPM x).coord N = forgetShimuraPM N.val (x.coord N) := (rfl)

end Papers.arxiv_2505_09163
