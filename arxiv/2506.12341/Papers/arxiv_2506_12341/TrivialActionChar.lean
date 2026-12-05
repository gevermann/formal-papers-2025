module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.CocycleProperties

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Characterization of Extension Actions for Trivial Left Braces

Characterization of admissible extension action pairs $(\blackdiamond, \Yleft)$ on an additive
commutative group $I$ for a trivial left brace $H$ presented additively as
$e_{\mathrm{add}} : (\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}) \simeq_+ H$
with $d_i \ne 0$: explicit endomorphism conditions `[3.1]–[3.3]`, ordered endomorphism products
`orderedEndProd`, the power-commutation identities `[3.6]` and `[3.5]`, both directions of the
characterization theorem, the resulting explicit bijection, and `[Nontrivial]` positive and
negative sharpness witnesses.

## Main declarations

- `IsTrivialActionEndos`, `isTrivialActionEndos_def`, `isTrivialActionEndos_iff`: endomorphism
  characterization conditions `[3.1]–[3.3]` on $A, B : \mathrm{Fin}\,n \to \mathrm{End}(I)$.
- `orderedEndProd`, `trivialActionBd`, `trivialActionYl`, `trivialActionBd_addBasis`,
  `trivialActionYl_addBasis`: ordered endomorphism products and the induced action maps `[3.4]`.
- `sub_mul_pow_eq_pow_mul_one_sub`, `sub_mul_zpow_eq_zpow_mul_one_sub`,
  `orderedEndProd_mul_one_sub_sum_eq_sub_mul_nat`,
  `orderedEndProd_take_mul_one_sub_sum_eq_sub_mul_int`: identities `[3.6]` and `[3.5]`.
- `isExtensionAction_trivialAction`, `endA`, `endB`, `isTrivialActionEndos_of_isExtensionAction`,
  `trivialActionBd_endA`, `trivialActionYl_endB`, `trivialActionEquivIsExtensionAction`:
  forward/converse characterization and explicit equivalence.
- `exists_nontrivial_isTrivialActionEndos`,
  `exists_nontrivial_not_isTrivialActionEndos_bracket_self`,
  `exists_nontrivial_not_isTrivialActionEndos_bracket_lt`: nontrivial positive and negative
  witnesses.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 3.1:
- Proposition `\label{caracterizacion}` (`[3.1]–[3.6]`, lines 1260–1360):
  `IsTrivialActionEndos`, `trivialActionBd`, `trivialActionYl`,
  `sub_mul_zpow_eq_zpow_mul_one_sub`, `orderedEndProd_take_mul_one_sub_sum_eq_sub_mul_int`,
  `isExtensionAction_trivialAction`, `endA`, `endB`, `isTrivialActionEndos_of_isExtensionAction`,
  `trivialActionBd_endA`, `trivialActionYl_endB`, `trivialActionEquivIsExtensionAction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12341

section EndomorphismHelpers

private lemma end_pow_mod {I : Type*} [AddCommGroup I] {M : AddMonoid.End I} {d : ℕ}
    (hM : M ^ d = 1) (k : ℕ) : M ^ (k % d) = M ^ k := by
  calc M ^ (k % d) = M ^ (k % d) * (M ^ d) ^ (k / d) := by rw [hM, one_pow, mul_one]
    _ = M ^ (k % d + d * (k / d)) := by rw [pow_add, pow_mul]
    _ = M ^ k := by rw [Nat.mod_add_div]

private lemma end_nsmul_mod {I : Type*} [AddCommGroup I] {B : AddMonoid.End I} {d : ℕ}
    (hB : d • B = 0) (k : ℕ) : (k % d) • B = k • B := by
  have h0 : (k / d) • (d • B) = 0 := by rw [hB, nsmul_zero]
  have h1 : (k / d) • (d • B) = ((k / d) * d) • B := (mul_nsmul' B (k / d) d).symm
  calc (k % d) • B = (k % d) • B + (k / d) • (d • B) := by rw [h0, add_zero]
    _ = (k % d) • B + ((k / d) * d) • B := by rw [h1]
    _ = (k % d + (k / d) * d) • B := (add_nsmul B (k % d) (k / d * d)).symm
    _ = k • B := by rw [mul_comm (k / d) d, Nat.mod_add_div]

private lemma end_zsmul_zmodVal {I : Type*} [AddCommGroup I] {B : AddMonoid.End I} {d : ℕ}
    [NeZero d] (hB : d • B = 0) (z : ℤ) : ((z : ZMod d).val : ℤ) • B = z • B := by
  have hdz : (d : ℤ) • B = 0 := by rw [natCast_zsmul, hB]
  have h0 : (z / d) • ((d : ℤ) • B) = 0 := by rw [hdz, zsmul_zero]
  have h1 : (z / d) • ((d : ℤ) • B) = ((z / d) * (d : ℤ)) • B := (mul_zsmul B (z / d) d).symm
  calc ((z : ZMod d).val : ℤ) • B
      = ((z : ZMod d).val : ℤ) • B + (z / d) • ((d : ℤ) • B) := by rw [h0, add_zero]
    _ = ((z : ZMod d).val : ℤ) • B + ((z / d) * (d : ℤ)) • B := by rw [h1]
    _ = ((z : ZMod d).val + (z / d) * (d : ℤ)) • B :=
          (add_zsmul B (z : ZMod d).val (z / d * d)).symm
    _ = z • B := by rw [mul_comm (z / d) (d : ℤ), ZMod.val_intCast, Int.emod_add_mul_ediv]

private lemma end_unit_zpow_eq_pow_zmodVal {I : Type*} [AddCommGroup I]
    {u : (AddMonoid.End I)ˣ} {d : ℕ} [NeZero d] (hu : (u : AddMonoid.End I) ^ d = 1) (z : ℤ) :
    ((u ^ z : (AddMonoid.End I)ˣ) : AddMonoid.End I) =
      (u : AddMonoid.End I) ^ (z : ZMod d).val := by
  have hud : u ^ (d : ℤ) = 1 := Units.ext (by simpa using hu)
  have hz : u ^ z = u ^ (((z : ZMod d).val : ℤ)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z d, ← ZMod.val_intCast z]
    rw [zpow_add, zpow_mul, hud, one_zpow, mul_one]
  rw [hz, zpow_natCast, Units.val_pow_eq_pow_val]

end EndomorphismHelpers

section TrivialActionPredicate

/-- Predicate encoding conditions `[3.1]–[3.3]` on $A, B : \mathrm{Fin}\,n \to \mathrm{End}(I)$
for a trivial left brace $H \simeq_+ \prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}$. -/
def IsTrivialActionEndos {n : ℕ} {I : Type*} [AddCommGroup I]
    (d : Fin n → ℕ) (A B : Fin n → AddMonoid.End I) : Prop :=
  (∀ i, A i ^ d i = 1) ∧ (∀ i j, i < j → Commute (A i) (A j)) ∧ (∀ i, d i • B i = 0) ∧
  (∀ i, (A i - A i * B i) ^ d i = 1) ∧
  (∀ i j, i < j → Commute (A i - A i * B i) (A j - A j * B j)) ∧
  (∀ i, B i * A i - A i * B i = B i * A i * B i) ∧
  (∀ i j, i < j → B i * A j - A j * B i = B i * A j * B j)

/-- Definitional equality for `IsTrivialActionEndos`. -/
theorem isTrivialActionEndos_def {n : ℕ} {I : Type*} [AddCommGroup I]
    (d : Fin n → ℕ) (A B : Fin n → AddMonoid.End I) :
    IsTrivialActionEndos d A B =
      ((∀ i, A i ^ d i = 1) ∧ (∀ i j, i < j → Commute (A i) (A j)) ∧ (∀ i, d i • B i = 0) ∧
      (∀ i, (A i - A i * B i) ^ d i = 1) ∧
      (∀ i j, i < j → Commute (A i - A i * B i) (A j - A j * B j)) ∧
      (∀ i, B i * A i - A i * B i = B i * A i * B i) ∧
      (∀ i j, i < j → B i * A j - A j * B i = B i * A j * B j)) := rfl

/-- Characterization of `IsTrivialActionEndos`. -/
@[simp, grind =]
theorem isTrivialActionEndos_iff {n : ℕ} {I : Type*} [AddCommGroup I]
    {d : Fin n → ℕ} {A B : Fin n → AddMonoid.End I} :
    IsTrivialActionEndos d A B ↔
      (∀ i, A i ^ d i = 1) ∧ (∀ i j, i < j → Commute (A i) (A j)) ∧ (∀ i, d i • B i = 0) ∧
      (∀ i, (A i - A i * B i) ^ d i = 1) ∧
      (∀ i j, i < j → Commute (A i - A i * B i) (A j - A j * B j)) ∧
      (∀ i, B i * A i - A i * B i = B i * A i * B i) ∧
      (∀ i j, i < j → B i * A j - A j * B i = B i * A j * B j) := Iff.rfl

namespace IsTrivialActionEndos

variable {n : ℕ} {I : Type*} [AddCommGroup I] {d : Fin n → ℕ} {A B : Fin n → AddMonoid.End I}
variable (hEnd : IsTrivialActionEndos d A B)
include hEnd

theorem pow_eq_one (i : Fin n) : A i ^ d i = 1 := hEnd.1 i
theorem commute_of_lt {i j : Fin n} (hij : i < j) : Commute (A i) (A j) := hEnd.2.1 i j hij
theorem commute (i j : Fin n) : Commute (A i) (A j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hEnd.commute_of_lt hij
  · exact Commute.refl _
  · exact (hEnd.commute_of_lt hji).symm
theorem nsmul_eq_zero (i : Fin n) : d i • B i = 0 := hEnd.2.2.1 i
theorem sub_mul_pow_eq_one (i : Fin n) : (A i - A i * B i) ^ d i = 1 := hEnd.2.2.2.1 i
theorem commute_sub_mul_of_lt {i j : Fin n} (hij : i < j) :
    Commute (A i - A i * B i) (A j - A j * B j) := hEnd.2.2.2.2.1 i j hij
theorem commute_sub_mul (i j : Fin n) :
    Commute (A i - A i * B i) (A j - A j * B j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hEnd.commute_sub_mul_of_lt hij
  · exact Commute.refl _
  · exact (hEnd.commute_sub_mul_of_lt hji).symm
theorem bracket_self (i : Fin n) : B i * A i - A i * B i = B i * A i * B i := hEnd.2.2.2.2.2.1 i
theorem bracket_of_lt {i j : Fin n} (hij : i < j) :
    B i * A j - A j * B i = B i * A j * B j := hEnd.2.2.2.2.2.2 i j hij

end IsTrivialActionEndos

end TrivialActionPredicate

section OrderedProductAndActions

/-- Ordered product `M 0 ^ e 0 * M 1 ^ e 1 * ... * M (n - 1) ^ e (n - 1)` in `AddMonoid.End I`.
-/
def orderedEndProd {n : ℕ} {I : Type*} [AddCommGroup I]
    (M : Fin n → AddMonoid.End I) (e : Fin n → ℕ) : AddMonoid.End I :=
  (List.ofFn (fun i : Fin n ↦ M i ^ e i)).prod

/-- Definitional equality for `orderedEndProd`. -/
theorem orderedEndProd_def {n : ℕ} {I : Type*} [AddCommGroup I]
    (M : Fin n → AddMonoid.End I) (e : Fin n → ℕ) :
    orderedEndProd M e = (List.ofFn (fun i : Fin n ↦ M i ^ e i)).prod := rfl

@[simp, grind =]
theorem orderedEndProd_zero {I : Type*} [AddCommGroup I]
    (M : Fin 0 → AddMonoid.End I) (e : Fin 0 → ℕ) : orderedEndProd M e = 1 := by
  rw [orderedEndProd_def, List.ofFn_zero, List.prod_nil]

/-- Unfolding `orderedEndProd` at index `0` on `Fin (n + 1)`. -/
theorem orderedEndProd_succ {n : ℕ} {I : Type*} [AddCommGroup I]
    (M : Fin (n + 1) → AddMonoid.End I) (e : Fin (n + 1) → ℕ) :
    orderedEndProd M e =
      M 0 ^ e 0 * orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ e i.succ) := by
  rw [orderedEndProd_def, List.ofFn_succ, List.prod_cons, orderedEndProd_def]

@[simp, grind =]
theorem orderedEndProd_zero_exp {n : ℕ} {I : Type*} [AddCommGroup I]
    (M : Fin n → AddMonoid.End I) : orderedEndProd M 0 = 1 := by
  induction n with
  | zero => exact orderedEndProd_zero M 0
  | succ n ih =>
    rw [orderedEndProd_succ]
    change M 0 ^ 0 * orderedEndProd (fun i : Fin n ↦ M i.succ) 0 = 1
    rw [pow_zero, one_mul, ih]

@[simp, grind =]
theorem orderedEndProd_single {n : ℕ} {I : Type*} [AddCommGroup I]
    (M : Fin n → AddMonoid.End I) (i : Fin n) (k : ℕ) :
    orderedEndProd M (Pi.single i k) = M i ^ k := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [orderedEndProd_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have htail : (fun j : Fin n ↦ Pi.single (M := fun _ ↦ ℕ) 0 k j.succ) = 0 := by
        ext j; simp [Fin.succ_ne_zero]
      rw [Pi.single_eq_same, htail, orderedEndProd_zero_exp, mul_one]
    · have htail : (fun j : Fin n ↦ Pi.single (M := fun _ ↦ ℕ) i'.succ k j.succ) =
          Pi.single i' k := by ext j; simp [Pi.single_apply]
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i').symm, pow_zero, one_mul, htail, ih]

/-- Congruence of `orderedEndProd` under pointwise power equality. -/
theorem orderedEndProd_congr_pow {n : ℕ} {I : Type*} [AddCommGroup I]
    {M N : Fin n → AddMonoid.End I} {a b : Fin n → ℕ} (h : ∀ i, M i ^ a i = N i ^ b i) :
    orderedEndProd M a = orderedEndProd N b := by
  simp only [orderedEndProd_def]; congr 1; exact List.ofFn_inj.mpr (funext h)

private lemma orderedEndProd_commute_left {n : ℕ} {I : Type*} [AddCommGroup I]
    {X : AddMonoid.End I} {M : Fin n → AddMonoid.End I} (e : Fin n → ℕ)
    (hComm : ∀ i, Commute X (M i)) : Commute X (orderedEndProd M e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderedEndProd_succ]
    exact ((hComm 0).pow_right (e 0)).mul_right (ih (fun i ↦ e i.succ) (fun i ↦ hComm i.succ))

/-- Multiplicativity of `orderedEndProd` in the exponent tuple for commuting endomorphisms. -/
theorem orderedEndProd_add {n : ℕ} {I : Type*} [AddCommGroup I]
    {M : Fin n → AddMonoid.End I} (hComm : ∀ i j, Commute (M i) (M j)) (a b : Fin n → ℕ) :
    orderedEndProd M (a + b) = orderedEndProd M a * orderedEndProd M b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderedEndProd_succ, orderedEndProd_succ, orderedEndProd_succ]
    have hcomm_tail : Commute (M 0 ^ b 0) (orderedEndProd (fun i : Fin n ↦ M i.succ)
        (fun i ↦ a i.succ)) :=
      orderedEndProd_commute_left _ (fun i ↦ (hComm 0 i.succ).pow_left _)
    rw [Pi.add_apply, pow_add]
    change M 0 ^ a 0 * M 0 ^ b 0 * orderedEndProd (fun i : Fin n ↦ M i.succ)
        ((fun i ↦ a i.succ) + (fun i ↦ b i.succ)) = _
    rw [ih (fun i j ↦ hComm i.succ j.succ)]
    calc (M 0 ^ a 0 * M 0 ^ b 0) * (orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ a i.succ) *
          orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ b i.succ))
        = M 0 ^ a 0 * (M 0 ^ b 0 *
            orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ a i.succ)) *
          orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ b i.succ) := by simp only [mul_assoc]
      _ = M 0 ^ a 0 * (orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ a i.succ) *
            M 0 ^ b 0) *
          orderedEndProd (fun i : Fin n ↦ M i.succ) (fun i ↦ b i.succ) := by rw [hcomm_tail.eq]
      _ = _ := by simp only [mul_assoc]

/-- Multiplicativity of `orderedEndProd` along addition in `∀ i : Fin n, ZMod (d i)`. -/
theorem orderedEndProd_zmod_add {n : ℕ} {I : Type*} [AddCommGroup I] {d : Fin n → ℕ}
    [∀ i, NeZero (d i)] {M : Fin n → AddMonoid.End I} (hPow : ∀ i, M i ^ d i = 1)
    (hComm : ∀ i j, Commute (M i) (M j)) (x y : ∀ i : Fin n, ZMod (d i)) :
    orderedEndProd M (fun i ↦ (x i + y i).val) =
      orderedEndProd M (fun i ↦ (x i).val) * orderedEndProd M (fun i ↦ (y i).val) := by
  have hcongr : orderedEndProd M (fun i ↦ (x i + y i).val) =
      orderedEndProd M (fun i ↦ (x i).val + (y i).val) :=
    orderedEndProd_congr_pow fun i ↦ by rw [ZMod.val_add, end_pow_mod (hPow i)]
  rw [hcongr, ← orderedEndProd_add hComm]; rfl

private lemma sum_zmodVal_smul_addBasis {n : ℕ} {d : Fin n → ℕ} {H : Type*} [AddCommMonoid H]
    [∀ i, NeZero (d i)] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (x : ∀ i : Fin n, ZMod (d i)) :
    ∑ i : Fin n, (x i).val • addBasis eAdd i = eAdd x := by
  have hpi : ∑ i : Fin n, (x i).val • Pi.single (M := fun j ↦ ZMod (d j)) i (1 : ZMod (d i)) =
      x := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc ∑ i : Fin n, (x i).val • addBasis eAdd i
      = ∑ i : Fin n, eAdd ((x i).val • Pi.single (M := fun j ↦ ZMod (d j)) i (1 : ZMod (d i))) :=
          Finset.sum_congr rfl fun i _ ↦ (map_nsmul eAdd _ _).symm
    _ = eAdd (∑ i : Fin n,
          (x i).val • Pi.single (M := fun j ↦ ZMod (d j)) i (1 : ZMod (d i))) :=
          (map_sum eAdd _ _).symm
    _ = eAdd x := by rw [hpi]

/-- Left action `h ⬝ y = A_0^{λ_0} ... A_{n-1}^{λ_{n-1}} y` defined in `[3.4]`. -/
def trivialActionBd {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (A : Fin n → AddMonoid.End I) (h : H) (y : I) : I :=
  orderedEndProd A (fun i ↦ (eAdd.symm h i).val) y

/-- Definitional equality for `trivialActionBd`. -/
theorem trivialActionBd_def {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H]
    [AddCommGroup I] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (A : Fin n → AddMonoid.End I) :
    trivialActionBd eAdd A = fun h y ↦ orderedEndProd A (fun i ↦ (eAdd.symm h i).val) y := rfl

@[simp, grind =]
theorem trivialActionBd_apply {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H]
    [AddCommGroup I] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (A : Fin n → AddMonoid.End I) (h : H) (y : I) :
    trivialActionBd eAdd A h y = orderedEndProd A (fun i ↦ (eAdd.symm h i).val) y := rfl

/-- Evaluation of `trivialActionBd` on the basis element `addBasis eAdd i`. -/
theorem trivialActionBd_addBasis {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H]
    [AddCommGroup I] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {A : Fin n → AddMonoid.End I} (hA : ∀ i, A i ^ d i = 1) (i : Fin n) (y : I) :
    trivialActionBd eAdd A (addBasis eAdd i) y = A i y := by
  have hsingle : (fun j : Fin n ↦
      (eAdd.symm (addBasis eAdd i) j).val) = Pi.single i ((1 : ZMod (d i)).val) := by
    ext j; rw [addBasis_apply, eAdd.symm_apply_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, ZMod.val_zero]
  rw [trivialActionBd_apply, hsingle, orderedEndProd_single, ZMod.val_one_eq_one_mod,
    end_pow_mod (hA i), pow_one]

/-- Right action `y ⫢ h = ∑ i, λ_i • B_i y` defined in `[3.4]`. -/
def trivialActionYl {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (B : Fin n → AddMonoid.End I) (y : I) (h : H) : I :=
  ∑ i : Fin n, (eAdd.symm h i).val • B i y

/-- Definitional equality for `trivialActionYl`. -/
theorem trivialActionYl_def {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H]
    [AddCommGroup I] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (B : Fin n → AddMonoid.End I) :
    trivialActionYl eAdd B = fun y h ↦ ∑ i : Fin n, (eAdd.symm h i).val • B i y := rfl

@[simp, grind =]
theorem trivialActionYl_apply {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H]
    [AddCommGroup I] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (B : Fin n → AddMonoid.End I) (y : I) (h : H) :
    trivialActionYl eAdd B y h = ∑ i : Fin n, (eAdd.symm h i).val • B i y := rfl

/-- Evaluation of `trivialActionYl` on the basis element `addBasis eAdd i`. -/
theorem trivialActionYl_addBasis {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [AddCommMonoid H]
    [AddCommGroup I] (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {B : Fin n → AddMonoid.End I} (hB : ∀ i, d i • B i = 0) (y : I) (i : Fin n) :
    trivialActionYl eAdd B y (addBasis eAdd i) = B i y := by
  rw [trivialActionYl_apply, addBasis_apply, eAdd.symm_apply_apply, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
    have hsmul := congrArg (fun f : AddMonoid.End I ↦ f y) (end_nsmul_mod (hB i) 1)
    simpa [one_nsmul] using hsmul
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end OrderedProductAndActions

section PowerCommutationIdentities

private lemma mul_sub_mul_of_bracket {I : Type*} [AddCommGroup I] {A₁ B₁ : AddMonoid.End I}
    (h : B₁ * A₁ - A₁ * B₁ = B₁ * A₁ * B₁) : B₁ * (A₁ - A₁ * B₁) = A₁ * B₁ := by
  rw [mul_sub, ← mul_assoc]; exact sub_eq_of_eq_add (eq_add_of_sub_eq' h)

/-- Natural-exponent identity `[3.6]`: $(A_1 - A_1 B_1)^k = A_1^k (1 - k \cdot B_1)$. -/
theorem sub_mul_pow_eq_pow_mul_one_sub {I : Type*} [AddCommGroup I] {A₁ B₁ : AddMonoid.End I}
    (h : B₁ * A₁ - A₁ * B₁ = B₁ * A₁ * B₁) (k : ℕ) :
    (A₁ - A₁ * B₁) ^ k = A₁ ^ k * (1 - k • B₁) := by
  have hba : B₁ * (A₁ - A₁ * B₁) = A₁ * B₁ := mul_sub_mul_of_bracket h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, mul_assoc]
    have hstep : (1 - k • B₁) * (A₁ - A₁ * B₁) = A₁ * (1 - (k + 1) • B₁) := calc
      (1 - k • B₁) * (A₁ - A₁ * B₁)
        = (A₁ - A₁ * B₁) - k • (B₁ * (A₁ - A₁ * B₁)) := by rw [sub_mul, one_mul, smul_mul_assoc]
      _ = (A₁ - A₁ * B₁) - k • (A₁ * B₁) := by rw [hba]
      _ = A₁ * (1 - B₁) - A₁ * (k • B₁) := by rw [mul_sub, mul_one, mul_smul_comm]
      _ = A₁ * ((1 - B₁) - k • B₁) := by rw [← mul_sub]
      _ = A₁ * (1 - (k + 1) • B₁) := by congr 1; rw [succ_nsmul]; abel
    rw [hstep, mul_assoc]

/-- Integer-exponent identity `[3.6]`:
$(A_1 - A_1 B_1)^\lambda = A_1^\lambda (1 - \lambda \cdot B_1)$ for all $\lambda \in \mathbb{Z}$. -/
theorem sub_mul_zpow_eq_zpow_mul_one_sub {I : Type*} [AddCommGroup I]
    {A₁ B₁ : AddMonoid.End I} {d₁ : ℕ} [NeZero d₁]
    (uA uAB : (AddMonoid.End I)ˣ) (huA : (uA : AddMonoid.End I) = A₁)
    (huAB : (uAB : AddMonoid.End I) = A₁ - A₁ * B₁)
    (hAd : A₁ ^ d₁ = 1) (hBd : d₁ • B₁ = 0) (hABd : (A₁ - A₁ * B₁) ^ d₁ = 1)
    (hBr : B₁ * A₁ - A₁ * B₁ = B₁ * A₁ * B₁) (lam : ℤ) :
    ((uAB ^ lam : (AddMonoid.End I)ˣ) : AddMonoid.End I) =
      ((uA ^ lam : (AddMonoid.End I)ˣ) : AddMonoid.End I) * (1 - lam • B₁) := by
  rw [end_unit_zpow_eq_pow_zmodVal (huAB.symm ▸ hABd) lam,
    end_unit_zpow_eq_pow_zmodVal (huA.symm ▸ hAd) lam, huAB, huA,
    sub_mul_pow_eq_pow_mul_one_sub hBr (lam : ZMod d₁).val, ← natCast_zsmul,
    end_zsmul_zmodVal hBd lam]

private lemma orderedEndProd_mul_commute_sub {n : ℕ} {I : Type*} [AddCommGroup I]
    {A B : Fin n → AddMonoid.End I} {X : AddMonoid.End I}
    (hStep : ∀ i, A i * X = X * (A i - A i * B i)) (e : Fin n → ℕ) :
    orderedEndProd A e * X = X * orderedEndProd (fun i ↦ A i - A i * B i) e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderedEndProd_succ, orderedEndProd_succ]
    have hpow : ∀ (M N : AddMonoid.End I) (k : ℕ), M * X = X * N → M ^ k * X = X * N ^ k := by
      intro M N k hMN
      induction k with
      | zero => simp
      | succ k ihk => rw [pow_succ', mul_assoc, ihk, ← mul_assoc, hMN, mul_assoc, ← pow_succ']
    rw [mul_assoc, ih (fun i ↦ hStep i.succ), ← mul_assoc, hpow _ _ (e 0) (hStep 0), mul_assoc]

/-- Natural-exponent identity `[3.5]` (`concretamente`) over `Fin n`:
`orderedEndProd A e * (1 - ∑ i, e i • B i) = orderedEndProd (fun i ↦ A i - A i * B i) e`. -/
theorem orderedEndProd_mul_one_sub_sum_eq_sub_mul_nat {n : ℕ} {I : Type*} [AddCommGroup I]
    {A B : Fin n → AddMonoid.End I}
    (hSelf : ∀ i, B i * A i - A i * B i = B i * A i * B i)
    (hLt : ∀ i j, i < j → B i * A j - A j * B i = B i * A j * B j) (e : Fin n → ℕ) :
    orderedEndProd A e * (1 - ∑ i : Fin n, e i • B i) =
      orderedEndProd (fun i ↦ A i - A i * B i) e := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A' : Fin n → AddMonoid.End I := fun i ↦ A i.succ
    let B' : Fin n → AddMonoid.End I := fun i ↦ B i.succ
    let e' : Fin n → ℕ := fun i ↦ e i.succ
    have hIH : orderedEndProd A' e' * (1 - ∑ i : Fin n, e' i • B' i) =
        orderedEndProd (fun i ↦ A' i - A' i * B' i) e' :=
      ih (fun i ↦ hSelf i.succ) (fun i j hij ↦ hLt i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)) e'
    have hStep0 : ∀ i : Fin n, A' i * B 0 = B 0 * (A' i - A' i * B' i) := fun i ↦ by
      have hbr := hLt 0 i.succ (Fin.succ_pos i)
      rw [mul_sub, ← mul_assoc]; exact (sub_eq_of_eq_add' (eq_add_of_sub_eq hbr)).symm
    have hSwap := orderedEndProd_mul_commute_sub hStep0 e'
    let Q' : AddMonoid.End I := orderedEndProd (fun i ↦ A' i - A' i * B' i) e'
    rw [orderedEndProd_succ, orderedEndProd_succ, Fin.sum_univ_succ]
    have hsplit : (1 : AddMonoid.End I) - (e 0 • B 0 + ∑ i : Fin n, e' i • B' i) =
        -(e 0 • B 0) + (1 - ∑ i : Fin n, e' i • B' i) := by abel
    calc A 0 ^ e 0 * orderedEndProd A' e' * (1 - (e 0 • B 0 + ∑ i : Fin n, e' i • B' i))
        = A 0 ^ e 0 *
            (orderedEndProd A' e' * (-(e 0 • B 0) + (1 - ∑ i : Fin n, e' i • B' i))) := by
          rw [hsplit, mul_assoc]
      _ = A 0 ^ e 0 * (-(e 0 • (orderedEndProd A' e' * B 0)) +
            orderedEndProd A' e' * (1 - ∑ i : Fin n, e' i • B' i)) := by
          rw [mul_add, mul_neg, mul_smul_comm]
      _ = A 0 ^ e 0 * (-(e 0 • (B 0 * Q')) + Q') := by rw [hSwap, hIH]
      _ = (A 0 ^ e 0 * (1 - e 0 • B 0)) * Q' := by
          rw [mul_assoc, sub_mul, one_mul, smul_mul_assoc]; abel_nf
      _ = (A 0 - A 0 * B 0) ^ e 0 * Q' := by rw [sub_mul_pow_eq_pow_mul_one_sub (hSelf 0) (e 0)]

/-- Prefix-indexed natural-exponent identity `[3.5]`. -/
theorem orderedEndProd_take_mul_one_sub_sum_eq_sub_mul_nat {n : ℕ} {I : Type*} [AddCommGroup I]
    {A B : Fin n → AddMonoid.End I}
    (hSelf : ∀ i, B i * A i - A i * B i = B i * A i * B i)
    (hLt : ∀ i j, i < j → B i * A j - A j * B i = B i * A j * B j) (k : ℕ) (e : Fin n → ℕ) :
    orderedEndProd (fun i ↦ if i.1 < k then A i else 1) e *
        (1 - ∑ i : Fin n, if i.1 < k then e i • B i else 0) =
      orderedEndProd (fun i ↦ if i.1 < k then A i - A i * B i else 1) e := by
  let e' : Fin n → ℕ := fun i ↦ if i.1 < k then e i else 0
  have h1 : orderedEndProd (fun i ↦ if i.1 < k then A i else 1) e = orderedEndProd A e' :=
    orderedEndProd_congr_pow fun i ↦ by by_cases hi : i.1 < k <;> simp [e', hi]
  have h2 : orderedEndProd (fun i ↦ if i.1 < k then A i - A i * B i else 1) e =
      orderedEndProd (fun i ↦ A i - A i * B i) e' :=
    orderedEndProd_congr_pow fun i ↦ by by_cases hi : i.1 < k <;> simp [e', hi]
  have h3 : (∑ i : Fin n, if i.1 < k then e i • B i else 0) = ∑ i : Fin n, e' i • B i :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < k <;> simp [e', hi]
  rw [h1, h2, h3]
  exact orderedEndProd_mul_one_sub_sum_eq_sub_mul_nat hSelf hLt e'

/-- Integer-exponent identity `[3.5]` for all `λ : Fin n → ℤ` and
`k ≤ n` under `IsTrivialActionEndos d A B`. -/
theorem orderedEndProd_take_mul_one_sub_sum_eq_sub_mul_int {n : ℕ} {I : Type*} [AddCommGroup I]
    {d : Fin n → ℕ} [∀ i, NeZero (d i)] {A B : Fin n → AddMonoid.End I}
    (hEnd : IsTrivialActionEndos d A B) (k : ℕ) (lam : Fin n → ℤ) :
    orderedEndProd (fun i ↦ if i.1 < k then A i else 1)
        (fun i ↦ (lam i : ZMod (d i)).val) *
        (1 - ∑ i : Fin n, if i.1 < k then lam i • B i else 0) =
      orderedEndProd (fun i ↦ if i.1 < k then A i - A i * B i else 1)
        (fun i ↦ (lam i : ZMod (d i)).val) := by
  have hsum : (∑ i : Fin n, if i.1 < k then lam i • B i else 0) =
      ∑ i : Fin n, if i.1 < k then (lam i : ZMod (d i)).val • B i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i.1 < k
      · have heq : ((lam i : ZMod (d i)).val : ℕ) • B i = lam i • B i := by
          rw [← natCast_zsmul, end_zsmul_zmodVal (hEnd.nsmul_eq_zero i) (lam i)]
        simp [hi, heq]
      · simp [hi]
  rw [hsum]
  exact orderedEndProd_take_mul_one_sub_sum_eq_sub_mul_nat
    (fun i ↦ hEnd.bracket_self i) (fun i j hij ↦ hEnd.bracket_of_lt hij) k
    (fun i ↦ (lam i : ZMod (d i)).val)

end PowerCommutationIdentities

section CharacterizationTheorem

/-- Forward direction of Proposition `\label{caracterizacion}`: if $H$ is a trivial left brace
with additive presentation $e_{\mathrm{add}}$ and $(A, B)$ satisfies `IsTrivialActionEndos`, then
`trivialActionBd eAdd A` and `trivialActionYl eAdd B` form an admissible extension action pair. -/
theorem isExtensionAction_trivialAction {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {A B : Fin n → AddMonoid.End I} (hEnd : IsTrivialActionEndos d A B) :
    LeftBrace.IsExtensionAction H I (trivialActionBd eAdd A) (trivialActionYl eAdd B) := by
  let bd := trivialActionBd eAdd A
  let yl := trivialActionYl eAdd B
  let C : Fin n → AddMonoid.End I := fun i ↦ A i - A i * B i
  have hbd_mul : ∀ l h y, bd (l * h) y = bd h (bd l y) := fun l h y ↦ by
    dsimp only [bd]
    rw [LeftBrace.isTrivial_iff.mp hTriv l h, trivialActionBd_apply, trivialActionBd_apply,
      trivialActionBd_apply, add_comm l h, map_add]
    change orderedEndProd A (fun i ↦ (eAdd.symm h i + eAdd.symm l i).val) y =
      orderedEndProd A (fun i ↦ (eAdd.symm h i).val)
        (orderedEndProd A (fun i ↦ (eAdd.symm l i).val) y)
    rw [orderedEndProd_zmod_add hEnd.pow_eq_one hEnd.commute]; rfl
  have hbd_add : ∀ h y z, bd h (y + z) = bd h y + bd h z := fun h y z ↦ by
    dsimp only [bd]; simp [map_add]
  have hbd_zero : ∀ y, bd 0 y = y := fun y ↦ by
    dsimp only [bd]
    have h0 : (fun i : Fin n ↦ (eAdd.symm 0 i).val) = 0 := by ext i; simp
    rw [trivialActionBd_apply, h0, orderedEndProd_zero_exp]; rfl
  have hyl_add_right : ∀ y h l, yl y (h + l) = yl y h + yl y l := fun y h l ↦ by
    dsimp only [yl]
    simp only [trivialActionYl_apply, map_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ZMod.val_add]
    have hmod := congrArg (fun f : AddMonoid.End I ↦ f y)
      (end_nsmul_mod (hEnd.nsmul_eq_zero i) ((eAdd.symm h i).val + (eAdd.symm l i).val))
    change (((eAdd.symm h i).val + (eAdd.symm l i).val) % d i) • B i y =
      ((eAdd.symm h i).val + (eAdd.symm l i).val) • B i y at hmod
    rw [hmod, add_nsmul]
  have hyl_zero_left : ∀ h, yl 0 h = 0 := fun h ↦ by dsimp only [yl]; simp [trivialActionYl_apply]
  have hext_eq : ∀ y h, LeftBrace.extRightAction bd yl y h =
      orderedEndProd C (fun i ↦ (eAdd.symm h i).val) y := fun y h ↦ by
    rw [LeftBrace.extRightAction_apply]
    have hid : y - yl y h = (1 - ∑ i : Fin n, (eAdd.symm h i).val • B i) y := by
      change y - ∑ i : Fin n, (eAdd.symm h i).val • B i y =
        y - (∑ i : Fin n, (eAdd.symm h i).val • B i) y
      congr 1
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (eAdd.symm h i).val • B i y + ∑ x ∈ s, (eAdd.symm h x).val • B x y =
          ((eAdd.symm h i).val • B i) y + (∑ x ∈ s, (eAdd.symm h x).val • B x) y
        rw [ih]; rfl
    change orderedEndProd A (fun i ↦ (eAdd.symm h i).val) (y - yl y h) = _
    rw [hid]
    change (orderedEndProd A (fun i ↦ (eAdd.symm h i).val) *
      (1 - ∑ i : Fin n, (eAdd.symm h i).val • B i)) y = _
    rw [orderedEndProd_mul_one_sub_sum_eq_sub_mul_nat
      (fun i ↦ hEnd.bracket_self i) (fun i j hij ↦ hEnd.bracket_of_lt hij)]
  rw [LeftBrace.isExtensionAction_def]
  refine ⟨⟨fun y h l ↦ ?_, fun y z h ↦ ?_, fun y ↦ ?_⟩, ⟨hbd_mul, hbd_add, hbd_zero⟩,
    ⟨fun y h l ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [hext_eq, hext_eq, hext_eq, LeftBrace.isTrivial_iff.mp hTriv h l, add_comm h l, map_add]
    change orderedEndProd C (fun i ↦ (eAdd.symm l i + eAdd.symm h i).val) y =
      orderedEndProd C (fun i ↦ (eAdd.symm l i).val)
        (orderedEndProd C (fun i ↦ (eAdd.symm h i).val) y)
    rw [orderedEndProd_zmod_add hEnd.sub_mul_pow_eq_one hEnd.commute_sub_mul]; rfl
  · rw [hext_eq, hext_eq, hext_eq, map_add]
  · rw [hext_eq]
    have h0 : (fun i : Fin n ↦ (eAdd.symm 0 i).val) = 0 := by ext i; simp
    rw [h0, orderedEndProd_zero_exp]; rfl
  · change (y - yl y (h + l)) + y = (y - yl y h) + (y - yl y l); rw [hyl_add_right]; abel
  · change 0 - yl 0 h = 0; rw [hyl_zero_left, sub_zero]

/-- Endomorphism $A_i(y) := e_i \blackdiamond y$ extracted from `LeftBrace.IsExtensionAction`. -/
def endA {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i : Fin n) : AddMonoid.End I :=
  AddMonoidHom.mk' (bd (addBasis eAdd i)) (hAct.bd_add _)

/-- Definitional equality for `endA`. -/
theorem endA_def {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i : Fin n) :
    endA eAdd hAct i = AddMonoidHom.mk' (bd (addBasis eAdd i)) (hAct.bd_add _) := rfl

@[simp, grind =]
theorem endA_apply {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i : Fin n) (y : I) :
    endA eAdd hAct i y = bd (addBasis eAdd i) y := rfl

/-- Endomorphism $B_i(y) := y \Yleft e_i$ extracted from `LeftBrace.IsExtensionAction`. -/
def endB {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i : Fin n) : AddMonoid.End I :=
  AddMonoidHom.mk' (fun y ↦ yl y (addBasis eAdd i)) (fun y z ↦ hAct.yl_add_left y z _)

/-- Definitional equality for `endB`. -/
theorem endB_def {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i : Fin n) :
    endB eAdd hAct i =
      AddMonoidHom.mk' (fun y ↦ yl y (addBasis eAdd i)) (fun y z ↦ hAct.yl_add_left y z _) := rfl

@[simp, grind =]
theorem endB_apply {n : ℕ} {d : Fin n → ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i : Fin n) (y : I) :
    endB eAdd hAct i y = yl y (addBasis eAdd i) := rfl

private lemma bdEnd_sum_smul {n : ℕ} {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    (φ : H → AddMonoid.End I) (h0 : φ 0 = 1) (hadd : ∀ a b, φ (a + b) = φ a * φ b)
    (f : Fin n → H) (e : Fin n → ℕ) :
    φ (∑ i : Fin n, e i • f i) = orderedEndProd (fun i ↦ φ (f i)) e := by
  have hnsmul : ∀ (k : ℕ) (a : H), φ (k • a) = φ a ^ k := fun k a ↦ by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [succ_nsmul, hadd, ih, pow_succ]
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Fin.sum_univ_succ, hadd, hnsmul, ih, orderedEndProd_succ]

private def extRightEnd {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (h : H) : AddMonoid.End I :=
  AddMonoidHom.mk' (fun y ↦ LeftBrace.extRightAction bd yl y h)
    (fun y z ↦ hAct.1.2.1 y z h)

private lemma addBasis_nsmul_eq_zero {n : ℕ} {d : Fin n → ℕ} {H : Type*} [AddCommMonoid H]
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) : d i • addBasis eAdd i = 0 := by
  rw [addBasis_apply, ← map_nsmul]; convert map_zero eAdd; ext j
  by_cases hji : j = i
  · subst hji; simp [nsmul_eq_mul]
  · simp [hji]

/-- Full commutativity `[A_i, A_j] = 0` for all `i, j` from `IsExtensionAction`. -/
theorem endA_commute_of_isExtensionAction {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i j : Fin n) :
    Commute (endA eAdd hAct i) (endA eAdd hAct j) := by
  ext y
  change bd (addBasis eAdd i) (bd (addBasis eAdd j) y) =
    bd (addBasis eAdd j) (bd (addBasis eAdd i) y)
  rw [← hAct.bd_mul, ← hAct.bd_mul, LeftBrace.isTrivial_iff.mp hTriv,
    LeftBrace.isTrivial_iff.mp hTriv, add_comm]

/-- Full commutativity `[A_i - A_i B_i, A_j - A_j B_j] = 0` for all `i, j` from
`IsExtensionAction`. -/
theorem endA_sub_mul_commute_of_isExtensionAction {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i j : Fin n) :
    Commute (endA eAdd hAct i - endA eAdd hAct i * endB eAdd hAct i)
      (endA eAdd hAct j - endA eAdd hAct j * endB eAdd hAct j) := by
  ext y
  have heq : ∀ k z, (endA eAdd hAct k - endA eAdd hAct k * endB eAdd hAct k) z =
      LeftBrace.extRightAction bd yl z (addBasis eAdd k) := fun k z ↦ by
    rw [LeftBrace.extRightAction_apply]
    change endA eAdd hAct k z - endA eAdd hAct k (endB eAdd hAct k z) = _
    rw [endA_apply, endA_apply, endB_apply, hAct.bd_sub]
  change (endA eAdd hAct i - endA eAdd hAct i * endB eAdd hAct i)
      ((endA eAdd hAct j - endA eAdd hAct j * endB eAdd hAct j) y) =
    (endA eAdd hAct j - endA eAdd hAct j * endB eAdd hAct j)
      ((endA eAdd hAct i - endA eAdd hAct i * endB eAdd hAct i) y)
  rw [heq, heq, heq, heq, ← hAct.1.1, ← hAct.1.1, LeftBrace.isTrivial_iff.mp hTriv,
    LeftBrace.isTrivial_iff.mp hTriv, add_comm]

/-- Full bracket relation `[B_i, A_j] = B_i * A_j * B_j` for all `i, j` from
`IsExtensionAction`. -/
theorem endB_mul_endA_sub_eq_of_isExtensionAction {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (i j : Fin n) :
    endB eAdd hAct i * endA eAdd hAct j - endA eAdd hAct j * endB eAdd hAct i =
      endB eAdd hAct i * endA eAdd hAct j * endB eAdd hAct j := by
  apply sub_eq_of_eq_add; ext y
  have hcomp := hAct.yl_bd_eq (addBasis eAdd j) (addBasis eAdd i) y
  rw [hTriv.lambda_apply] at hcomp
  change yl (bd (addBasis eAdd j) y) (addBasis eAdd i) =
    yl (bd (addBasis eAdd j) (yl y (addBasis eAdd j))) (addBasis eAdd i) +
      bd (addBasis eAdd j) (yl y (addBasis eAdd i))
  rw [hcomp, add_comm]

/-- Converse direction of Proposition `\label{caracterizacion}`: every admissible extension action
pair `(bd, yl)` on a trivial left brace $H$ induces endomorphisms `endA` and `endB` satisfying
`IsTrivialActionEndos`. -/
theorem isTrivialActionEndos_of_isExtensionAction {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    IsTrivialActionEndos d (endA eAdd hAct) (endB eAdd hAct) := by
  let bdEnd : H → AddMonoid.End I := fun h ↦ AddMonoidHom.mk' (bd h) (hAct.bd_add h)
  have hbd_pow : ∀ (h : H) (k : ℕ), bdEnd h ^ k = bdEnd (k • h) := fun h k ↦ by
    induction k with
    | zero => ext y; change (1 : AddMonoid.End I) y = bd (0 • h) y; simp [hAct.bd_zero_left]
    | succ k ih =>
      ext y; rw [pow_succ']
      change bd h ((bdEnd h ^ k) y) = bd ((k + 1) • h) y
      rw [ih, succ_nsmul]; change bd h (bd (k • h) y) = bd (k • h + h) y
      rw [← LeftBrace.isTrivial_iff.mp hTriv, hAct.bd_mul]
  let rtEnd : H → AddMonoid.End I := fun h ↦ extRightEnd hAct h
  have hrt_pow : ∀ (h : H) (k : ℕ), rtEnd h ^ k = rtEnd (k • h) := fun h k ↦ by
    induction k with
    | zero =>
      ext y; change (1 : AddMonoid.End I) y = LeftBrace.extRightAction bd yl y (0 • h)
      rw [zero_smul, hAct.1.2.2]; rfl
    | succ k ih =>
      ext y; rw [pow_succ']
      change LeftBrace.extRightAction bd yl ((rtEnd h ^ k) y) h =
        LeftBrace.extRightAction bd yl y ((k + 1) • h)
      rw [ih, succ_nsmul]
      change LeftBrace.extRightAction bd yl (LeftBrace.extRightAction bd yl y (k • h)) h =
        LeftBrace.extRightAction bd yl y (k • h + h)
      rw [← LeftBrace.isTrivial_iff.mp hTriv, hAct.1.1]
  rw [isTrivialActionEndos_iff]
  refine ⟨fun i ↦ ?_, fun i j _ ↦ endA_commute_of_isExtensionAction hTriv eAdd hAct i j,
    fun i ↦ ?_, fun i ↦ ?_,
    fun i j _ ↦ endA_sub_mul_commute_of_isExtensionAction hTriv eAdd hAct i j,
    fun i ↦ endB_mul_endA_sub_eq_of_isExtensionAction hTriv eAdd hAct i i,
    fun i j _ ↦ endB_mul_endA_sub_eq_of_isExtensionAction hTriv eAdd hAct i j⟩
  · change bdEnd (addBasis eAdd i) ^ d i = 1
    rw [hbd_pow, addBasis_nsmul_eq_zero]; ext y; exact hAct.bd_zero_left y
  · ext y; change d i • (endB eAdd hAct i y) = 0
    rw [endB_apply, ← hAct.yl_nsmul_right, addBasis_nsmul_eq_zero, hAct.yl_zero_right]
  · have hsub : endA eAdd hAct i - endA eAdd hAct i * endB eAdd hAct i =
        rtEnd (addBasis eAdd i) := by
      ext y
      change bd (addBasis eAdd i) y - bd (addBasis eAdd i) (yl y (addBasis eAdd i)) =
        LeftBrace.extRightAction bd yl y (addBasis eAdd i)
      rw [LeftBrace.extRightAction_apply, hAct.bd_sub]
    rw [hsub, hrt_pow, addBasis_nsmul_eq_zero]; ext y
    change LeftBrace.extRightAction bd yl y 0 = (1 : AddMonoid.End I) y
    rw [hAct.1.2.2]; rfl

/-- Reconstruction of `bd` from `endA eAdd hAct` via `trivialActionBd`. -/
theorem trivialActionBd_endA {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    trivialActionBd eAdd (endA eAdd hAct) = bd := by
  let bdEnd : H → AddMonoid.End I := fun h ↦ AddMonoidHom.mk' (bd h) (hAct.bd_add h)
  have h0 : bdEnd 0 = 1 := by ext y; exact hAct.bd_zero_left y
  have hadd : ∀ a b, bdEnd (a + b) = bdEnd a * bdEnd b := fun a b ↦ by
    ext y; change bd (a + b) y = bd a (bd b y)
    rw [add_comm a b, ← LeftBrace.isTrivial_iff.mp hTriv b a, hAct.bd_mul]
  ext h y; rw [trivialActionBd_apply]
  have hprod : orderedEndProd (endA eAdd hAct) (fun i ↦ (eAdd.symm h i).val) =
      bdEnd (∑ i : Fin n, (eAdd.symm h i).val • addBasis eAdd i) :=
    (bdEnd_sum_smul bdEnd h0 hadd (addBasis eAdd) (fun i ↦ (eAdd.symm h i).val)).symm
  rw [hprod, sum_zmodVal_smul_addBasis, eAdd.apply_symm_apply]; rfl

/-- Reconstruction of `yl` from `endB eAdd hAct` via `trivialActionYl`. -/
theorem trivialActionYl_endB {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    trivialActionYl eAdd (endB eAdd hAct) = yl := by
  ext y h; rw [trivialActionYl_apply]
  let ylR : H →+ I := AddMonoidHom.mk' (fun l ↦ yl y l) (fun l m ↦ hAct.yl_add_right y l m)
  calc ∑ i : Fin n, (eAdd.symm h i).val • endB eAdd hAct i y
      = ∑ i : Fin n, ylR ((eAdd.symm h i).val • addBasis eAdd i) :=
          Finset.sum_congr rfl fun i _ ↦ (map_nsmul ylR _ _).symm
    _ = ylR (∑ i : Fin n, (eAdd.symm h i).val • addBasis eAdd i) := (map_sum ylR _ _).symm
    _ = yl y h := by rw [sum_zmodVal_smul_addBasis, eAdd.apply_symm_apply]; rfl

/-- Reconstruction of `A` from `trivialActionBd eAdd A` via `endA`. -/
theorem endA_trivialActionBd {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {A B : Fin n → AddMonoid.End I} (hEnd : IsTrivialActionEndos d A B) :
    endA eAdd (isExtensionAction_trivialAction hTriv eAdd hEnd) = A := by
  ext i y; rw [endA_apply, trivialActionBd_addBasis eAdd hEnd.pow_eq_one]

/-- Reconstruction of `B` from `trivialActionYl eAdd B` via `endB`. -/
theorem endB_trivialActionYl {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    {A B : Fin n → AddMonoid.End I} (hEnd : IsTrivialActionEndos d A B) :
    endB eAdd (isExtensionAction_trivialAction hTriv eAdd hEnd) = B := by
  ext i y; rw [endB_apply, trivialActionYl_addBasis eAdd hEnd.nsmul_eq_zero]

/-- Explicit bijection between endomorphism pairs $(A, B)$ satisfying `IsTrivialActionEndos d A B`
and admissible extension action pairs $(\blackdiamond, \Yleft)$ on a trivial left brace $H$ with
additive presentation $e_{\mathrm{add}} : (\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z})
\simeq_+ H$. -/
def trivialActionEquivIsExtensionAction {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) :
    {p : (Fin n → AddMonoid.End I) × (Fin n → AddMonoid.End I) //
      IsTrivialActionEndos d p.1 p.2} ≃
    {p : (H → I → I) × (I → H → I) // LeftBrace.IsExtensionAction H I p.1 p.2} where
  toFun p := ⟨(trivialActionBd eAdd p.1.1, trivialActionYl eAdd p.1.2),
    isExtensionAction_trivialAction hTriv eAdd p.2⟩
  invFun q := ⟨(endA eAdd q.2, endB eAdd q.2),
    isTrivialActionEndos_of_isExtensionAction hTriv eAdd q.2⟩
  left_inv p := Subtype.ext <| Prod.ext
    (endA_trivialActionBd hTriv eAdd p.2) (endB_trivialActionYl hTriv eAdd p.2)
  right_inv q := Subtype.ext <| Prod.ext
    (trivialActionBd_endA hTriv eAdd q.2) (trivialActionYl_endB eAdd q.2)

/-- Definitional equality for `trivialActionEquivIsExtensionAction`. -/
theorem trivialActionEquivIsExtensionAction_def {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) :
    trivialActionEquivIsExtensionAction (I := I) hTriv eAdd =
      { toFun := fun p ↦ ⟨(trivialActionBd eAdd p.1.1, trivialActionYl eAdd p.1.2),
          isExtensionAction_trivialAction hTriv eAdd p.2⟩
        invFun := fun q ↦ ⟨(endA eAdd q.2, endB eAdd q.2),
          isTrivialActionEndos_of_isExtensionAction hTriv eAdd q.2⟩
        left_inv := fun p ↦ Subtype.ext <| Prod.ext
          (endA_trivialActionBd hTriv eAdd p.2) (endB_trivialActionYl hTriv eAdd p.2)
        right_inv := fun q ↦ Subtype.ext <| Prod.ext
          (trivialActionBd_endA hTriv eAdd q.2) (trivialActionYl_endB eAdd q.2) } := rfl

@[simp, grind =]
theorem trivialActionEquivIsExtensionAction_apply {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (p : {p : (Fin n → AddMonoid.End I) × (Fin n → AddMonoid.End I) //
      IsTrivialActionEndos d p.1 p.2}) :
    (trivialActionEquivIsExtensionAction hTriv eAdd p).1 =
      (trivialActionBd eAdd p.1.1, trivialActionYl eAdd p.1.2) := rfl

@[simp, grind =]
theorem trivialActionEquivIsExtensionAction_symm_apply {n : ℕ} {d : Fin n → ℕ} {H I : Type*}
    [LeftBrace H] [AddCommGroup I] [∀ i, NeZero (d i)]
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (q : {p : (H → I → I) × (I → H → I) // LeftBrace.IsExtensionAction H I p.1 p.2}) :
    ((trivialActionEquivIsExtensionAction hTriv eAdd).symm q).1 =
      (endA eAdd q.2, endB eAdd q.2) := rfl

end CharacterizationTheorem

section Witnesses

/-- Positive non-vacuity witness: on $I = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
and $d = (2, 2)$, there exist endomorphisms $(A, B)$ satisfying `IsTrivialActionEndos d A B` with
$A \ne 1$, $B \ne 0$, and $[B_0, A_1] \ne 0$. -/
theorem exists_nontrivial_isTrivialActionEndos :
    ∃ (n : ℕ) (d : Fin n → ℕ) (I : Type) (instI : AddCommGroup I)
      (A B : Fin n → @AddMonoid.End I instI.toAddZeroClass.toAddZero),
      Nontrivial I ∧ (∀ i, NeZero (d i)) ∧
        @IsTrivialActionEndos n I instI d A B ∧ B ≠ 0 ∧ A ≠ 1 ∧
        ∃ (i j : Fin n), i < j ∧ B i * A j - A j * B i ≠ 0 := by
  let V := ZMod 2 × ZMod 2
  let swapEnd : AddMonoid.End V :=
    AddMonoidHom.mk' (fun v : V ↦ (v.2, v.1)) (fun x y ↦ by ext <;> rfl)
  let shearEnd : AddMonoid.End V :=
    AddMonoidHom.mk' (fun v : V ↦ (v.2, v.1 + v.2)) (fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ by
      ext <;> [rfl; (change (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂); abel)])
  let d : Fin 2 → ℕ := ![2, 2]
  let A : Fin 2 → AddMonoid.End V := fun _ ↦ swapEnd
  let B : Fin 2 → AddMonoid.End V := fun _ ↦ shearEnd
  have hnt : Nontrivial V := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
  have hneZ : ∀ i : Fin 2, NeZero (d i) := fun i ↦ by fin_cases i <;> exact ⟨by decide⟩
  have hswap2 : swapEnd * swapEnd = 1 := by ext ⟨x, y⟩ <;> rfl
  have h2V : ∀ v : V, (2 : ℕ) • v = 0 := fun ⟨x, y⟩ ↦ by
    ext
    · change (2 : ℕ) • x = 0; revert x; decide
    · change (2 : ℕ) • y = 0; revert y; decide
  have hsub2 : (swapEnd - swapEnd * shearEnd) * (swapEnd - swapEnd * shearEnd) = 1 := by
    ext ⟨x, y⟩
    · change ((swapEnd - swapEnd * shearEnd) ((swapEnd - swapEnd * shearEnd) (x, y))).1 = x
      revert x y; decide
    · change ((swapEnd - swapEnd * shearEnd) ((swapEnd - swapEnd * shearEnd) (x, y))).2 = y
      revert x y; decide
  have hbr : shearEnd * swapEnd - swapEnd * shearEnd = shearEnd * swapEnd * shearEnd := by
    ext ⟨x, y⟩ <;> [revert x y; revert x y] <;> decide
  have hEnd : IsTrivialActionEndos d A B := by
    rw [isTrivialActionEndos_iff]
    refine ⟨fun i ↦ ?_, fun _ _ _ ↦ Commute.refl _, fun i ↦ ?_, fun i ↦ ?_,
      fun _ _ _ ↦ Commute.refl _, fun _ ↦ hbr, fun _ _ _ ↦ hbr⟩
    · fin_cases i <;> simpa [d, A, pow_two] using hswap2
    · fin_cases i <;> ext ⟨x, y⟩ <;>
        [exact (congrArg Prod.fst (h2V (shearEnd (x, y))) :);
         exact (congrArg Prod.snd (h2V (shearEnd (x, y))) :);
         exact (congrArg Prod.fst (h2V (shearEnd (x, y))) :);
         exact (congrArg Prod.snd (h2V (shearEnd (x, y))) :)]
    · fin_cases i <;> simpa [d, A, B, pow_two] using hsub2
  refine ⟨2, d, V, inferInstance, A, B, hnt, hneZ, hEnd, ?_, ?_, ⟨0, 1, by decide, ?_⟩⟩
  · intro h0; have hv := congrFun (congrArg DFunLike.coe (congrFun h0 0)) (1, 0); revert hv; decide
  · intro h1; have hv := congrFun (congrArg DFunLike.coe (congrFun h1 0)) (1, 0); revert hv; decide
  · intro hbr0; have hv := congrFun (congrArg DFunLike.coe hbr0) (1, 0); revert hv; decide

/-- Negative sharpness witness: on $I = \mathbb{Z}/8\mathbb{Z}$ and $d = (4)$, $(A, B) = (1, 2)$
satisfies `[3.1]–[3.2]` yet violates the self-bracket `[3.3]` ($B_0 A_0 - A_0 B_0 = B_0 A_0 B_0$).
-/
theorem exists_nontrivial_not_isTrivialActionEndos_bracket_self :
    ∃ (n : ℕ) (d : Fin n → ℕ) (I : Type) (instI : AddCommGroup I)
      (A B : Fin n → @AddMonoid.End I instI.toAddZeroClass.toAddZero),
      Nontrivial I ∧ (∀ i, NeZero (d i)) ∧
        (∀ i, A i ^ d i = 1) ∧ (∀ i j, i < j → Commute (A i) (A j)) ∧
        (∀ i, d i • B i = 0) ∧ (∀ i, (A i - A i * B i) ^ d i = 1) ∧
        (∀ i j, i < j → Commute (A i - A i * B i) (A j - A j * B j)) ∧
        ¬ @IsTrivialActionEndos n I instI d A B := by
  let d : Fin 1 → ℕ := ![4]
  let A : Fin 1 → AddMonoid.End (ZMod 8) := fun _ ↦ 1
  let B : Fin 1 → AddMonoid.End (ZMod 8) := fun _ ↦ 2
  have h4_2 : (4 : ℕ) • (2 : AddMonoid.End (ZMod 8)) = 0 := by
    ext x; change (4 : ℕ) • ((2 : ℕ) • x) = 0; revert x; decide
  have hsub4 : ((1 : AddMonoid.End (ZMod 8)) - 1 * 2) ^ 4 = 1 := by
    rw [one_mul]
    have hm : (1 : AddMonoid.End (ZMod 8)) - 2 = -1 := by
      ext x; change x - (2 : ℕ) • x = -x; rw [two_nsmul]; abel
    have hm2 : ((-1 : AddMonoid.End (ZMod 8)) ^ 2) = 1 := by
      ext x; rw [pow_two]; exact neg_neg x
    rw [hm, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hm2, one_pow]
  refine ⟨1, d, ZMod 8, inferInstance, A, B, ⟨⟨0, 1, by decide⟩⟩,
    fun i ↦ by fin_cases i; exact ⟨by decide⟩, fun i ↦ by fin_cases i; simp [d, A],
    fun i j hij ↦ absurd hij (by omega), fun i ↦ by fin_cases i; exact h4_2,
    fun i ↦ by fin_cases i; exact hsub4, fun i j hij ↦ absurd hij (by omega), fun hEnd ↦ ?_⟩
  have hbr := hEnd.bracket_self 0
  have h0 : (0 : AddMonoid.End (ZMod 8)) 1 = ((2 : AddMonoid.End (ZMod 8)) * 2) 1 :=
    congrArg (fun f : AddMonoid.End (ZMod 8) ↦ f 1) (by simpa [A, B, sub_self, mul_one] using hbr)
  have h1 : (0 : ZMod 8) = 2 * 2 := by simpa using h0
  revert h1; decide

/-- Negative sharpness witness: on $I = \mathrm{Fin}\,4 \to \mathbb{Z}/2\mathbb{Z}$ and
$d = (2, 2)$, $(A, B)$ satisfies `[3.1]`, `[3.2]`, and the diagonal bracket `[3.3]` ($i = j$),
yet fails the off-diagonal bracket `[3.3]` ($0 < 1$) and therefore fails
`IsTrivialActionEndos d A B`. -/
theorem exists_nontrivial_not_isTrivialActionEndos_bracket_lt :
    ∃ (n : ℕ) (d : Fin n → ℕ) (I : Type) (instI : AddCommGroup I)
      (A B : Fin n → @AddMonoid.End I instI.toAddZeroClass.toAddZero),
      Nontrivial I ∧ (∀ i, NeZero (d i)) ∧
        (∀ i, A i ^ d i = 1) ∧ (∀ i j, i < j → Commute (A i) (A j)) ∧
        (∀ i, d i • B i = 0) ∧ (∀ i, (A i - A i * B i) ^ d i = 1) ∧
        (∀ i j, i < j → Commute (A i - A i * B i) (A j - A j * B j)) ∧
        (∀ i, B i * A i - A i * B i = B i * A i * B i) ∧
        ¬ @IsTrivialActionEndos n I instI d A B := by
  let V := Fin 4 → ZMod 2
  let b0 : AddMonoid.End V :=
    AddMonoidHom.mk' (fun f ↦ ![0, f 0, 0, f 2]) (fun x y ↦ by ext i; fin_cases i <;> rfl)
  let b1 : AddMonoid.End V :=
    AddMonoidHom.mk' (fun f ↦ ![0, 0, f 0, f 1]) (fun x y ↦ by ext i; fin_cases i <;> rfl)
  let d : Fin 2 → ℕ := ![2, 2]
  let A : Fin 2 → AddMonoid.End V := fun _ ↦ 1
  let B : Fin 2 → AddMonoid.End V := ![b0, b1]
  have hb00 : b0 * b0 = 0 := by ext f i; fin_cases i <;> rfl
  have hb11 : b1 * b1 = 0 := by ext f i; fin_cases i <;> rfl
  have hb01 : b0 * b1 = b1 * b0 := by ext f i; fin_cases i <;> rfl
  have h2V : ∀ f : V, (2 : ℕ) • f = 0 := fun f ↦ by
    ext i; change (2 : ℕ) • f i = 0; generalize f i = x; revert x; decide
  have h2B : ∀ i : Fin 2, d i • B i = 0 := fun i ↦ by
    fin_cases i <;> ext f j <;> exact congrFun (h2V _) j
  refine ⟨2, d, V, inferInstance, A, B, ⟨⟨0, fun _ ↦ 1, by decide⟩⟩,
    fun i ↦ by fin_cases i <;> exact ⟨by decide⟩, fun i ↦ by fin_cases i <;> simp [d, A],
    fun _ _ _ ↦ Commute.refl _, h2B, fun i ↦ ?_, fun i j _ ↦ ?_, fun i ↦ ?_, fun hEnd ↦ ?_⟩
  · have h2Bi : (2 : ℕ) • B i = 0 := by fin_cases i <;> [exact h2B 0; exact h2B 1]
    have hsq : (1 - B i) ^ 2 = 1 := by
      have hsq_mul : (1 - B i) * (1 - B i) = 1 - (B i + B i) + B i * B i := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]; abel
      have hBB : B i * B i = 0 := by fin_cases i <;> [exact hb00; exact hb11]
      rw [pow_two, hsq_mul, ← two_nsmul, h2Bi, sub_zero, hBB, add_zero]
    fin_cases i <;> simpa [d, A] using hsq
  · change Commute (1 - B i) (1 - B j)
    have hBB : B i * B j = B j * B i := by
      fin_cases i <;> fin_cases j <;> [rfl; exact hb01; exact hb01.symm; rfl]
    rw [Commute, SemiconjBy, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, mul_sub,
      mul_one, sub_mul, one_mul, hBB]
  · fin_cases i
    · simpa [A, B, sub_self, mul_one] using hb00.symm
    · simpa [A, B, sub_self, mul_one] using hb11.symm
  · have hbr := hEnd.bracket_of_lt (show (0 : Fin 2) < 1 by decide)
    have h0 : (b0 * b1) ![1, 0, 0, 0] 3 = 0 := by
      have h' : (0 : AddMonoid.End V) = b0 * b1 := by simpa [A, B, sub_self, mul_one] using hbr
      exact (congrFun (congrFun (congrArg DFunLike.coe h') ![1, 0, 0, 0]) 3).symm
    revert h0; decide

end Witnesses

end Papers.arxiv_2506_12341
