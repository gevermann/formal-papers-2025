module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Clément, "Structure groups and
   second homology groups of linear Alexander quandles", arXiv:2510.00830,
   https://arxiv.org/abs/2510.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.EnvelopingOrbit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2510_00830.ExtensionCocycle
public import Papers.arxiv_2510_00830.LinearPullback

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Normal Form for Linear Alexander Quandles

Formalization of Section 4.1 (`main.tex:720-867`) and Introduction Theorem 2 (`main.tex:173-180`)
of *Structure groups and second homology groups of linear Alexander quandles*
(`arXiv:2510.00830v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_00830.linearOrbitEquivZMod`,
  `Papers.arxiv_2510_00830.linearOrbitEquivFin`,
  `Papers.arxiv_2510_00830.abMulHom`, `Papers.arxiv_2510_00830.abVec`,
  `Papers.arxiv_2510_00830.abAddHom`,
  `Papers.arxiv_2510_00830.abelianizationLinearEquiv`,
  `Papers.arxiv_2510_00830.sum_abVec_eq_degHom`: orbit parameterizations and abelianization
  $\mathrm{As}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T))_{\mathrm{Ab}} \cong \mathbb{Z}^m$.
- `Papers.arxiv_2510_00830.commCocycle_zmod_eq_zero`,
  `Papers.arxiv_2510_00830.cocycleZero_zmod_oneSub_left`,
  `Papers.arxiv_2510_00830.cocycleZero_zmod_shift`,
  `Papers.arxiv_2510_00830.asGen_mul_asGen_shift`: bi-additivity collapse of $\lambda$ on
  $\mathbb{Z}/n\mathbb{Z}$ and the linear shift relation
  $e_\alpha e_\beta = e_{\alpha - (1 - T)\gamma} e_{\beta + (1 - T)T\gamma}$.
- `Papers.arxiv_2510_00830.genOrder`, `Papers.arxiv_2510_00830.genOrder_pos`,
  `Papers.arxiv_2510_00830.asGen_pow_genOrder_mem_center`,
  `Papers.arxiv_2510_00830.genOrder_eq_of_mem_orbit`,
  `Papers.arxiv_2510_00830.asGen_pow_genOrder_eq_of_mem_orbit`: centrality and orbit invariance
  of generator powers $e_x^{d(x)}$.
- `Papers.arxiv_2510_00830.vecRightAutAction`,
  `Papers.arxiv_2510_00830.LinearRightSemidirect`,
  `Papers.arxiv_2510_00830.normalFormHom`, `Papers.arxiv_2510_00830.normalFormWord`,
  `Papers.arxiv_2510_00830.exists_normalFormWord`,
  `Papers.arxiv_2510_00830.normalFormHom_injective`,
  `Papers.arxiv_2510_00830.addAutEnd`, `Papers.arxiv_2510_00830.geomSumT`,
  `Papers.arxiv_2510_00830.one_sub_mul_geomSumT`,
  `Papers.arxiv_2510_00830.weight_normalFormWord`,
  `Papers.arxiv_2510_00830.castHom_weight_eq_sum_abVec`: semidirect product
  $\mathbb{Z}^m \ltimes \mathbb{Z}/n\mathbb{Z}$, normal form existence and injectivity of
  $u = (\mathrm{Ab}, \omega)$, explicit geometric-sum weight formula, and orbit projection.
-/

public section

namespace Papers.arxiv_2510_00830

open scoped Quandles

/-! ### Orbits and Abelianization of Linear Alexander Quandles -/

section OrbitsAndAbelianization

variable {n : ℕ} [NeZero n] (T : AddAut (ZMod n))

/-- Canonical bijection between the `Rack.innerAutSubgroup`-orbits of
`Quandle.AddAlexander (ZMod n) T` and `ZMod (oneSubHom T).range.index`. -/
noncomputable def linearOrbitEquivZMod :
    MulAction.orbitRel.Quotient
        (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
        (Quandle.AddAlexander (ZMod n) T) ≃
      ZMod (oneSubHom T).range.index :=
  (orbitQuotientEquivCosets (ZMod n) T).trans
    ((QuotientAddGroup.quotientAddEquivOfEq
      (congrArg AddMonoidHom.range (oneSubHom_def T).symm)).toEquiv.trans
      (orbitQuotEquivZMod T).toEquiv)

/-- Definitional unfolding of `linearOrbitEquivZMod`. -/
theorem linearOrbitEquivZMod_def :
    linearOrbitEquivZMod T =
      (orbitQuotientEquivCosets (ZMod n) T).trans
        ((QuotientAddGroup.quotientAddEquivOfEq
          (congrArg AddMonoidHom.range (oneSubHom_def T).symm)).toEquiv.trans
          (orbitQuotEquivZMod T).toEquiv) := by
  rfl

/-- Evaluation of `linearOrbitEquivZMod T` on an orbit class. -/
@[simp]
theorem linearOrbitEquivZMod_mk (x : Quandle.AddAlexander (ZMod n) T) :
    linearOrbitEquivZMod T
        (Quotient.mk (MulAction.orbitRel
          (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
          (Quandle.AddAlexander (ZMod n) T)) x) =
      ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) x.val := by
  change (orbitQuotEquivZMod T)
      (QuotientAddGroup.quotientAddEquivOfEq _
        (orbitQuotientEquivCosets (ZMod n) T (Quotient.mk _ x))) = _
  rw [orbitQuotientEquivCosets_mk]
  exact orbitQuotEquivZMod_apply_mk T x.val

/-- Canonical bijection between the `Rack.innerAutSubgroup`-orbits of
`Quandle.AddAlexander (ZMod n) T` and `Fin (oneSubHom T).range.index`. -/
noncomputable def linearOrbitEquivFin :
    MulAction.orbitRel.Quotient
        (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
        (Quandle.AddAlexander (ZMod n) T) ≃
      Fin (oneSubHom T).range.index :=
  have : NeZero (oneSubHom T).range.index := ⟨(oneSubHom_range_index_pos T).ne'⟩
  (linearOrbitEquivZMod T).trans (ZMod.finEquiv (oneSubHom T).range.index).symm.toEquiv

/-- Definitional unfolding of `linearOrbitEquivFin`. -/
theorem linearOrbitEquivFin_def :
    linearOrbitEquivFin T =
      have : NeZero (oneSubHom T).range.index := ⟨(oneSubHom_range_index_pos T).ne'⟩
      (linearOrbitEquivZMod T).trans (ZMod.finEquiv (oneSubHom T).range.index).symm.toEquiv := by
  rfl

private theorem zmod_finEquiv_eq_natCast {m : ℕ} [NeZero m] (i : Fin m) :
    ZMod.finEquiv m i = (i.1 : ZMod m) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact Fin.ext (ZMod.val_natCast_of_lt i.isLt).symm

/-- Evaluation of `linearOrbitEquivFin T` on the orbit of a canonical representative
`(i.1 : ZMod n)`. -/
@[simp]
theorem linearOrbitEquivFin_mk_natCast (i : Fin (oneSubHom T).range.index) :
    linearOrbitEquivFin T
        (Quotient.mk (MulAction.orbitRel
          (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
          (Quandle.AddAlexander (ZMod n) T)) (Quandle.AddAlexander.ofVal (i.1 : ZMod n))) =
      i := by
  have : NeZero (oneSubHom T).range.index := ⟨(oneSubHom_range_index_pos T).ne'⟩
  rw [linearOrbitEquivFin_def, Equiv.trans_apply, linearOrbitEquivZMod_mk]
  change (ZMod.finEquiv (oneSubHom T).range.index).symm
      (ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index)
        (i.1 : ZMod n)) = i
  rw [ZMod.castHom_apply, ZMod.cast_natCast (oneSubHom_range_index_dvd T),
    ← zmod_finEquiv_eq_natCast]
  exact (ZMod.finEquiv _).symm_apply_apply i

/-- Inverse evaluation of `linearOrbitEquivFin T`. -/
@[simp]
theorem linearOrbitEquivFin_symm_apply (i : Fin (oneSubHom T).range.index) :
    (linearOrbitEquivFin T).symm i =
      Quotient.mk (MulAction.orbitRel
        (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
        (Quandle.AddAlexander (ZMod n) T)) (Quandle.AddAlexander.ofVal (i.1 : ZMod n)) :=
  (linearOrbitEquivFin T).symm_apply_eq.mpr (linearOrbitEquivFin_mk_natCast T i).symm

/-- Casting `(linearOrbitEquivFin T (Quotient.mk _ x)).1` to `ZMod m` recovers
`ZMod.castHom _ (ZMod m) x.val`. -/
theorem natCast_linearOrbitEquivFin_mk (x : Quandle.AddAlexander (ZMod n) T) :
    ((linearOrbitEquivFin T
        (Quotient.mk (MulAction.orbitRel
          (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
          (Quandle.AddAlexander (ZMod n) T)) x)).1 : ZMod (oneSubHom T).range.index) =
      ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) x.val := by
  have : NeZero (oneSubHom T).range.index := ⟨(oneSubHom_range_index_pos T).ne'⟩
  rw [← zmod_finEquiv_eq_natCast, linearOrbitEquivFin_def, Equiv.trans_apply]
  change ZMod.finEquiv _ ((ZMod.finEquiv _).symm (linearOrbitEquivZMod T _)) = _
  rw [(ZMod.finEquiv _).apply_symm_apply, linearOrbitEquivZMod_mk]

/-- Multiplicative abelianization homomorphism
$\mathrm{As}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T)) \to^*
\mathrm{Multiplicative}(\mathrm{Fin}\ m \to \mathbb{Z})$ matching the `asGen` sign convention. -/
noncomputable def abMulHom :
    Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) →*
      Multiplicative (Fin (oneSubHom T).range.index → ℤ) where
  toFun g :=
    (Rack.abelianizationEnvelGroupEquivPi (linearOrbitEquivFin T) (Group.Abelianization.of g))⁻¹
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [map_mul, mul_comm]

/-- Definitional unfolding of `abMulHom`. -/
theorem abMulHom_def (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    abMulHom T g =
      (Rack.abelianizationEnvelGroupEquivPi (linearOrbitEquivFin T)
        (Group.Abelianization.of g))⁻¹ := by
  rfl

/-- Abelianization coordinate vector $\mathrm{Ab}(g) \in \mathbb{Z}^m$. -/
noncomputable def abVec (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    Fin (oneSubHom T).range.index → ℤ :=
  (abMulHom T g).toAdd

/-- Definitional unfolding of `abVec`. -/
theorem abVec_def (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    abVec T g = (abMulHom T g).toAdd := by rfl

/-- Additive-tag version of `abMulHom T`. -/
noncomputable def abAddHom :
    Additive (Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) →+
      (Fin (oneSubHom T).range.index → ℤ) :=
  (abMulHom T).toAdditiveLeft

/-- Definitional unfolding of `abAddHom`. -/
theorem abAddHom_def : abAddHom T = (abMulHom T).toAdditiveLeft := by rfl

/-- Evaluation of `abAddHom T` on `Additive.ofMul g`. -/
@[simp] theorem abAddHom_ofMul (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    abAddHom T (Additive.ofMul g) = abVec T g := by rfl

/-- `abVec T 1 = 0`. -/
@[simp] theorem abVec_one : abVec T 1 = 0 := by simp [abVec_def]

/-- `abVec T` turns group multiplication into vector addition. -/
@[simp] theorem abVec_mul (g h : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    abVec T (g * h) = abVec T g + abVec T h := by simp [abVec_def, map_mul]

/-- `abVec T` turns inversion into negation. -/
@[simp] theorem abVec_inv (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    abVec T g⁻¹ = -abVec T g := by simp [abVec_def, map_inv]

/-- `abVec T` turns integer powers into `ℤ`-scalar multiplication. -/
@[simp] theorem abVec_zpow (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) (k : ℤ) :
    abVec T (g ^ k) = k • abVec T g := by simp [abVec_def, map_zpow]

/-- `abVec T` turns natural-number powers into `ℕ`-scalar multiplication. -/
@[simp] theorem abVec_pow (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) (k : ℕ) :
    abVec T (g ^ k) = k • abVec T g := by simp [abVec_def, map_pow]

/-- Evaluation of `abVec T` on a generator `asGen (ZMod n) T x`. -/
@[simp, grind =]
theorem abVec_asGen (x : ZMod n) :
    abVec T (asGen (ZMod n) T x) =
      Pi.single
        (linearOrbitEquivFin T
          (Quotient.mk (MulAction.orbitRel
            (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
            (Quandle.AddAlexander (ZMod n) T)) (.ofVal x)))
        (1 : ℤ) := by
  have hgen :
      Group.Abelianization.of (asGen (ZMod n) T x) =
        (Group.Abelianization.of
          (Rack.toEnvelGroup (Quandle.AddAlexander (ZMod n) T) (.ofVal x)))⁻¹ := by
    rw [asGen_def, asElem_def, map_inv]
  rw [abVec_def, abMulHom_def, hgen, MulEquiv.map_inv, inv_inv,
    Rack.abelianizationEnvelGroupEquivPi_of, toAdd_ofAdd]
  ext j
  by_cases hj : j = linearOrbitEquivFin T (Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) x))
  · subst hj; simp
  · simp [hj]

/-- Evaluation of `abVec T` on a canonical orbit representative generator `(i.1 : ZMod n)`. -/
@[grind =]
theorem abVec_asGen_natCast (i : Fin (oneSubHom T).range.index) :
    abVec T (asGen (ZMod n) T (i.1 : ZMod n)) = Pi.single i (1 : ℤ) := by
  rw [abVec_asGen, linearOrbitEquivFin_mk_natCast]

/-- Explicit isomorphism $\mathrm{As}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T))_{\mathrm{Ab}}
\simeq^* \mathrm{Multiplicative}(\mathrm{Fin}\ m \to \mathbb{Z})$. -/
noncomputable def abelianizationLinearEquiv :
    Group.Abelianization (Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) ≃*
      Multiplicative (Fin (oneSubHom T).range.index → ℤ) where
  toFun z := (Rack.abelianizationEnvelGroupEquivPi (linearOrbitEquivFin T) z)⁻¹
  invFun y := (Rack.abelianizationEnvelGroupEquivPi (linearOrbitEquivFin T)).symm y⁻¹
  left_inv z := by simp
  right_inv y := by simp
  map_mul' z₁ z₂ := by simp [map_mul, mul_comm]

/-- Definitional unfolding of `abelianizationLinearEquiv`. -/
theorem abelianizationLinearEquiv_def :
    abelianizationLinearEquiv T =
      { toFun := fun z ↦ (Rack.abelianizationEnvelGroupEquivPi (linearOrbitEquivFin T) z)⁻¹
        invFun := fun y ↦ (Rack.abelianizationEnvelGroupEquivPi (linearOrbitEquivFin T)).symm y⁻¹
        left_inv := fun z ↦ by simp
        right_inv := fun y ↦ by simp
        map_mul' := fun z₁ z₂ ↦ by simp [map_mul, mul_comm] } := by rfl

/-- Evaluation of `abelianizationLinearEquiv T` on `Abelianization.of g` equals `abMulHom T g`. -/
@[simp] theorem abelianizationLinearEquiv_of
    (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    abelianizationLinearEquiv T (Group.Abelianization.of g) = abMulHom T g := by rfl

/-- `abVec T` is surjective onto `Fin (oneSubHom T).range.index → ℤ`. -/
theorem abVec_surjective : Function.Surjective (abVec T) := by
  intro v
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((abelianizationLinearEquiv T).symm (Multiplicative.ofAdd v))
  refine ⟨g, ?_⟩
  rw [abVec_def, ← abelianizationLinearEquiv_of]
  change (abelianizationLinearEquiv T (QuotientGroup.mk g)).toAdd = v
  rw [hg, (abelianizationLinearEquiv T).apply_symm_apply, toAdd_ofAdd]

/-- Coordinate sum identity $\sum_i \mathrm{Ab}(g)_i = \varepsilon(g)$. -/
theorem sum_abVec_eq_degHom (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    ∑ i : Fin (oneSubHom T).range.index, abVec T g i =
      degHom (Quandle.AddAlexander (ZMod n) T) g := by
  let φ : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) →* Multiplicative ℤ :=
    { toFun := fun w ↦ Multiplicative.ofAdd (∑ i, abVec T w i)
      map_one' := by simp
      map_mul' := fun u v ↦ by simp [Finset.sum_add_distrib, ofAdd_add] }
  have hhom : φ = degMulHom (Quandle.AddAlexander (ZMod n) T) := by
    apply Rack.EnvelGroup.hom_ext
    intro x
    have hx : Rack.toEnvelGroup (Quandle.AddAlexander (ZMod n) T) x =
        (asGen (ZMod n) T x.val)⁻¹ := by
      rw [inv_asGen, Quandle.AddAlexander.ofVal_val]
    rw [hx, map_inv, map_inv]
    apply congrArg Inv.inv
    apply Multiplicative.toAdd.injective
    change ∑ i, abVec T (asGen (ZMod n) T x.val) i =
      (degMulHom (Quandle.AddAlexander (ZMod n) T) (asGen (ZMod n) T x.val)).toAdd
    rw [abVec_asGen, ← degHom_def, degHom_asGen]
    simp [Pi.single_apply]
  rw [degHom_def]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom g)

end OrbitsAndAbelianization

/-! ### Linear Shift Relation (`relationlinear`) -/

section LinearShiftRelation

variable {n : ℕ} (T : AddAut (ZMod n))

private theorem commCocycle_zsmul_left (k : ℤ) (x y : ZMod n) :
    commCocycle (ZMod n) T (k • x) y = k • commCocycle (ZMod n) T x y := by
  let _ : CommGroup ↥(extKernel (ZMod n) T) :=
    { (inferInstance : Group ↥(extKernel (ZMod n) T)) with
      mul_comm := extKernel_mul_comm (ZMod n) T }
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_zsmul, one_zsmul, commCocycle_add_left, ih, add_zsmul, one_zsmul]
  | pred m ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, commCocycle_add_left, ih,
      show commCocycle (ZMod n) T (-x) y = -commCocycle (ZMod n) T x y from
        eq_neg_of_add_eq_zero_left (by rw [← commCocycle_add_left, neg_add_cancel,
          commCocycle_zero_left]),
      add_zsmul, neg_one_zsmul]

private theorem commCocycle_zsmul_right (k : ℤ) (x y : ZMod n) :
    commCocycle (ZMod n) T x (k • y) = k • commCocycle (ZMod n) T x y := by
  let _ : CommGroup ↥(extKernel (ZMod n) T) :=
    { (inferInstance : Group ↥(extKernel (ZMod n) T)) with
      mul_comm := extKernel_mul_comm (ZMod n) T }
  rw [commCocycle_skew, commCocycle_zsmul_left, ← smul_neg, ← commCocycle_skew]

/-- Bi-additivity and skew-symmetry force $\lambda = 0$ on $\mathbb{Z}/n\mathbb{Z}$. -/
theorem commCocycle_zmod_eq_zero (a b : ZMod n) : commCocycle (ZMod n) T a b = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective b
  rw [← zsmul_one k, ← zsmul_one l, commCocycle_zsmul_left, commCocycle_zsmul_right,
    commCocycle_self, smul_zero, smul_zero]

/-- Symmetry of the degree-$0$ cocycle $\varphi_0$ on $\mathbb{Z}/n\mathbb{Z}$. -/
theorem cocycleZero_zmod_comm (a b : ZMod n) :
    cocycleZero (ZMod n) T a b = cocycleZero (ZMod n) T b a := by
  have h := commCocycle_zmod_eq_zero T a b
  rw [commCocycle_def] at h
  exact (sub_eq_zero.mp h).symm

/-- Vanishing $\varphi_0(a - T a, b) = 0$ on $\mathbb{Z}/n\mathbb{Z}$. -/
theorem cocycleZero_zmod_oneSub_left (a b : ZMod n) :
    cocycleZero (ZMod n) T (a - T a) b = 0 := by
  rw [← commCocycle_eq_cocycleZero_left, commCocycle_zmod_eq_zero]

/-- Shift invariance $\varphi_0(a, b) = \varphi_0(a - (c - T c), b + (c - T c))$ on
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem cocycleZero_zmod_shift (a b c : ZMod n) :
    cocycleZero (ZMod n) T a b = cocycleZero (ZMod n) T (a - (c - T c)) (b + (c - T c)) := by
  let _ : CommGroup ↥(extKernel (ZMod n) T) :=
    { (inferInstance : Group ↥(extKernel (ZMod n) T)) with
      mul_comm := extKernel_mul_comm (ZMod n) T }
  have hcoc := cocycleZero_cocycle (ZMod n) T a (-(c - T c)) (b + (c - T c))
  have hL : cocycleZero (ZMod n) T (-(c - T c)) (b + (c - T c)) = 0 := by
    rw [show -(c - T c) = (-c) - T (-c) by rw [map_neg]; abel]
    exact cocycleZero_zmod_oneSub_left T (-c) (b + (c - T c))
  have hR : cocycleZero (ZMod n) T a (-(c - T c)) = 0 := by
    rw [cocycleZero_zmod_comm, show -(c - T c) = (-c) - T (-c) by rw [map_neg]; abel]
    exact cocycleZero_zmod_oneSub_left T (-c) a
  rw [hL, hR, show a + -(c - T c) = a - (c - T c) by abel,
    show -(c - T c) + (b + (c - T c)) = b by abel] at hcoc
  exact eq_of_sub_eq_zero (by rw [← hcoc]; abel)

private theorem asGen_map_mul_inv_zero (x : ZMod n) :
    asGen (ZMod n) T (T x) * (asGen (ZMod n) T 0)⁻¹ =
      (asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T x := by
  have h := asGen_mul_asGen (ZMod n) T x 0
  rw [map_zero, add_zero, sub_zero] at h
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]

/-- Fundamental linear shift relation (`relationlinear` at `main.tex:762`):
$e_\alpha e_\beta = e_{\alpha - (1 - T)\gamma} e_{\beta + (1 - T)T\gamma}$. -/
theorem asGen_mul_asGen_shift (α β γ : ZMod n) :
    asGen (ZMod n) T α * asGen (ZMod n) T β =
      asGen (ZMod n) T (α - (γ - T γ)) * asGen (ZMod n) T (β + (T γ - T (T γ))) := by
  have hshift := congrArg (fun z ↦ (Additive.toMul z).1)
    (cocycleZero_zmod_shift T (T α) β (T γ))
  simp only [toMul_val_cocycleZero] at hshift
  have hT : T α - (T γ - T (T γ)) = T (α - (γ - T γ)) := by rw [map_sub, map_sub]
  rw [show (T α - (T γ - T (T γ))) + (β + (T γ - T (T γ))) = T α + β by abel] at hshift
  have hmid := mul_right_cancel hshift
  simp only [mul_assoc] at hmid
  have hleft := mul_left_cancel hmid
  rw [← mul_assoc (asGen (ZMod n) T (T α)), ← mul_assoc (asGen (ZMod n) T (T α - _)),
    hT, asGen_map_mul_inv_zero, asGen_map_mul_inv_zero, mul_assoc, mul_assoc] at hleft
  exact mul_left_cancel hleft

end LinearShiftRelation

/-! ### Centrality of Generator Powers (`prop:centralitepuissance`) -/

section CentralGeneratorPowers

variable {n : ℕ} (T : AddAut (ZMod n))

/-- Order $d(x)$ of inner automorphism $\mathrm{Inn}(x)$ in `AddAlexander (ZMod n) T`. -/
noncomputable def genOrder (x : ZMod n) : ℕ :=
  orderOf (Rack.innerAut (Quandle.AddAlexander.ofVal (φ := T) x))

/-- Definitional unfolding of `genOrder`. -/
theorem genOrder_def (x : ZMod n) :
    genOrder T x = orderOf (Rack.innerAut (Quandle.AddAlexander.ofVal (φ := T) x)) := by rfl

/-- `0 < genOrder T x` for every `x : ZMod n` (with `[NeZero n]`). -/
theorem genOrder_pos [NeZero n] (x : ZMod n) : 0 < genOrder T x :=
  Rack.orderOf_innerAut_pos (Quandle.AddAlexander.ofVal (φ := T) x)

/-- Centrality of $e_x^{d(x)}$ in `Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)`. -/
theorem asGen_pow_genOrder_mem_center (x : ZMod n) :
    asGen (ZMod n) T x ^ genOrder T x ∈
      Subgroup.center (Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) := by
  rw [asGen_def, asElem_def, inv_pow]
  exact Subgroup.inv_mem _
    (Rack.toEnvelGroup_pow_orderOf_mem_center (Quandle.AddAlexander.ofVal (φ := T) x))

/-- Orbit invariance of `genOrder T x`. -/
theorem genOrder_eq_of_mem_orbit {x y : ZMod n}
    (h : ∃ g : Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T),
      g • Quandle.AddAlexander.ofVal (φ := T) x = Quandle.AddAlexander.ofVal (φ := T) y) :
    genOrder T x = genOrder T y :=
  Rack.orderOf_innerAut_eq_of_mem_orbit h

/-- Orbit invariance of the central generator power $e_x^{d(x)}$. -/
theorem asGen_pow_genOrder_eq_of_mem_orbit {x y : ZMod n}
    (h : ∃ g : Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T),
      g • Quandle.AddAlexander.ofVal (φ := T) x = Quandle.AddAlexander.ofVal (φ := T) y) :
    asGen (ZMod n) T x ^ genOrder T x = asGen (ZMod n) T y ^ genOrder T y := by
  rw [asGen_def, asGen_def, asElem_def, asElem_def, inv_pow, inv_pow, genOrder_def, genOrder_def]
  exact congrArg Inv.inv (Rack.toEnvelGroup_pow_eq_of_mem_orbit h)

end CentralGeneratorPowers

/-! ### Semidirect Product `ℤ^m ⋉ ZMod n` and Normal Form Theorem -/

section LinearSemidirectProduct

variable {n : ℕ}

/-- Right action of `Multiplicative (Fin m → ℤ)` on `Multiplicative (ZMod n)` via total degree
$\sum_i v_i$. -/
noncomputable def vecRightAutAction (T : AddAut (ZMod n)) :
    Multiplicative (Fin (oneSubHom T).range.index → ℤ) →* MulAut (Multiplicative (ZMod n)) where
  toFun v := T.toMultiplicative ^ (∑ i : Fin (oneSubHom T).range.index, v.toAdd i)
  map_one' := by simp
  map_mul' u v := by simp [Finset.sum_add_distrib, zpow_add]

/-- Definitional unfolding of `vecRightAutAction`. -/
theorem vecRightAutAction_def (T : AddAut (ZMod n))
    (v : Multiplicative (Fin (oneSubHom T).range.index → ℤ)) :
    vecRightAutAction T v =
      T.toMultiplicative ^ (∑ i : Fin (oneSubHom T).range.index, v.toAdd i) := by rfl

private theorem toMultiplicative_zpow_eq_zsmul {M : Type*} [AddCommGroup M] (T : AddAut M)
    (m : ℤ) : T.toMultiplicative ^ m = AddEquiv.toMultiplicative (m • T) := by
  apply (MulAutMultiplicative M).injective
  have hT : MulAutMultiplicative M T.toMultiplicative = Multiplicative.ofAdd T := rfl
  have hm : MulAutMultiplicative M (AddEquiv.toMultiplicative (m • T)) =
      Multiplicative.ofAdd (m • T) := rfl
  rw [map_zpow, hT, hm, ← ofAdd_zsmul]

/-- Evaluation of `vecRightAutAction T (Multiplicative.ofAdd v)` on `Multiplicative.ofAdd a`. -/
@[simp, grind =]
theorem vecRightAutAction_ofAdd (T : AddAut (ZMod n)) (v : Fin (oneSubHom T).range.index → ℤ)
    (a : ZMod n) :
    vecRightAutAction T (Multiplicative.ofAdd v) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (((∑ i, v i) • T) a) := by
  rw [vecRightAutAction_def, toAdd_ofAdd, toMultiplicative_zpow_eq_zsmul]; rfl

/-- Semidirect product $\mathbb{Z}^m \ltimes \mathbb{Z}/n\mathbb{Z}$ with multiplication
$(u, a)(v, b) = (u + v, T^{\sum v_i} a + b)$. -/
abbrev LinearRightSemidirect (T : AddAut (ZMod n)) :=
  (Multiplicative (ZMod n) ⋊[vecRightAutAction T]
    Multiplicative (Fin (oneSubHom T).range.index → ℤ))ᵐᵒᵖ

variable {T : AddAut (ZMod n)}

/-- Constructor $(v, a) \in \mathbb{Z}^m \ltimes \mathbb{Z}/n\mathbb{Z}$. -/
def mkVecSD (v : Fin (oneSubHom T).range.index → ℤ) (a : ZMod n) : LinearRightSemidirect T :=
  MulOpposite.op ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd v⟩

/-- Definitional unfolding of `mkVecSD`. -/
theorem mkVecSD_def (v : Fin (oneSubHom T).range.index → ℤ) (a : ZMod n) :
    (mkVecSD v a : LinearRightSemidirect T) =
      MulOpposite.op ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd v⟩ := by rfl

/-- First-coordinate projection `(v, a) ↦ v` on `LinearRightSemidirect T`. -/
def fstVecSD (α : LinearRightSemidirect T) : Fin (oneSubHom T).range.index → ℤ :=
  α.unop.right.toAdd

/-- Definitional unfolding of `fstVecSD`. -/
theorem fstVecSD_def (α : LinearRightSemidirect T) : fstVecSD α = α.unop.right.toAdd := by rfl

/-- Second-coordinate projection `(v, a) ↦ a` on `LinearRightSemidirect T`. -/
def sndVecSD (α : LinearRightSemidirect T) : ZMod n := α.unop.left.toAdd

/-- Definitional unfolding of `sndVecSD`. -/
theorem sndVecSD_def (α : LinearRightSemidirect T) : sndVecSD α = α.unop.left.toAdd := by rfl

/-- First coordinate of `mkVecSD v a`. -/
@[simp, grind =] theorem fstVecSD_mkVecSD (v : Fin (oneSubHom T).range.index → ℤ) (a : ZMod n) :
    fstVecSD (mkVecSD (T := T) v a) = v := by rfl

/-- Second coordinate of `mkVecSD v a`. -/
@[simp, grind =] theorem sndVecSD_mkVecSD (v : Fin (oneSubHom T).range.index → ℤ) (a : ZMod n) :
    sndVecSD (mkVecSD (T := T) v a) = a := by rfl

/-- Reconstruction `mkVecSD (fstVecSD α) (sndVecSD α) = α`. -/
@[simp] theorem mkVecSD_fst_snd (α : LinearRightSemidirect T) :
    mkVecSD (fstVecSD α) (sndVecSD α) = α := by
  apply MulOpposite.unop_injective; apply SemidirectProduct.ext <;> rfl

/-- Extensionality for `LinearRightSemidirect T` in terms of `fstVecSD` and `sndVecSD`. -/
@[ext] theorem LinearRightSemidirect.ext {α β : LinearRightSemidirect T}
    (hfst : fstVecSD α = fstVecSD β) (hsnd : sndVecSD α = sndVecSD β) : α = β := by
  rw [← mkVecSD_fst_snd α, ← mkVecSD_fst_snd β, hfst, hsnd]

/-- `mkVecSD 0 0 = 1`. -/
@[simp] theorem mkVecSD_zero_zero : (mkVecSD 0 0 : LinearRightSemidirect T) = 1 := by rfl

/-- Multiplication formula `(u, a)(v, b) = (u + v, T^(∑ v_i) a + b)`. -/
theorem mkVecSD_mul (u v : Fin (oneSubHom T).range.index → ℤ) (a b : ZMod n) :
    (mkVecSD u a : LinearRightSemidirect T) * mkVecSD v b =
      mkVecSD (u + v) (((∑ i, v i) • T) a + b) := by
  apply MulOpposite.unop_injective; apply SemidirectProduct.ext
  · change Multiplicative.ofAdd b * vecRightAutAction T (Multiplicative.ofAdd v)
        (Multiplicative.ofAdd a) = Multiplicative.ofAdd (((∑ i, v i) • T) a + b)
    rw [vecRightAutAction_ofAdd, ← ofAdd_add, add_comm]
  · change Multiplicative.ofAdd v * Multiplicative.ofAdd u = Multiplicative.ofAdd (u + v)
    rw [← ofAdd_add, add_comm]

/-- `fstVecSD 1 = 0`. -/
@[simp] theorem fstVecSD_one : fstVecSD (1 : LinearRightSemidirect T) = 0 := by rfl

/-- `fstVecSD` is additive under multiplication. -/
@[simp] theorem fstVecSD_mul (α β : LinearRightSemidirect T) :
    fstVecSD (α * β) = fstVecSD α + fstVecSD β := by
  conv_lhs => rw [← mkVecSD_fst_snd α, ← mkVecSD_fst_snd β, mkVecSD_mul, fstVecSD_mkVecSD]

/-- `sndVecSD 1 = 0`. -/
@[simp] theorem sndVecSD_one : sndVecSD (1 : LinearRightSemidirect T) = 0 := by rfl

/-- Multiplication formula for `sndVecSD`. -/
@[simp] theorem sndVecSD_mul (α β : LinearRightSemidirect T) :
    sndVecSD (α * β) = ((∑ i, fstVecSD β i) • T) (sndVecSD α) + sndVecSD β := by
  conv_lhs => rw [← mkVecSD_fst_snd α, ← mkVecSD_fst_snd β, mkVecSD_mul, sndVecSD_mkVecSD]

end LinearSemidirectProduct

section NormalFormTheorem

variable {n : ℕ} (T : AddAut (ZMod n))

/-- The normal-form morphism
$u : \mathrm{As}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T)) \to^* \mathbb{Z}^m \ltimes
\mathbb{Z}/n\mathbb{Z}$ sending $g \mapsto (\mathrm{Ab}(g), \omega(g))$. -/
noncomputable def normalFormHom [NeZero n] :
    Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) →* LinearRightSemidirect T where
  toFun g := mkVecSD (abVec T g) (weight (ZMod n) T g)
  map_one' := by simp
  map_mul' g h := by rw [mkVecSD_mul, abVec_mul, weight_mul, sum_abVec_eq_degHom]

/-- Definitional unfolding of `normalFormHom`. -/
theorem normalFormHom_def [NeZero n] :
    normalFormHom T =
      { toFun := fun g ↦ mkVecSD (abVec T g) (weight (ZMod n) T g)
        map_one' := by simp
        map_mul' := fun g h ↦ by rw [mkVecSD_mul, abVec_mul, weight_mul, sum_abVec_eq_degHom] } :=
  by rfl

/-- Evaluation of `normalFormHom T g`. -/
@[simp, grind =]
theorem normalFormHom_apply [NeZero n] (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    normalFormHom T g = mkVecSD (abVec T g) (weight (ZMod n) T g) := by rfl

/-- First coordinate of `normalFormHom T g` equals `abVec T g`. -/
theorem fstVecSD_normalFormHom [NeZero n]
    (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    fstVecSD (normalFormHom T g) = abVec T g := by rfl

/-- Second coordinate of `normalFormHom T g` equals `weight (ZMod n) T g`. -/
theorem sndVecSD_normalFormHom [NeZero n]
    (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    sndVecSD (normalFormHom T g) = weight (ZMod n) T g := by rfl

/-- Evaluation of `normalFormHom T` on a generator `asGen (ZMod n) T x`. -/
theorem normalFormHom_asGen [NeZero n] (x : ZMod n) :
    normalFormHom T (asGen (ZMod n) T x) =
      mkVecSD
        (Pi.single
          (linearOrbitEquivFin T
            (Quotient.mk (MulAction.orbitRel
              (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
              (Quandle.AddAlexander (ZMod n) T)) (.ofVal x)))
          (1 : ℤ))
        x := by
  rw [normalFormHom_apply, abVec_asGen, weight_asGen]

/-- Canonical normal-form word $e_{m-1}^{v_{m-1}} \cdots e_1^{v_1} e_0^{v_0} e_0^{-1} e_{(1-T)c}$
in `Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)`. -/
noncomputable def normalFormWord (v : Fin (oneSubHom T).range.index → ℤ) (c : ZMod n) :
    Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) :=
  (List.finRange (oneSubHom T).range.index).reverse.foldl
      (fun acc i ↦ acc * asGen (ZMod n) T (i.1 : ZMod n) ^ v i) 1 *
    ((asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T (c - T c))

/-- Definitional unfolding of `normalFormWord`. -/
theorem normalFormWord_def (v : Fin (oneSubHom T).range.index → ℤ) (c : ZMod n) :
    normalFormWord T v c =
      (List.finRange (oneSubHom T).range.index).reverse.foldl
          (fun acc i ↦ acc * asGen (ZMod n) T (i.1 : ZMod n) ^ v i) 1 *
        ((asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T (c - T c)) := by rfl

private noncomputable def shiftZero (u : ZMod n) :
    Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) :=
  (asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T (u - T u)

private theorem shiftZero_zero : shiftZero T 0 = 1 := by
  rw [shiftZero, map_zero, sub_zero, inv_mul_cancel]

private theorem shiftZero_mul_shiftZero (u₁ u₂ : ZMod n) :
    shiftZero T u₁ * shiftZero T u₂ = shiftZero T (u₁ + u₂) := by
  have h := congrArg (fun z ↦ (Additive.toMul z).1)
    (cocycleZero_zmod_oneSub_left T u₁ (u₂ - T u₂))
  rw [toMul_val_cocycleZero, toMul_zero, OneMemClass.coe_one,
    show ((asGen (ZMod n) T (u₁ - T u₁ + (u₂ - T u₂)))⁻¹ * asGen (ZMod n) T 0) =
      ((asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T (u₁ - T u₁ + (u₂ - T u₂)))⁻¹ by group,
    mul_inv_eq_one] at h
  simpa [shiftZero, map_add, sub_add_sub_comm] using h

private theorem shiftZero_inv (u : ZMod n) : (shiftZero T u)⁻¹ = shiftZero T (-u) :=
  inv_eq_of_mul_eq_one_right (by rw [shiftZero_mul_shiftZero, add_neg_cancel, shiftZero_zero])

private theorem asGen_mul_shiftZero (a v : ZMod n) :
    asGen (ZMod n) T a * shiftZero T v = asGen (ZMod n) T (a + (v - T v)) := by
  have h := congrArg (fun z ↦ (Additive.toMul z).1)
    (by rw [cocycleZero_zmod_comm]; exact cocycleZero_zmod_oneSub_left T v a :
      cocycleZero (ZMod n) T a (v - T v) = 0)
  rw [toMul_val_cocycleZero, toMul_zero, OneMemClass.coe_one,
    show ((asGen (ZMod n) T (a + (v - T v)))⁻¹ * asGen (ZMod n) T 0) =
      ((asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T (a + (v - T v)))⁻¹ by group,
    mul_inv_eq_one] at h
  simp only [mul_assoc] at h
  exact mul_left_cancel h

private theorem shiftZero_mul_asGen (c j : ZMod n) :
    shiftZero T c * asGen (ZMod n) T j = asGen (ZMod n) T j * shiftZero T (T c) := by
  have h := asGen_mul_asGen_shift T (c - T c) j c
  rw [sub_self] at h
  have hL : shiftZero T c * asGen (ZMod n) T j = asGen (ZMod n) T (j + (T c - T (T c))) := by
    rw [shiftZero, mul_assoc, h, inv_mul_cancel_left]
  exact hL.trans (asGen_mul_shiftZero T j (T c)).symm

private theorem shiftZero_mul_asGen_inv (c j : ZMod n) :
    shiftZero T c * (asGen (ZMod n) T j)⁻¹ = (asGen (ZMod n) T j)⁻¹ * shiftZero T (T.symm c) := by
  have h := shiftZero_mul_asGen T (T.symm c) j
  rw [AddEquiv.apply_symm_apply] at h
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]

private theorem shiftZero_mul_asGen_zpow (c j : ZMod n) (k : ℤ) :
    shiftZero T c * asGen (ZMod n) T j ^ k =
      asGen (ZMod n) T j ^ k * shiftZero T ((k • T) c) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, ← mul_assoc, ih, mul_assoc, shiftZero_mul_asGen, ← mul_assoc,
      show T (((m : ℤ) • T) c) = (((m : ℤ) + 1) • T) c by
        rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, add_zsmul, one_zsmul]; rfl]
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = -(m : ℤ) + -1 by omega, zpow_add, zpow_neg_one, ← mul_assoc, ih,
      mul_assoc, shiftZero_mul_asGen_inv, ← mul_assoc,
      show T.symm (((-(m : ℤ)) • T) c) = (((-(m : ℤ) + -1) • T) c) by
        rw [add_comm (-(m : ℤ)) (-1 : ℤ), add_zsmul, neg_one_zsmul]; rfl]

private theorem asGen_mul_asGen_eq_mul_shiftZero (a b : ZMod n) :
    asGen (ZMod n) T a * asGen (ZMod n) T b =
      asGen (ZMod n) T b * asGen (ZMod n) T a * shiftZero T (b - a) := by
  rw [asGen_mul_asGen, mul_assoc, asGen_mul_shiftZero]
  congr 2; rw [map_sub]; abel

private theorem asGen_inv_mul_asGen_eq_mul_shiftZero (a b : ZMod n) :
    (asGen (ZMod n) T a)⁻¹ * asGen (ZMod n) T b =
      asGen (ZMod n) T b * (asGen (ZMod n) T a)⁻¹ * shiftZero T (T.symm (a - b)) := by
  have h := asGen_mul_asGen_eq_mul_shiftZero T b a
  have hinv : (asGen (ZMod n) T a)⁻¹ * asGen (ZMod n) T b =
      asGen (ZMod n) T b * shiftZero T (a - b) * (asGen (ZMod n) T a)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul]
    apply mul_right_cancel (b := asGen (ZMod n) T a)
    rw [h]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [hinv, mul_assoc, shiftZero_mul_asGen_inv, ← mul_assoc]

private theorem asGen_zpow_mul_asGen (a b : ZMod n) (k : ℤ) :
    ∃ c : ZMod n, asGen (ZMod n) T a ^ k * asGen (ZMod n) T b =
        asGen (ZMod n) T b * asGen (ZMod n) T a ^ k * shiftZero T c := by
  induction k using Int.induction_on with
  | zero => exact ⟨0, by simp [shiftZero_zero]⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨T c + (b - a), ?_⟩
    rw [zpow_add_one, mul_assoc, asGen_mul_asGen_eq_mul_shiftZero, ← mul_assoc,
      ← mul_assoc (asGen _ T a ^ (m : ℤ)), hc, mul_assoc _ (shiftZero T c), shiftZero_mul_asGen,
      ← mul_assoc, ← mul_assoc, mul_assoc _ (shiftZero T (T c)), shiftZero_mul_shiftZero]
  | pred m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨T.symm c + T.symm (a - b), ?_⟩
    rw [zpow_sub_one, mul_assoc, asGen_inv_mul_asGen_eq_mul_shiftZero, ← mul_assoc,
      ← mul_assoc (asGen _ T a ^ (-(m : ℤ))), hc, mul_assoc _ (shiftZero T c),
      shiftZero_mul_asGen_inv, ← mul_assoc, ← mul_assoc, mul_assoc _ (shiftZero T (T.symm c)),
      shiftZero_mul_shiftZero]

private theorem asGen_zpow_mul_asGen_inv (a b : ZMod n) (k : ℤ) :
    ∃ c : ZMod n, asGen (ZMod n) T a ^ k * (asGen (ZMod n) T b)⁻¹ =
        (asGen (ZMod n) T b)⁻¹ * asGen (ZMod n) T a ^ k * shiftZero T c := by
  obtain ⟨c, hc⟩ := asGen_zpow_mul_asGen T a b (-k)
  refine ⟨(k • T) (T.symm c), ?_⟩
  have hc' : asGen (ZMod n) T b * asGen (ZMod n) T a ^ (-k) =
      asGen (ZMod n) T a ^ (-k) * asGen (ZMod n) T b * shiftZero T (-c) := by
    rw [hc, mul_assoc, shiftZero_mul_shiftZero, add_neg_cancel, shiftZero_zero, mul_one]
  have hinv := congrArg Inv.inv hc'
  simp only [mul_inv_rev, zpow_neg, inv_inv, shiftZero_inv, neg_neg] at hinv
  rw [hinv, ← mul_assoc, shiftZero_mul_asGen_inv, mul_assoc, shiftZero_mul_asGen_zpow,
    ← mul_assoc]

private theorem asGen_zpow_mul_asGen_zpow (a b : ZMod n) (k s : ℤ) :
    ∃ c : ZMod n, asGen (ZMod n) T a ^ k * asGen (ZMod n) T b ^ s =
        asGen (ZMod n) T b ^ s * asGen (ZMod n) T a ^ k * shiftZero T c := by
  induction s using Int.induction_on with
  | zero => exact ⟨0, by simp [shiftZero_zero]⟩
  | succ m ih =>
    obtain ⟨c₁, hc₁⟩ := ih
    obtain ⟨c₂, hc₂⟩ := asGen_zpow_mul_asGen T a b k
    refine ⟨c₂ + T c₁, ?_⟩
    rw [zpow_add_one, ← mul_assoc, hc₁, mul_assoc _ (shiftZero T c₁), shiftZero_mul_asGen,
      ← mul_assoc, mul_assoc (asGen _ T b ^ (m : ℤ)), hc₂]
    simp only [mul_assoc]
    rw [shiftZero_mul_shiftZero]
  | pred m ih =>
    obtain ⟨c₁, hc₁⟩ := ih
    obtain ⟨c₂, hc₂⟩ := asGen_zpow_mul_asGen_inv T a b k
    refine ⟨c₂ + T.symm c₁, ?_⟩
    rw [zpow_sub_one, ← mul_assoc, hc₁, mul_assoc _ (shiftZero T c₁), shiftZero_mul_asGen_inv,
      ← mul_assoc, mul_assoc (asGen _ T b ^ (-(m : ℤ))), hc₂]
    simp only [mul_assoc]
    rw [shiftZero_mul_shiftZero]

private noncomputable def foldWord (L : List (Fin (oneSubHom T).range.index))
    (v : Fin (oneSubHom T).range.index → ℤ) :
    Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) :=
  L.foldl (fun acc i ↦ acc * asGen (ZMod n) T (i.1 : ZMod n) ^ v i) 1

private theorem foldl_asGen_eq (L : List (Fin (oneSubHom T).range.index))
    (v : Fin (oneSubHom T).range.index → ℤ)
    (acc : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    L.foldl (fun a i ↦ a * asGen (ZMod n) T (i.1 : ZMod n) ^ v i) acc = acc * foldWord T L v := by
  induction L generalizing acc with
  | nil => simp [foldWord]
  | cons j L' ih =>
    simp only [foldWord, List.foldl_cons, one_mul] at ih ⊢
    rw [ih (acc * _), ih (asGen (ZMod n) T (j.1 : ZMod n) ^ v j), mul_assoc]

private theorem foldWord_cons (j : Fin (oneSubHom T).range.index)
    (L : List (Fin (oneSubHom T).range.index)) (v : Fin (oneSubHom T).range.index → ℤ) :
    foldWord T (j :: L) v = asGen (ZMod n) T (j.1 : ZMod n) ^ v j * foldWord T L v := by
  simp only [foldWord, List.foldl_cons, one_mul]; exact foldl_asGen_eq T L v _

private theorem foldWord_congr (L : List (Fin (oneSubHom T).range.index))
    {v₁ v₂ : Fin (oneSubHom T).range.index → ℤ} (h : ∀ j ∈ L, v₁ j = v₂ j) :
    foldWord T L v₁ = foldWord T L v₂ := by
  induction L with
  | nil => rfl
  | cons j L' ih =>
    rw [foldWord_cons, foldWord_cons, h j (by simp), ih (fun k hk ↦ h k (by simp [hk]))]

private theorem abVec_foldWord_aux [NeZero n] (L : List (Fin (oneSubHom T).range.index))
    (v : Fin (oneSubHom T).range.index → ℤ) :
    abVec T (foldWord T L v) = (L.map fun i ↦ Pi.single i (v i)).sum := by
  induction L with
  | nil => simp [foldWord]
  | cons j L' ih =>
    rw [foldWord_cons, List.map_cons, List.sum_cons, abVec_mul, abVec_zpow, abVec_asGen_natCast,
      ih]
    congr 1; ext k; by_cases hk : k = j <;> simp [hk]

/-- `abVec T (normalFormWord T v c) = v`. -/
@[simp] theorem abVec_normalFormWord [NeZero n] (v : Fin (oneSubHom T).range.index → ℤ)
    (c : ZMod n) : abVec T (normalFormWord T v c) = v := by
  have horb :
      Quotient.mk (MulAction.orbitRel
          (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
          (Quandle.AddAlexander (ZMod n) T)) (Quandle.AddAlexander.ofVal (φ := T) (c - T c)) =
        Quotient.mk _ (.ofVal 0) := by
    rw [orbitMk_eq_iff]; exact ⟨c, by simp⟩
  have hshift : abVec T ((asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T (c - T c)) = 0 := by
    rw [abVec_mul, abVec_inv, abVec_asGen, abVec_asGen, horb, neg_add_cancel]
  rw [normalFormWord_def, abVec_mul, hshift, add_zero]
  change abVec T (foldWord T (List.finRange (oneSubHom T).range.index).reverse v) = v
  rw [abVec_foldWord_aux, List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
  ext j; simp

/-- `degHom _ (normalFormWord T v c) = ∑ i, v i`. -/
@[simp] theorem degHom_normalFormWord [NeZero n] (v : Fin (oneSubHom T).range.index → ℤ)
    (c : ZMod n) :
    degHom (Quandle.AddAlexander (ZMod n) T) (normalFormWord T v c) = ∑ i, v i := by
  rw [← sum_abVec_eq_degHom T, abVec_normalFormWord]

private theorem shiftZero_mul_foldWord (c : ZMod n) (L : List (Fin (oneSubHom T).range.index))
    (v : Fin (oneSubHom T).range.index → ℤ) :
    ∃ c' : ZMod n, shiftZero T c * foldWord T L v = foldWord T L v * shiftZero T c' := by
  induction L generalizing c with
  | nil => exact ⟨c, by simp [foldWord]⟩
  | cons j L' ih =>
    rw [foldWord_cons, ← mul_assoc, shiftZero_mul_asGen_zpow, mul_assoc]
    obtain ⟨c', hc'⟩ := ih ((v j • T) c)
    exact ⟨c', by rw [hc', ← mul_assoc]⟩

private theorem foldWord_mul_asGen_zpow_comm (L : List (Fin (oneSubHom T).range.index))
    (v : Fin (oneSubHom T).range.index → ℤ) (i : Fin (oneSubHom T).range.index) (s : ℤ) :
    ∃ c : ZMod n, foldWord T L v * asGen (ZMod n) T (i.1 : ZMod n) ^ s =
        asGen (ZMod n) T (i.1 : ZMod n) ^ s * foldWord T L v * shiftZero T c := by
  induction L with
  | nil => exact ⟨0, by simp [foldWord, shiftZero_zero]⟩
  | cons j L' ih =>
    obtain ⟨c₁, hc₁⟩ := ih
    obtain ⟨c₂, hc₂⟩ := asGen_zpow_mul_asGen_zpow T (j.1 : ZMod n) (i.1 : ZMod n) (v j) s
    obtain ⟨c₃, hc₃⟩ := shiftZero_mul_foldWord T c₂ L' v
    refine ⟨c₃ + c₁, ?_⟩
    rw [foldWord_cons, mul_assoc, hc₁, ← mul_assoc (asGen _ T (j.1 : ZMod n) ^ v j),
      ← mul_assoc (asGen _ T (j.1 : ZMod n) ^ v j), hc₂, mul_assoc _ (shiftZero T c₂),
      hc₃, ← shiftZero_mul_shiftZero]
    simp only [mul_assoc]

private theorem foldWord_mul_asGen_zpow {L : List (Fin (oneSubHom T).range.index)}
    (hnodup : L.Nodup) (v : Fin (oneSubHom T).range.index → ℤ)
    {i : Fin (oneSubHom T).range.index} (hi : i ∈ L) (s : ℤ) :
    ∃ c : ZMod n, foldWord T L v * asGen (ZMod n) T (i.1 : ZMod n) ^ s =
        foldWord T L (v + Pi.single i s) * shiftZero T c := by
  induction L with
  | nil => simp at hi
  | cons j L' ih =>
    rw [List.nodup_cons] at hnodup; rw [foldWord_cons, mul_assoc]
    by_cases hji : j = i
    · subst hji
      obtain ⟨c, hc⟩ := foldWord_mul_asGen_zpow_comm T L' v j s
      refine ⟨c, ?_⟩
      rw [hc, ← mul_assoc, ← mul_assoc, ← zpow_add, foldWord_cons]
      have hL' : foldWord T L' v = foldWord T L' (v + Pi.single j s) :=
        foldWord_congr T L' (fun k hk ↦ by simp [show k ≠ j from fun h ↦ hnodup.1 (h ▸ hk)])
      rw [hL']; simp
    · obtain ⟨c, hc⟩ := ih hnodup.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hji))
      refine ⟨c, ?_⟩
      rw [hc, ← mul_assoc, foldWord_cons]; simp [hji]

private theorem normalFormWord_mul_asGen_zpow (v : Fin (oneSubHom T).range.index → ℤ) (c : ZMod n)
    (i : Fin (oneSubHom T).range.index) (s : ℤ) :
    ∃ (v' : Fin (oneSubHom T).range.index → ℤ) (c' : ZMod n),
      normalFormWord T v c * asGen (ZMod n) T (i.1 : ZMod n) ^ s = normalFormWord T v' c' := by
  let L := (List.finRange (oneSubHom T).range.index).reverse
  obtain ⟨c₁, hc₁⟩ := foldWord_mul_asGen_zpow T
    (List.nodup_reverse.mpr (List.nodup_finRange _)) v
    (List.mem_reverse.mpr (List.mem_finRange i)) s
  refine ⟨v + Pi.single i s, (s • T) c + c₁, ?_⟩
  change foldWord T L v * shiftZero T c * asGen (ZMod n) T (i.1 : ZMod n) ^ s =
    foldWord T L (v + Pi.single i s) * shiftZero T ((s • T) c + c₁)
  rw [mul_assoc, shiftZero_mul_asGen_zpow, ← mul_assoc, hc₁, mul_assoc, shiftZero_mul_shiftZero,
    add_comm c₁]

private theorem normalFormWord_mul_asGen [NeZero n] (v : Fin (oneSubHom T).range.index → ℤ)
    (c a : ZMod n) :
    ∃ (v' : Fin (oneSubHom T).range.index → ℤ) (c' : ZMod n),
      normalFormWord T v c * asGen (ZMod n) T a = normalFormWord T v' c' := by
  let i := linearOrbitEquivFin T (Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) a))
  have hmki : Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) a) =
      Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) (i.1 : ZMod n)) :=
    (linearOrbitEquivFin T).injective (by simp [i])
  obtain ⟨u, hu⟩ := (orbitMk_eq_iff (ZMod n) T (.ofVal a) (.ofVal (i.1 : ZMod n))).mp hmki
  have ha : asGen (ZMod n) T a = asGen (ZMod n) T (i.1 : ZMod n) * shiftZero T u := by
    rw [asGen_mul_shiftZero, show (i.1 : ZMod n) + (u - T u) = a by dsimp at hu; rw [hu]; abel]
  obtain ⟨v', c', hvc⟩ := normalFormWord_mul_asGen_zpow T v c i 1
  rw [zpow_one] at hvc
  refine ⟨v', c' + u, ?_⟩
  rw [ha, ← mul_assoc, hvc]
  change foldWord T _ v' * shiftZero T c' * shiftZero T u = foldWord T _ v' * shiftZero T (c' + u)
  rw [mul_assoc, shiftZero_mul_shiftZero]

private theorem normalFormWord_mul_asGen_inv [NeZero n] (v : Fin (oneSubHom T).range.index → ℤ)
    (c a : ZMod n) :
    ∃ (v' : Fin (oneSubHom T).range.index → ℤ) (c' : ZMod n),
      normalFormWord T v c * (asGen (ZMod n) T a)⁻¹ = normalFormWord T v' c' := by
  let i := linearOrbitEquivFin T (Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) a))
  have hmki : Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) a) =
      Quotient.mk _ (Quandle.AddAlexander.ofVal (φ := T) (i.1 : ZMod n)) :=
    (linearOrbitEquivFin T).injective (by simp [i])
  obtain ⟨u, hu⟩ := (orbitMk_eq_iff (ZMod n) T (.ofVal a) (.ofVal (i.1 : ZMod n))).mp hmki
  have hainv : (asGen (ZMod n) T a)⁻¹ =
      (asGen (ZMod n) T (i.1 : ZMod n))⁻¹ * shiftZero T (T.symm (-u)) := by
    have ha : asGen (ZMod n) T a = asGen (ZMod n) T (i.1 : ZMod n) * shiftZero T u := by
      rw [asGen_mul_shiftZero, show (i.1 : ZMod n) + (u - T u) = a by dsimp at hu; rw [hu]; abel]
    rw [ha, mul_inv_rev, shiftZero_inv, shiftZero_mul_asGen_inv]
  obtain ⟨v', c', hvc⟩ := normalFormWord_mul_asGen_zpow T v c i (-1)
  rw [zpow_neg_one] at hvc
  refine ⟨v', c' + T.symm (-u), ?_⟩
  rw [hainv, ← mul_assoc, hvc]
  change foldWord T _ v' * shiftZero T c' * shiftZero T (T.symm (-u)) =
    foldWord T _ v' * shiftZero T (c' + T.symm (-u))
  rw [mul_assoc, shiftZero_mul_shiftZero]

private theorem normalFormWord_zero_zero : normalFormWord T 0 0 = 1 := by
  have hfold (L : List (Fin (oneSubHom T).range.index)) : foldWord T L 0 = 1 := by
    induction L with
    | nil => rfl
    | cons j L' ih => rw [foldWord_cons, Pi.zero_apply, zpow_zero, one_mul, ih]
  rw [normalFormWord_def]
  change foldWord T (List.finRange (oneSubHom T).range.index).reverse 0 * shiftZero T 0 = 1
  rw [hfold, shiftZero_zero, mul_one]

/-- Every element of `Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)` admits a normal form
representation (`formenormale` at `main.tex:839`). -/
theorem exists_normalFormWord [NeZero n]
    (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    ∃ (v : Fin (oneSubHom T).range.index → ℤ) (c : ZMod n), g = normalFormWord T v c := by
  have hg : g ∈ Subgroup.closure (Set.range (asElem : Quandle.AddAlexander (ZMod n) T → _)) := by
    rw [closure_range_asElem]; trivial
  have hact :
      (∀ v c, ∃ v' c', normalFormWord T v c * g = normalFormWord T v' c') ∧
        (∀ v c, ∃ v' c', normalFormWord T v c * g⁻¹ = normalFormWord T v' c') := by
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      rw [show asElem x = asGen (ZMod n) T x.val by
        rw [asGen_def, Quandle.AddAlexander.ofVal_val]]
      exact ⟨fun v c ↦ normalFormWord_mul_asGen T v c x.val,
        fun v c ↦ normalFormWord_mul_asGen_inv T v c x.val⟩
    | one =>
      exact ⟨fun v c ↦ ⟨v, c, by rw [mul_one]⟩, fun v c ↦ ⟨v, c, by rw [inv_one, mul_one]⟩⟩
    | mul u w _ _ ihu ihw =>
      refine ⟨fun v c ↦ ?_, fun v c ↦ ?_⟩
      · obtain ⟨v₁, c₁, h₁⟩ := ihu.1 v c; obtain ⟨v₂, c₂, h₂⟩ := ihw.1 v₁ c₁
        exact ⟨v₂, c₂, by rw [← mul_assoc, h₁, h₂]⟩
      · obtain ⟨v₁, c₁, h₁⟩ := ihw.2 v c; obtain ⟨v₂, c₂, h₂⟩ := ihu.2 v₁ c₁
        exact ⟨v₂, c₂, by rw [mul_inv_rev, ← mul_assoc, h₁, h₂]⟩
    | inv u _ ihu => exact ⟨ihu.2, fun v c ↦ by rw [inv_inv]; exact ihu.1 v c⟩
  obtain ⟨v, c, hvc⟩ := hact.1 0 0
  rw [normalFormWord_zero_zero, one_mul] at hvc
  exact ⟨v, c, hvc⟩

/-- Injectivity of `normalFormHom T` (Main Theorem `thm:normalform` at `main.tex:744` and
Introduction Theorem 2 at `main.tex:173`). -/
theorem normalFormHom_injective [NeZero n] : Function.Injective (normalFormHom T) := by
  intro g₁ g₂ h
  obtain ⟨v₁, c₁, rfl⟩ := exists_normalFormWord T g₁
  obtain ⟨v₂, c₂, rfl⟩ := exists_normalFormWord T g₂
  have hfst : v₁ = v₂ := by simpa using congrArg fstVecSD h
  subst hfst
  have hsnd : weight (ZMod n) T (normalFormWord T v₁ c₁) =
      weight (ZMod n) T (normalFormWord T v₁ c₂) := by simpa using congrArg sndVecSD h
  have hweight (c : ZMod n) :
      weight (ZMod n) T (normalFormWord T v₁ c) =
        weight (ZMod n) T (foldWord T (List.finRange (oneSubHom T).range.index).reverse v₁) +
          (c - T c) := by
    rw [normalFormWord_def]
    change weight (ZMod n) T (foldWord T _ v₁ * shiftZero T c) = _
    have hdeg0 : degHom (Quandle.AddAlexander (ZMod n) T) (shiftZero T c) = 0 := by
      simp [shiftZero]
    have hw0 : weight (ZMod n) T (shiftZero T c) = c - T c := by
      rw [shiftZero, weight_mul, weight_inv, weight_asGen, weight_asGen, degHom_asGen]; simp
    rw [weight_mul, hdeg0, zero_zsmul, AddAut.zero_apply, hw0]
  rw [hweight c₁, hweight c₂] at hsnd
  rw [normalFormWord_def, normalFormWord_def, add_left_cancel hsnd]

end NormalFormTheorem

/-! ### Explicit Weight Formula (`geomSumT`) and Orbit Projection -/

section WeightFormula

/-- View an additive automorphism `T : AddAut M` as an endomorphism in `AddMonoid.End M`. -/
def addAutEnd {M : Type*} [AddZeroClass M] (T : AddAut M) : AddMonoid.End M :=
  T.toAddMonoidHom

/-- Evaluation of `addAutEnd T` on `x : M`. -/
@[simp, grind =] theorem addAutEnd_apply {M : Type*} [AddZeroClass M] (T : AddAut M) (x : M) :
    addAutEnd T x = T x := by rfl

/-- `addAutEnd (0 : AddAut M) = 1`. -/
@[simp] theorem addAutEnd_zero {M : Type*} [AddZeroClass M] :
    addAutEnd (0 : AddAut M) = 1 := by
  ext x
  change (0 : AddAut M) x = (1 : AddMonoid.End M) x
  rw [AddAut.zero_apply, AddMonoid.End.one_apply]

/-- `addAutEnd` turns `AddAut` addition (composition) into endomorphism multiplication. -/
theorem addAutEnd_add {M : Type*} [AddZeroClass M] (S T : AddAut M) :
    addAutEnd (S + T) = addAutEnd S * addAutEnd T := by
  ext x
  change (S + T) x = (addAutEnd S * addAutEnd T) x
  rw [AddMonoid.End.coe_mul]
  rfl

/-- Polynomial evaluation $\frac{T^k - 1}{T - 1} \in \mathrm{End}(M)$ for $k \in \mathbb{Z}$,
defined as $\sum_{j=0}^{k-1} T^j$ for $k \ge 0$ and $-\sum_{j=1}^{-k} T^{-j}$ for $k < 0$. -/
def geomSumT {M : Type*} [AddCommGroup M] (T : AddAut M) : ℤ → AddMonoid.End M
  | Int.ofNat m => ∑ j ∈ Finset.range m, addAutEnd ((j : ℤ) • T)
  | Int.negSucc m => -∑ j ∈ Finset.range (m + 1), addAutEnd ((-((j + 1 : ℕ) : ℤ)) • T)

/-- Definitional unfolding of `geomSumT`. -/
theorem geomSumT_def {M : Type*} [AddCommGroup M] (T : AddAut M) (k : ℤ) :
    geomSumT T k =
      match k with
      | Int.ofNat m => ∑ j ∈ Finset.range m, addAutEnd ((j : ℤ) • T)
      | Int.negSucc m => -∑ j ∈ Finset.range (m + 1), addAutEnd ((-((j + 1 : ℕ) : ℤ)) • T) := by
  rfl

private theorem geomSumT_ofNat {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℕ) :
    geomSumT T (Int.ofNat m) = ∑ j ∈ Finset.range m, addAutEnd ((j : ℤ) • T) := by rfl

private theorem geomSumT_negSucc {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℕ) :
    geomSumT T (Int.negSucc m) =
      -∑ j ∈ Finset.range (m + 1), addAutEnd ((-((j + 1 : ℕ) : ℤ)) • T) := by rfl

/-- `geomSumT T 0 = 0`. -/
@[simp] theorem geomSumT_zero {M : Type*} [AddCommGroup M] (T : AddAut M) :
    geomSumT T 0 = 0 := by
  change geomSumT T (Int.ofNat 0) = 0
  rw [geomSumT_ofNat, Finset.range_zero, Finset.sum_empty]

/-- `geomSumT T 1 = 1` (the identity endomorphism). -/
@[simp] theorem geomSumT_one {M : Type*} [AddCommGroup M] (T : AddAut M) :
    geomSumT T 1 = 1 := by
  change geomSumT T (Int.ofNat 1) = 1
  rw [geomSumT_ofNat, Finset.sum_range_one]
  simp

/-- Right-shift recurrence `geomSumT T (k + 1) = geomSumT T k + addAutEnd (k • T)`. -/
theorem geomSumT_add_one {M : Type*} [AddCommGroup M] (T : AddAut M) (k : ℤ) :
    geomSumT T (k + 1) = geomSumT T k + addAutEnd (k • T) := by
  cases k with
  | ofNat m =>
    have hk : Int.ofNat m + 1 = Int.ofNat (m + 1) := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    rw [hk, geomSumT_ofNat, geomSumT_ofNat, Finset.sum_range_succ, Int.ofNat_eq_natCast]
  | negSucc m =>
    cases m with
    | zero =>
      have hk : Int.negSucc 0 + 1 = Int.ofNat 0 := by decide
      rw [hk, geomSumT_ofNat, geomSumT_negSucc]
      simp [Int.negSucc_eq]
    | succ m' =>
      have hk : Int.negSucc (m' + 1) + 1 = Int.negSucc m' := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [hk, geomSumT_negSucc, geomSumT_negSucc]
      conv_rhs => rw [Finset.sum_range_succ, neg_add, add_assoc]
      have hlast :
          -addAutEnd ((-((m' + 1 + 1 : ℕ) : ℤ)) • T) +
            addAutEnd (Int.negSucc (m' + 1) • T) = 0 := by
        rw [show -((m' + 1 + 1 : ℕ) : ℤ) = Int.negSucc (m' + 1) by
          rw [Int.negSucc_eq]; omega, neg_add_cancel]
      rw [hlast, add_zero]

/-- Left-shift recurrence `geomSumT T (k + 1) = 1 + addAutEnd T * geomSumT T k`. -/
theorem geomSumT_add_one_eq_one_add_comp {M : Type*} [AddCommGroup M] (T : AddAut M) (k : ℤ) :
    geomSumT T (k + 1) = 1 + addAutEnd T * geomSumT T k := by
  cases k with
  | ofNat m =>
    have hk : Int.ofNat m + 1 = Int.ofNat (m + 1) := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    rw [hk, geomSumT_ofNat, geomSumT_ofNat, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_zsmul, addAutEnd_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← addAutEnd_add, Nat.cast_add, Nat.cast_one, add_comm (j : ℤ) 1, add_zsmul, one_zsmul]
  | negSucc m =>
    have hshift :
        addAutEnd T * ∑ j ∈ Finset.range (m + 1), addAutEnd ((-((j + 1 : ℕ) : ℤ)) • T) =
          1 + ∑ j ∈ Finset.range m, addAutEnd ((-((j + 1 : ℕ) : ℤ)) • T) := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      have h0 : addAutEnd T * addAutEnd ((-((0 + 1 : ℕ) : ℤ)) • T) = 1 := by
        rw [← addAutEnd_add, show T + (-((0 + 1 : ℕ) : ℤ)) • T = 0 by
          rw [Nat.zero_add, Nat.cast_one, neg_one_zsmul, add_neg_cancel], addAutEnd_zero]
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← addAutEnd_add, show T + (-((j + 1 + 1 : ℕ) : ℤ)) • T = (-((j + 1 : ℕ) : ℤ)) • T by
        rw [show -((j + 1 + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-((j + 1 : ℕ) : ℤ)) by omega,
          add_zsmul, neg_one_zsmul, add_neg_cancel_left]]
    cases m with
    | zero =>
      have hk : Int.negSucc 0 + 1 = Int.ofNat 0 := by decide
      rw [hk, geomSumT_ofNat, geomSumT_negSucc, mul_neg, hshift]
      simp
    | succ m' =>
      have hk : Int.negSucc (m' + 1) + 1 = Int.negSucc m' := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [hk, geomSumT_negSucc, geomSumT_negSucc, mul_neg, hshift]; abel

/-- Telescoping identity `(1 - addAutEnd T) * geomSumT T k = 1 - addAutEnd (k • T)`. -/
theorem one_sub_mul_geomSumT {M : Type*} [AddCommGroup M] (T : AddAut M) (k : ℤ) :
    (1 - addAutEnd T) * geomSumT T k = 1 - addAutEnd (k • T) := by
  have heq := (geomSumT_add_one T k).symm.trans (geomSumT_add_one_eq_one_add_comp T k)
  rw [sub_mul, one_mul]
  exact sub_eq_sub_iff_add_eq_add.mpr heq

/-- Weight of a generator power $e_a^k$ equals `geomSumT T k a`. -/
theorem weight_asGen_zpow {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) (k : ℤ) :
    weight M T (asGen M T a ^ k) = geomSumT T k a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hrec := congrArg (fun f : AddMonoid.End M ↦ f a)
      (geomSumT_add_one_eq_one_add_comp T (m : ℤ))
    change geomSumT T ((m : ℤ) + 1) a =
        (1 : AddMonoid.End M) a + (addAutEnd T * geomSumT T m) a at hrec
    rw [AddMonoid.End.one_apply, AddMonoid.End.coe_mul, Function.comp_apply,
      addAutEnd_apply] at hrec
    rw [zpow_add, zpow_one, weight_mul, degHom_asGen, one_zsmul, weight_asGen, ih, hrec, add_comm]
  | pred m ih =>
    have hrec := congrArg (fun f : AddMonoid.End M ↦ f a)
      (geomSumT_add_one_eq_one_add_comp T (-(m : ℤ) - 1))
    change geomSumT T (-(m : ℤ) - 1 + 1) a =
        (1 : AddMonoid.End M) a + (addAutEnd T * geomSumT T (-(m : ℤ) - 1)) a at hrec
    rw [sub_add_cancel, AddMonoid.End.one_apply, AddMonoid.End.coe_mul, Function.comp_apply,
      addAutEnd_apply] at hrec
    have hsymm : geomSumT T (-(m : ℤ) - 1) a = T.symm (geomSumT T (-(m : ℤ)) a - a) := by
      apply T.injective; rw [T.apply_symm_apply, hrec]; abel
    rw [hsymm, show -(m : ℤ) - 1 = -(m : ℤ) + -1 by omega, zpow_add, zpow_neg_one, weight_mul,
      degHom_inv, degHom_asGen, weight_inv, degHom_asGen, weight_asGen, ih, ← sub_eq_add_neg]
    simp only [neg_one_zsmul, map_sub]; rfl

variable {n : ℕ} (T : AddAut (ZMod n))

private theorem degHom_foldWord (L : List (Fin (oneSubHom T).range.index))
    (v : Fin (oneSubHom T).range.index → ℤ) :
    degHom (Quandle.AddAlexander (ZMod n) T) (foldWord T L v) = (L.map v).sum := by
  induction L with
  | nil => simp [foldWord]
  | cons j L' ih =>
    rw [foldWord_cons, degHom_mul, degHom_zpow, degHom_asGen, mul_one, ih, List.map_cons,
      List.sum_cons]

private theorem weight_foldWord_of_pairwise {L : List (Fin (oneSubHom T).range.index)}
    (hp : L.Pairwise (· > ·)) (v : Fin (oneSubHom T).range.index → ℤ) :
    weight (ZMod n) T (foldWord T L v) =
      ∑ i ∈ L.toFinset,
        ((∑ j ∈ L.toFinset with j < i, v j) • T) (geomSumT T (v i) (i.1 : ZMod n)) := by
  induction L with
  | nil => simp [foldWord]
  | cons a L' ih =>
    rw [List.pairwise_cons] at hp
    have hnodup' : L'.Nodup := (hp.2.imp fun {x y} h ↦ ne_of_gt h).nodup
    have ha_not_mem : a ∉ L' := fun h ↦ absurd (hp.1 a h) (lt_irrefl a)
    rw [foldWord_cons, weight_mul, weight_asGen_zpow, degHom_foldWord, ih hp.2]
    have hsum_tail : (L'.map v).sum = ∑ j ∈ L'.toFinset, v j := by
      simpa using (List.sum_toFinset v hnodup').symm
    have hlt_a : (insert a L'.toFinset).filter (· < a) = L'.toFinset := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
      exact ⟨fun ⟨hmem, hlt⟩ ↦ hmem.resolve_left fun h ↦ absurd (h ▸ hlt) (lt_irrefl a),
        fun hj ↦ ⟨Or.inr hj, hp.1 j hj⟩⟩
    have hsub : ∀ x ∈ L'.toFinset,
        (insert a L'.toFinset).filter (· < x) = L'.toFinset.filter (· < x) := by
      intro x hx; ext j
      simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
      refine ⟨fun ⟨hmem, hlt⟩ ↦ ⟨hmem.resolve_left fun h ↦ ?_, hlt⟩,
        fun ⟨hmem, hlt⟩ ↦ ⟨Or.inr hmem, hlt⟩⟩
      rw [h] at hlt; exact absurd (lt_trans hlt (hp.1 x (List.mem_toFinset.mp hx))) (lt_irrefl a)
    rw [hsum_tail, List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp ha_not_mem),
      hlt_a]
    congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [hsub x hx]

private theorem pairwise_gt_reverse_finRange (m : ℕ) :
    (List.finRange m).reverse.Pairwise (· > ·) := by
  rw [List.pairwise_reverse, List.pairwise_iff_getElem]
  intro i j hi hj hij; simpa using hij

/-- Explicit geometric-sum formula for `weight (ZMod n) T (normalFormWord T v c)`
(`omega` at `main.tex:862`). -/
theorem weight_normalFormWord (v : Fin (oneSubHom T).range.index → ℤ) (c : ZMod n) :
    weight (ZMod n) T (normalFormWord T v c) =
      (∑ i : Fin (oneSubHom T).range.index,
        ((∑ j ∈ Finset.Iio i, v j) • T) (geomSumT T (v i) (i.1 : ZMod n))) + (c - T c) := by
  let L := (List.finRange (oneSubHom T).range.index).reverse
  have hdeg0 : degHom (Quandle.AddAlexander (ZMod n) T) (shiftZero T c) = 0 := by
    simp [shiftZero]
  have hw0 : weight (ZMod n) T (shiftZero T c) = c - T c := by
    rw [shiftZero, weight_mul, weight_inv, weight_asGen, weight_asGen, degHom_asGen]; simp
  rw [normalFormWord_def]
  change weight (ZMod n) T (foldWord T L v * shiftZero T c) = _
  rw [weight_mul, hdeg0, zero_zsmul, AddAut.zero_apply, hw0,
    weight_foldWord_of_pairwise T (pairwise_gt_reverse_finRange _)]
  have hfinset : L.toFinset = Finset.univ := by ext i; simp [L]
  rw [hfinset]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Finset.univ.filter (· < i) = Finset.Iio i from by ext j; simp [Finset.mem_Iio]]

private theorem castHom_zsmul_addAut [NeZero n] (a : ZMod n) (k : ℤ) :
    ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) ((k • T) a) =
      ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) a := by
  have hT (x : ZMod n) :
      ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) (T x) =
        ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) x := by
    have hmem : x - T x ∈ (oneSubHom T).range := ⟨x, oneSubHom_apply T x⟩
    rw [oneSubHom_range_eq_zmultiples T,
      ← ker_castHom_eq_zmultiples (oneSubHom_range_index_dvd T), AddMonoidHom.mem_ker,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_sub, sub_eq_zero] at hmem
    exact hmem.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, add_zsmul, one_zsmul]
    change ZMod.castHom _ _ (T (((m : ℤ) • T) a)) = _
    rw [hT, ih]
  | pred m ih =>
    have hTinv (x : ZMod n) :
        ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) (T.symm x) =
          ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) x := by
      conv_rhs => rw [← T.apply_symm_apply x]
      exact (hT (T.symm x)).symm
    rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega, add_zsmul, neg_one_zsmul]
    change ZMod.castHom _ _ (T.symm (((-(m : ℤ)) • T) a)) = _
    rw [hTinv, ih]

/-- Orbit-projection compatibility between `weight` and `abVec`:
$p(\omega(g)) = \sum_i \mathrm{Ab}(g)_i \cdot i \pmod{m}$. -/
theorem castHom_weight_eq_sum_abVec [NeZero n]
    (g : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T)) :
    ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index)
        (weight (ZMod n) T g) =
      ∑ i : Fin (oneSubHom T).range.index,
        (abVec T g i : ZMod (oneSubHom T).range.index) *
          (i.1 : ZMod (oneSubHom T).range.index) := by
  let hm := oneSubHom_range_index_dvd T
  let φ₁ : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) →*
      Multiplicative (ZMod (oneSubHom T).range.index) :=
    { toFun := fun w ↦ Multiplicative.ofAdd (ZMod.castHom hm _ (weight (ZMod n) T w))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        rw [weight_mul, map_add, castHom_zsmul_addAut, ← ofAdd_add] }
  let φ₂ : Rack.EnvelGroup (Quandle.AddAlexander (ZMod n) T) →*
      Multiplicative (ZMod (oneSubHom T).range.index) :=
    { toFun := fun w ↦
        Multiplicative.ofAdd (∑ i : Fin (oneSubHom T).range.index,
          (abVec T w i : ZMod (oneSubHom T).range.index) *
            (i.1 : ZMod (oneSubHom T).range.index))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp [abVec_mul, Int.cast_add, add_mul, Finset.sum_add_distrib, ofAdd_add] }
  have hhom : φ₁ = φ₂ := by
    apply Rack.EnvelGroup.hom_ext; intro x
    have hx : Rack.toEnvelGroup (Quandle.AddAlexander (ZMod n) T) x =
        (asGen (ZMod n) T x.val)⁻¹ := by
      rw [inv_asGen, Quandle.AddAlexander.ofVal_val]
    rw [hx, map_inv, map_inv]; apply congrArg Inv.inv; apply Multiplicative.toAdd.injective
    change ZMod.castHom hm _ (weight (ZMod n) T (asGen (ZMod n) T x.val)) =
      ∑ i : Fin (oneSubHom T).range.index,
        (abVec T (asGen (ZMod n) T x.val) i : ZMod (oneSubHom T).range.index) *
          (i.1 : ZMod (oneSubHom T).range.index)
    rw [weight_asGen, abVec_asGen]
    let idx := linearOrbitEquivFin T
      (Quotient.mk (MulAction.orbitRel
        (Rack.innerAutSubgroup (Quandle.AddAlexander (ZMod n) T))
        (Quandle.AddAlexander (ZMod n) T)) (.ofVal x.val))
    have hsum :
        (∑ i : Fin (oneSubHom T).range.index,
          ((Pi.single idx (1 : ℤ) : Fin (oneSubHom T).range.index → ℤ) i :
            ZMod (oneSubHom T).range.index) *
            (i.1 : ZMod (oneSubHom T).range.index)) =
          (idx.1 : ZMod (oneSubHom T).range.index) := by
      refine (Finset.sum_eq_single idx (fun j _ hj ↦ by simp [hj])
        (fun h ↦ (h (Finset.mem_univ idx)).elim)).trans (by simp)
    rw [hsum, natCast_linearOrbitEquivFin_mk, Quandle.AddAlexander.val_ofVal]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom g)

end WeightFormula

end Papers.arxiv_2510_00830

end
