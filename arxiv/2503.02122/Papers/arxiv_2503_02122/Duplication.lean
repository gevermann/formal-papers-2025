module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Perrine Jouteur, "Symmetries of the q-deformed real projective line", arXiv:2503.02122 (v2),
https://arxiv.org/abs/2503.02122. Original paper copyright (c) 2026 Perrine Jouteur, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2503_02122/README.md. -/

public import Papers.arxiv_2503_02122.RationalQuantization
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.FieldTheory.RatFunc.Automorphism
public import TauCeti.FieldTheory.RatFunc.Mobius

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Duplication of $\mathrm{PGL}_2(\mathbb{Z})$ and Twisted Symmetries of $q$-Rationals

Formalizes Sections 1.3 and 3 (plus Section 1 equations (158) and (163)) of `arXiv:2503.02122v2`
(`quantized_symmetriesv4.tex`), extending the quantized $\mathrm{PGL}_2(\mathbb{Z})$ action on
$\mathbb{P}^1(\mathbb{Q}(q))$ to $\mathrm{PGL}_2(\mathbb{Z}) \times \mathbb{Z}_2$ via
$\tau : f(q) \mapsto f(q^{-1})$ and $\overline{I}_q = I_q \cdot \tau$:

1. **Field and projective-line involution $\tau$**: `tauRatFunc`, `tauP1`, involutivity, and
   semilinear intertwining with $\mathrm{GL}_2(\mathbb{Q}(q))$ and $\mathrm{PGL}_2(\mathbb{Q}(q))$.
2. **The transition matrix $I_q$, $\overline{I}_q$, and uniqueness (Section 3.1, Proposition lines
   1040–1096)**: `matIqLambda`, `pglIqLambda`, `matIq`, `barIq`, `matIq_mul_tau_matIq`
   ($(I_q \cdot \tau)^2 = q^{-1} t \cdot \mathrm{Id}$), `barIq_sq`, `barIq_comm_pgl2q`, and
   uniqueness of $I_q$ in $\mathrm{PGL}_2(\Lambda)$ (`pglIqLambda_unique`) and
   $\mathrm{GL}_2(\Lambda)$ up to units $\pm q^m t^n$ (`matIqLambda_unique`).
3. **Twisted operators $\overline{M}_q$, duplication group, and examples (Theorem
   `\ref{duplication}` lines 398–417; Definition lines 1099–1105; Remark lines 1107–1119; Example
   lines 1122–1164; Definition lines 1170–1181)**: `barMq`, `barMq_mul_barMq`,
   `duplicationSubgroup`, `duplicationHom`, `duplicationEquiv`, `duplicationSignEquiv`,
   `duplicationPairEquiv`, `matBarRq`, `matBarSq`, `matBarNqFull`, `matBarNq`, `matBarLq`,
   `matBarJq`, `pglL`, `matLqAlt`, `pgl_matLqAlt_eq_pglLq`, and
   $\overline{R}_q \overline{S}_q \overline{R}_q = \overline{L}_q$.
4. **Action on left and right $q$-rationals (Theorem `\ref{sharp_and_flat_bis}` lines 421–431;
   Proposition lines 1184–1202; Example lines 1204–1215; Corollary lines 1217–1226; eqs. (158)
   and (163) lines 157–164)**: $\overline{I}_q([x]^\sharp) = [x]^\flat$,
   $\overline{I}_q([x]^\flat) = [x]^\sharp$, determinant-dependent action of $\overline{M}_q$,
   $\overline{R}_q \cdot [n]^\sharp = [n + 1]^\flat$, projective `OnePoint` and finite `RatFunc ℚ`
   formulas for $[-x]^\sharp$ and $[1/x]^\sharp$ (covering $x = \infty$ and $x = 0$), and the
   Thomas transition formulas.

## Main declarations

* `tauRatFunc`, `tauRatFunc_involutive`, `tauP1`, `tauP1_sq`, `tauP1_gl_smul`, `tauP1_pgl_smul`.
* `matIqLambda`, `pglIqLambda`, `matIq`, `barIq`, `matIq_mul_tau_matIq`, `barIq_sq`,
  `barIq_comm_pgl2q`, `pglIqLambda_unique`, `matIqLambda_unique`.
* `barMq`, `barMq_mul_barMq`, `tauP1_not_mem_pgl_range`, `barIq_not_mem_pgl_range`,
  `duplicationSubgroup`, `duplicationHom`, `duplicationEquiv`, `duplicationSignEquiv`,
  `duplicationPairEquiv`, `pgl2qZPowersBarIq_smul`, `pgl2qSign_smul`, `matBarRq`, `matBarSq`,
  `matBarNqFull`, `matBarNq`, `matBarLq`, `matBarJq`, `pglL`, `matLqAlt`, `pgl_matLqAlt_eq_pglLq`,
  `matBarRq_mul_tau_matBarSq_mul_matBarRq`, `barMq_pglT_mul_pglS_mul_pglT`.
* `barIq_rightQRat`, `barIq_leftQRat`, `barMq_rightQRat_of_det_eq_one`,
  `barMq_leftQRat_of_det_eq_one`, `barMq_rightQRat_of_det_eq_neg_one`,
  `barMq_leftQRat_of_det_eq_neg_one`, `barRq_rightQRat_int`, `barRq_rightQRatVal_int_chain`,
  `rightQRat_neg_onePoint`, `rightQRat_inv_onePoint`, `thomas_transition_onePoint`,
  `rightQRatVal_neg`, `rightQRatVal_inv`, `thomas_transition_formulas`.

## Source correspondence

* Section 1 equations (158) & (163) (lines 157–164), Section 1.3 (lines 370–433, Theorems
  `\ref{duplication}` and `\ref{sharp_and_flat_bis}`), and Section 3 (lines 1023–1226) of
  `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Matrix ModularGroup OnePoint Polynomial
open scoped IntermediateField MatrixGroups OnePoint

/-! ### 1. The Involution $\tau : f(q) \mapsto f(q^{-1})$ on `RatFunc ℚ` and $\mathbb{P}^1$ -/

private noncomputable def invAutRingEquiv (K : Type*) [Field K] : RatFunc K ≃+* RatFunc K :=
  (RatFunc.mobiusAutOf (a := (0 : K)) (b := 1) (c := 1) (d := 0) (by simp)).toRingEquiv

private lemma invAutRingEquiv_X (K : Type*) [Field K] :
    invAutRingEquiv K RatFunc.X = RatFunc.X⁻¹ := by
  change RatFunc.mobiusAutOf _ RatFunc.X = RatFunc.X⁻¹; simp [RatFunc.mobiusOf_def]

private lemma invAutRingEquiv_C (K : Type*) [Field K] (c : K) :
    invAutRingEquiv K (RatFunc.C c) = RatFunc.C c := by
  change RatFunc.mobiusAutOf _ (RatFunc.C c) = RatFunc.C c
  rw [← RatFunc.algebraMap_eq_C]; exact (RatFunc.mobiusAutOf _).commutes c

private lemma invAutRingEquiv_involutive (K : Type*) [Field K] (f : RatFunc K) :
    invAutRingEquiv K (invAutRingEquiv K f) = f := by
  let σ := RatFunc.mobiusAutOf (a := (0 : K)) (b := 1) (c := 1) (d := 0) (by simp)
  have hsq : σ.trans σ = AlgEquiv.refl := by
    apply RatFunc.algEquiv_ext; simp [σ, RatFunc.mobiusOf_def]
  exact AlgEquiv.congr_fun hsq f

/-- The `ℚ`-algebra automorphism `τ : ℚ(q) ≃ₐ[ℚ] ℚ(q)` sending `q = RatFunc.X` to `q⁻¹`. -/
noncomputable def tauRatFunc : RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ :=
  AlgEquiv.ofRingEquiv (f := invAutRingEquiv ℚ) fun c ↦ by simp [eq_ratCast]

@[simp, grind =] theorem tauRatFunc_X : tauRatFunc RatFunc.X = RatFunc.X⁻¹ := invAutRingEquiv_X ℚ
@[grind =] theorem tauRatFunc_C (c : ℚ) : tauRatFunc (RatFunc.C c) = RatFunc.C c :=
  invAutRingEquiv_C ℚ c

private lemma tauRatFunc_toRingHom_apply (f : RatFunc ℚ) :
    tauRatFunc.toRingHom f = tauRatFunc f := rfl

/-- `tauRatFunc` is an involution (`τ ∘ τ = id`). -/
theorem tauRatFunc_involutive : tauRatFunc.trans tauRatFunc = AlgEquiv.refl :=
  AlgEquiv.ext (invAutRingEquiv_involutive ℚ)

@[simp, grind =] theorem tauRatFunc_apply_tauRatFunc (f : RatFunc ℚ) :
    tauRatFunc (tauRatFunc f) = f := AlgEquiv.congr_fun tauRatFunc_involutive f
@[simp] theorem tauRatFunc_symm : tauRatFunc.symm = tauRatFunc :=
  AlgEquiv.ext fun f ↦ tauRatFunc.symm_apply_eq.mpr (tauRatFunc_apply_tauRatFunc f).symm
@[grind =] theorem tauRatFunc_toRatFunc_qElem : tauRatFunc (toRatFunc qElem) = RatFunc.X⁻¹ := by
  rw [toRatFunc_qElem, tauRatFunc_X]

/-- Extension of `τ : f(q) ↦ f(q⁻¹)` to `OnePoint (RatFunc ℚ)` fixing `∞`. -/
noncomputable def tauP1 : Equiv.Perm (OnePoint (RatFunc ℚ)) where
  toFun := OnePoint.map tauRatFunc
  invFun := OnePoint.map tauRatFunc
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

@[simp, grind =] theorem tauP1_infty : tauP1 ∞ = ∞ := by rfl
@[simp, grind =] theorem tauP1_coe (f : RatFunc ℚ) :
    tauP1 (f : OnePoint (RatFunc ℚ)) = (tauRatFunc f : OnePoint (RatFunc ℚ)) := by rfl
@[simp, grind =] theorem tauP1_apply_tauP1 (x : OnePoint (RatFunc ℚ)) : tauP1 (tauP1 x) = x :=
  tauP1.left_inv x

/-- `tauP1` has order `2` in `Equiv.Perm (OnePoint (RatFunc ℚ))`. -/
@[simp] theorem tauP1_sq : tauP1 * tauP1 = 1 := Equiv.ext tauP1_apply_tauP1
@[simp] theorem tauP1_pow_two : tauP1 ^ 2 = 1 := by rw [sq, tauP1_sq]
@[simp] theorem tauP1_inv : tauP1⁻¹ = tauP1 := inv_eq_of_mul_eq_one_right tauP1_sq

/-- Semilinear intertwining of `tauP1` with the Möbius action of `GL(2, ℚ(q))`. -/
theorem tauP1_gl_smul (A : GL (Fin 2) (RatFunc ℚ)) (x : OnePoint (RatFunc ℚ)) :
    tauP1 (A • x) = (Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom A) • tauP1 x :=
  OnePoint.map_smul tauRatFunc.toRingHom A x

/-- Semilinear intertwining of `tauP1` with the Möbius action of `PGL(2, ℚ(q))`. -/
theorem tauP1_pgl_smul (g : PGL(2, RatFunc ℚ)) (x : OnePoint (RatFunc ℚ)) :
    tauP1 (g • x) = (Matrix.ProjGenLinGroup.map tauRatFunc.toRingHom g) • tauP1 x := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [OnePoint.pglMk_smul, Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul, tauP1_gl_smul]

/-! ### 2. The Transition Matrix $I_q$, $\overline{I}_q = I_q \cdot \tau$, and Uniqueness
(Section 3.1, lines 905–952) -/

private lemma mat2_eq_iff {R : Type*} (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    (!![a₁, b₁; c₁, d₁] : Matrix (Fin 2) (Fin 2) R) = !![a₂, b₂; c₂, d₂] ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨congr_fun₂ h 0 0, congr_fun₂ h 0 1, congr_fun₂ h 1 0, congr_fun₂ h 1 1⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩

private lemma mat2_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    (!![a₁, b₁; c₁, d₁] : Matrix (Fin 2) (Fin 2) R) * !![a₂, b₂; c₂, d₂] =
      !![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂; c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one {R : Type*} [CommRing R] :
    (!![(1 : R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma mat2_scalar {R : Type*} [CommRing R] (u : R) :
    Matrix.scalar (Fin 2) u = !![u, 0; 0, u] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

private lemma smul_mat2 {R : Type*} [CommRing R] (s a b c d : R) :
    s • (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) = !![s * a, s * b; s * c, s * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]

private lemma gl2_map_coe {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {A : GL (Fin 2) R} {a b c d : R} (hA : (A : Matrix (Fin 2) (Fin 2) R) = !![a, b; c, d]) :
    (Matrix.GeneralLinearGroup.map f A : Matrix (Fin 2) (Fin 2) S) = !![f a, f b; f c, f d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hA]

private noncomputable def mkGL2 {R : Type*} [CommRing R] (a b c d : R) (u : Rˣ)
    (hdet : a * d - b * c = u) : GL (Fin 2) R where
  val := !![a, b; c, d]
  inv := !![(u⁻¹ : Rˣ).val * d, -((u⁻¹ : Rˣ).val * b);
    -((u⁻¹ : Rˣ).val * c), (u⁻¹ : Rˣ).val * a]
  val_inv := by
    have hu : (u⁻¹ : Rˣ).val * u.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [mat2_mul, ← mat2_one, mat2_eq_iff]
    exact ⟨by linear_combination (u⁻¹ : Rˣ).val * hdet + hu, by ring, by ring,
      by linear_combination (u⁻¹ : Rˣ).val * hdet + hu⟩
  inv_val := by
    have hu : (u⁻¹ : Rˣ).val * u.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [mat2_mul, ← mat2_one, mat2_eq_iff]
    exact ⟨by linear_combination (u⁻¹ : Rˣ).val * hdet + hu, by ring, by ring,
      by linear_combination (u⁻¹ : Rˣ).val * hdet + hu⟩

private lemma det_mkGL2 {R : Type*} [CommRing R] (a b c d : R) (u : Rˣ)
    (hdet : a * d - b * c = u) : (mkGL2 a b c d u hdet).det = u := by
  ext; rw [Matrix.GeneralLinearGroup.val_det_apply, mkGL2, Matrix.det_fin_two]; exact hdet

private lemma tRatFunc_ne_zero : (RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X + 1 ≠ 0 := fun h ↦
  tLaurent_ne_zero <| laurentToLambda_injective <| toRatFunc_injective <| by
    rw [← tElem_def, toRatFunc_tElem, h, map_zero, map_zero]

private lemma one_sub_X_ne_zero : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := fun h ↦ by
  have hp : (Polynomial.X : ℚ[X]) = 1 :=
    FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) (by simpa using (by linear_combination -h))
  have := congrArg (Polynomial.eval (0 : ℚ)) hp; norm_num at this

private noncomputable def mkRatGL2 (a b c d : RatFunc ℚ) {δ : RatFunc ℚ} (hδ : δ ≠ 0)
    (hdet : a * d - b * c = δ) : GL (Fin 2) (RatFunc ℚ) :=
  mkGL2 a b c d (Units.mk0 δ hδ) (by simpa using hdet)

private lemma mk_eq_mk_of_val_mul_scalar (A B : GL (Fin 2) (RatFunc ℚ)) {s : RatFunc ℚ}
    (hs : s ≠ 0) (h : (A : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) * Matrix.scalar (Fin 2) s = B) :
    Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B :=
  Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 s hs, Units.ext <| by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0, h]⟩

/-- The transition matrix `I_q = !![1, q - 1; 1 - q, q]` in `GL(2, Λ)`. -/
noncomputable def matIqLambda : GL (Fin 2) LambdaRing :=
  mkGL2 1 (qElem - 1) (1 - qElem) qElem tUnit (by rw [val_tUnit, tElem_eq]; ring)

@[simp, grind =] theorem coe_matIqLambda :
    (matIqLambda : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![1, qElem - 1; 1 - qElem, qElem] := by rfl
@[simp, grind =] theorem det_matIqLambda : matIqLambda.det = tUnit := det_mkGL2 _ _ _ _ _ _

/-- Projective class `[I_q]` in `PGL(2, Λ)`. -/
noncomputable def pglIqLambda : PGL(2, LambdaRing) := Matrix.ProjGenLinGroup.mk matIqLambda

theorem pglIqLambda_def : pglIqLambda = Matrix.ProjGenLinGroup.mk matIqLambda := by rfl

/-- The transition matrix `I_q = !![1, q - 1; 1 - q, q]` in `GL(2, ℚ(q))`. -/
noncomputable def matIq : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.map toRatFunc matIqLambda

theorem matIq_def : matIq = Matrix.GeneralLinearGroup.map toRatFunc matIqLambda := by rfl

@[simp, grind =] theorem coe_matIq :
    (matIq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![1, RatFunc.X - 1; 1 - RatFunc.X, RatFunc.X] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matIq]

/-- The second quantization of identity `Ī_q := I_q · τ` on `OnePoint (RatFunc ℚ)`. -/
noncomputable def barIq : Equiv.Perm (OnePoint (RatFunc ℚ)) :=
  MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))
    (Matrix.ProjGenLinGroup.mk matIq) * tauP1

theorem barIq_def :
    barIq = MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))
      (Matrix.ProjGenLinGroup.mk matIq) * tauP1 := by rfl

@[grind =] theorem barIq_apply (x : OnePoint (RatFunc ℚ)) :
    barIq x = matIq • tauP1 x := OnePoint.pglMk_smul matIq (tauP1 x)

/-- Matrix identity `I_q · I_q(q⁻¹) = q⁻¹ (q² - q + 1) · Id` in `M₂(ℚ(q))`. -/
theorem matIq_mul_tau_matIq :
    (matIq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) *
        (Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom matIq :
          Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      ((RatFunc.X⁻¹ * (RatFunc.X ^ 2 - RatFunc.X + 1) : RatFunc ℚ) •
        (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℚ))) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [gl2_map_coe tauRatFunc.toRingHom coe_matIq, coe_matIq, mat2_mul, ← mat2_one, smul_mat2,
    mat2_eq_iff]
  simp only [tauRatFunc_toRingHom_apply, map_one, map_sub, tauRatFunc_X]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `barIq` is an involution (`Ī_q² = Id`). -/
@[simp] theorem barIq_sq : barIq * barIq = 1 := by
  ext x; change barIq (barIq x) = x
  rw [barIq_apply, barIq_apply, tauP1_gl_smul, tauP1_apply_tauP1, ← mul_smul, ← OnePoint.pglMk_smul]
  have hscalar : Matrix.ProjGenLinGroup.mk
      (matIq * Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom matIq) = 1 := by
    rw [← Matrix.ProjGenLinGroup.mk_one, eq_comm]
    refine mk_eq_mk_of_val_mul_scalar 1 _
      (mul_ne_zero (inv_ne_zero RatFunc.X_ne_zero) tRatFunc_ne_zero) ?_
    rw [Units.val_one, one_mul, Units.val_mul, matIq_mul_tau_matIq, mat2_scalar, ← mat2_one,
      smul_mat2, mat2_eq_iff]
    exact ⟨by ring, by ring, by ring, by ring⟩
  rw [hscalar, one_smul]

@[simp] theorem barIq_pow_two : barIq ^ 2 = 1 := by rw [sq, barIq_sq]
@[simp] theorem barIq_apply_barIq (x : OnePoint (RatFunc ℚ)) : barIq (barIq x) = x :=
  Equiv.congr_fun barIq_sq x
@[simp] theorem barIq_inv : barIq⁻¹ = barIq := inv_eq_of_mul_eq_one_right barIq_sq

/-- `barIq` commutes with the quantized action of every `M ∈ PGL(2, ℤ)` on
`OnePoint (RatFunc ℚ)`. -/
@[simp] theorem barIq_comm_pgl2q (M : PGL(2, ℤ)) :
    barIq * pgl2qPerm M = pgl2qPerm M * barIq := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hcomm_mat : ∀ (M : PGL(2, ℤ)) (A : GL (Fin 2) (RatFunc ℚ)) {s : RatFunc ℚ},
      (∀ x : OnePoint (RatFunc ℚ), pgl2qPerm M x = A • x) → s ≠ 0 →
      (matIq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) *
        (Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom A :
          Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) * Matrix.scalar (Fin 2) s = A * matIq →
      barIq * pgl2qPerm M = pgl2qPerm M * barIq := by
    intro M A s hMA hs hu; ext x; change barIq (pgl2qPerm M x) = pgl2qPerm M (barIq x)
    rw [hMA, hMA, barIq_apply, barIq_apply, tauP1_gl_smul, ← mul_smul, ← mul_smul,
      ← OnePoint.pglMk_smul, ← OnePoint.pglMk_smul,
      mk_eq_mk_of_val_mul_scalar (matIq * Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom A)
        (A * matIq) hs (by rw [Units.val_mul, Units.val_mul, hu])]
  have hT : barIq * pgl2qPerm pglT = pgl2qPerm pglT * barIq :=
    hcomm_mat pglT matRqRatFunc pgl2qPerm_pglT_apply hX <| by
      rw [gl2_map_coe tauRatFunc.toRingHom coe_matRqRatFunc, coe_matIq, coe_matRqRatFunc,
        mat2_scalar, mat2_mul, mat2_mul, mat2_mul, mat2_eq_iff]
      simp only [tauRatFunc_toRingHom_apply, map_one, map_zero, tauRatFunc_X]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have hS : barIq * pgl2qPerm pglS = pgl2qPerm pglS * barIq :=
    hcomm_mat pglS matSqRatFunc pgl2qPerm_pglS_apply (inv_ne_zero hX) <| by
      rw [gl2_map_coe tauRatFunc.toRingHom coe_matSqRatFunc, coe_matIq, coe_matSqRatFunc,
        mat2_scalar, mat2_mul, mat2_mul, mat2_mul, mat2_eq_iff]
      simp only [tauRatFunc_toRingHom_apply, map_one, map_zero, map_neg, map_inv₀,
        tauRatFunc_X, inv_inv]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have hN : barIq * pgl2qPerm pglN = pgl2qPerm pglN * barIq :=
    hcomm_mat pglN matNqRatFunc pgl2qPerm_pglN_apply one_ne_zero <| by
      rw [gl2_map_coe tauRatFunc.toRingHom coe_matNqRatFunc, coe_matIq, coe_matNqRatFunc,
        mat2_scalar, mat2_mul, mat2_mul, mat2_mul, mat2_eq_iff]
      simp only [tauRatFunc_toRingHom_apply, map_one, map_sub, map_neg, map_inv₀,
        tauRatFunc_X, inv_inv]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have hmem : M ∈ Subgroup.closure {pglT, pglS, pglN} := by rw [closure_pglT_pglS_pglN]; trivial
  induction hmem using Subgroup.closure_induction with
  | mem g hg => rcases hg with rfl | rfl | rfl <;> assumption
  | one => simp
  | mul g₁ g₂ _ _ ih₁ ih₂ => rw [map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  | inv g _ ih => rw [map_inv]; exact Commute.inv_right ih

@[simp] theorem barIq_pgl2qPerm_apply (M : PGL(2, ℤ)) (x : OnePoint (RatFunc ℚ)) :
    barIq (pgl2qPerm M x) = pgl2qPerm M (barIq x) :=
  Equiv.congr_fun (barIq_comm_pgl2q M) x

/-- Any `B ∈ GL(2, ℚ(q))` whose twisted operator `x ↦ B • τ(x)` commutes with `R_q` and `S_q` is
a scalar multiple of `I_q` with scalar `B 0 0`. -/
theorem eq_matIq_mul_scalar_of_comm_Rq_Sq (B : GL (Fin 2) (RatFunc ℚ))
    (hR : ∀ x : OnePoint (RatFunc ℚ),
      B • tauP1 (pgl2qPerm pglT x) = pgl2qPerm pglT (B • tauP1 x))
    (hS : ∀ x : OnePoint (RatFunc ℚ),
      B • tauP1 (pgl2qPerm pglS x) = pgl2qPerm pglS (B • tauP1 x)) :
    ∃ a : (RatFunc ℚ)ˣ, B = matIq * Matrix.GeneralLinearGroup.scalar (Fin 2) a ∧
      (a : RatFunc ℚ) = B 0 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hB : (B : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![B 0 0, B 0 1; B 1 0, B 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR_mk : Matrix.ProjGenLinGroup.mk
      (B * Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom matRqRatFunc) =
      Matrix.ProjGenLinGroup.mk (matRqRatFunc * B) :=
    eq_of_smul_eq_smul (α := OnePoint (RatFunc ℚ)) fun y ↦ by
      simpa [OnePoint.pglMk_smul, mul_smul, tauP1_gl_smul] using hR (tauP1 y)
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hR_mk
  have hdet_u : (u : RatFunc ℚ) ^ 2 = RatFunc.X ^ 2 := by
    have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
      rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.ne_zero B.det
    have hd := congrArg (fun M : GL (Fin 2) (RatFunc ℚ) ↦ (M.det : RatFunc ℚ)) hu
    simp only [Units.val_mul, map_mul, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.coe_scalar] at hd
    rw [gl2_map_coe tauRatFunc.toRingHom coe_matRqRatFunc, coe_matRqRatFunc, mat2_scalar] at hd
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, tauRatFunc_toRingHom_apply, map_one, map_zero, tauRatFunc_X] at hd
    have h1 : RatFunc.X⁻¹ * (u : RatFunc ℚ) ^ 2 = RatFunc.X :=
      mul_left_cancel₀ hdetB (by linear_combination hd)
    linear_combination RatFunc.X * h1 - (u : RatFunc ℚ) ^ 2 * inv_mul_cancel₀ hX
  have hu_mat := congrArg Units.val hu
  rw [Units.val_mul, Units.val_mul, Units.val_mul,
    gl2_map_coe tauRatFunc.toRingHom coe_matRqRatFunc, coe_matRqRatFunc,
    Matrix.GeneralLinearGroup.coe_scalar, mat2_scalar, hB, mat2_mul, mat2_mul, mat2_mul,
    mat2_eq_iff] at hu_mat
  simp only [tauRatFunc_toRingHom_apply, map_one, map_zero, tauRatFunc_X, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul] at hu_mat
  rcases hu_mat with ⟨hR00, hR01, hR10, -⟩
  have hu_eq_X : (u : RatFunc ℚ) = RatFunc.X := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_u with huX | huX
    · exact huX
    · exfalso; rw [huX] at hR00 hR10
      have hc0 : B 1 0 = 0 := ((mul_eq_zero (a := (2 : RatFunc ℚ))).mp
        (by linear_combination -hR10 - B 1 0 * inv_mul_cancel₀ hX)).resolve_left two_ne_zero
      rw [hc0] at hR00
      have hXp1 : (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
        simpa using RatFunc.C_mul_X_add_C_ne_zero (K := ℚ) (c := 1) (d := 1) (Or.inl one_ne_zero)
      have ha0 : B 0 0 = 0 := ((mul_eq_zero (a := RatFunc.X + 1)).mp
        (by linear_combination -hR00 - B 0 0 * inv_mul_cancel₀ hX)).resolve_left hXp1
      exact B.det_ne_zero (by rw [Matrix.det_fin_two, ha0, hc0]; ring)
  rw [hu_eq_X] at hR00 hR01
  have hc_eq : B 1 0 = (1 - RatFunc.X) * B 0 0 := by
    linear_combination -hR00 + B 0 0 * inv_mul_cancel₀ hX
  have hd_eq : B 1 1 = RatFunc.X * B 0 0 := by linear_combination -hR01
  have ha_ne : B 0 0 ≠ 0 := fun ha0 ↦ B.det_ne_zero (by
    rw [Matrix.det_fin_two, hc_eq, hd_eq, ha0]; ring)
  have hS_mk : Matrix.ProjGenLinGroup.mk
      (B * Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom matSqRatFunc) =
      Matrix.ProjGenLinGroup.mk (matSqRatFunc * B) :=
    eq_of_smul_eq_smul (α := OnePoint (RatFunc ℚ)) fun y ↦ by
      simpa [OnePoint.pglMk_smul, mul_smul, tauP1_gl_smul] using hS (tauP1 y)
  obtain ⟨v, hv⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hS_mk
  have hv_mat := congrArg Units.val hv
  rw [Units.val_mul, Units.val_mul, Units.val_mul,
    gl2_map_coe tauRatFunc.toRingHom coe_matSqRatFunc, coe_matSqRatFunc,
    Matrix.GeneralLinearGroup.coe_scalar, mat2_scalar, hB, mat2_mul, mat2_mul, mat2_mul,
    mat2_eq_iff] at hv_mat
  simp only [tauRatFunc_toRingHom_apply, map_one, map_zero, map_neg, map_inv₀, tauRatFunc_X,
    inv_inv, mul_zero, zero_mul, add_zero, zero_add, one_mul] at hv_mat
  rcases hv_mat with ⟨-, -, hS10, hS11⟩
  rw [hd_eq] at hS10
  have hv_eq : (v : RatFunc ℚ) = RatFunc.X⁻¹ := by
    have hXv : RatFunc.X * (v : RatFunc ℚ) = 1 :=
      mul_left_cancel₀ ha_ne (by linear_combination hS10)
    linear_combination RatFunc.X⁻¹ * hXv - (v : RatFunc ℚ) * inv_mul_cancel₀ hX
  rw [hv_eq, hc_eq] at hS11
  have hb_eq : B 0 1 = (RatFunc.X - 1) * B 0 0 := by
    linear_combination -hS11 - (1 - RatFunc.X) * B 0 0 * mul_inv_cancel₀ hX
  refine ⟨Units.mk0 (B 0 0) ha_ne, Units.ext ?_, rfl⟩
  conv_lhs => rw [hB]
  rw [Units.val_mul, coe_matIq, Matrix.GeneralLinearGroup.coe_scalar, mat2_scalar, mat2_mul,
    Units.val_mk0, hb_eq, hc_eq, hd_eq, mat2_eq_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Projective uniqueness of `I_q`: `pglIqLambda` is the unique element `P ∈ PGL(2, Λ)` whose
twisted operator `x ↦ P • τ(x)` commutes with the quantized action of `PGL(2, ℤ)` on
`OnePoint (RatFunc ℚ)`. -/
theorem pglIqLambda_unique (P : PGL(2, LambdaRing)) :
    (∀ M : PGL(2, ℤ), ∀ x : OnePoint (RatFunc ℚ),
      pglLambdaToRatFunc P • tauP1 (pgl2qPerm M x) =
        pgl2qPerm M (pglLambdaToRatFunc P • tauP1 x)) ↔
      P = pglIqLambda := by
  refine ⟨fun hcomm ↦ pglLambdaToRatFunc_injective ?_, ?_⟩
  · induction P using Matrix.ProjGenLinGroup.induction_on with | mk B =>
    rw [pglIqLambda_def, pglLambdaToRatFunc_mk, pglLambdaToRatFunc_mk, ← matIq_def]
    obtain ⟨a, ha, _⟩ := eq_matIq_mul_scalar_of_comm_Rq_Sq
      (Matrix.GeneralLinearGroup.map toRatFunc B)
      (fun x ↦ by simpa [OnePoint.pglMk_smul] using hcomm pglT x)
      (fun x ↦ by simpa [OnePoint.pglMk_smul] using hcomm pglS x)
    exact (Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨a, ha.symm⟩).symm
  · rintro rfl M x
    rw [pglIqLambda_def, pglLambdaToRatFunc_mk, ← matIq_def, OnePoint.pglMk_smul, ← barIq_apply,
      OnePoint.pglMk_smul, ← barIq_apply, barIq_pgl2qPerm_apply]

/-- Matrix uniqueness of `I_q` in `GL(2, Λ)`: if `B ∈ GL(2, Λ)` commutes via `B • τ(-)` with `R_q`
and `S_q`, then `[B] = [I_q]` in `PGL(2, Λ)`, `B = B 0 0 • I_q`, and `B 0 0` is a unit `± q^m t^n`
in `Λˣ`. -/
theorem matIqLambda_unique (B : GL (Fin 2) LambdaRing)
    (hR : ∀ x : OnePoint (RatFunc ℚ),
      Matrix.GeneralLinearGroup.map toRatFunc B • tauP1 (pgl2qPerm pglT x) =
        pgl2qPerm pglT (Matrix.GeneralLinearGroup.map toRatFunc B • tauP1 x))
    (hS : ∀ x : OnePoint (RatFunc ℚ),
      Matrix.GeneralLinearGroup.map toRatFunc B • tauP1 (pgl2qPerm pglS x) =
        pgl2qPerm pglS (Matrix.GeneralLinearGroup.map toRatFunc B • tauP1 x)) :
    Matrix.ProjGenLinGroup.mk B = pglIqLambda ∧
      (B : Matrix (Fin 2) (Fin 2) LambdaRing) =
        B 0 0 • (matIqLambda : Matrix (Fin 2) (Fin 2) LambdaRing) ∧
      ∃ m n : ℤ,
        B 0 0 = ((qUnit ^ m * tUnit ^ n : LambdaRingˣ) : LambdaRing) ∨
        B 0 0 = -((qUnit ^ m * tUnit ^ n : LambdaRingˣ) : LambdaRing) := by
  obtain ⟨a, ha, ha0⟩ := eq_matIq_mul_scalar_of_comm_Rq_Sq
    (Matrix.GeneralLinearGroup.map toRatFunc B) hR hS
  have ha0' : (a : RatFunc ℚ) = toRatFunc (B 0 0) := by
    simpa [Matrix.GeneralLinearGroup.map_apply] using ha0
  have ha_mat := congrArg Units.val ha
  rw [Units.val_mul, coe_matIq, Matrix.GeneralLinearGroup.coe_scalar, mat2_scalar, mat2_mul,
    ha0'] at ha_mat
  have hmat : (B : Matrix (Fin 2) (Fin 2) LambdaRing) =
      B 0 0 • (matIqLambda : Matrix (Fin 2) (Fin 2) LambdaRing) := by
    ext i j; apply toRatFunc_injective
    have hij := congr_fun₂ ha_mat i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.GeneralLinearGroup.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        coe_matIqLambda, Matrix.smul_apply, smul_eq_mul, map_mul, map_sub, map_one,
        toRatFunc_qElem, mul_zero, add_zero, zero_add] at hij ⊢ <;>
      linear_combination hij
  have hu00 : IsUnit (B 0 0) := by
    have hdet : IsUnit ((B : Matrix (Fin 2) (Fin 2) LambdaRing).det) := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact B.det.isUnit
    rw [hmat, coe_matIqLambda, smul_mat2, Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hdet
    rw [show B 0 0 * 1 * (B 0 0 * qElem) - B 0 0 * (qElem - 1) * (B 0 0 * (1 - qElem)) =
        B 0 0 * (B 0 0 * tElem) by rw [tElem_eq]; ring] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  refine ⟨pglLambdaToRatFunc_injective ?_, hmat, isUnit_lambda_iff.mp hu00⟩
  rw [pglIqLambda_def, pglLambdaToRatFunc_mk, pglLambdaToRatFunc_mk, ← matIq_def]
  exact (Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨a, ha.symm⟩).symm

/-! ### 3. Twisted Operators $\overline{M}_q$, Duplication Group, and Matrix Examples
(Theorem `\ref{duplication}`, lines 395–417, 956–1032) -/

/-- The twisted quantized operator `M̄_q := M_q · Ī_q` on `OnePoint (RatFunc ℚ)`. -/
noncomputable def barMq (M : PGL(2, ℤ)) : Equiv.Perm (OnePoint (RatFunc ℚ)) :=
  pgl2qPerm M * barIq

theorem barMq_def (M : PGL(2, ℤ)) : barMq M = pgl2qPerm M * barIq := by rfl
@[simp, grind =] theorem barMq_apply (M : PGL(2, ℤ)) (x : OnePoint (RatFunc ℚ)) :
    barMq M x = pgl2qPerm M (barIq x) := by rfl
@[simp] theorem barMq_one : barMq 1 = barIq := by simp [barMq]

/-- Composition of two twisted operators recovers the untwisted product: `Ā_q · B̄_q = (A B)_q`. -/
@[simp] theorem barMq_mul_barMq (A B : PGL(2, ℤ)) : barMq A * barMq B = pgl2qPerm (A * B) := by
  rw [barMq_def, barMq_def, mul_assoc (pgl2qPerm A), ← mul_assoc barIq, barIq_comm_pgl2q,
    mul_assoc (pgl2qPerm B), barIq_sq, mul_one, ← map_mul]

@[simp] theorem pgl2qPerm_mul_barMq (A B : PGL(2, ℤ)) :
    pgl2qPerm A * barMq B = barMq (A * B) := by rw [barMq_def, barMq_def, ← mul_assoc, map_mul]
@[simp] theorem barMq_mul_pgl2qPerm (A B : PGL(2, ℤ)) :
    barMq A * pgl2qPerm B = barMq (A * B) := by
  rw [barMq_def, mul_assoc, barIq_comm_pgl2q, ← mul_assoc, ← map_mul, barMq_def]

/-- `tauP1` does not belong to the Möbius group `PGL(2, ℚ(q))`. -/
theorem tauP1_not_mem_pgl_range :
    tauP1 ∉ (MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))).range := by
  rintro ⟨P, hP⟩
  induction P using Matrix.ProjGenLinGroup.induction_on with | mk H =>
  have hfix : ∀ x : OnePoint (RatFunc ℚ), H • x = tauP1 x := fun x ↦ by
    simpa [OnePoint.pglMk_smul] using Equiv.congr_fun hP x
  have hid : Matrix.ProjGenLinGroup.mk H = 1 := Matrix.ProjGenLinGroup.mk_eq_one.mpr <|
    TauCeti.mem_center_of_smul_zero_one_infty_eq_self
      (by simp [hfix]) (by simp [hfix]) (by simp [hfix])
  have hXinv : (RatFunc.X : RatFunc ℚ) = RatFunc.X⁻¹ := OnePoint.coe_eq_coe.mp <| by
    simpa [hid] using Equiv.congr_fun hP ((RatFunc.X : RatFunc ℚ) : OnePoint (RatFunc ℚ))
  have hX2 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
    linear_combination RatFunc.X * hXinv + inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℚ))
  have hpoly : (Polynomial.X ^ 2 : ℚ[X]) = 1 :=
    FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) (by simpa [map_pow] using hX2)
  have hev := congrArg (Polynomial.eval (2 : ℚ)) hpoly; norm_num at hev

/-- `barIq` does not belong to the Möbius group `PGL(2, ℚ(q))`. -/
theorem barIq_not_mem_pgl_range :
    barIq ∉ (MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))).range := fun hmem ↦
  tauP1_not_mem_pgl_range <| by
    let f := MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))
    have hprod := Subgroup.mul_mem _ (⟨(Matrix.ProjGenLinGroup.mk matIq)⁻¹, rfl⟩ : _ ∈ f.range) hmem
    rwa [barIq_def, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at hprod

/-- No quantized matrix `pgl2qPerm M` equals `barIq` as a permutation of `OnePoint (RatFunc ℚ)`. -/
theorem pgl2qPerm_ne_barIq (M : PGL(2, ℤ)) : pgl2qPerm M ≠ barIq := fun h ↦
  barIq_not_mem_pgl_range ⟨pglLambdaToRatFunc (pgl2qHom M), by
    ext x; rw [← h, pgl2qPerm_smul]; rfl⟩

/-- The subgroup of `Perm (OnePoint (RatFunc ℚ))` generated by `PGL_{2,q}(ℤ)` and `Ī_q`. -/
noncomputable def duplicationSubgroup : Subgroup (Equiv.Perm (OnePoint (RatFunc ℚ))) :=
  Subgroup.closure (Set.range pgl2qPerm ∪ {barIq})

private lemma mul_zmod2_cases (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz (Multiplicative.toAdd z) with h0 | h1
  · left; exact Multiplicative.toAdd.injective (by simpa using h0)
  · right; exact Multiplicative.toAdd.injective (by simpa using h1)

/-- Homomorphism `PGL(2, ℤ) × Multiplicative (ZMod 2) →* Perm (OnePoint (RatFunc ℚ))` sending
`(M, 1) ↦ M_q` and `(M, -1) ↦ M̄_q`. -/
noncomputable def duplicationHom :
    PGL(2, ℤ) × Multiplicative (ZMod 2) →* Equiv.Perm (OnePoint (RatFunc ℚ)) where
  toFun p := if p.2 = 1 then pgl2qPerm p.1 else barMq p.1
  map_one' := by simp
  map_mul' p₁ p₂ := by
    rcases p₁ with ⟨M₁, z₁⟩; rcases p₂ with ⟨M₂, z₂⟩
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases mul_zmod2_cases z₁ with rfl | rfl <;>
      rcases mul_zmod2_cases z₂ with rfl | rfl <;> simp [hne, hsq, map_mul]

@[simp, grind =] theorem duplicationHom_one_right (M : PGL(2, ℤ)) :
    duplicationHom (M, 1) = pgl2qPerm M := by simp [duplicationHom]
@[simp, grind =] theorem duplicationHom_ofAdd_one (M : PGL(2, ℤ)) :
    duplicationHom (M, Multiplicative.ofAdd 1) = barMq M := by
  simp [duplicationHom, (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)]

/-- `duplicationHom` is injective. -/
theorem duplicationHom_injective : Function.Injective duplicationHom := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro ⟨M, z⟩ hker; rw [MonoidHom.mem_ker] at hker
  rcases mul_zmod2_cases z with rfl | rfl
  · rw [duplicationHom_one_right] at hker
    simp [pgl2qPerm_injective (hker.trans pgl2qPerm.map_one.symm)]
  · rw [duplicationHom_ofAdd_one, barMq_def, mul_eq_one_iff_eq_inv, barIq_inv] at hker
    exact (pgl2qPerm_ne_barIq M hker).elim

/-- The image of `duplicationHom` is `duplicationSubgroup`. -/
theorem duplicationHom_range : duplicationHom.range = duplicationSubgroup := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨M, z⟩, rfl⟩
    rcases mul_zmod2_cases z with rfl | rfl
    · rw [duplicationHom_one_right]; exact Subgroup.subset_closure (Or.inl ⟨M, rfl⟩)
    · rw [duplicationHom_ofAdd_one, barMq_def]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨M, rfl⟩))
        (Subgroup.subset_closure (Or.inr rfl))
  · rw [duplicationSubgroup, Subgroup.closure_le]
    rintro g (⟨M, rfl⟩ | rfl)
    · exact ⟨(M, 1), duplicationHom_one_right M⟩
    · exact ⟨(1, Multiplicative.ofAdd 1), by simp⟩

/-- Group isomorphism `PGL(2, ℤ) × Multiplicative (ZMod 2) ≃* duplicationSubgroup`. -/
noncomputable def duplicationEquiv :
    PGL(2, ℤ) × Multiplicative (ZMod 2) ≃* duplicationSubgroup :=
  (MulEquiv.ofBijective duplicationHom.rangeRestrict
    ⟨fun _ _ h ↦ duplicationHom_injective (congrArg Subtype.val h),
     duplicationHom.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr duplicationHom_range)

@[simp] theorem coe_duplicationEquiv_apply (p : PGL(2, ℤ) × Multiplicative (ZMod 2)) :
    (duplicationEquiv p : Equiv.Perm (OnePoint (RatFunc ℚ))) = duplicationHom p := by rfl

private def unitsIntMulEquivZMod2 : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  invFun z := if z = 1 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv z := by rcases mul_zmod2_cases z with rfl | rfl <;> decide
  map_mul' u₁ u₂ := by
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;> decide

/-- Multiplicative `{1, -1} = ℤˣ` isomorphism `PGL(2, ℤ) × ℤˣ ≃* duplicationSubgroup`. -/
noncomputable def duplicationSignEquiv : PGL(2, ℤ) × ℤˣ ≃* duplicationSubgroup :=
  (MulEquiv.prodCongr (MulEquiv.refl (PGL(2, ℤ))) unitsIntMulEquivZMod2).trans duplicationEquiv

@[simp] theorem coe_duplicationSignEquiv_pos (M : PGL(2, ℤ)) :
    (duplicationSignEquiv (M, 1) : Equiv.Perm (OnePoint (RatFunc ℚ))) = pgl2qPerm M :=
  duplicationHom_one_right M

@[simp] theorem coe_duplicationSignEquiv_neg (M : PGL(2, ℤ)) :
    (duplicationSignEquiv (M, -1) : Equiv.Perm (OnePoint (RatFunc ℚ))) = barMq M := by
  change duplicationHom (M, unitsIntMulEquivZMod2 (-1)) = barMq M
  rw [show unitsIntMulEquivZMod2 (-1) = Multiplicative.ofAdd 1 by decide, duplicationHom_ofAdd_one]

/-- Explicit action formula for `duplicationSignEquiv` on `OnePoint (RatFunc ℚ)`. -/
theorem duplicationSignEquiv_smul (M : PGL(2, ℤ)) (ε : ℤˣ) (f : OnePoint (RatFunc ℚ)) :
    (duplicationSignEquiv (M, ε) : Equiv.Perm (OnePoint (RatFunc ℚ))) f =
      if ε = 1 then pgl2qPerm M f else barMq M f := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [show (-1 : ℤˣ) ≠ 1 by decide]

/-- The subgroup generated by `barIq` has carrier `{1, barIq}`. -/
theorem zpowers_barIq_carrier :
    (Subgroup.zpowers barIq : Set (Equiv.Perm (OnePoint (RatFunc ℚ)))) = {1, barIq} := by
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) (fun hb ↦ ⟨1, by simp [hb]⟩)⟩
  rintro ⟨k, rfl⟩
  induction k using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ m ih => rw [_root_.zpow_add_one]; rcases ih with h | h <;> simp [h]
  | pred m ih => rw [_root_.zpow_sub_one, barIq_inv]; rcases ih with h | h <;> simp [h]

private noncomputable def unitsIntToZPowersBarIqHom : ℤˣ →* Subgroup.zpowers barIq where
  toFun u := if u = 1 then 1 else ⟨barIq, Subgroup.mem_zpowers barIq⟩
  map_one' := by simp
  map_mul' u₁ u₂ := by
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;> ext <;> simp

private noncomputable def unitsIntEquivZPowersBarIq : ℤˣ ≃* Subgroup.zpowers barIq :=
  MulEquiv.ofBijective unitsIntToZPowersBarIqHom
    ⟨fun u₁ u₂ h ↦ by
      have hne : barIq ≠ 1 := fun h1 ↦ barIq_not_mem_pgl_range (h1 ▸ ⟨1, map_one _⟩)
      have hval := congrArg Subtype.val h
      rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or u₂ with rfl | rfl
      · rfl
      · exact (hne (by simpa [unitsIntToZPowersBarIqHom] using hval.symm)).elim
      · exact (hne (by simpa [unitsIntToZPowersBarIqHom] using hval)).elim
      · rfl,
     fun z ↦ by
      have hz : (z : Equiv.Perm (OnePoint (RatFunc ℚ))) = 1 ∨
          (z : Equiv.Perm (OnePoint (RatFunc ℚ))) = barIq := by
        simpa [← SetLike.mem_coe, zpowers_barIq_carrier] using z.2
      rcases hz with h1 | hbar
      · exact ⟨1, Subtype.ext (by simp [unitsIntToZPowersBarIqHom, h1])⟩
      · exact ⟨-1, Subtype.ext (by simp [unitsIntToZPowersBarIqHom, hbar])⟩⟩

/-- Group isomorphism `PGL(2, ℤ) × ℤˣ ≃* PGL_{2,q}(ℤ) × {Id, Ī_q}` sending `(M, 1) ↦ (M_q, Id)`
and `(M, -1) ↦ (M_q, Ī_q)`. -/
noncomputable def duplicationPairEquiv :
    PGL(2, ℤ) × ℤˣ ≃* pgl2qHom.range × Subgroup.zpowers barIq :=
  MulEquiv.prodCongr pgl2qEquiv unitsIntEquivZPowersBarIq

/-- Group isomorphism `PGL_{2,q}(ℤ) × {Id, Ī_q} ≃* duplicationSubgroup`. -/
noncomputable def duplicationPairSubgroupEquiv :
    pgl2qHom.range × Subgroup.zpowers barIq ≃* duplicationSubgroup :=
  duplicationPairEquiv.symm.trans duplicationSignEquiv

@[simp] theorem coe_duplicationPairSubgroupEquiv_one (M : PGL(2, ℤ)) :
    (duplicationPairSubgroupEquiv (pgl2qEquiv M, 1) : Equiv.Perm (OnePoint (RatFunc ℚ))) =
      pgl2qPerm M := by
  have hpair : (pgl2qEquiv M, (1 : Subgroup.zpowers barIq)) = duplicationPairEquiv (M, 1) :=
    Prod.ext rfl (map_one unitsIntEquivZPowersBarIq).symm
  change (duplicationSignEquiv (duplicationPairEquiv.symm (pgl2qEquiv M, 1)) :
    Equiv.Perm (OnePoint (RatFunc ℚ))) = pgl2qPerm M
  rw [hpair, MulEquiv.symm_apply_apply, coe_duplicationSignEquiv_pos]

@[simp] theorem coe_duplicationPairSubgroupEquiv_barIq (M : PGL(2, ℤ)) :
    (duplicationPairSubgroupEquiv (pgl2qEquiv M, ⟨barIq, Subgroup.mem_zpowers barIq⟩) :
      Equiv.Perm (OnePoint (RatFunc ℚ))) = barMq M := by
  have hneg : unitsIntEquivZPowersBarIq (-1) = ⟨barIq, Subgroup.mem_zpowers barIq⟩ := by
    change unitsIntToZPowersBarIqHom (-1) = _; simp [unitsIntToZPowersBarIqHom]
  have hpair : (pgl2qEquiv M, ⟨barIq, Subgroup.mem_zpowers barIq⟩) =
      duplicationPairEquiv (M, -1) := Prod.ext rfl hneg.symm
  change (duplicationSignEquiv (duplicationPairEquiv.symm _) :
    Equiv.Perm (OnePoint (RatFunc ℚ))) = barMq M
  rw [hpair, MulEquiv.symm_apply_apply, coe_duplicationSignEquiv_neg]

/-- Action of `PGL_{2,q}(ℤ) × {Id, Ī_q}` on `OnePoint (RatFunc ℚ)` sending `((M_q, T), f)` to
`M_q · T · f`. -/
noncomputable scoped instance instMulActionPGL2qZPowersBarIq :
    MulAction (pgl2qHom.range × Subgroup.zpowers barIq) (OnePoint (RatFunc ℚ)) :=
  MulAction.compHom (OnePoint (RatFunc ℚ))
    (duplicationSubgroup.subtype.comp duplicationPairSubgroupEquiv.toMonoidHom)

/-- Explicit formulas for the action of `PGL_{2,q}(ℤ) × {Id, Ī_q}` on `OnePoint (RatFunc ℚ)`. -/
theorem pgl2qZPowersBarIq_smul (M : PGL(2, ℤ)) (T : Subgroup.zpowers barIq)
    (f : OnePoint (RatFunc ℚ)) :
    ((pgl2qEquiv M, T) : pgl2qHom.range × Subgroup.zpowers barIq) • f =
      pgl2qPerm M ((T : Equiv.Perm (OnePoint (RatFunc ℚ))) f) ∧
    ((pgl2qEquiv M, (1 : Subgroup.zpowers barIq)) :
        pgl2qHom.range × Subgroup.zpowers barIq) • f = pgl2qPerm M f ∧
    ((pgl2qEquiv M, ⟨barIq, Subgroup.mem_zpowers barIq⟩) :
        pgl2qHom.range × Subgroup.zpowers barIq) • f = barMq M f := by
  have h1 : ((pgl2qEquiv M, (1 : Subgroup.zpowers barIq)) :
      pgl2qHom.range × Subgroup.zpowers barIq) • f = pgl2qPerm M f := by
    change (duplicationPairSubgroupEquiv (pgl2qEquiv M, 1) :
      Equiv.Perm (OnePoint (RatFunc ℚ))) f = _
    simp
  have hb : ((pgl2qEquiv M, ⟨barIq, Subgroup.mem_zpowers barIq⟩) :
      pgl2qHom.range × Subgroup.zpowers barIq) • f = barMq M f := by
    change (duplicationPairSubgroupEquiv (pgl2qEquiv M, ⟨barIq, Subgroup.mem_zpowers barIq⟩) :
      Equiv.Perm (OnePoint (RatFunc ℚ))) f = _
    simp
  refine ⟨?_, h1, hb⟩
  have hT : (T : Equiv.Perm (OnePoint (RatFunc ℚ))) = 1 ∨
      (T : Equiv.Perm (OnePoint (RatFunc ℚ))) = barIq := by
    simpa [← SetLike.mem_coe, zpowers_barIq_carrier] using T.2
  rcases hT with hT1 | hTb
  · rw [show T = 1 from Subtype.ext hT1]; simpa using h1
  · rw [show T = ⟨barIq, Subgroup.mem_zpowers barIq⟩ from Subtype.ext hTb]; simpa using hb

/-- Quantized duplication action of `PGL_{2,q}(ℤ) × ℤˣ` on `OnePoint (RatFunc ℚ)` sending
`((M_q, 1), f) ↦ M_q · f` and `((M_q, -1), f) ↦ M̄_q · f`. -/
noncomputable scoped instance instMulActionPGL2qSign :
    MulAction (pgl2qHom.range × ℤˣ) (OnePoint (RatFunc ℚ)) :=
  MulAction.compHom (OnePoint (RatFunc ℚ))
    (duplicationSubgroup.subtype.comp <|
      (MulEquiv.prodCongr pgl2qEquiv.symm (MulEquiv.refl ℤˣ)).trans duplicationSignEquiv
        |>.toMonoidHom)

/-- Explicit formula for the quantized duplication action of `PGL_{2,q}(ℤ) × ℤˣ` on
`OnePoint (RatFunc ℚ)`. -/
theorem pgl2qSign_smul (M : PGL(2, ℤ)) (ε : ℤˣ) (f : OnePoint (RatFunc ℚ)) :
    ((pgl2qEquiv M, ε) : pgl2qHom.range × ℤˣ) • f =
      if ε = 1 then pgl2qPerm M f else barMq M f := by
  change (duplicationSignEquiv (pgl2qEquiv.symm (pgl2qEquiv M), ε) :
    Equiv.Perm (OnePoint (RatFunc ℚ))) f = _
  rw [MulEquiv.symm_apply_apply, duplicationSignEquiv_smul]

/-- Matrix representative `!![1, q^2; 1 - q, q]` of `R̄_q` in `GL(2, ℚ(q))`. -/
noncomputable def matBarRq : GL (Fin 2) (RatFunc ℚ) :=
  mkRatGL2 1 (RatFunc.X ^ 2) (1 - RatFunc.X) RatFunc.X
    (mul_ne_zero RatFunc.X_ne_zero tRatFunc_ne_zero) (by ring)

/-- Matrix representative `!![q - 1, -q; q, q^2 - q]` of `S̄_q` in `GL(2, ℚ(q))`. -/
noncomputable def matBarSq : GL (Fin 2) (RatFunc ℚ) :=
  mkRatGL2 (RatFunc.X - 1) (-RatFunc.X) RatFunc.X (RatFunc.X ^ 2 - RatFunc.X)
    (mul_ne_zero RatFunc.X_ne_zero tRatFunc_ne_zero) (by ring)

/-- Unsimplified matrix representative `!![-t, 0; 0, q t]` of `N̄_q` in `GL(2, ℚ(q))`. -/
noncomputable def matBarNqFull : GL (Fin 2) (RatFunc ℚ) :=
  mkRatGL2 (-(RatFunc.X ^ 2 - RatFunc.X + 1)) 0 0 (RatFunc.X * (RatFunc.X ^ 2 - RatFunc.X + 1))
    (mul_ne_zero (neg_ne_zero.mpr RatFunc.X_ne_zero) (pow_ne_zero 2 tRatFunc_ne_zero)) (by ring)

/-- Simplified matrix representative `!![-1, 0; 0, q]` of `N̄_q` in `GL(2, ℚ(q))`. -/
noncomputable def matBarNq : GL (Fin 2) (RatFunc ℚ) :=
  mkRatGL2 (-1) 0 0 RatFunc.X (neg_ne_zero.mpr RatFunc.X_ne_zero) (by ring)

/-- Matrix representative `!![q, q^2 - q; 1, q^2]` of `L̄_q` in `GL(2, ℚ(q))`. -/
noncomputable def matBarLq : GL (Fin 2) (RatFunc ℚ) :=
  mkRatGL2 RatFunc.X (RatFunc.X ^ 2 - RatFunc.X) 1 (RatFunc.X ^ 2)
    (mul_ne_zero RatFunc.X_ne_zero tRatFunc_ne_zero) (by ring)

/-- Matrix representative `!![0, 1; 1, 0]` of `J̄_q` in `GL(2, ℚ(q))`. -/
noncomputable def matBarJq : GL (Fin 2) (RatFunc ℚ) := mkGL2 0 1 1 0 (-1) (by norm_num)

@[simp, grind =] theorem coe_matBarRq :
    (matBarRq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![1, RatFunc.X ^ 2; 1 - RatFunc.X, RatFunc.X] := by rfl
@[simp, grind =] theorem coe_matBarSq :
    (matBarSq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![RatFunc.X - 1, -RatFunc.X; RatFunc.X, RatFunc.X ^ 2 - RatFunc.X] := by rfl
@[simp, grind =] theorem coe_matBarNqFull :
    (matBarNqFull : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![-(RatFunc.X ^ 2 - RatFunc.X + 1), 0;
         0, RatFunc.X * (RatFunc.X ^ 2 - RatFunc.X + 1)] := by rfl
@[simp, grind =] theorem coe_matBarNq :
    (matBarNq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![-1, 0; 0, RatFunc.X] := by rfl
@[simp, grind =] theorem coe_matBarLq :
    (matBarLq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![RatFunc.X, RatFunc.X ^ 2 - RatFunc.X; 1, RatFunc.X ^ 2] := by rfl
@[simp, grind =] theorem coe_matBarJq :
    (matBarJq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![0, 1; 1, 0] := by rfl

/-- Classical lower-triangular generator `L = R S R` in `PGL(2, ℤ)`. -/
def pglL : PGL(2, ℤ) := pglT * pglS * pglT

theorem pglL_def : pglL = pglT * pglS * pglT := by rfl

/-- Quantization of `L = R S R` in `PGL(2, Λ)` equals `pglLq`. -/
theorem pgl2qHom_pglL : pgl2qHom pglL = pglLq := by
  rw [pglL_def, map_mul, map_mul, pgl2qHom_pglT, pgl2qHom_pglS, pglLq_eq_pglRq_mul_pglSq_mul_pglRq]

/-- Normalized matrix `!![1, 0; 1, q⁻¹]` representing `L_q` in `GL(2, Λ)`. -/
noncomputable def matLqAlt : GL (Fin 2) LambdaRing :=
  mkGL2 1 0 1 ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) qUnit⁻¹ (by simp)

@[simp, grind =] theorem coe_matLqAlt :
    (matLqAlt : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![1, 0; 1, ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)] := by rfl

/-- Projective equality `[!![1, 0; 1, q⁻¹]] = pglLq` in `PGL(2, Λ)`. -/
theorem pgl_matLqAlt_eq_pglLq : Matrix.ProjGenLinGroup.mk matLqAlt = pglLq := by
  rw [pglLq_def, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨qUnit, Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, matLq_apply]

/-- Explicit action of `R̄_q` as `matBarRq • τ(-)` on `OnePoint (RatFunc ℚ)`. -/
theorem barMq_pglT_eq (x : OnePoint (RatFunc ℚ)) : barMq pglT x = matBarRq • tauP1 x := by
  rw [barMq_apply, pgl2qPerm_pglT_apply, barIq_apply, ← mul_smul]
  rw [show matRqRatFunc * matIq = matBarRq from Units.ext <| by
    rw [Units.val_mul, coe_matRqRatFunc, coe_matIq, coe_matBarRq, mat2_mul, mat2_eq_iff]
    exact ⟨by ring, by ring, by ring, by ring⟩]

/-- Explicit action of `S̄_q` as `matBarSq • τ(-)` on `OnePoint (RatFunc ℚ)`. -/
theorem barMq_pglS_eq (x : OnePoint (RatFunc ℚ)) : barMq pglS x = matBarSq • tauP1 x := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [barMq_apply, pgl2qPerm_pglS_apply, barIq_apply, ← mul_smul, ← OnePoint.pglMk_smul,
    mk_eq_mk_of_val_mul_scalar (matSqRatFunc * matIq) matBarSq hX (by
      rw [Units.val_mul, coe_matSqRatFunc, coe_matIq, coe_matBarSq, mat2_scalar, mat2_mul, mat2_mul,
        mat2_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring), OnePoint.pglMk_smul]

/-- Unsimplified matrix action of `N̄_q` as `matBarNqFull • τ(-)` on `OnePoint (RatFunc ℚ)`. -/
theorem barMq_pglN_eq_full (x : OnePoint (RatFunc ℚ)) : barMq pglN x = matBarNqFull • tauP1 x := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [barMq_apply, pgl2qPerm_pglN_apply, barIq_apply, ← mul_smul, ← OnePoint.pglMk_smul,
    mk_eq_mk_of_val_mul_scalar (matNqRatFunc * matIq) matBarNqFull hX (by
      rw [Units.val_mul, coe_matNqRatFunc, coe_matIq, coe_matBarNqFull, mat2_scalar, mat2_mul,
        mat2_mul, mat2_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring), OnePoint.pglMk_smul]

/-- Simplified matrix action of `N̄_q` as `matBarNq • τ(-)` on `OnePoint (RatFunc ℚ)`. -/
theorem barMq_pglN_eq (x : OnePoint (RatFunc ℚ)) : barMq pglN x = matBarNq • tauP1 x := by
  rw [barMq_pglN_eq_full, ← OnePoint.pglMk_smul,
    ← mk_eq_mk_of_val_mul_scalar matBarNq matBarNqFull tRatFunc_ne_zero (by
      rw [coe_matBarNq, coe_matBarNqFull, mat2_scalar, mat2_mul, mat2_eq_iff]
      exact ⟨by ring, by ring, by ring, by ring⟩), OnePoint.pglMk_smul]

/-- Matrix identity `R̄_q · S̄_q(q⁻¹) · R̄_q = q⁻¹ (q² - q + 1) · !![q, q² - q; 1, q²]`. -/
theorem matBarRq_mul_tau_matBarSq_mul_matBarRq :
    (matBarRq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) *
        (Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom matBarSq :
          Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) *
        (matBarRq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      ((RatFunc.X⁻¹ * (RatFunc.X ^ 2 - RatFunc.X + 1) : RatFunc ℚ) •
        (matBarLq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ))) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [gl2_map_coe tauRatFunc.toRingHom coe_matBarSq, coe_matBarRq, coe_matBarLq, mat2_mul,
    mat2_mul, smul_mat2, mat2_eq_iff]
  simp only [tauRatFunc_toRingHom_apply, map_sub, map_neg, map_pow, map_one, tauRatFunc_X]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Operator factorization `R̄_q · S̄_q · R̄_q = L̄_q` in `Perm (OnePoint (RatFunc ℚ))`. -/
theorem barMq_pglT_mul_pglS_mul_pglT : barMq pglT * barMq pglS * barMq pglT = barMq pglL := by
  rw [barMq_mul_barMq, pgl2qPerm_mul_barMq, pglL_def]

/-- Explicit action of `L̄_q` as `matBarLq • τ(-)` on `OnePoint (RatFunc ℚ)`. -/
theorem barMq_pglL_eq (x : OnePoint (RatFunc ℚ)) : barMq pglL x = matBarLq • tauP1 x := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [← barMq_pglT_mul_pglS_mul_pglT]
  change barMq pglT (barMq pglS (barMq pglT x)) = matBarLq • tauP1 x
  rw [barMq_pglT_eq, barMq_pglS_eq, barMq_pglT_eq, tauP1_gl_smul, tauP1_apply_tauP1, ← mul_smul,
    ← mul_smul, ← OnePoint.pglMk_smul,
    ← mk_eq_mk_of_val_mul_scalar matBarLq
      (matBarRq * Matrix.GeneralLinearGroup.map tauRatFunc.toRingHom matBarSq * matBarRq)
      (mul_ne_zero (inv_ne_zero hX) tRatFunc_ne_zero) (by
        ext i j; have hij := congr_fun₂ matBarRq_mul_tau_matBarSq_mul_matBarRq i j
        fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar_apply, mul_comm] using hij.symm),
    OnePoint.pglMk_smul]

/-- Explicit action of `J̄_q` as `matBarJq • τ(-)` on `OnePoint (RatFunc ℚ)`. -/
theorem barMq_pglJ_eq (x : OnePoint (RatFunc ℚ)) : barMq pglJ x = matBarJq • tauP1 x := by
  rw [barMq_apply, pgl2qPerm_pglJ_apply, barIq_apply, ← mul_smul, ← OnePoint.pglMk_smul,
    ← mk_eq_mk_of_val_mul_scalar matBarJq (matJqRatFunc * matIq) tRatFunc_ne_zero (by
      rw [Units.val_mul, coe_matJqRatFunc, coe_matIq, coe_matBarJq, mat2_scalar, mat2_mul, mat2_mul,
        mat2_eq_iff]
      exact ⟨by ring, by ring, by ring, by ring⟩), OnePoint.pglMk_smul]

/-! ### 4. Action on Left and Right $q$-Rational Numbers
(Theorem `\ref{sharp_and_flat_bis}`, lines 421–431, 1035–1077; eqs. (155) & (160), lines 154–161) -/

/-- `Ī_q` sends the right $q$-rational `[x]^♯` to the left $q$-rational `[x]^♭` for all
`x ∈ ℙ¹(ℚ)`. -/
@[simp] theorem barIq_rightQRat (x : OnePoint ℚ) : barIq (rightQRat x) = leftQRat x := by
  have hinf : barIq ∞ = inftyFlat := by
    rw [barIq_apply, tauP1_infty, OnePoint.smul_infty_eq_ite]
    simp [coe_matIq, one_sub_X_ne_zero, inftyFlat_def]
  obtain ⟨M, hM⟩ := ModularGroup.exists_psl2z_smul_infty_eq x
  rw [rightQRat_eq_of_smul_infty hM, leftQRat_eq_of_smul_infty hM, psl2qPerm_apply,
    barIq_pgl2qPerm_apply, hinf]

/-- `Ī_q` sends the left $q$-rational `[x]^♭` to the right $q$-rational `[x]^♯` for all
`x ∈ ℙ¹(ℚ)`. -/
@[simp] theorem barIq_leftQRat (x : OnePoint ℚ) : barIq (leftQRat x) = rightQRat x := by
  rw [← barIq_rightQRat, barIq_apply_barIq]

/-- If `det M = 1`, the twisted operator `M̄_q` sends `[x]^♯` to `[M · x]^♭`. -/
theorem barMq_rightQRat_of_det_eq_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = 1)
    (x : OnePoint ℚ) : barMq M (rightQRat x) = leftQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  rw [barMq_apply, barIq_rightQRat, pgl2qPerm_leftQRat_of_det_eq_one hM]

/-- If `det M = 1`, the twisted operator `M̄_q` sends `[x]^♭` to `[M · x]^♯`. -/
theorem barMq_leftQRat_of_det_eq_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = 1)
    (x : OnePoint ℚ) : barMq M (leftQRat x) = rightQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  rw [barMq_apply, barIq_leftQRat, pgl2qPerm_rightQRat_of_det_eq_one hM]

/-- If `det M = -1`, the twisted operator `M̄_q` preserves right $q$-rationals:
`M̄_q([x]^♯) = [M · x]^♯`. -/
theorem barMq_rightQRat_of_det_eq_neg_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    (x : OnePoint ℚ) : barMq M (rightQRat x) = rightQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  rw [barMq_apply, barIq_rightQRat, pgl2qPerm_leftQRat_of_det_eq_neg_one hM]

/-- If `det M = -1`, the twisted operator `M̄_q` preserves left $q$-rationals:
`M̄_q([x]^♭) = [M · x]^♭`. -/
theorem barMq_leftQRat_of_det_eq_neg_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    (x : OnePoint ℚ) : barMq M (leftQRat x) = leftQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  rw [barMq_apply, barIq_leftQRat, pgl2qPerm_rightQRat_of_det_eq_neg_one hM]

/-- Action of `R̄_q` on integer right $q$-rationals: `R̄_q · [n]^♯ = [n + 1]^♭` for all `n : ℤ`. -/
theorem barRq_rightQRat_int (n : ℤ) :
    barMq pglT (rightQRat (n : ℚ)) = leftQRat ((n + 1 : ℚ) : OnePoint ℚ) := by
  have hact : ModularGroup.pgl2zToPGL2 ℚ pglT • ((n : ℚ) : OnePoint ℚ) =
      ((n + 1 : ℚ) : OnePoint ℚ) := by
    rw [pglT_def, ModularGroup.pgl2zToPGL2_toPGL_smul]
    simpa using ModularGroup.psl2zToPSL2_T_zpow_smul_coe 1 (n : ℚ)
  rw [barMq_rightQRat_of_det_eq_one (by rw [pglT_def, ModularGroup.pglDet_toPGL]), hact]

/-- Chain of explicit rational-function identities proving `R̄_q · [n]^♯ = [n + 1]^♭`. -/
theorem barRq_rightQRatVal_int_chain (n : ℤ) :
    (1 - RatFunc.X) * tauRatFunc (rightQRatVal n) + RatFunc.X = RatFunc.X ^ (1 - n) ∧
    (tauRatFunc (rightQRatVal n) + RatFunc.X ^ 2) /
        ((1 - RatFunc.X) * tauRatFunc (rightQRatVal n) + RatFunc.X) =
      RatFunc.X ^ (n - 1) * tauRatFunc (rightQRatVal n) + RatFunc.X ^ (n + 1) ∧
    RatFunc.X ^ (n - 1) * tauRatFunc (rightQRatVal n) + RatFunc.X ^ (n + 1) =
      rightQRatVal n + RatFunc.X ^ (n + 1) ∧
    rightQRatVal n + RatFunc.X ^ (n + 1) = leftQRatVal ((n + 1 : ℚ) : OnePoint ℚ) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq : (1 - RatFunc.X) * rightQRatVal n = 1 - RatFunc.X ^ n := by
    have h := sub_one_mul_qIntZ qUnitRatFunc n
    rw [← rightQRatVal_intCast, val_qUnitRatFunc, Units.val_zpow_eq_zpow_val,
      val_qUnitRatFunc] at h
    linear_combination -h
  have htau : (1 - RatFunc.X⁻¹) * tauRatFunc (rightQRatVal n) = 1 - RatFunc.X ^ (-n) := by
    simpa [map_mul, map_sub, map_one, map_zpow₀, _root_.inv_zpow, _root_.zpow_neg] using
      congrArg tauRatFunc hq
  have hden : (1 - RatFunc.X) * tauRatFunc (rightQRatVal n) + RatFunc.X = RatFunc.X ^ (1 - n) := by
    have hmul : -RatFunc.X * ((1 - RatFunc.X⁻¹) * tauRatFunc (rightQRatVal n)) =
        (1 - RatFunc.X) * tauRatFunc (rightQRatVal n) := by field_simp; ring
    have hp : (RatFunc.X : RatFunc ℚ) * RatFunc.X ^ (-n) = RatFunc.X ^ (1 - n) := by
      rw [sub_eq_add_neg, zpow_add₀ hX, zpow_one]
    linear_combination -hmul + (-RatFunc.X) * htau + hp
  have hp1 : (RatFunc.X : RatFunc ℚ) ^ (n - 1) * RatFunc.X ^ (1 - n) = 1 := by
    rw [← zpow_add₀ hX, show (n - 1) + (1 - n) = 0 by omega, zpow_zero]
  have hrec : RatFunc.X ^ (n - 1) * tauRatFunc (rightQRatVal n) = rightQRatVal n := by
    apply mul_left_cancel₀ one_sub_X_ne_zero
    have hsub : (1 - RatFunc.X) * tauRatFunc (rightQRatVal n) =
        RatFunc.X ^ (1 - n) - RatFunc.X := by linear_combination hden
    have hp0 : (RatFunc.X : RatFunc ℚ) ^ (n - 1) * RatFunc.X = RatFunc.X ^ n := by
      rw [← zpow_add_one₀ hX, sub_add_cancel]
    calc
      (1 - RatFunc.X) * (RatFunc.X ^ (n - 1) * tauRatFunc (rightQRatVal n))
          = RatFunc.X ^ (n - 1) * ((1 - RatFunc.X) * tauRatFunc (rightQRatVal n)) := by ring
      _ = (1 - RatFunc.X) * rightQRatVal n := by rw [hsub, mul_sub, hp1, hp0, hq]
  refine ⟨hden, ?_, by rw [hrec], ?_⟩
  · rw [hden, div_eq_iff (zpow_ne_zero _ hX)]
    have hp2 : (RatFunc.X : RatFunc ℚ) ^ (n + 1) * RatFunc.X ^ (1 - n) = RatFunc.X ^ 2 := by
      rw [← zpow_add₀ hX, show (n + 1) + (1 - n) = (2 : ℤ) by omega, zpow_two, ← sq]
    linear_combination -tauRatFunc (rightQRatVal n) * hp1 - hp2
  · rw [show ((n + 1 : ℚ) : OnePoint ℚ) = (((n + 1 : ℤ) : ℚ) : OnePoint ℚ) by push_cast; rfl,
      leftQRatVal_intCast, qFlatInt_def, add_sub_cancel_right, rightQRatVal_intCast,
      Units.val_zpow_eq_zpow_val, val_qUnitRatFunc]

/-- Projective negation symmetry for all `x ∈ ℙ¹(ℚ)`:
`[-x]^♯ = N̄_q · τ([x]^♯) = N_q · [x]^♭`. -/
theorem rightQRat_neg_onePoint (x : OnePoint ℚ) :
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglN • x) = matBarNq • tauP1 (rightQRat x) ∧
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglN • x) = matNqRatFunc • leftQRat x :=
  ⟨by rw [← barMq_rightQRat_of_det_eq_neg_one pglDet_pglN x, barMq_pglN_eq],
   by rw [← pgl2qPerm_leftQRat_of_det_eq_neg_one pglDet_pglN x, pgl2qPerm_pglN_apply]⟩

/-- Projective inversion symmetry for all `x ∈ ℙ¹(ℚ)`:
`[1/x]^♯ = J̄_q · τ([x]^♯) = J_q · [x]^♭`, covering `x = ∞` and `x = 0`. -/
theorem rightQRat_inv_onePoint (x : OnePoint ℚ) :
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglJ • x) = matBarJq • tauP1 (rightQRat x) ∧
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglJ • x) = matJqRatFunc • leftQRat x := by
  have hdetJ : ModularGroup.pglDet pglJ = -1 := by
    rw [pglJ_def, map_mul, pglDet_pglN, pglS_def, pglDet_toPGL, mul_one]
  exact ⟨by rw [← barMq_rightQRat_of_det_eq_neg_one hdetJ x, barMq_pglJ_eq],
    by rw [← pgl2qPerm_leftQRat_of_det_eq_neg_one hdetJ x, pgl2qPerm_pglJ_apply]⟩

/-- Projective boundary check at `x = ∞`: `[-∞]^♯ = ∞` and `[1/∞]^♯ = 0`. -/
theorem rightQRat_neg_inv_infty :
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglN • (∞ : OnePoint ℚ)) = ∞ ∧
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglJ • (∞ : OnePoint ℚ)) =
      ((0 : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  rw [ModularGroup.pgl2zToPGL2_pglN_smul_infty, rightQRat_infty,
    ModularGroup.pgl2zToPGL2_pglJ_smul_infty,
    show ((0 : ℚ) : OnePoint ℚ) = (((0 : ℤ) : ℚ) : OnePoint ℚ) by push_cast; rfl,
    ← coe_rightQRatVal, rightQRatVal_intCast, qIntZ_zero]
  exact ⟨rfl, rfl⟩

/-- Projective boundary check at `x = 0`: `[1/0]^♯ = ∞ = J̄_q · τ([0]^♯) = J_q · [0]^♭`. -/
theorem rightQRat_inv_zero :
    rightQRat (ModularGroup.pgl2zToPGL2 ℚ pglJ • ((0 : ℚ) : OnePoint ℚ)) = ∞ ∧
    matBarJq • tauP1 (rightQRat ((0 : ℚ) : OnePoint ℚ)) = ∞ ∧
    matJqRatFunc • leftQRat ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  have h := rightQRat_inv_onePoint ((0 : ℚ) : OnePoint ℚ)
  rw [ModularGroup.pgl2zToPGL2_pglJ_smul_zero, rightQRat_infty] at h
  exact ⟨by rw [ModularGroup.pgl2zToPGL2_pglJ_smul_zero, rightQRat_infty], h.1.symm, h.2.symm⟩

/-- Projective Thomas transition formulas on `OnePoint (RatFunc ℚ)` for all `x ∈ ℙ¹(ℚ)`,
including `x = ∞`. -/
theorem thomas_transition_onePoint (x : OnePoint ℚ) :
    rightQRat x = matIq • tauP1 (leftQRat x) ∧
    leftQRat x = matIq • tauP1 (rightQRat x) :=
  ⟨by rw [← barIq_leftQRat x, barIq_apply], by rw [← barIq_rightQRat x, barIq_apply]⟩

private lemma eq_div_of_coe_eq_gl_smul {y z : RatFunc ℚ} {A : GL (Fin 2) (RatFunc ℚ)}
    (h : (y : OnePoint (RatFunc ℚ)) = A • (z : OnePoint (RatFunc ℚ))) :
    A 1 0 * z + A 1 1 ≠ 0 ∧ y = (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) := by
  rw [OnePoint.smul_some_eq_ite] at h
  have hden : A 1 0 * z + A 1 1 ≠ 0 :=
    fun hz ↦ OnePoint.coe_ne_infty y (by rwa [ite_eq_left hz] at h)
  rw [ite_eq_right hden, OnePoint.coe_eq_coe] at h
  exact ⟨hden, h⟩

/-- For all `x ∈ ℚ`, `[-x]^♯ = -q⁻¹ [x]^♯_{q⁻¹} = (-[x]^♭ + 1 - q⁻¹) / ((q - 1)[x]^♭ + 1)`. -/
theorem rightQRatVal_neg (x : ℚ) :
    (RatFunc.X - 1) * leftQRatVal (x : OnePoint ℚ) + 1 ≠ 0 ∧
    rightQRatVal (-x) = -RatFunc.X⁻¹ * tauRatFunc (rightQRatVal x) ∧
    rightQRatVal (-x) =
      (-leftQRatVal (x : OnePoint ℚ) + 1 - RatFunc.X⁻¹) /
        ((RatFunc.X - 1) * leftQRatVal (x : OnePoint ℚ) + 1) := by
  have ⟨_, h1⟩ := eq_div_of_coe_eq_gl_smul (y := rightQRatVal (-x)) (A := matBarNq)
    (z := tauRatFunc (rightQRatVal x)) <| by
      rw [← tauP1_coe, ← barMq_pglN_eq, coe_rightQRatVal, coe_rightQRatVal,
        barMq_rightQRat_of_det_eq_neg_one pglDet_pglN, ModularGroup.pgl2zToPGL2_pglN_smul_coe]
  have ⟨hd2, h2⟩ := eq_div_of_coe_eq_gl_smul (y := rightQRatVal (-x)) (A := matNqRatFunc)
    (z := leftQRatVal (x : OnePoint ℚ)) <| by
      rw [← pgl2qPerm_pglN_apply, coe_rightQRatVal, coe_leftQRatVal,
        pgl2qPerm_leftQRat_of_det_eq_neg_one pglDet_pglN, ModularGroup.pgl2zToPGL2_pglN_smul_coe]
  simp only [coe_matBarNq, coe_matNqRatFunc, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd2 h1 h2
  exact ⟨hd2, by rw [h1]; ring, by rw [h2]; ring⟩

/-- For all `x ∈ ℚ` with `x ≠ 0`,
`[1 / x]^♯ = ([x]^♯_{q⁻¹})⁻¹ = ((q - 1)[x]^♭ + 1) / (q [x]^♭ + 1 - q)`. -/
theorem rightQRatVal_inv {x : ℚ} (hx : x ≠ 0) :
    tauRatFunc (rightQRatVal x) ≠ 0 ∧
    RatFunc.X * leftQRatVal (x : OnePoint ℚ) + 1 - RatFunc.X ≠ 0 ∧
    rightQRatVal x⁻¹ = (tauRatFunc (rightQRatVal x))⁻¹ ∧
    rightQRatVal x⁻¹ =
      ((RatFunc.X - 1) * leftQRatVal (x : OnePoint ℚ) + 1) /
        (RatFunc.X * leftQRatVal (x : OnePoint ℚ) + 1 - RatFunc.X) := by
  have hdetJ : ModularGroup.pglDet pglJ = -1 := by
    rw [pglJ_def, map_mul, pglDet_pglN, pglS_def, pglDet_toPGL, mul_one]
  have ⟨hd1, h1⟩ := eq_div_of_coe_eq_gl_smul (y := rightQRatVal x⁻¹) (A := matBarJq)
    (z := tauRatFunc (rightQRatVal x)) <| by
      rw [← tauP1_coe, ← barMq_pglJ_eq, coe_rightQRatVal, coe_rightQRatVal,
        barMq_rightQRat_of_det_eq_neg_one hdetJ, ModularGroup.pgl2zToPGL2_pglJ_smul_coe hx]
  have ⟨hd2, h2⟩ := eq_div_of_coe_eq_gl_smul (y := rightQRatVal x⁻¹) (A := matJqRatFunc)
    (z := leftQRatVal (x : OnePoint ℚ)) <| by
      rw [← pgl2qPerm_pglJ_apply, coe_rightQRatVal, coe_leftQRatVal,
        pgl2qPerm_leftQRat_of_det_eq_neg_one hdetJ, ModularGroup.pgl2zToPGL2_pglJ_smul_coe hx]
  simp only [coe_matBarJq, coe_matJqRatFunc, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd1 hd2 h1 h2
  exact ⟨by simpa using hd1, by simpa [add_sub_assoc] using hd2,
    by simpa [one_div] using h1, by simpa [add_sub_assoc] using h2⟩

/-- Transition formulas of Thomas: for every `x ∈ ℚ`, `[x]^♯` and `[x]^♭` are mutually related by
`z ↦ (z(q⁻¹) + q - 1) / ((1 - q) z(q⁻¹) + q)`. -/
theorem thomas_transition_formulas (x : ℚ) :
    (1 - RatFunc.X) * tauRatFunc (leftQRatVal (x : OnePoint ℚ)) + RatFunc.X ≠ 0 ∧
    (1 - RatFunc.X) * tauRatFunc (rightQRatVal x) + RatFunc.X ≠ 0 ∧
    rightQRatVal x =
      (tauRatFunc (leftQRatVal (x : OnePoint ℚ)) + RatFunc.X - 1) /
        ((1 - RatFunc.X) * tauRatFunc (leftQRatVal (x : OnePoint ℚ)) + RatFunc.X) ∧
    leftQRatVal (x : OnePoint ℚ) =
      (tauRatFunc (rightQRatVal x) + RatFunc.X - 1) /
        ((1 - RatFunc.X) * tauRatFunc (rightQRatVal x) + RatFunc.X) := by
  have ⟨hd1, h1⟩ := eq_div_of_coe_eq_gl_smul (y := rightQRatVal x) (A := matIq)
    (z := tauRatFunc (leftQRatVal (x : OnePoint ℚ))) <| by
      rw [← tauP1_coe, ← barIq_apply, coe_rightQRatVal, coe_leftQRatVal, barIq_leftQRat]
  have ⟨hd2, h2⟩ := eq_div_of_coe_eq_gl_smul (y := leftQRatVal (x : OnePoint ℚ)) (A := matIq)
    (z := tauRatFunc (rightQRatVal x)) <| by
      rw [← tauP1_coe, ← barIq_apply, coe_leftQRatVal, coe_rightQRatVal, barIq_rightQRat]
  simp only [coe_matIq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul] at hd1 hd2 h1 h2
  exact ⟨hd1, hd2, by simpa [add_sub_assoc] using h1, by simpa [add_sub_assoc] using h2⟩

end Papers.arxiv_2503_02122
