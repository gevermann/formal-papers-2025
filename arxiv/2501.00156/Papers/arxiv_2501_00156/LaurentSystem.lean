module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2501_00156.MvLaurent

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Jacobson.Artinian

/-!
# Parametrised Laurent Systems, Generic Invariants, and Vertical Families

Formalization of Sections 2.1 and 2.2 definitions of Oliver Daisey, Yue Ren, and Yuvraj Singh,
*Embedding polynomial systems into vertically parametrised families: A case study on ODEbase*
(`arXiv:2501.00156v1`).

## Main declarations

- **Parametrised systems and specialisations**: `ParamLaurent`, `specializeAt`,
  `idealSpecializeAt`, `systemSpecializeAt`, `GenericLaurent`, `genericSpecialize`,
  `idealGenericSpecialize`.
- **Generic invariants and complete intersections**: `genericDim`, `genericRootCount`,
  `idealRootCount`, `liftParam`, `genericLinearForm`, `genericLinearIdeal`, `genericDegree`,
  `genericRootCount_eq_finrank_of_dim_le_zero`, `genericRootCount_eq_top_of_dim_pos`,
  `genericDegree_eq_zero_of_genericDim_eq_bot`,
  `genericDegree_eq_genericRootCount_of_genericDim_eq_zero`, `IsCompleteIntersection`.
- **Vertically parametrised systems and embeddings**: `verticalSystem`, `verticalIdeal`,
  `systemSupport`, `minimalSupportEnum`, `minimalVerticalSystem`, `minimalVerticalIdeal`,
  `specializeAt_one_verticalSystem`, `specializeAt_one_minimalVerticalSystem`,
  `idealSpecializeAt_one_minimalVerticalIdeal`, `genericDim_verticalIdeal_perm`,
  `genericRootCount_verticalIdeal_perm`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.1, Convention 2.1 (`\label{con:parametrisedPolynomials}`):
  `ParamLaurent`, `specializeAt`, `idealSpecializeAt`, `systemSpecializeAt`.
- Section 2.1, Definition 2.2 (`\label{def:specialisation}`):
  `GenericLaurent`, `genericSpecialize`, `idealGenericSpecialize`.
- Section 2.1, Definition 2.3 (`\label{def:genericProperties}`):
  `genericDim`, `genericRootCount`, `idealRootCount`, `genericLinearIdeal`, `genericDegree`.
- Section 2.2, Definition 2.4 (`\label{def:verticallyParametrisedSystems}`):
  `verticalSystem`, `verticalIdeal`.
- Section 2.2, Definition 2.5 (`\label{def:embedding}`):
  `systemSupport`, `minimalVerticalSystem`, `minimalVerticalIdeal`,
  `specializeAt_one_minimalVerticalSystem`, `idealSpecializeAt_one_minimalVerticalIdeal`.
-/

public section

namespace Papers.arxiv_2501_00156

open AddMonoidAlgebra Finset

/-! ### Parametrised Laurent polynomial systems and specialisations -/

section Parametrised

/-- The parametrised Laurent polynomial ring `K[a₁, ..., aₘ][x₁±, ..., xₙ±]`. -/
abbrev ParamLaurent (m n : ℕ) (K : Type*) [CommSemiring K] :=
  MvLaurent n (MvPolynomial (Fin m) K)

/-- Parameter specialisation `ev_P : K[a][x^±] →ₐ[K] K[x^±]` evaluating `a ↦ P`. -/
noncomputable def specializeAt {m n : ℕ} {K : Type*} [CommSemiring K] (P : Fin m → K) :
    ParamLaurent m n K →ₐ[K] MvLaurent n K :=
  AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
    { toRingHom := MvPolynomial.eval P
      commutes' := fun r ↦ by simp }

@[simp]
theorem specializeAt_single {m n : ℕ} {K : Type*} [CommSemiring K] (P : Fin m → K)
    (α : Fin n → ℤ) (c : MvPolynomial (Fin m) K) :
    specializeAt P (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single α (MvPolynomial.eval P c) := by
  simp [specializeAt]

@[simp]
theorem coeff_specializeAt {m n : ℕ} {K : Type*} [CommSemiring K]
    (P : Fin m → K) (p : ParamLaurent m n K) (α : Fin n → ℤ) :
    (specializeAt P p).coeff α = MvPolynomial.eval P (p.coeff α) := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single β a =>
    rw [specializeAt_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

/-- Specialisation of a parametrised ideal `I ⊆ K[a][x^±]` at `P : Fin m → K`. -/
noncomputable def idealSpecializeAt {m n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (ParamLaurent m n K)) (P : Fin m → K) : Ideal (MvLaurent n K) :=
  I.map (specializeAt P).toRingHom

theorem idealSpecializeAt_def {m n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (ParamLaurent m n K)) (P : Fin m → K) :
    idealSpecializeAt I P = I.map (specializeAt P).toRingHom := by rfl

@[simp]
theorem idealSpecializeAt_span {m n : ℕ} {K : Type*} [CommRing K]
    (s : Set (ParamLaurent m n K)) (P : Fin m → K) :
    idealSpecializeAt (Ideal.span s) P = Ideal.span ((specializeAt P) '' s) := by
  simp [idealSpecializeAt, Ideal.map_span]

/-- Specialisation of a parametrised polynomial system `F` at `P : Fin m → K`. -/
noncomputable def systemSpecializeAt {k m n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → ParamLaurent m n K) (P : Fin m → K) : Fin k → MvLaurent n K :=
  fun i ↦ specializeAt P (F i)

@[simp]
theorem systemSpecializeAt_apply {k m n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → ParamLaurent m n K) (P : Fin m → K) (i : Fin k) :
    systemSpecializeAt F P i = specializeAt P (F i) := by rfl

theorem idealSpecializeAt_span_range {k m n : ℕ} {K : Type*} [CommRing K]
    (F : Fin k → ParamLaurent m n K) (P : Fin m → K) :
    idealSpecializeAt (Ideal.span (Set.range F)) P =
      Ideal.span (Set.range (systemSpecializeAt F P)) := by
  rw [idealSpecializeAt_span, ← Set.range_comp]
  rfl

/-- The generic Laurent polynomial ring `K(a₁, ..., aₘ)[x₁±, ..., xₙ±]`. -/
abbrev GenericLaurent (m n : ℕ) (K : Type*) [CommRing K] :=
  MvLaurent n (FractionRing (MvPolynomial (Fin m) K))

/-- Generic specialisation `K[a][x^±] →ₐ[K[a]] K(a)[x^±]`. -/
noncomputable def genericSpecialize {m n : ℕ} {K : Type*} [CommRing K] :
    ParamLaurent m n K →ₐ[MvPolynomial (Fin m) K] GenericLaurent m n K :=
  AddMonoidAlgebra.mapAlgHom (Fin n → ℤ)
    (Algebra.ofId (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)))

@[simp]
theorem genericSpecialize_single {m n : ℕ} {K : Type*} [CommRing K]
    (α : Fin n → ℤ) (c : MvPolynomial (Fin m) K) :
    genericSpecialize (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single α (algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) c) := by
  simp [genericSpecialize]

@[simp]
theorem coeff_genericSpecialize {m n : ℕ} {K : Type*} [CommRing K]
    (p : ParamLaurent m n K) (α : Fin n → ℤ) :
    (genericSpecialize p).coeff α =
      algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (p.coeff α) := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single β a =>
    rw [genericSpecialize_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

/-- Generic specialisation `I_{K(a)} ⊆ K(a)[x^±]` of a parametrised ideal `I ⊆ K[a][x^±]`. -/
noncomputable def idealGenericSpecialize {m n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (ParamLaurent m n K)) : Ideal (GenericLaurent m n K) :=
  I.map genericSpecialize.toRingHom

theorem idealGenericSpecialize_def {m n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (ParamLaurent m n K)) :
    idealGenericSpecialize I = I.map genericSpecialize.toRingHom := by rfl

@[simp]
theorem idealGenericSpecialize_span {m n : ℕ} {K : Type*} [CommRing K]
    (s : Set (ParamLaurent m n K)) :
    idealGenericSpecialize (Ideal.span s) = Ideal.span (genericSpecialize '' s) := by
  simp [idealGenericSpecialize, Ideal.map_span]

/-! ### Generic dimension, root count, and degree -/

/-- The generic dimension of a parametrised ideal `I ⊆ K[a][x^±]`. -/
noncomputable def genericDim {m n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (ParamLaurent m n K)) : WithBot ℕ∞ :=
  ringKrullDim (GenericLaurent m n K ⧸ idealGenericSpecialize I)

theorem genericDim_def {m n : ℕ} {K : Type*} [CommRing K]
    (I : Ideal (ParamLaurent m n K)) :
    genericDim I = ringKrullDim (GenericLaurent m n K ⧸ idealGenericSpecialize I) := by rfl

/-- The generic root count `ℓ_{I, K(a)} ∈ ℕ∞` of a parametrised ideal `I ⊆ K[a][x^±]`. -/
noncomputable def genericRootCount {m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (I : Ideal (ParamLaurent m n K)) : ℕ∞ :=
  @ite ℕ∞ ((0 : WithBot ℕ∞) < genericDim I) (Classical.propDecidable _) ⊤
    (@ite ℕ∞ (FiniteDimensional (FractionRing (MvPolynomial (Fin m) K))
        (GenericLaurent m n K ⧸ idealGenericSpecialize I)) (Classical.propDecidable _)
      (Module.finrank (FractionRing (MvPolynomial (Fin m) K))
        (GenericLaurent m n K ⧸ idealGenericSpecialize I) : ℕ∞) ⊤)

theorem genericRootCount_def {m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (I : Ideal (ParamLaurent m n K)) :
    genericRootCount I =
      @ite ℕ∞ ((0 : WithBot ℕ∞) < genericDim I) (Classical.propDecidable _) ⊤
        (@ite ℕ∞ (FiniteDimensional (FractionRing (MvPolynomial (Fin m) K))
            (GenericLaurent m n K ⧸ idealGenericSpecialize I)) (Classical.propDecidable _)
          (Module.finrank (FractionRing (MvPolynomial (Fin m) K))
            (GenericLaurent m n K ⧸ idealGenericSpecialize I) : ℕ∞) ⊤) := by rfl

/-- The root count `ℓ_I ∈ ℕ∞` of an unparametrised Laurent ideal `I ⊆ K[x^±]`. -/
noncomputable def idealRootCount {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvLaurent n K)) : ℕ∞ :=
  @ite ℕ∞ ((0 : WithBot ℕ∞) < ringKrullDim (MvLaurent n K ⧸ I)) (Classical.propDecidable _) ⊤
    (@ite ℕ∞ (FiniteDimensional K (MvLaurent n K ⧸ I)) (Classical.propDecidable _)
      (Module.finrank K (MvLaurent n K ⧸ I) : ℕ∞) ⊤)

theorem idealRootCount_def {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvLaurent n K)) :
    idealRootCount I =
      @ite ℕ∞ ((0 : WithBot ℕ∞) < ringKrullDim (MvLaurent n K ⧸ I)) (Classical.propDecidable _) ⊤
        (@ite ℕ∞ (FiniteDimensional K (MvLaurent n K ⧸ I)) (Classical.propDecidable _)
          (Module.finrank K (MvLaurent n K ⧸ I) : ℕ∞) ⊤) := by rfl

/-- When the generic dimension of `I` is positive, its generic root count is `⊤`. -/
theorem genericRootCount_eq_top_of_dim_pos {m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {I : Ideal (ParamLaurent m n K)} (hdim : (0 : WithBot ℕ∞) < genericDim I) :
    genericRootCount I = ⊤ := by
  classical simp [genericRootCount_def, hdim]

/-- When the generic dimension of `I` is at most `0`, `genericRootCount I` equals the
`K(a)`-vector-space dimension of `K(a)[x^±] ⧸ I_{K(a)}`. -/
theorem genericRootCount_eq_finrank_of_dim_le_zero {m n : ℕ} {K : Type*} [CommRing K]
    [IsDomain K] {I : Ideal (ParamLaurent m n K)} (hdim : genericDim I ≤ 0) :
    genericRootCount I =
      (Module.finrank (FractionRing (MvPolynomial (Fin m) K))
        (GenericLaurent m n K ⧸ idealGenericSpecialize I) : ℕ∞) := by
  classical
  let Ka := FractionRing (MvPolynomial (Fin m) K)
  have hnot : ¬ (0 : WithBot ℕ∞) < genericDim I := not_lt.mpr hdim
  have hle : Ring.KrullDimLE 0 (GenericLaurent m n K ⧸ idealGenericSpecialize I) := by
    rw [Ring.krullDimLE_iff]; exact hdim
  have _ : Algebra.FiniteType Ka (GenericLaurent m n K) := MvLaurent.finiteType Ka n
  have _ : Algebra.FiniteType Ka (GenericLaurent m n K ⧸ idealGenericSpecialize I) := inferInstance
  have hfin : FiniteDimensional (FractionRing (MvPolynomial (Fin m) K))
      (GenericLaurent m n K ⧸ idealGenericSpecialize I) :=
    (_root_.Module.finite_iff_krullDimLE_zero Ka _).mpr hle
  rw [genericRootCount_def]
  simp only [hnot, hfin, ↓reduceIte]

/-- When `dim (K[x^±] ⧸ I) > 0`, the root count `idealRootCount I` is `⊤`. -/
theorem idealRootCount_eq_top_of_dim_pos {n : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvLaurent n K)} (hdim : (0 : WithBot ℕ∞) < ringKrullDim (MvLaurent n K ⧸ I)) :
    idealRootCount I = ⊤ := by
  classical simp [idealRootCount_def, hdim]

/-- When `dim (K[x^±] ⧸ I) ≤ 0`, `idealRootCount I` equals `Module.finrank K (K[x^±] ⧸ I)`. -/
theorem idealRootCount_eq_finrank_of_dim_le_zero {n : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvLaurent n K)} (hdim : ringKrullDim (MvLaurent n K ⧸ I) ≤ 0) :
    idealRootCount I = (Module.finrank K (MvLaurent n K ⧸ I) : ℕ∞) := by
  classical
  have hnot : ¬ (0 : WithBot ℕ∞) < ringKrullDim (MvLaurent n K ⧸ I) := not_lt.mpr hdim
  have hle : Ring.KrullDimLE 0 (MvLaurent n K ⧸ I) := by
    rw [Ring.krullDimLE_iff]; exact hdim
  have _ : Algebra.FiniteType K (MvLaurent n K) := MvLaurent.finiteType K n
  have _ : Algebra.FiniteType K (MvLaurent n K ⧸ I) := inferInstance
  have hfin : FiniteDimensional K (MvLaurent n K ⧸ I) :=
    (_root_.Module.finite_iff_krullDimLE_zero K (MvLaurent n K ⧸ I)).mpr hle
  rw [idealRootCount_def]
  simp only [hnot, hfin, ↓reduceIte]

/-- Canonical parameter-extension homomorphism `K[a₁,...,aₘ][x^±] →ₐ[K] K[a₁,...,aₘ,b₁,...,bₖ][x^±]`
adjoining `k` additional independent parameters. -/
noncomputable def liftParam (m k n : ℕ) (K : Type*) [CommSemiring K] :
    ParamLaurent m n K →ₐ[K] ParamLaurent (m + k) n K :=
  AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (MvPolynomial.rename (Fin.castAdd k))

@[simp]
theorem liftParam_single {m k n : ℕ} {K : Type*} [CommSemiring K]
    (α : Fin n → ℤ) (c : MvPolynomial (Fin m) K) :
    liftParam m k n K (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single α (MvPolynomial.rename (Fin.castAdd k) c) := by
  simp [liftParam]

@[simp]
theorem liftParam_zero_apply (m n : ℕ) (K : Type*) [CommSemiring K] (p : ParamLaurent m n K) :
    liftParam m 0 n K p = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single α c =>
    rw [liftParam_single]
    have hcast : (Fin.castAdd 0 : Fin m → Fin (m + 0)) = id := by ext j; rfl
    simp [hcast]

/-- The `r`-th generic affine linear form `b_{r,0} + ∑ j, b_{r,j+1} x_j` using the fresh
parameters indexed after `m` in `ParamLaurent (m + (n + 1) * d) n K`. -/
noncomputable def genericLinearForm (m d n : ℕ) (K : Type*) [CommSemiring K] (r : Fin d) :
    ParamLaurent (m + (n + 1) * d) n K :=
  let constIdx : Fin (m + (n + 1) * d) :=
    Fin.natAdd m ⟨(n + 1) * r.val, by
      have hr : r.val + 1 ≤ d := r.isLt
      have h1 : (n + 1) * (r.val + 1) ≤ (n + 1) * d := Nat.mul_le_mul_left (n + 1) hr
      nlinarith⟩
  let varIdx : Fin n → Fin (m + (n + 1) * d) := fun j ↦
    Fin.natAdd m ⟨(n + 1) * r.val + j.val + 1, by
      have hr : r.val + 1 ≤ d := r.isLt
      have h1 : (n + 1) * (r.val + 1) ≤ (n + 1) * d := Nat.mul_le_mul_left (n + 1) hr
      have hj : j.val < n := j.isLt
      nlinarith⟩
  AddMonoidAlgebra.single 0 (MvPolynomial.X constIdx) +
    ∑ j : Fin n, AddMonoidAlgebra.single (Pi.single j 1) (MvPolynomial.X (varIdx j))

/-- The generic linear ideal `I_L` of codimension `d` generated by `d` generic affine linear forms
in fresh parameters `b_{r,0}, b_{r,1}, ..., b_{r,n}`. -/
noncomputable def genericLinearIdeal (m d n : ℕ) (K : Type*) [CommRing K] :
    Ideal (ParamLaurent (m + (n + 1) * d) n K) :=
  Ideal.span (Set.range (genericLinearForm m d n K))

theorem genericLinearIdeal_def (m d n : ℕ) (K : Type*) [CommRing K] :
    genericLinearIdeal m d n K = Ideal.span (Set.range (genericLinearForm m d n K)) := by rfl

@[simp]
theorem genericLinearIdeal_zero (m n : ℕ) (K : Type*) [CommRing K] :
    genericLinearIdeal m 0 n K = ⊥ := by
  rw [genericLinearIdeal_def, Set.range_eq_empty, Ideal.span_empty]

/-- The generic degree of a parametrised ideal `I ⊆ K[a][x^±]`, defined as the generic root count
of `I + I_L` where `I_L` is a generic linear ideal of codimension `d = genericDim I` (and `0` when
`genericDim I = ⊥`, i.e., `I_{K(a)} = ⊤`). -/
noncomputable def genericDegree {m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (I : Ideal (ParamLaurent m n K)) : ℕ∞ :=
  match genericDim I with
  | ⊥ => 0
  | (d : ℕ∞) =>
    match d with
    | ⊤ => ⊤
    | (r : ℕ) =>
      genericRootCount
        (I.map (liftParam m ((n + 1) * r) n K).toRingHom ⊔ genericLinearIdeal m r n K)

/-- When `genericDim I = ⊥` (empty generic variety), `genericDegree I = 0`. -/
theorem genericDegree_eq_zero_of_genericDim_eq_bot {m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {I : Ideal (ParamLaurent m n K)} (hdim : genericDim I = ⊥) :
    genericDegree I = 0 := by
  unfold genericDegree
  rw [hdim]

/-- When `genericDim I = r` for a natural number `r`, `genericDegree I` equals the generic root
count of `I + I_L` for a generic linear ideal `I_L` of codimension `r`. -/
theorem genericDegree_eq_of_genericDim_eq_nat {m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {I : Ideal (ParamLaurent m n K)} {r : ℕ} (hdim : genericDim I = ((r : ℕ) : WithBot ℕ∞)) :
    genericDegree I =
      genericRootCount
        (I.map (liftParam m ((n + 1) * r) n K).toRingHom ⊔ genericLinearIdeal m r n K) := by
  unfold genericDegree
  rw [hdim]

/-- When a parametrised ideal `I` has generic dimension `0`, its generic degree equals its generic
root count. -/
theorem genericDegree_eq_genericRootCount_of_genericDim_eq_zero {m n : ℕ} {K : Type*}
    [CommRing K] [IsDomain K] {I : Ideal (ParamLaurent m n K)} (hdim : genericDim I = 0) :
    genericDegree I = genericRootCount I := by
  have h0 : genericDim I = ((0 : ℕ) : WithBot ℕ∞) := by simpa using hdim
  rw [genericDegree_eq_of_genericDim_eq_nat h0]
  have hmap : I.map (liftParam m ((n + 1) * 0) n K).toRingHom ⊔ genericLinearIdeal m 0 n K = I := by
    rw [genericLinearIdeal_zero, sup_bot_eq]
    have hid : (liftParam m 0 n K).toRingHom = RingHom.id _ :=
      RingHom.ext fun p ↦ liftParam_zero_apply m n K p
    change I.map (liftParam m 0 n K).toRingHom = I
    rw [hid, Ideal.map_id]
  exact congrArg genericRootCount hmap

end Parametrised

/-! ### Vertically parametrised systems and embeddings -/

section Vertical

/-- The vertically parametrised system `f_i = ∑_j c_{i,j} a_j x^{α_j}` associated with exponent
family `S : Fin m → Fin n → ℤ` and coefficient matrix `c : Matrix (Fin k) (Fin m) K`. -/
noncomputable def verticalSystem {k m n : ℕ} {K : Type*} [CommSemiring K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) :
    Fin k → ParamLaurent m n K :=
  fun i ↦ ∑ j : Fin m, AddMonoidAlgebra.single (S j) (MvPolynomial.C (c i j) * MvPolynomial.X j)

theorem verticalSystem_apply {k m n : ℕ} {K : Type*} [CommSemiring K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (i : Fin k) :
    verticalSystem S c i =
      ∑ j : Fin m,
        AddMonoidAlgebra.single (S j) (MvPolynomial.C (c i j) * MvPolynomial.X j) := by rfl

/-- The vertically parametrised ideal `⟨verticalSystem S c⟩ ⊆ K[a][x^±]`. -/
noncomputable def verticalIdeal {k m n : ℕ} {K : Type*} [CommRing K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) :
    Ideal (ParamLaurent m n K) :=
  Ideal.span (Set.range (verticalSystem S c))

theorem verticalIdeal_def {k m n : ℕ} {K : Type*} [CommRing K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) :
    verticalIdeal S c = Ideal.span (Set.range (verticalSystem S c)) := by rfl

/-- The union of monomial supports of all Laurent polynomials in `F`. -/
def systemSupport {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) : Finset (Fin n → ℤ) :=
  Finset.univ.biUnion fun i ↦ (F i).coeff.support

theorem systemSupport_def {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) :
    systemSupport F = Finset.univ.biUnion fun i ↦ (F i).coeff.support := by rfl

@[simp]
theorem mem_systemSupport {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) (α : Fin n → ℤ) :
    α ∈ systemSupport F ↔ ∃ i : Fin k, α ∈ (F i).coeff.support := by
  simp [systemSupport]

/-- Canonical enumeration of `systemSupport F` indexed by `Fin (systemSupport F).card`. -/
noncomputable def minimalSupportEnum {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) : Fin (systemSupport F).card → Fin n → ℤ :=
  fun j ↦ ((systemSupport F).equivFin.symm j).1

theorem minimalSupportEnum_injective {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) : Function.Injective (minimalSupportEnum F) := by
  intro j₁ j₂ h
  exact (systemSupport F).equivFin.symm.injective (Subtype.ext h)

theorem minimalSupportEnum_mem {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) (j : Fin (systemSupport F).card) :
    minimalSupportEnum F j ∈ systemSupport F :=
  ((systemSupport F).equivFin.symm j).2

theorem range_minimalSupportEnum {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) :
    Set.range (minimalSupportEnum F) = (systemSupport F : Set (Fin n → ℤ)) := by
  ext α
  constructor
  · rintro ⟨j, rfl⟩; exact minimalSupportEnum_mem F j
  · intro hα
    exact ⟨(systemSupport F).equivFin ⟨α, hα⟩, by simp [minimalSupportEnum]⟩

/-- The minimal vertical system `F_min` specialising to `F` at `a = (1, ..., 1)`. -/
noncomputable def minimalVerticalSystem {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) :
    Fin k → ParamLaurent (systemSupport F).card n K :=
  verticalSystem (minimalSupportEnum F)
    (Matrix.of fun i j ↦ (F i).coeff (minimalSupportEnum F j))

theorem minimalVerticalSystem_def {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) :
    minimalVerticalSystem F =
      verticalSystem (minimalSupportEnum F)
        (Matrix.of fun i j ↦ (F i).coeff (minimalSupportEnum F j)) := by rfl

/-- The minimal vertical ideal `I_F` generated by `minimalVerticalSystem F`. -/
noncomputable def minimalVerticalIdeal {k n : ℕ} {K : Type*} [CommRing K]
    (F : Fin k → MvLaurent n K) :
    Ideal (ParamLaurent (systemSupport F).card n K) :=
  Ideal.span (Set.range (minimalVerticalSystem F))

theorem minimalVerticalIdeal_def {k n : ℕ} {K : Type*} [CommRing K]
    (F : Fin k → MvLaurent n K) :
    minimalVerticalIdeal F = Ideal.span (Set.range (minimalVerticalSystem F)) := by rfl

theorem minimalVerticalIdeal_eq_verticalIdeal {k n : ℕ} {K : Type*} [CommRing K]
    (F : Fin k → MvLaurent n K) :
    minimalVerticalIdeal F =
      verticalIdeal (minimalSupportEnum F)
        (Matrix.of fun i j ↦ (F i).coeff (minimalSupportEnum F j)) := by rfl

/-- Specialising `verticalSystem S c` at the all-ones parameter vector evaluates `a_j ↦ 1`. -/
theorem specializeAt_one_verticalSystem {k m n : ℕ} {K : Type*} [CommSemiring K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) :
    systemSpecializeAt (verticalSystem S c) (fun _ ↦ 1) =
      fun i ↦ ∑ j : Fin m, AddMonoidAlgebra.single (S j) (c i j) := by
  funext i; simp [systemSpecializeAt, verticalSystem, map_sum]

/-- Specialising `verticalSystem S c` at an arbitrary parameter vector `P : Fin m → K`. -/
@[simp]
theorem specializeAt_verticalSystem {k m n : ℕ} {K : Type*} [CommSemiring K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (P : Fin m → K) :
    systemSpecializeAt (verticalSystem S c) P =
      fun i ↦ ∑ j : Fin m, AddMonoidAlgebra.single (S j) (c i j * P j) := by
  funext i; simp [systemSpecializeAt, verticalSystem, map_sum]

/-- The minimal vertical system `minimalVerticalSystem F` specialises to `F` at `(1, ..., 1)`. -/
theorem specializeAt_one_minimalVerticalSystem {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) :
    systemSpecializeAt (minimalVerticalSystem F) (fun _ ↦ 1) = F := by
  classical
  funext i
  rw [minimalVerticalSystem, specializeAt_one_verticalSystem]
  ext α
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [Matrix.of_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hα : α ∈ systemSupport F
  · let j₀ : Fin (systemSupport F).card := (systemSupport F).equivFin ⟨α, hα⟩
    have hj₀ : minimalSupportEnum F j₀ = α := by simp [minimalSupportEnum, j₀]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hne
      have hne' : minimalSupportEnum F j ≠ α := fun heq ↦
        hne (minimalSupportEnum_injective F (heq.trans hj₀.symm))
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  · have hzero : (F i).coeff α = 0 := by
      by_contra hne
      exact hα ((mem_systemSupport F α).mpr ⟨i, Finsupp.mem_support_iff.mpr hne⟩)
    rw [hzero, Finset.sum_eq_zero]
    intro j _
    have hne : minimalSupportEnum F j ≠ α :=
      fun heq ↦ hα (heq ▸ minimalSupportEnum_mem F j)
    simp [hne]

/-- Expansion of each `F i` along `minimalSupportEnum F`. -/
theorem minimalSupport_expansion {k n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) (i : Fin k) :
    F i = ∑ j : Fin (systemSupport F).card,
      MvLaurent.monomial (minimalSupportEnum F j)
        ((Matrix.of fun i' j' ↦ (F i').coeff (minimalSupportEnum F j')) i j) := by
  have h1 := congr_fun (specializeAt_one_minimalVerticalSystem F) i
  have h2 := congr_fun (specializeAt_one_verticalSystem (minimalSupportEnum F)
    (Matrix.of fun i' j' ↦ (F i').coeff (minimalSupportEnum F j'))) i
  simp_rw [MvLaurent.monomial_def]
  exact h1.symm.trans h2

/-- The minimal vertical ideal `minimalVerticalIdeal F` specialises at `(1, ..., 1)` to `⟨F⟩`. -/
@[simp]
theorem idealSpecializeAt_one_minimalVerticalIdeal {k n : ℕ} {K : Type*} [CommRing K]
    (F : Fin k → MvLaurent n K) :
    idealSpecializeAt (minimalVerticalIdeal F) (fun _ ↦ 1) = Ideal.span (Set.range F) := by
  rw [minimalVerticalIdeal, idealSpecializeAt_span_range, specializeAt_one_minimalVerticalSystem]

private noncomputable def permParamEquiv {m n : ℕ} (K : Type*) [CommSemiring K]
    (e : Equiv.Perm (Fin m)) :
    ParamLaurent m n K ≃ₐ[K] ParamLaurent m n K :=
  AddMonoidAlgebra.mapAlgEquiv K (Fin n → ℤ) (MvPolynomial.renameEquiv K e)

private lemma permParamEquiv_verticalSystem {k m n : ℕ} {K : Type*} [CommSemiring K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (e : Equiv.Perm (Fin m))
    (i : Fin k) :
    permParamEquiv K e (verticalSystem S c i) =
      verticalSystem (S ∘ e.symm) (Matrix.of fun r j ↦ c r (e.symm j)) i := by
  simp only [permParamEquiv, verticalSystem, map_sum, Matrix.of_apply, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  simp [AddMonoidAlgebra.mapAlgEquiv_apply]

private noncomputable def permGenericEquiv {m n : ℕ} (K : Type*) [CommRing K]
    (e : Equiv.Perm (Fin m)) :
    GenericLaurent m n K ≃ₐ[K] GenericLaurent m n K :=
  AddMonoidAlgebra.mapAlgEquiv K (Fin n → ℤ)
    (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K e))

private lemma permGenericEquiv_comp_genericSpecialize {m n : ℕ} {K : Type*} [CommRing K]
    (e : Equiv.Perm (Fin m)) (p : ParamLaurent m n K) :
    permGenericEquiv K e (genericSpecialize p) =
      genericSpecialize (permParamEquiv K e p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single α c =>
    simp [permGenericEquiv, permParamEquiv, genericSpecialize_single,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap]

private lemma permGenericEquiv_idealGenericSpecialize {m n : ℕ} {K : Type*} [CommRing K]
    (e : Equiv.Perm (Fin m)) (I : Ideal (ParamLaurent m n K)) :
    (idealGenericSpecialize I).map (permGenericEquiv K e).toRingHom =
      idealGenericSpecialize (I.map (permParamEquiv K e).toRingHom) := by
  rw [idealGenericSpecialize, idealGenericSpecialize, Ideal.map_map, Ideal.map_map]
  congr 1; exact RingHom.ext (permGenericEquiv_comp_genericSpecialize e)

private lemma permParamEquiv_verticalIdeal {k m n : ℕ} {K : Type*} [CommRing K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (e : Equiv.Perm (Fin m)) :
    (verticalIdeal S c).map (permParamEquiv K e).toRingHom =
      verticalIdeal (S ∘ e.symm) (Matrix.of fun r j ↦ c r (e.symm j)) := by
  rw [verticalIdeal, Ideal.map_span, verticalIdeal]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact exists_congr fun i ↦ by
    change permParamEquiv K e (verticalSystem S c i) = x ↔ _
    rw [permParamEquiv_verticalSystem]

/-- Generic dimension of a vertical ideal is invariant under permuting the column index `Fin m`. -/
theorem genericDim_verticalIdeal_perm {k m n : ℕ} {K : Type*} [CommRing K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (e : Equiv.Perm (Fin m)) :
    genericDim (verticalIdeal (S ∘ e.symm) (Matrix.of fun r j ↦ c r (e.symm j))) =
      genericDim (verticalIdeal S c) := by
  rw [genericDim, genericDim, ← permParamEquiv_verticalIdeal S c e,
    ← permGenericEquiv_idealGenericSpecialize]
  let qEquiv := Ideal.quotientEquivAlg (idealGenericSpecialize (verticalIdeal S c))
    ((idealGenericSpecialize (verticalIdeal S c)).map (permGenericEquiv K e).toRingHom)
    (permGenericEquiv K e) rfl
  exact (ringKrullDim_eq_of_ringEquiv qEquiv.toRingEquiv).symm

/-- Generic root count of a vertical ideal is invariant under permuting the column index `Fin m`. -/
theorem genericRootCount_verticalIdeal_perm {k m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (e : Equiv.Perm (Fin m)) :
    genericRootCount (verticalIdeal (S ∘ e.symm) (Matrix.of fun r j ↦ c r (e.symm j))) =
      genericRootCount (verticalIdeal S c) := by
  classical
  let I := verticalIdeal S c
  let I' := verticalIdeal (S ∘ e.symm) (Matrix.of fun r j ↦ c r (e.symm j))
  have hI' : idealGenericSpecialize I' =
      (idealGenericSpecialize I).map (permGenericEquiv K e).toRingHom := by
    rw [permGenericEquiv_idealGenericSpecialize]
    exact congrArg idealGenericSpecialize (permParamEquiv_verticalIdeal S c e).symm
  have hdim : genericDim I' = genericDim I := genericDim_verticalIdeal_perm S c e
  let Ka := FractionRing (MvPolynomial (Fin m) K)
  let fFrac : Ka ≃+* Ka :=
    (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K e)).toRingEquiv
  let qEquiv := Ideal.quotientEquiv (idealGenericSpecialize I) (idealGenericSpecialize I')
    (permGenericEquiv K e).toRingEquiv (by rw [hI']; rfl)
  have hcomm : (algebraMap Ka (GenericLaurent m n K ⧸ idealGenericSpecialize I')).comp
      fFrac.toRingHom = qEquiv.toRingHom.comp
      (algebraMap Ka (GenericLaurent m n K ⧸ idealGenericSpecialize I)) := by
    ext x
    change Ideal.Quotient.mk _ (algebraMap Ka (GenericLaurent m n K) (fFrac x)) =
      qEquiv (Ideal.Quotient.mk _ (algebraMap Ka (GenericLaurent m n K) x))
    rw [Ideal.quotientEquiv_mk]; congr 1
    change AddMonoidAlgebra.single 0 (fFrac x) = permGenericEquiv K e (AddMonoidAlgebra.single 0 x)
    simp [permGenericEquiv, fFrac]
  have hfinrank : Module.finrank Ka (GenericLaurent m n K ⧸ idealGenericSpecialize I') =
      Module.finrank Ka (GenericLaurent m n K ⧸ idealGenericSpecialize I) :=
    (Algebra.finrank_eq_of_equiv_equiv fFrac qEquiv hcomm).symm
  rcases le_or_gt (genericDim I) 0 with hle | hpos
  · rw [genericRootCount_eq_finrank_of_dim_le_zero (hdim ▸ hle),
      genericRootCount_eq_finrank_of_dim_le_zero hle, hfinrank]
  · rw [genericRootCount_eq_top_of_dim_pos (hdim ▸ hpos), genericRootCount_eq_top_of_dim_pos hpos]

/-- An ideal `I ⊆ K[x₁±, ..., xₙ±]` is a complete intersection of codimension `r` if `r ≤ n`,
`I ≠ ⊤`, `dim (K[x±] ⧸ I) = n - r`, and `I` is generated by `r` elements. -/
def IsCompleteIntersection {n : ℕ} {K : Type*} [CommRing K]
    (r : ℕ) (I : Ideal (MvLaurent n K)) : Prop :=
  r ≤ n ∧ I ≠ ⊤ ∧ ringKrullDim (MvLaurent n K ⧸ I) = ((n - r : ℕ) : WithBot ℕ∞) ∧
    ∃ F : Fin r → MvLaurent n K, I = Ideal.span (Set.range F)

theorem isCompleteIntersection_iff {n : ℕ} {K : Type*} [CommRing K]
    (r : ℕ) (I : Ideal (MvLaurent n K)) :
    IsCompleteIntersection r I ↔
      r ≤ n ∧ I ≠ ⊤ ∧ ringKrullDim (MvLaurent n K ⧸ I) = ((n - r : ℕ) : WithBot ℕ∞) ∧
        ∃ F : Fin r → MvLaurent n K, I = Ideal.span (Set.range F) := by
  rfl

end Vertical

end Papers.arxiv_2501_00156
