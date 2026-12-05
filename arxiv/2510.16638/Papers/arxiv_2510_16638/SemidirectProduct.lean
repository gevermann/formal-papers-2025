module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.UnipotentLieExp
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Semidirect Products, Toric Identification, and Comultiplication

Formalization of Section 3 of Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), using standard Lean axioms:

- **Simultaneous diagonalization (Lemma 3.1 / `[YZ, Lemma 2]`)**: `lemma_3_1_diagonalization` and
  `lemma_3_1_diagonalization_split` on arbitrary finite-type unipotent algebraic groups $U$ and
  tori $T$ over an algebraically closed field of characteristic zero.
- **The group $G_{\overline{\chi}} = \mathbb{G}_a^k \leftthreetimes T$ (Section 3.1)**:
  `SemidirectGroup`, `embedUnipotent`, `embedTorus`, `alphaCoord`, `betaCoord`,
  `semidirectBetaEquiv`, the corrected multiplication rule `semidirectGroup_beta_mul`, and the
  counterexample `eq5_printed_formula_false` to the transposed printed formula.
- **Torus action $\theta : T \times T \to \mathrm{Aut}(G_{\overline{\chi}})$ (Section 3.2)**:
  `thetaAction`, `thetaAction_eq_mul_inv`, `thetaAction_eq_id_iff`, `alphaCoord_thetaAction`,
  `betaCoord_thetaAction`, `torusConjAction`, `torusConjAction_eq_conj`.
- **Toric identification with $X_\tau$ and torus orbits (Section 3.3)**: `conePerpLattice`,
  `IsDualRaySection`, `regularToricPointEquivSemidirect`, `torusOrbit_ray_eq`,
  `torusOrbit_face_eq`, `pairing_alpha_beta_eq_one`, `alpha_sub_beta_mem_perp`.
- **Comultiplication formula (Proposition 3.2)**: `compatibleRootFamily_of_dualPair`,
  `semidirectComulAlgHom`, `semidirectComulAlgHom_corresponds_to_mul`, `prop_3_2_comult`,
  `prop_3_2_comult_laurent`.
-/

public section

open scoped TensorProduct
open TauCeti.Toric

namespace Papers.arxiv_2510_16638

section Diagonalization

universe u

/-- **Lemma 3.1 (`[YZ, Lemma 2]`, split torus form)**: for any finite-type unipotent algebraic
group $U$ and split algebraic torus $T \cong \mathrm{Spec}\, K[M]$ acting on $U$ by group
automorphisms (`act : TauCeti.GrpObj.Action T.grpObj U.grpObj`) over an algebraically closed field
$K$ of characteristic zero, there exist algebraic coordinates $K[U] \simeq_K K[X_1, \dots, X_k]$
($k = \dim U$), torus characters $\chi_1, \dots, \chi_k \in M$, and a basis of $\mathrm{Lie}(U)$
in which the coaction, the $K$-point action $\psi(t) : U(K) \to U(K)$, and the induced Lie-algebra
action are simultaneously diagonal with eigenvalues $\chi_1(t), \dots, \chi_k(t)$. -/
theorem lemma_3_1_diagonalization_split {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj)
    {M : Type u} [AddCommGroup M] (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (eU : U ≃ₐ[K] MvPolynomial (Fin k) K) (χ : Fin k → M)
      (e : Module.Basis (Fin k) K (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))),
      (∀ i : Fin k,
        (Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom)
          (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
        MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) 1) ∧
      (∀ (t : Multiplicative M →* Kˣ) (u : WithConv (U →ₐ[K] K)) (i : Fin k),
        (torusPointAction act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          u).ofConv (eU.symm (MvPolynomial.X i)) =
        (t (Multiplicative.ofAdd (χ i)) : K) * u.ofConv (eU.symm (MvPolynomial.X i))) ∧
      (∀ (t : Multiplicative M →* Kˣ) (i : Fin k),
        actionPointLieEquiv act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          (e i) =
        (t (Multiplicative.ofAdd (χ i)) : K) • e i) :=
  unipotent_torus_diagonalization_split T U hU act eT

/-- **Lemma 3.1 (`[YZ, Lemma 2]`)**: for any connected solvable affine algebraic group
$G = U \leftthreetimes_\psi T$ (encoded by a finite-type unipotent algebraic group $U$, an
algebraic torus $T$, and an internal group-object action `act : TauCeti.GrpObj.Action T.grpObj
U.grpObj`) over an algebraically closed field $K$ of characteristic zero, one can introduce
algebraic coordinates $K[U] \simeq_K K[X_1, \dots, X_k]$ ($U \cong \mathbb{A}^k$ as an affine
variety, $k = \dim U$) and characters $\chi_1, \dots, \chi_k$ of $T$ such that $\psi(t)$ acts as
$\mathrm{diag}(\chi_1(t), \dots, \chi_k(t))$ on $K[U]$, on $U(K)$, and on $\mathrm{Lie}(U)$. -/
theorem lemma_3_1_diagonalization {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (r : ℕ) (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ)))
      (eU : U ≃ₐ[K] MvPolynomial (Fin k) K) (χ : Fin k → (ULift.{u, 0} (Fin r) →₀ ℤ))
      (e : Module.Basis (Fin k) K (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))),
      (∀ i : Fin k,
        (Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom)
          (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
        MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) 1) ∧
      (∀ (t : Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ) →* Kˣ) (u : WithConv (U →ₐ[K] K))
          (i : Fin k),
        (torusPointAction act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          u).ofConv (eU.symm (MvPolynomial.X i)) =
        (t (Multiplicative.ofAdd (χ i)) : K) * u.ofConv (eU.symm (MvPolynomial.X i))) ∧
      (∀ (t : Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ) →* Kˣ) (i : Fin k),
        actionPointLieEquiv act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          (e i) =
        (t (Multiplicative.ofAdd (χ i)) : K) • e i) :=
  unipotent_torus_diagonalization_torus T U hT hU act

end Diagonalization

section SemidirectGroupDef

/-- The semidirect product group $G_{\overline{\chi}} = \mathbb{G}_a^\iota \leftthreetimes T$
attached to a family of characters $\chi : \iota \to M$ of $T = \mathrm{Hom}(M, K^\times)$
(Section 3.1). An element `⟨α, t⟩` represents $\overline{\alpha} \cdot t$. -/
@[ext]
structure SemidirectGroup (K : Type*) [CommRing K] (ι : Type*) (M : Type*)
    [AddCommGroup M] (χ : ι → M) where
  /-- The unipotent $\mathbb{G}_a^\iota$-coordinates $\overline{\alpha}$. -/
  alpha : ι → K
  /-- The torus component $t \in \mathrm{Hom}(M, K^\times)$. -/
  torus : Multiplicative M →* Kˣ

variable {K ι M : Type*} [CommRing K] [AddCommGroup M] {χ : ι → M}

/-- Group structure on `SemidirectGroup K ι M χ` defined by Eq. `\eqref{def:mult}`:
$(\overline{\alpha} \cdot t) \cdot (\overline{\alpha'} \cdot t') =
(\overline{\alpha} + \overline{\chi}(t) \overline{\alpha'}) \cdot t t'$. -/
instance instGroupSemidirectGroup : Group (SemidirectGroup K ι M χ) where
  mul g h :=
    ⟨fun r => g.alpha r + (g.torus (Multiplicative.ofAdd (χ r)) : K) * h.alpha r,
      g.torus * h.torus⟩
  one := ⟨0, 1⟩
  inv g :=
    ⟨fun r => -(((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * g.alpha r,
      g.torus⁻¹⟩
  mul_assoc g h k := SemidirectGroup.ext (funext fun r => by
    change g.alpha r + (g.torus (Multiplicative.ofAdd (χ r)) : K) * h.alpha r +
        ((g.torus * h.torus) (Multiplicative.ofAdd (χ r)) : K) * k.alpha r =
      g.alpha r + (g.torus (Multiplicative.ofAdd (χ r)) : K) *
        (h.alpha r + (h.torus (Multiplicative.ofAdd (χ r)) : K) * k.alpha r)
    simp only [MonoidHom.mul_apply, Units.val_mul]; ring) (mul_assoc _ _ _)
  one_mul g := SemidirectGroup.ext (funext fun r => by
    change (0 : K) + ((1 : Multiplicative M →* Kˣ) (Multiplicative.ofAdd (χ r)) : K) * g.alpha r =
      g.alpha r
    simp) (one_mul g.torus)
  mul_one g := SemidirectGroup.ext (funext fun r => by
    change g.alpha r + (g.torus (Multiplicative.ofAdd (χ r)) : K) * 0 = g.alpha r
    simp) (mul_one g.torus)
  inv_mul_cancel g := SemidirectGroup.ext (funext fun r => by
    change -(((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * g.alpha r +
        ((g.torus⁻¹ (Multiplicative.ofAdd (χ r)) : Kˣ) : K) * g.alpha r = 0
    simp) (inv_mul_cancel g.torus)

@[simp]
theorem SemidirectGroup.mul_alpha (g h : SemidirectGroup K ι M χ) (r : ι) :
    (g * h).alpha r = g.alpha r + (g.torus (Multiplicative.ofAdd (χ r)) : K) * h.alpha r := by
  rfl

@[simp]
theorem SemidirectGroup.mul_torus (g h : SemidirectGroup K ι M χ) :
    (g * h).torus = g.torus * h.torus := by
  rfl

@[simp]
theorem SemidirectGroup.one_alpha (r : ι) :
    (1 : SemidirectGroup K ι M χ).alpha r = 0 := by
  rfl

@[simp]
theorem SemidirectGroup.one_torus :
    (1 : SemidirectGroup K ι M χ).torus = 1 := by
  rfl

@[simp]
theorem SemidirectGroup.inv_alpha (g : SemidirectGroup K ι M χ) (r : ι) :
    g⁻¹.alpha r = -(((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * g.alpha r := by
  rfl

@[simp]
theorem SemidirectGroup.inv_torus (g : SemidirectGroup K ι M χ) :
    g⁻¹.torus = g.torus⁻¹ := by
  rfl

/-- Canonical embedding of the unipotent radical $\mathbb{G}_a^\iota \hookrightarrow
G_{\overline{\chi}}$, sending $\overline{\alpha} \mapsto \overline{\alpha} \cdot 1$. -/
def embedUnipotent (α : ι → K) : SemidirectGroup K ι M χ := ⟨α, 1⟩

theorem embedUnipotent_def (α : ι → K) :
    (embedUnipotent α : SemidirectGroup K ι M χ) = ⟨α, 1⟩ := by
  rfl

@[simp]
theorem embedUnipotent_alpha (α : ι → K) :
    (embedUnipotent (M := M) (χ := χ) α).alpha = α := by
  rfl

@[simp]
theorem embedUnipotent_torus (α : ι → K) :
    (embedUnipotent (M := M) (χ := χ) α).torus = 1 := by
  rfl

@[simp]
theorem embedUnipotent_zero :
    (embedUnipotent (0 : ι → K) : SemidirectGroup K ι M χ) = 1 := by
  rfl

theorem embedUnipotent_add (α β : ι → K) :
    (embedUnipotent (α + β) : SemidirectGroup K ι M χ) =
      embedUnipotent α * embedUnipotent β :=
  SemidirectGroup.ext (funext fun r => by simp) (by simp)

/-- Canonical group homomorphism embedding the torus $T \hookrightarrow G_{\overline{\chi}}$,
sending $t \mapsto 0 \cdot t$. -/
def embedTorus : (Multiplicative M →* Kˣ) →* SemidirectGroup K ι M χ where
  toFun t := ⟨0, t⟩
  map_one' := rfl
  map_mul' _ _ := SemidirectGroup.ext (funext fun r => by simp) rfl

@[simp]
theorem embedTorus_alpha (t : Multiplicative M →* Kˣ) (r : ι) :
    (embedTorus (χ := χ) t).alpha r = 0 := by
  rfl

@[simp]
theorem embedTorus_torus (t : Multiplicative M →* Kˣ) :
    (embedTorus (χ := χ) t).torus = t := by
  rfl

theorem semidirectGroup_eq_unipotent_mul_torus (g : SemidirectGroup K ι M χ) :
    g = embedUnipotent g.alpha * embedTorus g.torus :=
  SemidirectGroup.ext (funext fun r => by simp) (by simp)

/-- The $\alpha$-coordinate function $\pmb{\alpha}_r(g) = \alpha_r$ on $G_{\overline{\chi}}$. -/
def alphaCoord (r : ι) (g : SemidirectGroup K ι M χ) : K := g.alpha r

theorem alphaCoord_def (r : ι) :
    alphaCoord (K := K) (M := M) (χ := χ) r = fun g => g.alpha r := by
  rfl

@[simp]
theorem alphaCoord_apply (r : ι) (g : SemidirectGroup K ι M χ) :
    alphaCoord r g = g.alpha r := by
  rfl

/-- The $\beta$-coordinate function $\pmb{\beta}_r(g) = \chi_r(t)^{-1} \alpha_r$ on
$G_{\overline{\chi}}$, corresponding to the right factorization $g = t \cdot \overline{\beta}$. -/
def betaCoord (r : ι) (g : SemidirectGroup K ι M χ) : K :=
  (((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * g.alpha r

theorem betaCoord_def (r : ι) :
    betaCoord (K := K) (M := M) (χ := χ) r =
      fun g => (((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * g.alpha r := by
  rfl

@[simp]
theorem betaCoord_apply (r : ι) (g : SemidirectGroup K ι M χ) :
    betaCoord r g = (((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * g.alpha r := by
  rfl

theorem semidirectGroup_eq_torus_mul_beta (g : SemidirectGroup K ι M χ) :
    g = embedTorus g.torus * embedUnipotent (fun r => betaCoord r g) :=
  SemidirectGroup.ext (funext fun r => by simp [← mul_assoc, ← Units.val_mul]) (by simp)

/-- Explicit bijection between the $(\overline{\alpha}, t)$ and $(t, \overline{\beta})$
coordinates on $G_{\overline{\chi}}$ ($g = \overline{\alpha} \cdot t = t \cdot \overline{\beta}$).
-/
def semidirectBetaEquiv :
    SemidirectGroup K ι M χ ≃ (Multiplicative M →* Kˣ) × (ι → K) where
  toFun g := (g.torus, fun r => betaCoord r g)
  invFun p := ⟨fun r => (p.1 (Multiplicative.ofAdd (χ r)) : K) * p.2 r, p.1⟩
  left_inv g := SemidirectGroup.ext (funext fun r => by
    simp [← mul_assoc, ← Units.val_mul]) rfl
  right_inv p := Prod.ext rfl (funext fun r => by simp [← mul_assoc, ← Units.val_mul])

@[simp]
theorem semidirectBetaEquiv_apply (g : SemidirectGroup K ι M χ) :
    semidirectBetaEquiv g = (g.torus, fun r => betaCoord r g) := by
  rfl

@[simp]
theorem semidirectBetaEquiv_symm_apply (t : Multiplicative M →* Kˣ) (β : ι → K) :
    semidirectBetaEquiv.symm (t, β) =
      (⟨fun r => (t (Multiplicative.ofAdd (χ r)) : K) * β r, t⟩ : SemidirectGroup K ι M χ) := by
  rfl

theorem semidirectBetaEquiv_symm_eq_mul (t : Multiplicative M →* Kˣ) (β : ι → K) :
    semidirectBetaEquiv.symm (t, β) =
      (embedTorus t * embedUnipotent β : SemidirectGroup K ι M χ) :=
  SemidirectGroup.ext (funext fun r => by simp) (by simp)

/-- **Corrected multiplication in $(t, \overline{\beta})$ coordinates**:
$(t \cdot \overline{\beta}) \cdot (t' \cdot \overline{\beta'}) =
t t' \cdot (\overline{\chi}^{-1}(t') \overline{\beta} + \overline{\beta'})$,
correcting the transposed formula printed in Section 3.1. -/
theorem semidirectGroup_beta_mul (t t' : Multiplicative M →* Kˣ) (β β' : ι → K) :
    (semidirectBetaEquiv.symm (t, β) : SemidirectGroup K ι M χ) *
        semidirectBetaEquiv.symm (t', β') =
      semidirectBetaEquiv.symm
        (t * t', fun r => (((t' (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * β r + β' r) := by
  refine SemidirectGroup.ext (funext fun r => ?_) rfl
  set u : K := (t (Multiplicative.ofAdd (χ r)) : K)
  set v : K := (t' (Multiplicative.ofAdd (χ r)) : K)
  set vi : K := (((t' (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K)
  have hv : v * vi = 1 := by
    change ((t' (Multiplicative.ofAdd (χ r)) * (t' (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) = 1
    simp
  change u * β r + u * (v * β' r) = u * v * (vi * β r + β' r)
  calc
    u * β r + u * (v * β' r) = u * (v * vi) * β r + u * v * β' r := by rw [hv]; ring
    _ = u * v * (vi * β r + β' r) := by ring

theorem betaCoord_mul (r : ι) (g h : SemidirectGroup K ι M χ) :
    betaCoord r (g * h) =
      (((h.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * betaCoord r g +
        betaCoord r h := by
  set ug : K := (g.torus (Multiplicative.ofAdd (χ r)) : K)
  set ugi : K := (((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K)
  set uhi : K := (((h.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K)
  have hgi : ugi * ug = 1 := by
    change (((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ * g.torus (Multiplicative.ofAdd (χ r)) :
      Kˣ) : K) = 1
    simp
  simp only [betaCoord_apply, SemidirectGroup.mul_alpha, SemidirectGroup.mul_torus,
    MonoidHom.mul_apply, mul_inv, Units.val_mul]
  change ugi * uhi * (g.alpha r + ug * h.alpha r) = uhi * (ugi * g.alpha r) + uhi * h.alpha r
  calc
    ugi * uhi * (g.alpha r + ug * h.alpha r)
      = uhi * (ugi * g.alpha r) + uhi * (ugi * ug) * h.alpha r := by ring
    _ = uhi * (ugi * g.alpha r) + uhi * h.alpha r := by rw [hgi, mul_one]

end SemidirectGroupDef

/-- **Counterexample to the printed $(t \cdot \overline{\beta})$ multiplication formula**:
over any field $K$ of characteristic zero (in particular, any algebraically closed field of
characteristic zero), with $\iota = \mathrm{Fin}\, 1$, $M = \mathbb{Z}$, $\chi_0 = 1$, the printed
right-hand side $t t' \cdot (\overline{\beta} + \overline{\chi}^{-1}(t) \overline{\beta'})$
differs from $(t \cdot \overline{\beta}) \cdot (t' \cdot \overline{\beta'})$. -/
theorem eq5_printed_formula_false (K : Type*) [Field K] [CharZero K] :
    ¬ (∀ (t t' : Multiplicative ℤ →* Kˣ) (β β' : Fin 1 → K),
      let χ : Fin 1 → ℤ := fun _ => 1
      (semidirectBetaEquiv.symm (t, β) : SemidirectGroup K (Fin 1) ℤ χ) *
          semidirectBetaEquiv.symm (t', β') =
        semidirectBetaEquiv.symm
          (t * t', fun r => β r + (((t (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K) * β' r)) := by
  intro h
  let u2 : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let t' : Multiplicative ℤ →* Kˣ :=
    { toFun := fun z => u2 ^ (Multiplicative.toAdd z)
      map_one' := by simp
      map_mul' := fun x y => by
        change u2 ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
        rw [zpow_add] }
  have h0 := congrArg (fun g => g.alpha 0) (h 1 t' (fun _ => (1 : K)) (fun _ => (0 : K)))
  simp only [SemidirectGroup.mul_alpha, semidirectBetaEquiv_symm_apply, MonoidHom.one_apply,
    Units.val_one, one_mul, mul_zero, add_zero] at h0
  have ht' : (t' (Multiplicative.ofAdd (1 : ℤ)) : K) = 2 := by
    change ((u2 ^ (1 : ℤ) : Kˣ) : K) = 2
    simp [u2]
  rw [ht'] at h0
  simp at h0

section TorusActionTheta

variable {K ι M : Type*} [CommRing K] [AddCommGroup M] {χ : ι → M}

/-- The two-sided torus action $\theta : T \times T \to \mathrm{Aut}(G_{\overline{\chi}})$ given
by Eq. `\eqref{1eq:act}`: $\theta(t_1, t_2)(\overline{\alpha} \cdot t) =
\overline{\chi}(t_1) \overline{\alpha} \cdot (t_1 t t_2^{-1})$. -/
def thetaAction (t₁ t₂ : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    SemidirectGroup K ι M χ :=
  ⟨fun r => (t₁ (Multiplicative.ofAdd (χ r)) : K) * g.alpha r, t₁ * g.torus * t₂⁻¹⟩

theorem thetaAction_def (t₁ t₂ : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    thetaAction t₁ t₂ g =
      ⟨fun r => (t₁ (Multiplicative.ofAdd (χ r)) : K) * g.alpha r, t₁ * g.torus * t₂⁻¹⟩ := by
  rfl

@[simp]
theorem thetaAction_alpha (t₁ t₂ : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) (r : ι) :
    (thetaAction t₁ t₂ g).alpha r = (t₁ (Multiplicative.ofAdd (χ r)) : K) * g.alpha r := by
  rfl

@[simp]
theorem thetaAction_torus (t₁ t₂ : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    (thetaAction t₁ t₂ g).torus = t₁ * g.torus * t₂⁻¹ := by
  rfl

/-- Eq. `\eqref{1eq:act}`: $\theta(t_1, t_2)(g) = t_1 \cdot g \cdot t_2^{-1}$ in
$G_{\overline{\chi}}$. -/
theorem thetaAction_eq_mul_inv (t₁ t₂ : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    thetaAction t₁ t₂ g = embedTorus t₁ * g * (embedTorus t₂)⁻¹ :=
  SemidirectGroup.ext (funext fun r => by simp) (by simp)

@[simp]
theorem thetaAction_one_one (g : SemidirectGroup K ι M χ) :
    thetaAction (1 : Multiplicative M →* Kˣ) 1 g = g :=
  SemidirectGroup.ext (funext fun r => by simp) (by simp)

theorem thetaAction_mul (t₁ t₂ s₁ s₂ : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    thetaAction (t₁ * s₁) (t₂ * s₂) g = thetaAction t₁ t₂ (thetaAction s₁ s₂ g) := by
  refine SemidirectGroup.ext (funext fun r => by simp [mul_assoc]) ?_
  simp only [thetaAction_torus, mul_inv]
  ac_rfl

/-- Package $\theta$ as a group homomorphism $T \times T \to \mathrm{Perm}(G_{\overline{\chi}})$.
-/
def thetaActionHom :
    (Multiplicative M →* Kˣ) × (Multiplicative M →* Kˣ) →*
      Equiv.Perm (SemidirectGroup K ι M χ) where
  toFun p :=
    { toFun := thetaAction p.1 p.2
      invFun := thetaAction p.1⁻¹ p.2⁻¹
      left_inv := fun g => by rw [← thetaAction_mul, inv_mul_cancel, inv_mul_cancel,
        thetaAction_one_one]
      right_inv := fun g => by rw [← thetaAction_mul, mul_inv_cancel, mul_inv_cancel,
        thetaAction_one_one] }
  map_one' := by ext g : 1; exact thetaAction_one_one g
  map_mul' p q := by ext g : 1; exact thetaAction_mul p.1 p.2 q.1 q.2 g

/-- Characterization of $\ker \theta = \mathrm{diag}(\bigcap_r \ker \chi_r)$ (Section 3.2):
$\theta(t_1, t_2) = \mathrm{id}$ iff $t_1 = t_2$ and $t_1(\chi_r) = 1$ for every $r$. -/
theorem thetaAction_eq_id_iff (t₁ t₂ : Multiplicative M →* Kˣ) :
    (∀ g : SemidirectGroup K ι M χ, thetaAction t₁ t₂ g = g) ↔
      t₁ = t₂ ∧ ∀ r : ι, t₁ (Multiplicative.ofAdd (χ r)) = 1 := by
  classical
  constructor
  · intro h
    have h1 := congrArg SemidirectGroup.torus (h 1)
    simp only [thetaAction_torus, SemidirectGroup.one_torus, mul_one] at h1
    refine ⟨eq_of_mul_inv_eq_one h1, fun r => ?_⟩
    have hr := congrArg (fun x => x.alpha r) (h ⟨Pi.single r (1 : K), 1⟩)
    simp only [thetaAction_alpha, Pi.single_eq_same, mul_one] at hr
    exact Units.ext hr
  · rintro ⟨rfl, hχ⟩ g
    refine SemidirectGroup.ext (funext fun r => by simp [hχ r]) ?_
    calc
      t₁ * g.torus * t₁⁻¹ = t₁ * t₁⁻¹ * g.torus := by ac_rfl
      _ = g.torus := by simp

/-- Well-definedness of the characters $\chi_r$ on $\mathbb{T} = \mathrm{Im}\,\theta$
(Section 3.2): if $\theta(t_1, t_2) = \theta(t_1', t_2')$, then $t_1(\chi_r) = t_1'(\chi_r)$ and
$t_2(\chi_r) = t_2'(\chi_r)$. -/
theorem thetaAction_eq_thetaAction_imp_char_eq {t₁ t₂ t₁' t₂' : Multiplicative M →* Kˣ}
    (h : ∀ g : SemidirectGroup K ι M χ, thetaAction t₁ t₂ g = thetaAction t₁' t₂' g) (r : ι) :
    t₁ (Multiplicative.ofAdd (χ r)) = t₁' (Multiplicative.ofAdd (χ r)) ∧
      t₂ (Multiplicative.ofAdd (χ r)) = t₂' (Multiplicative.ofAdd (χ r)) := by
  have hid : ∀ g : SemidirectGroup K ι M χ, thetaAction (t₁'⁻¹ * t₁) (t₂'⁻¹ * t₂) g = g := fun g =>
    by rw [thetaAction_mul, h g, ← thetaAction_mul, inv_mul_cancel, inv_mul_cancel,
      thetaAction_one_one]
  obtain ⟨heq, hker⟩ := (thetaAction_eq_id_iff (t₁'⁻¹ * t₁) (t₂'⁻¹ * t₂)).mp hid
  have h1 : t₁ (Multiplicative.ofAdd (χ r)) = t₁' (Multiplicative.ofAdd (χ r)) := by
    have hk := hker r
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply] at hk
    exact (eq_of_inv_mul_eq_one hk).symm
  have h2 : t₂ (Multiplicative.ofAdd (χ r)) = t₂' (Multiplicative.ofAdd (χ r)) := by
    have hk := hker r
    rw [heq] at hk
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply] at hk
    exact (eq_of_inv_mul_eq_one hk).symm
  exact ⟨h1, h2⟩

/-- Homogeneity of $\pmb{\alpha}_r$ under $\theta$ (Section 3.2):
$\pmb{\alpha}_r(\theta(t_1, t_2)(g)) = \chi_r(t_1) \pmb{\alpha}_r(g)$. -/
theorem alphaCoord_thetaAction (t₁ t₂ : Multiplicative M →* Kˣ)
    (g : SemidirectGroup K ι M χ) (r : ι) :
    alphaCoord r (thetaAction t₁ t₂ g) =
      (t₁ (Multiplicative.ofAdd (χ r)) : K) * alphaCoord r g := by
  rfl

/-- Homogeneity of $\pmb{\beta}_r$ under $\theta$ (Section 3.2):
$\pmb{\beta}_r(\theta(t_1, t_2)(g)) = \chi_r(t_2) \pmb{\beta}_r(g)$. -/
theorem betaCoord_thetaAction (t₁ t₂ : Multiplicative M →* Kˣ)
    (g : SemidirectGroup K ι M χ) (r : ι) :
    betaCoord r (thetaAction t₁ t₂ g) =
      (t₂ (Multiplicative.ofAdd (χ r)) : K) * betaCoord r g := by
  set u₁ : K := (t₁ (Multiplicative.ofAdd (χ r)) : K)
  set u₁i : K := (((t₁ (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K)
  set u₂ : K := (t₂ (Multiplicative.ofAdd (χ r)) : K)
  set ugi : K := (((g.torus (Multiplicative.ofAdd (χ r)))⁻¹ : Kˣ) : K)
  have h1 : u₁i * u₁ = 1 := by
    change (((t₁ (Multiplicative.ofAdd (χ r)))⁻¹ * t₁ (Multiplicative.ofAdd (χ r)) : Kˣ) : K) = 1
    simp
  simp only [betaCoord_apply, thetaAction_torus, thetaAction_alpha, MonoidHom.mul_apply,
    MonoidHom.inv_apply, mul_inv, inv_inv, Units.val_mul]
  change u₁i * ugi * u₂ * (u₁ * g.alpha r) = u₂ * (ugi * g.alpha r)
  calc
    u₁i * ugi * u₂ * (u₁ * g.alpha r) = (u₁i * u₁) * (u₂ * (ugi * g.alpha r)) := by ring
    _ = u₂ * (ugi * g.alpha r) := by rw [h1, one_mul]

/-- The diagonal conjugation action of $T$ on $G_{\overline{\chi}}$:
$\mathrm{Ad}(t)(g) = \theta(t, t)(g) = t g t^{-1}$. -/
def torusConjAction (t : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    SemidirectGroup K ι M χ :=
  thetaAction t t g

theorem torusConjAction_def (t : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    torusConjAction t g = thetaAction t t g := by
  rfl

theorem torusConjAction_eq_conj (t : Multiplicative M →* Kˣ) (g : SemidirectGroup K ι M χ) :
    torusConjAction t g = embedTorus t * g * (embedTorus t)⁻¹ :=
  thetaAction_eq_mul_inv t t g

theorem torusConjAction_mul (t : Multiplicative M →* Kˣ) (g h : SemidirectGroup K ι M χ) :
    torusConjAction t (g * h) = torusConjAction t g * torusConjAction t h := by
  rw [torusConjAction_eq_conj, torusConjAction_eq_conj, torusConjAction_eq_conj]
  group

end TorusActionTheta

section ToricIdentification

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The orthogonal character sublattice $M(\tau) = \tau^\perp \cap M \le M$ of a toric cone
$\tau$ (Section 3.3). -/
def conePerpLattice (hi : IsIntegralLattice i) {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) :
    AddSubgroup (N →+ ℤ) where
  carrier := {m | ∀ ρ : ToricRay τ, m (primitiveGenerator hi hτ ρ) = 0}
  add_mem' ha hb ρ := by simp [ha ρ, hb ρ]
  zero_mem' ρ := by simp
  neg_mem' ha ρ := by simp [ha ρ]

@[simp]
theorem mem_conePerpLattice_iff {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} {m : N →+ ℤ} :
    m ∈ conePerpLattice hi hτ ↔ ∀ ρ : ToricRay τ, m (primitiveGenerator hi hτ ρ) = 0 := by
  rfl

theorem conePerpLattice_mem_dualSemigroup {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} (m : conePerpLattice hi hτ) :
    (m : N →+ ℤ) ∈ dualSemigroup hi τ := by
  rw [mem_dualSemigroup_iff_primitiveGenerator hi hτ]
  intro ρ; rw [m.2 ρ]

theorem conePerpLattice_mem_dualSemigroupPerp {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} (m : conePerpLattice hi hτ) :
    (⟨m.1, conePerpLattice_mem_dualSemigroup m⟩ : dualSemigroup hi τ) ∈
      dualSemigroupPerp hi τ τ := by
  rw [mem_dualSemigroupPerp_iff_forall_ray hτ (PointedCone.IsFaceOf.refl τ)]
  exact m.2

/-- A family $a : \mathrm{Ray}(\tau) \to S_\tau$ is a dual ray section for a toric cone $\tau$ if
$\langle p_{\rho'}, a_\rho \rangle = \delta_{\rho' \rho}$ for all $\rho, \rho' \in
\mathrm{Ray}(\tau)$. -/
def IsDualRaySection (hi : IsIntegralLattice i) {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    (a : ToricRay τ → dualSemigroup hi τ) : Prop :=
  (∀ ρ : ToricRay τ, (a ρ).1 (primitiveGenerator hi hτ ρ) = 1) ∧
    (∀ ρ ρ' : ToricRay τ, ρ' ≠ ρ → (a ρ).1 (primitiveGenerator hi hτ ρ') = 0)

theorem isDualRaySection_iff {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} {a : ToricRay τ → dualSemigroup hi τ} :
    IsDualRaySection hi hτ a ↔
      (∀ ρ : ToricRay τ, (a ρ).1 (primitiveGenerator hi hτ ρ) = 1) ∧
        (∀ ρ ρ' : ToricRay τ, ρ' ≠ ρ → (a ρ).1 (primitiveGenerator hi hτ ρ') = 0) := by
  rfl

/-- Dual coordinates `dualSemigroupCoord hi hτ hb (Sum.inl ρ)` from any lattice basis extending the
primitive ray generators of a regular cone $\tau$ form a dual ray section. -/
theorem isDualRaySection_dualSemigroupCoord {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} {κ : Type*} (b : Module.Basis (ToricRay τ ⊕ κ) ℤ N)
    (hb : ∀ ρ : ToricRay τ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) :
    IsDualRaySection hi hτ (fun ρ => dualSemigroupCoord hi hτ hb (Sum.inl ρ)) := by
  refine ⟨fun ρ => ?_, fun ρ ρ' hne => ?_⟩
  · rw [← (hb ρ).eq_primitiveGenerator hi hτ]
    exact dualSemigroupCoord_apply_basis_self hi hτ hb (Sum.inl ρ)
  · rw [← (hb ρ').eq_primitiveGenerator hi hτ]
    exact dualSemigroupCoord_apply_basis_of_ne hi hτ hb (fun heq => hne (Sum.inl.inj heq))

private theorem charMonomial_finset_sum {K α : Type*} [CommSemiring K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (s : Finset α) (f : α → dualSemigroup hi τ) :
    charMonomial K (∑ x ∈ s, f x) = ∏ x ∈ s, charMonomial K (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, charMonomial_add, ih]

private theorem toNat_pairing_add {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (hτ : IsToricCone i τ) (u v : dualSemigroup hi τ) (ρ : ToricRay τ) :
    ((u + v).1 (primitiveGenerator hi hτ ρ)).toNat =
      (u.1 (primitiveGenerator hi hτ ρ)).toNat + (v.1 (primitiveGenerator hi hτ ρ)).toNat := by
  have hu0 : 0 ≤ u.1 (primitiveGenerator hi hτ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ
  have hv0 : 0 ≤ v.1 (primitiveGenerator hi hτ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hτ v.1).mp v.2 ρ
  change (u.1 (primitiveGenerator hi hτ ρ) + v.1 (primitiveGenerator hi hτ ρ)).toNat = _
  omega

/-- Orthogonal component $u_\perp = u - \sum_\rho \langle p_\rho, u \rangle a_\rho \in M(\tau)$
of $u \in S_\tau$ relative to a dual ray section $a$. -/
noncomputable def perpPart {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (u : dualSemigroup hi τ) : conePerpLattice hi hτ := by
  classical
  refine ⟨u.1 - ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1, ?_⟩
  rw [mem_conePerpLattice_iff]
  intro ρ'
  have hsum :
      (∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1)
          (primitiveGenerator hi hτ ρ') =
        ∑ ρ : ToricRay τ,
          ((u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) (primitiveGenerator hi hτ ρ') :=
    map_sum (AddMonoidHom.eval (primitiveGenerator hi hτ ρ')) _ _
  rw [AddMonoidHom.sub_apply, hsum, Finset.sum_eq_single ρ']
  · have hu0 : 0 ≤ u.1 (primitiveGenerator hi hτ ρ') :=
      (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ'
    simp [ha.1 ρ', hu0]
  · intro ρ _ hne; simp [ha.2 ρ ρ' (Ne.symm hne)]
  · intro hmem; exact absurd (Finset.mem_univ ρ') hmem

private theorem perpPart_add {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (u v : dualSemigroup hi τ) :
    perpPart ha (u + v) = perpPart ha u + perpPart ha v := by
  ext n
  have hsum_add :
      (∑ ρ : ToricRay τ, ((u + v).1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) =
        (∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) +
        (∑ ρ : ToricRay τ, (v.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [toNat_pairing_add hτ u v ρ, add_nsmul]
  change (u.1 + v.1 - ∑ ρ : ToricRay τ,
      ((u + v).1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) n =
    (u.1 - ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) n +
    (v.1 - ∑ ρ : ToricRay τ, (v.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) n
  rw [hsum_add]; simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply]; ring

private theorem perpPart_zero {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) :
    perpPart ha 0 = 0 := by
  ext n
  change ((0 : N →+ ℤ) - ∑ ρ : ToricRay τ,
      ((0 : N →+ ℤ) (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) n = 0
  simp

private theorem perpPart_of_mem_perp {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (m : conePerpLattice hi hτ) :
    perpPart ha ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩ = m := by
  ext n
  change (m.1 - ∑ ρ : ToricRay τ, (m.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) n = m.1 n
  have hzero : (∑ ρ : ToricRay τ, (m.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) = 0 :=
    Finset.sum_eq_zero fun ρ _ => by rw [m.2 ρ]; simp
  rw [hzero, sub_zero]

private theorem perpPart_section {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (ρ : ToricRay τ) :
    perpPart ha (a ρ) = 0 := by
  classical
  ext n
  change ((a ρ).1 - ∑ ρ' : ToricRay τ,
      ((a ρ).1 (primitiveGenerator hi hτ ρ')).toNat • (a ρ').1) n = 0
  have hsum : (∑ ρ' : ToricRay τ,
      ((a ρ).1 (primitiveGenerator hi hτ ρ')).toNat • (a ρ').1) = (a ρ).1 := by
    rw [Finset.sum_eq_single ρ]
    · simp [ha.1 ρ]
    · intro ρ' _ hne; simp [ha.2 ρ ρ' hne]
    · intro hmem; exact absurd (Finset.mem_univ ρ) hmem
  rw [hsum, sub_self]; rfl

/-- Decomposition of any element $u \in S_\tau$ as $u_\perp + \sum_\rho \langle p_\rho, u \rangle
a_\rho$ in $S_\tau$. -/
theorem dualSemigroup_decompose {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    {hτ : IsToricCone i τ} [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (u : dualSemigroup hi τ) :
    u = ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩ +
      ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ := by
  ext n
  have hcoe :
      ((∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ : dualSemigroup hi τ) :
        N →+ ℤ) =
      ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1 :=
    map_sum (dualSemigroup hi τ).subtype _ _
  change u.1 n = (u.1 - ∑ ρ : ToricRay τ,
      (u.1 (primitiveGenerator hi hτ ρ)).toNat • (a ρ).1) n +
    ((∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ : dualSemigroup hi τ) :
      N →+ ℤ) n
  rw [hcoe, AddMonoidHom.sub_apply, sub_add_cancel]

/-- Explicit toric bijection between $K$-points of $X_\tau$ (for a regular cone $\tau$ with dual
ray section $a$) and the semidirect product group
$G_{\overline{\chi}} = \mathbb{G}_a^{\mathrm{Ray}(\tau)} \leftthreetimes T$ where
$T = \mathrm{Hom}(M(\tau), K^\times)$ (Section 3.3). -/
noncomputable def regularToricPointEquivSemidirect {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (χ : ToricRay τ → conePerpLattice hi hτ) :
    ToricPoint K hi τ ≃ SemidirectGroup K (ToricRay τ) (conePerpLattice hi hτ) χ where
  toFun x :=
    { alpha := fun ρ => x (charMonomial K (a ρ))
      torus :=
        { toFun := fun m =>
            let m' := Multiplicative.toAdd m
            let pos : dualSemigroup hi τ := ⟨m'.1, conePerpLattice_mem_dualSemigroup m'⟩
            let neg : dualSemigroup hi τ := ⟨(-m').1, conePerpLattice_mem_dualSemigroup (-m')⟩
            { val := x (charMonomial K pos)
              inv := x (charMonomial K neg)
              val_inv := by
                rw [← map_mul, ← charMonomial_add,
                  show pos + neg = 0 from by ext n; simp [pos, neg], charMonomial_zero, map_one]
              inv_val := by
                rw [← map_mul, ← charMonomial_add,
                  show neg + pos = 0 from by ext n; simp [pos, neg], charMonomial_zero, map_one] }
          map_one' := Units.ext (by change x (charMonomial K 0) = 1; simp)
          map_mul' := fun m₁ m₂ => Units.ext (by
            let a₁ := Multiplicative.toAdd m₁
            let a₂ := Multiplicative.toAdd m₂
            change x (charMonomial K ⟨(a₁ + a₂).1, conePerpLattice_mem_dualSemigroup (a₁ + a₂)⟩) =
              x (charMonomial K ⟨a₁.1, conePerpLattice_mem_dualSemigroup a₁⟩) *
              x (charMonomial K ⟨a₂.1, conePerpLattice_mem_dualSemigroup a₂⟩)
            rw [← map_mul, ← charMonomial_add]; rfl) } }
  invFun g :=
    toricPointEquiv K hi τ
      { toFun := fun u =>
          let u' := Multiplicative.toAdd u
          (g.torus (Multiplicative.ofAdd (perpPart ha u')) : K) *
            ∏ ρ : ToricRay τ, (g.alpha ρ) ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat
        map_one' := by
          change (g.torus (Multiplicative.ofAdd (perpPart ha 0)) : K) *
              ∏ ρ : ToricRay τ, (g.alpha ρ) ^ ((0 : N →+ ℤ) (primitiveGenerator hi hτ ρ)).toNat = 1
          rw [perpPart_zero]; simp
        map_mul' := fun u v => by
          let u' := Multiplicative.toAdd u
          let v' := Multiplicative.toAdd v
          change (g.torus (Multiplicative.ofAdd (perpPart ha (u' + v'))) : K) *
              ∏ ρ : ToricRay τ, (g.alpha ρ) ^ ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat =
            ((g.torus (Multiplicative.ofAdd (perpPart ha u')) : K) *
              ∏ ρ : ToricRay τ, (g.alpha ρ) ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat) *
            ((g.torus (Multiplicative.ofAdd (perpPart ha v')) : K) *
              ∏ ρ : ToricRay τ, (g.alpha ρ) ^ (v'.1 (primitiveGenerator hi hτ ρ)).toNat)
          rw [perpPart_add, ofAdd_add, map_mul, Units.val_mul]
          have hprod :
              (∏ ρ : ToricRay τ, (g.alpha ρ) ^ ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat) =
                (∏ ρ : ToricRay τ, (g.alpha ρ) ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat) *
                (∏ ρ : ToricRay τ, (g.alpha ρ) ^ (v'.1 (primitiveGenerator hi hτ ρ)).toNat) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun ρ _ => ?_
            rw [toNat_pairing_add hτ u' v' ρ, pow_add]
          rw [hprod]; ring }
  left_inv x := by
    apply toricPoint_ext
    intro u
    rw [toricPointEquiv_apply_charMonomial]
    change x (charMonomial K
          ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩) *
        ∏ ρ : ToricRay τ,
          (x (charMonomial K (a ρ))) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat =
      x (charMonomial K u)
    conv_rhs => rw [dualSemigroup_decompose ha u]
    rw [charMonomial_add, map_mul, charMonomial_finset_sum, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ => by rw [charMonomial_nsmul, map_pow]
  right_inv g := by
    classical
    refine SemidirectGroup.ext (funext fun ρ => ?_) (MonoidHom.ext fun m => Units.ext ?_)
    · change (toricPointEquiv K hi τ _) (charMonomial K (a ρ)) = g.alpha ρ
      rw [toricPointEquiv_apply_charMonomial]
      change (g.torus (Multiplicative.ofAdd (perpPart ha (a ρ))) : K) *
          ∏ ρ' : ToricRay τ, (g.alpha ρ') ^ ((a ρ).1 (primitiveGenerator hi hτ ρ')).toNat =
        g.alpha ρ
      rw [perpPart_section, ofAdd_zero, map_one, Units.val_one, one_mul, Finset.prod_eq_single ρ]
      · simp [ha.1 ρ]
      · intro ρ' _ hne; simp [ha.2 ρ ρ' hne]
      · intro hmem; exact absurd (Finset.mem_univ ρ) hmem
    · let m' := Multiplicative.toAdd m
      change (toricPointEquiv K hi τ _)
          (charMonomial K ⟨m'.1, conePerpLattice_mem_dualSemigroup m'⟩) = (g.torus m : K)
      rw [toricPointEquiv_apply_charMonomial]
      change (g.torus (Multiplicative.ofAdd
            (perpPart ha ⟨m'.1, conePerpLattice_mem_dualSemigroup m'⟩)) : K) *
          ∏ ρ : ToricRay τ,
            (g.alpha ρ) ^ (m'.1 (primitiveGenerator hi hτ ρ)).toNat = (g.torus m : K)
      rw [perpPart_of_mem_perp]
      have hprod :
          (∏ ρ : ToricRay τ, (g.alpha ρ) ^ (m'.1 (primitiveGenerator hi hτ ρ)).toNat) = 1 :=
        Finset.prod_eq_one fun ρ _ => by rw [m'.2 ρ]; simp
      rw [hprod, mul_one, ofAdd_toAdd]

theorem regularToricPointEquivSemidirect_alphaCoord {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ} (ha : IsDualRaySection hi hτ a)
    (χ : ToricRay τ → conePerpLattice hi hτ) (x : ToricPoint K hi τ) (ρ : ToricRay τ) :
    alphaCoord ρ (regularToricPointEquivSemidirect hτ ha χ x) =
      x (charMonomial K (a ρ)) := by rfl

@[simp]
theorem regularToricPointEquivSemidirect_torus {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ} (ha : IsDualRaySection hi hτ a)
    (χ : ToricRay τ → conePerpLattice hi hτ) (x : ToricPoint K hi τ)
    (m : conePerpLattice hi hτ) :
    ((regularToricPointEquivSemidirect hτ ha χ x).torus (Multiplicative.ofAdd m) : K) =
      x (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) := by rfl

theorem regularToricPointEquivSemidirect_symm_charMonomial {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ} (ha : IsDualRaySection hi hτ a)
    (χ : ToricRay τ → conePerpLattice hi hτ)
    (g : SemidirectGroup K (ToricRay τ) (conePerpLattice hi hτ) χ) (u : dualSemigroup hi τ) :
    (regularToricPointEquivSemidirect hτ ha χ).symm g (charMonomial K u) =
      (g.torus (Multiplicative.ofAdd (perpPart ha u)) : K) *
        ∏ ρ : ToricRay τ, (g.alpha ρ) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat := by
  change toricPointEquiv K hi τ _ (charMonomial K u) = _
  rw [toricPointEquiv_apply_charMonomial]; rfl

/-- If both $\{a_\rho\}$ and $\{b_\rho\}$ are dual ray sections for $\tau$, then
$a_\rho - b_\rho \in M(\tau) = \tau^\perp \cap M$ (Section 3.3). -/
theorem alpha_sub_beta_mem_perp {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (hτ : IsToricCone i τ) {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b) (ρ : ToricRay τ) :
    (a ρ).1 - (b ρ).1 ∈ conePerpLattice hi hτ := by
  rw [mem_conePerpLattice_iff]
  intro ρ'
  by_cases h : ρ' = ρ
  · subst h; simp [ha.1 ρ', hb.1 ρ']
  · simp [ha.2 ρ ρ' h, hb.2 ρ ρ' h]

/-- Given paired dual ray sections $a, b$ and $\chi_\rho = a_\rho - b_\rho \in M(\tau)$,
the $\beta$-coordinate $\pmb{\beta}_\rho$ equals the character monomial $\chi^{b_\rho}$. -/
theorem regularToricPointEquivSemidirect_betaCoord {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (x : ToricPoint K hi τ) (ρ : ToricRay τ) :
    let χ : ToricRay τ → conePerpLattice hi hτ := fun r =>
      ⟨(a r).1 - (b r).1, alpha_sub_beta_mem_perp hτ ha hb r⟩
    betaCoord ρ (regularToricPointEquivSemidirect hτ ha χ x) = x (charMonomial K (b ρ)) := by
  intro χ
  simp only [betaCoord_apply]
  have hinv :
      ((((regularToricPointEquivSemidirect hτ ha χ x).torus
          (Multiplicative.ofAdd (χ ρ)))⁻¹ : Kˣ) : K) =
        x (charMonomial K ⟨(-(χ ρ)).1, conePerpLattice_mem_dualSemigroup (-(χ ρ))⟩) := rfl
  have halpha : (regularToricPointEquivSemidirect hτ ha χ x).alpha ρ =
      x (charMonomial K (a ρ)) := rfl
  rw [hinv, halpha, ← map_mul, ← charMonomial_add]
  refine congrArg (fun w => x (charMonomial K w)) (Subtype.ext (AddMonoidHom.ext fun n => ?_))
  change -((a ρ).1 - (b ρ).1) n + (a ρ).1 n = (b ρ).1 n
  simp

private theorem mem_dualSemigroupPerp_ray_iff {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (hτ : IsToricCone i τ) (ρ : ToricRay τ) (u : dualSemigroup hi τ) :
    u ∈ dualSemigroupPerp hi τ ρ.toPointedCone ↔ u.1 (primitiveGenerator hi hτ ρ) = 0 := by
  rw [mem_dualSemigroupPerp_iff]
  constructor
  · intro h
    have h0 := h (i (primitiveGenerator hi hτ ρ)) (primitiveGenerator_mem hi hτ ρ)
    rw [hi.realCharacter_apply] at h0
    exact_mod_cast h0
  · intro h y hy
    have hsal : (ρ.toPointedCone : ConvexCone ℝ V).Salient :=
      fun x hx hx0 hnx => hτ.salient x (ρ.1.2.le hx) hx0 (ρ.1.2.le hnx)
    have hne : i (primitiveGenerator hi hτ ρ) ≠ 0 := fun h0 =>
      primitiveGenerator_ne_zero hi hτ ρ (hi.injective (h0.trans (map_zero i).symm))
    rw [ρ.eq_hull_singleton hsal (primitiveGenerator_mem hi hτ ρ) hne] at hy
    have hsub : PointedCone.hull ℝ {i (primitiveGenerator hi hτ ρ)} ≤
        PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter u.1)) := by
      rw [PointedCone.hull, Submodule.span_le]
      rintro _ rfl
      simp [LinearMap.mem_ker, hi.realCharacter_apply, h]
    exact hsub hy

/-- **Orbit characterization for codimension-1 ray orbits $O_\rho$** (Section 3.3):
under `regularToricPointEquivSemidirect`, $x \in O_\rho$ iff $\alpha_\rho(x) = 0$ and
$\alpha_{\rho'}(x) \neq 0$ for all $\rho' \neq \rho$. -/
theorem torusOrbit_ray_eq {K : Type*} [CommRing K] [IsDomain K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ} (ha : IsDualRaySection hi hτ a)
    (χ : ToricRay τ → conePerpLattice hi hτ) (ρ : ToricRay τ) (x : ToricPoint K hi τ) :
    x ∈ torusOrbit K hi τ ρ.toPointedCone ↔
      alphaCoord ρ (regularToricPointEquivSemidirect hτ ha χ x) = 0 ∧
        ∀ ρ' : ToricRay τ, ρ' ≠ ρ →
          alphaCoord ρ' (regularToricPointEquivSemidirect hτ ha χ x) ≠ 0 := by
  let g := regularToricPointEquivSemidirect hτ ha χ x
  have hx_eval : ∀ u : dualSemigroup hi τ,
      x (charMonomial K u) =
        (g.torus (Multiplicative.ofAdd (perpPart ha u)) : K) *
          ∏ ρ' : ToricRay τ, (g.alpha ρ') ^ (u.1 (primitiveGenerator hi hτ ρ')).toNat := fun u =>
    by simpa [g] using regularToricPointEquivSemidirect_symm_charMonomial hτ ha χ g u
  rw [mem_torusOrbit_iff]
  constructor
  · intro hx
    refine ⟨?_, fun ρ' hne => ?_⟩
    · by_contra hne
      have hmem := (hx (a ρ)).2 hne
      rw [mem_dualSemigroupPerp_ray_iff hτ ρ, ha.1 ρ] at hmem
      omega
    · have hmem : a ρ' ∈ dualSemigroupPerp hi τ ρ.toPointedCone := by
        rw [mem_dualSemigroupPerp_ray_iff hτ ρ]; exact ha.2 ρ' ρ hne.symm
      exact (hx (a ρ')).1 hmem
  · rintro ⟨hzero, hne⟩ u
    rw [mem_dualSemigroupPerp_ray_iff hτ ρ, hx_eval u]
    have hu0 : 0 ≤ u.1 (primitiveGenerator hi hτ ρ) :=
      (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ
    constructor
    · intro hu
      refine mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun ρ' _ => ?_)
      by_cases hEq : ρ' = ρ
      · subst hEq; simp [hu]
      · exact pow_ne_zero _ (hne ρ' hEq)
    · intro hprod
      by_contra hnz
      have hpos : 0 < (u.1 (primitiveGenerator hi hτ ρ)).toNat := by omega
      have hprod0 :
          ∏ ρ' : ToricRay τ, (g.alpha ρ') ^ (u.1 (primitiveGenerator hi hτ ρ')).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ρ)
          (by rw [show g.alpha ρ = 0 from hzero, zero_pow (Nat.ne_of_gt hpos)])
      exact hprod (by rw [hprod0, mul_zero])

/-- **Orbit characterization for the closed orbit $O_\tau = T$** (Section 3.3):
under `regularToricPointEquivSemidirect`, $x \in O_\tau$ iff $\alpha_\rho(x) = 0$ for all
$\rho \in \mathrm{Ray}(\tau)$, i.e., $g \in \mathrm{range}(\mathrm{embedTorus})$. -/
theorem torusOrbit_face_eq {K : Type*} [CommRing K] [Nontrivial K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ} (ha : IsDualRaySection hi hτ a)
    (χ : ToricRay τ → conePerpLattice hi hτ) (x : ToricPoint K hi τ) :
    x ∈ torusOrbit K hi τ τ ↔
      (∀ ρ : ToricRay τ, alphaCoord ρ (regularToricPointEquivSemidirect hτ ha χ x) = 0) ∧
        regularToricPointEquivSemidirect hτ ha χ x ∈ Set.range embedTorus := by
  let g := regularToricPointEquivSemidirect hτ ha χ x
  have hx_eval : ∀ u : dualSemigroup hi τ,
      x (charMonomial K u) =
        (g.torus (Multiplicative.ofAdd (perpPart ha u)) : K) *
          ∏ ρ' : ToricRay τ, (g.alpha ρ') ^ (u.1 (primitiveGenerator hi hτ ρ')).toNat := fun u =>
    by simpa [g] using regularToricPointEquivSemidirect_symm_charMonomial hτ ha χ g u
  rw [mem_torusOrbit_iff]
  constructor
  · intro hx
    have hzero : ∀ ρ : ToricRay τ, g.alpha ρ = 0 := by
      intro ρ; by_contra hne
      have hmem := (hx (a ρ)).2 hne
      rw [mem_dualSemigroupPerp_iff_forall_ray hτ (PointedCone.IsFaceOf.refl τ)] at hmem
      have h1 := hmem ρ; rw [ha.1 ρ] at h1; omega
    exact ⟨hzero, ⟨g.torus, SemidirectGroup.ext (funext fun ρ => (hzero ρ).symm) rfl⟩⟩
  · rintro ⟨hzero, _⟩ u
    rw [mem_dualSemigroupPerp_iff_forall_ray hτ (PointedCone.IsFaceOf.refl τ), hx_eval u]
    constructor
    · intro hu
      have hprod :
          (∏ ρ' : ToricRay τ, (g.alpha ρ') ^ (u.1 (primitiveGenerator hi hτ ρ')).toNat) = 1 :=
        Finset.prod_eq_one fun ρ' _ => by rw [hu ρ']; simp
      rw [hprod, mul_one]
      exact Units.ne_zero _
    · intro hne ρ
      by_contra hnz
      have hu0 : 0 ≤ u.1 (primitiveGenerator hi hτ ρ) :=
        (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ
      have hpos : 0 < (u.1 (primitiveGenerator hi hτ ρ)).toNat := by omega
      have hprod0 :
          ∏ ρ' : ToricRay τ, (g.alpha ρ') ^ (u.1 (primitiveGenerator hi hτ ρ')).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ρ)
          (by rw [show g.alpha ρ = 0 from hzero ρ, zero_pow (Nat.ne_of_gt hpos)])
      exact hne (by rw [hprod0, mul_zero])

/-- **Pairing normalization $\langle p_\rho, a_\rho \rangle = 1$** (Section 3.3): for a regular cone
$\tau$, if elements $a_\rho \in S_\tau$ vanish on $p_{\rho'}$ for $\rho' \neq \rho$ and generate
$S_\tau$ together with $M(\tau)$, then $\langle p_\rho, a_\rho \rangle = 1$ for every ray $\rho$. -/
theorem pairing_alpha_beta_eq_one {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (hτ : IsRegularCone i τ) [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
    (hdiag : ∀ ρ ρ' : ToricRay τ, ρ' ≠ ρ →
      (a ρ).1 (primitiveGenerator hi hτ.toIsToricCone ρ') = 0)
    (hgen : ∀ u : dualSemigroup hi τ,
      ∃ (m : conePerpLattice hi hτ.toIsToricCone) (c : ToricRay τ → ℕ),
        u.1 = m.1 + ∑ ρ : ToricRay τ, c ρ • (a ρ).1)
    (ρ : ToricRay τ) :
    (a ρ).1 (primitiveGenerator hi hτ.toIsToricCone ρ) = 1 := by
  classical
  obtain ⟨l, b, hb⟩ := hτ.exists_basis_sum
  let u₀ : dualSemigroup hi τ := dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ)
  obtain ⟨m, c, hu₀⟩ := hgen u₀
  have hpair : u₀.1 (primitiveGenerator hi hτ.toIsToricCone ρ) = 1 :=
    (isDualRaySection_dualSemigroupCoord (hτ := hτ.toIsToricCone) b hb).1 ρ
  have hsum_eval :
      (∑ ρ' : ToricRay τ, c ρ' • (a ρ').1) (primitiveGenerator hi hτ.toIsToricCone ρ) =
        ∑ ρ' : ToricRay τ, (c ρ' • (a ρ').1) (primitiveGenerator hi hτ.toIsToricCone ρ) :=
    map_sum (AddMonoidHom.eval (primitiveGenerator hi hτ.toIsToricCone ρ)) _ _
  have hsum :
      (∑ ρ' : ToricRay τ, c ρ' • (a ρ').1) (primitiveGenerator hi hτ.toIsToricCone ρ) =
        (c ρ : ℤ) * (a ρ).1 (primitiveGenerator hi hτ.toIsToricCone ρ) := by
    rw [hsum_eval, Finset.sum_eq_single ρ]
    · simp
    · intro ρ' _ hne; simp [hdiag ρ' ρ (Ne.symm hne)]
    · intro hmem; exact absurd (Finset.mem_univ ρ) hmem
  have heq : (c ρ : ℤ) * (a ρ).1 (primitiveGenerator hi hτ.toIsToricCone ρ) = 1 := by
    have h1 := congrArg (fun f : N →+ ℤ => f (primitiveGenerator hi hτ.toIsToricCone ρ)) hu₀
    rw [hpair, AddMonoidHom.add_apply, m.2 ρ, zero_add, hsum] at h1
    exact h1.symm
  have ha0 : 0 ≤ (a ρ).1 (primitiveGenerator hi hτ.toIsToricCone ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hτ.toIsToricCone (a ρ).1).mp (a ρ).2 ρ
  have hc1 : (1 : ℤ) ≤ c ρ := by
    by_contra hlt
    have hc0 : (c ρ : ℤ) = 0 := by omega
    rw [hc0, zero_mul] at heq; omega
  nlinarith

end ToricIdentification

section ComultiplicationProp32

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The negatives $(-a_\rho, -b_\rho)$ of paired dual ray sections $a, b$ form a compatible family
of Demazure roots on the cone $\tau$. -/
theorem compatibleRootFamily_of_dualPair {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (hτ : IsToricCone i τ) {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b) :
    IsCompatibleRootFamily hi hτ (PointedCone.IsFaceOf.refl τ)
      (fun ρ => -(a ρ).1) (fun ρ => -(b ρ).1) where
  isDemazureRoot_fst ρ := by
    rw [isDemazureRoot_iff]
    refine ⟨?_, fun ρ' hne => ?_⟩
    · rw [primitiveGenerator_faceEmbedding hi hτ (PointedCone.IsFaceOf.refl τ) ρ]
      simp [ha.1 ρ]
    · have hne' : ρ' ≠ ρ := fun h => hne (by
        subst h; ext x; exact (ToricRay.mem_faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ').symm)
      simp [ha.2 ρ ρ' hne']
  isDemazureRoot_snd ρ := by
    rw [isDemazureRoot_iff]
    refine ⟨?_, fun ρ' hne => ?_⟩
    · rw [primitiveGenerator_faceEmbedding hi hτ (PointedCone.IsFaceOf.refl τ) ρ]
      simp [hb.1 ρ]
    · have hne' : ρ' ≠ ρ := fun h => hne (by
        subst h; ext x; exact (ToricRay.mem_faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ').symm)
      simp [hb.2 ρ ρ' hne']
  pairing_fst_ne ρ ρ' hne := by simp [ha.2 ρ ρ' hne]
  pairing_snd_ne ρ ρ' hne := by simp [hb.2 ρ ρ' hne]

/-- The comultiplication $K$-algebra homomorphism
$\Delta : K[S_\tau] \to K[S_\tau] \otimes_K K[S_\tau]$ corresponding to group multiplication on
$G_{\overline{\chi}}$: $\Delta(\chi^m) = \chi^m \otimes \chi^m$ ($m \in M(\tau)$) and
$\Delta(\chi^{a_\rho}) = \chi^{a_\rho} \otimes 1 + \chi^{a_\rho - b_\rho} \otimes \chi^{a_\rho}$
(Proposition 3.2). -/
noncomputable def semidirectComulAlgHom (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b) :
    ToricRing K hi τ →ₐ[K] ToricRing K hi τ ⊗[K] ToricRing K hi τ :=
  let chiDiff : ToricRay τ → dualSemigroup hi τ := fun ρ =>
    ⟨(a ρ).1 - (b ρ).1,
      conePerpLattice_mem_dualSemigroup ⟨_, alpha_sub_beta_mem_perp hτ ha hb ρ⟩⟩
  let gen : ToricRay τ → ToricRing K hi τ ⊗[K] ToricRing K hi τ := fun ρ =>
    charMonomial K (a ρ) ⊗ₜ[K] (1 : ToricRing K hi τ) +
      charMonomial K (chiDiff ρ) ⊗ₜ[K] charMonomial K (a ρ)
  AddMonoidAlgebra.lift K (ToricRing K hi τ ⊗[K] ToricRing K hi τ) (dualSemigroup hi τ)
    { toFun := fun u =>
        let u' := Multiplicative.toAdd u
        let m : dualSemigroup hi τ :=
          ⟨(perpPart ha u').1, conePerpLattice_mem_dualSemigroup (perpPart ha u')⟩
        (charMonomial K m ⊗ₜ[K] charMonomial K m) *
          ∏ ρ : ToricRay τ, gen ρ ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat
      map_one' := by
        have hp : (⟨(perpPart ha 0).1, conePerpLattice_mem_dualSemigroup (perpPart ha 0)⟩ :
            dualSemigroup hi τ) = 0 := by ext n; simp [perpPart_zero]
        change (charMonomial K ⟨(perpPart ha 0).1, _⟩ ⊗ₜ[K] charMonomial K ⟨(perpPart ha 0).1, _⟩) *
            ∏ ρ : ToricRay τ, gen ρ ^ ((0 : N →+ ℤ) (primitiveGenerator hi hτ ρ)).toNat = 1
        rw [hp, charMonomial_zero]; simp [Algebra.TensorProduct.one_def]
      map_mul' := fun u v => by
        let u' := Multiplicative.toAdd u
        let v' := Multiplicative.toAdd v
        let mu : dualSemigroup hi τ :=
          ⟨(perpPart ha u').1, conePerpLattice_mem_dualSemigroup (perpPart ha u')⟩
        let mv : dualSemigroup hi τ :=
          ⟨(perpPart ha v').1, conePerpLattice_mem_dualSemigroup (perpPart ha v')⟩
        let muv : dualSemigroup hi τ :=
          ⟨(perpPart ha (u' + v')).1, conePerpLattice_mem_dualSemigroup (perpPart ha (u' + v'))⟩
        have hmuv : muv = mu + mv := by ext n; simp [muv, mu, mv, perpPart_add]
        have hpart :
            (charMonomial K muv ⊗ₜ[K] charMonomial K muv) =
              (charMonomial K mu ⊗ₜ[K] charMonomial K mu) *
              (charMonomial K mv ⊗ₜ[K] charMonomial K mv) := by
          rw [hmuv, charMonomial_add, Algebra.TensorProduct.tmul_mul_tmul]
        have hprod :
            (∏ ρ : ToricRay τ, gen ρ ^ ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat) =
              (∏ ρ : ToricRay τ, gen ρ ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat) *
              (∏ ρ : ToricRay τ, gen ρ ^ (v'.1 (primitiveGenerator hi hτ ρ)).toNat) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ρ _ => by rw [toNat_pairing_add hτ u' v' ρ, pow_add]
        change (charMonomial K ⟨(perpPart ha (Multiplicative.toAdd (u * v))).1, _⟩ ⊗ₜ[K]
            charMonomial K ⟨(perpPart ha (Multiplicative.toAdd (u * v))).1, _⟩) *
            (∏ ρ : ToricRay τ,
              gen ρ ^ ((Multiplicative.toAdd (u * v)).1 (primitiveGenerator hi hτ ρ)).toNat) =
          ((charMonomial K mu ⊗ₜ[K] charMonomial K mu) *
            ∏ ρ : ToricRay τ, gen ρ ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat) *
          ((charMonomial K mv ⊗ₜ[K] charMonomial K mv) *
            ∏ ρ : ToricRay τ, gen ρ ^ (v'.1 (primitiveGenerator hi hτ ρ)).toNat)
        rw [toAdd_mul]
        change (charMonomial K muv ⊗ₜ[K] charMonomial K muv) *
            (∏ ρ : ToricRay τ, gen ρ ^ ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat) = _
        rw [hpart, hprod]; ring }

theorem semidirectComulAlgHom_charMonomial {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (u : dualSemigroup hi τ) :
    semidirectComulAlgHom K hτ ha hb (charMonomial K u) =
      (charMonomial K ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩ ⊗ₜ[K]
        charMonomial K ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩) *
        ∏ ρ : ToricRay τ,
          (charMonomial K (a ρ) ⊗ₜ[K] (1 : ToricRing K hi τ) +
            charMonomial K ⟨(a ρ).1 - (b ρ).1,
                conePerpLattice_mem_dualSemigroup ⟨_, alpha_sub_beta_mem_perp hτ ha hb ρ⟩⟩ ⊗ₜ[K]
              charMonomial K (a ρ)) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat := by
  simp [semidirectComulAlgHom, charMonomial_def]

theorem semidirectComulAlgHom_mem_perp {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (m : conePerpLattice hi hτ) :
    semidirectComulAlgHom K hτ ha hb
        (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) =
      charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩ ⊗ₜ[K]
        charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩ := by
  rw [semidirectComulAlgHom_charMonomial, perpPart_of_mem_perp]
  have hprod :
      (∏ ρ : ToricRay τ,
        (charMonomial K (a ρ) ⊗ₜ[K] (1 : ToricRing K hi τ) +
          charMonomial K ⟨(a ρ).1 - (b ρ).1,
              conePerpLattice_mem_dualSemigroup ⟨_, alpha_sub_beta_mem_perp hτ ha hb ρ⟩⟩ ⊗ₜ[K]
            charMonomial K (a ρ)) ^ (m.1 (primitiveGenerator hi hτ ρ)).toNat) = 1 :=
    Finset.prod_eq_one fun ρ _ => by rw [m.2 ρ]; simp
  rw [hprod, mul_one]

theorem semidirectComulAlgHom_section {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b) (ρ : ToricRay τ) :
    semidirectComulAlgHom K hτ ha hb (charMonomial K (a ρ)) =
      charMonomial K (a ρ) ⊗ₜ[K] (1 : ToricRing K hi τ) +
        charMonomial K ⟨(a ρ).1 - (b ρ).1,
            conePerpLattice_mem_dualSemigroup ⟨_, alpha_sub_beta_mem_perp hτ ha hb ρ⟩⟩ ⊗ₜ[K]
          charMonomial K (a ρ) := by
  classical
  rw [semidirectComulAlgHom_charMonomial]
  have h0 : (⟨(perpPart ha (a ρ)).1, conePerpLattice_mem_dualSemigroup (perpPart ha (a ρ))⟩ :
      dualSemigroup hi τ) = 0 := by ext n; simp [perpPart_section]
  rw [h0, charMonomial_zero, ← Algebra.TensorProduct.one_def, one_mul, Finset.prod_eq_single ρ]
  · simp [ha.1 ρ]
  · intro ρ' _ hne; simp [ha.2 ρ ρ' hne]
  · intro hmem; exact absurd (Finset.mem_univ ρ) hmem

/-- `semidirectComulAlgHom` is the comultiplication dual to group multiplication in
`SemidirectGroup` under `regularToricPointEquivSemidirect` (Section 3.3). -/
theorem semidirectComulAlgHom_corresponds_to_mul {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    [Fintype (ToricRay τ)] {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (x y : ToricPoint K hi τ) :
    let χ : ToricRay τ → conePerpLattice hi hτ := fun r =>
      ⟨(a r).1 - (b r).1, alpha_sub_beta_mem_perp hτ ha hb r⟩
    (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)).comp
        (semidirectComulAlgHom K hτ ha hb) =
      (regularToricPointEquivSemidirect hτ ha χ).symm
        (regularToricPointEquivSemidirect hτ ha χ x *
          regularToricPointEquivSemidirect hτ ha χ y) := by
  intro χ
  apply toricRing_algHom_ext
  intro u
  rw [AlgHom.comp_apply, semidirectComulAlgHom_charMonomial,
    regularToricPointEquivSemidirect_symm_charMonomial, map_mul,
    Algebra.TensorProduct.lift_tmul, map_prod]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun ρ _ => ?_)
  rw [map_pow, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]
  rfl

private theorem prod_tmul_finset {K A B α : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (s : Finset α) (f : α → A) (g : α → B) :
    ∏ x ∈ s, (f x ⊗ₜ[K] g x) = (∏ x ∈ s, f x) ⊗ₜ[K] (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, ih,
      Algebra.TensorProduct.tmul_mul_tmul]

private theorem prod_smul_finset {K R α : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
    (s : Finset α) (c : α → K) (f : α → R) :
    ∏ x ∈ s, (c x • f x) = (∏ x ∈ s, c x) • ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, ih,
      smul_mul_smul_comm]

/-- **Proposition 3.2**: on every character monomial $\chi^u$
($u \in S_\tau$), the comultiplication of $G_{\overline{\chi}}$ equals the explicit binomial
expansion `rootComulLinear` over `rootIndexBox`:
$\Delta(\chi^u) = \sum_{\overline{c}} \binom{\langle \overline{p}, u \rangle}{\overline{c}}
\chi^{u - \sum_\rho c_\rho b_\rho} \otimes \chi^{u - \sum_\rho (\langle p_\rho, u \rangle - c_\rho)
a_\rho}$. -/
theorem prop_3_2_comult {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (u : dualSemigroup hi τ) :
    semidirectComulAlgHom K hτ ha hb (charMonomial K u) =
      rootComulLinear K (compatibleRootFamily_of_dualPair hτ ha hb) (charMonomial K u) := by
  classical
  let hcomp := compatibleRootFamily_of_dualPair hτ ha hb
  rw [semidirectComulAlgHom_charMonomial, rootComulLinear_charMonomial]
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi hτ ρ)).toNat
  let chiDiff : ToricRay τ → dualSemigroup hi τ := fun ρ =>
    ⟨(a ρ).1 - (b ρ).1,
      conePerpLattice_mem_dualSemigroup ⟨_, alpha_sub_beta_mem_perp hτ ha hb ρ⟩⟩
  have hfactor : ∀ ρ : ToricRay τ,
      (charMonomial K (a ρ) ⊗ₜ[K] (1 : ToricRing K hi τ) +
        charMonomial K (chiDiff ρ) ⊗ₜ[K] charMonomial K (a ρ)) ^ d ρ =
      ∑ c ∈ Finset.range (d ρ + 1),
        (Nat.choose (d ρ) c : K) •
          ((charMonomial K (chiDiff ρ) ^ c * charMonomial K (a ρ) ^ (d ρ - c)) ⊗ₜ[K]
            (charMonomial K (a ρ) ^ c)) := by
    intro ρ
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K]
  have hrew :
      (∏ ρ : ToricRay τ,
        (charMonomial K (a ρ) ⊗ₜ[K] (1 : ToricRing K hi τ) +
          charMonomial K (chiDiff ρ) ⊗ₜ[K] charMonomial K (a ρ)) ^
            (u.1 (primitiveGenerator hi hτ ρ)).toNat) =
      ∑ c ∈ Fintype.piFinset fun ρ => Finset.range (d ρ + 1),
        ∏ ρ : ToricRay τ,
          (Nat.choose (d ρ) (c ρ) : K) •
            ((charMonomial K (chiDiff ρ) ^ c ρ * charMonomial K (a ρ) ^ (d ρ - c ρ)) ⊗ₜ[K]
              (charMonomial K (a ρ) ^ c ρ)) := by
    trans ∏ ρ : ToricRay τ, ∑ c ∈ Finset.range (d ρ + 1),
        (Nat.choose (d ρ) c : K) •
          ((charMonomial K (chiDiff ρ) ^ c * charMonomial K (a ρ) ^ (d ρ - c)) ⊗ₜ[K]
            (charMonomial K (a ρ) ^ c))
    · exact Finset.prod_congr rfl fun ρ _ => hfactor ρ
    · exact Finset.prod_univ_sum (t := fun ρ => Finset.range (d ρ + 1))
        (fun ρ c => (Nat.choose (d ρ) c : K) •
          ((charMonomial K (chiDiff ρ) ^ c * charMonomial K (a ρ) ^ (d ρ - c)) ⊗ₜ[K]
            (charMonomial K (a ρ) ^ c)))
  rw [hrew, Finset.mul_sum]
  have hbox : (Fintype.piFinset fun ρ => Finset.range (d ρ + 1)) =
      rootIndexBox hi hτ (PointedCone.IsFaceOf.refl τ) u := by
    ext c
    simp [mem_rootIndexBox_iff, d]
  rw [hbox]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcle : ∀ ρ : ToricRay τ, c ρ ≤ d ρ := fun ρ => mem_rootIndexBox_iff.mp hc ρ
  rw [prod_smul_finset, prod_tmul_finset, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
  have hcoeff :
      (∏ ρ : ToricRay τ, (Nat.choose (d ρ) (c ρ) : K)) =
        (rootBinomCoeff hi hτ (PointedCone.IsFaceOf.refl τ) u c : K) := by
    rw [rootBinomCoeff_def]
    simp [d]
  rw [hcoeff]
  congr 1
  have hleft :
      charMonomial K ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩ *
        (∏ ρ : ToricRay τ,
          (charMonomial K (chiDiff ρ) ^ c ρ * charMonomial K (a ρ) ^ (d ρ - c ρ))) =
      charMonomial K (rootShiftSnd hcomp u c) := by
    have hprod_eq :
        (∏ ρ : ToricRay τ,
          (charMonomial K (chiDiff ρ) ^ c ρ * charMonomial K (a ρ) ^ (d ρ - c ρ))) =
        charMonomial K (∑ ρ : ToricRay τ, (c ρ • chiDiff ρ + (d ρ - c ρ) • a ρ)) := by
      rw [charMonomial_finset_sum]
      refine Finset.prod_congr rfl fun ρ _ => by
        rw [charMonomial_add, charMonomial_nsmul, charMonomial_nsmul]
    rw [hprod_eq, ← charMonomial_add]
    congr 1; ext n
    rw [rootShiftSnd_coe hcomp hc]
    have hcoe :
        ((∑ ρ : ToricRay τ, (c ρ • chiDiff ρ + (d ρ - c ρ) • a ρ) : dualSemigroup hi τ) :
          N →+ ℤ) =
        ∑ ρ : ToricRay τ, (c ρ • (chiDiff ρ).1 + (d ρ - c ρ) • (a ρ).1) :=
      map_sum (dualSemigroup hi τ).subtype _ _
    change (u.1 - ∑ ρ : ToricRay τ, d ρ • (a ρ).1) n +
        ((∑ ρ : ToricRay τ, (c ρ • chiDiff ρ + (d ρ - c ρ) • a ρ) : dualSemigroup hi τ) :
          N →+ ℤ) n =
      (u.1 + ∑ ρ : ToricRay τ, c ρ • -(b ρ).1) n
    have eval_sum : ∀ f : ToricRay τ → (N →+ ℤ), (∑ ρ : ToricRay τ, f ρ) n = ∑ ρ, f ρ n :=
      fun f => map_sum (AddMonoidHom.eval n) f Finset.univ
    rw [hcoe, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, eval_sum, eval_sum, eval_sum]
    have hdiff :
        (∑ ρ : ToricRay τ, (c ρ • (chiDiff ρ).1 + (d ρ - c ρ) • (a ρ).1) n) -
          (∑ ρ : ToricRay τ, (d ρ • (a ρ).1) n) =
        ∑ ρ : ToricRay τ, (c ρ • -(b ρ).1) n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hcd : ((d ρ - c ρ : ℕ) : ℤ) = (d ρ : ℤ) - (c ρ : ℤ) := Nat.cast_sub (hcle ρ)
      simp only [chiDiff, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.neg_apply, nsmul_eq_mul, hcd]
      ring
    linarith
  have hright :
      charMonomial K ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩ *
        (∏ ρ : ToricRay τ, charMonomial K (a ρ) ^ c ρ) =
      charMonomial K (rootShiftFstCompl hcomp u c) := by
    have hprod_eq :
        (∏ ρ : ToricRay τ, charMonomial K (a ρ) ^ c ρ) =
          charMonomial K (∑ ρ : ToricRay τ, c ρ • a ρ) := by
      rw [charMonomial_finset_sum]
      refine Finset.prod_congr rfl fun ρ _ => by rw [charMonomial_nsmul]
    rw [hprod_eq, ← charMonomial_add]
    congr 1; ext n
    rw [rootShiftFstCompl_coe hcomp hc]
    have hcoe :
        ((∑ ρ : ToricRay τ, c ρ • a ρ : dualSemigroup hi τ) : N →+ ℤ) =
          ∑ ρ : ToricRay τ, c ρ • (a ρ).1 :=
      map_sum (dualSemigroup hi τ).subtype _ _
    change (u.1 - ∑ ρ : ToricRay τ, d ρ • (a ρ).1) n +
        ((∑ ρ : ToricRay τ, c ρ • a ρ : dualSemigroup hi τ) : N →+ ℤ) n =
      (u.1 + ∑ ρ : ToricRay τ, (d ρ - c ρ) • -(a ρ).1) n
    have eval_sum : ∀ f : ToricRay τ → (N →+ ℤ), (∑ ρ : ToricRay τ, f ρ) n = ∑ ρ, f ρ n :=
      fun f => map_sum (AddMonoidHom.eval n) f Finset.univ
    rw [hcoe, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, eval_sum, eval_sum, eval_sum]
    have hdiff :
        (∑ ρ : ToricRay τ, (c ρ • (a ρ).1) n) - (∑ ρ : ToricRay τ, (d ρ • (a ρ).1) n) =
          ∑ ρ : ToricRay τ, ((d ρ - c ρ) • -(a ρ).1) n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hcd : ((d ρ - c ρ : ℕ) : ℤ) = (d ρ : ℤ) - (c ρ : ℤ) := Nat.cast_sub (hcle ρ)
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.neg_apply, nsmul_eq_mul, hcd]
      ring
    linarith
  rw [hleft, hright]

/-- **Proposition 3.2 in Laurent-ring factored form** (Eq. `\eqref{1l:comu}`): in
$K[M] \otimes_K K[M]$, the comultiplication takes the factored form
$\Delta(\chi^u) = (\chi^u \otimes \chi^u) \prod_\rho (1 \otimes \chi^{-a_\rho} +
\chi^{-b_\rho} \otimes 1)^{\langle p_\rho, u \rangle}$. -/
theorem prop_3_2_comult_laurent {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (u : dualSemigroup hi τ) :
    let incl : ToricRing K hi τ →ₐ[K] AddMonoidAlgebra K (N →+ ℤ) :=
      AddMonoidAlgebra.mapDomainAlgHom K K (dualSemigroup hi τ).subtype
    Algebra.TensorProduct.map incl incl (semidirectComulAlgHom K hτ ha hb (charMonomial K u)) =
      (AddMonoidAlgebra.single u.1 (1 : K) ⊗ₜ[K] AddMonoidAlgebra.single u.1 (1 : K)) *
        ∏ ρ : ToricRay τ,
          ((1 : AddMonoidAlgebra K (N →+ ℤ)) ⊗ₜ[K] AddMonoidAlgebra.single (-(a ρ).1) (1 : K) +
            AddMonoidAlgebra.single (-(b ρ).1) (1 : K) ⊗ₜ[K] (1 : AddMonoidAlgebra K (N →+ ℤ))) ^
            (u.1 (primitiveGenerator hi hτ ρ)).toNat := by
  intro incl
  have hincl : ∀ w : dualSemigroup hi τ,
      incl (charMonomial K w) = AddMonoidAlgebra.single w.1 (1 : K) := fun w => by
    simp [incl, charMonomial_def]
  have hdecomp :
      AddMonoidAlgebra.single u.1 (1 : K) ⊗ₜ[K] AddMonoidAlgebra.single u.1 (1 : K) =
        (AddMonoidAlgebra.single (perpPart ha u).1 (1 : K) ⊗ₜ[K]
          AddMonoidAlgebra.single (perpPart ha u).1 (1 : K)) *
        ∏ ρ : ToricRay τ,
          (AddMonoidAlgebra.single (a ρ).1 (1 : K) ⊗ₜ[K] AddMonoidAlgebra.single (a ρ).1 (1 : K)) ^
            (u.1 (primitiveGenerator hi hτ ρ)).toNat := by
    have hpow : ∀ ρ : ToricRay τ,
        (AddMonoidAlgebra.single (a ρ).1 (1 : K) ⊗ₜ[K]
            AddMonoidAlgebra.single (a ρ).1 (1 : K)) ^
            (u.1 (primitiveGenerator hi hτ ρ)).toNat =
          ((AddMonoidAlgebra.single (a ρ).1 (1 : K)) ^
            (u.1 (primitiveGenerator hi hτ ρ)).toNat) ⊗ₜ[K]
          ((AddMonoidAlgebra.single (a ρ).1 (1 : K)) ^
            (u.1 (primitiveGenerator hi hτ ρ)).toNat) :=
      fun ρ => Algebra.TensorProduct.tmul_pow _ _ _
    simp_rw [hpow]
    rw [prod_tmul_finset]
    have hprod_single :
        (∏ ρ : ToricRay τ,
          (AddMonoidAlgebra.single (a ρ).1 (1 : K)) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat) =
        incl (charMonomial K
          (∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ)) := by
      rw [charMonomial_finset_sum, map_prod]
      refine Finset.prod_congr rfl fun ρ _ => by rw [charMonomial_nsmul, map_pow, hincl]
    rw [hprod_single,
      ← hincl ⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩,
      Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← charMonomial_add,
      ← dualSemigroup_decompose ha u, hincl]
  rw [semidirectComulAlgHom_charMonomial, map_mul, Algebra.TensorProduct.map_tmul, hincl,
    map_prod, hdecomp, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun ρ _ => ?_)
  rw [map_pow, ← mul_pow]
  refine congrArg (· ^ _) ?_
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, hincl, hincl,
    map_one, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    add_neg_cancel, mul_one, ← sub_eq_add_neg]
  simp [AddMonoidAlgebra.one_def]

end ComultiplicationProp32

end Papers.arxiv_2510_16638
