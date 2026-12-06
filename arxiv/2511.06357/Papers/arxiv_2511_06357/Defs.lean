module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import Mathlib.Analysis.Matrix.Normed

/-!
# Special Banach–Malcev Algebras and Bounded Adjoint Operators

Formalization of the algebraic and normed Malcev framework of Section 2
of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of
Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

1. **Malcev identity forms**: equivalence between `MalcevRing.malcev_jacobi`
   (`J(x, y, ⁅x, z⁆) = ⁅J(x, y, z), x⁆`) and Sagle's four-term expansion
   `⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, x⁆, y⁆`, plus explicit
   counterexamples on `AltMalcev (Matrix (Fin 2) (Fin 2) ℝ)` and `AltMalcev (TauCeti.Octonion ℝ)`
   to the transposed display `⁅⁅⁅z, x⁆, y⁆, x⁆` in `main.tex:139`.
2. **Speciality and normed Malcev algebras**: the speciality predicate `IsSpecialMalcev` via
   injective `MalcevHom` embeddings into `AltMalcev A`, diamond-free `NormedMalcevRing` /
   `NormedMalcevAlgebra` classes, bounded adjoint operators `malcevAdCLM` with `‖ad_x‖ ≤ B * ‖x‖`,
   and the Catalan Baker–Campbell–Hausdorff convergence radius `bchRadius K B = 1 / (4 * K * B)`.

## Main declarations

- `Papers.arxiv_2511_06357.malcev_jacobi_iff_four_term`,
  `Papers.arxiv_2511_06357.malcev_four_term`
- `Papers.arxiv_2511_06357.not_transposed_malcev_display_matrix`,
  `Papers.arxiv_2511_06357.not_transposed_malcev_display_octonion`
- `Papers.arxiv_2511_06357.IsSpecialMalcev`,
  `Papers.arxiv_2511_06357.isSpecialMalcev_altMalcev`,
  `Papers.arxiv_2511_06357.IsSpecialMalcev.of_injective`
- `Papers.arxiv_2511_06357.NormedMalcevRing`,
  `Papers.arxiv_2511_06357.NormedMalcevAlgebra`,
  `Papers.arxiv_2511_06357.malcevAdCLM`,
  `Papers.arxiv_2511_06357.norm_malcevAdCLM_le`,
  `Papers.arxiv_2511_06357.bchRadius`

## Source correspondence

- `main.tex` (`arXiv:2511.06357v1`), Section 2
  (`main.tex:134–153, 185–200`): Malcev algebra identity, speciality embedding
  into an alternative algebra, bounded adjoint estimate `‖ad_x‖ ≤ B ‖x‖`, and Catalan BCH radius
  `ρ = 1 / (4 K B)`.

## Formalization Notes

- In `main.tex:139`, the third right-hand term of the displayed Malcev identity is printed as
  `[[[z, x], y], x]` instead of `[[[z, x], x], y]`; the printed sum equals `[J(x, y, z), x]` and
  vanishes on every Lie algebra, failing on `AltMalcev (Matrix (Fin 2) (Fin 2) ℝ)` and
  `AltMalcev (TauCeti.Octonion ℝ)`.
-/

public noncomputable section

namespace Papers.arxiv_2511_06357

universe u v w

/-! ### 1. Four-term Malcev identity and `main.tex:139` counterexamples -/

section MalcevIdentity

/-- Equivalence between the Jacobian form `J(x, y, ⁅x, z⁆) = ⁅J(x, y, z), x⁆` and Sagle's
four-term expansion `⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, x⁆, y⁆`
in any additive group equipped with a bi-additive diagonal-zero bracket. -/
theorem malcev_jacobi_iff_four_term {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) (x y z : M) :
    malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ ↔
      ⁅⁅x, y⁆, ⁅x, z⁆⁆ =
        ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, x⁆, y⁆ := by
  have hskew : ∀ a b : M, ⁅a, b⁆ = -⁅b, a⁆ := fun a b ↦ by
    refine eq_neg_of_add_eq_zero_left ?_
    have h0 : ⁅a, a⁆ = 0 := hself a
    have h1 : ⁅b, b⁆ = 0 := hself b
    have h := hself (a + b)
    rw [haddL, haddR, haddR, h0, h1, zero_add, add_zero] at h
    exact h
  have hnegL : ∀ a b : M, ⁅-a, b⁆ = -⁅a, b⁆ := fun a b ↦ by
    refine eq_neg_of_add_eq_zero_left ?_
    have h0 : ⁅(0 : M), b⁆ = 0 := add_left_cancel (by rw [← haddL 0 0 b, zero_add, add_zero])
    rw [← haddL (-a) a b, neg_add_cancel, h0]
  have hyxz : ⁅y, ⁅x, z⁆⁆ = ⁅⁅z, x⁆, y⁆ := by
    rw [hskew y ⁅x, z⁆, hskew x z, hnegL, neg_neg]
  have hxzx : ⁅⁅⁅x, z⁆, x⁆, y⁆ = -⁅⁅⁅z, x⁆, x⁆, y⁆ := by
    rw [hskew x z, hnegL, hnegL]
  rw [malcevJacobian_apply, malcevJacobian_apply, haddL, haddL, hyxz, hxzx]
  rw [← sub_eq_zero, ← sub_eq_zero (a := ⁅⁅x, y⁆, ⁅x, z⁆⁆)]
  have heq : ⁅⁅x, y⁆, ⁅x, z⁆⁆ + ⁅⁅⁅z, x⁆, y⁆, x⁆ + -⁅⁅⁅z, x⁆, x⁆, y⁆ -
      (⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, y⁆, x⁆) =
      ⁅⁅x, y⁆, ⁅x, z⁆⁆ - (⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, x⁆, y⁆) := by
    abel
  rw [heq]

/-- Every `MalcevRing` satisfies Sagle's four-term Malcev identity
`⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, x⁆, y⁆`. -/
theorem malcev_four_term {M : Type*} [MalcevRing M] (x y z : M) :
    ⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, x⁆, y⁆ :=
  (malcev_jacobi_iff_four_term MalcevRing.add_lie MalcevRing.lie_add MalcevRing.lie_self x y z).mp
    (MalcevRing.malcev_jacobi_eq x y z)

/-- Counterexample in the associative (hence alternative) matrix commutator algebra
`AltMalcev (Matrix (Fin 2) (Fin 2) ℝ)` refuting the transposed display
`⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, y⁆, x⁆` in `main.tex:139`. -/
theorem not_transposed_malcev_display_matrix :
    ¬ ∀ x y z : AltMalcev (Matrix (Fin 2) (Fin 2) ℝ),
      ⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, y⁆, x⁆ := by
  intro hall
  let x : AltMalcev (Matrix (Fin 2) (Fin 2) ℝ) :=
    AltMalcev.of (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0)
  let y : AltMalcev (Matrix (Fin 2) (Fin 2) ℝ) :=
    AltMalcev.of (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0)
  let z : AltMalcev (Matrix (Fin 2) (Fin 2) ℝ) :=
    AltMalcev.of (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0)
  have h := congrArg (fun m : AltMalcev (Matrix (Fin 2) (Fin 2) ℝ) ↦ AltMalcev.toRing m 0 0)
    (hall x y z)
  simp [x, y, z, Matrix.mul_apply, Fin.sum_univ_two] at h

/-- Counterexample in Zorn's split-octonion commutator Malcev algebra
`AltMalcev (TauCeti.Octonion ℝ)` refuting the transposed display in `main.tex:139`. -/
theorem not_transposed_malcev_display_octonion :
    ¬ ∀ x y z : AltMalcev (TauCeti.Octonion ℝ),
      ⁅⁅x, y⁆, ⁅x, z⁆⁆ = ⁅⁅⁅x, y⁆, z⁆, x⁆ + ⁅⁅⁅y, z⁆, x⁆, x⁆ + ⁅⁅⁅z, x⁆, y⁆, x⁆ := by
  intro hall
  let x : AltMalcev (TauCeti.Octonion ℝ) := AltMalcev.of ⟨1, -1, 0, 0⟩
  let y : AltMalcev (TauCeti.Octonion ℝ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  let z : AltMalcev (TauCeti.Octonion ℝ) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
  have h := congrArg (fun m ↦ (AltMalcev.toRing m).a) (hall x y z)
  simp [x, y, z, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_v,
    TauCeti.Octonion.mul_w, Matrix.dotProduct_cons, Matrix.dotProduct_of_isEmpty] at h
  norm_num at h

end MalcevIdentity

/-! ### 2. Special Malcev algebras, normed Malcev algebras, and bounded adjoint operators -/

section SpecialAndAdjoint

private instance instNonUnitalNonAssocRingULift {A : Type v} [NonUnitalNonAssocRing A] :
    NonUnitalNonAssocRing (ULift.{u} A) where
  zero := ⟨0⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  mul a b := ⟨a.down * b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul n a := ⟨n • a.down⟩
  add_assoc a b c := ULift.ext (add_assoc a.down b.down c.down)
  zero_add a := ULift.ext (zero_add a.down)
  add_zero a := ULift.ext (add_zero a.down)
  nsmul_zero a := ULift.ext (zero_nsmul a.down)
  nsmul_succ n a := ULift.ext (succ_nsmul a.down n)
  zsmul_zero' a := ULift.ext (zero_zsmul a.down)
  zsmul_succ' n a := ULift.ext (SubNegMonoid.zsmul_succ' n a.down)
  zsmul_neg' n a := ULift.ext (SubNegMonoid.zsmul_neg' n a.down)
  neg_add_cancel a := ULift.ext (neg_add_cancel a.down)
  add_comm a b := ULift.ext (add_comm a.down b.down)
  sub_eq_add_neg a b := ULift.ext (sub_eq_add_neg a.down b.down)
  left_distrib a b c := ULift.ext (left_distrib a.down b.down c.down)
  right_distrib a b c := ULift.ext (right_distrib a.down b.down c.down)
  zero_mul a := ULift.ext (zero_mul a.down)
  mul_zero a := ULift.ext (mul_zero a.down)

private instance instIsAlternativeULift {A : Type v} [NonUnitalNonAssocRing A] [IsAlternative A] :
    IsAlternative (ULift.{u} A) where
  left_alt a b := ULift.ext (IsLeftAlternative.left_alt a.down b.down)
  right_alt a b := ULift.ext (IsRightAlternative.right_alt a.down b.down)

private instance instModuleULift {R : Type w} {A : Type v} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] : Module R (ULift.{u} A) where
  smul r a := ⟨r • a.down⟩
  one_smul a := ULift.ext (one_smul R a.down)
  mul_smul r s a := ULift.ext (mul_smul r s a.down)
  smul_zero r := ULift.ext (smul_zero r)
  smul_add r a b := ULift.ext (smul_add r a.down b.down)
  add_smul r s a := ULift.ext (add_smul r s a.down)
  zero_smul a := ULift.ext (zero_smul R a.down)

private instance instIsScalarTowerULift {R : Type w} {A : Type v} [Semiring R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] :
    IsScalarTower R (ULift.{u} A) (ULift.{u} A) where
  smul_assoc r a b := ULift.ext (smul_assoc r a.down b.down)

private instance instSMulCommClassULift {R : Type w} {A : Type v} [Semiring R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] :
    SMulCommClass R (ULift.{u} A) (ULift.{u} A) where
  smul_comm r a b := ULift.ext (smul_comm r a.down b.down)

/-- A Malcev `R`-algebra `M` is *special* (`main.tex:144–153`, `185–193`) if it embeds via an
injective `MalcevHom` into the commutator Malcev algebra `AltMalcev A` of a non-unital alternative
`R`-algebra `A`. -/
@[nolint defsWithUnderscore]
def IsSpecialMalcev (R : Type u) (M : Type v) [CommRing R] [MalcevRing M] [MalcevAlgebra R M] :
    Prop :=
  ∃ (A : Type (max u v)) (_ : NonUnitalNonAssocRing A) (_ : IsAlternative A) (_ : Module R A)
    (_ : IsScalarTower R A A) (_ : SMulCommClass R A A) (ι : MalcevHom R M (AltMalcev A)),
    Function.Injective ι

/-- Definitional unfolding of `IsSpecialMalcev`. -/
theorem isSpecialMalcev_def (R : Type u) (M : Type v) [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] :
    IsSpecialMalcev R M =
      ∃ (A : Type (max u v)) (_ : NonUnitalNonAssocRing A) (_ : IsAlternative A) (_ : Module R A)
        (_ : IsScalarTower R A A) (_ : SMulCommClass R A A) (ι : MalcevHom R M (AltMalcev A)),
        Function.Injective ι := by rfl

/-- Characterization of `IsSpecialMalcev R M`. -/
@[simp, grind =]
theorem isSpecialMalcev_iff {R : Type u} {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] :
    IsSpecialMalcev R M ↔
      ∃ (A : Type (max u v)) (_ : NonUnitalNonAssocRing A) (_ : IsAlternative A) (_ : Module R A)
        (_ : IsScalarTower R A A) (_ : SMulCommClass R A A) (ι : MalcevHom R M (AltMalcev A)),
        Function.Injective ι := by rfl

/-- Construct `IsSpecialMalcev R M` from an injective `MalcevHom` into `AltMalcev A` for an
alternative `R`-algebra `A` in the same universe as `M`. -/
theorem IsSpecialMalcev.of_altMalcevEmbedding {R : Type u} {M A : Type v} [CommRing R]
    [MalcevRing M] [MalcevAlgebra R M] [NonUnitalNonAssocRing A] [IsAlternative A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (ι : MalcevHom R M (AltMalcev A))
    (hι : Function.Injective ι) : IsSpecialMalcev R M := by
  let liftHom : MalcevHom R (AltMalcev A) (AltMalcev (ULift.{u} A)) :=
    { toFun := fun x ↦ AltMalcev.of (ULift.up (AltMalcev.toRing x))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun _ _ ↦ rfl }
  have hlift : Function.Injective liftHom := fun x y h ↦ by
    apply_fun (fun z ↦ (AltMalcev.toRing z).down) at h
    exact h
  exact ⟨ULift.{u} A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    liftHom.comp ι, hlift.comp hι⟩

/-- The commutator Malcev algebra `AltMalcev A` of any non-unital alternative `R`-algebra `A` is
special. -/
theorem isSpecialMalcev_altMalcev (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalNonAssocRing A] [IsAlternative A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] : IsSpecialMalcev R (AltMalcev A) :=
  IsSpecialMalcev.of_altMalcevEmbedding MalcevHom.id Function.injective_id

/-- Any Malcev algebra admitting an injective `MalcevHom` into a special Malcev algebra in the same
universe is itself special. -/
theorem IsSpecialMalcev.of_injective {R : Type u} {M N : Type v} [CommRing R]
    [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N]
    (f : MalcevHom R M N) (hf : Function.Injective f) (hN : IsSpecialMalcev R N) :
    IsSpecialMalcev R M := by
  rw [isSpecialMalcev_iff] at hN ⊢
  rcases hN with ⟨A, hRing, hAlt, hMod, hTower, hComm, ι, hι⟩
  exact ⟨A, hRing, hAlt, hMod, hTower, hComm, ι.comp f, hι.comp hf⟩

/-- Diamond-free normed Malcev ring combining `NormedAddCommGroup` and `MalcevRing` over the same
underlying `AddCommGroup` (`main.tex:141`). -/
class NormedMalcevRing (𝔤 : Type*) extends NormedAddCommGroup 𝔤, MalcevRing 𝔤

attribute [nolint defsWithUnderscore] NormedMalcevRing.toMalcevRing

/-- Diamond-free normed Malcev `𝕜`-algebra combining `NormedSpace 𝕜 𝔤` and `MalcevAlgebra 𝕜 𝔤`
over the same underlying `Module 𝕜 𝔤` (`main.tex:141`). -/
class NormedMalcevAlgebra (𝕜 : Type*) [NormedField 𝕜] (𝔤 : Type*) [NormedMalcevRing 𝔤]
    extends NormedSpace 𝕜 𝔤, MalcevAlgebra 𝕜 𝔤

attribute [nolint defsWithUnderscore] NormedMalcevAlgebra.toMalcevAlgebra

/-- Any normed non-unital alternative ring `A` equips `AltMalcev A` with a canonical
`NormedMalcevRing` structure. -/
@[nolint defsWithUnderscore]
instance instNormedMalcevRingAltMalcev (A : Type*) [NonUnitalNormedRing A] [IsAlternative A] :
    NormedMalcevRing (AltMalcev A) :=
  @NormedMalcevRing.mk (AltMalcev A) (inferInstanceAs (NormedAddCommGroup A))
    AltMalcev.instBracket MalcevRing.add_lie MalcevRing.lie_add MalcevRing.lie_self
    MalcevRing.malcev_jacobi_eq

/-- Norm of `AltMalcev.of a` equals `‖a‖`. -/
@[simp]
theorem norm_altMalcev_of {A : Type*} [NonUnitalNormedRing A] [IsAlternative A] (a : A) :
    ‖AltMalcev.of a‖ = ‖a‖ := by rfl

/-- Norm of `AltMalcev.toRing x` equals `‖x‖`. -/
@[simp]
theorem norm_altMalcev_toRing {A : Type*} [NonUnitalNormedRing A] [IsAlternative A]
    (x : AltMalcev A) : ‖AltMalcev.toRing x‖ = ‖x‖ := by rfl

/-- Any normed non-unital alternative `𝕜`-algebra `A` equips `AltMalcev A` with a canonical
`NormedMalcevAlgebra 𝕜` structure. -/
@[nolint defsWithUnderscore]
instance instNormedMalcevAlgebraAltMalcev (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A]
    [IsAlternative A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    NormedMalcevAlgebra 𝕜 (AltMalcev A) :=
  @NormedMalcevAlgebra.mk 𝕜 _ (AltMalcev A) _ (inferInstanceAs (NormedSpace 𝕜 A))
    MalcevAlgebra.smul_lie MalcevAlgebra.lie_smul

/-- In any nontrivial normed space with a binary bracket satisfying `‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖`,
the continuity constant `B` is automatically nonnegative. -/
theorem bracketConst_nonneg_of_nontrivial {𝔤 : Type*} [NormedAddCommGroup 𝔤] [Bracket 𝔤 𝔤]
    [Nontrivial 𝔤] {B : ℝ} (hB : ∀ x y : 𝔤, ‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖) : 0 ≤ B := by
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝔤)
  have hxpos : 0 < ‖x‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hx)
  have h0 : 0 ≤ B * (‖x‖ * ‖x‖) := by
    calc (0 : ℝ) ≤ ‖⁅x, x⁆‖ := norm_nonneg _
      _ ≤ B * ‖x‖ * ‖x‖ := hB x x
      _ = B * (‖x‖ * ‖x‖) := mul_assoc B ‖x‖ ‖x‖
  exact nonneg_of_mul_nonneg_left h0 hxpos

/-- Continuous adjoint operator `ad_x(y) = ⁅x, y⁆` on a normed Malcev `𝕜`-algebra with bracket
continuity estimate `‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖`. -/
@[nolint defsWithUnderscore]
def malcevAdCLM (𝕜 : Type*) {𝔤 : Type*} [NormedField 𝕜] [NormedMalcevRing 𝔤]
    [NormedMalcevAlgebra 𝕜 𝔤] {B : ℝ} (hB : ∀ x y : 𝔤, ‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖)
    (x : 𝔤) : 𝔤 →L[𝕜] 𝔤 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⁅x, y⁆
      map_add' := fun y z ↦ MalcevRing.lie_add x y z
      map_smul' := fun c y ↦ MalcevAlgebra.lie_smul c x y }
    (max B 0 * ‖x‖) fun y ↦ by
      calc ‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖ := hB x y
        _ ≤ max B 0 * ‖x‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg x)) (norm_nonneg y)

/-- Evaluation formula for `malcevAdCLM`. -/
@[simp, grind =]
theorem malcevAdCLM_apply (𝕜 : Type*) {𝔤 : Type*} [NormedField 𝕜] [NormedMalcevRing 𝔤]
    [NormedMalcevAlgebra 𝕜 𝔤] {B : ℝ} (hB : ∀ x y : 𝔤, ‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖) (x y : 𝔤) :
    malcevAdCLM 𝕜 hB x y = ⁅x, y⁆ := by rfl

/-- Operator norm bound `‖ad_x‖ ≤ B * ‖x‖` (Lemma 2.2, `main.tex:200`). -/
theorem norm_malcevAdCLM_le (𝕜 : Type*) {𝔤 : Type*} [NontriviallyNormedField 𝕜]
    [NormedMalcevRing 𝔤] [NormedMalcevAlgebra 𝕜 𝔤] {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x y : 𝔤, ‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖) (x : 𝔤) :
    ‖malcevAdCLM 𝕜 hB x‖ ≤ B * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB0 (norm_nonneg x)) fun y ↦ ?_
  rw [malcevAdCLM_apply]
  exact hB x y

/-- The Catalan Baker–Campbell–Hausdorff convergence radius `ρ = 1 / (4 * K * B)`
(`main.tex:132`, `479`, `868`). -/
@[nolint defsWithUnderscore]
def bchRadius (K B : ℝ) : ℝ := 1 / (4 * K * B)

/-- Definitional unfolding of `bchRadius`. -/
theorem bchRadius_def : bchRadius = fun K B : ℝ ↦ 1 / (4 * K * B) := by rfl

/-- Evaluation formula for `bchRadius K B`. -/
@[simp, grind =]
theorem bchRadius_apply (K B : ℝ) : bchRadius K B = 1 / (4 * K * B) := by rfl

/-- Strictly positive radius `0 < bchRadius K B` when `0 < K` and `0 < B`. -/
theorem bchRadius_pos {K B : ℝ} (hK : 0 < K) (hB : 0 < B) : 0 < bchRadius K B := by
  rw [bchRadius_apply]
  positivity

/-- Antitonicity of `bchRadius K B` in the bracket constant `B > 0` (`Remark 4.5(ii)`). -/
theorem bchRadius_le_bchRadius {K B₁ B₂ : ℝ} (hK : 0 < K) (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) :
    bchRadius K B₂ ≤ bchRadius K B₁ := by
  rw [bchRadius_apply, bchRadius_apply]
  gcongr

end SpecialAndAdjoint

end Papers.arxiv_2511_06357
