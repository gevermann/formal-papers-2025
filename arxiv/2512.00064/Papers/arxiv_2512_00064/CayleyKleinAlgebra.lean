module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Witt type
   Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures", arXiv:2512.00064 (v1),
   https://arxiv.org/abs/2512.00064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Cayley-Klein Algebras, Normalized Forms, and Casimir Operators

Section 2 and Section 5 of Chakraborty (`arXiv:2512.00064v1`):
- `CKParamAlg`, `iota₁` (`iota₁_def`), `iota₂` (`iota₂_def`), `imagUnit` (`imagUnit_def`),
  `ckCoordMap`, `ckQuadForm`, `ckSphere`, `ckCurvaturePairEmb`, `card_ckCurvaturePairs`.
- `CayleyKleinLie`, `genJ`, `genP₁`, `genP₂`, `genBasis`, `liftLieHom`, `liftLieEquivRange`.
- `CKType`, `NormalizedCKLie`, `normalizeCKLieEquiv`, `assocCasimir`, `ueaCasimir`,
  `intrinsicCasimir` (`-2 κ₁ κ₂ • id`), plus Table 1 Rows 2 & 4 and Eq. 35 errata and repairs.
-/

namespace Papers.arxiv_2512_00064
universe u v
public section

/-! ### Cayley-Klein Parameter Algebra, Map $\mathcal{F}$, and Nine CK-Spheres -/

/-- Four-dimensional `ℂ`-algebra $\mathbb{C}[\iota_1, \iota_2]/(\iota_1^2, \iota_2^2)$. -/
@[ext] structure CKParamAlg where
  /-- Coefficients of `1`, `ι₁`, `ι₂`, and `ι₁ ι₂`. -/
  (c₀ c₁ c₂ c₁₂ : ℂ)

namespace CKParamAlg
instance : Zero CKParamAlg := ⟨⟨0, 0, 0, 0⟩⟩
instance : One CKParamAlg := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add CKParamAlg := ⟨fun a b ↦ ⟨a.c₀ + b.c₀, a.c₁ + b.c₁, a.c₂ + b.c₂, a.c₁₂ + b.c₁₂⟩⟩
instance : Neg CKParamAlg := ⟨fun a ↦ ⟨-a.c₀, -a.c₁, -a.c₂, -a.c₁₂⟩⟩
instance : Sub CKParamAlg := ⟨fun a b ↦ ⟨a.c₀ - b.c₀, a.c₁ - b.c₁, a.c₂ - b.c₂, a.c₁₂ - b.c₁₂⟩⟩
instance : Mul CKParamAlg := ⟨fun a b ↦ ⟨a.c₀ * b.c₀, a.c₀ * b.c₁ + a.c₁ * b.c₀,
  a.c₀ * b.c₂ + a.c₂ * b.c₀, a.c₀ * b.c₁₂ + a.c₁₂ * b.c₀ + a.c₁ * b.c₂ + a.c₂ * b.c₁⟩⟩
instance : NatCast CKParamAlg := ⟨fun n ↦ ⟨n, 0, 0, 0⟩⟩
instance : IntCast CKParamAlg := ⟨fun n ↦ ⟨n, 0, 0, 0⟩⟩
instance {S : Type*} [SMul S ℂ] : SMul S CKParamAlg :=
  ⟨fun s a ↦ ⟨s • a.c₀, s • a.c₁, s • a.c₂, s • a.c₁₂⟩⟩
@[simp] theorem mk_zero : (⟨0, 0, 0, 0⟩ : CKParamAlg) = 0 := rfl
@[simp] theorem mk_one : (⟨1, 0, 0, 0⟩ : CKParamAlg) = 1 := rfl
@[simp] theorem mk_add (a₀ a₁ a₂ a₁₂ b₀ b₁ b₂ b₁₂ : ℂ) :
    (⟨a₀, a₁, a₂, a₁₂⟩ : CKParamAlg) + ⟨b₀, b₁, b₂, b₁₂⟩ =
      ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₁₂ + b₁₂⟩ := rfl
@[simp] theorem mk_neg (a₀ a₁ a₂ a₁₂ : ℂ) :
    -(⟨a₀, a₁, a₂, a₁₂⟩ : CKParamAlg) = ⟨-a₀, -a₁, -a₂, -a₁₂⟩ := rfl
@[simp] theorem mk_mul (a₀ a₁ a₂ a₁₂ b₀ b₁ b₂ b₁₂ : ℂ) :
    (⟨a₀, a₁, a₂, a₁₂⟩ : CKParamAlg) * ⟨b₀, b₁, b₂, b₁₂⟩ = ⟨a₀ * b₀, a₀ * b₁ + a₁ * b₀,
      a₀ * b₂ + a₂ * b₀, a₀ * b₁₂ + a₁₂ * b₀ + a₁ * b₂ + a₂ * b₁⟩ := rfl
@[simp] theorem mk_smul {S : Type*} [SMul S ℂ] (s : S) (a₀ a₁ a₂ a₁₂ : ℂ) :
    s • (⟨a₀, a₁, a₂, a₁₂⟩ : CKParamAlg) = ⟨s • a₀, s • a₁, s • a₂, s • a₁₂⟩ := rfl
@[simp] theorem zero_c₀ : (0 : CKParamAlg).c₀ = 0 := rfl
@[simp] theorem zero_c₁₂ : (0 : CKParamAlg).c₁₂ = 0 := rfl
@[simp] theorem one_c₀ : (1 : CKParamAlg).c₀ = 1 := rfl
@[simp] theorem neg_c₀ (a : CKParamAlg) : (-a).c₀ = -a.c₀ := rfl
instance : AddCommGroup CKParamAlg :=
  Function.Injective.addCommGroup (fun a ↦ (a.c₀, a.c₁, a.c₂, a.c₁₂))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by simpa using h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : CommRing CKParamAlg where
  left_distrib := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by ext <;> simp <;> ring
  right_distrib := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by ext <;> simp <;> ring
  zero_mul := fun ⟨_, _, _, _⟩ ↦ by
    change mk 0 0 0 0 * _ = mk 0 0 0 0; simp only [mk_mul, zero_mul, add_zero]
  mul_zero := fun ⟨_, _, _, _⟩ ↦ by
    change _ * mk 0 0 0 0 = mk 0 0 0 0; simp only [mk_mul, mul_zero, add_zero]
  mul_assoc := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by ext <;> simp <;> ring
  one_mul := fun ⟨_, _, _, _⟩ ↦ by
    change mk 1 0 0 0 * _ = _; simp only [mk_mul, one_mul, zero_mul, add_zero]
  mul_one := fun ⟨_, _, _, _⟩ ↦ by
    change _ * mk 1 0 0 0 = _; simp only [mk_mul, mul_one, mul_zero, add_zero, zero_add]
  natCast_zero := by change mk (0 : ℕ) 0 0 0 = mk 0 0 0 0; ext <;> simp
  natCast_succ n := by
    change mk ((n + 1 : ℕ) : ℂ) 0 0 0 = mk (n : ℂ) 0 0 0 + mk 1 0 0 0
    simp only [mk_add, add_zero, Nat.cast_add, Nat.cast_one]
  intCast_ofNat n := by change mk ((n : ℤ) : ℂ) 0 0 0 = mk (n : ℂ) 0 0 0; ext <;> simp
  intCast_negSucc n := by
    change mk ((Int.negSucc n : ℤ) : ℂ) 0 0 0 = -mk ((n + 1 : ℕ) : ℂ) 0 0 0
    ext <;> simp [Int.cast_negSucc]
  mul_comm := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by ext <;> simp <;> ring
instance : Algebra ℂ CKParamAlg where
  algebraMap :=
    { toFun := fun z ↦ ⟨z, 0, 0, 0⟩
      map_one' := by rfl
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by rfl
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r := fun ⟨_, _, _, _⟩ ↦ by
    change r • (⟨_, _, _, _⟩ : CKParamAlg) = ⟨r, 0, 0, 0⟩ * ⟨_, _, _, _⟩; ext <;> simp
noncomputable instance : Algebra ℝ CKParamAlg := Algebra.compHom CKParamAlg (algebraMap ℝ ℂ)
instance : IsScalarTower ℝ ℂ CKParamAlg := IsScalarTower.of_algebraMap_eq' rfl
@[simp] theorem algebraMap_complex_c₀ (z : ℂ) : (algebraMap ℂ CKParamAlg z).c₀ = z := rfl
@[simp] theorem algebraMap_real_c₀ (r : ℝ) : (algebraMap ℝ CKParamAlg r).c₀ = r := rfl
end CKParamAlg

/-- First parabolic generator $\iota_1 \in \mathrm{CKParamAlg}$. -/
def iota₁ : CKParamAlg := ⟨0, 1, 0, 0⟩
/-- Second parabolic generator $\iota_2 \in \mathrm{CKParamAlg}$. -/
def iota₂ : CKParamAlg := ⟨0, 0, 1, 0⟩
/-- Imaginary unit $i \in \mathrm{CKParamAlg}$ embedded from $\mathbb{C}$. -/
noncomputable def imagUnit : CKParamAlg := algebraMap ℂ CKParamAlg Complex.I
theorem iota₁_def : iota₁ = ⟨0, 1, 0, 0⟩ := by rfl
theorem iota₂_def : iota₂ = ⟨0, 0, 1, 0⟩ := by rfl
theorem imagUnit_def : imagUnit = algebraMap ℂ CKParamAlg Complex.I := by rfl
@[simp] theorem iota₁_sq : iota₁ ^ 2 = 0 := by rw [iota₁_def, sq]; ext <;> simp
@[simp] theorem iota₂_sq : iota₂ ^ 2 = 0 := by rw [iota₂_def, sq]; ext <;> simp
@[simp] theorem imagUnit_sq : imagUnit ^ 2 = -1 := by
  rw [imagUnit_def, ← map_pow, Complex.I_sq, map_neg, map_one]
theorem iota₁_mul_iota₂_eq : iota₁ * iota₂ = iota₂ * iota₁ := mul_comm iota₁ iota₂
theorem iota₁_mul_iota₂_ne_zero : iota₁ * iota₂ ≠ 0 := by
  intro h; have h12 := congrArg CKParamAlg.c₁₂ h; simp [iota₁_def, iota₂_def] at h12

/-- Cayley-Klein scaling map $\mathcal{F}(x_0, x_1, x_2) = (x_0, j_1 x_1, j_1 j_2 x_2)$ (Eq. 1). -/
def ckCoordMap (j₁ j₂ : CKParamAlg) :
    (Fin 3 → CKParamAlg) →ₗ[CKParamAlg] (Fin 3 → CKParamAlg) where
  toFun x := ![x 0, j₁ * x 1, j₁ * j₂ * x 2]
  map_add' _ _ := by funext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by funext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
theorem ckCoordMap_def (j₁ j₂ : CKParamAlg) :
    ⇑(ckCoordMap j₁ j₂) = fun x ↦ ![x 0, j₁ * x 1, j₁ * j₂ * x 2] := by rfl
@[simp] theorem ckCoordMap_apply (j₁ j₂ : CKParamAlg) (x : Fin 3 → CKParamAlg) :
    ckCoordMap j₁ j₂ x = ![x 0, j₁ * x 1, j₁ * j₂ * x 2] := by rfl

/-- Cayley-Klein quadratic form $x_0^2 + j_1^2 x_1^2 + j_1^2 j_2^2 x_2^2$ (Eq. 2). -/
noncomputable def ckQuadForm (j₁ j₂ : CKParamAlg) (x : Fin 3 → ℝ) : CKParamAlg :=
  algebraMap ℝ CKParamAlg (x 0) ^ 2 + j₁ ^ 2 * algebraMap ℝ CKParamAlg (x 1) ^ 2 +
    j₁ ^ 2 * j₂ ^ 2 * algebraMap ℝ CKParamAlg (x 2) ^ 2
theorem ckQuadForm_def (j₁ j₂ : CKParamAlg) : ckQuadForm j₁ j₂ = fun x : Fin 3 → ℝ ↦
    algebraMap ℝ CKParamAlg (x 0) ^ 2 + j₁ ^ 2 * algebraMap ℝ CKParamAlg (x 1) ^ 2 +
      j₁ ^ 2 * j₂ ^ 2 * algebraMap ℝ CKParamAlg (x 2) ^ 2 := by rfl
@[simp] theorem ckQuadForm_apply (j₁ j₂ : CKParamAlg) (x : Fin 3 → ℝ) :
    ckQuadForm j₁ j₂ x = algebraMap ℝ CKParamAlg (x 0) ^ 2 +
      j₁ ^ 2 * algebraMap ℝ CKParamAlg (x 1) ^ 2 +
      j₁ ^ 2 * j₂ ^ 2 * algebraMap ℝ CKParamAlg (x 2) ^ 2 := by rfl
theorem ckQuadForm_eq_sum_sq (j₁ j₂ : CKParamAlg) (x : Fin 3 → ℝ) : ckQuadForm j₁ j₂ x =
    ∑ i : Fin 3, (ckCoordMap j₁ j₂ (fun k ↦ algebraMap ℝ CKParamAlg (x k)) i) ^ 2 := by
  simp [Fin.sum_univ_three]; ring

/-- Cayley-Klein sphere $S_2(\mathbf{j})$ (Eq. 2). -/
def ckSphere (j₁ j₂ : CKParamAlg) : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ckQuadForm j₁ j₂ x = 1}
theorem ckSphere_def (j₁ j₂ : CKParamAlg) :
    ckSphere j₁ j₂ = {x : Fin 3 → ℝ | ckQuadForm j₁ j₂ x = 1} := by rfl
@[simp] theorem mem_ckSphere_iff (j₁ j₂ : CKParamAlg) (x : Fin 3 → ℝ) :
    x ∈ ckSphere j₁ j₂ ↔ ckQuadForm j₁ j₂ x = 1 := by rfl

private theorem ckParam_sq_inj {a : CKParamAlg} (ha : a ^ 2 = 0) :
    Function.Injective (fun i : Fin 3 ↦ (![1, imagUnit, a] i) ^ 2) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;>
    (have h := congrArg CKParamAlg.c₀ hij; norm_num at h)

/-- Embedding sending `(i, k)` to `(j₁^2, j₂^2)` for `j₁ ∈ {1, i, ι₁}`, `j₂ ∈ {1, i, ι₂}`. -/
noncomputable def ckCurvaturePairEmb : Fin 3 × Fin 3 ↪ CKParamAlg × CKParamAlg where
  toFun p := ((![1, imagUnit, iota₁] p.1) ^ 2, (![1, imagUnit, iota₂] p.2) ^ 2)
  inj' _ _ hpq := Prod.ext (ckParam_sq_inj iota₁_sq (Prod.ext_iff.mp hpq).1)
    (ckParam_sq_inj iota₂_sq (Prod.ext_iff.mp hpq).2)
/-- The nine Cayley-Klein curvature pairs `(j₁^2, j₂^2)` have cardinality `9`. -/
theorem card_ckCurvaturePairs : (Finset.univ.map ckCurvaturePairEmb).card = 9 := by simp

private theorem exists_ckParam_sq {a : CKParamAlg} (ha : a ^ 2 = 0) {κ : CKParamAlg}
    (hκ : κ ∈ ({1, -1, 0} : Set CKParamAlg)) :
    ∃ j ∈ ({1, imagUnit, a} : Set CKParamAlg), j ^ 2 = κ := by
  rcases hκ with rfl | rfl | rfl
  · exact ⟨1, by simp, one_pow 2⟩
  · exact ⟨imagUnit, by simp, imagUnit_sq⟩
  · exact ⟨a, by simp, ha⟩

/-- `(j₁^2, j₂^2)` realizes precisely `{1, -1, 0} × {1, -1, 0}`. -/
theorem ckCurvaturePairs_realize_all_nine :
    (∀ j₁ ∈ ({1, imagUnit, iota₁} : Set CKParamAlg),
      ∀ j₂ ∈ ({1, imagUnit, iota₂} : Set CKParamAlg),
        j₁ ^ 2 ∈ ({1, -1, 0} : Set CKParamAlg) ∧ j₂ ^ 2 ∈ ({1, -1, 0} : Set CKParamAlg)) ∧
    (∀ κ₁ ∈ ({1, -1, 0} : Set CKParamAlg), ∀ κ₂ ∈ ({1, -1, 0} : Set CKParamAlg),
      ∃ j₁ ∈ ({1, imagUnit, iota₁} : Set CKParamAlg),
        ∃ j₂ ∈ ({1, imagUnit, iota₂} : Set CKParamAlg), (j₁ ^ 2, j₂ ^ 2) = (κ₁, κ₂)) := by
  refine ⟨by rintro j₁ (rfl | rfl | rfl) j₂ (rfl | rfl | rfl) <;> simp, fun κ₁ h₁ κ₂ h₂ ↦ ?_⟩
  obtain ⟨j₁, hj₁, rfl⟩ := exists_ckParam_sq iota₁_sq h₁
  obtain ⟨j₂, hj₂, rfl⟩ := exists_ckParam_sq iota₂_sq h₂
  exact ⟨j₁, hj₁, j₂, hj₂, rfl⟩

/-! ### Cayley-Klein Lie Algebra $\mathfrak{so}_3(\kappa_1, \kappa_2)$ -/

/-- Three-dimensional Cayley-Klein Lie algebra $\mathfrak{so}_3(\kappa_1, \kappa_2)$ (Eq. 3). -/
@[ext] structure CayleyKleinLie (R : Type u) (κ₁ κ₂ : R) where
  /-- Coordinates along `J`, `P₁`, and `P₂`. -/
  (coordJ coordP₁ coordP₂ : R)

section LieStructure
variable {R : Type u} {κ₁ κ₂ : R}
namespace CayleyKleinLie
instance [Zero R] : Zero (CayleyKleinLie R κ₁ κ₂) := ⟨⟨0, 0, 0⟩⟩
instance [Add R] : Add (CayleyKleinLie R κ₁ κ₂) :=
  ⟨fun x y ↦ ⟨x.coordJ + y.coordJ, x.coordP₁ + y.coordP₁, x.coordP₂ + y.coordP₂⟩⟩
instance [Neg R] : Neg (CayleyKleinLie R κ₁ κ₂) := ⟨fun x ↦ ⟨-x.coordJ, -x.coordP₁, -x.coordP₂⟩⟩
instance [Sub R] : Sub (CayleyKleinLie R κ₁ κ₂) :=
  ⟨fun x y ↦ ⟨x.coordJ - y.coordJ, x.coordP₁ - y.coordP₁, x.coordP₂ - y.coordP₂⟩⟩
instance {S : Type*} [SMul S R] : SMul S (CayleyKleinLie R κ₁ κ₂) :=
  ⟨fun s x ↦ ⟨s • x.coordJ, s • x.coordP₁, s • x.coordP₂⟩⟩
@[simp] theorem zero_coordJ [Zero R] : (0 : CayleyKleinLie R κ₁ κ₂).coordJ = 0 := rfl
@[simp] theorem zero_coordP₁ [Zero R] : (0 : CayleyKleinLie R κ₁ κ₂).coordP₁ = 0 := rfl
@[simp] theorem zero_coordP₂ [Zero R] : (0 : CayleyKleinLie R κ₁ κ₂).coordP₂ = 0 := rfl
@[simp] theorem add_coordJ [Add R] (x y : CayleyKleinLie R κ₁ κ₂) :
    (x + y).coordJ = x.coordJ + y.coordJ := rfl
@[simp] theorem add_coordP₁ [Add R] (x y : CayleyKleinLie R κ₁ κ₂) :
    (x + y).coordP₁ = x.coordP₁ + y.coordP₁ := rfl
@[simp] theorem add_coordP₂ [Add R] (x y : CayleyKleinLie R κ₁ κ₂) :
    (x + y).coordP₂ = x.coordP₂ + y.coordP₂ := rfl
@[simp] theorem neg_coordJ [Neg R] (x : CayleyKleinLie R κ₁ κ₂) : (-x).coordJ = -x.coordJ := rfl
@[simp] theorem neg_coordP₁ [Neg R] (x : CayleyKleinLie R κ₁ κ₂) : (-x).coordP₁ = -x.coordP₁ := rfl
@[simp] theorem neg_coordP₂ [Neg R] (x : CayleyKleinLie R κ₁ κ₂) : (-x).coordP₂ = -x.coordP₂ := rfl
@[simp] theorem sub_coordJ [Sub R] (x y : CayleyKleinLie R κ₁ κ₂) :
    (x - y).coordJ = x.coordJ - y.coordJ := rfl
@[simp] theorem sub_coordP₁ [Sub R] (x y : CayleyKleinLie R κ₁ κ₂) :
    (x - y).coordP₁ = x.coordP₁ - y.coordP₁ := rfl
@[simp] theorem sub_coordP₂ [Sub R] (x y : CayleyKleinLie R κ₁ κ₂) :
    (x - y).coordP₂ = x.coordP₂ - y.coordP₂ := rfl
@[simp] theorem smul_coordJ {S : Type*} [SMul S R] (s : S) (x : CayleyKleinLie R κ₁ κ₂) :
    (s • x).coordJ = s • x.coordJ := rfl
@[simp] theorem smul_coordP₁ {S : Type*} [SMul S R] (s : S) (x : CayleyKleinLie R κ₁ κ₂) :
    (s • x).coordP₁ = s • x.coordP₁ := rfl
@[simp] theorem smul_coordP₂ {S : Type*} [SMul S R] (s : S) (x : CayleyKleinLie R κ₁ κ₂) :
    (s • x).coordP₂ = s • x.coordP₂ := rfl
instance [AddCommMonoid R] : AddCommMonoid (CayleyKleinLie R κ₁ κ₂) :=
  Function.Injective.addCommMonoid (fun x ↦ (x.coordJ, x.coordP₁, x.coordP₂))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [AddCommGroup R] : AddCommGroup (CayleyKleinLie R κ₁ κ₂) :=
  Function.Injective.addCommGroup (fun x ↦ (x.coordJ, x.coordP₁, x.coordP₂))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [Semiring R] : Module R (CayleyKleinLie R κ₁ κ₂) :=
  Function.Injective.module R
    { toFun := fun x ↦ (x.coordJ, x.coordP₁, x.coordP₂), map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h) (fun _ _ ↦ rfl)
instance [Mul R] [Sub R] [Neg R] :
    Bracket (CayleyKleinLie R κ₁ κ₂) (CayleyKleinLie R κ₁ κ₂) where
  bracket x y := ⟨κ₁ * (x.coordP₁ * y.coordP₂ - x.coordP₂ * y.coordP₁),
    -κ₂ * (x.coordJ * y.coordP₂ - x.coordP₂ * y.coordJ),
    x.coordJ * y.coordP₁ - x.coordP₁ * y.coordJ⟩
@[simp] theorem bracket_coordJ [Mul R] [Sub R] [Neg R] (x y : CayleyKleinLie R κ₁ κ₂) :
    ⁅x, y⁆.coordJ = κ₁ * (x.coordP₁ * y.coordP₂ - x.coordP₂ * y.coordP₁) := rfl
@[simp] theorem bracket_coordP₁ [Mul R] [Sub R] [Neg R] (x y : CayleyKleinLie R κ₁ κ₂) :
    ⁅x, y⁆.coordP₁ = -κ₂ * (x.coordJ * y.coordP₂ - x.coordP₂ * y.coordJ) := rfl
@[simp] theorem bracket_coordP₂ [Mul R] [Sub R] [Neg R] (x y : CayleyKleinLie R κ₁ κ₂) :
    ⁅x, y⁆.coordP₂ = x.coordJ * y.coordP₁ - x.coordP₁ * y.coordJ := rfl
instance [CommRing R] : LieRing (CayleyKleinLie R κ₁ κ₂) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp <;> ring
  leibniz_lie _ _ _ := by ext <;> simp <;> ring
instance [CommRing R] : LieAlgebra R (CayleyKleinLie R κ₁ κ₂) where
  lie_smul _ _ _ := by ext <;> simp [smul_eq_mul] <;> ring
end CayleyKleinLie

/-- Linear equivalence identifying `CayleyKleinLie R κ₁ κ₂` with `Fin 3 → R`. -/
def equivFin3 (R : Type u) [Semiring R] (κ₁ κ₂ : R) : CayleyKleinLie R κ₁ κ₂ ≃ₗ[R] (Fin 3 → R) :=
  { toFun := fun x ↦ ![x.coordJ, x.coordP₁, x.coordP₂], invFun := fun v ↦ ⟨v 0, v 1, v 2⟩,
    left_inv := fun x ↦ by ext <;> simp, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl,
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl,
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
theorem equivFin3_def [Semiring R] :
    ⇑(equivFin3 R κ₁ κ₂) = fun x ↦ ![x.coordJ, x.coordP₁, x.coordP₂] := by rfl
@[simp] theorem equivFin3_apply [Semiring R] (x : CayleyKleinLie R κ₁ κ₂) :
    equivFin3 R κ₁ κ₂ x = ![x.coordJ, x.coordP₁, x.coordP₂] := by rfl
@[simp] theorem equivFin3_symm_apply [Semiring R] (v : Fin 3 → R) :
    (equivFin3 R κ₁ κ₂).symm v = ⟨v 0, v 1, v 2⟩ := by rfl

/-- Canonical rotation generator `J`. -/
def genJ [Zero R] [One R] : CayleyKleinLie R κ₁ κ₂ := ⟨1, 0, 0⟩
/-- First canonical translation generator `P₁`. -/
def genP₁ [Zero R] [One R] : CayleyKleinLie R κ₁ κ₂ := ⟨0, 1, 0⟩
/-- Second canonical translation generator `P₂`. -/
def genP₂ [Zero R] [One R] : CayleyKleinLie R κ₁ κ₂ := ⟨0, 0, 1⟩
section GenCoords
variable [Zero R] [One R]
theorem genJ_def : (genJ : CayleyKleinLie R κ₁ κ₂) = ⟨1, 0, 0⟩ := by rfl
theorem genP₁_def : (genP₁ : CayleyKleinLie R κ₁ κ₂) = ⟨0, 1, 0⟩ := by rfl
theorem genP₂_def : (genP₂ : CayleyKleinLie R κ₁ κ₂) = ⟨0, 0, 1⟩ := by rfl
@[simp] theorem genJ_coordJ : (genJ : CayleyKleinLie R κ₁ κ₂).coordJ = 1 := by rfl
@[simp] theorem genJ_coordP₁ : (genJ : CayleyKleinLie R κ₁ κ₂).coordP₁ = 0 := by rfl
@[simp] theorem genJ_coordP₂ : (genJ : CayleyKleinLie R κ₁ κ₂).coordP₂ = 0 := by rfl
@[simp] theorem genP₁_coordJ : (genP₁ : CayleyKleinLie R κ₁ κ₂).coordJ = 0 := by rfl
@[simp] theorem genP₁_coordP₁ : (genP₁ : CayleyKleinLie R κ₁ κ₂).coordP₁ = 1 := by rfl
@[simp] theorem genP₁_coordP₂ : (genP₁ : CayleyKleinLie R κ₁ κ₂).coordP₂ = 0 := by rfl
@[simp] theorem genP₂_coordJ : (genP₂ : CayleyKleinLie R κ₁ κ₂).coordJ = 0 := by rfl
@[simp] theorem genP₂_coordP₁ : (genP₂ : CayleyKleinLie R κ₁ κ₂).coordP₁ = 0 := by rfl
@[simp] theorem genP₂_coordP₂ : (genP₂ : CayleyKleinLie R κ₁ κ₂).coordP₂ = 1 := by rfl
end GenCoords
theorem eq_coord_smul_add [Semiring R] (x : CayleyKleinLie R κ₁ κ₂) :
    x = x.coordJ • genJ + x.coordP₁ • genP₁ + x.coordP₂ • genP₂ := by ext <;> simp

/-- Canonical `Fin 3`-indexed basis `{J, P₁, P₂}` of `CayleyKleinLie R κ₁ κ₂`. -/
noncomputable def genBasis (R : Type u) [CommRing R] (κ₁ κ₂ : R) :
    Module.Basis (Fin 3) R (CayleyKleinLie R κ₁ κ₂) :=
  Module.Basis.ofEquivFun (equivFin3 R κ₁ κ₂)
theorem genBasis_def [CommRing R] :
    genBasis R κ₁ κ₂ = Module.Basis.ofEquivFun (equivFin3 R κ₁ κ₂) := by rfl
@[simp] theorem genBasis_zero [CommRing R] : genBasis R κ₁ κ₂ 0 = genJ := by
  ext <;> simp [genBasis, Module.Basis.coe_ofEquivFun]
@[simp] theorem genBasis_one [CommRing R] : genBasis R κ₁ κ₂ 1 = genP₁ := by
  ext <;> simp [genBasis, Module.Basis.coe_ofEquivFun]
@[simp] theorem genBasis_two [CommRing R] : genBasis R κ₁ κ₂ 2 = genP₂ := by
  ext <;> simp [genBasis, Module.Basis.coe_ofEquivFun]
@[simp] theorem genBasis_repr_apply [CommRing R] (x : CayleyKleinLie R κ₁ κ₂) (i : Fin 3) :
    (genBasis R κ₁ κ₂).repr x i = ![x.coordJ, x.coordP₁, x.coordP₂] i := by simp [genBasis]
theorem finrank_cayleyKleinLie (R : Type u) [CommRing R] [StrongRankCondition R] (κ₁ κ₂ : R) :
    Module.finrank R (CayleyKleinLie R κ₁ κ₂) = 3 := by
  simpa using Module.finrank_eq_card_basis (genBasis R κ₁ κ₂)
@[simp] theorem bracket_genJ_genP₁ [CommRing R] :
    ⁅(genJ : CayleyKleinLie R κ₁ κ₂), (genP₁ : CayleyKleinLie R κ₁ κ₂)⁆ = genP₂ := by ext <;> simp
@[simp] theorem bracket_genJ_genP₂ [CommRing R] :
    ⁅(genJ : CayleyKleinLie R κ₁ κ₂), (genP₂ : CayleyKleinLie R κ₁ κ₂)⁆ = -κ₂ • genP₁ := by
  ext <;> simp [smul_eq_mul]
@[simp] theorem bracket_genP₁_genP₂ [CommRing R] :
    ⁅(genP₁ : CayleyKleinLie R κ₁ κ₂), (genP₂ : CayleyKleinLie R κ₁ κ₂)⁆ = κ₁ • genJ := by
  ext <;> simp [smul_eq_mul]

section Lift
variable [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L] (J P₁ P₂ : L)
  (hJP₁ : ⁅J, P₁⁆ = P₂) (hJP₂ : ⁅J, P₂⁆ = -κ₂ • P₁) (hP₁P₂ : ⁅P₁, P₂⁆ = κ₁ • J)

/-- Universal Lie-algebra homomorphism out of `CayleyKleinLie R κ₁ κ₂` (Eq. 3). -/
def liftLieHom : CayleyKleinLie R κ₁ κ₂ →ₗ⁅R⁆ L where
  toFun x := x.coordJ • J + x.coordP₁ • P₁ + x.coordP₂ • P₂
  map_add' _ _ := by simp; module
  map_smul' _ _ := by simp [smul_eq_mul]; module
  map_lie' {x y} := by
    have hP₁J : ⁅P₁, J⁆ = -P₂ := by rw [← hJP₁, lie_skew]
    have hP₂J : ⁅P₂, J⁆ = κ₂ • P₁ := by simpa [lie_skew] using congrArg Neg.neg hJP₂
    have hP₂P₁ : ⁅P₂, P₁⁆ = -κ₁ • J := by simpa [lie_skew, neg_smul] using congrArg Neg.neg hP₁P₂
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      hJP₁, hJP₂, hP₁P₂, hP₁J, hP₂J, hP₂P₁, CayleyKleinLie.bracket_coordJ,
      CayleyKleinLie.bracket_coordP₁, CayleyKleinLie.bracket_coordP₂]; module
theorem liftLieHom_def : ⇑(liftLieHom (R := R) (κ₁ := κ₁) (κ₂ := κ₂) J P₁ P₂ hJP₁ hJP₂ hP₁P₂) =
    fun x ↦ x.coordJ • J + x.coordP₁ • P₁ + x.coordP₂ • P₂ := by rfl
theorem liftLieHom_apply (x : CayleyKleinLie R κ₁ κ₂) :
    liftLieHom J P₁ P₂ hJP₁ hJP₂ hP₁P₂ x = x.coordJ • J + x.coordP₁ • P₁ + x.coordP₂ • P₂ := by rfl
@[simp] theorem liftLieHom_genJ :
    liftLieHom (R := R) (κ₁ := κ₁) (κ₂ := κ₂) J P₁ P₂ hJP₁ hJP₂ hP₁P₂ genJ = J := by
  simp [liftLieHom_apply]
@[simp] theorem liftLieHom_genP₁ :
    liftLieHom (R := R) (κ₁ := κ₁) (κ₂ := κ₂) J P₁ P₂ hJP₁ hJP₂ hP₁P₂ genP₁ = P₁ := by
  simp [liftLieHom_apply]
@[simp] theorem liftLieHom_genP₂ :
    liftLieHom (R := R) (κ₁ := κ₁) (κ₂ := κ₂) J P₁ P₂ hJP₁ hJP₂ hP₁P₂ genP₂ = P₂ := by
  simp [liftLieHom_apply]
theorem injective_liftLieHom_of_linearIndependent (hli : LinearIndependent R ![J, P₁, P₂]) :
    Function.Injective (liftLieHom (R := R) (κ₁ := κ₁) (κ₂ := κ₂) J P₁ P₂ hJP₁ hJP₂ hP₁P₂) := by
  intro x y hxy
  have hsum : ∑ i : Fin 3, ![x.coordJ - y.coordJ, x.coordP₁ - y.coordP₁,
      x.coordP₂ - y.coordP₂] i • ![J, P₁, P₂] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      liftLieHom_apply] at hxy ⊢
    have h0 := sub_eq_zero.mpr hxy; simpa [sub_smul] using by rw [← h0]; module
  have hc := Fintype.linearIndependent_iff.mp hli _ hsum
  exact CayleyKleinLie.ext (sub_eq_zero.mp (hc 0)) (sub_eq_zero.mp (hc 1)) (sub_eq_zero.mp (hc 2))
/-- Lie-algebra isomorphism onto the range subalgebra for linearly independent `(J, P₁, P₂)`. -/
noncomputable def liftLieEquivRange (hli : LinearIndependent R ![J, P₁, P₂]) :
    CayleyKleinLie R κ₁ κ₂ ≃ₗ⁅R⁆
      (liftLieHom (R := R) (κ₁ := κ₁) (κ₂ := κ₂) J P₁ P₂ hJP₁ hJP₂ hP₁P₂).range :=
  LieEquiv.ofInjective _ (injective_liftLieHom_of_linearIndependent J P₁ P₂ hJP₁ hJP₂ hP₁P₂ hli)
@[simp] theorem coe_liftLieEquivRange_apply (hli : LinearIndependent R ![J, P₁, P₂])
    (x : CayleyKleinLie R κ₁ κ₂) :
    (liftLieEquivRange J P₁ P₂ hJP₁ hJP₂ hP₁P₂ hli x : L) =
      liftLieHom J P₁ P₂ hJP₁ hJP₂ hP₁P₂ x := by rfl
end Lift
end LieStructure

/-! ### Four Normalized Non-Zero Curvature CK-Algebras (Table 1) -/

/-- Classification of the four normalized 2-D Cayley-Klein Lie algebras (Table 1 `\label{ta0}`). -/
inductive CKType | elliptic | doublyHyperbolic | hyperbolic | coHyperbolic deriving DecidableEq
instance : Fintype CKType :=
  ⟨{.elliptic, .doublyHyperbolic, .hyperbolic, .coHyperbolic}, fun x ↦ by cases x <;> simp⟩
/-- Normalized first curvature $\kappa_1 \in \{\pm 1\}$. -/
@[expose] def CKType.κ₁ : CKType → ℤ
  | .elliptic | .coHyperbolic => 1 | .doublyHyperbolic | .hyperbolic => -1
/-- Normalized second curvature $\kappa_2 \in \{\pm 1\}$. -/
@[expose] def CKType.κ₂ : CKType → ℤ
  | .elliptic | .hyperbolic => 1 | .doublyHyperbolic | .coHyperbolic => -1
/-- Normalized first curvature realized directly in `R`. -/
@[expose, reducible] def CKType.coeff₁ (R : Type u) [Ring R] : CKType → R
  | .elliptic | .coHyperbolic => 1 | .doublyHyperbolic | .hyperbolic => -1
/-- Normalized second curvature realized directly in `R`. -/
@[expose, reducible] def CKType.coeff₂ (R : Type u) [Ring R] : CKType → R
  | .elliptic | .hyperbolic => 1 | .doublyHyperbolic | .coHyperbolic => -1
@[simp] theorem CKType.κ₁_elliptic : CKType.elliptic.κ₁ = 1 := rfl
@[simp] theorem CKType.κ₁_doublyHyperbolic : CKType.doublyHyperbolic.κ₁ = -1 := rfl
@[simp] theorem CKType.κ₁_hyperbolic : CKType.hyperbolic.κ₁ = -1 := rfl
@[simp] theorem CKType.κ₁_coHyperbolic : CKType.coHyperbolic.κ₁ = 1 := rfl
@[simp] theorem CKType.κ₂_elliptic : CKType.elliptic.κ₂ = 1 := rfl
@[simp] theorem CKType.κ₂_doublyHyperbolic : CKType.doublyHyperbolic.κ₂ = -1 := rfl
@[simp] theorem CKType.κ₂_hyperbolic : CKType.hyperbolic.κ₂ = 1 := rfl
@[simp] theorem CKType.κ₂_coHyperbolic : CKType.coHyperbolic.κ₂ = -1 := rfl
@[simp] theorem CKType.coeff₁_eq_intCast {R : Type u} [Ring R] (t : CKType) :
    t.coeff₁ R = (t.κ₁ : R) := by cases t <;> simp [coeff₁]
@[simp] theorem CKType.coeff₂_eq_intCast {R : Type u} [Ring R] (t : CKType) :
    t.coeff₂ R = (t.κ₂ : R) := by cases t <;> simp [coeff₂]

/-- Normalized Cayley-Klein Lie algebra $\mathfrak{so}_3(t.\kappa_1, t.\kappa_2)$ over `R`. -/
abbrev NormalizedCKLie (R : Type u) [CommRing R] (t : CKType) :=
  CayleyKleinLie R (t.coeff₁ R) (t.coeff₂ R)

section NormalizedBrackets
variable {R : Type u} [CommRing R]
theorem elliptic_bracket_genJ_genP₁ : ⁅(genJ : NormalizedCKLie R .elliptic),
    (genP₁ : NormalizedCKLie R .elliptic)⁆ = genP₂ := by ext <;> simp
theorem elliptic_bracket_genJ_genP₂ : ⁅(genJ : NormalizedCKLie R .elliptic),
    (genP₂ : NormalizedCKLie R .elliptic)⁆ = -genP₁ := by ext <;> simp
theorem elliptic_bracket_genP₁_genP₂ : ⁅(genP₁ : NormalizedCKLie R .elliptic),
    (genP₂ : NormalizedCKLie R .elliptic)⁆ = genJ := by ext <;> simp
theorem doublyHyperbolic_bracket_genJ_genP₁ : ⁅(genJ : NormalizedCKLie R .doublyHyperbolic),
    (genP₁ : NormalizedCKLie R .doublyHyperbolic)⁆ = genP₂ := by ext <;> simp
theorem doublyHyperbolic_bracket_genJ_genP₂ : ⁅(genJ : NormalizedCKLie R .doublyHyperbolic),
    (genP₂ : NormalizedCKLie R .doublyHyperbolic)⁆ = genP₁ := by ext <;> simp
theorem doublyHyperbolic_bracket_genP₁_genP₂ : ⁅(genP₁ : NormalizedCKLie R .doublyHyperbolic),
    (genP₂ : NormalizedCKLie R .doublyHyperbolic)⁆ = -genJ := by ext <;> simp
theorem hyperbolic_bracket_genJ_genP₁ : ⁅(genJ : NormalizedCKLie R .hyperbolic),
    (genP₁ : NormalizedCKLie R .hyperbolic)⁆ = genP₂ := by ext <;> simp
theorem hyperbolic_bracket_genJ_genP₂ : ⁅(genJ : NormalizedCKLie R .hyperbolic),
    (genP₂ : NormalizedCKLie R .hyperbolic)⁆ = -genP₁ := by ext <;> simp
theorem hyperbolic_bracket_genP₁_genP₂ : ⁅(genP₁ : NormalizedCKLie R .hyperbolic),
    (genP₂ : NormalizedCKLie R .hyperbolic)⁆ = -genJ := by ext <;> simp
theorem coHyperbolic_bracket_genJ_genP₁ : ⁅(genJ : NormalizedCKLie R .coHyperbolic),
    (genP₁ : NormalizedCKLie R .coHyperbolic)⁆ = genP₂ := by ext <;> simp
theorem coHyperbolic_bracket_genJ_genP₂ : ⁅(genJ : NormalizedCKLie R .coHyperbolic),
    (genP₂ : NormalizedCKLie R .coHyperbolic)⁆ = genP₁ := by ext <;> simp
theorem coHyperbolic_bracket_genP₁_genP₂ : ⁅(genP₁ : NormalizedCKLie R .coHyperbolic),
    (genP₂ : NormalizedCKLie R .coHyperbolic)⁆ = genJ := by ext <;> simp
end NormalizedBrackets

/-- Sign classification of non-zero real curvatures `(κ₁, κ₂)`. -/
noncomputable def ckTypeOfSigns (κ₁ κ₂ : ℝ) : CKType :=
  if 0 < κ₁ then (if 0 < κ₂ then .elliptic else .coHyperbolic)
  else (if 0 < κ₂ then .hyperbolic else .doublyHyperbolic)
theorem ckTypeOfSigns_def : ckTypeOfSigns = fun κ₁ κ₂ : ℝ ↦
    if 0 < κ₁ then (if 0 < κ₂ then CKType.elliptic else .coHyperbolic)
    else (if 0 < κ₂ then .hyperbolic else .doublyHyperbolic) := by rfl
@[simp] theorem ckTypeOfSigns_pos_pos {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    ckTypeOfSigns κ₁ κ₂ = .elliptic := by simp [ckTypeOfSigns, h₁, h₂]
@[simp] theorem ckTypeOfSigns_neg_neg {κ₁ κ₂ : ℝ} (h₁ : κ₁ < 0) (h₂ : κ₂ < 0) :
    ckTypeOfSigns κ₁ κ₂ = .doublyHyperbolic := by simp [ckTypeOfSigns, h₁.not_gt, h₂.not_gt]
@[simp] theorem ckTypeOfSigns_neg_pos {κ₁ κ₂ : ℝ} (h₁ : κ₁ < 0) (h₂ : 0 < κ₂) :
    ckTypeOfSigns κ₁ κ₂ = .hyperbolic := by simp [ckTypeOfSigns, h₁.not_gt, h₂]
@[simp] theorem ckTypeOfSigns_pos_neg {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : κ₂ < 0) :
    ckTypeOfSigns κ₁ κ₂ = .coHyperbolic := by simp [ckTypeOfSigns, h₁, h₂.not_gt]

private theorem ckTypeOfSigns_coeff₁_mul_abs {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) :
    (ckTypeOfSigns κ₁ κ₂).coeff₁ ℝ * |κ₁| = κ₁ := by
  rcases h₁.lt_or_gt with h | h <;> by_cases h₂ : 0 < κ₂ <;>
    simp [ckTypeOfSigns, h, h₂, h.not_gt, abs_of_neg, abs_of_pos]
private theorem ckTypeOfSigns_coeff₂_mul_abs {κ₁ κ₂ : ℝ} (h₂ : κ₂ ≠ 0) :
    (ckTypeOfSigns κ₁ κ₂).coeff₂ ℝ * |κ₂| = κ₂ := by
  rcases h₂.lt_or_gt with h | h <;> by_cases h₁ : 0 < κ₁ <;>
    simp [ckTypeOfSigns, h, h₁, h.not_gt, abs_of_neg, abs_of_pos]

/-- Repaired real normalization Lie-algebra isomorphism for `κ₁, κ₂ ≠ 0`. -/
noncomputable def normalizeCKLieEquiv {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0) :
    CayleyKleinLie ℝ κ₁ κ₂ ≃ₗ⁅ℝ⁆ NormalizedCKLie ℝ (ckTypeOfSigns κ₁ κ₂) :=
  let s₁ := Real.sqrt |κ₁|; let s₂ := Real.sqrt |κ₂|; let s₁₂ := Real.sqrt |κ₁ * κ₂|
  have hs₁ : s₁ ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr h₁)).ne'
  have hs₂ : s₂ ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr h₂)).ne'
  have hs₁₂ : s₁₂ ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero h₁ h₂))).ne'
  have hs_mul : s₁ * s₂ = s₁₂ := by
    dsimp [s₁, s₂, s₁₂]; rw [← Real.sqrt_mul (abs_nonneg κ₁), abs_mul]
  { toFun := fun x ↦ ⟨s₂ * x.coordJ, s₁ * x.coordP₁, s₁₂ * x.coordP₂⟩
    invFun := fun y ↦ ⟨s₂⁻¹ * y.coordJ, s₁⁻¹ * y.coordP₁, s₁₂⁻¹ * y.coordP₂⟩
    left_inv := fun x ↦ by ext <;> simp [inv_mul_cancel_left₀, hs₁, hs₂, hs₁₂]
    right_inv := fun y ↦ by ext <;> simp [mul_inv_cancel_left₀, hs₁, hs₂, hs₁₂]
    map_add' := fun _ _ ↦ by ext <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring
    map_lie' := fun {x y} ↦ by
      have hc₁ : s₂ * κ₁ = (ckTypeOfSigns κ₁ κ₂).coeff₁ ℝ * (s₁ * s₁₂) := by
        conv_lhs => rw [← ckTypeOfSigns_coeff₁_mul_abs (κ₂ := κ₂) h₁]
        rw [← Real.mul_self_sqrt (abs_nonneg κ₁), ← hs_mul]; dsimp [s₁]; ring
      have hc₂ : s₁ * (-κ₂) = -(ckTypeOfSigns κ₁ κ₂).coeff₂ ℝ * (s₂ * s₁₂) := by
        conv_lhs => rw [← ckTypeOfSigns_coeff₂_mul_abs (κ₁ := κ₁) h₂]
        rw [← Real.mul_self_sqrt (abs_nonneg κ₂), ← hs_mul]; dsimp [s₂]; ring
      ext
      · simp only [CayleyKleinLie.bracket_coordJ]; rw [← mul_assoc, hc₁]; ring
      · simp only [CayleyKleinLie.bracket_coordP₁]; rw [← mul_assoc, hc₂]; ring
      · simp only [CayleyKleinLie.bracket_coordP₂]; rw [← hs_mul]; ring }

@[simp] theorem normalizeCKLieEquiv_apply {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0)
    (x : CayleyKleinLie ℝ κ₁ κ₂) : normalizeCKLieEquiv h₁ h₂ x =
      ⟨Real.sqrt |κ₂| * x.coordJ, Real.sqrt |κ₁| * x.coordP₁,
        Real.sqrt |κ₁ * κ₂| * x.coordP₂⟩ := by rfl
@[simp] theorem normalizeCKLieEquiv_symm_apply {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0)
    (y : NormalizedCKLie ℝ (ckTypeOfSigns κ₁ κ₂)) : (normalizeCKLieEquiv h₁ h₂).symm y =
      ⟨(Real.sqrt |κ₂|)⁻¹ * y.coordJ, (Real.sqrt |κ₁|)⁻¹ * y.coordP₁,
        (Real.sqrt |κ₁ * κ₂|)⁻¹ * y.coordP₂⟩ := by rfl
theorem normalizeCKLieEquiv_symm_genJ {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0) :
    (normalizeCKLieEquiv h₁ h₂).symm genJ = (Real.sqrt |κ₂|)⁻¹ • genJ := by ext <;> simp
theorem normalizeCKLieEquiv_symm_genP₁ {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0) :
    (normalizeCKLieEquiv h₁ h₂).symm genP₁ = (Real.sqrt |κ₁|)⁻¹ • genP₁ := by ext <;> simp
theorem normalizeCKLieEquiv_symm_genP₂ {κ₁ κ₂ : ℝ} (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0) :
    (normalizeCKLieEquiv h₁ h₂).symm genP₂ = (Real.sqrt |κ₁ * κ₂|)⁻¹ • genP₂ := by ext <;> simp

/-- Agreement with Table 1 Row 1 (Elliptic) when `0 < κ₁` and `0 < κ₂`. -/
theorem table1_row1_agreement {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    let J' : CayleyKleinLie ℝ κ₁ κ₂ := (Real.sqrt κ₂)⁻¹ • genJ
    let P₁' : CayleyKleinLie ℝ κ₁ κ₂ := (Real.sqrt κ₁)⁻¹ • genP₁
    let P₂' : CayleyKleinLie ℝ κ₁ κ₂ := (Real.sqrt (κ₁ * κ₂))⁻¹ • genP₂
    J' = (normalizeCKLieEquiv h₁.ne' h₂.ne').symm genJ ∧
    P₁' = (normalizeCKLieEquiv h₁.ne' h₂.ne').symm genP₁ ∧
    P₂' = (normalizeCKLieEquiv h₁.ne' h₂.ne').symm genP₂ ∧
    ⁅J', P₁'⁆ = P₂' ∧ ⁅J', P₂'⁆ = -P₁' ∧ ⁅P₁', P₂'⁆ = J' := by
  let e := (normalizeCKLieEquiv h₁.ne' h₂.ne').symm
  have hJ : ((Real.sqrt κ₂)⁻¹ • genJ : CayleyKleinLie ℝ κ₁ κ₂) = e genJ := by
    ext <;> simp [e, abs_of_pos h₂]
  have hP₁ : ((Real.sqrt κ₁)⁻¹ • genP₁ : CayleyKleinLie ℝ κ₁ κ₂) = e genP₁ := by
    ext <;> simp [e, abs_of_pos h₁]
  have hP₂ : ((Real.sqrt (κ₁ * κ₂))⁻¹ • genP₂ : CayleyKleinLie ℝ κ₁ κ₂) = e genP₂ := by
    ext <;> simp [e, abs_of_pos (mul_pos h₁ h₂)]
  refine ⟨hJ, hP₁, hP₂, ?_, ?_, ?_⟩
  · rw [hJ, hP₁, hP₂, ← LieEquiv.map_lie]; congr 1; ext <;> simp
  · rw [hJ, hP₁, hP₂, ← LieEquiv.map_lie, ← map_neg]; congr 1; ext <;> simp [h₁, h₂]
  · rw [hJ, hP₁, hP₂, ← LieEquiv.map_lie]; congr 1; ext <;> simp [h₁, h₂]

private theorem neg_one_cpow_neg_half : (-1 : ℂ) ^ (-(1 / 2 : ℂ)) = -Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi : ℂ) * Complex.I * -(1 / 2 : ℂ) = ↑(-(Real.pi / 2)) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp

/-- Agreement with Table 1 Row 3 (Hyperbolic/Lobachevski) over `ℂ` when `κ₁ < 0` and `0 < κ₂`. -/
theorem table1_row3_agreement {κ₁ κ₂ : ℝ} (h₁ : κ₁ < 0) (h₂ : 0 < κ₂) :
    let J' : CayleyKleinLie ℂ (κ₁ : ℂ) (κ₂ : ℂ) := ((κ₂ : ℂ) ^ (-(1 / 2 : ℂ))) • genJ
    let P₁' : CayleyKleinLie ℂ (κ₁ : ℂ) (κ₂ : ℂ) :=
      (Complex.I * (κ₁ : ℂ) ^ (-(1 / 2 : ℂ))) • genP₁
    let P₂' : CayleyKleinLie ℂ (κ₁ : ℂ) (κ₂ : ℂ) :=
      (Complex.I * ((κ₁ : ℂ) * (κ₂ : ℂ)) ^ (-(1 / 2 : ℂ))) • genP₂
    ⁅J', P₁'⁆ = P₂' ∧ ⁅J', P₂'⁆ = -P₁' ∧ ⁅P₁', P₂'⁆ = -J' := by
  have ha : 0 ≤ -κ₁ := neg_nonneg.mpr h₁.le
  have hneg (r : ℝ) (hr : 0 ≤ r) :
      ((-r : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = -Complex.I * (r : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [show ((-r : ℝ) : ℂ) = (r : ℂ) * (-1 : ℂ) by push_cast; ring,
      TauCeti.ofReal_mul_cpow hr, neg_one_cpow_neg_half]; ring
  have h1 : (κ₁ : ℂ) ^ (-(1 / 2 : ℂ)) = -Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
    simpa using hneg (-κ₁) ha
  have h12 : ((κ₁ : ℂ) * (κ₂ : ℂ)) ^ (-(1 / 2 : ℂ)) =
      -Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [show (κ₁ : ℂ) * (κ₂ : ℂ) = ((-(-κ₁ * κ₂) : ℝ) : ℂ) by push_cast; ring,
      hneg (-κ₁ * κ₂) (mul_nonneg ha h₂.le), Complex.ofReal_mul,
      show -(1 / 2 : ℂ) = (-2⁻¹ : ℂ) by norm_num, TauCeti.ofReal_mul_cpow ha]; ring
  have hsq₁ : ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((-κ₁ : ℝ) : ℂ) = 1 := by
    rw [Complex.cpow_neg_half_mul_self,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr h₁.ne))]
  have hsq₂ : (κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ) = 1 := by
    rw [Complex.cpow_neg_half_mul_self, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h₂.ne')]
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [lie_smul, smul_lie, bracket_genJ_genP₁, smul_smul, h1, h12]; congr 1; ring
  · rw [lie_smul, smul_lie, bracket_genJ_genP₂, smul_smul, smul_smul, ← neg_smul]; congr 1
    rw [h1, h12]
    calc Complex.I * (-Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ) ^ (-(1 / 2 : ℂ))) *
            (κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) * -(κ₂ : ℂ)
        = -(Complex.I * (-Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) *
            ((κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ))) := by ring
      _ = -(Complex.I * (-Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))) := by rw [hsq₂, mul_one]
  · rw [lie_smul, smul_lie, bracket_genP₁_genP₂, smul_smul, smul_smul, ← neg_smul]; congr 1
    rw [h1, h12, show (κ₁ : ℂ) = -((-κ₁ : ℝ) : ℂ) by push_cast; ring]
    calc Complex.I * (-Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (κ₂ : ℂ) ^ (-(1 / 2 : ℂ))) *
            (Complex.I * (-Complex.I * ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))) * -((-κ₁ : ℝ) : ℂ)
        = -(Complex.I * -Complex.I) ^ 2 * (((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((-κ₁ : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * ((-κ₁ : ℝ) : ℂ)) *
            (κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) := by ring
      _ = -(κ₂ : ℂ) ^ (-(1 / 2 : ℂ)) := by rw [hI, hsq₁]; ring

/-- Errata counterexample for Table 1 Row 2 (`CK_ijtp.tex:191-193`) on
`CayleyKleinLie ℂ (-1) (-1)`. -/
theorem table1_row2_errata_counterexample :
    let J' : CayleyKleinLie ℂ (-1) (-1) := (-((-1 : ℂ) ^ (-(1 / 2 : ℂ)))) • genJ
    let P₁' : CayleyKleinLie ℂ (-1) (-1) := (-((-1 : ℂ) ^ (-(1 / 2 : ℂ)))) • genP₁
    let P₂' : CayleyKleinLie ℂ (-1) (-1) := (((-1 : ℂ) * (-1 : ℂ)) ^ (-(1 / 2 : ℂ))) • genP₂
    ⁅J', P₁'⁆ ≠ P₂' := by
  intro J' P₁' P₂' h; dsimp only [J', P₁', P₂'] at h
  rw [lie_smul, smul_lie, bracket_genJ_genP₁, smul_smul] at h
  have hP₂ := congrArg CayleyKleinLie.coordP₂ h
  simp only [CayleyKleinLie.smul_coordP₂, genP₂_coordP₂, smul_eq_mul, mul_one, neg_mul, mul_neg,
    neg_neg, Complex.cpow_neg_half_mul_self, Complex.one_cpow] at hP₂; norm_num at hP₂

/-- Errata counterexample for Table 1 Row 4 (`CK_ijtp.tex:199-201`) on `CayleyKleinLie ℂ 1 (-1)`. -/
theorem table1_row4_errata_counterexample :
    let J' : CayleyKleinLie ℂ 1 (-1) := (-((-1 : ℂ) ^ (-(1 / 2 : ℂ)))) • genJ
    let P₁' : CayleyKleinLie ℂ 1 (-1) := (-Complex.I * ((1 : ℂ) ^ (-(1 / 2 : ℂ)))) • genP₁
    let P₂' : CayleyKleinLie ℂ 1 (-1) :=
      (Complex.I * (((1 : ℂ) * (-1 : ℂ)) ^ (-(1 / 2 : ℂ)))) • genP₂
    ⁅J', P₂'⁆ ≠ P₁' ∧ ⁅P₁', P₂'⁆ ≠ J' := by
  intro J' P₁' P₂'; refine ⟨?_, ?_⟩ <;> (intro h; dsimp only [J', P₁', P₂'] at h)
  · rw [lie_smul, smul_lie, bracket_genJ_genP₂, smul_smul, smul_smul] at h
    have hP₁ := congrArg CayleyKleinLie.coordP₁ h
    simp only [CayleyKleinLie.smul_coordP₁, genP₁_coordP₁, smul_eq_mul, mul_one, one_mul,
      neg_neg, Complex.one_cpow, neg_one_cpow_neg_half] at hP₁
    have him := congrArg Complex.im hP₁; norm_num at him
  · rw [lie_smul, smul_lie, bracket_genP₁_genP₂, smul_smul, smul_smul] at h
    have hJ := congrArg CayleyKleinLie.coordJ h
    simp only [CayleyKleinLie.smul_coordJ, genJ_coordJ, smul_eq_mul, mul_one, one_mul,
      Complex.one_cpow, neg_one_cpow_neg_half] at hJ
    have him := congrArg Complex.im hJ; norm_num at him

/-! ### Quadratic Casimir and Section 5 Intrinsic Casimir Operator -/

section CasimirAssoc
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type u} [CommRing R] {κ₁ κ₂ : R}

/-- Quadratic Casimir `κ₂ • (φ P₁)^2 + (φ P₂)^2 + κ₁ • (φ J)^2` (`CK_ijtp.tex:206-207`). -/
def assocCasimir {A : Type v} [Ring A] [Algebra R A] (φ : CayleyKleinLie R κ₁ κ₂ →ₗ⁅R⁆ A) : A :=
  κ₂ • (φ genP₁) ^ 2 + (φ genP₂) ^ 2 + κ₁ • (φ genJ) ^ 2
theorem assocCasimir_def {A : Type v} [Ring A] [Algebra R A]
    (φ : CayleyKleinLie R κ₁ κ₂ →ₗ⁅R⁆ A) :
    assocCasimir φ = κ₂ • (φ genP₁) ^ 2 + (φ genP₂) ^ 2 + κ₁ • (φ genJ) ^ 2 := by rfl
theorem assocCasimir_elliptic {A : Type v} [Ring A] [Algebra R A]
    (φ : NormalizedCKLie R .elliptic →ₗ⁅R⁆ A) :
    assocCasimir φ = (φ genP₁) ^ 2 + (φ genP₂) ^ 2 + (φ genJ) ^ 2 := by simp [assocCasimir]
theorem assocCasimir_doublyHyperbolic {A : Type v} [Ring A] [Algebra R A]
    (φ : NormalizedCKLie R .doublyHyperbolic →ₗ⁅R⁆ A) :
    assocCasimir φ = (φ genP₂) ^ 2 - (φ genP₁) ^ 2 - (φ genJ) ^ 2 := by
  simp [assocCasimir, neg_smul, sub_eq_add_neg]; abel
theorem assocCasimir_hyperbolic {A : Type v} [Ring A] [Algebra R A]
    (φ : NormalizedCKLie R .hyperbolic →ₗ⁅R⁆ A) :
    assocCasimir φ = (φ genP₂) ^ 2 + (φ genP₁) ^ 2 - (φ genJ) ^ 2 := by
  simp [assocCasimir, neg_smul, sub_eq_add_neg]; abel
theorem assocCasimir_coHyperbolic {A : Type v} [Ring A] [Algebra R A]
    (φ : NormalizedCKLie R .coHyperbolic →ₗ⁅R⁆ A) :
    assocCasimir φ = -(φ genP₁) ^ 2 + (φ genP₂) ^ 2 + (φ genJ) ^ 2 := by
  simp [assocCasimir, neg_smul]

private theorem lie_sq_of_assoc {A : Type v} [Ring A] (a b : A) :
    ⁅a, b ^ 2⁆ = ⁅a, b⁆ * b + b * ⁅a, b⁆ := by
  simp only [LieRing.of_associative_ring_bracket, sq]; noncomm_ring
private theorem lie_smul_sq_of_assoc {A : Type v} [Ring A] [Algebra R A] (r : R) (a b : A) :
    ⁅a, r • b ^ 2⁆ = r • (⁅a, b⁆ * b + b * ⁅a, b⁆) := by
  simp only [LieRing.of_associative_ring_bracket, Algebra.smul_def, sq]
  rw [← mul_assoc a (algebraMap R A r), ← Algebra.commutes r a]; noncomm_ring

theorem lie_assocCasimir_eq_zero {A : Type v} [Ring A] [Algebra R A]
    (φ : CayleyKleinLie R κ₁ κ₂ →ₗ⁅R⁆ A) (x : CayleyKleinLie R κ₁ κ₂) :
    ⁅φ x, assocCasimir φ⁆ = 0 := by
  have h12 : ⁅φ genJ, φ genP₁⁆ = φ genP₂ := by rw [← LieHom.map_lie, bracket_genJ_genP₁]
  have h13 : ⁅φ genJ, φ genP₂⁆ = -κ₂ • φ genP₁ := by
    rw [← LieHom.map_lie, bracket_genJ_genP₂, map_smul]
  have h23 : ⁅φ genP₁, φ genP₂⁆ = κ₁ • φ genJ := by
    rw [← LieHom.map_lie, bracket_genP₁_genP₂, map_smul]
  have h21 : ⁅φ genP₁, φ genJ⁆ = -φ genP₂ := by rw [← h12, lie_skew]
  have h31 : ⁅φ genP₂, φ genJ⁆ = κ₂ • φ genP₁ := by simpa [lie_skew] using congrArg Neg.neg h13
  have h32 : ⁅φ genP₂, φ genP₁⁆ = -κ₁ • φ genJ := by
    simpa [lie_skew, neg_smul] using congrArg Neg.neg h23
  have hJ : ⁅φ genJ, assocCasimir φ⁆ = 0 := by
    simp only [assocCasimir, lie_add, lie_smul_sq_of_assoc, lie_sq_of_assoc, lie_self, mul_zero,
      zero_mul, add_zero, smul_zero, h12, h13, neg_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, neg_mul, mul_neg, smul_add]; abel
  have hP₁ : ⁅φ genP₁, assocCasimir φ⁆ = 0 := by
    simp only [assocCasimir, lie_add, lie_smul_sq_of_assoc, lie_sq_of_assoc, lie_self, mul_zero,
      zero_mul, add_zero, smul_zero, h21, h23, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_neg, neg_mul, mul_neg, smul_add]; abel
  have hP₂ : ⁅φ genP₂, assocCasimir φ⁆ = 0 := by
    simp only [assocCasimir, lie_add, lie_smul_sq_of_assoc, lie_sq_of_assoc, lie_self, mul_zero,
      zero_mul, add_zero, h31, h32, neg_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_neg, neg_mul, mul_neg, smul_add, smul_smul, mul_comm κ₂ κ₁]; abel
  rw [eq_coord_smul_add x]
  simp only [map_add, map_smul, add_lie, smul_lie, hJ, hP₁, hP₂, smul_zero, add_zero]

theorem commute_assocCasimir {A : Type v} [Ring A] [Algebra R A]
    (φ : CayleyKleinLie R κ₁ κ₂ →ₗ⁅R⁆ A) (x : CayleyKleinLie R κ₁ κ₂) :
    Commute (φ x) (assocCasimir φ) :=
  sub_eq_zero.mp (by simpa [LieRing.of_associative_ring_bracket] using lie_assocCasimir_eq_zero φ x)
end CasimirAssoc

section CasimirIntrinsic
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Universal quadratic Casimir in `UniversalEnvelopingAlgebra R (CayleyKleinLie R κ₁ κ₂)`. -/
noncomputable def ueaCasimir (R : Type u) [CommRing R] (κ₁ κ₂ : R) :
    UniversalEnvelopingAlgebra R (CayleyKleinLie R κ₁ κ₂) :=
  assocCasimir (UniversalEnvelopingAlgebra.ι R)
theorem ueaCasimir_def (R : Type u) [CommRing R] (κ₁ κ₂ : R) :
    ueaCasimir R κ₁ κ₂ = assocCasimir (UniversalEnvelopingAlgebra.ι R) := by rfl
theorem ueaCasimir_mem_center (R : Type u) [CommRing R] (κ₁ κ₂ : R) :
    ueaCasimir R κ₁ κ₂ ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (CayleyKleinLie R κ₁ κ₂)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]; intro x
  rw [← lie_skew, neg_eq_zero]; exact lie_assocCasimir_eq_zero (UniversalEnvelopingAlgebra.ι R) x

/-- Intrinsic Casimir operator `κ₂ • ad(P₁)^2 + ad(P₂)^2 + κ₁ • ad(J)^2` (`CK_ijtp.tex:593-602`). -/
def intrinsicCasimir (R : Type u) [CommRing R] (κ₁ κ₂ : R) :
    Module.End R (CayleyKleinLie R κ₁ κ₂) :=
  assocCasimir (A := Module.End R (CayleyKleinLie R κ₁ κ₂))
    (LieAlgebra.ad R (CayleyKleinLie R κ₁ κ₂))
theorem intrinsicCasimir_def (R : Type u) [CommRing R] (κ₁ κ₂ : R) : intrinsicCasimir R κ₁ κ₂ =
    κ₂ • (LieAlgebra.ad R (CayleyKleinLie R κ₁ κ₂) genP₁) ^ 2 +
    (LieAlgebra.ad R (CayleyKleinLie R κ₁ κ₂) genP₂) ^ 2 +
    κ₁ • (LieAlgebra.ad R (CayleyKleinLie R κ₁ κ₂) genJ) ^ 2 := by rfl
theorem intrinsicCasimir_elliptic_def (R : Type u) [CommRing R] : intrinsicCasimir R 1 1 =
    (LieAlgebra.ad R (NormalizedCKLie R .elliptic) genJ) ^ 2 +
    (LieAlgebra.ad R (NormalizedCKLie R .elliptic) genP₁) ^ 2 +
    (LieAlgebra.ad R (NormalizedCKLie R .elliptic) genP₂) ^ 2 := by
  rw [intrinsicCasimir_def]; simp [one_smul]; abel
theorem intrinsicCasimir_coHyperbolic_def (R : Type u) [CommRing R] : intrinsicCasimir R 1 (-1) =
    (LieAlgebra.ad R (NormalizedCKLie R .coHyperbolic) genJ) ^ 2 -
    (LieAlgebra.ad R (NormalizedCKLie R .coHyperbolic) genP₁) ^ 2 +
    (LieAlgebra.ad R (NormalizedCKLie R .coHyperbolic) genP₂) ^ 2 := by
  rw [intrinsicCasimir_def]; simp [one_smul, neg_smul, sub_eq_add_neg]; abel
@[simp] theorem intrinsicCasimir_apply {R : Type u} [CommRing R] {κ₁ κ₂ : R}
    (A : CayleyKleinLie R κ₁ κ₂) : intrinsicCasimir R κ₁ κ₂ A = (-2 * κ₁ * κ₂) • A := by
  rw [intrinsicCasimir_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, sq, mul_apply_eq_comp]
  ext <;> simp [smul_eq_mul] <;> ring
/-- Adjoint (Lie-derivative) invariance of the intrinsic Casimir operator (`CK_ijtp.tex:592`). -/
theorem lie_ad_intrinsicCasimir_eq_zero {R : Type u} [CommRing R] {κ₁ κ₂ : R}
    (X : CayleyKleinLie R κ₁ κ₂) :
    ⁅LieAlgebra.ad R (CayleyKleinLie R κ₁ κ₂) X, intrinsicCasimir R κ₁ κ₂⁆ = 0 :=
  lie_assocCasimir_eq_zero (LieAlgebra.ad R (CayleyKleinLie R κ₁ κ₂)) X
/-- Repaired elliptic intrinsic Casimir action (`CK_ijtp.tex:599`, Eq. 35): `-2 • A`. -/
theorem intrinsicCasimir_elliptic_apply {R : Type u} [CommRing R]
    (A : NormalizedCKLie R .elliptic) : intrinsicCasimir R 1 1 A = (-2 : R) • A := by
  rw [intrinsicCasimir_apply]; ring_nf
/-- Errata counterexample for Eq. 35 (`CK_ijtp.tex:599`) on `CayleyKleinLie ℂ 1 1`. -/
theorem intrinsicCasimir_elliptic_ne_two_smul :
    intrinsicCasimir ℂ 1 1 genJ ≠ (2 : ℂ) • genJ := by
  intro h; rw [intrinsicCasimir_apply] at h
  have hJ := congrArg CayleyKleinLie.coordJ h; norm_num at hJ
/-- Anti-de Sitter / co-hyperbolic intrinsic Casimir action (`CK_ijtp.tex:601`): `2 • A`. -/
theorem intrinsicCasimir_coHyperbolic_apply {R : Type u} [CommRing R]
    (A : NormalizedCKLie R .coHyperbolic) : intrinsicCasimir R 1 (-1) A = (2 : R) • A := by
  rw [intrinsicCasimir_apply]; ring_nf
end CasimirIntrinsic

end
end Papers.arxiv_2512_00064
