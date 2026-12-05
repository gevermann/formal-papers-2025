module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.SemiclassicalLimit
public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.StarExponential
public import Papers.arxiv_2512_23100.PhaseSpaceFlows

/-!
# Central `ħ⁻¹` Laurent Localization and Quantization Intertwiners

This module constructs the central `ħ⁻¹` Laurent localization `FormalLaurentStar c` of
`FormalStarSeries c`, characterizes `ħ`-regularity at `ħ = 0`, proves the operator quantization
intertwining identities for divided adjoint actions `opAdDiv` and `opAdFlow`, and establishes
Hadamard conjugation cancellation of `ħ⁻¹` poles for Joon-Hwi Kim, *Phase Space Formulation of
S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2512.23100».FormalLaurentStar`, `Papers.«arxiv-2512.23100».ofRegular`,
  `Papers.«arxiv-2512.23100».invFormalParam`: central `ħ⁻¹` Laurent localization of
  `FormalStarSeries c`.
* `Papers.«arxiv-2512.23100».IsRegularAtZero`, `Papers.«arxiv-2512.23100».isRegularAtZero_mk_iff`,
  `Papers.«arxiv-2512.23100».not_isRegularAtZero_mk_iff`: exact characterization of `ħ → 0`
  regularity vs polar singularities.
* `Papers.«arxiv-2512.23100».opAdDiv`, `Papers.«arxiv-2512.23100».opAdDiv_apply_quantize`,
  `Papers.«arxiv-2512.23100».opAdFlow`, `Papers.«arxiv-2512.23100».map_quantize_formalExpDeriv`,
  `Papers.«arxiv-2512.23100».map_quantize_fuzzyFlow`: operator adjoint actions and quantization
  intertwining identities.
* `Papers.«arxiv-2512.23100».scaledEikonal`,
  `Papers.«arxiv-2512.23100».formalExp_scaledEikonal_conj`: Hadamard conjugation identity equating
  conjugation by `exp(κ ħ⁻¹ G^⋆)` in `PowerSeries (FormalLaurentStar c)` with `fuzzyFlow`.

## Source correspondence

From `body.tex`:
* `\Sec{PSFOR}` (Adjoint Actions and Intertwining Identities): `\eqref{ad-def}`, `\eqref{expadj}`,
  `\eqref{ag.adj}`, `\eqref{ag.Adj}`, `\eqref{adjcomm}`, `\eqref{tw1}`, `\eqref{tw2}`,
  `\eqref{tw.U}`.
* `\Sec{LIM3}`: `\eqref{star-exp}` (`ħ^{-n}` Laurent framework vs regular adjoint flow).

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2512_23100

section LaurentAndIntertwiners

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]

private theorem commute_formalParam_pow (k : ℕ) (f : FormalStarSeries c) :
    Commute (FormalStarSeries.formalParam c ^ k) f :=
  (Commute.pow_right (FormalStarSeries.formalParam_mul_comm f).symm k).symm

private theorem formalParam_pow_mul_pow_mul_eq {a b : ℕ} (d : ℕ) (h : a + b = d)
    (x : FormalStarSeries c) :
    FormalStarSeries.formalParam c ^ a * (FormalStarSeries.formalParam c ^ b * x) =
      FormalStarSeries.formalParam c ^ d * x := by
  rw [← mul_assoc, ← pow_add, h]

private theorem formalParam_pow_mul_injective :
    ∀ k : ℕ,
      Function.Injective (fun f : FormalStarSeries c ↦ FormalStarSeries.formalParam c ^ k * f)
  | 0 => fun _ _ h ↦ by simpa using h
  | k + 1 => fun _ _ h ↦ formalParam_pow_mul_injective k <|
      FormalStarSeries.formalParam_mul_injective <| by
        simpa only [pow_succ', mul_assoc] using h

private theorem formalParam_pow_add_mul_mul (k₁ k₂ : ℕ) (f₁ f₂ : FormalStarSeries c) :
    FormalStarSeries.formalParam c ^ (k₁ + k₂) * (f₁ * f₂) =
      (FormalStarSeries.formalParam c ^ k₁ * f₁) * (FormalStarSeries.formalParam c ^ k₂ * f₂) := by
  rw [pow_add, mul_assoc, ← mul_assoc (FormalStarSeries.formalParam c ^ k₂) f₁ f₂,
    (commute_formalParam_pow k₂ f₁).eq, mul_assoc, ← mul_assoc]

variable (c) in
/-- Equivalence relation `(k₁, f₁) ~ (k₂, f₂)` iff `ħ^{k₂} f₁ = ħ^{k₁} f₂` for formal
`ħ⁻¹` Laurent localization. -/
def laurentSetoid : Setoid (ℕ × FormalStarSeries c) where
  r x y := FormalStarSeries.formalParam c ^ y.1 * x.2 =
    FormalStarSeries.formalParam c ^ x.1 * y.2
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {x y z} hxy hyz ↦ formalParam_pow_mul_injective y.1 <| by
        dsimp only
        have h1 : FormalStarSeries.formalParam c ^ y.1 *
            (FormalStarSeries.formalParam c ^ z.1 * x.2) =
            FormalStarSeries.formalParam c ^ z.1 *
              (FormalStarSeries.formalParam c ^ y.1 * x.2) := by
          rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc]
        have h2 : FormalStarSeries.formalParam c ^ z.1 *
            (FormalStarSeries.formalParam c ^ x.1 * y.2) =
            FormalStarSeries.formalParam c ^ x.1 *
              (FormalStarSeries.formalParam c ^ z.1 * y.2) := by
          rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc]
        have h3 : FormalStarSeries.formalParam c ^ x.1 *
            (FormalStarSeries.formalParam c ^ y.1 * z.2) =
            FormalStarSeries.formalParam c ^ y.1 *
              (FormalStarSeries.formalParam c ^ x.1 * z.2) := by
          rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc]
        rw [h1, hxy, h2, hyz, h3] }

end LaurentAndIntertwiners

/-- Central `ħ⁻¹` Laurent localization of `FormalStarSeries c`, whose elements represent formal
fractions `ħ^{-k} f` with `k : ℕ` and `f : FormalStarSeries c`. -/
structure FormalLaurentStar {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] where
  ofQuotient ::
  /-- Underlying quotient class of `FormalLaurentStar c`. -/
  toQuotient : Quotient (laurentSetoid c)

section LaurentAndIntertwiners

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]

namespace FormalLaurentStar

/-- Equivalence class `ħ^{-p.1} p.2` in `FormalLaurentStar c`. -/
def mk (p : ℕ × FormalStarSeries c) : FormalLaurentStar c :=
  ofQuotient (Quotient.mk (laurentSetoid c) p)

@[simp, grind =]
theorem mk_eq_mk_iff {p q : ℕ × FormalStarSeries c} :
    mk p = mk q ↔
      FormalStarSeries.formalParam c ^ q.1 * p.2 =
        FormalStarSeries.formalParam c ^ p.1 * q.2 := by
  constructor
  · intro h
    have hq : Quotient.mk (laurentSetoid c) p = Quotient.mk (laurentSetoid c) q :=
      congrArg toQuotient h
    exact Quotient.eq.mp hq
  · intro h
    exact congrArg ofQuotient (Quotient.eq.mpr h)

/-- Additive abelian group structure on `FormalLaurentStar c`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FormalLaurentStar c) where
  zero := mk (0, 0)
  neg x := ofQuotient (Quotient.map (fun p : ℕ × FormalStarSeries c ↦ (p.1, -p.2))
    (fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ h ↦ by
      change FormalStarSeries.formalParam c ^ k₂ * (-f₁) =
        FormalStarSeries.formalParam c ^ k₁ * (-f₂)
      rw [mul_neg, mul_neg, show FormalStarSeries.formalParam c ^ k₂ * f₁ =
        FormalStarSeries.formalParam c ^ k₁ * f₂ from h]) x.toQuotient)
  add x y := ofQuotient (Quotient.map₂
    (fun p q : ℕ × FormalStarSeries c ↦ (p.1 + q.1,
      FormalStarSeries.formalParam c ^ q.1 * p.2 + FormalStarSeries.formalParam c ^ p.1 * q.2))
    (fun ⟨k₁, f₁⟩ ⟨k₁', f₁'⟩ h₁ ⟨k₂, f₂⟩ ⟨k₂', f₂'⟩ h₂ ↦ by
      change FormalStarSeries.formalParam c ^ (k₁' + k₂') *
          (FormalStarSeries.formalParam c ^ k₂ * f₁ +
            FormalStarSeries.formalParam c ^ k₁ * f₂) =
        FormalStarSeries.formalParam c ^ (k₁ + k₂) *
          (FormalStarSeries.formalParam c ^ k₂' * f₁' +
            FormalStarSeries.formalParam c ^ k₁' * f₂')
      rw [mul_add, mul_add]
      have ha : FormalStarSeries.formalParam c ^ (k₁' + k₂') *
          (FormalStarSeries.formalParam c ^ k₂ * f₁) =
          FormalStarSeries.formalParam c ^ (k₁ + k₂) *
            (FormalStarSeries.formalParam c ^ k₂' * f₁') := by
        rw [← mul_assoc, ← pow_add,
          show k₁' + k₂' + k₂ = (k₂' + k₂) + k₁' by omega, pow_add, mul_assoc,
          show FormalStarSeries.formalParam c ^ k₁' * f₁ =
            FormalStarSeries.formalParam c ^ k₁ * f₁' from h₁,
          ← mul_assoc, ← pow_add,
          show (k₂' + k₂) + k₁ = (k₁ + k₂) + k₂' by omega, pow_add, mul_assoc]
      have hb : FormalStarSeries.formalParam c ^ (k₁' + k₂') *
          (FormalStarSeries.formalParam c ^ k₁ * f₂) =
          FormalStarSeries.formalParam c ^ (k₁ + k₂) *
            (FormalStarSeries.formalParam c ^ k₁' * f₂') := by
        rw [← mul_assoc, ← pow_add,
          show k₁' + k₂' + k₁ = (k₁' + k₁) + k₂' by omega, pow_add, mul_assoc,
          show FormalStarSeries.formalParam c ^ k₂' * f₂ =
            FormalStarSeries.formalParam c ^ k₂ * f₂' from h₂,
          ← mul_assoc, ← pow_add,
          show (k₁' + k₁) + k₂ = (k₁ + k₂) + k₁' by omega, pow_add, mul_assoc]
      rw [ha, hb]) x.toQuotient y.toQuotient)
  nsmul n x := ofQuotient (Quotient.map (fun p : ℕ × FormalStarSeries c ↦ (p.1, n • p.2))
    (fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ h ↦ by
      change FormalStarSeries.formalParam c ^ k₂ * (n • f₁) =
        FormalStarSeries.formalParam c ^ k₁ * (n • f₂)
      rw [mul_smul_comm, mul_smul_comm, show FormalStarSeries.formalParam c ^ k₂ * f₁ =
        FormalStarSeries.formalParam c ^ k₁ * f₂ from h]) x.toQuotient)
  zsmul z x := ofQuotient (Quotient.map (fun p : ℕ × FormalStarSeries c ↦ (p.1, z • p.2))
    (fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ h ↦ by
      change FormalStarSeries.formalParam c ^ k₂ * (z • f₁) =
        FormalStarSeries.formalParam c ^ k₁ * (z • f₂)
      rw [mul_smul_comm, mul_smul_comm, show FormalStarSeries.formalParam c ^ k₂ * f₁ =
        FormalStarSeries.formalParam c ^ k₁ * f₂ from h]) x.toQuotient)
  add_assoc a b d := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases d with ⟨qd⟩
    refine Quotient.inductionOn₃ qa qb qd fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ ⟨k₃, f₃⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = ofQuotient (Quotient.mk _ _)
    rw [← mk, ← mk, mk_eq_mk_iff]
    dsimp only
    simp only [mul_add, ← mul_assoc, ← pow_add, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg (· * f₁) (congrArg (FormalStarSeries.formalParam c ^ ·) (by omega))
    · exact congrArg (· * f₂) (congrArg (FormalStarSeries.formalParam c ^ ·) (by omega))
    · exact congrArg (· * f₃) (congrArg (FormalStarSeries.formalParam c ^ ·) (by omega))
  zero_add a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = mk (k, f)
    rw [← mk, mk_eq_mk_iff]
    simp
  add_zero a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = mk (k, f)
    rw [← mk, mk_eq_mk_iff]
    simp
  neg_add_cancel a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = mk (0, 0)
    rw [← mk, mk_eq_mk_iff]
    simp
  add_comm a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    refine Quotient.inductionOn₂ qa qb fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = ofQuotient (Quotient.mk _ _)
    rw [← mk, ← mk, mk_eq_mk_iff]
    simp [add_comm]
  nsmul_zero a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = mk (0, 0)
    rw [← mk, mk_eq_mk_iff]
    simp
  nsmul_succ n a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = ofQuotient (Quotient.mk _ _)
    rw [← mk, ← mk, mk_eq_mk_iff]
    dsimp only
    rw [succ_nsmul, mul_add, pow_add, mul_assoc, mul_assoc, ← mul_add]
  zsmul_zero' a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = mk (0, 0)
    rw [← mk, mk_eq_mk_iff]
    simp
  zsmul_succ' n a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = ofQuotient (Quotient.mk _ _)
    rw [← mk, ← mk, mk_eq_mk_iff]
    dsimp only
    rw [SubNegMonoid.zsmul_succ', mul_add, pow_add, mul_assoc, mul_assoc, ← mul_add]
  zsmul_neg' n a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change ofQuotient (Quotient.mk _ _) = ofQuotient (Quotient.mk _ _)
    rw [← mk, ← mk, mk_eq_mk_iff]
    dsimp only
    rw [negSucc_zsmul, mul_neg, mul_neg, ← natCast_zsmul]

/-- Multiplicative unit `1` on `FormalLaurentStar c`. -/
noncomputable instance instOne : One (FormalLaurentStar c) where
  one := mk (0, 1)

/-- Multiplication on `FormalLaurentStar c`. -/
noncomputable instance instMul : Mul (FormalLaurentStar c) where
  mul x y := ofQuotient (Quotient.map₂ (fun p q : ℕ × FormalStarSeries c ↦ (p.1 + q.1, p.2 * q.2))
    (fun ⟨k₁, f₁⟩ ⟨k₁', f₁'⟩ h₁ ⟨k₂, f₂⟩ ⟨k₂', f₂'⟩ h₂ ↦ by
      change FormalStarSeries.formalParam c ^ (k₁' + k₂') * (f₁ * f₂) =
        FormalStarSeries.formalParam c ^ (k₁ + k₂) * (f₁' * f₂')
      rw [formalParam_pow_add_mul_mul, formalParam_pow_add_mul_mul,
        show FormalStarSeries.formalParam c ^ k₁' * f₁ =
          FormalStarSeries.formalParam c ^ k₁ * f₁' from h₁,
        show FormalStarSeries.formalParam c ^ k₂' * f₂ =
          FormalStarSeries.formalParam c ^ k₂ * f₂' from h₂]) x.toQuotient y.toQuotient)

private theorem zero_eq_mk : (0 : FormalLaurentStar c) = mk (0, 0) := rfl
private theorem one_eq_mk : (1 : FormalLaurentStar c) = mk (0, 1) := rfl

private theorem mk_neg (p : ℕ × FormalStarSeries c) : -mk p = mk (p.1, -p.2) := rfl

private theorem mk_add (p q : ℕ × FormalStarSeries c) :
    mk p + mk q = mk (p.1 + q.1,
      FormalStarSeries.formalParam c ^ q.1 * p.2 +
        FormalStarSeries.formalParam c ^ p.1 * q.2) := rfl

@[simp, grind =]
theorem mk_mul (p q : ℕ × FormalStarSeries c) :
    mk p * mk q = mk (p.1 + q.1, p.2 * q.2) := by rfl

/-- Canonical `Ring` structure on `FormalLaurentStar c`. -/
noncomputable instance instRing : Ring (FormalLaurentStar c) where
  __ := (inferInstance : AddCommGroup (FormalLaurentStar c))
  __ := (inferInstance : One (FormalLaurentStar c))
  __ := (inferInstance : Mul (FormalLaurentStar c))
  mul_assoc a b d := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases d with ⟨qd⟩
    refine Quotient.inductionOn₃ qa qb qd fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ ⟨k₃, f₃⟩ ↦ ?_
    change mk (k₁, f₁) * mk (k₂, f₂) * mk (k₃, f₃) =
      mk (k₁, f₁) * (mk (k₂, f₂) * mk (k₃, f₃))
    simp only [mk_mul, add_assoc, mul_assoc]
  one_mul a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change mk (0, 1) * mk (k, f) = mk (k, f)
    rw [mk_mul, zero_add, one_mul]
  mul_one a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change mk (k, f) * mk (0, 1) = mk (k, f)
    rw [mk_mul, add_zero, mul_one]
  zero_mul a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change mk (0, 0) * mk (k, f) = mk (0, 0)
    rw [mk_mul, zero_add, zero_mul, mk_eq_mk_iff]
    simp
  mul_zero a := by
    rcases a with ⟨qa⟩
    refine Quotient.inductionOn qa fun ⟨k, f⟩ ↦ ?_
    change mk (k, f) * mk (0, 0) = mk (0, 0)
    rw [mk_mul, add_zero, mul_zero, mk_eq_mk_iff]
    simp
  left_distrib a b d := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases d with ⟨qd⟩
    refine Quotient.inductionOn₃ qa qb qd fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ ⟨k₃, f₃⟩ ↦ ?_
    change mk (k₁, f₁) * (mk (k₂, f₂) + mk (k₃, f₃)) =
      mk (k₁, f₁) * mk (k₂, f₂) + mk (k₁, f₁) * mk (k₃, f₃)
    rw [mk_add, mk_mul, mk_mul, mk_mul, mk_add, mk_eq_mk_iff, mul_add]
    dsimp only
    have h1 : FormalStarSeries.formalParam c ^ (k₁ + k₂ + (k₁ + k₃)) *
        (f₁ * (FormalStarSeries.formalParam c ^ k₃ * f₂)) =
        FormalStarSeries.formalParam c ^ (k₁ + (k₂ + k₃)) *
          (FormalStarSeries.formalParam c ^ (k₁ + k₃) * (f₁ * f₂)) := by
      rw [← mul_assoc f₁, ← (commute_formalParam_pow k₃ f₁).eq, mul_assoc _ f₁ f₂,
        formalParam_pow_mul_pow_mul_eq (k₁ + k₂ + (k₁ + k₃) + k₃) (by omega),
        formalParam_pow_mul_pow_mul_eq (k₁ + k₂ + (k₁ + k₃) + k₃) (by omega)]
    have h2 : FormalStarSeries.formalParam c ^ (k₁ + k₂ + (k₁ + k₃)) *
        (f₁ * (FormalStarSeries.formalParam c ^ k₂ * f₃)) =
        FormalStarSeries.formalParam c ^ (k₁ + (k₂ + k₃)) *
          (FormalStarSeries.formalParam c ^ (k₁ + k₂) * (f₁ * f₃)) := by
      rw [← mul_assoc f₁, ← (commute_formalParam_pow k₂ f₁).eq, mul_assoc _ f₁ f₃,
        formalParam_pow_mul_pow_mul_eq (k₁ + k₂ + (k₁ + k₃) + k₂) (by omega),
        formalParam_pow_mul_pow_mul_eq (k₁ + k₂ + (k₁ + k₃) + k₂) (by omega)]
    rw [mul_add, h1, h2, ← mul_add]
  right_distrib a b d := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases d with ⟨qd⟩
    refine Quotient.inductionOn₃ qa qb qd fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ ⟨k₃, f₃⟩ ↦ ?_
    change (mk (k₁, f₁) + mk (k₂, f₂)) * mk (k₃, f₃) =
      mk (k₁, f₁) * mk (k₃, f₃) + mk (k₂, f₂) * mk (k₃, f₃)
    rw [mk_add, mk_mul, mk_mul, mk_mul, mk_add, mk_eq_mk_iff, add_mul]
    dsimp only
    have h1 : FormalStarSeries.formalParam c ^ (k₁ + k₃ + (k₂ + k₃)) *
        (FormalStarSeries.formalParam c ^ k₂ * f₁ * f₃) =
        FormalStarSeries.formalParam c ^ (k₁ + k₂ + k₃) *
          (FormalStarSeries.formalParam c ^ (k₂ + k₃) * (f₁ * f₃)) := by
      rw [mul_assoc (FormalStarSeries.formalParam c ^ k₂) f₁ f₃,
        formalParam_pow_mul_pow_mul_eq (k₁ + k₃ + (k₂ + k₃) + k₂) (by omega),
        formalParam_pow_mul_pow_mul_eq (k₁ + k₃ + (k₂ + k₃) + k₂) (by omega)]
    have h2 : FormalStarSeries.formalParam c ^ (k₁ + k₃ + (k₂ + k₃)) *
        (FormalStarSeries.formalParam c ^ k₁ * f₂ * f₃) =
        FormalStarSeries.formalParam c ^ (k₁ + k₂ + k₃) *
          (FormalStarSeries.formalParam c ^ (k₁ + k₃) * (f₂ * f₃)) := by
      rw [mul_assoc (FormalStarSeries.formalParam c ^ k₁) f₂ f₃,
        formalParam_pow_mul_pow_mul_eq (k₁ + k₃ + (k₂ + k₃) + k₁) (by omega),
        formalParam_pow_mul_pow_mul_eq (k₁ + k₃ + (k₂ + k₃) + k₁) (by omega)]
    rw [mul_add, h1, h2, ← mul_add]

/-- Canonical `R`-algebra structure on `FormalLaurentStar c`. -/
noncomputable instance instAlgebra : Algebra R (FormalLaurentStar c) :=
  RingHom.toAlgebra'
    { toFun := fun r ↦ mk (0, algebraMap R (FormalStarSeries c) r)
      map_one' := by
        rw [map_one]
        rfl
      map_mul' := fun r s ↦ by
        change mk (0, algebraMap R (FormalStarSeries c) (r * s)) =
          mk (0, algebraMap R (FormalStarSeries c) r) * mk (0, algebraMap R (FormalStarSeries c) s)
        rw [mk_mul, zero_add, map_mul]
      map_zero' := by
        rw [map_zero]
        rfl
      map_add' := fun r s ↦ by
        change mk (0, algebraMap R (FormalStarSeries c) (r + s)) =
          mk (0, algebraMap R (FormalStarSeries c) r) + mk (0, algebraMap R (FormalStarSeries c) s)
        rw [mk_add, zero_add, pow_zero, one_mul, one_mul, map_add] }
    fun r z ↦ by
      rcases z with ⟨qz⟩
      refine Quotient.inductionOn qz fun ⟨k, f⟩ ↦ ?_
      change mk (0, algebraMap R (FormalStarSeries c) r) * mk (k, f) =
        mk (k, f) * mk (0, algebraMap R (FormalStarSeries c) r)
      simp [mk_mul, Algebra.commutes]

/-- Canonical `ℚ`-algebra structure on `FormalLaurentStar c` when `R` is a `ℚ`-algebra. -/
noncomputable instance instAlgebraRat [Algebra ℚ R] : Algebra ℚ (FormalLaurentStar c) :=
  RingHom.toAlgebra' ((algebraMap R (FormalLaurentStar c)).comp (algebraMap ℚ R)) fun q z ↦ by
    simp only [RingHom.comp_apply]
    exact Algebra.commutes _ z

/-- Scalar-tower compatibility `IsScalarTower ℚ R (FormalLaurentStar c)`. -/
instance instIsScalarTowerRat [Algebra ℚ R] : IsScalarTower ℚ R (FormalLaurentStar c) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end FormalLaurentStar

/-- Canonical `R`-algebra embedding of `ħ`-regular series `FormalStarSeries c` into
`FormalLaurentStar c`. -/
noncomputable def ofRegular : FormalStarSeries c →ₐ[R] FormalLaurentStar c where
  toFun f := FormalLaurentStar.mk (0, f)
  map_one' := by rfl
  map_mul' f g := by
    rw [FormalLaurentStar.mk_mul, zero_add]
  map_zero' := by rfl
  map_add' f g := by
    rw [FormalLaurentStar.mk_add, zero_add, pow_zero, one_mul, one_mul]
  commutes' _ := rfl

/-- Definitional unfolding of `ofRegular`. -/
theorem ofRegular_def (f : FormalStarSeries c) :
    ofRegular f = FormalLaurentStar.mk (0, f) := by
  rfl

/-- The canonical embedding `ofRegular : FormalStarSeries c →ₐ[R] FormalLaurentStar c` is
injective. -/
theorem ofRegular_injective : Function.Injective (ofRegular (c := c)) := fun f g h ↦ by
  simpa [ofRegular_def] using h

/-- Formal inverse parameter `ħ⁻¹` in `FormalLaurentStar c`. -/
noncomputable def invFormalParam : FormalLaurentStar c :=
  FormalLaurentStar.mk (1, 1)

/-- Definitional unfolding of `invFormalParam`. -/
theorem invFormalParam_def :
    (invFormalParam : FormalLaurentStar c) = FormalLaurentStar.mk (1, 1) := by
  rfl

@[simp, grind =]
theorem ofRegular_formalParam_mul_invFormalParam :
    ofRegular (FormalStarSeries.formalParam c) * invFormalParam = 1 := by
  rw [ofRegular_def, invFormalParam_def, FormalLaurentStar.mk_mul]
  change FormalLaurentStar.mk (1, FormalStarSeries.formalParam c * 1) = FormalLaurentStar.mk (0, 1)
  simp

@[simp, grind =]
theorem invFormalParam_mul_ofRegular_formalParam :
    invFormalParam * ofRegular (FormalStarSeries.formalParam c) = 1 := by
  rw [ofRegular_def, invFormalParam_def, FormalLaurentStar.mk_mul]
  change FormalLaurentStar.mk (1, 1 * FormalStarSeries.formalParam c) = FormalLaurentStar.mk (0, 1)
  simp

theorem commute_invFormalParam (z : FormalLaurentStar c) :
    Commute (invFormalParam : FormalLaurentStar c) z := by
  rw [invFormalParam_def]
  rcases z with ⟨q⟩
  refine Quotient.inductionOn q fun ⟨k, f⟩ ↦ ?_
  change FormalLaurentStar.mk (1, 1) * FormalLaurentStar.mk (k, f) =
    FormalLaurentStar.mk (k, f) * FormalLaurentStar.mk (1, 1)
  simp [add_comm]

@[simp, grind =]
theorem invFormalParam_pow_mul_ofRegular (k : ℕ) (f : FormalStarSeries c) :
    (invFormalParam : FormalLaurentStar c) ^ k * ofRegular f = FormalLaurentStar.mk (k, f) := by
  induction k with
  | zero => rw [pow_zero, one_mul, ofRegular_def]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, invFormalParam_def, FormalLaurentStar.mk_mul, one_mul,
      Nat.add_comm 1 k]

/-- Predicate asserting that `z : FormalLaurentStar c` has a well-defined `ħ → 0` regular
representative in `FormalStarSeries c`. -/
def IsRegularAtZero (z : FormalLaurentStar c) : Prop :=
  z ∈ Set.range (ofRegular (c := c))

/-- Definitional unfolding of `IsRegularAtZero`. -/
theorem isRegularAtZero_def (z : FormalLaurentStar c) :
    IsRegularAtZero z = (z ∈ Set.range (ofRegular (c := c))) := by
  rfl

@[simp]
theorem isRegularAtZero_ofRegular (f : FormalStarSeries c) :
    IsRegularAtZero (ofRegular f) :=
  ⟨f, rfl⟩

theorem IsRegularAtZero.add {z w : FormalLaurentStar c} (hz : IsRegularAtZero z)
    (hw : IsRegularAtZero w) : IsRegularAtZero (z + w) := by
  rcases hz with ⟨f, rfl⟩
  rcases hw with ⟨g, rfl⟩
  rw [← map_add]
  exact isRegularAtZero_ofRegular (f + g)

theorem IsRegularAtZero.sub {z w : FormalLaurentStar c} (hz : IsRegularAtZero z)
    (hw : IsRegularAtZero w) : IsRegularAtZero (z - w) := by
  rcases hz with ⟨f, rfl⟩
  rcases hw with ⟨g, rfl⟩
  rw [← map_sub]
  exact isRegularAtZero_ofRegular (f - g)

private theorem coeff_formalParam_pow_mul (k : ℕ) (g : FormalStarSeries c) (j : ℕ) :
    (FormalStarSeries.formalParam c ^ k * g).coeff j =
      if j < k then 0 else g.coeff (j - k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    rcases j with _ | j
    · simp
    · rw [FormalStarSeries.coeff_succ_formalParam_mul, ih j]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rw [Nat.succ_sub_succ_eq_sub]

/-- Exact characterization of `ħ`-regularity for a fraction `FormalLaurentStar.mk (k, f)`. -/
@[simp, grind =]
theorem isRegularAtZero_mk_iff (k : ℕ) (f : FormalStarSeries c) :
    IsRegularAtZero (FormalLaurentStar.mk (k, f)) ↔ ∀ j < k, f.coeff j = 0 := by
  refine ⟨fun ⟨g, hg⟩ j hj ↦ ?_, fun hf ↦ ?_⟩
  · have hg' : ofRegular g = FormalLaurentStar.mk (k, f) := hg
    rw [ofRegular_def, FormalLaurentStar.mk_eq_mk_iff, pow_zero, one_mul] at hg'
    have hmul : FormalStarSeries.formalParam c ^ k * g = f := hg'
    rw [← hmul, coeff_formalParam_pow_mul]
    split_ifs
    rfl
  · refine ⟨⟨PowerSeries.mk fun n ↦ f.coeff (n + k)⟩, ?_⟩
    have hg' : ofRegular ⟨PowerSeries.mk fun n ↦ f.coeff (n + k)⟩ =
        FormalLaurentStar.mk (k, f) := by
      rw [ofRegular_def, FormalLaurentStar.mk_eq_mk_iff, pow_zero, one_mul]
      change FormalStarSeries.formalParam c ^ k * ⟨PowerSeries.mk fun n ↦ f.coeff (n + k)⟩ = f
      refine FormalStarSeries.ext_coeff fun j ↦ ?_
      rw [coeff_formalParam_pow_mul]
      split_ifs with hj
      · exact (hf j hj).symm
      · simp [Nat.sub_add_cancel (Nat.le_of_not_lt hj)]
    exact hg'

/-- Polar singularity characterization: `FormalLaurentStar.mk (k, f)` fails to have a finite
`ħ → 0` limit if and only if some `ħ^j` coefficient of `f` with `j < k` is nonzero. -/
theorem not_isRegularAtZero_mk_iff (k : ℕ) (f : FormalStarSeries c) :
    ¬ IsRegularAtZero (FormalLaurentStar.mk (k, f)) ↔ ∃ j < k, f.coeff j ≠ 0 := by
  rw [isRegularAtZero_mk_iff]
  push Not
  rfl

/-- An `R`-algebra quantization isomorphism `Q : FormalStarSeries c ≃ₐ[R] Ops` induces a
central-regular quantization structure on `Ops` with parameter `Q (formalParam c)`. -/
theorem isCentralRegularQuantization_of_algEquiv {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) :
    ((FormalStarSeries.evalZero c).comp Q.symm.toAlgHom).IsCentralRegularQuantization
      (Q (FormalStarSeries.formalParam c)) := by
  rw [AlgHom.isCentralRegularQuantization_iff]
  refine ⟨Subalgebra.mem_center_iff.mpr fun x ↦ ?_, fun x y h ↦ ?_, fun a ↦ ?_, ?_⟩
  · rw [← Q.apply_symm_apply x, ← map_mul, ← map_mul, FormalStarSeries.formalParam_mul_comm]
  · apply Q.symm.injective
    apply FormalStarSeries.formalParam_mul_injective
    simpa only [map_mul, Q.symm_apply_apply] using congrArg Q.symm h
  · refine ⟨Q (FormalStarSeries.constLinear c a), ?_⟩
    simp
  · ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    change (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) (Q.symm x) = 0 ↔ _
    rw [← RingHom.mem_ker (f := (FormalStarSeries.evalZero c : FormalStarSeries c →+* P)),
      FormalStarSeries.ker_evalZero, Ideal.mem_span_singleton']
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨Q g, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨Q.symm y, ?_⟩⟩
    · rw [← map_mul, hg, Q.apply_symm_apply]
    · simpa only [map_mul, Q.symm_apply_apply] using congrArg Q.symm hy

/-- Divided operator adjoint derivation `ĝ ↦ κ • (Q(ħ))⁻¹ [f̂, ĝ]` on an operator algebra `Ops`
equipped with quantization isomorphism `Q`. -/
noncomputable def opAdDiv {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (x : Ops) :
    TauCeti.derivationLieAlgebra R Ops where
  val := κ • (isCentralRegularQuantization_of_algEquiv Q).commutatorDiv x
  property := TauCeti.mem_derivationLieAlgebra.mpr fun y z ↦ by
    simp only [LinearMap.smul_apply,
      (isCentralRegularQuantization_of_algEquiv Q).commutatorDiv_mul_right,
      smul_add, smul_mul_assoc, mul_smul_comm]

/-- Definitional unfolding of `opAdDiv`. -/
theorem opAdDiv_def {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (x y : Ops) :
    (opAdDiv Q κ x : Module.End R Ops) y =
      κ • (isCentralRegularQuantization_of_algEquiv Q).commutatorDiv x y := by
  rfl

@[simp, grind =]
theorem opAdDiv_apply {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (x y : Ops) :
    (opAdDiv Q κ x : Module.End R Ops) y =
      κ • (isCentralRegularQuantization_of_algEquiv Q).commutatorDiv x y := by
  rw [opAdDiv_def]

/-- Defining commutator relation `Q(ħ) * opAdDiv Q κ x y = κ • (x * y - y * x)`. -/
theorem quantize_formalParam_mul_opAdDiv {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (x y : Ops) :
    Q (FormalStarSeries.formalParam c) * (opAdDiv Q κ x : Module.End R Ops) y =
      κ • (x * y - y * x) := by
  rw [opAdDiv_apply, mul_smul_comm,
    (isCentralRegularQuantization_of_algEquiv Q).mul_commutatorDiv]

/-- First intertwining identity: `opAdDiv Q κ (Q f) ∘ Q = Q ∘ deformedHamVecField c κ f`. -/
theorem opAdDiv_apply_quantize {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (f g : FormalStarSeries c) :
    (opAdDiv Q κ (Q f) : Module.End R Ops) (Q g) =
      Q ((deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) g) := by
  apply (isCentralRegularQuantization_of_algEquiv Q).mul_injective
  dsimp only
  rw [quantize_formalParam_mul_opAdDiv, deformedHamVecField_apply,
    ← map_mul Q (FormalStarSeries.formalParam c),
    FormalStarSeries.formalParam_mul_deformedPoissonBracket]
  simp only [map_smul, map_sub, map_mul]

/-- Sequence of divided operator adjoint derivations generated by `Ghat : PowerSeries Ops`. -/
noncomputable def opAdDivSeq {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Ghat : PowerSeries Ops) :
    ℕ → TauCeti.derivationLieAlgebra R Ops :=
  fun m ↦ opAdDiv Q κ (PowerSeries.coeff m Ghat)

/-- Definitional unfolding of `opAdDivSeq`. -/
theorem opAdDivSeq_def {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Ghat : PowerSeries Ops) :
    opAdDivSeq Q κ Ghat = fun m ↦ opAdDiv Q κ (PowerSeries.coeff m Ghat) := by
  rfl

@[simp, grind =]
theorem opAdDivSeq_apply {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Ghat : PowerSeries Ops) (m : ℕ) :
    opAdDivSeq Q κ Ghat m = opAdDiv Q κ (PowerSeries.coeff m Ghat) := by
  rw [opAdDivSeq_def]

theorem opAdDivSeq_zero_of_constantCoeff_eq_zero {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) {Ghat : PowerSeries Ops}
    (hG : PowerSeries.constantCoeff Ghat = 0) :
    opAdDivSeq Q κ Ghat 0 = 0 := by
  refine TauCeti.derivationLieAlgebra.ext fun y ↦ ?_
  simp [opAdDivSeq_apply, opAdDiv_apply, hG]

/-- Exponentiated operator adjoint flow
`exp(ad_{Ĝ / (iħ)}) : PowerSeries Ops ≃ₐ[R] PowerSeries Ops`. -/
noncomputable def opAdFlow [Algebra ℚ R] {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Ghat : PowerSeries Ops)
    (hG : PowerSeries.constantCoeff Ghat = 0) :
    PowerSeries Ops ≃ₐ[R] PowerSeries Ops :=
  expSeriesDeriv (opAdDivSeq Q κ Ghat) (opAdDivSeq_zero_of_constantCoeff_eq_zero Q κ hG)

/-- Definitional unfolding of `opAdFlow`. -/
theorem opAdFlow_def [Algebra ℚ R] {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Ghat : PowerSeries Ops)
    (hG : PowerSeries.constantCoeff Ghat = 0) :
    opAdFlow Q κ Ghat hG =
      expSeriesDeriv (opAdDivSeq Q κ Ghat) (opAdDivSeq_zero_of_constantCoeff_eq_zero Q κ hG) := by
  rfl

/-- Second intertwining identity (single generator): `Q` intertwines `formalExpDeriv` of
`deformedHamVecField c κ f` with `formalExpDeriv` of `opAdDiv Q κ (Q f)`. -/
theorem map_quantize_formalExpDeriv [Algebra ℚ R] {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (f : FormalStarSeries c)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q : FormalStarSeries c →+* Ops)
        (PowerSeries.formalExpDeriv (deformedHamVecField c κ f) ψ) =
      PowerSeries.formalExpDeriv (opAdDiv Q κ (Q f))
        (PowerSeries.map (Q : FormalStarSeries c →+* Ops) ψ) :=
  PowerSeries.map_formalExpDeriv Q.toAlgHom (deformedHamVecField c κ f) (opAdDiv Q κ (Q f))
    (fun g ↦ (opAdDiv_apply_quantize Q κ f g).symm) ψ

/-- Second intertwining identity (perturbation series): `Q` intertwines `fuzzyFlow` with the
operator adjoint flow `opAdFlow`. -/
theorem map_quantize_fuzzyFlow [Algebra ℚ R] {Ops : Type*} [Ring Ops] [Algebra R Ops]
    (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Gstar : PowerSeries (FormalStarSeries c))
    (hG : PowerSeries.constantCoeff Gstar = 0) (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q : FormalStarSeries c →+* Ops) (fuzzyFlow c κ Gstar hG ψ) =
      opAdFlow Q κ (PowerSeries.map (Q : FormalStarSeries c →+* Ops) Gstar)
        (by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            RingHom.coe_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_zero])
        (PowerSeries.map (Q : FormalStarSeries c →+* Ops) ψ) := by
  rw [fuzzyFlow_def, opAdFlow_def]
  exact map_expSeriesDeriv Q.toAlgHom _ _ (fun m g ↦ by
    change Q ((deformedHamDerivSeq c κ Gstar m : Module.End R (FormalStarSeries c)) g) =
      (opAdDivSeq Q κ (PowerSeries.map (Q : FormalStarSeries c →+* Ops) Gstar) m :
        Module.End R Ops) (Q g)
    rw [deformedHamDerivSeq_apply, opAdDivSeq_apply, PowerSeries.coeff_map, RingHom.coe_coe,
      opAdDiv_apply_quantize]) ψ

variable (c) in
/-- Scaled `ħ⁻¹` generator series `(κ ħ⁻¹) G^⋆` in `PowerSeries (FormalLaurentStar c)`,
representing `G^⋆ / (iħ)` when `κ = (i)⁻¹`. -/
noncomputable def scaledEikonal (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) :
    PowerSeries (FormalLaurentStar c) :=
  PowerSeries.C (algebraMap R (FormalLaurentStar c) κ * invFormalParam) *
    PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) Gstar

/-- Definitional unfolding of `scaledEikonal`. -/
theorem scaledEikonal_def (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) :
    scaledEikonal c κ Gstar =
      PowerSeries.C (algebraMap R (FormalLaurentStar c) κ * invFormalParam) *
        PowerSeries.map
          (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) Gstar := by
  rfl

@[simp, grind =]
theorem coeff_scaledEikonal (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) (m : ℕ) :
    PowerSeries.coeff m (scaledEikonal c κ Gstar) =
      (algebraMap R (FormalLaurentStar c) κ * invFormalParam) *
        ofRegular (PowerSeries.coeff m Gstar) := by
  rw [scaledEikonal_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, RingHom.coe_coe]

@[simp, grind =]
theorem constantCoeff_scaledEikonal_of_eq_zero (κ : R)
    {Gstar : PowerSeries (FormalStarSeries c)} (hG : PowerSeries.constantCoeff Gstar = 0) :
    PowerSeries.constantCoeff (scaledEikonal c κ Gstar) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaledEikonal]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_zero, mul_zero]

section HadamardLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem comm_scaled_ofRegular (κ : R) (a b : FormalStarSeries c) :
    ((algebraMap R (FormalLaurentStar c) κ * invFormalParam) * ofRegular a) * ofRegular b -
      ofRegular b * ((algebraMap R (FormalLaurentStar c) κ * invFormalParam) * ofRegular a) =
      ofRegular ((deformedHamVecField c κ a : Module.End R (FormalStarSeries c)) b) := by
  have hz : Commute (algebraMap R (FormalLaurentStar c) κ * invFormalParam) (ofRegular b) :=
    Commute.mul_left (Algebra.commute_algebraMap_left κ (ofRegular b))
      (commute_invFormalParam (ofRegular b))
  have h1 :
      ((algebraMap R (FormalLaurentStar c) κ * invFormalParam) * ofRegular a) * ofRegular b -
        ofRegular b * ((algebraMap R (FormalLaurentStar c) κ * invFormalParam) * ofRegular a) =
      invFormalParam * (algebraMap R (FormalLaurentStar c) κ * ofRegular (a * b - b * a)) := by
    rw [mul_assoc _ (ofRegular a) (ofRegular b), ← mul_assoc (ofRegular b), ← hz.eq,
      mul_assoc _ (ofRegular b) (ofRegular a), ← mul_sub, ← map_mul, ← map_mul, ← map_sub]
    rw [(Algebra.commute_algebraMap_left κ invFormalParam).eq, mul_assoc]
  rw [h1, ← Algebra.smul_def, ← AlgHom.map_smul_of_tower,
    ← FormalStarSeries.formalParam_mul_deformedPoissonBracket, map_mul, ← mul_assoc,
    invFormalParam_mul_ofRegular_formalParam, one_mul, deformedHamVecField_apply]

/-- Hadamard conjugation in `PowerSeries (FormalLaurentStar c)`: conjugating any `ħ`-regular
observable series `ψ` by `PowerSeries.formalExp (scaledEikonal c κ Gstar)` cancels all `ħ⁻¹`
poles and reproduces `ofRegular (fuzzyFlow c κ Gstar hG ψ)`. -/
theorem formalExp_scaledEikonal_conj [Algebra ℚ R] (κ : R)
    (Gstar : PowerSeries (FormalStarSeries c)) (hG : PowerSeries.constantCoeff Gstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.formalExp (scaledEikonal c κ Gstar) *
        PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) ψ *
        PowerSeries.formalExp (-scaledEikonal c κ Gstar) =
      PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
        (fuzzyFlow c κ Gstar hG ψ) := by
  have h0 : PowerSeries.constantCoeff (scaledEikonal c κ Gstar) = 0 :=
    constantCoeff_scaledEikonal_of_eq_zero κ hG
  rw [PowerSeries.formalExp_mul_conj_formalExp_neg (A := FormalLaurentStar c) h0]
  have had_pow : ∀ (k : ℕ) (f : PowerSeries (FormalStarSeries c)),
      (((LieAlgebra.ad ℚ (PowerSeries (FormalLaurentStar c)) (scaledEikonal c κ Gstar)) ^ k)
        (PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) f)) =
      PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
        (((seriesDeriv (deformedHamDerivSeq c κ Gstar) :
          Module.End R (PowerSeries (FormalStarSeries c))) ^ k) f) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp,
        LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
      ext n
      simp only [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_map, RingHom.coe_coe,
        coeff_scaledEikonal, coeff_seriesDeriv, map_sum, deformedHamDerivSeq_apply]
      have hswap :
          (∑ ij ∈ Finset.antidiagonal n,
            ofRegular (PowerSeries.coeff ij.1
              (((seriesDeriv (deformedHamDerivSeq c κ Gstar) :
                Module.End R (PowerSeries (FormalStarSeries c))) ^ k) f)) *
              (algebraMap R (FormalLaurentStar c) κ * invFormalParam *
                ofRegular (PowerSeries.coeff ij.2 Gstar))) =
          ∑ ij ∈ Finset.antidiagonal n,
            ofRegular (PowerSeries.coeff ij.2
              (((seriesDeriv (deformedHamDerivSeq c κ Gstar) :
                Module.End R (PowerSeries (FormalStarSeries c))) ^ k) f)) *
              (algebraMap R (FormalLaurentStar c) κ * invFormalParam *
                ofRegular (PowerSeries.coeff ij.1 Gstar)) := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        rfl
      rw [hswap, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ij _ ↦ comm_scaled_ofRegular κ _ _
  ext n
  rw [PowerSeries.coeff_formalExpAd, PowerSeries.coeff_map, coeff_fuzzyFlow, RingHom.coe_coe,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [had_pow k ψ, PowerSeries.coeff_map, RingHom.coe_coe, AlgHom.map_smul_of_tower,
    Algebra.smul_def]
  rfl

end HadamardLaurent

end LaurentAndIntertwiners

end Papers.arxiv_2512_23100
