module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Spectrality of Prime Size
   Tiles", arXiv:2509.23752v7, https://arxiv.org/abs/2509.23752v7. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteSpectralSet.Basic
public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.GroupTheory.Complement

/-!
# Preliminaries: Discrete Torus Fourier Analysis, Tilings, and Spectral Sets

Definitions and foundational Fourier identities for multisets, tilings, and spectral sets on
$\mathbb{Z}_n^d$ (`Fin d → ZMod n`) and $\mathbb{Z}^d$ (`Fin d → ℤ`) from Sections 1–2 of
`arXiv:2509.23752v7`:

Formalization notes: None.

- Complex torus additive characters `piComplexAddChar` (induced by `ZMod.piCircleAddChar`) and
  Pontryagin self-duality `piComplexAddCharEquiv`, multiset indicators `multisetInd`,
  `multisetIndC`, `setIndC`, discrete torus Fourier transform `torusHat` (including multiset
  Minkowski sum multiplicativity `torusHat_multisetAdd`), zero set `zeroSet`, support
  `supportSet`, and difference set `diffSet`.
- Canonical tiling and spectral predicates `IsTorusTilingPair` (`AddSubgroup.IsComplement`) and
  `IsTorusSpectralPair` (`AddChar.IsDiscreteSpectralPair` via `ZMod.piCircleAddChar`) on
  $\mathbb{Z}_n^d$, with their Fourier characterizations `isTorusSpectralPair_iff` (Equation (2))
  and `isTorusTilingPair_iff` (Equation (3)).
- Orthogonal subgroups `perpSubgroup`, the Poisson summation formula `poisson_summation_subgroup`
  (Equation (4)), and the Donoho–Stark uncertainty principle `uncertainty_principle` (Equation (1))
  on $\mathbb{Z}_n^d$.
- Canonical lattice tilings `IsLatticeTilingPair` (`AddSubgroup.IsComplement`), `IsLatticeTile`,
  lattice spectral sets `IsLatticeSpectral` (`AddChar.IsDiscreteSpectralSet`), frequency
  characterization `isLatticeSpectral_iff_exists_freq`, and lifting
  `isLatticeSpectral_of_isTorusSpectralPair` from $\mathbb{Z}_n^d$ to $\mathbb{Z}^d$.
-/

@[expose] public section

open scoped BigOperators Pointwise
open PaperLib

namespace Papers.arxiv_2509_23752

/-! ### Canonical Complex Additive Characters on `Fin d → ZMod n` -/

section PiComplexAddChar

/-- Complex-valued canonical additive character on $\mathbb{Z}_n^d$ induced by
`ZMod.piCircleAddChar`, mapping $x \mapsto e^{2\pi i \langle \xi, x \rangle / n}$. -/
noncomputable def piComplexAddChar (n : ℕ) [NeZero n] {d : ℕ} (ξ : Fin d → ZMod n) :
    AddChar (Fin d → ZMod n) ℂ where
  toFun x := (ZMod.piCircleAddChar ξ x : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Function-level definitional equation for `piComplexAddChar`. -/
theorem piComplexAddChar_def (n : ℕ) [NeZero n] {d : ℕ} (ξ : Fin d → ZMod n) :
    (piComplexAddChar n ξ : (Fin d → ZMod n) → ℂ) =
      fun x ↦ (ZMod.piCircleAddChar ξ x : ℂ) := rfl

/-- Pointwise evaluation formula for `piComplexAddChar`. -/
@[simp, grind =]
theorem piComplexAddChar_apply (n : ℕ) [NeZero n] {d : ℕ} (ξ x : Fin d → ZMod n) :
    piComplexAddChar n ξ x = (ZMod.piCircleAddChar ξ x : ℂ) := rfl

/-- Explicit exponential sum formula for `piComplexAddChar`. -/
theorem piComplexAddChar_eq_exp (n : ℕ) [NeZero n] {d : ℕ} (ξ x : Fin d → ZMod n) :
    piComplexAddChar n ξ x =
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i : Fin d, (ξ i).val * (x i).val : ℕ) : ℂ) / (n : ℂ)) := by
  have hsum : ∑ i : Fin d, ξ i * x i =
      ((∑ i : Fin d, (ξ i).val * (x i).val : ℕ) : ZMod n) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [piComplexAddChar_apply, ZMod.piCircleAddChar_apply, hsum, ZMod.toCircle_natCast]

/-- The zero frequency induces the trivial character `0` on `Fin d → ZMod n`. -/
@[simp]
theorem piComplexAddChar_zero_left (n : ℕ) [NeZero n] {d : ℕ} :
    piComplexAddChar (d := d) n 0 = 0 := by
  ext x; simp

/-- Every canonical complex torus character evaluates to `1` at `0`. -/
theorem piComplexAddChar_zero_right (n : ℕ) [NeZero n] {d : ℕ} (ξ : Fin d → ZMod n) :
    piComplexAddChar n ξ 0 = 1 := by simp

/-- Additivity of `piComplexAddChar` in the frequency argument. -/
theorem piComplexAddChar_add_left (n : ℕ) [NeZero n] {d : ℕ} (ξ₁ ξ₂ : Fin d → ZMod n) :
    piComplexAddChar n (ξ₁ + ξ₂) = piComplexAddChar n ξ₁ + piComplexAddChar n ξ₂ := by
  ext x; simp [ZMod.piCircleAddChar_add, AddChar.add_apply]

/-- Negation equivariance of `piComplexAddChar` in the frequency argument. -/
theorem piComplexAddChar_neg_left (n : ℕ) [NeZero n] {d : ℕ} (ξ : Fin d → ZMod n) :
    piComplexAddChar n (-ξ) = -piComplexAddChar n ξ :=
  eq_neg_of_add_eq_zero_left
    (by rw [← piComplexAddChar_add_left, neg_add_cancel, piComplexAddChar_zero_left])

/-- Symmetry of the discrete torus character pairing. -/
theorem piComplexAddChar_symm (n : ℕ) [NeZero n] {d : ℕ} (ξ x : Fin d → ZMod n) :
    piComplexAddChar n ξ x = piComplexAddChar n x ξ := by
  simp only [piComplexAddChar_apply, ZMod.piCircleAddChar_apply]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Injectivity of `piComplexAddChar n`. -/
theorem piComplexAddChar_injective (n : ℕ) [NeZero n] {d : ℕ} :
    Function.Injective (piComplexAddChar (d := d) n) :=
  fun _ _ h ↦ ZMod.piCircleAddChar_injective
    (by ext1 x; exact Circle.ext (DFunLike.congr_fun h x))

/-- Surjectivity of `piComplexAddChar n`. -/
theorem piComplexAddChar_surjective (n : ℕ) [NeZero n] {d : ℕ} :
    Function.Surjective (piComplexAddChar (d := d) n) := by
  intro χ
  let χ₀ : AddChar (Fin d → ZMod n) Circle :=
    { toFun := fun x ↦ ⟨χ x, mem_sphere_zero_iff_norm.mpr (χ.norm_apply x)⟩
      map_zero_eq_one' := Subtype.ext χ.map_zero_eq_one
      map_add_eq_mul' := fun x y ↦ Subtype.ext (χ.map_add_eq_mul x y) }
  obtain ⟨ξ, hξ⟩ := ZMod.piCircleAddChar_surjective χ₀
  exact ⟨ξ, by ext x; exact congrArg (fun ψ : AddChar (Fin d → ZMod n) Circle ↦ (ψ x : ℂ)) hξ⟩

/-- Complex conjugation negates the frequency argument of `piComplexAddChar`. -/
theorem star_piComplexAddChar (n : ℕ) [NeZero n] {d : ℕ} (ξ x : Fin d → ZMod n) :
    star (piComplexAddChar n ξ x) = piComplexAddChar n (-ξ) x := by
  rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
  simp only [piComplexAddChar_apply, ZMod.piCircleAddChar_apply, Pi.neg_apply, mul_neg, neg_mul]

/-- Every value of `piComplexAddChar` has complex norm `1`. -/
theorem norm_piComplexAddChar (n : ℕ) [NeZero n] {d : ℕ} (ξ x : Fin d → ZMod n) :
    ‖piComplexAddChar n ξ x‖ = 1 :=
  (piComplexAddChar n ξ).norm_apply x

/-- Pontryagin self-duality isomorphism `(Fin d → ZMod n) ≃+ AddChar (Fin d → ZMod n) ℂ`. -/
noncomputable def piComplexAddCharEquiv (n : ℕ) [NeZero n] (d : ℕ) :
    (Fin d → ZMod n) ≃+ AddChar (Fin d → ZMod n) ℂ where
  toFun := piComplexAddChar n
  invFun χ := (piComplexAddChar_surjective n χ).choose
  left_inv _ := piComplexAddChar_injective n (piComplexAddChar_surjective n _).choose_spec
  right_inv χ := (piComplexAddChar_surjective n χ).choose_spec
  map_add' := piComplexAddChar_add_left n

/-- Evaluation of `piComplexAddCharEquiv` agrees with `piComplexAddChar`. -/
@[simp, grind =]
theorem piComplexAddCharEquiv_apply (n : ℕ) [NeZero n] (d : ℕ) (ξ : Fin d → ZMod n) :
    piComplexAddCharEquiv n d ξ = piComplexAddChar n ξ := rfl

end PiComplexAddChar

/-! ### Multisets, Indicators, Difference Sets, and Fourier Transform on `ZMod n` -/

section TorusFourier

variable {d n : ℕ}

/-- Multiplicity indicator function $\mathbf{1}_A \colon \mathbb{Z}_n^d \to \mathbb{N}$ of a
multiset $A$ on $\mathbb{Z}_n^d$. -/
def multisetInd (A : Multiset (Fin d → ZMod n)) (x : Fin d → ZMod n) : ℕ := A.count x

/-- Definitional equation for `multisetInd`. -/
theorem multisetInd_def (A : Multiset (Fin d → ZMod n)) :
    multisetInd A = fun x ↦ A.count x := rfl

/-- Pointwise evaluation for `multisetInd`. -/
@[simp, grind =]
theorem multisetInd_apply (A : Multiset (Fin d → ZMod n)) (x : Fin d → ZMod n) :
    multisetInd A x = A.count x := rfl

/-- Complex-valued multiplicity indicator $\mathbf{1}_A \colon \mathbb{Z}_n^d \to \mathbb{C}$ of a
multiset $A$ on $\mathbb{Z}_n^d$. -/
def multisetIndC (A : Multiset (Fin d → ZMod n)) (x : Fin d → ZMod n) : ℂ := (A.count x : ℂ)

/-- Definitional equation for `multisetIndC`. -/
theorem multisetIndC_def (A : Multiset (Fin d → ZMod n)) :
    multisetIndC A = fun x ↦ (A.count x : ℂ) := rfl

/-- Pointwise evaluation for `multisetIndC`. -/
@[simp, grind =]
theorem multisetIndC_apply (A : Multiset (Fin d → ZMod n)) (x : Fin d → ZMod n) :
    multisetIndC A x = (A.count x : ℂ) := rfl

/-- Complex indicator function $\mathbf{1}_A \colon \mathbb{Z}_n^d \to \mathbb{C}$ of a finite
subset $A \subseteq \mathbb{Z}_n^d$. -/
def setIndC [DecidableEq (Fin d → ZMod n)] (A : Finset (Fin d → ZMod n))
    (x : Fin d → ZMod n) : ℂ := if x ∈ A then 1 else 0

/-- Definitional equation for `setIndC`. -/
theorem setIndC_def [DecidableEq (Fin d → ZMod n)] (A : Finset (Fin d → ZMod n)) :
    setIndC A = fun x ↦ if x ∈ A then 1 else 0 := rfl

/-- Pointwise evaluation for `setIndC`. -/
@[simp, grind =]
theorem setIndC_apply [DecidableEq (Fin d → ZMod n)] (A : Finset (Fin d → ZMod n))
    (x : Fin d → ZMod n) : setIndC A x = if x ∈ A then 1 else 0 := rfl

/-- Coincidence between `setIndC A` and `multisetIndC A.val`. -/
theorem setIndC_eq_multisetIndC [inst : DecidableEq (Fin d → ZMod n)]
    (A : Finset (Fin d → ZMod n)) : setIndC A = multisetIndC A.val := by
  obtain rfl := Subsingleton.elim inst (fun a b ↦ Fintype.decidablePiFintype a b)
  ext x; rw [setIndC_apply, multisetIndC_apply]
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte, Multiset.count_eq_one_of_mem A.nodup hx, Nat.cast_one]
  · simp only [hx, ↓reduceIte, Multiset.count_eq_zero.mpr hx, Nat.cast_zero]

/-- Zero set $Z(f) = \{x : f(x) = 0\}$ of a complex-valued function $f$. -/
def zeroSet {α : Type*} (f : α → ℂ) : Set α := {x | f x = 0}

/-- Definitional equation for `zeroSet`. -/
theorem zeroSet_def {α : Type*} (f : α → ℂ) : zeroSet f = {x | f x = 0} := rfl

/-- Membership characterization for `zeroSet`. -/
@[simp, grind =]
theorem mem_zeroSet_iff {α : Type*} (f : α → ℂ) (x : α) : x ∈ zeroSet f ↔ f x = 0 := Iff.rfl

/-- Support finset $\mathrm{supp}(f) = \{x : f(x) \ne 0\}$ on a finite type. -/
noncomputable def supportSet {α : Type*} [Fintype α] (f : α → ℂ) : Finset α := by
  classical exact Finset.univ.filter fun x ↦ f x ≠ 0

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
theorem mem_supportSet_iff {α : Type*} [Fintype α] (f : α → ℂ) (x : α) :
    x ∈ supportSet f ↔ f x ≠ 0 := by classical simp [supportSet]

/-- Cardinality relation between `supportSet f` and `(Function.support f).ncard`. -/
theorem card_supportSet_eq_ncard {α : Type*} [Fintype α] (f : α → ℂ) :
    (supportSet f).card = (Function.support f).ncard := by
  classical
  have hcoe : (supportSet f : Set α) = Function.support f := by ext x; simp
  rw [← Set.ncard_coe_finset (supportSet f), hcoe]

/-- Difference set $\Delta S = \{s - s' : s, s' \in S,\; s \ne s'\}$ of a finite subset $S$ of an
additive group. -/
def diffSet {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) : Finset G :=
  (S.offDiag).image fun p ↦ p.1 - p.2

/-- Definitional equation for `diffSet`. -/
theorem diffSet_def {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :
    diffSet S = (S.offDiag).image fun p ↦ p.1 - p.2 := rfl

/-- Membership characterization for `diffSet`. -/
@[simp, grind =]
theorem mem_diffSet_iff {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (x : G) :
    x ∈ diffSet S ↔ ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ s - s' = x := by
  simp only [diffSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  exact ⟨fun ⟨s, s', ⟨hs, hs', hne⟩, heq⟩ ↦ ⟨s, hs, s', hs', hne, heq⟩,
    fun ⟨s, hs, s', hs', hne, heq⟩ ↦ ⟨s, s', ⟨hs, hs', hne⟩, heq⟩⟩

/-- For a finite additive group $G$, $\Delta G = G \setminus \{0\}$. -/
theorem mem_diffSet_univ_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (x : G) :
    x ∈ diffSet (Finset.univ : Finset G) ↔ x ≠ 0 := by
  rw [mem_diffSet_iff]
  constructor
  · rintro ⟨_, _, _, _, hne, rfl⟩; exact sub_ne_zero.mpr hne
  · intro hx; exact ⟨x, Finset.mem_univ x, 0, Finset.mem_univ 0, hx, sub_zero x⟩

/-- Discrete Fourier transform $\widehat{f}(\xi) = \sum_{x \in \mathbb{Z}_n^d} f(x)\,
e^{2\pi i \langle x, \xi \rangle / n}$ on $\mathbb{Z}_n^d$. -/
noncomputable def torusHat (n : ℕ) [NeZero n] {d : ℕ} (f : (Fin d → ZMod n) → ℂ)
    (ξ : Fin d → ZMod n) : ℂ := ∑ x : Fin d → ZMod n, f x * piComplexAddChar n ξ x

/-- Definitional equation for `torusHat`. -/
theorem torusHat_def (n : ℕ) [NeZero n] {d : ℕ} (f : (Fin d → ZMod n) → ℂ) :
    torusHat n f = fun ξ ↦ ∑ x : Fin d → ZMod n, f x * piComplexAddChar n ξ x := rfl

/-- Pointwise evaluation for `torusHat`. -/
@[simp, grind =]
theorem torusHat_apply (n : ℕ) [NeZero n] {d : ℕ} (f : (Fin d → ZMod n) → ℂ)
    (ξ : Fin d → ZMod n) :
    torusHat n f ξ = ∑ x : Fin d → ZMod n, f x * piComplexAddChar n ξ x := rfl

variable [NeZero n]

/-- Explicit exponential sum formula for `torusHat`. -/
theorem torusHat_eq_sum_exp (f : (Fin d → ZMod n) → ℂ) (ξ : Fin d → ZMod n) :
    torusHat n f ξ =
      ∑ x : Fin d → ZMod n,
        f x * Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin d, (x i).val * (ξ i).val : ℕ) : ℂ) / (n : ℂ)) := by
  rw [torusHat_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [piComplexAddChar_symm, piComplexAddChar_eq_exp]

/-- Relation between `torusHat` and `AddChar.dft`. -/
theorem torusHat_eq_addCharDft (f : (Fin d → ZMod n) → ℂ) (ξ : Fin d → ZMod n) :
    torusHat n f ξ = AddChar.dft f (piComplexAddChar n (-ξ)) := by
  rw [torusHat_apply, AddChar.dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, ← RCLike.star_def,
    star_piComplexAddChar, neg_neg, mul_comm]

/-- Evaluation of `torusHat` at frequency `0`. -/
theorem torusHat_zero (f : (Fin d → ZMod n) → ℂ) :
    torusHat n f 0 = ∑ x : Fin d → ZMod n, f x := by simp [torusHat_apply]

/-- Additivity of `torusHat`. -/
theorem torusHat_add (f g : (Fin d → ZMod n) → ℂ) :
    torusHat n (f + g) = torusHat n f + torusHat n g := by
  ext ξ; simp [torusHat_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `torusHat`. -/
theorem torusHat_sub (f g : (Fin d → ZMod n) → ℂ) :
    torusHat n (f - g) = torusHat n f - torusHat n g := by
  ext ξ; simp [torusHat_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `torusHat`. -/
theorem torusHat_smul (c : ℂ) (f : (Fin d → ZMod n) → ℂ) :
    torusHat n (c • f) = c • torusHat n f := by
  ext ξ; simp [torusHat_apply, Finset.mul_sum, mul_assoc]

/-- Evaluation of `torusHat (multisetIndC A)` at frequency `0` equals `A.card`. -/
theorem torusHat_multisetIndC_zero (A : Multiset (Fin d → ZMod n)) :
    torusHat n (multisetIndC A) 0 = (A.card : ℂ) := by
  classical
  rw [torusHat_zero]; simp only [multisetIndC_apply, ← Nat.cast_sum]
  congr 1; rw [Multiset.sum_count_eq_card fun a _ ↦ Finset.mem_univ a]

/-- Evaluation of `torusHat (setIndC A)` at frequency `0` equals `A.card`. -/
theorem torusHat_setIndC_zero [DecidableEq (Fin d → ZMod n)] (A : Finset (Fin d → ZMod n)) :
    torusHat n (setIndC A) 0 = (A.card : ℂ) := by
  rw [setIndC_eq_multisetIndC, torusHat_multisetIndC_zero]; rfl

/-- Fourier transform of the constant function `1` on $\mathbb{Z}_n^d$. -/
theorem torusHat_one (ξ : Fin d → ZMod n) :
    torusHat n (fun _ : Fin d → ZMod n ↦ (1 : ℂ)) ξ = if ξ = 0 then (n : ℂ) ^ d else 0 := by
  have h1 : (fun _ : Fin d → ZMod n ↦ (1 : ℂ)) = setIndC Finset.univ := by ext x; simp
  by_cases hξ : ξ = 0
  · subst hξ; rw [h1, torusHat_setIndC_zero, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Nat.cast_pow]; simp only [↓reduceIte]
  · simp only [hξ, ↓reduceIte, torusHat_eq_addCharDft]
    have hsum : AddChar.dft (fun _ : Fin d → ZMod n ↦ (1 : ℂ)) (piComplexAddChar n (-ξ)) =
        ∑ x : Fin d → ZMod n, piComplexAddChar n (-ξ) x := by
      simp only [AddChar.dft_apply, smul_eq_mul, mul_one]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ ↦ rfl
    rw [hsum]; refine AddChar.sum_eq_zero_of_ne_one fun hone ↦ ?_
    have h0 : piComplexAddChar n (-ξ) = 0 := by ext x; exact DFunLike.congr_fun hone x
    rw [← piComplexAddChar_zero_left (d := d) n] at h0
    exact hξ (neg_eq_zero.mp (piComplexAddChar_injective n h0))

/-- Zero set of $\widehat{\mathbf{1}_{\mathbb{Z}_n^d}}$ is $\mathbb{Z}_n^d \setminus \{0\}$. -/
theorem zeroSet_torusHat_one :
    zeroSet (torusHat n (fun _ : Fin d → ZMod n ↦ (1 : ℂ))) = {ξ | ξ ≠ 0} := by
  ext ξ; rw [mem_zeroSet_iff, torusHat_one]
  by_cases hξ : ξ = 0
  · subst hξ; simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]
  · simp [hξ]

/-- Fourier inversion on $\mathbb{Z}_n^d$ for `torusHat`. -/
theorem torusHat_inversion (f : (Fin d → ZMod n) → ℂ) (x : Fin d → ZMod n) :
    ((n : ℂ) ^ d)⁻¹ *
        ∑ ξ : Fin d → ZMod n, torusHat n f ξ * piComplexAddChar n (-ξ) x = f x := by
  have hidft := congrFun (AddChar.dftInv_dft f) x
  rw [AddChar.dftInv_apply, smul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow] at hidft
  simp_rw [smul_eq_mul] at hidft
  refine Eq.trans ?_ hidft; congr 1
  let e : (Fin d → ZMod n) ≃ AddChar (Fin d → ZMod n) ℂ :=
    (Equiv.neg (Fin d → ZMod n)).trans (piComplexAddCharEquiv n d).toEquiv
  refine Fintype.sum_equiv e _ _ fun ξ ↦ ?_
  rw [torusHat_eq_addCharDft, mul_comm]; rfl

/-- Injectivity of `torusHat` on $(\mathbb{Z}_n^d \to \mathbb{C})$. -/
theorem torusHat_injective : Function.Injective (torusHat n (d := d)) := fun f g hfg ↦ by
  ext x; rw [← torusHat_inversion f x, ← torusHat_inversion g x, hfg]

/-- Convolution on $\mathbb{Z}_n^d$ and its Fourier transform under `torusHat`. -/
theorem torusHat_conv (f g : (Fin d → ZMod n) → ℂ) (ξ : Fin d → ZMod n) :
    torusHat n (fun x ↦ ∑ y : Fin d → ZMod n, f y * g (x - y)) ξ =
      torusHat n f ξ * torusHat n g ξ := by
  have hconv : (fun x : Fin d → ZMod n ↦ ∑ y : Fin d → ZMod n, f y * g (x - y)) =
      AddChar.discreteConv f g := funext fun x ↦ (AddChar.discreteConv_apply f g x).symm
  rw [hconv, torusHat_eq_addCharDft, torusHat_eq_addCharDft, torusHat_eq_addCharDft,
    AddChar.dft_discreteConv_apply]

private lemma torusHat_multisetIndC_eq_sum (M : Multiset (Fin d → ZMod n)) (ξ : Fin d → ZMod n) :
    torusHat n (multisetIndC M) ξ = (M.map fun a ↦ piComplexAddChar n ξ a).sum := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp [torusHat_apply]
  | @cons a M ih =>
    have hadd : multisetIndC (a ::ₘ M) =
        multisetIndC M + fun x ↦ if x = a then (1 : ℂ) else 0 := by
      ext x; simp only [multisetIndC_apply, Multiset.count_cons, Pi.add_apply]
      split_ifs with h <;> simp [h]
    rw [hadd, torusHat_add, Pi.add_apply, ih, Multiset.map_cons, Multiset.sum_cons, torusHat_apply]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Multiplicativity of `torusHat` under multiset Minkowski sum $A + B$. -/
theorem torusHat_multisetAdd (A B : Multiset (Fin d → ZMod n)) (ξ : Fin d → ZMod n) :
    torusHat n (multisetIndC ((A.product B).map fun p ↦ p.1 + p.2)) ξ =
      torusHat n (multisetIndC A) ξ * torusHat n (multisetIndC B) ξ := by
  rw [torusHat_multisetIndC_eq_sum, torusHat_multisetIndC_eq_sum, torusHat_multisetIndC_eq_sum]
  induction A using Multiset.induction_on with
  | empty => simp [Multiset.product]
  | @cons a A ih =>
    rw [show (a ::ₘ A).product B = (a ::ₘ A) ×ˢ B from rfl, Multiset.cons_product,
      Multiset.map_add, Multiset.map_add, Multiset.sum_add, show A ×ˢ B = A.product B from rfl, ih,
      Multiset.map_cons, Multiset.sum_cons, add_mul]
    congr 1; rw [Multiset.map_map, Multiset.map_map]; simp only [Function.comp_def]
    rw [show (fun x ↦ piComplexAddChar n ξ (a + x)) =
        fun x ↦ piComplexAddChar n ξ a * piComplexAddChar n ξ x from
      funext fun x ↦ AddChar.map_add_eq_mul (piComplexAddChar n ξ) a x, Multiset.sum_map_mul_left]

end TorusFourier

/-! ### Spectral Pairs and Tiling Pairs on `ZMod n` (Equations (2) and (3)) -/

section TorusTilingAndSpectral

variable {d n : ℕ}

private lemma isComplement_iff_partition {G : Type*} [AddCommGroup G] (A : Finset G) (B : Set G) :
    AddSubgroup.IsComplement (A : Set G) B ↔
      (∀ x : G, ∃ b ∈ B, x ∈ (fun a ↦ a + b) '' (A : Set G)) ∧
      Set.PairwiseDisjoint B (fun b ↦ (fun a ↦ a + b) '' (A : Set G)) := by
  rw [AddSubgroup.isComplement_iff_existsUnique]
  constructor
  · intro ht; refine ⟨fun x ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
    · obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := ht x; exact ⟨b, hb, a, ha, hab⟩
    · change Disjoint ((fun a ↦ a + b₁) '' (A : Set G)) ((fun a ↦ a + b₂) '' (A : Set G))
      rw [Set.disjoint_left]; rintro x ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, h2⟩
      obtain ⟨_, _, huniq⟩ := ht (a₁ + b₁)
      exact hne (congrArg (fun p : A × B ↦ p.2.1)
        ((huniq ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ rfl).trans (huniq ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h2).symm))
  · rintro ⟨hcov, hdisj⟩ x; obtain ⟨b, hb, a, ha, hab⟩ := hcov x
    refine ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩
    have hbb' : b = b' := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hb hb' hne) ⟨a, ha, hab⟩ ⟨a', ha', hab'⟩
    subst hbb'; obtain rfl : a = a' := add_right_cancel (hab.trans hab'.symm); rfl

/-- Tiling pair $(A, B)$ on $\mathbb{Z}_n^d$: every element of $\mathbb{Z}_n^d$ decomposes uniquely
as $a + b$ with $a \in A$ and $b \in B$. -/
public abbrev IsTorusTilingPair (A B : Finset (Fin d → ZMod n)) : Prop :=
  AddSubgroup.IsComplement (A : Set (Fin d → ZMod n)) (B : Set (Fin d → ZMod n))

/-- Definitional characterization of `IsTorusTilingPair`. -/
theorem isTorusTilingPair_def (d n : ℕ) (A B : Finset (Fin d → ZMod n)) :
    IsTorusTilingPair A B ↔ ∀ x : Fin d → ZMod n, ∃! p : A × B, p.1.1 + p.2.1 = x :=
  AddSubgroup.isComplement_iff_existsUnique

/-- Partition characterization of `IsTorusTilingPair`: $\{A + b\}_{b \in B}$ partitions
$\mathbb{Z}_n^d$. -/
theorem isTorusTilingPair_iff_partition (A B : Finset (Fin d → ZMod n)) :
    IsTorusTilingPair A B ↔
      (∀ x : Fin d → ZMod n, ∃ b ∈ B, x ∈ (fun a ↦ a + b) '' (A : Set (Fin d → ZMod n))) ∧
      Set.PairwiseDisjoint (B : Set (Fin d → ZMod n))
        (fun b ↦ (fun a ↦ a + b) '' (A : Set (Fin d → ZMod n))) :=
  isComplement_iff_partition A (B : Set (Fin d → ZMod n))

variable [NeZero n]

/-- Spectral pair $(A, S)$ on $\mathbb{Z}_n^d$: the unitary characters
$\{x \mapsto e^{2\pi i \langle s, x \rangle / n}\}_{s \in S}$ form a discrete spectral pair
on $\ell^2(A)$. -/
public abbrev IsTorusSpectralPair (A S : Finset (Fin d → ZMod n)) : Prop :=
  AddChar.IsDiscreteSpectralPair (A : Set (Fin d → ZMod n))
    (ZMod.piCircleAddChar '' (S : Set (Fin d → ZMod n)))

/-- Definitional equation for `IsTorusSpectralPair`. -/
theorem isTorusSpectralPair_def (A S : Finset (Fin d → ZMod n)) :
    IsTorusSpectralPair A S ↔
      ∃ hA : (A : Set (Fin d → ZMod n)).Finite, (A : Set (Fin d → ZMod n)).Nonempty ∧
        (ZMod.piCircleAddChar '' (S : Set (Fin d → ZMod n))).Finite ∧
        ∃ b : HilbertBasis (ZMod.piCircleAddChar '' (S : Set (Fin d → ZMod n))) ℂ
            (lp (fun _ : (A : Set (Fin d → ZMod n)) ↦ ℂ) 2),
          ∀ χ : ZMod.piCircleAddChar '' (S : Set (Fin d → ZMod n)),
            b χ = AddChar.normalizedCharLp (A : Set (Fin d → ZMod n)) hA χ.1 :=
  AddChar.isDiscreteSpectralPair_iff

private lemma sum_star_piCircleAddChar_mul_eq_torusHat [DecidableEq (Fin d → ZMod n)]
    (A : Finset (Fin d → ZMod n)) (s₁ s₂ : Fin d → ZMod n) :
    ∑ x ∈ A, star (ZMod.piCircleAddChar s₁ x : ℂ) * (ZMod.piCircleAddChar s₂ x : ℂ) =
      torusHat n (setIndC A) (s₂ - s₁) := by
  rw [torusHat_apply]
  have hsum : ∑ x ∈ A, star (ZMod.piCircleAddChar s₁ x : ℂ) * (ZMod.piCircleAddChar s₂ x : ℂ) =
      ∑ x ∈ A, piComplexAddChar n (s₂ - s₁) x :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← piComplexAddChar_apply, ← piComplexAddChar_apply, star_piComplexAddChar,
        ← AddChar.add_apply, ← piComplexAddChar_add_left, neg_add_eq_sub]
  rw [hsum]; symm
  have hite : ∑ x : Fin d → ZMod n, setIndC A x * piComplexAddChar n (s₂ - s₁) x =
      ∑ x : Fin d → ZMod n, if x ∈ A then piComplexAddChar n (s₂ - s₁) x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem]

/-- Fourier characterization of spectral pairs on $\mathbb{Z}_n^d$: for nonempty $A$,
$(A, S)$ is a spectral pair iff $|A| = |S|$ and $\Delta S \subseteq Z(\widehat{\mathbf{1}_A})$. -/
theorem isTorusSpectralPair_iff [DecidableEq (Fin d → ZMod n)]
    {A S : Finset (Fin d → ZMod n)} (hA : A.Nonempty) :
    IsTorusSpectralPair A S ↔
      A.card = S.card ∧ (diffSet S : Set (Fin d → ZMod n)) ⊆ zeroSet (torusHat n (setIndC A)) := by
  have hcrit := AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero
    A.finite_toSet (Finset.coe_nonempty.mpr hA) (S.finite_toSet.image ZMod.piCircleAddChar)
  change AddChar.IsDiscreteSpectralPair _ _ ↔ _
  rw [hcrit, Set.ncard_image_of_injective _ ZMod.piCircleAddChar_injective,
    Set.ncard_coe_finset S, Set.ncard_coe_finset A, Finset.finite_toSet_toFinset,
    eq_comm (a := S.card)]
  refine and_congr_right fun _ ↦ ⟨fun horth x hx ↦ ?_, fun hdiff χ₁ hχ₁ χ₂ hχ₂ hne ↦ ?_⟩
  · rcases (Finset.mem_coe.trans (mem_diffSet_iff S x)).mp hx with ⟨s₂, hs₂, s₁, hs₁, hne, rfl⟩
    rw [mem_zeroSet_iff, ← sum_star_piCircleAddChar_mul_eq_torusHat]
    exact horth _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ (ZMod.piCircleAddChar_injective.ne hne.symm)
  · rcases hχ₁ with ⟨s₁, hs₁, rfl⟩; rcases hχ₂ with ⟨s₂, hs₂, rfl⟩
    rw [sum_star_piCircleAddChar_mul_eq_torusHat, ← mem_zeroSet_iff]
    exact hdiff ((Finset.mem_coe.trans (mem_diffSet_iff S (s₂ - s₁))).mpr
      ⟨s₂, hs₂, s₁, hs₁, fun h ↦ hne (congrArg ZMod.piCircleAddChar h.symm), rfl⟩)

private lemma conv_setIndC_eq_card_fiber [DecidableEq (Fin d → ZMod n)]
    (A B : Finset (Fin d → ZMod n)) (x : Fin d → ZMod n) :
    (∑ y : Fin d → ZMod n, setIndC A y * setIndC B (x - y)) =
      ((Finset.univ.filter fun p : A × B ↦ p.1.1 + p.2.1 = x).card : ℂ) := by
  have h1 : (∑ y : Fin d → ZMod n, setIndC A y * setIndC B (x - y)) =
      ∑ y : Fin d → ZMod n, if y ∈ A ∧ x - y ∈ B then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> simp [hy, hxy]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
  refine Finset.card_bij (fun y hy ↦
      ⟨⟨y, (Finset.mem_filter.mp hy).2.1⟩, ⟨x - y, (Finset.mem_filter.mp hy).2.2⟩⟩)
    (fun y _ ↦ by simp [add_sub_cancel]) (fun _ _ _ _ h ↦ congrArg (fun p : A × B ↦ p.1.1) h)
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hx : x - a ∈ B := by rw [← hp, add_sub_cancel_left]; exact hb
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hx⟩, by ext <;> [rfl; simp [← hp]]⟩

/-- Fourier characterization of tiling pairs on $\mathbb{Z}_n^d$ (`EqTile`):
$(A, B)$ is a tiling pair on $\mathbb{Z}_n^d$ iff $|A| \cdot |B| = n^d$ and
$\Delta \mathbb{Z}_n^d \subseteq Z(\widehat{\mathbf{1}_A}) \cup Z(\widehat{\mathbf{1}_B})$. -/
theorem isTorusTilingPair_iff [DecidableEq (Fin d → ZMod n)] (A B : Finset (Fin d → ZMod n)) :
    IsTorusTilingPair A B ↔
      A.card * B.card = n ^ d ∧
      (diffSet (Finset.univ : Finset (Fin d → ZMod n)) : Set (Fin d → ZMod n)) ⊆
        zeroSet (torusHat n (setIndC A)) ∪ zeroSet (torusHat n (setIndC B)) := by
  have hconv_iff : IsTorusTilingPair A B ↔
      (fun x : Fin d → ZMod n ↦ ∑ y : Fin d → ZMod n, setIndC A y * setIndC B (x - y)) =
        fun _ ↦ 1 := by
    rw [isTorusTilingPair_def]; refine ⟨fun ht ↦ funext fun x ↦ ?_, fun hconv x ↦ ?_⟩
    · rw [conv_setIndC_eq_card_fiber]; obtain ⟨p, hp, huniq⟩ := ht x
      have hfilt : (Finset.univ.filter fun q : A × B ↦ q.1.1 + q.2.1 = x) = {p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · have hx := congrFun hconv x; rw [conv_setIndC_eq_card_fiber] at hx
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by exact_mod_cast hx)
      have hp_mem : p ∈ Finset.univ.filter fun q : A × B ↦ q.1.1 + q.2.1 = x := by
        rw [hp]; exact Finset.mem_singleton_self p
      refine ⟨p, (Finset.mem_filter.mp hp_mem).2, fun q hq ↦ ?_⟩
      have hq_mem : q ∈ Finset.univ.filter fun q : A × B ↦ q.1.1 + q.2.1 = x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      rw [hp, Finset.mem_singleton] at hq_mem; exact hq_mem
  rw [hconv_iff, torusHat_injective.eq_iff.symm]; constructor
  · intro hhat; have h0 := congrFun hhat 0
    rw [torusHat_conv, torusHat_setIndC_zero, torusHat_setIndC_zero, torusHat_one] at h0
    simp only [↓reduceIte] at h0; refine ⟨by exact_mod_cast h0, fun ξ hξ ↦ ?_⟩
    rw [Finset.mem_coe, mem_diffSet_univ_iff] at hξ
    have hxi := congrFun hhat ξ; rw [torusHat_conv, torusHat_one] at hxi
    simp only [hξ, ↓reduceIte] at hxi; exact mul_eq_zero.mp hxi
  · rintro ⟨hcard, hsub⟩; ext ξ; rw [torusHat_conv, torusHat_one]
    by_cases hξ : ξ = 0
    · subst hξ; simp only [↓reduceIte, torusHat_setIndC_zero]; exact_mod_cast hcard
    · simp only [hξ, ↓reduceIte]
      rcases hsub ((mem_diffSet_univ_iff ξ).mpr hξ) with hA | hB
      · rw [(mem_zeroSet_iff _ _).mp hA, zero_mul]
      · rw [(mem_zeroSet_iff _ _).mp hB, mul_zero]

end TorusTilingAndSpectral

/-! ### Poisson Summation (Equation (4)) and Uncertainty Principle (Equation (1)) -/

section PoissonAndUncertainty

/-- Orthogonal subgroup
$H^\perp = \{x \in \mathbb{Z}_n^d : \langle x, h \rangle = 0,\; \forall h \in H\}$
of an additive subgroup $H \le \mathbb{Z}_n^d$. -/
def perpSubgroup {d n : ℕ} (H : AddSubgroup (Fin d → ZMod n)) : AddSubgroup (Fin d → ZMod n) where
  carrier := {x | ∀ h ∈ H, x ⬝ᵥ h = 0}
  zero_mem' h _ := zero_dotProduct h
  add_mem' {x y} hx hy h hh := by rw [add_dotProduct, hx h hh, hy h hh, add_zero]
  neg_mem' {x} hx h hh := by rw [neg_dotProduct, hx h hh, neg_zero]

/-- Definitional carrier equation for `perpSubgroup`. -/
theorem perpSubgroup_def {d n : ℕ} (H : AddSubgroup (Fin d → ZMod n)) :
    (perpSubgroup H : Set (Fin d → ZMod n)) = {x | ∀ h ∈ H, x ⬝ᵥ h = 0} := rfl

/-- Membership characterization for `perpSubgroup`. -/
@[simp, grind =]
theorem mem_perpSubgroup_iff {d n : ℕ} (H : AddSubgroup (Fin d → ZMod n)) (x : Fin d → ZMod n) :
    x ∈ perpSubgroup H ↔ ∀ h ∈ H, x ⬝ᵥ h = 0 := Iff.rfl

variable {d n : ℕ} [NeZero n]

/-- Characterization of `perpSubgroup H` via `AddSubgroup.orthogonalAnnihilator`. -/
theorem mem_perpSubgroup_iff_mem_orthogonalAnnihilator
    (H : AddSubgroup (Fin d → ZMod n)) (ξ : Fin d → ZMod n) :
    ξ ∈ perpSubgroup H ↔ piComplexAddChar n ξ ∈ H.orthogonalAnnihilator := by
  rw [mem_perpSubgroup_iff, AddSubgroup.mem_orthogonalAnnihilator_iff]
  exact forall₂_congr fun h _ ↦ by
    rw [piComplexAddChar_apply, ZMod.piCircleAddChar_apply, ← Circle.coe_one,
      Circle.coe_inj, ← (ZMod.toCircle (N := n)).map_zero_eq_one,
      ZMod.injective_toCircle.eq_iff]; rfl

/-- Poisson summation formula on $\mathbb{Z}_n^d$ (`EqPoisson`):
$\widehat{\mathbf{1}_H} = |H| \cdot \mathbf{1}_{H^\perp}$ for any subgroup
$H \le \mathbb{Z}_n^d$. -/
theorem poisson_summation_subgroup (H : AddSubgroup (Fin d → ZMod n)) (ξ : Fin d → ZMod n) :
    torusHat n ((H : Set (Fin d → ZMod n)).indicator 1) ξ =
      (Nat.card H : ℂ) * ((perpSubgroup H : Set (Fin d → ZMod n)).indicator 1 ξ) := by
  classical
  rw [torusHat_eq_addCharDft, AddChar.dft_indicator_subgroup_apply]; congr 1
  have hneg : (-ξ ∈ perpSubgroup H) ↔ (ξ ∈ perpSubgroup H) := by
    simp only [mem_perpSubgroup_iff, neg_dotProduct, neg_eq_zero]
  by_cases hmem : ξ ∈ perpSubgroup H
  · have h1 := (mem_perpSubgroup_iff_mem_orthogonalAnnihilator H (-ξ)).mp (hneg.mpr hmem)
    simp only [Set.indicator_of_mem h1, Set.indicator_of_mem (SetLike.mem_coe.mpr hmem),
      Pi.one_apply]
  · have h1 : piComplexAddChar n (-ξ) ∉
        (H.orthogonalAnnihilator : Set (AddChar (Fin d → ZMod n) ℂ)) :=
      fun h ↦ hmem (hneg.mp ((mem_perpSubgroup_iff_mem_orthogonalAnnihilator H (-ξ)).mpr h))
    simp only [Set.indicator_of_notMem h1,
      Set.indicator_of_notMem (show ξ ∉ (perpSubgroup H : Set (Fin d → ZMod n)) from hmem)]

/-- Uncertainty principle on $\mathbb{Z}_n^d$ (`EqUncertainty`):
$|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\widehat{f})| \ge |\mathbb{Z}_n^d| = n^d$ for any
non-zero function $f \colon \mathbb{Z}_n^d \to \mathbb{C}$. -/
theorem uncertainty_principle {f : (Fin d → ZMod n) → ℂ} (hf : f ≠ 0) :
    n ^ d ≤ (supportSet f).card * (supportSet (torusHat n f)).card := by
  have hds := AddChar.card_le_ncard_support_mul_ncard_support_dft hf
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← card_supportSet_eq_ncard f] at hds
  refine hds.trans_eq (congrArg _ ?_); rw [card_supportSet_eq_ncard]
  let e : (Fin d → ZMod n) ≃ AddChar (Fin d → ZMod n) ℂ :=
    (Equiv.neg (Fin d → ZMod n)).trans (piComplexAddCharEquiv n d).toEquiv
  have himg : Function.support (AddChar.dft f) = e '' Function.support (torusHat n f) := by
    ext χ; rw [Set.mem_image]
    constructor
    · intro hχ; refine ⟨e.symm χ, ?_, e.apply_symm_apply χ⟩
      rw [Function.mem_support, torusHat_eq_addCharDft]
      rwa [show piComplexAddChar n (-(e.symm χ)) = χ by
        simp [e, ← piComplexAddCharEquiv_apply]]
    · rintro ⟨ξ, hξ, rfl⟩; rw [Function.mem_support] at hξ ⊢
      rwa [show e ξ = piComplexAddChar n (-ξ) from piComplexAddCharEquiv_apply n d (-ξ),
        ← torusHat_eq_addCharDft]
  rw [himg, Set.ncard_image_of_injective _ e.injective]

end PoissonAndUncertainty

/-! ### Tilings and Spectral Sets in `ℤ^d` -/

section LatticeTilingAndSpectral

variable {d : ℕ}

/-- Tiling pair $(A, B)$ in $\mathbb{Z}^d$: every element of $\mathbb{Z}^d$ has a unique
decomposition $a + b$ with $a \in A$ and $b \in B$. -/
public abbrev IsLatticeTilingPair (A : Finset (Fin d → ℤ)) (B : Set (Fin d → ℤ)) : Prop :=
  AddSubgroup.IsComplement (A : Set (Fin d → ℤ)) B

/-- Definitional characterization of `IsLatticeTilingPair`. -/
theorem isLatticeTilingPair_def (A : Finset (Fin d → ℤ)) (B : Set (Fin d → ℤ)) :
    IsLatticeTilingPair A B ↔ ∀ x : Fin d → ℤ, ∃! p : A × B, p.1.1 + p.2.1 = x :=
  AddSubgroup.isComplement_iff_existsUnique

/-- Partition characterization of `IsLatticeTilingPair`: $\{A + b\}_{b \in B}$ partitions
$\mathbb{Z}^d$. -/
theorem isLatticeTilingPair_iff_partition (A : Finset (Fin d → ℤ)) (B : Set (Fin d → ℤ)) :
    IsLatticeTilingPair A B ↔
      (∀ x : Fin d → ℤ, ∃ b ∈ B, x ∈ (fun a ↦ a + b) '' (A : Set (Fin d → ℤ))) ∧
      Set.PairwiseDisjoint B (fun b ↦ (fun a ↦ a + b) '' (A : Set (Fin d → ℤ))) :=
  isComplement_iff_partition A B

/-- A finite subset $A \subset \mathbb{Z}^d$ is a tile (`IsLatticeTile A`) if it admits a tiling
complement $B \subseteq \mathbb{Z}^d$. -/
def IsLatticeTile (A : Finset (Fin d → ℤ)) : Prop :=
  ∃ B : Set (Fin d → ℤ), AddSubgroup.IsComplement (A : Set (Fin d → ℤ)) B

/-- Definitional characterization of `IsLatticeTile`. -/
theorem isLatticeTile_def (A : Finset (Fin d → ℤ)) :
    IsLatticeTile A ↔ ∃ B : Set (Fin d → ℤ), IsLatticeTilingPair A B := Iff.rfl

private lemma isComplement_comm {G : Type*} [AddCommGroup G] (S T : Set G) :
    AddSubgroup.IsComplement S T ↔ AddSubgroup.IsComplement T S := by
  rw [AddSubgroup.isComplement_iff_existsUnique, AddSubgroup.isComplement_iff_existsUnique]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩ <;>
    obtain ⟨⟨a, b⟩, hab, huniq⟩ := h x <;>
    exact ⟨⟨b, a⟩, (add_comm _ _).trans hab, fun ⟨b', a'⟩ h' ↦ by
      have heq := huniq ⟨a', b'⟩ ((add_comm _ _).trans h')
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)⟩

/-- Tiling property is invariant under translation $A \mapsto \{a + v : a \in A\}$. -/
theorem isLatticeTile_translate [DecidableEq (Fin d → ℤ)]
    (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    IsLatticeTile (A.image (· + v)) ↔ IsLatticeTile A := by
  have himg : ((A.image (· + v) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      v +ᵥ (A : Set (Fin d → ℤ)) := by
    ext x; simp only [Finset.mem_coe, Finset.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (add_comm _ _).trans h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (add_comm _ _).trans h⟩⟩
  simp only [isLatticeTile_def, IsLatticeTilingPair, himg]
  exact exists_congr fun B ↦ (isComplement_comm (v +ᵥ (A : Set _)) B).trans
    ((AddSubgroup.isComplement_vadd_right_iff B (A : Set _) v).trans
      (isComplement_comm B (A : Set _)))

/-- A finite subset $A \subset \mathbb{Z}^d$ is spectral (`IsLatticeSpectral A`) if it is a
discrete spectral set with respect to circle-valued group characters of $\mathbb{Z}^d$. -/
public abbrev IsLatticeSpectral (A : Finset (Fin d → ℤ)) : Prop :=
  AddChar.IsDiscreteSpectralSet (A : Set (Fin d → ℤ))

/-- Definitional equation for `IsLatticeSpectral`. -/
theorem isLatticeSpectral_def (A : Finset (Fin d → ℤ)) :
    IsLatticeSpectral A ↔
      ∃ Λ : Set (AddChar (Fin d → ℤ) Circle),
        AddChar.IsDiscreteSpectralPair (A : Set (Fin d → ℤ)) Λ :=
  AddChar.isDiscreteSpectralSet_iff

/-- Exponential character of $\mathbb{Z}^d$ associated with frequency $\xi \in \mathbb{R}^d$. -/
noncomputable def latticeExpChar (ξ : Fin d → ℝ) : AddChar (Fin d → ℤ) Circle where
  toFun x := Real.fourierChar (∑ i : Fin d, (x i : ℝ) * ξ i)
  map_zero_eq_one' := by
    rw [Finset.sum_eq_zero (fun i _ ↦ by simp), Real.fourierChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [← Real.fourierChar.map_add_eq_mul]
    congr 1; simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Pointwise circle evaluation of `latticeExpChar ξ`. -/
@[simp]
theorem latticeExpChar_apply (ξ : Fin d → ℝ) (x : Fin d → ℤ) :
    latticeExpChar ξ x = Real.fourierChar (∑ i : Fin d, (x i : ℝ) * ξ i) := rfl

/-- Pointwise complex value of `latticeExpChar ξ`. -/
theorem coe_latticeExpChar (ξ : Fin d → ℝ) (x : Fin d → ℤ) :
    (latticeExpChar ξ x : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℝ) * ξ i) := by
  rw [latticeExpChar_apply, Real.fourierChar_apply]; congr 1; push_cast; ring

/-- Every group character $\chi \colon \mathbb{Z}^d \to \mathbb{S}^1$ is of the form
`latticeExpChar ξ` for some $\xi \in \mathbb{R}^d$. -/
theorem exists_latticeExpChar_eq (χ : AddChar (Fin d → ℤ) Circle) :
    ∃ ξ : Fin d → ℝ, latticeExpChar ξ = χ := by
  choose θ hθ using fun i : Fin d ↦ Circle.exp_surjective (χ (Pi.single i 1))
  let ξ : Fin d → ℝ := fun i ↦ θ i / (2 * Real.pi)
  refine ⟨ξ, ?_⟩
  have hsingle : ∀ i : Fin d, latticeExpChar ξ (Pi.single i (1 : ℤ)) = χ (Pi.single i 1) :=
    fun i ↦ by
      rw [← hθ i]; simp only [latticeExpChar_apply, Real.fourierChar_apply']
      congr 1; simp only [ξ, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact mul_div_cancel₀ _ Real.two_pi_pos.ne'
  ext1 x; rw [show x = ∑ i : Fin d, (x i) • (Pi.single i (1 : ℤ)) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ih,
      AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, hsingle i]

private lemma star_latticeExpChar_mul_latticeExpChar (ξ η : Fin d → ℝ) (a : Fin d → ℤ) :
    star (latticeExpChar η a : ℂ) * (latticeExpChar ξ a : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℝ) * (ξ i - η i)) := by
  rw [coe_latticeExpChar, coe_latticeExpChar, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat, ← Complex.exp_add]
  congr 1; simp only [sub_eq_add_neg, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]; push_cast; ring

/-- Frequency characterization of spectral sets in $\mathbb{Z}^d$: nonempty $A \subset \mathbb{Z}^d$
is spectral iff there exists $S \subset \mathbb{R}^d$ with $|S| = |A|$ and pairwise orthogonal
characters on $A$. -/
theorem isLatticeSpectral_iff_exists_freq (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) :
    IsLatticeSpectral A ↔
      ∃ S : Finset (Fin d → ℝ), S.card = A.card ∧
        ∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η →
          ∑ a ∈ A, Complex.exp
            (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℝ) * (ξ i - η i)) = 0 := by
  classical
  rw [isLatticeSpectral_def]; constructor
  · rintro ⟨Λ, hΛ⟩
    have hΛ_fin : Λ.Finite := hΛ.finite_right
    obtain ⟨hcard, horth⟩ := (AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero
      A.finite_toSet (Finset.coe_nonempty.mpr hA) hΛ_fin).mp hΛ
    choose f hf using fun χ : hΛ_fin.toFinset ↦ exists_latticeExpChar_eq χ.1
    have hfinj : Function.Injective f := fun χ₁ χ₂ h ↦ Subtype.ext (by rw [← hf χ₁, ← hf χ₂, h])
    refine ⟨Finset.univ.image f, ?_, fun ξ hξ η hη hne ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe,
        ← Set.ncard_eq_toFinset_card Λ hΛ_fin, hcard, Set.ncard_coe_finset]
    · rcases Finset.mem_image.mp hξ with ⟨χ₁, _, rfl⟩
      rcases Finset.mem_image.mp hη with ⟨χ₂, _, rfl⟩
      have hzero := horth χ₂.1 (hΛ_fin.mem_toFinset.mp χ₂.2)
        χ₁.1 (hΛ_fin.mem_toFinset.mp χ₁.2) (fun h ↦ hne (congrArg f (Subtype.ext h)).symm)
      rw [Finset.finite_toSet_toFinset] at hzero
      refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) hzero
      rw [← hf χ₁, ← hf χ₂, star_latticeExpChar_mul_latticeExpChar]
  · rintro ⟨S, hcard, horth⟩
    have hinj : Set.InjOn latticeExpChar (S : Set (Fin d → ℝ)) := by
      intro ξ hξ η hη hch; by_contra hne
      have h0 := horth ξ hξ η hη hne
      have hterm : ∀ a ∈ A, Complex.exp
          (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℝ) * (ξ i - η i)) = 1 := fun a _ ↦ by
        rw [← star_latticeExpChar_mul_latticeExpChar, hch, mul_comm, Complex.star_def,
          Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
      exact hA.card_pos.ne' (by exact_mod_cast h0)
    refine ⟨latticeExpChar '' (S : Set (Fin d → ℝ)),
      (AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero A.finite_toSet
        (Finset.coe_nonempty.mpr hA) (S.finite_toSet.image latticeExpChar)).mpr ⟨?_, ?_⟩⟩
    · rw [hinj.ncard_image, Set.ncard_coe_finset S, Set.ncard_coe_finset A, hcard]
    · rintro _ ⟨η, hη, rfl⟩ _ ⟨ξ, hξ, rfl⟩ hne
      rw [Finset.finite_toSet_toFinset, Finset.sum_congr rfl fun a _ ↦
        star_latticeExpChar_mul_latticeExpChar ξ η a]
      exact horth ξ hξ η hη (fun h ↦ hne (congrArg latticeExpChar h.symm))

/-- Spectrality is invariant under translation $A \mapsto \{a + v : a \in A\}$. -/
theorem isLatticeSpectral_translate [DecidableEq (Fin d → ℤ)]
    (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    IsLatticeSpectral (A.image (· + v)) ↔ IsLatticeSpectral A := by
  have himg : ((A.image (· + v) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      v +ᵥ (A : Set (Fin d → ℤ)) := by
    ext x; simp only [Finset.mem_coe, Finset.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (add_comm _ _).trans h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (add_comm _ _).trans h⟩⟩
  change AddChar.IsDiscreteSpectralSet _ ↔ _
  rw [himg, AddChar.isDiscreteSpectralSet_vadd_iff]

/-- Canonical projection $\pi_n \colon \mathbb{Z}^d \to \mathbb{Z}_n^d$ reducing each coordinate
modulo $n$. -/
def projMod (n : ℕ) (x : Fin d → ℤ) : Fin d → ZMod n := fun i ↦ (x i : ZMod n)

/-- Definitional equation for `projMod`. -/
theorem projMod_def (n : ℕ) (x : Fin d → ℤ) : projMod n x = fun i ↦ (x i : ZMod n) := rfl

/-- Pointwise evaluation for `projMod`. -/
@[simp, grind =]
theorem projMod_apply (n : ℕ) (x : Fin d → ℤ) (i : Fin d) : projMod n x i = (x i : ZMod n) := rfl

/-- `projMod n` is an additive group homomorphism. -/
def projModHom (n d : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod n) where
  toFun := projMod n; map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Evaluation of `projModHom`. -/
@[simp, grind =]
theorem projModHom_apply (n d : ℕ) (x : Fin d → ℤ) : projModHom n d x = projMod n x := rfl

/-- Lifting a spectral pair $(\pi_n(A), S')$ on $\mathbb{Z}_n^d$ to spectrality of $A$ in
$\mathbb{Z}^d$ when $\pi_n|_A$ is injective. -/
theorem isLatticeSpectral_of_isTorusSpectralPair {n : ℕ} [NeZero n]
    [DecidableEq (Fin d → ZMod n)] {A : Finset (Fin d → ℤ)} {S' : Finset (Fin d → ZMod n)}
    (hinj : Set.InjOn (projMod n) (A : Set (Fin d → ℤ)))
    (hspec : IsTorusSpectralPair (A.image (projMod n)) S') : IsLatticeSpectral A := by
  have hA_ne : A.Nonempty := by
    rcases Finset.coe_nonempty.mp hspec.nonempty with ⟨_, hy⟩
    rcases Finset.mem_image.mp hy with ⟨a, ha, _⟩; exact ⟨a, ha⟩
  obtain ⟨hcard, horth⟩ := (AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero
    (A.image (projMod n)).finite_toSet hspec.nonempty hspec.finite_right).mp hspec
  let pull : AddChar (Fin d → ZMod n) Circle → AddChar (Fin d → ℤ) Circle :=
    fun χ ↦ χ.compAddMonoidHom (projModHom n d)
  have hpull_inj : Function.Injective pull := fun χ₁ χ₂ h ↦ by
    ext1 y
    rw [← show projModHom n d (fun i ↦ ((y i).val : ℤ)) = y from by ext i; simp [projMod_apply]]
    exact DFunLike.congr_fun h _
  rw [isLatticeSpectral_def]
  refine ⟨pull '' (ZMod.piCircleAddChar '' (S' : Set (Fin d → ZMod n))),
    (AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero A.finite_toSet
      (Finset.coe_nonempty.mpr hA_ne) (hspec.finite_right.image pull)).mpr ⟨?_, ?_⟩⟩
  · rw [Set.ncard_image_of_injective _ hpull_inj, hcard, Set.ncard_coe_finset,
      Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  · rintro _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩ hne
    have hzero := horth χ₁ hχ₁ χ₂ hχ₂ (fun h ↦ hne (congrArg pull h))
    rw [Finset.finite_toSet_toFinset] at hzero ⊢
    rw [Finset.sum_image hinj] at hzero; exact hzero

end LatticeTilingAndSpectral

end Papers.arxiv_2509_23752
