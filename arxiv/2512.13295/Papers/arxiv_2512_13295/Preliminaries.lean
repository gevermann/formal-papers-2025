module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divya Acharya, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Reversible and Reversible-Complement Double Cyclic Codes over F4+vF4 and its
   Application to DNA Codes", arXiv:2512.13295v1, https://arxiv.org/abs/2512.13295v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.RingTheory.QuasiFrobenius.GeneratingCharacter
public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.InformationTheory.Coding.Hexacode.Basic

/-!
# Preliminaries: The Ring F₄ + vF₄ and the Gray Map

Algebraic and metric foundations for linear and cyclic codes over the 16-element commutative ring
`F4v = F₄[X] / ⟨X² - X⟩` (`F₄ + vF₄` with `v² = v`):

1. The four-element finite field `F4 = GaloisField 2 2` with chosen primitive element `gamma`
   satisfying `gamma ^ 2 = gamma + 1`, `gamma ^ 3 = 1`, characteristic two arithmetic, and the
   explicit enumeration `{0, 1, gamma, gamma + 1}`.
2. The 16-element non-chain commutative ring `F4v = AdjoinRoot (X ^ 2 - X : F4[X])` with
   idempotent generator `vElem`, coordinate constructor `mkF4v a b = a + b * vElem`, the
   `F4`-algebra Gray equivalence `grayEquiv : F4v ≃ₐ[F4] F4 × F4` sending `a + v b ↦ (a + b, a)`,
   coordinate projections `constCoord` and `vCoord`, and orthogonal idempotent decomposition along
   `1 + vElem` and `vElem`.
3. Ring-theoretic structure of `F4v`: characteristic two, cardinality `16`, complete classification
   and cardinalities of the `9` units (`f4vUnitSet`) and `7` non-units (`f4vNonUnitSet`),
   incomparability and maximality of `⟨vElem⟩` and `⟨vElem + 1⟩`, semilocal classification of all
   maximal ideals of `F4v`, and the symmetric Frobenius linear functional `f4vFrobeniusForm` whose
   kernel contains no nonzero ideal of `F4v`.
4. Linear and cyclic codes of length `n` over `F4v`: the `F4v`-linear quotient isomorphism
   `f4vCodewordPolyQuotEquiv : (Fin n → F4v) ≃ₗ[F4v] (F4v[X] ⧸ Ideal.span {X ^ n - 1})`, the ideal
   characterization `isCyclicCode_f4v_iff_exists_ideal` of cyclic codes over `F4v`, Hamming distance
   and minimum-distance characterizations, and the reciprocal polynomial coefficient and expansion
   formulas `coeff_reverse_of_le` and `reverse_eq_sum_range`.

## Main declarations

* `Papers.arxiv_2512_13295.F4`, `Papers.arxiv_2512_13295.gamma`,
  `Papers.arxiv_2512_13295.gamma_sq`, `Papers.arxiv_2512_13295.gamma_cube`,
  `Papers.arxiv_2512_13295.univ_f4`, `Papers.arxiv_2512_13295.card_f4`,
  `Papers.arxiv_2512_13295.add_self_f4`.
* `Papers.arxiv_2512_13295.F4v`, `Papers.arxiv_2512_13295.vElem`,
  `Papers.arxiv_2512_13295.gammaV`, `Papers.arxiv_2512_13295.mkF4v`,
  `Papers.arxiv_2512_13295.grayEquiv`, `Papers.arxiv_2512_13295.grayEquiv_mkF4v`,
  `Papers.arxiv_2512_13295.constCoord`, `Papers.arxiv_2512_13295.vCoord`,
  `Papers.arxiv_2512_13295.idempotent_decomp`,
  `Papers.arxiv_2512_13295.idempotent_decomp_unique`.
* `Papers.arxiv_2512_13295.natCard_f4v`, `Papers.arxiv_2512_13295.card_f4v`,
  `Papers.arxiv_2512_13295.f4vUnitSet`, `Papers.arxiv_2512_13295.f4vNonUnitSet`,
  `Papers.arxiv_2512_13295.isUnit_iff_mem_f4vUnitSet`,
  `Papers.arxiv_2512_13295.not_isUnit_iff_mem_f4vNonUnitSet`,
  `Papers.arxiv_2512_13295.ncard_f4vUnitSet`, `Papers.arxiv_2512_13295.ncard_f4vNonUnitSet`.
* `Papers.arxiv_2512_13295.not_isChain_ideals_f4v`,
  `Papers.arxiv_2512_13295.not_isChain_ideal_f4v`,
  `Papers.arxiv_2512_13295.isMaximal_span_vElem`,
  `Papers.arxiv_2512_13295.isMaximal_span_vElem_add_one`,
  `Papers.arxiv_2512_13295.isMaximal_iff_eq_span_vElem_or_add_one`,
  `Papers.arxiv_2512_13295.isSemilocalRing_f4v`,
  `Papers.arxiv_2512_13295.f4vFrobeniusForm`,
  `Papers.arxiv_2512_13295.forall_f4vFrobeniusForm_mul_eq_zero_iff`,
  `Papers.arxiv_2512_13295.isSymmetricFrobeniusFunctional_f4vFrobeniusForm`,
  `Papers.arxiv_2512_13295.ideal_eq_bot_of_le_ker_f4vFrobeniusForm`,
  `Papers.arxiv_2512_13295.isFrobeniusRing_f4v`.
* `Papers.arxiv_2512_13295.f4vCodewordPolyQuotEquiv`,
  `Papers.arxiv_2512_13295.isCyclicCode_f4v_iff_exists_ideal`,
  `Papers.arxiv_2512_13295.hammingDist_eq_hammingNorm_sub`,
  `Papers.arxiv_2512_13295.exists_hammingDist_eq_hammingMinDist_f4v`,
  `Papers.arxiv_2512_13295.coeff_reverse_of_le`, `Papers.arxiv_2512_13295.reverse_eq_sum_range`.

## Source correspondence

* `DNA_Codes.tex`:
  `\label{Sec2}`, `\label{eqn6}`.
-/

public section

namespace Papers.arxiv_2512_13295

open Finset Polynomial TauCeti
open PaperLib (IsSemilocalRing)

/-! ### The four-element finite field `F4` -/

/-- The finite field `𝔽₄` of four elements, modeled canonically as `GaloisField 2 2`. -/
abbrev F4 : Type := GaloisField 2 2

/-- Finite-type enumeration structure on `F4`. -/
noncomputable scoped instance instFintypeF4 : Fintype F4 := Fintype.ofFinite F4

/-- Classical decidable equality on `F4`. -/
noncomputable scoped instance instDecidableEqF4 : DecidableEq F4 := Classical.decEq F4

/-- The chosen root `γ ∈ 𝔽₄` of `X² + X + 1 = 0`, reusing `TauCeti.Hexacode.omega`. -/
@[expose] noncomputable def gamma : F4 := TauCeti.Hexacode.omega

/-- Defining equation of `gamma` as `TauCeti.Hexacode.omega`. -/
theorem gamma_def : gamma = TauCeti.Hexacode.omega := (rfl)

/-- `Nat.card F4` equals `4`. -/
theorem natCard_f4 : Nat.card F4 = 4 :=
  GaloisField.card 2 2 (by decide)

/-- The cardinality `Fintype.card F4` equals `4`. -/
theorem card_f4 : Fintype.card F4 = 4 :=
  Nat.card_eq_fintype_card.symm.trans natCard_f4

/-- In `F4`, every element satisfies `x + x = 0` since `F4` has characteristic two. -/
theorem add_self_f4 (x : F4) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

/-- Subtraction in `F4` coincides with addition. -/
theorem sub_eq_add_f4 (x y : F4) : x - y = x + y :=
  CharTwo.sub_eq_add x y

/-- The root `gamma` satisfies `gamma ^ 2 + gamma + 1 = 0`. -/
theorem gamma_sq_add_gamma_add_one : gamma ^ 2 + gamma + 1 = 0 :=
  TauCeti.Hexacode.omega_sq_add_omega_add_one

/-- In `F4`, `gamma ^ 2 = gamma + 1`. -/
@[simp, grind =]
theorem gamma_sq : gamma ^ 2 = gamma + 1 := by
  linear_combination gamma_sq_add_gamma_add_one - (gamma + 1) * (CharTwo.two_eq_zero (R := F4))

/-- The element `gamma` is a cube root of unity: `gamma ^ 3 = 1`. -/
theorem gamma_cube : gamma ^ 3 = 1 :=
  pow_three_eq_one_of_sq_add_self_add_one_eq_zero gamma_sq_add_gamma_add_one

/-- `gamma` is nonzero in `F4`. -/
theorem gamma_ne_zero : gamma ≠ 0 :=
  ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four natCard_f4).mp
    gamma_sq_add_gamma_add_one).1

/-- `gamma` is distinct from `1` in `F4`. -/
theorem gamma_ne_one : gamma ≠ 1 :=
  ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four natCard_f4).mp
    gamma_sq_add_gamma_add_one).2

/-- `gamma + 1` is nonzero in `F4`. -/
theorem gamma_add_one_ne_zero : gamma + 1 ≠ 0 := by
  rw [← gamma_sq]
  exact pow_ne_zero 2 gamma_ne_zero

/-- `gamma + 1` is distinct from `1` in `F4`. -/
theorem gamma_add_one_ne_one : gamma + 1 ≠ 1 := by
  simpa using gamma_ne_zero

/-- `gamma + 1` is distinct from `gamma` in `F4`. -/
theorem gamma_add_one_ne_gamma : gamma + 1 ≠ gamma := by
  simp

/-- Squaring `gamma + 1` yields `gamma`. -/
theorem gamma_add_one_sq : (gamma + 1) ^ 2 = gamma := by
  rw [← gamma_sq, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, gamma_cube, one_mul, pow_one]

/-- Every element of `F4` is equal to `0`, `1`, `gamma`, or `gamma + 1`. -/
theorem eq_f4_cases (x : F4) : x = 0 ∨ x = 1 ∨ x = gamma ∨ x = gamma + 1 := by
  obtain ⟨i, rfl⟩ := (finFourEquiv natCard_f4 gamma_sq_add_gamma_add_one).surjective x
  fin_cases i <;> simp

/-- Enumeration of `Finset.univ` on `F4` as `{0, 1, gamma, gamma + 1}`. -/
theorem univ_f4 : (Finset.univ : Finset F4) = {0, 1, gamma, gamma + 1} := by
  simpa only [gamma_sq] using univ_eq_zero_one_root_sq natCard_f4 gamma_sq_add_gamma_add_one

/-! ### The 16-element ring `F4v = F₄ + vF₄` (`v² = v`) and the Gray map -/

/-- The commutative ring `𝔽₄ + v𝔽₄` with `v² = v`, modeled as `AdjoinRoot (X ^ 2 - X : F4[X])`. -/
abbrev F4v : Type := AdjoinRoot (X ^ 2 - X : F4[X])

/-- The idempotent generator `v ∈ F4v` satisfying `v ^ 2 = v`. -/
@[expose] noncomputable def vElem : F4v := AdjoinRoot.root (X ^ 2 - X)

/-- Defining equation of `vElem` as `AdjoinRoot.root (X ^ 2 - X)`. -/
theorem vElem_def : vElem = AdjoinRoot.root (X ^ 2 - X) := (rfl)

private lemma two_eq_zero_f4v : (2 : F4v) = 0 := by
  have h2 : (2 : F4) = 0 := CharTwo.two_eq_zero
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap F4 F4v) h2

/-- The generator `vElem` is idempotent: `vElem ^ 2 = vElem`. -/
@[simp, grind =]
theorem vElem_sq : vElem ^ 2 = vElem := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - X : F4[X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, sub_eq_zero] at h
  exact h

/-- The complementary element `1 + vElem` is idempotent: `(1 + vElem) ^ 2 = 1 + vElem`. -/
@[simp, grind =]
theorem one_add_vElem_sq : (1 + vElem) ^ 2 = 1 + vElem := by
  linear_combination vElem_sq + vElem * two_eq_zero_f4v

/-- Orthogonality of the idempotents `vElem` and `1 + vElem`: `vElem * (1 + vElem) = 0`. -/
@[simp, grind =]
theorem vElem_mul_one_add_vElem : vElem * (1 + vElem) = 0 := by
  linear_combination vElem_sq + vElem * two_eq_zero_f4v

/-- Orthogonality in reverse factor order: `(1 + vElem) * vElem = 0`. -/
@[simp, grind =]
theorem one_add_vElem_mul_vElem : (1 + vElem) * vElem = 0 := by
  rw [mul_comm, vElem_mul_one_add_vElem]

/-- The image of `γ ∈ 𝔽₄` inside `F4v = 𝔽₄ + v𝔽₄`. -/
noncomputable abbrev gammaV : F4v := algebraMap F4 F4v gamma

/-- Defining equation for `gammaV`. -/
theorem gammaV_def : gammaV = algebraMap F4 F4v gamma := (rfl)

/-- Construct the element `a + b * vElem ∈ F4v` from its `F4` coordinates `a` and `b`. -/
@[expose] noncomputable def mkF4v (a b : F4) : F4v :=
  algebraMap F4 F4v a + algebraMap F4 F4v b * vElem

/-- Defining equation for `mkF4v`. -/
theorem mkF4v_def (a b : F4) :
    mkF4v a b = algebraMap F4 F4v a + algebraMap F4 F4v b * vElem := (rfl)

@[simp]
theorem mkF4v_gamma_zero : mkF4v gamma 0 = gammaV := by
  simp [mkF4v_def, gammaV_def]

@[simp, grind =]
theorem mkF4v_zero_zero : mkF4v 0 0 = 0 := by
  simp [mkF4v_def]

@[simp, grind =]
theorem mkF4v_one_zero : mkF4v 1 0 = 1 := by
  simp [mkF4v_def]

@[simp, grind =]
theorem mkF4v_zero_one : mkF4v 0 1 = vElem := by
  simp [mkF4v_def]

/-- Coordinatewise addition law for `mkF4v`. -/
theorem mkF4v_add (a₁ b₁ a₂ b₂ : F4) :
    mkF4v a₁ b₁ + mkF4v a₂ b₂ = mkF4v (a₁ + a₂) (b₁ + b₂) := by
  simp only [mkF4v_def, map_add]
  ring

/-- Multiplication law for `mkF4v` using `vElem ^ 2 = vElem`. -/
theorem mkF4v_mul (a₁ b₁ a₂ b₂ : F4) :
    mkF4v a₁ b₁ * mkF4v a₂ b₂ = mkF4v (a₁ * a₂) (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) := by
  simp only [mkF4v_def, map_add, map_mul]
  linear_combination (algebraMap F4 F4v b₁ * algebraMap F4 F4v b₂) * vElem_sq

/-- `F4`-scalar multiplication on `mkF4v`. -/
@[simp]
theorem mkF4v_smul (c a b : F4) : c • mkF4v a b = mkF4v (c * a) (c * b) := by
  simp only [mkF4v_def, Algebra.smul_def, map_mul]
  ring

/-- The **Gray equivalence** `φ : F4v ≃ₐ[F4] F4 × F4` sending `a + v b` to `(a + b, a)`. -/
@[expose] noncomputable def grayEquiv : F4v ≃ₐ[F4] F4 × F4 :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (X ^ 2 - X : F4[X]) (Algebra.ofId F4 (F4 × F4)) ((1 : F4), (0 : F4))
      (by ext <;> simp))
    { toFun := fun p ↦ (1 + vElem) * algebraMap F4 F4v p.2 + vElem * algebraMap F4 F4v p.1
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, map_one, mul_one]
        linear_combination vElem * two_eq_zero_f4v
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        exact (calc
          ((1 + vElem) * algebraMap F4 F4v p.2 + vElem * algebraMap F4 F4v p.1) *
              ((1 + vElem) * algebraMap F4 F4v q.2 + vElem * algebraMap F4 F4v q.1) =
              (1 + vElem) ^ 2 * (algebraMap F4 F4v p.2 * algebraMap F4 F4v q.2) +
                ((1 + vElem) * vElem) * (algebraMap F4 F4v p.2 * algebraMap F4 F4v q.1) +
                (vElem * (1 + vElem)) * (algebraMap F4 F4v p.1 * algebraMap F4 F4v q.2) +
                vElem ^ 2 * (algebraMap F4 F4v p.1 * algebraMap F4 F4v q.1) := by ring
          _ = (1 + vElem) * (algebraMap F4 F4v p.2 * algebraMap F4 F4v q.2) +
                vElem * (algebraMap F4 F4v p.1 * algebraMap F4 F4v q.1) := by
              rw [one_add_vElem_sq, one_add_vElem_mul_vElem, vElem_mul_one_add_vElem, vElem_sq]
              ring).symm
      map_zero' := by simp
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      commutes' := fun c ↦ by
        change (1 + vElem) * algebraMap F4 F4v c + vElem * algebraMap F4 F4v c =
          algebraMap F4 F4v c
        linear_combination (vElem * algebraMap F4 F4v c) * two_eq_zero_f4v }
    (AlgHom.ext fun p ↦ by
      ext <;> simp [vElem_def, CharTwo.add_self_eq_zero])
    (AdjoinRoot.algHom_ext (by simp [vElem_def]))

/-- The Gray equivalence sends `vElem` to `(1, 0)`. -/
@[simp, grind =]
theorem grayEquiv_vElem : grayEquiv vElem = (1, 0) := by
  simp [grayEquiv, vElem_def]

/-- The Gray equivalence sends `1 + vElem` to `(0, 1)`. -/
theorem grayEquiv_one_add_vElem : grayEquiv (1 + vElem) = (0, 1) := by
  rw [map_add, map_one, grayEquiv_vElem]
  ext <;> simp [CharTwo.add_self_eq_zero]

/-- On `mkF4v a b = a + b * vElem`, the Gray map evaluates to `(a + b, a)`. -/
@[simp, grind =]
theorem grayEquiv_mkF4v (a b : F4) : grayEquiv (mkF4v a b) = (a + b, a) := by
  rw [mkF4v_def, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, grayEquiv_vElem]
  ext <;> simp

/-- In orthogonal idempotent form, `grayEquiv.symm (x, y)` equals `(1 + vElem) y + vElem x`. -/
theorem grayEquiv_symm_eq_idempotent (x y : F4) :
    grayEquiv.symm (x, y) = (1 + vElem) * algebraMap F4 F4v y + vElem * algebraMap F4 F4v x := (rfl)

/-- The inverse Gray map sends `p : F4 × F4` to `mkF4v p.2 (p.1 + p.2)`. -/
@[simp, grind =]
theorem grayEquiv_symm_apply (p : F4 × F4) :
    grayEquiv.symm p = mkF4v p.2 (p.1 + p.2) := by
  change (1 + vElem) * algebraMap F4 F4v p.2 + vElem * algebraMap F4 F4v p.1 = _
  rw [mkF4v_def, map_add]
  ring

/-- The constant-term coordinate `a` of `r = a + v b ∈ F4v`. -/
@[expose] noncomputable def constCoord (r : F4v) : F4 := (grayEquiv r).2

/-- Defining equation for `constCoord`. -/
theorem constCoord_def (r : F4v) : constCoord r = (grayEquiv r).2 := (rfl)

/-- The `v`-coefficient coordinate `b` of `r = a + v b ∈ F4v`. -/
@[expose] noncomputable def vCoord (r : F4v) : F4 := (grayEquiv r).1 + (grayEquiv r).2

/-- Defining equation for `vCoord`. -/
theorem vCoord_def (r : F4v) : vCoord r = (grayEquiv r).1 + (grayEquiv r).2 := (rfl)

@[simp, grind =]
theorem constCoord_mkF4v (a b : F4) : constCoord (mkF4v a b) = a := by
  simp [constCoord_def]

@[simp, grind =]
theorem vCoord_mkF4v (a b : F4) : vCoord (mkF4v a b) = b := by
  rw [vCoord_def, grayEquiv_mkF4v]
  linear_combination a * (CharTwo.two_eq_zero (R := F4))

/-- Every element `r ∈ F4v` is reconstructed from `constCoord r` and `vCoord r`. -/
@[simp, grind =]
theorem mkF4v_constCoord_vCoord (r : F4v) : mkF4v (constCoord r) (vCoord r) = r := by
  apply grayEquiv.injective
  rw [grayEquiv_mkF4v, constCoord_def, vCoord_def]
  ext
  · linear_combination (grayEquiv r).2 * (CharTwo.two_eq_zero (R := F4))
  · rfl

/-- Coordinate representation `mkF4v a b` is injective in `(a, b)`. -/
theorem mkF4v_inj {a₁ b₁ a₂ b₂ : F4} :
    mkF4v a₁ b₁ = mkF4v a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  · simpa only [constCoord_mkF4v] using congrArg constCoord h
  · simpa only [vCoord_mkF4v] using congrArg vCoord h

/-- Every element `r ∈ F4v` admits a unique pair `(a, b) : F4 × F4` with `mkF4v a b = r`. -/
theorem existsUnique_mkF4v (r : F4v) : ∃! p : F4 × F4, mkF4v p.1 p.2 = r :=
  ⟨(constCoord r, vCoord r), mkF4v_constCoord_vCoord r, fun ⟨a, b⟩ h ↦ by
    obtain ⟨rfl, rfl⟩ := mkF4v_inj.mp (h.trans (mkF4v_constCoord_vCoord r).symm)
    rfl⟩

/-- Decomposition of any `r ∈ F4v` along the orthogonal idempotents `1 + vElem` and `vElem`. -/
theorem idempotent_decomp (r : F4v) :
    r = (1 + vElem) * algebraMap F4 F4v (constCoord r) +
      vElem * algebraMap F4 F4v (grayEquiv r).1 := by
  rw [← grayEquiv_symm_eq_idempotent (grayEquiv r).1 (constCoord r), constCoord_def,
    Prod.mk.eta, grayEquiv.symm_apply_apply]

/-- Uniqueness of the orthogonal idempotent decomposition `(1 + vElem) c₁ + vElem c₂`. -/
theorem idempotent_decomp_unique {c₁ c₂ d₁ d₂ : F4} :
    (1 + vElem) * algebraMap F4 F4v c₁ + vElem * algebraMap F4 F4v c₂ =
      (1 + vElem) * algebraMap F4 F4v d₁ + vElem * algebraMap F4 F4v d₂ ↔
      c₁ = d₁ ∧ c₂ = d₂ := by
  rw [← grayEquiv_symm_eq_idempotent c₂ c₁, ← grayEquiv_symm_eq_idempotent d₂ d₁,
    grayEquiv.symm.injective.eq_iff, Prod.mk.injEq, and_comm]

/-! ### Ring-theoretic properties of `F4v`: cardinality, units, maximal ideals, and Frobenius -/

/-- The ring `F4v` is finite, being isomorphic to `F4 × F4` via `grayEquiv`. -/
scoped instance instFiniteF4v : Finite F4v :=
  Finite.of_equiv (F4 × F4) grayEquiv.symm.toEquiv

/-- Finite-type enumeration structure on `F4v`. -/
noncomputable scoped instance instFintypeF4v : Fintype F4v := Fintype.ofFinite F4v

/-- Classical decidable equality on `F4v`. -/
noncomputable scoped instance instDecidableEqF4v : DecidableEq F4v := Classical.decEq F4v

/-- The ring `F4v` has characteristic two. -/
scoped instance instCharPF4v : CharP F4v 2 := by
  have : Nontrivial F4v := grayEquiv.toEquiv.nontrivial
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (algebraMap F4 F4v),
    map_eq_zero_iff (algebraMap F4 F4v) (RingHom.injective (algebraMap F4 F4v)),
    CharP.cast_eq_zero_iff F4 2]

/-- `Nat.card F4v` equals `16`. -/
theorem natCard_f4v : Nat.card F4v = 16 := by
  rw [Nat.card_congr grayEquiv.toEquiv, Nat.card_prod, natCard_f4]

/-- The cardinality `Fintype.card F4v` equals `16`. -/
theorem card_f4v : Fintype.card F4v = 16 :=
  Nat.card_eq_fintype_card.symm.trans natCard_f4v

/-- In `F4v`, every element satisfies `r + r = 0`. -/
theorem add_self_f4v (r : F4v) : r + r = 0 :=
  CharTwo.add_self_eq_zero r

/-- Subtraction in `F4v` coincides with addition. -/
theorem sub_eq_add_f4v (r s : F4v) : r - s = r + s :=
  CharTwo.sub_eq_add r s

/-- The explicit set of `9` invertible elements of `F4v`:
`{1, γ, γ + 1, v + γ, 1 + v + γ, 1 + vγ, 1 + v + vγ, 1 + γ + vγ, v + γ + vγ}`. -/
@[expose] noncomputable def f4vUnitSet : Set F4v :=
  {1, mkF4v gamma 0, mkF4v (gamma + 1) 0, vElem + mkF4v gamma 0,
   1 + vElem + mkF4v gamma 0, 1 + vElem * mkF4v gamma 0,
   1 + vElem + vElem * mkF4v gamma 0, 1 + mkF4v gamma 0 + vElem * mkF4v gamma 0,
   vElem + mkF4v gamma 0 + vElem * mkF4v gamma 0}

/-- Defining equation for `f4vUnitSet`. -/
theorem f4vUnitSet_def :
    f4vUnitSet =
      {1, mkF4v gamma 0, mkF4v (gamma + 1) 0, vElem + mkF4v gamma 0,
       1 + vElem + mkF4v gamma 0, 1 + vElem * mkF4v gamma 0,
       1 + vElem + vElem * mkF4v gamma 0, 1 + mkF4v gamma 0 + vElem * mkF4v gamma 0,
       vElem + mkF4v gamma 0 + vElem * mkF4v gamma 0} := (rfl)

/-- The explicit set of `7` non-invertible elements of `F4v`:
`{0, v, vγ, 1 + v, v + vγ, γ + vγ, 1 + v + γ + vγ}`. -/
@[expose] noncomputable def f4vNonUnitSet : Set F4v :=
  {0, vElem, vElem * mkF4v gamma 0, 1 + vElem, vElem + vElem * mkF4v gamma 0,
   mkF4v gamma 0 + vElem * mkF4v gamma 0, 1 + vElem + mkF4v gamma 0 + vElem * mkF4v gamma 0}

/-- Defining equation for `f4vNonUnitSet`. -/
theorem f4vNonUnitSet_def :
    f4vNonUnitSet =
      {0, vElem, vElem * mkF4v gamma 0, 1 + vElem, vElem + vElem * mkF4v gamma 0,
       mkF4v gamma 0 + vElem * mkF4v gamma 0,
       1 + vElem + mkF4v gamma 0 + vElem * mkF4v gamma 0} := (rfl)

private lemma isUnit_f4v_iff_grayEquiv (r : F4v) :
    IsUnit r ↔ (grayEquiv r).1 ≠ 0 ∧ (grayEquiv r).2 ≠ 0 := by
  rw [← MulEquiv.isUnit_map grayEquiv.toMulEquiv]
  change IsUnit (grayEquiv r) ↔ _
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]

private lemma ne_zero_f4_iff_mem (x : F4) :
    x ≠ 0 ↔ x ∈ ({1, gamma, gamma + 1} : Set F4) := by
  rcases eq_f4_cases x with rfl | rfl | rfl | rfl <;>
    simp [gamma_ne_zero, gamma_ne_zero.symm, gamma_add_one_ne_zero, gamma_add_one_ne_zero.symm]

private lemma ncard_f4_units_set : ({1, gamma, gamma + 1} : Set F4).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [gamma_ne_one.symm, gamma_add_one_ne_one.symm]),
    Set.ncard_insert_of_notMem (by simp [gamma_add_one_ne_gamma.symm]), Set.ncard_singleton]

private lemma f4_eval_gray_eq {r : F4v} {x y : F4} (hx : (grayEquiv r).1 = x)
    (hy : (grayEquiv r).2 = y) : grayEquiv r = (x, y) :=
  Prod.ext hx hy

private lemma grayEquiv_units_table :
    grayEquiv 1 = (1, 1) ∧
      grayEquiv (mkF4v gamma 0) = (gamma, gamma) ∧
      grayEquiv (mkF4v (gamma + 1) 0) = (gamma + 1, gamma + 1) ∧
      grayEquiv (vElem + mkF4v gamma 0) = (gamma + 1, gamma) ∧
      grayEquiv (1 + vElem + mkF4v gamma 0) = (gamma, gamma + 1) ∧
      grayEquiv (1 + vElem * mkF4v gamma 0) = (gamma + 1, 1) ∧
      grayEquiv (1 + vElem + vElem * mkF4v gamma 0) = (gamma, 1) ∧
      grayEquiv (1 + mkF4v gamma 0 + vElem * mkF4v gamma 0) = (1, gamma + 1) ∧
      grayEquiv (vElem + mkF4v gamma 0 + vElem * mkF4v gamma 0) = (1, gamma) := by
  have hchar : (2 : F4) = 0 := CharTwo.two_eq_zero
  refine ⟨map_one grayEquiv, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply f4_eval_gray_eq <;>
      simp only [map_add, map_mul, map_one, grayEquiv_vElem, grayEquiv_mkF4v,
        Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one] <;>
      grind

private lemma grayEquiv_nonUnits_table :
    grayEquiv 0 = (0, 0) ∧
      grayEquiv vElem = (1, 0) ∧
      grayEquiv (vElem * mkF4v gamma 0) = (gamma, 0) ∧
      grayEquiv (1 + vElem) = (0, 1) ∧
      grayEquiv (vElem + vElem * mkF4v gamma 0) = (gamma + 1, 0) ∧
      grayEquiv (mkF4v gamma 0 + vElem * mkF4v gamma 0) = (0, gamma) ∧
      grayEquiv (1 + vElem + mkF4v gamma 0 + vElem * mkF4v gamma 0) = (0, gamma + 1) := by
  have hchar : (2 : F4) = 0 := CharTwo.two_eq_zero
  refine ⟨map_zero grayEquiv, grayEquiv_vElem, ?_, grayEquiv_one_add_vElem, ?_, ?_, ?_⟩
  all_goals
    apply f4_eval_gray_eq <;>
      simp only [map_add, map_mul, map_one, grayEquiv_vElem, grayEquiv_mkF4v,
        Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one] <;>
      grind

private lemma image_grayEquiv_f4vUnitSet :
    grayEquiv '' f4vUnitSet =
      ({1, gamma, gamma + 1} : Set F4) ×ˢ ({1, gamma, gamma + 1} : Set F4) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := grayEquiv_units_table
  ext ⟨x, y⟩
  rw [f4vUnitSet_def]
  simp only [Set.image_insert_eq, Set.image_singleton, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp

private lemma image_grayEquiv_f4vNonUnitSet :
    grayEquiv '' f4vNonUnitSet = {p : F4 × F4 | p.1 = 0 ∨ p.2 = 0} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := grayEquiv_nonUnits_table
  ext ⟨x, y⟩
  rw [f4vNonUnitSet_def]
  simp only [Set.image_insert_eq, Set.image_singleton, h1, h2, h3, h4, h5, h6, h7,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro (rfl | rfl)
    · rcases eq_f4_cases y with rfl | rfl | rfl | rfl <;> simp
    · rcases eq_f4_cases x with rfl | rfl | rfl | rfl <;> simp

/-- An element of `F4v` is invertible if and only if it belongs to `f4vUnitSet`. -/
theorem isUnit_iff_mem_f4vUnitSet (r : F4v) : IsUnit r ↔ r ∈ f4vUnitSet := by
  rw [isUnit_f4v_iff_grayEquiv, ne_zero_f4_iff_mem, ne_zero_f4_iff_mem,
    ← Set.mem_prod, ← image_grayEquiv_f4vUnitSet, grayEquiv.injective.mem_set_image]

/-- An element of `F4v` is non-invertible if and only if it belongs to `f4vNonUnitSet`. -/
theorem not_isUnit_iff_mem_f4vNonUnitSet (r : F4v) : ¬ IsUnit r ↔ r ∈ f4vNonUnitSet := by
  rw [isUnit_f4v_iff_grayEquiv, not_and_or, not_not, not_not,
    ← Set.mem_ofPred_eq (p := fun p : F4 × F4 ↦ p.1 = 0 ∨ p.2 = 0),
    ← image_grayEquiv_f4vNonUnitSet, grayEquiv.injective.mem_set_image]

/-- The set `f4vUnitSet` of invertible elements of `F4v` has cardinality `9`. -/
theorem ncard_f4vUnitSet : f4vUnitSet.ncard = 9 := by
  rw [← Set.ncard_image_of_injective f4vUnitSet grayEquiv.injective, image_grayEquiv_f4vUnitSet,
    Set.ncard_prod, ncard_f4_units_set]

/-- The set `f4vNonUnitSet` of non-invertible elements of `F4v` has cardinality `7`. -/
theorem ncard_f4vNonUnitSet : f4vNonUnitSet.ncard = 7 := by
  have hdisj : Disjoint f4vUnitSet f4vNonUnitSet :=
    Set.disjoint_left.mpr fun r hu hnu ↦
      (not_isUnit_iff_mem_f4vNonUnitSet r).mpr hnu ((isUnit_iff_mem_f4vUnitSet r).mpr hu)
  have hunion : f4vUnitSet ∪ f4vNonUnitSet = Set.univ := by
    ext r
    simp only [Set.mem_union, Set.mem_univ, iff_true, ← isUnit_iff_mem_f4vUnitSet,
      ← not_isUnit_iff_mem_f4vNonUnitSet]
    exact em (IsUnit r)
  have hsum := Set.ncard_union_eq hdisj
  rw [hunion, Set.ncard_univ, natCard_f4v, ncard_f4vUnitSet] at hsum
  omega

/-! ### Non-chain property, maximal ideals `⟨v⟩` and `⟨v + 1⟩`, and Frobenius form -/

private noncomputable def fstRingHom : F4v →+* F4 :=
  (RingHom.fst F4 F4).comp grayEquiv.toRingHom

private noncomputable def sndRingHom : F4v →+* F4 :=
  (RingHom.snd F4 F4).comp grayEquiv.toRingHom

private lemma fstRingHom_surjective : Function.Surjective fstRingHom :=
  fun x ↦ ⟨grayEquiv.symm (x, 0), by simp [fstRingHom]⟩

private lemma sndRingHom_surjective : Function.Surjective sndRingHom :=
  fun y ↦ ⟨grayEquiv.symm (0, y), by simp [sndRingHom]⟩

private lemma mem_span_vElem_iff (r : F4v) :
    r ∈ Ideal.span ({vElem} : Set F4v) ↔ (grayEquiv r).2 = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨s, hs⟩ ↦ by simp [hs], fun hr ↦ ⟨r, ?_⟩⟩
  apply grayEquiv.injective
  ext <;> simp [hr]

private lemma mem_span_vElem_add_one_iff (r : F4v) :
    r ∈ Ideal.span ({vElem + 1} : Set F4v) ↔ (grayEquiv r).1 = 0 := by
  have hv1 : grayEquiv (vElem + 1) = (0, 1) := by
    rw [add_comm, grayEquiv_one_add_vElem]
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨s, hs⟩ ↦ by simp [hs, hv1], fun hr ↦ ⟨r, ?_⟩⟩
  apply grayEquiv.injective
  ext <;> simp [hv1, hr]

private lemma ker_sndRingHom_eq_span_vElem :
    RingHom.ker sndRingHom = Ideal.span ({vElem} : Set F4v) := by
  ext r
  rw [RingHom.mem_ker, mem_span_vElem_iff]
  rfl

private lemma ker_fstRingHom_eq_span_vElem_add_one :
    RingHom.ker fstRingHom = Ideal.span ({vElem + 1} : Set F4v) := by
  ext r
  rw [RingHom.mem_ker, mem_span_vElem_add_one_iff]
  rfl

/-- `F4v` is a non-chain ring: the principal ideals `⟨vElem⟩` and `⟨vElem + 1⟩` are incomparable
under inclusion. -/
theorem not_isChain_ideals_f4v :
    ¬ (Ideal.span ({vElem} : Set F4v) ≤ Ideal.span ({vElem + 1} : Set F4v)) ∧
      ¬ (Ideal.span ({vElem + 1} : Set F4v) ≤ Ideal.span ({vElem} : Set F4v)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := (mem_span_vElem_add_one_iff vElem).mp (h (Ideal.subset_span (Set.mem_singleton _)))
    simp at hv
  · have hv := (mem_span_vElem_iff (vElem + 1)).mp (h (Ideal.subset_span (Set.mem_singleton _)))
    rw [add_comm, grayEquiv_one_add_vElem] at hv
    exact one_ne_zero hv

/-- The principal ideal `⟨vElem⟩` is a maximal ideal of `F4v`. -/
theorem isMaximal_span_vElem : (Ideal.span ({vElem} : Set F4v)).IsMaximal := by
  rw [← ker_sndRingHom_eq_span_vElem]
  exact RingHom.ker_isMaximal_of_surjective sndRingHom sndRingHom_surjective

/-- The principal ideal `⟨vElem + 1⟩` is a maximal ideal of `F4v`. -/
theorem isMaximal_span_vElem_add_one : (Ideal.span ({vElem + 1} : Set F4v)).IsMaximal := by
  rw [← ker_fstRingHom_eq_span_vElem_add_one]
  exact RingHom.ker_isMaximal_of_surjective fstRingHom fstRingHom_surjective

/-- The maximal ideals `⟨vElem⟩` and `⟨vElem + 1⟩` of `F4v` are distinct. -/
theorem span_vElem_ne_span_vElem_add_one :
    Ideal.span ({vElem} : Set F4v) ≠ Ideal.span ({vElem + 1} : Set F4v) :=
  fun h ↦ not_isChain_ideals_f4v.1 h.le

/-- `F4v` is not a chain ring: `Set.univ : Set (Ideal F4v)` is not a chain under inclusion. -/
theorem not_isChain_ideal_f4v :
    ¬ IsChain (· ≤ · : Ideal F4v → Ideal F4v → Prop) Set.univ := by
  intro h
  rcases h (Set.mem_univ (Ideal.span ({vElem} : Set F4v)))
      (Set.mem_univ (Ideal.span ({vElem + 1} : Set F4v)))
      span_vElem_ne_span_vElem_add_one with hle | hle
  · exact not_isChain_ideals_f4v.1 hle
  · exact not_isChain_ideals_f4v.2 hle

/-- **Maximal ideal classification for `F4v`**: an ideal of `F4v` is maximal if and only if it is
`⟨vElem⟩` or `⟨vElem + 1⟩`; in particular, `F4v` is semilocal with two maximal ideals. -/
theorem isMaximal_iff_eq_span_vElem_or_add_one (I : Ideal F4v) :
    I.IsMaximal ↔
      I = Ideal.span ({vElem} : Set F4v) ∨ I = Ideal.span ({vElem + 1} : Set F4v) := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · have hmul : vElem * (vElem + 1) ∈ I := by
      rw [add_comm vElem 1, vElem_mul_one_add_vElem]
      exact I.zero_mem
    rcases hI.isPrime.mem_or_mem hmul with hv | hv1
    · exact Or.inl (isMaximal_span_vElem.eq_of_le hI.ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))).symm
    · exact Or.inr (isMaximal_span_vElem_add_one.eq_of_le hI.ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv1))).symm
  · rintro (rfl | rfl)
    · exact isMaximal_span_vElem
    · exact isMaximal_span_vElem_add_one

/-- `F4v` has exactly `2` maximal ideals, confirming its semilocal structure. -/
theorem ncard_maximalIdeals_f4v : {I : Ideal F4v | I.IsMaximal}.ncard = 2 := by
  have heq : {I : Ideal F4v | I.IsMaximal} =
      {Ideal.span ({vElem} : Set F4v), Ideal.span ({vElem + 1} : Set F4v)} := by
    ext I
    exact isMaximal_iff_eq_span_vElem_or_add_one I
  rw [heq, Set.ncard_pair span_vElem_ne_span_vElem_add_one]

/-- `F4v` is a semilocal ring (`IsSemilocalRing F4v`), being ring-isomorphic via `grayEquiv` to
the product `F4 × F4` of two local rings. -/
theorem isSemilocalRing_f4v : IsSemilocalRing F4v := by
  have : IsSemilocalRing F4 := inferInstance
  have : IsSemilocalRing (F4 × F4) := PaperLib.IsSemilocalRing.prod
  exact PaperLib.RingEquiv.isSemilocalRing grayEquiv.toRingEquiv.symm

/-- The `F4`-linear Frobenius trace form on `F4v` sending `r` to
`(grayEquiv r).1 + (grayEquiv r).2`. -/
@[expose] noncomputable def f4vFrobeniusForm : F4v →ₗ[F4] F4 :=
  (LinearMap.fst F4 F4 F4 + LinearMap.snd F4 F4 F4).comp grayEquiv.toLinearMap

/-- Defining equation for `f4vFrobeniusForm`. -/
theorem f4vFrobeniusForm_def :
    f4vFrobeniusForm =
      (LinearMap.fst F4 F4 F4 + LinearMap.snd F4 F4 F4).comp grayEquiv.toLinearMap := (rfl)

@[simp, grind =]
theorem f4vFrobeniusForm_apply (r : F4v) :
    f4vFrobeniusForm r = (grayEquiv r).1 + (grayEquiv r).2 := (rfl)

/-- Nondegeneracy of the Frobenius multiplication pairing `(r, s) ↦ f4vFrobeniusForm (r * s)`. -/
theorem forall_f4vFrobeniusForm_mul_eq_zero_iff (r : F4v) :
    (∀ s : F4v, f4vFrobeniusForm (r * s) = 0) ↔ r = 0 := by
  refine ⟨fun h ↦ grayEquiv.injective ?_, fun hr s ↦ by simp [hr]⟩
  have h1 : (grayEquiv r).1 = 0 := by
    simpa using h vElem
  have h2 : (grayEquiv r).2 = 0 := by
    have hs := h (1 + vElem)
    rw [f4vFrobeniusForm_apply, map_mul, grayEquiv_one_add_vElem] at hs
    simpa using hs
  ext <;> simp [h1, h2]

/-- `f4vFrobeniusForm` is a symmetric Frobenius functional on the `F4`-algebra `F4v`. -/
theorem isSymmetricFrobeniusFunctional_f4vFrobeniusForm :
    f4vFrobeniusForm.IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun r hr ↦ (forall_f4vFrobeniusForm_mul_eq_zero_iff r).mp hr,
      fun s hs ↦ (forall_f4vFrobeniusForm_mul_eq_zero_iff s).mp fun r ↦ by
        rw [mul_comm]; exact hs r⟩
  apply_mul_comm r s := by rw [mul_comm]

/-- Frobenius ideal characterization: `ker f4vFrobeniusForm` contains no nonzero ideal of `F4v`. -/
theorem ideal_eq_bot_of_le_ker_f4vFrobeniusForm (I : Ideal F4v)
    (hI : (I.restrictScalars F4 : Submodule F4 F4v) ≤ LinearMap.ker f4vFrobeniusForm) :
    I = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro r hr
  exact (forall_f4vFrobeniusForm_mul_eq_zero_iff r).mp fun s ↦ hI (I.mul_mem_right s hr)

/-- `F4v` is a finite Frobenius ring (`Ring.IsFrobeniusRing F4v`), admitting a generating character
transported along `grayEquiv` from the product of `FiniteField.traceCircleChar F4` on `F4 × F4`.
-/
theorem isFrobeniusRing_f4v : Ring.IsFrobeniusRing F4v := by
  let χ : AddChar F4 Circle := FiniteField.traceCircleChar F4
  have hχ : Ring.IsGeneratingCharacter χ := FiniteField.isGeneratingCharacter_traceCircle F4
  let ψ : AddChar (F4 × F4) Circle :=
    { toFun := fun p ↦ χ p.1 * χ p.2
      map_zero_eq_one' := by
        rw [Prod.fst_zero, Prod.snd_zero, AddChar.map_zero_eq_one, mul_one]
      map_add_eq_mul' := fun p q ↦ by
        rw [Prod.fst_add, Prod.snd_add, χ.map_add_eq_mul, χ.map_add_eq_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have hψ : ∀ p : F4 × F4, ψ p = χ p.1 * χ p.2 := fun _ ↦ rfl
  have hinj : Function.Injective ψ.leftMulShift := by
    intro a b hab
    have h1 : χ.leftMulShift a.1 = χ.leftMulShift b.1 := by
      ext1 x
      have hx := DFunLike.congr_fun hab (x, 0)
      simp_rw [AddChar.leftMulShift_apply, hψ, Prod.fst_mul, Prod.snd_mul] at hx
      simp_rw [mul_zero, AddChar.map_zero_eq_one, mul_one] at hx
      simp_rw [AddChar.leftMulShift_apply]
      exact hx
    have h2 : χ.leftMulShift a.2 = χ.leftMulShift b.2 := by
      ext1 y
      have hy := DFunLike.congr_fun hab (0, y)
      simp_rw [AddChar.leftMulShift_apply, hψ, Prod.fst_mul, Prod.snd_mul] at hy
      simp_rw [mul_zero, AddChar.map_zero_eq_one, one_mul] at hy
      simp_rw [AddChar.leftMulShift_apply]
      exact hy
    exact Prod.ext (hχ.injective h1) (hχ.injective h2)
  let eProd : AddChar (F4 × F4) Circle ≃ AddChar F4 Circle × AddChar F4 Circle :=
    { toFun := fun φ ↦
        (φ.compAddMonoidHom (AddMonoidHom.inl F4 F4),
          φ.compAddMonoidHom (AddMonoidHom.inr F4 F4))
      invFun := fun p ↦
        { toFun := fun xy ↦ p.1 xy.1 * p.2 xy.2
          map_zero_eq_one' := by
            rw [Prod.fst_zero, Prod.snd_zero, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one,
              mul_one]
          map_add_eq_mul' := fun u v ↦ by
            rw [Prod.fst_add, Prod.snd_add, p.1.map_add_eq_mul, p.2.map_add_eq_mul]
            exact mul_mul_mul_comm _ _ _ _ }
      left_inv := fun φ ↦ by
        ext1 p
        rw [AddChar.coe_mk]
        dsimp only
        rw [AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply,
          AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, ← φ.map_add_eq_mul]
        have hsum : (p.1, (0 : F4)) + (0, p.2) = p :=
          Prod.ext (by rw [Prod.fst_add, add_zero]) (by rw [Prod.snd_add, zero_add])
        rw [hsum]
      right_inv := fun ⟨φ₁, φ₂⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext1 x
          rw [AddChar.compAddMonoidHom_apply, AddMonoidHom.inl_apply, AddChar.coe_mk]
          dsimp only
          rw [AddChar.map_zero_eq_one, mul_one]
        · ext1 y
          rw [AddChar.compAddMonoidHom_apply, AddMonoidHom.inr_apply, AddChar.coe_mk]
          dsimp only
          rw [AddChar.map_zero_eq_one, one_mul] }
  let eF4 : F4 ≃ AddChar F4 Circle := Equiv.ofBijective χ.leftMulShift hχ.bijective
  let e : (F4 × F4) ≃ AddChar (F4 × F4) Circle := (Equiv.prodCongr eF4 eF4).trans eProd.symm
  have hinj' : Function.Injective (e.symm ∘ ψ.leftMulShift) := e.symm.injective.comp hinj
  have hbij' : Function.Bijective (e.symm ∘ ψ.leftMulShift) :=
    Finite.injective_iff_bijective.mp hinj'
  have hcomp : e ∘ (e.symm ∘ ψ.leftMulShift) = ψ.leftMulShift := by
    funext a
    exact e.apply_symm_apply (ψ.leftMulShift a)
  have hbij : Function.Bijective ψ.leftMulShift := hcomp ▸ e.bijective.comp hbij'
  have hprod : Ring.IsFrobeniusRing (F4 × F4) :=
    (Ring.isFrobeniusRing_iff (F4 × F4)).mpr
      ⟨inferInstance, ψ, (Ring.isGeneratingCharacter_iff ψ).mpr hbij⟩
  exact RingEquiv.isFrobeniusRing grayEquiv.toRingEquiv.symm hprod

/-! ### Codes over `F4v`, cyclic ideals, Hamming distance, and reciprocal polynomial -/

/-- The `F4v`-linear isomorphism `(Fin n → F4v) ≃ₗ[F4v] (F4v[X] ⧸ Ideal.span {X ^ n - 1})`
identifying codewords of length `n` over `F4v` with polynomial residue classes modulo `X ^ n - 1`.
-/
@[expose] noncomputable def f4vCodewordPolyQuotEquiv (n : ℕ) [NeZero n] :
    (Fin n → F4v) ≃ₗ[F4v] (F4v[X] ⧸ Ideal.span ({X ^ n - 1} : Set F4v[X])) :=
  cyclicQuotLinearEquiv F4v n

/-- Defining equation for `f4vCodewordPolyQuotEquiv`. -/
theorem f4vCodewordPolyQuotEquiv_def (n : ℕ) [NeZero n] :
    f4vCodewordPolyQuotEquiv n = cyclicQuotLinearEquiv F4v n := (rfl)

@[simp, grind =]
theorem f4vCodewordPolyQuotEquiv_apply {n : ℕ} [NeZero n] (v : Fin n → F4v) :
    f4vCodewordPolyQuotEquiv n v =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F4v[X])) (codewordToPoly v) := (rfl)

@[simp, grind =]
theorem f4vCodewordPolyQuotEquiv_symm_apply_mk {n : ℕ} [NeZero n] (f : F4v[X]) :
    (f4vCodewordPolyQuotEquiv n).symm
      (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F4v[X])) f) =
        polyToCodeword n (f %ₘ (X ^ n - 1)) := (rfl)

/-- `f4vCodewordPolyQuotEquiv n` intertwines `cyclicShift F4v n` with multiplication by `X`. -/
theorem f4vCodewordPolyQuotEquiv_cyclicShift {n : ℕ} [NeZero n] (v : Fin n → F4v) :
    f4vCodewordPolyQuotEquiv n (cyclicShift F4v n v) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F4v[X])) X *
        f4vCodewordPolyQuotEquiv n v :=
  cyclicQuotLinearEquiv_cyclicShift v

/-- **Cyclic code ideal theorem over `F4v`**: a linear code `C` of positive length `n` over `F4v`
is cyclic if and only if it is the preimage under `f4vCodewordPolyQuotEquiv n` of an ideal of
`F4v[X] ⧸ Ideal.span {X ^ n - 1}`. -/
theorem isCyclicCode_f4v_iff_exists_ideal {n : ℕ} [NeZero n] (C : LinearCode F4v (Fin n)) :
    IsCyclicCode C ↔
      ∃ I : Ideal (F4v[X] ⧸ Ideal.span ({X ^ n - 1} : Set F4v[X])),
        C = (I.restrictScalars F4v).comap (f4vCodewordPolyQuotEquiv n).toLinearMap := by
  let Q := F4v[X] ⧸ Ideal.span ({X ^ n - 1} : Set F4v[X])
  let e := f4vCodewordPolyQuotEquiv n
  let xBar : Q := Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F4v[X])) X
  constructor
  · intro hC
    let M : Submodule F4v Q := C.map e.toLinearMap
    have hX : ∀ y ∈ M, xBar * y ∈ M := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨cyclicShift F4v n v, hC v hv, f4vCodewordPolyQuotEquiv_cyclicShift v⟩
    have hXpow : ∀ (k : ℕ), ∀ y ∈ M, xBar ^ k * y ∈ M := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih =>
        intro y hy
        rw [pow_succ' xBar k, mul_assoc]
        exact hX _ (ih y hy)
    have hpoly : ∀ (p : F4v[X]), ∀ y ∈ M,
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F4v[X])) p * y ∈ M := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        intro y hy
        rw [map_add, add_mul]
        exact M.add_mem (ih₁ y hy) (ih₂ y hy)
      | monomial k a =>
        intro y hy
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_assoc]
        have hsmul : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F4v[X])) (Polynomial.C a) *
            (xBar ^ k * y) = a • (xBar ^ k * y) := by
          obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (xBar ^ k * y)
          rw [← hq, ← map_mul, ← smul_eq_C_mul]
          rfl
        rw [hsmul]
        exact M.smul_mem a (hXpow k y hy)
    refine ⟨{
      carrier := M
      zero_mem' := M.zero_mem
      add_mem' := M.add_mem
      smul_mem' := fun q y hy ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact hpoly p y hy }, ?_⟩
    exact (Submodule.comap_map_eq_of_injective e.injective C).symm
  · rintro ⟨I, rfl⟩ v hv
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hv ⊢
    change e (cyclicShift F4v n v) ∈ I
    rw [f4vCodewordPolyQuotEquiv_cyclicShift]
    exact I.mul_mem_left xBar hv

/-- For codewords `c` and `c'` of length `n` over `F4v`, the Hamming distance equals the Hamming
weight of their difference: `d_H(c, c') = wt_H(c - c')`. -/
theorem hammingDist_eq_hammingNorm_sub {n : ℕ} (c c' : Fin n → F4v) :
    hammingDist c c' = hammingNorm (c - c') := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]

/-- Every code `C` of length `n` over `F4v` with at least two distinct codewords attains its
minimum Hamming distance `C.hammingMinDist` as the least Hamming distance between distinct words of
`C`. -/
theorem exists_hammingDist_eq_hammingMinDist_f4v {n : ℕ} {C : Set (Fin n → F4v)}
    (hC : ∃ c ∈ C, ∃ c' ∈ C, c ≠ c') :
    (∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ hammingDist c c' = C.hammingMinDist) ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → C.hammingMinDist ≤ hammingDist c c' :=
  ⟨Set.exists_hammingDist_eq_hammingMinDist hC,
    fun _ hc _ hc' hne ↦ Set.hammingMinDist_le hc hc' hne⟩

/-- For any linear code `C` of length `n` over `F4v`, the minimum Hamming distance equals the
infimum of Hamming weights of nonzero codewords. -/
theorem hammingMinDist_linearCode_f4v_eq_sInf_hammingNorm {n : ℕ} (C : LinearCode F4v (Fin n)) :
    (C : Set (Fin n → F4v)).hammingMinDist =
      sInf {d | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d} :=
  Set.hammingMinDist_eq_sInf_hammingNorm (E := C.toAddSubgroup)

/-- For `i ≤ f.natDegree`, the `i`-th coefficient of the reciprocal polynomial `f.reverse` is
`f.coeff (f.natDegree - i)`. -/
theorem coeff_reverse_of_le {R : Type*} [Semiring R] (f : R[X]) {i : ℕ} (hi : i ≤ f.natDegree) :
    f.reverse.coeff i = f.coeff (f.natDegree - i) := by
  rw [coeff_reverse, revAt_le hi]

/-- Explicit expansion of the reciprocal polynomial:
`f.reverse = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff (f.natDegree - i)) * X ^ i`. -/
theorem reverse_eq_sum_range {R : Type*} [Semiring R] (f : R[X]) :
    f.reverse = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff (f.natDegree - i)) * X ^ i := by
  ext m
  change f.reverse.coeff m =
    (Polynomial.lcoeff R m)
      (∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff (f.natDegree - i)) * X ^ i)
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, C_mul_X_pow_eq_monomial, coeff_monomial]
  by_cases hm : m ≤ f.natDegree
  · rw [coeff_reverse_of_le f hm, Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp [him]
    · intro hm_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm_mem
  · have hlt : f.reverse.natDegree < m :=
      (Polynomial.reverse_natDegree_le f).trans_lt (Nat.lt_of_not_ge hm)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Finset.sum_eq_zero]
    intro i hi
    have him : i ≠ m :=
      Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.not_lt.mp (by omega)))
    simp [him]

end Papers.arxiv_2512_13295
