module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, "On
   gcd-graphs over finite rings", arXiv:2503.04086, https://arxiv.org/abs/2503.04086. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Papers.arxiv_2503_04086.Basic
public import Papers.arxiv_2503_04086.SymmetricAlgebra

import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas


/-!
# Section 4 (Part 2): Generalized Ramanujan Sums and Spectrum of Gcd-Graphs

Formalization of Section 4 (Part 2, lines 525–645) of Tung T. Nguyen and
Nguyễn Duy Tân, "On gcd-graphs over finite rings" (`arXiv:2503.04086`), under standard Lean axioms:
generalized Ramanujan sums (`genRamanujanSum`), ring Euler totient and Möbius functions
(`ringTotient`, `ringMoebius`, product formulas, local and Dedekind-quotient evaluations),
evaluation at `1` and arbitrary `g`, explicit eigenvalues and characteristic polynomial of
`gcdGraphOfIdeals D`, integrality of the spectrum, and unit-scaling invariance.

## Main declarations

- `genRamanujanSum`, `genRamanujanSum_def`, `genRamanujanSum_eq_sum`,
  `genRamanujanSum_of_ringEquiv`: generalized Ramanujan sums over finite symmetric
  `ZMod n`-algebras.
- `ringTotient`, `ringTotient_def`, `ringTotient_pos`, `ringTotient_of_ringEquiv`,
  `ringTotient_pi`, `ringTotient_prod`, `ringTotient_zmod`: Euler number `φ(T) = |Tˣ|`.
- `ringMoebius`, `ringMoebius_def`, `ringMoebius_of_subsingleton`, `ringMoebius_local`,
  `ringMoebius_of_ringEquiv`, `ringMoebius_pi`, `ringMoebius_prod`, `ringMoebius_dedekind_quotient`:
  Möbius function `μ(T)` of finite commutative rings and Dedekind-domain quotients.
- `genRamanujanSum_one_pi`, `genRamanujanSum_one_local`, `genRamanujanSum_one`: Lamprecht product
  factorization and evaluation `c_ψ(1, R) = μ(R)`.
- `ringTotient_quotient_annihilator_dvd`, `genRamanujanSum_eq_natDiv_mul_moebius`,
  `genRamanujanSum_eq_totient_div_mul_moebius`: evaluation of `c_ψ(g, R)` for arbitrary `g : R`.
- `quotientAnnihilatorMulEquiv`, `genRamanujanSum_quotientFunctional_eq`: iterated annihilator
  quotient isomorphism and Ramanujan sum formula on `R ⧸ (Ideal.span {x}).annihilator`.
- `gcdGraphEigenvalue`, `gcdGraphEigenvalue_eq_sum_genRamanujanSum`, `adjMatrix_mulVec_addChar`,
  `charpoly_adjMatrix_gcdGraphOfIdeals`, `eigenvalues_adjMatrix_gcdGraphOfIdeals`,
  `gcdGraphEigenvalue_mem_range_intCast`, `gcdGraphEigenvalue_units_mul`: explicit spectrum of
  `gcdGraphOfIdeals D`, integrality of eigenvalues, and unit-scaling invariance.

## Source correspondence

- Definition 4.7 (`generalized_gcd_graphs_new.tex`, lines 526–529): `genRamanujanSum`,
  `genRamanujanSum_def`, `genRamanujanSum_eq_sum`, `genRamanujanSum_of_ringEquiv`.
- Definitions 4.8–4.9 and `\label{lem:property_mobius}` (Lemma 4.11): `ringTotient`, `ringMoebius`,
  `ringTotient_prod`, `ringMoebius_prod`, `ringTotient_pi`, `ringMoebius_pi`.
- Example 4.10 (`generalized_gcd_graphs_new.tex`, lines 556–560): `ringMoebius_dedekind_quotient`.
- `\label{prop:value_at_1}` (Proposition 4.12): `genRamanujanSum_one_pi`,
  `genRamanujanSum_one_local`, `genRamanujanSum_one`.
- `\label{prop:evaluate_at_g}` (Theorem 4.13): `ringTotient_quotient_annihilator_dvd`,
  `genRamanujanSum_eq_natDiv_mul_moebius`, `genRamanujanSum_eq_totient_div_mul_moebius`.
- Lemma 4.14 (`generalized_gcd_graphs_new.tex`, lines 615–619): `quotientAnnihilatorMulEquiv`,
  `genRamanujanSum_quotientFunctional_eq`.
- `\label{thm:main}` (Theorem 4.15): `gcdGraphEigenvalue`,
  `gcdGraphEigenvalue_eq_sum_genRamanujanSum`, `adjMatrix_mulVec_addChar`,
  `charpoly_adjMatrix_gcdGraphOfIdeals`, `eigenvalues_adjMatrix_gcdGraphOfIdeals`,
  `gcdGraphEigenvalue_mem_range_intCast`.
- Corollary 4.16 (`generalized_gcd_graphs_new.tex`, lines 641–643): `gcdGraphEigenvalue_units_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04086

/-! ### 1. Generalized Ramanujan Sums (Definition 4.7) -/

section GeneralizedRamanujanSum

/-- The generalized Ramanujan sum `c_ψ(g, R) = ∑_{u ∈ Rˣ} ζ ^ (ψ (g * u)).val` (Definition 4.7). -/
noncomputable def genRamanujanSum {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    (ψ : R →ₗ[ZMod n] ZMod n) (g : R) : ℂ := by
  classical
  let : Fintype R := Fintype.ofFinite R
  exact ∑ u : Rˣ, AddChar.zmodChar n hζ.pow_eq_one (ψ (g * (u : R)))

/-- Definitional unfolding of `genRamanujanSum`. -/
theorem genRamanujanSum_def {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    (ψ : R →ₗ[ZMod n] ZMod n) (g : R) :
    genRamanujanSum hζ ψ g = by
      classical
      let : Fintype R := Fintype.ofFinite R
      exact ∑ u : Rˣ, ζ ^ (ψ (g * (u : R))).val := by
  classical
  simp only [genRamanujanSum, AddChar.zmodChar_apply]

/-- Unfolding of `genRamanujanSum` with explicit `Fintype` and `DecidableEq` instances. -/
theorem genRamanujanSum_eq_sum {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Algebra (ZMod n) R]
    (ψ : R →ₗ[ZMod n] ZMod n) (g : R) :
    genRamanujanSum hζ ψ g = ∑ u : Rˣ, ζ ^ (ψ (g * (u : R))).val := by
  rw [genRamanujanSum_def]; congr!

/-- Invariance of `genRamanujanSum` under ring isomorphisms intertwining `ψ₁` and `ψ₂`. -/
theorem genRamanujanSum_of_ringEquiv {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R₁ R₂ : Type*} [CommRing R₁] [Finite R₁] [Algebra (ZMod n) R₁]
    [CommRing R₂] [Finite R₂] [Algebra (ZMod n) R₂] (e : R₁ ≃+* R₂)
    {ψ₁ : R₁ →ₗ[ZMod n] ZMod n} {ψ₂ : R₂ →ₗ[ZMod n] ZMod n}
    (hψ : ∀ r : R₁, ψ₂ (e r) = ψ₁ r) (g : R₁) :
    genRamanujanSum hζ ψ₂ (e g) = genRamanujanSum hζ ψ₁ g := by
  classical
  let : Fintype R₁ := Fintype.ofFinite R₁; let : Fintype R₂ := Fintype.ofFinite R₂
  rw [genRamanujanSum_eq_sum, genRamanujanSum_eq_sum]; symm
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun u ↦ ?_
  change ζ ^ (ψ₁ (g * (u : R₁))).val = ζ ^ (ψ₂ (e g * e (u : R₁))).val; rw [← map_mul, hψ]

end GeneralizedRamanujanSum

/-! ### 2. Euler Totient and Möbius Functions of Finite Rings (Definitions 4.8–4.9, Lemma 4.11) -/

section TotientAndMoebius

/-- The Euler number (totient) `φ(T) = |Tˣ|` of a finite ring `T` (Definition 4.8). -/
noncomputable def ringTotient (T : Type*) [Ring T] : ℕ := Nat.card Tˣ

/-- Definitional unfolding of `ringTotient`. -/
theorem ringTotient_def (T : Type*) [Ring T] : ringTotient T = Nat.card Tˣ := rfl

/-- The Euler number of any finite ring is strictly positive. -/
theorem ringTotient_pos (T : Type*) [Ring T] [Finite T] : 0 < ringTotient T := Nat.card_pos

/-- Ring isomorphisms preserve `ringTotient`. -/
theorem ringTotient_of_ringEquiv {T₁ T₂ : Type*} [Ring T₁] [Ring T₂] (e : T₁ ≃+* T₂) :
    ringTotient T₁ = ringTotient T₂ :=
  Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv

/-- Multiplicativity of `ringTotient` over a finite indexed product of rings. -/
theorem ringTotient_pi {ι : Type*} [Fintype ι] (T : ι → Type*) [∀ i, Ring (T i)] :
    ringTotient (∀ i, T i) = ∏ i : ι, ringTotient (T i) := by
  rw [ringTotient_def, Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]; rfl

/-- Multiplicativity of `ringTotient` over a binary product of rings (Lemma 4.11). -/
theorem ringTotient_prod (T₁ T₂ : Type*) [Ring T₁] [Ring T₂] :
    ringTotient (T₁ × T₂) = ringTotient T₁ * ringTotient T₂ := by
  rw [ringTotient_def, Nat.card_congr MulEquiv.prodUnits.toEquiv, Nat.card_prod]; rfl

/-- For `m > 0`, `ringTotient (ZMod m)` equals Euler's totient `Nat.totient m`. -/
theorem ringTotient_zmod (m : ℕ) [NeZero m] : ringTotient (ZMod m) = Nat.totient m := by
  rw [ringTotient_def, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- The Möbius function `μ(T)` of a finite commutative ring `T` (Definition 4.9). -/
noncomputable def ringMoebius (T : Type*) [CommRing T] : ℤ := by
  classical
  exact if IsReduced T then (-1 : ℤ) ^ Nat.card (MaximalSpectrum T) else 0

/-- Definitional unfolding of `ringMoebius`. -/
theorem ringMoebius_def (T : Type*) [CommRing T] :
    ringMoebius T = by
      classical
      exact if IsReduced T then (-1 : ℤ) ^ Nat.card (MaximalSpectrum T) else 0 := rfl

/-- On a trivial (subsingleton) commutative ring, `ringMoebius T = 1`. -/
theorem ringMoebius_of_subsingleton (T : Type*) [CommRing T] [Subsingleton T] :
    ringMoebius T = 1 := by
  classical
  have hred : IsReduced T := ⟨fun x _ ↦ Subsingleton.elim x 0⟩
  have hemp : IsEmpty (MaximalSpectrum T) := ⟨fun M ↦ M.isMaximal.ne_top (Subsingleton.elim _ _)⟩
  rw [ringMoebius_def]; simp [hred, Nat.card_of_isEmpty]

/-- On a finite commutative local ring `T`, `ringMoebius T = if IsField T then -1 else 0`. -/
theorem ringMoebius_local (T : Type*) [CommRing T] [Finite T] [IsLocalRing T] :
    ringMoebius T = by
      classical
      exact if IsField T then -1 else 0 := by
  classical
  have : Unique (MaximalSpectrum T) :=
    ⟨⟨IsLocalRing.maximalIdeal T, IsLocalRing.maximalIdeal.isMaximal T⟩,
      fun M ↦ MaximalSpectrum.ext (IsLocalRing.eq_maximalIdeal M.isMaximal)⟩
  have hred_iff : IsReduced T ↔ IsField T := by
    refine ⟨fun _ ↦ ?_, fun hf ↦ by let : Field T := hf.toField; infer_instance⟩
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]; intro x hx
    obtain ⟨i, j, hij, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ n)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hpow.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hdiff : x ^ i * (1 - x ^ (j - i)) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le, hpow, sub_self]
    have hu : IsUnit (1 - x ^ (j - i)) := by
      rw [← IsLocalRing.notMem_maximalIdeal]; intro h1
      exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr
        (sub_add_cancel 1 (x ^ (j - i)) ▸ add_mem h1
          ((IsLocalRing.maximalIdeal T).pow_mem_of_mem hx _ (Nat.sub_pos_of_lt hlt))))
    exact Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨i, hu.mul_left_eq_zero.mp hdiff⟩)
  rw [ringMoebius_def]; by_cases hf : IsField T <;> simp [hred_iff, hf]

private noncomputable def maximalSpectrumRingEquiv {T₁ T₂ : Type*} [CommRing T₁] [CommRing T₂]
    (e : T₁ ≃+* T₂) : MaximalSpectrum T₁ ≃ MaximalSpectrum T₂ where
  toFun M := ⟨M.asIdeal.map e.toRingHom, Ideal.map_isMaximal_of_equiv e⟩
  invFun N := ⟨N.asIdeal.comap e.toRingHom,
    Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective (K := N.asIdeal)⟩
  left_inv _ := MaximalSpectrum.ext (Ideal.comap_map_of_bijective e.toRingHom e.bijective)
  right_inv N :=
    MaximalSpectrum.ext (Ideal.map_comap_of_surjective e.toRingHom e.surjective N.asIdeal)

/-- Ring isomorphisms preserve `ringMoebius`. -/
theorem ringMoebius_of_ringEquiv {T₁ T₂ : Type*} [CommRing T₁] [CommRing T₂] (e : T₁ ≃+* T₂) :
    ringMoebius T₁ = ringMoebius T₂ := by
  classical
  have hred : IsReduced T₁ ↔ IsReduced T₂ :=
    ⟨fun _ ↦ isReduced_of_injective e.symm.toRingHom e.symm.injective,
     fun _ ↦ isReduced_of_injective e.toRingHom e.injective⟩
  simp only [ringMoebius_def, hred, Nat.card_congr (maximalSpectrumRingEquiv e)]

private lemma isMaximal_map_of_ker_le {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {I : Ideal A} (hI : I.IsMaximal)
    (hker : RingHom.ker f ≤ I) : (I.map f).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hq : RingHom.ker ((Ideal.Quotient.mk (I.map f)).comp f) = I := by
    ext x; rw [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, Ideal.comap_map_of_surjective f hf,
      ← RingHom.ker, sup_eq_left.mpr hker]
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  exact ((Ideal.quotEquivOfEq hq.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hf))).symm.toMulEquiv
    |>.isField (Field.toIsField _)

private lemma maximalSpectrum_pi_exists_unique {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] (P : MaximalSpectrum (∀ i, R i)) :
    ∃! i : ι, Pi.single i (1 : R i) ∉ P.asIdeal := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ : ∃ i : ι, Pi.single i (1 : R i) ∉ P.asIdeal := by
    by_contra hall; push Not at hall
    have hsum : (∑ i : ι, Pi.single i (1 : R i)) = 1 := by ext j; simp [Finset.sum_apply]
    exact P.isMaximal.ne_top
      ((Ideal.eq_top_iff_one _).mpr (hsum ▸ P.asIdeal.sum_mem fun i _ ↦ hall i))
  refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hji
  have hmul : Pi.single i (1 : R i) * Pi.single j (1 : R j) = 0 := by
    ext k; by_cases hki : k = i <;> simp [hki, hji]
  exact (P.isMaximal.isPrime.mul_mem_iff_mem_or_mem.mp (hmul ▸ P.asIdeal.zero_mem)).elim hi hj

private lemma maximalSpectrum_pi_ker_le {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] {P : MaximalSpectrum (∀ i, R i)} {i : ι}
    (hi : Pi.single i (1 : R i) ∉ P.asIdeal) : RingHom.ker (Pi.evalRingHom R i) ≤ P.asIdeal := by
  intro x hx; rw [RingHom.mem_ker, Pi.evalRingHom_apply] at hx
  have hmul : Pi.single i (1 : R i) * x = 0 := by
    ext j; by_cases hji : j = i
    · subst hji; simp [hx]
    · simp [hji]
  exact (P.isMaximal.isPrime.mul_mem_iff_mem_or_mem.mp (hmul ▸ P.asIdeal.zero_mem)).resolve_left hi

private lemma maximalSpectrumPiEquiv_right_inv_aux {ι : Type*}
    (R : ι → Type*) [∀ i, CommRing (R i)] {i j : ι} (hji : j = i) (M : MaximalSpectrum (R i))
    (hmax : ((M.asIdeal.comap (Pi.evalRingHom R i)).map (Pi.evalRingHom R j)).IsMaximal) :
    (⟨j, ⟨(M.asIdeal.comap (Pi.evalRingHom R i)).map (Pi.evalRingHom R j), hmax⟩⟩ :
      Σ k : ι, MaximalSpectrum (R k)) = ⟨i, M⟩ := by
  subst hji; exact Sigma.ext rfl (heq_of_eq (MaximalSpectrum.ext
    (Ideal.map_comap_of_surjective (Pi.evalRingHom R j) (Function.surjective_eval j) M.asIdeal)))

private noncomputable def maximalSpectrumPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] :
    MaximalSpectrum (∀ i, R i) ≃ Σ i : ι, MaximalSpectrum (R i) where
  toFun P :=
    let h := maximalSpectrum_pi_exists_unique R P
    ⟨Classical.choose h, ⟨P.asIdeal.map (Pi.evalRingHom R (Classical.choose h)),
      isMaximal_map_of_ker_le _ (Function.surjective_eval _) P.isMaximal
        (maximalSpectrum_pi_ker_le R (Classical.choose_spec h).1)⟩⟩
  invFun p := ⟨p.2.asIdeal.comap (Pi.evalRingHom R p.1),
    Ideal.comap_isMaximal_of_surjective _ (Function.surjective_eval p.1) (K := p.2.asIdeal)⟩
  left_inv P := MaximalSpectrum.ext (by
    dsimp only; rw [Ideal.comap_map_of_surjective _ (Function.surjective_eval _), ← RingHom.ker,
      sup_eq_left.mpr (maximalSpectrum_pi_ker_le R
        (Classical.choose_spec (maximalSpectrum_pi_exists_unique R P)).1)])
  right_inv := fun ⟨i, M⟩ ↦ by
    dsimp only
    set P : MaximalSpectrum (∀ j, R j) := ⟨M.asIdeal.comap (Pi.evalRingHom R i),
      Ideal.comap_isMaximal_of_surjective _ (Function.surjective_eval i) (K := M.asIdeal)⟩
    have h1 : Pi.single i (1 : R i) ∉ P.asIdeal := by
      change (Pi.single i (1 : R i)) i ∉ M.asIdeal; rw [Pi.single_eq_same]
      exact fun h ↦ M.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    exact maximalSpectrumPiEquiv_right_inv_aux R
      ((Classical.choose_spec (maximalSpectrum_pi_exists_unique R P)).2 i h1).symm M _

/-- Multiplicativity of `ringMoebius` over a finite indexed product of commutative rings
(Lemma 4.11). -/
theorem ringMoebius_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    ringMoebius (∀ i, R i) = ∏ i : ι, ringMoebius (R i) := by
  classical
  have hred_iff : IsReduced (∀ i, R i) ↔ ∀ i : ι, IsReduced (R i) := by
    refine ⟨fun _ i ↦ ⟨fun x ⟨k, hk⟩ ↦ ?_⟩, fun _ ↦ inferInstance⟩
    cases k with
    | zero => exact @Subsingleton.elim _ (subsingleton_of_zero_eq_one (pow_zero x ▸ hk).symm) x 0
    | succ k =>
      have hnil : IsNilpotent (Pi.single i x : ∀ j, R j) := ⟨k + 1, by
        ext j; by_cases hji : j = i
        · subst hji; simp [hk]
        · simp [hji]⟩
      simpa using congrFun hnil.eq_zero i
  by_cases hr : ∀ i : ι, IsReduced (R i)
  · have hcard : Nat.card (MaximalSpectrum (∀ i, R i)) =
        ∑ i : ι, Nat.card (MaximalSpectrum (R i)) := by
      rw [Nat.card_congr (maximalSpectrumPiEquiv R), Nat.card_sigma]
    simp only [ringMoebius_def, hred_iff.mpr hr, hr, ↓reduceIte, hcard,
      ← Finset.prod_pow_eq_pow_sum]
  · simp only [ringMoebius_def, mt hred_iff.mp hr, ↓reduceIte]; push Not at hr
    obtain ⟨i₀, hi₀⟩ := hr; exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

private def uliftRingEquiv.{w, u} (R : Type u) [CommRing R] : ULift.{w} R ≃+* R where
  toFun := ULift.down; invFun := ULift.up; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- Multiplicativity of `ringMoebius` over a binary product of finite commutative rings
(Lemma 4.11). -/
theorem ringMoebius_prod.{u, v} (R₁ : Type u) (R₂ : Type v) [CommRing R₁] [Finite R₁]
    [CommRing R₂] [Finite R₂] :
    ringMoebius (R₁ × R₂) = ringMoebius R₁ * ringMoebius R₂ := by
  let T : Bool → Type (max u v) | true => ULift.{v} R₁ | false => ULift.{u} R₂
  let instCR : ∀ b, CommRing (T b) | true => inferInstance | false => inferInstance
  have : ∀ b, Finite (T b) := fun b ↦ by cases b <;> exact inferInstance
  let e : (R₁ × R₂) ≃+* ∀ b : Bool, T b :=
    { toFun := fun p b ↦ match b with | true => ⟨p.1⟩ | false => ⟨p.2⟩
      invFun := fun f ↦ ((f true).down, (f false).down), left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun b ↦ by cases b <;> rfl
      map_mul' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl
      map_add' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl }
  rw [ringMoebius_of_ringEquiv e, ringMoebius_pi T, Fintype.prod_bool]
  exact congrArg₂ (· * ·) (ringMoebius_of_ringEquiv (uliftRingEquiv.{v} R₁))
    (ringMoebius_of_ringEquiv (uliftRingEquiv.{u} R₂))

/-! ### 3. Dedekind Domain Quotients (Example 4.10) -/

section DedekindQuotient

open UniqueFactorizationMonoid

/-- Möbius function of a finite quotient `A ⧸ a` of a Dedekind domain `A` by `a ≠ ⊥`
(Example 4.10). -/
theorem ringMoebius_dedekind_quotient {A : Type*} [CommRing A] [IsDedekindDomain A]
    {a : Ideal A} (ha : a ≠ ⊥) [Finite (A ⧸ a)] :
    ringMoebius (A ⧸ a) = by
      classical
      exact if Squarefree a then (-1 : ℤ) ^ (factors a).toFinset.card else 0 := by
  classical
  let e := IsDedekindDomain.quotientEquivPiFactors ha
  have : ∀ P : (factors a).toFinset,
      Finite (A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) := fun P ↦
    Finite.of_surjective ((Pi.evalRingHom (fun Q : (factors a).toFinset ↦
      A ⧸ (Q : Ideal A) ^ (factors a).count (Q : Ideal A)) P).comp e.toRingHom)
      ((Function.surjective_eval P).comp e.surjective)
  rw [ringMoebius_of_ringEquiv e, ringMoebius_pi]
  have hfac : ∀ P : (factors a).toFinset,
      ringMoebius (A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) =
        if (factors a).count (P : Ideal A) = 1 then -1 else 0 := fun P ↦ by
    have hP_mem : (P : Ideal A) ∈ factors a := Multiset.mem_toFinset.mp P.prop
    have hP_prime : Prime (P : Ideal A) := prime_of_factor (P : Ideal A) hP_mem
    have hP_max : (P : Ideal A).IsMaximal :=
      (Ideal.isPrime_of_prime hP_prime).isMaximal hP_prime.ne_zero
    have hcnt_pos : 0 < (factors a).count (P : Ideal A) := Multiset.count_pos.mpr hP_mem
    let : IsLocalRing (A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) :=
      Ideal.isLocalRing_quotient_pow_of_isMaximal (P : Ideal A) _ hcnt_pos.ne'
    rw [ringMoebius_local]; by_cases h1 : (factors a).count (P : Ideal A) = 1
    · have hpow1 : (P : Ideal A) ^ (factors a).count (P : Ideal A) = (P : Ideal A) := by
        rw [h1, pow_one]
      have hf : IsField (A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) := by
        let : Field (A ⧸ (P : Ideal A)) := Ideal.Quotient.field (P : Ideal A)
        exact (Ideal.quotEquivOfEq hpow1).toMulEquiv.isField (Field.toIsField _)
      simp only [h1, hf, ↓reduceIte]
    · have hnf : ¬ IsField (A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) := by
        intro hf; let : Field (A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) := hf.toField
        obtain ⟨π, hπ1, hπ2⟩ :=
          Ideal.exists_mem_pow_notMem_pow_succ (P : Ideal A) hP_prime.ne_zero hP_max.ne_top 1
        have hge2 : 2 ≤ (factors a).count (P : Ideal A) := by omega
        refine pow_ne_zero ((factors a).count (P : Ideal A)) (fun h0 ↦ hπ2
          (Ideal.pow_le_pow_right hge2 (Ideal.Quotient.eq_zero_iff_mem.mp h0))) ?_
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (pow_one (P : Ideal A) ▸ hπ1) _
      simp only [h1, hnf, ↓reduceIte]
  simp_rw [hfac]
  have hsq_iff :
      Squarefree a ↔ ∀ P : (factors a).toFinset, (factors a).count (P : Ideal A) = 1 := by
    rw [squarefree_iff_nodup_normalizedFactors ha, ← factors_eq_normalizedFactors,
      Multiset.nodup_iff_count_le_one]
    refine ⟨fun h P ↦ by
      have := h (P : Ideal A); have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.prop)
      omega, fun h Q ↦ ?_⟩
    by_cases hQ : Q ∈ factors a
    · have := h ⟨Q, Multiset.mem_toFinset.mpr hQ⟩; dsimp only at this; omega
    · rw [Multiset.count_eq_zero.mpr hQ]; exact Nat.zero_le 1
  by_cases hsq : Squarefree a
  · simp only [hsq, ↓reduceIte, hsq_iff.mp hsq, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  · obtain ⟨P₀, hP₀⟩ := not_forall.mp (mt hsq_iff.mpr hsq)
    simp only [hsq, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ P₀) (by simp only [hP₀, ↓reduceIte])

end DedekindQuotient

end TotientAndMoebius

/-! ### 4. Evaluation of Generalized Ramanujan Sums (Proposition 4.12, Theorem 4.13, Lemma 4.14) -/

section EvaluateRamanujanSum

private lemma isNonDegenerateFunctional_comp_single {n : ℕ} {ι : Type*} [DecidableEq ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra (ZMod n) (R i)]
    {ψ : (∀ i, R i) →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) (i : ι) :
    IsNonDegenerateFunctional (ψ.comp (LinearMap.single (ZMod n) R i)) := by
  rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero] at hψ ⊢; intro x hx
  have hsingle : Pi.single i x = 0 := hψ (Pi.single i x) fun y ↦ by
    have hmul : y * Pi.single i x = Pi.single i (y i * x) := by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hmul]; exact hx (y i)
  simpa using congrFun hsingle i

private lemma zmodChar_sum_eq_prod {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    AddChar.zmodChar n hζ.pow_eq_one (∑ i ∈ s, f i) =
      ∏ i ∈ s, AddChar.zmodChar n hζ.pow_eq_one (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Product factorization of `genRamanujanSum hζ ψ 1` on a finite product of rings
(Lamprecht's identity, Proposition 4.12). -/
theorem genRamanujanSum_one_pi {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Algebra (ZMod n) (R i)]
    (ψ : (∀ i, R i) →ₗ[ZMod n] ZMod n) :
    genRamanujanSum hζ ψ 1 =
      ∏ i : ι, genRamanujanSum hζ (ψ.comp (LinearMap.single (ZMod n) R i)) 1 := by
  classical
  let : ∀ i, Fintype (R i) := fun i ↦ Fintype.ofFinite (R i)
  rw [genRamanujanSum_eq_sum]; simp_rw [genRamanujanSum_eq_sum]
  rw [Fintype.sum_equiv MulEquiv.piUnits.toEquiv
    (fun u : (∀ i, R i)ˣ ↦ ζ ^ (ψ (1 * (u : ∀ i, R i))).val)
    (fun u : ∀ i, (R i)ˣ ↦ ζ ^ (ψ (1 * fun i ↦ (u i : R i))).val) (fun _ ↦ rfl)]
  simp_rw [show ∀ u : ∀ i, (R i)ˣ, ζ ^ (ψ (1 * fun i ↦ (u i : R i))).val =
      ∏ i : ι, ζ ^ ((ψ.comp (LinearMap.single (ZMod n) R i)) (1 * (u i : R i))).val from fun u ↦ by
    have hsum : (1 * fun i ↦ (u i : R i)) = ∑ i : ι, Pi.single i (1 * (u i : R i)) := by
      ext j; simp [Finset.sum_apply]
    rw [hsum, map_sum]
    simpa only [AddChar.zmodChar_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_single] using
      zmodChar_sum_eq_prod hζ Finset.univ (fun i : ι ↦ ψ (Pi.single i (1 * (u i : R i))))]
  exact (Fintype.prod_sum fun i (u_i : (R i)ˣ) ↦
    ζ ^ ((ψ.comp (LinearMap.single (ZMod n) R i)) (1 * (u_i : R i))).val).symm

/-- On a finite commutative local ring `T` with non-degenerate `ψ`, `genRamanujanSum hζ ψ 1` equals
`-1` when `T` is a field and `0` otherwise (Proposition 4.12). -/
theorem genRamanujanSum_one_local {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {T : Type*} [CommRing T] [Finite T] [IsLocalRing T] [Algebra (ZMod n) T]
    {ψ : T →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) :
    genRamanujanSum hζ ψ 1 = by
      classical
      exact if IsField T then -1 else 0 := by
  classical
  let : Fintype T := Fintype.ofFinite T
  let χ : AddChar T ℂ := addCharOfFunctional hζ ψ 1
  have hχ_ne : χ ≠ 0 := fun h0 ↦ one_ne_zero
    ((bijective_addCharOfFunctional hζ hψ).1 (h0.trans (addCharOfFunctional hζ ψ).map_zero.symm))
  let m : Ideal T := IsLocalRing.maximalIdeal T
  have hsplit : (∑ a : T, χ a) = (∑ a ∈ Finset.univ.filter (fun a : T ↦ IsUnit a), χ a) +
        (∑ a ∈ Finset.univ.filter (fun a : T ↦ ¬ IsUnit a), χ a) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : T ↦ IsUnit a) χ).symm
  have hunits : (∑ a ∈ Finset.univ.filter (fun a : T ↦ IsUnit a), χ a) =
      genRamanujanSum hζ ψ 1 := by
    rw [genRamanujanSum_eq_sum]
    let eU : Tˣ ≃ {a : T // a ∈ Finset.univ.filter (fun a : T ↦ IsUnit a)} := Equiv.ofBijective
      (fun u : Tˣ ↦ ⟨(u : T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩)
      ⟨fun _ _ h ↦ Units.ext (Subtype.mk.inj h), fun ⟨_, ha⟩ ↦ by
        obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp ha).2; exact ⟨u, rfl⟩⟩
    exact (Finset.sum_coe_sort _ χ).symm.trans (Fintype.sum_equiv eU _ _ fun _ ↦ rfl).symm
  have hnonunits : (∑ a ∈ Finset.univ.filter (fun a : T ↦ ¬ IsUnit a), χ a) =
      ∑ a : m, χ (a : T) := by
    let eM : m ≃ {a : T // a ∈ Finset.univ.filter (fun a : T ↦ ¬ IsUnit a)} := Equiv.ofBijective
      (fun a : m ↦ ⟨(a : T), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hu ↦ IsLocalRing.notMem_maximalIdeal.mpr hu a.2⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h), fun ⟨a, ha⟩ ↦ ⟨⟨a, by
          by_contra hm; exact (Finset.mem_filter.mp ha).2 (IsLocalRing.notMem_maximalIdeal.mp hm)⟩,
        rfl⟩⟩
    exact (Finset.sum_coe_sort _ χ).symm.trans (Fintype.sum_equiv eM _ _ fun _ ↦ rfl).symm
  rw [hunits, hnonunits, char_sum_eq_zero_of_ne_zero χ hχ_ne] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit.symm]
  by_cases hf : IsField T
  · simp only [hf, ↓reduceIte]
    have huniv : (Finset.univ : Finset m) = {0} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Ideal.mem_bot.mp (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf ▸ a.2))
    rw [huniv, Finset.sum_singleton, Submodule.coe_zero, AddChar.map_zero_eq_one]
  · simp only [hf, ↓reduceIte]
    obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ m, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
        (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx)))
    obtain ⟨r, hr⟩ : ∃ r : T, ψ (r * x) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx_ne ((isNonDegenerateFunctional_iff_forall_mul_eq_zero ψ).mp hψ x hall)
    let χ_m : AddChar m.toAddSubgroup ℂ := χ.compAddMonoidHom m.toAddSubgroup.subtype
    have hχm_ne : χ_m ≠ 0 := by
      rw [AddChar.ne_zero_iff]; refine ⟨⟨r * x, m.mul_mem_left r hx_mem⟩, fun h1 ↦ ?_⟩
      change ζ ^ (ψ (1 * (r * x))).val = 1 at h1; rw [one_mul, hζ.pow_eq_one_iff_dvd] at h1
      exact hr ((ZMod.natCast_zmod_val (ψ (r * x))).symm.trans
        (by rw [Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _), Nat.cast_zero]))
    exact neg_eq_zero.mpr (char_sum_eq_zero_of_ne_zero χ_m hχm_ne)

/-- **Proposition 4.12**: `genRamanujanSum hζ ψ 1 = ringMoebius R`. -/
theorem genRamanujanSum_one {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) :
    genRamanujanSum hζ ψ 1 = (ringMoebius R : ℂ) := by
  classical
  have : IsArtinianRing R := Finite.wellFounded_of_trans_of_irrefl _
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  obtain ⟨k, hk⟩ := exists_nilradical_pow_succ_eq_bot R
  let e := artinianLocalRingEquivPi R hk
  let T : MaximalSpectrum R → Type _ := fun I ↦ R ⧸ I.asIdeal ^ (k + 1)
  have : ∀ I : MaximalSpectrum R, Finite (T I) := fun _ ↦
    Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : ∀ I : MaximalSpectrum R, IsLocalRing (T I) := fun I ↦
    isLocalRing_quotient_maximal_pow_succ I k
  let ψPi : (∀ I : MaximalSpectrum R, T I) →ₗ[ZMod n] ZMod n :=
    { toFun := fun y ↦ ψ (e.symm y), map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c y ↦ by
        have hsmul : e.symm (c • y) = c • e.symm y := e.injective (by
          rw [e.apply_symm_apply]; ext I; change (c • y) I = Ideal.Quotient.mk _ (c • e.symm y)
          rw [Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap,
            Algebra.smul_def, map_mul]
          congr 1; exact (congrFun (e.apply_symm_apply y) I).symm)
        rw [hsmul, map_smul, RingHom.id_apply] }
  have hψPi : IsNonDegenerateFunctional ψPi := by
    rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero] at hψ ⊢; intro y hy
    simpa [e.apply_symm_apply] using congrArg e (hψ (e.symm y) fun r ↦ by
      have h := hy (e r); change ψ (e.symm (e r * y)) = 0 at h
      rwa [map_mul, e.symm_apply_apply] at h)
  have he_ram : genRamanujanSum hζ ψ 1 = genRamanujanSum hζ ψPi 1 := by
    rw [← map_one e]; exact (genRamanujanSum_of_ringEquiv hζ e (fun r ↦ by
      change ψ (e.symm (e r)) = ψ r; rw [e.symm_apply_apply]) 1).symm
  rw [he_ram, genRamanujanSum_one_pi, ringMoebius_of_ringEquiv e, ringMoebius_pi, Int.cast_prod]
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  rw [genRamanujanSum_one_local hζ (isNonDegenerateFunctional_comp_single hψPi I),
    ringMoebius_local]; split_ifs <;> simp

private lemma units_quotient_fiber_card {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (I : Ideal R) [Fintype (R ⧸ I)] [DecidableEq (R ⧸ I)]
    (hΦ : Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom)) :
    (∀ v : (R ⧸ I)ˣ, (Finset.univ.filter (fun u : Rˣ ↦
        Units.map (Ideal.Quotient.mk I).toMonoidHom u = v)).card =
        Fintype.card Rˣ / Fintype.card (R ⧸ I)ˣ) ∧
    Fintype.card (R ⧸ I)ˣ ∣ Fintype.card Rˣ := by
  let Φ : Rˣ →* (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hconst : ∀ v₁ v₂ : (R ⧸ I)ˣ, (Finset.univ.filter (fun u : Rˣ ↦ Φ u = v₁)).card =
        (Finset.univ.filter (fun u : Rˣ ↦ Φ u = v₂)).card := fun v₁ v₂ ↦ by
    obtain ⟨u₁, rfl⟩ := hΦ v₁; obtain ⟨u₂, rfl⟩ := hΦ v₂
    refine Finset.card_bij (i := fun u _ ↦ u₂ * u₁⁻¹ * u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, map_mul, map_inv, (Finset.mem_filter.mp hu).2, mul_assoc, inv_mul_cancel,
          mul_one]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun u hu ↦ ⟨u₁ * u₂⁻¹ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, map_mul, map_inv, (Finset.mem_filter.mp hu).2, mul_assoc, inv_mul_cancel,
          mul_one]⟩, by group⟩)
  have htot : ∀ v : (R ⧸ I)ˣ, Fintype.card Rˣ =
        Fintype.card (R ⧸ I)ˣ * (Finset.univ.filter (fun u : Rˣ ↦ Φ u = v)).card := fun v ↦ by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := Φ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _, Finset.sum_congr rfl fun _ _ ↦
      hconst _ v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact ⟨fun v ↦ by rw [htot v, Nat.mul_div_cancel_left _ Fintype.card_pos], ⟨_, htot 1⟩⟩

/-- For any `g : R`, `ringTotient (R ⧸ (Ideal.span {g}).annihilator)` divides `ringTotient R`. -/
theorem ringTotient_quotient_annihilator_dvd {R : Type*} [CommRing R] [Finite R] (g : R) :
    ringTotient (R ⧸ (Ideal.span {g}).annihilator) ∣ ringTotient R := by
  classical
  have : IsArtinianRing R := Finite.wellFounded_of_trans_of_irrefl _
  let I := (Ideal.span {g}).annihilator
  let : Fintype R := Fintype.ofFinite R; let : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  simp only [ringTotient_def, Nat.card_eq_fintype_card]
  exact (units_quotient_fiber_card I (unitsMap_quotient_surjective I)).2

/-- **Theorem 4.13 (`\label{prop:evaluate_at_g}`, integer-quotient form)**. -/
theorem genRamanujanSum_eq_natDiv_mul_moebius {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) (g : R) :
    genRamanujanSum hζ ψ g =
      ((ringTotient R / ringTotient (R ⧸ (Ideal.span {g}).annihilator) : ℕ) : ℂ) *
        (ringMoebius (R ⧸ (Ideal.span {g}).annihilator) : ℂ) := by
  classical
  have : IsArtinianRing R := Finite.wellFounded_of_trans_of_irrefl _
  let I := (Ideal.span {g}).annihilator
  let : Fintype R := Fintype.ofFinite R; let : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  let Φ : Rˣ →* (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hfiber := (units_quotient_fiber_card I (unitsMap_quotient_surjective I)).1
  rw [genRamanujanSum_eq_sum]
  simp_rw [show ∀ u : Rˣ, ζ ^ (ψ (g * (u : R))).val =
      ζ ^ (quotientFunctional ψ g ((Φ u : (R ⧸ I)ˣ) : R ⧸ I)).val from fun u ↦ by
    change ζ ^ (ψ (g * (u : R))).val = ζ ^ (quotientFunctional ψ g (Ideal.Quotient.mk I u)).val
    rw [quotientFunctional_mk, mul_comm]]
  have hinner : ∀ v : (R ⧸ I)ˣ, (∑ u ∈ Finset.univ.filter (fun u : Rˣ ↦ Φ u = v),
        ζ ^ (quotientFunctional ψ g ((Φ u : (R ⧸ I)ˣ) : R ⧸ I)).val) =
      ((ringTotient R / ringTotient (R ⧸ I) : ℕ) : ℂ) *
        ζ ^ (quotientFunctional ψ g (v : R ⧸ I)).val := fun v ↦ by
    have htot_eq : ((Fintype.card Rˣ / Fintype.card (R ⧸ I)ˣ : ℕ) : ℂ) =
        ((ringTotient R / ringTotient (R ⧸ I) : ℕ) : ℂ) := by
      simp only [ringTotient_def, Nat.card_eq_fintype_card]
    rw [← htot_eq, ← hfiber v, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [← Finset.sum_fiberwise Finset.univ Φ, Finset.sum_congr rfl fun v _ ↦ hinner v,
    ← Finset.mul_sum, ← genRamanujanSum_one hζ (isNonDegenerateFunctional_quotientFunctional hψ g),
    genRamanujanSum_eq_sum]
  simp only [one_mul]; congr!

/-- **Theorem 4.13 (`\label{prop:evaluate_at_g}`, complex-quotient form)**:
`genRamanujanSum hζ ψ g = (φ(R) / φ(R / Ann_R(g))) * μ(R / Ann_R(g))` in `ℂ`. -/
theorem genRamanujanSum_eq_totient_div_mul_moebius {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) (g : R) :
    genRamanujanSum hζ ψ g =
      ((ringTotient R : ℂ) / (ringTotient (R ⧸ (Ideal.span {g}).annihilator) : ℂ)) *
        (ringMoebius (R ⧸ (Ideal.span {g}).annihilator) : ℂ) := by
  let : Finite (R ⧸ (Ideal.span {g}).annihilator) :=
    Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  rw [genRamanujanSum_eq_natDiv_mul_moebius hζ hψ g]; congr 1
  rw [Nat.cast_div (ringTotient_quotient_annihilator_dvd g)
    (Nat.cast_ne_zero.mpr (ringTotient_pos _).ne')]

/-- **Lemma 4.14 (Ring isomorphism)**:
`R ⧸ (Ideal.span {g * x}).annihilator ≃+* R' ⧸ (Ideal.span {g'}).annihilator`. -/
noncomputable def quotientAnnihilatorMulEquiv {R : Type*} [CommRing R] (g x : R) :
    R ⧸ (Ideal.span {g * x}).annihilator ≃+* (R ⧸ (Ideal.span {x}).annihilator) ⧸
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {x}).annihilator g}).annihilator :=
  let Ix := (Ideal.span {x}).annihilator
  let Ig' := (Ideal.span {Ideal.Quotient.mk Ix g}).annihilator
  have hker : RingHom.ker ((Ideal.Quotient.mk Ig').comp (Ideal.Quotient.mk Ix)) =
      (Ideal.span {g * x}).annihilator := by
    ext r; rw [RingHom.mem_ker, mem_annihilator_span_singleton_iff]
    change Ideal.Quotient.mk Ig' (Ideal.Quotient.mk Ix r) = 0 ↔ r * (g * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_annihilator_span_singleton_iff, mul_comm, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, mem_annihilator_span_singleton_iff, ← mul_assoc, mul_comm g r,
      mul_assoc]
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))

/-- **Lemma 4.14 (Ramanujan sum formula)**: evaluation of
`genRamanujanSum hζ (quotientFunctional ψ x) (Ideal.Quotient.mk _ g)`. -/
theorem genRamanujanSum_quotientFunctional_eq {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) (g x : R) :
    let : Finite (R ⧸ (Ideal.span {x}).annihilator) :=
      Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    genRamanujanSum hζ (quotientFunctional ψ x)
        (Ideal.Quotient.mk (Ideal.span {x}).annihilator g) =
      ((ringTotient (R ⧸ (Ideal.span {x}).annihilator) : ℂ) /
        (ringTotient (R ⧸ (Ideal.span {g * x}).annihilator) : ℂ)) *
        (ringMoebius (R ⧸ (Ideal.span {g * x}).annihilator) : ℂ) := by
  let : Finite (R ⧸ (Ideal.span {x}).annihilator) :=
    Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  dsimp only; let e := quotientAnnihilatorMulEquiv g x
  rw [genRamanujanSum_eq_totient_div_mul_moebius hζ
    (isNonDegenerateFunctional_quotientFunctional hψ x),
    ringTotient_of_ringEquiv e, ringMoebius_of_ringEquiv e]

end EvaluateRamanujanSum

/-! ### 5. Explicit Spectrum of Gcd-Graphs (Theorem 4.15, Corollary 4.16) -/

section Spectrum

/-- The `g`-th eigenvalue `λ_g` of `gcdGraphOfIdeals D` with generators `x : D → R`
(Theorem 4.15). -/
noncomputable def gcdGraphEigenvalue {R : Type*} [CommRing R]
    (D : Finset (Ideal R)) (x : D → R) (g : R) : ℂ :=
  ∑ I : D, ((ringTotient (R ⧸ (Ideal.span {x I}).annihilator) : ℂ) /
      (ringTotient (R ⧸ (Ideal.span {g * x I}).annihilator) : ℂ)) *
      (ringMoebius (R ⧸ (Ideal.span {g * x I}).annihilator) : ℂ)

/-- Expression of `gcdGraphEigenvalue D x g` as a sum of generalized Ramanujan sums
(Theorem 4.15). -/
theorem gcdGraphEigenvalue_eq_sum_genRamanujanSum {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ)
    (D : Finset (Ideal R)) (x : D → R) (g : R) :
    let : ∀ y : R, Finite (R ⧸ (Ideal.span {y}).annihilator) := fun _ ↦
      Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    gcdGraphEigenvalue D x g = ∑ I : D, genRamanujanSum hζ (quotientFunctional ψ (x I))
        (Ideal.Quotient.mk (Ideal.span {x I}).annihilator g) :=
  Finset.sum_congr rfl fun I _ ↦ (genRamanujanSum_quotientFunctional_eq hζ hψ g (x I)).symm

/-- Every additive character `addCharOfFunctional hζ ψ g` is an eigenvector of
`(gcdGraphOfIdeals D).adjMatrix ℂ` with eigenvalue `gcdGraphEigenvalue D x g` (Theorem 4.15). -/
theorem adjMatrix_mulVec_addChar {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Fintype R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ)
    {D : Finset (Ideal R)} (hD : ∀ I ∈ D, I ≠ ⊥) (x : D → R) (hx : ∀ I : D, I.1 = Ideal.span {x I})
    [DecidableRel (gcdGraphOfIdeals D).Adj] (g : R) :
    ((gcdGraphOfIdeals D).adjMatrix ℂ).mulVec (fun t : R ↦ addCharOfFunctional hζ ψ g t) =
      gcdGraphEigenvalue D x g • (fun t : R ↦ addCharOfFunctional hζ ψ g t) := by
  classical
  have : IsArtinianRing R := Finite.wellFounded_of_trans_of_irrefl _
  let : ∀ y : R, Finite (R ⧸ (Ideal.span {y}).annihilator) := fun _ ↦
    Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  ext t; simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
    smul_eq_mul, boole_mul]
  let eAdj : {y : R // y ∈ Finset.univ.filter (fun y : R ↦ (gcdGraphOfIdeals D).Adj t y)} ≃
      gcdGeneratingSet D :=
    { toFun := fun y ↦ ⟨y.1 - t, by
        have hy := (Finset.mem_filter.mp y.2).2
        rw [gcdGraphOfIdeals_adj hD, ← mem_gcdGeneratingSet] at hy
        simpa [neg_sub] using (isGcdGeneratingSet_gcdGeneratingSet hD).symm (t - y.1) hy⟩
      invFun := fun s ↦ ⟨t + s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [gcdGraphOfIdeals_adj hD, ← mem_gcdGeneratingSet]
        simpa [sub_add_cancel_left] using (isGcdGeneratingSet_gcdGeneratingSet hD).symm s.1 s.2⟩⟩
      left_inv := fun y ↦ Subtype.ext (add_sub_cancel t y.1)
      right_inv := fun s ↦ Subtype.ext (add_sub_cancel_left t s.1) }
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort, Fintype.sum_equiv eAdj _
    (fun s : gcdGeneratingSet D ↦ addCharOfFunctional hζ ψ g s.1 * addCharOfFunctional hζ ψ g t)
    (fun y ↦ by
      change addCharOfFunctional hζ ψ g y.1 =
        addCharOfFunctional hζ ψ g (y.1 - t) * addCharOfFunctional hζ ψ g t
      rw [← AddChar.map_add_eq_mul, sub_add_cancel]), ← Finset.sum_mul]
  congr 1; rw [gcdGraphEigenvalue_eq_sum_genRamanujanSum hζ hψ,
    Fintype.sum_equiv (gcdGeneratingSetEquiv D x hx).symm
      (fun s ↦ addCharOfFunctional hζ ψ g s.1)
      (fun p ↦ addCharOfFunctional hζ ψ g (gcdGeneratingSetEquiv D x hx p).1)
      (fun p ↦ by simp), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let eAnn := Ideal.quotEquivOfEq (congrArg Submodule.annihilator (hx I))
  rw [genRamanujanSum_eq_sum]
  refine Fintype.sum_equiv (Units.mapEquiv eAnn.toMulEquiv).toEquiv _ _ fun u ↦ ?_
  let u' : (R ⧸ (Ideal.span {x I}).annihilator)ˣ := Units.mapEquiv eAnn.toMulEquiv u
  obtain ⟨u_hat, hu_hat⟩ := unitsMap_quotient_surjective (Ideal.span {x I}).annihilator u'
  have hu_mk : Ideal.Quotient.mk (Ideal.span {x I}).annihilator (u_hat : R) =
      (u' : R ⧸ (Ideal.span {x I}).annihilator) := congrArg Units.val hu_hat
  have hval_eq : (gcdGeneratingSetEquiv D x hx ⟨I, u⟩).1 = (u_hat : R) * x I :=
    unitsQuotientAnnihilatorEquiv_apply_eq (x I) u' u_hat hu_mk
  change addCharOfFunctional hζ ψ g (gcdGeneratingSetEquiv D x hx ⟨I, u⟩).1 =
    ζ ^ (quotientFunctional ψ (x I) (Ideal.Quotient.mk _ g * (u' : R ⧸ _))).val
  rw [addCharOfFunctional_apply, hval_eq, ← hu_mk, ← map_mul, quotientFunctional_mk, mul_assoc]

private theorem linearIndependent_addCharOfFunctional {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) :
    LinearIndependent ℂ (fun g : R ↦ (fun t : R ↦ addCharOfFunctional hζ ψ g t)) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  rw [Fintype.linearIndependent_iff]; intro c hc g₀
  have horth : (∑ t : R, (∑ g : R, c g • (fun t' : R ↦ addCharOfFunctional hζ ψ g t')) t *
      addCharOfFunctional hζ ψ (-g₀) t) = c g₀ * (Fintype.card R : ℂ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ g : R,
        (∑ t : R, c g * addCharOfFunctional hζ ψ g t * addCharOfFunctional hζ ψ (-g₀) t) =
          c g * (if g = g₀ then (Fintype.card R : ℂ) else 0) := fun g ↦ by
      simp_rw [mul_assoc, ← AddChar.add_apply, ← map_add, ← sub_eq_add_neg, ← Finset.mul_sum]
      congr 1; by_cases hgg : g = g₀
      · subst hgg; simp
      · simp only [hgg, ↓reduceIte]
        exact char_sum_eq_zero_of_ne_zero _ fun h0 ↦ hgg (sub_eq_zero.mp
          ((bijective_addCharOfFunctional hζ hψ).1
            (h0.trans (addCharOfFunctional hζ ψ).map_zero.symm)))
    simp_rw [hinner]; simp
  rw [hc] at horth; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at horth
  exact (mul_eq_zero.mp horth.symm).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **Theorem 4.15 (`\label{thm:main}`, characteristic polynomial)**: factorization of
`((gcdGraphOfIdeals D).adjMatrix ℂ).charpoly`. -/
theorem charpoly_adjMatrix_gcdGraphOfIdeals {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ)
    {D : Finset (Ideal R)} (hD : ∀ I ∈ D, I ≠ ⊥) (x : D → R) (hx : ∀ I : D, I.1 = Ideal.span {x I})
    [DecidableRel (gcdGraphOfIdeals D).Adj] :
    ((gcdGraphOfIdeals D).adjMatrix ℂ).charpoly =
      ∏ g : R, (Polynomial.X - Polynomial.C (gcdGraphEigenvalue D x g)) := by
  let b : Module.Basis R ℂ (R → ℂ) := basisOfLinearIndependentOfCardEqFinrank'
      (fun g : R ↦ fun t : R ↦ addCharOfFunctional hζ ψ g t)
      (linearIndependent_addCharOfFunctional hζ hψ) (Module.finrank_fintype_fun_eq_card ℂ).symm
  let f : Module.End ℂ (R → ℂ) := Matrix.toLin' ((gcdGraphOfIdeals D).adjMatrix ℂ)
  have hmat : LinearMap.toMatrix b b f = Matrix.diagonal (gcdGraphEigenvalue D x) := by
    ext g₁ g₂; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hbg₂ : b g₂ = fun t : R ↦ addCharOfFunctional hζ ψ g₂ t := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [Matrix.toLin'_apply, hbg₂, adjMatrix_mulVec_addChar hζ hψ hD x hx g₂, ← hbg₂, map_smul,
      Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases h12 : g₁ = g₂
    · subst h12; simp
    · simp [h12]
  rw [← Matrix.charpoly_toLin' ((gcdGraphOfIdeals D).adjMatrix ℂ),
    ← LinearMap.charpoly_toMatrix f b, hmat, Matrix.charpoly_diagonal]

/-- **Theorem 4.15 (`\label{thm:main}`, spectrum multiset)**: multiset of roots of `charpoly`. -/
theorem eigenvalues_adjMatrix_gcdGraphOfIdeals {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ)
    {D : Finset (Ideal R)} (hD : ∀ I ∈ D, I ≠ ⊥) (x : D → R) (hx : ∀ I : D, I.1 = Ideal.span {x I})
    [DecidableRel (gcdGraphOfIdeals D).Adj] :
    ((gcdGraphOfIdeals D).adjMatrix ℂ).charpoly.roots =
      Finset.univ.val.map (gcdGraphEigenvalue D x) := by
  classical
  rw [charpoly_adjMatrix_gcdGraphOfIdeals hζ hψ hD x hx, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _

/-- Every eigenvalue `gcdGraphEigenvalue D x g` of a gcd-graph is an integer. -/
theorem gcdGraphEigenvalue_mem_range_intCast {R : Type*} [CommRing R] [Finite R]
    (D : Finset (Ideal R)) (x : D → R) (g : R) :
    ∃ m : ℤ, gcdGraphEigenvalue D x g = (m : ℂ) := by
  have hterm : ∀ I : D, ∃ m : ℤ, ((ringTotient (R ⧸ (Ideal.span {x I}).annihilator) : ℂ) /
        (ringTotient (R ⧸ (Ideal.span {g * x I}).annihilator) : ℂ)) *
        (ringMoebius (R ⧸ (Ideal.span {g * x I}).annihilator) : ℂ) = (m : ℂ) := fun I ↦ by
    let R' := R ⧸ (Ideal.span {x I}).annihilator
    let g' : R' := Ideal.Quotient.mk (Ideal.span {x I}).annihilator g
    let : Finite R' := Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    let : Finite (R ⧸ (Ideal.span {g * x I}).annihilator) :=
      Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hdvd : ringTotient (R ⧸ (Ideal.span {g * x I}).annihilator) ∣ ringTotient R' :=
      ringTotient_of_ringEquiv (quotientAnnihilatorMulEquiv g (x I)) ▸
        ringTotient_quotient_annihilator_dvd g'
    refine ⟨((ringTotient R' / ringTotient (R ⧸ (Ideal.span {g * x I}).annihilator) : ℕ) : ℤ) *
      ringMoebius (R ⧸ (Ideal.span {g * x I}).annihilator), ?_⟩
    rw [Int.cast_mul, Int.cast_natCast,
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (ringTotient_pos _).ne')]
  choose m hm using hterm
  exact ⟨∑ I : D, m I, by unfold gcdGraphEigenvalue; simp_rw [hm, Int.cast_sum]⟩

/-- **Corollary 4.16**: if `g' = (u : R) * g` for `u : Rˣ`, then
`gcdGraphEigenvalue D x g' = gcdGraphEigenvalue D x g`. -/
theorem gcdGraphEigenvalue_units_mul {R : Type*} [CommRing R]
    (D : Finset (Ideal R)) (x : D → R) {g g' : R} (u : Rˣ) (hg : g' = (u : R) * g) :
    gcdGraphEigenvalue D x g' = gcdGraphEigenvalue D x g := by
  unfold gcdGraphEigenvalue; refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hspan : Ideal.span {g' * x I} = Ideal.span {g * x I} := by
    rw [hg, mul_assoc]; exact Ideal.span_singleton_mul_left_unit u.isUnit (g * x I)
  let e := Ideal.quotEquivOfEq (congrArg Submodule.annihilator hspan)
  rw [ringTotient_of_ringEquiv e, ringMoebius_of_ringEquiv e]

end Spectrum

/-! ### 6. Concrete Witness on `ZMod 6` -/

section ConcreteWitness

private noncomputable def zmod6QuotAnn2Equiv :
    (ZMod 6 ⧸ (Ideal.span {(2 : ZMod 6)}).annihilator) ≃+* ZMod 3 :=
  let π : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  have hker : RingHom.ker π = (Ideal.span {(2 : ZMod 6)}).annihilator := by
    ext a; rw [RingHom.mem_ker, mem_annihilator_span_singleton_iff]; revert a; decide
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective fun y ↦ by
    fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])

/-- Concrete verification of Theorem 4.15 and Corollary 4.16 on `ZMod 6` with
`D = {Ideal.span {(2 : ZMod 6)}}`. -/
theorem witness_gcdGraphEigenvalue_zmod6 :
    let D : Finset (Ideal (ZMod 6)) := {Ideal.span {(2 : ZMod 6)}}
    let x : D → ZMod 6 := fun _ ↦ 2
    gcdGraphEigenvalue D x 0 = 2 ∧ gcdGraphEigenvalue D x 1 = -1 ∧
      gcdGraphEigenvalue D x 2 = -1 ∧ gcdGraphEigenvalue D x 3 = 2 ∧
      gcdGraphEigenvalue D x 4 = -1 ∧ gcdGraphEigenvalue D x 5 = -1 := by
  classical
  intro D x
  let I0 : D := ⟨Ideal.span {(2 : ZMod 6)}, Finset.mem_singleton_self _⟩
  have htot2 : ringTotient (ZMod 6 ⧸ (Ideal.span {(2 : ZMod 6)}).annihilator) = 2 := by
    rw [ringTotient_of_ringEquiv zmod6QuotAnn2Equiv, ringTotient_zmod]; decide
  have hmoeb2 : ringMoebius (ZMod 6 ⧸ (Ideal.span {(2 : ZMod 6)}).annihilator) = -1 := by
    rw [ringMoebius_of_ringEquiv zmod6QuotAnn2Equiv, ringMoebius_local]
    simp [Field.toIsField (ZMod 3)]
  have hsub0 : Subsingleton (ZMod 6 ⧸ (Ideal.span {(0 : ZMod 6)}).annihilator) := ⟨fun a b ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq.mpr (by rw [mem_annihilator_span_singleton_iff, mul_zero])⟩
  have hspan4 : Ideal.span {(4 : ZMod 6)} = Ideal.span {(2 : ZMod 6)} := by
    let u5 : (ZMod 6)ˣ := Units.mkOfMulEqOne 5 5 (by decide)
    exact (show (4 : ZMod 6) = (u5 : ZMod 6) * 2 by decide) ▸
      Ideal.span_singleton_mul_left_unit u5.isUnit 2
  have heval : ∀ g : ZMod 6, gcdGraphEigenvalue D x g =
      ((2 : ℂ) / (ringTotient (ZMod 6 ⧸ (Ideal.span {g * 2}).annihilator) : ℂ)) *
        (ringMoebius (ZMod 6 ⧸ (Ideal.span {g * 2}).annihilator) : ℂ) := fun g ↦ by
    have huniv : (Finset.univ : Finset D) = {I0} := by
      ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp I.2)
    simp only [gcdGraphEigenvalue, huniv, Finset.sum_singleton, x, I0, htot2, Nat.cast_ofNat]
  have h03 : ∀ g : ZMod 6, g * 2 = 0 → gcdGraphEigenvalue D x g = 2 := fun g hg ↦ by
    rw [heval, hg, ringTotient_def, Nat.card_unique, ringMoebius_of_subsingleton]; norm_num
  have h1245 : ∀ g : ZMod 6, g * 2 = 2 ∨ g * 2 = 4 → gcdGraphEigenvalue D x g = -1 := by
    rintro g (hg | hg) <;> rw [heval, hg]
    · rw [htot2, hmoeb2]; norm_num
    · rw [hspan4, htot2, hmoeb2]; norm_num
  exact ⟨h03 0 (by decide), h1245 1 (Or.inl (by decide)), h1245 2 (Or.inr (by decide)),
    h03 3 (by decide), h1245 4 (Or.inl (by decide)), h1245 5 (Or.inr (by decide))⟩

end ConcreteWitness

end Papers.arxiv_2503_04086
