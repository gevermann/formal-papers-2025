module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Herrera, Sebastián Higuera, Andrés
   Rubiano, "On the annihilator condition for skew PBW extensions", arXiv:2509.09220v2,
   https://arxiv.org/abs/2509.09220v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.SkewPBW.Annihilator

/-!
# Section 2: Definitions, Elementary Properties, and Annihilator Classes

Transparent 1-to-1 formalization of Section 2 (`\label{Definitions}`, `main.tex:208–337`) and
Definition 3.1 (`main.tex:346–351`) of Herrera, Higuera, and Rubiano, *On the annihilator
condition for skew PBW extensions* (`arXiv:2509.09220v2`), together with the ring-theoretic
annihilator classes appearing in Section 3, under standard Lean axioms.

## Main declarations

* Definition 2.1 (`\label{gpbwextension}`, `main.tex:210–239`): `SPBWExtension`, `spbw_sigma`,
  `spbw_delta`, `spbw_sigma_injective`, `spbw_delta_mul`, `spbw_var_mul_toRingHom`,
  `spbw_sigma_delta_unique`, `spbwMonomialBasis`, `spbwCommCoeff`.
* Definition 2.2 (`\label{quasicommutative}`, `main.tex:241–254`): `IsQuasiCommutativeSPBW`,
  `isQuasiCommutativeSPBW_iff`, `IsBijectiveSPBW`, `isBijectiveSPBW_iff`,
  `IsDerivationTypeSPBW`, `IsEndomorphismTypeSPBW`.
* Remark 2.3 (`\label{definitioncoefficients}`, `main.tex:256–272`): `spbwSigmaPow`,
  `spbwDeltaPow`, `spbwTotalDeg`, `spbwGrLexOrder`, `spbwLm`, `spbwLc`, `spbwLt`, `spbwExp`,
  `spbwDeg`, `spbwGrLexExp`, `spbwGrLexLm`, `spbwGrLexLc`, `spbwGrLexLt`.
* Proposition 2.4 (`\label{coefficientes}`, `main.tex:274–284`): `proposition_2_4_scalar`,
  `proposition_2_4_scalar_left_inv`, `proposition_2_4_monomial`, `spbwOfNormalForm`.
* Proposition 2.5 (`\label{Reyes2015Proposition2.9}`, `main.tex:286–306`):
  `proposition_2_5_part1`, `proposition_2_5_part2`.
* Definition 2.6 (`\label{Definition3.52008}`, `main.tex:308–314`): `IsSigmaRigidSPBW`,
  `IsSigmaCompatibleSPBW`, `IsDeltaCompatibleSPBW`, `IsSigmaDeltaCompatibleSPBW`.
* Proposition 2.7 (`\label{colosss}`, `main.tex:318–330`): `proposition_2_7_part1_right`,
  `proposition_2_7_part1_left`, `proposition_2_7_part2`, `proposition_2_7_part3_sigma_delta`,
  `proposition_2_7_part3_delta_sigma`, `isSigmaDeltaCompatible_of_isSigmaRigid`,
  `isSigmaRigid_iff_isSigmaDeltaCompatible_of_isReduced`, `isReduced_of_isSigmaRigid`,
  `isReduced_of_isSigmaDeltaCompatible_of_isReduced`.
* Definition 3.1 (`main.tex:346–351`) & Ring Annihilator Classes: `IsSA1SPBW`, `HasRightAC`,
  `HasLeftAC`, `IsBaerRing`, `IsRightPPRing`, `IsLeftPPRing`, `IsRightPQBaerRing`,
  `IsLeftPQBaerRing`, `IsAbelianRing`, `IsNIRing`.
-/

public section

namespace Papers.arxiv_2509_09220

open Ring SkewPBWExtension

universe u v

/-! ### Definition 2.1 (`\label{gpbwextension}`, `main.tex:210–239`) -/

/-- **Definition 2.1 (`\label{gpbwextension}`, `main.tex:210–235`)**: skew PBW extension
`σ(R)⟨x₁, …, xₙ⟩` of a unital associative ring `R`. -/
abbrev SPBWExtension := SkewPBWExtension

/-- Canonical injective endomorphism `σᵢ : R →+* R` associated with indeterminate `xᵢ`
(`main.tex:239`). -/
noncomputable abbrev spbw_sigma := @SkewPBWExtension.sigma

/-- Canonical `σᵢ`-derivation `δᵢ : R →+ R` associated with indeterminate `xᵢ` (`main.tex:239`). -/
noncomputable abbrev spbw_delta := @SkewPBWExtension.delta

/-- Each structure endomorphism `σᵢ` of an SPBW extension is injective (`main.tex:239`). -/
theorem spbw_sigma_injective {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (i : Fin n) : Function.Injective (E.sigma i) :=
  E.sigma_injective i

/-- Each `δᵢ` satisfies the `σᵢ`-Leibniz rule `δᵢ(r * s) = σᵢ(r) * δᵢ(s) + δᵢ(r) * s`
(`main.tex:239`). -/
theorem spbw_delta_mul {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (i : Fin n) (r s : R) :
    E.delta i (r * s) = E.sigma i r * E.delta i s + E.delta i r * s :=
  E.delta_mul i r s

/-- Skew commutation identity `xᵢ r = σᵢ(r) xᵢ + δᵢ(r)` (`main.tex:239`). -/
theorem spbw_var_mul_toRingHom {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (i : Fin n) (r : R) :
    E.var i * E.toRingHom r = E.toRingHom (E.sigma i r) * E.var i + E.toRingHom (E.delta i r) :=
  E.var_mul_toRingHom i r

/-- Uniqueness of the pair `(σᵢ, δᵢ)` governing `xᵢ r = σᵢ(r) xᵢ + δᵢ(r)` (`main.tex:237–239`). -/
theorem spbw_sigma_delta_unique {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (i : Fin n) (σ' : R →+* R) (δ' : R → R)
    (h : ∀ r : R, E.var i * E.toRingHom r = E.toRingHom (σ' r) * E.var i + E.toRingHom (δ' r)) :
    σ' = E.sigma i ∧ ∀ r : R, δ' r = E.delta i r :=
  E.sigma_delta_unique i σ' δ' h

/-- **Definition 2.1 (`\label{gpbwextension}`, `main.tex:210–239`)**: free left `R`-module basis of
standard ordered monomials `Mon(A)`. -/
noncomputable abbrev spbwMonomialBasis := @SkewPBWExtension.monomialBasis

/-- **Definition 2.1(iv) (`\label{gpbwextension}`, `main.tex:225–237`)**: unique commutation
coefficient `d_{i,j} ∈ R` (`i < j`, equal to `1` for `j ≤ i`) satisfying
`x_j x_i - d_{i,j} x_i x_j ∈ R + Rx_1 + ⋯ + Rx_n`. -/
noncomputable abbrev spbwCommCoeff := @SkewPBWExtension.commCoeff

/-! ### Definition 2.2 (`\label{quasicommutative}`, `main.tex:241–254`) -/

/-- **Definition 2.2(i) (`\label{quasicommutative}`, `main.tex:244–250`)**: quasi-commutative SPBW
extension. -/
abbrev IsQuasiCommutativeSPBW := @SkewPBWExtension.IsQuasiCommutative

/-- Characterization of quasi-commutativity in terms of vanishing derivations `δᵢ = 0` and
monomial variable commutation (`main.tex:244–250`). -/
theorem isQuasiCommutativeSPBW_iff {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) :
    E.IsQuasiCommutative ↔
      (∀ i : Fin n, E.delta i = 0) ∧
      (∀ i j : Fin n,
        ∃ d : R, d ≠ 0 ∧ E.var j * E.var i = E.toRingHom d * (E.var i * E.var j)) :=
  E.isQuasiCommutative_iff_delta_eq_zero_and

/-- **Definition 2.2(ii) (`\label{quasicommutative}`, `main.tex:251`)**: bijective SPBW
extension. -/
abbrev IsBijectiveSPBW := @SkewPBWExtension.IsBijective

/-- Characterization of bijective SPBW extensions: each `σᵢ` is bijective and each `d_{i,j}`
(`i < j`) is invertible (`main.tex:251`). -/
theorem isBijectiveSPBW_iff {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) :
    E.IsBijective ↔
      (∀ i : Fin n, Function.Bijective (E.sigma i)) ∧
        (∀ i j : Fin n, i < j → IsUnit (E.commCoeff i j)) :=
  E.isBijective_iff

/-- **Definition 2.2(iii) (`\label{quasicommutative}`, `main.tex:252`)**: SPBW extension of
derivation type (`σᵢ = id_R` for all `i`). -/
abbrev IsDerivationTypeSPBW := @SkewPBWExtension.IsDerivationType

/-- **Definition 2.2(iii) (`\label{quasicommutative}`, `main.tex:252`)**: SPBW extension of
endomorphism type (`δᵢ = 0` for all `i`). -/
abbrev IsEndomorphismTypeSPBW := @SkewPBWExtension.IsEndomorphismType

/-! ### Remark 2.3 (`\label{definitioncoefficients}`, `main.tex:256–272`) -/

/-- **Remark 2.3(1) (`main.tex:260`)**: multi-index composition `σ^α = σ₁^{α₁} ∘ ⋯ ∘ σₙ^{αₙ}`. -/
noncomputable abbrev spbwSigmaPow := @SkewPBWExtension.sigmaPow

/-- **Remark 2.3(1) (`main.tex:260`)**: multi-index composition `δ^α = δ₁^{α₁} ∘ ⋯ ∘ δₙ^{αₙ}`. -/
noncomputable abbrev spbwDeltaPow := @SkewPBWExtension.deltaPow

/-- **Remark 2.3(1) (`main.tex:261`)**: total degree `|α| = α₁ + ⋯ + αₙ` of a multi-index. -/
abbrev spbwTotalDeg := @SkewPBWExtension.totalDeg

/-- **Remark 2.3(2) (`main.tex:265`)**: graded lexicographic total order on multi-indices. -/
noncomputable abbrev spbwGrLexOrder := SkewPBWExtension.grLexLinearOrder

/-- **Remark 2.3(2) (`main.tex:266`)**: leading monomial `lm(f)` (for `f ≠ 0`; `1` at `0`). -/
noncomputable abbrev spbwLm := @SkewPBWExtension.lm

/-- **Remark 2.3(2) (`main.tex:267`)**: leading coefficient `lc(f)`. -/
noncomputable abbrev spbwLc := @SkewPBWExtension.lc

/-- **Remark 2.3(2) (`main.tex:268`)**: leading term `lt(f)`. -/
noncomputable abbrev spbwLt := @SkewPBWExtension.lt

/-- **Remark 2.3(2) (`main.tex:268`)**: leading exponent `exp(f)`. -/
noncomputable abbrev spbwExp := @SkewPBWExtension.exp

/-- **Remark 2.3(2) (`main.tex:268`)**: total degree `deg(f)`. -/
noncomputable abbrev spbwDeg := @SkewPBWExtension.degree

/-- **Remark 2.3(2) (`main.tex:268`)**: graded-lexicographic leading exponent `exp(f)`. -/
noncomputable abbrev spbwGrLexExp := @SkewPBWExtension.grLexExp

/-- **Remark 2.3(2) (`main.tex:266`)**: graded-lexicographic leading monomial `lm(f)` (for `f ≠ 0`;
`1` at `0`). -/
noncomputable abbrev spbwGrLexLm := @SkewPBWExtension.grLexLm

/-- **Remark 2.3(2) (`main.tex:267`)**: graded-lexicographic leading coefficient `lc(f)`. -/
noncomputable abbrev spbwGrLexLc := @SkewPBWExtension.grLexLc

/-- **Remark 2.3(2) (`main.tex:268`)**: graded-lexicographic leading term `lt(f)`. -/
noncomputable abbrev spbwGrLexLt := @SkewPBWExtension.grLexLt

/-! ### Proposition 2.4 (`\label{coefficientes}`, `main.tex:274–284`) -/

/-- **Proposition 2.4(1) (`\label{coefficientes}`, `main.tex:277–278`)**: unique normal-form
decomposition `x^α r = σ^α(r) x^α + p_{α,r}` with `p_{α,r} = 0` or `deg(p_{α,r}) < |α|`. -/
theorem proposition_2_4_scalar {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    ∃! cp : R × A, E.monomial α * E.toRingHom r = E.toRingHom cp.1 * E.monomial α + cp.2 ∧
      (cp.2 = 0 ∨ E.degree cp.2 < totalDeg α) :=
  E.existsUnique_monomial_mul_toRingHom α r

/-- **Proposition 2.4(1) (`\label{coefficientes}`, `main.tex:278–279`)**: if `r` is left
invertible in `R`, then `σ^α(r)` is also left invertible in `R`. -/
theorem proposition_2_4_scalar_left_inv {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (α : Fin n → ℕ) {r : R} (hr : ∃ r' : R, r' * r = 1) :
    ∃ s' : R, s' * E.sigmaPow α r = 1 :=
  let ⟨r', hr'⟩ := hr
  ⟨E.sigmaPow α r', by rw [← map_mul, hr', map_one]⟩

/-- **Proposition 2.4(2) (`\label{coefficientes}`, `main.tex:281–283`)**: unique normal-form
decomposition `x^α x^β = c_{α,β} x^{α+β} + p_{α,β}` with `c_{α,β}` left invertible and
`p_{α,β} = 0` or `deg(p_{α,β}) < |α + β|`. -/
theorem proposition_2_4_monomial {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (α β : Fin n → ℕ) :
    (∃! cp : R × A, E.monomial α * E.monomial β = E.toRingHom cp.1 * E.monomial (α + β) + cp.2 ∧
      (cp.2 = 0 ∨ E.degree cp.2 < totalDeg (α + β))) ∧
      (∃ c' : R, c' * E.monomialMulLeadCoeff α β = 1) :=
  ⟨E.existsUnique_monomial_mul_monomial α β, E.exists_left_inv_monomialMulLeadCoeff α β⟩

/-- **Proposition 2.4 (`\label{coefficientes}`, `main.tex:274–284`, converse)**: Gallego–Lezama
construction of an SPBW extension from a free left monomial basis and normal-form relations. -/
noncomputable def spbwOfNormalForm := @SkewPBWExtension.ofNormalForm

/-! ### Proposition 2.5 (`\label{Reyes2015Proposition2.9}`, `main.tex:286–306`) -/

/-- **Proposition 2.5(1) (`\label{Reyes2015Proposition2.9}`, `main.tex:288–295`)**: explicit
expansion of `x^α r` in terms of `σ` and `δ`. -/
theorem proposition_2_5_part1 {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    E.monomial α * E.toRingHom r =
      (∑ k : Fin n, E.monomialPrefix α k.val *
        E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r) *
          E.monomialSuffix α (k.val + 1)) +
        E.toRingHom (E.sigmaPow α r) * E.monomial α :=
  E.monomial_mul_toRingHom_eq α r

/-- **Proposition 2.5(2) (`\label{Reyes2015Proposition2.9}`, `main.tex:297–304`)**: explicit
expansion of a monomial product `a x^α b x^β`. -/
theorem proposition_2_5_part2 {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) (a : R) (α : Fin n → ℕ) (b : R) (β : Fin n → ℕ) :
    E.toRingHom a * E.monomial α * E.toRingHom b * E.monomial β =
      E.toRingHom (a * E.sigmaPow α b) * (E.monomial α * E.monomial β) +
        ∑ k : Fin n, E.toRingHom a * E.monomialPrefix α k.val *
          E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) b) *
          E.monomialSuffix α (k.val + 1) * E.monomial β :=
  E.mul_monomial_mul_toRingHom_mul_monomial_eq a α b β

/-! ### Definition 2.6 (`\label{Definition3.52008}`, `main.tex:308–314`) -/

/-- `Σ`-rigidity (`main.tex:308–310`): `a * σ^α(a) = 0 → a = 0` for all `a ∈ R`, `α ∈ ℕⁿ`. -/
abbrev IsSigmaRigidSPBW := @SkewPBWExtension.IsSigmaRigid

/-- **Definition 2.6 (`\label{Definition3.52008}`, `main.tex:312–313`)**: `Σ`-compatibility
(`a * σ^α(b) = 0 ↔ a * b = 0`). -/
abbrev IsSigmaCompatibleSPBW := @SkewPBWExtension.IsSigmaCompatible

/-- **Definition 2.6 (`\label{Definition3.52008}`, `main.tex:313`)**: `Δ`-compatibility
(`a * b = 0 → a * δ^β(b) = 0`). -/
abbrev IsDeltaCompatibleSPBW := @SkewPBWExtension.IsDeltaCompatible

/-- **Definition 2.6 (`\label{Definition3.52008}`, `main.tex:313–314`)**: `(Σ, Δ)`-compatibility.
-/
abbrev IsSigmaDeltaCompatibleSPBW := @SkewPBWExtension.IsSigmaDeltaCompatible

/-! ### Proposition 2.7 (`\label{colosss}`, `main.tex:318–328`) -/

/-- **Proposition 2.7(1) (`\label{colosss}`, `main.tex:322`, right)**: if `R` is `(Σ, Δ)`-compatible
and `a * b = 0`, then `a * σ^θ(b) = 0`. -/
theorem proposition_2_7_part1_right {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0)
    (α : Fin n → ℕ) : a * E.sigmaPow α b = 0 :=
  hE.mul_sigmaPow_eq_zero hab α

/-- **Proposition 2.7(1) (`\label{colosss}`, `main.tex:322`, left)**: if `R` is `(Σ, Δ)`-compatible
and `a * b = 0`, then `σ^θ(a) * b = 0`. -/
theorem proposition_2_7_part1_left {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0)
    (α : Fin n → ℕ) : E.sigmaPow α a * b = 0 :=
  hE.sigmaPow_mul_eq_zero hab α

/-- **Proposition 2.7(2) (`\label{colosss}`, `main.tex:324`)**: if `R` is `(Σ, Δ)`-compatible and
`σ^β(a) * b = 0`, then `a * b = 0`. -/
theorem proposition_2_7_part2 {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {a b : R} {α : Fin n → ℕ}
    (h : E.sigmaPow α a * b = 0) : a * b = 0 :=
  hE.mul_eq_zero_of_sigmaPow_mul_eq_zero h

/-- **Proposition 2.7(3) (`\label{colosss}`, `main.tex:326`, first)**: if `R` is
`(Σ, Δ)`-compatible and `a * b = 0`, then `σ^θ(a) * δ^β(b) = 0`. -/
theorem proposition_2_7_part3_sigma_delta {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0)
    (α β : Fin n → ℕ) : E.sigmaPow α a * E.deltaPow β b = 0 :=
  hE.sigmaPow_mul_deltaPow_eq_zero hab α β

/-- **Proposition 2.7(3) (`\label{colosss}`, `main.tex:326`, second)**: if `R` is
`(Σ, Δ)`-compatible and `a * b = 0`, then `δ^β(a) * σ^θ(b) = 0`. -/
theorem proposition_2_7_part3_delta_sigma {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0)
    (α β : Fin n → ℕ) : E.deltaPow α a * E.sigmaPow β b = 0 :=
  hE.deltaPow_mul_sigmaPow_eq_zero hab α β

/-- Every `Σ`-rigid SPBW extension is `(Σ, Δ)`-compatible (`main.tex:330`). -/
theorem isSigmaDeltaCompatible_of_isSigmaRigid {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaRigid) : E.IsSigmaDeltaCompatible :=
  hE.toIsSigmaDeltaCompatible

/-- Over a reduced ring `R`, `Σ`-rigidity and `(Σ, Δ)`-compatibility coincide
(`main.tex:330`). -/
theorem isSigmaRigid_iff_isSigmaDeltaCompatible_of_isReduced
    {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) [IsReduced R] :
    E.IsSigmaRigid ↔ E.IsSigmaDeltaCompatible :=
  ⟨fun h ↦ h.toIsSigmaDeltaCompatible, fun h ↦ h.isSigmaRigid_of_isReduced⟩

/-- If `R` is reduced and `Σ`-rigid, then the SPBW extension `A` is reduced
(`main.tex:330`, citing Reyes–Suárez Theorem 3.9). -/
theorem isReduced_of_isSigmaRigid {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) [IsReduced R] (hE : E.IsSigmaRigid) : IsReduced A := by
  have hsq : ∀ x : A, x * x = 0 → x = 0 := by
    intro x hx
    have hSA1 := (E.isSA1_iff.mp hE.isSA1) x x hx
    refine E.ext_coeff fun α ↦ ?_
    rw [E.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact IsReduced.eq_zero _ ⟨2, by rw [sq]; exact hSA1 α α⟩
  rw [isReduced_iff]
  intro f ⟨m, hm⟩
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    rcases m with _ | _ | m
    · have h01 : (1 : A) = 0 := by simpa using hm
      calc f = f * 1 := (mul_one f).symm
        _ = 0 := by rw [h01, mul_zero]
    · simpa using hm
    · have hpow : f ^ (m + 1) * f ^ (m + 1) = 0 := by
        rw [← pow_add, show m + 1 + (m + 1) = m + 2 + m by omega, pow_add, hm, zero_mul]
      exact ih (m + 1) (Nat.lt_succ_self _) _ (hsq (f ^ (m + 1)) hpow)

/-- If `R` is reduced and `(Σ, Δ)`-compatible, then the SPBW extension `A` is reduced
(`main.tex:330`, citing Reyes–Suárez Theorem 3.9). -/
theorem isReduced_of_isSigmaDeltaCompatible_of_isReduced
    {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
    (E : SkewPBWExtension R A n) [IsReduced R] (hE : E.IsSigmaDeltaCompatible) : IsReduced A :=
  isReduced_of_isSigmaRigid E hE.isSigmaRigid_of_isReduced

/-! ### Definition 3.1 (`main.tex:346–351`) and Ring Annihilator Classes -/

/-- **Definition 3.1 (`main.tex:346–351`)**: skew Armendariz condition `(SA1)` for SPBW extensions.
-/
abbrev IsSA1SPBW := @SkewPBWExtension.IsSA1

/-- Right annihilator condition `(a.c.)` (`main.tex:182–183`). -/
abbrev HasRightAC := Ring.HasRightAnnihilatorCondition

/-- Left annihilator condition `(a.c.)` (`main.tex:182–183`). -/
abbrev HasLeftAC := Ring.HasLeftAnnihilatorCondition

/-- Baer ring (`main.tex:355–356`). -/
abbrev IsBaerRing := Ring.IsBaer

/-- Right p.p. ring (`main.tex:370–372`). -/
abbrev IsRightPPRing := Ring.IsRightPP

/-- Left p.p. ring (`main.tex:373`). -/
abbrev IsLeftPPRing := Ring.IsLeftPP

/-- Right principally quasi-Baer (p.q.-Baer) ring (`main.tex:405–408`). -/
abbrev IsRightPQBaerRing := Ring.IsRightPQBaer

/-- Left principally quasi-Baer (p.q.-Baer) ring (`main.tex:409–410`). -/
abbrev IsLeftPQBaerRing := Ring.IsLeftPQBaer

/-- Abelian ring (`main.tex:177`, every idempotent is central). -/
abbrev IsAbelianRing := Ring.IsIdempotentCentral

/-- `NI` ring (`main.tex:177`, nilpotent elements form an ideal). -/
abbrev IsNIRing := Ring.IsNI

end Papers.arxiv_2509_09220
