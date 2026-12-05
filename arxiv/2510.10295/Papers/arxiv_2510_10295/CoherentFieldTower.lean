module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Basic

/-!
# Coherent Quartic Field Tower and Subfield Lattice for $\mathbb{Q}(\sqrt{2p})$

This module constructs the coherent, `Classical.choice`-free radical extensions in $\mathbb{C}$ for
the quadratic field $k = \mathbb{Q}(\sqrt{2p})$, its genus field
$k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p})$, the cyclic quartic extension
$K = k(\sqrt{\alpha})$ with $\alpha = e + f\sqrt{2}$, and all intermediate subfields in Figure 1
of `arXiv:2510.10295v1`, together with their degrees and Galois groups over $\mathbb{Q}$ and $k$.

## Main declarations

* `cSqrtReal`: canonical square root in $\mathbb{C}$ of a real number.
* `baseField`, `sqrtTwoField`, `sqrtPrimeField`,
  `genusField2p`, `quarticClassField`,
  `alphaSubfield`, `alphaConjSubfield`,
  `betaSubfield`, `betaConjSubfield`: intermediate fields of
  $\mathbb{C} / \mathbb{Q}$ in Figure 1.
* `galoisGroupGenusField2pEquiv`,
  `galoisGroupQuarticClassFieldOverRatEquiv`,
  `galoisGroupQuarticClassFieldOverBaseFieldEquiv`: Galois group equivalences
  $\mathrm{Gal}(k_{\mathrm{gen}} / \mathbb{Q}) \simeq C_2 \times C_2$,
  $\mathrm{Gal}(K / \mathbb{Q}) \simeq D_4$, and $\mathrm{Gal}(K / k) \simeq C_4$.

## Source correspondence

* `Hcf-2p.tex`: Section 1 (`\label{HC2}`, L88–97, L147–153, and
  Figure 1 on L186–215).

## Formalization notes

* **Figure 1 TikZ node-ID swap, undefined $\beta, \beta'$, and caption notation**
  (`Hcf-2p.tex:186–215`): (1) the TikZ node identifiers `(F)` (`$E=\Q(\sqrt{2}\,)$`) and
  `(E)` (`$F=\Q(\sqrt{p}\,)$`) are swapped relative to the drawn edges, wiring `$E$` to
  `$E(\sqrt{\beta})$`/`$E(\sqrt{\beta'})$` and `$F$` to `$F(\sqrt{\alpha})$`/`$F(\sqrt{\alpha'})$`
  (while adjoining $\sqrt{\alpha}$ to $\mathbb{Q}(\sqrt{p})$ gives the degree-$8$ field $K$, proved
  in `Figure1Subfields.lean`'s `finrank_adjoin_sqrtPrime_sqrtAlpha_eq_eight`); here `sqrtTwoField`
  connects to `alphaSubfield`/`alphaConjSubfield` and `sqrtPrimeField` connects to
  `betaSubfield`/`betaConjSubfield`; (2) $\beta, \beta'$ are never defined in the prose, and we
  supply `2(e ± √p)` (`(√α ± √α')^2` up to sign); (3) the caption (L214) writes
  $L = k(\sqrt{\alpha})$ instead of the top node's $K = k_{\mathrm{gen}}(\sqrt{\alpha})$ (L197).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain


/-! ### Part 1: Coherent `Classical.choice`-free radicals in `ℂ` & Figure 1 subfield lattice -/

/-- Canonical `Classical.choice`-free square root in `ℂ` of a real number `x`, equal to `√x` for
`0 ≤ x` and `i * √(-x)` for `x < 0`. -/
noncomputable def cSqrtReal (x : ℝ) : ℂ :=
  if 0 ≤ x then ((Real.sqrt x : ℝ) : ℂ) else Complex.I * ((Real.sqrt (-x) : ℝ) : ℂ)

/-- Unfolding identity for `cSqrtReal`. -/
theorem cSqrtReal_def (x : ℝ) :
    cSqrtReal x =
      if 0 ≤ x then ((Real.sqrt x : ℝ) : ℂ) else Complex.I * ((Real.sqrt (-x) : ℝ) : ℂ) := by rfl

/-- For `0 ≤ x`, `cSqrtReal x` coincides with the real square root coerced to `ℂ`. -/
theorem cSqrtReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cSqrtReal x = ((Real.sqrt x : ℝ) : ℂ) := by rw [cSqrtReal_def, ite_eq_left hx]

/-- For `x < 0`, `cSqrtReal x` equals `i * √(-x)` in `ℂ`. -/
theorem cSqrtReal_of_neg {x : ℝ} (hx : x < 0) :
    cSqrtReal x = Complex.I * ((Real.sqrt (-x) : ℝ) : ℂ) := by
  rw [cSqrtReal_def, ite_eq_right (not_le.mpr hx)]

@[simp] theorem cSqrtReal_sq (x : ℝ) : (cSqrtReal x) ^ 2 = (x : ℂ) := by
  by_cases hx : 0 ≤ x
  · rw [cSqrtReal_of_nonneg hx, ← Complex.ofReal_pow, Real.sq_sqrt hx]
  · rw [cSqrtReal_of_neg (lt_of_not_ge hx), mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]; push_cast; ring

/-- The positive square root `√2` in `ℂ`. -/
noncomputable def sqrtTwoC : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem sqrtTwoC_def : sqrtTwoC = ((Real.sqrt 2 : ℝ) : ℂ) := by rfl

@[simp] theorem sqrtTwoC_sq : sqrtTwoC ^ 2 = 2 := by
  rw [sqrtTwoC_def, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrtTwoC_ne_zero : sqrtTwoC ≠ 0 := by
  rw [sqrtTwoC_def, ne_eq, Complex.ofReal_eq_zero]; exact Real.sqrt_ne_zero'.mpr (by norm_num)

/-- The nonnegative square root `√p` in `ℂ` for `p : ℕ`. -/
noncomputable def sqrtPrimeC (p : ℕ) : ℂ := ((Real.sqrt p : ℝ) : ℂ)

theorem sqrtPrimeC_def (p : ℕ) : sqrtPrimeC p = ((Real.sqrt p : ℝ) : ℂ) := by rfl

@[simp] theorem sqrtPrimeC_sq (p : ℕ) : (sqrtPrimeC p) ^ 2 = p := by
  rw [sqrtPrimeC_def, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; norm_cast

theorem sqrtPrimeC_ne_zero {p : ℕ} (hp : 0 < p) : sqrtPrimeC p ≠ 0 := by
  rw [sqrtPrimeC_def, ne_eq, Complex.ofReal_eq_zero]
  exact Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)

/-- The coherent square root `√(2p) = √2 * √p` in `ℂ`. -/
noncomputable def sqrtTwoPrimeC (p : ℕ) : ℂ := sqrtTwoC * sqrtPrimeC p

theorem sqrtTwoPrimeC_def (p : ℕ) : sqrtTwoPrimeC p = sqrtTwoC * sqrtPrimeC p := by rfl

@[simp] theorem sqrtTwoPrimeC_sq (p : ℕ) : (sqrtTwoPrimeC p) ^ 2 = 2 * p := by
  rw [sqrtTwoPrimeC_def, mul_pow, sqrtTwoC_sq, sqrtPrimeC_sq]

/-- The real quadratic base field $k = \mathbb{Q}(\sqrt{2p})$ inside `ℂ`. -/
noncomputable def baseField (p : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtTwoPrimeC p}

theorem baseField_def (p : ℕ) :
    baseField p = IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by rfl

/-- The quadratic subfield $E = \mathbb{Q}(\sqrt{2})$ inside `ℂ`. -/
noncomputable def sqrtTwoField : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {sqrtTwoC}

theorem sqrtTwoField_def : sqrtTwoField = IntermediateField.adjoin ℚ {sqrtTwoC} := by rfl

/-- The quadratic subfield $F = \mathbb{Q}(\sqrt{p})$ inside `ℂ`. -/
noncomputable def sqrtPrimeField (p : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtPrimeC p}

theorem sqrtPrimeField_def (p : ℕ) :
    sqrtPrimeField p = IntermediateField.adjoin ℚ {sqrtPrimeC p} := by rfl

/-- The biquadratic genus field $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p})$ inside `ℂ`. -/
noncomputable def genusField2p (p : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p}

theorem genusField2p_def (p : ℕ) :
    genusField2p p = IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p} := by rfl

/-- Real element $\alpha = e + f\sqrt{2} \in \mathbb{R}$. -/
noncomputable def alphaReal (e f : ℤ) : ℝ := (e : ℝ) + (f : ℝ) * Real.sqrt 2

theorem alphaReal_def (e f : ℤ) : alphaReal e f = (e : ℝ) + (f : ℝ) * Real.sqrt 2 := by rfl

/-- Conjugate real element $\alpha' = e - f\sqrt{2} \in \mathbb{R}$. -/
noncomputable def alphaConjReal (e f : ℤ) : ℝ := (e : ℝ) - (f : ℝ) * Real.sqrt 2

theorem alphaConjReal_def (e f : ℤ) :
    alphaConjReal e f = (e : ℝ) - (f : ℝ) * Real.sqrt 2 := by rfl

/-- Complex coercion of $\alpha = e + f\sqrt{2}$. -/
noncomputable def alphaC (e f : ℤ) : ℂ := ((alphaReal e f : ℝ) : ℂ)

theorem alphaC_def (e f : ℤ) : alphaC e f = ((alphaReal e f : ℝ) : ℂ) := by rfl

theorem alphaC_eq (e f : ℤ) : alphaC e f = (e : ℂ) + (f : ℂ) * sqrtTwoC := by
  rw [alphaC_def, alphaReal_def, sqrtTwoC_def]; push_cast; rfl

/-- Complex coercion of $\alpha' = e - f\sqrt{2}$. -/
noncomputable def alphaConjC (e f : ℤ) : ℂ := ((alphaConjReal e f : ℝ) : ℂ)

theorem alphaConjC_def (e f : ℤ) : alphaConjC e f = ((alphaConjReal e f : ℝ) : ℂ) := by rfl

theorem alphaConjC_eq (e f : ℤ) : alphaConjC e f = (e : ℂ) - (f : ℂ) * sqrtTwoC := by
  rw [alphaConjC_def, alphaConjReal_def, sqrtTwoC_def]; push_cast; rfl

/-- Canonical square root $\sqrt{\alpha} \in \mathbb{C}$ via `cSqrtReal`. -/
noncomputable def sqrtAlphaC (e f : ℤ) : ℂ := cSqrtReal (alphaReal e f)

theorem sqrtAlphaC_def (e f : ℤ) : sqrtAlphaC e f = cSqrtReal (alphaReal e f) := by rfl

@[simp] theorem sqrtAlphaC_sq (e f : ℤ) : (sqrtAlphaC e f) ^ 2 = alphaC e f := by
  rw [sqrtAlphaC_def, cSqrtReal_sq, alphaC_def]

/-- Canonical square root $\sqrt{\alpha'} \in \mathbb{C}$ via `cSqrtReal`. -/
noncomputable def sqrtAlphaConjC (e f : ℤ) : ℂ := cSqrtReal (alphaConjReal e f)

theorem sqrtAlphaConjC_def (e f : ℤ) :
    sqrtAlphaConjC e f = cSqrtReal (alphaConjReal e f) := by rfl

@[simp] theorem sqrtAlphaConjC_sq (e f : ℤ) : (sqrtAlphaConjC e f) ^ 2 = alphaConjC e f := by
  rw [sqrtAlphaConjC_def, cSqrtReal_sq, alphaConjC_def]

/-- The quartic class field $K = k(\sqrt{\alpha})$ inside `ℂ`. -/
noncomputable def quarticClassField (p : ℕ) (e f : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtTwoPrimeC p, sqrtAlphaC e f}

theorem quarticClassField_def (p : ℕ) (e f : ℤ) :
    quarticClassField p e f =
      IntermediateField.adjoin ℚ {sqrtTwoPrimeC p, sqrtAlphaC e f} := by rfl

/-- The quartic subfield $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha})$ from Figure 1. -/
noncomputable def alphaSubfield (e f : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtTwoC, sqrtAlphaC e f}

theorem alphaSubfield_def (e f : ℤ) :
    alphaSubfield e f = IntermediateField.adjoin ℚ {sqrtTwoC, sqrtAlphaC e f} := by rfl

/-- The conjugate quartic subfield $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha'})$ from Figure 1. -/
noncomputable def alphaConjSubfield (e f : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtTwoC, sqrtAlphaConjC e f}

theorem alphaConjSubfield_def (e f : ℤ) :
    alphaConjSubfield e f = IntermediateField.adjoin ℚ {sqrtTwoC, sqrtAlphaConjC e f} := by rfl

/-- The quartic subfield $\mathbb{Q}(\sqrt{p}, \sqrt{2(e + \sqrt{p})})$ from Figure 1. -/
noncomputable def betaSubfield (p : ℕ) (e : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtPrimeC p, cSqrtReal (2 * ((e : ℝ) + Real.sqrt p))}

theorem betaSubfield_def (p : ℕ) (e : ℤ) :
    betaSubfield p e =
      IntermediateField.adjoin ℚ
        {sqrtPrimeC p, cSqrtReal (2 * ((e : ℝ) + Real.sqrt p))} := by rfl

/-- The conjugate quartic subfield $\mathbb{Q}(\sqrt{p}, \sqrt{2(e - \sqrt{p})})$ from Figure 1. -/
noncomputable def betaConjSubfield (p : ℕ) (e : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtPrimeC p, cSqrtReal (2 * ((e : ℝ) - Real.sqrt p))}

theorem betaConjSubfield_def (p : ℕ) (e : ℤ) :
    betaConjSubfield p e =
      IntermediateField.adjoin ℚ
        {sqrtPrimeC p, cSqrtReal (2 * ((e : ℝ) - Real.sqrt p))} := by rfl

/-! #### Inclusion edges of Figure 1 -/

/-- Bottom edge of Figure 1: $\mathbb{Q} \subseteq k = \mathbb{Q}(\sqrt{2p})$. -/
theorem bot_le_baseField (p : ℕ) : (⊥ : IntermediateField ℚ ℂ) ≤ baseField p := bot_le

/-- Bottom edge of Figure 1: $\mathbb{Q} \subseteq E = \mathbb{Q}(\sqrt{2})$. -/
theorem bot_le_sqrtTwoField : (⊥ : IntermediateField ℚ ℂ) ≤ sqrtTwoField := bot_le

/-- Bottom edge of Figure 1: $\mathbb{Q} \subseteq F = \mathbb{Q}(\sqrt{p})$. -/
theorem bot_le_sqrtPrimeField (p : ℕ) : (⊥ : IntermediateField ℚ ℂ) ≤ sqrtPrimeField p := bot_le

/-- Inclusion $k = \mathbb{Q}(\sqrt{2p}) \subseteq k_{\mathrm{gen}}$ in Figure 1. -/
theorem baseField_le_genusField2p (p : ℕ) : baseField p ≤ genusField2p p := by
  rw [baseField_def, genusField2p_def, adjoin_le_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, sqrtTwoPrimeC_def]
  exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))

/-- Inclusion $E = \mathbb{Q}(\sqrt{2}) \subseteq k_{\mathrm{gen}}$ in Figure 1. -/
theorem sqrtTwoField_le_genusField2p (p : ℕ) : sqrtTwoField ≤ genusField2p p := by
  rw [sqrtTwoField_def, genusField2p_def]; exact adjoin.mono ℚ _ _ (by simp)

/-- Inclusion $F = \mathbb{Q}(\sqrt{p}) \subseteq k_{\mathrm{gen}}$ in Figure 1. -/
theorem sqrtPrimeField_le_genusField2p (p : ℕ) : sqrtPrimeField p ≤ genusField2p p := by
  rw [sqrtPrimeField_def, genusField2p_def]; exact adjoin.mono ℚ _ _ (by simp)

/-- Inclusion $\mathbb{Q}(\sqrt{2}) \subseteq \mathbb{Q}(\sqrt{2}, \sqrt{\alpha})$ in Figure 1. -/
theorem sqrtTwoField_le_alphaSubfield (e f : ℤ) : sqrtTwoField ≤ alphaSubfield e f := by
  rw [sqrtTwoField_def, alphaSubfield_def]; exact adjoin.mono ℚ _ _ (by simp)

/-- Inclusion $\mathbb{Q}(\sqrt{2}) \subseteq \mathbb{Q}(\sqrt{2}, \sqrt{\alpha'})$ in Figure 1. -/
theorem sqrtTwoField_le_alphaConjSubfield (e f : ℤ) : sqrtTwoField ≤ alphaConjSubfield e f := by
  rw [sqrtTwoField_def, alphaConjSubfield_def]; exact adjoin.mono ℚ _ _ (by simp)

/-- Inclusion $\mathbb{Q}(\sqrt{p}) \subseteq \mathbb{Q}(\sqrt{p}, \sqrt{\beta})$ in Figure 1. -/
theorem sqrtPrimeField_le_betaSubfield (p : ℕ) (e : ℤ) :
    sqrtPrimeField p ≤ betaSubfield p e := by
  rw [sqrtPrimeField_def, betaSubfield_def]; exact adjoin.mono ℚ _ _ (by simp)

/-- Inclusion $\mathbb{Q}(\sqrt{p}) \subseteq \mathbb{Q}(\sqrt{p}, \sqrt{\beta'})$ in Figure 1. -/
theorem sqrtPrimeField_le_betaConjSubfield (p : ℕ) (e : ℤ) :
    sqrtPrimeField p ≤ betaConjSubfield p e := by
  rw [sqrtPrimeField_def, betaConjSubfield_def]; exact adjoin.mono ℚ _ _ (by simp)

/-- Unconditional inclusion $k = \mathbb{Q}(\sqrt{2p}) \subseteq K = k(\sqrt{\alpha})$. -/
theorem baseField_le_quarticClassField (p : ℕ) (e f : ℤ) :
    baseField p ≤ quarticClassField p e f := by
  rw [baseField_def, quarticClassField_def]; exact adjoin.mono ℚ _ _ (by simp)

theorem sqrtTwoC_mem_quarticClassField (p : ℕ) {e f : ℤ} (hf : f ≠ 0) :
    sqrtTwoC ∈ quarticClassField p e f := by
  have hz : sqrtAlphaC e f ∈ quarticClassField p e f := by
    rw [quarticClassField_def]
    exact subset_adjoin ℚ _ (by simp)
  have hsq : (sqrtAlphaC e f) ^ 2 ∈ quarticClassField p e f := pow_mem hz 2
  rw [sqrtAlphaC_sq, alphaC_eq] at hsq
  have hfC : (f : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hf
  have hmul : (f : ℂ) * sqrtTwoC ∈ quarticClassField p e f := by
    have hsub := sub_mem hsq ((quarticClassField p e f).intCast_mem e)
    simpa using hsub
  have hdiv := div_mem hmul ((quarticClassField p e f).intCast_mem f)
  rwa [mul_div_cancel_left₀ _ hfC] at hdiv

theorem sqrtPrimeC_mem_quarticClassField (p : ℕ) {e f : ℤ} (hf : f ≠ 0) :
    sqrtPrimeC p ∈ quarticClassField p e f := by
  have h2p : sqrtTwoPrimeC p ∈ quarticClassField p e f := by
    rw [quarticClassField_def]
    exact subset_adjoin ℚ _ (by simp)
  have h2 : sqrtTwoC ∈ quarticClassField p e f := sqrtTwoC_mem_quarticClassField p hf
  have hdiv := div_mem h2p h2
  rwa [sqrtTwoPrimeC_def, mul_div_cancel_left₀ _ sqrtTwoC_ne_zero] at hdiv

/-- Inclusion $k_{\mathrm{gen}} \subseteq K = k(\sqrt{\alpha})$ in Figure 1 when $f \neq 0$. -/
theorem genusField2p_le_quarticClassField (p : ℕ) {e f : ℤ} (hf : f ≠ 0) :
    genusField2p p ≤ quarticClassField p e f := by
  rw [genusField2p_def, adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact sqrtTwoC_mem_quarticClassField p hf
  · exact sqrtPrimeC_mem_quarticClassField p hf

/-- Identity $K = k(\sqrt{\alpha}) = k_{\mathrm{gen}}(\sqrt{\alpha})$ when $f \neq 0$. -/
theorem quarticClassField_eq_adjoin_genus (p : ℕ) {e f : ℤ} (hf : f ≠ 0) :
    quarticClassField p e f =
      IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtAlphaC e f} := by
  apply le_antisymm
  · rw [quarticClassField_def, adjoin_le_iff]
    rintro x (rfl | rfl)
    · rw [sqrtTwoPrimeC_def]
      exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
    · exact subset_adjoin ℚ _ (by simp)
  · rw [adjoin_le_iff]
    rintro x (rfl | rfl | rfl)
    · exact sqrtTwoC_mem_quarticClassField p hf
    · exact sqrtPrimeC_mem_quarticClassField p hf
    · rw [quarticClassField_def]
      exact subset_adjoin ℚ _ (by simp)

/-- Inclusion $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha}) \subseteq K$ in Figure 1 when $f \neq 0$. -/
theorem alphaSubfield_le_quarticClassField (p : ℕ) {e f : ℤ} (hf : f ≠ 0) :
    alphaSubfield e f ≤ quarticClassField p e f := by
  rw [alphaSubfield_def, adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact sqrtTwoC_mem_quarticClassField p hf
  · rw [quarticClassField_def]
    exact subset_adjoin ℚ _ (by simp)

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) :=
  not_isSquare_intCast_of_squarefree_of_ne_one
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree (by decide)

private lemma alphaReal_mul_alphaConjReal {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    alphaReal e f * alphaConjReal e f = (p : ℝ) := by
  rw [alphaReal_def, alphaConjReal_def]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hefR : (p : ℝ) = (e : ℝ) ^ 2 - 2 * (f : ℝ) ^ 2 := by exact_mod_cast hef
  linear_combination -hefR - (f : ℝ) ^ 2 * h2

private lemma alphaReal_pos_of_pos {p : ℕ} {e f : ℤ} (hp : 0 < p)
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he : 0 < e) :
    0 < alphaReal e f ∧ 0 < alphaConjReal e f := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hprod : alphaReal e f * alphaConjReal e f = (p : ℝ) := alphaReal_mul_alphaConjReal hef
  have hsum : alphaReal e f + alphaConjReal e f = 2 * (e : ℝ) := by
    rw [alphaReal_def, alphaConjReal_def]; ring
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  constructor <;> nlinarith

private lemma alphaReal_neg_of_neg {p : ℕ} {e f : ℤ} (hp : 0 < p)
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he : e < 0) :
    alphaReal e f < 0 ∧ alphaConjReal e f < 0 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hprod : alphaReal e f * alphaConjReal e f = (p : ℝ) := alphaReal_mul_alphaConjReal hef
  have hsum : alphaReal e f + alphaConjReal e f = 2 * (e : ℝ) := by
    rw [alphaReal_def, alphaConjReal_def]; ring
  have heR : (e : ℝ) < 0 := by exact_mod_cast he
  constructor <;> nlinarith

private lemma sqrtAlphaC_mul_sqrtAlphaConjC {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    sqrtAlphaC e f * sqrtAlphaConjC e f =
      if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p := by
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp
  · have he0 : e = 0 ∧ f = 0 := by
      by_contra h
      have hf0 : f ≠ 0 := by
        rintro rfl
        have he2 : e * e = 0 := by linear_combination -hef
        exact h ⟨mul_self_eq_zero.mp he2, rfl⟩
      refine not_isSquare_two_rat ⟨(e : ℚ) / (f : ℚ), ?_⟩
      have hQ : (e : ℚ) ^ 2 - 2 * (f : ℚ) ^ 2 = 0 := by exact_mod_cast hef.symm
      have hfQ : (f : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hf0
      field_simp
      linear_combination -hQ
    rcases he0 with ⟨rfl, rfl⟩
    simp [sqrtAlphaC_def, sqrtAlphaConjC_def, alphaReal_def, alphaConjReal_def,
      cSqrtReal_def, sqrtPrimeC_def]
  · by_cases he : 0 ≤ e
    · have he_pos : 0 < e := lt_of_le_of_ne he (by
        rintro rfl
        have : (0 : ℤ) < p := by exact_mod_cast hp
        nlinarith [sq_nonneg f])
      obtain ⟨ha1, ha2⟩ := alphaReal_pos_of_pos hp hef he_pos
      rw [ite_eq_left he, sqrtAlphaC_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg ha1.le,
        cSqrtReal_of_nonneg ha2.le, sqrtPrimeC_def, ← Complex.ofReal_mul,
        ← Real.sqrt_mul ha1.le, alphaReal_mul_alphaConjReal hef]
    · have he_neg : e < 0 := lt_of_not_ge he
      obtain ⟨ha1, ha2⟩ := alphaReal_neg_of_neg hp hef he_neg
      rw [ite_eq_right he, sqrtAlphaC_def, sqrtAlphaConjC_def, cSqrtReal_of_neg ha1,
        cSqrtReal_of_neg ha2, sqrtPrimeC_def]
      have hmul : (-alphaReal e f) * (-alphaConjReal e f) = (p : ℝ) := by
        linear_combination alphaReal_mul_alphaConjReal hef
      calc (Complex.I * ((Real.sqrt (-alphaReal e f) : ℝ) : ℂ)) *
            (Complex.I * ((Real.sqrt (-alphaConjReal e f) : ℝ) : ℂ))
          = (Complex.I ^ 2) * (((Real.sqrt (-alphaReal e f) *
              Real.sqrt (-alphaConjReal e f) : ℝ)) : ℂ) := by push_cast; ring
        _ = -(((Real.sqrt ((-alphaReal e f) * (-alphaConjReal e f)) : ℝ)) : ℂ) := by
            rw [Complex.I_sq, ← Real.sqrt_mul (by linarith)]; ring
        _ = -((Real.sqrt p : ℝ) : ℂ) := by rw [hmul]

theorem sqrtAlphaConjC_mem_quarticClassField {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hf : f ≠ 0) :
    sqrtAlphaConjC e f ∈ quarticClassField p e f := by
  by_cases hp0 : p = 0
  · subst hp0
    exfalso
    refine not_isSquare_two_rat ⟨(e : ℚ) / (f : ℚ), ?_⟩
    have hQ : (e : ℚ) ^ 2 - 2 * (f : ℚ) ^ 2 = 0 := by exact_mod_cast hef.symm
    have hfQ : (f : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hf
    field_simp
    linear_combination -hQ
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hprod := sqrtAlphaC_mul_sqrtAlphaConjC hef
  have hz1_ne : sqrtAlphaC e f ≠ 0 := by
    intro h0
    have h0' : sqrtAlphaC e f * sqrtAlphaConjC e f = 0 := by rw [h0, zero_mul]
    rw [hprod] at h0'
    split_ifs at h0'
    · exact sqrtPrimeC_ne_zero hp h0'
    · exact sqrtPrimeC_ne_zero hp (neg_eq_zero.mp h0')
  have hpm : (if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p) ∈ quarticClassField p e f := by
    split_ifs
    · exact sqrtPrimeC_mem_quarticClassField p hf
    · exact neg_mem (sqrtPrimeC_mem_quarticClassField p hf)
  have hz1_mem : sqrtAlphaC e f ∈ quarticClassField p e f := by
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
  have hdiv := div_mem hpm hz1_mem
  rwa [← hprod, mul_div_cancel_left₀ _ hz1_ne] at hdiv

/-- Inclusion $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha'}) \subseteq K$ in Figure 1 when
$p = e^2 - 2f^2$ and $f \neq 0$. -/
theorem alphaConjSubfield_le_quarticClassField {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hf : f ≠ 0) :
    alphaConjSubfield e f ≤ quarticClassField p e f := by
  rw [alphaConjSubfield_def, adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact sqrtTwoC_mem_quarticClassField p hf
  · exact sqrtAlphaConjC_mem_quarticClassField hef hf

/-- Identities $(\sqrt{\alpha} \pm \sqrt{\alpha'})^2 = 2(e \pm \mathrm{sgn}(e)\sqrt{p})$
showing how $2(e \pm \sqrt{p})$ generates the quadratic subextensions of $K$ over
$\mathbb{Q}(\sqrt{p})$. -/
theorem sq_sqrtAlpha_add_sub {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    ((sqrtAlphaC e f + sqrtAlphaConjC e f) ^ 2 =
        2 * ((e : ℂ) + if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p)) ∧
    ((sqrtAlphaC e f - sqrtAlphaConjC e f) ^ 2 =
        2 * ((e : ℂ) - if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p)) := by
  have hsum : alphaC e f + alphaConjC e f = 2 * (e : ℂ) := by
    rw [alphaC_eq, alphaConjC_eq]; ring
  have hprod := sqrtAlphaC_mul_sqrtAlphaConjC hef
  constructor
  · calc (sqrtAlphaC e f + sqrtAlphaConjC e f) ^ 2
        = (sqrtAlphaC e f) ^ 2 + (sqrtAlphaConjC e f) ^ 2 +
            2 * (sqrtAlphaC e f * sqrtAlphaConjC e f) := by ring
      _ = alphaC e f + alphaConjC e f +
            2 * (if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p) := by
            rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, hprod]
      _ = 2 * ((e : ℂ) + if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p) := by
            rw [hsum]; ring
  · calc (sqrtAlphaC e f - sqrtAlphaConjC e f) ^ 2
        = (sqrtAlphaC e f) ^ 2 + (sqrtAlphaConjC e f) ^ 2 -
            2 * (sqrtAlphaC e f * sqrtAlphaConjC e f) := by ring
      _ = alphaC e f + alphaConjC e f -
            2 * (if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p) := by
            rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, hprod]
      _ = 2 * ((e : ℂ) - if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p) := by
            rw [hsum]; ring

/-- Inclusion $\mathbb{Q}(\sqrt{p}, \sqrt{2(e + \sqrt{p})}) \subseteq K$ in Figure 1 when
$p = e^2 - 2f^2$ and $f \neq 0$. -/
theorem betaSubfield_le_quarticClassField {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hf : f ≠ 0) :
    betaSubfield p e ≤ quarticClassField p e f := by
  rw [betaSubfield_def, adjoin_le_iff]; rintro x (rfl | rfl)
  · exact sqrtPrimeC_mem_quarticClassField p hf
  · obtain ⟨hadd, hsub⟩ := sq_sqrtAlpha_add_sub hef
    have hz1 : sqrtAlphaC e f ∈ quarticClassField p e f := by
      rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
    have hz2 := sqrtAlphaConjC_mem_quarticClassField hef hf
    have htarget : (cSqrtReal (2 * ((e : ℝ) + Real.sqrt p))) ^ 2 = 2 * ((e : ℂ) + sqrtPrimeC p) :=
      by rw [cSqrtReal_sq, sqrtPrimeC_def]; push_cast; ring
    by_cases he : 0 ≤ e
    · rw [ite_eq_left he] at hadd
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (htarget.trans hadd.symm) with h | h <;> rw [h]
      · exact add_mem hz1 hz2
      · exact neg_mem (add_mem hz1 hz2)
    · rw [ite_eq_right he] at hsub
      have hsq : (cSqrtReal (2 * ((e : ℝ) + Real.sqrt p))) ^ 2 =
          (sqrtAlphaC e f - sqrtAlphaConjC e f) ^ 2 := by rw [htarget, hsub]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> rw [h]
      · exact sub_mem hz1 hz2
      · exact neg_mem (sub_mem hz1 hz2)

/-- Inclusion $\mathbb{Q}(\sqrt{p}, \sqrt{2(e - \sqrt{p})}) \subseteq K$ in Figure 1 when
$p = e^2 - 2f^2$ and $f \neq 0$. -/
theorem betaConjSubfield_le_quarticClassField {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hf : f ≠ 0) :
    betaConjSubfield p e ≤ quarticClassField p e f := by
  rw [betaConjSubfield_def, adjoin_le_iff]; rintro x (rfl | rfl)
  · exact sqrtPrimeC_mem_quarticClassField p hf
  · obtain ⟨hadd, hsub⟩ := sq_sqrtAlpha_add_sub hef
    have hz1 : sqrtAlphaC e f ∈ quarticClassField p e f := by
      rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
    have hz2 := sqrtAlphaConjC_mem_quarticClassField hef hf
    have htarget : (cSqrtReal (2 * ((e : ℝ) - Real.sqrt p))) ^ 2 = 2 * ((e : ℂ) - sqrtPrimeC p) :=
      by rw [cSqrtReal_sq, sqrtPrimeC_def]; push_cast; ring
    by_cases he : 0 ≤ e
    · rw [ite_eq_left he] at hsub
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (htarget.trans hsub.symm) with h | h <;> rw [h]
      · exact sub_mem hz1 hz2
      · exact neg_mem (sub_mem hz1 hz2)
    · rw [ite_eq_right he] at hadd
      have hsq : (cSqrtReal (2 * ((e : ℝ) - Real.sqrt p))) ^ 2 =
          (sqrtAlphaC e f + sqrtAlphaConjC e f) ^ 2 := by rw [htarget, hadd]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> rw [h]
      · exact add_mem hz1 hz2
      · exact neg_mem (add_mem hz1 hz2)

/-! ### Part 2: Genus field & cyclic quartic Galois structure -/

private lemma squarefree_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Squarefree (2 * (p : ℤ)) := by
  have h2 : Prime (2 : ℤ) := Int.prime_two
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd : ¬ (2 : ℤ) ∣ (p : ℤ) := fun hdvd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Int.natCast_dvd_natCast.mp hdvd)).symm
  exact squarefree_mul_iff.mpr
    ⟨(h2.coprime_iff_not_dvd.mpr hndvd).isRelPrime, h2.squarefree, hpZ.squarefree⟩

private lemma not_isSquare_prime_rat {p : ℕ} (hp : p.Prime) : ¬ IsSquare ((p : ℤ) : ℚ) :=
  not_isSquare_intCast_of_squarefree_of_ne_one
    (Nat.prime_iff_prime_int.mp hp).squarefree (by exact_mod_cast hp.ne_one)

private lemma not_isSquare_two_mul_prime_rat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ IsSquare (((2 * (p : ℤ) : ℤ) : ℚ)) :=
  not_isSquare_intCast_of_squarefree_of_ne_one (squarefree_two_mul_prime hp hp2) (by omega)

/-- Degree $[k : \mathbb{Q}] = 2$ for an odd prime $p$. -/
theorem finrank_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank ℚ (baseField p) = 2 := by
  rw [baseField_def]
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
    (by rw [sqrtTwoPrimeC_sq]; norm_cast) (not_isSquare_two_mul_prime_rat hp hp2)

/-- Degree $[E : \mathbb{Q}] = 2$ where $E = \mathbb{Q}(\sqrt{2})$. -/
theorem finrank_sqrtTwoField : Module.finrank ℚ sqrtTwoField = 2 := by
  rw [sqrtTwoField_def]
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
    (a := (2 : ℚ)) (by rw [sqrtTwoC_sq]; norm_num) not_isSquare_two_rat

/-- Degree $[F : \mathbb{Q}] = 2$ for a prime $p$. -/
theorem finrank_sqrtPrimeField {p : ℕ} (hp : p.Prime) :
    Module.finrank ℚ (sqrtPrimeField p) = 2 := by
  rw [sqrtPrimeField_def]
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
    (a := ((p : ℤ) : ℚ)) (by rw [sqrtPrimeC_sq]; norm_cast) (not_isSquare_prime_rat hp)

private lemma sqrtTwoC_notMem_bot : sqrtTwoC ∉ (⊥ : IntermediateField ℚ ℂ) := by
  rw [IntermediateField.mem_bot]; rintro ⟨q, hq⟩
  exact not_isSquare_two_rat ⟨q, (algebraMap ℚ ℂ).injective
    (by rw [map_mul, hq, ← sq, sqrtTwoC_sq]; norm_num)⟩

private lemma sqrtPrimeC_notMem_sqrtTwoField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    sqrtPrimeC p ∉ sqrtTwoField := by
  intro hmem
  have h2mem : sqrtTwoC ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rw [sqrtTwoC_sq]; exact (⊥ : IntermediateField ℚ ℂ).natCast_mem 2
  rw [sqrtTwoField_def, ← bot_sup_eq (IntermediateField.adjoin ℚ {sqrtTwoC}),
    TauCeti.IntermediateField.mem_sup_adjoin_sq h2mem] at hmem
  obtain ⟨aC, bC, ha, hb, heq⟩ := hmem
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp ha
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hb
  have hsq : (algebraMap ℚ ℂ a + algebraMap ℚ ℂ b * sqrtTwoC) ^ 2 ∈
      (⊥ : IntermediateField ℚ ℂ) := by
    rw [← heq, sqrtPrimeC_sq]; exact (⊥ : IntermediateField ℚ ℂ).natCast_mem p
  have habQ : a * b = 0 := (algebraMap ℚ ℂ).injective (by
    rw [map_mul, map_zero]
    exact (TauCeti.add_mul_sq_mem_iff_mul_eq_zero h2mem sqrtTwoC_notMem_bot
      (IntermediateField.algebraMap_mem _ a) (IntermediateField.algebraMap_mem _ b)).mp hsq)
  rcases mul_eq_zero.mp habQ with rfl | rfl
  · have hpQ : ((p : ℤ) : ℚ) = 2 * b ^ 2 := (algebraMap ℚ ℂ).injective (by
      have h1 : (sqrtPrimeC p) ^ 2 = (algebraMap ℚ ℂ b * sqrtTwoC) ^ 2 := by rw [heq]; simp
      rw [sqrtPrimeC_sq, mul_pow, sqrtTwoC_sq] at h1
      simp only [map_intCast, map_mul, map_ofNat, map_pow]; linear_combination h1)
    exact not_isSquare_two_mul_prime_rat hp hp2 ⟨2 * b, by push_cast; linear_combination 2 * hpQ⟩
  · have hpQ : ((p : ℤ) : ℚ) = a ^ 2 := (algebraMap ℚ ℂ).injective (by
      have h1 : (sqrtPrimeC p) ^ 2 = (algebraMap ℚ ℂ a) ^ 2 := by rw [heq]; simp
      rw [sqrtPrimeC_sq] at h1; simp only [map_intCast, map_pow]; exact h1)
    exact not_isSquare_prime_rat hp ⟨a, by linear_combination hpQ⟩

/-- Degree $[k_{\mathrm{gen}} : \mathbb{Q}] = 4$ for an odd prime $p$. -/
theorem finrank_genusField2p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank ℚ (genusField2p p) = 4 := by
  have heq : genusField2p p = sqrtTwoField ⊔ IntermediateField.adjoin ℚ {sqrtPrimeC p} := by
    rw [genusField2p_def, sqrtTwoField_def, ← IntermediateField.adjoin_union]; congr 1
  have hx2 : (sqrtPrimeC p) ^ 2 ∈ sqrtTwoField := by
    rw [sqrtPrimeC_sq]; exact sqrtTwoField.natCast_mem p
  rw [heq, sqrtTwoField.finrank_sup_adjoin_simple_eq_mul_two hx2
    (sqrtPrimeC_notMem_sqrtTwoField hp hp2), finrank_sqrtTwoField]

private lemma finrank_mul_finrank_extendScalars {F E : IntermediateField ℚ ℂ} (h : F ≤ E) :
    Module.finrank ℚ F * Module.finrank F (IntermediateField.extendScalars h) =
      Module.finrank ℚ E := by
  let _ : Algebra ↥F ↥E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ ↥F ↥E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hrel : Module.finrank ↥F ↥(IntermediateField.extendScalars h) = Module.finrank ↥F ↥E :=
    Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl ↥F)
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl } (by ext x; rfl)
  rw [hrel, Module.finrank_mul_finrank ℚ ↥F ↥E]

/-- Relative degree $[k_{\mathrm{gen}} : k] = 2$ over $k = \mathbb{Q}(\sqrt{2p})$. -/
theorem finrank_genusField2p_over_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank (baseField p)
      (IntermediateField.extendScalars (baseField_le_genusField2p p)) = 2 := by
  have htower := finrank_mul_finrank_extendScalars (baseField_le_genusField2p p)
  rw [finrank_baseField hp hp2, finrank_genusField2p hp hp2] at htower; omega

private noncomputable def genusRoot (p : ℕ) : Fin 2 → ℂ := ![sqrtTwoC, sqrtPrimeC p]

private def genusRadicand (p : ℕ) : Fin 2 → ℚ := ![2, (p : ℚ)]

private lemma genusRoot_sq (p : ℕ) (i : Fin 2) :
    (genusRoot p i) ^ 2 = algebraMap ℚ ℂ (genusRadicand p i) := by
  fin_cases i <;> simp [genusRoot, genusRadicand]

private lemma genusField2p_eq_adjoin_range (p : ℕ) :
    genusField2p p = IntermediateField.adjoin ℚ (Set.range (genusRoot p)) := by
  rw [genusField2p_def]; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    genusRoot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto

private lemma genusRadicand_indep {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Finset (Fin 2)) (hS : S.Nonempty) :
    ¬ IsSquare (∏ i ∈ S, genusRadicand p i) := by
  have hcases : S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    obtain ⟨i, hi⟩ := hS; fin_cases i
    · change (0 : Fin 2) ∈ S at hi
      by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; ext j; fin_cases j <;> simp [hi, h1]
      · left; ext j; fin_cases j <;> simp [hi, h1]
    · change (1 : Fin 2) ∈ S at hi
      by_cases h0 : (0 : Fin 2) ∈ S
      · right; right; ext j; fin_cases j <;> simp [hi, h0]
      · right; left; ext j; fin_cases j <;> simp [hi, h0]
  rcases hcases with rfl | rfl | rfl
  · simpa [genusRadicand] using not_isSquare_two_rat
  · simpa [genusRadicand] using not_isSquare_prime_rat hp
  · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    simpa [genusRadicand] using not_isSquare_two_mul_prime_rat hp hp2

/-- The genus field $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p})$ is an abelian Galois
extension of $\mathbb{Q}$. -/
theorem isAbelianGalois_genusField2p (p : ℕ) :
    IsAbelianGalois ℚ (genusField2p p) := by
  let e : genusField2p p ≃ₐ[ℚ] IntermediateField.adjoin ℚ (Set.range (genusRoot p)) :=
    IntermediateField.equivOfEq (genusField2p_eq_adjoin_range p)
  have hAb : IsAbelianGalois ℚ (IntermediateField.adjoin ℚ (Set.range (genusRoot p))) :=
    TauCeti.Multiquadratic.isAbelianGalois (genusRoot_sq p)
  exact
    { toIsGalois := e.transfer_galois.mpr hAb.toIsGalois
      is_comm.comm σ τ := (AlgEquiv.autCongr e).injective
        (by simpa only [map_mul] using
          hAb.is_comm.comm (AlgEquiv.autCongr e σ) (AlgEquiv.autCongr e τ)) }

/-- Explicit isomorphism $\mathrm{Gal}(k_{\mathrm{gen}} / \mathbb{Q}) \simeq C_2 \times C_2$. -/
noncomputable def galoisGroupGenusField2pEquiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (genusField2p p ≃ₐ[ℚ] genusField2p p) ≃*
      Multiplicative (Fin 2 → ZMod 2) :=
  (AlgEquiv.autCongr (IntermediateField.equivOfEq (genusField2p_eq_adjoin_range p))).trans
    (TauCeti.Multiquadratic.galoisGroupEquiv (genusRoot_sq p) (genusRadicand_indep hp hp2))

/-! #### Non-squareness of $\alpha = e + f\sqrt{2}$ in $k_{\mathrm{gen}}$ and quartic degrees -/

private lemma not_isSquare_alphaC_in_sqrtTwoField {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    ¬ ∃ w ∈ sqrtTwoField, w ^ 2 = alphaC e f := by
  rintro ⟨w, hw, hwsq⟩
  have h2mem : sqrtTwoC ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rw [sqrtTwoC_sq]; exact (⊥ : IntermediateField ℚ ℂ).natCast_mem 2
  rw [sqrtTwoField_def, ← bot_sup_eq (IntermediateField.adjoin ℚ {sqrtTwoC}),
    TauCeti.IntermediateField.mem_sup_adjoin_sq h2mem] at hw
  obtain ⟨aC, bC, ha, hb, rfl⟩ := hw
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp ha
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hb
  have hdiff : algebraMap ℚ ℂ (a ^ 2 + 2 * b ^ 2 - e) +
      algebraMap ℚ ℂ (2 * a * b - f) * sqrtTwoC = 0 := by
    rw [alphaC_eq] at hwsq
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_intCast]
    linear_combination hwsq - (algebraMap ℚ ℂ b) ^ 2 * sqrtTwoC_sq
  have hb0 : 2 * a * b - f = 0 := by
    by_contra hne
    have hneC := (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr hne
    have heq2 : sqrtTwoC = algebraMap ℚ ℂ (-(a ^ 2 + 2 * b ^ 2 - e) / (2 * a * b - f)) := by
      rw [map_div₀, map_neg, eq_div_iff hneC]; linear_combination hdiff
    exact sqrtTwoC_notMem_bot (heq2 ▸ IntermediateField.algebraMap_mem _ _)
  have ha0 : a ^ 2 + 2 * b ^ 2 - e = 0 := by
    rw [hb0, map_zero, zero_mul, add_zero] at hdiff
    exact (map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp hdiff
  have hpQ : ((p : ℤ) : ℚ) = (a ^ 2 - 2 * b ^ 2) ^ 2 := by
    have hefQ : ((p : ℤ) : ℚ) = (e : ℚ) ^ 2 - 2 * (f : ℚ) ^ 2 := by exact_mod_cast hef
    have heQ : (e : ℚ) = a ^ 2 + 2 * b ^ 2 := by linarith
    have hfQ : (f : ℚ) = 2 * a * b := by linarith
    rw [hefQ, heQ, hfQ]; ring
  exact not_isSquare_prime_rat hp ⟨a ^ 2 - 2 * b ^ 2, by linear_combination hpQ⟩

private lemma sqrtAlphaC_notMem_genusField2p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    sqrtAlphaC e f ∉ genusField2p p := by
  intro hmem
  have heq : genusField2p p = sqrtTwoField ⊔ IntermediateField.adjoin ℚ {sqrtPrimeC p} := by
    rw [genusField2p_def, sqrtTwoField_def, ← IntermediateField.adjoin_union]; congr 1
  have hpsq : (sqrtPrimeC p) ^ 2 ∈ sqrtTwoField := by
    rw [sqrtPrimeC_sq]; exact sqrtTwoField.natCast_mem p
  rw [heq, TauCeti.IntermediateField.mem_sup_adjoin_sq hpsq] at hmem
  obtain ⟨a, b, ha, hb, hz⟩ := hmem
  have hzsq : (a + b * sqrtPrimeC p) ^ 2 ∈ sqrtTwoField := by
    rw [← hz, sqrtAlphaC_sq, alphaC_eq]
    refine add_mem (sqrtTwoField.intCast_mem e) (mul_mem (sqrtTwoField.intCast_mem f) ?_)
    rw [sqrtTwoField_def]; exact subset_adjoin ℚ _ (Set.mem_singleton _)
  have hab := (TauCeti.add_mul_sq_mem_iff_mul_eq_zero hpsq
    (sqrtPrimeC_notMem_sqrtTwoField hp hp2) ha hb).mp hzsq
  rcases mul_eq_zero.mp hab with rfl | rfl
  · have hbp : b ^ 2 * (p : ℂ) = alphaC e f := by
      rw [← sqrtPrimeC_sq, ← mul_pow, ← zero_add (b * sqrtPrimeC p), ← hz, sqrtAlphaC_sq]
    have hnorm : alphaC e f * alphaConjC e f = (p : ℂ) := by
      rw [alphaC_def, alphaConjC_def, ← Complex.ofReal_mul, alphaReal_mul_alphaConjReal hef,
        Complex.ofReal_natCast]
    have hconj_sq : (b * alphaConjC e f) ^ 2 = alphaConjC e f := by
      apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
      calc (b * alphaConjC e f) ^ 2 * (p : ℂ)
          = (b ^ 2 * (p : ℂ)) * (alphaConjC e f) ^ 2 := by ring
        _ = (alphaC e f * alphaConjC e f) * alphaConjC e f := by rw [hbp]; ring
        _ = alphaConjC e f * (p : ℂ) := by rw [hnorm]; ring
    have hconj_mem : b * alphaConjC e f ∈ sqrtTwoField := mul_mem hb (by
      rw [alphaConjC_eq]
      refine sub_mem (sqrtTwoField.intCast_mem e) (mul_mem (sqrtTwoField.intCast_mem f) ?_)
      rw [sqrtTwoField_def]; exact subset_adjoin ℚ _ (Set.mem_singleton _))
    exact not_isSquare_alphaC_in_sqrtTwoField hp (e := e) (f := -f) (by rw [neg_sq]; exact hef)
      ⟨b * alphaConjC e f, hconj_mem,
        hconj_sq.trans (by rw [alphaConjC_eq, alphaC_eq]; push_cast; ring)⟩
  · rw [zero_mul, add_zero] at hz
    exact not_isSquare_alphaC_in_sqrtTwoField hp hef ⟨a, ha, by rw [← hz, sqrtAlphaC_sq]⟩

/-- When $p = e^2 - 2f^2$ for a prime $p$, the coefficient $f$ is nonzero. -/
theorem f_ne_zero_of_pell {p : ℕ} (hp : p.Prime) {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) : f ≠ 0 := by
  rintro rfl; exact not_isSquare_prime_rat hp ⟨(e : ℚ), by push_cast [hef]; ring⟩

/-- Degree $[K : \mathbb{Q}] = 8$ for $K = k(\sqrt{\alpha})$ when $p = e^2 - 2f^2$ is an odd
prime. -/
theorem finrank_quarticClassField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank ℚ (quarticClassField p e f) = 8 := by
  have hf := f_ne_zero_of_pell hp hef
  have heq : quarticClassField p e f =
      genusField2p p ⊔ IntermediateField.adjoin ℚ {sqrtAlphaC e f} := by
    rw [quarticClassField_eq_adjoin_genus p hf, genusField2p_def, ← IntermediateField.adjoin_union]
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  have hx2 : (sqrtAlphaC e f) ^ 2 ∈ genusField2p p := by
    rw [sqrtAlphaC_sq, alphaC_eq]
    refine add_mem ((genusField2p p).intCast_mem e) (mul_mem ((genusField2p p).intCast_mem f) ?_)
    exact sqrtTwoField_le_genusField2p p
      (by rw [sqrtTwoField_def]; exact subset_adjoin ℚ _ (by simp))
  rw [heq, (genusField2p p).finrank_sup_adjoin_simple_eq_mul_two hx2
    (sqrtAlphaC_notMem_genusField2p hp hp2 hef), finrank_genusField2p hp hp2]

/-- Relative degree $[K : k] = 4$ over $k = \mathbb{Q}(\sqrt{2p})$. -/
theorem finrank_quarticClassField_over_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank (baseField p)
      (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) = 4 := by
  have htower := finrank_mul_finrank_extendScalars (baseField_le_quarticClassField p e f)
  rw [finrank_baseField hp hp2, finrank_quarticClassField hp hp2 hef] at htower; omega

/-- Relative degree $[K : k_{\mathrm{gen}}] = 2$ over $k_{\mathrm{gen}}$. -/
theorem finrank_quarticClassField_over_genusField2p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank (genusField2p p)
      (IntermediateField.extendScalars
        (genusField2p_le_quarticClassField p (e := e) (f_ne_zero_of_pell hp hef))) = 2 := by
  have htower := finrank_mul_finrank_extendScalars
    (genusField2p_le_quarticClassField p (e := e) (f_ne_zero_of_pell hp hef))
  rw [finrank_genusField2p hp hp2, finrank_quarticClassField hp hp2 hef] at htower; omega

/-! #### Galois groups $\mathrm{Gal}(K / \mathbb{Q}) \simeq D_4$ and
$\mathrm{Gal}(K / k) \simeq C_4$ -/

private noncomputable def quarticDefiningPoly (p : ℕ) (e : ℤ) : ℚ[X] :=
  X ^ 4 - C (2 * (e : ℚ)) * X ^ 2 + C ((p : ℚ))

private lemma quarticDefiningPoly_map_C {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    (quarticDefiningPoly p e).map (algebraMap ℚ ℂ) =
      (X - C (sqrtAlphaC e f)) * (X - C (-sqrtAlphaC e f)) *
        (X - C (sqrtAlphaConjC e f)) * (X - C (-sqrtAlphaConjC e f)) := by
  have hsum : C (alphaC e f) + C (alphaConjC e f) = C (2 * (e : ℂ)) := by
    rw [← map_add, alphaC_eq, alphaConjC_eq]; congr 1; ring
  have hprod : C (alphaC e f) * C (alphaConjC e f) = C ((p : ℂ)) := by
    rw [← map_mul, alphaC_def, alphaConjC_def, ← Complex.ofReal_mul,
      alphaReal_mul_alphaConjReal hef, Complex.ofReal_natCast]
  rw [quarticDefiningPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  have hc1 : algebraMap ℚ ℂ (2 * (e : ℚ)) = 2 * (e : ℂ) := by norm_cast
  have hc2 : algebraMap ℚ ℂ (p : ℚ) = (p : ℂ) := by norm_cast
  rw [hc1, hc2, ← hsum, ← hprod, ← sqrtAlphaC_sq, ← sqrtAlphaConjC_sq, map_pow, map_pow]
  simp only [map_neg]; ring

private lemma quarticClassField_isSplittingField {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    (quarticDefiningPoly p e).IsSplittingField ℚ (quarticClassField p e f) := by
  have hf := f_ne_zero_of_pell hp hef
  let z1K : quarticClassField p e f :=
    ⟨sqrtAlphaC e f, by rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let z2K : quarticClassField p e f :=
    ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  have hmapK : (quarticDefiningPoly p e).map (algebraMap ℚ (quarticClassField p e f)) =
      (X - C z1K) * (X - C (-z1K)) * (X - C z2K) * (X - C (-z2K)) := by
    apply Polynomial.map_injective (quarticClassField p e f).val.toRingHom
      (quarticClassField p e f).val.injective
    rw [Polynomial.map_map]
    change (quarticDefiningPoly p e).map (algebraMap ℚ ℂ) = _
    rw [quarticDefiningPoly_map_C hef]; simp [z1K, z2K, Polynomial.map_mul, Polynomial.map_sub]
  rw [isSplittingField_iff_intermediateField]
  refine ⟨hmapK ▸ (((Splits.X_sub_C z1K).mul (Splits.X_sub_C (-z1K))).mul
    (Splits.X_sub_C z2K)).mul (Splits.X_sub_C (-z2K)), le_antisymm le_top fun y _ => ?_⟩
  set R := IntermediateField.adjoin ℚ ((quarticDefiningPoly p e).rootSet (quarticClassField p e f))
  set S := R.map (quarticClassField p e f).val
  have hmonic : (quarticDefiningPoly p e).Monic := by rw [quarticDefiningPoly]; monicity!
  have hz1S : sqrtAlphaC e f ∈ S := by
    rw [IntermediateField.mem_map]
    exact ⟨z1K, subset_adjoin ℚ _ (by rw [hmonic.mem_rootSet, ← eval_map_algebraMap, hmapK]; simp),
      rfl⟩
  have hz2S : sqrtAlphaConjC e f ∈ S := by
    rw [IntermediateField.mem_map]
    exact ⟨z2K, subset_adjoin ℚ _ (by rw [hmonic.mem_rootSet, ← eval_map_algebraMap, hmapK]; simp),
      rfl⟩
  have hsq1 : alphaC e f ∈ S := by rw [← sqrtAlphaC_sq]; exact pow_mem hz1S 2
  have h2S : sqrtTwoC ∈ S := by
    rw [alphaC_eq] at hsq1
    have hdiv := div_mem (by simpa using sub_mem hsq1 (S.intCast_mem e)) (S.intCast_mem f)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hf)] at hdiv
  have hpS : sqrtPrimeC p ∈ S := by
    have hmem_prod := mul_mem hz1S hz2S
    rw [sqrtAlphaC_mul_sqrtAlphaConjC hef] at hmem_prod
    split_ifs at hmem_prod
    · exact hmem_prod
    · simpa using neg_mem hmem_prod
  have hKS : quarticClassField p e f ≤ S := by
    rw [quarticClassField_def, adjoin_le_iff]; rintro x (rfl | rfl)
    · rw [sqrtTwoPrimeC_def]; exact mul_mem h2S hpS
    · exact hz1S
  have hyS : (y : ℂ) ∈ S := hKS y.2
  rw [IntermediateField.mem_map] at hyS
  obtain ⟨w, hwR, hwy⟩ := hyS
  exact (Subtype.ext hwy : w = y) ▸ hwR

/-- For an odd prime $p = e^2 - 2f^2$, the quartic class field $K = k(\sqrt{\alpha})$ is Galois
over $\mathbb{Q}$. -/
theorem isGalois_quarticClassField_over_rat {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IsGalois ℚ (quarticClassField p e f) := by
  have _ := quarticClassField_isSplittingField hp hef
  have _ : Normal ℚ (quarticClassField p e f) :=
    Normal.of_isSplittingField (quarticDefiningPoly p e)
  exact IsGalois.mk

/-- Relative Galois property of $K = k(\sqrt{\alpha})$ over $k = \mathbb{Q}(\sqrt{2p})$. -/
theorem isGalois_quarticClassField_over_baseField {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IsGalois (baseField p)
      (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) := by
  let K := quarticClassField p e f
  let E := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  let _ : Algebra ↥(baseField p) ↥K :=
    (IntermediateField.inclusion (baseField_le_quarticClassField p e f)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ ↥(baseField p) ↥K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsGalois ℚ ↥K := isGalois_quarticClassField_over_rat hp hef
  have _ : IsGalois ↥(baseField p) ↥K := IsGalois.tower_top_of_isGalois ℚ ↥(baseField p) ↥K
  let eEK : ↥K ≃ₐ[↥(baseField p)] ↥E :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact eEK.transfer_galois.mp inferInstance

/-- Degree $[\mathbb{Q}(\sqrt{2}, \sqrt{\alpha}) : \mathbb{Q}] = 4$ for a prime $p = e^2 - 2f^2$. -/
theorem finrank_alphaSubfield {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank ℚ (alphaSubfield e f) = 4 := by
  have heq : alphaSubfield e f = sqrtTwoField ⊔ IntermediateField.adjoin ℚ {sqrtAlphaC e f} := by
    rw [alphaSubfield_def, sqrtTwoField_def, ← IntermediateField.adjoin_union]; congr 1
  have hx2 : (sqrtAlphaC e f) ^ 2 ∈ sqrtTwoField := by
    rw [sqrtAlphaC_sq, alphaC_eq]
    refine add_mem (sqrtTwoField.intCast_mem e) (mul_mem (sqrtTwoField.intCast_mem f) ?_)
    rw [sqrtTwoField_def]; exact subset_adjoin ℚ _ (by simp)
  have hxnot : sqrtAlphaC e f ∉ sqrtTwoField := fun h =>
    not_isSquare_alphaC_in_sqrtTwoField hp hef ⟨sqrtAlphaC e f, h, sqrtAlphaC_sq e f⟩
  rw [heq, sqrtTwoField.finrank_sup_adjoin_simple_eq_mul_two hx2 hxnot, finrank_sqrtTwoField]

private lemma minpoly_quarticDefiningPoly {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (z1K : quarticClassField p e f) (hz1 : (z1K : ℂ) = sqrtAlphaC e f) :
    minpoly ℚ z1K = quarticDefiningPoly p e := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have hfin_alpha : Module.finrank ℚ (alphaSubfield e f) = 4 := finrank_alphaSubfield hp hef
  have hadj_alpha : IntermediateField.adjoin ℚ {sqrtAlphaC e f} = alphaSubfield e f := by
    apply le_antisymm
    · rw [alphaSubfield_def]; exact adjoin.mono ℚ _ _ (by simp)
    · rw [alphaSubfield_def, adjoin_le_iff]
      rintro x (rfl | rfl)
      · have hz := mem_adjoin_simple_self ℚ (sqrtAlphaC e f)
        have hsq := pow_mem hz 2
        rw [sqrtAlphaC_sq, alphaC_eq] at hsq
        have hfC : (f : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hf
        have hmul : (f : ℂ) * sqrtTwoC ∈ IntermediateField.adjoin ℚ {sqrtAlphaC e f} := by
          simpa using sub_mem hsq ((IntermediateField.adjoin ℚ {sqrtAlphaC e f}).intCast_mem e)
        have hdiv := div_mem hmul ((IntermediateField.adjoin ℚ {sqrtAlphaC e f}).intCast_mem f)
        rwa [mul_div_cancel_left₀ _ hfC] at hdiv
      · exact mem_adjoin_simple_self ℚ (sqrtAlphaC e f)
  have hdeg4 : (minpoly ℚ z1K).natDegree = 4 := by
    have _ : FiniteDimensional ℚ (quarticClassField p e f) :=
      .of_finrank_pos (by rw [finrank_quarticClassField hp hp2 hef]; decide)
    have hint : IsIntegral ℚ z1K := Algebra.IsIntegral.isIntegral z1K
    rw [← IntermediateField.adjoin.finrank hint]
    have hmap_eq : (IntermediateField.adjoin ℚ {z1K}).map (quarticClassField p e f).val =
        alphaSubfield e f := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      change IntermediateField.adjoin ℚ {(z1K : ℂ)} = alphaSubfield e f
      rw [hz1, hadj_alpha]
    have hequiv : IntermediateField.adjoin ℚ {z1K} ≃ₐ[ℚ] alphaSubfield e f :=
      ((IntermediateField.adjoin ℚ {z1K}).equivMap (quarticClassField p e f).val).trans
        (IntermediateField.equivOfEq hmap_eq)
    rw [hequiv.toLinearEquiv.finrank_eq, hfin_alpha]
  have haeval : aeval z1K (quarticDefiningPoly p e) = 0 := by
    apply (quarticClassField p e f).val.injective
    have hval : ((quarticClassField p e f).val) (aeval z1K (quarticDefiningPoly p e)) =
        aeval (z1K : ℂ) (quarticDefiningPoly p e) :=
      (Polynomial.aeval_algHom_apply (quarticClassField p e f).val z1K _).symm
    change ((quarticClassField p e f).val) (aeval z1K (quarticDefiningPoly p e)) =
      ((quarticClassField p e f).val) 0
    rw [map_zero, hval, hz1, ← eval_map_algebraMap, quarticDefiningPoly_map_C hef]
    simp
  have hdvd : minpoly ℚ z1K ∣ quarticDefiningPoly p e := minpoly.dvd ℚ z1K haeval
  have hmonic_q : (quarticDefiningPoly p e).Monic := by
    rw [quarticDefiningPoly]; monicity!
  have hdeg_q : (quarticDefiningPoly p e).natDegree = 4 := by
    rw [quarticDefiningPoly]
    compute_degree!
  have _ : FiniteDimensional ℚ (quarticClassField p e f) :=
    .of_finrank_pos (by rw [finrank_quarticClassField hp hp2 hef]; decide)
  exact (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral z1K)) hmonic_q hdvd (by omega)).symm

private lemma exists_conj_aut_quarticClassField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (z1K z2K sq2K sqpK : quarticClassField p e f)
    (hz1 : (z1K : ℂ) = sqrtAlphaC e f) (hz2 : (z2K : ℂ) = sqrtAlphaConjC e f)
    (hsq2 : (sq2K : ℂ) = sqrtTwoC) (hsqp : (sqpK : ℂ) = sqrtPrimeC p) :
    ∃ τ₀ : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f,
      τ₀ z1K = z2K ∧ τ₀ sq2K = -sq2K ∧ (τ₀ sqpK = sqpK ∨ τ₀ sqpK = -sqpK) := by
  let K := quarticClassField p e f
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have _ : FiniteDimensional ℚ K :=
    .of_finrank_pos (by rw [finrank_quarticClassField hp hp2 hef]; decide)
  have hgal : IsGalois ℚ K := isGalois_quarticClassField_over_rat hp hef
  have hsplits : ∀ x : K, ((minpoly ℚ x).map (algebraMap ℚ K)).Splits := hgal.to_normal.splits
  have hz2_aeval : aeval z2K (minpoly ℚ z1K) = 0 := by
    rw [minpoly_quarticDefiningPoly hp hp2 hef z1K hz1]
    apply K.val.injective
    have hval : K.val (aeval z2K (quarticDefiningPoly p e)) =
        aeval (z2K : ℂ) (quarticDefiningPoly p e) :=
      (Polynomial.aeval_algHom_apply K.val z2K _).symm
    change K.val (aeval z2K (quarticDefiningPoly p e)) = K.val 0
    rw [map_zero, hval, hz2, ← eval_map_algebraMap, quarticDefiningPoly_map_C hef]; simp
  obtain ⟨φ_τ, hφ_τ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, hsplits x⟩) hz2_aeval
  let τ₀ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective φ_τ (φ_τ.normal_bijective ℚ K K)
  have hτ₀_z1 : τ₀ z1K = z2K := hφ_τ
  have hτ₀_sq2 : τ₀ sq2K = -sq2K := by
    have hz1sq : z1K ^ 2 = (e : K) + (f : K) * sq2K := Subtype.ext (by
      change (z1K : ℂ) ^ 2 = (e : ℂ) + (f : ℂ) * (sq2K : ℂ)
      rw [hz1, hsq2, sqrtAlphaC_sq, alphaC_eq])
    have h1 := congrArg (fun x : K => τ₀ x) hz1sq
    rw [map_pow, hτ₀_z1, map_add, map_mul, map_intCast, map_intCast] at h1
    have hz2sq : z2K ^ 2 = (e : K) - (f : K) * sq2K := Subtype.ext (by
      change (z2K : ℂ) ^ 2 = (e : ℂ) - (f : ℂ) * (sq2K : ℂ)
      rw [hz2, hsq2, sqrtAlphaConjC_sq, alphaConjC_eq])
    rw [hz2sq] at h1
    apply mul_left_cancel₀ (a := (f : K))
      (fun h0 => hf (Int.cast_eq_zero.mp (congrArg Subtype.val h0)))
    linear_combination -h1
  exact ⟨τ₀, hτ₀_z1, hτ₀_sq2, τ₀.apply_eq_or_eq_neg_of_sq_eq (R := ℤ) (c := p) (Subtype.ext (by
    change (sqpK : ℂ) ^ 2 = _; rw [hsqp, sqrtPrimeC_sq]; simp))⟩

private lemma exists_alpha_reflection_quarticClassField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (z1K sq2K sqpK : quarticClassField p e f)
    (hz1 : (z1K : ℂ) = sqrtAlphaC e f) (hsq2 : (sq2K : ℂ) = sqrtTwoC)
    (hsqp : (sqpK : ℂ) = sqrtPrimeC p) :
    ∃ c : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f,
      c sqpK = -sqpK ∧ c sq2K = sq2K ∧ c z1K = z1K := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have hAK : alphaSubfield e f ≤ quarticClassField p e f :=
    alphaSubfield_le_quarticClassField p (e := e) hf
  let AK := IntermediateField.extendScalars hAK
  have hfinAK : Module.finrank (alphaSubfield e f) AK = 2 := by
    have htower := finrank_mul_finrank_extendScalars hAK
    have h8 : Module.finrank ℚ (quarticClassField p e f) = 8 :=
      finrank_quarticClassField hp hp2 hef
    rw [finrank_alphaSubfield hp hef, h8] at htower
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) htower
  let sqpAK : AK := ⟨sqpK.1, sqpK.2⟩
  have hsq2A : sqrtTwoC ∈ alphaSubfield e f := by
    rw [alphaSubfield_def]; exact subset_adjoin ℚ _ (by simp)
  have hz1A : sqrtAlphaC e f ∈ alphaSubfield e f := by
    rw [alphaSubfield_def]; exact subset_adjoin ℚ _ (by simp)
  have hsqpAK_sq : sqpAK ^ 2 = algebraMap (alphaSubfield e f) AK
      ⟨(p : ℂ), (alphaSubfield e f).natCast_mem p⟩ := by
    apply Subtype.ext; change (sqpK : ℂ) ^ 2 = (p : ℂ); rw [hsqp, sqrtPrimeC_sq]
  have hsqpAK_top : (alphaSubfield e f)⟮sqpAK⟯ = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    set M := ((alphaSubfield e f)⟮sqpAK⟯.map AK.val).restrictScalars ℚ
    have hKM : quarticClassField p e f ≤ M := by
      rw [quarticClassField_eq_adjoin_genus p hf, adjoin_le_iff]
      rintro w (rfl | rfl | rfl) <;>
        change _ ∈ (alphaSubfield e f)⟮sqpAK⟯.map AK.val <;>
        rw [IntermediateField.mem_map]
      · exact ⟨algebraMap _ AK ⟨sqrtTwoC, hsq2A⟩, IntermediateField.algebraMap_mem _ _, rfl⟩
      · exact ⟨sqpAK, mem_adjoin_simple_self _ sqpAK, hsqp⟩
      · exact ⟨algebraMap _ AK ⟨sqrtAlphaC e f, hz1A⟩, IntermediateField.algebraMap_mem _ _, rfl⟩
    have hyM : (y : ℂ) ∈ (alphaSubfield e f)⟮sqpAK⟯.map AK.val := hKM y.2
    rw [IntermediateField.mem_map] at hyM
    obtain ⟨u, hu, huy⟩ := hyM
    exact (Subtype.ext huy : u = y) ▸ hu
  obtain ⟨cAK, hcAK_sqp⟩ :=
    TauCeti.exists_algEquiv_apply_eq_neg_of_sq_eq hfinAK hsqpAK_top hsqpAK_sq
  let c : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f :=
    { toFun := fun x => ⟨(cAK ⟨x.1, x.2⟩).1, (cAK ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨(cAK.symm ⟨x.1, x.2⟩).1, (cAK.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (cAK.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (cAK.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (cAK.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (cAK.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun q => Subtype.ext (congrArg Subtype.val
        (cAK.commutes (algebraMap ℚ (alphaSubfield e f) q))) }
  have hc_alpha : ∀ x : alphaSubfield e f, c ⟨x.1, hAK x.2⟩ = ⟨x.1, hAK x.2⟩ := fun x =>
    Subtype.ext (congrArg Subtype.val (cAK.commutes x))
  refine ⟨c, Subtype.ext (congrArg Subtype.val hcAK_sqp), ?_, ?_⟩
  · rw [show sq2K = ⟨sqrtTwoC, hAK hsq2A⟩ from Subtype.ext hsq2]
    exact hc_alpha ⟨sqrtTwoC, hsq2A⟩
  · rw [show z1K = ⟨sqrtAlphaC e f, hAK hz1A⟩ from Subtype.ext hz1]
    exact hc_alpha ⟨sqrtAlphaC e f, hz1A⟩

private lemma adjoin_sq2_sqp_z1_eq_top {p : ℕ} {e f : ℤ} (hf : f ≠ 0)
    (sq2K sqpK z1K : quarticClassField p e f)
    (hsq2 : (sq2K : ℂ) = sqrtTwoC) (hsqp : (sqpK : ℂ) = sqrtPrimeC p)
    (hz1 : (z1K : ℂ) = sqrtAlphaC e f) :
    IntermediateField.adjoin ℚ ({sq2K, sqpK, z1K} : Set (quarticClassField p e f)) = ⊤ := by
  apply eq_top_iff.mpr; intro y _
  have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtAlphaC e f} := by
    rw [← quarticClassField_eq_adjoin_genus p hf]; exact y.2
  have hmap : (IntermediateField.adjoin ℚ
      ({sq2K, sqpK, z1K} : Set (quarticClassField p e f))).map (quarticClassField p e f).val =
      IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtAlphaC e f} := by
    rw [IntermediateField.adjoin_map]; congr 1; ext w; simp [hsq2, hsqp, hz1]
  have hyM : y.1 ∈ (IntermediateField.adjoin ℚ
      ({sq2K, sqpK, z1K} : Set (quarticClassField p e f))).map (quarticClassField p e f).val :=
    hmap.symm ▸ hyC
  rw [IntermediateField.mem_map] at hyM
  obtain ⟨w, hw, hwy⟩ := hyM
  exact (Subtype.ext hwy : w = y) ▸ hw

private lemma fix_baseField_of_sq2_sqp_neg {p : ℕ} {e f : ℤ}
    {sq2K sqpK : quarticClassField p e f} (hsq2 : (sq2K : ℂ) = sqrtTwoC)
    (hsqp : (sqpK : ℂ) = sqrtPrimeC p)
    (σ : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f)
    (hσ_sq2 : σ sq2K = -sq2K) (hσ_sqp : σ sqpK = -sqpK) :
    ∀ x : baseField p,
      σ ⟨x.1, baseField_le_quarticClassField p e f x.2⟩ =
        ⟨x.1, baseField_le_quarticClassField p e f x.2⟩ := by
  let Ffix : IntermediateField ℚ ℂ :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).map (quarticClassField p e f).val
  have hgen_mem : sqrtTwoPrimeC p ∈ Ffix := by
    rw [IntermediateField.mem_map]
    refine ⟨sq2K * sqpK, ?_, by
      change (sq2K : ℂ) * (sqpK : ℂ) = _; rw [hsq2, hsqp, sqrtTwoPrimeC_def]⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hfix1 : σ (sq2K * sqpK) = sq2K * sqpK := by
      rw [map_mul, hσ_sq2, hσ_sqp, neg_mul_neg]
    have hpow : ∀ n : ℕ, (σ ^ n) (sq2K * sqpK) = sq2K * sqpK := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix1]
    cases k with
    | ofNat n => exact hpow n
    | negSucc n =>
      rw [zpow_negSucc]; exact (AlgEquiv.symm_apply_eq (σ ^ (n + 1))).mpr (hpow (n + 1)).symm
  have hbase_le : baseField p ≤ Ffix := by rw [baseField_def, adjoin_simple_le_iff]; exact hgen_mem
  intro x
  have hxF : x.1 ∈ Ffix := hbase_le x.2
  rw [IntermediateField.mem_map] at hxF
  obtain ⟨u, hu, hux⟩ := hxF
  rw [IntermediateField.mem_fixedField_iff] at hu
  have hu_eq : u = ⟨x.1, baseField_le_quarticClassField p e f x.2⟩ := Subtype.ext hux
  rw [← hu_eq]; exact hu σ (Subgroup.mem_zpowers σ)

/-- Explicit dihedral generators `t, c` of $\mathrm{Gal}(K / \mathbb{Q}) \simeq D_4$ for an odd
prime $p = e^2 - 2f^2$, fixing $\mathbb{Q}(\sqrt{2p})$ under `t * c` and acting explicitly on
$\sqrt{2}, \sqrt{p}, \sqrt{\alpha}, \sqrt{\alpha'}$. -/
theorem exists_quartic_d4_generators {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    ∃ t c : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f,
      let z1K : quarticClassField p e f :=
        ⟨sqrtAlphaC e f, by rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
      let z2K : quarticClassField p e f :=
        ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef (f_ne_zero_of_pell hp hef)⟩
      let sq2K : quarticClassField p e f :=
        ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p (f_ne_zero_of_pell hp hef)⟩
      let sqpK : quarticClassField p e f :=
        ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p (f_ne_zero_of_pell hp hef)⟩
      t * t = 1 ∧ c * c = 1 ∧ t ≠ 1 ∧ c ≠ 1 ∧ orderOf (t * c) = 4 ∧
        Subgroup.closure
          ({t, c} : Set (quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f)) = ⊤ ∧
        (∀ x : baseField p,
          (t * c) ⟨x.1, baseField_le_quarticClassField p e f x.2⟩ =
            ⟨x.1, baseField_le_quarticClassField p e f x.2⟩) ∧
        (c sq2K = sq2K ∧ c sqpK = -sqpK ∧ c z1K = z1K ∧ c z2K = -z2K) ∧
        (t sq2K = -sq2K ∧ t sqpK = sqpK ∧ t z1K = z2K ∧ t z2K = z1K) ∧
        ((t * c) sq2K = -sq2K ∧ (t * c) sqpK = -sqpK ∧
          (t * c) z1K = z2K ∧ (t * c) z2K = -z1K) := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have _ : FiniteDimensional ℚ (quarticClassField p e f) :=
    .of_finrank_pos (by rw [finrank_quarticClassField hp hp2 hef]; decide)
  have _ : IsGalois ℚ (quarticClassField p e f) := isGalois_quarticClassField_over_rat hp hef
  have hcardK : Nat.card (quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f) = 8 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_quarticClassField hp hp2 hef]
  let z1K : quarticClassField p e f :=
    ⟨sqrtAlphaC e f, by rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let z2K : quarticClassField p e f :=
    ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  let sq2K : quarticClassField p e f := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let sqpK : quarticClassField p e f := ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p hf⟩
  obtain ⟨τ₀, hτ₀_z1, hτ₀_sq2, hτ₀_sqp_or⟩ :=
    exists_conj_aut_quarticClassField hp hp2 hef z1K z2K sq2K sqpK rfl rfl rfl rfl
  obtain ⟨c, hc_sqp, hc_sq2, hc_z1⟩ :=
    exists_alpha_reflection_quarticClassField hp hp2 hef z1K sq2K sqpK rfl rfl rfl
  have hz12_prod : z1K * z2K = if 0 ≤ e then sqpK else -sqpK := by
    apply Subtype.ext; change sqrtAlphaC e f * sqrtAlphaConjC e f = _
    rw [sqrtAlphaC_mul_sqrtAlphaConjC hef]; split_ifs <;> rfl
  have hz1_ne : z1K ≠ 0 := fun h0 => by
    have hprod0 : z1K * z2K = 0 := by rw [h0, zero_mul]
    rw [hz12_prod] at hprod0; split_ifs at hprod0
    · exact sqrtPrimeC_ne_zero hp.pos (congrArg Subtype.val hprod0)
    · exact sqrtPrimeC_ne_zero hp.pos (neg_eq_zero.mp (congrArg Subtype.val hprod0))
  have hz2_ne : z2K ≠ 0 := fun h0 => by
    have hprod0 : z1K * z2K = 0 := by rw [h0, mul_zero]
    rw [hz12_prod] at hprod0; split_ifs at hprod0
    · exact sqrtPrimeC_ne_zero hp.pos (congrArg Subtype.val hprod0)
    · exact sqrtPrimeC_ne_zero hp.pos (neg_eq_zero.mp (congrArg Subtype.val hprod0))
  have hK_gen := adjoin_sq2_sqp_z1_eq_top hf sq2K sqpK z1K rfl rfl rfl
  have hc_z2 : c z2K = -z2K := by
    apply mul_left_cancel₀ hz1_ne
    have h1 : z1K * c z2K = c (z1K * z2K) := by rw [map_mul, hc_z1]
    have h2 : c (if 0 ≤ e then sqpK else -sqpK) = -(if 0 ≤ e then sqpK else -sqpK) := by
      split_ifs <;> simp [hc_sqp]
    rw [h1, hz12_prod, h2, ← hz12_prod]; ring
  have hc_sq : c * c = 1 := by
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hK_gen ?_
    rintro x (rfl | rfl | rfl) <;> simp [AlgEquiv.mul_apply, hc_sq2, hc_sqp, hc_z1]
  have hc_ne1 : c ≠ 1 := fun h1 => by
    have hC : -sqrtPrimeC p = sqrtPrimeC p :=
      congrArg Subtype.val (by simpa [hc_sqp] using congrArg (fun φ => φ sqpK) h1)
    exact sqrtPrimeC_ne_zero hp.pos (by linear_combination -hC / 2)
  let σ := if τ₀ sqpK = -sqpK then τ₀ else τ₀ * c
  have hσ_sq2 : σ sq2K = -sq2K := by
    dsimp [σ]; split_ifs <;> simp [AlgEquiv.mul_apply, hτ₀_sq2, hc_sq2]
  have hσ_sqp : σ sqpK = -sqpK := by
    dsimp [σ]; split_ifs with h
    · exact h
    · simp [AlgEquiv.mul_apply, hτ₀_sqp_or.resolve_right h, hc_sqp]
  have hσ_z1 : σ z1K = z2K := by
    dsimp [σ]; split_ifs <;> simp [AlgEquiv.mul_apply, hτ₀_z1, hc_z1]
  have hσ_z2 : σ z2K = -z1K := by
    apply mul_left_cancel₀ hz2_ne
    have h1 : z2K * σ z2K = σ (z1K * z2K) := by rw [map_mul, hσ_z1]
    have h2 : σ (if 0 ≤ e then sqpK else -sqpK) = -(if 0 ≤ e then sqpK else -sqpK) := by
      split_ifs <;> simp [hσ_sqp]
    rw [h1, hz12_prod, h2, ← hz12_prod]; ring
  have hσ2_sq2 : (σ ^ 2) sq2K = sq2K := by
    rw [sq, AlgEquiv.mul_apply, hσ_sq2, map_neg, hσ_sq2, neg_neg]
  have hσ2_sqp : (σ ^ 2) sqpK = sqpK := by
    rw [sq, AlgEquiv.mul_apply, hσ_sqp, map_neg, hσ_sqp, neg_neg]
  have hσ2_z1 : (σ ^ 2) z1K = -z1K := by rw [sq, AlgEquiv.mul_apply, hσ_z1, hσ_z2]
  have hσ4 : σ ^ 4 = 1 := by
    have h4 : σ ^ 4 = (σ ^ 2) * (σ ^ 2) := by group
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hK_gen ?_
    rintro x (rfl | rfl | rfl)
    · rw [h4, AlgEquiv.mul_apply, hσ2_sq2, hσ2_sq2]
    · rw [h4, AlgEquiv.mul_apply, hσ2_sqp, hσ2_sqp]
    · rw [h4, AlgEquiv.mul_apply, hσ2_z1, map_neg, hσ2_z1, neg_neg]
  have hσ_ord : orderOf σ = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hσ4 fun q hq hqdvd => ?_
    have hq2 : q = 2 := by
      have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hqdvd
      have hge := hq.two_le
      interval_cases q
      · rfl
      · exfalso; norm_num at hqdvd
      · exfalso; exact (by decide : ¬ Nat.Prime 4) hq
    subst hq2; norm_num; intro h2
    have hzC : -sqrtAlphaC e f = sqrtAlphaC e f :=
      congrArg Subtype.val (by simpa [hσ2_z1] using congrArg (fun φ => φ z1K) h2)
    exact hz1_ne (Subtype.ext (by change sqrtAlphaC e f = 0; linear_combination -hzC / 2))
  let t := σ * c
  have htc : t * c = σ := by simp [t, mul_assoc, hc_sq]
  have ht_sq2 : t sq2K = -sq2K := by simp [t, AlgEquiv.mul_apply, hc_sq2, hσ_sq2]
  have ht_sqp : t sqpK = sqpK := by simp [t, AlgEquiv.mul_apply, hc_sqp, hσ_sqp]
  have ht_z1 : t z1K = z2K := by simp [t, AlgEquiv.mul_apply, hc_z1, hσ_z1]
  have ht_z2 : t z2K = z1K := by simp [t, AlgEquiv.mul_apply, hc_z2, hσ_z2]
  have ht_sq : t * t = 1 := by
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hK_gen ?_
    rintro x (rfl | rfl | rfl) <;> simp [AlgEquiv.mul_apply, ht_sq2, ht_sqp, ht_z1, ht_z2]
  have ht_ne1 : t ≠ 1 := fun h1 => by
    have hC : -sqrtTwoC = sqrtTwoC :=
      congrArg Subtype.val (by simpa [ht_sq2] using congrArg (fun φ => φ sq2K) h1)
    exact sqrtTwoC_ne_zero (by linear_combination -hC / 2)
  have hclosure : Subgroup.closure
      ({t, c} : Set (quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f)) = ⊤ := by
    have hord' : orderOf (t * c) = 4 := htc ▸ hσ_ord
    have hinj := TauCeti.dihedralHom_injective ht_sq hc_sq ht_ne1 hc_ne1 hord'
    let f := TauCeti.dihedralHom ht_sq hc_sq (hord' ▸ pow_orderOf_eq_one (t * c))
    have hcard_range : Nat.card ↥f.range = 8 := by
      have heq : ↥f.range ≃ DihedralGroup 4 := (Equiv.ofInjective f hinj).symm
      rw [Nat.card_congr heq, DihedralGroup.nat_card]
    rw [← TauCeti.range_dihedralHom ht_sq hc_sq (hord' ▸ pow_orderOf_eq_one (t * c))]
    exact Subgroup.eq_top_of_card_eq _ (hcard_range.trans hcardK.symm)
  exact ⟨t, c, ht_sq, hc_sq, ht_ne1, hc_ne1, htc ▸ hσ_ord, hclosure,
    htc ▸ fix_baseField_of_sq2_sqp_neg rfl rfl σ hσ_sq2 hσ_sqp,
    ⟨hc_sq2, hc_sqp, hc_z1, hc_z2⟩, ⟨ht_sq2, ht_sqp, ht_z1, ht_z2⟩,
    ⟨htc ▸ hσ_sq2, htc ▸ hσ_sqp, htc ▸ hσ_z1, htc ▸ hσ_z2⟩⟩

private lemma exists_quartic_involutions {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    ∃ s t : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f,
      s * s = 1 ∧ t * t = 1 ∧ s ≠ 1 ∧ t ≠ 1 ∧
      orderOf (s * t) = 4 ∧
      Subgroup.closure ({s, t} : Set (quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f)) = ⊤ ∧
      (∀ x : baseField p,
        (s * t) ⟨x.1, baseField_le_quarticClassField p e f x.2⟩ =
          ⟨x.1, baseField_le_quarticClassField p e f x.2⟩) := by
  obtain ⟨t, c, ht_sq, hc_sq, ht_ne1, hc_ne1, hord, hclos, hfix, -⟩ :=
    exists_quartic_d4_generators hp hp2 hef
  exact ⟨t, c, ht_sq, hc_sq, ht_ne1, hc_ne1, hord, hclos, hfix⟩

/-- Explicit order-4 automorphism $\sigma$ of $K = k(\sqrt{\alpha})$ fixing
$k = \mathbb{Q}(\sqrt{2p})$ and acting on the canonical generators (for $e \ge 0$) by
$\sigma(\sqrt{2}) = -\sqrt{2}$, $\sigma(\sqrt{p}) = -\sqrt{p}$,
$\sigma(\sqrt{\alpha}) = \sqrt{\alpha'}$, and $\sigma(\sqrt{\alpha'}) = -\sqrt{\alpha}$. -/
theorem exists_c4_generator_quarticClassField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (_ : 0 ≤ e) :
    ∃ σ : quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f,
      orderOf σ = 4 ∧
      (∀ x : baseField p,
        σ ⟨x.1, baseField_le_quarticClassField p e f x.2⟩ =
          ⟨x.1, baseField_le_quarticClassField p e f x.2⟩) ∧
      (σ ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p (f_ne_zero_of_pell hp hef)⟩ : ℂ) =
        -sqrtTwoC ∧
      (σ ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p (f_ne_zero_of_pell hp hef)⟩ : ℂ) =
        -sqrtPrimeC p ∧
      (σ ⟨sqrtAlphaC e f,
        by rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩ : ℂ) =
        sqrtAlphaConjC e f ∧
      (σ ⟨sqrtAlphaConjC e f,
        sqrtAlphaConjC_mem_quarticClassField hef (f_ne_zero_of_pell hp hef)⟩ : ℂ) =
        -sqrtAlphaC e f := by
  obtain ⟨t, c, -, -, -, -, hord, -, hfix, -, -, hσ_sq2, hσ_sqp, hσ_z1, hσ_z2⟩ :=
    exists_quartic_d4_generators hp hp2 hef
  exact ⟨t * c, hord, hfix, congrArg Subtype.val hσ_sq2, congrArg Subtype.val hσ_sqp,
    congrArg Subtype.val hσ_z1, congrArg Subtype.val hσ_z2⟩

/-- Explicit isomorphism $\mathrm{Gal}(K / \mathbb{Q}) \simeq D_4$ (`DihedralGroup 4`) for an odd
prime $p = e^2 - 2f^2$. -/
theorem nonempty_galoisGroup_quarticClassField_over_rat_equiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Nonempty ((quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f) ≃* DihedralGroup 4) := by
  obtain ⟨s, t, hs, ht, hs1, ht1, hord, hgen, -⟩ := exists_quartic_involutions hp hp2 hef
  exact ⟨(TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hord hgen).symm⟩

/-- Explicit `MulEquiv` $\mathrm{Gal}(K / \mathbb{Q}) \simeq* \mathrm{DihedralGroup}\ 4$. -/
noncomputable def galoisGroupQuarticClassFieldOverRatEquiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    (quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f) ≃* DihedralGroup 4 :=
  Classical.choice (nonempty_galoisGroup_quarticClassField_over_rat_equiv hp hp2 hef)

/-- Explicit cyclic Galois group isomorphism $\mathrm{Gal}(K / k) \simeq C_4$ over
$k = \mathbb{Q}(\sqrt{2p})$. -/
theorem nonempty_galoisGroup_quarticClassField_over_baseField_equiv
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Nonempty
      ((IntermediateField.extendScalars (baseField_le_quarticClassField p e f) ≃ₐ[baseField p]
          IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) ≃*
        Multiplicative (ZMod 4)) := by
  let E := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  have _ : FiniteDimensional (baseField p) E :=
    .of_finrank_pos (by rw [finrank_quarticClassField_over_baseField hp hp2 hef]; decide)
  have _ : IsGalois (baseField p) E := isGalois_quarticClassField_over_baseField hp hef
  have hcardE : Nat.card (E ≃ₐ[baseField p] E) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_quarticClassField_over_baseField hp hp2 hef]
  obtain ⟨s, t, -, -, -, -, hord, -, hfix⟩ := exists_quartic_involutions hp hp2 hef
  let σ0 := s * t
  let σE : E ≃ₐ[baseField p] E :=
    { toFun := fun x => ⟨(σ0 ⟨x.1, x.2⟩).1, (σ0 ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨(σ0.symm ⟨x.1, x.2⟩).1, (σ0.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (σ0.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (σ0.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (σ0.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (σ0.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun b => Subtype.ext (congrArg Subtype.val (hfix b)) }
  let ι : (E ≃ₐ[baseField p] E) →* (quarticClassField p e f ≃ₐ[ℚ] quarticClassField p e f) :=
    { toFun := fun φ =>
        { toFun := fun x => ⟨(φ ⟨x.1, x.2⟩).1, (φ ⟨x.1, x.2⟩).2⟩
          invFun := fun x => ⟨(φ.symm ⟨x.1, x.2⟩).1, (φ.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y =>
            Subtype.ext (congrArg Subtype.val (φ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y =>
            Subtype.ext (congrArg Subtype.val (φ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun q => Subtype.ext (congrArg Subtype.val
            (φ.commutes (algebraMap ℚ (baseField p) q))) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hι_inj : Function.Injective ι := fun φ ψ h => by
    ext x; exact congrArg Subtype.val (AlgEquiv.congr_fun h ⟨x.1, x.2⟩)
  have hordE : orderOf σE = 4 := by
    have hι_σ : ι σE = σ0 := by ext x; rfl
    rw [← orderOf_injective ι hι_inj σE, hι_σ, hord]
  have hgenE : Subgroup.zpowers σE = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hordE, hcardE])
  exact ⟨(zmodMulEquivOfGenerator (fun x => hgenE ▸ Subgroup.mem_top x) hcardE).symm⟩

/-- Explicit `MulEquiv`
$\mathrm{Gal}(K / k) \simeq* \mathrm{Multiplicative}\ (\mathrm{ZMod}\ 4)$. -/
noncomputable def galoisGroupQuarticClassFieldOverBaseFieldEquiv
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    (IntermediateField.extendScalars (baseField_le_quarticClassField p e f) ≃ₐ[baseField p]
        IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) ≃*
      Multiplicative (ZMod 4) :=
  Classical.choice (nonempty_galoisGroup_quarticClassField_over_baseField_equiv hp hp2 hef)

/-- The quartic class field $K = k(\sqrt{\alpha})$ is an abelian (cyclic) Galois extension of
$k = \mathbb{Q}(\sqrt{2p})$. -/
theorem isAbelianGalois_quarticClassField_over_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IsAbelianGalois (baseField p)
      (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) := by
  have _ : IsGalois (baseField p)
      (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) :=
    isGalois_quarticClassField_over_baseField hp hef
  obtain ⟨eqv⟩ := nonempty_galoisGroup_quarticClassField_over_baseField_equiv hp hp2 hef
  have _ : IsCyclic
      (IntermediateField.extendScalars (baseField_le_quarticClassField p e f) ≃ₐ[baseField p]
        IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) :=
    isCyclic_of_surjective eqv.symm eqv.symm.surjective
  exact IsAbelianGalois.of_isCyclic _ _

end Papers.arxiv_2510_10295

end
