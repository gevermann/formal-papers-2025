module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kojin, Shuhei Kuwahara, Michio Seto,
   "Indefinite structure of the Bergman kernel on the open unit disk", arXiv:2508.17698 (v1),
   https://arxiv.org/abs/2508.17698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17698.BirationalMaps

/-!
# Algebraic Rational-Map Carrier over $\mathrm{Frac}(\mathbb{C}[z_1, z_2])$

Formalizes the algebraic rational-map representation over $\mathrm{Frac}(\mathbb{C}[z_1, z_2])$
underlying Remark 3.4 (Section 3, lines 487–492) and Section 5 of Kenta Kojin, Shuhei Kuwahara,
and Michio Seto, *Indefinite structure of the Bergman kernel on the open unit disk*
(`arXiv:2508.17698v1`, `seto_20250822_arxiv.tex`):

- Function-field coordinate carrier `RatCoord` ($\mathrm{Frac}(\mathbb{C}[z_1, z_2])$) and
  two-component rational map carrier `C2RatMap` ($\mathbb{C}^2 \dashrightarrow \mathbb{C}^2$).
- Local regularity predicates `IsCoordRegularAt` and `IsRatMapRegularAt`, coordinate and map
  evaluation `evalCoord` and `evalRatMap`, and ring-homomorphism compatibility of `evalCoord` on
  regular rational coordinates.
- Algebraic birational lift `rudinPhiRatMap` of `rudinPhi` / `biratMap`, agreement on the regular
  locus $\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$, and polar locus
  witnesses inside $\Omega$ for every nonzero $\mathbf{a} \in \Omega$.

## Main declarations

* `RatCoord`, `C2RatMap`, `IsCoordRegularAt`, `IsRatMapRegularAt`: rational function coordinates,
  rational maps $\mathbb{C}^2 \dashrightarrow \mathbb{C}^2$, and regularity predicates.
* `evalCoord`, `evalCoord_eq_div`, `evalRatMap`: well-defined evaluation of rational coordinates
  and maps at regular points.
* `rudinDenomPoly`, `rudinNumPoly`, `rudinPhiRatMap`, `isRatMapRegularAt_rudinPhiRatMap`,
  `evalRatMap_rudinPhiRatMap`, `evalRatMap_rudinPhiRatMap_eq_biratMap`,
  `exists_mem_omegaBall_not_isRatMapRegularAt_rudinPhiRatMap`: algebraic rational lift of
  $\varphi_{\mathbf{a}}$ and Remark 3.4 non-everywhere-regularity on $\Omega$.

## Source correspondence

* Section 3, lines 487–492 (Remark 3.4): `RatCoord`, `C2RatMap`, `IsCoordRegularAt`,
  `IsRatMapRegularAt`, `evalCoord`, `evalRatMap`, `rudinPhiRatMap`,
  `isRatMapRegularAt_rudinPhiRatMap`, `evalRatMap_rudinPhiRatMap`,
  `exists_mem_omegaBall_not_isRatMapRegularAt_rudinPhiRatMap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2508_17698

/-! ### Algebraic Rational-Map Carrier over $\mathrm{Frac}(\mathbb{C}[z_1, z_2])$ -/

/-- The field of rational functions in two complex variables
$\mathrm{Frac}(\mathbb{C}[z_1, z_2])$. -/
abbrev RatCoord : Type := FractionRing (MvPolynomial (Fin 2) ℂ)

/-- Rational maps $\mathbb{C}^2 \dashrightarrow \mathbb{C}^2$, represented by pairs of elements of
$\mathrm{Frac}(\mathbb{C}[z_1, z_2])$. -/
abbrev C2RatMap : Type := Fin 2 → RatCoord

/-- A rational coordinate function $f \in \mathrm{Frac}(\mathbb{C}[z_1, z_2])$ is regular at
$\mathbf{z} \in \mathbb{C}^2$ if $f = p / q$ for polynomials $p, q \in \mathbb{C}[z_1, z_2]$ with
$q(\mathbf{z}) \neq 0$. -/
def IsCoordRegularAt (f : RatCoord) (z : Fin 2 → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin 2) ℂ,
    MvPolynomial.eval z q ≠ 0 ∧
      f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
        algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q

/-- Definitional characterization of `IsCoordRegularAt`. -/
theorem isCoordRegularAt_def (f : RatCoord) (z : Fin 2 → ℂ) :
    IsCoordRegularAt f z ↔
      ∃ p q : MvPolynomial (Fin 2) ℂ,
        MvPolynomial.eval z q ≠ 0 ∧
          f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
            algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q := by rfl

@[simp, grind =]
theorem isCoordRegularAt_iff (f : RatCoord) (z : Fin 2 → ℂ) :
    IsCoordRegularAt f z ↔
      ∃ p q : MvPolynomial (Fin 2) ℂ,
        MvPolynomial.eval z q ≠ 0 ∧
          f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
            algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q := by rfl

/-- A rational map $F : \mathbb{C}^2 \dashrightarrow \mathbb{C}^2$ is regular at
$\mathbf{z} \in \mathbb{C}^2$ if both of its rational coordinates are regular at $\mathbf{z}$. -/
def IsRatMapRegularAt (F : C2RatMap) (z : Fin 2 → ℂ) : Prop :=
  ∀ i : Fin 2, IsCoordRegularAt (F i) z

/-- Definitional characterization of `IsRatMapRegularAt`. -/
theorem isRatMapRegularAt_def (F : C2RatMap) (z : Fin 2 → ℂ) :
    IsRatMapRegularAt F z ↔ ∀ i : Fin 2, IsCoordRegularAt (F i) z := by rfl

@[simp, grind =]
theorem isRatMapRegularAt_iff (F : C2RatMap) (z : Fin 2 → ℂ) :
    IsRatMapRegularAt F z ↔ ∀ i : Fin 2, IsCoordRegularAt (F i) z := by rfl

/-- Evaluation of a rational coordinate $f \in \mathrm{Frac}(\mathbb{C}[z_1, z_2])$ at
$\mathbf{z} \in \mathbb{C}^2$, equal to $p(\mathbf{z}) / q(\mathbf{z})$ for any representation
$f = p / q$ with $q(\mathbf{z}) \neq 0$. -/
def evalCoord (f : RatCoord) (z : Fin 2 → ℂ) : ℂ :=
  Classical.epsilon fun w : ℂ ↦
    ∃ p q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.eval z q ≠ 0 ∧
        f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
          algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q ∧
        w = MvPolynomial.eval z p / MvPolynomial.eval z q

/-- Definitional expansion of `evalCoord`. -/
theorem evalCoord_def (f : RatCoord) (z : Fin 2 → ℂ) :
    evalCoord f z =
      Classical.epsilon fun w : ℂ ↦
        ∃ p q : MvPolynomial (Fin 2) ℂ,
          MvPolynomial.eval z q ≠ 0 ∧
            f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
              algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q ∧
            w = MvPolynomial.eval z p / MvPolynomial.eval z q := by rfl

private lemma algebraMap_ratCoord_ne_zero_of_eval_ne_zero {z : Fin 2 → ℂ}
    {q : MvPolynomial (Fin 2) ℂ} (hq : MvPolynomial.eval z q ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) RatCoord)).mpr
    fun h0 ↦ hq (by rw [h0, map_zero])

/-- Well-definedness of `evalCoord`: whenever $f = p / q$ in `RatCoord` with
$q(\mathbf{z}) \neq 0$, `evalCoord f z` equals $p(\mathbf{z}) / q(\mathbf{z})$. -/
theorem evalCoord_eq_div {f : RatCoord} {z : Fin 2 → ℂ} {p q : MvPolynomial (Fin 2) ℂ}
    (hq : MvPolynomial.eval z q ≠ 0)
    (hf : f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p /
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q) :
    evalCoord f z = MvPolynomial.eval z p / MvPolynomial.eval z q := by
  have hex : ∃ w : ℂ, ∃ p' q' : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.eval z q' ≠ 0 ∧
        f = algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p' /
          algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord q' ∧
        w = MvPolynomial.eval z p' / MvPolynomial.eval z q' :=
    ⟨MvPolynomial.eval z p / MvPolynomial.eval z q, p, q, hq, hf, rfl⟩
  obtain ⟨p', q', hq', hf', hw'⟩ := Classical.epsilon_spec hex
  rw [evalCoord_def, hw']
  have hmul_alg := (div_eq_div_iff (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq')
    (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq)).mp (hf'.symm.trans hf)
  rw [← map_mul, ← map_mul] at hmul_alg
  have hmul_eval := congrArg (MvPolynomial.eval z)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) RatCoord hmul_alg)
  rw [map_mul, map_mul] at hmul_eval
  exact (div_eq_div_iff hq' hq).mpr hmul_eval

/-- Every polynomial $p \in \mathbb{C}[z_1, z_2]$ defines an everywhere-regular coordinate. -/
theorem isCoordRegularAt_algebraMap (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    IsCoordRegularAt (algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p) z := ⟨p, 1, by simp, by simp⟩

/-- `evalCoord` on an embedded polynomial agrees with `MvPolynomial.eval`. -/
theorem evalCoord_algebraMap (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    evalCoord (algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord p) z = MvPolynomial.eval z p := by
  simpa using evalCoord_eq_div (p := p) (q := 1) (by simp) (by simp)

@[simp, grind =]
theorem evalCoord_zero (z : Fin 2 → ℂ) : evalCoord 0 z = 0 := by
  simpa using evalCoord_algebraMap 0 z

@[simp, grind =]
theorem evalCoord_one (z : Fin 2 → ℂ) : evalCoord 1 z = 1 := by
  simpa using evalCoord_algebraMap 1 z

/-- Regularity of rational coordinates at $\mathbf{z}$ is closed under addition. -/
theorem IsCoordRegularAt.add {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) : IsCoordRegularAt (f + g) z := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hg
  refine ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [div_add_div _ _ (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq₁)
      (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq₂),
    map_add, map_mul, map_mul, map_mul]

/-- Regularity of rational coordinates at $\mathbf{z}$ is closed under negation. -/
theorem IsCoordRegularAt.neg {f : RatCoord} {z : Fin 2 → ℂ} (hf : IsCoordRegularAt f z) :
    IsCoordRegularAt (-f) z := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  exact ⟨-p, q, hq, by rw [map_neg, ← neg_div]⟩

/-- Regularity of rational coordinates at $\mathbf{z}$ is closed under subtraction. -/
theorem IsCoordRegularAt.sub {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) : IsCoordRegularAt (f - g) z :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Regularity of rational coordinates at $\mathbf{z}$ is closed under multiplication. -/
theorem IsCoordRegularAt.mul {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) : IsCoordRegularAt (f * g) z := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hg
  exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
    by rw [map_mul, map_mul, div_mul_div_comm]⟩

/-- Regularity of rational coordinates at $\mathbf{z}$ is closed under division when the
denominator evaluates to a nonzero value. -/
theorem IsCoordRegularAt.div {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) (hgz : evalCoord g z ≠ 0) :
    IsCoordRegularAt (f / g) z := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hq₂, hg_eq⟩ := hg
  have hp₂ : MvPolynomial.eval z p₂ ≠ 0 := fun hp0 ↦
    hgz (by rw [evalCoord_eq_div hq₂ hg_eq, hp0, zero_div])
  exact ⟨p₁ * q₂, q₁ * p₂, by rw [map_mul]; exact mul_ne_zero hq₁ hp₂,
    by rw [hg_eq, map_mul, map_mul, div_div_div_eq]⟩

/-- `evalCoord` is additive on regular rational coordinates. -/
theorem evalCoord_add {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) :
    evalCoord (f + g) z = evalCoord f z + evalCoord g z := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hg
  rw [evalCoord_eq_div (p := p₁ * q₂ + q₁ * p₂) (q := q₁ * q₂)
      (by rw [map_mul]; exact mul_ne_zero hq₁ hq₂)
      (by rw [div_add_div _ _ (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq₁)
        (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq₂), map_add, map_mul, map_mul, map_mul]),
    evalCoord_eq_div hq₁ rfl, evalCoord_eq_div hq₂ rfl,
    map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]

/-- `evalCoord` commutes with negation on regular rational coordinates. -/
theorem evalCoord_neg {f : RatCoord} {z : Fin 2 → ℂ} (hf : IsCoordRegularAt f z) :
    evalCoord (-f) z = -evalCoord f z := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  rw [evalCoord_eq_div hq (p := -p) (by rw [map_neg, ← neg_div]), evalCoord_eq_div hq rfl,
    map_neg, neg_div]

/-- `evalCoord` commutes with subtraction on regular rational coordinates. -/
theorem evalCoord_sub {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) :
    evalCoord (f - g) z = evalCoord f z - evalCoord g z := by
  rw [sub_eq_add_neg, evalCoord_add hf hg.neg, evalCoord_neg hg, sub_eq_add_neg]

/-- `evalCoord` is multiplicative on regular rational coordinates. -/
theorem evalCoord_mul {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) :
    evalCoord (f * g) z = evalCoord f z * evalCoord g z := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hg
  rw [evalCoord_eq_div (p := p₁ * p₂) (q := q₁ * q₂) (by rw [map_mul]; exact mul_ne_zero hq₁ hq₂)
      (by rw [map_mul, map_mul, div_mul_div_comm]),
    evalCoord_eq_div hq₁ rfl, evalCoord_eq_div hq₂ rfl, map_mul, map_mul, div_mul_div_comm]

/-- `evalCoord` commutes with division on regular rational coordinates with nonzero denominator
value. -/
theorem evalCoord_div {f g : RatCoord} {z : Fin 2 → ℂ}
    (hf : IsCoordRegularAt f z) (hg : IsCoordRegularAt g z) (hgz : evalCoord g z ≠ 0) :
    evalCoord (f / g) z = evalCoord f z / evalCoord g z := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hq₂, hg_eq⟩ := hg
  have hp₂ : MvPolynomial.eval z p₂ ≠ 0 := fun hp0 ↦
    hgz (by rw [evalCoord_eq_div hq₂ hg_eq, hp0, zero_div])
  rw [evalCoord_eq_div (p := p₁ * q₂) (q := q₁ * p₂) (by rw [map_mul]; exact mul_ne_zero hq₁ hp₂)
      (by rw [hg_eq, map_mul, map_mul, div_div_div_eq]),
    evalCoord_eq_div hq₁ rfl, evalCoord_eq_div hq₂ hg_eq, map_mul, map_mul, div_div_div_eq]

/-- Coordinatewise evaluation of $F : \mathbb{C}^2 \dashrightarrow \mathbb{C}^2$ at $\mathbf{z}$. -/
def evalRatMap (F : C2RatMap) (z : Fin 2 → ℂ) : Fin 2 → ℂ := fun i ↦ evalCoord (F i) z

/-- Definitional expansion of `evalRatMap`. -/
theorem evalRatMap_def (F : C2RatMap) (z : Fin 2 → ℂ) :
    evalRatMap F z = fun i ↦ evalCoord (F i) z := by rfl

@[simp, grind =]
theorem evalRatMap_apply (F : C2RatMap) (z : Fin 2 → ℂ) (i : Fin 2) :
    evalRatMap F z i = evalCoord (F i) z := by rfl

/-- Degree-$1$ multivariate polynomial $1 - \overline{a_0} X_0 + \overline{a_1} X_1 \in
\mathbb{C}[X_0, X_1]$ representing $1 - \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}$. -/
def rudinDenomPoly (a : Fin 2 → ℂ) : MvPolynomial (Fin 2) ℂ :=
  1 - MvPolynomial.C (conj (a 0)) * MvPolynomial.X 0 +
    MvPolynomial.C (conj (a 1)) * MvPolynomial.X 1

/-- Definitional expansion of `rudinDenomPoly`. -/
theorem rudinDenomPoly_def (a : Fin 2 → ℂ) :
    rudinDenomPoly a = 1 - MvPolynomial.C (conj (a 0)) * MvPolynomial.X 0 +
      MvPolynomial.C (conj (a 1)) * MvPolynomial.X 1 := by rfl

@[simp, grind =]
theorem eval_rudinDenomPoly (a z : Fin 2 → ℂ) :
    MvPolynomial.eval z (rudinDenomPoly a) = 1 - kInner z a := by
  rw [rudinDenomPoly_def, kInner_def]
  simp only [map_add, map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring

/-- Degree-$1$ multivariate polynomial representing the $i$-th numerator coordinate
$a_i - \frac{\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}{1 + s_{\mathbf{a}}} a_i -
s_{\mathbf{a}} z_i$ of `rudinPhi a`. -/
def rudinNumPoly (a : Fin 2 → ℂ) (i : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (a i) -
    MvPolynomial.C (a i / (1 + (sParam a : ℂ))) *
      (MvPolynomial.C (conj (a 0)) * MvPolynomial.X 0 -
        MvPolynomial.C (conj (a 1)) * MvPolynomial.X 1) -
    MvPolynomial.C (sParam a : ℂ) * MvPolynomial.X i

/-- Definitional expansion of `rudinNumPoly`. -/
theorem rudinNumPoly_def (a : Fin 2 → ℂ) (i : Fin 2) :
    rudinNumPoly a i =
      MvPolynomial.C (a i) -
        MvPolynomial.C (a i / (1 + (sParam a : ℂ))) *
          (MvPolynomial.C (conj (a 0)) * MvPolynomial.X 0 -
            MvPolynomial.C (conj (a 1)) * MvPolynomial.X 1) -
        MvPolynomial.C (sParam a : ℂ) * MvPolynomial.X i := by rfl

@[simp, grind =]
theorem eval_rudinNumPoly (a z : Fin 2 → ℂ) (i : Fin 2) :
    MvPolynomial.eval z (rudinNumPoly a i) =
      a i - (kInner z a / (1 + (sParam a : ℂ))) * a i - (sParam a : ℂ) * z i := by
  rw [rudinNumPoly_def, kInner_def]
  simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring

/-- Algebraic rational map $\mathbb{C}^2 \dashrightarrow \mathbb{C}^2$ over
$\mathrm{Frac}(\mathbb{C}[z_1, z_2])$ lifting `rudinPhi a`. -/
def rudinPhiRatMap (a : Fin 2 → ℂ) : C2RatMap := fun i ↦
  algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinNumPoly a i) /
    algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinDenomPoly a)

/-- Definitional expansion of `rudinPhiRatMap`. -/
theorem rudinPhiRatMap_def (a : Fin 2 → ℂ) :
    rudinPhiRatMap a = fun i ↦
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinNumPoly a i) /
        algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinDenomPoly a) := by rfl

@[simp, grind =]
theorem rudinPhiRatMap_apply (a : Fin 2 → ℂ) (i : Fin 2) :
    rudinPhiRatMap a i =
      algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinNumPoly a i) /
        algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinDenomPoly a) := by rfl

/-- `rudinPhiRatMap a` is regular at every $\mathbf{z} \in \mathbb{C}^2$ satisfying
$\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$. -/
theorem isRatMapRegularAt_rudinPhiRatMap {a z : Fin 2 → ℂ} (hza : kInner z a ≠ 1) :
    IsRatMapRegularAt (rudinPhiRatMap a) z := fun i ↦
  ⟨rudinNumPoly a i, rudinDenomPoly a,
    by rw [eval_rudinDenomPoly]; exact sub_ne_zero.mpr hza.symm, rfl⟩

/-- At every $\mathbf{z} \in \mathbb{C}^2$ with
$\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$, evaluating `rudinPhiRatMap a`
recovers `rudinPhi a z`. -/
theorem evalRatMap_rudinPhiRatMap {a z : Fin 2 → ℂ} (hza : kInner z a ≠ 1) :
    evalRatMap (rudinPhiRatMap a) z = rudinPhi a z := by
  ext i
  rw [evalRatMap_apply,
    evalCoord_eq_div (by rw [eval_rudinDenomPoly]; exact sub_ne_zero.mpr hza.symm)
      (rudinPhiRatMap_apply a i),
    eval_rudinNumPoly, eval_rudinDenomPoly, rudinPhi_def]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- On $\Omega_{\mathbf{a}}$ for $\mathbf{a} \in \Omega$ nonneutral or $\mathbf{0}$, evaluating
`rudinPhiRatMap a` recovers `biratMap a z`. -/
theorem evalRatMap_rudinPhiRatMap_eq_biratMap {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a ∨ a = 0) (hz : z ∈ omegaSlit a) :
    evalRatMap (rudinPhiRatMap a) z = biratMap a z := by
  rw [evalRatMap_rudinPhiRatMap (mem_omegaSlit_iff.mp hz).2, rudinPhi_eq_biratMap ha hna]

/-- Every nonzero vector $\mathbf{a} \in \mathbb{C}^2$ admits a point $\mathbf{z} \in \Omega$ on
its polar hyperplane $\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} = 1$. -/
theorem exists_mem_omegaBall_kInner_eq_one {a : Fin 2 → ℂ} (ha0 : a ≠ 0) :
    ∃ z ∈ omegaBall, kInner z a = 1 := by
  by_cases ha1 : a 1 = 0
  · have ha0' : a 0 ≠ 0 := fun h0 ↦ ha0 (by ext i; fin_cases i <;> assumption)
    have hca0 : conj (a 0) ≠ 0 := by rwa [← RCLike.star_def, star_ne_zero]
    refine ⟨![(conj (a 0))⁻¹, (conj (a 0))⁻¹], by rw [mem_omegaBall_iff_norm]; simp, ?_⟩
    rw [kInner_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      ha1, map_zero, mul_zero, sub_zero, inv_mul_cancel₀ hca0]
  · have hca1 : conj (a 1) ≠ 0 := by rwa [← RCLike.star_def, star_ne_zero]
    have hnorm_pos : 0 < ‖(conj (a 1))⁻¹‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hca1))
    refine ⟨![0, -(conj (a 1))⁻¹], ?_, ?_⟩
    · rw [mem_omegaBall_iff_norm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_neg, zero_sub]
      linarith
    · rw [kInner_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ hca1]

/-- For every nonzero $\mathbf{a} \in \Omega$, the rational map `rudinPhiRatMap a` is not regular
everywhere on $\Omega$. -/
theorem exists_mem_omegaBall_not_isRatMapRegularAt_rudinPhiRatMap {a : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (ha0 : a ≠ 0) :
    ∃ z ∈ omegaBall, ¬ IsRatMapRegularAt (rudinPhiRatMap a) z := by
  obtain ⟨z, hz_ball, hza1⟩ := exists_mem_omegaBall_kInner_eq_one ha0
  refine ⟨z, hz_ball, fun hreg ↦ ?_⟩
  have hs_ne : (sParam a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sParam_pos_of_mem_omegaBall ha).ne'
  have h1s : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := one_add_sParam_ne_zero a
  have hnum_exists : ∃ i : Fin 2, MvPolynomial.eval z (rudinNumPoly a i) ≠ 0 := by
    by_contra! hall
    have hz_eq : z = (1 + (sParam a : ℂ))⁻¹ • a := by
      ext i
      have hi := hall i
      rw [eval_rudinNumPoly, hza1] at hi
      have hfac : a i - 1 / (1 + (sParam a : ℂ)) * a i - (sParam a : ℂ) * z i =
          (sParam a : ℂ) * (a i / (1 + (sParam a : ℂ)) - z i) := by field_simp [h1s]; ring
      rw [hfac] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination -((mul_eq_zero.mp hi).resolve_left hs_ne)
    have hk1 : kInner z a = 1 - (sParam a : ℂ) := by
      have hkaa : kInner a a = (1 - (sParam a : ℂ)) * (1 + (sParam a : ℂ)) := by
        linear_combination sParam_sq_complex_of_mem_omegaBall ha
      rw [hz_eq, kInner_smul_left, hkaa]; field_simp [h1s]
    rw [hza1] at hk1
    exact hs_ne (by linear_combination hk1)
  obtain ⟨i, hnum_ne⟩ := hnum_exists
  obtain ⟨p, q, hq_ne, hf_eq⟩ := hreg i
  have hden_alg : algebraMap (MvPolynomial (Fin 2) ℂ) RatCoord (rudinDenomPoly a) ≠ 0 :=
    algebraMap_ratCoord_ne_zero_of_eval_ne_zero (z := 0)
      (by rw [eval_rudinDenomPoly, kInner_zero_left, sub_zero]; exact one_ne_zero)
  rw [rudinPhiRatMap_apply] at hf_eq
  have hmul_alg := (div_eq_div_iff hden_alg (algebraMap_ratCoord_ne_zero_of_eval_ne_zero hq_ne)).mp
    hf_eq
  rw [← map_mul, ← map_mul] at hmul_alg
  have hmul_eval := congrArg (MvPolynomial.eval z)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) RatCoord hmul_alg)
  rw [map_mul, map_mul, eval_rudinDenomPoly, hza1, sub_self, mul_zero] at hmul_eval
  exact mul_ne_zero hnum_ne hq_ne hmul_eval

end Papers.arxiv_2508_17698

end
