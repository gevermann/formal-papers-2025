module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.PositiveCFMatrices

/-!
# Canonical Continued-Fraction Polynomials and Recurrences

Defines the canonical right (`♯`) and left (`♭`) polynomial pairs `(U^♯, V^♯)` and `(U^♭, V^♭)`
in `ℤ[X]` for positive continued fractions, the ring homomorphism `polyIntToRatFunc : ℤ[X] →+*
RatFunc ℚ`, the Bapat--Becker--Licata polynomial transitions (`posCF_bbl_num`, `posCF_bbl_den`,
`posCF_bbl_odd_sharp_num`, `posCF_bbl_odd_sharp_den`), and odd/even step recurrences.

## Main declarations

* `polyIntToRatFunc`, `polyIntToRatFunc_X`, `polyIntToRatFunc_C`,
  `polyIntToRatFunc_ne_zero_of_eval_one_ne_zero`.
* `posCFSharpPairAux`, `posCFSharpHead`, `posCFSharpPair`, `posCFFlatPairAux`, `posCFFlatPair`.
* `posCFNumSharp`, `posCFDenSharp`, `posCFNumFlat`, `posCFDenFlat`,
  `posCFSharpPair_prev_eq_dropLast`.
* `posCF_bbl_num`, `posCF_bbl_den`, `posCF_odd_flat_num`, `posCF_odd_flat_den`,
  `posCF_odd_sharp_num`, `posCF_odd_sharp_den`, `posCF_even_sharp_num`, `posCF_even_sharp_den`,
  `posCF_bbl_odd_sharp_num`, `posCF_bbl_odd_sharp_den`.

## Source correspondence

* Section 2.2 (lines 706–770) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial

/-! ### 1. Polynomial-to-Rational-Function Embedding and Canonical Polynomials -/

/-- Canonical ring homomorphism `ℤ[X] →+* RatFunc ℚ` compatible with `toRatFunc` and
`laurentToRatFunc`. -/
noncomputable def polyIntToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  laurentToRatFunc.comp Polynomial.toLaurent

theorem polyIntToRatFunc_def :
    polyIntToRatFunc = laurentToRatFunc.comp Polynomial.toLaurent := by rfl

@[simp]
theorem polyIntToRatFunc_X : polyIntToRatFunc Polynomial.X = RatFunc.X := by
  simp [polyIntToRatFunc_def]

theorem polyIntToRatFunc_C (c : ℤ) : polyIntToRatFunc (Polynomial.C c) = RatFunc.C (c : ℚ) := by
  simp [polyIntToRatFunc_def]

theorem polyIntToRatFunc_eq_laurentToRatFunc (p : ℤ[X]) :
    polyIntToRatFunc p = laurentToRatFunc (Polynomial.toLaurent p) := by rfl

theorem polyIntToRatFunc_eq_toRatFunc (p : ℤ[X]) :
    polyIntToRatFunc p = toRatFunc (laurentToLambda (Polynomial.toLaurent p)) := by
  rw [polyIntToRatFunc_def, RingHom.comp_apply, toRatFunc_laurentToLambda]

theorem polyIntToRatFunc_eq_algebraMap (p : ℤ[X]) :
    polyIntToRatFunc p = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  rw [polyIntToRatFunc_def, RingHom.comp_apply, laurentToRatFunc_toLaurent]

theorem polyIntToRatFunc_ne_zero_of_eval_one_ne_zero {p : ℤ[X]} (hp : p.eval 1 ≠ 0) :
    polyIntToRatFunc p ≠ 0 := by
  rw [polyIntToRatFunc_eq_algebraMap]
  refine RatFunc.algebraMap_ne_zero fun h ↦ hp ?_
  have hev := congrArg (Polynomial.eval (1 : ℚ)) h
  simp only [Polynomial.eval_map, Polynomial.eval_zero] at hev
  simpa using (Int.cast_eq_zero (α := ℚ)).mp (by simpa using hev)

/-- Four-tuple recurrence state `(U_k^♯, V_k^♯, U_{k-1}^♯, V_{k-1}^♯)` for `posCFSharpPair`. -/
noncomputable def posCFSharpPairAux (u₂ v₂ u₁ v₁ : ℤ[X]) :
    List ℤ → ℤ[X] × ℤ[X] × ℤ[X] × ℤ[X]
  | [] => (u₂, v₂, u₁, v₁)
  | [a] =>
    let u₃ := X * polyQRight a.toNat * u₂ + u₁
    let v₃ := X * polyQRight a.toNat * v₂ + v₁
    (u₃, v₃, u₂, v₂)
  | a :: b :: rest =>
    let u₃ := X * polyQRight a.toNat * u₂ + u₁
    let v₃ := X * polyQRight a.toNat * v₂ + v₁
    let u₄ := polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * u₂
    let v₄ := polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * v₂
    posCFSharpPairAux u₄ v₄ u₃ v₃ rest

theorem posCFSharpPairAux_nil (u₂ v₂ u₁ v₁ : ℤ[X]) :
    posCFSharpPairAux u₂ v₂ u₁ v₁ [] = (u₂, v₂, u₁, v₁) := by rfl

theorem posCFSharpPairAux_singleton (u₂ v₂ u₁ v₁ : ℤ[X]) (a : ℤ) :
    posCFSharpPairAux u₂ v₂ u₁ v₁ [a] =
      (X * polyQRight a.toNat * u₂ + u₁, X * polyQRight a.toNat * v₂ + v₁, u₂, v₂) := by rfl

theorem posCFSharpPairAux_cons_cons (u₂ v₂ u₁ v₁ : ℤ[X]) (a b : ℤ) (rest : List ℤ) :
    posCFSharpPairAux u₂ v₂ u₁ v₁ (a :: b :: rest) =
      posCFSharpPairAux
        (polyQRight b.toNat * (X * polyQRight a.toNat * u₂ + u₁) +
          X ^ (a.toNat + b.toNat) * u₂)
        (polyQRight b.toNat * (X * polyQRight a.toNat * v₂ + v₁) +
          X ^ (a.toNat + b.toNat) * v₂)
        (X * polyQRight a.toNat * u₂ + u₁)
        (X * polyQRight a.toNat * v₂ + v₁) rest := by rfl

/-- Base pair `(U_1^♯, V_1^♯)` for a singleton continued fraction `[a₁]`. -/
noncomputable def posCFSharpHead (a₁ : ℤ) : ℤ[X] × ℤ[X] :=
  if 0 ≤ a₁ then (polyQRight a₁.toNat, 1)
  else (-polyQRight (-a₁).toNat, X ^ (-a₁).toNat)

theorem posCFSharpHead_def (a₁ : ℤ) :
    posCFSharpHead a₁ =
      if 0 ≤ a₁ then (polyQRight a₁.toNat, 1)
      else (-polyQRight (-a₁).toNat, X ^ (-a₁).toNat) := by rfl

theorem posCFSharpHead_nonneg {a₁ : ℤ} (ha₁ : 0 ≤ a₁) :
    posCFSharpHead a₁ = (polyQRight a₁.toNat, 1) := by
  rw [posCFSharpHead_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ha₁ h

theorem posCFSharpHead_neg {a₁ : ℤ} (ha₁ : a₁ < 0) :
    posCFSharpHead a₁ = (-polyQRight (-a₁).toNat, X ^ (-a₁).toNat) := by
  rw [posCFSharpHead_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Pair `(U^♯, V^♯)` of canonical right `q`-continued-fraction numerator and denominator
polynomials. -/
noncomputable def posCFSharpPair : List ℤ → ℤ[X] × ℤ[X]
  | [] => (1, 0)
  | [a₁] => posCFSharpHead a₁
  | a₁ :: a₂ :: rest =>
    let p₁ := posCFSharpHead a₁
    let u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
    let v₂ := polyQRight a₂.toNat * p₁.2
    let q := posCFSharpPairAux u₂ v₂ p₁.1 p₁.2 rest
    (q.1, q.2.1)

theorem posCFSharpPair_nil : posCFSharpPair [] = (1, 0) := by rfl

theorem posCFSharpPair_singleton (a₁ : ℤ) :
    posCFSharpPair [a₁] = posCFSharpHead a₁ := by rfl

theorem posCFSharpPair_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    posCFSharpPair (a₁ :: a₂ :: rest) =
      let p₁ := posCFSharpHead a₁
      let u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
      let v₂ := polyQRight a₂.toNat * p₁.2
      let q := posCFSharpPairAux u₂ v₂ p₁.1 p₁.2 rest
      (q.1, q.2.1) := by rfl

/-- Auxiliary recurrence for `posCFFlatPair` tracking the sharp four-tuple state. -/
noncomputable def posCFFlatPairAux (u₂ v₂ u₁ v₁ : ℤ[X]) : List ℤ → ℤ[X] × ℤ[X]
  | [] => (X * u₂ + (1 - X) * u₁, X * v₂ + (1 - X) * v₁)
  | [a] => (X * polyQLeft a.toNat * u₂ + u₁, X * polyQLeft a.toNat * v₂ + v₁)
  | a :: b :: rest =>
    let u₃ := X * polyQRight a.toNat * u₂ + u₁
    let v₃ := X * polyQRight a.toNat * v₂ + v₁
    let u₄ := polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * u₂
    let v₄ := polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * v₂
    posCFFlatPairAux u₄ v₄ u₃ v₃ rest

theorem posCFFlatPairAux_nil (u₂ v₂ u₁ v₁ : ℤ[X]) :
    posCFFlatPairAux u₂ v₂ u₁ v₁ [] =
      (X * u₂ + (1 - X) * u₁, X * v₂ + (1 - X) * v₁) := by rfl

theorem posCFFlatPairAux_singleton (u₂ v₂ u₁ v₁ : ℤ[X]) (a : ℤ) :
    posCFFlatPairAux u₂ v₂ u₁ v₁ [a] =
      (X * polyQLeft a.toNat * u₂ + u₁, X * polyQLeft a.toNat * v₂ + v₁) := by rfl

theorem posCFFlatPairAux_cons_cons (u₂ v₂ u₁ v₁ : ℤ[X]) (a b : ℤ) (rest : List ℤ) :
    posCFFlatPairAux u₂ v₂ u₁ v₁ (a :: b :: rest) =
      posCFFlatPairAux
        (polyQRight b.toNat * (X * polyQRight a.toNat * u₂ + u₁) +
          X ^ (a.toNat + b.toNat) * u₂)
        (polyQRight b.toNat * (X * polyQRight a.toNat * v₂ + v₁) +
          X ^ (a.toNat + b.toNat) * v₂)
        (X * polyQRight a.toNat * u₂ + u₁)
        (X * polyQRight a.toNat * v₂ + v₁) rest := by rfl

/-- Pair `(U^♭, V^♭)` of canonical left `q`-continued-fraction numerator and denominator
polynomials. -/
noncomputable def posCFFlatPair : List ℤ → ℤ[X] × ℤ[X]
  | [] => (1, 1 - X)
  | [a₁] =>
    if 1 ≤ a₁ then (polyQLeft a₁.toNat, 1)
    else if a₁ = 0 then (X - 1, X)
    else (-(1 + X ^ 2 * polyQRight ((-a₁).toNat - 1)), X ^ ((-a₁).toNat + 1))
  | a₁ :: a₂ :: rest =>
    let p₁ := posCFSharpHead a₁
    let u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
    let v₂ := polyQRight a₂.toNat * p₁.2
    posCFFlatPairAux u₂ v₂ p₁.1 p₁.2 rest

/-- Canonical right `q`-continued-fraction polynomial numerator `U^♯ ∈ ℤ[X]`. -/
noncomputable def posCFNumSharp (l : List ℤ) : ℤ[X] := (posCFSharpPair l).1

/-- Canonical right `q`-continued-fraction polynomial denominator `V^♯ ∈ ℤ[X]`. -/
noncomputable def posCFDenSharp (l : List ℤ) : ℤ[X] := (posCFSharpPair l).2

/-- Canonical left `q`-continued-fraction polynomial numerator `U^♭ ∈ ℤ[X]`. -/
noncomputable def posCFNumFlat (l : List ℤ) : ℤ[X] := (posCFFlatPair l).1

/-- Canonical left `q`-continued-fraction polynomial denominator `V^♭ ∈ ℤ[X]`. -/
noncomputable def posCFDenFlat (l : List ℤ) : ℤ[X] := (posCFFlatPair l).2

theorem posCFNumSharp_def (l : List ℤ) : posCFNumSharp l = (posCFSharpPair l).1 := by rfl
theorem posCFDenSharp_def (l : List ℤ) : posCFDenSharp l = (posCFSharpPair l).2 := by rfl
theorem posCFNumFlat_def (l : List ℤ) : posCFNumFlat l = (posCFFlatPair l).1 := by rfl
theorem posCFDenFlat_def (l : List ℤ) : posCFDenFlat l = (posCFFlatPair l).2 := by rfl

@[simp] theorem posCFNumSharp_nil : posCFNumSharp [] = 1 := by rfl
@[simp] theorem posCFDenSharp_nil : posCFDenSharp [] = 0 := by rfl
@[simp] theorem posCFNumFlat_nil : posCFNumFlat [] = 1 := by rfl
@[simp] theorem posCFDenFlat_nil : posCFDenFlat [] = 1 - X := by rfl

theorem posCFNumSharp_singleton (a₁ : ℤ) :
    posCFNumSharp [a₁] = (posCFSharpHead a₁).1 := by rfl

theorem posCFDenSharp_singleton (a₁ : ℤ) :
    posCFDenSharp [a₁] = (posCFSharpHead a₁).2 := by rfl

theorem posCFNumSharp_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    posCFNumSharp (a₁ :: a₂ :: rest) =
      (posCFSharpPairAux
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest).1 := by rfl

theorem posCFDenSharp_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    posCFDenSharp (a₁ :: a₂ :: rest) =
      (posCFSharpPairAux
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest).2.1 := by rfl

theorem posCFNumFlat_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    posCFNumFlat (a₁ :: a₂ :: rest) =
      (posCFFlatPairAux
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest).1 := by rfl

theorem posCFDenFlat_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    posCFDenFlat (a₁ :: a₂ :: rest) =
      (posCFFlatPairAux
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest).2 := by rfl

theorem posCFNumSharp_singleton_nonneg {a : ℤ} (ha : 0 ≤ a) :
    posCFNumSharp [a] = polyQRight a.toNat := by
  simp [posCFNumSharp, posCFSharpPair, posCFSharpHead, ha]

theorem posCFDenSharp_singleton_nonneg {a : ℤ} (ha : 0 ≤ a) :
    posCFDenSharp [a] = 1 := by
  simp [posCFDenSharp, posCFSharpPair, posCFSharpHead, ha]

theorem posCFNumSharp_singleton_neg {a : ℤ} (ha : a < 0) :
    posCFNumSharp [a] = -polyQRight (-a).toNat := by
  have hna : ¬ 0 ≤ a := by omega
  simp [posCFNumSharp, posCFSharpPair, posCFSharpHead, hna]

theorem posCFDenSharp_singleton_neg {a : ℤ} (ha : a < 0) :
    posCFDenSharp [a] = X ^ (-a).toNat := by
  have hna : ¬ 0 ≤ a := by omega
  simp [posCFDenSharp, posCFSharpPair, posCFSharpHead, hna]

theorem posCFNumFlat_singleton_pos {a : ℤ} (ha : 1 ≤ a) :
    posCFNumFlat [a] = polyQLeft a.toNat := by
  simp [posCFNumFlat, posCFFlatPair, ha]

theorem posCFDenFlat_singleton_pos {a : ℤ} (ha : 1 ≤ a) :
    posCFDenFlat [a] = 1 := by
  simp [posCFDenFlat, posCFFlatPair, ha]

theorem posCFNumFlat_singleton_zero : posCFNumFlat [0] = X - 1 := by
  simp [posCFNumFlat, posCFFlatPair]

theorem posCFDenFlat_singleton_zero : posCFDenFlat [0] = X := by
  simp [posCFDenFlat, posCFFlatPair]

theorem posCFNumFlat_singleton_neg {a : ℤ} (ha : a < 0) :
    posCFNumFlat [a] = -(1 + X ^ 2 * polyQRight ((-a).toNat - 1)) := by
  have h1 : ¬ 1 ≤ a := by omega
  have h0 : a ≠ 0 := by omega
  simp [posCFNumFlat, posCFFlatPair, h1, h0]

theorem posCFDenFlat_singleton_neg {a : ℤ} (ha : a < 0) :
    posCFDenFlat [a] = X ^ ((-a).toNat + 1) := by
  have h1 : ¬ 1 ≤ a := by omega
  have h0 : a ≠ 0 := by omega
  simp [posCFDenFlat, posCFFlatPair, h1, h0]

/-! ### 2. Bapat--Becker--Licata Transitions and Step Recurrences -/

private lemma posCFSharpPairAux_append_singleton (u₂ v₂ u₁ v₁ : ℤ[X]) :
    ∀ (rest : List ℤ) (a : ℤ), Even rest.length →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      posCFSharpPairAux u₂ v₂ u₁ v₁ (rest ++ [a]) =
        (X * polyQRight a.toNat * p.1 + p.2.2.1,
         X * polyQRight a.toNat * p.2.1 + p.2.2.2, p.1, p.2.1)
  | [], a, _ => rfl
  | [x], _, hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | x :: y :: rest, a, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    exact posCFSharpPairAux_append_singleton _ _ _ _ rest a hrest

private lemma posCFSharpPairAux_append_pair (u₂ v₂ u₁ v₁ : ℤ[X]) :
    ∀ (rest : List ℤ) (a b : ℤ), Even rest.length →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      let u₃ := X * polyQRight a.toNat * p.1 + p.2.2.1
      let v₃ := X * polyQRight a.toNat * p.2.1 + p.2.2.2
      posCFSharpPairAux u₂ v₂ u₁ v₁ (rest ++ [a, b]) =
        (polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * p.1,
         polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * p.2.1, u₃, v₃)
  | [], a, b, _ => rfl
  | [x], _, _, hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | x :: y :: rest, a, b, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    exact posCFSharpPairAux_append_pair _ _ _ _ rest a b hrest

private lemma posCFFlatPairAux_even_eq (u₂ v₂ u₁ v₁ : ℤ[X]) :
    ∀ (rest : List ℤ), Even rest.length →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      posCFFlatPairAux u₂ v₂ u₁ v₁ rest =
        (X * p.1 + (1 - X) * p.2.2.1, X * p.2.1 + (1 - X) * p.2.2.2)
  | [], _ => rfl
  | [x], hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | x :: y :: rest, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    exact posCFFlatPairAux_even_eq _ _ _ _ rest hrest

private lemma posCFFlatPairAux_odd_eq (u₂ v₂ u₁ v₁ : ℤ[X]) :
    ∀ (rest : List ℤ) (a : ℤ), Even rest.length →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      posCFFlatPairAux u₂ v₂ u₁ v₁ (rest ++ [a]) =
        (X * polyQLeft a.toNat * p.1 + p.2.2.1, X * polyQLeft a.toNat * p.2.1 + p.2.2.2)
  | [], a, _ => rfl
  | [x], _, hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | x :: y :: rest, a, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    exact posCFFlatPairAux_odd_eq _ _ _ _ rest a hrest

/-- The previous pair tracked by `posCFSharpPairAux` equals `posCFSharpPair` of `dropLast`. -/
theorem posCFSharpPair_prev_eq_dropLast (a₁ a₂ : ℤ) (rest : List ℤ) :
    let p₁ := posCFSharpHead a₁
    let u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
    let v₂ := polyQRight a₂.toNat * p₁.2
    let q := posCFSharpPairAux u₂ v₂ p₁.1 p₁.2 rest
    (q.2.2.1, q.2.2.2) = posCFSharpPair (a₁ :: a₂ :: rest).dropLast := by
  rcases Nat.even_or_odd rest.length with hev | ho
  · rcases list_even_split hev with rfl | ⟨p, a, b, hp, rfl⟩
    · simp [posCFSharpPairAux, posCFSharpPair]
    · have haux := posCFSharpPairAux_append_pair
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 p a b hp
      have hs := posCFSharpPairAux_append_singleton
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 p a hp
      have hdrop : (a₁ :: a₂ :: (p ++ [a, b])).dropLast = a₁ :: a₂ :: (p ++ [a]) := by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_cons_of_ne_nil (by simp)]
        have hpa : p ++ [a, b] = (p ++ [a]) ++ [b] := by simp [List.append_assoc]
        rw [hpa, dropLast_append_singleton_eq]
      dsimp only at haux hs ⊢
      rw [hdrop, posCFSharpPair.eq_3, haux, hs]
  · obtain ⟨p, a, hp, rfl⟩ := list_odd_split ho
    have hs := posCFSharpPairAux_append_singleton
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 p a hp
    have hdrop : (a₁ :: a₂ :: (p ++ [a])).dropLast = a₁ :: a₂ :: p := by
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_cons_of_ne_nil (by simp), dropLast_append_singleton_eq]
    dsimp only at hs ⊢
    rw [hdrop, hs]
    rcases p with _ | ⟨x, xs⟩
    · simp [posCFSharpPairAux, posCFSharpPair]
    · simp [posCFSharpPair]

/-- Bapat--Becker--Licata transition for numerators at even length:
`U_{2m}^♭ = X U_{2m}^♯ + (1 - X) U_{2m-1}^♯`. -/
theorem posCF_bbl_num {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length) :
    posCFNumFlat l = X * posCFNumSharp l + (1 - X) * posCFNumSharp l.dropLast := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hf := congrArg Prod.fst (posCFFlatPairAux_even_eq
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest hrest)
    have hprev := congrArg Prod.fst (posCFSharpPair_prev_eq_dropLast a₁ a₂ rest)
    dsimp only at hf hprev
    rw [posCFNumFlat_def, posCFFlatPair.eq_3, hf, posCFNumSharp_def, posCFNumSharp_def,
      posCFSharpPair.eq_3, ← hprev]

/-- Bapat--Becker--Licata transition for denominators at even length:
`V_{2m}^♭ = X V_{2m}^♯ + (1 - X) V_{2m-1}^♯`. -/
theorem posCF_bbl_den {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length) :
    posCFDenFlat l = X * posCFDenSharp l + (1 - X) * posCFDenSharp l.dropLast := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hf := congrArg Prod.snd (posCFFlatPairAux_even_eq
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest hrest)
    have hprev := congrArg Prod.snd (posCFSharpPair_prev_eq_dropLast a₁ a₂ rest)
    dsimp only at hf hprev
    rw [posCFDenFlat_def, posCFFlatPair.eq_3, hf, posCFDenSharp_def, posCFDenSharp_def,
      posCFSharpPair.eq_3, ← hprev]

/-- Odd-step recurrence for flat numerators:
`U_{2m+1}^♭ = X [a_{2m+1}]_X^♭ U_{2m}^♯ + U_{2m-1}^♯`. -/
theorem posCF_odd_flat_num {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length) (a : ℤ) :
    posCFNumFlat (l ++ [a]) =
      X * polyQLeft a.toNat * posCFNumSharp l + posCFNumSharp l.dropLast := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hf := congrArg Prod.fst (posCFFlatPairAux_odd_eq
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a hrest)
    have hprev := congrArg Prod.fst (posCFSharpPair_prev_eq_dropLast a₁ a₂ rest)
    dsimp only at hf hprev
    rw [List.cons_append, List.cons_append, posCFNumFlat_def, posCFFlatPair.eq_3, hf,
      posCFNumSharp_def, posCFNumSharp_def, posCFSharpPair.eq_3, ← hprev]

/-- Odd-step recurrence for flat denominators:
`V_{2m+1}^♭ = X [a_{2m+1}]_X^♭ V_{2m}^♯ + V_{2m-1}^♯`. -/
theorem posCF_odd_flat_den {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length) (a : ℤ) :
    posCFDenFlat (l ++ [a]) =
      X * polyQLeft a.toNat * posCFDenSharp l + posCFDenSharp l.dropLast := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hf := congrArg Prod.snd (posCFFlatPairAux_odd_eq
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a hrest)
    have hprev := congrArg Prod.snd (posCFSharpPair_prev_eq_dropLast a₁ a₂ rest)
    dsimp only at hf hprev
    rw [List.cons_append, List.cons_append, posCFDenFlat_def, posCFFlatPair.eq_3, hf,
      posCFDenSharp_def, posCFDenSharp_def, posCFSharpPair.eq_3, ← hprev]

/-- Odd-step recurrence for sharp numerators:
`U_{2m+1}^♯ = X [a_{2m+1}]_X^♯ U_{2m}^♯ + U_{2m-1}^♯`. -/
theorem posCF_odd_sharp_num {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length) (a : ℤ) :
    posCFNumSharp (l ++ [a]) =
      X * polyQRight a.toNat * posCFNumSharp l + posCFNumSharp l.dropLast := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hs := congrArg Prod.fst (posCFSharpPairAux_append_singleton
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a hrest)
    have hprev := congrArg Prod.fst (posCFSharpPair_prev_eq_dropLast a₁ a₂ rest)
    dsimp only at hs hprev
    rw [List.cons_append, List.cons_append, posCFNumSharp_def, posCFSharpPair.eq_3, hs,
      posCFNumSharp_def, posCFNumSharp_def, posCFSharpPair.eq_3, ← hprev]

/-- Odd-step recurrence for sharp denominators:
`V_{2m+1}^♯ = X [a_{2m+1}]_X^♯ V_{2m}^♯ + V_{2m-1}^♯`. -/
theorem posCF_odd_sharp_den {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length) (a : ℤ) :
    posCFDenSharp (l ++ [a]) =
      X * polyQRight a.toNat * posCFDenSharp l + posCFDenSharp l.dropLast := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hs := congrArg (fun q ↦ q.2.1) (posCFSharpPairAux_append_singleton
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a hrest)
    have hprev := congrArg Prod.snd (posCFSharpPair_prev_eq_dropLast a₁ a₂ rest)
    dsimp only at hs hprev
    rw [List.cons_append, List.cons_append, posCFDenSharp_def, posCFSharpPair.eq_3, hs,
      posCFDenSharp_def, posCFDenSharp_def, posCFSharpPair.eq_3, ← hprev]

/-- Even-step recurrence for sharp numerators:
`U_{2m+2}^♯ = [b]_X^♯ U_{2m+1}^♯ + X^{a+b} U_{2m}^♯`. -/
theorem posCF_even_sharp_num {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length)
    (a b : ℤ) :
    posCFNumSharp (l ++ [a, b]) =
      polyQRight b.toNat * posCFNumSharp (l ++ [a]) +
        X ^ (a.toNat + b.toNat) * posCFNumSharp l := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hp := congrArg Prod.fst (posCFSharpPairAux_append_pair
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a b hrest)
    have hs := congrArg Prod.fst (posCFSharpPairAux_append_singleton
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a hrest)
    dsimp only at hp hs
    rw [List.cons_append, List.cons_append, posCFNumSharp_def, posCFSharpPair.eq_3, hp, ← hs]
    rfl

/-- Even-step recurrence for sharp denominators:
`V_{2m+2}^♯ = [b]_X^♯ V_{2m+1}^♯ + X^{a+b} V_{2m}^♯`. -/
theorem posCF_even_sharp_den {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length)
    (a b : ℤ) :
    posCFDenSharp (l ++ [a, b]) =
      polyQRight b.toNat * posCFDenSharp (l ++ [a]) +
        X ^ (a.toNat + b.toNat) * posCFDenSharp l := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hp := congrArg (fun q ↦ q.2.1) (posCFSharpPairAux_append_pair
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a b hrest)
    have hs := congrArg (fun q ↦ q.2.1) (posCFSharpPairAux_append_singleton
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 rest a hrest)
    dsimp only at hp hs
    rw [List.cons_append, List.cons_append, posCFDenSharp_def, posCFSharpPair.eq_3, hp, ← hs]
    rfl

private lemma tPoly_mul_X_mul_polyQRight {n : ℕ} (hn : 1 ≤ n) :
    tPoly * (X * polyQRight n) = X ^ 2 * polyQLeft n + (1 - X) * X := by
  have hsub : polyQRight n * (X - 1) = X ^ n - 1 := by
    simpa [polyQRight_def, QAnalogue.polyQInt_def] using
      QAnalogue.qInt_mul_sub_one (X : ℤ[X]) n
  have hsucc : polyQRight n = 1 + X * polyQRight (n - 1) := by
    have := polyQRight_succ' (n - 1)
    rwa [Nat.sub_add_cancel hn] at this
  rw [tPoly_def, polyQLeft_def]
  calc (X ^ 2 - X + 1) * (X * polyQRight n)
      = X ^ 2 * (polyQRight n * (X - 1)) + X * polyQRight n := by ring
    _ = X ^ 2 * (X ^ n - 1) + X * (1 + X * polyQRight (n - 1)) := by rw [hsub, hsucc]
    _ = X ^ 2 * (polyQRight (n - 1) + X ^ n) + (1 - X) * X := by ring

/-- Dual BBL identity at odd length:
`t(X) U_{2m+1}^♯ = X U_{2m+1}^♭ + (1 - X) U_{2m}^♭`. -/
theorem posCF_bbl_odd_sharp_num {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length)
    {a : ℤ} (ha : 1 ≤ a) :
    tPoly * posCFNumSharp (l ++ [a]) =
      X * posCFNumFlat (l ++ [a]) + (1 - X) * posCFNumFlat l := by
  rw [posCF_odd_sharp_num heven hlen, posCF_odd_flat_num heven hlen, posCF_bbl_num heven hlen]
  have hq := tPoly_mul_X_mul_polyQRight (by omega : 1 ≤ a.toNat)
  have ht : tPoly = X + (1 - X) ^ 2 := by rw [tPoly_def]; ring
  calc tPoly * (X * polyQRight a.toNat * posCFNumSharp l + posCFNumSharp l.dropLast)
      = (tPoly * (X * polyQRight a.toNat)) * posCFNumSharp l +
          tPoly * posCFNumSharp l.dropLast := by ring
    _ = (X ^ 2 * polyQLeft a.toNat + (1 - X) * X) * posCFNumSharp l +
          (X + (1 - X) ^ 2) * posCFNumSharp l.dropLast := by
        rw [hq]; conv_lhs => rhs; rw [ht]
    _ = X * (X * polyQLeft a.toNat * posCFNumSharp l + posCFNumSharp l.dropLast) +
          (1 - X) * (X * posCFNumSharp l + (1 - X) * posCFNumSharp l.dropLast) := by ring

/-- Dual BBL identity for denominators at odd length:
`t(X) V_{2m+1}^♯ = X V_{2m+1}^♭ + (1 - X) V_{2m}^♭`. -/
theorem posCF_bbl_odd_sharp_den {l : List ℤ} (heven : Even l.length) (hlen : 2 ≤ l.length)
    {a : ℤ} (ha : 1 ≤ a) :
    tPoly * posCFDenSharp (l ++ [a]) =
      X * posCFDenFlat (l ++ [a]) + (1 - X) * posCFDenFlat l := by
  rw [posCF_odd_sharp_den heven hlen, posCF_odd_flat_den heven hlen, posCF_bbl_den heven hlen]
  have hq := tPoly_mul_X_mul_polyQRight (by omega : 1 ≤ a.toNat)
  have ht : tPoly = X + (1 - X) ^ 2 := by rw [tPoly_def]; ring
  calc tPoly * (X * polyQRight a.toNat * posCFDenSharp l + posCFDenSharp l.dropLast)
      = (tPoly * (X * polyQRight a.toNat)) * posCFDenSharp l +
          tPoly * posCFDenSharp l.dropLast := by ring
    _ = (X ^ 2 * polyQLeft a.toNat + (1 - X) * X) * posCFDenSharp l +
          (X + (1 - X) ^ 2) * posCFDenSharp l.dropLast := by
        rw [hq]; conv_lhs => rhs; rw [ht]
    _ = X * (X * polyQLeft a.toNat * posCFDenSharp l + posCFDenSharp l.dropLast) +
          (1 - X) * (X * posCFDenSharp l + (1 - X) * posCFDenSharp l.dropLast) := by ring

end Papers.arxiv_2503_02122
