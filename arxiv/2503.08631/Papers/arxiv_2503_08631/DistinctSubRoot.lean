module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_08631.Basic
public import Papers.arxiv_2503_08631.DefiniteForms
public import Papers.arxiv_2503_08631.IndefiniteOrbits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Distinct Curvatures with Sub-Root $q < c_3$ (Case ii) and Proposition 8

This module formalizes Section 4 Case ii ($q < c_3$, $q = c_3 - k$) and Section 4C (Proposition 8
and Example 13) of Wolfdieter Lang, *On Positive Integer Descartes-Steiner Curvature Quintuplets*
(`arXiv:2503.08631v1`), under standard Lean axioms.

## Main declarations

* `caseII_not_t_eq_zero`, `caseII_not_t_le_Y`, `caseII_pell_identity`, `caseII_quad_iff`,
  `caseII_isDSTriple_of_pell`, `caseII_curvatures_from_pell`, `caseII_params_unique`,
  `caseII_k_bound_counterexamples`:
  Lemmata 15–17, Corollary 4, Note 3 ($t > Y$), and counterexamples disproving the printed
  upper bounds $k < \sqrt{2 x^2 + y^2}$ and $k < \sqrt{X^2 + Y^2}$.
* `caseII_gcd_one_iff_coprime`, `caseII_isPrimitiveDSTriple_of_pell`,
  `posFundProperIndefSolutions_unique_in_conjugate_pair`, `IsCaseIITypeA`, `IsCaseIITypeB`,
  `IsCaseIITypeC`, `IsCaseIITypeD`, `caseII_type_classification`:
  equivalence of $\gcd(c_1, c_2, c_3) = 1$ with $\gcd(X, \widehat{Y}) \perp \gcd(t, k)$,
  uniqueness within each conjugate indefinite orbit pair, and the complete four-type
  classification (Types a–d) for primitive Case ii triples.
* `caseII_type_d_counterexample_4_13_61`, `caseII_shared_prime_counterexample_2_18_95`:
  counterexamples to Proposition 8's omission of Type d (`[4, 13, 61]`) and to the disjointness
  claim $P_1' + P_1'' = P_1$ (`[2, 18, 95]` at $a = 9826 = 17^2 \cdot 34$).
* `example_13_type_a_578`, `example_13_type_a_697`, `example_13_type_b_44217`,
  `example_13_type_b_106641`, `example_13_type_c_9826`, `example_13_type_c_240737`,
  `example_13_type_c_34391_erratum`:
  complete Example 13 solution sets, splittings, and source-erratum verifications.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 4, Case ii (lines 777–837): `caseII_quad_iff` (Lemma 15, Eq. 50–52),
  `caseII_pell_identity` (Lemma 16, Eq. 53), `caseII_curvatures_from_pell` (Corollary 4),
  `caseII_not_t_eq_zero` (Lemma 17), `caseII_not_t_le_Y` (Note 3).
* Section 4C, Proposition 8 and Example 13 (lines 977–1079):
  `caseII_gcd_one_iff_coprime`, `caseII_type_classification`,
  `caseII_type_d_counterexample_4_13_61`, `caseII_shared_prime_counterexample_2_18_95`,
  `example_13_type_a_578`, `example_13_type_a_697`, `example_13_type_b_44217`,
  `example_13_type_b_106641`, `example_13_type_c_9826`, `example_13_type_c_240737`,
  `example_13_type_c_34391_erratum`.
-/

public section

namespace Papers.arxiv_2503_08631

/-! ### Case ii Quadratic Reductions, Exclusions, and Counterexamples (Lemmas 15–17, Cor. 4) -/

/-- **Lemma 17** (`DescartesSteiner.tex`, lines 824–829): $t = 0$ is impossible in Case ii
when $0 < X < Y$ and $0 < k$. -/
theorem caseII_not_t_eq_zero {X Y k : ℕ} (hX : 0 < X) (hXY : X < Y) (hk : 0 < k)
    (heq : (X : ℤ) ^ 2 - 2 * (Y + k : ℤ) ^ 2 = -(0 ^ 2 + 2 * (k : ℤ) ^ 2)) : False := by
  have hY : (0 : ℤ) < Y := by exact_mod_cast hX.trans hXY
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  have h4 : 0 < 4 * (Y : ℤ) * k := mul_pos (mul_pos (by decide) hY) hkZ
  have hX2 : (X : ℤ) ^ 2 < (Y : ℤ) ^ 2 := by nlinarith
  nlinarith

/-- **Note 3** (`DescartesSteiner.tex`, lines 831–834): under $0 < X < Y$, $0 < k$, and the
Case ii Pell identity, necessarily $Y < t$ (so $0 < t \le Y$ is excluded). -/
theorem caseII_not_t_le_Y {X Y t k : ℕ} (hX : 0 < X) (hXY : X < Y) (hk : 0 < k)
    (heq : (X : ℤ) ^ 2 - 2 * (Y + k : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2)) :
    Y < t := by
  by_contra! hle
  have hY : (0 : ℤ) < Y := by exact_mod_cast hX.trans hXY
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  have h4 : 0 < 4 * (Y : ℤ) * k := mul_pos (mul_pos (by decide) hY) hkZ
  have hX2 : (X : ℤ) ^ 2 < (Y : ℤ) ^ 2 := by nlinarith
  have ht2 : (t : ℤ) ^ 2 ≤ (Y : ℤ) ^ 2 := by nlinarith
  nlinarith

/-- **Lemma 16**, Equation (53) (`DescartesSteiner.tex`, lines 805–814): diagonalization of the
Case ii quadratic equation via $X = y - x$, $Y = x + y$, $\widehat{Y} = Y + k$. -/
theorem caseII_pell_identity (x y t k : ℕ) :
    let X : ℤ := (y : ℤ) - x
    let Y : ℤ := (x : ℤ) + y
    let Yhat : ℤ := Y + k
    X ^ 2 - 2 * Yhat ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) ↔
      x ^ 2 + y ^ 2 + 6 * x * y + 4 * (x + y) * k = t ^ 2 := by
  dsimp only
  constructor <;> intro h
  · have hZ : ((x ^ 2 + y ^ 2 + 6 * x * y + 4 * (x + y) * k : ℕ) : ℤ) =
        ((t ^ 2 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZ
  · have hZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 6 * (x : ℤ) * y + 4 * ((x : ℤ) + y) * k =
        (t : ℤ) ^ 2 := by
      exact_mod_cast h
    linarith

/-- **Lemma 15**, Equations (50)–(52) (`DescartesSteiner.tex`, lines 783–803): for
$0 < x < y$, $1 \le k$, $0 < q$, $q^2 = x y + (q + k)(x + y)$ iff there exists $t > 0$ with
$x^2 + y^2 + 6 x y + 4(x + y) k = t^2$ and $2 q = x + y + t$. -/
theorem caseII_quad_iff {x y q k : ℕ} (hx : 0 < x) (hxy : x < y) (hk : 1 ≤ k) (hq : 0 < q) :
    q ^ 2 = x * y + (q + k) * (x + y) ↔
      ∃ t : ℕ, 0 < t ∧ x ^ 2 + y ^ 2 + 6 * x * y + 4 * (x + y) * k = t ^ 2 ∧
        2 * q = x + y + t := by
  constructor
  · intro heq
    have hqZ : (q : ℤ) ^ 2 = (x : ℤ) * y + (q + k) * (x + y) := by exact_mod_cast heq
    have hxy_lt_q : x + y < q := by nlinarith
    let t := 2 * q - (x + y)
    have h2q : 2 * q = x + y + t := by omega
    have htZ : (t : ℤ) = 2 * (q : ℤ) - ((x : ℤ) + y) := by omega
    have hsqZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 6 * (x : ℤ) * y + 4 * ((x : ℤ) + y) * k =
        (t : ℤ) ^ 2 := by
      rw [htZ]; linear_combination -4 * hqZ
    have hsq : x ^ 2 + y ^ 2 + 6 * x * y + 4 * (x + y) * k = t ^ 2 := by exact_mod_cast hsqZ
    have ht_pos : 0 < t := by
      by_contra! ht0
      have htz : t = 0 := by omega
      rw [htz] at hsq
      have hpell := (caseII_pell_identity x y 0 k).mpr hsq
      have hXcast : ((y - x : ℕ) : ℤ) = (y : ℤ) - x := by omega
      have hYcast : (((x + y) + k : ℕ) : ℤ) = (x : ℤ) + y + k := by push_cast; rfl
      rw [← hXcast, ← hYcast, Nat.cast_zero] at hpell
      exact caseII_not_t_eq_zero (by omega) (by omega) (by omega) hpell
    exact ⟨t, ht_pos, hsq, h2q⟩
  · rintro ⟨t, _, ht, h2q⟩
    have htZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 6 * (x : ℤ) * y + 4 * ((x : ℤ) + y) * k =
        (t : ℤ) ^ 2 := by
      exact_mod_cast ht
    have h2qZ : 2 * (q : ℤ) = (x : ℤ) + y + t := by exact_mod_cast h2q
    have hZ : 4 * ((q : ℤ) ^ 2 - (x : ℤ) * y - (q + k) * (x + y)) = 0 := by
      linear_combination (2 * (q : ℤ) - x - y + t) * h2qZ - htZ
    exact_mod_cast (show (q : ℤ) ^ 2 = (x : ℤ) * y + (q + k) * (x + y) by linarith)

private theorem caseII_even_of_pell {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hXY : X + k < Yhat)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (heven : Even (Yhat - k - X))
    (hc : (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2)) :
    2 * c₁ = Yhat - k - X ∧ 2 * c₂ = Yhat - k + X ∧ Even (Yhat + t + k) ∧
      2 * c₃ = Yhat + t + k ∧ c₂ - c₁ = X ∧ c₁ + c₂ + k = Yhat := by
  have hc₁ : c₁ = (Yhat - k - X) / 2 := congrArg Prod.fst hc
  have hc₂ : c₂ = (Yhat - k + X) / 2 := congrArg (fun p ↦ p.2.1) hc
  have hc₃ : c₃ = (Yhat + t + k) / 2 := congrArg (fun p ↦ p.2.2) hc
  obtain ⟨r, hr⟩ := heven
  have h2c₁ : 2 * c₁ = Yhat - k - X := by omega
  have h2c₂ : 2 * c₂ = Yhat - k + X := by omega
  have hXeq : c₂ - c₁ = X := by omega
  have hYeq : c₁ + c₂ + k = Yhat := by omega
  have hquad := (caseII_pell_identity c₁ c₂ t k).mp (by
    have h1 : (c₂ : ℤ) - c₁ = X := by omega
    have h2 : (c₁ : ℤ) + c₂ + k = Yhat := by omega
    rw [h1, h2]; exact hpell)
  have hquadZ : (c₁ : ℤ) ^ 2 + (c₂ : ℤ) ^ 2 + 6 * (c₁ : ℤ) * c₂ +
      4 * ((c₁ : ℤ) + c₂) * k = (t : ℤ) ^ 2 := by
    exact_mod_cast hquad
  have hdiff4 : (t : ℤ) ^ 2 - ((c₁ : ℤ) + c₂) ^ 2 =
      4 * ((c₁ : ℤ) * c₂ + ((c₁ : ℤ) + c₂) * k) := by
    linear_combination -hquadZ
  have hpar : (t : ℤ) % 2 = ((c₁ : ℤ) + c₂) % 2 := by
    rcases Nat.even_or_odd t with ⟨qt, rfl⟩ | ⟨qt, rfl⟩ <;>
      rcases Nat.even_or_odd (c₁ + c₂) with ⟨qs, hs⟩ | ⟨qs, hs⟩ <;>
      (try omega) <;>
      (have : (c₁ : ℤ) + c₂ = (↑(c₁ + c₂) : ℤ) := by push_cast; rfl
       rw [this, hs] at hdiff4; push_cast at hdiff4; ring_nf at hdiff4; omega)
  have heven3 : Even (Yhat + t + k) := ⟨(c₁ + c₂ + t + 2 * k) / 2, by omega⟩
  have h2c₃ : 2 * c₃ = Yhat + t + k := by obtain ⟨m, hm⟩ := heven3; omega
  exact ⟨h2c₁, h2c₂, heven3, h2c₃, hXeq, hYeq⟩

/-- Sufficiency theorem constructing a Case ii $DS$-triple `(c₁, c₂, c₃)` with
`dsRoot c₁ c₂ c₃ = c₃ - k` purely from the Pell parameters `(X, Yhat, t, k)`. -/
theorem caseII_isDSTriple_of_pell {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hX : 0 < X) (ht : 0 < t) (hk : 1 ≤ k) (hXY : X + k < Yhat) (hXc : X < t + 2 * k)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (heven : Even (Yhat - k - X))
    (hc : (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2)) :
    IsDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ dsRoot c₁ c₂ c₃ = c₃ - k ∧
      dsRoot c₁ c₂ c₃ < c₃ ∧ Even (Yhat + t + k) := by
  obtain ⟨h2c₁, h2c₂, heven3, h2c₃, _, _⟩ := caseII_even_of_pell hXY hpell heven hc
  have hc₁_pos : 0 < c₁ := by omega
  have hc₁₂ : c₁ < c₂ := by omega
  have hc₂₃ : c₂ < c₃ := by omega
  let q := c₃ - k
  have hqk : q + k = c₃ := by omega
  have hq_pos : 0 < q := by omega
  have h2q : 2 * q = c₁ + c₂ + t := by omega
  have hquad_pell := (caseII_pell_identity c₁ c₂ t k).mp (by
    have h1 : (c₂ : ℤ) - c₁ = X := by omega
    have h2 : (c₁ : ℤ) + c₂ + k = Yhat := by omega
    rw [h1, h2]; exact hpell)
  have hds_eq : dsQuadSum c₁ c₂ c₃ = q ^ 2 := by
    have hqeq := (caseII_quad_iff hc₁_pos hc₁₂ hk hq_pos).mpr ⟨t, ht, hquad_pell, h2q⟩
    rw [dsQuadSum_def, ← hqk]; linarith
  have hds : IsDSTriple c₁ c₂ c₃ :=
    IsDSTriple.of_dsQuadSum_eq_sq hc₁_pos hc₁₂.le hc₂₃.le hds_eq
  have hroot : dsRoot c₁ c₂ c₃ = c₃ - k := dsRoot_eq_of_dsQuadSum_eq_sq hds_eq
  exact ⟨hds, hc₁₂, hc₂₃, hroot, by omega, heven3⟩

/-- **Corollary 4** (`DescartesSteiner.tex`, lines 816–820): complete equivalence between Case ii
distinct-curvature $DS$-triples (`c₁ < c₂ < c₃` and `dsRoot c₁ c₂ c₃ < c₃`) and positive integer
solutions `(X, Yhat, t, k)` of $X^2 - 2 \widehat{Y}^2 = -(t^2 + 2 k^2)$ with $X + k < \widehat{Y}$,
$X < t + 2 k$, and `Even (Yhat - k - X)`. -/
theorem caseII_curvatures_from_pell {c₁ c₂ c₃ : ℕ} :
    (IsDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ dsRoot c₁ c₂ c₃ < c₃) ↔
      ∃ X Yhat t k : ℕ,
        0 < X ∧ 0 < t ∧ 1 ≤ k ∧ X + k < Yhat ∧ X < t + 2 * k ∧
          (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) ∧
          Even (Yhat - k - X) ∧
          (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) ∧
          dsRoot c₁ c₂ c₃ = c₃ - k := by
  constructor
  · rintro ⟨hds, hc₁₂, hc₂₃, hq_lt⟩
    let q := dsRoot c₁ c₂ c₃
    let k := c₃ - q
    have hqk : q + k = c₃ := by omega
    have hk : 1 ≤ k := by omega
    have hq_pos : 0 < q := hds.dsRoot_pos
    have hq_sq : q ^ 2 = c₁ * c₂ + (q + k) * (c₁ + c₂) := by
      have hsq : dsRoot c₁ c₂ c₃ ^ 2 = dsQuadSum c₁ c₂ c₃ := hds.dsRoot_sq
      rw [dsQuadSum_def] at hsq
      change q ^ 2 = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ at hsq
      rw [← hqk] at hsq; linarith
    obtain ⟨t, ht, hquad, h2q⟩ := (caseII_quad_iff hds.pos₁ hc₁₂ hk hq_pos).mp hq_sq
    let X := c₂ - c₁
    let Yhat := c₁ + c₂ + k
    have hX : 0 < X := by omega
    have hXY : X + k < Yhat := by have := hds.pos₁; omega
    have hXc : X < t + 2 * k := by omega
    have hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) := by
      have h1 : (X : ℤ) = (c₂ : ℤ) - c₁ := by omega
      have h2 : (Yhat : ℤ) = (c₁ : ℤ) + c₂ + k := by omega
      rw [h1, h2]; exact (caseII_pell_identity c₁ c₂ t k).mpr hquad
    have heven : Even (Yhat - k - X) := ⟨c₁, by omega⟩
    have hc : (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) := by
      ext <;> dsimp only <;> omega
    exact ⟨X, Yhat, t, k, hX, ht, hk, hXY, hXc, hpell, heven, hc, by dsimp only [q, k]; omega⟩
  · rintro ⟨X, Yhat, t, k, hX, ht, hk, hXY, hXc, hpell, heven, hc, _⟩
    have h := caseII_isDSTriple_of_pell hX ht hk hXY hXc hpell heven hc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

/-- Uniqueness of the Case ii parameters `(X, Yhat, t, k)` determined by `(c₁, c₂, c₃)`. -/
theorem caseII_params_unique {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hX : 0 < X) (ht : 0 < t) (hk : 1 ≤ k) (hXY : X + k < Yhat) (hXc : X < t + 2 * k)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (heven : Even (Yhat - k - X))
    (hc : (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2)) :
    X = c₂ - c₁ ∧ k = c₃ - dsRoot c₁ c₂ c₃ ∧ Yhat = c₁ + c₂ + k ∧
      t = 2 * dsRoot c₁ c₂ c₃ - (c₁ + c₂) := by
  obtain ⟨_, _, _, hroot, _, _⟩ := caseII_isDSTriple_of_pell hX ht hk hXY hXc hpell heven hc
  obtain ⟨h2c₁, h2c₂, _, h2c₃, hXeq, hYeq⟩ := caseII_even_of_pell hXY hpell heven hc
  omega

/-- Counterexamples disproving the printed upper bounds $k < \sqrt{2 x^2 + y^2}$
(`DescartesSteiner.tex`, line 780) and $k < \sqrt{X^2 + Y^2}$ (`DescartesSteiner.tex`, line 980)
at `[2, 3, 15]` ($k = 6 > \sqrt{26} > \sqrt{17}$) and `[1, 4, 33]` ($k = 20 > \sqrt{34} >
\sqrt{18}$, Table 4 line 1616). -/
theorem caseII_k_bound_counterexamples :
    (IsPrimitiveDSTriple 2 3 15 ∧ 2 < 3 ∧ 3 < 15 ∧ dsRoot 2 3 15 = 9 ∧ 15 - 9 = 6 ∧
      Real.sqrt (2 * (2 : ℝ) ^ 2 + (3 : ℝ) ^ 2) < 6 ∧
      Real.sqrt (((3 : ℝ) - 2) ^ 2 + ((2 : ℝ) + 3) ^ 2) < 6) ∧
    (IsPrimitiveDSTriple 1 4 33 ∧ 1 < 4 ∧ 4 < 33 ∧ dsRoot 1 4 33 = 13 ∧ 33 - 13 = 20 ∧
      Real.sqrt (2 * (1 : ℝ) ^ 2 + (4 : ℝ) ^ 2) < 20 ∧
      Real.sqrt (((4 : ℝ) - 1) ^ 2 + ((1 : ℝ) + 4) ^ 2) < 20) := by
  have h1 : IsPrimitiveDSTriple 1 4 33 :=
    IsPrimitiveDSTriple.of_dsQuadSum_eq_sq (q := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq1 : dsRoot 1 4 33 = 13 := dsRoot_eq_of_dsQuadSum_eq_sq (by decide)
  refine ⟨⟨isPrimitiveDSTriple_2_3_15.1, by decide, by decide, isPrimitiveDSTriple_2_3_15.2.1,
    by decide, Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩,
    ⟨h1, by decide, by decide, hq1, by decide,
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩⟩

/-! ### Primitivity Equivalence, Four-Type Classification, and Proposition 8 Counterexamples -/

private theorem int_gcd_nat (m n : ℕ) : Int.gcd (m : ℤ) (n : ℤ) = m.gcd n := by
  rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]

private theorem coprime_two_of_prime_ne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p.Coprime 2 :=
  hp.coprime_iff_not_dvd.mpr fun h2 ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)

private theorem two_dvd_of_sq_add_sq_even {a b : ℤ} {m : ℤ} (h : a ^ 2 + b ^ 2 = 2 * m) :
    (2 : ℤ) ∣ a + b := by
  have hsq : (a + b) ^ 2 = 2 * (m + a * b) := by linear_combination h
  have hsqN : 2 ∣ (a + b).natAbs ^ 2 :=
    Int.natCast_dvd_natCast.mp ⟨m + a * b, by push_cast; rw [sq_abs]; exact hsq⟩
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.prime_two.dvd_of_dvd_pow hsqN))

/-- Under the Case ii parametrization, primitivity of the curvature triple `(c₁, c₂, c₃)` is
equivalent to coprimality of $g_1 = \gcd(X, \widehat{Y})$ and $g_2 = \gcd(t, k)$. -/
theorem caseII_gcd_one_iff_coprime {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hX : 0 < X) (hXY : X + k < Yhat) (ht : 0 < t) (hk : 1 ≤ k)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (heven : Even (Yhat - k - X))
    (hc : (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2)) :
    (c₁.gcd c₂).gcd c₃ = 1 ↔ (Int.gcd X Yhat).Coprime (Int.gcd t k) := by
  rw [int_gcd_nat, int_gcd_nat, Nat.Coprime]
  obtain ⟨h2c₁, h2c₂, _, h2c₃, hXeq, _⟩ := caseII_even_of_pell hXY hpell heven hc
  constructor
  · intro hgcd
    by_contra hne1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpX : p ∣ X := hp_dvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hpY : p ∣ Yhat := hp_dvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hpt : p ∣ t := hp_dvd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have hpk : p ∣ k := hp_dvd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨X', rfl⟩ := hpX; obtain ⟨Y', rfl⟩ := hpY
      obtain ⟨t', rfl⟩ := hpt; obtain ⟨k', rfl⟩ := hpk
      have hc₁' : c₁ = Y' - k' - X' := by omega
      have hc₂' : c₂ = Y' - k' + X' := by omega
      have hc₃' : c₃ = Y' + t' + k' := by omega
      have hpell' : (X' : ℤ) ^ 2 + (t' : ℤ) ^ 2 =
          2 * ((Y' : ℤ) - k') * ((Y' : ℤ) + k') := by push_cast at hpell; linarith
      have h2_c : 2 ∣ (c₁.gcd c₂).gcd c₃ := by
        rcases Nat.even_or_odd (Y' - k') with ⟨m, _⟩ | ⟨m, _⟩
        · have hYk : (Y' : ℤ) - k' = 2 * m := by omega
          rw [hYk] at hpell'
          rcases Nat.even_or_odd X' with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
            rcases Nat.even_or_odd t' with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
            (try (push_cast at hpell'; ring_nf at hpell'; omega))
          exact Nat.dvd_gcd (Nat.dvd_gcd ⟨m - u, by omega⟩ ⟨m + u, by omega⟩)
            ⟨m + k' + v, by omega⟩
        · have hYk : (Y' : ℤ) - k' = 2 * m + 1 := by omega
          have hYk2 : (Y' : ℤ) + k' = 2 * (m + k') + 1 := by omega
          rw [hYk, hYk2] at hpell'
          rcases Nat.even_or_odd X' with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
            rcases Nat.even_or_odd t' with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
            (try (push_cast at hpell'; ring_nf at hpell'; omega))
          exact Nat.dvd_gcd (Nat.dvd_gcd ⟨m - u, by omega⟩ ⟨m + u + 1, by omega⟩)
            ⟨m + k' + v + 1, by omega⟩
      rw [hgcd] at h2_c; omega
    · have hp_cop := coprime_two_of_prime_ne hp hp2
      have hpc₁ : p ∣ c₁ := hp_cop.dvd_of_dvd_mul_left
        (h2c₁ ▸ Nat.dvd_sub (Nat.dvd_sub hpY hpk) hpX)
      have hpc₂ : p ∣ c₂ := hp_cop.dvd_of_dvd_mul_left
        (h2c₂ ▸ dvd_add (Nat.dvd_sub hpY hpk) hpX)
      have hpc₃ : p ∣ c₃ := hp_cop.dvd_of_dvd_mul_left (h2c₃ ▸ dvd_add (dvd_add hpY hpt) hpk)
      have hpgcd : p ∣ (c₁.gcd c₂).gcd c₃ := Nat.dvd_gcd (Nat.dvd_gcd hpc₁ hpc₂) hpc₃
      rw [hgcd] at hpgcd; exact hp.ne_one (Nat.dvd_one.mp hpgcd)
  · intro hcop
    by_contra hne1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpc₁ : p ∣ c₁ := hp_dvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hpc₂ : p ∣ c₂ := hp_dvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hpc₃ : p ∣ c₃ := hp_dvd.trans (Nat.gcd_dvd_right _ _)
    have hpX : p ∣ X := hXeq ▸ Nat.dvd_sub hpc₂ hpc₁
    have hpYk : (p : ℤ) ∣ (Yhat : ℤ) - k := by
      rw [show (Yhat : ℤ) - k = (c₁ : ℤ) + c₂ by omega]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hpc₁) (Int.natCast_dvd_natCast.mpr hpc₂)
    have hpt2 : (p : ℤ) ∣ (t : ℤ) ^ 2 := by
      rw [show (t : ℤ) ^ 2 = 2 * ((Yhat : ℤ) - k) * ((Yhat : ℤ) + k) - (X : ℤ) ^ 2 by linarith]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpYk 2) _)
        (dvd_pow (Int.natCast_dvd_natCast.mpr hpX) two_ne_zero)
    have hpt : p ∣ t := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by push_cast; exact hpt2))
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨u₁, hu₁⟩ := hpc₁; obtain ⟨u₂, hu₂⟩ := hpc₂; obtain ⟨u₃, hu₃⟩ := hpc₃
      have hX_eq : (X : ℤ) = 2 * ((u₂ : ℤ) - u₁) := by omega
      have hY_eq : (Yhat : ℤ) = (k : ℤ) + 2 * ((u₁ : ℤ) + u₂) := by omega
      let t' : ℤ := 2 * (u₃ : ℤ) - k - u₁ - u₂
      have ht_eq : (t : ℤ) = 2 * t' := by dsimp [t']; omega
      have hsq2 : ((u₂ : ℤ) - u₁) ^ 2 + t' ^ 2 =
          2 * ((k : ℤ) * ((u₁ : ℤ) + u₂) + ((u₁ : ℤ) + u₂) ^ 2) := by
        rw [hX_eq, hY_eq, ht_eq] at hpell; linarith
      obtain ⟨m, hm⟩ := two_dvd_of_sq_add_sq_even hsq2
      have hpkZ : (2 : ℤ) ∣ (k : ℤ) := ⟨(u₃ : ℤ) - u₁ - m, by dsimp [t'] at hm; linarith⟩
      have hpk : 2 ∣ k := Int.natCast_dvd_natCast.mp hpkZ
      have hpY : 2 ∣ Yhat := Int.natCast_dvd_natCast.mp
        (by rw [hY_eq]; exact dvd_add hpkZ ⟨u₁ + u₂, by ring⟩)
      have hdvd : 2 ∣ (X.gcd Yhat).gcd (t.gcd k) :=
        Nat.dvd_gcd (Nat.dvd_gcd hpX hpY) (Nat.dvd_gcd hpt hpk)
      rw [hcop] at hdvd; omega
    · have hp_cop := coprime_two_of_prime_ne hp hp2
      have hp2kZ : (p : ℤ) ∣ 2 * (k : ℤ) := by
        rw [show 2 * (k : ℤ) = 2 * (c₃ : ℤ) - ((c₁ : ℤ) + c₂) - t by omega]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpc₃) 2)
          (dvd_add (Int.natCast_dvd_natCast.mpr hpc₁) (Int.natCast_dvd_natCast.mpr hpc₂)))
          (Int.natCast_dvd_natCast.mpr hpt)
      have hpk : p ∣ k := hp_cop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hp2kZ)
      have hpY : p ∣ Yhat := Int.natCast_dvd_natCast.mp (by
        rw [show (Yhat : ℤ) = ((Yhat : ℤ) - k) + k by ring]
        exact dvd_add hpYk (Int.natCast_dvd_natCast.mpr hpk))
      have hdvd : p ∣ (X.gcd Yhat).gcd (t.gcd k) :=
        Nat.dvd_gcd (Nat.dvd_gcd hpX hpY) (Nat.dvd_gcd hpt hpk)
      rw [hcop] at hdvd; exact hp.ne_one (Nat.dvd_one.mp hdvd)

/-- Sufficiency theorem producing a primitive Case ii $DS$-triple from `(X, Yhat, t, k)`
satisfying the Case ii equations and $\gcd(X, \widehat{Y}) \perp \gcd(t, k)$. -/
theorem caseII_isPrimitiveDSTriple_of_pell {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hX : 0 < X) (ht : 0 < t) (hk : 1 ≤ k) (hXY : X + k < Yhat) (hXc : X < t + 2 * k)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (heven : Even (Yhat - k - X))
    (hc : (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2))
    (hcop : (Int.gcd X Yhat).Coprime (Int.gcd t k)) :
    IsPrimitiveDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧
      dsRoot c₁ c₂ c₃ = c₃ - k ∧ dsRoot c₁ c₂ c₃ < c₃ := by
  obtain ⟨hds, h12, h23, hroot, hlt, _⟩ :=
    caseII_isDSTriple_of_pell hX ht hk hXY hXc hpell heven hc
  have hgcd := (caseII_gcd_one_iff_coprime hX hXY ht hk hpell heven hc).mpr hcop
  exact ⟨(isPrimitiveDSTriple_iff _ _ _).mpr ⟨hds, hgcd⟩, h12, h23, hroot, hlt⟩

/-- Uniqueness within each conjugate indefinite orbit pair: along `familyIOrbit X' Y'`
(generated from $0 < X' < Y'$), $i = 0$ is the unique index satisfying $0 < X_i < Y_i$, while
no index in `familyIIOrbit X' Y'` satisfies $0 < X_i < Y_i$. -/
theorem posFundProperIndefSolutions_unique_in_conjugate_pair {X' Y' : ℕ}
    (hX : 0 < X') (hXY : X' < Y') :
    (∀ i : ℤ,
        0 < familyIOrbit X' Y' i 0 ∧ familyIOrbit X' Y' i 0 < familyIOrbit X' Y' i 1 ↔
          i = 0) ∧
      (∀ i : ℤ,
        ¬ (0 < familyIIOrbit X' Y' i 0 ∧ familyIIOrbit X' Y' i 0 < familyIIOrbit X' Y' i 1)) := by
  have hXZ : (0 : ℤ) < X' := by exact_mod_cast hX
  have hXYZ : (X' : ℤ) < Y' := by exact_mod_cast hXY
  refine ⟨fun i ↦ ⟨fun ⟨h0, h01⟩ ↦ ?_, fun hi ↦ ?_⟩, fun i ⟨h0, h01⟩ ↦ ?_⟩
  · rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · have := (familyIOrbit_regions hXZ hXYZ i).2.2 hlt; omega
    · rfl
    · have := (familyIOrbit_regions hXZ hXYZ i).2.1 hgt; omega
  · subst hi; exact (familyIOrbit_regions hXZ hXYZ 0).1 rfl
  · rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · have := (familyIIOrbit_regions hXZ hXYZ i).2.2 hlt; omega
    · have := (familyIIOrbit_regions hXZ hXYZ 0).1 rfl; omega
    · have := (familyIIOrbit_regions hXZ hXYZ i).2.1 hgt; omega

/-- Type a Case ii structure: both $(X, \widehat{Y})$ and $(t, k)$ are proper ($g_1 = g_2 = 1$),
with $3 \le a$ and $2^{P_1(a) - 1}$ positive proper solutions on both sides. -/
def IsCaseIITypeA (X Yhat t k : ℕ) : Prop :=
  X.gcd Yhat = 1 ∧ t.gcd k = 1 ∧ 3 ≤ t ^ 2 + 2 * k ^ 2 ∧
    (X, Yhat) ∈ posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2) ∧
    (t, k) ∈ posProperDefSolutions (t ^ 2 + 2 * k ^ 2) ∧
    (posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) - 1) ∧
    (posProperDefSolutions (t ^ 2 + 2 * k ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) - 1)

theorem isCaseIITypeA_def (X Yhat t k : ℕ) :
    IsCaseIITypeA X Yhat t k =
      (X.gcd Yhat = 1 ∧ t.gcd k = 1 ∧ 3 ≤ t ^ 2 + 2 * k ^ 2 ∧
        (X, Yhat) ∈ posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (t, k) ∈ posProperDefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) - 1) ∧
        (posProperDefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) - 1)) := by rfl

@[simp, grind =]
theorem isCaseIITypeA_iff (X Yhat t k : ℕ) :
    IsCaseIITypeA X Yhat t k ↔
      X.gcd Yhat = 1 ∧ t.gcd k = 1 ∧ 3 ≤ t ^ 2 + 2 * k ^ 2 ∧
        (X, Yhat) ∈ posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (t, k) ∈ posProperDefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) - 1) ∧
        (posProperDefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) - 1) := by rfl

/-- Type b Case ii structure: $(X, \widehat{Y}) = g_1 (\widetilde{X}, \widetilde{\widehat{Y}})$
is improper ($1 < g_1$) with $\widetilde{a} = b \ge 3$, while $(t, k)$ is proper ($g_2 = 1$). -/
def IsCaseIITypeB (X Yhat t k : ℕ) : Prop :=
  1 < X.gcd Yhat ∧ t.gcd k = 1 ∧ (X.gcd Yhat) ^ 2 ∣ t ^ 2 + 2 * k ^ 2 ∧
    3 ≤ (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2 ∧
    (∃ X0 Y0 : ℕ, X = X.gcd Yhat * X0 ∧ Yhat = X.gcd Yhat * Y0 ∧
      (X0, Y0) ∈ posFundProperIndefSolutions ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2)) ∧
    (posFundProperIndefSolutions ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2) - 1) ∧
    (t, k) ∈ posProperDefSolutions (t ^ 2 + 2 * k ^ 2) ∧
    (posProperDefSolutions (t ^ 2 + 2 * k ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) +
        primeFactorsMod8Count 3 (t ^ 2 + 2 * k ^ 2) - 1)

theorem isCaseIITypeB_def (X Yhat t k : ℕ) :
    IsCaseIITypeB X Yhat t k =
      (1 < X.gcd Yhat ∧ t.gcd k = 1 ∧ (X.gcd Yhat) ^ 2 ∣ t ^ 2 + 2 * k ^ 2 ∧
        3 ≤ (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2 ∧
        (∃ X0 Y0 : ℕ, X = X.gcd Yhat * X0 ∧ Yhat = X.gcd Yhat * Y0 ∧
          (X0, Y0) ∈ posFundProperIndefSolutions ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2)) ∧
        (posFundProperIndefSolutions ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2) - 1) ∧
        (t, k) ∈ posProperDefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (posProperDefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) +
            primeFactorsMod8Count 3 (t ^ 2 + 2 * k ^ 2) - 1)) := by rfl

@[simp, grind =]
theorem isCaseIITypeB_iff (X Yhat t k : ℕ) :
    IsCaseIITypeB X Yhat t k ↔
      1 < X.gcd Yhat ∧ t.gcd k = 1 ∧ (X.gcd Yhat) ^ 2 ∣ t ^ 2 + 2 * k ^ 2 ∧
        3 ≤ (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2 ∧
        (∃ X0 Y0 : ℕ, X = X.gcd Yhat * X0 ∧ Yhat = X.gcd Yhat * Y0 ∧
          (X0, Y0) ∈ posFundProperIndefSolutions ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2)) ∧
        (posFundProperIndefSolutions ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat) ^ 2) - 1) ∧
        (t, k) ∈ posProperDefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (posProperDefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) +
            primeFactorsMod8Count 3 (t ^ 2 + 2 * k ^ 2) - 1) := by rfl

/-- Type c Case ii structure: $(X, \widehat{Y})$ is proper ($g_1 = 1$), while
$(t, k) = g_2 (\widetilde{t}, \widetilde{k})$ is improper ($1 < g_2$) with
$\widetilde{a} = b \ge 3$. -/
def IsCaseIITypeC (X Yhat t k : ℕ) : Prop :=
  X.gcd Yhat = 1 ∧ 1 < t.gcd k ∧ 3 ≤ (t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2 ∧
    (X, Yhat) ∈ posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2) ∧
    (posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) +
        primeFactorsMod8Count 7 (t ^ 2 + 2 * k ^ 2) - 1) ∧
    (∃ t0 k0 : ℕ, t = t.gcd k * t0 ∧ k = t.gcd k * k0 ∧
      (t0, k0) ∈ posProperDefSolutions ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2)) ∧
    (posProperDefSolutions ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2) - 1)

theorem isCaseIITypeC_def (X Yhat t k : ℕ) :
    IsCaseIITypeC X Yhat t k =
      (X.gcd Yhat = 1 ∧ 1 < t.gcd k ∧ 3 ≤ (t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2 ∧
        (X, Yhat) ∈ posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) +
            primeFactorsMod8Count 7 (t ^ 2 + 2 * k ^ 2) - 1) ∧
        (∃ t0 k0 : ℕ, t = t.gcd k * t0 ∧ k = t.gcd k * k0 ∧
          (t0, k0) ∈ posProperDefSolutions ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2)) ∧
        (posProperDefSolutions ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2) - 1)) := by rfl

@[simp, grind =]
theorem isCaseIITypeC_iff (X Yhat t k : ℕ) :
    IsCaseIITypeC X Yhat t k ↔
      X.gcd Yhat = 1 ∧ 1 < t.gcd k ∧ 3 ≤ (t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2 ∧
        (X, Yhat) ∈ posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2) ∧
        (posFundProperIndefSolutions (t ^ 2 + 2 * k ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 (t ^ 2 + 2 * k ^ 2) +
            primeFactorsMod8Count 7 (t ^ 2 + 2 * k ^ 2) - 1) ∧
        (∃ t0 k0 : ℕ, t = t.gcd k * t0 ∧ k = t.gcd k * k0 ∧
          (t0, k0) ∈ posProperDefSolutions ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2)) ∧
        (posProperDefSolutions ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2)).card =
          2 ^ (primeFactorsMod8Count 1 ((t ^ 2 + 2 * k ^ 2) / (t.gcd k) ^ 2) - 1) := by rfl

/-- Type d Case ii structure: both $(X, \widehat{Y})$ and $(t, k)$ are improper ($1 < g_1$ and
$1 < g_2$) with $1 \le b = a / (g_1^2 g_2^2)$. -/
def IsCaseIITypeD (X Yhat t k : ℕ) : Prop :=
  1 < X.gcd Yhat ∧ 1 < t.gcd k ∧
    1 ≤ (t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2) ∧
    (∃ X0 Y0 : ℕ, X = X.gcd Yhat * X0 ∧ Yhat = X.gcd Yhat * Y0 ∧
      (X0, Y0) ∈ posFundProperIndefSolutions
        ((t.gcd k) ^ 2 * ((t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2)))) ∧
    (∃ t0 k0 : ℕ, t = t.gcd k * t0 ∧ k = t.gcd k * k0 ∧
      (t0, k0) ∈ posProperDefSolutions
        ((X.gcd Yhat) ^ 2 * ((t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2))))

theorem isCaseIITypeD_def (X Yhat t k : ℕ) :
    IsCaseIITypeD X Yhat t k =
      (1 < X.gcd Yhat ∧ 1 < t.gcd k ∧
        1 ≤ (t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2) ∧
        (∃ X0 Y0 : ℕ, X = X.gcd Yhat * X0 ∧ Yhat = X.gcd Yhat * Y0 ∧
          (X0, Y0) ∈ posFundProperIndefSolutions
            ((t.gcd k) ^ 2 * ((t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2)))) ∧
        (∃ t0 k0 : ℕ, t = t.gcd k * t0 ∧ k = t.gcd k * k0 ∧
          (t0, k0) ∈ posProperDefSolutions
            ((X.gcd Yhat) ^ 2 * ((t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2))))) := by
  rfl

@[simp, grind =]
theorem isCaseIITypeD_iff (X Yhat t k : ℕ) :
    IsCaseIITypeD X Yhat t k ↔
      1 < X.gcd Yhat ∧ 1 < t.gcd k ∧
        1 ≤ (t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2) ∧
        (∃ X0 Y0 : ℕ, X = X.gcd Yhat * X0 ∧ Yhat = X.gcd Yhat * Y0 ∧
          (X0, Y0) ∈ posFundProperIndefSolutions
            ((t.gcd k) ^ 2 * ((t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2)))) ∧
        (∃ t0 k0 : ℕ, t = t.gcd k * t0 ∧ k = t.gcd k * k0 ∧
          (t0, k0) ∈ posProperDefSolutions
            ((X.gcd Yhat) ^ 2 * ((t ^ 2 + 2 * k ^ 2) / ((X.gcd Yhat) ^ 2 * (t.gcd k) ^ 2)))) := by
  rfl

/-- Pairwise mutual exclusivity of the four Case ii types a, b, c, d. -/
theorem isCaseIIType_pairwise_disjoint (X Yhat t k : ℕ) :
    ¬ (IsCaseIITypeA X Yhat t k ∧ IsCaseIITypeB X Yhat t k) ∧
      ¬ (IsCaseIITypeA X Yhat t k ∧ IsCaseIITypeC X Yhat t k) ∧
      ¬ (IsCaseIITypeA X Yhat t k ∧ IsCaseIITypeD X Yhat t k) ∧
      ¬ (IsCaseIITypeB X Yhat t k ∧ IsCaseIITypeC X Yhat t k) ∧
      ¬ (IsCaseIITypeB X Yhat t k ∧ IsCaseIITypeD X Yhat t k) ∧
      ¬ (IsCaseIITypeC X Yhat t k ∧ IsCaseIITypeD X Yhat t k) := by
  simp only [isCaseIITypeA_iff, isCaseIITypeB_iff, isCaseIITypeC_iff, isCaseIITypeD_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro ⟨h1, h2⟩ <;> omega

private theorem pell_posFund_of_gcd_div {X Yhat t k : ℕ}
    (hX : 0 < X) (hXY : X < Yhat)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2)) :
    let g₁ := X.gcd Yhat
    let a := t ^ 2 + 2 * k ^ 2
    0 < g₁ ∧ g₁ ^ 2 ∣ a ∧ 7 ≤ a / g₁ ^ 2 ∧
      X = g₁ * (X / g₁) ∧ Yhat = g₁ * (Yhat / g₁) ∧
      (X / g₁, Yhat / g₁) ∈ posFundProperIndefSolutions (a / g₁ ^ 2) := by
  intro g₁ a
  have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left Yhat hX
  have hXd : X = g₁ * (X / g₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left X Yhat)).symm
  have hYd : Yhat = g₁ * (Yhat / g₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right X Yhat)).symm
  have hcop : (X / g₁).Coprime (Yhat / g₁) := Nat.coprime_div_gcd_div_gcd hg1_pos
  have hX0 : 0 < X / g₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hXd; omega
  have hXY0 : X / g₁ < Yhat / g₁ := by nlinarith
  let a₁ := 2 * (Yhat / g₁) ^ 2 - (X / g₁) ^ 2
  have ha1_ge : 7 ≤ a₁ := by
    have hY02 : 2 ≤ Yhat / g₁ := by omega
    have hX01 : 1 ≤ X / g₁ := hX0
    have h1 : (X / g₁) ^ 2 + 3 ≤ (Yhat / g₁) ^ 2 := by nlinarith
    have h2 : 4 ≤ (Yhat / g₁) ^ 2 := by nlinarith
    dsimp only [a₁]; omega
  have hpell0 : ((X / g₁ : ℕ) : ℤ) ^ 2 - 2 * ((Yhat / g₁ : ℕ) : ℤ) ^ 2 = -(a₁ : ℤ) := by
    have hsq_lt : (X / g₁) ^ 2 < 2 * (Yhat / g₁) ^ 2 := by nlinarith
    dsimp only [a₁]; zify [hsq_lt.le]; ring
  have ha_eq : a = g₁ ^ 2 * a₁ := by
    have haZ : (a : ℤ) = (g₁ : ℤ) ^ 2 * (a₁ : ℤ) := by
      have hX_Z : (X : ℤ) = (g₁ : ℤ) * (X / g₁ : ℕ) := by exact_mod_cast hXd
      have hY_Z : (Yhat : ℤ) = (g₁ : ℤ) * (Yhat / g₁ : ℕ) := by exact_mod_cast hYd
      have h1 : (a : ℤ) = 2 * (Yhat : ℤ) ^ 2 - (X : ℤ) ^ 2 := by
        dsimp only [a]; push_cast; linarith
      rw [h1, hX_Z, hY_Z]; linear_combination -((g₁ : ℤ) ^ 2) * hpell0
    exact_mod_cast haZ
  have hdvd : g₁ ^ 2 ∣ a := ⟨a₁, ha_eq⟩
  rw [show a / g₁ ^ 2 = a₁ by rw [ha_eq, Nat.mul_div_right _ (pow_pos hg1_pos 2)]]
  exact ⟨hg1_pos, hdvd, ha1_ge, hXd, hYd,
    mem_posFundProperIndefSolutions.mpr ⟨hX0, hXY0, hcop, hpell0⟩⟩

private theorem def_posProper_of_gcd_div {t k : ℕ} (ht : 0 < t) (hk : 1 ≤ k) :
    let g₂ := t.gcd k
    let a := t ^ 2 + 2 * k ^ 2
    0 < g₂ ∧ g₂ ^ 2 ∣ a ∧ 3 ≤ a / g₂ ^ 2 ∧
      t = g₂ * (t / g₂) ∧ k = g₂ * (k / g₂) ∧
      (t / g₂, k / g₂) ∈ posProperDefSolutions (a / g₂ ^ 2) := by
  intro g₂ a
  have hg2_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left k ht
  have htd : t = g₂ * (t / g₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left t k)).symm
  have hkd : k = g₂ * (k / g₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right t k)).symm
  have hcop : (t / g₂).Coprime (k / g₂) := Nat.coprime_div_gcd_div_gcd hg2_pos
  have ht0 : 0 < t / g₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htd; omega
  have hk0 : 0 < k / g₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hkd; omega
  let a₂ := (t / g₂) ^ 2 + 2 * (k / g₂) ^ 2
  have ht2 : 1 ≤ (t / g₂) ^ 2 := Nat.one_le_pow 2 _ ht0
  have hk2 : 1 ≤ (k / g₂) ^ 2 := Nat.one_le_pow 2 _ hk0
  have ha2_ge : 3 ≤ a₂ := by dsimp only [a₂]; omega
  have ha_eq : a = g₂ ^ 2 * a₂ := by
    calc a = (g₂ * (t / g₂)) ^ 2 + 2 * (g₂ * (k / g₂)) ^ 2 := by rw [← htd, ← hkd]
      _ = g₂ ^ 2 * a₂ := by dsimp only [a₂]; ring
  have hdvd : g₂ ^ 2 ∣ a := ⟨a₂, ha_eq⟩
  rw [show a / g₂ ^ 2 = a₂ by rw [ha_eq, Nat.mul_div_right _ (pow_pos hg2_pos 2)]]
  exact ⟨hg2_pos, hdvd, ha2_ge, htd, hkd,
    mem_posProperDefSolutions.mpr ⟨ht0, hk0, hcop, rfl⟩⟩

private theorem primeFactorsMod8Count_eq_zero_of_forall {r m : ℕ}
    (h : ∀ p ∈ m.primeFactors, p % 8 ≠ r) : primeFactorsMod8Count r m = 0 := by
  rw [primeFactorsMod8Count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

private theorem caseII_prime_structure {g₁ g₂ a a₁ a₂ X0 Y0 t0 k0 : ℕ}
    (hg1_pos : 0 < g₁) (hg2_pos : 0 < g₂) (hcop : g₁.Coprime g₂)
    (ha1_ge : 7 ≤ a₁) (ha2_ge : 3 ≤ a₂)
    (ha1 : a = g₁ ^ 2 * a₁) (ha2 : a = g₂ ^ 2 * a₂)
    (hsol1 : (X0, Y0) ∈ posFundProperIndefSolutions a₁)
    (hsol2 : (t0, k0) ∈ posProperDefSolutions a₂) :
    let b := a / (g₁ ^ 2 * g₂ ^ 2)
    a = (g₁ * g₂) ^ 2 * b ∧ 1 ≤ b ∧ a₁ = g₂ ^ 2 * b ∧ a₂ = g₁ ^ 2 * b ∧
      (¬ 2 ∣ g₁ ∧ ∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3) ∧
      (¬ 2 ∣ g₂ ∧ ∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
      (¬ 4 ∣ b ∧ ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1) := by
  intro b
  have hcop2 : (g₁ ^ 2).Coprime (g₂ ^ 2) := hcop.pow 2 2
  have hdvd12 : g₁ ^ 2 * g₂ ^ 2 ∣ a := hcop2.mul_dvd_of_dvd_of_dvd ⟨a₁, ha1⟩ ⟨a₂, ha2⟩
  have ha_pos : 0 < a := by rw [ha1]; exact Nat.mul_pos (pow_pos hg1_pos 2) (by omega)
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd ha_pos hdvd12)
    (Nat.mul_pos (pow_pos hg1_pos 2) (pow_pos hg2_pos 2))
  have ha_b : a = (g₁ * g₂) ^ 2 * b := by
    calc a = (g₁ ^ 2 * g₂ ^ 2) * b := (Nat.mul_div_cancel' hdvd12).symm
      _ = (g₁ * g₂) ^ 2 * b := by ring
  have ha1_b : a₁ = g₂ ^ 2 * b := Nat.eq_of_mul_eq_mul_left (pow_pos hg1_pos 2)
    (by calc g₁ ^ 2 * a₁ = a := ha1.symm
      _ = (g₁ * g₂) ^ 2 * b := ha_b
      _ = g₁ ^ 2 * (g₂ ^ 2 * b) := by ring)
  have ha2_b : a₂ = g₁ ^ 2 * b := Nat.eq_of_mul_eq_mul_left (pow_pos hg2_pos 2)
    (by calc g₂ ^ 2 * a₂ = a := ha2.symm
      _ = (g₁ * g₂) ^ 2 * b := ha_b
      _ = g₂ ^ 2 * (g₁ ^ 2 * b) := by ring)
  obtain ⟨hX0, hXY0, hcop1, heq1⟩ := mem_posFundProperIndefSolutions.mp hsol1
  obtain ⟨ht0, hk0, hcop2d, heq2⟩ := mem_posProperDefSolutions.mp hsol2
  have hP1 := (exists_properIndef_iff (by omega : 2 ≤ a₁)).mp
    ⟨X0, Y0, Nat.isCoprime_iff_coprime.mpr hcop1, by omega, heq1⟩
  have hP2 := (exists_properDef_iff (by omega : 2 ≤ a₂)).mp
    ⟨t0, k0, Nat.isCoprime_iff_coprime.mpr hcop2d, by omega, by exact_mod_cast heq2⟩
  have hnot2_g1 : ¬ 2 ∣ g₁ := fun ⟨m, hm⟩ ↦ hP2.1 ⟨m ^ 2 * b, by rw [ha2_b, hm]; ring⟩
  have hnot2_g2 : ¬ 2 ∣ g₂ := fun ⟨m, hm⟩ ↦ hP1.1 ⟨m ^ 2 * b, by rw [ha1_b, hm]; ring⟩
  have hnot4_b : ¬ 4 ∣ b := fun ⟨m, hm⟩ ↦ hP1.1 ⟨g₂ ^ 2 * m, by rw [ha1_b, hm]; ring⟩
  have hg1_fac : ∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3 := fun p hp ↦ by
    have hpm := Nat.mem_primeFactors.mp hp
    have hp_ne2 : p ≠ 2 := fun h2 ↦ hnot2_g1 (h2 ▸ hpm.2.1)
    have hpa2 : p ∣ a₂ := dvd_trans (dvd_pow hpm.2.1 two_ne_zero) ⟨b, ha2_b⟩
    exact hP2.2 p (Nat.mem_primeFactors.mpr ⟨hpm.1, hpa2, by omega⟩) hp_ne2
  have hg2_fac : ∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := fun p hp ↦ by
    have hpm := Nat.mem_primeFactors.mp hp
    have hp_ne2 : p ≠ 2 := fun h2 ↦ hnot2_g2 (h2 ▸ hpm.2.1)
    have hpa1 : p ∣ a₁ := dvd_trans (dvd_pow hpm.2.1 two_ne_zero) ⟨b, ha1_b⟩
    exact hP1.2 p (Nat.mem_primeFactors.mpr ⟨hpm.1, hpa1, by omega⟩) hp_ne2
  have hb_fac : ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1 := fun p hp hp2 ↦ by
    have hpm := Nat.mem_primeFactors.mp hp
    have hpa1 : p ∣ a₁ := dvd_trans hpm.2.1 (by rw [ha1_b]; exact dvd_mul_left _ _)
    have hpa2 : p ∣ a₂ := dvd_trans hpm.2.1 (by rw [ha2_b]; exact dvd_mul_left _ _)
    have h17 := hP1.2 p (Nat.mem_primeFactors.mpr ⟨hpm.1, hpa1, by omega⟩) hp2
    have h13 := hP2.2 p (Nat.mem_primeFactors.mpr ⟨hpm.1, hpa2, by omega⟩) hp2
    rcases h17 with h | h <;> rcases h13 with h' | h' <;> omega
  exact ⟨ha_b, hb_pos, ha1_b, ha2_b, ⟨hnot2_g1, hg1_fac⟩, ⟨hnot2_g2, hg2_fac⟩,
    ⟨hnot4_b, hb_fac⟩⟩

private theorem indef_mem_fund {a : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ posFundProperIndefSolutions a) : (fundProperIndefSolutions a).Nonempty := by
  obtain ⟨_, hlt, hcop, heq⟩ := mem_posFundProperIndefSolutions.mp hp
  exact ⟨((p.1 : ℤ), (p.2 : ℤ)), mem_fundProperIndefSolutions.mpr
    ⟨Nat.isCoprime_iff_coprime.mpr hcop,
      by rw [abs_of_pos (by omega : (0 : ℤ) < p.1)]; exact Int.ofNat_lt.mpr hlt,
      by omega, heq⟩⟩

private theorem def_mem_proper {a : ℕ} {p : ℕ × ℕ} (hp : p ∈ posProperDefSolutions a) :
    (properDefSolutions a).Nonempty := by
  obtain ⟨_, hk, hcop, heq⟩ := mem_posProperDefSolutions.mp hp
  exact ⟨((p.1 : ℤ), (p.2 : ℤ)), mem_properDefSolutions.mpr
    ⟨Nat.isCoprime_iff_coprime.mpr hcop, by omega, by dsimp only at heq ⊢; exact_mod_cast heq⟩⟩

/-- **Proposition 8 (Complete 4-Type Classification)** (`DescartesSteiner.tex`, lines 982–1029,
1068–1078): complete `↔` structural decomposition of any Case ii primitive $DS$-triple
`(c₁, c₂, c₃)` into Types a, b, c, and d (noting that Type d is attained with $b \ge 1$). -/
theorem caseII_type_classification {c₁ c₂ c₃ : ℕ} :
    (IsPrimitiveDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ dsRoot c₁ c₂ c₃ < c₃) ↔
      ∃ X Yhat t k : ℕ,
        let g₁ := Int.gcd X Yhat
        let g₂ := Int.gcd t k
        let a := t ^ 2 + 2 * k ^ 2
        let b := a / (g₁ ^ 2 * g₂ ^ 2)
        0 < X ∧ 0 < t ∧ 1 ≤ k ∧ X + k < Yhat ∧ X < t + 2 * k ∧
        Even (Yhat - k - X) ∧
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) ∧
        dsRoot c₁ c₂ c₃ = c₃ - k ∧
        (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -(a : ℤ) ∧
        a = (g₁ * g₂) ^ 2 * b ∧ 1 ≤ b ∧ g₁.Coprime g₂ ∧
        (¬ 2 ∣ g₁ ∧ ∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3) ∧
        (¬ 2 ∣ g₂ ∧ ∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
        (¬ 4 ∣ b ∧ ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1) ∧
        (IsCaseIITypeA X Yhat t k ∨ IsCaseIITypeB X Yhat t k ∨
          IsCaseIITypeC X Yhat t k ∨ IsCaseIITypeD X Yhat t k) := by
  constructor
  · rw [isPrimitiveDSTriple_iff]
    rintro ⟨⟨hds, hgcd⟩, hc₁₂, hc₂₃, hq_lt⟩
    obtain ⟨X, Yhat, t, k, hX, ht, hk, hXY, hXc, hpell, heven, hc, hroot⟩ :=
      caseII_curvatures_from_pell.mp ⟨hds, hc₁₂, hc₂₃, hq_lt⟩
    have hcop_gcd : (Int.gcd X Yhat).Coprime (Int.gcd t k) :=
      (caseII_gcd_one_iff_coprime hX hXY ht hk hpell heven hc).mp hgcd
    rw [int_gcd_nat, int_gcd_nat] at hcop_gcd
    obtain ⟨hg1_pos, hdvd1, ha1_ge, hXd, hYd, hsol1⟩ :=
      pell_posFund_of_gcd_div hX (by omega : X < Yhat) hpell
    obtain ⟨hg2_pos, hdvd2, ha2_ge, htd, hkd, hsol2⟩ := def_posProper_of_gcd_div ht hk
    let g₁ := X.gcd Yhat; let g₂ := t.gcd k; let a := t ^ 2 + 2 * k ^ 2
    let a₁ := a / g₁ ^ 2; let a₂ := a / g₂ ^ 2; let b := a / (g₁ ^ 2 * g₂ ^ 2)
    have ha1 : a = g₁ ^ 2 * a₁ := (Nat.mul_div_cancel' hdvd1).symm
    have ha2 : a = g₂ ^ 2 * a₂ := (Nat.mul_div_cancel' hdvd2).symm
    obtain ⟨ha_b, hb_pos, ha1_b, ha2_b, hg1_str, hg2_str, hb_str⟩ :=
      caseII_prime_structure hg1_pos hg2_pos hcop_gcd ha1_ge ha2_ge ha1 ha2 hsol1 hsol2
    have h_ci : ∀ m, 3 ≤ m → (p : ℕ × ℕ) → p ∈ posFundProperIndefSolutions m →
        (posFundProperIndefSolutions m).card =
          2 ^ (primeFactorsMod8Count 1 m + primeFactorsMod8Count 7 m - 1) :=
      fun _ hm _ hp ↦ (card_posFundProperIndefSolutions hm (indef_mem_fund hp)).2.2
    have h_cd : ∀ m, 3 ≤ m → (p : ℕ × ℕ) → p ∈ posProperDefSolutions m →
        (posProperDefSolutions m).card =
          2 ^ (primeFactorsMod8Count 1 m + primeFactorsMod8Count 3 m - 1) :=
      fun _ hm _ hp ↦ (card_posProperDefSolutions hm (def_mem_proper hp)).2.2
    have hP_b : ∀ r, r = 3 ∨ r = 7 → ∀ m, m = b → primeFactorsMod8Count r m = 0 := by
      rintro r hr m rfl
      exact primeFactorsMod8Count_eq_zero_of_forall fun p hp _ ↦ by
        have := hb_str.2 p hp (fun h2 ↦ by subst h2; omega)
        rcases hr with rfl | rfl <;> omega
    have h_branch : IsCaseIITypeA X Yhat t k ∨ IsCaseIITypeB X Yhat t k ∨
        IsCaseIITypeC X Yhat t k ∨ IsCaseIITypeD X Yhat t k := by
      have hsol1_base : X.gcd Yhat = 1 → (X, Yhat) ∈ posFundProperIndefSolutions a := fun hg ↦ by
        simp only [hg, Nat.div_one, one_pow] at hsol1; exact hsol1
      have hsol2_base : t.gcd k = 1 → (t, k) ∈ posProperDefSolutions a := fun hg ↦ by
        simp only [hg, Nat.div_one, one_pow] at hsol2; exact hsol2
      rcases eq_or_lt_of_le (show 1 ≤ X.gcd Yhat from hg1_pos) with hg1_eq | hg1_gt <;>
        rcases eq_or_lt_of_le (show 1 ≤ t.gcd k from hg2_pos) with hg2_eq | hg2_gt
      · left
        have hb_eq : a = b := by
          dsimp only [b, g₁, g₂]; simp only [← hg1_eq, ← hg2_eq, one_pow, one_mul, Nat.div_one]
        have ha_ge : 3 ≤ a := by
          rw [show a = a₁ by dsimp only [a₁, g₁]; rw [← hg1_eq, one_pow, Nat.div_one]]
          exact Nat.le_trans (by decide : 3 ≤ 7) ha1_ge
        have hc1 := h_ci a ha_ge _ (hsol1_base hg1_eq.symm)
        have hc2 := h_cd a ha_ge _ (hsol2_base hg2_eq.symm)
        rw [hP_b 7 (Or.inr rfl) a hb_eq, add_zero] at hc1
        rw [hP_b 3 (Or.inl rfl) a hb_eq, add_zero] at hc2
        exact isCaseIITypeA_iff X Yhat t k |>.mpr ⟨hg1_eq.symm, hg2_eq.symm, ha_ge,
          hsol1_base hg1_eq.symm, hsol2_base hg2_eq.symm, hc1, hc2⟩
      · right; right; left
        have hb_eq : a₂ = b := by
          dsimp only [a₂, b, g₁, g₂]; rw [ha2_b]; simp only [← hg1_eq, one_pow, one_mul]
        have ha_ge : 3 ≤ a := by
          rw [show a = a₁ by dsimp only [a₁, g₁]; rw [← hg1_eq, one_pow, Nat.div_one]]
          exact Nat.le_trans (by decide : 3 ≤ 7) ha1_ge
        have hc2 := h_cd a₂ ha2_ge _ hsol2
        rw [hP_b 3 (Or.inl rfl) a₂ hb_eq, add_zero] at hc2
        exact isCaseIITypeC_iff X Yhat t k |>.mpr ⟨hg1_eq.symm, hg2_gt, ha2_ge,
          hsol1_base hg1_eq.symm, h_ci a ha_ge _ (hsol1_base hg1_eq.symm),
          ⟨t / g₂, k / g₂, htd, hkd, hsol2⟩, hc2⟩
      · right; left
        have hb_eq : a₁ = b := by
          dsimp only [a₁, b, g₁, g₂]; rw [ha1_b]; simp only [← hg2_eq, one_pow, one_mul, mul_one]
        have ha1_ge3 : 3 ≤ a₁ := Nat.le_trans (by decide : 3 ≤ 7) ha1_ge
        have hc1 := h_ci a₁ ha1_ge3 _ hsol1
        rw [hP_b 7 (Or.inr rfl) a₁ hb_eq, add_zero] at hc1
        have ha_ge : 3 ≤ a := by
          rw [show a = a₂ by dsimp only [a₂, g₂]; rw [← hg2_eq, one_pow, Nat.div_one]]; exact ha2_ge
        exact isCaseIITypeB_iff X Yhat t k |>.mpr ⟨hg1_gt, hg2_eq.symm, hdvd1, ha1_ge3,
          ⟨X / g₁, Yhat / g₁, hXd, hYd, hsol1⟩, hc1, hsol2_base hg2_eq.symm,
          h_cd a ha_ge _ (hsol2_base hg2_eq.symm)⟩
      · right; right; right
        exact isCaseIITypeD_iff X Yhat t k |>.mpr ⟨hg1_gt, hg2_gt, hb_pos,
          ⟨X / g₁, Yhat / g₁, hXd, hYd, ha1_b ▸ hsol1⟩,
          ⟨t / g₂, k / g₂, htd, hkd, ha2_b ▸ hsol2⟩⟩
    have hpell_a : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -(a : ℤ) := by
      dsimp only [a]; push_cast; exact hpell
    refine ⟨X, Yhat, t, k, hX, ht, hk, hXY, hXc, heven, hc, hroot, hpell_a, ?_, ?_, ?_, ?_,
      ?_, ?_, h_branch⟩ <;>
      simpa only [int_gcd_nat] using
        (by first | exact ha_b | exact hb_pos | exact hcop_gcd | exact hg1_str | exact hg2_str |
          exact hb_str)
  · rintro ⟨X, Yhat, t, k, hX, ht, hk, hXY, hXc, heven, hc, _, hpell_a, _, _, hcop,
      _, _, _, _⟩
    have hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) := by
      push_cast at hpell_a ⊢; exact hpell_a
    have h := caseII_isPrimitiveDSTriple_of_pell hX ht hk hXY hXc hpell heven hc hcop
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem pfCount_pow (r p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    primeFactorsMod8Count r (p ^ k) = if p % 8 = r then 1 else 0 := by
  rw [primeFactorsMod8Count_pow hk]
  split_ifs with h
  · exact primeFactorsMod8Count_prime_of_eq hp h
  · exact primeFactorsMod8Count_prime_of_ne hp h

private theorem pfCount_two_mul_pow (r p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (h2r : 2 ≠ r) :
    primeFactorsMod8Count r (2 * p ^ k) = if p % 8 = r then 1 else 0 := by
  have hcop : Nat.Coprime 2 (p ^ k) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ hp2
    ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h) |>.resolve_left (by decide)).symm
  rw [primeFactorsMod8Count_mul_of_coprime hcop,
    primeFactorsMod8Count_prime_of_ne Nat.prime_two h2r, zero_add, pfCount_pow r p k hp hk]

private theorem pfCount_mul_pow (r p₁ k₁ p₂ k₂ : ℕ) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    primeFactorsMod8Count r (p₁ ^ k₁ * p₂ ^ k₂) =
      (if p₁ % 8 = r then 1 else 0) + (if p₂ % 8 = r then 1 else 0) := by
  have hcop : (p₁ ^ k₁).Coprime (p₂ ^ k₂) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow k₁ k₂
  rw [primeFactorsMod8Count_mul_of_coprime hcop, pfCount_pow r p₁ k₁ hp₁ hk₁,
    pfCount_pow r p₂ k₂ hp₂ hk₂]

private theorem mk_indef {a X Y : ℕ} (h : 0 < X ∧ X < Y ∧ X.Coprime Y)
    (heq : (X : ℤ) ^ 2 - 2 * (Y : ℤ) ^ 2 = -(a : ℤ)) :
    (X, Y) ∈ posFundProperIndefSolutions a :=
  mem_posFundProperIndefSolutions.mpr ⟨h.1, h.2.1, h.2.2, heq⟩

private theorem mk_def {a t k : ℕ} (h : 0 < t ∧ 0 < k ∧ t.Coprime k)
    (heq : t ^ 2 + 2 * k ^ 2 = a) : (t, k) ∈ posProperDefSolutions a :=
  mem_posProperDefSolutions.mpr ⟨h.1, h.2.1, h.2.2, heq⟩

private theorem posFund_singleton (a X Y : ℕ) (ha : 3 ≤ a)
    (hp : (X, Y) ∈ posFundProperIndefSolutions a)
    (hcard : primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a = 1) :
    posFundProperIndefSolutions a = {(X, Y)} := by
  have h1c : (posFundProperIndefSolutions a).card = 1 := by
    rw [(card_posFundProperIndefSolutions ha (indef_mem_fund hp)).2.2, hcard]; norm_num
  exact Finset.card_eq_one.mp h1c |>.elim fun q hq ↦ (Finset.mem_singleton.mp (hq ▸ hp)) ▸ hq

private theorem posFund_pair {a : ℕ} (ha : 3 ≤ a) (p q : ℕ × ℕ)
    (hp : p ∈ posFundProperIndefSolutions a) (hq : q ∈ posFundProperIndefSolutions a)
    (hne : p ≠ q) (hcard : primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a = 2) :
    posFundProperIndefSolutions a = {p, q} := by
  have h2c : (posFundProperIndefSolutions a).card = 2 := by
    rw [(card_posFundProperIndefSolutions ha (indef_mem_fund hp)).2.2, hcard]; norm_num
  have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ posFundProperIndefSolutions a := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hp) fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hq
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h2c, Finset.card_pair hne])).symm

private theorem posDef_singleton (a t k : ℕ) (ha : 3 ≤ a)
    (hp : (t, k) ∈ posProperDefSolutions a)
    (hcard : primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a = 1) :
    posProperDefSolutions a = {(t, k)} := by
  have h1c : (posProperDefSolutions a).card = 1 := by
    rw [(card_posProperDefSolutions ha (def_mem_proper hp)).2.2, hcard]; norm_num
  exact Finset.card_eq_one.mp h1c |>.elim fun q hq ↦ (Finset.mem_singleton.mp (hq ▸ hp)) ▸ hq

private theorem posDef_pair {a : ℕ} (ha : 3 ≤ a) (p q : ℕ × ℕ)
    (hp : p ∈ posProperDefSolutions a) (hq : q ∈ posProperDefSolutions a)
    (hne : p ≠ q) (hcard : primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a = 2) :
    posProperDefSolutions a = {p, q} := by
  have h2c : (posProperDefSolutions a).card = 2 := by
    rw [(card_posProperDefSolutions ha (def_mem_proper hp)).2.2, hcard]; norm_num
  have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ posProperDefSolutions a := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hp) fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hq
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h2c, Finset.card_pair hne])).symm

private theorem posDef_four {a : ℕ} (ha : 3 ≤ a) (p₁ p₂ p₃ p₄ : ℕ × ℕ)
    (hp₁ : p₁ ∈ posProperDefSolutions a) (hp₂ : p₂ ∈ posProperDefSolutions a)
    (hp₃ : p₃ ∈ posProperDefSolutions a) (hp₄ : p₄ ∈ posProperDefSolutions a)
    (hcard_ins : ({p₁, p₂, p₃, p₄} : Finset (ℕ × ℕ)).card = 4)
    (hcard : primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a = 3) :
    posProperDefSolutions a = {p₁, p₂, p₃, p₄} := by
  have h4c : (posProperDefSolutions a).card = 4 := by
    rw [(card_posProperDefSolutions ha (def_mem_proper hp₁)).2.2, hcard]; norm_num
  have hsub : ({p₁, p₂, p₃, p₄} : Finset (ℕ × ℕ)) ⊆ posProperDefSolutions a := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hp₁
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hp₂
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact hp₃
        · rw [Finset.mem_singleton.mp hx3]; exact hp₄
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h4c, hcard_ins])).symm

/-- **Proposition 8 Type d counterexample** (`DescartesSteiner.tex`, line 984):
`[4, 13, 61]` is a primitive Case ii $DS$-triple with $q = 33 < 61$, $k = 28$,
$(X, \widehat{Y}) = (9, 45) = 9 \cdot (1, 5)$ ($g_1 = 9 > 1$),
$(t, k) = (49, 28) = 7 \cdot (7, 4)$ ($g_2 = 7 > 1$), $a = 3969$, and $b = 1$,
disproving the claim that double-improper solutions cannot produce primitive triples. -/
theorem caseII_type_d_counterexample_4_13_61 :
    IsPrimitiveDSTriple 4 13 61 ∧ 4 < 13 ∧ 13 < 61 ∧
      dsRoot 4 13 61 = 33 ∧ 33 < 61 ∧
      fourthCurvatureMinus 4 13 61 = 12 ∧ fourthCurvaturePlus 4 13 61 = 144 ∧
      IsCaseIITypeD 9 45 49 28 ∧
      Int.gcd 9 45 = 9 ∧ Int.gcd 49 28 = 7 ∧
      (9 : ℤ) ^ 2 - 2 * 45 ^ 2 = -3969 ∧ 49 ^ 2 + 2 * 28 ^ 2 = 3969 ∧
      3969 / (9 ^ 2 * 7 ^ 2) = 1 ∧
      (1, 5) ∈ posFundProperIndefSolutions 49 ∧ (7, 4) ∈ posProperDefSolutions 81 := by
  have hds := caseII_isPrimitiveDSTriple_of_pell (c₁ := 4) (c₂ := 13) (c₃ := 61)
    (X := 9) (Yhat := 45) (t := 49) (k := 28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) ⟨4, by decide⟩ (by decide) (by decide)
  have h15 : (1, 5) ∈ posFundProperIndefSolutions 49 := mk_indef (by decide) (by norm_num)
  have h74 : (7, 4) ∈ posProperDefSolutions 81 := mk_def (by decide) (by norm_num)
  have htyped : IsCaseIITypeD 9 45 49 28 := by
    rw [isCaseIITypeD_iff, show Nat.gcd 9 45 = 9 by decide, show Nat.gcd 49 28 = 7 by decide,
      show (49 ^ 2 + 2 * 28 ^ 2 : ℕ) = 3969 by decide]
    refine ⟨by decide, by decide, by decide, ⟨1, 5, by decide, by decide, ?_⟩,
      ⟨7, 4, by decide, by decide, ?_⟩⟩
    · rw [show 7 ^ 2 * (3969 / (9 ^ 2 * 7 ^ 2)) = 49 by decide]; exact h15
    · rw [show 9 ^ 2 * (3969 / (9 ^ 2 * 7 ^ 2)) = 81 by decide]; exact h74
  have hroot : dsRoot 4 13 61 = 33 := hds.2.2.2.1
  exact ⟨hds.1, hds.2.1, hds.2.2.1, hroot, by decide,
    by rw [fourthCurvatureMinus_def, hroot]; norm_num,
    by rw [fourthCurvaturePlus_def, hroot]; norm_num,
    htyped, by decide, by decide, by norm_num, by norm_num, by decide, h15, h74⟩

/-- **Proposition 8 shared-prime counterexample** (`DescartesSteiner.tex`, lines 1005, 1021,
1054): `[2, 18, 95]` is a primitive Type c $DS$-triple with $q = 44 < 95$, $k = 51$,
$(X, \widehat{Y}) = (16, 71)$, $(t, k) = (68, 51) = 17 \cdot (4, 3)$, $a = 9826 = 17^2 \cdot 34$,
where $17 \equiv 1 \pmod 8$ divides both $A = 17$ and $\tilde{a} = 34$, falsifying
$P_1' + P_1'' = P_1$. -/
theorem caseII_shared_prime_counterexample_2_18_95 :
    IsPrimitiveDSTriple 2 18 95 ∧ 2 < 18 ∧ 18 < 95 ∧
      dsRoot 2 18 95 = 44 ∧ 44 < 95 ∧
      fourthCurvatureMinus 2 18 95 = 27 ∧ fourthCurvaturePlus 2 18 95 = 203 ∧
      IsCaseIITypeC 16 71 68 51 ∧
      Int.gcd 16 71 = 1 ∧ Int.gcd 68 51 = 17 ∧
      (16 : ℤ) ^ 2 - 2 * 71 ^ 2 = -9826 ∧ 68 ^ 2 + 2 * 51 ^ 2 = 9826 ∧
      9826 = 17 ^ 2 * 34 ∧ Nat.Prime 17 ∧ 17 % 8 = 1 ∧ 17 ∣ 17 ∧ 17 ∣ 34 ∧
      primeFactorsMod8Count 1 17 + primeFactorsMod8Count 1 34 ≠
        primeFactorsMod8Count 1 9826 := by
  have hds := caseII_isPrimitiveDSTriple_of_pell (c₁ := 2) (c₂ := 18) (c₃ := 95)
    (X := 16) (Yhat := 71) (t := 68) (k := 51) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) ⟨2, by decide⟩ (by decide) (by decide)
  have hp17 : Nat.Prime 17 := by decide
  have hP_34 : ∀ r, 2 ≠ r → primeFactorsMod8Count r 34 = if 17 % 8 = r then 1 else 0 :=
    fun r h2r ↦ by rw [show (34 : ℕ) = 2 * 17 ^ 1 by decide]
                   exact pfCount_two_mul_pow r 17 1 hp17 (by decide) (by decide) h2r
  have hP_9826 : ∀ r, 2 ≠ r → primeFactorsMod8Count r 9826 = if 17 % 8 = r then 1 else 0 :=
    fun r h2r ↦ by rw [show (9826 : ℕ) = 2 * 17 ^ 3 by decide]
                   exact pfCount_two_mul_pow r 17 3 hp17 (by decide) (by decide) h2r
  have hP1_17 := primeFactorsMod8Count_prime_of_eq hp17 (by decide : 17 % 8 = 1)
  have hP1_34 : primeFactorsMod8Count 1 34 = 1 := by rw [hP_34 1 (by decide)]; decide
  have hP3_34 : primeFactorsMod8Count 3 34 = 0 := by rw [hP_34 3 (by decide)]; decide
  have hP1_9826 : primeFactorsMod8Count 1 9826 = 1 := by rw [hP_9826 1 (by decide)]; decide
  have hP7_9826 : primeFactorsMod8Count 7 9826 = 0 := by rw [hP_9826 7 (by decide)]; decide
  have h16_71 : (16, 71) ∈ posFundProperIndefSolutions 9826 := mk_indef (by decide) (by norm_num)
  have h4_3 : (4, 3) ∈ posProperDefSolutions 34 := mk_def (by decide) (by norm_num)
  have hcard_i : (posFundProperIndefSolutions 9826).card = 1 := by
    rw [(card_posFundProperIndefSolutions (a := 9826) (by decide)
      (indef_mem_fund h16_71)).2.2, hP1_9826, hP7_9826]; norm_num
  have hcard_d : (posProperDefSolutions 34).card = 1 := by
    rw [(card_posProperDefSolutions (a := 34) (by decide)
      (def_mem_proper h4_3)).2.2, hP1_34, hP3_34]; norm_num
  have htypec : IsCaseIITypeC 16 71 68 51 := by
    rw [isCaseIITypeC_iff, show Nat.gcd 16 71 = 1 by decide,
      show Nat.gcd 68 51 = 17 by decide, show (68 ^ 2 + 2 * 51 ^ 2 : ℕ) = 9826 by decide,
      show (9826 : ℕ) / 17 ^ 2 = 34 by decide, hP1_9826, hP7_9826, hP1_34, hcard_i, hcard_d]
    exact ⟨rfl, by decide, by decide, h16_71, by decide, ⟨4, 3, by decide, by decide, h4_3⟩,
      by decide⟩
  have hroot : dsRoot 2 18 95 = 44 := hds.2.2.2.1
  refine ⟨hds.1, hds.2.1, hds.2.2.1, hroot, by decide,
    by rw [fourthCurvatureMinus_def, hroot]; norm_num,
    by rw [fourthCurvaturePlus_def, hroot]; norm_num,
    htypec, by decide, by decide, by norm_num, by norm_num, by decide, hp17, by decide,
    dvd_rfl, ⟨2, by decide⟩, ?_⟩
  rw [hP1_17, hP1_34, hP1_9826]; decide

/-! ### Example 13 Benchmarks and Splittings (`DescartesSteiner.tex`, lines 1033–1067) -/

private theorem mk_caseII_triple (c₁ c₂ c₃ X Yhat t k q : ℕ) (c4m c4p : ℤ)
    (hpell : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (hm : (c₁ : ℤ) + c₂ + c₃ - 2 * q = c4m) (hp : (c₁ : ℤ) + c₂ + c₃ + 2 * q = c4p)
    (hnat : 0 < X ∧ 0 < t ∧ 1 ≤ k ∧ X + k < Yhat ∧ X < t + 2 * k ∧
      (Yhat - k - X) % 2 = 0 ∧
      (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) ∧
      (Int.gcd X Yhat).Coprime (Int.gcd t k) ∧ c₃ - k = q) :
    IsPrimitiveDSTriple c₁ c₂ c₃ ∧ dsRoot c₁ c₂ c₃ = q ∧
      fourthCurvatureMinus c₁ c₂ c₃ = c4m ∧ fourthCurvaturePlus c₁ c₂ c₃ = c4p := by
  rcases hnat with ⟨hX, ht, hk, hXY, hXc, hev, hc, hcop, hq⟩
  have heven : Even (Yhat - k - X) := ⟨(Yhat - k - X) / 2, by omega⟩
  have hds := caseII_isPrimitiveDSTriple_of_pell hX ht hk hXY hXc hpell heven hc hcop
  have hroot : dsRoot c₁ c₂ c₃ = q := hds.2.2.2.1.trans hq
  exact ⟨hds.1, hroot, by rw [fourthCurvatureMinus_def, hroot, hm],
    by rw [fourthCurvaturePlus_def, hroot, hp]⟩

/-- **Example 13, Type a i)** (`DescartesSteiner.tex`, line 1038): for $a = 2 \cdot 17^2 = 578$,
the unique positive proper solutions are $(X, \widehat{Y}) = (12, 19)$ and $(t, k) = (24, 1)$,
yielding uniquely `[3, 15, 22]` with $q = 21$ and $[c_{4,-}, c_{4,+}] = [-2, 82]$. -/
theorem example_13_type_a_578 :
    posFundProperIndefSolutions 578 = {(12, 19)} ∧
      posProperDefSolutions 578 = {(24, 1)} ∧
      IsPrimitiveDSTriple 3 15 22 ∧ dsRoot 3 15 22 = 21 ∧
      fourthCurvatureMinus 3 15 22 = -2 ∧ fourthCurvaturePlus 3 15 22 = 82 ∧
      IsCaseIITypeA 12 19 24 1 ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ,
        t ^ 2 + 2 * k ^ 2 = 578 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeA X Yhat t k → (c₁, c₂, c₃) = (3, 15, 22)) := by
  have hp17 : Nat.Prime 17 := by decide
  have hP : ∀ r, 2 ≠ r → primeFactorsMod8Count r 578 = if 17 % 8 = r then 1 else 0 :=
    fun r h2r ↦ by rw [show (578 : ℕ) = 2 * 17 ^ 2 by decide]
                   exact pfCount_two_mul_pow r 17 2 hp17 (by decide) (by decide) h2r
  have hP1 : primeFactorsMod8Count 1 578 = 1 := by rw [hP 1 (by decide)]; decide
  have hP3 : primeFactorsMod8Count 3 578 = 0 := by rw [hP 3 (by decide)]; decide
  have hP7 : primeFactorsMod8Count 7 578 = 0 := by rw [hP 7 (by decide)]; decide
  have hind := posFund_singleton 578 12 19 (by decide) (mk_indef (by decide) (by norm_num))
    (by rw [hP1, hP7])
  have hdef := posDef_singleton 578 24 1 (by decide) (mk_def (by decide) (by norm_num))
    (by rw [hP1, hP3])
  have htr := mk_caseII_triple 3 15 22 12 19 24 1 21 (-2) 82
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htypea : IsCaseIITypeA 12 19 24 1 := by
    rw [isCaseIITypeA_iff, show (24 ^ 2 + 2 * 1 ^ 2 : ℕ) = 578 by decide, hind, hdef, hP1]
    exact ⟨by decide, by decide, by decide, Finset.mem_singleton_self _,
      Finset.mem_singleton_self _, by decide, by decide⟩
  refine ⟨hind, hdef, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, htypea, ?_⟩
  intro c₁ c₂ c₃ X Yhat t k ha hc hta
  rw [isCaseIITypeA_iff, ha, hind, hdef] at hta
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hta.2.2.2.1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hta.2.2.2.2.1)
  exact hc

/-- **Example 13, Type a ii)** (`DescartesSteiner.tex`, line 1040): for $a = 17 \cdot 41 = 697$,
`posFundProperIndefSolutions 697 = {(5, 19), (19, 23)}` and
`posProperDefSolutions 697 = {(25, 6), (7, 18)}`; among the four pairings, only
$(5, 19)$ with $(25, 6)$ satisfies $X + k < \widehat{Y}$, yielding uniquely `[4, 9, 25]` with
$q = 19$ and $[c_{4,-}, c_{4,+}] = [0, 76]$. -/
theorem example_13_type_a_697 :
    posFundProperIndefSolutions 697 = {(5, 19), (19, 23)} ∧
      posProperDefSolutions 697 = {(25, 6), (7, 18)} ∧
      IsPrimitiveDSTriple 4 9 25 ∧ dsRoot 4 9 25 = 19 ∧
      fourthCurvatureMinus 4 9 25 = 0 ∧ fourthCurvaturePlus 4 9 25 = 76 ∧
      IsCaseIITypeA 5 19 25 6 ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 697 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeA X Yhat t k → (c₁, c₂, c₃) = (4, 9, 25)) := by
  have hp17 : Nat.Prime 17 := by decide
  have hp41 : Nat.Prime 41 := by decide
  have hP : ∀ r, primeFactorsMod8Count r 697 =
      (if 17 % 8 = r then 1 else 0) + (if 41 % 8 = r then 1 else 0) := fun r ↦ by
    rw [show (697 : ℕ) = 17 ^ 1 * 41 ^ 1 by decide]
    exact pfCount_mul_pow r 17 1 41 1 hp17 hp41 (by decide) (by decide) (by decide)
  have hP1 : primeFactorsMod8Count 1 697 = 2 := by rw [hP 1]; decide
  have hP3 : primeFactorsMod8Count 3 697 = 0 := by rw [hP 3]; decide
  have hP7 : primeFactorsMod8Count 7 697 = 0 := by rw [hP 7]; decide
  have hind := posFund_pair (a := 697) (by decide) (5, 19) (19, 23)
    (mk_indef (by decide) (by norm_num)) (mk_indef (by decide) (by norm_num))
    (by decide) (by rw [hP1, hP7])
  have hdef := posDef_pair (a := 697) (by decide) (25, 6) (7, 18)
    (mk_def (by decide) (by norm_num)) (mk_def (by decide) (by norm_num))
    (by decide) (by rw [hP1, hP3])
  have htr := mk_caseII_triple 4 9 25 5 19 25 6 19 0 76
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htypea : IsCaseIITypeA 5 19 25 6 := by
    rw [isCaseIITypeA_iff, show (25 ^ 2 + 2 * 6 ^ 2 : ℕ) = 697 by decide, hind, hdef, hP1]
    exact ⟨by decide, by decide, by decide, Finset.mem_insert_self _ _,
      Finset.mem_insert_self _ _, by decide, by decide⟩
  refine ⟨hind, hdef, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, htypea, ?_⟩
  intro c₁ c₂ c₃ X Yhat t k hXY ha hc hta
  rw [isCaseIITypeA_iff, ha, hind, hdef] at hta
  rcases Finset.mem_insert.mp hta.2.2.2.1 with hxy | hxy <;>
    rcases Finset.mem_insert.mp hta.2.2.2.2.1 with htk | htk <;>
    (try replace hxy := Finset.mem_singleton.mp hxy) <;>
    (try replace htk := Finset.mem_singleton.mp htk) <;>
    (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; obtain ⟨rfl, rfl⟩ := Prod.mk.inj htk
     first | exact hc | omega)

/-- **Example 13, Type b i–ii)** (`DescartesSteiner.tex`, lines 1043–1046): for
$a = 3^2 \cdot 17^3 = 44217$, `posProperDefSolutions 44217 = {(107, 128), (197, 52)}`.
Splitting $(A, \tilde{a}) = (51, 17)$ gives $(X, \widehat{Y}) = (51, 153)$, succeeding solely
with $(197, 52)$ to yield `[25, 76, 201]` ($q = 149$, `[4, 600]`); splitting $(3, 4913)$
gives $(165, 189)$, admitting no solution. -/
theorem example_13_type_b_44217 :
    posProperDefSolutions 44217 = {(107, 128), (197, 52)} ∧
      posFundProperIndefSolutions 17 = {(1, 3)} ∧
      posFundProperIndefSolutions 4913 = {(55, 63)} ∧
      IsPrimitiveDSTriple 25 76 201 ∧ dsRoot 25 76 201 = 149 ∧
      fourthCurvatureMinus 25 76 201 = 4 ∧ fourthCurvaturePlus 25 76 201 = 600 ∧
      IsCaseIITypeB 51 153 197 52 ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 44217 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeB X Yhat t k → X.gcd Yhat = 51 → (c₁, c₂, c₃) = (25, 76, 201)) ∧
      (∀ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 44217 →
        IsCaseIITypeB X Yhat t k → X.gcd Yhat = 3 → False) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hP_44217 : ∀ r, primeFactorsMod8Count r 44217 =
      (if 3 % 8 = r then 1 else 0) + (if 17 % 8 = r then 1 else 0) := fun r ↦ by
    rw [show (44217 : ℕ) = 3 ^ 2 * 17 ^ 3 by decide]
    exact pfCount_mul_pow r 3 2 17 3 hp3 hp17 (by decide) (by decide) (by decide)
  have hP_4913 : ∀ r, primeFactorsMod8Count r 4913 = if 17 % 8 = r then 1 else 0 := fun r ↦ by
    rw [show (4913 : ℕ) = 17 ^ 3 by decide]; exact pfCount_pow r 17 3 hp17 (by decide)
  have hP1_44217 : primeFactorsMod8Count 1 44217 = 1 := by rw [hP_44217 1]; decide
  have hP3_44217 : primeFactorsMod8Count 3 44217 = 1 := by rw [hP_44217 3]; decide
  have hP1_4913 : primeFactorsMod8Count 1 4913 = 1 := by rw [hP_4913 1]; decide
  have hP7_4913 : primeFactorsMod8Count 7 4913 = 0 := by rw [hP_4913 7]; decide
  have hind17 := posFund_singleton 17 1 3 (by decide) (mk_indef (by decide) (by norm_num))
    (by rw [primeFactorsMod8Count_prime_of_eq hp17 (by decide),
      primeFactorsMod8Count_prime_of_ne hp17 (by decide)])
  have hind4913 := posFund_singleton 4913 55 63 (by decide) (mk_indef (by decide) (by norm_num))
    (by rw [hP1_4913, hP7_4913])
  have hdef := posDef_pair (a := 44217) (by decide) (107, 128) (197, 52)
    (mk_def (by decide) (by norm_num)) (mk_def (by decide) (by norm_num))
    (by decide) (by rw [hP1_44217, hP3_44217])
  have htr := mk_caseII_triple 25 76 201 51 153 197 52 149 4 600
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htypeb : IsCaseIITypeB 51 153 197 52 := by
    rw [isCaseIITypeB_iff, show Nat.gcd 51 153 = 51 by decide,
      show (197 ^ 2 + 2 * 52 ^ 2 : ℕ) = 44217 by decide,
      show (44217 : ℕ) / 51 ^ 2 = 17 by decide, hind17, hdef,
      primeFactorsMod8Count_prime_of_eq hp17 (by decide), hP1_44217, hP3_44217]
    exact ⟨by decide, by decide, by decide, by decide, ⟨1, 3, by decide, by decide,
      Finset.mem_singleton_self _⟩, by decide,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
  refine ⟨hdef, hind17, hind4913, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, htypeb, ?_, ?_⟩
  · intro c₁ c₂ c₃ X Yhat t k hXY ha hc htb hg1
    rw [isCaseIITypeB_iff, hg1, ha, show (44217 : ℕ) / 51 ^ 2 = 17 by decide,
      hind17, hdef] at htb
    obtain ⟨X0, Y0, hX0, hY0, hmem0⟩ := htb.2.2.2.2.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem0)
    rw [hX0, hY0] at hXY hc
    rcases Finset.mem_insert.mp htb.2.2.2.2.2.2.1 with htk | htk <;>
      (try replace htk := Finset.mem_singleton.mp htk) <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj htk; first | exact hc | omega)
  · intro X Yhat t k hXY ha htb hg1
    rw [isCaseIITypeB_iff, hg1, ha, show (44217 : ℕ) / 3 ^ 2 = 4913 by decide,
      hind4913, hdef] at htb
    obtain ⟨X0, Y0, hX0, hY0, hmem0⟩ := htb.2.2.2.2.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem0)
    rw [hX0, hY0] at hXY
    rcases Finset.mem_insert.mp htb.2.2.2.2.2.2.1 with htk | htk <;>
      (try replace htk := Finset.mem_singleton.mp htk) <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj htk; omega)

/-- **Example 13, Type b iii)** (`DescartesSteiner.tex`, lines 1047–1051): for
$a = 3^2 \cdot 17^2 \cdot 41 = 106641$, `posProperDefSolutions 106641` consists of
`{(29, 230), (67, 226), (227, 166), (253, 146)}`. Splitting `(3, 11849)` yields precisely
`[38, 47, 315]` ($q = 169$, `[62, 738]`) and `[28, 37, 312]` ($q = 146$, `[85, 669]`), while
splitting `(51, 41)` yields no Case ii $DS$-triple. -/
theorem example_13_type_b_106641 :
    posProperDefSolutions 106641 = {(29, 230), (67, 226), (227, 166), (253, 146)} ∧
      posFundProperIndefSolutions 11849 = {(3, 77), (101, 105)} ∧
      posFundProperIndefSolutions 41 = {(3, 5)} ∧
      (IsPrimitiveDSTriple 38 47 315 ∧ dsRoot 38 47 315 = 169 ∧
        fourthCurvatureMinus 38 47 315 = 62 ∧ fourthCurvaturePlus 38 47 315 = 738 ∧
        IsCaseIITypeB 9 231 253 146) ∧
      (IsPrimitiveDSTriple 28 37 312 ∧ dsRoot 28 37 312 = 146 ∧
        fourthCurvatureMinus 28 37 312 = 85 ∧ fourthCurvaturePlus 28 37 312 = 669 ∧
        IsCaseIITypeB 9 231 227 166) ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 106641 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeB X Yhat t k → X.gcd Yhat = 3 →
        (c₁, c₂, c₃) = (38, 47, 315) ∨ (c₁, c₂, c₃) = (28, 37, 312)) ∧
      (∀ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 106641 →
        IsCaseIITypeB X Yhat t k → X.gcd Yhat = 51 → False) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp41 : Nat.Prime 41 := by decide
  have hP_11849 : ∀ r, primeFactorsMod8Count r 11849 =
      (if 17 % 8 = r then 1 else 0) + (if 41 % 8 = r then 1 else 0) := fun r ↦ by
    rw [show (11849 : ℕ) = 17 ^ 2 * 41 ^ 1 by decide]
    exact pfCount_mul_pow r 17 2 41 1 hp17 hp41 (by decide) (by decide) (by decide)
  have hP_106641 : ∀ r, primeFactorsMod8Count r 106641 =
      (if 3 % 8 = r then 1 else 0) + primeFactorsMod8Count r 11849 := fun r ↦ by
    rw [show (106641 : ℕ) = 3 ^ 2 * 11849 by decide,
      primeFactorsMod8Count_mul_of_coprime (by decide), pfCount_pow r 3 2 hp3 (by decide)]
  have hP1_11849 : primeFactorsMod8Count 1 11849 = 2 := by rw [hP_11849 1]; decide
  have hP7_11849 : primeFactorsMod8Count 7 11849 = 0 := by rw [hP_11849 7]; decide
  have hP1_106641 : primeFactorsMod8Count 1 106641 = 2 := by
    rw [hP_106641 1, hP1_11849]; decide
  have hP3_106641 : primeFactorsMod8Count 3 106641 = 1 := by
    rw [hP_106641 3, hP_11849 3]; decide
  have hind41 := posFund_singleton 41 3 5 (by decide) (mk_indef (by decide) (by norm_num))
    (by rw [primeFactorsMod8Count_prime_of_eq hp41 (by decide),
      primeFactorsMod8Count_prime_of_ne hp41 (by decide)])
  have hind11849 := posFund_pair (a := 11849) (by decide) (3, 77) (101, 105)
    (mk_indef (by decide) (by norm_num)) (mk_indef (by decide) (by norm_num))
    (by decide) (by rw [hP1_11849, hP7_11849])
  have hdef := posDef_four (a := 106641) (by decide) (29, 230) (67, 226) (227, 166) (253, 146)
    (mk_def (by decide) (by norm_num)) (mk_def (by decide) (by norm_num))
    (mk_def (by decide) (by norm_num)) (mk_def (by decide) (by norm_num))
    (by decide) (by rw [hP1_106641, hP3_106641])
  have htr1 := mk_caseII_triple 38 47 315 9 231 253 146 169 62 738
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htr2 := mk_caseII_triple 28 37 312 9 231 227 166 146 85 669
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htb_mk : ∀ t k : ℕ, t ^ 2 + 2 * k ^ 2 = 106641 → t.gcd k = 1 →
      (t, k) ∈ posProperDefSolutions 106641 → IsCaseIITypeB 9 231 t k := by
    intro t k ha hg2 hmem
    rw [isCaseIITypeB_iff, show Nat.gcd 9 231 = 3 by decide, ha,
      show (106641 : ℕ) / 3 ^ 2 = 11849 by decide, hind11849, hP1_11849, hP1_106641, hP3_106641]
    exact ⟨by decide, hg2, by decide, by decide,
      ⟨3, 77, by decide, by decide, Finset.mem_insert_self _ _⟩,
      by decide, hmem, by rw [hdef]; decide⟩
  refine ⟨hdef, hind11849, hind41,
    ⟨htr1.1, htr1.2.1, htr1.2.2.1, htr1.2.2.2,
      htb_mk 253 146 (by decide) (by decide) (by rw [hdef]; decide)⟩,
    ⟨htr2.1, htr2.2.1, htr2.2.2.1, htr2.2.2.2,
      htb_mk 227 166 (by decide) (by decide) (by rw [hdef]; decide)⟩, ?_, ?_⟩
  · intro c₁ c₂ c₃ X Yhat t k hXY ha hc htb hg1
    rw [isCaseIITypeB_iff, hg1, ha, show (106641 : ℕ) / 3 ^ 2 = 11849 by decide,
      hind11849, hdef] at htb
    obtain ⟨X0, Y0, hX0, hY0, hmem0⟩ := htb.2.2.2.2.1
    have htk_m : (t, k) = (29, 230) ∨ (t, k) = (67, 226) ∨
        (t, k) = (227, 166) ∨ (t, k) = (253, 146) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using htb.2.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hmem0 with hxy | hxy <;>
      (try replace hxy := Finset.mem_singleton.mp hxy) <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; rw [hX0, hY0] at hXY hc
       rcases htk_m with htk | htk | htk | htk <;>
         (obtain ⟨rfl, rfl⟩ := Prod.mk.inj htk
          first | omega | exact Or.inl hc | exact Or.inr hc))
  · intro X Yhat t k hXY ha htb hg1
    rw [isCaseIITypeB_iff, hg1, ha, show (106641 : ℕ) / 51 ^ 2 = 41 by decide,
      hind41, hdef] at htb
    obtain ⟨X0, Y0, hX0, hY0, hmem0⟩ := htb.2.2.2.2.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem0)
    rw [hX0, hY0] at hXY
    have htk_m : (t, k) = (29, 230) ∨ (t, k) = (67, 226) ∨
        (t, k) = (227, 166) ∨ (t, k) = (253, 146) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using htb.2.2.2.2.2.2.1
    rcases htk_m with htk | htk | htk | htk <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj htk; omega)

/-- **Example 13, Type c i)** (`DescartesSteiner.tex`, lines 1054–1060): for
$a = 17^2 \cdot 34 = 9826$, `posFundProperIndefSolutions 9826 = {(16, 71)}` and
`posProperDefSolutions 34 = {(4, 3)}`, giving uniquely `[2, 18, 95]` of Type c ($q = 44$,
`[27, 203]`). Contrary to line 1058, `posProperDefSolutions 9826 = {(76, 45)}` also yields the
primitive Type a $DS$-triple `[5, 21, 96]` ($q = 51 < 96$). -/
theorem example_13_type_c_9826 :
    posFundProperIndefSolutions 9826 = {(16, 71)} ∧
      posProperDefSolutions 34 = {(4, 3)} ∧
      posProperDefSolutions 9826 = {(76, 45)} ∧
      IsPrimitiveDSTriple 2 18 95 ∧ dsRoot 2 18 95 = 44 ∧
      IsCaseIITypeC 16 71 68 51 ∧
      IsPrimitiveDSTriple 5 21 96 ∧ dsRoot 5 21 96 = 51 ∧ 51 < 96 ∧
      IsCaseIITypeA 16 71 76 45 ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ, t ^ 2 + 2 * k ^ 2 = 9826 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeC X Yhat t k → t.gcd k = 17 → (c₁, c₂, c₃) = (2, 18, 95)) := by
  have hp17 : Nat.Prime 17 := by decide
  have hP_9826 : ∀ r, 2 ≠ r → primeFactorsMod8Count r 9826 = if 17 % 8 = r then 1 else 0 :=
    fun r h2r ↦ by rw [show (9826 : ℕ) = 2 * 17 ^ 3 by decide]
                   exact pfCount_two_mul_pow r 17 3 hp17 (by decide) (by decide) h2r
  have hP_34 : ∀ r, 2 ≠ r → primeFactorsMod8Count r 34 = if 17 % 8 = r then 1 else 0 :=
    fun r h2r ↦ by rw [show (34 : ℕ) = 2 * 17 ^ 1 by decide]
                   exact pfCount_two_mul_pow r 17 1 hp17 (by decide) (by decide) h2r
  have hP1_9826 : primeFactorsMod8Count 1 9826 = 1 := by rw [hP_9826 1 (by decide)]; decide
  have hP3_9826 : primeFactorsMod8Count 3 9826 = 0 := by rw [hP_9826 3 (by decide)]; decide
  have hP7_9826 : primeFactorsMod8Count 7 9826 = 0 := by rw [hP_9826 7 (by decide)]; decide
  have hP1_34 : primeFactorsMod8Count 1 34 = 1 := by rw [hP_34 1 (by decide)]; decide
  have hP3_34 : primeFactorsMod8Count 3 34 = 0 := by rw [hP_34 3 (by decide)]; decide
  have hind := posFund_singleton 9826 16 71 (by decide) (mk_indef (by decide) (by norm_num))
    (by rw [hP1_9826, hP7_9826])
  have hdef34 := posDef_singleton 34 4 3 (by decide) (mk_def (by decide) (by norm_num))
    (by rw [hP1_34, hP3_34])
  have hdef9826 := posDef_singleton 9826 76 45 (by decide) (mk_def (by decide) (by norm_num))
    (by rw [hP1_9826, hP3_9826])
  have htrA := mk_caseII_triple 5 21 96 16 71 76 45 51 20 224
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hta : IsCaseIITypeA 16 71 76 45 := by
    rw [isCaseIITypeA_iff, show (76 ^ 2 + 2 * 45 ^ 2 : ℕ) = 9826 by decide, hind, hdef9826,
      hP1_9826]
    exact ⟨by decide, by decide, by decide, Finset.mem_singleton_self _,
      Finset.mem_singleton_self _, by decide, by decide⟩
  have hce := caseII_shared_prime_counterexample_2_18_95
  refine ⟨hind, hdef34, hdef9826, hce.1, hce.2.2.2.1, hce.2.2.2.2.2.2.2.1,
    htrA.1, htrA.2.1, by decide, hta, ?_⟩
  intro c₁ c₂ c₃ X Yhat t k ha hc htc hg2
  rw [isCaseIITypeC_iff, hg2, ha, show (9826 : ℕ) / 17 ^ 2 = 34 by decide, hind, hdef34] at htc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp htc.2.2.2.1)
  obtain ⟨t0, k0, ht0, hk0, hmem0⟩ := htc.2.2.2.2.2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem0)
  rw [ht0, hk0] at hc; exact hc

/-- **Example 13, Type c ii)** (`DescartesSteiner.tex`, lines 1062–1065): for
$a = 7^2 \cdot 17^3 = 240737$, `posFundProperIndefSolutions 240737 = {(9, 347), (151, 363)}`.
Splitting `(119, 17)` gives `(t, k) = (357, 238)` and uniquely `[50, 59, 471]` ($q = 233$,
`[114, 1046]`); splitting `(7, 4913)` gives `(t, k) = (315, 266)` and uniquely `[36, 45, 464]`
($q = 198$, `[149, 941]`). -/
theorem example_13_type_c_240737 :
    posFundProperIndefSolutions 240737 = {(9, 347), (151, 363)} ∧
      posProperDefSolutions 17 = {(3, 2)} ∧
      posProperDefSolutions 4913 = {(45, 38)} ∧
      (115 : ℤ) ^ 2 - 2 * 363 ^ 2 ≠ -240737 ∧
      (IsPrimitiveDSTriple 50 59 471 ∧ dsRoot 50 59 471 = 233 ∧
        fourthCurvatureMinus 50 59 471 = 114 ∧ fourthCurvaturePlus 50 59 471 = 1046 ∧
        IsCaseIITypeC 9 347 357 238) ∧
      (IsPrimitiveDSTriple 36 45 464 ∧ dsRoot 36 45 464 = 198 ∧
        fourthCurvatureMinus 36 45 464 = 149 ∧ fourthCurvaturePlus 36 45 464 = 941 ∧
        IsCaseIITypeC 9 347 315 266) ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 240737 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeC X Yhat t k → t.gcd k = 119 → (c₁, c₂, c₃) = (50, 59, 471)) ∧
      (∀ c₁ c₂ c₃ X Yhat t k : ℕ, X + k < Yhat → t ^ 2 + 2 * k ^ 2 = 240737 →
        (c₁, c₂, c₃) = ((Yhat - k - X) / 2, (Yhat - k + X) / 2, (Yhat + t + k) / 2) →
        IsCaseIITypeC X Yhat t k → t.gcd k = 7 → (c₁, c₂, c₃) = (36, 45, 464)) := by
  have hp7 : Nat.Prime 7 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hP_240737 : ∀ r, primeFactorsMod8Count r 240737 =
      (if 7 % 8 = r then 1 else 0) + (if 17 % 8 = r then 1 else 0) := fun r ↦ by
    rw [show (240737 : ℕ) = 7 ^ 2 * 17 ^ 3 by decide]
    exact pfCount_mul_pow r 7 2 17 3 hp7 hp17 (by decide) (by decide) (by decide)
  have hP_4913 : ∀ r, primeFactorsMod8Count r 4913 = if 17 % 8 = r then 1 else 0 := fun r ↦ by
    rw [show (4913 : ℕ) = 17 ^ 3 by decide]; exact pfCount_pow r 17 3 hp17 (by decide)
  have hP1_240737 : primeFactorsMod8Count 1 240737 = 1 := by rw [hP_240737 1]; decide
  have hP7_240737 : primeFactorsMod8Count 7 240737 = 1 := by rw [hP_240737 7]; decide
  have hP1_4913 : primeFactorsMod8Count 1 4913 = 1 := by rw [hP_4913 1]; decide
  have hP3_4913 : primeFactorsMod8Count 3 4913 = 0 := by rw [hP_4913 3]; decide
  have hind := posFund_pair (a := 240737) (by decide) (9, 347) (151, 363)
    (mk_indef (by decide) (by norm_num)) (mk_indef (by decide) (by norm_num))
    (by decide) (by rw [hP1_240737, hP7_240737])
  have hdef17 := posDef_singleton 17 3 2 (by decide) (mk_def (by decide) (by norm_num))
    (by rw [primeFactorsMod8Count_prime_of_eq hp17 (by decide),
      primeFactorsMod8Count_prime_of_ne hp17 (by decide)])
  have hdef4913 := posDef_singleton 4913 45 38 (by decide) (mk_def (by decide) (by norm_num))
    (by rw [hP1_4913, hP3_4913])
  have htr1 := mk_caseII_triple 50 59 471 9 347 357 238 233 114 1046
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htr2 := mk_caseII_triple 36 45 464 9 347 315 266 198 149 941
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have htc1 : IsCaseIITypeC 9 347 357 238 := by
    rw [isCaseIITypeC_iff, show Nat.gcd 357 238 = 119 by decide,
      show (357 ^ 2 + 2 * 238 ^ 2 : ℕ) = 240737 by decide,
      show (240737 : ℕ) / 119 ^ 2 = 17 by decide, hind, hdef17, hP1_240737, hP7_240737,
      primeFactorsMod8Count_prime_of_eq hp17 (by decide)]
    exact ⟨by decide, by decide, by decide, Finset.mem_insert_self _ _, by decide,
      ⟨3, 2, by decide, by decide, Finset.mem_singleton_self _⟩, by decide⟩
  have htc2 : IsCaseIITypeC 9 347 315 266 := by
    rw [isCaseIITypeC_iff, show Nat.gcd 315 266 = 7 by decide,
      show (315 ^ 2 + 2 * 266 ^ 2 : ℕ) = 240737 by decide,
      show (240737 : ℕ) / 7 ^ 2 = 4913 by decide, hind, hdef4913, hP1_240737, hP7_240737,
      hP1_4913]
    exact ⟨by decide, by decide, by decide, Finset.mem_insert_self _ _, by decide,
      ⟨45, 38, by decide, by decide, Finset.mem_singleton_self _⟩, by decide⟩
  refine ⟨hind, hdef17, hdef4913, by norm_num,
    ⟨htr1.1, htr1.2.1, htr1.2.2.1, htr1.2.2.2, htc1⟩,
    ⟨htr2.1, htr2.2.1, htr2.2.2.1, htr2.2.2.2, htc2⟩, ?_, ?_⟩
  · intro c₁ c₂ c₃ X Yhat t k hXY ha hc htc hg2
    rw [isCaseIITypeC_iff, hg2, ha, show (240737 : ℕ) / 119 ^ 2 = 17 by decide,
      hind, hdef17] at htc
    obtain ⟨t0, k0, ht0, hk0, hmem0⟩ := htc.2.2.2.2.2.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem0)
    rw [hk0] at hXY; rw [ht0, hk0] at hc
    rcases Finset.mem_insert.mp htc.2.2.2.1 with hxy | hxy <;>
      (try replace hxy := Finset.mem_singleton.mp hxy) <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; first | exact hc | omega)
  · intro c₁ c₂ c₃ X Yhat t k hXY ha hc htc hg2
    rw [isCaseIITypeC_iff, hg2, ha, show (240737 : ℕ) / 7 ^ 2 = 4913 by decide,
      hind, hdef4913] at htc
    obtain ⟨t0, k0, ht0, hk0, hmem0⟩ := htc.2.2.2.2.2.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem0)
    rw [hk0] at hXY; rw [ht0, hk0] at hc
    rcases Finset.mem_insert.mp htc.2.2.2.1 with hxy | hxy <;>
      (try replace hxy := Finset.mem_singleton.mp hxy) <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; first | exact hc | omega)

/-- **Example 13, line 1064 arithmetic erratum**: `DescartesSteiner.tex` writes
$a = 7^2 \cdot 17^3 = 34391$, whereas $7^2 \cdot 17^3 = 240737$ (the actual $a$ value of
`[36, 45, 464]`) and $34391 = 7 \cdot 17^3$ cannot occur for any Case ii primitive $DS$-triple
because $7 \equiv 7 \pmod 8$ must divide $g_2$ so $7^2 \mid a$. -/
theorem example_13_type_c_34391_erratum :
    7 ^ 2 * 17 ^ 3 = 240737 ∧ 34391 = 7 * 17 ^ 3 ∧ ¬ (7 ^ 2 ∣ 34391) ∧
      (IsPrimitiveDSTriple 36 45 464 ∧ dsRoot 36 45 464 = 198 ∧
        315 ^ 2 + 2 * 266 ^ 2 = 240737) ∧
      (∀ X Yhat t k : ℕ,
        0 < X → 0 < t → 1 ≤ k → X + k < Yhat →
        (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) →
        t ^ 2 + 2 * k ^ 2 = 34391 →
        (Int.gcd X Yhat).Coprime (Int.gcd t k) → False) := by
  refine ⟨by decide, by decide, by decide,
    ⟨example_13_type_c_240737.2.2.2.2.2.1.1,
      example_13_type_c_240737.2.2.2.2.2.1.2.1, by decide⟩, ?_⟩
  intro X Yhat t k hX ht hk hXY hpell ha hcop
  rw [int_gcd_nat, int_gcd_nat] at hcop
  obtain ⟨hg1_pos, hdvd1, ha1_ge, _, _, hsol1⟩ :=
    pell_posFund_of_gcd_div hX (by omega : X < Yhat) hpell
  obtain ⟨hg2_pos, hdvd2, ha2_ge, _, _, hsol2⟩ := def_posProper_of_gcd_div ht hk
  let g₁ := X.gcd Yhat
  let g₂ := t.gcd k
  let a := t ^ 2 + 2 * k ^ 2
  obtain ⟨ha_b, _, _, _, hg1_str, _, hb_str⟩ :=
    caseII_prime_structure hg1_pos hg2_pos hcop ha1_ge ha2_ge
      (Nat.mul_div_cancel' hdvd1).symm (Nat.mul_div_cancel' hdvd2).symm hsol1 hsol2
  have hp7 : Nat.Prime 7 := by decide
  have h7_dvd_a : 7 ∣ t ^ 2 + 2 * k ^ 2 := by rw [ha]; exact ⟨4913, by decide⟩
  rw [ha_b] at h7_dvd_a
  rcases hp7.dvd_mul.mp h7_dvd_a with h7g | h7b
  · have h7_mul : 7 ∣ g₁ * g₂ := hp7.dvd_of_dvd_pow h7g
    rcases hp7.dvd_mul.mp h7_mul with h7g1 | h7g2
    · have hmod := hg1_str.2 7 (Nat.mem_primeFactors.mpr ⟨hp7, h7g1, hg1_pos.ne'⟩)
      omega
    · have h49 : 7 ^ 2 ∣ t ^ 2 + 2 * k ^ 2 := by
        rw [ha_b, mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h7g2 2) _) _
      rw [ha] at h49
      exact absurd h49 (by decide)
  · have hmod := hb_str.2 7 (Nat.mem_primeFactors.mpr ⟨hp7, h7b, by omega⟩) (by decide)
    omega

end Papers.arxiv_2503_08631

end
