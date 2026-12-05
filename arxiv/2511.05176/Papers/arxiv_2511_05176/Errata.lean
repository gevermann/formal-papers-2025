module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateResultantExt
public import PaperLib.Algebra.Polynomial.HenselLift
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2511_05176.LocalSplit

/-!
# Counterexample and Small-Characteristic Witnesses

This module records self-contained, genuine-carrier finite-field witnesses supporting the
formalization of `arXiv:2511.05176v2` (`deterministicGS.tex`) under standard Lean axioms: three
counterexample witnesses for literal compiled statement discrepancies (paired with the
corresponding sharp hypotheses proved across the formalization), and one small-characteristic
witness motivating unconditional Sudan Frobenius descent:

1. **Sylvester resultant `X`-degree bound (Section 3.1, `\label{lem:res}` (1), line 348)**:
   `errata_lem_res_part1_counterexample` over `ZMod 2` (`deg(Res_Y(g, h)) = 3 > 2 = 2 e₁ e₂`,
   matching the sharp bound `d₂ e₁ + d₁ e₂` of `Polynomial.Bivariate.natDegree_resultant_degX_le`).
2. **Small-characteristic `Y`-derivative vanishing motivating `insepReduceProg`
   (Section 3.3, lines 397–398; `\label{thm:sudan-technical}`, line 417; `\label{thm:intro-sudan}`,
   line 187)**: `sudan_small_char_inseparable_derivative_witness` over `GaloisField 2 4` shows
   `Q^{(0,1)} = 0` despite `deg_Y Q = 2 > 1` in `char F = 2`. Section 3.3 (lines 397–398) assumes
   `char F ≥ poly(n)` (deferring small characteristic to Shoup's algorithm), so `Q^{(0,1)} = 0` in
   `char F = 2` does not contradict §3.3; rather, this witness demonstrates why Frobenius `p`-th
   root descent (`insepReduceProg` in `SudanHelpers.lean`) is needed when strengthening
   `\label{thm:sudan-technical}` (line 417) and `\label{thm:intro-sudan}` (line 187)
   unconditionally to every finite field without invoking Shoup's algorithm.
3. **Boundary agreement `= √((k-1)n)` in Guruswami--Sudan root containment and extraction
   (`\label{lem:close-enough-polynomials-are-roots-GS}` line 542, `\label{thm:det-gs}` line 554,
   `\label{algo:det-gs-algo}` lines 693, 723, 729; proof overview line 524 vs.
   `\label{thm:intro-main}` line 174 and `L` lines 561, 566)**:
   `errata_gs_root_containment_boundary_counterexample` and
   `errata_det_gs_extraction_boundary_counterexample` over `ZMod 5`.
4. **Hensel round bound and nonzero-`V` guard in `\label{clm:nontrivial-gcd}` (lines 1022, 1111)
   and `\label{algo:split}` (lines 1007, 1061, 1068–1075)**:
   `errata_split_hensel_rounds_counterexample` over `ZMod 3`
   (`2^t = 8 ≤ (2 deg_Y P - 1) deg_X P = 30`).

## Main declarations

* `Papers.arxiv_2511_05176.errata_lem_res_part1_counterexample`
* `Papers.arxiv_2511_05176.sudan_small_char_inseparable_derivative_witness`
* `Papers.arxiv_2511_05176.errata_gs_root_containment_boundary_counterexample`
* `Papers.arxiv_2511_05176.errata_det_gs_extraction_boundary_counterexample`
* `Papers.arxiv_2511_05176.errata_split_hensel_rounds_counterexample`

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 3.1, `\label{lem:res}` (1) (line 348): `errata_lem_res_part1_counterexample`.
  - Section 3.3 (lines 397–398), `\label{thm:sudan-technical}` (line 417), and
    `\label{thm:intro-sudan}` (line 187): `sudan_small_char_inseparable_derivative_witness`
    (motivating `insepReduceProg` when strengthening unconditionally to small characteristic).
  - `\label{lem:close-enough-polynomials-are-roots-GS}` (line 542), `\label{thm:det-gs}`
    (line 554), `\label{algo:det-gs-algo}` (lines 693, 723, 729; proof overview line 524) vs.
    `\label{thm:intro-main}` (line 174) and `L` (lines 561, 566):
    `errata_gs_root_containment_boundary_counterexample`,
    `errata_det_gs_extraction_boundary_counterexample`.
  - Section 6.2, `\label{clm:nontrivial-gcd}` (lines 1022, 1111) and `\label{algo:split}`
    (lines 1007, 1061, 1068–1075): `errata_split_hensel_rounds_counterexample`.

## Formalization notes

Documents three finite-field counterexample witnesses for literal statement discrepancies in
`arXiv:2511.05176v2` and one small-characteristic witness motivating Frobenius `p`-th root descent
in Sudan's algorithm; see `Papers/arxiv_2511_05176/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

attribute [local instance] Classical.propDecidable

/-- Scoped primality witness for `ZMod 5` field synthesis inside `Papers.arxiv_2511_05176`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma nat_sqrt_eq_of_bounds {n s : ℕ} (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  by_contra hne
  rcases lt_trichotomy (Nat.sqrt n) s with h | h | h
  · have hs : Nat.sqrt n + 1 ≤ s := h
    have := Nat.mul_le_mul hs hs
    omega
  · exact hne h
  · have hs : s + 1 ≤ Nat.sqrt n := h
    have := Nat.mul_le_mul hs hs
    omega

/-! ### 1. Resultant Degree Bound (Section 3.1, `\label{lem:res}` (1), line 348) -/

/-- Counterexample witness over `ZMod 2` for the literal resultant degree bound `2 e₁ e₂` in
Section 3.1 (`\label{lem:res}` (1), line 348): `g = Y ^ 3 + bivarX` (`d₁ = 3`, `e₁ = 1`) and
`h = Y - bivarX` (`d₂ = 1`, `e₂ = 1`) satisfy `Res_Y(g, h) = X ^ 3 + X` of degree
`3 > 2 * 1 * 1`, attaining `d₂ * e₁ + d₁ * e₂ = 3`. -/
theorem errata_lem_res_part1_counterexample :
    let g : (ZMod 2)[X][Y] := Y ^ 3 + bivarX
    let h : (ZMod 2)[X][Y] := Y - bivarX
    g.natDegree = 3 ∧ h.natDegree = 1 ∧
      degX g ≤ 1 ∧ degX h ≤ 1 ∧ degX g = 1 ∧ degX h = 1 ∧
      Polynomial.resultant g h = X ^ 3 + X ∧
      (Polynomial.resultant g h).natDegree = 3 ∧
      2 * 1 * 1 < (Polynomial.resultant g h).natDegree := by
  dsimp only
  set g : (ZMod 2)[X][Y] := Y ^ 3 + bivarX
  set h : (ZMod 2)[X][Y] := Y - bivarX
  have hg_eq : g = Y ^ 3 + C X := by simp [g, bivarX_def]
  have hh_eq : h = Y - C X := by simp [h, bivarX_def]
  have hg_deg : g.natDegree = 3 := by
    rw [hg_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide
  have hh_deg : h.natDegree = 1 := hh_eq ▸ Polynomial.natDegree_X_sub_C X
  have hg_degX : degX g = 1 := by
    apply le_antisymm
    · rw [hg_eq]; refine (degX_add_le _ _).trans ?_
      have hY3 : degX (Y ^ 3 : (ZMod 2)[X][Y]) = 0 := by
        rw [← one_mul (Y ^ 3 : (ZMod 2)[X][Y]), ← Polynomial.C_1,
          Polynomial.C_mul_X_pow_eq_monomial, degX_monomial, Polynomial.natDegree_one]
      rw [hY3, degX_C, Polynomial.natDegree_X]; decide
    · have hc0 : g.coeff 0 = X := by simp [hg_eq]
      simpa [hc0] using coeff_natDegree_le_degX g 0
  have hh_degX : degX h = 1 := by
    apply le_antisymm
    · rw [hh_eq]; refine (degX_sub_le _ _).trans ?_
      rw [degX_Y, degX_C, Polynomial.natDegree_X]; decide
    · have hc0 : h.coeff 0 = -X := by
        rw [hh_eq, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
      simpa [hc0] using coeff_natDegree_le_degX h 0
  have hres : Polynomial.resultant g h = X ^ 3 + X := by
    change Polynomial.resultant g h g.natDegree h.natDegree = X ^ 3 + X
    rw [hh_deg, hh_eq, Polynomial.resultant_X_sub_C_right g g.natDegree X le_rfl, hg_deg, hg_eq]
    have hev : (Y ^ 3 + C X : (ZMod 2)[X][Y]).eval X = X ^ 3 + X := by simp
    have hneg1 : ((-1 : (ZMod 2)[X]) ^ 3) = -1 := by norm_num
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    rw [hev, hneg1, neg_one_mul]
    linear_combination -(X ^ 3 + X) * h2
  have hres_deg : (X ^ 3 + X : (ZMod 2)[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; decide
  refine ⟨hg_deg, hh_deg, hg_degX.le, hh_degX.le, hg_degX, hh_degX, hres, ?_, ?_⟩ <;>
    rw [hres, hres_deg]
  decide

/-! ### 2. Small-Characteristic `Y`-Derivative Vanishing (Motivating `insepReduceProg`) -/

/-- Small-characteristic witness over `GaloisField 2 4` (`|F| = 16`, `char F = 2`, `k = 2`,
`n = 13`) illustrating inseparable `Y`-derivative vanishing in Sudan list decoding: there exist
distinct evaluation points `α : Fin 13 → GaloisField 2 4`, values `β`, the message `f = X` of
degree `< 2` with agreement `10 > ⌊√26⌋ = 5` (while no polynomial of degree `< 2` agrees on all
`13` points), and a nonzero interpolation polynomial `Q` of `Y`-degree `2 > 1` and
`(1, 1)`-weighted degree `≤ 5` vanishing at all `(α j, β j)` whose first `Y`-Hasse derivative
`Q^{(0,1)}` is identically `0`.

Section 3.3 (`deterministicGS.tex`, lines 397–398) assumes `char F ≥ poly(n)` (deferring small
characteristic to Shoup's algorithm), so `Q^{(0,1)} = 0` in `char F = 2` does not contradict §3.3;
rather, this witness demonstrates why Frobenius `p`-th root descent (`insepReduceProg` in
`SudanHelpers.lean`) is needed when strengthening `\label{thm:sudan-technical}` (line 417) and
`\label{thm:intro-sudan}` (line 187) unconditionally to every finite field without invoking Shoup's
algorithm. -/
theorem sudan_small_char_inseparable_derivative_witness :
    let F := GaloisField 2 4
    let f : F[X] := X
    Nat.card F = 16 ∧ (2 : F) = 0 ∧
      ∃ (α β : Fin 13 → F) (Q : F[X][Y]),
        Function.Injective α ∧
        f ∈ Polynomial.degreeLT F 2 ∧
        Q ≠ 0 ∧ Q.natDegree = 2 ∧ 1 < Q.natDegree ∧
        weightedDeg 1 (2 - 1) Q ≤ Nat.sqrt (2 * (2 - 1) * 13) ∧
        (∀ j : Fin 13, Q.evalEval (α j) (β j) = 0) ∧
        Nat.sqrt (2 * (2 - 1) * 13) <
          (Finset.univ.filter fun j : Fin 13 ↦ f.eval (α j) = β j).card ∧
        ¬ (∃ g ∈ Polynomial.degreeLT F 2, ∀ j : Fin 13, g.eval (α j) = β j) ∧
        bivarHasseDeriv 0 1 Q = 0 ∧ Polynomial.derivative Q = 0 := by
  dsimp only
  let F := GaloisField 2 4
  have : Fintype F := Fintype.ofFinite F
  have hNatCard : Nat.card F = 16 := by rw [GaloisField.card 2 4 (by decide)]; decide
  have hFinCard : Fintype.card F = 16 := by rwa [← Nat.card_eq_fintype_card]
  have h2F : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 13) (β := F)
    (by rw [Fintype.card_fin, hFinCard]; decide)
  let α : Fin 13 → F := emb
  have hα : Function.Injective α := emb.injective
  let β : Fin 13 → F := fun j ↦ if j.1 < 10 then α j else α j + 1
  let j10 : Fin 13 := ⟨10, by decide⟩
  let j11 : Fin 13 := ⟨11, by decide⟩
  let j12 : Fin 13 := ⟨12, by decide⟩
  let pX : F[X] := (X - C (α j10)) * (X - C (α j11)) * (X - C (α j12))
  have hpX_monic : pX.Monic :=
    ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
  have hpX_deg : pX.natDegree = 3 := by
    have h12 : ((X - C (α j10)) * (X - C (α j11))).Monic :=
      (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
    rw [h12.natDegree_mul (Polynomial.monic_X_sub_C _),
      (Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _)]
    simp
  let u : F[X][Y] := Y - bivarX
  have hu_monic : u.Monic := by rw [show u = Y - C X by simp [u, bivarX_def]]; exact monic_X_sub_C X
  have hu2_monic : (u ^ 2).Monic := hu_monic.pow 2
  have hu2_deg : (u ^ 2).natDegree = 2 := by
    rw [hu_monic.natDegree_pow 2, show u = Y - C X by simp [u, bivarX_def],
      Polynomial.natDegree_X_sub_C]
  let Q : F[X][Y] := u ^ 2 * C pX
  have hCpX_ne : (C pX : F[X][Y]) ≠ 0 := Polynomial.C_ne_zero.mpr hpX_monic.ne_zero
  have hQ_ne : Q ≠ 0 := mul_ne_zero hu2_monic.ne_zero hCpX_ne
  have hQ_deg : Q.natDegree = 2 := by
    rw [Polynomial.natDegree_mul hu2_monic.ne_zero hCpX_ne, hu2_deg, Polynomial.natDegree_C]
  have hsqrt : Nat.sqrt (2 * (2 - 1) * 13) = 5 :=
    nat_sqrt_eq_of_bounds (by decide) (by decide)
  have hQ_wdeg : weightedDeg 1 (2 - 1) Q ≤ Nat.sqrt (2 * (2 - 1) * 13) := by
    rw [show 2 - 1 = 1 by rfl, weightedDeg_one_one_eq_totDeg, hsqrt]
    have hu_t : totDeg u ≤ 1 := by
      refine (totDeg_sub_le (Y : F[X][Y]) bivarX).trans ?_
      rw [totDeg_Y, totDeg_bivarX]; decide
    have hu2_t : totDeg (u ^ 2) ≤ 2 := by
      rw [sq]; exact (totDeg_mul_le u u).trans (by omega)
    exact (totDeg_mul_le (u ^ 2) (C pX)).trans (by rw [totDeg_C, hpX_deg]; omega)
  have hQ_van : ∀ j : Fin 13, Q.evalEval (α j) (β j) = 0 := fun j ↦ by
    simp only [Q, u, Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_sub,
      Polynomial.evalEval_X, evalEval_bivarX, Polynomial.evalEval_C]
    by_cases hj : j.1 < 10
    · simp [β, hj]
    · have hj_cases : j = j10 ∨ j = j11 ∨ j = j12 := by
        rcases j with ⟨v, hv⟩
        dsimp only at hj
        have : v = 10 ∨ v = 11 ∨ v = 12 := by omega
        rcases this with rfl | rfl | rfl <;> simp [j10, j11, j12]
      rcases hj_cases with rfl | rfl | rfl <;> simp [pX]
  have hagree : Nat.sqrt (2 * (2 - 1) * 13) <
      (Finset.univ.filter fun j : Fin 13 ↦ (X : F[X]).eval (α j) = β j).card := by
    have hfilt : (Finset.univ.filter fun j : Fin 13 ↦ (X : F[X]).eval (α j) = β j) =
        Finset.univ.filter fun j : Fin 13 ↦ j.1 < 10 := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rw [Polynomial.eval_X]
      by_cases hj : j.1 < 10
      · simp [β, hj]
      · simp only [β, hj, ↓reduceIte, iff_false]
        intro heq; simp at heq
    rw [hfilt, hsqrt]; decide
  have hno_exact : ¬ (∃ g ∈ Polynomial.degreeLT F 2, ∀ j : Fin 13, g.eval (α j) = β j) := by
    rintro ⟨g, hg_mem, hg_all⟩
    have hX_mem : (X : F[X]) ∈ Polynomial.degreeLT F 2 :=
      Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; decide)
    have hdiff_mem : g - X ∈ Polynomial.degreeLT F 2 := Submodule.sub_mem _ hg_mem hX_mem
    let j0 : Fin 13 := ⟨0, by decide⟩
    let j1 : Fin 13 := ⟨1, by decide⟩
    have hr0 : (X - C (α j0)) ∣ (g - X) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_X, hg_all j0]; simp [β, j0]
    have hr1 : (X - C (α j1)) ∣ (g - X) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_X, hg_all j1]; simp [β, j1]
    have hne01 : α j0 ≠ α j1 := fun h ↦ by have := hα h; simp [j0, j1] at this
    have hcop : IsCoprime (X - C (α j0)) (X - C (α j1)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne01))
    have hprod_dvd : (X - C (α j0)) * (X - C (α j1)) ∣ (g - X) := hcop.mul_dvd hr0 hr1
    have hg_eq_X : g = X := by
      by_contra hne
      have hdeg_ge := Polynomial.natDegree_le_of_dvd hprod_dvd (sub_ne_zero.mpr hne)
      rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg_ge
      have hdeg_lt := (Polynomial.natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr
        (Polynomial.mem_degreeLT.mp hdiff_mem)
      omega
    have h10 := hg_all j10
    rw [hg_eq_X, Polynomial.eval_X] at h10
    simp [β, j10] at h10
  have hderiv0 : Polynomial.derivative Q = 0 := by
    have h2biv : (2 : F[X][Y]) = 0 := by
      rw [← map_ofNat C 2, ← map_ofNat C 2, h2F, map_zero, map_zero]
    have hu2_deriv : Polynomial.derivative (u ^ 2) = 0 := by
      rw [sq, Polynomial.derivative_mul]; linear_combination (u * Polynomial.derivative u) * h2biv
    rw [show Q = u ^ 2 * C pX from rfl, Polynomial.derivative_mul, hu2_deriv,
      Polynomial.derivative_C, zero_mul, mul_zero, add_zero]
  have hhasse0 : bivarHasseDeriv 0 1 Q = 0 := by
    rw [bivarHasseDeriv_zero_one_eq_derivative, hderiv0]
  exact ⟨hNatCard, h2F, α, β, Q, hα,
    Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; decide),
    hQ_ne, hQ_deg, by omega, hQ_wdeg, hQ_van, hagree, hno_exact, hhasse0, hderiv0⟩

/-! ### 3. Boundary Agreement `= √((k-1)n)` (`\label{thm:det-gs}`, lines 542, 554, 693) -/

/-- Counterexample witness over `ZMod 5` (`k = 2`, `n = 4`, `√((k - 1) n) = 2`) for the non-strict
agreement threshold `≥ √((k - 1) n)` in `\label{lem:close-enough-polynomials-are-roots-GS}`
(line 542), `\label{thm:det-gs}` (line 554), and proof overview line 524 (versus strict `>` in
`\label{thm:intro-main}`, line 174, and `L`, lines 561, 566): for every multiplicity `m ≥ 1`,
`Q = Y ^ m * (Y - 1) ^ m` has positive `Y`-degree `2 m`, `(1, 1)`-weighted degree
`2 m = m √((k - 1) n)`, and vanishes with multiplicity `m` at all four received points, while
`f = 3 X` (`deg f = 1 < 2`) agrees on `2 = √((k - 1) n)` coordinates yet satisfies `Q.eval f ≠ 0`
and `¬ ((Y - C f) ∣ Q)`. -/
theorem errata_gs_root_containment_boundary_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let α : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
    let β : Fin 4 → ZMod 5 := ![0, 0, 1, 1]
    let f : (ZMod 5)[X] := 3 * X
    let Q : (ZMod 5)[X][Y] := Y ^ m * (Y - 1) ^ m
    Function.Injective α ∧
      Q ≠ 0 ∧ 1 ≤ Q.natDegree ∧ Q.natDegree = 2 * m ∧
      weightedDeg 1 (2 - 1) Q = 2 * m ∧
      weightedDeg 1 (2 - 1) Q = m * Nat.sqrt ((2 - 1) * 4) ∧
      (∀ j : Fin 4, VanishesWithMult Q (α j) (β j) m) ∧
      f ∈ Polynomial.degreeLT (ZMod 5) 2 ∧
      (Finset.univ.filter fun j : Fin 4 ↦ f.eval (α j) = β j).card = 2 ∧
      (Finset.univ.filter fun j : Fin 4 ↦ f.eval (α j) = β j).card = Nat.sqrt ((2 - 1) * 4) ∧
      Q.eval f ≠ 0 ∧ ¬ ((Y - C f) ∣ Q) := by
  dsimp only
  let α : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
  let β : Fin 4 → ZMod 5 := ![0, 0, 1, 1]
  let f : (ZMod 5)[X] := 3 * X
  let Q : (ZMod 5)[X][Y] := Y ^ m * (Y - 1) ^ m
  have hα : Function.Injective α := by decide
  have hYm_monic : (Y ^ m : (ZMod 5)[X][Y]).Monic := (Polynomial.monic_X).pow m
  have hY1_eq : (Y - 1 : (ZMod 5)[X][Y]) = Y - C 1 := by rw [← map_one C]
  have hY1m_monic : ((Y - 1 : (ZMod 5)[X][Y]) ^ m).Monic :=
    hY1_eq ▸ (Polynomial.monic_X_sub_C (1 : (ZMod 5)[X])).pow m
  have hQ_monic : Q.Monic := hYm_monic.mul hY1m_monic
  have hQ_deg : Q.natDegree = 2 * m := by
    change (Y ^ m * (Y - 1) ^ m : (ZMod 5)[X][Y]).natDegree = 2 * m
    rw [hYm_monic.natDegree_mul hY1m_monic, Polynomial.natDegree_X_pow, hY1_eq,
      (Polynomial.monic_X_sub_C (1 : (ZMod 5)[X])).natDegree_pow, Polynomial.natDegree_X_sub_C,
      mul_one, Nat.two_mul]
  have hpow_tdeg : ∀ (P : (ZMod 5)[X][Y]), totDeg P ≤ 1 →
      ∀ k : ℕ, totDeg (P ^ k) ≤ k := fun P hP k ↦ by
    induction k with
    | zero => simp
    | succ r ih => rw [pow_succ]; exact (totDeg_mul_le _ _).trans (by omega)
  have hQ_wdeg : weightedDeg 1 (2 - 1) Q = 2 * m := by
    rw [show 2 - 1 = 1 by rfl, weightedDeg_one_one_eq_totDeg]
    apply le_antisymm
    · have hY1_t : totDeg (Y - 1 : (ZMod 5)[X][Y]) ≤ 1 :=
        (totDeg_sub_le Y 1).trans (by rw [totDeg_Y, totDeg_one]; decide)
      have h1 := hpow_tdeg Y (by rw [totDeg_Y]) m
      have h2 := hpow_tdeg (Y - 1) hY1_t m
      exact (totDeg_mul_le (Y ^ m) ((Y - 1) ^ m)).trans (by omega)
    · rw [← weightedDeg_one_one_eq_totDeg]
      simpa [hQ_deg] using mul_natDegree_le_weightedDeg 1 1 Q
  have hlin_mult : ∀ (x c : ZMod 5) (k : ℕ),
      VanishesWithMult ((Y - C (C c) : (ZMod 5)[X][Y]) ^ k) x c k := fun x c k ↦ by
    induction k with
    | zero => simp
    | succ r ih =>
      have h1 : VanishesWithMult (Y - C (C c) : (ZMod 5)[X][Y]) x c 1 := by simp
      simpa [pow_succ] using vanishesWithMult_mul ih h1
  have hQ_mult : ∀ j : Fin 4, VanishesWithMult Q (α j) (β j) m := fun j ↦ by
    fin_cases j
    · have h0 := hlin_mult (α 0) 0 m; simp only [map_zero, sub_zero] at h0
      simpa [Q, β] using vanishesWithMult_mul h0 (vanishesWithMult_zero ((Y - 1) ^ m) (α 0) 0)
    · have h0 := hlin_mult (α 1) 0 m; simp only [map_zero, sub_zero] at h0
      simpa [Q, β] using vanishesWithMult_mul h0 (vanishesWithMult_zero ((Y - 1) ^ m) (α 1) 0)
    · have h1 := hlin_mult (α 2) 1 m; simp only [map_one] at h1
      simpa [Q, β] using vanishesWithMult_mul (vanishesWithMult_zero (Y ^ m) (α 2) 1) h1
    · have h1 := hlin_mult (α 3) 1 m; simp only [map_one] at h1
      simpa [Q, β] using vanishesWithMult_mul (vanishesWithMult_zero (Y ^ m) (α 3) 1) h1
  have hf_deg : f ∈ Polynomial.degreeLT (ZMod 5) 2 := by
    rw [Polynomial.mem_degreeLT]
    have hfC : f = C 3 * X := by simp only [f, ← map_ofNat C 3]
    rw [hfC]; exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le 3) (by decide)
  have hcard : (Finset.univ.filter fun j : Fin 4 ↦ f.eval (α j) = β j).card = 2 := by
    have hf_ev : ∀ x : ZMod 5, f.eval x = 3 * x := fun x ↦ by simp [f]
    simp_rw [hf_ev]; decide
  have heval_ne : Q.eval f ≠ 0 := by
    intro h0
    have hev1 := congr_arg (fun p : (ZMod 5)[X] ↦ p.eval 1) h0
    simp only [Q, f, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at hev1
    rw [← mul_pow] at hev1
    have h32 : ((3 * 1) * (3 * 1 - 1) : ZMod 5) = 1 := by decide
    rw [h32, one_pow] at hev1
    exact one_ne_zero hev1
  have hnot_dvd : ¬ ((Y - C f) ∣ Q) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; exact heval_ne
  have hsqrt : Nat.sqrt ((2 - 1) * 4) = 2 := nat_sqrt_eq_of_bounds (by decide) (by decide)
  exact ⟨hα, hQ_monic.ne_zero, show 1 ≤ Q.natDegree by omega, hQ_deg, hQ_wdeg,
    by rw [hQ_wdeg, hsqrt, mul_comm], hQ_mult, hf_deg, hcard, by rw [hcard, hsqrt], heval_ne,
    hnot_dvd⟩

/-- Counterexample witness over `ZMod 5` (`k = 1`, `n = 2`, `√((k - 1) n) = 0`) for zero-locus
extraction under non-strict agreement `≥ √((k - 1) n)` in `\label{thm:det-gs}` (line 554) and
`\label{algo:det-gs-algo}` (lines 693, 723, 729; versus strict `>` in `\label{thm:intro-main}`,
line 174, and `L`, lines 561, 566): for `w = ![(0, 0), (1, 0)]`,
`g = (Y - 1)(Y - 2)(Y - 3)(Y - 4)` is primitive, non-useless, and word-stable on `w`, and is
divisible by multiple distinct degree-`0` factors `Y - 1` and `Y - 2` of agreement
`0 = √((1 - 1) · 2)`, yet its zero locus `{j | g(w_j) = 0}` is empty so single-interpolation
extraction cannot recover multiple factors. -/
theorem errata_det_gs_extraction_boundary_counterexample :
    let w : Fin 2 → ZMod 5 × ZMod 5 := ![(0, 0), (1, 0)]
    let g : (ZMod 5)[X][Y] := (Y - 1) * (Y - 2) * (Y - 3) * (Y - 4)
    g.IsPrimitive ∧
      ¬ IsUseless g (Set.range fun j ↦ (w j).1) ∧
      IsStableWord g w ∧
      (Y - C (C (1 : ZMod 5))) ∣ g ∧
      (Y - C (C (2 : ZMod 5))) ∣ g ∧
      (Finset.univ.filter fun j : Fin 2 ↦ g.evalEval (w j).1 (w j).2 = 0) = ∅ := by
  dsimp only
  let w : Fin 2 → ZMod 5 × ZMod 5 := ![(0, 0), (1, 0)]
  let g : (ZMod 5)[X][Y] := (Y - 1) * (Y - 2) * (Y - 3) * (Y - 4)
  have hm_lin : ∀ c : (ZMod 5)[X], (Y - C c : (ZMod 5)[X][Y]).Monic := Polynomial.monic_X_sub_C
  have hg_eq : g = (Y - C 1) * (Y - C 2) * (Y - C 3) * (Y - C 4) := by
    simp only [g, ← map_one C, ← map_ofNat C 2, ← map_ofNat C 3, ← map_ofNat C 4]
  have hg_monic : g.Monic :=
    hg_eq ▸ (((hm_lin 1).mul (hm_lin 2)).mul (hm_lin 3)).mul (hm_lin 4)
  have hspec_deg : ∀ α : ZMod 5, (evalBivarXRingHom α g).natDegree = 4 := fun α ↦ by
    rw [evalBivarXRingHom_apply, hg_monic.natDegree_map (evalRingHom α), hg_eq,
      (((hm_lin 1).mul (hm_lin 2)).mul (hm_lin 3)).natDegree_mul (hm_lin 4),
      ((hm_lin 1).mul (hm_lin 2)).natDegree_mul (hm_lin 3),
      (hm_lin 1).natDegree_mul (hm_lin 2)]
    simp only [Polynomial.natDegree_X_sub_C]
  have heval0 : ∀ α : ZMod 5, g.evalEval α 0 ≠ 0 := fun α ↦ by
    have hval : g.evalEval α 0 = ((0 - 1) * (0 - 2) * (0 - 3) * (0 - 4) : ZMod 5) := by
      simp [← eval_evalBivarXRingHom, g, map_ofNat]
    rw [hval]; decide
  have hnot_useless : ¬ IsUseless g (Set.range fun j ↦ (w j).1) := by
    rw [isUseless_iff]
    rintro ⟨α, _, hAt⟩
    rw [isUselessAt_iff] at hAt
    have h4 := hspec_deg α; omega
  have hstable : IsStableWord g w := by
    rw [isStableWord_iff]; intro j
    rw [isStableAt_iff]; right; rw [isStableTypeB_iff]
    fin_cases j <;> exact ⟨by rw [hspec_deg]; decide, heval0 _⟩
  have hdvd1 : (Y - C (C (1 : ZMod 5))) ∣ g := by
    simp only [g, map_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hdvd2 : (Y - C (C (2 : ZMod 5))) ∣ g := by
    simp only [g, map_ofNat]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hempty : (Finset.univ.filter fun j : Fin 2 ↦ g.evalEval (w j).1 (w j).2 = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j _
    fin_cases j <;> exact heval0 _
  exact ⟨hg_monic.isPrimitive, hnot_useless, hstable, hdvd1, hdvd2, hempty⟩

/-! ### 4. Hensel Round Bound (Section 6.2) -/

/-- Counterexample witness over `ZMod 3` for the Hensel round bound `t = 2 ⌈log₂(deg_Y P)⌉ + 1`
in Section 6.2 (`\label{clm:nontrivial-gcd}`, lines 1022, 1111; `\label{algo:split}`, lines 1007,
1061, 1068–1075, where the nonzero guard `V ≠ 0` is also omitted): `P = Y * (Y - 1) - bivarX ^ 10`
is primitive of `Y`-degree `2` and `X`-degree `10` with `t = 3` (`2 ^ t = 8`) and
`P(0, Y) = Y * (Y - 1)`. The lifts `g_t = Y`, `h_t = Y - 1` and nonzero polynomials `U = 1`,
`V = Y - 1` satisfy all congruence and degree constraints modulo `⟨bivarX⟩ ^ 8`, yet `gcd(P, V)`
has `Y`-degree `0` both in `(RatFunc (ZMod 3))[Y]` and across all common divisors in
`(ZMod 3)[X][Y]`. -/
theorem errata_split_hensel_rounds_counterexample :
    let P : (ZMod 3)[X][Y] := Y * (Y - 1) - bivarX ^ 10
    let g_t : (ZMod 3)[X][Y] := Y
    let h_t : (ZMod 3)[X][Y] := Y - 1
    let U : (ZMod 3)[X][Y] := 1
    let V : (ZMod 3)[X][Y] := Y - 1
    P.IsPrimitive ∧ P.natDegree = 2 ∧ degX P = 10 ∧
      2 * Nat.clog 2 P.natDegree + 1 = 3 ∧
      evalBivarXRingHom 0 P = X * (X - 1) ∧
      P - g_t * h_t ∈ bivarXIdeal 0 (2 ^ 3) ∧
      g_t - Y ∈ bivarXIdeal 0 1 ∧ h_t - (Y - 1) ∈ bivarXIdeal 0 1 ∧
      V ≠ 0 ∧ U * h_t - V ∈ bivarXIdeal 0 (2 ^ 3) ∧
      U.natDegree = 0 ∧ V.natDegree ≤ P.natDegree - 1 ∧
      degX U ≤ 2 ^ 3 - 1 ∧ degX V ≤ degX P ∧
      (EuclideanDomain.gcd (P.map (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))))
        (V.map (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))))).natDegree = 0 ∧
      ∀ D : (ZMod 3)[X][Y], D ∣ P → D ∣ V → D.natDegree = 0 := by
  dsimp only
  let P : (ZMod 3)[X][Y] := Y * (Y - 1) - bivarX ^ 10
  let g_t : (ZMod 3)[X][Y] := Y
  let h_t : (ZMod 3)[X][Y] := Y - 1
  let U : (ZMod 3)[X][Y] := 1
  let V : (ZMod 3)[X][Y] := Y - 1
  have hY2_monic : (Y * (Y - 1) : (ZMod 3)[X][Y]).Monic :=
    Polynomial.monic_X.mul (by simpa using Polynomial.monic_X_sub_C (1 : (ZMod 3)[X]))
  have hY2_deg : (Y * (Y - 1) : (ZMod 3)[X][Y]).natDegree = 2 := by
    rw [Polynomial.monic_X.natDegree_mul
      (by simpa using Polynomial.monic_X_sub_C (1 : (ZMod 3)[X])),
      Polynomial.natDegree_X, show (Y - 1 : (ZMod 3)[X][Y]) = Y - C 1 by rw [← map_one C],
      Polynomial.natDegree_X_sub_C]
  have hP_eq : P = Y * (Y - 1) - C (X ^ 10) := by simp [P, bivarX_def]
  have hC10_lt :
      (C (X ^ 10) : (ZMod 3)[X][Y]).degree < (Y * (Y - 1) : (ZMod 3)[X][Y]).degree := by
    rw [Polynomial.degree_eq_natDegree hY2_monic.ne_zero, hY2_deg]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hP_monic : P.Monic := hP_eq ▸ hY2_monic.sub_of_left hC10_lt
  have hP_deg : P.natDegree = 2 := by
    rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hY2_deg
    · rw [Polynomial.natDegree_C, hY2_deg]; decide
  have hV_eq : V = Y - C 1 := by simp only [V, ← map_one C]
  have hV_monic : V.Monic := hV_eq ▸ Polynomial.monic_X_sub_C (1 : (ZMod 3)[X])
  have hV_deg : V.natDegree = 1 := hV_eq ▸ Polynomial.natDegree_X_sub_C (1 : (ZMod 3)[X])
  have hV_degX : degX V = 0 := by
    rw [hV_eq]; exact Nat.eq_zero_of_le_zero ((degX_sub_le Y (C 1)).trans (by
      rw [degX_Y, degX_C, Polynomial.natDegree_one]; decide))
  have hP_degX : degX P = 10 := by
    apply le_antisymm
    · rw [hP_eq]; refine (degX_sub_le _ _).trans (max_le ?_ ?_)
      · refine (degX_mul_le _ _).trans ?_
        rw [degX_Y, show (Y - 1 : (ZMod 3)[X][Y]) = V from rfl, hV_degX]; decide
      · rw [degX_C, Polynomial.natDegree_X_pow]
    · have hc0 : P.coeff 0 = -X ^ 10 := by
        rw [hP_eq, mul_comm (Y : (ZMod 3)[X][Y]) (Y - 1), Polynomial.coeff_sub,
          Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero, zero_sub]
      have hle := coeff_natDegree_le_degX P 0
      rwa [hc0, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow] at hle
  have hmod_P : P - g_t * h_t ∈ bivarXIdeal 0 (2 ^ 3) := by
    rw [mem_bivarXIdeal_iff]
    refine ⟨C (-X ^ 2), ?_⟩
    have hlhs : P - g_t * h_t = C (-X ^ 10) := by
      simp only [P, g_t, h_t, bivarX_def, sub_sub_cancel_left, ← map_pow, ← map_neg]
    rw [hlhs, map_zero, sub_zero, ← map_mul]; congr 1; ring
  have hU_degX : degX U = 0 := by
    rw [show U = C 1 by simp only [U, ← map_one C], degX_C, Polynomial.natDegree_one]
  have hres : Polynomial.resultant P V = -X ^ 10 := by
    change Polynomial.resultant P V P.natDegree V.natDegree = -X ^ 10
    rw [hV_deg, hV_eq, Polynomial.resultant_X_sub_C_right P P.natDegree 1 le_rfl, hP_deg, hP_eq]
    simp
  have hres_ne : Polynomial.resultant P V ≠ 0 := by
    rw [hres, neg_ne_zero]; exact pow_ne_zero 10 Polynomial.X_ne_zero
  have hno_dvd : ∀ D : (ZMod 3)[X][Y], D ∣ P → D ∣ V → D.natDegree = 0 := fun D hDP hDV ↦ by
    by_contra hne0
    exact hres_ne ((resultant_eq_zero_iff_exists_common_dvd_pos_natDegree
      (Or.inr hV_monic.ne_zero)).mpr ⟨D, Nat.pos_of_ne_zero hne0, hDP, hDV⟩)
  let φ : (ZMod 3)[X] →+* RatFunc (ZMod 3) := algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))
  have hcop : IsCoprime (P.map φ) (V.map φ) :=
    not_not.mp (mt (resultant_eq_zero_iff_not_isCoprime_ratFunc (Or.inr hV_monic.ne_zero)).mpr
      hres_ne)
  have hgcd_deg : (EuclideanDomain.gcd (P.map φ) (V.map φ)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit
      (hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  refine ⟨hP_monic.isPrimitive, hP_deg, hP_degX, by rw [hP_deg]; decide, by simp,
    hmod_P, by simp [zero_mem], by simp [zero_mem], hV_monic.ne_zero,
    by simp [zero_mem], by simp, show V.natDegree ≤ P.natDegree - 1 by omega,
    show degX U ≤ 2 ^ 3 - 1 by omega, show degX V ≤ degX P by omega, hgcd_deg, hno_dvd⟩

end Papers.arxiv_2511_05176
