module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.RothLogDeriv

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel

/-!
# Mod-p Spreading-Out and Finite-Field Fiber and Singular-Locus Bounds

This module establishes integer nonvanishing, an explicit good-prime modulus `M > 0`, and uniform
finite-field solution-counting bounds over `ZMod p` for rational-function fibers, poles,
critical points, and the 2×2 and 3×3 singular Jacobian loci:

- `exists_goodPrime_modulus`: explicit modulus `M > 0` transferring nonvanishing and linear
  independence (including 3-polynomial linear independence of `a_P b_Q, a_Q b_P, b_P b_Q`) to
  `ZMod p` for all primes `p ∤ M`.
- `card_filter_ratEval_eq_le`, `card_filter_not_ratNonPole_le`,
  `card_filter_ratDerivEval_eq_zero_le`, `card_filter_jx_eq_zero_le`,
  `card_filter_d3_eq_zero_le`: uniform finite-field point-count bounds.

## Main declarations

- `ratDerivNum_ne_zero`, `ratDerivNum_snd_ne_zero`, `jxClearedPoly_ne_zero`, `d3ClearedPoly_ne_zero`
- `exists_goodPrime_modulus`
- `ratDerivEval`, `ratLogDerivREval`
- `card_filter_ratEval_eq_le`, `card_filter_not_ratNonPole_le`,
  `card_filter_ratDerivEval_eq_zero_le`, `card_filter_jx_eq_zero_le`, `card_filter_d3_eq_zero_le`

## Source correspondence

Corresponds to the mod-`p` spreading-out and Schwartz--Zippel / fiber counting arguments in
Section 4 (`\label{thm: dim}`, Steps 4--8) and Section 5 (`\label{thm: degree}`) of Zi Li Lim
(`arXiv:2501.04887v1`).
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset Matrix
open scoped BigOperators Polynomial

section ModPSpreadingOut

/-- Nonvanishing of `ratDerivNum P` in `ℤ[X]` whenever `P, Q, 1` are `ℚ`-linearly independent. -/
theorem ratDerivNum_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : ratDerivNum P ≠ 0 := by
  intro h0
  exact ratDerivNum_map_ne_zero_of_charZero (L := ℚ) hPQ (by rw [h0, Polynomial.map_zero])

/-- Nonvanishing of `ratDerivNum Q` in `ℤ[X]` whenever `P, Q, 1` are `ℚ`-linearly independent. -/
theorem ratDerivNum_snd_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : ratDerivNum Q ≠ 0 := by
  intro h0
  exact ratDerivNum_snd_map_ne_zero_of_charZero (L := ℚ) hPQ (by rw [h0, Polynomial.map_zero])

/-- Nonvanishing of `rNum P Q` in `ℤ[X]` whenever `P, Q, 1` are `ℚ`-linearly independent. -/
theorem rNum_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : rNum P Q ≠ 0 :=
  mul_ne_zero (ratDerivNum_ne_zero hPQ) (ratDerivDen_ne_zero Q)

/-- Nonvanishing of `rDen P Q` in `ℤ[X]` whenever `P, Q, 1` are `ℚ`-linearly independent. -/
theorem rDen_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : rDen P Q ≠ 0 :=
  mul_ne_zero (ratDerivDen_ne_zero P) (ratDerivNum_snd_ne_zero hPQ)

/-- Nonvanishing of `sDen P Q` in `ℤ[X]` whenever `P, Q, 1` are `ℚ`-linearly independent. -/
theorem sDen_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : sDen P Q ≠ 0 :=
  mul_ne_zero (rNum_ne_zero hPQ) (rDen_ne_zero hPQ)

/-- Nonvanishing of `jxClearedPoly P Q` in `MvPolynomial (Fin 2) ℤ`. -/
theorem jxClearedPoly_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : jxClearedPoly P Q ≠ 0 := by
  intro h0
  obtain ⟨y₀, y₁, _, _, _, _, _, hne⟩ := exists_nonPole_det2_ne_zero (L := ℚ) hPQ
  apply hne
  rw [h0, map_zero, map_zero]

/-- Nonvanishing of `d3ClearedPoly P Q` in `MvPolynomial (Fin 3) ℤ`. -/
theorem d3ClearedPoly_ne_zero {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : d3ClearedPoly P Q ≠ 0 := by
  intro h0
  obtain ⟨y₀, y₁, y₂, _, _, hne⟩ := exists_nonPole_d3_ne_zero (L := ℚ) hPQ
  apply hne
  rw [h0, map_zero, map_zero]

private lemma exists_pos_map_poly_ne_zero (f : ℤ[X]) (hf : f ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, ¬ p ∣ M → f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨f.leadingCoeff.natAbs, Int.natAbs_pos.mpr hlead, fun p hp hmap ↦ ?_⟩
  have hc : (f.map (Int.castRingHom (ZMod p))).coeff f.natDegree = 0 := by
    rw [hmap, Polynomial.coeff_zero]
  rw [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_natDegree,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  exact hp (Int.natCast_dvd.mp hc)

private lemma exists_pos_map_mvPoly_ne_zero {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (hf : f ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, ¬ p ∣ M → f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hf
  have hcs : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  refine ⟨(f.coeff s).natAbs, Int.natAbs_pos.mpr hcs, fun p hp hmap ↦ ?_⟩
  have hc : (f.map (Int.castRingHom (ZMod p))).coeff s = 0 := by
    simp [hmap]
  rw [MvPolynomial.coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  exact hp (Int.natCast_dvd.mp hc)

/-- **Mod-`p` Spreading-Out Theorem**: for `P, Q : RatFunc ℚ` with `P, Q, 1` `ℚ`-linearly
independent, there exists an explicit positive integer modulus `M > 0` such that for every prime
`p ∤ M`, all denominators, linear-independence relations, derivative numerators, and cleared 2×2
and 3×3 determinant polynomials remain nonzero modulo `p`. -/
theorem exists_goodPrime_modulus (P Q : RatFunc ℚ)
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ M →
      ratModDen P p ≠ 0 ∧
      ratModDen Q p ≠ 0 ∧
      LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p] ∧
      LinearIndependent (ZMod p) ![ratModNum Q p, ratModDen Q p] ∧
      LinearIndependent (ZMod p)
        ![ratModNum P p * ratModDen Q p,
          ratModNum Q p * ratModDen P p,
          ratModDen P p * ratModDen Q p] ∧
      (ratDerivNum P).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (ratDerivNum Q).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (rNum P Q).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (rDen P Q).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (d3ClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  have hP_notC := not_exists_C_of_linearIndependent hPQ
  have hQ_notC := not_exists_C_snd_of_linearIndependent hPQ
  obtain ⟨M₁, hM₁, hlinP⟩ := Polynomial.exists_pos_linearIndependent_zmod_of_linearIndependent_rat
    ![ratNum P, ratDen P] (by
      have h := ratNum_ratDen_linearIndependent P hP_notC
      convert h using 2 with i
      fin_cases i <;> rfl)
  obtain ⟨M₂, hM₂, hlinQ⟩ := Polynomial.exists_pos_linearIndependent_zmod_of_linearIndependent_rat
    ![ratNum Q, ratDen Q] (by
      have h := ratNum_ratDen_linearIndependent Q hQ_notC
      convert h using 2 with i
      fin_cases i <;> rfl)
  obtain ⟨M₀, hM₀, hlinPQ⟩ :=
    Polynomial.exists_pos_linearIndependent_zmod_of_linearIndependent_rat
      ![ratNum P * ratDen Q, ratNum Q * ratDen P, ratDen P * ratDen Q]
      (cleared_triple_linearIndependent hPQ)
  obtain ⟨M₃, hM₃, hdenP⟩ := exists_pos_map_poly_ne_zero (ratDen P) (ratDen_ne_zero P)
  obtain ⟨M₄, hM₄, hdenQ⟩ := exists_pos_map_poly_ne_zero (ratDen Q) (ratDen_ne_zero Q)
  obtain ⟨M₅, hM₅, hdP⟩ := exists_pos_map_poly_ne_zero (ratDerivNum P) (ratDerivNum_ne_zero hPQ)
  obtain ⟨M₆, hM₆, hdQ⟩ :=
    exists_pos_map_poly_ne_zero (ratDerivNum Q) (ratDerivNum_snd_ne_zero hPQ)
  obtain ⟨M₇, hM₇, hrN⟩ := exists_pos_map_poly_ne_zero (rNum P Q) (rNum_ne_zero hPQ)
  obtain ⟨M₈, hM₈, hrD⟩ := exists_pos_map_poly_ne_zero (rDen P Q) (rDen_ne_zero hPQ)
  obtain ⟨M₉, hM₉, hjx⟩ :=
    exists_pos_map_mvPoly_ne_zero (jxClearedPoly P Q) (jxClearedPoly_ne_zero hPQ)
  obtain ⟨M₁₀, hM₁₀, hd3⟩ :=
    exists_pos_map_mvPoly_ne_zero (d3ClearedPoly P Q) (d3ClearedPoly_ne_zero hPQ)
  let M : ℕ := M₀ * M₁ * M₂ * M₃ * M₄ * M₅ * M₆ * M₇ * M₈ * M₉ * M₁₀
  have hM_pos : 0 < M :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (mul_pos (mul_pos hM₀ hM₁) hM₂) hM₃) hM₄) hM₅) hM₆) hM₇) hM₈) hM₉) hM₁₀
  refine ⟨M, hM_pos, fun p _ hp ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  simp only [M, hp_prime.dvd_mul, not_or] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp₀, hp₁⟩, hp₂⟩, hp₃⟩, hp₄⟩, hp₅⟩, hp₆⟩, hp₇⟩, hp₈⟩, hp₉⟩, hp₁₀⟩
  refine ⟨hdenP p hp₃, hdenQ p hp₄, ?_, ?_, ?_, hdP p hp₅, hdQ p hp₆, hrN p hp₇, hrD p hp₈,
    hjx p hp₉, hd3 p hp₁₀⟩
  · have h := hlinP p hp₁
    convert h using 2 with i
    fin_cases i <;> rfl
  · have h := hlinQ p hp₂
    convert h using 2 with i
    fin_cases i <;> rfl
  · have h := hlinPQ p hp₀
    convert h using 2 with i
    fin_cases i <;> simp [ratModNum_def, ratModDen_def, Polynomial.map_mul]

/-- Rational derivative of `P : RatFunc ℚ` evaluated modulo `p` at `y : ZMod p`. -/
noncomputable def ratDerivEval (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : ZMod p) : ZMod p :=
  ratDerivEvalIn (Int.castRingHom (ZMod p)) P y

/-- Definitional expansion of `ratDerivEval`. -/
theorem ratDerivEval_def (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    ratDerivEval P p y =
      ((ratDerivNum P).map (Int.castRingHom (ZMod p))).eval y /
        ((ratDerivDen P).map (Int.castRingHom (ZMod p))).eval y := rfl

/-- Logarithmic derivative `S = R' / R` evaluated modulo `p` at `y : ZMod p`. -/
noncomputable def ratLogDerivREval (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    ZMod p :=
  ratLogDerivREvalIn (Int.castRingHom (ZMod p)) P Q y

/-- Definitional expansion of `ratLogDerivREval`. -/
theorem ratLogDerivREval_def (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    ratLogDerivREval P Q p y =
      ((sNum P Q).map (Int.castRingHom (ZMod p))).eval y /
        ((sDen P Q).map (Int.castRingHom (ZMod p))).eval y := rfl

/-- When `ratNonPole P p y`, `ratEval P p y = a` holds if and only if `y` is a root of
`ratModNum P p - C a * ratModDen P p`. -/
theorem ratEval_eq_iff_sub_eval_eq_zero {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime] {y a : ZMod p}
    (hy : ratNonPole P p y) :
    ratEval P p y = a ↔ (ratModNum P p - Polynomial.C a * ratModDen P p).eval y = 0 := by
  rw [ratNonPole_iff] at hy
  rw [ratEval_def, div_eq_iff hy, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    sub_eq_zero]

/-- When `ratModNum P p` and `ratModDen P p` are `(ZMod p)`-linearly independent,
`ratModNum P p - C a * ratModDen P p` is nonzero for every `a : ZMod p`. -/
theorem ratModNum_sub_C_mul_ratModDen_ne_zero {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlin : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p]) (a : ZMod p) :
    ratModNum P p - Polynomial.C a * ratModDen P p ≠ 0 := by
  intro h0
  have hsum :
      ∑ i : Fin 2, (![1, -a] : Fin 2 → ZMod p) i • ![ratModNum P p, ratModDen P p] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.smul_eq_C_mul, Polynomial.C_1, one_mul, Polynomial.C_neg, neg_mul]
    rw [← sub_eq_add_neg]
    exact h0
  have h1 := Fintype.linearIndependent_iff.mp hlin ![1, -a] hsum 0
  simp at h1

/-- Uniform fiber bound: when `ratModNum P p` and `ratModDen P p` are linearly independent, every
fiber `{y : ZMod p | ratNonPole P p y ∧ ratEval P p y = a}` has at most
`max (ratNum P).natDegree (ratDen P).natDegree` elements. -/
theorem card_filter_ratEval_eq_le {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlin : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p]) (a : ZMod p) :
    (Finset.univ.filter fun y : ZMod p ↦ ratNonPole P p y ∧ ratEval P p y = a).card ≤
      max (ratNum P).natDegree (ratDen P).natDegree := by
  classical
  let f : (ZMod p)[X] := ratModNum P p - Polynomial.C a * ratModDen P p
  have hf_ne : f ≠ 0 := ratModNum_sub_C_mul_ratModDen_ne_zero hlin a
  have hsub : (Finset.univ.filter fun y : ZMod p ↦ ratNonPole P p y ∧ ratEval P p y = a) ⊆
      f.roots.toFinset := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
    exact (ratEval_eq_iff_sub_eval_eq_zero hy.2.1).mp hy.2.2
  have hdeg : f.natDegree ≤ max (ratNum P).natDegree (ratDen P).natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_map_le.trans (le_max_left _ _)
    · exact ((Polynomial.natDegree_C_mul_le a _).trans Polynomial.natDegree_map_le).trans
        (le_max_right _ _)
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hdeg))

/-- Number of poles of `P` in `ZMod p` is at most `(ratDen P).natDegree` whenever
`ratModDen P p ≠ 0`. -/
theorem card_filter_not_ratNonPole_le {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hden : ratModDen P p ≠ 0) :
    (Finset.univ.filter fun y : ZMod p ↦ ¬ ratNonPole P p y).card ≤ (ratDen P).natDegree := by
  classical
  have hsub : (Finset.univ.filter fun y : ZMod p ↦ ¬ ratNonPole P p y) ⊆
      (ratModDen P p).roots.toFinset := by
    intro y hy
    rw [Finset.mem_filter, ratNonPole_iff, not_not] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hden]
    exact hy.2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (ratModDen P p)).trans Polynomial.natDegree_map_le))

/-- At a non-pole `y` of `P`, `ratDerivEval P p y = 0` iff `y` is a root of
`(ratDerivNum P).map (Int.castRingHom (ZMod p))`. -/
theorem ratDerivEval_eq_zero_iff {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime] {y : ZMod p}
    (hy : ratNonPole P p y) :
    ratDerivEval P p y = 0 ↔ ((ratDerivNum P).map (Int.castRingHom (ZMod p))).eval y = 0 := by
  rw [ratNonPole_iff] at hy
  have hden : ((ratDerivDen P).map (Int.castRingHom (ZMod p))).eval y ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
    exact pow_ne_zero 2 hy
  rw [ratDerivEval_def, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hden, fun h ↦ Or.inl h⟩

/-- Number of non-pole zeros of `ratDerivEval P p` is at most `(ratDerivNum P).natDegree`. -/
theorem card_filter_ratDerivEval_eq_zero_le {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hdP : (ratDerivNum P).map (Int.castRingHom (ZMod p)) ≠ 0) :
    (Finset.univ.filter fun y : ZMod p ↦ ratNonPole P p y ∧ ratDerivEval P p y = 0).card ≤
      (ratDerivNum P).natDegree := by
  classical
  have hsub : (Finset.univ.filter fun y : ZMod p ↦ ratNonPole P p y ∧ ratDerivEval P p y = 0) ⊆
      ((ratDerivNum P).map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdP]
    exact (ratDerivEval_eq_zero_iff hy.2.1).mp hy.2.2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

/-- Vanishing equivalence for `-ratDerivEval P p y₀ * ratDerivEval Q p y₁ + ... = 0` modulo `p`. -/
theorem eval_jxClearedPoly_zmod_eq_zero_iff {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {y₀ y₁ : ZMod p} (hP0 : ratNonPole P p y₀) (hQ0 : ratNonPole Q p y₀)
    (hP1 : ratNonPole P p y₁) (hQ1 : ratNonPole Q p y₁) :
    -ratDerivEval P p y₀ * ratDerivEval Q p y₁ + ratDerivEval Q p y₀ * ratDerivEval P p y₁ = 0 ↔
      MvPolynomial.eval ![y₀, y₁] ((jxClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0 :=
  eval_jxClearedPoly_eq_zero_iff (Int.castRingHom (ZMod p)) P Q ![y₀, y₁] hP0 hQ0 hP1 hQ1

/-- Affine Schwartz--Zippel bound on the zero locus of `jxClearedPoly P Q` over `ZMod p`. -/
theorem card_filter_jxClearedPoly_eq_zero_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hjx : (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0) :
    (Finset.univ.filter fun y : Fin 2 → ZMod p ↦
        MvPolynomial.eval y ((jxClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0).card ≤
      (jxClearedPoly P Q).totalDegree * p := by
  classical
  have hsz := MvPolynomial.natCard_affineZero_le_totalDegree_mul_pow hjx
  have hcard_lhs :
      (Finset.univ.filter fun y : Fin 2 → ZMod p ↦
          MvPolynomial.eval y ((jxClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0).card =
        Nat.card {v : Fin 2 → ZMod p //
          MvPolynomial.eval v ((jxClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0} := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  have hdeg : ((jxClearedPoly P Q).map (Int.castRingHom (ZMod p))).totalDegree ≤
      (jxClearedPoly P Q).totalDegree :=
    Finset.sup_le fun m hm ↦ MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hm)
  rw [Nat.card_zmod, Nat.card_fin] at hsz
  rw [hcard_lhs]
  simpa using hsz.trans (Nat.mul_le_mul_right _ hdeg)

/-- Counting bound for pairs `(y₀, y₁) ∈ (ZMod p)²` at non-poles satisfying the 2×2 Jacobian
vanishing condition `-P'(y₀) Q'(y₁) + Q'(y₀) P'(y₁) = 0`. -/
theorem card_filter_jx_eq_zero_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hjx : (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0) :
    (Finset.univ.filter fun y : ZMod p × ZMod p ↦
        ratNonPole P p y.1 ∧ ratNonPole Q p y.1 ∧ ratNonPole P p y.2 ∧ ratNonPole Q p y.2 ∧
        -ratDerivEval P p y.1 * ratDerivEval Q p y.2 +
          ratDerivEval Q p y.1 * ratDerivEval P p y.2 = 0).card ≤
      (jxClearedPoly P Q).totalDegree * p := by
  classical
  have hinj :
      (Finset.univ.filter fun y : ZMod p × ZMod p ↦
          ratNonPole P p y.1 ∧ ratNonPole Q p y.1 ∧ ratNonPole P p y.2 ∧ ratNonPole Q p y.2 ∧
          -ratDerivEval P p y.1 * ratDerivEval Q p y.2 +
            ratDerivEval Q p y.1 * ratDerivEval P p y.2 = 0).card ≤
        (Finset.univ.filter fun y : Fin 2 → ZMod p ↦
          MvPolynomial.eval y ((jxClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0).card := by
    refine Finset.card_le_card_of_injOn (fun y ↦ ![y.1, y.2]) ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      rcases hy.2 with ⟨hP1, hQ1, hP2, hQ2, hdet⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (eval_jxClearedPoly_zmod_eq_zero_iff hP1 hQ1 hP2 hQ2).mp hdet
    · intro a _ b _ hab
      ext
      · exact congrFun hab 0
      · exact congrFun hab 1
  exact hinj.trans (card_filter_jxClearedPoly_eq_zero_le hjx)

/-- At non-poles of `P` and `Q` in `ZMod p`, `sDen P Q` evaluates nonzero iff both
`ratDerivEval P p y` and `ratDerivEval Q p y` are nonzero. -/
theorem sDen_eval_ne_zero_iff_zmod {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime] {y : ZMod p}
    (hP : ratNonPole P p y) (hQ : ratNonPole Q p y) :
    ((sDen P Q).map (Int.castRingHom (ZMod p))).eval y ≠ 0 ↔
      ratDerivEval P p y ≠ 0 ∧ ratDerivEval Q p y ≠ 0 := by
  have hdP : ((ratDerivDen P).map (Int.castRingHom (ZMod p))).eval y ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
    exact pow_ne_zero 2 hP
  have hdQ : ((ratDerivDen Q).map (Int.castRingHom (ZMod p))).eval y ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
    exact pow_ne_zero 2 hQ
  rw [sDen_def, rNum_def, rDen_def]
  simp only [Polynomial.map_mul, Polynomial.eval_mul, ratDerivEval_def, ne_eq, div_eq_zero_iff,
    not_or, mul_eq_zero]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    exact ⟨⟨h1, hdP⟩, ⟨h2, hdQ⟩⟩
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact ⟨⟨h1, hdQ⟩, ⟨hdP, h2⟩⟩

/-- Vanishing equivalence for the 3×3 determinant `D(y₀, y₁, y₂)` modulo `p` at non-poles. -/
theorem eval_d3ClearedPoly_zmod_eq_zero_iff {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {y : Fin 3 → ZMod p}
    (hnp : ∀ k : Fin 3, ratNonPole P p (y k) ∧ ratNonPole Q p (y k) ∧
      ratDerivEval P p (y k) ≠ 0 ∧ ratDerivEval Q p (y k) ≠ 0) :
    (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p) (ratLogDerivREval P Q p) y).det = 0 ↔
      MvPolynomial.eval y ((d3ClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0 :=
  eval_d3ClearedPoly_eq_zero_iff (Int.castRingHom (ZMod p)) P Q y
    (fun k ↦ (hnp k).1) (fun k ↦ (hnp k).2.1)
    (fun k ↦ (sDen_eval_ne_zero_iff_zmod (hnp k).1 (hnp k).2.1).mpr (hnp k).2.2)

/-- Affine Schwartz--Zippel bound on the zero locus of `d3ClearedPoly P Q` over `ZMod p`. -/
theorem card_filter_d3ClearedPoly_eq_zero_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hd3 : (d3ClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0) :
    (Finset.univ.filter fun y : Fin 3 → ZMod p ↦
        MvPolynomial.eval y ((d3ClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0).card ≤
      (d3ClearedPoly P Q).totalDegree * p ^ 2 := by
  classical
  have hsz := MvPolynomial.natCard_affineZero_le_totalDegree_mul_pow hd3
  have hcard_lhs :
      (Finset.univ.filter fun y : Fin 3 → ZMod p ↦
          MvPolynomial.eval y ((d3ClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0).card =
        Nat.card {v : Fin 3 → ZMod p //
          MvPolynomial.eval v ((d3ClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0} := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  have hdeg : ((d3ClearedPoly P Q).map (Int.castRingHom (ZMod p))).totalDegree ≤
      (d3ClearedPoly P Q).totalDegree :=
    Finset.sup_le fun m hm ↦ MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hm)
  rw [Nat.card_zmod, Nat.card_fin] at hsz
  rw [hcard_lhs]
  simpa using hsz.trans (Nat.mul_le_mul_right _ hdeg)

/-- Counting bound for triples `y : Fin 3 → ZMod p` at non-poles satisfying `D(y₀, y₁, y₂) = 0`. -/
theorem card_filter_d3_eq_zero_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hd3 : (d3ClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0) :
    (Finset.univ.filter fun y : Fin 3 → ZMod p ↦
        (∀ k : Fin 3, ratNonPole P p (y k) ∧ ratNonPole Q p (y k) ∧
          ratDerivEval P p (y k) ≠ 0 ∧ ratDerivEval Q p (y k) ≠ 0) ∧
        (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
          (ratLogDerivREval P Q p) y).det = 0).card ≤
      (d3ClearedPoly P Q).totalDegree * p ^ 2 := by
  classical
  have hsub :
      (Finset.univ.filter fun y : Fin 3 → ZMod p ↦
          (∀ k : Fin 3, ratNonPole P p (y k) ∧ ratNonPole Q p (y k) ∧
            ratDerivEval P p (y k) ≠ 0 ∧ ratDerivEval Q p (y k) ≠ 0) ∧
          (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
            (ratLogDerivREval P Q p) y).det = 0) ⊆
        (Finset.univ.filter fun y : Fin 3 → ZMod p ↦
          MvPolynomial.eval y ((d3ClearedPoly P Q).map (Int.castRingHom (ZMod p))) = 0) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, (eval_d3ClearedPoly_zmod_eq_zero_iff hy.2.1).mp hy.2.2⟩
  exact (Finset.card_le_card hsub).trans (card_filter_d3ClearedPoly_eq_zero_le hd3)

end ModPSpreadingOut

end Papers.arxiv_2501_04887
