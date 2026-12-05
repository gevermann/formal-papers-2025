module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10246.Tiers

/-!
# Improved LGB (Algorithm 3, Section 7), Formalization-Note Disproofs & Witnesses

This module formalizes Section 7 of Sakata–Takagi (`arXiv:2505.10246`,
`main.tex` lines 825–888), together with compiling disproofs of
two pseudocode/definition discrepancies noted in `README.md` (`## Formalization Notes`) and
non-degenerate intended-domain witnesses:

* `improvedCandB`, `improvedLgbStep`, `improvedLgbState`, `improvedLgbBound`, `improvedLgb`:
  **Algorithm 3 (`LGB` improved)** (`main.tex:856-887`), combining the Section 4 termination
  bounds (repaired with `D = deg(H) + 1 = degreeOfRegularity` for `n ≤ m` per `main.tex:471,834`,
  and `macaulayBound` for `n > m`) with the Section 5–6 Tier 3–4 candidate and divisor reductions
  using `\widetilde{B}_{d-1}`.
* `improvedLgbState_eq`, `improvedLgb_correct_of_isWeaklyRevLex`, `improvedLgb_correct_generic`:
  exact equivalence with Algorithm 2 and full correctness without invoking `HPS` in the loop.
* **Formalization Note Disproofs** (under standard Lean axioms):
  - `alg3_literal_bound_incomplete`: using the literal `D = deg(H) = 3` from `main.tex:865` on the
    Section 3.1 Toy Example (`n = 3, m = 4, d = (2, 2, 3, 4)`) strictly misses degree-4 minimal
    generators (`x_3^4`), whereas repaired `improvedLgb 3 toyDegrees` recovers all 7 generators.
  - `reversedGrevlex_disagrees_with_toyExample` and `reversedGrevlex_tier2_false`: using the
    reversed equal-degree tie-breaker `α_i < β_i` written at `main.tex:120` gives `x_1^2 < x_3^2`
    (contradicting `main.tex:447`) and breaks Theorem 5 (Tier 2) on `L = {x_1^2, x_1 x_2}` at
    degree `3`.
* **Intended-Domain Joint Non-Vacuity Witnesses**:
  - `witness_overdetermined_toy`: `n = 3, m = 4, d = (2, 2, 3, 4)` (`n ≤ m`, 7 minimal generators).
  - `witness_underdetermined_ci`: non-monomial complete intersection `⟨x_1^2 - x_2^2, x_1 x_2⟩` in
    `ℚ[x_1, x_2, x_3]` (`n = 3 > m = 2, d = (2, 2)`) with minimal `degRevLex` Gröbner basis
    `{x_1^2 - x_2^2, x_1 x_2, x_2^3}`, weakly reverse-lexicographic leading-term ideal, Fröberg
    Hilbert series `(1 + z)^2 / (1 - z)`, and tight Macaulay bound `3`.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

section ImprovedLGB

/-- Candidate degree-`d` non-divisible monomials `B_d` computed from `(L_G^{(d-1)},
\widetilde{B}_{d-1})` via Tier 3–4 (`main.tex:874-877`, repaired to read `r` from
`\widetilde{B}_{d-1}` and fall back to Tier 1 when `r = 1` at `d = 1`). -/
noncomputable def improvedCandB (n : ℕ) (L_prev B_tilde_prev : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) :=
  if hB : B_tilde_prev.Nonempty then
    if hr : (maxDegRevLex B_tilde_prev hB).support.Nonempty then
      let t := smallestVar (maxDegRevLex B_tilde_prev hB) hr
      ((tier3Candidates t B_tilde_prev).filter fun m ↦
          ∀ l ∈ lgbDivByVar L_prev t, ¬ l ≤ m) ∪
        tier3Free t B_tilde_prev
    else
      (tier1Candidates n B_tilde_prev).filter fun m ↦ ∀ l ∈ L_prev, ¬ l ≤ m
  else ∅

/-- One iteration of Algorithm 3 (`main.tex:873-884`) at degree `d ≥ 1`, updating
`(L_G^{(d-1)}, \widetilde{B}_{d-1}) ↦ (L_G^{(d)}, \widetilde{B}_d)`. -/
noncomputable def improvedLgbStep (n : ℕ) (H : PowerSeries ℤ)
    (state : Finset (Fin n →₀ ℕ) × Finset (Fin n →₀ ℕ)) (d : ℕ) :
    Finset (Fin n →₀ ℕ) × Finset (Fin n →₀ ℕ) :=
  let B := improvedCandB n state.1 state.2
  let N := B.card - (PowerSeries.coeff d H).toNat
  let added := topN B N
  (state.1 ∪ added, B \ added)

/-- State `(L_G^{(d)}, \widetilde{B}_d)` of Algorithm 3 after executing degrees `1, …, d`,
initialized at `(∅, {1})` (`main.tex:869-872`). -/
noncomputable def improvedLgbState (n : ℕ) (H : PowerSeries ℤ) :
    ℕ → Finset (Fin n →₀ ℕ) × Finset (Fin n →₀ ℕ)
  | 0 => (∅, {0})
  | d + 1 => improvedLgbStep n H (improvedLgbState n H d) (d + 1)

/-- `improvedLgbState n H 0 = (∅, {0})`. -/
@[simp]
theorem improvedLgbState_zero (n : ℕ) (H : PowerSeries ℤ) :
    improvedLgbState n H 0 = (∅, {0}) := by rfl

/-- Step equation for `improvedLgbState`. -/
theorem improvedLgbState_succ (n : ℕ) (H : PowerSeries ℤ) (d : ℕ) :
    improvedLgbState n H (d + 1) = improvedLgbStep n H (improvedLgbState n H d) (d + 1) := by rfl

/-- Repaired termination degree bound `D` for Algorithm 3 (`main.tex:471,488,834-838`):
`degreeOfRegularity` (`= deg(H) + 1`) when `n ≤ m`, and `macaulayBound d` when `n > m`. -/
noncomputable def improvedLgbBound (n : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  if hnm : n ≤ m then
    degreeOfRegularity (frobergSeries n d) (exists_frobergSeries_eq_zero_from_of_le hnm d)
  else
    macaulayBound d

/-- **Algorithm 3 (`LGB` improved)** (`main.tex:856-887`, with repaired `D = deg(H) + 1` for
`n ≤ m` and `\widetilde{B}_{d-1}` lookup): computes the minimal Gröbner basis leading monomials
directly up to `improvedLgbBound n d` without invoking `HPS`. -/
noncomputable def improvedLgb (n : ℕ) {m : ℕ} (d : Fin m → ℕ) : Finset (Fin n →₀ ℕ) :=
  (improvedLgbState n (frobergSeries n d) (improvedLgbBound n d)).1

/-- **Equivalence invariant of Algorithm 3**: for any proper weakly reverse-lexicographic monomial
ideal `J` (`0 ∉ monomialExponents J`, i.e., `J ≠ ⊤`) and every `d : ℕ`,
`improvedLgbState n (hilbertSeries J) d = (lgbUpTo J d, reducedB J d)`. -/
theorem improvedLgbState_eq {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J)
    (h0 : (0 : Fin n →₀ ℕ) ∉ monomialExponents J) (d : ℕ) :
    improvedLgbState n (hilbertSeries J) d = (lgbUpTo J d, reducedB J d) := by
  induction d with
  | zero =>
    rw [improvedLgbState_zero]
    have hL0 : lgbUpTo J 0 = ∅ := by
      ext a
      rw [mem_lgbUpTo]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro ha hdeg
      have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (Nat.eq_zero_of_le_zero hdeg)
      subst ha0
      exact h0 (mem_minGenerators_iff.1 ha).1
    have hB0 : reducedB J 0 = {0} := by
      ext a
      rw [mem_reducedB_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, _⟩; exact (Finsupp.degree_eq_zero_iff a).1 hd
      · rintro rfl; exact ⟨by simp, h0⟩
    rw [hL0, hB0]
  | succ d ih =>
    rw [improvedLgbState_succ, ih, improvedLgbStep]
    have hcand : improvedCandB n (lgbUpTo J d) (reducedB J d) =
        nonDivisibleMonomials n (lgbUpTo J d) (d + 1) := by
      rw [improvedCandB]
      split_ifs with hB hr
      · cases d with
        | zero =>
          exfalso
          have hrdeg : (maxDegRevLex (reducedB J 0) hB).degree = 0 :=
            (mem_reducedB_iff.1 (maxDegRevLex_mem (reducedB J 0) hB)).1
          have hr0 : maxDegRevLex (reducedB J 0) hB = 0 :=
            (Finsupp.degree_eq_zero_iff _).1 hrdeg
          rw [hr0, Finsupp.support_zero] at hr
          exact Finset.not_nonempty_empty hr
        | succ d' =>
          exact (tier4_eq hJ (Nat.succ_le_succ (Nat.zero_le d')) hB).symm
      · rw [reducedB_eq_nonDivisibleMonomials]
        exact (tier1_eq n (lgbUpTo J d) d).symm
      · symm
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rw [mem_nonDivisibleMonomials] at ha
        obtain ⟨b, hba, hbdeg⟩ := exists_le_degree_eq (Nat.le_succ d |>.trans_eq ha.1.symm)
        have hb_not : b ∉ reducedB J d := by
          rw [Finset.not_nonempty_iff_eq_empty.1 hB]
          exact Finset.notMem_empty b
        rw [mem_reducedB_iff, not_and_or, not_not] at hb_not
        have hbJ : b ∈ monomialExponents J := hb_not.resolve_left (not_not.2 hbdeg)
        obtain ⟨g, hgmin, hgb⟩ := exists_mem_minGenerators_le hbJ
        have hgdeg : g.degree ≤ d := hbdeg ▸ Finsupp.degree_mono hgb
        exact ha.2 g (mem_lgbUpTo.2 ⟨hgmin, hgdeg⟩) (hgb.trans hba)
    have hL_eq : lgbUpTo J d = lgbState n (hilbertSeries J) (d + 1) :=
      (lgbState_succ_eq_lgbUpTo hJ d).symm
    have hfst : lgbUpTo J d ∪
        topN (nonDivisibleMonomials n (lgbUpTo J d) (d + 1))
          ((nonDivisibleMonomials n (lgbUpTo J d) (d + 1)).card -
            (PowerSeries.coeff (d + 1) (hilbertSeries J)).toNat) =
        lgbUpTo J (d + 1) := by
      rw [hL_eq, ← lgbState_succ_eq]
      exact lgbState_succ_eq_lgbUpTo hJ (d + 1)
    have hsnd : nonDivisibleMonomials n (lgbUpTo J d) (d + 1) \
        topN (nonDivisibleMonomials n (lgbUpTo J d) (d + 1))
          ((nonDivisibleMonomials n (lgbUpTo J d) (d + 1)).card -
            (PowerSeries.coeff (d + 1) (hilbertSeries J)).toNat) =
        reducedB J (d + 1) := by
      rw [hL_eq]
      exact (reducedB_eq_sdiff_topN hJ (d + 1)).symm
    dsimp only
    rw [hcand]
    exact Prod.ext hfst hsnd

/-- **Correctness of Algorithm 3 (`improvedLgb`, ideal form)**: for any `n, m`, positive degrees
`d_1, …, d_m`, and weakly reverse-lexicographic monomial ideal `J ⊆ k[x_1, …, x_n]` with
`hilbertSeries J = frobergSeries n d`, `improvedLgb n d` equals `minGeneratorsFinset
(monomialExponents J)`. -/
theorem improvedLgb_correct_of_isWeaklyRevLex {k : Type*} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : IsWeaklyRevLex J) (hH : hilbertSeries J = frobergSeries n d) :
    improvedLgb n d = minGeneratorsFinset (monomialExponents J) := by
  have h0 : (0 : Fin n →₀ ℕ) ∉ monomialExponents J := by
    intro h0mem
    have htop : J = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : MvPolynomial.monomial (0 : Fin n →₀ ℕ) (1 : k) ∈ J :=
        (mem_monomialExponents_iff).1 h0mem
      simpa using h1
    have hc0 : (hilbertFunction J 0 : ℤ) = PowerSeries.coeff 0 (frobergSeries n d) := by
      rw [← coeff_hilbertSeries, hH]
    rw [htop, hilbertFunction_top, coeff_zero_frobergSeries n d hd] at hc0
    norm_num at hc0
  rw [improvedLgb, ← hH, improvedLgbState_eq hJ h0 (improvedLgbBound n d),
    ← lgbState_succ_eq_lgbUpTo hJ (improvedLgbBound n d), hH, improvedLgbBound]
  split_ifs with hnm
  · exact (lgbState_eq_minGenerators_of_le hnm d hJ hH).2
  · exact lgbState_eq_minGenerators_of_gt (Nat.le_of_not_le hnm) d hd hJ hH

/-- **Correctness of Algorithm 3 (`improvedLgb`, generic sequence form)**: assuming the
Moreno–Socías conjecture over an infinite field `k`, for every `n, m` and positive degrees
`d_1, …, d_m`, generically for `F : HomogSeq k n d` and every minimal `degRevLex` Gröbner basis
`G` of `⟨F⟩`, `improvedLgb n d` equals `leadingMonomials degRevLex G`. -/
theorem improvedLgb_correct_generic {k : Type*} [Field k] [Infinite k]
    (hMS : MorenoSociasConjecture k) (n m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
      ∀ G : Set (MvPolynomial (Fin n) k),
        IsMinimalGroebnerBasis (degRevLex (σ := Fin n)) G (seqIdeal F) →
          (improvedLgb n d : Set (Fin n →₀ ℕ)) =
            leadingMonomials (degRevLex (σ := Fin n)) G := by
  have hFrob := frobergConjecture_of_morenoSociasConjecture hMS
  refine (((morenoSociasConjecture_iff k).1 hMS n m d hd).and
    ((frobergConjecture_iff k).1 hFrob n m d hd)).mono fun F ⟨hWRL, hHilb⟩ G hG ↦ ?_
  set J := Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
    (seqIdeal F : Set (MvPolynomial (Fin n) k)))
  have hJ_hilb : hilbertSeries J = frobergSeries n d := by
    rw [← hHilb]
    ext t
    rw [coeff_hilbertSeries, coeff_hilbertSeries,
      hilbertFunction_span_leadingTerm (degRevLex (σ := Fin n)) (isHomogeneous_seqIdeal F) t]
  have hmain := improvedLgb_correct_of_isWeaklyRevLex d hd hWRL hJ_hilb
  rw [hmain, hG.leadingMonomials_eq_minGenerators]
  ext a
  simp [mem_minGeneratorsFinset, J]

end ImprovedLGB

section FormalizationNoteDisproofs

/-- **Formalization Note Disproof 1 (`main.tex:865`, Algorithm 3 line 3)**:
On the paper's own Section 3.1 Toy Example (`n = 3, m = 4, d = (2, 2, 3, 4)`), the Hilbert series
`H = 1 + 3z + 4z^2 + 3z^3` has polynomial degree `3` (so `degreeOfRegularity = 4 = deg(H) + 1`).
Running Algorithm 3 with the literal pseudocode bound `D = deg(H) = 3` omits all degree-4 minimal
generators (such as `x_3^4`), whereas the repaired bound `improvedLgbBound 3 toyDegrees = 4`
recovers the exact 7-element set `toyExpectedLG`. -/
theorem alg3_literal_bound_incomplete :
    PowerSeries.coeff 3 (frobergSeries 3 toyDegrees) ≠ 0 ∧
    (∀ t ≥ 4, PowerSeries.coeff t (frobergSeries 3 toyDegrees) = 0) ∧
    Finsupp.single (2 : Fin 3) 4 ∈ toyExpectedLG ∧
    Finsupp.single (2 : Fin 3) 4 ∉ (improvedLgbState 3 (frobergSeries 3 toyDegrees) 3).1 ∧
    (improvedLgbState 3 (frobergSeries 3 toyDegrees) 3).1 ≠ toyExpectedLG ∧
    improvedLgb 3 toyDegrees = toyExpectedLG := by
  have hcoeff : ∀ t, PowerSeries.coeff t (frobergSeries 3 toyDegrees) =
      if t = 0 then 1 else if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 3 else 0 := by
    intro t
    rw [toyExample_hilbertSeries]
    have h3 : (3 : PowerSeries ℤ) = PowerSeries.C 3 := by simp
    have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := by simp
    simp only [map_add, PowerSeries.coeff_one, h3, h4, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    split_ifs <;> omega
  have hstate3 : (improvedLgbState 3 (frobergSeries 3 toyDegrees) 3).1 =
      lgbUpTo (monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ))) 3 := by
    rw [← toyExpectedLG_hilbertSeries,
      improvedLgbState_eq toyExpectedLG_isWeaklyRevLex zero_notMem_toyExpectedLG 3]
  have hx34_not : Finsupp.single (2 : Fin 3) 4 ∉
      (improvedLgbState 3 (frobergSeries 3 toyDegrees) 3).1 := by
    rw [hstate3, mem_lgbUpTo]
    intro h
    have hdeg := h.2
    simp at hdeg
  have hne : (improvedLgbState 3 (frobergSeries 3 toyDegrees) 3).1 ≠ toyExpectedLG :=
    fun heq ↦ hx34_not (heq ▸ single_two_four_mem_toyExpectedLG)
  have hmin : minGeneratorsFinset
      (monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ)))) =
      toyExpectedLG := by
    ext a
    rw [mem_minGeneratorsFinset, minGenerators_monomialIdeal_of_antichain toyExpectedLG_antichain,
      Finset.mem_coe]
  have hrep : improvedLgb 3 toyDegrees = toyExpectedLG := by
    rw [improvedLgb_correct_of_isWeaklyRevLex toyDegrees toyDegrees_pos
      toyExpectedLG_isWeaklyRevLex toyExpectedLG_hilbertSeries, hmin]
  refine ⟨?_, ?_, single_two_four_mem_toyExpectedLG, hx34_not, hne, hrep⟩
  · rw [hcoeff 3]; decide
  · intro t ht; rw [hcoeff t]; split_ifs <;> omega

/-- The literal reversed equal-degree tie-breaker written at `main.tex:120`
(`x^α < x^β` when the rightmost differing entry satisfies `α_i < β_i`, reversing standard
grevlex `α_i > β_i`). -/
def reversedGrevlexLT {n : ℕ} (a b : Fin n →₀ ℕ) : Prop :=
  a.degree < b.degree ∨
    (a.degree = b.degree ∧ ∃ i : Fin n, (∀ j > i, a j = b j) ∧ a i < b i)

/-- **Formalization Note Disproof 2a (`main.tex:120` vs `main.tex:447`)**:
Under the literal reversed tie-breaker of `main.tex:120`, `x_1^2 < x_3^2`, contradicting standard
`degRevLex` (and the Toy Example at `main.tex:447`, where `x_1^2` is the largest degree-2
monomial). -/
theorem reversedGrevlex_disagrees_with_toyExample :
    reversedGrevlexLT (Finsupp.single (0 : Fin 3) 2) (Finsupp.single (2 : Fin 3) 2) ∧
    (degRevLex (σ := Fin 3)).toSyn (Finsupp.single (2 : Fin 3) 2) <
      (degRevLex (σ := Fin 3)).toSyn (Finsupp.single (0 : Fin 3) 2) := by
  constructor
  · refine Or.inr ⟨by simp, (2 : Fin 3), fun j hj ↦ by omega, by simp⟩
  · exact degRevLex_lt_of_last_lt (σ := Fin 3) (by simp) (fun j ↦ Fin.le_last j) (by simp)

/-- **Formalization Note Disproof 2b (`main.tex:120` breaks Theorem 5 / Tier 2)**:
For `L = {x_1^2, x_1 x_2}` in `k[x_1, x_2, x_3]` at degree `d = 3`, the set
`\widetilde{B}_2 = nonDivisibleMonomials 3 L 2` has `reversedGrevlexLT`-maximum `r = x_3^2`
whose smallest variable is `x_3` (`t = 2`). However, `x_2^3 ∈ B_3 = nonDivisibleMonomials 3 L 3`
does NOT belong to `tier2Candidates 2 \widetilde{B}_2` (whose elements are all divisible by `x_3`),
refuting Theorem 5 under the literal tie-breaker of `main.tex:120`. -/
theorem reversedGrevlex_tier2_false :
    let L : Finset (Fin 3 →₀ ℕ) := {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}
    let B2 := nonDivisibleMonomials 3 L 2
    let r : Fin 3 →₀ ℕ := Finsupp.single 2 2
    r ∈ B2 ∧
    (∀ b ∈ B2, b = r ∨ reversedGrevlexLT b r) ∧
    (∀ j : Fin 3, r j ≠ 0 → j = 2) ∧
    Finsupp.single (1 : Fin 3) 3 ∈ nonDivisibleMonomials 3 L 3 ∧
    Finsupp.single (1 : Fin 3) 3 ∉ tier2Candidates (2 : Fin 3) B2 := by
  dsimp only
  set L : Finset (Fin 3 →₀ ℕ) := {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}
  set B2 := nonDivisibleMonomials 3 L 2
  set r : Fin 3 →₀ ℕ := Finsupp.single 2 2
  have hr_mem : r ∈ B2 := by
    rw [mem_nonDivisibleMonomials]
    refine ⟨by simp [r], fun l hl hle ↦ ?_⟩
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · have := hle 0; simp [r] at this
    · have := hle 0; simp [r] at this
  have hr_max : ∀ b ∈ B2, b = r ∨ reversedGrevlexLT b r := by
    intro b hb
    have hbdeg : b.degree = 2 := (mem_nonDivisibleMonomials.1 hb).1
    have hsum : b 0 + b 1 + b 2 = 2 := by
      have h := degree_eq_sum_univ b
      rw [Fin.sum_univ_three] at h
      omega
    by_cases h2 : b 2 = 2
    · left
      ext i
      fin_cases i <;> simp [r] <;> omega
    · right
      refine Or.inr ⟨by simp [r, hbdeg], (2 : Fin 3), fun j hj ↦ by omega, ?_⟩
      simp only [r, Finsupp.single_eq_same]
      omega
  have hr_var : ∀ j : Fin 3, r j ≠ 0 → j = 2 := by
    intro j hj
    fin_cases j
    · simp [r] at hj
    · simp [r] at hj
    · rfl
  have hx23_mem : Finsupp.single (1 : Fin 3) 3 ∈ nonDivisibleMonomials 3 L 3 := by
    rw [mem_nonDivisibleMonomials]
    refine ⟨by simp, fun l hl hle ↦ ?_⟩
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · have := hle 0; simp at this
    · have := hle 0; simp at this
  have hx23_not : Finsupp.single (1 : Fin 3) 3 ∉ tier2Candidates (2 : Fin 3) B2 := by
    rw [mem_tier2Candidates]
    rintro ⟨i, hi, b, _, heq⟩
    have hi2 : i = 2 := by omega
    subst hi2
    have hval := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
    simp at hval
  exact ⟨hr_mem, hr_max, hr_var, hx23_mem, hx23_not⟩

end FormalizationNoteDisproofs

section NonVacuityWitnesses

/-- **Intended-Domain Joint Non-Vacuity Witness 1 (overdetermined `n = 3 ≤ m = 4`)**:
In `ℚ[x_1, x_2, x_3]`, the monomial ideal `I = monomialIdeal ℚ toyExpectedLG` (7 minimal
generators across degrees 2, 3, 4) is homogeneous with weakly reverse-lexicographic leading-term
ideal, Hilbert series `frobergSeries 3 ![2, 2, 3, 4]`, and minimal `degRevLex` Gröbner basis
`G = {monomial a 1 | a ∈ toyExpectedLG}`, and `improvedLgb` recovers `leadingMonomials degRevLex
G`. -/
theorem witness_overdetermined_toy :
    ∃ (I : Ideal (MvPolynomial (Fin 3) ℚ)) (G : Set (MvPolynomial (Fin 3) ℚ)),
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) ∧
      IsWeaklyRevLex
        (Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm '' (I : Set (MvPolynomial (Fin 3) ℚ)))) ∧
      hilbertSeries I = frobergSeries 3 toyDegrees ∧
      IsMinimalGroebnerBasis (degRevLex (σ := Fin 3)) G I ∧
      (improvedLgb 3 toyDegrees : Set (Fin 3 →₀ ℕ)) =
        leadingMonomials (degRevLex (σ := Fin 3)) G := by
  classical
  let I := monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ))
  let G : Set (MvPolynomial (Fin 3) ℚ) :=
    (fun a ↦ MvPolynomial.monomial a (1 : ℚ)) '' (toyExpectedLG : Set (Fin 3 →₀ ℕ))
  have hI_hom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) :=
    isHomogeneous_monomialIdeal _
  have hLT_eq : Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm ''
      (I : Set (MvPolynomial (Fin 3) ℚ))) = I := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨f, hfI, rfl⟩
      by_cases hf0 : f = 0
      · simp [hf0]
      · rw [MonomialOrder.leadingTerm]
        have hm := (isMonomialIdeal_monomialIdeal _).mem_iff_support_subset.1 hfI
          ((degRevLex (σ := Fin 3)).degree f) ((degRevLex (σ := Fin 3)).degree_mem_support hf0)
        have h1 := Ideal.mul_mem_left I
          (MvPolynomial.C ((degRevLex (σ := Fin 3)).leadingCoeff f))
          (mem_monomialExponents_iff.1 hm)
        simpa [MvPolynomial.C_mul_monomial] using h1
    · intro f hfI
      have hsupp := (isMonomialIdeal_monomialIdeal _).mem_iff_support_subset.1 hfI
      rw [f.as_sum]
      refine Submodule.sum_mem _ fun a ha ↦ ?_
      have haI : MvPolynomial.monomial a (f.coeff a) ∈ I := by
        have h1 : MvPolynomial.monomial a (1 : ℚ) ∈ I :=
          mem_monomialExponents_iff.1 (hsupp a ha)
        simpa [MvPolynomial.C_mul_monomial] using
          Ideal.mul_mem_left I (MvPolynomial.C (f.coeff a)) h1
      have hlt : (degRevLex (σ := Fin 3)).leadingTerm (MvPolynomial.monomial a (f.coeff a)) =
          MvPolynomial.monomial a (f.coeff a) := MonomialOrder.leadingTerm_monomial _ _
      exact hlt ▸ Ideal.subset_span ⟨_, haI, rfl⟩
  have hWRL : IsWeaklyRevLex
      (Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm ''
        (I : Set (MvPolynomial (Fin 3) ℚ)))) := by
    rw [hLT_eq]
    exact toyExpectedLG_isWeaklyRevLex
  have hG_sub : G ⊆ (I : Set (MvPolynomial (Fin 3) ℚ)) := by
    rintro _ ⟨a, ha, rfl⟩
    exact monomial_mem_monomialIdeal_iff.2 ⟨a, ha, le_rfl⟩
  have hLTG_eq : Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm '' G) = I := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [MonomialOrder.leadingTerm_monomial]
      exact monomial_mem_monomialIdeal_iff.2 ⟨a, ha, le_rfl⟩
    · change monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ)) ≤ _
      rw [monomialIdeal_le_iff]
      intro a ha
      have hlt : (degRevLex (σ := Fin 3)).leadingTerm (MvPolynomial.monomial a (1 : ℚ)) =
          MvPolynomial.monomial a (1 : ℚ) := MonomialOrder.leadingTerm_monomial _ _
      exact hlt ▸ Ideal.subset_span ⟨MvPolynomial.monomial a (1 : ℚ), ⟨a, ha, rfl⟩, rfl⟩
  have hGB : (degRevLex (σ := Fin 3)).IsGroebnerBasis G I := by
    rw [isGroebnerBasis_iff_forall_hilbertFunction_eq (degRevLex (σ := Fin 3)) hI_hom hG_sub]
    intro t
    rw [hLTG_eq]
  have hminGB : IsMinimalGroebnerBasis (degRevLex (σ := Fin 3)) G I := by
    refine ⟨hGB, ?_, ?_⟩
    · rintro _ ⟨a, _, rfl⟩
      simp
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hle
      dsimp only at hle
      simp only [MonomialOrder.degree_monomial, one_ne_zero, ↓reduceIte] at hle
      have hab : b = a := toyExpectedLG_antichain a ha b hb hle
      exact hne (by subst hab; rfl)
  have himp : (improvedLgb 3 toyDegrees : Set (Fin 3 →₀ ℕ)) =
      leadingMonomials (degRevLex (σ := Fin 3)) G := by
    rw [improvedLgb_correct_of_isWeaklyRevLex toyDegrees toyDegrees_pos toyExpectedLG_isWeaklyRevLex
      toyExpectedLG_hilbertSeries, hminGB.leadingMonomials_eq_minGenerators, hLT_eq]
    ext a
    simp [mem_minGeneratorsFinset, I]
  exact ⟨I, G, hI_hom, hWRL, toyExpectedLG_hilbertSeries, hminGB, himp⟩

private noncomputable def ciL : Finset (Fin 3 →₀ ℕ) :=
  { Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 3 }

private theorem ciL_mem_iff (a : Fin 3 →₀ ℕ) :
    a ∈ monomialExponents (monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ))) ↔
      2 ≤ a 0 ∨ (1 ≤ a 0 ∧ 1 ≤ a 1) ∨ 3 ≤ a 1 := by
  rw [mem_monomialExponents_monomialIdeal]
  simp only [Finset.mem_coe, ciL, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  have hle_iff : ∀ g : Fin 3 →₀ ℕ, g ≤ a ↔ g 0 ≤ a 0 ∧ g 1 ≤ a 1 ∧ g 2 ≤ a 2 := fun g ↦ by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  simp only [hle_iff, Finsupp.add_apply, Finsupp.single_apply]
  norm_num

private theorem ciL_antichain :
    ∀ a ∈ (ciL : Set (Fin 3 →₀ ℕ)), ∀ b ∈ (ciL : Set (Fin 3 →₀ ℕ)), b ≤ a → b = a := by
  intro a ha b hb hba
  have hle : b 0 ≤ a 0 ∧ b 1 ≤ a 1 ∧ b 2 ≤ a 2 := ⟨hba 0, hba 1, hba 2⟩
  by_contra hne
  have hne' : b 0 ≠ a 0 ∨ b 1 ≠ a 1 ∨ b 2 ≠ a 2 := by
    by_contra hall; push Not at hall; apply hne; ext i; fin_cases i <;> tauto
  simp only [Finset.mem_coe, ciL, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [Finsupp.add_apply] at hle hne'

private theorem ciJ_isWeaklyRevLex :
    IsWeaklyRevLex (monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ))) := by
  rw [isWeaklyRevLex_iff]
  refine ⟨isMonomialIdeal_monomialIdeal _, ?_⟩
  rw [minGenerators_monomialIdeal_of_antichain ciL_antichain]
  intro r hr s hdeg hlt
  rw [ciL_mem_iff]
  have hs_sum : s 0 + s 1 + s 2 = s.degree := by rw [degree_eq_sum_univ, Fin.sum_univ_three]
  have hr_sum : r 0 + r 1 + r 2 = r.degree := by rw [degree_eq_sum_univ, Fin.sum_univ_three]
  have hsum_eq : s 0 + s 1 + s 2 = r 0 + r 1 + r 2 := by omega
  have hcmp : s 2 < r 2 ∨ (s 2 = r 2 ∧ s 1 < r 1) := by
    have hnot : ¬ (r 2 < s 2) := fun h ↦
      not_lt.2 (degRevLex_lt_of_last_lt (σ := Fin 3) hdeg (fun j ↦ Fin.le_last j) h).le hlt
    by_cases h2 : s 2 < r 2
    · exact Or.inl h2
    · right
      have heq2 : s 2 = r 2 := by omega
      refine ⟨heq2, ?_⟩
      by_contra h1
      push Not at h1
      have h1' : r 1 < s 1 := by
        by_contra h1eq
        have heq1 : s 1 = r 1 := by omega
        have heq0 : s 0 = r 0 := by omega
        have hrs : s = r := by ext i; fin_cases i <;> assumption
        exact hlt.ne (congrArg _ hrs.symm)
      have hgt : (degRevLex (σ := Fin 3)).toSyn s < (degRevLex (σ := Fin 3)).toSyn r := by
        rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
        refine Or.inr ⟨by simpa using hdeg, (1 : Fin 3), fun j hj ↦ ?_, by simpa using h1'⟩
        have hj2 : j = 2 := by omega
        subst hj2; exact heq2
      exact lt_asymm hlt hgt
  simp only [Finset.mem_coe, ciL, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> simp [Finsupp.add_apply] at hcmp hsum_eq <;> omega

private theorem ci_coeff_froberg (t : ℕ) :
    PowerSeries.coeff t (frobergSeries 3 (![2, 2] : Fin 2 → ℕ)) =
      if t = 0 then 1 else if t = 1 then 3 else 4 := by
  have hd_pos : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> decide
  have hfrob : frobergSeries 3 (![2, 2] : Fin 2 → ℕ) =
      (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2) * invOneSubX := by
    rw [frobergSeries_eq_raw_of_le (by omega) ![2, 2] hd_pos,
      frobergRawSeries_eq_prod_geomSum_mul_invOneSubX (by omega) ![2, 2]]
    have hprod : (∏ i : Fin 2, ∑ j ∈ Finset.range ((![2, 2] : Fin 2 → ℕ) i),
        (PowerSeries.X : PowerSeries ℤ) ^ j) = (1 + PowerSeries.X) * (1 + PowerSeries.X) := by
      simp [Fin.prod_univ_two, Finset.sum_range_succ]
    rw [hprod]
    ring
  rw [hfrob]
  have hmul : (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2) * invOneSubX =
      invOneSubX + PowerSeries.C 2 * (PowerSeries.X * invOneSubX) +
        PowerSeries.X ^ 2 * invOneSubX := by
    have h2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := by simp
    rw [h2]; ring
  rw [hmul, map_add, map_add, PowerSeries.coeff_C_mul, coeff_invOneSubX]
  cases t with
  | zero => simp
  | succ t =>
    cases t with
    | zero => simp [PowerSeries.coeff_succ_X_mul, coeff_invOneSubX, PowerSeries.coeff_X_pow_mul']
    | succ t =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_invOneSubX, PowerSeries.coeff_X_pow_mul']
      simp [coeff_invOneSubX]

private theorem ciJ_hilbertSeries :
    hilbertSeries (monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ))) =
      frobergSeries 3 (![2, 2] : Fin 2 → ℕ) := by
  ext t
  rw [coeff_hilbertSeries, ci_coeff_froberg t,
    hilbertFunction_isMonomialIdeal_eq_ncard (isMonomialIdeal_monomialIdeal _) t]
  have hsum : ∀ a : Fin 3 →₀ ℕ, a.degree = a 0 + a 1 + a 2 := fun a ↦ by
    rw [degree_eq_sum_univ, Fin.sum_univ_three]
  cases t with
  | zero =>
    have hset : {a : Fin 3 →₀ ℕ | a.degree = 0 ∧
        a ∉ monomialExponents (monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ)))} = {0} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ciL_mem_iff, hsum]
      constructor
      · rintro ⟨h0, _⟩; ext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp
    rw [hset, Set.ncard_singleton]; simp
  | succ t =>
    cases t with
    | zero =>
      let S₁ : Finset (Fin 3 →₀ ℕ) :=
        {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1}
      have hset : {a : Fin 3 →₀ ℕ | a.degree = 1 ∧
          a ∉ monomialExponents (monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ)))} = (S₁ : Set _) := by
        ext a
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, S₁, Finset.mem_insert,
          Finset.mem_singleton, ciL_mem_iff, hsum]
        constructor
        · rintro ⟨h1, _⟩
          have : (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0) ∨ (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 0) ∨
              (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1) := by omega
          rcases this with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
          · left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; right; ext i; fin_cases i <;> simp [c0, c1, c2]
        · rintro (rfl | rfl | rfl) <;> simp
      rw [hset, Set.ncard_coe_finset]
      have hcard : S₁.card = 3 := by
        dsimp only [S₁]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; simp only [Finset.mem_singleton] at h
          have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;>
            (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this)
      rw [hcard]; simp
    | succ t =>
      let S : Finset (Fin 3 →₀ ℕ) :=
        { Finsupp.single 2 (t + 2),
          Finsupp.single 0 1 + Finsupp.single 2 (t + 1),
          Finsupp.single 1 1 + Finsupp.single 2 (t + 1),
          Finsupp.single 1 2 + Finsupp.single 2 t }
      have hset : {a : Fin 3 →₀ ℕ | a.degree = t + 2 ∧
          a ∉ monomialExponents (monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ)))} = (S : Set _) := by
        ext a
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_insert,
          Finset.mem_singleton, ciL_mem_iff, hsum]
        constructor
        · rintro ⟨hd, hnot⟩
          have : (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = t + 2) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = t + 1) ∨
              (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = t + 1) ∨ (a 0 = 0 ∧ a 1 = 2 ∧ a 2 = t) := by omega
          rcases this with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
          · left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; right; right; ext i; fin_cases i <;> simp [c0, c1, c2]
        · rintro (rfl | rfl | rfl | rfl) <;> simp <;> omega
      rw [hset, Set.ncard_coe_finset]
      have hcard : S.card = 4 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; simp only [Finset.mem_singleton] at h
          have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;>
            (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this)
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h <;>
            (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this)
      rw [hcard]; simp

private theorem ci_f1_degree :
    let f₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
    (degRevLex (σ := Fin 3)).degree f₁ = Finsupp.single 0 2 ∧
      (degRevLex (σ := Fin 3)).leadingCoeff f₁ = 1 := by
  classical
  dsimp only
  let f₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  have hf₁_eq : f₁ = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) +
      MvPolynomial.monomial (Finsupp.single 1 2) (-1 : ℚ) := by
    simp [f₁, MvPolynomial.X_pow_eq_monomial, sub_eq_add_neg]
  have hlt : (degRevLex (σ := Fin 3)).toSyn (Finsupp.single (1 : Fin 3) 2) <
      (degRevLex (σ := Fin 3)).toSyn (Finsupp.single (0 : Fin 3) 2) := by
    rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    refine Or.inr ⟨by simp, (1 : Fin 3), fun j hj ↦ ?_, by simp⟩
    have hj2 : j = 2 := by omega
    subst hj2; simp
  have hdeg_m1 : (degRevLex (σ := Fin 3)).degree
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2) (1 : ℚ)) = Finsupp.single 0 2 := by
    simp [MonomialOrder.degree_monomial]
  have hdeg_m2 : (degRevLex (σ := Fin 3)).degree
      (MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 2) (-1 : ℚ)) = Finsupp.single 1 2 := by
    simp [MonomialOrder.degree_monomial]
  have hdeg_lt : (degRevLex (σ := Fin 3)).toSyn
      ((degRevLex (σ := Fin 3)).degree
        (MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 2) (-1 : ℚ))) <
      (degRevLex (σ := Fin 3)).toSyn
        ((degRevLex (σ := Fin 3)).degree
          (MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2) (1 : ℚ))) := by
    rwa [hdeg_m1, hdeg_m2]
  change (degRevLex (σ := Fin 3)).degree f₁ = Finsupp.single 0 2 ∧
    (degRevLex (σ := Fin 3)).leadingCoeff f₁ = 1
  rw [hf₁_eq]
  exact ⟨by rw [MonomialOrder.degree_add_of_lt hdeg_lt, hdeg_m1],
    by rw [MonomialOrder.leadingCoeff_add_of_lt hdeg_lt, MonomialOrder.leadingCoeff_monomial]⟩

private theorem ci_hilbertFunction_f1 (s : ℕ) :
    hilbertFunction (Ideal.span ({MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 3) ℚ))) s =
      if s < 2 then (s + 2).choose 2 else 2 * s + 1 := by
  classical
  let f₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  have hf₁_hom : f₁.IsHomogeneous 2 := by
    have h1 : (MvPolynomial.X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 2
    have h2 : (MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 2
    exact h1.sub h2
  have hdeg_f₁ := ci_f1_degree
  dsimp only at hdeg_f₁
  have hchoose_diff : ∀ k, (k + 2).choose 2 - k.choose 2 = 2 * k + 1 := fun k ↦ by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    cases k with
    | zero => decide
    | succ k =>
      have h1 : k + 1 + 2 - 1 = k + 2 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      have : (k + 1 + 2) * (k + 2) = (k + 1) * k + 2 * (2 * (k + 1) + 1) := by ring
      omega
  have hbot : ∀ k, hilbertFunction (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)) k =
      (k + 2).choose 2 := fun k ↦ by
    rw [hilbertFunction_bot, Fintype.card_fin]
    have hsub : 3 + k - 1 = k + 2 := by omega
    rw [hsub, ← Nat.choose_symm (by omega : 2 ≤ k + 2), Nat.add_sub_cancel]
  have hlo : (if s < 2 then (s + 2).choose 2 else 2 * s + 1) ≤
      hilbertFunction (Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) ℚ))) s := by
    have hbot_hom : (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) := by
      rw [← monomialIdeal_empty ℚ]; exact isHomogeneous_monomialIdeal _
    have h1 := hilbertFunction_sup_singleton_bounds hbot_hom hf₁_hom s
    have hsp : (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)) ⊔ Ideal.span {f₁} = Ideal.span {f₁} :=
      bot_sup_eq _
    rw [hsp] at h1
    split_ifs with hs
    · rw [h1.1 hs, hbot s]
    · have hle := h1.2 (not_lt.1 hs)
      rw [hbot s, hbot (s - 2), Nat.sub_add_cancel (not_lt.1 hs)] at hle
      have hd := hchoose_diff s
      omega
  have hup : hilbertFunction (Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) ℚ))) s ≤
      if s < 2 then (s + 2).choose 2 else 2 * s + 1 := by
    have hf1_span_hom : (Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) ℚ))).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨2, hf₁_hom⟩)
    have hle := hilbertFunction_le_span_leadingTerm (degRevLex (σ := Fin 3))
      hf1_span_hom (G := {f₁}) (Set.singleton_subset_iff.2 (Ideal.subset_span rfl)) s
    have hlt1 : Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm '' ({f₁} : Set _)) =
        monomialIdeal ℚ ({Finsupp.single (0 : Fin 3) 2} : Set (Fin 3 →₀ ℕ)) := by
      rw [Set.image_singleton, MonomialOrder.leadingTerm, hdeg_f₁.1, hdeg_f₁.2,
        monomialIdeal_singleton]
    rw [hlt1] at hle
    refine hle.trans_eq ?_
    have hfin : ({Finsupp.single (0 : Fin 3) 2} : Set (Fin 3 →₀ ℕ)) =
        (({Finsupp.single (0 : Fin 3) 2} : Finset (Fin 3 →₀ ℕ)) : Set _) := by simp
    rw [hfin, hilbertFunction_monomialIdeal_finset_eq_card]
    set P : Finset (Fin 3 →₀ ℕ) := (monomialsOfDegree (Fin 3) s).filter
      fun a ↦ ∀ g ∈ ({Finsupp.single (0 : Fin 3) 2} : Finset _), ¬ g ≤ a
    trans P.card
    · congr 1; ext a; simp [P]
    have hpart : (monomialsOfDegree (Fin 3) s).card = P.card +
        ((monomialsOfDegree (Fin 3) s).filter fun a ↦
          ¬ ∀ g ∈ ({Finsupp.single (0 : Fin 3) 2} : Finset _), ¬ g ≤ a).card :=
      (Finset.card_filter_add_card_filter_not
        (s := monomialsOfDegree (Fin 3) s)
        (p := fun a ↦ ∀ g ∈ ({Finsupp.single (0 : Fin 3) 2} : Finset _), ¬ g ≤ a)).symm
    rw [card_monomialsOfDegree, Fintype.card_fin] at hpart
    have hch : (3 + s - 1).choose s = (s + 2).choose 2 := by
      have : 3 + s - 1 = s + 2 := by omega
      rw [this, ← Nat.choose_symm (by omega : 2 ≤ s + 2), Nat.add_sub_cancel]
    rw [hch] at hpart
    split_ifs with hs
    · have hempty : ((monomialsOfDegree (Fin 3) s).filter fun a ↦
          ¬ ∀ g ∈ ({Finsupp.single (0 : Fin 3) 2} : Finset _), ¬ g ≤ a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, mem_monomialsOfDegree, Finset.mem_singleton,
          forall_eq, not_not] at ha
        have hle0 := ha.2 0
        have hsum := degree_eq_sum_univ a
        rw [Fin.sum_univ_three] at hsum
        simp at hle0; omega
      rw [hempty, Finset.card_empty, add_zero] at hpart
      exact hpart.symm
    · have hbij : ((monomialsOfDegree (Fin 3) s).filter fun a ↦
          ¬ ∀ g ∈ ({Finsupp.single (0 : Fin 3) 2} : Finset _), ¬ g ≤ a) =
          (monomialsOfDegree (Fin 3) (s - 2)).image
            (fun b ↦ b + Finsupp.single (0 : Fin 3) 2) := by
        ext a
        simp only [Finset.mem_filter, mem_monomialsOfDegree, Finset.mem_singleton,
          forall_eq, not_not, Finset.mem_image]
        constructor
        · rintro ⟨hadeg, hle0⟩
          let b := a - Finsupp.single 0 2
          have hb_add : b + Finsupp.single 0 2 = a := by
            ext j
            simp only [b, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hj
            · subst hj; have := hle0 0; simp at this; omega
            · simp
          refine ⟨b, ?_, hb_add⟩
          have h1' := congrArg Finsupp.degree hb_add
          rw [map_add, hadeg, Finsupp.degree_single] at h1'
          omega
        · rintro ⟨b, hbdeg, rfl⟩
          exact ⟨by rw [map_add, hbdeg, Finsupp.degree_single]; omega, le_add_left le_rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h),
        card_monomialsOfDegree, Fintype.card_fin] at hpart
      have hch2 : (3 + (s - 2) - 1).choose (s - 2) = s.choose 2 := by
        have hsub : 3 + (s - 2) - 1 = s := by omega
        rw [hsub, ← Nat.choose_symm (by omega : 2 ≤ s)]
      rw [hch2] at hpart
      have hd := hchoose_diff s
      omega
  exact le_antisymm hup hlo

/-- **Intended-Domain Joint Non-Vacuity Witness 2 (underdetermined `n = 3 > m = 2`, non-monomial
complete intersection)**:
In `ℚ[x_1, x_2, x_3]`, the non-monomial homogeneous sequence `F = (x_1^2 - x_2^2, x_1 x_2)` of
degrees `d = (2, 2)` generates a homogeneous ideal `I = ⟨F⟩` whose `degRevLex` minimal Gröbner
basis is `G = {x_1^2 - x_2^2, x_1 x_2, x_2^3}`, with weakly reverse-lexicographic leading-term
ideal `⟨x_1^2, x_1 x_2, x_2^3⟩` and Fröberg Hilbert series `frobergSeries 3 ![2, 2]`. `improvedLgb`
recovers `{x_1^2, x_1 x_2, x_2^3}`, attaining the Macaulay bound `3` tightly. -/
theorem witness_underdetermined_ci :
    let d : Fin 2 → ℕ := ![2, 2]
    ∃ (F : HomogSeq ℚ 3 d) (G : Set (MvPolynomial (Fin 3) ℚ)),
      IsWeaklyRevLex
        (Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm ''
          (seqIdeal F : Set (MvPolynomial (Fin 3) ℚ)))) ∧
      hilbertSeries (seqIdeal F) = frobergSeries 3 d ∧
      IsMinimalGroebnerBasis (degRevLex (σ := Fin 3)) G (seqIdeal F) ∧
      (improvedLgb 3 d : Set (Fin 3 →₀ ℕ)) = leadingMonomials (degRevLex (σ := Fin 3)) G ∧
      (∃ a ∈ leadingMonomials (degRevLex (σ := Fin 3)) G, a.degree = macaulayBound d) := by
  classical
  dsimp only
  let d : Fin 2 → ℕ := ![2, 2]
  let f₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  let f₂ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
  let f₃ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1 ^ 3
  have hf₁_hom : f₁.IsHomogeneous 2 := by
    have h1 : (MvPolynomial.X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 2
    have h2 : (MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 2
    exact h1.sub h2
  have hf₂_hom : f₂.IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))
  let F : HomogSeq ℚ 3 d := fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨f₁, hf₁_hom⟩
    | ⟨1, _⟩ => ⟨f₂, hf₂_hom⟩
  let G : Set (MvPolynomial (Fin 3) ℚ) := {f₁, f₂, f₃}
  let J := monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ))
  have hdeg_f₁ := ci_f1_degree
  dsimp only at hdeg_f₁
  have hdeg_f₂ : (degRevLex (σ := Fin 3)).degree f₂ =
      Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      (degRevLex (σ := Fin 3)).leadingCoeff f₂ = 1 := by
    have hf₂_eq : f₂ = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
      simp [f₂, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hf₂_eq]
    exact ⟨by simp [MonomialOrder.degree_monomial], MonomialOrder.leadingCoeff_monomial _⟩
  have hdeg_f₃ : (degRevLex (σ := Fin 3)).degree f₃ = Finsupp.single 1 3 ∧
      (degRevLex (σ := Fin 3)).leadingCoeff f₃ = 1 := by
    have hf₃_eq : f₃ = MvPolynomial.monomial (Finsupp.single 1 3) (1 : ℚ) := by
      simp [f₃, MvPolynomial.X_pow_eq_monomial]
    rw [hf₃_eq]
    exact ⟨by simp [MonomialOrder.degree_monomial], MonomialOrder.leadingCoeff_monomial _⟩
  have hG_sub : G ⊆ (seqIdeal F : Set (MvPolynomial (Fin 3) ℚ)) := by
    rintro p (rfl | rfl | rfl)
    · exact mem_seqIdeal F 0
    · exact mem_seqIdeal F 1
    · have hf3_eq : f₃ = (-MvPolynomial.X 1) * f₁ + MvPolynomial.X 0 * f₂ := by
        simp only [f₁, f₂, f₃]; ring
      rw [hf3_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_seqIdeal F 0))
        (Ideal.mul_mem_left _ _ (mem_seqIdeal F 1))
  have hLTG_eq : Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm '' G) = J := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨p, rfl | rfl | rfl, rfl⟩
      · rw [MonomialOrder.leadingTerm, hdeg_f₁.1, hdeg_f₁.2]
        exact monomial_mem_monomialIdeal_iff.2 ⟨_, by simp [ciL], le_rfl⟩
      · rw [MonomialOrder.leadingTerm, hdeg_f₂.1, hdeg_f₂.2]
        exact monomial_mem_monomialIdeal_iff.2 ⟨_, by simp [ciL], le_rfl⟩
      · rw [MonomialOrder.leadingTerm, hdeg_f₃.1, hdeg_f₃.2]
        exact monomial_mem_monomialIdeal_iff.2 ⟨_, by simp [ciL], le_rfl⟩
    · change monomialIdeal ℚ (ciL : Set (Fin 3 →₀ ℕ)) ≤ _
      rw [monomialIdeal_le_iff]
      intro a ha
      simp only [Finset.mem_coe, ciL, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · have hlt : (degRevLex (σ := Fin 3)).leadingTerm f₁ =
            MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
          rw [MonomialOrder.leadingTerm, hdeg_f₁.1, hdeg_f₁.2]
        exact hlt ▸ Ideal.subset_span ⟨f₁, Or.inl rfl, rfl⟩
      · have hlt : (degRevLex (σ := Fin 3)).leadingTerm f₂ =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
          rw [MonomialOrder.leadingTerm, hdeg_f₂.1, hdeg_f₂.2]
        exact hlt ▸ Ideal.subset_span ⟨f₂, Or.inr (Or.inl rfl), rfl⟩
      · have hlt : (degRevLex (σ := Fin 3)).leadingTerm f₃ =
            MvPolynomial.monomial (Finsupp.single 1 3) (1 : ℚ) := by
          rw [MonomialOrder.leadingTerm, hdeg_f₃.1, hdeg_f₃.2]
        exact hlt ▸ Ideal.subset_span ⟨f₃, Or.inr (Or.inr rfl), rfl⟩
  have hlower : ∀ t, hilbertFunction J t ≤ hilbertFunction (seqIdeal F) t := by
    intro t
    have hF_split : seqIdeal F = Ideal.span {f₁} ⊔ Ideal.span {f₂} := by
      rw [seqIdeal_eq_span, ← Ideal.span_union]
      congr 1
      ext p
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [F]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hJ_val : hilbertFunction J t = if t = 0 then 1 else if t = 1 then 3 else 4 := by
      have hc : (hilbertFunction J t : ℤ) = PowerSeries.coeff t (frobergSeries 3 d) := by
        rw [← coeff_hilbertSeries, ciJ_hilbertSeries]
      rw [ci_coeff_froberg t] at hc
      split_ifs at hc ⊢ <;> omega
    have hf1_span_hom : (Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) ℚ))).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨2, hf₁_hom⟩)
    have h2 := hilbertFunction_sup_singleton_bounds hf1_span_hom hf₂_hom t
    rw [hF_split, hJ_val]
    by_cases ht0 : t = 0
    · subst ht0
      rw [h2.1 (by decide), ci_hilbertFunction_f1 0]
      decide
    · by_cases ht1 : t = 1
      · subst ht1
        rw [h2.1 (by decide), ci_hilbertFunction_f1 1]
        decide
      · have ht2 : 2 ≤ t := by omega
        have h := h2.2 ht2
        rw [ci_hilbertFunction_f1 t, ci_hilbertFunction_f1 (t - 2)] at h
        by_cases ht4 : t - 2 < 2
        · rcases (by omega : t = 2 ∨ t = 3) with rfl | rfl <;> (simp at h ⊢; omega)
        · simp [ht0, ht1, show ¬ t < 2 by omega, ht4] at h ⊢
          omega
  have hGB : (degRevLex (σ := Fin 3)).IsGroebnerBasis G (seqIdeal F) := by
    rw [isGroebnerBasis_iff_forall_hilbertFunction_eq (degRevLex (σ := Fin 3))
      (isHomogeneous_seqIdeal F) hG_sub]
    intro t
    rw [hLTG_eq]
    have hup := hilbertFunction_le_span_leadingTerm (degRevLex (σ := Fin 3))
      (isHomogeneous_seqIdeal F) hG_sub t
    rw [hLTG_eq] at hup
    exact le_antisymm hup (hlower t)
  have hLT_eq : Ideal.span ((degRevLex (σ := Fin 3)).leadingTerm ''
      (seqIdeal F : Set (MvPolynomial (Fin 3) ℚ))) = J := by
    rw [hGB.span_leadingTerm_image, hLTG_eq]
  have hF_hilb : hilbertSeries (seqIdeal F) = frobergSeries 3 d := by
    rw [← ciJ_hilbertSeries]
    ext t
    rw [coeff_hilbertSeries, coeff_hilbertSeries,
      ← hilbertFunction_span_leadingTerm (degRevLex (σ := Fin 3)) (isHomogeneous_seqIdeal F) t,
      hLT_eq]
  have hminGB : IsMinimalGroebnerBasis (degRevLex (σ := Fin 3)) G (seqIdeal F) := by
    refine ⟨hGB, ?_, ?_⟩
    · rintro p (rfl | rfl | rfl)
      · exact hdeg_f₁.2
      · exact hdeg_f₂.2
      · exact hdeg_f₃.2
    · intro p hp q hq hne hle
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact hne rfl
      · rw [hdeg_f₁.1, hdeg_f₂.1] at hle; have := hle 1; simp at this
      · rw [hdeg_f₁.1, hdeg_f₃.1] at hle; have := hle 1; simp at this
      · rw [hdeg_f₂.1, hdeg_f₁.1] at hle; have := hle 0; simp at this
      · exact hne rfl
      · rw [hdeg_f₂.1, hdeg_f₃.1] at hle; have := hle 1; simp at this
      · rw [hdeg_f₃.1, hdeg_f₁.1] at hle; have := hle 0; simp at this
      · rw [hdeg_f₃.1, hdeg_f₂.1] at hle; have := hle 0; simp at this
      · exact hne rfl
  have hd_pos : ∀ i, 0 < d i := by intro i; fin_cases i <;> decide
  have himp : (improvedLgb 3 d : Set (Fin 3 →₀ ℕ)) =
      leadingMonomials (degRevLex (σ := Fin 3)) G := by
    rw [improvedLgb_correct_of_isWeaklyRevLex d hd_pos ciJ_isWeaklyRevLex ciJ_hilbertSeries,
      hminGB.leadingMonomials_eq_minGenerators, hLT_eq]
    ext a
    simp [mem_minGeneratorsFinset, J]
  refine ⟨F, G, hLT_eq ▸ ciJ_isWeaklyRevLex, hF_hilb, hminGB, himp, ?_⟩
  refine ⟨Finsupp.single 1 3, ?_, ?_⟩
  · rw [mem_leadingMonomials_iff]
    refine ⟨f₃, Or.inr (Or.inr rfl), ?_, hdeg_f₃.1⟩
    intro hf30
    have := hdeg_f₃.2
    rw [hf30, MonomialOrder.leadingCoeff_zero] at this
    exact zero_ne_one this
  · have hd_eq : (![2, 2] : Fin 2 → ℕ) = fun _ : Fin 2 ↦ 2 := by ext i; fin_cases i <;> rfl
    rw [Finsupp.degree_single, hd_eq, macaulayBound_const]

end NonVacuityWitnesses

end Papers.arxiv_2505_10246
