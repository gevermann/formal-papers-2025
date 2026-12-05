module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2507_17694.GrlexMonomials
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Total and Graded-Lexicographic Degrees of Bivariate Polynomials

Formalization under standard Lean axioms of total degree, graded-lexicographic scalar positions
$\mathrm{grlex\text{-}pos}(P) \in \mathbb{N}_0$, and graded-lexicographic degree pairs
$\mathrm{grlex\text{-}deg}(P) \in s$ for bivariate real polynomials $P \in \mathbb{R}[x_1, x_2]$,
including the predecessor dichotomy along $s$, componentwise additivity of
$\mathrm{grlex\text{-}deg}$ on nonzero products versus non-additivity of
$\mathrm{grlex\text{-}pos}$, finite grlex basis expansions, and ceiling-index equivalences for
step-line block indices.

## Main declarations

- **Bivariate exponents and total degree**: `bivMonomialExp`, `totalDegree_eq_sup_add`,
  `totalDegree_bivMonomial`.
- **Graded-lexicographic position and degree**: `monomialGrlexPair`, `monomialGrlexPos`,
  `bivGrlexPosBot`, `bivGrlexPos`, `bivGrlexDeg`, `bivGrlexPos_bivMonomial`,
  `bivGrlexDeg_bivMonomial`, `grlexEquiv_symm_pred`, `bivGrlexDeg_mul`, `bivGrlexPos_not_add`.
- **Grlex basis expansion and ceiling index bounds**: `grlexMonomialExp`,
  `eq_sum_range_of_forall_monomialGrlexPos_le`, `mul_add_le_iff_int_le_ceil_sub_one`,
  `mul_add_lt_iff_int_le_ceil_sub_one`, `ceil_sub_one_eq_of_mul_add`.

## Source correspondence

- Section 3 (`arXiv:2507.17694v2`, lines 707–716): Definition 3.6 (`\tdeg`), Definition 3.7
  (`\ldeg`, `\lpos`), and Remark 3.8 (additivity of `\ldeg` on products vs. non-additivity of
  `\lpos`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_17694

/-! ### 1. Bivariate Monomial Exponents and Total Degree -/

/-- Bivariate exponent vector $(i, j) \in (\mathrm{Fin}\, 2 \to_0 \mathbb{N})$ of $x_1^i x_2^j$. -/
noncomputable def bivMonomialExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- Definitional unfolding of `bivMonomialExp`. -/
theorem bivMonomialExp_def (i j : ℕ) :
    bivMonomialExp i j = Finsupp.single 0 i + Finsupp.single 1 j := by rfl

@[simp, grind =] theorem bivMonomialExp_zero (i j : ℕ) : bivMonomialExp i j 0 = i := by
  simp [bivMonomialExp_def]

@[simp, grind =] theorem bivMonomialExp_one (i j : ℕ) : bivMonomialExp i j 1 = j := by
  simp [bivMonomialExp_def]

/-- Every exponent `m : Fin 2 →₀ ℕ` decomposes as `bivMonomialExp (m 0) (m 1)`. -/
theorem eq_bivMonomialExp (m : Fin 2 →₀ ℕ) : m = bivMonomialExp (m 0) (m 1) := by
  ext k; fin_cases k <;> simp

/-- Representation of $c \, x_1^i x_2^j$ as `MvPolynomial.monomial (bivMonomialExp i j) c`. -/
theorem C_mul_X_pow_mul_X_pow (c : ℝ) (i j : ℕ) :
    MvPolynomial.C c * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) =
      MvPolynomial.monomial (bivMonomialExp i j) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, ← bivMonomialExp_def, MvPolynomial.C_mul_monomial,
    mul_one]

/-- Representation of $x_1^i x_2^j$ as `MvPolynomial.monomial (bivMonomialExp i j) 1`. -/
theorem monomial_bivMonomialExp_one (i j : ℕ) :
    (MvPolynomial.monomial (bivMonomialExp i j) 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  simpa using (C_mul_X_pow_mul_X_pow 1 i j).symm

private lemma finsupp_sum_fin_two (m : Fin 2 →₀ ℕ) : (m.sum fun _ e ↦ e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

/-- Characterization of `MvPolynomial.totalDegree` on bivariate polynomials as the maximum exponent
sum `m 0 + m 1` over `P.support`. -/
theorem totalDegree_eq_sup_add (P : MvPolynomial (Fin 2) ℝ) :
    P.totalDegree = P.support.sup fun m ↦ m 0 + m 1 := by
  rw [MvPolynomial.totalDegree]
  exact Finset.sup_congr rfl fun m _ ↦ finsupp_sum_fin_two m

/-- Total degree of the monomial $x_1^{n - l} x_2^l$ equals $n$ for $l \le n$. -/
theorem totalDegree_bivMonomial {n l : ℕ} (hl : l ≤ n) :
    (MvPolynomial.X 0 ^ (n - l) * MvPolynomial.X 1 ^ l : MvPolynomial (Fin 2) ℝ).totalDegree =
      n := by
  rw [← monomial_bivMonomialExp_one, MvPolynomial.totalDegree_monomial _ one_ne_zero,
    finsupp_sum_fin_two, bivMonomialExp_zero, bivMonomialExp_one, Nat.sub_add_cancel hl]

/-! ### 2. Graded-Lexicographic Position, Degree, and Product Additivity -/

/-- Graded-lexicographic pair $(m_0 + m_1, m_1) \in s$ of a bivariate exponent `m`. -/
def monomialGrlexPair (m : Fin 2 →₀ ℕ) : GrlexPair :=
  ⟨(m 0 + m 1, m 1), Nat.le_add_left _ _⟩

/-- Definitional unfolding of `monomialGrlexPair`. -/
theorem monomialGrlexPair_def (m : Fin 2 →₀ ℕ) :
    monomialGrlexPair m = ⟨(m 0 + m 1, m 1), Nat.le_add_left _ _⟩ := by rfl

@[simp, grind =] theorem monomialGrlexPair_fst (m : Fin 2 →₀ ℕ) :
    (monomialGrlexPair m).1.1 = m 0 + m 1 := by rfl

@[simp, grind =] theorem monomialGrlexPair_snd (m : Fin 2 →₀ ℕ) :
    (monomialGrlexPair m).1.2 = m 1 := by rfl

/-- Graded-lexicographic scalar position $\mathrm{triNum}(m_0 + m_1) + m_1 \in \mathbb{N}_0$ of a
bivariate exponent `m`. -/
noncomputable def monomialGrlexPos (m : Fin 2 →₀ ℕ) : ℕ :=
  grlexEquiv (monomialGrlexPair m)

/-- Definitional unfolding of `monomialGrlexPos`. -/
theorem monomialGrlexPos_def (m : Fin 2 →₀ ℕ) :
    monomialGrlexPos m = grlexEquiv (monomialGrlexPair m) := by rfl

@[simp, grind =] theorem monomialGrlexPos_apply (m : Fin 2 →₀ ℕ) :
    monomialGrlexPos m = triNum (m 0 + m 1) + m 1 := by
  rw [monomialGrlexPos_def, grlexEquiv_apply, monomialGrlexPair_fst, monomialGrlexPair_snd]

/-- Injectivity of `monomialGrlexPair`. -/
theorem monomialGrlexPair_injective : Function.Injective monomialGrlexPair := by
  intro m₁ m₂ h
  have h1 : m₁ 0 + m₁ 1 = m₂ 0 + m₂ 1 := congr_arg (fun p : GrlexPair ↦ p.1.1) h
  have h2 : m₁ 1 = m₂ 1 := congr_arg (fun p : GrlexPair ↦ p.1.2) h
  rw [eq_bivMonomialExp m₁, eq_bivMonomialExp m₂, h2, show m₁ 0 = m₂ 0 by omega]

/-- Injectivity of `monomialGrlexPos`. -/
theorem monomialGrlexPos_injective : Function.Injective monomialGrlexPos :=
  grlexEquiv.injective.comp monomialGrlexPair_injective

/-- With-bot graded-lexicographic position of a bivariate polynomial (`⊥` on `0`). -/
noncomputable def bivGrlexPosBot (P : MvPolynomial (Fin 2) ℝ) : WithBot ℕ :=
  P.support.sup fun m ↦ (monomialGrlexPos m : WithBot ℕ)

/-- Definitional unfolding of `bivGrlexPosBot`. -/
theorem bivGrlexPosBot_def (P : MvPolynomial (Fin 2) ℝ) :
    bivGrlexPosBot P = P.support.sup fun m ↦ (monomialGrlexPos m : WithBot ℕ) := by rfl

@[simp, grind =] theorem bivGrlexPosBot_zero : bivGrlexPosBot 0 = ⊥ := by
  simp [bivGrlexPosBot_def]

@[simp, grind =] theorem bivGrlexPosBot_eq_bot_iff {P : MvPolynomial (Fin 2) ℝ} :
    bivGrlexPosBot P = ⊥ ↔ P = 0 := by
  rw [bivGrlexPosBot_def, Finset.sup_eq_bot_iff]
  refine ⟨fun h ↦ MvPolynomial.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr
    fun m hm ↦ WithBot.coe_ne_bot (h m hm)), fun h ↦ by simp [h]⟩

/-- Graded-lexicographic scalar position $\mathrm{grlex\text{-}pos}(P) \in \mathbb{N}_0$ of a
bivariate polynomial (`0` on constant/zero polynomials). -/
noncomputable def bivGrlexPos (P : MvPolynomial (Fin 2) ℝ) : ℕ :=
  P.support.sup monomialGrlexPos

/-- Definitional unfolding of `bivGrlexPos`. -/
theorem bivGrlexPos_def (P : MvPolynomial (Fin 2) ℝ) :
    bivGrlexPos P = P.support.sup monomialGrlexPos := by rfl

@[simp, grind =] theorem bivGrlexPos_zero : bivGrlexPos 0 = 0 := by
  simp [bivGrlexPos_def]

/-- Agreement between `bivGrlexPosBot` and `bivGrlexPos` on nonzero polynomials. -/
theorem bivGrlexPosBot_eq_coe_of_ne_zero {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) :
    bivGrlexPosBot P = (bivGrlexPos P : WithBot ℕ) := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup P.support hne monomialGrlexPos
  rw [bivGrlexPosBot_def, bivGrlexPos_def]
  refine le_antisymm
    (Finset.sup_le fun m hm ↦ WithBot.coe_le_coe.mpr (Finset.le_sup (f := monomialGrlexPos) hm)) ?_
  rw [hsup]
  exact Finset.le_sup (f := fun m ↦ (monomialGrlexPos m : WithBot ℕ)) hm₀

/-- Graded-lexicographic degree pair $\mathrm{grlex\text{-}deg}(P) \in s$ corresponding to
`bivGrlexPos P` via `grlexEquiv.symm`. -/
noncomputable def bivGrlexDeg (P : MvPolynomial (Fin 2) ℝ) : GrlexPair :=
  grlexEquiv.symm (bivGrlexPos P)

/-- Definitional unfolding of `bivGrlexDeg`. -/
theorem bivGrlexDeg_def (P : MvPolynomial (Fin 2) ℝ) :
    bivGrlexDeg P = grlexEquiv.symm (bivGrlexPos P) := by rfl

@[grind =] theorem grlexEquiv_bivGrlexDeg (P : MvPolynomial (Fin 2) ℝ) :
    grlexEquiv (bivGrlexDeg P) = bivGrlexPos P :=
  grlexEquiv.apply_symm_apply _

/-- Bijective relation `GrlexRel (bivGrlexPos P) (bivGrlexDeg P).1.1 (bivGrlexDeg P).1.2`. -/
theorem grlexRel_bivGrlexPos_bivGrlexDeg (P : MvPolynomial (Fin 2) ℝ) :
    GrlexRel (bivGrlexPos P) (bivGrlexDeg P).1.1 (bivGrlexDeg P).1.2 :=
  (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl

/-- Graded-lexicographic position of $x_1^{n - l} x_2^l$ for $l \le n$. -/
theorem bivGrlexPos_bivMonomial {n l : ℕ} (hl : l ≤ n) :
    bivGrlexPos (MvPolynomial.X 0 ^ (n - l) * MvPolynomial.X 1 ^ l) = triNum n + l := by
  rw [← monomial_bivMonomialExp_one, bivGrlexPos_def,
    MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
    Finset.sup_singleton, monomialGrlexPos_apply, bivMonomialExp_zero, bivMonomialExp_one,
    Nat.sub_add_cancel hl]

/-- Graded-lexicographic degree of $x_1^{n - l} x_2^l$ equals $(n, l)$ for $l \le n$. -/
theorem bivGrlexDeg_bivMonomial {n l : ℕ} (hl : l ≤ n) :
    bivGrlexDeg (MvPolynomial.X 0 ^ (n - l) * MvPolynomial.X 1 ^ l) = ⟨(n, l), hl⟩ := by
  rw [bivGrlexDeg_def, bivGrlexPos_bivMonomial hl, ← grlexEquiv_apply ⟨(n, l), hl⟩]
  exact grlexEquiv.symm_apply_apply ⟨(n, l), hl⟩

/-- **Predecessor dichotomy for graded-lexicographic degree**: for $N \sim (n, l)$ with $N \ge 1$,
the preceding position $N - 1$ corresponds to $(n - 1, n - 1)$ when $l = 0$ and to $(n, l - 1)$
when $l \ne 0$. -/
theorem grlexEquiv_symm_pred {N n l : ℕ} (hN : GrlexRel N n l) (hN1 : 1 ≤ N) :
    (grlexEquiv.symm (N - 1)).1 = if l = 0 then (n - 1, n - 1) else (n, l - 1) := by
  rcases hN with ⟨hln, rfl⟩
  split_ifs with hl
  · subst hl
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; simp at hN1
    exact (grlexRel_iff_grlexEquiv_symm _ _ _).mp
      ⟨le_rfl, by rw [Nat.add_zero, triNum_eq_triNum_pred_add hn1]; omega⟩
  · exact (grlexRel_iff_grlexEquiv_symm _ _ _).mp ⟨by omega, by omega⟩

/-- Predecessor graded-lexicographic pair when $l \ne 0$. -/
theorem grlexEquiv_symm_pred_of_ne_zero {N n l : ℕ} (hN : GrlexRel N n l) (hl : l ≠ 0) :
    (grlexEquiv.symm (N - 1)).1 = (n, l - 1) := by
  have hN1 : 1 ≤ N := by have := hN.2; omega
  rw [grlexEquiv_symm_pred hN hN1, ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- Predecessor graded-lexicographic pair when $l = 0$ and $N \ge 1$. -/
theorem grlexEquiv_symm_pred_of_eq_zero {N n : ℕ} (hN : GrlexRel N n 0) (hN1 : 1 ≤ N) :
    (grlexEquiv.symm (N - 1)).1 = (n - 1, n - 1) := by
  simp [grlexEquiv_symm_pred hN hN1]

private lemma monomialGrlexPos_lt_iff (m₁ m₂ : Fin 2 →₀ ℕ) :
    monomialGrlexPos m₁ < monomialGrlexPos m₂ ↔
      m₁ 0 + m₁ 1 < m₂ 0 + m₂ 1 ∨ (m₁ 0 + m₁ 1 = m₂ 0 + m₂ 1 ∧ m₁ 1 < m₂ 1) := by
  simp only [monomialGrlexPos_apply]
  rcases lt_trichotomy (m₁ 0 + m₁ 1) (m₂ 0 + m₂ 1) with hlt | heq | hgt
  · have hstep : triNum (m₁ 0 + m₁ 1 + 1) ≤ triNum (m₂ 0 + m₂ 1) :=
      monotone_triNum (Nat.succ_le_of_lt hlt)
    rw [triNum_succ] at hstep
    exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by omega⟩
  · rw [heq]
    exact ⟨fun h ↦ Or.inr ⟨rfl, by omega⟩, fun h ↦ by rcases h with h | ⟨_, h⟩ <;> omega⟩
  · have hstep : triNum (m₂ 0 + m₂ 1 + 1) ≤ triNum (m₁ 0 + m₁ 1) :=
      monotone_triNum (Nat.succ_le_of_lt hgt)
    rw [triNum_succ] at hstep
    exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega⟩

private lemma monomialGrlexPos_add_lt_add {m₁ m₂ : Fin 2 →₀ ℕ} (m : Fin 2 →₀ ℕ)
    (h : monomialGrlexPos m₁ < monomialGrlexPos m₂) :
    monomialGrlexPos (m₁ + m) < monomialGrlexPos (m₂ + m) := by
  rw [monomialGrlexPos_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private lemma monomialGrlexPos_add_le_add {m₁ m₂ m₃ m₄ : Fin 2 →₀ ℕ}
    (h13 : monomialGrlexPos m₁ ≤ monomialGrlexPos m₃)
    (h24 : monomialGrlexPos m₂ ≤ monomialGrlexPos m₄) :
    monomialGrlexPos (m₁ + m₂) ≤ monomialGrlexPos (m₃ + m₄) := by
  have hA : monomialGrlexPos (m₁ + m₂) ≤ monomialGrlexPos (m₃ + m₂) := by
    rcases lt_or_eq_of_le h13 with hlt | heq
    · exact le_of_lt (monomialGrlexPos_add_lt_add m₂ hlt)
    · rw [monomialGrlexPos_injective heq]
  have hB : monomialGrlexPos (m₃ + m₂) ≤ monomialGrlexPos (m₃ + m₄) := by
    rw [add_comm m₃ m₂, add_comm m₃ m₄]
    rcases lt_or_eq_of_le h24 with hlt | heq
    · exact le_of_lt (monomialGrlexPos_add_lt_add m₃ hlt)
    · rw [monomialGrlexPos_injective heq]
  exact le_trans hA hB

/-- **Additivity of graded-lexicographic degree on products**: for nonzero bivariate real
polynomials `P` and `Q`, the graded-lexicographic degree of `P * Q` equals the componentwise sum
of the graded-lexicographic degrees of `P` and `Q`. -/
theorem bivGrlexDeg_mul {P Q : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (bivGrlexDeg (P * Q)).1 =
      ((bivGrlexDeg P).1.1 + (bivGrlexDeg Q).1.1,
        (bivGrlexDeg P).1.2 + (bivGrlexDeg Q).1.2) := by
  obtain ⟨mP, hmP_mem, hmP_sup⟩ :=
    Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP) monomialGrlexPos
  obtain ⟨mQ, hmQ_mem, hmQ_sup⟩ :=
    Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.mpr hQ) monomialGrlexPos
  have hmP_le : ∀ m ∈ P.support, monomialGrlexPos m ≤ monomialGrlexPos mP := fun m hm ↦ by
    rw [← hmP_sup]; exact Finset.le_sup hm
  have hmQ_le : ∀ m ∈ Q.support, monomialGrlexPos m ≤ monomialGrlexPos mQ := fun m hm ↦ by
    rw [← hmQ_sup]; exact Finset.le_sup hm
  have hcoeff : (P * Q).coeff (mP + mQ) = P.coeff mP * Q.coeff mQ := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (mP, mQ) (fun uv huv huv_ne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr rfl) hnot)]
    by_contra hmul_ne
    have hu : uv.1 ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
    have hv : uv.2 ∈ Q.support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
    have huv_sum : uv.1 + uv.2 = mP + mQ := Finset.mem_antidiagonal.mp huv
    have hu_ne : uv.1 ≠ mP := fun h1 ↦ huv_ne (Prod.ext h1 (add_left_cancel (h1 ▸ huv_sum)))
    have hu_lt : monomialGrlexPos uv.1 < monomialGrlexPos mP :=
      lt_of_le_of_ne (hmP_le uv.1 hu) (fun heq ↦ hu_ne (monomialGrlexPos_injective heq))
    have hsum_lt : monomialGrlexPos (uv.1 + uv.2) < monomialGrlexPos (mP + mQ) :=
      lt_of_lt_of_le (monomialGrlexPos_add_lt_add uv.2 hu_lt)
        (by rw [add_comm mP uv.2, add_comm mP mQ]
            rcases lt_or_eq_of_le (hmQ_le uv.2 hv) with hlt | heq
            · exact le_of_lt (monomialGrlexPos_add_lt_add mP hlt)
            · rw [monomialGrlexPos_injective heq])
    exact (ne_of_lt hsum_lt) (congr_arg monomialGrlexPos huv_sum)
  have hmPQ_mem : mP + mQ ∈ (P * Q).support := MvPolynomial.mem_support_iff.mpr <| by
    rw [hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmP_mem)
      (MvPolynomial.mem_support_iff.mp hmQ_mem)
  have hposPQ : bivGrlexPos (P * Q) = monomialGrlexPos (mP + mQ) := by
    refine le_antisymm (Finset.sup_le fun w hw ↦ ?_) (Finset.le_sup hmPQ_mem)
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hw)
    exact monomialGrlexPos_add_le_add (hmP_le u hu) (hmQ_le v hv)
  have hdegP : bivGrlexDeg P = monomialGrlexPair mP := by
    rw [bivGrlexDeg_def, bivGrlexPos_def, hmP_sup, monomialGrlexPos_def,
      grlexEquiv.symm_apply_apply]
  have hdegQ : bivGrlexDeg Q = monomialGrlexPair mQ := by
    rw [bivGrlexDeg_def, bivGrlexPos_def, hmQ_sup, monomialGrlexPos_def,
      grlexEquiv.symm_apply_apply]
  have hdegPQ : bivGrlexDeg (P * Q) = monomialGrlexPair (mP + mQ) := by
    rw [bivGrlexDeg_def, hposPQ, monomialGrlexPos_def, grlexEquiv.symm_apply_apply]
  rw [hdegP, hdegQ, hdegPQ]
  simp only [monomialGrlexPair_def, Finsupp.add_apply]
  ext <;> omega

/-- Explicit calculation `bivGrlexPos (X 0 * X 0) = 3`. -/
theorem bivGrlexPos_X_zero_mul_X_zero :
    bivGrlexPos (MvPolynomial.X 0 * MvPolynomial.X 0) = 3 := by
  have h := bivGrlexPos_bivMonomial (n := 2) (l := 0) (Nat.zero_le 2)
  simpa [sq] using h

/-- Non-additivity of `bivGrlexPos` under polynomial multiplication:
`bivGrlexPos (X 0 * X 0) = 3 ≠ 2 = bivGrlexPos (X 0) + bivGrlexPos (X 0)`. -/
theorem bivGrlexPos_not_add :
    bivGrlexPos (MvPolynomial.X 0 * MvPolynomial.X 0) ≠
      bivGrlexPos (MvPolynomial.X 0) + bivGrlexPos (MvPolynomial.X 0) := by
  have h1 : bivGrlexPos (MvPolynomial.X 0) = 1 := by
    simpa using bivGrlexPos_bivMonomial (n := 1) (l := 0) (Nat.zero_le 1)
  rw [bivGrlexPos_X_zero_mul_X_zero, h1]
  decide

/-! ### 3. Grlex Basis Expansion and Ceiling Index Equivalences -/

/-- Exponent vector associated with scalar graded-lexicographic position `K : ℕ`. -/
noncomputable def grlexMonomialExp (K : ℕ) : Fin 2 →₀ ℕ :=
  bivMonomialExp ((grlexEquiv.symm K).1.1 - (grlexEquiv.symm K).1.2) (grlexEquiv.symm K).1.2

/-- Definitional unfolding of `grlexMonomialExp`. -/
theorem grlexMonomialExp_def (K : ℕ) :
    grlexMonomialExp K =
      bivMonomialExp ((grlexEquiv.symm K).1.1 - (grlexEquiv.symm K).1.2)
        (grlexEquiv.symm K).1.2 := by rfl

@[grind =] theorem monomialGrlexPos_grlexMonomialExp (K : ℕ) :
    monomialGrlexPos (grlexMonomialExp K) = K := by
  set p := grlexEquiv.symm K
  have hle : p.1.2 ≤ p.1.1 := p.2
  have hp : monomialGrlexPair (grlexMonomialExp K) = p := by
    apply Subtype.ext; apply Prod.ext
    · rw [monomialGrlexPair_fst, grlexMonomialExp_def, bivMonomialExp_zero, bivMonomialExp_one]
      exact Nat.sub_add_cancel hle
    · rw [monomialGrlexPair_snd, grlexMonomialExp_def, bivMonomialExp_one]
  rw [monomialGrlexPos_def, hp, grlexEquiv.apply_symm_apply]

@[grind =] theorem grlexMonomialExp_monomialGrlexPos (m : Fin 2 →₀ ℕ) :
    grlexMonomialExp (monomialGrlexPos m) = m :=
  monomialGrlexPos_injective (monomialGrlexPos_grlexMonomialExp _)

/-- When $K \sim (k, l)$, `grlexMonomialExp K = bivMonomialExp (k - l) l`. -/
theorem grlexMonomialExp_of_grlexRel {K k l : ℕ} (hK : GrlexRel K k l) :
    grlexMonomialExp K = bivMonomialExp (k - l) l := by
  have hp := (grlexRel_iff_grlexEquiv_symm K k l).mp hK
  rw [grlexMonomialExp_def, hp]

/-- Basis expansion of any bivariate polynomial whose support has `monomialGrlexPos ≤ I`. -/
theorem eq_sum_range_of_forall_monomialGrlexPos_le {P : MvPolynomial (Fin 2) ℝ} {I : ℕ}
    (hP : ∀ m ∈ P.support, monomialGrlexPos m ≤ I) :
    P = ∑ K ∈ Finset.range (I + 1),
      MvPolynomial.C (P.coeff (grlexMonomialExp K)) *
        (MvPolynomial.X 0 ^ ((grlexEquiv.symm K).1.1 - (grlexEquiv.symm K).1.2) *
          MvPolynomial.X 1 ^ (grlexEquiv.symm K).1.2) := by
  ext m
  simp_rw [C_mul_X_pow_mul_X_pow, ← grlexMonomialExp_def, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hm : monomialGrlexPos m ≤ I
  · rw [Finset.sum_eq_single (monomialGrlexPos m)
      (fun K _ hK ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (by rw [← heq, monomialGrlexPos_grlexMonomialExp]) hK)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      ite_eq_left_iff.mpr fun hnot ↦ absurd (grlexMonomialExp_monomialGrlexPos m) hnot,
      grlexMonomialExp_monomialGrlexPos]
  · rw [Finset.sum_eq_zero fun K hK ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
      rw [← heq, monomialGrlexPos_grlexMonomialExp]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)) hm]
    by_contra hne
    exact hm (hP m (MvPolynomial.mem_support_iff.mpr hne))

/-- Equivalence between `K * r + c ≤ n` and the ceiling bound
`(K : ℤ) ≤ ⌈((n : ℝ) + 1 - (c : ℕ)) / r⌉ - 1` for positive `r`. -/
theorem mul_add_le_iff_int_le_ceil_sub_one {r : ℕ} (hr : 0 < r) (K c n : ℕ) :
    K * r + c ≤ n ↔ (K : ℤ) ≤ ⌈((n : ℝ) + 1 - (c : ℕ)) / (r : ℝ)⌉ - 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [le_sub_iff_add_le, Int.le_ceil_iff]
  push_cast
  rw [add_sub_cancel_right, lt_div_iff₀ hr_pos]
  have hcast : ((K * r + c : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) ↔ K * r + c < n + 1 := Nat.cast_lt
  constructor
  · intro h
    have hlt : ((K * r + c : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := hcast.mpr (by omega)
    push_cast at hlt; linarith
  · intro h
    have hlt : ((K * r + c : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := hcast.mp hlt; omega

/-- Equivalence between `K * r + c < n` and the ceiling bound
`(K : ℤ) ≤ ⌈((n : ℝ) - (c : ℕ)) / r⌉ - 1` for positive `r`. -/
theorem mul_add_lt_iff_int_le_ceil_sub_one {r : ℕ} (hr : 0 < r) (K c n : ℕ) :
    K * r + c < n ↔ (K : ℤ) ≤ ⌈((n : ℝ) - (c : ℕ)) / (r : ℝ)⌉ - 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [le_sub_iff_add_le, Int.le_ceil_iff]
  push_cast
  rw [add_sub_cancel_right, lt_div_iff₀ hr_pos]
  have hcast : ((K * r + c : ℕ) : ℝ) < (n : ℝ) ↔ K * r + c < n := Nat.cast_lt
  constructor
  · intro h
    have hlt : ((K * r + c : ℕ) : ℝ) < (n : ℝ) := hcast.mpr h
    push_cast at hlt; linarith
  · intro h
    have hlt : ((K * r + c : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact hcast.mp hlt

/-- Exact evaluation `⌈((M * r + c + 1 - c) / r)⌉ - 1 = M` for positive `r`. -/
theorem ceil_sub_one_eq_of_mul_add {r : ℕ} (hr : 0 < r) (M c : ℕ) :
    ⌈(((M * r + c : ℕ) : ℝ) + 1 - (c : ℕ)) / (r : ℝ)⌉ - 1 = (M : ℤ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsimp : (((M * r + c : ℕ) : ℝ) + 1 - (c : ℕ)) / (r : ℝ) = (M : ℝ) + 1 / (r : ℝ) := by
    push_cast; field_simp [ne_of_gt hr_pos]; ring
  rw [hsimp, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  push_cast
  have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact ⟨by linarith [div_pos zero_lt_one hr_pos],
    by linarith [div_le_one_of_le₀ h1 (le_of_lt hr_pos)]⟩

end Papers.arxiv_2507_17694
