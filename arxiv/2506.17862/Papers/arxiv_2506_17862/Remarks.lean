module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Doron Zeilberger,
   "Proofs Of Three Geode Conjectures", arXiv:2506.17862 (v1), https://arxiv.org/abs/2506.17862v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17862.ConjectureOneTwo
public import Papers.arxiv_2506_17862.ConjectureThree

/-!
# Closing Remarks of *Proofs Of Three Geode Conjectures* (Compiled Remarks 3.2–3.5)

This module formalizes all four closing remarks of Section 3 (`geode.tex:418–438`) of
`arXiv:2506.17862v1` (numbered Remarks 3.2–3.5 in the compiled LaTeX because `remark` shares
the `theorem` counter after Theorem 3.1):

- **First closing remark (compiled Remark 3.2)** (`remark_3_1`, `remark_3_1_rat`,
  `remark_3_1_unshifted`, `remark_3_1_leading_zeros`): with $k - 2$ leading zeros, the
  single-variable Geode entry $G[0, \dots, m_k]$ reduces to the two-parameter Fuss–Catalan
  (Raney) number `Nat.raneyCatalan k (m + 1)`.
- **Second closing remark (compiled Remark 3.3)** (`remark_3_2_C12`, `remark_3_2_C2`,
  `remark_3_2_boundary`, `remark_3_2_closed_form_identity`, `conj1_of_recurrence`): the
  fundamental Geode–Hyper-Catalan sum relation $G[m_1 - 1, m_2] + G[m_1, m_2 - 1] = C[m_1, m_2]$,
  its boundary cases, its direct closed-form verification, and its inductive characterization
  of `G12`.
- **Third closing remark (compiled Remark 3.4)** (`remark_3_3`, `remark_3_3_G2`): the
  two-variable non-consecutive Geode sum formula
  $$G[0, \dots, 0, m_s, 0, \dots, m_t]
    = \frac{1}{n} \sum_{j=0}^{i} (-1)^{i - j} \binom{n}{j} \binom{(s + 1) n + (t - s) j}{n - 1}$$
  for $m_s = n - 1 - i$ and $m_t = i$ ($i < n$, $s < t$).
- **Fourth closing remark (compiled Remark 3.5)** (`genAltCoeff`, `remark_3_4`,
  `remark_3_4_diag`, `remark_3_4_geodeSeries`): the generalized $2a$-variate alternating
  specialization on both finite and countable 1-based Geode series
  $$\mathbf{G}[-c_a f, c_1 f, -c_1 f, \dots, c_{a-1} f, -c_{a-1} f, c_a f]
    = \sum_{n=0}^{\infty} (2 a c_a - c_1 - \cdots - c_a)^n f^n.$$

## Main declarations

- `Papers.arxiv_2506_17862.remark_3_1`, `Papers.arxiv_2506_17862.remark_3_1_leading_zeros`:
  single-variable Geode entry as a Raney Fuss–Catalan number.
- `Papers.arxiv_2506_17862.remark_3_2_C12`, `Papers.arxiv_2506_17862.remark_3_2_C2`,
  `Papers.arxiv_2506_17862.conj1_of_recurrence`: Geode–Hyper-Catalan decomposition
  $G[m_1 - 1, m_2] + G[m_1, m_2 - 1] = C[m_1, m_2]$ and inductive recovery of `G12`.
- `Papers.arxiv_2506_17862.remark_3_3`: two-variable Geode formula at indices $s < t$.
- `Papers.arxiv_2506_17862.genAltCoeff`, `Papers.arxiv_2506_17862.remark_3_4`,
  `Papers.arxiv_2506_17862.remark_3_4_diag`, `Papers.arxiv_2506_17862.remark_3_4_geodeSeries`:
  generalized $2a$-variate geometric collapse.

## Source correspondence

- `geode.tex` (`arXiv:2506.17862v1`, `\end{document}` at line 466):
  - Compiled Remark 3.2 (`geode.tex:418–419`): `remark_3_1`, `remark_3_1_rat`,
    `remark_3_1_unshifted`, `remark_3_1_leading_zeros`.
  - Compiled Remark 3.3 (`geode.tex:421–422`): `remark_3_2_C12`, `remark_3_2_C2`,
    `remark_3_2_boundary`, `remark_3_2_closed_form_identity`, `conj1_of_recurrence`.
  - Compiled Remark 3.4 (`geode.tex:424–431`): `remark_3_3_G2`, `remark_3_3`.
  - Compiled Remark 3.5 (`geode.tex:433–438`): `genAltCoeff`, `remark_3_4`, `remark_3_4_diag`,
    `remark_3_4_geodeSeries`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_17862

/-! ### Compiled Remark 3.2: Single-variable Geode entries (`geode.tex:418–419`) -/

/-- In the 1-based Geode series (`geodeArity k = k + 1`), the single-coordinate entry
$G[0, \dots, 0, m_k]$ with $k - 1$ leading zeros equals the two-parameter Fuss–Catalan (Raney)
number `Nat.raneyCatalan (k + 1) (m + 1)`. -/
theorem remark_3_1 (k : ℕ+) (m : ℕ) :
    geode (Finsupp.single k m) = Nat.raneyCatalan ((k : ℕ) + 1) (m + 1) := by
  rw [geode_def, Nat.geode_single, geodeArity_apply]

/-- Rational closed form for a single-coordinate 1-based Geode entry:
$$G[0, \dots, 0, m] = \frac{1}{(k + 1)(m + 1) + 1} \binom{(k + 1)(m + 1) + 1}{m + 1}.$$ -/
theorem remark_3_1_rat (k : ℕ+) (m : ℕ) :
    (geode (Finsupp.single k m) : ℚ) =
      ((((k : ℕ) + 1) * (m + 1) + 1).choose (m + 1) : ℚ) /
        ((((k : ℕ) + 1) * (m + 1) + 1 : ℕ) : ℚ) := by
  rw [remark_3_1]
  have hmul : (((((k : ℕ) + 1) * (m + 1) + 1 : ℕ) : ℚ) *
      (Nat.raneyCatalan ((k : ℕ) + 1) (m + 1) : ℚ)) =
      (((((k : ℕ) + 1) * (m + 1) + 1).choose (m + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_raneyCatalan_eq_choose ((k : ℕ) + 1) (m + 1)
  have hden : ((((k : ℕ) + 1) * (m + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hden ((mul_comm _ _).trans hmul)

/-- Unshifted single-arity Geode entry evaluation:
`Nat.geode ![k] (Finsupp.single 0 m) = Nat.raneyCatalan k (m + 1)`. -/
theorem remark_3_1_unshifted (k m : ℕ) :
    Nat.geode ![k] (Finsupp.single 0 m) = Nat.raneyCatalan k (m + 1) := by
  rw [Nat.geode_single]
  rfl

/-- Literal leading-zero form of compiled Remark 3.2 (`geode.tex:418`): for `2 ≤ k`, the entry
$G[0, \dots, 0, m_k]$ with $k - 2$ leading zeros (1-based index $k - 1$, arity $k$) equals the
two-parameter Fuss–Catalan number `Nat.raneyCatalan k (m + 1)`. -/
theorem remark_3_1_leading_zeros (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    geode (Finsupp.single (⟨k - 1, by omega⟩ : ℕ+) m) = Nat.raneyCatalan k (m + 1) :=
  (remark_3_1 ⟨k - 1, by omega⟩ m).trans (by congr 1; dsimp; omega)

/-! ### Geode–Hyper-Catalan sum recurrence -/

/-- Interior Geode–Hyper-Catalan recurrence for `G12`/`C12` (`1 ≤ m₁`, `1 ≤ m₂`):
$$G[m_1 - 1, m_2] + G[m_1, m_2 - 1] = C[m_1, m_2].$$ -/
theorem remark_3_2_C12 (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    G12 (m₁ - 1) m₂ + G12 m₁ (m₂ - 1) = C12 m₁ m₂ := by
  classical
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 m₁ + Finsupp.single 1 m₂
  have hd : d ≠ 0 := by
    intro h0
    have h00 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
    simp [d] at h00
    omega
  have hm1_ne : m₁ ≠ 0 := by omega
  have hm2_ne : m₂ ≠ 0 := by omega
  have hsupp : d.support = {0, 1} := by
    ext x
    fin_cases x <;> simp [d, hm1_ne, hm2_ne]
  have hsub0 : d - Finsupp.single 0 1 = Finsupp.single 0 (m₁ - 1) + Finsupp.single 1 m₂ := by
    ext x; fin_cases x <;> simp [d]
  have hsub1 : d - Finsupp.single 1 1 = Finsupp.single 0 m₁ + Finsupp.single 1 (m₂ - 1) := by
    ext x; fin_cases x <;> simp [d]
  have hc := Nat.hyperCatalan_eq_sum_geode (twoArity 1 2) hd
  rw [hsupp, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hsub0, hsub1] at hc
  exact hc.symm

/-- General two-variable Geode–Hyper-Catalan recurrence (`1 ≤ m₁`, `1 ≤ m₂`):
$$G_2(a, b, m_1 - 1, m_2) + G_2(a, b, m_1, m_2 - 1) = C_2(a, b, m_1, m_2).$$ -/
theorem remark_3_2_C2 (a b m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    G2 a b (m₁ - 1) m₂ + G2 a b m₁ (m₂ - 1) = C2 a b m₁ m₂ := by
  classical
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 m₁ + Finsupp.single 1 m₂
  have hd : d ≠ 0 := by
    intro h0
    have h00 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
    simp [d] at h00
    omega
  have hm1_ne : m₁ ≠ 0 := by omega
  have hm2_ne : m₂ ≠ 0 := by omega
  have hsupp : d.support = {0, 1} := by
    ext x
    fin_cases x <;> simp [d, hm1_ne, hm2_ne]
  have hsub0 : d - Finsupp.single 0 1 = Finsupp.single 0 (m₁ - 1) + Finsupp.single 1 m₂ := by
    ext x; fin_cases x <;> simp [d]
  have hsub1 : d - Finsupp.single 1 1 = Finsupp.single 0 m₁ + Finsupp.single 1 (m₂ - 1) := by
    ext x; fin_cases x <;> simp [d]
  have hc := Nat.hyperCatalan_eq_sum_geode (twoArity a b) hd
  rw [hsupp, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hsub0, hsub1] at hc
  rw [G2_def, G2_def, C2_def]
  exact hc.symm

/-- Boundary recurrence cases: $C[m + 1, 0] = G[m, 0]$ and $C[0, m + 1] = G[0, m]$. -/
theorem remark_3_2_boundary (m : ℕ) :
    C12 (m + 1) 0 = G12 m 0 ∧ C12 0 (m + 1) = G12 0 m := by
  classical
  have h1 : C12 (m + 1) 0 = G12 m 0 := by
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 (m + 1) + Finsupp.single 1 0
    have hd : d ≠ 0 := by
      intro h0
      have h00 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
      simp [d] at h00
    have hsupp : d.support = {0} := by
      ext x; fin_cases x <;> simp [d]
    have hsub0 : d - Finsupp.single 0 1 = Finsupp.single 0 m + Finsupp.single 1 0 := by
      ext x; fin_cases x <;> simp [d]
    have hc := Nat.hyperCatalan_eq_sum_geode (twoArity 1 2) hd
    rw [hsupp, Finset.sum_singleton, hsub0] at hc
    exact hc
  have h2 : C12 0 (m + 1) = G12 0 m := by
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (m + 1)
    have hd : d ≠ 0 := by
      intro h0
      have h01 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h0
      simp [d] at h01
    have hsupp : d.support = {1} := by
      ext x; fin_cases x <;> simp [d]
    have hsub1 : d - Finsupp.single 1 1 = Finsupp.single 0 0 + Finsupp.single 1 m := by
      ext x; fin_cases x <;> simp [d]
    have hc := Nat.hyperCatalan_eq_sum_geode (twoArity 1 2) hd
    rw [hsupp, Finset.sum_singleton, hsub1] at hc
    exact hc
  exact ⟨h1, h2⟩

/-- Direct algebraic factorial identity verifying
`G12 a (b + 1) + G12 (a + 1) b = C12 (a + 1) (b + 1)` over $\mathbb{Q}$. -/
theorem remark_3_2_closed_form_identity (a b : ℕ) :
    ((2 * a + 3 * b + 6).factorial : ℚ) /
        (((2 * a + 2 * b + 5 : ℕ) : ℚ) * ((a + b + 2 : ℕ) : ℚ) *
          ((a + 2 * b + 4).factorial : ℚ) * (a.factorial : ℚ) * ((b + 1).factorial : ℚ)) +
      ((2 * a + 3 * b + 5).factorial : ℚ) /
        (((2 * a + 2 * b + 5 : ℕ) : ℚ) * ((a + b + 2 : ℕ) : ℚ) *
          ((a + 2 * b + 3).factorial : ℚ) * ((a + 1).factorial : ℚ) * (b.factorial : ℚ)) =
      ((2 * a + 3 * b + 5).factorial : ℚ) /
        (((a + 1).factorial : ℚ) * ((b + 1).factorial : ℚ) *
          ((a + 2 * b + 4).factorial : ℚ)) := by
  have hf1 : ((2 * a + 3 * b + 6).factorial : ℚ) =
      ((2 * a + 3 * b + 6 : ℕ) : ℚ) * ((2 * a + 3 * b + 5).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ (2 * a + 3 * b + 5)
  have hf2 : ((a + 2 * b + 4).factorial : ℚ) =
      ((a + 2 * b + 4 : ℕ) : ℚ) * ((a + 2 * b + 3).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ (a + 2 * b + 3)
  have hf3 : ((a + 1).factorial : ℚ) = ((a + 1 : ℕ) : ℚ) * (a.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ a
  have hf4 : ((b + 1).factorial : ℚ) = ((b + 1 : ℕ) : ℚ) * (b.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ b
  have hd1 : ((2 * a + 2 * b + 5 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : ((a + b + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd3 : ((a + 2 * b + 3).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd4 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd5 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd6 : ((a + 2 * b + 4 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd7 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd8 : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hf1, hf2, hf3, hf4]
  field_simp [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]
  push_cast
  ring

/-- Inductive characterization of `G12` from compiled Remark 3.3 (`geode.tex:421–422`): any
function `g : ℕ → ℕ → ℕ` matching the boundary values `g m 0 = C12 (m + 1) 0` and
`g 0 m = C12 0 (m + 1)` (in particular `g 0 0 = 1`) and satisfying
`g (m₁ - 1) m₂ + g m₁ (m₂ - 1) = C12 m₁ m₂` for `1 ≤ m₁, 1 ≤ m₂` agrees with `G12 m₁ m₂`
everywhere (proved by induction on `m₂` generalizing `m₁`). -/
theorem conj1_of_recurrence (g : ℕ → ℕ → ℕ)
    (hleft : ∀ m : ℕ, g m 0 = C12 (m + 1) 0)
    (hright : ∀ m : ℕ, g 0 m = C12 0 (m + 1))
    (hrec : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → g (m₁ - 1) m₂ + g m₁ (m₂ - 1) = C12 m₁ m₂)
    (m₁ m₂ : ℕ) : g m₁ m₂ = G12 m₁ m₂ := by
  induction m₂ generalizing m₁ with
  | zero =>
    rw [hleft m₁, (remark_3_2_boundary m₁).1]
  | succ k ihk =>
    cases m₁ with
    | zero =>
      rw [hright (k + 1), (remark_3_2_boundary (k + 1)).2]
    | succ m₁ =>
      have hg := hrec (m₁ + 2) (k + 1) (by omega) (by omega)
      have hG := remark_3_2_C12 (m₁ + 2) (k + 1) (by omega) (by omega)
      rw [show m₁ + 2 - 1 = m₁ + 1 by omega, Nat.add_sub_cancel] at hg hG
      have hprev := ihk (m₁ + 2)
      omega

/-! ### Non-consecutive two-variable Geode formula -/

/-- Alternating binomial sum formula for `G2 s t (n - 1 - i) i` when `s ≤ t` and `i < n`:
$$G_2(s, t, n - 1 - i, i)
  = \frac{1}{n} \sum_{j=0}^{i} (-1)^{i - j} \binom{n}{j} \binom{(s + 1) n + (t - s) j}{n - 1}.$$ -/
theorem remark_3_3_G2 (s t n i : ℕ) (hst : s ≤ t) (hi : i < n) :
    (G2 s t (n - 1 - i) i : ℚ) =
      (1 / (n : ℚ)) * ∑ j ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (i - j) * (n.choose j : ℚ) *
          (((s + 1) * n + (t - s) * j).choose (n - 1) : ℚ) := by
  have hm_sum : (n - 1 - i) + i + 1 = n := by omega
  have hm_sub : (n - 1 - i) + i = n - 1 := by omega
  have hsum := Nat.mul_geode_two_arity_eq_sum (twoArity s t) (by decide : (0 : Fin 2) ≠ 1)
    (n - 1 - i) i
  rw [hm_sum, hm_sub] at hsum
  have hsum_q :
      (n : ℚ) * (G2 s t (n - 1 - i) i : ℚ) =
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℚ) ^ (i - j) * (n.choose j : ℚ) *
            (((s + 1) * n + (t - s) * j).choose (n - 1) : ℚ) := by
    have hcast_lhs : ((n - 1 - i : ℕ) : ℚ) + (i : ℚ) + 1 = (n : ℚ) := by
      exact_mod_cast hm_sum
    have hq :
        ((n : ℚ) * (G2 s t (n - 1 - i) i : ℚ)) =
          ∑ j ∈ Finset.range (i + 1),
            (-1 : ℚ) ^ (i - j) * (n.choose j : ℚ) *
              (((twoArity s t 0 * (n - j) + twoArity s t 1 * j).choose (n - 1) : ℕ) : ℚ) := by
      rw [G2_def]
      simpa [hcast_lhs] using (congrArg (Int.cast : ℤ → ℚ) hsum)
    rw [hq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_n : j ≤ n := by omega
    have hweight : twoArity s t 0 * (n - j) + twoArity s t 1 * j =
        (s + 1) * n + (t - s) * j := by
      rw [twoArity_zero, twoArity_one]
      have hts : t + 1 = (s + 1) + (t - s) := by omega
      have hnj : n = (n - j) + j := (Nat.sub_add_cancel hj_n).symm
      calc
        (s + 1) * (n - j) + (t + 1) * j
          = (s + 1) * (n - j) + ((s + 1) + (t - s)) * j := by rw [hts]
        _ = (s + 1) * ((n - j) + j) + (t - s) * j := by ring
        _ = (s + 1) * n + (t - s) * j := by rw [← hnj]
    rw [hweight]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hn0]
  exact hsum_q.symm

/-- Countable-series alternating binomial sum formula for `geode` at two 1-based indices `s < t`
and `i < n` (with $m_s = n - 1 - i$ and $m_t = i$):
$$G[0, \dots, 0, m_s, 0, \dots, m_t]
  = \frac{1}{n} \sum_{j=0}^{i} (-1)^{i - j} \binom{n}{j}
    \binom{(s + 1) n + (t - s) j}{n - 1}.$$ -/
theorem remark_3_3 (s t : ℕ+) (hst : s < t) (n i : ℕ) (hi : i < n) :
    (geode (Finsupp.single s (n - 1 - i) + Finsupp.single t i) : ℚ) =
      (1 / (n : ℚ)) * ∑ j ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (i - j) * (n.choose j : ℚ) *
          ((((s : ℕ) + 1) * n + ((t : ℕ) - (s : ℕ)) * j).choose (n - 1) : ℚ) := by
  rw [geode_two_eq_G2 s t hst.ne]
  exact remark_3_3_G2 s t n i (Nat.le_of_lt hst) hi

/-! ### Generalized $2a$-variate geometric collapse -/

/-- The generalized $2a$-variate alternating coefficient vector over `R`: given `c : Fin a → R`
representing $(c_1, \dots, c_a)$ for `1 ≤ a`, produces
$$(-c_a, c_1, -c_1, c_2, -c_2, \dots, c_{a-1}, -c_{a-1}, c_a) : \mathrm{Fin}\,(2a) \to R.$$ -/
def genAltCoeff {R : Type*} [Ring R] {a : ℕ} (ha : 1 ≤ a) (c : Fin a → R)
    (i : Fin (2 * a)) : R :=
  if (i : ℕ) = 0 then -c ⟨a - 1, by omega⟩
  else if (i : ℕ) = 2 * a - 1 then c ⟨a - 1, by omega⟩
  else if Odd (i : ℕ) then c ⟨((i : ℕ) - 1) / 2, by have hi := i.isLt; omega⟩
  else -c ⟨((i : ℕ) - 2) / 2, by have hi := i.isLt; omega⟩

/-- Unfolding formula for `genAltCoeff`. -/
theorem genAltCoeff_def {R : Type*} [Ring R] {a : ℕ} (ha : 1 ≤ a) (c : Fin a → R)
    (i : Fin (2 * a)) :
    genAltCoeff ha c i =
      if (i : ℕ) = 0 then -c ⟨a - 1, by omega⟩
      else if (i : ℕ) = 2 * a - 1 then c ⟨a - 1, by omega⟩
      else if Odd (i : ℕ) then c ⟨((i : ℕ) - 1) / 2, by have hi := i.isLt; omega⟩
      else -c ⟨((i : ℕ) - 2) / 2, by have hi := i.isLt; omega⟩ := rfl

private def finTwoMulShiftEquiv (a : ℕ) (ha : 1 ≤ a) : Fin (2 * a) ≃ Fin a × Fin 2 where
  toFun i :=
    let r := ((i : ℕ) + (2 * a - 1)) % (2 * a)
    (⟨r / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      have hr : r < 2 * a := Nat.mod_lt _ (by omega)
      omega)⟩,
      ⟨r % 2, Nat.mod_lt _ (by decide)⟩)
  invFun p :=
    have h1 : (p.1 : ℕ) < a := p.1.isLt
    have h2 : (p.2 : ℕ) < 2 := p.2.isLt
    ⟨(2 * (p.1 : ℕ) + (p.2 : ℕ) + 1) % (2 * a), Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    have hi : (i : ℕ) < 2 * a := i.isLt
    ext
    dsimp only
    have hr : ((i : ℕ) + (2 * a - 1)) % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
    have hdiv : 2 * ((((i : ℕ) + (2 * a - 1)) % (2 * a)) / 2) +
        (((i : ℕ) + (2 * a - 1)) % (2 * a)) % 2 =
        ((i : ℕ) + (2 * a - 1)) % (2 * a) := by
      omega
    rw [hdiv]
    by_cases hi0 : (i : ℕ) = 0
    · have hmod : (0 + (2 * a - 1)) % (2 * a) = 2 * a - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hi0, hmod, show 2 * a - 1 + 1 = 2 * a by omega, Nat.mod_self]
    · have hmod : ((i : ℕ) + (2 * a - 1)) % (2 * a) = (i : ℕ) - 1 := by
        rw [show (i : ℕ) + (2 * a - 1) = ((i : ℕ) - 1) + 2 * a by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
      exact Nat.mod_eq_of_lt hi
  right_inv p := by
    have h1 : (p.1 : ℕ) < a := p.1.isLt
    have h2 : (p.2 : ℕ) < 2 := p.2.isLt
    let m := 2 * (p.1 : ℕ) + (p.2 : ℕ)
    have hm : m < 2 * a := by omega
    have hshift : ((m + 1) % (2 * a) + (2 * a - 1)) % (2 * a) = m := by
      by_cases hm1 : m + 1 < 2 * a
      · rw [Nat.mod_eq_of_lt hm1,
          show m + 1 + (2 * a - 1) = m + 2 * a by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hm
      · have hmeq : m + 1 = 2 * a := by omega
        rw [hmeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only
      change (((m + 1) % (2 * a) + (2 * a - 1)) % (2 * a)) / 2 = p.1.1
      rw [hshift]
      omega
    · dsimp only
      change (((m + 1) % (2 * a) + (2 * a - 1)) % (2 * a)) % 2 = p.2.1
      rw [hshift]
      omega

private lemma sum_finTwoMulShift {R : Type*} [AddCommMonoid R] {a : ℕ} (ha : 1 ≤ a)
    (f : Fin (2 * a) → R) :
    ∑ i : Fin (2 * a), f i =
      ∑ k : Fin a,
        (f ⟨(2 * (k : ℕ) + 1) % (2 * a), Nat.mod_lt _ (by omega)⟩ +
          f ⟨(2 * (k : ℕ) + 2) % (2 * a), Nat.mod_lt _ (by omega)⟩) := by
  let e := finTwoMulShiftEquiv a ha
  have h1 : ∑ i : Fin (2 * a), f i = ∑ p : Fin a × Fin 2, f (e.symm p) :=
    Fintype.sum_equiv e _ _ fun i ↦ by rw [e.symm_apply_apply]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma genAltCoeff_zero_pair {R : Type*} [Ring R] {a : ℕ} (ha : 1 ≤ a)
    (c : Fin a → R) (k : Fin a) :
    genAltCoeff ha c ⟨(2 * (k : ℕ) + 1) % (2 * a), Nat.mod_lt _ (by omega)⟩ = c k := by
  have hk : (k : ℕ) < a := k.isLt
  have hlt : 2 * (k : ℕ) + 1 < 2 * a := by omega
  have hmod : (2 * (k : ℕ) + 1) % (2 * a) = 2 * (k : ℕ) + 1 := Nat.mod_eq_of_lt hlt
  simp only [genAltCoeff, hmod]
  have hne0 : 2 * (k : ℕ) + 1 ≠ 0 := by omega
  rw [ite_eq_right hne0]
  by_cases htop : 2 * (k : ℕ) + 1 = 2 * a - 1
  · rw [ite_eq_left htop]
    congr 1
    ext
    dsimp only
    omega
  · rw [ite_eq_right htop]
    have hodd : Odd (2 * (k : ℕ) + 1) := ⟨(k : ℕ), rfl⟩
    rw [ite_eq_left hodd]
    congr 1
    ext
    dsimp only
    omega

private lemma genAltCoeff_one_pair {R : Type*} [Ring R] {a : ℕ} (ha : 1 ≤ a)
    (c : Fin a → R) (k : Fin a) :
    genAltCoeff ha c ⟨(2 * (k : ℕ) + 2) % (2 * a), Nat.mod_lt _ (by omega)⟩ = -c k := by
  have hk : (k : ℕ) < a := k.isLt
  by_cases htop : (k : ℕ) = a - 1
  · have hmod : (2 * (k : ℕ) + 2) % (2 * a) = 0 := by
      rw [htop, show 2 * (a - 1) + 2 = 2 * a by omega, Nat.mod_self]
    simp only [genAltCoeff, hmod, ↓reduceIte]
    congr 2
    ext
    exact htop.symm
  · have hlt : 2 * (k : ℕ) + 2 < 2 * a := by omega
    have hmod : (2 * (k : ℕ) + 2) % (2 * a) = 2 * (k : ℕ) + 2 := Nat.mod_eq_of_lt hlt
    simp only [genAltCoeff, hmod]
    have hne0 : 2 * (k : ℕ) + 2 ≠ 0 := by omega
    have hne_top : 2 * (k : ℕ) + 2 ≠ 2 * a - 1 := by omega
    have hnodd : ¬Odd (2 * (k : ℕ) + 2) := by intro ⟨r, hr⟩; omega
    rw [ite_eq_right hne0, ite_eq_right hne_top, ite_eq_right hnodd]
    congr 2
    ext
    dsimp only
    omega

private lemma sum_genAltCoeff_eq_zero {R : Type*} [Ring R] {a : ℕ} (ha : 1 ≤ a)
    (c : Fin a → R) :
    ∑ i : Fin (2 * a), genAltCoeff ha c i = 0 := by
  rw [sum_finTwoMulShift ha (genAltCoeff ha c)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [genAltCoeff_zero_pair ha c k, genAltCoeff_one_pair ha c k, add_neg_cancel]

private lemma sum_twoAArity_mul_genAltCoeff {R : Type*} [Ring R] {a : ℕ} (ha : 1 ≤ a)
    (c : Fin a → R) :
    ∑ i : Fin (2 * a), ((twoAArity a i : R) * genAltCoeff ha c i) =
      2 * (a : R) * c ⟨a - 1, by omega⟩ - ∑ j : Fin a, c j := by
  rw [sum_finTwoMulShift ha (fun i ↦ (twoAArity a i : R) * genAltCoeff ha c i)]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin a)),
      ((twoAArity a ⟨(2 * (k : ℕ) + 1) % (2 * a), Nat.mod_lt _ (by omega)⟩ : R) *
          genAltCoeff ha c ⟨(2 * (k : ℕ) + 1) % (2 * a), Nat.mod_lt _ (by omega)⟩) +
        ((twoAArity a ⟨(2 * (k : ℕ) + 2) % (2 * a), Nat.mod_lt _ (by omega)⟩ : R) *
          genAltCoeff ha c ⟨(2 * (k : ℕ) + 2) % (2 * a), Nat.mod_lt _ (by omega)⟩) =
        (if (k : ℕ) = a - 1 then 2 * (a : R) * c ⟨a - 1, by omega⟩ else 0) - c k := by
    intro k _
    have hk : (k : ℕ) < a := k.isLt
    rw [genAltCoeff_zero_pair ha c k, genAltCoeff_one_pair ha c k]
    have hmod1 : (2 * (k : ℕ) + 1) % (2 * a) = 2 * (k : ℕ) + 1 :=
      Nat.mod_eq_of_lt (by omega)
    by_cases htop : (k : ℕ) = a - 1
    · have hmod2 : (2 * (k : ℕ) + 2) % (2 * a) = 0 := by
        rw [htop, show 2 * (a - 1) + 2 = 2 * a by omega, Nat.mod_self]
      rw [ite_eq_left htop]
      simp only [twoAArity_apply, hmod1, hmod2, zero_add]
      have hkeq : k = ⟨a - 1, by omega⟩ := Fin.ext htop
      rw [← hkeq]
      have h2k : ((2 * (k : ℕ) + 1 + 2 : ℕ) : R) = 2 * (a : R) + 1 := by
        have hnat : 2 * (k : ℕ) + 1 + 2 = 2 * a + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [h2k]
      calc
        (2 * (a : R) + 1) * c k + (2 : R) * -c k
          = 2 * (a : R) * c k + c k - 2 * c k := by
            rw [add_mul, one_mul, mul_neg, sub_eq_add_neg]
        _ = 2 * (a : R) * c k - c k := by
            rw [two_mul (c k)]
            abel
    · have hmod2 : (2 * (k : ℕ) + 2) % (2 * a) = 2 * (k : ℕ) + 2 :=
        Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right htop, zero_sub]
      simp only [twoAArity_apply, hmod1, hmod2]
      have h1 : ((2 * (k : ℕ) + 1 + 2 : ℕ) : R) = 2 * ((k : ℕ) : R) + 3 := by
        rw [show 2 * (k : ℕ) + 1 + 2 = 2 * (k : ℕ) + 3 by omega]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : ((2 * (k : ℕ) + 2 + 2 : ℕ) : R) = 2 * ((k : ℕ) : R) + 4 := by
        rw [show 2 * (k : ℕ) + 2 + 2 = 2 * (k : ℕ) + 4 by omega]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [h1, h2]
      have hdiff : ∀ x : R, (x + 3) * c k + (x + 4) * (-c k) = -c k := fun x ↦ by
        calc
          (x + 3) * c k + (x + 4) * (-c k)
            = (x * c k + 3 * c k) + (-(x * c k) + -(4 * c k)) := by
              rw [add_mul, mul_neg, add_mul, neg_add]
          _ = 3 * c k + -(4 * c k) := by abel
          _ = -c k := by
            rw [show (4 : R) = 3 + 1 by norm_num, add_mul, one_mul, neg_add]
            abel
      exact hdiff (2 * ((k : ℕ) : R))
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  congr 1
  let last : Fin a := ⟨a - 1, by omega⟩
  rw [Finset.sum_eq_single last]
  · simp [last]
  · intro k _ hk_ne
    have hne : (k : ℕ) ≠ a - 1 := fun h ↦ hk_ne (Fin.ext h)
    simp [hne]
  · simp

/-- Generalized $2a$-variate alternating Geode substitution identity (`1 ≤ a`): for any
commutative rings `R`, `S` with `[Algebra R S]`, parameters
$c = (c_1, \dots, c_a) : \mathrm{Fin}\, a \to S$, and series `f : MvPowerSeries τ S` with
`constantCoeff f = 0`,
$$\mathbf{G}[-c_a f, c_1 f, -c_1 f, c_2 f, -c_2 f, \dots, c_{a-1} f, -c_{a-1} f, c_a f]
  = \sum_{n=0}^{\infty} (2 a c_a - c_1 - c_2 - \cdots - c_a)^n f^n.$$ -/
theorem remark_3_4 {R : Type*} [CommRing R] {τ S : Type*} [CommRing S] [Algebra R S]
    {a : ℕ} (ha : 1 ≤ a) (c : Fin a → S) {f : MvPowerSeries τ S}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst (fun i : Fin (2 * a) ↦ genAltCoeff ha c i • f)
        (MvPowerSeries.geodeSeries (twoAArity a) R) =
      PowerSeries.subst f
        (PowerSeries.mk fun n ↦ (2 * (a : S) * c ⟨a - 1, by omega⟩ - ∑ j : Fin a, c j) ^ n) := by
  have h := MvPowerSeries.subst_geodeSeries_eq_geom (R := R) (twoAArity a)
    (genAltCoeff ha c) (sum_genAltCoeff_eq_zero ha c) hf
  rw [sum_twoAArity_mul_genAltCoeff ha c] at h
  exact h

/-- Univariate diagonal form of the generalized $2a$-variate alternating Geode identity
(`1 ≤ a`): under $t_i \mapsto \mathrm{genAltCoeff}(c)_i X$, `geodeSeries` collapses to
$\sum_{n \ge 0} (2 a c_a - c_1 - \cdots - c_a)^n X^n$ over any commutative ring `R`. -/
theorem remark_3_4_diag (R : Type*) [CommRing R] {a : ℕ} (ha : 1 ≤ a) (c : Fin a → R) :
    MvPowerSeries.diagPowerSeries
        (MvPowerSeries.rescale (genAltCoeff ha c)
          (MvPowerSeries.geodeSeries (twoAArity a) R)) =
      PowerSeries.mk fun n ↦ (2 * (a : R) * c ⟨a - 1, by omega⟩ - ∑ j : Fin a, c j) ^ n := by
  have h := MvPowerSeries.diagPowerSeries_rescale_geodeSeries_eq_geom (R := R) (twoAArity a)
    (genAltCoeff ha c) (sum_genAltCoeff_eq_zero ha c)
  rw [sum_twoAArity_mul_genAltCoeff ha c] at h
  exact h

private lemma subst_eq_subst_restrictSeries_rem {τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (s : Finset ℕ+) {g : ℕ+ → MvPowerSeries τ S}
    (hg0 : ∀ k, MvPowerSeries.constantCoeff (g k) = 0)
    (hgsupp : ∀ k, k ∉ s → g k = 0)
    (F : MvPowerSeries ℕ+ R) :
    MvPowerSeries.subst g F =
      MvPowerSeries.subst (fun i : s ↦ g i.1) (MvPowerSeries.restrictSeries s F) := by
  classical
  have ha : MvPowerSeries.HasSubst g :=
    ⟨fun k ↦ by rw [hg0]; exact IsNilpotent.zero, fun d ↦
      s.finite_toSet.subset fun k hk ↦ by
        by_contra hns
        simp [hgsupp k hns] at hk⟩
  have ha' : MvPowerSeries.HasSubst (fun i : s ↦ g i.1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ hg0 i.1
  ext e
  rw [MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst ha']
  let H : (ℕ+ →₀ ℕ) → S := fun d ↦
    MvPowerSeries.coeff d F • MvPowerSeries.coeff e (d.prod fun k m ↦ g k ^ m)
  let emb : (s →₀ ℕ) → (ℕ+ →₀ ℕ) := Finsupp.embDomain (MvPowerSeries.embSub s)
  have hzero : ∀ d : ℕ+ →₀ ℕ, d ∉ Set.range emb → H d = 0 := by
    intro d hd
    have hnsub : ¬ (d.support ⊆ s) := fun hsub ↦
      hd ⟨d.subtypeDomain (· ∈ s), MvPowerSeries.embSub_subtypeDomain hsub⟩
    obtain ⟨k, hk_supp, hk_ns⟩ := Finset.not_subset.mp hnsub
    have hdk : d k ≠ 0 := Finsupp.mem_support_iff.mp hk_supp
    have hprod0 : (d.prod fun k m ↦ g k ^ m) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hk_supp (by rw [hgsupp k hk_ns, zero_pow hdk])
    simp [H, hprod0]
  let eEquiv : (s →₀ ℕ) ≃ Set.range emb :=
    Equiv.ofInjective emb (Finsupp.embDomain_injective (MvPowerSeries.embSub s))
  have hcomp : (∑ᶠ x : Set.range emb, H x.1) = ∑ᶠ u : s →₀ ℕ, H (emb u) :=
    (finsum_comp_equiv eEquiv).symm
  calc
    ∑ᶠ d : ℕ+ →₀ ℕ, H d
      = ∑ᶠ d : ℕ+ →₀ ℕ, ∑ᶠ (_ : d ∈ Set.range emb), H d := by
          refine finsum_congr fun d ↦ ?_
          by_cases hd : d ∈ Set.range emb
          · simp [hd]
          · simp [hd, hzero d hd]
    _ = ∑ᶠ x : Set.range emb, H x.1 := (finsum_subtype_eq_finsum_cond (· ∈ Set.range emb)).symm
    _ = ∑ᶠ u : s →₀ ℕ, H (emb u) := hcomp
    _ = ∑ᶠ u : s →₀ ℕ,
          MvPowerSeries.coeff u (MvPowerSeries.restrictSeries s F) •
            MvPowerSeries.coeff e (u.prod fun i m ↦ g i.1 ^ m) := by
          refine finsum_congr fun u ↦ ?_
          dsimp only [H, emb]
          rw [← MvPowerSeries.coeff_restrictSeries s F u, Finsupp.prod_embDomain]
          rfl

private lemma embDomain_equiv_surjective_rem {σ τ : Type*} (e : σ ≃ τ) :
    Function.Surjective (Finsupp.embDomain e.toEmbedding : (σ →₀ ℕ) → (τ →₀ ℕ)) := by
  intro d
  refine ⟨Finsupp.equivMapDomain e.symm d, ?_⟩
  ext y
  have hex : ∃ a : σ, e.toEmbedding a = y := ⟨e.symm y, e.apply_symm_apply y⟩
  rw [Finsupp.embDomain_apply, dite_eq_left hex, Finsupp.equivMapDomain_apply, e.symm_symm]
  congr 1
  exact hex.choose_spec

private lemma renameEquiv_geodeSeries_rem {σ τ : Type*} [Finite σ] [Finite τ] [Nonempty τ]
    (R : Type*) [CommSemiring R] (e : σ ≃ τ) (p : σ → ℕ) (q : τ → ℕ)
    (hpq : ∀ i : σ, q (e i) = p i) :
    MvPowerSeries.renameEquiv R e (MvPowerSeries.geodeSeries p R) =
      MvPowerSeries.geodeSeries q R := by
  classical
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite τ
  have hnat :
      MvPowerSeries.renameEquiv ℕ e (MvPowerSeries.geodeSeries p ℕ) =
        MvPowerSeries.geodeSeries q ℕ := by
    refine MvPowerSeries.geodeSeries_unique q ?_
    have hhc :
        MvPowerSeries.renameEquiv ℕ e (MvPowerSeries.hyperCatalanSeries p ℕ) =
          MvPowerSeries.hyperCatalanSeries q ℕ := by
      rw [MvPowerSeries.eq_hyperCatalanSeries_of_finite_iff]
      have h0 := congrArg (MvPowerSeries.renameEquiv ℕ e)
        (MvPowerSeries.hyperCatalanSeries_eq_of_finite (R := ℕ) p)
      rw [map_add, map_one, map_sum] at h0
      nth_rw 1 [h0]
      congr 1
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      rw [map_mul, map_pow]
      change MvPowerSeries.rename e (MvPowerSeries.X i) * _ = _
      rw [MvPowerSeries.rename_X, hpq i]
    have h1 := congrArg (MvPowerSeries.renameEquiv ℕ e)
      (MvPowerSeries.hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries (R := ℕ) p)
    rw [map_add, map_one, map_mul, hhc] at h1
    have hlvs :
        MvPowerSeries.renameEquiv ℕ e (MvPowerSeries.linearVarSum σ ℕ) =
          MvPowerSeries.linearVarSum τ ℕ := by
      rw [MvPowerSeries.linearVarSum_eq_sum, MvPowerSeries.linearVarSum_eq_sum, map_sum]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      change MvPowerSeries.rename e (MvPowerSeries.X i) = MvPowerSeries.X (e i)
      exact MvPowerSeries.rename_X e i
    rw [hlvs] at h1
    exact h1
  ext d
  obtain ⟨u, rfl⟩ := embDomain_equiv_surjective_rem e d
  have hnat_u := congrArg (MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)) hnat
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)
      (MvPowerSeries.rename e.toEmbedding (MvPowerSeries.geodeSeries p ℕ)) =
    MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)
      (MvPowerSeries.geodeSeries q ℕ) at hnat_u
  rw [MvPowerSeries.coeff_embDomain_rename e.toEmbedding, MvPowerSeries.coeff_geodeSeries,
    MvPowerSeries.coeff_geodeSeries] at hnat_u
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)
      (MvPowerSeries.rename e.toEmbedding (MvPowerSeries.geodeSeries p R)) =
    MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u) (MvPowerSeries.geodeSeries q R)
  rw [MvPowerSeries.coeff_embDomain_rename e.toEmbedding, MvPowerSeries.coeff_geodeSeries,
    MvPowerSeries.coeff_geodeSeries]
  exact congrArg Nat.cast hnat_u

private lemma subst_renameEquiv_rem {σ τ υ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e : σ ≃ τ) {b : τ → MvPowerSeries υ S} (hb : MvPowerSeries.HasSubst b)
    (F : MvPowerSeries σ R) :
    MvPowerSeries.subst b (MvPowerSeries.renameEquiv R e F) =
      MvPowerSeries.subst (b ∘ e) F := by
  have hb' : MvPowerSeries.HasSubst (b ∘ e) :=
    ⟨fun i ↦ hb.const_coeff (e i), fun d ↦
      (hb.coeff_zero d).preimage e.injective.injOn⟩
  let embEquiv : (σ →₀ ℕ) ≃ (τ →₀ ℕ) :=
    Equiv.ofBijective (Finsupp.embDomain e.toEmbedding)
      ⟨Finsupp.embDomain_injective e.toEmbedding, embDomain_equiv_surjective_rem e⟩
  ext u
  rw [MvPowerSeries.coeff_subst hb, MvPowerSeries.coeff_subst hb', ← finsum_comp_equiv embEquiv]
  refine finsum_congr fun d ↦ ?_
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding d)
      (MvPowerSeries.rename e.toEmbedding F) •
      MvPowerSeries.coeff u ((Finsupp.embDomain e.toEmbedding d).prod fun i m ↦ b i ^ m) = _
  rw [MvPowerSeries.coeff_embDomain_rename e.toEmbedding, Finsupp.prod_embDomain]
  rfl

/-- Countable 1-based Geode series form of compiled Remark 3.5 (`geode.tex:433–438`): for `1 ≤ a`,
parameters $c = (c_1, \dots, c_a) : \mathrm{Fin}\, a \to S$, and `f : MvPowerSeries τ S` with
`constantCoeff f = 0`, substituting $t_k = \mathrm{genAltCoeff}(c)_{k-1} f$ for $1 \le k \le 2a$
and $t_k = 0$ for $k > 2a$ into `geodeSeries R` yields
$$\sum_{n=0}^{\infty} (2 a c_a - c_1 - \cdots - c_a)^n f^n.$$ -/
theorem remark_3_4_geodeSeries {R : Type*} [CommRing R] {τ S : Type*} [CommRing S] [Algebra R S]
    {a : ℕ} (ha : 1 ≤ a) (c : Fin a → S) {f : MvPowerSeries τ S}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst
        (fun k : ℕ+ ↦ if hk : (k : ℕ) ≤ 2 * a then
          genAltCoeff ha c ⟨(k : ℕ) - 1, by have := k.pos; omega⟩ • f else 0)
        (geodeSeries R) =
      PowerSeries.subst f
        (PowerSeries.mk fun n ↦ (2 * (a : S) * c ⟨a - 1, by omega⟩ - ∑ j : Fin a, c j) ^ n) := by
  classical
  let g : ℕ+ → MvPowerSeries τ S :=
    fun k ↦ if hk : (k : ℕ) ≤ 2 * a then
      genAltCoeff ha c ⟨(k : ℕ) - 1, by have := k.pos; omega⟩ • f else 0
  have hg0 : ∀ k, MvPowerSeries.constantCoeff (g k) = 0 := by
    intro k
    by_cases hk : (k : ℕ) ≤ 2 * a
    · simp [g, hk, hf]
    · simp [g, hk]
  let s : Finset ℕ+ :=
    Finset.univ.image (fun i : Fin (2 * a) ↦ (⟨(i : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+))
  have hne_s : Nonempty s :=
    ⟨⟨⟨1, Nat.succ_pos 0⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩⟩
  have hgsupp : ∀ k : ℕ+, k ∉ s → g k = 0 := by
    intro k hks
    have hk : ¬ ((k : ℕ) ≤ 2 * a) := by
      intro hle
      apply hks
      have hkpos : 0 < (k : ℕ) := k.pos
      refine Finset.mem_image.mpr ⟨⟨(k : ℕ) - 1, by omega⟩,
        Finset.mem_univ _, PNat.eq (by dsimp; omega)⟩
    dsimp only [g]
    exact dite_eq_right hk
  rw [subst_eq_subst_restrictSeries_rem s hg0 hgsupp, restrictSeries_geodeSeries s R]
  let eFin : Fin (2 * a) ≃ s :=
    { toFun := fun i ↦ ⟨⟨(i : ℕ) + 1, Nat.succ_pos _⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun k ↦ ⟨(k.1 : ℕ) - 1, by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp k.2
        have := i.isLt
        have hi' : (i : ℕ) + 1 = (k.1 : ℕ) := congrArg PNat.val hi
        omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp)
      right_inv := fun k ↦ by
        have hkpos : 0 < (k.1 : ℕ) := k.1.pos
        exact Subtype.ext (PNat.eq (by dsimp; omega)) }
  have hpq : ∀ i : Fin (2 * a), geodeArity (eFin i).1 = twoAArity a i := fun i ↦ by
    rw [geodeArity_apply, twoAArity_apply]
    dsimp [eFin]
  rw [← renameEquiv_geodeSeries_rem R eFin (twoAArity a) (fun i : s ↦ geodeArity i.1) hpq]
  have hb : MvPowerSeries.HasSubst (fun i : s ↦ g i.1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ hg0 i.1
  rw [subst_renameEquiv_rem eFin hb]
  have hcomp :
      (fun i : s ↦ g i.1) ∘ eFin = fun i : Fin (2 * a) ↦ genAltCoeff ha c i • f := by
    ext i
    have hle : ((eFin i).1 : ℕ) ≤ 2 * a := by
      have := i.isLt
      dsimp [eFin]
      omega
    simp only [Function.comp_apply, g, dite_eq_left hle]
    rfl
  rw [hcomp]
  exact remark_3_4 ha c hf

end Papers.arxiv_2506_17862
