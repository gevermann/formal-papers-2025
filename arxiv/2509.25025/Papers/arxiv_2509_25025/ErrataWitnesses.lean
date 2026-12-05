module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, and Zihan Zhang,
   "Note on a conjecture of Sárközy on special sequences", arXiv:2509.25025,
   https://arxiv.org/abs/2509.25025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.NumberTheory.Equidistribution.IntervalDensity

/-!
# Hypothesis-Sharpness and Statement-Discrepancy Witnesses for arXiv:2509.25025

This module provides self-contained counterexamples under standard Lean axioms documenting three
statement discrepancies in `arXiv:2509.25025` (*Note on a conjecture of Sárközy on special
sequences* by Yuchen Ding, Huixi Li, and Zihan Zhang):

1. **Nonconstant polynomial hypothesis in Weyl's interval-union lemma (`\label{weyl}`)**: at the
   constant polynomial $f = 1 \in \mathbb{Z}[X]$, irrational $\rho = \sqrt{2}$, and open interval
   $J = (0, 1 / 2) \subseteq (0, 1)$, the visit set $\{n \in \mathbb{N} \mid \{\rho f(n)\} \in J\}$
   equals `Set.univ` (asymptotic natural density $1$), whereas
   `MeasureTheory.volume.real J = 1 / 2`.
2. **Positive degree vs. constant positive integer polynomials (`\label{eq-1-1}` and
   `\label{thm1}`)**: at $f = 1 \in \mathbb{Z}[X]$, $k = 2$, and $\alpha = \sqrt{2}$, every
   coefficient $f_i$ for $0 \le i \le \deg f = 0$ is strictly positive ($f_0 = 1 > 0$) and
   $\lfloor 2 \sqrt{2} \rfloor = 2 = f(a_1) + f(a_2)$, so no nonempty $A \subseteq \mathbb{N}$
   avoids $\{\lfloor n \sqrt{2} \rfloor \mid n \in \mathbb{N}\}$ and $A = \mathbb{N}_{>0}$ has upper
   natural density $1 > \frac{1}{2} - \frac{1}{2\sqrt{2}}$ while meeting the Beatty sequence in the
   finite singleton $\{2\}$.
3. **Finite vs. countable open-interval covers in Lebesgue outer measure (`\label{eq:new-1}`)**: the
   dense countable set $E = (0, 1) \cap \mathbb{Q}$ satisfies $E \subseteq (0, 1)$ and
   `MeasureTheory.volume E = 0`, yet every finite cover of $E$ by open intervals $(a_j, b_j)$ has
   total Lebesgue measure at least $1$.

## Main declarations

* `Papers.«arxiv-2509.25025».weyl_const_poly_counterexample`: counterexample to the degree-$0$
  case of `\label{weyl}` at $f = 1$, $\rho = \sqrt{2}$, and $J = (0, 1 / 2)$.
* `Papers.«arxiv-2509.25025».floor_two_mul_sqrt_two`: exact evaluation
  $\lfloor 2\sqrt{2} \rfloor = 2$.
* `Papers.«arxiv-2509.25025».hegyvari_const_poly_counterexample`: no nonempty
  $A \subseteq \mathbb{N}$ satisfies the Beatty-avoidance disjointness property `\label{eq-1-1}`
  at $f = 1$, $k = 2$, $\alpha = \sqrt{2}$.
* `Papers.«arxiv-2509.25025».thm1_const_poly_counterexample`: $A = \mathbb{N}_{>0}$ has upper
  natural density $1 > \frac{1}{2} - \frac{1}{2\sqrt{2}}$, yet at $f = 1$, $k = 2$,
  $\alpha = \sqrt{2}$ its $2$-fold polynomial values meet $\{\lfloor n \sqrt{2} \rfloor \mid
  n \in \mathbb{N}\}$ in a finite set.
* `Papers.«arxiv-2509.25025».outerMeasure_finite_open_cover_counterexample`: $E = (0, 1) \cap
  \mathbb{Q}$ has Lebesgue measure $0$, yet every finite open-interval cover of $E$ has Lebesgue
  measure at least $1$ (so no finite open-interval cover has measure below $1 / 2$).

## Source correspondence

Corresponds to `Sarkozy-conjecture-DLZ.tex` (`arXiv:2509.25025`):

* `\label{weyl}`: `Papers.«arxiv-2509.25025».weyl_const_poly_counterexample`.
* `\label{eq-1-1}`: `Papers.«arxiv-2509.25025».floor_two_mul_sqrt_two`,
  `Papers.«arxiv-2509.25025».hegyvari_const_poly_counterexample`.
* `\label{thm1}`: `Papers.«arxiv-2509.25025».thm1_const_poly_counterexample`.
* `\label{eq:new-1}`: `Papers.«arxiv-2509.25025».outerMeasure_finite_open_cover_counterexample`.

## Formalization notes

Documents statement discrepancies in `\label{weyl}` (requiring $\deg f \ge 1$), `\label{eq-1-1}` and
`\label{thm1}` (requiring $\deg f \ge 1$ alongside nonnegative integer coefficients), and the step
`\label{eq:new-1}` in the proof of `\label{thm1}` (where Lebesgue outer measure yields countable
rather than finite open-interval covers for general subsets of $(0, 1)$).
-/

public section

namespace Papers.arxiv_2509_25025

/-! ### 1. Constant-polynomial counterexample to unrestricted Weyl interval density -/

private lemma one_lt_sqrt_two_and_lt_three_halves : (1 : ℝ) < √2 ∧ √2 < 3 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt zero_le_one]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Counterexample showing why `1 ≤ f.natDegree` is required in Weyl's interval-union density lemma:
for the constant polynomial $f = 1 \in \mathbb{Z}[X]$, irrational $\rho = \sqrt{2}$, and open
interval $J = (0, 1 / 2) \subseteq (0, 1)$, the visit set
$\{n \in \mathbb{N} \mid \{\rho f(n)\} \in J\}$ equals `Set.univ` (hence has asymptotic natural
density $1$) rather than `MeasureTheory.volume.real J` ($= 1 / 2$). -/
theorem weyl_const_poly_counterexample :
    Irrational (√2 : ℝ) ∧
      (Set.Ioo (0 : ℝ) (1 / 2)).OrdConnected ∧
      Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      MeasureTheory.volume.real (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 ∧
      {n : ℕ | Int.fract (√2 * (((1 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ)) ∈
        Set.Ioo (0 : ℝ) (1 / 2)} = Set.univ ∧
      ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | Int.fract (√2 * (((1 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ)) ∈
          Set.Ioo (0 : ℝ) (1 / 2)} 1 ∧
      ¬ ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | Int.fract (√2 * (((1 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ)) ∈
          Set.Ioo (0 : ℝ) (1 / 2)}
        (MeasureTheory.volume.real (Set.Ioo (0 : ℝ) (1 / 2))) := by
  obtain ⟨hgt1, hlt32⟩ := one_lt_sqrt_two_and_lt_three_halves
  have hfloor : ⌊(√2 : ℝ)⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfract : Int.fract (√2 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    rw [Int.fract, hfloor, Int.cast_one]
    exact ⟨by linarith, by linarith⟩
  have hvol : MeasureTheory.volume.real (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 := by
    rw [Real.volume_real_Ioo_of_le (by norm_num), sub_zero]
  have hset :
      {n : ℕ | Int.fract (√2 * (((1 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ)) ∈
        Set.Ioo (0 : ℝ) (1 / 2)} = Set.univ := by
    ext n
    simp only [Polynomial.eval_one, Int.cast_one, mul_one, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    exact hfract
  refine ⟨irrational_sqrt_two, Set.ordConnected_Ioo,
    Set.Ioo_subset_Ioo_right (by norm_num), hvol, hset, ?_, ?_⟩
  · rw [hset]
    exact ProbabilityTheory.hasAsymptoticDensity_univ
  · rw [hset, hvol]
    intro hhalf
    have heq := hhalf.unique ProbabilityTheory.hasAsymptoticDensity_univ
    norm_num at heq

/-! ### 2. Constant-polynomial counterexamples to Beatty avoidance and optimality -/

/-- Exact Beatty evaluation $\lfloor 2\sqrt{2} \rfloor = 2$. -/
theorem floor_two_mul_sqrt_two : ⌊(2 : ℝ) * √2⌋ = (2 : ℤ) := by
  obtain ⟨hgt1, hlt32⟩ := one_lt_sqrt_two_and_lt_three_halves
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- At the constant polynomial $f = 1 \in \mathbb{Z}[X]$, $k = 2$, and $\alpha = \sqrt{2} > 1$,
every coefficient $f_i$ for $0 \le i \le \deg f$ is strictly positive ($f_0 = 1 > 0$), yet no
nonempty subset $A \subseteq \mathbb{N}$ has $2$-fold polynomial sumset disjoint from
$\{\lfloor n \sqrt{2} \rfloor \mid n \in \mathbb{N}\}$ since $f(a) + f(a) = 2 =
\lfloor 2\sqrt{2} \rfloor$. -/
theorem hegyvari_const_poly_counterexample :
    (1 : Polynomial ℤ) ≠ 0 ∧
      (∀ i ≤ (1 : Polynomial ℤ).natDegree, 0 < (1 : Polynomial ℤ).coeff i) ∧
      (∀ i, 0 ≤ (1 : Polynomial ℤ).coeff i) ∧
      (1 : ℝ) < √2 ∧
      Irrational (√2 : ℝ) ∧
      ∀ A : Set ℕ, A.Nonempty →
        ¬ Disjoint
          {m : ℤ | ∃ a : Fin 2 → ℕ, (∀ i, a i ∈ A) ∧
            m = ∑ i, (1 : Polynomial ℤ).eval (a i : ℤ)}
          (Set.range fun n : ℕ ↦ ⌊(n : ℝ) * √2⌋) := by
  obtain ⟨hgt1, _⟩ := one_lt_sqrt_two_and_lt_three_halves
  refine ⟨one_ne_zero, ?_, ?_, hgt1, irrational_sqrt_two, ?_⟩
  · intro i hi
    rw [Polynomial.natDegree_one, Nat.le_zero] at hi
    subst hi
    simp
  · intro i
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  · rintro A ⟨a₀, ha₀⟩ hdisj
    have hmem₁ : (2 : ℤ) ∈ {m : ℤ | ∃ a : Fin 2 → ℕ, (∀ i, a i ∈ A) ∧
        m = ∑ i, (1 : Polynomial ℤ).eval (a i : ℤ)} :=
      ⟨fun _ ↦ a₀, fun _ ↦ ha₀, by simp⟩
    have hmem₂ : (2 : ℤ) ∈ Set.range fun n : ℕ ↦ ⌊(n : ℝ) * √2⌋ :=
      ⟨2, floor_two_mul_sqrt_two⟩
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂

/-- At $f = 1 \in \mathbb{Z}[X]$, $k = 2$, and $\alpha = \sqrt{2}$, the set $A = \mathbb{N}_{>0}$ is
infinite with $\overline{d}(A) = 1 > \frac{1}{2} - \frac{1}{2\sqrt{2}}$, yet its $2$-fold polynomial
values $\{f(a_1) + f(a_2) \mid a_i \in A\} = \{2\}$ meet
$\{\lfloor n \sqrt{2} \rfloor \mid n \in \mathbb{N}\}$ in a finite set, showing that
`1 ≤ f.natDegree` is essential for polynomial Beatty intersection infinitude. -/
theorem thm1_const_poly_counterexample :
    ({n : ℕ | 0 < n} : Set ℕ).Infinite ∧
      (∀ a ∈ ({n : ℕ | 0 < n} : Set ℕ), 0 < a) ∧
      Dynamics.upperNaturalDensity {n : ℕ | 0 < n} = 1 ∧
      1 / (2 : ℝ) - 1 / ((2 : ℝ) * √2) < Dynamics.upperNaturalDensity {n : ℕ | 0 < n} ∧
      ({m : ℤ | ∃ a : Fin 2 → ℕ, (∀ i, a i ∈ ({n : ℕ | 0 < n} : Set ℕ)) ∧
          m = ∑ i, (1 : Polynomial ℤ).eval (a i : ℤ)} ∩
        Set.range fun n : ℕ ↦ ⌊(n : ℝ) * √2⌋).Finite := by
  have heq : ({n : ℕ | 0 < n} : Set ℕ) = Set.univ \ {0} := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  have hd : Dynamics.upperNaturalDensity {n : ℕ | 0 < n} = 1 := by
    rw [heq, Dynamics.upperNaturalDensity_diff_finite Set.univ (Set.finite_singleton 0),
      Dynamics.upperNaturalDensity_univ]
  have hinf : ({n : ℕ | 0 < n} : Set ℕ).Infinite :=
    Dynamics.infinite_of_upperNaturalDensity_pos (hd ▸ one_pos)
  obtain ⟨hgt1, _⟩ := one_lt_sqrt_two_and_lt_three_halves
  have hlt : 1 / (2 : ℝ) - 1 / ((2 : ℝ) * √2) < 1 := by
    have hpos : (0 : ℝ) < 1 / ((2 : ℝ) * √2) := by positivity
    linarith
  refine ⟨hinf, fun _ ha ↦ ha, hd, hd.symm ▸ hlt, ?_⟩
  refine (Set.finite_singleton (2 : ℤ)).subset ?_
  rintro m ⟨⟨a, _, rfl⟩, _⟩
  simp

/-! ### 3. Dense measure-zero counterexample to finite open-interval covers -/

private lemma Icc_zero_one_subset_closure_rat_Ioo :
    Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) := by
  intro x ⟨hx0, hx1⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set u : ℝ := max 0 (x - ε / 2)
  set v : ℝ := min 1 (x + ε / 2)
  have huv : u < v := by
    dsimp only [u, v]
    exact max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨q, huq, hqv⟩ := exists_rat_btwn huv
  have hq0 : (0 : ℝ) < (q : ℝ) := (le_max_left 0 (x - ε / 2)).trans_lt huq
  have hq1 : (q : ℝ) < 1 := hqv.trans_le (min_le_left 1 (x + ε / 2))
  have hq_lo : x - ε / 2 < (q : ℝ) := (le_max_right 0 (x - ε / 2)).trans_lt huq
  have hq_hi : (q : ℝ) < x + ε / 2 := hqv.trans_le (min_le_right 1 (x + ε / 2))
  refine ⟨(q : ℝ), ⟨⟨hq0, hq1⟩, ⟨q, rfl⟩⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma closure_biUnion_finset (S : Finset (Set ℝ)) :
    closure (⋃ I ∈ S, I) = ⋃ I ∈ S, closure I := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert J T hJT ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, closure_union, ih]

private lemma volume_closure_Ioo_diff_eq_zero (a b : ℝ) :
    MeasureTheory.volume (closure (Set.Ioo a b) \ Set.Ioo a b) = 0 := by
  have hsub : closure (Set.Ioo a b) \ Set.Ioo a b ⊆ ({a} : Set ℝ) ∪ {b} := by
    intro x ⟨hx_cl, hx_not⟩
    have hx_icc : x ∈ Set.Icc a b :=
      (isClosed_Icc.closure_subset_iff.mpr Set.Ioo_subset_Icc_self) hx_cl
    rcases eq_or_lt_of_le hx_icc.1 with rfl | hax
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx_icc.2 with rfl | hxb
      · exact Or.inr rfl
      · exact (hx_not ⟨hax, hxb⟩).elim
  refine MeasureTheory.measure_mono_null hsub ?_
  exact MeasureTheory.measure_union_null (MeasureTheory.measure_singleton a)
    (MeasureTheory.measure_singleton b)

/-- Lebesgue outer measure vs. finite open-interval covers: the rational subset
$E = (0, 1) \cap \mathbb{Q} \subseteq (0, 1)$ has Lebesgue measure $0$, yet every finite collection
$S$ of open intervals $(a, b) \subseteq \mathbb{R}$ covering $E$ satisfies both
$1 \le \lambda\bigl(\bigcup_{I \in S} I\bigr)$ in `ℝ≥0∞` and
$1 \le \mathrm{volume.real}\bigl(\bigcup_{I \in S} I\bigr)$ in `ℝ` (in particular, no finite open
interval cover of $E$ has measure strictly below $1 / 2$). -/
theorem outerMeasure_finite_open_cover_counterexample :
    let E : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)
    E ⊆ Set.Ioo (0 : ℝ) 1 ∧
      MeasureTheory.volume E = 0 ∧
      (∀ S : Finset (Set ℝ), (∀ I ∈ S, ∃ a b : ℝ, I = Set.Ioo a b) → E ⊆ ⋃ I ∈ S, I →
        1 ≤ MeasureTheory.volume (⋃ I ∈ S, I) ∧
          1 ≤ MeasureTheory.volume.real (⋃ I ∈ S, I)) ∧
      ¬ ∃ S : Finset (Set ℝ), (∀ I ∈ S, ∃ a b : ℝ, I = Set.Ioo a b) ∧ E ⊆ ⋃ I ∈ S, I ∧
        MeasureTheory.volume (⋃ I ∈ S, I) < ENNReal.ofReal (1 / 2) := by
  set E : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)
  have hE_zero : MeasureTheory.volume E = 0 :=
    MeasureTheory.measure_mono_null Set.inter_subset_right
      ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume)
  have hcover : ∀ S : Finset (Set ℝ), (∀ I ∈ S, ∃ a b : ℝ, I = Set.Ioo a b) → E ⊆ ⋃ I ∈ S, I →
      1 ≤ MeasureTheory.volume (⋃ I ∈ S, I) ∧
        1 ≤ MeasureTheory.volume.real (⋃ I ∈ S, I) := by
    intro S hS hES
    have hcl : Set.Icc (0 : ℝ) 1 ⊆ ⋃ I ∈ S, closure I :=
      Icc_zero_one_subset_closure_rat_Ioo.trans
        ((closure_mono hES).trans_eq (closure_biUnion_finset S))
    have hdecomp : (⋃ I ∈ S, closure I) ⊆ (⋃ I ∈ S, I) ∪ (⋃ I ∈ S, closure I \ I) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨I, hIS, hxI⟩
      by_cases hmem : x ∈ I
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨I, hIS, hmem⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨I, hIS, hxI, hmem⟩)
    have hbd_null : MeasureTheory.volume (⋃ I ∈ S, closure I \ I) = 0 := by
      refine (MeasureTheory.measure_biUnion_null_iff S.countable_toSet).mpr fun I hIS ↦ ?_
      obtain ⟨a, b, rfl⟩ := hS I hIS
      exact volume_closure_Ioo_diff_eq_zero a b
    have hvol_ge : (1 : ENNReal) ≤ MeasureTheory.volume (⋃ I ∈ S, I) := by
      have h1 : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
      calc (1 : ENNReal) = MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := h1.symm
        _ ≤ MeasureTheory.volume ((⋃ I ∈ S, I) ∪ (⋃ I ∈ S, closure I \ I)) :=
            MeasureTheory.measure_mono (hcl.trans hdecomp)
        _ ≤ MeasureTheory.volume (⋃ I ∈ S, I) + MeasureTheory.volume (⋃ I ∈ S, closure I \ I) :=
            MeasureTheory.measure_union_le _ _
        _ = MeasureTheory.volume (⋃ I ∈ S, I) := by rw [hbd_null, add_zero]
    have hvol_lt_top : MeasureTheory.volume (⋃ I ∈ S, I) < ⊤ := by
      refine MeasureTheory.measure_biUnion_lt_top S.finite_toSet fun I hIS ↦ ?_
      obtain ⟨a, b, rfl⟩ := hS I hIS
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hreal_ge : 1 ≤ MeasureTheory.volume.real (⋃ I ∈ S, I) := by
      rw [MeasureTheory.measureReal_def]
      simpa using ENNReal.toReal_mono hvol_lt_top.ne hvol_ge
    exact ⟨hvol_ge, hreal_ge⟩
  refine ⟨Set.inter_subset_left, hE_zero, hcover, ?_⟩
  rintro ⟨S, hS, hES, hlt⟩
  have hge := (hcover S hS hES).1
  have hhalf_lt_one : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  exact not_lt_of_ge hge (hlt.trans hhalf_lt_one)

end Papers.arxiv_2509_25025
