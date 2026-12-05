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

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.Equidistribution.IntervalDensity

/-!
# Sárközy's Conjecture 47, Weyl Interval-Union Density, and Hegyvári's Beatty Construction

This module formalizes the introductory sequence problem of Sárközy (Conjecture 47), the trivial
small-slope Beatty surjectivity regime $0 < \alpha < 1$, the finite-interval-union Weyl
equidistribution density lemma, Hegyvári's construction of positive-density sequences whose $k$-fold
polynomial sumsets avoid the Beatty sequence $\{\lfloor n \alpha \rfloor \mid n \in \mathbb{N}\}$,
and the resulting unconditional refutation of Sárközy's Conjecture 47 in
`arXiv:2509.25025` (*Note on a conjecture of Sárközy on special sequences* by Yuchen Ding, Huixi
Li, and Zihan Zhang).

## Main declarations

* `Papers.«arxiv-2509.25025».SarkozyConjecture47`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_def`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_iff`: Sárközy's Conjecture 47 on solution triples
  for $a b = \lfloor n \alpha \rfloor$ and $a^2 + b^2 = \lfloor n \alpha \rfloor$.
* `Papers.«arxiv-2509.25025».sarkozyConjecture47_mul_eq_iff`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_add_sq_eq_iff`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_iff_inter_infinite`: equivalences between
  infinitely many solution triples $(a, b, n)$ and infinite value-set intersections with the Beatty
  sequence.
* `Papers.«arxiv-2509.25025».exists_int_floor_mul_eq_natCast_of_lt_one`,
  `Papers.«arxiv-2509.25025».beatty_range_eq_univ_of_lt_one`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_of_lt_one`: Beatty surjectivity onto
  $\mathbb{N}$ and trivial validity of both Sárközy equations when $0 < \alpha < 1$.
* `Papers.«arxiv-2509.25025».eval_int_ge_self_of_pos`,
  `Papers.«arxiv-2509.25025».eval_int_pos_of_pos`: lower bound $a \le f(a)$ and positivity
  $0 < f(a)$ at positive integers for nonconstant polynomials with nonnegative integer coefficients.
* `Papers.«arxiv-2509.25025».weyl_equidist_interval_union`,
  `Papers.«arxiv-2509.25025».weyl_equidist_pos_interval_union`: asymptotic natural density of
  fractional-part visits $\{\rho f(n)\} \in \bigcup_{I \in S} I$ for nonconstant
  $f \in \mathbb{Z}[X]$, irrational $\rho$, and finite collections of order-connected subsets of
  $(0, 1)$.
* `Papers.«arxiv-2509.25025».hegyvari_exists_avoiding_beatty`: Hegyvári's construction of an
  infinite subset $A \subseteq \mathbb{N}_{>0}$ of asymptotic natural density
  $\frac{1}{k} - \frac{1}{k \alpha} > 0$ whose $k$-fold polynomial values avoid
  $\{\lfloor n \alpha \rfloor \mid n \in \mathbb{N}\}$.
* `Papers.«arxiv-2509.25025».not_sarkozyConjecture47`: refutation of `SarkozyConjecture47` via
  $k = 2$, $\alpha = \sqrt{2}$, $f(X) = X^2$, and $B = A$.

## Source correspondence

Corresponds to `Sarkozy-conjecture-DLZ.tex` (`arXiv:2509.25025`):

* `\label{conjecture1}`: `Papers.«arxiv-2509.25025».SarkozyConjecture47`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_mul_eq_iff`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_add_sq_eq_iff`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_iff_inter_infinite`,
  `Papers.«arxiv-2509.25025».not_sarkozyConjecture47` (making explicit the standing positivity
  convention $0 < \alpha$ indicated by line 123).
* Line 123 remark ($0 < \alpha < 1$ Beatty surjectivity reduction):
  `Papers.«arxiv-2509.25025».exists_int_floor_mul_eq_natCast_of_lt_one`,
  `Papers.«arxiv-2509.25025».beatty_range_eq_univ_of_lt_one`,
  `Papers.«arxiv-2509.25025».sarkozyConjecture47_of_lt_one`.
* `\label{eq-1-1}`: `Papers.«arxiv-2509.25025».eval_int_ge_self_of_pos`,
  `Papers.«arxiv-2509.25025».eval_int_pos_of_pos`,
  `Papers.«arxiv-2509.25025».hegyvari_exists_avoiding_beatty`.
* `\label{weyl}`: `Papers.«arxiv-2509.25025».weyl_equidist_interval_union`,
  `Papers.«arxiv-2509.25025».weyl_equidist_pos_interval_union`.

## Formalization notes

Two statement discrepancies in the source text are addressed in the formalized signatures (with
counterexample witnesses in `Papers.«arxiv-2509.25025».ErrataWitnesses`):

1. `\label{weyl}` writes $f(x) \in \mathbb{Z}[x]$ without excluding constant polynomials; we add
   `1 ≤ f.natDegree`.
2. `\label{eq-1-1}` describes $f(x)$ in prose as a "polynomial with positive integer coefficients",
   which allows degree-$0$ constants such as $f = 1$ (under both strict and nonzero-coefficient
   readings) and excludes $f(X) = X^2$ needed for `\label{conjecture1}` if read strictly on all
   degrees; we formalize this hypothesis as `1 ≤ f.natDegree` and `∀ i, 0 ≤ f.coeff i`.
-/

public section

namespace Papers.arxiv_2509_25025

/-! ### Sárközy's Conjecture 47 and value-set intersection equivalences -/

/-- Sárközy's Conjecture 47: for any infinite subsets $A, B \subseteq \mathbb{N}$ of positive
integers with positive lower asymptotic densities and any positive irrational number $\alpha > 0$,
both $a b = \lfloor n \alpha \rfloor$ and $a^2 + b^2 = \lfloor n \alpha \rfloor$ admit infinitely
many solution triples $(a, b, n) \in A \times B \times \mathbb{N}$. -/
@[expose] def SarkozyConjecture47 : Prop :=
  ∀ {A B : Set ℕ}, A.Infinite → B.Infinite → (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) →
    0 < ProbabilityTheory.lowerAsymptoticDensity A →
    0 < ProbabilityTheory.lowerAsymptoticDensity B →
    ∀ α : ℝ, 0 < α → Irrational α →
      {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
        (p.1 : ℤ) * (p.2.1 : ℤ) = ⌊(p.2.2 : ℝ) * α⌋}.Infinite ∧
      {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
        (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2 = ⌊(p.2.2 : ℝ) * α⌋}.Infinite

/-- Unfolding equation for `Papers.«arxiv-2509.25025».SarkozyConjecture47`. -/
lemma sarkozyConjecture47_def :
    SarkozyConjecture47 =
      ∀ {A B : Set ℕ}, A.Infinite → B.Infinite → (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) →
        0 < ProbabilityTheory.lowerAsymptoticDensity A →
        0 < ProbabilityTheory.lowerAsymptoticDensity B →
        ∀ α : ℝ, 0 < α → Irrational α →
          {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
            (p.1 : ℤ) * (p.2.1 : ℤ) = ⌊(p.2.2 : ℝ) * α⌋}.Infinite ∧
          {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
            (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2 = ⌊(p.2.2 : ℝ) * α⌋}.Infinite :=
  rfl

/-- Logical unfolding equivalence for `Papers.«arxiv-2509.25025».SarkozyConjecture47`. -/
@[simp, grind =]
lemma sarkozyConjecture47_iff :
    SarkozyConjecture47 ↔
      ∀ {A B : Set ℕ}, A.Infinite → B.Infinite → (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) →
        0 < ProbabilityTheory.lowerAsymptoticDensity A →
        0 < ProbabilityTheory.lowerAsymptoticDensity B →
        ∀ α : ℝ, 0 < α → Irrational α →
          {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
            (p.1 : ℤ) * (p.2.1 : ℤ) = ⌊(p.2.2 : ℝ) * α⌋}.Infinite ∧
          {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
            (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2 = ⌊(p.2.2 : ℝ) * α⌋}.Infinite :=
  Iff.rfl

private lemma nat_le_floor_bound_of_int_floor_eq {α : ℝ} (hα : 0 < α) {n : ℕ} {m : ℤ}
    (hm : ⌊(n : ℝ) * α⌋ = m) :
    n ≤ ⌊((m : ℝ) + 1) / α⌋₊ := by
  have hlt : (n : ℝ) * α < (m : ℝ) + 1 := (Int.floor_eq_iff.mp hm).2
  have hn_lt : (n : ℝ) < ((m : ℝ) + 1) / α := (lt_div_iff₀ hα).mpr hlt
  exact Nat.le_floor hn_lt.le

/-- For subsets $A, B \subseteq \mathbb{N}_{>0}$ and $\alpha > 0$, the multiplicative Beatty
equation $a b = \lfloor n \alpha \rfloor$ has infinitely many solution triples $(a, b, n) \in
A \times B \times \mathbb{N}$ if and only if the product set $\{a b \mid a \in A, b \in B\}$ meets
$\{\lfloor n \alpha \rfloor \mid n \in \mathbb{N}\}$ in an infinite set of integers. -/
theorem sarkozyConjecture47_mul_eq_iff {A B : Set ℕ} (ha : ∀ a ∈ A, 0 < a) (hb : ∀ b ∈ B, 0 < b)
    {α : ℝ} (hα : 0 < α) :
    {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
      (p.1 : ℤ) * (p.2.1 : ℤ) = ⌊(p.2.2 : ℝ) * α⌋}.Infinite ↔
      ({m : ℤ | ∃ a ∈ A, ∃ b ∈ B, m = (a : ℤ) * (b : ℤ)} ∩
        Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋).Infinite := by
  set T : Set (ℕ × ℕ × ℕ) :=
    {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧ (p.1 : ℤ) * (p.2.1 : ℤ) = ⌊(p.2.2 : ℝ) * α⌋}
  set V : Set ℤ :=
    {m : ℤ | ∃ a ∈ A, ∃ b ∈ B, m = (a : ℤ) * (b : ℤ)} ∩ Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋
  refine ⟨fun hT hV_fin ↦ hT ?_, fun hV hT_fin ↦ hV ?_⟩
  · have hsub : T ⊆ ⋃ m ∈ V,
        Set.Iic m.toNat ×ˢ (Set.Iic m.toNat ×ˢ Set.Iic ⌊((m : ℝ) + 1) / α⌋₊) := by
      rintro ⟨a, b, n⟩ ⟨haA, hbB, heq⟩
      set m : ℤ := (a : ℤ) * (b : ℤ)
      have hmV : m ∈ V := ⟨⟨a, haA, b, hbB, rfl⟩, ⟨n, heq.symm⟩⟩
      have ha_pos : 0 < a := ha a haA
      have hb_pos : 0 < b := hb b hbB
      have hm_nat : m.toNat = a * b := by
        have hm_eq : m = ((a * b : ℕ) : ℤ) := by push_cast; rfl
        rw [hm_eq, Int.toNat_natCast]
      have ha_le : a ≤ m.toNat := hm_nat ▸ Nat.le_mul_of_pos_right a hb_pos
      have hb_le : b ≤ m.toNat := hm_nat ▸ Nat.le_mul_of_pos_left b ha_pos
      have hn_le : n ≤ ⌊((m : ℝ) + 1) / α⌋₊ := nat_le_floor_bound_of_int_floor_eq hα heq.symm
      exact Set.mem_biUnion hmV ⟨ha_le, hb_le, hn_le⟩
    exact (hV_fin.biUnion fun m _ ↦ (Set.finite_Iic _).prod
      ((Set.finite_Iic _).prod (Set.finite_Iic _))).subset hsub
  · refine (hT_fin.image fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℤ) * (p.2.1 : ℤ)).subset ?_
    rintro m ⟨⟨a, haA, b, hbB, rfl⟩, ⟨n, hn⟩⟩
    exact ⟨(a, b, n), ⟨haA, hbB, hn.symm⟩, rfl⟩

/-- For any subsets $A, B \subseteq \mathbb{N}$ and $\alpha > 0$, the sum-of-squares Beatty equation
$a^2 + b^2 = \lfloor n \alpha \rfloor$ has infinitely many solution triples $(a, b, n) \in
A \times B \times \mathbb{N}$ if and only if $\{a^2 + b^2 \mid a \in A, b \in B\}$ meets
$\{\lfloor n \alpha \rfloor \mid n \in \mathbb{N}\}$ in an infinite set of integers. -/
theorem sarkozyConjecture47_add_sq_eq_iff {A B : Set ℕ} {α : ℝ} (hα : 0 < α) :
    {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
      (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2 = ⌊(p.2.2 : ℝ) * α⌋}.Infinite ↔
      ({m : ℤ | ∃ a ∈ A, ∃ b ∈ B, m = (a : ℤ) ^ 2 + (b : ℤ) ^ 2} ∩
        Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋).Infinite := by
  set T : Set (ℕ × ℕ × ℕ) :=
    {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧ (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2 = ⌊(p.2.2 : ℝ) * α⌋}
  set V : Set ℤ :=
    {m : ℤ | ∃ a ∈ A, ∃ b ∈ B, m = (a : ℤ) ^ 2 + (b : ℤ) ^ 2} ∩
      Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋
  refine ⟨fun hT hV_fin ↦ hT ?_, fun hV hT_fin ↦ hV ?_⟩
  · have hsub : T ⊆ ⋃ m ∈ V,
        Set.Iic m.toNat ×ˢ (Set.Iic m.toNat ×ˢ Set.Iic ⌊((m : ℝ) + 1) / α⌋₊) := by
      rintro ⟨a, b, n⟩ ⟨haA, hbB, heq⟩
      set m : ℤ := (a : ℤ) ^ 2 + (b : ℤ) ^ 2
      have hmV : m ∈ V := ⟨⟨a, haA, b, hbB, rfl⟩, ⟨n, heq.symm⟩⟩
      have hm_nat : m.toNat = a ^ 2 + b ^ 2 := by
        have hm_eq : m = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) := by push_cast; rfl
        rw [hm_eq, Int.toNat_natCast]
      have ha_le : a ≤ m.toNat := by nlinarith [hm_nat]
      have hb_le : b ≤ m.toNat := by nlinarith [hm_nat]
      have hn_le : n ≤ ⌊((m : ℝ) + 1) / α⌋₊ := nat_le_floor_bound_of_int_floor_eq hα heq.symm
      exact Set.mem_biUnion hmV ⟨ha_le, hb_le, hn_le⟩
    exact (hV_fin.biUnion fun m _ ↦ (Set.finite_Iic _).prod
      ((Set.finite_Iic _).prod (Set.finite_Iic _))).subset hsub
  · refine (hT_fin.image fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2).subset ?_
    rintro m ⟨⟨a, haA, b, hbB, rfl⟩, ⟨n, hn⟩⟩
    exact ⟨(a, b, n), ⟨haA, hbB, hn.symm⟩, rfl⟩

/-- Equivalent formulation of `Papers.«arxiv-2509.25025».SarkozyConjecture47` in terms of
infinite value-set intersections with the Beatty sequence
$\{\lfloor n \alpha \rfloor \mid n \in \mathbb{N}\}$. -/
theorem sarkozyConjecture47_iff_inter_infinite :
    SarkozyConjecture47 ↔
      ∀ {A B : Set ℕ}, A.Infinite → B.Infinite → (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) →
        0 < ProbabilityTheory.lowerAsymptoticDensity A →
        0 < ProbabilityTheory.lowerAsymptoticDensity B →
        ∀ α : ℝ, 0 < α → Irrational α →
          ({m : ℤ | ∃ a ∈ A, ∃ b ∈ B, m = (a : ℤ) * (b : ℤ)} ∩
            Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋).Infinite ∧
          ({m : ℤ | ∃ a ∈ A, ∃ b ∈ B, m = (a : ℤ) ^ 2 + (b : ℤ) ^ 2} ∩
            Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋).Infinite := by
  rw [sarkozyConjecture47_iff]
  refine ⟨fun h {A B} hAi hBi ha hb hdA hdB α hα hαi ↦ ?_,
    fun h {A B} hAi hBi ha hb hdA hdB α hα hαi ↦ ?_⟩
  · obtain ⟨hmul, hsq⟩ := h hAi hBi ha hb hdA hdB α hα hαi
    exact ⟨(sarkozyConjecture47_mul_eq_iff ha hb hα).mp hmul,
      (sarkozyConjecture47_add_sq_eq_iff hα).mp hsq⟩
  · obtain ⟨hmul, hsq⟩ := h hAi hBi ha hb hdA hdB α hα hαi
    exact ⟨(sarkozyConjecture47_mul_eq_iff ha hb hα).mpr hmul,
      (sarkozyConjecture47_add_sq_eq_iff hα).mpr hsq⟩

/-! ### Small-slope Beatty surjectivity (`0 < α < 1`) -/

/-- If $0 < \alpha < 1$, then every nonnegative integer $(m : \mathbb{Z})$ ($m \in \mathbb{N}$) is
attained as $\lfloor n \alpha \rfloor$ for some $n \in \mathbb{N}$. -/
theorem exists_int_floor_mul_eq_natCast_of_lt_one {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (m : ℕ) :
    ∃ n : ℕ, ⌊(n : ℝ) * α⌋ = (m : ℤ) := by
  refine ⟨⌈(m : ℝ) / α⌉₊, Int.floor_eq_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Int.cast_natCast]
    have hle : (m : ℝ) / α ≤ (⌈(m : ℝ) / α⌉₊ : ℝ) := Nat.le_ceil _
    calc (m : ℝ) = (m : ℝ) / α * α := (div_mul_cancel₀ (m : ℝ) hα_pos.ne').symm
      _ ≤ (⌈(m : ℝ) / α⌉₊ : ℝ) * α := mul_le_mul_of_nonneg_right hle hα_pos.le
  · rw [Int.cast_natCast]
    have hlt : (⌈(m : ℝ) / α⌉₊ : ℝ) < (m : ℝ) / α + 1 := Nat.ceil_lt_add_one (by positivity)
    calc (⌈(m : ℝ) / α⌉₊ : ℝ) * α < ((m : ℝ) / α + 1) * α := mul_lt_mul_of_pos_right hlt hα_pos
      _ = (m : ℝ) + α := by rw [add_mul, div_mul_cancel₀ _ hα_pos.ne', one_mul]
      _ < (m : ℝ) + 1 := by linarith

/-- If $0 < \alpha < 1$, then the natural-number Beatty sequence
$n \mapsto \lfloor n \alpha \rfloor_+$ is surjective onto $\mathbb{N}$. -/
theorem beatty_range_eq_univ_of_lt_one {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    Set.range (fun n : ℕ ↦ ⌊(n : ℝ) * α⌋₊) = Set.univ := by
  refine Set.eq_univ_of_forall fun m ↦ ?_
  obtain ⟨n, hn⟩ := exists_int_floor_mul_eq_natCast_of_lt_one hα_pos hα_lt m
  refine ⟨n, ?_⟩
  have hcast : (⌊(n : ℝ) * α⌋₊ : ℤ) = ⌊(n : ℝ) * α⌋ := Int.natCast_floor_eq_floor (by positivity)
  exact Int.ofNat.inj (hcast.trans hn)

/-- In the small-slope regime $0 < \alpha < 1$, for any infinite subsets $A, B \subseteq \mathbb{N}$
both $a b = \lfloor n \alpha \rfloor$ and $a^2 + b^2 = \lfloor n \alpha \rfloor$ have infinitely
many solution triples $(a, b, n) \in A \times B \times \mathbb{N}$. -/
theorem sarkozyConjecture47_of_lt_one {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) :
    {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
      (p.1 : ℤ) * (p.2.1 : ℤ) = ⌊(p.2.2 : ℝ) * α⌋}.Infinite ∧
    {p : ℕ × ℕ × ℕ | p.1 ∈ A ∧ p.2.1 ∈ B ∧
      (p.1 : ℤ) ^ 2 + (p.2.1 : ℤ) ^ 2 = ⌊(p.2.2 : ℝ) * α⌋}.Infinite := by
  obtain ⟨b, hbB⟩ := hB.nonempty
  have hfloor : ∀ m : ℕ, ∃ n : ℕ, ⌊(n : ℝ) * α⌋ = (m : ℤ) :=
    exists_int_floor_mul_eq_natCast_of_lt_one hα_pos hα_lt
  constructor
  · let g : ℕ → ℕ × ℕ × ℕ := fun a ↦ (a, b, (hfloor (a * b)).choose)
    have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ congrArg Prod.fst h
    refine (hA.image hg_inj.injOn).mono ?_
    rintro _ ⟨a, haA, rfl⟩
    refine ⟨haA, hbB, ?_⟩
    exact ((Nat.cast_mul a b).symm).trans (hfloor (a * b)).choose_spec.symm
  · let g : ℕ → ℕ × ℕ × ℕ := fun a ↦ (a, b, (hfloor (a ^ 2 + b ^ 2)).choose)
    have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ congrArg Prod.fst h
    refine (hA.image hg_inj.injOn).mono ?_
    rintro _ ⟨a, haA, rfl⟩
    refine ⟨haA, hbB, ?_⟩
    have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    exact hcast.trans (hfloor (a ^ 2 + b ^ 2)).choose_spec.symm

/-! ### Nonconstant integer polynomials with nonnegative coefficients -/

/-- If $f \in \mathbb{Z}[X]$ has degree at least $1$ and nonnegative coefficients, then
$a \le f(a)$ for every positive integer $a > 0$. -/
theorem eval_int_ge_self_of_pos {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree)
    (hf_nonneg : ∀ i, 0 ≤ f.coeff i) {a : ℕ} (ha : 0 < a) :
    (a : ℤ) ≤ f.eval (a : ℤ) := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hf_deg
  have hlead_ne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlead_pos : 1 ≤ f.coeff f.natDegree := by
    have h0 : 0 ≤ f.coeff f.natDegree := hf_nonneg f.natDegree
    omega
  have ha_one : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have ha_pow : (a : ℤ) ≤ (a : ℤ) ^ f.natDegree := by
    simpa only [pow_one] using pow_le_pow_right₀ ha_one hf_deg
  have hterm : f.coeff f.natDegree * (a : ℤ) ^ f.natDegree ≤ f.eval (a : ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.single_le_sum (f := fun i : ℕ ↦ f.coeff i * (a : ℤ) ^ i)
      (fun i _ ↦ mul_nonneg (hf_nonneg i) (pow_nonneg (by positivity) i))
      (Finset.mem_range.mpr (Nat.lt_succ_self f.natDegree))
  calc (a : ℤ) ≤ (a : ℤ) ^ f.natDegree := ha_pow
    _ = 1 * (a : ℤ) ^ f.natDegree := (one_mul _).symm
    _ ≤ f.coeff f.natDegree * (a : ℤ) ^ f.natDegree :=
        mul_le_mul_of_nonneg_right hlead_pos (pow_nonneg (by omega) f.natDegree)
    _ ≤ f.eval (a : ℤ) := hterm

/-- If $f \in \mathbb{Z}[X]$ has degree at least $1$ and nonnegative coefficients, then
$0 < f(a)$ for every positive integer $a > 0$. -/
theorem eval_int_pos_of_pos {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree)
    (hf_nonneg : ∀ i, 0 ≤ f.coeff i) {a : ℕ} (ha : 0 < a) :
    0 < f.eval (a : ℤ) :=
  lt_of_lt_of_le (by exact_mod_cast ha) (eval_int_ge_self_of_pos hf_deg hf_nonneg ha)

/-! ### Weyl's equidistribution density on finite unions of intervals -/

/-- Weyl's equidistribution density theorem for integer polynomials on finite unions of intervals in
$(0, 1)$: if $f \in \mathbb{Z}[X]$ has $\deg f \ge 1$, $\rho \in \mathbb{R}$ is irrational, and $S$
is a finite collection of order-connected subsets of $(0, 1)$, then
$\{n \in \mathbb{N} \mid \{\rho f(n)\} \in \bigcup_{I \in S} I\}$ has asymptotic natural density
`MeasureTheory.volume.real (⋃ I ∈ S, I)`. -/
theorem weyl_equidist_interval_union {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) {ρ : ℝ}
    (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo f hf_deg hρ hS

/-- Positive-integer ($0 < n$) specialization of
`Papers.«arxiv-2509.25025».weyl_equidist_interval_union`. -/
theorem weyl_equidist_pos_interval_union {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) {ρ : ℝ}
    (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion_Ioo f hf_deg hρ hS

/-! ### Hegyvári's Beatty-avoiding sequence construction and refutation of Conjecture 47 -/

/-- Hegyvári's Beatty-avoiding sequence theorem: for any irrational $\alpha > 1$, integer $k \ge 2$,
and polynomial $f \in \mathbb{Z}[X]$ with $\deg f \ge 1$ and nonnegative coefficients, the target
density $\frac{1}{k} - \frac{1}{k \alpha}$ is strictly positive and there exists an infinite subset
$A \subseteq \mathbb{N}_{>0}$ of asymptotic natural density $\frac{1}{k} - \frac{1}{k \alpha}$ whose
$k$-fold polynomial sumset is disjoint from $\{\lfloor n \alpha \rfloor \mid n \in \mathbb{N}\}$. -/
theorem hegyvari_exists_avoiding_beatty {α : ℝ} (hα_gt : 1 < α) (hα_irr : Irrational α) {k : ℕ}
    (hk : 2 ≤ k) {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree)
    (hf_nonneg : ∀ i, 0 ≤ f.coeff i) :
    0 < 1 / (k : ℝ) - 1 / ((k : ℝ) * α) ∧
      ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
        ProbabilityTheory.HasAsymptoticDensity A (1 / (k : ℝ) - 1 / ((k : ℝ) * α)) ∧
        Disjoint {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)}
          (Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set d : ℝ := 1 / (k : ℝ) - 1 / ((k : ℝ) * α)
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hk_pos (lt_mul_of_one_lt_right hk_pos hα_gt))
  have hd_lt_one : d < 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1k : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    have hpos2 : 0 < 1 / ((k : ℝ) * α) := by positivity
    dsimp only [d]
    linarith
  refine ⟨hd_pos, ?_⟩
  set J : Set ℝ := Set.Ioo 0 d
  set A : Set ℕ := {a : ℕ | 0 < a ∧ Int.fract ((1 / α) * (↑(f.eval (a : ℤ)) : ℝ)) ∈ J}
  have hρ_irr : Irrational (1 / α) := by
    rw [one_div]
    exact hα_irr.inv
  have hJ_ord : ∀ I ∈ ({J} : Finset (Set ℝ)), I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro I hI
    rw [Finset.mem_singleton.mp hI]
    exact ⟨Set.ordConnected_Ioo, Set.Ioo_subset_Ioo_right hd_lt_one.le⟩
  have hdens_raw := weyl_equidist_pos_interval_union hf_deg hρ_irr hJ_ord
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at hdens_raw
  rw [show MeasureTheory.volume.real J = d by
    dsimp only [J]
    rw [Real.volume_real_Ioo_of_le hd_pos.le, sub_zero]] at hdens_raw
  have hA_inf : A.Infinite := hdens_raw.infinite_of_pos hd_pos
  refine ⟨A, hA_inf, fun a ha ↦ ha.1, hdens_raw, Set.disjoint_left.mpr ?_⟩
  rintro S ⟨a, haA, rfl⟩ ⟨n, hn⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let x : Fin k → ℝ := fun i ↦ (1 / α) * (↑(f.eval (a i : ℤ)) : ℝ)
  let m : Fin k → ℕ := fun i ↦ ⌊x i⌋₊
  have hx_nonneg : ∀ i : Fin k, 0 ≤ x i := fun i ↦ by
    have hf_pos : 0 < f.eval (a i : ℤ) := eval_int_pos_of_pos hf_deg hf_nonneg (haA i).1
    have hf_real : (0 : ℝ) ≤ (↑(f.eval (a i : ℤ)) : ℝ) := by exact_mod_cast hf_pos.le
    exact mul_nonneg (by positivity) hf_real
  have hx_decomp : ∀ i : Fin k, (m i : ℝ) + Int.fract (x i) = x i := fun i ↦ by
    have hm_int : ((m i : ℤ) : ℝ) = (⌊x i⌋ : ℝ) := by
      exact_mod_cast Int.natCast_floor_eq_floor (hx_nonneg i)
    rw [← Int.cast_natCast, hm_int]
    exact Int.floor_add_fract (x i)
  have hsum_x : ∑ i : Fin k, x i = ((∑ i : Fin k, f.eval (a i : ℤ) : ℤ) : ℝ) / α := by
    dsimp only [x]
    rw [← Finset.mul_sum, Int.cast_sum, one_div, inv_mul_eq_div]
  have hfloor_iff := Int.floor_eq_iff.mp hn
  have hn_ge : ((∑ i : Fin k, f.eval (a i : ℤ) : ℤ) : ℝ) / α ≤ (n : ℝ) :=
    (div_le_iff₀ hα_pos).mpr hfloor_iff.1
  have hn_lt : (n : ℝ) < ((∑ i : Fin k, f.eval (a i : ℤ) : ℤ) : ℝ) / α + 1 / α := by
    rw [← add_div]
    exact (lt_div_iff₀ hα_pos).mpr hfloor_iff.2
  have hsum_decomp : ((∑ i : Fin k, m i : ℕ) : ℝ) + ∑ i : Fin k, Int.fract (x i) =
      ((∑ i : Fin k, f.eval (a i : ℤ) : ℤ) : ℝ) / α := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hx_decomp i,
      hsum_x]
  have hfract_pos : 0 < ∑ i : Fin k, Int.fract (x i) :=
    Finset.sum_pos (fun i _ ↦ (haA i).2.1) Finset.univ_nonempty
  have hfract_lt : ∑ i : Fin k, Int.fract (x i) < (k : ℝ) * d := by
    calc ∑ i : Fin k, Int.fract (x i) < ∑ _i : Fin k, d :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (haA i).2.2
      _ = (k : ℝ) * d := by simp [nsmul_eq_mul]
  have hkd : (k : ℝ) * d + 1 / α = 1 := by
    dsimp only [d]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hα_ne : α ≠ 0 := hα_pos.ne'
    field_simp
    ring
  have hlo_real : ((∑ i : Fin k, m i : ℕ) : ℝ) < (n : ℝ) := by linarith
  have hhi_real : (n : ℝ) < (((∑ i : Fin k, m i) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hlo_nat : ∑ i : Fin k, m i < n := Nat.cast_lt.mp hlo_real
  have hhi_nat : n < (∑ i : Fin k, m i) + 1 := Nat.cast_lt.mp hhi_real
  omega

/-- Refutation of Sárközy's Conjecture 47 (`Papers.«arxiv-2509.25025».SarkozyConjecture47`):
instantiating Hegyvári's construction at $\alpha = \sqrt{2}$, $k = 2$, $f(X) = X^2$, and $B = A$
yields an infinite subset $A \subseteq \mathbb{N}_{>0}$ with positive lower asymptotic density
$\frac{1}{2} - \frac{1}{2\sqrt{2}} > 0$ for which $a^2 + b^2 = \lfloor n \sqrt{2} \rfloor$ has no
solutions with $a, b \in A$ and $n \in \mathbb{N}$. -/
theorem not_sarkozyConjecture47 : ¬ SarkozyConjecture47 := by
  intro hconj
  have hsqrt_gt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsqrt_pos : (0 : ℝ) < √2 := zero_lt_one.trans hsqrt_gt
  set f : Polynomial ℤ := Polynomial.X ^ 2
  have hf_deg : 1 ≤ f.natDegree := by
    dsimp only [f]
    simp
  have hf_nonneg : ∀ i, 0 ≤ f.coeff i := fun i ↦ by
    dsimp only [f]
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  obtain ⟨hd_pos, A, hA_inf, hA_pos, hA_dens, hA_disj⟩ :=
    hegyvari_exists_avoiding_beatty hsqrt_gt irrational_sqrt_two (le_refl 2) hf_deg hf_nonneg
  have hA_low_pos : 0 < ProbabilityTheory.lowerAsymptoticDensity A := by
    rwa [hA_dens.lowerAsymptoticDensity_eq]
  have hsq_inf :=
    (hconj hA_inf hA_inf hA_pos hA_pos hA_low_pos hA_low_pos √2 hsqrt_pos irrational_sqrt_two).2
  obtain ⟨⟨a₁, a₂, n⟩, ha₁, ha₂, heq⟩ := hsq_inf.nonempty
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then a₁ else a₂
  have ha_mem : ∀ i : Fin 2, a i ∈ A := fun i ↦ by
    dsimp only [a]
    split_ifs
    · exact ha₁
    · exact ha₂
  have ha_sum : (a₁ : ℤ) ^ 2 + (a₂ : ℤ) ^ 2 = ∑ i : Fin 2, f.eval (a i : ℤ) := by
    dsimp only [a, f]
    simp [Fin.sum_univ_two]
  exact Set.disjoint_left.mp hA_disj ⟨a, ha_mem, ha_sum⟩ ⟨n, heq.symm⟩

end Papers.arxiv_2509_25025
