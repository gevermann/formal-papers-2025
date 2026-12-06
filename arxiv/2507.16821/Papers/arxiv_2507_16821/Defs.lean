module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Imbalance Prime
   Sieving: Every Prime Gap Is a Result of a Möbius Imbalance Obstruction", arXiv:2507.16821
   (v1), https://arxiv.org/abs/2507.16821v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imbalance Metric and Möbius Conjugate Definitions (`arXiv:2507.16821v1`)

Core definitions and algebraic identities for the imbalance function
$\delta(p, q) = |p - q| / (p + q)$, its Möbius conjugate
$\mu(\delta) = (1 - \delta) / (1 + \delta)$, and the set $\mathcal{I}$ of prime imbalances from
Section 2 of Bilokon (2025).

## Main declarations

- `Papers.arxiv_2507_16821.imbalanceReal`: real-valued imbalance $|x - y| / (x + y)$.
- `Papers.arxiv_2507_16821.imbalanceRat`: rational-valued imbalance $|x - y| / (x + y)$.
- `Papers.arxiv_2507_16821.imbalanceNat`: rational imbalance of two natural numbers.
- `Papers.arxiv_2507_16821.imbalancePrime`: rational imbalance of two primes in `Nat.Primes`.
- `Papers.arxiv_2507_16821.mobiusConjReal`: real Möbius conjugate
  $(1 - \delta) / (1 + \delta)$.
- `Papers.arxiv_2507_16821.mobiusConjRat`: rational Möbius conjugate
  $(1 - \delta) / (1 + \delta)$.
- `Papers.arxiv_2507_16821.primeImbalanceSet`: set $\mathcal{I} \subseteq \mathbb{Q}$ of prime
  imbalances.
- `Papers.arxiv_2507_16821.imbalanceReal_scale_invariant`: scale invariance
  $\delta(\alpha x, \alpha y) = \delta(x, y)$ for $\alpha > 0$.
- `Papers.arxiv_2507_16821.imbalanceReal_semiprime`: semiprime triangle identity
  $\delta(pq, q^2) = \delta(p^2, pq) = \delta(p, q)$.

## Source correspondence

- Definition 1 (`main.tex:50-56`): `imbalanceReal`, `imbalanceRat`, `imbalanceNat`,
  `imbalancePrime`.
- Definition 2 (`main.tex:93-99`): `mobiusConjReal`, `mobiusConjRat`.
- Proposition 1 (`main.tex:104-109`): `imbalanceReal_scale_invariant`.
- Semiprime identity (`main.tex:114`): `imbalanceReal_semiprime`.
- Proposition 2 setup (`main.tex:166`): `primeImbalanceSet`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 2 and the Euclidean-plane
norm remark.
-/

namespace Papers.arxiv_2507_16821

public section

/-! ### Imbalance definitions and basic properties -/

/-- The real-valued imbalance $\delta_{\mathbb{R}}(x, y) = |x - y| / (x + y)$. -/
@[nolint defsWithUnderscore]
noncomputable def imbalanceReal (x y : ℝ) : ℝ :=
  |x - y| / (x + y)

theorem imbalanceReal_def (x y : ℝ) :
    imbalanceReal x y = |x - y| / (x + y) := by
  simp [imbalanceReal]

@[simp]
theorem imbalanceReal_self (x : ℝ) : imbalanceReal x x = 0 := by
  simp [imbalanceReal]

theorem imbalanceReal_comm (x y : ℝ) : imbalanceReal x y = imbalanceReal y x := by
  simp [imbalanceReal, abs_sub_comm, add_comm]

theorem imbalanceReal_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ imbalanceReal x y := by
  rw [imbalanceReal_def]
  positivity

theorem imbalanceReal_lt_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    imbalanceReal x y < 1 := by
  rw [imbalanceReal_def, div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

theorem imbalanceReal_mem_Ico {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    imbalanceReal x y ∈ Set.Ico 0 1 :=
  ⟨imbalanceReal_nonneg hx.le hy.le, imbalanceReal_lt_one hx hy⟩

theorem imbalanceReal_of_le {x y : ℝ} (hyx : y ≤ x) :
    imbalanceReal x y = (x - y) / (x + y) := by
  rw [imbalanceReal_def, abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- Scale invariance of the real imbalance:
$\delta_{\mathbb{R}}(\alpha x, \alpha y) = \delta_{\mathbb{R}}(x, y)$ for $\alpha > 0$. -/
theorem imbalanceReal_scale_invariant {α x y : ℝ} (hα : 0 < α) :
    imbalanceReal (α * x) (α * y) = imbalanceReal x y := by
  rw [imbalanceReal_def, imbalanceReal_def, ← mul_sub, abs_mul, abs_of_pos hα, ← mul_add,
    mul_div_mul_left _ _ hα.ne']

/-- Semiprime imbalance identity: for positive reals $p, q$, the imbalances $\delta(pq, q^2)$,
$\delta(p^2, pq)$, and $\delta(p, q)$ all coincide. -/
theorem imbalanceReal_semiprime {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    imbalanceReal (p * q) (q ^ 2) = imbalanceReal (p ^ 2) (p * q) ∧
      imbalanceReal (p ^ 2) (p * q) = imbalanceReal p q := by
  have h1 : imbalanceReal (p * q) (q ^ 2) = imbalanceReal p q := by
    have hmul : imbalanceReal (q * p) (q * q) = imbalanceReal p q :=
      imbalanceReal_scale_invariant hq
    simpa [mul_comm, sq] using hmul
  have h2 : imbalanceReal (p ^ 2) (p * q) = imbalanceReal p q := by
    have hmul : imbalanceReal (p * p) (p * q) = imbalanceReal p q :=
      imbalanceReal_scale_invariant hp
    simpa [sq] using hmul
  exact ⟨h1.trans h2.symm, h2⟩

/-- The rational-valued imbalance $\delta_{\mathbb{Q}}(x, y) = |x - y| / (x + y)$. -/
@[nolint defsWithUnderscore]
def imbalanceRat (x y : ℚ) : ℚ :=
  |x - y| / (x + y)

theorem imbalanceRat_def (x y : ℚ) :
    imbalanceRat x y = |x - y| / (x + y) := by
  simp [imbalanceRat]

@[simp]
theorem imbalanceRat_self (x : ℚ) : imbalanceRat x x = 0 := by
  simp [imbalanceRat]

theorem imbalanceRat_comm (x y : ℚ) : imbalanceRat x y = imbalanceRat y x := by
  simp [imbalanceRat, abs_sub_comm, add_comm]

theorem imbalanceRat_nonneg {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ imbalanceRat x y := by
  rw [imbalanceRat_def]
  positivity

theorem imbalanceRat_lt_one {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    imbalanceRat x y < 1 := by
  rw [imbalanceRat_def, div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

theorem imbalanceRat_mem_Ico {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    imbalanceRat x y ∈ Set.Ico 0 1 :=
  ⟨imbalanceRat_nonneg hx.le hy.le, imbalanceRat_lt_one hx hy⟩

theorem imbalanceRat_of_le {x y : ℚ} (hyx : y ≤ x) :
    imbalanceRat x y = (x - y) / (x + y) := by
  rw [imbalanceRat_def, abs_of_nonneg (sub_nonneg.mpr hyx)]

@[simp]
theorem cast_imbalanceRat (x y : ℚ) :
    (imbalanceRat x y : ℝ) = imbalanceReal (x : ℝ) (y : ℝ) := by
  simp [imbalanceRat, imbalanceReal]

/-- The rational-valued imbalance $\delta(p, q) = |p - q| / (p + q)$ on natural numbers. -/
@[nolint defsWithUnderscore]
def imbalanceNat (p q : ℕ) : ℚ :=
  imbalanceRat (p : ℚ) (q : ℚ)

theorem imbalanceNat_def (p q : ℕ) :
    imbalanceNat p q = |(p : ℚ) - (q : ℚ)| / ((p : ℚ) + (q : ℚ)) := by
  simp [imbalanceNat, imbalanceRat]

@[simp]
theorem imbalanceNat_self (p : ℕ) : imbalanceNat p p = 0 :=
  imbalanceRat_self (p : ℚ)

theorem imbalanceNat_comm (p q : ℕ) : imbalanceNat p q = imbalanceNat q p :=
  imbalanceRat_comm (p : ℚ) (q : ℚ)

theorem imbalanceNat_nonneg (p q : ℕ) : 0 ≤ imbalanceNat p q :=
  imbalanceRat_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)

theorem imbalanceNat_lt_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    imbalanceNat p q < 1 :=
  imbalanceRat_lt_one (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)

theorem imbalanceNat_of_le {p q : ℕ} (hqp : q ≤ p) :
    imbalanceNat p q = ((p : ℚ) - (q : ℚ)) / ((p : ℚ) + (q : ℚ)) :=
  imbalanceRat_of_le (Nat.cast_le.mpr hqp)

/-- The rational-valued imbalance $\delta_{\mathbb{P}}(p, q) = |p - q| / (p + q)$ on primes. -/
@[nolint defsWithUnderscore]
def imbalancePrime (p q : Nat.Primes) : ℚ :=
  imbalanceNat p.1 q.1

theorem imbalancePrime_def (p q : Nat.Primes) :
    imbalancePrime p q = imbalanceNat p.1 q.1 := by
  simp [imbalancePrime]

@[simp]
theorem imbalancePrime_self (p : Nat.Primes) : imbalancePrime p p = 0 :=
  imbalanceNat_self p.1

theorem imbalancePrime_comm (p q : Nat.Primes) :
    imbalancePrime p q = imbalancePrime q p :=
  imbalanceNat_comm p.1 q.1

theorem imbalancePrime_nonneg (p q : Nat.Primes) : 0 ≤ imbalancePrime p q :=
  imbalanceNat_nonneg p.1 q.1

theorem imbalancePrime_lt_one (p q : Nat.Primes) : imbalancePrime p q < 1 :=
  imbalanceNat_lt_one p.2.pos q.2.pos

/-! ### Möbius conjugate definitions and properties -/

/-- The real-valued Möbius conjugate $\mu(\delta) = (1 - \delta) / (1 + \delta)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobiusConjReal (δ : ℝ) : ℝ :=
  (1 - δ) / (1 + δ)

theorem mobiusConjReal_def (δ : ℝ) :
    mobiusConjReal δ = (1 - δ) / (1 + δ) := by
  simp [mobiusConjReal]

theorem mobiusConjReal_involutive {δ : ℝ} (hδ : δ ≠ -1) :
    mobiusConjReal (mobiusConjReal δ) = δ := by
  rw [mobiusConjReal_def, mobiusConjReal_def]
  have h1 : (1 : ℝ) + δ ≠ 0 := by
    intro h
    apply hδ
    linarith
  have h2 : (1 : ℝ) + (1 - δ) / (1 + δ) ≠ 0 := by
    rw [one_add_div h1]
    exact div_ne_zero (by linarith) h1
  field_simp
  ring

theorem mobiusConjReal_mem_Ioo {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    mobiusConjReal δ ∈ Set.Ioo 0 1 := by
  rw [mobiusConjReal_def, Set.mem_Ioo]
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- The Möbius conjugate $\mu$ maps $(0, 1)$ bijectively onto itself. -/
theorem mobiusConjReal_bijOn_Ioo :
    Set.BijOn mobiusConjReal (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨fun δ hδ ↦ mobiusConjReal_mem_Ioo hδ.1 hδ.2, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ≠ -1 := by linarith [hx.1]
    have hy' : y ≠ -1 := by linarith [hy.1]
    calc
      x = mobiusConjReal (mobiusConjReal x) := (mobiusConjReal_involutive hx').symm
      _ = mobiusConjReal (mobiusConjReal y) := by rw [hxy]
      _ = y := mobiusConjReal_involutive hy'
  · intro y hy
    refine ⟨mobiusConjReal y, mobiusConjReal_mem_Ioo hy.1 hy.2, ?_⟩
    exact mobiusConjReal_involutive (by linarith [hy.1])

theorem mobiusConjReal_imbalanceReal_of_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    mobiusConjReal (imbalanceReal x y) = y / x := by
  rw [mobiusConjReal_def, imbalanceReal_of_le hyx]
  have hxy : x + y ≠ 0 := by linarith
  have hden : 1 + (x - y) / (x + y) ≠ 0 := by
    rw [one_add_div hxy]
    exact div_ne_zero (by linarith) hxy
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp
  ring

theorem mobiusConjReal_imbalanceReal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mobiusConjReal (imbalanceReal x y) = min x y / max x y := by
  rcases le_total y x with hyx | hxy
  · rw [min_eq_right hyx, max_eq_left hyx]
    exact mobiusConjReal_imbalanceReal_of_le hx hy.le hyx
  · rw [imbalanceReal_comm, min_eq_left hxy, max_eq_right hxy]
    exact mobiusConjReal_imbalanceReal_of_le hy hx.le hxy

/-- The rational-valued Möbius conjugate $\mu(\delta) = (1 - \delta) / (1 + \delta)$. -/
@[nolint defsWithUnderscore]
def mobiusConjRat (δ : ℚ) : ℚ :=
  (1 - δ) / (1 + δ)

theorem mobiusConjRat_def (δ : ℚ) :
    mobiusConjRat δ = (1 - δ) / (1 + δ) := by
  simp [mobiusConjRat]

theorem mobiusConjRat_involutive {δ : ℚ} (hδ : δ ≠ -1) :
    mobiusConjRat (mobiusConjRat δ) = δ := by
  rw [mobiusConjRat_def, mobiusConjRat_def]
  have h1 : (1 : ℚ) + δ ≠ 0 := by
    intro h
    apply hδ
    linarith
  have h2 : (1 : ℚ) + (1 - δ) / (1 + δ) ≠ 0 := by
    rw [one_add_div h1]
    exact div_ne_zero (by linarith) h1
  field_simp
  ring

theorem mobiusConjRat_mem_Ioo {δ : ℚ} (h0 : 0 < δ) (h1 : δ < 1) :
    mobiusConjRat δ ∈ Set.Ioo 0 1 := by
  rw [mobiusConjRat_def, Set.mem_Ioo]
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- The rational Möbius conjugate $\mu$ maps $(0, 1) \subseteq \mathbb{Q}$ bijectively onto
itself. -/
theorem mobiusConjRat_bijOn_Ioo :
    Set.BijOn mobiusConjRat (Set.Ioo (0 : ℚ) 1) (Set.Ioo (0 : ℚ) 1) := by
  refine ⟨fun δ hδ ↦ mobiusConjRat_mem_Ioo hδ.1 hδ.2, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ≠ -1 := by linarith [hx.1]
    have hy' : y ≠ -1 := by linarith [hy.1]
    calc
      x = mobiusConjRat (mobiusConjRat x) := (mobiusConjRat_involutive hx').symm
      _ = mobiusConjRat (mobiusConjRat y) := by rw [hxy]
      _ = y := mobiusConjRat_involutive hy'
  · intro y hy
    refine ⟨mobiusConjRat y, mobiusConjRat_mem_Ioo hy.1 hy.2, ?_⟩
    exact mobiusConjRat_involutive (by linarith [hy.1])

@[simp]
theorem cast_mobiusConjRat (δ : ℚ) :
    (mobiusConjRat δ : ℝ) = mobiusConjReal (δ : ℝ) := by
  simp [mobiusConjRat, mobiusConjReal]

theorem mobiusConjRat_imbalanceNat_of_le {p q : ℕ} (hp : 0 < p) (hqp : q ≤ p) :
    mobiusConjRat (imbalanceNat p q) = (q : ℚ) / (p : ℚ) := by
  rw [mobiusConjRat_def, imbalanceNat_of_le hqp]
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have hq_nonneg : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hpq : (p : ℚ) + (q : ℚ) ≠ 0 := by linarith
  have hden : (1 : ℚ) + ((p : ℚ) - (q : ℚ)) / ((p : ℚ) + (q : ℚ)) ≠ 0 := by
    rw [one_add_div hpq]
    exact div_ne_zero (by linarith) hpq
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  field_simp
  rw [div_eq_iff (by linarith)]
  ring

theorem mobiusConjRat_imbalanceNat {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    mobiusConjRat (imbalanceNat p q) = (min p q : ℚ) / (max p q : ℚ) := by
  rcases le_total q p with hqp | hpq
  · have hqp' : (q : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr hqp
    rw [min_eq_right hqp', max_eq_left hqp']
    exact mobiusConjRat_imbalanceNat_of_le hp hqp
  · have hpq' : (p : ℚ) ≤ (q : ℚ) := Nat.cast_le.mpr hpq
    rw [imbalanceNat_comm, min_eq_left hpq', max_eq_right hpq']
    exact mobiusConjRat_imbalanceNat_of_le hq hpq

/-! ### Prime imbalance set -/

/-- The set $\mathcal{I} = \{\delta_{\mathbb{P}}(p, q) \mid p, q \in \mathbb{P}\}
\subseteq \mathbb{Q}$ of all rational prime imbalances. -/
@[nolint defsWithUnderscore]
def primeImbalanceSet : Set ℚ :=
  {δ : ℚ | ∃ p q : Nat.Primes, δ = imbalancePrime p q}

theorem mem_primeImbalanceSet_iff {δ : ℚ} :
    δ ∈ primeImbalanceSet ↔ ∃ p q : Nat.Primes, δ = imbalancePrime p q := by
  simp [primeImbalanceSet]

theorem imbalancePrime_mem_primeImbalanceSet (p q : Nat.Primes) :
    imbalancePrime p q ∈ primeImbalanceSet :=
  ⟨p, q, rfl⟩

end

end Papers.arxiv_2507_16821
