module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka,
   Petr C. Němec, "Size-minimal combinatorial designs of staircase type", arXiv:2503.14373,
   https://arxiv.org/abs/2503.14373. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions for Size-Minimal Combinatorial Designs of Staircase Type

This module defines the basic sets, extremal functions, interval partitions, and staircase
combinatorial design objects from Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec,
*Size-minimal combinatorial designs of staircase type* (`arXiv:2503.14373`, Math. Slovaca 76
(2026), 291–301).

## Main declarations

- `Papers.arxiv_2503_14373.A`: ordered nonnegative additive pairs `(r, s)` with `r ≤ s` and
  `r + s = n`.
- `Papers.arxiv_2503_14373.BSet`, `Papers.arxiv_2503_14373.B`: ordered multiplicative pairs
  `(r, s)` with `r ≤ s` and `r * s = n` (as a `Set`, and as a finite subset of
  `Nat.divisorsAntidiagonal n` for `n ≥ 1`).
- `Papers.arxiv_2503_14373.alpha`, `Papers.arxiv_2503_14373.beta`,
  `Papers.arxiv_2503_14373.betaPos`: extremal products over `A n` (with `betaPos` restricting to
  positive pairs `1 ≤ r` to repair Proposition 2.2).
- `Papers.arxiv_2503_14373.gamma`, `Papers.arxiv_2503_14373.delta`,
  `Papers.arxiv_2503_14373.eps`: extremal sums over `B n` and the greatest divisor `d` of `n`
  with `d ^ 2 ≤ n`.
- `Papers.arxiv_2503_14373.I`, `Papers.arxiv_2503_14373.J`: integer intervals
  `[k^2 - k + 1, k^2]` and `[k^2 + 1, k^2 + k]`.
- `Papers.arxiv_2503_14373.IsStaircaseRep`, `Papers.arxiv_2503_14373.staircaseWeight`,
  `Papers.arxiv_2503_14373.staircaseSums`, `Papers.arxiv_2503_14373.phi`,
  `Papers.arxiv_2503_14373.staircaseCells`, `Papers.arxiv_2503_14373.staircaseBlock`:
  staircase decompositions, minimum design size `φ(n)`, and the associated combinatorial
  incidence design with replication number `2`.

## Source correspondence

- `main.tex`, Section 1 (`main.tex:54`): `IsStaircaseRep`,
  `staircaseWeight`, `staircaseCells`, `staircaseBlock`.
- `main.tex`, Section 2 (`main.tex:60-64`): `A`, `BSet`, `B`,
  `alpha`, `beta`, `gamma`, `delta`.
- `main.tex`, Section 3 (`main.tex:98`): `eps`.
- `main.tex`, Section 6 (`main.tex:300`): `I`, `J`.
- `main.tex`, Section 8 (`main.tex:389`): `staircaseSums`, `phi`.
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 1. Additive and Multiplicative Pair Sets -/

/-- Ordered nonnegative additive pairs `(r, s)` with `r ≤ s` and `r + s = n`. -/
def A (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter (fun p ↦ p.1 ≤ p.2)

lemma A_def (n : ℕ) : A n = (Finset.antidiagonal n).filter (fun p ↦ p.1 ≤ p.2) := rfl

@[simp, grind =]
lemma mem_A_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ A n ↔ p.1 ≤ p.2 ∧ p.1 + p.2 = n := by
  rw [A_def, Finset.mem_filter, Finset.mem_antidiagonal, and_comm]

lemma A_nonempty (n : ℕ) : (A n).Nonempty :=
  ⟨(0, n), mem_A_iff.mpr ⟨Nat.zero_le n, Nat.zero_add n⟩⟩

lemma A_pos_nonempty {n : ℕ} (hn : 2 ≤ n) : ((A n).filter (fun p ↦ 1 ≤ p.1)).Nonempty :=
  ⟨(1, n - 1), Finset.mem_filter.mpr ⟨mem_A_iff.mpr ⟨by omega, by omega⟩, le_rfl⟩⟩

/-- Ordered nonnegative multiplicative pairs `(r, s)` with `r ≤ s` and `r * s = n`. -/
def BSet (n : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1 ≤ p.2 ∧ p.1 * p.2 = n}

lemma BSet_def (n : ℕ) : BSet n = {p : ℕ × ℕ | p.1 ≤ p.2 ∧ p.1 * p.2 = n} := rfl

@[simp, grind =]
lemma mem_BSet_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ BSet n ↔ p.1 ≤ p.2 ∧ p.1 * p.2 = n := Iff.rfl

/-- Finite set of ordered positive multiplicative pairs `(r, s)` with `r ≤ s` and `r * s = n`
(empty when `n = 0`, agreeing with `BSet n` for every `n ≥ 1`). -/
def B (n : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.1 ≤ p.2)

lemma B_def (n : ℕ) : B n = (Nat.divisorsAntidiagonal n).filter (fun p ↦ p.1 ≤ p.2) := rfl

@[simp, grind =]
lemma mem_B_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ B n ↔ p.1 ≤ p.2 ∧ p.1 * p.2 = n ∧ n ≠ 0 := by
  rw [B_def, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
  tauto

lemma B_zero : B 0 = ∅ := by
  ext p
  simp

lemma coe_B_eq_BSet {n : ℕ} (hn : 0 < n) : (B n : Set (ℕ × ℕ)) = BSet n := by
  ext p
  simp [hn.ne']

lemma B_nonempty {n : ℕ} (hn : 0 < n) : (B n).Nonempty :=
  ⟨(1, n), mem_B_iff.mpr ⟨hn, one_mul n, hn.ne'⟩⟩

/-! ### 2. Extremal Functions `alpha`, `beta`, `betaPos`, `gamma`, `delta`, `eps` -/

/-- Maximum product `r * s` over `(r, s) ∈ A n`. -/
def alpha (n : ℕ) : ℕ :=
  (A n).sup (fun p ↦ p.1 * p.2)

lemma alpha_def (n : ℕ) : alpha n = (A n).sup (fun p ↦ p.1 * p.2) := rfl

lemma mul_le_alpha {n r s : ℕ} (h : (r, s) ∈ A n) : r * s ≤ alpha n := by
  rw [alpha_def]
  exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 * p.2) h

lemma alpha_le_iff {n m : ℕ} : alpha n ≤ m ↔ ∀ r s, (r, s) ∈ A n → r * s ≤ m := by
  rw [alpha_def, Finset.sup_le_iff]
  exact ⟨fun h r s hrs ↦ h (r, s) hrs, fun h p hp ↦ h p.1 p.2 hp⟩

/-- Minimum product `r * s` over `(r, s) ∈ A n`. -/
noncomputable def beta (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ p ∈ A n, k = p.1 * p.2}

lemma beta_def (n : ℕ) : beta n = sInf {k : ℕ | ∃ p ∈ A n, k = p.1 * p.2} := rfl

lemma beta_le_mul {n r s : ℕ} (h : (r, s) ∈ A n) : beta n ≤ r * s := by
  rw [beta_def]
  exact Nat.sInf_le ⟨(r, s), h, rfl⟩

/-- Minimum product `r * s` over positive pairs `(r, s) ∈ A n` with `1 ≤ r` (the repaired
quantity intended in Proposition 2.2). -/
noncomputable def betaPos (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ p ∈ A n, 1 ≤ p.1 ∧ k = p.1 * p.2}

lemma betaPos_def (n : ℕ) :
    betaPos n = sInf {k : ℕ | ∃ p ∈ A n, 1 ≤ p.1 ∧ k = p.1 * p.2} := rfl

lemma betaPos_le_mul {n r s : ℕ} (h : (r, s) ∈ A n) (hr : 1 ≤ r) : betaPos n ≤ r * s := by
  rw [betaPos_def]
  exact Nat.sInf_le ⟨(r, s), h, hr, rfl⟩

lemma le_betaPos {n m : ℕ} (hn : 2 ≤ n)
    (hm : ∀ r s, (r, s) ∈ A n → 1 ≤ r → m ≤ r * s) : m ≤ betaPos n := by
  have hne : {k : ℕ | ∃ p ∈ A n, 1 ≤ p.1 ∧ k = p.1 * p.2}.Nonempty := by
    obtain ⟨p, hp⟩ := A_pos_nonempty hn
    rw [Finset.mem_filter] at hp
    exact ⟨p.1 * p.2, p, hp.1, hp.2, rfl⟩
  obtain ⟨p, hpA, hp1, heq⟩ := Nat.sInf_mem hne
  rw [betaPos_def, heq]
  exact hm p.1 p.2 hpA hp1

/-- Maximum sum `r + s` over `(r, s) ∈ B n`. -/
def gamma (n : ℕ) : ℕ :=
  (B n).sup (fun p ↦ p.1 + p.2)

lemma gamma_def (n : ℕ) : gamma n = (B n).sup (fun p ↦ p.1 + p.2) := rfl

lemma add_le_gamma {n r s : ℕ} (h : (r, s) ∈ B n) : r + s ≤ gamma n := by
  rw [gamma_def]
  exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) h

lemma gamma_le_iff {n m : ℕ} : gamma n ≤ m ↔ ∀ r s, (r, s) ∈ B n → r + s ≤ m := by
  rw [gamma_def, Finset.sup_le_iff]
  exact ⟨fun h r s hrs ↦ h (r, s) hrs, fun h p hp ↦ h p.1 p.2 hp⟩

/-- Minimum sum `r + s` over `(r, s) ∈ B n` (defined as `0` when `n = 0`). -/
def delta (n : ℕ) : ℕ :=
  if h : (B n).Nonempty then ((B n).image (fun p ↦ p.1 + p.2)).min' (h.image _) else 0

lemma delta_def (n : ℕ) :
    delta n =
      if h : (B n).Nonempty then ((B n).image (fun p ↦ p.1 + p.2)).min' (h.image _) else 0 :=
  rfl

@[simp]
lemma delta_zero : delta 0 = 0 := by
  simp [delta_def, B_zero]

lemma delta_le_of_mem_B {n r s : ℕ} (h : (r, s) ∈ B n) : delta n ≤ r + s := by
  have hne : (B n).Nonempty := ⟨(r, s), h⟩
  rw [delta_def, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(r, s), h, rfl⟩)

lemma delta_le_of_mem_BSet {n r s : ℕ} (hn : 0 < n) (h : (r, s) ∈ BSet n) : delta n ≤ r + s :=
  delta_le_of_mem_B (mem_B_iff.mpr ⟨h.1, h.2, hn.ne'⟩)

lemma exists_mem_B_delta {n : ℕ} (hn : 0 < n) : ∃ p ∈ B n, p.1 + p.2 = delta n := by
  have hne : (B n).Nonempty := B_nonempty hn
  have hm := Finset.min'_mem ((B n).image (fun p ↦ p.1 + p.2)) (hne.image _)
  rw [Finset.mem_image] at hm
  obtain ⟨p, hpB, hp_eq⟩ := hm
  refine ⟨p, hpB, ?_⟩
  rw [delta_def, dite_eq_left hne]
  exact hp_eq

lemma le_delta {n m : ℕ} (hn : 0 < n) (hm : ∀ r s, (r, s) ∈ B n → m ≤ r + s) :
    m ≤ delta n := by
  obtain ⟨p, hpB, hp_eq⟩ := exists_mem_B_delta hn
  rw [← hp_eq]
  exact hm p.1 p.2 hpB

lemma delta_le_add_div {n r : ℕ} (hn : 0 < n) (hdvd : r ∣ n) :
    delta n ≤ r + n / r := by
  have hmul : r * (n / r) = n := Nat.mul_div_cancel' hdvd
  rcases le_total r (n / r) with hle | hge
  · exact delta_le_of_mem_B (mem_B_iff.mpr ⟨hle, hmul, hn.ne'⟩)
  · rw [add_comm]
    exact delta_le_of_mem_B (mem_B_iff.mpr ⟨hge, by rw [mul_comm, hmul], hn.ne'⟩)

/-- Greatest positive divisor `d` of `n` satisfying `d ^ 2 ≤ n` (`0` when `n = 0`). -/
def eps (n : ℕ) : ℕ :=
  if h : (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).Nonempty then
    (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).max' h
  else 0

lemma eps_def (n : ℕ) :
    eps n =
      if h : (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).Nonempty then
        (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).max' h
      else 0 :=
  rfl

@[simp]
lemma eps_zero : eps 0 = 0 := by
  simp [eps_def]

lemma le_eps {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hsq : d ^ 2 ≤ n) : d ≤ eps n := by
  have hmem : d ∈ n.divisors.filter (fun d ↦ d ^ 2 ≤ n) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hsq⟩
  have hne : (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).Nonempty := ⟨d, hmem⟩
  rw [eps_def, dite_eq_left hne]
  exact Finset.le_max' _ _ hmem

lemma eps_le_iff {n m : ℕ} (hn : 0 < n) :
    eps n ≤ m ↔ ∀ d, d ∣ n → d ^ 2 ≤ n → d ≤ m := by
  have hne : (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', by omega⟩⟩
  rw [eps_def, dite_eq_left hne, Finset.max'_le_iff]
  constructor
  · intro h d hd hsq
    exact h d (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hsq⟩)
  · intro h d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact h d hd.1.1 hd.2

lemma eps_dvd {n : ℕ} (hn : 0 < n) : eps n ∣ n := by
  have hne : (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', by omega⟩⟩
  have hmem : eps n ∈ n.divisors.filter (fun d ↦ d ^ 2 ≤ n) := by
    rw [eps_def, dite_eq_left hne]
    exact Finset.max'_mem _ hne
  exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hmem).1).1

lemma eps_sq_le {n : ℕ} (hn : 0 < n) : eps n ^ 2 ≤ n := by
  have hne : (n.divisors.filter (fun d ↦ d ^ 2 ≤ n)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', by omega⟩⟩
  have hmem : eps n ∈ n.divisors.filter (fun d ↦ d ^ 2 ≤ n) := by
    rw [eps_def, dite_eq_left hne]
    exact Finset.max'_mem _ hne
  exact (Finset.mem_filter.mp hmem).2

lemma eps_pos {n : ℕ} (hn : 0 < n) : 0 < eps n :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have h1 := le_eps hn (one_dvd n) (by omega)
    omega

lemma eps_le_div_eps {n : ℕ} (hn : 0 < n) : eps n ≤ n / eps n := by
  rw [Nat.le_div_iff_mul_le (eps_pos hn), ← sq]
  exact eps_sq_le hn

lemma eps_mem_B {n : ℕ} (hn : 0 < n) : (eps n, n / eps n) ∈ B n :=
  mem_B_iff.mpr ⟨eps_le_div_eps hn, Nat.mul_div_cancel' (eps_dvd hn), hn.ne'⟩

lemma div_eps_isLeast {n : ℕ} (hn : 0 < n) :
    IsLeast {m : ℕ | 0 < m ∧ m ∣ n ∧ n ≤ m ^ 2} (n / eps n) := by
  have hdvd : eps n ∣ n := eps_dvd hn
  have hepos : 0 < eps n := eps_pos hn
  have hmul : eps n * (n / eps n) = n := Nat.mul_div_cancel' hdvd
  have hqpos : 0 < n / eps n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    omega
  refine ⟨⟨hqpos, ⟨eps n, by rw [mul_comm, hmul]⟩, ?_⟩, ?_⟩
  · have hle : eps n ≤ n / eps n := eps_le_div_eps hn
    calc n = eps n * (n / eps n) := hmul.symm
      _ ≤ (n / eps n) * (n / eps n) := Nat.mul_le_mul_right _ hle
      _ = (n / eps n) ^ 2 := (sq _).symm
  · rintro m ⟨hm_pos, hm_dvd, hmsq⟩
    set r := n / m
    have hm_mul : m * r = n := Nat.mul_div_cancel' hm_dvd
    have hr_dvd : r ∣ n := ⟨m, by rw [mul_comm, hm_mul]⟩
    have hrm : r ≤ m := by
      have h1 : r * m ≤ m * m := by
        calc r * m = m * r := mul_comm r m
          _ = n := hm_mul
          _ ≤ m ^ 2 := hmsq
          _ = m * m := sq m
      exact Nat.le_of_mul_le_mul_right h1 hm_pos
    have hr_sq : r ^ 2 ≤ n := by
      calc r ^ 2 = r * r := sq r
        _ ≤ r * m := Nat.mul_le_mul_left r hrm
        _ = n := by rw [mul_comm, hm_mul]
    have hr_le : r ≤ eps n := le_eps hn hr_dvd hr_sq
    have h2 : eps n * (n / eps n) ≤ eps n * m := by
      calc eps n * (n / eps n) = n := hmul
        _ = m * r := hm_mul.symm
        _ = r * m := mul_comm m r
        _ ≤ eps n * m := Nat.mul_le_mul_right m hr_le
    exact Nat.le_of_mul_le_mul_left h2 hepos

/-! ### 3. Partition Intervals `I k` and `J k` -/

/-- Lower square-centered interval `[k^2 - k + 1, k^2]` for `k ≥ 1` (`∅` for `k = 0`). -/
def I (k : ℕ) : Finset ℕ :=
  if k = 0 then ∅ else Finset.Icc (k ^ 2 - k + 1) (k ^ 2)

/-- Upper square-centered interval `[k^2 + 1, k^2 + k]` for `k ≥ 1` (`∅` for `k = 0`). -/
def J (k : ℕ) : Finset ℕ :=
  if k = 0 then ∅ else Finset.Icc (k ^ 2 + 1) (k ^ 2 + k)

lemma I_def (k : ℕ) : I k = if k = 0 then ∅ else Finset.Icc (k ^ 2 - k + 1) (k ^ 2) := rfl

lemma J_def (k : ℕ) : J k = if k = 0 then ∅ else Finset.Icc (k ^ 2 + 1) (k ^ 2 + k) := rfl

@[simp]
lemma I_zero : I 0 = ∅ := by simp [I_def]

@[simp]
lemma J_zero : J 0 = ∅ := by simp [J_def]

@[simp]
lemma mem_I_iff {k n : ℕ} (hk : 0 < k) :
    n ∈ I k ↔ k ^ 2 - k + 1 ≤ n ∧ n ≤ k ^ 2 := by
  rw [I_def, ite_eq_right (fun h ↦ absurd h hk.ne'), Finset.mem_Icc]

@[simp]
lemma mem_J_iff {k n : ℕ} (hk : 0 < k) :
    n ∈ J k ↔ k ^ 2 + 1 ≤ n ∧ n ≤ k ^ 2 + k := by
  rw [J_def, ite_eq_right (fun h ↦ absurd h hk.ne'), Finset.mem_Icc]

/-! ### 4. Staircase Representations, `phi`, and Staircase Combinatorial Designs -/

/-- Predicate expressing that `(t, r, s)` is a valid staircase partitioning of `n`:
`t ≥ 1`, `r i ≥ 1`, `s i ≥ 1`, `r` is strictly decreasing, and `∑ i, r i * s i = n`. -/
def IsStaircaseRep (n t : ℕ) (r s : Fin t → ℕ) : Prop :=
  0 < t ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < s i) ∧ StrictAnti r ∧ ∑ i, r i * s i = n

lemma isStaircaseRep_iff {n t : ℕ} {r s : Fin t → ℕ} :
    IsStaircaseRep n t r s ↔
      0 < t ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < s i) ∧ StrictAnti r ∧ ∑ i, r i * s i = n :=
  Iff.rfl

lemma isStaircaseRep_pos {n t : ℕ} {r s : Fin t → ℕ} (h : IsStaircaseRep n t r s) : 0 < t :=
  (isStaircaseRep_iff.mp h).1

/-- Number of blocks (sets) `r₁ + s₁ + ... + sₜ` in the staircase design associated with
`(r, s)`. -/
def staircaseWeight {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) : ℕ :=
  r ⟨0, ht⟩ + ∑ i, s i

lemma staircaseWeight_def {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) :
    staircaseWeight ht r s = r ⟨0, ht⟩ + ∑ i, s i := rfl

/-- Set of all staircase weights `r₁ + s₁ + ... + sₜ` attained by valid staircase
representations of `n`. -/
def staircaseSums (n : ℕ) : Set ℕ :=
  {w : ℕ | ∃ (t : ℕ) (ht : 0 < t) (r s : Fin t → ℕ),
    IsStaircaseRep n t r s ∧ w = staircaseWeight ht r s}

lemma mem_staircaseSums_iff {n w : ℕ} :
    w ∈ staircaseSums n ↔
      ∃ (t : ℕ) (ht : 0 < t) (r s : Fin t → ℕ),
        IsStaircaseRep n t r s ∧ w = staircaseWeight ht r s :=
  Iff.rfl

lemma staircaseSums_nonempty {n : ℕ} (hn : 0 < n) : (staircaseSums n).Nonempty := by
  refine ⟨n + 1, 1, Nat.one_pos, fun _ ↦ n, fun _ ↦ 1, ?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.one_pos, fun _ ↦ hn, fun _ ↦ Nat.one_pos, fun i j hij ↦ by omega, ?_⟩
    simp
  · simp [staircaseWeight_def]

/-- Minimum block count `φ(n)` of a staircase combinatorial design on `n` symbols (`0` at `0`). -/
noncomputable def phi (n : ℕ) : ℕ :=
  sInf (staircaseSums n)

lemma phi_def (n : ℕ) : phi n = sInf (staircaseSums n) := rfl

lemma phi_mem {n : ℕ} (hn : 0 < n) : phi n ∈ staircaseSums n := by
  rw [phi_def]
  exact Nat.sInf_mem (staircaseSums_nonempty hn)

lemma phi_le_weight {n t : ℕ} {r s : Fin t → ℕ} (hrep : IsStaircaseRep n t r s) :
    phi n ≤ staircaseWeight (isStaircaseRep_pos hrep) r s := by
  rw [phi_def]
  exact Nat.sInf_le (mem_staircaseSums_iff.mpr ⟨t, isStaircaseRep_pos hrep, r, s, hrep, rfl⟩)

/-- Ground set of cells of the staircase matrix associated with `(r, s)`:
columns are `c = ⟨i, j⟩ : Σ i : Fin t, Fin (s i)` and column `c` contains rows `0 ≤ a < r i`. -/
def staircaseCells {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) :
    Finset (Fin (r ⟨0, ht⟩) × (Σ i : Fin t, Fin (s i))) :=
  Finset.univ.filter (fun p ↦ (p.1 : ℕ) < r p.2.1)

lemma staircaseCells_def {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) :
    staircaseCells ht r s = Finset.univ.filter (fun p ↦ (p.1 : ℕ) < r p.2.1) := rfl

@[simp]
lemma mem_staircaseCells_iff {t : ℕ} (ht : 0 < t) {r s : Fin t → ℕ}
    {p : Fin (r ⟨0, ht⟩) × (Σ i : Fin t, Fin (s i))} :
    p ∈ staircaseCells ht r s ↔ (p.1 : ℕ) < r p.2.1 := by
  rw [staircaseCells_def, Finset.mem_filter]
  simp

/-- Row block `a` of the staircase design associated with `(r, s)`. -/
def staircaseRowBlock {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) (a : Fin (r ⟨0, ht⟩)) :
    Finset (Fin (r ⟨0, ht⟩) × (Σ i : Fin t, Fin (s i))) :=
  (staircaseCells ht r s).filter (fun p ↦ p.1 = a)

lemma staircaseRowBlock_def {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) (a : Fin (r ⟨0, ht⟩)) :
    staircaseRowBlock ht r s a = (staircaseCells ht r s).filter (fun p ↦ p.1 = a) := rfl

/-- Column block `c` of the staircase design associated with `(r, s)`. -/
def staircaseColBlock {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ)
    (c : Σ i : Fin t, Fin (s i)) :
    Finset (Fin (r ⟨0, ht⟩) × (Σ i : Fin t, Fin (s i))) :=
  (staircaseCells ht r s).filter (fun p ↦ p.2 = c)

lemma staircaseColBlock_def {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ)
    (c : Σ i : Fin t, Fin (s i)) :
    staircaseColBlock ht r s c = (staircaseCells ht r s).filter (fun p ↦ p.2 = c) := rfl

/-- Indexed family of all `r₁ + ∑ sᵢ` blocks (rows followed by columns) of the staircase
combinatorial design. -/
def staircaseBlock {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) :
    Fin (r ⟨0, ht⟩) ⊕ (Σ i : Fin t, Fin (s i)) →
      Finset (Fin (r ⟨0, ht⟩) × (Σ i : Fin t, Fin (s i)))
  | Sum.inl a => staircaseRowBlock ht r s a
  | Sum.inr c => staircaseColBlock ht r s c

@[simp]
lemma staircaseBlock_inl {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) (a : Fin (r ⟨0, ht⟩)) :
    staircaseBlock ht r s (Sum.inl a) = staircaseRowBlock ht r s a := rfl

@[simp]
lemma staircaseBlock_inr {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ)
    (c : Σ i : Fin t, Fin (s i)) :
    staircaseBlock ht r s (Sum.inr c) = staircaseColBlock ht r s c := rfl

lemma card_staircaseCells {n t : ℕ} {r s : Fin t → ℕ} (hrep : IsStaircaseRep n t r s) :
    (staircaseCells (isStaircaseRep_pos hrep) r s).card = n := by
  rw [isStaircaseRep_iff] at hrep
  rcases hrep with ⟨ht, _, _, hanti, hsum⟩
  have hr_le : ∀ i : Fin t, r i ≤ r ⟨0, ht⟩ := fun i ↦
    hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hfilter_card : ∀ m : ℕ, m ≤ r ⟨0, ht⟩ →
      (Finset.univ.filter (fun a : Fin (r ⟨0, ht⟩) ↦ (a : ℕ) < m)).card = m := by
    intro m hm
    have heq : Finset.univ.filter (fun a : Fin (r ⟨0, ht⟩) ↦ (a : ℕ) < m) =
        (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro ha
        exact ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.2
    rw [heq, Finset.card_map, Finset.card_fin]
  rw [staircaseCells_def, Finset.card_filter]
  have hprod : (Finset.univ : Finset (Fin (r ⟨0, ht⟩) × (Σ i : Fin t, Fin (s i)))) =
      (Finset.univ : Finset (Fin (r ⟨0, ht⟩))) ×ˢ
        (Finset.univ : Finset (Σ i : Fin t, Fin (s i))) := by
    ext x
    simp
  rw [hprod, Finset.sum_product_right]
  calc ∑ c : Σ i : Fin t, Fin (s i),
        ∑ a : Fin (r ⟨0, ht⟩), (if (a : ℕ) < r c.1 then 1 else 0)
      = ∑ c : Σ i : Fin t, Fin (s i),
          (Finset.univ.filter (fun a : Fin (r ⟨0, ht⟩) ↦ (a : ℕ) < r c.1)).card := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ c : Σ i : Fin t, Fin (s i), r c.1 := by
        refine Finset.sum_congr rfl fun c _ ↦ hfilter_card (r c.1) (hr_le c.1)
    _ = ∑ i : Fin t, ∑ _j : Fin (s i), r i := by
        rw [Fintype.sum_sigma]
    _ = ∑ i : Fin t, r i * s i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm]
    _ = n := hsum

lemma card_staircaseDesign_blocks {t : ℕ} (ht : 0 < t) (r s : Fin t → ℕ) :
    Fintype.card (Fin (r ⟨0, ht⟩) ⊕ (Σ i : Fin t, Fin (s i))) = staircaseWeight ht r s := by
  simp [staircaseWeight_def, Fintype.card_sigma]

lemma card_staircaseBlock_containing {n t : ℕ} {r s : Fin t → ℕ}
    (hrep : IsStaircaseRep n t r s)
    {p : Fin (r ⟨0, isStaircaseRep_pos hrep⟩) × (Σ i : Fin t, Fin (s i))}
    (hp : p ∈ staircaseCells (isStaircaseRep_pos hrep) r s) :
    (Finset.univ.filter (fun b ↦ p ∈ staircaseBlock (isStaircaseRep_pos hrep) r s b)).card = 2 := by
  have heq :
      Finset.univ.filter (fun b ↦ p ∈ staircaseBlock (isStaircaseRep_pos hrep) r s b) =
        {Sum.inl p.1, Sum.inr p.2} := by
    ext b
    rcases b with a | c
    · simp [staircaseRowBlock_def, hp, eq_comm]
    · simp [staircaseColBlock_def, hp, eq_comm]
  rw [heq, Finset.card_pair (by simp)]

lemma staircaseRowBlock_nonempty {n t : ℕ} {r s : Fin t → ℕ}
    (hrep : IsStaircaseRep n t r s) (a : Fin (r ⟨0, isStaircaseRep_pos hrep⟩)) :
    (staircaseRowBlock (isStaircaseRep_pos hrep) r s a).Nonempty := by
  have ht := isStaircaseRep_pos hrep
  have hs := (isStaircaseRep_iff.mp hrep).2.2.1
  refine ⟨(a, ⟨⟨0, ht⟩, ⟨0, hs ⟨0, ht⟩⟩⟩), ?_⟩
  rw [staircaseRowBlock_def, Finset.mem_filter, mem_staircaseCells_iff]
  exact ⟨a.2, rfl⟩

lemma staircaseColBlock_nonempty {n t : ℕ} {r s : Fin t → ℕ}
    (hrep : IsStaircaseRep n t r s) (c : Σ i : Fin t, Fin (s i)) :
    (staircaseColBlock (isStaircaseRep_pos hrep) r s c).Nonempty := by
  have hr := (isStaircaseRep_iff.mp hrep).2.1
  refine ⟨(⟨0, (hr ⟨0, isStaircaseRep_pos hrep⟩)⟩, c), ?_⟩
  rw [staircaseColBlock_def, Finset.mem_filter, mem_staircaseCells_iff]
  exact ⟨hr c.1, rfl⟩

end Papers.arxiv_2503_14373
