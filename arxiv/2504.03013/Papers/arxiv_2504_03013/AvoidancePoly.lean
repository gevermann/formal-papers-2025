module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013 (v1), https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.AvoidanceCounts
public import Papers.arxiv_2504_03013.WordDefs

/-!
# Generating Functions for Levels, Ascents, and Descents on $\mathcal{J}_n$

This module formalizes the generating-function core of Subsection 3.1 of
`main.tex` (`arXiv:2504.03013v1`):
- the set $\mathcal{J}_n$ (`Avoids13`) of $3$-ary words avoiding 1-3, with
  $|\mathcal{J}_n| = F_{2n+2}$;
- the bivariate distributions `jPoly` ($j_n(p, q)$), `jEndPoly` ($j_{n,i}(p, q)$), and
  `jLevDesPoly`;
- the three end-word recurrences and the explicit formulas for $f_1, f_2, f_3$;
- Theorem 3.3 for $f(x; p, q)$ and its $p = q = 1$ specialization;
- the level/descent generating function equation `\eqref{deseq}` and its substitution relation.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped PowerSeries

private theorem coeff_X_mul_eq'' {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private theorem sum_subtype_eq_filter {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (f : α → R) :
    (∑ x : { a : α // P a }, f x.1) = ∑ a ∈ Finset.univ.filter P, f a := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) f]

/-! ## The class $\mathcal{J}_n$ and bivariate polynomials -/

/-- A $3$-ary word avoids the string 1-3 (0-indexed `0-2`) iff `ascDiffCount 2 w = 0`. -/
def Avoids13 {n : ℕ} (w : Word 3 n) : Prop :=
  ascDiffCount 2 w = 0

theorem avoids13_def {n : ℕ} (w : Word 3 n) :
    Avoids13 w = (ascDiffCount 2 w = 0) :=
  (rfl)

instance {n : ℕ} : DecidablePred (@Avoids13 n) :=
  fun w ↦ decidable_of_iff (ascDiffCount 2 w = 0) (by rw [avoids13_def])

/-- $|\mathcal{J}_n| = F_{2n+2}$ for all $n \ge 0$. -/
theorem card_avoids13 (n : ℕ) :
    Fintype.card { w : Word 3 n // Avoids13 w } = Nat.fib (2 * n + 2) := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w)) =
      Finset.univ.filter (fun w : Word 3 n ↦ ascDiffCount 2 w = 0) := by
    ext w
    simp [avoids13_def]
  rw [hfilt, ← wordAscPoly_zero_eq_card, wordAscPoly_three_two_zero]

/-- Joint level/ascent polynomial $j_n(p, q) = \sum_{\pi \in \mathcal{J}_n}
p^{\mathrm{lev}(\pi)} q^{\mathrm{asc}(\pi)}$. -/
def jPoly (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) : R :=
  ∑ w : { w : Word 3 n // Avoids13 w }, p ^ levCount w.1 * q ^ ascCount w.1

theorem jPoly_def (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    jPoly R n p q = ∑ w : { w : Word 3 n // Avoids13 w }, p ^ levCount w.1 * q ^ ascCount w.1 :=
  (rfl)

@[simp]
theorem jPoly_zero (R : Type*) [CommSemiring R] (p q : R) :
    jPoly R 0 p q = 1 := by
  rw [jPoly_def]
  have hcard : Fintype.card { w : Word 3 0 // Avoids13 w } = 1 := by
    rw [card_avoids13]
    decide
  simp [Finset.sum_const, hcard]

theorem jPoly_one_one (R : Type*) [CommSemiring R] (n : ℕ) :
    jPoly R n 1 1 = (Nat.fib (2 * n + 2) : R) := by
  rw [jPoly_def]
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_avoids13]

/-- Restricted polynomial $j_{n,i}(p, q)$ on $\mathcal{J}_n$ ending in letter
$i \in \mathrm{Fin}\,3$. -/
def jEndPoly (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin 3) (p q : R) : R :=
  if h : 0 < n then
    ∑ w ∈ Finset.univ.filter
        (fun w : Word 3 n ↦ Avoids13 w ∧ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i),
      p ^ levCount w * q ^ ascCount w
  else 0

theorem jEndPoly_def (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin 3) (p q : R) :
    jEndPoly R n i p q =
      if h : 0 < n then
        ∑ w ∈ Finset.univ.filter
            (fun w : Word 3 n ↦ Avoids13 w ∧ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i),
          p ^ levCount w * q ^ ascCount w
      else 0 :=
  (rfl)

@[simp]
theorem jEndPoly_zero (R : Type*) [CommSemiring R] (i : Fin 3) (p q : R) :
    jEndPoly R 0 i p q = 0 := by
  rw [jEndPoly_def]
  simp

/-- Joint level/descent polynomial on $\mathcal{J}_n$:
$\sum_{\pi \in \mathcal{J}_n} p^{\mathrm{lev}(\pi)} q^{\mathrm{des}(\pi)}$. -/
def jLevDesPoly (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) : R :=
  ∑ w : { w : Word 3 n // Avoids13 w }, p ^ levCount w.1 * q ^ desCount w.1

theorem jLevDesPoly_def (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    jLevDesPoly R n p q =
      ∑ w : { w : Word 3 n // Avoids13 w }, p ^ levCount w.1 * q ^ desCount w.1 :=
  (rfl)

@[simp]
theorem jLevDesPoly_zero (R : Type*) [CommSemiring R] (p q : R) :
    jLevDesPoly R 0 p q = 1 := by
  rw [jLevDesPoly_def]
  have hcard : Fintype.card { w : Word 3 0 // Avoids13 w } = 1 := by
    rw [card_avoids13]
    decide
  simp [Finset.sum_const, hcard]

/-! ## Unified trivariate end-word recurrence on $\mathcal{J}_n$ -/

private def jTriEndPoly (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin 3) (p q r : R) : R :=
  if h : 0 < n then
    ∑ w ∈ Finset.univ.filter
        (fun w : Word 3 n ↦ Avoids13 w ∧ w ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ = i),
      p ^ levCount w * q ^ ascCount w * r ^ desCount w
  else 0

private theorem jTriEndPoly_succ (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin 3) (p q r : R) :
    jTriEndPoly R (n + 1) i p q r =
      ∑ w ∈ Finset.univ.filter (fun w : Word 3 (n + 1) ↦ Avoids13 w ∧ w (Fin.last n) = i),
        p ^ levCount w * q ^ ascCount w * r ^ desCount w := by
  rw [jTriEndPoly]
  split_ifs with h
  · rfl
  · exact absurd (Nat.succ_pos n) h

private theorem jEndPoly_eq_jTriEndPoly (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin 3)
    (p q : R) : jEndPoly R n i p q = jTriEndPoly R n i p q 1 := by
  rw [jEndPoly_def, jTriEndPoly]
  split_ifs <;> simp

private theorem sum_jTriEndPoly (R : Type*) [CommSemiring R] (n : ℕ) (p q r : R) :
    ∑ i : Fin 3, jTriEndPoly R (n + 1) i p q r =
      ∑ w : { w : Word 3 (n + 1) // Avoids13 w },
        p ^ levCount w.1 * q ^ ascCount w.1 * r ^ desCount w.1 := by
  simp_rw [jTriEndPoly_succ]
  rw [sum_subtype_eq_filter (@Avoids13 (n + 1))
    (fun w ↦ p ^ levCount w * q ^ ascCount w * r ^ desCount w)]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun w : Word 3 (n + 1) ↦ Avoids13 w)
    (t := (Finset.univ : Finset (Fin 3)))
    (g := fun w : Word 3 (n + 1) ↦ w (Fin.last n))
    (f := fun w : Word 3 (n + 1) ↦ p ^ levCount w * q ^ ascCount w * r ^ desCount w)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext w
  simp [and_comm]

private theorem jTriEndPoly_one (R : Type*) [CommSemiring R] (i : Fin 3) (p q r : R) :
    jTriEndPoly R 1 i p q r = 1 := by
  rw [jTriEndPoly_succ]
  have hsing :
      (Finset.univ.filter fun w : Word 3 1 ↦ Avoids13 w ∧ w (Fin.last 0) = i) =
        {fun _ ↦ i} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, avoids13_def,
      ascDiffCount_one]
    constructor
    · intro h
      funext j
      rw [Fin.eq_zero j]
      exact h
    · rintro rfl
      rfl
  rw [hsing, Finset.sum_singleton]
  simp

private theorem avoids13_snoc_iff {n : ℕ} (u : Word 3 (n + 1)) (i : Fin 3) :
    Avoids13 (Fin.snoc u i) ↔ Avoids13 u ∧ ¬ (u (Fin.last n) = 0 ∧ i = 2) := by
  rw [avoids13_def, avoids13_def, ascDiffCount_snoc]
  have hcond : ((i : ℕ) = (u (Fin.last n) : ℕ) + 2) ↔ (u (Fin.last n) = 0 ∧ i = 2) := by
    have h1 : (u (Fin.last n) : ℕ) < 3 := (u _).isLt
    have h2 : (i : ℕ) < 3 := i.isLt
    constructor
    · intro h; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨h1', h2'⟩; simp [h1', h2']
  rw [ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases h : u (Fin.last n) = 0 ∧ i = 2 <;> simp [h]

private theorem sum_filter_snoc_avoids13 {R : Type*} [CommSemiring R] (n : ℕ) (i : Fin 3)
    (f : Word 3 (n + 2) → R) :
    (∑ w ∈ Finset.univ.filter (fun w : Word 3 (n + 2) ↦ Avoids13 w ∧ w (Fin.last (n + 1)) = i),
        f w) =
      ∑ j : Fin 3,
        if j = 0 ∧ i = 2 then 0
        else ∑ u ∈ Finset.univ.filter (fun u : Word 3 (n + 1) ↦ Avoids13 u ∧ u (Fin.last n) = j),
          f (Fin.snoc u i) := by
  have hbij :
      (∑ w ∈ Finset.univ.filter (fun w : Word 3 (n + 2) ↦ Avoids13 w ∧ w (Fin.last (n + 1)) = i),
          f w) =
        ∑ u ∈ Finset.univ.filter
            (fun u : Word 3 (n + 1) ↦ Avoids13 u ∧ ¬ (u (Fin.last n) = 0 ∧ i = 2)),
          f (Fin.snoc u i) := by
    refine (Finset.sum_bij (fun u _ ↦ Fin.snoc u i) ?_ ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨(avoids13_snoc_iff u i).mpr hu, by simp⟩
    · intro u₁ _ u₂ _ h
      funext k
      simpa using congrFun h k.castSucc
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hsnoc : Fin.snoc (Fin.init w) i = w := by rw [← hw.2, Fin.snoc_init_self]
      refine ⟨Fin.init w, ?_, hsnoc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (avoids13_snoc_iff (Fin.init w) i).mp (hsnoc.symm ▸ hw.1)
    · intro _ _
      rfl
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (Fin 3))) (g := fun u : Word 3 (n + 1) ↦ u (Fin.last n))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hbad : j = 0 ∧ i = 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbad h)]
    have hempty :
        (Finset.univ.filter (fun u : Word 3 (n + 1) ↦
            Avoids13 u ∧ ¬ (u (Fin.last n) = 0 ∧ i = 2))).filter
          (fun u ↦ u (Fin.last n) = j) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hnot⟩, rfl⟩
      exact hnot hbad
    rw [hempty, Finset.sum_empty]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbad)]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hav, _⟩, rfl⟩; exact ⟨hav, rfl⟩
    · rintro ⟨hav, rfl⟩; exact ⟨⟨hav, hbad⟩, rfl⟩

private theorem jTriEndPoly_snoc_sum {R : Type*} [CommSemiring R] (n : ℕ) (j i : Fin 3)
    (p q r c : R)
    (hc : c = (if (j : ℕ) = (i : ℕ) then p else 1) *
      (if (j : ℕ) < (i : ℕ) then q else 1) * (if (i : ℕ) < (j : ℕ) then r else 1)) :
    (∑ u ∈ Finset.univ.filter (fun u : Word 3 (n + 1) ↦ Avoids13 u ∧ u (Fin.last n) = j),
        p ^ levCount (Fin.snoc u i) * q ^ ascCount (Fin.snoc u i) *
          r ^ desCount (Fin.snoc u i)) =
      c * jTriEndPoly R (n + 1) j p q r := by
  rw [jTriEndPoly_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rw [levCount_snoc, ascCount_snoc, desCount_snoc, hu.2, hc]
  split_ifs <;> simp [pow_succ] <;> ring

private theorem jTriEndPoly_succ_zero (R : Type*) [CommSemiring R] (n : ℕ) (p q r : R) :
    jTriEndPoly R (n + 2) 0 p q r =
      p * jTriEndPoly R (n + 1) 0 p q r +
        r * jTriEndPoly R (n + 1) 1 p q r +
        r * jTriEndPoly R (n + 1) 2 p q r := by
  rw [jTriEndPoly_succ, sum_filter_snoc_avoids13, Fin.sum_univ_three]
  simp only [Fin.reduceEq, and_false, ↓reduceIte]
  rw [jTriEndPoly_snoc_sum n 0 0 p q r p (by simp),
    jTriEndPoly_snoc_sum n 1 0 p q r r (by simp),
    jTriEndPoly_snoc_sum n 2 0 p q r r (by simp)]

private theorem jTriEndPoly_succ_one (R : Type*) [CommSemiring R] (n : ℕ) (p q r : R) :
    jTriEndPoly R (n + 2) 1 p q r =
      q * jTriEndPoly R (n + 1) 0 p q r +
        p * jTriEndPoly R (n + 1) 1 p q r +
        r * jTriEndPoly R (n + 1) 2 p q r := by
  rw [jTriEndPoly_succ, sum_filter_snoc_avoids13, Fin.sum_univ_three]
  simp only [Fin.reduceEq, and_false, ↓reduceIte]
  rw [jTriEndPoly_snoc_sum n 0 1 p q r q (by simp),
    jTriEndPoly_snoc_sum n 1 1 p q r p (by simp),
    jTriEndPoly_snoc_sum n 2 1 p q r r (by simp)]

private theorem jTriEndPoly_succ_two (R : Type*) [CommSemiring R] (n : ℕ) (p q r : R) :
    jTriEndPoly R (n + 2) 2 p q r =
      q * jTriEndPoly R (n + 1) 1 p q r +
        p * jTriEndPoly R (n + 1) 2 p q r := by
  rw [jTriEndPoly_succ, sum_filter_snoc_avoids13, Fin.sum_univ_three]
  simp only [Fin.reduceEq, and_true, ↓reduceIte, zero_add]
  rw [jTriEndPoly_snoc_sum n 1 2 p q r q (by simp),
    jTriEndPoly_snoc_sum n 2 2 p q r p (by simp)]

@[simp]
theorem jEndPoly_one (R : Type*) [CommSemiring R] (i : Fin 3) (p q : R) :
    jEndPoly R 1 i p q = 1 := by
  rw [jEndPoly_eq_jTriEndPoly, jTriEndPoly_one]

theorem sum_jEndPoly (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    ∑ i : Fin 3, jEndPoly R (n + 1) i p q = jPoly R (n + 1) p q := by
  simp_rw [jEndPoly_eq_jTriEndPoly]
  simpa [jPoly_def] using sum_jTriEndPoly R n p q 1

/-- Recurrence for $j_{n,1}$ (0-indexed `0`) from Subsection 3.1. -/
theorem jEndPoly_succ_zero (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    jEndPoly R (n + 2) 0 p q =
      p * jEndPoly R (n + 1) 0 p q + jEndPoly R (n + 1) 1 p q + jEndPoly R (n + 1) 2 p q := by
  simp_rw [jEndPoly_eq_jTriEndPoly]
  simpa using jTriEndPoly_succ_zero R n p q 1

/-- Recurrence for $j_{n,2}$ (0-indexed `1`) from Subsection 3.1. -/
theorem jEndPoly_succ_one (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    jEndPoly R (n + 2) 1 p q =
      q * jEndPoly R (n + 1) 0 p q + p * jEndPoly R (n + 1) 1 p q + jEndPoly R (n + 1) 2 p q := by
  simp_rw [jEndPoly_eq_jTriEndPoly]
  simpa using jTriEndPoly_succ_one R n p q 1

/-- Recurrence for $j_{n,3}$ (0-indexed `2`) from Subsection 3.1. -/
theorem jEndPoly_succ_two (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    jEndPoly R (n + 2) 2 p q =
      q * jEndPoly R (n + 1) 1 p q + p * jEndPoly R (n + 1) 2 p q := by
  simp_rw [jEndPoly_eq_jTriEndPoly]
  simpa using jTriEndPoly_succ_two R n p q 1

/-! ## Generating functions $f_1, f_2, f_3$ and Theorem 3.3 -/

/-- Ordinary generating function $f(x; p, q) = \sum_{n \ge 0} j_n(p, q) x^n$. -/
def jGenFun (R : Type*) [CommSemiring R] (p q : R) : R⟦X⟧ :=
  PowerSeries.mk (jPoly R · p q)

theorem jGenFun_def (R : Type*) [CommSemiring R] (p q : R) :
    jGenFun R p q = PowerSeries.mk (jPoly R · p q) :=
  (rfl)

@[simp]
theorem coeff_jGenFun (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    PowerSeries.coeff n (jGenFun R p q) = jPoly R n p q := by
  rw [jGenFun_def, PowerSeries.coeff_mk]

/-- Ordinary generating function $f_i(x; p, q) = \sum_{n \ge 1} j_{n,i}(p, q) x^n$
for $i \in \mathrm{Fin}\,3$ (corresponding to $f_1, f_2, f_3$). -/
def jEndGenFun (R : Type*) [CommSemiring R] (i : Fin 3) (p q : R) : R⟦X⟧ :=
  PowerSeries.mk (jEndPoly R · i p q)

theorem jEndGenFun_def (R : Type*) [CommSemiring R] (i : Fin 3) (p q : R) :
    jEndGenFun R i p q = PowerSeries.mk (jEndPoly R · i p q) :=
  (rfl)

@[simp]
theorem coeff_jEndGenFun (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin 3) (p q : R) :
    PowerSeries.coeff n (jEndGenFun R i p q) = jEndPoly R n i p q := by
  rw [jEndGenFun_def, PowerSeries.coeff_mk]

theorem jGenFun_eq_one_add_sum (R : Type*) [CommSemiring R] (p q : R) :
    jGenFun R p q = 1 + jEndGenFun R 0 p q + jEndGenFun R 1 p q + jEndGenFun R 2 p q := by
  ext n
  cases n with
  | zero =>
    rw [coeff_jGenFun, jPoly_zero, map_add, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_jEndGenFun, coeff_jEndGenFun,
      coeff_jEndGenFun, jEndPoly_zero, jEndPoly_zero, jEndPoly_zero, add_zero, add_zero, add_zero]
  | succ m =>
    have hsum := sum_jEndPoly R m p q
    rw [Fin.sum_univ_three] at hsum
    simp only [coeff_jGenFun, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      coeff_jEndGenFun, zero_add]
    exact hsum.symm

/-- Denominator $1 - 3px + (3p^2 - 2q)x^2 + (2pq - p^3 - q^2)x^3$ of Theorem 3.3. -/
noncomputable def jDenom (R : Type*) [CommRing R] (p q : R) : R⟦X⟧ :=
  1 - PowerSeries.C (3 * p) * PowerSeries.X +
    PowerSeries.C (3 * p ^ 2 - 2 * q) * PowerSeries.X ^ 2 +
    PowerSeries.C (2 * p * q - p ^ 3 - q ^ 2) * PowerSeries.X ^ 3

theorem jDenom_def (R : Type*) [CommRing R] (p q : R) :
    jDenom R p q =
      1 - PowerSeries.C (3 * p) * PowerSeries.X +
        PowerSeries.C (3 * p ^ 2 - 2 * q) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 * p * q - p ^ 3 - q ^ 2) * PowerSeries.X ^ 3 :=
  (rfl)

@[simp]
theorem constantCoeff_jDenom (R : Type*) [CommRing R] (p q : R) :
    PowerSeries.constantCoeff (jDenom R p q) = 1 := by
  rw [jDenom_def]
  simp [pow_succ']

private theorem jTriEndGenFun_sys (R : Type*) [CommRing R] (p q r : R) :
    let g0 : R⟦X⟧ := PowerSeries.mk (jTriEndPoly R · 0 p q r)
    let g1 : R⟦X⟧ := PowerSeries.mk (jTriEndPoly R · 1 p q r)
    let g2 : R⟦X⟧ := PowerSeries.mk (jTriEndPoly R · 2 p q r)
    ((1 - PowerSeries.C p * PowerSeries.X) * g0 =
        PowerSeries.X + PowerSeries.C r * PowerSeries.X * (g1 + g2)) ∧
    ((1 - PowerSeries.C p * PowerSeries.X) * g1 =
        PowerSeries.X + PowerSeries.C q * PowerSeries.X * g0 +
          PowerSeries.C r * PowerSeries.X * g2) ∧
    ((1 - PowerSeries.C p * PowerSeries.X) * g2 =
        PowerSeries.X + PowerSeries.C q * PowerSeries.X * g1) := by
  dsimp only
  have h00 : ∀ i, jTriEndPoly R 0 i p q r = 0 := fun i ↦ by simp [jTriEndPoly]
  refine ⟨?_, ?_, ?_⟩
  · ext n
    rw [sub_mul, one_mul, mul_add, map_sub, map_add, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_X]
    cases n with
    | zero => simp [h00]
    | succ m =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk]
      cases m with
      | zero => simp [jTriEndPoly_one, h00]
      | succ k =>
        rw [ite_eq_right_iff.mpr (by omega), zero_add, jTriEndPoly_succ_zero]
        ring
  · ext n
    rw [sub_mul, one_mul, map_sub, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    cases n with
    | zero => simp [h00]
    | succ m =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk]
      cases m with
      | zero => simp [jTriEndPoly_one, h00]
      | succ k =>
        rw [ite_eq_right_iff.mpr (by omega), zero_add, jTriEndPoly_succ_one]
        ring
  · ext n
    rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    cases n with
    | zero => simp [h00]
    | succ m =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq'', PowerSeries.coeff_mk]
      cases m with
      | zero => simp [jTriEndPoly_one, h00]
      | succ k =>
        rw [ite_eq_right_iff.mpr (by omega), zero_add, jTriEndPoly_succ_two]
        ring

/-- Generating function linear system for $f_1, f_2, f_3$ (Subsection 3.1). -/
theorem jEndGenFun_system (R : Type*) [CommRing R] (p q : R) :
    ((1 - PowerSeries.C p * PowerSeries.X) * jEndGenFun R 0 p q =
        PowerSeries.X + PowerSeries.X * (jEndGenFun R 1 p q + jEndGenFun R 2 p q)) ∧
    ((1 - PowerSeries.C p * PowerSeries.X) * jEndGenFun R 1 p q =
        PowerSeries.X + PowerSeries.X * (PowerSeries.C q * jEndGenFun R 0 p q +
          jEndGenFun R 2 p q)) ∧
    ((1 - PowerSeries.C p * PowerSeries.X) * jEndGenFun R 2 p q =
        PowerSeries.X + PowerSeries.C q * PowerSeries.X * jEndGenFun R 1 p q) := by
  have h := jTriEndGenFun_sys R p q 1
  have hf : ∀ i : Fin 3, PowerSeries.mk (jTriEndPoly R · i p q 1) = jEndGenFun R i p q := by
    intro i; ext n; simp [jEndPoly_eq_jTriEndPoly]
  rw [hf 0, hf 1, hf 2] at h
  rcases h with ⟨h0, h1, h2⟩
  rw [map_one, one_mul] at h0 h1
  refine ⟨h0, ?_, h2⟩
  linear_combination h1

private lemma jDenom_eq_u_poly (R : Type*) [CommRing R] (p q : R) :
    jDenom R p q =
      (1 - PowerSeries.C p * PowerSeries.X) ^ 3 -
        2 * PowerSeries.C q * PowerSeries.X ^ 2 * (1 - PowerSeries.C p * PowerSeries.X) -
        PowerSeries.C q ^ 2 * PowerSeries.X ^ 3 := by
  rw [jDenom_def]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Explicit formula for $f_1(x)$ (Subsection 3.1):
$\mathrm{jDenom}(p, q) \cdot f_1 = x (1 + (1 - p) x)^2$. -/
theorem jDenom_mul_jEndGenFun_zero (R : Type*) [CommRing R] (p q : R) :
    jDenom R p q * jEndGenFun R 0 p q =
      PowerSeries.X * (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := jEndGenFun_system R p q
  rw [jDenom_eq_u_poly]
  set u : R⟦X⟧ := 1 - PowerSeries.C p * PowerSeries.X
  have hN : PowerSeries.X * (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 2 =
      PowerSeries.X * (u + PowerSeries.X) ^ 2 := by
    simp only [u, map_sub, map_one]; ring
  rw [hN]
  linear_combination
    (u ^ 2 - PowerSeries.C q * PowerSeries.X ^ 2) * e0 +
    (PowerSeries.X * u + PowerSeries.C q * PowerSeries.X ^ 2) * e1 +
    (PowerSeries.X * u + PowerSeries.X ^ 2) * e2

/-- Explicit formula for $f_2(x)$ (Subsection 3.1). -/
theorem jDenom_mul_jEndGenFun_one (R : Type*) [CommRing R] (p q : R) :
    jDenom R p q * jEndGenFun R 1 p q =
      PowerSeries.X * (1 + PowerSeries.C (1 + q - 2 * p) * PowerSeries.X +
        PowerSeries.C ((p - 1) * (p - q)) * PowerSeries.X ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := jEndGenFun_system R p q
  rw [jDenom_eq_u_poly]
  set u : R⟦X⟧ := 1 - PowerSeries.C p * PowerSeries.X
  have hN :
      PowerSeries.X * (1 + PowerSeries.C (1 + q - 2 * p) * PowerSeries.X +
        PowerSeries.C ((p - 1) * (p - q)) * PowerSeries.X ^ 2) =
      PowerSeries.X * (u ^ 2 + (1 + PowerSeries.C q) * PowerSeries.X * u +
        PowerSeries.C q * PowerSeries.X ^ 2) := by
    simp only [u, map_add, map_sub, map_mul, map_one, map_ofNat]; ring
  rw [hN]
  linear_combination
    (PowerSeries.C q * PowerSeries.X * u) * e0 +
    (u ^ 2) * e1 +
    (PowerSeries.X * u + PowerSeries.C q * PowerSeries.X ^ 2) * e2

/-- Explicit formula for $f_3(x)$ (Subsection 3.1). -/
theorem jDenom_mul_jEndGenFun_two (R : Type*) [CommRing R] (p q : R) :
    jDenom R p q * jEndGenFun R 2 p q =
      PowerSeries.X * (1 + PowerSeries.C (q - 2 * p) * PowerSeries.X +
        PowerSeries.C (p ^ 2 + q ^ 2 - p * q - q) * PowerSeries.X ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := jEndGenFun_system R p q
  rw [jDenom_eq_u_poly]
  set u : R⟦X⟧ := 1 - PowerSeries.C p * PowerSeries.X
  have hN :
      PowerSeries.X * (1 + PowerSeries.C (q - 2 * p) * PowerSeries.X +
        PowerSeries.C (p ^ 2 + q ^ 2 - p * q - q) * PowerSeries.X ^ 2) =
      PowerSeries.X * (u ^ 2 + PowerSeries.C q * PowerSeries.X * u +
        (PowerSeries.C q ^ 2 - PowerSeries.C q) * PowerSeries.X ^ 2) := by
    simp only [u, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [hN]
  linear_combination
    (PowerSeries.C q ^ 2 * PowerSeries.X ^ 2) * e0 +
    (PowerSeries.C q * PowerSeries.X * u) * e1 +
    (u ^ 2 - PowerSeries.C q * PowerSeries.X ^ 2) * e2

/-- Explicit field-inverse formula for $f_1(x)$ (Subsection 3.1, `main.tex` line 288). -/
theorem jEndGenFun_zero_eq_mul_inv (K : Type*) [Field K] (p q : K) :
    jEndGenFun K 0 p q =
      PowerSeries.X * (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 2 * (jDenom K p q)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (jDenom K p q) ≠ 0 := by
    rw [constantCoeff_jDenom]
    exact one_ne_zero
  calc
    jEndGenFun K 0 p q
        = (jDenom K p q)⁻¹ * (jDenom K p q * jEndGenFun K 0 p q) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]
    _ = PowerSeries.X * (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 2 * (jDenom K p q)⁻¹ := by
          rw [jDenom_mul_jEndGenFun_zero, mul_comm]

/-- Explicit field-inverse formula for $f_2(x)$ (Subsection 3.1, `main.tex` line 289). -/
theorem jEndGenFun_one_eq_mul_inv (K : Type*) [Field K] (p q : K) :
    jEndGenFun K 1 p q =
      PowerSeries.X * (1 + PowerSeries.C (1 + q - 2 * p) * PowerSeries.X +
        PowerSeries.C ((p - 1) * (p - q)) * PowerSeries.X ^ 2) * (jDenom K p q)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (jDenom K p q) ≠ 0 := by
    rw [constantCoeff_jDenom]
    exact one_ne_zero
  calc
    jEndGenFun K 1 p q
        = (jDenom K p q)⁻¹ * (jDenom K p q * jEndGenFun K 1 p q) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]
    _ = PowerSeries.X * (1 + PowerSeries.C (1 + q - 2 * p) * PowerSeries.X +
          PowerSeries.C ((p - 1) * (p - q)) * PowerSeries.X ^ 2) * (jDenom K p q)⁻¹ := by
          rw [jDenom_mul_jEndGenFun_one, mul_comm]

/-- Explicit field-inverse formula for $f_3(x)$ (Subsection 3.1, `main.tex` line 290). -/
theorem jEndGenFun_two_eq_mul_inv (K : Type*) [Field K] (p q : K) :
    jEndGenFun K 2 p q =
      PowerSeries.X * (1 + PowerSeries.C (q - 2 * p) * PowerSeries.X +
        PowerSeries.C (p ^ 2 + q ^ 2 - p * q - q) * PowerSeries.X ^ 2) * (jDenom K p q)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (jDenom K p q) ≠ 0 := by
    rw [constantCoeff_jDenom]
    exact one_ne_zero
  calc
    jEndGenFun K 2 p q
        = (jDenom K p q)⁻¹ * (jDenom K p q * jEndGenFun K 2 p q) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]
    _ = PowerSeries.X * (1 + PowerSeries.C (q - 2 * p) * PowerSeries.X +
          PowerSeries.C (p ^ 2 + q ^ 2 - p * q - q) * PowerSeries.X ^ 2) * (jDenom K p q)⁻¹ := by
          rw [jDenom_mul_jEndGenFun_two, mul_comm]

/-- Theorem 3.3, product form over any commutative ring:
$$\bigl(1 - 3px + (3p^2 - 2q)x^2 + (2pq - p^3 - q^2)x^3\bigr) f(x; p, q) = (1 + (1 - p)x)^3.$$ -/
theorem jDenom_mul_jGenFun (R : Type*) [CommRing R] (p q : R) :
    jDenom R p q * jGenFun R p q =
      (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 3 := by
  rw [jGenFun_eq_one_add_sum, mul_add, mul_add, mul_add, mul_one,
    jDenom_mul_jEndGenFun_zero, jDenom_mul_jEndGenFun_one, jDenom_mul_jEndGenFun_two, jDenom_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- Theorem 3.3, inverse form over a field $K$. -/
theorem jGenFun_eq_mul_inv (K : Type*) [Field K] (p q : K) :
    jGenFun K p q = (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 3 * (jDenom K p q)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (jDenom K p q) ≠ 0 := by
    rw [constantCoeff_jDenom]
    exact one_ne_zero
  calc
    jGenFun K p q = (jDenom K p q)⁻¹ * (jDenom K p q * jGenFun K p q) := by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]
    _ = (1 + PowerSeries.C (1 - p) * PowerSeries.X) ^ 3 * (jDenom K p q)⁻¹ := by
      rw [jDenom_mul_jGenFun, mul_comm]

/-- Specialization $p = q = 1$ of Theorem 3.3: $(1 - 3x + x^2) f(x; 1, 1) = 1$. -/
theorem jGenFun_one_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (3 : R) * PowerSeries.X + PowerSeries.X ^ 2) * jGenFun R 1 1 = 1 := by
  have h := jDenom_mul_jGenFun R 1 1
  have hD : jDenom R 1 1 = 1 - PowerSeries.C (3 : R) * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [jDenom_def]
    simp [map_sub, map_ofNat]
    ring
  rw [hD] at h
  simpa using h

/-! ## Descent generating function `\eqref{deseq}` -/

/-- Ordinary generating function $1 + \sum_{n \ge 1} (\sum_{\pi \in \mathcal{J}_n}
p^{\mathrm{lev}(\pi)} q^{\mathrm{des}(\pi)}) x^n$. -/
def jLevDesGenFun (R : Type*) [CommSemiring R] (p q : R) : R⟦X⟧ :=
  PowerSeries.mk (jLevDesPoly R · p q)

theorem jLevDesGenFun_def (R : Type*) [CommSemiring R] (p q : R) :
    jLevDesGenFun R p q = PowerSeries.mk (jLevDesPoly R · p q) :=
  (rfl)

@[simp]
theorem coeff_jLevDesGenFun (R : Type*) [CommSemiring R] (n : ℕ) (p q : R) :
    PowerSeries.coeff n (jLevDesGenFun R p q) = jLevDesPoly R n p q := by
  rw [jLevDesGenFun_def, PowerSeries.coeff_mk]

/-- Denominator $1 - 3px + (3p^2 - 2q)x^2 + (2pq - p^3 - q)x^3$ of `\eqref{deseq}`. -/
noncomputable def jLevDesDenom (R : Type*) [CommRing R] (p q : R) : R⟦X⟧ :=
  1 - PowerSeries.C (3 * p) * PowerSeries.X +
    PowerSeries.C (3 * p ^ 2 - 2 * q) * PowerSeries.X ^ 2 +
    PowerSeries.C (2 * p * q - p ^ 3 - q) * PowerSeries.X ^ 3

theorem jLevDesDenom_def (R : Type*) [CommRing R] (p q : R) :
    jLevDesDenom R p q =
      1 - PowerSeries.C (3 * p) * PowerSeries.X +
        PowerSeries.C (3 * p ^ 2 - 2 * q) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 * p * q - p ^ 3 - q) * PowerSeries.X ^ 3 :=
  (rfl)

/-- Substitution relation from $\mathrm{lev}(\pi) + \mathrm{asc}(\pi) + \mathrm{des}(\pi) = n - 1$
explaining `\eqref{deseq}`: for $n \ge 1$ and $q \ne 0$ in a field $K$,
$j^{\mathrm{des}}_n(p, q) = q^{n-1} j_n(p / q, q^{-1})$. -/
theorem jLevDesPoly_eq_subst {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (p : K) {q : K}
    (hq : q ≠ 0) :
    jLevDesPoly K n p q = q ^ (n - 1) * jPoly K n (p / q) q⁻¹ := by
  rw [jLevDesPoly_def, jPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsum : levCount w.1 + ascCount w.1 + desCount w.1 = n - 1 :=
    levCount_add_ascCount_add_desCount hn w.1
  rw [← hsum, pow_add, pow_add, div_pow, inv_pow]
  field_simp [hq]

/-- Descent generating function equation `\eqref{deseq}` (product form over any commutative ring):
$$(1 - 3px + (3p^2 - 2q)x^2 + (2pq - p^3 - q)x^3)(g(x; p, q) - 1) =
  3x + (3q - 6p + 2)x^2 + (3p^2 + q^2 - 3pq - 2p + 1)x^3.$$ -/
theorem jLevDesDenom_mul_jLevDesGenFun_sub_one (R : Type*) [CommRing R] (p q : R) :
    jLevDesDenom R p q * (jLevDesGenFun R p q - 1) =
      PowerSeries.C (3 : R) * PowerSeries.X +
        PowerSeries.C (3 * q - 6 * p + 2) * PowerSeries.X ^ 2 +
        PowerSeries.C (3 * p ^ 2 + q ^ 2 - 3 * p * q - 2 * p + 1) * PowerSeries.X ^ 3 := by
  let g0 : R⟦X⟧ := PowerSeries.mk (jTriEndPoly R · 0 p 1 q)
  let g1 : R⟦X⟧ := PowerSeries.mk (jTriEndPoly R · 1 p 1 q)
  let g2 : R⟦X⟧ := PowerSeries.mk (jTriEndPoly R · 2 p 1 q)
  have hsum : jLevDesGenFun R p q - 1 = g0 + g1 + g2 := by
    ext n
    cases n with
    | zero =>
      rw [map_sub, coeff_jLevDesGenFun, jLevDesPoly_zero, PowerSeries.coeff_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_self, map_add, map_add]
      simp [g0, g1, g2, jTriEndPoly]
    | succ m =>
      have hs := sum_jTriEndPoly R m p 1 q
      rw [Fin.sum_univ_three] at hs
      simp only [g0, g1, g2, map_sub, map_add, coeff_jLevDesGenFun, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, sub_zero, PowerSeries.coeff_mk]
      simpa [jLevDesPoly_def] using hs.symm
  obtain ⟨e0, e1, e2⟩ := jTriEndGenFun_sys R p 1 q
  change (1 - PowerSeries.C p * PowerSeries.X) * g0 =
      PowerSeries.X + PowerSeries.C q * PowerSeries.X * (g1 + g2) at e0
  change (1 - PowerSeries.C p * PowerSeries.X) * g1 =
      PowerSeries.X + PowerSeries.C (1 : R) * PowerSeries.X * g0 +
        PowerSeries.C q * PowerSeries.X * g2 at e1
  change (1 - PowerSeries.C p * PowerSeries.X) * g2 =
      PowerSeries.X + PowerSeries.C (1 : R) * PowerSeries.X * g1 at e2
  rw [map_one, one_mul] at e1 e2
  rw [hsum, jLevDesDenom_def]
  set u : R⟦X⟧ := 1 - PowerSeries.C p * PowerSeries.X
  have hlhs :
      (u ^ 3 - 2 * PowerSeries.C q * PowerSeries.X ^ 2 * u -
          PowerSeries.C q * PowerSeries.X ^ 3) * (g0 + g1 + g2) =
        (u ^ 2 + PowerSeries.X * u + PowerSeries.X ^ 2 - PowerSeries.C q * PowerSeries.X ^ 2) *
          PowerSeries.X +
        (u ^ 2 + (PowerSeries.C q + 1) * PowerSeries.X * u +
          PowerSeries.C q * PowerSeries.X ^ 2) * PowerSeries.X +
        (u ^ 2 + 2 * PowerSeries.C q * PowerSeries.X * u +
          PowerSeries.C q ^ 2 * PowerSeries.X ^ 2) * PowerSeries.X := by
    linear_combination
      (u ^ 2 + PowerSeries.X * u + PowerSeries.X ^ 2 - PowerSeries.C q * PowerSeries.X ^ 2) * e0 +
      (u ^ 2 + (PowerSeries.C q + 1) * PowerSeries.X * u +
        PowerSeries.C q * PowerSeries.X ^ 2) * e1 +
      (u ^ 2 + 2 * PowerSeries.C q * PowerSeries.X * u +
        PowerSeries.C q ^ 2 * PowerSeries.X ^ 2) * e2
  have hD :
      1 - PowerSeries.C (3 * p) * PowerSeries.X +
        PowerSeries.C (3 * p ^ 2 - 2 * q) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 * p * q - p ^ 3 - q) * PowerSeries.X ^ 3 =
      u ^ 3 - 2 * PowerSeries.C q * PowerSeries.X ^ 2 * u -
        PowerSeries.C q * PowerSeries.X ^ 3 := by
    simp only [u, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hD, hlhs]
  simp only [u, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

@[simp]
theorem constantCoeff_jLevDesDenom (R : Type*) [CommRing R] (p q : R) :
    PowerSeries.constantCoeff (jLevDesDenom R p q) = 1 := by
  rw [jLevDesDenom_def]
  simp [pow_succ']

/-- Descent generating function `\eqref{deseq}`, field-inverse form over a field $K$. -/
theorem jLevDesGenFun_sub_one_eq_mul_inv (K : Type*) [Field K] (p q : K) :
    jLevDesGenFun K p q - 1 =
      (PowerSeries.C (3 : K) * PowerSeries.X +
        PowerSeries.C (3 * q - 6 * p + 2) * PowerSeries.X ^ 2 +
        PowerSeries.C (3 * p ^ 2 + q ^ 2 - 3 * p * q - 2 * p + 1) * PowerSeries.X ^ 3) *
      (jLevDesDenom K p q)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (jLevDesDenom K p q) ≠ 0 := by
    rw [constantCoeff_jLevDesDenom]
    exact one_ne_zero
  calc
    jLevDesGenFun K p q - 1
        = (jLevDesDenom K p q)⁻¹ * (jLevDesDenom K p q * (jLevDesGenFun K p q - 1)) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0, one_mul]
    _ = _ := by
          rw [jLevDesDenom_mul_jLevDesGenFun_sub_one, mul_comm]

/-- Rescaled substitution identity in `\eqref{deseq}` (`main.tex` line 314):
for $q \ne 0$, $(1 / q) (f(q x; p / q, q^{-1}) - 1) = g(x; p, q) - 1$. -/
theorem jLevDesGenFun_sub_one_eq_subst {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0) :
    (1 / q) • (PowerSeries.mk (fun n ↦ q ^ n * jPoly K n (p / q) q⁻¹) - 1) =
      jLevDesGenFun K p q - 1 := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, PowerSeries.coeff_mk, pow_zero, one_mul,
      jPoly_zero, PowerSeries.coeff_zero_one, sub_self, mul_zero, map_sub, coeff_jLevDesGenFun,
      jLevDesPoly_zero, PowerSeries.coeff_zero_one, sub_self]
  | succ m =>
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      sub_zero, map_sub, coeff_jLevDesGenFun, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), sub_zero,
      jLevDesPoly_eq_subst (Nat.succ_pos m) p hq]
    simp only [Nat.succ_sub_one, one_div, pow_succ']
    field_simp [hq]

end Papers.arxiv_2504_03013
