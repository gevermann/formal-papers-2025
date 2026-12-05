module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2501_01152.MotzkinEvenBijections

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic Kernel Method and Functional Equation for Even $k$-Motzkin Paths

Formalizes the bivariate generating-series setup and cleared-denominator kernel functional
equation `\label{eq:dagger}` in Subsection `\label{even}` of Jun Yan's *Lattice paths enumerations
weighted by ascent lengths* (`arXiv:2501.01152`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_01152.evalPolySeries`,
  `Papers.arxiv_2501_01152.coeff_evalPolySeries`,
  `Papers.arxiv_2501_01152.evalPolySeries_C`,
  `Papers.arxiv_2501_01152.evalPolySeries_X`,
  `Papers.arxiv_2501_01152.evalPolySeries_map_C`: ring homomorphism evaluating $R[y]\llbracket
  Z \rrbracket$ at an arbitrary series $y_0 \in R\llbracket Z \rrbracket$.
- `Papers.arxiv_2501_01152.evenMotzkinPrefixFinset`,
  `Papers.arxiv_2501_01152.evenMotzkinHeightPoly`,
  `Papers.arxiv_2501_01152.coeff_zero_evenMotzkinHeightPoly`,
  `Papers.arxiv_2501_01152.evenMotzkinHeightPoly_recurrence`: $n$-step nonnegative prefixes
  $\mathfrak{M}_n^{(k)}$, height polynomials $M_n(y)$, and cleared-denominator recurrence.
- `Papers.arxiv_2501_01152.evenMotzkinHeightSeries`,
  `Papers.arxiv_2501_01152.evenMotzkinF0Series`,
  `Papers.arxiv_2501_01152.evenMotzkinF1Series`,
  `Papers.arxiv_2501_01152.evenMotzkin_functional_eq`,
  `Papers.arxiv_2501_01152.evenMotzkin_functional_eq_subst_sq`: bivariate series $M(x, y)$,
  boundary series $F_0(x), F_1(x)$, and functional equation `\label{eq:dagger}` before and after
  substituting $x \mapsto Z^2$.

## Source correspondence

- `main.tex`, Subsection `\label{even}`, proof of the main theorem
  up to equation `\label{eq:dagger}` (lines 530–544).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped Polynomial PowerSeries

section KernelSetup

private theorem coeff_evalPolySeries_mul_aux {R : Type*} [CommRing R] (y₀ : R⟦X⟧)
    (G H : R[X]⟦X⟧) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - m) ((PowerSeries.coeff m (G * H)).eval₂ PowerSeries.C y₀) =
      ∑ uv ∈ Finset.antidiagonal n,
        (∑ a ∈ Finset.range (uv.1 + 1),
            PowerSeries.coeff (uv.1 - a) ((PowerSeries.coeff a G).eval₂ PowerSeries.C y₀)) *
          (∑ b ∈ Finset.range (uv.2 + 1),
            PowerSeries.coeff (uv.2 - b) ((PowerSeries.coeff b H).eval₂ PowerSeries.C y₀)) := by
  let ev : R[X] →+* R⟦X⟧ := Polynomial.eval₂RingHom PowerSeries.C y₀
  let p : ℕ → R⟦X⟧ := fun m ↦ ev (PowerSeries.coeff m G)
  let q : ℕ → R⟦X⟧ := fun m ↦ ev (PowerSeries.coeff m H)
  change (∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - m) (ev (PowerSeries.coeff m (G * H)))) =
    ∑ uv ∈ Finset.antidiagonal n,
      (∑ a ∈ Finset.range (uv.1 + 1), PowerSeries.coeff (uv.1 - a) (p a)) *
        (∑ b ∈ Finset.range (uv.2 + 1), PowerSeries.coeff (uv.2 - b) (q b))
  have hLHS :
      (∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (ev (PowerSeries.coeff m (G * H)))) =
        ∑ x ∈ (Finset.range (n + 1)).sigma
            (fun m ↦ (Finset.antidiagonal m).sigma fun _ ↦ Finset.antidiagonal (n - m)),
          PowerSeries.coeff x.2.2.1 (p x.2.1.1) * PowerSeries.coeff x.2.2.2 (q x.2.1.2) := by
    have hstep :
        (∑ m ∈ Finset.range (n + 1),
            PowerSeries.coeff (n - m) (ev (PowerSeries.coeff m (G * H)))) =
          ∑ m ∈ Finset.range (n + 1), ∑ ab ∈ Finset.antidiagonal m,
            ∑ cd ∈ Finset.antidiagonal (n - m),
              PowerSeries.coeff cd.1 (p ab.1) * PowerSeries.coeff cd.2 (q ab.2) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_mul, map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, PowerSeries.coeff_mul]
    rw [hstep]; simp_rw [Finset.sum_sigma']
  have hRHS :
      (∑ uv ∈ Finset.antidiagonal n,
          (∑ a ∈ Finset.range (uv.1 + 1), PowerSeries.coeff (uv.1 - a) (p a)) *
            (∑ b ∈ Finset.range (uv.2 + 1), PowerSeries.coeff (uv.2 - b) (q b))) =
        ∑ y ∈ (Finset.antidiagonal n).sigma
            (fun uv ↦ (Finset.range (uv.1 + 1)).sigma fun _ ↦ Finset.range (uv.2 + 1)),
          PowerSeries.coeff (y.1.1 - y.2.1) (p y.2.1) *
            PowerSeries.coeff (y.1.2 - y.2.2) (q y.2.2) := by
    simp_rw [Finset.sum_mul_sum, Finset.sum_sigma']
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ⟨x.2.1.1, x.2.1.2⟩⟩)
    (fun ⟨m, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, by omega, by omega⟩)
    (fun ⟨m₁, ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩⟩ hx₁ ⟨m₂, ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩⟩ hx₂ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx₁ hx₂
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain ⟨ha, hb⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
      have hb' : b₁ = b₂ := eq_of_heq hb
      subst ha hb'
      have h11 : a₁ + c₁ = a₁ + c₂ := congrArg Prod.fst h1
      have h12 : b₁ + d₁ = b₁ + d₂ := congrArg Prod.snd h1
      have hc : c₁ = c₂ := by omega
      have hd : d₁ = d₂ := by omega
      have hm : m₁ = m₂ := by omega
      subst hc hd hm; rfl)
    (fun ⟨⟨u, v⟩, ⟨a, b⟩⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hy
      refine ⟨⟨a + b, ⟨(a, b), (u - a, v - b)⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial, by omega⟩
      · apply Sigma.ext
        · dsimp only; exact Prod.ext (by omega) (by omega)
        · exact heq_of_eq rfl)
    (fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ _ ↦ by simp)

/-- Evaluates a bivariate power series `G = ∑ m, P_m(y) Z^m : R[X]⟦X⟧` at `y ↦ y₀ : R⟦X⟧`,
producing `∑ m, (P_m.eval₂ C y₀) * Z^m : R⟦X⟧` as a ring homomorphism for any `y₀ : R⟦X⟧`. -/
noncomputable def evalPolySeries {R : Type*} [CommRing R] (y₀ : R⟦X⟧) : R[X]⟦X⟧ →+* R⟦X⟧ where
  toFun G := PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1),
    PowerSeries.coeff (n - m) ((PowerSeries.coeff m G).eval₂ PowerSeries.C y₀)
  map_one' := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_one]
  map_mul' G H := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simpa [PowerSeries.coeff_mk] using coeff_evalPolySeries_mul_aux y₀ G H n
  map_zero' := PowerSeries.ext fun n ↦ by simp
  map_add' G H := PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_mk, Finset.sum_add_distrib]

/-- Explicit unfolding of `evalPolySeries`. -/
theorem evalPolySeries_def {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (G : R[X]⟦X⟧) :
    evalPolySeries y₀ G = PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - m) ((PowerSeries.coeff m G).eval₂ PowerSeries.C y₀) := by rfl

@[simp]
theorem coeff_evalPolySeries {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (G : R[X]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (evalPolySeries y₀ G) = ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - m) ((PowerSeries.coeff m G).eval₂ PowerSeries.C y₀) := by
  rw [evalPolySeries_def, PowerSeries.coeff_mk]

@[simp]
theorem evalPolySeries_C {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (p : R[X]) :
    evalPolySeries y₀ (PowerSeries.C p) = p.eval₂ PowerSeries.C y₀ := PowerSeries.ext fun n ↦ by
  rw [coeff_evalPolySeries, Finset.sum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_C]

@[simp]
theorem evalPolySeries_X {R : Type*} [CommRing R] (y₀ : R⟦X⟧) :
    evalPolySeries y₀ (PowerSeries.X : R[X]⟦X⟧) = (PowerSeries.X : R⟦X⟧) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_evalPolySeries]
    rcases n with _ | _ | n
    · simp
    · rw [Finset.sum_eq_single 1] <;> simp +contextual [PowerSeries.coeff_X]
    · rw [Finset.sum_eq_single 1] <;> simp +contextual [PowerSeries.coeff_X]

@[simp]
theorem evalPolySeries_map_C {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (H : R⟦X⟧) :
    evalPolySeries y₀ (PowerSeries.map Polynomial.C H) = H := PowerSeries.ext fun n ↦ by
  rw [coeff_evalPolySeries, Finset.sum_eq_single n]
  · simp
  · intro m hm hmn
    have hmle : m < n := by rw [Finset.mem_range] at hm; omega
    simp [PowerSeries.coeff_map, PowerSeries.coeff_C, show n - m ≠ 0 by omega]
  · simp

/-- Finiteness of $n$-step nonnegative prefixes from `(0, 0)` with steps in
`evenMotzkinStepSet k`. -/
theorem finite_evenMotzkinPrefixSet (k : ℕ+) (n : ℕ) :
    {P : List (ℤ × ℤ) | P.length = n ∧ (∀ s ∈ P, s ∈ evenMotzkinStepSet k) ∧
      ∀ Q, Q <+: P → 0 ≤ (pathEnd (0, 0) Q).2}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton ([] : List (ℤ × ℤ))).subset fun P hP ↦ ?_
    simp [List.length_eq_zero_iff.mp hP.1]
  | succ n ih =>
    have hstep : (evenMotzkinStepSet k).Finite := by
      rw [evenMotzkinStepSet_def]; exact (Set.finite_singleton _).insert _ |>.insert _
    refine ((ih.prod hstep).image fun p ↦ p.1 ++ [p.2]).subset fun P hP ↦ ?_
    rcases List.eq_nil_or_concat P with rfl | ⟨Q, s, hPeq⟩
    · simp at hP
    · rw [List.concat_eq_append] at hPeq; subst hPeq
      have hQlen : Q.length = n := by
        have := hP.1; simp only [List.length_append, List.length_singleton] at this; omega
      exact ⟨(Q, s), ⟨⟨hQlen, fun t ht ↦ hP.2.1 t (by simp [ht]),
        fun R hR ↦ hP.2.2 R (hR.trans ⟨[s], rfl⟩)⟩, hP.2.1 s (by simp)⟩, rfl⟩

/-- The finite set $\mathfrak{M}_n^{(k)}$ of $n$-step nonnegative paths starting at `(0, 0)` with
step set `evenMotzkinStepSet k`. -/
noncomputable def evenMotzkinPrefixFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  (finite_evenMotzkinPrefixSet k n).toFinset

/-- Explicit unfolding of `evenMotzkinPrefixFinset`. -/
theorem evenMotzkinPrefixFinset_def (k : ℕ+) (n : ℕ) :
    evenMotzkinPrefixFinset k n = (finite_evenMotzkinPrefixSet k n).toFinset := by rfl

@[simp, grind =]
theorem mem_evenMotzkinPrefixFinset_iff (k : ℕ+) (n : ℕ) {P : List (ℤ × ℤ)} :
    P ∈ evenMotzkinPrefixFinset k n ↔
      P.length = n ∧ (∀ s ∈ P, s ∈ evenMotzkinStepSet k) ∧
        ∀ Q, Q <+: P → 0 ≤ (pathEnd (0, 0) Q).2 := by
  rw [evenMotzkinPrefixFinset_def, Set.Finite.mem_toFinset]; rfl

private lemma pathEnd_fst_eq_length_of_steps {k : ℕ+} {P : List (ℤ × ℤ)}
    (hmem : ∀ s ∈ P, s ∈ evenMotzkinStepSet k) :
    (pathEnd (0, 0) P).1 = (P.length : ℤ) := by
  induction P with
  | nil => simp
  | cons s ss ih =>
    have hs1 : s.1 = 1 := by
      rcases (mem_evenMotzkinStepSet_iff k s).mp (hmem s (by simp)) with rfl | rfl | rfl <;> rfl
    have hss := ih fun t ht ↦ hmem t (by simp [ht])
    rw [pathEnd_cons, pathEnd_eq_add_pathEnd_zero, zero_add, hs1, hss]; simp [add_comm]

private lemma prefix_concat_cases {α : Type*} {R Q : List α} {s : α} (hR : R <+: Q ++ [s]) :
    R <+: Q ∨ R = Q ++ [s] := by
  obtain ⟨T, hT⟩ := hR
  cases T with
  | nil => exact Or.inr (by simpa using hT)
  | cons _ _ =>
    left
    have hlen : R.length ≤ Q.length := by
      have := congrArg List.length hT
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have htake := congrArg (List.take R.length) hT
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    exact ⟨Q.drop R.length, by nth_rw 1 [htake]; exact List.take_append_drop R.length Q⟩

private lemma mem_evenMotzkinPrefixFinset_concat_iff (k : ℕ+) (n : ℕ) (Q : List (ℤ × ℤ))
    (s : ℤ × ℤ) :
    Q ++ [s] ∈ evenMotzkinPrefixFinset k (n + 1) ↔
      Q ∈ evenMotzkinPrefixFinset k n ∧ s ∈ evenMotzkinStepSet k ∧
        0 ≤ (pathEnd (0, 0) Q).2 + s.2 := by
  rw [mem_evenMotzkinPrefixFinset_iff, mem_evenMotzkinPrefixFinset_iff]
  constructor
  · rintro ⟨hlen, hmem, hpref⟩
    simp only [List.length_append, List.length_singleton] at hlen
    refine ⟨⟨by omega, fun t ht ↦ hmem t (by simp [ht]),
        fun R hR ↦ hpref R (hR.trans ⟨[s], rfl⟩)⟩, hmem s (by simp), ?_⟩
    simpa [pathEnd_append] using hpref (Q ++ [s]) (List.prefix_refl _)
  · rintro ⟨⟨hlen, hmem, hpref⟩, hs, hnonneg⟩
    refine ⟨by simp [hlen], fun t ht ↦ ?_, fun R hR ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ht | rfl <;> [exact hmem t ht; exact hs]
    · rcases prefix_concat_cases hR with hRQ | rfl
      · exact hpref R hRQ
      · simpa [pathEnd_append] using hnonneg

private lemma evenMotzkinPrefixFinset_succ (k : ℕ+) (n : ℕ) :
    evenMotzkinPrefixFinset k (n + 1) =
      ((evenMotzkinPrefixFinset k n).image (fun P ↦ P ++ [(1, 2 * (k : ℤ))])) ∪
      ((evenMotzkinPrefixFinset k n).image (fun P ↦ P ++ [(1, (k : ℤ) - 1)])) ∪
      (((evenMotzkinPrefixFinset k n).filter (fun P ↦ 2 ≤ (pathEnd (0, 0) P).2)).image
        (fun P ↦ P ++ [(1, -2)])) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  ext M; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · intro hM
    rcases List.eq_nil_or_concat M with rfl | ⟨Q, s, hMeq⟩
    · have := ((mem_evenMotzkinPrefixFinset_iff k (n + 1)).mp hM).1; simp at this
    · rw [List.concat_eq_append] at hMeq; subst hMeq
      obtain ⟨hQ, hs, hnonneg⟩ := (mem_evenMotzkinPrefixFinset_concat_iff k n Q s).mp hM
      rcases (mem_evenMotzkinStepSet_iff k s).mp hs with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨Q, hQ, rfl⟩)
      · exact Or.inl (Or.inr ⟨Q, hQ, rfl⟩)
      · exact Or.inr ⟨Q, ⟨hQ, by dsimp only [Prod.snd] at hnonneg; omega⟩, rfl⟩
  · rintro ((⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) | ⟨Q, ⟨hQ, hge⟩, rfl⟩)
    · have hQ0 := ((mem_evenMotzkinPrefixFinset_iff k n).mp hQ).2.2 Q (List.prefix_refl Q)
      exact (mem_evenMotzkinPrefixFinset_concat_iff k n Q _).mpr
        ⟨hQ, (mem_evenMotzkinStepSet_iff k _).mpr (Or.inl rfl), by dsimp only [Prod.snd]; omega⟩
    · have hQ0 := ((mem_evenMotzkinPrefixFinset_iff k n).mp hQ).2.2 Q (List.prefix_refl Q)
      exact (mem_evenMotzkinPrefixFinset_concat_iff k n Q _).mpr
        ⟨hQ, (mem_evenMotzkinStepSet_iff k _).mpr (Or.inr (Or.inl rfl)),
          by dsimp only [Prod.snd]; omega⟩
    · exact (mem_evenMotzkinPrefixFinset_concat_iff k n Q _).mpr
        ⟨hQ, (mem_evenMotzkinStepSet_iff k _).mpr (Or.inr (Or.inr rfl)),
          by dsimp only [Prod.snd]; omega⟩

/-- The height polynomial $M_n(y) = \sum_{M \in \mathfrak{M}_n^{(k)}} y^{h(M)}$ in
$\mathbb{C}[X]$. -/
noncomputable def evenMotzkinHeightPoly (k : ℕ+) (n : ℕ) : ℂ[X] :=
  ∑ M ∈ evenMotzkinPrefixFinset k n, (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) M).2.toNat

/-- Explicit unfolding of `evenMotzkinHeightPoly`. -/
theorem evenMotzkinHeightPoly_def (k : ℕ+) (n : ℕ) :
    evenMotzkinHeightPoly k n =
      ∑ M ∈ evenMotzkinPrefixFinset k n, (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) M).2.toNat := by
  rfl

@[simp]
theorem evenMotzkinHeightPoly_zero (k : ℕ+) : evenMotzkinHeightPoly k 0 = 1 := by
  have h0 : evenMotzkinPrefixFinset k 0 = {[]} := by
    ext P; rw [Finset.mem_singleton, mem_evenMotzkinPrefixFinset_iff]
    exact ⟨fun h ↦ List.length_eq_zero_iff.mp h.1, fun h ↦ by subst h; simp⟩
  simp [evenMotzkinHeightPoly_def, h0]

private lemma coeff_evenMotzkinHeightPoly_eq_card_filter (k : ℕ+) (n d : ℕ) :
    (evenMotzkinHeightPoly k n).coeff d =
      (((evenMotzkinPrefixFinset k n).filter
        (fun M ↦ (pathEnd (0, 0) M).2 = (d : ℤ))).card : ℂ) := by
  classical
  rw [evenMotzkinHeightPoly_def, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hnonneg := ((mem_evenMotzkinPrefixFinset_iff k n).mp hM).2.2 M (List.prefix_refl M)
  rw [Polynomial.coeff_X_pow]; split_ifs with h1 h2 h2 <;> simp <;> omega

/-- Constant coefficient of `evenMotzkinHeightPoly k ((k + 1) * n)` equals
`((evenMotzkinPathFinset k n).card : ℂ)`. -/
theorem coeff_zero_evenMotzkinHeightPoly (k : ℕ+) (n : ℕ) :
    (evenMotzkinHeightPoly k (((k : ℕ) + 1) * n)).coeff 0 =
      ((evenMotzkinPathFinset k n).card : ℂ) := by
  classical
  rw [coeff_evenMotzkinHeightPoly_eq_card_filter, Nat.cast_zero]; congr 1; symm
  refine Finset.card_bij (fun P _ ↦ P) (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ h) (fun M hM ↦ ?_)
  · have hP' := (mem_evenMotzkinPathFinset_iff k n).mp hP
    have hfst := pathEnd_fst_eq_length_of_steps fun _ hs ↦ hP'.step_mem hs
    have hlen : P.length = ((k : ℕ) + 1) * n := by
      have := congrArg Prod.fst hP'.pathEnd_eq; rw [hfst] at this; dsimp only at this
      exact_mod_cast this
    refine Finset.mem_filter.mpr ⟨(mem_evenMotzkinPrefixFinset_iff k _).mpr
      ⟨hlen, fun _ hs ↦ hP'.step_mem hs, fun Q hQ ↦ hP'.prefix_nonneg hQ⟩, ?_⟩
    simpa using congrArg Prod.snd hP'.pathEnd_eq
  · simp only [Finset.mem_filter, mem_evenMotzkinPrefixFinset_iff] at hM
    refine ⟨M, (mem_evenMotzkinPathFinset_iff k n).mpr ?_, rfl⟩
    rw [isNonnegLatticePath_iff]; refine ⟨hM.1.2.1, Prod.ext ?_ hM.2, hM.1.2.2⟩
    rw [pathEnd_fst_eq_length_of_steps hM.1.2.1, hM.1.1]

private lemma append_singleton_disjoint {A₁ A₂ : Finset (List (ℤ × ℤ))}
    {s₁ s₂ : ℤ × ℤ} (hne : s₁ ≠ s₂) :
    Disjoint (A₁.image (fun P ↦ P ++ [s₁])) (A₂.image (fun P ↦ P ++ [s₂])) := by
  rw [Finset.disjoint_left]; intro M h1 h2
  rcases Finset.mem_image.mp h1 with ⟨P₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨P₂, _, heq⟩
  have hlast : some s₂ = some s₁ := by simpa using congrArg List.getLast? heq
  exact hne (Option.some.inj hlast).symm

private lemma sum_evenMotzkin_shift (k : ℕ+) (n : ℕ) (s : ℤ × ℤ) (hs : 0 ≤ s.2) :
    (Polynomial.X : ℂ[X]) ^ 2 *
        ∑ P ∈ evenMotzkinPrefixFinset k n,
          (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) (P ++ [s])).2.toNat =
      Polynomial.X ^ (s.2.toNat + 2) * evenMotzkinHeightPoly k n := by
  rw [Finset.mul_sum, evenMotzkinHeightPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hnonneg := ((mem_evenMotzkinPrefixFinset_iff k n).mp hP).2.2 P (List.prefix_refl P)
  rw [← pow_add, ← pow_add, show 2 + (pathEnd (0, 0) (P ++ [s])).2.toNat =
      (s.2.toNat + 2) + (pathEnd (0, 0) P).2.toNat by
    simp only [pathEnd_append, pathEnd_cons, pathEnd_nil]; omega]

/-- Cleared-denominator polynomial recurrence for `evenMotzkinHeightPoly k`:
$y^2 M_{n+1}(y) = (1 + y^{k+1} + y^{2k+2}) M_n(y) - ([y^0] M_n(y)) - ([y^1] M_n(y)) y$. -/
theorem evenMotzkinHeightPoly_recurrence (k : ℕ+) (n : ℕ) :
    (Polynomial.X : ℂ[X]) ^ 2 * evenMotzkinHeightPoly k (n + 1) =
      (1 + Polynomial.X ^ ((k : ℕ) + 1) + Polynomial.X ^ (2 * (k : ℕ) + 2)) *
          evenMotzkinHeightPoly k n -
        Polynomial.C ((evenMotzkinHeightPoly k n).coeff 0) -
        Polynomial.C ((evenMotzkinHeightPoly k n).coeff 1) * Polynomial.X := by
  classical
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  let A := evenMotzkinPrefixFinset k n
  let s₀ : ℤ × ℤ := (1, 2 * (k : ℤ))
  let s₁ : ℤ × ℤ := (1, (k : ℤ) - 1)
  let s₂ : ℤ × ℤ := (1, -2)
  have h01 : s₀ ≠ s₁ := fun h ↦ by have := congrArg Prod.snd h; dsimp [s₀, s₁] at this; omega
  have h02 : s₀ ≠ s₂ := fun h ↦ by have := congrArg Prod.snd h; dsimp [s₀, s₂] at this; omega
  have h12 : s₁ ≠ s₂ := fun h ↦ by have := congrArg Prod.snd h; dsimp [s₁, s₂] at this; omega
  have hinj (s : ℤ × ℤ) : Function.Injective (fun P : List (ℤ × ℤ) ↦ P ++ [s]) :=
    fun _ _ h ↦ (List.append_left_inj [s]).mp h
  rw [evenMotzkinHeightPoly_def, evenMotzkinPrefixFinset_succ,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨append_singleton_disjoint h02, append_singleton_disjoint h12⟩),
    Finset.sum_union (append_singleton_disjoint h01),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj s₀ h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj s₁ h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj s₂ h), mul_add, mul_add]
  have hT0 := sum_evenMotzkin_shift k n s₀ (by dsimp [s₀]; omega)
  have hT1 := sum_evenMotzkin_shift k n s₁ (by dsimp [s₁]; omega)
  rw [show s₀.2.toNat + 2 = 2 * (k : ℕ) + 2 by dsimp [s₀]; omega] at hT0
  rw [show s₁.2.toNat + 2 = (k : ℕ) + 1 by dsimp [s₁]; omega] at hT1
  have hge2 : (Polynomial.X : ℂ[X]) ^ 2 * ∑ P ∈ A.filter (fun P ↦ 2 ≤ (pathEnd (0, 0) P).2),
        (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) (P ++ [s₂])).2.toNat =
      ∑ P ∈ A.filter (fun P ↦ 2 ≤ (pathEnd (0, 0) P).2),
        (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) P).2.toNat := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P hP ↦ ?_
    have h2 := (Finset.mem_filter.mp hP).2
    rw [← pow_add,
      show 2 + (pathEnd (0, 0) (P ++ [s₂])).2.toNat = (pathEnd (0, 0) P).2.toNat by
        simp only [pathEnd_append, pathEnd_cons, pathEnd_nil, s₂]; omega]
  have hlt2 : A.filter (fun P ↦ ¬ 2 ≤ (pathEnd (0, 0) P).2) =
      A.filter (fun P ↦ (pathEnd (0, 0) P).2 = 0) ∪
        A.filter (fun P ↦ (pathEnd (0, 0) P).2 = 1) := by
    ext P; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hP, hlt⟩ ↦ by
        have := ((mem_evenMotzkinPrefixFinset_iff k n).mp hP).2.2 P (List.prefix_refl P)
        rcases (by omega : (pathEnd (0, 0) P).2 = 0 ∨ (pathEnd (0, 0) P).2 = 1) with h0 | h1
        · exact Or.inl ⟨hP, h0⟩
        · exact Or.inr ⟨hP, h1⟩,
      fun h ↦ by rcases h with ⟨hP, h0⟩ | ⟨hP, h1⟩ <;> exact ⟨hP, by omega⟩⟩
  have hdisj : Disjoint (A.filter (fun P ↦ (pathEnd (0, 0) P).2 = 0))
      (A.filter (fun P ↦ (pathEnd (0, 0) P).2 = 1)) := by
    rw [Finset.disjoint_left]; intro P h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have h0 : ∑ P ∈ A.filter (fun P ↦ (pathEnd (0, 0) P).2 = 0),
        (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) P).2.toNat =
      Polynomial.C ((evenMotzkinHeightPoly k n).coeff 0) := by
    rw [coeff_evenMotzkinHeightPoly_eq_card_filter, Nat.cast_zero, map_natCast,
      Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]]; simp [A]
  have h1 : ∑ P ∈ A.filter (fun P ↦ (pathEnd (0, 0) P).2 = 1),
        (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) P).2.toNat =
      Polynomial.C ((evenMotzkinHeightPoly k n).coeff 1) * Polynomial.X := by
    rw [coeff_evenMotzkinHeightPoly_eq_card_filter, Nat.cast_one, map_natCast,
      Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]]; simp [A]
  have hpart : evenMotzkinHeightPoly k n = Polynomial.C ((evenMotzkinHeightPoly k n).coeff 0) +
      Polynomial.C ((evenMotzkinHeightPoly k n).coeff 1) * Polynomial.X +
      ∑ P ∈ A.filter (fun P ↦ 2 ≤ (pathEnd (0, 0) P).2),
        (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) P).2.toNat := by
    conv_lhs => rw [evenMotzkinHeightPoly_def,
      ← Finset.sum_filter_add_sum_filter_not A (fun P ↦ 2 ≤ (pathEnd (0, 0) P).2),
      hlt2, Finset.sum_union hdisj, h0, h1]
    abel
  rw [hT0, hT1, hge2, show ∑ P ∈ A.filter (fun P ↦ 2 ≤ (pathEnd (0, 0) P).2),
      (Polynomial.X : ℂ[X]) ^ (pathEnd (0, 0) P).2.toNat =
    evenMotzkinHeightPoly k n - Polynomial.C ((evenMotzkinHeightPoly k n).coeff 0) -
      Polynomial.C ((evenMotzkinHeightPoly k n).coeff 1) * Polynomial.X by
    linear_combination -hpart]
  ring

/-- Bivariate generating series $M(x, y) = \sum_{n \ge 0} M_n(y) x^n \in \mathbb{C}[y]\llbracket x
\rrbracket$. -/
noncomputable def evenMotzkinHeightSeries (k : ℕ+) : ℂ[X]⟦X⟧ :=
  PowerSeries.mk (evenMotzkinHeightPoly k)

/-- Explicit unfolding of `evenMotzkinHeightSeries`. -/
theorem evenMotzkinHeightSeries_def (k : ℕ+) :
    evenMotzkinHeightSeries k = PowerSeries.mk (evenMotzkinHeightPoly k) := by rfl

@[simp]
theorem coeff_evenMotzkinHeightSeries (k : ℕ+) (n : ℕ) :
    PowerSeries.coeff n (evenMotzkinHeightSeries k) = evenMotzkinHeightPoly k n := by
  simp [evenMotzkinHeightSeries_def]

/-- Axis-return generating series $F_0(x) = \sum_{n \ge 0} ([y^0] M_n(y)) x^{n+1}$. -/
noncomputable def evenMotzkinF0Series (k : ℕ+) : ℂ⟦X⟧ :=
  PowerSeries.X * PowerSeries.mk fun n ↦ (evenMotzkinHeightPoly k n).coeff 0

/-- Explicit unfolding of `evenMotzkinF0Series`. -/
theorem evenMotzkinF0Series_def (k : ℕ+) :
    evenMotzkinF0Series k =
      PowerSeries.X * PowerSeries.mk fun n ↦ (evenMotzkinHeightPoly k n).coeff 0 := by rfl

@[simp]
theorem coeff_zero_evenMotzkinF0Series (k : ℕ+) :
    PowerSeries.coeff 0 (evenMotzkinF0Series k) = 0 := by simp [evenMotzkinF0Series_def]

@[simp]
theorem coeff_succ_evenMotzkinF0Series (k : ℕ+) (n : ℕ) :
    PowerSeries.coeff (n + 1) (evenMotzkinF0Series k) = (evenMotzkinHeightPoly k n).coeff 0 := by
  simp [evenMotzkinF0Series_def, mul_comm PowerSeries.X]

/-- Height-one generating series $F_1(x) = \sum_{n \ge 0} ([y^1] M_n(y)) x^{n+1}$. -/
noncomputable def evenMotzkinF1Series (k : ℕ+) : ℂ⟦X⟧ :=
  PowerSeries.X * PowerSeries.mk fun n ↦ (evenMotzkinHeightPoly k n).coeff 1

/-- Explicit unfolding of `evenMotzkinF1Series`. -/
theorem evenMotzkinF1Series_def (k : ℕ+) :
    evenMotzkinF1Series k =
      PowerSeries.X * PowerSeries.mk fun n ↦ (evenMotzkinHeightPoly k n).coeff 1 := by rfl

@[simp]
theorem coeff_zero_evenMotzkinF1Series (k : ℕ+) :
    PowerSeries.coeff 0 (evenMotzkinF1Series k) = 0 := by simp [evenMotzkinF1Series_def]

@[simp]
theorem coeff_succ_evenMotzkinF1Series (k : ℕ+) (n : ℕ) :
    PowerSeries.coeff (n + 1) (evenMotzkinF1Series k) = (evenMotzkinHeightPoly k n).coeff 1 := by
  simp [evenMotzkinF1Series_def, mul_comm PowerSeries.X]

/-- Cleared-denominator functional equation for `evenMotzkinHeightSeries k` in `ℂ[X]⟦X⟧`. -/
theorem evenMotzkin_functional_eq (k : ℕ+) :
    (PowerSeries.C ((Polynomial.X : ℂ[X]) ^ 2) -
        PowerSeries.X *
          PowerSeries.C (1 + Polynomial.X ^ ((k : ℕ) + 1) + Polynomial.X ^ (2 * (k : ℕ) + 2))) *
      evenMotzkinHeightSeries k =
      PowerSeries.C ((Polynomial.X : ℂ[X]) ^ 2) -
        PowerSeries.map Polynomial.C (evenMotzkinF0Series k) -
        PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (evenMotzkinF1Series k) := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero =>
    simp only [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.constantCoeff_C,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evenMotzkinHeightSeries,
      evenMotzkinHeightPoly_zero, mul_one]
    have h0 : PowerSeries.constantCoeff (evenMotzkinF0Series k) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_evenMotzkinF0Series]
    have h1 : PowerSeries.constantCoeff (evenMotzkinF1Series k) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_evenMotzkinF1Series]
    simp [h0, h1]
  | succ n =>
    simp only [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n), PowerSeries.coeff_map,
      coeff_succ_evenMotzkinF0Series, coeff_succ_evenMotzkinF1Series,
      coeff_evenMotzkinHeightSeries]
    have hrec := evenMotzkinHeightPoly_recurrence k n
    linear_combination hrec

/-- Substituted functional equation (`x ↦ Z^2`) in `ℂ[X]⟦Z⟧`. -/
theorem evenMotzkin_functional_eq_subst_sq (k : ℕ+) :
    (PowerSeries.C ((Polynomial.X : ℂ[X]) ^ 2) -
        PowerSeries.X ^ 2 *
          PowerSeries.C (1 + Polynomial.X ^ ((k : ℕ) + 1) + Polynomial.X ^ (2 * (k : ℕ) + 2))) *
      (evenMotzkinHeightSeries k).subst (PowerSeries.X ^ 2 : ℂ[X]⟦X⟧) =
      PowerSeries.C ((Polynomial.X : ℂ[X]) ^ 2) -
        PowerSeries.map Polynomial.C
          ((evenMotzkinF0Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)) -
        PowerSeries.C Polynomial.X *
          PowerSeries.map Polynomial.C
            ((evenMotzkinF1Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)) := by
  have ha : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℂ[X]⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have haC : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℂ⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have h := congrArg (PowerSeries.substAlgHom ha) (evenMotzkin_functional_eq k)
  simp only [map_mul, map_sub, PowerSeries.coe_substAlgHom, PowerSeries.subst_C,
    PowerSeries.subst_X ha] at h
  have hX2 : PowerSeries.map Polynomial.C (PowerSeries.X ^ 2 : ℂ⟦X⟧) =
      (PowerSeries.X ^ 2 : ℂ[X]⟦X⟧) := by simp [map_pow, PowerSeries.map_X]
  have hF0 :
      (PowerSeries.map Polynomial.C (evenMotzkinF0Series k)).subst (PowerSeries.X ^ 2 : ℂ[X]⟦X⟧) =
        PowerSeries.map Polynomial.C
          ((evenMotzkinF0Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)) := by
    rw [← hX2]; exact (PowerSeries.map_subst haC (evenMotzkinF0Series k)).symm
  have hF1 :
      (PowerSeries.map Polynomial.C (evenMotzkinF1Series k)).subst (PowerSeries.X ^ 2 : ℂ[X]⟦X⟧) =
        PowerSeries.map Polynomial.C
          ((evenMotzkinF1Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)) := by
    rw [← hX2]; exact (PowerSeries.map_subst haC (evenMotzkinF1Series k)).symm
  rwa [hF0, hF1] at h

end KernelSetup

end Papers.arxiv_2501_01152
