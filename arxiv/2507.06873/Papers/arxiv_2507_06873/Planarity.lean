module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2507_06873.Basic
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Divisibility Relation Graphs: Planarity Classification

This file formalizes the complete classification of topological planarity for divisibility relation
graphs $D_n$ (`divisibilityGraph n`) under standard Lean axioms, using the canonical topological
planar drawing predicate `SimpleGraph.IsTopologicallyPlanar` in `ℂ`.

For a positive integer $n$, we prove that $D_n$ is topologically planar if and only if $n$ belongs
to the family $\{1, p, p^2, p^3, pq, p^2 q\}$ for distinct primes $p, q$ — equivalently, one of:
1. $n = p^r$ with $p$ prime and $0 \le r \le 3$;
2. $n = pq$ with $p, q$ prime;
3. $n = p^2 q$ with $p, q$ prime;

or equivalently, in terms of the factorization type $F(n)$ (`factorizationType n`),
$F(n) \in \{(), (1), (2), (3), (1, 1), (1, 2)\}$ (equivalently $\omega(n) \le 2$ and
$\Omega(n) \le 3$).

On the positive side, $D_{p^r}$ is isomorphic to the complete graph $K_{r+1}$ (hence planar for
$r \le 3$), $D_{pq}$ ($p \neq q$) has $4$ vertices (hence is planar), and for $D_{p^2 q}$
($p \neq q$, $6$ vertices and $12$ edges) we construct an explicit straight-line non-crossing
planar drawing of `Order.comparabilityGraph (Fin 3 × Fin 2)` in `ℂ`.

On the negative side, we establish Kuratowski non-planarity of the four minimal obstructions:
* $D_{p^4} \cong K_5$ (`not_isTopologicallyPlanar_divisibilityGraph_pow_four`);
* $D_{p^3 q}$ ($p \neq q$) contains a subgraph copy of $K_{3,3}$
  (`nonempty_copy_completeBipartiteGraph_fin3_divisibilityGraph_cube_mul_prime`,
  `not_isTopologicallyPlanar_divisibilityGraph_cube_mul_prime`);
* $D_{p^2 q^2}$ ($p \neq q$) contains an elementary subdivision of $K_5$ as a subgraph
  (`isTopologicalMinor_completeGraph_fin5_divisibilityGraph_sq_mul_sq`,
  `not_isTopologicallyPlanar_divisibilityGraph_sq_mul_sq`);
* $D_{pqr}$ ($p, q, r$ pairwise distinct primes, $8$ vertices and $19 > 3 \cdot 8 - 6$ edges)
  contains an iterated subdivision of $K_5$ as a subgraph
  (`isTopologicalMinor_completeGraph_fin5_divisibilityGraph_three_primes`,
  `not_isTopologicallyPlanar_divisibilityGraph_three_primes`).

Every positive integer outside the planar family is divisible by one of these four minimal
obstructions, transferring non-planarity upward via `divisibilityGraphEmbeddingOfDvd`.

## Main declarations

* `Papers.arxiv_2507_06873.isTopologicallyPlanar_divisibilityGraph_of_dvd`,
  `Papers.arxiv_2507_06873.not_isTopologicallyPlanar_divisibilityGraph_of_dvd`: hereditary
  planarity and upward non-planarity of $D_n$ under divisibility $m \mid n$.
* `Papers.arxiv_2507_06873.divisibilityGraphPrimePowIsoCompleteGraph`: canonical isomorphism
  $D_{p^r} \cong K_{r+1}$ for prime $p$.
* `Papers.arxiv_2507_06873.p2qPlanarVertex`,
  `Papers.arxiv_2507_06873.isTopologicallyPlanar_comparabilityGraph_fin3_fin2`,
  `Papers.arxiv_2507_06873.isTopologicallyPlanar_divisibilityGraph_sq_mul_prime`: explicit
  planar vertex placement in `ℂ` and topological planarity of $D_{p^2 q}$.
* `Papers.arxiv_2507_06873.not_isTopologicallyPlanar_divisibilityGraph_pow_four`,
  `Papers.arxiv_2507_06873.not_isTopologicallyPlanar_divisibilityGraph_cube_mul_prime`,
  `Papers.arxiv_2507_06873.not_isTopologicallyPlanar_divisibilityGraph_sq_mul_sq`,
  `Papers.arxiv_2507_06873.not_isTopologicallyPlanar_divisibilityGraph_three_primes`:
  non-planarity of the four minimal Kuratowski obstructions $D_{p^4}$, $D_{p^3 q}$, $D_{p^2 q^2}$,
  and $D_{pqr}$.
* `Papers.arxiv_2507_06873.isTopologicallyPlanar_divisibilityGraph_iff`,
  `Papers.arxiv_2507_06873.isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes`,
  `Papers.arxiv_2507_06873.isTopologicallyPlanar_divisibilityGraph_iff_factorizationType`,
  `Papers.arxiv_2507_06873.isTopologicallyPlanar_divisibilityGraph_iff_omega_le`: complete
  characterizations of topological planarity of $D_n$ for $0 < n$.

## Source correspondence

* Theorem 1.2 (1) (`arxiv_version.tex`, line 290):
  `isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes`.
* Section 2.5 introductory observation and Figures 2–3 (`arxiv_version.tex`, lines 631–646):
  `isTopologicallyPlanar_divisibilityGraph_iff_omega_le`,
  `isTopologicallyPlanar_divisibilityGraph_45`, `isTopologicallyPlanar_divisibilityGraph_27`.
* Proposition 2.17 and proof cases (1)–(5) with the three TikZ Kuratowski diagrams
  (`arxiv_version.tex`, lines 650–807):
  `isTopologicallyPlanar_divisibilityGraph_iff`,
  `isTopologicallyPlanar_divisibilityGraph_iff_factorizationType`,
  `divisibilityGraphPrimePowIsoCompleteGraph`,
  `isTopologicallyPlanar_divisibilityGraph_prime_pow_iff`,
  `isTopologicallyPlanar_divisibilityGraph_sq_mul_prime`,
  `isTopologicalMinor_completeGraph_fin5_divisibilityGraph_sq_mul_sq`,
  `not_isTopologicallyPlanar_divisibilityGraph_sq_mul_sq`,
  `nonempty_copy_completeBipartiteGraph_fin3_divisibilityGraph_cube_mul_prime`,
  `not_isTopologicallyPlanar_divisibilityGraph_cube_mul_prime`,
  `isTopologicalMinor_completeGraph_fin5_divisibilityGraph_three_primes`,
  `card_edgeFinset_divisibilityGraph_three_primes`,
  `not_isTopologicallyPlanar_divisibilityGraph_three_primes`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06873

open Function Set
open scoped Papers.arxiv_2507_06873

/-! ### 1. Divisibility monotonicity and small chain-product graph isomorphisms -/

section PermanenceAndChainIsos

/-- If `m ∣ n` with `0 < n` and `divisibilityGraph n` is topologically planar, then the induced
subgraph `divisibilityGraph m` is topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_of_dvd {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (hplan : (divisibilityGraph n).IsTopologicallyPlanar) :
    (divisibilityGraph m).IsTopologicallyPlanar :=
  (divisibilityGraphEmbeddingOfDvd hn hmn).toCopy.isTopologicallyPlanar hplan

/-- Upward propagation of non-planarity along divisibility: if `m ∣ n` with `0 < n` and
`divisibilityGraph m` is not topologically planar, then `divisibilityGraph n` is not topologically
planar. -/
theorem not_isTopologicallyPlanar_divisibilityGraph_of_dvd {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (hnot : ¬ (divisibilityGraph m).IsTopologicallyPlanar) :
    ¬ (divisibilityGraph n).IsTopologicallyPlanar :=
  fun hplan ↦ hnot (isTopologicallyPlanar_divisibilityGraph_of_dvd hn hmn hplan)

/-- Topological planarity of `divisibilityGraph n` (`0 < n`) is invariant under equality of
`factorizationType`. -/
theorem isTopologicallyPlanar_divisibilityGraph_iff_of_factorizationType_eq {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hF : factorizationType m = factorizationType n) :
    (divisibilityGraph m).IsTopologicallyPlanar ↔ (divisibilityGraph n).IsTopologicallyPlanar :=
  (divisibilityGraphIsoOfFactorizationTypeEq hm hn hF).isTopologicallyPlanar_iff

private def comparabilityGraphLinearOrderIsoCompleteGraph (L : Type*) [LinearOrder L] :
    Order.comparabilityGraph L ≃g SimpleGraph.completeGraph L where
  toEquiv := Equiv.refl L
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.top_adj, Order.comparabilityGraph_adj]
    exact ne_iff_lt_or_gt

private def singletonChainOrderIso (r : ℕ) :
    (Fin 1 → Fin (r + 1)) ≃o Fin (r + 1) where
  toEquiv := Equiv.funUnique (Fin 1) (Fin (r + 1))
  map_rel_iff' := by
    intro f g
    simp [Pi.le_def]

/-- For every prime `p` and exponent `r : ℕ`, the divisibility relation graph $D_{p^r}$ is
canonically isomorphic to the complete graph $K_{r+1}$
(`SimpleGraph.completeGraph (Fin (r + 1))`). -/
def divisibilityGraphPrimePowIsoCompleteGraph {p : ℕ} (hp : p.Prime) (r : ℕ) :
    divisibilityGraph (p ^ r) ≃g SimpleGraph.completeGraph (Fin (r + 1)) :=
  have hp1 : ∀ _ : Fin 1, p.Prime := fun _ ↦ hp
  have hinj1 : Injective (fun _ : Fin 1 ↦ p) := injective_of_subsingleton _
  have hprod1 : p ^ r = ∏ _ : Fin 1, p ^ r := by simp
  ((divisibilityGraphIsoChainProd hp1 hinj1 hprod1).trans
    (comparabilityGraphIsoOfOrderIso (singletonChainOrderIso r))).trans
    (comparabilityGraphLinearOrderIsoCompleteGraph (Fin (r + 1)))

private def fin2Val (x y : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

private def fin2ChainProdOrderIso (a b : ℕ) :
    ((i : Fin 2) → Fin (fin2Val a b i + 1)) ≃o Fin (a + 1) × Fin (b + 1) where
  toEquiv :=
    { toFun := fun f ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
      invFun := fun
        | xy, ⟨0, _⟩ => xy.1
        | xy, ⟨1, _⟩ => xy.2
      left_inv := fun f ↦ by
        ext ⟨i, hi⟩
        interval_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    intro f g
    simp only [Equiv.coe_fn_mk, Prod.le_def, Pi.le_def]
    constructor
    · rintro ⟨h0, h1⟩ ⟨i, hi⟩
      interval_cases i
      · exact h0
      · exact h1
    · exact fun h ↦ ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩

/-- For distinct primes `p ≠ q` and exponents `a, b : ℕ`, `divisibilityGraph (p ^ a * q ^ b)` is
isomorphic to `Order.comparabilityGraph (Fin (a + 1) × Fin (b + 1))`. -/
def divisibilityGraphIsoProdChain {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) :
    divisibilityGraph (p ^ a * q ^ b) ≃g
      Order.comparabilityGraph (Fin (a + 1) × Fin (b + 1)) :=
  have hp2 : ∀ i : Fin 2, (fin2Val p q i).Prime := by
    rintro ⟨i, hi⟩
    interval_cases i <;> assumption
  have hinj2 : Injective (fin2Val p q) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    interval_cases i <;> interval_cases j
    · rfl
    · exact (hpq hij).elim
    · exact (hpq hij.symm).elim
    · rfl
  have hprod2 : p ^ a * q ^ b = ∏ i : Fin 2, fin2Val p q i ^ fin2Val a b i := by
    rw [Fin.prod_univ_two]
    rfl
  (divisibilityGraphIsoChainProd hp2 hinj2 hprod2).trans
    (comparabilityGraphIsoOfOrderIso (fin2ChainProdOrderIso a b))

private def fin3Val (p q r : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => q
  | ⟨2, _⟩ => r

private def fin3CubeOrderIso :
    (Fin 3 → Fin 2) ≃o Fin 2 × Fin 2 × Fin 2 where
  toEquiv :=
    { toFun := fun f ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)
      invFun := fun
        | (x, _, _), ⟨0, _⟩ => x
        | (_, y, _), ⟨1, _⟩ => y
        | (_, _, z), ⟨2, _⟩ => z
      left_inv := fun f ↦ by
        ext ⟨i, hi⟩
        interval_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  map_rel_iff' := by
    intro f g
    simp only [Equiv.coe_fn_mk, Prod.le_def, Pi.le_def]
    constructor
    · rintro ⟨h0, h1, h2⟩ ⟨i, hi⟩
      interval_cases i
      · exact h0
      · exact h1
      · exact h2
    · exact fun h ↦ ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩⟩

/-- For pairwise distinct primes `p, q, r`, `divisibilityGraph (p * q * r)` is isomorphic to the
Boolean $3$-cube comparability graph `Order.comparabilityGraph (Fin 2 × Fin 2 × Fin 2)`. -/
def divisibilityGraphIsoThreePrimes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    divisibilityGraph (p * q * r) ≃g Order.comparabilityGraph (Fin 2 × Fin 2 × Fin 2) :=
  have hp3 : ∀ i : Fin 3, (fin3Val p q r i).Prime := by
    rintro ⟨i, hi⟩
    interval_cases i <;> assumption
  have hinj3 : Injective (fin3Val p q r) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    interval_cases i <;> interval_cases j
    · rfl
    · exact (hpq hij).elim
    · exact (hpr hij).elim
    · exact (hpq hij.symm).elim
    · rfl
    · exact (hqr hij).elim
    · exact (hpr hij.symm).elim
    · exact (hqr hij.symm).elim
    · rfl
  have hprod3 : p * q * r = ∏ i : Fin 3, fin3Val p q r i ^ (1 : ℕ) := by
    rw [Fin.prod_univ_three]
    simp [fin3Val, mul_assoc]
  (divisibilityGraphIsoChainProd (a := fun _ ↦ 1) hp3 hinj3 hprod3).trans
    (comparabilityGraphIsoOfOrderIso fin3CubeOrderIso)

end PermanenceAndChainIsos

/-! ### 2. Positive planar models: $|V| \le 4$ and explicit planar drawing of $D_{p^2 q}$ -/

section PositivePlanarModels

/-- The divisibility relation graph $D_1$ on `{1}` is topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_one :
    (divisibilityGraph 1).IsTopologicallyPlanar :=
  (divisibilityGraphPrimePowIsoCompleteGraph Nat.prime_two 0).isTopologicallyPlanar_iff.mpr
    (SimpleGraph.isTopologicallyPlanar_of_card_le_four _ (by simp))

/-- For any prime `p` and `r ≤ 3`, $D_{p^r}$ has at most $4$ vertices and is topologically
planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r ≤ 3) :
    (divisibilityGraph (p ^ r)).IsTopologicallyPlanar :=
  (divisibilityGraphPrimePowIsoCompleteGraph hp r).isTopologicallyPlanar_iff.mpr
    (SimpleGraph.isTopologicallyPlanar_of_card_le_four _ (by rw [Nat.card_fin]; omega))

/-- For any prime `p`, $D_p \cong K_2$ is topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_prime {p : ℕ} (hp : p.Prime) :
    (divisibilityGraph p).IsTopologicallyPlanar := by
  have h := isTopologicallyPlanar_divisibilityGraph_prime_pow hp (r := 1) (by decide)
  rwa [pow_one] at h

/-- For any prime `p`, $D_{p^2} \cong K_3$ is topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_prime_sq {p : ℕ} (hp : p.Prime) :
    (divisibilityGraph (p ^ 2)).IsTopologicallyPlanar :=
  isTopologicallyPlanar_divisibilityGraph_prime_pow hp (by decide)

/-- For any prime `p`, $D_{p^3} \cong K_4$ is topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_prime_cube {p : ℕ} (hp : p.Prime) :
    (divisibilityGraph (p ^ 3)).IsTopologicallyPlanar :=
  isTopologicallyPlanar_divisibilityGraph_prime_pow hp (by decide)

/-- For any primes `p` and `q` (distinct or equal), $D_{pq}$ has at most $4$ vertices and is
topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_mul_primes {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    (divisibilityGraph (p * q)).IsTopologicallyPlanar := by
  by_cases hpq : p = q
  · subst hpq
    rw [← sq]
    exact isTopologicallyPlanar_divisibilityGraph_prime_sq hp
  · have hiso := divisibilityGraphIsoProdChain hp hq hpq 1 1
    rw [pow_one, pow_one] at hiso
    exact hiso.isTopologicallyPlanar_iff.mpr
      (SimpleGraph.isTopologicallyPlanar_of_card_le_four _ (by simp))

/-- Explicit straight-line planar vertex placement for `Order.comparabilityGraph (Fin 3 × Fin 2)`
(modeling $D_{p^2 q}$ for distinct primes $p \neq q$) in `ℂ`: the minimum `(0, 0)` and maximum
`(2, 1)` are placed at `i` and `-i` on the imaginary axis, while the four intermediate elements
`(0, 1)`, `(1, 1)`, `(1, 0)`, `(2, 0)` (whose comparability subgraph is a $4$-vertex path) are
placed consecutively along the positive real axis at `1, 2, 3, 4`. -/
def p2qPlanarVertex : Fin 3 × Fin 2 → ℂ
  | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Complex.I
  | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => -Complex.I
  | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 3
  | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 4

/-- Explicit pattern-matching specification of `p2qPlanarVertex`. -/
theorem p2qPlanarVertex_def (v : Fin 3 × Fin 2) :
    p2qPlanarVertex v =
      match v with
      | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Complex.I
      | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => -Complex.I
      | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
      | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
      | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 3
      | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 4 := by
  fin_cases v <;> rfl

/-- Placement of the minimum `(0, 0)` at `Complex.I` in `p2qPlanarVertex`. -/
@[simp, grind =]
theorem p2qPlanarVertex_zero_zero : p2qPlanarVertex (0, 0) = Complex.I := by rfl

/-- Placement of the maximum `(2, 1)` at `-Complex.I` in `p2qPlanarVertex`. -/
@[simp, grind =]
theorem p2qPlanarVertex_two_one : p2qPlanarVertex (2, 1) = -Complex.I := by rfl

/-- Placement of `(0, 1)` at `1 : ℂ` in `p2qPlanarVertex`. -/
@[simp, grind =]
theorem p2qPlanarVertex_zero_one : p2qPlanarVertex (0, 1) = 1 := by rfl

/-- Placement of `(1, 1)` at `2 : ℂ` in `p2qPlanarVertex`. -/
@[simp, grind =]
theorem p2qPlanarVertex_one_one : p2qPlanarVertex (1, 1) = 2 := by rfl

/-- Placement of `(1, 0)` at `3 : ℂ` in `p2qPlanarVertex`. -/
@[simp, grind =]
theorem p2qPlanarVertex_one_zero : p2qPlanarVertex (1, 0) = 3 := by rfl

/-- Placement of `(2, 0)` at `4 : ℂ` in `p2qPlanarVertex`. -/
@[simp, grind =]
theorem p2qPlanarVertex_two_zero : p2qPlanarVertex (2, 0) = 4 := by rfl

private theorem p2qPlanarVertex_re_im (v : Fin 3 × Fin 2) :
    (p2qPlanarVertex v).re =
        (match v with
        | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 0
        | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => 0
        | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
        | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
        | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 3
        | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 4) ∧
      (p2qPlanarVertex v).im =
        (match v with
        | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 1
        | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => -1
        | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 0
        | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 0
        | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 0
        | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 0) := by
  fin_cases v <;> simp

private theorem injective_p2qPlanarVertex : Injective p2qPlanarVertex := by
  intro u v huv
  have hre := (p2qPlanarVertex_re_im u).1.symm.trans
    ((congrArg Complex.re huv).trans (p2qPlanarVertex_re_im v).1)
  have him := (p2qPlanarVertex_re_im u).2.symm.trans
    ((congrArg Complex.im huv).trans (p2qPlanarVertex_re_im v).2)
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; linarith)

private theorem p2q_adj_sym2_cases {u v : Fin 3 × Fin 2}
    (h : (Order.comparabilityGraph (Fin 3 × Fin 2)).Adj u v) :
    s(u, v) = s((0, 0), (2, 1)) ∨
    (∃ w : Fin 3 × Fin 2, s(u, v) = s((0, 0), w) ∧
      (p2qPlanarVertex w).im = 0 ∧ 1 ≤ (p2qPlanarVertex w).re) ∨
    (∃ w : Fin 3 × Fin 2, s(u, v) = s((2, 1), w) ∧
      (p2qPlanarVertex w).im = 0 ∧ 1 ≤ (p2qPlanarVertex w).re) ∨
    s(u, v) = s((0, 1), (1, 1)) ∨
    s(u, v) = s((1, 1), (1, 0)) ∨
    s(u, v) = s((1, 0), (2, 0)) := by
  rw [Order.comparabilityGraph_adj] at h
  fin_cases u <;> fin_cases v
  all_goals
    first
    | (exfalso; revert h; decide)
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))
    | exact Or.inr (Or.inl ⟨(0, 1), by decide, by simp, by simp⟩)
    | exact Or.inr (Or.inl ⟨(1, 1), by decide, by simp, by simp⟩)
    | exact Or.inr (Or.inl ⟨(1, 0), by decide, by simp, by simp⟩)
    | exact Or.inr (Or.inl ⟨(2, 0), by decide, by simp, by simp⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨(0, 1), by decide, by simp, by simp⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨(1, 1), by decide, by simp, by simp⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨(1, 0), by decide, by simp, by simp⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨(2, 0), by decide, by simp, by simp⟩))

private theorem p2q_mem_segment_Ioo_of_sym2_eq {u v a b : Fin 3 × Fin 2}
    (he : s(u, v) = s(a, b)) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (p2qPlanarVertex u) (p2qPlanarVertex v) ''
      Ioo (0 : unitInterval) 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z.re = (1 - t) * (p2qPlanarVertex a).re + t * (p2qPlanarVertex b).re ∧
      z.im = (1 - t) * (p2qPlanarVertex a).im + t * (p2qPlanarVertex b).im := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(t : ℝ), ht0, ht1, by simp, by simp⟩
  · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩
    · simp; ring
    · simp; ring

private theorem p2q_edge_locus {u v : Fin 3 × Fin 2}
    (h : (Order.comparabilityGraph (Fin 3 × Fin 2)).Adj u v) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (p2qPlanarVertex u) (p2qPlanarVertex v) ''
      Ioo (0 : unitInterval) 1) :
    (s(u, v) = s((0, 0), (2, 1)) ∧ z.re = 0 ∧ -1 < z.im ∧ z.im < 1) ∨
    (∃ w : Fin 3 × Fin 2, s(u, v) = s((0, 0), w) ∧ (p2qPlanarVertex w).im = 0 ∧
      0 < z.re ∧ 0 < z.im ∧ z.im < 1 ∧ z.re = (1 - z.im) * (p2qPlanarVertex w).re) ∨
    (∃ w : Fin 3 × Fin 2, s(u, v) = s((2, 1), w) ∧ (p2qPlanarVertex w).im = 0 ∧
      0 < z.re ∧ -1 < z.im ∧ z.im < 0 ∧ z.re = (1 + z.im) * (p2qPlanarVertex w).re) ∨
    (s(u, v) = s((0, 1), (1, 1)) ∧ z.im = 0 ∧ 1 < z.re ∧ z.re < 2) ∨
    (s(u, v) = s((1, 1), (1, 0)) ∧ z.im = 0 ∧ 2 < z.re ∧ z.re < 3) ∨
    (s(u, v) = s((1, 0), (2, 0)) ∧ z.im = 0 ∧ 3 < z.re ∧ z.re < 4) := by
  rcases p2q_adj_sym2_cases h with
    he | ⟨w, he, hw_im, hw_re⟩ | ⟨w, he, hw_im, hw_re⟩ | he | he | he
  · obtain ⟨t, ht0, ht1, hre, him⟩ := p2q_mem_segment_Ioo_of_sym2_eq he hz
    simp only [p2qPlanarVertex_zero_zero, p2qPlanarVertex_two_one, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im] at hre him
    exact Or.inl ⟨he, by linarith, by linarith, by linarith⟩
  · obtain ⟨t, ht0, ht1, hre, him⟩ := p2q_mem_segment_Ioo_of_sym2_eq he hz
    simp only [p2qPlanarVertex_zero_zero, Complex.I_re, Complex.I_im, hw_im] at hre him
    exact Or.inr (Or.inl ⟨w, he, hw_im, by nlinarith, by linarith, by linarith, by nlinarith⟩)
  · obtain ⟨t, ht0, ht1, hre, him⟩ := p2q_mem_segment_Ioo_of_sym2_eq he hz
    simp only [p2qPlanarVertex_two_one, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, hw_im] at hre him
    exact Or.inr (Or.inr (Or.inl
      ⟨w, he, hw_im, by nlinarith, by linarith, by linarith, by nlinarith⟩))
  · obtain ⟨t, ht0, ht1, hre, him⟩ := p2q_mem_segment_Ioo_of_sym2_eq he hz
    simp only [p2qPlanarVertex_zero_one, p2qPlanarVertex_one_one, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat] at hre him
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he, by linarith, by linarith, by linarith⟩)))
  · obtain ⟨t, ht0, ht1, hre, him⟩ := p2q_mem_segment_Ioo_of_sym2_eq he hz
    simp only [p2qPlanarVertex_one_one, p2qPlanarVertex_one_zero, Complex.re_ofNat,
      Complex.im_ofNat] at hre him
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he, by linarith, by linarith, by linarith⟩))))
  · obtain ⟨t, ht0, ht1, hre, him⟩ := p2q_mem_segment_Ioo_of_sym2_eq he hz
    simp only [p2qPlanarVertex_one_zero, p2qPlanarVertex_two_zero, Complex.re_ofNat,
      Complex.im_ofNat] at hre him
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨he, by linarith, by linarith, by linarith⟩))))

private theorem isPlanarDrawing_comparabilityGraph_fin3_fin2 :
    (Order.comparabilityGraph (Fin 3 × Fin 2)).IsPlanarDrawing p2qPlanarVertex
      (fun u v _ ↦ _root_.Path.segment (p2qPlanarVertex u) (p2qPlanarVertex v)) := by
  refine SimpleGraph.isPlanarDrawing_iff.mpr
    ⟨injective_p2qPlanarVertex,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_p2qPlanarVertex.ne h.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v h w hmem
    have hloc := p2q_edge_locus h hmem
    obtain ⟨hw_re, hw_im⟩ := p2qPlanarVertex_re_im w
    fin_cases w <;> dsimp only at hw_re hw_im
    all_goals
      rcases hloc with ⟨_, hre, him1, him2⟩ | ⟨_, _, _, _, him1, him2, _⟩ |
          ⟨_, _, _, _, him1, him2, _⟩ | ⟨_, him0, hre1, hre2⟩ |
          ⟨_, him0, hre1, hre2⟩ | ⟨_, him0, hre1, hre2⟩ <;> linarith
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ hne ?_
    have hl := p2q_edge_locus h hz
    have hl' := p2q_edge_locus h' hz'
    rcases hl with ⟨he, hre0, _, _⟩ | ⟨w, he, hw_im, hre_pos, him_pos, him_lt1, hline⟩ |
        ⟨w, he, hw_im, hre_pos, him_gt, him_neg, hline⟩ |
        ⟨he, him0, h1, h2⟩ | ⟨he, him0, h2, h3⟩ | ⟨he, him0, h3, h4⟩
    · rcases hl' with ⟨he', _, _, _⟩ | ⟨_, _, _, hre', _, _, _⟩ | ⟨_, _, _, hre', _, _, _⟩ |
          ⟨_, _, h1', _⟩ | ⟨_, _, h2', _⟩ | ⟨_, _, h3', _⟩
      · exact he.trans he'.symm
      all_goals exfalso; linarith
    · rcases hl' with ⟨_, hre0', _, _⟩ | ⟨w', he', hw'_im, _, _, _, hline'⟩ |
          ⟨_, _, _, _, _, him_neg', _⟩ | ⟨_, him0', _, _⟩ | ⟨_, him0', _, _⟩ | ⟨_, him0', _, _⟩
      · exfalso; linarith
      · have hre_eq : (p2qPlanarVertex w).re = (p2qPlanarVertex w').re :=
          mul_left_cancel₀ (by linarith) (hline.symm.trans hline')
        have hw_eq : w = w' := injective_p2qPlanarVertex
          (Complex.ext hre_eq (hw_im.trans hw'_im.symm))
        exact he.trans (hw_eq ▸ he'.symm)
      all_goals exfalso; linarith
    · rcases hl' with ⟨_, hre0', _, _⟩ | ⟨_, _, _, _, him_pos', _, _⟩ |
          ⟨w', he', hw'_im, _, _, _, hline'⟩ | ⟨_, him0', _, _⟩ |
          ⟨_, him0', _, _⟩ | ⟨_, him0', _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · have hre_eq : (p2qPlanarVertex w).re = (p2qPlanarVertex w').re :=
          mul_left_cancel₀ (by linarith) (hline.symm.trans hline')
        have hw_eq : w = w' := injective_p2qPlanarVertex
          (Complex.ext hre_eq (hw_im.trans hw'_im.symm))
        exact he.trans (hw_eq ▸ he'.symm)
      all_goals exfalso; linarith
    · rcases hl' with ⟨_, hre0', _, _⟩ | ⟨_, _, _, _, him_pos', _, _⟩ |
          ⟨_, _, _, _, _, him_neg', _⟩ | ⟨he', _, _, _⟩ | ⟨_, _, h2', _⟩ | ⟨_, _, h3', _⟩ <;>
        first | exact he.trans he'.symm | (exfalso; linarith)
    · rcases hl' with ⟨_, hre0', _, _⟩ | ⟨_, _, _, _, him_pos', _, _⟩ |
          ⟨_, _, _, _, _, him_neg', _⟩ | ⟨_, _, _, h2'⟩ | ⟨he', _, _, _⟩ | ⟨_, _, h3', _⟩ <;>
        first | exact he.trans he'.symm | (exfalso; linarith)
    · rcases hl' with ⟨_, hre0', _, _⟩ | ⟨_, _, _, _, him_pos', _, _⟩ |
          ⟨_, _, _, _, _, him_neg', _⟩ | ⟨_, _, _, h2'⟩ | ⟨_, _, _, h3'⟩ | ⟨he', _, _, _⟩ <;>
        first | exact he.trans he'.symm | (exfalso; linarith)

/-- The $6$-vertex, $12$-edge comparability graph `Order.comparabilityGraph (Fin 3 × Fin 2)` is
topologically planar. -/
theorem isTopologicallyPlanar_comparabilityGraph_fin3_fin2 :
    (Order.comparabilityGraph (Fin 3 × Fin 2)).IsTopologicallyPlanar :=
  isPlanarDrawing_comparabilityGraph_fin3_fin2.isTopologicallyPlanar

/-- For distinct primes `p ≠ q`, the $6$-vertex divisibility relation graph $D_{p^2 q}$ is
topologically planar. -/
theorem isTopologicallyPlanar_divisibilityGraph_sq_mul_prime {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (divisibilityGraph (p ^ 2 * q)).IsTopologicallyPlanar := by
  have hiso := divisibilityGraphIsoProdChain hp hq hpq 2 1
  rw [pow_one] at hiso
  exact hiso.isTopologicallyPlanar_iff.mpr isTopologicallyPlanar_comparabilityGraph_fin3_fin2

/-- For any primes `p` and `q` (distinct or equal), $D_{p^2 q}$ is topologically planar (reducing
to $D_{p^3} \cong K_4$ when $p = q$). -/
theorem isTopologicallyPlanar_divisibilityGraph_sq_mul_prime_of_prime {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    (divisibilityGraph (p ^ 2 * q)).IsTopologicallyPlanar := by
  by_cases hpq : p = q
  · subst hpq
    have hpow : p ^ 2 * p = p ^ 3 := by ring
    rw [hpow]
    exact isTopologicallyPlanar_divisibilityGraph_prime_cube hp
  · exact isTopologicallyPlanar_divisibilityGraph_sq_mul_prime hp hq hpq

/-- Concrete planar witness $D_{27} = D_{3^3}$ ($F(27) = (3)$). -/
theorem isTopologicallyPlanar_divisibilityGraph_27 :
    (divisibilityGraph 27).IsTopologicallyPlanar := by
  have h27 : (27 : ℕ) = 3 ^ 3 := by decide
  rw [h27]
  exact isTopologicallyPlanar_divisibilityGraph_prime_cube (by decide)

/-- Concrete planar witness $D_{45} = D_{3^2 \cdot 5}$ ($F(45) = (1, 2)$). -/
theorem isTopologicallyPlanar_divisibilityGraph_45 :
    (divisibilityGraph 45).IsTopologicallyPlanar := by
  have h45 : (45 : ℕ) = 3 ^ 2 * 5 := by decide
  rw [h45]
  exact isTopologicallyPlanar_divisibilityGraph_sq_mul_prime (by decide) (by decide) (by decide)

end PositivePlanarModels

/-! ### 3. The four minimal non-planar Kuratowski obstructions -/

section MinimalObstructions

/-- **First minimal obstruction ($D_{p^4} \cong K_5$)**: for every prime `p`,
`divisibilityGraph (p ^ 4)` is not topologically planar. -/
theorem not_isTopologicallyPlanar_divisibilityGraph_pow_four {p : ℕ} (hp : p.Prime) :
    ¬ (divisibilityGraph (p ^ 4)).IsTopologicallyPlanar := by
  rw [(divisibilityGraphPrimePowIsoCompleteGraph hp 4).isTopologicallyPlanar_iff]
  exact SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5

/-- For any prime `p` and exponent `r : ℕ`, `divisibilityGraph (p ^ r)` is topologically planar
if and only if `r ≤ 3`. -/
theorem isTopologicallyPlanar_divisibilityGraph_prime_pow_iff {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (divisibilityGraph (p ^ r)).IsTopologicallyPlanar ↔ r ≤ 3 := by
  refine ⟨fun hplan ↦ ?_, isTopologicallyPlanar_divisibilityGraph_prime_pow hp⟩
  by_contra hr
  exact not_isTopologicallyPlanar_divisibilityGraph_of_dvd (pow_pos hp.pos r)
    (Nat.pow_dvd_pow p (by omega : 4 ≤ r)) (not_isTopologicallyPlanar_divisibilityGraph_pow_four hp)
    hplan

private def k33VertexFin4Fin2 : Fin 3 ⊕ Fin 3 → Fin 4 × Fin 2
  | Sum.inl ⟨0, _⟩ => (0, 0)
  | Sum.inl ⟨1, _⟩ => (1, 0)
  | Sum.inl ⟨2, _⟩ => (0, 1)
  | Sum.inr ⟨0, _⟩ => (1, 1)
  | Sum.inr ⟨1, _⟩ => (2, 1)
  | Sum.inr ⟨2, _⟩ => (3, 1)

private def copyK33ComparabilityFin4Fin2 :
    SimpleGraph.Copy (completeBipartiteGraph (Fin 3) (Fin 3))
      (Order.comparabilityGraph (Fin 4 × Fin 2)) where
  toHom :=
    { toFun := k33VertexFin4Fin2
      map_rel' := by
        rintro (i | i) (j | j) hadj
        · simp at hadj
        · rw [Order.comparabilityGraph_adj]
          fin_cases i <;> fin_cases j <;> decide
        · rw [Order.comparabilityGraph_adj]
          fin_cases i <;> fin_cases j <;> decide
        · simp at hadj }
  injective' := by
    intro u v heq
    fin_cases u <;> fin_cases v <;> first | rfl | cases heq

/-- For distinct primes `p ≠ q`, $D_{p^3 q}$ contains a subgraph copy of $K_{3,3}$
(`completeBipartiteGraph (Fin 3) (Fin 3)`), realized on left part `{1, p, q}` and right part
`{pq, p^2 q, p^3 q}`. -/
theorem nonempty_copy_completeBipartiteGraph_fin3_divisibilityGraph_cube_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nonempty (SimpleGraph.Copy (completeBipartiteGraph (Fin 3) (Fin 3))
      (divisibilityGraph (p ^ 3 * q))) := by
  have hiso := divisibilityGraphIsoProdChain hp hq hpq 3 1
  rw [pow_one] at hiso
  exact ⟨hiso.symm.toCopy.comp copyK33ComparabilityFin4Fin2⟩

/-- **Second minimal obstruction ($D_{p^3 q}$ contains $K_{3,3}$)**: for distinct primes `p ≠ q`,
`divisibilityGraph (p ^ 3 * q)` is not topologically planar. -/
theorem not_isTopologicallyPlanar_divisibilityGraph_cube_mul_prime {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    ¬ (divisibilityGraph (p ^ 3 * q)).IsTopologicallyPlanar := by
  obtain ⟨f⟩ := nonempty_copy_completeBipartiteGraph_fin3_divisibilityGraph_cube_mul_prime hp hq hpq
  exact fun hplan ↦
    SimpleGraph.not_isTopologicallyPlanar_completeBipartiteGraph_fin3
      (f.isTopologicallyPlanar hplan)

private def k5SubdivFin3Fin3 : Fin 5 ⊕ Unit → Fin 3 × Fin 3
  | Sum.inl ⟨0, _⟩ => (0, 0)
  | Sum.inl ⟨1, _⟩ => (1, 0)
  | Sum.inl ⟨2, _⟩ => (0, 1)
  | Sum.inl ⟨3, _⟩ => (2, 1)
  | Sum.inl ⟨4, _⟩ => (2, 2)
  | Sum.inr () => (1, 1)

private def copySubdivK5ComparabilityFin3Fin3 :
    SimpleGraph.Copy ((SimpleGraph.completeGraph (Fin 5)).subdivideEdge s(1, 2))
      (Order.comparabilityGraph (Fin 3 × Fin 3)) where
  toHom :=
    { toFun := k5SubdivFin3Fin3
      map_rel' := by
        rintro (i | ⟨⟩) (j | ⟨⟩) hadj
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.top_adj] at hadj
          rw [Order.comparabilityGraph_adj]
          fin_cases i <;> fin_cases j <;>
            first | (exfalso; revert hadj; decide) | decide
        · rw [SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hadj
          rw [Order.comparabilityGraph_adj]
          rcases hadj with rfl | rfl <;> decide +revert
        · rw [SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff] at hadj
          rw [Order.comparabilityGraph_adj]
          rcases hadj with rfl | rfl <;> decide +revert
        · exact (SimpleGraph.subdivideEdge_adj_inr_inr _ _ _ _ hadj).elim }
  injective' := by
    intro u v heq
    fin_cases u <;> fin_cases v <;> first | rfl | cases heq

/-- For distinct primes `p ≠ q`, $D_{p^2 q^2}$ contains $K_5$ (`SimpleGraph.completeGraph (Fin 5)`)
as a topological minor: branch vertices `{1, p, q, p^2 q, p^2 q^2}` form $9$ direct edges and the
pair `{p, q}` is joined through the subdivision vertex `pq`. -/
theorem isTopologicalMinor_completeGraph_fin5_divisibilityGraph_sq_mul_sq {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    SimpleGraph.IsTopologicalMinor (SimpleGraph.completeGraph (Fin 5))
      (divisibilityGraph (p ^ 2 * q ^ 2)) := by
  have hadj12 : (SimpleGraph.completeGraph (Fin 5)).Adj 1 2 := by decide
  have hminor : SimpleGraph.IsTopologicalMinor (SimpleGraph.completeGraph (Fin 5))
      (Order.comparabilityGraph (Fin 3 × Fin 3)) :=
    hadj12.isTopologicalMinor_subdivideEdge.trans
      copySubdivK5ComparabilityFin3Fin3.isTopologicalMinor
  exact (divisibilityGraphIsoProdChain hp hq hpq 2 2).symm.isTopologicalMinor_congr_right.mp hminor

/-- **Third minimal obstruction ($D_{p^2 q^2}$ contains a subdivision of $K_5$)**: for distinct
primes `p ≠ q`, `divisibilityGraph (p ^ 2 * q ^ 2)` is not topologically planar. -/
theorem not_isTopologicallyPlanar_divisibilityGraph_sq_mul_sq {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    ¬ (divisibilityGraph (p ^ 2 * q ^ 2)).IsTopologicallyPlanar :=
  fun hplan ↦ hplan.not_isTopologicalMinor_completeGraph_fin5
    (isTopologicalMinor_completeGraph_fin5_divisibilityGraph_sq_mul_sq hp hq hpq)

private abbrev k5CubeSubdivGraph : SimpleGraph (((Fin 5 ⊕ Unit) ⊕ Unit) ⊕ Unit) :=
  ((((SimpleGraph.completeGraph (Fin 5)).subdivideEdge s(1, 2)).subdivideEdge
    s(Sum.inl 3, Sum.inl 2)).subdivideEdge s(Sum.inr (), Sum.inl (Sum.inl 2)))

private def k5SubdivCubeVertex : (((Fin 5 ⊕ Unit) ⊕ Unit) ⊕ Unit) → Fin 2 × Fin 2 × Fin 2
  | Sum.inl (Sum.inl (Sum.inl ⟨0, _⟩)) => (0, 0, 0)
  | Sum.inl (Sum.inl (Sum.inl ⟨1, _⟩)) => (1, 0, 0)
  | Sum.inl (Sum.inl (Sum.inl ⟨2, _⟩)) => (0, 0, 1)
  | Sum.inl (Sum.inl (Sum.inl ⟨3, _⟩)) => (1, 1, 0)
  | Sum.inl (Sum.inl (Sum.inl ⟨4, _⟩)) => (1, 1, 1)
  | Sum.inl (Sum.inl (Sum.inr ())) => (1, 0, 1)
  | Sum.inl (Sum.inr ()) => (0, 1, 0)
  | Sum.inr () => (0, 1, 1)

private def copySubdivK5ComparabilityCube :
    SimpleGraph.Copy k5CubeSubdivGraph
      (Order.comparabilityGraph (Fin 2 × Fin 2 × Fin 2)) where
  toHom :=
    { toFun := k5SubdivCubeVertex
      map_rel' := by
        rintro (((i | ⟨⟩) | ⟨⟩) | ⟨⟩) (((j | ⟨⟩) | ⟨⟩) | ⟨⟩) hadj
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
            SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.top_adj] at hadj
          fin_cases i <;> fin_cases j <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
            SimpleGraph.subdivideEdge_adj_inl_inr] at hadj
          fin_cases i <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inr] at hadj
          fin_cases i <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · rw [SimpleGraph.subdivideEdge_adj_inl_inr] at hadj
          fin_cases i <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
            SimpleGraph.subdivideEdge_adj_inr_inl] at hadj
          fin_cases j <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · exact (SimpleGraph.subdivideEdge_adj_inr_inr _ _ _ _ hadj.1.1).elim
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inr] at hadj
          exfalso; revert hadj; decide +revert
        · rw [SimpleGraph.subdivideEdge_adj_inl_inr] at hadj
          exfalso; revert hadj; decide +revert
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inr_inl] at hadj
          fin_cases j <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inr_inl] at hadj
          exfalso; revert hadj; decide +revert
        · exact (SimpleGraph.subdivideEdge_adj_inr_inr _ _ _ _ hadj.1).elim
        · clear hadj; rw [Order.comparabilityGraph_adj]; decide +revert
        · rw [SimpleGraph.subdivideEdge_adj_inr_inl] at hadj
          fin_cases j <;>
            first | (exfalso; revert hadj; decide +revert) |
              (rw [Order.comparabilityGraph_adj]; decide +revert)
        · rw [SimpleGraph.subdivideEdge_adj_inr_inl] at hadj
          exfalso; revert hadj; decide +revert
        · clear hadj; rw [Order.comparabilityGraph_adj]; decide +revert
        · exact (SimpleGraph.subdivideEdge_adj_inr_inr _ _ _ _ hadj).elim }
  injective' := by
    intro u v heq
    fin_cases u <;> fin_cases v <;> first | rfl | cases heq

/-- For pairwise distinct primes `p, q, r`, $D_{pqr}$ contains $K_5$
(`SimpleGraph.completeGraph (Fin 5)`) as a topological minor: branch vertices `{1, p, r, pq, pqr}`
span $8$ direct edges, `{p, r}` is subdivided by `pr`, and `{pq, r}` is subdivided twice along
`pq ~ q ~ qr ~ r`. -/
theorem isTopologicalMinor_completeGraph_fin5_divisibilityGraph_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SimpleGraph.IsTopologicalMinor (SimpleGraph.completeGraph (Fin 5))
      (divisibilityGraph (p * q * r)) := by
  have hadj1 : (SimpleGraph.completeGraph (Fin 5)).Adj 1 2 := by decide
  have hadj2 :
      ((SimpleGraph.completeGraph (Fin 5)).subdivideEdge s(1, 2)).Adj (Sum.inl 3) (Sum.inl 2) := by
    rw [SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.top_adj]
    decide
  have hadj3 : (((SimpleGraph.completeGraph (Fin 5)).subdivideEdge s(1, 2)).subdivideEdge
      s(Sum.inl 3, Sum.inl 2)).Adj (Sum.inr ()) (Sum.inl (Sum.inl 2)) := by
    rw [SimpleGraph.subdivideEdge_adj_inr_inl]
    exact Sym2.mem_mk_right _ _
  have hminor : SimpleGraph.IsTopologicalMinor (SimpleGraph.completeGraph (Fin 5))
      (Order.comparabilityGraph (Fin 2 × Fin 2 × Fin 2)) :=
    ((hadj1.isTopologicalMinor_subdivideEdge.trans hadj2.isTopologicalMinor_subdivideEdge).trans
      hadj3.isTopologicalMinor_subdivideEdge).trans copySubdivK5ComparabilityCube.isTopologicalMinor
  exact (divisibilityGraphIsoThreePrimes hp hq hr hpq hpr hqr).symm
    |>.isTopologicalMinor_congr_right.mp hminor

/-- **Fourth minimal obstruction ($D_{pqr}$ contains a subdivision of $K_5$)**: for pairwise
distinct primes `p, q, r`, `divisibilityGraph (p * q * r)` is not topologically planar. -/
theorem not_isTopologicallyPlanar_divisibilityGraph_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (divisibilityGraph (p * q * r)).IsTopologicallyPlanar :=
  fun hplan ↦ hplan.not_isTopologicalMinor_completeGraph_fin5
    (isTopologicalMinor_completeGraph_fin5_divisibilityGraph_three_primes hp hq hr hpq hpr hqr)

/-- Exact vertex count ($v = 8$) and edge count ($e = 19 > 3v - 6 = 18$) of $D_{pqr}$ for pairwise
distinct primes `p, q, r`, witnessing violation of the Euler edge bound $e \le 3v - 6$. -/
theorem card_edgeFinset_divisibilityGraph_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p * q * r).divisors.card = 8 ∧
      (divisibilityGraph (p * q * r)).edgeFinset.card = 19 ∧
      ¬ ((divisibilityGraph (p * q * r)).edgeFinset.card ≤ 3 * (p * q * r).divisors.card - 6) := by
  let e := divisibilityGraphIsoThreePrimes hp hq hr hpq hpr hqr
  have hv : (p * q * r).divisors.card = 8 := by
    have hc : Fintype.card (p * q * r).divisors = Fintype.card (Fin 2 × Fin 2 × Fin 2) :=
      Fintype.card_congr e.toEquiv
    simpa using hc
  have he_eq : (divisibilityGraph (p * q * r)).edgeFinset.card =
      (Order.comparabilityGraph (Fin 2 × Fin 2 × Fin 2)).edgeFinset.card := by
    refine Finset.card_bij (fun x _ ↦ Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx ⊢
      exact (SimpleGraph.Iso.map_mem_edgeSet_iff e).mpr hx
    · intro x₁ _ x₂ _ h
      exact Sym2.map.injective e.injective h
    · intro y hy
      refine ⟨Sym2.map e.symm y, ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset] at hy ⊢
        exact (SimpleGraph.Iso.map_mem_edgeSet_iff e.symm).mpr hy
      · simp [Sym2.map_map]
  have hcube : (Order.comparabilityGraph (Fin 2 × Fin 2 × Fin 2)).edgeFinset.card = 19 := by decide
  have he : (divisibilityGraph (p * q * r)).edgeFinset.card = 19 := he_eq.trans hcube
  exact ⟨hv, he, by omega⟩

end MinimalObstructions

/-! ### 4. Complete arithmetic dichotomy and planarity classification for $D_n$ -/

section Classification

private theorem distinct_prime_exists (p : ℕ) : ∃ q : ℕ, q.Prime ∧ p ≠ q := by
  by_cases hp2 : p = 2
  · exact ⟨3, Nat.prime_three, by omega⟩
  · exact ⟨2, Nat.prime_two, hp2⟩

private theorem coprime_mul_prime_pow_dvd {p q a b n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpa : p ^ a ∣ n) (hqb : q ^ b ∣ n) :
    p ^ a * q ^ b ∣ n :=
  (((Nat.coprime_primes hp hq).mpr hpq).pow a b).mul_dvd_of_dvd_of_dvd hpa hqb

private theorem coprime_mul_three_primes_dvd {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpn : p ∣ n) (hqn : q ∣ n) (hrn : r ∣ n) :
    p * q * r ∣ n := by
  have hpq_dvd : p * q ∣ n := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpn hqn
  have hcop_r : Nat.Coprime (p * q) r :=
    ((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  exact hcop_r.mul_dvd_of_dvd_of_dvd hpq_dvd hrn

/-- Arithmetic dichotomy for `0 < n`: either `n` belongs to the planar family (with
`factorizationType n ∈ [[], [1], [2], [3], [1, 1], [1, 2]]` and explicit distinct-prime
representation), or `n` is divisible by one of the four minimal non-planar obstructions $p^4$,
$p^3 q$, $p^2 q^2$, or $pqr$ (for pairwise distinct primes $p, q, r$) and has
`factorizationType n` outside that list. -/
private theorem planar_or_obstruction_dvd {n : ℕ} (hn : 0 < n) :
    (factorizationType n ∈ ([ [], [1], [2], [3], [1, 1], [1, 2] ] : List (List ℕ)) ∧
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (n = 1 ∨ n = p ∨ n = p ^ 2 ∨ n = p ^ 3 ∨ n = p * q ∨ n = p ^ 2 * q)) ∨
    (factorizationType n ∉ ([ [], [1], [2], [3], [1, 1], [1, 2] ] : List (List ℕ)) ∧
      ((∃ p, p.Prime ∧ p ^ 4 ∣ n) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 3 * q ∣ n) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 * q ^ 2 ∣ n) ∨
        (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p * q * r ∣ n))) := by
  have hprod := prod_canonicalPrimeFactors_pow_factorization hn
  have hnodup := nodup_canonicalPrimeFactors n
  have hsorted := pairwise_le_factorizationType n
  have hpos : ∀ a ∈ factorizationType n, 1 ≤ a := fun _ ha ↦ one_le_of_mem_factorizationType ha
  have hprime : ∀ p ∈ canonicalPrimeFactors n, p.Prime :=
    fun _ hp ↦ prime_of_mem_canonicalPrimeFactors hp
  have hdvd_ord : ∀ p ∈ canonicalPrimeFactors n, p ^ n.factorization p ∣ n :=
    fun p _ ↦ Nat.ordProj_dvd n p
  have hdvd_self : ∀ p ∈ canonicalPrimeFactors n, p ∣ n :=
    fun p hp ↦ Nat.dvd_of_mem_primeFactors (mem_canonicalPrimeFactors.mp hp)
  rw [factorizationType_def] at hsorted hpos ⊢
  generalize canonicalPrimeFactors n = cp at hprod hnodup hsorted hpos hprime hdvd_ord hdvd_self ⊢
  rcases cp with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩
  · simp only [List.map_nil, List.prod_nil] at hprod ⊢
    exact Or.inl ⟨by simp, ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, Or.inl hprod.symm⟩⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod hpos ⊢
    have hp : p.Prime := hprime p (by simp)
    have hr1 : 1 ≤ n.factorization p := hpos _ (by simp)
    by_cases hr3 : n.factorization p ≤ 3
    · obtain ⟨q, hq, hpq⟩ := distinct_prime_exists p
      refine Or.inl ⟨?_, ⟨p, q, hp, hq, hpq, ?_⟩⟩
      · have hcases : n.factorization p = 1 ∨ n.factorization p = 2 ∨ n.factorization p = 3 := by
          omega
        rcases hcases with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
      · have hcases : n.factorization p = 1 ∨ n.factorization p = 2 ∨ n.factorization p = 3 := by
          omega
        rcases hcases with h1 | h2 | h3
        · rw [h1, pow_one] at hprod
          exact Or.inr (Or.inl hprod.symm)
        · rw [h2] at hprod
          exact Or.inr (Or.inr (Or.inl hprod.symm))
        · rw [h3] at hprod
          exact Or.inr (Or.inr (Or.inr (Or.inl hprod.symm)))
    · refine Or.inr ⟨?_, Or.inl ⟨p, hp, ?_⟩⟩
      · simp
        omega
      · exact (Nat.pow_dvd_pow p (by omega : 4 ≤ n.factorization p)).trans (hdvd_ord p (by simp))
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      at hprod hsorted hpos ⊢
    have hp : p.Prime := hprime p (by simp)
    have hq : q.Prime := hprime q (by simp)
    have hpq : p ≠ q := (List.nodup_cons.mp hnodup).1 ∘ List.mem_singleton.mpr
    have ha1 : 1 ≤ n.factorization p := hpos _ (by simp)
    have hab : n.factorization p ≤ n.factorization q :=
      (List.pairwise_cons.mp hsorted).1 _ (by simp)
    by_cases ha_eq1 : n.factorization p = 1
    · by_cases hb_le2 : n.factorization q ≤ 2
      · have hb_cases : n.factorization q = 1 ∨ n.factorization q = 2 := by omega
        rcases hb_cases with hb1 | hb2
        · refine Or.inl ⟨by simp [ha_eq1, hb1],
            ⟨q, p, hq, hp, hpq.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩⟩
          rw [ha_eq1, hb1, pow_one, pow_one, mul_comm] at hprod
          exact hprod.symm
        · refine Or.inl ⟨by simp [ha_eq1, hb2],
            ⟨q, p, hq, hp, hpq.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩⟩
          rw [ha_eq1, hb2, pow_one, mul_comm] at hprod
          exact hprod.symm
      · refine Or.inr ⟨?_, Or.inr (Or.inl ⟨q, p, hq, hp, hpq.symm, ?_⟩)⟩
        · simp
          omega
        · have hq3 : q ^ 3 ∣ n :=
            (Nat.pow_dvd_pow q (by omega : 3 ≤ n.factorization q)).trans (hdvd_ord q (by simp))
          have hp1 : p ^ 1 ∣ n := by
            simpa [ha_eq1] using hdvd_ord p (by simp)
          simpa [pow_one] using coprime_mul_prime_pow_dvd hq hp hpq.symm hq3 hp1
    · have ha2 : 2 ≤ n.factorization p := by omega
      have hb2 : 2 ≤ n.factorization q := le_trans ha2 hab
      refine Or.inr ⟨?_, Or.inr (Or.inr (Or.inl ⟨q, p, hq, hp, hpq.symm, ?_⟩))⟩
      · simp
        omega
      · exact coprime_mul_prime_pow_dvd hq hp hpq.symm
          ((Nat.pow_dvd_pow q hb2).trans (hdvd_ord q (by simp)))
          ((Nat.pow_dvd_pow p ha2).trans (hdvd_ord p (by simp)))
  · simp only [List.map_cons]
    have hp : p.Prime := hprime p (by simp)
    have hq : q.Prime := hprime q (by simp)
    have hr : r.Prime := hprime r (by simp)
    have hnd1 := List.nodup_cons.mp hnodup
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hpq : p ≠ q := fun h ↦ hnd1.1 (by simp [h])
    have hpr : p ≠ r := fun h ↦ hnd1.1 (by simp [h])
    have hqr : q ≠ r := fun h ↦ hnd2.1 (by simp [h])
    refine Or.inr ⟨by simp, Or.inr (Or.inr (Or.inr ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, ?_⟩))⟩
    exact coprime_mul_three_primes_dvd hp hq hr hpq hpr hqr
      (hdvd_self p (by simp)) (hdvd_self q (by simp)) (hdvd_self r (by simp))

private theorem not_planar_of_obstruction_dvd {n : ℕ} (hn : 0 < n)
    (hobs : (∃ p, p.Prime ∧ p ^ 4 ∣ n) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 3 * q ∣ n) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 * q ^ 2 ∣ n) ∨
      (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p * q * r ∣ n)) :
    ¬ (divisibilityGraph n).IsTopologicallyPlanar := by
  rcases hobs with ⟨p, hp, hdvd⟩ | ⟨p, q, hp, hq, hpq, hdvd⟩ |
      ⟨p, q, hp, hq, hpq, hdvd⟩ | ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hdvd⟩
  · exact not_isTopologicallyPlanar_divisibilityGraph_of_dvd hn hdvd
      (not_isTopologicallyPlanar_divisibilityGraph_pow_four hp)
  · exact not_isTopologicallyPlanar_divisibilityGraph_of_dvd hn hdvd
      (not_isTopologicallyPlanar_divisibilityGraph_cube_mul_prime hp hq hpq)
  · exact not_isTopologicallyPlanar_divisibilityGraph_of_dvd hn hdvd
      (not_isTopologicallyPlanar_divisibilityGraph_sq_mul_sq hp hq hpq)
  · exact not_isTopologicallyPlanar_divisibilityGraph_of_dvd hn hdvd
      (not_isTopologicallyPlanar_divisibilityGraph_three_primes hp hq hr hpq hpr hqr)

/-- Distinct-prime classification of topological planarity of $D_n$ (`0 < n`): $D_n$ is
topologically planar if and only if $n \in \{1, p, p^2, p^3, pq, p^2 q\}$ for some distinct primes
$p \neq q$. -/
theorem isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsTopologicallyPlanar ↔
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (n = 1 ∨ n = p ∨ n = p ^ 2 ∨ n = p ^ 3 ∨ n = p * q ∨ n = p ^ 2 * q) := by
  constructor
  · intro hplan
    rcases planar_or_obstruction_dvd hn with ⟨_, hex⟩ | ⟨_, hobs⟩
    · exact hex
    · exact (not_planar_of_obstruction_dvd hn hobs hplan).elim
  · rintro ⟨p, q, hp, hq, hpq, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact isTopologicallyPlanar_divisibilityGraph_one
    · exact isTopologicallyPlanar_divisibilityGraph_prime hp
    · exact isTopologicallyPlanar_divisibilityGraph_prime_sq hp
    · exact isTopologicallyPlanar_divisibilityGraph_prime_cube hp
    · exact isTopologicallyPlanar_divisibilityGraph_mul_primes hp hq
    · exact isTopologicallyPlanar_divisibilityGraph_sq_mul_prime hp hq hpq

/-- Complete classification of topological planarity of $D_n$ (`0 < n`) into three prime-power /
biprime cases: $D_n$ is topologically planar if and only if $n = p^r$ ($p$ prime, $0 \le r \le 3$),
$n = pq$ ($p, q$ prime), or $n = p^2 q$ ($p, q$ prime). -/
theorem isTopologicallyPlanar_divisibilityGraph_iff {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsTopologicallyPlanar ↔
      (∃ p r, p.Prime ∧ r ≤ 3 ∧ n = p ^ r) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ n = p * q) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ n = p ^ 2 * q) := by
  constructor
  · intro hplan
    obtain ⟨p, q, hp, hq, _, hcases⟩ :=
      (isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes hn).mp hplan
    rcases hcases with h0 | h1 | h2 | h3 | hpq' | hp2q
    · exact Or.inl ⟨p, 0, hp, by decide, by simpa using h0⟩
    · exact Or.inl ⟨p, 1, hp, by decide, by simpa using h1⟩
    · exact Or.inl ⟨p, 2, hp, by decide, h2⟩
    · exact Or.inl ⟨p, 3, hp, by decide, h3⟩
    · exact Or.inr (Or.inl ⟨p, q, hp, hq, hpq'⟩)
    · exact Or.inr (Or.inr ⟨p, q, hp, hq, hp2q⟩)
  · rintro (⟨p, r, hp, hr, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩)
    · exact isTopologicallyPlanar_divisibilityGraph_prime_pow hp hr
    · exact isTopologicallyPlanar_divisibilityGraph_mul_primes hp hq
    · exact isTopologicallyPlanar_divisibilityGraph_sq_mul_prime_of_prime hp hq

/-- Factorization-type classification of topological planarity of $D_n$ (`0 < n`): $D_n$ is
topologically planar if and only if `factorizationType n` belongs to
`[[], [1], [2], [3], [1, 1], [1, 2]]`. -/
theorem isTopologicallyPlanar_divisibilityGraph_iff_factorizationType {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsTopologicallyPlanar ↔
      factorizationType n ∈ ([ [], [1], [2], [3], [1, 1], [1, 2] ] : List (List ℕ)) := by
  rcases planar_or_obstruction_dvd hn with ⟨hmem, hex⟩ | ⟨hnot_mem, hobs⟩
  · exact iff_of_true
      ((isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes hn).mpr hex) hmem
  · exact iff_of_false (not_planar_of_obstruction_dvd hn hobs) hnot_mem

/-- Arithmetic-function characterization of topological planarity of $D_n$ (`0 < n`): $D_n$ is
topologically planar if and only if `n` has at most $2$ distinct prime factors
($\omega(n) \le 2$) and total prime-factor multiplicity at most $3$ ($\Omega(n) \le 3$). -/
theorem isTopologicallyPlanar_divisibilityGraph_iff_omega_le {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsTopologicallyPlanar ↔
      ArithmeticFunction.cardDistinctFactors n ≤ 2 ∧ ArithmeticFunction.cardFactors n ≤ 3 := by
  rw [isTopologicallyPlanar_divisibilityGraph_iff_factorizationType hn,
    ← length_factorizationType, ← sum_factorizationType_eq_cardFactors]
  have hsorted := pairwise_le_factorizationType n
  have hpos : ∀ a ∈ factorizationType n, 1 ≤ a := fun _ ha ↦ one_le_of_mem_factorizationType ha
  generalize factorizationType n = ft at hsorted hpos ⊢
  rcases ft with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp
  · have ha1 : 1 ≤ a := hpos a (by simp)
    simp
    omega
  · have ha1 : 1 ≤ a := hpos a (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
    simp
    omega
  · simp

/-- Minimal-divisor obstruction characterization of non-planarity for `0 < n`: $D_n$ fails to be
topologically planar if and only if `n` is divisible by $p^4$, $p^3 q$, $p^2 q^2$, or $pqr$ for
pairwise distinct primes $p, q, r$. -/
theorem not_isTopologicallyPlanar_divisibilityGraph_iff {n : ℕ} (hn : 0 < n) :
    ¬ (divisibilityGraph n).IsTopologicallyPlanar ↔
      (∃ p, p.Prime ∧ p ^ 4 ∣ n) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 3 * q ∣ n) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 * q ^ 2 ∣ n) ∨
      (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p * q * r ∣ n) := by
  constructor
  · intro hnot
    rcases planar_or_obstruction_dvd hn with ⟨_, hex⟩ | ⟨_, hobs⟩
    · exact (hnot ((isTopologicallyPlanar_divisibilityGraph_iff_distinct_primes hn).mpr hex)).elim
    · exact hobs
  · exact not_planar_of_obstruction_dvd hn

end Classification

end Papers.arxiv_2507_06873

end
