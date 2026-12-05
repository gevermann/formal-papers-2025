module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2511_22881.Defs
public import Papers.arxiv_2511_22881.TonelliShanks
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tree Construction of Square-Root Polynomials and Generalized Degree Bounds

This module formalizes the dyadic tree construction of root-computing polynomials, coordinate-ring
Chinese Remainder Theorem decompositions, generalized Kedlaya–Kopparty degree lower bounds, and the
explicit minimal-degree polynomial modulo $p = 41$, following Chnaras and Kupinsky
(`arXiv:2511.22881v1`), proved under standard Lean axioms.

## Main declarations

- `quotientSquareRootPolys`, `mem_quotientSquareRootPolys_mk_iff`,
  `quotientSquareRootPolysEquivDegreeLT`: coordinate-ring root-computing set
  $F_A = \{f \in F[X]/(g_A) : f^2 = X\}$ with respect to `Lagrange.nodal A id` and canonical
  bijection with reduced square-root polynomials of degree $< |A|$.
- `quotientNodalRingEquivPi`, `quotientSquareRootPolysEquivPi`: Chinese Remainder Theorem
  decomposition $F_A \simeq \prod_i F_{A_i}$ for a pairwise disjoint cover $A = \bigsqcup_i A_i$.
- `treeSquares_disjoint`, `biUnion_treeSquares`, `card_treeSquares`, `nodal_treeSquares`,
  `treeSquares_succ_eq_union`, `treeSquareRootPolysEquiv`: dyadic tree subsets $S_i^k$ of size
  $M_k = 2^k q$, nodal polynomials $X^{2^k q} - \zeta^{2^k i}$, sibling decomposition, and
  degree-preserving coset translation $\mathcal{F}_{S_0^k} \simeq \mathcal{F}_{S_i^k}$.
- `sq_eq_C_mul_of_two_mul_derivative_mul_eq`, `two_mul_treeSize_le_three_mul_natDegree`,
  `treeSquares_zero_natDegree_ge`, `sub_one_le_three_mul_natDegree_of_one_mod_four`: logarithmic
  derivative characterization and generalized Kedlaya–Kopparty lower bound
  $2 M_k \le 3 \cdot \deg f$ for $1 \le k \le s - 1$ with $M_k \ge 3$.
- `oneLevelGluing`, `computesSquareRootsOn_oneLevelGluing`, `oneLevelGluingEquiv`,
  `quotientTreeSquareRootPolysSuccEquiv`, `ne_of_computesSquareRootsOn_sibling_treeSquares`,
  `natDegree_oneLevelGluing`, `minimal_squareRootPoly_natDegree_bounds`: one-level dyadic gluing
  $F_i^k \times F_{i + 2^{s - 2 - k}}^k \simeq F_i^{k + 1}$, automatic non-cancellation
  $f_i \ne f_j$, exact glued degree $2^k q + \deg(f_i - f_j)$, and penultimate-level properties.
- `example41MinPoly`, `example41TSPoly`, `oneLevelGluing_example41Halves`,
  `computesSquareRoots_example41MinPoly`, `natDegree_example41MinPoly`,
  `natDegree_eq_eighteen_of_mem_tonelliShanksPolys_41`: explicit $p = 41$ minimal square-root
  polynomial of degree $17 < 18$, strictly below every Tonelli–Shanks polynomial for $p = 41$.

## Source correspondence

- `main.tex:1874–1915` (`th: F_A decomposition`, `cor: F_A decomposition`, `eq:one level gluing`)
- `main.tex:1923–1988` (Subsection A.1 generalized Kedlaya–Kopparty degree bounds on $F_i^k$)
- `main.tex:2067–2145` (degree summary inequalities and penultimate-level $k = s - 2$ properties)
- `main.tex:2147–2219` (Subsection A.3 explicit $p = 41$ degree-$17$ example and tree gluing)

## Formalization Notes

- When $M_k = 2^k q = 2$ (at $q = 1, k = 1$ for Fermat primes $p = 2^s + 1 \ge 5$),
  $S_0^1 = \{1, -1\}$ admits linear square-root polynomials of degree $1 < \frac{2 M_1}{3}$
  (`counterexample_tree_lower_bound_p5` for $p = 5$ and `counterexample_tree_lower_bound_p17_k1`
  for $p = 17$). The bound $2 M_k \le 3 \cdot \deg f$ holds whenever $1 \le k \le s - 1$ and
  $M_k \ge 3$ (equivalently $M_k \ge 4$).
- In the proof of the $\frac{2 M_k}{3}$ lower bound (`main.tex:1960`), $\deg(X - A(X)) \le
  2 d - M_k$ requires $2 d > M_k$; the boundary case $2 d = M_k$ is ruled out separately for all
  $d \ge 2$ ($M_k \ge 4$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset FiniteField

/-! ### Internal helpers -/

private lemma two_pow_eq_two_mul {s : ℕ} (hs : 1 ≤ s) : 2 ^ s = 2 * 2 ^ (s - 1) := by
  rcases s with _ | s; · omega
  simp [pow_succ']

private lemma one_le_of_prime_sub_one_eq {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) : 1 ≤ s := by
  have hp_prime : p.Prime := Fact.out
  have := hp_prime.eq_two_or_odd.resolve_left hp; have := hp_prime.two_le
  rcases s with _ | s; · obtain ⟨m, rfl⟩ := hq_odd; simp only [pow_zero, one_mul] at hp_eq; omega
  omega

private lemma half_sub_one_eq {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) : (p - 1) / 2 = 2 ^ (s - 1) * q := by
  rw [two_pow_eq_two_mul (one_le_of_prime_sub_one_eq hp hq_odd hp_eq), mul_assoc] at hp_eq; omega

private lemma two_ne_zero_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have := (Fact.out : p.Prime).two_le
  have hcast : ((2 : ℕ) : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
  exact_mod_cast hcast

private lemma eq_of_natDegree_lt_card_of_eval_eq_on {F : Type*} [Field F] {A : Finset F}
    {P Q : F[X]} (hP : P.natDegree < #A) (hQ : Q.natDegree < #A)
    (heval : ∀ a ∈ A, P.eval a = Q.eval a) : P = Q := by
  by_contra hne
  have hPQ : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have : #A ≤ (P - Q).natDegree :=
    (Multiset.card_le_card (Multiset.le_iff_subset A.nodup |>.mpr fun a ha ↦
      (mem_roots hPQ).mpr (by rw [IsRoot, eval_sub, heval a ha, sub_self]))).trans
      (Polynomial.card_roots' _)
  have := (natDegree_sub_le P Q).trans_lt (max_lt hP hQ); omega

/-! ### Nodal polynomials, coordinate-ring square-root sets $F_A$, and CRT decomposition -/

private lemma eval_modByMonic_nodal {R : Type*} [CommRing R] {A : Finset R} (f : R[X])
    {a : R} (ha : a ∈ A) : (f %ₘ Lagrange.nodal A id).eval a = f.eval a := by
  have ha0 : (Lagrange.nodal A id).eval a = 0 := Lagrange.eval_nodal_at_node (v := id) ha
  have hdiv := congrArg (fun P : R[X] ↦ P.eval a) (modByMonic_add_div f (Lagrange.nodal A id))
  simpa [ha0] using hdiv

private lemma nodal_eq_one_iff {R : Type*} [CommRing R] [Nontrivial R] {A : Finset R} :
    Lagrange.nodal A id = 1 ↔ A = ∅ := by
  refine ⟨fun h ↦ Finset.card_eq_zero.mp ?_, fun h ↦ by simp [h]⟩
  simpa [Lagrange.natDegree_nodal] using congrArg natDegree h

/-- Coordinate-ring root-computing set $F_A = \{f \in R[X] / (g_A) : f^2 = X \bmod g_A\}$, where
$g_A = \prod_{a \in A} (X - a)$ is `Lagrange.nodal A id`. -/
def quotientSquareRootPolys {R : Type*} [CommRing R] (A : Finset R) :
    Set (R[X] ⧸ Ideal.span {Lagrange.nodal A id}) :=
  {f | f ^ 2 = Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) X}

theorem quotientSquareRootPolys_def {R : Type*} [CommRing R] (A : Finset R) :
    quotientSquareRootPolys A =
      {f | f ^ 2 = Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) X} := by rfl

@[simp, grind =]
theorem mem_quotientSquareRootPolys {R : Type*} [CommRing R] {A : Finset R}
    {f : R[X] ⧸ Ideal.span {Lagrange.nodal A id}} :
    f ∈ quotientSquareRootPolys A ↔
      f ^ 2 = Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) X := by rfl

/-- Over a field $F$, the residue class of $f \in F[X]$ belongs to `quotientSquareRootPolys A` if
and only if $f$ computes square roots on $A$. -/
theorem mem_quotientSquareRootPolys_mk_iff {F : Type*} [Field F] {A : Finset F} {f : F[X]} :
    Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) f ∈ quotientSquareRootPolys A ↔
      ComputesSquareRootsOn A f := by
  rw [mem_quotientSquareRootPolys, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ computesSquareRootsOn_iff.mpr fun a ha ↦ ?_,
    fun hf ↦ by simpa [Lagrange.nodal_eq] using prod_X_sub_C_dvd_sq_sub_X hf⟩
  have hev := congrArg (fun P : F[X] ↦ P.eval a) hq
  have ha0 : (Lagrange.nodal A id).eval a = 0 := Lagrange.eval_nodal_at_node (v := id) ha
  simp only [eval_sub, eval_pow, eval_X, eval_mul, ha0, zero_mul] at hev
  exact sub_eq_zero.mp hev

/-- Reducing $f \in F[X]$ modulo `Lagrange.nodal A id` preserves `ComputesSquareRootsOn A`. -/
theorem computesSquareRootsOn_modByMonic_nodal {F : Type*} [Field F] (A : Finset F)
    (f : F[X]) :
    ComputesSquareRootsOn A (f %ₘ Lagrange.nodal A id) ↔ ComputesSquareRootsOn A f :=
  computesSquareRootsOn_iff.trans <| (forall₂_congr fun a ha ↦
    by rw [eval_modByMonic_nodal f ha]).symm.trans computesSquareRootsOn_iff.symm

private lemma modByMonic_eq_of_dvd_sub {F : Type*} [Field F] {g f₁ f₂ : F[X]}
    (hg : g.Monic) (hdvd : g ∣ f₁ - f₂) : f₁ %ₘ g = f₂ %ₘ g := by
  by_cases hg1 : g = 1
  · subst hg1; simp
  · obtain ⟨k, hk⟩ := hdvd
    have hsub : f₁ %ₘ g - f₂ %ₘ g = g * (k - f₁ /ₘ g + f₂ /ₘ g) := by
      have h1 := modByMonic_add_div f₁ g; have h2 := modByMonic_add_div f₂ g
      linear_combination hk + h1 - h2
    by_contra hne
    have := natDegree_le_of_dvd ⟨_, hsub⟩ (sub_ne_zero.mpr hne)
    have := (natDegree_sub_le (f₁ %ₘ g) (f₂ %ₘ g)).trans_lt
      (max_lt (natDegree_modByMonic_lt f₁ hg hg1) (natDegree_modByMonic_lt f₂ hg hg1))
    omega

private lemma modByMonic_eq_self_of_natDegree_lt {F : Type*} [Field F] {g f : F[X]}
    (hg : g.Monic) (hlt : f.natDegree < g.natDegree) : f %ₘ g = f := by
  have hg1 : g ≠ 1 := by rintro rfl; simp at hlt
  have hdvd : g ∣ f - f %ₘ g := ⟨f /ₘ g, by
    have hdiv := modByMonic_add_div f g; linear_combination -hdiv⟩
  by_contra hne
  have := natDegree_le_of_dvd hdvd (fun h0 ↦ hne (sub_eq_zero.mp h0).symm)
  have := (natDegree_sub_le f (f %ₘ g)).trans_lt (max_lt hlt (natDegree_modByMonic_lt f hg hg1))
  omega

/-- Canonical bijection between `quotientSquareRootPolys A` and canonical polynomial
representatives in $F[X]$ of degree $< |A|$ (with $0$ when $A = \emptyset$). -/
noncomputable def quotientSquareRootPolysEquivDegreeLT {F : Type*} [Field F] (A : Finset F) :
    quotientSquareRootPolys A ≃
      {f : F[X] // ComputesSquareRootsOn A f ∧ (A.Nonempty → f.natDegree < #A) ∧
        (A = ∅ → f = 0)} where
  toFun q :=
    let raw := (Ideal.Quotient.mk_surjective q.1).choose
    ⟨raw %ₘ Lagrange.nodal A id, by
      have hraw_cs : ComputesSquareRootsOn A raw := by
        rw [← mem_quotientSquareRootPolys_mk_iff,
          (Ideal.Quotient.mk_surjective q.1).choose_spec]; exact q.2
      refine ⟨(computesSquareRootsOn_modByMonic_nodal A raw).mpr hraw_cs, fun hne ↦ ?_,
        fun hemp ↦ by subst hemp; simp⟩
      simpa [Lagrange.natDegree_nodal] using natDegree_modByMonic_lt raw Lagrange.nodal_monic
        (mt nodal_eq_one_iff.mp hne.ne_empty)⟩
  invFun f := ⟨Ideal.Quotient.mk _ f.1, mem_quotientSquareRootPolys_mk_iff.mpr f.2.1⟩
  left_inv q := by
    refine Subtype.ext ?_
    change Ideal.Quotient.mk _
      ((Ideal.Quotient.mk_surjective q.1).choose %ₘ Lagrange.nodal A id) = q.1
    set raw := (Ideal.Quotient.mk_surjective q.1).choose
    have hraw : Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) raw = q.1 :=
      (Ideal.Quotient.mk_surjective q.1).choose_spec
    rw [← hraw, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-(raw /ₘ Lagrange.nodal A id), by
      have hdiv := modByMonic_add_div raw (Lagrange.nodal A id); linear_combination hdiv⟩
  right_inv f := by
    ext : 1; dsimp only
    rw [modByMonic_eq_of_dvd_sub Lagrange.nodal_monic (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) f.1)).choose_spec))]
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [f.2.2.2 rfl]; simp
    · exact modByMonic_eq_self_of_natDegree_lt Lagrange.nodal_monic
        (by simpa [Lagrange.natDegree_nodal] using f.2.2.1 hne)

@[simp]
theorem quotientSquareRootPolysEquivDegreeLT_symm_apply {F : Type*} [Field F] (A : Finset F)
    (f : {f : F[X] // ComputesSquareRootsOn A f ∧ (A.Nonempty → f.natDegree < #A) ∧
      (A = ∅ → f = 0)}) :
    ((quotientSquareRootPolysEquivDegreeLT A).symm f :
      F[X] ⧸ Ideal.span {Lagrange.nodal A id}) =
      Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) f.1 := by rfl

/-- On a quotient class `mk f`, `quotientSquareRootPolysEquivDegreeLT` computes
`f %ₘ Lagrange.nodal A id`. -/
theorem quotientSquareRootPolysEquivDegreeLT_mk_apply {F : Type*} [Field F] (A : Finset F)
    (f : F[X]) (hf : Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) f ∈
      quotientSquareRootPolys A) :
    ((quotientSquareRootPolysEquivDegreeLT A ⟨_, hf⟩ : _) : F[X]) = f %ₘ Lagrange.nodal A id :=
  modByMonic_eq_of_dvd_sub Lagrange.nodal_monic
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
      (Ideal.Quotient.mk_surjective _).choose_spec))

/-- For a pairwise disjoint family $A = \bigsqcup_i A_i$, $g_A(X) = \prod_i g_{A_i}(X)$. -/
theorem nodal_eq_prod_of_biUnion {R ι : Type*} [CommRing R] [DecidableEq R] [Fintype ι]
    {A_part : ι → Finset R} {A : Finset R} (hpart : Finset.univ.biUnion A_part = A)
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) :
    Lagrange.nodal A id = ∏ i : ι, Lagrange.nodal (A_part i) id := by
  simp_rw [Lagrange.nodal_eq]
  rw [← hpart, Finset.prod_biUnion fun i _ j _ hij ↦ hdisj hij]

/-- Disjoint finite subsets of a field have coprime nodal polynomials. -/
theorem isCoprime_nodal_of_disjoint {F : Type*} [Field F] {A₁ A₂ : Finset F}
    (hdisj : Disjoint A₁ A₂) : IsCoprime (Lagrange.nodal A₁ id) (Lagrange.nodal A₂ id) := by
  rw [Lagrange.nodal_eq, Lagrange.nodal_eq]
  refine IsCoprime.prod_left fun b hb ↦ IsCoprime.prod_right fun c hc ↦ ?_
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr fun h ↦ Finset.disjoint_left.mp hdisj hb (h ▸ hc)
  refine ⟨-C (b - c)⁻¹, C (b - c)⁻¹, ?_⟩
  calc -C (b - c)⁻¹ * (X - C b) + C (b - c)⁻¹ * (X - C c)
      = C (b - c)⁻¹ * C (b - c) := by rw [C_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hbc, C_1]

/-- Pairwise disjoint finite subsets of a field induce pairwise coprime nodal ideals. -/
theorem pairwise_isCoprime_span_nodal {F ι : Type*} [Field F] {A_part : ι → Finset F}
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) :
    Pairwise (Function.onFun IsCoprime fun i ↦ Ideal.span {Lagrange.nodal (A_part i) id}) := by
  intro i j hij; obtain ⟨u, v, huv⟩ := isCoprime_nodal_of_disjoint (hdisj hij)
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨u * Lagrange.nodal (A_part i) id, Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩,
     v * Lagrange.nodal (A_part j) id, Ideal.mem_span_singleton.mpr ⟨v, mul_comm _ _⟩, huv⟩

/-- For a pairwise disjoint partition $A = \bigsqcup_i A_i$ over a field, the intersection of the
nodal ideals equals `Ideal.span {Lagrange.nodal A id}`. -/
theorem iInf_span_nodal_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {A_part : ι → Finset F} {A : Finset F} (hpart : Finset.univ.biUnion A_part = A)
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) :
    (⨅ i : ι, Ideal.span {Lagrange.nodal (A_part i) id}) =
      Ideal.span {Lagrange.nodal A id} := by
  have hprod := nodal_eq_prod_of_biUnion hpart hdisj
  refine le_antisymm (fun f hf ↦ ?_)
    (le_iInf fun i ↦ Ideal.span_singleton_le_span_singleton.mpr
      (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  rw [Ideal.mem_iInf] at hf; rw [Ideal.mem_span_singleton, hprod]
  exact Finset.prod_dvd_of_coprime
    (fun i _ j _ hij ↦ isCoprime_nodal_of_disjoint (hdisj hij))
    fun i _ ↦ Ideal.mem_span_singleton.mp (hf i)

/-- Chinese Remainder Theorem ring isomorphism $F[X] / (g_A) \simeq \prod_i F[X] / (g_{A_i})$
for a pairwise disjoint cover $A = \bigsqcup_i A_i$. -/
noncomputable def quotientNodalRingEquivPi {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {A_part : ι → Finset F} {A : Finset F} (hpart : Finset.univ.biUnion A_part = A)
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) :
    (F[X] ⧸ Ideal.span {Lagrange.nodal A id}) ≃+*
      ∀ i : ι, F[X] ⧸ Ideal.span {Lagrange.nodal (A_part i) id} :=
  (Ideal.quotEquivOfEq (iInf_span_nodal_eq hpart hdisj).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_span_nodal hdisj))

@[simp]
theorem quotientNodalRingEquivPi_mk_apply {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {A_part : ι → Finset F} {A : Finset F} (hpart : Finset.univ.biUnion A_part = A)
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) (f : F[X]) (i : ι) :
    quotientNodalRingEquivPi hpart hdisj
      (Ideal.Quotient.mk (Ideal.span {Lagrange.nodal A id}) f) i =
      Ideal.Quotient.mk (Ideal.span {Lagrange.nodal (A_part i) id}) f := by
  simp [quotientNodalRingEquivPi]

/-- Chinese Remainder Theorem bijection $F_A \simeq \prod_i F_{A_i}$ between coordinate-ring
root-computing sets for a pairwise disjoint partition $A = \bigsqcup_i A_i$. -/
noncomputable def quotientSquareRootPolysEquivPi {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {A_part : ι → Finset F} {A : Finset F} (hpart : Finset.univ.biUnion A_part = A)
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) :
    quotientSquareRootPolys A ≃ ∀ i : ι, quotientSquareRootPolys (A_part i) where
  toFun q i :=
    ⟨quotientNodalRingEquivPi hpart hdisj q.1 i, by
      have hsq := congrFun (congrArg (quotientNodalRingEquivPi hpart hdisj) q.2) i
      rwa [map_pow, Pi.pow_apply, quotientNodalRingEquivPi_mk_apply] at hsq⟩
  invFun g :=
    ⟨(quotientNodalRingEquivPi hpart hdisj).symm (fun i ↦ (g i).1), by
      let e := quotientNodalRingEquivPi hpart hdisj
      refine e.injective ?_
      rw [map_pow, e.apply_symm_apply]
      ext i; rw [Pi.pow_apply, quotientNodalRingEquivPi_mk_apply]; exact (g i).2⟩
  left_inv q := Subtype.ext ((quotientNodalRingEquivPi hpart hdisj).symm_apply_apply q.1)
  right_inv g := funext fun i ↦ Subtype.ext <|
    congrFun ((quotientNodalRingEquivPi hpart hdisj).apply_symm_apply (fun j ↦ (g j).1)) i

@[simp]
theorem quotientSquareRootPolysEquivPi_apply_coe {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {A_part : ι → Finset F} {A : Finset F} (hpart : Finset.univ.biUnion A_part = A)
    (hdisj : Pairwise (Function.onFun Disjoint A_part)) (q : quotientSquareRootPolys A) (i : ι) :
    (quotientSquareRootPolysEquivPi hpart hdisj q i :
      F[X] ⧸ Ideal.span {Lagrange.nodal (A_part i) id}) =
      quotientNodalRingEquivPi hpart hdisj q.1 i := by rfl

/-! ### Dyadic tree varieties $S_i^k$, nodal polynomials, and coset translation -/

/-- Distinct indices $i \ne j < 2^{s - k - 1}$ at level $k \le s - 1$ give disjoint tree subsets
$S_i^k$ and $S_j^k$. -/
theorem treeSquares_disjoint {p s q : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i j : ℕ} (hks : k ≤ s - 1)
    (hi : i < 2 ^ (s - k - 1)) (hj : j < 2 ^ (s - k - 1)) (hij : i ≠ j) :
    Disjoint (treeSquares p q ζ k i) (treeSquares p q ζ k j) := by
  have hζk : IsPrimitiveRoot (ζ ^ (2 ^ k)) (2 ^ (s - k - 1)) :=
    hζ.pow (by positivity) (by rw [← pow_add, show k + (s - k - 1) = s - 1 by omega])
  rw [Finset.disjoint_left]
  intro a hai haj
  have hpow : (ζ ^ (2 ^ k)) ^ i = (ζ ^ (2 ^ k)) ^ j := by
    rw [← pow_mul, ← pow_mul]
    exact (mem_treeSquares.mp hai).2.symm.trans (mem_treeSquares.mp haj).2
  exact hij (hζk.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hpow)

/-- At each tree level $k \le s - 1$, the $2^{s - k - 1}$ subsets $S_i^k$ partition $S$. -/
theorem biUnion_treeSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {k : ℕ} (hks : k ≤ s - 1) :
    (Finset.range (2 ^ (s - k - 1))).biUnion (treeSquares p q ζ k) =
      quadraticResidues (ZMod p) := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hζk : IsPrimitiveRoot (ζ ^ (2 ^ k)) (2 ^ (s - k - 1)) :=
    hζ.pow (by positivity) (by rw [← pow_add, show k + (s - k - 1) = s - 1 by omega])
  ext a; rw [Finset.mem_biUnion]
  refine ⟨fun ⟨_, _, ha⟩ ↦ (mem_treeSquares.mp ha).1, fun ha ↦ ?_⟩
  have ha_pow : (a ^ (2 ^ k * q)) ^ (2 ^ (s - k - 1)) = 1 := by
    have hexp : (2 ^ k * q) * 2 ^ (s - k - 1) = (p - 1) / 2 := by
      rw [mul_right_comm, ← pow_add, show k + (s - k - 1) = s - 1 by omega, hr]
    rw [← pow_mul, hexp]; exact (mem_quadraticResidues_zmod_iff_pow_eq_one hp).mp ha
  have : NeZero (2 ^ (s - k - 1)) := ⟨by positivity⟩
  obtain ⟨i, hi, hi_eq⟩ := hζk.eq_pow_of_pow_eq_one ha_pow
  exact ⟨i, Finset.mem_range.mpr hi, mem_treeSquares.mpr ⟨ha, by rw [pow_mul ζ, hi_eq]⟩⟩

/-- At the root level $k = s - 1$, $S_0^{s - 1}$ coincides with the full set $S$ of nonzero
squares. -/
theorem treeSquares_top {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) :
    treeSquares p q ζ (s - 1) 0 = quadraticResidues (ZMod p) := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  have h := biUnion_treeSquares hp hq_odd hp_eq hζ (le_refl (s - 1))
  rwa [show s - (s - 1) - 1 = 0 by omega, pow_zero, Finset.range_one,
    Finset.singleton_biUnion] at h

private lemma card_treeSquares_le {p q : ℕ} [Fact p.Prime] (hq_pos : 0 < q) (ζ : ZMod p)
    (k i : ℕ) : #(treeSquares p q ζ k i) ≤ 2 ^ k * q := by
  have hM_pos : 0 < 2 ^ k * q := mul_pos (by positivity) hq_pos
  let Q : (ZMod p)[X] := X ^ (2 ^ k * q) - C (ζ ^ (2 ^ k * i))
  have hQ_ne : Q ≠ 0 := (monic_X_pow_sub_C _ hM_pos.ne').ne_zero
  calc #(treeSquares p q ζ k i)
      ≤ Q.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup _) |>.mpr
        fun a ha ↦ (mem_roots hQ_ne).mpr (by
          simp [Q, IsRoot, (mem_treeSquares.mp (Finset.mem_def.mpr ha)).2]))
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = 2 ^ k * q := natDegree_X_pow_sub_C _

/-- Each tree subset $S_i^k$ ($k \le s - 1$, $i < 2^{s - k - 1}$) has size $M_k = 2^k q$. -/
theorem card_treeSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {k i : ℕ} (hks : k ≤ s - 1) (hi : i < 2 ^ (s - k - 1)) :
    #(treeSquares p q ζ k i) = 2 ^ k * q := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hdisj : (Finset.range (2 ^ (s - k - 1)) : Set ℕ).PairwiseDisjoint (treeSquares p q ζ k) :=
    fun x hx y hy hxy ↦ treeSquares_disjoint hζ hks (Finset.mem_range.mp hx)
      (Finset.mem_range.mp hy) hxy
  have hsum : ∑ j ∈ Finset.range (2 ^ (s - k - 1)), #(treeSquares p q ζ k j) =
      ∑ _j ∈ Finset.range (2 ^ (s - k - 1)), 2 ^ k * q := by
    rw [← Finset.card_biUnion hdisj, biUnion_treeSquares hp hq_odd hp_eq hζ hks,
      card_quadraticResidues_zmod hp, hr, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← mul_assoc, ← pow_add, show (s - k - 1) + k = s - 1 by omega]
  exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ card_treeSquares_le hq_odd.pos ζ k j).mp
    hsum i (Finset.mem_range.mpr hi)

/-- The nodal polynomial of the tree subset $S_i^k$ ($k \le s - 1$, $i < 2^{s - k - 1}$) is
$X^{2^k q} - \zeta^{2^k i}$. -/
theorem nodal_treeSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {k i : ℕ} (hks : k ≤ s - 1) (hi : i < 2 ^ (s - k - 1)) :
    Lagrange.nodal (treeSquares p q ζ k i) id = X ^ (2 ^ k * q) - C (ζ ^ (2 ^ k * i)) := by
  let P := Lagrange.nodal (treeSquares p q ζ k i) id
  let Q : (ZMod p)[X] := X ^ (2 ^ k * q) - C (ζ ^ (2 ^ k * i))
  have hM_pos : 0 < 2 ^ k * q := mul_pos (by positivity) hq_odd.pos
  have hcard := card_treeSquares hp hq_odd hp_eq hζ hks hi
  have hP_deg : P.natDegree = 2 ^ k * q := by rw [Lagrange.natDegree_nodal, hcard]
  have hQ_deg : Q.natDegree = 2 ^ k * q := natDegree_X_pow_sub_C _
  suffices h0 : P - Q = 0 from sub_eq_zero.mp h0
  refine eq_of_natDegree_lt_card_of_eval_eq_on (A := treeSquares p q ζ k i) ?_
    (by rw [natDegree_zero, hcard]; exact hM_pos) fun a ha ↦ ?_
  · rw [hcard]
    refine lt_of_le_of_ne ((natDegree_sub_le P Q).trans_eq (by simp [hP_deg, hQ_deg]))
      fun heq ↦ ?_
    have hc : (P - Q).coeff (2 ^ k * q) = 0 := by
      have hcP : P.coeff (2 ^ k * q) = 1 :=
        hP_deg ▸ (Lagrange.nodal_monic (s := treeSquares p q ζ k i) (v := id)).coeff_natDegree
      have hcQ : Q.coeff (2 ^ k * q) = 1 :=
        hQ_deg ▸ (monic_X_pow_sub_C (ζ ^ (2 ^ k * i)) hM_pos.ne').coeff_natDegree
      rw [coeff_sub, hcP, hcQ, sub_self]
    have hlc : (P - Q).leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hc]
    exact leadingCoeff_ne_zero.mpr (by rintro h0; rw [h0, natDegree_zero] at heq; omega) hlc
  · have ha0 : P.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) ha
    simp [Q, ha0, (mem_treeSquares.mp ha).2]

/-- Half-period sign relation $\zeta^{2^k (i + 2^{s - 2 - k})} = -\zeta^{2^k i}$ for sibling tree
nodes when $k + 1 \le s - 1$. -/
theorem pow_sibling_eq_neg {p s : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k : ℕ} (hk : k + 1 ≤ s - 1) (i : ℕ) :
    ζ ^ (2 ^ k * (i + 2 ^ (s - 2 - k))) = -ζ ^ (2 ^ k * i) := by
  have hm_pos : 0 < 2 ^ (s - 2) := by positivity
  have hd_eq : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  have hsq : (ζ ^ (2 ^ (s - 2))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, ← hd_eq, hζ.pow_eq_one]
  have hne1 : ζ ^ (2 ^ (s - 2)) ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd hm_pos (hζ.dvd_of_pow_eq_one _ h1); omega
  rw [mul_add, pow_add, ← pow_add 2 k (s - 2 - k), show k + (s - 2 - k) = s - 2 by omega,
    (sq_eq_one_iff.mp hsq).resolve_left hne1, mul_neg_one]

/-- Sibling tree subsets $S_i^k$ and $S_{i + 2^{s - 2 - k}}^k$ are disjoint for $k + 1 \le s - 1$
and $i < 2 ^ (s - 2 - k)$. -/
theorem treeSquares_disjoint_pair {p s q : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hk : k + 1 ≤ s - 1)
    (hi : i < 2 ^ (s - 2 - k)) :
    Disjoint (treeSquares p q ζ k i) (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) := by
  have hpow : 2 ^ (s - k - 1) = 2 * 2 ^ (s - 2 - k) := by
    rw [show s - k - 1 = (s - 2 - k) + 1 by omega, pow_succ']
  have hpos : 0 < 2 ^ (s - 2 - k) := by positivity
  exact treeSquares_disjoint hζ (hks := by omega) (by omega) (by omega) (by omega)

/-- Sibling union identity $S_i^k \cup S_{i + 2^{s - 2 - k}}^k = S_i^{k + 1}$ in the tree. -/
theorem treeSquares_succ_eq_union {p s q : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hk : k + 1 ≤ s - 1) :
    treeSquares p q ζ k i ∪ treeSquares p q ζ k (i + 2 ^ (s - 2 - k)) =
      treeSquares p q ζ (k + 1) i := by
  ext a; simp only [Finset.mem_union, mem_treeSquares]
  rw [pow_sibling_eq_neg hζ hk i,
    show 2 ^ (k + 1) * q = 2 ^ k * q * 2 by rw [pow_succ']; ring,
    show 2 ^ (k + 1) * i = 2 ^ k * i * 2 by rw [pow_succ']; ring,
    pow_mul a (2 ^ k * q) 2, pow_mul ζ (2 ^ k * i) 2, sq_eq_sq_iff_eq_or_eq_neg, and_or_left]

private lemma ne_zero_of_pow_two_pow_eq_one {p n : ℕ} [Fact p.Prime] {x : ZMod p}
    (h : x ^ (2 ^ n) = 1) : x ≠ 0 := by
  rintro rfl; rw [zero_pow (by positivity)] at h; exact zero_ne_one h

/-- Each tree subset $S_i^k$ is the multiplicative translate $\xi^i S_0^k$ when
$\xi^{2^{s - 1}} = 1$ and $\xi^q = \zeta$. -/
theorem treeSquares_eq_image_mul {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ : ZMod p} (hξ1 : ξ ^ (2 ^ (s - 1)) = 1)
    (hξq : ξ ^ q = ζ) (k i : ℕ) :
    treeSquares p q ζ k i = (treeSquares p q ζ k 0).image (fun a ↦ ξ ^ i * a) := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hξ_ne := ne_zero_of_pow_two_pow_eq_one hξ1
  have hζ_ne : ζ ≠ 0 := by rintro rfl; exact pow_ne_zero q hξ_ne hξq
  have hξ_pow_r : ξ ^ ((p - 1) / 2) = 1 := by rw [hr, pow_mul, hξ1, one_pow]
  ext a; rw [mem_treeSquares, Finset.mem_image]
  constructor
  · rintro ⟨ha, haq⟩
    refine ⟨ξ⁻¹ ^ i * a, ?_, by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ_ne, one_pow,
        one_mul]⟩
    rw [mem_treeSquares, mem_quadraticResidues_zmod_iff_pow_eq_one hp, mul_zero, pow_zero]
    exact ⟨by rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, inv_pow, hξ_pow_r, inv_one, one_pow,
        one_mul]; exact (mem_quadraticResidues_zmod_iff_pow_eq_one hp).mp ha,
      by rw [mul_pow, ← pow_mul, show i * (2 ^ k * q) = q * (2 ^ k * i) by ring, pow_mul, inv_pow,
        hξq, inv_pow, haq, inv_mul_cancel₀ (pow_ne_zero _ hζ_ne)]⟩
  · rintro ⟨a₀, ha₀, rfl⟩
    rw [mem_treeSquares, mul_zero, pow_zero] at ha₀
    refine ⟨?_, by rw [mul_pow, ← pow_mul, show i * (2 ^ k * q) = q * (2 ^ k * i) by ring,
      pow_mul, hξq, ha₀.2, mul_one]⟩
    rw [mem_quadraticResidues_zmod_iff_pow_eq_one hp, mul_pow, ← pow_mul, mul_comm i, pow_mul,
      hξ_pow_r, one_pow, one_mul]
    exact (mem_quadraticResidues_zmod_iff_pow_eq_one hp).mp ha₀.1

private lemma comp_scale_cancel {R : Type*} [CommRing R] (f : R[X]) {c c' d d' : R}
    (hc : c' * c = 1) (hd : d * d' = 1) :
    C c' * (C c * f.comp (C d * X)).comp (C d' * X) = f := by
  rw [mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc (C d), ← C_mul, hd,
    C_1, one_mul, comp_X, ← mul_assoc, ← C_mul, hc, C_1, one_mul]

/-- Explicit bijection $\mathcal{F}_{S_0^k} \simeq \mathcal{F}_{S_i^k}$ sending
$f_0(X) \mapsto \eta^i f_0(\xi^{-i} X)$ when $\eta^2 = \xi$, $\xi^{2^{s - 1}} = 1$, and
$\xi^q = \zeta$. -/
noncomputable def treeSquareRootPolysEquiv {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (k i : ℕ) :
    squareRootPolysOn (treeSquares p q ζ k 0) ≃ squareRootPolysOn (treeSquares p q ζ k i) where
  toFun f₀ :=
    ⟨C (η ^ i) * (f₀ : (ZMod p)[X]).comp (C (ξ⁻¹ ^ i) * X), by
      have hξ_ne := ne_zero_of_pow_two_pow_eq_one hξ1
      rw [mem_squareRootPolysOn, computesSquareRootsOn_iff]
      intro a ha
      rw [treeSquares_eq_image_mul hp hq_odd hp_eq hξ1 hξq k i, Finset.mem_image] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      have hc : ξ⁻¹ ^ i * (ξ ^ i * a₀) = a₀ := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ_ne, one_pow, one_mul]
      simp only [eval_mul, eval_C, eval_comp, eval_X, hc]
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, hη,
        computesSquareRootsOn_iff.mp (mem_squareRootPolysOn.mp f₀.2) a₀ ha₀]⟩
  invFun fᵢ :=
    ⟨C (η⁻¹ ^ i) * (fᵢ : (ZMod p)[X]).comp (C (ξ ^ i) * X), by
      have hξ_ne := ne_zero_of_pow_two_pow_eq_one hξ1
      rw [mem_squareRootPolysOn, computesSquareRootsOn_iff]
      intro a₀ ha₀
      have ha : ξ ^ i * a₀ ∈ treeSquares p q ζ k i :=
        (treeSquares_eq_image_mul hp hq_odd hp_eq hξ1 hξq k i) ▸ Finset.mem_image_of_mem _ ha₀
      simp only [eval_mul, eval_C, eval_comp, eval_X]
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, inv_pow, hη, inv_pow,
        computesSquareRootsOn_iff.mp (mem_squareRootPolysOn.mp fᵢ.2) _ ha, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero i hξ_ne), one_mul]⟩
  left_inv f₀ := by
    have hξ_ne := ne_zero_of_pow_two_pow_eq_one hξ1
    have hη_ne : η ≠ 0 := by rintro rfl; exact hξ_ne (by simpa using hη.symm)
    exact Subtype.ext <| comp_scale_cancel (f₀ : (ZMod p)[X])
      (by rw [← mul_pow, inv_mul_cancel₀ hη_ne, one_pow])
      (by rw [← mul_pow, inv_mul_cancel₀ hξ_ne, one_pow])
  right_inv fᵢ := by
    have hξ_ne := ne_zero_of_pow_two_pow_eq_one hξ1
    have hη_ne : η ≠ 0 := by rintro rfl; exact hξ_ne (by simpa using hη.symm)
    exact Subtype.ext <| comp_scale_cancel (fᵢ : (ZMod p)[X])
      (by rw [← mul_pow, mul_inv_cancel₀ hη_ne, one_pow])
      (by rw [← mul_pow, mul_inv_cancel₀ hξ_ne, one_pow])

@[simp]
theorem treeSquareRootPolysEquiv_apply {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (k i : ℕ)
    (f₀ : squareRootPolysOn (treeSquares p q ζ k 0)) :
    (treeSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq k i f₀ : (ZMod p)[X]) =
      C (η ^ i) * (f₀ : (ZMod p)[X]).comp (C (ξ⁻¹ ^ i) * X) := by rfl

@[simp]
theorem treeSquareRootPolysEquiv_symm_apply {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (k i : ℕ)
    (fᵢ : squareRootPolysOn (treeSquares p q ζ k i)) :
    ((treeSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq k i).symm fᵢ : (ZMod p)[X]) =
      C (η⁻¹ ^ i) * (fᵢ : (ZMod p)[X]).comp (C (ξ ^ i) * X) := by rfl

private lemma natDegree_C_mul_comp_C_mul_X_le {R : Type*} [CommRing R] (c d : R) (g : R[X]) :
    (C c * g.comp (C d * X)).natDegree ≤ g.natDegree := by
  refine (natDegree_C_mul_le c _).trans (natDegree_comp_le.trans ?_)
  exact (Nat.mul_le_mul_left g.natDegree ((natDegree_C_mul_le d X).trans natDegree_X_le)).trans
    (by simp)

/-- `treeSquareRootPolysEquiv` preserves polynomial degree. -/
theorem natDegree_treeSquareRootPolysEquiv {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (k i : ℕ)
    (f₀ : squareRootPolysOn (treeSquares p q ζ k 0)) :
    (treeSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq k i f₀ : (ZMod p)[X]).natDegree =
      (f₀ : (ZMod p)[X]).natDegree := by
  let e := treeSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq k i
  refine le_antisymm (natDegree_C_mul_comp_C_mul_X_le _ _ _) ?_
  have hsymm := natDegree_C_mul_comp_C_mul_X_le (η⁻¹ ^ i) (ξ ^ i) (e f₀ : (ZMod p)[X])
  change (e.symm (e f₀) : (ZMod p)[X]).natDegree ≤ (e f₀ : (ZMod p)[X]).natDegree at hsymm
  rwa [e.symm_apply_apply] at hsymm

/-! ### Generalized Kedlaya–Kopparty degree bounds on $F_i^k$ -/

private lemma eq_C_of_derivative_eq_zero_of_natDegree_lt {p : ℕ} [Fact p.Prime] {Q : (ZMod p)[X]}
    (hQ_deg : Q.natDegree < p) (hQ' : derivative Q = 0) : Q = C (Q.coeff 0) := by
  ext m
  rcases m with _ | k; · simp
  simp only [coeff_C_succ]
  by_cases hlt : k + 1 < p
  · have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff k) hQ'
    rw [coeff_derivative, coeff_zero, show ((k : ZMod p) + 1) = ((k + 1 : ℕ) : ZMod p) by
      push_cast; rfl] at hc
    refine (mul_eq_zero.mp hc).resolve_right fun h0 ↦ ?_
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0); omega
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma eq_C_mul_of_derivative_mul_eq :
    ∀ n : ℕ, ∀ {p : ℕ} [Fact p.Prime] {F B : (ZMod p)[X]},
      B.natDegree = n → F ≠ 0 → B ≠ 0 → F.natDegree < p → B.natDegree < p →
      derivative F * B = F * derivative B → ∃ c : (ZMod p)ˣ, F = C (c : ZMod p) * B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p _ F B hn hF hB hF_deg hB_deg hderiv
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hn
      have hb_ne : b ≠ 0 := by rintro rfl; exact hB C_0
      rw [derivative_C, mul_zero] at hderiv
      have hF_C := eq_C_of_derivative_eq_zero_of_natDegree_lt hF_deg
        ((mul_eq_zero.mp hderiv).resolve_right hB)
      have hf0_ne : F.coeff 0 ≠ 0 := by rintro h0; rw [h0, C_0] at hF_C; exact hF hF_C
      refine ⟨Units.mk0 (F.coeff 0 * b⁻¹) (mul_ne_zero hf0_ne (inv_ne_zero hb_ne)), ?_⟩
      rw [Units.val_mk0, C_mul, mul_assoc, ← C_mul, inv_mul_cancel₀ hb_ne, C_1, mul_one]
      exact hF_C
    · let b := B.leadingCoeff
      have hb_ne : b ≠ 0 := leadingCoeff_ne_zero.mpr hB
      let Bm := C b⁻¹ * B
      have hBm_deg : Bm.natDegree = n := by rw [natDegree_C_mul (inv_ne_zero hb_ne), hn]
      have hBm_monic : Bm.Monic := by
        rw [Monic, leadingCoeff, hBm_deg, coeff_C_mul, ← hn, ← leadingCoeff,
          inv_mul_cancel₀ hb_ne]
      have hBm_ne1 : Bm ≠ 1 := by rintro h1; rw [h1, natDegree_one] at hBm_deg; omega
      let Q := C b⁻¹ * (F /ₘ Bm)
      let R := F %ₘ Bm
      have hF_div : F = Q * B + R := by
        have h := modByMonic_add_div F Bm; dsimp only [Q, R, Bm] at h ⊢; linear_combination -h
      have hR_deg : R.natDegree < n := by
        simpa [R, hBm_deg] using natDegree_modByMonic_lt F hBm_monic hBm_ne1
      have hQ_deg : Q.natDegree < p := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, natDegree_zero]; exact (Fact.out : p.Prime).pos
        · have hQB : Q * B = F - R := by linear_combination -hF_div
          have hm := natDegree_mul hQ0 hB
          have hle := hQB ▸ natDegree_sub_le F R; omega
      have hF'_eq : derivative F = derivative Q * B + Q * derivative B + derivative R := by
        conv_lhs => rw [hF_div]; rw [derivative_add, derivative_mul]
      have hrel : derivative Q * (B * B) = R * derivative B - derivative R * B := by
        have h1 : (derivative Q * B + Q * derivative B + derivative R) * B =
            (Q * B + R) * derivative B := by rw [← hF'_eq, ← hF_div]; exact hderiv
        linear_combination h1
      have hQ' : derivative Q = 0 := by
        by_contra hQ'_ne
        have hlhs_deg : 2 * n ≤ (derivative Q * (B * B)).natDegree := by
          rw [natDegree_mul hQ'_ne (mul_ne_zero hB hB), natDegree_mul hB hB, hn]; omega
        have hd1 : (R * derivative B).natDegree < 2 * n := by
          have := natDegree_derivative_le B; exact natDegree_mul_le.trans_lt (by omega)
        have hd2 : (derivative R * B).natDegree < 2 * n := by
          rcases eq_or_lt_of_le (Nat.zero_le R.natDegree) with hR0 | hR_pos
          · obtain ⟨r, hr⟩ := natDegree_eq_zero.mp hR0.symm
            rw [← hr, derivative_C, zero_mul, natDegree_zero]; omega
          · have := natDegree_derivative_le R; exact natDegree_mul_le.trans_lt (by omega)
        have hrhs_lt := (natDegree_sub_le (R * derivative B) (derivative R * B)).trans_lt
          (max_lt hd1 hd2)
        rw [hrel] at hlhs_deg; omega
      have hQ_C := eq_C_of_derivative_eq_zero_of_natDegree_lt hQ_deg hQ'
      have hR0 : R = 0 := by
        by_contra hR_ne
        rw [hQ', zero_mul] at hrel
        obtain ⟨c, hc⟩ := ih R.natDegree hR_deg rfl hB hR_ne hB_deg (by omega)
          (by linear_combination -hrel)
        have hdeg_eq := congrArg natDegree hc
        rw [natDegree_C_mul c.ne_zero] at hdeg_eq; omega
      rw [hR0, add_zero, hQ_C] at hF_div
      have hq0_ne : Q.coeff 0 ≠ 0 := by
        rintro h0; rw [h0, C_0, zero_mul] at hF_div; exact hF hF_div
      exact ⟨Units.mk0 (Q.coeff 0) hq0_ne, hF_div⟩

/-- Logarithmic-derivative characterization over $\mathbb{F}_p[X]$: if $f, B \ne 0$ satisfy
$2 \cdot \deg f < p$, $\deg B < p$, and $2 f' B = f B'$, then $f^2 = c B$ for some unit
$c \in \mathbb{F}_p^\times$. -/
theorem sq_eq_C_mul_of_two_mul_derivative_mul_eq {p : ℕ} [Fact p.Prime]
    {f B : (ZMod p)[X]} (hf : f ≠ 0) (hB : B ≠ 0) (hf_deg : 2 * f.natDegree < p)
    (hB_deg : B.natDegree < p) (hderiv : C 2 * derivative f * B = f * derivative B) :
    ∃ c : (ZMod p)ˣ, f ^ 2 = C (c : ZMod p) * B := by
  have hF_deg : (f ^ 2).natDegree < p := by rw [sq, natDegree_mul hf hf]; omega
  have hd : derivative (f ^ 2) = C 2 * f * derivative f := by
    rw [sq, derivative_mul, C_ofNat]; ring
  exact eq_C_mul_of_derivative_mul_eq B.natDegree rfl (pow_ne_zero 2 hf) hB hF_deg hB_deg
    (calc derivative (f ^ 2) * B = f * (C 2 * derivative f * B) := by rw [hd]; ring
      _ = f ^ 2 * derivative B := by rw [hderiv]; ring)

/-- Exclusion of the boundary degree $2 \cdot \deg f = M_k$ when $\deg f \ge 2$: no polynomial
$f \in \mathbb{F}_p[X]$ ($p \ne 2$) of degree $d \ge 2$ satisfies $f(X)^2 = c X^{2d} + X - c$. -/
private lemma not_sq_eq_C_mul_X_pow_add_X_sub_C {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hd2 : 2 ≤ f.natDegree) {c : ZMod p}
    (hf2 : f ^ 2 = C c * X ^ (2 * f.natDegree) + (X - C c)) : False := by
  let d := f.natDegree
  change f ^ 2 = C c * X ^ (2 * d) + (X - C c) at hf2
  have had_ne : f.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd2)
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two hp
  have hvanish : ∀ m : ℕ, 1 ≤ m → m ≤ d - 1 → f.coeff (d - m) = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hmd
      have hrhs0 : (f ^ 2).coeff (2 * d - m) = 0 := by
        rw [hf2, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        repeat rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        simp
      rw [sq, coeff_mul] at hrhs0
      let p₁ : ℕ × ℕ := (d, d - m)
      let p₂ : ℕ × ℕ := (d - m, d)
      have hp_ne : p₁ ≠ p₂ := fun h ↦ by
        have := congrArg Prod.fst h; dsimp only [p₁, p₂] at this; omega
      have hpair_sub : ({p₁, p₂} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (2 * d - m) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · simp only [p₁, Finset.mem_antidiagonal]; omega
        · rw [Finset.mem_singleton.mp hx2]; simp only [p₂, Finset.mem_antidiagonal]; omega
      rw [← Finset.sum_subset hpair_sub] at hrhs0
      · rw [Finset.sum_pair hp_ne] at hrhs0; dsimp only [p₁, p₂] at hrhs0
        exact (mul_eq_zero.mp (show (2 * f.coeff d) * f.coeff (d - m) = 0 by
          linear_combination hrhs0)).resolve_left (mul_ne_zero h2_ne had_ne)
      · rintro ⟨u, v⟩ huv hnot
        rw [Finset.mem_antidiagonal] at huv
        simp only [p₁, p₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
        rcases lt_trichotomy u d with hlt | rfl | hgt
        · rcases lt_or_ge u (d - m) with hlt2 | hge2
          · rw [coeff_eq_zero_of_natDegree_lt (show d < v by omega), mul_zero]
          · have hm' := ih (d - u) (by omega) (by omega) (by omega)
            rw [show d - (d - u) = u by omega] at hm'; rw [hm', zero_mul]
        · exact absurd ⟨rfl, by omega⟩ hnot.1
        · rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hc1_rhs : (f ^ 2).coeff 1 = 1 := by
    rw [hf2, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp
  have hf1 : f.coeff 1 = 0 := by
    simpa [show d - (d - 1) = 1 by omega] using hvanish (d - 1) (by omega) (le_refl _)
  have hc1_lhs : (f ^ 2).coeff 1 = 0 := by
    rw [sq, coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]; simp [hf1]
  exact one_ne_zero (hc1_rhs.symm.trans hc1_lhs)

private lemma two_mul_treeSize_le_three_mul_natDegree_zero {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s - 1)
    (hM : 3 ≤ 2 ^ k * q) {f : (ZMod p)[X]}
    (hf : ComputesSquareRootsOn (treeSquares p q ζ k 0) f) :
    2 * (2 ^ k * q) ≤ 3 * f.natDegree := by
  let M := 2 ^ k * q
  let d := f.natDegree
  have hM_even : 2 * (2 ^ (k - 1) * q) = M := by
    dsimp only [M]; rw [← mul_assoc, ← two_pow_eq_two_mul hk1]
  have h2M_lt_p : 2 * M < p := by
    have hle : 2 ^ k ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) hks
    have hmul : 2 * M ≤ 2 * (2 ^ (s - 1) * q) := by dsimp only [M]; nlinarith
    have hr := half_sub_one_eq hp hq_odd hp_eq
    have hp_ge := (Fact.out : p.Prime).two_le; omega
  by_contra hlt_not
  have h3d : 3 * d < 2 * M := by dsimp only [M, d]; omega
  have h0_lt : 0 < 2 ^ (s - k - 1) := by positivity
  obtain ⟨A, hA_eq⟩ : (X ^ M - 1 : (ZMod p)[X]) ∣ (f ^ 2 - X) := by
    have hv := nodal_treeSquares hp hq_odd hp_eq hζ hks h0_lt
    rw [mul_zero, pow_zero, C_1, Lagrange.nodal_eq] at hv
    rw [← hv]; exact prod_X_sub_C_dvd_sq_sub_X hf
  have hd_pos : 0 < d := by
    by_contra hd0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (show f.natDegree = 0 by omega)
    have hcard : 1 < #(treeSquares p q ζ k 0) := by
      rw [card_treeSquares hp hq_odd hp_eq hζ hks h0_lt]; omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
    have ha' := computesSquareRootsOn_iff.mp hf a ha
    have hb' := computesSquareRootsOn_iff.mp hf b hb
    simp only [eval_C] at ha' hb'; exact hab (ha'.symm.trans hb')
  have hf_ne : f ≠ 0 := by rintro rfl; simp [d] at hd_pos
  have hsq_deg : (f ^ 2).natDegree = 2 * d := by rw [sq, natDegree_mul hf_ne hf_ne]; omega
  have hsub_deg : (f ^ 2 - X).natDegree = 2 * d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, hsq_deg]; omega), hsq_deg]
  have hA_ne : A ≠ 0 := by
    rintro rfl; rw [mul_zero] at hA_eq; rw [hA_eq, natDegree_zero] at hsub_deg; omega
  have hXM_monic : (X ^ M - 1 : (ZMod p)[X]).Monic :=
    by simpa using monic_X_pow_sub_C (1 : ZMod p) (by omega : M ≠ 0)
  have h2d_eq : 2 * d = M + A.natDegree := by
    have hm := congrArg natDegree hA_eq
    rwa [hsub_deg, natDegree_mul hXM_monic.ne_zero hA_ne,
      show (X ^ M - 1 : (ZMod p)[X]).natDegree = M by
        simpa using natDegree_X_pow_sub_C (R := ZMod p) (n := M) (a := 1)] at hm
  have hd2 : 2 ≤ d := by omega
  let B := X - A
  have hf2 : f ^ 2 = A * X ^ M + B := by dsimp only [B]; linear_combination hA_eq
  have h2d_gt : M < 2 * d := by
    rcases eq_or_lt_of_le (show M ≤ 2 * d by omega) with h_eq | h_gt
    · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show A.natDegree = 0 by omega)
      refine False.elim (not_sq_eq_C_mul_X_pow_add_X_sub_C hp hd2 (c := c) ?_)
      change f ^ 2 = C c * X ^ (2 * d) + (X - C c); rw [hc, ← h_eq]; exact hf2
    · exact h_gt
  have hB_deg : B.natDegree ≤ 2 * d - M :=
    (natDegree_sub_le X A).trans_eq (by rw [natDegree_X]; omega)
  have hB_ne : B ≠ 0 := fun hB0 ↦ by
    have hAX : A = X := (sub_eq_zero.mp hB0).symm; rw [hAX, natDegree_X] at h2d_eq; omega
  have hf2_deriv : C 2 * f * derivative f =
      derivative A * X ^ M + A * (C (M : ZMod p) * X ^ (M - 1)) + derivative B := by
    have hd := congrArg derivative hf2
    rw [sq, derivative_mul, derivative_add, derivative_mul, derivative_X_pow] at hd
    rw [C_ofNat]; linear_combination hd
  have hdvd_diff : X ^ (M - 1) ∣ (C 2 * derivative f * B - f * derivative B) := by
    refine ⟨(f * derivative A - C 2 * derivative f * A) * X + f * A * C (M : ZMod p), ?_⟩
    have hXM_split : (X : (ZMod p)[X]) ^ M = X * X ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    dsimp only [M, B] at hf2 hf2_deriv hXM_split ⊢
    linear_combination -C 2 * derivative f * hf2 + f * hf2_deriv +
      (f * derivative A - C 2 * derivative f * A) * hXM_split
  have hdiff_zero : C 2 * derivative f * B - f * derivative B = 0 := by
    by_contra hdiff_ne
    have hle := natDegree_le_of_dvd hdvd_diff hdiff_ne; rw [natDegree_X_pow] at hle
    have hd_left : (C 2 * derivative f * B).natDegree < M - 1 := by
      have := (natDegree_C_mul_le 2 _).trans (natDegree_derivative_le f)
      exact natDegree_mul_le.trans_lt (by omega)
    have hd_right : (f * derivative B).natDegree < M - 1 := by
      rcases eq_or_lt_of_le (Nat.zero_le B.natDegree) with hB0 | hB_pos
      · obtain ⟨b, hb⟩ := natDegree_eq_zero.mp hB0.symm
        rw [← hb, derivative_C, mul_zero, natDegree_zero]; omega
      · have := natDegree_derivative_le B; exact natDegree_mul_le.trans_lt (by omega)
    have := (natDegree_sub_le (C 2 * derivative f * B) (f * derivative B)).trans_lt
      (max_lt hd_left hd_right)
    omega
  obtain ⟨c, hc⟩ := sq_eq_C_mul_of_two_mul_derivative_mul_eq hf_ne hB_ne (by omega)
    (by omega) (sub_eq_zero.mp hdiff_zero)
  have hc_deg := congrArg natDegree hc
  rw [hsq_deg, natDegree_C_mul c.ne_zero] at hc_deg; omega

/-- Generalized Kedlaya–Kopparty lower bound on tree varieties: for $1 \le k \le s - 1$, any
index $i$, and $M_k = 2^k q \ge 3$, every polynomial $f \in \mathbb{F}_p[X]$ computing square
roots on $S_i^k$ satisfies $2 (2^k q) \le 3 \cdot \deg f$. -/
theorem two_mul_treeSize_le_three_mul_natDegree {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s - 1) (i : ℕ)
    (hM : 3 ≤ 2 ^ k * q) {f : (ZMod p)[X]}
    (hf : ComputesSquareRootsOn (treeSquares p q ζ k i) f) :
    2 * (2 ^ k * q) ≤ 3 * f.natDegree := by
  obtain ⟨ξ, ⟨hξ1, hξq⟩, -⟩ := exists_unique_primitiveRoot_pow_odd hq_odd hζ
  obtain ⟨-, -, η, hη, -⟩ := isPrimitiveRoot_and_sq_of_pow_odd_eq hp hq_odd hp_eq hζ hξ1 hξq
  let e := treeSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq k i
  let f₀ := e.symm ⟨f, mem_squareRootPolysOn.mpr hf⟩
  have hdeg : (f₀ : (ZMod p)[X]).natDegree = f.natDegree := by
    have h := natDegree_treeSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq k i f₀
    rw [e.apply_symm_apply] at h; exact h.symm
  rw [← hdeg]
  exact two_mul_treeSize_le_three_mul_natDegree_zero hp hq_odd hp_eq hζ hk1 hks hM
    (mem_squareRootPolysOn.mp f₀.2)

/-- Leaf-level ($k = 0$) degree lower bound: when $q \ge 3$ and $i < 2^{s - 1}$, every polynomial
computing square roots on $S_i^0$ has degree at least $(q + 1)/2$. -/
theorem treeSquares_zero_natDegree_ge {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {i : ℕ} (hi : i < 2 ^ (s - 1)) {f : (ZMod p)[X]}
    (hf : ComputesSquareRootsOn (treeSquares p q ζ 0 i) f) :
    (q + 1) / 2 ≤ f.natDegree := by
  rw [treeSquares_zero] at hf
  exact minimalCosetPoly_natDegree_le_of_three_le hp hq_odd hq3 hp_eq hζ hi hf

/-- Canonical representative upper bound on $S_i^k$: for $k \le s - 1$ and $i < 2^{s - k - 1}$,
`f %ₘ Lagrange.nodal (treeSquares p q ζ k i) id` has degree strictly less than $M_k = 2^k q$. -/
theorem natDegree_modByMonic_nodal_treeSquares_lt {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hks : k ≤ s - 1)
    (hi : i < 2 ^ (s - k - 1)) (f : (ZMod p)[X]) :
    (f %ₘ Lagrange.nodal (treeSquares p q ζ k i) id).natDegree < 2 ^ k * q := by
  have hcard := card_treeSquares hp hq_odd hp_eq hζ hks hi
  have hpos : 0 < 2 ^ k * q := mul_pos (by positivity) hq_odd.pos
  have hne1 : Lagrange.nodal (treeSquares p q ζ k i) id ≠ 1 := fun h1 ↦ by
    have hd := congrArg natDegree h1
    rw [Lagrange.natDegree_nodal, hcard, natDegree_one] at hd; omega
  simpa [Lagrange.natDegree_nodal, hcard] using
    natDegree_modByMonic_lt f Lagrange.nodal_monic hne1

/-- Kedlaya–Kopparty degree lower bound for primes $p \equiv 1 \pmod 4$ with $p \ge 13$: every
square-root polynomial $f \in \mathcal{F}$ satisfies $p - 1 \le 3 \cdot \deg f$. -/
theorem sub_one_le_three_mul_natDegree_of_one_mod_four {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hp13 : 13 ≤ p) {f : (ZMod p)[X]} (hf : ComputesSquareRoots f) :
    p - 1 ≤ 3 * f.natDegree := by
  have hp2 : p ≠ 2 := by omega
  let s := (p - 1).factorization 2; let q := (p - 1) / 2 ^ s
  have hp_sub_pos : 0 < p - 1 := by omega
  have hp_eq : p - 1 = 2 ^ s * q := (Nat.mul_div_cancel' (Nat.ordProj_dvd (p - 1) 2)).symm
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]; by_contra hq_even
    have hpow_dvd : 2 ^ (s + 1) ∣ p - 1 := by
      rw [hp_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ s) (Nat.dvd_of_mod_eq_zero (by omega))
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hp_sub_pos.ne').mp hpow_dvd
    omega
  have hs2 : 2 ≤ s := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hp_sub_pos.ne').mp
    ⟨(p - 1) / 4, by omega⟩
  obtain ⟨γ, hγ⟩ := exists_primitiveRoot_sub_one p
  have hζ : IsPrimitiveRoot (γ ^ (2 * q)) (2 ^ (s - 1)) :=
    hγ.pow hp_sub_pos (by rw [hp_eq, two_pow_eq_two_mul (by omega : 1 ≤ s)]; ring)
  have hf_tree : ComputesSquareRootsOn (treeSquares p q (γ ^ (2 * q)) (s - 1) 0) f := by
    rwa [treeSquares_top (p := p) hp2 hq_odd hp_eq hζ, ← computesSquareRoots_def]
  have hr := half_sub_one_eq hp2 hq_odd hp_eq
  have := two_mul_treeSize_le_three_mul_natDegree hp2 hq_odd hp_eq hζ
    (by omega : 1 ≤ s - 1) (le_refl (s - 1)) 0 (by omega : 3 ≤ 2 ^ (s - 1) * q) hf_tree
  omega

private lemma isPrimitiveRoot_of_pow_eq_one {m d : ℕ} (hd : 0 < d) {ζ : ZMod m}
    (h1 : ζ ^ d = 1) (hrem : ∀ r : Fin d, (r : ℕ) ≠ 0 → ζ ^ (r : ℕ) ≠ 1) :
    IsPrimitiveRoot ζ d := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨h1, fun l hl ↦ ?_⟩; by_contra hndvd
  have hpow : ζ ^ l = ζ ^ (l % d) := by
    conv_lhs => rw [← Nat.div_add_mod l d]; rw [pow_add, pow_mul, h1, one_pow, one_mul]
  exact hrem ⟨l % d, Nat.mod_lt l hd⟩ (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)) (hpow ▸ hl)

local instance instFactPrime5Tree : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Counterexample at $M_1 = 2$ for $p = 5$ ($s = 2, q = 1, k = 1, i = 0$): all standing
hypotheses hold, yet $f(X) = X + 3$ computes square roots on $S_0^1 = S = \{1, 4\}$ with
$3 \cdot \deg f = 3 < 4 = 2 M_1 = p - 1$. -/
theorem counterexample_tree_lower_bound_p5 :
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ Odd 1 ∧ 5 - 1 = 2 ^ 2 * 1 ∧ 2 ≤ 2 ∧ 1 ≤ 1 ∧ 1 ≤ 2 - 1 ∧
      0 < 2 ^ (2 - 1 - 1) ∧ IsPrimitiveRoot (4 : ZMod 5) (2 ^ (2 - 1)) ∧
      ComputesSquareRootsOn (treeSquares 5 1 (4 : ZMod 5) 1 0) (X + C 3) ∧
      ComputesSquareRoots (X + C 3 : (ZMod 5)[X]) ∧
      3 * (X + C 3 : (ZMod 5)[X]).natDegree < 2 * (2 ^ 1 * 1) := by
  have hprim : IsPrimitiveRoot (4 : ZMod 5) 2 :=
    isPrimitiveRoot_of_pow_eq_one (by decide) (by decide) (by decide)
  have hval : ∀ a : ZMod 5, a ^ 2 = 1 → (a + 3) ^ 2 = a := by decide
  have hcs : ComputesSquareRoots (X + C 3 : (ZMod 5)[X]) :=
    computesSquareRoots_iff.mpr fun a ha ↦ by
      simpa using hval a ((mem_quadraticResidues_zmod_iff_pow_eq_one (by decide : 5 ≠ 2)).mp ha)
  have hcs_tree : ComputesSquareRootsOn (treeSquares 5 1 (4 : ZMod 5) 1 0) (X + C 3) := by
    rwa [treeSquares_top (p := 5) (by decide) odd_one (by decide : 5 - 1 = 2 ^ 2 * 1) hprim,
      ← computesSquareRoots_def]
  exact ⟨Fact.out, by decide, odd_one, by decide, by decide, by decide, by decide, by decide,
    hprim, hcs_tree, hcs, by rw [natDegree_X_add_C 3]; decide⟩

local instance instFactPrime17Tree : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Counterexample at $M_1 = 2$ for $p = 17$ ($s = 4, q = 1, k = 1, i = 0$): even though
$p \ge 13$, at the internal level $k = 1$ we have $M_1 = 2$, and $f(X) = 7 X + 11$ computes square
roots on $S_0^1 = \{1, 16\}$ with $3 \cdot \deg f = 3 < 4 = 2 M_1$. -/
theorem counterexample_tree_lower_bound_p17_k1 :
    Nat.Prime 17 ∧ 17 ≠ 2 ∧ Odd 1 ∧ 17 - 1 = 2 ^ 4 * 1 ∧ 2 ≤ 4 ∧ 1 ≤ 1 ∧ 1 ≤ 4 - 1 ∧
      0 < 2 ^ (4 - 1 - 1) ∧ IsPrimitiveRoot (9 : ZMod 17) (2 ^ (4 - 1)) ∧
      ComputesSquareRootsOn (treeSquares 17 1 (9 : ZMod 17) 1 0) (C 7 * X + C 11) ∧
      3 * (C 7 * X + C 11 : (ZMod 17)[X]).natDegree < 2 * (2 ^ 1 * 1) := by
  have hprim : IsPrimitiveRoot (9 : ZMod 17) 8 :=
    isPrimitiveRoot_of_pow_eq_one (by decide) (by decide) (by decide)
  have hval : ∀ a : ZMod 17, a ^ 2 = 1 → (7 * a + 11) ^ 2 = a := by decide
  have hcs : ComputesSquareRootsOn (treeSquares 17 1 (9 : ZMod 17) 1 0) (C 7 * X + C 11) :=
    computesSquareRootsOn_iff.mpr fun a ha ↦ by
      simpa using hval a (by simpa using (mem_treeSquares.mp ha).2)
  exact ⟨by decide, by decide, odd_one, by decide, by decide, by decide, by decide, by decide,
    hprim, hcs, by rw [natDegree_linear (by decide : (7 : ZMod 17) ≠ 0)]; decide⟩

/-! ### One-level dyadic gluing, automatic non-cancellation, and penultimate-level bounds -/

/-- One-level dyadic gluing operator
$f(X) = \frac{1}{2 \alpha} \bigl(X^M (f_i(X) - f_j(X)) + \alpha (f_i(X) + f_j(X))\bigr)$ sending
a sibling pair $(f_i, f_j)$ at level $k$ to level $k + 1$. -/
noncomputable def oneLevelGluing {p : ℕ} (M : ℕ) (α : ZMod p) (fi fj : (ZMod p)[X]) :
    (ZMod p)[X] :=
  C ((2 * α)⁻¹) * (X ^ M * (fi - fj) + C α * (fi + fj))

theorem oneLevelGluing_def {p : ℕ} (M : ℕ) (α : ZMod p) (fi fj : (ZMod p)[X]) :
    oneLevelGluing M α fi fj = C ((2 * α)⁻¹) * (X ^ M * (fi - fj) + C α * (fi + fj)) := by rfl

private lemma oneLevelGluing_eq_left_add {p : ℕ} [Fact p.Prime] (M : ℕ) {α : ZMod p}
    (h2α : 2 * α ≠ 0) (fi fj : (ZMod p)[X]) :
    oneLevelGluing M α fi fj = fi + C ((2 * α)⁻¹) * (fi - fj) * (X ^ M - C α) := by
  have hC : C ((2 * α)⁻¹) * (2 * C α) = (1 : (ZMod p)[X]) := by
    rw [← C_ofNat, ← C_mul, ← C_mul, inv_mul_cancel₀ h2α, C_1]
  rw [oneLevelGluing_def]; linear_combination fi * hC

private lemma oneLevelGluing_eq_right_add {p : ℕ} [Fact p.Prime] (M : ℕ) {α : ZMod p}
    (h2α : 2 * α ≠ 0) (fi fj : (ZMod p)[X]) :
    oneLevelGluing M α fi fj = fj + C ((2 * α)⁻¹) * (fi - fj) * (X ^ M + C α) := by
  have hC : C ((2 * α)⁻¹) * (2 * C α) = (1 : (ZMod p)[X]) := by
    rw [← C_ofNat, ← C_mul, ← C_mul, inv_mul_cancel₀ h2α, C_1]
  rw [oneLevelGluing_def]; linear_combination fj * hC

/-- On the left sibling subset $S_i^k$, `oneLevelGluing` evaluates to $f_i(a)$. -/
theorem eval_oneLevelGluing_left {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (fi fj : (ZMod p)[X]) {a : ZMod p}
    (ha : a ∈ treeSquares p q ζ k i) :
    (oneLevelGluing (2 ^ k * q) (ζ ^ (2 ^ k * i)) fi fj).eval a = fi.eval a := by
  have h2α : 2 * ζ ^ (2 ^ k * i) ≠ 0 :=
    mul_ne_zero (two_ne_zero_of_ne_two hp) (pow_ne_zero _ (hζ.ne_zero (by positivity)))
  rw [oneLevelGluing_eq_left_add (2 ^ k * q) h2α]; simp [(mem_treeSquares.mp ha).2]

/-- On the right sibling subset $S_{i + 2^{s - 2 - k}}^k$, `oneLevelGluing` evaluates to
$f_j(a)$. -/
theorem eval_oneLevelGluing_right {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hk : k + 1 ≤ s - 1)
    (fi fj : (ZMod p)[X]) {a : ZMod p}
    (ha : a ∈ treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) :
    (oneLevelGluing (2 ^ k * q) (ζ ^ (2 ^ k * i)) fi fj).eval a = fj.eval a := by
  have h2α : 2 * ζ ^ (2 ^ k * i) ≠ 0 :=
    mul_ne_zero (two_ne_zero_of_ne_two hp) (pow_ne_zero _ (hζ.ne_zero (by positivity)))
  have haM : a ^ (2 ^ k * q) = -ζ ^ (2 ^ k * i) := by
    rw [← pow_sibling_eq_neg hζ hk i]; exact (mem_treeSquares.mp ha).2
  rw [oneLevelGluing_eq_right_add (2 ^ k * q) h2α]; simp [haM]

/-- If $f_i$ and $f_j$ compute square roots on $S_i^k$ and $S_{i + 2^{s - 2 - k}}^k$ respectively,
then `oneLevelGluing` computes square roots on $S_i^{k + 1}$. -/
theorem computesSquareRootsOn_oneLevelGluing {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hk : k + 1 ≤ s - 1)
    {fi fj : (ZMod p)[X]} (hfi : ComputesSquareRootsOn (treeSquares p q ζ k i) fi)
    (hfj : ComputesSquareRootsOn (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) fj) :
    ComputesSquareRootsOn (treeSquares p q ζ (k + 1) i)
      (oneLevelGluing (2 ^ k * q) (ζ ^ (2 ^ k * i)) fi fj) := by
  rw [← treeSquares_succ_eq_union hζ hk, computesSquareRootsOn_iff]
  intro a ha; rcases Finset.mem_union.mp ha with hai | haj
  · rw [eval_oneLevelGluing_left hp hζ fi fj hai]; exact computesSquareRootsOn_iff.mp hfi a hai
  · rw [eval_oneLevelGluing_right hp hζ hk fi fj haj]
    exact computesSquareRootsOn_iff.mp hfj a haj

/-- If $\deg f_i < M$ and $\deg f_j < M$, then `oneLevelGluing M α fi fj` has degree strictly less
than $2 M$. -/
theorem natDegree_oneLevelGluing_lt {p : ℕ} {M : ℕ} (α : ZMod p)
    {fi fj : (ZMod p)[X]} (hfi : fi.natDegree < M) (hfj : fj.natDegree < M) :
    (oneLevelGluing M α fi fj).natDegree < 2 * M := by
  rw [oneLevelGluing_def]
  refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_))
  · have hsub := (natDegree_sub_le fi fj).trans_lt (max_lt hfi hfj)
    have hpow := natDegree_X_pow_le (R := ZMod p) M
    exact natDegree_mul_le.trans_lt (by omega)
  · have hadd := (natDegree_add_le fi fj).trans_lt (max_lt hfi hfj)
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)

/-- Explicit one-level gluing bijection between canonical reduced square-root polynomial pairs on
$(S_i^k, S_{i + 2^{s - 2 - k}}^k)$ and canonical reduced square-root polynomials on
$S_i^{k + 1}$. -/
noncomputable def oneLevelGluingEquiv {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {k i : ℕ} (hk : k + 1 ≤ s - 1) (hi : i < 2 ^ (s - 2 - k)) :
    ({f : (ZMod p)[X] // ComputesSquareRootsOn (treeSquares p q ζ k i) f ∧
        f.natDegree < 2 ^ k * q} ×
      {f : (ZMod p)[X] // ComputesSquareRootsOn (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) f ∧
        f.natDegree < 2 ^ k * q}) ≃
      {f : (ZMod p)[X] // ComputesSquareRootsOn (treeSquares p q ζ (k + 1) i) f ∧
        f.natDegree < 2 ^ (k + 1) * q} where
  toFun pair :=
    ⟨oneLevelGluing (2 ^ k * q) (ζ ^ (2 ^ k * i)) pair.1.1 pair.2.1,
      computesSquareRootsOn_oneLevelGluing hp hζ hk pair.1.2.1 pair.2.2.1, by
        rw [pow_succ', mul_assoc]; exact natDegree_oneLevelGluing_lt _ pair.1.2.2 pair.2.2.2⟩
  invFun f :=
    have hpow : 2 ^ (s - k - 1) = 2 * 2 ^ (s - 2 - k) := by
      rw [show s - k - 1 = (s - 2 - k) + 1 by omega, pow_succ']
    have hunion := treeSquares_succ_eq_union (q := q) hζ hk (i := i)
    (⟨f.1 %ₘ Lagrange.nodal (treeSquares p q ζ k i) id,
        (computesSquareRootsOn_modByMonic_nodal _ _).mpr
          (computesSquareRootsOn_iff.mpr fun a ha ↦
            computesSquareRootsOn_iff.mp f.2.1 a (hunion ▸ Finset.mem_union_left _ ha)),
        natDegree_modByMonic_nodal_treeSquares_lt hp hq_odd hp_eq hζ (by omega)
          (by omega) f.1⟩,
     ⟨f.1 %ₘ Lagrange.nodal (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) id,
        (computesSquareRootsOn_modByMonic_nodal _ _).mpr
          (computesSquareRootsOn_iff.mpr fun a ha ↦
            computesSquareRootsOn_iff.mp f.2.1 a (hunion ▸ Finset.mem_union_right _ ha)),
        natDegree_modByMonic_nodal_treeSquares_lt hp hq_odd hp_eq hζ (by omega)
          (by omega) f.1⟩)
  left_inv pair := by
    have hpow : 2 ^ (s - k - 1) = 2 * 2 ^ (s - 2 - k) := by
      rw [show s - k - 1 = (s - 2 - k) + 1 by omega, pow_succ']
    have hi' : i < 2 ^ (s - k - 1) := by omega
    have hj' : i + 2 ^ (s - 2 - k) < 2 ^ (s - k - 1) := by omega
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine eq_of_natDegree_lt_card_of_eval_eq_on
        (by rw [card_treeSquares hp hq_odd hp_eq hζ (by omega) hi']
            exact natDegree_modByMonic_nodal_treeSquares_lt hp hq_odd hp_eq hζ (by omega)
              hi' _)
        (by rw [card_treeSquares hp hq_odd hp_eq hζ (by omega) hi']; exact pair.1.2.2)
        fun a ha ↦ ?_
      rw [eval_modByMonic_nodal _ ha, eval_oneLevelGluing_left hp hζ _ _ ha]
    · refine eq_of_natDegree_lt_card_of_eval_eq_on
        (by rw [card_treeSquares hp hq_odd hp_eq hζ (by omega) hj']
            exact natDegree_modByMonic_nodal_treeSquares_lt hp hq_odd hp_eq hζ (by omega)
              hj' _)
        (by rw [card_treeSquares hp hq_odd hp_eq hζ (by omega) hj']; exact pair.2.2.2)
        fun a ha ↦ ?_
      rw [eval_modByMonic_nodal _ ha, eval_oneLevelGluing_right hp hζ hk _ _ ha]
  right_inv f := by
    have hpow : 2 ^ (s - k - 1) = 2 * 2 ^ (s - 2 - k) := by
      rw [show s - k - 1 = (s - 2 - k) + 1 by omega, pow_succ']
    have hi_succ : i < 2 ^ (s - (k + 1) - 1) := by
      simpa [show s - (k + 1) - 1 = s - 2 - k by omega] using hi
    have hc_succ := card_treeSquares hp hq_odd hp_eq hζ hk hi_succ
    refine Subtype.ext ?_; dsimp only
    refine eq_of_natDegree_lt_card_of_eval_eq_on
      (by rw [hc_succ]
          exact (natDegree_oneLevelGluing_lt _
            (natDegree_modByMonic_nodal_treeSquares_lt hp hq_odd hp_eq hζ (by omega)
              (by omega) f.1)
            (natDegree_modByMonic_nodal_treeSquares_lt hp hq_odd hp_eq hζ (by omega)
              (by omega) f.1)).trans_eq (by rw [pow_succ', mul_assoc]))
      (by rw [hc_succ]; exact f.2.2) fun a ha ↦ ?_
    rw [← treeSquares_succ_eq_union hζ hk] at ha
    rcases Finset.mem_union.mp ha with hai | haj
    · rw [eval_oneLevelGluing_left hp hζ _ _ hai, eval_modByMonic_nodal _ hai]
    · rw [eval_oneLevelGluing_right hp hζ hk _ _ haj, eval_modByMonic_nodal _ haj]

private noncomputable def reducedTreeEquivQuotient {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hks : k ≤ s - 1)
    (hi : i < 2 ^ (s - k - 1)) :
    {f : (ZMod p)[X] // ComputesSquareRootsOn (treeSquares p q ζ k i) f ∧
      f.natDegree < 2 ^ k * q} ≃
      quotientSquareRootPolys (treeSquares p q ζ k i) :=
  have hcard := card_treeSquares hp hq_odd hp_eq hζ hks hi
  have hne : (treeSquares p q ζ k i).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; exact mul_pos (by positivity) hq_odd.pos)
  (Equiv.subtypeEquivRight fun f ↦
    ⟨fun ⟨hf, hlt⟩ ↦ ⟨hf, fun _ ↦ hcard ▸ hlt, fun hemp ↦ absurd hemp hne.ne_empty⟩,
     fun ⟨hf, hlt, _⟩ ↦ ⟨hf, hcard ▸ hlt hne⟩⟩).trans
    (quotientSquareRootPolysEquivDegreeLT (treeSquares p q ζ k i)).symm

/-- Coordinate-ring one-level dyadic gluing bijection
$F_i^k \times F_{i + 2^{s - 2 - k}}^k \simeq F_i^{k + 1}$. -/
noncomputable def quotientTreeSquareRootPolysSuccEquiv {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hk : k + 1 ≤ s - 1)
    (hi : i < 2 ^ (s - 2 - k)) :
    quotientSquareRootPolys (treeSquares p q ζ k i) ×
      quotientSquareRootPolys (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) ≃
      quotientSquareRootPolys (treeSquares p q ζ (k + 1) i) :=
  have hpow : 2 ^ (s - k - 1) = 2 * 2 ^ (s - 2 - k) := by
    rw [show s - k - 1 = (s - 2 - k) + 1 by omega, pow_succ']
  have hi_succ : i < 2 ^ (s - (k + 1) - 1) := by
    simpa [show s - (k + 1) - 1 = s - 2 - k by omega] using hi
  ((Equiv.prodCongr
    (reducedTreeEquivQuotient hp hq_odd hp_eq hζ (by omega) (by omega)).symm
    (reducedTreeEquivQuotient hp hq_odd hp_eq hζ (by omega) (by omega)).symm).trans
    (oneLevelGluingEquiv hp hq_odd hp_eq hζ hk hi)).trans
    (reducedTreeEquivQuotient hp hq_odd hp_eq hζ hk hi_succ)

/-- Automatic non-cancellation on sibling tree varieties: if $f_i$ has degree $< 2^k q$ and
computes square roots on $S_i^k$, while $f_j$ computes square roots on $S_{i + 2^{s - 2 - k}}^k$,
then $f_i \ne f_j$. -/
theorem ne_of_computesSquareRootsOn_sibling_treeSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k i : ℕ} (hk : k + 1 ≤ s - 1)
    (hi : i < 2 ^ (s - 2 - k)) {fi fj : (ZMod p)[X]}
    (hfi : ComputesSquareRootsOn (treeSquares p q ζ k i) fi) (hfi_deg : fi.natDegree < 2 ^ k * q)
    (hfj : ComputesSquareRootsOn (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) fj) :
    fi ≠ fj := by
  rintro rfl
  have hboth : ComputesSquareRootsOn (treeSquares p q ζ (k + 1) i) fi := by
    rw [← treeSquares_succ_eq_union hζ hk, computesSquareRootsOn_iff]
    intro a ha; rcases Finset.mem_union.mp ha with hai | haj
    · exact computesSquareRootsOn_iff.mp hfi a hai
    · exact computesSquareRootsOn_iff.mp hfj a haj
  have hi_succ : i < 2 ^ (s - (k + 1) - 1) := by
    simpa [show s - (k + 1) - 1 = s - 2 - k by omega] using hi
  by_cases hM3 : 3 ≤ 2 ^ (k + 1) * q
  · have hlb := two_mul_treeSize_le_three_mul_natDegree hp hq_odd hp_eq hζ (by omega) hk i hM3
      hboth
    rw [pow_succ', mul_assoc] at hlb; omega
  · have hk0 : k = 0 := by
      rcases k with _ | k'; · rfl
      have h4 : 4 ≤ 2 ^ (k' + 1 + 1) :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      have := hq_odd.pos; nlinarith
    have hq1 : q = 1 := by subst hk0; have := hq_odd.pos; omega
    subst hk0 hq1
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (show fi.natDegree = 0 by omega)
    have hcard : 1 < #(treeSquares p 1 ζ 1 i) := by
      rw [card_treeSquares hp odd_one hp_eq hζ hk hi_succ]; decide
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
    have ha' := computesSquareRootsOn_iff.mp hboth a ha
    have hb' := computesSquareRootsOn_iff.mp hboth b hb
    simp only [eval_C] at ha' hb'; exact hab (ha'.symm.trans hb')

/-- Exact degree formula for one-level dyadic gluing on canonical representatives: when
$\deg f_i < 2^k q$ and $\deg f_j < 2^k q$, the glued polynomial on $S_i^{k + 1}$ has degree
$2^k q + \deg(f_i - f_j)$. -/
theorem natDegree_oneLevelGluing {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {k i : ℕ} (hk : k + 1 ≤ s - 1) (hi : i < 2 ^ (s - 2 - k)) {fi fj : (ZMod p)[X]}
    (hfi : ComputesSquareRootsOn (treeSquares p q ζ k i) fi) (hfi_deg : fi.natDegree < 2 ^ k * q)
    (hfj : ComputesSquareRootsOn (treeSquares p q ζ k (i + 2 ^ (s - 2 - k))) fj)
    (hfj_deg : fj.natDegree < 2 ^ k * q) :
    (oneLevelGluing (2 ^ k * q) (ζ ^ (2 ^ k * i)) fi fj).natDegree =
      2 ^ k * q + (fi - fj).natDegree := by
  have hne : fi - fj ≠ 0 := sub_ne_zero.mpr
    (ne_of_computesSquareRootsOn_sibling_treeSquares hp hq_odd hp_eq hζ hk hi hfi hfi_deg hfj)
  have h2α_inv : (2 * ζ ^ (2 ^ k * i))⁻¹ ≠ 0 := inv_ne_zero
    (mul_ne_zero (two_ne_zero_of_ne_two hp) (pow_ne_zero _ (hζ.ne_zero (by positivity))))
  rw [oneLevelGluing_def, natDegree_C_mul h2α_inv]
  have hdeg_left : (X ^ (2 ^ k * q) * (fi - fj)).natDegree = 2 ^ k * q + (fi - fj).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hne, natDegree_X_pow]
  have hdeg_right : (C (ζ ^ (2 ^ k * i)) * (fi + fj)).natDegree <
      (X ^ (2 ^ k * q) * (fi - fj)).natDegree := by
    rw [hdeg_left]
    have hadd := (natDegree_add_le fi fj).trans_lt (max_lt hfi_deg hfj_deg)
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  rw [natDegree_add_eq_left_of_natDegree_lt hdeg_right, hdeg_left]

/-- For any subset $A \subseteq S$ of nonzero quadratic residues modulo an odd prime $p$, the
coordinate-ring square-root set $F_A$ has cardinality $2^{|A|}$. -/
theorem card_quotientSquareRootPolys_of_subset_quadraticResidues {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {A : Finset (ZMod p)} (hA : A ⊆ quadraticResidues (ZMod p)) :
    Nat.card (quotientSquareRootPolys A) = 2 ^ #A := by
  have hpart : (Finset.univ : Finset A).biUnion (fun x : A ↦ ({x.1} : Finset (ZMod p))) = A := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and,
      Subtype.exists]
    exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun x : A ↦ ({x.1} : Finset (ZMod p))) :=
    fun x y hxy ↦ Finset.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h)
  rw [Nat.card_congr (quotientSquareRootPolysEquivPi hpart hdisj)]
  have hsingle : ∀ x : A, Nat.card (quotientSquareRootPolys ({x.1} : Finset (ZMod p))) = 2 := by
    intro x
    obtain ⟨hx_ne, b, hb_mul⟩ := mem_quadraticResidues_iff.mp (hA x.2)
    have hb_sq : b ^ 2 = x.1 := by rw [sq, ← hb_mul]
    have hb_ne : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb_mul; exact hx_ne hb_mul
    have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two hp
    have hc1 : #({x.1} : Finset (ZMod p)) = 1 := Finset.card_singleton x.1
    let eSign : ℤˣ ≃ {f : (ZMod p)[X] // ComputesSquareRootsOn ({x.1} : Finset (ZMod p)) f ∧
        (({x.1} : Finset (ZMod p)).Nonempty → f.natDegree < #({x.1} : Finset (ZMod p))) ∧
        (({x.1} : Finset (ZMod p)) = ∅ → f = 0)} :=
      { toFun := fun u ↦ ⟨C (signCast u * b),
          computesSquareRootsOn_iff.mpr fun a ha ↦ by
            rw [Finset.mem_singleton.mp ha, eval_C, mul_pow, signCast_sq, one_mul, hb_sq],
          fun _ ↦ by rw [natDegree_C, hc1]; decide, by simp⟩
        invFun := fun f ↦ if f.1.coeff 0 = b then 1 else -1
        left_inv := fun u ↦ by
          dsimp only; rcases Int.units_eq_one_or u with rfl | rfl
          · simp
          · have hnb : -b ≠ b := fun h ↦ mul_ne_zero h2_ne hb_ne (by linear_combination -h)
            have hc0 : (C (signCast (-1 : ℤˣ) * b)).coeff 0 ≠ b := by
              rw [coeff_C, signCast_neg_one, neg_one_mul]; exact hnb
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hc0
        right_inv := fun f ↦ by
          have hlt := f.2.2.1 (Finset.singleton_nonempty x.1)
          have hf_C : f.1 = C (f.1.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
          have hev := computesSquareRootsOn_iff.mp f.2.1 x.1 (Finset.mem_singleton_self x.1)
          rw [hf_C, eval_C] at hev
          have hsq : f.1.coeff 0 ^ 2 = b ^ 2 := hev.trans hb_sq.symm
          ext : 1; dsimp only; split_ifs with hc
          · rw [signCast_one, one_mul, ← hc, ← hf_C]
          · rw [signCast_neg_one, neg_one_mul,
              ← (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hc, ← hf_C] }
    have eu : ℤˣ ≃ Bool :=
      ⟨fun u ↦ u == 1, fun bl ↦ if bl then 1 else -1,
        fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide,
        fun bl ↦ by cases bl <;> decide⟩
    rw [Nat.card_congr (quotientSquareRootPolysEquivDegreeLT ({x.1} : Finset (ZMod p))),
      ← Nat.card_congr eSign, Nat.card_congr eu]; simp
  have : ∀ x : A, Finite (quotientSquareRootPolys ({x.1} : Finset (ZMod p))) :=
    fun x ↦ Nat.finite_of_card_ne_zero (by rw [hsingle x]; decide)
  rw [Nat.card_pi, Finset.prod_congr rfl fun x _ ↦ hsingle x, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe]

/-- At the penultimate tree level $k = s - 2$ ($p - 1 = 2^s q$, $s \ge 2$), the block size is
$M_{s - 2} = \frac{p - 1}{4}$ and both families $F_0^{s - 2}$ and $F_1^{s - 2}$ have cardinality
$2^{(p - 1) / 4}$. -/
theorem penultimate_treeSize_and_card {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) (hs : 2 ≤ s) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {i : ℕ} (hi : i < 2) :
    2 ^ (s - 2) * q = (p - 1) / 4 ∧
      Nat.card (quotientSquareRootPolys (treeSquares p q ζ (s - 2) i)) = 2 ^ ((p - 1) / 4) := by
  have hM : 2 ^ (s - 2) * q = (p - 1) / 4 := by
    have h4 : 2 ^ s = 4 * 2 ^ (s - 2) := by
      conv_lhs => rw [show s = 2 + (s - 2) by omega, pow_add]
      rfl
    rw [hp_eq, h4, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hi' : i < 2 ^ (s - (s - 2) - 1) := by simpa [show s - (s - 2) - 1 = 1 by omega] using hi
  have hsub : treeSquares p q ζ (s - 2) i ⊆ quadraticResidues (ZMod p) := by
    rw [treeSquares_def]; exact Finset.filter_subset _ _
  exact ⟨hM, by rw [card_quotientSquareRootPolys_of_subset_quadraticResidues hp hsub,
    card_treeSquares hp hq_odd hp_eq hζ (by omega) hi', hM]⟩

/-- Degree sandwich for minimal square-root polynomials when $p \equiv 1 \pmod 4$ and $p \ge 13$:
every minimal-degree polynomial $f \in \mathcal{F}$ satisfies
$p - 1 \le 3 \cdot \deg f$ and $\deg f \le \frac{p - 1}{2} - \frac{q - 1}{2}$. -/
theorem minimal_squareRootPoly_natDegree_bounds {p s q : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hp13 : 13 ≤ p) (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {f : (ZMod p)[X]}
    (hf : ComputesSquareRoots f)
    (hmin : ∀ g : (ZMod p)[X], ComputesSquareRoots g → f.natDegree ≤ g.natDegree) :
    p - 1 ≤ 3 * f.natDegree ∧ f.natDegree ≤ (p - 1) / 2 - (q - 1) / 2 := by
  refine ⟨sub_one_le_three_mul_natDegree_of_one_mod_four hp4 hp13 hf, ?_⟩
  obtain ⟨g, hg_cs, hg_deg⟩ := exists_computesSquareRoots_natDegree_le (by omega) hq_odd hp_eq
  exact (hmin g hg_cs).trans hg_deg

/-! ### Explicit $p = 41$ minimal degree-$17$ example and tree gluing -/

local instance instFactPrime41Tree : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- Penultimate left-branch polynomial $f_0^1 \in \mathbb{F}_{41}[X]$ (`main.tex:2186`). -/
noncomputable def example41Half0Poly : (ZMod 41)[X] :=
  X ^ 9 + X ^ 8 + C 15 * X ^ 7 + C 33 * X ^ 5 + C 18 * X ^ 4 + C 32 * X ^ 3 +
    C 32 * X ^ 2 + C 38 * X + C 36

theorem example41Half0Poly_def : example41Half0Poly =
    X ^ 9 + X ^ 8 + C 15 * X ^ 7 + C 33 * X ^ 5 + C 18 * X ^ 4 + C 32 * X ^ 3 +
      C 32 * X ^ 2 + C 38 * X + C 36 := by rfl

/-- Penultimate right-branch polynomial $f_1^1 \in \mathbb{F}_{41}[X]$ (`main.tex:2195`). -/
noncomputable def example41Half1Poly : (ZMod 41)[X] :=
  X ^ 9 + X ^ 8 + C 26 * X ^ 7 + C 18 * X ^ 6 + C 25 * X ^ 5 + C 35 * X ^ 4 +
    C 40 * X ^ 3 + C 23 * X ^ 2 + C 28 * X + C 34

theorem example41Half1Poly_def : example41Half1Poly =
    X ^ 9 + X ^ 8 + C 26 * X ^ 7 + C 18 * X ^ 6 + C 25 * X ^ 5 + C 35 * X ^ 4 +
      C 40 * X ^ 3 + C 23 * X ^ 2 + C 28 * X + C 34 := by rfl

/-- Explicit degree-$17$ minimal square-root polynomial modulo $41$ (`main.tex:2151`). -/
noncomputable def example41MinPoly : (ZMod 41)[X] :=
  C 15 * X ^ 17 + C 32 * X ^ 16 + C 4 * X ^ 15 + C 12 * X ^ 14 + C 37 * X ^ 13 +
    C 25 * X ^ 12 + C 5 * X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + C 9 * X ^ 6 + C 29 * X ^ 5 +
    C 6 * X ^ 4 + C 36 * X ^ 3 + C 7 * X ^ 2 + C 33 * X + C 35

theorem example41MinPoly_def : example41MinPoly =
    C 15 * X ^ 17 + C 32 * X ^ 16 + C 4 * X ^ 15 + C 12 * X ^ 14 + C 37 * X ^ 13 +
      C 25 * X ^ 12 + C 5 * X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + C 9 * X ^ 6 + C 29 * X ^ 5 +
      C 6 * X ^ 4 + C 36 * X ^ 3 + C 7 * X ^ 2 + C 33 * X + C 35 := by rfl

/-- Explicit degree-$18$ Tonelli–Shanks polynomial modulo $41$ (`main.tex:2153`). -/
noncomputable def example41TSPoly : (ZMod 41)[X] :=
  C 26 * X ^ 18 + C 10 * X ^ 13 + C 11 * X ^ 8 + C 36 * X ^ 3

theorem example41TSPoly_def :
    example41TSPoly = C 26 * X ^ 18 + C 10 * X ^ 13 + C 11 * X ^ 8 + C 36 * X ^ 3 := by rfl

/-- `example41MinPoly` has degree $17$. -/
@[simp]
theorem natDegree_example41MinPoly : example41MinPoly.natDegree = 17 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [example41MinPoly_def]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    repeat rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp
  · rw [example41MinPoly_def]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simpa using (by decide : (15 : ZMod 41) ≠ 0)

/-- `example41TSPoly` has degree $18$. -/
@[simp]
theorem natDegree_example41TSPoly : example41TSPoly.natDegree = 18 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [example41TSPoly_def]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    repeat rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp
  · rw [example41TSPoly_def]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    simpa using (by decide : (26 : ZMod 41) ≠ 0)

/-- One-level gluing of `example41Half0Poly` and `example41Half1Poly` at $M_1 = 10$, $\alpha = 1$
cancels the $X^9$ and $X^8$ prefixes and produces `example41MinPoly`. -/
theorem oneLevelGluing_example41Halves :
    oneLevelGluing 10 (1 : ZMod 41) example41Half0Poly example41Half1Poly = example41MinPoly := by
  have h21 : (2 * (1 : ZMod 41)) * 21 = 1 := by decide
  have h41z : (41 : ZMod 41) = 0 := by decide
  have h41 : (41 : (ZMod 41)[X]) = 0 := by rw [← C_ofNat, h41z, C_0]
  rw [oneLevelGluing_def, inv_eq_of_mul_eq_one_right h21, example41Half0Poly_def,
    example41Half1Poly_def, example41MinPoly_def]; simp only [C_ofNat, C_1]
  linear_combination (-6 * X ^ 17 - 10 * X ^ 16 + 4 * X ^ 15 - 9 * X ^ 14 - 5 * X ^ 13 +
    4 * X ^ 12 + 5 * X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + 21 * X ^ 7 + 9 * X ^ 6 + 29 * X ^ 5 +
    27 * X ^ 4 + 36 * X ^ 3 + 28 * X ^ 2 + 33 * X + 35) * h41

/-- `example41MinPoly` computes square roots on all nonzero squares modulo $41$. -/
theorem computesSquareRoots_example41MinPoly : ComputesSquareRoots example41MinPoly := by
  have hval : ∀ a : ZMod 41, a ^ 20 = 1 →
      (15 * a ^ 17 + 32 * a ^ 16 + 4 * a ^ 15 + 12 * a ^ 14 + 37 * a ^ 13 + 25 * a ^ 12 +
        5 * a ^ 11 + a ^ 10 + a ^ 9 + a ^ 8 + 9 * a ^ 6 + 29 * a ^ 5 + 6 * a ^ 4 + 36 * a ^ 3 +
        7 * a ^ 2 + 33 * a + 35) ^ 2 = a := by decide
  refine computesSquareRoots_iff.mpr fun a ha ↦ ?_; rw [example41MinPoly_def]
  simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X] using
    hval a ((mem_quadraticResidues_zmod_iff_pow_eq_one (by decide : 41 ≠ 2)).mp ha)

/-- `example41TSPoly` computes square roots on all nonzero squares modulo $41$. -/
theorem computesSquareRoots_example41TSPoly : ComputesSquareRoots example41TSPoly := by
  have hval : ∀ a : ZMod 41, a ^ 20 = 1 →
      (26 * a ^ 18 + 10 * a ^ 13 + 11 * a ^ 8 + 36 * a ^ 3) ^ 2 = a := by decide
  refine computesSquareRoots_iff.mpr fun a ha ↦ ?_; rw [example41TSPoly_def]
  simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X] using
    hval a ((mem_quadraticResidues_zmod_iff_pow_eq_one (by decide : 41 ≠ 2)).mp ha)

/-- `example41TSPoly` equals the all-ones Tonelli–Shanks polynomial at $\tau = 27$. -/
theorem example41TSPoly_eq_tonelliShanksPoly :
    example41TSPoly = tonelliShanksPoly 3 5 (27 : ZMod 41) (fun _ ↦ 1) := by
  have hprim : IsPrimitiveRoot (32 : ZMod 41) (2 ^ (3 - 1)) :=
    isPrimitiveRoot_of_pow_eq_one (by decide) (by decide) (by decide)
  have hτ : (27 : ZMod 41) ^ 2 = 32 := by decide
  have hinv27 : (27 : ZMod 41) * 38 = 1 := by decide
  have hcoeff_all : ∀ kf : Fin 4,
      26 * (32 : ZMod 41) ^ (3 * (kf : ℕ)) + 10 * (32 : ZMod 41) ^ (2 * (kf : ℕ)) +
        11 * (32 : ZMod 41) ^ (kf : ℕ) + 36 = (38 : ZMod 41) ^ (kf : ℕ) := by decide
  have h27_inv : (27 : ZMod 41)⁻¹ = 38 := inv_eq_of_mul_eq_one_right hinv27
  have hcard : #(quadraticResidues (ZMod 41)) = 20 :=
    card_quadraticResidues_zmod (by decide : 41 ≠ 2)
  refine eq_of_natDegree_lt_card_of_eval_eq_on (A := quadraticResidues (ZMod 41))
    (by rw [hcard, natDegree_example41TSPoly]; decide)
    (by rw [hcard]; exact (natDegree_tonelliShanksPoly_le (by decide) (by decide)
      (by decide : 41 - 1 = 2 ^ 3 * 5) 27 _).trans_lt (by decide)) fun a ha ↦ ?_
  rw [← biUnion_cosetSquares (p := 41) (by decide) (by decide) (by decide : 41 - 1 = 2 ^ 3 * 5)
      hprim,
    Finset.mem_biUnion] at ha
  obtain ⟨k, hk_mem, hak⟩ := ha
  let kf : Fin (2 ^ (3 - 1)) := ⟨k, Finset.mem_range.mp hk_mem⟩
  have hev_rhs := eval_tonelliShanksPoly_of_mem_cosetSquares (s := 3) (q := 5) hprim hτ
    (fun _ ↦ 1) kf hak
  rw [signCast_one, one_mul, minimalCosetPoly_def, eval_mul, eval_C, eval_pow, eval_X, h27_inv]
    at hev_rhs
  have ha5 : a ^ 5 = (32 : ZMod 41) ^ (kf : ℕ) := (mem_cosetSquares.mp hak).2
  rw [hev_rhs, example41TSPoly_def]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  calc 26 * a ^ 18 + 10 * a ^ 13 + 11 * a ^ 8 + 36 * a ^ 3
      = (26 * (a ^ 5) ^ 3 + 10 * (a ^ 5) ^ 2 + 11 * a ^ 5 + 36) * a ^ 3 := by ring
    _ = (26 * (32 : ZMod 41) ^ (3 * (kf : ℕ)) + 10 * (32 : ZMod 41) ^ (2 * (kf : ℕ)) +
          11 * (32 : ZMod 41) ^ (kf : ℕ) + 36) * a ^ 3 := by
        rw [ha5, ← pow_mul, ← pow_mul, mul_comm (kf : ℕ) 3, mul_comm (kf : ℕ) 2]
    _ = (38 : ZMod 41) ^ (kf : ℕ) * a ^ ((5 + 1) / 2) := by rw [hcoeff_all kf]

/-- Every Tonelli–Shanks polynomial for $p = 41$ has degree $18$, so `example41MinPoly` (of degree
$17$) has strictly smaller degree than every Tonelli–Shanks polynomial for $p = 41$. -/
theorem natDegree_eq_eighteen_of_mem_tonelliShanksPolys_41 {ζ τ : ZMod 41}
    (hζ : IsPrimitiveRoot ζ 4) (hτ : τ ^ 2 = ζ) {g : (ZMod 41)[X]}
    (hg : g ∈ tonelliShanksPolys 41 3 5 τ) :
    g.natDegree = 18 ∧ example41MinPoly.natDegree < g.natDegree := by
  obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hg
  obtain ⟨n, hn_lt, hdeg⟩ := exists_natDegree_tonelliShanksPoly_eq (by decide) (by decide)
    (by decide : 41 - 1 = 2 ^ 3 * 5) hζ hτ h
  have hlb := sub_one_le_three_mul_natDegree_of_one_mod_four (by decide) (by decide)
    (computesSquareRoots_tonelliShanksPoly (by decide) (by decide)
      (by decide : 41 - 1 = 2 ^ 3 * 5) hζ hτ h)
  have heq18 : (tonelliShanksPoly 3 5 τ h).natDegree = 18 := by omega
  exact ⟨heq18, by rw [natDegree_example41MinPoly, heq18]; decide⟩

end Papers.arxiv_2511_22881
