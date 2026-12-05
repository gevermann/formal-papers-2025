module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fletcher Gates, Scott Rodney, "Geometric
   Structure in Weighted Alpert Wavelets", arXiv:2503.21046, https://arxiv.org/abs/2503.21046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2503_21046.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Polynomial Preliminaries, Gröbner Bases, Hilbert Dimension, $A_Q$, and $I_Q$ (`arXiv:2503.21046`)

This module formalizes the polynomial and algebraic-geometric preliminaries from Section 2
("Preliminaries", `main.tex` lines 139–172) of Fletcher Gates and Scott Rodney,
*Geometric Structure in Weighted Alpert Wavelets* (`arXiv:2503.21046`):

- Multivariate real polynomials $\mathbb{R}[\mathbf{x}]$, zero loci $Z(S)$, and algebraic sets
  (`zeroLocus`, `IsAlgebraicSet`).
- Monomial orders $M$, graded monomial orders (`IsGradedMonomialOrder`), and leading monic
  monomials $LT(p)$, $LT(S)$ (`leadingMonomial`, `leadingMonomials`, `leadingExponents`).
- Bounded-degree monomial sets $F^n_k$ (Definition 3: `monomialExponents`, `monomialPolys`,
  `monomialFunctions`) and the combinatorial cardinality formula
  $\# F^n_k = \binom{n + k - 1}{n}$ (`card_monomialExponents`, `card_monomialPolys`).
- Gröbner bases and reduced Gröbner bases (Definition 4, via `TauCeti`'s
  `MonomialOrder.IsGroebnerBasis` and `MonomialOrder.IsReducedGroebnerBasis`).
- Hilbert dimension of an ideal $I \subseteq \mathbb{R}[\mathbf{x}]$ (Definition 5:
  `IsIndependentVarSet`, `hilbertDimension`) and its characterization via a Gröbner basis $G$
  (`isIndependentVarSet_iff_groebner`, `hilbertDimension_eq_of_isGroebnerBasis`).
- The minimal algebraic support $A_Q$ (Definition 6: `algSupport`) and the vanishing ideal $I_Q$
  (Definition 7: `vanishingIdeal`), together with the Noetherian characterization showing that
  $A_Q$ is itself an algebraic set with $\mu(Q \setminus A_Q) = 0$ and that $p \in I_Q$ if and only
  if $\mathbf{1}_Q p = 0$ in $L^2(\mu)$ (`isAlgebraicSet_algSupport`,
  `measure_diff_algSupport_eq_zero`, `mem_vanishingIdeal_iff_restrictToLp_eq_zero`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace MonomialOrder

namespace Papers.arxiv_2503_21046

/-! ## Polynomials, Zero Loci, and Algebraic Sets -/

/-- The zero locus $Z(S) = \{x \in \mathbb{R}^n : p(x) = 0 \text{ for all } p \in S\}$ of a set of
real multivariate polynomials (`main.tex` line 139). -/
def zeroLocus {n : ℕ} (S : Set (MvPolynomial (Fin n) ℝ)) : Set (Fin n → ℝ) :=
  {x | ∀ p ∈ S, MvPolynomial.eval x p = 0}

@[simp]
theorem mem_zeroLocus_iff {n : ℕ} {S : Set (MvPolynomial (Fin n) ℝ)} {x : Fin n → ℝ} :
    x ∈ zeroLocus S ↔ ∀ p ∈ S, MvPolynomial.eval x p = 0 := by
  rfl

theorem zeroLocus_anti {n : ℕ} {S T : Set (MvPolynomial (Fin n) ℝ)} (hST : S ⊆ T) :
    zeroLocus T ⊆ zeroLocus S :=
  fun _ hx p hp => hx p (hST hp)

theorem zeroLocus_span {n : ℕ} (S : Set (MvPolynomial (Fin n) ℝ)) :
    zeroLocus (Ideal.span S : Set (MvPolynomial (Fin n) ℝ)) = zeroLocus S := by
  apply Subset.antisymm
  · exact zeroLocus_anti Ideal.subset_span
  · intro x hx p hp
    induction hp using Submodule.span_induction with
    | mem q hq => exact hx q hq
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, MulZeroClass.mul_zero]

theorem zeroLocus_iUnion {n : ℕ} {ι : Sort*} (S : ι → Set (MvPolynomial (Fin n) ℝ)) :
    zeroLocus (⋃ i, S i) = ⋂ i, zeroLocus (S i) := by
  ext x
  simp only [mem_zeroLocus_iff, mem_iUnion, mem_iInter, forall_exists_index]
  exact ⟨fun h i p hp => h p i hp, fun h p i hp => h i p hp⟩

/-- An algebraic set $A \subseteq \mathbb{R}^n$ is the zero locus of some set of polynomials
$S \subseteq \mathbb{R}[\mathbf{x}]$ (`main.tex` line 140). -/
def IsAlgebraicSet {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℝ), A = zeroLocus S

theorem isAlgebraicSet_zeroLocus {n : ℕ} (S : Set (MvPolynomial (Fin n) ℝ)) :
    IsAlgebraicSet (zeroLocus S) :=
  ⟨S, rfl⟩

theorem continuous_eval_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

theorem memL2Loc_eval_mvPolynomial {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    (p : MvPolynomial (Fin n) ℝ) :
    MemL2Loc μ (fun x => MvPolynomial.eval x p) :=
  memL2Loc_of_continuous μ (continuous_eval_mvPolynomial p)

theorem isClosed_zeroLocus {n : ℕ} (S : Set (MvPolynomial (Fin n) ℝ)) :
    IsClosed (zeroLocus S) := by
  have heq : zeroLocus S = ⋂ p ∈ S, {x : Fin n → ℝ | MvPolynomial.eval x p = 0} := by
    ext x
    simp [mem_zeroLocus_iff]
  rw [heq]
  exact isClosed_biInter fun p _ => isClosed_eq (continuous_eval_mvPolynomial p) continuous_const

theorem IsAlgebraicSet.measurableSet {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgebraicSet A) :
    MeasurableSet A := by
  rcases hA with ⟨S, rfl⟩
  exact (isClosed_zeroLocus S).measurableSet

/-! ## Graded Monomial Orders and Leading Terms -/

/-- A monomial order $M$ on $\mathbb{R}[\mathbf{x}]$ is graded if it respects total degree:
$\deg(\alpha) < \deg(\beta) \implies \alpha \prec_M \beta$ (`main.tex` line 141). -/
def IsGradedMonomialOrder {n : ℕ} (M : MonomialOrder (Fin n)) : Prop :=
  ∀ α β : Fin n →₀ ℕ, α.degree < β.degree → α ≺[M] β

theorem IsGradedMonomialOrder.degree_le_of_le {n : ℕ} {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {α β : Fin n →₀ ℕ} (h : α ≼[M] β) :
    α.degree ≤ β.degree := by
  by_contra hlt
  exact not_lt_of_ge h (hM β α (lt_of_not_ge hlt))

theorem isGradedMonomialOrder_degLex (n : ℕ) :
    IsGradedMonomialOrder (MonomialOrder.degLex (σ := Fin n)) := by
  intro α β hlt
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  exact Or.inl (by simpa using hlt)

/-- The leading monic monomial $x^{\mathrm{deg}_M(p)}$ of a polynomial
$p \in \mathbb{R}[\mathbf{x}]$. -/
noncomputable def leadingMonomial {n : ℕ} (M : MonomialOrder (Fin n))
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.monomial (M.degree p) 1

/-- The set $LT(S)$ of leading monic monomials of nonzero polynomials in $S$
(`main.tex` line 142). -/
def leadingMonomials {n : ℕ} (M : MonomialOrder (Fin n))
    (S : Set (MvPolynomial (Fin n) ℝ)) : Set (MvPolynomial (Fin n) ℝ) :=
  {u | ∃ p ∈ S, p ≠ 0 ∧ u = leadingMonomial M p}

/-- The set of leading exponent multi-indices of nonzero polynomials in $S$. -/
def leadingExponents {n : ℕ} (M : MonomialOrder (Fin n))
    (S : Set (MvPolynomial (Fin n) ℝ)) : Set (Fin n →₀ ℕ) :=
  {α | ∃ p ∈ S, p ≠ 0 ∧ α = M.degree p}

@[simp]
theorem mem_leadingExponents_iff {n : ℕ} {M : MonomialOrder (Fin n)}
    {S : Set (MvPolynomial (Fin n) ℝ)} {α : Fin n →₀ ℕ} :
    α ∈ leadingExponents M S ↔ ∃ p ∈ S, p ≠ 0 ∧ α = M.degree p := by
  rfl

@[simp]
theorem mem_leadingMonomials_iff {n : ℕ} {M : MonomialOrder (Fin n)}
    {S : Set (MvPolynomial (Fin n) ℝ)} {u : MvPolynomial (Fin n) ℝ} :
    u ∈ leadingMonomials M S ↔ ∃ p ∈ S, p ≠ 0 ∧ u = leadingMonomial M p := by
  rfl

theorem leadingMonomial_mem_leadingMonomials_iff {n : ℕ} {M : MonomialOrder (Fin n)}
    {S : Set (MvPolynomial (Fin n) ℝ)} {α : Fin n →₀ ℕ} :
    MvPolynomial.monomial α (1 : ℝ) ∈ leadingMonomials M S ↔ α ∈ leadingExponents M S := by
  simp only [mem_leadingMonomials_iff, mem_leadingExponents_iff, leadingMonomial]
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact MvPolynomial.monomial_left_injective one_ne_zero |>.eq_iff

theorem leadingExponents_ideal_upward {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {β α : Fin n →₀ ℕ}
    (hβ : β ∈ leadingExponents M I) (hle : β ≤ α) :
    α ∈ leadingExponents M I := by
  rcases hβ with ⟨p, hpI, hp0, rfl⟩
  have hmon0 : (MvPolynomial.monomial (α - M.degree p) (1 : ℝ)) ≠ 0 := by simp
  refine ⟨MvPolynomial.monomial (α - M.degree p) 1 * p, I.mul_mem_left _ hpI,
    mul_ne_zero hmon0 hp0, ?_⟩
  rw [M.degree_mul hmon0 hp0, M.degree_monomial]
  simp [tsub_add_cancel_of_le hle]

/-! ## Bounded-Degree Monomials $F^n_k$ and Cardinality Formula $\binom{n + k - 1}{n}$ -/

/-- Definition 3 ($F^n_k$ as multi-indices, `main.tex` lines 143–145):
the finite set of all monomial exponent multi-indices in $n$ variables with total degree $< k$. -/
noncomputable def monomialExponents (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range k).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α => α.degree < k

@[simp]
theorem mem_monomialExponents {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monomialExponents n k ↔ α.degree < k := by
  simp only [monomialExponents, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_range, Function.Embedding.coeFn_mk, and_iff_right_iff_imp]
  intro hdeg
  refine ⟨α, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
  have hi : α i ≤ α.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact lt_of_le_of_lt hi hdeg

/-- Definition 3 ($F^n_k$ as monic polynomials in $\mathbb{R}[\mathbf{x}]$,
`main.tex` lines 143–145): the set of all monic monomials in $n$ variables of degree $< k$. -/
noncomputable def monomialPolys (n k : ℕ) : Finset (MvPolynomial (Fin n) ℝ) :=
  (monomialExponents n k).map
    ⟨fun α => MvPolynomial.monomial α (1 : ℝ), fun _ _ h =>
      MvPolynomial.monomial_left_injective one_ne_zero h⟩

@[simp]
theorem card_monomialPolys (n k : ℕ) :
    (monomialPolys n k).card = (monomialExponents n k).card :=
  Finset.card_map _

/-- Definition 3 ($F^n_k$ as polynomial functions on $\mathbb{R}^n$, `main.tex` lines 143–145). -/
def monomialFunctions (n k : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  {f | ∃ α ∈ monomialExponents n k,
    f = fun x => MvPolynomial.eval x (MvPolynomial.monomial α 1)}

@[simp]
theorem mem_monomialFunctions_iff {n k : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ monomialFunctions n k ↔
      ∃ α ∈ monomialExponents n k,
        f = fun x => MvPolynomial.eval x (MvPolynomial.monomial α 1) := by rfl

theorem finite_monomialFunctions (n k : ℕ) : (monomialFunctions n k).Finite := by
  have heq : monomialFunctions n k =
      (fun α : Fin n →₀ ℕ => fun x : Fin n → ℝ =>
        MvPolynomial.eval x (MvPolynomial.monomial α 1)) '' (monomialExponents n k : Set _) := by
    ext f
    simp only [monomialFunctions, mem_image, Finset.mem_coe]
    exact exists_congr fun α => and_congr_right fun _ => eq_comm
  rw [heq]
  exact (Finset.finite_toSet _).image _

theorem monomialFunctions_subset_l2Loc {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    (k : ℕ) : monomialFunctions n k ⊆ l2Loc μ := by
  rintro f ⟨α, _, rfl⟩
  rw [mem_l2Loc_iff]
  exact memL2Loc_eval_mvPolynomial μ (MvPolynomial.monomial α 1)

private theorem degree_eq_univ_sum {n : ℕ} (α : Fin n →₀ ℕ) :
    α.degree = ∑ i : Fin n, α i := by
  rw [Finsupp.degree_eq_sum]

/-- Combinatorial stars-and-bars identity (`main.tex` line 147):
$\# F^n_k = \binom{n + k - 1}{n}$ for all $k \ge 1$. -/
theorem card_monomialExponents (n k : ℕ) :
    (monomialExponents n k).card =
      if k = 0 then 0 else Nat.choose (n + k - 1) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp [monomialExponents]
    | succ k =>
      have huniq : monomialExponents 0 (k + 1) = {0} := by
        ext α
        simp [Subsingleton.elim α 0]
      simp [huniq]
  | succ n ih =>
    cases k with
    | zero =>
      simp [monomialExponents]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hbij : (monomialExponents (n + 1) (k + 1)).card =
          ∑ j ∈ Finset.range (k + 1), (monomialExponents n (k + 1 - j)).card := by
        have hpart : (monomialExponents (n + 1) (k + 1)).card =
            ((Finset.range (k + 1)).sigma fun j =>
              monomialExponents n (k + 1 - j)).card := by
          refine Finset.card_bij
            (fun α _ => ⟨α 0, α.comapDomain Fin.succ (Fin.succ_injective n).injOn⟩)
            (fun α hα => ?_) (fun α₁ _ α₂ _ h => ?_) (fun ⟨j, β⟩ hβ => ?_)
          · rw [mem_monomialExponents] at hα
            have hsum : α.degree = α 0 +
                (α.comapDomain Fin.succ (Fin.succ_injective n).injOn).degree := by
              rw [degree_eq_univ_sum, degree_eq_univ_sum, Fin.sum_univ_succ]
              rfl
            rw [Finset.mem_sigma, Finset.mem_range, mem_monomialExponents]
            dsimp only
            omega
          · simp only [Sigma.mk.inj_iff] at h
            rcases h with ⟨h0, hrest⟩
            have hrest' : α₁.comapDomain Fin.succ (Fin.succ_injective n).injOn =
                α₂.comapDomain Fin.succ (Fin.succ_injective n).injOn := eq_of_heq hrest
            ext i
            refine Fin.cases h0 (fun j => ?_) i
            simpa using DFunLike.congr_fun hrest' j
          · rw [Finset.mem_sigma, Finset.mem_range, mem_monomialExponents] at hβ
            dsimp only at hβ
            let f : Fin (n + 1) → ℕ := Fin.cases j (fun i => β i)
            let α : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm f
            have hα0 : α 0 = j := by simp [α, f]
            have hαs : α.comapDomain Fin.succ (Fin.succ_injective n).injOn = β := by
              ext i
              simp [α, f]
            have hdeg : α.degree = j + β.degree := by
              rw [degree_eq_univ_sum, degree_eq_univ_sum, Fin.sum_univ_succ, hα0]
              congr 1
            refine ⟨α, ?_, ?_⟩
            · rw [mem_monomialExponents]
              omega
            · ext
              · exact hα0
              · exact heq_of_eq hαs
        rw [hpart, Finset.card_sigma]
      rw [hbij]
      have h_ih : ∑ j ∈ Finset.range (k + 1), (monomialExponents n (k + 1 - j)).card =
          ∑ m ∈ Finset.range (k + 1), Nat.choose (m + n) n := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hsub : k + 1 - (k + 1 - 1 - m) = m + 1 := by omega
        rw [hsub, ih (m + 1)]
        simp [Nat.add_comm]
      rw [h_ih, Nat.sum_range_add_choose]
      congr 1
      omega

theorem card_monomialExponents_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (monomialExponents n k).card = Nat.choose (n + k - 1) n := by
  rw [card_monomialExponents]
  simp [show k ≠ 0 by omega]

/-! ## Hilbert Dimension and Gröbner Basis Characterization -/

/-- A subset of variables $S \subseteq \{1,\dots,n\}$ is independent with respect to $(M, I)$ if
no leading monomial of a nonzero polynomial in $I$ can be expressed entirely using variables in $S$
(`main.tex` lines 155–157). -/
def IsIndependentVarSet {n : ℕ} (M : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℝ)) (S : Finset (Fin n)) : Prop :=
  ∀ p ∈ I, p ≠ 0 → ¬(M.degree p).support ⊆ S

/-- Definition 5 (Hilbert Dimension, `main.tex` lines 155–157):
The Hilbert dimension of an ideal $I \subseteq \mathbb{R}[\mathbf{x}]$ with respect to a monomial
order $M$ is the maximal size of a subset $S$ of variables such that no leading monomial in $I$
can be expressed entirely using variables in $S$. -/
noncomputable def hilbertDimension {n : ℕ} (M : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℝ)) : ℕ :=
  by
    classical
    exact ((Finset.univ : Finset (Finset (Fin n))).filter (IsIndependentVarSet M I)).sup
      Finset.card

theorem card_le_hilbertDimension_of_isIndependentVarSet {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {S : Finset (Fin n)}
    (hS : IsIndependentVarSet M I S) :
    S.card ≤ hilbertDimension M I := by
  classical
  unfold hilbertDimension
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

theorem hilbertDimension_le_of_forall {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {d : ℕ}
    (h : ∀ S : Finset (Fin n), IsIndependentVarSet M I S → S.card ≤ d) :
    hilbertDimension M I ≤ d := by
  classical
  unfold hilbertDimension
  exact Finset.sup_le fun S hS => h S (Finset.mem_filter.mp hS).2

theorem not_isIndependentVarSet_of_hilbertDimension_lt {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {S : Finset (Fin n)}
    (hcard : hilbertDimension M I < S.card) :
    ¬IsIndependentVarSet M I S := by
  intro hS
  exact not_le_of_gt hcard (card_le_hilbertDimension_of_isIndependentVarSet hS)

/-- Computing Hilbert dimension via a Gröbner basis (`main.tex` lines 159–160):
Given an ideal $I$ with Gröbner basis $G$, a set of variables $S$ is independent for $I$ if and
only if no leading term in $LT(G)$ is supported in $S$. -/
theorem isIndependentVarSet_iff_groebner {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsGroebnerBasis G I) (S : Finset (Fin n)) :
    IsIndependentVarSet M I S ↔ ∀ g ∈ G, g ≠ 0 → ¬(M.degree g).support ⊆ S := by
  constructor
  · intro hI g hgG hg0
    exact hI g (hG.subset hgG) hg0
  · intro hGS p hpI hp0 hsupp
    rcases hG.exists_degree_le_degree hpI hp0 with ⟨g, hgG, hg0, hdeg⟩
    apply hGS g hgG hg0
    intro i hi
    apply hsupp
    rw [Finsupp.mem_support_iff] at hi ⊢
    exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (hdeg i))

/-- The Gröbner basis formula for Hilbert dimension (`main.tex` lines 159–160). -/
noncomputable def groebnerHilbertDimension {n : ℕ} (M : MonomialOrder (Fin n))
    (G : Set (MvPolynomial (Fin n) ℝ)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => ∀ g ∈ G, g ≠ 0 → ¬(M.degree g).support ⊆ S)).sup Finset.card

theorem hilbertDimension_eq_of_isGroebnerBasis {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsGroebnerBasis G I) :
    hilbertDimension M I = groebnerHilbertDimension M G := by
  classical
  unfold hilbertDimension groebnerHilbertDimension
  congr 1
  ext S
  simp [isIndependentVarSet_iff_groebner hG]

/-! ## Minimal Algebraic Support $A_Q$, Vanishing Ideal $I_Q$, and Noetherian Characterization -/

/-- Definition 6 ($A_Q$, `main.tex` lines 163–165):
The intersection of all algebraic sets $A \subseteq \mathbb{R}^n$ such that
$\mu(Q \setminus A) = 0$. -/
def algSupport {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋂₀ {A : Set (Fin n → ℝ) | IsAlgebraicSet A ∧ μ (Q \ A) = 0}

/-- Definition 7 ($I_Q$, `main.tex` lines 167–169):
The ideal of all polynomials in $\mathbb{R}[\mathbf{x}]$ which vanish on $A_Q$. -/
noncomputable def vanishingIdeal {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) :
    Ideal (MvPolynomial (Fin n) ℝ) where
  carrier := {p : MvPolynomial (Fin n) ℝ | ∀ x ∈ algSupport μ Q, MvPolynomial.eval x p = 0}
  add_mem' {p q} hp hq x hx := by
    rw [map_add, hp x hx, hq x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' r {p} hp x hx := by
    rw [smul_eq_mul, map_mul, hp x hx, MulZeroClass.mul_zero]

@[simp]
theorem mem_vanishingIdeal_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ vanishingIdeal μ Q ↔ ∀ x ∈ algSupport μ Q, MvPolynomial.eval x p = 0 := by
  rfl

/-- By Hilbert's Basis Theorem (`MvPolynomial.isNoetherianRing_fin`), any family of algebraic sets
has a finite subfamily with the same intersection. -/
theorem isAlgebraicSet_sInter {n : ℕ} (𝒜 : Set (Set (Fin n → ℝ)))
    (h𝒜 : ∀ A ∈ 𝒜, IsAlgebraicSet A) :
    IsAlgebraicSet (⋂₀ 𝒜) ∧ ∃ ℱ : Finset (Set (Fin n → ℝ)), ↑ℱ ⊆ 𝒜 ∧ ⋂₀ 𝒜 = ⋂ A ∈ ℱ, A := by
  classical
  choose S hS using fun A (hA : A ∈ 𝒜) => h𝒜 A hA
  let U : Set (MvPolynomial (Fin n) ℝ) := ⋃ (A : Set (Fin n → ℝ)) (hA : A ∈ 𝒜), S A hA
  have hInter : ⋂₀ 𝒜 = zeroLocus U := by
    ext x
    simp only [mem_sInter, mem_zeroLocus_iff, U, mem_iUnion, forall_exists_index]
    constructor
    · intro hx p A hA hpS
      have hxA := hx A hA
      rw [hS A hA, mem_zeroLocus_iff] at hxA
      exact hxA p hpS
    · intro hx A hA
      rw [hS A hA, mem_zeroLocus_iff]
      intro p hpS
      exact hx p A hA hpS
  refine ⟨⟨U, hInter⟩, ?_⟩
  have hfg : (Ideal.span U).FG := IsNoetherian.noetherian (Ideal.span U)
  rcases (Submodule.fg_span_iff_fg_span_finset_subset U).mp hfg with ⟨s, hsU, hspan⟩
  have hchoose : ∀ p ∈ s, ∃ A, ∃ hA : A ∈ 𝒜, p ∈ S A hA := by
    intro p hp
    have hpU := hsU hp
    simpa [U] using hpU
  choose f hf𝒜 hfS using hchoose
  let ℱ : Finset (Set (Fin n → ℝ)) := s.attach.image fun p => f p.1 p.2
  refine ⟨ℱ, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
    exact hf𝒜 p.1 p.2
  · apply Subset.antisymm
    · intro x hx
      rw [mem_iInter₂]
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
      exact hx (f p.1 p.2) (hf𝒜 p.1 p.2)
    · intro x hx
      have hspan' : Ideal.span U = Ideal.span (s : Set (MvPolynomial (Fin n) ℝ)) := hspan
      rw [hInter, ← zeroLocus_span U, hspan', zeroLocus_span, mem_zeroLocus_iff]
      intro p hp
      have hmem : f p hp ∈ ℱ := Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨p, hp⟩)
      have hxA : x ∈ f p hp := (mem_iInter₂.mp hx) (f p hp) hmem
      rw [hS (f p hp) (hf𝒜 p hp), mem_zeroLocus_iff] at hxA
      exact hxA p (hfS p hp)

theorem isAlgebraicSet_algSupport {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) :
    IsAlgebraicSet (algSupport μ Q) :=
  (isAlgebraicSet_sInter {A : Set (Fin n → ℝ) | IsAlgebraicSet A ∧ μ (Q \ A) = 0}
    fun _ hA => hA.1).1

theorem measure_diff_algSupport_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) :
    μ (Q \ algSupport μ Q) = 0 := by
  rcases (isAlgebraicSet_sInter {A : Set (Fin n → ℝ) | IsAlgebraicSet A ∧ μ (Q \ A) = 0}
    fun _ hA => hA.1).2 with ⟨ℱ, hℱ, hEq⟩
  unfold algSupport
  rw [hEq]
  have hdiff : Q \ (⋂ A ∈ ℱ, A) = ⋃ A ∈ ℱ, (Q \ A) := by
    ext x
    simp [not_forall]
  rw [hdiff]
  exact (measure_biUnion_null_iff ℱ.countable_toSet).mpr fun A hA => (hℱ hA).2

theorem algSupport_eq_zeroLocus_vanishingIdeal {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) :
    algSupport μ Q = zeroLocus (vanishingIdeal μ Q : Set (MvPolynomial (Fin n) ℝ)) := by
  apply Subset.antisymm
  · intro x hx p hp
    exact hp x hx
  · rcases isAlgebraicSet_algSupport μ Q with ⟨S, hS⟩
    have hS_sub : S ⊆ (vanishingIdeal μ Q : Set (MvPolynomial (Fin n) ℝ)) := by
      intro p hp x hx
      rw [hS] at hx
      exact hx p hp
    calc
      zeroLocus (vanishingIdeal μ Q : Set (MvPolynomial (Fin n) ℝ)) ⊆ zeroLocus S :=
        zeroLocus_anti hS_sub
      _ = algSupport μ Q := hS.symm

/-- Fundamental bridge between the algebraic vanishing ideal $I_Q$ and $L^2_Q(\mu)$
(`main.tex` lines 171, 262, 270): a polynomial $p \in \mathbb{R}[\mathbf{x}]$ belongs to $I_Q$
if and only if its restriction $\mathbf{1}_Q p$ vanishes $\mu$-almost everywhere on $Q$
(equivalently, $\mathbf{1}_Q p = 0$ in $L^2(\mu)$). -/
theorem mem_vanishingIdeal_iff_ae_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    p ∈ vanishingIdeal μ Q ↔ ∀ᵐ x ∂μ, x ∈ Q → MvPolynomial.eval x p = 0 := by
  constructor
  · intro hp
    have hnull : μ (Q \ algSupport μ Q) = 0 := measure_diff_algSupport_eq_zero μ Q
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    have hx' : x ∈ Q ∧ MvPolynomial.eval x p ≠ 0 := by simpa [not_imp] using hx
    exact ⟨hx'.1, fun hxA => hx'.2 (hp x hxA)⟩
  · intro hae
    let A : Set (Fin n → ℝ) := zeroLocus {p}
    have hA_alg : IsAlgebraicSet A := isAlgebraicSet_zeroLocus {p}
    have hA_null : μ (Q \ A) = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun x hx => ?_) hae
      intro himp
      exact hx.2 (by simpa [A, zeroLocus] using himp hx.1)
    intro x hx
    have hxA : x ∈ A := mem_sInter.mp hx A ⟨hA_alg, hA_null⟩
    simpa [A, zeroLocus] using hxA

theorem mem_vanishingIdeal_iff_restrictToLp_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    (p : MvPolynomial (Fin n) ℝ) :
    p ∈ vanishingIdeal μ Q ↔
      restrictToLp μ Q (fun x => MvPolynomial.eval x p) = 0 := by
  rw [mem_vanishingIdeal_iff_ae_eq_zero]
  have hLp : MemLp (Q.indicator fun x => MvPolynomial.eval x p) 2 μ :=
    (memL2Loc_eval_mvPolynomial μ p).memLp_indicator_cube hQ
  rw [restrictToLp_of_memLp hLp, Lp.ext_iff]
  constructor
  · intro hae
    filter_upwards [hLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ, hae] with x hx1 hx2 hxp
    rw [hx1, hx2, Pi.zero_apply, Set.indicator_apply_eq_zero]
    exact hxp
  · intro hae
    filter_upwards [hLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ, hae] with x hx1 hx2 hxeq hxQ
    have h0 : Q.indicator (fun y => MvPolynomial.eval y p) x = 0 := by
      rw [← hx1, hxeq, hx2, Pi.zero_apply]
    simpa [hxQ] using h0

end Papers.arxiv_2503_21046

