module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.KostkaMatrix
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import Papers.arxiv_2510_16278.ColumnRowPolytopes
public import Papers.arxiv_2510_16278.Cones
public import Papers.arxiv_2510_16278.Defs
public import Papers.arxiv_2510_16278.RobinsonTaulbee

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Young.Kostka

/-!
# Column-Row Polytope Bounds, Extremal Components, and Regev's Inequality

Formalization of the remaining results of Section 5 (`\label{teor:kron-alternante}` through
`\label{ecua:desigualdades-p-q-r}`) of *On the computation of Kronecker coefficients I:
column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms.

## Main declarations

* `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope`:
  alternating sum expressing $g(\lambda, \mu, \nu)$ via inverse Kostka numbers and integer-point
  counts `# CR(lam, mu; gamma)`.
* `intPointCount_crPolytope_comp_perm`: permutation invariance of
  `# CR(lam, mu; tau)` in the level-marginal composition `tau`.
* `spechtKroneckerCoeff_le_intPointCount_crPolytope`,
  `intPointCount_crPolytope_le_intPointCount_transportPolytope`,
  `spechtKroneckerCoeff_le_cr_le_transport`: geometric upper bounds
  `g(lam, mu, nu) ≤ # CR(lam, mu; nu) ≤ # T(lam, mu, nu)`.
* `intPointCount_crPolytope_le_of_dominates`: dominance monotonicity of
  `# CR(lam, mu; gamma)`.
* `spechtKroneckerCoeff_eq_intPointCount_crPolytope_of_maximal`,
  `spechtKroneckerCoeff_eq_intPointCount_crPolytope_conjugate_of_minimal`:
  exact polytope formulas for dominance-maximal and dominance-minimal tensor product components.
* `parts_card_le_mul_of_spechtKroneckerCoeff_pos`: Regev's length bound
  `q ≤ p * r` when `0 < g(lam, mu, nu)`, together with symmetric coordinate variants.
* `spechtKroneckerCoeff_of_parts_card_le_one`,
  `exists_ordered_triple_of_spechtKroneckerCoeff_pos`: trivial `r ≤ 1`
  evaluation and without-loss-of-generality ordering `2 ≤ r ≤ p ≤ q ≤ p * r`.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{teor:kron-alternante}` & `\label{ecua:kron-alternante}`:
  `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope`.
* `\label{obse:teor-kron-alternante}`: `intPointCount_crPolytope_comp_perm`,
  `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope_perm`.
* `\label{coro:kronecker bounds}` & `\label{ecua:kron menor o igual que liri}`:
  `spechtKroneckerCoeff_le_lrMultitableauCount`,
  `spechtKroneckerCoeff_le_intPointCount_crPolytope`,
  `intPointCount_crPolytope_le_intPointCount_transportPolytope`,
  `spechtKroneckerCoeff_le_cr_le_transport`.
* Dominance monotonicity corollary: `intPointCount_crPolytope_le_of_dominates`.
* Extremal components corollary:
  `spechtKroneckerCoeff_eq_intPointCount_crPolytope_of_maximal`,
  `spechtKroneckerCoeff_eq_intPointCount_crPolytope_conjugate_of_minimal`.
* `\label{coro:regev}`: `parts_card_le_mul_of_spechtKroneckerCoeff_pos`,
  `parts_card_fst_le_mul_of_spechtKroneckerCoeff_pos`,
  `parts_card_thd_le_mul_of_spechtKroneckerCoeff_pos`.
* `\label{ecua:desigualdades-p-q-r}` & surrounding observation:
  `spechtKroneckerCoeff_of_parts_card_le_one`, `spechtKroneckerCoeff_of_parts_card_eq_one`,
  `spechtKroneckerCoeff_zero`, `exists_ordered_triple_of_spechtKroneckerCoeff_pos`,
  `matrixRowVanish_matRow_of_matrixColVanish_matCol`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_16278

/-! ### Alternating polytope formula and permutation invariance -/

section AlternatingFormula

/-- **Alternating column-row polytope formula**: for partitions $\lambda, \mu, \nu \vdash n$,
$$g(\lambda, \mu, \nu) = \sum_{\gamma \unrhd \nu} K_{\gamma \nu}^{(-1)} \,
\# \mathrm{CR}(\lambda, \mu; \gamma).$$ -/
theorem spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope {n : ℕ}
    (lam mu nu : n.Partition) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) =
      ∑ γ ∈ Finset.univ.filter (fun γ : n.Partition ↦ γ.Dominates nu),
        Nat.Partition.invKostkaMatrix n γ nu *
          (intPointCount (crPolytope lam mu (partVec γ)) : ℤ) := by
  rw [spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_lrMultitableauCount]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [lrMultitableauCount_eq_intPointCount_crPolytope]

/-- **Coordinate permutation invariance**: permuting the
level-marginal composition $\tau$ preserves the integer-point count $\# \mathrm{CR}(\lambda, \mu;
\tau)$. -/
theorem intPointCount_crPolytope_comp_perm {n r : ℕ} (lam mu : n.Partition)
    (tau : Fin r → ℕ) (e : Equiv.Perm (Fin r)) :
    intPointCount (crPolytope lam mu (tau ∘ e)) = intPointCount (crPolytope lam mu tau) := by
  rw [← lrMultitableauCount_eq_intPointCount_crPolytope,
    ← lrMultitableauCount_eq_intPointCount_crPolytope]
  exact lrMultitableauCount_comp_perm lam mu tau e

/-- Alternating column-row polytope formula with each $\gamma \unrhd \nu$ replaced by any
coordinate permutation $\gamma \circ \pi_\gamma$. -/
theorem spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope_perm {n : ℕ}
    (lam mu nu : n.Partition) (perm : ∀ γ : n.Partition, Equiv.Perm (Fin γ.parts.card)) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) =
      ∑ γ ∈ Finset.univ.filter (fun γ : n.Partition ↦ γ.Dominates nu),
        Nat.Partition.invKostkaMatrix n γ nu *
          (intPointCount (crPolytope lam mu (partVec γ ∘ perm γ)) : ℤ) := by
  rw [spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [intPointCount_crPolytope_comp_perm]

end AlternatingFormula

/-! ### Geometric upper bounds and dominance monotonicity -/

section BoundsAndDominance

/-- Intermediate upper bound:
$g(\lambda, \mu, \nu) \le \mathrm{lr}(\lambda, \mu; \nu)$. -/
theorem spechtKroneckerCoeff_le_lrMultitableauCount {n : ℕ} (lam mu nu : n.Partition) :
    TauCeti.spechtKroneckerCoeff lam mu nu ≤ lrMultitableauCount lam mu (partVec nu) := by
  rw [lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber lam mu (partVec nu)
      (isWeakComp_iff.mpr (sum_partVec nu)),
    compPartition_partVec]
  simpa [TauCeti.kostkaNumber_self nu] using
    (Finset.single_le_sum
      (f := fun α : n.Partition ↦
        TauCeti.spechtKroneckerCoeff lam mu α * TauCeti.kostkaNumber α nu)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ nu))

/-- Column-row polytope upper bound:
$g(\lambda, \mu, \nu) \le \# \mathrm{CR}(\lambda, \mu; \nu)$. -/
theorem spechtKroneckerCoeff_le_intPointCount_crPolytope {n : ℕ} (lam mu nu : n.Partition) :
    TauCeti.spechtKroneckerCoeff lam mu nu ≤ intPointCount (crPolytope lam mu (partVec nu)) :=
  (spechtKroneckerCoeff_le_lrMultitableauCount lam mu nu).trans_eq
    (lrMultitableauCount_eq_intPointCount_crPolytope lam mu (partVec nu))

/-- Transportation polytope upper bound:
$\# \mathrm{CR}(\lambda, \mu; \tau) \le \# \mathrm{T}(\lambda, \mu, \tau)$ for every
$\tau : \mathrm{Fin}\, r \to \mathbb{N}$. -/
theorem intPointCount_crPolytope_le_intPointCount_transportPolytope {n r : ℕ}
    (lam mu : n.Partition) (tau : Fin r → ℕ) :
    intPointCount (crPolytope lam mu tau) ≤ intPointCount (transportPolytope lam mu tau) := by
  rw [intPointCount_def, intPointCount_def]
  exact Nat.card_le_card_of_injective
    (fun X ↦ ⟨X.1, crPolytope_subset_transportPolytope lam mu tau X.2.1, X.2.2⟩)
    (fun _ _ h ↦ by injection h with h'; exact Subtype.ext h')

/-- Combined geometric upper bounds:
$g(\lambda, \mu, \nu) \le \# \mathrm{CR}(\lambda, \mu; \nu) \le \# \mathrm{T}(\lambda, \mu,
\nu)$. -/
theorem spechtKroneckerCoeff_le_cr_le_transport {n : ℕ} (lam mu nu : n.Partition) :
    TauCeti.spechtKroneckerCoeff lam mu nu ≤ intPointCount (crPolytope lam mu (partVec nu)) ∧
      intPointCount (crPolytope lam mu (partVec nu)) ≤
        intPointCount (transportPolytope lam mu (partVec nu)) :=
  ⟨spechtKroneckerCoeff_le_intPointCount_crPolytope lam mu nu,
    intPointCount_crPolytope_le_intPointCount_transportPolytope lam mu (partVec nu)⟩

/-- Dominance monotonicity of integer-point counts: if $\gamma \unrhd \nu$, then
$\# \mathrm{CR}(\lambda, \mu; \gamma) \le \# \mathrm{CR}(\lambda, \mu; \nu)$. -/
theorem intPointCount_crPolytope_le_of_dominates {n : ℕ} (lam mu : n.Partition)
    {gamma nu : n.Partition} (hdom : gamma.Dominates nu) :
    intPointCount (crPolytope lam mu (partVec gamma)) ≤
      intPointCount (crPolytope lam mu (partVec nu)) := by
  rw [← lrMultitableauCount_eq_intPointCount_crPolytope,
    ← lrMultitableauCount_eq_intPointCount_crPolytope,
    lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber lam mu (partVec gamma)
      (isWeakComp_iff.mpr (sum_partVec gamma)),
    lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber lam mu (partVec nu)
      (isWeakComp_iff.mpr (sum_partVec nu)),
    compPartition_partVec, compPartition_partVec]
  exact Finset.sum_le_sum fun α _ ↦
    Nat.mul_le_mul_left _ (Nat.Partition.kostkaNumber_le_of_dominates α hdom)

end BoundsAndDominance

/-! ### Extremal components in dominance order -/

section ExtremalComponents

/-- **Dominance-maximal components**: if no partition $\gamma \unrhd \nu$ with $\gamma \ne \nu$
has nonzero Kronecker multiplicity in $\chi^\lambda \otimes \chi^\mu$, then
$g(\lambda, \mu, \nu) = \# \mathrm{CR}(\lambda, \mu; \nu)$. -/
theorem spechtKroneckerCoeff_eq_intPointCount_crPolytope_of_maximal {n : ℕ}
    (lam mu nu : n.Partition)
    (hmax : ∀ γ : n.Partition, γ.Dominates nu → γ ≠ nu →
      TauCeti.spechtKroneckerCoeff lam mu γ = 0) :
    TauCeti.spechtKroneckerCoeff lam mu nu = intPointCount (crPolytope lam mu (partVec nu)) := by
  rw [← lrMultitableauCount_eq_intPointCount_crPolytope,
    lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber lam mu (partVec nu)
      (isWeakComp_iff.mpr (sum_partVec nu)),
    compPartition_partVec]
  symm
  rw [Finset.sum_eq_single nu]
  · rw [TauCeti.kostkaNumber_self nu, mul_one]
  · intro γ _ hne
    by_cases hdom : γ.Dominates nu
    · rw [hmax γ hdom hne, zero_mul]
    · rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hdom, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ nu) hmem

/-- **Dominance-minimal components**: if no partition $\alpha \unlhd \nu$ with $\alpha \ne \nu$
has nonzero Kronecker multiplicity in $\chi^\lambda \otimes \chi^\mu$, then
$g(\lambda, \mu, \nu) = g(\lambda', \mu, \nu') = \# \mathrm{CR}(\lambda', \mu; \nu')$. -/
theorem spechtKroneckerCoeff_eq_intPointCount_crPolytope_conjugate_of_minimal {n : ℕ}
    (lam mu nu : n.Partition)
    (hmin : ∀ α : n.Partition, nu.Dominates α → α ≠ nu →
      TauCeti.spechtKroneckerCoeff lam mu α = 0) :
    TauCeti.spechtKroneckerCoeff lam mu nu =
        TauCeti.spechtKroneckerCoeff lam.conjugate mu nu.conjugate ∧
      TauCeti.spechtKroneckerCoeff lam.conjugate mu nu.conjugate =
        intPointCount (crPolytope lam.conjugate mu (partVec nu.conjugate)) := by
  refine ⟨(TauCeti.spechtKroneckerCoeff_conjugate_left_right lam mu nu).symm, ?_⟩
  refine spechtKroneckerCoeff_eq_intPointCount_crPolytope_of_maximal
    lam.conjugate mu nu.conjugate fun γ hdom hne ↦ ?_
  have hdom' : nu.Dominates γ.conjugate := by
    rw [← Nat.Partition.conjugate_dominates_conjugate_iff, Nat.Partition.conjugate_conjugate]
    exact hdom
  have hne' : γ.conjugate ≠ nu := fun heq ↦ hne <| by
    rw [← Nat.Partition.conjugate_conjugate γ, heq]
  rw [← Nat.Partition.conjugate_conjugate γ,
    TauCeti.spechtKroneckerCoeff_conjugate_left_right]
  exact hmin γ.conjugate hdom' hne'

end ExtremalComponents

/-! ### Regev's inequality and parameter ordering -/

section RegevAndOrdering

/-- **Regev's inequality**: if $g(\lambda, \mu, \nu) > 0$, then
$q \le p r$, where $p, q, r$ are the numbers of parts of $\lambda, \mu, \nu$. -/
theorem parts_card_le_mul_of_spechtKroneckerCoeff_pos {n : ℕ} {lam mu nu : n.Partition}
    (hpos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu) :
    mu.parts.card ≤ lam.parts.card * nu.parts.card := by
  have hcnt : 0 < intPointCount (crPolytope lam mu (partVec nu)) :=
    lt_of_lt_of_le hpos (spechtKroneckerCoeff_le_intPointCount_crPolytope lam mu nu)
  have hne : Nonempty {X : Tensor3 lam.parts.card mu.parts.card nu.parts.card ℝ //
      X ∈ crPolytope lam mu (partVec nu) ∧ IsIntTensor X} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [intPointCount_def, Nat.card_of_isEmpty] at hcnt
    exact Nat.lt_irrefl 0 hcnt
  obtain ⟨X, hX, _⟩ := hne
  by_contra hlt
  rw [not_le] at hlt
  rcases mem_crPolytope_iff.mp hX with ⟨hT, hC⟩
  let j₀ : Fin mu.parts.card :=
    ⟨mu.parts.card - 1, Nat.sub_lt (Nat.zero_lt_of_lt hlt) zero_lt_one⟩
  have hzero : ∀ (k : Fin nu.parts.card) (i : Fin lam.parts.card), X k i j₀ = 0 :=
    fun k i ↦ last_col_eq_zero_of_mul_lt hC hlt k i
  have hcol0 : colMarginal X j₀ = 0 := by
    rw [colMarginal_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ hzero k i
  have hmarg : colMarginal X j₀ = (partVec mu j₀ : ℝ) :=
    congrFun (mem_marginalAffineSpace_iff.mp (mem_transportPolytope_iff.mp hT).1).2.1 j₀
  have hpart0 : partVec mu j₀ = 0 := by
    exact_mod_cast (hmarg.symm.trans hcol0)
  exact (partVec_pos mu j₀).ne' hpart0

/-- Symmetric first-coordinate form of Regev's inequality:
if $g(\lambda, \mu, \nu) > 0$, then $p \le q r$. -/
theorem parts_card_fst_le_mul_of_spechtKroneckerCoeff_pos {n : ℕ} {lam mu nu : n.Partition}
    (hpos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu) :
    lam.parts.card ≤ mu.parts.card * nu.parts.card := by
  rw [TauCeti.spechtKroneckerCoeff_comm_left] at hpos
  exact parts_card_le_mul_of_spechtKroneckerCoeff_pos hpos

/-- Symmetric third-coordinate form of Regev's inequality:
if $g(\lambda, \mu, \nu) > 0$, then $r \le p q$. -/
theorem parts_card_thd_le_mul_of_spechtKroneckerCoeff_pos {n : ℕ} {lam mu nu : n.Partition}
    (hpos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu) :
    nu.parts.card ≤ lam.parts.card * mu.parts.card := by
  rw [TauCeti.spechtKroneckerCoeff_comm_right] at hpos
  exact parts_card_le_mul_of_spechtKroneckerCoeff_pos hpos

/-- Any partition $\nu \vdash n$ with at most one part is the indiscrete partition $(n)$ (or empty
partition when $n = 0$). -/
theorem eq_indiscrete_of_parts_card_le_one {n : ℕ} {nu : n.Partition}
    (h : nu.parts.card ≤ 1) : nu = Nat.Partition.indiscrete n := by
  by_cases hn : n = 0
  · subst hn
    exact Nat.Partition.ext (Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
      have hpos := nu.parts_pos ha
      have hle := Multiset.le_sum_of_mem ha
      rw [nu.parts_sum] at hle
      omega)
  · have hpos : 0 < nu.parts.card := Nat.pos_of_ne_zero fun hz ↦ hn <| by
      have hnil := Multiset.card_eq_zero.mp hz
      simpa [hnil] using nu.parts_sum.symm
    have hcard1 : nu.parts.card = 1 := le_antisymm h hpos
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard1
    have han : a = n := by simpa [ha] using nu.parts_sum
    exact Nat.Partition.ext (by rw [ha, han, Nat.Partition.indiscrete_parts hn])

/-- Trivial evaluation when $r \le 1$ (including $r = 1$ and $n = 0$):
$g(\lambda, \mu, \nu) = \delta_{\lambda, \mu}$. -/
theorem spechtKroneckerCoeff_of_parts_card_le_one {n : ℕ} (lam mu : n.Partition)
    {nu : n.Partition} (h : nu.parts.card ≤ 1) :
    TauCeti.spechtKroneckerCoeff lam mu nu = if lam = mu then 1 else 0 := by
  rw [eq_indiscrete_of_parts_card_le_one h, TauCeti.spechtKroneckerCoeff_swap_outer,
    TauCeti.spechtKroneckerCoeff_indiscrete_left]
  by_cases heq : lam = mu <;> simp [heq, eq_comm]

/-- Trivial evaluation when $r = 1$: $g(\lambda, \mu, \nu) = \delta_{\lambda, \mu}$. -/
theorem spechtKroneckerCoeff_of_parts_card_eq_one {n : ℕ} (lam mu : n.Partition)
    {nu : n.Partition} (h : nu.parts.card = 1) :
    TauCeti.spechtKroneckerCoeff lam mu nu = if lam = mu then 1 else 0 :=
  spechtKroneckerCoeff_of_parts_card_le_one lam mu h.le

/-- At $n = 0$, every Specht Kronecker coefficient equals $1$. -/
theorem spechtKroneckerCoeff_zero (lam mu nu : (0 : ℕ).Partition) :
    TauCeti.spechtKroneckerCoeff lam mu nu = 1 := by
  have hle (p : (0 : ℕ).Partition) : p.parts.card ≤ 1 := by
    have hp : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
      have hpos := p.parts_pos ha
      have hsum := Multiset.le_sum_of_mem ha
      rw [p.parts_sum] at hsum
      omega
    rw [hp, Multiset.card_zero]
    exact Nat.zero_le 1
  have hlm : lam = mu :=
    (eq_indiscrete_of_parts_card_le_one (hle lam)).trans
      (eq_indiscrete_of_parts_card_le_one (hle mu)).symm
  rw [spechtKroneckerCoeff_of_parts_card_le_one lam mu (hle nu),
    ite_eq_left_iff.mpr (fun hne ↦ absurd hlm hne)]

private lemma ordered_triple_of_ordered_perm {n : ℕ} {lam mu nu a b c : n.Partition}
    (hperm : [a, b, c].Perm [lam, mu, nu])
    (hcoeff : TauCeti.spechtKroneckerCoeff a b c = TauCeti.spechtKroneckerCoeff lam mu nu)
    (hpos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu)
    (hc : 2 ≤ c.parts.card) (hca : c.parts.card ≤ a.parts.card)
    (hab : a.parts.card ≤ b.parts.card) :
    ∃ lam' mu' nu' : n.Partition,
      [lam', mu', nu'].Perm [lam, mu, nu] ∧
        TauCeti.spechtKroneckerCoeff lam' mu' nu' = TauCeti.spechtKroneckerCoeff lam mu nu ∧
        2 ≤ nu'.parts.card ∧ nu'.parts.card ≤ lam'.parts.card ∧
        lam'.parts.card ≤ mu'.parts.card ∧ mu'.parts.card ≤ lam'.parts.card * nu'.parts.card :=
  ⟨a, b, c, hperm, hcoeff, hc, hca, hab,
    parts_card_le_mul_of_spechtKroneckerCoeff_pos (hcoeff ▸ hpos)⟩

/-- **Without-loss-of-generality parameter ordering**:
whenever $g(\lambda, \mu, \nu) > 0$ and all three partitions have at least two parts, some
permutation $(\lambda', \mu', \nu')$ of $(\lambda, \mu, \nu)$ preserves $g$ and satisfies
$2 \le r' \le p' \le q' \le p' r'$. -/
theorem exists_ordered_triple_of_spechtKroneckerCoeff_pos {n : ℕ} (lam mu nu : n.Partition)
    (hpos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu)
    (hlam : 2 ≤ lam.parts.card) (hmu : 2 ≤ mu.parts.card) (hnu : 2 ≤ nu.parts.card) :
    ∃ lam' mu' nu' : n.Partition,
      [lam', mu', nu'].Perm [lam, mu, nu] ∧
        TauCeti.spechtKroneckerCoeff lam' mu' nu' = TauCeti.spechtKroneckerCoeff lam mu nu ∧
        2 ≤ nu'.parts.card ∧ nu'.parts.card ≤ lam'.parts.card ∧
        lam'.parts.card ≤ mu'.parts.card ∧ mu'.parts.card ≤ lam'.parts.card * nu'.parts.card := by
  by_cases hpq : lam.parts.card ≤ mu.parts.card
  · by_cases hrp : nu.parts.card ≤ lam.parts.card
    · exact ordered_triple_of_ordered_perm (List.Perm.refl _) rfl hpos hnu hrp hpq
    · have hpr : lam.parts.card ≤ nu.parts.card := Nat.le_of_not_ge hrp
      by_cases hrq : nu.parts.card ≤ mu.parts.card
      · have hperm : [nu, mu, lam].Perm [lam, mu, nu] :=
          ((List.Perm.swap mu nu [lam]).trans ((List.Perm.swap lam nu []).cons mu)).trans
            (List.Perm.swap lam mu [nu])
        exact ordered_triple_of_ordered_perm hperm
          (TauCeti.spechtKroneckerCoeff_swap_outer lam mu nu).symm hpos hlam hpr hrq
      · have hqr : mu.parts.card ≤ nu.parts.card := Nat.le_of_not_ge hrq
        have hperm : [mu, nu, lam].Perm [lam, mu, nu] :=
          ((List.Perm.swap lam nu []).cons mu).trans (List.Perm.swap lam mu [nu])
        exact ordered_triple_of_ordered_perm hperm
          (TauCeti.spechtKroneckerCoeff_rotate_left lam mu nu).symm hpos hlam hpq hqr
  · have hqp : mu.parts.card ≤ lam.parts.card := Nat.le_of_not_ge hpq
    by_cases hrq : nu.parts.card ≤ mu.parts.card
    · exact ordered_triple_of_ordered_perm (List.Perm.swap lam mu [nu])
        (TauCeti.spechtKroneckerCoeff_comm_left lam mu nu).symm hpos hnu hrq hqp
    · have hqr : mu.parts.card ≤ nu.parts.card := Nat.le_of_not_ge hrq
      by_cases hrp : nu.parts.card ≤ lam.parts.card
      · have hperm : [nu, lam, mu].Perm [lam, mu, nu] :=
          (List.Perm.swap lam nu [mu]).trans ((List.Perm.swap mu nu []).cons lam)
        exact ordered_triple_of_ordered_perm hperm
          (TauCeti.spechtKroneckerCoeff_rotate_right lam mu nu).symm hpos hmu hqr hrp
      · have hpr : lam.parts.card ≤ nu.parts.card := Nat.le_of_not_ge hrp
        exact ordered_triple_of_ordered_perm ((List.Perm.swap mu nu []).cons lam)
          (TauCeti.spechtKroneckerCoeff_comm_right lam mu nu).symm hpos hmu hqp hpr

/-- Non-vacuity witness for `exists_ordered_triple_of_spechtKroneckerCoeff_pos` on $n = 3$,
$\lambda = \mu = \nu = (2, 1)$. -/
theorem exists_ordered_triple_witness_three :
    let p : (3 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 1
    0 < TauCeti.spechtKroneckerCoeff p p p ∧ 2 ≤ p.parts.card := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [TauCeti.spechtKroneckerCoeff_singletonSecondRow_one_self]
    exact zero_lt_one
  · rw [TauCeti.Nat.Partition.singletonSecondRow_parts]
    decide

/-- When $p \le q$, column vanishing on `matCol X` implies row vanishing on `matRow X`. -/
theorem matrixRowVanish_matRow_of_matrixColVanish_matCol {p q r : ℕ} {R : Type*} [Zero R]
    (hpq : p ≤ q) {X : Tensor3 p q r R} (hcol : MatrixColVanish (matCol X)) :
    MatrixRowVanish (matRow X) := by
  rw [matrixRowVanish_matRow_iff]
  rw [matrixColVanish_matCol_iff] at hcol
  intro k i j hij
  exact hcol k i j (lt_of_le_of_lt (Nat.mul_le_mul_right (k.1 + 1) hpq) hij)

/-- Under $p \le q$, `SatisfiesVanishing X` reduces to `MatrixColVanish (matCol X)`. -/
theorem satisfiesVanishing_iff_matrixColVanish_of_le {p q r : ℕ} {R : Type*} [Zero R]
    (hpq : p ≤ q) {X : Tensor3 p q r R} :
    SatisfiesVanishing X ↔ MatrixColVanish (matCol X) :=
  ⟨fun h ↦ (satisfiesVanishing_iff.mp h).1,
    fun h ↦ satisfiesVanishing_iff.mpr
      ⟨h, matrixRowVanish_matRow_of_matrixColVanish_matCol hpq h⟩⟩

end RegevAndOrdering

end Papers.arxiv_2510_16278
