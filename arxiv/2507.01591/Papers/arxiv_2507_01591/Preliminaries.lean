module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import PaperLib.Analysis.LatticeSobolev.Rearrangement

/-!
# Preliminaries on Lattice Sobolev Spaces and Discrete Schwarz Rearrangement

This module formalizes Section 2 (`\section{Preliminaries}`) of Zhentao He,
Chao Ji, and Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger equations on
lattice graphs* (`arXiv:2507.01591v1`), under standard Lean axioms on the integer lattice
$\mathbb{Z}^N$ (`Fin N → ℤ`).

## Main declarations

* `Papers.arxiv_2507_01591.memℓp_lattice_of_le`,
  `Papers.arxiv_2507_01591.lattice_lp_norm_le_of_le`: sequence-space inclusion
  $\ell^p(\mathbb{Z}^N) \subseteq \ell^q(\mathbb{Z}^N)$ and norm monotonicity
  $\|u\|_{\ell^q(\mathbb{Z}^N)} \le \|u\|_{\ell^p(\mathbb{Z}^N)}$ for $1 \le p \le q \le \infty$.
* `Papers.arxiv_2507_01591.latticeH1_equiv_lp2_bounds`: continuous linear equivalence between
  $H^1(\mathbb{Z}^N)$
  and $\ell^2(\mathbb{Z}^N)$ together with the explicit two-sided norm comparison
  $\|u\|_{\ell^2(\mathbb{Z}^N)} \le \|u\|_{H^1(\mathbb{Z}^N)} \le
  \sqrt{4N + 1}\,\|u\|_{\ell^2(\mathbb{Z}^N)}$.
* `Papers.arxiv_2507_01591.vanishingAtInftySet`,
  `Papers.arxiv_2507_01591.vanishingAtInftySet_def`,
  `Papers.arxiv_2507_01591.mem_vanishingAtInftySet_iff`: the set $C_0(\mathbb{Z}^N)$ of functions
  vanishing at
  infinity.
* `Papers.arxiv_2507_01591.admissibleSet`, `Papers.arxiv_2507_01591.admissibleSet_def`,
  `Papers.arxiv_2507_01591.mem_admissibleSet_iff`,
  `Papers.arxiv_2507_01591.admissibleSet_eq_nonneg_inter_vanishingAtInftySet`: the set
  $C_0^+(\mathbb{Z}^N)$ of
  admissible nonnegative functions vanishing at infinity.
* `Papers.arxiv_2507_01591.schwarzSymmetricSet`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet_def`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_iff`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet_eq_admissible_sep`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet_subset_admissibleSet`: the set
  $\mathcal{S}(\mathbb{Z}^N) = \{u \in C_0^+(\mathbb{Z}^N) : R_{\mathbb{Z}^N} u = u\}$ of discrete
  Schwarz-symmetric functions.
* `Papers.arxiv_2507_01591.schwarzSymmetricLpSet`,
  `Papers.arxiv_2507_01591.schwarzSymmetricLpSet_def`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricLpSet_iff`,
  `Papers.arxiv_2507_01591.schwarzSymmetricLpSet_subset`: the set
  $\mathcal{S}^p(\mathbb{Z}^N) = \mathcal{S}(\mathbb{Z}^N) \cap \ell^p(\mathbb{Z}^N)$ and its
  monotonicity $\mathcal{S}^p(\mathbb{Z}^N) \subseteq \mathcal{S}^q(\mathbb{Z}^N)$ for $p \le q$.
* `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto_of_memℓp`,
  `Papers.arxiv_2507_01591.exists_schwarzSymmetricSet_tendsto_not_mem`: sharp repaired pointwise
  closure of
  $\mathcal{S}(\mathbb{Z}^N)$ under vanishing at infinity (and under $\ell^p$ membership for
  $0 < p < \infty$), paired with the standing-assumption ($N \ge 2$) counterexample
  $u_n = \mathbf{1}_{[-n, n]^N} \to 1 \notin \mathcal{S}(\mathbb{Z}^N)$ when vanishing at infinity
  is omitted.
* `Papers.arxiv_2507_01591.exists_subseq_convergent_in_lp_of_schwarzSymmetricLpSet`,
  `Papers.arxiv_2507_01591.exists_subseq_tsum_rpow_sub_tendsto_zero`: compact embedding of bounded
  sequences in
  $\mathcal{S}^p(\mathbb{Z}^N)$ ($p \ge 1$) into $\ell^q(\mathbb{Z}^N)$ for $q > p$, in both
  bundled `lp` form and real-exponent $\ell^q$-series form.
* `Papers.arxiv_2507_01591.tsum_nnreal_comp_eq_discreteSchwarzRearr`,
  `Papers.arxiv_2507_01591.tsum_ofReal_comp_eq_discreteSchwarzRearr`,
  `Papers.arxiv_2507_01591.summable_real_comp_discreteSchwarzRearr_iff`,
  `Papers.arxiv_2507_01591.tsum_real_comp_eq_discreteSchwarzRearr`: Cavalieri summation identities
  $\sum_{x \in \mathbb{Z}^N} f(u(x)) = \sum_{x \in \mathbb{Z}^N} f(u^*(x))$ for $f(0) = 0$ and
  $u \in C_0^+(\mathbb{Z}^N)$ in extended-nonnegative and real-valued forms.
* `Papers.arxiv_2507_01591.gradL2Norm`, `Papers.arxiv_2507_01591.gradL2Norm_def`,
  `Papers.arxiv_2507_01591.gradL2Norm_nonneg`,
  `Papers.arxiv_2507_01591.sq_gradL2Norm`, `Papers.arxiv_2507_01591.gradL2Norm_zero`,
  `Papers.arxiv_2507_01591.gradL2Norm_neg`,
  `Papers.arxiv_2507_01591.gradL2Norm_smul`, `Papers.arxiv_2507_01591.memℓp_gradNorm_two`,
  `Papers.arxiv_2507_01591.norm_lp2_gradNorm_eq_gradL2Norm`,
  `Papers.arxiv_2507_01591.gradL2Norm_abs_le`,
  `Papers.arxiv_2507_01591.gradL2Norm_discreteSchwarzRearr_le`,
  `Papers.arxiv_2507_01591.gradL2Norm_discreteSchwarzRearr_lp2_le`: the discrete gradient $\ell^2$
  seminorm
  $\|\nabla u\|_2 = \sqrt{\mathcal{E}(u)}$, its identification with the $\ell^2(\mathbb{Z}^N)$ norm
  of $|\nabla u|$, modulus contraction, and the discrete Pólya–Szegő inequality
  $\|\nabla u^*\|_2 \le \|\nabla u\|_2$ for nonnegative $u \in \ell^2(\mathbb{Z}^N)$.

## Source correspondence

Corresponds to Section 2 (`\label{secpre}`, lines 358–402) of `arXiv:2507.01591v1`:
* Proposition 2.1: `Papers.arxiv_2507_01591.memℓp_lattice_of_le`,
  `Papers.arxiv_2507_01591.lattice_lp_norm_le_of_le`.
* Proposition 2.2: `Papers.arxiv_2507_01591.latticeH1_equiv_lp2_bounds`.
* Definition 2.3 and surrounding definitions (lines 370–377, 382):
  `Papers.arxiv_2507_01591.vanishingAtInftySet`,
  `Papers.arxiv_2507_01591.vanishingAtInftySet_def`,
  `Papers.arxiv_2507_01591.mem_vanishingAtInftySet_iff`,
  `Papers.arxiv_2507_01591.admissibleSet`, `Papers.arxiv_2507_01591.admissibleSet_def`,
  `Papers.arxiv_2507_01591.mem_admissibleSet_iff`,
  `Papers.arxiv_2507_01591.admissibleSet_eq_nonneg_inter_vanishingAtInftySet`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet_def`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_iff`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet_eq_admissible_sep`,
  `Papers.arxiv_2507_01591.schwarzSymmetricSet_subset_admissibleSet`,
  `Papers.arxiv_2507_01591.schwarzSymmetricLpSet`,
  `Papers.arxiv_2507_01591.schwarzSymmetricLpSet_def`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricLpSet_iff`,
  `Papers.arxiv_2507_01591.schwarzSymmetricLpSet_subset`.
* Proposition 2.4:
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto_of_memℓp`,
  `Papers.arxiv_2507_01591.exists_schwarzSymmetricSet_tendsto_not_mem`.
* Proposition 2.5:
  `Papers.arxiv_2507_01591.exists_subseq_convergent_in_lp_of_schwarzSymmetricLpSet`,
  `Papers.arxiv_2507_01591.exists_subseq_tsum_rpow_sub_tendsto_zero`.
* Proposition 2.6:
  `Papers.arxiv_2507_01591.tsum_nnreal_comp_eq_discreteSchwarzRearr`,
  `Papers.arxiv_2507_01591.tsum_ofReal_comp_eq_discreteSchwarzRearr`,
  `Papers.arxiv_2507_01591.summable_real_comp_discreteSchwarzRearr_iff`,
  `Papers.arxiv_2507_01591.tsum_real_comp_eq_discreteSchwarzRearr`.
* Proposition 2.7 and Eq. `\label{tidu}`:
  `Papers.arxiv_2507_01591.gradL2Norm`,
  `Papers.arxiv_2507_01591.gradL2Norm_def`, `Papers.arxiv_2507_01591.gradL2Norm_nonneg`,
  `Papers.arxiv_2507_01591.sq_gradL2Norm`,
  `Papers.arxiv_2507_01591.gradL2Norm_zero`, `Papers.arxiv_2507_01591.gradL2Norm_neg`,
  `Papers.arxiv_2507_01591.gradL2Norm_smul`,
  `Papers.arxiv_2507_01591.memℓp_gradNorm_two`,
  `Papers.arxiv_2507_01591.norm_lp2_gradNorm_eq_gradL2Norm`,
  `Papers.arxiv_2507_01591.gradL2Norm_abs_le`,
  `Papers.arxiv_2507_01591.gradL2Norm_discreteSchwarzRearr_le`,
  `Papers.arxiv_2507_01591.gradL2Norm_discreteSchwarzRearr_lp2_le`.

## Formalization Notes

* **Proposition 2.4 (`\label{prop4.15}`, lines 378–380 of `arXiv:2507.01591v1`)**: The statement
  writes "Suppose that $u_n \in \mathcal{S}(\mathbb{Z}^N)$ and $u_n \to u$ pointwise, then
  $u \in \mathcal{S}(\mathbb{Z}^N)$" without requiring the pointwise limit $u$ to vanish at
  infinity ($u \in C_0(\mathbb{Z}^N)$). Because $\mathcal{S}(\mathbb{Z}^N) \subseteq
  C_0^+(\mathbb{Z}^N)$, for every $N \ge 2$ the hypercube indicators
  $u_n = \mathbf{1}_{[-n, n]^N} \in \mathcal{S}(\mathbb{Z}^N)$ converge pointwise on $\mathbb{Z}^N$
  to the constant function $1 \notin C_0(\mathbb{Z}^N)$, so $1 \notin \mathcal{S}(\mathbb{Z}^N)$
  (`Papers.arxiv_2507_01591.exists_schwarzSymmetricSet_tendsto_not_mem`). Whenever $u \in
  C_0(\mathbb{Z}^N)$—and in
  particular whenever $u \in \ell^p(\mathbb{Z}^N)$ for some $0 < p < \infty$, such as $p = 2$ in the
  proof of Lemma 3.4—the conclusion $u \in \mathcal{S}(\mathbb{Z}^N)$ holds
  (`Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto`,
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto_of_memℓp`).-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2507_01591

open LatticeSobolev

/-! ### 1. Contractive Embeddings of Lattice Sequence Spaces -/

section LpEmbeddings

/-- Inclusion $\ell^p(\mathbb{Z}^N) \subseteq \ell^q(\mathbb{Z}^N)$ of lattice sequence spaces for
$p \le q$. -/
theorem memℓp_lattice_of_le {N : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u p) :
    Memℓp u q :=
  hu.of_exponent_ge hpq

/-- Norm monotonicity $\|u\|_{\ell^q(\mathbb{Z}^N)} \le \|u\|_{\ell^p(\mathbb{Z}^N)}$ for all
$1 \le p \le q \le \infty$ and $u \in \ell^p(\mathbb{Z}^N)$. -/
theorem lattice_lp_norm_le_of_le {N : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (u : ℓ^p(Fin N → ℤ, ℝ)) :
    ‖lp.linearMapOfLE ℝ _ hpq u‖ ≤ ‖u‖ :=
  lp.norm_linearMapOfLE_real_le (zero_lt_one.trans_le hp) hpq u

end LpEmbeddings

/-! ### 2. Equivalence of $H^1(\mathbb{Z}^N)$ and $\ell^2(\mathbb{Z}^N)$ -/

section H1Equivalence

/-- Continuous linear equivalence between $H^1(\mathbb{Z}^N)$ and $\ell^2(\mathbb{Z}^N)$, together
with the explicit two-sided norm bounds
$\|u\|_{\ell^2(\mathbb{Z}^N)} \le \|u\|_{H^1(\mathbb{Z}^N)} \le
\sqrt{4N + 1}\,\|u\|_{\ell^2(\mathbb{Z}^N)}$. -/
theorem latticeH1_equiv_lp2_bounds (N : ℕ) :
    Nonempty (LatticeH1 N ≃L[ℝ] ℓ²(Fin N → ℤ, ℝ)) ∧
      ∀ u : LatticeH1 N,
        ‖latticeH1EquivLp2 N u‖ ≤ ‖u‖ ∧
          ‖u‖ ≤ Real.sqrt (4 * (N : ℝ) + 1) * ‖latticeH1EquivLp2 N u‖ :=
  ⟨⟨latticeH1EquivLp2 N⟩, fun u ↦ ⟨norm_lp2_le_norm_latticeH1 u, norm_latticeH1_le u⟩⟩

end H1Equivalence

/-! ### 3. Admissible and Discrete Schwarz-Symmetric Function Sets -/

section FunctionSets

/-- The set $C_0(\mathbb{Z}^N)$ of functions $u : \mathbb{Z}^N \to \mathbb{R}$ vanishing at
infinity, i.e., having finite strict superlevel sets $\{x \in \mathbb{Z}^N : |u(x)| > t\}$ for all
$t > 0$. -/
def vanishingAtInftySet (N : ℕ) : Set ((Fin N → ℤ) → ℝ) :=
  {u | IsLatticeVanishingAtInfty u}

theorem vanishingAtInftySet_def (N : ℕ) :
    vanishingAtInftySet N = {u | IsLatticeVanishingAtInfty u} := rfl

@[simp, grind =]
theorem mem_vanishingAtInftySet_iff {N : ℕ} {u : (Fin N → ℤ) → ℝ} :
    u ∈ vanishingAtInftySet N ↔ IsLatticeVanishingAtInfty u := Iff.rfl

/-- The set $C_0^+(\mathbb{Z}^N)$ of admissible functions on $\mathbb{Z}^N$: nonnegative functions
that vanish at infinity. -/
def admissibleSet (N : ℕ) : Set ((Fin N → ℤ) → ℝ) :=
  {u | IsLatticeAdmissible u}

theorem admissibleSet_def (N : ℕ) :
    admissibleSet N = {u | IsLatticeAdmissible u} := rfl

@[simp, grind =]
theorem mem_admissibleSet_iff {N : ℕ} {u : (Fin N → ℤ) → ℝ} :
    u ∈ admissibleSet N ↔ IsLatticeAdmissible u := Iff.rfl

/-- Decomposition $C_0^+(\mathbb{Z}^N) = \{u : \forall x,\, u(x) \ge 0\} \cap C_0(\mathbb{Z}^N)$. -/
theorem admissibleSet_eq_nonneg_inter_vanishingAtInftySet (N : ℕ) :
    admissibleSet N = {u | ∀ x, 0 ≤ u x} ∩ vanishingAtInftySet N := rfl

/-- The set $\mathcal{S}(\mathbb{Z}^N) = \{u \in C_0^+(\mathbb{Z}^N) : R_{\mathbb{Z}^N} u = u\}$
of discrete Schwarz-symmetric functions on $\mathbb{Z}^N$. -/
def schwarzSymmetricSet (N : ℕ) : Set ((Fin N → ℤ) → ℝ) :=
  {u | IsDiscreteSchwarzSymmetric u}

theorem schwarzSymmetricSet_def (N : ℕ) :
    schwarzSymmetricSet N = {u | IsDiscreteSchwarzSymmetric u} := rfl

@[simp, grind =]
theorem mem_schwarzSymmetricSet_iff {N : ℕ} {u : (Fin N → ℤ) → ℝ} :
    u ∈ schwarzSymmetricSet N ↔ IsDiscreteSchwarzSymmetric u := Iff.rfl

/-- Explicit fixed-point characterization
$\mathcal{S}(\mathbb{Z}^N) = \{u \in C_0^+(\mathbb{Z}^N) : R_{\mathbb{Z}^N} u = u\}$. -/
theorem schwarzSymmetricSet_eq_admissible_sep (N : ℕ) :
    schwarzSymmetricSet N = {u ∈ admissibleSet N | discreteSchwarzRearr u = u} := rfl

/-- Every discrete Schwarz-symmetric function is admissible:
$\mathcal{S}(\mathbb{Z}^N) \subseteq C_0^+(\mathbb{Z}^N)$. -/
theorem schwarzSymmetricSet_subset_admissibleSet (N : ℕ) :
    schwarzSymmetricSet N ⊆ admissibleSet N :=
  fun _ hu ↦ hu.admissible

/-- The set $\mathcal{S}^p(\mathbb{Z}^N) = \mathcal{S}(\mathbb{Z}^N) \cap \ell^p(\mathbb{Z}^N)$ of
discrete Schwarz-symmetric functions belonging to $\ell^p(\mathbb{Z}^N)$. -/
def schwarzSymmetricLpSet (N : ℕ) (p : ℝ≥0∞) : Set ((Fin N → ℤ) → ℝ) :=
  schwarzSymmetricSet N ∩ {u | Memℓp u p}

theorem schwarzSymmetricLpSet_def (N : ℕ) (p : ℝ≥0∞) :
    schwarzSymmetricLpSet N p = schwarzSymmetricSet N ∩ {u | Memℓp u p} := rfl

@[simp, grind =]
theorem mem_schwarzSymmetricLpSet_iff {N : ℕ} {p : ℝ≥0∞} {u : (Fin N → ℤ) → ℝ} :
    u ∈ schwarzSymmetricLpSet N p ↔ IsDiscreteSchwarzSymmetric u ∧ Memℓp u p := Iff.rfl

/-- Inclusion $\mathcal{S}^p(\mathbb{Z}^N) \subseteq \mathcal{S}^q(\mathbb{Z}^N)$ whenever
$p \le q$. -/
theorem schwarzSymmetricLpSet_subset {N : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) :
    schwarzSymmetricLpSet N p ⊆ schwarzSymmetricLpSet N q :=
  fun _ ⟨huS, hup⟩ ↦ ⟨huS, hup.of_exponent_ge hpq⟩

end FunctionSets

/-! ### 4. Pointwise Closure of $\mathcal{S}(\mathbb{Z}^N)$ and Sharpness Counterexample -/

section PointwiseClosure

/-- Pointwise closure of $\mathcal{S}(\mathbb{Z}^N)$ for vanishing-at-infinity limits: if every
$u_n \in \mathcal{S}(\mathbb{Z}^N)$, $u_n \to u$ pointwise on $\mathbb{Z}^N$, and
$u \in C_0(\mathbb{Z}^N)$, then $u \in \mathcal{S}(\mathbb{Z}^N)$. -/
theorem mem_schwarzSymmetricSet_of_tendsto {N : ℕ}
    {u_seq : ℕ → (Fin N → ℤ) → ℝ} {u : (Fin N → ℤ) → ℝ}
    (hS : ∀ n, u_seq n ∈ schwarzSymmetricSet N)
    (hlim : ∀ x, Filter.Tendsto (fun n ↦ u_seq n x) Filter.atTop (nhds (u x)))
    (hu0 : u ∈ vanishingAtInftySet N) :
    u ∈ schwarzSymmetricSet N :=
  isDiscreteSchwarzSymmetric_of_tendsto hS hlim hu0

/-- Pointwise closure of $\mathcal{S}(\mathbb{Z}^N)$ when the pointwise limit belongs to
$\ell^p(\mathbb{Z}^N)$ for some $0 < p < \infty$. -/
theorem mem_schwarzSymmetricSet_of_tendsto_of_memℓp {N : ℕ}
    {u_seq : ℕ → (Fin N → ℤ) → ℝ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hS : ∀ n, u_seq n ∈ schwarzSymmetricSet N)
    (hlim : ∀ x, Filter.Tendsto (fun n ↦ u_seq n x) Filter.atTop (nhds (u x)))
    (hup : Memℓp u p) :
    u ∈ schwarzSymmetricSet N :=
  isDiscreteSchwarzSymmetric_of_tendsto_of_memℓp hp0 hptop hS hlim hup

/-- Counterexample showing that $u \in C_0(\mathbb{Z}^N)$ cannot be omitted in
`mem_schwarzSymmetricSet_of_tendsto` under the standing assumption $N \ge 2$: the hypercube
indicators $u_n = \mathbf{1}_{[-n, n]^N}$ lie in $\mathcal{S}(\mathbb{Z}^N)$ and converge pointwise
to the constant function $1 \notin \mathcal{S}(\mathbb{Z}^N)$. -/
theorem exists_schwarzSymmetricSet_tendsto_not_mem {N : ℕ} (hN : 2 ≤ N) :
    ∃ (u_seq : ℕ → (Fin N → ℤ) → ℝ) (u : (Fin N → ℤ) → ℝ),
      (∀ n, u_seq n ∈ schwarzSymmetricSet N) ∧
      (∀ x, Filter.Tendsto (fun n ↦ u_seq n x) Filter.atTop (nhds (u x))) ∧
      u ∉ schwarzSymmetricSet N :=
  ⟨cubeIndicator N, fun _ ↦ 1, isDiscreteSchwarzSymmetric_cubeIndicator N,
    tendsto_cubeIndicator N,
    not_isDiscreteSchwarzSymmetric_const_one (Nat.one_le_of_lt hN)⟩

end PointwiseClosure

/-! ### 5. Compact Embedding of $\mathcal{S}^p(\mathbb{Z}^N)$ into $\ell^q(\mathbb{Z}^N)$ -/

section CompactEmbedding

/-- Compact embedding $\mathcal{S}^p(\mathbb{Z}^N) \hookrightarrow \ell^q(\mathbb{Z}^N)$ in bundled
`lp` form: for $1 \le p < q < \infty$, every norm-bounded sequence in $\mathcal{S}^p(\mathbb{Z}^N)$
admits a subsequence converging in $\ell^q(\mathbb{Z}^N)$ to a limit in
$\mathcal{S}(\mathbb{Z}^N)$. -/
theorem exists_subseq_convergent_in_lp_of_schwarzSymmetricLpSet {N : ℕ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) (hq : q ≠ ⊤)
    (u : ℕ → ℓ^p(Fin N → ℤ, ℝ))
    (hS : ∀ n, ⇑(u n) ∈ schwarzSymmetricSet N)
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (v : ℓ^q(Fin N → ℤ, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ⇑v ∈ schwarzSymmetricSet N ∧
      Filter.Tendsto
        (fun k ↦ lp.linearMapOfLE ℝ _ hpq.le (u (φ k)))
        Filter.atTop (nhds v) :=
  exists_subseq_tendsto_lp_of_isDiscreteSchwarzSymmetric hpq hq u hbdd hS

/-- Real-exponent series formulation of the compact embedding
$\mathcal{S}^p(\mathbb{Z}^N) \hookrightarrow \ell^q(\mathbb{Z}^N)$: for real exponents
$1 \le p < q$ and a sequence $u_n \in \mathcal{S}^p(\mathbb{Z}^N)$ with uniformly bounded $\ell^p$
sums $\sum_{x \in \mathbb{Z}^N} |u_n(x)|^p \le M$, there exist
$v \in \mathcal{S}^q(\mathbb{Z}^N)$ and a strictly increasing subsequence $\varphi : \mathbb{N} \to
\mathbb{N}$ such that $|u_{\varphi(k)} - v|^q$ is summable for every $k$ and
$\sum_{x \in \mathbb{Z}^N} |u_{\varphi(k)}(x) - v(x)|^q \to 0$ as $k \to \infty$. -/
theorem exists_subseq_tsum_rpow_sub_tendsto_zero {N : ℕ} {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (u : ℕ → (Fin N → ℤ) → ℝ)
    (hS : ∀ n, u n ∈ schwarzSymmetricLpSet N (ENNReal.ofReal p))
    (hbdd : ∃ M, ∀ n, (∑' x : Fin N → ℤ, |u n x| ^ p) ≤ M) :
    ∃ v ∈ schwarzSymmetricLpSet N (ENNReal.ofReal q), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      (∀ k, Summable fun x : Fin N → ℤ ↦ |u (φ k) x - v x| ^ q) ∧
      Filter.Tendsto (fun k ↦ ∑' x : Fin N → ℤ, |u (φ k) x - v x| ^ q)
        Filter.atTop (nhds 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  let ep : ℝ≥0∞ := ENNReal.ofReal p
  let eq : ℝ≥0∞ := ENNReal.ofReal q
  have hep_pos : 0 < ep := ENNReal.ofReal_pos.mpr hp_pos
  have hepq : ep < eq := (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hpq
  have heq_top : eq ≠ ⊤ := ENNReal.ofReal_ne_top
  have hep_toReal : ep.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have heq_toReal : eq.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have heq_real_pos : 0 < eq.toReal := heq_toReal.symm ▸ hq_pos
  have hmem : ∀ n, Memℓp (u n) ep := fun n ↦ (hS n).2
  obtain ⟨M, hM⟩ := hbdd
  let B : ℝ := max M 0
  have hnorm_bdd : ∀ n, ‖(⟨u n, hmem n⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) ep)‖ ≤ B ^ (1 / p) := by
    intro n
    have hep_real_pos : 0 < ep.toReal := hep_toReal.symm ▸ hp_pos
    rw [lp.norm_eq_tsum_rpow hep_real_pos, hep_toReal]
    refine Real.rpow_le_rpow (tsum_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_
      (by positivity)
    simpa only [Real.norm_eq_abs] using (hM n).trans (le_max_left M 0)
  obtain ⟨v, hvp, φ, hφ, hvS, hnorm_tend⟩ :=
    exists_subseq_norm_tendsto_zero_of_isDiscreteSchwarzSymmetric hep_pos hepq heq_top u
      (fun n ↦ (hS n).1) hmem ⟨B ^ (1 / p), hnorm_bdd⟩
  have hvq : Memℓp v eq := hvp.of_exponent_ge hepq.le
  let d : ℕ → lp (fun _ : Fin N → ℤ ↦ ℝ) eq :=
    fun k ↦ ⟨u (φ k), (hmem (φ k)).of_exponent_ge hepq.le⟩ - ⟨v, hvq⟩
  have hd_apply : ∀ (k : ℕ) (x : Fin N → ℤ), d k x = u (φ k) x - v x := fun _ _ ↦ rfl
  refine ⟨v, ⟨hvS, hvq⟩, φ, hφ, fun k ↦ ?_, ?_⟩
  · have hsum := (d k).2.summable heq_real_pos
    simpa only [heq_toReal, Real.norm_eq_abs, hd_apply] using hsum
  · have hrpow_tend : Tendsto (fun k ↦ ‖d k‖ ^ q) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow hq_pos.ne'] using hnorm_tend.rpow_const (Or.inr hq_pos.le)
    refine hrpow_tend.congr fun k ↦ ?_
    have heq_tsum := lp.norm_rpow_eq_tsum heq_real_pos (d k)
    simpa only [heq_toReal, Real.norm_eq_abs, hd_apply] using heq_tsum

end CompactEmbedding

/-! ### 6. Cavalieri Identities under Discrete Schwarz Rearrangement -/

section Cavalieri

/-- Extended-nonnegative Cavalieri summation identity for $f : \mathbb{R}_+ \to \mathbb{R}_+$ with
$f(0) = 0$ and admissible $u \in C_0^+(\mathbb{Z}^N)$:
$\sum_{x \in \mathbb{Z}^N} f(u(x)) = \sum_{x \in \mathbb{Z}^N} f(u^*(x))$ in $[0, +\infty]$. -/
theorem tsum_nnreal_comp_eq_discreteSchwarzRearr {N : ℕ} {f : ℝ≥0 → ℝ≥0} (hf0 : f 0 = 0)
    {u : (Fin N → ℤ) → ℝ} (hu : u ∈ admissibleSet N) :
    (∑' x : Fin N → ℤ, (f ⟨u x, hu.nonneg x⟩ : ℝ≥0∞)) =
      ∑' x : Fin N → ℤ,
        (f ⟨discreteSchwarzRearr u x, discreteSchwarzRearr_nonneg hu.nonneg x⟩ : ℝ≥0∞) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ (f (Real.toNNReal t) : ℝ≥0∞)
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have h1 : (fun x : Fin N → ℤ ↦ (f ⟨u x, hu.nonneg x⟩ : ℝ≥0∞)) = fun x ↦ g (u x) :=
    funext fun x ↦ congrArg (fun r : ℝ≥0 ↦ (f r : ℝ≥0∞))
      (Subtype.ext (Real.coe_toNNReal (u x) (hu.nonneg x)).symm)
  have h2 : (fun x : Fin N → ℤ ↦
      (f ⟨discreteSchwarzRearr u x, discreteSchwarzRearr_nonneg hu.nonneg x⟩ : ℝ≥0∞)) =
      fun x ↦ g (discreteSchwarzRearr u x) :=
    funext fun x ↦ congrArg (fun r : ℝ≥0 ↦ (f r : ℝ≥0∞))
      (Subtype.ext (Real.coe_toNNReal (discreteSchwarzRearr u x)
        (discreteSchwarzRearr_nonneg hu.nonneg x)).symm)
  rw [h1, h2]
  exact (tsum_ennreal_comp_discreteSchwarzRearr hu g hg0).symm

/-- Extended-nonnegative Cavalieri summation identity via `ENNReal.ofReal` for $f : \mathbb{R} \to
\mathbb{R}$ with $f(0) = 0$ and admissible $u \in C_0^+(\mathbb{Z}^N)$. -/
theorem tsum_ofReal_comp_eq_discreteSchwarzRearr {N : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {u : (Fin N → ℤ) → ℝ} (hu : u ∈ admissibleSet N) :
    (∑' x : Fin N → ℤ, ENNReal.ofReal (f (u x))) =
      ∑' x : Fin N → ℤ, ENNReal.ofReal (f (discreteSchwarzRearr u x)) :=
  (tsum_ennreal_comp_discreteSchwarzRearr hu (fun t ↦ ENNReal.ofReal (f t)) (by simp [hf0])).symm

/-- Summability equivalence $\sum_{x \in \mathbb{Z}^N} |f(u(x))| < \infty \iff
\sum_{x \in \mathbb{Z}^N} |f(u^*(x))| < \infty$ for any $f : \mathbb{R} \to \mathbb{R}$ with
$f(0) = 0$ and admissible $u \in C_0^+(\mathbb{Z}^N)$. -/
theorem summable_real_comp_discreteSchwarzRearr_iff {N : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {u : (Fin N → ℤ) → ℝ} (hu : u ∈ admissibleSet N) :
    Summable (fun x : Fin N → ℤ ↦ f (u x)) ↔
      Summable (fun x : Fin N → ℤ ↦ f (discreteSchwarzRearr u x)) :=
  (summable_comp_discreteSchwarzRearr_iff hu hf0).symm

/-- Real-valued Cavalieri summation identity
$\sum_{x \in \mathbb{Z}^N} f(u(x)) = \sum_{x \in \mathbb{Z}^N} f(u^*(x))$ for any
$f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$ and admissible $u \in C_0^+(\mathbb{Z}^N)$. -/
theorem tsum_real_comp_eq_discreteSchwarzRearr {N : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {u : (Fin N → ℤ) → ℝ} (hu : u ∈ admissibleSet N) :
    (∑' x : Fin N → ℤ, f (u x)) = ∑' x : Fin N → ℤ, f (discreteSchwarzRearr u x) :=
  (tsum_comp_discreteSchwarzRearr hu hf0).symm

end Cavalieri

/-! ### 7. Discrete Gradient $\ell^2$ Seminorm and Pólya–Szegő Inequality -/

section PolyaSzego

/-- Discrete gradient $\ell^2$ seminorm
$\|\nabla u\|_2 = \left(\sum_{x \in \mathbb{Z}^N} |\nabla u|(x)^2\right)^{1/2} =
\sqrt{\mathcal{E}(u)}$ on $\mathbb{Z}^N$. -/
def gradL2Norm {N : ℕ} (u : (Fin N → ℤ) → ℝ) : ℝ :=
  Real.sqrt (dirichletEnergy u)

theorem gradL2Norm_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    gradL2Norm u = Real.sqrt (dirichletEnergy u) := rfl

/-- Nonnegativity $0 \le \|\nabla u\|_2$ of the discrete gradient $\ell^2$ seminorm. -/
theorem gradL2Norm_nonneg {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    0 ≤ gradL2Norm u :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_gradL2Norm {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    (gradL2Norm u) ^ 2 = dirichletEnergy u :=
  Real.sq_sqrt (dirichletEnergy_nonneg u)

@[simp, grind =]
theorem gradL2Norm_zero {N : ℕ} :
    gradL2Norm (0 : (Fin N → ℤ) → ℝ) = 0 := by
  simp [gradL2Norm_def]

@[simp, grind =]
theorem gradL2Norm_neg {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    gradL2Norm (-u) = gradL2Norm u := by
  simp [gradL2Norm_def]

/-- Positive homogeneity $\|\nabla(c \cdot u)\|_2 = |c|\,\|\nabla u\|_2$. -/
theorem gradL2Norm_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ) :
    gradL2Norm (c • u) = |c| * gradL2Norm u := by
  rw [gradL2Norm_def, dirichletEnergy_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← gradL2Norm_def]

/-- For every $u \in \ell^2(\mathbb{Z}^N)$, the pointwise discrete gradient norm $|\nabla u|$
belongs to $\ell^2(\mathbb{Z}^N)$. -/
theorem memℓp_gradNorm_two {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Memℓp (gradNorm u) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2pos]
  refine (summable_gradNormSq hu).congr fun x ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq_gradNorm]

/-- For every $u \in \ell^2(\mathbb{Z}^N)$, `gradL2Norm u` coincides with the $\ell^2(\mathbb{Z}^N)$
norm of the pointwise discrete gradient norm $|\nabla u|$. -/
theorem norm_lp2_gradNorm_eq_gradL2Norm {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    ‖(⟨gradNorm u, memℓp_gradNorm_two hu⟩ : ℓ²(Fin N → ℤ, ℝ))‖ =
      gradL2Norm u := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2pos, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
    gradL2Norm_def, dirichletEnergy_def]
  exact congrArg Real.sqrt (tsum_congr fun x ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq_gradNorm])

/-- Modulus contraction $\|\nabla |u|\|_2 \le \|\nabla u\|_2$ for $u \in \ell^2(\mathbb{Z}^N)$. -/
theorem gradL2Norm_abs_le {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    gradL2Norm (fun x ↦ |u x|) ≤ gradL2Norm u :=
  Real.sqrt_le_sqrt (dirichletEnergy_abs_le hu)

/-- Discrete Pólya–Szegő inequality in gradient $\ell^2$-norm form: for every nonnegative
$u \in \ell^2(\mathbb{Z}^N)$, $\|\nabla (R_{\mathbb{Z}^N} u)\|_2 \le \|\nabla u\|_2$. -/
theorem gradL2Norm_discreteSchwarzRearr_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (hnonneg : ∀ x, 0 ≤ u x) :
    gradL2Norm (discreteSchwarzRearr u) ≤ gradL2Norm u :=
  Real.sqrt_le_sqrt (dirichletEnergy_discreteSchwarzRearr_le hnonneg hu)

/-- Bundled $\ell^2(\mathbb{Z}^N)$ form of the discrete Pólya–Szegő gradient inequality for
nonnegative $u \in \ell^2(\mathbb{Z}^N)$. -/
theorem gradL2Norm_discreteSchwarzRearr_lp2_le {N : ℕ}
    (u : ℓ²(Fin N → ℤ, ℝ)) (hnonneg : ∀ x, 0 ≤ u x) :
    gradL2Norm (discreteSchwarzRearr u) ≤ gradL2Norm u :=
  gradL2Norm_discreteSchwarzRearr_le u.2 hnonneg

end PolyaSzego

end Papers.arxiv_2507_01591
