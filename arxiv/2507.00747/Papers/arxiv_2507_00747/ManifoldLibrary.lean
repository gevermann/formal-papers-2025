module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
public import Papers.arxiv_2507_00747.PolynomialDictionary

import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Manifold-Informed SINDy Candidate Libraries, Degree Scaling, and Cardinality Bounds

Formalization of Sections 3.3, 3.4, and 3.5 of Delgado-Cano, Kracht, Fasel, and Herrmann,
*SINDy on slow manifolds* (`arXiv:2507.00747v1`, 2025-07-01):

1. **Slow–fast manifold substitution (`substSlowFast`)** and **Algorithm 1 (`\label{alg}`)**:
   direct construction of `manifoldInformedLibrary` and `manifoldInformedLibraryNoBias` by
   substituting `y = h(x)` into full-state monomials of degree at most `d_z` and deduplicating
   supports, together with exact polynomial support containment and evaluation expansion.
2. **Restricted degree scaling ($d_x = d_z d_y$) and upper bounds (Sections 3.3–3.4)**:
   unconditional total-degree bound `d_z * max d_y 1` (covering `d_y = 0` as well as `1 ≤ d_y`),
   subset inclusions inside `denseMonomialExponents`, and upper cardinality bounds
   $\bar{\ell}_x \le \ell_x(n_x, d_z d_y)$.
3. **Universal lower bound (`\eqref{eq:bound}`, Section 3.5) and general-$d_y$ sharpness**:
   via `MonomialOrder.degLex` leading powers of `h r ^ k`, proving
   $\bar{\ell}_x \ge \ell_x(n_x, d_z) + d_z - \lfloor d_z / d_y \rfloor$ (both full and bias-free)
   and exact equality sharpness for `h(x) = x^{d_y}` at `d_z = 1` for every `1 ≤ d_y`.

## Main declarations

- `substSlowFast`, `substSlowFast_def`, `substSlowFast_X_inl`, `substSlowFast_X_inr`,
  `eval_substSlowFast`, `substSlowFast_monomial_mapDomain_inl`, `coeff_zero_substSlowFast`.
- `manifoldInformedLibrary`, `manifoldInformedLibrary_def`, `mem_manifoldInformedLibrary`,
  `manifoldInformedLibrary_mono`, `manifoldInformedLibraryNoBias`,
  `manifoldInformedLibraryNoBias_def`, `mem_manifoldInformedLibraryNoBias`,
  `manifoldInformedLibraryNoBias_mono`, `manifoldInformedLibraryNoBias_subset`.
- `support_substSlowFast_subset`, `substSlowFast_mem_restrictSupport`, `eval_substSlowFast_eq_sum`,
  `support_substSlowFast_subset_noBias`, `substSlowFast_mem_restrictSupport_noBias`,
  `eval_substSlowFast_eq_sum_noBias`.
- `totalDegree_substSlowFast_le`, `totalDegree_substSlowFast_le_of_one_le`,
  `restrictedDynamics_degree_le_max`, `restrictedDynamics_degree_le`,
  `manifoldInformedLibrary_subset_dense_max`, `manifoldInformedLibrary_subset_dense_zero`,
  `manifoldInformedLibrary_subset_dense`, `card_manifoldInformedLibrary_le`,
  `manifoldInformedLibraryNoBias_subset_dense_max`, `manifoldInformedLibraryNoBias_subset_dense`,
  `card_manifoldInformedLibraryNoBias_le`.
- `denseMonomialExponents_subset_manifoldInformedLibrary`,
  `denseMonomialExponentsNoBias_subset_manifoldInformedLibraryNoBias`,
  `zero_mem_manifoldInformedLibrary`, `nsmul_degLex_degree_mem_manifoldInformedLibrary`,
  `nsmul_degLex_degree_mem_manifoldInformedLibraryNoBias`,
  `le_card_manifoldInformedLibrary_of_exists`, `le_card_manifoldInformedLibrary`,
  `le_card_manifoldInformedLibraryNoBias_of_exists`, `le_card_manifoldInformedLibraryNoBias`,
  `sharpness_manifoldInformedLibrary_monomial_fin_one`,
  `sharpness_manifoldInformedLibraryNoBias_monomial_fin_one`.

## Source correspondence

Compiled source: `manuscript_arxiv.tex` (`arXiv:2507.00747v1`,
2025-07-01):
- Section 3.3 (`\label{ansatz_y}`, `\label{ansatz_x}`, `\label{eq:dense_library_size}`).
- Sections 3.4–3.5 (`\label{alg}`, `\label{eq:bound}`).
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open MvPolynomial
open scoped Nat

/-! ### 1. Slow–Fast Manifold Substitution and Algorithm 1 (`\label{alg}`) -/

section SubstSlowFast

variable {σ τ R : Type*} [CommSemiring R] (h : τ → MvPolynomial σ R)

/-- Substitution `R`-algebra homomorphism replacing fast variables `r : τ` by manifold polynomials
`h r : MvPolynomial σ R` while keeping slow variables `s : σ` fixed. -/
noncomputable def substSlowFast : MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial σ R :=
  aeval (Sum.elim X h)

/-- Definitional formula for `substSlowFast`. -/
theorem substSlowFast_def : substSlowFast h = aeval (Sum.elim X h) :=
  rfl

/-- `substSlowFast h` fixes slow coordinate variables `X (Sum.inl s)`. -/
@[simp, grind =]
theorem substSlowFast_X_inl (s : σ) : substSlowFast h (X (Sum.inl s)) = X s := by
  simp [substSlowFast_def]

/-- `substSlowFast h` sends fast coordinate variables `X (Sum.inr r)` to `h r`. -/
@[simp, grind =]
theorem substSlowFast_X_inr (r : τ) : substSlowFast h (X (Sum.inr r)) = h r := by
  simp [substSlowFast_def]

/-- Evaluating `substSlowFast h p` at `x : σ → R` equals evaluating `p` at
`Sum.elim x (fun r ↦ eval x (h r))`. -/
@[simp, grind =]
theorem eval_substSlowFast (p : MvPolynomial (σ ⊕ τ) R) (x : σ → R) :
    eval x (substSlowFast h p) = eval (Sum.elim x (fun r ↦ eval x (h r))) p := by
  rw [substSlowFast_def, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  have hf : (fun i : σ ⊕ τ ↦ aeval x (Sum.elim X h i)) =
      Sum.elim x (fun r ↦ aeval x (h r)) := by
    ext (s | r) <;> simp
  rw [hf]

/-- Pure-slow monomials are fixed by `substSlowFast h`. -/
@[simp]
theorem substSlowFast_monomial_mapDomain_inl (β : σ →₀ ℕ) (c : R) :
    substSlowFast h (monomial (Finsupp.mapDomain Sum.inl β) c) = monomial β c := by
  rw [substSlowFast_def, aeval_monomial, algebraMap_eq, Finsupp.prod_mapDomain_index
    (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp [monomial_eq]

/-- If every manifold component `h r` has zero constant term, then `substSlowFast h` preserves
the constant coefficient `coeff 0`. -/
theorem coeff_zero_substSlowFast {h : τ → MvPolynomial σ R}
    (hh0 : ∀ r, (h r).coeff 0 = 0) (p : MvPolynomial (σ ⊕ τ) R) :
    (substSlowFast h p).coeff 0 = p.coeff 0 := by
  rw [← constantCoeff_eq, ← DFunLike.congr_fun (eval_zero (σ := σ) (R := R)), eval_substSlowFast]
  have helim : Sum.elim (0 : σ → R) (fun r ↦ eval 0 (h r)) = 0 := by
    ext (s | r)
    · simp
    · simp [constantCoeff_eq, hh0 r]
  rw [helim, DFunLike.congr_fun (eval_zero (σ := σ ⊕ τ) (R := R)), constantCoeff_eq]

end SubstSlowFast

private lemma support_substSlowFast_subset_biUnion {σ τ R : Type*} [DecidableEq σ]
    [CommSemiring R] (h : τ → MvPolynomial σ R) (T : Finset (σ ⊕ τ →₀ ℕ))
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p.support ⊆ T) :
    (substSlowFast h p).support ⊆
      T.biUnion fun α ↦ (substSlowFast h (monomial α (1 : R))).support := by
  classical
  have has : p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : R) := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [has, map_sum]
  refine support_sum.trans ?_
  rw [Finset.biUnion_subset]
  intro α hα
  rw [map_smul]
  exact support_smul.trans (Finset.subset_biUnion_of_mem
    (fun α ↦ (substSlowFast h (monomial α (1 : R))).support) (hp hα))

private lemma eval_eq_sum_of_support_subset {σ R : Type*} [CommSemiring R]
    {S : Finset (σ →₀ ℕ)} {q : MvPolynomial σ R} (hq : q.support ⊆ S) (x : σ → R) :
    eval x q = ∑ β : S, q.coeff β.1 * eval x (monomial β.1 (1 : R)) := by
  have hsum : q = ∑ β ∈ S, monomial β (q.coeff β) := by
    conv_lhs => rw [q.as_sum]
    exact Finset.sum_subset hq fun β _ hβ ↦ by
      rw [notMem_support_iff.1 hβ, monomial_zero]
  conv_lhs => rw [hsum, map_sum]
  have hcongr : ∑ β ∈ S, eval x (monomial β (q.coeff β)) =
      ∑ β ∈ S, q.coeff β * eval x (monomial β (1 : R)) :=
    Finset.sum_congr rfl fun β _ ↦ by simp only [eval_monomial, one_mul]
  rw [hcongr, ← Finset.sum_attach S fun β ↦ q.coeff β * eval x (monomial β (1 : R)),
    Finset.univ_eq_attach]

section ManifoldInformedLibrary

variable {σ τ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [CommSemiring R]

/-- Manifold-informed candidate exponent set produced by Algorithm 1 (`\label{alg}`): substitute
`y = h(x)` into every full-state monomial of total degree at most `d_z`, extract all monomial
exponents, and deduplicate as a `Finset`. -/
noncomputable def manifoldInformedLibrary (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    Finset (σ →₀ ℕ) :=
  (denseMonomialExponents (σ ⊕ τ) d_z).biUnion fun α ↦
    (substSlowFast h (monomial α (1 : R))).support

/-- Definitional formula for `manifoldInformedLibrary`. -/
theorem manifoldInformedLibrary_def (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    manifoldInformedLibrary h d_z =
      (denseMonomialExponents (σ ⊕ τ) d_z).biUnion fun α ↦
        (substSlowFast h (monomial α (1 : R))).support :=
  rfl

/-- Membership characterization for `manifoldInformedLibrary`. -/
@[simp, grind =]
theorem mem_manifoldInformedLibrary {h : τ → MvPolynomial σ R} {d_z : ℕ} {β : σ →₀ ℕ} :
    β ∈ manifoldInformedLibrary h d_z ↔
      ∃ α : σ ⊕ τ →₀ ℕ, α.degree ≤ d_z ∧ β ∈ (substSlowFast h (monomial α (1 : R))).support := by
  simp [manifoldInformedLibrary_def]

/-- Monotonicity of `manifoldInformedLibrary h` in the full-state degree bound `d_z`. -/
theorem manifoldInformedLibrary_mono (h : τ → MvPolynomial σ R) :
    Monotone (manifoldInformedLibrary h) := by
  intro d₁ d₂ hle β hβ
  rw [mem_manifoldInformedLibrary] at hβ ⊢
  obtain ⟨α, hα, hmem⟩ := hβ
  exact ⟨α, hα.trans hle, hmem⟩

/-- Bias-free manifold-informed candidate exponent set obtained by running Algorithm 1 on
nonconstant full-state monomials of total degree `1 ≤ α.degree ≤ d_z`. -/
noncomputable def manifoldInformedLibraryNoBias (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    Finset (σ →₀ ℕ) :=
  (denseMonomialExponentsNoBias (σ ⊕ τ) d_z).biUnion fun α ↦
    (substSlowFast h (monomial α (1 : R))).support

/-- Definitional formula for `manifoldInformedLibraryNoBias`. -/
theorem manifoldInformedLibraryNoBias_def (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    manifoldInformedLibraryNoBias h d_z =
      (denseMonomialExponentsNoBias (σ ⊕ τ) d_z).biUnion fun α ↦
        (substSlowFast h (monomial α (1 : R))).support :=
  rfl

/-- Membership characterization for `manifoldInformedLibraryNoBias`. -/
@[simp, grind =]
theorem mem_manifoldInformedLibraryNoBias {h : τ → MvPolynomial σ R} {d_z : ℕ} {β : σ →₀ ℕ} :
    β ∈ manifoldInformedLibraryNoBias h d_z ↔
      ∃ α : σ ⊕ τ →₀ ℕ,
        1 ≤ α.degree ∧ α.degree ≤ d_z ∧ β ∈ (substSlowFast h (monomial α (1 : R))).support := by
  simp [manifoldInformedLibraryNoBias_def, and_assoc]

/-- Monotonicity of `manifoldInformedLibraryNoBias h` in `d_z`. -/
theorem manifoldInformedLibraryNoBias_mono (h : τ → MvPolynomial σ R) :
    Monotone (manifoldInformedLibraryNoBias h) := by
  intro d₁ d₂ hle β hβ
  rw [mem_manifoldInformedLibraryNoBias] at hβ ⊢
  obtain ⟨α, h1, h2, hmem⟩ := hβ
  exact ⟨α, h1, h2.trans hle, hmem⟩

/-- `manifoldInformedLibraryNoBias h d_z` is a subset of `manifoldInformedLibrary h d_z`. -/
theorem manifoldInformedLibraryNoBias_subset (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    manifoldInformedLibraryNoBias h d_z ⊆ manifoldInformedLibrary h d_z := by
  intro β hβ
  rw [mem_manifoldInformedLibraryNoBias] at hβ
  obtain ⟨α, _, h2, hmem⟩ := hβ
  exact mem_manifoldInformedLibrary.2 ⟨α, h2, hmem⟩

/-- Support containment: if `p ∈ restrictTotalDegree (σ ⊕ τ) R d_z`, then the support of
`substSlowFast h p` is contained in `manifoldInformedLibrary h d_z`. -/
theorem support_substSlowFast_subset (h : τ → MvPolynomial σ R) {d_z : ℕ}
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z) :
    (substSlowFast h p).support ⊆ manifoldInformedLibrary h d_z := by
  rw [manifoldInformedLibrary_def]
  exact support_substSlowFast_subset_biUnion h _ fun α hα ↦
    mem_denseMonomialExponents.2 ((le_totalDegree hα).trans ((mem_restrictTotalDegree _ _ _).1 hp))

/-- Submodule containment: if `p ∈ restrictTotalDegree (σ ⊕ τ) R d_z`, then `substSlowFast h p`
belongs to `restrictSupport R (manifoldInformedLibrary h d_z : Set (σ →₀ ℕ))`. -/
theorem substSlowFast_mem_restrictSupport (h : τ → MvPolynomial σ R) {d_z : ℕ}
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z) :
    substSlowFast h p ∈ restrictSupport R (manifoldInformedLibrary h d_z : Set (σ →₀ ℕ)) :=
  (mem_restrictSupport_iff (R := R)).2 (Finset.coe_subset.2 (support_substSlowFast_subset h hp))

/-- Explicit expansion of `eval x (substSlowFast h p)` in `manifoldInformedLibrary h d_z` for
`p ∈ restrictTotalDegree (σ ⊕ τ) R d_z`. -/
theorem eval_substSlowFast_eq_sum (h : τ → MvPolynomial σ R) {d_z : ℕ}
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z) (x : σ → R) :
    eval x (substSlowFast h p) =
      ∑ β : manifoldInformedLibrary h d_z,
        (substSlowFast h p).coeff β.1 * eval x (monomial β.1 (1 : R)) :=
  eval_eq_sum_of_support_subset (support_substSlowFast_subset h hp) x

/-- Bias-free support containment: if `p ∈ restrictTotalDegree (σ ⊕ τ) R d_z` and `p.coeff 0 = 0`,
then `(substSlowFast h p).support ⊆ manifoldInformedLibraryNoBias h d_z`. -/
theorem support_substSlowFast_subset_noBias (h : τ → MvPolynomial σ R) {d_z : ℕ}
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z)
    (hp0 : p.coeff 0 = 0) :
    (substSlowFast h p).support ⊆ manifoldInformedLibraryNoBias h d_z := by
  rw [manifoldInformedLibraryNoBias_def]
  refine support_substSlowFast_subset_biUnion h _ fun α hα ↦ mem_denseMonomialExponentsNoBias.2 ?_
  refine ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hd ↦ ?_),
    (le_totalDegree hα).trans ((mem_restrictTotalDegree _ _ _).1 hp)⟩
  exact (mem_support_iff.1 hα) (((Finsupp.degree_eq_zero_iff α).1 hd) ▸ hp0)

/-- Bias-free submodule containment for `substSlowFast h p` when `p.coeff 0 = 0`. -/
theorem substSlowFast_mem_restrictSupport_noBias (h : τ → MvPolynomial σ R) {d_z : ℕ}
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z)
    (hp0 : p.coeff 0 = 0) :
    substSlowFast h p ∈
      restrictSupport R (manifoldInformedLibraryNoBias h d_z : Set (σ →₀ ℕ)) :=
  (mem_restrictSupport_iff (R := R)).2
    (Finset.coe_subset.2 (support_substSlowFast_subset_noBias h hp hp0))

/-- Explicit bias-free expansion of `eval x (substSlowFast h p)` when `p.coeff 0 = 0`. -/
theorem eval_substSlowFast_eq_sum_noBias (h : τ → MvPolynomial σ R) {d_z : ℕ}
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z)
    (hp0 : p.coeff 0 = 0) (x : σ → R) :
    eval x (substSlowFast h p) =
      ∑ β : manifoldInformedLibraryNoBias h d_z,
        (substSlowFast h p).coeff β.1 * eval x (monomial β.1 (1 : R)) :=
  eval_eq_sum_of_support_subset (support_substSlowFast_subset_noBias h hp hp0) x

end ManifoldInformedLibrary

/-! ### 2. Restricted Degree Scaling ($d_x = d_z d_y$) and Upper Bounds (Sections 3.3–3.4) -/

section DegreeScalingAndUpperBounds

variable {σ τ R : Type*} [CommSemiring R]

/-- Unconditional total-degree bound under slow–fast substitution: if `p.totalDegree ≤ d_z` and
every `h r` has `totalDegree ≤ d_y`, then `(substSlowFast h p).totalDegree ≤ d_z * max d_y 1`
(covering `d_y = 0` as well as `1 ≤ d_y`). -/
theorem totalDegree_substSlowFast_le {h : τ → MvPolynomial σ R} {p : MvPolynomial (σ ⊕ τ) R}
    {d_z d_y : ℕ} (hp : p.totalDegree ≤ d_z) (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    (substSlowFast h p).totalDegree ≤ d_z * max d_y 1 := by
  have hp_mem : p ∈ restrictTotalDegree (σ ⊕ τ) R d_z := (mem_restrictTotalDegree _ _ _).2 hp
  suffices ∀ q ∈ restrictTotalDegree (σ ⊕ τ) R d_z,
      (substSlowFast h q).totalDegree ≤ d_z * max d_y 1 from this p hp_mem
  intro q hq
  rw [substSlowFast_def]
  rw [restrictTotalDegree_eq_span] at hq
  induction hq using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨α, hα, rfl⟩ := hmem
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
    calc
      (∏ i ∈ α.support, Sum.elim X h i ^ α i).totalDegree
        ≤ ∑ i ∈ α.support, (Sum.elim X h i ^ α i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ α.support, α i * (Sum.elim X h i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
      _ ≤ ∑ i ∈ α.support, α i * max d_y 1 := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (α i) ?_
          rcases i with (s | r)
          · exact (totalDegree_monomial_le (Finsupp.single s 1) (1 : R)).trans (by simp)
          · exact (hh r).trans (le_max_left d_y 1)
      _ = α.degree * max d_y 1 := by rw [← Finset.sum_mul, Finsupp.degree_apply]
      _ ≤ d_z * max d_y 1 := Nat.mul_le_mul_right _ hα
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact (totalDegree_add _ _).trans (max_le ha hb)
  | smul c r _ hr => simpa only [map_smul] using (totalDegree_smul_le c _).trans hr

/-- Total-degree scaling $d_x = d_z d_y$ for `1 ≤ d_y`. -/
theorem totalDegree_substSlowFast_le_of_one_le {h : τ → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ τ) R} {d_z d_y : ℕ} (hd_y : 1 ≤ d_y) (hp : p.totalDegree ≤ d_z)
    (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    (substSlowFast h p).totalDegree ≤ d_z * d_y := by
  simpa [max_eq_left hd_y] using totalDegree_substSlowFast_le hp hh

/-- Unconditional total-degree bound for slow dynamics restricted to a polynomial slow manifold
`y = h(x)`: each component of `substSlowFast h ∘ f` has degree at most `d_z * max d_y 1`. -/
theorem restrictedDynamics_degree_le_max {n_x n_y d_z d_y : ℕ}
    {f : Fin n_x → MvPolynomial (Fin n_x ⊕ Fin n_y) ℝ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ}
    (hf : ∀ i, (f i).totalDegree ≤ d_z) (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    ∀ i, (substSlowFast h (f i)).totalDegree ≤ d_z * max d_y 1 :=
  fun i ↦ totalDegree_substSlowFast_le (hf i) hh

/-- Total-degree scaling $d_x = d_z d_y$ for dynamics restricted to a slow manifold of degree
`1 ≤ d_y`. -/
theorem restrictedDynamics_degree_le {n_x n_y d_z d_y : ℕ}
    {f : Fin n_x → MvPolynomial (Fin n_x ⊕ Fin n_y) ℝ}
    {h : Fin n_y → MvPolynomial (Fin n_x) ℝ} (hd_y : 1 ≤ d_y)
    (hf : ∀ i, (f i).totalDegree ≤ d_z) (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    ∀ i, (substSlowFast h (f i)).totalDegree ≤ d_z * d_y :=
  fun i ↦ totalDegree_substSlowFast_le_of_one_le hd_y (hf i) hh

section UpperInclusions

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Unconditional upper inclusion (covering `d_y = 0` as well as `1 ≤ d_y`): every exponent in
`manifoldInformedLibrary h d_z` lies in `denseMonomialExponents σ (d_z * max d_y 1)`. -/
theorem manifoldInformedLibrary_subset_dense_max {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    manifoldInformedLibrary h d_z ⊆ denseMonomialExponents σ (d_z * max d_y 1) := by
  intro β hβ
  obtain ⟨α, hα, hmem⟩ := mem_manifoldInformedLibrary.1 hβ
  have hmon : (monomial α (1 : R)).totalDegree ≤ d_z :=
    (totalDegree_monomial_le α (1 : R)).trans
      (by simpa [Finsupp.sum, Finsupp.degree_apply] using hα)
  exact mem_denseMonomialExponents.2
    ((le_totalDegree hmem).trans (totalDegree_substSlowFast_le hmon hh))

/-- Constant-manifold boundary case (`d_y = 0`): if every `h r` is constant (`totalDegree = 0`),
then `manifoldInformedLibrary h d_z ⊆ denseMonomialExponents σ d_z`. -/
theorem manifoldInformedLibrary_subset_dense_zero {h : τ → MvPolynomial σ R} {d_z : ℕ}
    (hh : ∀ r, (h r).totalDegree = 0) :
    manifoldInformedLibrary h d_z ⊆ denseMonomialExponents σ d_z := by
  simpa using manifoldInformedLibrary_subset_dense_max (d_y := 0) (fun r ↦ (hh r).le)

/-- Inclusion of `manifoldInformedLibrary h d_z` inside the dense manifold-aware exponent set of
degree `d_z * d_y` when `1 ≤ d_y` and `∀ r, (h r).totalDegree ≤ d_y`. -/
theorem manifoldInformedLibrary_subset_dense {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    manifoldInformedLibrary h d_z ⊆ denseMonomialExponents σ (d_z * d_y) := by
  simpa [max_eq_left hd_y] using manifoldInformedLibrary_subset_dense_max hh

/-- Upper bound $\bar{\ell}_x \le \ell_x(|σ|, d_z d_y)$ comparing the manifold-informed library
size to the dense manifold-aware library size. -/
theorem card_manifoldInformedLibrary_le {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hh : ∀ r, (h r).totalDegree ≤ d_y) :
    (manifoldInformedLibrary h d_z).card ≤ denseLibrarySize (Fintype.card σ) (d_z * d_y) := by
  rw [← card_denseMonomialExponents]
  exact Finset.card_le_card (manifoldInformedLibrary_subset_dense hd_y hh)

/-- Unconditional bias-free upper inclusion when every `h r` has zero constant term. -/
theorem manifoldInformedLibraryNoBias_subset_dense_max {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hh : ∀ r, (h r).totalDegree ≤ d_y) (hh0 : ∀ r, (h r).coeff 0 = 0) :
    manifoldInformedLibraryNoBias h d_z ⊆ denseMonomialExponentsNoBias σ (d_z * max d_y 1) := by
  intro β hβ
  obtain ⟨α, h1, h2, hmem⟩ := mem_manifoldInformedLibraryNoBias.1 hβ
  have hβ_deg : β.degree ≤ d_z * max d_y 1 :=
    mem_denseMonomialExponents.1 (manifoldInformedLibrary_subset_dense_max hh
      (manifoldInformedLibraryNoBias_subset h d_z hβ))
  refine mem_denseMonomialExponentsNoBias.2 ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hd ↦ ?_),
    hβ_deg⟩
  have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).1 hd
  have hα0 : α ≠ 0 := fun hzero ↦ by simp [hzero] at h1
  have hcoeff0 : (substSlowFast h (monomial α (1 : R))).coeff 0 = 0 := by
    rw [coeff_zero_substSlowFast hh0, coeff_monomial]
    exact ite_eq_right fun h ↦ absurd h hα0
  exact (mem_support_iff.1 hmem) (hβ0 ▸ hcoeff0)

/-- Bias-free inclusion of `manifoldInformedLibraryNoBias h d_z` inside
`denseMonomialExponentsNoBias σ (d_z * d_y)` when `1 ≤ d_y`, `∀ r, (h r).totalDegree ≤ d_y`, and
`∀ r, (h r).coeff 0 = 0`. -/
theorem manifoldInformedLibraryNoBias_subset_dense {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hh : ∀ r, (h r).totalDegree ≤ d_y) (hh0 : ∀ r, (h r).coeff 0 = 0) :
    manifoldInformedLibraryNoBias h d_z ⊆ denseMonomialExponentsNoBias σ (d_z * d_y) := by
  simpa [max_eq_left hd_y] using manifoldInformedLibraryNoBias_subset_dense_max hh hh0

/-- Bias-free upper bound $\bar{\ell}_x^{\mathrm{nb}} \le \ell_x^{\mathrm{nb}}(|σ|, d_z d_y)$ when
every component `h r` has zero constant term. -/
theorem card_manifoldInformedLibraryNoBias_le {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hh : ∀ r, (h r).totalDegree ≤ d_y) (hh0 : ∀ r, (h r).coeff 0 = 0) :
    (manifoldInformedLibraryNoBias h d_z).card ≤
      denseLibrarySizeNoBias (Fintype.card σ) (d_z * d_y) := by
  rw [← card_denseMonomialExponentsNoBias]
  exact Finset.card_le_card (manifoldInformedLibraryNoBias_subset_dense hd_y hh hh0)

end UpperInclusions

end DegreeScalingAndUpperBounds

/-! ### 3. Universal Lower Bound (`\eqref{eq:bound}`, Section 3.5) and General-$d_y$ Sharpness -/

section LowerBoundsAndSharpness

/-- Pure-slow monomial containment: over any nontrivial semiring `R`, every slow exponent of degree
at most `d_z` belongs to `manifoldInformedLibrary h d_z`. -/
theorem denseMonomialExponents_subset_manifoldInformedLibrary {σ τ R : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] [CommSemiring R] [Nontrivial R]
    (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    denseMonomialExponents σ d_z ⊆ manifoldInformedLibrary h d_z := by
  intro β hβ
  refine mem_manifoldInformedLibrary.2
    ⟨Finsupp.mapDomain Sum.inl β, by simpa using mem_denseMonomialExponents.1 hβ, ?_⟩
  rw [substSlowFast_monomial_mapDomain_inl]
  simp

/-- The zero multi-index (constant monomial `1`) belongs to `manifoldInformedLibrary h d_z`. -/
theorem zero_mem_manifoldInformedLibrary {σ τ R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [CommSemiring R] [Nontrivial R]
    (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    (0 : σ →₀ ℕ) ∈ manifoldInformedLibrary h d_z :=
  denseMonomialExponents_subset_manifoldInformedLibrary h d_z
    (zero_mem_denseMonomialExponents σ d_z)

/-- Bias-free pure-slow monomial containment over any nontrivial semiring `R`. -/
theorem denseMonomialExponentsNoBias_subset_manifoldInformedLibraryNoBias {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [CommSemiring R] [Nontrivial R]
    (h : τ → MvPolynomial σ R) (d_z : ℕ) :
    denseMonomialExponentsNoBias σ d_z ⊆ manifoldInformedLibraryNoBias h d_z := by
  intro β hβ
  have hβ' := mem_denseMonomialExponentsNoBias.1 hβ
  refine mem_manifoldInformedLibraryNoBias.2
    ⟨Finsupp.mapDomain Sum.inl β, by simpa using hβ'.1, by simpa using hβ'.2, ?_⟩
  rw [substSlowFast_monomial_mapDomain_inl]
  simp

private lemma degree_nsmul_degLex_degree {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ]
    [CommSemiring R] (f : MvPolynomial σ R) (k : ℕ) :
    (k • (MonomialOrder.degLex (σ := σ)).degree f).degree = k * f.totalDegree := by
  rw [map_nsmul, smul_eq_mul, MvPolynomial.degree_degLexDegree]

private lemma nsmul_degLex_degree_mem_subst_pow_support {σ τ R : Type*} [LinearOrder σ]
    [WellFoundedGT σ] [CommRing R] [IsDomain R] (h : τ → MvPolynomial σ R)
    {d_y : ℕ} (hd_y : 1 ≤ d_y) {r : τ} (hr : (h r).totalDegree = d_y) (k : ℕ) :
    k • (MonomialOrder.degLex (σ := σ)).degree (h r) ∈
      (substSlowFast h (monomial (Finsupp.single (Sum.inr r) k) (1 : R))).support := by
  have hr_ne : h r ≠ 0 := by
    intro hz
    rw [hz, totalDegree_zero] at hr
    omega
  have hsubst : substSlowFast h (monomial (Finsupp.single (Sum.inr r) k) (1 : R)) = h r ^ k := by
    rw [← X_pow_eq_monomial, map_pow, substSlowFast_X_inr]
  rw [hsubst, ← (MonomialOrder.degLex (σ := σ)).degree_pow (h r) k]
  exact MonomialOrder.degLex.degree_mem_support (pow_ne_zero k hr_ne)

/-- Leading deglex exponents of powers `h r ^ k` (`k ≤ d_z`) belong to
`manifoldInformedLibrary h d_z`. -/
theorem nsmul_degLex_degree_mem_manifoldInformedLibrary {σ τ R : Type*} [Fintype σ]
    [LinearOrder σ] [Fintype τ] [DecidableEq τ] [CommRing R] [IsDomain R]
    {h : τ → MvPolynomial σ R} {d_z d_y : ℕ} (hd_y : 1 ≤ d_y)
    {r : τ} (hr : (h r).totalDegree = d_y) {k : ℕ} (hk : k ≤ d_z) :
    k • (MonomialOrder.degLex (σ := σ)).degree (h r) ∈ manifoldInformedLibrary h d_z :=
  mem_manifoldInformedLibrary.2 ⟨Finsupp.single (Sum.inr r) k, by simpa using hk,
    nsmul_degLex_degree_mem_subst_pow_support h hd_y hr k⟩

/-- Leading deglex exponents of powers `h r ^ k` (`1 ≤ k ≤ d_z`) belong to
`manifoldInformedLibraryNoBias h d_z`. -/
theorem nsmul_degLex_degree_mem_manifoldInformedLibraryNoBias {σ τ R : Type*} [Fintype σ]
    [LinearOrder σ] [Fintype τ] [DecidableEq τ] [CommRing R] [IsDomain R]
    {h : τ → MvPolynomial σ R} {d_z d_y : ℕ} (hd_y : 1 ≤ d_y)
    {r : τ} (hr : (h r).totalDegree = d_y) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d_z) :
    k • (MonomialOrder.degLex (σ := σ)).degree (h r) ∈ manifoldInformedLibraryNoBias h d_z :=
  mem_manifoldInformedLibraryNoBias.2 ⟨Finsupp.single (Sum.inr r) k,
    by simpa using hk1, by simpa using hk2, nsmul_degLex_degree_mem_subst_pow_support h hd_y hr k⟩

private lemma card_add_sub_div_le_of_degLex
    {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    {A E : Finset (σ →₀ ℕ)} {f : MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hf : f.totalDegree = d_y)
    (hA_deg : ∀ β ∈ A, β.degree ≤ d_z) (hA_sub : A ⊆ E)
    (h_mem : ∀ k, 1 ≤ k → k ≤ d_z → k • (MonomialOrder.degLex (σ := σ)).degree f ∈ E) :
    A.card + (d_z - d_z / d_y) ≤ E.card := by
  classical
  let K := Finset.Icc (d_z / d_y + 1) d_z
  let B := K.image (fun k ↦ k • (MonomialOrder.degLex (σ := σ)).degree f)
  have hB_sub : B ⊆ E := by
    rintro _ hβ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hβ
    exact h_mem k (le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.1 hk).1) (Finset.mem_Icc.1 hk).2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro β hβA hβB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hβB
    have h1 : (k • (MonomialOrder.degLex (σ := σ)).degree f).degree ≤ d_z := hA_deg _ hβA
    rw [degree_nsmul_degLex_degree, hf] at h1
    have hgt : d_z < k * d_y := (Nat.div_lt_iff_lt_mul hd_y).1
      (Nat.lt_of_succ_le (Finset.mem_Icc.1 hk).1)
    omega
  have hinj : Set.InjOn (fun k : ℕ ↦ k • (MonomialOrder.degLex (σ := σ)).degree f) K := by
    intro k₁ _ k₂ _ heq
    have hdeg := congrArg Finsupp.degree heq
    rw [degree_nsmul_degLex_degree, degree_nsmul_degLex_degree, hf] at hdeg
    exact Nat.eq_of_mul_eq_mul_right hd_y hdeg
  have hB_card : B.card = d_z - d_z / d_y := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    have hdiv : d_z / d_y ≤ d_z := Nat.div_le_self d_z d_y
    omega
  rw [← hB_card, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset hA_sub hB_sub)

section LowerBounds

variable {σ τ R : Type*} [Fintype σ] [DecidableEq σ]
  [Fintype τ] [DecidableEq τ] [CommRing R] [IsDomain R]

/-- **Universal lower bound (`\eqref{eq:bound}`) in existential form**: if `1 ≤ d_y` and some
manifold component `h r` has `totalDegree = d_y`, then
`denseLibrarySize (Fintype.card σ) d_z + (d_z - d_z / d_y) ≤ (manifoldInformedLibrary h d_z).card`.
-/
theorem le_card_manifoldInformedLibrary_of_exists {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hr : ∃ r : τ, (h r).totalDegree = d_y) :
    denseLibrarySize (Fintype.card σ) d_z + (d_z - d_z / d_y) ≤
      (manifoldInformedLibrary h d_z).card := by
  let instLO : LinearOrder σ :=
    LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨r, hdeg⟩ := hr
  rw [← card_denseMonomialExponents σ d_z]
  exact card_add_sub_div_le_of_degLex hd_y hdeg
    (fun β hβ ↦ mem_denseMonomialExponents.1 hβ)
    (denseMonomialExponents_subset_manifoldInformedLibrary h d_z)
    (fun k _ hk2 ↦ mem_manifoldInformedLibrary.2
      ⟨Finsupp.single (Sum.inr r) k, by simpa using hk2,
        nsmul_degLex_degree_mem_subst_pow_support h hd_y hdeg k⟩)

/-- **Universal lower bound (`\eqref{eq:bound}`)**: for nonempty `τ` and
`d_y = Finset.univ.sup (fun r ↦ (h r).totalDegree)` with `1 ≤ d_y`,
$\bar{\ell}_x \ge \ell_x(|σ|, d_z) + d_z - \lfloor d_z / d_y \rfloor$. -/
theorem le_card_manifoldInformedLibrary [Nonempty τ] (h : τ → MvPolynomial σ R) (d_z : ℕ)
    {d_y : ℕ} (hd_y_eq : d_y = Finset.univ.sup (fun r ↦ (h r).totalDegree)) (hd_y : 1 ≤ d_y) :
    denseLibrarySize (Fintype.card σ) d_z + (d_z - d_z / d_y) ≤
      (manifoldInformedLibrary h d_z).card := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset τ) Finset.univ_nonempty
    (fun r ↦ (h r).totalDegree)
  exact le_card_manifoldInformedLibrary_of_exists hd_y ⟨r, hr.symm.trans hd_y_eq.symm⟩

/-- **Bias-free universal lower bound in existential form**. -/
theorem le_card_manifoldInformedLibraryNoBias_of_exists {h : τ → MvPolynomial σ R} {d_z d_y : ℕ}
    (hd_y : 1 ≤ d_y) (hr : ∃ r : τ, (h r).totalDegree = d_y) :
    denseLibrarySizeNoBias (Fintype.card σ) d_z + (d_z - d_z / d_y) ≤
      (manifoldInformedLibraryNoBias h d_z).card := by
  let instLO : LinearOrder σ :=
    LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨r, hdeg⟩ := hr
  rw [← card_denseMonomialExponentsNoBias σ d_z]
  exact card_add_sub_div_le_of_degLex hd_y hdeg
    (fun β hβ ↦ (mem_denseMonomialExponentsNoBias.1 hβ).2)
    (denseMonomialExponentsNoBias_subset_manifoldInformedLibraryNoBias h d_z)
    (fun k hk1 hk2 ↦ mem_manifoldInformedLibraryNoBias.2
      ⟨Finsupp.single (Sum.inr r) k, by simpa using hk1, by simpa using hk2,
        nsmul_degLex_degree_mem_subst_pow_support h hd_y hdeg k⟩)

/-- **Bias-free universal lower bound (`\eqref{eq:bound}`)**: for nonempty `τ` and
`d_y = Finset.univ.sup (fun r ↦ (h r).totalDegree)` with `1 ≤ d_y`,
$\bar{\ell}_x^{\mathrm{nb}} \ge \ell_x^{\mathrm{nb}}(|σ|, d_z) + d_z - \lfloor d_z / d_y \rfloor$.
-/
theorem le_card_manifoldInformedLibraryNoBias [Nonempty τ] (h : τ → MvPolynomial σ R) (d_z : ℕ)
    {d_y : ℕ} (hd_y_eq : d_y = Finset.univ.sup (fun r ↦ (h r).totalDegree)) (hd_y : 1 ≤ d_y) :
    denseLibrarySizeNoBias (Fintype.card σ) d_z + (d_z - d_z / d_y) ≤
      (manifoldInformedLibraryNoBias h d_z).card := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset τ) Finset.univ_nonempty
    (fun r ↦ (h r).totalDegree)
  exact le_card_manifoldInformedLibraryNoBias_of_exists hd_y ⟨r, hr.symm.trans hd_y_eq.symm⟩

end LowerBounds

private lemma finOne_sum_finsupp_eq (α : Fin 1 ⊕ Fin 1 →₀ ℕ) :
    α = Finsupp.single (Sum.inl (0 : Fin 1)) (α (Sum.inl 0)) +
      Finsupp.single (Sum.inr (0 : Fin 1)) (α (Sum.inr 0)) := by
  ext (i | i) <;> fin_cases i <;> simp

private lemma monomial_fin_one_subst (d_y i j : ℕ) :
    substSlowFast (fun _ : Fin 1 ↦ (X (0 : Fin 1) ^ d_y : MvPolynomial (Fin 1) ℝ))
      (monomial (Finsupp.single (Sum.inl (0 : Fin 1)) i +
        Finsupp.single (Sum.inr (0 : Fin 1)) j) (1 : ℝ)) =
      monomial (Finsupp.single (0 : Fin 1) (i + d_y * j)) (1 : ℝ) := by
  rw [← one_mul (1 : ℝ), ← monomial_mul_monomial]
  simp only [map_mul, substSlowFast_def, aeval_monomial, map_one, one_mul,
    Finsupp.prod_single_index, pow_zero, Sum.elim_inl, Sum.elim_inr]
  rw [← pow_mul, ← pow_add, X_pow_eq_monomial]

private lemma monomial_fin_one_mem_iff (d_y : ℕ) (α : Fin 1 ⊕ Fin 1 →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    β ∈ (substSlowFast (fun _ : Fin 1 ↦ (X (0 : Fin 1) ^ d_y : MvPolynomial (Fin 1) ℝ))
        (monomial α (1 : ℝ))).support ↔
      β = Finsupp.single (0 : Fin 1) (α (Sum.inl 0) + d_y * α (Sum.inr 0)) := by
  conv_lhs => rw [finOne_sum_finsupp_eq α, monomial_fin_one_subst]
  simp [support_monomial, one_ne_zero]

/-- **General-$d_y$ sharpness of `\eqref{eq:bound}`**: for every manifold degree `1 ≤ d_y`, the
monomial slow manifold `h(x) = x^{d_y}` at `d_z = 1` attains exact equality in the universal lower
bound: `denseLibrarySize 1 1 + (1 - 1 / d_y) = (manifoldInformedLibrary h 1).card`. -/
theorem sharpness_manifoldInformedLibrary_monomial_fin_one {d_y : ℕ} (hd_y : 1 ≤ d_y) :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ X 0 ^ d_y
    denseLibrarySize 1 1 + (1 - 1 / d_y) = (manifoldInformedLibrary h 1).card := by
  dsimp only
  have hset : manifoldInformedLibrary
      (fun _ : Fin 1 ↦ (X (0 : Fin 1) ^ d_y : MvPolynomial (Fin 1) ℝ)) 1 =
      ({0, 1, d_y} : Finset ℕ).image (Finsupp.single (0 : Fin 1)) := by
    ext β
    simp only [mem_manifoldInformedLibrary, monomial_fin_one_mem_iff, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hdeg : α.degree = α (Sum.inl 0) + α (Sum.inr 0) := by
        rw [Finsupp.degree_eq_sum]; simp [Fintype.sum_sum_type]
      have hle : α (Sum.inl 0) + α (Sum.inr 0) ≤ 1 := hdeg ▸ hα
      have hcases : (α (Sum.inl 0) = 0 ∧ α (Sum.inr 0) = 0) ∨
          (α (Sum.inl 0) = 1 ∧ α (Sum.inr 0) = 0) ∨
          (α (Sum.inl 0) = 0 ∧ α (Sum.inr 0) = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, Or.inl rfl, by simp [h1, h2]⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by simp [h1, h2]⟩
      · exact ⟨d_y, Or.inr (Or.inr rfl), by simp [h1, h2]⟩
    · rintro ⟨k, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 1, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inr 0) 1, by simp, by simp⟩
  rw [hset, Finset.card_image_of_injective _ (Finsupp.single_injective 0),
    denseLibrarySize_eq_choose 1 1]
  have hch : (1 + 1).choose 1 = 2 := by decide
  rw [hch]
  rcases eq_or_lt_of_le hd_y with rfl | hgt
  · simp
  · have hdiv : 1 / d_y = 0 := Nat.div_eq_of_lt hgt
    have h01 : (0 : ℕ) ∉ ({1, d_y} : Finset ℕ) := by simp; omega
    have h1d : (1 : ℕ) ∉ ({d_y} : Finset ℕ) := by simp; omega
    rw [hdiv, Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h1d,
      Finset.card_singleton]

/-- **General-$d_y$ bias-free sharpness of `\eqref{eq:bound}`**: for every manifold degree
`1 ≤ d_y`, `h(x) = x^{d_y}` at `d_z = 1` attains exact equality in the bias-free lower bound:
`denseLibrarySizeNoBias 1 1 + (1 - 1 / d_y) = (manifoldInformedLibraryNoBias h 1).card`. -/
theorem sharpness_manifoldInformedLibraryNoBias_monomial_fin_one {d_y : ℕ} (hd_y : 1 ≤ d_y) :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ X 0 ^ d_y
    denseLibrarySizeNoBias 1 1 + (1 - 1 / d_y) = (manifoldInformedLibraryNoBias h 1).card := by
  dsimp only
  have hset : manifoldInformedLibraryNoBias
      (fun _ : Fin 1 ↦ (X (0 : Fin 1) ^ d_y : MvPolynomial (Fin 1) ℝ)) 1 =
      ({1, d_y} : Finset ℕ).image (Finsupp.single (0 : Fin 1)) := by
    ext β
    simp only [mem_manifoldInformedLibraryNoBias, monomial_fin_one_mem_iff, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨α, h1, h2, rfl⟩
      have hdeg : α.degree = α (Sum.inl 0) + α (Sum.inr 0) := by
        rw [Finsupp.degree_eq_sum]; simp [Fintype.sum_sum_type]
      have hsum : α (Sum.inl 0) + α (Sum.inr 0) = 1 := by omega
      have hcases : (α (Sum.inl 0) = 1 ∧ α (Sum.inr 0) = 0) ∨
          (α (Sum.inl 0) = 0 ∧ α (Sum.inr 0) = 1) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨1, Or.inl rfl, by simp [ha, hb]⟩
      · exact ⟨d_y, Or.inr rfl, by simp [ha, hb]⟩
    · rintro ⟨k, rfl | rfl, rfl⟩
      · exact ⟨Finsupp.single (Sum.inl 0) 1, by simp, by simp, by simp⟩
      · exact ⟨Finsupp.single (Sum.inr 0) 1, by simp, by simp, by simp⟩
  rw [hset, Finset.card_image_of_injective _ (Finsupp.single_injective 0),
    denseLibrarySizeNoBias_eq_choose_sub_one 1 1]
  have hch : (1 + 1).choose 1 - 1 = 1 := by decide
  rw [hch]
  rcases eq_or_lt_of_le hd_y with rfl | hgt
  · simp
  · have hdiv : 1 / d_y = 0 := Nat.div_eq_of_lt hgt
    have h1d : (1 : ℕ) ∉ ({d_y} : Finset ℕ) := by simp; omega
    rw [hdiv, Finset.card_insert_of_notMem h1d, Finset.card_singleton]

end LowerBoundsAndSharpness

end Papers.arxiv_2507_00747
