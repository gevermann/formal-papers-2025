module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2506_17102.BiorthogonalBasis
public import Papers.arxiv_2506_17102.BoundaryCompleteness
public import Papers.arxiv_2506_17102.Lemma1

/-!
# Theorem 1: Necessary Condition for the Basis Property of Dirac Root Function Systems

Formalization of **Theorem 1** (lines 492–561) and its application to the two-point boundary
value problem of **Remark 1** (lines 567–575, equation `(31)`) from Alexander Makin,
*"On a necessary condition of convergence of spectral expansions corresponding to the Dirac
operators"* (`arXiv:2506.17102v1`):

* **Asymptotic eigenfunction index threshold (`eventually_isEigenfunction_of_finite_associated`)**:
  combining Condition 1 (`IsRootFunction P Q (lam n) (y n)`), Condition 2
  (`IsAdjointRootFunction P Q (lam n) (z n)`), and Condition 3 (only finitely many associated
  functions in $\{\mathbf{y}_n\}$ and $\{\mathbf{z}_n\}$) together with biorthogonality
  $\langle \mathbf{y}_n, \mathbf{z}_k \rangle = \delta_{n,k}$ implies that for all sufficiently
  large $n \ge n_0$, $\mathbf{y}_n$ is an eigenfunction of $\mathbb{L}$ at $\lambda_n$ and
  $\mathbf{z}_n$ is an eigenfunction of $\mathbb{L}^*$ at $\bar{\lambda}_n$.
* **Unboundedness of rank-one spectral projections (`frequently_norm_rankOneOp_ge`,
  `limsup_norm_rankOneOp_eq_top`)**: combining `lemma1_uniform`, equation `(30)`
  (`rankOneOp_norm_ge_mul_div_two_sqrt_two`), and Condition 4
  ($\overline{\lim}_{n \to \infty} |\mathrm{Im}\,\lambda_n| = \infty$) proves
  $\overline{\lim}_{n \to \infty} \|\mathfrak{P}_n\| = \infty$ for
  $\mathfrak{P}_n = \mathbf{y}_n \mathbf{z}_n$.
* **Theorem 1 (`theorem1`, `theorem1_schauderBasis`, `theorem1_generalized`)**: any complete and
  minimal root function system $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ of $\mathbb{L}$ with
  biorthogonal adjoint root system $\{\mathbf{z}_n\}_{n \in \mathbb{N}}$, finitely many
  associated functions, and $\overline{\lim}_{n \to \infty} |\mathrm{Im}\,\lambda_n| = \infty$ is
  not a Schauder basis of $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$.
* **Concrete BVP corollary (`bvpEigenvec_not_isSchauderBasis`,
  `bvpEigenvec_not_exists_schauderBasis`)**: instantiation of Theorem 1 on the concrete
  non-selfadjoint Dirac two-point boundary value problem of `BoundaryExample` and
  `BoundaryCompleteness`, confirming both joint satisfiability of all hypotheses and failure of
  the Schauder basis property.

## Main declarations

* `eventually_isEigenfunction_of_finite_associated`: tail eigenfunction extraction from
  finitely many associated root functions.
* `frequently_norm_rankOneOp_ge`, `limsup_norm_rankOneOp_eq_top`: divergence of
  $\overline{\lim}_{n \to \infty} \|\mathbf{y}_n \mathbf{z}_n\|$.
* `theorem1_generalized`, `theorem1`, `theorem1_schauderBasis`: Theorem 1 of `arXiv:2506.17102v1`.
* `bvpEigenvec_not_isSchauderBasis`, `bvpEigenvec_not_exists_schauderBasis`: application of
  Theorem 1 to the concrete two-point Dirac BVP of Remark 1.

## Source correspondence

* `Makin_arXiv-25.tex`, Section 2, Theorem 1 and proof (lines
  492–561): Conditions 1–4, tail eigenfunction extraction ($n > n_0$), rank-one operator
  $\mathfrak{P}_n = \mathbf{y}_n \mathbf{z}_n$, $\overline{\lim}_{n \to \infty} \|\mathfrak{P}_n\|
  = \infty$, Banach–Steinhaus resonance divergence, and non-basis conclusion.
* `Makin_arXiv-25.tex`, Section 2, Remark 1 (lines 567–575,
  equation `(31)`): two-point boundary value problems satisfying all conditions of Theorem 1.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_17102/ErrataCounterexample.lean`
regarding the unweighted $W_1^1[0, \pi]$ norm bound in equations `(3)` and `(3^*)` of Lemma 1.
Theorem 1 requires only the uniform $o(1)$ decay of the remainders and holds unconditionally.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Tail eigenfunction extraction from Condition 3 -/

private lemma injective_of_biorthogonal_left {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z) : Function.Injective y := by
  intro m n hmn
  by_contra hne
  have h1 := hb.self m
  rw [hmn, hb.of_ne (n := n) (k := m) (Ne.symm hne)] at h1
  exact zero_ne_one h1

private lemma injective_of_biorthogonal_right {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z) : Function.Injective z :=
  injective_of_biorthogonal_left hb.symm

private lemma finite_indices_of_finite_range_inter {α : Type*} {f : ℕ → α}
    (hf : Function.Injective f) {S : Set α} (hfin : (Set.range f ∩ S).Finite) :
    {n : ℕ | f n ∈ S}.Finite := by
  have hsub : f '' {n : ℕ | f n ∈ S} ⊆ Set.range f ∩ S := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨⟨n, rfl⟩, hn⟩
  exact (hfin.subset hsub).of_finite_image hf.injOn

/-- Combining Condition 1, Condition 2, Condition 3 (only finitely many associated functions in
$\{\mathbf{y}_n\}$ and $\{\mathbf{z}_n\}$), and biorthogonality, there exists $n_0 \in \mathbb{N}$
such that for all $n \ge n_0$, $\mathbf{y}_n$ is an eigenfunction of $\mathbb{L}$ at $\lambda_n$
and $\mathbf{z}_n$ is an eigenfunction of $\mathbb{L}^*$ at $\bar{\lambda}_n$. -/
theorem eventually_isEigenfunction_of_finite_associated {P Q : ℝ → ℂ}
    {lam : ℕ → ℂ} {y z : ℕ → DiracHilbert}
    (hy_root : ∀ n, IsRootFunction P Q (lam n) (y n))
    (hz_root : ∀ n, IsAdjointRootFunction P Q (lam n) (z n))
    (hb : IsBiorthogonalSystem y z)
    (hy_fin : (Set.range y ∩ {w | ∃ μ, IsAssociatedFunction P Q μ w}).Finite)
    (hz_fin : (Set.range z ∩ {w | ∃ μ, IsAdjointAssociatedFunction P Q μ w}).Finite) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      IsEigenfunction P Q (lam n) (y n) ∧ IsAdjointEigenfunction P Q (lam n) (z n) := by
  have hy_idx_fin : {n : ℕ | ∃ μ, IsAssociatedFunction P Q μ (y n)}.Finite :=
    finite_indices_of_finite_range_inter (injective_of_biorthogonal_left hb) hy_fin
  have hz_idx_fin : {n : ℕ | ∃ μ, IsAdjointAssociatedFunction P Q μ (z n)}.Finite :=
    finite_indices_of_finite_range_inter (injective_of_biorthogonal_right hb) hz_fin
  have hunion_fin : ({n : ℕ | ∃ μ, IsAssociatedFunction P Q μ (y n)} ∪
      {n : ℕ | ∃ μ, IsAdjointAssociatedFunction P Q μ (z n)}).Finite :=
    hy_idx_fin.union hz_idx_fin
  obtain ⟨N, hN⟩ := hunion_fin.bddAbove
  refine ⟨N + 1, fun n hn ↦ ⟨?_, ?_⟩⟩
  · refine (hy_root n).isEigenfunction_of_not_isAssociatedFunction fun hassoc ↦ ?_
    have hmem : n ∈ {k : ℕ | ∃ μ, IsAssociatedFunction P Q μ (y k)} ∪
        {k : ℕ | ∃ μ, IsAdjointAssociatedFunction P Q μ (z k)} :=
      Or.inl ⟨lam n, hassoc⟩
    have := hN hmem
    omega
  · refine (hz_root n).isEigenfunction_of_not_isAssociatedFunction fun hassoc ↦ ?_
    have hmem : n ∈ {k : ℕ | ∃ μ, IsAssociatedFunction P Q μ (y k)} ∪
        {k : ℕ | ∃ μ, IsAdjointAssociatedFunction P Q μ (z k)} :=
      Or.inr ⟨lam n, hassoc⟩
    have := hN hmem
    omega

/-! ### Unboundedness of the rank-one projection norms $\|\mathfrak{P}_n\|$ -/

private lemma frequently_abs_im_ge_of_limsup_eq_top {lam : ℕ → ℂ}
    (hlim : Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop = ⊤) (K : ℝ) :
    ∃ᶠ n in atTop, K ≤ |Complex.im (lam n)| := by
  have hlt : (K : EReal) < Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop := by
    rw [hlim]
    exact EReal.coe_lt_top K
  exact (Filter.frequently_lt_of_lt_limsup
    (u := fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) (by isBoundedDefault) hlt).mono
      fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le

/-- Under the hypotheses of Theorem 1, the operator norms $\|\mathfrak{P}_n\| = \|\mathbf{y}_n
\mathbf{z}_n\|$ are frequently arbitrarily large as $n \to \infty$. -/
theorem frequently_norm_rankOneOp_ge {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {lam : ℕ → ℂ} {y z : ℕ → DiracHilbert}
    (hy_root : ∀ n, IsRootFunction P Q (lam n) (y n))
    (hz_root : ∀ n, IsAdjointRootFunction P Q (lam n) (z n))
    (hb : IsBiorthogonalSystem y z)
    (hy_fin : (Set.range y ∩ {w | ∃ μ, IsAssociatedFunction P Q μ w}).Finite)
    (hz_fin : (Set.range z ∩ {w | ∃ μ, IsAdjointAssociatedFunction P Q μ w}).Finite)
    (hlim : Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop = ⊤)
    (M : ℝ) :
    ∃ᶠ n in atTop, M ≤ ‖rankOneOp (y n) (z n)‖ := by
  obtain ⟨n₀, hn₀⟩ :=
    eventually_isEigenfunction_of_finite_associated hy_root hz_root hb hy_fin hz_fin
  let M' : ℝ := max 1 (M * (2 * Real.sqrt 2))
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K, _, hK⟩ := lemma1_uniform hP hQ hM'
  have hfreq_im : ∃ᶠ n in atTop, K ≤ |Complex.im (lam n)| :=
    frequently_abs_im_ge_of_limsup_eq_top hlim K
  have hfreq_both := hfreq_im.and_eventually (Filter.eventually_ge_atTop n₀)
  refine hfreq_both.mono fun n ⟨him, hn⟩ ↦ ?_
  obtain ⟨hyn, hzn⟩ := hn₀ n hn
  have hprod : M' ≤ ‖y n‖ * ‖z n‖ :=
    hK (lam n) (y n) (z n) him hyn.isDiracSolution hzn.isDiracSolution (hb.self n)
  have hden : 0 < 2 * Real.sqrt 2 := by positivity
  calc M = (M * (2 * Real.sqrt 2)) / (2 * Real.sqrt 2) := by
          rw [mul_div_cancel_right₀ _ hden.ne']
    _ ≤ M' / (2 * Real.sqrt 2) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hden.le
    _ ≤ ‖y n‖ * ‖z n‖ / (2 * Real.sqrt 2) :=
          div_le_div_of_nonneg_right hprod hden.le
    _ ≤ ‖rankOneOp (y n) (z n)‖ :=
          rankOneOp_norm_ge_mul_div_two_sqrt_two (y n) (z n)

/-- Under the hypotheses of Theorem 1,
$\overline{\lim}_{n \to \infty} \|\mathfrak{P}_n\| = \infty$ for
$\mathfrak{P}_n = \mathbf{y}_n \mathbf{z}_n$. -/
theorem limsup_norm_rankOneOp_eq_top {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {lam : ℕ → ℂ} {y z : ℕ → DiracHilbert}
    (hy_root : ∀ n, IsRootFunction P Q (lam n) (y n))
    (hz_root : ∀ n, IsAdjointRootFunction P Q (lam n) (z n))
    (hb : IsBiorthogonalSystem y z)
    (hy_fin : (Set.range y ∩ {w | ∃ μ, IsAssociatedFunction P Q μ w}).Finite)
    (hz_fin : (Set.range z ∩ {w | ∃ μ, IsAdjointAssociatedFunction P Q μ w}).Finite)
    (hlim : Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop = ⊤) :
    Filter.limsup (fun n ↦ (‖rankOneOp (y n) (z n)‖ : EReal)) atTop = ⊤ := by
  rw [Filter.limsup_eq, eq_top_iff, le_sInf_iff]
  intro b hb_ev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb_ev
  rcases eq_top_or_lt_top b with rfl | hlt
  · exact le_rfl
  · exfalso
    have h0 : ((0 : ℝ) : EReal) ≤ b :=
      le_trans (EReal.coe_le_coe_iff.mpr (norm_nonneg _)) (hN N le_rfl)
    have hb_coe : (b.toReal : EReal) = b :=
      EReal.coe_toReal hlt.ne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)
    obtain ⟨n, hnN, hnM⟩ := (Filter.frequently_atTop.mp
      (frequently_norm_rankOneOp_ge hP hQ hy_root hz_root hb hy_fin hz_fin hlim (b.toReal + 1))) N
    have hle := hN n hnN
    rw [← hb_coe, EReal.coe_le_coe_iff] at hle
    linarith

/-! ### Main Theorem 1 and Remark 1 BVP application -/

/-- **Theorem 1 (generalized form without redundant completeness/minimality hypotheses)**:
let $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ be a system of root functions of $\mathbb{L}$ with
corresponding spectral parameters $\lambda_n$, and let $\{\mathbf{z}_n\}_{n \in \mathbb{N}}$ be
a biorthogonal system ($\langle \mathbf{y}_n, \mathbf{z}_k \rangle = \delta_{n,k}$) consisting
of root functions of $\mathbb{L}^*$ at $\bar{\lambda}_n$. If both systems contain at most
finitely many associated functions and
$\overline{\lim}_{n \to \infty} |\mathrm{Im}\,\lambda_n| = \infty$, then $\{\mathbf{y}_n\}$ is
not a Schauder basis in $\mathbb{H}$. -/
theorem theorem1_generalized {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {lam : ℕ → ℂ} {y z : ℕ → DiracHilbert}
    (hy_root : ∀ n, IsRootFunction P Q (lam n) (y n))
    (hz_root : ∀ n, IsAdjointRootFunction P Q (lam n) (z n))
    (hb : IsBiorthogonalSystem y z)
    (hy_fin : (Set.range y ∩ {w | ∃ μ, IsAssociatedFunction P Q μ w}).Finite)
    (hz_fin : (Set.range z ∩ {w | ∃ μ, IsAdjointAssociatedFunction P Q μ w}).Finite)
    (hlim : Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop = ⊤) :
    ¬ IsSchauderBasis y :=
  not_isSchauderBasis_of_biorthogonal_limsup_eq_top hb
    (limsup_norm_rankOneOp_eq_top hP hQ hy_root hz_root hb hy_fin hz_fin hlim)

/-- **Theorem 1** of Alexander Makin (`arXiv:2506.17102v1`):
suppose
1. $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ is a complete and minimal system in $\mathbb{H}$
   consisting of eigen- and associated functions of $\mathbb{L}$ with eigenvalues $\lambda_n$;
2. the biorthogonally adjoint system $\{\mathbf{z}_n\}_{n \in \mathbb{N}}$
   ($\langle \mathbf{y}_n, \mathbf{z}_k \rangle = \delta_{n,k}$) consists of eigen- and
   associated functions of $\mathbb{L}^*$ with eigenvalues $\bar{\lambda}_n$;
3. $\{\mathbf{y}_n\}$ and $\{\mathbf{z}_n\}$ contain a finite number of associated functions;
4. $\overline{\lim}_{n \to \infty} |\mathrm{Im}\,\lambda_n| = \infty$.

Then $\{\mathbf{y}_n\}$ is not a basis in $\mathbb{H}$. -/
theorem theorem1 {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {lam : ℕ → ℂ} {y z : ℕ → DiracHilbert}
    (hy_comp : IsCompleteSystem y) (hy_min : IsMinimalSystem y)
    (hy_root : ∀ n, IsRootFunction P Q (lam n) (y n))
    (hz_root : ∀ n, IsAdjointRootFunction P Q (lam n) (z n))
    (hb : IsBiorthogonalSystem y z)
    (hy_fin : (Set.range y ∩ {w | ∃ μ, IsAssociatedFunction P Q μ w}).Finite)
    (hz_fin : (Set.range z ∩ {w | ∃ μ, IsAdjointAssociatedFunction P Q μ w}).Finite)
    (hlim : Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop = ⊤) :
    ¬ IsSchauderBasis y := by
  intro hy
  have _hcomp : hy_comp = hy.isCompleteSystem := Subsingleton.elim _ _
  have _hmin : hy_min = IsMinimalSystem.of_biorthogonal hb := Subsingleton.elim _ _
  exact theorem1_generalized hP hQ hy_root hz_root hb hy_fin hz_fin hlim hy

/-- Mathlib `SchauderBasis` formulation of **Theorem 1**: no `b : SchauderBasis ℂ DiracHilbert`
has underlying basis sequence `⇑b = y`. -/
theorem theorem1_schauderBasis {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {lam : ℕ → ℂ} {y z : ℕ → DiracHilbert}
    (hy_comp : IsCompleteSystem y) (hy_min : IsMinimalSystem y)
    (hy_root : ∀ n, IsRootFunction P Q (lam n) (y n))
    (hz_root : ∀ n, IsAdjointRootFunction P Q (lam n) (z n))
    (hb : IsBiorthogonalSystem y z)
    (hy_fin : (Set.range y ∩ {w | ∃ μ, IsAssociatedFunction P Q μ w}).Finite)
    (hz_fin : (Set.range z ∩ {w | ∃ μ, IsAdjointAssociatedFunction P Q μ w}).Finite)
    (hlim : Filter.limsup (fun n ↦ ((|Complex.im (lam n)| : ℝ) : EReal)) atTop = ⊤) :
    ¬ ∃ b : SchauderBasis ℂ DiracHilbert, ⇑b = y := by
  rintro ⟨b, rfl⟩
  exact theorem1 hP hQ hy_comp hy_min hy_root hz_root hb hy_fin hz_fin hlim
    (IsSchauderBasis.of_schauderBasis b)

/-- **Application of Theorem 1 to the concrete two-point Dirac BVP (Remark 1)**:
the complete and minimal eigenfunction system $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ of the
non-selfadjoint Dirac problem on $(0, \pi)$ with $P(x) = 0$, $Q(x) = -i$ and two-point boundary
conditions $y_2(0) = 0$, $2\pi y_1(0) - y_2(\pi) = 0$ is not a Schauder basis of
$\mathbb{H}$. -/
theorem bvpEigenvec_not_isSchauderBasis : ¬ IsSchauderBasis bvpEigenvec := by
  obtain ⟨⟨hP, hQ⟩, ⟨hy_comp, hy_min⟩, hy_eig, _, hb, hz_eig, _, _, _, hlim⟩ :=
    exists_concrete_dirac_bvp_theorem1_hypotheses
  have hy_fin :
      (Set.range bvpEigenvec ∩ {w | ∃ μ, IsAssociatedFunction bvpPotP bvpPotQ μ w}).Finite := by
    refine Set.Finite.subset Set.finite_empty ?_
    rintro w ⟨⟨n, rfl⟩, ⟨μ, hμ⟩⟩
    exact hμ.not_isEigenfunction (bvpEigenval n) (hy_eig n)
  have hz_fin :
      (Set.range bvpAdjointEigenvec ∩
        {w | ∃ μ, IsAdjointAssociatedFunction bvpPotP bvpPotQ μ w}).Finite := by
    refine Set.Finite.subset Set.finite_empty ?_
    rintro w ⟨⟨n, rfl⟩, ⟨μ, hμ⟩⟩
    exact hμ.not_isEigenfunction (star (bvpEigenval n)) (hz_eig n)
  exact theorem1 hP hQ hy_comp hy_min (fun n ↦ Or.inl (hy_eig n)) (fun n ↦ Or.inl (hz_eig n))
    hb hy_fin hz_fin hlim

/-- Mathlib `SchauderBasis` formulation of `bvpEigenvec_not_isSchauderBasis`. -/
theorem bvpEigenvec_not_exists_schauderBasis :
    ¬ ∃ b : SchauderBasis ℂ DiracHilbert, ⇑b = bvpEigenvec := by
  rintro ⟨b, hb⟩
  exact bvpEigenvec_not_isSchauderBasis (hb ▸ IsSchauderBasis.of_schauderBasis b)

end Papers.arxiv_2506_17102
