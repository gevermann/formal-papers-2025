module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.DensityConcrete

import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Orthonormal Bases, Lemma 3.3, and Optimality of $P(v_0)$ and $M(v_0)$

This module formalizes Proposition `thm:ONB` for arbitrary N-extremal measures $\mu_t$
($t \in \mathbb{R} \cup \{\infty\}$), Lemma `thm:Hilbert` in full generality (arbitrary
$\xi \in \mathcal{H}$ with $\langle \xi, x_1 \rangle \ne 0$, and non-density when omitting two
basis vectors), Remark `thm:optimal1` for $P'(v_0)$, and Remark `thm:optimal2` for $M'(v_0)$ and
$M''(v_0)$ of `arXiv:2510.04690v2` (`besz10v2.tex:224-247, 321-348, 403-482`):

1. **Proposition `thm:ONB` (`besz10v2.tex:321-348`)**: pairwise orthogonality of $\mathfrak{p}_u$
   on $\mathrm{supp}(\mu_t)$, the normalized orthonormal basis `hilbertBasisVecP_nExtremal` for
   arbitrary $t \in \mathbb{R} \cup \{\infty\}$, reindexing via `ℕ ≃ supp(μ_t)`
   (`hilbertBasisVecP_nExtremal_of_equiv`), and existence of an enumeration
   (`exists_seq_hilbertBasisVecP_nExtremal`).
2. **Lemma `thm:Hilbert` (`besz10v2.tex:403-448`)**: for any orthonormal basis $(b_i)_{i \in \iota}$
   and vector $\xi$ with $\langle \xi, b_{i_0} \rangle \ne 0$,
   $\mathrm{span}\{b_i + c_i \xi \mid i \ne i_0\}$ is dense iff $\sum_{i \ne i_0} |c_i|^2 = \infty$,
   and omitting two indices $i_0 \ne i_1$ is never dense
   (`dense_span_hilbertBasis_add_smul_vec_iff`, `not_dense_span_hilbertBasis_add_smul_vec_drop_two`,
   plus `ℕ`-indexed corollaries).
3. **Remark `thm:optimal1` (`eq:P'`, `besz10v2.tex:224-230, 463`)**: explicit subspace
   `subspaceP'_at` and its non-density in $\ell^2$ (`not_dense_subspaceP'_at`).
4. **Remark `thm:optimal2` (`eq:M'`, `eq:M''`, `besz10v2.tex:239-247, 468-482`)**: explicit
   subspaces `subspaceM'_at` and `subspaceM''_at`, the inner-product identity
   `inner_vecQ_vecP_of_nevB_eq_zero`, density of $M'(v_0)$ in $\ell^2$ (`dense_subspaceM'_at`),
   and non-density of $M''(v_0)$ in $\ell^2$ (`not_dense_subspaceM''_at`), together with
   non-vacuity witnesses on $a_n = 2^n, b_n = 0$ under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_04690.hilbertBasisVecP_nExtremal`,
  `Papers.arxiv_2510_04690.hilbertBasisVecP_nExtremal_of_equiv`: orthonormal bases of $\ell^2$
  from $\mathrm{supp}(\mu_t)$.
* `Papers.arxiv_2510_04690.subspaceP'_at`: the dropped subspace $P'(v_0)$ from `eq:P'`.
* `Papers.arxiv_2510_04690.subspaceM'_at`, `Papers.arxiv_2510_04690.subspaceM''_at`: the
  once- and twice-dropped subspaces $M'(v_0)$ and $M''(v_0)$ from `eq:M'` and `eq:M''`.

## Main results

* `Papers.arxiv_2510_04690.inner_vecP_vecP_eq_zero_of_mem_support_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.exists_seq_hilbertBasisVecP_nExtremal`: Proposition `thm:ONB`.
* `Papers.arxiv_2510_04690.dense_span_hilbertBasis_add_smul_vec_iff`,
  `Papers.arxiv_2510_04690.not_dense_span_hilbertBasis_add_smul_vec_drop_two`,
  `Papers.arxiv_2510_04690.dense_span_hilbertBasis_nat_add_smul_vec_iff`,
  `Papers.arxiv_2510_04690.not_dense_span_hilbertBasis_nat_add_smul_vec_ge_two`:
  Lemma `thm:Hilbert`.
* `Papers.arxiv_2510_04690.not_dense_subspaceP'_at`: Remark `thm:optimal1` (`eq:P'`).
* `Papers.arxiv_2510_04690.inner_vecQ_vecP_of_nevB_eq_zero`,
  `Papers.arxiv_2510_04690.dense_subspaceM'_at`,
  `Papers.arxiv_2510_04690.not_dense_subspaceM''_at`: Remark `thm:optimal2` (`eq:M'`, `eq:M''`).
* `Papers.arxiv_2510_04690.exists_nonDense_subspaceP'_at`,
  `Papers.arxiv_2510_04690.exists_optimal_subspaceM'_and_M''_at`: non-vacuity witnesses.

## Source correspondence

Corresponds to `besz10v2.tex` (`arXiv:2510.04690v2`):
* Section 1 (`besz10v2.tex:224-230, 239-247`): Remarks `thm:optimal1` and `thm:optimal2`.
* Section 2 (`besz10v2.tex:321-348`): Proposition `thm:ONB`.
* Section 3 (`besz10v2.tex:403-482`): Lemma `thm:Hilbert` and optimality proofs.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Private Hilbert-Space and Summability Helpers -/

private lemma dense_iff_orthogonal_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) :
    Dense (K : Set H) ↔ Kᗮ = ⊥ := by
  have hcl : K.topologicalClosureᗮ = Kᗮ := by
    ext y
    simp only [Submodule.mem_orthogonal]
    refine ⟨fun hy x hx ↦ hy x (K.le_topologicalClosure hx), fun hy x hx ↦ ?_⟩
    change x ∈ _root_.closure (K : Set H) at hx
    obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp hx
    have h0 : (fun n : ℕ ↦ ⟪seq n, y⟫_ℂ) = fun _ ↦ (0 : ℂ) := funext fun n ↦ hy _ (hseq n)
    have hlim : Tendsto (fun n : ℕ ↦ ⟪seq n, y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto x |>.comp htend
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have _ : K.topologicalClosure.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr K.isClosed_topologicalClosure
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, hcl]

private lemma summable_iff_summable_ne {ι : Type*} (i₀ : ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ Summable (fun i : {i : ι // i ≠ i₀} ↦ f i.1) := by
  classical
  constructor
  · exact fun h ↦ h.comp_injective Subtype.val_injective
  · intro h
    refine summable_of_sum_le hf (c := f i₀ + ∑' i : {i : ι // i ≠ i₀}, f i.1) fun s ↦ ?_
    let emb : {i : ι // i ∈ s.erase i₀} ↪ {i : ι // i ≠ i₀} :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
        fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : {i : ι // i ≠ i₀} → ι) hxy)⟩
    let s' : Finset {i : ι // i ≠ i₀} := (s.erase i₀).attach.map emb
    have hsplit : ∑ i ∈ s, f i ≤ f i₀ + ∑ i ∈ s.erase i₀, f i := by
      by_cases hi₀ : i₀ ∈ s
      · rw [Finset.add_sum_erase s f hi₀]
      · rw [Finset.erase_eq_of_notMem hi₀]; linarith [hf i₀]
    have hs'_eq : ∑ i ∈ s.erase i₀, f i = ∑ x ∈ s', f x.1 := by
      dsimp only [s']
      rw [Finset.sum_map]
      exact (Finset.sum_attach (s.erase i₀) f).symm
    calc ∑ i ∈ s, f i ≤ f i₀ + ∑ x ∈ s', f x.1 := by linarith [hsplit, hs'_eq]
      _ ≤ f i₀ + ∑' i : {i : ι // i ≠ i₀}, f i.1 :=
          add_le_add le_rfl (h.sum_le_tsum s' fun i _ ↦ hf i.1)

private lemma inner_vecP_real (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℝ) (c : ℓ²) :
    ⟪vecP a b ha hind (u : ℂ), c⟫_ℂ = entireF a b ha hind c (u : ℂ) := by
  have hc : conjVec (vecP a b ha hind (u : ℂ)) = vecP a b ha hind (u : ℂ) := by
    rw [conjVec_vecP, Complex.star_def, Complex.conj_ofReal]
  rw [entireF_def]
  conv_rhs => rw [← hc, inner_conjVec_conjVec, RCLike.star_def, inner_conj_symm]

/-! ### Proposition `thm:ONB` for Arbitrary $t \in \mathbb{R} \cup \{\infty\}$
(`besz10v2.tex:321-348`) -/

/-- **Proposition `thm:ONB` (orthogonality for $\mu_t$)** (`besz10v2.tex:324-334`): distinct points
$u_1 \ne u_2$ in $\mathrm{supp}(\mu_t)$ yield orthogonal vectors $\mathfrak{p}_{u_1} \perp
\mathfrak{p}_{u_2}$ in $\ell^2$. -/
theorem inner_vecP_vecP_eq_zero_of_mem_support_nExtremalMeasure {a b : ℕ → ℝ}
    {ha : ∀ n, 0 < a n} {hind : IsIndeterminate a b} {t : Option ℝ} {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ (nExtremalMeasure a b ha hind t).support)
    (hu₂ : u₂ ∈ (nExtremalMeasure a b ha hind t).support) (hne : u₁ ≠ u₂) :
    ⟪vecP a b ha hind (u₁ : ℂ), vecP a b ha hind (u₂ : ℂ)⟫_ℂ = 0 := by
  rw [support_nExtremalMeasure_eq_zeroSet] at hu₁ hu₂
  dsimp only [Set.mem_ofPred_eq] at hu₁ hu₂
  rw [inner_vecP_vecP_of_real_ne a b ha hind hne, nevD_eq_nevB1_mul_nevD1_sub]
  cases t with
  | none =>
    rw [extCharFn_none] at hu₁ hu₂
    rw [hu₁, hu₂, mul_zero, zero_mul, sub_zero, zero_div]
  | some r =>
    rw [extCharFn_some] at hu₁ hu₂
    have h1 : nevB1 a b ha hind (u₁ : ℂ) = -(r : ℂ) * nevD1 a b ha hind (u₁ : ℂ) := by
      linear_combination hu₁
    have h2 : nevB1 a b ha hind (u₂ : ℂ) = -(r : ℂ) * nevD1 a b ha hind (u₂ : ℂ) := by
      linear_combination hu₂
    have hnum : nevB1 a b ha hind (u₁ : ℂ) * nevD1 a b ha hind (u₂ : ℂ) -
        nevD1 a b ha hind (u₁ : ℂ) * nevB1 a b ha hind (u₂ : ℂ) = 0 := by
      rw [h1, h2]
      ring
    rw [hnum, zero_div]

/-- **Proposition `thm:ONB`** (`besz10v2.tex:321-348`): for any $t \in \mathbb{R} \cup \{\infty\}$,
the normalized vectors $\mathfrak{p}_u / \|\mathfrak{p}_u\|$ indexed by
$u \in \mathrm{supp}(\mu_t)$ form an orthonormal basis for $\ell^2$. -/
def hilbertBasisVecP_nExtremal (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) :
    HilbertBasis (nExtremalMeasure a b ha hind t).support ℂ ℓ² :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun u : (nExtremalMeasure a b ha hind t).support ↦
      ((‖vecP a b ha hind (u : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u : ℂ))
    (orthonormal_iff_ite.mpr fun u₁ u₂ ↦ by
      by_cases h : u₁ = u₂
      · subst h
        have hpos : 0 < ‖vecP a b ha hind (u₁ : ℂ)‖ := by
          linarith [one_le_norm_vecP a b ha hind (u₁ : ℂ)]
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
        have hne : (‖vecP a b ha hind (u₁ : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        simp only [Complex.coe_algebraMap, Complex.ofReal_inv]
        field_simp [hne]
      · have hne : (u₁ : ℝ) ≠ u₂ := Subtype.coe_ne_coe.mpr h
        have h0 := inner_vecP_vecP_eq_zero_of_mem_support_nExtremalMeasure u₁.2 u₂.2 hne
        simp [h, inner_smul_left, inner_smul_right, h0])
    (by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [Submodule.mem_orthogonal] at hc
      have hzero : ∀ u ∈ (nExtremalMeasure a b ha hind t).support,
          entireF a b ha hind c (u : ℂ) = 0 := fun u hu ↦ by
        let us : (nExtremalMeasure a b ha hind t).support := ⟨u, hu⟩
        have hmem := hc _ (Submodule.subset_span ⟨us, rfl⟩)
        rw [inner_smul_left, Complex.conj_ofReal, inner_vecP_real] at hmem
        have hpos : ((‖vecP a b ha hind (us.1 : ℂ)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (inv_ne_zero (by linarith [one_le_norm_vecP a b ha hind (us.1 : ℂ)]))
        exact (mul_eq_zero.mp hmem).resolve_left hpos
      exact eq_zero_of_entireF_eq_zero_on_support ha hind
        (nExtremalMeasure_mem_momentSet a b ha hind t) hzero)

/-- Coordinate evaluation of `hilbertBasisVecP_nExtremal`. -/
lemma hilbertBasisVecP_nExtremal_apply (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) (u : (nExtremalMeasure a b ha hind t).support) :
    hilbertBasisVecP_nExtremal a b ha hind t u =
      ((‖vecP a b ha hind (u : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u : ℂ) := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) u

/-- **Proposition `thm:ONB` (sequence reindexing)** (`besz10v2.tex:321-348`): given an enumeration
$e : \mathbb{N} \simeq \mathrm{supp}(\mu_t)$, the sequence
$\mathfrak{p}_{e(n)} / \|\mathfrak{p}_{e(n)}\|$ forms an $\mathbb{N}$-indexed orthonormal basis
for $\ell^2$. -/
def hilbertBasisVecP_nExtremal_of_equiv (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ)
    (e : ℕ ≃ (nExtremalMeasure a b ha hind t).support) :
    HilbertBasis ℕ ℂ ℓ² :=
  HilbertBasis.mk
    (v := fun n : ℕ ↦
      ((‖vecP a b ha hind (e n : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (e n : ℂ))
    (by
      have hfun : (fun n : ℕ ↦
          ((‖vecP a b ha hind (e n : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (e n : ℂ)) =
          hilbertBasisVecP_nExtremal a b ha hind t ∘ e :=
        funext fun n ↦ (hilbertBasisVecP_nExtremal_apply a b ha hind t (e n)).symm
      rw [hfun]
      exact (hilbertBasisVecP_nExtremal a b ha hind t).orthonormal.comp e e.injective)
    (by
      have hfun : (fun n : ℕ ↦
          ((‖vecP a b ha hind (e n : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (e n : ℂ)) =
          hilbertBasisVecP_nExtremal a b ha hind t ∘ e :=
        funext fun n ↦ (hilbertBasisVecP_nExtremal_apply a b ha hind t (e n)).symm
      rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      exact ((hilbertBasisVecP_nExtremal a b ha hind t).dense_span).ge)

/-- Evaluation formula for `hilbertBasisVecP_nExtremal_of_equiv`. -/
lemma hilbertBasisVecP_nExtremal_of_equiv_apply (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ)
    (e : ℕ ≃ (nExtremalMeasure a b ha hind t).support) (n : ℕ) :
    hilbertBasisVecP_nExtremal_of_equiv a b ha hind t e n =
      ((‖vecP a b ha hind (e n : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (e n : ℂ) := by
  exact congrFun (HilbertBasis.coe_mk _ _) n

/-- **Proposition `thm:ONB` (existence of sequence enumeration)** (`besz10v2.tex:321-348`):
for any $t \in \mathbb{R} \cup \{\infty\}$, $\mathrm{supp}(\mu_t)$ can be enumerated as an
injective sequence $(u_n)_{n \ge 0}$ such that $\mathfrak{p}_{u_n} / \|\mathfrak{p}_{u_n}\|$ is an
orthonormal basis for $\ell^2$. -/
theorem exists_seq_hilbertBasisVecP_nExtremal (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    ∃ (u : ℕ → ℝ) (bas : HilbertBasis ℕ ℂ ℓ²),
      Function.Injective u ∧
      Set.range u = (nExtremalMeasure a b ha hind t).support ∧
      ∀ n, bas n =
        ((‖vecP a b ha hind (u n : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u n : ℂ) := by
  have _ : Countable (nExtremalMeasure a b ha hind t).support :=
    (countable_support_nExtremalMeasure a b ha hind t).to_subtype
  have _ : Infinite (nExtremalMeasure a b ha hind t).support :=
    (infinite_support_nExtremalMeasure a b ha hind t).to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ)
    (β := (nExtremalMeasure a b ha hind t).support)
  refine ⟨fun n ↦ (e n : ℝ), hilbertBasisVecP_nExtremal_of_equiv a b ha hind t e,
    Subtype.val_injective.comp e.injective, ?_,
    hilbertBasisVecP_nExtremal_of_equiv_apply a b ha hind t e⟩
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact (e n).2
  · intro hx
    obtain ⟨n, hn⟩ := e.surjective ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩

/-! ### Lemma `thm:Hilbert` in Full Generality (`besz10v2.tex:403-448`) -/

/-- **Lemma `thm:Hilbert` (full generality)** (`besz10v2.tex:403-440`): for an orthonormal basis
$(b_i)_{i \in \iota}$ of a complex Hilbert space $\mathcal{H}$, a distinguished index $i_0 \in
\iota$,
coefficients $(c_i)_{i \in \iota}$, and any vector $\xi \in \mathcal{H}$ with
$\langle \xi, b_{i_0} \rangle \ne 0$, $\mathrm{span}\{b_i + c_i \xi \mid i \ne i_0\}$ is dense in
$\mathcal{H}$ iff $\sum_{i \ne i_0} \|c_i\|^2 = \infty$ (i.e., `¬ Summable`). -/
theorem dense_span_hilbertBasis_add_smul_vec_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (i₀ : ι) (c : ι → ℂ)
    {ξ : H} (hξ : ⟪ξ, b i₀⟫_ℂ ≠ 0) :
    Dense ((Submodule.span ℂ
        {w : H | ∃ i : ι, i ≠ i₀ ∧ w = b i + c i • ξ} : Submodule ℂ H) : Set H) ↔
      ¬ Summable (fun i : {i : ι // i ≠ i₀} ↦ ‖c i.1‖ ^ 2) := by
  classical
  let S := Submodule.span ℂ {w : H | ∃ i : ι, i ≠ i₀ ∧ w = b i + c i • ξ}
  rw [dense_iff_orthogonal_eq_bot S]
  constructor
  · intro hbot hsum
    let β : ι → ℂ := fun i ↦ if i = i₀ then (0 : ℂ) else -star (c i)
    have hβ_sum : Summable (fun i : ι ↦ ‖β i‖ ^ 2) := by
      rw [summable_iff_summable_ne i₀ fun _ ↦ sq_nonneg _]
      refine hsum.congr fun i ↦ ?_
      simp [β, i.2]
    have hβ_mem : Memℓp β 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hβ_sum
    let z : H := b.repr.symm ⟨β, hβ_mem⟩
    let a₀ : ℂ := (1 - ⟪ξ, z⟫_ℂ) / ⟪ξ, b i₀⟫_ℂ
    let y : H := a₀ • b i₀ + z
    have hrep : ∀ j : ι, ⟪b j, z⟫_ℂ = β j := fun j ↦ by
      rw [← b.repr_apply_apply]
      exact congrArg (fun g : lp (fun _ : ι ↦ ℂ) 2 ↦ g j) (b.repr.apply_symm_apply ⟨β, hβ_mem⟩)
    have hyξ : ⟪ξ, y⟫_ℂ = 1 := by
      dsimp only [y, a₀]
      rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ hξ, sub_add_cancel]
    have hy_orth : y ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (inner_zero_left y)
        (fun u v _ _ ihu ihv ↦ by rw [inner_add_left, ihu, ihv, add_zero])
        (fun γ u _ ihu ↦ by rw [inner_smul_left, ihu, mul_zero]) hw
      rintro _ ⟨i, hi, rfl⟩
      have hbi : ⟪b i, y⟫_ℂ = -star (c i) := by
        dsimp only [y]
        rw [inner_add_right, inner_smul_right, b.orthonormal.inner_eq_zero hi, mul_zero, zero_add,
          hrep i]
        simp [β, hi]
      rw [inner_add_left, inner_smul_left, hbi, hyξ, RCLike.star_def, mul_one, neg_add_cancel]
    rw [hbot, Submodule.mem_bot] at hy_orth
    have h0 : ⟪ξ, y⟫_ℂ = 0 := by rw [hy_orth, inner_zero_right]
    rw [hyξ] at h0
    exact one_ne_zero h0
  · intro hnsum
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    by_contra hy0
    have hyξ : ⟪ξ, y⟫_ℂ ≠ 0 := by
      intro h0
      apply hy0
      have hrepr_eq : b.repr y = b.repr (b.repr y i₀ • b i₀) := by
        refine lp.ext (funext fun j ↦ ?_)
        change b.repr y j = b.repr (b.repr y i₀ • b i₀) j
        rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right]
        by_cases hj : j = i₀
        · subst hj
          rw [inner_self_eq_norm_sq_to_K, b.repr_apply_apply]
          simp [b.orthonormal.norm_eq_one j]
        · have hmem := hy _ (Submodule.subset_span ⟨j, hj, rfl⟩)
          rw [inner_add_left, inner_smul_left, h0, mul_zero, add_zero] at hmem
          rw [b.orthonormal.inner_eq_zero hj, mul_zero, hmem]
      have hy_eq : y = b.repr y i₀ • b i₀ := b.repr.injective hrepr_eq
      have hξy : b.repr y i₀ * ⟪ξ, b i₀⟫_ℂ = 0 := by
        have h1 : ⟪ξ, y⟫_ℂ = b.repr y i₀ * ⟪ξ, b i₀⟫_ℂ := by
          conv_lhs => rw [hy_eq, inner_smul_right]
        rw [h0] at h1
        exact h1.symm
      have hi₀ : b.repr y i₀ = 0 := (mul_eq_zero.mp hξy).resolve_right hξ
      rw [hy_eq, hi₀, zero_smul]
    have hrel : ∀ i : ι, i ≠ i₀ →
        ‖b.repr y i‖ ^ 2 = ‖c i‖ ^ 2 * ‖⟪ξ, y⟫_ℂ‖ ^ 2 := fun i hi ↦ by
      have hmem := hy _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [inner_add_left, inner_smul_left, ← b.repr_apply_apply] at hmem
      have hbi : b.repr y i = -(star (c i) * ⟪ξ, y⟫_ℂ) := by
        simpa only [RCLike.star_def] using eq_neg_of_add_eq_zero_left hmem
      rw [hbi, norm_neg, norm_mul, norm_star, mul_pow]
    have hby_sum : Summable (fun i : {i : ι // i ≠ i₀} ↦ ‖b.repr y i.1‖ ^ 2) := by
      have h2 : Memℓp (b.repr y) 2 := lp.memℓp (b.repr y)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      exact h2.comp_injective Subtype.val_injective
    have hc_sum : Summable (fun i : {i : ι // i ≠ i₀} ↦ ‖c i.1‖ ^ 2) := by
      have hnorm0 : ‖⟪ξ, y⟫_ℂ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hyξ)
      have hcongr : (fun i : {i : ι // i ≠ i₀} ↦ ‖c i.1‖ ^ 2) =
          fun i ↦ (‖⟪ξ, y⟫_ℂ‖ ^ 2)⁻¹ * ‖b.repr y i.1‖ ^ 2 := by
        ext i; rw [hrel i.1 i.2]; field_simp [hnorm0]
      rw [hcongr]
      exact hby_sum.mul_left _
    exact hnsum hc_sum

/-- **Lemma `thm:Hilbert` (non-density when dropping two basis vectors)** (`besz10v2.tex:408,
441-447`): for any orthonormal basis $(b_i)_{i \in \iota}$, distinct indices $i_0 \ne i_1$,
coefficients $c$, and vector $\xi \in \mathcal{H}$,
$\mathrm{span}\{b_i + c_i \xi \mid i \ne i_0, i \ne i_1\}$ is never dense in $\mathcal{H}$. -/
theorem not_dense_span_hilbertBasis_add_smul_vec_drop_two {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {i₀ i₁ : ι}
    (hne : i₀ ≠ i₁) (c : ι → ℂ) (ξ : H) :
    ¬ Dense ((Submodule.span ℂ
        {w : H | ∃ i : ι, i ≠ i₀ ∧ i ≠ i₁ ∧ w = b i + c i • ξ} : Submodule ℂ H) : Set H) := by
  let S := Submodule.span ℂ {w : H | ∃ i : ι, i ≠ i₀ ∧ i ≠ i₁ ∧ w = b i + c i • ξ}
  intro hdense
  have hbot : Sᗮ = ⊥ := (dense_iff_orthogonal_eq_bot S).mp hdense
  by_cases h0 : ⟪ξ, b i₀⟫_ℂ = 0
  · have horth : b i₀ ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (inner_zero_left _)
        (fun u v _ _ ihu ihv ↦ by rw [inner_add_left, ihu, ihv, add_zero])
        (fun γ u _ ihu ↦ by rw [inner_smul_left, ihu, mul_zero]) hw
      rintro _ ⟨i, hi₀, _, rfl⟩
      rw [inner_add_left, inner_smul_left, b.orthonormal.inner_eq_zero hi₀, h0, mul_zero,
        add_zero]
    rw [hbot, Submodule.mem_bot] at horth
    have hnorm := b.orthonormal.norm_eq_one i₀
    rw [horth, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · let y : H := ⟪ξ, b i₀⟫_ℂ • b i₁ - ⟪ξ, b i₁⟫_ℂ • b i₀
    have horth : y ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (inner_zero_left _)
        (fun u v _ _ ihu ihv ↦ by rw [inner_add_left, ihu, ihv, add_zero])
        (fun γ u _ ihu ↦ by rw [inner_smul_left, ihu, mul_zero]) hw
      rintro _ ⟨i, hi₀, hi₁, rfl⟩
      have hbi : ⟪b i, y⟫_ℂ = 0 := by
        dsimp only [y]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, b.orthonormal.inner_eq_zero hi₁,
          b.orthonormal.inner_eq_zero hi₀, mul_zero, mul_zero, sub_zero]
      have hξy : ⟪ξ, y⟫_ℂ = 0 := by
        dsimp only [y]
        rw [inner_sub_right, inner_smul_right, inner_smul_right]
        ring
      rw [inner_add_left, inner_smul_left, hbi, hξy, mul_zero, add_zero]
    rw [hbot, Submodule.mem_bot] at horth
    have hy1 : ⟪b i₁, y⟫_ℂ = ⟪ξ, b i₀⟫_ℂ := by
      dsimp only [y]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [b.orthonormal.norm_eq_one i₁, b.orthonormal.inner_eq_zero hne.symm]
    rw [horth, inner_zero_right] at hy1
    exact h0 hy1.symm

/-- **Lemma `thm:Hilbert` (full generality, sequence version)** (`besz10v2.tex:403-440`):
for an orthonormal basis $(x_n)_{n \ge 0}$, coefficients $(c_n)_{n \ge 1}$, and vector $\xi$ with
$\langle \xi, x_0 \rangle \ne 0$, $\mathrm{span}\{x_n + c_n \xi \mid n \ge 1\}$ is dense in
$\mathcal{H}$ iff $\sum_{n=1}^\infty \|c_n\|^2$ diverges. -/
theorem dense_span_hilbertBasis_nat_add_smul_vec_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : HilbertBasis ℕ ℂ H) (c : ℕ → ℂ)
    {ξ : H} (hξ : ⟪ξ, x 0⟫_ℂ ≠ 0) :
    Dense ((Submodule.span ℂ
        {w : H | ∃ n : ℕ, 1 ≤ n ∧ w = x n + c n • ξ} : Submodule ℂ H) : Set H) ↔
      ¬ Summable (fun n : ℕ ↦ ‖c (n + 1)‖ ^ 2) := by
  have hS : {w : H | ∃ n : ℕ, 1 ≤ n ∧ w = x n + c n • ξ} =
      {w : H | ∃ n : ℕ, n ≠ 0 ∧ w = x n + c n • ξ} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨n, hn, rfl⟩ <;> exact ⟨n, by omega, rfl⟩
  rw [hS, dense_span_hilbertBasis_add_smul_vec_iff x 0 c hξ]
  let e : ℕ ≃ {n : ℕ // n ≠ 0} :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_ne_zero n⟩
      invFun := fun n ↦ n.1 - 1
      left_inv := fun n ↦ Nat.succ_sub_one n
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.succ_pred_eq_of_ne_zero hn) }
  rw [not_congr]
  exact e.summable_iff.symm

/-- **Lemma `thm:Hilbert` (non-density for $n \ge 2$ in 0-based indexing)**
(`besz10v2.tex:408, 441-447`): $\mathrm{span}\{x_n + c_n \xi \mid n \ge 2\}$ is never dense in
$\mathcal{H}$ (corresponding to $n \ge 3$ in 1-based indexing). -/
theorem not_dense_span_hilbertBasis_nat_add_smul_vec_ge_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : HilbertBasis ℕ ℂ H) (c : ℕ → ℂ)
    (ξ : H) :
    ¬ Dense ((Submodule.span ℂ
        {w : H | ∃ n : ℕ, 2 ≤ n ∧ w = x n + c n • ξ} : Submodule ℂ H) : Set H) := by
  have hS : {w : H | ∃ n : ℕ, 2 ≤ n ∧ w = x n + c n • ξ} =
      {w : H | ∃ n : ℕ, n ≠ 0 ∧ n ≠ 1 ∧ w = x n + c n • ξ} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨n, hn⟩
    · exact ⟨n, by omega, by omega, hn.2⟩
    · exact ⟨n, by omega, hn.2.2⟩
  rw [hS]
  exact not_dense_span_hilbertBasis_add_smul_vec_drop_two x (by decide : (0 : ℕ) ≠ 1) c ξ

/-! ### Remark `thm:optimal1` for $P'(v_0)$ (`eq:P'`, `besz10v2.tex:224-230, 463`) -/

/-- The dropped subspace $P'(v_0)$ from equation `eq:P'` (`besz10v2.tex:227`), obtained from
$P(v_0)$ by omitting the generator corresponding to $u_2 \ne v_0$. -/
def subspaceP'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₂ : ℝ) : Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
    nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧ u ≠ u₂ ∧
    w = vecP a b ha hind (u : ℂ) +
      nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)}

/-- Definitional unfolding of `subspaceP'_at`. -/
lemma subspaceP'_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₂ : ℝ) :
    subspaceP'_at a b ha hind v₀ u₂ =
      Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
        nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧ u ≠ u₂ ∧
        w = vecP a b ha hind (u : ℂ) +
          nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)} := by
  rfl

/-- Inclusion $P'(v_0) \le P(v_0)$. -/
theorem subspaceP'_at_le_subspaceP_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ u₂ : ℝ) :
    subspaceP'_at a b ha hind v₀ u₂ ≤ subspaceP_at a b ha hind v₀ := by
  rw [subspaceP'_at_def, subspaceP_at_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨u, huD, huv, _, rfl⟩
  exact ⟨u, huD, huv, rfl⟩

/-- Inclusion $P'(v_0) \le D(T)$. -/
theorem subspaceP'_at_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₂ : ℝ) :
    subspaceP'_at a b ha hind v₀ u₂ ≤ (jacobiClosure a b).domain :=
  (subspaceP'_at_le_subspaceP_at a b ha hind v₀ u₂).trans (subspaceP_at_le_domain a b ha hind v₀)

/-- **Remark `thm:optimal1` for $P'(v_0)$** (`besz10v2.tex:224-230, 463`): if $D(u_2, v_0) = 0$
and $u_2 \ne v_0$, then $P'(v_0)$ is not dense in $\ell^2$. -/
theorem not_dense_subspaceP'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) {u₂ : ℝ} (hu₂ : nevD a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0) (hne : u₂ ≠ v₀) :
    ¬ Dense (subspaceP'_at a b ha hind v₀ u₂ : Set ℓ²) := by
  let S := (muAt a b ha hind v₀).support
  let i₀ : S := ⟨v₀, mem_support_muAt_self a b ha hind v₀⟩
  let i₂ : S := ⟨u₂, by dsimp only [S]; rw [support_muAt_eq]; exact hu₂⟩
  have hi_ne : i₀ ≠ i₂ := fun h ↦ hne.symm (congrArg Subtype.val h)
  let c : S → ℂ := fun u ↦
    nevB a b ha hind (u.1 : ℂ) (v₀ : ℂ) / (‖vecP a b ha hind (u.1 : ℂ)‖ : ℂ)
  let ξ : ℓ² := vecP a b ha hind (v₀ : ℂ)
  have hle : subspaceP'_at a b ha hind v₀ u₂ ≤
      Submodule.span ℂ {w : ℓ² | ∃ u : S, u ≠ i₀ ∧ u ≠ i₂ ∧
        w = hilbertBasisVecP a b ha hind v₀ u + c u • ξ} := by
    rw [subspaceP'_at_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, huD, huv, hu2, rfl⟩
    have hu_supp : u ∈ S := by dsimp only [S]; rw [support_muAt_eq]; exact huD
    let us : S := ⟨u, hu_supp⟩
    have hus0 : us ≠ i₀ := fun h ↦ huv (congrArg Subtype.val h)
    have hus2 : us ≠ i₂ := fun h ↦ hu2 (congrArg Subtype.val h)
    have hnorm_u : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (u : ℂ)])
    have hvec : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) •
        (hilbertBasisVecP a b ha hind v₀ us + c us • ξ) =
        vecP a b ha hind (u : ℂ) +
          nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ) := by
      rw [hilbertBasisVecP_apply, smul_add, smul_smul, smul_smul]
      dsimp only [c, us, ξ]
      push_cast
      rw [mul_inv_cancel₀ hnorm_u, one_smul]
      congr 2
      field_simp [hnorm_u]
    rw [← hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨us, hus0, hus2, rfl⟩)
  exact fun hdense ↦
    not_dense_span_hilbertBasis_add_smul_vec_drop_two (hilbertBasisVecP a b ha hind v₀)
      hi_ne c ξ (hdense.mono hle)

/-! ### Remark `thm:optimal2` for $M'(v_0)$ and $M''(v_0)$ (`eq:M'`, `eq:M''`,
  `besz10v2.tex:239-247, 468-482`) -/

/-- The once-dropped subspace $M'(v_0)$ from equation `eq:M'` (`besz10v2.tex:242`), obtained from
$M(v_0)$ by omitting the generator corresponding to $u_1$. -/
def subspaceM'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₁ : ℝ) : Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
    nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧
    w = vecP a b ha hind (u : ℂ) -
      nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}

/-- The twice-dropped subspace $M''(v_0)$ from equation `eq:M''` (`besz10v2.tex:243`), obtained from
$M(v_0)$ by omitting the generators corresponding to $u_1$ and $u_2$. -/
def subspaceM''_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₁ u₂ : ℝ) : Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
    nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧ u ≠ u₂ ∧
    w = vecP a b ha hind (u : ℂ) -
      nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}

/-- Definitional unfolding of `subspaceM'_at`. -/
lemma subspaceM'_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₁ : ℝ) :
    subspaceM'_at a b ha hind v₀ u₁ =
      Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
        nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧
        w = vecP a b ha hind (u : ℂ) -
          nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)} := by
  rfl

/-- Definitional unfolding of `subspaceM''_at`. -/
lemma subspaceM''_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₁ u₂ : ℝ) :
    subspaceM''_at a b ha hind v₀ u₁ u₂ =
      Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
        nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧ u ≠ u₂ ∧
        w = vecP a b ha hind (u : ℂ) -
          nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)} := by
  rfl

/-- Inclusion $M''(v_0) \le M'(v_0)$. -/
theorem subspaceM''_at_le_subspaceM'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ u₁ u₂ : ℝ) :
    subspaceM''_at a b ha hind v₀ u₁ u₂ ≤ subspaceM'_at a b ha hind v₀ u₁ := by
  rw [subspaceM''_at_def, subspaceM'_at_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨u, huB, hu1, _, rfl⟩
  exact ⟨u, huB, hu1, rfl⟩

/-- Inclusion $M'(v_0) \le M(v_0)$. -/
theorem subspaceM'_at_le_subspaceM_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ u₁ : ℝ) :
    subspaceM'_at a b ha hind v₀ u₁ ≤ subspaceM_at a b ha hind v₀ := by
  rw [subspaceM'_at_def, subspaceM_at_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨u, huB, _, rfl⟩
  exact ⟨u, huB, rfl⟩

/-- Inclusion $M'(v_0) \le D(T)$. -/
theorem subspaceM'_at_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₁ : ℝ) :
    subspaceM'_at a b ha hind v₀ u₁ ≤ (jacobiClosure a b).domain :=
  (subspaceM'_at_le_subspaceM_at a b ha hind v₀ u₁).trans (subspaceM_at_le_domain a b ha hind v₀)

/-- Inclusion $M''(v_0) \le D(T)$. -/
theorem subspaceM''_at_le_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₁ u₂ : ℝ) :
    subspaceM''_at a b ha hind v₀ u₁ u₂ ≤ (jacobiClosure a b).domain :=
  (subspaceM''_at_le_subspaceM'_at a b ha hind v₀ u₁ u₂).trans
    (subspaceM'_at_le_domain a b ha hind v₀ u₁)

/-- Inner product identity (`besz10v2.tex:472`): whenever $B(u, v_0) = 0$ for
$u, v_0 \in \mathbb{R}$, we have $u \ne v_0$ and
$\langle \mathfrak{q}_{v_0}, \mathfrak{p}_u \rangle = (u - v_0)^{-1}$. -/
theorem inner_vecQ_vecP_of_nevB_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {u v₀ : ℝ}
    (hu : nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0) :
    u ≠ v₀ ∧
    ⟪vecQ a b ha hind (v₀ : ℂ), vecP a b ha hind (u : ℂ)⟫_ℂ = ((u : ℂ) - (v₀ : ℂ))⁻¹ := by
  have hne : u ≠ v₀ := by
    rintro rfl
    rw [nevB_self] at hu
    exact neg_ne_zero.mpr one_ne_zero hu
  have hC0 : nevC a b ha hind (v₀ : ℂ) (u : ℂ) = 0 := by
    rw [nevC_swap, hu, neg_zero]
  have hconj : conjVec (vecQ a b ha hind (v₀ : ℂ)) = vecQ a b ha hind (v₀ : ℂ) := by
    rw [conjVec_vecQ, Complex.star_def, Complex.conj_ofReal]
  rw [nevC_def, hconj] at hC0
  have hmul : ((u : ℂ) - (v₀ : ℂ)) *
      ⟪vecQ a b ha hind (v₀ : ℂ), vecP a b ha hind (u : ℂ)⟫_ℂ = 1 := by
    linear_combination -hC0
  exact ⟨hne, eq_inv_of_mul_eq_one_right hmul⟩

/-- **Remark `thm:optimal2`, density of $M'(v_0)$** (`besz10v2.tex:240-245, 468-481`):
if $u_1 \in \mathbb{R}$ satisfies $B(u_1, v_0) = 0$, then $M'(v_0)$ is dense in $\ell^2$. -/
theorem dense_subspaceM'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) {u₁ : ℝ} (hu₁ : nevB a b ha hind (u₁ : ℂ) (v₀ : ℂ) = 0) :
    Dense (subspaceM'_at a b ha hind v₀ u₁ : Set ℓ²) := by
  let s := paramBAt a b ha hind v₀
  let μ := nExtremalMeasure a b ha hind s
  let S := μ.support
  have hu₁_supp : u₁ ∈ S := by
    dsimp only [S, μ, s]
    rw [support_nExtremalMeasure_paramBAt_eq]
    exact hu₁
  let i₀ : S := ⟨u₁, hu₁_supp⟩
  let bas := hilbertBasisVecP_nExtremal a b ha hind s
  let ξ : ℓ² := vecQ a b ha hind (v₀ : ℂ)
  let c : S → ℂ := fun u ↦
    -(nevD a b ha hind (u.1 : ℂ) (v₀ : ℂ) / (‖vecP a b ha hind (u.1 : ℂ)‖ : ℂ))
  obtain ⟨hne_uv, hinner⟩ := inner_vecQ_vecP_of_nevB_eq_zero hu₁
  have hξ : ⟪ξ, bas i₀⟫_ℂ ≠ 0 := by
    dsimp only [ξ, bas, i₀]
    rw [hilbertBasisVecP_nExtremal_apply, inner_smul_right, hinner]
    have hnorm1 : ((‖vecP a b ha hind (u₁ : ℂ)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (inv_ne_zero (by linarith [one_le_norm_vecP a b ha hind (u₁ : ℂ)]))
    have hsub : ((u₁ : ℂ) - (v₀ : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne_uv))
    exact mul_ne_zero hnorm1 hsub
  have hspan_eq : Submodule.span ℂ
      {w : ℓ² | ∃ u : S, u ≠ i₀ ∧ w = bas u + c u • ξ} =
      subspaceM'_at a b ha hind v₀ u₁ := by
    rw [subspaceM'_at_def]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only [bas]
      rw [hilbertBasisVecP_nExtremal_apply]
      have hnorm_u : (‖vecP a b ha hind (u.1 : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (u.1 : ℂ)])
      have hvec : ((‖vecP a b ha hind (u.1 : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u.1 : ℂ) +
          c u • ξ =
          ((‖vecP a b ha hind (u.1 : ℂ)‖⁻¹ : ℝ) : ℂ) •
            (vecP a b ha hind (u.1 : ℂ) -
              nevD a b ha hind (u.1 : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)) := by
        dsimp only [c, ξ]
        rw [smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]
        congr 2
        push_cast
        field_simp [hnorm_u]
      rw [hvec]
      have huB : nevB a b ha hind (u.1 : ℂ) (v₀ : ℂ) = 0 := by
        have hu' : u.1 ∈ μ.support := u.2
        dsimp only [μ, s] at hu'
        rw [support_nExtremalMeasure_paramBAt_eq] at hu'
        exact hu'
      have hune : u.1 ≠ u₁ := fun h ↦ hu (Subtype.ext h)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u.1, huB, hune, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, huB, hune, rfl⟩
      have hu_supp : u ∈ S := by
        dsimp only [S, μ, s]; rw [support_nExtremalMeasure_paramBAt_eq]; exact huB
      let us : S := ⟨u, hu_supp⟩
      have hus : us ≠ i₀ := fun h ↦ hune (congrArg Subtype.val h)
      have hmem : bas us + c us • ξ ∈ Submodule.span ℂ
          {w : ℓ² | ∃ u : S, u ≠ i₀ ∧ w = bas u + c u • ξ} :=
        Submodule.subset_span ⟨us, hus, rfl⟩
      have hnorm_u : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (u : ℂ)])
      have hvec : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) • (bas us + c us • ξ) =
          vecP a b ha hind (u : ℂ) -
            nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ) := by
        dsimp only [bas, c, us, ξ]
        rw [hilbertBasisVecP_nExtremal_apply, smul_add, smul_smul, smul_smul]
        push_cast
        rw [mul_inv_cancel₀ hnorm_u, one_smul, mul_neg, neg_smul, ← sub_eq_add_neg]
        congr 2
        field_simp [hnorm_u]
      rw [← hvec]
      exact Submodule.smul_mem _ _ hmem
  rw [← hspan_eq, dense_span_hilbertBasis_add_smul_vec_iff bas i₀ c hξ]
  intro hsum
  have hsumm_S : Summable (fun u : S ↦
      μ.real {u.1} * ‖nevD a b ha hind (u.1 : ℂ) (v₀ : ℂ)‖ ^ 2) := by
    have hsub : Summable (fun u : {u : S // u ≠ i₀} ↦
        μ.real {u.1.1} * ‖nevD a b ha hind (u.1.1 : ℂ) (v₀ : ℂ)‖ ^ 2) := by
      have heq : (fun u : {u : S // u ≠ i₀} ↦
          μ.real {u.1.1} * ‖nevD a b ha hind (u.1.1 : ℂ) (v₀ : ℂ)‖ ^ 2) =
          fun u ↦ ‖c u.1‖ ^ 2 := by
        ext u
        dsimp only [μ, s]
        rw [nExtremalMeasure_real_singleton a b ha hind s u.1.2]
        dsimp only [c]
        rw [norm_neg, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_pow, mul_comm]
        rfl
      rw [heq]
      exact hsum
    exact (summable_iff_summable_ne i₀ fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mpr hsub
  have hμ_eq : μ = Measure.sum fun u : S ↦
      ENNReal.ofReal ((‖vecP a b ha hind (u.1 : ℂ)‖ ^ 2)⁻¹) • Measure.dirac u.1 :=
    nExtremalMeasure_eq_measure_sum_support a b ha hind s
  have _ : Countable S := (countable_support_nExtremalMeasure a b ha hind s).to_subtype
  have hD_int : Integrable (fun u : ℝ ↦ ‖nevD a b ha hind (u : ℂ) (v₀ : ℂ)‖ ^ 2) μ := by
    rw [hμ_eq, integrable_sum_measure_iff]
    refine ⟨fun u ↦ ?_, ?_⟩
    · refine Integrable.smul_measure ?_ ENNReal.ofReal_lt_top.ne
      exact integrable_dirac (by simp)
    · refine hsumm_S.congr fun u ↦ ?_
      rw [integral_smul_measure, integral_dirac _ u.1, smul_eq_mul,
        Real.norm_of_nonneg (sq_nonneg _),
        nExtremalMeasure_real_singleton a b ha hind s u.2,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
  have hD_memLp : MemLp (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (((differentiable_nevD_fst a b ha hind (v₀ : ℂ)).continuous.comp
        Complex.continuous_ofReal).measurable.aestronglyMeasurable)).mpr hD_int
  exact not_memLp_nevD_nExtremalMeasure a b ha hind
    (paramAt_ne_paramBAt a b ha hind v₀).symm hD_memLp

/-- **Remark `thm:optimal2`, non-density of $M''(v_0)$** (`besz10v2.tex:240-245, 481-482`):
if $u_1 \ne u_2$ satisfy $B(u_1, v_0) = B(u_2, v_0) = 0$, then $M''(v_0)$ is not dense in
$\ell^2$. -/
theorem not_dense_subspaceM''_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) {u₁ u₂ : ℝ} (hu₁ : nevB a b ha hind (u₁ : ℂ) (v₀ : ℂ) = 0)
    (hu₂ : nevB a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0) (hne : u₁ ≠ u₂) :
    ¬ Dense (subspaceM''_at a b ha hind v₀ u₁ u₂ : Set ℓ²) := by
  let s := paramBAt a b ha hind v₀
  let S := (nExtremalMeasure a b ha hind s).support
  have hu₁_supp : u₁ ∈ S := by
    dsimp only [S, s]; rw [support_nExtremalMeasure_paramBAt_eq]; exact hu₁
  have hu₂_supp : u₂ ∈ S := by
    dsimp only [S, s]; rw [support_nExtremalMeasure_paramBAt_eq]; exact hu₂
  let i₁ : S := ⟨u₁, hu₁_supp⟩
  let i₂ : S := ⟨u₂, hu₂_supp⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg Subtype.val h)
  let bas := hilbertBasisVecP_nExtremal a b ha hind s
  let ξ : ℓ² := vecQ a b ha hind (v₀ : ℂ)
  let c : S → ℂ := fun u ↦
    -(nevD a b ha hind (u.1 : ℂ) (v₀ : ℂ) / (‖vecP a b ha hind (u.1 : ℂ)‖ : ℂ))
  have hle : subspaceM''_at a b ha hind v₀ u₁ u₂ ≤
      Submodule.span ℂ {w : ℓ² | ∃ u : S, u ≠ i₁ ∧ u ≠ i₂ ∧ w = bas u + c u • ξ} := by
    rw [subspaceM''_at_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, huB, hu1, hu2, rfl⟩
    have hu_supp : u ∈ S := by
      dsimp only [S, s]; rw [support_nExtremalMeasure_paramBAt_eq]; exact huB
    let us : S := ⟨u, hu_supp⟩
    have hus1 : us ≠ i₁ := fun h ↦ hu1 (congrArg Subtype.val h)
    have hus2 : us ≠ i₂ := fun h ↦ hu2 (congrArg Subtype.val h)
    have hnorm_u : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (u : ℂ)])
    have hvec : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) • (bas us + c us • ξ) =
        vecP a b ha hind (u : ℂ) -
          nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ) := by
      dsimp only [bas, c, us, ξ]
      rw [hilbertBasisVecP_nExtremal_apply, smul_add, smul_smul, smul_smul]
      push_cast
      rw [mul_inv_cancel₀ hnorm_u, one_smul, mul_neg, neg_smul, ← sub_eq_add_neg]
      congr 2
      field_simp [hnorm_u]
    rw [← hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨us, hus1, hus2, rfl⟩)
  exact fun hdense ↦
    not_dense_span_hilbertBasis_add_smul_vec_drop_two bas hi_ne c ξ (hdense.mono hle)

/-! ### Non-Vacuity Witnesses (`besz10v2.tex:224-247`) -/

/-- Non-vacuity witness for Remark `thm:optimal1` (`eq:P'`): there exist indeterminate Jacobi
parameters $(a, b)$ and $v_0, u_2 \in \mathbb{R}$ with $D(u_2, v_0) = 0$, $u_2 \ne v_0$, and
$P'(v_0)$ not dense in $\ell^2$. -/
theorem exists_nonDense_subspaceP'_at :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ u₂ : ℝ),
      nevD a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0 ∧ u₂ ≠ v₀ ∧
      ¬ Dense (subspaceP'_at a b ha hind v₀ u₂ : Set ℓ²) := by
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  let b : ℕ → ℝ := fun _ ↦ 0
  have ha : ∀ n, 0 < a n := fun n ↦ by positivity
  have hind : IsIndeterminate a b := isIndeterminate_twoPow
  obtain ⟨u₂, hu₂_mem, hu₂_not⟩ := (infinite_real_zeros_nevD a b ha hind 0).exists_notMem_finset {0}
  have hu₂ : nevD a b ha hind (u₂ : ℂ) (0 : ℂ) = 0 := hu₂_mem
  have hne : u₂ ≠ 0 := by simpa [Finset.mem_singleton] using hu₂_not
  exact ⟨a, b, ha, hind, 0, u₂, hu₂, hne, not_dense_subspaceP'_at a b ha hind 0 hu₂ hne⟩

/-- Non-vacuity witness for Remark `thm:optimal2` (`eq:M'`, `eq:M''`): there exist indeterminate
Jacobi parameters $(a, b)$ and $v_0, u_1, u_2 \in \mathbb{R}$ with $B(u_1, v_0) = B(u_2, v_0) = 0$,
$u_1 \ne u_2$, $M'(v_0)$ dense in $\ell^2$, and $M''(v_0)$ not dense in $\ell^2$. -/
theorem exists_optimal_subspaceM'_and_M''_at :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ u₁ u₂ : ℝ),
      nevB a b ha hind (u₁ : ℂ) (v₀ : ℂ) = 0 ∧
      nevB a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0 ∧
      u₁ ≠ u₂ ∧
      Dense (subspaceM'_at a b ha hind v₀ u₁ : Set ℓ²) ∧
      ¬ Dense (subspaceM''_at a b ha hind v₀ u₁ u₂ : Set ℓ²) := by
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  let b : ℕ → ℝ := fun _ ↦ 0
  have ha : ∀ n, 0 < a n := fun n ↦ by positivity
  have hind : IsIndeterminate a b := isIndeterminate_twoPow
  have hinf := infinite_real_zeros_nevB a b ha hind 0
  obtain ⟨u₁, hu₁_mem⟩ := hinf.nonempty
  obtain ⟨u₂, hu₂_mem, hu₂_not⟩ := hinf.exists_notMem_finset {u₁}
  have hu₁ : nevB a b ha hind (u₁ : ℂ) (0 : ℂ) = 0 := hu₁_mem
  have hu₂ : nevB a b ha hind (u₂ : ℂ) (0 : ℂ) = 0 := hu₂_mem
  have hne : u₁ ≠ u₂ := Ne.symm (by simpa [Finset.mem_singleton] using hu₂_not)
  exact ⟨a, b, ha, hind, 0, u₁, u₂, hu₁, hu₂, hne,
    dense_subspaceM'_at a b ha hind 0 hu₁,
    not_dense_subspaceM''_at a b ha hind 0 hu₁ hu₂ hne⟩

end Papers.arxiv_2510_04690

end
