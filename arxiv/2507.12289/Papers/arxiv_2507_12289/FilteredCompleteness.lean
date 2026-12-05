module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga V. Sipacheva, Mikhail G. Tkachenko,
   "The completeness of free Boolean topological groups", arXiv:2507.12289,
   https://arxiv.org/abs/2507.12289v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12289.SubgroupsAndFilteredSubsets
public import PaperLib.Topology.Algebra.Group.WeilCompleteness
public import PaperLib.Topology.UniformSpace.DieudonneComplete

/-!
# Completeness of Filtered Subsets $B_n(X)$ and Open Sequential Neighborhoods $W_D$

This module formalizes the three technical lemmas of Section 2 of `arXiv:2507.12289v1` leading to
the main completeness theorem:

1. **Lemma 2.9**: If $K \subseteq G$ is complete in the group uniformity of an
   abelian topological group $G$, then every Cauchy filter on $G$ either converges to a point of $K$
   or contains a set $F$ separated from $K$ by some neighborhood $V$ of $0$.
2. **Lemma 2.10**: If $X$ is Dieudonné complete, then each bounded-word-length
   subspace $B_n(X) \subseteq B(X, e)$ is complete in the uniformity inherited from the group
   uniformity of $B(X, e)$.
3. **Lemma 2.11**: For any sequence $D = (d_n)_{n \in \mathbb{N}}$ of continuous
   pseudometrics on a topological space $X$, the union
   $W_D = \bigcup_{n \in \mathbb{N}} (W_0 + \dots + W_n)$, where
   $W_n = \{x + y : d_n(x, y) < 1\}$, is an open neighborhood of $0$ in $B(X, e)$.

## Source correspondence

In `Boolean-free3.tex` (`arXiv:2507.12289v1`):

- Lemma 2.9 (`\label{Le:add1}`, lines 588–601): `cauchy_tendsto_or_exists_disjoint_add_nhds`.
- Lemma 2.10 (`\label{Le:modif}`, lines 642–646): `completeSpace_boundedLengthSubset`.
- Lemma 2.11 (`\label{Le:sum}`, lines 767–775): `pseudometricStepSet`, `seqSumNeighborhood`,
  `seqSumNeighborhood_mem_nhds_zero`, `isOpen_seqSumNeighborhood`.

## Implementation notes

- In Lemma 2.10 (`\label{Le:modif}`, line 715), the paper chooses $\varepsilon > 0$ with
  $\varepsilon \le 1/3$ and $\varepsilon < \varrho_0(x_i^*, e)$ for all $i \le n$, implicitly
  using $\varrho_0(x_i^*, e) \ge 1 > 0$ (which follows from $x_1^* + \dots + x_{i-1}^* +
  x_{i+1}^* + \dots + x_n^* \in B_{n-1}(X)$ and $(F_0 + V_{\varrho_0}) \cap B_{n-1}(X) =
  \emptyset$). In our formalization we deduce $1 \le \varrho_0(x_i^*, e)$ explicitly and set
  $\varepsilon = 1 / 3$.
- In Lemma 2.11 (`\label{Le:sum}`, line 811), for indices $i$ with $\varrho(x_i, y_i) = 0$, the
  paper chooses $k_i \in \mathbb{N}$ sufficiently large so that $\sum_{i=1}^m 2^{-k_i} <
  2\widehat{\varrho}(g, e) < 1$; if $\widehat{\varrho}(g, e) = 0$, $2\widehat{\varrho}(g, e) = 0$
  cannot strictly bound $\sum 2^{-k_i} > 0$, so we bound $\sum_{i=1}^m 2^{-(k_i + 1)} <
  2\widehat{\varrho}(g, e) + (1/2 - \widehat{\varrho}(g, e)) / 2 < 1$ directly.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_12289

public section

noncomputable section

open Filter Set Topology
open scoped Uniformity Pointwise

universe u

section FilteredCompleteness

private lemma topGraevExtension_pair_le {X : Type u} [TopologicalSpace X] {e : X}
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (x y : X) :
    topGraevExtension ϱ
      (FreeBooleanTopologicalGroup.of X e x + FreeBooleanTopologicalGroup.of X e y) 0 ≤
      ϱ x y := by
  have hrepr :
      pairReprSum X e [(x, y)] =
        FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup
          (FreeBooleanTopologicalGroup.of X e x + FreeBooleanTopologicalGroup.of X e y) := by
    simp [pairReprSum_cons, pairReprSum_nil, map_add,
      FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup_of]
  have hle := graevPrenorm_le_pairSum hϱ hrepr
  have hwt : pairSum ϱ [(x, y)] = ϱ x y := by simp [pairSum_cons, pairSum_nil]
  rw [topGraevExtension_zero_right, topGraevPrenorm_def]
  exact hle.trans_eq hwt

private lemma topGraevExtension_single_le {X : Type u} [TopologicalSpace X] {e : X}
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (x : X) :
    topGraevExtension ϱ (FreeBooleanTopologicalGroup.of X e x) 0 ≤ ϱ x e := by
  simpa [FreeBooleanTopologicalGroup.of_basepoint] using
    topGraevExtension_pair_le (e := e) hϱ x e

private lemma sumFinMap_eq_of_bij_support {X : Type u} [TopologicalSpace X] {e : X}
    {g : FreeBooleanTopologicalGroup X e} {n : ℕ} {x : Fin n → X}
    (hmem : ∀ i : Fin n, x i ∈ FreeBooleanTopologicalGroup.support g)
    (hinj : Function.Injective x) (hcard : (FreeBooleanTopologicalGroup.support g).card = n) :
    sumFinMap X e n x = g := by
  apply FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.injective
  simp only [sumFinMap_apply, map_sum, FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup_of]
  let f : Fin n → FreeBooleanTopologicalGroup.support g := fun i ↦ ⟨x i, hmem i⟩
  have hfinj : Function.Injective f := fun i j h ↦ hinj (Subtype.ext_iff.mp h)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp [Fintype.card_coe, hcard]⟩
  let eqv : Fin n ≃ FreeBooleanTopologicalGroup.support g := Equiv.ofBijective f hfbij
  have hsum :
      (∑ i : Fin n, GraevFreeBooleanGroup.of X e (x i)) =
        ∑ y ∈ FreeBooleanTopologicalGroup.support g, GraevFreeBooleanGroup.of X e y := by
    rw [← Finset.sum_coe_sort (FreeBooleanTopologicalGroup.support g)]
    exact Equiv.sum_comp eqv (fun s : FreeBooleanTopologicalGroup.support g ↦
      GraevFreeBooleanGroup.of X e s.1)
  rw [hsum]
  exact GraevFreeBooleanGroup.sum_support_of
    (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g)

private lemma mem_support_pair_sum_elim {X : Type u} {e : X}
    {k : ℕ} {u v : Fin k → X} {z : X}
    (hz : z ∈ GraevFreeBooleanGroup.support
      (∑ r : Fin k, (GraevFreeBooleanGroup.of X e (u r) +
        GraevFreeBooleanGroup.of X e (v r)))) :
    ∃ r : Fin k, z = u r ∨ z = v r := by
  classical
  rw [Finset.sum_add_distrib, GraevFreeBooleanGroup.mem_support_add_iff] at hz
  by_cases hzu :
      z ∈ GraevFreeBooleanGroup.support (∑ r : Fin k, GraevFreeBooleanGroup.of X e (u r))
  · obtain ⟨r, _, rfl⟩ := GraevFreeBooleanGroup.support_finset_sum_subset Finset.univ u hzu
    exact ⟨r, Or.inl rfl⟩
  · have hzv :
        z ∈ GraevFreeBooleanGroup.support (∑ r : Fin k, GraevFreeBooleanGroup.of X e (v r)) := by
      simp only [hzu, false_iff, Classical.not_not] at hz
      exact hz
    obtain ⟨r, _, rfl⟩ := GraevFreeBooleanGroup.support_finset_sum_subset Finset.univ v hzv
    exact ⟨r, Or.inr rfl⟩

/-- **Lemma 2.9**: If $K$ is a subset of an abelian topological group $G$
that is complete in the subspace uniformity inherited from the left group uniformity of $G$,
then every Cauchy filter $\mathscr{F}$ on $G$ either converges to a point of $K$ or admits
$F \in \mathscr{F}$ and an open neighborhood $V$ of $0$ with $K \cap (F + V) = \emptyset$. -/
theorem cauchy_tendsto_or_exists_disjoint_add_nhds {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {K : Set G}
    (hK : @CompleteSpace K ((IsTopologicalAddGroup.leftUniformSpace G).comap Subtype.val))
    {ℱ : Filter G} (hℱ : @Cauchy G (IsTopologicalAddGroup.leftUniformSpace G) ℱ) :
    (∃ x ∈ K, ℱ ≤ 𝓝 x) ∨ (∃ F ∈ ℱ, ∃ V ∈ 𝓝 (0 : G), IsOpen V ∧ K ∩ (F + V) = ∅) :=
  TopologicalAddGroup.cauchy_tendsto_or_exists_disjoint_add_nhds hK hℱ

/-- **Lemma 2.10**: If $X$ is Dieudonné complete, then for every
$n \in \mathbb{N}$ the bounded-word-length subset $B_n(X)$ equipped with the uniformity inherited
from the left group uniformity of `FreeBooleanTopologicalGroup X e` is complete. -/
theorem completeSpace_boundedLengthSubset (X : Type u) [TopologicalSpace X]
    (hX : TopologicalSpace.IsDieudonneComplete X) (e : X) (n : ℕ) :
    @CompleteSpace (boundedLengthSubset X e n)
      ((IsTopologicalAddGroup.leftUniformSpace (FreeBooleanTopologicalGroup X e)).comap
        Subtype.val) := by
  classical
  let G := FreeBooleanTopologicalGroup X e
  let U_G : UniformSpace G := IsTopologicalAddGroup.leftUniformSpace G
  induction n with
  | zero =>
    let u0 : UniformSpace (boundedLengthSubset X e 0) := U_G.comap Subtype.val
    let _ : UniformSpace (boundedLengthSubset X e 0) := u0
    refine { complete := fun {𝓕} _ ↦ ?_ }
    have h0_mem : (0 : G) ∈ boundedLengthSubset X e 0 := by simp
    refine ⟨⟨0, h0_mem⟩, fun U hU ↦ ?_⟩
    have huniv_sub : (Set.univ : Set (boundedLengthSubset X e 0)) ⊆ U := by
      rintro ⟨g, hg⟩ _
      have hg0 : g = 0 := by
        rw [boundedLengthSubset_zero, Set.mem_singleton_iff] at hg
        exact hg
      subst hg0
      exact mem_of_mem_nhds hU
    exact Filter.mem_of_superset Filter.univ_mem huniv_sub
  | succ n ih =>
    let K1 := boundedLengthSubset X e (n + 1)
    let K0 := boundedLengthSubset X e n
    let u1 : UniformSpace K1 := U_G.comap Subtype.val
    let _ : UniformSpace K1 := u1
    refine { complete := fun {𝓕} h𝓕 ↦ ?_ }
    have h𝓕_ne : 𝓕.NeBot := h𝓕.1
    let 𝓕_G : Filter G := Filter.map Subtype.val 𝓕
    have h𝓕G_cauchy : @Cauchy G U_G 𝓕_G := h𝓕.map uniformContinuous_comap
    rcases TopologicalAddGroup.cauchy_tendsto_or_exists_disjoint_add_nhds ih h𝓕G_cauchy with
      ⟨g₀, hg₀_K0, hg₀_lim⟩ | ⟨F₀_G, hF₀_G, U₀, hU₀, _, hdisj_U₀⟩
    · have hg₀_K1 : g₀ ∈ K1 := by
        rw [mem_boundedLengthSubset_iff_card_support_le] at hg₀_K0 ⊢
        omega
      refine ⟨⟨g₀, hg₀_K1⟩, ?_⟩
      rw [nhds_induced]
      exact Filter.tendsto_iff_comap.mp hg₀_lim
    · obtain ⟨ϱ₀, ⟨hϱ₀_ps, hϱ₀_cont⟩, hV₀_sub⟩ :=
        (hasBasis_nhds_zero_graevBall X e).mem_iff.mp hU₀
      let F₀ : Set K1 := Subtype.val ⁻¹' F₀_G
      have hF₀_mem : F₀ ∈ 𝓕 := hF₀_G
      have hdisj_V₀ : ∀ g ∈ F₀, ∀ v : G, topGraevExtension ϱ₀ v 0 < 1 → g.1 + v ∉ K0 := by
        intro g hg v hv hvK0
        have hmem : g.1 + v ∈ K0 ∩ (F₀_G + U₀) :=
          ⟨hvK0, Set.add_mem_add hg (hV₀_sub hv)⟩
        rw [hdisj_U₀] at hmem
        exact hmem
      have hcard_F₀ : ∀ g ∈ F₀, (FreeBooleanTopologicalGroup.support g.1).card = n + 1 := by
        intro g hg
        have hle : (FreeBooleanTopologicalGroup.support g.1).card ≤ n + 1 :=
          mem_boundedLengthSubset_iff_card_support_le.mp g.2
        have hgt : ¬ (FreeBooleanTopologicalGroup.support g.1).card ≤ n := by
          intro hlen
          have hgK0 : g.1 ∈ K0 := mem_boundedLengthSubset_iff_card_support_le.mpr hlen
          have hv0 : topGraevExtension ϱ₀ (0 : G) 0 < 1 := by
            simp [topGraevExtension_def, graevExtension_def, graevPrenorm_zero hϱ₀_ps]
          have hnot := hdisj_V₀ g hg 0 hv0
          rw [add_zero] at hnot
          exact hnot hgK0
        omega
      have hsep_F₀ : ∀ g ∈ F₀, ∀ x ∈ FreeBooleanTopologicalGroup.support g.1,
          ∀ y ∈ FreeBooleanTopologicalGroup.support g.1, x ≠ y → 1 ≤ ϱ₀ x y := by
        intro g hg x hx y hy hxy
        by_contra hlt_le
        have hlt : ϱ₀ x y < 1 := not_le.mp hlt_le
        let v : G := FreeBooleanTopologicalGroup.of X e x + FreeBooleanTopologicalGroup.of X e y
        have hv_ball : topGraevExtension ϱ₀ v 0 < 1 :=
          (topGraevExtension_pair_le hϱ₀_ps x y).trans_lt hlt
        have hsupp_gv :
            FreeBooleanTopologicalGroup.support (g.1 + v) =
              ((FreeBooleanTopologicalGroup.support g.1).erase x).erase y := by
          ext z
          have hxe : x ≠ e := FreeBooleanTopologicalGroup.ne_basepoint_of_mem_support hx
          have hye : y ≠ e := FreeBooleanTopologicalGroup.ne_basepoint_of_mem_support hy
          have hsupp_v :
              FreeBooleanTopologicalGroup.support v = {x, y} := by
            ext w
            dsimp only [v]
            rw [FreeBooleanTopologicalGroup.mem_support_add_iff,
              FreeBooleanTopologicalGroup.support_of_ne hxe,
              FreeBooleanTopologicalGroup.support_of_ne hye]
            simp only [Finset.mem_singleton, Finset.mem_insert]
            by_cases hwx : w = x <;> by_cases hwy : w = y <;> simp [hwx, hwy, hxy, hxy.symm]
          rw [FreeBooleanTopologicalGroup.mem_support_add_iff, hsupp_v]
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          by_cases hzy : z = y
          · subst hzy; simp [hy, hxy.symm]
          · by_cases hzx : z = x
            · subst hzx; simp [hx, hxy]
            · simp [hzx, hzy]
        have hcard_gv : (FreeBooleanTopologicalGroup.support (g.1 + v)).card ≤ n := by
          rw [hsupp_gv, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
            Finset.card_erase_of_mem hx, hcard_F₀ g hg]
          omega
        exact hdisj_V₀ g hg v hv_ball (mem_boundedLengthSubset_iff_card_support_le.mpr hcard_gv)
      have hbase_F₀ : ∀ g ∈ F₀, ∀ x ∈ FreeBooleanTopologicalGroup.support g.1, 1 ≤ ϱ₀ x e := by
        intro g hg x hx
        by_contra hlt_le
        have hlt : ϱ₀ x e < 1 := not_le.mp hlt_le
        let v : G := FreeBooleanTopologicalGroup.of X e x
        have hv_ball : topGraevExtension ϱ₀ v 0 < 1 :=
          (topGraevExtension_single_le hϱ₀_ps x).trans_lt hlt
        have hsupp_gv :
            FreeBooleanTopologicalGroup.support (g.1 + v) =
              (FreeBooleanTopologicalGroup.support g.1).erase x := by
          ext z
          have hxe : x ≠ e := FreeBooleanTopologicalGroup.ne_basepoint_of_mem_support hx
          dsimp only [v]
          rw [FreeBooleanTopologicalGroup.mem_support_add_iff,
            FreeBooleanTopologicalGroup.support_of_ne hxe]
          simp only [Finset.mem_singleton, Finset.mem_erase]
          by_cases hzx : z = x <;> by_cases hzg : z ∈ FreeBooleanTopologicalGroup.support g.1 <;>
            simp [hzx, hzg, hx]
        have hcard_gv : (FreeBooleanTopologicalGroup.support (g.1 + v)).card ≤ n := by
          rw [hsupp_gv, Finset.card_erase_of_mem hx, hcard_F₀ g hg]
          omega
        exact hdisj_V₀ g hg v hv_ball (mem_boundedLengthSubset_iff_card_support_le.mpr hcard_gv)
      let ϱ_star : X → X → ℝ := fun x y ↦ 3 * ϱ₀ x y
      have hϱ_star_ps : QuasiUniformity.IsPseudometric ϱ_star := by
        rw [QuasiUniformity.isPseudometric_iff]
        exact ⟨⟨⟨fun x y ↦ mul_nonneg (by positivity)
              (hϱ₀_ps.isQuasiPseudometric.isPremetric.nonneg x y),
            fun x ↦ by simp [ϱ_star, hϱ₀_ps.isQuasiPseudometric.isPremetric.self x]⟩,
          fun x y z ↦ by
            simp only [ϱ_star, ← mul_add]
            exact mul_le_mul_of_nonneg_left (hϱ₀_ps.isQuasiPseudometric.triangle x y z)
              (by positivity)⟩,
          fun x y ↦ by simp [ϱ_star, hϱ₀_ps.symm]⟩
      have hϱ_star_cont : QuasiUniformity.IsContinuousPremetric ϱ_star :=
        QuasiUniformity.isContinuousPremetric_iff.mpr
          (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp hϱ₀_cont))
      have hW_star_unif :
          {p : G × G | topGraevExtension ϱ_star p.1 p.2 < 1} ∈ U_G.uniformity := by
        obtain ⟨_, _, hunif⟩ :=
          TopologicalAddGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric
            (isPseudometric_topGraevExtension (e := e) hϱ_star_ps)
            (isContinuousPremetric_topGraevExtension (e := e) hϱ_star_ps hϱ_star_cont)
            (isLeftInvariantDist_topGraevExtension (e := e) ϱ_star) zero_lt_one
        exact hunif
      obtain ⟨F₁, hF₁_mem, hF₁_small⟩ :=
        (cauchy_iff.mp h𝓕).2
          {p : K1 × K1 | topGraevExtension ϱ_star p.1.1 p.2.1 < 1}
          (Filter.mem_comap.mpr ⟨{p : G × G | topGraevExtension ϱ_star p.1 p.2 < 1},
            hW_star_unif, fun _ hp ↦ hp⟩)
      let F_star : Set K1 := F₀ ∩ F₁
      have hF_star_mem : F_star ∈ 𝓕 := Filter.inter_mem hF₀_mem hF₁_mem
      have hF_star_ne : F_star.Nonempty := h𝓕_ne.nonempty_of_mem hF_star_mem
      obtain ⟨g_star, hg_star⟩ := hF_star_ne
      let x_star : Fin (n + 1) ≃ FreeBooleanTopologicalGroup.support g_star.1 :=
        (Fintype.equivFinOfCardEq
          ((Fintype.card_coe _).trans (hcard_F₀ g_star hg_star.1))).symm
      let O : Fin (n + 1) → Set X := fun i ↦ {x : X | ϱ₀ (x_star i).1 x ≤ 1 / 3}
      have hO_closed : ∀ i : Fin (n + 1), IsClosed (O i) := fun i ↦
        isClosed_le
          ((QuasiUniformity.isContinuousPremetric_iff.mp hϱ₀_cont).comp
            (continuous_const.prodMk continuous_id))
          continuous_const
      have hO_notMem_e : ∀ i : Fin (n + 1), e ∉ O i := by
        intro i heO
        have h1 := hbase_F₀ g_star hg_star.1 (x_star i).1 (x_star i).2
        change ϱ₀ (x_star i).1 e ≤ 1 / 3 at heO
        linarith
      have hO_disj : ∀ {i j : Fin (n + 1)}, i ≠ j → Disjoint (O i) (O j) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        have hne : (x_star i).1 ≠ (x_star j).1 := fun heq ↦
          hij (x_star.injective (Subtype.ext heq))
        have h1 := hsep_F₀ g_star hg_star.1 (x_star i).1 (x_star i).2 (x_star j).1 (x_star j).2 hne
        have htri := hϱ₀_ps.isQuasiPseudometric.triangle (x_star i).1 x (x_star j).1
        rw [hϱ₀_ps.symm x (x_star j).1] at htri
        change ϱ₀ (x_star i).1 x ≤ 1 / 3 at hxi
        change ϱ₀ (x_star j).1 x ≤ 1 / 3 at hxj
        linarith
      have hclose_pair : ∀ (g₁ g₂ : K1), g₁ ∈ F_star → g₂ ∈ F_star →
          ∀ {ϱ : X → X → ℝ}, QuasiUniformity.IsPseudometric ϱ →
          (∀ x y, ϱ_star x y ≤ ϱ x y) →
          topGraevExtension ϱ g₁.1 g₂.1 < 1 →
          ∀ x ∈ FreeBooleanTopologicalGroup.support g₁.1,
            ∃ y ∈ FreeBooleanTopologicalGroup.support g₂.1, ϱ x y < 1 := by
        intro g₁ g₂ hg₁ hg₂ ϱ hϱ hϱ_ge hdist x hx
        by_cases hx2 : x ∈ FreeBooleanTopologicalGroup.support g₂.1
        · exact ⟨x, hx2, by simp [hϱ.isQuasiPseudometric.isPremetric.self x]⟩
        · let h : G := g₁.1 + g₂.1
          have hxh : x ∈ FreeBooleanTopologicalGroup.support h := by
            dsimp only [h]
            rw [FreeBooleanTopologicalGroup.mem_support_add_iff]
            simp [hx, hx2]
          have hh_ne : h ≠ 0 := FreeBooleanTopologicalGroup.support_nonempty_iff.mp ⟨x, hxh⟩
          have hwt_lt :
              graevPrenorm ϱ (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup h) < 1 := by
            have hsum_eq : FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g₁.1 +
                FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g₂.1 =
                FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup h :=
              (map_add _ g₁.1 g₂.1).symm
            rw [topGraevExtension_def, graevExtension_def, hsum_eq] at hdist
            exact hdist
          obtain ⟨k, u, v, _, hinj, hsum_h, hwt_h, heven_h, hodd_h⟩ :=
            exists_pairwiseDistinct_representation_eq_graevPrenorm (e := e) hϱ
              (show FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup h ≠ 0 from hh_ne)
          have hpair_lt : ∀ r : Fin k, ϱ (u r) (v r) < 1 := by
            intro r
            have hterm_le : ϱ (u r) (v r) ≤ ∑ s : Fin k, ϱ (u s) (v s) :=
              Finset.single_le_sum
                (fun s _ ↦ hϱ.isQuasiPseudometric.isPremetric.nonneg _ _)
                (Finset.mem_univ r)
            exact hterm_le.trans_lt (hwt_h ▸ hwt_lt)
          have hrange_sub :
              Set.range (Sum.elim u v) ⊆
                insert e (FreeBooleanTopologicalGroup.support h : Set X) := by
            by_cases hev : Even (FreeBooleanTopologicalGroup.support h).card
            · obtain ⟨_, hr⟩ := heven_h hev
              rw [hr]; exact Set.subset_insert _ _
            · obtain ⟨_, _, _, hr⟩ := hodd_h (Nat.not_even_iff_odd.mp hev)
              rw [hr]; rfl
          have hxh_alg : x ∈ GraevFreeBooleanGroup.support
              (∑ r : Fin k, (GraevFreeBooleanGroup.of X e (u r) +
                GraevFreeBooleanGroup.of X e (v r))) := by
            rw [hsum_h]; exact hxh
          obtain ⟨r, hr_eq⟩ := mem_support_pair_sum_elim hxh_alg
          let y : X := if x = u r then v r else u r
          have hy_range : y ∈ Set.range (Sum.elim u v) := by
            dsimp only [y]
            split_ifs
            · exact ⟨Sum.inr r, rfl⟩
            · exact ⟨Sum.inl r, rfl⟩
          have hxy_wt : ϱ x y < 1 := by
            rcases hr_eq with rfl | rfl
            · simp only [y, ↓reduceIte]
              exact hpair_lt r
            · by_cases huv : v r = u r
              · simp [y, huv, hϱ.isQuasiPseudometric.isPremetric.self]
              · simp only [y, huv, ↓reduceIte]
                rw [hϱ.symm]
                exact hpair_lt r
          have hy_ne_e : y ≠ e := by
            intro hye
            have h3 : 3 * ϱ₀ x e < 1 := by
              simpa [ϱ_star, hye] using (hϱ_ge x y).trans_lt hxy_wt
            have h1 := hbase_F₀ g₁ hg₁.1 x hx
            linarith
          have hy_supp_h : y ∈ FreeBooleanTopologicalGroup.support h := by
            have hy_ins := hrange_sub hy_range
            simp only [Set.mem_insert_iff, Finset.mem_coe] at hy_ins
            exact hy_ins.resolve_left hy_ne_e
          have hy_not_g1 : y ∉ FreeBooleanTopologicalGroup.support g₁.1 := by
            intro hy1
            have hy_ne_x : y ≠ x := by
              dsimp only [y]
              split_ifs with hxu
              · intro hyu
                exact Sum.inl_ne_inr
                  (hinj (show Sum.elim u v (Sum.inl r) = Sum.elim u v (Sum.inr r) from
                    hxu.symm.trans hyu.symm))
              · exact fun hyu ↦ hxu hyu.symm
            have h3 : 3 * ϱ₀ x y < 1 := by
              simpa [ϱ_star] using (hϱ_ge x y).trans_lt hxy_wt
            have h1 := hsep_F₀ g₁ hg₁.1 x hx y hy1 hy_ne_x.symm
            linarith
          have hy_supp_g2 : y ∈ FreeBooleanTopologicalGroup.support g₂.1 := by
            dsimp only [h] at hy_supp_h
            rw [FreeBooleanTopologicalGroup.mem_support_add_iff] at hy_supp_h
            simp only [hy_not_g1, false_iff, Classical.not_not] at hy_supp_h
            exact hy_supp_h
          exact ⟨y, hy_supp_g2, hxy_wt⟩
      have hex_unique_coord : ∀ (g : K1), g ∈ F_star → ∀ i : Fin (n + 1),
          ∃! y : X, y ∈ FreeBooleanTopologicalGroup.support g.1 ∧ y ∈ O i := by
        intro g hg i
        obtain ⟨y, hy_supp, hy_lt⟩ :=
          hclose_pair g_star g hg_star hg hϱ_star_ps (fun _ _ ↦ le_rfl)
            (hF₁_small (Set.mk_mem_prod hg_star.2 hg.2)) (x_star i).1 (x_star i).2
        have hyO : y ∈ O i := by
          change ϱ₀ (x_star i).1 y ≤ 1 / 3
          change 3 * ϱ₀ (x_star i).1 y < 1 at hy_lt
          linarith
        refine ⟨y, ⟨hy_supp, hyO⟩, fun y' ⟨hy'_supp, hy'_O⟩ ↦ ?_⟩
        by_contra hne
        have h1 := hsep_F₀ g hg.1 y' hy'_supp y hy_supp hne
        have htri := hϱ₀_ps.isQuasiPseudometric.triangle y' (x_star i).1 y
        rw [hϱ₀_ps.symm y' (x_star i).1] at htri
        change ϱ₀ (x_star i).1 y' ≤ 1 / 3 at hy'_O
        change ϱ₀ (x_star i).1 y ≤ 1 / 3 at hyO
        linarith
      let coord : K1 → Fin (n + 1) → X := fun g i ↦
        if hg : g ∈ F_star then Classical.choose (hex_unique_coord g hg i).exists
        else e
      have hcoord_spec : ∀ {g : K1} (hg : g ∈ F_star) (i : Fin (n + 1)),
          coord g i ∈ FreeBooleanTopologicalGroup.support g.1 ∧ coord g i ∈ O i := by
        intro g hg i
        simp only [coord, dite_eq_left hg]
        exact Classical.choose_spec (hex_unique_coord g hg i).exists
      have hcoord_sum : ∀ {g : K1} (hg : g ∈ F_star), sumFinMap X e (n + 1) (coord g) = g.1 := by
        intro g hg
        refine sumFinMap_eq_of_bij_support (fun i ↦ (hcoord_spec hg i).1) ?_
          (hcard_F₀ g hg.1)
        intro i j hij
        by_contra hne
        exact Set.disjoint_left.mp (hO_disj hne) (hcoord_spec hg i).2
          (hij ▸ (hcoord_spec hg j).2)
      let 𝓖 : Filter (Fin (n + 1) → X) := Filter.map coord 𝓕
      have h𝓖_cauchy : @Cauchy (Fin (n + 1) → X)
          (@Pi.uniformSpace (Fin (n + 1)) (fun _ ↦ X)
            (fun _ ↦ TopologicalSpace.fineUniformSpace X)) 𝓖 := by
        let uX := TopologicalSpace.fineUniformSpace X
        let _ : UniformSpace X := uX
        refine cauchy_iff.mpr ⟨h𝓕_ne.map _, fun S hS ↦ ?_⟩
        rw [Pi.uniformity, Filter.mem_iInf_of_finite] at hS
        obtain ⟨t, ht_unif, rfl⟩ := hS
        have hS_i : ∀ i : Fin (n + 1),
            ∃ F_i ∈ 𝓕, F_i ×ˢ F_i ⊆ (Prod.map coord coord) ⁻¹' t i := by
          intro i
          have hti := ht_unif i
          rw [Filter.mem_comap] at hti
          obtain ⟨E_i, hE_i, hE_sub⟩ := hti
          obtain ⟨ϱ_i, hϱ_i_ps, hϱ_i_cont, hϱ_i_sub⟩ :=
            TopologicalSpace.mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric.mp
              hE_i
          let ϱ' : X → X → ℝ := fun x y ↦ max (4 * ϱ_star x y) (ϱ_i x y)
          have hϱ'_ps : QuasiUniformity.IsPseudometric ϱ' := by
            rw [QuasiUniformity.isPseudometric_iff]
            exact ⟨⟨⟨fun x y ↦ le_max_of_le_left
                  (mul_nonneg (by positivity)
                    (hϱ_star_ps.isQuasiPseudometric.isPremetric.nonneg x y)),
                fun x ↦ by simp [ϱ', hϱ_star_ps.isQuasiPseudometric.isPremetric.self x,
                  hϱ_i_ps.isQuasiPseudometric.isPremetric.self x]⟩,
              fun x y z ↦ max_le
                ((mul_le_mul_of_nonneg_left (hϱ_star_ps.isQuasiPseudometric.triangle x y z)
                  (by positivity)).trans
                  (by rw [mul_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _)))
                ((hϱ_i_ps.isQuasiPseudometric.triangle x y z).trans
                  (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩,
              fun x y ↦ by simp [ϱ', hϱ_star_ps.symm, hϱ_i_ps.symm]⟩
          have hϱ'_cont : QuasiUniformity.IsContinuousPremetric ϱ' :=
            QuasiUniformity.isContinuousPremetric_iff.mpr
              ((continuous_const.mul
                (QuasiUniformity.isContinuousPremetric_iff.mp hϱ_star_cont)).max
                (QuasiUniformity.isContinuousPremetric_iff.mp hϱ_i_cont))
          have hW'_unif :
              {p : G × G | topGraevExtension ϱ' p.1 p.2 < 1} ∈ U_G.uniformity := by
            obtain ⟨_, _, hunif⟩ :=
              TopologicalAddGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric
                (isPseudometric_topGraevExtension (e := e) hϱ'_ps)
                (isContinuousPremetric_topGraevExtension (e := e) hϱ'_ps hϱ'_cont)
                (isLeftInvariantDist_topGraevExtension (e := e) ϱ') zero_lt_one
            exact hunif
          obtain ⟨F_i', hF_i'_mem, hF_i'_small⟩ :=
            (cauchy_iff.mp h𝓕).2
              {p : K1 × K1 | topGraevExtension ϱ' p.1.1 p.2.1 < 1}
              (Filter.mem_comap.mpr ⟨{p : G × G | topGraevExtension ϱ' p.1 p.2 < 1},
                hW'_unif, fun _ hp ↦ hp⟩)
          refine ⟨F_star ∩ F_i', Filter.inter_mem hF_star_mem hF_i'_mem, ?_⟩
          rintro ⟨g₁, g₂⟩ ⟨hg₁, hg₂⟩
          have hge_star : ∀ x y, ϱ_star x y ≤ ϱ' x y := fun x y ↦ by
            have hnn := hϱ_star_ps.isQuasiPseudometric.isPremetric.nonneg x y
            exact (by linarith : ϱ_star x y ≤ 4 * ϱ_star x y).trans (le_max_left _ _)
          obtain ⟨y, hy_supp, hy_lt⟩ :=
            hclose_pair g₁ g₂ hg₁.1 hg₂.1 hϱ'_ps hge_star
              (hF_i'_small (Set.mk_mem_prod hg₁.2 hg₂.2)) (coord g₁ i) (hcoord_spec hg₁.1 i).1
          have hy_eq : y = coord g₂ i := by
            by_contra hne
            have hsep := hsep_F₀ g₂ hg₂.1.1 y hy_supp (coord g₂ i) (hcoord_spec hg₂.1 i).1 hne
            have h12 : 4 * (3 * ϱ₀ (coord g₁ i) y) < 1 :=
              (le_max_left _ _ : 4 * ϱ_star _ _ ≤ ϱ' _ _).trans_lt hy_lt
            have hc1 : ϱ₀ (x_star i).1 (coord g₁ i) ≤ 1 / 3 := (hcoord_spec hg₁.1 i).2
            have hc2 : ϱ₀ (x_star i).1 (coord g₂ i) ≤ 1 / 3 := (hcoord_spec hg₂.1 i).2
            have htri1 := hϱ₀_ps.isQuasiPseudometric.triangle y (coord g₁ i) (x_star i).1
            have htri2 := hϱ₀_ps.isQuasiPseudometric.triangle y (x_star i).1 (coord g₂ i)
            rw [hϱ₀_ps.symm y (coord g₁ i), hϱ₀_ps.symm (coord g₁ i) (x_star i).1] at htri1
            linarith
          have hϱ_i_lt : ϱ_i (coord g₁ i) (coord g₂ i) < 1 :=
            hy_eq ▸ (le_max_right _ _ : ϱ_i _ _ ≤ ϱ' _ _).trans_lt hy_lt
          exact hE_sub (hϱ_i_sub hϱ_i_lt)
        choose F_i hF_i hF_i_sub using hS_i
        refine ⟨coord '' (⋂ i : Fin (n + 1), F_i i),
          Filter.image_mem_map (Filter.iInter_mem.mpr hF_i), ?_⟩
        rintro ⟨x₁, x₂⟩ ⟨⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩⟩
        rw [Set.mem_iInter] at hg₁ hg₂ ⊢
        intro i
        exact hF_i_sub i (Set.mk_mem_prod (hg₁ i) (hg₂ i))
      have hPi_complete : @CompleteSpace (Fin (n + 1) → X)
          (@Pi.uniformSpace (Fin (n + 1)) (fun _ ↦ X)
            (fun _ ↦ TopologicalSpace.fineUniformSpace X)) := by
        let _ : UniformSpace X := TopologicalSpace.fineUniformSpace X
        have hcr : CompletelyRegularSpace X :=
          @TopologicalSpace.IsDieudonneComplete.completelyRegularSpace X ‹TopologicalSpace X› hX
        have hcs : CompleteSpace X :=
          (TopologicalSpace.isDieudonneComplete_iff_completeSpace_fineUniformSpace X).mp hX
        exact @Pi.complete (Fin (n + 1)) (fun _ ↦ X)
          (fun _ ↦ TopologicalSpace.fineUniformSpace X) (fun _ ↦ hcs)
      obtain ⟨x_lim, hx_lim⟩ := @CompleteSpace.complete (Fin (n + 1) → X)
        (@Pi.uniformSpace (Fin (n + 1)) (fun _ ↦ X)
          (fun _ ↦ TopologicalSpace.fineUniformSpace X)) hPi_complete 𝓖 h𝓖_cauchy
      have htop_pi :
          (@Pi.uniformSpace (Fin (n + 1)) (fun _ ↦ X)
            (fun _ ↦ TopologicalSpace.fineUniformSpace X)).toTopologicalSpace =
            Pi.topologicalSpace := by
        have : CompletelyRegularSpace X := hX.completelyRegularSpace
        change @Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ X)
          (fun _ ↦ (TopologicalSpace.fineUniformSpace X).toTopologicalSpace) =
          Pi.topologicalSpace
        rw [TopologicalSpace.fineUniformSpace_toTopologicalSpace_eq]
      rw [htop_pi] at hx_lim
      let g_lim : K1 := ⟨sumFinMap X e (n + 1) x_lim, ⟨x_lim, rfl⟩⟩
      refine ⟨g_lim, ?_⟩
      rw [nhds_induced]
      have hsum_tendsto :
          Filter.map (fun g : K1 ↦ sumFinMap X e (n + 1) (coord g)) 𝓕 ≤ 𝓝 g_lim.1 :=
        (Filter.map_mono hx_lim).trans
          (continuous_sumFinMap X e (n + 1)).continuousAt.tendsto
      have hev_eq : (fun g : K1 ↦ sumFinMap X e (n + 1) (coord g)) =ᶠ[𝓕] Subtype.val :=
        Filter.mem_of_superset hF_star_mem fun g hg ↦ hcoord_sum hg
      rw [Filter.map_congr hev_eq] at hsum_tendsto
      exact Filter.tendsto_iff_comap.mp hsum_tendsto

/-- The set $W_d = \{x + y \in B(X, e) : d(x, y) < 1\} \subseteq B_2(X)$ determined by a
pseudometric $d$ on $X$. -/
@[expose] def pseudometricStepSet (X : Type u) [TopologicalSpace X] (e : X) (d : X → X → ℝ) :
    Set (FreeBooleanTopologicalGroup X e) :=
  {g : FreeBooleanTopologicalGroup X e |
    ∃ x y : X, d x y < 1 ∧
      g = FreeBooleanTopologicalGroup.of X e x + FreeBooleanTopologicalGroup.of X e y}

/-- The sequential sum neighborhood
$W_D = \bigcup_{n \in \mathbb{N}} (W_{d_0} + \dots + W_{d_n}) \subseteq B(X, e)$ associated with a
sequence $D = (d_n)_{n \in \mathbb{N}}$ of pseudometrics on $X$. -/
@[expose] def seqSumNeighborhood (X : Type u) [TopologicalSpace X] (e : X)
    (d : ℕ → X → X → ℝ) : Set (FreeBooleanTopologicalGroup X e) :=
  {g : FreeBooleanTopologicalGroup X e |
    ∃ (n : ℕ) (w : Fin (n + 1) → FreeBooleanTopologicalGroup X e),
      (∀ i : Fin (n + 1), w i ∈ pseudometricStepSet X e (d i)) ∧
        g = ∑ i : Fin (n + 1), w i}

private lemma zero_mem_pseudometricStepSet {X : Type u} [TopologicalSpace X] {e : X}
    {d : X → X → ℝ} (hd : QuasiUniformity.IsPseudometric d) :
    (0 : FreeBooleanTopologicalGroup X e) ∈ pseudometricStepSet X e d :=
  ⟨e, e, by simp [hd.isQuasiPseudometric.isPremetric.self e], by simp⟩

/-- **Lemma 2.11 (part 1)**: For every sequence $(d_n)_{n \in \mathbb{N}}$ of
continuous pseudometrics on $X$, the set $W_D$ is a neighborhood of $0$ in
`FreeBooleanTopologicalGroup X e`. -/
theorem seqSumNeighborhood_mem_nhds_zero (X : Type u) [TopologicalSpace X] (e : X)
    {d : ℕ → X → X → ℝ} (hd_ps : ∀ n, QuasiUniformity.IsPseudometric (d n))
    (hd_cont : ∀ n, QuasiUniformity.IsContinuousPremetric (d n)) :
    seqSumNeighborhood X e d ∈ 𝓝 (0 : FreeBooleanTopologicalGroup X e) := by
  classical
  let p : ℕ → X → X → ℝ := fun j x y ↦ ∑ i ∈ Finset.range (2 ^ (j + 2)), d i x y
  have hp_ps : ∀ j : ℕ, QuasiUniformity.IsPseudometric (p j) := by
    intro j
    rw [QuasiUniformity.isPseudometric_iff]
    refine ⟨⟨⟨fun x y ↦ Finset.sum_nonneg fun i _ ↦
          (hd_ps i).isQuasiPseudometric.isPremetric.nonneg x y,
        fun x ↦ by simp [p, (hd_ps _).isQuasiPseudometric.isPremetric.self x]⟩,
      fun x y z ↦ ?_⟩,
      fun x y ↦ by
        simp only [p]
        exact Finset.sum_congr rfl fun i _ ↦ (hd_ps i).symm x y⟩
    simp only [p, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hd_ps i).isQuasiPseudometric.triangle x y z
  have hp_cont : ∀ j : ℕ, QuasiUniformity.IsContinuousPremetric (p j) := by
    intro j
    rw [QuasiUniformity.isContinuousPremetric_iff]
    have hgen : ∀ s : Finset ℕ, Continuous (fun q : X × X ↦ ∑ i ∈ s, d i q.1 q.2) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp only [Finset.sum_empty]
        exact continuous_const
      · intro i s hi ihs
        simp only [Finset.sum_insert hi]
        exact (QuasiUniformity.isContinuousPremetric_iff.mp (hd_cont i)).add ihs
    exact hgen (Finset.range (2 ^ (j + 2)))
  obtain ⟨ϱ, hϱ_ps, hϱ_cont, hϱ_dom⟩ :=
    TopologicalSpace.exists_continuous_pseudometric_of_seq hp_ps hp_cont
  have hball_nhds : {g : FreeBooleanTopologicalGroup X e | topGraevExtension ϱ g 0 < 1 / 2} ∈
      𝓝 (0 : FreeBooleanTopologicalGroup X e) := by
    let ϱ2 : X → X → ℝ := fun x y ↦ 2 * ϱ x y
    have hϱ2_ps : QuasiUniformity.IsPseudometric ϱ2 := by
      rw [QuasiUniformity.isPseudometric_iff]
      exact ⟨⟨⟨fun x y ↦ mul_nonneg zero_le_two
            (hϱ_ps.isQuasiPseudometric.isPremetric.nonneg x y),
          fun x ↦ by simp [ϱ2, hϱ_ps.isQuasiPseudometric.isPremetric.self x]⟩,
        fun x y z ↦ by
          simp only [ϱ2, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hϱ_ps.isQuasiPseudometric.triangle x y z) zero_le_two⟩,
        fun x y ↦ by simp [ϱ2, hϱ_ps.symm]⟩
    have hϱ2_cont : QuasiUniformity.IsContinuousPremetric ϱ2 :=
      QuasiUniformity.isContinuousPremetric_iff.mpr
        (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp hϱ_cont))
    have hmem2 := (hasBasis_nhds_zero_graevBall X e).mem_of_mem ⟨hϱ2_ps, hϱ2_cont⟩
    refine Filter.mem_of_superset hmem2 fun g hg ↦ ?_
    simp only [Set.mem_ofPred_eq] at hg ⊢
    by_cases hg0 : g = 0
    · subst hg0
      simp [topGraevExtension_def, graevExtension_def, graevPrenorm_zero hϱ_ps]
    · obtain ⟨k, u, v, _, _, hsum, hwt2, _, _⟩ :=
        exists_pairwiseDistinct_representation_eq_graevPrenorm (e := e) hϱ2_ps
          (show FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g ≠ 0 from hg0)
      have hrepr :
          pairReprSum X e ((Finset.univ : Finset (Fin k)).toList.map fun i ↦ (u i, v i)) =
            FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g := by
        have hgen : ∀ (l : List (Fin k)), l.Nodup →
            pairReprSum X e (l.map fun i ↦ (u i, v i)) =
              ∑ i ∈ l.toFinset, (GraevFreeBooleanGroup.of X e (u i) +
                GraevFreeBooleanGroup.of X e (v i)) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons i l ihl =>
            intro hnd
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, pairReprSum_cons, List.toFinset_cons]
            rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ihl hnd.2]
        simpa [hsum] using hgen (Finset.univ : Finset (Fin k)).toList (Finset.nodup_toList _)
      have hwt_pair :
          pairSum ϱ ((Finset.univ : Finset (Fin k)).toList.map fun i ↦ (u i, v i)) =
            ∑ i : Fin k, ϱ (u i) (v i) := by
        have hgen : ∀ (l : List (Fin k)), l.Nodup →
            pairSum ϱ (l.map fun i ↦ (u i, v i)) = ∑ i ∈ l.toFinset, ϱ (u i) (v i) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons i l ihl =>
            intro hnd
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, pairSum_cons, List.toFinset_cons]
            rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ihl hnd.2]
        simpa using hgen (Finset.univ : Finset (Fin k)).toList (Finset.nodup_toList _)
      have hle2 : 2 * topGraevExtension ϱ g 0 ≤ topGraevExtension ϱ2 g 0 := by
        rw [topGraevExtension_zero_right, topGraevPrenorm_def,
          topGraevExtension_zero_right, topGraevPrenorm_def, hwt2]
        have h1 : graevPrenorm ϱ (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g) ≤
            ∑ i : Fin k, ϱ (u i) (v i) := by
          rw [← hwt_pair]
          exact graevPrenorm_le_pairSum hϱ_ps hrepr
        have h2 : ∑ i : Fin k, ϱ2 (u i) (v i) = 2 * ∑ i : Fin k, ϱ (u i) (v i) := by
          simp [ϱ2, Finset.mul_sum]
        linarith
      linarith
  refine Filter.mem_of_superset hball_nhds fun g hg ↦ ?_
  simp only [Set.mem_ofPred_eq] at hg
  by_cases hg0 : g = 0
  · subst hg0
    exact ⟨0, fun _ ↦ 0, fun i ↦ zero_mem_pseudometricStepSet (hd_ps i.1), by simp⟩
  · obtain ⟨m, u, v, hm_pos, _, hsum_g, hwt_g, _, _⟩ :=
      exists_pairwiseDistinct_representation_eq_graevPrenorm (e := e) hϱ_ps
        (show FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g ≠ 0 from hg0)
    let S_wt : ℝ := ∑ i : Fin m, ϱ (u i) (v i)
    have hS_lt : S_wt < 1 / 2 := by
      have h0 : topGraevExtension ϱ g 0 = S_wt := by
        simpa [topGraevExtension_zero_right, topGraevPrenorm_def, S_wt] using hwt_g
      linarith
    have hrem_pos : 0 < (1 / 2 - S_wt) / (2 * (m : ℝ)) := by
      have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      positivity
    have htend_half : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact h0.comp (tendsto_add_atTop_nat 1)
    have hex_ki : ∀ i : Fin m,
        ∃ k : ℕ, ϱ (u i) (v i) < (1 / 2 : ℝ) ^ (k + 1) ∧
          (1 / 2 : ℝ) ^ (k + 1) ≤ 2 * ϱ (u i) (v i) + (1 / 2 - S_wt) / (2 * (m : ℝ)) := by
      intro i
      have hnonneg : 0 ≤ ϱ (u i) (v i) :=
        hϱ_ps.isQuasiPseudometric.isPremetric.nonneg _ _
      by_cases hpos_i : 0 < ϱ (u i) (v i)
      · obtain ⟨N, hN⟩ :=
          Filter.eventually_atTop.mp (htend_half.eventually (Iic_mem_nhds hpos_i))
        let P : ℕ → Prop := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) ≤ ϱ (u i) (v i)
        have hP_ex : ∃ k, P k := ⟨N, hN N le_rfl⟩
        let k₀ := Nat.find hP_ex
        have hk₀_spec : (1 / 2 : ℝ) ^ (k₀ + 1) ≤ ϱ (u i) (v i) := Nat.find_spec hP_ex
        have hk₀_ne : k₀ ≠ 0 := by
          intro h0
          have hle_S : ϱ (u i) (v i) ≤ S_wt :=
            Finset.single_le_sum
              (fun j _ ↦ hϱ_ps.isQuasiPseudometric.isPremetric.nonneg _ _)
              (Finset.mem_univ i)
          simp only [h0, zero_add, pow_one] at hk₀_spec
          linarith
        obtain ⟨k, hk₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
        rw [hk₀_eq, Nat.succ_eq_add_one] at hk₀_spec
        have hlt_k : ϱ (u i) (v i) < (1 / 2 : ℝ) ^ (k + 1) := by
          have hlt_k₀ : k < k₀ := by
            rw [hk₀_eq]
            exact Nat.lt_succ_self k
          have hnot : ¬ (1 / 2 : ℝ) ^ (k + 1) ≤ ϱ (u i) (v i) :=
            Nat.find_min hP_ex hlt_k₀
          exact lt_of_not_ge hnot
        refine ⟨k, hlt_k, ?_⟩
        have hpow : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 1 + 1) := by
          rw [pow_succ']
          ring
        linarith
      · have hzero : ϱ (u i) (v i) = 0 := le_antisymm (not_lt.mp hpos_i) hnonneg
        obtain ⟨k, hk⟩ :=
          Filter.eventually_atTop.mp (htend_half.eventually (Iio_mem_nhds hrem_pos))
        refine ⟨k, ?_, ?_⟩
        · rw [hzero]; positivity
        · rw [hzero]; linarith [hk k le_rfl]
    let k : Fin m → ℕ := fun i ↦ Classical.choose (hex_ki i)
    have hk_lt : ∀ i : Fin m, ϱ (u i) (v i) < (1 / 2 : ℝ) ^ (k i + 1) := fun i ↦
      (Classical.choose_spec (hex_ki i)).1
    have hk_bd : ∀ i : Fin m,
        (1 / 2 : ℝ) ^ (k i + 1) ≤ 2 * ϱ (u i) (v i) + (1 / 2 - S_wt) / (2 * (m : ℝ)) := fun i ↦
      (Classical.choose_spec (hex_ki i)).2
    have hsum_pow_lt : ∑ i : Fin m, (1 / 2 : ℝ) ^ (k i + 1) < 1 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc ∑ i : Fin m, (1 / 2 : ℝ) ^ (k i + 1)
          ≤ ∑ i : Fin m, (2 * ϱ (u i) (v i) + (1 / 2 - S_wt) / (2 * (m : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hk_bd i
        _ = 2 * S_wt + (m : ℝ) * ((1 / 2 - S_wt) / (2 * (m : ℝ))) := by
            simp [Finset.sum_add_distrib, ← Finset.mul_sum, S_wt]
        _ = 2 * S_wt + (1 / 2 - S_wt) / 2 := by
            congr 1
            field_simp [hm_ne]
        _ < 1 := by linarith
    let bucket : ℕ → Finset (Fin m) := fun j ↦
      (Finset.univ : Finset (Fin m)).filter (fun i ↦ k i = j)
    have hbucket_card : ∀ j : ℕ, (bucket j).card < 2 ^ (j + 1) := by
      intro j
      have hsum_bucket :
          ((bucket j).card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤
            ∑ i : Fin m, (1 / 2 : ℝ) ^ (k i + 1) := by
        calc ((bucket j).card : ℝ) * (1 / 2 : ℝ) ^ (j + 1)
            = ∑ _i ∈ bucket j, (1 / 2 : ℝ) ^ (j + 1) := by simp
          _ = ∑ i ∈ bucket j, (1 / 2 : ℝ) ^ (k i + 1) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.mp hi).2]
          _ ≤ ∑ i : Fin m, (1 / 2 : ℝ) ^ (k i + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity
      have hlt_real : ((bucket j).card : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by
        have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        have h1 : ((bucket j).card : ℝ) * ((1 / 2 : ℝ) ^ (j + 1)) < 1 :=
          hsum_bucket.trans_lt hsum_pow_lt
        rw [one_div, inv_pow, mul_inv_lt_iff₀ hpos_pow, one_mul] at h1
        exact_mod_cast h1
      exact Nat.cast_lt.mp hlt_real
    let eqv : ∀ j : ℕ, Fin (bucket j).card ≃ bucket j := fun j ↦
      (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let K : ℕ := Finset.univ.sup k
    let N : ℕ := 2 ^ (K + 2) - 1
    have hN_eq : N + 1 = 2 ^ (K + 2) := Nat.sub_add_cancel (Nat.one_le_two_pow)
    let r_of : ∀ i : Fin m, Fin (bucket (k i)).card := fun i ↦
      (eqv (k i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hpos_lt : ∀ i : Fin m, 2 ^ (k i + 1) + (r_of i).1 < N + 1 := by
      intro i
      have hr_lt : (r_of i).1 < 2 ^ (k i + 1) := (r_of i).2.trans (hbucket_card (k i))
      have hk_le : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
      have hpow_le : 2 ^ (k i + 2) ≤ 2 ^ (K + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have htwo : 2 ^ (k i + 2) = 2 ^ (k i + 1) + 2 ^ (k i + 1) := by
        rw [pow_succ']; omega
      omega
    let pos_of : Fin m → Fin (N + 1) := fun i ↦ ⟨2 ^ (k i + 1) + (r_of i).1, hpos_lt i⟩
    have hpos_inj : Function.Injective pos_of := by
      intro i₁ i₂ heq
      have hval : 2 ^ (k i₁ + 1) + (r_of i₁).1 = 2 ^ (k i₂ + 1) + (r_of i₂).1 :=
        congrArg Fin.val heq
      have hk_eq : k i₁ = k i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hr1 : (r_of i₁).1 < 2 ^ (k i₁ + 1) :=
            (r_of i₁).2.trans (hbucket_card (k i₁))
          have hpow : 2 ^ (k i₁ + 2) ≤ 2 ^ (k i₂ + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have htwo : 2 ^ (k i₁ + 2) = 2 ^ (k i₁ + 1) + 2 ^ (k i₁ + 1) := by
            rw [pow_succ']; omega
          omega
        · have hr2 : (r_of i₂).1 < 2 ^ (k i₂ + 1) :=
            (r_of i₂).2.trans (hbucket_card (k i₂))
          have hpow : 2 ^ (k i₂ + 2) ≤ 2 ^ (k i₁ + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have htwo : 2 ^ (k i₂ + 2) = 2 ^ (k i₂ + 1) + 2 ^ (k i₂ + 1) := by
            rw [pow_succ']; omega
          omega
      have hpow_eq : 2 ^ (k i₁ + 1) = 2 ^ (k i₂ + 1) := congrArg (fun j ↦ 2 ^ (j + 1)) hk_eq
      have hr_val : (r_of i₁).1 = (r_of i₂).1 := by omega
      have hidx_eq : ∀ {j₁ j₂ : ℕ} (hj : j₁ = j₂)
          (r₁ : Fin (bucket j₁).card) (r₂ : Fin (bucket j₂).card),
          r₁.1 = r₂.1 → (eqv j₁ r₁).1 = (eqv j₂ r₂).1 := by
        rintro j₁ _ rfl r₁ r₂ hr
        exact congrArg Subtype.val (congrArg (eqv j₁) (Fin.ext hr))
      have hsub1 : (eqv (k i₁) (r_of i₁)).1 = i₁ := by simp [r_of]
      have hsub2 : (eqv (k i₂) (r_of i₂)).1 = i₂ := by simp [r_of]
      exact hsub1.symm.trans ((hidx_eq hk_eq (r_of i₁) (r_of i₂) hr_val).trans hsub2)
    let w : Fin (N + 1) → FreeBooleanTopologicalGroup X e := fun t ↦
      if h : ∃ i : Fin m, pos_of i = t then
        FreeBooleanTopologicalGroup.of X e (u (Classical.choose h)) +
          FreeBooleanTopologicalGroup.of X e (v (Classical.choose h))
      else 0
    refine ⟨N, w, ?_, ?_⟩
    · intro t
      dsimp only [w]
      split_ifs with h
      · let i := Classical.choose h
        have hi_pos : pos_of i = t := Classical.choose_spec h
        have ht_lt : t.1 < 2 ^ (k i + 2) := by
          have hr_lt : (r_of i).1 < 2 ^ (k i + 1) :=
            (r_of i).2.trans (hbucket_card (k i))
          have htwo : 2 ^ (k i + 2) = 2 ^ (k i + 1) + 2 ^ (k i + 1) := by
            rw [pow_succ']; omega
          have ht_val : t.1 = 2 ^ (k i + 1) + (r_of i).1 := congrArg Fin.val hi_pos.symm
          omega
        have hp_lt : p (k i) (u i) (v i) < 1 := hϱ_dom (k i) (u i) (v i) (hk_lt i)
        have hd_lt : d t.1 (u i) (v i) < 1 := by
          have hle := Finset.single_le_sum
            (fun r _ ↦ (hd_ps r).isQuasiPseudometric.isPremetric.nonneg (u i) (v i))
            (Finset.mem_range.mpr ht_lt)
          exact hle.trans_lt hp_lt
        exact ⟨u i, v i, hd_lt, rfl⟩
      · exact zero_mem_pseudometricStepSet (hd_ps t.1)
    · have hsum_w :
          ∑ t : Fin (N + 1), w t =
            ∑ t ∈ (Finset.univ : Finset (Fin m)).image pos_of, w t := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
        rw [Finset.mem_image, not_exists] at ht
        have hnot : ¬ ∃ i : Fin m, pos_of i = t := fun ⟨i, hi⟩ ↦ ht i ⟨Finset.mem_univ i, hi⟩
        simp [w, hnot]
      rw [hsum_w, Finset.sum_image (fun _ _ _ _ h ↦ hpos_inj h)]
      have hterm_eq : ∀ i : Fin m,
          w (pos_of i) =
            FreeBooleanTopologicalGroup.of X e (u i) +
              FreeBooleanTopologicalGroup.of X e (v i) := by
        intro i
        have hex : ∃ j : Fin m, pos_of j = pos_of i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := hpos_inj (Classical.choose_spec hex)
        simp [w, hex, hch]
      simp_rw [hterm_eq]
      apply FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.injective
      rw [map_sum]
      simp only [map_add, FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup_of]
      exact hsum_g.symm

/-- **Lemma 2.11 (part 2)**: For every sequence $(d_n)_{n \in \mathbb{N}}$ of
continuous pseudometrics on $X$, the sequential sum neighborhood $W_D$ is open in
`FreeBooleanTopologicalGroup X e`. -/
theorem isOpen_seqSumNeighborhood (X : Type u) [TopologicalSpace X] (e : X)
    {d : ℕ → X → X → ℝ} (hd_ps : ∀ n, QuasiUniformity.IsPseudometric (d n))
    (hd_cont : ∀ n, QuasiUniformity.IsContinuousPremetric (d n)) :
    IsOpen (seqSumNeighborhood X e d) := by
  rw [isOpen_iff_mem_nhds]
  rintro g ⟨n, w, hw_step, rfl⟩
  let d' : ℕ → X → X → ℝ := fun k ↦ d (n + 1 + k)
  have hU_nhds : seqSumNeighborhood X e d' ∈ 𝓝 (0 : FreeBooleanTopologicalGroup X e) :=
    seqSumNeighborhood_mem_nhds_zero X e (fun k ↦ hd_ps (n + 1 + k)) (fun k ↦ hd_cont (n + 1 + k))
  rw [← map_add_left_nhds_zero (∑ i : Fin (n + 1), w i), Filter.mem_map]
  refine Filter.mem_of_superset hU_nhds ?_
  rintro u ⟨m, w', hw'_step, rfl⟩
  change (∑ i : Fin (n + 1), w i) + (∑ j : Fin (m + 1), w' j) ∈ seqSumNeighborhood X e d
  let w_all : Fin ((n + m + 1) + 1) → FreeBooleanTopologicalGroup X e := fun t ↦
    if ht : t.1 < n + 1 then w ⟨t.1, ht⟩
    else w' ⟨t.1 - (n + 1), by omega⟩
  refine ⟨n + m + 1, w_all, ?_, ?_⟩
  · intro t
    dsimp only [w_all]
    split_ifs with ht
    · exact hw_step ⟨t.1, ht⟩
    · have hidx : n + 1 + (t.1 - (n + 1)) = t.1 := by omega
      simpa [d', hidx] using hw'_step ⟨t.1 - (n + 1), by omega⟩
  · have hsplit :
        (∑ t : Fin ((n + m + 1) + 1), w_all t) =
          (∑ t ∈ (Finset.univ : Finset (Fin ((n + m + 1) + 1))).filter
              (fun t ↦ t.1 < n + 1), w_all t) +
            (∑ t ∈ (Finset.univ : Finset (Fin ((n + m + 1) + 1))).filter
              (fun t ↦ ¬ t.1 < n + 1), w_all t) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    congr 1
    · refine (Finset.sum_bij
        (fun (t : Fin ((n + m + 1) + 1))
            (ht : t ∈ (Finset.univ : Finset (Fin ((n + m + 1) + 1))).filter
              (fun t ↦ t.1 < n + 1)) ↦
          (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin (n + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) heq))
        (fun i _ ↦ ⟨⟨i.1, by have := i.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun t ht ↦ by
          dsimp only [w_all]
          exact dite_eq_left (Finset.mem_filter.mp ht).2)).symm
    · refine (Finset.sum_bij
        (fun (t : Fin ((n + m + 1) + 1))
            (ht : t ∈ (Finset.univ : Finset (Fin ((n + m + 1) + 1))).filter
              (fun t ↦ ¬ t.1 < n + 1)) ↦
          (⟨t.1 - (n + 1), by
            have := (Finset.mem_filter.mp ht).2
            omega⟩ : Fin (m + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hv : t₁.1 - (n + 1) = t₂.1 - (n + 1) :=
            congrArg (Fin.val : Fin (m + 1) → ℕ) heq
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨n + 1 + j.1, by have := j.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by simp)⟩)
        (fun t ht ↦ by
          dsimp only [w_all]
          exact dite_eq_right (Finset.mem_filter.mp ht).2)).symm

end FilteredCompleteness

end

end

end Papers.arxiv_2507_12289
