module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_07361.Comb
public import Papers.arxiv_2504_07361.SteklovSpectrum

/-!
# Explicit Harmonic Extensions and Second Steklov Eigenvalue on Combs

This module constructs the explicit piecewise-linear harmonic extension and computes the exact
second Steklov eigenvalue $\sigma_2 = 2c / (m_u |P|)$ on comb graphs over a simple spine path $P$
joining two boundary vertices $B = \{u, v\}$ with equal vertex measures $m_u = m_v$ and constant
spine edge weights $c$.

## Main declarations

- `WeightedBoundaryGraph.combPathBoundaryFun`: boundary test function $f(u) = -1$, $f(v) = 1$.
- `WeightedBoundaryGraph.combPathPotential`: tooth-constant linear-interpolation $0$-form taking
  value $-1 + 2k / |P|$ on the $k$-th tooth of $P$.
- `WeightedBoundaryGraph.isHarmonicExtension_combPathPotential`,
  `WeightedBoundaryGraph.harmonicExtension_combPathBoundaryFun`: proof that `combPathPotential`
  is the harmonic extension of `combPathBoundaryFun`.
- `WeightedBoundaryGraph.inner_differential_combPathPotential`,
  `WeightedBoundaryGraph.steklovOp_combPathBoundaryFun`,
  `WeightedBoundaryGraph.steklovEigenvalueFin_one_of_isComb`: Dirichlet energy $4c / |P|$,
  Steklov eigenfunction identity, and exact formula $\sigma_2 = 2c / (m_u |P|)$.
- `steklovEigenvalueFin_one_unitBoundaryGraph_pathGraph_four`: concrete benchmark evaluation
  $\sigma_2 = 2 / 3$ on `pathGraph 4` with endpoint boundary $\{0, 3\}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`, Section 1,
line 172): converse verification that every comb over a simple spine path $P$ of length $d_B$ with
two equal-measure boundary endpoints and spine edge weights $w_0$ attains equality in
`\label{eq-Pe-g}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

namespace WeightedBoundaryGraph

/-! ### Explicit Harmonic Extension and $\sigma_2$ Formula on Combs over Spine Paths -/

section CombHarmonicDefs

variable {V : Type*}

/-- Boundary test function in $\mathbb{R}^B$ taking value $-1$ at $u$ and $1$ at every boundary
vertex distinct from $u$. -/
noncomputable def combPathBoundaryFun (W : WeightedBoundaryGraph V) (u : V) : W.BoundarySpace :=
  ⟨fun x ↦ if x.1 = u then -1 else 1⟩

lemma combPathBoundaryFun_def (W : WeightedBoundaryGraph V) (u : V) :
    W.combPathBoundaryFun u = ⟨fun x ↦ if x.1 = u then -1 else 1⟩ := rfl

@[simp, grind =]
theorem combPathBoundaryFun_apply_self (W : WeightedBoundaryGraph V) {u : V}
    (hu : u ∈ W.boundary) : W.combPathBoundaryFun u ⟨u, hu⟩ = -1 := by
  simp [combPathBoundaryFun_def]

theorem combPathBoundaryFun_apply_of_ne (W : WeightedBoundaryGraph V) {u : V}
    {x : W.boundary} (hx : x.1 ≠ u) : W.combPathBoundaryFun u x = 1 := by
  simp [combPathBoundaryFun_def, hx]

/-- Tooth-constant linear-interpolation $0$-form along a comb `hcomb` over a spine walk `p` from `u`
to `v`, assigning $-1 + 2k / |p|$ to every vertex projecting to the $k$-th spine vertex. -/
noncomputable def combPathPotential (W : WeightedBoundaryGraph V) {u v : V}
    (p : W.graph.Walk u v) (hcomb : IsComb W.graph p.toSubgraph) : W.ZeroForms :=
  ⟨fun z ↦
    let k := (Walk.mem_support_iff_exists_getVert.mp
      ((Walk.mem_verts_toSubgraph p).mp (hcomb.spineProjection_mem_verts z))).choose;
    -1 + 2 * (k : ℝ) / (p.length : ℝ)⟩

lemma combPathPotential_def (W : WeightedBoundaryGraph V) {u v : V}
    (p : W.graph.Walk u v) (hcomb : IsComb W.graph p.toSubgraph) (z : V) :
    W.combPathPotential p hcomb z =
      (let k := (Walk.mem_support_iff_exists_getVert.mp
        ((Walk.mem_verts_toSubgraph p).mp (hcomb.spineProjection_mem_verts z))).choose;
      -1 + 2 * (k : ℝ) / (p.length : ℝ)) := rfl

/-- `combPathPotential` depends on a vertex `z` only through its spine projection
`hcomb.spineProjection z`. -/
theorem combPathPotential_eq_of_spineProjection_eq (W : WeightedBoundaryGraph V) {u v : V}
    (p : W.graph.Walk u v) (hcomb : IsComb W.graph p.toSubgraph) {z₁ z₂ : V}
    (h : hcomb.spineProjection z₁ = hcomb.spineProjection z₂) :
    W.combPathPotential p hcomb z₁ = W.combPathPotential p hcomb z₂ := by
  let idx : {x : V // x ∈ p.toSubgraph.verts} → ℕ := fun x ↦
    (Walk.mem_support_iff_exists_getVert.mp ((Walk.mem_verts_toSubgraph p).mp x.2)).choose
  have hidx : idx ⟨hcomb.spineProjection z₁, hcomb.spineProjection_mem_verts z₁⟩ =
      idx ⟨hcomb.spineProjection z₂, hcomb.spineProjection_mem_verts z₂⟩ :=
    congrArg idx (Subtype.ext h)
  rw [combPathPotential_def, combPathPotential_def]
  exact congrArg (fun k : ℕ ↦ -1 + 2 * (k : ℝ) / (p.length : ℝ)) hidx

/-- On a comb over a simple path `p`, every vertex in the $k$-th comb tooth ($0 \le k \le |p|$) has
potential $-1 + 2k / |p|$. -/
theorem combPathPotential_of_mem_combTooth (W : WeightedBoundaryGraph V) {u v : V}
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph)
    {k : ℕ} (hk : k ≤ p.length) {z : V}
    (hz : z ∈ (combTooth W.graph p.toSubgraph (p.getVert k)).supp) :
    W.combPathPotential p hcomb z = -1 + 2 * (k : ℝ) / (p.length : ℝ) := by
  have hk_verts : p.getVert k ∈ p.toSubgraph.verts :=
    (Walk.mem_verts_toSubgraph p).mpr (Walk.getVert_mem_support p k)
  have hsp : hcomb.spineProjection z = p.getVert k :=
    hcomb.spineProjection_eq_iff.mpr ⟨hk_verts, hz⟩
  let hmem := Walk.mem_support_iff_exists_getVert.mp
    ((Walk.mem_verts_toSubgraph p).mp (hcomb.spineProjection_mem_verts z))
  have hk_eq : hmem.choose = k :=
    hp.getVert_injOn hmem.choose_spec.2 hk (hmem.choose_spec.1.trans hsp)
  rw [combPathPotential_def]; dsimp only; rw [hk_eq]

/-- Along a simple spine path `p`, `combPathPotential` evaluates at `p.getVert k` ($k \le |p|$) to
$-1 + 2k / |p|$. -/
theorem combPathPotential_getVert (W : WeightedBoundaryGraph V) {u v : V}
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph)
    {k : ℕ} (hk : k ≤ p.length) :
    W.combPathPotential p hcomb (p.getVert k) = -1 + 2 * (k : ℝ) / (p.length : ℝ) :=
  W.combPathPotential_of_mem_combTooth hp hcomb hk self_mem_combTooth_supp

/-- At the start vertex `u` of a simple spine path `p`, `combPathPotential` takes value `-1`. -/
theorem combPathPotential_start (W : WeightedBoundaryGraph V) {u v : V}
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph) :
    W.combPathPotential p hcomb u = -1 := by
  have h0 := W.combPathPotential_getVert hp hcomb (Nat.zero_le p.length)
  rw [Walk.getVert_zero, Nat.cast_zero, mul_zero, zero_div, add_zero] at h0
  exact h0

/-- At the end vertex `v` of a nontrivial simple spine path `p` (`u ≠ v`), `combPathPotential` takes
value `1`. -/
theorem combPathPotential_end (W : WeightedBoundaryGraph V) {u v : V} (huv : u ≠ v)
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph) :
    W.combPathPotential p hcomb v = 1 := by
  have hlen_ne : p.length ≠ 0 := fun h0 ↦ huv (Walk.Nil.eq (Walk.length_eq_zero_iff.mp h0))
  have hlen_real : (p.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen_ne
  have hv := W.combPathPotential_getVert hp hcomb le_rfl
  rw [Walk.getVert_length, mul_div_assoc, div_self hlen_real] at hv
  linarith

private lemma weight_eq_of_adj_toSubgraph (W : WeightedBoundaryGraph V) {u v a b : V}
    {p : W.graph.Walk u v} {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c)
    (hadj : p.toSubgraph.Adj a b) :
    W.weight a b = c := by
  have hadjG : W.graph.Adj a b := p.toSubgraph.adj_sub hadj
  rw [W.weight_of_adj hadjG]
  exact hw ⟨s(a, b), W.graph.mem_edgeSet.mpr hadjG⟩ (Walk.adj_toSubgraph_iff_mem_edges.mp hadj)

private lemma pos_of_walk_edgeWeight_eq (W : WeightedBoundaryGraph V) {u v : V} (huv : u ≠ v)
    (p : W.graph.Walk u v) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    0 < c := by
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj p' =>
    have he := hw ⟨s(u, w), W.graph.mem_edgeSet.mpr hadj⟩ List.mem_cons_self
    rw [← he]
    exact W.edgeWeight_pos _

end CombHarmonicDefs

section CombHarmonicFinite

variable {V : Type*} [Finite V]

private lemma normalDeriv_combPathPotential_start_fintype {U : Type*} [Fintype U]
    (W : WeightedBoundaryGraph U) {u v : U} (huv : u ≠ v)
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    W.normalDeriv (W.combPathPotential p hcomb) u =
      -(2 * c / (W.vertexMeasure u * (p.length : ℝ))) := by
  have hnil : ¬ p.Nil := fun hn ↦ huv hn.eq
  have hlen_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnil
  let Φ := W.combPathPotential p hcomb
  rw [normalDeriv_def]
  have hsum : (∑ y : U, (Φ u - Φ y) * W.weight u y) = (Φ u - Φ p.snd) * W.weight u p.snd := by
    refine Finset.sum_eq_single p.snd (fun y _ hy_ne ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    by_cases hadj : W.graph.Adj u y
    · have hnot : s(u, y) ∉ p.toSubgraph.edgeSet := fun he ↦ by
        have hmem : y ∈ p.toSubgraph.neighborSet u := Subgraph.mem_edgeSet.mp he
        rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.mem_singleton_iff] at hmem
        exact hy_ne hmem
      rw [W.combPathPotential_eq_of_spineProjection_eq p hcomb
        (hcomb.spineProjection_eq_of_adj_not_mem_edgeSet hadj hnot), sub_self, zero_mul]
    · rw [W.weight_of_not_adj hadj, mul_zero]
  have hw_snd : W.weight u p.snd = c :=
    W.weight_eq_of_adj_toSubgraph hw (p.toSubgraph_adj_snd hnil)
  have hΦ1 : Φ p.snd = -1 + 2 * ((1 : ℕ) : ℝ) / (p.length : ℝ) :=
    W.combPathPotential_getVert hp hcomb hlen_pos
  rw [hsum, hw_snd, W.combPathPotential_start hp hcomb, hΦ1, Nat.cast_one]
  have hmu : W.vertexMeasure u ≠ 0 := (W.vertexMeasure_pos u).ne'
  have hL : (p.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen_pos.ne'
  field_simp; ring

private lemma normalDeriv_combPathPotential_end_fintype {U : Type*} [Fintype U]
    (W : WeightedBoundaryGraph U) {u v : U} (huv : u ≠ v)
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    W.normalDeriv (W.combPathPotential p hcomb) v =
      2 * c / (W.vertexMeasure v * (p.length : ℝ)) := by
  have hnil : ¬ p.Nil := fun hn ↦ huv hn.eq
  have hlen_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnil
  let Φ := W.combPathPotential p hcomb
  rw [normalDeriv_def]
  have hsum : (∑ y : U, (Φ v - Φ y) * W.weight v y) =
      (Φ v - Φ p.penultimate) * W.weight v p.penultimate := by
    refine Finset.sum_eq_single p.penultimate (fun y _ hy_ne ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    by_cases hadj : W.graph.Adj v y
    · have hnot : s(v, y) ∉ p.toSubgraph.edgeSet := fun he ↦ by
        have hmem : y ∈ p.toSubgraph.neighborSet v := Subgraph.mem_edgeSet.mp he
        rw [hp.neighborSet_toSubgraph_endpoint hnil, Set.mem_singleton_iff] at hmem
        exact hy_ne hmem
      rw [W.combPathPotential_eq_of_spineProjection_eq p hcomb
        (hcomb.spineProjection_eq_of_adj_not_mem_edgeSet hadj hnot), sub_self, zero_mul]
    · rw [W.weight_of_not_adj hadj, mul_zero]
  have hw_pen : W.weight v p.penultimate = c :=
    W.weight_eq_of_adj_toSubgraph hw (p.toSubgraph_adj_penultimate hnil).symm
  have hΦp : Φ p.penultimate = -1 + 2 * ((p.length - 1 : ℕ) : ℝ) / (p.length : ℝ) :=
    W.combPathPotential_getVert hp hcomb (Nat.sub_le p.length 1)
  rw [hsum, hw_pen, W.combPathPotential_end huv hp hcomb, hΦp, Nat.cast_sub hlen_pos, Nat.cast_one]
  have hmv : W.vertexMeasure v ≠ 0 := (W.vertexMeasure_pos v).ne'
  have hL : (p.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen_pos.ne'
  field_simp; ring

/-- When $B = \{u, v\}$ ($u \neq v$), $G$ is a comb over a simple path `p` from `u` to `v`, and all
edges of `p` have constant weight `c`, `W.combPathPotential p hcomb` is a harmonic extension of
`W.combPathBoundaryFun u`. -/
theorem isHarmonicExtension_combPathPotential (W : WeightedBoundaryGraph V) {u v : V}
    (huv : u ≠ v) (hB_eq : W.boundary = {u, v}) {p : W.graph.Walk u v} (hp : p.IsPath)
    (hcomb : IsComb W.graph p.toSubgraph) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    W.IsHarmonicExtension (W.combPathBoundaryFun u) (W.combPathPotential p hcomb) := by
  let _ : Fintype V := Fintype.ofFinite V
  let Φ := W.combPathPotential p hcomb
  refine ⟨fun z hz ↦ ?_, fun x ↦ ?_⟩
  · have hz_notB : z ∉ W.boundary := W.mem_interior_iff.mp hz
    rw [hB_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_notB
    obtain ⟨hzu, hzv⟩ := hz_notB
    rw [W.laplacian_apply]
    suffices hsum : ∑ y : V, (Φ y - Φ z) * W.weight z y = 0 by rw [hsum, mul_zero]
    by_cases hzS : z ∈ p.toSubgraph.verts
    · obtain ⟨i, hgi, hi_le⟩ :=
        Walk.mem_support_iff_exists_getVert.mp ((Walk.mem_verts_toSubgraph p).mp hzS)
      have hi_ne0 : i ≠ 0 := fun h0 ↦ hzu (by rw [← hgi, h0, Walk.getVert_zero])
      have hi_lt : i < p.length := lt_of_le_of_ne hi_le fun hlen ↦
        hzv (by rw [← hgi, hlen, Walk.getVert_length])
      let a := p.getVert (i - 1)
      let b := p.getVert (i + 1)
      have hab_ne : a ≠ b := fun heq ↦ by
        have hinj := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
      have hsub : (∑ y : V, (Φ y - Φ z) * W.weight z y) =
          ∑ y ∈ ({a, b} : Finset V), (Φ y - Φ z) * W.weight z y := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hynot ↦ ?_).symm
        by_cases hadj : W.graph.Adj z y
        · have hnotE : s(z, y) ∉ p.toSubgraph.edgeSet := fun he ↦ by
            have hmem : y ∈ p.toSubgraph.neighborSet (p.getVert i) :=
              hgi ▸ Subgraph.mem_edgeSet.mp he
            rw [hp.neighborSet_toSubgraph_internal hi_ne0 hi_lt, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hmem
            exact hynot (by simpa [a, b] using hmem)
          rw [W.combPathPotential_eq_of_spineProjection_eq p hcomb
            (hcomb.spineProjection_eq_of_adj_not_mem_edgeSet hadj hnotE).symm, sub_self, zero_mul]
        · rw [W.weight_of_not_adj hadj, mul_zero]
      have hadj_a : p.toSubgraph.Adj z a := by
        rw [← hgi]
        have hstep := p.toSubgraph_adj_getVert (by omega : i - 1 < p.length)
        have hidx : i - 1 + 1 = i := by omega
        exact (hidx ▸ hstep).symm
      have hadj_b : p.toSubgraph.Adj z b := hgi ▸ p.toSubgraph_adj_getVert hi_lt
      have hwa : W.weight z a = c := W.weight_eq_of_adj_toSubgraph hw hadj_a
      have hwb : W.weight z b = c := W.weight_eq_of_adj_toSubgraph hw hadj_b
      have hΦa : Φ a = -1 + 2 * ((i - 1 : ℕ) : ℝ) / (p.length : ℝ) :=
        W.combPathPotential_getVert hp hcomb (by omega)
      have hΦz : Φ z = -1 + 2 * (i : ℝ) / (p.length : ℝ) :=
        hgi ▸ W.combPathPotential_getVert hp hcomb hi_le
      have hΦb : Φ b = -1 + 2 * ((i + 1 : ℕ) : ℝ) / (p.length : ℝ) :=
        W.combPathPotential_getVert hp hcomb (by omega)
      rw [hsub, Finset.sum_pair hab_ne, hwa, hwb, hΦa, hΦz, hΦb,
        Nat.cast_sub (Nat.pos_of_ne_zero hi_ne0), Nat.cast_add, Nat.cast_one]; ring
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hadj : W.graph.Adj z y
      · obtain ⟨-, hsp⟩ := hcomb.not_mem_edgeSet_and_spineProjection_eq_of_not_mem_verts hzS hadj
        rw [W.combPathPotential_eq_of_spineProjection_eq p hcomb hsp, sub_self, zero_mul]
      · rw [W.weight_of_not_adj hadj, mul_zero]
  · have hxB : x.1 ∈ ({u, v} : Set V) := hB_eq ▸ x.2
    rcases hxB with hx_eq | hx_eq
    · have hxu : x = ⟨u, hB_eq ▸ Set.mem_insert u {v}⟩ := Subtype.ext hx_eq
      rw [hx_eq, hxu, W.combPathBoundaryFun_apply_self]; exact W.combPathPotential_start hp hcomb
    · rw [W.combPathBoundaryFun_apply_of_ne (hx_eq ▸ huv.symm), hx_eq]
      exact W.combPathPotential_end huv hp hcomb

/-- Under the hypotheses of `isHarmonicExtension_combPathPotential`, `W.harmonicExtension` sends
`W.combPathBoundaryFun u` to `W.combPathPotential p hcomb`. -/
theorem harmonicExtension_combPathBoundaryFun (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) {u v : V} (huv : u ≠ v) (hB_eq : W.boundary = {u, v})
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    W.harmonicExtension hconn (W.combPathBoundaryFun u) = W.combPathPotential p hcomb :=
  W.harmonicExtension_eq_of_isHarmonicExtension hconn ⟨u, hB_eq ▸ Set.mem_insert u {v}⟩
    (W.isHarmonicExtension_combPathPotential huv hB_eq hp hcomb hw)

private lemma inner_boundarySpace_pair (W : WeightedBoundaryGraph V) {u v : V}
    (huv : u ≠ v) (hB_eq : W.boundary = {u, v}) (f g : W.BoundarySpace) :
    ⟪f, g⟫_ℝ =
      f ⟨u, hB_eq ▸ Set.mem_insert u {v}⟩ * g ⟨u, hB_eq ▸ Set.mem_insert u {v}⟩ *
          W.vertexMeasure u +
        f ⟨v, hB_eq ▸ Set.mem_insert_of_mem u rfl⟩ *
          g ⟨v, hB_eq ▸ Set.mem_insert_of_mem u rfl⟩ * W.vertexMeasure v := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [W.inner_boundarySpace_eq_setInner f g, setInner_def]
  have hsub : (∑ x : V, if x ∈ W.boundary then
      f.extendByZero x * g.extendByZero x * W.vertexMeasure x else 0) =
      ∑ x ∈ ({u, v} : Finset V), if x ∈ W.boundary then
        f.extendByZero x * g.extendByZero x * W.vertexMeasure x else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot ↦ ?_).symm
    have hxB : x ∉ W.boundary := by rw [hB_eq]; simpa using hxnot
    simp only [hxB, ↓reduceIte]
  have hu : u ∈ W.boundary := hB_eq ▸ Set.mem_insert u {v}
  have hv : v ∈ W.boundary := hB_eq ▸ Set.mem_insert_of_mem u rfl
  rw [hsub, Finset.sum_pair huv]
  simp only [hu, hv, ↓reduceIte, BoundarySpace.extendByZero_of_mem]

/-- When $B = \{u, v\}$ ($u \neq v$) and $m_u = m_v$, the boundary test function
`W.combPathBoundaryFun u` satisfies $\langle f, f \rangle_B = 2 m_u$. -/
theorem inner_combPathBoundaryFun_self (W : WeightedBoundaryGraph V) {u v : V}
    (huv : u ≠ v) (hB_eq : W.boundary = {u, v}) (hm_eq : W.vertexMeasure u = W.vertexMeasure v) :
    ⟪W.combPathBoundaryFun u, W.combPathBoundaryFun u⟫_ℝ = 2 * W.vertexMeasure u := by
  rw [W.inner_boundarySpace_pair huv hB_eq, W.combPathBoundaryFun_apply_self,
    W.combPathBoundaryFun_apply_of_ne huv.symm, ← hm_eq]; ring

/-- When $B = \{u, v\}$ ($u \neq v$) and $m_u = m_v$, `W.combPathBoundaryFun u` is orthogonal to
the constant boundary function $\mathbf{1}$: $\langle f, \mathbf{1} \rangle_B = 0$. -/
theorem inner_combPathBoundaryFun_constBoundary_one (W : WeightedBoundaryGraph V) {u v : V}
    (huv : u ≠ v) (hB_eq : W.boundary = {u, v}) (hm_eq : W.vertexMeasure u = W.vertexMeasure v) :
    ⟪W.combPathBoundaryFun u, W.constBoundary 1⟫_ℝ = 0 := by
  rw [W.inner_boundarySpace_pair huv hB_eq, W.combPathBoundaryFun_apply_self,
    W.combPathBoundaryFun_apply_of_ne huv.symm, constBoundary_apply, constBoundary_apply, ← hm_eq]
  ring

/-- When $B = \{u, v\}$ ($u \neq v$), $m_u = m_v$, $G$ is a comb over a simple path `p` from `u` to
`v`, and all edges of `p` have weight `c`, `W.combPathBoundaryFun u` is an eigenfunction of
`W.steklovOp hconn` with eigenvalue $2c / (m_u |p|)$. -/
theorem steklovOp_combPathBoundaryFun (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) {u v : V} (huv : u ≠ v) (hB_eq : W.boundary = {u, v})
    (hm_eq : W.vertexMeasure u = W.vertexMeasure v) {p : W.graph.Walk u v} (hp : p.IsPath)
    (hcomb : IsComb W.graph p.toSubgraph) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    W.steklovOp hconn (W.combPathBoundaryFun u) =
      (2 * c / (W.vertexMeasure u * (p.length : ℝ))) • W.combPathBoundaryFun u := by
  let _ : Fintype V := Fintype.ofFinite V
  ext x
  rw [W.steklovOp_apply, W.harmonicExtension_combPathBoundaryFun hconn huv hB_eq hp hcomb hw,
    BoundarySpace.smul_apply]
  have hxB : x.1 ∈ ({u, v} : Set V) := hB_eq ▸ x.2
  rcases hxB with hx_eq | hx_eq
  · have hxu : x = ⟨u, hB_eq ▸ Set.mem_insert u {v}⟩ := Subtype.ext hx_eq
    rw [hx_eq, hxu, W.combPathBoundaryFun_apply_self,
      W.normalDeriv_combPathPotential_start_fintype huv hp hcomb hw]
    ring
  · rw [W.combPathBoundaryFun_apply_of_ne (hx_eq ▸ huv.symm), hx_eq,
      W.normalDeriv_combPathPotential_end_fintype huv hp hcomb hw, ← hm_eq, mul_one]

/-- On a comb over a nontrivial simple path `p` from `u` to `v` (`u ≠ v`) whose edges all have
weight `c`, the Dirichlet energy of `W.combPathPotential p hcomb` equals $4c / |p|$. -/
theorem inner_differential_combPathPotential (W : WeightedBoundaryGraph V) {u v : V}
    (huv : u ≠ v) {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph)
    {c : ℝ} (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c) :
    ⟪W.differential (W.combPathPotential p hcomb),
      W.differential (W.combPathPotential p hcomb)⟫_ℝ = 4 * c / (p.length : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  let W' : WeightedBoundaryGraph V :=
    { graph := W.graph, boundary := {u, v}, vertexMeasure := fun _ ↦ 1,
      vertexMeasure_pos := fun _ ↦ zero_lt_one, edgeWeight := W.edgeWeight,
      edgeWeight_pos := W.edgeWeight_pos }
  have hsame : ⟪W.differential (W.combPathPotential p hcomb),
      W.differential (W.combPathPotential p hcomb)⟫_ℝ =
      ⟪W'.differential (W'.combPathPotential p hcomb),
        W'.differential (W'.combPathPotential p hcomb)⟫_ℝ := by
    rw [W.inner_differential_self_eq_half_sum, W'.inner_differential_self_eq_half_sum]; rfl
  rw [hsame, ← W'.harmonicExtension_combPathBoundaryFun hcomb.connected huv rfl hp hcomb hw,
    ← W'.inner_steklovOp_eq_inner_differential,
    W'.steklovOp_combPathBoundaryFun hcomb.connected huv rfl rfl hp hcomb hw,
    real_inner_smul_left, W'.inner_combPathBoundaryFun_self huv rfl rfl]
  change (2 * c / (1 * (p.length : ℝ))) * (2 * 1) = 4 * c / (p.length : ℝ)
  ring

/-- **Exact $\sigma_2$ formula on combs over spine paths**: if $B = \{u, v\}$ ($u \neq v$),
$m_u = m_v$, $G$ is a comb over a simple path `p` from `u` to `v`, and every edge of `p` has weight
`c`, then $\sigma_2 = 2c / (m_u |p|)$. -/
theorem steklovEigenvalueFin_one_of_isComb (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) {u v : V} (huv : u ≠ v) (hB_eq : W.boundary = {u, v})
    (hm_eq : W.vertexMeasure u = W.vertexMeasure v) {p : W.graph.Walk u v} (hp : p.IsPath)
    (hcomb : IsComb W.graph p.toSubgraph) {c : ℝ}
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = c)
    (hB : 2 ≤ W.boundary.ncard) :
    W.steklovEigenvalueFin hconn ⟨1, hB⟩ = 2 * c / (W.vertexMeasure u * (p.length : ℝ)) := by
  let f := W.combPathBoundaryFun u
  let μ : ℝ := 2 * c / (W.vertexMeasure u * (p.length : ℝ))
  have hc_pos : 0 < c := W.pos_of_walk_edgeWeight_eq huv p hw
  have hlen_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp fun hn ↦ huv hn.eq
  have hμ_pos : 0 < μ := div_pos (by linarith)
    (mul_pos (W.vertexMeasure_pos u) (Nat.cast_pos.mpr hlen_pos))
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hnorm := W.inner_combPathBoundaryFun_self huv hB_eq hm_eq
    change W.combPathBoundaryFun u = 0 at hf0
    rw [hf0, inner_zero_left] at hnorm; linarith [W.vertexMeasure_pos u]
  have heig : Module.End.HasEigenvalue (W.steklovOp hconn) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr
        (W.steklovOp_combPathBoundaryFun hconn huv hB_eq hm_eq hp hcomb hw), hf_ne⟩
  obtain ⟨j, hj⟩ :=
    (W.isSymmetric_steklovOp hconn).exists_eigenvalues_eq W.finrank_boundarySpace heig
  have hj_rev : W.steklovEigenvalueFin hconn j.rev = μ := by
    rw [steklovEigenvalueFin_def, Fin.rev_rev]; simpa using hj
  have hncard : W.boundary.ncard = 2 := by rw [hB_eq, Set.ncard_pair huv]
  have hj_ne0 : j.rev.1 ≠ 0 := fun h0 ↦ by
    have hj_eq0 : j.rev = ⟨0, by omega⟩ := Fin.ext h0
    rw [hj_eq0, W.steklovEigenvalueFin_zero hconn (by omega)] at hj_rev; linarith
  have hj_eq1 : j.rev = ⟨1, hB⟩ := Fin.ext <| by
    have hlt : j.rev.1 < 2 := hncard ▸ j.rev.2
    rcases Nat.eq_zero_or_pos j.rev.1 with h0 | hpos
    · exact absurd h0 hj_ne0
    · exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hpos
  rw [← hj_eq1, hj_rev]

end CombHarmonicFinite

end WeightedBoundaryGraph

section BenchmarkWitness

/-- Concrete benchmark evaluation: on the 4-vertex path graph `pathGraph 4` equipped with unit
weights and two-endpoint boundary `{0, 3}` (so the interior `{1, 2}` has two vertices), the second
Steklov eigenvalue equals $2 / 3$. -/
theorem steklovEigenvalueFin_one_unitBoundaryGraph_pathGraph_four :
    ∃ (hconn : (pathGraph 4).Connected)
      (hB : 2 ≤ (unitBoundaryGraph (pathGraph 4) {(0 : Fin 4), 3}).boundary.ncard),
      (unitBoundaryGraph (pathGraph 4) {(0 : Fin 4), 3}).steklovEigenvalueFin hconn ⟨1, hB⟩ =
        2 / 3 := by
  let W := unitBoundaryGraph (pathGraph 4) {(0 : Fin 4), 3}
  have hconn : W.graph.Connected := (isTree_pathGraph_add_one 3).connected
  have huv : (0 : Fin 4) ≠ 3 := by decide
  have hB : 2 ≤ W.boundary.ncard := by rw [unitBoundaryGraph_boundary, Set.ncard_pair huv]
  have h01 : (pathGraph 4).Adj 0 1 := by decide
  have h12 : (pathGraph 4).Adj 1 2 := by decide
  have h23 : (pathGraph 4).Adj 2 3 := by decide
  let p : (pathGraph 4).Walk 0 3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  have hp : p.IsPath := Walk.IsPath.cons
    (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)) (by simp)
  have hcomb : IsComb (pathGraph 4) p.toSubgraph := isComb_pathGraph_of_isPath 3 hp
  refine ⟨hconn, hB, ?_⟩
  rw [W.steklovEigenvalueFin_one_of_isComb hconn huv rfl rfl hp hcomb (c := 1) (fun _ _ ↦ rfl) hB,
    unitBoundaryGraph_vertexMeasure]
  change (2 : ℝ) * 1 / (1 * (3 : ℕ)) = 2 / 3
  norm_num

end BenchmarkWitness

end Papers.arxiv_2504_07361
