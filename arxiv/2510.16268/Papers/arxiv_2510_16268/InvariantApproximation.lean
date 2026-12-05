module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.CommonFixedPoint

/-!
# Invariant Approximation and Best-Approximation Common Fixed Points

Best-approximation existence, closedness, compactness, and invariant approximation theorems for
$(f, g)$-weakly contractive triples, formalizing Section 3 of Babu, Ratna Babu, and Negash
(*Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying $(f, g)$-Weakly Contractive
Condition And Invariant Approximation Results*, `arXiv:2510.16268v1`,
`D_Ratna_Babu.tex`), together with a counterexample on $\mathbb{R}$
for an unbound anchor point (see `Papers.arxiv_2510_16268.InvariantApproxWitnesses` for
two-dimensional non-degenerate witnesses on $\ell^\infty_2(\mathbb{R})$).

## Main declarations

- **Best-approximation compactness and closedness**:
  `metricProjSet_nonempty_of_isCompact`, `exists_mem_metricProjSet_ne_and_infDist_pos_of_notMem`,
  `isClosed_setOf_dist_eq_infDist`, `isCompact_metricProjSet_of_isCompact`.
- **Invariant approximation from common fixed-point anchors**:
  `mem_and_metricProjSet_eq_singleton_of_isFGWeaklyContractive`,
  `invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt`,
  `invariant_approx_nonempty_inter`, `not_invariant_approx_arbitrary_anchor`,
  `invariant_approx_existsUnique_local`.
- **Invariant approximation for arbitrary anchor points**:
  `invariant_approx_existsUnique_bestApprox`,
  `invariant_approx_existsUnique_bestApprox_of_surjOn`.

## Source correspondence

- `D_Ratna_Babu.tex`, Section 3:
  - Lemma 3.2: `metricProjSet_nonempty_of_isCompact`,
    `exists_mem_metricProjSet_ne_and_infDist_pos_of_notMem`.
  - Lemma 3.3 (repaired): `isClosed_setOf_dist_eq_infDist`,
    `isCompact_metricProjSet_of_isCompact`.
  - Theorem 3.4: `mem_and_metricProjSet_eq_singleton_of_isFGWeaklyContractive`,
    `invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt`,
    `invariant_approx_nonempty_inter`, `not_invariant_approx_arbitrary_anchor`,
    `invariant_approx_existsUnique_local`.
  - Theorem 3.5 (repaired): `invariant_approx_existsUnique_bestApprox`,
    `invariant_approx_existsUnique_bestApprox_of_surjOn`.

## Formalization notes

- In Lemma 3.2 (`arXiv:2510.16268v1`), nonemptiness of the compact approximating set $M$ is
  tacitly required; moreover, the hypothesis $x_0 \notin M$ is unnecessary for nonemptiness of
  $P_M(x_0)$ (`metricProjSet_nonempty_of_isCompact`) and yields positive distance and separation
  $y \neq x_0$ for all $y \in P_M(x_0)$ (`exists_mem_metricProjSet_ne_and_infDist_pos_of_notMem`).
- In Lemma 3.3 (`arXiv:2510.16268v1`), closedness of $P_M(x_0)$ requires closedness of $M$
  (`isClosed_setOf_dist_eq_infDist`).
- In Theorem 3.4 (`arXiv:2510.16268v1`), the theorem statement writes
  $F(T) \cap F(f) \cap F(g) \neq \emptyset$ without binding $x_0 \in F(T) \cap F(f) \cap F(g)$,
  whereas the proof uses $Tx_0 = fx_0 = gx_0 = x_0$; `not_invariant_approx_arbitrary_anchor`
  exhibits a counterexample when $x_0 \notin F(T) \cap F(f) \cap F(g)$. Under global $(f, g)$-weak
  contractivity with $x_0 \in F(T) \cap F(f) \cap F(g)$, the strict decrease forces
  $x_0 \in M$ and $P_M(x_0) = \{x_0\}$ without needing continuity of $T$, weak compatibility, or
  $M$-invariance under $f$ and $g$. In the localized Brosowski–Meinardus setting
  (`invariant_approx_existsUnique_local`), $x_0 \notin M$ with non-singleton $P_M(x_0)$ occurs
  nontrivially (see `Papers.arxiv_2510_16268.InvariantApproxWitnesses`).
- In Theorem 3.5 (`arXiv:2510.16268v1`), the literal strict inequalities $d(x, Ta) < d(x, fa)$
  and $d(x, Ta) < d(x, ga)$ cannot hold, and line 821 claims without justification that
  disjunct (i) ($f(P_M(u)) \subseteq P_M(u)$) implies $g(P_M(u)) \subseteq P_M(u)$; replacing
  the strict inequalities with $T(P_M(u)) \subseteq f(P_M(u)) \cap g(P_M(u))$
  (`invariant_approx_existsUnique_bestApprox`) or non-strict anchor bounds with surjectivity on
  $P_M(u)$ (`invariant_approx_existsUnique_bestApprox_of_surjOn`) restores existence and uniqueness
  under the single disjunct (i) or (ii).
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Metric Set
open scoped Topology

section BestApproximationLemmas

/-- Every nonempty compact subset $M$ of a pseudometric space has a nonempty set of best
approximations `NormedSpace.metricProjSet M x₀` for every $x_0 \in X$. -/
theorem metricProjSet_nonempty_of_isCompact {X : Type*} [PseudoMetricSpace X] {M : Set X}
    (hM : IsCompact M) (hne : M.Nonempty) (x₀ : X) :
    (NormedSpace.metricProjSet M x₀).Nonempty :=
  hM.isProximinal hne x₀

/-- For a nonempty compact subset $M$ of a metric space and any $x_0 \notin M$, the best
approximation set `NormedSpace.metricProjSet M x₀` is nonempty, `Metric.infDist x₀ M` is strictly
positive, and every best approximation $y \in P_M(x_0)$ satisfies $y \ne x_0$. -/
theorem exists_mem_metricProjSet_ne_and_infDist_pos_of_notMem {X : Type*} [MetricSpace X]
    {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) {x₀ : X} (hx₀ : x₀ ∉ M) :
    (NormedSpace.metricProjSet M x₀).Nonempty ∧
      0 < infDist x₀ M ∧
      ∀ y ∈ NormedSpace.metricProjSet M x₀, y ≠ x₀ := by
  refine ⟨hM.isProximinal hne x₀, ?_, fun y hy hyeq ↦ hx₀ (hyeq ▸ hy.1)⟩
  exact (hM.isClosed.notMem_iff_infDist_pos hne).mp hx₀

/-- Whenever $M$ is closed in a pseudometric space, the best-approximation set
$\{x \in M \mid d(x, x_0) = \mathrm{infDist}(x_0, M)\}$ is closed. -/
theorem isClosed_setOf_dist_eq_infDist {X : Type*} [PseudoMetricSpace X] {M : Set X}
    (hM : IsClosed M) (x₀ : X) :
    IsClosed {x ∈ M | dist x x₀ = infDist x₀ M} := by
  rw [setOf_dist_eq_infDist_eq_metricProjSet]
  exact NormedSpace.isClosed_metricProjSet hM x₀

/-- For any compact subset $M$ of a metric space and any $x_0 \in X$, the best-approximation set
`NormedSpace.metricProjSet M x₀` is compact. -/
theorem isCompact_metricProjSet_of_isCompact {X : Type*} [MetricSpace X] {M : Set X}
    (hM : IsCompact M) (x₀ : X) :
    IsCompact (NormedSpace.metricProjSet M x₀) :=
  hM.of_isClosed_subset (NormedSpace.isClosed_metricProjSet hM.isClosed x₀)
    (NormedSpace.metricProjSet_subset M x₀)

end BestApproximationLemmas

section InvariantApproximation

private lemma existsUnique_commonFixedPt_of_mapsTo_isCompact {X : Type*} [MetricSpace X]
    {T f g : X → X} {P : Set X} (hP_compact : IsCompact P) (hP_ne : P.Nonempty)
    (hTP : MapsTo T P P) (hfP : MapsTo f P P) (hgP : MapsTo g P P)
    (hfg_res : IsFGWeaklyContractive
      (hTP.restrict T P P) (hfP.restrict f P P) (hgP.restrict g P P))
    (hTf_res : Function.WeaklyCompatible (hTP.restrict T P P) (hfP.restrict f P P))
    (hTg_res : Function.WeaklyCompatible (hTP.restrict T P P) (hgP.restrict g P P))
    (hrf : closure (range (hTP.restrict T P P)) ⊆ range (hfP.restrict f P P))
    (hrg : closure (range (hTP.restrict T P P)) ⊆ range (hgP.restrict g P P)) :
    ∃! z : X, z ∈ P ∧ T z = z ∧ f z = z ∧ g z = z := by
  have : CompleteSpace P := hP_compact.isComplete.completeSpace_coe
  have : Nonempty P := hP_ne.to_subtype
  obtain ⟨z, ⟨hzT, hzf, hzg⟩, huniq⟩ := hfg_res.existsUnique_commonFixedPt hTf_res hTg_res hrf hrg
    isClosed_closure.isComplete
  refine ⟨z.1, ⟨z.2, congr_arg Subtype.val hzT, congr_arg Subtype.val hzf,
    congr_arg Subtype.val hzg⟩, fun w ⟨hwP, hwT, hwf, hwg⟩ ↦ ?_⟩
  exact congr_arg Subtype.val (huniq ⟨w, hwP⟩ ⟨Subtype.ext hwT, Subtype.ext hwf, Subtype.ext hwg⟩)

private lemma existsUnique_commonFixedPt_on_isCompact {X : Type*} [MetricSpace X]
    {T f g : X → X} {P : Set X} (hP_compact : IsCompact P) (hP_ne : P.Nonempty)
    (hTP : MapsTo T P P) (hfg : IsFGWeaklyContractive T f g)
    (hTf : Function.WeaklyCompatible T f) (hTg : Function.WeaklyCompatible T g)
    (hrf : closure (T '' P) ⊆ f '' P) (hrg : closure (T '' P) ⊆ g '' P) :
    ∃! z : X, z ∈ P ∧ T z = z ∧ f z = z ∧ g z = z := by
  classical
  obtain ⟨ψ, hψ, hdist⟩ := isFGWeaklyContractive_iff.mp hfg
  obtain ⟨x₀, hx₀⟩ := hP_ne
  have hliftF : ∀ u : P, ∃ v : P, f v.1 = T u.1 := fun u ↦ by
    obtain ⟨v, hvP, hfv⟩ := hrf (subset_closure ⟨u.1, u.2, rfl⟩)
    exact ⟨⟨v, hvP⟩, hfv⟩
  have hliftG : ∀ u : P, ∃ v : P, g v.1 = T u.1 := fun u ↦ by
    obtain ⟨v, hvP, hgv⟩ := hrg (subset_closure ⟨u.1, u.2, rfl⟩)
    exact ⟨⟨v, hvP⟩, hgv⟩
  choose liftF hliftF_eq using hliftF
  choose liftG hliftG_eq using hliftG
  let xp : ℕ → P := Nat.rec ⟨x₀, hx₀⟩ fun k prev ↦ if Even k then liftF prev else liftG prev
  let x : ℕ → X := fun k ↦ (xp k).1
  let y : ℕ → X := fun k ↦ T (x k)
  have hx_even : ∀ n : ℕ, f (x (2 * n + 1)) = y (2 * n) := fun n ↦ by
    change f (if Even (2 * n) then liftF (xp (2 * n)) else liftG (xp (2 * n))).1 = T (x (2 * n))
    simp only [even_two_mul, ↓reduceIte]
    exact hliftF_eq (xp (2 * n))
  have hx_odd : ∀ n : ℕ, g (x (2 * n + 2)) = y (2 * n + 1) := fun n ↦ by
    change g (if Even (2 * n + 1) then liftF (xp (2 * n + 1))
      else liftG (xp (2 * n + 1))).1 = T (x (2 * n + 1))
    simp only [Nat.not_even_iff_odd.mpr ⟨n, rfl⟩, ↓reduceIte]
    exact hliftG_eq (xp (2 * n + 1))
  have hy_cauchy : CauchySeq y := cauchySeq_fg_orbit hψ hdist hx_even hx_odd
  obtain ⟨z, hzP, hz_tend⟩ :=
    cauchySeq_tendsto_of_isComplete hP_compact.isComplete (fun k ↦ hTP (xp k).2) hy_cauchy
  have hz_cl : z ∈ closure (T '' P) :=
    mem_closure_of_tendsto hz_tend (Eventually.of_forall fun k ↦ ⟨x k, (xp k).2, rfl⟩)
  obtain ⟨u₀, _, hfu₀⟩ := hrf hz_cl
  obtain ⟨v₀, _, hgv₀⟩ := hrg hz_cl
  have hy_even : Tendsto (fun n ↦ y (2 * n)) atTop (𝓝 z) := by
    simpa only [y, Function.comp_def] using hz_tend.comp
      (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n) (fun n ↦ by dsimp; omega) tendsto_id)
  have hy_odd : Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 z) := by
    simpa only [y, Function.comp_def] using hz_tend.comp
      (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n + 1) (fun n ↦ by dsimp; omega) tendsto_id)
  have hy_even2 : Tendsto (fun n ↦ y (2 * n + 2)) atTop (𝓝 z) := by
    simpa only [y, Function.comp_def] using hz_tend.comp
      (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n + 2) (fun n ↦ by dsimp; omega) tendsto_id)
  have hTu₀_tend : Tendsto (fun n ↦ y (2 * n + 2)) atTop (𝓝 (T u₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hy_odd)
    calc dist (y (2 * n + 2)) (T u₀)
        = dist (T u₀) (T (x (2 * n + 2))) := dist_comm _ _
      _ ≤ dist (f u₀) (g (x (2 * n + 2))) := hfg.dist_le_left _ _
      _ = dist (y (2 * n + 1)) z := by rw [hfu₀, hx_odd, dist_comm]
  have hTu₀ : T u₀ = z := tendsto_nhds_unique hTu₀_tend hy_even2
  have hTv₀_tend : Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 (T v₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hy_even)
    calc dist (y (2 * n + 1)) (T v₀)
        = dist (T v₀) (T (x (2 * n + 1))) := dist_comm _ _
      _ ≤ dist (g v₀) (f (x (2 * n + 1))) := hfg.dist_le_right _ _
      _ = dist (y (2 * n)) z := by rw [hgv₀, hx_even, dist_comm]
  have hTv₀ : T v₀ = z := tendsto_nhds_unique hTv₀_tend hy_odd
  have hTz_eq_fz : T z = f z := by
    simpa only [hfu₀, hTu₀] using hTf.commute_of_eq (hTu₀.trans hfu₀.symm)
  have hTz_eq_gz : T z = g z := by
    simpa only [hgv₀, hTv₀] using hTg.commute_of_eq (hTv₀.trans hgv₀.symm)
  have hle_z : dist (T z) z ≤ dist (T z) z - ψ (dist (T z) z) := by
    calc dist (T z) z
        = dist (T z) (T u₀) := by rw [hTu₀]
      _ ≤ dist (g z) (f u₀) - ψ (dist (g z) (f u₀)) := (hdist z u₀).trans (min_le_right _ _)
      _ = dist (T z) z - ψ (dist (T z) z) := by rw [← hTz_eq_gz, hfu₀]
  have hTz : T z = z := dist_eq_zero.mp
    ((hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg)))
  exact ⟨z, ⟨hzP, hTz, hTz_eq_fz.symm.trans hTz, hTz_eq_gz.symm.trans hTz⟩,
    fun w ⟨_, hw⟩ ↦ hfg.eq_of_commonFixedPt hw ⟨hTz, hTz_eq_fz.symm.trans hTz,
      hTz_eq_gz.symm.trans hTz⟩⟩

/-- For a globally $(f, g)$-weakly contractive triple $(T, f, g)$ fixing $x_0$ on a metric space,
if a nonempty compact $T$-invariant subset $M$ has either $f$ or $g$ preserving $P_M(x_0)$, then
strict contractivity forces $x_0 \in M$ and $P_M(x_0) = \{x_0\}$. -/
theorem mem_and_metricProjSet_eq_singleton_of_isFGWeaklyContractive {X : Type*} [MetricSpace X]
    {T f g : X → X} {M : Set X} {x₀ : X}
    (hfg : IsFGWeaklyContractive T f g) (hx₀ : T x₀ = x₀ ∧ f x₀ = x₀ ∧ g x₀ = x₀)
    (hM : IsCompact M) (hne : M.Nonempty) (hTM : MapsTo T M M)
    (hP : MapsTo f (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀) ∨
      MapsTo g (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀)) :
    x₀ ∈ M ∧ NormedSpace.metricProjSet M x₀ = {x₀} := by
  obtain ⟨ψ, hψ, hdist⟩ := isFGWeaklyContractive_iff.mp hfg
  obtain ⟨a, haP⟩ := metricProjSet_nonempty_of_isCompact hM hne x₀
  have hTa_ge : infDist x₀ M ≤ dist x₀ (T a) :=
    infDist_le_dist_of_mem (hTM (NormedSpace.metricProjSet_subset M x₀ haP))
  have hinf_zero : infDist x₀ M = 0 := by
    by_contra hne0
    have hpos : 0 < infDist x₀ M := lt_of_le_of_ne infDist_nonneg (Ne.symm hne0)
    have hψ_pos : 0 < ψ (infDist x₀ M) := hψ.map_pos hpos
    rcases hP with hfP | hgP
    · have hfa_dist : dist x₀ (f a) = infDist x₀ M :=
        (NormedSpace.mem_metricProjSet_iff.mp (hfP haP)).2
      have hle : dist x₀ (T a) ≤ dist x₀ (f a) - ψ (dist x₀ (f a)) := by
        simpa only [hx₀.1, hx₀.2.2] using (hdist x₀ a).trans (min_le_right _ _)
      rw [hfa_dist] at hle
      linarith
    · have hga_dist : dist x₀ (g a) = infDist x₀ M :=
        (NormedSpace.mem_metricProjSet_iff.mp (hgP haP)).2
      have hle : dist x₀ (T a) ≤ dist x₀ (g a) - ψ (dist x₀ (g a)) := by
        simpa only [hx₀.1, hx₀.2.1] using (hdist x₀ a).trans (min_le_left _ _)
      rw [hga_dist] at hle
      linarith
  have hx₀_mem : x₀ ∈ M := by
    rw [← hM.isClosed.closure_eq]
    exact (mem_closure_iff_infDist_zero hne).mpr hinf_zero
  refine ⟨hx₀_mem, ?_⟩
  ext y
  rw [NormedSpace.mem_metricProjSet_iff, hinf_zero, mem_singleton_iff]
  refine ⟨fun ⟨_, hyd⟩ ↦ (dist_eq_zero.mp hyd).symm, fun hy ↦ ?_⟩
  rw [hy]
  exact ⟨hx₀_mem, dist_self x₀⟩

/-- **Invariant Approximation from a Common Fixed-Point Anchor** (global $(f, g)$-weakly
contractive form): if $T$ is $(f, g)$-weakly contractive, $x_0$ is a common fixed point of $T, f,
g$, $M$ is a nonempty compact $T$-invariant subset of $X$, and either $f$ or $g$ maps $P_M(x_0)$
into $P_M(x_0)$, then $T, f, g$ admit a unique common fixed point in $P_M(x_0)$ (namely $x_0$). -/
theorem invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt {X : Type*} [MetricSpace X]
    {T f g : X → X} {M : Set X} {x₀ : X}
    (hfg : IsFGWeaklyContractive T f g) (hx₀ : T x₀ = x₀ ∧ f x₀ = x₀ ∧ g x₀ = x₀)
    (hM : IsCompact M) (hne : M.Nonempty) (hTM : MapsTo T M M)
    (hP : MapsTo f (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀) ∨
      MapsTo g (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀)) :
    ∃! z : X, z ∈ NormedSpace.metricProjSet M x₀ ∧ T z = z ∧ f z = z ∧ g z = z := by
  obtain ⟨_, hPeq⟩ := mem_and_metricProjSet_eq_singleton_of_isFGWeaklyContractive
    hfg hx₀ hM hne hTM hP
  refine ⟨x₀, ⟨by rw [hPeq]; exact mem_singleton x₀, hx₀⟩, fun z ⟨hzP, _⟩ ↦ ?_⟩
  rw [hPeq, mem_singleton_iff] at hzP
  exact hzP

/-- Under the hypotheses of `invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt`, the
intersection $P_M(x_0) \cap F(T) \cap F(f) \cap F(g)$ is nonempty. -/
theorem invariant_approx_nonempty_inter {X : Type*} [MetricSpace X]
    {T f g : X → X} {M : Set X} {x₀ : X}
    (hfg : IsFGWeaklyContractive T f g) (hx₀ : T x₀ = x₀ ∧ f x₀ = x₀ ∧ g x₀ = x₀)
    (hM : IsCompact M) (hne : M.Nonempty) (hTM : MapsTo T M M)
    (hP : MapsTo f (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀) ∨
      MapsTo g (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀)) :
    (NormedSpace.metricProjSet M x₀ ∩ fixedPoints T ∩ fixedPoints f ∩ fixedPoints g).Nonempty := by
  obtain ⟨z, ⟨hzP, hzT, hzf, hzg⟩, _⟩ :=
    invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt hfg hx₀ hM hne hTM hP
  exact ⟨z, ⟨⟨⟨hzP, hzT⟩, hzf⟩, hzg⟩⟩

/-- If $x_0$ is not constrained to lie in $F(T) \cap F(f) \cap F(g)$, then nonemptiness of
$F(T) \cap F(f) \cap F(g)$ together with continuity, $(f, g)$-weak contractivity, weak
compatibility, compactness, and $T, f, g$-invariance of $M$ and $P_M(x_0)$ does not guarantee
$P_M(x_0) \cap F(T) \cap F(f) \cap F(g) \ne \emptyset$, witnessed on $\mathbb{R}$ by
$T(x) = |x| / 2$, $f(x) = x$, $g(x) = -x$, $M = [-1, 1]$, and $x_0 = 2$. -/
theorem not_invariant_approx_arbitrary_anchor :
    ∃ (T f g : ℝ → ℝ) (M : Set ℝ) (x₀ : ℝ),
      Continuous T ∧
      IsFGWeaklyContractive T f g ∧
      Function.WeaklyCompatible T f ∧
      Function.WeaklyCompatible T g ∧
      (fixedPoints T ∩ fixedPoints f ∩ fixedPoints g).Nonempty ∧
      IsCompact M ∧
      M.Nonempty ∧
      x₀ ∉ M ∧
      MapsTo T M M ∧
      MapsTo f M M ∧
      MapsTo g M M ∧
      MapsTo f (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀) ∧
      NormedSpace.metricProjSet M x₀ ∩ fixedPoints T ∩ fixedPoints f ∩ fixedPoints g = ∅ := by
  let T : ℝ → ℝ := fun x ↦ |x| / 2
  let f : ℝ → ℝ := id
  let g : ℝ → ℝ := fun x ↦ -x
  let M : Set ℝ := Icc (-1 : ℝ) 1
  have hcont : Continuous T := continuous_abs.div_const 2
  have hfg : IsFGWeaklyContractive T f g := by
    refine isFGWeaklyContractive_iff.mpr ⟨fun t ↦ t / 2,
      (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun _ _ ↦ by ring), fun x y ↦ ?_⟩
    have habs : |(|x| - |y|)| ≤ |x + y| := by
      simpa only [abs_neg, sub_neg_eq_add] using abs_abs_sub_abs_le x (-y)
    have hTdist : dist (T x) (T y) = |(|x| - |y|)| / 2 := by
      simp only [T, Real.dist_eq]
      rw [show |x| / 2 - |y| / 2 = (|x| - |y|) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd1 : dist (f x) (g y) = |x + y| := by
      simp only [f, g, id_eq, Real.dist_eq, sub_neg_eq_add]
    have hd2 : dist (g x) (f y) = |x + y| := by
      simp only [f, g, id_eq, Real.dist_eq]
      rw [show -x - y = -(x + y) by ring, abs_neg]
    rw [hTdist, hd1, hd2, min_self]
    linarith
  have hTf : Function.WeaklyCompatible T f := Function.weaklyCompatible_id_right T
  have hTg : Function.WeaklyCompatible T g := by
    intro x hx
    simp only [T, g] at hx
    have hx0 : x = 0 := by
      rcases le_or_gt x 0 with hnp | _
      · rw [abs_of_nonpos hnp] at hx; linarith
      · linarith [abs_nonneg x]
    subst hx0
    norm_num [T, g]
  have hfp : (fixedPoints T ∩ fixedPoints f ∩ fixedPoints g).Nonempty :=
    ⟨0, ⟨⟨by norm_num [fixedPoints, IsFixedPt, T], rfl⟩,
      by norm_num [fixedPoints, IsFixedPt, g]⟩⟩
  have hMne : M.Nonempty := ⟨0, by norm_num [M]⟩
  have hinf : infDist (2 : ℝ) M = 1 := by
    refine le_antisymm ?_ ((le_infDist hMne).mpr fun y hy ↦ ?_)
    · calc infDist (2 : ℝ) M ≤ dist (2 : ℝ) 1 := infDist_le_dist_of_mem (by norm_num [M])
        _ = 1 := by rw [Real.dist_eq]; norm_num
    · rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
      linarith [hy.2]
  have hPeq : NormedSpace.metricProjSet M 2 = {1} := by
    ext y
    rw [NormedSpace.mem_metricProjSet_iff, hinf, mem_singleton_iff]
    refine ⟨fun ⟨hyM, hyd⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith [hyM.2])] at hyd
      linarith
    · subst hy
      exact ⟨by norm_num [M], by rw [Real.dist_eq]; norm_num⟩
  refine ⟨T, f, g, M, 2, hcont, hfg, hTf, hTg, hfp, isCompact_Icc, hMne,
    by norm_num [M], ?_, mapsTo_id M, ?_, ?_, ?_⟩
  · intro x hx
    have hle : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
    have hnn : 0 ≤ |x| := abs_nonneg x
    change |x| / 2 ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [hPeq]
    exact mapsTo_id {1}
  · ext z
    simp only [hPeq, mem_inter_iff, mem_singleton_iff, mem_fixedPoints_iff,
      mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨rfl, hTz⟩, -⟩, -⟩
    change |(1 : ℝ)| / 2 = 1 at hTz
    norm_num at hTz

/-- **Localized Brosowski–Meinardus Invariant Approximation**: on a metric space $X$, if $M$ is
nonempty compact and $T$-invariant, $x_0$ is a common fixed point of $T, f, g$, $f$ and $g$ map
$P_M(x_0)$ onto $P_M(x_0)$, $T$ is $(f, g)$-nonexpansive relative to $x_0$ on $P_M(x_0)$, $T$
satisfies the $(f, g)$-weak contractive bound on $P_M(x_0)$, and $(T, f)$ and $(T, g)$ are
weakly compatible on $P_M(x_0)$, then $T, f, g$ admit a unique common fixed point in $P_M(x_0)$.
-/
theorem invariant_approx_existsUnique_local {X : Type*} [MetricSpace X]
    {T f g : X → X} {M : Set X} {x₀ : X}
    (hfg_on : ∃ ψ, IsWeakContractionFun ψ ∧
      ∀ x ∈ NormedSpace.metricProjSet M x₀, ∀ y ∈ NormedSpace.metricProjSet M x₀,
        dist (T x) (T y) ≤
          min (dist (f x) (g y) - ψ (dist (f x) (g y)))
            (dist (g x) (f y) - ψ (dist (g x) (f y))))
    (hnonexp : ∀ a ∈ NormedSpace.metricProjSet M x₀,
      dist (T x₀) (T a) ≤ min (dist (f x₀) (g a)) (dist (g x₀) (f a)))
    (hTf : ∀ a ∈ NormedSpace.metricProjSet M x₀, T a = f a → T (f a) = f (T a))
    (hTg : ∀ a ∈ NormedSpace.metricProjSet M x₀, T a = g a → T (g a) = g (T a))
    (hx₀ : T x₀ = x₀ ∧ f x₀ = x₀ ∧ g x₀ = x₀)
    (hM : IsCompact M) (hne : M.Nonempty) (hTM : MapsTo T M M)
    (hfP : MapsTo f (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀))
    (hgP : MapsTo g (NormedSpace.metricProjSet M x₀) (NormedSpace.metricProjSet M x₀))
    (hf_surj : NormedSpace.metricProjSet M x₀ ⊆ f '' NormedSpace.metricProjSet M x₀)
    (hg_surj : NormedSpace.metricProjSet M x₀ ⊆ g '' NormedSpace.metricProjSet M x₀) :
    ∃! z : X, z ∈ NormedSpace.metricProjSet M x₀ ∧ T z = z ∧ f z = z ∧ g z = z := by
  let P : Set X := NormedSpace.metricProjSet M x₀
  have hP_compact : IsCompact P := isCompact_metricProjSet_of_isCompact hM x₀
  have hP_ne : P.Nonempty := metricProjSet_nonempty_of_isCompact hM hne x₀
  have hTP : MapsTo T P P := by
    intro a ha
    have hTaM : T a ∈ M := hTM (NormedSpace.metricProjSet_subset M x₀ ha)
    have hfa_dist : dist x₀ (f a) = infDist x₀ M :=
      (NormedSpace.mem_metricProjSet_iff.mp (hfP ha)).2
    have hle : dist x₀ (T a) ≤ infDist x₀ M := by
      calc dist x₀ (T a) = dist (T x₀) (T a) := by rw [hx₀.1]
        _ ≤ dist (g x₀) (f a) := (hnonexp a ha).trans (min_le_right _ _)
        _ = infDist x₀ M := by rw [hx₀.2.2, hfa_dist]
    exact NormedSpace.mem_metricProjSet_iff.mpr
      ⟨hTaM, le_antisymm hle (infDist_le_dist_of_mem hTaM)⟩
  obtain ⟨ψ, hψ, hdist_on⟩ := hfg_on
  have hfg_res : IsFGWeaklyContractive
      (hTP.restrict T P P) (hfP.restrict f P P) (hgP.restrict g P P) :=
    isFGWeaklyContractive_iff.mpr ⟨ψ, hψ, fun x y ↦ hdist_on x.1 x.2 y.1 y.2⟩
  have hTf_res : Function.WeaklyCompatible (hTP.restrict T P P) (hfP.restrict f P P) :=
    fun x hx ↦ Subtype.ext (hTf x.1 x.2 (congr_arg Subtype.val hx))
  have hTg_res : Function.WeaklyCompatible (hTP.restrict T P P) (hgP.restrict g P P) :=
    fun x hx ↦ Subtype.ext (hTg x.1 x.2 (congr_arg Subtype.val hx))
  have hrf : closure (range (hTP.restrict T P P)) ⊆ range (hfP.restrict f P P) := by
    intro y _
    obtain ⟨x, hxP, hxy⟩ := hf_surj y.2
    exact ⟨⟨x, hxP⟩, Subtype.ext hxy⟩
  have hrg : closure (range (hTP.restrict T P P)) ⊆ range (hgP.restrict g P P) := by
    intro y _
    obtain ⟨x, hxP, hxy⟩ := hg_surj y.2
    exact ⟨⟨x, hxP⟩, Subtype.ext hxy⟩
  exact existsUnique_commonFixedPt_of_mapsTo_isCompact hP_compact hP_ne hTP hfP hgP
    hfg_res hTf_res hTg_res hrf hrg

/-- **Invariant Approximation for Best Approximations** (image-inclusion repair): on a metric
space $X$, if $T$ is continuous and $(f, g)$-weakly contractive, $(T, f)$ and $(T, g)$ are
weakly compatible, $M$ is nonempty and compact, either $f$ or $g$ preserves $P_M(u)$, and
$T(P_M(u)) \subseteq f(P_M(u)) \cap g(P_M(u))$, then $T, f, g$ admit a unique common fixed point
in $P_M(u)$. -/
theorem invariant_approx_existsUnique_bestApprox {X : Type*} [MetricSpace X]
    {T f g : X → X} {M : Set X} {u : X}
    (hcont : Continuous T) (hfg : IsFGWeaklyContractive T f g)
    (hTf : Function.WeaklyCompatible T f) (hTg : Function.WeaklyCompatible T g)
    (hM : IsCompact M) (hne : M.Nonempty)
    (hP : MapsTo f (NormedSpace.metricProjSet M u) (NormedSpace.metricProjSet M u) ∨
      MapsTo g (NormedSpace.metricProjSet M u) (NormedSpace.metricProjSet M u))
    (hTf_img : T '' NormedSpace.metricProjSet M u ⊆ f '' NormedSpace.metricProjSet M u)
    (hTg_img : T '' NormedSpace.metricProjSet M u ⊆ g '' NormedSpace.metricProjSet M u) :
    ∃! z : X, z ∈ NormedSpace.metricProjSet M u ∧ T z = z ∧ f z = z ∧ g z = z := by
  let P : Set X := NormedSpace.metricProjSet M u
  have hP_compact : IsCompact P := isCompact_metricProjSet_of_isCompact hM u
  have hP_ne : P.Nonempty := metricProjSet_nonempty_of_isCompact hM hne u
  have hTP : MapsTo T P P := by
    intro a ha
    rcases hP with hfP | hgP
    · obtain ⟨b, hbP, hba⟩ := hTf_img ⟨a, ha, rfl⟩
      exact hba ▸ hfP hbP
    · obtain ⟨b, hbP, hba⟩ := hTg_img ⟨a, ha, rfl⟩
      exact hba ▸ hgP hbP
  have hTP_closed : IsClosed (T '' P) := (hP_compact.image hcont).isClosed
  exact existsUnique_commonFixedPt_on_isCompact hP_compact hP_ne hTP hfg hTf hTg
    (hTP_closed.closure_eq.symm ▸ hTf_img) (hTP_closed.closure_eq.symm ▸ hTg_img)

/-- **Invariant Approximation for Best Approximations** (surjectivity and non-strict anchor
repair): if $T$ is $(f, g)$-weakly contractive, $(T, f)$ and $(T, g)$ are weakly compatible, $M$
is nonempty compact and $T$-invariant, either $f$ preserves $P_M(u)$ with $d(u, Ta) \le d(u, fa)$
or $g$ preserves $P_M(u)$ with $d(u, Ta) \le d(u, ga)$ on $P_M(u)$, and $f$ and $g$ map $P_M(u)$
onto $P_M(u)$, then $T, f, g$ admit a unique common fixed point in $P_M(u)$. -/
theorem invariant_approx_existsUnique_bestApprox_of_surjOn {X : Type*} [MetricSpace X]
    {T f g : X → X} {M : Set X} {u : X}
    (hfg : IsFGWeaklyContractive T f g) (hTf : Function.WeaklyCompatible T f)
    (hTg : Function.WeaklyCompatible T g) (hM : IsCompact M) (hne : M.Nonempty) (hTM : MapsTo T M M)
    (hP : (MapsTo f (NormedSpace.metricProjSet M u) (NormedSpace.metricProjSet M u) ∧
        ∀ a ∈ NormedSpace.metricProjSet M u, dist u (T a) ≤ dist u (f a)) ∨
      (MapsTo g (NormedSpace.metricProjSet M u) (NormedSpace.metricProjSet M u) ∧
        ∀ a ∈ NormedSpace.metricProjSet M u, dist u (T a) ≤ dist u (g a)))
    (hf_surj : NormedSpace.metricProjSet M u ⊆ f '' NormedSpace.metricProjSet M u)
    (hg_surj : NormedSpace.metricProjSet M u ⊆ g '' NormedSpace.metricProjSet M u) :
    ∃! z : X, z ∈ NormedSpace.metricProjSet M u ∧ T z = z ∧ f z = z ∧ g z = z := by
  let P : Set X := NormedSpace.metricProjSet M u
  have hP_compact : IsCompact P := isCompact_metricProjSet_of_isCompact hM u
  have hP_ne : P.Nonempty := metricProjSet_nonempty_of_isCompact hM hne u
  have hTP : MapsTo T P P := by
    intro a ha
    have hTaM : T a ∈ M := hTM (NormedSpace.metricProjSet_subset M u ha)
    have hle : dist u (T a) ≤ infDist u M := by
      rcases hP with ⟨hfP, hdist⟩ | ⟨hgP, hdist⟩
      · have hfa_dist : dist u (f a) = infDist u M :=
          (NormedSpace.mem_metricProjSet_iff.mp (hfP ha)).2
        exact (hdist a ha).trans_eq hfa_dist
      · have hga_dist : dist u (g a) = infDist u M :=
          (NormedSpace.mem_metricProjSet_iff.mp (hgP ha)).2
        exact (hdist a ha).trans_eq hga_dist
    exact NormedSpace.mem_metricProjSet_iff.mpr
      ⟨hTaM, le_antisymm hle (infDist_le_dist_of_mem hTaM)⟩
  have hclP : closure (T '' P) ⊆ P := closure_minimal (image_subset_iff.mpr hTP) hP_compact.isClosed
  exact existsUnique_commonFixedPt_on_isCompact hP_compact hP_ne hTP hfg hTf hTg
    (hclP.trans hf_surj) (hclP.trans hg_surj)

end InvariantApproximation

end Papers.arxiv_2510_16268
