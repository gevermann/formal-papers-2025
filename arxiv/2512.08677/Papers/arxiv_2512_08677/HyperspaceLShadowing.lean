module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, "L-shadowing for the induced hyperspace homeomorphism", arXiv:2512.08677
   (v1), https://arxiv.org/abs/2512.08677. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08677.LShadowingCharacterization
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Uniform Asymptotic Local Product Structure and Hyperspace L-Shadowing

This module formalizes Sections 1 and 2 of Antunes, Carvalho, and Cordeiro,
*L-shadowing for the induced hyperspace homeomorphism* (`arXiv:2512.08677v1`), proved
unconditionally under standard Lean axioms:

1. **Theorem B** (`hasLShadowing_uniformAsympLPS`): any homeomorphism $f : X \simeq_t X$ of a
   compact metric space with the L-shadowing property exhibits uniform asymptotic convergence
   rates in its asymptotic local-product-structure.
2. **Remark 2.4** (`hasLShadowing_exists_uniformAsympLPSJet_nonempty`): for every $\varepsilon > 0$
   there exist $\delta > 0$ and a divergent scale function $k : (0, \infty) \to \mathbb{N}$ as
   $r \to 0^+$ such that $\Gamma_{\varepsilon, \underline{k}}(x, y)$ is nonempty whenever
   $\mathrm{dist}(x, y) < \delta$.
3. **Theorem A** (`hasLShadowing_iff_nonemptyCompactsMap`): a homeomorphism $f : X \simeq_t X$ of
   a compact metric space has the L-shadowing property if and only if its induced hyperspace
   homeomorphism $2^f : \mathcal{K}(X) \simeq_t \mathcal{K}(X)$ has the L-shadowing property.

## Main declarations

- `Papers.arxiv_2512_08677.hasLShadowing_uniformAsympLPS`: Theorem B.
- `Papers.arxiv_2512_08677.hasLShadowing_exists_uniformAsympLPSJet_nonempty`: Remark 2.4.
- `Papers.arxiv_2512_08677.hasLShadowing_iff_nonemptyCompactsMap`: Theorem A.

## Source correspondence

Corresponds to `PetropolisII__1_.tex` (`arXiv:2512.08677v1`):
- `\label{uniformity}` (Theorem B): `hasLShadowing_uniformAsympLPS`.
- `\label{gammaseq}` (Remark 2.4): `hasLShadowing_exists_uniformAsympLPSJet_nonempty`.
- `\label{hyplshad}` (Theorem A): `hasLShadowing_iff_nonemptyCompactsMap`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2512_08677

open Filter Topology TopologicalSpace Dynamics

/-! ### 1. Uniformity in the asymptotic local-product-structure (Theorem B & Remark 2.4) -/

section UniformAsympLPS

private lemma exists_mem_asympLocalStable_inter_asympLocalUnstable_of_hasLShadowing
    {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} (hf : HasLShadowing f)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      (asympLocalStableSet f η x ∩ asympLocalUnstableSet f η y).Nonempty := by
  obtain ⟨δ₀, hδ₀_pos, hshad⟩ := hf (η / 2) (half_pos hη)
  refine ⟨min δ₀ (η / 2), lt_min hδ₀_pos (half_pos hη), fun x y hxy ↦ ?_⟩
  let ξ : ℤ → X := fun k ↦ if 0 ≤ k then (f ^ k) x else (f ^ k) y
  have hstep_zero : ∀ k : ℤ, k ≠ -1 → dist (f (ξ k)) (ξ (k + 1)) = 0 := by
    intro k hk
    dsimp only [ξ]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ k + 1) h),
        add_comm k 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
    · have hk1 : ¬(0 ≤ k + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
        add_comm k 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
  have hξ_lim : Tendsto (fun k : ℤ ↦ dist (f (ξ k)) (ξ (k + 1))) cofinite (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [eventually_cofinite]
    exact (Set.finite_singleton (-1)).subset fun k hk ↦ by
      by_contra hne
      exact hk (hstep_zero k hne)
  have hξ : IsTwoSidedLimitPseudoOrbit f δ₀ ξ := by
    refine ⟨hδ₀_pos, fun k ↦ ?_, hξ_lim⟩
    by_cases hk : k = -1
    · subst hk
      dsimp only [ξ]
      rw [ite_eq_right_iff.mpr (fun h : (0 : ℤ) ≤ -1 ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ -1 + 1) h)]
      simp only [neg_add_cancel, zpow_zero, Homeomorph.one_apply]
      have hf1 : f ((f ^ (-1 : ℤ)) y) = y := by
        rw [← homeomorph_symm_zpow_apply, zpow_one, f.apply_symm_apply]
      rw [hf1, dist_comm]
      exact (hxy.trans_le (min_le_left δ₀ (η / 2))).le
    · rw [hstep_zero k hk]
      exact hδ₀_pos.le
  obtain ⟨z, -, hz_le, hz_lim⟩ := hshad ξ hξ
  obtain ⟨hz_pos_lim, hz_neg_lim⟩ := tendsto_int_cofinite_iff_nat.mp hz_lim
  refine ⟨z, ⟨?_, fun n ↦ ?_⟩, ⟨?_, fun n ↦ ?_⟩⟩
  · rw [mem_stableSet_iff]
    have heq : (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) z)) =
        fun n : ℕ ↦ dist ((f ^ (n : ℤ)) z) (ξ (n : ℤ)) := by
      funext n
      dsimp only [ξ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg n) h), dist_comm]
    rw [heq]
    exact hz_pos_lim
  · have hn := hz_le (n : ℤ)
    dsimp only [ξ] at hn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg n) h), dist_comm] at hn
    linarith
  · rw [mem_unstableSet_iff, ← Filter.tendsto_add_atTop_iff_nat 1]
    have heq :
        (fun n : ℕ ↦ dist ((f ^ (-((n + 1 : ℕ) : ℤ))) y) ((f ^ (-((n + 1 : ℕ) : ℤ))) z)) =
          fun n : ℕ ↦ dist ((f ^ (-((n + 1 : ℕ) : ℤ))) z) (ξ (-((n + 1 : ℕ) : ℤ))) := by
      funext n
      dsimp only [ξ]
      rw [ite_eq_right_iff.mpr (fun h : (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) ↦ by omega), dist_comm]
    rw [heq]
    exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hz_neg_lim
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
      have hz0 := hz_le 0
      dsimp only [ξ] at hz0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl (0 : ℤ)) h), zpow_zero,
        Homeomorph.one_apply, Homeomorph.one_apply] at hz0
      have hxy_le : dist x y ≤ η / 2 := (hxy.trans_le (min_le_right δ₀ (η / 2))).le
      linarith [dist_triangle y x z, dist_comm x y, dist_comm z x]
    | succ n =>
      have hn := hz_le (-((n + 1 : ℕ) : ℤ))
      dsimp only [ξ] at hn
      rw [ite_eq_right_iff.mpr (fun h : (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) ↦ by omega),
        dist_comm] at hn
      linarith

private lemma asympLocalStableSet_zpow_of_le {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {r : ℝ} {x z : X} {k m : ℕ} (hkm : k ≤ m)
    (hz : (f ^ (k : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (k : ℤ)) x)) :
    (f ^ (m : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (m : ℤ)) x) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · have hbase : z ∈ stableSet f x :=
      (zpow_mem_stableSet_zpow_iff (k : ℤ)).mp hz.1
    exact (zpow_mem_stableSet_zpow_iff (m : ℤ)).mpr hbase
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hshift : ∀ w : X, (f ^ (j : ℤ)) ((f ^ ((k + d : ℕ) : ℤ)) w) =
        (f ^ ((j + d : ℕ) : ℤ)) ((f ^ (k : ℤ)) w) := fun w ↦ by
      rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
      exact congrArg (fun l : ℤ ↦ (f ^ l) w) (by push_cast; omega)
    rw [hshift x, hshift z]
    exact hz.2 (j + d)

private lemma asympLocalUnstableSet_zpow_of_le {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {r : ℝ} {y z : X} {k m : ℕ} (hkm : k ≤ m)
    (hz : (f ^ (-(k : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(k : ℤ))) y)) :
    (f ^ (-(m : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(m : ℤ))) y) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · have hbase : z ∈ unstableSet f y :=
      (zpow_mem_unstableSet_zpow_iff (-(k : ℤ))).mp hz.1
    exact (zpow_mem_unstableSet_zpow_iff (-(m : ℤ))).mpr hbase
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hshift : ∀ w : X, (f ^ (-(j : ℤ))) ((f ^ (-((k + d : ℕ) : ℤ))) w) =
        (f ^ (-((j + d : ℕ) : ℤ))) ((f ^ (-(k : ℤ))) w) := fun w ↦ by
      rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
      exact congrArg (fun l : ℤ ↦ (f ^ l) w) (by push_cast; omega)
    rw [hshift y, hshift z]
    exact hz.2 (j + d)

/-- **Theorem B**: if $f : X \simeq_t X$ is a homeomorphism of a compact
metric space with the L-shadowing property, then for every $\varepsilon > 0$ there exists
$\delta > 0$ such that for every $r > 0$ there exists $k \ge 1$ such that whenever
$\mathrm{dist}(x, y) < \delta$, there is $z \in V^s_\varepsilon(x) \cap V^u_\varepsilon(y)$ with
$f^k(z) \in V^s_r(f^k(x))$ and $f^{-k}(z) \in V^u_r(f^{-k}(y))$. -/
theorem hasLShadowing_uniformAsympLPS {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hf : HasLShadowing f) :
    ∀ ε > 0, ∃ δ > 0, ∀ r > 0, ∃ k : ℕ, 1 ≤ k ∧ ∀ x y : X, dist x y < δ →
      ∃ z ∈ asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y,
        (f ^ (k : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (k : ℤ)) x) ∧
          (f ^ (-(k : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(k : ℤ))) y) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hALPS : HasAsympLocalProductStructure f :=
    ((hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure f).mp hf).2
  obtain ⟨δ₀, hδ₀_pos, hshad_third⟩ :=
    exists_mem_asympLocalStable_inter_asympLocalUnstable_of_hasLShadowing hf
      (by linarith : 0 < ε / 3)
  let δ : ℝ := min (δ₀ / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith)
  obtain ⟨r₀, hr₀_pos, hseq⟩ := hbad δ hδ_pos
  let hseq1 : ∀ n : ℕ, ∃ x y : X, dist x y < δ ∧
      ∀ z ∈ asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y,
        (f ^ ((n + 1 : ℕ) : ℤ)) z ∈ asympLocalStableSet f r₀ ((f ^ ((n + 1 : ℕ) : ℤ)) x) →
        (f ^ (-((n + 1 : ℕ) : ℤ))) z ∈
          asympLocalUnstableSet f r₀ ((f ^ (-((n + 1 : ℕ) : ℤ))) y) →
        False := fun n ↦ hseq (n + 1) (by omega)
  let xseq : ℕ → X := fun n ↦ (hseq1 n).choose
  let yseq : ℕ → X := fun n ↦ (hseq1 n).choose_spec.choose
  have hxy_lt : ∀ n : ℕ, dist (xseq n) (yseq n) < δ :=
    fun n ↦ (hseq1 n).choose_spec.choose_spec.1
  have hno_z : ∀ (n : ℕ),
      ∀ z ∈ asympLocalStableSet f ε (xseq n) ∩ asympLocalUnstableSet f ε (yseq n),
        (f ^ ((n + 1 : ℕ) : ℤ)) z ∈ asympLocalStableSet f r₀ ((f ^ ((n + 1 : ℕ) : ℤ)) (xseq n)) →
        (f ^ (-((n + 1 : ℕ) : ℤ))) z ∈
          asympLocalUnstableSet f r₀ ((f ^ (-((n + 1 : ℕ) : ℤ))) (yseq n)) →
        False :=
    fun n ↦ (hseq1 n).choose_spec.choose_spec.2
  let r : ℝ := min r₀ (ε / 4)
  have hr_pos : 0 < r := lt_min hr₀_pos (by linarith)
  have hdisj :
      ∀ n : ℕ, asympLocalStableSet f r (xseq n) ∩ asympLocalUnstableSet f r (yseq n) = ∅ := by
    intro n
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hz_eps : z ∈ asympLocalStableSet f ε (xseq n) ∩ asympLocalUnstableSet f ε (yseq n) :=
      ⟨asympLocalStableSet_mono (by linarith [min_le_right r₀ (ε / 4)]) _ hz.1,
       asympLocalUnstableSet_mono (by linarith [min_le_right r₀ (ε / 4)]) _ hz.2⟩
    have hzk_s : (f ^ ((n + 1 : ℕ) : ℤ)) z ∈
        asympLocalStableSet f r₀ ((f ^ ((n + 1 : ℕ) : ℤ)) (xseq n)) := by
      have h0 : (f ^ (0 : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (0 : ℤ)) (xseq n)) := by
        simpa only [zpow_zero, Homeomorph.one_apply] using hz.1
      exact asympLocalStableSet_mono (min_le_left r₀ (ε / 4)) _
        (asympLocalStableSet_zpow_of_le (Nat.zero_le (n + 1)) h0)
    have hzk_u : (f ^ (-((n + 1 : ℕ) : ℤ))) z ∈
        asympLocalUnstableSet f r₀ ((f ^ (-((n + 1 : ℕ) : ℤ))) (yseq n)) := by
      have h0 : (f ^ (-(0 : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(0 : ℤ))) (yseq n)) := by
        simpa only [neg_zero, zpow_zero, Homeomorph.one_apply] using hz.2
      exact asympLocalUnstableSet_mono (min_le_left r₀ (ε / 4)) _
        (asympLocalUnstableSet_zpow_of_le (Nat.zero_le (n + 1)) h0)
    exact hno_z n z hz_eps hzk_s hzk_u
  obtain ⟨δ₁, hδ₁_pos, hALPS_r⟩ := hALPS r hr_pos
  let δ' : ℝ := min (δ₁ / 2) (min (r / 2) (ε / 6))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ₁_pos) (lt_min (half_pos hr_pos) (by linarith))
  obtain ⟨⟨x, y⟩, -, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (xseq n, yseq n))
  have hx_tendsto : Tendsto (fun j : ℕ ↦ xseq (φ j)) atTop (nhds x) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tendsto
  have hy_tendsto : Tendsto (fun j : ℕ ↦ yseq (φ j)) atTop (nhds y) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tendsto
  have hxy_bound : dist x y < δ₀ := by
    have hlim : Tendsto (fun j : ℕ ↦ dist (xseq (φ j)) (yseq (φ j))) atTop (nhds (dist x y)) :=
      (continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_tendsto
    have hle : dist x y ≤ δ :=
      le_of_tendsto hlim (Eventually.of_forall fun j ↦ (hxy_lt (φ j)).le)
    exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
  obtain ⟨z, hz_s3, hz_u3⟩ := hshad_third x y hxy_bound
  obtain ⟨δ_r, hδ_r_pos, hshad_r⟩ := hf r hr_pos
  let η : ℝ := min (δ' / 2) (δ_r / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ'_pos) (half_pos hδ_r_pos)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hz_s3.1 η hη_pos)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hz_u3.1 η hη_pos)
  let k : ℕ := max 1 (max K₁ K₂)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hzk_s : dist ((f ^ (k : ℤ)) z) ((f ^ (k : ℤ)) x) < η := by
    rw [dist_comm]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      hK₁ k ((le_max_left K₁ K₂).trans (le_max_right 1 _))
  have hzk_u : dist ((f ^ (-(k : ℤ))) z) ((f ^ (-(k : ℤ))) y) < η := by
    rw [dist_comm]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      hK₂ k ((le_max_right K₁ K₂).trans (le_max_right 1 _))
  have hclose_x : ∀ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
      ∀ᶠ j : ℕ in atTop, dist ((f ^ i) (xseq (φ j))) ((f ^ i) x) < η := by
    intro i _
    have hcont : Continuous (fun p : X ↦ dist ((f ^ i) p) ((f ^ i) x)) :=
      (f ^ i).continuous.dist continuous_const
    have hlim : Tendsto (fun j : ℕ ↦ dist ((f ^ i) (xseq (φ j))) ((f ^ i) x)) atTop (nhds 0) := by
      have h0 := (hcont.tendsto x).comp hx_tendsto
      rw [dist_self] at h0
      exact h0
    refine (Metric.tendsto_nhds.mp hlim η hη_pos).mono fun j hj ↦ ?_
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hj
  have hclose_y : ∀ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
      ∀ᶠ j : ℕ in atTop, dist ((f ^ i) (yseq (φ j))) ((f ^ i) y) < η := by
    intro i _
    have hcont : Continuous (fun p : X ↦ dist ((f ^ i) p) ((f ^ i) y)) :=
      (f ^ i).continuous.dist continuous_const
    have hlim : Tendsto (fun j : ℕ ↦ dist ((f ^ i) (yseq (φ j))) ((f ^ i) y)) atTop (nhds 0) := by
      have h0 := (hcont.tendsto y).comp hy_tendsto
      rw [dist_self] at h0
      exact h0
    refine (Metric.tendsto_nhds.mp hlim η hη_pos).mono fun j hj ↦ ?_
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hj
  have hev_all : ∀ᶠ j : ℕ in atTop,
      k < φ j ∧
      (∀ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), dist ((f ^ i) (xseq (φ j))) ((f ^ i) x) < η) ∧
      (∀ i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), dist ((f ^ i) (yseq (φ j))) ((f ^ i) y) < η) :=
    (eventually_gt_atTop k |>.mono fun j hj ↦ hj.trans_le (hφ_mono.id_le j)).and
      (((Filter.eventually_all_finset _).mpr hclose_x).and
        ((Filter.eventually_all_finset _).mpr hclose_y))
  obtain ⟨j, hkj, hxj_close, hyj_close⟩ := hev_all.exists
  let n : ℕ := φ j
  have hkm : k ≤ n + 1 := by omega
  have hk_mem_Icc : (k : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnegk_mem_Icc : -(k : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hjump1 : dist ((f ^ (k : ℤ)) z) ((f ^ (k : ℤ)) (xseq n)) < δ_r := by
    have h1 := hxj_close (k : ℤ) hk_mem_Icc
    have htri := dist_triangle ((f ^ (k : ℤ)) z) ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) (xseq n))
    have hη_le : η ≤ δ_r / 2 := min_le_right _ _
    linarith [dist_comm ((f ^ (k : ℤ)) (xseq n)) ((f ^ (k : ℤ)) x)]
  have hjump2 : dist ((f ^ (-(k : ℤ))) (yseq n)) ((f ^ (-(k : ℤ))) z) < δ_r := by
    have h1 := hyj_close (-(k : ℤ)) hnegk_mem_Icc
    have htri := dist_triangle ((f ^ (-(k : ℤ))) (yseq n)) ((f ^ (-(k : ℤ))) y) ((f ^ (-(k : ℤ))) z)
    have hη_le : η ≤ δ_r / 2 := min_le_right _ _
    linarith [dist_comm ((f ^ (-(k : ℤ))) z) ((f ^ (-(k : ℤ))) y)]
  let w : ℤ → X := fun i ↦
    if (k : ℤ) ≤ i then (f ^ i) (xseq n)
    else if -(k : ℤ) ≤ i then (f ^ i) z
    else (f ^ i) (yseq n)
  have hw_step_zero : ∀ i : ℤ, i ≠ (k : ℤ) - 1 → i ≠ -(k : ℤ) - 1 →
      dist (f (w i)) (w (i + 1)) = 0 := by
    intro i hi1 hi2
    dsimp only [w]
    by_cases hki : (k : ℤ) ≤ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hki h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (k : ℤ) ≤ i + 1) h),
        add_comm i 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
    · by_cases hnegki : -(k : ℤ) ≤ i
      · have hki1 : ¬((k : ℤ) ≤ i + 1) := by omega
        have hnegki1 : -(k : ℤ) ≤ i + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
          ite_eq_left_iff.mpr (fun h ↦ absurd hnegki h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hki1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hnegki1 h),
          add_comm i 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
      · have hki1 : ¬((k : ℤ) ≤ i + 1) := by omega
        have hnegki1 : ¬(-(k : ℤ) ≤ i + 1) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnegki),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hki1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnegki1),
          add_comm i 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
  have hw_lim : Tendsto (fun i : ℤ ↦ dist (f (w i)) (w (i + 1))) cofinite (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [eventually_cofinite]
    refine ({(k : ℤ) - 1, -(k : ℤ) - 1} : Set ℤ).toFinite.subset fun i hi ↦ ?_
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hi (hw_step_zero i hnot.1 hnot.2)
  have hw_po : IsTwoSidedLimitPseudoOrbit f δ_r w := by
    refine ⟨hδ_r_pos, fun i ↦ ?_, hw_lim⟩
    by_cases hi1 : i = (k : ℤ) - 1
    · subst hi1
      have hw1 : w ((k : ℤ) - 1) = (f ^ ((k : ℤ) - 1)) z := by
        dsimp only [w]; split_ifs <;> first | omega | rfl
      have hw2 : w ((k : ℤ) - 1 + 1) = (f ^ (k : ℤ)) (xseq n) := by
        dsimp only [w]
        split_ifs
        · exact congrArg (fun l : ℤ ↦ (f ^ l) (xseq n)) (by omega)
        · omega
        · omega
      rw [hw1, hw2]
      have hstep : f ((f ^ ((k : ℤ) - 1)) z) = (f ^ (k : ℤ)) z := by
        change (f ^ (1 : ℤ)) ((f ^ ((k : ℤ) - 1)) z) = (f ^ (k : ℤ)) z
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) z) (by omega)
      rw [hstep]
      exact hjump1.le
    · by_cases hi2 : i = -(k : ℤ) - 1
      · subst hi2
        have hw1 : w (-(k : ℤ) - 1) = (f ^ (-(k : ℤ) - 1)) (yseq n) := by
          dsimp only [w]; split_ifs <;> first | omega | rfl
        have hw2 : w (-(k : ℤ) - 1 + 1) = (f ^ (-(k : ℤ))) z := by
          dsimp only [w]
          split_ifs
          · omega
          · exact congrArg (fun l : ℤ ↦ (f ^ l) z) (by omega)
          · omega
        rw [hw1, hw2]
        have hstep : f ((f ^ (-(k : ℤ) - 1)) (yseq n)) = (f ^ (-(k : ℤ))) (yseq n) := by
          change (f ^ (1 : ℤ)) ((f ^ (-(k : ℤ) - 1)) (yseq n)) = (f ^ (-(k : ℤ))) (yseq n)
          rw [← homeomorph_zpow_add_apply]
          exact congrArg (fun l : ℤ ↦ (f ^ l) (yseq n)) (by omega)
        rw [hstep]
        exact hjump2.le
      · rw [hw_step_zero i hi1 hi2]
        exact hδ_r_pos.le
  obtain ⟨z', -, hz'_le, hz'_lim⟩ := hshad_r w hw_po
  obtain ⟨hz'_pos_lim, hz'_neg_lim⟩ := tendsto_int_cofinite_iff_nat.mp hz'_lim
  have hz'_stable : z' ∈ asympLocalStableSet f ε (xseq n) := by
    refine ⟨?_, fun j' ↦ ?_⟩
    · rw [mem_stableSet_iff, ← Filter.tendsto_add_atTop_iff_nat k]
      have heq :
          (fun j' : ℕ ↦ dist ((f ^ ((j' + k : ℕ) : ℤ)) (xseq n)) ((f ^ ((j' + k : ℕ) : ℤ)) z')) =
            fun j' : ℕ ↦ dist ((f ^ ((j' + k : ℕ) : ℤ)) z') (w ((j' + k : ℕ) : ℤ)) := by
        funext j'
        have hw_eq : w ((j' + k : ℕ) : ℤ) = (f ^ ((j' + k : ℕ) : ℤ)) (xseq n) := by
          dsimp only [w]; split_ifs <;> first | omega | rfl
        rw [hw_eq, dist_comm]
      rw [heq]
      exact (Filter.tendsto_add_atTop_iff_nat k).mpr hz'_pos_lim
    · by_cases hj' : k ≤ j'
      · have hw_eq : w (j' : ℤ) = (f ^ (j' : ℤ)) (xseq n) := by
          dsimp only [w]; split_ifs <;> first | omega | rfl
        have hle := hz'_le (j' : ℤ)
        rw [hw_eq, dist_comm] at hle
        exact hle.trans ((min_le_right r₀ (ε / 4)).trans (by linarith))
      · have hj'_mem : (j' : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 : dist ((f ^ (j' : ℤ)) (xseq n)) ((f ^ (j' : ℤ)) x) < η :=
          hxj_close (j' : ℤ) hj'_mem
        have h2 : dist ((f ^ (j' : ℤ)) x) ((f ^ (j' : ℤ)) z) ≤ ε / 3 := hz_s3.2 j'
        have h3 : dist ((f ^ (j' : ℤ)) z) ((f ^ (j' : ℤ)) z') ≤ r := by
          have hw_eq : w (j' : ℤ) = (f ^ (j' : ℤ)) z := by
            dsimp only [w]; split_ifs <;> first | omega | rfl
          have hle := hz'_le (j' : ℤ)
          rw [hw_eq, dist_comm] at hle
          exact hle
        have hη_le : η < ε / 6 :=
          (min_le_left _ _).trans_lt ((half_lt_self hδ'_pos).trans_le
            ((min_le_right _ _).trans (min_le_right _ _)))
        have hr_le : r ≤ ε / 4 := min_le_right _ _
        linarith [dist_triangle ((f ^ (j' : ℤ)) (xseq n)) ((f ^ (j' : ℤ)) x) ((f ^ (j' : ℤ)) z),
          dist_triangle ((f ^ (j' : ℤ)) (xseq n)) ((f ^ (j' : ℤ)) z) ((f ^ (j' : ℤ)) z')]
  have hz'_unstable : z' ∈ asympLocalUnstableSet f ε (yseq n) := by
    refine ⟨?_, fun j' ↦ ?_⟩
    · rw [mem_unstableSet_iff, ← Filter.tendsto_add_atTop_iff_nat (k + 1)]
      have heq :
          (fun j' : ℕ ↦
              dist ((f ^ (-((j' + (k + 1) : ℕ) : ℤ))) (yseq n))
                ((f ^ (-((j' + (k + 1) : ℕ) : ℤ))) z')) =
            fun j' : ℕ ↦
              dist ((f ^ (-((j' + (k + 1) : ℕ) : ℤ))) z')
                (w (-((j' + (k + 1) : ℕ) : ℤ))) := by
        funext j'
        have hw_eq :
            w (-((j' + (k + 1) : ℕ) : ℤ)) = (f ^ (-((j' + (k + 1) : ℕ) : ℤ))) (yseq n) := by
          dsimp only [w]; split_ifs <;> first | (push_cast at *; omega) | rfl
        rw [hw_eq, dist_comm]
      rw [heq]
      exact (Filter.tendsto_add_atTop_iff_nat (k + 1)).mpr hz'_neg_lim
    · by_cases hj' : k < j'
      · have hw_eq : w (-(j' : ℤ)) = (f ^ (-(j' : ℤ))) (yseq n) := by
          dsimp only [w]; split_ifs <;> first | (push_cast at *; omega) | rfl
        have hle := hz'_le (-(j' : ℤ))
        rw [hw_eq, dist_comm] at hle
        exact hle.trans ((min_le_right r₀ (ε / 4)).trans (by linarith))
      · have hj'_mem : -(j' : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 : dist ((f ^ (-(j' : ℤ))) (yseq n)) ((f ^ (-(j' : ℤ))) y) < η :=
          hyj_close (-(j' : ℤ)) hj'_mem
        have h2 : dist ((f ^ (-(j' : ℤ))) y) ((f ^ (-(j' : ℤ))) z) ≤ ε / 3 := hz_u3.2 j'
        have h3 : dist ((f ^ (-(j' : ℤ))) z) ((f ^ (-(j' : ℤ))) z') ≤ r := by
          have hw_eq : w (-(j' : ℤ)) = (f ^ (-(j' : ℤ))) z := by
            dsimp only [w]; split_ifs <;> first | (push_cast at *; omega) | rfl
          have hle := hz'_le (-(j' : ℤ))
          rw [hw_eq, dist_comm] at hle
          exact hle
        have hη_le : η < ε / 6 :=
          (min_le_left _ _).trans_lt ((half_lt_self hδ'_pos).trans_le
            ((min_le_right _ _).trans (min_le_right _ _)))
        have hr_le : r ≤ ε / 4 := min_le_right _ _
        linarith [dist_triangle ((f ^ (-(j' : ℤ))) (yseq n)) ((f ^ (-(j' : ℤ))) y)
            ((f ^ (-(j' : ℤ))) z),
          dist_triangle ((f ^ (-(j' : ℤ))) (yseq n)) ((f ^ (-(j' : ℤ))) z)
            ((f ^ (-(j' : ℤ))) z')]
  have hz'_mn_s : (f ^ ((n + 1 : ℕ) : ℤ)) z' ∈
      asympLocalStableSet f r₀ ((f ^ ((n + 1 : ℕ) : ℤ)) (xseq n)) := by
    refine asympLocalStableSet_mono (min_le_left r₀ (ε / 4)) _ ⟨?_, fun j' ↦ ?_⟩
    · exact (zpow_mem_stableSet_zpow_iff ((n + 1 : ℕ) : ℤ)).mpr hz'_stable.1
    · have hshift : ∀ p : X, (f ^ (j' : ℤ)) ((f ^ ((n + 1 : ℕ) : ℤ)) p) =
          (f ^ ((j' + (n + 1) : ℕ) : ℤ)) p := fun p ↦ by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) p) (by push_cast; omega)
      rw [hshift (xseq n), hshift z']
      have hw_eq : w ((j' + (n + 1) : ℕ) : ℤ) = (f ^ ((j' + (n + 1) : ℕ) : ℤ)) (xseq n) := by
        dsimp only [w]; split_ifs <;> first | omega | rfl
      have hle := hz'_le ((j' + (n + 1) : ℕ) : ℤ)
      rw [hw_eq, dist_comm] at hle
      exact hle
  have hz'_mn_u : (f ^ (-((n + 1 : ℕ) : ℤ))) z' ∈
      asympLocalUnstableSet f r₀ ((f ^ (-((n + 1 : ℕ) : ℤ))) (yseq n)) := by
    refine asympLocalUnstableSet_mono (min_le_left r₀ (ε / 4)) _ ⟨?_, fun j' ↦ ?_⟩
    · exact (zpow_mem_unstableSet_zpow_iff (-((n + 1 : ℕ) : ℤ))).mpr hz'_unstable.1
    · have hshift : ∀ p : X, (f ^ (-(j' : ℤ))) ((f ^ (-((n + 1 : ℕ) : ℤ))) p) =
          (f ^ (-((j' + (n + 1) : ℕ) : ℤ))) p := fun p ↦ by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) p) (by push_cast; omega)
      rw [hshift (yseq n), hshift z']
      have hw_eq : w (-((j' + (n + 1) : ℕ) : ℤ)) =
          (f ^ (-((j' + (n + 1) : ℕ) : ℤ))) (yseq n) := by
        dsimp only [w]; split_ifs <;> first | omega | rfl
      have hle := hz'_le (-((j' + (n + 1) : ℕ) : ℤ))
      rw [hw_eq, dist_comm] at hle
      exact hle
  exact hno_z n z' ⟨hz'_stable, hz'_unstable⟩ hz'_mn_s hz'_mn_u

private def nestedUniformScale (L₀ L' L₁ : ℕ → ℕ) : ℕ → ℕ
  | 0 => L₀ 0
  | m + 1 => nestedUniformScale L₀ L' L₁ m + max (L' m) (L₁ m)

private lemma nestedUniformScale_ge {L₀ L' L₁ : ℕ → ℕ}
    (hL₀ : 1 ≤ L₀ 0) (hL' : ∀ m : ℕ, 1 ≤ L' m) (m : ℕ) :
    m + 1 ≤ nestedUniformScale L₀ L' L₁ m := by
  induction m with
  | zero => exact hL₀
  | succ m ih =>
    have hmax : 1 ≤ max (L' m) (L₁ m) := (hL' m).trans (le_max_left _ _)
    simp only [nestedUniformScale]
    omega

private lemma nestedUniformScale_mono (L₀ L' L₁ : ℕ → ℕ) :
    Monotone (nestedUniformScale L₀ L' L₁) :=
  monotone_nat_of_le_succ fun m ↦ by
    simp only [nestedUniformScale]
    exact Nat.le_add_right _ _

private def nestedScaleInvariant {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X)
    (ε : ℝ) (r : ℕ → ℝ) (N : ℕ → ℕ) (x y : X) (m : ℕ) (w : X) : Prop :=
  (∀ j : ℕ, dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) w) ≤ ε - ε / (2 : ℝ) ^ (m + 1)) ∧
  (∀ j : ℕ, dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) w) ≤ ε - ε / (2 : ℝ) ^ (m + 1)) ∧
  (∀ j : ℕ, N m ≤ j → dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) w) ≤ r m) ∧
  (∀ j : ℕ, N m ≤ j → dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) w) ≤ r m)

private lemma nestedScaleInvariant_step {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    {ε : ℝ} (hε : 0 < ε) {η δ η' δ' r : ℕ → ℝ} {L₀ L' L₁ : ℕ → ℕ}
    (hη_eq : ∀ m : ℕ, η m = min ε 1 / (2 : ℝ) ^ (m + 3))
    (hδ_pos : ∀ m : ℕ, 0 < δ m)
    (hη'_le : ∀ m : ℕ, η' m ≤ η (m + 1) ∧ η' m ≤ δ (m + 1) / 4)
    (hδ'_pos : ∀ m : ℕ, 0 < δ' m)
    (hr_pos : ∀ m : ℕ, 0 < r m)
    (hr_le : ∀ m : ℕ, r m ≤ 1 / (2 : ℝ) ^ (m + 3) ∧ r m ≤ δ' m / 2 ∧ r m ≤ δ (m + 1) / 4)
    (hL'_prop : ∀ (m : ℕ) (a b : X), dist a b < δ' m →
      ∃ z ∈ asympLocalStableSet f (η' m) a ∩ asympLocalUnstableSet f (η' m) b,
        (f ^ (L' m : ℤ)) z ∈ asympLocalStableSet f (r (m + 1) / 2) ((f ^ (L' m : ℤ)) a) ∧
          (f ^ (-(L' m : ℤ))) z ∈ asympLocalUnstableSet f (r (m + 1) / 2) ((f ^ (-(L' m : ℤ))) b))
    (hL₁_prop : ∀ (m : ℕ) (a b : X), dist a b < δ (m + 1) →
      ∃ z ∈ asympLocalStableSet f (η (m + 1)) a ∩ asympLocalUnstableSet f (η (m + 1)) b,
        (f ^ (L₁ m : ℤ)) z ∈ asympLocalStableSet f (r (m + 1) / 2) ((f ^ (L₁ m : ℤ)) a) ∧
          (f ^ (-(L₁ m : ℤ))) z ∈ asympLocalUnstableSet f (r (m + 1) / 2) ((f ^ (-(L₁ m : ℤ))) b))
    {x y zm : X} {m : ℕ}
    (hzm : nestedScaleInvariant f ε r (nestedUniformScale L₀ L' L₁) x y m zm) :
    ∃ zm1 : X,
      nestedScaleInvariant f ε r (nestedUniformScale L₀ L' L₁) x y (m + 1) zm1 ∧
      (∀ j : ℕ, nestedUniformScale L₀ L' L₁ m ≤ j →
        dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) zm1) ≤ 1 / (2 : ℝ) ^ (m + 3)) ∧
      (∀ j : ℕ, nestedUniformScale L₀ L' L₁ m ≤ j →
        dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) zm1) ≤ 1 / (2 : ℝ) ^ (m + 3)) ∧
      (∀ j : ℕ, j < nestedUniformScale L₀ L' L₁ m →
        dist ((f ^ (j : ℤ)) zm) ((f ^ (j : ℤ)) zm1) ≤ 1 / (2 : ℝ) ^ (m + 3)) ∧
      (∀ j : ℕ, j < nestedUniformScale L₀ L' L₁ m →
        dist ((f ^ (-(j : ℤ))) zm) ((f ^ (-(j : ℤ))) zm1) ≤ 1 / (2 : ℝ) ^ (m + 3)) := by
  let N := nestedUniformScale L₀ L' L₁
  rcases hzm with ⟨hzm_s, hzm_u, hzm_tail_s, hzm_tail_u⟩
  have hdist_u : dist ((f ^ (N m : ℤ)) x) ((f ^ (N m : ℤ)) zm) < δ' m :=
    (hzm_tail_s (N m) le_rfl).trans_lt ((hr_le m).2.1.trans_lt (half_lt_self (hδ'_pos m)))
  obtain ⟨u, hu_mem, hu_s, -⟩ :=
    hL'_prop m ((f ^ (N m : ℤ)) x) ((f ^ (N m : ℤ)) zm) (by exact hdist_u)
  let w : X := (f ^ (-(N m : ℤ))) u
  have hwu : (f ^ (N m : ℤ)) w = u := by
    dsimp only [w]
    rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  have hw_at_negN : dist ((f ^ (-(N m : ℤ))) w) ((f ^ (-(N m : ℤ))) zm) ≤ δ (m + 1) / 4 := by
    have hshift : ∀ p : X, (f ^ (-(N m : ℤ))) p =
        (f ^ (-((2 * N m : ℕ) : ℤ))) ((f ^ (N m : ℤ)) p) := fun p ↦ by
      have hexp : -(N m : ℤ) = -((2 * N m : ℕ) : ℤ) + (N m : ℤ) := by push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply]
    rw [hshift w, hshift zm, hwu, dist_comm]
    exact (hu_mem.2.2 (2 * N m)).trans (hη'_le m).2
  have hdist_v : dist ((f ^ (-(N m : ℤ))) w) ((f ^ (-(N m : ℤ))) y) < δ (m + 1) := by
    have h1 : dist ((f ^ (-(N m : ℤ))) zm) ((f ^ (-(N m : ℤ))) y) ≤ δ (m + 1) / 4 := by
      rw [dist_comm]
      exact (hzm_tail_u (N m) le_rfl).trans (hr_le m).2.2
    have htri := dist_triangle ((f ^ (-(N m : ℤ))) w) ((f ^ (-(N m : ℤ))) zm)
      ((f ^ (-(N m : ℤ))) y)
    linarith [hδ_pos (m + 1)]
  obtain ⟨v, hv_mem, hv_s, hv_u⟩ :=
    hL₁_prop m ((f ^ (-(N m : ℤ))) w) ((f ^ (-(N m : ℤ))) y) (by exact hdist_v)
  let zm1 : X := (f ^ (N m : ℤ)) v
  have hzm1_v : (f ^ (-(N m : ℤ))) zm1 = v := by
    dsimp only [zm1]
    rw [← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  have hη_le_eps : η (m + 1) ≤ ε / (2 : ℝ) ^ (m + 4) := by
    rw [hη_eq (m + 1)]
    exact div_le_div_of_nonneg_right (min_le_left ε 1) (by positivity)
  have hη_le_one : η (m + 1) ≤ 1 / (2 : ℝ) ^ (m + 4) := by
    rw [hη_eq (m + 1)]
    exact div_le_div_of_nonneg_right (min_le_right ε 1) (by positivity)
  have h2eta_eps : η' m + η (m + 1) ≤ ε / (2 : ℝ) ^ (m + 2) := by
    have h1 : η' m ≤ η (m + 1) := (hη'_le m).1
    have hrew : ε / (2 : ℝ) ^ (m + 4) + ε / (2 : ℝ) ^ (m + 4) ≤ ε / (2 : ℝ) ^ (m + 2) := by
      rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
      have hpos : 0 ≤ ε / (2 : ℝ) ^ (m + 2) := by positivity
      have halg : ε / ((2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ 2) +
          ε / ((2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ 2) = (1 / 2) * (ε / (2 : ℝ) ^ (m + 2)) := by ring
      linarith
    linarith
  have h2eta_one : η' m + η (m + 1) ≤ 1 / (2 : ℝ) ^ (m + 3) := by
    have h1 : η' m ≤ η (m + 1) := (hη'_le m).1
    have hrew : 1 / (2 : ℝ) ^ (m + 3) = 1 / (2 : ℝ) ^ (m + 4) + 1 / (2 : ℝ) ^ (m + 4) := by
      rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
      ring
    linarith
  have h1_le_half : 1 / (2 : ℝ) ^ (m + 4) ≤ 1 / (2 : ℝ) ^ (m + 3) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hfwd_ge_Nm : ∀ j : ℕ, N m ≤ j →
      dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) zm1) ≤ η' m + η (m + 1) := by
    intro j hjN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
    have hx_eq : (f ^ ((N m + d : ℕ) : ℤ)) x = (f ^ (d : ℤ)) ((f ^ (N m : ℤ)) x) := by
      have hexp : ((N m + d : ℕ) : ℤ) = (d : ℤ) + (N m : ℤ) := by push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply]
    have hw_eq : (f ^ ((N m + d : ℕ) : ℤ)) w =
        (f ^ ((2 * N m + d : ℕ) : ℤ)) ((f ^ (-(N m : ℤ))) w) := by
      have hexp : ((N m + d : ℕ) : ℤ) = ((2 * N m + d : ℕ) : ℤ) + -(N m : ℤ) := by
        push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply]
    have hzm1_eq : (f ^ ((N m + d : ℕ) : ℤ)) zm1 = (f ^ ((2 * N m + d : ℕ) : ℤ)) v := by
      rw [← hzm1_v]
      have hexp : ((N m + d : ℕ) : ℤ) = ((2 * N m + d : ℕ) : ℤ) + -(N m : ℤ) := by
        push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply]
    have h1 : dist ((f ^ ((N m + d : ℕ) : ℤ)) x) ((f ^ ((N m + d : ℕ) : ℤ)) w) ≤ η' m := by
      have hw_eq2 : (f ^ ((N m + d : ℕ) : ℤ)) w = (f ^ (d : ℤ)) u := by
        rw [← hwu]
        have hexp : ((N m + d : ℕ) : ℤ) = (d : ℤ) + (N m : ℤ) := by push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply]
      rw [hx_eq, hw_eq2]
      exact hu_mem.1.2 d
    have h2 : dist ((f ^ ((N m + d : ℕ) : ℤ)) w) ((f ^ ((N m + d : ℕ) : ℤ)) zm1) ≤ η (m + 1) := by
      rw [hw_eq, hzm1_eq]
      exact hv_mem.1.2 (2 * N m + d)
    have htri := dist_triangle ((f ^ ((N m + d : ℕ) : ℤ)) x)
      ((f ^ ((N m + d : ℕ) : ℤ)) w) ((f ^ ((N m + d : ℕ) : ℤ)) zm1)
    linarith
  have hbwd_ge_Nm : ∀ j : ℕ, N m ≤ j →
      dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) zm1) ≤ η (m + 1) := by
    intro j hjN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
    have hy_eq : (f ^ (-((N m + d : ℕ) : ℤ))) y =
        (f ^ (-(d : ℤ))) ((f ^ (-(N m : ℤ))) y) := by
      have hexp : -((N m + d : ℕ) : ℤ) = -(d : ℤ) + -(N m : ℤ) := by push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply]
    have hzm1_eq : (f ^ (-((N m + d : ℕ) : ℤ))) zm1 = (f ^ (-(d : ℤ))) v := by
      rw [← hzm1_v]
      have hexp : -((N m + d : ℕ) : ℤ) = -(d : ℤ) + -(N m : ℤ) := by push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply]
    rw [hy_eq, hzm1_eq]
    exact hv_mem.2.2 d
  have hfwd_lt_Nm : ∀ j : ℕ, j < N m →
      dist ((f ^ (j : ℤ)) zm) ((f ^ (j : ℤ)) zm1) ≤ η' m + η (m + 1) := by
    intro j hjN
    let d : ℕ := N m - j
    have hd : j + d = N m := Nat.add_sub_of_le hjN.le
    have h1 : dist ((f ^ (j : ℤ)) zm) ((f ^ (j : ℤ)) w) ≤ η' m := by
      have hzm_eq : (f ^ (j : ℤ)) zm = (f ^ (-(d : ℤ))) ((f ^ (N m : ℤ)) zm) := by
        have hexp : (j : ℤ) = -(d : ℤ) + (N m : ℤ) := by omega
        rw [hexp, homeomorph_zpow_add_apply]
      have hw_eq : (f ^ (j : ℤ)) w = (f ^ (-(d : ℤ))) u := by
        rw [← hwu]
        have hexp : (j : ℤ) = -(d : ℤ) + (N m : ℤ) := by omega
        rw [hexp, homeomorph_zpow_add_apply]
      rw [hzm_eq, hw_eq]
      exact hu_mem.2.2 d
    have h2 : dist ((f ^ (j : ℤ)) w) ((f ^ (j : ℤ)) zm1) ≤ η (m + 1) := by
      have hw_eq : (f ^ (j : ℤ)) w = (f ^ ((j + N m : ℕ) : ℤ)) ((f ^ (-(N m : ℤ))) w) := by
        have hexp : (j : ℤ) = ((j + N m : ℕ) : ℤ) + -(N m : ℤ) := by push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply]
      have hzm1_eq : (f ^ (j : ℤ)) zm1 = (f ^ ((j + N m : ℕ) : ℤ)) v := by
        rw [← hzm1_v]
        have hexp : (j : ℤ) = ((j + N m : ℕ) : ℤ) + -(N m : ℤ) := by push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply]
      rw [hw_eq, hzm1_eq]
      exact hv_mem.1.2 (j + N m)
    have htri := dist_triangle ((f ^ (j : ℤ)) zm) ((f ^ (j : ℤ)) w) ((f ^ (j : ℤ)) zm1)
    linarith
  have hbwd_lt_Nm : ∀ j : ℕ, j < N m →
      dist ((f ^ (-(j : ℤ))) zm) ((f ^ (-(j : ℤ))) zm1) ≤ η' m + η (m + 1) := by
    intro j hjN
    let d : ℕ := N m - j
    have hd : j + d = N m := Nat.add_sub_of_le hjN.le
    have h1 : dist ((f ^ (-(j : ℤ))) zm) ((f ^ (-(j : ℤ))) w) ≤ η' m := by
      have hzm_eq : (f ^ (-(j : ℤ))) zm = (f ^ (-((j + N m : ℕ) : ℤ)))
          ((f ^ (N m : ℤ)) zm) := by
        have hexp : -(j : ℤ) = -((j + N m : ℕ) : ℤ) + (N m : ℤ) := by
          push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply]
      have hw_eq : (f ^ (-(j : ℤ))) w = (f ^ (-((j + N m : ℕ) : ℤ))) u := by
        rw [← hwu]
        have hexp : -(j : ℤ) = -((j + N m : ℕ) : ℤ) + (N m : ℤ) := by
          push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply]
      rw [hzm_eq, hw_eq]
      exact hu_mem.2.2 (j + N m)
    have h2 : dist ((f ^ (-(j : ℤ))) w) ((f ^ (-(j : ℤ))) zm1) ≤ η (m + 1) := by
      have hw_eq : (f ^ (-(j : ℤ))) w = (f ^ ((d : ℕ) : ℤ)) ((f ^ (-(N m : ℤ))) w) := by
        have hexp : -(j : ℤ) = (d : ℤ) + -(N m : ℤ) := by omega
        rw [hexp, homeomorph_zpow_add_apply]
      have hzm1_eq : (f ^ (-(j : ℤ))) zm1 = (f ^ ((d : ℕ) : ℤ)) v := by
        rw [← hzm1_v]
        have hexp : -(j : ℤ) = (d : ℤ) + -(N m : ℤ) := by omega
        rw [hexp, homeomorph_zpow_add_apply]
      rw [hw_eq, hzm1_eq]
      exact hv_mem.1.2 d
    have htri := dist_triangle ((f ^ (-(j : ℤ))) zm) ((f ^ (-(j : ℤ))) w) ((f ^ (-(j : ℤ))) zm1)
    linarith
  refine ⟨zm1, ⟨fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
    fun j hj ↦ (hfwd_ge_Nm j hj).trans h2eta_one,
    fun j hj ↦ (hbwd_ge_Nm j hj).trans (hη_le_one.trans h1_le_half),
    fun j hj ↦ (hfwd_lt_Nm j hj).trans h2eta_one,
    fun j hj ↦ (hbwd_lt_Nm j hj).trans h2eta_one⟩
  · by_cases hjN : N m ≤ j
    · have h1 := (hfwd_ge_Nm j hjN).trans h2eta_eps
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hdiv : ε / (2 : ℝ) ^ (m + 1) ≤ ε := div_le_self hε.le hpow
      have hhalf : ε / (2 : ℝ) ^ (m + 1) = 2 * (ε / (2 : ℝ) ^ (m + 2)) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
        ring
      rw [show m + 1 + 1 = m + 2 by omega]
      linarith
    · push Not at hjN
      have h1 : dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) zm) ≤ ε - ε / (2 : ℝ) ^ (m + 1) := hzm_s j
      have h2 := (hfwd_lt_Nm j hjN).trans h2eta_eps
      have htri := dist_triangle ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) zm) ((f ^ (j : ℤ)) zm1)
      have halg : ε - ε / (2 : ℝ) ^ (m + 1) + ε / (2 : ℝ) ^ (m + 2) =
          ε - ε / (2 : ℝ) ^ (m + 1 + 1) := by
        rw [show m + 1 + 1 = m + 2 by omega, show m + 2 = (m + 1) + 1 by omega, pow_succ]
        ring
      linarith
  · by_cases hjN : N m ≤ j
    · have h1 := (hbwd_ge_Nm j hjN).trans hη_le_eps
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hdiv : ε / (2 : ℝ) ^ (m + 1) ≤ ε := div_le_self hε.le hpow
      have hquarter : ε / (2 : ℝ) ^ (m + 4) ≤ ε / (2 : ℝ) ^ (m + 2) :=
        div_le_div_of_nonneg_left hε.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hhalf : ε / (2 : ℝ) ^ (m + 1) = 2 * (ε / (2 : ℝ) ^ (m + 2)) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
        ring
      rw [show m + 1 + 1 = m + 2 by omega]
      linarith
    · push Not at hjN
      have h1 : dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) zm) ≤
          ε - ε / (2 : ℝ) ^ (m + 1) := hzm_u j
      have h2 := (hbwd_lt_Nm j hjN).trans h2eta_eps
      have htri := dist_triangle ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) zm)
        ((f ^ (-(j : ℤ))) zm1)
      have halg : ε - ε / (2 : ℝ) ^ (m + 1) + ε / (2 : ℝ) ^ (m + 2) =
          ε - ε / (2 : ℝ) ^ (m + 1 + 1) := by
        rw [show m + 1 + 1 = m + 2 by omega, show m + 2 = (m + 1) + 1 by omega, pow_succ]
        ring
      linarith
  · have hj_succ : N m + max (L' m) (L₁ m) ≤ j := hj
    have hj_ge1 : N m + L' m ≤ j :=
      (Nat.add_le_add_left (le_max_left _ _) (N m)).trans hj_succ
    obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le hj_ge1
    have h1 : dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) w) ≤ r (m + 1) / 2 := by
      have hx_eq : (f ^ (j : ℤ)) x =
          (f ^ (d₁ : ℤ)) ((f ^ (L' m : ℤ)) ((f ^ (N m : ℤ)) x)) := by
        have hexp : (j : ℤ) = (d₁ : ℤ) + ((L' m : ℤ) + (N m : ℤ)) := by omega
        rw [hexp, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
      have hw_eq : (f ^ (j : ℤ)) w = (f ^ (d₁ : ℤ)) ((f ^ (L' m : ℤ)) u) := by
        rw [← hwu]
        have hexp : (j : ℤ) = (d₁ : ℤ) + ((L' m : ℤ) + (N m : ℤ)) := by omega
        rw [hexp, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
      rw [hx_eq, hw_eq]
      exact hu_s.2 d₁
    have hj_ge2 : N m + L₁ m ≤ j :=
      (Nat.add_le_add_left (le_max_right _ _) (N m)).trans hj_succ
    obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le hj_ge2
    have h2 : dist ((f ^ (j : ℤ)) w) ((f ^ (j : ℤ)) zm1) ≤ r (m + 1) / 2 := by
      have hw_eq : (f ^ (j : ℤ)) w =
          (f ^ ((d₂ + 2 * N m : ℕ) : ℤ))
            ((f ^ (L₁ m : ℤ)) ((f ^ (-(N m : ℤ))) w)) := by
        have hexp : (j : ℤ) = ((d₂ + 2 * N m : ℕ) : ℤ) + ((L₁ m : ℤ) + -(N m : ℤ)) := by
          push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
      have hzm1_eq : (f ^ (j : ℤ)) zm1 =
          (f ^ ((d₂ + 2 * N m : ℕ) : ℤ)) ((f ^ (L₁ m : ℤ)) v) := by
        rw [← hzm1_v]
        have hexp : (j : ℤ) = ((d₂ + 2 * N m : ℕ) : ℤ) + ((L₁ m : ℤ) + -(N m : ℤ)) := by
          push_cast; omega
        rw [hexp, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
      rw [hw_eq, hzm1_eq]
      exact hv_s.2 (d₂ + 2 * N m)
    have htri := dist_triangle ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) w) ((f ^ (j : ℤ)) zm1)
    linarith
  · have hj_succ : N m + max (L' m) (L₁ m) ≤ j := hj
    have hj_ge : N m + L₁ m ≤ j :=
      (Nat.add_le_add_left (le_max_right _ _) (N m)).trans hj_succ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj_ge
    have hy_eq : (f ^ (-((N m + L₁ m + d : ℕ) : ℤ))) y =
        (f ^ (-(d : ℤ))) ((f ^ (-(L₁ m : ℤ))) ((f ^ (-(N m : ℤ))) y)) := by
      have hexp : -((N m + L₁ m + d : ℕ) : ℤ) = -(d : ℤ) + (-(L₁ m : ℤ) + -(N m : ℤ)) := by
        push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
    have hzm1_eq : (f ^ (-((N m + L₁ m + d : ℕ) : ℤ))) zm1 =
        (f ^ (-(d : ℤ))) ((f ^ (-(L₁ m : ℤ))) v) := by
      rw [← hzm1_v]
      have hexp : -((N m + L₁ m + d : ℕ) : ℤ) = -(d : ℤ) + (-(L₁ m : ℤ) + -(N m : ℤ)) := by
        push_cast; omega
      rw [hexp, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
    rw [hy_eq, hzm1_eq]
    exact (hv_u.2 d).trans (half_le_self (hr_pos (m + 1)).le)

private lemma exists_uniformAsympLPSJet_of_nested_scales {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} {ε : ℝ} (hε : 0 < ε)
    {η δ η' δ' r : ℕ → ℝ} {L₀ L' L₁ : ℕ → ℕ}
    (hη_eq : ∀ m : ℕ, η m = min ε 1 / (2 : ℝ) ^ (m + 3))
    (hδ_pos : ∀ m : ℕ, 0 < δ m)
    (hη'_le : ∀ m : ℕ, η' m ≤ η (m + 1) ∧ η' m ≤ δ (m + 1) / 4)
    (hδ'_pos : ∀ m : ℕ, 0 < δ' m)
    (hr_pos : ∀ m : ℕ, 0 < r m)
    (hr_le : ∀ m : ℕ, r m ≤ 1 / (2 : ℝ) ^ (m + 3) ∧ r m ≤ δ' m / 2 ∧ r m ≤ δ (m + 1) / 4)
    (hL₀_one : 1 ≤ L₀ 0)
    (hL'_one : ∀ m : ℕ, 1 ≤ L' m)
    (hL₀_prop : ∀ (m : ℕ) (a b : X), dist a b < δ m →
      ∃ z ∈ asympLocalStableSet f (η m) a ∩ asympLocalUnstableSet f (η m) b,
        (f ^ (L₀ m : ℤ)) z ∈ asympLocalStableSet f (r m) ((f ^ (L₀ m : ℤ)) a) ∧
          (f ^ (-(L₀ m : ℤ))) z ∈ asympLocalUnstableSet f (r m) ((f ^ (-(L₀ m : ℤ))) b))
    (hL'_prop : ∀ (m : ℕ) (a b : X), dist a b < δ' m →
      ∃ z ∈ asympLocalStableSet f (η' m) a ∩ asympLocalUnstableSet f (η' m) b,
        (f ^ (L' m : ℤ)) z ∈ asympLocalStableSet f (r (m + 1) / 2) ((f ^ (L' m : ℤ)) a) ∧
          (f ^ (-(L' m : ℤ))) z ∈ asympLocalUnstableSet f (r (m + 1) / 2) ((f ^ (-(L' m : ℤ))) b))
    (hL₁_prop : ∀ (m : ℕ) (a b : X), dist a b < δ (m + 1) →
      ∃ z ∈ asympLocalStableSet f (η (m + 1)) a ∩ asympLocalUnstableSet f (η (m + 1)) b,
        (f ^ (L₁ m : ℤ)) z ∈ asympLocalStableSet f (r (m + 1) / 2) ((f ^ (L₁ m : ℤ)) a) ∧
          (f ^ (-(L₁ m : ℤ))) z ∈ asympLocalUnstableSet f (r (m + 1) / 2) ((f ^ (-(L₁ m : ℤ))) b)) :
    ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ∀ x y : X, dist x y < δ 0 → (uniformAsympLPSJet f ε k x y).Nonempty := by
  let N := nestedUniformScale L₀ L' L₁
  let k : ℝ → ℕ := fun s ↦ N ⌈1 / s⌉₊
  refine ⟨k, ?_, fun x y hxy ↦ ?_⟩
  · rw [tendsto_atTop]
    intro B
    have hpos : (0 : ℝ) < 1 / ((B + 1 : ℕ) : ℝ) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    have hceil : B ≤ ⌈1 / s⌉₊ := by
      have hle := Nat.le_ceil (1 / s)
      have hdiv : ((B + 1 : ℕ) : ℝ) < 1 / s := by
        rw [lt_div_iff₀ hs.1]
        have hr_lt := hs.2
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((B + 1 : ℕ) : ℝ))] at hr_lt
        linarith
      have hlt : ((B : ℕ) : ℝ) < (⌈1 / s⌉₊ : ℝ) := by
        have hsub : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := by push_cast; ring
        linarith
      exact (Nat.cast_lt.mp hlt).le
    exact hceil.trans ((Nat.le_succ _).trans (nestedUniformScale_ge hL₀_one hL'_one ⌈1 / s⌉₊))
  · have hbase : ∃ z₀ : X, nestedScaleInvariant f ε r N x y 0 z₀ := by
      obtain ⟨z₀, hz₀_mem, hz₀_s, hz₀_u⟩ := hL₀_prop 0 x y hxy
      refine ⟨z₀, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have h1 := hz₀_mem.1.2 j
        have h2 : η 0 ≤ ε - ε / (2 : ℝ) ^ (0 + 1) := by
          rw [hη_eq 0]
          have hm : min ε 1 ≤ ε := min_le_left ε 1
          norm_num
          linarith
        exact h1.trans h2
      · have h1 := hz₀_mem.2.2 j
        have h2 : η 0 ≤ ε - ε / (2 : ℝ) ^ (0 + 1) := by
          rw [hη_eq 0]
          have hm : min ε 1 ≤ ε := min_le_left ε 1
          norm_num
          linarith
        exact h1.trans h2
      · change L₀ 0 ≤ j at hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        have hshift : ∀ p : X, (f ^ ((L₀ 0 + d : ℕ) : ℤ)) p =
            (f ^ (d : ℤ)) ((f ^ (L₀ 0 : ℤ)) p) := fun p ↦ by
          have hexp : ((L₀ 0 + d : ℕ) : ℤ) = (d : ℤ) + (L₀ 0 : ℤ) := by push_cast; omega
          rw [hexp, homeomorph_zpow_add_apply]
        rw [hshift x, hshift z₀]
        exact hz₀_s.2 d
      · change L₀ 0 ≤ j at hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        have hshift : ∀ p : X, (f ^ (-((L₀ 0 + d : ℕ) : ℤ))) p =
            (f ^ (-(d : ℤ))) ((f ^ (-(L₀ 0 : ℤ))) p) := fun p ↦ by
          have hexp : -((L₀ 0 + d : ℕ) : ℤ) = -(d : ℤ) + -(L₀ 0 : ℤ) := by push_cast; omega
          rw [hexp, homeomorph_zpow_add_apply]
        rw [hshift y, hshift z₀]
        exact hz₀_u.2 d
    have hstep := fun (m : ℕ) (p : {w : X // nestedScaleInvariant f ε r N x y m w}) ↦
      nestedScaleInvariant_step hε hη_eq hδ_pos hη'_le hδ'_pos hr_pos hr_le
        hL'_prop hL₁_prop p.2
    choose next hnext_inv hnext_ge_s hnext_ge_u hnext_lt_s hnext_lt_u using hstep
    obtain ⟨z₀, hz₀⟩ := hbase
    let seq : ∀ m : ℕ, {w : X // nestedScaleInvariant f ε r N x y m w} :=
      Nat.rec ⟨z₀, hz₀⟩ fun m p ↦ ⟨next m p, hnext_inv m p⟩
    let z : ℕ → X := fun m ↦ (seq m).1
    have hseq_tail : ∀ (m l j : ℕ), m ≤ l → N m ≤ j →
        dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (z l)) ≤ 1 / (2 : ℝ) ^ (m + 1) ∧
        dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (z l)) ≤ 1 / (2 : ℝ) ^ (m + 1) := by
      intro m l j hml hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hml
      clear hml
      have htele :
          dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (z (m + d))) ≤
            1 / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + d + 2) ∧
          dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (z (m + d))) ≤
            1 / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + d + 2) := by
        induction d with
        | zero =>
          simp only [Nat.add_zero]
          have h1 : dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (z m)) ≤ 1 / (2 : ℝ) ^ (m + 3) :=
            ((seq m).2.2.2.1 j hj).trans (hr_le m).1
          have h2 : dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (z m)) ≤ 1 / (2 : ℝ) ^ (m + 3) :=
            ((seq m).2.2.2.2 j hj).trans (hr_le m).1
          have h3 : (1 : ℝ) / (2 : ℝ) ^ (m + 3) ≤ 1 / (2 : ℝ) ^ (m + 2) :=
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have halg : (1 : ℝ) / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + 2) =
              1 / (2 : ℝ) ^ (m + 2) := by
            rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
            ring
          exact ⟨by linarith, by linarith⟩
        | succ d ih =>
          have hsub_step :
              1 / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + d + 2) + 1 / (2 : ℝ) ^ (m + d + 3) =
                1 / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + (d + 1) + 2) := by
            rw [show m + (d + 1) + 2 = m + d + 3 by omega,
              show m + d + 3 = (m + d + 2) + 1 by omega, pow_succ]
            ring
          refine ⟨?_, ?_⟩
          · by_cases hj_md : N (m + d) ≤ j
            · have h1 := hnext_ge_s (m + d) (seq (m + d)) j hj_md
              have hrem : 0 ≤ 1 / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + d + 2) := by
                have hle : 1 / (2 : ℝ) ^ (m + d + 2) ≤ 1 / (2 : ℝ) ^ (m + 1) :=
                  one_div_le_one_div_of_le (by positivity)
                    (pow_le_pow_right₀ (by norm_num) (by omega))
                linarith
              change dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (next (m + d) (seq (m + d)))) ≤ _
              linarith
            · push Not at hj_md
              have h1 := ih.1
              have h2 := hnext_lt_s (m + d) (seq (m + d)) j hj_md
              have htri := dist_triangle ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (z (m + d)))
                ((f ^ (j : ℤ)) (next (m + d) (seq (m + d))))
              change dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (next (m + d) (seq (m + d)))) ≤ _
              linarith
          · by_cases hj_md : N (m + d) ≤ j
            · have h1 := hnext_ge_u (m + d) (seq (m + d)) j hj_md
              have hrem : 0 ≤ 1 / (2 : ℝ) ^ (m + 1) - 1 / (2 : ℝ) ^ (m + d + 2) := by
                have hle : 1 / (2 : ℝ) ^ (m + d + 2) ≤ 1 / (2 : ℝ) ^ (m + 1) :=
                  one_div_le_one_div_of_le (by positivity)
                    (pow_le_pow_right₀ (by norm_num) (by omega))
                linarith
              change dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (next (m + d) (seq (m + d)))) ≤ _
              linarith
            · push Not at hj_md
              have h1 := ih.2
              have h2 := hnext_lt_u (m + d) (seq (m + d)) j hj_md
              have htri := dist_triangle ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (z (m + d)))
                ((f ^ (-(j : ℤ))) (next (m + d) (seq (m + d))))
              change dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (next (m + d) (seq (m + d)))) ≤ _
              linarith
      have hpos_rem : 0 ≤ 1 / (2 : ℝ) ^ (m + d + 2) := by positivity
      exact ⟨by linarith [htele.1], by linarith [htele.2]⟩
    obtain ⟨z_lim, -, φ, hφ_mono, hz_tendsto⟩ :=
      isCompact_univ.tendsto_subseq (fun m : ℕ ↦ Set.mem_univ (z m))
    have hz_loc_s : z_lim ∈ localStableSet f ε x := by
      intro j
      have hcont : Continuous (fun w : X ↦ dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) w)) :=
        continuous_const.dist (f ^ (j : ℤ)).continuous
      have hlim : Tendsto (fun l : ℕ ↦ dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (z (φ l)))) atTop
          (nhds (dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) z_lim))) :=
        (hcont.tendsto z_lim).comp hz_tendsto
      refine le_of_tendsto hlim (Eventually.of_forall fun l ↦ ?_)
      have h1 := (seq (φ l)).2.1 j
      have h2 : 0 ≤ ε / (2 : ℝ) ^ (φ l + 1) := by positivity
      linarith
    have hz_loc_u : z_lim ∈ localUnstableSet f ε y := by
      intro j
      have hcont : Continuous (fun w : X ↦ dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) w)) :=
        continuous_const.dist (f ^ (-(j : ℤ))).continuous
      have hlim : Tendsto (fun l : ℕ ↦ dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (z (φ l))))
          atTop (nhds (dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) z_lim))) :=
        (hcont.tendsto z_lim).comp hz_tendsto
      refine le_of_tendsto hlim (Eventually.of_forall fun l ↦ ?_)
      have h1 := (seq (φ l)).2.2.1 j
      have h2 : 0 ≤ ε / (2 : ℝ) ^ (φ l + 1) := by positivity
      linarith
    have hz_tail_s : ∀ (m j : ℕ), N m ≤ j →
        dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) z_lim) ≤ 1 / (2 : ℝ) ^ (m + 1) := by
      intro m j hj
      have hcont : Continuous (fun w : X ↦ dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) w)) :=
        continuous_const.dist (f ^ (j : ℤ)).continuous
      have hlim : Tendsto (fun l : ℕ ↦ dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) (z (φ l)))) atTop
          (nhds (dist ((f ^ (j : ℤ)) x) ((f ^ (j : ℤ)) z_lim))) :=
        (hcont.tendsto z_lim).comp hz_tendsto
      exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun l hl ↦
        (hseq_tail m (φ l) j (hl.trans (hφ_mono.id_le l)) hj).1⟩)
    have hz_tail_u : ∀ (m j : ℕ), N m ≤ j →
        dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) z_lim) ≤ 1 / (2 : ℝ) ^ (m + 1) := by
      intro m j hj
      have hcont : Continuous (fun w : X ↦ dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) w)) :=
        continuous_const.dist (f ^ (-(j : ℤ))).continuous
      have hlim : Tendsto (fun l : ℕ ↦ dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) (z (φ l))))
          atTop (nhds (dist ((f ^ (-(j : ℤ))) y) ((f ^ (-(j : ℤ))) z_lim))) :=
        (hcont.tendsto z_lim).comp hz_tendsto
      exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun l hl ↦
        (hseq_tail m (φ l) j (hl.trans (hφ_mono.id_le l)) hj).2⟩)
    have hpow_le : ∀ s : ℝ, 0 < s → 1 / (2 : ℝ) ^ (⌈1 / s⌉₊ + 1) ≤ s := by
      intro s hs
      have hceil : 1 / s ≤ (⌈1 / s⌉₊ : ℝ) := Nat.le_ceil (1 / s)
      have hnat_pow : (⌈1 / s⌉₊ : ℝ) < (2 : ℝ) ^ (⌈1 / s⌉₊ + 1) := by
        have hlt : ⌈1 / s⌉₊ < 2 ^ (⌈1 / s⌉₊ + 1) :=
          (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
        exact_mod_cast hlt
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (⌈1 / s⌉₊ + 1))]
      rw [div_le_iff₀ hs] at hceil
      nlinarith
    have hz_stab : z_lim ∈ stableSet f x := by
      rw [mem_stableSet_iff, Metric.tendsto_nhds]
      intro s hs
      refine eventually_atTop.mpr ⟨N ⌈1 / (s / 2)⌉₊, fun j hj ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact (hz_tail_s ⌈1 / (s / 2)⌉₊ j hj).trans_lt
        ((hpow_le (s / 2) (half_pos hs)).trans_lt (half_lt_self hs))
    have hz_unstab : z_lim ∈ unstableSet f y := by
      rw [mem_unstableSet_iff, Metric.tendsto_nhds]
      intro s hs
      refine eventually_atTop.mpr ⟨N ⌈1 / (s / 2)⌉₊, fun j hj ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact (hz_tail_u ⌈1 / (s / 2)⌉₊ j hj).trans_lt
        ((hpow_le (s / 2) (half_pos hs)).trans_lt (half_lt_self hs))
    refine ⟨z_lim, ⟨⟨hz_stab, hz_loc_s⟩, ⟨hz_unstab, hz_loc_u⟩⟩, fun s hs ↦ ⟨⟨?_, fun d ↦ ?_⟩,
      ⟨?_, fun d ↦ ?_⟩⟩⟩
    · exact (zpow_mem_stableSet_zpow_iff (k s : ℤ)).mpr hz_stab
    · have hshift : ∀ p : X, (f ^ (d : ℤ)) ((f ^ (k s : ℤ)) p) =
          (f ^ ((k s + d : ℕ) : ℤ)) p := fun p ↦ by
        have hexp : (d : ℤ) + (k s : ℤ) = ((k s + d : ℕ) : ℤ) := by push_cast; omega
        rw [← hexp, homeomorph_zpow_add_apply]
      rw [hshift x, hshift z_lim]
      exact (hz_tail_s ⌈1 / s⌉₊ (k s + d) (Nat.le_add_right _ _)).trans (hpow_le s hs)
    · exact (zpow_mem_unstableSet_zpow_iff (-(k s : ℤ))).mpr hz_unstab
    · have hshift : ∀ p : X, (f ^ (-(d : ℤ))) ((f ^ (-(k s : ℤ))) p) =
          (f ^ (-((k s + d : ℕ) : ℤ))) p := fun p ↦ by
        have hexp : -(d : ℤ) + -(k s : ℤ) = -((k s + d : ℕ) : ℤ) := by push_cast; omega
        rw [← hexp, homeomorph_zpow_add_apply]
      rw [hshift y, hshift z_lim]
      exact (hz_tail_u ⌈1 / s⌉₊ (k s + d) (Nat.le_add_right _ _)).trans (hpow_le s hs)

/-- Nonemptiness of the uniform asymptotic local-product-structure jet: for
every $\varepsilon > 0$ there exist $\delta > 0$ and a family
$\underline{k} = (k_r)_{r > 0} \subset \mathbb{N}$ with $k_r \to +\infty$ as $r \to 0^+$
such that $\Gamma_{\varepsilon, \underline{k}}(x, y) \neq \emptyset$ whenever
$\mathrm{dist}(x, y) < \delta$. -/
theorem hasLShadowing_exists_uniformAsympLPSJet_nonempty {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hf : HasLShadowing f) :
    ∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ∀ x y : X, dist x y < δ → (uniformAsympLPSJet f ε k x y).Nonempty := by
  intro ε hε
  let η : ℕ → ℝ := fun m ↦ min ε 1 / (2 : ℝ) ^ (m + 3)
  have hη_pos : ∀ m : ℕ, 0 < η m := fun m ↦ by
    dsimp only [η]
    have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
    positivity
  choose δ hδ_pos hK_raw using fun m : ℕ ↦ hasLShadowing_uniformAsympLPS hf (η m) (hη_pos m)
  let η' : ℕ → ℝ := fun m ↦ min (η (m + 1)) (δ (m + 1) / 4)
  have hη'_pos : ∀ m : ℕ, 0 < η' m := fun m ↦
    lt_min (hη_pos (m + 1)) (div_pos (hδ_pos (m + 1)) (by norm_num))
  choose δ' hδ'_pos hK'_raw using fun m : ℕ ↦ hasLShadowing_uniformAsympLPS hf (η' m) (hη'_pos m)
  let r : ℕ → ℝ := fun m ↦ min (1 / (2 : ℝ) ^ (m + 3)) (min (δ' m / 2) (δ (m + 1) / 4))
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦
    lt_min (by positivity) (lt_min (half_pos (hδ'_pos m)) (div_pos (hδ_pos (m + 1)) (by norm_num)))
  choose L₀ hL₀_one hL₀_prop using fun m : ℕ ↦ hK_raw m (r m) (hr_pos m)
  choose L' hL'_one hL'_prop using fun m : ℕ ↦ hK'_raw m (r (m + 1) / 2) (half_pos (hr_pos (m + 1)))
  choose L₁ _ hL₁_prop using
    fun m : ℕ ↦ hK_raw (m + 1) (r (m + 1) / 2) (half_pos (hr_pos (m + 1)))
  obtain ⟨k, hk_tendsto, hk_ne⟩ := exists_uniformAsympLPSJet_of_nested_scales hε
    (fun _ ↦ rfl) hδ_pos (fun m ↦ ⟨min_le_left _ _, min_le_right _ _⟩) hδ'_pos hr_pos
    (fun m ↦ ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩)
    (hL₀_one 0) hL'_one hL₀_prop hL'_prop hL₁_prop
  exact ⟨δ 0, hδ_pos 0, k, hk_tendsto, hk_ne⟩

end UniformAsympLPS

/-! ### 2. Equivalence of L-shadowing on the hyperspace of nonempty compact sets (Theorem A) -/

section HyperspaceLShadowing

private lemma hasLShadowing_of_nonemptyCompactsMap {X : Type*} [MetricSpace X]
    {f : X ≃ₜ X} (h2f : HasLShadowing f.nonemptyCompactsMap) : HasLShadowing f := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad⟩ := h2f ε hε
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  let Ξ : ℤ → NonemptyCompacts X := fun i ↦ {x i}
  have hdist_eq : ∀ i : ℤ,
      dist (f.nonemptyCompactsMap (Ξ i)) (Ξ (i + 1)) = dist (f (x i)) (x (i + 1)) := by
    intro i
    dsimp only [Ξ]
    rw [Homeomorph.nonemptyCompactsMap_singleton, NonemptyCompacts.dist_eq,
      NonemptyCompacts.coe_singleton, NonemptyCompacts.coe_singleton,
      Metric.hausdorffDist_singleton]
  have hΞ : IsTwoSidedLimitPseudoOrbit f.nonemptyCompactsMap δ Ξ := by
    refine ⟨hδ_pos, fun i ↦ ?_, ?_⟩
    · rw [hdist_eq i]
      exact hx.2.1 i
    · have hfun : (fun i : ℤ ↦ dist (f.nonemptyCompactsMap (Ξ i)) (Ξ (i + 1))) =
          fun i : ℤ ↦ dist (f (x i)) (x (i + 1)) := funext hdist_eq
      rw [hfun]
      exact hx.2.2
  obtain ⟨A, -, hA_le, hA_lim⟩ := hshad Ξ hΞ
  obtain ⟨y, hyA⟩ := A.nonempty
  have hy_bound : ∀ (i : ℤ) (r : ℝ), dist ((f.nonemptyCompactsMap ^ i) A) (Ξ i) < r →
      dist ((f ^ i) y) (x i) < r := by
    intro i r hr
    have hyi_mem : (f ^ i) y ∈ (((f.nonemptyCompactsMap ^ i) A : NonemptyCompacts X) : Set X) := by
      rw [coe_nonemptyCompactsMap_zpow]
      exact Set.mem_image_of_mem _ hyA
    obtain ⟨u, hu_mem, hdist⟩ := exists_dist_lt_of_dist_lt_nonemptyCompacts hyi_mem hr
    have hu_eq : u = x i := by simpa [Ξ] using hu_mem
    rwa [hu_eq] at hdist
  refine ⟨y, hε, fun i ↦ ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun s hs ↦ ?_
    exact (hy_bound i (ε + s) ((hA_le i).trans_lt (lt_add_of_pos_right ε hs))).le
  · rw [Metric.tendsto_nhds]
    intro r hr
    refine (Metric.tendsto_nhds.mp hA_lim r hr).mono fun i hi ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hi ⊢
    exact hy_bound i r hi

private lemma exists_near_mem_of_dist_nonemptyCompacts_le {X : Type*} [MetricSpace X]
    {A B : NonemptyCompacts X} {δ : ℝ} (hAB : dist A B ≤ δ)
    {a : X} (ha : a ∈ (A : Set X)) :
    ∃ b ∈ (B : Set X), dist a b ≤ δ := by
  have hex : ∀ m : ℕ, ∃ b ∈ (B : Set X), dist a b < δ + 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m
    have hlt : dist A B < δ + 1 / ((m + 1 : ℕ) : ℝ) :=
      hAB.trans_lt (lt_add_of_pos_right δ (by positivity))
    exact exists_dist_lt_of_dist_lt_nonemptyCompacts ha hlt
  choose b hbB hb_dist using hex
  obtain ⟨b_lim, hb_limB, φ, hφ_mono, hb_tendsto⟩ := B.isCompact.tendsto_subseq hbB
  refine ⟨b_lim, hb_limB, ?_⟩
  have hcont : Continuous (fun p : X ↦ dist a p) := continuous_const.dist continuous_id
  have hlim : Tendsto (fun j : ℕ ↦ dist a (b (φ j))) atTop (nhds (dist a b_lim)) :=
    (hcont.tendsto b_lim).comp hb_tendsto
  refine le_of_forall_pos_le_add fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
  have hev : ∀ᶠ j : ℕ in atTop, dist a (b (φ j)) ≤ δ + s := by
    refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
    have hj_le : N ≤ φ j := hj.trans (hφ_mono.id_le j)
    have hinv : 1 / ((φ j + 1 : ℕ) : ℝ) < s := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((φ j + 1 : ℕ) : ℝ))]
      rw [div_lt_iff₀ hs] at hN
      have hcast : (N : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.mpr hj_le
      have hcast1 : ((φ j + 1 : ℕ) : ℝ) = (φ j : ℝ) + 1 := by push_cast; ring
      nlinarith
    linarith [hb_dist (φ j)]
  exact le_of_tendsto hlim hev

private lemma hasAsympLocalProductStructure_nonemptyCompactsMap_of_hasLShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} (hf : HasLShadowing f) :
    HasAsympLocalProductStructure f.nonemptyCompactsMap := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, k, _, hk_ne⟩ := hasLShadowing_exists_uniformAsympLPSJet_nonempty hf ε hε
  let δ : ℝ := min (δ₀ / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hε)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  refine ⟨δ, hδ_pos, fun A B hAB ↦ ?_⟩
  let Ψ : Set (X × X) := {p : X × X | p.1 ∈ (A : Set X) ∧ p.2 ∈ (B : Set X) ∧ dist p.1 p.2 ≤ δ}
  have hΨ_closed : IsClosed Ψ := by
    have heq : Ψ = ((A : Set X) ×ˢ (B : Set X)) ∩ {p : X × X | dist p.1 p.2 ≤ δ} := by
      ext p
      simp only [Ψ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, and_assoc]
    rw [heq]
    exact (A.isCompact.isClosed.prod B.isCompact.isClosed).inter
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)
  have hΨ_compact : IsCompact Ψ :=
    isCompact_univ.of_isClosed_subset hΨ_closed (Set.subset_univ _)
  let C_set : Set X := ⋃ p ∈ Ψ, uniformAsympLPSJet f ε k p.1 p.2
  have hC_ne : C_set.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := A.nonempty
    obtain ⟨b₀, hb₀, hab₀⟩ := exists_near_mem_of_dist_nonemptyCompacts_le hAB ha₀
    have hp₀ : (a₀, b₀) ∈ Ψ := ⟨ha₀, hb₀, hab₀⟩
    obtain ⟨z₀, hz₀⟩ := hk_ne a₀ b₀ (hab₀.trans_lt hδ_lt_δ₀)
    exact ⟨z₀, Set.mem_iUnion₂.mpr ⟨(a₀, b₀), hp₀, hz₀⟩⟩
  have hC_closed : IsClosed C_set := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu_mem hu_lim
    choose p hp_mem hu_jet using fun i : ℕ ↦ Set.mem_iUnion₂.mp (hu_mem i)
    obtain ⟨p_lim, hp_lim_mem, φ, hφ_mono, hp_tendsto⟩ := hΨ_compact.tendsto_subseq hp_mem
    have hx_tendsto : Tendsto (fun j : ℕ ↦ (p (φ j)).1) atTop (nhds p_lim.1) :=
      continuous_fst.continuousAt.tendsto.comp hp_tendsto
    have hy_tendsto : Tendsto (fun j : ℕ ↦ (p (φ j)).2) atTop (nhds p_lim.2) :=
      continuous_snd.continuousAt.tendsto.comp hp_tendsto
    have huφ_lim : Tendsto (fun j : ℕ ↦ u (φ j)) atTop (nhds z) := hu_lim.comp hφ_mono.tendsto_atTop
    have hz_loc_s : z ∈ localStableSet f ε p_lim.1 := by
      intro n
      have hcont : Continuous (fun q : X × X ↦ dist ((f ^ (n : ℤ)) q.1) ((f ^ (n : ℤ)) q.2)) :=
        ((f ^ (n : ℤ)).continuous.comp continuous_fst).dist
          ((f ^ (n : ℤ)).continuous.comp continuous_snd)
      have hlim : Tendsto (fun j : ℕ ↦ dist ((f ^ (n : ℤ)) (p (φ j)).1) ((f ^ (n : ℤ)) (u (φ j))))
          atTop (nhds (dist ((f ^ (n : ℤ)) p_lim.1) ((f ^ (n : ℤ)) z))) :=
        (hcont.tendsto (p_lim.1, z)).comp (hx_tendsto.prodMk_nhds huφ_lim)
      exact le_of_tendsto hlim (Eventually.of_forall fun j ↦ (hu_jet (φ j)).1.1.2 n)
    have hz_loc_u : z ∈ localUnstableSet f ε p_lim.2 := by
      intro n
      have hcont : Continuous (fun q : X × X ↦
          dist ((f ^ (-(n : ℤ))) q.1) ((f ^ (-(n : ℤ))) q.2)) :=
        ((f ^ (-(n : ℤ))).continuous.comp continuous_fst).dist
          ((f ^ (-(n : ℤ))).continuous.comp continuous_snd)
      have hlim : Tendsto (fun j : ℕ ↦
          dist ((f ^ (-(n : ℤ))) (p (φ j)).2) ((f ^ (-(n : ℤ))) (u (φ j))))
          atTop (nhds (dist ((f ^ (-(n : ℤ))) p_lim.2) ((f ^ (-(n : ℤ))) z))) :=
        (hcont.tendsto (p_lim.2, z)).comp (hy_tendsto.prodMk_nhds huφ_lim)
      exact le_of_tendsto hlim (Eventually.of_forall fun j ↦ (hu_jet (φ j)).1.2.2 n)
    have hz_jet_loc_s : ∀ r > 0,
        (f ^ (k r : ℤ)) z ∈ localStableSet f r ((f ^ (k r : ℤ)) p_lim.1) := by
      intro r hr n
      have hcont : Continuous (fun q : X × X ↦
          dist ((f ^ (n : ℤ)) ((f ^ (k r : ℤ)) q.1)) ((f ^ (n : ℤ)) ((f ^ (k r : ℤ)) q.2))) :=
        ((f ^ (n : ℤ)).continuous.comp ((f ^ (k r : ℤ)).continuous.comp continuous_fst)).dist
          ((f ^ (n : ℤ)).continuous.comp ((f ^ (k r : ℤ)).continuous.comp continuous_snd))
      have hlim : Tendsto (fun j : ℕ ↦
          dist ((f ^ (n : ℤ)) ((f ^ (k r : ℤ)) (p (φ j)).1))
            ((f ^ (n : ℤ)) ((f ^ (k r : ℤ)) (u (φ j)))))
          atTop (nhds (dist ((f ^ (n : ℤ)) ((f ^ (k r : ℤ)) p_lim.1))
            ((f ^ (n : ℤ)) ((f ^ (k r : ℤ)) z)))) :=
        (hcont.tendsto (p_lim.1, z)).comp (hx_tendsto.prodMk_nhds huφ_lim)
      exact le_of_tendsto hlim (Eventually.of_forall fun j ↦ ((hu_jet (φ j)).2 r hr).1.2 n)
    have hz_jet_loc_u : ∀ r > 0,
        (f ^ (-(k r : ℤ))) z ∈ localUnstableSet f r ((f ^ (-(k r : ℤ))) p_lim.2) := by
      intro r hr n
      have hcont : Continuous (fun q : X × X ↦
          dist ((f ^ (-(n : ℤ))) ((f ^ (-(k r : ℤ))) q.1))
            ((f ^ (-(n : ℤ))) ((f ^ (-(k r : ℤ))) q.2))) :=
        ((f ^ (-(n : ℤ))).continuous.comp ((f ^ (-(k r : ℤ))).continuous.comp continuous_fst)).dist
          ((f ^ (-(n : ℤ))).continuous.comp ((f ^ (-(k r : ℤ))).continuous.comp continuous_snd))
      have hlim : Tendsto (fun j : ℕ ↦
          dist ((f ^ (-(n : ℤ))) ((f ^ (-(k r : ℤ))) (p (φ j)).2))
            ((f ^ (-(n : ℤ))) ((f ^ (-(k r : ℤ))) (u (φ j)))))
          atTop (nhds (dist ((f ^ (-(n : ℤ))) ((f ^ (-(k r : ℤ))) p_lim.2))
            ((f ^ (-(n : ℤ))) ((f ^ (-(k r : ℤ))) z)))) :=
        (hcont.tendsto (p_lim.2, z)).comp (hy_tendsto.prodMk_nhds huφ_lim)
      exact le_of_tendsto hlim (Eventually.of_forall fun j ↦ ((hu_jet (φ j)).2 r hr).2.2 n)
    have hz_stab : z ∈ stableSet f p_lim.1 := by
      rw [mem_stableSet_iff, Metric.tendsto_nhds]
      intro s hs
      refine eventually_atTop.mpr ⟨k (s / 2), fun m hm ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hshift : ∀ w : X, (f ^ ((k (s / 2) + d : ℕ) : ℤ)) w =
          (f ^ (d : ℤ)) ((f ^ (k (s / 2) : ℤ)) w) := fun w ↦ by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) w) (by push_cast; omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hshift p_lim.1, hshift z]
      exact (hz_jet_loc_s (s / 2) (half_pos hs) d).trans_lt (half_lt_self hs)
    have hz_unstab : z ∈ unstableSet f p_lim.2 := by
      rw [mem_unstableSet_iff, Metric.tendsto_nhds]
      intro s hs
      refine eventually_atTop.mpr ⟨k (s / 2), fun m hm ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hshift : ∀ w : X, (f ^ (-((k (s / 2) + d : ℕ) : ℤ))) w =
          (f ^ (-(d : ℤ))) ((f ^ (-(k (s / 2) : ℤ))) w) := fun w ↦ by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) w) (by push_cast; omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hshift p_lim.2, hshift z]
      exact (hz_jet_loc_u (s / 2) (half_pos hs) d).trans_lt (half_lt_self hs)
    have hz_jet : z ∈ uniformAsympLPSJet f ε k p_lim.1 p_lim.2 :=
      ⟨⟨⟨hz_stab, hz_loc_s⟩, ⟨hz_unstab, hz_loc_u⟩⟩, fun r hr ↦
        ⟨⟨(zpow_mem_stableSet_zpow_iff (k r : ℤ)).mpr hz_stab, hz_jet_loc_s r hr⟩,
         ⟨(zpow_mem_unstableSet_zpow_iff (-(k r : ℤ))).mpr hz_unstab, hz_jet_loc_u r hr⟩⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨p_lim, hp_lim_mem, hz_jet⟩
  have hC_compact : IsCompact C_set :=
    isCompact_univ.of_isClosed_subset hC_closed (Set.subset_univ _)
  let C : NonemptyCompacts X := ⟨⟨C_set, hC_compact⟩, hC_ne⟩
  have hC_loc_s : C ∈ localStableSet f.nonemptyCompactsMap ε A := by
    intro n
    apply dist_nonemptyCompacts_le_of_mem_dist hε.le
    · intro u hu
      rw [coe_nonemptyCompactsMap_zpow] at hu
      obtain ⟨a, haA, rfl⟩ := hu
      obtain ⟨b, hbB, hab⟩ := exists_near_mem_of_dist_nonemptyCompacts_le hAB haA
      obtain ⟨z, hz_jet⟩ := hk_ne a b (hab.trans_lt hδ_lt_δ₀)
      have hzC : z ∈ (C : Set X) := Set.mem_iUnion₂.mpr ⟨(a, b), ⟨haA, hbB, hab⟩, hz_jet⟩
      refine ⟨(f ^ (n : ℤ)) z, ?_, hz_jet.1.1.2 n⟩
      rw [coe_nonemptyCompactsMap_zpow]
      exact Set.mem_image_of_mem _ hzC
    · intro v hv
      rw [coe_nonemptyCompactsMap_zpow] at hv
      obtain ⟨z, hzC, rfl⟩ := hv
      obtain ⟨p, hpΨ, hz_jet⟩ := Set.mem_iUnion₂.mp hzC
      refine ⟨(f ^ (n : ℤ)) p.1, ?_, hz_jet.1.1.2 n⟩
      rw [coe_nonemptyCompactsMap_zpow]
      exact Set.mem_image_of_mem _ hpΨ.1
  have hC_loc_u : C ∈ localUnstableSet f.nonemptyCompactsMap ε B := by
    intro n
    apply dist_nonemptyCompacts_le_of_mem_dist hε.le
    · intro u hu
      rw [coe_nonemptyCompactsMap_zpow] at hu
      obtain ⟨b, hbB, rfl⟩ := hu
      have hBA : dist B A ≤ δ := by rwa [dist_comm]
      obtain ⟨a, haA, hba⟩ := exists_near_mem_of_dist_nonemptyCompacts_le hBA hbB
      have hab : dist a b ≤ δ := by rwa [dist_comm]
      obtain ⟨z, hz_jet⟩ := hk_ne a b (hab.trans_lt hδ_lt_δ₀)
      have hzC : z ∈ (C : Set X) := Set.mem_iUnion₂.mpr ⟨(a, b), ⟨haA, hbB, hab⟩, hz_jet⟩
      refine ⟨(f ^ (-(n : ℤ))) z, ?_, hz_jet.1.2.2 n⟩
      rw [coe_nonemptyCompactsMap_zpow]
      exact Set.mem_image_of_mem _ hzC
    · intro v hv
      rw [coe_nonemptyCompactsMap_zpow] at hv
      obtain ⟨z, hzC, rfl⟩ := hv
      obtain ⟨p, hpΨ, hz_jet⟩ := Set.mem_iUnion₂.mp hzC
      refine ⟨(f ^ (-(n : ℤ))) p.2, ?_, hz_jet.1.2.2 n⟩
      rw [coe_nonemptyCompactsMap_zpow]
      exact Set.mem_image_of_mem _ hpΨ.2.1
  have hC_stab : C ∈ stableSet f.nonemptyCompactsMap A := by
    rw [mem_stableSet_iff, Metric.tendsto_nhds]
    intro s hs
    let r : ℝ := s / 2
    have hr : 0 < r := half_pos hs
    refine eventually_atTop.mpr ⟨k r, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hshift : ∀ w : X, (f ^ ((k r + d : ℕ) : ℤ)) w = (f ^ (d : ℤ)) ((f ^ (k r : ℤ)) w) :=
      fun w ↦ by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) w) (by push_cast; omega)
    have hdist_le : dist ((f.nonemptyCompactsMap ^ ((k r + d : ℕ) : ℤ)) A)
        ((f.nonemptyCompactsMap ^ ((k r + d : ℕ) : ℤ)) C) ≤ r := by
      apply dist_nonemptyCompacts_le_of_mem_dist hr.le
      · intro u hu
        rw [coe_nonemptyCompactsMap_zpow] at hu
        obtain ⟨a, haA, rfl⟩ := hu
        obtain ⟨b, hbB, hab⟩ := exists_near_mem_of_dist_nonemptyCompacts_le hAB haA
        obtain ⟨z, hz_jet⟩ := hk_ne a b (hab.trans_lt hδ_lt_δ₀)
        have hzC : z ∈ (C : Set X) := Set.mem_iUnion₂.mpr ⟨(a, b), ⟨haA, hbB, hab⟩, hz_jet⟩
        refine ⟨(f ^ ((k r + d : ℕ) : ℤ)) z, ?_, ?_⟩
        · rw [coe_nonemptyCompactsMap_zpow]
          exact Set.mem_image_of_mem _ hzC
        · rw [hshift a, hshift z]
          exact (hz_jet.2 r hr).1.2 d
      · intro v hv
        rw [coe_nonemptyCompactsMap_zpow] at hv
        obtain ⟨z, hzC, rfl⟩ := hv
        obtain ⟨p, hpΨ, hz_jet⟩ := Set.mem_iUnion₂.mp hzC
        refine ⟨(f ^ ((k r + d : ℕ) : ℤ)) p.1, ?_, ?_⟩
        · rw [coe_nonemptyCompactsMap_zpow]
          exact Set.mem_image_of_mem _ hpΨ.1
        · rw [hshift p.1, hshift z]
          exact (hz_jet.2 r hr).1.2 d
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hdist_le.trans_lt (half_lt_self hs)
  have hC_unstab : C ∈ unstableSet f.nonemptyCompactsMap B := by
    rw [mem_unstableSet_iff, Metric.tendsto_nhds]
    intro s hs
    let r : ℝ := s / 2
    have hr : 0 < r := half_pos hs
    refine eventually_atTop.mpr ⟨k r, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hshift : ∀ w : X,
        (f ^ (-((k r + d : ℕ) : ℤ))) w = (f ^ (-(d : ℤ))) ((f ^ (-(k r : ℤ))) w) :=
      fun w ↦ by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun l : ℤ ↦ (f ^ l) w) (by push_cast; omega)
    have hdist_le : dist ((f.nonemptyCompactsMap ^ (-((k r + d : ℕ) : ℤ))) B)
        ((f.nonemptyCompactsMap ^ (-((k r + d : ℕ) : ℤ))) C) ≤ r := by
      apply dist_nonemptyCompacts_le_of_mem_dist hr.le
      · intro u hu
        rw [coe_nonemptyCompactsMap_zpow] at hu
        obtain ⟨b, hbB, rfl⟩ := hu
        have hBA : dist B A ≤ δ := by rwa [dist_comm]
        obtain ⟨a, haA, hba⟩ := exists_near_mem_of_dist_nonemptyCompacts_le hBA hbB
        have hab : dist a b ≤ δ := by rwa [dist_comm]
        obtain ⟨z, hz_jet⟩ := hk_ne a b (hab.trans_lt hδ_lt_δ₀)
        have hzC : z ∈ (C : Set X) := Set.mem_iUnion₂.mpr ⟨(a, b), ⟨haA, hbB, hab⟩, hz_jet⟩
        refine ⟨(f ^ (-((k r + d : ℕ) : ℤ))) z, ?_, ?_⟩
        · rw [coe_nonemptyCompactsMap_zpow]
          exact Set.mem_image_of_mem _ hzC
        · rw [hshift b, hshift z]
          exact (hz_jet.2 r hr).2.2 d
      · intro v hv
        rw [coe_nonemptyCompactsMap_zpow] at hv
        obtain ⟨z, hzC, rfl⟩ := hv
        obtain ⟨p, hpΨ, hz_jet⟩ := Set.mem_iUnion₂.mp hzC
        refine ⟨(f ^ (-((k r + d : ℕ) : ℤ))) p.2, ?_, ?_⟩
        · rw [coe_nonemptyCompactsMap_zpow]
          exact Set.mem_image_of_mem _ hpΨ.2.1
        · rw [hshift p.2, hshift z]
          exact (hz_jet.2 r hr).2.2 d
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hdist_le.trans_lt (half_lt_self hs)
  exact ⟨C, ⟨hC_stab, hC_loc_s⟩, ⟨hC_unstab, hC_loc_u⟩⟩

private lemma hasLShadowing_nonemptyCompactsMap_of_hasLShadowing {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hf : HasLShadowing f) :
    HasLShadowing f.nonemptyCompactsMap := by
  have hShad : Dynamics.HasTwoSidedShadowing f :=
    ((hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure f).mp hf).1
  have hShad2 : Dynamics.HasTwoSidedShadowing f.nonemptyCompactsMap :=
    (hasTwoSidedShadowing_nonemptyCompactsMap_iff f).mpr hShad
  have hALPS2 : HasAsympLocalProductStructure f.nonemptyCompactsMap :=
    hasAsympLocalProductStructure_nonemptyCompactsMap_of_hasLShadowing hf
  exact (hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure
    f.nonemptyCompactsMap).mpr ⟨hShad2, hALPS2⟩

/-- **Theorem A**: a homeomorphism $f : X \simeq_t X$ of a compact metric
space has the L-shadowing property if and only if its induced hyperspace homeomorphism
$2^f : \mathcal{K}(X) \simeq_t \mathcal{K}(X)$ has the L-shadowing property. -/
theorem hasLShadowing_iff_nonemptyCompactsMap {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) :
    HasLShadowing f ↔ HasLShadowing f.nonemptyCompactsMap :=
  ⟨hasLShadowing_nonemptyCompactsMap_of_hasLShadowing,
   hasLShadowing_of_nonemptyCompactsMap⟩

end HyperspaceLShadowing

end Papers.arxiv_2512_08677
