module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.NonAutonomousShadowing
public import Papers.arxiv_2501_00834.PiecewiseLinear

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Sharp Regularity Analysis, Discontinuous Witnesses, and One-Sided Forward Shadowing

Sharpness analysis for Theorem `t:main`(b) and Theorem `t:main-na` of Michael Blank,
*Inheritance of shadowing for dynamical semigroups* (`arXiv:2501.00834v1`), establishing:

1. **Discontinuous finite-support autonomous shadowing**:
   `HasStrongSinglePerturbation.hasShadowingProp_uniform_and_average_of_finiteSupport` removes
   continuity and closed-step-relation assumptions when `(Function.support φ).Finite`.
2. **Necessity of surjectivity (`hGsurj` / `hFsurj`) for bi-infinite trajectories**:
   On `X = Ici (1 : ℝ)` (`CompleteSpace X`), `f(x) = x + 1/x` is `1`-Lipschitz with closed step
   relation (including for the full semigroup `generatedSemigroup {f}`), satisfies
   `HasStrongSinglePerturbation` and `HasNAStrongSinglePerturbation` with `φ = 0`, and admits
   inhabited `U(ε)` and `A(ε)` pseudo-trajectories for every `ε > 0`, yet fails `(U, U)`- and
   `(A, A)`-shadowing (`exists_complete_nonSurjective_not_shadowing`).
3. **Necessity of closed step-sets / step-relation (`hGclosed` / `hGrel`)**:
   On `X = ℝ`, a surjective map semigroup with dense step-sets satisfies
   `HasStrongSinglePerturbation` with `φ = 0` and admits `U(ε)` and `A(ε)` pseudo-trajectories,
   yet fails `(U, U)`- and `(A, A)`-shadowing (`exists_complete_unclosed_stepSet_not_shadowing`).
4. **Genuine discontinuous system with infinite-support `φ`**:
   On a complete ultrametric space `OptZ`, a discontinuous (hence non-Lipschitz) bijection with
   closed graph and infinite-support summable `φ` satisfies non-vacuous
   `HasStrongSinglePerturbation` and therefore `(U, U)`- and `(A, A)`-shadowing via Theorem
   `t:main`(b) and Theorem `t:main-na` (`exists_discontinuous_infiniteSupport_shadowing_witness`).
5. **One-sided forward shadowing without surjectivity**:
   `HasForwardShadowingProp`, `hasForwardShadowingProp_of_contraction`, and a concrete
   non-surjective witness on `Ici (1 : ℝ)` (`exists_nonSurjective_hasForwardShadowingProp`).
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

/-! ### 1. Discontinuous finite-support autonomous Theorem `t:main`(b) -/

/-- Discontinuous finite-support Theorem `t:main`(b): when the single-perturbation rate `φ` has
finite support, dyadic approximants stabilize pointwise in finite level, so `(U, U)`- and
`(A, A)`-shadowing hold assuming only closed pointwise step-sets `stepSet G x` (requiring neither
continuity nor a closed step relation in `X × X`). -/
theorem HasStrongSinglePerturbation.hasShadowingProp_uniform_and_average_of_finiteSupport
    {X : Type*} [MetricSpace X] [CompleteSpace X] {G : Set (X → X)} {φ : ℤ → ℝ}
    (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGclosed : ∀ x : X, IsClosed (stepSet G x))
    (hA : HasStrongSinglePerturbation G φ) (hφfin : (Function.support φ).Finite) :
    HasShadowingProp G .uniform .uniform ∧ HasShadowingProp G .average .average := by
  refine hasShadowingProp_uniform_and_average_core hGne hGsurj hGclosed hA
    (summable_of_ne_finset_zero (s := hφfin.toFinset)
      fun k hk ↦ Function.notMem_support.mp (by simpa using hk)) fun z x hblk hz_eq hx_lim ↦ ?_
  rw [isTrajectory_iff]; intro t
  obtain ⟨n, ⟨⟨hzt, hzt1⟩, hn4⟩⟩ := (((eventually_eq_of_finiteSupport_dyadicShift hφfin hz_eq
    hx_lim t).and (eventually_eq_of_finiteSupport_dyadicShift hφfin hz_eq hx_lim (t + 1))).and
      (eventually_ge_atTop (t.natAbs + 4))).exists
  obtain ⟨h1, h2⟩ := dyadicOffset_covers n t hn4
  rw [← hzt, ← hzt1]
  exact (isBlockTrajectory_iff.mp (hblk n)) 0 t (by simpa using h1) (by simpa using h2)

/-! ### 2. Necessity of surjectivity (`hGsurj` / `hFsurj`) for bi-infinite trajectories -/

section NonSurjectiveCounterexample

private abbrev RayGeOne := Ici (1 : ℝ)

private lemma ray_one_le (x : RayGeOne) : (1 : ℝ) ≤ x.1 := x.2
private lemma ray_pos (x : RayGeOne) : (0 : ℝ) < x.1 := lt_of_lt_of_le zero_lt_one x.2
private lemma ray_inv_pos (x : RayGeOne) : (0 : ℝ) < (x.1)⁻¹ := inv_pos.mpr (ray_pos x)
private lemma ray_inv_nonneg (x : RayGeOne) : (0 : ℝ) ≤ (x.1)⁻¹ := (ray_inv_pos x).le

private noncomputable def shiftInv (x : RayGeOne) : RayGeOne :=
  ⟨x.1 + (x.1)⁻¹, mem_Ici.mpr (by linarith [ray_one_le x, ray_inv_nonneg x])⟩

private lemma shiftInv_lipschitz : LipschitzWith 1 shiftInv := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy : (1 : ℝ) ≤ x.1 * y.1 := one_le_mul_of_one_le_of_one_le (ray_one_le x) (ray_one_le y)
  have hinv_le : (x.1 * y.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxy
  have hinv_nn : 0 ≤ (x.1 * y.1)⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hxy)
  have h1m_nn : 0 ≤ 1 - (x.1 * y.1)⁻¹ := sub_nonneg.mpr hinv_le
  have h1m_le : 1 - (x.1 * y.1)⁻¹ ≤ 1 := sub_le_self 1 hinv_nn
  change |(x.1 + (x.1)⁻¹) - (y.1 + (y.1)⁻¹)| ≤ (1 : ℝ) * |x.1 - y.1|
  have hfac : (x.1 + (x.1)⁻¹) - (y.1 + (y.1)⁻¹) = (x.1 - y.1) * (1 - (x.1 * y.1)⁻¹) := by
    field_simp [(ray_pos x).ne', (ray_pos y).ne']; ring
  rw [hfac, abs_mul, abs_of_nonneg h1m_nn]
  calc |x.1 - y.1| * (1 - (x.1 * y.1)⁻¹) ≤ |x.1 - y.1| * 1 :=
      mul_le_mul_of_nonneg_left h1m_le (abs_nonneg _)
    _ = 1 * |x.1 - y.1| := mul_comm _ _

private lemma shiftInv_mem_generatedSemigroup_iff {g : RayGeOne → RayGeOne} :
    g ∈ generatedSemigroup ({shiftInv} : Set (RayGeOne → RayGeOne)) ↔
      ∃ r : ℕ, 1 ≤ r ∧ g = shiftInv^[r] := by
  refine ⟨fun hg ↦ generatedSemigroup_induction
    (P := fun g ↦ ∃ r : ℕ, 1 ≤ r ∧ g = shiftInv^[r])
    (fun f hf ↦ ⟨1, le_rfl, by simp [mem_singleton_iff.mp hf]⟩)
    (fun f h _ _ ⟨r₁, hr₁, hf_eq⟩ ⟨r₂, hr₂, hh_eq⟩ ↦
      ⟨r₁ + r₂, by omega, by rw [hf_eq, hh_eq, Function.iterate_add]⟩) hg, ?_⟩
  rintro ⟨r, hr, rfl⟩
  induction r, hr using Nat.le_induction with
  | base => exact subset_generatedSemigroup _ (mem_singleton _)
  | succ k _ ih =>
    rw [Function.iterate_succ]
    exact comp_mem_generatedSemigroup ih (subset_generatedSemigroup _ (mem_singleton _))

private lemma shiftInv_iterate_lipschitz : ∀ r : ℕ, LipschitzWith 1 (shiftInv^[r])
  | 0 => by simpa using LipschitzWith.id
  | r + 1 => by
    rw [Function.iterate_succ']
    simpa using shiftInv_lipschitz.comp (shiftInv_iterate_lipschitz r)

private lemma shiftInv_iterate_ge_step {r : ℕ} (hr : 1 ≤ r) (x : RayGeOne) :
    x.1 + (x.1)⁻¹ ≤ (shiftInv^[r] x).1 := by
  induction r, hr using Nat.le_induction with
  | base => simp [shiftInv]
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    have hpos := ray_inv_nonneg (shiftInv^[k] x)
    exact ih.trans (by dsimp [shiftInv]; linarith)

private lemma shiftInv_iterate_lower_or_gt (r : ℕ) (x : RayGeOne) (M : ℝ) :
    M < (shiftInv^[r] x).1 ∨ x.1 + (r : ℝ) * M⁻¹ ≤ (shiftInv^[r] x).1 := by
  induction r with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
    rcases ih with hgt | hle
    · exact Or.inl (hgt.trans (by
        rw [Function.iterate_succ_apply']; dsimp [shiftInv]
        linarith [ray_inv_pos (shiftInv^[k] x)]))
    · by_cases htop : M < (shiftInv^[k] x).1
      · exact Or.inl (htop.trans (by
          rw [Function.iterate_succ_apply']; dsimp [shiftInv]
          linarith [ray_inv_pos (shiftInv^[k] x)]))
      · push Not at htop
        have hinv : M⁻¹ ≤ ((shiftInv^[k] x).1)⁻¹ :=
          inv_anti₀ (ray_pos (shiftInv^[k] x)) htop
        refine Or.inr ?_
        rw [Function.iterate_succ_apply']; dsimp [shiftInv]; push_cast; linarith

private lemma isClosed_stepRel_generatedSemigroup_shiftInv :
    IsClosed {p : RayGeOne × RayGeOne |
      p.2 ∈ stepSet (generatedSemigroup ({shiftInv} : Set (RayGeOne → RayGeOne))) p.1} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  rintro ⟨u, v⟩ huv
  have huv' : ∀ r ≥ 1, shiftInv^[r] u ≠ v := fun r hr heq ↦
    huv (mem_stepSet_iff.mpr ⟨shiftInv^[r],
      shiftInv_mem_generatedSemigroup_iff.mpr ⟨r, hr, rfl⟩, heq⟩)
  let M : ℝ := v.1 + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [ray_one_le v]
  let R : ℕ := Nat.ceil (M * M) + 1
  have hfin_closed : IsClosed (⋃ r ∈ Finset.Icc 1 R,
      {p : RayGeOne × RayGeOne | p.2 = shiftInv^[r] p.1}) :=
    (Finset.finite_toSet _).isClosed_biUnion fun r _ ↦
      isClosed_eq continuous_snd ((shiftInv_iterate_lipschitz r).continuous.comp continuous_fst)
  have hnot_fin : (u, v) ∉ ⋃ r ∈ Finset.Icc 1 R,
      {p : RayGeOne × RayGeOne | p.2 = shiftInv^[r] p.1} := by
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨r, hrIcc, heq⟩
    exact huv' r (Finset.mem_Icc.mp hrIcc).1 (show shiftInv^[r] u = v from heq.symm)
  rcases Metric.isOpen_iff.mp hfin_closed.isOpen_compl (u, v) hnot_fin with ⟨δ₀, hδ₀, hball₀⟩
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, ?_⟩
  rintro ⟨u', v'⟩ hdist hmem'
  rcases mem_stepSet_iff.mp hmem' with ⟨g, hg, hgu'⟩
  rcases shiftInv_mem_generatedSemigroup_iff.mp hg with ⟨r, hr1, rfl⟩
  by_cases hrR : r ≤ R
  · exact hball₀ (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _)))
      (mem_iUnion₂.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrR⟩, hgu'.symm⟩)
  · have hdv : dist v' v < 1 :=
      lt_of_le_of_lt (le_max_right (dist u' u) (dist v' v))
        (lt_of_lt_of_le hdist (min_le_right _ _))
    have hv'_lt : v'.1 < M := by
      have habs : |v'.1 - v.1| < 1 := hdv
      dsimp [M]; linarith [(abs_lt.mp habs).2]
    rcases shiftInv_iterate_lower_or_gt r u' M with hgt | hle
    · rw [hgu'] at hgt; linarith
    · rw [hgu'] at hle
      have hceil : M * M < (r : ℝ) := by
        have h1 : M * M ≤ (Nat.ceil (M * M) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (M * M) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : R ≤ r)
        linarith
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
      have hrm : M < (r : ℝ) * M⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hM_pos]; exact hceil
      linarith [ray_one_le u']

private lemma no_backward_chain_shiftInv (u : ℤ → RayGeOne) (t₀ : ℤ)
    (hstep : ∀ k < t₀, (u k).1 + ((u k).1)⁻¹ ≤ (u (k + 1)).1) : False := by
  have hdec : ∀ m : ℕ,
      (u (t₀ - (m : ℤ))).1 ≤ (u t₀).1 - (m : ℝ) * ((u t₀).1)⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hk : t₀ - ((m + 1 : ℕ) : ℤ) < t₀ := by omega
      have hs := hstep (t₀ - ((m + 1 : ℕ) : ℤ)) hk
      rw [show t₀ - ((m + 1 : ℕ) : ℤ) + 1 = t₀ - (m : ℤ) by push_cast; ring] at hs
      have hle_ut₀ : (u (t₀ - ((m + 1 : ℕ) : ℤ))).1 ≤ (u t₀).1 := by
        have h1 := ray_inv_nonneg (u (t₀ - ((m + 1 : ℕ) : ℤ)))
        have h2 : 0 ≤ (m : ℝ) * ((u t₀).1)⁻¹ :=
          mul_nonneg (Nat.cast_nonneg m) (ray_inv_nonneg (u t₀))
        linarith
      have hinv : ((u t₀).1)⁻¹ ≤ ((u (t₀ - ((m + 1 : ℕ) : ℤ))).1)⁻¹ :=
        inv_anti₀ (ray_pos (u (t₀ - ((m + 1 : ℕ) : ℤ)))) hle_ut₀
      rw [Nat.cast_add_one (R := ℝ), add_mul, one_mul]; linarith
  let m : ℕ := Nat.ceil ((u t₀).1 * (u t₀).1)
  have hm_ge : (u t₀).1 * (u t₀).1 ≤ (m : ℝ) := Nat.le_ceil _
  have hut₀_pos : 0 < (u t₀).1 := ray_pos (u t₀)
  have hmul_ge : (u t₀).1 ≤ (m : ℝ) * ((u t₀).1)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hut₀_pos]; exact hm_ge
  linarith [hdec m, ray_one_le (u (t₀ - (m : ℤ)))]

private lemma stepGap_zero_imp_shiftInv_le {S : Set (RayGeOne → RayGeOne)}
    (hSsub : S ⊆ generatedSemigroup ({shiftInv} : Set (RayGeOne → RayGeOne)))
    (hSne : S.Nonempty) {w z : RayGeOne} (h0 : stepGap S w z = 0) :
    w.1 + (w.1)⁻¹ ≤ z.1 := by
  by_contra! hlt
  have hη : (w.1 + (w.1)⁻¹) - z.1 ≤ stepGap S w z := by
    rw [le_stepGap_iff hSne]; intro g hg
    rcases shiftInv_mem_generatedSemigroup_iff.mp (hSsub hg) with ⟨r, hr1, rfl⟩
    have hge := shiftInv_iterate_ge_step hr1 w
    change (w.1 + (w.1)⁻¹) - z.1 ≤ |(shiftInv^[r] w).1 - z.1|
    exact (by linarith : (w.1 + (w.1)⁻¹) - z.1 ≤ (shiftInv^[r] w).1 - z.1).trans (le_abs_self _)
  linarith

/-- Premise-faithful refutation of Theorem `t:main`(b) and Theorem `t:main-na` when surjectivity
(`hGsurj` / `hFsurj`) is omitted: on the complete metric space `Ici (1 : ℝ)`, both `{shiftInv}` and
the full map semigroup `generatedSemigroup {shiftInv}` consist of `1`-Lipschitz maps, have closed
step relations in `X × X`, satisfy strong single-perturbation approximation with `φ = 0`, and
admit inhabited `U(ε)` and `A(ε)` pseudo-trajectories for every `ε > 0`, yet fail `(U, U)`- and
`(A, A)`-shadowing (and likewise for the constant non-autonomous system `fun _ ↦ shiftInv`). -/
theorem exists_complete_nonSurjective_not_shadowing :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (f : X → X),
      let S := generatedSemigroup ({f} : Set (X → X))
      IsMapSemigroup S ∧
      (∀ g ∈ S, LipschitzWith 1 g) ∧
      IsClosed {p : X × X | p.2 ∈ stepSet ({f} : Set (X → X)) p.1} ∧
      IsClosed {p : X × X | p.2 ∈ stepSet S p.1} ∧
      HasStrongSinglePerturbation ({f} : Set (X → X)) 0 ∧
      HasStrongSinglePerturbation S 0 ∧
      HasNAStrongSinglePerturbation (fun _ : ℤ ↦ f) 0 ∧
      (∀ ε > 0, ∃ y : ℤ → X, IsPseudoTrajectory S .uniform ε y ∧
        IsPseudoTrajectory S .average ε y ∧ IsNAPseudoTrajectory (fun _ : ℤ ↦ f) .uniform ε y ∧
        IsNAPseudoTrajectory (fun _ : ℤ ↦ f) .average ε y) ∧
      ¬ HasShadowingProp ({f} : Set (X → X)) .uniform .uniform ∧
      ¬ HasShadowingProp ({f} : Set (X → X)) .average .average ∧
      ¬ HasShadowingProp S .uniform .uniform ∧
      ¬ HasShadowingProp S .average .average ∧
      ¬ HasNAShadowingProp (fun _ : ℤ ↦ f) .uniform .uniform ∧
      ¬ HasNAShadowingProp (fun _ : ℤ ↦ f) .average .average := by
  let S : Set (RayGeOne → RayGeOne) := generatedSemigroup {shiftInv}
  have hSne : S.Nonempty := (singleton_nonempty shiftInv).mono (subset_generatedSemigroup _)
  have hno_traj : ∀ x : ℤ → RayGeOne, ¬ IsTrajectory S x := fun x hx ↦
    no_backward_chain_shiftInv x 0 fun k _ ↦ by
      rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx k) with ⟨g, hg, hgx⟩
      rcases shiftInv_mem_generatedSemigroup_iff.mp hg with ⟨r, hr1, rfl⟩
      rw [← hgx]; exact shiftInv_iterate_ge_step hr1 (x k)
  have hno_f_traj : ∀ x : ℤ → RayGeOne, ¬ IsTrajectory ({shiftInv} : Set _) x :=
    fun x hx ↦ hno_traj x (hx.mono (subset_generatedSemigroup _))
  have hA_sub : ∀ {G : Set (RayGeOne → RayGeOne)}, G.Nonempty → G ⊆ S →
      HasStrongSinglePerturbation G 0 := fun hGne hGsub ↦
    hasStrongSinglePerturbation_iff.mpr ⟨fun _ ↦ le_rfl, fun t₀ y hy ↦ False.elim <|
      no_backward_chain_shiftInv y (t₀ - 1) fun k hk ↦
        stepGap_zero_imp_shiftInv_le hGsub hGne
          (notMem_perturbationSet_iff.mp (by rw [hy, mem_singleton_iff]; exact hk.ne))⟩
  have hNA : HasNAStrongSinglePerturbation (fun _ : ℤ ↦ shiftInv) 0 :=
    hasNAStrongSinglePerturbation_iff.mpr ⟨fun _ ↦ le_rfl, fun t₀ y hy ↦ False.elim <|
      no_backward_chain_shiftInv y (t₀ - 1) fun k hk ↦ by
        have hnot : k ∉ naPerturbationSet (fun _ : ℤ ↦ shiftInv) y := by
          rw [hy, mem_singleton_iff]; exact hk.ne
        rw [mem_naPerturbationSet_iff, not_lt] at hnot
        have h0 : y (k + 1) = shiftInv (y k) :=
          (dist_eq_zero.mp (le_antisymm hnot dist_nonneg)).symm
        rw [h0]; dsimp [shiftInv]; exact le_rfl⟩
  have hpseudo : ∀ ε > 0, ∃ y : ℤ → RayGeOne, IsPseudoTrajectory S .uniform ε y ∧
      IsPseudoTrajectory S .average ε y ∧
      IsNAPseudoTrajectory (fun _ : ℤ ↦ shiftInv) .uniform ε y ∧
      IsNAPseudoTrajectory (fun _ : ℤ ↦ shiftInv) .average ε y := by
    intro ε hε
    let c : RayGeOne := ⟨max 1 ε⁻¹, mem_Ici.mpr (le_max_left _ _)⟩
    have hc_dist : dist (shiftInv c) c ≤ ε := by
      have hcinv : (c.1)⁻¹ ≤ ε := by
        have hge : ε⁻¹ ≤ c.1 := le_max_right _ _
        exact (inv_anti₀ (inv_pos.mpr hε) hge).trans_eq (inv_inv ε)
      change |(c.1 + (c.1)⁻¹) - c.1| ≤ ε
      rw [add_sub_cancel_left, abs_of_pos (ray_inv_pos c)]; exact hcinv
    have hgapS : ∀ k : ℤ, stepGap S c c ≤ ε := fun _ ↦
      (stepGap_le_dist (subset_generatedSemigroup _ (mem_singleton shiftInv)) c c).trans hc_dist
    have huS : IsPseudoTrajectory S .uniform ε (fun _ ↦ c) :=
      isPseudoTrajectory_uniform_iff.mpr hgapS
    have huNA : IsNAPseudoTrajectory (fun _ : ℤ ↦ shiftInv) .uniform ε (fun _ ↦ c) :=
      isNAPseudoTrajectory_uniform_iff.mpr fun _ ↦ hc_dist
    refine ⟨fun _ ↦ c, huS, huS.average_of_uniform hε.le, huNA,
      isNAPseudoTrajectory_average_iff.mpr ⟨hasNABoundedGaps_iff.mpr ⟨ε, hε.le, fun _ ↦ hc_dist⟩,
        hasCesaroLimsupLe_of_forall_le (fun _ ↦ dist_nonneg) fun _ ↦ hc_dist⟩⟩
  refine ⟨RayGeOne, inferInstance, isClosed_Ici.completeSpace_coe, shiftInv,
    isMapSemigroup_generatedSemigroup (singleton_nonempty _),
    fun g hg ↦ by
      rcases shiftInv_mem_generatedSemigroup_iff.mp hg with ⟨r, _, rfl⟩
      exact shiftInv_iterate_lipschitz r,
    isClosed_stepRel_of_finite_continuous (finite_singleton _)
      (fun g hg ↦ by rw [mem_singleton_iff.mp hg]; exact shiftInv_lipschitz.continuous),
    isClosed_stepRel_generatedSemigroup_shiftInv,
    hA_sub (singleton_nonempty _) (subset_generatedSemigroup _), hA_sub hSne Subset.rfl, hNA,
    hpseudo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rcases hasShadowingProp_iff.mp h 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hpseudo ε hε with ⟨y, _, _, hyNA, _⟩
    rcases H y (isPseudoTrajectory_uniform_iff.mpr fun k ↦ by
      rw [stepGap_singleton]; exact isNAPseudoTrajectory_uniform_iff.mp hyNA k) with ⟨x, hx, _⟩
    exact hno_f_traj x hx
  · intro h; rcases hasShadowingProp_iff.mp h 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hpseudo ε hε with ⟨y, _, _, hyNA, _⟩
    have hy_f : IsPseudoTrajectory ({shiftInv} : Set _) .uniform ε y :=
      isPseudoTrajectory_uniform_iff.mpr fun k ↦ by
        rw [stepGap_singleton]; exact isNAPseudoTrajectory_uniform_iff.mp hyNA k
    rcases H y (hy_f.average_of_uniform hε.le) with ⟨x, hx, _⟩
    exact hno_f_traj x hx
  · intro h; rcases hasShadowingProp_iff.mp h 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hpseudo ε hε with ⟨y, hyU, _, _, _⟩
    rcases H y hyU with ⟨x, hx, _⟩; exact hno_traj x hx
  · intro h; rcases hasShadowingProp_iff.mp h 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hpseudo ε hε with ⟨y, _, hyA, _, _⟩
    rcases H y hyA with ⟨x, hx, _⟩; exact hno_traj x hx
  · rw [hasNAShadowingProp_const_iff]; intro h
    rcases hasShadowingProp_iff.mp h 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hpseudo ε hε with ⟨y, _, _, hyNA, _⟩
    rcases H y (isPseudoTrajectory_uniform_iff.mpr fun k ↦ by
      rw [stepGap_singleton]; exact isNAPseudoTrajectory_uniform_iff.mp hyNA k) with ⟨x, hx, _⟩
    exact hno_f_traj x hx
  · rw [hasNAShadowingProp_const_iff]; intro h
    rcases hasShadowingProp_iff.mp h 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hpseudo ε hε with ⟨y, _, _, hyNA, _⟩
    have hy_f : IsPseudoTrajectory ({shiftInv} : Set _) .uniform ε y :=
      isPseudoTrajectory_uniform_iff.mpr fun k ↦ by
        rw [stepGap_singleton]; exact isNAPseudoTrajectory_uniform_iff.mp hyNA k
    rcases H y (hy_f.average_of_uniform hε.le) with ⟨x, hx, _⟩
    exact hno_f_traj x hx

end NonSurjectiveCounterexample

/-! ### 3. Necessity of closed step-sets (`hGclosed` / `hGrel`) -/

section UnclosedStepSetCounterexample

private def levelSet (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ q : ℚ, x = (q : ℝ) + ((n : ℝ) + 1) * Real.sqrt 2}

private lemma levelSet_eq_of_mem {n₁ n₂ : ℕ} {x : ℝ} (h₁ : x ∈ levelSet n₁)
    (h₂ : x ∈ levelSet n₂) : n₁ = n₂ := by
  by_contra hne
  rcases h₁ with ⟨q₁, hq₁⟩; rcases h₂ with ⟨q₂, hq₂⟩
  have hd_real : (n₁ : ℝ) - (n₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  have hsub : (q₂ : ℝ) - (q₁ : ℝ) = Real.sqrt 2 * ((n₁ : ℝ) - (n₂ : ℝ)) := by
    calc (q₂ : ℝ) - (q₁ : ℝ) =
          (x - ((n₂ : ℝ) + 1) * Real.sqrt 2) - (x - ((n₁ : ℝ) + 1) * Real.sqrt 2) := by linarith
      _ = Real.sqrt 2 * ((n₁ : ℝ) - (n₂ : ℝ)) := by ring
  exact irrational_sqrt_two ⟨(q₂ - q₁) / ((n₁ : ℚ) - (n₂ : ℚ)), by
    push_cast; exact div_eq_of_eq_mul hd_real hsub⟩

private noncomputable def irrLevel (x : ℝ) : ℕ := by
  classical exact if h : ∃ n : ℕ, x ∈ levelSet n then h.choose + 1 else 0

private lemma irrLevel_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ levelSet n) : irrLevel x = n + 1 := by
  classical
  have hex : ∃ m : ℕ, x ∈ levelSet m := ⟨n, hx⟩
  simp only [irrLevel, hex, ↓reduceDIte]
  exact congrArg (· + 1) (levelSet_eq_of_mem hex.choose_spec hx)

private lemma irrLevel_add_int_mul_ten (x : ℝ) (r : ℕ) :
    irrLevel (x + 10 * (r : ℝ)) = irrLevel x := by
  classical
  have hmem_iff : ∀ n : ℕ, x + 10 * (r : ℝ) ∈ levelSet n ↔ x ∈ levelSet n := fun n ↦
    ⟨fun ⟨q, hq⟩ ↦ ⟨q - 10 * r, by push_cast; linarith⟩,
      fun ⟨q, hq⟩ ↦ ⟨q + 10 * r, by push_cast; linarith⟩⟩
  by_cases hex : ∃ n : ℕ, x ∈ levelSet n
  · rcases hex with ⟨n, hn⟩
    rw [irrLevel_of_mem hn, irrLevel_of_mem ((hmem_iff n).mpr hn)]
  · have hex' : ¬ ∃ n : ℕ, x + 10 * (r : ℝ) ∈ levelSet n :=
      fun ⟨n, hn⟩ ↦ hex ⟨n, (hmem_iff n).mp hn⟩
    simp [irrLevel, hex, hex']

private noncomputable def jumpRat (q : ℚ) (x : ℝ) : ℝ :=
  (q : ℝ) + ((irrLevel x : ℝ) + 1) * Real.sqrt 2

private lemma irrLevel_jumpRat (q : ℚ) (x : ℝ) : irrLevel (jumpRat q x) = irrLevel x + 1 :=
  irrLevel_of_mem ⟨q, rfl⟩

private def shiftTen (x : ℝ) : ℝ := x + 10

private noncomputable def denseStepGens : Set (ℝ → ℝ) := range jumpRat ∪ {shiftTen}

private lemma stepGap_denseStepGens_eq_zero {S : Set (ℝ → ℝ)} (hsub : denseStepGens ⊆ S)
    (x y : ℝ) : stepGap S x y = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (stepGap_nonneg S x y)
  rw [zero_add]
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (lt_add_of_pos_right (y - ((irrLevel x : ℝ) + 1) * Real.sqrt 2) hη)
  have hj_mem : jumpRat q ∈ S := hsub (Or.inl ⟨q, rfl⟩)
  refine (stepGap_le_dist hj_mem x y).trans ?_
  rw [Real.dist_eq, jumpRat, abs_le]; constructor <;> linarith

private lemma denseStepSemigroup_dichotomy {h : ℝ → ℝ}
    (hh : h ∈ generatedSemigroup denseStepGens) :
    (∀ x : ℝ, irrLevel x + 1 ≤ irrLevel (h x)) ∨
      ∃ r : ℕ, 1 ≤ r ∧ ∀ x : ℝ, h x = x + 10 * (r : ℝ) := by
  refine generatedSemigroup_induction
    (P := fun h ↦ (∀ x : ℝ, irrLevel x + 1 ≤ irrLevel (h x)) ∨
      ∃ r : ℕ, 1 ≤ r ∧ ∀ x : ℝ, h x = x + 10 * (r : ℝ))
    (fun g hg ↦ ?_) (fun f g _ _ hf hg ↦ ?_) hh
  · rcases hg with ⟨q, rfl⟩ | rfl
    · exact Or.inl fun x ↦ by rw [irrLevel_jumpRat]
    · exact Or.inr ⟨1, le_rfl, fun x ↦ by simp [shiftTen]⟩
  · have hf_mono : ∀ x : ℝ, irrLevel x ≤ irrLevel (f x) := fun x ↦ by
      rcases hf with hf1 | ⟨r, _, hfr⟩
      · exact Nat.le_of_succ_le (hf1 x)
      · rw [hfr x, irrLevel_add_int_mul_ten]
    have hg_mono : ∀ x : ℝ, irrLevel x ≤ irrLevel (g x) := fun x ↦ by
      rcases hg with hg1 | ⟨r, _, hgr⟩
      · exact Nat.le_of_succ_le (hg1 x)
      · rw [hgr x, irrLevel_add_int_mul_ten]
    rcases hf with hf1 | ⟨r₁, hr₁, hfr⟩
    · exact Or.inl fun x ↦ (Nat.succ_le_succ (hg_mono x)).trans (hf1 (g x))
    · rcases hg with hg1 | ⟨r₂, hr₂, hgr⟩
      · exact Or.inl fun x ↦ (hg1 x).trans (hf_mono (g x))
      · exact Or.inr ⟨r₁ + r₂, by omega, fun x ↦ by
          simp only [Function.comp_apply, hfr, hgr]; push_cast; ring⟩

/-- Premise-faithful refutation of Theorem `t:main`(b) when closed step-sets (`hGclosed` /
`hGrel`) are omitted: on the complete metric space `ℝ`, `S = generatedSemigroup denseStepGens` is a
surjective map semigroup satisfying `HasStrongSinglePerturbation S 0` (`Summable 0`), with `y ≡ 0`
in `U(ε) ∩ A(ε)` for every `ε > 0`, yet satisfies neither `(U, U)`- nor `(A, A)`-shadowing. -/
theorem exists_complete_unclosed_stepSet_not_shadowing :
    ∃ (S : Set (ℝ → ℝ)),
      IsMapSemigroup S ∧
      (∀ x : ℝ, ∃ y : ℝ, x ∈ stepSet S y) ∧
      HasStrongSinglePerturbation S 0 ∧
      (∀ ε > 0, IsPseudoTrajectory S .uniform ε (fun _ ↦ 0) ∧
        IsPseudoTrajectory S .average ε (fun _ ↦ 0)) ∧
      ¬ HasShadowingProp S .uniform .uniform ∧
      ¬ HasShadowingProp S .average .average := by
  classical
  let S := generatedSemigroup denseStepGens
  have hsub : denseStepGens ⊆ S := subset_generatedSemigroup _
  have hsurj : ∀ x : ℝ, ∃ y : ℝ, x ∈ stepSet S y := fun x ↦
    ⟨x - 10, mem_stepSet_iff.mpr ⟨shiftTen, hsub (Or.inr (mem_singleton _)), by simp [shiftTen]⟩⟩
  have hgap0 : ∀ x y : ℝ, stepGap S x y = 0 := stepGap_denseStepGens_eq_zero hsub
  have hA : HasStrongSinglePerturbation S 0 :=
    hasStrongSinglePerturbation_iff.mpr ⟨fun _ ↦ le_rfl, fun t₀ y hy ↦ by
      have hmem : t₀ - 1 ∈ perturbationSet S y := by simp [hy]
      rw [mem_perturbationSet_iff, hgap0] at hmem; exact False.elim (lt_irrefl 0 hmem)⟩
  have hpseudo : ∀ ε > 0, IsPseudoTrajectory S .uniform ε (fun _ ↦ 0) ∧
      IsPseudoTrajectory S .average ε (fun _ ↦ 0) := fun ε hε ↦ by
    have hu : IsPseudoTrajectory S .uniform ε (fun _ ↦ 0) :=
      isPseudoTrajectory_uniform_iff.mpr fun k ↦ by rw [hgap0]; exact hε.le
    exact ⟨hu, hu.average_of_uniform hε.le⟩
  have hdiv_traj : ∀ x : ℤ → ℝ, IsTrajectory S x →
      ¬ Shadows .uniform 1 x (fun _ ↦ 0) ∧ ¬ Shadows .average 1 x (fun _ ↦ 0) := by
    intro x hx
    have hlvl_mono : ∀ k : ℤ, irrLevel (x k) ≤ irrLevel (x (k + 1)) := fun k ↦ by
      rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx k) with ⟨h, hh, hxk⟩
      rw [← hxk]
      rcases denseStepSemigroup_dichotomy hh with hinc | ⟨r, _, hr⟩
      · exact Nat.le_of_succ_le (hinc (x k))
      · rw [hr, irrLevel_add_int_mul_ten]
    have hlvl_antitone : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
        irrLevel (x (-(m₂ : ℤ))) ≤ irrLevel (x (-(m₁ : ℤ))) := by
      intro m₁ m₂ hm; induction m₂, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        have hs := hlvl_mono (-((k + 1 : ℕ) : ℤ))
        rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hs
        exact hs.trans ih
    have hex_min : ∃ v : ℕ, ∃ m₀ : ℕ, irrLevel (x (-(m₀ : ℤ))) = v := ⟨irrLevel (x 0), 0, rfl⟩
    let vmin := Nat.find hex_min
    rcases Nat.find_spec hex_min with ⟨m₀, hm₀⟩
    have hconst : ∀ m ≥ m₀, irrLevel (x (-(m : ℤ))) = vmin := fun m hm ↦
      le_antisymm ((hlvl_antitone hm).trans_eq hm₀)
        (le_of_not_gt fun hlt ↦ Nat.find_min hex_min hlt ⟨m, rfl⟩)
    have hdrop : ∀ j : ℕ, x (-((m₀ + j : ℕ) : ℤ)) ≤ x (-(m₀ : ℤ)) - 10 * (j : ℝ) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hk_step := isTrajectory_iff.mp hx (-((m₀ + (j + 1) : ℕ) : ℤ))
        rw [show -((m₀ + (j + 1) : ℕ) : ℤ) + 1 = -((m₀ + j : ℕ) : ℤ) by push_cast; ring] at hk_step
        rcases mem_stepSet_iff.mp hk_step with ⟨h, hh, hxh⟩
        rcases denseStepSemigroup_dichotomy hh with hinc | ⟨r, hr1, hr_eq⟩
        · have hc1 := hconst (m₀ + (j + 1)) (by omega)
          have hc2 := hconst (m₀ + j) (by omega)
          have hbad := hinc (x (-((m₀ + (j + 1) : ℕ) : ℤ)))
          rw [hxh, hc1, hc2] at hbad; omega
        · rw [hr_eq] at hxh
          have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          rw [Nat.cast_add_one]; linarith
    refine not_shadows_of_tendsto_atTop (Or.inr (tendsto_atTop_atTop.mpr fun B ↦ ?_))
    refine ⟨m₀ + Nat.ceil ((|x (-(m₀ : ℤ))| + |B| + 1) / 10), fun n hn ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m₀ ≤ n)
    have hj_ge : (|x (-(m₀ : ℤ))| + |B| + 1) / 10 ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ j))
    have h10j : |x (-(m₀ : ℤ))| + |B| + 1 ≤ (j : ℝ) * 10 := (div_le_iff₀ (by norm_num)).mp hj_ge
    have hx_le := hdrop j
    have hxm₀ : x (-(m₀ : ℤ)) ≤ |x (-(m₀ : ℤ))| := le_abs_self _
    have hB_le : B ≤ |B| := le_abs_self B
    rw [Real.dist_eq, sub_zero]
    exact (by linarith : B ≤ -x (-((m₀ + j : ℕ) : ℤ))).trans (neg_le_abs _)
  refine ⟨S, isMapSemigroup_generatedSemigroup ⟨shiftTen, Or.inr (mem_singleton _)⟩, hsurj, hA,
    hpseudo, fun hu ↦ ?_, fun ha ↦ ?_⟩
  · rcases hasShadowingProp_iff.mp hu 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases H (fun _ ↦ 0) (hpseudo ε hε).1 with ⟨x, hx, hshad⟩
    exact (hdiv_traj x hx).1 hshad
  · rcases hasShadowingProp_iff.mp ha 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases H (fun _ ↦ 0) (hpseudo ε hε).2 with ⟨x, hx, hshad⟩
    exact (hdiv_traj x hx).2 hshad

end UnclosedStepSetCounterexample

/-! ### 4. Genuine discontinuous system with infinite-support `φ` -/

section DiscontinuousInfiniteSupportWitness

private abbrev OptZ := Option (ℤ × ℕ)

private noncomputable def optRadius : OptZ → ℝ
  | none => 0
  | some (k, m) => if k ≤ 0 then (2 : ℝ) ^ ((-k).toNat) else ((2 : ℝ) ^ (k.toNat + m))⁻¹

private lemma optRadius_nonneg (x : OptZ) : 0 ≤ optRadius x := by
  cases x with
  | none => exact le_rfl
  | some p => dsimp [optRadius]; split_ifs <;> positivity

private lemma optRadius_pos_iff (x : OptZ) : 0 < optRadius x ↔ x ≠ none := by
  cases x with
  | none => simp [optRadius]
  | some p =>
    rcases p with ⟨k, m⟩
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true, optRadius]
    split_ifs <;> positivity

@[instance_reducible]
private noncomputable def optZMetricSpace : MetricSpace OptZ where
  dist x y := if x = y then 0 else max (optRadius x) (optRadius y)
  dist_self x := ite_eq_left rfl
  dist_comm x y := by
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), max_comm]
  dist_triangle x y z := by
    have hultra : ∀ a b c : OptZ,
        (if a = c then 0 else max (optRadius a) (optRadius c)) ≤
          max (if a = b then 0 else max (optRadius a) (optRadius b))
            (if b = c then 0 else max (optRadius b) (optRadius c)) := by
      intro a b c
      by_cases hac : a = c
      · rw [ite_eq_left hac]
        exact le_max_of_le_left
          (by split_ifs <;> positivity [optRadius_nonneg a, optRadius_nonneg b])
      · rw [ite_eq_right hac]
        by_cases hab : a = b
        · subst hab; rw [ite_eq_right hac]; exact le_max_right _ _
        · by_cases hbc : b = c
          · subst hbc; rw [ite_eq_right hab]; exact le_max_left _ _
          · rw [ite_eq_right hab, ite_eq_right hbc]
            exact max_le (le_max_of_le_left (le_max_left _ _))
              (le_max_of_le_right (le_max_right _ _))
    refine (hultra x y z).trans (max_le ?_ ?_)
    · exact le_add_of_nonneg_right
        (by split_ifs <;> positivity [optRadius_nonneg y, optRadius_nonneg z])
    · exact le_add_of_nonneg_left
        (by split_ifs <;> positivity [optRadius_nonneg x, optRadius_nonneg y])
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne; rw [ite_eq_right hne] at h
    cases x with
    | none =>
      have hy : y ≠ none := fun hy0 ↦ hne (hy0 ▸ rfl)
      linarith [(optRadius_pos_iff y).mpr hy, le_max_right (optRadius none) (optRadius y)]
    | some p =>
      linarith [(optRadius_pos_iff (some p)).mpr (by simp),
        le_max_left (optRadius (some p)) (optRadius y)]

attribute [local instance] optZMetricSpace

private lemma optZ_dist_eq (x y : OptZ) :
    dist x y = if x = y then 0 else max (optRadius x) (optRadius y) := rfl

private instance optZCompleteSpace : CompleteSpace OptZ := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hzero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, optRadius (u n) < ε
  · refine ⟨none, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    rcases hzero ε hε with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [optZ_dist_eq, optRadius]
    split_ifs with hun
    · exact hε
    · simpa [max_eq_left (optRadius_nonneg (u n))] using hN n hn
  · push Not at hzero
    rcases hzero with ⟨ε, hε, hfreq⟩
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N₀, hN₀⟩
    rcases hfreq N₀ with ⟨n₀, hn₀, hrad₀⟩
    refine ⟨u n₀, Metric.tendsto_nhds.mpr fun η hη ↦ eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
    have hlt := hN₀ n hn n₀ hn₀
    by_cases heq : u n = u n₀
    · rw [heq, dist_self]; exact hη
    · rw [optZ_dist_eq, ite_eq_right heq] at hlt
      linarith [le_max_right (optRadius (u n)) (optRadius (u n₀))]

private def optShift : OptZ ≃ OptZ where
  toFun
    | none => none
    | some (k, m) => some (k - 1, m)
  invFun
    | none => none
    | some (k, m) => some (k + 1, m)
  left_inv x := by cases x with | none => rfl | some p => simp
  right_inv x := by cases x with | none => rfl | some p => simp

private lemma not_continuous_optShift : ¬ Continuous optShift := by
  intro hcont
  have htend : Tendsto (fun m : ℕ ↦ (some (1, m) : OptZ)) atTop (nhds none) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpow0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (1 + m))⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) * (1 / 2)) atTop (nhds (0 * (1 / 2))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const _
      refine (h1.congr fun m ↦ ?_).trans (by simp)
      rw [one_div, inv_pow, pow_add, pow_one, mul_inv, mul_comm]
    refine (Metric.tendsto_nhds.mp hpow0 ε hε).mono fun m hm ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
    simpa [optZ_dist_eq, optRadius] using hm
  have himg := (hcont.tendsto none).comp htend
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp himg (1 / 2) (by norm_num)) with ⟨m, hm⟩
  have hbad := hm m le_rfl
  simp only [Function.comp_apply, optShift, Equiv.coe_fn_mk, optZ_dist_eq, reduceCtorEq,
    ↓reduceIte, sub_self, optRadius, le_refl, neg_zero, Int.toNat_zero, pow_zero,
    max_eq_left zero_le_one] at hbad
  norm_num at hbad

private lemma optRadius_symm_le (x : OptZ) :
    optRadius (optShift.symm x) ≤ (1 / 2 : ℝ) * optRadius x := by
  cases x with
  | none => simp [optShift, optRadius]
  | some p =>
    rcases p with ⟨k, m⟩
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk1 : k + 1 ≤ 0 := by omega
      have hnat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      simp only [optShift, Equiv.coe_fn_symm_mk, optRadius, hk.le, hk1, ↓reduceIte, hnat, pow_succ]
      ring_nf; exact le_rfl
    · simp only [optShift, Equiv.coe_fn_symm_mk, optRadius, le_refl, ↓reduceIte, neg_zero,
        Int.toNat_zero, pow_zero, zero_add, show ¬ (1 : ℤ) ≤ 0 by omega, Int.toNat_one, mul_one]
      rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast (by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ (1 + m) := Nat.pow_le_pow_right (by decide) (by omega) : 2 ≤ 2 ^ (1 + m))
    · have hk0 : ¬ k ≤ 0 := by omega
      have hk1 : ¬ k + 1 ≤ 0 := by omega
      have hnat : (k + 1).toNat + m = (k.toNat + m) + 1 := by omega
      simp only [optShift, Equiv.coe_fn_symm_mk, optRadius, hk0, hk1, ↓reduceIte, hnat, pow_succ]
      field_simp; exact le_rfl

private lemma optShift_symm_dist_le (x y : OptZ) :
    dist (optShift.symm x) (optShift.symm y) ≤ (1 / 2 : ℝ) * dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [optZ_dist_eq, ite_eq_right (optShift.symm.injective.ne hxy), optZ_dist_eq,
      ite_eq_right hxy]
    exact max_le
      ((optRadius_symm_le x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      ((optRadius_symm_le y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

private lemma optShift_symm_iterate_dist_le (n : ℕ) (x y : OptZ) :
    dist (optShift.symm^[n] x) (optShift.symm^[n] y) ≤ ((1 / 2 : ℝ) ^ n) * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    exact (optShift_symm_dist_le _ _).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring))

private lemma isClosed_graph_optShift : IsClosed {p : OptZ × OptZ | p.2 = optShift p.1} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  rintro ⟨u, v⟩ (huv : v ≠ optShift u)
  cases u with
  | some p =>
    have hu_pos : 0 < optRadius (some p) := (optRadius_pos_iff _).mpr (by simp)
    have hv_pos : 0 < dist v (optShift (some p)) := dist_pos.mpr huv
    refine ⟨min (optRadius (some p)) (dist v (optShift (some p))), lt_min hu_pos hv_pos, ?_⟩
    rintro ⟨u', v'⟩ hball (heq : v' = optShift u')
    have hdu : dist u' (some p) < optRadius (some p) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hball (min_le_left _ _))
    have hdv : dist v' v < dist v (optShift (some p)) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hball (min_le_right _ _))
    have hu_eq : u' = some p := by
      by_contra hne; rw [optZ_dist_eq, ite_eq_right hne] at hdu
      linarith [le_max_right (optRadius u') (optRadius (some p))]
    rw [heq, hu_eq, dist_comm] at hdv; exact lt_irrefl _ hdv
  | none =>
    have hv_ne : v ≠ none := by simpa [optShift] using huv
    have hsymm_ne : optShift.symm v ≠ none := fun h0 ↦ hv_ne (optShift.symm.injective h0)
    have hv_pos : 0 < optRadius v := (optRadius_pos_iff v).mpr hv_ne
    have hs_pos : 0 < optRadius (optShift.symm v) := (optRadius_pos_iff _).mpr hsymm_ne
    refine ⟨min (optRadius v) (optRadius (optShift.symm v)), lt_min hv_pos hs_pos, ?_⟩
    rintro ⟨u', v'⟩ hball (heq : v' = optShift u')
    have hdu : dist u' none < optRadius (optShift.symm v) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hball (min_le_right _ _))
    have hdv : dist v' v < optRadius v :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hball (min_le_left _ _))
    have hv_eq : v' = v := by
      by_contra hne; rw [optZ_dist_eq, ite_eq_right hne] at hdv
      linarith [le_max_right (optRadius v') (optRadius v)]
    have hu_eq : u' = optShift.symm v := optShift.injective (by simp [← heq, hv_eq])
    rw [hu_eq, optZ_dist_eq, ite_eq_right hsymm_ne, optRadius,
      max_eq_left (optRadius_nonneg _)] at hdu
    exact lt_irrefl _ hdu

/-- Genuine discontinuous witness for Theorem `t:main`(b) and Theorem `t:main-na` with an
infinite-support summable decay rate `φ`: on a complete metric space, there exists a discontinuous
(hence non-Lipschitz) bijection `f` with closed graph and an infinite-support summable rate `φ`
such that `{f}` has non-vacuous single-perturbation pseudo-trajectories, satisfies
`HasStrongSinglePerturbation {f} φ` and `HasNAStrongSinglePerturbation (fun _ ↦ f) φ`, and
therefore enjoys both `(U, U)`- and `(A, A)`-shadowing. -/
theorem exists_discontinuous_infiniteSupport_shadowing_witness :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (f : X ≃ X) (φ : ℤ → ℝ),
      ¬ Continuous f ∧
      (∀ L : NNReal, ¬ LipschitzWith L f) ∧
      ¬ (Function.support φ).Finite ∧
      Summable φ ∧
      IsClosed {p : X × X | p.2 = f p.1} ∧
      (∃ y : ℤ → X, perturbationSet ({(f : X → X)} : Set (X → X)) y = {0}) ∧
      HasStrongSinglePerturbation ({(f : X → X)} : Set (X → X)) φ ∧
      HasNAStrongSinglePerturbation (fun _ : ℤ ↦ (f : X → X)) φ ∧
      HasShadowingProp ({(f : X → X)} : Set (X → X)) .uniform .uniform ∧
      HasShadowingProp ({(f : X → X)} : Set (X → X)) .average .average ∧
      HasNAShadowingProp (fun _ : ℤ ↦ (f : X → X)) .uniform .uniform ∧
      HasNAShadowingProp (fun _ : ℤ ↦ (f : X → X)) .average .average := by
  let φ : ℤ → ℝ := fun k ↦ if k < 0 then (1 / 2 : ℝ) ^ ((-k).toNat) else 0
  have hφ_inf : ¬ (Function.support φ).Finite := fun hfin ↦ by
    have hinj : Function.Injective (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) := by
      intro a b (h : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)); omega
    have hmem : range (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) ⊆ Function.support φ := by
      rintro _ ⟨n, rfl⟩; simp only [Function.mem_support, φ]
      rw [ite_eq_left (by omega)]; positivity
    exact infinite_range_of_injective hinj (hfin.subset hmem)
  have hφ_sum : Summable φ := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨summable_of_ne_finset_zero (s := ∅) fun n _ ↦ by
        dsimp [φ]; exact ite_eq_right (not_lt.mpr (Nat.cast_nonneg n)),
      Summable.of_nonneg_of_le (fun n ↦ by dsimp [φ]; split_ifs <;> positivity)
        (fun n ↦ by
          dsimp [φ]; split_ifs with hn
          · rw [neg_neg, Int.toNat_natCast]
          · positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))⟩
  have hA : HasStrongSinglePerturbation ({(optShift : OptZ → OptZ)} : Set (OptZ → OptZ)) φ := by
    rw [hasStrongSinglePerturbation_iff]
    refine ⟨fun k ↦ by dsimp [φ]; split_ifs <;> positivity, fun t₀ y hy ↦ ?_⟩
    let x : ℤ → OptZ := fun k ↦
      if k < t₀ then optShift.symm^[(t₀ - k).toNat] (y t₀) else y k
    refine ⟨x, isTrajectory_singleton_iff.mpr fun k ↦ ?_, approximatesStrongly_iff.mpr fun k ↦ ?_⟩
    · by_cases hk1 : k + 1 < t₀
      · have hk : k < t₀ := by omega
        dsimp [x]; rw [ite_eq_left hk1, ite_eq_left hk,
          show (t₀ - k).toNat = (t₀ - (k + 1)).toNat + 1 by omega,
          Function.iterate_succ_apply', optShift.apply_symm_apply]
      · by_cases hkeq : k + 1 = t₀
        · have hk : k < t₀ := by omega
          dsimp [x]; rw [ite_eq_right hk1, ite_eq_left hk, hkeq,
            show (t₀ - k).toNat = 1 by omega, Function.iterate_one, optShift.apply_symm_apply]
        · have hk : ¬ k < t₀ := by omega
          have hnot : k ∉ perturbationSet ({(optShift : OptZ → OptZ)} : Set _) y := by
            rw [hy, mem_singleton_iff]; omega
          rw [notMem_perturbationSet_iff, stepGap_singleton, dist_eq_zero] at hnot
          dsimp [x]; rw [ite_eq_right hk1, ite_eq_right hk, hnot]
    · by_cases hk : k < t₀
      · have hy_bwd : ∀ m : ℕ, y (t₀ - 1 - (m : ℤ)) = optShift.symm^[m] (y (t₀ - 1)) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            have hnot : t₀ - 1 - ((m + 1 : ℕ) : ℤ) ∉
                perturbationSet ({(optShift : OptZ → OptZ)} : Set _) y := by
              rw [hy, mem_singleton_iff]; omega
            rw [notMem_perturbationSet_iff, stepGap_singleton, dist_eq_zero] at hnot
            have heq_idx : t₀ - 1 - ((m + 1 : ℕ) : ℤ) + 1 = t₀ - 1 - (m : ℤ) := by
              push_cast; ring
            rw [heq_idx, ih] at hnot
            have hsym := congrArg optShift.symm hnot
            rwa [optShift.symm_apply_apply,
              ← Function.iterate_succ_apply' optShift.symm m (y (t₀ - 1))] at hsym
        let m : ℕ := (t₀ - 1 - k).toNat
        have hk_eq : k = t₀ - 1 - (m : ℤ) := by dsimp [m]; omega
        have htoNat1 : (t₀ - k).toNat = m + 1 := by dsimp [m]; omega
        have htoNat2 : (-(k - t₀)).toNat = m + 1 := by dsimp [m]; omega
        dsimp [x, φ]
        rw [ite_eq_left hk, ite_eq_left (by omega : k - t₀ < 0), htoNat1, htoNat2,
          stepGap_singleton]
        conv_lhs => rw [hk_eq, hy_bwd m]
        have h1 : optShift.symm^[m] (y (t₀ - 1)) =
            optShift.symm^[m + 1] (optShift (y (t₀ - 1))) := by
          rw [Function.iterate_succ_apply, optShift.symm_apply_apply]
        rw [h1, dist_comm]
        exact optShift_symm_iterate_dist_le (m + 1) _ _
      · dsimp [x, φ]
        rw [ite_eq_right hk, dist_self, ite_eq_right (by omega : ¬ k - t₀ < 0), zero_mul]
  have hNA : HasNAStrongSinglePerturbation (fun _ : ℤ ↦ (optShift : OptZ → OptZ)) φ := by
    rw [hasNAStrongSinglePerturbation_iff]
    refine ⟨(hasStrongSinglePerturbation_iff.mp hA).1, fun t₀ y hy ↦ ?_⟩
    have hy' : perturbationSet ({(optShift : OptZ → OptZ)} : Set _) y = {t₀ - 1} := by
      rw [← hy]; ext k; simp
    rcases (hasStrongSinglePerturbation_iff.mp hA).2 t₀ y hy' with ⟨x, hx, happr⟩
    exact ⟨x, isNATrajectory_iff.mpr (isTrajectory_singleton_iff.mp hx),
      naApproximatesStrongly_iff.mpr fun k ↦ by
        simpa [stepGap_singleton] using approximatesStrongly_iff.mp happr k⟩
  have hrel : IsClosed {p : OptZ × OptZ |
      p.2 ∈ stepSet ({(optShift : OptZ → OptZ)} : Set _) p.1} := by
    convert isClosed_graph_optShift using 1; ext p; simp [stepSet_singleton]
  have hshad := hA.hasShadowingProp_uniform_and_average (singleton_nonempty _)
    (fun z ↦ ⟨optShift.symm z, mem_stepSet_iff.mpr ⟨optShift, mem_singleton _,
      optShift.apply_symm_apply z⟩⟩) hrel hφ_sum
  have hshadNA := hNA.hasNAShadowingProp_uniform_and_average (fun _ ↦ optShift.surjective)
    (fun _ ↦ isClosed_graph_optShift) hφ_sum
  have hwit : ∃ y : ℤ → OptZ,
      perturbationSet ({(optShift : OptZ → OptZ)} : Set _) y = {0} := by
    let y : ℤ → OptZ := fun k ↦ if k ≤ 0 then none else some (1 - k, 0)
    refine ⟨y, ?_⟩; ext k
    simp only [mem_perturbationSet_iff, stepGap_singleton, mem_singleton_iff]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [y, hk.le, (by omega : k + 1 ≤ 0), optShift, hk.ne]
    · simp [y, optShift, optZ_dist_eq, optRadius]
    · have hk0 : ¬ k ≤ 0 := by omega
      have hk1 : ¬ k + 1 ≤ 0 := by omega
      have heq : optShift (some (1 - k, 0)) = some (1 - (k + 1), 0) := by simp [optShift]
      simp [y, hk0, hk1, heq, hk.ne']
  exact ⟨OptZ, optZMetricSpace, optZCompleteSpace, optShift, φ, not_continuous_optShift,
    fun L hL ↦ not_continuous_optShift hL.continuous, hφ_inf, hφ_sum, isClosed_graph_optShift,
    hwit, hA, hNA, hshad.1, hshad.2, hshadNA.1, hshadNA.2⟩

end DiscontinuousInfiniteSupportWitness

/-! ### 5. One-sided forward shadowing without surjectivity -/

section ForwardShadowing

/-- One-sided forward `(α, β)`-shadowing property on `ℕ → X` (requiring no backward trajectories or
surjectivity). -/
def HasForwardShadowingProp {X : Type*} [PseudoMetricSpace X] (G : Set (X → X))
    (α : PseudoType) (β : ShadowType) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∀ y : ℕ → X, IsForwardPseudoTrajectory G α ε y →
    ∃ x : ℕ → X, IsForwardTrajectory G x ∧ ForwardShadows β δ x y

lemma hasForwardShadowingProp_def {X : Type*} [PseudoMetricSpace X] (G : Set (X → X))
    (α : PseudoType) (β : ShadowType) : HasForwardShadowingProp G α β =
      ∀ δ > 0, ∃ ε > 0, ∀ y : ℕ → X, IsForwardPseudoTrajectory G α ε y →
        ∃ x : ℕ → X, IsForwardTrajectory G x ∧ ForwardShadows β δ x y := by rfl

@[simp, grind =] lemma hasForwardShadowingProp_iff {X : Type*} [PseudoMetricSpace X]
    {G : Set (X → X)} {α : PseudoType} {β : ShadowType} :
    HasForwardShadowingProp G α β ↔
      ∀ δ > 0, ∃ ε > 0, ∀ y : ℕ → X, IsForwardPseudoTrajectory G α ε y →
        ∃ x : ℕ → X, IsForwardTrajectory G x ∧ ForwardShadows β δ x y := by exact Iff.rfl

/-- Any `r`-Lipschitz contraction `f : X → X` (`0 ≤ r < 1`) on a metric space satisfies one-sided
forward `(U, U)`-, `(A, A)`-, and `(S, L)`-shadowing, with **no** surjectivity or completeness
hypothesis on `f` or `X`. -/
theorem hasForwardShadowingProp_of_contraction {X : Type*} [MetricSpace X] {f : X → X} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hlip : LipschitzWith (Real.toNNReal r) f) :
    HasForwardShadowingProp ({f} : Set (X → X)) .uniform .uniform ∧
      HasForwardShadowingProp ({f} : Set (X → X)) .average .average ∧
      HasForwardShadowingProp ({f} : Set (X → X)) .single .limit := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hdist_f : ∀ u v : X, dist (f u) (f v) ≤ r * dist u v := fun u v ↦
    (hlip.dist_le_mul u v).trans_eq (by rw [Real.coe_toNNReal r hr0])
  have hstep_rec : ∀ (y : ℕ → X) (k : ℕ),
      dist (f^[k + 1] (y 0)) (y (k + 1)) ≤
        r * dist (f^[k] (y 0)) (y k) + dist (f (y k)) (y (k + 1)) := fun y k ↦ by
    rw [Function.iterate_succ_apply']
    linarith [dist_triangle (f (f^[k] (y 0))) (f (y k)) (y (k + 1)), hdist_f (f^[k] (y 0)) (y k)]
  refine ⟨hasForwardShadowingProp_iff.mpr fun δ hδ ↦ ?_,
    hasForwardShadowingProp_iff.mpr fun δ hδ ↦ ?_,
    hasForwardShadowingProp_iff.mpr fun δ hδ ↦ ?_⟩
  · refine ⟨(1 - r) * δ, mul_pos h1mr hδ, fun y hy ↦ ⟨fun k ↦ f^[k] (y 0),
      isForwardTrajectory_iff.mpr fun k ↦ mem_stepSet_iff.mpr ⟨f, mem_singleton _,
        (Function.iterate_succ_apply' f k (y 0)).symm⟩,
      forwardShadows_uniform_iff.mpr fun k ↦ ?_⟩⟩
    induction k with
    | zero => simp [hδ.le]
    | succ k ih =>
      have hg := isForwardPseudoTrajectory_uniform_iff.mp hy k
      rw [stepGap_singleton] at hg
      nlinarith [hstep_rec y k]
  · refine ⟨(1 - r) * δ, mul_pos h1mr hδ, fun y hy ↦ ?_⟩
    rcases isForwardPseudoTrajectory_average_iff.mp hy with ⟨_, hces⟩
    let x : ℕ → X := fun k ↦ f^[k] (y 0)
    let d : ℕ → ℝ := fun k ↦ dist (x k) (y k)
    let g : ℕ → ℝ := fun k ↦ stepGap ({f} : Set (X → X)) (y k) (y (k + 1))
    have hsum_rec : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), d k) - r * (∑ k ∈ Finset.range n, d k) ≤
          ∑ k ∈ Finset.range n, g k := by
      intro n; induction n with
      | zero => simp [d, x]
      | succ n ih =>
        rw [Finset.sum_range_succ d n] at ih
        rw [Finset.sum_range_succ d (n + 1), Finset.sum_range_succ d n, Finset.sum_range_succ g n,
          mul_add]
        have hd1 : d (n + 1) = dist (f^[n + 1] (y 0)) (y (n + 1)) := rfl
        have hd0 : d n = dist (f^[n] (y 0)) (y n) := rfl
        have hg0 : g n = dist (f (y n)) (y (n + 1)) := stepGap_singleton f (y n) (y (n + 1))
        linarith [hstep_rec y n]
    have havg_le : ∀ n : ℕ, oneSidedWindowAvg d n ≤ (1 - r)⁻¹ * oneSidedWindowAvg g n := fun n ↦ by
      have hd_sub : ∑ k ∈ Finset.range n, d k ≤ ∑ k ∈ Finset.range (n + 1), d k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
          fun _ _ _ ↦ dist_nonneg
      have hg_sub : ∑ k ∈ Finset.range n, g k ≤ ∑ k ∈ Finset.range (n + 1), g k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
          fun _ _ _ ↦ stepGap_nonneg _ _ _
      have hlin : (1 - r) * (∑ k ∈ Finset.range (n + 1), d k) ≤
          ∑ k ∈ Finset.range (n + 1), g k := by
        nlinarith [hsum_rec n]
      rw [oneSidedWindowAvg_def, oneSidedWindowAvg_def, ← mul_div_assoc,
        div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact (le_inv_mul_iff₀ h1mr).mpr hlin
    refine ⟨x, isForwardTrajectory_iff.mpr fun k ↦ mem_stepSet_iff.mpr ⟨f, mem_singleton _,
      (Function.iterate_succ_apply' f k (y 0)).symm⟩,
      forwardShadows_average_iff.mpr
        ((hasOneSidedCesaroLimsupLe_iff_forall_gt (fun _ ↦ dist_nonneg) δ).mpr fun c' hc' ↦ ?_)⟩
    refine ((hasOneSidedCesaroLimsupLe_iff_forall_gt (fun _ ↦ stepGap_nonneg _ _ _) _).mp hces
      ((1 - r) * c') (mul_lt_mul_of_pos_left hc' h1mr)).mono fun n hn ↦ ?_
    exact (havg_le n).trans ((inv_mul_le_iff₀ h1mr).mpr hn)
  · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    rcases isForwardPseudoTrajectory_single_iff.mp hy with ⟨t₀, ht₀⟩
    let x : ℕ → X := fun k ↦ if k ≤ t₀ then y k else f^[k - t₀] (y t₀)
    refine ⟨x, isForwardTrajectory_iff.mpr fun k ↦ ?_, forwardShadows_limit_iff.mpr ?_⟩
    · rw [mem_stepSet_iff]; refine ⟨f, mem_singleton _, ?_⟩
      by_cases hk : k < t₀
      · have hnot : k ∉ forwardPerturbationSet ({f} : Set (X → X)) y := by
          rw [ht₀, mem_singleton_iff]; exact hk.ne
        rw [mem_forwardPerturbationSet_iff, stepGap_singleton, not_lt] at hnot
        dsimp [x]; rw [ite_eq_left hk.le, ite_eq_left (by omega : k + 1 ≤ t₀)]
        exact dist_eq_zero.mp (le_antisymm hnot dist_nonneg)
      · by_cases hkeq : k = t₀
        · subst hkeq; dsimp [x]; simp
        · dsimp [x]; rw [ite_eq_right (by omega : ¬ k ≤ t₀),
            ite_eq_right (by omega : ¬ k + 1 ≤ t₀),
            show k + 1 - t₀ = (k - t₀) + 1 by omega, Function.iterate_succ_apply']
    · have hy_after : ∀ m : ℕ, y (t₀ + 1 + m) = f^[m] (y (t₀ + 1)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hnot : t₀ + 1 + m ∉ forwardPerturbationSet ({f} : Set _) y := by
            rw [ht₀, mem_singleton_iff]; omega
          rw [mem_forwardPerturbationSet_iff, stepGap_singleton, not_lt] at hnot
          have heq := (dist_eq_zero.mp (le_antisymm hnot dist_nonneg)).symm
          rw [show t₀ + 1 + (m + 1) = (t₀ + 1 + m) + 1 by omega, heq, ih,
            Function.iterate_succ_apply']
      have hpow0 : Tendsto (fun n : ℕ ↦
          (r ^ (n - (t₀ + 1))) * dist (f (y t₀)) (y (t₀ + 1))) atTop (nhds 0) := by
        have hbase : Tendsto (fun m : ℕ ↦ r ^ m * dist (f (y t₀)) (y (t₀ + 1))) atTop (nhds 0) := by
          simpa using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (dist (f (y t₀)) (y (t₀ + 1)))
        exact (tendsto_add_atTop_iff_nat (t₀ + 1)).mp
          (hbase.congr fun m ↦ by simp)
      refine squeeze_zero_norm' (eventually_ge_atTop (t₀ + 1) |>.mono fun n hn ↦ ?_) hpow0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      dsimp [x]; rw [ite_eq_right (by omega : ¬ t₀ + 1 + m ≤ t₀), hy_after m,
        show t₀ + 1 + m - t₀ = m + 1 by omega, Function.iterate_succ_apply,
        Nat.add_sub_cancel_left]
      have hiter := (hlip.iterate m).dist_le_mul (f (y t₀)) (y (t₀ + 1))
      rwa [NNReal.coe_pow, Real.coe_toNNReal r hr0] at hiter

/-- Concrete non-surjective contraction on the complete metric space `Ici (1 : ℝ)` (`x ↦ (x + 2)/2`,
whose range `Ici (3/2)` misses `1`) satisfying one-sided forward `(U, U)`-, `(A, A)`-, and
`(S, L)`-shadowing without `hGsurj`. -/
theorem exists_nonSurjective_hasForwardShadowingProp :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (f : X → X),
      ¬ Function.Surjective f ∧
      HasForwardShadowingProp ({f} : Set (X → X)) .uniform .uniform ∧
      HasForwardShadowingProp ({f} : Set (X → X)) .average .average ∧
      HasForwardShadowingProp ({f} : Set (X → X)) .single .limit := by
  let f : Ici (1 : ℝ) → Ici (1 : ℝ) := fun x ↦
    ⟨(x.1 + 2) / 2, mem_Ici.mpr (by have hx : (1 : ℝ) ≤ x.1 := x.2; linarith)⟩
  have hnsurj : ¬ Function.Surjective f := fun hsurj ↦ by
    rcases hsurj ⟨1, mem_Ici.mpr le_rfl⟩ with ⟨x, hx⟩
    have hx1 : (x.1 + 2) / 2 = 1 := congrArg Subtype.val hx
    have hx2 : (1 : ℝ) ≤ x.1 := x.2
    linarith
  have hlip : LipschitzWith (Real.toNNReal (1 / 2)) f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal (1 / 2) (by positivity)]
    change |(x.1 + 2) / 2 - (y.1 + 2) / 2| ≤ (1 / 2 : ℝ) * |x.1 - y.1|
    rw [show (x.1 + 2) / 2 - (y.1 + 2) / 2 = (1 / 2 : ℝ) * (x.1 - y.1) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
  obtain ⟨hu, ha, hs⟩ := hasForwardShadowingProp_of_contraction (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1) hlip
  exact ⟨Ici (1 : ℝ), inferInstance, isClosed_Ici.completeSpace_coe, f, hnsurj, hu, ha, hs⟩

end ForwardShadowing

end Papers.arxiv_2501_00834
