module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Nachmias, Yuval Peres, "Every
   recurrent network has a potential tending to infinity", arXiv:2502.17285,
   https://arxiv.org/abs/2502.17285, DOI: https://doi.org/10.5802/crmath.758. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2502_17285.DoobConvergence

/-!
# Minimax Duality, Radial Growth, and Existence of Potentials Tending to Infinity

Formalizes Sections 3 and 3.2 (`\label{eq:minmax}`, `\label{lem:key}`, and Theorem 1
`\label{conj:main}`) of Asaf Nachmias and Yuval Peres, *Every recurrent network has a potential
tending to infinity* (`arXiv:2502.17285`), together with the repaired recurrence condition for the
uniqueness remark (`PotentialKernel.tex:304`) and a joint intended-domain witness on `ℤ`.

## Main declarations

- `Papers.«arxiv-2502.17285».sphereProbWeights`,
  `Papers.«arxiv-2502.17285».nonempty_sphereProbWeights`,
  `Papers.«arxiv-2502.17285».convex_sphereProbWeights`,
  `Papers.«arxiv-2502.17285».isCompact_sphereProbWeights`: the compact convex simplex `Υ_r` of
  probability weights supported on the sphere `sphere G o r`.
- `Papers.«arxiv-2502.17285».minSphereValue`,
  `Papers.«arxiv-2502.17285».maxMinSpherePotential`,
  `Papers.«arxiv-2502.17285».exists_isNetworkPotential_minSphereValue_eq_maxMin`,
  `Papers.«arxiv-2502.17285».maxMinSpherePotential_mono`: the sphere minimum functional, the
  maximin radial potential value `M(r) = max_{ψ ∈ Ψ} min_{v ∈ ∂B(o, r)} ψ(v)`, attainment by a
  potential `ψ_r`, and radial monotonicity (`\label{remark:MR}`).
- `Papers.«arxiv-2502.17285».exists_sphereProbWeights_forall_sum_le`,
  `Papers.«arxiv-2502.17285».maxMinSpherePotential_eq_minMax`: Sion minimax duality
  (`\label{eq:minmax}`) equating `M(r)` with `min_{η ∈ Υ_r} max_{ψ ∈ Ψ} ∑_{v ∈ ∂B(o, r)} η(v) ψ(v)`
  and extracting a minimizing probability weight `η_r ∈ Υ_r`.
- `Papers.«arxiv-2502.17285».tendsto_maxMinSpherePotential_atTop`: **Lemma 3.1**
  (`\label{lem:key}`), proving `lim_{r → ∞} M(r) = ∞` on every recurrent connected locally finite
  network.
- `Papers.«arxiv-2502.17285».exists_isNetworkPotential_tendstoInfty`: **Theorem 1**
  (`\label{conj:main}`), proving that every recurrent connected locally finite network admits a
  network potential `h` with `TendstoInfty h`.
- `Papers.«arxiv-2502.17285».tendstoInfty_of_unique_isNetworkPotential_of_isRecurrent`: repaired
  version of the remark at `PotentialKernel.tex:304` (adding the omitted recurrence assumption).
- `Papers.«arxiv-2502.17285».joint_main_theorem_witness_int`: joint intended-domain non-vacuity
  witness on `(SimpleGraph.intLineGraph, intUnitConductance, (0 : ℤ))`.

## Source correspondence

`PotentialKernel.tex`:
- §3 (lines 396–431): `sphereProbWeights`, `minSphereValue`, `maxMinSpherePotential`,
  `maxMinSpherePotential_mono` (`\label{remark:MR}`), `maxMinSpherePotential_eq_minMax`
  (`\label{eq:minmax}`), `tendsto_maxMinSpherePotential_atTop` (`\label{lem:key}`), and
  `exists_isNetworkPotential_tendstoInfty` (`\label{conj:main}`).
- §3.2 (lines 456–490): proof of `\label{lem:key}` via sequential compactness of dipole mixtures
  and `\label{lem:PathsConverge}` / `\label{lem:dipolePotential}`.
- §1 (line 304): `tendstoInfty_of_unique_isNetworkPotential_of_isRecurrent`.
-/

public section

namespace Papers.arxiv_2502_17285

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Probability weights on finite spheres and the maximin potential `M(r)` -/

section MinimaxSetup

variable {V : Type*}

/-- The simplex `Υ_S` of probability weights supported on a finite subset `S : Finset V`, embedded
in `V → ℝ` with the product topology. -/
def sphereProbWeights (S : Finset V) : Set (V → ℝ) :=
  {η : V → ℝ | (∀ v, 0 ≤ η v) ∧ (∀ v ∉ S, η v = 0) ∧ ∑ v ∈ S, η v = 1}

theorem sphereProbWeights_def (S : Finset V) :
    sphereProbWeights S =
      {η : V → ℝ | (∀ v, 0 ≤ η v) ∧ (∀ v ∉ S, η v = 0) ∧ ∑ v ∈ S, η v = 1} := by
  rfl

/-- If `S : Finset V` is nonempty, `sphereProbWeights S` is nonempty (via a Dirac point mass). -/
theorem nonempty_sphereProbWeights {S : Finset V} (hS : S.Nonempty) :
    (sphereProbWeights S).Nonempty := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  refine ⟨Pi.single v₀ (1 : ℝ), fun v ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · by_cases h : v = v₀
    · subst h; simp
    · simp [h]
  · have hne : v ≠ v₀ := fun h ↦ hv (h ▸ hv₀)
    simp [hne]
  · simp [hv₀]

/-- `sphereProbWeights S` is a convex subset of `V → ℝ`. -/
theorem convex_sphereProbWeights (S : Finset V) : Convex ℝ (sphereProbWeights S) := by
  rintro η₁ ⟨h1_nn, h1_supp, h1_sum⟩ η₂ ⟨h2_nn, h2_supp, h2_sum⟩ a b ha hb hab
  refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (h1_nn v)) (mul_nonneg hb (h2_nn v)),
    fun v hv ↦ by simp [h1_supp v hv, h2_supp v hv], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1_sum, h2_sum]
  linarith

/-- `sphereProbWeights S` is compact in `V → ℝ` (with the product topology). -/
theorem isCompact_sphereProbWeights (S : Finset V) : IsCompact (sphereProbWeights S) := by
  have hclosed : IsClosed (sphereProbWeights S) := by
    have heq : sphereProbWeights S = (⋂ v : V, {η : V → ℝ | 0 ≤ η v}) ∩
        (⋂ (v : V) (_ : v ∉ S), {η : V → ℝ | η v = 0}) ∩
        {η : V → ℝ | ∑ v ∈ S, η v = 1} := by
      ext η; simp [sphereProbWeights_def, and_assoc]
    exact heq ▸ (((isClosed_iInter fun v ↦ isClosed_Ici.preimage (continuous_apply v)).inter
        (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_apply v) continuous_const)).inter
      (isClosed_eq (by fun_prop) continuous_const))
  refine (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ)))
    |>.of_isClosed_subset hclosed fun η ⟨hnn, hsupp, hsum⟩ v _ ↦ ?_
  refine ⟨hnn v, ?_⟩
  by_cases hv : v ∈ S
  · exact (Finset.single_le_sum (fun u _ ↦ hnn u) hv).trans_eq hsum
  · simp [hsupp v hv]

/-- Minimum value `min_{v ∈ ∂B(o, r)} ψ(v)` of `ψ` on the sphere `sphere G o r`. -/
noncomputable def minSphereValue (G : SimpleGraph V) (o : V) (r : ℕ) (ψ : V → ℝ) : ℝ :=
  sInf (ψ '' sphere G o r)

theorem minSphereValue_def (G : SimpleGraph V) (o : V) (r : ℕ) (ψ : V → ℝ) :
    minSphereValue G o r ψ = sInf (ψ '' sphere G o r) := by rfl

/-- On an infinite connected locally finite graph, `minSphereValue G o r ψ` equals the finite
minimum over `(finite_sphere hconn o r).toFinset`, and is attained at some vertex in
`sphere G o r`. -/
theorem exists_mem_sphere_eq_minSphereValue {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hconn : G.Connected) (o : V) (r : ℕ) (ψ : V → ℝ) :
    ∃ v ∈ sphere G o r, ψ v = minSphereValue G o r ψ := by
  let hfin := finite_sphere hconn o r
  obtain ⟨v, hvS, hmin⟩ := hfin.toFinset.exists_min_image ψ
    (hfin.toFinset_nonempty.mpr (nonempty_sphere hconn o r))
  have hv : v ∈ sphere G o r := hfin.mem_toFinset.mp hvS
  refine ⟨v, hv, le_antisymm ?_ (csInf_le (hfin.image ψ).bddBelow ⟨v, hv, rfl⟩)⟩
  refine le_csInf ((nonempty_sphere hconn o r).image ψ) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hmin u (hfin.mem_toFinset.mpr hu)

/-- `minSphereValue G o r` is continuous on `V → ℝ`. -/
theorem continuous_minSphereValue {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hconn : G.Connected) (o : V) (r : ℕ) :
    Continuous (minSphereValue G o r) := by
  classical
  let hfin := finite_sphere hconn o r
  have heq : minSphereValue G o r = fun ψ : V → ℝ ↦
      hfin.toFinset.inf' (hfin.toFinset_nonempty.mpr (nonempty_sphere hconn o r)) ψ := by
    ext ψ
    obtain ⟨v, hv, hveq⟩ := exists_mem_sphere_eq_minSphereValue hconn o r ψ
    rw [← hveq]
    refine le_antisymm (Finset.le_inf' _ _ fun u hu ↦ ?_)
      (Finset.inf'_le ψ (hfin.mem_toFinset.mpr hv))
    rw [hveq]
    exact csInf_le (hfin.image ψ).bddBelow ⟨u, hfin.mem_toFinset.mp hu, rfl⟩
  rw [heq]
  have hcont_inf : ∀ (T : Finset V) (hT : T.Nonempty),
      Continuous (fun ψ : V → ℝ ↦ T.inf' hT ψ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
    | @insert a T ha ih =>
      intro _
      by_cases hT : T.Nonempty
      · have hins : (fun ψ : V → ℝ ↦ (insert a T).inf' (Finset.insert_nonempty a T) ψ) =
            fun ψ ↦ min (ψ a) (T.inf' hT ψ) := funext fun ψ ↦ Finset.inf'_insert hT (f := ψ)
        rw [hins]
        exact (continuous_apply a).min (ih hT)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        simpa using continuous_apply a
  exact hcont_inf hfin.toFinset (hfin.toFinset_nonempty.mpr (nonempty_sphere hconn o r))

private lemma continuous_spherePairing (S : Finset V) (ψ : V → ℝ) :
    Continuous (fun η : V → ℝ ↦ ∑ v ∈ S, η v * ψ v) := by
  fun_prop

private lemma continuous_spherePairing_right (S : Finset V) (η : V → ℝ) :
    Continuous (fun ψ : V → ℝ ↦ ∑ v ∈ S, η v * ψ v) := by
  fun_prop

private lemma convexOn_spherePairing (S : Finset V) (ψ : V → ℝ) (X : Set (V → ℝ))
    (hX : Convex ℝ X) :
    ConvexOn ℝ X (fun η : V → ℝ ↦ ∑ v ∈ S, η v * ψ v) := by
  refine ⟨hX, fun η₁ _ η₂ _ a b _ _ _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact le_rfl

private lemma concaveOn_spherePairing (S : Finset V) (η : V → ℝ) (Y : Set (V → ℝ))
    (hY : Convex ℝ Y) :
    ConcaveOn ℝ Y (fun ψ : V → ℝ ↦ ∑ v ∈ S, η v * ψ v) := by
  refine ⟨hY, fun ψ₁ _ ψ₂ _ a b _ _ _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_rfl

/-- `minSphereValue G o r ψ` equals the infimum of `∑_{v ∈ ∂B(o, r)} η(v) ψ(v)` over all
probability weights `η ∈ sphereProbWeights S_r`. -/
theorem minSphereValue_eq_sInf_sphereProbWeights {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hconn : G.Connected) (o : V) (r : ℕ) (ψ : V → ℝ) :
    minSphereValue G o r ψ =
      sInf ((fun η : V → ℝ ↦ ∑ v ∈ (finite_sphere hconn o r).toFinset, η v * ψ v) ''
        sphereProbWeights (finite_sphere hconn o r).toFinset) := by
  classical
  let S := (finite_sphere hconn o r).toFinset
  have hSne : S.Nonempty :=
    (finite_sphere hconn o r).toFinset_nonempty.mpr (nonempty_sphere hconn o r)
  have hYne := nonempty_sphereProbWeights hSne
  have hbdd : BddBelow ((fun η : V → ℝ ↦ ∑ v ∈ S, η v * ψ v) '' sphereProbWeights S) := by
    refine ⟨minSphereValue G o r ψ, ?_⟩
    rintro _ ⟨η, ⟨hnn, _, hsum⟩, rfl⟩
    calc minSphereValue G o r ψ
        = ∑ v ∈ S, η v * minSphereValue G o r ψ := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ S, η v * ψ v := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
          (csInf_le ((finite_sphere hconn o r).image ψ).bddBelow
            ⟨v, (finite_sphere hconn o r).mem_toFinset.mp hv, rfl⟩) (hnn v)
  refine le_antisymm (le_csInf (hYne.image _) ?_) ?_
  · rintro _ ⟨η, ⟨hnn, _, hsum⟩, rfl⟩
    calc minSphereValue G o r ψ
        = ∑ v ∈ S, η v * minSphereValue G o r ψ := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ S, η v * ψ v := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
          (csInf_le ((finite_sphere hconn o r).image ψ).bddBelow
            ⟨v, (finite_sphere hconn o r).mem_toFinset.mp hv, rfl⟩) (hnn v)
  · obtain ⟨v₀, hv₀, hveq⟩ := exists_mem_sphere_eq_minSphereValue hconn o r ψ
    have hv₀S : v₀ ∈ S := (finite_sphere hconn o r).mem_toFinset.mpr hv₀
    let η₀ : V → ℝ := Pi.single v₀ 1
    have hη₀ : η₀ ∈ sphereProbWeights S := by
      refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, by simp [η₀, hv₀S]⟩
      · by_cases h : v = v₀
        · subst h; simp [η₀]
        · simp [η₀, h]
      · have hne : v ≠ v₀ := fun h ↦ hv (h ▸ hv₀S)
        simp [η₀, hne]
    calc sInf ((fun η : V → ℝ ↦ ∑ v ∈ S, η v * ψ v) '' sphereProbWeights S)
        ≤ ∑ v ∈ S, η₀ v * ψ v := csInf_le hbdd ⟨η₀, hη₀, rfl⟩
      _ = ψ v₀ := by simp [η₀, Pi.single_apply, Finset.sum_ite_eq', hv₀S]
      _ = minSphereValue G o r ψ := hveq

/-- The maximin sphere potential value `M(r) = sup_{ψ ∈ Ψ} min_{v ∈ ∂B(o, r)} ψ(v)`. -/
noncomputable def maxMinSpherePotential (G : SimpleGraph V) (c : V → V → ℝ≥0) (o : V)
    (r : ℕ) : ℝ :=
  sSup ((minSphereValue G o r) '' potentialSet c o)

theorem maxMinSpherePotential_def (G : SimpleGraph V) (c : V → V → ℝ≥0) (o : V) (r : ℕ) :
    maxMinSpherePotential G c o r = sSup ((minSphereValue G o r) '' potentialSet c o) := by
  rfl

/-- On an infinite connected locally finite recurrent network, there exists a network potential
`ψ ∈ potentialSet c o` attaining `minSphereValue G o r ψ = maxMinSpherePotential G c o r`. -/
theorem exists_isNetworkPotential_minSphereValue_eq_maxMin [Countable V] [Infinite V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} {o : V} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hrec : (infConductanceKernel c).IsRecurrent o) (r : ℕ) :
    ∃ ψ ∈ potentialSet c o, minSphereValue G o r ψ = maxMinSpherePotential G c o r := by
  obtain ⟨ψStar, hψStar, hmax⟩ := (isCompact_potentialSet hconn hc o).exists_isMaxOn
    (nonempty_potentialSet hconn hc hrec) (continuous_minSphereValue hconn o r).continuousOn
  refine ⟨ψStar, hψStar, le_antisymm ?_ ?_⟩
  · exact le_csSup ((isCompact_potentialSet hconn hc o).image
      (continuous_minSphereValue hconn o r)).bddAbove ⟨ψStar, hψStar, rfl⟩
  · refine csSup_le ((nonempty_potentialSet hconn hc hrec).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hmax hψ

/-- **Radial monotonicity (`\label{remark:MR}`)**: `r ↦ maxMinSpherePotential G c o r` is
nondecreasing for `0 < r₁ ≤ r₂`. -/
theorem maxMinSpherePotential_mono [Countable V] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}
    {o : V} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hrec : (infConductanceKernel c).IsRecurrent o) {r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    (hle : r₁ ≤ r₂) :
    maxMinSpherePotential G c o r₁ ≤ maxMinSpherePotential G c o r₂ := by
  obtain ⟨ψ₁, hψ₁, h1_eq⟩ := exists_isNetworkPotential_minSphereValue_eq_maxMin hconn hc hrec r₁
  rw [← h1_eq]
  calc minSphereValue G o r₁ ψ₁
      ≤ minSphereValue G o r₂ ψ₁ :=
        sInf_sphere_mono hconn hc hrec (mem_potentialSet.mp hψ₁) hr₁ hle
    _ ≤ maxMinSpherePotential G c o r₂ :=
        le_csSup ((isCompact_potentialSet hconn hc o).image
          (continuous_minSphereValue hconn o r₂)).bddAbove ⟨ψ₁, hψ₁, rfl⟩

/-- **Sion minimax extraction (`\label{eq:minmax}`)**: for every `r : ℕ`, there exists a probability
weight `η ∈ sphereProbWeights (finite_sphere hconn o r).toFinset` such that
`∑_{v ∈ ∂B(o, r)} η(v) ψ(v) ≤ maxMinSpherePotential G c o r` for every `ψ ∈ potentialSet c o`. -/
theorem exists_sphereProbWeights_forall_sum_le [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (o : V) (hconn : G.Connected) (hc : IsEdgeConductance G c) (r : ℕ) :
    ∃ η ∈ sphereProbWeights (finite_sphere hconn o r).toFinset,
      ∀ ψ ∈ potentialSet c o,
        ∑ v ∈ (finite_sphere hconn o r).toFinset, η v * ψ v ≤ maxMinSpherePotential G c o r := by
  classical
  let S := (finite_sphere hconn o r).toFinset
  have hSne : S.Nonempty :=
    (finite_sphere hconn o r).toFinset_nonempty.mpr (nonempty_sphere hconn o r)
  have hYne := nonempty_sphereProbWeights hSne
  have hYconv := convex_sphereProbWeights S
  have hYcomp := isCompact_sphereProbWeights S
  have hXconv := convex_potentialSet hc.isLocallyFiniteConductance o
  let L : (V → ℝ) → (V → ℝ) → ℝ := fun ψ η ↦ -(∑ v ∈ S, η v * ψ v)
  have hswap := Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
    (X := potentialSet c o) (Y := sphereProbWeights S) (L := L)
    (c := -maxMinSpherePotential G c o r) hYne hYconv hYcomp
    (fun η _ ↦ (continuous_spherePairing_right S η).neg.continuousOn)
    (fun η _ ↦ (concaveOn_spherePairing S η (potentialSet c o) hXconv).neg)
    (fun ψ _ ↦ (continuous_spherePairing S ψ).neg.continuousOn)
    (fun ψ _ ↦ (convexOn_spherePairing S ψ (sphereProbWeights S) hYconv).neg)
  have hforall : ∀ ψ ∈ potentialSet c o, ∃ η ∈ sphereProbWeights S,
      -maxMinSpherePotential G c o r ≤ L ψ η := by
    intro ψ hψ
    have hleM : minSphereValue G o r ψ ≤ maxMinSpherePotential G c o r :=
      le_csSup ((isCompact_potentialSet hconn hc o).image
        (continuous_minSphereValue hconn o r)).bddAbove ⟨ψ, hψ, rfl⟩
    obtain ⟨v₀, hv₀, hveq⟩ := exists_mem_sphere_eq_minSphereValue hconn o r ψ
    have hv₀S : v₀ ∈ S := (finite_sphere hconn o r).mem_toFinset.mpr hv₀
    let η₀ : V → ℝ := Pi.single v₀ 1
    have hη₀ : η₀ ∈ sphereProbWeights S := by
      refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, by simp [η₀, hv₀S]⟩
      · by_cases h : v = v₀
        · subst h; simp [η₀]
        · simp [η₀, h]
      · have hne : v ≠ v₀ := fun h ↦ hv (h ▸ hv₀S)
        simp [η₀, hne]
    refine ⟨η₀, hη₀, ?_⟩
    have hL : L ψ η₀ = -ψ v₀ := by simp [L, η₀, Pi.single_apply, Finset.sum_ite_eq', hv₀S]
    rw [hL, hveq]
    exact neg_le_neg hleM
  obtain ⟨ηStar, hηStar, hbound⟩ := hswap.mp hforall
  exact ⟨ηStar, hηStar, fun ψ hψ ↦ neg_le_neg_iff.mp (hbound ψ hψ)⟩

/-- **Sion minimax equality (`\label{eq:minmax}`)**: for every `r : ℕ`,
`maxMinSpherePotential G c o r = min_{η ∈ Υ_r} max_{ψ ∈ Ψ} ∑_{v ∈ ∂B(o, r)} η(v) ψ(v)` in
`EReal`. -/
theorem maxMinSpherePotential_eq_minMax [Countable V] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}
    {o : V} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hrec : (infConductanceKernel c).IsRecurrent o) (r : ℕ) :
    ((maxMinSpherePotential G c o r : ℝ) : EReal) =
      ⨅ η ∈ sphereProbWeights (finite_sphere hconn o r).toFinset,
        ⨆ ψ ∈ potentialSet c o,
          ((∑ v ∈ (finite_sphere hconn o r).toFinset, η v * ψ v : ℝ) : EReal) := by
  let S := (finite_sphere hconn o r).toFinset
  obtain ⟨ψStar, hψStar, hmax_eq⟩ :=
    exists_isNetworkPotential_minSphereValue_eq_maxMin hconn hc hrec r
  obtain ⟨ηStar, hηStar, hmin_le⟩ :=
    exists_sphereProbWeights_forall_sum_le o hconn hc r
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun η ⟨hnn, _, hsum⟩ ↦ ?_
    refine le_trans ?_ (le_iSup₂_of_le ψStar hψStar le_rfl)
    rw [EReal.coe_le_coe_iff, ← hmax_eq]
    calc minSphereValue G o r ψStar
        = ∑ v ∈ S, η v * minSphereValue G o r ψStar := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ S, η v * ψStar v := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
          (csInf_le ((finite_sphere hconn o r).image ψStar).bddBelow
            ⟨v, (finite_sphere hconn o r).mem_toFinset.mp hv, rfl⟩) (hnn v)
  · refine (iInf₂_le ηStar hηStar).trans ?_
    refine iSup₂_le fun ψ hψ ↦ EReal.coe_le_coe_iff.mpr (hmin_le ψ hψ)

end MinimaxSetup

/-! ### Lemma 3.1 (`\label{lem:key}`) and Theorem 1 (`\label{conj:main}`) -/

section MainResults

variable {V : Type*} [Countable V] [Infinite V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

omit [Countable V] [Infinite V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma continuous_discreteLaplacian_of_edge (hc : IsEdgeConductance G c) (v : V) :
    Continuous (fun h : V → ℝ ↦ discreteLaplacian c h v) := by
  have heq : (fun h : V → ℝ ↦ discreteLaplacian c h v) = fun h ↦ ∑ x ∈ G.neighborFinset v,
      (c v x : ℝ) * (h x - h v) := funext fun h ↦ hc.discreteLaplacian_eq_sum h v
  rw [heq]
  fun_prop

omit [Infinite V] in
private lemma discreteLaplacian_greenDensityMixture (hc : IsEdgeConductance G c) (o : V)
    (S : Finset V) (η : V → ℝ) (x : V) :
    discreteLaplacian c (greenDensityMixture c o S η) x =
      ∑ v ∈ S, η v * discreteLaplacian c (fun z ↦ greenDensity c o z v) x := by
  rw [hc.discreteLaplacian_eq_sum]
  simp_rw [greenDensityMixture_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hc.discreteLaplacian_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- **Lemma 3.1 (`\label{lem:key}`)**: on any infinite connected locally finite recurrent network
`(G, c, o)`, `maxMinSpherePotential G c o r → ∞` as `r → ∞`. -/
theorem tendsto_maxMinSpherePotential_atTop {o : V} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o) :
    Tendsto (maxMinSpherePotential G c o) atTop atTop := by
  by_contra hnot
  have hmono : ∀ {r₁ r₂ : ℕ}, 0 < r₁ → r₁ ≤ r₂ →
      maxMinSpherePotential G c o r₁ ≤ maxMinSpherePotential G c o r₂ :=
    fun hr₁ hle ↦ maxMinSpherePotential_mono hconn hc hrec hr₁ hle
  obtain ⟨C, hC_pos, hC_bound⟩ : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      maxMinSpherePotential G c o r ≤ C := by
    rw [Filter.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    rw [Filter.frequently_atTop] at hB
    refine ⟨max B 1, by positivity, fun r hr ↦ ?_⟩
    obtain ⟨r', hrr', hlt⟩ := hB r
    exact (hmono hr hrr').trans (hlt.le.trans (le_max_left B 1))
  let η : ℕ → V → ℝ := fun r ↦
    Classical.choose (exists_sphereProbWeights_forall_sum_le o hconn hc r)
  have hη_mem : ∀ r : ℕ, η r ∈ sphereProbWeights (finite_sphere hconn o r).toFinset := fun r ↦
    (Classical.choose_spec (exists_sphereProbWeights_forall_sum_le o hconn hc r)).1
  have hη_bound : ∀ (r : ℕ) (ψ : V → ℝ), ψ ∈ potentialSet c o →
      ∑ v ∈ (finite_sphere hconn o r).toFinset, η r v * ψ v ≤ maxMinSpherePotential G c o r :=
    fun r ψ hψ ↦
      (Classical.choose_spec (exists_sphereProbWeights_forall_sum_le o hconn hc r)).2 ψ hψ
  let g : ℕ → V → ℝ := fun n x ↦
    greenDensityMixture c o (finite_sphere hconn o (n + 1)).toFinset (η (n + 1)) x
  let B : V → ℝ := fun x ↦ Classical.choose (bddAbove_range_greenDensity hconn hc o x)
  have hB : ∀ x y : V, greenDensity c o x y ≤ B x := fun x y ↦
    Classical.choose_spec (bddAbove_range_greenDensity hconn hc o x) ⟨y, rfl⟩
  let K : Set (V → ℝ) := Set.univ.pi fun x : V ↦ Set.Icc (0 : ℝ) (B x)
  have hg_mem_K : ∀ n : ℕ, g n ∈ K := fun n x _ ↦ by
    obtain ⟨hnn, _, hsum⟩ := hη_mem (n + 1)
    dsimp only [g]
    rw [greenDensityMixture_def]
    refine ⟨Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn v) (greenDensity_nonneg c o x v), ?_⟩
    calc ∑ v ∈ (finite_sphere hconn o (n + 1)).toFinset, η (n + 1) v * greenDensity c o x v
        ≤ ∑ v ∈ (finite_sphere hconn o (n + 1)).toFinset, η (n + 1) v * B x :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hB x v) (hnn v)
      _ = B x := by rw [← Finset.sum_mul, hsum, one_mul]
  obtain ⟨h, hK, φ, hφ, htend⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact K)
    |>.isSeqCompact hg_mem_K
  have hh_pot : IsNetworkPotential c o h := by
    refine isNetworkPotential_iff.mpr ⟨fun v ↦ (hK v trivial).1, ?_, ?_, fun v hv ↦ ?_⟩
    · refine tendsto_nhds_unique (((continuous_apply o).tendsto h).comp htend) ?_
      have heq : (fun n ↦ g (φ n) o) = fun _ ↦ 0 := funext fun n ↦ by
        simp [g, greenDensityMixture_def]
      change Tendsto (fun n ↦ g (φ n) o) atTop (nhds 0)
      rw [heq]
      exact tendsto_const_nhds
    · refine tendsto_nhds_unique
        (((continuous_discreteLaplacian_of_edge hc o).tendsto h).comp htend) ?_
      have heq : (fun n ↦ discreteLaplacian c (g (φ n)) o) = fun _ ↦ 1 := funext fun n ↦ by
        dsimp only [g]
        rw [discreteLaplacian_greenDensityMixture hc]
        obtain ⟨_, _, hsum⟩ := hη_mem (φ n + 1)
        have hterm : ∀ v ∈ (finite_sphere hconn o (φ n + 1)).toFinset,
            η (φ n + 1) v * discreteLaplacian c (fun z ↦ greenDensity c o z v) o =
              η (φ n + 1) v := fun v hv ↦ by
          have hdv : G.dist o v = φ n + 1 :=
            mem_sphere.mp ((finite_sphere hconn o (φ n + 1)).mem_toFinset.mp hv)
          have hne : o ≠ v := fun hov ↦ by rw [← hov, SimpleGraph.dist_self] at hdv; omega
          have hdip := (isDipole_iff.mp (isDipole_greenDensity hconn hc hrec v)).2.2 o
          rw [ite_eq_left rfl, ite_eq_right hne, sub_zero] at hdip
          rw [hdip, mul_one]
        rw [Finset.sum_congr rfl hterm, hsum]
      change Tendsto (fun n ↦ discreteLaplacian c (g (φ n)) o) atTop (nhds 1)
      rw [heq]
      exact tendsto_const_nhds
    · refine tendsto_nhds_unique
        (((continuous_discreteLaplacian_of_edge hc v).tendsto h).comp htend)
        (tendsto_const_nhds.congr' ?_)
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨G.dist o v, fun n hn ↦ ?_⟩
      dsimp only [Function.comp, g]
      rw [discreteLaplacian_greenDensityMixture hc]
      symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hdu : G.dist o u = φ n + 1 :=
        mem_sphere.mp ((finite_sphere hconn o (φ n + 1)).mem_toFinset.mp hu)
      have hphin := hn.trans (hφ.id_le n)
      have hne : v ≠ u := fun hvu ↦ by rw [← hvu] at hdu; omega
      have hdip := (isDipole_iff.mp (isDipole_greenDensity hconn hc hrec u)).2.2 v
      rw [ite_eq_right hv, ite_eq_right hne, sub_self] at hdip
      rw [hdip, mul_zero]
  let rSeq : ℕ → ℕ := fun n ↦ φ n + 1
  have hrSeq : Tendsto rSeq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right (φ n) 1) hφ.tendsto_atTop
  let ηSeq : ℕ → V → ℝ := fun n ↦ η (φ n + 1)
  have hmix : ∀ x : V, Tendsto (fun n ↦ greenDensityMixture c o
      (finite_sphere hconn o (rSeq n)).toFinset (ηSeq n) x) atTop (nhds (h x)) := fun x ↦
    ((continuous_apply x).tendsto h).comp htend
  have hm_pos : 0 < 2 * C := by positivity
  obtain ⟨ℓ, hℓ_pos, hliminf⟩ := exists_step_le_liminf_sum_sphere_cond_prob_potential_ge
    hconn hc hrec hh_pot hrSeq hmix hm_pos
  let Po := markovChainLaw (Measure.dirac o) (infConductanceKernel c)
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (∑ v ∈ (finite_sphere hconn o (rSeq n)).toFinset,
        ηSeq n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
          hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
          {ω : ℕ → V | 2 * (2 * C) ≤ h (ω ℓ)}) ≤ 1 / 4 := by
    filter_upwards [(tendsto_atTop.mp hrSeq) (ℓ + 1)] with n hrn
    obtain ⟨hnn, _, _⟩ := hη_mem (rSeq n)
    have hterm_le : ∀ v ∈ (finite_sphere hconn o (rSeq n)).toFinset,
        ηSeq n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
          hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
          {ω : ℕ → V | 2 * (2 * C) ≤ h (ω ℓ)} ≤
          ηSeq n v * (h v / (2 * (2 * C))) := fun v hv ↦ by
      have hdv : G.dist o v = rSeq n :=
        mem_sphere.mp ((finite_sphere hconn o (rSeq n)).mem_toFinset.mp hv)
      have hvo : v ≠ o := fun hvo ↦ by rw [hvo, SimpleGraph.dist_self] at hdv; omega
      exact mul_le_mul_of_nonneg_left
        (cond_prob_potential_ge_le_div hconn hc hrec hh_pot hvo (by positivity) hℓ_pos (by omega))
        (hnn v)
    calc ∑ v ∈ (finite_sphere hconn o (rSeq n)).toFinset,
          ηSeq n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
            hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
            {ω : ℕ → V | 2 * (2 * C) ≤ h (ω ℓ)}
        ≤ ∑ v ∈ (finite_sphere hconn o (rSeq n)).toFinset,
            ηSeq n v * (h v / (2 * (2 * C))) := Finset.sum_le_sum hterm_le
      _ = (∑ v ∈ (finite_sphere hconn o (rSeq n)).toFinset, ηSeq n v * h v) / (2 * (2 * C)) := by
          simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
      _ ≤ maxMinSpherePotential G c o (rSeq n) / (2 * (2 * C)) :=
          div_le_div_of_nonneg_right (hη_bound (rSeq n) h (mem_potentialSet.mpr hh_pot))
            (by positivity)
      _ ≤ C / (2 * (2 * C)) :=
          div_le_div_of_nonneg_right (hC_bound (rSeq n) (by dsimp [rSeq]; omega)) (by positivity)
      _ = 1 / 4 := by field_simp [hC_pos.ne']; norm_num
  have hliminf_le : liminf (fun n ↦ ∑ v ∈ (finite_sphere hconn o (rSeq n)).toFinset,
      ηSeq n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
        hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
        {ω : ℕ → V | 2 * (2 * C) ≤ h (ω ℓ)}) atTop ≤ 1 / 4 :=
    liminf_le_of_le
      (Filter.isBoundedUnder_of ⟨0, fun n : ℕ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg ((hη_mem (rSeq n)).1 v) measureReal_nonneg⟩)
      fun b hb ↦ by
        obtain ⟨n, hbn, hn4⟩ := (hb.and hev_le).exists
        exact hbn.trans hn4
  linarith

/-- **Theorem 1 (`\label{conj:main}`)**: every infinite connected locally finite recurrent
conductance network `(G, c, o)` admits a network potential `h : V → ℝ` tending to infinity
(`TendstoInfty h`). -/
theorem exists_isNetworkPotential_tendstoInfty {o : V} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o) :
    ∃ h : V → ℝ, IsNetworkPotential c o h ∧ TendstoInfty h := by
  have htend := tendsto_maxMinSpherePotential_atTop hconn hc hrec
  have hex_r : ∀ n : ℕ, ∃ r : ℕ, 0 < r ∧
      ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 1)) ≤ maxMinSpherePotential G c o r := fun n ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_atTop.mp htend) ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 1)))
    exact ⟨N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩
  let r : ℕ → ℕ := fun n ↦ Classical.choose (hex_r n)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ (Classical.choose_spec (hex_r n)).1
  have hr_ge : ∀ n : ℕ, ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 1)) ≤ maxMinSpherePotential G c o (r n) :=
    fun n ↦ (Classical.choose_spec (hex_r n)).2
  let ψ : ℕ → V → ℝ := fun n ↦
    Classical.choose (exists_isNetworkPotential_minSphereValue_eq_maxMin hconn hc hrec (r n))
  have hψ_mem : ∀ n : ℕ, ψ n ∈ potentialSet c o := fun n ↦
    (Classical.choose_spec
      (exists_isNetworkPotential_minSphereValue_eq_maxMin hconn hc hrec (r n))).1
  have hψ_min : ∀ n : ℕ, minSphereValue G o (r n) (ψ n) = maxMinSpherePotential G c o (r n) :=
    fun n ↦
      (Classical.choose_spec
        (exists_isNetworkPotential_minSphereValue_eq_maxMin hconn hc hrec (r n))).2
  let B : V → ℝ := fun x ↦ Classical.choose ((isCompact_potentialSet hconn hc o).bddAbove_image
    (continuous_apply x).continuousOn)
  have hB : ∀ (n : ℕ) (x : V), ψ n x ≤ B x := fun n x ↦
    Classical.choose_spec ((isCompact_potentialSet hconn hc o).bddAbove_image
      (continuous_apply x).continuousOn) ⟨ψ n, hψ_mem n, rfl⟩
  have hgeom_summ : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have hbase : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff 1).mpr hbase
  have hgeom_tsum : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
    have h0 := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
      |>.tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h0
    norm_num at h0
    linarith
  have hsumm : ∀ x : V, Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ψ n x) := fun x ↦
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) ((mem_potentialSet.mp (hψ_mem n)).nonneg x))
      (fun n ↦ mul_le_mul_of_nonneg_left (hB n x) (by positivity))
      (hgeom_summ.mul_right (B x))
  let h : V → ℝ := fun x ↦ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * ψ n x
  let S : ℕ → V → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (n + 1) * ψ n x
  have htend_S : Tendsto S atTop (nhds h) :=
    tendsto_pi_nhds.mpr fun x ↦ (hsumm x).tendsto_sum_tsum_nat
  refine ⟨h, ?_, ?_⟩
  · refine isNetworkPotential_iff.mpr ⟨fun x ↦ tsum_nonneg fun n ↦
        mul_nonneg (by positivity) ((mem_potentialSet.mp (hψ_mem n)).nonneg x), ?_, ?_,
        fun v hv ↦ ?_⟩
    · simp [h, fun n ↦ (mem_potentialSet.mp (hψ_mem n)).apply_root]
    · refine tendsto_nhds_unique
        (((continuous_discreteLaplacian_of_edge hc o).tendsto h).comp htend_S) ?_
      have heq : (fun N ↦ discreteLaplacian c (S N) o) =
          fun N ↦ ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (n + 1) := funext fun N ↦ by
        dsimp only [S]
        rw [hc.discreteLaplacian_eq_sum]
        simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hlap := (mem_potentialSet.mp (hψ_mem n)).discreteLaplacian_root
        rw [hc.discreteLaplacian_eq_sum] at hlap
        calc ∑ x ∈ G.neighborFinset o,
              (c o x : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 1) * ψ n x - (2 : ℝ)⁻¹ ^ (n + 1) * ψ n o)
            = (2 : ℝ)⁻¹ ^ (n + 1) * ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * (ψ n x - ψ n o) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ = (2 : ℝ)⁻¹ ^ (n + 1) := by rw [hlap, mul_one]
      change Tendsto (fun N ↦ discreteLaplacian c (S N) o) atTop (nhds 1)
      rw [heq, ← hgeom_tsum]
      exact hgeom_summ.tendsto_sum_tsum_nat
    · refine tendsto_nhds_unique
        (((continuous_discreteLaplacian_of_edge hc v).tendsto h).comp htend_S)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_))
      symm
      dsimp only [Function.comp, S]
      rw [hc.discreteLaplacian_eq_sum]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hlap := (mem_potentialSet.mp (hψ_mem n)).discreteLaplacian_of_ne hv
      rw [hc.discreteLaplacian_eq_sum] at hlap
      calc ∑ x ∈ G.neighborFinset v,
            (c v x : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 1) * ψ n x - (2 : ℝ)⁻¹ ^ (n + 1) * ψ n v)
          = (2 : ℝ)⁻¹ ^ (n + 1) * ∑ x ∈ G.neighborFinset v, (c v x : ℝ) * (ψ n x - ψ n v) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 0 := by rw [hlap, mul_zero]
  · rw [tendstoInfty_iff]
    intro M _
    obtain ⟨N, hNM⟩ := exists_nat_gt M
    refine (finite_ball_nat hconn o (r N)).subset fun w hw ↦ by_contra fun hball ↦ ?_
    rw [Set.mem_ofPred_eq] at hw
    have hle_w : minSphereValue G o (r N) (ψ N) ≤ ψ N w :=
      sInf_sphere_le_of_notMem_ball hconn hc hrec (mem_potentialSet.mp (hψ_mem N)) (hr_pos N) hball
    have hterm_le : (2 : ℝ)⁻¹ ^ (N + 1) * ψ N w ≤ h w :=
      (hsumm w).le_tsum N fun m _ ↦
        mul_nonneg (by positivity) ((mem_potentialSet.mp (hψ_mem m)).nonneg w)
    have hpos_pow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 1) := by positivity
    have hgt : M < h w := calc
      M < (N : ℝ) + 1 := hNM.trans (lt_add_one (N : ℝ))
      _ = (2 : ℝ)⁻¹ ^ (N + 1) * (((N : ℝ) + 1) * (2 : ℝ) ^ (N + 1)) := by
          rw [inv_pow]
          field_simp
      _ ≤ (2 : ℝ)⁻¹ ^ (N + 1) * ψ N w :=
          mul_le_mul_of_nonneg_left ((hr_ge N).trans ((hψ_min N).symm.trans_le hle_w)) hpos_pow.le
      _ ≤ h w := hterm_le
    linarith

/-- **Repaired uniqueness remark (`PotentialKernel.tex:304`)**: on an infinite connected locally
finite *recurrent* network `(G, c, o)`, if the network potential is unique, then it automatically
tends to infinity. (See `exists_unique_isNetworkPotential_and_not_tendstoInfty_natExp` in
`Defs.lean` for a transient counterexample when recurrence is omitted.) -/
theorem tendstoInfty_of_unique_isNetworkPotential_of_isRecurrent {o : V} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (huniq : ∃! h : V → ℝ, IsNetworkPotential c o h) :
    ∀ h : V → ℝ, IsNetworkPotential c o h → TendstoInfty h := by
  obtain ⟨h₀, hh₀, hinf₀⟩ := exists_isNetworkPotential_tendstoInfty hconn hc hrec
  intro h hh
  have heq : h = h₀ := huniq.unique hh hh₀
  exact heq ▸ hinf₀

/-- **Joint intended-domain non-vacuity witness**: on the infinite two-sided integer lattice line
`SimpleGraph.intLineGraph` with unit edge conductances `intUnitConductance` rooted at `0 : ℤ`,
every hypothesis of Theorem 1 (`exists_isNetworkPotential_tendstoInfty`) is jointly satisfied, and
`∃ h, IsNetworkPotential intUnitConductance (0 : ℤ) h ∧ TendstoInfty h` holds non-vacuously. -/
theorem joint_main_theorem_witness_int :
    SimpleGraph.intLineGraph.Connected ∧
      IsEdgeConductance SimpleGraph.intLineGraph intUnitConductance ∧
      (infConductanceKernel intUnitConductance).IsRecurrent (0 : ℤ) ∧
      ∃ h : ℤ → ℝ, IsNetworkPotential intUnitConductance (0 : ℤ) h ∧ TendstoInfty h :=
  ⟨SimpleGraph.connected_intLineGraph,
    isEdgeConductance_intUnitConductance,
    isRecurrent_intUnitConductance,
    exists_isNetworkPotential_tendstoInfty
      SimpleGraph.connected_intLineGraph
      isEdgeConductance_intUnitConductance
      isRecurrent_intUnitConductance⟩

end MainResults

end Papers.arxiv_2502_17285

end
