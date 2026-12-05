module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2509_02487.SphereGeodesics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Star-Shaped Obstacle Feedback Control, Lipschitz Regularity, and Forward Invariance

Feedback control design, continuity and Lipschitz regularity (Remark 3 and Lemma 5), and
tangent-cone and trajectory forward invariance of the eroded free space `M₀` (Lemma 4) on
`Metric.sphere (0 : E) 1` for `arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».StarControlParams`,
  `Papers.«arxiv-2509.02487».starIndividualControl`,
  `Papers.«arxiv-2509.02487».starControl`,
  `Papers.«arxiv-2509.02487».starControlAmbient`,
  `Papers.«arxiv-2509.02487».starVectorFieldAmbient`: star-shaped obstacle control parameters,
  feedback law (Eqs. (23)–(24)), and globally Lipschitz ambient extensions.
* `Papers.«arxiv-2509.02487».continuousOn_starControl`,
  `Papers.«arxiv-2509.02487».lipschitzWith_starVectorFieldAmbient`,
  `Papers.«arxiv-2509.02487».lipschitzOnWith_starVectorField`: Remark 3 and Lemma 5.
* `Papers.«arxiv-2509.02487».star_tangentCone_erodedFreeSpace`,
  `Papers.«arxiv-2509.02487».star_forwardInvariant_erodedFreeSpace`: Lemma 4 (tangent-cone
  condition and forward invariance of `M₀`).

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Sections 5.1, 5.2, and
Appendices A.4–A.5: `\label{n-sphere-control-law}` (`starControl`),
`\label{individual_control_input_vector_design}` (`starIndividualControl`), Remark 3
(`continuousOn_starControl`), `\label{lemma:n-sphere-forward-invariance}`
(`star_tangentCone_erodedFreeSpace`, `star_forwardInvariant_erodedFreeSpace`), and
`\label{lemma:lipschitz_continuity}` (`lipschitzWith_starVectorFieldAmbient`,
`lipschitzOnWith_starVectorField`).
-/

public section

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_02487

/-! ### Star-Shaped Obstacle Control Parameters and Feedback Law -/

section ControlDefinition

/-- Parameters for the star-shaped obstacle avoidance feedback control law (Eqs. (23)–(24)) on
`Metric.sphere (0 : E) 1` indexed by `ι`. -/
structure StarControlParams (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) where
  /-- Desired equilibrium point `x_d ∈ 𝕊^n`. -/
  xd : sphere (0 : E) 1
  /-- Family of closed star-shaped unsafe obstacle sets `U_i ⊂ 𝕊^n`. -/
  U : ι → Set (sphere (0 : E) 1)
  hU_closed : ∀ i, IsClosed (U i)
  /-- Star center `g_i ∈ σ(U_i) ∩ U_i°` for each obstacle. -/
  g : ι → sphere (0 : E) 1
  hg_star : ∀ i, g i ∈ starCenterSet (U i) ∩ interior (U i)
  hg_ne_neg_xd : ∀ i, g i ≠ -xd
  /-- Angular separation margin `δ` in `NonOverlappingConstraints`. -/
  δ : ℝ
  hnonOverlap : NonOverlappingConstraints U δ
  /-- Dilation radius `ε ∈ (0, 1 - cos δ)` defining `N_ε(U_i)` and `M_ε`. -/
  ε : ℝ
  hε_pos : 0 < ε
  hε_delta : ε < 1 - Real.cos δ
  hxd_safe : xd ∉ dilation ε (combinedUnsafeSet U)
  /-- Positive feedback gain `k₁ > 0`. -/
  k₁ : ℝ
  hk₁ : 0 < k₁
  /-- Positive repulsive gain parameter `κ > 0`. -/
  κ : ℝ
  hκ : 0 < κ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

namespace StarControlParams

/-- Every obstacle `P.U i` is nonempty because `P.g i ∈ P.U i`. -/
theorem unsafe_nonempty (P : StarControlParams E ι) (i : ι) : (P.U i).Nonempty :=
  ⟨P.g i, (P.hg_star i).1.1⟩

/-- The target `P.xd` lies outside every obstacle `P.U i`. -/
theorem xd_notMem_unsafe (P : StarControlParams E ι) (i : ι) : P.xd ∉ P.U i := by
  intro hmem; apply P.hxd_safe
  refine ⟨⟨P.xd, mem_combinedUnsafeSet.2 ⟨i, hmem⟩⟩, ?_⟩
  exact (sphericalSetSep_le_of_mem (mem_combinedUnsafeSet.2 ⟨i, hmem⟩)).trans
    (by rw [sphericalSep_self P.xd.2]; exact P.hε_pos.le)

/-- Each star center `P.g i` is distinct from the target `P.xd`. -/
theorem g_ne_xd (P : StarControlParams E ι) (i : ι) : P.g i ≠ P.xd :=
  fun h ↦ P.xd_notMem_unsafe i (h ▸ (P.hg_star i).1.1)

end StarControlParams

/-- Individual star-shaped obstacle control vector `u_i(x)` from Eq. (24). -/
@[expose] noncomputable def starIndividualControl (P : StarControlParams E ι) (i : ι)
    (x : sphere (0 : E) 1) : E :=
  (sphericalSetSep x (P.U i) / P.ε) • (P.xd : E) -
    ((1 / P.κ) * (1 - sphericalSetSep x (P.U i) / P.ε)) • (P.g i : E)

theorem starIndividualControl_def (P : StarControlParams E ι) (i : ι) (x : sphere (0 : E) 1) :
    starIndividualControl P i x =
      (sphericalSetSep x (P.U i) / P.ε) • (P.xd : E) -
        ((1 / P.κ) * (1 - sphericalSetSep x (P.U i) / P.ε)) • (P.g i : E) := (rfl)

/-- Piecewise feedback control law `u(x)` on `sphere (0 : E) 1` from Eq. (23). -/
@[expose] noncomputable def starControl (P : StarControlParams E ι) (x : sphere (0 : E) 1) : E := by
  classical exact if h : ∃ i : ι, x ∈ pNeighborhood P.ε (P.U i) then
    P.k₁ • starIndividualControl P (Classical.choose h) x
  else P.k₁ • (P.xd : E)

theorem starControl_def (P : StarControlParams E ι) (x : sphere (0 : E) 1) :
    starControl P x = by
      classical exact if h : ∃ i : ι, x ∈ pNeighborhood P.ε (P.U i) then
        P.k₁ • starIndividualControl P (Classical.choose h) x
      else P.k₁ • (P.xd : E) := (rfl)

/-- If `x ∈ pNeighborhood P.ε (P.U i)`, then `starControl P x = P.k₁ • starIndividualControl P i x`.
-/
theorem starControl_eq_of_mem_pNeighborhood (P : StarControlParams E ι) {i : ι}
    {x : sphere (0 : E) 1} (hx : x ∈ pNeighborhood P.ε (P.U i)) :
    starControl P x = P.k₁ • starIndividualControl P i x := by
  classical
  have hex : ∃ j : ι, x ∈ pNeighborhood P.ε (P.U j) := ⟨i, hx⟩
  simp only [starControl_def, hex, ↓reduceDIte]
  have hij : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.1
      (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hne)
      (Classical.choose_spec hex).1 hx.1
  rw [hij]

/-- If `x ∉ pNeighborhood P.ε (P.U i)` for every `i`, then `starControl P x = P.k₁ • (P.xd : E)`.
-/
theorem starControl_eq_of_notMem_pNeighborhood (P : StarControlParams E ι) {x : sphere (0 : E) 1}
    (hx : ∀ i : ι, x ∉ pNeighborhood P.ε (P.U i)) :
    starControl P x = P.k₁ • (P.xd : E) := by
  classical
  have hnex : ¬ ∃ i : ι, x ∈ pNeighborhood P.ε (P.U i) := fun ⟨i, hi⟩ ↦ hx i hi
  simp only [starControl_def, hnex, ↓reduceDIte]

/-- On the obstacle boundary `x ∈ frontier (P.U i)`, `starControl P x` reduces to
`-(P.k₁ / P.κ) • (P.g i : E)` (Eq. (25)). -/
theorem starControl_eq_of_mem_frontier (P : StarControlParams E ι) {i : ι}
    {x : sphere (0 : E) 1} (hx : x ∈ frontier (P.U i)) :
    starControl P x = -(P.k₁ / P.κ) • (P.g i : E) := by
  have hsep0 : sphericalSetSep x (P.U i) = 0 := le_antisymm
    ((sphericalSetSep_le_of_mem ((P.hU_closed i).frontier_subset hx)).trans_eq
      (sphericalSep_self x.2)) (sphericalSetSep_nonneg x (P.unsafe_nonempty i))
  rw [starControl_eq_of_mem_pNeighborhood P ⟨⟨P.unsafe_nonempty i, hsep0 ▸ P.hε_pos.le⟩, hx.2⟩,
    starIndividualControl_def, hsep0]
  simp only [zero_div, zero_smul, sub_zero, zero_sub, neg_smul, smul_neg, smul_smul]; ring_nf

private noncomputable def margin (P : StarControlParams E ι) : ℝ :=
  (1 - Real.cos P.δ - P.ε) / 3

private lemma margin_pos (P : StarControlParams E ι) : 0 < margin P := by
  unfold margin; linarith [P.hε_delta]

private lemma margin_lt_one_third (P : StarControlParams E ι) : margin P < 1 / 3 := by
  have hcos0 : 0 ≤ Real.cos P.δ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [P.hnonOverlap.1, Real.pi_pos]) P.hnonOverlap.2.1
  unfold margin; linarith [P.hε_pos]

private lemma eps_add_two_margin_lt (P : StarControlParams E ι) :
    P.ε + 2 * margin P < 1 - Real.cos P.δ := by unfold margin; linarith [P.hε_delta]

private noncomputable def ambientSep (P : StarControlParams E ι) (i : ι) (x : E) : ℝ :=
  sInf ((fun a : sphere (0 : E) 1 ↦ 1 - ⟪x, (a : E)⟫) '' P.U i)

private lemma lipschitzWith_ambientSep (P : StarControlParams E ι) (i : ι) :
    LipschitzWith 1 (ambientSep P i) := lipschitzWith_sInf_sphericalSep (P.unsafe_nonempty i)

private noncomputable def radialBump (P : StarControlParams E ι) (x : E) : ℝ :=
  max 0 (1 - |‖x‖ - 1| / margin P)

private noncomputable def obsBump (P : StarControlParams E ι) (i : ι) (x : E) : ℝ :=
  min 1 (max 0 (1 - ambientSep P i x / P.ε))

private def IsActive (P : StarControlParams E ι) (i : ι) (x : E) : Prop :=
  |‖x‖ - 1| ≤ margin P ∧ ambientSep P i x ≤ P.ε

private lemma norm_sub_radialProjSphere_of_abs_le {x : E} {m : ℝ} (hm : m < 1 / 3)
    (hx : |‖x‖ - 1| ≤ m) :
    ∃ hx0 : x ≠ 0, ‖x - (radialProjSphere x hx0 : E)‖ ≤ m := by
  have hpos : 0 < ‖x‖ := by linarith [(abs_le.1 hx).1]
  refine ⟨norm_pos_iff.1 hpos, ?_⟩
  rw [coe_radialProjSphere, radialProj_apply,
    show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
  calc |1 - ‖x‖⁻¹| * ‖x‖ = |1 - ‖x‖⁻¹| * |‖x‖| := by rw [abs_of_pos hpos]
    _ = |(1 - ‖x‖⁻¹) * ‖x‖| := (abs_mul _ _).symm
    _ = |‖x‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne', abs_sub_comm]
    _ ≤ m := hx

private lemma sep_le_of_isActive (P : StarControlParams E ι) {i : ι} {x : E}
    (hx : IsActive P i x) :
    ∃ hx0 : x ≠ 0, sphericalSetSep (radialProjSphere x hx0) (P.U i) ≤ P.ε + margin P := by
  obtain ⟨hx0, hdist⟩ := norm_sub_radialProjSphere_of_abs_le (margin_lt_one_third P) hx.1
  have hlip := (lipschitzWith_ambientSep P i).dist_le_mul (radialProjSphere x hx0 : E) x
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev] at hlip
  refine ⟨hx0, ?_⟩; change ambientSep P i (radialProjSphere x hx0 : E) ≤ P.ε + margin P
  linarith [(abs_le.1 hlip).1, hx.2, hdist]

private lemma isActive_unique (P : StarControlParams E ι) {i j : ι} {x : E}
    (hi : IsActive P i x) (hj : IsActive P j x) : i = j := by
  by_contra hne
  obtain ⟨_, hsi⟩ := sep_le_of_isActive P hi; obtain ⟨_, hsj⟩ := sep_le_of_isActive P hj
  exact Set.disjoint_left.1
    (disjoint_dilation_of_nonOverlapping P.hnonOverlap (by linarith [P.hε_pos, margin_pos P])
      (by linarith [margin_pos P, eps_add_two_margin_lt P]) hne)
    ⟨P.unsafe_nonempty i, hsi⟩ ⟨P.unsafe_nonempty j, hsj⟩

private lemma margin_le_dist_of_isActive (P : StarControlParams E ι) {i j : ι} {x y : E}
    (hi : IsActive P i x) (hj : IsActive P j y) (hne : i ≠ j) :
    margin P ≤ dist x y := by
  by_contra! hlt
  obtain ⟨hx0, hsi⟩ := sep_le_of_isActive P hi
  have hxy : ambientSep P j x ≤ P.ε + margin P := by
    have hlip := (lipschitzWith_ambientSep P j).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    linarith [(abs_le.1 hlip).2, hj.2, hlt]
  have hsj : sphericalSetSep (radialProjSphere x hx0) (P.U j) ≤ P.ε + 2 * margin P := by
    obtain ⟨_, hdist⟩ := norm_sub_radialProjSphere_of_abs_le (margin_lt_one_third P) hi.1
    have hlip := (lipschitzWith_ambientSep P j).dist_le_mul (radialProjSphere x hx0 : E) x
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev] at hlip
    change ambientSep P j (radialProjSphere x hx0 : E) ≤ P.ε + 2 * margin P
    linarith [(abs_le.1 hlip).1, hdist, hxy]
  exact Set.disjoint_left.1
    (disjoint_dilation_of_nonOverlapping P.hnonOverlap (by linarith [P.hε_pos, margin_pos P])
      (eps_add_two_margin_lt P) hne) ⟨P.unsafe_nonempty i, by linarith [hsi, margin_pos P]⟩
    ⟨P.unsafe_nonempty j, hsj⟩

private noncomputable def branchControl (P : StarControlParams E ι) (i : ι) (x : E) : E :=
  P.k₁ • (P.xd : E) +
    (P.k₁ * radialBump P x * obsBump P i x) • (-(P.xd : E) - (1 / P.κ) • (P.g i : E))

private lemma branchControl_eq_default_of_not_isActive (P : StarControlParams E ι) {i : ι} {x : E}
    (h : ¬ IsActive P i x) : branchControl P i x = P.k₁ • (P.xd : E) := by
  simp only [IsActive, not_and_or, not_le] at h
  rcases h with hm | hs
  · simp [branchControl, radialBump,
      max_eq_left (sub_nonpos.2 ((one_le_div (margin_pos P)).2 hm.le))]
  · simp [branchControl, obsBump,
      max_eq_left (sub_nonpos.2 ((one_le_div P.hε_pos).2 hs.le))]

/-- Radial clamping `x ↦ if ‖x‖ ≤ 2 then x else (2 / ‖x‖) • x` used to ensure global Lipschitz
boundedness of `starVectorFieldAmbient` outside `Metric.sphere (0 : E) 1`. -/
@[expose] noncomputable def radialClamp (x : E) : E := if ‖x‖ ≤ 2 then x else (2 / ‖x‖) • x

theorem radialClamp_def (x : E) :
    radialClamp x = if ‖x‖ ≤ 2 then x else (2 / ‖x‖) • x := (rfl)

/-- Ambient extension of `starControl P` to all of `E`. -/
noncomputable def starControlAmbient (P : StarControlParams E ι) (x : E) : E := by
  classical exact if h : ∃ i : ι, IsActive P i x then
    branchControl P (Classical.choose h) x
  else P.k₁ • (P.xd : E)

/-- Ambient closed-loop vector field `x ↦ P(radialClamp x)(starControlAmbient P x)` on `E`. -/
noncomputable def starVectorFieldAmbient (P : StarControlParams E ι) (x : E) : E :=
  sphereProj (radialClamp x) (starControlAmbient P x)

theorem starVectorFieldAmbient_def (P : StarControlParams E ι) (x : E) :
    starVectorFieldAmbient P x = sphereProj (radialClamp x) (starControlAmbient P x) := (rfl)

/-- On `erodedFreeSpace 0 (combinedUnsafeSet P.U)`, `starControlAmbient P` agrees with
`starControl P`. -/
theorem starControlAmbient_coe (P : StarControlParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    starControlAmbient P (x : E) = starControl P x := by
  classical
  rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff] at hx
  have hrb : radialBump P (x : E) = 1 := by simp [radialBump, norm_eq_of_mem_sphere x]
  have habs : |‖(x : E)‖ - 1| ≤ margin P := by
    simp [norm_eq_of_mem_sphere x, (margin_pos P).le]
  by_cases hp : ∃ i : ι, x ∈ pNeighborhood P.ε (P.U i)
  · obtain ⟨i, hi⟩ := hp
    have hact : IsActive P i (x : E) := ⟨habs, hi.1.2⟩
    have hex : ∃ j : ι, IsActive P j (x : E) := ⟨i, hact⟩
    simp only [starControlAmbient, hex, ↓reduceDIte]
    rw [isActive_unique P (Classical.choose_spec hex) hact,
      starControl_eq_of_mem_pNeighborhood P hi]
    have hob : obsBump P i (x : E) = 1 - sphericalSetSep x (P.U i) / P.ε := by
      have h0 : 0 ≤ sphericalSetSep x (P.U i) := sphericalSetSep_nonneg x (P.unsafe_nonempty i)
      change min 1 (max 0 (1 - sphericalSetSep x (P.U i) / P.ε)) = _
      rw [max_eq_right (sub_nonneg.2 ((div_le_one P.hε_pos).2 hi.1.2)),
        min_eq_right (sub_le_self _ (div_nonneg h0 P.hε_pos.le))]
    simp only [branchControl, hrb, mul_one, hob, starIndividualControl_def, smul_sub, smul_neg]
    module
  · rw [starControl_eq_of_notMem_pNeighborhood P (fun i hi ↦ hp ⟨i, hi⟩)]
    simp only [starControlAmbient]; split_ifs with hex
    · set i := Classical.choose hex; have hact := Classical.choose_spec hex
      exact False.elim (hp ⟨i, ⟨P.unsafe_nonempty i, hact.2⟩,
        fun hi ↦ hx (interior_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) hi)⟩)
    · rfl

/-- On `erodedFreeSpace 0 (combinedUnsafeSet P.U)`, `starVectorFieldAmbient P` restricts to
`sphereProj (x : E) (starControl P x)`. -/
theorem starVectorFieldAmbient_coe (P : StarControlParams E ι) {x : sphere (0 : E) 1}
    (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    starVectorFieldAmbient P (x : E) = sphereProj (x : E) (starControl P x) := by
  have hrc : radialClamp (x : E) = (x : E) := by simp [radialClamp, norm_eq_of_mem_sphere x]
  rw [starVectorFieldAmbient_def, hrc, starControlAmbient_coe P hx]

end ControlDefinition

/-! ### Continuity and Global/Local Lipschitz Regularity (Remark 3 & Lemma 5) -/

section LipschitzAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private lemma radialBump_mem_Icc (P : StarControlParams E ι) (x : E) :
    radialBump P x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _)
    (margin_pos P).le))⟩

private lemma obsBump_mem_Icc (P : StarControlParams E ι) (i : ι) (x : E) :
    obsBump P i x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma lipschitzWith_max0_sub_div {α : Type*} [PseudoMetricSpace α] {f : α → ℝ}
    {c : ℝ} (hc : 0 < c) (hf : LipschitzWith 1 f) :
    LipschitzWith (Real.toNNReal c⁻¹) (fun x ↦ max 0 (1 - f x / c)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hc.le)]
  have hmax : |max (0 : ℝ) (1 - f x / c) - max 0 (1 - f y / c)| ≤
      |(1 - f x / c) - (1 - f y / c)| := by
    rcases le_total 0 (1 - f x / c) with hx | hx <;> rcases le_total 0 (1 - f y / c) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left hx, max_eq_left hy]
  have h2 : |(1 - f x / c) - (1 - f y / c)| = c⁻¹ * dist (f x) (f y) := by
    rw [show (1 - f x / c) - (1 - f y / c) = c⁻¹ * (f y - f x) by ring,
      abs_mul, abs_of_pos (inv_pos.2 hc), Real.dist_eq, abs_sub_comm]
  have h3 := hf.dist_le_mul x y; simp only [NNReal.coe_one, one_mul] at h3
  exact hmax.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hc.le))

private lemma lipschitzWith_radialBump (P : StarControlParams E ι) :
    LipschitzWith (Real.toNNReal (margin P)⁻¹) (radialBump P) :=
  lipschitzWith_max0_sub_div (margin_pos P) <| LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (abs_abs_sub_abs_le _ _).trans
      (by rw [show (‖x‖ - 1) - (‖y‖ - 1) = ‖x‖ - ‖y‖ by ring]; exact abs_norm_sub_norm_le x y)

private lemma lipschitzWith_obsBump (P : StarControlParams E ι) (i : ι) :
    LipschitzWith (Real.toNNReal P.ε⁻¹) (obsBump P i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, obsBump, obsBump]
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.2 hb),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.2 ha),
          abs_of_nonpos (by linarith)]; linarith
      · simp [min_eq_right ha, min_eq_right hb]
    exact (hmin _ _).trans
      ((lipschitzWith_max0_sub_div P.hε_pos (lipschitzWith_ambientSep P i)).dist_le_mul x y)

private lemma norm_dir_le (P : StarControlParams E ι) (i : ι) :
    ‖-(P.xd : E) - (1 / P.κ) • (P.g i : E)‖ ≤ 1 + 1 / P.κ := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_neg, norm_eq_of_mem_sphere P.xd, norm_smul, norm_eq_of_mem_sphere (P.g i),
    mul_one, Real.norm_of_nonneg (div_nonneg zero_le_one P.hκ.le)]

private lemma norm_branchControl_sub_le (P : StarControlParams E ι) (i : ι) (x : E) :
    ‖branchControl P i x - P.k₁ • (P.xd : E)‖ ≤ P.k₁ * (1 + 1 / P.κ) := by
  have hk0 : 0 ≤ 1 / P.κ := div_nonneg zero_le_one P.hκ.le
  obtain ⟨hrb0, hrb1⟩ := radialBump_mem_Icc P x; obtain ⟨hob0, hob1⟩ := obsBump_mem_Icc P i x
  rw [branchControl, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg P.hk₁.le hrb0) hob0)]
  exact (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hrb1 P.hk₁.le) hob1 hob0
      (mul_nonneg P.hk₁.le zero_le_one))
    (norm_dir_le P i) (norm_nonneg _)
    (mul_nonneg (mul_nonneg P.hk₁.le zero_le_one) zero_le_one)).trans_eq (by ring)

private lemma lipschitzWith_branchControl (P : StarControlParams E ι) (i : ι) :
    LipschitzWith (Real.toNNReal (P.k₁ * ((margin P)⁻¹ + P.ε⁻¹) * (1 + 1 / P.κ)))
      (branchControl P i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hk0 : 0 ≤ 1 / P.κ := div_nonneg zero_le_one P.hκ.le
  have h1k : 0 ≤ 1 + 1 / P.κ := add_nonneg zero_le_one hk0
  have hm0 : 0 ≤ (margin P)⁻¹ := inv_nonneg.2 (margin_pos P).le
  have he0 : 0 ≤ P.ε⁻¹ := inv_nonneg.2 P.hε_pos.le
  have hc_nn : 0 ≤ P.k₁ * ((margin P)⁻¹ + P.ε⁻¹) * (1 + 1 / P.κ) :=
    mul_nonneg (mul_nonneg P.hk₁.le (add_nonneg hm0 he0)) h1k
  rw [dist_eq_norm, branchControl, branchControl, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, Real.coe_toNNReal _ hc_nn]
  obtain ⟨hrb0, hrb1⟩ := radialBump_mem_Icc P x; obtain ⟨hob0, hob1⟩ := obsBump_mem_Icc P i y
  have hrb_lip := (lipschitzWith_radialBump P).dist_le_mul x y
  have hob_lip := (lipschitzWith_obsBump P i).dist_le_mul x y
  rw [Real.dist_eq, Real.coe_toNNReal _ hm0] at hrb_lip
  rw [Real.dist_eq, Real.coe_toNNReal _ he0] at hob_lip
  have htri : |radialBump P x * (obsBump P i x - obsBump P i y) +
      (radialBump P x - radialBump P y) * obsBump P i y| ≤
      ((margin P)⁻¹ + P.ε⁻¹) * dist x y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hrb0, abs_of_nonneg hob0]
    have ha := mul_le_mul hrb1 hob_lip (abs_nonneg _) zero_le_one
    have hb := mul_le_mul hrb_lip hob1 hob0 (mul_nonneg hm0 dist_nonneg)
    linarith
  have hscal : |P.k₁ * radialBump P x * obsBump P i x - P.k₁ * radialBump P y * obsBump P i y| ≤
      P.k₁ * ((margin P)⁻¹ + P.ε⁻¹) * dist x y := by
    rw [show P.k₁ * radialBump P x * obsBump P i x - P.k₁ * radialBump P y * obsBump P i y =
        P.k₁ * (radialBump P x * (obsBump P i x - obsBump P i y) +
          (radialBump P x - radialBump P y) * obsBump P i y) by ring, abs_mul, abs_of_pos P.hk₁]
    exact (mul_le_mul_of_nonneg_left htri P.hk₁.le).trans_eq (by ring)
  exact (mul_le_mul hscal (norm_dir_le P i) (norm_nonneg _)
    (mul_nonneg (mul_nonneg P.hk₁.le (add_nonneg hm0 he0)) dist_nonneg)).trans_eq (by ring)

private lemma norm_starControlAmbient_le (P : StarControlParams E ι) (x : E) :
    ‖starControlAmbient P x‖ ≤ P.k₁ * (2 + 1 / P.κ) := by
  classical
  have hk0 : 0 ≤ 1 / P.κ := div_nonneg zero_le_one P.hκ.le
  simp only [starControlAmbient]; split_ifs with hx
  · have h1 := norm_branchControl_sub_le P (Classical.choose hx) x
    have h2 : ‖P.k₁ • (P.xd : E)‖ = P.k₁ := by
      rw [norm_smul, Real.norm_of_nonneg P.hk₁.le, norm_eq_of_mem_sphere P.xd, mul_one]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (branchControl P (Classical.choose hx) x) (P.k₁ • (P.xd : E)) (0 : E)
    rw [sub_zero, sub_zero] at htri; linarith
  · rw [norm_smul, Real.norm_of_nonneg P.hk₁.le, norm_eq_of_mem_sphere P.xd, mul_one]
    nlinarith [P.hk₁]

/-- Global Lipschitz continuity of `starControlAmbient P` on `E`. -/
theorem lipschitzWith_starControlAmbient (P : StarControlParams E ι) :
    ∃ K : ℝ≥0, LipschitzWith K (starControlAmbient P) := by
  classical
  have hk0 : 0 ≤ 1 / P.κ := div_nonneg zero_le_one P.hκ.le
  let Kb := Real.toNNReal (P.k₁ * ((margin P)⁻¹ + P.ε⁻¹) * (1 + 1 / P.κ))
  let Ks := Real.toNNReal (2 * P.k₁ * (1 + 1 / P.κ) / margin P)
  refine ⟨max Kb Ks, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1s : ∀ {i : ι} {u v : E}, ¬ IsActive P i v →
      dist (branchControl P i u) (P.k₁ • (P.xd : E)) ≤ ((max Kb Ks : ℝ≥0) : ℝ) * dist u v :=
    fun {i u v} hv ↦ by
      rw [← branchControl_eq_default_of_not_isActive P hv]
      exact ((lipschitzWith_branchControl P i).dist_le_mul u v).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left _ _)) dist_nonneg)
  by_cases hx : ∃ i : ι, IsActive P i x <;> by_cases hy : ∃ j : ι, IsActive P j y
  · simp only [starControlAmbient, hx, hy, ↓reduceDIte]
    set i := Classical.choose hx; set j := Classical.choose hy
    by_cases hij : i = j
    · rw [hij]; exact ((lipschitzWith_branchControl P j).dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left _ _)) dist_nonneg)
    · have hdm := margin_le_dist_of_isActive P (Classical.choose_spec hx)
        (Classical.choose_spec hy) hij
      have h1 := norm_branchControl_sub_le P i x; have h2 := norm_branchControl_sub_le P j y
      have htri : dist (branchControl P i x) (branchControl P j y) ≤ 2 * P.k₁ * (1 + 1 / P.κ) := by
        rw [dist_eq_norm]
        linarith [norm_sub_le_norm_sub_add_norm_sub (branchControl P i x) (P.k₁ • (P.xd : E))
          (branchControl P j y), norm_sub_rev (P.k₁ • (P.xd : E)) (branchControl P j y)]
      have hmul : 2 * P.k₁ * (1 + 1 / P.κ) ≤ (Ks : ℝ) * dist x y := by
        have hk1_nn : 0 ≤ P.k₁ * (1 + 1 / P.κ) := mul_nonneg P.hk₁.le (add_nonneg zero_le_one hk0)
        have hks_nn : 0 ≤ 2 * P.k₁ * (1 + 1 / P.κ) / margin P :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two P.hk₁.le) (add_nonneg zero_le_one hk0))
            (margin_pos P).le
        dsimp only [Ks]; rw [Real.coe_toNNReal _ hks_nn, div_mul_eq_mul_div,
          le_div_iff₀ (margin_pos P)]
        nlinarith
      exact htri.trans (hmul.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (le_max_right _ _)) dist_nonneg))
  · simp only [starControlAmbient, hx, hy, ↓reduceDIte]
    exact h1s (u := x) (v := y) fun h ↦ hy ⟨Classical.choose hx, h⟩
  · simp only [starControlAmbient, hx, hy, ↓reduceDIte]
    rw [dist_comm (P.k₁ • (P.xd : E)), dist_comm x y]
    exact h1s (u := y) (v := x) fun h ↦ hx ⟨Classical.choose hy, h⟩
  · simp only [starControlAmbient, hx, hy, ↓reduceDIte, dist_self]; positivity

private lemma norm_radialClamp_le (x : E) : ‖radialClamp x‖ ≤ 2 := by
  simp only [radialClamp]; split_ifs with h
  · exact h
  · have hx0 : 0 < ‖x‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two hx0.le), div_mul_cancel₀ _ hx0.ne']

private lemma radialClamp_lipschitz_mixed {x y : E} (hx : ‖x‖ ≤ 2) (hy : 2 < ‖y‖) :
    ‖radialClamp x - radialClamp y‖ ≤ ‖x - y‖ := by
  have hy0 : 0 < ‖y‖ := by linarith
  simp only [radialClamp, hx, hy.not_ge, ↓reduceIte]
  set r := 2 / ‖y‖
  have hr0 : 0 < r := div_pos zero_lt_two hy0; have hr1 : r < 1 := (div_lt_one hy0).2 hy
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hr0.le, mul_pow]
  have hxy : ⟪x, y⟫ ≤ 2 * ‖y‖ :=
    (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx hy0.le)
  have hr_mul : r * ‖y‖ ^ 2 = 2 * ‖y‖ := by simp only [r]; field_simp [hy0.ne']
  have hr_sq : r ^ 2 * ‖y‖ ^ 2 = 4 := by simp only [r]; field_simp [hy0.ne']; norm_num
  nlinarith [sq_nonneg (‖y‖ - 2)]

private lemma lipschitzWith_radialClamp : LipschitzWith 1 (radialClamp (E := E)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  by_cases hx : ‖x‖ ≤ 2 <;> by_cases hy : ‖y‖ ≤ 2
  · simp [radialClamp, hx, hy]
  · exact radialClamp_lipschitz_mixed hx (not_le.1 hy)
  · rw [norm_sub_rev (radialClamp x), norm_sub_rev x]
    exact radialClamp_lipschitz_mixed hy (not_le.1 hx)
  · push Not at hx hy
    wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
    · rw [norm_sub_rev (radialClamp x), norm_sub_rev x]
      exact this y x hy hx (le_of_not_ge hxy)
    have hx0 : 0 < ‖x‖ := by linarith
    set r := 2 / ‖x‖
    have hr0 : 0 < r := div_pos zero_lt_two hx0; have hr1 : r < 1 := (div_lt_one hx0).2 hx
    have hrx : ‖r • x‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]; simp [r, div_mul_cancel₀ _ hx0.ne']
    have hrcx : radialClamp (r • x) = radialClamp x := by
      simp only [radialClamp, hrx, hx.not_ge, ↓reduceIte]; rfl
    have hrcy : radialClamp (r • y) = radialClamp y := by
      have hry : 2 ≤ ‖r • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, show r * ‖y‖ = 2 * ‖y‖ / ‖x‖ by
          simp [r]; ring, le_div_iff₀ hx0]; linarith
      by_cases hry_eq : ‖r • y‖ = 2
      · simp only [radialClamp, hry_eq.le, hy.not_ge, ↓reduceIte]
        have h2 : r * ‖y‖ = 2 := by simpa [norm_smul, Real.norm_of_nonneg hr0.le] using hry_eq
        rw [show 2 / ‖y‖ = r by rw [div_eq_iff (by linarith : ‖y‖ ≠ 0)]; exact h2.symm]
      · have hry_gt : 2 < ‖r • y‖ := lt_of_le_of_ne hry (Ne.symm hry_eq)
        simp only [radialClamp, hry_gt.not_ge, hy.not_ge, ↓reduceIte]
        rw [smul_smul, show 2 / ‖r • y‖ * r = 2 / ‖y‖ by
          rw [norm_smul, Real.norm_of_nonneg hr0.le]
          field_simp [hr0.ne', (by linarith : ‖y‖ ≠ 0)]]
    have hstep : ‖radialClamp (r • x) - radialClamp (r • y)‖ ≤ ‖r • x - r • y‖ := by
      by_cases hry : ‖r • y‖ ≤ 2
      · simp [radialClamp, hrx, hry]
      · exact radialClamp_lipschitz_mixed hrx (not_le.1 hry)
    rw [hrcx, hrcy, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le] at hstep
    exact hstep.trans (mul_le_of_le_one_left (norm_nonneg _) hr1.le)

/-- **Lemma 5 (ambient Lipschitz regularity)** (`\label{lemma:lipschitz_continuity}`): the ambient
closed-loop vector field `starVectorFieldAmbient P` is globally Lipschitz on `E`. -/
theorem lipschitzWith_starVectorFieldAmbient (P : StarControlParams E ι) :
    ∃ K : ℝ≥0, LipschitzWith K (starVectorFieldAmbient P) := by
  obtain ⟨Ku, hKu⟩ := lipschitzWith_starControlAmbient P
  have hk0 : 0 ≤ 1 / P.κ := div_nonneg zero_le_one P.hκ.le
  let M : ℝ := P.k₁ * (2 + 1 / P.κ)
  have hM0 : 0 ≤ M := mul_nonneg P.hk₁.le (by linarith)
  refine ⟨Real.toNNReal (5 * (Ku : ℝ) + 4 * M), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, starVectorFieldAmbient_def, starVectorFieldAmbient_def,
    Real.coe_toNNReal _ (by positivity)]
  set cx := radialClamp x; set cy := radialClamp y
  set ux := starControlAmbient P x; set uy := starControlAmbient P y
  have hdc : ‖cx - cy‖ ≤ dist x y := by
    simpa [dist_eq_norm] using lipschitzWith_radialClamp.dist_le_mul x y
  have hdu : ‖ux - uy‖ ≤ (Ku : ℝ) * dist x y := by
    simpa [dist_eq_norm] using hKu.dist_le_mul x y
  have hterm : ∀ {a b c : E} {B : ℝ}, 0 ≤ B → ‖a‖ ≤ 2 → ‖b‖ ≤ B →
      ‖⟪a, b⟫ • c‖ ≤ 2 * B * ‖c‖ := fun {a b c B} hB ha hb ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm a b).trans
      (mul_le_mul ha hb (norm_nonneg b) zero_le_two)) (norm_nonneg c)).trans_eq (by ring)
  rw [show sphereProj cx ux - sphereProj cy uy =
      (ux - uy) - (⟪cx - cy, ux⟫ • cx + ⟪cy, ux - uy⟫ • cx + ⟪cy, uy⟫ • (cx - cy)) by
    simp only [sphereProj_apply, inner_sub_left, inner_sub_right, sub_smul]; module]
  have hb1 : ‖⟪cx - cy, ux⟫ • cx‖ ≤ 2 * M * dist x y := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) (norm_radialClamp_le x) (norm_nonneg _)
      (by positivity)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hdc
        (norm_starControlAmbient_le P x) (norm_nonneg _) dist_nonneg)
        zero_le_two).trans_eq (by ring))
  have hb2 : ‖⟪cy, ux - uy⟫ • cx‖ ≤ 4 * (Ku : ℝ) * dist x y := by
    have hcx2 := norm_radialClamp_le x
    have hku_d : 0 ≤ (Ku : ℝ) * dist x y := mul_nonneg Ku.2 dist_nonneg
    have hcy_u : ‖⟪cy, ux - uy⟫ • cx‖ ≤ 2 * ((Ku : ℝ) * dist x y) * ‖cx‖ :=
      hterm hku_d (norm_radialClamp_le y) hdu
    nlinarith
  have hb3 : ‖⟪cy, uy⟫ • (cx - cy)‖ ≤ 2 * M * dist x y :=
    (hterm hM0 (norm_radialClamp_le y) (norm_starControlAmbient_le P y)).trans
      (mul_le_mul_of_nonneg_left hdc (by positivity))
  linarith [norm_sub_le (ux - uy) (⟪cx - cy, ux⟫ • cx + ⟪cy, ux - uy⟫ • cx + ⟪cy, uy⟫ • (cx - cy)),
    norm_add_le (⟪cx - cy, ux⟫ • cx + ⟪cy, ux - uy⟫ • cx) (⟪cy, uy⟫ • (cx - cy)),
    norm_add_le (⟪cx - cy, ux⟫ • cx) (⟪cy, ux - uy⟫ • cx)]

/-- **Lemma 5** (`\label{lemma:lipschitz_continuity}`): the closed-loop tangent vector field
`x ↦ sphereProj (x : E) (starControl P x)` is Lipschitz on
`erodedFreeSpace 0 (combinedUnsafeSet P.U)` (and hence locally Lipschitz on `M₀`). -/
theorem lipschitzOnWith_starVectorField (P : StarControlParams E ι) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x : sphere (0 : E) 1 ↦ sphereProj (x : E) (starControl P x))
      (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
  obtain ⟨K, hK⟩ := lipschitzWith_starVectorFieldAmbient P
  refine ⟨K, ?_⟩
  have hcomp : LipschitzOnWith K (starVectorFieldAmbient P ∘ Subtype.val)
      (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
    simpa only [mul_one] using hK.lipschitzOnWith.comp
      (isometry_subtype_coe.lipschitzWith.lipschitzOnWith
        (s := erodedFreeSpace 0 (combinedUnsafeSet P.U))) (Set.mapsTo_univ _ _)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [← starVectorFieldAmbient_coe P hx, ← starVectorFieldAmbient_coe P hy]
  exact hcomp.dist_le_mul x hx y hy

/-- **Remark 3 (Continuous control input)**: `starControl P` is continuous on
`erodedFreeSpace 0 (combinedUnsafeSet P.U)`. -/
theorem continuousOn_starControl (P : StarControlParams E ι) :
    ContinuousOn (starControl P) (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
  obtain ⟨K, hK⟩ := lipschitzWith_starControlAmbient P
  exact (hK.continuous.comp continuous_subtype_val).continuousOn.congr
    fun x hx ↦ (starControlAmbient_coe P hx).symm

end LipschitzAndContinuity

/-! ### Tangent Cone Condition and Forward Invariance of `M₀` (Lemma 4 & Appendix A.4) -/

section ForwardInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private lemma exists_unique_active_index_near_closure (P : StarControlParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ closure (combinedUnsafeSet P.U)) :
    ∃ i : ι, x ∈ P.U i ∧
      ∀ y ∈ openSphericalCap (x : E) (1 - P.ε),
        (y ∈ combinedUnsafeSet P.U ↔ y ∈ P.U i) := by
  have hneU : (combinedUnsafeSet P.U).Nonempty := by
    obtain ⟨y, hy⟩ := (Metric.mem_closure_iff.1 hx) 1 zero_lt_one; exact ⟨y, hy.1⟩
  have hsep0 : sphericalSetSep x (combinedUnsafeSet P.U) = 0 := by
    refine le_antisymm ?_ (sphericalSetSep_nonneg x hneU)
    rw [Metric.mem_closure_iff] at hx
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    obtain ⟨y, hyU, hxy⟩ := hx (Real.sqrt (2 * r)) (Real.sqrt_pos.2 (mul_pos zero_lt_two hr))
    have hsq : dist x y ^ 2 ≤ 2 * r := by
      rw [← Real.sq_sqrt (mul_nonneg zero_le_two hr.le)]
      exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).2 hxy.le
    rw [dist_sq_unitSphere_eq] at hsq
    exact (sphericalSetSep_le_of_mem hyU).trans (by rw [sphericalSep_apply]; linarith)
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hxy₀⟩ := (csInf_lt_iff
    ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg x.2 a.2⟩
    (hneU.image _)).1 (show sphericalSetSep x (combinedUnsafeSet P.U) < P.ε by
      rw [hsep0]; exact P.hε_pos)
  obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 hy₀
  have hxi_dil : x ∈ dilation P.ε (P.U i) :=
    ⟨P.unsafe_nonempty i, (sphericalSetSep_le_of_mem hi).trans hxy₀.le⟩
  have hdisj : ∀ j ≠ i, ∀ b ∈ P.U j, ⟪(x : E), (b : E)⟫ < 1 - P.ε := by
    intro j hji b hb; by_contra! hle
    exact Set.disjoint_left.1
      (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hji.symm)
      hxi_dil ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hb).trans
        (by rw [sphericalSep_apply]; linarith)⟩
  have hcap : ∀ y ∈ openSphericalCap (x : E) (1 - P.ε),
      (y ∈ combinedUnsafeSet P.U ↔ y ∈ P.U i) := by
    intro y hy; refine ⟨fun hyU ↦ ?_, fun hyi ↦ mem_combinedUnsafeSet.2 ⟨i, hyi⟩⟩
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hyU
    by_cases hji : j = i
    · rwa [← hji]
    · have h1 := hdisj j hji y hj
      have h2 : 1 - P.ε < ⟪(y : E), (x : E)⟫ := mem_openSphericalCap.1 hy
      rw [real_inner_comm] at h2; linarith
  refine ⟨i, ?_, hcap⟩
  rw [← (P.hU_closed i).closure_eq, Metric.mem_closure_iff]; intro r hr
  obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 (isOpen_openSphericalCap (x : E) (1 - P.ε)) x
    (by simp [mem_openSphericalCap, norm_eq_of_mem_sphere x, P.hε_pos])
  obtain ⟨y, hyU, hxy⟩ := (Metric.mem_closure_iff.1 hx) (min r δ') (lt_min hr hδ')
  exact ⟨y, (hcap y (hsub (Metric.mem_ball.2
    (dist_comm y x ▸ lt_of_lt_of_le hxy (min_le_right _ _))))).1 hyU,
    lt_of_lt_of_le hxy (min_le_left _ _)⟩

private lemma interior_combinedUnsafeSet_eq_iUnion (P : StarControlParams E ι) :
    interior (combinedUnsafeSet P.U) = ⋃ i, interior (P.U i) := by
  ext x; constructor
  · intro hx
    obtain ⟨i, _, hcap⟩ :=
      exists_unique_active_index_near_closure P (subset_closure (interior_subset hx))
    refine Set.mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hx,
      (isOpen_openSphericalCap (x : E) (1 - P.ε)).mem_nhds
        (by simp [mem_openSphericalCap, norm_eq_of_mem_sphere x, P.hε_pos])] with y hy1 hy2
    exact (hcap y hy2).1 (interior_subset hy1)
  · intro hx; obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact interior_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) hi

private lemma inner_Ioo_of_ne_unit {a b : sphere (0 : E) 1} (hab : a ≠ b) (hanb : a ≠ -b) :
    -1 < ⟪(a : E), (b : E)⟫ ∧ ⟪(a : E), (b : E)⟫ < 1 :=
  ⟨lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere a)
    (norm_eq_of_mem_sphere b)) fun h ↦ hanb (Subtype.ext
      ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere a)
        (norm_eq_of_mem_sphere b)).1 h.symm)),
   (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere a)
     (norm_eq_of_mem_sphere b)).2 (Subtype.coe_ne_coe.2 hab)⟩

private lemma starVectorFieldAmbient_eq_of_mem_unsafe (P : StarControlParams E ι) {i : ι}
    {y : sphere (0 : E) 1} (hy : y ∈ P.U i) :
    starVectorFieldAmbient P (y : E) = -(P.k₁ / P.κ) • sphereProj (y : E) (P.g i : E) := by
  have hsep0 : sphericalSetSep y (P.U i) = 0 := le_antisymm
    ((sphericalSetSep_le_of_mem hy).trans_eq (sphericalSep_self y.2))
    (sphericalSetSep_nonneg y (P.unsafe_nonempty i))
  have hact : IsActive P i (y : E) := ⟨by simp [norm_eq_of_mem_sphere y, (margin_pos P).le], by
    change sphericalSetSep y (P.U i) ≤ P.ε; rw [hsep0]; exact P.hε_pos.le⟩
  classical
  have hex : ∃ j : ι, IsActive P j (y : E) := ⟨i, hact⟩
  rw [starVectorFieldAmbient_def, show radialClamp (y : E) = (y : E) by
      simp [radialClamp, norm_eq_of_mem_sphere y], starControlAmbient]
  simp only [hex, ↓reduceDIte]
  rw [isActive_unique P (Classical.choose_spec hex) hact]
  have hrb : radialBump P (y : E) = 1 := by simp [radialBump, norm_eq_of_mem_sphere y]
  have hob : obsBump P i (y : E) = 1 := by
    have : ambientSep P i (y : E) = 0 := hsep0; simp [obsBump, this]
  simp only [branchControl, hrb, hob, mul_one, smul_sub, smul_neg, neg_smul, smul_smul,
    div_eq_mul_inv]
  rw [← add_sub_assoc, add_neg_cancel, zero_sub, map_neg, map_smul]
  congr 1; congr 1; ring

/-- **Lemma 4 (tangent-cone condition)** (`\label{lemma:n-sphere-forward-invariance}`, Appendix
A.4): at every point `x ∈ M₀`, the closed-loop tangent vector `P(x)u(x)` lies in the tangent
cone of `M₀` at `x`. -/
theorem star_tangentCone_erodedFreeSpace (P : StarControlParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    sphereProj (x : E) (starControl P x) ∈
      tangentConeAt ℝ (Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)) (x : E) := by
  rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff] at hx
  set v := sphereProj (x : E) (starControl P x)
  by_cases hcl : x ∈ closure (combinedUnsafeSet P.U)
  · obtain ⟨i, hxU, hcap⟩ := exists_unique_active_index_near_closure P hcl
    have hxfr : x ∈ frontier (P.U i) := ⟨subset_closure hxU, fun hxi ↦
      hx (interior_combinedUnsafeSet_eq_iUnion P ▸ Set.mem_iUnion.2 ⟨i, hxi⟩)⟩
    have hv : v = -(P.k₁ / P.κ) • sphereProj (x : E) (P.g i : E) := by
      simp only [v, starControl_eq_of_mem_frontier P hxfr, map_smul]
    have hxng : x ≠ -P.g i := fun h ↦ (P.hg_star i).1.2.1 (h ▸ hxU)
    have hx_n_ng : x ≠ -(-P.g i) := by
      simpa using fun h : x = P.g i ↦ hxfr.2 (h ▸ (P.hg_star i).2)
    obtain ⟨hgt1, hlt1⟩ := inner_Ioo_of_ne_unit hxng hx_n_ng
    set θ := Real.arccos ⟪(x : E), (-P.g i : E)⟫
    have hθ_pos : 0 < θ := Real.arccos_pos.2 hlt1
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (Real.arccos_lt_pi.2 hgt1)
    have hcosθ : Real.cos θ = -⟪(x : E), (P.g i : E)⟫ := by
      simpa [θ, coe_neg_sphere, inner_neg_right] using Real.cos_arccos hgt1.le hlt1.le
    let γ : ℝ → sphere (0 : E) 1 := fun s ↦ geodesicParam x (-P.g i) s
    have hγ0 : (γ 0 : E) = (x : E) := by simp [γ]
    have hderiv := hasDerivAt_geodesicParam hxng hx_n_ng 0
    simp only [sub_zero, one_mul, zero_mul, Real.cos_zero, mul_one, coe_neg_sphere] at hderiv
    have hderiv_eq : (-Real.arccos ⟪(x : E), -↑(P.g i)⟫ *
        Real.cos (Real.arccos ⟪(x : E), -↑(P.g i)⟫) /
        Real.sin (Real.arccos ⟪(x : E), -↑(P.g i)⟫)) • (x : E) +
        (Real.arccos ⟪(x : E), -↑(P.g i)⟫ /
        Real.sin (Real.arccos ⟪(x : E), -↑(P.g i)⟫)) • -↑(P.g i) =
        -(θ / Real.sin θ) • sphereProj (x : E) (P.g i : E) := by
      change (-θ * Real.cos θ / Real.sin θ) • (x : E) +
        (θ / Real.sin θ) • (-P.g i : E) = -(θ / Real.sin θ) • sphereProj (x : E) (P.g i : E)
      rw [sphereProj_apply, hcosθ]; module
    rw [hderiv_eq] at hderiv
    have hcont_γ : ContinuousAt γ 0 :=
      (Topology.IsInducing.subtypeVal).continuousAt_iff.2 hderiv.continuousAt
    have hγ0_cap : γ 0 ∈ openSphericalCap (x : E) (1 - P.ε) := by
      rw [mem_openSphericalCap, hγ0, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
      linarith [P.hε_pos]
    have hev_mem : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (x : E) + ((γ s : E) - (x : E)) ∈
          Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (hcont_γ.mono_left nhdsWithin_le_nhds).eventually
        ((isOpen_openSphericalCap (x : E) (1 - P.ε)).mem_nhds hγ0_cap)] with s hs_int hs_cap
      rw [add_sub_cancel]; refine ⟨γ s, ?_, rfl⟩
      rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff]; intro hgi
      have hgi_i : γ s ∈ interior (P.U i) := by
        rw [mem_interior_iff_mem_nhds] at hgi ⊢
        filter_upwards [hgi, (isOpen_openSphericalCap (x : E) (1 - P.ε)).mem_nhds hs_cap] with
          z hz1 hz2
        exact (hcap z hz2).1 hz1
      exact Set.disjoint_left.1 (reverse_geodesic_disjoint_interior (P.hg_star i) hxfr)
        ⟨s, ⟨hs_int.1.le, hs_int.2.le⟩, rfl⟩ hgi_i
    have hslope : Tendsto (fun s : ℝ ↦
        ((P.k₁ / P.κ) * (Real.sin θ / θ) * s⁻¹) • ((γ s : E) - (x : E))) (𝓝[>] 0) (𝓝 v) := by
      have h1 : Tendsto (fun s : ℝ ↦ s⁻¹ • ((γ s : E) - (x : E))) (𝓝[>] 0)
          (𝓝 (-(θ / Real.sin θ) • sphereProj (x : E) (P.g i : E))) := by
        simpa [hasDerivAt_iff_tendsto_slope, slope_def_field, hγ0] using
          hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioi 0) ↦
            ne_of_gt (Set.mem_Ioi.1 h))
      convert h1.const_smul ((P.k₁ / P.κ) * (Real.sin θ / θ)) using 1
      · funext s; exact (smul_smul _ _ _).symm
      · rw [hv, smul_smul]; field_simp [hθ_pos.ne', hsin_pos.ne']
    exact mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ))
      (fun s ↦ (P.k₁ / P.κ) * (Real.sin θ / θ) * s⁻¹) (fun s ↦ (γ s : E) - (x : E))
      ((tendsto_sub_nhds_zero_iff.2
        (by simpa only [γ, geodesicParam_zero] using hderiv.continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds)
      hev_mem hslope
  · have hxv : ⟪(x : E), v⟫ = 0 := by
      rw [real_inner_comm]; exact inner_sphereProj_self_of_mem x.2 _
    have hnorm_pos : ∀ t : ℝ, 0 < ‖(x : E) + t • v‖ := fun t ↦ by
      have hsq : ‖(x : E) + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, hxv, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, norm_eq_of_mem_sphere x]; ring
      by_contra! hle
      have : ‖(x : E) + t • v‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg ((x : E) + t • v)]
      nlinarith [sq_nonneg t, sq_nonneg ‖v‖]
    let y : ℝ → sphere (0 : E) 1 := fun t ↦
      radialProjSphere ((x : E) + t • v) (norm_pos_iff.1 (hnorm_pos t))
    have hderiv_n : HasDerivAt (fun t : ℝ ↦ ‖(x : E) + t • v‖) 0 0 := by
      have hsq_fn : (fun t : ℝ ↦ ‖(x : E) + t • v‖) =
          fun t ↦ Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2) := by
        ext t; refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
        rw [Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (sq_nonneg t) (sq_nonneg _))),
          norm_add_sq_real, real_inner_smul_right, hxv, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, norm_eq_of_mem_sphere x]; ring
      rw [hsq_fn]
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add 1
      simpa using hd.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2) ≠ 0)
    have hderiv_y : HasDerivAt (fun t : ℝ ↦ (y t : E)) v 0 := by
      convert ((hasDerivAt_inv (hnorm_pos 0).ne').comp 0 hderiv_n).smul
        ((hasDerivAt_const 0 (x : E)).add ((hasDerivAt_id 0).smul_const v)) using 1
      · ext t; simp [y, coe_radialProjSphere, radialProj_apply, smul_add]
      · simp [norm_eq_of_mem_sphere x]
    have hy0 : y 0 = x := Subtype.ext (by simp [y, norm_eq_of_mem_sphere x])
    have hcont_y : ContinuousAt y 0 :=
      (Topology.IsInducing.subtypeVal).continuousAt_iff.2 hderiv_y.continuousAt
    have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (x : E) + ((y t : E) - (x : E)) ∈
          Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
      filter_upwards [(hcont_y.mono_left nhdsWithin_le_nhds).eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hy0 ▸ hcl))] with t ht
      rw [add_sub_cancel]
      exact ⟨y t, by
        rw [erodedFreeSpace_zero_eq]
        exact fun hi ↦ ht (subset_closure (interior_subset hi)), rfl⟩
    exact mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t ↦ t⁻¹) (fun t ↦ (y t : E) - (x : E))
      ((tendsto_sub_nhds_zero_iff.2
        (by simpa only [Function.comp_apply, hy0] using hderiv_y.continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds)
      hev_mem (by simpa [hasDerivAt_iff_tendsto_slope, slope_def_field, hy0] using
        hderiv_y.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioi 0) ↦
          ne_of_gt (Set.mem_Ioi.1 h)))

private lemma abs_inner_starVectorFieldAmbient_le (P : StarControlParams E ι) (y : E) :
    |⟪y, starVectorFieldAmbient P y⟫| ≤
      ‖y‖ * (P.k₁ * (2 + 1 / P.κ)) * |⟪y, y⟫ - 1| := by
  have hyu : |⟪y, starControlAmbient P y⟫| ≤ ‖y‖ * (P.k₁ * (2 + 1 / P.κ)) :=
    (abs_real_inner_le_norm y _).trans
      (mul_le_mul_of_nonneg_left (norm_starControlAmbient_le P y) (norm_nonneg y))
  unfold starVectorFieldAmbient radialClamp; split_ifs with h
  · have hEq : ⟪y, sphereProj y (starControlAmbient P y)⟫ =
        -⟪y, starControlAmbient P y⟫ * (⟪y, y⟫ - 1) := by
      rw [sphereProj_apply, inner_sub_right, real_inner_smul_right]; ring
    rw [hEq, abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hyu (abs_nonneg _)
  · have hy2 : 2 < ‖y‖ := not_le.1 h; have hy0 : 0 < ‖y‖ := by linarith
    have hEq : ⟪y, sphereProj ((2 / ‖y‖) • y) (starControlAmbient P y)⟫ =
        -3 * ⟪y, starControlAmbient P y⟫ := by
      rw [sphereProj_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hy0.ne']; ring
    rw [hEq, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
    have hsq : 3 ≤ |⟪y, y⟫ - 1| := by
      rw [real_inner_self_eq_norm_sq, abs_of_pos (by nlinarith)]; nlinarith
    exact (mul_le_mul hsq hyu (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)

private lemma trajectory_mem_sphere (P : StarControlParams E ι) {x : ℝ → E}
    (hx0 : x 0 ∈ sphere (0 : E) 1)
    (hode : ∀ t ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ sphere (0 : E) 1 := by
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦ (hode s hs.1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let f : ℝ → ℝ := fun s ↦ ⟪x s, x s⟫ - 1
  have hk0 : 0 ≤ 1 / P.κ := div_nonneg zero_le_one P.hκ.le
  have hM0 : 0 ≤ P.k₁ * (2 + 1 / P.κ) := mul_nonneg P.hk₁.le (by linarith)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s hs ↦ ((hcont s hs).inner (hcont s hs)).sub continuousWithinAt_const)
    (fun s hs ↦ by
      have hd := ((hode s hs.1).inner ℝ (hode s hs.1)).sub_const 1
      rw [real_inner_comm (starVectorFieldAmbient P (x s)) (x s), ← two_mul] at hd
      exact hd.hasDerivWithinAt)
    (by
      change ⟪x 0, x 0⟫ - 1 = 0
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx0]; ring)
    (K := 2 * max C 0 * (P.k₁ * (2 + 1 / P.κ))) (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, real_inner_comm]
      have hsC : ‖x s‖ ≤ max C 0 := (hC s ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)
      calc 2 * |⟪x s, starVectorFieldAmbient P (x s)⟫|
        _ ≤ 2 * (‖x s‖ * (P.k₁ * (2 + 1 / P.κ)) * |f s|) :=
          mul_le_mul_of_nonneg_left (abs_inner_starVectorFieldAmbient_le P (x s)) zero_le_two
        _ ≤ 2 * (max C 0 * (P.k₁ * (2 + 1 / P.κ)) * |f s|) := by gcongr
        _ = 2 * max C 0 * (P.k₁ * (2 + 1 / P.κ)) * |f s| := by ring) t ⟨ht, le_rfl⟩
  rw [mem_sphere_zero_iff_norm]
  have hsq1 : ‖x t‖ ^ 2 = 1 := by
    have : ⟪x t, x t⟫ - 1 = 0 := hzero; rw [real_inner_self_eq_norm_sq] at this; linarith
  exact (sq_eq_one_iff.1 hsq1).resolve_right (by linarith [norm_nonneg (x t)])

private structure SphereTraj (x : ℝ → E) where
  fn : ℝ → sphere (0 : E) 1
  coe_eq : ∀ {t : ℝ}, 0 ≤ t → (fn t : E) = x t
  cont : ContinuousOn fn (Ici 0)

private noncomputable def mkSphereTraj (P : StarControlParams E ι) {x : ℝ → E}
    (hx0 : x 0 ∈ sphere (0 : E) 1)
    (hode : ∀ t ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x t)) t) : SphereTraj x where
  fn t := ⟨x (max t 0), trajectory_mem_sphere P hx0 hode (le_max_right t 0)⟩
  coe_eq ht := by simp [max_eq_left ht]
  cont := by
    have hcontOn : ContinuousOn x (Ici 0) :=
      fun t (ht : 0 ≤ t) ↦ (hode t ht).continuousAt.continuousWithinAt
    have hcont : Continuous fun t : ℝ ↦ x (max t 0) :=
      (continuousOn_iff_continuous_domRestrict.1 hcontOn).comp
        (Continuous.subtype_mk (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)
    exact (Continuous.subtype_mk hcont _).continuousOn

/-- **Lemma 4 (forward invariance)** (`\label{lemma:n-sphere-forward-invariance}`): any trajectory
of `starVectorFieldAmbient P` starting in `Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)`
remains in `Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)` for all `t ≥ 0`. -/
theorem star_forwardInvariant_erodedFreeSpace (P : StarControlParams E ι) {x : ℝ → E}
    (hx0 : x 0 ∈ Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hode : ∀ t ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x t)) t) :
    ∀ t ≥ 0, x t ∈ Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
  obtain ⟨x₀, hx₀_free, hx₀_eq⟩ := hx0
  have hx0_sph : x 0 ∈ sphere (0 : E) 1 := hx₀_eq ▸ x₀.2
  let tr := mkSphereTraj P hx0_sph hode
  have hxs0 : tr.fn 0 = x₀ := Subtype.ext ((tr.coe_eq le_rfl).trans hx₀_eq.symm)
  by_contra! hfail; obtain ⟨T, hT0, hxT_not⟩ := hfail
  have hxT_int : tr.fn T ∈ interior (combinedUnsafeSet P.U) := by
    by_contra hni
    exact hxT_not ⟨tr.fn T, by rwa [erodedFreeSpace_zero_eq], tr.coe_eq hT0⟩
  obtain ⟨i, hxT_i⟩ := (Set.mem_iUnion (ι := ι)).1
    (by rwa [interior_combinedUnsafeSet_eq_iUnion P] at hxT_int)
  let S : Set ℝ := {t ∈ Icc 0 T | tr.fn t ∉ interior (P.U i)}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, hT0⟩, fun h0i ↦ by
    rw [erodedFreeSpace_zero_eq] at hx₀_free
    exact hx₀_free (hxs0 ▸ interior_combinedUnsafeSet_eq_iUnion P ▸ Set.mem_iUnion.2 ⟨i, h0i⟩)⟩
  have hS_eq : S = Subtype.val '' ((Icc 0 T).domRestrict tr.fn ⁻¹' (interior (P.U i))ᶜ) := by
    ext t; constructor
    · rintro ⟨ht, hni⟩; exact ⟨⟨t, ht⟩, hni, rfl⟩
    · rintro ⟨⟨t, ht⟩, hni, rfl⟩; exact ⟨ht, hni⟩
  have hS_closed : IsClosed S := hS_eq ▸ isClosed_Icc.isClosedMap_subtype_val _
    (isOpen_interior.isClosed_compl.preimage
      (continuousOn_iff_continuous_domRestrict.1 (tr.cont.mono Icc_subset_Ici_self)))
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ ⟨T, fun _ ht ↦ ht.1.2⟩
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ ht₀_mem.2 (h ▸ hxT_i)
  have hIoc_int : ∀ t ∈ Ioc t₀ T, tr.fn t ∈ interior (P.U i) := fun t ht ↦ by
    by_contra hni; exact not_le_of_gt ht.1
      (le_csSup ⟨T, fun _ hs ↦ hs.1.2⟩ ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hni⟩)
  have hIcc_U : ∀ t ∈ Icc t₀ T, tr.fn t ∈ P.U i := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [← (P.hU_closed i).closure_eq]
      refine mem_closure_of_tendsto ((tr.cont t₀ ht₀_mem.1.1).mono_left
        (nhdsWithin_mono t₀ (Set.Ioi_subset_Ici ht₀_mem.1.1))) ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt_T] with s hs
      exact interior_subset (hIoc_int s ⟨hs.1, hs.2.le⟩)
    · exact interior_subset (hIoc_int t ⟨hgt, ht.2⟩)
  have hy₀_fr : tr.fn t₀ ∈ frontier (P.U i) :=
    ⟨subset_closure (hIcc_U t₀ ⟨le_rfl, ht₀_lt_T.le⟩), ht₀_mem.2⟩
  set g := (P.g i : E); set y₀ := tr.fn t₀
  have hinner_Ioo := inner_Ioo_of_ne_unit (fun h : y₀ = P.g i ↦ hy₀_fr.2 (h ▸ (P.hg_star i).2))
    (fun h ↦ (P.hg_star i).1.2.1 (h ▸ hIcc_U t₀ ⟨le_rfl, ht₀_lt_T.le⟩))
  set θ₀ := Real.arccos ⟪(y₀ : E), g⟫
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.2 hinner_Ioo.2
  have hsin₀_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (Real.arccos_lt_pi.2 hinner_Ioo.1)
  have hcos₀ : Real.cos θ₀ = ⟪(y₀ : E), g⟫ := Real.cos_arccos hinner_Ioo.1.le hinner_Ioo.2.le
  have hvf_Icc : ∀ t ∈ Icc t₀ T,
      starVectorFieldAmbient P (x t) = -(P.k₁ / P.κ) • sphereProj (x t) g := fun t ht ↦ by
    rw [← tr.coe_eq (ht₀_mem.1.1.trans ht.1)]
    exact starVectorFieldAmbient_eq_of_mem_unsafe P (hIcc_U t ht)
  let p : ℝ → E := fun t ↦ sphereProj g (x t)
  have hp_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt p (((P.k₁ / P.κ) * ⟪x t, g⟫) • p t) t := fun t ht ↦ by
    have hd := (sphereProj g).hasFDerivAt.comp_hasDerivAt t (hode t (ht₀_mem.1.1.trans ht.1))
    have hpp : sphereProj g (sphereProj (x t) g) = -⟪x t, g⟫ • p t := by
      simp only [p, sphereProj_apply, map_sub, map_smul]
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (P.g i), one_pow, one_smul, sub_self,
        zero_sub, neg_smul]
    rw [hvf_Icc t ht, map_smul, hpp] at hd
    simp only [neg_smul, smul_neg, smul_smul] at hd
    rw [← neg_smul, neg_mul, neg_neg] at hd
    exact hd
  set p₀ := p t₀
  have hp₀_norm : ‖p₀‖ = Real.sin θ₀ := (sq_eq_sq₀ (norm_nonneg _) hsin₀_pos.le).1 (by
    simp only [p₀, p]; rw [norm_sphereProj_sq (P.g i).2,
      norm_eq_of_mem_sphere ⟨x t₀, trajectory_mem_sphere P hx0_sph hode ht₀_mem.1.1⟩, one_pow,
      ← tr.coe_eq ht₀_mem.1.1, real_inner_comm, ← hcos₀]
    linear_combination -Real.cos_sq_add_sin_sq θ₀)
  let u₀ := radialProj p₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_radialProj (norm_ne_zero_iff.1 (hp₀_norm ▸ hsin₀_pos.ne'))
  have hq_eq : ∀ t ∈ Icc t₀ T, p t - ⟪p t, u₀⟫ • u₀ = 0 := by
    obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun t ht ↦ (hode t (ht₀_mem.1.1.trans ht.1)).continuousAt.continuousWithinAt)
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun t ht ↦ ((hp_deriv t ht).continuousAt.sub
        (((hp_deriv t ht).continuousAt.inner continuousAt_const).smul
          continuousAt_const)).continuousWithinAt)
      (fun t ht ↦ by
        have hd1 := hp_deriv t ⟨ht.1, ht.2.le⟩
        exact (hd1.sub ((hd1.inner ℝ (hasDerivAt_const t u₀)).smul_const u₀)).hasDerivWithinAt)
      (by change p₀ - ⟪p₀, u₀⟫ • u₀ = 0
          simp only [u₀, radialProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
          rw [show (‖p₀‖⁻¹ * ‖p₀‖ ^ 2) • ‖p₀‖⁻¹ • p₀ = p₀ by
            rw [smul_smul]; field_simp [hp₀_norm ▸ hsin₀_pos.ne']; simp, sub_self])
      (K := (P.k₁ / P.κ) * max Cx 0) (fun t ht ↦ by
        simp only [inner_zero_right, zero_add, real_inner_smul_left, mul_assoc]
        rw [mul_smul, mul_smul, ← smul_sub, mul_smul, ← smul_sub, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg P.hk₁.le P.hκ.le)]
        have hinner : |⟪x t, g⟫| ≤ max Cx 0 := (abs_real_inner_le_norm (x t) g).trans (by
          rw [norm_eq_of_mem_sphere (P.g i), mul_one]
          exact (hCx t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinner (norm_nonneg _)) (div_nonneg P.hk₁.le P.hκ.le))
  have hfg_deriv : HasDerivAt (fun t ↦ ⟪x t, g⟫) (-(P.k₁ / P.κ) * Real.sin θ₀ ^ 2) t₀ := by
    have hd := (hode t₀ ht₀_mem.1.1).inner ℝ (hasDerivAt_const t₀ g)
    rw [real_inner_comm, hvf_Icc t₀ ⟨le_rfl, ht₀_lt_T.le⟩, ← tr.coe_eq ht₀_mem.1.1] at hd
    simp only [inner_zero_left, zero_add, real_inner_smul_left] at hd
    rw [sphereProj_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (P.g i), one_pow, ← sq, ← hcos₀] at hd
    convert hd using 1; linear_combination -(P.k₁ / P.κ) * Real.cos_sq_add_sin_sq θ₀
  have hpu₀_pos : 0 < ⟪p t₀, u₀⟫ := by
    have : ⟪p₀, u₀⟫ = Real.sin θ₀ := by
      simp only [u₀, radialProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [show ‖p₀‖⁻¹ * ‖p₀‖ ^ 2 = ‖p₀‖ by field_simp [hp₀_norm ▸ hsin₀_pos.ne'], hp₀_norm]
    exact this ▸ hsin₀_pos
  have hev_t : ∀ᶠ t in 𝓝[>] t₀,
      t ∈ Ioc t₀ T ∧ ⟪x t, g⟫ < ⟪(y₀ : E), g⟫ ∧ -1 < ⟪x t, g⟫ ∧ 0 < ⟪p t, u₀⟫ := by
    have hslope_fg := ((hasDerivAt_iff_tendsto_slope).1 hfg_deriv).mono_left
      (nhdsWithin_mono t₀ fun (z : ℝ) (h : z ∈ Ioi t₀) ↦ ne_of_gt h)
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt_T,
      hslope_fg.eventually (gt_mem_nhds (show -(P.k₁ / P.κ) * Real.sin θ₀ ^ 2 < 0 by
        nlinarith [div_pos P.hk₁ P.hκ, sq_pos_of_pos hsin₀_pos])),
      (hfg_deriv.continuousAt.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (tr.coe_eq ht₀_mem.1.1 ▸ hinner_Ioo.1)),
      (((hp_deriv t₀ ⟨le_rfl, ht₀_lt_T.le⟩).continuousAt.inner continuousAt_const).mono_left
        nhdsWithin_le_nhds).eventually (lt_mem_nhds hpu₀_pos)] with t ht_ioo hsl hgt1 hpu
    refine ⟨⟨ht_ioo.1, ht_ioo.2.le⟩, ?_, hgt1, hpu⟩
    have hsl' : (⟪x t, g⟫ - ⟪(y₀ : E), g⟫) / (t - t₀) < 0 := by
      simpa [slope_def_field, ← tr.coe_eq ht₀_mem.1.1] using hsl
    have hdiff_neg : ⟪x t, g⟫ - ⟪(y₀ : E), g⟫ < 0 :=
      ((div_neg_iff.1 hsl').resolve_left fun h ↦
        not_lt_of_gt (sub_pos.2 ht_ioo.1) h.2).1
    linarith
  obtain ⟨t, ht_ioc, hlt_cos, hgt_neg1, hpu_pos⟩ := hev_t.exists
  have ht_cc : t ∈ Icc t₀ T := ⟨ht_ioc.1.le, ht_ioc.2⟩
  set θt := Real.arccos ⟪x t, g⟫; have hlt1_cos : ⟪x t, g⟫ < 1 := hlt_cos.trans hinner_Ioo.2
  have hθ₀_lt_θt : θ₀ < θt := Real.arccos_lt_arccos hgt_neg1.le hlt_cos hinner_Ioo.2.le
  have hsint_pos : 0 < Real.sin θt :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 hlt1_cos) (Real.arccos_lt_pi.2 hgt_neg1)
  have hcost : Real.cos θt = ⟪x t, g⟫ := Real.cos_arccos hgt_neg1.le hlt1_cos.le
  have hxt_sph : x t ∈ sphere (0 : E) 1 :=
    trajectory_mem_sphere P hx0_sph hode (ht₀_mem.1.1.trans ht_cc.1)
  have hpt_eq : p t = Real.sin θt • u₀ := by
    have hq0 := sub_eq_zero.1 (hq_eq t ht_cc)
    have hpt_norm : ‖p t‖ = Real.sin θt := (sq_eq_sq₀ (norm_nonneg _) hsint_pos.le).1 (by
      simp only [p]; rw [norm_sphereProj_sq (P.g i).2,
        norm_eq_of_mem_sphere ⟨x t, hxt_sph⟩, one_pow, real_inner_comm, ← hcost]
      linear_combination -Real.cos_sq_add_sin_sq θt)
    have hn : ‖p t‖ = ‖⟪p t, u₀⟫ • u₀‖ := congrArg norm hq0
    rw [norm_smul, hu₀_norm, mul_one, Real.norm_of_nonneg hpu_pos.le] at hn
    rw [hq0, hn.symm.trans hpt_norm]
  have hp₀_eq : (y₀ : E) = Real.cos θ₀ • g + Real.sin θ₀ • u₀ := by
    have hp₀_def : sphereProj g (y₀ : E) = (y₀ : E) - ⟪g, (y₀ : E)⟫ • g :=
      sphereProj_apply g (y₀ : E)
    have hp₀_val : sphereProj g (y₀ : E) = Real.sin θ₀ • u₀ := by
      rw [tr.coe_eq ht₀_mem.1.1]; change p₀ = Real.sin θ₀ • u₀
      simp only [u₀, radialProj_apply, hp₀_norm, smul_smul, mul_inv_cancel₀ hsin₀_pos.ne',
        one_smul]
    rw [real_inner_comm, ← hcos₀, hp₀_val] at hp₀_def
    calc (y₀ : E)
      _ = ((y₀ : E) - Real.cos θ₀ • g) + Real.cos θ₀ • g := by abel
      _ = Real.sin θ₀ • u₀ + Real.cos θ₀ • g := by rw [← hp₀_def]
      _ = Real.cos θ₀ • g + Real.sin θ₀ • u₀ := add_comm _ _
  have hxt_eq : x t = Real.cos θt • g + Real.sin θt • u₀ := by
    have hpt_def : sphereProj g (x t) = x t - ⟪g, x t⟫ • g := sphereProj_apply g (x t)
    have hpt_val : sphereProj g (x t) = Real.sin θt • u₀ := hpt_eq
    rw [real_inner_comm, ← hcost, hpt_val] at hpt_def
    calc x t
      _ = (x t - Real.cos θt • g) + Real.cos θt • g := by abel
      _ = Real.sin θt • u₀ + Real.cos θt • g := by rw [← hpt_def]
      _ = Real.cos θt • g + Real.sin θt • u₀ := add_comm _ _
  set c₁ := Real.sin (θt - θ₀) / Real.sin θt; set c₂ := Real.sin θ₀ / Real.sin θt
  have hc₁_pos : 0 < c₁ := div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hθ₀_lt_θt)
    (by linarith [Real.arccos_lt_pi.2 hgt_neg1])) hsint_pos
  have hc₂_pos : 0 < c₂ := div_pos hsin₀_pos hsint_pos
  have hy₀_comb : (y₀ : E) = c₁ • g + c₂ • x t := by
    rw [hp₀_eq, hxt_eq]; simp only [c₁, c₂, Real.sin_sub, smul_add, smul_smul, ← add_assoc,
      ← add_smul]
    congr 1
    · congr 1; field_simp [hsint_pos.ne']; ring
    · congr 1; field_simp [hsint_pos.ne']
  let qVec : sphere (0 : E) 1 → E := fun y ↦ (y : E) - c₁ • g
  have hqVec_y₀ : qVec y₀ = c₂ • x t := by simp only [qVec]; rw [hy₀_comb]; abel
  have hqVec_y₀_ne : qVec y₀ ≠ 0 := by
    rw [hqVec_y₀]; exact smul_ne_zero hc₂_pos.ne'
      (norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hxt_sph]))
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.1 (isOpen_interior : IsOpen (interior (P.U i)))
  have hrad_V : radialProj (qVec y₀) ∈ V := by
    rw [hqVec_y₀, radialProj_smul_of_pos hc₂_pos, radialProj_eq_self_of_mem_sphere hxt_sph,
      ← tr.coe_eq (ht₀_mem.1.1.trans ht_cc.1), ← Set.mem_preimage, hV_eq]
    exact hIoc_int t ht_ioc
  have hrad_contAt : ContinuousAt (fun y : sphere (0 : E) 1 ↦ radialProj (qVec y)) y₀ :=
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hqVec_y₀_ne)).smul
      continuousAt_id).comp (f := qVec) (continuous_subtype_val.sub continuous_const).continuousAt
  refine hy₀_fr.2 (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [(isOpen_compl_singleton.preimage
    (continuous_subtype_val.sub continuous_const)).mem_nhds hqVec_y₀_ne,
    hrad_contAt.eventually (hV_open.mem_nhds hrad_V)] with y hy_ne hy_V
  have hy_ne' : qVec y ≠ 0 := by simpa using hy_ne
  let qy : sphere (0 : E) 1 := radialProjSphere (qVec y) hy_ne'
  have hqy_int : qy ∈ interior (P.U i) := by rw [← hV_eq]; exact hy_V
  refine (P.hg_star i).1.2.2 qy (interior_subset hqy_int)
    ((mem_geodesicSet_iff_mem_convexCone fun h ↦
      (P.hg_star i).1.2.1 (by rw [h, neg_neg]; exact interior_subset hqy_int)).2
      ⟨c₁, ‖qVec y‖, hc₁_pos.le, norm_nonneg _, ?_⟩)
  have hqy_eq : ‖qVec y‖ • (qy : E) = qVec y := by
    simp [qy, coe_radialProjSphere, radialProj_apply, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hy_ne')]
  rw [hqy_eq]; simp only [qVec, g]; abel

end ForwardInvariance

end Papers.arxiv_2509_02487
