module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10247.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Local Moving Frames, Unit Spheres, and Rolling-Matrix Counterexample

This module formalizes local $C^2$ submanifold parametrizations, local existence of $C^1$ moving
frames along curves on embedded $C^2$ submanifolds, the canonical embedded-submanifold and
tangent-space geometry of unit spheres $S^n \subset \mathbb{R}^{n+1}$, and the smooth equator
counterexample on $S^2 \subset \mathbb{R}^3$ for Constant Pinteaux and Gijs M. Tuynman, *The
rolling tangent space, a forgotten vision on parallel transport and geodesics*
(`arXiv:2510.10247v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10247.exists_localParametrization_of_isEmbeddedSubmanifold`: around any
  point $y \in M$ of an $n$-dimensional $C^2$ embedded submanifold $M \subset \mathbb{R}^\nu$,
  there exist open sets $U \subset \mathbb{R}^n$ and $W \subset \mathbb{R}^\nu$, a $C^2$
  parametrization $\psi : U \to \mathbb{R}^\nu$, and a $C^2$ coordinate map
  $\mathrm{coords} : W \to \mathbb{R}^n$ inverse on $M \cap W$ whose coordinate partial
  derivatives form a basis of $T_{\psi(u)} M$ for every $u \in U$.
- `Papers.arxiv_2510_10247.exists_local_movingFrame`,
  `Papers.arxiv_2510_10247.exists_Ioo_movingFrame`,
  `Papers.arxiv_2510_10247.exists_open_movingFrame`: local existence of $C^1$ moving frames
  along $C^1$ curves in $M$ on general nondegenerate intervals and on open intervals.
- `Papers.arxiv_2510_10247.isEmbeddedSubmanifold_unitSphere`,
  `Papers.arxiv_2510_10247.tangentSubspace_unitSphere`,
  `Papers.arxiv_2510_10247.mem_tangentSubspace_unitSphere_iff`: the unit sphere
  $S^n \subset \mathbb{R}^{n+1}$ is an $n$-dimensional $C^r$ embedded submanifold for every
  $r \in \mathbb{N}_{\infty,\omega}$, with tangent space $(\mathbb{R} \cdot p)^\perp$ at every
  $p \in S^n$.
- `Papers.arxiv_2510_10247.equatorS2`, `Papers.arxiv_2510_10247.equatorFrameS2`,
  `Papers.arxiv_2510_10247.rollingMatrix_equatorFrameS2_eq_zero`,
  `Papers.arxiv_2510_10247.counterexample_rollingMatrix_not_isUnit`: smooth regular equator
  curve and parallel orthonormal moving frame on $S^2 \subset \mathbb{R}^3$ satisfying all
  standing submanifold, regularity, and moving-frame hypotheses while $B(t) = 0 \notin
  \mathrm{GL}(2, \mathbb{R})$ for all $t \in \mathbb{R}$.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 2372–2388:
  `exists_localParametrization_of_isEmbeddedSubmanifold`, `exists_local_movingFrame`,
  `exists_Ioo_movingFrame`, `exists_open_movingFrame`.
- `RollingTanSpace260520_arXiv.tex` lines 1595–1597: `isEmbeddedSubmanifold_unitSphere`,
  `tangentSubspace_unitSphere`, `mem_tangentSubspace_unitSphere_iff`.
- `RollingTanSpace260520_arXiv.tex` line 2417:
  `equatorS2`, `equatorFrameS2`, `rollingMatrix_equatorFrameS2_eq_zero`,
  `counterexample_rollingMatrix_not_isUnit`.

## Formalization Notes

- In `\label{IngredientsUtilesPourExistenceEnCoordonnees}` (`RollingTanSpace260520_arXiv.tex`,
  line 2417, `arXiv:2510.10247v2`), the rolling ODE coefficient matrix is written as
  $B(t) \in \mathrm{GL}(n, \mathbb{R})$. On the curved 2-sphere $S^2 \subset \mathbb{R}^3$ along
  the smooth unit-speed equator $\gamma(t) = (\cos t, \sin t, 0)$ with the smooth moving frame
  $e_1(t) = (-\sin t, \cos t, 0)$, $e_2(t) = (0, 0, 1)$, all standing assumptions hold while
  $\Gamma(t) = 0$ and $B(t) = 0 \notin \mathrm{GL}(2, \mathbb{R})$ for every $t \in \mathbb{R}$
  (`counterexample_rollingMatrix_not_isUnit`). See `README.md#formalization-notes`.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix

namespace Papers.arxiv_2510_10247

/-! ### Local $C^2$ parametrizations and local existence of $C^1$ moving frames -/

section LocalParametrizationAndFrames

/-- Around any point $y \in M$ of an $n$-dimensional $C^2$ embedded submanifold
$M \subset \mathbb{R}^\nu$, slice charts yield open neighborhoods $U \subset \mathbb{R}^n$ and
$W \subset \mathbb{R}^\nu$, a $C^2$ local parametrization
$\psi : \mathbb{R}^n \to \mathbb{R}^\nu$, and a $C^2$ coordinate projection
$\mathrm{coords} : \mathbb{R}^\nu \to \mathbb{R}^n$ mutually inverse between $U$ and $M \cap W$
whose coordinate partial derivatives form a basis of $T_{\psi(u)} M$ at every $u \in U$. -/
theorem exists_localParametrization_of_isEmbeddedSubmanifold {ν n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {y : EuclideanSpace ℝ (Fin ν)} (hy : y ∈ M) :
    ∃ (U : Set (Fin n → ℝ)) (W : Set (EuclideanSpace ℝ (Fin ν)))
      (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
      (coords : EuclideanSpace ℝ (Fin ν) → (Fin n → ℝ)),
      IsOpen U ∧ IsOpen W ∧ y ∈ W ∧
      ContDiffOn ℝ 2 ψ U ∧ ContDiffOn ℝ 2 coords W ∧
      (∀ z ∈ M ∩ W, coords z ∈ U ∧ ψ (coords z) = z) ∧
      (∀ u ∈ U, ψ u ∈ M ∩ W ∧ coords (ψ u) = u) ∧
      ∀ u ∈ U,
        LinearIndependent ℝ (fun i ↦ fderiv ℝ ψ u (Pi.single i 1)) ∧
        Submodule.span ℝ (Set.range fun i ↦ fderiv ℝ ψ u (Pi.single i 1)) =
          tangentSubspace M (ψ u) := by
  obtain ⟨e, hysrc, hslice, he_mdiff, hesymm_mdiff⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).2 y hy
  let F := Fin n → ℝ
  let G := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin ν)) - n) → ℝ
  let inl0 : F →L[ℝ] F × G := ContinuousLinearMap.inl ℝ F G
  let fstL : F × G →L[ℝ] F := ContinuousLinearMap.fst ℝ F G
  let sndL : F × G →L[ℝ] G := ContinuousLinearMap.snd ℝ F G
  let U : Set F := inl0 ⁻¹' e.target
  let W : Set (EuclideanSpace ℝ (Fin ν)) := e.source
  let ψ : F → EuclideanSpace ℝ (Fin ν) := fun u ↦ e.symm (inl0 u)
  let coords : EuclideanSpace ℝ (Fin ν) → F := fun z ↦ fstL (e z)
  have hU_open : IsOpen U := e.open_target.preimage inl0.continuous
  have hW_open : IsOpen W := e.open_source
  have he_cd : ContDiffOn ℝ 2 e e.source := contMDiffOn_iff_contDiffOn.mp he_mdiff
  have hesymm_cd : ContDiffOn ℝ 2 e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_mdiff
  have hψ_cd : ContDiffOn ℝ 2 ψ U :=
    hesymm_cd.comp inl0.contDiff.contDiffOn fun _ hu ↦ hu
  have hcoords_cd : ContDiffOn ℝ 2 coords W := fstL.contDiff.comp_contDiffOn he_cd
  have hMW : ∀ z ∈ M ∩ W, coords z ∈ U ∧ ψ (coords z) = z := by
    rintro z ⟨hzM, hzW⟩
    have hsnd0 : (e z).2 = 0 := by
      simpa only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] using
        (hslice.mem_iff hzW).mp hzM
    have hez_eq : inl0 (coords z) = e z := Prod.ext rfl hsnd0.symm
    refine ⟨?_, ?_⟩
    · change inl0 (coords z) ∈ e.target
      rw [hez_eq]
      exact e.map_source hzW
    · change e.symm (inl0 (coords z)) = z
      rw [hez_eq]
      exact e.left_inv hzW
  have hU_inv : ∀ u ∈ U, ψ u ∈ M ∩ W ∧ coords (ψ u) = u := by
    intro u hu
    have hψW : ψ u ∈ W := e.map_target hu
    have heψ : e (ψ u) = inl0 u := e.right_inv hu
    have hψM : ψ u ∈ M := by
      refine (hslice.mem_iff hψW).mpr ?_
      rw [heψ]
      exact ⟨Set.mem_univ _, rfl⟩
    exact ⟨⟨hψM, hψW⟩, congrArg Prod.fst heψ⟩
  refine ⟨U, W, ψ, coords, hU_open, hW_open, hysrc, hψ_cd, hcoords_cd, hMW, hU_inv, ?_⟩
  intro u hu
  obtain ⟨⟨hψM, hψW⟩, -⟩ := hU_inv u hu
  have hψ_diff : DifferentiableAt ℝ ψ u :=
    (hψ_cd.contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by decide)
  have he_diff : DifferentiableAt ℝ e (ψ u) :=
    (he_cd.contDiffAt (hW_open.mem_nhds hψW)).differentiableAt (by decide)
  have hcomp_deriv : HasFDerivAt (e ∘ ψ) ((fderiv ℝ e (ψ u)).comp (fderiv ℝ ψ u)) u :=
    he_diff.hasFDerivAt.comp u hψ_diff.hasFDerivAt
  have hev : (e ∘ ψ) =ᶠ[nhds u] inl0 := by
    filter_upwards [hU_open.mem_nhds hu] with v hv
    exact e.right_inv hv
  have hinl_deriv : HasFDerivAt (e ∘ ψ) inl0 u := inl0.hasFDerivAt.congr_of_eventuallyEq hev
  have hcomp_eq : (fderiv ℝ e (ψ u)).comp (fderiv ℝ ψ u) = inl0 :=
    hcomp_deriv.unique hinl_deriv
  have hli : LinearIndependent ℝ (fun i : Fin n ↦ fderiv ℝ ψ u (Pi.single i 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : fderiv ℝ ψ u (∑ j, c j • Pi.single j (1 : ℝ)) = 0 := by
      simpa only [map_sum, map_smul] using hc
    have hproj := DFunLike.congr_fun hcomp_eq (∑ j, c j • Pi.single j (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, hsum, map_zero, inl0] at hproj
    have hw0 : ∑ j, c j • Pi.single j (1 : ℝ) = 0 := (Prod.mk.inj hproj).1.symm
    have hi := congrFun hw0 i
    simpa [Finset.sum_apply, Pi.single_apply] using hi
  have hker_tan : tangentSubspace M (ψ u) =
      LinearMap.ker (sndL.comp (fderiv ℝ e (ψ u))).toLinearMap := by
    rw [tangentSubspace_def,
      Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (by norm_num : (1 : ℕ∞ω) ≤ 2)
        hψW hψM hslice he_mdiff hesymm_mdiff,
      he_diff.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  have hmem_tan : ∀ i : Fin n, fderiv ℝ ψ u (Pi.single i 1) ∈ tangentSubspace M (ψ u) := by
    intro i
    rw [hker_tan, LinearMap.mem_ker]
    have hproj := DFunLike.congr_fun hcomp_eq (Pi.single i 1)
    change sndL ((fderiv ℝ e (ψ u)).comp (fderiv ℝ ψ u) (Pi.single i 1)) = 0
    rw [hproj]
    rfl
  have hspan_le :
      Submodule.span ℝ (Set.range fun i ↦ fderiv ℝ ψ u (Pi.single i 1)) ≤
        tangentSubspace M (ψ u) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem_tan i
  have hfin_span :
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun i ↦ fderiv ℝ ψ u (Pi.single i 1))) = n := by
    simpa using finrank_span_eq_card hli
  have hfin_tan : Module.finrank ℝ (tangentSubspace M (ψ u)) = n := by
    rw [tangentSubspace_def]
    exact hM.finrank_submanifoldTangentSubspace (by norm_num : (1 : ℕ∞ω) ≤ 2) hψM
  exact ⟨hli, Submodule.eq_of_le_of_finrank_eq hspan_le (hfin_span.trans hfin_tan.symm)⟩

/-- Around any parameter $s \in I$ of a $C^1$ curve $\gamma : \mathbb{R} \to \mathbb{R}^\nu$
mapping a nondegenerate interval $I \subset \mathbb{R}$ into an $n$-dimensional $C^2$ embedded
submanifold $M \subset \mathbb{R}^\nu$, there exist $a < s < b$ and a $C^1$ moving frame $e$ along
$\gamma$ on the nondegenerate relative subinterval $I \cap (a, b)$. -/
theorem exists_local_movingFrame {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ∃ (a b : ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)),
      a < s ∧ s < b ∧
      (I ∩ Set.Ioo a b).OrdConnected ∧
      (I ∩ Set.Ioo a b).Nontrivial ∧
      IsMovingFrame M n (I ∩ Set.Ioo a b) γ e := by
  obtain ⟨U, W, ψ, coords, hU_open, hW_open, hγsW, hψ_cd, hcoords_cd, hMW, -, hframe⟩ :=
    exists_localParametrization_of_isEmbeddedSubmanifold hM (hγM hs)
  have hpre : γ ⁻¹' W ∈ nhdsWithin s I :=
    (hγ.continuousOn s hs).preimage_mem_nhdsWithin (hW_open.mem_nhds hγsW)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let a : ℝ := s - δ
  let b : ℝ := s + δ
  let J : Set ℝ := I ∩ Set.Ioo a b
  have ha : a < s := by linarith
  have hb : s < b := by linarith
  have hJ_ord : J.OrdConnected := hI.inter Set.ordConnected_Ioo
  have hJ_nt : J.Nontrivial := by
    obtain ⟨r, hrI, hrs⟩ := hIn.exists_ne s
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · let t : ℝ := max r (s - δ / 2)
      have htI : t ∈ I :=
        hI.out hrI hs ⟨le_max_left _ _, max_le hlt.le (by linarith)⟩
      have htIoo : t ∈ Set.Ioo a b :=
        ⟨lt_of_lt_of_le (by dsimp [a]; linarith) (le_max_right _ _),
          lt_trans (max_lt hlt (by linarith)) hb⟩
      have hts : t < s := max_lt hlt (by linarith)
      exact ⟨s, ⟨hs, ha, hb⟩, t, ⟨htI, htIoo⟩, hts.ne'⟩
    · let t : ℝ := min r (s + δ / 2)
      have htI : t ∈ I :=
        hI.out hs hrI ⟨le_min hgt.le (by linarith), min_le_left _ _⟩
      have htIoo : t ∈ Set.Ioo a b :=
        ⟨lt_trans ha (lt_min hgt (by linarith)),
          lt_of_le_of_lt (min_le_right _ _) (by dsimp [b]; linarith)⟩
      have hst : s < t := lt_min hgt (by linarith)
      exact ⟨s, ⟨hs, ha, hb⟩, t, ⟨htI, htIoo⟩, hst.ne⟩
  have hmaps_W : Set.MapsTo γ J W := by
    rintro t ⟨htI, htIoo⟩
    have htball : t ∈ Metric.ball s δ := by
      rwa [Real.ball_eq_Ioo]
    exact hball ⟨htball, htI⟩
  have hmaps_U : Set.MapsTo (fun t ↦ coords (γ t)) J U :=
    fun t ht ↦ (hMW (γ t) ⟨hγM ht.1, hmaps_W ht⟩).1
  have hcoords_γ_cd : ContDiffOn ℝ 1 (fun t ↦ coords (γ t)) J :=
    (hcoords_cd.of_le one_le_two).comp (hγ.mono Set.inter_subset_left) hmaps_W
  have hfderiv_cd : ContDiffOn ℝ 1 (fderivWithin ℝ ψ U) U :=
    hψ_cd.fderivWithin hU_open.uniqueDiffOn (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  let e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν) :=
    fun i t ↦ fderiv ℝ ψ (coords (γ t)) (Pi.single i 1)
  have he_cd : ∀ i : Fin n, ContDiffOn ℝ 1 (e i) J := by
    intro i
    let evalL : ((Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin ν)) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) (Pi.single i 1)
    have hvec_U : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ ψ u (Pi.single i 1)) U :=
      (evalL.contDiff.comp_contDiffOn hfderiv_cd).congr fun u hu ↦ by
        simp [evalL, fderivWithin_of_isOpen hU_open hu]
    exact hvec_U.comp hcoords_γ_cd hmaps_U
  refine ⟨a, b, e, ha, hb, hJ_ord, hJ_nt, (isMovingFrame_def _ _ _ _ _).mpr ⟨he_cd, ?_⟩⟩
  intro t ht
  have hγt_MW : γ t ∈ M ∩ W := ⟨hγM ht.1, hmaps_W ht⟩
  obtain ⟨hu, hψ_eq⟩ := hMW (γ t) hγt_MW
  obtain ⟨hli, hspan⟩ := hframe (coords (γ t)) hu
  rw [hψ_eq] at hspan
  exact ⟨fun i ↦ hspan ▸ Submodule.subset_span ⟨i, rfl⟩, hli, hspan⟩

/-- Around any parameter $s$ in an open set $I \subset \mathbb{R}$ of a $C^1$ curve $\gamma$
mapping $I$ into an $n$-dimensional $C^2$ embedded submanifold $M \subset \mathbb{R}^\nu$, there
exist $a < s < b$ with $(a, b) \subset I$ and a $C^1$ moving frame along $\gamma$ on $(a, b)$. -/
theorem exists_Ioo_movingFrame {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {I : Set ℝ} (hIopen : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ∃ (a b : ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)),
      a < s ∧ s < b ∧ Set.Ioo a b ⊆ I ∧ IsMovingFrame M n (Set.Ioo a b) γ e := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIopen s hs
  let I₀ : Set ℝ := Set.Ioo (s - ε) (s + ε)
  have hI₀_sub : I₀ ⊆ I := by
    intro t ht
    apply hball
    rwa [Real.ball_eq_Ioo]
  have hsI₀ : s ∈ I₀ := ⟨by linarith, by linarith⟩
  have hI₀_nt : I₀.Nontrivial := nontrivial_of_isOpen_nonempty isOpen_Ioo ⟨s, hsI₀⟩
  obtain ⟨a₁, b₁, e, ha₁, hb₁, -, -, he⟩ :=
    exists_local_movingFrame hM Set.ordConnected_Ioo hI₀_nt (hγ.mono hI₀_sub)
      (hγM.mono_left hI₀_sub) hsI₀
  let a : ℝ := max (s - ε) a₁
  let b : ℝ := min (s + ε) b₁
  have hJ_eq : I₀ ∩ Set.Ioo a₁ b₁ = Set.Ioo a b := Set.Ioo_inter_Ioo
  rw [hJ_eq] at he
  exact ⟨a, b, e, max_lt hsI₀.1 ha₁, lt_min hsI₀.2 hb₁,
    (Set.Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)).trans hI₀_sub, he⟩

/-- Local existence of moving frames on open domains: for every $s \in I$ on an open subset
$I \subset \mathbb{R}$ and every $C^1$ curve $\gamma$ mapping $I$ into an $n$-dimensional $C^2$
embedded submanifold $M \subset \mathbb{R}^\nu$, there exist an open interval
$J \subset \mathbb{R}$ with $s \in J \subset I$ and a $C^1$ moving frame $e$ along $\gamma$ on
$J$. -/
theorem exists_open_movingFrame {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {I : Set ℝ} (hIopen : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ∃ (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)),
      IsOpen J ∧ J.OrdConnected ∧ s ∈ J ∧ J ⊆ I ∧ IsMovingFrame M n J γ e := by
  obtain ⟨a, b, e, ha, hb, hsub, he⟩ := exists_Ioo_movingFrame hM hIopen hγ hγM hs
  exact ⟨Set.Ioo a b, e, isOpen_Ioo, Set.ordConnected_Ioo, ⟨ha, hb⟩, hsub, he⟩

end LocalParametrizationAndFrames

/-! ### Canonical submanifold geometry of the unit sphere $S^n \subset \mathbb{R}^{n+1}$ -/

section UnitSphere

private noncomputable def sqNormEuclidean (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖ ^ 2

private theorem unitSphere_eq_preimage_sqNormEuclidean (m : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 = sqNormEuclidean m ⁻¹' {(1 : ℝ)} := by
  ext x
  simp only [Metric.mem_sphere, dist_zero_right, Set.mem_preimage, Set.mem_singleton_iff,
    sqNormEuclidean]
  simpa using (sq_eq_sq₀ (norm_nonneg x) zero_le_one).symm

private theorem contMDiff_sqNormEuclidean (m : ℕ) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) r (sqNormEuclidean m) :=
  (contDiff_norm_sq ℝ).contMDiff

private theorem mfderiv_sqNormEuclidean_apply {m : ℕ} (y v : EuclideanSpace ℝ (Fin m)) :
    @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) (sqNormEuclidean m) y v) =
      2 * ⟪y, v⟫_ℝ := by
  have h :
      @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) (sqNormEuclidean m) y v) =
        (2 • innerSL ℝ y) v :=
    DFunLike.congr_fun (hasStrictFDerivAt_norm_sq y).hasFDerivAt.hasMFDerivAt.mfderiv v
  have hr : (2 • innerSL ℝ y) v = 2 * ⟪y, v⟫_ℝ := by
    simp [two_smul]
    ring
  exact h.trans hr

private theorem isRegularValue_sqNormEuclidean_one (m : ℕ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) (sqNormEuclidean m) 1 := by
  rw [TauCeti.isRegularValue_iff]
  intro y hy
  rw [TauCeti.isRegularPoint_iff]
  intro c
  let c₀ : ℝ := @id ℝ c
  refine ⟨(c₀ / 2) • y, ?_⟩
  change
    @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) (sqNormEuclidean m) y
      ((c₀ / 2) • y)) = c₀
  have hy' : ‖y‖ ^ 2 = 1 := hy
  rw [mfderiv_sqNormEuclidean_apply, inner_smul_right, real_inner_self_eq_norm_sq, hy']
  ring

/-- The unit sphere $S^n \subset \mathbb{R}^{n+1}$ is an $n$-dimensional $C^r$ embedded
submanifold for every regularity order $r \in \mathbb{N}_{\infty,\omega}$. -/
theorem isEmbeddedSubmanifold_unitSphere (n : ℕ) (r : ℕ∞ω) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) r n
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine Manifold.isEmbeddedSubmanifold_mono_regularity (le_top : r ≤ (⊤ : ℕ∞ω)) ?_
  rw [unitSphere_eq_preimage_sqNormEuclidean]
  have hc : (𝓘(ℝ, ℝ)).IsInteriorPoint (1 : ℝ) := BoundarylessManifold.isInteriorPoint
  have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp [finrank_euclideanSpace]
  have hreg := Manifold.isEmbeddedSubmanifold_preimage_regularValue
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (J := 𝓘(ℝ, ℝ)) (r := ⊤)
    (by norm_num : (1 : ℕ∞ω) ≤ ⊤) (contMDiff_sqNormEuclidean (n + 1) ⊤) hc
    (isRegularValue_sqNormEuclidean_one (n + 1)) hdim
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - Module.finrank ℝ ℝ = n := by
    simp [finrank_euclideanSpace]
  rwa [hfin] at hreg

/-- At every point $p \in S^n \subset \mathbb{R}^{n+1}$, the intrinsic tangent subspace of the
unit sphere equals the orthogonal complement $(\mathbb{R} \cdot p)^\perp$. -/
theorem tangentSubspace_unitSphere {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) p =
      (Submodule.span ℝ {p})ᗮ := by
  have hp' : p ∈ sqNormEuclidean (n + 1) ⁻¹' {(1 : ℝ)} := by
    rwa [← unitSphere_eq_preimage_sqNormEuclidean]
  have hc : (𝓘(ℝ, ℝ)).IsInteriorPoint (1 : ℝ) := BoundarylessManifold.isInteriorPoint
  have hsub :
      tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) p =
        LinearMap.ker
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
            (sqNormEuclidean (n + 1)) p).toLinearMap := by
    rw [tangentSubspace_def, unitSphere_eq_preimage_sqNormEuclidean,
      Manifold.submanifoldTangentSubspace_preimage_regularValue
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (J := 𝓘(ℝ, ℝ)) (r := (2 : ℕ∞ω))
        (by norm_num : (1 : ℕ∞ω) ≤ 2) (contMDiff_sqNormEuclidean (n + 1) 2) hc
        (isRegularValue_sqNormEuclidean_one (n + 1)) hp']
  ext v
  have hmem :
      v ∈ tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) p ↔
        @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
          (sqNormEuclidean (n + 1)) p v) = 0 := by
    rw [hsub]
    rfl
  rw [hmem, mfderiv_sqNormEuclidean_apply, Submodule.mem_orthogonal_singleton_iff_inner_right,
    mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left two_ne_zero, Or.inr⟩

/-- A vector $v \in \mathbb{R}^{n+1}$ belongs to the tangent subspace $T_p S^n$ at $p \in S^n$ if
and only if $\langle p, v \rangle = 0$. -/
theorem mem_tangentSubspace_unitSphere_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v ∈ tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) p ↔
      ⟪p, v⟫_ℝ = 0 := by
  rw [tangentSubspace_unitSphere hp, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Simp-normal characterization of membership in $T_p S^n$ when $\|p\| = 1$. -/
@[simp]
theorem mem_tangentSubspace_unitSphere_iff_of_norm {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : ‖p‖ = 1) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v ∈ tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) p ↔
      ⟪p, v⟫_ℝ = 0 :=
  mem_tangentSubspace_unitSphere_iff (by simp [hp]) v

end UnitSphere

/-! ### Smooth regular equator curve and parallel moving frame on $S^2 \subset \mathbb{R}^3$ -/

section EquatorCounterexample

private noncomputable def mkEuclidean3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private theorem contDiff_mkEuclidean3 {r : ℕ∞ω} {f₀ f₁ f₂ : ℝ → ℝ}
    (h0 : ContDiff ℝ r f₀) (h1 : ContDiff ℝ r f₁) (h2 : ContDiff ℝ r f₂) :
    ContDiff ℝ r (fun t ↦ mkEuclidean3 (f₀ t) (f₁ t) (f₂ t)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem mkEuclidean3_eq_sum (a b c : ℝ) :
    mkEuclidean3 a b c =
      a • mkEuclidean3 1 0 0 + b • mkEuclidean3 0 1 0 + c • mkEuclidean3 0 0 1 := by
  ext i
  fin_cases i <;> simp [mkEuclidean3]

private theorem hasDerivAt_mkEuclidean3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) (h2 : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun τ ↦ mkEuclidean3 (f₀ τ) (f₁ τ) (f₂ τ)) (mkEuclidean3 d₀ d₁ d₂) t := by
  have hsum := ((h0.smul_const (mkEuclidean3 1 0 0)).add
    (h1.smul_const (mkEuclidean3 0 1 0))).add (h2.smul_const (mkEuclidean3 0 0 1))
  rw [← mkEuclidean3_eq_sum d₀ d₁ d₂] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ mkEuclidean3_eq_sum (f₀ τ) (f₁ τ) (f₂ τ))

private theorem inner_mkEuclidean3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪mkEuclidean3 a₀ a₁ a₂, mkEuclidean3 b₀ b₁ b₂⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [mkEuclidean3, mkEuclidean3, PiLp.inner_apply, Fin.sum_univ_three]
  change b₀ * a₀ + b₁ * a₁ + b₂ * a₂ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂
  ring

/-- The standard unit-speed equator $\gamma(t) = (\cos t, \sin t, 0)$ on the unit 2-sphere
$S^2 \subset \mathbb{R}^3$. -/
noncomputable def equatorS2 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]

theorem equatorS2_def (t : ℝ) :
    equatorS2 t = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] := by
  rfl

/-- The standard parallel orthonormal moving frame along `equatorS2` on
$S^2 \subset \mathbb{R}^3$, consisting of the tangent velocity $e_0(t) = (-\sin t, \cos t, 0)$
and the constant north-pole tangent vector $e_1(t) = (0, 0, 1)$. -/
noncomputable def equatorFrameS2 : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0],
    fun _ ↦ WithLp.toLp 2 ![0, 0, 1]]

theorem equatorFrameS2_def :
    equatorFrameS2 =
      ![fun t ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0],
        fun _ ↦ WithLp.toLp 2 ![0, 0, 1]] := by
  rfl

@[simp]
theorem equatorFrameS2_zero (t : ℝ) :
    equatorFrameS2 0 t = WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0] := by
  rfl

@[simp]
theorem equatorFrameS2_one (t : ℝ) :
    equatorFrameS2 1 t = WithLp.toLp 2 ![0, 0, 1] := by
  rfl

/-- Every point of `equatorS2` lies on the unit sphere $S^2 \subset \mathbb{R}^3$. -/
theorem equatorS2_mem_unitSphere (t : ℝ) :
    equatorS2 t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖equatorS2 t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪mkEuclidean3 (Real.cos t) (Real.sin t) 0,
      mkEuclidean3 (Real.cos t) (Real.sin t) 0⟫_ℝ = 1
    rw [inner_mkEuclidean3]
    have htrig := Real.cos_sq_add_sin_sq t
    nlinarith
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (equatorS2 t)])

/-- The equator curve `equatorS2` is of class $C^2$ on $\mathbb{R}$. -/
theorem contDiff_equatorS2 : ContDiff ℝ 2 equatorS2 :=
  contDiff_mkEuclidean3 Real.contDiff_cos Real.contDiff_sin contDiff_const

/-- At every parameter $t \in \mathbb{R}$, `equatorS2` has derivative `equatorFrameS2 0 t`. -/
theorem hasDerivAt_equatorS2 (t : ℝ) :
    HasDerivAt equatorS2 (equatorFrameS2 0 t) t :=
  hasDerivAt_mkEuclidean3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
    (hasDerivAt_const t (0 : ℝ))

/-- The velocity of `equatorS2` at $t$ equals the first frame vector `equatorFrameS2 0 t`. -/
theorem deriv_equatorS2 (t : ℝ) :
    deriv equatorS2 t = equatorFrameS2 0 t :=
  (hasDerivAt_equatorS2 t).deriv

/-- The equator curve `equatorS2` has unit speed everywhere on $\mathbb{R}$. -/
theorem norm_deriv_equatorS2 (t : ℝ) :
    ‖deriv equatorS2 t‖ = 1 := by
  rw [deriv_equatorS2]
  have hsq : ‖equatorFrameS2 0 t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪mkEuclidean3 (-Real.sin t) (Real.cos t) 0,
      mkEuclidean3 (-Real.sin t) (Real.cos t) 0⟫_ℝ = 1
    rw [inner_mkEuclidean3]
    have htrig := Real.sin_sq_add_cos_sq t
    nlinarith
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (equatorFrameS2 0 t)])

/-- The equator curve `equatorS2` is regular everywhere on $\mathbb{R}$. -/
theorem deriv_equatorS2_ne_zero (t : ℝ) :
    deriv equatorS2 t ≠ 0 := by
  intro h0
  have hnorm := norm_deriv_equatorS2 t
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The Gram matrix of `equatorFrameS2` is the $2 \times 2$ identity matrix at every $t \in
\mathbb{R}$. -/
theorem frameMetric_equatorFrameS2_eq_one (t : ℝ) :
    frameMetric equatorFrameS2 t = 1 := by
  ext j i
  rw [frameMetric_apply]
  fin_cases j <;> fin_cases i
  · simp only [Fin.zero_eta, Matrix.one_apply_eq]
    change ⟪mkEuclidean3 (-Real.sin t) (Real.cos t) 0,
      mkEuclidean3 (-Real.sin t) (Real.cos t) 0⟫_ℝ = 1
    rw [inner_mkEuclidean3]
    have htrig := Real.sin_sq_add_cos_sq t
    nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one]
    change ⟪mkEuclidean3 (-Real.sin t) (Real.cos t) 0, mkEuclidean3 0 0 1⟫_ℝ = 0
    rw [inner_mkEuclidean3]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta]
    change ⟪mkEuclidean3 0 0 1, mkEuclidean3 (-Real.sin t) (Real.cos t) 0⟫_ℝ = 0
    rw [inner_mkEuclidean3]
    ring
  · simp only [Fin.mk_one, Matrix.one_apply_eq]
    change ⟪mkEuclidean3 0 0 1, mkEuclidean3 0 0 1⟫_ℝ = 1
    rw [inner_mkEuclidean3]
    ring

/-- The pair `equatorFrameS2` is a global $C^1$ moving frame along `equatorS2` on the unit
2-sphere $S^2 \subset \mathbb{R}^3$. -/
theorem isMovingFrame_equatorFrameS2 :
    IsMovingFrame (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 Set.univ
      equatorS2 equatorFrameS2 := by
  rw [isMovingFrame_def]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact (contDiff_mkEuclidean3 Real.contDiff_sin.neg Real.contDiff_cos
        contDiff_const).contDiffOn
    · exact contDiff_const.contDiffOn
  · intro t _
    have hmem : ∀ i : Fin 2,
        equatorFrameS2 i t ∈
          tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (equatorS2 t) := by
      intro i
      rw [mem_tangentSubspace_unitSphere_iff (equatorS2_mem_unitSphere t)]
      fin_cases i
      · change ⟪mkEuclidean3 (Real.cos t) (Real.sin t) 0,
          mkEuclidean3 (-Real.sin t) (Real.cos t) 0⟫_ℝ = 0
        rw [inner_mkEuclidean3]
        ring
      · change ⟪mkEuclidean3 (Real.cos t) (Real.sin t) 0, mkEuclidean3 0 0 1⟫_ℝ = 0
        rw [inner_mkEuclidean3]
        ring
    have hli : LinearIndependent ℝ (fun i : Fin 2 ↦ equatorFrameS2 i t) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hgram : ∀ j : Fin 2, ⟪equatorFrameS2 j t, ∑ k, c k • equatorFrameS2 k t⟫_ℝ = 0 := by
        intro j
        rw [hc, inner_zero_right]
      have hcj := hgram i
      simp only [inner_sum, inner_smul_right, ← frameMetric_apply,
        frameMetric_equatorFrameS2_eq_one, Matrix.one_apply] at hcj
      simpa using hcj
    have hle :
        Submodule.span ℝ (Set.range fun i ↦ equatorFrameS2 i t) ≤
          tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (equatorS2 t) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hmem i
    have hfin_span :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ equatorFrameS2 i t)) = 2 := by
      simpa using finrank_span_eq_card hli
    have hfin_tan :
        Module.finrank ℝ
          (tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (equatorS2 t)) =
            2 := by
      rw [tangentSubspace_def]
      exact (isEmbeddedSubmanifold_unitSphere 2 2).finrank_submanifoldTangentSubspace
        (by norm_num : (1 : ℕ∞ω) ≤ 2) (equatorS2_mem_unitSphere t)
    exact ⟨hmem, hli, Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin_tan.symm)⟩

/-- Both frame fields of `equatorFrameS2` have derivatives orthogonal to $T_{\gamma(t)} S^2$, so
the connection coefficient matrix `frameGamma Set.univ equatorFrameS2 t` vanishes identically. -/
theorem frameGamma_equatorFrameS2_eq_zero (t : ℝ) :
    frameGamma Set.univ equatorFrameS2 t = 0 := by
  have hd0 : deriv (equatorFrameS2 0) t = -equatorS2 t := by
    have hd : HasDerivAt (equatorFrameS2 0)
        (mkEuclidean3 (-Real.cos t) (-Real.sin t) 0) t :=
      hasDerivAt_mkEuclidean3 (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
        (hasDerivAt_const t (0 : ℝ))
    rw [hd.deriv]
    ext k
    fin_cases k <;> simp [mkEuclidean3, equatorS2_def]
  have hd1 : deriv (equatorFrameS2 1) t = 0 :=
    deriv_const t (WithLp.toLp 2 ![0, 0, 1])
  ext i j
  rw [frameGamma_apply, derivWithin_univ]
  fin_cases j
  · simp only [Fin.zero_eta, hd0, inner_neg_right, Matrix.zero_apply, neg_eq_zero]
    fin_cases i
    · change ⟪mkEuclidean3 (-Real.sin t) (Real.cos t) 0,
        mkEuclidean3 (Real.cos t) (Real.sin t) 0⟫_ℝ = 0
      rw [inner_mkEuclidean3]
      ring
    · change ⟪mkEuclidean3 0 0 1, mkEuclidean3 (Real.cos t) (Real.sin t) 0⟫_ℝ = 0
      rw [inner_mkEuclidean3]
      ring
  · simp [hd1]

/-- For the smooth parallel moving frame `equatorFrameS2` along the equator of $S^2 \subset
\mathbb{R}^3$, the rolling ODE coefficient matrix $B(t)$ is identically zero. -/
theorem rollingMatrix_equatorFrameS2_eq_zero (t : ℝ) :
    rollingMatrix Set.univ equatorFrameS2 t = 0 := by
  rw [rollingMatrix_def, frameGamma_equatorFrameS2_eq_zero, Matrix.mul_zero, neg_zero]

/-- For every $t \in \mathbb{R}$, the rolling ODE coefficient matrix
`rollingMatrix Set.univ equatorFrameS2 t` is singular
($B(t) \notin \mathrm{GL}(2, \mathbb{R})$). -/
theorem not_isUnit_rollingMatrix_equatorFrameS2 (t : ℝ) :
    ¬ IsUnit (rollingMatrix Set.univ equatorFrameS2 t) := by
  rw [rollingMatrix_equatorFrameS2_eq_zero]
  exact not_isUnit_zero

/-- Bundled counterexample on the curved 2-sphere $S^2 \subset \mathbb{R}^3$: all standing
ambient-dimension, open-interval, $C^2$ embedded-submanifold, $C^2$ regular-curve, and $C^1$
moving-frame hypotheses hold for `(Metric.sphere 0 1, Set.univ, equatorS2, equatorFrameS2)`,
yet `rollingMatrix Set.univ equatorFrameS2 t` is never invertible in
$\mathrm{M}(2 \times 2, \mathbb{R})$. -/
theorem counterexample_rollingMatrix_not_isUnit :
    0 < (3 : ℕ) ∧
      IsOpen (Set.univ : Set ℝ) ∧
      (Set.univ : Set ℝ).OrdConnected ∧
      (Set.univ : Set ℝ).Nontrivial ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ContDiffOn ℝ 2 equatorS2 Set.univ ∧
      Set.MapsTo equatorS2 Set.univ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ t ∈ (Set.univ : Set ℝ), deriv equatorS2 t ≠ 0) ∧
      IsMovingFrame (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 Set.univ
        equatorS2 equatorFrameS2 ∧
      ∀ t, ¬ IsUnit (rollingMatrix Set.univ equatorFrameS2 t) :=
  ⟨by decide,
    isOpen_univ,
    Set.ordConnected_univ,
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩,
    isEmbeddedSubmanifold_unitSphere 2 2,
    contDiff_equatorS2.contDiffOn,
    fun t _ ↦ equatorS2_mem_unitSphere t,
    fun t _ ↦ deriv_equatorS2_ne_zero t,
    isMovingFrame_equatorFrameS2,
    not_isUnit_rollingMatrix_equatorFrameS2⟩

end EquatorCounterexample

end Papers.arxiv_2510_10247
