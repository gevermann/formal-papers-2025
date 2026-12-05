module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.ProjPairOperator
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Intersection Diffeomorphism and Connected Separation (`arxiv-2510.07480`)

Analytical and geometric foundations for curve-independent projection pair operators
$\mathcal{P} = (\mathfrak{p}_1, \mathfrak{p}_2)$ on open bounded connected planar domains
$\Omega \subset \mathbb{R}^2$, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
1. **Intersection diffeomorphism (`rayPairPartialHomeomorph` and `intersectionMap`)**: equivalence
   of `IsCurveIndependent P` with openness of $\Upsilon = \mathrm{rayPairDomain}$ and existence of a
   $\mathcal{C}^1$ left inverse $X \colon \Upsilon \to \Omega$ to $(\rho_1, \rho_2)$, plus measure
   and almost-everywhere transfer between $\Omega$ and $\Upsilon$.
2. **Swap and quadruple-domain regularity**: invariance of curve independence and dense $L^2$
   range under swapping $(\mathfrak{p}_1, \mathfrak{p}_2) \mapsto (\mathfrak{p}_2, \mathfrak{p}_1)$,
   and openness of the quadruple ray-pair domain $\widehat{\Upsilon}$.
3. **Connected separation on $R_1$ and $R_2$**: if measurable (or a.e. strongly measurable)
   functions $h_1$ on $R_1$ and $h_2$ on $R_2$ satisfy $h_1(\rho_1(x)) = h_2(\rho_2(x))$ a.e. on
   $\Omega$ under curve independence, both coincide a.e. with a single constant $c \in \mathbb{R}$.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal

namespace ProjPairOperator

/-! ### 1. Intersection Diffeomorphism and Measure Transfer -/
section IntersectionDiffeomorph
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
private noncomputable def rayPairDerivEquiv (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  let hbij := IsCurveIndependent.bijective_fderiv_rayPairMap (P := P) x hx
  ContinuousLinearEquiv.ofBijective (fderiv ℝ P.rayPairMap x)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
private lemma coe_rayPairDerivEquiv (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (rayPairDerivEquiv P hx : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) = fderiv ℝ P.rayPairMap x := by
  ext v <;> rfl
private lemma exists_localSymm_nhds (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ContinuousAt g (P.rayPairMap x) ∧
      ∀ᶠ q' in 𝓝 (P.rayPairMap x),
        g q' ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ P.rayPairMap (g q') = q' := by
  have hf : ContDiffAt ℝ 1 P.rayPairMap x :=
    P.contDiffOn_rayPairMap.contDiffAt (Ω.isOpen.mem_nhds hx)
  have hf' : HasFDerivAt P.rayPairMap
      (rayPairDerivEquiv P hx : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) x := by
    rw [coe_rayPairDerivEquiv]; exact (P.differentiableAt_rayPairMap hx).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph P.rayPairMap hf' one_ne_zero
  have he_coe : (e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = P.rayPairMap :=
    hf.toOpenPartialHomeomorph_coe hf' one_ne_zero
  have hx_src : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have hqx_tgt : P.rayPairMap x ∈ e.target :=
    hf.image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero
  let V : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hV_open : IsOpen V := e.continuousOn_invFun.isOpen_inter_preimage e.open_target Ω.isOpen
  have hqx_V : P.rayPairMap x ∈ V := ⟨hqx_tgt, by
    change e.symm (P.rayPairMap x) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    rw [← congrFun he_coe x, e.left_inv hx_src]; exact hx⟩
  refine ⟨e.symm, e.continuousAt_symm hqx_tgt, ?_⟩
  filter_upwards [hV_open.mem_nhds hqx_V] with q' ⟨hq'_tgt, hq'_Ω⟩
  exact ⟨hq'_Ω, (congrFun he_coe (e.symm q')).symm.trans (e.right_inv hq'_tgt)⟩
/-- Under `IsCurveIndependent P`, the joint ray-pair domain $\Upsilon = (\rho_1, \rho_2)(\Omega)$
is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_rayPairDomain (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    IsOpen P.rayPairDomain := by
  rw [isOpen_iff_mem_nhds]; intro q hq
  obtain ⟨x, hx, rfl⟩ := P.mem_rayPairDomain_iff.mp hq
  obtain ⟨g, _, hg⟩ := exists_localSymm_nhds P hx
  exact hg.mono fun _ ⟨hgΩ, hgq⟩ ↦ P.mem_rayPairDomain_iff.mpr ⟨g _, hgΩ, hgq⟩
/-- Under `IsCurveIndependent P`, `P.rayPairMap` restricts to an `OpenPartialHomeomorph` from
$\Omega$ onto $\Upsilon = \mathrm{rayPairDomain}$. -/
noncomputable def rayPairPartialHomeomorph (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) where
  toFun := P.rayPairMap
  invFun := Function.invFunOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  source := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  target := P.rayPairDomain
  map_source' _ hx := P.mem_rayPairDomain_iff.mpr ⟨_, hx, rfl⟩
  map_target' _ hq := Function.invFunOn_mem (P.mem_rayPairDomain_iff.mp hq)
  left_inv' _ hx := (IsCurveIndependent.injOn_rayPairMap (P := P)).leftInvOn_invFunOn hx
  right_inv' _ hq := Function.invFunOn_eq (P.mem_rayPairDomain_iff.mp hq)
  open_source := Ω.isOpen
  open_target := P.isOpen_rayPairDomain
  continuousOn_toFun := P.contDiffOn_rayPairMap.continuousOn
  continuousOn_invFun := by
    intro q hq; obtain ⟨x, hx, rfl⟩ := P.mem_rayPairDomain_iff.mp hq
    obtain ⟨g, hg_cont, hg_ev⟩ := exists_localSymm_nhds P hx
    refine (hg_cont.congr ?_).continuousWithinAt
    filter_upwards [hg_ev] with q' ⟨hgΩ, hgq⟩
    calc
      g q' = Function.invFunOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          (P.rayPairMap (g q')) :=
        ((IsCurveIndependent.injOn_rayPairMap (P := P)).leftInvOn_invFunOn hgΩ).symm
      _ = Function.invFunOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2))) q' := by rw [hgq]

lemma rayPairPartialHomeomorph_def (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    P.rayPairPartialHomeomorph =
      { toFun := P.rayPairMap
        invFun := Function.invFunOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        source := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        target := P.rayPairDomain
        map_source' := fun _ hx ↦ P.mem_rayPairDomain_iff.mpr ⟨_, hx, rfl⟩
        map_target' := fun _ hq ↦ Function.invFunOn_mem (P.mem_rayPairDomain_iff.mp hq)
        left_inv' := fun _ hx ↦
          (IsCurveIndependent.injOn_rayPairMap (P := P)).leftInvOn_invFunOn hx
        right_inv' := fun _ hq ↦ Function.invFunOn_eq (P.mem_rayPairDomain_iff.mp hq)
        open_source := Ω.isOpen
        open_target := P.isOpen_rayPairDomain
        continuousOn_toFun := P.contDiffOn_rayPairMap.continuousOn
        continuousOn_invFun := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := P.mem_rayPairDomain_iff.mp hq
          obtain ⟨g, hg_cont, hg_ev⟩ := exists_localSymm_nhds P hx
          refine (hg_cont.congr ?_).continuousWithinAt
          filter_upwards [hg_ev] with q' ⟨hgΩ, hgq⟩
          calc
            g q' = Function.invFunOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
                (P.rayPairMap (g q')) :=
              ((IsCurveIndependent.injOn_rayPairMap (P := P)).leftInvOn_invFunOn hgΩ).symm
            _ = Function.invFunOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2))) q' := by
              rw [hgq] } := by
  unfold rayPairPartialHomeomorph; rfl

@[simp, grind =] theorem rayPairPartialHomeomorph_source (P : ProjPairOperator Ω)
    [IsCurveIndependent P] :
    P.rayPairPartialHomeomorph.source = (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [rayPairPartialHomeomorph_def]
@[simp, grind =] theorem rayPairPartialHomeomorph_target (P : ProjPairOperator Ω)
    [IsCurveIndependent P] : P.rayPairPartialHomeomorph.target = P.rayPairDomain := by
  rw [rayPairPartialHomeomorph_def]
@[simp, grind =] theorem rayPairPartialHomeomorph_apply (P : ProjPairOperator Ω)
    [IsCurveIndependent P] (x : EuclideanSpace ℝ (Fin 2)) :
    P.rayPairPartialHomeomorph x = P.rayPairMap x := by
  rw [rayPairPartialHomeomorph_def]; rfl
/-- Intersection-point map $X \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}^2$ inverse to the
ray-pair map $(\rho_1, \rho_2)$ on $\Upsilon = \mathrm{rayPairDomain}$. -/
noncomputable def intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := P.rayPairPartialHomeomorph.symm
lemma intersectionMap_def (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    P.intersectionMap = P.rayPairPartialHomeomorph.symm := by
  unfold intersectionMap; rfl
@[simp, grind =] theorem rayPairPartialHomeomorph_symm_apply (P : ProjPairOperator Ω)
    [IsCurveIndependent P] (q : ℝ × ℝ) :
    P.rayPairPartialHomeomorph.symm q = P.intersectionMap q := by
  rw [intersectionMap_def]
/-- Left-inverse identity $X(\rho_1(x), \rho_2(x)) = x$ for $x \in \Omega$. -/
@[grind =] theorem intersectionMap_rayPairMap (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    P.intersectionMap (P.rayPairMap x) = x := by
  rw [intersectionMap_def]; exact P.rayPairPartialHomeomorph.left_inv hx
@[simp, grind =] theorem intersectionMap_curve_symm_fst (P : ProjPairOperator Ω)
    [IsCurveIndependent P] {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    P.intersectionMap ((P.first.curve.symm x).1, (P.second.curve.symm x).1) = x := by
  rw [← P.first.rayInv_apply, ← P.second.rayInv_apply, ← P.rayPairMap_apply]
  exact P.intersectionMap_rayPairMap hx
/-- Right-inverse identity $(\rho_1, \rho_2)(X(q)) = q$ for $q \in \Upsilon$. -/
@[grind =] theorem rayPairMap_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) :
    P.rayPairMap (P.intersectionMap q) = q := by
  rw [intersectionMap_def]; exact P.rayPairPartialHomeomorph.right_inv hq
/-- For every $q \in \Upsilon$, the intersection point $X(q)$ lies in $\Omega$. -/
theorem intersectionMap_mem_domain (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) :
    P.intersectionMap q ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [intersectionMap_def]; exact P.rayPairPartialHomeomorph.map_target hq
/-- First ray-coordinate recovery $\rho_1(X(q)) = q_1$ for $q \in \Upsilon$. -/
@[grind =] theorem first_rayInv_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) :
    P.first.rayInv (P.intersectionMap q) = q.1 := by
  have h := congrArg Prod.fst (P.rayPairMap_intersectionMap hq); rwa [P.rayPairMap_apply] at h
@[simp, grind =] theorem first_curve_symm_fst_intersectionMap (P : ProjPairOperator Ω)
    [IsCurveIndependent P] {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) :
    (P.first.curve.symm (P.intersectionMap q)).1 = q.1 := by
  rw [← P.first.rayInv_apply]; exact P.first_rayInv_intersectionMap hq
/-- Second ray-coordinate recovery $\rho_2(X(q)) = q_2$ for $q \in \Upsilon$. -/
@[grind =] theorem second_rayInv_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) :
    P.second.rayInv (P.intersectionMap q) = q.2 := by
  have h := congrArg Prod.snd (P.rayPairMap_intersectionMap hq); rwa [P.rayPairMap_apply] at h
@[simp, grind =] theorem second_curve_symm_fst_intersectionMap (P : ProjPairOperator Ω)
    [IsCurveIndependent P] {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) :
    (P.second.curve.symm (P.intersectionMap q)).1 = q.2 := by
  rw [← P.second.rayInv_apply]; exact P.second_rayInv_intersectionMap hq

/-- `P.intersectionMap` maps $\Upsilon$ into $\Omega$. -/
theorem mapsTo_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    Set.MapsTo P.intersectionMap P.rayPairDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun _ hq ↦ P.intersectionMap_mem_domain hq

/-- `P.intersectionMap` is $\mathcal{C}^1$ at every $q \in \Upsilon$. -/
theorem contDiffAt_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) : ContDiffAt ℝ 1 P.intersectionMap q := by
  rw [intersectionMap_def]
  have hx : P.rayPairPartialHomeomorph.symm q ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    P.rayPairPartialHomeomorph.map_target hq
  have hf' : HasFDerivAt P.rayPairPartialHomeomorph
      (rayPairDerivEquiv P hx : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
      (P.rayPairPartialHomeomorph.symm q) := by
    rw [coe_rayPairDerivEquiv]; exact (P.differentiableAt_rayPairMap hx).hasFDerivAt
  exact P.rayPairPartialHomeomorph.contDiffAt_symm hq hf'
    (P.contDiffOn_rayPairMap.contDiffAt (Ω.isOpen.mem_nhds hx))
/-- `P.intersectionMap` is $\mathcal{C}^1$ on the open domain $\Upsilon$. -/
theorem contDiffOn_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    ContDiffOn ℝ 1 P.intersectionMap P.rayPairDomain :=
  fun _ hq ↦ (P.contDiffAt_intersectionMap hq).contDiffWithinAt
/-- `P.intersectionMap` is differentiable at every $q \in \Upsilon$. -/
theorem differentiableAt_intersectionMap (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) : DifferentiableAt ℝ P.intersectionMap q :=
  (P.contDiffAt_intersectionMap hq).differentiableAt one_ne_zero
/-- Uniqueness of the intersection map on $\Upsilon$: any left inverse $X$ to `P.rayPairMap` on
$\Omega$ agrees with `P.intersectionMap` at every $q \in \Upsilon$. -/
theorem intersectionMap_eq_of_leftInvOn (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {X : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), X (P.rayPairMap x) = x)
    {q : ℝ × ℝ} (hq : q ∈ P.rayPairDomain) : X q = P.intersectionMap q := by
  obtain ⟨x, hx, rfl⟩ := P.mem_rayPairDomain_iff.mp hq
  rw [hX x hx, P.intersectionMap_rayPairMap hx]
/-- Curve independence holds if and only if $\Upsilon = \mathrm{rayPairDomain}$ is open and there
exists a $\mathcal{C}^1$ map $X$ on $\Upsilon$ satisfying $X(\rho_1(x), \rho_2(x)) = x$ for all
$x \in \Omega$. -/
theorem isCurveIndependent_iff_exists_contDiffOn_leftInv (P : ProjPairOperator Ω) :
    IsCurveIndependent P ↔
      IsOpen P.rayPairDomain ∧
        ∃ X : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 X P.rayPairDomain ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), X (P.rayPairMap x) = x := by
  refine ⟨fun _ ↦ ⟨P.isOpen_rayPairDomain, P.intersectionMap, P.contDiffOn_intersectionMap,
    fun _ hx ↦ P.intersectionMap_rayPairMap hx⟩, ?_⟩
  rintro ⟨hopen, X, hX_diff, hX_inv⟩
  have hinj : Set.InjOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hX_inv x₁ hx₁, heq, hX_inv x₂ hx₂]
  refine IsCurveIndependent.of_planarInvJacDet_ne_zero hinj fun x hx ↦ ?_
  have hqx : P.rayPairMap x ∈ P.rayPairDomain := P.mem_rayPairDomain_iff.mpr ⟨x, hx, rfl⟩
  have hdX : DifferentiableAt ℝ X (P.rayPairMap x) :=
    ((hX_diff (P.rayPairMap x) hqx).differentiableWithinAt one_ne_zero).differentiableAt
      (hopen.mem_nhds hqx)
  have hev : (X ∘ P.rayPairMap) =ᶠ[𝓝 x] id := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using hX_inv y hy
  have hcomp : (fderiv ℝ X (P.rayPairMap x)).comp (fderiv ℝ P.rayPairMap x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← fderiv_comp x hdX (P.differentiableAt_rayPairMap hx), hev.fderiv_eq, fderiv_id]
  let B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (planarEuclideanEquiv.symm.toContinuousLinearMap.comp
      (fderiv ℝ X (P.rayPairMap x))).toLinearMap
  let A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    ((fderiv ℝ P.rayPairMap x).comp planarEuclideanEquiv.toContinuousLinearMap).toLinearMap
  have hBA : B.comp A = LinearMap.id := LinearMap.ext fun v ↦ by
    change planarEuclideanEquiv.symm (fderiv ℝ X (P.rayPairMap x)
      (fderiv ℝ P.rayPairMap x (planarEuclideanEquiv v))) = v
    have hv := DFunLike.congr_fun hcomp (planarEuclideanEquiv v)
    change fderiv ℝ X (P.rayPairMap x) (fderiv ℝ P.rayPairMap x (planarEuclideanEquiv v)) =
      planarEuclideanEquiv v at hv
    rw [hv, planarEuclideanEquiv.symm_apply_apply]
  have hdet : LinearMap.det B * planarInvJacDet P.rayPairMap x = 1 := by
    rw [planarInvJacDet_def, ← LinearMap.det_comp, hBA, LinearMap.det_id]
  exact right_ne_zero_of_mul_eq_one hdet
/-- Curve independence holds if and only if $\Upsilon = \mathrm{rayPairDomain}$ is open and there
exists a $\mathcal{C}^1$ map $X \colon \Upsilon \to \Omega$ satisfying
$X(\rho_1(x), \rho_2(x)) = x$ for all $x \in \Omega$. -/
theorem isCurveIndependent_iff_isOpen_and_exists_leftInv (P : ProjPairOperator Ω) :
    IsCurveIndependent P ↔
      IsOpen P.rayPairDomain ∧
        ∃ X : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
          Set.MapsTo X P.rayPairDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
          ContDiffOn ℝ 1 X P.rayPairDomain ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), X (P.rayPairMap x) = x := by
  rw [P.isCurveIndependent_iff_exists_contDiffOn_leftInv]
  refine and_congr_right fun _ ↦ ⟨fun ⟨X, hdiff, hinv⟩ ↦ ⟨X, ?_, hdiff, hinv⟩,
    fun ⟨X, _, hdiff, hinv⟩ ↦ ⟨X, hdiff, hinv⟩⟩
  rintro q hq; obtain ⟨x, hx, rfl⟩ := P.mem_rayPairDomain_iff.mp hq; rw [hinv x hx]; exact hx
/-- `P.rayPairMap` sends Lebesgue null subsets of $\Omega$ to Lebesgue null subsets of
$\mathbb{R} \times \mathbb{R}$. -/
theorem volume_rayPairMap_image_eq_zero (P : ProjPairOperator Ω)
    {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hsΩ : s ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hs : volume s = 0) :
    volume (P.rayPairMap '' s) = 0 :=
  volume_image_eq_zero_of_differentiableOn_planar_inv
    (fun _ hx ↦ (P.differentiableAt_rayPairMap (hsΩ hx)).differentiableWithinAt) hs
/-- Under `IsCurveIndependent P`, `P.intersectionMap` sends Lebesgue null subsets of $\Upsilon$ to
Lebesgue null subsets of $\mathbb{R}^2$. -/
theorem volume_intersectionMap_image_eq_zero (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {t : Set (ℝ × ℝ)} (ht : t ⊆ P.rayPairDomain) (ht₀ : volume t = 0) :
    volume (P.intersectionMap '' t) = 0 :=
  volume_image_eq_zero_of_differentiableOn_planar
    (fun _ hq ↦ (P.differentiableAt_intersectionMap (ht hq)).differentiableWithinAt) ht₀
/-- Almost-everywhere equivalence between $\Upsilon$ and $\Omega$ along `P.rayPairMap` under
`IsCurveIndependent P`. -/
theorem ae_rayPairDomain_iff (P : ProjPairOperator Ω) [IsCurveIndependent P] {p : ℝ × ℝ → Prop} :
    (∀ᵐ q ∂volume.restrict P.rayPairDomain, p q) ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), p (P.rayPairMap x) := by
  rw [ae_restrict_iff' P.isOpen_rayPairDomain.measurableSet,
    ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff, ae_iff]
  let T : Set (ℝ × ℝ) := {q | ¬(q ∈ P.rayPairDomain → p q)}
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ¬(x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → p (P.rayPairMap x))}
  have hTS : T ⊆ P.rayPairMap '' S := fun q hq ↦ by
    obtain ⟨hqΥ, hnp⟩ := Classical.not_imp.mp hq
    refine ⟨P.intersectionMap q, ?_, P.rayPairMap_intersectionMap hqΥ⟩
    exact fun h ↦ hnp (P.rayPairMap_intersectionMap hqΥ ▸ h (P.intersectionMap_mem_domain hqΥ))
  have hST : S ⊆ P.intersectionMap '' T := fun x hx ↦ by
    obtain ⟨hxΩ, hnp⟩ := Classical.not_imp.mp hx
    refine ⟨P.rayPairMap x, ?_, P.intersectionMap_rayPairMap hxΩ⟩
    exact fun h ↦ hnp (h (P.mem_rayPairDomain_iff.mpr ⟨x, hxΩ, rfl⟩))
  have hT_sub : T ⊆ P.rayPairDomain := fun _ hq ↦ (Classical.not_imp.mp hq).1
  have hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx ↦ (Classical.not_imp.mp hx).1
  exact ⟨fun hT ↦ measure_mono_null hST (P.volume_intersectionMap_image_eq_zero hT_sub hT),
    fun hS ↦ measure_mono_null hTS (P.volume_rayPairMap_image_eq_zero hS_sub hS)⟩
/-- Almost-everywhere equivalence between $\Omega$ and $\Upsilon$ along `P.intersectionMap` under
`IsCurveIndependent P`. -/
theorem ae_domain_iff_rayPairDomain (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), p x) ↔
      ∀ᵐ q ∂volume.restrict P.rayPairDomain, p (P.intersectionMap q) := by
  rw [P.ae_rayPairDomain_iff]; refine eventually_congr ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [P.intersectionMap_rayPairMap hx]
/-- Swapping the two components of `P` preserves `IsCurveIndependent`. -/
theorem isCurveIndependent_swap (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    IsCurveIndependent P.swap := by
  rw [P.swap.isCurveIndependent_iff_exists_contDiffOn_leftInv]
  refine ⟨P.swap_rayPairDomain ▸ P.isOpen_rayPairDomain.preimage continuous_swap,
    P.intersectionMap ∘ Prod.swap,
    P.contDiffOn_intersectionMap.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun _ hq ↦ by rwa [P.swap_rayPairDomain] at hq,
    fun x hx ↦ ?_⟩
  simp only [Function.comp_apply, swap_rayPairMap_apply, Prod.swap_swap]
  exact P.intersectionMap_rayPairMap hx
/-- Under `IsCurveIndependent P`, the quadruple ray-pair domain $\widehat{\Upsilon}$ is open. -/
theorem isOpen_quadRayPairDomain (P : ProjPairOperator Ω) [IsCurveIndependent P] :
    IsOpen P.quadRayPairDomain := by
  have heq : P.quadRayPairDomain =
      ((fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ (u.1.1, u.2.1)) ⁻¹' P.rayPairDomain) ∩
      (((fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ (u.1.2, u.2.1)) ⁻¹' P.rayPairDomain) ∩
      (((fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ (u.1.1, u.2.2)) ⁻¹' P.rayPairDomain) ∩
      ((fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ (u.1.2, u.2.2)) ⁻¹' P.rayPairDomain))) := by
    ext u; simp only [mem_quadRayPairDomain_iff, mem_inter_iff, mem_preimage]
  rw [heq]
  have hU := P.isOpen_rayPairDomain
  exact (hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).inter <|
    (hU.preimage ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).inter <|
    (hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))).inter <|
    hU.preimage ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

/-- Metric characterization of `DenseRange P.toLp2` in the product Hilbert space
`ProjPairLp2 P` ($L^2(R_1) \times L^2(R_2)$). -/
theorem denseRange_toLp2_iff_forall_exists_norm_sub_le (P : ProjPairOperator Ω) :
    DenseRange P.toLp2 ↔
      ∀ (g : ProjPairLp2 P) {δ : ℝ}, 0 < δ → ∃ f : 𝓓(Ω, ℝ), ‖g - P.toLp2 f‖ ≤ δ := by
  refine ⟨fun hdense g δ hδ ↦ ?_, fun happrox g ↦ ?_⟩
  · obtain ⟨_, ⟨f, rfl⟩, hlt⟩ := Metric.mem_closure_iff.mp (hdense g) δ hδ
    rw [dist_eq_norm] at hlt; exact ⟨f, hlt.le⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨f, hle⟩ := happrox g (half_pos hε)
    exact ⟨P.toLp2 f, mem_range_self f, by rw [dist_eq_norm]; exact hle.trans_lt (half_lt_self hε)⟩

/-- `P.swap.toLp2` has dense range if and only if `P.toLp2` has dense range. -/
theorem denseRange_swap_toLp2_iff (P : ProjPairOperator Ω) :
    DenseRange P.swap.toLp2 ↔ DenseRange P.toLp2 := by
  rw [P.swap.denseRange_toLp2_iff_forall_exists_norm_sub_le,
    P.denseRange_toLp2_iff_forall_exists_norm_sub_le]
  refine ⟨fun h g _ hδ ↦ ?_, fun h g _ hδ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h (P.swapLp2 g) hδ
    exact ⟨f, by rwa [← P.swapLp2_toLp2, ← map_sub, P.swapLp2.norm_map] at hf⟩
  · obtain ⟨f, hf⟩ := h (P.swapLp2.symm g) hδ
    have hnorm : ‖g - P.swap.toLp2 f‖ = ‖P.swapLp2.symm g - P.toLp2 f‖ := by
      rw [← P.swapLp2.symm.norm_map, map_sub]; congr 2
      rw [← P.swapLp2_toLp2, P.swapLp2.symm_apply_apply]
    exact ⟨f, hnorm ▸ hf⟩
end IntersectionDiffeomorph

/-! ### 2. Connected Separation on Ray Domains -/
section ConnectedSeparation
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
private lemma ae_restrict_neBot_of_isOpen {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    (ae (volume.restrict U)).NeBot := by
  rw [ae_neBot]; intro h0
  have hpos : 0 < volume U := hU_open.measure_pos volume hU_ne
  rw [← Measure.restrict_apply_univ, h0] at hpos; simp at hpos
private lemma exists_const_ae_eq_on_prod_open {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) {U₁ U₂ : Set ℝ} (hU₁_open : IsOpen U₁) (hU₁_ne : U₁.Nonempty)
    (hU₂_open : IsOpen U₂) (hU₂_ne : U₂.Nonempty)
    (heq : ∀ᵐ q ∂volume.restrict (U₁ ×ˢ U₂), h₁ q.1 = h₂ q.2) :
    ∃ c : ℝ, (h₁ =ᵐ[volume.restrict U₁] fun _ ↦ c) ∧
      (h₂ =ᵐ[volume.restrict U₂] fun _ ↦ c) := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | h₁ q.1 = h₂ q.2} :=
    measurableSet_eq_fun (hh₁.comp measurable_fst) (hh₂.comp measurable_snd)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.ae_prod_iff_ae_ae hmeas] at heq
  have := ae_restrict_neBot_of_isOpen hU₁_open hU₁_ne
  have := ae_restrict_neBot_of_isOpen hU₂_open hU₂_ne
  obtain ⟨r₁₀, hr₁₀⟩ := heq.exists
  refine ⟨h₁ r₁₀, ?_, by filter_upwards [hr₁₀] with _ hr₂ using hr₂.symm⟩
  filter_upwards [heq] with r₁ hr₁
  obtain ⟨_, hc⟩ := (show ∀ᵐ r₂ ∂volume.restrict U₂, h₁ r₁ = h₁ r₁₀ by
    filter_upwards [hr₁, hr₁₀] with _ h1 h2 using h1.trans h2.symm).exists
  exact hc
private lemma ae_eq_const_of_isConnected {R : Set ℝ} (hR_conn : IsConnected R) {h : ℝ → ℝ}
    (hloc : ∀ r ∈ R, ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧ U ⊆ R ∧
      ∃ c : ℝ, h =ᵐ[volume.restrict U] fun _ ↦ c) :
    ∃ c : ℝ, h =ᵐ[volume.restrict R] fun _ ↦ c := by
  let S : ℝ → Set (Set ℝ) :=
    fun c ↦ {U : Set ℝ | IsOpen U ∧ U ⊆ R ∧ (h =ᵐ[volume.restrict U] fun _ ↦ c)}
  let W : ℝ → Set ℝ := fun c ↦ ⋃₀ S c
  have hW_open : ∀ c : ℝ, IsOpen (W c) := fun _ ↦ isOpen_sUnion fun _ hU ↦ hU.1
  have hW_sub : ∀ c : ℝ, W c ⊆ R := fun _ ↦ sUnion_subset fun _ hU ↦ hU.2.1
  have hW_ae : ∀ c : ℝ, h =ᵐ[volume.restrict (W c)] fun _ ↦ c := fun c ↦ by
    obtain ⟨T, hT_count, hTS, hT_eq⟩ := isOpen_sUnion_countable (S c) fun _ hU ↦ hU.1
    change h =ᵐ[volume.restrict (⋃₀ S c)] fun _ ↦ c
    rw [← hT_eq, sUnion_eq_biUnion, Filter.EventuallyEq, ae_restrict_biUnion_iff _ hT_count]
    exact fun U hU ↦ (hTS hU).2.2
  have hW_disj : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → Disjoint (W c₁) (W c₂) := by
    intro c₁ c₂ hne; rw [Set.disjoint_left]; intro r hr₁ hr₂
    let V := W c₁ ∩ W c₂
    have := ae_restrict_neBot_of_isOpen ((hW_open c₁).inter (hW_open c₂)) ⟨r, hr₁, hr₂⟩
    have hc₁ : h =ᵐ[volume.restrict V] fun _ ↦ c₁ :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hW_ae c₁)
    have hc₂ : h =ᵐ[volume.restrict V] fun _ ↦ c₂ :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hW_ae c₂)
    obtain ⟨_, heq⟩ := (hc₁.symm.trans hc₂).exists; exact hne heq
  obtain ⟨r₀, hr₀⟩ := hR_conn.1
  obtain ⟨U₀, hU₀_open, hr₀U₀, hU₀R, c₀, hc₀⟩ := hloc r₀ hr₀
  let W' : Set ℝ := ⋃ (c : ℝ) (_ : c ≠ c₀), W c
  have hW'_open : IsOpen W' := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ hW_open _
  have hcover : R ⊆ W c₀ ∪ W' := fun r hr ↦ by
    obtain ⟨U, hUo, hrU, hUR, c, hc⟩ := hloc r hr
    by_cases hcc₀ : c = c₀
    · exact Or.inl (hcc₀ ▸ mem_sUnion.mpr ⟨U, ⟨hUo, hUR, hc⟩, hrU⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨c, hcc₀, mem_sUnion.mpr ⟨U, ⟨hUo, hUR, hc⟩, hrU⟩⟩)
  have hdisj : Disjoint (W c₀) W' := disjoint_iUnion₂_right.mpr fun _ hc ↦ hW_disj hc.symm
  have hW'_empty : (R ∩ W') = ∅ := by
    by_contra hne_emp
    obtain ⟨_, _, hxW₀, hxW'⟩ := hR_conn.isPreconnected (W c₀) W' (hW_open c₀) hW'_open hcover
      ⟨r₀, hr₀, mem_sUnion.mpr ⟨U₀, ⟨hU₀_open, hU₀R, hc₀⟩, hr₀U₀⟩⟩
      (nonempty_iff_ne_empty.mpr hne_emp)
    exact Set.disjoint_left.mp hdisj hxW₀ hxW'
  have hR_eq : R = W c₀ := Subset.antisymm
    (fun r hr ↦ (hcover hr).resolve_right fun hr' ↦
      eq_empty_iff_forall_notMem.mp hW'_empty r ⟨hr, hr'⟩)
    (hW_sub c₀)
  exact ⟨c₀, hR_eq ▸ hW_ae c₀⟩
/-- **Connected Separation Lemma** (measurable case): under `IsCurveIndependent P`, if Borel
measurable functions $h_1, h_2 \colon \mathbb{R} \to \mathbb{R}$ satisfy
$h_1(\rho_1(x)) = h_2(\rho_2(x))$ for almost every $x \in \Omega$, then there exists $c \in
\mathbb{R}$ such that $h_1 = c$ almost everywhere on $R_1$ and $h_2 = c$ almost everywhere on
$R_2$. -/
theorem exists_const_ae_eq_of_measurable_of_pullback_ae_eq (P : ProjPairOperator Ω)
    [IsCurveIndependent P] {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (heq : (fun x ↦ h₁ (P.first.rayInv x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (fun x ↦ h₂ (P.second.rayInv x))) :
    ∃ c : ℝ, (h₁ =ᵐ[volume.restrict P.first.rayDomain] fun _ ↦ c) ∧
      (h₂ =ᵐ[volume.restrict P.second.rayDomain] fun _ ↦ c) := by
  have heqΥ : ∀ᵐ q ∂volume.restrict P.rayPairDomain, h₁ q.1 = h₂ q.2 := by
    rw [P.ae_rayPairDomain_iff]
    filter_upwards [heq] with x hx
    simpa only [P.rayPairMap_apply] using hx
  obtain ⟨c, hc₁⟩ := ae_eq_const_of_isConnected P.first.isConnected_rayDomain (h := h₁)
    fun r₁ hr₁ ↦ by
      rw [← P.fst_image_rayPairDomain] at hr₁
      obtain ⟨⟨r₁', r₂⟩, hq, rfl⟩ := hr₁
      obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hr₁U₁, hr₂U₂, hprod⟩ :=
        isOpen_prod_iff.mp P.isOpen_rayPairDomain r₁' r₂ hq
      have hU₁_sub : U₁ ⊆ P.first.rayDomain := fun r hr ↦
        (P.rayPairDomain_subset_prod (hprod (mk_mem_prod hr hr₂U₂))).1
      obtain ⟨c', hc'₁, _⟩ := exists_const_ae_eq_on_prod_open hh₁ hh₂ hU₁_open ⟨r₁', hr₁U₁⟩
        hU₂_open ⟨r₂, hr₂U₂⟩ (ae_mono (Measure.restrict_mono hprod le_rfl) heqΥ)
      exact ⟨U₁, hU₁_open, hr₁U₁, hU₁_sub, c', hc'₁⟩
  refine ⟨c, hc₁, ?_⟩
  let d₂ : ℝ → ℝ := fun r₂ ↦ h₂ r₂ - c
  have hpull₂ :
      (fun x ↦ d₂ (P.second.rayInv x))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    filter_upwards [heq.symm.trans (P.first.pullback_ae_eq_of_ae_eq hc₁)] with _ hx using
      sub_eq_zero.mpr hx
  filter_upwards [(P.second.pullback_ae_eq_zero_iff
    (hh₂.sub measurable_const).aestronglyMeasurable).mp hpull₂] with _ hr₂ using sub_eq_zero.mp hr₂
/-- **Connected Separation Lemma**: under `IsCurveIndependent P`, if almost everywhere strongly
measurable functions $h_1$ on $R_1$ and $h_2$ on $R_2$ satisfy $h_1(\rho_1(x)) = h_2(\rho_2(x))$
for almost every $x \in \Omega$, then there exists $c \in \mathbb{R}$ such that $h_1 = c$ almost
everywhere on $R_1$ and $h_2 = c$ almost everywhere on $R_2$. -/
theorem exists_const_ae_eq_of_pullback_ae_eq (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {h₁ h₂ : ℝ → ℝ} (hh₁ : AEStronglyMeasurable h₁ (volume.restrict P.first.rayDomain))
    (hh₂ : AEStronglyMeasurable h₂ (volume.restrict P.second.rayDomain))
    (heq : (fun x ↦ h₁ (P.first.rayInv x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (fun x ↦ h₂ (P.second.rayInv x))) :
    ∃ c : ℝ, (h₁ =ᵐ[volume.restrict P.first.rayDomain] fun _ ↦ c) ∧
      (h₂ =ᵐ[volume.restrict P.second.rayDomain] fun _ ↦ c) := by
  have heq' := (P.first.pullback_ae_eq_of_ae_eq hh₁.ae_eq_mk.symm).trans
    (heq.trans (P.second.pullback_ae_eq_of_ae_eq hh₂.ae_eq_mk))
  obtain ⟨c, hc₁', hc₂'⟩ := P.exists_const_ae_eq_of_measurable_of_pullback_ae_eq
    hh₁.stronglyMeasurable_mk.measurable hh₂.stronglyMeasurable_mk.measurable heq'
  exact ⟨c, hh₁.ae_eq_mk.trans hc₁', hh₂.ae_eq_mk.trans hc₂'⟩
end ConnectedSeparation
end ProjPairOperator
end Papers.arxiv_2510_07480
