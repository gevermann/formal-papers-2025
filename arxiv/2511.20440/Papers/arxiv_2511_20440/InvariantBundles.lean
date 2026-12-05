module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
public import Papers.arxiv_2511_20440.Defs

/-!
# Invariant Vector Bundles and Equivariant Global Frames

Formalization of Appendix A (`\label{App:A}`, lines 496–560) of Matteo Bruno and Sebastiano
Segreto, *"Generalized Uncertainty Principle theory with a single constraint"*
(`arXiv:2511.20440`).

Given a smooth real vector bundle $\pi : E \to B$ over a smooth manifold $B$ and a smooth action
of a Lie group $G$ lifting $\mathbb{R}$-linearly to `Bundle.TotalSpace F E`
(`IsInvariantVectorBundle`), a smooth global section $\sigma$ is $G$-invariant if
$\sigma(g \cdot x) = g \cdot \sigma(x)$, and a smooth global frame (`Mathlib.IsLocalFrameOn` over
`Set.univ`) is $G$-invariant (`IsInvariantGlobalFrame`) if each section in the frame is
$G$-invariant.

## Main declarations

* `Papers.arxiv_2511_20440.IsInvariantVectorBundle.fiberLinear` and
  `Papers.arxiv_2511_20440.IsInvariantVectorBundle.fiberLinearEquiv`: the induced fiberwise
  linear maps and linear isomorphisms $E_x \simeq_{\mathbb{R}} E_{g \cdot x}$.
* `Papers.arxiv_2511_20440.isEquivariantlyTrivialBundle_iff_exists_invariantGlobalFrame_of_basis`
  and `Papers.arxiv_2511_20440.isEquivariantlyTrivialBundle_iff_exists_invariantGlobalFrame`:
  **Proposition of Appendix A** (`main.tex`, lines 522–560), proving that a $G$-invariant smooth
  vector bundle is equivariantly trivial if and only if it admits a smooth global $G$-invariant
  frame.
* `Papers.arxiv_2511_20440.isEquivariantlyTrivialBundle_of_rank_one_invariantSection`:
  rank-$1$ line-bundle specialization (`F = ℝ`) producing a $G$-equivariant trivialization
  `Bundle.TotalSpace ℝ E ≃ₘ^∞ (B × ℝ)` from a nowhere-vanishing smooth $G$-invariant section
  (used for the $SO(2)$ and $SO(3)$ collinear constraint bundles in Subsections 2.1 and 2.2).
* `Papers.arxiv_2511_20440.isTrivialBundle_iff_exists_isLocalFrameOn_univ`: non-equivariant
  specialization (`main.tex`, line 508).

## Source correspondence

* Appendix A (`\label{App:A}`, `main.tex`, lines 496–560).

## Formalization Notes

None.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2511_20440

/-! ### Fiberwise linear action of an invariant vector bundle -/

namespace IsInvariantVectorBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
  [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
  {I_G : ModelWithCorners ℝ IG HG}
  [LieGroup I_G ∞ G]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
  [MulAction G (Bundle.TotalSpace F E)]
  [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, F)) ∞ G (Bundle.TotalSpace F E)]

/-- The fiberwise `ℝ`-linear map `E x →ₗ[ℝ] E (g • x)` induced by the lifted group action on an
invariant vector bundle. -/
noncomputable def fiberLinear
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (g : G) (x : B) : E x →ₗ[ℝ] E (g • x) :=
  Classical.choose (hInv.exists_fiberLinear g x)

/-- Action of `g : G` on `⟨x, v⟩` expressed via `fiberLinear g x`. -/
theorem smul_mk_eq_mk_fiberLinear
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (g : G) (x : B) (v : E x) :
    g • Bundle.TotalSpace.mk' F x v = Bundle.TotalSpace.mk' F (g • x) (hInv.fiberLinear g x v) :=
  Classical.choose_spec (hInv.exists_fiberLinear g x) v

/-- Group elements commute with finite linear combinations in a fiber. -/
theorem smul_mk_sum {ι : Type*}
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (g : G) (x : B) (s : Finset ι)
    (c : ι → ℝ) (v : ι → E x) :
    g • Bundle.TotalSpace.mk' F x (∑ i ∈ s, c i • v i) =
      Bundle.TotalSpace.mk' F (g • x) (∑ i ∈ s, c i • hInv.fiberLinear g x (v i)) := by
  rw [hInv.smul_mk_eq_mk_fiberLinear, map_sum]
  simp only [map_smul]

/-- Left inverse property for `fiberLinear` across `inv_smul_smul`. -/
theorem fiberLinear_inv_fiberLinear
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (g : G) (x : B) (v : E x) :
    cast (congr_arg E (inv_smul_smul g x))
      (hInv.fiberLinear g⁻¹ (g • x) (hInv.fiberLinear g x v)) = v := by
  apply Bundle.TotalSpace.mk_inj.mp
  calc
    Bundle.TotalSpace.mk' F x
        (cast (congr_arg E (inv_smul_smul g x))
          (hInv.fiberLinear g⁻¹ (g • x) (hInv.fiberLinear g x v)))
      = Bundle.TotalSpace.mk' F (g⁻¹ • (g • x))
          (hInv.fiberLinear g⁻¹ (g • x) (hInv.fiberLinear g x v)) :=
        Bundle.TotalSpace.mk_cast (inv_smul_smul g x) _
    _ = g⁻¹ • Bundle.TotalSpace.mk' F (g • x) (hInv.fiberLinear g x v) :=
        (hInv.smul_mk_eq_mk_fiberLinear g⁻¹ (g • x) _).symm
    _ = g⁻¹ • (g • Bundle.TotalSpace.mk' F x v) := by
        rw [← hInv.smul_mk_eq_mk_fiberLinear g x v]
    _ = Bundle.TotalSpace.mk' F x v := inv_smul_smul g _

/-- Right inverse property for `fiberLinear` across `inv_smul_smul`. -/
theorem fiberLinear_fiberLinear_inv
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (g : G) (x : B) (w : E (g • x)) :
    hInv.fiberLinear g x
      (cast (congr_arg E (inv_smul_smul g x)) (hInv.fiberLinear g⁻¹ (g • x) w)) = w := by
  apply Bundle.TotalSpace.mk_inj.mp
  calc
    Bundle.TotalSpace.mk' F (g • x)
        (hInv.fiberLinear g x
          (cast (congr_arg E (inv_smul_smul g x)) (hInv.fiberLinear g⁻¹ (g • x) w)))
      = g • Bundle.TotalSpace.mk' F x
          (cast (congr_arg E (inv_smul_smul g x)) (hInv.fiberLinear g⁻¹ (g • x) w)) :=
        (hInv.smul_mk_eq_mk_fiberLinear g x _).symm
    _ = g • Bundle.TotalSpace.mk' F (g⁻¹ • (g • x)) (hInv.fiberLinear g⁻¹ (g • x) w) := by
        rw [Bundle.TotalSpace.mk_cast (inv_smul_smul g x)]
    _ = g • (g⁻¹ • Bundle.TotalSpace.mk' F (g • x) w) := by
        rw [← hInv.smul_mk_eq_mk_fiberLinear g⁻¹ (g • x) w]
    _ = Bundle.TotalSpace.mk' F (g • x) w := smul_inv_smul g _

/-- The fiberwise linear isomorphism `E x ≃ₗ[ℝ] E (g • x)` induced by `g : G`. -/
noncomputable def fiberLinearEquiv
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (g : G) (x : B) : E x ≃ₗ[ℝ] E (g • x) where
  toLinearMap := hInv.fiberLinear g x
  invFun w := cast (congr_arg E (inv_smul_smul g x)) (hInv.fiberLinear g⁻¹ (g • x) w)
  left_inv := hInv.fiberLinear_inv_fiberLinear g x
  right_inv := hInv.fiberLinear_fiberLinear_inv g x

end IsInvariantVectorBundle

/-- Characterization of `G`-invariant sections via `IsInvariantVectorBundle.fiberLinear`. -/
theorem isInvariantSection_iff_fiberLinear
    {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    {I_G : ModelWithCorners ℝ IG HG}
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace F E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, F)) ∞ G (Bundle.TotalSpace F E)]
    (hInv : IsInvariantVectorBundle G I_G IB B F E) (σ : ∀ x : B, E x) :
    IsInvariantSection G F E σ ↔
      ∀ (g : G) (x : B), σ (g • x) = hInv.fiberLinear g x (σ x) := by
  rw [isInvariantSection_iff]
  refine ⟨fun h g x ↦ ?_, fun h g x ↦ ?_⟩
  · have h1 := h g x
    rw [hInv.smul_mk_eq_mk_fiberLinear] at h1
    exact Bundle.TotalSpace.mk_inj.mp h1
  · rw [hInv.smul_mk_eq_mk_fiberLinear, h g x]

/-! ### Proof of Proposition A.2 (equivariant triviality iff global invariant frame) -/

private lemma trivialization_symm_proj {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E]
    (φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F))
    (hproj : ∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) (x : B) (w : F) :
    (φ.symm (x, w)).proj = x := by
  rw [← hproj, φ.apply_symm_apply]

private noncomputable def trivializationSymmFiber
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E]
    (φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F))
    (hproj : ∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) (x : B) (w : F) : E x :=
  cast (congr_arg E (trivialization_symm_proj φ hproj x w)) (φ.symm (x, w)).2

private lemma mk_trivializationSymmFiber {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E]
    (φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F))
    (hproj : ∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) (x : B) (w : F) :
    Bundle.TotalSpace.mk' F x (trivializationSymmFiber φ hproj x w) = φ.symm (x, w) := by
  unfold trivializationSymmFiber
  exact (Bundle.TotalSpace.mk_cast (trivialization_symm_proj φ hproj x w)
    (φ.symm (x, w)).2).trans (Bundle.TotalSpace.eta (φ.symm (x, w)))

private noncomputable def trivializationFiberLinearEquiv
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E]
    (φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F))
    (hproj : ∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj)
    (hadd : ∀ (x : B) (v w : E x),
      (φ (Bundle.TotalSpace.mk' F x (v + w))).2 =
        (φ (Bundle.TotalSpace.mk' F x v)).2 + (φ (Bundle.TotalSpace.mk' F x w)).2)
    (hsmul : ∀ (x : B) (c : ℝ) (v : E x),
      (φ (Bundle.TotalSpace.mk' F x (c • v))).2 =
        c • (φ (Bundle.TotalSpace.mk' F x v)).2)
    (x : B) : E x ≃ₗ[ℝ] F where
  toFun v := (φ (Bundle.TotalSpace.mk' F x v)).2
  map_add' := hadd x
  map_smul' := hsmul x
  invFun := trivializationSymmFiber φ hproj x
  left_inv v := by
    apply Bundle.TotalSpace.mk_inj.mp
    rw [mk_trivializationSymmFiber]
    have hpair : (x, (φ (Bundle.TotalSpace.mk' F x v)).2) = φ (Bundle.TotalSpace.mk' F x v) :=
      Prod.ext (hproj (Bundle.TotalSpace.mk' F x v)).symm rfl
    exact (congr_arg φ.symm hpair).trans (φ.symm_apply_apply _)
  right_inv w := by
    have hmk := mk_trivializationSymmFiber φ hproj x w
    exact congr_arg Prod.snd ((congr_arg φ hmk).trans (φ.apply_symm_apply (x, w)))

/-- Any equivariantly trivial smooth vector bundle is automatically an invariant vector bundle. -/
theorem isInvariantVectorBundle_of_isEquivariantlyTrivialBundle
    {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    {I_G : ModelWithCorners ℝ IG HG}
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace F E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, F)) ∞ G (Bundle.TotalSpace F E)]
    (hTriv : IsEquivariantlyTrivialBundle G IB B F E) :
    IsInvariantVectorBundle G I_G IB B F E := by
  obtain ⟨φ, hproj, hadd, hsmul, hequiv⟩ := (isEquivariantlyTrivialBundle_def G IB B F E).mp hTriv
  refine ⟨fun g u ↦ ?_, fun g x ↦ ?_⟩
  · rw [← hproj (g • u), hequiv g u, hproj u]
  · let ψx := trivializationFiberLinearEquiv φ hproj hadd hsmul x
    let ψgx := trivializationFiberLinearEquiv φ hproj hadd hsmul (g • x)
    refine ⟨ψgx.symm.toLinearMap.comp ψx.toLinearMap, fun v ↦ ?_⟩
    apply φ.injective
    change φ (g • Bundle.TotalSpace.mk' F x v) =
      φ (Bundle.TotalSpace.mk' F (g • x) ((ψgx.symm.toLinearMap.comp ψx.toLinearMap) v))
    rw [hequiv g (Bundle.TotalSpace.mk' F x v), hproj (Bundle.TotalSpace.mk' F x v)]
    refine Prod.ext ?_ ?_
    · exact (hproj (Bundle.TotalSpace.mk' F (g • x) _)).symm
    · exact (ψgx.apply_symm_apply (ψx v)).symm

/-- **Forward direction of Proposition A.2 (`main.tex`, lines 526–542)**: if a smooth vector
bundle with model fiber `F` admitting a basis `b : Module.Basis ι ℝ F` is equivariantly trivial,
pulling back `b` along the equivariant trivialization yields a smooth global `G`-invariant frame. -/
theorem exists_invariantGlobalFrame_of_isEquivariantlyTrivialBundle
    {G : Type*} [Group G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [MulAction G B] [MulAction G (Bundle.TotalSpace F E)]
    {ι : Type*} (b : Module.Basis ι ℝ F)
    (hTriv : IsEquivariantlyTrivialBundle G IB B F E) :
    Nonempty (IsInvariantGlobalFrame G IB B F E ι) := by
  obtain ⟨φ, hproj, hadd, hsmul, hequiv⟩ := (isEquivariantlyTrivialBundle_def G IB B F E).mp hTriv
  let σ : ι → ∀ x : B, E x := fun i x ↦ trivializationSymmFiber φ hproj x (b i)
  refine ⟨⟨σ, ⟨fun {x} _ ↦ ?_, fun {x} _ ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩⟩
  · let ψx := trivializationFiberLinearEquiv φ hproj hadd hsmul x
    have hbasis : (fun i : ι ↦ σ i x) = fun i : ι ↦ ψx.symm (b i) := rfl
    rw [hbasis]
    exact b.linearIndependent.map' ψx.symm.toLinearMap ψx.symm.ker
  · let ψx := trivializationFiberLinearEquiv φ hproj hadd hsmul x
    intro v _
    have hspan : ψx v ∈ Submodule.span ℝ (Set.range b) := by
      rw [b.span_eq]
      trivial
    have hmap := Submodule.mem_map_of_mem (f := ψx.symm.toLinearMap) hspan
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hfn : (⇑ψx.symm.toLinearMap ∘ ⇑b) = fun i ↦ σ i x := rfl
    rw [hfn, LinearEquiv.coe_coe, ψx.symm_apply_apply] at hmap
    exact hmap
  · refine (φ.contMDiff_invFun.comp
        (contMDiff_id.prodMk (contMDiff_const (c := b i)))).contMDiffOn.congr fun x _ ↦ ?_
    exact mk_trivializationSymmFiber φ hproj x (b i)
  · rw [isInvariantSection_iff]
    intro g x
    apply φ.injective
    change φ (Bundle.TotalSpace.mk' F (g • x) (σ i (g • x))) =
      φ (g • Bundle.TotalSpace.mk' F x (σ i x))
    have hmkx : Bundle.TotalSpace.mk' F x (σ i x) = φ.symm (x, b i) :=
      mk_trivializationSymmFiber φ hproj x (b i)
    have hmkgx : Bundle.TotalSpace.mk' F (g • x) (σ i (g • x)) = φ.symm (g • x, b i) :=
      mk_trivializationSymmFiber φ hproj (g • x) (b i)
    rw [hmkgx, hmkx, hequiv g (φ.symm (x, b i)), φ.apply_symm_apply, φ.apply_symm_apply]

/-- **Backward direction of Proposition A.2 (`main.tex`, lines 544–560)**: if an invariant smooth
vector bundle admits a smooth global `G`-invariant frame indexed by a finite basis `b` of `F`, then
`IsLocalFrameOn.trivialization` defines a smooth, fiberwise `ℝ`-linear, `G`-equivariant bundle
diffeomorphism `Bundle.TotalSpace F E ≃ₘ^∞ (B × F)`. -/
theorem isEquivariantlyTrivialBundle_of_invariantGlobalFrame
    {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    {I_G : ModelWithCorners ℝ IG HG}
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace F E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, F)) ∞ G (Bundle.TotalSpace F E)]
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ F)
    (hInv : IsInvariantVectorBundle G I_G IB B F E)
    (hFrame : IsInvariantGlobalFrame G IB B F E ι) :
    IsEquivariantlyTrivialBundle G IB B F E := by
  let _ := Fintype.ofFinite ι
  let hs := hFrame.isLocalFrameOn_univ
  let e := hs.trivialization isOpen_univ b
  have he_atlas := hs.trivialization_mem_maximalAtlas isOpen_univ b
  have he_base : ∀ x : B, x ∈ e.baseSet := fun x ↦ by
    rw [hs.baseSet_trivialization]
    exact Set.mem_univ x
  have he_src : ∀ u : Bundle.TotalSpace F E, u ∈ e.source := fun u ↦
    e.mem_source.mpr (he_base u.proj)
  have hproj_e : ∀ u : Bundle.TotalSpace F E, (e u).1 = u.proj := fun u ↦ by
    simpa only [e.coe_coe] using e.proj_toFun u (he_src u)
  have hsmooth_to : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ e := by
    intro u
    have hparts :=
      (e.contMDiffAt_iff_of_mem_maximalAtlas he_atlas (he_src u)).mp contMDiffAt_id
    exact (hparts.1.prodMk hparts.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ Prod.ext (hproj_e v) rfl)
  let invF : B × F → Bundle.TotalSpace F E := fun q ↦
    Bundle.TotalSpace.mk' F q.1 (e.symm q.1 q.2)
  have hright : ∀ q : B × F, e (invF q) = q := fun q ↦
    e.apply_mk_symm (he_base q.1) q.2
  have hleft : ∀ u : Bundle.TotalSpace F E, invF (e u) = u := fun u ↦ by
    have h1 : invF (u.proj, (e u).2) = u := by
      change Bundle.TotalSpace.mk' F u.proj (e.symm u.proj (e ⟨u.proj, u.2⟩).2) = u
      rw [e.symm_apply_apply_mk (he_base u.proj) u.2]
    rw [show e u = (u.proj, (e u).2) from Prod.ext (hproj_e u) rfl, h1]
  have hsmooth_inv : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ invF := by
    intro q
    refine (e.contMDiffAt_iff_of_mem_maximalAtlas he_atlas (he_src (invF q))).mpr ⟨?_, ?_⟩
    · exact contMDiff_fst.contMDiffAt
    · exact contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ congr_arg Prod.snd (hright r))
  let φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F) :=
    { toFun := e
      invFun := invF
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hsmooth_to
      contMDiff_invFun := hsmooth_inv }
  rw [isEquivariantlyTrivialBundle_def]
  refine ⟨φ, hproj_e, fun x v w ↦ ?_, fun x c v ↦ ?_, fun g u ↦ ?_⟩
  · change (e ⟨x, v + w⟩).2 = (e ⟨x, v⟩).2 + (e ⟨x, w⟩).2
    rw [hs.trivialization_apply isOpen_univ b (Set.mem_univ x) (v + w),
      hs.trivialization_apply isOpen_univ b (Set.mem_univ x) v,
      hs.trivialization_apply isOpen_univ b (Set.mem_univ x) w, map_add]
  · change (e ⟨x, c • v⟩).2 = c • (e ⟨x, v⟩).2
    rw [hs.trivialization_apply isOpen_univ b (Set.mem_univ x) (c • v),
      hs.trivialization_apply isOpen_univ b (Set.mem_univ x) v, map_smul]
  · set w : F := (e u).2
    have hu_eq : u = Bundle.TotalSpace.mk' F u.proj
        (∑ i : ι, b.repr w i • hFrame.frame i u.proj) := by
      have hsymm := hs.trivialization_symm_apply isOpen_univ b (Set.mem_univ u.proj) w
      have hl : Bundle.TotalSpace.mk' F (e u).1 (e.symm (e u).1 w) = u := hleft u
      rw [hproj_e u] at hl
      exact hl.symm.trans (congr_arg (Bundle.TotalSpace.mk' F u.proj) hsymm)
    have hgu : g • u = invF (g • u.proj, w) := by
      conv_lhs => rw [hu_eq]
      rw [hInv.smul_mk_sum]
      have hsum_eq : (∑ i : ι, b.repr w i • hInv.fiberLinear g u.proj (hFrame.frame i u.proj)) =
          e.symm (g • u.proj) w := by
        rw [hs.trivialization_symm_apply isOpen_univ b (Set.mem_univ (g • u.proj)) w]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinv_i : hInv.fiberLinear g u.proj (hFrame.frame i u.proj) =
            hFrame.frame i (g • u.proj) :=
          ((isInvariantSection_iff_fiberLinear hInv (hFrame.frame i)).mp
            (hFrame.invariant i) g u.proj).symm
        rw [hinv_i]
      exact congr_arg (Bundle.TotalSpace.mk' F (g • u.proj)) hsum_eq
    change e (g • u) = (g • (e u).1, w)
    rw [hgu, hright, hproj_e u]

/-- **Proposition of Appendix A (`\label{App:A}`, `main.tex` lines 522–560)** for a general model
fiber `F` equipped with a finite basis `b : Module.Basis ι ℝ F`: a smooth `G`-invariant vector
bundle is equivariantly trivial if and only if it admits a smooth global `G`-invariant frame. -/
theorem isEquivariantlyTrivialBundle_iff_exists_invariantGlobalFrame_of_basis
    {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    {I_G : ModelWithCorners ℝ IG HG}
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace F E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, F)) ∞ G (Bundle.TotalSpace F E)]
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ F)
    (hInv : IsInvariantVectorBundle G I_G IB B F E) :
    IsEquivariantlyTrivialBundle G IB B F E ↔
      Nonempty (IsInvariantGlobalFrame G IB B F E ι) :=
  ⟨exists_invariantGlobalFrame_of_isEquivariantlyTrivialBundle b,
    fun ⟨hFrame⟩ ↦ isEquivariantlyTrivialBundle_of_invariantGlobalFrame b hInv hFrame⟩

/-- **Proposition of Appendix A (`\label{App:A}`, `main.tex` lines 522–560)** specialized to the
coordinate model fiber `Fin r → ℝ` ($\mathbb{R}^r$): a smooth `G`-invariant vector bundle of rank
`r` over `B` is equivariantly trivial (`Bundle.TotalSpace (Fin r → ℝ) E ≃ₘ^∞ B × (Fin r → ℝ)`) if
and only if it admits a smooth global `G`-invariant frame of `r` sections. -/
theorem isEquivariantlyTrivialBundle_iff_exists_invariantGlobalFrame
    {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    {I_G : ModelWithCorners ℝ IG HG}
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {r : ℕ}
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace (Fin r → ℝ) E)]
    [FiberBundle (Fin r → ℝ) E] [VectorBundle ℝ (Fin r → ℝ) E]
    [ContMDiffVectorBundle ∞ (Fin r → ℝ) E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace (Fin r → ℝ) E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, Fin r → ℝ)) ∞ G (Bundle.TotalSpace (Fin r → ℝ) E)]
    (hInv : IsInvariantVectorBundle G I_G IB B (Fin r → ℝ) E) :
    IsEquivariantlyTrivialBundle G IB B (Fin r → ℝ) E ↔
      Nonempty (IsInvariantGlobalFrame G IB B (Fin r → ℝ) E (Fin r)) :=
  isEquivariantlyTrivialBundle_iff_exists_invariantGlobalFrame_of_basis
    (Pi.basisFun ℝ (Fin r)) hInv

/-- **Rank-$1$ invariant line-bundle criterion** (`F = ℝ`, used in Subsections 2.1 and 2.2,
`main.tex` lines 218–225 and 308–315): if a smooth `G`-invariant rank-$1$ real vector bundle admits
a nowhere-vanishing smooth `G`-invariant global section `σ`, then it is `G`-equivariantly trivial
(`Bundle.TotalSpace ℝ E ≃ₘ^∞ B × ℝ` intertwining `G` with `(g • ·, id)`). -/
theorem isEquivariantlyTrivialBundle_of_rank_one_invariantSection
    {G : Type*} [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    {I_G : ModelWithCorners ℝ IG HG}
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℝ E)]
    [FiberBundle ℝ E] [VectorBundle ℝ ℝ E] [ContMDiffVectorBundle ∞ ℝ E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace ℝ E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, ℝ)) ∞ G (Bundle.TotalSpace ℝ E)]
    (hInv : IsInvariantVectorBundle G I_G IB B ℝ E)
    {σ : ∀ x : B, E x}
    (hσ_smooth : ContMDiff IB (IB.prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦ Bundle.TotalSpace.mk' ℝ x (σ x)))
    (hσ_ne : ∀ x : B, σ x ≠ 0)
    (hσ_inv : IsInvariantSection G ℝ E σ) :
    IsEquivariantlyTrivialBundle G IB B ℝ E := by
  have hFrameUniv : IsLocalFrameOn IB ℝ ∞ (fun _ : Unit ↦ σ) Set.univ :=
    IsLocalFrameOn.of_finrank_eq_one (Module.finrank_self ℝ) hσ_smooth.contMDiffOn
      (fun x _ ↦ hσ_ne x)
  exact isEquivariantlyTrivialBundle_of_invariantGlobalFrame
    (Module.Basis.singleton Unit ℝ) hInv ⟨fun _ ↦ σ, hFrameUniv, fun _ ↦ hσ_inv⟩

/-! ### Non-equivariant specialization (`main.tex`, line 508) -/

/-- Non-equivariant characterization (`main.tex`, line 508): a smooth vector bundle with fiber
`Fin r → ℝ` is smoothly trivial if and only if it admits a smooth global frame (`IsLocalFrameOn`
on `Set.univ`). -/
theorem isTrivialBundle_iff_exists_isLocalFrameOn_univ
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {r : ℕ}
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace (Fin r → ℝ) E)]
    [FiberBundle (Fin r → ℝ) E] [VectorBundle ℝ (Fin r → ℝ) E]
    [ContMDiffVectorBundle ∞ (Fin r → ℝ) E IB] :
    IsTrivialBundle IB B (Fin r → ℝ) E ↔
      ∃ s : Fin r → ∀ x : B, E x, IsLocalFrameOn IB (Fin r → ℝ) ∞ s Set.univ := by
  let b := Pi.basisFun ℝ (Fin r)
  refine ⟨fun hTriv ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · let _ : MulAction Unit B :=
      { smul := fun _ x ↦ x
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    let _ : MulAction Unit (Bundle.TotalSpace (Fin r → ℝ) E) :=
      { smul := fun _ u ↦ u
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    obtain ⟨φ, hproj, hadd, hsmul⟩ := (isTrivialBundle_def IB B (Fin r → ℝ) E).mp hTriv
    have hEq : IsEquivariantlyTrivialBundle Unit IB B (Fin r → ℝ) E :=
      (isEquivariantlyTrivialBundle_def Unit IB B (Fin r → ℝ) E).mpr
        ⟨φ, hproj, hadd, hsmul, fun _ _ ↦ rfl⟩
    obtain ⟨hFrame⟩ := exists_invariantGlobalFrame_of_isEquivariantlyTrivialBundle b hEq
    exact ⟨hFrame.frame, hFrame.isLocalFrameOn_univ⟩
  · let e := hs.trivialization isOpen_univ b
    have he_atlas := hs.trivialization_mem_maximalAtlas isOpen_univ b
    have he_base : ∀ x : B, x ∈ e.baseSet := fun x ↦ by
      rw [hs.baseSet_trivialization]
      exact Set.mem_univ x
    have he_src : ∀ u : Bundle.TotalSpace (Fin r → ℝ) E, u ∈ e.source := fun u ↦
      e.mem_source.mpr (he_base u.proj)
    have hproj_e : ∀ u : Bundle.TotalSpace (Fin r → ℝ) E, (e u).1 = u.proj := fun u ↦ by
      simpa only [e.coe_coe] using e.proj_toFun u (he_src u)
    have hsmooth_to : ContMDiff (IB.prod 𝓘(ℝ, Fin r → ℝ)) (IB.prod 𝓘(ℝ, Fin r → ℝ)) ∞ e := by
      intro u
      have hparts :=
        (e.contMDiffAt_iff_of_mem_maximalAtlas he_atlas (he_src u)).mp contMDiffAt_id
      exact (hparts.1.prodMk hparts.2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ Prod.ext (hproj_e v) rfl)
    let invF : B × (Fin r → ℝ) → Bundle.TotalSpace (Fin r → ℝ) E := fun q ↦
      Bundle.TotalSpace.mk' (Fin r → ℝ) q.1 (e.symm q.1 q.2)
    have hright : ∀ q : B × (Fin r → ℝ), e (invF q) = q := fun q ↦
      e.apply_mk_symm (he_base q.1) q.2
    have hleft : ∀ u : Bundle.TotalSpace (Fin r → ℝ) E, invF (e u) = u := fun u ↦ by
      have h1 : invF (u.proj, (e u).2) = u := by
        change Bundle.TotalSpace.mk' (Fin r → ℝ) u.proj (e.symm u.proj (e ⟨u.proj, u.2⟩).2) = u
        rw [e.symm_apply_apply_mk (he_base u.proj) u.2]
      rw [show e u = (u.proj, (e u).2) from Prod.ext (hproj_e u) rfl, h1]
    have hsmooth_inv : ContMDiff (IB.prod 𝓘(ℝ, Fin r → ℝ)) (IB.prod 𝓘(ℝ, Fin r → ℝ)) ∞ invF := by
      intro q
      refine (e.contMDiffAt_iff_of_mem_maximalAtlas he_atlas (he_src (invF q))).mpr ⟨?_, ?_⟩
      · exact contMDiff_fst.contMDiffAt
      · exact contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ congr_arg Prod.snd (hright r))
    let φ : Bundle.TotalSpace (Fin r → ℝ) E
        ≃ₘ^∞⟮IB.prod 𝓘(ℝ, Fin r → ℝ), IB.prod 𝓘(ℝ, Fin r → ℝ)⟯ (B × (Fin r → ℝ)) :=
      { toFun := e
        invFun := invF
        left_inv := hleft
        right_inv := hright
        contMDiff_toFun := hsmooth_to
        contMDiff_invFun := hsmooth_inv }
    rw [isTrivialBundle_def]
    refine ⟨φ, hproj_e, fun x v w ↦ ?_, fun x c v ↦ ?_⟩
    · change (e ⟨x, v + w⟩).2 = (e ⟨x, v⟩).2 + (e ⟨x, w⟩).2
      rw [hs.trivialization_apply isOpen_univ b (Set.mem_univ x) (v + w),
        hs.trivialization_apply isOpen_univ b (Set.mem_univ x) v,
        hs.trivialization_apply isOpen_univ b (Set.mem_univ x) w, map_add]
    · change (e ⟨x, c • v⟩).2 = c • (e ⟨x, v⟩).2
      rw [hs.trivialization_apply isOpen_univ b (Set.mem_univ x) (c • v),
        hs.trivialization_apply isOpen_univ b (Set.mem_univ x) v, map_smul]

end Papers.arxiv_2511_20440

end
