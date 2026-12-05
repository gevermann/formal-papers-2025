module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.FisherRao
public import PaperLib.Geometry.Manifold.PositiveDensity
public import Papers.arxiv_2508_00371.ProbCurvatureBase

/-!
# Smooth Vector Field Closure and Connection Calculus on $\mathrm{Dens}_+(M)$ and $\mathrm{Prob}(M)$

Commutation of second directional derivatives, smoothness closure under arithmetic operations,
directional differentiation, Lie brackets, $\alpha$-connections, and restriction of
$\overline{\nabla}^{(\alpha)}$ to $\mathrm{Prob}(M)$ for `arXiv:2508.00371v1`
(`alpha_v2.tex`, Section 4.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section SmoothVecFieldClosure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_add_apply (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A + B).1 x v = A.1 x v + B.1 x v := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_smul_apply (r : ℝ) (A : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (r • A).1 x v = r * A.1 x v := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_sub_apply (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A - B).1 x v = A.1 x v - B.1 x v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B, smoothForm_add_apply, smoothForm_smul_apply]
  ring

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_zero_apply (x : M) (v : Fin k → TangentSpace I x) :
    (0 : SmoothForm I M ℝ k).1 x v = 0 :=
  rfl

omit [FiniteDimensional ℝ E] in
private lemma exists_isOpen_prod_univ_subset {P : Type*} [TopologicalSpace P] [CompactSpace M]
    {Ω : Set (P × M)} (hΩ : IsOpen Ω) {p₀ : P} (hsub : ({p₀} ×ˢ (univ : Set M)) ⊆ Ω) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ U ×ˢ (univ : Set M) ⊆ Ω := by
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M), (p, x) ∈ Ω :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      hΩ.mem_nhds (hsub ⟨mem_singleton p₀, trivial⟩)
  obtain ⟨U, hU_sub, hU_open, hp₀⟩ := _root_.eventually_nhds_iff.mp hev
  exact ⟨U, hU_open, hp₀, fun ⟨p, x⟩ ⟨hp, hx⟩ ↦ hU_sub p hp x hx⟩

private lemma hasSmoothFormDerivAt_of_hasDensDirDerivAt [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) w 0 :=
  (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ _ _ _).mpr
    ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ _ _ _ _).mp h)

private lemma funSMulₗ_ratio_comm [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (A B : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (smoothTopFormRatio o A μ) B =
      SmoothForm.funSMulₗ (smoothTopFormRatio o B μ) A := by
  ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply]
  have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o A μ x) v
  have hb := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o B μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at ha hb
  rw [← hb, ← ha]
  ring

private lemma integralTopForm_funSMulₗ_ratio [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (A B : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ (smoothTopFormRatio o A μ) B).1 =
      fisherRaoMetric o μ A B := by
  rw [fisherRaoMetric_def]
  congr 1; ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
  have hb := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o B μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hb
  rw [hb]

private lemma integralTopForm_funSMulₗ_ratio_triple [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (A B C : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ
      (smoothTopFormRatio o A μ * smoothTopFormRatio o B μ) C).1 =
      fisherRaoMetric o μ A (SmoothForm.funSMulₗ (smoothTopFormRatio o B μ) C) := by
  rw [fisherRaoMetric_def]
  congr 1; ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
    Pi.mul_apply, Pi.mul_apply, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul,
    Pi.mul_apply]
  have hc := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o C μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc
  rw [← hc]
  ring

private lemma hasSmoothFormDerivAt_densDirDeriv_along [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    {μ : ℝ → PositiveDensity o} {v : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ_fam : IsSmoothDensFamilyAt o μ t₀)
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) v t₀)
    {W : SmoothForm I M ℝ k}
    (hW : HasSmoothFormDerivAt
      (fun t ↦ densDirDeriv o B (densRay o (μ t₀) (A (μ t₀)) t) v) W 0) :
    HasSmoothFormDerivAt (fun t ↦ densDirDeriv o B (μ t) (A (μ t)))
      (W + densDirDeriv o B (μ t₀) (densDirDeriv o A (μ t₀) v)) t₀ := by
  let μ₀ := μ t₀
  let μs : ℝ → PositiveDensity o := fun s ↦ μ (t₀ + s)
  have hshift : ContDiffAt ℝ ∞ (fun s : ℝ ↦ t₀ + s) 0 := contDiffAt_const.add contDiffAt_id
  have hμ0 : IsSmoothFormFamilyAt o (fun t ↦ (μ t).toSmoothForm) (t₀ + 0) := by
    simpa only [add_zero] using (isSmoothDensFamilyAt_def o μ t₀).mp hμ_fam
  have hμs_fam : IsSmoothDensFamilyAt o μs 0 :=
    (isSmoothDensFamilyAt_def o μs 0).mpr (hμ0.precomp hshift)
  have hμs : HasSmoothFormDerivAt (fun s ↦ (μs s).toSmoothForm) v 0 := by
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀] at hμ ⊢
    intro x
    have hμ0' : HasDerivAt (fun t ↦ smoothTopFormRatio o (μ t).toSmoothForm μ₀ x)
        (smoothTopFormRatio o v μ₀ x) (t₀ + 0) := by
      simpa only [add_zero] using hμ x
    have hadd : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add t₀
    have hd := HasDerivAt.comp (h := fun s : ℝ ↦ t₀ + s) 0 hμ0' hadd
    simpa only [Function.comp_def, mul_one, μs] using hd
  have hA_comp : IsSmoothFormFamilyAt o (fun s ↦ A (μs s)) 0 := hA.smooth_comp μs 0 hμs_fam
  obtain ⟨dBA, hdBA, _⟩ :=
    (hB.isSmoothFormFamilyAt_densDirDeriv hμs_fam hA_comp).exists_hasSmoothFormDerivAt μ₀
  let Φ : ℝ × ℝ → PositiveDensity o := fun p ↦ densRay o (μs p.1) (A (μs p.1)) p.2
  have hΦ : IsSmoothDensFamilyAt o Φ (0, 0) := isSmoothDensFamilyAt_densRay_family hμs_fam hA_comp
  have hF_fam : IsSmoothFormFamilyAt o
      (fun p : ℝ × ℝ ↦ (μs p.1).toSmoothForm + p.2 • A (μs p.1)) (0, 0) := by
    have h1 : IsSmoothFormFamilyAt o (fun p : ℝ × ℝ ↦ (μs p.1).toSmoothForm) (0, 0) :=
      IsSmoothFormFamilyAt.precomp (F := fun t ↦ (μs t).toSmoothForm) (q₀ := ((0 : ℝ), (0 : ℝ)))
        ((isSmoothDensFamilyAt_def o _ 0).mp hμs_fam) contDiffAt_fst
    have h2 : IsSmoothFormFamilyAt o (fun p : ℝ × ℝ ↦ A (μs p.1)) (0, 0) :=
      IsSmoothFormFamilyAt.precomp (F := fun t ↦ A (μs t)) (q₀ := ((0 : ℝ), (0 : ℝ)))
        hA_comp contDiffAt_fst
    exact h1.add (h2.smul_contDiff (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd ((0 : ℝ), (0 : ℝ))))
  obtain ⟨lamF, ΩF, GF, hΩF, hsubF, hGF, heqF⟩ :=
    (isSmoothFormFamilyAt_def o _ (0, 0)).mp hF_fam 0
  have hΩFpos_open : IsOpen (ΩF ∩ {qx | 0 < GF qx}) :=
    hGF.continuousOn.isOpen_inter_preimage hΩF isOpen_Ioi
  have hΩFpos_sub : ({((0 : ℝ), (0 : ℝ))} ×ˢ (univ : Set M)) ⊆ ΩF ∩ {qx | 0 < GF qx} := by
    rintro ⟨p, y⟩ ⟨hp, _⟩
    rw [mem_singleton_iff] at hp; subst hp
    refine ⟨hsubF ⟨mem_singleton _, trivial⟩, ?_⟩
    change 0 < GF ((0, 0), y)
    rw [← heqF (0, 0) y (hsubF ⟨mem_singleton _, trivial⟩)]
    simp only [μs, add_zero, zero_smul]
    exact smoothTopFormRatio_pos o (μ t₀) lamF y
  obtain ⟨U_F, hUF_open, hUF_00, hUF_sub⟩ := exists_isOpen_prod_univ_subset hΩFpos_open hΩFpos_sub
  have ht_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      IsPositiveTopForm o (μ₀.toSmoothForm + t • A μ₀) ∧ ((0 : ℝ), t) ∈ U_F :=
    (eventually_isPositiveTopForm_add_smul o μ₀ (A μ₀)).and
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (hUF_open.mem_nhds hUF_00))
  have hdBA_eq : dBA = W + densDirDeriv o B μ₀ (densDirDeriv o A μ₀ v) := by
    ext x v₀
    have hG_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (B (Φ p)).1 x v₀) (0, 0) :=
      (hB.smooth_comp Φ (0, 0) hΦ).contDiffAt_eval x v₀
    have hg₂ : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ (B (Φ (s, t))).1 x v₀)
        ((densDirDeriv o B (μs s) (A (μs s))).1 x v₀) 0 :=
      Filter.Eventually.of_forall fun s ↦
        (hasDensDirDerivAt_def o B (μs s) (A (μs s)) _).mp
          (hB.hasDensDirDerivAt (μs s) (A (μs s))) x v₀
    have hg₁ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ (B (Φ (s, t))).1 x v₀)
          ((densDirDeriv o B (densRay o μ₀ (A μ₀) t)
            (v + t • densDirDeriv o A μ₀ v)).1 x v₀) 0 := by
      filter_upwards [ht_ev] with t ⟨_, htU⟩
      have hpos_near : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
          IsPositiveTopForm o ((μs s).toSmoothForm + t • A (μs s)) := by
        have hsU : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (s, t) ∈ U_F :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually
            (hUF_open.mem_nhds htU)
        filter_upwards [hsU] with s hs
        rw [isPositiveTopForm_iff_smoothTopFormRatio_pos o _ lamF]
        intro y
        rw [heqF (s, t) y (hUF_sub ⟨hs, trivial⟩).1]
        exact (hUF_sub ⟨hs, trivial⟩).2
      let ψ : ℝ → PositiveDensity o := fun s ↦ Φ (s, t)
      have hA_d : HasSmoothFormDerivAt (fun s ↦ A (μs s)) (densDirDeriv o A μ₀ v) 0 := by
        simpa [μs, μ₀] using hA.chain_rule μs v 0 hμs_fam hμs
      have hsum : HasSmoothFormDerivAt
          (fun s ↦ (μs s).toSmoothForm + t • A (μs s))
          (v + t • densDirDeriv o A μ₀ v) 0 :=
        hμs.add (hA_d.const_smul t)
      have heq_form : (fun s ↦ (μs s).toSmoothForm + t • A (μs s)) =ᶠ[𝓝 0]
          fun s ↦ (ψ s).toSmoothForm :=
        hpos_near.mono fun s hs ↦ by simp only [ψ, Φ, densRay_of_isPositiveTopForm o _ _ t hs]
      have hψ_deriv : HasSmoothFormDerivAt (fun s ↦ (ψ s).toSmoothForm)
          (v + t • densDirDeriv o A μ₀ v) 0 :=
        hsum.congr_of_eventuallyEq heq_form
      have hψ_fam : IsSmoothDensFamilyAt o ψ 0 := by
        rw [isSmoothDensFamilyAt_def]
        exact (((isSmoothDensFamilyAt_def o _ 0).mp hμs_fam).add
          (hA_comp.const_smul t)).congr_of_eventuallyEq heq_form
      have hψ0 : ψ 0 = densRay o μ₀ (A μ₀) t := by simp [ψ, Φ, μs, μ₀]
      have hchain := hB.chain_rule ψ (v + t • densDirDeriv o A μ₀ v) 0 hψ_fam hψ_deriv
      rw [hψ0] at hchain
      exact hasSmoothFormDerivAt_eval_deriv hchain x v₀
    have hrem_d : HasDerivAt
        (fun t ↦ (densDirDeriv o B (densRay o μ₀ (A μ₀) t)
          (v + t • densDirDeriv o A μ₀ v)).1 x v₀)
        (W.1 x v₀ + (densDirDeriv o B μ₀ (densDirDeriv o A μ₀ v)).1 x v₀) 0 := by
      let Z := densDirDeriv o A μ₀ v
      have heq_lin :
          (fun t ↦ (densDirDeriv o B (densRay o μ₀ (A μ₀) t) (v + t • Z)).1 x v₀) =
            fun t ↦ (densDirDeriv o B (densRay o μ₀ (A μ₀) t) v).1 x v₀ +
              t * (densDirDeriv o B (densRay o μ₀ (A μ₀) t) Z).1 x v₀ := by
        ext t; rw [hB.densDirDeriv_add_right, hB.densDirDeriv_smul_right,
          smoothForm_add_apply, smoothForm_smul_apply]
      rw [heq_lin]
      have hrayA : IsSmoothDensFamilyAt o (densRay o μ₀ (A μ₀)) 0 :=
        (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ₀ (A μ₀))
      have hZ_cont : HasDerivAt
          (fun t ↦ (densDirDeriv o B (densRay o μ₀ (A μ₀) t) Z).1 x v₀)
          (deriv (fun t ↦ (densDirDeriv o B (densRay o μ₀ (A μ₀) t) Z).1 x v₀) 0) 0 :=
        ((hB.isSmoothFormFamilyAt_densDirDeriv hrayA
          (isSmoothFormFamilyAt_const o μ₀ Z 0)).contDiffAt_eval x v₀
          |>.differentiableAt (by simp)).hasDerivAt
      have hW_ev := hasSmoothFormDerivAt_eval_deriv hW x v₀
      exact (hW_ev.add ((hasDerivAt_id (0 : ℝ)).mul hZ_cont)).congr_deriv (by
        simp [μ₀, densRay_zero, Z])
    have hres := mixed_partial_eq_of_contDiffAt hG_cd hg₁ hg₂ hrem_d
      (hasSmoothFormDerivAt_eval_deriv hdBA x v₀)
    simpa [smoothForm_add_apply] using hres.symm
  rw [hdBA_eq] at hdBA
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀] at hdBA ⊢
  intro x
  have hd0 : HasDerivAt
      (fun s ↦ smoothTopFormRatio o (densDirDeriv o B (μs s) (A (μs s))) μ₀ x)
      (smoothTopFormRatio o (W + densDirDeriv o B μ₀ (densDirDeriv o A μ₀ v)) μ₀ x)
      (t₀ - t₀) := by
    simpa only [sub_self] using hdBA x
  have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ :=
    (hasDerivAt_id t₀).sub_const t₀
  have hd := HasDerivAt.comp (h := fun t : ℝ ↦ t - t₀) t₀ hd0 hsub
  simpa only [Function.comp_def, mul_one, μs, μ₀, add_sub_cancel] using hd

/-- Commutation of second directional derivatives on `PositiveDensity o` (flatness of the trivial
connection $D = \nabla^{(-1)}$): $D(DC.B).A - D(DC.A).B = DC.([A, B])$. -/
theorem densDirDeriv_comm [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {A B C : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (hC : IsSmoothDensVecField o C) (μ₀ : PositiveDensity o) :
    densDirDeriv o (fun ν ↦ densDirDeriv o C ν (B ν)) μ₀ (A μ₀) -
      densDirDeriv o (fun ν ↦ densDirDeriv o C ν (A ν)) μ₀ (B μ₀) =
      densDirDeriv o C μ₀ (densLieBracket o A B μ₀) := by
  have hrayA : IsSmoothDensFamilyAt o (densRay o μ₀ (A μ₀)) 0 :=
    (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ₀ (A μ₀))
  have hrayB : IsSmoothDensFamilyAt o (densRay o μ₀ (B μ₀)) 0 :=
    (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ₀ (B μ₀))
  obtain ⟨W₁₂, hW₁₂, _⟩ := (hC.isSmoothFormFamilyAt_densDirDeriv hrayB
    (isSmoothFormFamilyAt_const o μ₀ (A μ₀) 0)).exists_hasSmoothFormDerivAt μ₀
  obtain ⟨W₂₁, hW₂₁, _⟩ := (hC.isSmoothFormFamilyAt_densDirDeriv hrayA
    (isSmoothFormFamilyAt_const o μ₀ (B μ₀) 0)).exists_hasSmoothFormDerivAt μ₀
  have h1 : densDirDeriv o (fun ν ↦ densDirDeriv o C ν (B ν)) μ₀ (A μ₀) =
      W₁₂ + densDirDeriv o C μ₀ (densDirDeriv o B μ₀ (A μ₀)) :=
    (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
      simpa only [densRay_zero] using hasSmoothFormDerivAt_densDirDeriv_along o hB hC hrayA
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ₀ (A μ₀)))
        (by simpa only [densRay_zero] using hW₁₂))).densDirDeriv_eq
  have h2 : densDirDeriv o (fun ν ↦ densDirDeriv o C ν (A ν)) μ₀ (B μ₀) =
      W₂₁ + densDirDeriv o C μ₀ (densDirDeriv o A μ₀ (B μ₀)) :=
    (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
      simpa only [densRay_zero] using hasSmoothFormDerivAt_densDirDeriv_along o hA hC hrayB
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ₀ (B μ₀)))
        (by simpa only [densRay_zero] using hW₂₁))).densDirDeriv_eq
  have hW_symm : W₁₂ = W₂₁ := by
    ext x v
    have hplane : IsSmoothDensFamilyAt o (fun p : ℝ × ℝ ↦ densPlane o μ₀ (A μ₀) (B μ₀) p.1 p.2)
        (0, 0) :=
      (isSmoothDensFamilyAt_def o _ (0, 0)).mpr (isSmoothFormFamilyAt_densPlane o μ₀ (A μ₀) (B μ₀))
    have hG₀_cd : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ ↦ (C (densPlane o μ₀ (A μ₀) (B μ₀) p.1 p.2)).1 x v) (0, 0) :=
      (hC.smooth_comp _ (0, 0) hplane).contDiffAt_eval x v
    obtain ⟨U, hU_eq, hU_open, hU_00⟩ := _root_.eventually_nhds_iff.mp
      (eventually_isPositiveTopForm_add_two o μ₀ (A μ₀) (B μ₀))
    have hg₁ : ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ (C (densPlane o μ₀ (A μ₀) (B μ₀) s t)).1 x v)
          ((densDirDeriv o C (densRay o μ₀ (B μ₀) t) (A μ₀)).1 x v) 0 := by
      have htU : ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : ℝ), t) ∈ U :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hU_open.mem_nhds hU_00)
      filter_upwards [htU] with t ht
      have ht_pos : IsPositiveTopForm o (μ₀.toSmoothForm + t • B μ₀) := by
        simpa using hU_eq (0, t) ht
      have hev : (fun s ↦ (C (densPlane o μ₀ (A μ₀) (B μ₀) s t)).1 x v) =ᶠ[𝓝 0]
          fun s ↦ (C (densRay o (densRay o μ₀ (B μ₀) t) (A μ₀) s)).1 x v := by
        have hsU : ∀ᶠ s in 𝓝 (0 : ℝ), (s, t) ∈ U :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually (hU_open.mem_nhds ht)
        filter_upwards [hsU] with s hs
        have hray_t := densRay_of_isPositiveTopForm o μ₀ (B μ₀) t ht_pos
        have hs_pos' : IsPositiveTopForm o ((densRay o μ₀ (B μ₀) t).toSmoothForm + s • A μ₀) := by
          have hcomm : μ₀.toSmoothForm + t • B μ₀ + s • A μ₀ =
              μ₀.toSmoothForm + s • A μ₀ + t • B μ₀ := by abel
          rw [hray_t, hcomm]
          exact hU_eq (s, t) hs
        have h1 : densPlane o μ₀ (A μ₀) (B μ₀) s t =
            densRay o (densRay o μ₀ (B μ₀) t) (A μ₀) s := by
          rw [densPlane_of_isPositiveTopForm o μ₀ (A μ₀) (B μ₀) s t (hU_eq (s, t) hs),
            densRay_of_isPositiveTopForm o _ (A μ₀) s hs_pos']
          apply PositiveDensity.ext
          change μ₀.toSmoothForm + s • A μ₀ + t • B μ₀ =
            (densRay o μ₀ (B μ₀) t).toSmoothForm + s • A μ₀
          rw [hray_t]
          change μ₀.toSmoothForm + s • A μ₀ + t • B μ₀ =
            μ₀.toSmoothForm + t • B μ₀ + s • A μ₀
          abel
        rw [h1]
      exact (hasDensDirDerivAt_def o C (densRay o μ₀ (B μ₀) t) (A μ₀) _ |>.mp
        (hC.hasDensDirDerivAt (densRay o μ₀ (B μ₀) t) (A μ₀)) x v).congr_of_eventuallyEq hev
    have hg₂ : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun t ↦ (C (densPlane o μ₀ (A μ₀) (B μ₀) s t)).1 x v)
          ((densDirDeriv o C (densRay o μ₀ (A μ₀) s) (B μ₀)).1 x v) 0 := by
      have hsU : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : ℝ)) ∈ U :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hU_open.mem_nhds hU_00)
      filter_upwards [hsU] with s hs
      have hs_pos : IsPositiveTopForm o (μ₀.toSmoothForm + s • A μ₀) := by
        simpa using hU_eq (s, 0) hs
      have hev : (fun t ↦ (C (densPlane o μ₀ (A μ₀) (B μ₀) s t)).1 x v) =ᶠ[𝓝 0]
          fun t ↦ (C (densRay o (densRay o μ₀ (A μ₀) s) (B μ₀) t)).1 x v := by
        have htU : ∀ᶠ t in 𝓝 (0 : ℝ), (s, t) ∈ U :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually (hU_open.mem_nhds hs)
        filter_upwards [htU] with t ht
        have hray_s := densRay_of_isPositiveTopForm o μ₀ (A μ₀) s hs_pos
        have ht_pos' : IsPositiveTopForm o ((densRay o μ₀ (A μ₀) s).toSmoothForm + t • B μ₀) := by
          rw [hray_s]
          exact hU_eq (s, t) ht
        have h1 : densPlane o μ₀ (A μ₀) (B μ₀) s t =
            densRay o (densRay o μ₀ (A μ₀) s) (B μ₀) t := by
          rw [densPlane_of_isPositiveTopForm o μ₀ (A μ₀) (B μ₀) s t (hU_eq (s, t) ht),
            densRay_of_isPositiveTopForm o _ (B μ₀) t ht_pos']
          apply PositiveDensity.ext
          change μ₀.toSmoothForm + s • A μ₀ + t • B μ₀ =
            (densRay o μ₀ (A μ₀) s).toSmoothForm + t • B μ₀
          rw [hray_s]
        rw [h1]
      exact (hasDensDirDerivAt_def o C (densRay o μ₀ (A μ₀) s) (B μ₀) _ |>.mp
        (hC.hasDensDirDerivAt (densRay o μ₀ (A μ₀) s) (B μ₀)) x v).congr_of_eventuallyEq hev
    exact mixed_partial_eq_of_contDiffAt hG₀_cd hg₁ hg₂
      (hasSmoothFormDerivAt_eval_deriv hW₁₂ x v)
      (hasSmoothFormDerivAt_eval_deriv hW₂₁ x v)
  rw [h1, h2, hW_symm, densLieBracket_def, sub_eq_add_neg (densDirDeriv o B μ₀ (A μ₀)),
    hC.densDirDeriv_add_right, ← neg_one_smul ℝ (densDirDeriv o A μ₀ (B μ₀)),
    hC.densDirDeriv_smul_right]
  module

/-- Directional derivative of a smooth vector field along another smooth vector field is smooth. -/
theorem isSmoothDensVecField_densDirDeriv [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B) :
    IsSmoothDensVecField o (fun ν ↦ densDirDeriv o B ν (A ν)) where
  smooth_comp μ p₀ hμ := hB.isSmoothFormFamilyAt_densDirDeriv hμ (hA.smooth_comp μ p₀ hμ)
  deriv_linear μ₀ := by
    have hrayA : IsSmoothDensFamilyAt o (densRay o μ₀ (A μ₀)) 0 :=
      (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ₀ (A μ₀))
    have hW (v : SmoothForm I M ℝ k) := (hB.isSmoothFormFamilyAt_densDirDeriv hrayA
      (isSmoothFormFamilyAt_const o μ₀ v 0)).exists_hasSmoothFormDerivAt μ₀
    have hlin (v : SmoothForm I M ℝ k) {W : SmoothForm I M ℝ k}
        (hw : HasSmoothFormDerivAt (fun t ↦ densDirDeriv o B (densRay o μ₀ (A μ₀) t) v) W 0) :
        densDirDeriv o (fun ν ↦ densDirDeriv o B ν (A ν)) μ₀ v =
          W + densDirDeriv o B μ₀ (densDirDeriv o A μ₀ v) :=
      (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
        simpa only [densRay_zero] using hasSmoothFormDerivAt_densDirDeriv_along o hA hB
          ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ₀ v))
          (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ₀ v))
          (by simpa only [densRay_zero] using hw))).densDirDeriv_eq
    refine ⟨fun a₁ a₂ ↦ ?_, fun r a ↦ ?_⟩
    · obtain ⟨W₁, hW₁, _⟩ := hW a₁
      obtain ⟨W₂, hW₂, _⟩ := hW a₂
      have hWsum : HasSmoothFormDerivAt
          (fun t ↦ densDirDeriv o B (densRay o μ₀ (A μ₀) t) (a₁ + a₂)) (W₁ + W₂) 0 := by
        simpa only [hB.densDirDeriv_add_right] using hW₁.add hW₂
      rw [hlin (a₁ + a₂) hWsum, hlin a₁ hW₁, hlin a₂ hW₂, hA.densDirDeriv_add_right,
        hB.densDirDeriv_add_right]
      abel
    · obtain ⟨Wa, hWa, _⟩ := hW a
      have hWsm : HasSmoothFormDerivAt
          (fun t ↦ densDirDeriv o B (densRay o μ₀ (A μ₀) t) (r • a)) (r • Wa) 0 := by
        simpa only [hB.densDirDeriv_smul_right] using hWa.const_smul r
      rw [hlin (r • a) hWsm, hlin a hWa, hA.densDirDeriv_smul_right,
        hB.densDirDeriv_smul_right, smul_add]
  chain_rule μ v t₀ hμ_fam hμ := by
    have hrayA : IsSmoothDensFamilyAt o (densRay o (μ t₀) (A (μ t₀))) 0 :=
      (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o (μ t₀) (A (μ t₀)))
    obtain ⟨W, hW, _⟩ := (hB.isSmoothFormFamilyAt_densDirDeriv hrayA
      (isSmoothFormFamilyAt_const o (μ t₀) v 0)).exists_hasSmoothFormDerivAt (μ t₀)
    have heq : densDirDeriv o (fun ν ↦ densDirDeriv o B ν (A ν)) (μ t₀) v =
        W + densDirDeriv o B (μ t₀) (densDirDeriv o A (μ t₀) v) :=
      (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
        simpa only [densRay_zero] using hasSmoothFormDerivAt_densDirDeriv_along o hA hB
          ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o (μ t₀) v))
          (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o (μ t₀) v))
          (by simpa only [densRay_zero] using hW))).densDirDeriv_eq
    rw [heq]
    exact hasSmoothFormDerivAt_densDirDeriv_along o hA hB hμ_fam hμ hW

/-- The tautological vector field `ν ↦ ν.toSmoothForm` on `PositiveDensity o` is smooth. -/
theorem isSmoothDensVecField_toSmoothForm [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) :
    IsSmoothDensVecField o (fun ν ↦ ν.toSmoothForm) where
  smooth_comp _ _ hμ := (isSmoothDensFamilyAt_def o _ _).mp hμ
  deriv_linear μ := ⟨fun a₁ a₂ ↦ by simp only [densDirDeriv_toSmoothForm],
    fun r a ↦ by simp only [densDirDeriv_toSmoothForm]⟩
  chain_rule _ v _ _ hμ := by simpa only [densDirDeriv_toSmoothForm] using hμ

/-- Helper lemma to establish `IsSmoothDensVecField` from a known directional derivative map. -/
private lemma isSmoothDensVecField_of_hasDeriv [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (F : PositiveDensity o → SmoothForm I M ℝ k)
    (dF : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k)
    (hsmooth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (μ : P → PositiveDensity o) (p₀ : P),
      IsSmoothDensFamilyAt o μ p₀ → IsSmoothFormFamilyAt o (fun p ↦ F (μ p)) p₀)
    (hlin : ∀ μ, (∀ a₁ a₂, dF μ (a₁ + a₂) = dF μ a₁ + dF μ a₂) ∧
      (∀ (r : ℝ) a, dF μ (r • a) = r • dF μ a))
    (hchain : ∀ (μ : ℝ → PositiveDensity o) (v : SmoothForm I M ℝ k) (t₀ : ℝ),
      IsSmoothDensFamilyAt o μ t₀ → HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) v t₀ →
      HasSmoothFormDerivAt (fun t ↦ F (μ t)) (dF (μ t₀) v) t₀) :
    IsSmoothDensVecField o F where
  smooth_comp := hsmooth
  deriv_linear μ := by
    have hd (a : SmoothForm I M ℝ k) : densDirDeriv o F μ a = dF μ a :=
      (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
        simpa only [densRay_zero] using hchain (densRay o μ a) a 0
          ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ a))
          (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ a))))
        |>.densDirDeriv_eq
    simp_rw [hd]
    exact hlin μ
  chain_rule μ v t₀ hμ_fam hμ := by
    have hd : densDirDeriv o F (μ t₀) v = dF (μ t₀) v :=
      (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
        simpa only [densRay_zero] using hchain (densRay o (μ t₀) v) v 0
          ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o (μ t₀) v))
          (hasSmoothFormDerivAt_of_hasDensDirDerivAt
            (hasDensDirDerivAt_toSmoothForm o (μ t₀) v))))
        |>.densDirDeriv_eq
    rw [hd]
    exact hchain μ v t₀ hμ_fam hμ

theorem IsSmoothDensVecField.add [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B) :
    IsSmoothDensVecField o (fun ν ↦ A ν + B ν) :=
  isSmoothDensVecField_of_hasDeriv (fun ν ↦ A ν + B ν)
    (fun ν v ↦ densDirDeriv o A ν v + densDirDeriv o B ν v)
    (fun μ p₀ hμ ↦ (hA.smooth_comp μ p₀ hμ).add (hB.smooth_comp μ p₀ hμ))
    (fun μ ↦ ⟨fun a₁ a₂ ↦ by
        rw [hA.densDirDeriv_add_right, hB.densDirDeriv_add_right]; abel,
      fun r a ↦ by
        rw [hA.densDirDeriv_smul_right, hB.densDirDeriv_smul_right, smul_add]⟩)
    (fun μ v t₀ hμ_fam hμ ↦ (hA.chain_rule μ v t₀ hμ_fam hμ).add (hB.chain_rule μ v t₀ hμ_fam hμ))

theorem IsSmoothDensVecField.const_smul [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (r : ℝ) {A : PositiveDensity o → SmoothForm I M ℝ k} (hA : IsSmoothDensVecField o A) :
    IsSmoothDensVecField o (fun ν ↦ r • A ν) :=
  isSmoothDensVecField_of_hasDeriv (fun ν ↦ r • A ν) (fun ν v ↦ r • densDirDeriv o A ν v)
    (fun μ p₀ hμ ↦ (hA.smooth_comp μ p₀ hμ).const_smul r)
    (fun μ ↦ ⟨fun a₁ a₂ ↦ by rw [hA.densDirDeriv_add_right, smul_add],
      fun s a ↦ by rw [hA.densDirDeriv_smul_right, smul_comm]⟩)
    (fun μ v t₀ hμ_fam hμ ↦ (hA.chain_rule μ v t₀ hμ_fam hμ).const_smul r)

theorem IsSmoothDensVecField.neg [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A : PositiveDensity o → SmoothForm I M ℝ k} (hA : IsSmoothDensVecField o A) :
    IsSmoothDensVecField o (fun ν ↦ -A ν) := by
  simpa only [neg_one_smul] using hA.const_smul (-1 : ℝ)

theorem IsSmoothDensVecField.sub [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B) :
    IsSmoothDensVecField o (fun ν ↦ A ν - B ν) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

theorem densDirDeriv_add_left [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (μ : PositiveDensity o) (v : SmoothForm I M ℝ k) :
    densDirDeriv o (fun ν ↦ A ν + B ν) μ v = densDirDeriv o A μ v + densDirDeriv o B μ v :=
  (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
    simpa only [densRay_zero] using
      ((hA.chain_rule (densRay o μ v) v 0
        ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ v))
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ v))).add
        (hB.chain_rule (densRay o μ v) v 0
          ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ v))
          (hasSmoothFormDerivAt_of_hasDensDirDerivAt
            (hasDensDirDerivAt_toSmoothForm o μ v)))))).densDirDeriv_eq

theorem densDirDeriv_const_smul_left [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (r : ℝ) {A : PositiveDensity o → SmoothForm I M ℝ k} (hA : IsSmoothDensVecField o A)
    (μ : PositiveDensity o) (v : SmoothForm I M ℝ k) :
    densDirDeriv o (fun ν ↦ r • A ν) μ v = r • densDirDeriv o A μ v :=
  (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
    simpa only [densRay_zero] using
      (hA.chain_rule (densRay o μ v) v 0
        ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ v))
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt
          (hasDensDirDerivAt_toSmoothForm o μ v))).const_smul r)).densDirDeriv_eq

theorem densDirDeriv_sub_left [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (μ : PositiveDensity o) (v : SmoothForm I M ℝ k) :
    densDirDeriv o (fun ν ↦ A ν - B ν) μ v = densDirDeriv o A μ v - densDirDeriv o B μ v :=
  (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
    simpa only [densRay_zero] using
      ((hA.chain_rule (densRay o μ v) v 0
        ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ v))
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ v))).sub
        (hB.chain_rule (densRay o μ v) v 0
          ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ v))
          (hasSmoothFormDerivAt_of_hasDensDirDerivAt
            (hasDensDirDerivAt_toSmoothForm o μ v)))))).densDirDeriv_eq

theorem IsSmoothDensVecField.funSMulₗ_ratio_mul [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B) :
    IsSmoothDensVecField o (fun ν ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν) (B ν)) :=
  isSmoothDensVecField_of_hasDeriv
    (fun ν ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν) (B ν))
    (fun ν v ↦
      SmoothForm.funSMulₗ (smoothTopFormRatio o (densDirDeriv o A ν v) ν) (B ν) +
      SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν) (densDirDeriv o B ν v) -
      SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν * smoothTopFormRatio o (B ν) ν) v)
    (fun μ p₀ hμ ↦
      (hA.smooth_comp μ p₀ hμ).funSMulₗ_ratio_mul (hB.smooth_comp μ p₀ hμ) hμ)
    (fun μ ↦ ⟨fun a₁ a₂ ↦ by
        ext x w
        rw [hA.densDirDeriv_add_right, hB.densDirDeriv_add_right]
        simp only [smoothForm_add_apply, smoothForm_sub_apply, funSMulₗ_apply,
          smoothTopFormRatio_add, ContMDiffMap.coe_add, Pi.add_apply]
        ring,
      fun r a ↦ by
        ext x w
        rw [hA.densDirDeriv_smul_right, hB.densDirDeriv_smul_right]
        simp only [smoothForm_add_apply, smoothForm_sub_apply, smoothForm_smul_apply,
          funSMulₗ_apply, smoothTopFormRatio_smul, ContMDiffMap.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        ring⟩)
    (fun μ v t₀ hμ_fam hμ ↦
      hasSmoothFormDerivAt_funSMulₗ_ratio o hμ
        (hA.chain_rule μ v t₀ hμ_fam hμ) (hB.chain_rule μ v t₀ hμ_fam hμ))

theorem densDirDeriv_funSMulₗ_ratio [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (μ : PositiveDensity o) (v : SmoothForm I M ℝ k) :
    densDirDeriv o (fun ν ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν) (B ν)) μ v =
      SmoothForm.funSMulₗ (smoothTopFormRatio o (densDirDeriv o A μ v) μ) (B μ) +
      SmoothForm.funSMulₗ (smoothTopFormRatio o (A μ) μ) (densDirDeriv o B μ v) -
      SmoothForm.funSMulₗ (smoothTopFormRatio o (A μ) μ * smoothTopFormRatio o (B μ) μ) v :=
  (hasDensDirDerivAt_of_hasSmoothFormDerivAt (by
    simpa only [densRay_zero] using hasSmoothFormDerivAt_funSMulₗ_ratio o
      (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ v))
      (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hA.hasDensDirDerivAt μ v))
      (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hB.hasDensDirDerivAt μ v)))).densDirDeriv_eq

theorem IsSmoothDensVecField.smul_scalar [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {φ : PositiveDensity o → ℝ} {dφ : PositiveDensity o → SmoothForm I M ℝ k → ℝ}
    {C : PositiveDensity o → SmoothForm I M ℝ k}
    (hsmooth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (μ : P → PositiveDensity o) (p₀ : P),
      IsSmoothDensFamilyAt o μ p₀ → ContDiffAt ℝ ∞ (fun p ↦ φ (μ p)) p₀)
    (hlin : ∀ μ, (∀ a₁ a₂, dφ μ (a₁ + a₂) = dφ μ a₁ + dφ μ a₂) ∧
      (∀ (r : ℝ) a, dφ μ (r • a) = r * dφ μ a))
    (hchain : ∀ (μ : ℝ → PositiveDensity o) (v : SmoothForm I M ℝ k) (t₀ : ℝ),
      IsSmoothDensFamilyAt o μ t₀ → HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) v t₀ →
      HasDerivAt (fun t ↦ φ (μ t)) (dφ (μ t₀) v) t₀)
    (hC : IsSmoothDensVecField o C) :
    IsSmoothDensVecField o (fun ν ↦ φ ν • C ν) :=
  isSmoothDensVecField_of_hasDeriv (fun ν ↦ φ ν • C ν)
    (fun ν v ↦ dφ ν v • C ν + φ ν • densDirDeriv o C ν v)
    (fun μ p₀ hμ ↦ (hC.smooth_comp μ p₀ hμ).smul_contDiff (hsmooth μ p₀ hμ))
    (fun μ ↦ ⟨fun a₁ a₂ ↦ by
        rw [(hlin μ).1 a₁ a₂, hC.densDirDeriv_add_right, add_smul, smul_add]; abel,
      fun r a ↦ by
        rw [(hlin μ).2 r a, hC.densDirDeriv_smul_right, smul_add, mul_smul,
          smul_comm (φ μ) r (densDirDeriv o C μ a)]⟩)
    (fun μ v t₀ hμ_fam hμ ↦
      (hC.chain_rule μ v t₀ hμ_fam hμ).smul_scalar (hchain μ v t₀ hμ_fam hμ))

theorem IsSmoothDensVecField.smul_fisherRaoMetric [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B C : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (hC : IsSmoothDensVecField o C) :
    IsSmoothDensVecField o (fun ν ↦ fisherRaoMetric o ν (A ν) (B ν) • C ν) :=
  hC.smul_scalar
    (dφ := fun ν v ↦ fisherRaoMetric o ν (densDirDeriv o A ν v) (B ν) +
      fisherRaoMetric o ν (A ν) (densDirDeriv o B ν v) -
      integralTopForm o (SmoothForm.funSMulₗ
        (smoothTopFormRatio o (A ν) ν * smoothTopFormRatio o (B ν) ν) v).1)
    (fun μ p₀ hμ ↦
      hμ.contDiffAt_fisherRaoMetric (hA.smooth_comp μ p₀ hμ) (hB.smooth_comp μ p₀ hμ))
    (fun ν ↦ ⟨fun a₁ a₂ ↦ by
        rw [hA.densDirDeriv_add_right, hB.densDirDeriv_add_right,
          fisherRaoMetric_add_left, fisherRaoMetric_add_right,
          integralTopForm_funSMulₗ_ratio_triple, integralTopForm_funSMulₗ_ratio_triple,
          integralTopForm_funSMulₗ_ratio_triple, map_add, fisherRaoMetric_add_right]
        ring,
      fun r a ↦ by
        rw [hA.densDirDeriv_smul_right, hB.densDirDeriv_smul_right,
          fisherRaoMetric_smul_left, fisherRaoMetric_smul_right,
          integralTopForm_funSMulₗ_ratio_triple, integralTopForm_funSMulₗ_ratio_triple,
          map_smul, fisherRaoMetric_smul_right]
        ring⟩)
    (fun μ v t₀ hμ_fam hμ ↦
      hasDerivAt_fisherRaoMetric o hμ_fam (hA.smooth_comp μ t₀ hμ_fam)
        (hB.smooth_comp μ t₀ hμ_fam) hμ (hA.chain_rule μ v t₀ hμ_fam hμ)
        (hB.chain_rule μ v t₀ hμ_fam hμ))

theorem IsSmoothDensVecField.comp_normalize [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : PositiveDensity o → SmoothForm I M ℝ k} (hF : IsSmoothDensVecField o F) :
    IsSmoothDensVecField o (fun ν ↦ F ν.normalize.toPositiveDensity) :=
  isSmoothDensVecField_of_hasDeriv
    (fun ν ↦ F ν.normalize.toPositiveDensity)
    (fun ν v ↦ densDirDeriv o F ν.normalize.toPositiveDensity
      ((integralTopForm o ν.toSmoothForm.1)⁻¹ • v -
        ((integralTopForm o v.1) / (integralTopForm o ν.toSmoothForm.1) ^ 2) • ν.toSmoothForm))
    (fun μ p₀ hμ ↦ hF.smooth_comp (fun p ↦ (μ p).normalize.toPositiveDensity) p₀ hμ.normalize)
    (fun ν ↦ ⟨fun a₁ a₂ ↦ by
        have hsum : (integralTopForm o ν.toSmoothForm.1)⁻¹ • (a₁ + a₂) -
            (integralTopForm o (a₁ + a₂).1 / integralTopForm o ν.toSmoothForm.1 ^ 2) •
              ν.toSmoothForm =
            ((integralTopForm o ν.toSmoothForm.1)⁻¹ • a₁ -
              (integralTopForm o a₁.1 / integralTopForm o ν.toSmoothForm.1 ^ 2) • ν.toSmoothForm) +
            ((integralTopForm o ν.toSmoothForm.1)⁻¹ • a₂ -
              (integralTopForm o a₂.1 / integralTopForm o ν.toSmoothForm.1 ^ 2) •
                ν.toSmoothForm) := by
          rw [SmoothForm.add_toRoughForm,
            integralTopForm_add_of_compactSpace o (a₁.isSmoothForm.of_le (by simp))
              (a₂.isSmoothForm.of_le (by simp)),
            add_div, add_smul, smul_add]
          abel
        rw [hsum, hF.densDirDeriv_add_right],
      fun r a ↦ by
        have hsm : (integralTopForm o ν.toSmoothForm.1)⁻¹ • (r • a) -
            (integralTopForm o (r • a).1 / integralTopForm o ν.toSmoothForm.1 ^ 2) •
              ν.toSmoothForm =
            r • ((integralTopForm o ν.toSmoothForm.1)⁻¹ • a -
              (integralTopForm o a.1 / integralTopForm o ν.toSmoothForm.1 ^ 2) •
                ν.toSmoothForm) := by
          rw [SmoothForm.smul_toRoughForm, integralTopForm_smul, mul_div_assoc, mul_smul,
            smul_sub, smul_comm]
        rw [hsm, hF.densDirDeriv_smul_right]⟩)
    (fun μ v t₀ hμ_fam hμ ↦
      hF.chain_rule (fun t ↦ (μ t).normalize.toPositiveDensity) _ t₀ hμ_fam.normalize
        (hasSmoothFormDerivAt_normalize o hμ_fam hμ))

theorem isSmoothDensVecField_densLieBracket [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B) :
    IsSmoothDensVecField o (densLieBracket o A B) := by
  have heq : densLieBracket o A B =
      fun ν ↦ densDirDeriv o B ν (A ν) - densDirDeriv o A ν (B ν) := by
    funext ν; rw [densLieBracket_def]
  rw [heq]
  exact (isSmoothDensVecField_densDirDeriv hA hB).sub (isSmoothDensVecField_densDirDeriv hB hA)

theorem isSmoothDensVecField_densAlphaConn [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (α : ℝ)
    {A B : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B) :
    IsSmoothDensVecField o (densAlphaConn o α A B) := by
  have heq : densAlphaConn o α A B = fun ν ↦ densDirDeriv o B ν (A ν) -
      ((1 + α) / 2) • SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν) (B ν) := by
    funext ν; rw [densAlphaConn_def]
  rw [heq]
  exact (isSmoothDensVecField_densDirDeriv hA hB).sub
    ((hA.funSMulₗ_ratio_mul hB).const_smul ((1 + α) / 2))

theorem isProbTangent_probDirDeriv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) {v : SmoothForm I M ℝ k} (hv : IsProbTangent o v) :
    IsProbTangent o (probDirDeriv o b μ v hv) := by
  rw [isProbTangent_iff]
  have hfam : IsSmoothFormFamilyAt o (fun t ↦ b (probRay o μ v hv t)) 0 := by
    have hnorm : (fun t ↦ b (probRay o μ v hv t)) =
        fun t ↦ b (densRay o μ.toPositiveDensity v t).normalize := by
      ext t; rw [normalize_densRay_prob]
    rw [hnorm]
    exact hb.smooth_normalize.smooth_comp _ 0
      ((isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ.toPositiveDensity v))
  have hderiv : HasSmoothFormDerivAt (fun t ↦ b (probRay o μ v hv t))
      (probDirDeriv o b μ v hv) 0 :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity _ _ _).mpr
      ((hasProbDirDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity b μ v hv _).mp
        (hb.hasProbDirDerivAt μ v hv))
  have hd1 := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt hfam hderiv
  have hzero : (fun t ↦ integralTopForm o (b (probRay o μ v hv t)).1) = fun _ ↦ (0 : ℝ) := by
    ext t; exact (isProbTangent_iff o _).mp (hb.isProbTangent _)
  rw [hzero] at hd1
  exact hd1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem probDirDeriv_eq_densDirDeriv_of_eq [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {u : ProbabilityDensity o → SmoothForm I M ℝ k}
    {U : PositiveDensity o → SmoothForm I M ℝ k}
    (heq : ∀ ν : ProbabilityDensity o, U ν.toPositiveDensity = u ν)
    (μ : ProbabilityDensity o) {v : SmoothForm I M ℝ k} (hv : IsProbTangent o v) :
    probDirDeriv o u μ v hv = densDirDeriv o U μ.toPositiveDensity v := by
  simp only [probDirDeriv_def, densDirDeriv_def, ← heq, toPositiveDensity_probRay]

theorem isProbTangent_probLieBracket [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    IsProbTangent o (probLieBracket o a b ha.isProbTangent hb.isProbTangent μ) := by
  rw [probLieBracket_def, isProbTangent_iff]
  have h1 := (isProbTangent_iff o _).mp (isProbTangent_probDirDeriv o hb μ (ha.isProbTangent μ))
  have h2 := (isProbTangent_iff o _).mp (isProbTangent_probDirDeriv o ha μ (hb.isProbTangent μ))
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (probDirDeriv o a μ (b μ) (hb.isProbTangent μ)),
    SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o
      ((probDirDeriv o b μ (a μ) (ha.isProbTangent μ)).isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • probDirDeriv o a μ (b μ) (hb.isProbTangent μ)).isSmoothForm.of_le (by simp)),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, h1, h2]
  ring

theorem isProbTangent_probAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    IsProbTangent o (probAlphaConn o α a b ha μ) := by
  rw [probAlphaConn_def, isProbTangent_iff]
  let w₁ := probDirDeriv o b μ (a μ) (ha μ)
  let w₂ := SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ)
  let w₃ := fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) • μ.toSmoothForm
  change integralTopForm o (w₁ - ((1 + α) / 2) • (w₂ - w₃)).1 = 0
  have hw₁ : integralTopForm o w₁.1 = 0 :=
    (isProbTangent_iff o _).mp (isProbTangent_probDirDeriv o hb μ (ha μ))
  have hw₂ : integralTopForm o w₂.1 = fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) :=
    integralTopForm_funSMulₗ_ratio o μ.toPositiveDensity (a μ) (b μ)
  have hw₃ : integralTopForm o w₃.1 = fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) := by
    rw [SmoothForm.smul_toRoughForm, integralTopForm_smul, μ.integral_eq_one, mul_one]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (((1 + α) / 2) • (w₂ - w₃)),
    SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (w₁.isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • ((1 + α) / 2) • (w₂ - w₃)).isSmoothForm.of_le (by simp)),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, SmoothForm.smul_toRoughForm,
    integralTopForm_smul, sub_eq_add_neg w₂ w₃, ← neg_one_smul ℝ w₃, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (w₂.isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • w₃).isSmoothForm.of_le (by simp)),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, hw₁, hw₂, hw₃]
  ring

theorem IsSmoothProbVecField.add [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b) :
    IsSmoothProbVecField o (fun μ ↦ a μ + b μ) where
  isProbTangent μ := (mem_probTangentSubmodule o _).mp
    ((probTangentSubmodule o).add_mem ((mem_probTangentSubmodule o _).mpr (ha.isProbTangent μ))
      ((mem_probTangentSubmodule o _).mpr (hb.isProbTangent μ)))
  smooth_normalize := ha.smooth_normalize.add hb.smooth_normalize

theorem IsSmoothProbVecField.const_smul [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (r : ℝ)
    {a : ProbabilityDensity o → SmoothForm I M ℝ k} (ha : IsSmoothProbVecField o a) :
    IsSmoothProbVecField o (fun μ ↦ r • a μ) where
  isProbTangent μ := (mem_probTangentSubmodule o _).mp
    ((probTangentSubmodule o).smul_mem r ((mem_probTangentSubmodule o _).mpr (ha.isProbTangent μ)))
  smooth_normalize := ha.smooth_normalize.const_smul r

theorem IsSmoothProbVecField.neg [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {a : ProbabilityDensity o → SmoothForm I M ℝ k} (ha : IsSmoothProbVecField o a) :
    IsSmoothProbVecField o (fun μ ↦ -a μ) := by
  simpa only [neg_one_smul] using ha.const_smul (-1 : ℝ)

theorem IsSmoothProbVecField.sub [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b) :
    IsSmoothProbVecField o (fun μ ↦ a μ - b μ) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem isSmoothProbVecField_probDirDeriv [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b) :
    IsSmoothProbVecField o (fun μ ↦ probDirDeriv o b μ (a μ) (ha.isProbTangent μ)) where
  isProbTangent μ := isProbTangent_probDirDeriv o hb μ (ha.isProbTangent μ)
  smooth_normalize := by
    have heq : (fun ν : PositiveDensity o ↦
        probDirDeriv o b ν.normalize (a ν.normalize) (ha.isProbTangent ν.normalize)) =
        fun ν : PositiveDensity o ↦
          densDirDeriv o (fun η ↦ b η.normalize) ν.normalize.toPositiveDensity
            (a ν.normalize.toPositiveDensity.normalize) := by
      ext ν x v
      rw [probDirDeriv_eq_densDirDeriv_normalize, ProbabilityDensity.normalize_toPositiveDensity]
    rw [heq]
    exact (isSmoothDensVecField_densDirDeriv ha.smooth_normalize hb.smooth_normalize).comp_normalize

theorem isSmoothProbVecField_probLieBracket [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b) :
    IsSmoothProbVecField o (probLieBracket o a b ha.isProbTangent hb.isProbTangent) := by
  have heq : probLieBracket o a b ha.isProbTangent hb.isProbTangent =
      fun μ ↦ probDirDeriv o b μ (a μ) (ha.isProbTangent μ) -
        probDirDeriv o a μ (b μ) (hb.isProbTangent μ) :=
    funext fun μ ↦ probLieBracket_def o a b ha.isProbTangent hb.isProbTangent μ
  rw [heq]
  exact (isSmoothProbVecField_probDirDeriv ha hb).sub (isSmoothProbVecField_probDirDeriv hb ha)

theorem isSmoothProbVecField_probAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (α : ℝ)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b) :
    IsSmoothProbVecField o (probAlphaConn o α a b ha.isProbTangent) where
  isProbTangent μ := isProbTangent_probAlphaConn o α ha.isProbTangent hb μ
  smooth_normalize := by
    let A : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ a ν.normalize
    let B : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ b ν.normalize
    have h1 : IsSmoothDensVecField o
        (fun ν ↦ probDirDeriv o b ν.normalize (a ν.normalize) (ha.isProbTangent ν.normalize)) :=
      (isSmoothProbVecField_probDirDeriv ha hb).smooth_normalize
    have h2 : IsSmoothDensVecField o
        (fun ν ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν) ν) (B ν)) :=
      ha.smooth_normalize.funSMulₗ_ratio_mul hb.smooth_normalize
    have h3 : IsSmoothDensVecField o
        (fun ν ↦ fisherRaoMetric o ν (A ν) (B ν) • ν.toSmoothForm) :=
      ha.smooth_normalize.smul_fisherRaoMetric hb.smooth_normalize
        (isSmoothDensVecField_toSmoothForm o)
    have hcomb := (h2.sub h3).comp_normalize.const_smul ((1 + α) / 2)
    have heq : (fun ν : PositiveDensity o ↦
        probAlphaConn o α a b ha.isProbTangent ν.normalize) =
        fun ν : PositiveDensity o ↦
          probDirDeriv o b ν.normalize (a ν.normalize) (ha.isProbTangent ν.normalize) -
            ((1 + α) / 2) •
              (SmoothForm.funSMulₗ (smoothTopFormRatio o (A ν.normalize.toPositiveDensity)
                  ν.normalize.toPositiveDensity) (B ν.normalize.toPositiveDensity) -
                fisherRaoMetric o ν.normalize.toPositiveDensity
                  (A ν.normalize.toPositiveDensity) (B ν.normalize.toPositiveDensity) •
                  ν.normalize.toPositiveDensity.toSmoothForm) := by
      ext ν x v
      simp only [probAlphaConn_def, A, B, ProbabilityDensity.normalize_toPositiveDensity]
    rw [heq]
    exact h1.sub hcomb

theorem probLieBracket_eq_densLieBracket [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ μ, IsProbTangent o (a μ)) (hb : ∀ μ, IsProbTangent o (b μ))
    (μ : ProbabilityDensity o) :
    probLieBracket o a b ha hb μ =
      densLieBracket o (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity := by
  have ha_eq : a μ.toPositiveDensity.normalize = a μ := by
    rw [ProbabilityDensity.normalize_toPositiveDensity]
  have hb_eq : b μ.toPositiveDensity.normalize = b μ := by
    rw [ProbabilityDensity.normalize_toPositiveDensity]
  rw [probLieBracket_def, densLieBracket_def,
    probDirDeriv_eq_densDirDeriv_normalize, probDirDeriv_eq_densDirDeriv_normalize, ha_eq, hb_eq]

theorem probAlphaConn_eq_densAlphaConn_add [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ μ, IsProbTangent o (a μ)) (μ : ProbabilityDensity o) :
    probAlphaConn o α a b ha μ =
      densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity +
        (((1 + α) / 2) * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)) • μ.toSmoothForm := by
  have ha_eq : a μ.toPositiveDensity.normalize = a μ := by
    rw [ProbabilityDensity.normalize_toPositiveDensity]
  have hb_eq : b μ.toPositiveDensity.normalize = b μ := by
    rw [ProbabilityDensity.normalize_toPositiveDensity]
  rw [probAlphaConn_def, densAlphaConn_def, probDirDeriv_eq_densDirDeriv_normalize, ha_eq, hb_eq]
  simp only [smul_sub, mul_smul]
  abel

theorem probAlphaConn_add_right [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b₁ b₂ : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν))
    (hb₁ : IsSmoothProbVecField o b₁) (hb₂ : IsSmoothProbVecField o b₂)
    (μ : ProbabilityDensity o) :
    probAlphaConn o α a (fun ν ↦ b₁ ν + b₂ ν) ha μ =
      probAlphaConn o α a b₁ ha μ + probAlphaConn o α a b₂ ha μ := by
  rw [probAlphaConn_def, probAlphaConn_def, probAlphaConn_def,
    probDirDeriv_eq_densDirDeriv_normalize, probDirDeriv_eq_densDirDeriv_normalize,
    probDirDeriv_eq_densDirDeriv_normalize,
    densDirDeriv_add_left hb₁.smooth_normalize hb₂.smooth_normalize,
    fisherRaoMetric_add_right]
  ext x v
  simp only [smoothForm_add_apply, smoothForm_sub_apply, smoothForm_smul_apply, funSMulₗ_apply]
  ring

theorem probAlphaConn_smul_right [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α r : ℝ)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    probAlphaConn o α a (fun ν ↦ r • b ν) ha μ = r • probAlphaConn o α a b ha μ := by
  rw [probAlphaConn_def, probAlphaConn_def, probDirDeriv_eq_densDirDeriv_normalize,
    probDirDeriv_eq_densDirDeriv_normalize,
    densDirDeriv_const_smul_left r hb.smooth_normalize, fisherRaoMetric_smul_right]
  ext x v
  simp only [smoothForm_sub_apply, smoothForm_smul_apply, funSMulₗ_apply]
  ring

theorem probAlphaConn_zero_left [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (h0 : ∀ _, IsProbTangent o (0 : SmoothForm I M ℝ k))
    (μ : ProbabilityDensity o) :
    probAlphaConn o α (fun _ ↦ 0) b h0 μ = 0 := by
  have hzero : SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) (b μ) = 0 := by
    ext x v
    rw [funSMulₗ_apply, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, smoothForm_zero_apply]
  rw [probAlphaConn_def, probDirDeriv_zero_right, smoothTopFormRatio_zero, hzero,
    fisherRaoMetric_zero_left, zero_smul, sub_self, smul_zero, sub_zero]

end SmoothVecFieldClosure

end Papers.arxiv_2508_00371
