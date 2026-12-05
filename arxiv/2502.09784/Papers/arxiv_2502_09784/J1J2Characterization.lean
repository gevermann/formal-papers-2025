module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.MetricComplements
public import Papers.arxiv_2502_09784.ParamJordanCurves

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# `\textsf{J1}`/`\textsf{J2}` Characterizations and the Slit Logarithm (`arXiv:2502.09784v1`)

This module formalizes the `\textsf{J1}`/`\textsf{J2}` characterizations, compact-image and
endpoint-separation lemmas, the positive real half-axis $X_+$, the slit logarithm on
$\mathbb{C} \setminus X_+$, and exponential angle bounds from Section 3 of Douglas S. Bridges,
*On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean
axioms on canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

- **Characterizations of `\textsf{J1}` and `\textsf{J2}`**:
  `satisfiesJ1_iff_injOn_Ico`, `satisfiesJ1_iff_injOn_Ioc`,
  `injOn_Ico_iff_injOn_Ioc_of_eq_endpoints`, `satisfiesJ1_tfae`,
  `IsParamJordanCurve.isCompact_image_iff`,
  `IsParamJordanCurve.exists_pos_lt_add_or_sub_lt_of_norm_sub_lt`,
  `isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ico`,
  `isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ioc`,
  `forall_uniformContinuousOn_invFunOn_Ico_iff_Ioc`,
  `isParamJordanCurve_tfae_uniformContinuousOn_invFunOn`,
  `IsParamJordanCurve.isCompact_image_of_subset_Ico`,
  `IsParamJordanCurve.isCompact_image_of_subset_Ioc`.
- **Positive real half-axis, slit logarithm, and exponential bounds**:
  `posRealAxis`, `slitLogPosReal`, `exp_slitLogPosReal`, `hasDerivAt_slitLogPosReal`,
  `differentiableOn_slitLogPosReal`, `continuousOn_slitLogPosReal`, `slitLogPosReal_exp_mul_I`,
  `existsUnique_mem_Ioo_two_pi_exp_mul_I`,
  `exp_mul_I_image_Icc_compact_wellContained_and_unif_inv`,
  `exists_pos_abs_sub_lt_of_norm_exp_mul_I_sub_lt`, `exp_mul_I_ne_of_mem_Ico_or_Ioc`.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 3:
  - Proposition `\label{jun12p1}` (lines 559–604): `satisfiesJ1_iff_injOn_Ico`,
    `satisfiesJ1_iff_injOn_Ioc`, `injOn_Ico_iff_injOn_Ioc_of_eq_endpoints`, `satisfiesJ1_tfae`.
  - Proposition `\label{jan30p1}` (lines 628–658): `IsParamJordanCurve.isCompact_image_iff`.
  - Lemma `\label{dec23p2}` (lines 660–681):
    `IsParamJordanCurve.exists_pos_lt_add_or_sub_lt_of_norm_sub_lt`.
  - Proposition `\label{nov22p2}` (lines 683–757):
    `isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ico`,
    `isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ioc`,
    `forall_uniformContinuousOn_invFunOn_Ico_iff_Ioc`,
    `isParamJordanCurve_tfae_uniformContinuousOn_invFunOn`,
    `IsParamJordanCurve.isCompact_image_of_subset_Ico`,
    `IsParamJordanCurve.isCompact_image_of_subset_Ioc`.
  - Positive real axis, slit logarithm, and unique angle (lines 768–777): `posRealAxis`,
    `slitLogPosReal`, `exp_slitLogPosReal`, `differentiableOn_slitLogPosReal`,
    `existsUnique_mem_Ioo_two_pi_exp_mul_I`.
  - Lemma `\label{nov18l1}` (lines 779–816):
    `exp_mul_I_image_Icc_compact_wellContained_and_unif_inv`.
  - Corollary `\label{dec20c1}` (lines 818–856):
    `exists_pos_abs_sub_lt_of_norm_exp_mul_I_sub_lt`.
  - Corollary `\label{jul30c1}` (lines 865–882): `exp_mul_I_ne_of_mem_Ico_or_Ioc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Complex Filter Metric Set Topology

/-! ### 1. Characterizations of `\textsf{J1}` and `\textsf{J2}` -/

section J1J2Characterizations

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- On a proper interval $[a, b]$ ($a < b$) with $\gamma(a) = \gamma(b)$, condition `\textsf{J1}`
is equivalent to injectivity of $\gamma$ on $[a, b)$. -/
theorem satisfiesJ1_iff_injOn_Ico (hab : a < b) (heq : γ a = γ b) :
    SatisfiesJ1 γ a b ↔ InjOn γ (Ico a b) := by
  refine ⟨SatisfiesJ1.injOn_Ico, fun hinj ↦ ?_⟩
  rw [satisfiesJ1_def]
  intro t ht t' ht' hne hγeq
  rcases ht.2.lt_or_eq with htb | rfl
  · exact hne (hinj ⟨ht.1, htb⟩ ⟨ht'.1.le, ht'.2⟩ hγeq)
  · exact ht'.1.ne (hinj ⟨le_rfl, hab⟩ ⟨ht'.1.le, ht'.2⟩ (heq.trans hγeq))

/-- On a proper interval $[a, b]$ ($a < b$) with $\gamma(a) = \gamma(b)$, condition `\textsf{J1}`
is equivalent to injectivity of $\gamma$ on $(a, b]$. -/
theorem satisfiesJ1_iff_injOn_Ioc (hab : a < b) (heq : γ a = γ b) :
    SatisfiesJ1 γ a b ↔ InjOn γ (Ioc a b) := by
  refine ⟨SatisfiesJ1.injOn_Ioc, fun hinj ↦ ?_⟩
  rw [satisfiesJ1_def]
  intro t ht t' ht' hne hγeq
  rcases ht.1.eq_or_lt with rfl | hat
  · exact ht'.2.ne' (hinj ⟨hab, le_rfl⟩ ⟨ht'.1, ht'.2.le⟩ (heq.symm.trans hγeq))
  · exact hne (hinj ⟨hat, ht.2⟩ ⟨ht'.1, ht'.2.le⟩ hγeq)

/-- On a proper interval $[a, b]$ ($a < b$) with $\gamma(a) = \gamma(b)$, injectivity of $\gamma$
on $[a, b)$ is equivalent to injectivity of $\gamma$ on $(a, b]$. -/
theorem injOn_Ico_iff_injOn_Ioc_of_eq_endpoints (hab : a < b) (heq : γ a = γ b) :
    InjOn γ (Ico a b) ↔ InjOn γ (Ioc a b) :=
  (satisfiesJ1_iff_injOn_Ico hab heq).symm.trans (satisfiesJ1_iff_injOn_Ioc hab heq)

/-- On a proper interval $[a, b]$ ($a < b$) with $\gamma(a) = \gamma(b)$, condition `\textsf{J1}`,
injectivity on $[a, b)$, and injectivity on $(a, b]$ are mutually equivalent. -/
theorem satisfiesJ1_tfae (hab : a < b) (heq : γ a = γ b) :
    List.TFAE [SatisfiesJ1 γ a b, InjOn γ (Ico a b), InjOn γ (Ioc a b)] := by
  tfae_have 1 ↔ 2 := satisfiesJ1_iff_injOn_Ico hab heq
  tfae_have 1 ↔ 3 := satisfiesJ1_iff_injOn_Ioc hab heq
  tfae_finish

/-- For a parameterized Jordan curve $\gamma$ on $[a, b]$ and $K \subseteq (a, b)$, $\gamma(K)$ is
compact if and only if $K$ is compact. -/
theorem IsParamJordanCurve.isCompact_image_iff (hγ : IsParamJordanCurve γ a b) {K : Set ℝ}
    (hK : K ⊆ Ioo a b) : IsCompact (γ '' K) ↔ IsCompact K := by
  constructor
  · intro hγK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact isCompact_empty
    have hγa_notMem : γ a ∉ γ '' K := by
      rintro ⟨t, htK, hteq⟩
      exact (satisfiesJ1_iff.mp hγ.satisfiesJ1) a
        ⟨le_rfl, hγ.isClosedParamPath.isParamPath.lt.le⟩ t (hK htK) (hK htK).1.ne hteq.symm
    set m := Metric.infDist (γ a) (γ '' K)
    have hm_pos : 0 < m :=
      (hγK.isClosed.notMem_iff_infDist_pos (hKne.image γ)).mp hγa_notMem
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp hγ.isClosedParamPath.isParamPath.uniformContinuousOn m
        hm_pos
    have hKsub : K ⊆ Icc (a + δ) (b - δ) := by
      intro t htK
      have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self (hK htK)
      have ha_le : δ ≤ t - a := by
        by_contra! hlt
        have hda : dist t a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htIcc.1)]
          exact hlt
        have hm_lt : dist (γ t) (γ a) < m :=
          hδ t htIcc a (left_mem_Icc.mpr hγ.isClosedParamPath.isParamPath.lt.le) hda
        have hm_le : m ≤ dist (γ t) (γ a) := by
          rw [dist_comm]
          exact Metric.infDist_le_dist_of_mem (mem_image_of_mem γ htK)
        linarith
      have hb_le : δ ≤ b - t := by
        by_contra! hlt
        have hdb : dist t b < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htIcc.2)]
          exact hlt
        have hm_lt : dist (γ t) (γ b) < m :=
          hδ t htIcc b (right_mem_Icc.mpr hγ.isClosedParamPath.isParamPath.lt.le) hdb
        have hm_le : m ≤ dist (γ t) (γ b) := by
          rw [← hγ.isClosedParamPath.eq_endpoints, dist_comm]
          exact Metric.infDist_le_dist_of_mem (mem_image_of_mem γ htK)
        linarith
      exact ⟨by linarith, by linarith⟩
    have hIcc_sub : Icc (a + δ) (b - δ) ⊆ Ioo a b :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hinv_uc : UniformContinuousOn (Function.invFunOn γ (Ioo a b)) (γ '' K) :=
      ((satisfiesJ2_iff.mp hγ.satisfiesJ2) (Icc (a + δ) (b - δ)) hIcc_sub isCompact_Icc).mono
        (image_mono hKsub)
    have hK_eq : Function.invFunOn γ (Ioo a b) '' (γ '' K) = K := by
      ext t
      simp only [mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨s, hsK, hst⟩ ↦ by
          rw [hγ.satisfiesJ1.invFunOn_Ioo_apply (hK hsK)] at hst
          exact hst ▸ hsK,
        fun htK ↦ ⟨t, htK, hγ.satisfiesJ1.invFunOn_Ioo_apply (hK htK)⟩⟩
    exact hK_eq ▸ hγK.image_of_continuousOn hinv_uc.continuousOn
  · intro hKcomp
    exact hKcomp.image_of_continuousOn
      (hγ.isClosedParamPath.isParamPath.continuousOn.mono (hK.trans Ioo_subset_Icc_self))

/-- For a parameterized Jordan curve $\gamma$ on $[a, b]$ and every $\varepsilon > 0$, there
exists $\delta > 0$ such that any $t \in [a, b]$ with $\lVert \gamma(t) - \gamma(a) \rVert <
\delta$ lies in $[a, a + \varepsilon)$ or $(b - \varepsilon, b]$. -/
theorem IsParamJordanCurve.exists_pos_lt_add_or_sub_lt_of_norm_sub_lt
    (hγ : IsParamJordanCurve γ a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ‖γ t - γ a‖ < δ →
      (a ≤ t ∧ t < a + ε) ∨ (b - ε < t ∧ t ≤ b) := by
  have hab : a < b := hγ.isClosedParamPath.isParamPath.lt
  set r := min (ε / 2) ((b - a) / 4)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by linarith)
  have hr_lt_eps : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_le : a + r ≤ b - r := by linarith [min_le_right (ε / 2) ((b - a) / 4)]
  let K : Set ℝ := Icc (a + r) (b - r)
  have hK_sub : K ⊆ Ioo a b := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK_ne : K.Nonempty := nonempty_Icc.mpr hr_le
  have hγK_comp : IsCompact (γ '' K) := (hγ.isCompact_image_iff hK_sub).mpr isCompact_Icc
  have hγa_notMem : γ a ∉ γ '' K := by
    rintro ⟨t, htK, hteq⟩
    exact (satisfiesJ1_iff.mp hγ.satisfiesJ1) a (left_mem_Icc.mpr hab.le) t (hK_sub htK)
      (hK_sub htK).1.ne hteq.symm
  set δ := Metric.infDist (γ a) (γ '' K)
  have hδ_pos : 0 < δ :=
    (hγK_comp.isClosed.notMem_iff_infDist_pos (hK_ne.image γ)).mp hγa_notMem
  refine ⟨δ, hδ_pos, fun t ht hnorm ↦ ?_⟩
  have ht_notMem : t ∉ K := by
    intro htK
    have hle : δ ≤ ‖γ t - γ a‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem (mem_image_of_mem γ htK)
    linarith
  simp only [K, mem_Icc, not_and_or, not_le] at ht_notMem
  rcases ht_notMem with hlt | hgt
  · exact Or.inl ⟨ht.1, by linarith⟩
  · exact Or.inr ⟨by linarith, ht.2⟩

/-- For a closed parameterized path $\gamma$ on $[a, b]$ satisfying `\textsf{J1}`, $\gamma$ is a
parameterized Jordan curve if and only if $\gamma^{-1}|_{[a, b)}$ is uniformly continuous on
$\gamma([a, c])$ for every $c \in (a, b)$. -/
theorem isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ico
    (hcl : IsClosedParamPath γ a b) (hJ1 : SatisfiesJ1 γ a b) :
    IsParamJordanCurve γ a b ↔
      ∀ c ∈ Ioo a b, UniformContinuousOn (Function.invFunOn γ (Ico a b)) (γ '' Icc a c) := by
  constructor
  · intro hγ c hc
    exact uniformContinuousOn_invFunOn_of_isCompact
      (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hc.2⟩) isCompact_Icc
      (hγ.isClosedParamPath.isParamPath.continuousOn.mono (Icc_subset_Icc_right hc.2.le))
      hγ.injOn_Ico
  · intro huc
    refine isParamJordanCurve_iff.mpr ⟨hcl, hJ1, ?_⟩
    rw [satisfiesJ2_def]
    intro K hKsub hKcomp
    obtain ⟨r, hr_pos, hr⟩ :=
      exists_pos_subset_Icc_sub_of_isCompact_subset_Ico hKcomp (hKsub.trans Ioo_subset_Ico_self)
    set c := max ((a + b) / 2) (b - r)
    have hc : c ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith [hcl.isParamPath.lt]) (le_max_left _ _),
        max_lt (by linarith [hcl.isParamPath.lt]) (by linarith)⟩
    have hKc : K ⊆ Icc a c := hr.trans (Icc_subset_Icc_right (le_max_right _ _))
    have hinv_Ico : UniformContinuousOn (Function.invFunOn γ (Ico a b)) (γ '' K) :=
      (huc c hc).mono (image_mono hKc)
    refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hinv_Ico ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    rw [hJ1.eqOn_invFunOn_Ioo_Ico (image_mono hKsub hx),
      hJ1.eqOn_invFunOn_Ioo_Ico (image_mono hKsub hy)]
    exact hδ' x hx y hy hxy

/-- For a closed parameterized path $\gamma$ on $[a, b]$ satisfying `\textsf{J1}`, $\gamma$ is a
parameterized Jordan curve if and only if $\gamma^{-1}|_{(a, b]}$ is uniformly continuous on
$\gamma([c, b])$ for every $c \in (a, b)$. -/
theorem isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ioc
    (hcl : IsClosedParamPath γ a b) (hJ1 : SatisfiesJ1 γ a b) :
    IsParamJordanCurve γ a b ↔
      ∀ c ∈ Ioo a b, UniformContinuousOn (Function.invFunOn γ (Ioc a b)) (γ '' Icc c b) := by
  constructor
  · intro hγ c hc
    exact uniformContinuousOn_invFunOn_of_isCompact
      (fun _ ht ↦ ⟨hc.1.trans_le ht.1, ht.2⟩) isCompact_Icc
      (hγ.isClosedParamPath.isParamPath.continuousOn.mono (Icc_subset_Icc_left hc.1.le))
      hγ.satisfiesJ1.injOn_Ioc
  · intro huc
    refine isParamJordanCurve_iff.mpr ⟨hcl, hJ1, ?_⟩
    rw [satisfiesJ2_def]
    intro K hKsub hKcomp
    obtain ⟨r, hr_pos, hr⟩ :=
      exists_pos_subset_Icc_add_of_isCompact_subset_Ioc hKcomp (hKsub.trans Ioo_subset_Ioc_self)
    set c := min ((a + b) / 2) (a + r)
    have hc : c ∈ Ioo a b :=
      ⟨lt_min (by linarith [hcl.isParamPath.lt]) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hcl.isParamPath.lt])⟩
    have hKc : K ⊆ Icc c b := hr.trans (Icc_subset_Icc_left (min_le_right _ _))
    have hinv_Ioc : UniformContinuousOn (Function.invFunOn γ (Ioc a b)) (γ '' K) :=
      (huc c hc).mono (image_mono hKc)
    refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hinv_Ioc ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    rw [hJ1.eqOn_invFunOn_Ioo_Ioc (image_mono hKsub hx),
      hJ1.eqOn_invFunOn_Ioo_Ioc (image_mono hKsub hy)]
    exact hδ' x hx y hy hxy

/-- For a closed parameterized path $\gamma$ on $[a, b]$ satisfying `\textsf{J1}`, uniform
continuity of $\gamma^{-1}|_{[a, b)}$ on every $\gamma([a, c])$ ($c \in (a, b)$) is equivalent to
uniform continuity of $\gamma^{-1}|_{(a, b]}$ on every $\gamma([c, b])$ ($c \in (a, b)$). -/
theorem forall_uniformContinuousOn_invFunOn_Ico_iff_Ioc
    (hcl : IsClosedParamPath γ a b) (hJ1 : SatisfiesJ1 γ a b) :
    (∀ c ∈ Ioo a b, UniformContinuousOn (Function.invFunOn γ (Ico a b)) (γ '' Icc a c)) ↔
      (∀ c ∈ Ioo a b, UniformContinuousOn (Function.invFunOn γ (Ioc a b)) (γ '' Icc c b)) :=
  (isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ico hcl hJ1).symm.trans
    (isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ioc hcl hJ1)

/-- For a closed parameterized path $\gamma$ on $[a, b]$ satisfying `\textsf{J1}`, being a
parameterized Jordan curve, having uniformly continuous inverse on every $\gamma([a, c])$, and
having uniformly continuous inverse on every $\gamma([c, b])$ ($c \in (a, b)$) are equivalent. -/
theorem isParamJordanCurve_tfae_uniformContinuousOn_invFunOn
    (hcl : IsClosedParamPath γ a b) (hJ1 : SatisfiesJ1 γ a b) :
    List.TFAE [
      IsParamJordanCurve γ a b,
      ∀ c ∈ Ioo a b, UniformContinuousOn (Function.invFunOn γ (Ico a b)) (γ '' Icc a c),
      ∀ c ∈ Ioo a b, UniformContinuousOn (Function.invFunOn γ (Ioc a b)) (γ '' Icc c b)
    ] := by
  tfae_have 1 ↔ 2 := isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ico hcl hJ1
  tfae_have 1 ↔ 3 := isParamJordanCurve_iff_forall_uniformContinuousOn_invFunOn_Ioc hcl hJ1
  tfae_finish

/-- If $\gamma$ is a parameterized Jordan curve on $[a, b]$ and $K \subseteq [a, b)$ is compact,
then $\gamma(K)$ is compact. -/
theorem IsParamJordanCurve.isCompact_image_of_subset_Ico (hγ : IsParamJordanCurve γ a b)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico a b) : IsCompact (γ '' K) :=
  hK.image_of_continuousOn
    (hγ.isClosedParamPath.isParamPath.continuousOn.mono (hsub.trans Ico_subset_Icc_self))

/-- If $\gamma$ is a parameterized Jordan curve on $[a, b]$ and $K \subseteq (a, b]$ is compact,
then $\gamma(K)$ is compact. -/
theorem IsParamJordanCurve.isCompact_image_of_subset_Ioc (hγ : IsParamJordanCurve γ a b)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioc a b) : IsCompact (γ '' K) :=
  hK.image_of_continuousOn
    (hγ.isClosedParamPath.isParamPath.continuousOn.mono (hsub.trans Ioc_subset_Icc_self))

end J1J2Characterizations

/-! ### 2. Positive real half-axis, slit logarithm, and exponential angle bounds -/

section SlitLogAndExp

/-- The closed positive real half-axis $X_+ = \{z \in \mathbb{C} : \mathrm{Re}(z) \ge 0,\;
\mathrm{Im}(z) = 0\}$. -/
def posRealAxis : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.im = 0}

/-- Definitional unfolding of `posRealAxis`. -/
theorem posRealAxis_def : posRealAxis = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by rfl

/-- Membership characterization of `posRealAxis`. -/
@[simp, grind =]
theorem mem_posRealAxis_iff {z : ℂ} : z ∈ posRealAxis ↔ 0 ≤ z.re ∧ z.im = 0 := Iff.rfl

/-- Membership in $\mathbb{C} \setminus X_+$ is equivalent to $-z \in \mathrm{slitPlane}$. -/
theorem mem_compl_posRealAxis_iff_neg_mem_slitPlane {z : ℂ} :
    z ∈ posRealAxisᶜ ↔ -z ∈ slitPlane := by
  rw [mem_compl_iff, mem_posRealAxis_iff, mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero]
  constructor
  · intro h
    by_cases him : z.im = 0
    · exact Or.inl (lt_of_not_ge fun hre ↦ h ⟨hre, him⟩)
    · exact Or.inr him
  · rintro (hre | him) ⟨hge, h0⟩
    · linarith
    · exact him h0

/-- The positive real half-axis $X_+$ is closed in $\mathbb{C}$. -/
theorem isClosed_posRealAxis : IsClosed posRealAxis :=
  (isClosed_le continuous_const continuous_re).inter
    (isClosed_eq continuous_im continuous_const)

/-- The slit plane $\mathbb{C} \setminus X_+$ is open in $\mathbb{C}$. -/
theorem isOpen_compl_posRealAxis : IsOpen posRealAxisᶜ :=
  isClosed_posRealAxis.isOpen_compl

/-- The branch $\lambda(z) = \log(-z) + i\pi$ of the complex logarithm on
$\mathbb{C} \setminus X_+$ normalized by $\lambda(-1) = i\pi$. -/
def slitLogPosReal (z : ℂ) : ℂ :=
  log (-z) + I * Real.pi

/-- Definitional unfolding of `slitLogPosReal`. -/
theorem slitLogPosReal_def (z : ℂ) : slitLogPosReal z = log (-z) + I * Real.pi := by rfl

/-- Normalization `slitLogPosReal (-1) = I * Real.pi`. -/
@[simp]
theorem slitLogPosReal_neg_one : slitLogPosReal (-1) = I * Real.pi := by
  rw [slitLogPosReal_def]
  simp

/-- On $\mathbb{C} \setminus X_+$, $\exp(\lambda(z)) = z$. -/
theorem exp_slitLogPosReal {z : ℂ} (hz : z ∈ posRealAxisᶜ) :
    exp (slitLogPosReal z) = z := by
  have hneg : -z ≠ 0 := slitPlane_ne_zero (mem_compl_posRealAxis_iff_neg_mem_slitPlane.mp hz)
  rw [slitLogPosReal_def, exp_add, exp_log hneg, mul_comm I (Real.pi : ℂ), exp_pi_mul_I]
  ring

/-- Complex derivative `HasDerivAt slitLogPosReal z⁻¹ z` at every
$z \in \mathbb{C} \setminus X_+$. -/
theorem hasDerivAt_slitLogPosReal {z : ℂ} (hz : z ∈ posRealAxisᶜ) :
    HasDerivAt slitLogPosReal z⁻¹ z := by
  have hlog : HasDerivAt log (-z)⁻¹ (-z) :=
    hasDerivAt_log (mem_compl_posRealAxis_iff_neg_mem_slitPlane.mp hz)
  have hneg : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).neg
  have hcomp := (hlog.comp z hneg).add_const (I * Real.pi)
  refine hcomp.congr_deriv ?_
  rw [inv_neg, neg_mul, mul_neg, mul_one, neg_neg]

/-- `slitLogPosReal` is complex-differentiable on $\mathbb{C} \setminus X_+$. -/
theorem differentiableOn_slitLogPosReal : DifferentiableOn ℂ slitLogPosReal posRealAxisᶜ :=
  fun _ hz ↦ (hasDerivAt_slitLogPosReal hz).differentiableAt.differentiableWithinAt

/-- `slitLogPosReal` is continuous on $\mathbb{C} \setminus X_+$. -/
theorem continuousOn_slitLogPosReal : ContinuousOn slitLogPosReal posRealAxisᶜ :=
  differentiableOn_slitLogPosReal.continuousOn

/-- For $\theta \in (0, 2\pi)$, $\lambda(\exp(i\theta)) = i\theta$. -/
theorem slitLogPosReal_exp_mul_I {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    slitLogPosReal (exp (θ * I)) = θ * I := by
  have hneg : -exp ((θ : ℂ) * I) = exp (((θ - Real.pi : ℝ) : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]
  rw [slitLogPosReal_def, hneg, log_exp]
  · push_cast
    ring
  · simpa using (by linarith [hθ.1] : -Real.pi < θ - Real.pi)
  · simpa using (by linarith [hθ.2] : θ - Real.pi ≤ Real.pi)

/-- For $\theta \in (0, 2\pi)$, $\mathrm{Re}(-i \lambda(\exp(i\theta))) = \theta$. -/
theorem re_neg_I_mul_slitLogPosReal_exp_mul_I {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    (-I * slitLogPosReal (exp (θ * I))).re = θ := by
  rw [slitLogPosReal_exp_mul_I hθ, show -I * ((θ : ℂ) * I) = (θ : ℂ) by
    calc
      -I * ((θ : ℂ) * I) = (θ : ℂ) * (-(I * I)) := by ring
      _ = (θ : ℂ) := by rw [I_mul_I, neg_neg, mul_one], ofReal_re]

/-- Every point $z$ on the unit circle with $z \ne 1$ lies in $\mathbb{C} \setminus X_+$. -/
theorem mem_compl_posRealAxis_of_mem_sphere_ne_one {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hz1 : z ≠ 1) : z ∈ posRealAxisᶜ := by
  rintro ⟨hre, him⟩
  have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  have hzre : z.re = 1 := by
    have habs : |z.re| = 1 := by
      have hsq : z.re ^ 2 = 1 := by
        have hns := normSq_eq_norm_sq z
        rw [normSq_apply, him, mul_zero, add_zero, hnorm, one_pow, ← sq] at hns
        exact hns
      rwa [← sq_abs, sq_eq_one_iff, or_iff_left (by linarith [abs_nonneg z.re])] at hsq
    rwa [abs_of_nonneg hre] at habs
  exact hz1 (Complex.ext hzre him)

private theorem slitLogPosReal_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    slitLogPosReal z = (((-z).arg + Real.pi : ℝ) : ℂ) * I := by
  have hnorm : ‖-z‖ = 1 := by
    rw [norm_neg]
    simpa [Metric.mem_sphere] using hz
  rw [slitLogPosReal_def, log, hnorm, Real.log_one, ofReal_zero, zero_add]
  push_cast
  ring

private theorem neg_I_mul_ofReal_mul_I (r : ℝ) : -I * ((r : ℂ) * I) = (r : ℂ) := by
  calc
    -I * ((r : ℂ) * I) = (r : ℂ) * (-(I * I)) := by ring
    _ = (r : ℂ) := by rw [I_mul_I, neg_neg, mul_one]

/-- For $z$ on the unit circle with $z \ne 1$, $\mathrm{Re}(-i \lambda(z)) \in (0, 2\pi)$. -/
theorem re_neg_I_mul_slitLogPosReal_mem_Ioo {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hz1 : z ≠ 1) : (-I * slitLogPosReal z).re ∈ Ioo 0 (2 * Real.pi) := by
  have hneg_slit : -z ∈ slitPlane :=
    mem_compl_posRealAxis_iff_neg_mem_slitPlane.mp
      (mem_compl_posRealAxis_of_mem_sphere_ne_one hz hz1)
  rw [slitLogPosReal_of_mem_sphere hz, neg_I_mul_ofReal_mul_I, ofReal_re]
  have hlt_pi : (-z).arg < Real.pi :=
    (arg_le_pi (-z)).lt_of_ne (slitPlane_arg_ne_pi hneg_slit)
  exact ⟨by linarith [neg_pi_lt_arg (-z)], by linarith⟩

/-- For $z$ on the unit circle with $z \ne 1$,
$\exp(i \cdot \mathrm{Re}(-i \lambda(z))) = z$. -/
theorem exp_mul_I_re_neg_I_mul_slitLogPosReal {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hz1 : z ≠ 1) : exp (((-I * slitLogPosReal z).re : ℂ) * I) = z := by
  have hcompl : z ∈ posRealAxisᶜ := mem_compl_posRealAxis_of_mem_sphere_ne_one hz hz1
  have heq : ((-I * slitLogPosReal z).re : ℂ) * I = slitLogPosReal z := by
    rw [slitLogPosReal_of_mem_sphere hz, neg_I_mul_ofReal_mul_I, ofReal_re]
  rw [heq]
  exact exp_slitLogPosReal hcompl

/-- Every point $z$ on the unit circle with $z \ne 1$ has a unique angle $\theta \in (0, 2\pi)$
satisfying $\exp(i\theta) = z$, given by $\theta = \mathrm{Re}(-i\lambda(z))$. -/
theorem existsUnique_mem_Ioo_two_pi_exp_mul_I {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hz1 : z ≠ 1) : ∃! θ : ℝ, θ ∈ Ioo 0 (2 * Real.pi) ∧ exp (θ * I) = z := by
  refine ⟨(-I * slitLogPosReal z).re,
    ⟨re_neg_I_mul_slitLogPosReal_mem_Ioo hz hz1, exp_mul_I_re_neg_I_mul_slitLogPosReal hz hz1⟩,
    ?_⟩
  rintro θ ⟨hθ, rfl⟩
  exact (re_neg_I_mul_slitLogPosReal_exp_mul_I hθ).symm

/-- For $0 < \phi < \pi$ and $K = \{\exp(i\theta) : \phi \le \theta \le 2\pi - \phi\}$:
(i) $K$ is compact and well-contained in $\mathbb{C} \setminus X_+$;
(ii) the angle map on $K$ is uniformly continuous (for every $\varepsilon > 0$ there is
$\delta > 0$ such that $\theta, \theta' \in [\phi, 2\pi - \phi]$ and
$\lVert \exp(i\theta) - \exp(i\theta') \rVert < \delta$ imply $\lvert \theta - \theta' \rvert <
\varepsilon$). -/
theorem exp_mul_I_image_Icc_compact_wellContained_and_unif_inv {φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    (IsCompact ((fun θ : ℝ ↦ exp (θ * I)) '' Icc φ (2 * Real.pi - φ)) ∧
      WellContained ((fun θ : ℝ ↦ exp (θ * I)) '' Icc φ (2 * Real.pi - φ))
        posRealAxisᶜ) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Icc φ (2 * Real.pi - φ), ∀ θ' ∈ Icc φ (2 * Real.pi - φ),
        ‖exp (θ * I) - exp (θ' * I)‖ < δ → |θ - θ'| < ε := by
  let K : Set ℂ := (fun θ : ℝ ↦ exp (θ * I)) '' Icc φ (2 * Real.pi - φ)
  have hcont_exp : Continuous (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) := by fun_prop
  have hK_comp : IsCompact K := isCompact_Icc.image hcont_exp
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hdist_ge : ∀ θ ∈ Icc φ (2 * Real.pi - φ), ∀ w ∈ posRealAxis,
      Real.sin φ ≤ ‖exp ((θ : ℂ) * I) - w‖ := by
    intro θ hθ w hw
    have hexp_re : (exp ((θ : ℂ) * I) - w).re = Real.cos θ - w.re := by
      simp [exp_ofReal_mul_I_re]
    have hexp_im : (exp ((θ : ℂ) * I) - w).im = Real.sin θ := by
      simp [exp_ofReal_mul_I_im, hw.2]
    rcases le_or_gt θ (Real.pi / 2) with h1 | h1
    · have hsin_le : Real.sin φ ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 hθ.1
      calc
        Real.sin φ ≤ Real.sin θ := hsin_le
        _ ≤ |Real.sin θ| := le_abs_self _
        _ = |(exp ((θ : ℂ) * I) - w).im| := by rw [hexp_im]
        _ ≤ ‖exp ((θ : ℂ) * I) - w‖ := abs_im_le_norm _
    · rcases le_or_gt θ (3 * Real.pi / 2) with h2 | h2
      · have hcos_nonpos : Real.cos θ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le h1.le
            (by linarith : θ ≤ Real.pi + Real.pi / 2)
        have hns_ge : 1 ≤ normSq (exp ((θ : ℂ) * I) - w) := by
          rw [normSq_apply, hexp_re, hexp_im]
          have hre_sq : Real.cos θ ^ 2 ≤ (Real.cos θ - w.re) ^ 2 := by
            nlinarith [hw.1]
          nlinarith [Real.sin_sq_add_cos_sq θ]
        have hnorm_ge : 1 ≤ ‖exp ((θ : ℂ) * I) - w‖ := by
          rw [norm_def]
          simpa using Real.sqrt_le_sqrt hns_ge
        exact (Real.sin_le_one φ).trans hnorm_ge
      · have hsin_neg : Real.sin θ ≤ -Real.sin φ := by
          have hsub : Real.sin (2 * Real.pi - θ) = -Real.sin θ := by
            rw [Real.sin_two_pi_sub]
          have hle : Real.sin φ ≤ Real.sin (2 * Real.pi - θ) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
              (by linarith [hθ.2])
          linarith
        calc
          Real.sin φ ≤ -Real.sin θ := by linarith
          _ ≤ |Real.sin θ| := neg_le_abs _
          _ = |(exp ((θ : ℂ) * I) - w).im| := by rw [hexp_im]
          _ ≤ ‖exp ((θ : ℂ) * I) - w‖ := abs_im_le_norm _
  have hK_wc : WellContained K posRealAxisᶜ := by
    rw [wellContained_iff]
    refine ⟨Real.sin φ / 2, half_pos hsin_pos, ?_⟩
    rw [hK_comp.cthickening_eq_biUnion_closedBall (half_pos hsin_pos).le]
    rintro z hz
    rcases mem_iUnion₂.mp hz with ⟨_, ⟨θ, hθ, rfl⟩, hball⟩
    intro hz_pos
    have h1 : Real.sin φ ≤ ‖exp ((θ : ℂ) * I) - z‖ := hdist_ge θ hθ z hz_pos
    have h2 : ‖exp ((θ : ℂ) * I) - z‖ ≤ Real.sin φ / 2 := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hball
      exact hball
    linarith
  refine ⟨⟨hK_comp, hK_wc⟩, fun ε hε ↦ ?_⟩
  have hK_sub : K ⊆ posRealAxisᶜ := hK_wc.subset
  have huc_ang : UniformContinuousOn (fun z : ℂ ↦ (-I * slitLogPosReal z).re) K :=
    hK_comp.uniformContinuousOn_of_continuous
      (continuous_re.comp_continuousOn
        (continuousOn_const.mul (continuousOn_slitLogPosReal.mono hK_sub)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc_ang ε hε
  refine ⟨δ, hδ_pos, fun θ hθ θ' hθ' hnorm ↦ ?_⟩
  have hθ_Ioo : θ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hθ'_Ioo : θ' ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
  have h := hδ (exp ((θ : ℂ) * I)) (mem_image_of_mem _ hθ)
    (exp ((θ' : ℂ) * I)) (mem_image_of_mem _ hθ') (by rwa [dist_eq_norm])
  rwa [Real.dist_eq, re_neg_I_mul_slitLogPosReal_exp_mul_I hθ_Ioo,
    re_neg_I_mul_slitLogPosReal_exp_mul_I hθ'_Ioo] at h

/-- If $0 < \theta < 2\pi$, then for every $\varepsilon > 0$ there exists $\delta > 0$ such that
whenever $t, t' \in [0, 2\pi - \theta]$ or $t, t' \in [\theta, 2\pi]$ satisfy
$\lVert \exp(it) - \exp(it') \rVert < \delta$, we have $\lvert t - t' \rvert < \varepsilon$. -/
theorem exists_pos_abs_sub_lt_of_norm_exp_mul_I_sub_lt {θ : ℝ}
    (hθ0 : 0 < θ) (hθ2π : θ < 2 * Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t t' : ℝ,
      ((t ∈ Icc 0 (2 * Real.pi - θ) ∧ t' ∈ Icc 0 (2 * Real.pi - θ)) ∨
        (t ∈ Icc θ (2 * Real.pi) ∧ t' ∈ Icc θ (2 * Real.pi))) →
      ‖exp (t * I) - exp (t' * I)‖ < δ → |t - t'| < ε := by
  obtain ⟨-, hmod⟩ := exp_mul_I_image_Icc_compact_wellContained_and_unif_inv
    (φ := θ / 2) (half_pos hθ0) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hmod ε hε
  refine ⟨δ, hδ_pos, fun t t' hcases hnorm ↦ ?_⟩
  rcases hcases with ⟨ht, ht'⟩ | ⟨ht, ht'⟩
  · have hshift : ‖exp (((t + θ / 2 : ℝ) : ℂ) * I) - exp (((t' + θ / 2 : ℝ) : ℂ) * I)‖ =
        ‖exp ((t : ℂ) * I) - exp ((t' : ℂ) * I)‖ := by
      have h1 : exp (((t + θ / 2 : ℝ) : ℂ) * I) - exp (((t' + θ / 2 : ℝ) : ℂ) * I) =
          exp (((θ / 2 : ℝ) : ℂ) * I) * (exp ((t : ℂ) * I) - exp ((t' : ℂ) * I)) := by
        rw [ofReal_add, ofReal_add, add_mul, add_mul, exp_add, exp_add]
        ring
      rw [h1, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    have hlt := hδ (t + θ / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (t' + θ / 2) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ (hshift.trans_lt hnorm)
    rwa [add_sub_add_right_eq_sub] at hlt
  · have hshift : ‖exp (((t - θ / 2 : ℝ) : ℂ) * I) - exp (((t' - θ / 2 : ℝ) : ℂ) * I)‖ =
        ‖exp ((t : ℂ) * I) - exp ((t' : ℂ) * I)‖ := by
      have h1 : exp (((t - θ / 2 : ℝ) : ℂ) * I) - exp (((t' - θ / 2 : ℝ) : ℂ) * I) =
          exp (((-(θ / 2) : ℝ) : ℂ) * I) * (exp ((t : ℂ) * I) - exp ((t' : ℂ) * I)) := by
        rw [ofReal_sub, ofReal_sub, ofReal_neg, sub_mul, sub_mul, neg_mul, exp_sub, exp_sub,
          exp_neg]
        ring
      rw [h1, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    have hlt := hδ (t - θ / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (t' - θ / 2) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ (hshift.trans_lt hnorm)
    rwa [sub_sub_sub_cancel_right] at hlt

/-- If $t, t' \in [0, 2\pi)$ or $t, t' \in (0, 2\pi]$ with $t \ne t'$, then
$\exp(it) \ne \exp(it')$. -/
theorem exp_mul_I_ne_of_mem_Ico_or_Ioc {t t' : ℝ}
    (h : (t ∈ Ico 0 (2 * Real.pi) ∧ t' ∈ Ico 0 (2 * Real.pi)) ∨
      (t ∈ Ioc 0 (2 * Real.pi) ∧ t' ∈ Ioc 0 (2 * Real.pi)))
    (hne : t ≠ t') : exp (t * I) ≠ exp (t' * I) := by
  have habs_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  intro heq
  rcases h with ⟨ht, ht'⟩ | ⟨ht, ht'⟩
  · set θ := 2 * Real.pi - max t t'
    have hmax_pos : 0 < max t t' := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_of_le_of_lt ht.1 (lt_of_lt_of_le hlt (le_max_right t t'))
      · exact lt_of_le_of_lt ht'.1 (lt_of_lt_of_le hgt (le_max_left t t'))
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_abs_sub_lt_of_norm_exp_mul_I_sub_lt (θ := θ)
      (by linarith [max_lt ht.2 ht'.2]) (by linarith) (half_pos habs_pos)
    have hlt := hδ t t'
      (Or.inl ⟨⟨ht.1, by dsimp only [θ]; linarith [le_max_left t t']⟩,
        ⟨ht'.1, by dsimp only [θ]; linarith [le_max_right t t']⟩⟩)
      (by simpa [heq] using hδ_pos)
    linarith
  · set θ := min t t'
    have hmin_lt : min t t' < 2 * Real.pi := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_of_le_of_lt (min_le_left t t') (lt_of_lt_of_le hlt ht'.2)
      · exact lt_of_le_of_lt (min_le_right t t') (lt_of_lt_of_le hgt ht.2)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_abs_sub_lt_of_norm_exp_mul_I_sub_lt (θ := θ)
      (lt_min ht.1 ht'.1) hmin_lt (half_pos habs_pos)
    have hlt := hδ t t'
      (Or.inr ⟨⟨min_le_left t t', ht.2⟩, ⟨min_le_right t t', ht'.2⟩⟩)
      (by simpa [heq] using hδ_pos)
    linarith

end SlitLogAndExp

end Papers.arxiv_2502_09784

end

end
