module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Defs
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# The Mean When It Exists: Medial Functions, Full Means, and Envelopes

This module formalizes Section 3 ("The mean when it exists") of Sz. Gy. Révész and I. Z. Ruzsa,
*Densitometria I. Discrete groups* (`arXiv:2511.18064v1`, `banach-ruzsa-v4.tex` lines 287–394):

* **Medial functions** (`IsMedial`, `medialSubmodule`, `inducedMean`): functions where an upper
  mean `Mbar` and its conjugate lower mean `Munder` coincide.
* **Theorem 3.1**: medial functions form a linear subspace `L`, the mean is a
  linear functional on `L`, and satisfies (a) norming, (b) monotonicity, (c) closedness, and
  (d) vanishing on all difference functions `f(x + t) - f(x)`.
* **Definitions 3.2 & 3.3** (`IsMeanOn`, `IsFullMean`): a mean on a subspace `L` and a full mean
  on `ℓ^∞(G, ℝ)`.
* **Theorem 3.4** (`\label{full}`, `IsUpperMean.exists_fullMean_extension`): Hahn–Banach existence
  of a full mean `M₁` satisfying `Munder f ≤ M₁ f ≤ Mbar f` for all `f : ℓ^∞(G, ℝ)`.
* **Theorem 3.5** (`\label{meancriteria}`, `isMeanOn_iff`): a linear functional `M` on a subspace
  `L` is a mean if and only if `(L, M)` satisfies properties (a)–(d) of Theorem 3.1.
* **Definition 3.6 & Theorem 3.7** (`upperEnvelope`, `lowerEnvelope`, `isUpperMean_upperEnvelope`,
  `isLowerMean_lowerEnvelope`, `isMedial_upperEnvelope_iff`, `le_upperEnvelope_of_induces`): the
  upper and lower envelopes `M^e` and `M_e` of a mean `M` on `L` are upper and lower means
  inducing `M`, and are the largest upper mean and smallest lower mean inducing `M`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Medial functions and Theorem 3.1 -/

/-- A bounded function `f : ℓ^∞(G, ℝ)` is *medial* with respect to `Mbar` if `Mbar f` equals its
conjugate lower mean `conjugateMean Mbar f` (`banach-ruzsa-v4.tex` lines 290–291). -/
def IsMedial (Mbar : ℓ^∞(G, ℝ) → ℝ) (f : ℓ^∞(G, ℝ)) : Prop :=
  Mbar f = conjugateMean Mbar f

omit [AddCommGroup G] in
theorem isMedial_def (Mbar : ℓ^∞(G, ℝ) → ℝ) (f : ℓ^∞(G, ℝ)) :
    IsMedial Mbar f = (Mbar f = conjugateMean Mbar f) := by
  rfl

omit [AddCommGroup G] in
@[simp]
theorem isMedial_iff {Mbar : ℓ^∞(G, ℝ) → ℝ} {f : ℓ^∞(G, ℝ)} :
    IsMedial Mbar f ↔ Mbar f = conjugateMean Mbar f := Iff.rfl

omit [AddCommGroup G] in
theorem isMedial_iff_add_neg_eq_zero {Mbar : ℓ^∞(G, ℝ) → ℝ} {f : ℓ^∞(G, ℝ)} :
    IsMedial Mbar f ↔ Mbar f + Mbar (-f) = 0 := by
  simp only [isMedial_iff, conjugateMean_apply]
  constructor <;> intro h <;> linarith

omit [AddCommGroup G] in
theorem IsMedial.neg {Mbar : ℓ^∞(G, ℝ) → ℝ} {f : ℓ^∞(G, ℝ)} (hf : IsMedial Mbar f) :
    IsMedial Mbar (-f) := by
  rw [isMedial_iff_add_neg_eq_zero] at hf ⊢
  rw [neg_neg, add_comm]
  exact hf

omit [AddCommGroup G] in
theorem IsMedial.map_neg {Mbar : ℓ^∞(G, ℝ) → ℝ} {f : ℓ^∞(G, ℝ)} (hf : IsMedial Mbar f) :
    Mbar (-f) = -Mbar f := by
  rw [isMedial_iff_add_neg_eq_zero] at hf
  linarith

namespace IsUpperMean

variable {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)

include hM

theorem isMedial_zero : IsMedial Mbar 0 := by
  rw [isMedial_iff_add_neg_eq_zero, neg_zero, hM.map_zero, add_zero]

theorem isMedial_const (c : ℝ) : IsMedial Mbar (const G c) := by
  rw [isMedial_iff_add_neg_eq_zero, ← const_neg, hM.norming c, hM.norming (-c), add_neg_cancel]

theorem isMedial_smul {f : ℓ^∞(G, ℝ)} (hf : IsMedial Mbar f) (c : ℝ) :
    IsMedial Mbar (c • f) := by
  rcases le_total 0 c with hc | hc
  · rw [isMedial_iff_add_neg_eq_zero] at hf ⊢
    rw [← smul_neg, hM.homog c f hc, hM.homog c (-f) hc, ← mul_add, hf, mul_zero]
  · have heq : c • f = (-c) • (-f) := by ext x; simp
    rw [heq]
    have hnf := hf.neg
    rw [isMedial_iff_add_neg_eq_zero] at hnf ⊢
    rw [← smul_neg, hM.homog (-c) (-f) (neg_nonneg.mpr hc),
      hM.homog (-c) (- -f) (neg_nonneg.mpr hc), ← mul_add, hnf, mul_zero]

theorem map_smul_of_isMedial {f : ℓ^∞(G, ℝ)} (hf : IsMedial Mbar f) (c : ℝ) :
    Mbar (c • f) = c * Mbar f := by
  rcases le_total 0 c with hc | hc
  · exact hM.homog c f hc
  · have heq : c • f = (-c) • (-f) := by ext x; simp
    rw [heq, hM.homog (-c) (-f) (neg_nonneg.mpr hc), hf.map_neg]
    ring

theorem isMedial_add {f g : ℓ^∞(G, ℝ)} (hf : IsMedial Mbar f) (hg : IsMedial Mbar g) :
    IsMedial Mbar (f + g) := by
  rw [isMedial_iff] at hf hg ⊢
  have h1 : Mbar (f + g) ≤ Mbar f + Mbar g := hM.subadd f g
  have h2 : Mbar f + Mbar g = conjugateMean Mbar f + conjugateMean Mbar g := by
    rw [hf, hg]
  have h3 : conjugateMean Mbar f + conjugateMean Mbar g ≤ conjugateMean Mbar (f + g) :=
    hM.isLowerMean_conjugate.superadd f g
  have h4 : conjugateMean Mbar (f + g) ≤ Mbar (f + g) := hM.conjugateMean_le (f + g)
  exact le_antisymm (h1.trans (h2.le.trans h3)) h4

theorem map_add_of_isMedial {f g : ℓ^∞(G, ℝ)} (hf : IsMedial Mbar f) (hg : IsMedial Mbar g) :
    Mbar (f + g) = Mbar f + Mbar g := by
  rw [isMedial_iff] at hf hg
  have h1 : Mbar (f + g) ≤ Mbar f + Mbar g := hM.subadd f g
  have h2 : Mbar f + Mbar g = conjugateMean Mbar f + conjugateMean Mbar g := by
    rw [hf, hg]
  have h3 : conjugateMean Mbar f + conjugateMean Mbar g ≤ conjugateMean Mbar (f + g) :=
    hM.isLowerMean_conjugate.superadd f g
  have h4 : conjugateMean Mbar (f + g) ≤ Mbar (f + g) := hM.conjugateMean_le (f + g)
  linarith

/-- **Theorem 3.1** (`\label{medials}`, `banach-ruzsa-v4.tex` lines 302–303):
The medial functions of an upper mean `Mbar` form a linear subspace `L` of `ℓ^∞(G, ℝ)`. -/
def medialSubmodule : Submodule ℝ ℓ^∞(G, ℝ) where
  carrier := {f : ℓ^∞(G, ℝ) | IsMedial Mbar f}
  zero_mem' := hM.isMedial_zero
  add_mem' := fun hf hg ↦ hM.isMedial_add hf hg
  smul_mem' := fun c _ hf ↦ hM.isMedial_smul hf c

@[simp]
theorem mem_medialSubmodule_iff {f : ℓ^∞(G, ℝ)} :
    f ∈ hM.medialSubmodule ↔ IsMedial Mbar f := Iff.rfl

/-- **Theorem 3.1** (`\label{medials}`, `banach-ruzsa-v4.tex` lines 303–304):
The mean on the subspace `medialSubmodule` of medial functions is a linear functional. -/
def inducedMean : hM.medialSubmodule →ₗ[ℝ] ℝ where
  toFun f := Mbar f.1
  map_add' f g := hM.map_add_of_isMedial f.2 g.2
  map_smul' c f := hM.map_smul_of_isMedial f.2 c

@[simp]
theorem inducedMean_apply (f : hM.medialSubmodule) :
    hM.inducedMean f = Mbar f.1 := by
  rfl

/-- **Theorem 3.1(a)** (`banach-ruzsa-v4.tex` line 306):
Constants belong to `medialSubmodule`, and `inducedMean (const G c) = c`. -/
theorem const_mem_medialSubmodule (c : ℝ) : const G c ∈ hM.medialSubmodule :=
  hM.isMedial_const c

theorem inducedMean_const (c : ℝ) :
    hM.inducedMean ⟨const G c, hM.const_mem_medialSubmodule c⟩ = c :=
  hM.norming c

/-- **Theorem 3.1(b)** (`banach-ruzsa-v4.tex` line 308):
Monotonicity of `inducedMean` on `medialSubmodule`. -/
theorem inducedMean_mono {f g : hM.medialSubmodule} (hfg : ∀ x : G, f.1 x ≤ g.1 x) :
    hM.inducedMean f ≤ hM.inducedMean g :=
  hM.mono hfg

/-- **Theorem 3.1(c)** (`banach-ruzsa-v4.tex` lines 310–313):
Closedness of `medialSubmodule`: if for every `ε > 0` there exist medial functions
`g_under, g_over ∈ medialSubmodule` such that `g_under ≤ f ≤ g_over` and
`M(g_over) - M(g_under) < ε`, then `f` is also medial. -/
theorem isMedial_of_approx {f : ℓ^∞(G, ℝ)}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g_under ∈ hM.medialSubmodule, ∃ g_over ∈ hM.medialSubmodule,
      (∀ x : G, g_under x ≤ f x) ∧ (∀ x : G, f x ≤ g_over x) ∧
      Mbar g_over - Mbar g_under < ε) :
    IsMedial Mbar f := by
  rw [isMedial_iff]
  apply le_antisymm _ (hM.conjugateMean_le f)
  by_contra hlt
  push Not at hlt
  obtain ⟨g_under, hgu, g_over, hgo, hle1, hle2, hdiff⟩ :=
    happrox (Mbar f - conjugateMean Mbar f) (sub_pos.mpr hlt)
  have h1 : Mbar f ≤ Mbar g_over := hM.mono hle2
  have h2 : Mbar g_under ≤ conjugateMean Mbar f := by
    rw [mem_medialSubmodule_iff, isMedial_iff] at hgu
    rw [hgu]
    exact hM.isLowerMean_conjugate.mono hle1
  linarith

/-- **Theorem 3.1(d)** (`banach-ruzsa-v4.tex` lines 315–316):
For every function `f : ℓ^∞(G, ℝ)` and `t : G`, the difference function `f(x + t) - f(x)` is
medial and its mean is `0`. -/
theorem isMedial_translate_sub (f : ℓ^∞(G, ℝ)) (t : G) :
    IsMedial Mbar (translate t f - f) := by
  rw [isMedial_iff_add_neg_eq_zero, neg_sub, hM.map_translate_sub f t,
    hM.map_sub_translate f t, add_zero]

theorem isMedial_sub_translate (f : ℓ^∞(G, ℝ)) (t : G) :
    IsMedial Mbar (f - translate t f) := by
  rw [isMedial_iff_add_neg_eq_zero, neg_sub, hM.map_sub_translate f t,
    hM.map_translate_sub f t, add_zero]

end IsUpperMean

/-! ### Definitions 3.2 & 3.3 and Theorem 3.4 (Hahn–Banach extension to a full mean) -/

/-- **Definition 3.2** (`banach-ruzsa-v4.tex` lines 331–335):
A functional `M : L → ℝ` defined on a subspace `L : Submodule ℝ ℓ^∞(G, ℝ)` of bounded functions
is a *mean* if there exists an upper mean `Mbar` (with conjugate lower mean `Munder`) such that
`Munder f = Mbar f` holds exactly for `f ∈ L` and then `M f = Mbar f`. -/
def IsMeanOn (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) : Prop :=
  ∃ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar ∧
    (∀ f : ℓ^∞(G, ℝ), IsMedial Mbar f ↔ f ∈ L) ∧
    (∀ f : L, M f = Mbar f.1)

theorem isMeanOn_def (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) :
    IsMeanOn L M = (∃ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar ∧
      (∀ f : ℓ^∞(G, ℝ), IsMedial Mbar f ↔ f ∈ L) ∧
      (∀ f : L, M f = Mbar f.1)) := by
  rfl

@[simp]
theorem isMeanOn_iff_exists {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L → ℝ} :
    IsMeanOn L M ↔ ∃ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar ∧
      (∀ f : ℓ^∞(G, ℝ), IsMedial Mbar f ↔ f ∈ L) ∧
      (∀ f : L, M f = Mbar f.1) := Iff.rfl

/-- **Definition 3.3** (`banach-ruzsa-v4.tex` lines 337–339):
A mean `M : ℓ^∞(G, ℝ) → ℝ` is *full* if it is an upper mean for which every bounded function is
medial (equivalently, `M` is both an upper mean and a lower mean). -/
def IsFullMean (M : ℓ^∞(G, ℝ) → ℝ) : Prop :=
  IsUpperMean M ∧ ∀ f : ℓ^∞(G, ℝ), IsMedial M f

theorem isFullMean_def (M : ℓ^∞(G, ℝ) → ℝ) :
    IsFullMean M = (IsUpperMean M ∧ ∀ f : ℓ^∞(G, ℝ), IsMedial M f) := by
  rfl

@[simp]
theorem isFullMean_iff {M : ℓ^∞(G, ℝ) → ℝ} :
    IsFullMean M ↔ IsUpperMean M ∧ ∀ f : ℓ^∞(G, ℝ), IsMedial M f := Iff.rfl

theorem isFullMean_iff_isUpperMean_and_isLowerMean {M : ℓ^∞(G, ℝ) → ℝ} :
    IsFullMean M ↔ IsUpperMean M ∧ IsLowerMean M := by
  constructor
  · rintro ⟨hM, hmed⟩
    have hconj : conjugateMean M = M := by
      ext f
      exact (isMedial_iff.mp (hmed f)).symm
    refine ⟨hM, ?_⟩
    rw [← hconj]
    exact hM.isLowerMean_conjugate
  · rintro ⟨hup, hlow⟩
    refine ⟨hup, fun f ↦ ?_⟩
    rw [isMedial_iff]
    apply le_antisymm
    · have h1 : M (f + (-f)) = 0 := by rw [add_neg_cancel, hup.map_zero]
      have h2 := hlow.superadd f (-f)
      rw [h1] at h2
      simp only [conjugateMean_apply]
      linarith
    · exact hup.conjugateMean_le f

namespace IsFullMean

variable {M : ℓ^∞(G, ℝ) → ℝ} (hM : IsFullMean M)

include hM

theorem isUpperMean : IsUpperMean M := hM.1

theorem isLowerMean : IsLowerMean M :=
  (isFullMean_iff_isUpperMean_and_isLowerMean.mp hM).2

theorem map_add (f g : ℓ^∞(G, ℝ)) : M (f + g) = M f + M g :=
  hM.1.map_add_of_isMedial (hM.2 f) (hM.2 g)

theorem map_smul (c : ℝ) (f : ℓ^∞(G, ℝ)) : M (c • f) = c * M f :=
  hM.1.map_smul_of_isMedial (hM.2 f) c

theorem map_neg (f : ℓ^∞(G, ℝ)) : M (-f) = -M f :=
  (hM.2 f).map_neg

theorem map_sub (f g : ℓ^∞(G, ℝ)) : M (f - g) = M f - M g := by
  rw [sub_eq_add_neg, hM.map_add, hM.map_neg, sub_eq_add_neg]

/-- A full mean viewed as a bundled linear map `ℓ^∞(G, ℝ) →ₗ[ℝ] ℝ`. -/
def toLinearMap : ℓ^∞(G, ℝ) →ₗ[ℝ] ℝ where
  toFun := M
  map_add' := hM.map_add
  map_smul' := hM.map_smul

@[simp]
theorem toLinearMap_apply (f : ℓ^∞(G, ℝ)) : hM.toLinearMap f = M f := by
  rfl

end IsFullMean

/-- Any linear functional `M₁ : ℓ^∞(G, ℝ) →ₗ[ℝ] ℝ` dominated by an upper mean `Mbar` (`M₁ ≤ Mbar`)
is a full mean satisfying `conjugateMean Mbar f ≤ M₁ f ≤ Mbar f` (`banach-ruzsa-v4.tex`
lines 346–353). -/
theorem IsUpperMean.isFullMean_of_linearMap_le {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (M₁ : ℓ^∞(G, ℝ) →ₗ[ℝ] ℝ) (hle : ∀ f : ℓ^∞(G, ℝ), M₁ f ≤ Mbar f) :
    IsFullMean M₁ ∧ ∀ f : ℓ^∞(G, ℝ), conjugateMean Mbar f ≤ M₁ f ∧ M₁ f ≤ Mbar f := by
  have hlower : ∀ f : ℓ^∞(G, ℝ), conjugateMean Mbar f ≤ M₁ f := fun f ↦ by
    have h := hle (-f)
    rw [map_neg] at h
    simp only [conjugateMean_apply]
    linarith
  have hext : ∀ f : ℓ^∞(G, ℝ), IsMedial Mbar f → M₁ f = Mbar f := fun f hf ↦ by
    have h1 := hlower f
    have h2 := hle f
    rw [← isMedial_iff.mp hf] at h1
    linarith
  have hup : IsUpperMean M₁ := by
    refine isUpperMean_of_negativity
      (fun c ↦ hext (const G c) (hM.isMedial_const c) |>.trans (hM.norming c))
      (fun f hf ↦ (hle f).trans (hM.nonpos_of_nonpos hf))
      (fun c g _ ↦ M₁.map_smul c g)
      (fun f t ↦ ?_)
      (fun f g ↦ (M₁.map_add f g).le)
    · rw [map_add]
      have hdiff : M₁ (translate t f - f) = 0 := by
        rw [hext (translate t f - f) (hM.isMedial_translate_sub f t), hM.map_translate_sub]
      have htrans : M₁ (translate t f) = M₁ f := by
        have : M₁ (translate t f) - M₁ f = M₁ (translate t f - f) := (map_sub M₁ _ _).symm
        linarith
      rw [htrans]
      ring
  refine ⟨⟨hup, fun f ↦ ?_⟩, fun f ↦ ⟨hlower f, hle f⟩⟩
  simp [isMedial_iff, conjugateMean_apply, map_neg]

/-- **Theorem 3.4** (`\label{full}`, `banach-ruzsa-v4.tex` lines 341–353):
Given an upper mean `Mbar` with conjugate lower mean `Munder = conjugateMean Mbar`, there is a
full mean `M₁` satisfying `Munder f ≤ M₁ f ≤ Mbar f` for all `f : ℓ^∞(G, ℝ)` (and consequently
`M₁` extends the mean on `medialSubmodule`). -/
theorem IsUpperMean.exists_fullMean_extension {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    ∃ M₁ : ℓ^∞(G, ℝ) → ℝ, IsFullMean M₁ ∧
      ∀ f : ℓ^∞(G, ℝ), conjugateMean Mbar f ≤ M₁ f ∧ M₁ f ≤ Mbar f := by
  let p : ℓ^∞(G, ℝ) →ₗ.[ℝ] ℝ := ⟨hM.medialSubmodule, hM.inducedMean⟩
  obtain ⟨M₁, _, hle⟩ := exists_extension_of_le_sublinear p Mbar
    (fun c hc x ↦ hM.homog c x hc.le) hM.subadd (fun x ↦ le_rfl)
  exact ⟨M₁, hM.isFullMean_of_linearMap_le M₁ hle⟩

/-! ### Definition 3.6, Theorem 3.5, and Theorem 3.7 (Envelopes and characterization of means) -/

/-- **Conditions (a)–(d) of Theorem 3.1 / Theorem 3.5** (`\label{medials}`,
`banach-ruzsa-v4.tex` lines 302–316 and 355–358) for a linear subspace `L : Submodule ℝ ℓ^∞(G, ℝ)`
and a linear functional `M : L →ₗ[ℝ] ℝ`. -/
structure SatisfiesMeanCriteria (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L →ₗ[ℝ] ℝ) : Prop where
  const_mem : ∀ c : ℝ, const G c ∈ L
  norming : ∀ (c : ℝ) (hc : const G c ∈ L), M ⟨const G c, hc⟩ = c
  mono : ∀ ⦃f g : L⦄, (∀ x : G, f.1 x ≤ g.1 x) → M f ≤ M g
  closed : ∀ f : ℓ^∞(G, ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ g_under : L, ∃ g_over : L,
      (∀ x : G, g_under.1 x ≤ f x) ∧ (∀ x : G, f x ≤ g_over.1 x) ∧
      M g_over - M g_under < ε) → f ∈ L
  translate_sub_mem : ∀ (f : ℓ^∞(G, ℝ)) (t : G), translate t f - f ∈ L
  translate_sub_zero : ∀ (f : ℓ^∞(G, ℝ)) (t : G) (h : translate t f - f ∈ L),
    M ⟨translate t f - f, h⟩ = 0

/-- **Definition 3.6** (`banach-ruzsa-v4.tex` lines 365–369):
The *upper envelope* `M^e(f) = inf_{g ∈ L, g ≥ f} M(g)` of a functional `M : L → ℝ`. -/
def upperEnvelope (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) (f : ℓ^∞(G, ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ g : L, (∀ x : G, f x ≤ g.1 x) ∧ M g = r}

omit [AddCommGroup G] in
theorem upperEnvelope_def (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) (f : ℓ^∞(G, ℝ)) :
    upperEnvelope L M f = sInf {r : ℝ | ∃ g : L, (∀ x : G, f x ≤ g.1 x) ∧ M g = r} := by
  rfl

/-- **Definition 3.6** (`banach-ruzsa-v4.tex` lines 365–369):
The *lower envelope* `M_e(f) = sup_{g ∈ L, g ≤ f} M(g)` of a functional `M : L → ℝ`. -/
def lowerEnvelope (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) (f : ℓ^∞(G, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : L, (∀ x : G, g.1 x ≤ f x) ∧ M g = r}

omit [AddCommGroup G] in
theorem lowerEnvelope_def (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) (f : ℓ^∞(G, ℝ)) :
    lowerEnvelope L M f = sSup {r : ℝ | ∃ g : L, (∀ x : G, g.1 x ≤ f x) ∧ M g = r} := by
  rfl

namespace SatisfiesMeanCriteria

variable {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L →ₗ[ℝ] ℝ} (hL : SatisfiesMeanCriteria L M)

include hL

theorem sub_translate_mem (f : ℓ^∞(G, ℝ)) (t : G) : f - translate t f ∈ L := by
  have heq : f - translate t f = -(translate t f - f) := by abel
  rw [heq]
  exact L.neg_mem (hL.translate_sub_mem f t)

theorem sub_translate_zero (f : ℓ^∞(G, ℝ)) (t : G) :
    M ⟨f - translate t f, hL.sub_translate_mem f t⟩ = 0 := by
  have heq : (⟨f - translate t f, hL.sub_translate_mem f t⟩ : L) =
      -⟨translate t f - f, hL.translate_sub_mem f t⟩ := by
    ext x; simp
  rw [heq, map_neg, hL.translate_sub_zero f t, neg_zero]

theorem upperSet_nonempty (f : ℓ^∞(G, ℝ)) :
    {r : ℝ | ∃ g : L, (∀ x : G, f x ≤ g.1 x) ∧ M g = r}.Nonempty := by
  refine ⟨‖f‖, ⟨const G ‖f‖, hL.const_mem ‖f‖⟩, fun x ↦ by simpa using apply_le_norm f x, ?_⟩
  exact hL.norming ‖f‖ (hL.const_mem ‖f‖)

theorem upperSet_bddBelow (f : ℓ^∞(G, ℝ)) :
    BddBelow {r : ℝ | ∃ g : L, (∀ x : G, f x ≤ g.1 x) ∧ M g = r} := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨g, hfg, rfl⟩
  have hle : ∀ x : G, (const G (-‖f‖)) x ≤ g.1 x := fun x ↦ by
    simpa using (neg_norm_le_apply f x).trans (hfg x)
  have h1 := hL.mono (f := ⟨const G (-‖f‖), hL.const_mem (-‖f‖)⟩) (g := g) hle
  rwa [hL.norming (-‖f‖)] at h1

theorem lowerSet_nonempty (f : ℓ^∞(G, ℝ)) :
    {r : ℝ | ∃ g : L, (∀ x : G, g.1 x ≤ f x) ∧ M g = r}.Nonempty := by
  refine ⟨-‖f‖, ⟨const G (-‖f‖), hL.const_mem (-‖f‖)⟩,
    fun x ↦ by simpa using neg_norm_le_apply f x, ?_⟩
  exact hL.norming (-‖f‖) (hL.const_mem (-‖f‖))

theorem lowerSet_bddAbove (f : ℓ^∞(G, ℝ)) :
    BddAbove {r : ℝ | ∃ g : L, (∀ x : G, g.1 x ≤ f x) ∧ M g = r} := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨g, hgf, rfl⟩
  have hle : ∀ x : G, g.1 x ≤ (const G ‖f‖) x := fun x ↦ by
    simpa using (hgf x).trans (apply_le_norm f x)
  have h1 := hL.mono (f := g) (g := ⟨const G ‖f‖, hL.const_mem ‖f‖⟩) hle
  rwa [hL.norming ‖f‖] at h1

theorem upperEnvelope_le_of_le (f : ℓ^∞(G, ℝ)) (g : L) (hfg : ∀ x : G, f x ≤ g.1 x) :
    upperEnvelope L M f ≤ M g := by
  rw [upperEnvelope_def]
  exact csInf_le (hL.upperSet_bddBelow f) ⟨g, hfg, rfl⟩

theorem le_lowerEnvelope_of_le (f : ℓ^∞(G, ℝ)) (g : L) (hgf : ∀ x : G, g.1 x ≤ f x) :
    M g ≤ lowerEnvelope L M f := by
  rw [lowerEnvelope_def]
  exact le_csSup (hL.lowerSet_bddAbove f) ⟨g, hgf, rfl⟩

theorem exists_lt_upperEnvelope_add (f : ℓ^∞(G, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : L, (∀ x : G, f x ≤ g.1 x) ∧ M g < upperEnvelope L M f + ε := by
  rw [upperEnvelope_def]
  obtain ⟨r, ⟨g, hfg, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (hL.upperSet_nonempty f)
      (lt_add_of_pos_right (sInf {r : ℝ | ∃ g : L, (∀ x : G, f x ≤ g.1 x) ∧ M g = r}) hε)
  exact ⟨g, hfg, hr⟩

theorem lowerEnvelope_eq_conjugate_upperEnvelope :
    lowerEnvelope L M = conjugateMean (upperEnvelope L M) := by
  ext f
  rw [lowerEnvelope_def, conjugateMean_apply, upperEnvelope_def]
  apply le_antisymm
  · refine csSup_le (hL.lowerSet_nonempty f) ?_
    rintro _ ⟨g, hgf, rfl⟩
    have hle : upperEnvelope L M (-f) ≤ M (-g) :=
      hL.upperEnvelope_le_of_le (-f) (-g) fun x ↦ neg_le_neg (hgf x)
    rw [map_neg, upperEnvelope_def] at hle
    linarith
  · rw [neg_le]
    refine le_csInf (hL.upperSet_nonempty (-f)) ?_
    rintro _ ⟨g, hfg, rfl⟩
    have hle : M (-g) ≤ lowerEnvelope L M f :=
      hL.le_lowerEnvelope_of_le f (-g) fun x ↦ by
        have := hfg x
        change -(f x) ≤ g.1 x at this
        change -(g.1 x) ≤ f x
        linarith
    rw [map_neg, lowerEnvelope_def] at hle
    linarith

/-- **Theorem 3.7** (`banach-ruzsa-v4.tex` lines 371–383):
For any `(L, M)` satisfying conditions (a)–(d) of Theorem 3.1, the upper envelope
`upperEnvelope L M` is an upper mean. -/
theorem isUpperMean_upperEnvelope : IsUpperMean (upperEnvelope L M) where
  norming := fun c ↦ by
    apply le_antisymm
    · simpa [hL.norming c] using
        hL.upperEnvelope_le_of_le (const G c) ⟨const G c, hL.const_mem c⟩ (fun _ ↦ le_rfl)
    · rw [upperEnvelope_def]
      refine le_csInf (hL.upperSet_nonempty (const G c)) ?_
      rintro _ ⟨g, hcg, rfl⟩
      simpa [hL.norming c] using hL.mono (f := ⟨const G c, hL.const_mem c⟩) (g := g) hcg
  mono := fun f₁ f₂ hf ↦ by
    rw [upperEnvelope_def]
    refine le_csInf (hL.upperSet_nonempty f₂) ?_
    rintro _ ⟨g, hf₂g, rfl⟩
    exact hL.upperEnvelope_le_of_le f₁ g fun x ↦ (hf x).trans (hf₂g x)
  homog := fun c f hc ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_smul, zero_mul]
      apply le_antisymm
      · simpa using hL.upperEnvelope_le_of_le 0 0 (fun _ ↦ le_rfl)
      · rw [upperEnvelope_def]
        refine le_csInf (hL.upperSet_nonempty 0) ?_
        rintro _ ⟨g, h0g, rfl⟩
        simpa using hL.mono (f := 0) (g := g) h0g
    · apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨g, hfg, hg⟩ := hL.exists_lt_upperEnvelope_add f (div_pos hε hc_pos)
        have hcg : ∀ x : G, (c • f) x ≤ (c • g).1 x := fun x ↦
          mul_le_mul_of_nonneg_left (hfg x) hc_pos.le
        calc
          upperEnvelope L M (c • f) ≤ M (c • g) := hL.upperEnvelope_le_of_le (c • f) (c • g) hcg
          _ = c * M g := M.map_smul c g
          _ ≤ c * (upperEnvelope L M f + ε / c) :=
            mul_le_mul_of_nonneg_left hg.le hc_pos.le
          _ = c * upperEnvelope L M f + ε := by
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos)]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨g, hcfg, hg⟩ := hL.exists_lt_upperEnvelope_add (c • f) hε
        have hfg : ∀ x : G, f x ≤ (c⁻¹ • g).1 x := fun x ↦ by
          have hx := hcfg x
          change c * f x ≤ g.1 x at hx
          change f x ≤ c⁻¹ * g.1 x
          exact (le_inv_mul_iff₀ hc_pos).mpr hx
        have h1 : upperEnvelope L M f ≤ M (c⁻¹ • g) :=
          hL.upperEnvelope_le_of_le f (c⁻¹ • g) hfg
        rw [M.map_smul, smul_eq_mul] at h1
        have h2 : c * upperEnvelope L M f ≤ M g := by
          calc
            c * upperEnvelope L M f ≤ c * (c⁻¹ * M g) :=
              mul_le_mul_of_nonneg_left h1 hc_pos.le
            _ = M g := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul]
        linarith
  subadd := fun f₁ f₂ ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g₁, hfg₁, hg₁⟩ := hL.exists_lt_upperEnvelope_add f₁ (half_pos hε)
    obtain ⟨g₂, hfg₂, hg₂⟩ := hL.exists_lt_upperEnvelope_add f₂ (half_pos hε)
    have hle : ∀ x : G, (f₁ + f₂) x ≤ (g₁ + g₂).1 x := fun x ↦ add_le_add (hfg₁ x) (hfg₂ x)
    have h1 := hL.upperEnvelope_le_of_le (f₁ + f₂) (g₁ + g₂) hle
    rw [map_add] at h1
    linarith
  restricted_add := fun f t ↦ by
    -- Follow lines 377-380 of the paper.
    let g := f + translate t f
    apply le_antisymm
    · -- Converse inequality: M^e(g) ≤ 2 M^e(f)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨h, hfh, hh⟩ := hL.exists_lt_upperEnvelope_add f (half_pos hε)
      let d : L := ⟨translate t f - f, hL.translate_sub_mem f t⟩
      let h' : L := (2 : ℝ) • h + d
      have hgh' : ∀ x : G, g x ≤ h'.1 x := fun x ↦ by
        have hx := hfh x
        change f x + translate t f x ≤ 2 * h.1 x + (translate t f x - f x)
        linarith
      have h1 := hL.upperEnvelope_le_of_le g h' hgh'
      have hMh' : M h' = 2 * M h := by
        rw [show h' = (2 : ℝ) • h + d from rfl, map_add, map_smul,
          hL.translate_sub_zero f t, add_zero, smul_eq_mul]
      rw [hMh'] at h1
      linarith
    · -- Main direction (lines 377-380): 2f(x) ≤ h(x) + (f(x) - f(x + t)) for h ≥ g
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨h, hgh, hh⟩ := hL.exists_lt_upperEnvelope_add g hε
      let d : L := ⟨f - translate t f, hL.sub_translate_mem f t⟩
      let h' : L := (2⁻¹ : ℝ) • (h + d)
      have hfh' : ∀ x : G, f x ≤ h'.1 x := fun x ↦ by
        have hx := hgh x
        change f x + translate t f x ≤ h.1 x at hx
        change f x ≤ 2⁻¹ * (h.1 x + (f x - translate t f x))
        linarith
      have h1 := hL.upperEnvelope_le_of_le f h' hfh'
      have hMh' : M h' = 2⁻¹ * M h := by
        rw [show h' = (2⁻¹ : ℝ) • (h + d) from rfl, map_smul, map_add,
          hL.sub_translate_zero f t, add_zero, smul_eq_mul]
      rw [hMh'] at h1
      linarith

/-- **Theorem 3.7** (`banach-ruzsa-v4.tex` lines 371–383):
For any `(L, M)` satisfying conditions (a)–(d) of Theorem 3.1, the lower envelope
`lowerEnvelope L M` is a lower mean. -/
theorem isLowerMean_lowerEnvelope : IsLowerMean (lowerEnvelope L M) := by
  rw [hL.lowerEnvelope_eq_conjugate_upperEnvelope]
  exact hL.isUpperMean_upperEnvelope.isLowerMean_conjugate

theorem upperEnvelope_eq_of_mem (f : L) : upperEnvelope L M f.1 = M f := by
  apply le_antisymm
  · exact hL.upperEnvelope_le_of_le f.1 f (fun _ ↦ le_rfl)
  · rw [upperEnvelope_def]
    refine le_csInf (hL.upperSet_nonempty f.1) ?_
    rintro _ ⟨g, hfg, rfl⟩
    exact hL.mono hfg

theorem lowerEnvelope_eq_of_mem (f : L) : lowerEnvelope L M f.1 = M f := by
  apply le_antisymm
  · rw [lowerEnvelope_def]
    refine csSup_le (hL.lowerSet_nonempty f.1) ?_
    rintro _ ⟨g, hgf, rfl⟩
    exact hL.mono hgf
  · exact hL.le_lowerEnvelope_of_le f.1 f (fun _ ↦ le_rfl)

/-- **Theorem 3.7** (`banach-ruzsa-v4.tex` line 382):
`f` is medial with respect to `upperEnvelope L M` if and only if `f ∈ L`. -/
theorem isMedial_upperEnvelope_iff (f : ℓ^∞(G, ℝ)) :
    IsMedial (upperEnvelope L M) f ↔ f ∈ L := by
  rw [isMedial_iff, ← hL.lowerEnvelope_eq_conjugate_upperEnvelope]
  constructor
  · intro hmed
    refine hL.closed f fun ε hε ↦ ?_
    obtain ⟨g_over, hfo, hgo⟩ := hL.exists_lt_upperEnvelope_add f (half_pos hε)
    obtain ⟨g_neg, hfneg, hgneg⟩ := hL.exists_lt_upperEnvelope_add (-f) (half_pos hε)
    let g_under : L := -g_neg
    have hfu : ∀ x : G, g_under.1 x ≤ f x := fun x ↦ by
      have hx := hfneg x
      change -(f x) ≤ g_neg.1 x at hx
      change -(g_neg.1 x) ≤ f x
      linarith
    have hgu : lowerEnvelope L M f - ε / 2 < M g_under := by
      have h1 : upperEnvelope L M (-f) = -lowerEnvelope L M f := by
        rw [hL.lowerEnvelope_eq_conjugate_upperEnvelope, conjugateMean_apply, neg_neg]
      have h2 : M g_under = -M g_neg := M.map_neg g_neg
      linarith
    refine ⟨g_under, g_over, hfu, hfo, ?_⟩
    linarith
  · intro hf
    rw [hL.upperEnvelope_eq_of_mem ⟨f, hf⟩, hL.lowerEnvelope_eq_of_mem ⟨f, hf⟩]

/-- Any `(L, M)` satisfying conditions (a)–(d) of Theorem 3.1 is a mean on `L`, induced by its
upper envelope `upperEnvelope L M`. -/
theorem isMeanOn : IsMeanOn L M :=
  ⟨upperEnvelope L M, hL.isUpperMean_upperEnvelope, hL.isMedial_upperEnvelope_iff,
    fun f ↦ (hL.upperEnvelope_eq_of_mem f).symm⟩

end SatisfiesMeanCriteria

/-- Every upper mean `Mbar` induces a mean `(hM.medialSubmodule, hM.inducedMean)` satisfying
`SatisfiesMeanCriteria` (**Theorem 3.1**). -/
theorem IsUpperMean.satisfiesMeanCriteria {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    SatisfiesMeanCriteria hM.medialSubmodule hM.inducedMean where
  const_mem := hM.const_mem_medialSubmodule
  norming := fun c _ ↦ hM.norming c
  mono := fun _ _ hfg ↦ hM.mono hfg
  closed := fun f happrox ↦ hM.isMedial_of_approx fun ε hε ↦ by
    obtain ⟨g_under, g_over, h1, h2, h3⟩ := happrox ε hε
    exact ⟨g_under.1, g_under.2, g_over.1, g_over.2, h1, h2, h3⟩
  translate_sub_mem := hM.isMedial_translate_sub
  translate_sub_zero := fun f t _ ↦ hM.map_translate_sub f t

/-- **Theorem 3.5** (`\label{meancriteria}`, `banach-ruzsa-v4.tex` lines 355–358):
A linear functional `M : L →ₗ[ℝ] ℝ` on a linear subspace `L : Submodule ℝ ℓ^∞(G, ℝ)` is a mean
if and only if it satisfies conditions (a)–(d) of Theorem 3.1. -/
theorem isMeanOn_iff {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L →ₗ[ℝ] ℝ} :
    IsMeanOn L M ↔ SatisfiesMeanCriteria L M := by
  constructor
  · rintro ⟨Mbar, hM, hmed, heq⟩
    refine
      { const_mem := fun c ↦ (hmed (const G c)).mp (hM.isMedial_const c)
        norming := fun c hc ↦ (heq ⟨const G c, hc⟩).trans (hM.norming c)
        mono := fun f g hfg ↦ by
          rw [heq f, heq g]
          exact hM.mono hfg
        closed := fun f happrox ↦ (hmed f).mp <| hM.isMedial_of_approx fun ε hε ↦ by
          obtain ⟨gu, go, h1, h2, h3⟩ := happrox ε hε
          rw [heq go, heq gu] at h3
          exact ⟨gu.1, (hmed gu.1).mpr gu.2, go.1, (hmed go.1).mpr go.2, h1, h2, h3⟩
        translate_sub_mem := fun f t ↦ (hmed (translate t f - f)).mp (hM.isMedial_translate_sub f t)
        translate_sub_zero := fun f t h ↦
          (heq ⟨translate t f - f, h⟩).trans (hM.map_translate_sub f t) }
  · exact SatisfiesMeanCriteria.isMeanOn

/-- **Theorem 3.7** (Maximality of upper envelope and minimality of lower envelope,
`banach-ruzsa-v4.tex` lines 362–363):
If `Mbar` is any upper mean inducing the mean `M` on `L`, then `Mbar f ≤ upperEnvelope L M f`
and `lowerEnvelope L M f ≤ conjugateMean Mbar f` for all `f : ℓ^∞(G, ℝ)`. -/
theorem le_upperEnvelope_of_induces {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L →ₗ[ℝ] ℝ}
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (hmed : ∀ f : ℓ^∞(G, ℝ), IsMedial Mbar f ↔ f ∈ L)
    (heq : ∀ f : L, M f = Mbar f.1) (f : ℓ^∞(G, ℝ)) :
    Mbar f ≤ upperEnvelope L M f ∧ lowerEnvelope L M f ≤ conjugateMean Mbar f := by
  have hL : SatisfiesMeanCriteria L M := isMeanOn_iff.mp ⟨Mbar, hM, hmed, heq⟩
  constructor
  · rw [upperEnvelope_def]
    refine le_csInf (hL.upperSet_nonempty f) ?_
    rintro _ ⟨g, hfg, rfl⟩
    rw [heq g]
    exact hM.mono hfg
  · rw [lowerEnvelope_def]
    refine csSup_le (hL.lowerSet_nonempty f) ?_
    rintro _ ⟨g, hgf, rfl⟩
    rw [heq g, isMedial_iff.mp ((hmed g.1).mpr g.2)]
    exact hM.isLowerMean_conjugate.mono hgf

end Papers.arxiv_2511_18064
