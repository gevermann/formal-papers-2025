module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstić, "Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization",
   arXiv:2509.25563, https://arxiv.org/abs/2509.25563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Class $\mathcal{K}_\infty[0, a)$ Functions and the Legendre–Fenchel Transform

This module formalizes Section III-B (Definition 1) of Kim, Todorovski, and Krstić (*Inverse
Optimal Feedback and Gain Margins for Unicycle Stabilization*, `arXiv:2509.25563v1`) under
standard Lean axioms:

- **Class $\mathcal{K}_\infty[0, a)$**: `inDomain a r` (`r ∈ ODE.classKInterval a`) and
  `IsClassKInftyOn a f` (`ODE.IsClassKOn f a` and unbounded on `[0, a)`), together with
  `IsClassKInfty := ODE.IsClassKInf` and the equivalence `isClassKInftyOn_top_iff_isClassKInf`.
- **Admissible cost penalties and inverse derivative**: `AdmissibleCostPenalty a η η'` requiring
  both `η` and `η'` to belong to $\mathcal{K}_\infty[0, a)$ with
  `HasDerivWithinAt η (η' r) (ODE.classKInterval a) r` on `[0, a)`, and the inverse derivative
  `derivInv a η'` extended by `0` on `(-∞, 0]`, proved strictly increasing on `[0, ∞)` and
  globally continuous on `ℝ`.
- **Legendre–Fenchel transform and Fenchel–Young characterization**:
  `legendreTransform a η' r = ∫ s in (0 : ℝ)..r, derivInv a η' s`, proved to belong to
  `ODE.IsClassKInf`, together with the Fenchel–Young inequality `fenchelYoung_le`
  (`u * r ≤ η u + ℓη r`), equality characterization `fenchelYoung_eq_iff`
  (`u * r = η u + ℓη r ↔ u = (η')⁻¹(r)`), and `TauCeti.fenchelConjugate` bridge
  `legendreTransform_eq_fenchelConjugate`.
- **Normalized quotient**: `legendreQuot a η' r = ℓη(r) / r` (extended by `0` for `r ≤ 0`), proved
  globally continuous on `ℝ` (`continuous_legendreQuot`).
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open MeasureTheory Set Filter Topology

/-! ### Class $\mathcal{K}_\infty[0, a)$ Functions -/

/-- Membership of `r : ℝ` in `[0, a)` (`ODE.classKInterval a`) for `a : EReal`. -/
abbrev inDomain (a : EReal) (r : ℝ) : Prop :=
  r ∈ ODE.classKInterval a

theorem inDomain_def (a : EReal) (r : ℝ) :
    inDomain a r ↔ 0 ≤ r ∧ (r : EReal) < a :=
  Iff.rfl

theorem inDomain_top (r : ℝ) : inDomain ⊤ r ↔ 0 ≤ r := by
  simp [inDomain]

theorem inDomain_coe {c : ℝ} (r : ℝ) : inDomain (c : EReal) r ↔ 0 ≤ r ∧ r < c := by
  simp [inDomain, EReal.coe_lt_coe_iff]

theorem inDomain_one (r : ℝ) : inDomain (1 : EReal) r ↔ 0 ≤ r ∧ r < 1 := by
  simpa using inDomain_coe (c := 1) r

theorem inDomain_zero_iff {a : EReal} : inDomain a 0 ↔ 0 < a :=
  ODE.zero_mem_classKInterval_iff

theorem inDomain.nonneg {a : EReal} {r : ℝ} (hr : inDomain a r) : 0 ≤ r :=
  hr.1

theorem inDomain.lt_bound {a : EReal} {r : ℝ} (hr : inDomain a r) : (r : EReal) < a :=
  hr.2

theorem inDomain.mono {a : EReal} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (h2 : inDomain a r₂) : inDomain a r₁ :=
  ⟨h1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr h12) h2.2⟩

theorem Icc_subset_inDomain {a : EReal} {r : ℝ} (hr : inDomain a r) :
    Icc 0 r ⊆ ODE.classKInterval a :=
  fun _ hx ↦ inDomain.mono hx.1 hx.2 hr

theorem ordConnected_inDomain (a : EReal) : OrdConnected (ODE.classKInterval a) where
  out' _ hx _ hy _ hz := inDomain.mono (le_trans hx.1 hz.1) hz.2 hy

theorem convex_inDomain (a : EReal) : Convex ℝ (ODE.classKInterval a) :=
  ODE.convex_classKInterval a

theorem inDomain_mem_nhds {a : EReal} {r : ℝ} (hr0 : 0 < r) (hra : (r : EReal) < a) :
    ODE.classKInterval a ∈ 𝓝 r := by
  obtain ⟨u, hru, hua⟩ := EReal.exists_between_coe_real hra
  have hsub : Ioo 0 u ⊆ ODE.classKInterval a := fun x hx ↦
    ⟨hx.1.le, (EReal.coe_lt_coe_iff.mpr hx.2).trans hua⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds hr0 (EReal.coe_lt_coe_iff.mp hru)) hsub

/-- A real function `f` belongs to class $\mathcal{K}_\infty[0, a)$ (`a ∈ (0, ∞]`) if
`ODE.IsClassKOn f a` and `f` is unbounded above on `[0, a)`. -/
def IsClassKInftyOn (a : EReal) (f : ℝ → ℝ) : Prop :=
  ODE.IsClassKOn f a ∧ ∀ M : ℝ, ∃ r ∈ ODE.classKInterval a, M ≤ f r

/-- Class $\mathcal{K}_\infty = \mathcal{K}_\infty[0, \infty)$ on `[0, ∞)`, identified with
`ODE.IsClassKInf`. -/
abbrev IsClassKInfty := ODE.IsClassKInf

theorem isClassKInftyOn_def (a : EReal) (f : ℝ → ℝ) :
    IsClassKInftyOn a f =
      (ODE.IsClassKOn f a ∧ ∀ M : ℝ, ∃ r ∈ ODE.classKInterval a, M ≤ f r) :=
  rfl

theorem isClassKInftyOn_iff {a : EReal} {f : ℝ → ℝ} :
    IsClassKInftyOn a f ↔
      ODE.IsClassKOn f a ∧ ∀ M : ℝ, ∃ r ∈ ODE.classKInterval a, M ≤ f r :=
  Iff.rfl

theorem isClassKInftyOn_top_iff_isClassKInf {f : ℝ → ℝ} :
    IsClassKInftyOn ⊤ f ↔ ODE.IsClassKInf f := by
  rw [isClassKInftyOn_iff, ODE.isClassKOn_top_iff_isClassK, ODE.isClassKInf_def]
  refine and_congr_right fun hK ↦ ⟨fun hunb ↦ Filter.tendsto_atTop.mpr fun M ↦ ?_, fun ht M ↦ ?_⟩
  · obtain ⟨r, hr, hM⟩ := hunb M
    have hr0 : 0 ≤ r := (inDomain_top r).mp hr
    exact Filter.eventually_atTop.mpr ⟨r, fun x hx ↦
      hM.trans (hK.monotoneOn hr0 (hr0.trans hx) hx)⟩
  · obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop M)
    exact ⟨max 0 r, (inDomain_top _).mpr (le_max_left 0 r), hr _ (le_max_right 0 r)⟩

theorem IsClassKInftyOn.isClassKOn {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    ODE.IsClassKOn f a :=
  hf.1

theorem IsClassKInftyOn.pos_bound {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    0 < a :=
  hf.1.pos

theorem IsClassKInftyOn.map_zero {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    f 0 = 0 :=
  hf.1.map_zero

theorem IsClassKInftyOn.strictMonoOn {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    StrictMonoOn f (ODE.classKInterval a) :=
  hf.1.strictMonoOn

theorem IsClassKInftyOn.continuousOn {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    ContinuousOn f (ODE.classKInterval a) :=
  hf.1.continuousOn

theorem IsClassKInftyOn.unbounded {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    ∀ M : ℝ, ∃ r ∈ ODE.classKInterval a, M ≤ f r :=
  hf.2

theorem IsClassKInftyOn.zero_inDomain {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    inDomain a 0 :=
  ODE.zero_mem_classKInterval hf.pos_bound

theorem IsClassKInftyOn.nonneg {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f)
    {r : ℝ} (hr : inDomain a r) : 0 ≤ f r :=
  hf.1.nonneg hr

theorem IsClassKInftyOn.pos_iff {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f)
    {r : ℝ} (hr : inDomain a r) : 0 < f r ↔ 0 < r := by
  refine ⟨fun hpos ↦ lt_of_not_ge fun hle ↦ ?_, fun hpos ↦ hf.1.pos_of_pos hr hpos⟩
  have hr0 : r = 0 := le_antisymm hle hr.1
  rw [hr0, hf.map_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

theorem IsClassKInftyOn.surjOn_Ici {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    SurjOn f (ODE.classKInterval a) (Ici 0) := by
  intro s hs
  obtain ⟨r₁, hr₁, hM⟩ := hf.unbounded s
  have hcont : ContinuousOn f (Icc 0 r₁) := hf.continuousOn.mono (Icc_subset_inDomain hr₁)
  have hmem : s ∈ Icc (f 0) (f r₁) := ⟨hf.map_zero.symm ▸ hs, hM⟩
  obtain ⟨r, hr_icc, hfr⟩ := intermediate_value_Icc hr₁.1 hcont hmem
  exact ⟨r, inDomain.mono hr_icc.1 hr_icc.2 hr₁, hfr⟩

theorem IsClassKInftyOn.bijOn_Ici {a : EReal} {f : ℝ → ℝ} (hf : IsClassKInftyOn a f) :
    BijOn f (ODE.classKInterval a) (Ici 0) :=
  ⟨fun _ hr ↦ hf.nonneg hr, hf.strictMonoOn.injOn, hf.surjOn_Ici⟩

/-! ### Admissible Cost Penalties and Inverse Derivative -/

/-- Admissibility predicate for a cost-on-control function `η` with derivative `η'` on `[0, a)`:
both `η` and `η'` belong to $\mathcal{K}_\infty[0, a)$ and `η` has derivative `η'` within
`ODE.classKInterval a` at every point of `[0, a)`. -/
def AdmissibleCostPenalty (a : EReal) (η η' : ℝ → ℝ) : Prop :=
  IsClassKInftyOn a η ∧ IsClassKInftyOn a η' ∧
    ∀ r ∈ ODE.classKInterval a, HasDerivWithinAt η (η' r) (ODE.classKInterval a) r

theorem admissibleCostPenalty_def (a : EReal) (η η' : ℝ → ℝ) :
    AdmissibleCostPenalty a η η' =
      (IsClassKInftyOn a η ∧ IsClassKInftyOn a η' ∧
        ∀ r ∈ ODE.classKInterval a, HasDerivWithinAt η (η' r) (ODE.classKInterval a) r) :=
  rfl

theorem admissibleCostPenalty_iff {a : EReal} {η η' : ℝ → ℝ} :
    AdmissibleCostPenalty a η η' ↔
      IsClassKInftyOn a η ∧ IsClassKInftyOn a η' ∧
        ∀ r ∈ ODE.classKInterval a, HasDerivWithinAt η (η' r) (ODE.classKInterval a) r :=
  Iff.rfl

theorem AdmissibleCostPenalty.eta_classK {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') : IsClassKInftyOn a η :=
  h.1

theorem AdmissibleCostPenalty.deriv_classK {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') : IsClassKInftyOn a η' :=
  h.2.1

theorem AdmissibleCostPenalty.pos_bound {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') : 0 < a :=
  h.1.pos_bound

theorem AdmissibleCostPenalty.hasDerivWithinAt_eta {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') {r : ℝ} (hr : inDomain a r) :
    HasDerivWithinAt η (η' r) (ODE.classKInterval a) r :=
  h.2.2 r hr

theorem AdmissibleCostPenalty.hasDerivAt_eta_of_pos {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') {r : ℝ} (hr0 : 0 < r) (hra : (r : EReal) < a) :
    HasDerivAt η (η' r) r :=
  (h.hasDerivWithinAt_eta ⟨hr0.le, hra⟩).hasDerivAt (inDomain_mem_nhds hr0 hra)

/-- Inverse derivative $(\eta')^{-1} : \mathbb{R} \to [0, a)$, extended by `0` on `(-∞, 0]`. -/
noncomputable def derivInv (a : EReal) (η' : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else sSup {r : ℝ | inDomain a r ∧ η' r ≤ s}

theorem derivInv_def (a : EReal) (η' : ℝ → ℝ) (s : ℝ) :
    derivInv a η' s = if s ≤ 0 then 0 else sSup {r : ℝ | inDomain a r ∧ η' r ≤ s} :=
  rfl

@[simp]
theorem derivInv_of_nonpos {a : EReal} {η' : ℝ → ℝ} {s : ℝ} (hs : s ≤ 0) :
    derivInv a η' s = 0 :=
  ite_eq_left hs

theorem derivInv_zero (a : EReal) (η' : ℝ → ℝ) :
    derivInv a η' 0 = 0 :=
  derivInv_of_nonpos le_rfl

theorem derivInv_eq_of_eq {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    {r : ℝ} (hr : inDomain a r) {s : ℝ} (hs : η' r = s) :
    derivInv a η' s = r := by
  by_cases hs0 : s ≤ 0
  · have hs_eq : s = 0 := le_antisymm hs0 (hs ▸ h.deriv_classK.nonneg hr)
    have hr0 : r = 0 := h.deriv_classK.strictMonoOn.injOn hr h.deriv_classK.zero_inDomain
      (hs.trans (hs_eq.trans h.deriv_classK.map_zero.symm))
    rw [derivInv_of_nonpos hs0, hr0]
  · rw [derivInv_def, ite_eq_right hs0]
    have hset : {x : ℝ | inDomain a x ∧ η' x ≤ s} = Icc 0 r := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc]
      refine ⟨fun hx ↦ ⟨hx.1.1, ?_⟩, fun hx ↦ ⟨hr.mono hx.1 hx.2, ?_⟩⟩
      · by_contra hlt
        have hgt : η' r < η' x := h.deriv_classK.strictMonoOn hr hx.1 (not_le.mp hlt)
        linarith [hx.2]
      · exact hs ▸ h.deriv_classK.strictMonoOn.monotoneOn (hr.mono hx.1 hx.2) hr hx.2
    rw [hset, csSup_Icc hr.1]

theorem derivInv_apply_eq {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    {r : ℝ} (hr : inDomain a r) :
    derivInv a η' (η' r) = r :=
  derivInv_eq_of_eq h hr rfl

theorem apply_derivInv_eq {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    {s : ℝ} (hs : 0 ≤ s) :
    η' (derivInv a η' s) = s := by
  obtain ⟨r, hr, hrs⟩ := h.deriv_classK.surjOn_Ici hs
  rw [derivInv_eq_of_eq h hr hrs, hrs]

theorem derivInv_inDomain {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    (s : ℝ) : inDomain a (derivInv a η' s) := by
  by_cases hs : s ≤ 0
  · rw [derivInv_of_nonpos hs]
    exact h.deriv_classK.zero_inDomain
  · obtain ⟨r, hr, hrs⟩ := h.deriv_classK.surjOn_Ici (le_of_not_ge hs)
    rw [derivInv_eq_of_eq h hr hrs]
    exact hr

theorem derivInv_nonneg {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    (s : ℝ) : 0 ≤ derivInv a η' s :=
  (derivInv_inDomain h s).1

theorem derivInv_pos_iff {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    (s : ℝ) : 0 < derivInv a η' s ↔ 0 < s := by
  by_cases hs : s ≤ 0
  · rw [derivInv_of_nonpos hs]
    exact ⟨fun h0 ↦ (lt_irrefl 0 h0).elim, fun hpos ↦ (not_lt.mpr hs hpos).elim⟩
  · push Not at hs
    refine ⟨fun _ ↦ hs, fun _ ↦ ?_⟩
    have hpos : 0 < η' (derivInv a η' s) := (apply_derivInv_eq h hs.le).symm ▸ hs
    exact (h.deriv_classK.pos_iff (derivInv_inDomain h s)).mp hpos

theorem strictMonoOn_derivInv {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η') :
    StrictMonoOn (derivInv a η') (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  by_contra hle
  have hmono := h.deriv_classK.strictMonoOn.monotoneOn
    (derivInv_inDomain h s₂) (derivInv_inDomain h s₁) (not_lt.mp hle)
  rw [apply_derivInv_eq h hs₂, apply_derivInv_eq h hs₁] at hmono
  linarith

theorem continuousOn_derivInv {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η') :
    ContinuousOn (derivInv a η') (Ici 0) := by
  intro s hs
  have hs0 : 0 ≤ s := hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set u := derivInv a η' s
  have hu : inDomain a u := derivInv_inDomain h s
  have hsu : η' u = s := apply_derivInv_eq h hs0
  set u_hi := derivInv a η' (s + 1)
  have hu_hi : inDomain a u_hi := derivInv_inDomain h (s + 1)
  have hu_lt_hi : u < u_hi :=
    strictMonoOn_derivInv h hs0 (show 0 ≤ s + 1 by linarith) (by linarith)
  set u₂ := min (u + ε / 2) u_hi
  have hu_lt_u₂ : u < u₂ := lt_min (by linarith) hu_lt_hi
  have hu₂ : inDomain a u₂ := hu_hi.mono (le_trans hu.1 hu_lt_u₂.le) (min_le_right _ _)
  have hδ₂ : 0 < η' u₂ - s := sub_pos.mpr (hsu ▸ h.deriv_classK.strictMonoOn hu hu₂ hu_lt_u₂)
  have h_upper : ∀ x ∈ Ici (0 : ℝ), x < η' u₂ → derivInv a η' x - u < ε := by
    intro x hx hlt
    have hinv_lt : derivInv a η' x < u₂ := by
      have := strictMonoOn_derivInv h hx (h.deriv_classK.nonneg hu₂) hlt
      rwa [derivInv_apply_eq h hu₂] at this
    have : u₂ ≤ u + ε / 2 := min_le_left _ _
    linarith
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · refine ⟨η' u₂ - 0, by simpa using hδ₂, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at hdist
    rw [Real.dist_eq, abs_lt]
    have h0 : 0 ≤ derivInv a η' x := derivInv_nonneg h x
    have hu0 : u = 0 := derivInv_zero a η'
    exact ⟨by linarith, h_upper x hx (by linarith)⟩
  · have hu_pos : 0 < u := (derivInv_pos_iff h s).mpr hs_pos
    set u₁ := max (u / 2) (u - ε / 2)
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (half_pos hu_pos) (le_max_left _ _)
    have hu₁_lt_u : u₁ < u := max_lt (half_lt_self hu_pos) (by linarith)
    have hu₁ : inDomain a u₁ := hu.mono hu₁_pos.le hu₁_lt_u.le
    have hδ₁ : 0 < s - η' u₁ := sub_pos.mpr (hsu ▸ h.deriv_classK.strictMonoOn hu₁ hu hu₁_lt_u)
    refine ⟨min (η' u₂ - s) (s - η' u₁), lt_min hδ₂ hδ₁, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 : x - s < η' u₂ - s := lt_of_lt_of_le hdist.2 (min_le_left _ _)
    have h2 : -(s - η' u₁) < x - s := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hdist.1
    have hlow : u₁ < derivInv a η' x := by
      have := strictMonoOn_derivInv h (h.deriv_classK.nonneg hu₁) hx (by linarith)
      rwa [derivInv_apply_eq h hu₁] at this
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (u / 2) (u - ε / 2)], h_upper x hx (by linarith)⟩

theorem continuous_derivInv {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η') :
    Continuous (derivInv a η') := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : derivInv a η' =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ derivInv_of_nonpos (le_of_lt hx)
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, derivInv_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have h0 := (continuousOn_derivInv h 0 self_mem_Ici).tendsto
    rw [derivInv_zero, Metric.tendsto_nhds] at h0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h0 ε hε))
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {x} hx ↦ ?_⟩
    by_cases hx0 : 0 ≤ x
    · exact hball hx hx0
    · rw [derivInv_of_nonpos (le_of_not_ge hx0), dist_self]
      exact hε
  · have hnhds : Ici 0 ∈ nhds s :=
      Filter.mem_of_superset (Ioi_mem_nhds hgt) fun _ hx ↦ le_of_lt hx
    exact (continuousOn_derivInv h s (le_of_lt hgt)).continuousAt hnhds

/-! ### Legendre–Fenchel Transform and Fenchel–Young Inequality -/

/-- Legendre–Fenchel transform $\ell\eta(r) = \int_0^r (\eta')^{-1}(s)\,ds$. -/
noncomputable def legendreTransform (a : EReal) (η' : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, derivInv a η' s

theorem legendreTransform_def (a : EReal) (η' : ℝ → ℝ) (r : ℝ) :
    legendreTransform a η' r = ∫ s in (0 : ℝ)..r, derivInv a η' s :=
  rfl

@[simp]
theorem legendreTransform_zero (a : EReal) (η' : ℝ → ℝ) :
    legendreTransform a η' 0 = 0 :=
  intervalIntegral.integral_same

theorem legendreTransform_of_nonpos {a : EReal} {η' : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) :
    legendreTransform a η' r = 0 := by
  rw [legendreTransform_def]
  have heq : EqOn (derivInv a η') (fun _ ↦ (0 : ℝ)) (uIcc 0 r) := fun s hs ↦ by
    rw [uIcc_of_ge hr] at hs
    exact derivInv_of_nonpos hs.2
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

theorem legendreTransform_nonneg {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    (r : ℝ) : 0 ≤ legendreTransform a η' r := by
  by_cases hr : r ≤ 0
  · rw [legendreTransform_of_nonpos hr]
  · push Not at hr
    exact intervalIntegral.integral_nonneg hr.le fun s _ ↦ derivInv_nonneg h s

theorem hasDerivAt_legendreTransform {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') (r : ℝ) :
    HasDerivAt (legendreTransform a η') (derivInv a η' r) r := by
  have hc := continuous_derivInv h
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter volume (nhds r)) hc.continuousAt

theorem continuous_legendreTransform {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') :
    Continuous (legendreTransform a η') :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_legendreTransform h r).continuousAt

theorem strictMonoOn_legendreTransform {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') :
    StrictMonoOn (legendreTransform a η') (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h12
  have hc := continuous_derivInv h
  have hadd : legendreTransform a η' r₁ + ∫ s in r₁..r₂, derivInv a η' s =
      legendreTransform a η' r₂ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 r₁) (hc.intervalIntegrable r₁ r₂)
  have hpos : 0 < ∫ s in r₁..r₂, derivInv a η' s :=
    intervalIntegral.integral_pos h12 hc.continuousOn
      (fun s _ ↦ derivInv_nonneg h s)
      ⟨r₂, right_mem_Icc.mpr h12.le, (derivInv_pos_iff h r₂).mpr (lt_of_le_of_lt hr₁ h12)⟩
  linarith

theorem legendreTransform_pos_iff {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') (r : ℝ) :
    0 < legendreTransform a η' r ↔ 0 < r := by
  refine ⟨fun hpos ↦ ?_, fun hpos ↦
    legendreTransform_zero a η' ▸ strictMonoOn_legendreTransform h self_mem_Ici hpos.le hpos⟩
  by_contra hle
  rw [legendreTransform_of_nonpos (not_lt.mp hle)] at hpos
  exact lt_irrefl 0 hpos

theorem isClassKInfty_legendreTransform {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') :
    ODE.IsClassKInf (legendreTransform a η') := by
  refine ⟨⟨(continuous_legendreTransform h).continuousOn, legendreTransform_zero a η',
    strictMonoOn_legendreTransform h⟩, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  have hc := continuous_derivInv h
  have hd1 : 0 < derivInv a η' 1 := (derivInv_pos_iff h 1).mpr zero_lt_one
  set r₀ := max 1 (1 + M / derivInv a η' 1)
  refine Filter.eventually_atTop.mpr ⟨r₀, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hsplit : legendreTransform a η' r =
      legendreTransform a η' 1 + ∫ s in (1 : ℝ)..r, derivInv a η' s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 r)).symm
  have hlow : ∫ _ in (1 : ℝ)..r, derivInv a η' 1 ≤ ∫ s in (1 : ℝ)..r, derivInv a η' s :=
    intervalIntegral.integral_mono_on hr1 intervalIntegrable_const (hc.intervalIntegrable 1 r)
      fun s hs ↦ (strictMonoOn_derivInv h).monotoneOn zero_le_one
        (le_trans zero_le_one hs.1) hs.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hmul : M ≤ (r - 1) * derivInv a η' 1 := by
    have hge : M / derivInv a η' 1 ≤ r - 1 := by
      linarith [le_trans (le_max_right (1 : ℝ) (1 + M / derivInv a η' 1)) hr]
    exact (div_le_iff₀ hd1).mp hge
  linarith [legendreTransform_nonneg h 1]

private theorem fenchelYoung_aux_le {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') {u r : ℝ} (hu : inDomain a u) (hr : 0 ≤ r) :
    η (derivInv a η' r) - derivInv a η' r * r ≤ η u - u * r := by
  set u₀ := derivInv a η' r
  have hu₀ : inDomain a u₀ := derivInv_inDomain h r
  have hη'u₀ : η' u₀ = r := apply_derivInv_eq h hr
  let φ : ℝ → ℝ := fun x ↦ η x - x * r
  have hcont_dom : ContinuousOn φ (ODE.classKInterval a) :=
    h.eta_classK.continuousOn.sub (continuousOn_id.mul continuousOn_const)
  have hderiv_pos : ∀ x : ℝ, 0 < x → (x : EReal) < a → HasDerivAt φ (η' x - r) x :=
    fun x hx0 hxa ↦ by
      simpa [φ] using (h.hasDerivAt_eta_of_pos hx0 hxa).fun_sub ((hasDerivAt_id' x).mul_const r)
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · have hsub : Icc u u₀ ⊆ ODE.classKInterval a := fun x hx ↦
      hu₀.mono (le_trans hu.1 hx.1) hx.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ η' x - r) hlt
      (hcont_dom.mono hsub) fun x (hx : x ∈ Ioo u u₀) ↦
        hderiv_pos x (lt_of_le_of_lt hu.1 hx.1) (hu₀.mono (le_trans hu.1 hx.1.le) hx.2.le).2
    have hc_dom : inDomain a c := hu₀.mono (le_trans hu.1 hc.1.le) hc.2.le
    have hη'c : η' c ≤ r := hη'u₀ ▸ h.deriv_classK.strictMonoOn.monotoneOn hc_dom hu₀ hc.2.le
    have hdiff_nonpos : φ u₀ - φ u ≤ 0 := by
      have : (φ u₀ - φ u) / (u₀ - u) ≤ 0 := hslope ▸ sub_nonpos.mpr hη'c
      exact ((div_nonpos_iff.mp this).resolve_left (fun hp ↦ by linarith [hp.2])).1
    linarith
  · exact le_rfl
  · have hsub : Icc u₀ u ⊆ ODE.classKInterval a := fun x hx ↦
      hu.mono (le_trans hu₀.1 hx.1) hx.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ η' x - r) hgt
      (hcont_dom.mono hsub) fun x (hx : x ∈ Ioo u₀ u) ↦
        hderiv_pos x (lt_of_le_of_lt hu₀.1 hx.1) (hu.mono (le_trans hu₀.1 hx.1.le) hx.2.le).2
    have hc_dom : inDomain a c := hu.mono (le_trans hu₀.1 hc.1.le) hc.2.le
    have hη'c : r ≤ η' c := hη'u₀ ▸ h.deriv_classK.strictMonoOn.monotoneOn hu₀ hc_dom hc.1.le
    have hdiff_nonneg : 0 ≤ φ u - φ u₀ := by
      have : 0 ≤ (φ u - φ u₀) / (u - u₀) := hslope ▸ sub_nonneg.mpr hη'c
      exact ((div_nonneg_iff.mp this).resolve_right (fun hn ↦ by linarith [hn.2])).1
    linarith

private theorem fenchelYoung_eq_derivInv {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') {r : ℝ} (hr : 0 ≤ r) :
    η (derivInv a η' r) + legendreTransform a η' r = derivInv a η' r * r := by
  let ψ : ℝ → ℝ := fun x ↦
    η (derivInv a η' x) + legendreTransform a η' x - derivInv a η' x * x
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, h.eta_classK.map_zero]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa [ψ] using hψ0
  have hc := continuous_derivInv h
  have hderiv_ψ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt ψ 0 x := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp (hc.continuousAt (x := x)) ε hε)
    have hrad : 0 < min (x / 2) δ := lt_min (half_pos hx0) hδ
    refine Filter.eventually_iff_exists_mem.mpr
      ⟨Ioo (-min (x / 2) δ) (min (x / 2) δ) \ {0},
        sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (neg_lt_zero.mpr hrad) hrad) {0}, ?_⟩
    intro t ht
    obtain ⟨⟨ht_low, ht_high⟩, ht_ne⟩ := ht
    have hmin1 : min (x / 2) δ ≤ x / 2 := min_le_left _ _
    have hmin2 : min (x / 2) δ ≤ δ := min_le_right _ _
    have hxt_pos : 0 < x + t := by linarith
    have hbound : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
        |ψ r₂ - ψ r₁| ≤ (derivInv a η' r₂ - derivInv a η' r₁) * (r₂ - r₁) := by
      intro r₁ r₂ hr₁ h12
      have hL : legendreTransform a η' r₁ + ∫ s in r₁..r₂, derivInv a η' s =
          legendreTransform a η' r₂ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 r₁) (hc.intervalIntegrable r₁ r₂)
      have hL_low : derivInv a η' r₁ * (r₂ - r₁) ≤ ∫ s in r₁..r₂, derivInv a η' s := by
        have := intervalIntegral.integral_mono_on (μ := volume) h12 intervalIntegrable_const
          (hc.intervalIntegrable r₁ r₂)
          fun s hs ↦ (strictMonoOn_derivInv h).monotoneOn hr₁ (le_trans hr₁ hs.1) hs.1
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
      have hL_high : ∫ s in r₁..r₂, derivInv a η' s ≤ derivInv a η' r₂ * (r₂ - r₁) := by
        have := intervalIntegral.integral_mono_on (μ := volume) h12 (hc.intervalIntegrable r₁ r₂)
          intervalIntegrable_const
          fun s hs ↦ (strictMonoOn_derivInv h).monotoneOn (le_trans hr₁ hs.1)
            (le_trans hr₁ (le_trans hs.1 hs.2)) hs.2
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
      have h1 := fenchelYoung_aux_le h (derivInv_inDomain h r₂) hr₁
      have h2 := fenchelYoung_aux_le h (derivInv_inDomain h r₁) (le_trans hr₁ h12)
      rw [abs_le]
      constructor <;> dsimp only [ψ] at * <;> linarith
    have hdist : dist (derivInv a η' (x + t)) (derivInv a η' x) < ε := by
      apply hball
      rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq] at hdist
    rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
    rcases lt_or_gt_of_ne ht_ne with htn | htp
    · have hb := hbound (x + t) x hxt_pos.le (by linarith)
      rw [abs_sub_comm]
      have ht_abs : |t| = -t := abs_of_neg htn
      have hdu : |derivInv a η' (x + t) - derivInv a η' x| =
          derivInv a η' x - derivInv a η' (x + t) := by
        rw [abs_of_nonpos (sub_nonpos.mpr
          ((strictMonoOn_derivInv h).monotoneOn hxt_pos.le hx0.le (by linarith)))]
        ring
      have hnt_pos : 0 < -t := by linarith
      rw [ht_abs]
      rw [hdu] at hdist
      calc (-t)⁻¹ * |ψ x - ψ (x + t)|
          ≤ (-t)⁻¹ * ((derivInv a η' x - derivInv a η' (x + t)) * (x - (x + t))) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hnt_pos.le)
        _ = derivInv a η' x - derivInv a η' (x + t) := by
            have : x - (x + t) = -t := by ring
            rw [this]
            field_simp [htn.ne]
        _ < ε := hdist
    · have hb := hbound x (x + t) hx0.le (by linarith)
      have ht_abs : |t| = t := abs_of_pos htp
      have hdu : |derivInv a η' (x + t) - derivInv a η' x| =
          derivInv a η' (x + t) - derivInv a η' x :=
        abs_of_nonneg (sub_nonneg.mpr
          ((strictMonoOn_derivInv h).monotoneOn hx0.le hxt_pos.le (by linarith)))
      rw [ht_abs]
      rw [hdu] at hdist
      calc t⁻¹ * |ψ (x + t) - ψ x|
          ≤ t⁻¹ * ((derivInv a η' (x + t) - derivInv a η' x) * (x + t - x)) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr htp.le)
        _ = derivInv a η' (x + t) - derivInv a η' x := by
            have : x + t - x = t := by ring
            rw [this]
            field_simp [htp.ne']
        _ < ε := hdist
  have hconst_Ioi : ∀ x ∈ Ioi (0 : ℝ), ψ x = ψ 1 := fun x hx ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy ↦ (hderiv_ψ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hderiv_ψ y hy).deriv) hx zero_lt_one
  have hcont_ψ : ContinuousOn ψ (Ici 0) :=
    ((h.eta_classK.continuousOn.comp (continuousOn_derivInv h)
      fun x _ ↦ derivInv_inDomain h x).add
      (continuous_legendreTransform h).continuousOn).sub
      ((continuousOn_derivInv h).mul continuousOn_id)
  have htend0 : Tendsto ψ (nhdsWithin 0 (Ioi 0)) (nhds (ψ 0)) :=
    (hcont_ψ 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have htend1 : Tendsto ψ (nhdsWithin 0 (Ioi 0)) (nhds (ψ 1)) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst_Ioi x hx).symm)
  have hψ1 : ψ 1 = 0 := (tendsto_nhds_unique htend1 htend0).trans hψ0
  have hψr : ψ r = 0 := (hconst_Ioi r hr_pos).trans hψ1
  dsimp only [ψ] at hψr
  linarith

/-- **Fenchel–Young inequality**: for every `u ∈ [0, a)` and `r ≥ 0`,
`u * r ≤ η u + ℓη r`. -/
theorem fenchelYoung_le {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    {u r : ℝ} (hu : inDomain a u) (hr : 0 ≤ r) :
    u * r ≤ η u + legendreTransform a η' r := by
  have h1 := fenchelYoung_aux_le h hu hr
  have h2 := fenchelYoung_eq_derivInv h hr
  linarith

/-- **Fenchel–Young equality characterization**: for `u ∈ [0, a)` and `r ≥ 0`,
`u * r = η u + ℓη r` if and only if `u = (η')⁻¹(r)`. -/
theorem fenchelYoung_eq_iff {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    {u r : ℝ} (hu : inDomain a u) (hr : 0 ≤ r) :
    u * r = η u + legendreTransform a η' r ↔ u = derivInv a η' r := by
  refine ⟨fun heq ↦ ?_, fun hu_eq ↦ ?_⟩
  · by_contra hne
    set u₀ := derivInv a η' r
    have hu₀ : inDomain a u₀ := derivInv_inDomain h r
    have hη'u₀ : η' u₀ = r := apply_derivInv_eq h hr
    let φ : ℝ → ℝ := fun x ↦ η x - x * r
    have hcont_dom : ContinuousOn φ (ODE.classKInterval a) :=
      h.eta_classK.continuousOn.sub (continuousOn_id.mul continuousOn_const)
    have hderiv_pos : ∀ x : ℝ, 0 < x → (x : EReal) < a → HasDerivAt φ (η' x - r) x :=
      fun x hx0 hxa ↦ by
        simpa [φ] using (h.hasDerivAt_eta_of_pos hx0 hxa).fun_sub ((hasDerivAt_id' x).mul_const r)
    have hstrict : φ u₀ < φ u := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Icc u u₀ ⊆ ODE.classKInterval a := fun x hx ↦
          hu₀.mono (le_trans hu.1 hx.1) hx.2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ η' x - r) hlt
          (hcont_dom.mono hsub) fun x (hx : x ∈ Ioo u u₀) ↦
            hderiv_pos x (lt_of_le_of_lt hu.1 hx.1) (hu₀.mono (le_trans hu.1 hx.1.le) hx.2.le).2
        have hc_dom : inDomain a c := hu₀.mono (le_trans hu.1 hc.1.le) hc.2.le
        have hη'c : η' c < r := hη'u₀ ▸ h.deriv_classK.strictMonoOn hc_dom hu₀ hc.2
        have hdiff_neg : φ u₀ - φ u < 0 := by
          have : (φ u₀ - φ u) / (u₀ - u) < 0 := hslope ▸ sub_neg.mpr hη'c
          exact ((div_neg_iff.mp this).resolve_left (fun hp ↦ by linarith [hp.2])).1
        linarith
      · have hsub : Icc u₀ u ⊆ ODE.classKInterval a := fun x hx ↦
          hu.mono (le_trans hu₀.1 hx.1) hx.2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ η' x - r) hgt
          (hcont_dom.mono hsub) fun x (hx : x ∈ Ioo u₀ u) ↦
            hderiv_pos x (lt_of_le_of_lt hu₀.1 hx.1) (hu.mono (le_trans hu₀.1 hx.1.le) hx.2.le).2
        have hc_dom : inDomain a c := hu.mono (le_trans hu₀.1 hc.1.le) hc.2.le
        have hη'c : r < η' c := hη'u₀ ▸ h.deriv_classK.strictMonoOn hu₀ hc_dom hc.1
        have hdiff_pos : 0 < φ u - φ u₀ := by
          have : 0 < (φ u - φ u₀) / (u - u₀) := hslope ▸ sub_pos.mpr hη'c
          exact ((div_pos_iff.mp this).resolve_right (fun hn ↦ by linarith [hn.2])).1
        linarith
    have h2 := fenchelYoung_eq_derivInv h hr
    dsimp only [φ, u₀] at hstrict
    linarith
  · rw [hu_eq]
    exact (fenchelYoung_eq_derivInv h hr).symm

/-- Bridge between `legendreTransform a η' r` and the canonical extended-real Legendre–Fenchel
conjugate `TauCeti.fenchelConjugate` of `η` extended by `⊤` outside `ODE.classKInterval a`. -/
theorem legendreTransform_eq_fenchelConjugate {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') {r : ℝ} (hr : 0 ≤ r) :
    let _ := Classical.propDecidable
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun u ↦ if u ∈ ODE.classKInterval a then (η u : EReal) else ⊤) r =
      (legendreTransform a η' r : EReal) := by
  let _ := Classical.propDecidable
  let f : ℝ → EReal := fun u ↦ if u ∈ ODE.classKInterval a then (η u : EReal) else ⊤
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun u ↦ ?_
    change ((LinearMap.mul ℝ ℝ) u r : EReal) - f u ≤ (legendreTransform a η' r : EReal)
    by_cases hu : u ∈ ODE.classKInterval a
    · have hf_eq : f u = (η u : EReal) := ite_eq_left hu
      rw [hf_eq, LinearMap.mul_apply']
      have hfy : u * r - η u ≤ legendreTransform a η' r := by
        linarith [fenchelYoung_le h hu hr]
      simpa [← EReal.coe_mul, ← EReal.coe_sub] using EReal.coe_le_coe_iff.mpr hfy
    · have hf_eq : f u = ⊤ := ite_eq_right hu
      rw [hf_eq]
      simp
  · set u₀ := derivInv a η' r
    have hu₀ : u₀ ∈ ODE.classKInterval a := derivInv_inDomain h r
    have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) f u₀ r
    have heq : u₀ * r - η u₀ = legendreTransform a η' r := by
      linarith [(fenchelYoung_eq_iff h hu₀ hr).mpr rfl]
    have hlhs : ((LinearMap.mul ℝ ℝ) u₀ r : EReal) - f u₀ = (legendreTransform a η' r : EReal) := by
      have hf_eq : f u₀ = (η u₀ : EReal) := ite_eq_left hu₀
      rw [hf_eq, LinearMap.mul_apply', ← EReal.coe_sub, heq]
    exact hlhs ▸ hsub

/-! ### Normalized Quotient $\ell\eta(r)/r$ -/

/-- Normalized Legendre–Fenchel quotient $\ell\eta(r) / r$, continuously extended by `0`
at `r ≤ 0`. -/
noncomputable def legendreQuot (a : EReal) (η' : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else legendreTransform a η' r / r

theorem legendreQuot_def (a : EReal) (η' : ℝ → ℝ) (r : ℝ) :
    legendreQuot a η' r = if r ≤ 0 then 0 else legendreTransform a η' r / r :=
  rfl

@[simp]
theorem legendreQuot_of_nonpos {a : EReal} {η' : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) :
    legendreQuot a η' r = 0 :=
  ite_eq_left hr

theorem legendreQuot_zero (a : EReal) (η' : ℝ → ℝ) :
    legendreQuot a η' 0 = 0 :=
  legendreQuot_of_nonpos le_rfl

theorem legendreQuot_of_pos {a : EReal} {η' : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    legendreQuot a η' r = legendreTransform a η' r / r :=
  ite_eq_right (not_le.mpr hr)

theorem legendreQuot_nonneg {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    (r : ℝ) : 0 ≤ legendreQuot a η' r := by
  by_cases hr : r ≤ 0
  · rw [legendreQuot_of_nonpos hr]
  · push Not at hr
    rw [legendreQuot_of_pos hr]
    exact div_nonneg (legendreTransform_nonneg h r) hr.le

theorem legendreQuot_pos_iff {a : EReal} {η η' : ℝ → ℝ} (h : AdmissibleCostPenalty a η η')
    (r : ℝ) : 0 < legendreQuot a η' r ↔ 0 < r := by
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hle
    rw [legendreQuot_of_nonpos (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  · rw [legendreQuot_of_pos hpos]
    exact div_pos ((legendreTransform_pos_iff h r).mpr hpos) hpos

theorem legendreQuot_le_derivInv {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') {r : ℝ} (hr : 0 ≤ r) :
    legendreQuot a η' r ≤ derivInv a η' r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [legendreQuot_of_pos hpos, div_le_iff₀ hpos, legendreTransform_def]
    have hc := continuous_derivInv h
    have hint : ∫ s in (0 : ℝ)..r, derivInv a η' s ≤ ∫ _ in (0 : ℝ)..r, derivInv a η' r :=
      intervalIntegral.integral_mono_on hpos.le
        (hc.intervalIntegrable 0 r) intervalIntegrable_const
        fun s hs ↦ (strictMonoOn_derivInv h).monotoneOn hs.1 hpos.le hs.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hint

theorem mul_legendreQuot_eq (a : EReal) (η' : ℝ → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    r * legendreQuot a η' r = legendreTransform a η' r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [legendreQuot_of_pos hpos, mul_div_cancel₀ _ hpos.ne']

theorem continuous_legendreQuot {a : EReal} {η η' : ℝ → ℝ}
    (h : AdmissibleCostPenalty a η η') :
    Continuous (legendreQuot a η') := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hev : legendreQuot a η' =ᶠ[nhds r] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ legendreQuot_of_nonpos (le_of_lt hx)
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, legendreQuot_zero]
    have hc0 : Tendsto (derivInv a η') (nhds 0) (nhds 0) := by
      have h0 := (continuous_derivInv h).continuousAt (x := 0)
      rwa [ContinuousAt, derivInv_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc0
      (legendreQuot_nonneg h) fun x ↦ ?_
    by_cases hx : 0 ≤ x
    · exact legendreQuot_le_derivInv h hx
    · rw [legendreQuot_of_nonpos (le_of_not_ge hx), derivInv_of_nonpos (le_of_not_ge hx)]
  · have hev : legendreQuot a η' =ᶠ[nhds r] fun x ↦ legendreTransform a η' x / x :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ legendreQuot_of_pos hx
    exact ((continuous_legendreTransform h).continuousAt.div continuousAt_id hgt.ne').congr
      hev.symm

end Papers.arxiv_2509_25563
