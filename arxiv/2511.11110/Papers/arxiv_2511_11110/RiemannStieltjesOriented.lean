module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.RiemannStieltjesIBP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented Multiple Riemann-Stieltjes Integrals, Young IBP, and Uniform Sums

This module develops oriented multi-parameter Riemann-Stieltjes integrals over arbitrary endpoint
pairs `s t : Fin N → ℝ` (via `orientationSign`, `s ⊓ t`, and `s ⊔ t`) under standard Lean
axioms. It establishes oriented integration by parts, exponential-integrand existence, uniform-grid
Riemann-sum convergence, and single-coordinate orientation reversal.

## Main declarations

* `Papers.arxiv_2511_11110.HasOrientedSubRSIntegral`,
  `Papers.arxiv_2511_11110.HasOrientedRSIntegral`,
  `Papers.arxiv_2511_11110.subRSIntegral`, `Papers.arxiv_2511_11110.rsIntegral`, and
  `Papers.arxiv_2511_11110.cornerSubRSIntegral`: oriented multi-parameter Riemann-Stieltjes
  integrability predicates and integral values over arbitrary endpoint pairs `s` and `t`.
* `Papers.arxiv_2511_11110.hasOrientedSubRSIntegral_by_parts`,
  `Papers.arxiv_2511_11110.hasOrientedRSIntegral_by_parts`,
  `Papers.arxiv_2511_11110.exists_hasOrientedRSIntegral_exp_linear`, and
  `Papers.arxiv_2511_11110.rsIntegral_exp_linear_by_parts`: oriented Young integration by
  parts and existence of `∫_s^t exp(Θ · u) dG(u)` for every continuous function `G`.
* `Papers.arxiv_2511_11110.uniformGridPartition`,
  `Papers.arxiv_2511_11110.uniformOrientedRSSum`,
  `Papers.arxiv_2511_11110.tendsto_uniformOrientedRSSum`, and
  `Papers.arxiv_2511_11110.hasOrientedRSIntegral_swap_coord`: convergence of uniform grid
  Riemann-Stieltjes sums to `rsIntegral g f s t` and single-coordinate orientation swap.

## Source correspondence

* Remark 2.10 (`\label{rem:extension}`, `versio6.tex`, lines 212–216):
  `HasOrientedSubRSIntegral`, `HasOrientedRSIntegral`, `subRSIntegral`, `rsIntegral`,
  `hasOrientedRSIntegral_swap_coord`.
* Lemma 2.20 (`\label{lemma:ipp}`, lines 354–370): `hasOrientedSubRSIntegral_by_parts`,
  `hasOrientedRSIntegral_by_parts`.
* Remark 2.28 (`\label{rem:existence}`, lines 457–463):
  `exists_hasOrientedRSIntegral_exp_linear`, `rsIntegral_exp_linear_by_parts`.
* Section 4 Riemann-sum limit (`versio6.tex`, line 1052): `tendsto_uniformOrientedRSSum`.
-/

public section

open scoped ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2511_11110

section OrientedIntegrals

variable {N : ℕ}

/-- Oriented sub-grid Riemann-Stieltjes integrability along `v` with anchor `z` over arbitrary
endpoints `s, t : Fin N → ℝ`: equals `g z * f z` when `v = ∅`, and otherwise
`orientationSign v s t * I` equals the restricted integral over `[s ⊓ t, s ⊔ t]`. -/
def HasOrientedSubRSIntegral (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) (I : ℝ) : Prop :=
  if v = ∅ then I = g z * f z
  else HasSubRestrictedRSIntegral v g f (s ⊓ t) (s ⊔ t) z (orientationSign v s t * I)

/-- Full `N`-dimensional oriented Riemann-Stieltjes integrability over arbitrary endpoints
`s, t : Fin N → ℝ`. -/
def HasOrientedRSIntegral (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (I : ℝ) : Prop :=
  HasOrientedSubRSIntegral Finset.univ g f s t t I

/-- Canonical value of the oriented sub-grid Riemann-Stieltjes integral (`0` if non-integrable).
-/
noncomputable def subRSIntegral (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) : ℝ :=
  by classical
     exact if h : ∃ I, HasOrientedSubRSIntegral v g f s t z I then Classical.choose h else 0

/-- Canonical value of the full `N`-dimensional oriented Riemann-Stieltjes integral
`∫_s^t g(r) df(r)` (`0` if non-integrable). -/
noncomputable def rsIntegral (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : ℝ :=
  subRSIntegral Finset.univ g f s t t

/-- Canonical value of the corner-anchored sub-grid oriented Riemann-Stieltjes integral along `v`
with complementary coordinates fixed at `coordSplice w s t`. -/
noncomputable def cornerSubRSIntegral (v w : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) : ℝ :=
  subRSIntegral v g f s t (coordSplice w s t)

theorem hasOrientedSubRSIntegral_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) (I : ℝ) :
    HasOrientedSubRSIntegral v g f s t z I =
      if v = ∅ then I = g z * f z
      else HasSubRestrictedRSIntegral v g f (s ⊓ t) (s ⊔ t) z (orientationSign v s t * I) := by
  rfl

theorem hasOrientedRSIntegral_def (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (I : ℝ) :
    HasOrientedRSIntegral g f s t I = HasOrientedSubRSIntegral Finset.univ g f s t t I := by
  rfl

theorem subRSIntegral_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subRSIntegral v g f s t z =
      by classical exact if h : ∃ I, HasOrientedSubRSIntegral v g f s t z I then
        Classical.choose h else 0 := by
  rfl

theorem rsIntegral_def (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rsIntegral g f s t = subRSIntegral Finset.univ g f s t t := by
  rfl

theorem cornerSubRSIntegral_def (v w : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) :
    cornerSubRSIntegral v w g f s t = subRSIntegral v g f s t (coordSplice w s t) := by
  rfl

@[simp, grind =]
theorem hasOrientedSubRSIntegral_empty_iff {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    {I : ℝ} : HasOrientedSubRSIntegral ∅ g f s t z I ↔ I = g z * f z := by
  simp [HasOrientedSubRSIntegral]

theorem hasOrientedSubRSIntegral_of_nonempty_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ} :
    HasOrientedSubRSIntegral v g f s t z I ↔
      HasSubRestrictedRSIntegral v g f (s ⊓ t) (s ⊔ t) z (orientationSign v s t * I) := by
  simp [HasOrientedSubRSIntegral, hv.ne_empty]

theorem hasOrientedSubRSIntegral_iff_mul {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} :
    HasOrientedSubRSIntegral v g f s t z I ↔
      HasSubRestrictedRSIntegral v g f (s ⊓ t) (s ⊔ t) z (orientationSign v s t * I) := by
  by_cases hv : v = ∅
  · subst hv; simp
  · exact hasOrientedSubRSIntegral_of_nonempty_iff (Finset.nonempty_iff_ne_empty.mpr hv)

theorem hasOrientedSubRSIntegral_of_le_iff {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} (hst : ∀ m ∈ v, s m ≤ t m) {I : ℝ} :
    HasOrientedSubRSIntegral v g f s t z I ↔ HasSubRestrictedRSIntegral v g f s t z I := by
  by_cases hv : v = ∅
  · subst hv; simp
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv_ne,
      orientationSign_of_le hst, one_mul]
    refine ⟨fun h ↦ h.congr_box hv_ne (fun m hm ↦ inf_eq_left.mpr (hst m hm))
        (fun m hm ↦ sup_eq_right.mpr (hst m hm)) (fun _ _ ↦ rfl),
      fun h ↦ h.congr_box hv_ne (fun m hm ↦ (inf_eq_left.mpr (hst m hm)).symm)
        (fun m hm ↦ (sup_eq_right.mpr (hst m hm)).symm) (fun _ _ ↦ rfl)⟩

theorem hasOrientedRSIntegral_of_le_iff {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hst : ∀ m, s m ≤ t m) {I : ℝ} :
    HasOrientedRSIntegral g f s t I ↔ HasRestrictedRSIntegral g f s t I := by
  rw [hasOrientedRSIntegral_def, hasRestrictedRSIntegral_def]
  exact hasOrientedSubRSIntegral_of_le_iff (fun m _ ↦ hst m)

theorem HasSubRestrictedRSIntegral.to_oriented {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (hst : ∀ m ∈ v, s m ≤ t m)
    (h : HasSubRestrictedRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v g f s t z I :=
  (hasOrientedSubRSIntegral_of_le_iff hst).mpr h

theorem HasSubUnrestrictedRSIntegral.to_oriented {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (hst : ∀ m ∈ v, s m ≤ t m)
    (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v g f s t z I :=
  h.to_restricted.to_oriented hst

theorem HasUnrestrictedRSIntegral.to_oriented {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I : ℝ}
    (hst : ∀ m, s m ≤ t m) (h : HasUnrestrictedRSIntegral g f s t I) :
    HasOrientedRSIntegral g f s t I := by
  rw [hasOrientedRSIntegral_of_le_iff hst]
  exact h.to_restricted

theorem HasOrientedSubRSIntegral.unique {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedSubRSIntegral v g f s t z I₁)
    (h₂ : HasOrientedSubRSIntegral v g f s t z I₂) : I₁ = I₂ := by
  rw [hasOrientedSubRSIntegral_iff_mul] at h₁ h₂
  have hmul := h₁.unique h₂
  have h1 := congrArg (orientationSign v s t * ·) hmul
  simpa [← mul_assoc, orientationSign_mul_self] using h1

theorem HasOrientedRSIntegral.unique {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedRSIntegral g f s t I₁) (h₂ : HasOrientedRSIntegral g f s t I₂) : I₁ = I₂ :=
  HasOrientedSubRSIntegral.unique h₁ h₂

theorem HasOrientedSubRSIntegral.subRSIntegral_eq {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasOrientedSubRSIntegral v g f s t z I) :
    subRSIntegral v g f s t z = I := by
  classical
  have hex : ∃ I', HasOrientedSubRSIntegral v g f s t z I' := ⟨I, h⟩
  change (if h' : ∃ I', HasOrientedSubRSIntegral v g f s t z I' then Classical.choose h' else 0) = I
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique h

theorem hasOrientedSubRSIntegral_subRSIntegral {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} (h : ∃ I, HasOrientedSubRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v g f s t z (subRSIntegral v g f s t z) := by
  classical
  change HasOrientedSubRSIntegral v g f s t z
    (if h' : ∃ I, HasOrientedSubRSIntegral v g f s t z I then Classical.choose h' else 0)
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem HasOrientedRSIntegral.rsIntegral_eq {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I : ℝ}
    (h : HasOrientedRSIntegral g f s t I) : rsIntegral g f s t = I :=
  HasOrientedSubRSIntegral.subRSIntegral_eq h

theorem hasOrientedRSIntegral_rsIntegral {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (h : ∃ I, HasOrientedRSIntegral g f s t I) :
    HasOrientedRSIntegral g f s t (rsIntegral g f s t) :=
  hasOrientedSubRSIntegral_subRSIntegral h

theorem subRSIntegral_empty (g f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subRSIntegral ∅ g f s t z = g z * f z :=
  (hasOrientedSubRSIntegral_empty_iff.mpr rfl).subRSIntegral_eq

theorem HasOrientedSubRSIntegral.congr_anchor {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z₁ z₂ : Fin N → ℝ} {I : ℝ} (hz : ∀ i ∉ v, z₁ i = z₂ i)
    (h : HasOrientedSubRSIntegral v g f s t z₁ I) :
    HasOrientedSubRSIntegral v g f s t z₂ I := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasOrientedSubRSIntegral_empty_iff] at h ⊢
    have hzeq : z₁ = z₂ := funext fun i ↦ hz i (Finset.notMem_empty i)
    subst hzeq; exact h
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv_ne] at h ⊢
    exact h.congr_box hv_ne (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hz

theorem subRSIntegral_congr_anchor {v : Finset (Fin N)} (g f : (Fin N → ℝ) → ℝ)
    {s t z₁ z₂ : Fin N → ℝ} (hz : ∀ i ∉ v, z₁ i = z₂ i) :
    subRSIntegral v g f s t z₁ = subRSIntegral v g f s t z₂ := by
  classical
  by_cases h : ∃ I, HasOrientedSubRSIntegral v g f s t z₁ I
  · obtain ⟨I, hI⟩ := h
    rw [hI.subRSIntegral_eq, (hI.congr_anchor hz).subRSIntegral_eq]
  · have h2 : ¬ ∃ I, HasOrientedSubRSIntegral v g f s t z₂ I := fun ⟨I, hI⟩ ↦
      h ⟨I, hI.congr_anchor (fun i hi ↦ (hz i hi).symm)⟩
    change (if h' : ∃ I, HasOrientedSubRSIntegral v g f s t z₁ I then
        Classical.choose h' else 0) =
      if h' : ∃ I, HasOrientedSubRSIntegral v g f s t z₂ I then Classical.choose h' else 0
    simp only [h, h2, ↓reduceDIte]

theorem HasOrientedSubRSIntegral.of_eq {v : Finset (Fin N)} (hv : v.Nonempty)
    (g f : (Fin N → ℝ) → ℝ) {s t z : Fin N → ℝ} (hdeg : ∃ m ∈ v, s m = t m) :
    HasOrientedSubRSIntegral v g f s t z 0 := by
  rw [hasOrientedSubRSIntegral_of_nonempty_iff hv, mul_zero]
  obtain ⟨m, hm, hst⟩ := hdeg
  refine (hasSubRestrictedRSIntegral_of_eq_iff hv (fun _ _ ↦ inf_le_sup)
    ⟨m, hm, by simp [hst]⟩).mpr rfl

theorem hasOrientedRSIntegral_of_eq {N : ℕ} (hN : 0 < N) (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (hdeg : ∃ m, s m = t m) :
    HasOrientedRSIntegral g f s t 0 :=
  HasOrientedSubRSIntegral.of_eq ⟨⟨0, hN⟩, Finset.mem_univ _⟩ g f
    (let ⟨m, hm⟩ := hdeg; ⟨m, Finset.mem_univ m, hm⟩)

theorem subRSIntegral_eq_zero_of_eq {v : Finset (Fin N)} (hv : v.Nonempty)
    (g f : (Fin N → ℝ) → ℝ) {s t z : Fin N → ℝ} (hdeg : ∃ m ∈ v, s m = t m) :
    subRSIntegral v g f s t z = 0 :=
  (HasOrientedSubRSIntegral.of_eq hv g f hdeg).subRSIntegral_eq

theorem rsIntegral_eq_zero_of_eq {N : ℕ} (hN : 0 < N) (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (hdeg : ∃ m, s m = t m) : rsIntegral g f s t = 0 :=
  (hasOrientedRSIntegral_of_eq hN g f hdeg).rsIntegral_eq

theorem HasOrientedSubRSIntegral.zero_of_indep {v : Finset (Fin N)} {j : Fin N} (hj : j ∈ v)
    (g : (Fin N → ℝ) → ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ∀ x c, f (Function.update x j c) = f x) (s t z : Fin N → ℝ) :
    HasOrientedSubRSIntegral v g f s t z 0 := by
  rw [hasOrientedSubRSIntegral_of_nonempty_iff ⟨j, hj⟩, mul_zero]
  exact hasSubRestrictedRSIntegral_zero_of_indep hj g hf z fun _ _ ↦ inf_le_sup

theorem hasOrientedRSIntegral_zero_of_indep (j : Fin N) (g : (Fin N → ℝ) → ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ∀ x c, f (Function.update x j c) = f x) (s t : Fin N → ℝ) :
    HasOrientedRSIntegral g f s t 0 :=
  HasOrientedSubRSIntegral.zero_of_indep (Finset.mem_univ j) g hf s t t

theorem rsIntegral_eq_zero_of_indep (j : Fin N) (g : (Fin N → ℝ) → ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ∀ x c, f (Function.update x j c) = f x) (s t : Fin N → ℝ) :
    rsIntegral g f s t = 0 :=
  (hasOrientedRSIntegral_zero_of_indep j g hf s t).rsIntegral_eq

theorem hasOrientedSubRSIntegral_one (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) :
    HasOrientedSubRSIntegral v (fun _ ↦ 1) f s t z (subRectIncrement v f s t z) := by
  by_cases hv : v = ∅
  · subst hv; simp
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv_ne]
    have hinc : orientationSign v s t * subRectIncrement v f s t z =
        subRectIncrement v f (s ⊓ t) (s ⊔ t) z := by
      rw [subRectIncrement_eq_orientationSign_mul_inf_sup, ← mul_assoc,
        orientationSign_mul_self, one_mul]
    rw [hinc]
    exact hasSubRestrictedRSIntegral_one v f z fun _ _ ↦ inf_le_sup

theorem hasOrientedRSIntegral_one (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    HasOrientedRSIntegral (fun _ ↦ 1) f s t (rectIncrement f s t) := by
  simpa [HasOrientedRSIntegral] using hasOrientedSubRSIntegral_one Finset.univ f s t t

theorem hasOrientedSubRSIntegral_const (v : Finset (Fin N)) (c : ℝ) (f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) :
    HasOrientedSubRSIntegral v (fun _ ↦ c) f s t z (c * subRectIncrement v f s t z) := by
  by_cases hv : v = ∅
  · subst hv; simp
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv_ne]
    have hinc : orientationSign v s t * (c * subRectIncrement v f s t z) =
        c * subRectIncrement v f (s ⊓ t) (s ⊔ t) z := by
      rw [subRectIncrement_eq_orientationSign_mul_inf_sup]
      calc
        orientationSign v s t * (c * (orientationSign v s t *
            subRectIncrement v f (s ⊓ t) (s ⊔ t) z)) =
            c * ((orientationSign v s t * orientationSign v s t) *
              subRectIncrement v f (s ⊓ t) (s ⊔ t) z) := by ring
        _ = c * subRectIncrement v f (s ⊓ t) (s ⊔ t) z := by
          rw [orientationSign_mul_self, one_mul]
    rw [hinc]
    have h1 := (hasSubRestrictedRSIntegral_one v f z (s := s ⊓ t) (t := s ⊔ t)
      (fun _ _ ↦ inf_le_sup)).const_mul_left c
    simpa only [mul_one] using h1

theorem hasOrientedRSIntegral_const (c : ℝ) (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    HasOrientedRSIntegral (fun _ ↦ c) f s t (c * rectIncrement f s t) := by
  simpa [HasOrientedRSIntegral] using hasOrientedSubRSIntegral_const Finset.univ c f s t t

theorem HasOrientedSubRSIntegral.const_mul_left {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (c : ℝ) (h : HasOrientedSubRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v (fun x ↦ c * g x) f s t z (c * I) := by
  rw [hasOrientedSubRSIntegral_iff_mul] at h ⊢
  rw [mul_left_comm]
  exact h.const_mul_left c

theorem HasOrientedSubRSIntegral.add_left {v : Finset (Fin N)} {g₁ g₂ f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedSubRSIntegral v g₁ f s t z I₁)
    (h₂ : HasOrientedSubRSIntegral v g₂ f s t z I₂) :
    HasOrientedSubRSIntegral v (fun x ↦ g₁ x + g₂ x) f s t z (I₁ + I₂) := by
  rw [hasOrientedSubRSIntegral_iff_mul] at h₁ h₂ ⊢
  rw [mul_add]
  exact h₁.add_left h₂

theorem HasOrientedSubRSIntegral.neg_left {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasOrientedSubRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v (fun x ↦ -g x) f s t z (-I) := by
  simpa using h.const_mul_left (-1)

theorem HasOrientedSubRSIntegral.sub_left {v : Finset (Fin N)} {g₁ g₂ f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedSubRSIntegral v g₁ f s t z I₁)
    (h₂ : HasOrientedSubRSIntegral v g₂ f s t z I₂) :
    HasOrientedSubRSIntegral v (fun x ↦ g₁ x - g₂ x) f s t z (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_left h₂.neg_left

theorem HasOrientedSubRSIntegral.const_mul_right {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (c : ℝ) (h : HasOrientedSubRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v g (fun x ↦ c * f x) s t z (c * I) := by
  rw [hasOrientedSubRSIntegral_iff_mul] at h ⊢
  rw [mul_left_comm]
  exact h.const_mul_right c

theorem HasOrientedSubRSIntegral.add_right {v : Finset (Fin N)} {g f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedSubRSIntegral v g f₁ s t z I₁)
    (h₂ : HasOrientedSubRSIntegral v g f₂ s t z I₂) :
    HasOrientedSubRSIntegral v g (fun x ↦ f₁ x + f₂ x) s t z (I₁ + I₂) := by
  rw [hasOrientedSubRSIntegral_iff_mul] at h₁ h₂ ⊢
  rw [mul_add]
  exact h₁.add_right h₂

theorem HasOrientedSubRSIntegral.neg_right {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasOrientedSubRSIntegral v g f s t z I) :
    HasOrientedSubRSIntegral v g (fun x ↦ -f x) s t z (-I) := by
  simpa using h.const_mul_right (-1)

theorem HasOrientedSubRSIntegral.sub_right {v : Finset (Fin N)} {g f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedSubRSIntegral v g f₁ s t z I₁)
    (h₂ : HasOrientedSubRSIntegral v g f₂ s t z I₂) :
    HasOrientedSubRSIntegral v g (fun x ↦ f₁ x - f₂ x) s t z (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_right h₂.neg_right

theorem HasOrientedRSIntegral.const_mul_left {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I : ℝ}
    (c : ℝ) (h : HasOrientedRSIntegral g f s t I) :
    HasOrientedRSIntegral (fun x ↦ c * g x) f s t (c * I) :=
  HasOrientedSubRSIntegral.const_mul_left c h

theorem HasOrientedRSIntegral.add_left {g₁ g₂ f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedRSIntegral g₁ f s t I₁) (h₂ : HasOrientedRSIntegral g₂ f s t I₂) :
    HasOrientedRSIntegral (fun x ↦ g₁ x + g₂ x) f s t (I₁ + I₂) :=
  HasOrientedSubRSIntegral.add_left h₁ h₂

theorem HasOrientedRSIntegral.sub_left {g₁ g₂ f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedRSIntegral g₁ f s t I₁) (h₂ : HasOrientedRSIntegral g₂ f s t I₂) :
    HasOrientedRSIntegral (fun x ↦ g₁ x - g₂ x) f s t (I₁ - I₂) :=
  HasOrientedSubRSIntegral.sub_left h₁ h₂

theorem HasOrientedRSIntegral.const_mul_right {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I : ℝ}
    (c : ℝ) (h : HasOrientedRSIntegral g f s t I) :
    HasOrientedRSIntegral g (fun x ↦ c * f x) s t (c * I) :=
  HasOrientedSubRSIntegral.const_mul_right c h

theorem HasOrientedRSIntegral.add_right {g f₁ f₂ : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedRSIntegral g f₁ s t I₁) (h₂ : HasOrientedRSIntegral g f₂ s t I₂) :
    HasOrientedRSIntegral g (fun x ↦ f₁ x + f₂ x) s t (I₁ + I₂) :=
  HasOrientedSubRSIntegral.add_right h₁ h₂

theorem HasOrientedRSIntegral.sub_right {g f₁ f₂ : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasOrientedRSIntegral g f₁ s t I₁) (h₂ : HasOrientedRSIntegral g f₂ s t I₂) :
    HasOrientedRSIntegral g (fun x ↦ f₁ x - f₂ x) s t (I₁ - I₂) :=
  HasOrientedSubRSIntegral.sub_right h₁ h₂

theorem rsIntegral_const_mul_right {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (c : ℝ)
    (h : ∃ I, HasOrientedRSIntegral g f s t I) :
    rsIntegral g (fun x ↦ c * f x) s t = c * rsIntegral g f s t :=
  ((hasOrientedRSIntegral_rsIntegral h).const_mul_right c).rsIntegral_eq

theorem rsIntegral_add_right {g f₁ f₂ : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (h₁ : ∃ I₁, HasOrientedRSIntegral g f₁ s t I₁)
    (h₂ : ∃ I₂, HasOrientedRSIntegral g f₂ s t I₂) :
    rsIntegral g (fun x ↦ f₁ x + f₂ x) s t = rsIntegral g f₁ s t + rsIntegral g f₂ s t :=
  ((hasOrientedRSIntegral_rsIntegral h₁).add_right
    (hasOrientedRSIntegral_rsIntegral h₂)).rsIntegral_eq

theorem rsIntegral_sub_right {g f₁ f₂ : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (h₁ : ∃ I₁, HasOrientedRSIntegral g f₁ s t I₁)
    (h₂ : ∃ I₂, HasOrientedRSIntegral g f₂ s t I₂) :
    rsIntegral g (fun x ↦ f₁ x - f₂ x) s t = rsIntegral g f₁ s t - rsIntegral g f₂ s t :=
  ((hasOrientedRSIntegral_rsIntegral h₁).sub_right
    (hasOrientedRSIntegral_rsIntegral h₂)).rsIntegral_eq

theorem rsIntegral_const_mul_left {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (c : ℝ)
    (h : ∃ I, HasOrientedRSIntegral g f s t I) :
    rsIntegral (fun x ↦ c * g x) f s t = c * rsIntegral g f s t :=
  ((hasOrientedRSIntegral_rsIntegral h).const_mul_left c).rsIntegral_eq

theorem rsIntegral_add_left {g₁ g₂ f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (h₁ : ∃ I₁, HasOrientedRSIntegral g₁ f s t I₁)
    (h₂ : ∃ I₂, HasOrientedRSIntegral g₂ f s t I₂) :
    rsIntegral (fun x ↦ g₁ x + g₂ x) f s t = rsIntegral g₁ f s t + rsIntegral g₂ f s t :=
  ((hasOrientedRSIntegral_rsIntegral h₁).add_left
    (hasOrientedRSIntegral_rsIntegral h₂)).rsIntegral_eq

theorem rsIntegral_sub_left {g₁ g₂ f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (h₁ : ∃ I₁, HasOrientedRSIntegral g₁ f s t I₁)
    (h₂ : ∃ I₂, HasOrientedRSIntegral g₂ f s t I₂) :
    rsIntegral (fun x ↦ g₁ x - g₂ x) f s t = rsIntegral g₁ f s t - rsIntegral g₂ f s t :=
  ((hasOrientedRSIntegral_rsIntegral h₁).sub_left
    (hasOrientedRSIntegral_rsIntegral h₂)).rsIntegral_eq

theorem exists_hasOrientedSubRSIntegral_of_continuousOn_of_memSubBV {v : Finset (Fin N)}
    (hv : v.Nonempty) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t))) (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t))
    (hf : MemSubBV v f (s ⊓ t) (s ⊔ t) z) :
    ∃ I, HasOrientedSubRSIntegral v g f s t z I := by
  obtain ⟨J, hJ⟩ := exists_hasSubUnrestrictedRSIntegral_of_continuousOn_of_memSubBV hv hg hz hf
  refine ⟨orientationSign v s t * J, ?_⟩
  rw [hasOrientedSubRSIntegral_of_nonempty_iff hv, ← mul_assoc, orientationSign_mul_self, one_mul]
  exact hJ.to_restricted

theorem exists_hasOrientedRSIntegral_of_continuousOn_of_memBV {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hf : MemBV f (s ⊓ t) (s ⊔ t)) :
    ∃ I, HasOrientedRSIntegral g f s t I := by
  obtain ⟨J, hJ⟩ := exists_hasUnrestrictedRSIntegral_of_continuousOn_of_memBV
    (fun _ ↦ inf_le_sup) hg hf
  refine ⟨orientationSign Finset.univ s t * J, ?_⟩
  by_cases hN : N = 0
  · subst hN
    rw [HasOrientedRSIntegral, Finset.univ_eq_empty, orientationSign_empty, one_mul,
      hasOrientedSubRSIntegral_empty_iff]
    rw [hasUnrestrictedRSIntegral_def, Finset.univ_eq_empty,
      hasSubUnrestrictedRSIntegral_empty_iff] at hJ
    have hst_eq : (fun x ↦ max (s x) (t x)) = t := Subsingleton.elim _ _
    rw [hst_eq] at hJ
    exact hJ
  · have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    rw [HasOrientedRSIntegral, hasOrientedSubRSIntegral_of_nonempty_iff huniv,
      ← mul_assoc, orientationSign_mul_self, one_mul]
    rw [hasUnrestrictedRSIntegral_def] at hJ
    exact hJ.to_restricted.congr_box huniv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

theorem exists_corner_hasOrientedSubRSIntegral_of_memBVHK {v : Finset (Fin N)}
    (hv : v.Nonempty) (w : Finset (Fin N)) {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t))) (hf : MemBVHK f (s ⊓ t) (s ⊔ t)) :
    ∃ I, HasOrientedSubRSIntegral v g f s t (coordSplice w s t) I := by
  have hz : coordSplice w s t ∈ hyperrect (s ⊓ t) (s ⊔ t) := by
    rw [mem_hyperrect_iff]; intro i; by_cases hi : i ∈ w <;> simp [hi, inf_le_left, inf_le_right,
      le_sup_left, le_sup_right]
  exact exists_hasOrientedSubRSIntegral_of_continuousOn_of_memSubBV hv hg hz
    (hf.memSubBV_of_mem_hyperrect hv hz)

private noncomputable def invSet (u : Finset (Fin N)) (s t : Fin N → ℝ) : Finset (Fin N) :=
  {i ∈ u | t i < s i}

private theorem invSet_subset {u : Finset (Fin N)} {s t : Fin N → ℝ} :
    invSet u s t ⊆ u :=
  Finset.filter_subset _ _

private theorem orientationSign_eq_neg_one_pow_invSet (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    orientationSign u s t = (-1 : ℝ) ^ (invSet u s t).card := by
  rw [orientationSign_def]; rfl

private theorem coordSplice_symmDiff_inf_sup (u : Finset (Fin N)) (w : Finset (Fin N))
    (s t : Fin N → ℝ) :
    ∀ i ∈ uᶜ, coordSplice (symmDiff w (invSet uᶜ s t)) (s ⊓ t) (s ⊔ t) i =
      coordSplice w s t i := by
  intro i hi
  by_cases hlt : t i < s i
  · have hinv : i ∈ invSet uᶜ s t := Finset.mem_filter.mpr ⟨hi, hlt⟩
    have hinf : (s ⊓ t) i = t i := inf_eq_right.mpr hlt.le
    have hsup : (s ⊔ t) i = s i := sup_eq_left.mpr hlt.le
    by_cases hiw : i ∈ w
    · have hnot : i ∉ symmDiff w (invSet uᶜ s t) := by simp [symmDiff, hiw, hinv]
      simp [hiw, hnot, hsup]
    · have hmem : i ∈ symmDiff w (invSet uᶜ s t) := by simp [symmDiff, hiw, hinv]
      simp [hiw, hmem, hinf]
  · have hle : s i ≤ t i := not_lt.mp hlt
    have hinv : i ∉ invSet uᶜ s t := fun h ↦ hlt (Finset.mem_filter.mp h).2
    have hinf : (s ⊓ t) i = s i := inf_eq_left.mpr hle
    have hsup : (s ⊔ t) i = t i := sup_eq_right.mpr hle
    by_cases hiw : i ∈ w
    · have hmem : i ∈ symmDiff w (invSet uᶜ s t) := by simp [symmDiff, hiw, hinv]
      simp [hiw, hmem, hinf]
    · have hnot : i ∉ symmDiff w (invSet uᶜ s t) := by simp [symmDiff, hiw, hinv]
      simp [hiw, hnot, hsup]

private theorem sum_powerset_symmDiff_of_subset {A B : Finset (Fin N)} (hBA : B ⊆ A)
    (Φ : Finset (Fin N) → ℝ) :
    ∑ q ∈ A.powerset, (-1 : ℝ) ^ q.card * Φ (symmDiff q B) =
      (-1 : ℝ) ^ B.card * ∑ w ∈ A.powerset, (-1 : ℝ) ^ w.card * Φ w := by
  let e : Finset (Fin N) ≃ Finset (Fin N) :=
    { toFun := fun q ↦ symmDiff q B
      invFun := fun q ↦ symmDiff q B
      left_inv := fun q ↦ by simp
      right_inv := fun q ↦ by simp }
  have hmem : ∀ q ∈ A.powerset, e q ∈ A.powerset := fun q hq ↦ by
    rw [Finset.mem_powerset] at hq ⊢
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with ⟨hiq, _⟩ | ⟨hiB, _⟩
    · exact hq hiq
    · exact hBA hiB
  have hreidx : (∑ w ∈ A.powerset, (-1 : ℝ) ^ w.card * Φ w) =
      ∑ q ∈ A.powerset, (-1 : ℝ) ^ (e q).card * Φ (e q) :=
    (Finset.sum_bijective e e.bijective (fun q ↦ ⟨fun h ↦ hmem q h, fun h ↦ by
      simpa [e] using hmem (e q) h⟩) (fun _ _ ↦ rfl)).symm
  rw [hreidx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hdisj : (e q).card + 2 * (q ∩ B).card = q.card + B.card := by
    have hsplit : e q = (q \ B) ∪ (B \ q) := rfl
    have hd : Disjoint (q \ B) (B \ q) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have h1 := Finset.card_sdiff_add_card_inter q B
    have h2 := Finset.card_sdiff_add_card_inter B q
    rw [Finset.inter_comm] at h2
    rw [hsplit, Finset.card_union_of_disjoint hd]
    omega
  have hpow : (-1 : ℝ) ^ ((e q).card + 2 * (q ∩ B).card) = (-1 : ℝ) ^ (q.card + B.card) := by
    rw [hdisj]
  rw [pow_add, pow_add, pow_mul, show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow, mul_one] at hpow
  have hmul : (-1 : ℝ) ^ q.card = (-1 : ℝ) ^ B.card * (-1 : ℝ) ^ (e q).card := by
    have h1 := congrArg (· * (-1 : ℝ) ^ B.card) hpow
    have hsq : (-1 : ℝ) ^ B.card * (-1 : ℝ) ^ B.card = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ q.card = (-1 : ℝ) ^ q.card * ((-1 : ℝ) ^ B.card * (-1 : ℝ) ^ B.card) := by
        rw [hsq, mul_one]
      _ = (-1 : ℝ) ^ B.card * (-1 : ℝ) ^ (e q).card := by
        linear_combination (norm := ring) h1.symm
  have he_eq : symmDiff q B = e q := rfl
  rw [hmul, he_eq]
  ring

/-- Oriented sub-grid integration by parts over arbitrary endpoint pairs `s` and `t`. -/
theorem hasOrientedSubRSIntegral_by_parts {u w₀ : Finset (Fin N)} (hu : u.Nonempty)
    (hw₀ : w₀ ⊆ uᶜ) {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (J : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hJ : ∀ v : Finset (Fin N), v.Nonempty → ∀ w ⊆ vᶜ,
      HasOrientedSubRSIntegral v g f s t (coordSplice w s t) (J v w)) :
    HasOrientedSubRSIntegral u f g s t (coordSplice w₀ s t)
      (subRectIncrement u (fun r ↦ f r * g r) s t (coordSplice w₀ s t) +
        ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
          ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v (w ∪ w₀)) := by
  let w₀' : Finset (Fin N) := symmDiff w₀ (invSet uᶜ s t)
  have hw₀'_sub : w₀' ⊆ uᶜ := by
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with ⟨hi1, _⟩ | ⟨hi2, _⟩
    · exact hw₀ hi1
    · exact invSet_subset hi2
  let J' : Finset (Fin N) → Finset (Fin N) → ℝ := fun v q ↦
    orientationSign v s t * J v (symmDiff q (invSet vᶜ s t))
  have hJ' : ∀ v : Finset (Fin N), v.Nonempty → ∀ q ⊆ vᶜ,
      HasSubRestrictedRSIntegral v g f (s ⊓ t) (s ⊔ t) (coordSplice q (s ⊓ t) (s ⊔ t))
        (J' v q) := by
    intro v hv q hq
    let w := symmDiff q (invSet vᶜ s t)
    have hw_sub : w ⊆ vᶜ := by
      intro i hi
      rcases Finset.mem_symmDiff.mp hi with ⟨hi1, _⟩ | ⟨hi2, _⟩
      · exact hq hi1
      · exact invSet_subset hi2
    have hJv := hJ v hv w hw_sub
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv] at hJv
    refine hJv.congr_box hv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun i hiv ↦ ?_
    have hinv_symm : symmDiff w (invSet vᶜ s t) = q := by simp [w]
    calc
      coordSplice w s t i =
          coordSplice (symmDiff w (invSet vᶜ s t)) (s ⊓ t) (s ⊔ t) i :=
        (coordSplice_symmDiff_inf_sup v w s t i (Finset.mem_compl.mpr hiv)).symm
      _ = coordSplice q (s ⊓ t) (s ⊔ t) i := by rw [hinv_symm]
  have hres := hasSubRestrictedRSIntegral_by_parts (u := u) (s := s ⊓ t) (t := s ⊔ t) hw₀'_sub
    (fun _ ↦ inf_le_sup) J' hJ'
  have hcongr_anchor :
      HasSubRestrictedRSIntegral u f g (s ⊓ t) (s ⊔ t) (coordSplice w₀ s t)
        (subRectIncrement u (fun r ↦ f r * g r) (s ⊓ t) (s ⊔ t) (coordSplice w₀' (s ⊓ t) (s ⊔ t)) +
          ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
            ∑ q ∈ (u \ v).powerset, (-1 : ℝ) ^ q.card * J' v (q ∪ w₀')) :=
    hres.congr_box hu (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun i hiu ↦ by
      have h := coordSplice_symmDiff_inf_sup u w₀ s t i (Finset.mem_compl.mpr hiu)
      dsimp only [w₀']
      exact h
  rw [hasOrientedSubRSIntegral_of_nonempty_iff hu]
  have hval : orientationSign u s t *
        (subRectIncrement u (fun r ↦ f r * g r) s t (coordSplice w₀ s t) +
          ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
            ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v (w ∪ w₀)) =
      subRectIncrement u (fun r ↦ f r * g r) (s ⊓ t) (s ⊔ t) (coordSplice w₀' (s ⊓ t) (s ⊔ t)) +
        ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
          ∑ q ∈ (u \ v).powerset, (-1 : ℝ) ^ q.card * J' v (q ∪ w₀') := by
    have hfg_term :
        orientationSign u s t * subRectIncrement u (fun r ↦ f r * g r) s t (coordSplice w₀ s t) =
          subRectIncrement u (fun r ↦ f r * g r) (s ⊓ t) (s ⊔ t)
            (coordSplice w₀' (s ⊓ t) (s ⊔ t)) := by
      rw [subRectIncrement_eq_orientationSign_mul_inf_sup, ← mul_assoc,
        orientationSign_mul_self, one_mul]
      exact subRectIncrement_congr_compl _ _ _ fun i hiu ↦
        (coordSplice_symmDiff_inf_sup u w₀ s t i (Finset.mem_compl.mpr hiu)).symm
    have hsum_term :
        orientationSign u s t *
            ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
              ∑ w ∈ (u \ v).powerset, (-1 : ℝ) ^ w.card * J v (w ∪ w₀) =
          ∑ v ∈ u.powerset.erase ∅, (-1 : ℝ) ^ v.card *
            ∑ q ∈ (u \ v).powerset, (-1 : ℝ) ^ q.card * J' v (q ∪ w₀') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv_er ↦ ?_
      have hvu : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_erase.mp hv_er).2
      have hunion_symm : ∀ q ∈ (u \ v).powerset,
          symmDiff (q ∪ w₀') (invSet vᶜ s t) =
            symmDiff q (invSet (u \ v) s t) ∪ w₀ := by
        intro q hq
        have hquv : q ⊆ u \ v := Finset.mem_powerset.mp hq
        ext i
        by_cases hiu : i ∈ u
        · have hi_uc : i ∉ uᶜ := Finset.notMem_compl.mpr hiu
          have hi_w0 : i ∉ w₀ := fun h ↦ Finset.mem_compl.mp (hw₀ h) hiu
          have hi_w0' : i ∉ w₀' := fun h ↦ Finset.mem_compl.mp (hw₀'_sub h) hiu
          have hi_inv_uc : i ∉ invSet uᶜ s t := fun h ↦ hi_uc (invSet_subset h)
          by_cases hiv : i ∈ v
          · have hi_uv : i ∉ u \ v := fun h ↦ (Finset.mem_sdiff.mp h).2 hiv
            have hiq : i ∉ q := fun h ↦ hi_uv (hquv h)
            have hi_vc : i ∉ vᶜ := Finset.notMem_compl.mpr hiv
            have hi_inv_vc : i ∉ invSet vᶜ s t := fun h ↦ hi_vc (invSet_subset h)
            have hi_inv_uv : i ∉ invSet (u \ v) s t := fun h ↦ hi_uv (invSet_subset h)
            simp [Finset.mem_symmDiff, hiq, hi_w0, hi_w0', hi_inv_vc, hi_inv_uv]
          · have hi_uv : i ∈ u \ v := Finset.mem_sdiff.mpr ⟨hiu, hiv⟩
            have hi_vc : i ∈ vᶜ := Finset.mem_compl.mpr hiv
            by_cases hlt : t i < s i
            · have h1 : i ∈ invSet vᶜ s t := Finset.mem_filter.mpr ⟨hi_vc, hlt⟩
              have h2 : i ∈ invSet (u \ v) s t := Finset.mem_filter.mpr ⟨hi_uv, hlt⟩
              simp [Finset.mem_symmDiff, hi_w0, hi_w0', h1, h2]
            · have h1 : i ∉ invSet vᶜ s t := fun h ↦ hlt (Finset.mem_filter.mp h).2
              have h2 : i ∉ invSet (u \ v) s t := fun h ↦ hlt (Finset.mem_filter.mp h).2
              simp [Finset.mem_symmDiff, hi_w0, hi_w0', h1, h2]
        · have hi_uv : i ∉ u \ v := fun h ↦ hiu (Finset.mem_sdiff.mp h).1
          have hiq : i ∉ q := fun h ↦ hi_uv (hquv h)
          have hi_uc : i ∈ uᶜ := Finset.mem_compl.mpr hiu
          have hi_vc : i ∈ vᶜ := Finset.mem_compl.mpr fun h ↦ hiu (hvu h)
          have hi_inv_uv : i ∉ invSet (u \ v) s t := fun h ↦ hi_uv (invSet_subset h)
          by_cases hlt : t i < s i
          · have h1 : i ∈ invSet uᶜ s t := Finset.mem_filter.mpr ⟨hi_uc, hlt⟩
            have h2 : i ∈ invSet vᶜ s t := Finset.mem_filter.mpr ⟨hi_vc, hlt⟩
            simp [w₀', Finset.mem_symmDiff, hiq, hi_inv_uv, h1, h2]
          · have h1 : i ∉ invSet uᶜ s t := fun h ↦ hlt (Finset.mem_filter.mp h).2
            have h2 : i ∉ invSet vᶜ s t := fun h ↦ hlt (Finset.mem_filter.mp h).2
            simp [w₀', Finset.mem_symmDiff, hiq, hi_inv_uv, h1, h2]
      have hrw : (∑ q ∈ (u \ v).powerset, (-1 : ℝ) ^ q.card * J' v (q ∪ w₀')) =
          orientationSign v s t *
            ∑ q ∈ (u \ v).powerset,
              (-1 : ℝ) ^ q.card * J v (symmDiff q (invSet (u \ v) s t) ∪ w₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [show J' v (q ∪ w₀') = orientationSign v s t * J v (symmDiff (q ∪ w₀') (invSet vᶜ s t))
            from rfl, hunion_symm q hq]
        ring
      have hsd := sum_powerset_symmDiff_of_subset (invSet_subset (u := u \ v) (s := s) (t := t))
        (fun w ↦ J v (w ∪ w₀))
      have hsign_prod : orientationSign u s t =
          orientationSign v s t * (-1 : ℝ) ^ (invSet (u \ v) s t).card := by
        rw [orientationSign_eq_neg_one_pow_invSet, orientationSign_eq_neg_one_pow_invSet]
        have hdisj_inv : Disjoint (invSet v s t) (invSet (u \ v) s t) :=
          Finset.disjoint_left.mpr fun i h1 h2 ↦
            (Finset.mem_sdiff.mp (invSet_subset h2)).2 (invSet_subset h1)
        have hun_inv : invSet u s t = invSet v s t ∪ invSet (u \ v) s t := by
          ext i
          simp only [invSet, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hiu, hlt⟩
            by_cases hiv : i ∈ v
            · exact Or.inl ⟨hiv, hlt⟩
            · exact Or.inr ⟨⟨hiu, hiv⟩, hlt⟩
          · rintro (⟨hiv, hlt⟩ | ⟨⟨hiu, _⟩, hlt⟩)
            · exact ⟨hvu hiv, hlt⟩
            · exact ⟨hiu, hlt⟩
        rw [hun_inv, Finset.card_union_of_disjoint hdisj_inv, pow_add]
      rw [hrw, hsd, hsign_prod]
      ring
    rw [mul_add, hfg_term, hsum_term]
  rw [hval]
  exact hcongr_anchor

/-- Oriented multivariate Young integration by parts over arbitrary endpoints `s, t : Fin N → ℝ`. -/
theorem hasOrientedRSIntegral_by_parts [NeZero N] {f g : (Fin N → ℝ) → ℝ} (s t : Fin N → ℝ)
    (J : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hJ : ∀ v : Finset (Fin N), v.Nonempty → ∀ w ⊆ vᶜ,
      HasOrientedSubRSIntegral v g f s t (coordSplice w s t) (J v w)) :
    (∀ v : Finset (Fin N), v.Nonempty → ∀ w₀ ⊆ vᶜ,
      ∃ I, HasOrientedSubRSIntegral v f g s t (coordSplice w₀ s t) I) ∧
    HasOrientedRSIntegral f g s t
      (rectIncrement (fun r ↦ f r * g r) s t +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card * J v w) := by
  refine ⟨fun v hv w₀ hw₀ ↦ ⟨_, hasOrientedSubRSIntegral_by_parts hv hw₀ J hJ⟩, ?_⟩
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  have hmain := hasOrientedSubRSIntegral_by_parts huniv (Finset.empty_subset _) J hJ
  rw [hasOrientedRSIntegral_def]
  have hsdiff : ∀ x : Finset (Fin N), Finset.univ \ x = xᶜ := fun _ ↦ rfl
  have hun : ∀ w : Finset (Fin N), w ∪ ∅ = w := fun w ↦ Finset.union_empty w
  have hcw : coordSplice (∅ : Finset (Fin N)) s t = t := by ext i; simp
  simpa only [hsdiff, hun, hcw, subRectIncrement_univ] using hmain

/-- Existence of the oriented integral `∫_s^t f dG` for any continuous `G` and any `f ∈ BVHK` on
`[s ⊓ t, s ⊔ t]`. -/
theorem exists_hasOrientedRSIntegral_of_memBVHK [NeZero N] {f G : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hG : ContinuousOn G (hyperrect (s ⊓ t) (s ⊔ t)))
    (hf : MemBVHK f (s ⊓ t) (s ⊔ t)) :
    ∃ I, HasOrientedRSIntegral f G s t I := by
  have hex : ∀ (v : Finset (Fin N)) (w : Finset (Fin N)),
      ∃ J : ℝ, v.Nonempty →
        HasOrientedSubRSIntegral v G f s t (coordSplice w s t) J := fun v w ↦ by
    by_cases hv : v.Nonempty
    · obtain ⟨J, hJ⟩ := exists_corner_hasOrientedSubRSIntegral_of_memBVHK hv w hG hf
      exact ⟨J, fun _ ↦ hJ⟩
    · exact ⟨0, fun h ↦ (hv h).elim⟩
  choose J hJ using hex
  exact ⟨_, (hasOrientedRSIntegral_by_parts s t J fun v hv w _ ↦ hJ v w hv).2⟩

/-- For any continuous `G : (Fin N → ℝ) → ℝ` and any parameter `α : Fin N → ℝ`, the oriented
Riemann-Stieltjes integral `∫_s^t exp(α · u) dG(u)` exists for all `s, t : Fin N → ℝ`. -/
theorem exists_hasOrientedRSIntegral_exp_linear [NeZero N] (α : Fin N → ℝ)
    {G : (Fin N → ℝ) → ℝ} (hG : Continuous G) (s t : Fin N → ℝ) :
    ∃ I, HasOrientedRSIntegral (fun u ↦ Real.exp (∑ i, α i * u i)) G s t I :=
  exists_hasOrientedRSIntegral_of_memBVHK hG.continuousOn
    (memBVHK_exp_linear α fun _ ↦ inf_le_sup)

/-- Explicit integration-by-parts formula for `rsIntegral (fun u ↦ Real.exp (∑ i, α i * u i)) G s t`
when `G` is continuous. -/
theorem rsIntegral_exp_linear_by_parts [NeZero N] (α : Fin N → ℝ)
    {G : (Fin N → ℝ) → ℝ} (hG : Continuous G) (s t : Fin N → ℝ) :
    rsIntegral (fun u ↦ Real.exp (∑ i, α i * u i)) G s t =
      rectIncrement (fun r ↦ Real.exp (∑ i, α i * r i) * G r) s t +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card *
            cornerSubRSIntegral v w G (fun u ↦ Real.exp (∑ i, α i * u i)) s t := by
  let f : (Fin N → ℝ) → ℝ := fun u ↦ Real.exp (∑ i, α i * u i)
  have hJ : ∀ v : Finset (Fin N), v.Nonempty → ∀ w ⊆ vᶜ,
      HasOrientedSubRSIntegral v G f s t (coordSplice w s t) (cornerSubRSIntegral v w G f s t) :=
    fun v hv w _ ↦ hasOrientedSubRSIntegral_subRSIntegral
      (exists_corner_hasOrientedSubRSIntegral_of_memBVHK hv w hG.continuousOn
        (memBVHK_exp_linear α fun _ ↦ inf_le_sup))
  exact (hasOrientedRSIntegral_by_parts s t (fun v w ↦ cornerSubRSIntegral v w G f s t)
    hJ).2.rsIntegral_eq

/-- Uniform grid partition of `[a, b]` with `K + 1` equal subintervals (`0 < K + 1`). -/
noncomputable def uniformGridPartition {N : ℕ} (s t : Fin N → ℝ) (hst : ∀ m, s m ≤ t m)
    (K : ℕ) : GridPartition s t :=
  fun m ↦ Partition1D.uniform (hst m) (Nat.succ_pos K)

/-- Uniform oriented product-tag Riemann-Stieltjes sum on `[s, t]` with `K + 1` subdivisions per
axis, evaluated at lower cell endpoints. -/
noncomputable def uniformOrientedRSSum {N : ℕ} (g f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) (K : ℕ) : ℝ :=
  orientationSign Finset.univ s t *
    subProdRSSum Finset.univ g f t
      ((uniformGridPartition (s ⊓ t) (s ⊔ t) (fun _ ↦ inf_le_sup) K).restrict Finset.univ)
      (fun m k ↦ ((uniformGridPartition (s ⊓ t) (s ⊔ t)
        (fun _ ↦ inf_le_sup) K).restrict Finset.univ m).lower k)

theorem uniformOrientedRSSum_def {N : ℕ} (g f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) (K : ℕ) :
    uniformOrientedRSSum g f s t K =
      orientationSign Finset.univ s t *
        subProdRSSum Finset.univ g f t
          ((uniformGridPartition (s ⊓ t) (s ⊔ t) (fun _ ↦ inf_le_sup) K).restrict Finset.univ)
          (fun m k ↦ ((uniformGridPartition (s ⊓ t) (s ⊔ t)
            (fun _ ↦ inf_le_sup) K).restrict Finset.univ m).lower k) := by
  rfl

/-- If `HasOrientedRSIntegral g f s t I`, then the uniform grid Riemann-Stieltjes sums
`uniformOrientedRSSum g f s t K` converge to `I` as `K → ∞`. -/
theorem tendsto_uniformOrientedRSSum [NeZero N] {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I : ℝ}
    (h : HasOrientedRSIntegral g f s t I) :
    Tendsto (uniformOrientedRSSum g f s t) atTop (nhds I) := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  rw [HasOrientedRSIntegral, hasOrientedSubRSIntegral_of_nonempty_iff huniv,
    hasSubRestrictedRSIntegral_of_nonempty_iff_monotone huniv] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hP⟩ := h.2 ε hε
  let m0 : ↥(Finset.univ : Finset (Fin N)) := ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.attach.sup' ⟨m0, Finset.mem_attach _ _⟩
      fun m ↦ (s ⊔ t) m.1 - (s ⊓ t) m.1)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (M / δ)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  let P : SubGridPartition Finset.univ (s ⊓ t) (s ⊔ t) :=
    (uniformGridPartition (s ⊓ t) (s ⊔ t) (fun _ ↦ inf_le_sup) K).restrict Finset.univ
  have hmesh : P.mesh < δ := by
    let B : ℝ := M / ((K + 1 : ℕ) : ℝ)
    have hM_nonneg : 0 ≤ M := by
      have hle : 0 ≤ (s ⊔ t) m0.1 - (s ⊓ t) m0.1 := sub_nonneg.mpr inf_le_sup
      exact hle.trans (Finset.le_sup' (fun m : ↥(Finset.univ : Finset (Fin N)) ↦
        (s ⊔ t) m.1 - (s ⊓ t) m.1) (Finset.mem_attach _ m0))
    have hB_nonneg : 0 ≤ B := div_nonneg hM_nonneg (by positivity)
    have hPm : P.mesh ≤ B := by
      rw [P.mesh_le_iff hB_nonneg]
      intro m
      have hP_m : P m = Partition1D.uniform (inf_le_sup (a := s m.1) (b := t m.1))
          (Nat.succ_pos K) := rfl
      rw [hP_m, Partition1D.mesh_uniform (inf_le_sup) (Nat.succ_pos K)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Finset.le_sup' (fun q : ↥(Finset.univ : Finset (Fin N)) ↦
        (s ⊔ t) q.1 - (s ⊓ t) q.1) (Finset.mem_attach _ m)
    have hB_lt : B < δ := by
      have hMK : M / δ < ((K + 1 : ℕ) : ℝ) :=
        hK₀.trans_le (Nat.cast_le.mpr (hK.trans (Nat.le_succ K)))
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ_pos).mp hMK |> fun h ↦ by linarith)
    exact hPm.trans_lt hB_lt
  have hlt := hP P hmesh _ (isValidProdSubTag_lower P)
  have heq : uniformOrientedRSSum g f s t K - I =
      orientationSign Finset.univ s t *
        (subProdRSSum Finset.univ g f t P (fun m k ↦ (P m).lower k) -
          orientationSign Finset.univ s t * I) := by
    dsimp only [uniformOrientedRSSum, P]
    rw [mul_sub, ← mul_assoc, orientationSign_mul_self, one_mul]
  rw [Real.dist_eq, heq, abs_mul, abs_orientationSign, one_mul]
  exact hlt

/-- Oriented integral orientation-flip identity along a single coordinate `j`: swapping `s j` and
`t j` negates the oriented integral. -/
theorem hasOrientedRSIntegral_swap_coord [NeZero N] (j : Fin N) {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} {I : ℝ} (h : HasOrientedRSIntegral g f s t I) :
    HasOrientedRSIntegral g f (Function.update s j (t j)) (Function.update t j (s j)) (-I) := by
  let s' := Function.update s j (t j)
  let t' := Function.update t j (s j)
  have hinf : s' ⊓ t' = s ⊓ t := by
    ext i; by_cases hij : i = j
    · subst hij; simp [s', t', inf_comm]
    · simp [s', t', hij]
  have hsup : s' ⊔ t' = s ⊔ t := by
    ext i; by_cases hij : i = j
    · subst hij; simp [s', t', sup_comm]
    · simp [s', t', hij]
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  rw [HasOrientedRSIntegral, hasOrientedSubRSIntegral_of_nonempty_iff huniv] at h ⊢
  change HasSubRestrictedRSIntegral Finset.univ g f (s' ⊓ t') (s' ⊔ t') t'
    (orientationSign Finset.univ s' t' * -I)
  have hcongr := h.congr_box (z₂ := t') huniv (fun m _ ↦ congrFun hinf.symm m)
    (fun m _ ↦ congrFun hsup.symm m) (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  by_cases hstj : s j = t j
  · have hdeg : ∃ m ∈ (Finset.univ : Finset (Fin N)), (s ⊓ t) m = (s ⊔ t) m :=
      ⟨j, Finset.mem_univ j, by simp [hstj]⟩
    have hI0 : orientationSign Finset.univ s t * I = 0 :=
      h.unique ((hasSubRestrictedRSIntegral_of_eq_iff huniv (fun _ _ ↦ inf_le_sup) hdeg).mpr rfl)
    have hI_eq : I = 0 := by
      have := congrArg (orientationSign Finset.univ s t * ·) hI0
      simpa [← mul_assoc, orientationSign_mul_self] using this
    subst hI_eq
    simpa using hcongr
  · have hsign : orientationSign Finset.univ s' t' = -orientationSign Finset.univ s t := by
      let u := (Finset.univ : Finset (Fin N)).erase j
      have hju : j ∉ u := Finset.notMem_erase j _
      have hu_ins : insert j u = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
      rw [← hu_ins, orientationSign_insert hju, orientationSign_insert hju]
      have hu_eq : orientationSign u s' t' = orientationSign u s t := by
        simp only [orientationSign_def]
        congr 2; ext i; simp only [Finset.mem_filter]
        by_cases hiu : i ∈ u
        · have hij : i ≠ j := Finset.ne_of_mem_erase hiu
          simp [hiu, s', t', hij]
        · simp [hiu]
      rw [hu_eq]
      have hs'j : s' j = t j := Function.update_self _ _ _
      have ht'j : t' j = s j := Function.update_self _ _ _
      rw [hs'j, ht'j]
      rcases lt_trichotomy (t j) (s j) with hlt | heq | hgt
      · have hnot : ¬ (s j < t j) := not_lt.mpr hlt.le
        simp [hlt, hnot]
      · exact absurd heq.symm hstj
      · have hnot : ¬ (t j < s j) := not_lt.mpr hgt.le
        simp [hgt, hnot]
    rw [hsign, mul_neg, neg_mul, neg_neg]
    exact hcongr

end OrientedIntegrals

end Papers.arxiv_2511_11110

end
