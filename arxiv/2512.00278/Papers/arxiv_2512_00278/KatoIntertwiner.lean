module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Papers.arxiv_2512_00278.AnalyticSpectralDecomp

import PaperLib.Analysis.Spectral.HolomorphicProjection
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global Real-Analytic Kato Intertwiner and Complex Gram–Schmidt Orthonormalization

This module constructs global real-analytic intertwining transformations along $\mathbb{R}$ for
analytic idempotent matrix families $P(t)$ via Kato's transformation ODE, and establishes
real-analyticity and reality preservation of complex Gram–Schmidt orthonormalization.

## Main declarations

- `Papers.arxiv_2512_00278.exists_global_kato_intertwiner`: global real-analytic intertwiners
  $U, V : \mathbb{R} \to M_d(\mathbb{C})$ with $U(t) V(t) = V(t) U(t) = 1$, $P(t) U(t) =
  U(t) P(0)$, and reality preservation.
- `Papers.arxiv_2512_00278.analyticOnNhd_gramSchmidtNormed_complex`: global real-analyticity,
  orthonormality, span preservation, and reality preservation of complex Gram–Schmidt
  orthonormalization on $\mathbb{R}$.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 2.1, Lemma 2.1: global Kato intertwiner and
    Gram–Schmidt stage.

## Formalization Notes

None.
-/

noncomputable section

open Complex Filter Function Metric Real Set Topology
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2512_00278

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private abbrev toEuc {𝕜 n : Type*} (v : n → 𝕜) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 v

private def matEntryCLM {d : ℕ} (a b : Fin d) : Mat d →L[ℂ] ℂ where
  toFun M := M a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply b).comp (continuous_apply a)

/-! ### Global Real-Analytic Kato Intertwiner along `ℝ` -/

section GlobalKatoIntertwiner

private lemma hasDerivAt_mat_of_entry {d : ℕ} {F dF : ℝ → Mat d} {t : ℝ}
    (h : ∀ p q, HasDerivAt (fun s ↦ F s p q) (dF t p q) t) : HasDerivAt F (dF t) t := by
  rw [show F = fun s ↦ ∑ p : Fin d, ∑ q : Fin d, F s p q • Matrix.single p q (1 : ℂ) by
    funext s; ext p q; simp [Matrix.single, Matrix.sum_apply, ite_and]]
  refine (HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦
    (h p q).smul_const (Matrix.single p q (1 : ℂ))).congr_deriv ?_
  ext p q; simp [Matrix.single, Matrix.sum_apply, ite_and]

private structure KatoOn {d : ℕ} (P : ℝ → Mat d) (S : Set ℝ) (c : ℝ) where
  U : ℝ → Mat d
  V : ℝ → Mat d
  U_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ U t a b) S
  V_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ V t a b) S
  Uc : U c = 1
  Vc : V c = 1
  dU : ∀ t ∈ S, HasDerivAt U ((deriv P t * P t - P t * deriv P t) * U t) t
  dV : ∀ t ∈ S, HasDerivAt V (-(V t * (deriv P t * P t - P t * deriv P t))) t
  UV : ∀ t ∈ S, U t * V t = 1
  VU : ∀ t ∈ S, V t * U t = 1
  PU : ∀ t ∈ S, P t * U t = U t * P c

private def KatoOn.mono {d : ℕ} {P : ℝ → Mat d} {S₁ S₂ : Set ℝ} {c : ℝ}
    (K : KatoOn P S₂ c) (hsub : S₁ ⊆ S₂) : KatoOn P S₁ c where
  U := K.U; V := K.V; Uc := K.Uc; Vc := K.Vc
  U_an a b := (K.U_an a b).mono hsub; V_an a b := (K.V_an a b).mono hsub
  dU t ht := K.dU t (hsub ht); dV t ht := K.dV t (hsub ht)
  UV t ht := K.UV t (hsub ht); VU t ht := K.VU t (hsub ht); PU t ht := K.PU t (hsub ht)

private def KatoOn.rebase {d : ℕ} {P : ℝ → Mat d} {S : Set ℝ} {c c' : ℝ}
    (K : KatoOn P S c) (hc' : c' ∈ S) : KatoOn P S c' where
  U := fun t ↦ K.U t * K.V c'; V := fun t ↦ K.U c' * K.V t
  U_an a b t ht := by simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun u _ ↦
    (K.U_an a u t ht).mul analyticAt_const
  V_an a b t ht := by simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun u _ ↦
    analyticAt_const.mul (K.V_an u b t ht)
  Uc := K.UV c' hc'; Vc := K.UV c' hc'
  dU t ht := ((K.dU t ht).mul_const (K.V c')).congr_deriv (Matrix.mul_assoc _ _ _)
  dV t ht := ((K.dV t ht).const_mul (K.U c')).congr_deriv (by simp [Matrix.mul_assoc])
  UV t ht := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.V c'), K.VU c' hc', Matrix.one_mul, K.UV t ht]
  VU t ht := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.V t), K.VU t ht, Matrix.one_mul, K.UV c' hc']
  PU t ht := by
    have hVc' : P c * K.V c' = K.V c' * P c' := by
      calc P c * K.V c' = (K.V c' * K.U c') * (P c * K.V c') := by rw [K.VU c' hc', Matrix.one_mul]
        _ = K.V c' * (P c' * K.U c') * K.V c' := by simp only [Matrix.mul_assoc, K.PU c' hc']
        _ = K.V c' * P c' := by simp only [Matrix.mul_assoc, K.UV c' hc', Matrix.mul_one]
    rw [← Matrix.mul_assoc, K.PU t ht, Matrix.mul_assoc, hVc', ← Matrix.mul_assoc]

private lemma KatoOn.eqOn_Ioo {d : ℕ} {P : ℝ → Mat d} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (K₁ K₂ : KatoOn P (Set.Ioo a b) c) :
    (∀ t ∈ Set.Ioo a b, K₁.U t = K₂.U t) ∧ (∀ t ∈ Set.Ioo a b, K₁.V t = K₂.V t) := by
  have hF : ∀ t ∈ Set.Ioo a b, K₂.V t * K₁.U t = 1 := fun t ht ↦
    (isConst_of_deriv_eq_zero_Ioo (fun s hs ↦ ((K₂.dV s hs).mul (K₁.dU s hs)).congr_deriv (by
      change -(K₂.V s * _) * K₁.U s + K₂.V s * (_ * K₁.U s) = 0
      rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])) ht hc).trans (by simp [K₂.Vc, K₁.Uc])
  have hU : ∀ t ∈ Set.Ioo a b, K₁.U t = K₂.U t := fun t ht ↦ by
    rw [← Matrix.one_mul (K₁.U t), ← K₂.UV t ht, Matrix.mul_assoc, hF t ht, Matrix.mul_one]
  exact ⟨hU, fun t ht ↦ by
    rw [← Matrix.one_mul (K₁.V t), ← K₂.VU t ht, Matrix.mul_assoc, ← hU t ht, K₁.UV t ht,
      Matrix.mul_one]⟩

private lemma KatoOn.im_zero {d : ℕ} {P : ℝ → Mat d} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hP_an : ∀ p q, AnalyticOnNhd ℝ (fun t ↦ P t p q) Set.univ)
    (K : KatoOn P (Set.Ioo a b) c) (hreal : ∀ t p q, (P t p q).im = 0) :
    ∀ t ∈ Set.Ioo a b, ∀ p q, (K.U t p q).im = 0 := by
  let Q : ℝ → Mat d := fun t ↦ deriv P t * P t - P t * deriv P t
  have hQ_im : ∀ t p q, (Q t p q).im = 0 := fun t p q ↦ by
    have hd : ∀ p' q', (deriv P t p' q').im = 0 := fun p' q' ↦
      ((Complex.imCLM.comp ((matEntryCLM p' q').restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_mat_of_entry (dF := fun s p q ↦ deriv (fun u ↦ P u p q) s) fun p q ↦
          (hP_an p q t trivial).differentiableAt.hasDerivAt).differentiableAt.hasDerivAt)).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ hreal s p' q'))
    simp only [Q, Matrix.sub_apply, Matrix.mul_apply, Complex.sub_im, Complex.im_sum]
    rw [Finset.sum_eq_zero (fun u _ ↦ by rw [Complex.mul_im, hd, hreal]; ring),
      Finset.sum_eq_zero (fun u _ ↦ by rw [Complex.mul_im, hreal, hd]; ring), sub_self]
  let Uc : ℝ → Mat d := fun t p q ↦ star (K.U t p q)
  have hUc : ∀ t ∈ Set.Ioo a b, HasDerivAt Uc (Q t * Uc t) t := fun t ht ↦
    hasDerivAt_mat_of_entry (dF := fun s ↦ Q s * Uc s) fun p q ↦ by
      refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
        (((matEntryCLM p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
          (K.dU t ht))).congr_deriv ?_
      change star ((Q t * K.U t) p q) = (Q t * Uc t) p q
      simp only [Matrix.mul_apply, map_sum, map_mul, Complex.star_def]
      exact Finset.sum_congr rfl fun u _ ↦
        congrArg (· * star (K.U t u q)) (Complex.conj_eq_iff_im.mpr (hQ_im t p u))
  intro t ht p q
  have h1 : (fun p q : Fin d ↦ star ((1 : Mat d) p q)) = (1 : Mat d) :=
    Matrix.ext fun p q ↦ by simp [Matrix.one_apply, apply_ite]
  have hUcc : Uc c = 1 := by
    have hUc' : Uc c = fun p q ↦ star (K.U c p q) := rfl
    rw [hUc', K.Uc, h1]
  have hVU : K.V t * Uc t = 1 :=
    (isConst_of_deriv_eq_zero_Ioo (fun s hs ↦ ((K.dV s hs).mul (hUc s hs)).congr_deriv (by
      dsimp only [Q]; change -(K.V s * _) * Uc s + K.V s * (_ * Uc s) = 0
      rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])) ht hc).trans (by
      change K.V c * Uc c = 1
      rw [K.Vc, hUcc, Matrix.mul_one])
  exact Complex.conj_eq_iff_im.mp (congrFun (congrFun (by
    rw [← Matrix.one_mul (Uc t), ← K.UV t ht, Matrix.mul_assoc, hVU, Matrix.mul_one] :
    Uc t = K.U t) p) q)

private lemma exists_local_katoOn {d : ℕ} {P : ℝ → Mat d}
    (hP_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ P t a b) Set.univ)
    (hP_idem : ∀ t : ℝ, P t * P t = P t) (t₀ : ℝ) :
    ∃ ρ > 0, Nonempty (KatoOn P (Set.Ioo (t₀ - ρ) (t₀ + ρ)) t₀) := by
  classical
  choose Ge hGe_an hGe_ev using
    fun a b ↦ exists_complex_extension_real_analytic (hP_an a b t₀ trivial)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := exists_ball_of_eventually_finite (c := (t₀ : ℂ))
    fun p : Fin d × Fin d ↦ (hGe_an p.1 p.2).eventually_analyticAt
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := exists_ball_of_eventually_finite (c := t₀)
    fun p : Fin d × Fin d ↦ hGe_ev p.1 p.2
  set r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  let G : ℂ → Mat d := fun z a b ↦ Ge a b z
  have hG_an : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ G z a b) (Metric.ball (t₀ : ℂ) r) :=
    fun a b z hz ↦ hr₁_sub (z := z) (Metric.ball_subset_ball (min_le_left _ _) hz) (a, b)
  have hG_eq : ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), G (t : ℂ) = P t := fun t ht ↦
    Matrix.ext fun a b ↦ hr₂_sub (z := t) (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht.2, min_le_right r₁ r₂],
        by linarith [ht.1, min_le_right r₁ r₂]⟩)) (a, b)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (t₀ : ℂ) r) :=
    Matrix.differentiableOn_iff_entrywise.mpr fun a b ↦ (hG_an a b).differentiableOn
  obtain ⟨U_ℂ, V_ℂ, hU_diff, hV_diff, hU0, hV0, hUV⟩ := Complex.exists_kato_transformation
    Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hr) hG_diff
    (analyticOnNhd_ball_mat_eq_of_Ioo hr (analyticOnNhd_mat_mul hG_an hG_an) hG_an
      fun s hs0 hsr ↦ by rw [← Complex.ofReal_add, hG_eq _ ⟨by linarith, by linarith⟩, hP_idem])
  have hderivG : ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), deriv G (t : ℂ) = deriv P t := fun t ht ↦ by
    simpa [Complex.ofRealCLM_apply] using (((hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (ofReal_mem_ball_Ioo ht))).hasDerivAt.scomp t
        Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hG_eq s hs).symm)).deriv.symm
  refine ⟨r, hr, ⟨{
    U := fun t ↦ U_ℂ (t : ℂ)
    V := fun t ↦ V_ℂ (t : ℂ)
    Uc := hU0
    Vc := hV0
    U_an := fun a b t ht ↦ analyticAt_ofReal_comp (((matEntryCLM a b).analyticAt _).comp
      (hU_diff.analyticOnNhd Metric.isOpen_ball _ (ofReal_mem_ball_Ioo ht)))
    V_an := fun a b t ht ↦ analyticAt_ofReal_comp (((matEntryCLM a b).analyticAt _).comp
      (hV_diff.analyticOnNhd Metric.isOpen_ball _ (ofReal_mem_ball_Ioo ht)))
    dU := fun t ht ↦ (((hUV (t : ℂ) (ofReal_mem_ball_Ioo ht)).1.scomp t
      Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp [hderivG t ht, hG_eq t ht]))
    dV := fun t ht ↦ (((hUV (t : ℂ) (ofReal_mem_ball_Ioo ht)).2.1.scomp t
      Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp [hderivG t ht, hG_eq t ht]))
    UV := fun t ht ↦ (hUV (t : ℂ) (ofReal_mem_ball_Ioo ht)).2.2.1
    VU := fun t ht ↦ (hUV (t : ℂ) (ofReal_mem_ball_Ioo ht)).2.2.2.1
    PU := fun t ht ↦ by
      obtain ⟨_, _, _, hVU, hPU⟩ := hUV (t : ℂ) (ofReal_mem_ball_Ioo ht)
      rw [← hG_eq t ht, hPU]; simp only [Matrix.mul_assoc, hVU, Matrix.mul_one]
      rw [hG_eq t₀ ⟨by linarith, by linarith⟩] }⟩⟩

private lemma katoOn_glue_Ioo {d : ℕ} {P : ℝ → Mat d} {a₁ a₂ b₁ b₂ c₁ c₂ c : ℝ}
    (ha : a₁ < a₂) (hov : a₂ < b₁) (hb : b₁ < b₂)
    (_hc₁ : c₁ ∈ Set.Ioo a₁ b₁) (_hc₂ : c₂ ∈ Set.Ioo a₂ b₂) (hc : c ∈ Set.Ioo a₁ b₂)
    (K₁ : KatoOn P (Set.Ioo a₁ b₁) c₁) (K₂ : KatoOn P (Set.Ioo a₂ b₂) c₂) :
    Nonempty (KatoOn P (Set.Ioo a₁ b₂) c) := by
  set mid : ℝ := (a₂ + b₁) / 2
  have hmid : mid ∈ Set.Ioo a₂ b₁ := ⟨by simp [mid]; linarith, by simp [mid]; linarith⟩
  let K₁' := K₁.rebase ⟨ha.trans hmid.1, hmid.2⟩; let K₂' := K₂.rebase ⟨hmid.1, hmid.2.trans hb⟩
  obtain ⟨hU_eq, hV_eq⟩ := KatoOn.eqOn_Ioo hmid
    (K₁'.mono fun _ ht ↦ ⟨ha.trans ht.1, ht.2⟩) (K₂'.mono fun _ ht ↦ ⟨ht.1, ht.2.trans hb⟩)
  have hlr : ∀ {t : ℝ}, t ∈ Set.Ioo a₁ b₂ →
      (t < (a₂ + b₁) / 2 ∧ t ∈ Set.Ioo a₁ b₁) ∨ (¬ t < (a₂ + b₁) / 2 ∧ t ∈ Set.Ioo a₂ b₂) :=
    fun ht ↦ mem_Ioo_left_or_right hov ht
  have hderiv_if : ∀ {F₁ F₂ dF₁ dF₂ : ℝ → Mat d}, (∀ t ∈ Set.Ioo a₂ b₁, F₁ t = F₂ t) →
      (∀ t ∈ Set.Ioo a₁ b₁, HasDerivAt F₁ (dF₁ t) t) →
      (∀ t ∈ Set.Ioo a₂ b₂, HasDerivAt F₂ (dF₂ t) t) → ∀ t ∈ Set.Ioo a₁ b₂,
      HasDerivAt (fun s ↦ if s < mid then F₁ s else F₂ s) (if t < mid then dF₁ t else dF₂ t) t := by
    intro F₁ F₂ dF₁ dF₂ heq hd₁ hd₂ t ht; rcases lt_or_ge t mid with htm | htm
    · exact ((hd₁ t ⟨ht.1, htm.trans hmid.2⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds htm) fun s hs ↦
          by simp [show s < mid from hs])).congr_deriv (by simp [htm])
    · refine ((hd₂ t ⟨hmid.1.trans_le htm, ht.2⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hmid.1.trans_le htm, ht.2⟩)
          fun s hs ↦ ?_)).congr_deriv (by simp [not_lt.mpr htm])
      split_ifs with hsm; · exact heq s ⟨hs.1, hsm.trans hmid.2⟩
      · rfl
  let K_glue : KatoOn P (Set.Ioo a₁ b₂) mid := {
    U := fun t ↦ if t < mid then K₁'.U t else K₂'.U t
    V := fun t ↦ if t < mid then K₁'.V t else K₂'.V t
    Uc := by simp [K₂'.Uc]
    Vc := by simp [K₂'.Vc]
    U_an := fun p q ↦ (analyticOnNhd_if_lt_mid hov (K₁'.U_an p q) (K₂'.U_an p q)
      (fun s hs ↦ congrFun (congrFun (hU_eq s hs) p) q)).congr isOpen_Ioo fun t _ ↦ by
        simp only [mid]; split_ifs <;> rfl
    V_an := fun p q ↦ (analyticOnNhd_if_lt_mid hov (K₁'.V_an p q) (K₂'.V_an p q)
      (fun s hs ↦ congrFun (congrFun (hV_eq s hs) p) q)).congr isOpen_Ioo fun t _ ↦ by
        simp only [mid]; split_ifs <;> rfl
    dU := fun t ht ↦ (hderiv_if hU_eq K₁'.dU K₂'.dU t ht).congr_deriv (by split_ifs <;> rfl)
    dV := fun t ht ↦ (hderiv_if hV_eq K₁'.dV K₂'.dV t ht).congr_deriv (by split_ifs <;> rfl)
    UV := fun t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [mid, hm, K₁'.UV t h]; simp [mid, hm, K₂'.UV t h]]
    VU := fun t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [mid, hm, K₁'.VU t h]; simp [mid, hm, K₂'.VU t h]]
    PU := fun t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [mid, hm, K₁'.PU t h]; simp [mid, hm, K₂'.PU t h]] }
  exact ⟨K_glue.rebase hc⟩

public section
/-- Existence of a global real-analytic Kato intertwiner `U, V : ℝ → Matrix (Fin d) (Fin d) ℂ` for
an analytic family of idempotent matrices `P : ℝ → Matrix (Fin d) (Fin d) ℂ`, preserving real
entries when `P` is real-valued. -/
theorem exists_global_kato_intertwiner {d : ℕ} {P : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ P t a b) Set.univ)
    (hP_idem : ∀ t : ℝ, P t * P t = P t) :
    ∃ U V : ℝ → Matrix (Fin d) (Fin d) ℂ,
      (∀ a b, AnalyticOnNhd ℝ (fun t ↦ U t a b) Set.univ) ∧
      (∀ t : ℝ, U t * V t = 1 ∧ V t * U t = 1 ∧ P t * U t = U t * P 0) ∧
      ((∀ t a b, (P t a b).im = 0) → ∀ t a b, (U t a b).im = 0) := by
  have h0_mem : ∀ N : ℕ, (0 : ℝ) ∈ unitIoo N := fun N ↦
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], by linarith [Nat.cast_nonneg (α := ℝ) N]⟩
  let K_N : ∀ N : ℕ, KatoOn P (unitIoo N) 0 := fun N ↦
    (Classical.choice (exists_global_unitIoo_of_local_glue
      (Q := fun a b ↦ Nonempty (KatoOn P (Set.Ioo a b) ((a + b) / 2)))
      (fun ha hb hab ⟨K⟩ ↦ ⟨(K.rebase ⟨by linarith, by linarith⟩).mono
        fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
      (fun t₀ ↦ let ⟨ρ, hρ, hK⟩ := exists_local_katoOn hP_an hP_idem t₀
        ⟨ρ, hρ, hK.elim fun K ↦ ⟨by simpa [add_sub_add_comm] using K⟩⟩)
      (fun ha hov hb ⟨K₁⟩ ⟨K₂⟩ ↦ katoOn_glue_Ioo ha hov hb ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ K₁ K₂) N)).rebase
      (c' := 0) (h0_mem N)
  exact ⟨fun t ↦ (K_N (Nat.floor |t|)).U t, fun t ↦ (K_N (Nat.floor |t|)).V t,
    fun p q ↦ analyticOnNhd_glue_unitIoo (f := fun N t ↦ (K_N N).U t p q)
      (fun hle t ht ↦ congrFun (congrFun ((KatoOn.eqOn_Ioo (h0_mem _) (K_N _)
        ((K_N _).mono (unitIoo_mono hle))).1 t ht) p) q) (fun N ↦ (K_N N).U_an p q),
    fun t ↦ ⟨(K_N _).UV t (mem_unitIoo_floor t), (K_N _).VU t (mem_unitIoo_floor t),
      (K_N _).PU t (mem_unitIoo_floor t)⟩,
    fun hr t ↦ (K_N _).im_zero (h0_mem _) hP_an hr t (mem_unitIoo_floor t)⟩
end

end GlobalKatoIntertwiner

/-! ### Real-Analytic Complex Gram–Schmidt Orthonormalization -/

section ComplexGramSchmidt

private lemma analyticAt_inner_complex {d : ℕ} {u v : ℝ → Fin d → ℂ} {p : ℝ}
    (hu : ∀ a, AnalyticAt ℝ (fun t ↦ u t a) p) (hv : ∀ a, AnalyticAt ℝ (fun t ↦ v t a) p) :
    AnalyticAt ℝ (fun t ↦ ⟪toEuc (u t), toEuc (v t)⟫_ℂ) p := by
  rw [show (fun t ↦ ⟪toEuc (u t), toEuc (v t)⟫_ℂ) = fun t ↦ ∑ a : Fin d, star (u t a) * v t a by
    funext t; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]]
  exact Finset.analyticAt_fun_sum _ fun a _ ↦ ((Complex.conjCLE.analyticAt _).comp (hu a)).fun_mul
    (hv a)

private lemma analyticAt_norm_complex_of_ne_zero {d : ℕ} {u : ℝ → Fin d → ℂ} {p : ℝ}
    (hu : ∀ a, AnalyticAt ℝ (fun t ↦ u t a) p) (hne : toEuc (u p) ≠ 0) :
    AnalyticAt ℝ (fun t ↦ ‖toEuc (u t)‖) p := by
  have hf_eq : ∀ t : ℝ, (⟪toEuc (u t), toEuc (u t)⟫_ℂ).re = ‖toEuc (u t)‖ ^ 2 :=
    fun t ↦ by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hfp : 0 < (⟪toEuc (u p), toEuc (u p)⟫_ℂ).re :=
    hf_eq p ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hf_an : AnalyticAt ℝ (fun t ↦ (⟪toEuc (u t), toEuc (u t)⟫_ℂ).re) p :=
    (Complex.reCLM.analyticAt _).comp (analyticAt_inner_complex hu hu)
  refine ((((analyticAt_log hfp).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').comp_of_eq
    hf_an rfl).congr ?_
  filter_upwards [hf_an.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hfp)] with t ht
  have ht' : 0 < (⟪toEuc (u t), toEuc (u t)⟫_ℂ).re := ht
  change Real.exp (Real.log _ * (1 / 2)) = ‖toEuc (u t)‖
  rw [← Real.rpow_def_of_pos ht', ← Real.sqrt_eq_rpow, hf_eq t]
  exact Real.sqrt_sq (norm_nonneg _)

public section
/-- Complex Gram–Schmidt orthonormalization of an analytic linearly independent family on `ℝ` is
globally real-analytic, pointwise orthonormal, preserves the span, and preserves real-valuedness. -/
theorem analyticOnNhd_gramSchmidtNormed_complex {m d : ℕ} {x : Fin m → ℝ → Fin d → ℂ}
    (hx : ∀ i a, AnalyticOnNhd ℝ (fun t ↦ x i t a) Set.univ)
    (hli : ∀ t : ℝ, LinearIndependent ℂ (fun i ↦ WithLp.toLp 2 (x i t) :
      Fin m → EuclideanSpace ℂ (Fin d))) :
    let ψ : Fin m → ℝ → EuclideanSpace ℂ (Fin d) :=
      fun k t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ WithLp.toLp 2 (x i t)) k
    (∀ k a, AnalyticOnNhd ℝ (fun t ↦ (ψ k t).ofLp a) Set.univ) ∧
    (∀ t : ℝ, Orthonormal ℂ (fun k ↦ ψ k t)) ∧
    (∀ t : ℝ, Submodule.span ℂ (Set.range fun k ↦ ψ k t) =
      Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (x i t))) ∧
    ((∀ i t a, (x i t a).im = 0) → ∀ k t a, ((ψ k t).ofLp a).im = 0) := by
  intro ψ
  let gs : Fin m → ℝ → EuclideanSpace ℂ (Fin d) :=
    fun k t ↦ InnerProductSpace.gramSchmidt ℂ (fun i ↦ toEuc (x i t)) k
  have him : ∀ {u v : EuclideanSpace ℂ (Fin d)},
      (∀ b, (u.ofLp b).im = 0) → (∀ b, (v.ofLp b).im = 0) → (⟪u, v⟫_ℂ).im = 0 := fun hu hv ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.im_sum,
      Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hu b, hv b]; ring
  have hgs_entry : ∀ k t a, (gs k t).ofLp a = x k t a -
      ∑ i ∈ Finset.Iio k, (⟪gs i t, toEuc (x k t)⟫_ℂ / ⟪gs i t, gs i t⟫_ℂ) * (gs i t).ofLp a := by
    intro k t a
    have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → EuclideanSpace ℂ (Fin d)),
        (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := fun s f ↦ by
      induction s using Finset.induction_on <;> simp [*]
    rw [show gs k t = toEuc (x k t) - ∑ i ∈ Finset.Iio k,
        (⟪gs i t, toEuc (x k t)⟫_ℂ / ⟪gs i t, gs i t⟫_ℂ) • gs i t by
      dsimp only [gs]; rw [InnerProductSpace.gramSchmidt_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Submodule.starProjection_singleton, inner_self_eq_norm_sq_to_K]; push_cast; rfl]
    simp [hsum]
  have hgs_ind : ∀ n : ℕ, ∀ (k : Fin m), k.1 = n →
      (∀ a, AnalyticOnNhd ℝ (fun t ↦ (gs k t).ofLp a) Set.univ) ∧
      ((∀ i t b, (x i t b).im = 0) → ∀ t a, ((gs k t).ofLp a).im = 0) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨k, hk⟩ rfl; have hprev : ∀ i ∈ Finset.Iio (⟨k, hk⟩ : Fin m),
          (∀ a, AnalyticOnNhd ℝ (fun t ↦ (gs i t).ofLp a) Set.univ) ∧
          ((∀ j t b, (x j t b).im = 0) → ∀ t a, ((gs i t).ofLp a).im = 0) :=
        fun i hi ↦ ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) i rfl
      refine ⟨fun a t _ ↦ ((hx ⟨k, hk⟩ a t trivial).sub (Finset.analyticAt_fun_sum _ fun i hi ↦
          ((analyticAt_inner_complex (fun b ↦ (hprev i hi).1 b t trivial)
            (fun b ↦ hx ⟨k, hk⟩ b t trivial)).div
            (analyticAt_inner_complex (fun b ↦ (hprev i hi).1 b t trivial)
              (fun b ↦ (hprev i hi).1 b t trivial)) (inner_self_ne_zero.mpr
              (InnerProductSpace.gramSchmidt_ne_zero i (hli t)))).fun_mul
            ((hprev i hi).1 a t trivial))).congr
        (Filter.Eventually.of_forall fun s ↦ (hgs_entry ⟨k, hk⟩ s a).symm), fun hreal t a ↦ ?_⟩
      rw [hgs_entry ⟨k, hk⟩ t a, Complex.sub_im, Complex.im_sum, hreal ⟨k, hk⟩ t a, zero_sub,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Complex.mul_im, show (⟪gs i t, toEuc (x ⟨k, hk⟩ t)⟫_ℂ / ⟪gs i t, gs i t⟫_ℂ).im = 0 by
          rw [← Complex.conj_eq_iff_im, map_div₀,
            Complex.conj_eq_iff_im.mpr (him ((hprev i hi).2 hreal t) (fun b ↦ hreal _ t b)),
            Complex.conj_eq_iff_im.mpr (him ((hprev i hi).2 hreal t) ((hprev i hi).2 hreal t))],
          (hprev i hi).2 hreal t a]; ring
  refine ⟨fun k a t _ ↦ ?_, fun t ↦ InnerProductSpace.gramSchmidtNormed_orthonormal (hli t),
    fun t ↦ (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ) (fun i ↦ toEuc (x i t))).trans
      (InnerProductSpace.span_gramSchmidt ℂ (fun i ↦ toEuc (x i t))), fun hreal k t a ↦ by
      simp [ψ, gs, InnerProductSpace.gramSchmidtNormed, Complex.mul_im, ← Complex.ofReal_inv,
        (hgs_ind k.1 k rfl).2 hreal t a]⟩
  have hk_ne : gs k t ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero k (hli t)
  exact (((Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_norm_complex_of_ne_zero (fun b ↦ (hgs_ind k.1 k rfl).1 b t trivial) hk_ne)).inv
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk_ne))).fun_mul
    ((hgs_ind k.1 k rfl).1 a t trivial) |>.congr (Filter.Eventually.of_forall fun s ↦ by
      simp [ψ, gs, InnerProductSpace.gramSchmidtNormed])
end

end ComplexGramSchmidt

end Papers.arxiv_2512_00278
