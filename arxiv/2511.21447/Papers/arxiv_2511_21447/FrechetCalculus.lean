module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.Compactness
public import Papers.arxiv_2511_21447.NemytskiiCalculus
public import Papers.arxiv_2511_21447.SobolevFramework

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Differentiability of $J_{\lambda,\mu}$ and $\psi_{\lambda,\mu}$ on $W^{1,p}_0(\Omega)^2$

This module establishes $C^1$ Fréchet differentiability of the Euler functional $J_{\lambda,\mu}$
and the Nehari fibering functional $\psi_{\lambda,\mu}$ on
$W = W^{1,p}_0(\Omega) \times W^{1,p}_0(\Omega)$, the Euler–Lagrange equivalence
$J'_{\lambda,\mu}(u, v) = 0 \iff (u, v)$ is a weak solution of $(E_{\lambda,\mu})$, and the
radial derivative identity $\langle \psi'_{\lambda,\mu}(u, v), (u, v) \rangle =
p\|(u,v)\|^p - q(\lambda \int_\Omega f|u|^q + \mu \int_\Omega g|v|^q) -
(r+s)\int_\Omega h|u|^r|v|^s$ of Kazemipoor and Ebrahimi (`arXiv:2511.21447v1`, Section 2).

## Main declarations

* **Subcritical embedding & weight helpers**:
  `Papers.arxiv_2511_21447.subcriticalEmb`,
  `Papers.arxiv_2511_21447.coeFn_subcriticalEmb`,
  `Papers.arxiv_2511_21447.aeMeasurable_and_bdd_of_continuousOn_closure`.
* **Fréchet differentiability & Euler–Lagrange equivalence**:
  `Papers.arxiv_2511_21447.energyJDerivL`,
  `Papers.arxiv_2511_21447.energyJDerivL_apply`,
  `Papers.arxiv_2511_21447.hasFDerivAt_energyJ`,
  `Papers.arxiv_2511_21447.contDiff_one_energyJ`,
  `Papers.arxiv_2511_21447.fderiv_energyJ_self`,
  `Papers.arxiv_2511_21447.fderiv_energyJ_eq_zero_iff`,
  `Papers.arxiv_2511_21447.nehariPsiDerivL`,
  `Papers.arxiv_2511_21447.hasFDerivAt_nehariPsi`,
  `Papers.arxiv_2511_21447.contDiff_one_nehariPsi`,
  `Papers.arxiv_2511_21447.fderiv_nehariPsi_self`.

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 2 (weak formulation of
  $(E_{\lambda,\mu})$, Euler functional $J_{\lambda,\mu}$, Nehari functional $\psi_{\lambda,\mu}$,
  identities (1)–(2)):
  `Papers.arxiv_2511_21447.energyJDerivL`, `Papers.arxiv_2511_21447.hasFDerivAt_energyJ`,
  `Papers.arxiv_2511_21447.contDiff_one_energyJ`, `Papers.arxiv_2511_21447.fderiv_energyJ_self`,
  `Papers.arxiv_2511_21447.fderiv_energyJ_eq_zero_iff`,
  `Papers.arxiv_2511_21447.nehariPsiDerivL`, `Papers.arxiv_2511_21447.hasFDerivAt_nehariPsi`,
  `Papers.arxiv_2511_21447.contDiff_one_nehariPsi`,
  `Papers.arxiv_2511_21447.fderiv_nehariPsi_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section FrechetCalculus

variable {N : ℕ} [NeZero N]

private noncomputable local instance instNormedAddCommGroupW1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedAddCommGroup (W1p0 m Ω (ENNReal.ofReal p)) := inferInstance

private noncomputable local instance instNormedSpaceW1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) := inferInstance

private noncomputable local instance instNormedAddCommGroupSystemSobolevSpace
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedAddCommGroup (SystemSobolevSpace m Ω p) := inferInstance

private noncomputable local instance instNormedSpaceSystemSobolevSpace
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace ℝ (SystemSobolevSpace m Ω p) := inferInstance

/-- Subcritical embedding `W^{1,p}_0(Ω) →L[ℝ] L^l(Ω)` on a bounded open set `Ω`. -/
def subcriticalEmb (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p l : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal l)]
    (hsub : IsSubcriticalExponent N p l) :
    W1p0 m Ω (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal l) (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  subcriticalEmbL m hΩ p l hsub

/-- Almost-everywhere agreement of `subcriticalEmb` with `W1p.value`. -/
theorem coeFn_subcriticalEmb (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p l : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal l)]
    (hsub : IsSubcriticalExponent N p l)
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    subcriticalEmb m hΩ p l hsub u =ᵐ[m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.value u.1 :=
  coeFn_subcriticalEmbL m hΩ p l hsub u

omit [NeZero N] in
/-- Strong measurability and uniform `L^∞(Ω)` bound for a weight continuous on `closure Ω`. -/
theorem aeMeasurable_and_bdd_of_continuousOn_closure
    {m : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable w (m.restrict Ω) ∧
      ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |w x| ≤ M := by
  have hmeas : AEStronglyMeasurable w (m.restrict Ω) :=
    (hw.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hw
  refine ⟨hmeas, max M 0, le_max_right M 0, ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa only [Real.norm_eq_abs] using (hM x (subset_closure hx)).trans (le_max_left M 0)

private lemma singlePowerTerm_eq_weightedPowerIntegral
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hsub_q : IsSubcriticalExponent N p q)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    singlePowerTerm f g p q lam mu uv =
      lam * weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q uv.1) +
        mu * weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q uv.2) := by
  rw [singlePowerTerm_def, weightedPowerIntegral_def, weightedPowerIntegral_def]
  congr 2
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_subcriticalEmb m hΩ p q hsub_q uv.1] with x hx
    simp only [← hx]
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_subcriticalEmb m hΩ p q hsub_q uv.2] with x hx
    simp only [← hx]

private lemma coupledPowerTerm_eq_coupledPowerIntegral
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hsub_rs : IsSubcriticalExponent N p (r + s))
    (h : EuclideanSpace ℝ (Fin N) → ℝ) (uv : SystemSobolevSpace m Ω p) :
    coupledPowerTerm h p r s uv =
      coupledPowerIntegral h r s
        (subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
         subcriticalEmb m hΩ p (r + s) hsub_rs uv.2) := by
  rw [coupledPowerTerm_def, coupledPowerIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
    coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.2] with x hx₁ hx₂
  simp only [← hx₁, ← hx₂]

private lemma fact_one_le_ofReal {x : ℝ} (hx : 1 ≤ x) : Fact (1 ≤ ENNReal.ofReal x) :=
  ⟨ENNReal.one_le_ofReal.mpr hx⟩

private lemma fact_one_le_add {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    Fact (1 ≤ ENNReal.ofReal (r + s)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩

private noncomputable def sysFstL (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    SystemSobolevSpace m Ω p →L[ℝ] W1p0 m Ω (ENNReal.ofReal p) :=
  ContinuousLinearMap.fst ℝ _ _

private noncomputable def sysSndL (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    SystemSobolevSpace m Ω p →L[ℝ] W1p0 m Ω (ENNReal.ofReal p) :=
  ContinuousLinearMap.snd ℝ _ _

private lemma energyJ_eq_embedded
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hsub_q : IsSubcriticalExponent N p q) :
    energyJ (m := m) (Ω := Ω) f g h p q r s lam mu =
      fun w : SystemSobolevSpace m Ω p ↦
        ((1 / p) • ‖W1p.gradient w.1.1‖ ^ p + (1 / p) • ‖W1p.gradient w.2.1‖ ^ p) -
        ((lam / q) • weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q w.1) +
         (mu / q) • weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q w.2)) -
        (1 / (r + s)) • coupledPowerIntegral h r s
          (subcriticalEmb m hΩ p (r + s) hsub_rs w.1,
           subcriticalEmb m hΩ p (r + s) hsub_rs w.2) := by
  funext w
  simp only [smul_eq_mul]
  conv_lhs =>
    rw [energyJ_def, pGradNormPow_def, singlePowerTerm_eq_weightedPowerIntegral hΩ hsub_q,
      coupledPowerTerm_eq_coupledPowerIntegral hΩ hsub_rs]
  ring

private lemma nehariPsi_eq_embedded
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hsub_q : IsSubcriticalExponent N p q) :
    nehariPsi (m := m) (Ω := Ω) f g h p q r s lam mu =
      fun w : SystemSobolevSpace m Ω p ↦
        (‖W1p.gradient w.1.1‖ ^ p + ‖W1p.gradient w.2.1‖ ^ p) -
        (lam • weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q w.1) +
         mu • weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q w.2)) -
        coupledPowerIntegral h r s
          (subcriticalEmb m hΩ p (r + s) hsub_rs w.1,
           subcriticalEmb m hΩ p (r + s) hsub_rs w.2) := by
  funext w
  simp only [smul_eq_mul]
  conv_lhs =>
    rw [nehariPsi_def, pGradNormPow_def, singlePowerTerm_eq_weightedPowerIntegral hΩ hsub_q,
      coupledPowerTerm_eq_coupledPowerIntegral hΩ hsub_rs]

private def subcriticalEmbQ (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hqp : q < p) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    W1p0 m Ω (ENNReal.ofReal p) →L[ℝ] Lp ℝ (ENNReal.ofReal q) (m.restrict Ω) :=
  let _ := hFactQ
  subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)

private abbrev weightClosureBound (m : Measure (EuclideanSpace ℝ (Fin N)))
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw₀ : ContinuousOn w₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
  aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hw₀

private structure SystemCalculusData (m : Measure (EuclideanSpace ℝ (Fin N)))
    [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal (r + s))] where
  embQ : W1p0 m Ω (ENNReal.ofReal p) →L[ℝ] Lp ℝ (ENNReal.ofReal q) (m.restrict Ω)
  embRS : W1p0 m Ω (ENNReal.ofReal p) →L[ℝ] Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω)
  hf_b : AEStronglyMeasurable f (m.restrict Ω) ∧ ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |f x| ≤ M
  hg_b : AEStronglyMeasurable g (m.restrict Ω) ∧ ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |g x| ≤ M
  hh_b : AEStronglyMeasurable h (m.restrict Ω) ∧ ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |h x| ≤ M

private def mkSystemCalculusData (m : Measure (EuclideanSpace ℝ (Fin N)))
    [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (p q r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (hqp : q < p) (_ : 1 < r) (_ : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    let _ := hFactQ
    let _ := hFactRS
    SystemCalculusData m Ω f g h p q r s :=
  let _ := hFactQ
  let _ := hFactRS
  { embQ := subcriticalEmbQ m hΩ p q r s hFactQ hqp hprs hsub_rs
    embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
    hf_b := weightClosureBound m hΩ hf
    hg_b := weightClosureBound m hΩ hg
    hh_b := weightClosureBound m hΩ hh }

private lemma mkSystemCalculusData_embQ (m : Measure (EuclideanSpace ℝ (Fin N)))
    [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (p q r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (hqp : q < p) (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    let _ := hFactQ
    let _ := hFactRS
    (mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs).embQ =
      subcriticalEmbQ m hΩ p q r s hFactQ hqp hprs hsub_rs := rfl

private lemma mkSystemCalculusData_embRS (m : Measure (EuclideanSpace ℝ (Fin N)))
    [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (p q r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (hqp : q < p) (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    let _ := hFactQ
    let _ := hFactRS
    (mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs).embRS =
      subcriticalEmb m hΩ p (r + s) hsub_rs := rfl

/-- Bundled Fréchet derivative of `energyJ f g h p q r s lam mu` at `uv` on
`W^{1,p}_0(Ω) × W^{1,p}_0(Ω)`. -/
def energyJDerivL {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    SystemSobolevSpace m Ω p →L[ℝ] ℝ :=
  let hFactQ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)) := fact_one_le_add hr hs
  let d := mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs
  ((pLaplacePairingW1p0L hp uv.1).comp (sysFstL m Ω p) +
    (pLaplacePairingW1p0L hp uv.2).comp (sysSndL m Ω p)) -
    ((lam / q) • ((weightedPowerDerivL d.hf_b.1 d.hf_b.2 hq (d.embQ uv.1)).comp
        (d.embQ.comp (sysFstL m Ω p))) +
     (mu / q) • ((weightedPowerDerivL d.hg_b.1 d.hg_b.2 hq (d.embQ uv.2)).comp
        (d.embQ.comp (sysSndL m Ω p)))) -
    (1 / (r + s)) • ((coupledPowerDerivL d.hh_b.1 d.hh_b.2 hr hs (d.embRS uv.1, d.embRS uv.2)).comp
      ((d.embRS.comp (sysFstL m Ω p)).prod (d.embRS.comp (sysSndL m Ω p))))

private lemma energyJDerivL_eval {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv w : SystemSobolevSpace m Ω p) :
    energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv w =
      let _ := hFactQ
      let _ := hFactRS
      let d := mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs
      ((pLaplacePairingW1p0L hp uv.1) w.1 + (pLaplacePairingW1p0L hp uv.2) w.2) -
        ((lam / q) * (weightedPowerDerivL d.hf_b.1 d.hf_b.2 hq (d.embQ uv.1) (d.embQ w.1)) +
         (mu / q) * (weightedPowerDerivL d.hg_b.1 d.hg_b.2 hq (d.embQ uv.2) (d.embQ w.2))) -
        (1 / (r + s)) * (coupledPowerDerivL d.hh_b.1 d.hh_b.2 hr hs
          (d.embRS uv.1, d.embRS uv.2) (d.embRS w.1, d.embRS w.2)) := by
  dsimp only [energyJDerivL, sysFstL, sysSndL]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, smul_eq_mul]

private lemma weightedPowerDerivL_emb_apply
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw₀ : ContinuousOn w₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hsub_q : IsSubcriticalExponent N p q)
    (u v : W1p0 m Ω (ENNReal.ofReal p)) :
    let hw_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hw₀
    let embQ := subcriticalEmb m hΩ p q hsub_q
    weightedPowerDerivL hw_b.1 hw_b.2 hq (embQ u) (embQ v) =
      q * ∫ x in Ω, w₀ x * (|W1p.value u.1 x| ^ (q - 2) * W1p.value u.1 x) *
        W1p.value v.1 x ∂m := by
  dsimp only
  rw [weightedPowerDerivL_apply (a := w₀)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_subcriticalEmb m hΩ p q hsub_q u,
    coeFn_subcriticalEmb m hΩ p q hsub_q v] with x hx1 hx2
  simp only [← hx1, ← hx2]

private lemma coupledPowerDerivL_emb_apply
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hr : 1 < r) (hs : 1 < s) (hsub_rs : IsSubcriticalExponent N p (r + s))
    (uv w : SystemSobolevSpace m Ω p) :
    let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
    let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
    coupledPowerDerivL hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2) (embRS w.1, embRS w.2) =
      r * (∫ x in Ω, h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
        |W1p.value uv.2.1 x| ^ s * W1p.value w.1.1 x ∂m) +
      s * (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r *
        (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m) := by
  dsimp only
  rw [coupledPowerDerivL_apply (b := h)]
  congr 1
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.2,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs w.1] with x hx1 hx2 hx3
    simp only [← hx1, ← hx2, ← hx3]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.2,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs w.2] with x hx1 hx2 hx3
    simp only [← hx1, ← hx2, ← hx3]

private lemma scalar_inv_add_mul (a b c d e : ℝ) :
    (1 / a) * (b * c + d * e) = (b / a) * c + (d / a) * e := by ring

private lemma energyJDerivL_integrals {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv w : SystemSobolevSpace m Ω p) :
    (let _ := hFactQ
     let _ := hFactRS
     have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
     let embQ := subcriticalEmb m hΩ p q hsub_q
     let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
     let hf_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
     let hg_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
     let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
     ((pLaplacePairingW1p0L hp uv.1) w.1 + (pLaplacePairingW1p0L hp uv.2) w.2) -
       ((lam / q) * (weightedPowerDerivL hf_b.1 hf_b.2 hq (embQ uv.1) (embQ w.1)) +
        (mu / q) * (weightedPowerDerivL hg_b.1 hg_b.2 hq (embQ uv.2) (embQ w.2))) -
       (1 / (r + s)) * (coupledPowerDerivL hh_b.1 hh_b.2 hr hs
         (embRS uv.1, embRS uv.2) (embRS w.1, embRS w.2))) =
      (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient w.1.1 x⟫_ℝ ∂m) +
      (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient w.2.1 x⟫_ℝ ∂m) -
      lam * (∫ x in Ω, f x * (|W1p.value uv.1.1 x| ^ (q - 2) * W1p.value uv.1.1 x) *
        W1p.value w.1.1 x ∂m) -
      mu * (∫ x in Ω, g x * (|W1p.value uv.2.1 x| ^ (q - 2) * W1p.value uv.2.1 x) *
        W1p.value w.2.1 x ∂m) -
      (r / (r + s)) * (∫ x in Ω, h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
        |W1p.value uv.2.1 x| ^ s * W1p.value w.1.1 x ∂m) -
      (s / (r + s)) * (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r *
        (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m) := by
  let _ := hFactQ
  let _ := hFactRS
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  dsimp only
  have hg1 : (pLaplacePairingW1p0L hp uv.1) w.1 =
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient w.1.1 x⟫_ℝ ∂m := by
    rw [pLaplacePairingW1p0L_apply, pLaplacePairing_def,
      ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
  have hg2 : (pLaplacePairingW1p0L hp uv.2) w.2 =
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient w.2.1 x⟫_ℝ ∂m := by
    rw [pLaplacePairingW1p0L_apply, pLaplacePairing_def,
      ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
  have hf1 := weightedPowerDerivL_emb_apply hΩ hf hq hsub_q uv.1 w.1
  have hg1' := weightedPowerDerivL_emb_apply hΩ hg hq hsub_q uv.2 w.2
  have hh1 := coupledPowerDerivL_emb_apply hΩ hh hr hs hsub_rs uv w
  dsimp only at hf1 hg1' hh1
  have hc1 : (lam / q) * (q * ∫ x in Ω, f x *
      (|W1p.value uv.1.1 x| ^ (q - 2) * W1p.value uv.1.1 x) * W1p.value w.1.1 x ∂m) =
      lam * ∫ x in Ω, f x *
        (|W1p.value uv.1.1 x| ^ (q - 2) * W1p.value uv.1.1 x) * W1p.value w.1.1 x ∂m := by
    rw [← mul_assoc, div_mul_cancel₀ _ hq_pos.ne']
  have hc2 : (mu / q) * (q * ∫ x in Ω, g x *
      (|W1p.value uv.2.1 x| ^ (q - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m) =
      mu * ∫ x in Ω, g x *
        (|W1p.value uv.2.1 x| ^ (q - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m := by
    rw [← mul_assoc, div_mul_cancel₀ _ hq_pos.ne']
  have hc3 := scalar_inv_add_mul (r + s) r
    (∫ x in Ω, h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
      |W1p.value uv.2.1 x| ^ s * W1p.value w.1.1 x ∂m) s
    (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r *
      (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m)
  have h_grad : (pLaplacePairingW1p0L hp uv.1) w.1 + (pLaplacePairingW1p0L hp uv.2) w.2 =
      (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient w.1.1 x⟫_ℝ ∂m) +
      (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient w.2.1 x⟫_ℝ ∂m) :=
    congrArg₂ (· + ·) hg1 hg2
  have h_sing :
      (lam / q) * (weightedPowerDerivL
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf).1
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf).2 hq
        (subcriticalEmb m hΩ p q hsub_q uv.1) (subcriticalEmb m hΩ p q hsub_q w.1)) +
      (mu / q) * (weightedPowerDerivL
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg).1
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg).2 hq
        (subcriticalEmb m hΩ p q hsub_q uv.2) (subcriticalEmb m hΩ p q hsub_q w.2)) =
      lam * (∫ x in Ω, f x * (|W1p.value uv.1.1 x| ^ (q - 2) * W1p.value uv.1.1 x) *
        W1p.value w.1.1 x ∂m) +
      mu * (∫ x in Ω, g x * (|W1p.value uv.2.1 x| ^ (q - 2) * W1p.value uv.2.1 x) *
        W1p.value w.2.1 x ∂m) :=
    congrArg₂ (· + ·)
      ((congrArg ((lam / q) * ·) hf1).trans hc1)
      ((congrArg ((mu / q) * ·) hg1').trans hc2)
  have h_coup :
      (1 / (r + s)) * (coupledPowerDerivL
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh).1
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh).2 hr hs
        (subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
         subcriticalEmb m hΩ p (r + s) hsub_rs uv.2)
        (subcriticalEmb m hΩ p (r + s) hsub_rs w.1,
         subcriticalEmb m hΩ p (r + s) hsub_rs w.2)) =
      (r / (r + s)) * (∫ x in Ω, h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
        |W1p.value uv.2.1 x| ^ s * W1p.value w.1.1 x ∂m) +
      (s / (r + s)) * (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r *
        (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m) :=
    (congrArg ((1 / (r + s)) * ·) hh1).trans hc3
  exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) h_grad h_sing) h_coup).trans (by ring)

/-- Evaluation of `energyJDerivL` at a test pair `w = (φ₁, φ₂)`. -/
theorem energyJDerivL_apply {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv w : SystemSobolevSpace m Ω p) :
    energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv w =
      (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient w.1.1 x⟫_ℝ ∂m) +
      (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient w.2.1 x⟫_ℝ ∂m) -
      lam * (∫ x in Ω, f x * (|W1p.value uv.1.1 x| ^ (q - 2) * W1p.value uv.1.1 x) *
        W1p.value w.1.1 x ∂m) -
      mu * (∫ x in Ω, g x * (|W1p.value uv.2.1 x| ^ (q - 2) * W1p.value uv.2.1 x) *
        W1p.value w.2.1 x ∂m) -
      (r / (r + s)) * (∫ x in Ω, h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
        |W1p.value uv.2.1 x| ^ s * W1p.value w.1.1 x ∂m) -
      (s / (r + s)) * (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r *
        (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value w.2.1 x ∂m) :=
  (energyJDerivL_eval hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    (fact_one_le_ofReal hq.le) (fact_one_le_add hr hs) uv w).trans
    (energyJDerivL_integrals hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
      (fact_one_le_ofReal hq.le) (fact_one_le_add hr hs) uv w)

/-- Fréchet differentiability of `energyJ` on `W^{1,p}_0(Ω) × W^{1,p}_0(Ω)` with derivative
`energyJDerivL`. -/
theorem hasFDerivAt_energyJ {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    HasFDerivAt (energyJ (m := m) (Ω := Ω) f g h p q r s lam mu)
      (energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv) uv := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let _ : Fact (1 ≤ ENNReal.ofReal (r + s)) := fact_one_le_add hr hs
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  let embQ := subcriticalEmb m hΩ p q hsub_q
  let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
  let hf_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  let hg_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hgrad1 := ((hasFDerivAt_norm_gradient_rpow_w1p0 hp uv.1).comp uv
    ((sysFstL m Ω p).hasFDerivAt (x := uv))).const_smul (1 / p)
  have hgrad2 := ((hasFDerivAt_norm_gradient_rpow_w1p0 hp uv.2).comp uv
    ((sysSndL m Ω p).hasFDerivAt (x := uv))).const_smul (1 / p)
  have hsing1 := ((hasFDerivAt_weightedPowerIntegral hf_b.1 hf_b.2 hq (embQ uv.1)).comp uv
    ((embQ.comp (sysFstL m Ω p)).hasFDerivAt (x := uv))).const_smul (lam / q)
  have hsing2 := ((hasFDerivAt_weightedPowerIntegral hg_b.1 hg_b.2 hq (embQ uv.2)).comp uv
    ((embQ.comp (sysSndL m Ω p)).hasFDerivAt (x := uv))).const_smul (mu / q)
  have hcoup :=
    ((hasFDerivAt_coupledPowerIntegral hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2)).comp
      uv (((embRS.comp (sysFstL m Ω p)).prod (embRS.comp (sysSndL m Ω p))).hasFDerivAt
        (x := uv))).const_smul (1 / (r + s))
  rw [energyJ_eq_embedded hΩ f g h hsub_rs lam mu hsub_q]
  refine ((hgrad1.add hgrad2).sub (hsing1.add hsing2) |>.sub hcoup).congr_fderiv ?_
  dsimp only [energyJDerivL, embQ, embRS, hf_b, hg_b, hh_b, sysFstL, sysSndL]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mkSystemCalculusData_embQ, mkSystemCalculusData_embRS, subcriticalEmbQ]
  field_simp [hp_pos.ne']

/-- `C¹` regularity of `energyJ` on `W^{1,p}_0(Ω) × W^{1,p}_0(Ω)`. -/
theorem contDiff_one_energyJ {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    ContDiff ℝ 1 (energyJ (m := m) (Ω := Ω) f g h p q r s lam mu) := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let _ : Fact (1 ≤ ENNReal.ofReal (r + s)) := fact_one_le_add hr hs
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  let embQ := subcriticalEmb m hΩ p q hsub_q
  let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
  let hf_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  let hg_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hgrad1 :=
    ((contDiff_one_norm_gradient_rpow_w1p0 (m := m) (Ω := Ω) hp).comp
      (sysFstL m Ω p).contDiff).const_smul (1 / p)
  have hgrad2 :=
    ((contDiff_one_norm_gradient_rpow_w1p0 (m := m) (Ω := Ω) hp).comp
      (sysSndL m Ω p).contDiff).const_smul (1 / p)
  have hsing1 :=
    ((contDiff_one_weightedPowerIntegral hf_b.1 hf_b.2 hq).comp
      (embQ.comp (sysFstL m Ω p)).contDiff).const_smul (lam / q)
  have hsing2 :=
    ((contDiff_one_weightedPowerIntegral hg_b.1 hg_b.2 hq).comp
      (embQ.comp (sysSndL m Ω p)).contDiff).const_smul (mu / q)
  have hcoup :=
    ((contDiff_one_coupledPowerIntegral hh_b.1 hh_b.2 hr hs).comp
      ((embRS.comp (sysFstL m Ω p)).prod (embRS.comp (sysSndL m Ω p))).contDiff).const_smul
      (1 / (r + s))
  rw [energyJ_eq_embedded hΩ f g h hsub_rs lam mu hsub_q]
  exact ((hgrad1.add hgrad2).sub (hsing1.add hsing2)).sub hcoup

private lemma scalar_div_add_div_self {a b : ℝ} (hab : a + b ≠ 0) (x : ℝ) :
    (a / (a + b)) * x + (b / (a + b)) * x = x := by
  field_simp [hab]

private lemma energyJDerivL_self_eq {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv uv =
      nehariPsi (m := m) (Ω := Ω) f g h p q r s lam mu uv := by
  have hrs_pos : 0 < r + s := by linarith
  have happ := energyJDerivL_apply hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv uv
  have hp1 : 1 < ENNReal.ofReal p := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.one_ne_top]
    simpa using hp
  have hg1 : (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient uv.1.1 x⟫_ℝ ∂m) =
      ‖W1p.gradient uv.1.1‖ ^ p := by
    have hs1 := pLaplacePairing_self (m := m) (Ω := Ω) hp1 ENNReal.ofReal_ne_top uv.1.1
    rw [pLaplacePairing_def] at hs1
    simpa only [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] using hs1
  have hg2 : (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient uv.2.1 x⟫_ℝ ∂m) =
      ‖W1p.gradient uv.2.1‖ ^ p := by
    have hs2 := pLaplacePairing_self (m := m) (Ω := Ω) hp1 ENNReal.ofReal_ne_top uv.2.1
    rw [pLaplacePairing_def] at hs2
    simpa only [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] using hs2
  have hq1 : (∫ x in Ω, f x * (|W1p.value uv.1.1 x| ^ (q - 2) * W1p.value uv.1.1 x) *
      W1p.value uv.1.1 x ∂m) = ∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [mul_assoc, pLaplaceVec_real_mul_self hq])
  have hq2 : (∫ x in Ω, g x * (|W1p.value uv.2.1 x| ^ (q - 2) * W1p.value uv.2.1 x) *
      W1p.value uv.2.1 x ∂m) = ∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [mul_assoc, pLaplaceVec_real_mul_self hq])
  have hrs1 : (∫ x in Ω, h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
      |W1p.value uv.2.1 x| ^ s * W1p.value uv.1.1 x ∂m) =
      ∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      calc h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x) *
            |W1p.value uv.2.1 x| ^ s * W1p.value uv.1.1 x
          = h x * (|W1p.value uv.1.1 x| ^ (r - 2) * W1p.value uv.1.1 x * W1p.value uv.1.1 x) *
              |W1p.value uv.2.1 x| ^ s := by ring
        _ = h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s := by
            rw [pLaplaceVec_real_mul_self hr])
  have hrs2 : (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r *
      (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value uv.2.1 x ∂m) =
      ∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      calc h x * |W1p.value uv.1.1 x| ^ r *
            (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x) * W1p.value uv.2.1 x
          = h x * |W1p.value uv.1.1 x| ^ r *
              (|W1p.value uv.2.1 x| ^ (s - 2) * W1p.value uv.2.1 x * W1p.value uv.2.1 x) := by ring
        _ = h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s := by
            rw [pLaplaceVec_real_mul_self hs])
  have hc := scalar_div_add_div_self hrs_pos.ne'
    (∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m)
  have h1 := congrArg (lam * ·) hq1
  have h2 := congrArg (mu * ·) hq2
  have h3 := congrArg ((r / (r + s)) * ·) hrs1
  have h4 := congrArg ((s / (r + s)) * ·) hrs2
  rw [nehariPsi_def, pGradNormPow_def, singlePowerTerm_def, coupledPowerTerm_def]
  linarith [happ, hg1, hg2, h1, h2, h3, h4, hc]

/-- Identity (1): `fderiv ℝ (energyJ ...) uv uv = nehariPsi ... uv`. -/
theorem fderiv_energyJ_self {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    fderiv ℝ (energyJ (m := m) (Ω := Ω) f g h p q r s lam mu) uv uv =
      nehariPsi (m := m) (Ω := Ω) f g h p q r s lam mu uv := by
  rw [(hasFDerivAt_energyJ hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv).fderiv]
  exact energyJDerivL_self_eq hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv

omit [NeZero N] in
private lemma integral_inner_pLaplaceVec_gradient_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p0 m Ω (ENNReal.ofReal p)) :
    (∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient u.1 x),
      W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x⟫_ℝ ∂m) = 0 := by
  have hg0 : W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 := by
    rw [Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]
  rw [hg0]
  have hae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u.1 x),
      (0 : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
        (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) x⟫_ℝ) =ᵐ[m.restrict Ω]
      (fun _ ↦ (0 : ℝ)) :=
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
      dsimp only
      rw [hx, Pi.zero_apply, inner_zero_right]
  rw [integral_congr_ae hae, integral_zero]

omit [NeZero N] in
private lemma integral_mul_value_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (w₀ : EuclideanSpace ℝ (Fin N) → ℝ) :
    (∫ x in Ω, w₀ x * W1p.value (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x ∂m) = 0 := by
  have hv0 : W1p.value (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  rw [hv0]
  have hae : (fun x ↦ w₀ x *
      (0 : Lp ℝ (ENNReal.ofReal p)
        (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) x) =ᵐ[m.restrict Ω]
      (fun _ ↦ (0 : ℝ)) :=
    (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
      (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
      dsimp only
      rw [hx, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

private lemma fderiv_energyJ_eq_zero_mp_fst
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p)
    (h0 : energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv = 0)
    (φ : W1p0 m Ω (ENNReal.ofReal p)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient φ.1 x⟫_ℝ ∂m =
      lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x * (|W1p.value (mu := m) uv.1.1 x| ^ (q - 2) * W1p.value (mu := m) uv.1.1 x) *
            W1p.value (mu := m) φ.1 x ∂m +
      (r / (r + s)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          h x * (|W1p.value (mu := m) uv.1.1 x| ^ (r - 2) * W1p.value (mu := m) uv.1.1 x) *
            |W1p.value (mu := m) uv.2.1 x| ^ s * W1p.value (mu := m) φ.1 x ∂m := by
  have h1 := congrArg (fun L ↦ L (φ, 0)) h0
  conv_lhs at h1 => rw [energyJDerivL_apply]
  simp only [zero_apply, integral_inner_pLaplaceVec_gradient_zero,
    integral_mul_value_zero, mul_zero, add_zero, sub_zero] at h1
  linarith

private lemma fderiv_energyJ_eq_zero_mp_snd
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p)
    (h0 : energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv = 0)
    (φ : W1p0 m Ω (ENNReal.ofReal p)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient φ.1 x⟫_ℝ ∂m =
      mu * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g x * (|W1p.value (mu := m) uv.2.1 x| ^ (q - 2) * W1p.value (mu := m) uv.2.1 x) *
            W1p.value (mu := m) φ.1 x ∂m +
      (s / (r + s)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          h x * |W1p.value (mu := m) uv.1.1 x| ^ r *
            (|W1p.value (mu := m) uv.2.1 x| ^ (s - 2) * W1p.value (mu := m) uv.2.1 x) *
            W1p.value (mu := m) φ.1 x ∂m := by
  have h2 := congrArg (fun L ↦ L (0, φ)) h0
  conv_lhs at h2 => rw [energyJDerivL_apply]
  simp only [zero_apply, integral_inner_pLaplaceVec_gradient_zero,
    integral_mul_value_zero, mul_zero, zero_add, sub_zero] at h2
  linarith

private lemma sub_add_sub_eq_zero_of_eq {a1 a2 b1 b2 c1 c2 : ℝ}
    (h1 : a1 = b1 + c1) (h2 : a2 = b2 + c2) :
    a1 + a2 - b1 - b2 - c1 - c2 = 0 := by
  rw [h1, h2]; ring

private lemma fderiv_energyJ_eq_zero_mpr
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p)
    (hsol : IsWeakSolutionSystem f g h p q r s lam mu uv) :
    energyJDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv = 0 := by
  obtain ⟨h1, h2⟩ := (isWeakSolutionSystem_iff f g h p q r s lam mu uv).mp hsol
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [zero_apply]
  exact (energyJDerivL_apply hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv w).trans
    (sub_add_sub_eq_zero_of_eq (h1 w.1) (h2 w.2))

/-- Critical points of `energyJ` are precisely weak solutions of `(E_{λ,μ})`. -/
theorem fderiv_energyJ_eq_zero_iff {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    fderiv ℝ (energyJ (m := m) (Ω := Ω) f g h p q r s lam mu) uv = 0 ↔
      IsWeakSolutionSystem f g h p q r s lam mu uv := by
  rw [(hasFDerivAt_energyJ hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv).fderiv]
  refine ⟨fun h0 ↦ (isWeakSolutionSystem_iff f g h p q r s lam mu uv).mpr
    ⟨fderiv_energyJ_eq_zero_mp_fst hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv h0,
     fderiv_energyJ_eq_zero_mp_snd hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv h0⟩,
    fderiv_energyJ_eq_zero_mpr hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv⟩

/-- Bundled Fréchet derivative of `nehariPsi f g h p q r s lam mu` at `uv`. -/
def nehariPsiDerivL {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    SystemSobolevSpace m Ω p →L[ℝ] ℝ :=
  let hFactQ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)) := fact_one_le_add hr hs
  let d := mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs
  (p • ((pLaplacePairingW1p0L hp uv.1).comp (sysFstL m Ω p) +
    (pLaplacePairingW1p0L hp uv.2).comp (sysSndL m Ω p))) -
    (lam • ((weightedPowerDerivL d.hf_b.1 d.hf_b.2 hq (d.embQ uv.1)).comp
        (d.embQ.comp (sysFstL m Ω p))) +
     mu • ((weightedPowerDerivL d.hg_b.1 d.hg_b.2 hq (d.embQ uv.2)).comp
        (d.embQ.comp (sysSndL m Ω p)))) -
    ((coupledPowerDerivL d.hh_b.1 d.hh_b.2 hr hs (d.embRS uv.1, d.embRS uv.2)).comp
      ((d.embRS.comp (sysFstL m Ω p)).prod (d.embRS.comp (sysSndL m Ω p))))

/-- Evaluation formula for `nehariPsiDerivL`. -/
theorem nehariPsiDerivL_apply {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv w : SystemSobolevSpace m Ω p) :
    nehariPsiDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv w =
      let _ := hFactQ
      let _ := hFactRS
      let embQ :=
        subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)
      let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
      let hf_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
      let hg_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
      let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
      p * (pLaplacePairingW1p0L hp uv.1 w.1 + pLaplacePairingW1p0L hp uv.2 w.2) -
        (lam * weightedPowerDerivL hf_b.1 hf_b.2 hq (embQ uv.1) (embQ w.1) +
         mu * weightedPowerDerivL hg_b.1 hg_b.2 hq (embQ uv.2) (embQ w.2)) -
        coupledPowerDerivL hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2)
          (embRS w.1, embRS w.2) := by
  dsimp only [nehariPsiDerivL, mkSystemCalculusData, subcriticalEmbQ, sysFstL, sysSndL]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, smul_eq_mul]

/-- Fréchet differentiability of `nehariPsi` on `W^{1,p}_0(Ω) × W^{1,p}_0(Ω)`. -/
theorem hasFDerivAt_nehariPsi {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    HasFDerivAt (nehariPsi (m := m) (Ω := Ω) f g h p q r s lam mu)
      (nehariPsiDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv) uv := by
  let hFactQ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)) := fact_one_le_add hr hs
  let d := mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs
  have hgrad1 := ((hasFDerivAt_norm_gradient_rpow_w1p0 hp uv.1).comp uv
    ((sysFstL m Ω p).hasFDerivAt (x := uv)))
  have hgrad2 := ((hasFDerivAt_norm_gradient_rpow_w1p0 hp uv.2).comp uv
    ((sysSndL m Ω p).hasFDerivAt (x := uv)))
  have hsing1 := ((hasFDerivAt_weightedPowerIntegral d.hf_b.1 d.hf_b.2 hq (d.embQ uv.1)).comp uv
    ((d.embQ.comp (sysFstL m Ω p)).hasFDerivAt (x := uv))).const_smul lam
  have hsing2 := ((hasFDerivAt_weightedPowerIntegral d.hg_b.1 d.hg_b.2 hq (d.embQ uv.2)).comp uv
    ((d.embQ.comp (sysSndL m Ω p)).hasFDerivAt (x := uv))).const_smul mu
  have hcoup := (hasFDerivAt_coupledPowerIntegral d.hh_b.1 d.hh_b.2 hr hs
      (d.embRS uv.1, d.embRS uv.2)).comp
    uv (((d.embRS.comp (sysFstL m Ω p)).prod (d.embRS.comp (sysSndL m Ω p))).hasFDerivAt (x := uv))
  rw [nehariPsi_eq_embedded hΩ f g h hsub_rs lam mu
    (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)]
  refine ((hgrad1.add hgrad2).sub (hsing1.add hsing2) |>.sub hcoup).congr_fderiv ?_
  dsimp only [nehariPsiDerivL, d, sysFstL, sysSndL]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- `C¹` regularity of `nehariPsi` on `W^{1,p}_0(Ω) × W^{1,p}_0(Ω)`. -/
theorem contDiff_one_nehariPsi {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    ContDiff ℝ 1 (nehariPsi (m := m) (Ω := Ω) f g h p q r s lam mu) := by
  let hFactQ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  let hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)) := fact_one_le_add hr hs
  let d := mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs
  have hgrad1 :=
    (contDiff_one_norm_gradient_rpow_w1p0 (m := m) (Ω := Ω) hp).comp (sysFstL m Ω p).contDiff
  have hgrad2 :=
    (contDiff_one_norm_gradient_rpow_w1p0 (m := m) (Ω := Ω) hp).comp (sysSndL m Ω p).contDiff
  have hsing1 :=
    ((contDiff_one_weightedPowerIntegral d.hf_b.1 d.hf_b.2 hq).comp
      (d.embQ.comp (sysFstL m Ω p)).contDiff).const_smul lam
  have hsing2 :=
    ((contDiff_one_weightedPowerIntegral d.hg_b.1 d.hg_b.2 hq).comp
      (d.embQ.comp (sysSndL m Ω p)).contDiff).const_smul mu
  have hcoup :=
    (contDiff_one_coupledPowerIntegral d.hh_b.1 d.hh_b.2 hr hs).comp
      ((d.embRS.comp (sysFstL m Ω p)).prod (d.embRS.comp (sysSndL m Ω p))).contDiff
  rw [nehariPsi_eq_embedded hΩ f g h hsub_rs lam mu
    (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)]
  exact ((hgrad1.add hgrad2).sub (hsing1.add hsing2)).sub hcoup

private lemma nehariPsiDerivL_eval {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv : SystemSobolevSpace m Ω p) :
    nehariPsiDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv uv =
      let _ := hFactQ
      let _ := hFactRS
      let d := mkSystemCalculusData m hΩ hf hg hh p q r s hFactQ hFactRS hqp hr hs hprs hsub_rs
      p * ((pLaplacePairingW1p0L hp uv.1) uv.1 + (pLaplacePairingW1p0L hp uv.2) uv.2) -
        (lam * (weightedPowerDerivL d.hf_b.1 d.hf_b.2 hq (d.embQ uv.1) (d.embQ uv.1)) +
         mu * (weightedPowerDerivL d.hg_b.1 d.hg_b.2 hq (d.embQ uv.2) (d.embQ uv.2))) -
        coupledPowerDerivL d.hh_b.1 d.hh_b.2 hr hs
          (d.embRS uv.1, d.embRS uv.2) (d.embRS uv.1, d.embRS uv.2) := by
  dsimp only [nehariPsiDerivL, mkSystemCalculusData, sysFstL, sysSndL]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, smul_eq_mul]

private lemma weightedPowerDerivL_emb_self
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw₀ : ContinuousOn w₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hsub_q : IsSubcriticalExponent N p q)
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    let hw_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hw₀
    let embQ := subcriticalEmb m hΩ p q hsub_q
    weightedPowerDerivL hw_b.1 hw_b.2 hq (embQ u) (embQ u) =
      q * weightedPowerIntegral w₀ q (embQ u) := by
  dsimp only
  exact weightedPowerDerivL_self (a := w₀) _ _ hq _

private lemma coupledPowerDerivL_emb_self
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hr : 1 < r) (hs : 1 < s) (hsub_rs : IsSubcriticalExponent N p (r + s))
    (uv : SystemSobolevSpace m Ω p) :
    let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
    let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
    coupledPowerDerivL hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2) (embRS uv.1, embRS uv.2) =
      (r + s) * coupledPowerIntegral h r s (embRS uv.1, embRS uv.2) := by
  dsimp only
  exact coupledPowerDerivL_self (b := h) _ _ hr hs _

private lemma scalar_nehari_self_alg (p q rs lam mu g1 g2 i1 i2 i3 : ℝ) :
    p * (g1 + g2) - (lam * (q * i1) + mu * (q * i2)) - rs * i3 =
      (p * (g1 + g2) - q * (lam * i1 + mu * i2)) - rs * i3 := by ring

private lemma nehariPsiDerivL_mid {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv : SystemSobolevSpace m Ω p) :
    let _ := hFactQ
    let _ := hFactRS
    have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
    nehariPsiDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv uv =
      p * (‖W1p.gradient uv.1.1‖ ^ p + ‖W1p.gradient uv.2.1‖ ^ p) -
      (lam * (q * weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q uv.1)) +
       mu * (q * weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q uv.2))) -
      (r + s) * coupledPowerIntegral h r s
        (subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
         subcriticalEmb m hΩ p (r + s) hsub_rs uv.2) := by
  let _ := hFactQ
  let _ := hFactRS
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  have hev := nehariPsiDerivL_eval hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    hFactQ hFactRS uv
  dsimp only at hev ⊢
  have hg1 : (pLaplacePairingW1p0L hp uv.1) uv.1 = ‖W1p.gradient uv.1.1‖ ^ p :=
    pLaplacePairingW1p0L_self hp uv.1
  have hg2 : (pLaplacePairingW1p0L hp uv.2) uv.2 = ‖W1p.gradient uv.2.1‖ ^ p :=
    pLaplacePairingW1p0L_self hp uv.2
  have hf1 := weightedPowerDerivL_emb_self hΩ hf hq hsub_q uv.1
  have hg1' := weightedPowerDerivL_emb_self hΩ hg hq hsub_q uv.2
  have hh1 := coupledPowerDerivL_emb_self hΩ hh hr hs hsub_rs uv
  dsimp only at hf1 hg1' hh1
  have h_grad : p * ((pLaplacePairingW1p0L hp uv.1) uv.1 + (pLaplacePairingW1p0L hp uv.2) uv.2) =
      p * (‖W1p.gradient uv.1.1‖ ^ p + ‖W1p.gradient uv.2.1‖ ^ p) :=
    congrArg (p * ·) (congrArg₂ (· + ·) hg1 hg2)
  have h_sing :
      lam * (weightedPowerDerivL
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf).1
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf).2 hq
        (subcriticalEmb m hΩ p q hsub_q uv.1) (subcriticalEmb m hΩ p q hsub_q uv.1)) +
      mu * (weightedPowerDerivL
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg).1
        (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg).2 hq
        (subcriticalEmb m hΩ p q hsub_q uv.2) (subcriticalEmb m hΩ p q hsub_q uv.2)) =
      lam * (q * weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q uv.1)) +
      mu * (q * weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q uv.2)) :=
    congrArg₂ (· + ·) (congrArg (lam * ·) hf1) (congrArg (mu * ·) hg1')
  exact hev.trans (congrArg₂ (· - ·) (congrArg₂ (· - ·) h_grad h_sing) hh1)

private lemma nehariDerivSelf_eq_embedded
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hqp : q < p) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv : SystemSobolevSpace m Ω p) :
    let _ := hFactQ
    let _ := hFactRS
    have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
    nehariDerivSelf (m := m) (Ω := Ω) f g h p q r s lam mu uv =
      (p * (‖W1p.gradient uv.1.1‖ ^ p + ‖W1p.gradient uv.2.1‖ ^ p) -
       q * (lam * weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q uv.1) +
            mu * weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q uv.2))) -
      (r + s) * coupledPowerIntegral h r s
        (subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
         subcriticalEmb m hΩ p (r + s) hsub_rs uv.2) := by
  let _ := hFactQ
  let _ := hFactRS
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  dsimp only
  have h1 := singlePowerTerm_eq_weightedPowerIntegral (m := m) hΩ hsub_q f g lam mu uv
  have h2 := coupledPowerTerm_eq_coupledPowerIntegral (m := m) hΩ hsub_rs h uv
  rw [nehariDerivSelf_def, pGradNormPow_def]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·) rfl (congrArg (q * ·) h1))
    (congrArg ((r + s) * ·) h2)

private lemma nehariPsiDerivL_self_eq {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (hFactQ : Fact (1 ≤ ENNReal.ofReal q))
    (hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s)))
    (uv : SystemSobolevSpace m Ω p) :
    nehariPsiDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv uv =
      nehariDerivSelf (m := m) (Ω := Ω) f g h p q r s lam mu uv := by
  let _ := hFactQ
  let _ := hFactRS
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  have h1 := nehariPsiDerivL_mid hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    hFactQ hFactRS uv
  have h2 := nehariDerivSelf_eq_embedded hΩ f g h hqp hprs hsub_rs lam mu
    hFactQ hFactRS uv
  dsimp only at h1 h2
  have h_alg := scalar_nehari_self_alg p q (r + s) lam mu
    (‖W1p.gradient uv.1.1‖ ^ p) (‖W1p.gradient uv.2.1‖ ^ p)
    (weightedPowerIntegral f q (subcriticalEmb m hΩ p q hsub_q uv.1))
    (weightedPowerIntegral g q (subcriticalEmb m hΩ p q hsub_q uv.2))
    (coupledPowerIntegral h r s
      (subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
       subcriticalEmb m hΩ p (r + s) hsub_rs uv.2))
  linarith [h1, h2, h_alg]

/-- Radial derivative identity `fderiv ℝ (nehariPsi ...) uv uv = nehariDerivSelf ... uv`. -/
theorem fderiv_nehariPsi_self {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : SystemSobolevSpace m Ω p) :
    fderiv ℝ (nehariPsi (m := m) (Ω := Ω) f g h p q r s lam mu) uv uv =
      nehariDerivSelf (m := m) (Ω := Ω) f g h p q r s lam mu uv := by
  rw [(hasFDerivAt_nehariPsi hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv).fderiv]
  exact nehariPsiDerivL_self_eq hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    (fact_one_le_ofReal hq.le) (fact_one_le_add hr hs) uv

end FrechetCalculus

end Papers.arxiv_2511_21447
