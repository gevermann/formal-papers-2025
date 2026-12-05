module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19713.SeedIntegral
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import TauCeti.Analysis.Contour.Cycle.Fubini
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Bailey Lemma, $SU(2)$ Operator Composition, and Seed Bailey Pairs

This module formalizes Section 2 (`main.tex:160–268`) of `arXiv:2510.19713v1`:

1. **Abstract Bailey lemma (`main.tex:160–189, 246–256`)**: `bailey_lemma_of_line248`,
   `bailey_lemma_id`, `bailey_intertwine_of_commutes`, and `bailey_tilde_pair_of_commutes` prove
   that `IsBaileyPair M α β t` generates a Bailey chain under `OpCommutes M I` using the
   consistent rule $\beta'(x; ts) = I(t^{-1}) M(s)_{x;z} I(st)\beta(z; t)$ (`main.tex:248`,
   resolving the `I(s⁻¹)` typographical slip at `main.tex:177`; see `Errata.lean` for the
   counterexample to the literal `main.tex:177` formula).
2. **Concrete $SU(2)$ operator composition (Eq. (9), `main.tex:184–210`)**:
   `mOp_comp_eq_of_swap` proves $M(s)_{w;z} M(t)_{z;x} f(x) = M(st)_{w;x} f(x)$ via
   `TauCeti.Contour.Cycle.integral_integral_swap` and `decoration_equation`, with
   `mOp_comp_two_flavor_seq` applying it sequentially and `mOp_comp_annulus_witness` proving joint
   satisfiability on an explicit concentric annulus and circle.
3. **Cauchy-kernel seed evaluation (`main.tex:234–268`)**: `mOp_cauchyDirac_eq_mSeed`,
   `mOp_cauchyDirac_witness`, `bailey_seed_identity`, and `bailey_tilde_pair_id` derive
   $M(t)_{z;x} \delta(x - u) = M(t; z; u)$ via
   `TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous`.

## Main declarations

* `Papers.arxiv_2510_19713.bailey_lemma_of_line248`, `bailey_lemma_id`
* `Papers.arxiv_2510_19713.bailey_intertwine_of_commutes`, `bailey_tilde_pair_of_commutes`
* `Papers.arxiv_2510_19713.mOp_comp_eq_of_swap`, `mOp_comp_two_flavor_seq`,
  `mOp_comp_annulus_witness`
* `Papers.arxiv_2510_19713.mOp_cauchyDirac_eq_mSeed`, `mOp_cauchyDirac_witness`,
  `bailey_seed_identity`, `bailey_tilde_pair_id`

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`), Section 2:
  - Lines 160–189, 246–256: `bailey_lemma_of_line248`, `bailey_lemma_id`,
    `bailey_intertwine_of_commutes`.
  - Lines 184–210 (Eqs. (9), (11)):
    `mOp_comp_eq_of_swap`, `mOp_comp_two_flavor_seq`, `mOp_comp_annulus_witness`.
  - Lines 234–268 (Eq. (18)): `mOp_cauchyDirac_eq_mSeed`,
    `mOp_cauchyDirac_witness`, `bailey_seed_identity`, `bailey_tilde_pair_of_commutes`,
    `bailey_tilde_pair_id`.
-/

public section

open Complex Filter Topology Metric Set Function

namespace Papers.arxiv_2510_19713

/-! ### Abstract Bailey lemma (`main.tex:160–189, 246–268`) -/

section AbstractBailey

/-- Abstract Bailey lemma (`main.tex:160–189, 246–249`) using the consistent step rule
$\beta'(x; ts) = I(t^{-1}) M(s)_{x;z} I(st)\beta(z;t)$ (`main.tex:248`): if `(α, β)` is a
Bailey pair at `t` and `(M, I)` satisfies `OpCommutes M I`, then `(α', β')` is a Bailey pair at
`t * s`. -/
theorem bailey_lemma_of_line248 {M I : ℂ → (ℂ → ℂ) → ℂ → ℂ}
    (hcomm : OpCommutes M I) {α β α' β' : ℂ → ℂ → ℂ} {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (hpair : IsBaileyPair M α β t)
    (hα' : α' (t * s) = I s (α t))
    (hβ' : β' (t * s) = I t⁻¹ (M s (I (t * s) (β t)))) :
    IsBaileyPair M α' β' (t * s) := by
  rw [opCommutes_def] at hcomm
  rcases hcomm with ⟨hinv, -, hcomp, hMcomp, hMI⟩
  rw [isBaileyPair_def] at hpair ⊢
  calc β' (t * s)
      = I t⁻¹ (M s (I (t * s) (M t (α t)))) := by rw [hβ', hpair]
    _ = I t⁻¹ (M s (M t (I (t * s) (α t)))) := by rw [hMI (t * s) t (α t)]
    _ = I t⁻¹ (M (s * t) (I (t * s) (α t))) := by rw [hMcomp s t _]
    _ = I t⁻¹ (I (t * s) (M (s * t) (α t))) := by rw [← hMI (t * s) (s * t) (α t)]
    _ = I ((t * s) * t⁻¹) (M (s * t) (α t)) := by
        rw [hcomp (t * s) t⁻¹ (mul_ne_zero ht hs) (inv_ne_zero ht)]
    _ = I s (M (t * s) (α t)) := by
        rw [mul_comm t s, mul_assoc s t t⁻¹, mul_inv_cancel₀ ht, mul_one]
    _ = M (t * s) (α' (t * s)) := by rw [hMI, hα']

/-- Specialization of the Bailey lemma when the redefinition operator `I` acts trivially
(`I _ f = f`). -/
theorem bailey_lemma_id {M : ℂ → (ℂ → ℂ) → ℂ → ℂ}
    (hM : ∀ s t f, M s (M t f) = M (s * t) f) {α β α' β' : ℂ → ℂ → ℂ} {t s : ℂ}
    (hpair : IsBaileyPair M α β t) (hα' : α' (t * s) = α t)
    (hβ' : β' (t * s) = M s (β t)) :
    IsBaileyPair M α' β' (t * s) := by
  rw [isBaileyPair_def] at hpair ⊢
  rw [hβ', hpair, hM, hα', mul_comm s t]

/-- Intertwining identity `M(s) (I(st) (M(t) f)) = I(t) (M(st) (I(s) f))`
(`\eqref{secondbaileydef}`, `main.tex:253–255`) from `OpCommutes M I`. -/
theorem bailey_intertwine_of_commutes {M I : ℂ → (ℂ → ℂ) → ℂ → ℂ}
    (hcomm : OpCommutes M I) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0) (f : ℂ → ℂ) :
    M s (I (s * t) (M t f)) = I t (M (s * t) (I s f)) := by
  rw [opCommutes_def] at hcomm
  rcases hcomm with ⟨-, -, hcomp, hMcomp, hMI⟩
  rw [hMI, hMcomp, hMI, hcomp s t hs ht]

/-- Tilde Bailey pair `(α̃, β̃)` (`main.tex:257–268`) generated from `OpCommutes M I` and an
arbitrary `f : ℂ → ℂ`, together with its one-step Bailey-lemma iterate at parameter `s * p` and the
associated operator identity (`main.tex:276`). -/
theorem bailey_tilde_pair_of_commutes {M I : ℂ → (ℂ → ℂ) → ℂ → ℂ}
    (hcomm : OpCommutes M I) {t s p : ℂ} (ht : t ≠ 0) (hs : s ≠ 0) (hp : p ≠ 0)
    (f : ℂ → ℂ) :
    let alphaT : ℂ → ℂ → ℂ := fun u ↦ I (u * t) (M t f)
    let betaT : ℂ → ℂ → ℂ := fun u ↦ I t (M (u * t) (I u f))
    let alphaT' : ℂ → ℂ → ℂ := fun _ ↦ I p (alphaT s)
    let betaT' : ℂ → ℂ → ℂ := fun _ ↦ I s⁻¹ (M p (I (s * p) (betaT s)))
    IsBaileyPair M alphaT betaT s ∧
      IsBaileyPair M alphaT' betaT' (s * p) ∧
      M p (I (s * p) (I t (M (s * t) f))) =
        I s⁻¹ (I s (M (s * p) (I p (I (s * t) (M t f))))) := by
  dsimp only
  have h1 : IsBaileyPair M (fun u ↦ I (u * t) (M t f)) (fun u ↦ I t (M (u * t) (I u f))) s := by
    rw [isBaileyPair_def]
    exact (bailey_intertwine_of_commutes hcomm ht hs f).symm
  have h2 : IsBaileyPair M (fun _ : ℂ ↦ I p (I (s * t) (M t f)))
      (fun _ : ℂ ↦ I s⁻¹ (M p (I (s * p) (I t (M (s * t) (I s f)))))) (s * p) :=
    bailey_lemma_of_line248 hcomm hs hp h1 rfl rfl
  refine ⟨h1, h2, ?_⟩
  rw [opCommutes_def] at hcomm
  rcases hcomm with ⟨-, hI1, hcomp, hMcomp, hMI⟩
  have hinv' : ∀ u : ℂ, u ≠ 0 → ∀ g, I u⁻¹ (I u g) = g := fun u hu g ↦ by
    rw [hcomp u u⁻¹ hu (inv_ne_zero hu), mul_inv_cancel₀ hu, hI1]
  have hst : s * t ≠ 0 := mul_ne_zero hs ht
  have hsp : s * p ≠ 0 := mul_ne_zero hs hp
  calc M p (I (s * p) (I t (M (s * t) f)))
      = I (s * p) (I t (M p (M (s * t) f))) := by rw [← hMI (s * p) p, ← hMI t p]
    _ = I (t * (s * p)) (M (p * (s * t)) f) := by rw [hcomp t (s * p) ht hsp, hMcomp]
    _ = I ((s * t) * p) (M ((s * p) * t) f) := by
        rw [show t * (s * p) = (s * t) * p by ring, show p * (s * t) = (s * p) * t by ring]
    _ = I p (I (s * t) (M (s * p) (M t f))) := by rw [← hcomp (s * t) p hst hp, ← hMcomp]
    _ = M (s * p) (I p (I (s * t) (M t f))) := by rw [hMI (s * t) (s * p), hMI p (s * p)]
    _ = I s⁻¹ (I s (M (s * p) (I p (I (s * t) (M t f))))) := (hinv' s hs _).symm

end AbstractBailey

/-! ### Concrete $SU(2)$ operator composition (`\eqref{operatordecoration}`, `main.tex:184–210`) -/

section ConcreteComposition

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma continuousAt_qTheta_prod {q : ℂ} (hq1 : ‖q‖ < 1) {α : Type*} [TopologicalSpace α]
    {g : α → ℂ} {p : α} (hg : ContinuousAt g p) (hg0 : g p ≠ 0) :
    ContinuousAt (fun y ↦ TauCeti.qTheta q (g y)) p :=
  ((TauCeti.differentiableOn_qTheta hq1).continuousOn.continuousAt
    (isOpen_compl_singleton.mem_nhds hg0)).comp hg

private lemma continuousAt_thetaBipm_prod {q c : ℂ} (hq1 : ‖q‖ < 1) (hc : c ≠ 0)
    {z x : ℂ} (hz : z ≠ 0) (hx : x ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ ↦ thetaBipm q c p.1 p.2) (z, x) := by
  have hfun : (fun p : ℂ × ℂ ↦ thetaBipm q c p.1 p.2) = fun p : ℂ × ℂ ↦
      TauCeti.qTheta q (c * p.1 * p.2) * TauCeti.qTheta q (c * p.1 * p.2⁻¹) *
        TauCeti.qTheta q (c * p.1⁻¹ * p.2) * TauCeti.qTheta q (c * p.1⁻¹ * p.2⁻¹) :=
    funext fun p ↦ thetaBipm_eq_prod q c p.1 p.2
  rw [hfun]
  have hfst : ContinuousAt (fun p : ℂ × ℂ ↦ p.1) (z, x) := continuousAt_fst
  have hsnd : ContinuousAt (fun p : ℂ × ℂ ↦ p.2) (z, x) := continuousAt_snd
  have h1 := continuousAt_qTheta_prod hq1
    ((continuousAt_const.mul hfst).mul hsnd)
    (mul_ne_zero (mul_ne_zero hc hz) hx)
  have h2 := continuousAt_qTheta_prod hq1
    ((continuousAt_const.mul hfst).mul (hsnd.inv₀ hx))
    (mul_ne_zero (mul_ne_zero hc hz) (inv_ne_zero hx))
  have h3 := continuousAt_qTheta_prod hq1
    ((continuousAt_const.mul (hfst.inv₀ hz)).mul hsnd)
    (mul_ne_zero (mul_ne_zero hc (inv_ne_zero hz)) hx)
  have h4 := continuousAt_qTheta_prod hq1
    ((continuousAt_const.mul (hfst.inv₀ hz)).mul (hsnd.inv₀ hx))
    (mul_ne_zero (mul_ne_zero hc (inv_ne_zero hz)) (inv_ne_zero hx))
  exact ((h1.mul h2).mul h3).mul h4

private lemma continuousAt_thetaPm_sq_1d {q u : ℂ} (hq1 : ‖q‖ < 1) (hu : u ≠ 0) :
    ContinuousAt (fun z : ℂ ↦ thetaPm q (z ^ 2)) u := by
  have hfun : (fun z : ℂ ↦ thetaPm q (z ^ 2)) =
      fun z ↦ TauCeti.qTheta q (z ^ 2) * TauCeti.qTheta q (z ^ 2)⁻¹ :=
    funext fun z ↦ thetaPm_def q (z ^ 2)
  rw [hfun]
  exact (continuousAt_qTheta_prod hq1 (continuousAt_id.pow 2) (pow_ne_zero 2 hu)).mul
    (continuousAt_qTheta_prod hq1 ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hu))
      (inv_ne_zero (pow_ne_zero 2 hu)))

private lemma prod_four_thetaShiftPm_eq_thetaBipm (q s t w x z : ℂ) :
    (∏ i : Fin 4, thetaShiftPm q (![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i) z) =
      thetaBipm q s⁻¹ w z * thetaBipm q t⁻¹ z x := by
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [thetaBipm_def, thetaBipm_comm q t⁻¹ z x, thetaBipm_def]
  ring

/-- Concrete $SU(2)$ Bailey operator composition (`\eqref{operatordecoration}`, `main.tex:184–210`):
under the change of variables `a x = ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹]`
(`\eqref{changeofvariables1}`), `mOp q s C (mOp q t D f) w = mOp q (s * t) D f w`. -/
theorem mOp_comp_eq_of_swap {q s t w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hs : s ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0)
    (hθs : TauCeti.qTheta q (s⁻¹ ^ 2) ≠ 0) (hθt : TauCeti.qTheta q (t⁻¹ ^ 2) ≠ 0)
    {C D : TauCeti.Contour.Cycle} (hx0 : ∀ x ∈ D.trace, x ≠ 0)
    {f : ℂ → ℂ} (hf : ContinuousOn f D.trace)
    (hsep : ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i ≠
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j * q ^ k)
    (hprod : ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i *
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j ≠ q ^ k)
    (hC : ∀ x ∈ D.trace, IsPositivePoleCycle q
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] C) :
    mOp q s C (mOp q t D f) w = mOp q (s * t) D f w := by
  let a : ℂ → Fin 4 → ℂ := fun x ↦ ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹]
  let c₀ : ℂ := TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q * (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let F : ℂ → ℂ → ℂ := fun z x ↦
    c₀ * (thetaPm q (z ^ 2) / thetaBipm q s⁻¹ w z / z) *
      (thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x * f x / x)
  have htrace_nz : ∀ p ∈ C.trace ×ˢ D.trace,
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ thetaBipm q s⁻¹ w p.1 ≠ 0 ∧ thetaBipm q t⁻¹ p.1 p.2 ≠ 0 := by
    rintro ⟨z, x⟩ ⟨hzC, hxD⟩
    obtain ⟨U, hU⟩ := (isPositivePoleCycle_def q (a x) C).mp (hC x hxD)
    rw [isPositivePoleCycleOn_def] at hU
    rcases hU with ⟨-, hU0, hCU, -, haU, hpoles⟩
    have hzU : z ∈ U := TauCeti.Contour.Cycle.isIn_iff.mp hCU hzC
    have hz0 : z ≠ 0 := fun h0 ↦ hU0 (h0 ▸ hzU)
    have hz_not_range : z ∉ Set.range (a x) := by
      rintro ⟨i, rfl⟩
      exact (haU i).2.1 hzC
    have hprod_ne : (∏ i : Fin 4, thetaShiftPm q (a x i) z) ≠ 0 := fun h0 ↦
      hz_not_range (hpoles z hzU h0)
    rw [prod_four_thetaShiftPm_eq_thetaBipm] at hprod_ne
    exact ⟨hz0, hx0 x hxD, left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne⟩
  have hF_cont : ContinuousOn (uncurry F) (C.trace ×ˢ D.trace) := by
    have hf_prod : ContinuousOn (fun p : ℂ × ℂ ↦ f p.2) (C.trace ×ˢ D.trace) :=
      hf.comp continuousOn_snd fun _ hp ↦ hp.2
    intro p hp
    rcases htrace_nz p hp with ⟨hz0, hx0p, hs_ne, ht_ne⟩
    have hwfst : ContinuousAt (fun r : ℂ × ℂ ↦ (w, r.1)) p :=
      continuousAt_const.prodMk (continuousAt_fst : ContinuousAt (fun r : ℂ × ℂ ↦ r.1) p)
    have hbi_s : ContinuousAt (fun r : ℂ × ℂ ↦ thetaBipm q s⁻¹ w r.1) p :=
      ContinuousAt.comp (g := fun y : ℂ × ℂ ↦ thetaBipm q s⁻¹ y.1 y.2)
        (f := fun r : ℂ × ℂ ↦ (w, r.1))
        (continuousAt_thetaBipm_prod hq1 (inv_ne_zero hs) hw hz0) hwfst
    have hnum_z : ContinuousAt (fun r : ℂ × ℂ ↦ thetaPm q (r.1 ^ 2)) p :=
      (continuousAt_thetaPm_sq_1d hq1 hz0).comp continuousAt_fst
    have hc_left : ContinuousAt (fun r : ℂ × ℂ ↦
        c₀ * (thetaPm q (r.1 ^ 2) / thetaBipm q s⁻¹ w r.1 / r.1)) p :=
      continuousAt_const.mul ((hnum_z.div hbi_s hs_ne).div continuousAt_fst hz0)
    have hc_right_num : ContinuousAt (fun r : ℂ × ℂ ↦ thetaPm q (r.2 ^ 2)) p :=
      (continuousAt_thetaPm_sq_1d hq1 hx0p).comp continuousAt_snd
    have hc_right_den : ContinuousAt (fun r : ℂ × ℂ ↦ thetaBipm q t⁻¹ r.1 r.2) p :=
      continuousAt_thetaBipm_prod hq1 (inv_ne_zero ht) hz0 hx0p
    have hc_quot : ContinuousAt (fun r : ℂ × ℂ ↦
        thetaPm q (r.2 ^ 2) / thetaBipm q t⁻¹ r.1 r.2) p :=
      hc_right_num.div hc_right_den ht_ne
    have hprod_within : ContinuousWithinAt
        (fun r : ℂ × ℂ ↦ (c₀ * (thetaPm q (r.1 ^ 2) / thetaBipm q s⁻¹ w r.1 / r.1)) *
          ((thetaPm q (r.2 ^ 2) / thetaBipm q t⁻¹ r.1 r.2) * f r.2 / r.2))
        (C.trace ×ˢ D.trace) p :=
      hc_left.continuousWithinAt.mul
        (((hc_quot.continuousWithinAt.mul (hf_prod p hp)).div
          continuousAt_snd.continuousWithinAt hx0p))
    have hF_eq : uncurry F = fun r : ℂ × ℂ ↦
        (c₀ * (thetaPm q (r.1 ^ 2) / thetaBipm q s⁻¹ w r.1 / r.1)) *
          ((thetaPm q (r.2 ^ 2) / thetaBipm q t⁻¹ r.1 r.2) * f r.2 / r.2) := rfl
    rw [hF_eq]
    exact hprod_within
  have hLHS_eq : mOp q s C (mOp q t D f) w =
      TauCeti.qTheta q (s⁻¹ ^ 2) * eulerSqHalf q * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral (fun z ↦ TauCeti.Contour.Cycle.integral (F z) D) C := by
    rw [mOp_def, normContourInt_def]
    have hcongr : TauCeti.Contour.Cycle.integral
        (fun z ↦ thetaPm q (z ^ 2) / thetaBipm q s⁻¹ w z * mOp q t D f z / z) C =
        TauCeti.Contour.Cycle.integral (fun z ↦ TauCeti.Contour.Cycle.integral (F z) D) C := by
      refine TauCeti.Contour.Cycle.integral_congr fun z _ ↦ ?_
      rw [mOp_def, normContourInt_def]
      have hsm : thetaPm q (z ^ 2) / thetaBipm q s⁻¹ w z *
          (TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q *
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              TauCeti.Contour.Cycle.integral
                (fun x ↦ thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x * f x / x) D)) / z =
          (c₀ * (thetaPm q (z ^ 2) / thetaBipm q s⁻¹ w z / z)) •
            TauCeti.Contour.Cycle.integral
              (fun x ↦ thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x * f x / x) D := by
        dsimp only [c₀]
        rw [smul_eq_mul]
        ring
      rw [hsm, ← TauCeti.Contour.Cycle.integral_smul]
      refine TauCeti.Contour.Cycle.integral_congr fun x _ ↦ ?_
      dsimp only [F]
      rw [smul_eq_mul]
    rw [hcongr]
    ring
  rw [hLHS_eq, TauCeti.Contour.Cycle.integral_integral_swap hF_cont]
  have hinner : ∀ x ∈ D.trace,
      TauCeti.Contour.Cycle.integral (fun z ↦ F z x) C =
        (TauCeti.qTheta q (t⁻¹ ^ 2) * (thetaPm q (x ^ 2) * f x / x)) *
          (eulerSqHalf q * normContourInt (seedIntegrand q (a x)) C) := by
    intro x hxD
    have hpull : (fun z ↦ F z x) = fun z ↦
        (TauCeti.qTheta q (t⁻¹ ^ 2) * (thetaPm q (x ^ 2) * f x / x)) •
          ((eulerSqHalf q * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
            (seedIntegrand q (a x) z / z)) := by
      funext z
      dsimp only [F, c₀]
      rw [seedIntegrand_def, prod_four_thetaShiftPm_eq_thetaBipm, smul_eq_mul, smul_eq_mul]
      ring
    rw [hpull, TauCeti.Contour.Cycle.integral_smul, TauCeti.Contour.Cycle.integral_smul,
      normContourInt_def, smul_eq_mul, smul_eq_mul]
    ring
  have hseed_eval : ∀ x ∈ D.trace,
      eulerSqHalf q * normContourInt (seedIntegrand q (a x)) C =
        TauCeti.qTheta q ((s * t)⁻¹ ^ 2) /
          (TauCeti.qTheta q (s⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2) *
            thetaBipm q (s * t)⁻¹ w x) := by
    intro x hxD
    have ha0x : ∀ i : Fin 4, a x i ≠ 0 := by
      intro i
      fin_cases i
      · exact mul_ne_zero (inv_ne_zero hs) hw
      · exact mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hw)
      · exact mul_ne_zero (inv_ne_zero ht) (hx0 x hxD)
      · exact mul_ne_zero (inv_ne_zero ht) (inv_ne_zero (hx0 x hxD))
    have hdec := decoration_equation hq0 hq1 ha0x (hsep x hxD) (hprod x hxD) (hC x hxD)
    have hprod_val : (∏ i : Fin 4, a x i) = (s * t)⁻¹ ^ 2 := by
      rw [Fin.prod_univ_four]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs, ht, hw, hx0 x hxD]
    have hq_div : TauCeti.qTheta q (q / ∏ i : Fin 4, a x i) = TauCeti.qTheta q ((s * t)⁻¹ ^ 2) := by
      rw [hprod_val]
      exact TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hs ht)))
    have h01 : a x 0 * a x 1 = s⁻¹ ^ 2 := by
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hw]
    have h23 : a x 2 * a x 3 = t⁻¹ ^ 2 := by
      simp only [a, Matrix.cons_val]; field_simp [hx0 x hxD]
    have hmid : TauCeti.qTheta q (a x 0 * a x 2) * TauCeti.qTheta q (a x 0 * a x 3) *
        TauCeti.qTheta q (a x 1 * a x 2) * TauCeti.qTheta q (a x 1 * a x 3) =
        thetaBipm q (s * t)⁻¹ w x := by
      rw [thetaBipm_eq_prod]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have he02 : s⁻¹ * w * (t⁻¹ * x) = (s * t)⁻¹ * w * x := by rw [mul_inv]; ring
      have he03 : s⁻¹ * w * (t⁻¹ * x⁻¹) = (s * t)⁻¹ * w * x⁻¹ := by rw [mul_inv]; ring
      have he12 : s⁻¹ * w⁻¹ * (t⁻¹ * x) = (s * t)⁻¹ * w⁻¹ * x := by rw [mul_inv]; ring
      have he13 : s⁻¹ * w⁻¹ * (t⁻¹ * x⁻¹) = (s * t)⁻¹ * w⁻¹ * x⁻¹ := by rw [mul_inv]; ring
      rw [he02, he03, he12, he13]
    rw [hdec, hq_div, h01, h23]
    have hden_rearr : TauCeti.qTheta q (s⁻¹ ^ 2) * TauCeti.qTheta q (a x 0 * a x 2) *
        TauCeti.qTheta q (a x 0 * a x 3) * TauCeti.qTheta q (a x 1 * a x 2) *
        TauCeti.qTheta q (a x 1 * a x 3) * TauCeti.qTheta q (t⁻¹ ^ 2) =
        TauCeti.qTheta q (s⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2) * thetaBipm q (s * t)⁻¹ w x := by
      rw [← hmid]; ring
    rw [hden_rearr]
  have hθs' : TauCeti.qTheta q (1 / s ^ 2) ≠ 0 := by simpa [one_div] using hθs
  have hθt' : TauCeti.qTheta q (1 / t ^ 2) ≠ 0 := by simpa [one_div] using hθt
  have hD_congr : TauCeti.Contour.Cycle.integral
      (fun x ↦ TauCeti.Contour.Cycle.integral (fun z ↦ F z x) C) D =
      TauCeti.Contour.Cycle.integral (fun x ↦
        (TauCeti.qTheta q ((s * t)⁻¹ ^ 2) / TauCeti.qTheta q (s⁻¹ ^ 2)) •
          (thetaPm q (x ^ 2) / thetaBipm q (s * t)⁻¹ w x * f x / x)) D := by
    refine TauCeti.Contour.Cycle.integral_congr fun x hxD ↦ ?_
    rw [hinner x hxD, hseed_eval x hxD, smul_eq_mul]
    field_simp [hθt']
  rw [hD_congr, TauCeti.Contour.Cycle.integral_smul, smul_eq_mul, mOp_def, normContourInt_def]
  field_simp [hθs']

/-- Congruence of `mOp` for integrands agreeing on the contour trace `C.trace`. -/
theorem mOp_congr {q t : ℂ} {C : TauCeti.Contour.Cycle} {f g : ℂ → ℂ}
    (h : Set.EqOn f g C.trace) (z : ℂ) :
    mOp q t C f z = mOp q t C g z := by
  rw [mOp_def, mOp_def]
  congr 1
  exact normContourInt_congr fun x hx ↦ by rw [h hx]

/-- Sequential composition of three concrete $SU(2)$ Bailey operators
$M(r)_{z;w} M(s)_{w;y} M(t)_{y;x} f(x) = M(r s t)_{z;x} f(x)$ obtained by two applications of
`mOp_comp_eq_of_swap`. -/
theorem mOp_comp_two_flavor_seq {q r s t z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hθr : TauCeti.qTheta q (r⁻¹ ^ 2) ≠ 0)
    (hθs : TauCeti.qTheta q (s⁻¹ ^ 2) ≠ 0)
    (hθt : TauCeti.qTheta q (t⁻¹ ^ 2) ≠ 0)
    (hθst : TauCeti.qTheta q ((s * t)⁻¹ ^ 2) ≠ 0)
    {C₁ C₂ D : TauCeti.Contour.Cycle}
    (hw0 : ∀ w ∈ C₁.trace, w ≠ 0) (hx0 : ∀ x ∈ D.trace, x ≠ 0)
    {f : ℂ → ℂ} (hf : ContinuousOn f D.trace)
    (hsep₁ : ∀ w ∈ C₁.trace, ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i ≠
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j * q ^ k)
    (hprod₁ : ∀ w ∈ C₁.trace, ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i *
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j ≠ q ^ k)
    (hC₂ : ∀ w ∈ C₁.trace, ∀ x ∈ D.trace, IsPositivePoleCycle q
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] C₂)
    (hsep₂ : ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![r⁻¹ * z, r⁻¹ * z⁻¹, (s * t)⁻¹ * x, (s * t)⁻¹ * x⁻¹] i ≠
        ![r⁻¹ * z, r⁻¹ * z⁻¹, (s * t)⁻¹ * x, (s * t)⁻¹ * x⁻¹] j * q ^ k)
    (hprod₂ : ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![r⁻¹ * z, r⁻¹ * z⁻¹, (s * t)⁻¹ * x, (s * t)⁻¹ * x⁻¹] i *
        ![r⁻¹ * z, r⁻¹ * z⁻¹, (s * t)⁻¹ * x, (s * t)⁻¹ * x⁻¹] j ≠ q ^ k)
    (hC₁ : ∀ x ∈ D.trace, IsPositivePoleCycle q
      ![r⁻¹ * z, r⁻¹ * z⁻¹, (s * t)⁻¹ * x, (s * t)⁻¹ * x⁻¹] C₁) :
    mOp q r C₁ (mOp q s C₂ (mOp q t D f)) z = mOp q (r * s * t) D f z := by
  have hinner : Set.EqOn (mOp q s C₂ (mOp q t D f)) (mOp q (s * t) D f) C₁.trace := fun w hw ↦
    mOp_comp_eq_of_swap hq0 hq1 hs ht (hw0 w hw) hθs hθt hx0 hf
      (hsep₁ w hw) (hprod₁ w hw) (hC₂ w hw)
  rw [mOp_congr hinner z,
    mOp_comp_eq_of_swap hq0 hq1 hr (mul_ne_zero hs ht) hz hθr hθst hx0 hf hsep₂ hprod₂ hC₁,
    mul_assoc]

private lemma ne_zpow_of_norm_mem_Ioo {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hw : (‖q‖ < ‖w‖ ∧ ‖w‖ < 1) ∨ (1 < ‖w‖ ∧ ‖w‖ < ‖q‖⁻¹)) :
    ∀ k : ℤ, w ≠ q ^ k := by
  intro k hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ (-k).toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q‖⁻¹ ≤ ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (inv_le_inv₀ hq0 (pow_pos hq0 _)).mpr hqm
    rw [← hk] at hle
    rcases hw with ⟨_, h1⟩ | ⟨_, h2⟩
    · have h1le : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
      linarith
    · linarith
  · simp only [zpow_zero] at hk
    rw [hk, norm_one] at hw
    rcases hw with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ k.toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q ^ k‖ ≤ ‖q‖ := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact hqm
    rw [← hk] at hle
    rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith

private lemma neg_one_ne_zpow_of_norm_lt_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (k : ℤ) :
    (-1 : ℂ) ≠ q ^ k := by
  intro hk
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hle : 1 < ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (one_lt_inv₀ (pow_pos hq0 _)).mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    rw [← hk, norm_neg, norm_one] at hle
    linarith
  · rw [zpow_zero] at hk
    norm_num at hk
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hlt : ‖q ^ k‖ < 1 := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    rw [← hk, norm_neg, norm_one] at hlt
    linarith

/-- Non-vacuity witness for `mOp_comp_eq_of_swap` on concrete parameters `q = 1 / 100`, `s = 2`,
`t = 3`, `w = I`, annulus `C = annulusCycle (1 / 5) (4 / 5)`, and circle
`D = circleCycle 0 (4 / 5)`. -/
theorem mOp_comp_annulus_witness :
    let q : ℂ := 1 / 100
    let s : ℂ := 2
    let t : ℂ := 3
    let w : ℂ := Complex.I
    let C := annulusCycle (1 / 5) (4 / 5)
    let D := TauCeti.Contour.circleCycle 0 (4 / 5)
    let f : ℂ → ℂ := fun _ ↦ 1
    q ≠ 0 ∧ ‖q‖ < 1 ∧
      TauCeti.qTheta q (s⁻¹ ^ 2) ≠ 0 ∧ TauCeti.qTheta q (t⁻¹ ^ 2) ≠ 0 ∧
      (∀ x ∈ D.trace, x ≠ 0) ∧ ContinuousOn f D.trace ∧
      (∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i ≠
          ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j * q ^ k) ∧
      (∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i *
          ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j ≠ q ^ k) ∧
      (∀ x ∈ D.trace, IsPositivePoleCycle q
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] C) ∧
      mOp q s C (mOp q t D f) w = mOp q (s * t) D f w := by
  intro q s t w C D f
  have hq0 : q ≠ 0 := by norm_num [q]
  have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
  have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
  have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
  have hθs : TauCeti.qTheta q (s⁻¹ ^ 2) ≠ 0 := by
    refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl ?_) k hk
    norm_num [s, hqn]
  have hθt : TauCeti.qTheta q (t⁻¹ ^ 2) ≠ 0 := by
    refine TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl ?_) k hk
    norm_num [t, hqn]
  have hx_norm : ∀ x ∈ D.trace, ‖x‖ = 4 / 5 := by
    intro x hx
    rw [show D = TauCeti.Contour.circleCycle 0 (4 / 5) from rfl,
      TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
      Metric.mem_sphere, dist_zero_right] at hx
    exact hx
  have hx0 : ∀ x ∈ D.trace, x ≠ 0 := fun x hx ↦
    norm_pos_iff.mp (by rw [hx_norm x hx]; norm_num)
  have hf : ContinuousOn f D.trace := continuousOn_const
  have hnorms : ∀ x ∈ D.trace,
      let a := ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹]
      ‖a 0‖ = 1 / 2 ∧ ‖a 1‖ = 1 / 2 ∧ ‖a 2‖ = 4 / 15 ∧ ‖a 3‖ = 5 / 12 := by
    intro x hx a
    have hxn := hx_norm x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [a, s, w, Matrix.cons_val_zero, norm_mul, norm_inv, Complex.norm_ofNat,
        Complex.norm_I]; norm_num
    · simp only [a, s, w]; norm_num
    · simp only [a, t, Matrix.cons_val, norm_mul, norm_inv, Complex.norm_ofNat, hxn]; norm_num
    · simp only [a, t, Matrix.cons_val, norm_mul, norm_inv, Complex.norm_ofNat, hxn]; norm_num
  have hsep : ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i ≠
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j * q ^ k := by
    intro x hx
    rcases hnorms x hx with ⟨h0, h1, h2, h3⟩
    set a := ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹]
    have ha0 : ∀ r : Fin 4, a r ≠ 0 := forall_fin4
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
    have hratio : ∀ {i j : Fin 4} {k : ℤ}, a i = a j * q ^ k → a i * (a j)⁻¹ = q ^ k :=
      fun hk ↦ by rw [hk]; field_simp [ha0 _]
    have hm01 : a 0 * (a 1)⁻¹ = -1 := by
      simp only [a, s, w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv, inv_inv]
      calc ((2 : ℂ)⁻¹ * Complex.I) * (2 * Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    have hm10 : a 1 * (a 0)⁻¹ = -1 := by
      simp only [a, s, w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv, inv_inv]
      calc ((2 : ℂ)⁻¹ * Complex.I⁻¹) * (2 * Complex.I⁻¹) = (Complex.I * Complex.I)⁻¹ := by ring_nf
        _ = -1 := by rw [Complex.I_mul_I, inv_neg, inv_one]
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ neg_one_ne_zpow_of_norm_lt_one hqpos hq1 k (hm01 ▸ hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h0, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h0, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ neg_one_ne_zpow_of_norm_lt_one hqpos hq1 k (hm10 ▸ hratio hk)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h1, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h1, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h0, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h1, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h3, h0, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h3, h1, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h3, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun h ↦ absurd rfl h
  have hprod : ∀ x ∈ D.trace, ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] i *
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] j ≠ q ^ k := by
    intro x hx
    rcases hnorms x hx with ⟨h0, h1, h2, h3⟩
    set a := ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹]
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h1, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h2, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h0, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h2, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h0, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h1, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h0, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h1, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h2, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
  have hC : ∀ x ∈ D.trace, IsPositivePoleCycle q
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹] C := by
    intro x hx
    rcases hnorms x hx with ⟨h0, h1, h2, h3⟩
    set a := ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * x, t⁻¹ * x⁻¹]
    refine isPositivePoleCycle_annulus hqpos hq1 (by norm_num) (by norm_num) (by norm_num)
      (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
      (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
      (forall_fin4 (by rw [hqn]; linarith) (by rw [hqn]; linarith)
        (by rw [hqn]; linarith) (by rw [hqn]; linarith))
  have hs0 : s ≠ 0 := by norm_num [s]
  have ht0 : t ≠ 0 := by norm_num [t]
  have hw0 : w ≠ 0 := Complex.I_ne_zero
  exact ⟨hq0, hq1, hθs, hθt, hx0, hf, hsep, hprod, hC,
    mOp_comp_eq_of_swap hq0 hq1 hs0 ht0 hw0 hθs hθt hx0 hf hsep hprod hC⟩

end ConcreteComposition

/-! ### Cauchy-kernel seed evaluation (`main.tex:234–268`) -/

section SeedEvaluation

private lemma analyticAt_thetaPm_sq' {q u : ℂ} (hq1 : ‖q‖ < 1) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ thetaPm q (z ^ 2)) u := by
  have hfun : (fun z : ℂ ↦ thetaPm q (z ^ 2)) =
      fun z ↦ TauCeti.qTheta q (z ^ 2) * TauCeti.qTheta q (z ^ 2)⁻¹ :=
    funext fun z ↦ thetaPm_def q (z ^ 2)
  rw [hfun]
  have h1 : AnalyticAt ℂ (TauCeti.qTheta q) (u ^ 2) :=
    (TauCeti.differentiableOn_qTheta hq1).analyticAt
      (isOpen_compl_singleton.mem_nhds (pow_ne_zero 2 hu))
  have h2 : AnalyticAt ℂ (TauCeti.qTheta q) ((u ^ 2)⁻¹) :=
    (TauCeti.differentiableOn_qTheta hq1).analyticAt
      (isOpen_compl_singleton.mem_nhds (inv_ne_zero (pow_ne_zero 2 hu)))
  have ha1 : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) u := (analyticAt_id (𝕜 := ℂ)).pow 2
  have ha2 : AnalyticAt ℂ (fun z : ℂ ↦ (z ^ 2)⁻¹) u := ha1.inv (pow_ne_zero 2 hu)
  exact (AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ z ^ 2) h1 ha1).mul
    (AnalyticAt.comp (g := TauCeti.qTheta q) (f := fun z : ℂ ↦ (z ^ 2)⁻¹) h2 ha2)

private lemma analyticAt_thetaBipm_right {q c z u : ℂ} (hq1 : ‖q‖ < 1)
    (hc : c ≠ 0) (hz : z ≠ 0) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ ↦ thetaBipm q c z x) u := by
  have hfun : (fun x : ℂ ↦ thetaBipm q c z x) = fun x ↦
      TauCeti.qTheta q (c * z * x) * TauCeti.qTheta q (c * z * x⁻¹) *
        TauCeti.qTheta q (c * z⁻¹ * x) * TauCeti.qTheta q (c * z⁻¹ * x⁻¹) :=
    funext fun x ↦ thetaBipm_eq_prod q c z x
  rw [hfun]
  exact (((analyticAt_qTheta_mul hq1 (mul_ne_zero hc hz) hu).mul
    (analyticAt_qTheta_mul_inv hq1 (mul_ne_zero hc hz) hu)).mul
    (analyticAt_qTheta_mul hq1 (mul_ne_zero hc (inv_ne_zero hz)) hu)).mul
    (analyticAt_qTheta_mul_inv hq1 (mul_ne_zero hc (inv_ne_zero hz)) hu)

/-- Evaluating `mOp` against `cauchyDirac u` recovers `mSeed` via
`TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous` (`main.tex:241–244`). -/
theorem mOp_cauchyDirac_eq_mSeed {q t z u : ℂ} (hq1 : ‖q‖ < 1) (ht : t ≠ 0) (hz : z ≠ 0)
    {C : TauCeti.Contour.Cycle} {U : Set ℂ} (hU : IsOpen U) (hU0 : (0 : ℂ) ∉ U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U) (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hu_off : u ∉ C.trace) (hu_wind : C.windingNumber u = 1)
    (hden : ∀ x ∈ U, thetaBipm q t⁻¹ z x ≠ 0) :
    mOp q t C (cauchyDirac u) z = mSeed q t z u := by
  let g : ℂ → ℂ := fun x ↦ thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x
  have hg_diff : DifferentiableOn ℂ g U := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ hU0 (h0 ▸ hx)
    have hnum := (analyticAt_thetaPm_sq' hq1 hx0).differentiableAt
    have hden_a := (analyticAt_thetaBipm_right hq1 (inv_ne_zero ht) hz hx0).differentiableAt
    exact (hnum.div hden_a (hden x hx)).differentiableWithinAt
  have hcauchy :=
    TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous hU hg_diff hCU hnull hu_off
  have hcongr : TauCeti.Contour.Cycle.integral
      (fun x ↦ (thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x * cauchyDirac u x) / x) C =
      TauCeti.Contour.Cycle.integral (fun x ↦ g x / (x - u)) C := by
    refine TauCeti.Contour.Cycle.integral_congr fun x hxC ↦ ?_
    have hxU : x ∈ U := TauCeti.Contour.Cycle.isIn_iff.mp hCU hxC
    have hx0 : x ≠ 0 := fun h0 ↦ hU0 (h0 ▸ hxU)
    rw [mul_div_assoc, cauchyDirac_div hx0, div_eq_mul_inv]
    dsimp only [g]
    rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [mOp_def, normContourInt_def, hcongr, hcauchy, hu_wind, mul_one]
  dsimp only [g]
  rw [mSeed_def]
  field_simp [Complex.two_pi_I_ne_zero]

/-- Explicit non-vacuity witness for `mOp_cauchyDirac_eq_mSeed` using `q = 1 / 100`, `t = 5`,
`z = I`, `u = 1 / 2`, `U = Metric.ball (1 / 2) (1 / 8)`, and `C = circleCycle (1 / 2) (1 / 16)`. -/
theorem mOp_cauchyDirac_witness :
    let q : ℂ := 1 / 100
    let t : ℂ := 5
    let z : ℂ := Complex.I
    let u : ℂ := 1 / 2
    let U : Set ℂ := Metric.ball (1 / 2) (1 / 8)
    let C := TauCeti.Contour.circleCycle (1 / 2) (1 / 16)
    ‖q‖ < 1 ∧ t ≠ 0 ∧ z ≠ 0 ∧ IsOpen U ∧ (0 : ℂ) ∉ U ∧
      TauCeti.Contour.Cycle.IsIn C U ∧ TauCeti.Contour.Cycle.IsNullHomologous C U ∧
      u ∈ U ∧ u ∉ C.trace ∧ C.windingNumber u = 1 ∧
      (∀ x ∈ U, thetaBipm q t⁻¹ z x ≠ 0) ∧
      mOp q t C (cauchyDirac u) z = mSeed q t z u := by
  intro q t z u U C
  have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
  have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
  have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
  have ht0 : t ≠ 0 := by norm_num [t]
  have hz0 : z ≠ 0 := Complex.I_ne_zero
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU0 : (0 : ℂ) ∉ U := by
    intro h0
    rw [Metric.mem_ball, dist_zero_left] at h0
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hCU : TauCeti.Contour.Cycle.IsIn C U := by
    rw [TauCeti.Contour.Cycle.isIn_iff, show C = TauCeti.Contour.circleCycle (1 / 2) (1 / 16)
      from rfl, TauCeti.Contour.Cycle.trace_circleCycle,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    intro x hx
    rw [Metric.mem_sphere] at hx
    rw [Metric.mem_ball]
    linarith
  have hnull : TauCeti.Contour.Cycle.IsNullHomologous C U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hw
    rw [Metric.mem_ball, not_lt] at hw
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
      (by norm_num) (by linarith)
  have huU : u ∈ U := Metric.mem_ball_self (by norm_num)
  have hu_off : u ∉ C.trace := by
    rw [show C = TauCeti.Contour.circleCycle (1 / 2) (1 / 16) from rfl,
      TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
      Metric.mem_sphere, show u = (1 / 2 : ℂ) from rfl, dist_self]
    norm_num
  have hu_wind : C.windingNumber u = 1 :=
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simp [u])
  have hden : ∀ x ∈ U, thetaBipm q t⁻¹ z x ≠ 0 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hlow : 3 / 8 < ‖x‖ := by
      have htri := norm_sub_norm_le (1 / 2 : ℂ) x
      rw [norm_sub_rev, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri
      linarith
    have hhigh : ‖x‖ < 5 / 8 := by
      have htri := norm_le_norm_sub_add x (1 / 2 : ℂ)
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri
      linarith
    have hinv_lo : 8 / 5 < ‖x⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
    have hinv_hi : ‖x⁻¹‖ < 8 / 3 := by
      rw [norm_inv]
      exact (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have ht_norm : ‖t⁻¹‖ = 1 / 5 := by norm_num [t]
    have hz_norm : ‖z‖ = 1 := Complex.norm_I
    have hzi_norm : ‖z⁻¹‖ = 1 := by norm_num [z]
    have hne : ∀ w : ℂ, ‖q‖ < ‖w‖ → ‖w‖ < 1 → TauCeti.qTheta q w ≠ 0 := fun w hw1 hw2 ↦
      TauCeti.qTheta_ne_zero hq1 (ne_zpow_of_norm_mem_Ioo hqpos hq1 (Or.inl ⟨hw1, hw2⟩))
    rw [thetaBipm_eq_prod]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · refine hne _ ?_ ?_
      · rw [norm_mul, norm_mul, ht_norm, hz_norm, hqn]; linarith
      · rw [norm_mul, norm_mul, ht_norm, hz_norm]; linarith
    · refine hne _ ?_ ?_
      · rw [norm_mul, norm_mul, ht_norm, hz_norm, hqn]; linarith
      · rw [norm_mul, norm_mul, ht_norm, hz_norm]; linarith
    · refine hne _ ?_ ?_
      · rw [norm_mul, norm_mul, ht_norm, hzi_norm, hqn]; linarith
      · rw [norm_mul, norm_mul, ht_norm, hzi_norm]; linarith
    · refine hne _ ?_ ?_
      · rw [norm_mul, norm_mul, ht_norm, hzi_norm, hqn]; linarith
      · rw [norm_mul, norm_mul, ht_norm, hzi_norm]; linarith
  exact ⟨hq1, ht0, hz0, hU_open, hU0, hCU, hnull, huU, hu_off, hu_wind, hden,
    mOp_cauchyDirac_eq_mSeed hq1 ht0 hz0 hU_open hU0 hCU hnull hu_off hu_wind hden⟩

/-- Concrete $SU(2)$ Bailey-seed identity (`main.tex:246–256`): applying `mOp q s C` to
`z ↦ mSeed q t z u` gives `mSeed q (s * t) w u` directly via `decoration_equation`. -/
theorem bailey_seed_identity {q s t w u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hs : s ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) (hu : u ≠ 0)
    (hsep : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] i ≠
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] j * q ^ k)
    (hprod : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] i *
        ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] j ≠ q ^ k)
    {C : TauCeti.Contour.Cycle}
    (hC : IsPositivePoleCycle q ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] C) :
    mOp q s C (fun z ↦ mSeed q t z u) w = mSeed q (s * t) w u := by
  let a : Fin 4 → ℂ := ![s⁻¹ * w, s⁻¹ * w⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹]
  have ha0 : ∀ i : Fin 4, a i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact mul_ne_zero (inv_ne_zero hs) hw
    · exact mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hw)
    · exact mul_ne_zero (inv_ne_zero ht) hu
    · exact mul_ne_zero (inv_ne_zero ht) (inv_ne_zero hu)
  have hdec := decoration_equation hq0 hq1 ha0 hsep hprod hC
  have hprod_val : (∏ i : Fin 4, a i) = (s * t)⁻¹ ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs, ht, hw, hu]
  have hq_div : TauCeti.qTheta q (q / ∏ i : Fin 4, a i) = TauCeti.qTheta q ((s * t)⁻¹ ^ 2) := by
    rw [hprod_val]
    exact TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hs ht)))
  have h01 : a 0 * a 1 = s⁻¹ ^ 2 := by
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hw]
  have h23 : a 2 * a 3 = t⁻¹ ^ 2 := by
    simp only [a, Matrix.cons_val]; field_simp [hu]
  have hmid : TauCeti.qTheta q (a 0 * a 2) * TauCeti.qTheta q (a 0 * a 3) *
      TauCeti.qTheta q (a 1 * a 2) * TauCeti.qTheta q (a 1 * a 3) =
      thetaBipm q (s * t)⁻¹ w u := by
    rw [thetaBipm_eq_prod]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have he02 : s⁻¹ * w * (t⁻¹ * u) = (s * t)⁻¹ * w * u := by rw [mul_inv]; ring
    have he03 : s⁻¹ * w * (t⁻¹ * u⁻¹) = (s * t)⁻¹ * w * u⁻¹ := by rw [mul_inv]; ring
    have he12 : s⁻¹ * w⁻¹ * (t⁻¹ * u) = (s * t)⁻¹ * w⁻¹ * u := by rw [mul_inv]; ring
    have he13 : s⁻¹ * w⁻¹ * (t⁻¹ * u⁻¹) = (s * t)⁻¹ * w⁻¹ * u⁻¹ := by rw [mul_inv]; ring
    rw [he02, he03, he12, he13]
  have hθs : TauCeti.qTheta q (s⁻¹ ^ 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 1 (by decide) k
      (by change a 0 * a 1 = q ^ k; rw [h01]; exact hk)
  have hθt : TauCeti.qTheta q (t⁻¹ ^ 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 2 3 (by decide) k
      (by change a 2 * a 3 = q ^ k; rw [h23]; exact hk)
  have hcongr : normContourInt
      (fun z ↦ thetaPm q (z ^ 2) / thetaBipm q s⁻¹ w z * mSeed q t z u) C =
      (TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q * thetaPm q (u ^ 2)) *
        normContourInt (seedIntegrand q a) C := by
    rw [← normContourInt_const_mul]
    refine normContourInt_congr fun z _ ↦ ?_
    rw [mSeed_def, seedIntegrand_def, prod_four_thetaShiftPm_eq_thetaBipm,
      thetaBipm_comm q t⁻¹ z u]
    ring
  rw [mOp_def, hcongr, show TauCeti.qTheta q (s⁻¹ ^ 2) * eulerSqHalf q *
      ((TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q * thetaPm q (u ^ 2)) *
        normContourInt (seedIntegrand q a) C) =
      TauCeti.qTheta q (s⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q *
        thetaPm q (u ^ 2) * (eulerSqHalf q * normContourInt (seedIntegrand q a) C) by ring,
    hdec, hq_div, h01, h23, show TauCeti.qTheta q (s⁻¹ ^ 2) * TauCeti.qTheta q (a 0 * a 2) *
      TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
      TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (t⁻¹ ^ 2) =
      TauCeti.qTheta q (s⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2) *
        thetaBipm q (s * t)⁻¹ w u by rw [← hmid]; ring, mSeed_def]
  have hθs' : TauCeti.qTheta q (1 / s ^ 2) ≠ 0 := by simpa [one_div] using hθs
  have hθt' : TauCeti.qTheta q (1 / t ^ 2) ≠ 0 := by simpa [one_div] using hθt
  field_simp [hθs', hθt']

/-- Concrete realization of `\eqref{flippingrelation}` and `main.tex:257–268` for `(mOp, mSeed)`:
applying `mOp q p C₁` to `w ↦ mSeed q (s * t) w u` agrees with applying `mOp q (s * p) C₂` to
`z ↦ mSeed q t z u` at `x` (both evaluating to `mSeed q (s * p * t) x u`). -/
theorem bailey_tilde_pair_id {q s t p x u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hs : s ≠ 0) (ht : t ≠ 0) (hp : p ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0)
    (hsep₁ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] i ≠
        ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] j * q ^ k)
    (hprod₁ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] i *
        ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] j ≠ q ^ k)
    (hsep₂ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] i ≠
        ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] j * q ^ k)
    (hprod₂ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] i *
        ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] j ≠ q ^ k)
    {C₁ C₂ : TauCeti.Contour.Cycle}
    (hC₁ : IsPositivePoleCycle q ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] C₁)
    (hC₂ : IsPositivePoleCycle q ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] C₂) :
    mOp q p C₁ (fun w ↦ mSeed q (s * t) w u) x = mOp q (s * p) C₂ (fun z ↦ mSeed q t z u) x := by
  rw [bailey_seed_identity hq0 hq1 hp (mul_ne_zero hs ht) hx hu hsep₁ hprod₁ hC₁,
    bailey_seed_identity hq0 hq1 (mul_ne_zero hs hp) ht hx hu hsep₂ hprod₂ hC₂,
    show p * (s * t) = s * p * t by ring]

end SeedEvaluation

end Papers.arxiv_2510_19713

end
