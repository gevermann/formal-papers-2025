module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03974.Conjugate

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Biconjugate, Subdifferential, and Proximal Operator of the Regularizer

Closed-form characterization of the Legendre–Fenchel biconjugate $g^{\star\star}$, its effective
domain $\mathrm{dom}\,g^{\star\star}$, its tightest lower-semicontinuous convex minorant property,
its subdifferential $\partial g^{\star\star}$, and its proximal operator
$\mathrm{prox}_{\gamma g^{\star\star}}$ for the sparsity-inducing regularizer
$g(x) = \lambda \|x\|_0 + h(x)$, formalized under standard Lean axioms for Elvira, Guyard, and
Herzet (`arXiv:2506.03974`).

## Main declarations

- **Effective domain, biconjugate formula, and tightest convex lower bound**:
  `biconjugate_h_eq`, `biconjugate_regFun_le`, `le_biconjugate_regFun_of_convex_lsc`,
  `biconjugate_regFun_ne_top_iff`, `dom_biconjugate_regFun_eq`,
  `biconjugate_regFun_eq_mul_abs_of_le`, `biconjugate_regFun_eq_add_of_le`,
  `biconjugate_regFun_eq`.
- **Subdifferential of $g^{\star\star}$**:
  `subdifferential_biconjugate_regFun_zero`, `subdifferential_biconjugate_regFun_of_abs_lt`,
  `subdifferential_biconjugate_regFun_of_abs_eq`, `subdifferential_biconjugate_regFun_of_lt_abs`,
  `subdifferential_biconjugate_regFun`.
- **Proximal operator of $g^{\star\star}$**:
  `proximalOp_biconjugate_regFun_of_abs_le`, `proximalOp_biconjugate_regFun_of_lt_abs_le`,
  `proximalOp_biconjugate_regFun_of_lt`, `proximalOp_biconjugate_regFun`,
  `proximalOp_biconjugate_regFun_pos`.

## Source correspondence

- `sections/implementation.tex`:
  `\label{sec:characterisation-g**}`, `\label{eq:prop:operator-prox-gbiconj}`.
- `sections/bnb.tex`:
  `\label{sec:bnb:lower-bounding}` (tightest convex lower-bound property of $g^{\star\star}$).
- `sections/proofs-biconj-g.tex`:
  `\label{app:proofs-g**}`,
  `\label{proof:operator-prox-g**}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2506_03974

/-! ### Private algebraic, symmetry, and reciprocity helpers -/

section PrivateHelpers

private lemma le_iSup_mem {P : ℝ → Prop} {v : ℝ} (hv : P v) :
    (v : EReal) ≤ ⨆ (u : ℝ) (_ : P u), (u : EReal) :=
  (le_iSup (fun _ : P v ↦ (v : EReal)) hv).trans
    (le_iSup (fun u : ℝ ↦ ⨆ (_ : P u), (u : EReal)) v)

private lemma innerₗ_flip_eq : (innerₗ ℝ).flip = innerₗ ℝ :=
  LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by simp

private lemma coe_nnreal_ereal (γ : ℝ≥0) : (γ : EReal) = ((γ : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left γ.coe_nonneg]

private lemma abs_mul_sign_eq (v : ℝ) : |v| * Real.sign v = v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp [abs_of_neg hv, Real.sign_of_neg hv]
  · simp
  · simp [abs_of_pos hv, Real.sign_of_pos hv]

private lemma sign_mul_abs_eq (v : ℝ) : Real.sign v * |v| = v := by
  rw [mul_comm, abs_mul_sign_eq]

private lemma abs_sign_mul_of_nonneg {x s : ℝ} (hx : x ≠ 0) (hs : 0 ≤ s) :
    |Real.sign x * s| = s := by
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · rw [Real.sign_of_neg hx', neg_one_mul, abs_neg, abs_of_nonneg hs]
  · rw [Real.sign_of_pos hx', one_mul, abs_of_nonneg hs]

private lemma sign_sign_mul_of_pos {x s : ℝ} (hx : x ≠ 0) (hs : 0 < s) :
    Real.sign (Real.sign x * s) = Real.sign x := by
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · have hneg : Real.sign x * s < 0 := by rw [Real.sign_of_neg hx']; linarith
    rw [Real.sign_of_neg hneg, Real.sign_of_neg hx']
  · have hpos : 0 < Real.sign x * s := by rw [Real.sign_of_pos hx']; linarith
    rw [Real.sign_of_pos hpos, Real.sign_of_pos hx']

private lemma mem_subdifferential_neg_iff_of_even {φ : ℝ → EReal} (heven : Function.Even φ)
    (v x : ℝ) :
    x ∈ TauCeti.subdifferential (innerₗ ℝ) φ (-v) ↔
      -x ∈ TauCeti.subdifferential (innerₗ ℝ) φ v := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff, heven v]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h z
  · have hz := h (-z)
    rw [heven z] at hz
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hz ⊢
    rwa [show x * (-z - -v) = -x * (z - v) by ring] at hz
  · have hz := h (-z)
    rw [heven z] at hz
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hz ⊢
    rwa [show -x * (-z - v) = x * (z - -v) by ring] at hz

private lemma mem_subdifferential_abs_of_same_sign {φ : ℝ → EReal} (heven : Function.Even φ)
    {x v : ℝ} (hsign : Real.sign x = Real.sign v)
    (hx : x ∈ TauCeti.subdifferential (innerₗ ℝ) φ v) :
    |x| ∈ TauCeti.subdifferential (innerₗ ℝ) φ |v| := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hsign_x : Real.sign x = -1 := hsign.trans (Real.sign_of_neg hv)
    have hx0 : x < 0 := by
      rcases lt_trichotomy x 0 with hx' | rfl | hx'
      · exact hx'
      · simp at hsign_x
      · rw [Real.sign_of_pos hx'] at hsign_x
        norm_num at hsign_x
    rw [abs_of_neg hv, abs_of_neg hx0]
    have hx' : x ∈ TauCeti.subdifferential (innerₗ ℝ) φ (-(-v)) := by rwa [neg_neg]
    exact (mem_subdifferential_neg_iff_of_even heven (-v) x).1 hx'
  · have hx0 : x = 0 := by
      rcases lt_trichotomy x 0 with hx' | rfl | hx'
      · rw [Real.sign_of_neg hx', Real.sign_zero] at hsign
        norm_num at hsign
      · rfl
      · rw [Real.sign_of_pos hx', Real.sign_zero] at hsign
        norm_num at hsign
    simpa [hx0] using hx
  · have hsign_x : Real.sign x = 1 := hsign.trans (Real.sign_of_pos hv)
    have hx0 : 0 < x := by
      rcases lt_trichotomy x 0 with hx' | rfl | hx'
      · rw [Real.sign_of_neg hx'] at hsign_x
        norm_num at hsign_x
      · simp at hsign_x
      · exact hx'
    rwa [abs_of_pos hv, abs_of_pos hx0]

private lemma mem_subdifferential_of_mem_subdifferential_abs {φ : ℝ → EReal}
    (heven : Function.Even φ) {x s : ℝ} (hx : x ≠ 0)
    (hmem : |x| ∈ TauCeti.subdifferential (innerₗ ℝ) φ s) :
    x ∈ TauCeti.subdifferential (innerₗ ℝ) φ (Real.sign x * s) := by
  rcases lt_or_gt_of_ne hx with hx0 | hx0
  · rw [Real.sign_of_neg hx0, neg_one_mul]
    rw [abs_of_neg hx0] at hmem
    have hmem' : -x ∈ TauCeti.subdifferential (innerₗ ℝ) φ (-(-s)) := by rwa [neg_neg]
    have hres := (mem_subdifferential_neg_iff_of_even heven (-s) (-x)).1 hmem'
    rwa [neg_neg] at hres
  · rw [Real.sign_of_pos hx0, one_mul]
    rwa [abs_of_pos hx0] at hmem

private lemma mem_subdifferential_h_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) (x v : ℝ) :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) h x ↔
      x ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ).flip
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) x = h x := by
    rw [innerₗ_flip_eq]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hconv hlsc hh.ne_bot) x
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbiconj (y := v)
  rw [innerₗ_flip_eq] at hrec
  exact hrec.symm

private lemma mem_subdifferential_biconjugate_regFun_iff {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam) (x v : ℝ) :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) x ↔
      x ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v := by
  have hgStar := inGamma0_fenchelConjugate_regFun hh hlam
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ).flip
      (TauCeti.fenchelConjugate (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam))) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v := by
    rw [innerₗ_flip_eq]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hgStar.convex_epigraph hgStar.lowerSemicontinuous hgStar.ne_bot) v
  rw [biconjugate_def]
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbiconj (y := x)
  rwa [innerₗ_flip_eq] at hrec

private lemma mem_subdifferential_fenchelConjugate_regFun_at_pertSlope
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    (hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0) {u : ℝ} :
    u ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) (pertSlope h lam) ↔
      0 ≤ u ∧ (u : EReal) ≤ pertLimit h lam := by
  have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  rw [subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne
    (abs_of_pos htau_pos), Set.mem_ofPred_eq, Real.sign_of_pos htau_pos]
  exact ⟨by rintro ⟨t, ht0, htμ, rfl⟩; simpa using ⟨ht0, htμ⟩,
    fun ⟨hu0, huμ⟩ ↦ ⟨u, hu0, huμ, (one_mul u).symm⟩⟩

private lemma mem_subdifferential_biconjugate_regFun_iff_of_eq_zero_on_nonneg
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (heven : Function.Even h)
    (hz : ∀ y : ℝ, 0 ≤ y → h y = 0) {lam : ℝ} (hlam : 0 < lam) (x v : ℝ) :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) x ↔ v = 0 := by
  rw [mem_subdifferential_biconjugate_regFun_iff hh hlam.le x v]
  have hz_all : ∀ y : ℝ, h y = 0 := eq_zero_of_even_of_eq_zero_on_nonneg heven hz
  have hsub := subdifferential_fenchelConjugate_regFun_of_eq_zero hh heven hz_all hlam.le
  constructor
  · intro hx
    have hv_dom : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hx
    have hv_mem : v ∈ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) u ≠ ⊤} :=
      hv_dom
    rw [hsub.1, Set.mem_singleton_iff] at hv_mem
    exact hv_mem
  · rintro rfl
    rw [hsub.2]
    exact Set.mem_univ x

end PrivateHelpers

/-! ### Effective domain, biconjugate formula, and tightest convex lower bound -/

section BiconjugateFormula

/-- By the Fenchel–Moreau theorem, $h^{\star\star} = h$ under `IsZeroMinimized`, lower
semicontinuity, and epigraph convexity. -/
theorem biconjugate_h_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    biconjugate h = h := by
  rw [biconjugate_def]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hh.ne_bot

/-- The biconjugate $g^{\star\star}$ minorizes $g$ pointwise on $\mathbb{R}$. -/
theorem biconjugate_regFun_le (h : ℝ → EReal) (lam x : ℝ) :
    biconjugate (regFun h lam) x ≤ regFun h lam x := by
  rw [biconjugate_apply]
  have hle := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ ℝ) (regFun h lam) x
  rwa [innerₗ_flip_eq] at hle

/-- Every proper-below-$\top$, lower-semicontinuous, convex minorant $\varphi \le g$ satisfies
$\varphi \le g^{\star\star}$: $g^{\star\star}$ is the tightest lower-semicontinuous convex lower
bound on $g$. -/
theorem le_biconjugate_regFun_of_convex_lsc {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {h : ℝ → EReal} {lam : ℝ} (hle : φ ≤ regFun h lam) :
    φ ≤ biconjugate (regFun h lam) := by
  intro x
  have hbiconj_φ : TauCeti.fenchelConjugate (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) φ) x = φ x :=
    congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot) x
  have h1 : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) φ :=
    TauCeti.fenchelConjugate_antitone (innerₗ ℝ) hle
  have h2 := TauCeti.fenchelConjugate_antitone (innerₗ ℝ) h1 x
  rw [← biconjugate_apply] at h2
  exact hbiconj_φ.symm.trans_le h2

private lemma h_le_biconjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    h x ≤ biconjugate (regFun h lam) x := by
  have h1 : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) h :=
    TauCeti.fenchelConjugate_antitone (innerₗ ℝ) (le_regFun hlam)
  have h2 := TauCeti.fenchelConjugate_antitone (innerₗ ℝ) h1 x
  rw [← biconjugate_apply, ← biconjugate_apply, biconjugate_h_eq hh hlsc hconv] at h2
  exact h2

/-- Pointwise effective-domain equivalence $\mathrm{dom}\,g^{\star\star} = \mathrm{dom}\,h$ for
$\lambda \ge 0$. -/
theorem biconjugate_regFun_ne_top_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    biconjugate (regFun h lam) x ≠ ⊤ ↔ h x ≠ ⊤ := by
  constructor
  · intro hx_top
    exact ne_top_of_le_ne_top hx_top (h_le_biconjugate_regFun hh hlsc hconv hlam x)
  · intro hx_top
    have hle : biconjugate (regFun h lam) x ≤ h x + (lam : EReal) :=
      (biconjugate_regFun_le h lam x).trans (regFun_le_add_const hlam x)
    exact ne_top_of_le_ne_top (EReal.add_ne_top hx_top (EReal.coe_ne_top lam)) hle

/-- Equality of effective domains $\mathrm{dom}\,g^{\star\star} = \mathrm{dom}\,h$ for
$\lambda \ge 0$. -/
theorem dom_biconjugate_regFun_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 ≤ lam) :
    {x : ℝ | biconjugate (regFun h lam) x ≠ ⊤} = {x : ℝ | h x ≠ ⊤} := by
  ext x
  exact biconjugate_regFun_ne_top_iff hh hlsc hconv hlam x

/-- Linear branch of $g^{\star\star}$: for $|x| \le \mu$, $g^{\star\star}(x) = \tau |x|$. -/
theorem biconjugate_regFun_eq_mul_abs_of_le {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : ((|x| : ℝ) : EReal) ≤ pertLimit h lam) :
    biconjugate (regFun h lam) x = ((pertSlope h lam * |x| : ℝ) : EReal) := by
  set u : ℝ := |x|
  set τ : ℝ := pertSlope h lam
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  have hu_eq : biconjugate (regFun h lam) x = biconjugate (regFun h lam) u := by
    rcases le_or_gt 0 x with hx0 | hx0
    · simp [u, abs_of_nonneg hx0]
    · dsimp only [u]
      rw [abs_of_neg hx0, even_biconjugate_regFun heven lam x]
  have hu_sub : u ∈ TauCeti.subdifferential (innerₗ ℝ) gStar τ := by
    by_cases hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0
    · exact (mem_subdifferential_fenchelConjugate_regFun_at_pertSlope
        hh hlsc hconv heven hlam hne).2 ⟨abs_nonneg x, hx⟩
    · push Not at hne
      have hz_all : ∀ y : ℝ, h y = 0 := eq_zero_of_even_of_eq_zero_on_nonneg heven hne
      have htau0 : τ = 0 := pertSlope_eq_zero_of_eq_zero_on_nonneg hh hne lam
      rw [htau0, (subdifferential_fenchelConjugate_regFun_of_eq_zero hh heven hz_all hlam.le).2]
      exact Set.mem_univ u
  have hfy := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hu_sub
  have htau_g0 : gStar τ = 0 :=
    (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam τ).2
      (by rw [abs_of_nonneg (pertSlope_nonneg hh hlam.le)])
  rw [hu_eq, biconjugate_apply]
  change TauCeti.fenchelConjugate (innerₗ ℝ) gStar u = ((τ * u : ℝ) : EReal)
  rw [hfy, htau_g0, sub_zero]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm u τ]

private lemma biconjugate_regFun_eq_add_of_lt_interior {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    (hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0)
    {u : ℝ} (hu_lt : pertLimit h lam < (u : EReal))
    (hu_int : u ∈ interior {y : ℝ | biconjugate (regFun h lam) y ≠ ⊤}) :
    biconjugate (regFun h lam) u = h u + (lam : EReal) := by
  set τ : ℝ := pertSlope h lam
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  have hmu_pos : 0 < pertLimit h lam := pertLimit_pos hh hlsc hconv hlam
  have hu_pos : 0 < u := by
    have hp := hmu_pos.trans hu_lt
    rwa [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hp
  obtain ⟨v, hv⟩ := VariationalAnalysis.nonempty_subdifferential_innerₗ_of_mem_interior
    (inGamma0_biconjugate_regFun hh hlam.le).convex_epigraph
    (inGamma0_biconjugate_regFun hh hlam.le).ne_bot hu_int
  have hv_nonneg : 0 ≤ v := nonneg_of_mem_subdifferential_pos
    (biconjugate_regFun_zero hh hlam.le) (biconjugate_regFun_nonneg hh hlam.le) hu_pos hv
  have hu_gStar : u ∈ TauCeti.subdifferential (innerₗ ℝ) gStar v :=
    (mem_subdifferential_biconjugate_regFun_iff hh hlam.le u v).1 hv
  have hv_dom : gStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu_gStar
  have htau_lt_v : τ < v := by
    by_contra! hv_le
    rcases eq_or_lt_of_le hv_le with rfl | hv_lt
    · have hu_mem := (mem_subdifferential_fenchelConjugate_regFun_at_pertSlope
        hh hlsc hconv heven hlam hne).1 hu_gStar
      exact not_le_of_gt hu_lt hu_mem.2
    · have hv_abs : |v| < τ := by rwa [abs_of_nonneg hv_nonneg]
      rw [subdifferential_fenchelConjugate_regFun_of_abs_lt hh hlsc hconv heven hlam hv_abs,
        Set.mem_singleton_iff] at hu_gStar
      linarith
  have hgStar_eq : gStar v = hStar v - (lam : EReal) :=
    fenchelConjugate_regFun_eq_sub_of_pertSlope_lt hh hconv hlam.le htau_lt_v
  have hu_hStar : u ∈ TauCeti.subdifferential (innerₗ ℝ) hStar v := by
    rwa [← subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom
      (by rwa [abs_of_nonneg hv_nonneg])]
  have hfy_g := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).1 hu_gStar
  have hfy_h := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).1 hu_hStar
  rw [← biconjugate_apply] at hfy_g hfy_h
  rw [biconjugate_h_eq hh hlsc hconv] at hfy_h
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hfy_g hfy_h
  have hv_h_top : hStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu_hStar
  have hv_h_bot : hStar v ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ ℝ) hu_hStar
  have hu_g_top : biconjugate (regFun h lam) u ≠ ⊤ := interior_subset hu_int
  have hu_g_bot : biconjugate (regFun h lam) u ≠ ⊥ :=
    (inGamma0_biconjugate_regFun hh hlam.le).ne_bot u
  have hu_h_top : h u ≠ ⊤ :=
    (biconjugate_regFun_ne_top_iff hh hlsc hconv hlam.le u).1 hu_g_top
  have hu_h_bot : h u ≠ ⊥ := hh.ne_bot u
  rw [hgStar_eq, ← EReal.coe_toReal hv_h_top hv_h_bot, ← EReal.coe_toReal hu_g_top hu_g_bot,
    ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy_g
  rw [← EReal.coe_toReal hv_h_top hv_h_bot, ← EReal.coe_toReal hu_h_top hu_h_bot,
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy_h
  rw [← EReal.coe_toReal hu_g_top hu_g_bot, ← EReal.coe_toReal hu_h_top hu_h_bot,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith

private lemma biconjugate_regFun_eq_add_of_nonneg_le {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {u : ℝ} (hu : pertLimit h lam ≤ (u : EReal)) :
    biconjugate (regFun h lam) u = h u + (lam : EReal) := by
  have hmu_lt : pertLimit h lam < ⊤ := hu.trans_lt (EReal.coe_lt_top u)
  have hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0 := by
    by_contra! hz
    exact hmu_lt.ne (pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam)
  set m : ℝ := (pertLimit h lam).toReal
  have hm_eq : (m : EReal) = pertLimit h lam :=
    coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu_lt
  have hm_pos : 0 < m := by
    have hp := pertLimit_pos hh hlsc hconv hlam
    rwa [← hm_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hp
  have hm_le_u : m ≤ u := by
    rwa [← hm_eq, EReal.coe_le_coe_iff] at hu
  rcases eq_or_lt_of_le hm_le_u with rfl | hm_lt_u
  · have hm_abs : ((|m| : ℝ) : EReal) ≤ pertLimit h lam := by
      rw [abs_of_pos hm_pos, hm_eq]
    rw [biconjugate_regFun_eq_mul_abs_of_le hh hlsc hconv heven hlam hm_abs, abs_of_pos hm_pos,
      apply_h_pertLimit_eq hh hlsc hconv hlam hmu_lt, ← EReal.coe_add]
    congr 1
    ring
  · by_cases hu_dom : biconjugate (regFun h lam) u = ⊤
    · have hu_h_top : h u = ⊤ := by
        by_contra hne_top
        exact ((biconjugate_regFun_ne_top_iff hh hlsc hconv hlam.le u).2 hne_top) hu_dom
      rw [hu_dom, hu_h_top, EReal.top_add_coe]
    · set D : Set ℝ := {y : ℝ | h y ≠ ⊤}
      have hu_D : u ∈ D := (biconjugate_regFun_ne_top_iff hh hlsc hconv hlam.le u).1 hu_dom
      have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hconv
      obtain ⟨x₀, hx₀_pos, hx₀_top⟩ := hh.exists_pos_ne_top
      have hneg_x₀_top : h (-x₀) ≠ ⊤ := by simpa [heven x₀] using hx₀_top
      have h0_int : (0 : ℝ) ∈ interior D := mem_interior.2
        ⟨Set.Ioo (-x₀) x₀, Set.Ioo_subset_Icc_self.trans
          (hD_conv.ordConnected.out hneg_x₀_top hx₀_top), isOpen_Ioo,
          ⟨neg_lt_zero.2 hx₀_pos, hx₀_pos⟩⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0_int)
      set a : ℝ := (m / u + 1) / 2
      have ha_lt_one : a < 1 := by
        have h1 : m / u < 1 := (div_lt_one (hm_pos.trans hm_lt_u)).2 hm_lt_u
        dsimp only [a]
        linarith
      have hcombo_int : ∀ θ ∈ Set.Ioo a 1, θ * u ∈ interior D := by
        intro θ ⟨hθa, hθ1⟩
        have hθ_pos : 0 < θ := by
          have h0_lt_a : 0 < a := by
            have hdiv : 0 < m / u := div_pos hm_pos (hm_pos.trans hm_lt_u)
            dsimp only [a]
            linarith
          exact h0_lt_a.trans hθa
        refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2
          ⟨(1 - θ) * r, mul_pos (sub_pos.2 hθ1) hr_pos, fun y hy ↦ ?_⟩)
        set z : ℝ := (y - θ * u) / (1 - θ)
        have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
            abs_of_pos (sub_pos.2 hθ1), div_lt_iff₀ (sub_pos.2 hθ1)]
          rw [Metric.mem_ball, Real.dist_eq] at hy
          linarith
        have hz_D : z ∈ D := hr_sub hz_ball
        have hy_eq : (1 - θ) • z + θ • u = y := by
          simp only [smul_eq_mul, z]
          rw [mul_div_cancel₀ _ (sub_pos.2 hθ1).ne']
          ring
        rw [← hy_eq]
        exact hD_conv hz_D hu_D (sub_pos.2 hθ1).le hθ_pos.le (sub_add_cancel 1 θ)
      have hev_eq : ∀ᶠ θ in nhdsWithin 1 (Set.Iio 1),
          (biconjugate (regFun h lam) (θ * u)).toReal = (h (θ * u)).toReal + lam := by
        refine Filter.eventually_of_mem (Ioo_mem_nhdsLT ha_lt_one) fun θ hθ ↦ ?_
        have hθu_int_D : θ * u ∈ interior D := hcombo_int θ hθ
        have hθu_int_g : θ * u ∈ interior {y : ℝ | biconjugate (regFun h lam) y ≠ ⊤} := by
          rwa [dom_biconjugate_regFun_eq hh hlsc hconv hlam.le]
        have hm_lt_θu : pertLimit h lam < ((θ * u : ℝ) : EReal) := by
          rw [← hm_eq, EReal.coe_lt_coe_iff]
          have hu_pos : 0 < u := hm_pos.trans hm_lt_u
          have h1 : m / u < θ := by
            have : m / u < a := by
              have hdiv : m / u < 1 := (div_lt_one hu_pos).2 hm_lt_u
              dsimp only [a]
              linarith
            exact this.trans hθ.1
          exact (div_lt_iff₀ hu_pos).1 h1
        have heq_ereal := biconjugate_regFun_eq_add_of_lt_interior hh hlsc hconv heven hlam hne
          hm_lt_θu hθu_int_g
        have hθu_top : h (θ * u) ≠ ⊤ := interior_subset hθu_int_D
        rw [heq_ereal]
        conv_lhs =>
          rw [← EReal.coe_toReal hθu_top (hh.ne_bot _), ← EReal.coe_add, EReal.toReal_coe]
      have htend_arg : Tendsto (fun θ : ℝ ↦ θ * u) (nhdsWithin 1 (Set.Iio 1))
          (nhdsWithin u D) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsLT ha_lt_one)
          fun θ hθ ↦ interior_subset (hcombo_int θ hθ)⟩
        have hcont : ContinuousAt (fun θ : ℝ ↦ θ * u) 1 :=
          (continuous_id.mul_const u).continuousAt
        rw [ContinuousAt, one_mul] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      have htend_g : Tendsto (fun θ : ℝ ↦ (biconjugate (regFun h lam) (θ * u)).toReal)
          (nhdsWithin 1 (Set.Iio 1)) (𝓝 (biconjugate (regFun h lam) u).toReal) := by
        have hcwa : ContinuousWithinAt (fun y ↦ (biconjugate (regFun h lam) y).toReal) D u := by
          have hc := continuousOn_biconjugate_regFun hh hlam.le
          rw [dom_biconjugate_regFun_eq hh hlsc hconv hlam.le] at hc
          exact hc u hu_D
        exact hcwa.tendsto.comp htend_arg
      have htend_h : Tendsto (fun θ : ℝ ↦ (h (θ * u)).toReal + lam)
          (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((h u).toReal + lam)) :=
        ((continuousOn_h hh hlsc hconv u hu_D).tendsto.comp htend_arg).add tendsto_const_nhds
      have htoReal : (biconjugate (regFun h lam) u).toReal = (h u).toReal + lam :=
        tendsto_nhds_unique (htend_g.congr' hev_eq) htend_h
      rw [← EReal.coe_toReal hu_dom ((inGamma0_biconjugate_regFun hh hlam.le).ne_bot u),
        ← EReal.coe_toReal hu_D (hh.ne_bot u), ← EReal.coe_add, htoReal]

/-- Outer branch of $g^{\star\star}$: for $|x| \ge \mu$, $g^{\star\star}(x) = h(x) + \lambda$. -/
theorem biconjugate_regFun_eq_add_of_le {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : pertLimit h lam ≤ ((|x| : ℝ) : EReal)) :
    biconjugate (regFun h lam) x = h x + (lam : EReal) := by
  have heq := biconjugate_regFun_eq_add_of_nonneg_le hh hlsc hconv heven hlam hx
  rcases le_or_gt 0 x with hx0 | hx0
  · rwa [abs_of_nonneg hx0] at heq
  · rwa [abs_of_neg hx0, even_biconjugate_regFun heven lam x, heven x] at heq

/-- Closed-form expression for the biconjugate $g^{\star\star}(x)$ of
$g(x) = \lambda \|x\|_0 + h(x)$: equal to $\tau |x|$ when $|x| \le \mu$, and $h(x) + \lambda$
otherwise. -/
theorem biconjugate_regFun_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    biconjugate (regFun h lam) x =
      if ((|x| : ℝ) : EReal) ≤ pertLimit h lam then
        ((pertSlope h lam * |x| : ℝ) : EReal)
      else
        h x + (lam : EReal) := by
  by_cases hx : ((|x| : ℝ) : EReal) ≤ pertLimit h lam
  · simp only [hx, ↓reduceIte]
    exact biconjugate_regFun_eq_mul_abs_of_le hh hlsc hconv heven hlam hx
  · simp only [hx, ↓reduceIte]
    exact biconjugate_regFun_eq_add_of_le hh hlsc hconv heven hlam (le_of_not_ge hx)

end BiconjugateFormula

/-! ### Subdifferential of $g^{\star\star}$ -/

section SubdifferentialGBiconj

private lemma sign_eq_and_mem_abs_of_mem_subdifferential_fenchelConjugate_h
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (heven : Function.Even h)
    {x v : ℝ} (hx : x ≠ 0) (hv : v ≠ 0)
    (hmem : x ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v) :
    Real.sign x = Real.sign v ∧
      |x| ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) |v| := by
  have hsign : Real.sign x = Real.sign v := by
    rcases lt_or_gt_of_ne hv with hv0 | hv0
    · have hmem_neg := (mem_subdifferential_neg_iff_of_even
        (even_fenchelConjugate_h heven) (-v) x).1 (by rwa [neg_neg])
      have hneg_nonneg := nonneg_of_mem_subdifferential_pos
        (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh) (neg_pos.2 hv0) hmem_neg
      have hx0 : x < 0 := lt_of_le_of_ne (neg_nonneg.1 hneg_nonneg) hx
      rw [Real.sign_of_neg hx0, Real.sign_of_neg hv0]
    · have hx_nonneg := nonneg_of_mem_subdifferential_pos
        (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh) hv0 hmem
      have hx0 : 0 < x := lt_of_le_of_ne hx_nonneg hx.symm
      rw [Real.sign_of_pos hx0, Real.sign_of_pos hv0]
  exact ⟨hsign, mem_subdifferential_abs_of_same_sign (even_fenchelConjugate_h heven) hsign hmem⟩

private lemma eq_zero_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_lt
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x v : ℝ} (hv : |v| < pertSlope h lam)
    (hx : x ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v) : x = 0 := by
  rwa [subdifferential_fenchelConjugate_regFun_of_abs_lt hh hlsc hconv heven hlam hv,
    Set.mem_singleton_iff] at hx

private lemma sign_and_abs_le_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_eq
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    (hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0) {x v : ℝ} (hx_ne : x ≠ 0)
    (hv : |v| = pertSlope h lam)
    (hx : x ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v) :
    Real.sign x = Real.sign v ∧ ((|x| : ℝ) : EReal) ≤ pertLimit h lam := by
  have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv; linarith
  rw [subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne hv,
    Set.mem_ofPred_eq] at hx
  obtain ⟨t, ht0, ht_le, hxt⟩ := hx
  have ht_pos : 0 < t := by
    by_contra! ht_le0
    have ht0' : t = 0 := le_antisymm ht_le0 ht0
    rw [ht0', mul_zero] at hxt
    exact hx_ne hxt
  have hsign : Real.sign x = Real.sign v := by
    rw [hxt]
    exact sign_sign_mul_of_pos hv_ne ht_pos
  have habs : |x| = t := by
    rw [hxt]
    exact abs_sign_mul_of_nonneg hv_ne ht0
  exact ⟨hsign, habs ▸ ht_le⟩

private lemma le_pertLimit_toReal_of_mem_subdifferential_fenchelConjugate_h
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hmu : pertLimit h lam < ⊤)
    {v x : ℝ} (hv : v ≤ pertSlope h lam)
    (hx : x ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v) :
    x ≤ (pertLimit h lam).toReal := by
  have htau_pos : 0 < pertSlope h lam :=
    (pertSlope_pos_and_lt_pertDomBound_of_pertLimit_lt_top hh hlsc hconv hlam hmu).1
  have hm_mem := mem_subdifferential_fenchelConjugate_h_of_pertLimit_lt_top hh hlsc hconv hlam hmu
  have hm_coe := coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · have hx0 := nonneg_of_mem_subdifferential_pos
      (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh) htau_pos hx
    have hle : (x : EReal) ≤ pertLimit h lam := by
      rw [pertLimit_eq_iSup ⟨_, hm_mem⟩]
      exact le_iSup_mem ⟨hx0, hx⟩
    rwa [← hm_coe, EReal.coe_le_coe_iff] at hle
  · have hmono := VariationalAnalysis.iSup_subdifferential_le_iInf_subdifferential
      (φ := TauCeti.fenchelConjugate (innerₗ ℝ) h) hv_lt
    have h1 : (x : EReal) ≤ ⨆ (u : ℝ)
        (_ : u ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v),
        (u : EReal) := le_iSup_mem hx
    have h2 : (⨅ (w : ℝ)
        (_ : w ∈ TauCeti.subdifferential (innerₗ ℝ)
          (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)),
        (w : EReal)) ≤ ((pertLimit h lam).toReal : EReal) := iInf₂_le _ hm_mem
    exact EReal.coe_le_coe_iff.1 ((h1.trans hmono).trans h2)

/-- Subdifferential of $g^{\star\star}$ at the origin:
$\partial g^{\star\star}(0) = [-\tau, \tau]$. -/
theorem subdifferential_biconjugate_regFun_zero {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) 0 =
      Set.Icc (-pertSlope h lam) (pertSlope h lam) := by
  by_cases hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0
  · set τ : ℝ := pertSlope h lam
    set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
    ext v
    rw [mem_subdifferential_biconjugate_regFun_iff hh hlam.le 0 v, Set.mem_Icc, ← abs_le]
    constructor
    · intro h0
      have hv_dom : gStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) h0
      by_contra! hv_gt
      rw [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom hv_gt]
        at h0
      have hfy := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).1 h0
      rw [← biconjugate_apply, biconjugate_h_eq hh hlsc hconv, hh.apply_zero, add_zero] at hfy
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, zero_mul,
        EReal.coe_zero] at hfy
      have hlt := lt_fenchelConjugate_h_of_pertSlope_lt_of_nonneg hh hlam.le hv_gt
      have heven_v : TauCeti.fenchelConjugate (innerₗ ℝ) h |v| =
          TauCeti.fenchelConjugate (innerₗ ℝ) h v := by
        rcases le_or_gt 0 v with hv0 | hv0
        · rw [abs_of_nonneg hv0]
        · rw [abs_of_neg hv0, even_fenchelConjugate_h heven]
      rw [heven_v, hfy, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
      linarith
    · intro hv_le
      rcases eq_or_lt_of_le hv_le with hv_eq | hv_lt
      · rw [subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne hv_eq]
        exact ⟨0, le_rfl, pertLimit_nonneg hh hlsc hconv hlam, by simp⟩
      · rw [subdifferential_fenchelConjugate_regFun_of_abs_lt hh hlsc hconv heven hlam hv_lt,
          Set.mem_singleton_iff]
  · push Not at hne
    have htau0 : pertSlope h lam = 0 := pertSlope_eq_zero_of_eq_zero_on_nonneg hh hne lam
    ext v
    rw [mem_subdifferential_biconjugate_regFun_iff_of_eq_zero_on_nonneg hh heven hne hlam 0 v,
      htau0, neg_zero, Set.mem_Icc]
    constructor
    · rintro rfl
      exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h2 h1

/-- Subdifferential of $g^{\star\star}$ in the interior linear region $0 < |x| < \mu$:
$\partial g^{\star\star}(x) = \{\mathrm{sign}(x)\,\tau\}$. -/
theorem subdifferential_biconjugate_regFun_of_abs_lt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx_pos : 0 < |x|) (hx_lt : ((|x| : ℝ) : EReal) < pertLimit h lam) :
    TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) x =
      {Real.sign x * pertSlope h lam} := by
  have hx_ne : x ≠ 0 := abs_pos.1 hx_pos
  by_cases hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0
  · set τ : ℝ := pertSlope h lam
    set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
    set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
    have htau_pos : 0 < τ := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
    ext v
    rw [mem_subdifferential_biconjugate_regFun_iff hh hlam.le x v, Set.mem_singleton_iff]
    constructor
    · intro hx_g
      have hv_dom : gStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hx_g
      rcases lt_trichotomy |v| τ with hv_lt | hv_eq | hv_gt
      · exact absurd (eq_zero_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_lt
          hh hlsc hconv heven hlam hv_lt hx_g) hx_ne
      · obtain ⟨hsign, _⟩ :=
          sign_and_abs_le_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_eq
            hh hlsc hconv heven hlam hne hx_ne hv_eq hx_g
        rw [hsign, ← hv_eq, sign_mul_abs_eq]
      · exfalso
        rw [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom hv_gt]
          at hx_g
        have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_gt; linarith
        obtain ⟨_, habs_mem⟩ :=
          sign_eq_and_mem_abs_of_mem_subdifferential_fenchelConjugate_h hh heven hx_ne hv_ne hx_g
        have hw_dom : hStar |v| ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) habs_mem
        have htau_lt_beta : (τ : EReal) < pertDomBound h :=
          (EReal.coe_lt_coe_iff.2 hv_gt).trans_le
            (le_pertDomBound_of_mem_dom_fenchelConjugate_h hh hw_dom)
        have htau_int := Ioo_zero_pertDomBound_subset_interior_dom_fenchelConjugate_h hh hlsc hconv
          htau_pos htau_lt_beta
        have hne_sub := VariationalAnalysis.nonempty_subdifferential_innerₗ_of_mem_interior
          (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
          (inGamma0_fenchelConjugate_h hh).ne_bot htau_int
        have hmono := VariationalAnalysis.iSup_subdifferential_le_iInf_subdifferential
          (φ := hStar) hv_gt
        have hmu_le : pertLimit h lam ≤ ((|x| : ℝ) : EReal) := by
          rw [pertLimit_eq_iSup hne_sub]
          refine iSup₂_le fun z ⟨_, hz⟩ ↦ ?_
          have h1 : (z : EReal) ≤ ⨆ (u : ℝ) (_ : u ∈ TauCeti.subdifferential (innerₗ ℝ) hStar τ),
              (u : EReal) := le_iSup_mem hz
          have h2 : (⨅ (w : ℝ) (_ : w ∈ TauCeti.subdifferential (innerₗ ℝ) hStar |v|),
              (w : EReal)) ≤ ((|x| : ℝ) : EReal) := iInf₂_le _ habs_mem
          exact (h1.trans hmono).trans h2
        exact not_le_of_gt hx_lt hmu_le
    · rintro rfl
      have hv_eq : |Real.sign x * τ| = τ := abs_sign_mul_of_nonneg hx_ne htau_pos.le
      rw [subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne hv_eq,
        sign_sign_mul_of_pos hx_ne htau_pos]
      exact ⟨|x|, abs_nonneg x, hx_lt.le, (sign_mul_abs_eq x).symm⟩
  · push Not at hne
    have htau0 : pertSlope h lam = 0 := pertSlope_eq_zero_of_eq_zero_on_nonneg hh hne lam
    ext v
    rw [mem_subdifferential_biconjugate_regFun_iff_of_eq_zero_on_nonneg hh heven hne hlam x v,
      htau0, mul_zero, Set.mem_singleton_iff]

/-- Subdifferential of $g^{\star\star}$ at the breakpoint $|x| = \mu$:
$\partial g^{\star\star}(x) = \mathrm{sign}(x)\,([\tau, \kappa] \cap \mathbb{R})$. -/
theorem subdifferential_biconjugate_regFun_of_abs_eq {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : ((|x| : ℝ) : EReal) = pertLimit h lam) :
    TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) x =
      {v : ℝ | ∃ s : ℝ, pertSlope h lam ≤ s ∧ (s : EReal) ≤ pertRightSlope h lam ∧
        v = Real.sign x * s} := by
  have hmu_lt : pertLimit h lam < ⊤ := hx ▸ EReal.coe_lt_top |x|
  have hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0 := by
    by_contra! hz
    exact hmu_lt.ne (pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam)
  have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  have hmu_pos : 0 < pertLimit h lam := pertLimit_pos hh hlsc hconv hlam
  have hx_pos : 0 < |x| := by
    have hp := hmu_pos.trans_eq hx.symm
    rwa [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hp
  have hx_ne : x ≠ 0 := abs_pos.1 hx_pos
  have hmu_toReal : (pertLimit h lam).toReal = |x| := by
    rw [← hx, EReal.toReal_coe]
  set τ : ℝ := pertSlope h lam
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  ext v
  rw [mem_subdifferential_biconjugate_regFun_iff hh hlam.le x v, Set.mem_ofPred_eq]
  constructor
  · intro hx_g
    have hv_dom : gStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hx_g
    have htau_le_abs : τ ≤ |v| := by
      by_contra! hv_lt
      exact hx_ne (eq_zero_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_lt
        hh hlsc hconv heven hlam hv_lt hx_g)
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at htau_le_abs; linarith
    refine ⟨|v|, htau_le_abs, ?_, ?_⟩
    · rcases eq_or_lt_of_le htau_le_abs with hv_eq | hv_gt
      · rw [← hv_eq]
        exact pertSlope_le_pertRightSlope hh hlsc hconv hlam hmu_lt
      · rw [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom hv_gt]
          at hx_g
        obtain ⟨_, habs_mem⟩ :=
          sign_eq_and_mem_abs_of_mem_subdifferential_fenchelConjugate_h hh heven hx_ne hv_ne hx_g
        have habs_h : |v| ∈ TauCeti.subdifferential (innerₗ ℝ) h |x| :=
          (mem_subdifferential_h_iff hh hlsc hconv |x| |v|).2 habs_mem
        rw [pertRightSlope_eq_iSup hmu_lt, hmu_toReal]
        exact le_iSup_mem ⟨abs_nonneg v, habs_h⟩
    · rcases eq_or_lt_of_le htau_le_abs with hv_eq | hv_gt
      · obtain ⟨hsign, _⟩ :=
          sign_and_abs_le_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_eq
            hh hlsc hconv heven hlam hne hx_ne hv_eq.symm hx_g
        rw [hsign, sign_mul_abs_eq]
      · rw [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom hv_gt]
          at hx_g
        obtain ⟨hsign, _⟩ :=
          sign_eq_and_mem_abs_of_mem_subdifferential_fenchelConjugate_h hh heven hx_ne hv_ne hx_g
        rw [hsign, sign_mul_abs_eq]
  · rintro ⟨s, htau_s, hs_kappa, rfl⟩
    have hs_pos : 0 < s := htau_pos.trans_le htau_s
    rcases eq_or_lt_of_le htau_s with rfl | htau_lt_s
    · have hv_eq : |Real.sign x * τ| = τ := abs_sign_mul_of_nonneg hx_ne htau_pos.le
      rw [subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne hv_eq,
        sign_sign_mul_of_pos hx_ne htau_pos]
      exact ⟨|x|, abs_nonneg x, hx.le, (sign_mul_abs_eq x).symm⟩
    · have htau_sub : τ ∈ TauCeti.subdifferential (innerₗ ℝ) h |x| := by
        simpa [hmu_toReal] using
          pertSlope_mem_subdifferential_h_of_pertLimit_lt_top hh hlsc hconv hlam hmu_lt
      have hs_sub_h : s ∈ TauCeti.subdifferential (innerₗ ℝ) h |x| := by
        obtain ⟨w, hw_sub, hsw⟩ : ∃ w ∈ TauCeti.subdifferential (innerₗ ℝ) h |x|, s ≤ w := by
          rcases eq_or_ne (pertRightSlope h lam) ⊤ with htop | htop
          · have hlt_iSup : (s : EReal) < ⨆ (w : ℝ)
                (_ : 0 ≤ w ∧ w ∈ TauCeti.subdifferential (innerₗ ℝ) h (pertLimit h lam).toReal),
                (w : EReal) := by
              rw [← pertRightSlope_eq_iSup hmu_lt, htop]
              exact EReal.coe_lt_top s
            simp only [lt_iSup_iff, exists_prop] at hlt_iSup
            obtain ⟨w, ⟨_, hw_sub⟩, hsw⟩ := hlt_iSup
            rw [hmu_toReal] at hw_sub
            exact ⟨w, hw_sub, (EReal.coe_lt_coe_iff.1 hsw).le⟩
          · set S : Set ℝ := Set.Ici 0 ∩ TauCeti.subdifferential (innerₗ ℝ) h |x|
            have hS_ne : S.Nonempty := ⟨τ, htau_pos.le, htau_sub⟩
            have hkappa_coe : ((pertRightSlope h lam).toReal : EReal) = pertRightSlope h lam :=
              EReal.coe_toReal htop fun hb ↦
                absurd (hb ▸ (EReal.coe_nonneg.2 htau_pos.le).trans
                  (pertSlope_le_pertRightSlope hh hlsc hconv hlam hmu_lt))
                  (not_le_of_gt (EReal.bot_lt_coe 0))
            have hS_bdd : BddAbove S := by
              refine ⟨(pertRightSlope h lam).toReal, fun w ⟨hw0, hw_sub⟩ ↦ ?_⟩
              have hle : (w : EReal) ≤ pertRightSlope h lam := by
                rw [pertRightSlope_eq_iSup hmu_lt, hmu_toReal]
                exact le_iSup_mem ⟨hw0, hw_sub⟩
              rwa [← hkappa_coe, EReal.coe_le_coe_iff] at hle
            have hS_closed : IsClosed S := isClosed_Ici.inter
              (TauCeti.isClosed_subdifferential (innerₗ ℝ)
                (fun y : ℝ ↦ (continuous_const.inner continuous_id).congr fun z ↦
                  (innerₗ_apply_apply y z).symm) h |x|)
            have hsup_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
            refine ⟨sSup S, hsup_mem.2, ?_⟩
            have hkappa_le : pertRightSlope h lam ≤ ((sSup S : ℝ) : EReal) := by
              rw [pertRightSlope_eq_iSup hmu_lt, hmu_toReal]
              exact iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.2 (le_csSup hS_bdd hw)
            exact EReal.coe_le_coe_iff.1 (hs_kappa.trans hkappa_le)
        rcases eq_or_lt_of_le hsw with rfl | hsw_lt
        · exact hw_sub
        · have hwt_pos : 0 < w - τ := by linarith
          set a : ℝ := (w - s) / (w - τ)
          set b : ℝ := (s - τ) / (w - τ)
          have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hsw) hwt_pos.le
          have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 htau_lt_s.le) hwt_pos.le
          have hab : a + b = 1 := by
            simp only [a, b]
            rw [← add_div, div_eq_iff hwt_pos.ne']
            ring
          have hcomb : a • τ + b • w = s := by
            simp only [smul_eq_mul, a, b]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hwt_pos.ne']
            ring
          rw [← hcomb]
          exact TauCeti.convex_subdifferential (innerₗ ℝ) h |x| htau_sub hw_sub ha hb hab
      have habs_hStar : |x| ∈ TauCeti.subdifferential (innerₗ ℝ) hStar s :=
        (mem_subdifferential_h_iff hh hlsc hconv |x| s).1 hs_sub_h
      have hx_hStar : x ∈ TauCeti.subdifferential (innerₗ ℝ) hStar (Real.sign x * s) :=
        mem_subdifferential_of_mem_subdifferential_abs (even_fenchelConjugate_h heven)
          hx_ne habs_hStar
      have hv_h_dom : hStar (Real.sign x * s) ≠ ⊤ :=
        TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hx_hStar
      have hv_g_dom : gStar (Real.sign x * s) ≠ ⊤ :=
        (mem_dom_fenchelConjugate_regFun_iff hh hconv lam (Real.sign x * s)).2 hv_h_dom
      have hv_gt : τ < |Real.sign x * s| := by
        rwa [abs_sign_mul_of_nonneg hx_ne hs_pos.le]
      rwa [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_g_dom hv_gt]

/-- Subdifferential of $g^{\star\star}$ in the outer region $|x| > \mu$:
$\partial g^{\star\star}(x) = \partial h(x)$. -/
theorem subdifferential_biconjugate_regFun_of_lt_abs {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx_dom : biconjugate (regFun h lam) x ≠ ⊤)
    (hx : pertLimit h lam < ((|x| : ℝ) : EReal)) :
    TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) x =
      TauCeti.subdifferential (innerₗ ℝ) h x := by
  have hx_h_dom : h x ≠ ⊤ := (biconjugate_regFun_ne_top_iff hh hlsc hconv hlam.le x).1 hx_dom
  have hmu_lt : pertLimit h lam < ⊤ := hx.trans (EReal.coe_lt_top |x|)
  have hne : ∃ y : ℝ, 0 ≤ y ∧ h y ≠ 0 := by
    by_contra! hz
    exact hmu_lt.ne (pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam)
  have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  have hmu_pos : 0 < pertLimit h lam := pertLimit_pos hh hlsc hconv hlam
  have hx_pos : 0 < |x| := by
    have hp := hmu_pos.trans hx
    rwa [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hp
  have hx_ne : x ≠ 0 := abs_pos.1 hx_pos
  have hmu_coe := coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu_lt
  set τ : ℝ := pertSlope h lam
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  ext v
  rw [mem_subdifferential_biconjugate_regFun_iff hh hlam.le x v,
    mem_subdifferential_h_iff hh hlsc hconv x v]
  constructor
  · intro hx_g
    have hv_dom : gStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hx_g
    rcases lt_trichotomy |v| τ with hv_lt | hv_eq | hv_gt
    · exact absurd (eq_zero_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_lt
        hh hlsc hconv heven hlam hv_lt hx_g) hx_ne
    · obtain ⟨_, hle_mu⟩ :=
        sign_and_abs_le_of_mem_subdifferential_fenchelConjugate_regFun_of_abs_eq
          hh hlsc hconv heven hlam hne hx_ne hv_eq hx_g
      exact absurd hle_mu (not_le_of_gt hx)
    · rwa [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom hv_gt]
        at hx_g
  · intro hx_h
    have hv_h_dom : hStar v ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hx_h
    have hv_g_dom : gStar v ≠ ⊤ :=
      (mem_dom_fenchelConjugate_regFun_iff hh hconv lam v).2 hv_h_dom
    have htau_lt_v : τ < |v| := by
      by_contra! hv_le
      obtain ⟨hneg_v, hv_pos_le⟩ := abs_le.1 hv_le
      have hx_le_m : x ≤ (pertLimit h lam).toReal :=
        le_pertLimit_toReal_of_mem_subdifferential_fenchelConjugate_h hh hlsc hconv hlam hmu_lt
          hv_pos_le hx_h
      have hneg_x_mem : -x ∈ TauCeti.subdifferential (innerₗ ℝ) hStar (-v) := by
        have hx_h' : x ∈ TauCeti.subdifferential (innerₗ ℝ) hStar (-(-v)) := by rwa [neg_neg]
        exact (mem_subdifferential_neg_iff_of_even (even_fenchelConjugate_h heven) (-v) x).1 hx_h'
      have hneg_x_le_m : -x ≤ (pertLimit h lam).toReal :=
        le_pertLimit_toReal_of_mem_subdifferential_fenchelConjugate_h hh hlsc hconv hlam hmu_lt
          (neg_le.2 hneg_v) hneg_x_mem
      have habs_le : |x| ≤ (pertLimit h lam).toReal := abs_le.2 ⟨by linarith, hx_le_m⟩
      have hle_mu : ((|x| : ℝ) : EReal) ≤ pertLimit h lam := by
        rw [← hmu_coe, EReal.coe_le_coe_iff]
        exact habs_le
      exact absurd hle_mu (not_le_of_gt hx)
    rwa [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_g_dom htau_lt_v]

/-- Complete characterization of $\partial g^{\star\star}(x)$ for
$x \in \mathrm{dom}\,g^{\star\star}$ when $\lambda > 0$. -/
theorem subdifferential_biconjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx_dom : biconjugate (regFun h lam) x ≠ ⊤) :
    TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) x =
      if x = 0 then
        Set.Icc (-pertSlope h lam) (pertSlope h lam)
      else if ((|x| : ℝ) : EReal) < pertLimit h lam then
        {Real.sign x * pertSlope h lam}
      else if ((|x| : ℝ) : EReal) = pertLimit h lam then
        {v : ℝ | ∃ s : ℝ, pertSlope h lam ≤ s ∧ (s : EReal) ≤ pertRightSlope h lam ∧
          v = Real.sign x * s}
      else
        TauCeti.subdifferential (innerₗ ℝ) h x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [↓reduceIte]
    exact subdifferential_biconjugate_regFun_zero hh hlsc hconv heven hlam
  · simp only [hx0, ↓reduceIte]
    rcases lt_trichotomy ((|x| : ℝ) : EReal) (pertLimit h lam) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      exact subdifferential_biconjugate_regFun_of_abs_lt hh hlsc hconv heven hlam
        (abs_pos.2 hx0) hlt
    · simp only [heq, lt_self_iff_false, ↓reduceIte]
      exact subdifferential_biconjugate_regFun_of_abs_eq hh hlsc hconv heven hlam heq
    · simp only [lt_asymm hgt, hgt.ne', ↓reduceIte]
      exact subdifferential_biconjugate_regFun_of_lt_abs hh hlsc hconv heven hlam hx_dom hgt

end SubdifferentialGBiconj

/-! ### Proximal operator of $g^{\star\star}$ -/

section ProximalGBiconj

private lemma sign_inv_mul_of_pos {c x : ℝ} (hc : 0 < c) :
    Real.sign (c⁻¹ * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg (inv_pos.2 hc) hx), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos (inv_pos.2 hc) hx), Real.sign_of_pos hx]

private lemma proximalOp_biconjugate_regFun_eq_sub {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : ℝ) :
    VariationalAnalysis.proximalOp (biconjugate (regFun h lam)) γ x =
      x - (γ : ℝ) * VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ⁻¹ ((γ : ℝ)⁻¹ * x) := by
  have hgStar := inGamma0_fenchelConjugate_regFun hh hlam
  have hbiconj_conj : TauCeti.fenchelConjugate (innerₗ ℝ) (biconjugate (regFun h lam)) =
      TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) := by
    rw [biconjugate_def]
    exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hgStar.convex_epigraph hgStar.lowerSemicontinuous hgStar.ne_bot
  have hdec := VariationalAnalysis.moreau_decomposition_proximalOp
    (isProperPotential_biconjugate_regFun hh hlam)
    (inGamma0_biconjugate_regFun hh hlam).convex_epigraph
    (inGamma0_biconjugate_regFun hh hlam).lowerSemicontinuous hγ x
  rw [hbiconj_conj] at hdec
  simp only [smul_eq_mul] at hdec
  linarith

private lemma proximalOp_h_eq_sub {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : ℝ) :
    VariationalAnalysis.proximalOp h γ x =
      x - (γ : ℝ) * VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) h) γ⁻¹ ((γ : ℝ)⁻¹ * x) := by
  have hdec := VariationalAnalysis.moreau_decomposition_proximalOp
    hh.isProperPotential hconv hlsc hγ x
  simp only [smul_eq_mul] at hdec
  linarith

/-- Proximal operator of $g^{\star\star}$ in the soft-thresholding deadzone $|x| \le \gamma\tau$:
$\mathrm{prox}_{\gamma g^{\star\star}}(x) = 0$. -/
theorem proximalOp_biconjugate_regFun_of_abs_le {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {x : ℝ} (hx : |x| ≤ (γ : ℝ) * pertSlope h lam) :
    VariationalAnalysis.proximalOp (biconjugate (regFun h lam)) γ x = 0 := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hv_le : |(γ : ℝ)⁻¹ * x| ≤ pertSlope h lam := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hγ_pos), inv_mul_le_iff₀ hγ_pos]
    exact hx
  rw [proximalOp_biconjugate_regFun_eq_sub hh hlam.le hγ x,
    proximalOp_fenchelConjugate_regFun_of_abs_le hh hlsc hconv heven hlam (inv_pos.2 hγ) hv_le,
    mul_inv_cancel_left₀ hγ_pos.ne' x, sub_self]

/-- Proximal operator of $g^{\star\star}$ in the shrinkage region
$\gamma\tau < |x| \le \gamma\tau + \mu$:
$\mathrm{prox}_{\gamma g^{\star\star}}(x) = x - \gamma\tau\,\mathrm{sign}(x)$. -/
theorem proximalOp_biconjugate_regFun_of_lt_abs_le {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {x : ℝ} (hx_lt : (γ : ℝ) * pertSlope h lam < |x|)
    (hx_le : ((|x| : ℝ) : EReal) ≤
      (((γ : ℝ) * pertSlope h lam : ℝ) : EReal) + pertLimit h lam) :
    VariationalAnalysis.proximalOp (biconjugate (regFun h lam)) γ x =
      x - (γ : ℝ) * pertSlope h lam * Real.sign x := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hv_lt : pertSlope h lam < |(γ : ℝ)⁻¹ * x| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hγ_pos), lt_inv_mul_iff₀ hγ_pos]
    exact hx_lt
  have hv_le : ((|(γ : ℝ)⁻¹ * x| : ℝ) : EReal) ≤
      (pertSlope h lam : EReal) + ((γ⁻¹ : ℝ≥0) : EReal) * pertLimit h lam := by
    rcases eq_or_ne (pertLimit h lam) ⊤ with htop | htop
    · have hγ_inv_pos : (0 : ℝ) < (γ⁻¹ : ℝ≥0) := NNReal.coe_pos.2 (inv_pos.2 hγ)
      rw [htop, coe_nnreal_ereal, EReal.coe_mul_top_of_pos hγ_inv_pos, EReal.coe_add_top]
      exact le_top
    · have hmu_lt : pertLimit h lam < ⊤ := lt_top_iff_ne_top.2 htop
      have hmu_coe := coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu_lt
      rw [← hmu_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_le
      rw [coe_nnreal_ereal, NNReal.coe_inv, ← hmu_coe, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff, abs_mul, abs_of_pos (inv_pos.2 hγ_pos), inv_mul_le_iff₀ hγ_pos]
      have hmul : (γ : ℝ) * (pertSlope h lam + (γ : ℝ)⁻¹ * (pertLimit h lam).toReal) =
          (γ : ℝ) * pertSlope h lam + (pertLimit h lam).toReal := by
        field_simp [hγ_pos.ne']
      linarith
  rw [proximalOp_biconjugate_regFun_eq_sub hh hlam.le hγ x,
    proximalOp_fenchelConjugate_regFun_of_lt_abs_le hh hlsc hconv heven hlam (inv_pos.2 hγ)
      hv_lt hv_le,
    sign_inv_mul_of_pos hγ_pos, mul_assoc]

/-- Proximal operator of $g^{\star\star}$ in the outer region $|x| > \gamma\tau + \mu$:
$\mathrm{prox}_{\gamma g^{\star\star}}(x) = \mathrm{prox}_{\gamma h}(x)$. -/
theorem proximalOp_biconjugate_regFun_of_lt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {x : ℝ}
    (hx : (((γ : ℝ) * pertSlope h lam : ℝ) : EReal) + pertLimit h lam < ((|x| : ℝ) : EReal)) :
    VariationalAnalysis.proximalOp (biconjugate (regFun h lam)) γ x =
      VariationalAnalysis.proximalOp h γ x := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hmu_lt : pertLimit h lam < ⊤ := by
    by_contra! htop
    have htop' := top_le_iff.1 htop
    rw [htop', EReal.coe_add_top] at hx
    exact not_top_lt hx
  have hmu_coe := coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu_lt
  have hv_lt : (pertSlope h lam : EReal) + ((γ⁻¹ : ℝ≥0) : EReal) * pertLimit h lam <
      ((|(γ : ℝ)⁻¹ * x| : ℝ) : EReal) := by
    rw [← hmu_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx
    rw [coe_nnreal_ereal, NNReal.coe_inv, ← hmu_coe, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_lt_coe_iff, abs_mul, abs_of_pos (inv_pos.2 hγ_pos), lt_inv_mul_iff₀ hγ_pos]
    have hmul : (γ : ℝ) * (pertSlope h lam + (γ : ℝ)⁻¹ * (pertLimit h lam).toReal) =
        (γ : ℝ) * pertSlope h lam + (pertLimit h lam).toReal := by
      field_simp [hγ_pos.ne']
    linarith
  rw [proximalOp_biconjugate_regFun_eq_sub hh hlam.le hγ x,
    proximalOp_h_eq_sub hh hlsc hconv hγ x,
    proximalOp_fenchelConjugate_regFun_of_lt hh hlsc hconv heven hlam (inv_pos.2 hγ) hv_lt]

/-- Closed-form expression for the proximal operator $\mathrm{prox}_{\gamma g^{\star\star}}(x)$
for $\gamma > 0$. -/
theorem proximalOp_biconjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : ℝ) :
    VariationalAnalysis.proximalOp (biconjugate (regFun h lam)) γ x =
      if |x| ≤ (γ : ℝ) * pertSlope h lam then 0
      else if ((|x| : ℝ) : EReal) ≤
          (((γ : ℝ) * pertSlope h lam : ℝ) : EReal) + pertLimit h lam then
        x - (γ : ℝ) * pertSlope h lam * Real.sign x
      else
        VariationalAnalysis.proximalOp h γ x := by
  rcases le_or_gt |x| ((γ : ℝ) * pertSlope h lam) with hle1 | hgt1
  · simp only [hle1, ↓reduceIte]
    exact proximalOp_biconjugate_regFun_of_abs_le hh hlsc hconv heven hlam hγ hle1
  · simp only [not_le_of_gt hgt1, ↓reduceIte]
    rcases le_or_gt ((|x| : ℝ) : EReal)
        ((((γ : ℝ) * pertSlope h lam : ℝ) : EReal) + pertLimit h lam) with hle2 | hgt2
    · simp only [hle2, ↓reduceIte]
      exact proximalOp_biconjugate_regFun_of_lt_abs_le hh hlsc hconv heven hlam hγ hgt1 hle2
    · simp only [not_le_of_gt hgt2, ↓reduceIte]
      exact proximalOp_biconjugate_regFun_of_lt hh hlsc hconv heven hlam hγ hgt2

/-- Real step-size convenience form of `proximalOp_biconjugate_regFun` for `(γ : ℝ)` with
`0 < γ`. -/
theorem proximalOp_biconjugate_regFun_pos {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    VariationalAnalysis.proximalOp (biconjugate (regFun h lam)) ⟨γ, hγ.le⟩ x =
      if |x| ≤ γ * pertSlope h lam then 0
      else if ((|x| : ℝ) : EReal) ≤
          ((γ * pertSlope h lam : ℝ) : EReal) + pertLimit h lam then
        x - γ * pertSlope h lam * Real.sign x
      else
        VariationalAnalysis.proximalOp h ⟨γ, hγ.le⟩ x :=
  proximalOp_biconjugate_regFun hh hlsc hconv heven hlam (show (0 : ℝ≥0) < ⟨γ, hγ.le⟩ from hγ) x

end ProximalGBiconj

end Papers.arxiv_2506_03974
