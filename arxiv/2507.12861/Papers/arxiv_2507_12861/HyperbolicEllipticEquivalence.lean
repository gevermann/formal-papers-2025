module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12861.HyperbolicEllipticHelices
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complementary-Angle Equivalence Between Hyperbolic and Elliptic Helices

Formalization of the Subsection 3.2 `Corollary` (`helix-space-for-arxiv.tex`, line 357) of Rafael
López, *"A note on helices in the Euclidean space and in the hyperbolic space"*
(`arXiv:2507.12861v1`), establishing the complementary-angle coincidence between general helices for
the dilation Killing field `V = x ∂_x + y ∂_y + z ∂_z` and the elliptic rotation Killing field
`W = -y ∂_x + x ∂_y` away from the `z`-axis, together with full-angle existence, orientation-sign
refutations, `z`-axis sharpness witnesses, non-degenerate witnesses, and the `\eqref{h00}` torsion
sign counterexample.

## Main declarations

* `Papers.arxiv_2507_12861.isHypGeneralHelixOn_hypRotHelix_W`,
  `Papers.arxiv_2507_12861.theorem_t32_exists_all_angles`, and
  `Papers.arxiv_2507_12861.corollary_hyp_V_iff_W`: complementary-angle equivalence
  (`Corollary`, line 357) between `V`-helices and `W`-helices.
* `Papers.arxiv_2507_12861.corollary_hyp_V_to_W_exists_sign`,
  `Papers.arxiv_2507_12861.corollary_hyp_V_or_pi_sub_iff_W_exists_sign`,
  `Papers.arxiv_2507_12861.corollary_hyp_V_iff_W_exists_sign_of_signV`, and
  `Papers.arxiv_2507_12861.not_corollary_hyp_V_iff_W_exists_sign`: orientation-unrestricted
  variants and refutation of the unsigned bi-implication.
* `Papers.arxiv_2507_12861.ellipticRotHelix_axis_decomp`,
  `Papers.arxiv_2507_12861.zAxis_hypGeneralHelixOn_W_not_V`,
  `Papers.arxiv_2507_12861.exists_nondegenerate_t32_helix`, and
  `Papers.arxiv_2507_12861.erratum_t32_eq_h00_torsion_sign`: Frenet axis decomposition,
  sharpness and non-degeneracy witnesses, and counterexample to the negative sign in `\eqref{h00}`.

## Source correspondence

* Subsection 3.2 (`Corollary` on line 357, `\eqref{w0}`, and `\eqref{h00}`) of
  `helix-space-for-arxiv.tex` (`arXiv:2507.12861v1`).
-/

public section

open Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_12861

private lemma deriv_eq_of_eqOn_Ioo'' {γ γ₀ : ℝ → H3} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (heq : ∀ t ∈ Ioo a b, γ t = γ₀ t) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s = deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
    congrArg TauCeti.UpperHalfSpace.coe (heq t ht))

private lemma isHypGeneralHelixOn_congr_Ioo'' {γ γ₀ : ℝ → H3} {X : H3 → ModelH3} {a b θ : ℝ}
    (h : IsHypGeneralHelixOn γ₀ X (Ioo a b) θ) (heq : ∀ s ∈ Ioo a b, γ s = γ₀ s) :
    IsHypGeneralHelixOn γ X (Ioo a b) θ := by
  rw [isHypGeneralHelixOn_iff] at h ⊢
  rcases h with ⟨hcd, hspd, ⟨c, hc0, hc⟩, hang⟩
  exact ⟨hcd.congr fun s hs ↦ by simp only [Function.comp_apply, heq s hs],
    fun s hs ↦ by rw [heq s hs, deriv_eq_of_eqOn_Ioo'' hs heq]; exact hspd s hs,
    ⟨c, hc0, fun s hs ↦ by rw [heq s hs]; exact hc s hs⟩,
    fun s hs ↦ by rw [heq s hs, deriv_eq_of_eqOn_Ioo'' hs heq]; exact hang s hs⟩

private lemma hasDerivAt_mkModel'' {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ s : ℝ}
    (h₀ : HasDerivAt f₀ a₀ s) (h₁ : HasDerivAt f₁ a₁ s) (h₂ : HasDerivAt f₂ a₂ s) :
    HasDerivAt (fun t ↦ mkModel (f₀ t) (f₁ t) (f₂ t)) (mkModel a₀ a₁ a₂) s := by
  refine (((h₀.smul_const e1Model).add (h₁.smul_const e2Model)).add
    (h₂.smul_const e3Model)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    |>.congr_deriv ?_ <;> exact ext_model (by simp) (by simp) (by simp)

private lemma deriv_hypRotHelixGeneral' (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    deriv (TauCeti.UpperHalfSpace.coe ∘
      (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      let α := Real.cos θ / Real.sqrt (1 + c ^ 2)
      let β := σ * (Real.sin θ / c)
      mkModel
        (α * (c * (m * Real.exp (α * s)) * Real.cos (φ₀ + s * β)) -
          β * (c * (m * Real.exp (α * s)) * Real.sin (φ₀ + s * β)))
        (α * (c * (m * Real.exp (α * s)) * Real.sin (φ₀ + s * β)) +
          β * (c * (m * Real.exp (α * s)) * Real.cos (φ₀ + s * β)))
        (α * (m * Real.exp (α * s))) := by
  dsimp only
  set α := Real.cos θ / Real.sqrt (1 + c ^ 2)
  set β := σ * (Real.sin θ / c)
  have hz : HasDerivAt (fun t ↦ m * Real.exp (α * t)) (α * (m * Real.exp (α * s))) s :=
    (((Real.hasDerivAt_exp (α * s)).comp s ((hasDerivAt_id s).const_mul α)).const_mul
      m).congr_deriv (by ring)
  have harg : HasDerivAt (fun t : ℝ ↦ φ₀ + t * β) β s := by
    simpa using ((hasDerivAt_id s).mul_const β).const_add φ₀
  have hc_d : HasDerivAt (fun t ↦ Real.cos (φ₀ + t * β))
      (-Real.sin (φ₀ + s * β) * β) s :=
    ((Real.hasDerivAt_cos _).comp s harg).congr_deriv (by ring)
  have hs_d : HasDerivAt (fun t ↦ Real.sin (φ₀ + t * β))
      (Real.cos (φ₀ + s * β) * β) s :=
    ((Real.hasDerivAt_sin _).comp s harg).congr_deriv (by ring)
  have hcoe : TauCeti.UpperHalfSpace.coe ∘
      (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) =
      fun t ↦ mkModel
        (c * (m * Real.exp (α * t)) * Real.cos (φ₀ + t * β))
        (c * (m * Real.exp (α * t)) * Real.sin (φ₀ + t * β))
        (m * Real.exp (α * t)) := funext fun t ↦ by
    rw [Function.comp_apply, ← mkModel_coord]
    apply ext_model
    · rw [fst_mkModel_zero, fst_mkModel_zero, coordX_hypRotHelixGeneral]
      dsimp only [α, β]
      rw [show φ₀ + σ * (t * Real.sin θ / c) = φ₀ + t * (σ * (Real.sin θ / c)) by ring]
    · rw [fst_mkModel_one, fst_mkModel_one, coordY_hypRotHelixGeneral]
      dsimp only [α, β]
      rw [show φ₀ + σ * (t * Real.sin θ / c) = φ₀ + t * (σ * (Real.sin θ / c)) by ring]
    · rw [snd_mkModel, snd_mkModel, coordZ_hypRotHelixGeneral]
  rw [hcoe]
  exact (hasDerivAt_mkModel'' ((hz.const_mul c).mul hc_d) ((hz.const_mul c).mul hs_d)
    hz).congr_deriv (ext_model (by simp; ring) (by simp; ring) (by simp)) |>.deriv

private lemma hypInner_hypFieldWModel_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m)
    (hc : 0 < c) :
    hypInner (hypRotHelixGeneral m c θ φ₀ σ s hm hc)
      (hypFieldWModel (hypRotHelixGeneral m c θ φ₀ σ s hm hc))
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s) =
      σ * c * Real.sin θ := by
  rw [deriv_hypRotHelixGeneral', hypInner_def, hypFieldWModel_def, inner_mkModel,
    coordX_hypRotHelixGeneral, coordY_hypRotHelixGeneral, coordZ_hypRotHelixGeneral]
  set α := Real.cos θ / Real.sqrt (1 + c ^ 2)
  set β := σ * (Real.sin θ / c)
  set z := m * Real.exp (α * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  have hang : φ₀ + σ * (s * Real.sin θ / c) = φ₀ + s * β := by dsimp [β]; ring
  rw [hang]; dsimp only [β]
  field_simp [hz, hc.ne']
  linear_combination c * z * σ * Real.sin θ *
    Real.cos_sq_add_sin_sq ((c * φ₀ + s * σ * Real.sin θ) / c)

private lemma hypInner_hypFieldVModel_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m)
    (hc : 0 < c) :
    hypInner (hypRotHelixGeneral m c θ φ₀ σ s hm hc)
      (hypFieldVModel (hypRotHelixGeneral m c θ φ₀ σ s hm hc))
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s) =
      Real.sqrt (1 + c ^ 2) * Real.cos θ := by
  rw [deriv_hypRotHelixGeneral', hypInner_def, hypFieldVModel_def, ← mkModel_coord,
    inner_mkModel, coordX_hypRotHelixGeneral, coordY_hypRotHelixGeneral,
    coordZ_hypRotHelixGeneral]
  set α := Real.cos θ / Real.sqrt (1 + c ^ 2)
  set β := σ * (Real.sin θ / c)
  set z := m * Real.exp (α * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hs1c : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hang : φ₀ + σ * (s * Real.sin θ / c) = φ₀ + s * β := by dsimp [β]; ring
  rw [hang]; dsimp only [α, β]
  field_simp [hz, hc.ne', hs1c]
  rw [h1c]
  linear_combination c ^ 2 * Real.cos θ *
    Real.cos_sq_add_sin_sq ((c * φ₀ + s * σ * Real.sin θ) / c)

private lemma sin_pi_div_two_add' (θ : ℝ) : Real.sin (Real.pi / 2 + θ) = Real.cos θ := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

private lemma cos_pi_div_two_add' (θ : ℝ) : Real.cos (Real.pi / 2 + θ) = -Real.sin θ := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma hypRotHelixGeneral_eq_ellipticRotHelixGeneral_neg (m c θ φ₀ : ℝ) (hm : 0 < m)
    (hc : 0 < c) (s : ℝ) :
    hypRotHelixGeneral m c θ φ₀ (-1) s hm hc =
      ellipticRotHelixGeneral m c (Real.pi / 2 + θ) φ₀ 1 s hm hc := by
  apply ext_h3 <;>
    simp only [coordX_hypRotHelixGeneral, coordY_hypRotHelixGeneral, coordZ_hypRotHelixGeneral,
      coordX_ellipticRotHelixGeneral, coordY_ellipticRotHelixGeneral,
      coordZ_ellipticRotHelixGeneral, sin_pi_div_two_add', cos_pi_div_two_add'] <;>
    ring_nf

private lemma ellipticRotHelixGeneral_add_neg_eq_hypRotHelixGeneral (m c θ φ₀ : ℝ) (hm : 0 < m)
    (hc : 0 < c) (s : ℝ) :
    ellipticRotHelixGeneral m c (Real.pi / 2 + θ) φ₀ (-1) s hm hc =
      hypRotHelixGeneral m c (Real.pi - θ) φ₀ (-1) s hm hc := by
  apply ext_h3
  · simp only [coordX_ellipticRotHelixGeneral, coordX_hypRotHelixGeneral,
      sin_pi_div_two_add', cos_pi_div_two_add', Real.cos_pi_sub, Real.sin_pi_sub]; ring_nf
  · simp only [coordY_ellipticRotHelixGeneral, coordY_hypRotHelixGeneral,
      sin_pi_div_two_add', cos_pi_div_two_add', Real.cos_pi_sub, Real.sin_pi_sub]; ring_nf
  · simp only [coordZ_ellipticRotHelixGeneral, coordZ_hypRotHelixGeneral,
      sin_pi_div_two_add', Real.cos_pi_sub]; ring_nf

/-- Every `hypRotHelix m c θ` is also a general helix with axis `W = -y ∂_x + x ∂_y` and
complementary angle `π / 2 - θ` (`Corollary`, line 357). -/
theorem isHypGeneralHelixOn_hypRotHelix_W (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) :
    IsHypGeneralHelixOn (fun s ↦ hypRotHelix m c θ s hm hc) hypFieldWModel Set.univ
      (Real.pi / 2 - θ) := by
  have heq : (fun s ↦ ellipticRotHelix m c (Real.pi / 2 - θ) s hm hc) =
      (fun s ↦ hypRotHelix m c θ s hm hc) :=
    funext fun s ↦ by rw [ellipticRotHelix_eq_hypRotHelix, sub_sub_cancel]
  rw [← heq]
  exact isHypGeneralHelixOn_ellipticRotHelix m c (Real.pi / 2 - θ) hm hc

/-- For every angle `θ : ℝ`, there exists a general helix in `H3` with axis
`W = -y ∂_x + x ∂_y` and angle `θ` (`Section 3`, line 213). -/
theorem theorem_t32_exists_all_angles (θ : ℝ) :
    ∃ γ : ℝ → H3, IsHypGeneralHelixOn γ hypFieldWModel Set.univ θ :=
  ⟨fun s ↦ ellipticRotHelix 1 1 θ s zero_lt_one zero_lt_one,
    isHypGeneralHelixOn_ellipticRotHelix 1 1 θ zero_lt_one zero_lt_one⟩

/-- **Corollary (Section 3.2, line 357)**: for a curve `γ` on `(a, b)` (`a < b`) away from
the `z`-axis with compatible orientation signs at `s₀ = (a + b) / 2`, `γ` is a general helix
for `V = x ∂_x + y ∂_y + z ∂_z` with angle `θ` if and only if `γ` is a general helix for
`W = -y ∂_x + x ∂_y` with complementary angle `π / 2 - θ`. -/
theorem corollary_hyp_V_iff_W {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hoff : ∀ s ∈ Ioo a b, coordX (γ s) ≠ 0 ∨ coordY (γ s) ≠ 0)
    (hsignW : 0 ≤ hypInner (γ ((a + b) / 2)) (hypFieldWModel (γ ((a + b) / 2)))
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) ((a + b) / 2)) * Real.sin θ)
    (hsignV : 0 ≤ hypInner (γ ((a + b) / 2)) (hypFieldVModel (γ ((a + b) / 2)))
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) ((a + b) / 2)) * Real.cos θ) :
    IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ ↔
      IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 - θ) := by
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  refine ⟨fun hV ↦ ?_, fun hW ↦ ?_⟩
  · rcases theorem_t31_classification hab hV with ⟨hxy0, _⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
    · rcases hoff s₀ hs₀ with hx | hy <;>
        [exact absurd (hxy0 s₀ hs₀).1 hx; exact absurd (hxy0 s₀ hs₀).2 hy]
    · have hγ1 : ∀ s ∈ Ioo a b, γ s = hypRotHelixGeneral m c θ φ₀ 1 s hm hc := by
        by_cases hsin0 : Real.sin θ = 0
        · intro s hs; rw [heq s hs]; apply ext_h3 <;> simp [hsin0]
        · have hσ1 : σ = 1 := by
            have hW_inner : hypInner (γ s₀) (hypFieldWModel (γ s₀))
                (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s₀) = σ * c * Real.sin θ := by
              rw [heq s₀ hs₀, deriv_eq_of_eqOn_Ioo'' hs₀ heq]
              exact hypInner_hypFieldWModel_hypRotHelixGeneral m c θ φ₀ σ s₀ hm hc
            have hnonneg : 0 ≤ σ * (c * Real.sin θ ^ 2) := by
              have h' : 0 ≤ (σ * c * Real.sin θ) * Real.sin θ := by rwa [← hW_inner]
              linarith
            have hpos : 0 < c * Real.sin θ ^ 2 := mul_pos hc (sq_pos_of_ne_zero hsin0)
            rcases hσ with rfl | rfl <;> [linarith; rfl]
          subst hσ1; exact heq
      exact isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_ellipticRotHelixGeneral (σ := 1)
        m c (Real.pi / 2 - θ) φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦ by
        rw [hγ1 s hs, ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := 1) m c
          (Real.pi / 2 - θ) φ₀ (by simp) hm hc s, one_mul, sub_sub_cancel]
  · rcases theorem_t32_classification hab hW with hxy0 | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
    · rcases hoff s₀ hs₀ with hx | hy <;>
        [exact absurd (hxy0 s₀ hs₀).1 hx; exact absurd (hxy0 s₀ hs₀).2 hy]
    · have hγ1 : ∀ s ∈ Ioo a b,
          γ s = ellipticRotHelixGeneral m c (Real.pi / 2 - θ) φ₀ 1 s hm hc := by
        by_cases hcos0 : Real.cos θ = 0
        · intro s hs; rw [heq s hs]; apply ext_h3 <;> simp [Real.sin_pi_div_two_sub, hcos0]
        · have hσ1 : σ = 1 := by
            have hheq' : (fun t ↦ ellipticRotHelixGeneral m c (Real.pi / 2 - θ) φ₀ σ t hm hc) =
                (fun t ↦ hypRotHelixGeneral m c
                  (Real.pi / 2 - σ * (Real.pi / 2 - θ)) φ₀ 1 t hm hc) :=
              funext
                (ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c (Real.pi / 2 - θ) φ₀ hσ hm hc)
            have hcos' : Real.cos (Real.pi / 2 - σ * (Real.pi / 2 - θ)) = σ * Real.cos θ := by
              rw [Real.cos_pi_div_two_sub]
              rcases hσ with rfl | rfl
              · simp only [neg_one_mul]; rw [Real.sin_neg, Real.sin_pi_div_two_sub]
              · simp [Real.sin_pi_div_two_sub]
            have hV_inner : hypInner (γ s₀) (hypFieldVModel (γ s₀))
                (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s₀) =
                σ * Real.sqrt (1 + c ^ 2) * Real.cos θ := by
              rw [heq s₀ hs₀, deriv_eq_of_eqOn_Ioo'' hs₀ heq, hheq',
                ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c (Real.pi / 2 - θ) φ₀ hσ hm hc s₀,
                hypInner_hypFieldVModel_hypRotHelixGeneral, hcos']
              ring
            have hnonneg : 0 ≤ σ * (Real.sqrt (1 + c ^ 2) * Real.cos θ ^ 2) := by
              have h' : 0 ≤ (σ * Real.sqrt (1 + c ^ 2) * Real.cos θ) * Real.cos θ := by
                rwa [← hV_inner]
              linarith
            have hpos : 0 < Real.sqrt (1 + c ^ 2) * Real.cos θ ^ 2 :=
              mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_ne_zero hcos0)
            rcases hσ with rfl | rfl <;> [linarith; rfl]
          subst hσ1; exact heq
      exact isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_hypRotHelixGeneral (σ := 1) m c θ
        φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦ by
        rw [hγ1 s hs, ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := 1) m c
          (Real.pi / 2 - θ) φ₀ (by simp) hm hc s, one_mul, sub_sub_cancel]

/-- **Corollary (Section 3.2, line 357, forward orientation-unrestricted form)**: for any curve `γ`
on `(a, b)` (`a < b`) away from the `z`-axis, if `γ` is a general helix for
`V = x ∂_x + y ∂_y + z ∂_z` with angle `θ`, then `γ` is a general helix for
`W = -y ∂_x + x ∂_y` with complementary angle `π / 2 - θ` or `π / 2 + θ`. -/
theorem corollary_hyp_V_to_W_exists_sign {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hoff : ∀ s ∈ Ioo a b, coordX (γ s) ≠ 0 ∨ coordY (γ s) ≠ 0) :
    IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ →
      IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 - θ) ∨
        IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 + θ) := by
  intro hV
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  rcases theorem_t31_classification hab hV with ⟨hxy0, _⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
  · rcases hoff s₀ hs₀ with hx | hy <;>
      [exact absurd (hxy0 s₀ hs₀).1 hx; exact absurd (hxy0 s₀ hs₀).2 hy]
  · rcases hσ with rfl | rfl
    · exact Or.inr (isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_ellipticRotHelixGeneral
        (σ := 1) m c (Real.pi / 2 + θ) φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦
        (heq s hs).trans (hypRotHelixGeneral_eq_ellipticRotHelixGeneral_neg m c θ φ₀ hm hc s))
    · exact Or.inl (isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_ellipticRotHelixGeneral
        (σ := 1) m c (Real.pi / 2 - θ) φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦ by
        rw [heq s hs, ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := 1) m c
          (Real.pi / 2 - θ) φ₀ (by simp) hm hc s, one_mul, sub_sub_cancel])

/-- **Corollary (Section 3.2, line 357, fully orientation-unrestricted equivalence)**: for any
curve `γ` on `(a, b)` (`a < b`) away from the `z`-axis, `γ` is a general helix for
`V = x ∂_x + y ∂_y + z ∂_z` with angle `θ` or `π - θ` if and only if `γ` is a general helix for
`W = -y ∂_x + x ∂_y` with complementary angle `π / 2 - θ` or `π / 2 + θ`. -/
theorem corollary_hyp_V_or_pi_sub_iff_W_exists_sign {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hoff : ∀ s ∈ Ioo a b, coordX (γ s) ≠ 0 ∨ coordY (γ s) ≠ 0) :
    IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ ∨
        IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) (Real.pi - θ) ↔
      IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 - θ) ∨
        IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 + θ) := by
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  constructor
  · rintro (hV | hV_pi)
    · exact corollary_hyp_V_to_W_exists_sign hab hoff hV
    · rcases theorem_t31_classification hab hV_pi with
        ⟨hxy0, _⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
      · rcases hoff s₀ hs₀ with hx | hy <;>
          [exact absurd (hxy0 s₀ hs₀).1 hx; exact absurd (hxy0 s₀ hs₀).2 hy]
      · rcases hσ with rfl | rfl
        · exact Or.inr (isHypGeneralHelixOn_congr_Ioo''
            (isHypGeneralHelixOn_ellipticRotHelixGeneral (σ := -1) m c (Real.pi / 2 + θ) φ₀
              (by simp) hm hc (Ioo a b)) fun s hs ↦
            (heq s hs).trans
              (ellipticRotHelixGeneral_add_neg_eq_hypRotHelixGeneral m c θ φ₀ hm hc s).symm)
        · exact Or.inl (isHypGeneralHelixOn_congr_Ioo''
            (isHypGeneralHelixOn_ellipticRotHelixGeneral (σ := -1) m c (Real.pi / 2 - θ) φ₀
              (by simp) hm hc (Ioo a b)) fun s hs ↦ by
            rw [heq s hs, ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := -1) m c
              (Real.pi / 2 - θ) φ₀ (by simp) hm hc s]; congr 1; ring)
  · rintro (hW_sub | hW_add)
    · rcases theorem_t32_classification hab hW_sub with
        hxy0 | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
      · rcases hoff s₀ hs₀ with hx | hy <;>
          [exact absurd (hxy0 s₀ hs₀).1 hx; exact absurd (hxy0 s₀ hs₀).2 hy]
      · rcases hσ with rfl | rfl
        · exact Or.inr (isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_hypRotHelixGeneral
            (σ := 1) m c (Real.pi - θ) φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦ by
            rw [heq s hs, ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := -1) m c
              (Real.pi / 2 - θ) φ₀ (by simp) hm hc s]; congr 1; ring)
        · exact Or.inl (isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_hypRotHelixGeneral
            (σ := 1) m c θ φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦ by
            rw [heq s hs, ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := 1) m c
              (Real.pi / 2 - θ) φ₀ (by simp) hm hc s, one_mul, sub_sub_cancel])
    · rcases theorem_t32_classification hab hW_add with
        hxy0 | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
      · rcases hoff s₀ hs₀ with hx | hy <;>
          [exact absurd (hxy0 s₀ hs₀).1 hx; exact absurd (hxy0 s₀ hs₀).2 hy]
      · rcases hσ with rfl | rfl
        · exact Or.inr (isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_hypRotHelixGeneral
            (σ := -1) m c (Real.pi - θ) φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦
            (heq s hs).trans
              (ellipticRotHelixGeneral_add_neg_eq_hypRotHelixGeneral m c θ φ₀ hm hc s))
        · exact Or.inl (isHypGeneralHelixOn_congr_Ioo'' (isHypGeneralHelixOn_hypRotHelixGeneral
            (σ := -1) m c θ φ₀ (by simp) hm hc (Ioo a b)) fun s hs ↦
            (heq s hs).trans
              (hypRotHelixGeneral_eq_ellipticRotHelixGeneral_neg m c θ φ₀ hm hc s).symm)

/-- **Corollary (Section 3.2, line 357, `V`-oriented form)**: for any curve `γ` on
`(a, b)` (`a < b`) away from the `z`-axis with compatible `V`-orientation at
`s₀ = (a + b) / 2`, `γ` is a general helix for `V = x ∂_x + y ∂_y + z ∂_z` with angle `θ` if
and only if `γ` is a general helix for `W = -y ∂_x + x ∂_y` with complementary angle
`π / 2 - θ` or `π / 2 + θ`. -/
theorem corollary_hyp_V_iff_W_exists_sign_of_signV {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hoff : ∀ s ∈ Ioo a b, coordX (γ s) ≠ 0 ∨ coordY (γ s) ≠ 0)
    (hsignV : 0 ≤ hypInner (γ ((a + b) / 2)) (hypFieldVModel (γ ((a + b) / 2)))
      (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) ((a + b) / 2)) * Real.cos θ) :
    IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ ↔
      IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 - θ) ∨
        IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 + θ) := by
  refine ⟨corollary_hyp_V_to_W_exists_sign hab hoff, fun hW ↦ ?_⟩
  rcases (corollary_hyp_V_or_pi_sub_iff_W_exists_sign hab hoff).mpr hW with hV | hV_pi
  · exact hV
  · let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hV_pi' := (isHypGeneralHelixOn_iff _ _ _ _).mp hV_pi
    have hang₀ := hV_pi'.2.2.2 s₀ hs₀
    rw [Real.cos_pi_sub] at hang₀
    have hnonpos : hypInner (γ s₀) (hypFieldVModel (γ s₀))
        (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s₀) * Real.cos θ ≤ 0 := by
      rw [hang₀]; nlinarith [hypNorm_nonneg (γ s₀) (hypFieldVModel (γ s₀)), sq_nonneg (Real.cos θ)]
    have hzero : hypNorm (γ s₀) (hypFieldVModel (γ s₀)) * Real.cos θ ^ 2 = 0 := by
      have heq0 := le_antisymm hnonpos hsignV
      rw [hang₀] at heq0; linarith
    have hV_ne : hypNorm (γ s₀) (hypFieldVModel (γ s₀)) ≠ 0 := by
      intro h0
      have h1 : hypNorm (γ s₀) (hypFieldVModel (γ s₀)) ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
      rw [← hypInner_self, hypInner_hypFieldVModel_self] at h1
      have hz : 0 < coordZ (γ s₀) := coordZ_pos (γ s₀)
      have hpos : 0 < (coordX (γ s₀) ^ 2 + coordY (γ s₀) ^ 2 + coordZ (γ s₀) ^ 2) /
          coordZ (γ s₀) ^ 2 := by positivity
      linarith
    have hcos0 : Real.cos θ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hV_ne)
    refine (isHypGeneralHelixOn_iff _ _ _ _).mpr ⟨hV_pi'.1, hV_pi'.2.1, hV_pi'.2.2.1, fun s hs ↦ ?_⟩
    have hs_eq := hV_pi'.2.2.2 s hs
    rw [Real.cos_pi_sub, hcos0, neg_zero] at hs_eq
    rw [hcos0]; exact hs_eq

/-- Formal refutation of the literal `↔` in `corollary_hyp_V_iff_W_exists_sign`: at `θ = 0` on
`(0, 1)`, `γ(s) = ellipticRotHelixGeneral 1 1 (π / 2) 0 (-1) s` lies off the `z`-axis and is a
general helix for `W` at angle `π / 2 - 0 = π / 2`, yet satisfies `⟨V, γ'⟩_H = -|V|_H` and hence
is not a general helix for `V` at angle `0`. -/
theorem not_corollary_hyp_V_iff_W_exists_sign :
    ∃ (γ : ℝ → H3) (a b θ : ℝ),
      a < b ∧
      ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b) ∧
      (∀ s ∈ Ioo a b, coordX (γ s) ≠ 0 ∨ coordY (γ s) ≠ 0) ∧
      ¬ (IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ ↔
          IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 - θ) ∨
            IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) (Real.pi / 2 + θ)) := by
  let γ : ℝ → H3 :=
    fun s ↦ ellipticRotHelixGeneral 1 1 (Real.pi / 2) 0 (-1) s zero_lt_one zero_lt_one
  have heq : γ = fun s ↦ hypRotHelixGeneral 1 1 Real.pi 0 1 s zero_lt_one zero_lt_one :=
    funext fun s ↦ by
      dsimp only [γ]
      rw [ellipticRotHelixGeneral_eq_hypRotHelixGeneral (σ := -1) 1 1 (Real.pi / 2) 0
        (by simp) zero_lt_one zero_lt_one s]
      congr 1; ring
  have hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo (0 : ℝ) 1) :=
    contDiffOn_ellipticRotHelixGeneral 1 1 (Real.pi / 2) 0 (by simp) zero_lt_one zero_lt_one
      (Ioo 0 1)
  have hoff : ∀ s ∈ Ioo (0 : ℝ) 1, coordX (γ s) ≠ 0 ∨ coordY (γ s) ≠ 0 := fun s _ ↦ by
    left
    simp only [γ, coordX_ellipticRotHelixGeneral, Real.cos_pi_div_two, zero_div, mul_zero,
      add_zero, Real.cos_zero, mul_one]
    exact (mul_pos zero_lt_one (mul_pos zero_lt_one (Real.exp_pos _))).ne'
  refine ⟨γ, 0, 1, 0, zero_lt_one, hcd, hoff, fun hiff ↦ ?_⟩
  have hW : IsHypGeneralHelixOn γ hypFieldWModel (Ioo (0 : ℝ) 1) (Real.pi / 2 - 0) ∨
      IsHypGeneralHelixOn γ hypFieldWModel (Ioo (0 : ℝ) 1) (Real.pi / 2 + 0) := by
    left; rw [sub_zero]
    exact isHypGeneralHelixOn_ellipticRotHelixGeneral 1 1 (Real.pi / 2) 0
      (by simp) zero_lt_one zero_lt_one (Ioo 0 1)
  have hs₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hang0 := ((isHypGeneralHelixOn_iff _ _ _ _).mp (hiff.mpr hW)).2.2.2 (1 / 2) hs₀
  have hV_pi := isHypGeneralHelixOn_hypRotHelixGeneral (σ := 1) 1 1 Real.pi 0 (by simp)
    zero_lt_one zero_lt_one (Ioo 0 1)
  have hang_pi := ((isHypGeneralHelixOn_iff _ _ _ _).mp hV_pi).2.2.2 (1 / 2) hs₀
  have hderiv : deriv (TauCeti.UpperHalfSpace.coe ∘
      (fun s ↦ hypRotHelixGeneral 1 1 Real.pi 0 1 s zero_lt_one zero_lt_one)) (1 / 2) =
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ) (1 / 2) := by rw [heq]
  have hpt : hypRotHelixGeneral 1 1 Real.pi 0 1 (1 / 2) zero_lt_one zero_lt_one = γ (1 / 2) :=
    (congrFun heq (1 / 2)).symm
  rw [hderiv, hpt] at hang_pi
  rw [Real.cos_zero, mul_one] at hang0
  rw [Real.cos_pi, mul_neg_one] at hang_pi
  have hnorm_pos : 0 < hypNorm (γ (1 / 2)) (hypFieldVModel (γ (1 / 2))) := by
    rw [heq, hypNorm_hypFieldVModel_hypRotHelixGeneral]; positivity
  linarith

/-- Frenet-frame axis decomposition of `W = -y ∂_x + x ∂_y` along `ellipticRotHelix m c θ`:
`c⁻¹ • W(γ(s)) = cos θ T(s) - sin θ B(s)`. -/
theorem ellipticRotHelix_axis_decomp (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    let γ : ℝ → H3 := fun t ↦ ellipticRotHelix m c θ t hm hc
    c⁻¹ • hypFieldWModel (γ s) =
      Real.cos θ • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s -
        Real.sin θ • hypBinormal γ s := by
  intro γ
  let α : ℝ := Real.sin θ / Real.sqrt (1 + c ^ 2)
  let β : ℝ := Real.cos θ / c
  have h1c : 0 < 1 + c ^ 2 := by positivity
  have hs1c : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1c).ne'
  have hsq1c : Real.sqrt (1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt h1c.le
  have hd_trig (a b t : ℝ) : HasDerivAt
      (fun u ↦ m * Real.exp (α * u) * (a * Real.cos (u * β) - b * Real.sin (u * β)))
      (m * Real.exp (α * t) *
        ((α * a - β * b) * Real.cos (t * β) - (α * b + β * a) * Real.sin (t * β))) t := by
    have hz := ((Real.hasDerivAt_exp (α * t)).comp t ((hasDerivAt_id t).const_mul α)).const_mul m
    have harg : HasDerivAt (fun u : ℝ ↦ u * β) β t := by
      simpa using (hasDerivAt_id t).mul_const β
    have hprod := hz.mul (((Real.hasDerivAt_cos (t * β)).comp t harg |>.const_mul a).sub
      ((Real.hasDerivAt_sin (t * β)).comp t harg |>.const_mul b))
    exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply])).congr_deriv
        (by simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hd_exp (d t : ℝ) : HasDerivAt (fun u ↦ m * Real.exp (α * u) * d)
      (m * Real.exp (α * t) * (α * d)) t :=
    ((((Real.hasDerivAt_exp (α * t)).comp t ((hasDerivAt_id t).const_mul α)).const_mul
      m).mul_const d).congr_deriv (by ring)
  have hcoe : TauCeti.UpperHalfSpace.coe ∘ γ = fun t ↦ mkModel
      (m * Real.exp (α * t) * (c * Real.cos (t * β) - 0 * Real.sin (t * β)))
      (m * Real.exp (α * t) * (0 * Real.cos (t * β) - (-c) * Real.sin (t * β)))
      (m * Real.exp (α * t) * 1) :=
    funext fun t ↦ by
      rw [Function.comp_apply, ← mkModel_coord]
      apply ext_model
      · rw [fst_mkModel_zero, fst_mkModel_zero, coordX_ellipticRotHelix]
        dsimp only [α, β]; rw [show t * Real.cos θ / c = t * (Real.cos θ / c) by ring]; ring
      · rw [fst_mkModel_one, fst_mkModel_one, coordY_ellipticRotHelix]
        dsimp only [α, β]; rw [show t * Real.cos θ / c = t * (Real.cos θ / c) by ring]; ring
      · rw [snd_mkModel, snd_mkModel, coordZ_ellipticRotHelix]; ring
  have hT_has (t : ℝ) : HasDerivAt (TauCeti.UpperHalfSpace.coe ∘ γ) (mkModel
      (m * Real.exp (α * t) * (α * c * Real.cos (t * β) - β * c * Real.sin (t * β)))
      (m * Real.exp (α * t) * (β * c * Real.cos (t * β) - (-(α * c)) * Real.sin (t * β)))
      (m * Real.exp (α * t) * α)) t := by
    rw [hcoe]
    exact (hasDerivAt_mkModel'' (hd_trig c 0 t) (hd_trig 0 (-c) t) (hd_exp 1 t)).congr_deriv
      (ext_model (by simp) (by simp) (by simp))
  have hT_fn : deriv (TauCeti.UpperHalfSpace.coe ∘ γ) = fun t ↦ mkModel
      (m * Real.exp (α * t) * (α * c * Real.cos (t * β) - β * c * Real.sin (t * β)))
      (m * Real.exp (α * t) * (β * c * Real.cos (t * β) - (-(α * c)) * Real.sin (t * β)))
      (m * Real.exp (α * t) * α) := funext fun t ↦ (hT_has t).deriv
  have hdT : deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ)) s = mkModel
      (m * Real.exp (α * s) * ((α * (α * c) - β * (β * c)) * Real.cos (s * β) -
        (α * (β * c) + β * (α * c)) * Real.sin (s * β)))
      (m * Real.exp (α * s) * ((α * (β * c) - β * (-(α * c))) * Real.cos (s * β) -
        (α * (-(α * c)) + β * (β * c)) * Real.sin (s * β)))
      (m * Real.exp (α * s) * (α * α)) := by
    rw [hT_fn]
    exact (hasDerivAt_mkModel'' (hd_trig (α * c) (β * c) s) (hd_trig (β * c) (-(α * c)) s)
      (hd_exp α s)).deriv
  have hz_eq : coordZ (γ s) = m * Real.exp (α * s) := coordZ_ellipticRotHelix m c θ s hm hc
  have hz_ne : m * Real.exp (α * s) ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  have hz' : deriv (coordZ ∘ γ) s = m * Real.exp (α * s) * α := by
    have hz_fn : coordZ ∘ γ = fun t ↦ m * Real.exp (α * t) := funext fun t ↦ by simp [γ, α]
    rw [hz_fn]
    exact ((((Real.hasDerivAt_exp (α * s)).comp s ((hasDerivAt_id s).const_mul α)).const_mul
      m).congr_deriv (by ring)).deriv
  have hTT : ⟪deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s,
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s⟫ / coordZ (γ s) = m * Real.exp (α * s) := by
    have h1 := hypInner_self (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    rw [hypNorm_deriv_ellipticRotHelix m c θ hm hc s, one_pow, hypInner_def, hz_eq,
      div_eq_one_iff_eq (pow_ne_zero 2 hz_ne)] at h1
    rw [hz_eq, h1]; field_simp [hz_ne]
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hTs : deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s = mkModel
      (m * Real.exp (α * s) * (α * c * Real.cos (s * β) - β * c * Real.sin (s * β)))
      (m * Real.exp (α * s) * (β * c * Real.cos (s * β) - (-(α * c)) * Real.sin (s * β)))
      (m * Real.exp (α * s) * α) := congrFun hT_fn s
  have hN : hypNormal γ s = mkModel
      (-(m * Real.exp (α * s) / Real.sqrt (1 + c ^ 2)) * Real.cos (s * β))
      (-(m * Real.exp (α * s) / Real.sqrt (1 + c ^ 2)) * Real.sin (s * β))
      (c * (m * Real.exp (α * s)) / Real.sqrt (1 + c ^ 2)) := by
    have hnum : c ^ 2 + Real.cos θ ^ 2 ≠ 0 := (by positivity : 0 < c ^ 2 + Real.cos θ ^ 2).ne'
    rw [hypNormal_def, hypCurvature_ellipticRotHelix, hypAccel_def, hypCovDerivAlong_def,
      hz', hdT, hTT, hTs, snd_mkModel, hz_eq]
    apply ext_model <;>
      simp only [WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.smul_fst, WithLp.smul_snd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, fst_mkModel_zero, fst_mkModel_one, snd_mkModel,
        fst_e3Model_zero, fst_e3Model_one, snd_e3Model, inv_div] <;>
      (dsimp only [α, β]; field_simp [hz_ne, hc.ne', hs1c, hnum];
        rw [hsq1c]; ring_nf; rw [hsin2]; ring)
  have hB : hypBinormal γ s = mkModel
      (m * Real.exp (α * s) * (Real.sin θ * Real.sin (s * β) +
        c * Real.cos θ / Real.sqrt (1 + c ^ 2) * Real.cos (s * β)))
      (m * Real.exp (α * s) * (-Real.sin θ * Real.cos (s * β) +
        c * Real.cos θ / Real.sqrt (1 + c ^ 2) * Real.sin (s * β)))
      (m * Real.exp (α * s) * (Real.cos θ / Real.sqrt (1 + c ^ 2))) := by
    rw [hypBinormal_def, hypCross_def, hTs, hN, hz_eq]
    have hmul : s * (Real.cos θ / c) = s * Real.cos θ / c := by ring
    apply ext_model <;>
      simp only [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul,
        fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;>
      (dsimp only [α, β]; rw [hmul]; field_simp [hz_ne, hc.ne', hs1c])
    · linear_combination -Real.sin θ * Real.sin (s * Real.cos θ / c) * Real.sq_sqrt h1c.le
    · linear_combination Real.sin θ * Real.cos (s * Real.cos θ / c) * Real.sq_sqrt h1c.le
    · linear_combination Real.sqrt (1 + c ^ 2) * Real.cos θ *
        Real.cos_sq_add_sin_sq (s * Real.cos θ / c)
  rw [hypFieldWModel_def, hTs, hB]
  have hmul : s * (Real.cos θ / c) = s * Real.cos θ / c := by ring
  apply ext_model <;>
    simp only [γ, coordX_ellipticRotHelix, coordY_ellipticRotHelix, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.smul_fst, WithLp.smul_snd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;>
    (dsimp only [α, β]; try rw [hmul]; field_simp [hz_ne, hc.ne', hs1c])
  · linear_combination
      Real.sqrt (1 + c ^ 2) * Real.sin (s * Real.cos θ / c) * Real.cos_sq_add_sin_sq θ
  · linear_combination
      -Real.sqrt (1 + c ^ 2) * Real.cos (s * Real.cos θ / c) * Real.cos_sq_add_sin_sq θ
  · ring

/-- Sharpness witness on the `z`-axis (`helix-space-for-arxiv.tex:357`): along `{x = 0, y = 0}`,
`W = 0` so `s ↦ (0, 0, e^s)` is a general helix for `W` at angle `π / 4`, whereas `|V| = 1` so it
is not a general helix for `V` at angle `π / 4`. -/
theorem zAxis_hypGeneralHelixOn_W_not_V :
    let γ : ℝ → H3 := fun s ↦ mkH3 0 0 (Real.exp s) (Real.exp_pos s)
    IsHypGeneralHelixOn γ hypFieldWModel Set.univ (Real.pi / 4) ∧
      ¬ IsHypGeneralHelixOn γ hypFieldVModel (Ioo 0 1) (Real.pi / 4) := by
  dsimp only
  let γ : ℝ → H3 := fun s ↦ mkH3 0 0 (Real.exp s) (Real.exp_pos s)
  have hcoe : TauCeti.UpperHalfSpace.coe ∘ γ = fun t ↦ Real.exp t • e3Model :=
    funext fun t ↦ ext_model (by simp [γ]) (by simp [γ]) (by simp [γ])
  have hderiv : ∀ s, deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s = Real.exp s • e3Model := fun s ↦ by
    rw [hcoe]
    exact ((Real.hasDerivAt_exp s).smul_const e3Model).deriv
  refine ⟨?_, fun hV ↦ ?_⟩
  · change IsHypGeneralHelixOn γ hypFieldWModel Set.univ (Real.pi / 4)
    rw [isHypGeneralHelixOn_iff]
    have hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) Set.univ := by
      rw [hcoe]
      exact (Real.contDiff_exp.smul contDiff_const).contDiffOn
    have hW0 : ∀ s, hypFieldWModel (γ s) = 0 := fun s ↦ by
      rw [hypFieldWModel_def, coordX_mkH3, coordY_mkH3, neg_zero, mkModel_zero]
    have hspd : ∀ s ∈ Set.univ,
        hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1 := fun s _ ↦ by
      rw [hypNorm_def, hderiv, norm_smul, Real.norm_eq_abs, coordZ_mkH3]
      have he3 : ‖e3Model‖ = 1 := by
        rw [norm_eq_sqrt_real_inner, inner_e3Model_left, snd_e3Model, Real.sqrt_one]
      have hz : 0 < Real.exp s := Real.exp_pos s
      rw [he3, mul_one, abs_of_pos hz, div_self hz.ne']
    exact ⟨hcd, hspd, ⟨0, le_rfl, fun s _ ↦ by rw [hW0 s, hypNorm_eq_zero]⟩,
      fun s _ ↦ by rw [hW0 s, hypInner_zero_left, (hypNorm_eq_zero _ _).mpr rfl, zero_mul]⟩
  · have hs₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hang := ((isHypGeneralHelixOn_iff _ _ _ _).mp hV).2.2.2 (1 / 2) hs₀
    have hV1 : hypNorm (γ (1 / 2)) (hypFieldVModel (γ (1 / 2))) = 1 := by
      refine (sq_eq_sq₀ (hypNorm_nonneg _ _) zero_le_one).mp ?_
      rw [← hypInner_self, hypInner_hypFieldVModel_self]
      simp only [γ, coordX_mkH3, coordY_mkH3, coordZ_mkH3]
      field_simp [(Real.exp_pos _).ne']; ring
    have hinner : hypInner (γ (1 / 2)) (hypFieldVModel (γ (1 / 2)))
        (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) (1 / 2)) = 1 := by
      rw [hderiv, hypInner_def, hypFieldVModel_def, inner_model_eq, snd_coe_eq_coordZ]
      simp only [γ, coordZ_mkH3, WithLp.smul_fst,
        WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul, fst_e3Model_zero, fst_e3Model_one,
        snd_e3Model]
      field_simp [(Real.exp_pos _).ne']; ring
    rw [hV1, hinner, one_mul, Real.cos_pi_div_four] at hang
    have hsq : (1 : ℝ) ^ 2 = (√2 / 2) ^ 2 := congrArg (· ^ 2) hang
    rw [one_pow, div_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq

/-- Unconditional non-degenerate witness for `Theorem \ref{t32}` and the Subsection 3.2 Corollary
(`m = 1, c = 1, θ = π / 4`): exhibits a concrete non-geodesic general helix with axis `W` (and
complementary axis `V`), strictly positive curvature `κ > 0`, nonzero torsion `τ ≠ 0`, and
geodesic trajectory in the Killing cylinder `C₁`. -/
theorem exists_nondegenerate_t32_helix :
    let γ : ℝ → H3 := fun s ↦ ellipticRotHelix 1 1 (Real.pi / 4) s zero_lt_one zero_lt_one
    IsHypGeneralHelixOn γ hypFieldWModel Set.univ (Real.pi / 4) ∧
      IsHypGeneralHelixOn γ hypFieldVModel Set.univ (Real.pi / 4) ∧
      (∀ s : ℝ, 0 < hypCurvature γ s) ∧
      (∀ s : ℝ, hypTorsion γ s ≠ 0) ∧
      (∀ s : ℝ, γ s ∈ hypKillingCylinder 1) ∧
      IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn 1) Set.univ := by
  dsimp only
  let γ : ℝ → H3 := fun s ↦ ellipticRotHelix 1 1 (Real.pi / 4) s zero_lt_one zero_lt_one
  have heq : γ = fun s ↦ hypRotHelix 1 1 (Real.pi / 4) s zero_lt_one zero_lt_one :=
    funext fun s ↦ by
      dsimp only [γ]
      rw [ellipticRotHelix_eq_hypRotHelix, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring]
  refine ⟨isHypGeneralHelixOn_ellipticRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one,
    ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    isGeodesicInImplicitSurfaceOn_ellipticRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one⟩
  · change IsHypGeneralHelixOn γ hypFieldVModel Set.univ (Real.pi / 4)
    rw [heq]; exact isHypGeneralHelixOn_hypRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one
  · rw [hypCurvature_ellipticRotHelix]; positivity
  · rw [(hypTorsion_ellipticRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one s).1,
      Real.sin_pi_div_four, Real.cos_pi_div_four]; positivity
  · rw [ellipticRotHelix_eq_general]
    exact ellipticRotHelixGeneral_mem_killingCylinder 1 1 (Real.pi / 4) 0 1 s
      zero_lt_one zero_lt_one

/-- Counterexample at `(m, c, θ, s) = (1, 1, π / 4, 0)` refuting the negative sign in the torsion
formula `\eqref{h00}` (`helix-space-for-arxiv.tex:327`) for `\eqref{w0}`: `ellipticRotHelix`
has positive torsion `1 / (2 √2)`, disagreeing with `- sin(π/4) cos(π/4) / (1 √(1 + 1²))`. -/
theorem erratum_t32_eq_h00_torsion_sign :
    let γ : ℝ → H3 := fun t ↦ ellipticRotHelix 1 1 (Real.pi / 4) t zero_lt_one zero_lt_one
    hypTorsion γ 0 = 1 / (2 * Real.sqrt 2) ∧
      hypTorsion γ 0 ≠
        -(Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) / (1 * Real.sqrt (1 + 1 ^ 2))) := by
  dsimp only
  have hτ := (hypTorsion_ellipticRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one 0).1
  have hval : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) /
      (1 * Real.sqrt (1 + 1 ^ 2)) = 1 / (2 * Real.sqrt 2) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four,
      show (1 + 1 ^ 2 : ℝ) = 2 by norm_num, one_mul]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]; rw [Real.sq_sqrt zero_le_two]
  refine ⟨hτ.trans hval, ?_⟩
  rw [hτ, hval]
  have hpos : (0 : ℝ) < 1 / (2 * Real.sqrt 2) := by positivity
  linarith

end Papers.arxiv_2507_12861
end
end
