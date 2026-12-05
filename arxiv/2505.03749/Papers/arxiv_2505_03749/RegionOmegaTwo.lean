module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalia Adlerteg, Linus Carlsson, "Bounds of
   sub-triangles", arXiv:2505.03749 (v1), https://arxiv.org/abs/2505.03749. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_03749.RegionOmegaOneOrbit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Region `Ω₂`, Covering `Σ = Ω₁ ∪ Ω₂`, and Theorem 5 (`thm:Omega2`)

Defines `Ω₂` (`Manuscript.tex:283`) as the lower region of `Σ` outside the open hyperbolic disks
`C₁, C₂, C₃`, proves `Omega1 ∪ Omega2 = Sigma` and `(Omega1 ∩ Omega2).Nonempty`, proves `Omega2`
is closed, and proves Theorem 5 (`\label{thm:Omega2}`, `Manuscript.tex:303–334`) unconditionally
under standard Lean axioms.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Definition, closedness, cover, and overlap of `Ω₂` -/

/-- Region `Ω₂` (`Manuscript.tex:283`): the lower portion of `Σ` outside the interiors of
`C₁`, `C₂`, `C₃`, bounded above by `z.im ≤ 3 / 5` and by `z.im ≤ 1 / 2` on `1 / 3 ≤ z.re`. -/
def Omega2 : Set UpperHalfPlane :=
  { z ∈ Sigma | z.im ≤ 3 / 5 ∧ (1 / 3 ≤ z.re → z.im ≤ 1 / 2) ∧
    circleRadius ≤ dist z omega1 ∧ circleRadius ≤ dist z omega2 ∧ circleRadius ≤ dist z omega3 }

@[simp]
lemma mem_Omega2_iff {z : UpperHalfPlane} :
    z ∈ Omega2 ↔ z ∈ Sigma ∧ z.im ≤ 3 / 5 ∧ (1 / 3 ≤ z.re → z.im ≤ 1 / 2) ∧
      circleRadius ≤ dist z omega1 ∧ circleRadius ≤ dist z omega2 ∧
      circleRadius ≤ dist z omega3 :=
  Iff.rfl

private lemma circleRadius_le_dist_omega1_iff {z : UpperHalfPlane} :
    circleRadius ≤ dist z omega1 ↔ (1 / 6) ^ 2 ≤ (z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2 := by
  have hr_nn : 0 ≤ circleRadius := circleRadius_pos.le
  rw [← abs_of_nonneg hr_nn, ← abs_of_nonneg (dist_nonneg (x := z) (y := omega1)),
    ← Real.cosh_le_cosh, cosh_circleRadius, UpperHalfPlane.cosh_dist']
  simp only [omega1_re, omega1_im]
  have hy : 0 < z.im := z.im_pos
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 0 < 2 * z.im * (Real.sqrt 2 / 3) := by positivity
  rw [le_div_iff₀ hden]
  have hmul : 3 * Real.sqrt 2 / 4 * (2 * z.im * (Real.sqrt 2 / 3)) = z.im := by
    calc 3 * Real.sqrt 2 / 4 * (2 * z.im * (Real.sqrt 2 / 3))
        = z.im * (Real.sqrt 2 ^ 2 / 2) := by ring
      _ = z.im := by rw [hsq2]; ring
  rw [hmul]
  have h_alg : (z.re - 1 / 3) ^ 2 + z.im ^ 2 + (Real.sqrt 2 / 3) ^ 2 - z.im =
      (z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2 - (1 / 6) ^ 2 := by
    rw [div_pow, hsq2]; ring
  constructor <;> intro h <;> linarith

/-- `Ω₂` is a closed subset of `ℍ`. -/
lemma isClosed_Omega2 : IsClosed Omega2 := by
  have heq : Omega2 = Sigma ∩ { z : UpperHalfPlane | z.im ≤ 3 / 5 } ∩
      ({ z : UpperHalfPlane | z.im ≤ 1 / 2 } ∪ { z : UpperHalfPlane | z.re ≤ 1 / 5 }) ∩
      { z : UpperHalfPlane | circleRadius ≤ dist z omega1 } ∩
      { z : UpperHalfPlane | circleRadius ≤ dist z omega2 } ∩
      { z : UpperHalfPlane | circleRadius ≤ dist z omega3 } := by
    ext z
    simp only [mem_Omega2_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hz, hy35, himp, hd1, hd2, hd3⟩
      refine ⟨⟨⟨⟨⟨hz, hy35⟩, ?_⟩, hd1⟩, hd2⟩, hd3⟩
      by_cases hy12 : z.im ≤ 1 / 2
      · exact Or.inl hy12
      · right
        push Not at hy12
        have hre_lt : z.re < 1 / 3 := by
          by_contra hge
          push Not at hge
          linarith [himp hge]
        have hd1' : (1 / 6) ^ 2 ≤ (z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2 :=
          circleRadius_le_dist_omega1_iff.mp hd1
        have hy_sq : (z.im - 1 / 2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
        have hx_sq : (2 / 15 : ℝ) ^ 2 ≤ (1 / 3 - z.re) ^ 2 := by nlinarith
        nlinarith
    · rintro ⟨⟨⟨⟨⟨hz, hy35⟩, hsplit⟩, hd1⟩, hd2⟩, hd3⟩
      refine ⟨hz, hy35, fun hge => ?_, hd1, hd2, hd3⟩
      rcases hsplit with hy12 | hre15
      · exact hy12
      · linarith
  rw [heq]
  have h1 : IsClosed { z : UpperHalfPlane | z.im ≤ 3 / 5 } :=
    isClosed_le UpperHalfPlane.continuous_im continuous_const
  have h2 : IsClosed
      ({ z : UpperHalfPlane | z.im ≤ 1 / 2 } ∪ { z : UpperHalfPlane | z.re ≤ 1 / 5 }) :=
    (isClosed_le UpperHalfPlane.continuous_im continuous_const).union
      (isClosed_le UpperHalfPlane.continuous_re continuous_const)
  have hd : ∀ ω : UpperHalfPlane, IsClosed { z : UpperHalfPlane | circleRadius ≤ dist z ω } :=
    fun ω => isClosed_le continuous_const (continuous_id.dist continuous_const)
  exact ((((isClosed_sigma.inter h1).inter h2).inter (hd omega1)).inter (hd omega2)).inter
    (hd omega3)

/-- `Ω₁ ∪ Ω₂ = Σ` (`Manuscript.tex:280–283`). -/
theorem Omega1_union_Omega2_eq_Sigma : Omega1 ∪ Omega2 = Sigma := by
  apply Set.Subset.antisymm
  · rintro z (hz | hz)
    · exact (mem_Omega1_iff.mp hz).1
    · exact (mem_Omega2_iff.mp hz).1
  · intro z hz
    by_cases h1 : z ∈ Omega1
    · exact Or.inl h1
    · right
      have hy_lt : z.im < 1 / 2 := by
        by_contra hge
        push Not at hge
        exact h1 (Omega1_covers_half_plane hz hge)
      have hnC : z ∉ CUnion := fun hc => h1 (CUnion_subset_Omega1 hc)
      have hd1 : circleRadius ≤ dist z omega1 := by
        by_contra hlt
        push Not at hlt
        exact hnC (Or.inl (Or.inl hlt.le))
      have hd2 : circleRadius ≤ dist z omega2 := by
        by_contra hlt
        push Not at hlt
        exact hnC (Or.inl (Or.inr hlt.le))
      have hd3 : circleRadius ≤ dist z omega3 := by
        by_contra hlt
        push Not at hlt
        exact hnC (Or.inr hlt.le)
      exact ⟨hz, by linarith, fun _ => hy_lt.le, hd1, hd2, hd3⟩

/-- `Ω₁ ∩ Ω₂` is nonempty (`Manuscript.tex:280`), witnessed by `z_right = 1/2 + i/2`. -/
theorem Omega1_inter_Omega2_nonempty : (Omega1 ∩ Omega2).Nonempty := by
  refine ⟨zRight, zRight_mem_Omega1, zRight_mem_sigma, ?_, ?_, ?_, ?_, ?_⟩
  · simp [zRight_im]; norm_num
  · intro _; simp [zRight_im]
  · rw [circleRadius_le_dist_omega1_iff]; simp [zRight_re, zRight_im]; norm_num
  · by_contra hlt
    push Not at hlt
    have hzC2 : zRight ∈ C2 := hlt.le
    rw [mem_C2_iff, zRight_re, zRight_im] at hzC2
    norm_num at hzC2
  · by_contra hlt
    push Not at hlt
    have hzC3 : zRight ∈ C3 := hlt.le
    rw [mem_C3_iff, zRight_re, zRight_im] at hzC3
    norm_num at hzC3

/-! ### Orbit distance transfer and upper bound on `γ(z')` -/

private noncomputable def orbitMinDist (z : UpperHalfPlane) : ℝ :=
  min (dist z omega1) (min (dist z omega2) (dist z omega3))

private lemma orbitMinDist_nonneg (z : UpperHalfPlane) : 0 ≤ orbitMinDist z :=
  le_min dist_nonneg (le_min dist_nonneg dist_nonneg)

private lemma circleRadius_le_orbitMinDist {z : UpperHalfPlane} (hz : z ∈ Omega2) :
    circleRadius ≤ orbitMinDist z :=
  le_min hz.2.2.2.1 (le_min hz.2.2.2.2.1 hz.2.2.2.2.2)

private lemma orbitMinDist_le_omega1 (z : UpperHalfPlane) : orbitMinDist z ≤ dist z omega1 :=
  min_le_left _ _

private lemma exists_omega_dist_le {z z' : UpperHalfPlane} (hz : z ∈ Sigma) (hz' : z' ∈ orbit z) :
    ∃ k ∈ ({omega1, omega2, omega3} : Set UpperHalfPlane), dist z' k ≤ orbitMinDist z := by
  induction hz' with
  | refl =>
    rcases le_total (dist z omega1) (dist z omega2) with h12 | h21
    · rcases le_total (dist z omega1) (dist z omega3) with h13 | h31
      · exact ⟨omega1, by simp, le_min le_rfl (le_min h12 h13)⟩
      · exact ⟨omega3, by simp, le_min h31 (le_min (h31.trans h12) le_rfl)⟩
    · rcases le_total (dist z omega2) (dist z omega3) with h23 | h32
      · exact ⟨omega2, by simp, le_min h21 (le_min le_rfl h23)⟩
      · exact ⟨omega3, by simp, le_min (h32.trans h21) (le_min h32 le_rfl)⟩
  | tail hw' hstep ih =>
    rename_i u v
    have hu_sig : u ∈ Sigma := orbit_subset_sigma hz hw'
    obtain ⟨m, hm, hdist⟩ := ih
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hstep with rfl | rfl | rfl
    · rcases hm with rfl | rfl | rfl
      · refine ⟨omega1, by simp, ?_⟩
        calc dist (W_L u) omega1 = dist (W_L u) (W_L omega1) := by rw [W_L_omega1]
          _ ≤ dist u omega1 := dist_W_L_le hu_sig omega1_mem_sigma
          _ ≤ orbitMinDist z := hdist
      · refine ⟨omega1, by simp, ?_⟩
        calc dist (W_L u) omega1 = dist (W_L u) (W_L omega2) := by rw [W_L_omega2]
          _ ≤ dist u omega2 := dist_W_L_le hu_sig omega2_mem_sigma
          _ ≤ orbitMinDist z := hdist
      · refine ⟨omega2, by simp, ?_⟩
        calc dist (W_L u) omega2 = dist (W_L u) (W_L omega3) := by rw [W_L_omega3]
          _ ≤ dist u omega3 := dist_W_L_le hu_sig omega3_mem_sigma
          _ ≤ orbitMinDist z := hdist
    · rcases hm with rfl | rfl | rfl
      · refine ⟨omega1, by simp, ?_⟩
        calc dist (W_M u) omega1 = dist (W_M u) (W_M omega1) := by rw [W_M_omega1]
          _ ≤ dist u omega1 := dist_W_M_le hu_sig omega1_mem_sigma
          _ ≤ orbitMinDist z := hdist
      · refine ⟨omega1, by simp, ?_⟩
        calc dist (W_M u) omega1 = dist (W_M u) (W_M omega2) := by rw [W_M_omega2]
          _ ≤ dist u omega2 := dist_W_M_le hu_sig omega2_mem_sigma
          _ ≤ orbitMinDist z := hdist
      · refine ⟨omega1, by simp, ?_⟩
        calc dist (W_M u) omega1 = dist (W_M u) (W_M omega3) := by rw [W_M_omega3]
          _ ≤ dist u omega3 := dist_W_M_le hu_sig omega3_mem_sigma
          _ ≤ orbitMinDist z := hdist
    · rcases hm with rfl | rfl | rfl
      · refine ⟨omega2, by simp, ?_⟩
        calc dist (W_R u) omega2 = dist (W_R u) (W_R omega1) := by rw [W_R_omega1]
          _ ≤ dist u omega1 := dist_W_R_le hu_sig omega1_mem_sigma
          _ ≤ orbitMinDist z := hdist
      · refine ⟨omega3, by simp, ?_⟩
        calc dist (W_R u) omega3 = dist (W_R u) (W_R omega2) := by rw [W_R_omega2]
          _ ≤ dist u omega2 := dist_W_R_le hu_sig omega2_mem_sigma
          _ ≤ orbitMinDist z := hdist
      · refine ⟨omega3, by simp, ?_⟩
        calc dist (W_R u) omega3 = dist (W_R u) (W_R omega3) := by rw [W_R_omega3]
          _ ≤ dist u omega3 := dist_W_R_le hu_sig omega3_mem_sigma
          _ ≤ orbitMinDist z := hdist

private lemma im_ge_of_dist_le_omega {z' k : UpperHalfPlane} {R : ℝ} (hR : 0 ≤ R)
    (hk : k ∈ ({omega1, omega2, omega3} : Set UpperHalfPlane)) (hdist : dist z' k ≤ R) :
    (Real.sqrt 2 / 9) * Real.exp (-R) ≤ z'.im := by
  have hk_im : Real.sqrt 2 / 9 ≤ k.im := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · simp only [omega1_im]; linarith [Real.sqrt_nonneg 2]
    · simp only [omega2_im]; linarith [Real.sqrt_nonneg 2]
    · simp only [omega3_im]; linarith
  have hcosh : Real.cosh (dist z' k) ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (dist_nonneg (x := z') (y := k)), abs_of_nonneg hR]
    exact hdist
  rw [UpperHalfPlane.cosh_dist', Real.cosh_eq] at hcosh
  have hy : 0 < z'.im := z'.im_pos
  have hky : 0 < k.im := k.im_pos
  have hden : 0 < 2 * z'.im * k.im := by positivity
  have hmul : (z'.re - k.re) ^ 2 + z'.im ^ 2 + k.im ^ 2 ≤
      z'.im * k.im * (Real.exp R + Real.exp (-R)) := by
    have h1 := (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).mp hcosh
    linarith
  have hre_sq : 0 ≤ (z'.re - k.re) ^ 2 := sq_nonneg _
  have hexp_mul : Real.exp R * Real.exp (-R) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac : (z'.im - k.im * Real.exp (-R)) * (z'.im - k.im * Real.exp R) ≤ 0 := by
    have hid : (z'.im - k.im * Real.exp (-R)) * (z'.im - k.im * Real.exp R) =
        z'.im ^ 2 - z'.im * k.im * (Real.exp R + Real.exp (-R)) +
          k.im ^ 2 * (Real.exp R * Real.exp (-R)) := by ring
    rw [hid, hexp_mul]
    linarith
  have hk_exp : k.im * Real.exp (-R) ≤ z'.im := by
    by_contra hlt
    push Not at hlt
    have hexp_le : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith)
    have hlt2 : z'.im < k.im * Real.exp R :=
      lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hexp_le hky.le)
    have hpos_prod : 0 < (z'.im - k.im * Real.exp (-R)) * (z'.im - k.im * Real.exp R) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hlt2)
    linarith
  exact (mul_le_mul_of_nonneg_right hk_im (Real.exp_pos _).le).trans hk_exp

private lemma le_of_cot_le {a b : ℝ} (ha0 : 0 < a) (ha_pi : a < Real.pi)
    (hb0 : 0 < b) (hb_pi : b < Real.pi)
    (hcot : Real.cos b / Real.sin b ≤ Real.cos a / Real.sin a) : a ≤ b := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 ha_pi
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hb_pi
  have hcross : Real.cos b * Real.sin a ≤ Real.cos a * Real.sin b := by
    rwa [div_le_div_iff₀ hsb hsa] at hcot
  have hsin_sub : 0 ≤ Real.sin (b - a) := by
    rw [Real.sin_sub]
    linarith
  by_contra hlt
  push Not at hlt
  have hsin_pos : 0 < Real.sin (a - b) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_neg : Real.sin (b - a) < 0 := by
    rw [← neg_sub, Real.sin_neg]
    linarith
  linarith

private lemma gamma_le_pi_sub_two_arctan {z' : UpperHalfPlane} {R : ℝ} (hz' : z' ∈ Sigma)
    (hR : 0 ≤ R) (hy_min : (Real.sqrt 2 / 9) * Real.exp (-R) ≤ z'.im) :
    gamma z' ≤ Real.pi - 2 * Real.arctan ((2 * Real.sqrt 2 / 9) * Real.exp (-R)) := by
  set u : ℝ := (2 * Real.sqrt 2 / 9) * Real.exp (-R) with hu_def
  have hu_pos : 0 < u := by positivity
  have hu_lt_one : u < 1 := by
    have hexp_le : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h29 : 2 * Real.sqrt 2 / 9 < 1 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < 9 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hlt : 2 * Real.sqrt 2 < 9 := by
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    calc u = (2 * Real.sqrt 2 / 9) * Real.exp (-R) := rfl
      _ ≤ (2 * Real.sqrt 2 / 9) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < 1 := by linarith
  set y0 : ℝ := (Real.sqrt 2 / 9) * Real.exp (-R) with hy0_def
  have hy0_pos : 0 < y0 := by positivity
  have hy0_eq : y0 = u / 2 := by rw [hy0_def, hu_def]; ring
  have hz'_re0 : 0 ≤ z'.re := re_nonneg_of_mem_sigma hz'
  have hz'_re1 : z'.re ≤ 1 / 2 := hz'.1
  have hprod_le : z'.re * (1 - z'.re) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (z'.re - 1 / 2)]
  have hprod_nn : 0 ≤ z'.re * (1 - z'.re) := mul_nonneg hz'_re0 (by linarith)
  have hdiv_le : z'.re * (1 - z'.re) / z'.im ≤ (1 / 4) / y0 := by
    calc z'.re * (1 - z'.re) / z'.im
        ≤ z'.re * (1 - z'.re) / y0 := div_le_div_of_nonneg_left hprod_nn hy0_pos hy_min
      _ ≤ (1 / 4) / y0 := div_le_div_of_nonneg_right hprod_le hy0_pos.le
  have hcot_lb : (u ^ 2 - 1) / (2 * u) ≤ Real.cos (gamma z') / Real.sin (gamma z') := by
    rw [cot_gamma]
    have h_alg : y0 - (1 / 4) / y0 = (u ^ 2 - 1) / (2 * u) := by
      rw [hy0_eq]; field_simp; ring
    linarith
  set a : ℝ := Real.arctan u with ha_def
  have ha_pos : 0 < a := Real.arctan_pos.mpr hu_pos
  have ha_lt : a < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hu_lt_one
  have hca_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have htan_a : Real.sin a / Real.cos a = u := by
    rw [← Real.tan_eq_sin_div_cos, ha_def, Real.tan_arctan]
  set b : ℝ := Real.pi - 2 * a with hb_def
  have hb0 : 0 < b := by linarith
  have hb_pi : b < Real.pi := by linarith
  have hcot_b : Real.cos b / Real.sin b = (u ^ 2 - 1) / (2 * u) := by
    rw [hb_def, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_two_mul', Real.sin_two_mul]
    have hsa : Real.sin a = u * Real.cos a := (div_eq_iff hca_pos.ne').mp htan_a
    rw [hsa]
    have hca0 : Real.cos a ≠ 0 := hca_pos.ne'
    have hu0 : u ≠ 0 := hu_pos.ne'
    field_simp
    ring
  have hγ0 : 0 < gamma z' :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 3)
      (pi_div_three_le_gamma_of_mem_sigma hz')
  exact le_of_cot_le hγ0 (gamma_lt_pi z') hb0 hb_pi (by linarith [hcot_b, hcot_lb])

/-! ### Smooth auxiliary envelope `W`, `g`, `f`, and `psi` -/

private noncomputable def auxW (t : ℝ) : ℝ :=
  Real.sqrt (24 * Real.cos t ^ 2 - 40 * Real.cos t + 17)

private lemma auxW_radicand_pos (t : ℝ) :
    0 < 24 * Real.cos t ^ 2 - 40 * Real.cos t + 17 := by
  have hid : 24 * Real.cos t ^ 2 - 40 * Real.cos t + 17 =
      24 * (Real.cos t - 5 / 6) ^ 2 + 1 / 3 := by ring
  rw [hid]
  positivity

private lemma auxW_pos (t : ℝ) : 0 < auxW t :=
  Real.sqrt_pos.mpr (auxW_radicand_pos t)

private lemma auxW_sq (t : ℝ) : auxW t ^ 2 = 24 * Real.cos t ^ 2 - 40 * Real.cos t + 17 :=
  Real.sq_sqrt (auxW_radicand_pos t).le

private lemma auxW_sq_sin (t : ℝ) :
    auxW t ^ 2 = (5 - 4 * Real.cos t) ^ 2 - 8 * Real.sin t ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq t
  rw [auxW_sq]
  linear_combination 8 * hs

private lemma five_mul_cos_sub_four_le_auxW (t : ℝ) : 5 * Real.cos t - 4 ≤ auxW t := by
  have hs := Real.sin_sq_add_cos_sq t
  have hsq : (5 * Real.cos t - 4) ^ 2 ≤ auxW t ^ 2 := by
    rw [auxW_sq]
    nlinarith [sq_nonneg (Real.sin t)]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_pos (auxW_pos t)))

private noncomputable def auxG (t : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sin t / (5 - 4 * Real.cos t + auxW t)

private lemma auxG_den_pos (t : ℝ) : 0 < 5 - 4 * Real.cos t + auxW t := by
  have hc : Real.cos t ≤ 1 := Real.cos_le_one t
  have hw := auxW_pos t
  linarith

private lemma auxG_pos_of_sin_pos {t : ℝ} (hsin : 0 < Real.sin t) : 0 < auxG t :=
  div_pos (by positivity) (auxG_den_pos t)

private lemma auxG_lt_one (t : ℝ) : auxG t < 1 := by
  have h54 : 0 < 5 - 4 * Real.cos t := by linarith [Real.cos_le_one t]
  have hdiff : (5 - 4 * Real.cos t) ^ 2 - (2 * Real.sqrt 2 * Real.sin t) ^ 2 = auxW t ^ 2 := by
    rw [auxW_sq_sin, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hlt : 2 * Real.sqrt 2 * Real.sin t < 5 - 4 * Real.cos t := by
    have hw2 : 0 < auxW t ^ 2 := sq_pos_of_pos (auxW_pos t)
    nlinarith [Real.sqrt_nonneg 2]
  rw [auxG, div_lt_one (auxG_den_pos t)]
  linarith [auxW_pos t]

private lemma cosh_neg_log_auxG {t : ℝ} (hsin : 0 < Real.sin t) :
    Real.cosh (-Real.log (auxG t)) = (5 - 4 * Real.cos t) / (2 * Real.sqrt 2 * Real.sin t) := by
  have hg_pos : 0 < auxG t := auxG_pos_of_sin_pos hsin
  rw [Real.cosh_neg, Real.cosh_log hg_pos]
  have hden_pos : 0 < 5 - 4 * Real.cos t + auxW t := auxG_den_pos t
  have hdiff : (5 - 4 * Real.cos t + auxW t) * (5 - 4 * Real.cos t - auxW t) =
      8 * Real.sin t ^ 2 := by
    have h := auxW_sq_sin t
    nlinarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_inv : (auxG t)⁻¹ = (5 - 4 * Real.cos t + auxW t) / (2 * Real.sqrt 2 * Real.sin t) := by
    rw [auxG, inv_div]
  have h_val : auxG t = (5 - 4 * Real.cos t - auxW t) / (2 * Real.sqrt 2 * Real.sin t) := by
    rw [auxG, div_eq_div_iff hden_pos.ne' (by positivity)]
    have hsq : 2 * Real.sqrt 2 * Real.sin t * (2 * Real.sqrt 2 * Real.sin t) =
        8 * Real.sin t ^ 2 := by
      calc 2 * Real.sqrt 2 * Real.sin t * (2 * Real.sqrt 2 * Real.sin t)
          = 4 * Real.sqrt 2 ^ 2 * Real.sin t ^ 2 := by ring
        _ = 8 * Real.sin t ^ 2 := by rw [hs2]; ring
    linarith
  rw [h_inv, h_val]
  have h2s : 2 * Real.sqrt 2 * Real.sin t ≠ 0 := by positivity
  field_simp
  ring

private lemma hasDerivAt_auxW (t : ℝ) :
    HasDerivAt auxW ((20 - 24 * Real.cos t) * Real.sin t / auxW t) t := by
  have hcos : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have hcos2 : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos t * (-Real.sin t)) t := by
    simpa using hcos.fun_pow 2
  have hrad : HasDerivAt (fun x => 24 * Real.cos x ^ 2 - 40 * Real.cos x + 17)
      ((40 - 48 * Real.cos t) * Real.sin t) t := by
    have h1 := ((hcos2.const_mul 24).fun_sub (hcos.const_mul 40)).add_const 17
    convert h1 using 1
    ring
  have hsqrt := hrad.sqrt (auxW_radicand_pos t).ne'
  have h_eq : ((40 - 48 * Real.cos t) * Real.sin t) / (2 * auxW t) =
      (20 - 24 * Real.cos t) * Real.sin t / auxW t := by
    have hw0 : auxW t ≠ 0 := (auxW_pos t).ne'
    field_simp
    ring
  change HasDerivAt (fun x => Real.sqrt (24 * Real.cos x ^ 2 - 40 * Real.cos x + 17)) _ t
  exact hsqrt.congr_deriv h_eq

private lemma hasDerivAt_auxG (t : ℝ) :
    HasDerivAt auxG (2 * Real.sqrt 2 * (5 * Real.cos t - 4) /
      (auxW t * (5 - 4 * Real.cos t + auxW t))) t := by
  have hnum : HasDerivAt (fun x => 2 * Real.sqrt 2 * Real.sin x)
      (2 * Real.sqrt 2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul _
  have hden : HasDerivAt (fun x => 5 - 4 * Real.cos x + auxW x)
      (4 * Real.sin t + (20 - 24 * Real.cos t) * Real.sin t / auxW t) t := by
    have h54 : HasDerivAt (fun x => 5 - 4 * Real.cos x) (4 * Real.sin t) t := by
      have h := (hasDerivAt_const t (5 : ℝ)).fun_sub ((Real.hasDerivAt_cos t).const_mul 4)
      exact h.congr_deriv (by ring)
    exact h54.fun_add (hasDerivAt_auxW t)
  have hdiv := hnum.fun_div hden (auxG_den_pos t).ne'
  have hw0 : auxW t ≠ 0 := (auxW_pos t).ne'
  have hd0 : 5 - 4 * Real.cos t + auxW t ≠ 0 := (auxG_den_pos t).ne'
  have hw2 : auxW t ^ 2 = 24 * Real.cos t ^ 2 - 40 * Real.cos t + 17 := auxW_sq t
  have hs2 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have h_eq : (2 * Real.sqrt 2 * Real.cos t * (5 - 4 * Real.cos t + auxW t) -
        2 * Real.sqrt 2 * Real.sin t * (4 * Real.sin t + (20 - 24 * Real.cos t) * Real.sin t /
          auxW t)) / (5 - 4 * Real.cos t + auxW t) ^ 2 =
      2 * Real.sqrt 2 * (5 * Real.cos t - 4) / (auxW t * (5 - 4 * Real.cos t + auxW t)) := by
    have hnum_id : 2 * Real.sqrt 2 * Real.cos t * (5 - 4 * Real.cos t + auxW t) -
        2 * Real.sqrt 2 * Real.sin t * (4 * Real.sin t + (20 - 24 * Real.cos t) * Real.sin t /
          auxW t) =
        2 * Real.sqrt 2 * (5 * Real.cos t - 4) * (5 - 4 * Real.cos t + auxW t) / auxW t := by
      have hpoly : auxW t * Real.cos t * (5 - 4 * Real.cos t + auxW t) -
          Real.sin t ^ 2 * (4 * auxW t + 20 - 24 * Real.cos t) =
          (5 * Real.cos t - 4) * (5 - 4 * Real.cos t + auxW t) := by
        have h1 : auxW t * Real.cos t * (5 - 4 * Real.cos t + auxW t) =
            5 * auxW t * Real.cos t - 4 * auxW t * Real.cos t ^ 2 +
              Real.cos t * auxW t ^ 2 := by
          ring
        rw [h1, hw2, show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith [hs2]]
        ring
      rw [eq_div_iff hw0]
      calc (2 * Real.sqrt 2 * Real.cos t * (5 - 4 * Real.cos t + auxW t) -
            2 * Real.sqrt 2 * Real.sin t * (4 * Real.sin t + (20 - 24 * Real.cos t) * Real.sin t /
              auxW t)) * auxW t
          = 2 * Real.sqrt 2 * (auxW t * Real.cos t * (5 - 4 * Real.cos t + auxW t) -
              Real.sin t ^ 2 * (4 * auxW t + 20 - 24 * Real.cos t)) := by
            field_simp; ring
        _ = 2 * Real.sqrt 2 * ((5 * Real.cos t - 4) * (5 - 4 * Real.cos t + auxW t)) := by
            rw [hpoly]
        _ = 2 * Real.sqrt 2 * (5 * Real.cos t - 4) * (5 - 4 * Real.cos t + auxW t) := by ring
    rw [hnum_id]
    field_simp
  change HasDerivAt (fun x => 2 * Real.sqrt 2 * Real.sin x / (5 - 4 * Real.cos x + auxW x)) _ t
  exact hdiv.congr_deriv h_eq

private lemma auxG_deriv_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.arcsin (3 / 5)) :
    0 ≤ 2 * Real.sqrt 2 * (5 * Real.cos t - 4) / (auxW t * (5 - 4 * Real.cos t + auxW t)) ∧
    2 * Real.sqrt 2 * (5 * Real.cos t - 4) / (auxW t * (5 - 4 * Real.cos t + auxW t)) ≤
      10 * Real.sqrt 2 / 9 := by
  have hasin_le : Real.arcsin (3 / 5) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hcos_ge : 4 / 5 ≤ Real.cos t := by
    have hcos_arc : Real.cos (Real.arcsin (3 / 5)) = 4 / 5 := by
      rw [Real.cos_arcsin]
      rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← hcos_arc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht1
  have h54 : 0 ≤ 5 * Real.cos t - 4 := by linarith
  have hw_pos : 0 < auxW t := auxW_pos t
  have hd_pos : 0 < 5 - 4 * Real.cos t + auxW t := auxG_den_pos t
  have hden_pos : 0 < auxW t * (5 - 4 * Real.cos t + auxW t) := mul_pos hw_pos hd_pos
  constructor
  · exact div_nonneg (by positivity) hden_pos.le
  · have h54_le_w : 5 * Real.cos t - 4 ≤ auxW t := five_mul_cos_sub_four_le_auxW t
    have h95_le_d : 9 / 5 ≤ 5 - 4 * Real.cos t + auxW t := by linarith
    have hmul : (5 * Real.cos t - 4) * (9 / 5) ≤ auxW t * (5 - 4 * Real.cos t + auxW t) :=
      mul_le_mul h54_le_w h95_le_d (by norm_num) hw_pos.le
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 9)]
    nlinarith [Real.sqrt_nonneg 2]

private noncomputable def auxF (t : ℝ) : ℝ :=
  2 * Real.arctan ((2 * Real.sqrt 2 / 9) * auxG t)

private noncomputable def auxPsi (t : ℝ) : ℝ :=
  (16519 / 200000 : ℝ) * Real.pi - (216519 / 200000 : ℝ) * t + auxF t

private lemma auxPsi_antitone : AntitoneOn auxPsi (Set.Icc 0 (Real.arcsin (3 / 5))) := by
  let g' : ℝ → ℝ := fun t =>
    2 * Real.sqrt 2 * (5 * Real.cos t - 4) / (auxW t * (5 - 4 * Real.cos t + auxW t))
  let psi' : ℝ → ℝ := fun t =>
    2 * ((2 * Real.sqrt 2 / 9) * g' t / (1 + ((2 * Real.sqrt 2 / 9) * auxG t) ^ 2)) -
      216519 / 200000
  have hderiv : ∀ t : ℝ, HasDerivAt auxPsi (psi' t) t := by
    intro t
    have hinner : HasDerivAt (fun x => (2 * Real.sqrt 2 / 9) * auxG x)
        ((2 * Real.sqrt 2 / 9) * g' t) t := (hasDerivAt_auxG t).const_mul _
    have harctan : HasDerivAt (fun x => Real.arctan ((2 * Real.sqrt 2 / 9) * auxG x))
        ((2 * Real.sqrt 2 / 9) * g' t / (1 + ((2 * Real.sqrt 2 / 9) * auxG t) ^ 2)) t := by
      change HasDerivAt (Real.arctan ∘ fun x => (2 * Real.sqrt 2 / 9) * auxG x) _ t
      exact ((Real.hasDerivAt_arctan ((2 * Real.sqrt 2 / 9) * auxG t)).comp t hinner).congr_deriv
        (by ring)
    have hf : HasDerivAt auxF
        (2 * ((2 * Real.sqrt 2 / 9) * g' t / (1 + ((2 * Real.sqrt 2 / 9) * auxG t) ^ 2))) t :=
      harctan.const_mul 2
    have hlin : HasDerivAt (fun x : ℝ => (16519 / 200000 : ℝ) * Real.pi -
        (216519 / 200000 : ℝ) * x) (-(216519 / 200000 : ℝ)) t :=
      ((hasDerivAt_const t ((16519 / 200000 : ℝ) * Real.pi)).fun_sub
        ((hasDerivAt_id t).const_mul (216519 / 200000 : ℝ))).congr_deriv (by ring)
    change HasDerivAt (fun x => (16519 / 200000 : ℝ) * Real.pi -
      (216519 / 200000 : ℝ) * x + auxF x) _ t
    exact (hlin.fun_add hf).congr_deriv (by dsimp [psi']; ring)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).hasDerivWithinAt) ?_
  intro t ht
  have ht_icc : t ∈ Set.Icc 0 (Real.arcsin (3 / 5)) := interior_subset ht
  obtain ⟨hg'_nn, hg'_le⟩ := auxG_deriv_bounds ht_icc.1 ht_icc.2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum_nn : 0 ≤ (2 * Real.sqrt 2 / 9) * g' t := by positivity
  have hdiv_le : (2 * Real.sqrt 2 / 9) * g' t / (1 + ((2 * Real.sqrt 2 / 9) * auxG t) ^ 2) ≤
      (2 * Real.sqrt 2 / 9) * g' t :=
    div_le_self hnum_nn (by linarith [sq_nonneg ((2 * Real.sqrt 2 / 9) * auxG t)])
  have hf'_le : 2 * ((2 * Real.sqrt 2 / 9) * g' t / (1 + ((2 * Real.sqrt 2 / 9) * auxG t) ^ 2)) ≤
      80 / 81 := by
    have h1 : (2 * Real.sqrt 2 / 9) * g' t ≤ (2 * Real.sqrt 2 / 9) * (10 * Real.sqrt 2 / 9) :=
      mul_le_mul_of_nonneg_left hg'_le (by positivity)
    have h2 : 2 * ((2 * Real.sqrt 2 / 9) * (10 * Real.sqrt 2 / 9)) = 80 / 81 := by
      calc 2 * ((2 * Real.sqrt 2 / 9) * (10 * Real.sqrt 2 / 9))
          = 40 * Real.sqrt 2 ^ 2 / 81 := by ring
        _ = 80 / 81 := by rw [hsq2]; ring
    linarith
  dsimp [psi']
  linarith

/-! ### Taylor polynomial bounds on `arctan` and endpoint verification at `arcsin (3 / 5)` -/

private lemma arctan_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let h : ℝ → ℝ := fun u => Real.arctan u - (u - u ^ 3 / 3 + u ^ 5 / 5)
  let h' : ℝ → ℝ := fun u => -(u ^ 6 / (1 + u ^ 2))
  have hderiv : ∀ u : ℝ, HasDerivAt h (h' u) u := by
    intro u
    have hp : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5) (1 - u ^ 2 + u ^ 4) u := by
      have h1 := ((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).div_const 3)).fun_add
        ((hasDerivAt_pow 5 u).div_const 5)
      exact h1.congr_deriv (by ring)
    have hd := (Real.hasDerivAt_arctan u).fun_sub hp
    change HasDerivAt (fun v => Real.arctan v - (v - v ^ 3 / 3 + v ^ 5 / 5)) _ u
    refine hd.congr_deriv ?_
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    dsimp [h']
    field_simp
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).hasDerivWithinAt) ?_
    intro u _
    dsimp [h']
    have hpow : 0 ≤ u ^ 6 := by
      have : u ^ 6 = (u ^ 3) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hdiv : 0 ≤ u ^ 6 / (1 + u ^ 2) := div_nonneg hpow (by positivity)
    linarith
  have hle := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hle
  dsimp [h] at hle
  linarith

private lemma poly7_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let h : ℝ → ℝ := fun u => (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7) - Real.arctan u
  let h' : ℝ → ℝ := fun u => -(u ^ 8 / (1 + u ^ 2))
  have hderiv : ∀ u : ℝ, HasDerivAt h (h' u) u := by
    intro u
    have hp : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := by
      have h1 := (((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).div_const 3)).fun_add
        ((hasDerivAt_pow 5 u).div_const 5)).fun_sub ((hasDerivAt_pow 7 u).div_const 7)
      exact h1.congr_deriv (by ring)
    have hd := hp.fun_sub (Real.hasDerivAt_arctan u)
    change HasDerivAt (fun v => (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7) - Real.arctan v) _ u
    refine hd.congr_deriv ?_
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    dsimp [h']
    field_simp
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).hasDerivWithinAt) ?_
    intro u _
    dsimp [h']
    have hpow : 0 ≤ u ^ 8 := by
      have : u ^ 8 = (u ^ 4) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hdiv : 0 ≤ u ^ 8 / (1 + u ^ 2) := div_nonneg hpow (by positivity)
    linarith
  have hle := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hle
  dsimp [h] at hle
  linarith

private lemma arcsin_three_fifths_eq : Real.arcsin (3 / 5) = 2 * Real.arctan (1 / 3) := by
  set a : ℝ := Real.arctan (1 / 3)
  have ha0 : 0 < a := Real.arctan_pos.mpr (by norm_num)
  have ha_lt : a < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have hsin_2a : Real.sin (2 * a) = 3 / 5 := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq10 : Real.sqrt (1 + (1 / 3 : ℝ) ^ 2) ^ 2 = 10 / 9 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hpos10 : 0 < Real.sqrt (1 + (1 / 3 : ℝ) ^ 2) := by positivity
    calc 2 * ((1 / 3 : ℝ) / Real.sqrt (1 + (1 / 3 : ℝ) ^ 2)) *
          (1 / Real.sqrt (1 + (1 / 3 : ℝ) ^ 2))
        = (2 / 3) / (Real.sqrt (1 + (1 / 3 : ℝ) ^ 2) ^ 2) := by ring
      _ = (2 / 3) / (10 / 9) := by rw [hsq10]
      _ = 3 / 5 := by norm_num
  rw [← hsin_2a, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma auxPsi_endpoint_pos : 0 < auxPsi (Real.arcsin (3 / 5)) := by
  set t0 : ℝ := Real.arcsin (3 / 5)
  have hsin0 : Real.sin t0 = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos0 : Real.cos t0 = 4 / 5 := by
    rw [Real.cos_arcsin]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hw0 : auxW t0 = 3 / 5 := by
    rw [auxW, hcos0]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hg0 : auxG t0 = Real.sqrt 2 / 2 := by
    rw [auxG, hsin0, hcos0, hw0]
    ring
  have hf0 : auxF t0 = 2 * Real.arctan (2 / 9) := by
    rw [auxF, hg0]
    congr 2
    calc (2 * Real.sqrt 2 / 9) * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 9 := by ring
      _ = 2 / 9 := by rw [Real.sq_sqrt (by norm_num)]
  have ht0_eq : t0 = 2 * Real.arctan (1 / 3) := arcsin_three_fifths_eq
  have hub : Real.arctan (1 / 3) ≤ 1 / 3 - (1 / 3) ^ 3 / 3 + (1 / 3) ^ 5 / 5 :=
    arctan_le_poly5 (by norm_num)
  have hlb : 2 / 9 - (2 / 9) ^ 3 / 3 + (2 / 9) ^ 5 / 5 - (2 / 9) ^ 7 / 7 ≤
      Real.arctan (2 / 9) :=
    poly7_le_arctan (by norm_num)
  have hpi := Real.pi_gt_d6
  rw [auxPsi, hf0, ht0_eq]
  linarith

/-! ### Theorem 5 (`thm:Omega2`, `Manuscript.tex:303–334`) -/

/-- Sharp constant bound for Theorem 5 (`Manuscript.tex:303–334`): for every `z ∈ Ω₂` and
`z' ∈ orbit z`, `γ(z') ≤ (216519 / 100000) * γ(z)`. -/
theorem theorem5_Omega2_sharp {z z' : UpperHalfPlane} (hz : z ∈ Omega2) (hz' : z' ∈ orbit z) :
    gamma z' ≤ (216519 / 100000 : ℝ) * gamma z := by
  have hz_sig : z ∈ Sigma := hz.1
  have hz'_sig : z' ∈ Sigma := orbit_subset_sigma hz_sig hz'
  by_cases hγ_ge : Real.pi / 2 ≤ gamma z
  · have hlt : gamma z' < Real.pi := gamma_lt_pi z'
    linarith [Real.pi_pos]
  · push Not at hγ_ge
    set t : ℝ := Real.pi - 2 * gamma z with ht_def
    have hγ_lo : Real.pi / 3 ≤ gamma z := pi_div_three_le_gamma_of_mem_sigma hz_sig
    have hγ_pos : 0 < gamma z := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 3) hγ_lo
    have ht_pos : 0 < t := by linarith
    have ht_le_pi3 : t ≤ Real.pi / 3 := by linarith
    have hsin_γ : 0 < Real.sin (gamma z) := Real.sin_pos_of_pos_of_lt_pi hγ_pos (gamma_lt_pi z)
    have hcos_γ : 0 < Real.cos (gamma z) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ_ge⟩
    set s : ℝ := z.im - z.re * (1 - z.re) / z.im with hs_def
    have hs_eq : s = Real.cos (gamma z) / Real.sin (gamma z) := (cot_gamma z).symm
    have hs_pos : 0 < s := by rw [hs_eq]; exact div_pos hcos_γ hsin_γ
    have hs_le : s ≤ 1 / 3 := by
      have hz_re0 : 0 ≤ z.re := re_nonneg_of_mem_sigma hz_sig
      have hz_re12 : z.re ≤ 1 / 2 := hz_sig.1
      have hz_im35 : z.im ≤ 3 / 5 := hz.2.1
      have hD : 0 ≤ 2 * z.re - z.re ^ 2 - z.im ^ 2 := by
        have h1 := hz_sig.2
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq] at h1
        linarith
      have hnum : z.im ^ 2 - z.re * (1 - z.re) ≤ z.im / 3 := by
        by_cases hxy : z.re < z.im / 3
        · linarith
        · push Not at hxy
          have h1 : (z.re - z.im / 3) * (1 - z.re - z.im / 3) ≥ 0 := by
            have ha : 0 ≤ z.re - z.im / 3 := by linarith
            have hb : 0 ≤ 1 - z.re - z.im / 3 := by linarith
            exact mul_nonneg ha hb
          have h2 : 0 ≤ (2 / 9 : ℝ) * z.im * (3 - 5 * z.im) := by
            have := z.im_pos
            nlinarith
          nlinarith
      rw [hs_def]
      have hy : 0 < z.im := z.im_pos
      have hy0 : z.im ≠ 0 := z.im_ne_zero
      have hmul : z.im - z.re * (1 - z.re) / z.im =
          (z.im ^ 2 - z.re * (1 - z.re)) / z.im := by
        field_simp
      rw [hmul, div_le_iff₀ hy]
      linarith
    have hsin_t : Real.sin t = 2 * s / (1 + s ^ 2) := by
      have ht2 : t / 2 = Real.pi / 2 - gamma z := by rw [ht_def]; ring
      have h1 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        simpa [two_mul] using Real.sin_two_mul (t / 2)
      rw [h1, ht2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hs_eq]
      have hsc := Real.sin_sq_add_cos_sq (gamma z)
      have hs0 : Real.sin (gamma z) ≠ 0 := hsin_γ.ne'
      field_simp
      rw [hsc]
    have ht_le_arc : t ≤ Real.arcsin (3 / 5) := by
      have hsin_le : Real.sin t ≤ 3 / 5 := by
        rw [hsin_t, div_le_iff₀ (by positivity)]
        have hfac : 0 ≤ (1 - 3 * s) * (3 - s) := by nlinarith
        linarith
      have hle_pi2 : t ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      rw [← Real.arcsin_sin (by linarith [Real.pi_pos]) hle_pi2]
      exact Real.arcsin_le_arcsin hsin_le
    have hsin_t_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have hcosh_le :
        Real.cosh (dist z omega1) ≤ (5 - 4 * Real.cos t) / (2 * Real.sqrt 2 * Real.sin t) := by
      have hid_trig : (1 + 9 * s ^ 2) / (4 * Real.sqrt 2 * s) =
          (5 - 4 * Real.cos t) / (2 * Real.sqrt 2 * Real.sin t) := by
        have ht2 : t / 2 = Real.pi / 2 - gamma z := by rw [ht_def]; ring
        have hcos_t : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
          simpa [two_mul] using Real.cos_two_mul' (t / 2)
        have hsin_t2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
          simpa [two_mul] using Real.sin_two_mul (t / 2)
        have hsc := Real.sin_sq_add_cos_sq (gamma z)
        have hs0 : Real.sin (gamma z) ≠ 0 := hsin_γ.ne'
        have hc0 : Real.cos (gamma z) ≠ 0 := hcos_γ.ne'
        have hs20 : Real.sqrt 2 ≠ 0 := by positivity
        have h1 : 1 + 9 * s ^ 2 =
            (Real.sin (gamma z) ^ 2 + 9 * Real.cos (gamma z) ^ 2) / Real.sin (gamma z) ^ 2 := by
          rw [hs_eq]; field_simp
        have h5 : 5 - 4 * Real.cos t =
            Real.sin (gamma z) ^ 2 + 9 * Real.cos (gamma z) ^ 2 := by
          rw [hcos_t, ht2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
          linarith [hsc]
        rw [h1, h5, hsin_t2, ht2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hs_eq]
        field_simp
        norm_num
      rw [← hid_trig, UpperHalfPlane.cosh_dist']
      simp only [omega1_re, omega1_im]
      have hy : 0 < z.im := z.im_pos
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hden1 : 0 < 2 * z.im * (Real.sqrt 2 / 3) := by positivity
      have hden2 : 0 < 4 * Real.sqrt 2 * s := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hleft :
          ((z.re - 1 / 3) ^ 2 + z.im ^ 2 + (Real.sqrt 2 / 3) ^ 2) * (4 * Real.sqrt 2 * s) =
            2 / 3 * Real.sqrt 2 * (6 * s * ((z.re - 1 / 3) ^ 2 + z.im ^ 2 + 2 / 9)) := by
        rw [div_pow, hsq2]; ring
      have hright : (1 + 9 * s ^ 2) * (2 * z.im * (Real.sqrt 2 / 3)) =
          2 / 3 * Real.sqrt 2 * (z.im * (1 + 9 * s ^ 2)) := by
        ring
      rw [hleft, hright]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hy0 : z.im ≠ 0 := z.im_ne_zero
      have hpoly :
          z.im * (z.im * (1 + 9 * s ^ 2) - 6 * s * ((z.re - 1 / 3) ^ 2 + z.im ^ 2 + 2 / 9)) =
            (z.re ^ 2 - 2 * z.re + z.im ^ 2) * (3 * z.re ^ 2 - 2 * z.re + 3 * z.im ^ 2 - 1) := by
        rw [hs_def]
        field_simp
        ring
      have hfac1 : z.re ^ 2 - 2 * z.re + z.im ^ 2 ≤ 0 := by
        have h1 := hz_sig.2
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq] at h1
        linarith
      have hfac2 : 3 * z.re ^ 2 - 2 * z.re + 3 * z.im ^ 2 - 1 ≤ 0 := by
        have hz_re12 : z.re ≤ 1 / 2 := hz_sig.1
        have hz_im35 : z.im ≤ 3 / 5 := hz.2.1
        by_cases hx14 : z.re ≤ 1 / 4
        · linarith
        · push Not at hx14
          have hx_prod : (3 * z.re - 1 / 2) * (z.re - 1 / 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          have hy_bd : 3 * z.im ^ 2 - 5 / 4 ≤ 0 := by nlinarith [z.im_pos]
          linarith
      have hprod_nn : 0 ≤ z.im *
          (z.im * (1 + 9 * s ^ 2) - 6 * s * ((z.re - 1 / 3) ^ 2 + z.im ^ 2 + 2 / 9)) := by
        rw [hpoly]
        exact mul_nonneg_of_nonpos_of_nonpos hfac1 hfac2
      have hsub_nn : 0 ≤ z.im * (1 + 9 * s ^ 2) -
          6 * s * ((z.re - 1 / 3) ^ 2 + z.im ^ 2 + 2 / 9) :=
        nonneg_of_mul_nonneg_right hprod_nn hy
      linarith
    have hr_le : orbitMinDist z ≤ -Real.log (auxG t) := by
      have hg_lt1 : auxG t < 1 := auxG_lt_one t
      have hr0_pos : 0 < -Real.log (auxG t) :=
        neg_pos.mpr (Real.log_neg (auxG_pos_of_sin_pos hsin_t_pos) hg_lt1)
      have hcosh_r : Real.cosh (orbitMinDist z) ≤ Real.cosh (-Real.log (auxG t)) := by
        calc Real.cosh (orbitMinDist z)
            ≤ Real.cosh (dist z omega1) := by
              rw [Real.cosh_le_cosh, abs_of_nonneg (orbitMinDist_nonneg z),
                abs_of_nonneg (dist_nonneg (x := z) (y := omega1))]
              exact orbitMinDist_le_omega1 z
          _ ≤ (5 - 4 * Real.cos t) / (2 * Real.sqrt 2 * Real.sin t) := hcosh_le
          _ = Real.cosh (-Real.log (auxG t)) := (cosh_neg_log_auxG hsin_t_pos).symm
      rw [Real.cosh_le_cosh, abs_of_nonneg (orbitMinDist_nonneg z),
        abs_of_nonneg hr0_pos.le] at hcosh_r
      exact hcosh_r
    have hg_le_exp : auxG t ≤ Real.exp (-orbitMinDist z) := by
      have h := Real.exp_le_exp.mpr (neg_le_neg hr_le)
      rw [neg_neg, Real.exp_log (auxG_pos_of_sin_pos hsin_t_pos)] at h
      exact h
    obtain ⟨k, hk, hk_dist⟩ := exists_omega_dist_le hz_sig hz'
    have hy_min : (Real.sqrt 2 / 9) * Real.exp (-orbitMinDist z) ≤ z'.im :=
      im_ge_of_dist_le_omega (orbitMinDist_nonneg z) hk hk_dist
    have hγ'_ub : gamma z' ≤ Real.pi - auxF t := by
      have h1 := gamma_le_pi_sub_two_arctan hz'_sig (orbitMinDist_nonneg z) hy_min
      have h2 : Real.arctan ((2 * Real.sqrt 2 / 9) * auxG t) ≤
          Real.arctan ((2 * Real.sqrt 2 / 9) * Real.exp (-orbitMinDist z)) :=
        Real.arctan_mono (mul_le_mul_of_nonneg_left hg_le_exp (by positivity))
      rw [auxF]
      linarith
    have hpsi_ge : 0 < auxPsi t :=
      lt_of_lt_of_le auxPsi_endpoint_pos
        (auxPsi_antitone ⟨ht_pos.le, ht_le_arc⟩
          ⟨(Real.arcsin_nonneg.mpr (by norm_num)).trans_eq rfl, le_rfl⟩ ht_le_arc)
    have hγ_t : gamma z = (Real.pi - t) / 2 := by rw [ht_def]; ring
    rw [hγ_t]
    dsimp [auxPsi] at hpsi_ge
    linarith

/-- Theorem 5 (`\label{thm:Omega2}`, `Manuscript.tex:303–334` and `343`): for every `z ∈ Ω₂` and
`z' ∈ orbit z`, `γ(z') < 2.1652 * γ(z)`. -/
theorem theorem5_Omega2 {z z' : UpperHalfPlane} (hz : z ∈ Omega2) (hz' : z' ∈ orbit z) :
    gamma z' < (21652 / 10000 : ℝ) * gamma z := by
  have hle := theorem5_Omega2_sharp hz hz'
  have hγ_pos : 0 < gamma z :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 3)
      (pi_div_three_le_gamma_of_mem_sigma hz.1)
  have hlt : (216519 / 100000 : ℝ) * gamma z < (21652 / 10000 : ℝ) * gamma z := by nlinarith
  exact lt_of_le_of_lt hle hlt

/-- Existential formulation of Theorem 5 (`\label{thm:Omega2}`, `Manuscript.tex:303–305`):
there exists a uniform constant `c < 2.1652` such that `γ(z') ≤ γ(z) * c` for all `z ∈ Ω₂` and
`z' ∈ orbit z`. -/
theorem theorem5_Omega2_exists :
    ∃ c : ℝ, c < 21652 / 10000 ∧
      ∀ {z z' : UpperHalfPlane}, z ∈ Omega2 → z' ∈ orbit z → gamma z' ≤ gamma z * c := by
  refine ⟨216519 / 100000, by norm_num, fun hz hz' => ?_⟩
  rw [mul_comm]
  exact theorem5_Omega2_sharp hz hz'

end Papers.arxiv_2505_03749
