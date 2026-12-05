module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Maronikolakis, "Simultaneous
   Approximation by Finite Blaschke Products and Bounded Universal Functions", arXiv:2511.06543,
   https://arxiv.org/abs/2511.06543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06543.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# The Rudin–Carleson Extension Theorem and Boundary Peak Functions

Boundary peak functions in the disc algebra $A(\mathbb{D})$ (`Complex.DiskAlgebra`) associated to
compact subsets $K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$, Bishop's
inductive extension construction on the closed unit disc $\overline{B(0, 1)}$, a concrete
counterexample to the unguarded statement of the Rudin–Carleson theorem lacking the boundary range
condition $\varphi(K) \subseteq T$, and the repaired Rudin–Carleson theorem for arbitrary planar
targets $T \subseteq \mathbb{C}$ homeomorphic to $\overline{B(0, 1)}$ via Carathéodory's Jordan
domain theorem, formalizing Lemma 2.5 and the Rudin–Carleson Theorem in Konstantinos Maronikolakis,
*Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*
(`Blaschke.tex`).

## Main declarations

- **Boundary peak functions in $A(\mathbb{D})$**:
  - `Papers.arxiv_2511_06543.exists_diskAlgebra_peak_norm_le_one_of_hausdorffMeasure_zero`:
    constructs $h \in A(\mathbb{D})$ equal to $1$ on $K$, of modulus at most $1$ and nonnegative
    real part on $\overline{B(0, 1)}$, with $|\mathrm{Im}(h)| < \varepsilon$ everywhere and
    $|h| < \varepsilon$ outside an open neighborhood $U \supseteq K$.
  - `Papers.arxiv_2511_06543.exists_diskAlgebra_peak_of_hausdorffMeasure_zero`: exact
    four-conjunct specialization matching the source lemma.
- **Rudin–Carleson extension on $\overline{B(0, 1)}$ and general closed Jordan discs**:
  - `Papers.arxiv_2511_06543.exists_diskAlgebra_extension_closedBall`: norm-preserving extension
    of any $\varphi \in BC(K)$ (`unitBallContinuousOn K`) to $f \in A(\mathbb{D})$ with
    $\|f\| \le 1$.
  - `Papers.arxiv_2511_06543.not_rudin_carleson_without_mapsTo`: refutation of the unguarded
    Rudin–Carleson statement when $\varphi(K) \subseteq T$ is omitted.
  - `Papers.arxiv_2511_06543.exists_diskAlgebra_extension_of_homeomorph_closedBall`: repaired
    Rudin–Carleson extension from $K$ to $\overline{B(0, 1)}$ taking values in
    $T \simeq_{\mathrm{top}} \overline{B(0, 1)}$ whenever $\varphi(K) \subseteq T$.

## Source correspondence

- `Blaschke.tex`:
  - Named theorem `Rudin-Carleson Theorem` (`\label{rcthm}`, `lines 149–152`):
    `exists_diskAlgebra_extension_closedBall`,
    `exists_diskAlgebra_extension_of_homeomorph_closedBall`,
    `not_rudin_carleson_without_mapsTo`.
  - Section 2.3 (`\label{RCri}`, `lines 221–275`):
    `exists_diskAlgebra_peak_norm_le_one_of_hausdorffMeasure_zero`,
    `exists_diskAlgebra_peak_of_hausdorffMeasure_zero`.

## Formalization Notes

- **Errata #1 (`\label{rcthm}`, `Blaschke.tex` lines 149–151)**: The paper states the Rudin–Carleson
  theorem for an arbitrary continuous $\varphi \in C(K)$ and $T \subseteq \mathbb{C}$ homeomorphic
  to $\overline{\mathbb{D}}$, asserting the existence of $f \in A(\mathbb{D})$ with $f \equiv
  \varphi$ on $K$ and $f(\overline{\mathbb{D}}) \subseteq T$, without requiring $\varphi(K)
  \subseteq T$. Because $K \subseteq \mathbb{T} \subseteq \overline{\mathbb{D}}$, any extension
  $f \in A(\mathbb{D})$ with $f(\overline{\mathbb{D}}) \subseteq T$ necessarily satisfies
  $\varphi(z) = f(z) \in T$ for all $z \in K$. Taking $K = \{1\}$, $T = \overline{\mathbb{D}}$, and
  $\varphi \equiv 2$ refutes the unguarded statement (`not_rudin_carleson_without_mapsTo`).
  Restoring the necessary boundary range condition `∀ z : K, φ z ∈ T` yields the valid theorem
  (`exists_diskAlgebra_extension_of_homeomorph_closedBall`).
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Rotated angular parameterization helpers -/

section AngularHelpers

private lemma mul_exp_ofReal_mul_I_eq {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Icc 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Ioo 0 (2 * Real.pi))
    (heq : ζ₀ * exp ((θ₁ : ℂ) * I) = ζ₀ * exp ((θ₂ : ℂ) * I)) : θ₁ = θ₂ := by
  have hexp : circleMap 0 1 θ₁ = circleMap 0 1 θ₂ := by
    simpa [circleMap] using mul_left_cancel₀ hζ₀ heq
  obtain ⟨n, hn⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).mp hexp
  replace hn : θ₁ = θ₂ + n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
  have hn0 : n = 0 := by
    have hlo : (-1 : ℝ) < n := lt_of_not_ge fun h ↦ by
      have : (n : ℝ) * (2 * Real.pi) ≤ (-1 : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h Real.two_pi_pos.le
      linarith [Real.pi_pos, h₁.1, h₂.2]
    have hhi : (n : ℝ) < 1 := lt_of_not_ge fun h ↦ by
      have : (1 : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h Real.two_pi_pos.le
      linarith [Real.pi_pos, h₁.2, h₂.1]
    have : -1 < n := by exact_mod_cast hlo
    have : n < 1 := by exact_mod_cast hhi
    omega
  subst hn0; simpa using hn

private lemma exists_rotated_openArcs {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ζ₀ : ℂ) (M : ℕ) (a b : Fin M → ℝ),
      ζ₀ ∈ sphere (0 : ℂ) 1 ∧ ζ₀ ≠ 0 ∧
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 2 * Real.pi) ∧
      (∀ i j, i < j → b i < a j) ∧
      ∑ i, (b i - a i) < δ ∧
      K ⊆ ⋃ i : Fin M, (fun θ : ℝ ↦ ζ₀ * exp ((θ : ℂ) * I)) '' Ioo (a i) (b i) := by
  obtain ⟨ζ₀, hζ₀_sph, hζ₀_notMem⟩ := exists_notMem_of_hausdorffMeasure_zero hK_sub hK_null
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_sph
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (hζ₀_norm ▸ one_ne_zero)
  let rot : ℂ → ℂ := fun z ↦ ζ₀⁻¹ * z
  have hrot_isom : Isometry rot := fun z₁ z₂ ↦ by
    simp [rot, edist_dist, dist_eq_norm, ← mul_sub, norm_inv, hζ₀_norm]
  let K' : Set ℂ := rot '' K
  have hK'_sub : K' ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hζ₀_norm, inv_one, one_mul]
    exact mem_sphere_zero_iff_norm.mp (hK_sub hz)
  have hK'_comp : IsCompact K' := hK_comp.image hrot_isom.continuous
  have hK'_null : μH[1] K' = 0 := by
    rw [hrot_isom.hausdorffMeasure_image (Or.inl zero_le_one), hK_null]
  have h1_notMem : (1 : ℂ) ∉ K' := by
    rintro ⟨z, hz, hrot_eq⟩
    dsimp only [rot] at hrot_eq
    have hzeq : z = ζ₀ := by
      calc z = ζ₀ * (ζ₀⁻¹ * z) := by rw [← mul_assoc, mul_inv_cancel₀ hζ₀_ne, one_mul]
        _ = ζ₀ := by rw [hrot_eq, mul_one]
    exact hζ₀_notMem (hzeq ▸ hz)
  obtain ⟨M, a, b, hab_bounds, hab_ord, hsum, hK'_cov⟩ :=
    exists_disjoint_openArcs_of_hausdorffMeasure_zero hK'_sub hK'_comp hK'_null h1_notMem hδ
  refine ⟨ζ₀, M, a, b, hζ₀_sph, hζ₀_ne, hab_bounds, hab_ord, hsum, fun z hz ↦ ?_⟩
  obtain ⟨i, θ, hθ, hθ_eq⟩ := mem_iUnion.mp (hK'_cov ⟨z, hz, rfl⟩)
  refine mem_iUnion.mpr ⟨i, θ, hθ, ?_⟩
  dsimp only [rot] at hθ_eq ⊢
  rw [hθ_eq, ← mul_assoc, mul_inv_cancel₀ hζ₀_ne, one_mul]

end AngularHelpers

/-! ### Boundary peak functions in $A(\mathbb{D})$ -/

section PeakFunction

private lemma exists_continuous_bump_circleAverage_lt {K V : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hV_open : IsOpen V) (hKV : K ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℂ → ℝ, Continuous ψ ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
      (∀ z ∈ K, ψ z = 1) ∧ (∀ z, z ∉ V → ψ z = 0) ∧
      Real.circleAverage ψ 0 1 < δ := by
  obtain ⟨ζ₀, M, a, b, hζ₀_sph, hζ₀_ne, hab, _, hsum, hK_cov⟩ :=
    exists_rotated_openArcs hK_sub hK_comp hK_null (mul_pos Real.two_pi_pos hδ)
  let C : Fin M → Set ℂ := fun i ↦
    (fun θ : ℝ ↦ ζ₀ * exp ((θ : ℂ) * I)) '' (Icc 0 (a i) ∪ Icc (b i) (2 * Real.pi))
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    ((isCompact_Icc.union isCompact_Icc).image (by fun_prop)).isClosed
  let G : Set ℂ := V ∩ ⋃ i : Fin M, (C i)ᶜ
  have hG_open : IsOpen G := hV_open.inter (isOpen_iUnion fun i ↦ (hC_closed i).isOpen_compl)
  have hKG : K ⊆ G := fun z hz ↦ by
    refine ⟨hKV hz, ?_⟩
    obtain ⟨i, θ, hθ, rfl⟩ := mem_iUnion.mp (hK_cov hz)
    refine mem_iUnion.mpr ⟨i, fun ⟨θ', hθ', heq⟩ ↦ ?_⟩
    have hθ'_Icc : θ' ∈ Icc 0 (2 * Real.pi) := hθ'.elim
      (fun h ↦ ⟨h.1, (h.2.trans (hab i).2.1.le).trans (hab i).2.2.le⟩)
      (fun h ↦ ⟨((hab i).1.le.trans (hab i).2.1.le).trans h.1, h.2⟩)
    have heq_θ := mul_exp_ofReal_mul_I_eq hζ₀_ne hθ'_Icc
      ⟨(hab i).1.trans hθ.1, hθ.2.trans (hab i).2.2⟩ heq
    subst heq_θ; rcases hθ' with h | h <;> linarith [hθ.1, hθ.2, h.1, h.2]
  obtain ⟨ψ, hψ0, hψ1, hψ_mem⟩ := exists_continuous_zero_one_of_isClosed
    hG_open.isClosed_compl hK_comp.isClosed (disjoint_compl_left_iff_subset.mpr hKG)
  refine ⟨ψ, ψ.continuous, fun z ↦ hψ_mem z, fun z hz ↦ hψ1 hz,
    fun z hzV ↦ hψ0 fun hzG ↦ hzV hzG.1, ?_⟩
  obtain ⟨θ₀, _, hθ₀_eq⟩ := (image_circleMap_Ioc 0 1).symm.subset (by simpa using hζ₀_sph)
  let Φ : ℝ → ℝ := fun θ ↦ ψ (circleMap 0 1 θ)
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := (periodic_circleMap 0 1).comp ψ
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (ζ₀ * exp ((θ : ℂ) * I)) := by
    have h1 := (hΦ_per.intervalIntegral_add_eq θ₀ 0).symm
    rw [zero_add] at h1
    have h2 := intervalIntegral.integral_comp_add_right Φ θ₀ (a := 0) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) θ₀] at h2
    refine (h1.trans h2.symm).trans (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    dsimp only [Φ]
    rw [← hθ₀_eq]
    simp only [circleMap, zero_add, ofReal_add, add_mul, Complex.exp_add]
    congr 1; ring
  let ind : Fin M → ℝ → ℝ := fun i ↦ (Icc (a i) (b i)).indicator fun _ ↦ 1
  have hind_int : ∀ i, IntervalIntegrable (ind i) volume 0 (2 * Real.pi) := fun i ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
  have hind_val : ∀ i, ∫ θ in (0 : ℝ)..(2 * Real.pi), ind i θ = b i - a i := fun i ↦ by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have hinter : Icc (a i) (b i) ∩ Ioc 0 (2 * Real.pi) = Icc (a i) (b i) :=
      inter_eq_left.mpr fun θ hθ ↦ ⟨(hab i).1.trans_le hθ.1, (hθ.2.trans (hab i).2.2.le)⟩
    rw [hinter, setIntegral_const, Real.volume_real_Icc_of_le (hab i).2.1.le, smul_eq_mul, mul_one]
  have hpt_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ψ (ζ₀ * exp ((θ : ℂ) * I)) ≤ ∑ i : Fin M, ind i θ := fun θ hθ ↦ by
    by_cases hG : ζ₀ * exp ((θ : ℂ) * I) ∈ G
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hG.2
      have hθ_Ioo : θ ∈ Ioo (a i) (b i) := by
        by_contra hnot; refine hi ⟨θ, ?_, rfl⟩
        exact if hle : θ ≤ a i then Or.inl ⟨hθ.1, hle⟩
          else Or.inr ⟨le_of_not_gt fun hlt ↦ hnot ⟨lt_of_not_ge hle, hlt⟩, hθ.2⟩
      have hi1 : ind i θ = 1 := Set.indicator_of_mem (Ioo_subset_Icc_self hθ_Ioo) _
      exact ((hψ_mem _).2.trans_eq hi1.symm).trans (Finset.single_le_sum (f := fun j ↦ ind j θ)
        (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ) (Finset.mem_univ i))
    · rw [hψ0 hG]; exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ
  have hψ_exp_cont : Continuous (fun θ : ℝ ↦ ψ (ζ₀ * exp ((θ : ℂ) * I))) :=
    ψ.continuous.comp (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hsum_int : IntervalIntegrable (fun θ ↦ ∑ i : Fin M, ind i θ) volume 0 (2 * Real.pi) :=
    (IntervalIntegrable.sum Finset.univ fun i _ ↦ hind_int i).congr fun θ _ ↦
      Finset.sum_apply θ Finset.univ ind
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (ζ₀ * exp ((θ : ℂ) * I)) ≤
      ∑ i : Fin M, (b i - a i) :=
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hψ_exp_cont.intervalIntegrable _ _)
      hsum_int hpt_le).trans_eq ((intervalIntegral.integral_finsetSum fun i _ ↦ hind_int i).trans
        (Finset.sum_congr rfl fun i _ ↦ hind_val i))
  rw [Real.circleAverage_def, smul_eq_mul, hshift]
  exact ((mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans_lt
    (mul_lt_mul_of_pos_left hsum (inv_pos.mpr Real.two_pi_pos))).trans_eq
    (inv_mul_cancel_left₀ Real.two_pi_pos.ne' δ)

private lemma exists_dilated_herglotz_term {K V : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_null : μH[1] K = 0) (hV_open : IsOpen V) (hKV : K ⊆ V)
    {δ r_lo : ℝ} (hδ : 0 < δ) (hr_lo1 : r_lo < 1) :
    ∃ (r : ℝ) (F : ℂ → ℂ),
      r ∈ Ioo r_lo 1 ∧
      DifferentiableOn ℂ F (ball (0 : ℂ) r⁻¹) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (F z).re) ∧
      (∀ z ∈ K, 1 / 2 < (F z).re) ∧
      ∀ {c : ℝ} {z : ℂ}, 0 < c → z ∈ closedBall (0 : ℂ) 1 → 1 - r ≤ c / 2 →
        (∀ ζ ∈ V, c ≤ ‖ζ - z‖) → ‖F z‖ ≤ (4 / c) * δ := by
  obtain ⟨ψ, hψ_cont, hψ_bounds, hψ_K, hψ_off, hψ_avg⟩ :=
    exists_continuous_bump_circleAverage_lt hK_sub hK_comp hK_null hV_open hKV hδ
  let Ω : Set ℂ := {ζ : ℂ | 3 / 4 < ψ ζ}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hψ_cont
  have hKΩ : K ⊆ Ω := fun z hz ↦ by dsimp only [Ω]; rw [Set.mem_ofPred_eq, hψ_K z hz]; norm_num
  have hsph_comp : IsCompact (sphere (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  let S_bad : Set ℂ := (sphere (0 : ℂ) 1 \ Ω) ∪ {(2 : ℂ)}
  have hS_comp : IsCompact S_bad := (hsph_comp.diff hΩ_open).union isCompact_singleton
  have hS_ne : S_bad.Nonempty := ⟨2, Or.inr rfl⟩
  obtain ⟨z_min, hz_min_K, hz_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_infDist_pt S_bad).continuousOn
  let η : ℝ := infDist z_min S_bad
  have hη_pos : 0 < η := by
    rw [← hS_comp.isClosed.notMem_iff_infDist_pos hS_ne]
    rintro (⟨_, hzΩ⟩ | rfl)
    · exact hzΩ (hKΩ hz_min_K)
    · have h1 := mem_sphere_zero_iff_norm.mp (hK_sub hz_min_K)
      rw [Complex.norm_ofNat] at h1; norm_num at h1
  have hη_le : ∀ z ∈ K, ∀ ζ ∈ sphere (0 : ℂ) 1 \ Ω, η ≤ ‖ζ - z‖ := fun z hz ζ hζ ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact (hz_min hz).trans (infDist_le_dist_of_mem (Or.inl hζ))
  have hη2_pos : 0 < η ^ 2 / 36 := div_pos (sq_pos_of_pos hη_pos) (by norm_num)
  let r_thr : ℝ := max (max r_lo (1 / 2)) (max (1 - η / 2) (1 - η ^ 2 / 36))
  have hr_thr_lt : r_thr < 1 :=
    max_lt (max_lt hr_lo1 (by norm_num)) (max_lt (by linarith) (by linarith))
  let r : ℝ := (r_thr + 1) / 2
  have hr_gt : r_thr < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num)
    ((le_max_right r_lo (1 / 2)).trans ((le_max_left _ _).trans hr_gt.le))
  have hr_lo : r_lo < r :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hr_gt
  have hr_η1 : 1 - r ≤ η / 2 := by
    have : 1 - η / 2 < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr_gt
    linarith
  have hr_η2 : 1 - r < η ^ 2 / 36 := by
    have : 1 - η ^ 2 / 36 < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr_gt
    linarith
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by
    have : r ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hr_pos.le hr_lt.le 2
    linarith
  let F : ℂ → ℂ := fun z ↦
    Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 ((r : ℂ) * z) ζ • (ψ ζ : ℂ)) 0 1
  have hψ_ci : CircleIntegrable ψ 0 1 := hψ_cont.continuousOn.circleIntegrable zero_le_one
  have hψC_ci : CircleIntegrable (fun ζ ↦ (ψ ζ : ℂ)) 0 1 :=
    (continuous_ofReal.comp hψ_cont).continuousOn.circleIntegrable zero_le_one
  have hmaps_rinv : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) r⁻¹)
      (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun z hz hsph ↦ by
    rw [abs_one, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_of_nonneg hr_pos.le] at hsph
    have hlt := mem_ball_zero_iff.mp hz
    have : r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hlt hr_pos
    rw [mul_inv_cancel₀ hr_pos.ne'] at this
    linarith
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) r⁻¹) :=
    ((differentiableOn_circleAverage_herglotzRieszKernel_smul hψC_ci).comp
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hmaps_rinv).congr
      fun _ _ ↦ rfl
  have hcb_ball : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → (r : ℂ) * z ∈ ball (0 : ℂ) 1 :=
    fun {z} hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le]
      exact (mul_le_of_le_one_right hr_pos.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr_lt
  have hw_not_sph : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w ∉ sphere (0 : ℂ) |(1 : ℝ)| :=
    fun {w} hw hsph ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hsph
      exact (mem_ball_zero_iff.mp hw).ne hsph
  refine ⟨r, F, ⟨hr_lo, hr_lt⟩, hF_diff, fun z hz ↦ ?_, fun z hzK ↦ ?_,
    fun {c z} hc_pos hz hrc hdist ↦ ?_⟩
  · have hw := hcb_ball hz
    dsimp only [F]
    rw [re_circleAverage_herglotzRieszKernel_smul hψ_ci (hw_not_sph hw)]
    refine Real.circleAverage_nonneg_of_nonneg (fun ζ hζ ↦ ?_)
    rw [abs_one] at hζ
    have hre_pos : 0 ≤ (1 - ‖(r : ℂ) * z - 0‖) / (1 + ‖(r : ℂ) * z - 0‖) :=
      div_nonneg (sub_nonneg.mpr (by simpa using (mem_ball_zero_iff.mp hw).le)) (by positivity)
    have hk_nn : 0 ≤ ((re ∘ herglotzRieszKernel 0 ((r : ℂ) * z)) ζ) := by
      simpa [herglotzRieszKernel_def] using hre_pos.trans (le_re_herglotzRieszKernel hζ hw)
    exact mul_nonneg hk_nn (hψ_bounds ζ).1
  · let w : ℂ := (r : ℂ) * z
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sub hzK)
    have hw_norm : ‖w‖ = r := by
      rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, hz_norm, mul_one]
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hcb_ball (sphere_subset_closedBall (hK_sub hzK))
    have hP_cont : ContinuousOn (re ∘ herglotzRieszKernel 0 w) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere (hw_not_sph hw_ball))
    have hP_ci : CircleIntegrable (re ∘ herglotzRieszKernel 0 w) 0 1 := hP_cont.circleIntegrable'
    have hP_avg : Real.circleAverage (re ∘ herglotzRieszKernel 0 w) 0 1 = 1 := by
      have hC := (diffContOnCl_const (c := (1 : ℂ))).circleAverage_re_herglotzRieszKernel_smul
        hw_ball
      have hcomm := Complex.reCLM.circleAverage_comp_comm
        ((hP_cont.smul (continuousOn_const (c := (1 : ℂ)))).circleIntegrable')
      rw [hC] at hcomm
      simpa [Function.comp_def] using hcomm
    have hF_re : (F z).re = Real.circleAverage ((re ∘ herglotzRieszKernel 0 w) • ψ) 0 1 :=
      re_circleAverage_herglotzRieszKernel_smul hψ_ci (hw_not_sph hw_ball)
    let C_err : ℝ := 4 * (1 - r ^ 2) / η ^ 2
    have hC_nn : 0 ≤ C_err := div_nonneg (mul_nonneg (by norm_num) h1r2_nn) (sq_nonneg η)
    have hpt_bound : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
        ((re ∘ herglotzRieszKernel 0 w) ζ) * (1 - ψ ζ) ≤
          (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ) + C_err := fun ζ hζ ↦ by
      rw [abs_one] at hζ
      have hk_nn : 0 ≤ (re ∘ herglotzRieszKernel 0 w) ζ := by
        have hre_pos : 0 ≤ (1 - ‖w - 0‖) / (1 + ‖w - 0‖) :=
          div_nonneg (sub_nonneg.mpr (by simpa [hw_norm] using hr_lt.le)) (by positivity)
        simpa [herglotzRieszKernel_def] using hre_pos.trans (le_re_herglotzRieszKernel hζ hw_ball)
      by_cases hζΩ : ζ ∈ Ω
      · have h1 : 1 - ψ ζ ≤ 1 / 4 := by
          have : 3 / 4 < ψ ζ := hζΩ; linarith
        have hmul : ((re ∘ herglotzRieszKernel 0 w) ζ) * (1 - ψ ζ) ≤
            (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hk_nn
        linarith
      · have hdist_z : η ≤ ‖ζ - z‖ := hη_le z hzK ζ ⟨hζ, hζΩ⟩
        have hdist_w : η / 2 ≤ ‖ζ - w‖ := by
          have htri : ‖ζ - z‖ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub ζ w z
          have hwz : ‖w - z‖ = 1 - r := by
            rw [show w - z = (((r - 1 : ℝ) : ℂ)) * z by simp [w]; ring, norm_mul, hz_norm,
              mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt)]
            ring
          linarith
        have hk_eq : (re ∘ herglotzRieszKernel 0 w) ζ = (1 - r ^ 2) / ‖ζ - w‖ ^ 2 := by
          rw [← poissonKernel_eq_re_herglotzRieszKernel, poissonKernel_def]
          simp [mem_sphere_zero_iff_norm.mp hζ, hw_norm]
        have hk_le : (re ∘ herglotzRieszKernel 0 w) ζ ≤ C_err := by
          rw [hk_eq]
          have hsq : (η / 2) ^ 2 ≤ ‖ζ - w‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdist_w 2
          calc (1 - r ^ 2) / ‖ζ - w‖ ^ 2
              ≤ (1 - r ^ 2) / (η / 2) ^ 2 :=
                div_le_div_of_nonneg_left h1r2_nn (by positivity) hsq
            _ = C_err := by dsimp only [C_err]; ring
        have h1ψ : 1 - ψ ζ ≤ 1 := by linarith [(hψ_bounds ζ).1]
        have hmul : ((re ∘ herglotzRieszKernel 0 w) ζ) * (1 - ψ ζ) ≤ C_err :=
          (mul_le_of_le_one_right hk_nn h1ψ).trans hk_le
        have h14_nn : 0 ≤ (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ) :=
          mul_nonneg (by norm_num) hk_nn
        linarith
    have hPψ_ci : CircleIntegrable ((re ∘ herglotzRieszKernel 0 w) • ψ) 0 1 :=
      (hP_cont.smul hψ_cont.continuousOn).circleIntegrable'
    have hquarter_ci : CircleIntegrable (fun ζ ↦ (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ))
        0 1 := (continuousOn_const.mul hP_cont).circleIntegrable'
    have hrhs_ci : CircleIntegrable
        (fun ζ ↦ (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ) + C_err) 0 1 :=
      hquarter_ci.add (circleIntegrable_const C_err 0 1)
    have hmono := Real.circleAverage_mono
      ((hP_ci.sub hPψ_ci).congr fun ζ _ ↦ by simp [mul_sub, mul_one]) hrhs_ci hpt_bound
    have hlhs_eq : Real.circleAverage
        (fun ζ ↦ ((re ∘ herglotzRieszKernel 0 w) ζ) * (1 - ψ ζ)) 0 1 = 1 - (F z).re := by
      have hcongr : Real.circleAverage
          (fun ζ ↦ ((re ∘ herglotzRieszKernel 0 w) ζ) * (1 - ψ ζ)) 0 1 =
          Real.circleAverage ((re ∘ herglotzRieszKernel 0 w) -
            (re ∘ herglotzRieszKernel 0 w) • ψ) 0 1 :=
        Real.circleAverage_congr_sphere fun ζ _ ↦ by simp [mul_sub, mul_one]
      rw [hcongr, Real.circleAverage_sub hP_ci hPψ_ci, hP_avg, hF_re]
    have hrhs_eq : Real.circleAverage
        (fun ζ ↦ (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ) + C_err) 0 1 =
        1 / 4 + C_err := by
      change Real.circleAverage
        ((fun ζ ↦ (1 / 4 : ℝ) * ((re ∘ herglotzRieszKernel 0 w) ζ)) + fun _ ↦ C_err) 0 1 = _
      rw [Real.circleAverage_add hquarter_ci (circleIntegrable_const C_err 0 1),
        show (fun x ↦ (1 / 4 : ℝ) * (re ∘ herglotzRieszKernel 0 w) x) =
          (1 / 4 : ℝ) • (re ∘ herglotzRieszKernel 0 w) from rfl,
        Real.circleAverage_smul, hP_avg, smul_eq_mul, mul_one, Real.circleAverage_const]
    rw [hlhs_eq, hrhs_eq] at hmono
    have hCerr_lt : C_err < 2 / 9 := by
      dsimp only [C_err]
      have h1r2 : 1 - r ^ 2 < 2 * (η ^ 2 / 36) := by
        rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
        exact ((mul_le_mul_of_nonneg_left (by linarith : 1 + r ≤ 2) (by linarith)).trans_lt
          (mul_lt_mul_of_pos_right hr_η2 zero_lt_two)).trans_eq (mul_comm _ _)
      rw [div_lt_iff₀ (sq_pos_of_pos hη_pos)]; linarith
    linarith
  · let w : ℂ := (r : ℂ) * z
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hcb_ball hz
    have hint_ci : CircleIntegrable (fun ζ ↦ herglotzRieszKernel 0 w ζ • (ψ ζ : ℂ)) 0 1 :=
      hψC_ci.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere (hw_not_sph hw_ball))
    have hpt : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
        ‖herglotzRieszKernel 0 w ζ • (ψ ζ : ℂ)‖ ≤ (4 / c) * ψ ζ := fun ζ hζ ↦ by
      rw [abs_one] at hζ
      by_cases hζV : ζ ∈ V
      · have hwz : ‖w - z‖ ≤ 1 - r := by
          rw [show w - z = (((r - 1 : ℝ) : ℂ)) * z by simp [w]; ring, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt),
            show -(r - 1) = 1 - r by ring]
          exact mul_le_of_le_one_right (sub_nonneg.mpr hr_lt.le) (mem_closedBall_zero_iff.mp hz)
        have hdist_w : c / 2 ≤ ‖ζ - w‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub ζ w z; linarith [hdist ζ hζV]
        have hnum : ‖ζ + w‖ ≤ 2 :=
          ((norm_add_le ζ w).trans (add_le_add (mem_sphere_zero_iff_norm.mp hζ).le
            (mem_ball_zero_iff.mp hw_ball).le)).trans_eq (by norm_num)
        have hker : ‖herglotzRieszKernel 0 w ζ‖ ≤ 4 / c := by
          rw [herglotzRieszKernel_def, sub_zero, sub_zero, norm_div]
          exact (div_le_div₀ zero_le_two hnum (half_pos hc_pos) hdist_w).trans_eq (by ring)
        rw [smul_eq_mul, norm_mul, Complex.norm_of_nonneg (hψ_bounds ζ).1]
        exact mul_le_mul_of_nonneg_right hker (hψ_bounds ζ).1
      · simp [hψ_off ζ hζV]
    calc ‖F z‖ ≤ Real.circleAverage (fun ζ ↦ ‖herglotzRieszKernel 0 w ζ • (ψ ζ : ℂ)‖) 0 1 :=
          Real.norm_circleAverage_le_circleAverage_norm
      _ ≤ Real.circleAverage ((4 / c) • ψ) 0 1 :=
          Real.circleAverage_mono hint_ci.norm
            ((continuousOn_const.smul hψ_cont.continuousOn).circleIntegrable zero_le_one) hpt
      _ = (4 / c) * Real.circleAverage ψ 0 1 := by rw [Real.circleAverage_smul, smul_eq_mul]
      _ ≤ (4 / c) * δ := mul_le_mul_of_nonneg_left hψ_avg.le (by positivity)

private lemma exists_unbounded_re_holomorphic_off {K U : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_null : μH[1] K = 0) (hU_open : IsOpen U) (hKU : K ⊆ U) :
    ∃ g₁ : ℂ → ℂ,
      DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) ∧
      ContinuousOn g₁ (closedBall (0 : ℂ) 1 \ K) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ K, 1 ≤ (g₁ z).re) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ U, ‖g₁ z‖ ≤ 2) ∧
      ∀ R : ℝ, ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧
        ∀ z ∈ closedBall (0 : ℂ) 1 \ K, z ∈ O → R < (g₁ z).re := by
  let F_out : Set ℂ := (closedBall (0 : ℂ) 1 \ U) ∪ {(2 : ℂ)}
  have hF_comp : IsCompact F_out :=
    ((isCompact_closedBall (0 : ℂ) 1).diff hU_open).union isCompact_singleton
  have hF_ne : F_out.Nonempty := ⟨2, Or.inr rfl⟩
  obtain ⟨w₀, hw₀_K, hw₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_infDist_pt F_out).continuousOn
  let d₀ : ℝ := infDist w₀ F_out
  have hd₀_pos : 0 < d₀ := by
    rw [← hF_comp.isClosed.notMem_iff_infDist_pos hF_ne]
    rintro (⟨_, hwU⟩ | rfl)
    · exact hwU (hKU hw₀_K)
    · have h1 := mem_sphere_zero_iff_norm.mp (hK_sub hw₀_K)
      rw [Complex.norm_ofNat] at h1; norm_num at h1
  have hd₀_le : ∀ w ∈ K, ∀ z ∈ closedBall (0 : ℂ) 1 \ U, d₀ ≤ ‖w - z‖ := fun w hw z hz ↦ by
    rw [← dist_eq_norm]
    exact (hw₀_min hw).trans (infDist_le_dist_of_mem (Or.inl hz))
  let rad : ℕ → ℝ := fun m ↦ min (d₀ / 2) (1 / ((m : ℝ) + 1))
  have hrad_pos : ∀ m, 0 < rad m := fun m ↦
    lt_min (half_pos hd₀_pos) (div_pos zero_lt_one (by positivity))
  let V : ℕ → Set ℂ := fun m ↦ ⋃ w ∈ K, ball w (rad m)
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦ isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hKV : ∀ m, K ⊆ V m := fun m w hw ↦ mem_biUnion hw (mem_ball_self (hrad_pos m))
  let δ : ℕ → ℝ := fun m ↦ (d₀ / 8) * (1 / 2 : ℝ) ^ (m + 1)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp only [δ]; positivity
  have hδ_sum : Summable δ := by
    have : δ = fun m ↦ (d₀ / 16) * (1 / 2 : ℝ) ^ m := by ext m; dsimp only [δ]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  let r_lo : ℕ → ℝ := fun m ↦ max (1 / 2) (max (1 - d₀ / 4) (1 - 1 / ((m : ℝ) + 1)))
  have hr_lo1 : ∀ m, r_lo m < 1 := fun m ↦
    max_lt (by norm_num) (max_lt (by linarith)
      (sub_lt_self 1 (div_pos zero_lt_one (by positivity))))
  have hex : ∀ m : ℕ, ∃ (r : ℝ) (F : ℂ → ℂ),
      r ∈ Ioo (r_lo m) 1 ∧
      DifferentiableOn ℂ F (ball (0 : ℂ) r⁻¹) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (F z).re) ∧
      (∀ z ∈ K, 1 / 2 < (F z).re) ∧
      ∀ {c : ℝ} {z : ℂ}, 0 < c → z ∈ closedBall (0 : ℂ) 1 → 1 - r ≤ c / 2 →
        (∀ ζ ∈ V m, c ≤ ‖ζ - z‖) → ‖F z‖ ≤ (4 / c) * δ m := fun m ↦
    exists_dilated_herglotz_term hK_sub hK_comp hK_ne hK_null (hV_open m) (hKV m)
      (hδ_pos m) (hr_lo1 m)
  choose r F hr_mem hF_diff hF_re_nn hF_re_K hF_bound using hex
  have hr_pos : ∀ m, 0 < r m := fun m ↦
    lt_of_lt_of_le (by norm_num) ((le_max_left (1 / 2 : ℝ) _).trans (hr_mem m).1.le)
  have hcb_sub_rinv : ∀ m, closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (r m)⁻¹ := fun m z hz ↦ by
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (one_lt_inv₀ (hr_pos m) |>.mpr (hr_mem m).2)
  have htail_est : ∀ {d : ℝ} {m : ℕ} {z : ℂ}, 0 < d → 4 / d < (m : ℝ) →
      z ∈ closedBall (0 : ℂ) 1 → d ≤ infDist z K → ‖F m z‖ ≤ (8 / d) * δ m :=
    fun {d m z} hd hm_gt hz_cb hz_dist ↦ by
      have hm_inv : 1 / ((m : ℝ) + 1) ≤ d / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        have h1 : 4 < (m : ℝ) * d := (div_lt_iff₀ hd).mp hm_gt
        have h2 : (m : ℝ) * d ≤ ((m : ℝ) + 1) * d :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
        linarith [mul_comm ((m : ℝ) + 1) d]
      have hrm : 1 - r m ≤ (d / 2) / 2 := by
        have : 1 - 1 / ((m : ℝ) + 1) < r m :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hr_mem m).1
        linarith
      have hV_dist : ∀ ζ ∈ V m, d / 2 ≤ ‖ζ - z‖ := fun ζ hζ ↦ by
        obtain ⟨w, hwK, hζw⟩ := mem_iUnion₂.mp hζ
        have hzw : d ≤ ‖w - z‖ := by
          rw [← dist_eq_norm, dist_comm]
          exact hz_dist.trans (infDist_le_dist_of_mem hwK)
        have hζw' : ‖ζ - w‖ < d / 4 := by
          rw [← dist_eq_norm]
          exact (mem_ball.mp hζw).trans_le ((min_le_right _ _).trans hm_inv)
        have := norm_sub_le_norm_sub_add_norm_sub w ζ z
        rw [norm_sub_rev w ζ] at this
        linarith
      calc ‖F m z‖ ≤ (4 / (d / 2)) * δ m := hF_bound m (half_pos hd) hz_cb hrm hV_dist
        _ = (8 / d) * δ m := by ring
  have hloc_unif : ∀ {d : ℝ}, 0 < d →
      TendstoUniformlyOn (fun N z ↦ ∑ m ∈ Finset.range N, F m z)
        (fun z ↦ ∑' m, F m z) atTop
        {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ d ≤ infDist z K} := fun {d} hd ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / d)
    refine tendstoUniformlyOn_tsum_nat_eventually (hδ_sum.mul_left (8 / d)) ?_
    rw [eventually_atTop]
    exact ⟨N₀, fun m hm z ⟨hz_cb, hz_dist⟩ ↦
      htail_est hd (hN₀.trans_le (by exact_mod_cast hm)) hz_cb hz_dist⟩
  have hsum_pt : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 \ K → Summable (fun m ↦ F m z) :=
    fun {z} ⟨hz_cb, hzK⟩ ↦ by
      have hd_pos : 0 < infDist z K := (hK_comp.isClosed.notMem_iff_infDist_pos hK_ne).mp hzK
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / infDist z K)
      rw [← summable_nat_add_iff N₀]
      exact Summable.of_norm_bounded ((summable_nat_add_iff N₀).mpr
        (hδ_sum.mul_left (8 / infDist z K))) fun k ↦
        htail_est hd_pos (hN₀.trans_le (by exact_mod_cast Nat.le_add_left N₀ k)) hz_cb le_rfl
  let g₁ : ℂ → ℂ := fun z ↦ 1 + ∑' m : ℕ, F m z
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := by
    have hloc_ball : TendstoLocallyUniformlyOn
        (fun N z ↦ ∑ m ∈ Finset.range N, F m z) (fun z ↦ ∑' m, F m z) atTop (ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro E hE_sub hE_comp
      rcases E.eq_empty_or_nonempty with rfl | hE_ne
      · exact tendstoUniformlyOn_empty
      obtain ⟨z_min, hz_min_E, hz_min⟩ :=
        hE_comp.exists_isMinOn hE_ne (continuous_infDist_pt K).continuousOn
      have hdE_pos : 0 < infDist z_min K := by
        rw [← hK_comp.isClosed.notMem_iff_infDist_pos hK_ne]
        exact fun hzK ↦ (mem_ball_zero_iff.mp (hE_sub hz_min_E)).ne
          (mem_sphere_zero_iff_norm.mp (hK_sub hzK))
      exact (hloc_unif hdE_pos).mono fun z hz ↦ ⟨ball_subset_closedBall (hE_sub hz), hz_min hz⟩
    refine (differentiableOn_const 1).add
      (hloc_ball.differentiableOn (Eventually.of_forall fun N ↦ ?_) isOpen_ball)
    exact (DifferentiableOn.sum (u := Finset.range N) fun m _ ↦
      (hF_diff m).mono (ball_subset_closedBall.trans (hcb_sub_rinv m))).congr fun z _ ↦ by simp
  have hg₁_cont : ContinuousOn g₁ (closedBall (0 : ℂ) 1 \ K) := fun z₀ ⟨hz₀_cb, hz₀K⟩ ↦ by
    have hinf_pos : 0 < infDist z₀ K := (hK_comp.isClosed.notMem_iff_infDist_pos hK_ne).mp hz₀K
    let d : ℝ := infDist z₀ K / 2
    have hd_pos : 0 < d := half_pos hinf_pos
    let S : Set ℂ := {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ d ≤ infDist z K}
    have hsum_cont_N : ∀ N, ContinuousOn (fun z ↦ ∑ m ∈ Finset.range N, F m z) S := fun N ↦ by
      have hsum_d : DifferentiableOn ℂ (∑ m ∈ Finset.range N, F m) S :=
        DifferentiableOn.sum fun m _ ↦ (hF_diff m).mono fun z hz ↦ hcb_sub_rinv m hz.1
      exact hsum_d.continuousOn.congr fun z _ ↦ by simp
    have hsum_cont : ContinuousOn g₁ S :=
      continuousOn_const.add
        ((hloc_unif hd_pos).continuousOn (Eventually.of_forall hsum_cont_N).frequently)
    have hnhds : S ∈ 𝓝[closedBall (0 : ℂ) 1 \ K] z₀ := by
      refine mem_nhdsWithin.mpr ⟨ball z₀ d, isOpen_ball, mem_ball_self hd_pos,
        fun z ⟨hz_b, hz_cb, _⟩ ↦ ⟨hz_cb, (le_infDist hK_ne).mpr fun w hw ↦ ?_⟩⟩
      have h1 : 2 * d ≤ dist z₀ w := by
        have : 2 * d = infDist z₀ K := by dsimp only [d]; ring
        exact this ▸ infDist_le_dist_of_mem hw
      linarith [mem_ball.mp hz_b, dist_triangle_left z₀ w z]
    exact (hsum_cont z₀ ⟨hz₀_cb, (half_lt_self hinf_pos).le⟩).mono_of_mem_nhdsWithin hnhds
  have hre_tsum : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 \ K →
      (∑' m : ℕ, F m z).re = ∑' m : ℕ, (F m z).re := fun {z} hz ↦ by
    simpa using Complex.reCLM.map_tsum (hsum_pt hz)
  refine ⟨g₁, hg₁_diff, hg₁_cont, fun z hz ↦ ?_, fun z hz ↦ ?_, fun R ↦ ?_⟩
  · dsimp only [g₁]; rw [add_re, one_re, hre_tsum hz]
    have hnn : 0 ≤ ∑' m : ℕ, (F m z).re := tsum_nonneg fun m ↦ hF_re_nn m z hz.1
    linarith
  · have hterm_le : ∀ m : ℕ, ‖F m z‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
      have hrm : 1 - r m ≤ (d₀ / 2) / 2 := by
        have : 1 - d₀ / 4 < r m :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hr_mem m).1
        linarith
      have hV_dist : ∀ ζ ∈ V m, d₀ / 2 ≤ ‖ζ - z‖ := fun ζ hζ ↦ by
        obtain ⟨w, hwK, hζw⟩ := mem_iUnion₂.mp hζ
        have hζw' : ‖ζ - w‖ < d₀ / 2 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hζw).trans_le (min_le_left _ _)
        have := norm_sub_le_norm_sub_add_norm_sub w ζ z
        rw [norm_sub_rev w ζ] at this; linarith [hd₀_le w hwK z hz]
      exact (hF_bound m (half_pos hd₀_pos) hz.1 hrm hV_dist).trans_eq
        (by dsimp only [δ]; field_simp; ring)
    have hgeom_eq : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) = fun m ↦ (1 / 2 : ℝ) * (1 / 2) ^ m := by
      ext m; ring
    have hgeom_sum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
      hgeom_eq ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hgeom_tsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
      rw [hgeom_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom_sum
    calc ‖g₁ z‖ ≤ ‖(1 : ℂ)‖ + ‖∑' m : ℕ, F m z‖ := norm_add_le _ _
      _ ≤ 1 + ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := by
          rw [norm_one]
          exact add_le_add_right ((norm_tsum_le_tsum_norm hnorm_sum).trans
            (hnorm_sum.tsum_le_tsum hterm_le hgeom_sum)) 1
      _ = 2 := by rw [hgeom_tsum]; norm_num
  · obtain ⟨N, hN⟩ := exists_nat_gt (3 * max 0 R)
    let O_m : ℕ → Set ℂ := fun m ↦ ball (0 : ℂ) (r m)⁻¹ ∩ {z : ℂ | 1 / 3 < (F m z).re}
    have hOm_open : ∀ m, IsOpen (O_m m) := fun m ↦
      (continuous_re.comp_continuousOn (hF_diff m).continuousOn).isOpen_inter_preimage
        isOpen_ball isOpen_Ioi
    let O : Set ℂ := ⋂ m ∈ Finset.range N, O_m m
    refine ⟨O, isOpen_biInter_finset fun m _ ↦ hOm_open m, fun w hw ↦ ?_, fun z hz hzO ↦ ?_⟩
    · refine mem_iInter₂.mpr fun m _ ↦ ⟨hcb_sub_rinv m (sphere_subset_closedBall (hK_sub hw)), ?_⟩
      change 1 / 3 < (F m w).re; linarith [hF_re_K m w hw]
    · have hge_sum : ∑ m ∈ Finset.range N, (F m z).re ≤ ∑' m : ℕ, (F m z).re :=
        (Complex.reCLM.summable (hsum_pt hz)).sum_le_tsum (Finset.range N)
          fun m _ ↦ hF_re_nn m z hz.1
      have hge_third : (N : ℝ) * (1 / 3) ≤ ∑ m ∈ Finset.range N, (F m z).re := by
        calc (N : ℝ) * (1 / 3) = ∑ _m ∈ Finset.range N, (1 / 3 : ℝ) := by simp
          _ ≤ ∑ m ∈ Finset.range N, (F m z).re := Finset.sum_le_sum fun m hm ↦
              ((mem_iInter₂.mp hzO m hm).2 : 1 / 3 < (F m z).re).le
      dsimp only [g₁]; rw [add_re, one_re, hre_tsum hz]
      linarith [le_max_right 0 R]

private lemma cdiv_add_ofReal_bounds {w : ℂ} {C₀ : ℝ} (hw : 0 < w.re) (hC₀ : 0 < C₀) :
    w + (C₀ : ℂ) ≠ 0 ∧
      ‖w / (w + (C₀ : ℂ))‖ ≤ 1 ∧
      0 ≤ (w / (w + (C₀ : ℂ))).re ∧
      |(w / (w + (C₀ : ℂ))).im| ≤ |w.im| / (4 * w.re) ∧
      C₀ < ‖w + (C₀ : ℂ)‖ := by
  have hre_den : C₀ < (w + (C₀ : ℂ)).re := by simp; linarith
  have hnorm_den : C₀ < ‖w + (C₀ : ℂ)‖ := hre_den.trans_le (Complex.re_le_norm _)
  have hden_ne : w + (C₀ : ℂ) ≠ 0 := norm_pos_iff.mp (hC₀.trans hnorm_den)
  have hnsq_pos : 0 < normSq (w + (C₀ : ℂ)) := normSq_pos.mpr hden_ne
  have hnsq_eq : normSq (w + (C₀ : ℂ)) = (w.re + C₀) ^ 2 + w.im ^ 2 := by
    simp [normSq_apply]; ring
  have hnorm_le : ‖w / (w + (C₀ : ℂ))‖ ≤ 1 := by
    rw [norm_div, div_le_one (hC₀.trans hnorm_den), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, hnsq_eq, normSq_apply]
    have h1 : 0 ≤ 2 * w.re * C₀ + C₀ ^ 2 := by positivity
    linarith [show (w.re + C₀) ^ 2 = w.re * w.re + (2 * w.re * C₀ + C₀ ^ 2) by ring,
      show w.im ^ 2 = w.im * w.im by ring]
  have hre_nn : 0 ≤ (w / (w + (C₀ : ℂ))).re := by
    rw [div_re, ← add_div, show w.re * (w + (C₀ : ℂ)).re + w.im * (w + (C₀ : ℂ)).im =
      w.re * (w.re + C₀) + w.im ^ 2 by simp; ring]
    exact div_nonneg (by positivity) hnsq_pos.le
  have him_le : |(w / (w + (C₀ : ℂ))).im| ≤ |w.im| / (4 * w.re) := by
    rw [div_im, ← sub_div, show w.im * (w + (C₀ : ℂ)).re - w.re * (w + (C₀ : ℂ)).im = C₀ * w.im by
      simp; ring, abs_div, abs_mul, abs_of_pos hC₀, abs_of_pos hnsq_pos]
    have hamgm : 4 * C₀ * w.re ≤ normSq (w + (C₀ : ℂ)) := by
      rw [hnsq_eq]
      have hsq : 0 ≤ (w.re - C₀) ^ 2 + w.im ^ 2 := by positivity
      linarith [show (w.re + C₀) ^ 2 + w.im ^ 2 = 4 * C₀ * w.re + ((w.re - C₀) ^ 2 + w.im ^ 2) by
        ring]
    exact (div_le_div_of_nonneg_left (mul_nonneg hC₀.le (abs_nonneg _)) (by positivity)
      hamgm).trans_eq (by field_simp)
  exact ⟨hden_ne, hnorm_le, hre_nn, him_le, hnorm_den⟩

/-- **Boundary peak function in $A(\mathbb{D})$ with unit norm bound**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, open set $U \supseteq K$, and
$\varepsilon > 0$, there exists $h \in A(\mathbb{D})$ satisfying $\|h(z)\| < \varepsilon$ on
$\overline{B(0, 1)} \setminus U$, $h(z) = 1$ on $K$, $\mathrm{Re}(h(z)) \ge 0$,
$|\mathrm{Im}(h(z))| < \varepsilon$, and $\|h(z)\| \le 1$ on $\overline{B(0, 1)}$. -/
theorem exists_diskAlgebra_peak_norm_le_one_of_hausdorffMeasure_zero {K U : Set ℂ} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hU_open : IsOpen U) (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ h : DiskAlgebra,
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∉ U → ‖h.1 z‖ < ε) ∧
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∈ K → h.1 z = 1) ∧
      (∀ z : closedBall (0 : ℂ) 1, 0 ≤ (h.1 z).re) ∧
      (∀ z : closedBall (0 : ℂ) 1, |(h.1 z).im| < ε) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖h.1 z‖ ≤ 1) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ ↦ by simpa using hε, fun _ hz ↦ absurd hz (notMem_empty _),
      fun _ ↦ by simp, fun _ ↦ by simpa using hε, fun _ ↦ by simp⟩
  obtain ⟨g₁, hg₁_diff, hg₁_cont, hg₁_re, hg₁_offU, hg₁_blowup⟩ :=
    exists_unbounded_re_holomorphic_off hK_sub hK_comp hK_ne hK_null hU_open hKU
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.pi / (2 * ε))
  let n : ℕ := max 4 n₀
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left 4 n₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn_ge4
  have hπn_lt : Real.pi / (2 * (n : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ (by positivity)).mp hn₀).trans_le
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 4 n₀ : (n₀ : ℝ) ≤ (n : ℝ))
        (by positivity)).trans_eq (by ring))
  clear hn₀
  let h₁ : ℂ → ℂ := fun z ↦ exp (log (g₁ z) / (n : ℂ))
  have hg₁_slit : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 \ K → g₁ z ∈ slitPlane := fun {z} hz ↦
    mem_slitPlane_iff.mpr (Or.inl (by linarith [hg₁_re z hz]))
  have hball_sdiff : ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 \ K := fun z hz ↦
    ⟨ball_subset_closedBall hz, fun hzK ↦
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp (hK_sub hzK))⟩
  have hh₁_diff : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1) :=
    ((hg₁_diff.clog fun z hz ↦ hg₁_slit (hball_sdiff hz)).div_const (n : ℂ)).cexp
  have hh₁_cont : ContinuousOn h₁ (closedBall (0 : ℂ) 1 \ K) :=
    ((hg₁_cont.clog fun z hz ↦ hg₁_slit hz).div_const (n : ℂ)).cexp
  have hh₁_est : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 \ K →
      (1 / 2) * Real.exp (Real.log ‖g₁ z‖ / (n : ℝ)) ≤ (h₁ z).re ∧
      |(h₁ z).im| ≤ (Real.pi / (n : ℝ)) * Real.exp (Real.log ‖g₁ z‖ / (n : ℝ)) ∧
      ‖h₁ z‖ = Real.exp (Real.log ‖g₁ z‖ / (n : ℝ)) := fun {z} _ ↦ by
    have hdiv_re : (log (g₁ z) / (n : ℂ)).re = Real.log ‖g₁ z‖ / (n : ℝ) := by
      rw [← ofReal_natCast, div_ofReal_re, log_re]
    have hdiv_im : (log (g₁ z) / (n : ℂ)).im = (g₁ z).arg / (n : ℝ) := by
      rw [← ofReal_natCast, div_ofReal_im, log_im]
    have harg_le : |(g₁ z).arg / (n : ℝ)| ≤ Real.pi / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]; exact div_le_div_of_nonneg_right (abs_arg_le_pi _) hn_pos.le
    have harg_pi3 : |(g₁ z).arg / (n : ℝ)| ≤ Real.pi / 3 :=
      harg_le.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith))
    have hcos_ge : 1 / 2 ≤ Real.cos ((g₁ z).arg / (n : ℝ)) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) harg_pi3
    have hsin_le : |Real.sin ((g₁ z).arg / (n : ℝ))| ≤ Real.pi / (n : ℝ) :=
      Real.abs_sin_le_abs.trans harg_le
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [h₁]; rw [exp_re, hdiv_re, hdiv_im, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hcos_ge (Real.exp_pos _).le
    · dsimp only [h₁]
      rw [exp_im, hdiv_re, hdiv_im, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hsin_le (Real.exp_pos _).le
    · dsimp only [h₁]; rw [Complex.norm_exp, hdiv_re]
  obtain ⟨C₀, hC₀_def⟩ : ∃ C₀ : ℝ, C₀ = 4 / ε := ⟨4 / ε, rfl⟩
  have hC₀_pos : 0 < C₀ := hC₀_def ▸ div_pos (by norm_num) hε
  let h_fun : ℂ → ℂ := fun z ↦ if z ∈ K then 1 else h₁ z / (h₁ z + (C₀ : ℂ))
  have hh_cont : ContinuousOn h_fun (closedBall (0 : ℂ) 1) := fun z₀ hz₀ ↦ by
    by_cases hz₀K : z₀ ∈ K
    · rw [Metric.continuousWithinAt_iff]
      intro η hη
      let L_thr : ℝ := max 0 (Real.log (2 * C₀ / η + 1))
      let R_thr : ℝ := Real.exp ((n : ℝ) * L_thr)
      obtain ⟨O, hO_open, hKO, hO_re⟩ := hg₁_blowup R_thr
      obtain ⟨δ_o, hδ_o_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_open z₀ (hKO hz₀K)
      refine ⟨δ_o, hδ_o_pos, fun z hz_cb hz_dist ↦ ?_⟩
      have hzO : z ∈ O := hball_O hz_dist
      simp only [h_fun, hz₀K, ↓reduceIte]
      split_ifs with hzK
      · simpa using hη
      · have hz_sdiff : z ∈ closedBall (0 : ℂ) 1 \ K := ⟨hz_cb, hzK⟩
        obtain ⟨hre_h₁, _, _⟩ := hh₁_est hz_sdiff
        have hre_pos : 0 < (h₁ z).re :=
          lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_h₁
        obtain ⟨hden_ne, _, _, _, _⟩ := cdiv_add_ofReal_bounds hre_pos hC₀_pos
        have hg₁_gt : R_thr < ‖g₁ z‖ := (hO_re z hz_sdiff hzO).trans_le (Complex.re_le_norm _)
        have hlog_gt : (n : ℝ) * L_thr < Real.log ‖g₁ z‖ :=
          Real.log_exp ((n : ℝ) * L_thr) ▸ Real.log_lt_log (Real.exp_pos _) hg₁_gt
        have hdiv_gt : Real.log (2 * C₀ / η + 1) < Real.log ‖g₁ z‖ / (n : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) ((lt_div_iff₀ hn_pos).mpr (mul_comm L_thr _ ▸ hlog_gt))
        have hexp_gt : 2 * C₀ / η + 1 < Real.exp (Real.log ‖g₁ z‖ / (n : ℝ)) := by
          rw [← Real.exp_log (by positivity : 0 < 2 * C₀ / η + 1)]
          exact Real.exp_lt_exp.mpr hdiv_gt
        have hden_gt : C₀ / η < ‖h₁ z + (C₀ : ℂ)‖ := by
          have h1 : C₀ / η < (1 / 2) * Real.exp (Real.log ‖g₁ z‖ / (n : ℝ)) := by
            calc C₀ / η = (1 / 2) * (2 * C₀ / η) := by ring
              _ < (1 / 2) * (2 * C₀ / η + 1) := mul_lt_mul_of_pos_left (lt_add_one _) (by norm_num)
              _ < (1 / 2) * Real.exp (Real.log ‖g₁ z‖ / (n : ℝ)) :=
                mul_lt_mul_of_pos_left hexp_gt (by norm_num)
          have h2 : (h₁ z).re < (h₁ z + (C₀ : ℂ)).re := by
            simpa only [add_re, ofReal_re] using lt_add_of_pos_right (h₁ z).re hC₀_pos
          exact (h1.trans_le hre_h₁).trans (h2.trans_le (Complex.re_le_norm _))
        rw [dist_eq_norm, show h₁ z / (h₁ z + (C₀ : ℂ)) - 1 = -(C₀ : ℂ) / (h₁ z + (C₀ : ℂ)) by
          field_simp [hden_ne]; ring, norm_div, norm_neg, Complex.norm_of_nonneg hC₀_pos.le]
        exact (div_lt_iff₀ (norm_pos_iff.mpr hden_ne)).mpr
          ((div_lt_iff₀ hη).mp hden_gt |>.trans_eq (mul_comm _ _))
    · have hz₀_sdiff : z₀ ∈ closedBall (0 : ℂ) 1 \ K := ⟨hz₀, hz₀K⟩
      obtain ⟨hre_z₀, _, _⟩ := hh₁_est hz₀_sdiff
      have hre_pos : 0 < (h₁ z₀).re :=
        lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_z₀
      obtain ⟨hden_ne, _, _, _, _⟩ := cdiv_add_ofReal_bounds hre_pos hC₀_pos
      have hquot_cont : ContinuousWithinAt (fun z ↦ h₁ z / (h₁ z + (C₀ : ℂ)))
          (closedBall (0 : ℂ) 1 \ K) z₀ :=
        (hh₁_cont z₀ hz₀_sdiff).div ((hh₁_cont z₀ hz₀_sdiff).add continuousWithinAt_const) hden_ne
      have hnhds_eq : 𝓝[closedBall (0 : ℂ) 1 \ K] z₀ = 𝓝[closedBall (0 : ℂ) 1] z₀ :=
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hz₀K))
      have hquot_cb : ContinuousWithinAt (fun z ↦ h₁ z / (h₁ z + (C₀ : ℂ)))
          (closedBall (0 : ℂ) 1) z₀ := by
        rw [ContinuousWithinAt, ← hnhds_eq]; exact hquot_cont
      refine hquot_cb.congr_of_eventuallyEq ?_ (by simp [h_fun, hz₀K])
      filter_upwards [nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hz₀K)] with z hzK
      dsimp only [h_fun]; split_ifs with h; exacts [absurd h hzK, rfl]
  have hh_diff : DifferentiableOn ℂ h_fun (ball (0 : ℂ) 1) := by
    have hq_diff : DifferentiableOn ℂ (fun z ↦ h₁ z / (h₁ z + (C₀ : ℂ))) (ball (0 : ℂ) 1) :=
      hh₁_diff.div (hh₁_diff.add (differentiableOn_const _)) fun z hz ↦ by
        obtain ⟨hre_z, _, _⟩ := hh₁_est (hball_sdiff hz)
        exact (cdiv_add_ofReal_bounds
          (lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_z) hC₀_pos).1
    exact hq_diff.congr fun z hz ↦ by simp [h_fun, (hball_sdiff hz).2]
  let h : DiskAlgebra :=
    ⟨⟨(closedBall (0 : ℂ) 1).domRestrict h_fun, hh_cont.domRestrict⟩,
      hh_diff.congr fun z hz ↦ by
        rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]; rfl⟩
  refine ⟨h, fun z hzU ↦ ?_, fun z hzK ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hzK : z.1 ∉ K := fun hmem ↦ hzU (hKU hmem)
    have hz_sdiff : z.1 ∈ closedBall (0 : ℂ) 1 \ K := ⟨z.2, hzK⟩
    obtain ⟨hre_z, _, hnorm_h₁⟩ := hh₁_est hz_sdiff
    have hre_pos : 0 < (h₁ z.1).re :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_z
    obtain ⟨_, _, _, _, hden_gt⟩ := cdiv_add_ofReal_bounds hre_pos hC₀_pos
    change ‖h_fun z.1‖ < ε
    simp only [h_fun, hzK, ↓reduceIte, norm_div]
    have hlog_le : Real.log ‖g₁ z.1‖ / (n : ℝ) ≤ Real.log 2 :=
      (div_le_self (Real.log_nonneg ((hg₁_re z.1 hz_sdiff).trans (Complex.re_le_norm _)))
        ((by norm_num : (1 : ℝ) ≤ 4).trans hn_ge4)).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hg₁_re z.1 hz_sdiff).trans (Complex.re_le_norm _)))
          (hg₁_offU z.1 ⟨z.2, hzU⟩))
    have hh₁_le2 : ‖h₁ z.1‖ ≤ 2 := by
      rw [hnorm_h₁, ← Real.exp_log zero_lt_two]; exact Real.exp_le_exp.mpr hlog_le
    exact ((div_le_div₀ zero_le_two hh₁_le2 hC₀_pos hden_gt.le).trans_eq
      (by rw [hC₀_def]; field_simp; ring)).trans_lt (half_lt_self hε)
  · change h_fun z.1 = 1; simp [h_fun, hzK]
  · change 0 ≤ (h_fun z.1).re
    dsimp only [h_fun]; split_ifs with hzK
    · simp
    · obtain ⟨hre_z, _, _⟩ := hh₁_est ⟨z.2, hzK⟩
      exact (cdiv_add_ofReal_bounds
        (lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_z) hC₀_pos).2.2.1
  · change |(h_fun z.1).im| < ε
    dsimp only [h_fun]; split_ifs with hzK
    · simpa using hε
    · obtain ⟨hre_z, him_z, _⟩ := hh₁_est ⟨z.2, hzK⟩
      have hre_pos : 0 < (h₁ z.1).re :=
        lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_z
      obtain ⟨_, _, _, him_div, _⟩ := cdiv_add_ofReal_bounds hre_pos hC₀_pos
      have h4re : 2 * Real.exp (Real.log ‖g₁ z.1‖ / (n : ℝ)) ≤ 4 * (h₁ z.1).re :=
        (mul_le_mul_of_nonneg_left hre_z (by norm_num : (0 : ℝ) ≤ 4)).trans_eq' (by ring)
      calc |(h₁ z.1 / (h₁ z.1 + (C₀ : ℂ))).im|
          ≤ |(h₁ z.1).im| / (4 * (h₁ z.1).re) := him_div
        _ ≤ ((Real.pi / (n : ℝ)) * Real.exp (Real.log ‖g₁ z.1‖ / (n : ℝ))) /
              (2 * Real.exp (Real.log ‖g₁ z.1‖ / (n : ℝ))) :=
            div_le_div₀ (by positivity) him_z (by positivity) h4re
        _ = Real.pi / (2 * (n : ℝ)) := by
            have hexp_ne : Real.exp (Real.log ‖g₁ z.1‖ / (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hexp_ne]
        _ < ε := hπn_lt
  · change ‖h_fun z.1‖ ≤ 1
    dsimp only [h_fun]; split_ifs with hzK
    · simp
    · obtain ⟨hre_z, _, _⟩ := hh₁_est ⟨z.2, hzK⟩
      exact (cdiv_add_ofReal_bounds
        (lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hre_z) hC₀_pos).2.1

/-- **Boundary peak function in $A(\mathbb{D})$**: for every compact subset $K \subseteq S^1$ of
one-dimensional Hausdorff measure $0$, open set $U \supseteq K$, and $\varepsilon > 0$, there exists
$h \in A(\mathbb{D})$ satisfying $\|h(z)\| < \varepsilon$ on $\overline{B(0, 1)} \setminus U$,
$h(z) = 1$ on $K$, $\mathrm{Re}(h(z)) \ge 0$, and $|\mathrm{Im}(h(z))| < \varepsilon$ on
$\overline{B(0, 1)}$. -/
theorem exists_diskAlgebra_peak_of_hausdorffMeasure_zero {K U : Set ℂ} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hU_open : IsOpen U) (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ h : DiskAlgebra,
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∉ U → ‖h.1 z‖ < ε) ∧
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∈ K → h.1 z = 1) ∧
      (∀ z : closedBall (0 : ℂ) 1, 0 ≤ (h.1 z).re) ∧
      (∀ z : closedBall (0 : ℂ) 1, |(h.1 z).im| < ε) := by
  obtain ⟨h, h1, h2, h3, h4, _⟩ :=
    exists_diskAlgebra_peak_norm_le_one_of_hausdorffMeasure_zero hK_sub hK_comp hK_null hU_open
      hKU hε
  exact ⟨h, h1, h2, h3, h4⟩

end PeakFunction

/-! ### Rudin–Carleson extension on $\overline{B(0, 1)}$ and Errata #1 counterexample -/

section ClosedBallExtension

private lemma norm_exp_ofReal_mul_I_sub_le' (x y : ℝ) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have hlip : LipschitzWith 1 (circleMap 0 1) :=
    lipschitzWith_of_nnNorm_deriv_le (differentiable_circleMap 0 1) fun t ↦ by
      simp [deriv_circleMap, ← norm_toNNReal, norm_circleMap_zero]
  simpa [circleMap, dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul x y

private lemma exists_disjoint_compact_open_partition {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (M : ℕ) (S U : Fin M → Set ℂ),
      (∀ i, S i ⊆ K) ∧
      (∀ i, IsCompact (S i)) ∧
      (∀ i, IsOpen (U i)) ∧
      (∀ i, S i ⊆ U i) ∧
      (∀ {i j}, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ z ∈ K, ∃ i, z ∈ S i) ∧
      (∀ {i} {w z : ℂ}, w ∈ S i → z ∈ U i → dist z w < 2 * η₀) ∧
      (∀ {i} {z w : ℂ}, z ∈ S i → w ∈ S i → dist z w < η₀) := by
  classical
  obtain ⟨ζ₀, M, a, b, hζ₀_sph, hζ₀_ne, hab, hord, hsum, hcov⟩ :=
    exists_rotated_openArcs hK_sub hK_comp hK_null hη₀
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_sph
  let S : Fin M → Set ℂ := fun i ↦
    K ∩ ((fun θ : ℝ ↦ ζ₀ * exp ((θ : ℂ) * I)) '' Icc (a i) (b i))
  have hS_sub : ∀ i, S i ⊆ K := fun _ ↦ inter_subset_left
  have hS_comp : ∀ i, IsCompact (S i) := fun i ↦
    hK_comp.inter_right ((isCompact_Icc.image (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).isClosed)
  have hS_disj : ∀ {i j}, i ≠ j → Disjoint (S i) (S j) := fun {i j} hij ↦ by
    refine Set.disjoint_left.mpr fun z ⟨_, θ₁, hθ₁, h₁⟩ ⟨_, θ₂, hθ₂, h₂⟩ ↦ ?_
    have heq_θ := mul_exp_ofReal_mul_I_eq hζ₀_ne
      ⟨(hab i).1.le.trans hθ₁.1, hθ₁.2.trans (hab i).2.2.le⟩
      ⟨(hab j).1.trans_le hθ₂.1, hθ₂.2.trans_lt (hab j).2.2⟩ (h₁.trans h₂.symm)
    subst heq_θ
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hθ₁.2, hθ₂.1, hord i j hlt]
    · exact hij rfl
    · linarith [hθ₂.2, hθ₁.1, hord j i hgt]
  have hS_diam : ∀ {i} {z w : ℂ}, z ∈ S i → w ∈ S i → dist z w < η₀ := by
    rintro i _ _ ⟨_, θ₁, hθ₁, rfl⟩ ⟨_, θ₂, hθ₂, rfl⟩
    rw [dist_eq_norm, ← mul_sub, norm_mul, hζ₀_norm, one_mul]
    have habs : |θ₁ - θ₂| ≤ b i - a i := abs_sub_le_iff.mpr
      ⟨by linarith [hθ₁.2, hθ₂.1], by linarith [hθ₂.2, hθ₁.1]⟩
    have hbi : b i - a i ≤ ∑ k : Fin M, (b k - a k) :=
      Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hab k).2.1.le) (Finset.mem_univ i)
    exact ((norm_exp_ofReal_mul_I_sub_le' θ₁ θ₂).trans habs).trans_lt (hbi.trans_lt hsum)
  have hpair_sep : ∀ p : Fin M × Fin M, ∃ d > 0,
      p.1 ≠ p.2 → ∀ x ∈ S p.1, ∀ y ∈ S p.2, 2 * d ≤ dist x y := fun ⟨i, j⟩ ↦ by
    by_cases hcond : i ≠ j ∧ (S i).Nonempty ∧ (S j).Nonempty
    · rcases hcond with ⟨hij, hSi_ne, hSj_ne⟩
      obtain ⟨x₀, hx₀_S, hx₀_min⟩ :=
        (hS_comp i).exists_isMinOn hSi_ne (continuous_infDist_pt (S j)).continuousOn
      have hd_pos : 0 < infDist x₀ (S j) :=
        ((hS_comp j).isClosed.notMem_iff_infDist_pos hSj_ne).mp
          (Set.disjoint_left.mp (hS_disj hij) hx₀_S)
      refine ⟨infDist x₀ (S j) / 2, half_pos hd_pos, fun _ x hx y hy ↦ ?_⟩
      have hle : infDist x₀ (S j) ≤ dist x y := (hx₀_min hx).trans (infDist_le_dist_of_mem hy)
      linarith
    · refine ⟨η₀, hη₀, fun hij x hx y hy ↦ absurd ⟨hij, ⟨x, hx⟩, ⟨y, hy⟩⟩ hcond⟩
  choose sep hsep_pos hsep_dist using hpair_sep
  let cand : Finset ℝ := insert η₀ ((Finset.univ : Finset (Fin M × Fin M)).image sep)
  let ρ : ℝ := cand.min' (Finset.insert_nonempty _ _)
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact hη₀
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact hsep_pos p
  have hρ_le_η₀ : ρ ≤ η₀ := Finset.min'_le cand η₀ (Finset.mem_insert_self _ _)
  have hρ_le_sep : ∀ i j : Fin M, ρ ≤ sep (i, j) := fun i j ↦
    Finset.min'_le cand (sep (i, j))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem sep (Finset.mem_univ (i, j))))
  let U : Fin M → Set ℂ := fun i ↦ ⋃ x ∈ S i, ball x ρ
  refine ⟨M, S, U, hS_sub, hS_comp, fun _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_ball,
    fun i x hx ↦ mem_biUnion hx (mem_ball_self hρ_pos), fun {i j} hij ↦ ?_,
    fun z hz ↦ ?_, fun {i w z} hw hz ↦ ?_, hS_diam⟩
  · refine Set.disjoint_left.mpr fun z hz_i hz_j ↦ ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz_i
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz_j
    have h2 : 2 * ρ ≤ dist x y :=
      (mul_le_mul_of_nonneg_left (hρ_le_sep i j) zero_le_two).trans (hsep_dist (i, j) hij x hx y hy)
    have htri := dist_triangle_left x y z
    have h1x : dist z x < ρ := mem_ball.mp hzx
    have h1y : dist z y < ρ := mem_ball.mp hzy
    linarith
  · obtain ⟨i, θ, hθ, rfl⟩ := mem_iUnion.mp (hcov hz)
    exact ⟨i, hz, θ, Ioo_subset_Icc_self hθ, rfl⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    have h1 : dist z x < ρ := mem_ball.mp hzx
    have h2 : dist x w < η₀ := hS_diam hx hw
    have htri := dist_triangle z x w
    linarith

private lemma exists_diskAlgebra_bishop_step {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) [Nonempty K]
    (hK_null : μH[1] K = 0) (φ : C(K, ℂ)) (hφ : φ ∈ unitBallContinuousOn K)
    (S_cur : DiskAlgebra) (hS_norm : ‖S_cur‖ < 1)
    {r_cur r_next ε_cur ε_next Δ : ℝ}
    (hr_cur0 : 0 ≤ r_cur) (hr_le : r_cur ≤ r_next) (hr_next1 : r_next < 1)
    (hε_next : 0 < ε_next) (hΔ_gap : (r_next - r_cur) + ε_cur < Δ)
    (hS_approx : ∀ z : K,
      ‖S_cur.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ - (r_cur : ℂ) * φ z‖ ≤ ε_cur) :
    ∃ S_next : DiskAlgebra,
      ‖S_next‖ < 1 ∧
      (∀ z : K,
        ‖S_next.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ - (r_next : ℂ) * φ z‖ ≤ ε_next) ∧
      ‖S_next - S_cur‖ ≤ Δ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let zb : K → closedBall (0 : ℂ) 1 := fun z ↦ ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
  have hzb_cont : Continuous zb := continuous_subtype_val.subtype_mk _
  let ψ : C(K, ℂ) :=
    ⟨fun z ↦ (r_next : ℂ) * φ z - S_cur.1 (zb z),
      (continuous_const.mul φ.continuous).sub (S_cur.1.continuous.comp hzb_cont)⟩
  have hψ_app : ∀ w : K, ψ w = (r_next : ℂ) * φ w - S_cur.1 (zb w) := fun _ ↦ rfl
  let B_ψ : ℝ := (r_next - r_cur) + ε_cur
  have hψ_bound : ∀ z : K, ‖ψ z‖ ≤ B_ψ := fun z ↦ by
    have hsplit : ψ z = (((r_next - r_cur : ℝ) : ℂ)) * φ z -
        (S_cur.1 (zb z) - (r_cur : ℂ) * φ z) := by rw [hψ_app]; push_cast; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hS_approx z))
    rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hr_le)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hr_le) (hφ z)
  have hB_ψ_nn : 0 ≤ B_ψ := (norm_nonneg (ψ (Classical.arbitrary K))).trans
    (hψ_bound (Classical.arbitrary K))
  let μ : ℝ := max ‖S_cur‖ r_next
  have hμ_lt1 : μ < 1 := max_lt hS_norm hr_next1
  let σ : ℝ := 1 - μ
  have hσ_pos : 0 < σ := sub_pos.mpr hμ_lt1
  let η_osc : ℝ := min (σ / 4) (ε_next / 2)
  have hη_osc_pos : 0 < η_osc := lt_min (by positivity) (half_pos hε_next)
  obtain ⟨δ_S, hδ_S_pos, hδ_S⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous S_cur.1.continuous) η_osc hη_osc_pos
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ψ.continuous) (ε_next / 2) (half_pos hε_next)
  let η₀ : ℝ := min (δ_S / 2) δ_ψ
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hδ_S_pos) hδ_ψ_pos
  obtain ⟨M, S_part, U_part, hS_sub_K, hS_comp, hU_open, hSU, hU_disj, hK_cov, hU_rad, hS_diam⟩ :=
    exists_disjoint_compact_open_partition hK_sub hK_comp hK_null hη₀_pos
  let gap_Δ : ℝ := Δ - B_ψ
  have hgap_Δ_pos : 0 < gap_Δ := sub_pos.mpr hΔ_gap
  let δ_pk : ℝ := min (σ / (8 * ((M : ℝ) + 1)))
    (min (ε_next / (4 * ((M : ℝ) + 1))) (gap_Δ / (2 * ((M : ℝ) + 1))))
  have hδ_pk_pos : 0 < δ_pk :=
    lt_min (div_pos hσ_pos (by positivity))
      (lt_min (div_pos hε_next (by positivity)) (div_pos hgap_Δ_pos (by positivity)))
  have h2_bound : ∀ z : K, ‖ψ z‖ ≤ 2 := fun z ↦ by
    rw [hψ_app]
    have h1 : ‖(r_next : ℂ) * φ z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (hr_cur0.trans hr_le)]
      exact (mul_le_of_le_one_right (hr_cur0.trans hr_le) (hφ z)).trans hr_next1.le
    have h2 : ‖S_cur.1 (zb z)‖ ≤ 1 := (norm_diskAlgebra_apply_le S_cur (zb z)).trans hS_norm.le
    exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by norm_num)
  have hpeak_i : ∀ i : Fin M, ∃ (c : ℂ) (z_base : K) (h : DiskAlgebra),
      ((S_part i).Nonempty → z_base.1 ∈ S_part i ∧ c = ψ z_base) ∧
      (¬ (S_part i).Nonempty → c = 0 ∧ h = 0) ∧
      ‖c‖ ≤ B_ψ ∧ ‖c‖ ≤ 2 ∧
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∉ U_part i → ‖h.1 z‖ < δ_pk) ∧
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∈ S_part i → h.1 z = 1) ∧
      (∀ z : closedBall (0 : ℂ) 1, 0 ≤ (h.1 z).re) ∧
      (∀ z : closedBall (0 : ℂ) 1, |(h.1 z).im| < δ_pk) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖h.1 z‖ ≤ 1) := fun i ↦ by
    by_cases hne : (S_part i).Nonempty
    · let z_b : K := ⟨hne.some, hS_sub_K i hne.some_mem⟩
      obtain ⟨h, hh1, hh2, hh3, hh4, hh5⟩ :=
        exists_diskAlgebra_peak_norm_le_one_of_hausdorffMeasure_zero
          ((hS_sub_K i).trans hK_sub) (hS_comp i)
          (measure_mono_null (hS_sub_K i) hK_null) (hU_open i) (hSU i) hδ_pk_pos
      exact ⟨ψ z_b, z_b, h, fun _ ↦ ⟨hne.some_mem, rfl⟩, fun hnot ↦ absurd hne hnot,
        hψ_bound z_b, h2_bound z_b, hh1, hh2, hh3, hh4, hh5⟩
    · exact ⟨0, Classical.arbitrary K, 0, fun h ↦ absurd h hne, fun _ ↦ ⟨rfl, rfl⟩,
        by simpa using hB_ψ_nn, by norm_num,
        fun _ _ ↦ by simpa using hδ_pk_pos, fun _ hz ↦ absurd ⟨_, hz⟩ hne,
        fun _ ↦ by simp, fun _ ↦ by simpa using hδ_pk_pos, fun _ ↦ by simp⟩
  choose c z_base h_pk hne_spec hemp_spec hc_B hc_2 hh_off hh_on hh_re hh_im hh_le1 using hpeak_i
  let f_step : DiskAlgebra := ∑ i : Fin M, c i • h_pk i
  let S_next : DiskAlgebra := S_cur + f_step
  let ev : closedBall (0 : ℂ) 1 → DiskAlgebra →ₗ[ℂ] ℂ := fun z ↦
    { toFun := fun g ↦ g.1 z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hf_step_eval : ∀ z : closedBall (0 : ℂ) 1,
      f_step.1 z = ∑ i : Fin M, c i * (h_pk i).1 z := fun z ↦
    map_sum (ev z) (fun i ↦ c i • h_pk i) Finset.univ
  have hsum_erase_le : ∀ (s : Finset (Fin M)) (z : closedBall (0 : ℂ) 1),
      (∀ j ∈ s, z.1 ∉ U_part j) →
      ‖∑ j ∈ s, c j * (h_pk j).1 z‖ ≤ 2 * (M : ℝ) * δ_pk := fun s z hnot ↦ by
    calc ‖∑ j ∈ s, c j * (h_pk j).1 z‖
        ≤ ∑ _j ∈ s, 2 * δ_pk := (norm_sum_le s _).trans (Finset.sum_le_sum fun j hj ↦ by
          rw [norm_mul]
          exact mul_le_mul (hc_2 j) (hh_off j z (hnot j hj)).le (norm_nonneg _) zero_le_two)
      _ = (s.card : ℝ) * (2 * δ_pk) := by simp
      _ ≤ 2 * (M : ℝ) * δ_pk := by
          have hcard : (s.card : ℝ) ≤ M := by exact_mod_cast (s.card_le_univ.trans_eq (by simp))
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hne_M1 : (M : ℝ) + 1 ≠ 0 := by positivity
  have h2M1_δ_σ : 2 * ((M : ℝ) + 1) * δ_pk ≤ σ / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (by field_simp [hne_M1]; ring)
  have h2M_le_2M1 : 2 * (M : ℝ) * δ_pk ≤ 2 * ((M : ℝ) + 1) * δ_pk :=
    mul_le_mul_of_nonneg_right (by linarith) hδ_pk_pos.le
  have h2M_δ_ε : 2 * (M : ℝ) * δ_pk ≤ ε_next / 2 :=
    h2M_le_2M1.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans_eq (by field_simp [hne_M1]; ring))
  have h2M_δ_Δ : 2 * (M : ℝ) * δ_pk ≤ gap_Δ :=
    h2M_le_2M1.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq (by field_simp [hne_M1]))
  refine ⟨S_next, ?_, fun z ↦ ?_, ?_⟩
  · have hμ_nn : 0 ≤ μ := (norm_nonneg S_cur).trans (le_max_left _ _)
    have hnorm_le : ‖S_next‖ ≤ 1 - σ / 2 := by
      refine (ContinuousMap.norm_le S_next.1 (by dsimp only [σ]; linarith)).mpr fun z ↦ ?_
      change ‖S_cur.1 z + f_step.1 z‖ ≤ 1 - σ / 2
      rw [hf_step_eval z]
      by_cases hex_i : ∃ i : Fin M, (S_part i).Nonempty ∧ z.1 ∈ U_part i
      · obtain ⟨i₀, hne_i₀, hz_Ui₀⟩ := hex_i
        obtain ⟨hzb_mem, hc_eq⟩ := hne_spec i₀ hne_i₀
        have herase_not : ∀ j ∈ Finset.univ.erase i₀, z.1 ∉ U_part j := fun j hj ↦
          Set.disjoint_left.mp (hU_disj (Finset.ne_of_mem_erase hj).symm) hz_Ui₀
        let t : ℝ := ((h_pk i₀).1 z).re
        let s : ℝ := ((h_pk i₀).1 z).im
        have ht_nn : 0 ≤ t := hh_re i₀ z
        have ht_le1 : t ≤ 1 := (Complex.re_le_norm _).trans (hh_le1 i₀ z)
        have hs_abs : |s| < δ_pk := hh_im i₀ z
        have hh_decomp : (h_pk i₀).1 z = (t : ℂ) + (s : ℂ) * I := (re_add_im _).symm
        have hsum_split : S_cur.1 z + ∑ j : Fin M, c j * (h_pk j).1 z =
            (((1 - t : ℝ) : ℂ) * S_cur.1 (zb (z_base i₀)) +
              (t : ℂ) * ((r_next : ℂ) * φ (z_base i₀))) +
            (S_cur.1 z - S_cur.1 (zb (z_base i₀))) +
            c i₀ * ((s : ℂ) * I) +
            ∑ j ∈ Finset.univ.erase i₀, c j * (h_pk j).1 z := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hh_decomp, hc_eq, hψ_app]
          push_cast; ring
        have hconv_le : ‖(((1 - t : ℝ) : ℂ) * S_cur.1 (zb (z_base i₀)) +
            (t : ℂ) * ((r_next : ℂ) * φ (z_base i₀)))‖ ≤ μ := by
          calc ‖(((1 - t : ℝ) : ℂ) * S_cur.1 (zb (z_base i₀)) +
                (t : ℂ) * ((r_next : ℂ) * φ (z_base i₀)))‖
              ≤ ‖((1 - t : ℝ) : ℂ) * S_cur.1 (zb (z_base i₀))‖ +
                  ‖(t : ℂ) * ((r_next : ℂ) * φ (z_base i₀))‖ := norm_add_le _ _
            _ ≤ (1 - t) * μ + t * μ := by
                refine add_le_add ?_ ?_
                · rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht_le1)]
                  exact mul_le_mul_of_nonneg_left
                    ((norm_diskAlgebra_apply_le S_cur _).trans (le_max_left _ _))
                    (sub_nonneg.mpr ht_le1)
                · rw [norm_mul, Complex.norm_of_nonneg ht_nn, norm_mul,
                    Complex.norm_of_nonneg (hr_cur0.trans hr_le)]
                  exact mul_le_mul_of_nonneg_left
                    ((mul_le_of_le_one_right (hr_cur0.trans hr_le) (hφ _)).trans (le_max_right _ _))
                    ht_nn
            _ = μ := by ring
        have hdist_zb : dist z (zb (z_base i₀)) < δ_S := by
          have h1 : dist z.1 (z_base i₀).1 < 2 * η₀ := hU_rad hzb_mem hz_Ui₀
          have h2 : 2 * η₀ ≤ δ_S := by
            have : η₀ ≤ δ_S / 2 := min_le_left _ _; linarith
          exact h1.trans_le h2
        have hosc_le : ‖S_cur.1 z - S_cur.1 (zb (z_base i₀))‖ ≤ σ / 4 := by
          rw [← dist_eq_norm]
          exact (hδ_S hdist_zb).le.trans (min_le_left _ _)
        have him_err : ‖c i₀ * ((s : ℂ) * I)‖ ≤ 2 * δ_pk := by
          rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hc_2 i₀) hs_abs.le (abs_nonneg s) zero_le_two
        have herase_err := hsum_erase_le (Finset.univ.erase i₀) z herase_not
        rw [hsum_split]
        have htri4 : ‖(((1 - t : ℝ) : ℂ) * S_cur.1 (zb (z_base i₀)) +
              (t : ℂ) * ((r_next : ℂ) * φ (z_base i₀))) +
            (S_cur.1 z - S_cur.1 (zb (z_base i₀))) +
            c i₀ * ((s : ℂ) * I) +
            ∑ j ∈ Finset.univ.erase i₀, c j * (h_pk j).1 z‖ ≤
            μ + σ / 4 + 2 * δ_pk + 2 * (M : ℝ) * δ_pk := by
          refine (norm_add_le _ _).trans (add_le_add ?_ herase_err)
          refine (norm_add_le _ _).trans (add_le_add ?_ him_err)
          exact (norm_add_le _ _).trans (add_le_add hconv_le hosc_le)
        have hcombine : 2 * δ_pk + 2 * (M : ℝ) * δ_pk = 2 * ((M : ℝ) + 1) * δ_pk := by ring
        dsimp only [σ] at htri4 h2M1_δ_σ hcombine ⊢
        linarith
      · push Not at hex_i
        have hsum_all : ‖∑ j : Fin M, c j * (h_pk j).1 z‖ ≤ 2 * (M : ℝ) * δ_pk := by
          calc ‖∑ j : Fin M, c j * (h_pk j).1 z‖
              ≤ ∑ j : Fin M, ‖c j * (h_pk j).1 z‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin M, 2 * δ_pk := Finset.sum_le_sum fun j _ ↦ by
                by_cases hne_j : (S_part j).Nonempty
                · rw [norm_mul]
                  exact mul_le_mul (hc_2 j) (hh_off j z (hex_i j hne_j)).le
                    (norm_nonneg _) zero_le_two
                · rw [(hemp_spec j hne_j).1, zero_mul, norm_zero]; positivity
            _ = 2 * (M : ℝ) * δ_pk := by simp; ring
        have hSz : ‖S_cur.1 z‖ ≤ μ :=
          (norm_diskAlgebra_apply_le S_cur z).trans (le_max_left _ _)
        have h1 := (norm_add_le (S_cur.1 z) (∑ j : Fin M, c j * (h_pk j).1 z)).trans
          (add_le_add hSz (hsum_all.trans (h2M_le_2M1.trans h2M1_δ_σ)))
        dsimp only [σ] at h1 ⊢; linarith
    linarith
  · obtain ⟨i₀, hzi₀⟩ := hK_cov z.1 z.2
    have hne_i₀ : (S_part i₀).Nonempty := ⟨z.1, hzi₀⟩
    obtain ⟨hzb_mem, hc_eq⟩ := hne_spec i₀ hne_i₀
    have hh_val1 : (h_pk i₀).1 (zb z) = 1 := hh_on i₀ (zb z) hzi₀
    have herase_not : ∀ j ∈ Finset.univ.erase i₀, (zb z).1 ∉ U_part j := fun j hj ↦
      Set.disjoint_left.mp (hU_disj (Finset.ne_of_mem_erase hj).symm) (hSU i₀ hzi₀)
    change ‖(S_cur.1 (zb z) + f_step.1 (zb z)) - (r_next : ℂ) * φ z‖ ≤ ε_next
    rw [hf_step_eval (zb z), ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hh_val1, mul_one,
      hc_eq]
    have hrew : (S_cur.1 (zb z) + (ψ (z_base i₀) +
        ∑ j ∈ Finset.univ.erase i₀, c j * (h_pk j).1 (zb z))) - (r_next : ℂ) * φ z =
        (ψ (z_base i₀) - ψ z) + ∑ j ∈ Finset.univ.erase i₀, c j * (h_pk j).1 (zb z) := by
      rw [hψ_app, hψ_app]; ring
    rw [hrew]
    have hdist_z : dist (z_base i₀) z < δ_ψ :=
      (hS_diam hzb_mem hzi₀).trans_le (min_le_right _ _)
    have hψ_diff : ‖ψ (z_base i₀) - ψ z‖ ≤ ε_next / 2 := by
      rw [← dist_eq_norm]; exact (hδ_ψ hdist_z).le
    exact ((norm_add_le _ _).trans (add_le_add hψ_diff
      ((hsum_erase_le _ (zb z) herase_not).trans h2M_δ_ε))).trans_eq (add_halves ε_next)
  · rw [show S_next - S_cur = f_step from add_sub_cancel_left S_cur f_step]
    refine (ContinuousMap.norm_le f_step.1 (hB_ψ_nn.trans hΔ_gap.le)).mpr fun z ↦ ?_
    rw [hf_step_eval z]
    by_cases hex_i : ∃ i : Fin M, z.1 ∈ U_part i
    · obtain ⟨i₀, hz_Ui₀⟩ := hex_i
      have herase_not : ∀ j ∈ Finset.univ.erase i₀, z.1 ∉ U_part j := fun j hj ↦
        Set.disjoint_left.mp (hU_disj (Finset.ne_of_mem_erase hj).symm) hz_Ui₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hmain : ‖c i₀ * (h_pk i₀).1 z‖ ≤ B_ψ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hh_le1 i₀ z)).trans (hc_B i₀)
      exact ((norm_add_le _ _).trans (add_le_add hmain
        ((hsum_erase_le _ z herase_not).trans h2M_δ_Δ))).trans_eq (by dsimp only [gap_Δ]; ring)
    · push Not at hex_i
      exact ((hsum_erase_le Finset.univ z fun j _ ↦ hex_i j).trans h2M_δ_Δ).trans
        (by dsimp only [gap_Δ]; linarith)

/-- **Rudin–Carleson extension theorem on $\overline{B(0, 1)}$**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$ and every $\varphi \in BC(K)$
(`Complex.unitBallContinuousOn K`), there exists $f \in A(\mathbb{D})$ (`Complex.DiskAlgebra`)
satisfying $\|f\| \le 1$ and $f(z) = \varphi(z)$ for all $z \in K$. -/
theorem exists_diskAlgebra_extension_closedBall {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (φ : C(K, ℂ)) (hφ : φ ∈ unitBallContinuousOn K) :
    ∃ f : DiskAlgebra, ‖f‖ ≤ 1 ∧
      ∀ z : K, f.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ = φ z := by
  classical
  rcases isEmpty_or_nonempty K with _ | _
  · exact ⟨0, by simp, fun z ↦ isEmptyElim z⟩
  let r : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
  let ε_seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hr_le : ∀ k, r k ≤ r (k + 1) := fun k ↦ by
    dsimp only [r]
    have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    linarith
  have hr_lt1 : ∀ k, r (k + 1) < 1 := fun k ↦
    sub_lt_self 1 (pow_pos (by norm_num) (k + 1))
  have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦ pow_pos (by norm_num) (k + 2)
  have hgap : ∀ k, (r (k + 1) - r k) + ε_seq k < (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [r, ε_seq]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have heq : (1 - (1 / 2 : ℝ) ^ (k + 1) - (1 - (1 / 2 : ℝ) ^ k)) + (1 / 2 : ℝ) ^ (k + 2) =
        (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    rw [heq]; linarith
  let State : ℕ → Type := fun k ↦
    { S : DiskAlgebra // ‖S‖ < 1 ∧
      ∀ z : K, ‖S.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ - (r k : ℂ) * φ z‖ ≤ ε_seq k }
  have hstep : ∀ (k : ℕ) (st : State k),
      ∃ st' : State (k + 1), ‖st'.1 - st.1‖ ≤ (1 / 2 : ℝ) ^ k := fun k st ↦ by
    obtain ⟨S_next, h1, h2, h3⟩ := exists_diskAlgebra_bishop_step hK_sub hK_comp hK_null φ hφ
      st.1 st.2.1 (hr0 k) (hr_le k) (hr_lt1 k) (hε_pos (k + 1)) (hgap k) st.2.2
    exact ⟨⟨S_next, h1, h2⟩, h3⟩
  let seq : ∀ k : ℕ, State k := Nat.rec
    ⟨0, by simp, fun z ↦ by
      have hr0_eq : r 0 = 0 := by simp [r]
      rw [hr0_eq]; simp [(hε_pos 0).le]⟩
    (fun k st ↦ (hstep k st).choose)
  have hseq_dist : ∀ k : ℕ, dist (seq k).1 (seq (k + 1)).1 ≤ 1 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [one_mul, dist_comm, dist_eq_norm]
    exact (hstep k (seq k)).choose_spec
  have hcauchy : CauchySeq (fun k ↦ (seq k).1) :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) hseq_dist
  obtain ⟨f, hf_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, ?_, fun z ↦ ?_⟩
  · exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hf_lim)
      (Eventually.of_forall fun k ↦ (seq k).2.1.le)
  · let zb : closedBall (0 : ℂ) 1 := ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
    have hev_lim : Tendsto (fun k ↦ ((seq k).1).1 zb) atTop (𝓝 (f.1 zb)) :=
      ((diskAlgebraEvalCharacter zb).1.continuous.tendsto f).comp hf_lim
    have hr_lim : Tendsto (fun k ↦ (r k : ℂ) * φ z) atTop (𝓝 (φ z)) := by
      have h1 : Tendsto r atTop (𝓝 1) := by
        simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const (φ z)
    have hdiff_lim : Tendsto (fun k ↦ ((seq k).1).1 zb - (r k : ℂ) * φ z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (seq k).2.2 z) ?_
      have : ε_seq = fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ext k; dsimp only [ε_seq]; ring
      rw [this]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (1 / 4 : ℝ)
    exact tendsto_nhds_unique hev_lim (by simpa using hdiff_lim.add hr_lim)

/-- **Refutation of the unguarded Rudin–Carleson statement (`README.md#formalization-notes` #1)**:
omitting the
boundary range condition $\varphi(K) \subseteq T$ makes the Rudin–Carleson theorem false, as
witnessed by $K = \{1\}$, $T = \overline{B(0, 1)}$, and $\varphi \equiv 2$. -/
theorem not_rudin_carleson_without_mapsTo :
    ¬ ∀ (K T : Set ℂ) (hK_sub : K ⊆ sphere (0 : ℂ) 1),
      IsCompact K → μH[1] K = 0 → Nonempty (T ≃ₜ closedBall (0 : ℂ) 1) →
      ∀ φ : C(K, ℂ), ∃ f : DiskAlgebra,
        (∀ z : K, f.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ = φ z) ∧
        ∀ z : closedBall (0 : ℂ) 1, f.1 z ∈ T := by
  intro hall
  have hK_sub : ({(1 : ℂ)} : Set ℂ) ⊆ sphere (0 : ℂ) 1 := singleton_subset_iff.mpr (by simp)
  have hK_null : μH[1] ({(1 : ℂ)} : Set ℂ) = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    exact measure_singleton (1 : ℂ)
  let φ : C(↥({(1 : ℂ)} : Set ℂ), ℂ) := ContinuousMap.const _ (2 : ℂ)
  obtain ⟨f, hf_eq, hf_mem⟩ := hall {(1 : ℂ)} (closedBall (0 : ℂ) 1) hK_sub isCompact_singleton
    hK_null ⟨Homeomorph.refl _⟩ φ
  let z₀ : ↥({(1 : ℂ)} : Set ℂ) := ⟨1, mem_singleton 1⟩
  let zb : closedBall (0 : ℂ) 1 := ⟨1, sphere_subset_closedBall (hK_sub z₀.2)⟩
  have hval : f.1 zb = 2 := hf_eq z₀
  have hmem : (2 : ℂ) ∈ closedBall (0 : ℂ) 1 := hval ▸ hf_mem zb
  rw [mem_closedBall_zero_iff, Complex.norm_ofNat] at hmem
  norm_num at hmem

end ClosedBallExtension

/-! ### Conformal transfer to planar domains homeomorphic to $\overline{B(0, 1)}$ -/

section ConformalTransfer

private lemma hasContinuousLogOn_closedBall_of_ne_zero {g : closedBall (0 : ℂ) 1 → ℂ}
    (hg : Continuous g) (h0 : ∀ w, g w ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ w : closedBall (0 : ℂ) 1, exp (L w.1) = g w := by
  let scale : ℂ → ℝ := fun z ↦ max 1 ‖z‖
  have hscale_pos : ∀ z, 0 < scale z := fun z ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)
  have hretr_mem : ∀ z : ℂ, ((scale z : ℂ)⁻¹ * z) ∈ closedBall (0 : ℂ) 1 := fun z ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_of_nonneg (hscale_pos z).le,
      inv_mul_le_iff₀ (hscale_pos z), mul_one]
    exact le_max_right 1 ‖z‖
  let retr : ℂ → closedBall (0 : ℂ) 1 := fun z ↦ ⟨(scale z : ℂ)⁻¹ * z, hretr_mem z⟩
  have hretr_cont : Continuous retr := by
    refine Continuous.subtype_mk ?_ hretr_mem
    refine (Continuous.inv₀ ?_ fun z ↦ Complex.ofReal_ne_zero.mpr (hscale_pos z).ne').mul
      continuous_id
    exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  let G : ℂ → ℂ := g ∘ retr
  have hG_cont : Continuous G := hg.comp hretr_cont
  have hUc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    hG_cont.continuousOn (by rintro ⟨z, _, hz⟩; exact h0 (retr z) hz)
  refine ⟨L, continuousOn_univ.mp hLc, fun w ↦ ?_⟩
  have hscale_w : scale w.1 = 1 := max_eq_left (mem_closedBall_zero_iff.mp w.2)
  have hretr_w : retr w.1 = w := by
    apply Subtype.ext; change (scale w.1 : ℂ)⁻¹ * w.1 = w.1
    rw [hscale_w]; simp
  simpa only [Function.comp_apply, G, hretr_w] using hLeq (mem_univ w.1)

private lemma eq_filledHull_of_homeomorph_closedBall {T : Set ℂ}
    (e : closedBall (0 : ℂ) 1 ≃ₜ T) :
    ∃ C : Set ℂ, TauCeti.IsJordanCurve C ∧ T = TauCeti.filledHull C := by
  classical
  let E_ext : ℂ → ℂ := fun z ↦ if hz : z ∈ closedBall (0 : ℂ) 1 then (e ⟨z, hz⟩ : ℂ) else 0
  have hEc : ContinuousOn E_ext (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closedBall (0 : ℂ) 1).domRestrict E_ext = fun z ↦ (e z : ℂ) := by
      ext z; exact dite_eq_left_of_eq_true (eq_true z.2)
    exact heq ▸ continuous_subtype_val.comp e.continuous
  have hEi : InjOn E_ext (closedBall (0 : ℂ) 1) := fun x hx y hy hxy ↦ by
    simp only [E_ext, hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  let C : Set ℂ := E_ext '' sphere (0 : ℂ) 1
  have hC : TauCeti.IsJordanCurve C :=
    (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image
      (hEc.mono sphere_subset_closedBall) (hEi.mono sphere_subset_closedBall)
  have hC_sub_T : C ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [E_ext, sphere_subset_closedBall hz, ↓reduceDIte]
    exact (e ⟨z, sphere_subset_closedBall hz⟩).2
  have hfill_sub_T : TauCeti.filledHull C ⊆ T := fun p hp ↦ by
    by_contra hpT
    let g : closedBall (0 : ℂ) 1 → ℂ := fun w ↦ (e w : ℂ) - p
    have hg_cont : Continuous g := (continuous_subtype_val.comp e.continuous).sub continuous_const
    have hg_ne : ∀ w, g w ≠ 0 := fun w h0 ↦ hpT (sub_eq_zero.mp h0 ▸ (e w).2)
    obtain ⟨L, hL_cont, hL_exp⟩ := hasContinuousLogOn_closedBall_of_ne_zero hg_cont hg_ne
    let L_T : ℂ → ℂ := fun z ↦ if hz : z ∈ T then L (e.symm ⟨z, hz⟩).1 else 0
    have hLT_cont : ContinuousOn L_T T := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : T.domRestrict L_T = fun z : T ↦ L (e.symm z).1 := by
        ext z; exact dite_eq_left_of_eq_true (eq_true z.2)
      exact heq ▸ hL_cont.comp (continuous_subtype_val.comp e.symm.continuous)
    have hlog_T : TauCeti.HasContinuousLogOn (fun z ↦ z - p) T :=
      TauCeti.hasContinuousLogOn_iff.mpr ⟨L_T, hLT_cont, fun z hz ↦ by
        simp only [L_T, hz, ↓reduceDIte]
        have := hL_exp (e.symm ⟨z, hz⟩)
        simpa [g, e.apply_symm_apply] using this⟩
    have hnot := (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull
      hC.isClosed hC.isCompact.isBounded).mp (hlog_T.mono hC_sub_T)
    exact hnot hp
  let D : Set ℂ := E_ext '' ball (0 : ℂ) 1
  have hD_pre : IsPreconnected D :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image E_ext (hEc.mono ball_subset_closedBall)
  have hDC_disj : Disjoint D C := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hEi (ball_subset_closedBall hx) (sphere_subset_closedBall hy) hyx.symm
    subst hxy
    exact (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hy)
  obtain ⟨p, hp⟩ := hC.nonempty_filledHull_sdiff
  have hpD : p ∈ D := by
    have hpT : p ∈ T := hfill_sub_T hp.1
    let w : closedBall (0 : ℂ) 1 := e.symm ⟨p, hpT⟩
    have hw_eq : E_ext w.1 = p := by
      simp only [E_ext, w.2, ↓reduceDIte, w, e.apply_symm_apply]
    have hw_ball : w.1 ∈ ball (0 : ℂ) 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp w.2) with hlt | heq
      · exact mem_ball_zero_iff.mpr hlt
      · exact absurd ⟨w.1, mem_sphere_zero_iff_norm.mpr heq, hw_eq⟩ hp.2
    exact ⟨w.1, hw_ball, hw_eq⟩
  have hD_sub_fill : D ⊆ TauCeti.filledHull C :=
    hD_pre.subset_filledHull hDC_disj ⟨p, hpD, hp.1⟩
  have hT_sub_fill : T ⊆ TauCeti.filledHull C := fun z hz ↦ by
    let w : closedBall (0 : ℂ) 1 := e.symm ⟨z, hz⟩
    have hw_eq : E_ext w.1 = z := by
      simp only [E_ext, w.2, ↓reduceDIte, w, e.apply_symm_apply]
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp w.2) with hlt | heq
    · exact hD_sub_fill ⟨w.1, mem_ball_zero_iff.mpr hlt, hw_eq⟩
    · exact TauCeti.subset_filledHull ⟨w.1, mem_sphere_zero_iff_norm.mpr heq, hw_eq⟩
  exact ⟨C, hC, Subset.antisymm hT_sub_fill hfill_sub_T⟩

/-- **Rudin–Carleson theorem (repaired with boundary range hypothesis)**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, planar set $T \subseteq \mathbb{C}$
homeomorphic to $\overline{B(0, 1)}$, and continuous $\varphi \in C(K, \mathbb{C})$ satisfying
$\varphi(z) \in T$ for all $z \in K$, there exists $f \in A(\mathbb{D})$ (`Complex.DiskAlgebra`)
such that $f(z) = \varphi(z)$ on $K$ and $f(z) \in T$ for all $z \in \overline{B(0, 1)}$. -/
theorem exists_diskAlgebra_extension_of_homeomorph_closedBall {K T : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (φ : C(K, ℂ)) (hT : Nonempty (T ≃ₜ closedBall (0 : ℂ) 1))
    (hφT : ∀ z : K, φ z ∈ T) :
    ∃ f : DiskAlgebra,
      (∀ z : K, f.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ = φ z) ∧
      ∀ z : closedBall (0 : ℂ) 1, f.1 z ∈ T := by
  obtain ⟨e₀⟩ := hT
  obtain ⟨C, hC, hT_eq⟩ := eq_filledHull_of_homeomorph_closedBall e₀.symm
  obtain ⟨p, hp⟩ := hC.nonempty_filledHull_sdiff
  obtain ⟨Ψ, hΨ_cont, hΨ_diff, _, _, _, eΨ, heΨ⟩ :=
    hC.exists_homeomorph_closedBall_filledHull hp
  let eT : closedBall (0 : ℂ) 1 ≃ₜ T := eΨ.trans (Homeomorph.setCongr hT_eq.symm)
  have heT_apply : ∀ z : closedBall (0 : ℂ) 1, (eT z : ℂ) = Ψ z.1 := fun z ↦ heΨ z
  let φ₁ : C(K, ℂ) :=
    ⟨fun z ↦ (eT.symm ⟨φ z, hφT z⟩ : ℂ),
      continuous_subtype_val.comp (eT.symm.continuous.comp (φ.continuous.subtype_mk hφT))⟩
  have hφ₁_mem : φ₁ ∈ unitBallContinuousOn K := fun z ↦
    mem_closedBall_zero_iff.mp (eT.symm ⟨φ z, hφT z⟩).2
  obtain ⟨g, hg_norm, hg_ext⟩ :=
    exists_diskAlgebra_extension_closedBall hK_sub hK_comp hK_null φ₁ hφ₁_mem
  have hg_cb : ∀ z : closedBall (0 : ℂ) 1, g.1 z ∈ closedBall (0 : ℂ) 1 := fun z ↦
    mem_closedBall_zero_iff.mpr ((norm_diskAlgebra_apply_le g z).trans hg_norm)
  let f_map : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ Ψ (g.1 z), hΨ_cont.comp_continuous g.1.continuous hg_cb⟩
  have hf_diff : DifferentiableOn ℂ (diskZeroExtend f_map) (ball (0 : ℂ) 1) := by
    by_cases hmax : ∃ w₀ ∈ ball (0 : ℂ) 1, ‖diskZeroExtend g.1 w₀‖ = 1
    · obtain ⟨w₀, hw₀_ball, hw₀_norm⟩ := hmax
      have hisMax : IsMaxOn (norm ∘ diskZeroExtend g.1) (ball (0 : ℂ) 1) w₀ := fun w hw ↦ by
        change ‖diskZeroExtend g.1 w‖ ≤ ‖diskZeroExtend g.1 w₀‖
        rw [hw₀_norm, diskZeroExtend_of_mem g.1 (ball_subset_closedBall hw)]
        exact (norm_diskAlgebra_apply_le g _).trans hg_norm
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball g.2 hw₀_ball hisMax
      refine (differentiableOn_const (Ψ (diskZeroExtend g.1 w₀))).congr fun w hw ↦ ?_
      rw [diskZeroExtend_of_mem f_map (ball_subset_closedBall hw)]
      change Ψ (g.1 ⟨w, ball_subset_closedBall hw⟩) = Ψ (diskZeroExtend g.1 w₀)
      rw [← diskZeroExtend_of_mem g.1 (ball_subset_closedBall hw), hconst hw]
      rfl
    · push Not at hmax
      have hmaps_ball : MapsTo (diskZeroExtend g.1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
        fun w hw ↦ by
          rw [mem_ball_zero_iff]
          have hle : ‖diskZeroExtend g.1 w‖ ≤ 1 := by
            rw [diskZeroExtend_of_mem g.1 (ball_subset_closedBall hw)]
            exact (norm_diskAlgebra_apply_le g _).trans hg_norm
          exact lt_of_le_of_ne hle (hmax w hw)
      refine (hΨ_diff.comp g.2 hmaps_ball).congr fun w hw ↦ ?_
      rw [diskZeroExtend_of_mem f_map (ball_subset_closedBall hw), Function.comp_apply,
        diskZeroExtend_of_mem g.1 (ball_subset_closedBall hw)]
      rfl
  let f : DiskAlgebra := ⟨f_map, hf_diff⟩
  refine ⟨f, fun z ↦ ?_, fun z ↦ ?_⟩
  · let zb : closedBall (0 : ℂ) 1 := ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
    change Ψ (g.1 zb) = φ z
    rw [hg_ext z]
    change Ψ (eT.symm ⟨φ z, hφT z⟩).1 = φ z
    rw [← heT_apply (eT.symm ⟨φ z, hφT z⟩), eT.apply_symm_apply]
  · change Ψ (g.1 z) ∈ T
    rw [← heT_apply ⟨g.1 z, hg_cb z⟩]
    exact (eT ⟨g.1 z, hg_cb z⟩).2

end ConformalTransfer

end Papers.arxiv_2511_06543
