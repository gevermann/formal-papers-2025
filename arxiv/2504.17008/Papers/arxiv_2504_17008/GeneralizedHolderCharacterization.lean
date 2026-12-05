module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, "Relationship between
   Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization",
   arXiv:2504.17008 (v1), https://arxiv.org/abs/2504.17008. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17008.XiHolderGeneralization

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section 5 & Appendices E–F: Characterization of the Generalized Hölder Score

This module formalizes Assumption 1 (`\label{assumption:holder_form}`), Lemma 1
(`\label{lemma:relation_V_and_U}`), Lemma 2 (`\label{lemma:Kanamori}`, derived from properness of
composite scoring rules), Theorem 4 (`\label{thm:formula_V_and_U}` & Appendix E eqs. (30)–(37)),
and Theorem 5 (`\label{thm:H_FDP_nonnegative}` & Appendix F, including the counterexample
for fixed $\eta$ and its sharp universal-$\eta$ repair) of Masahiro Kobayashi,
*Relationship between Hölder Divergence and Functional Density Power Divergence: Intersection and
Generalization* (`arXiv:2504.17008v1`), together with joint intended-domain non-vacuity witnesses
on Lebesgue measure.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Section 5 & Appendix E: Assumption 1 and Lemma 1 (`\label{lemma:relation_V_and_U}`) -/

section Assumption1AndLemma1

/-- **Assumption 1 (`\label{assumption:holder_form}`)**:
The functions $u, v : \mathbb{R} \to \mathbb{R}$ are continuous and strictly increasing,
$V(0) = 0$ (Kanamori & Fujisawa Assumption 4.2(b)), and for every nonnegative non-null function
$g \in \mathcal{L}_0(\mathrm{volume})$ on $\mathbb{R}$ for which both integrals exist,
$$u(\langle g U(g) \rangle) = v(\langle V(g) \rangle).$$ -/
structure HolderFormAssumption (u v U V : ℝ → ℝ) : Prop where
  continuous_u : Continuous u
  strictMono_u : StrictMono u
  continuous_v : Continuous v
  strictMono_v : StrictMono v
  V_zero : V 0 = 0
  self_integral_eq : ∀ g : ℝ → ℝ, g ∈ NonnegFunctionClass (volume : Measure ℝ) →
    Integrable (fun x ↦ g x * U (g x)) (volume : Measure ℝ) →
    Integrable (fun x ↦ V (g x)) (volume : Measure ℝ) →
    u (∫ x, g x * U (g x) ∂(volume : Measure ℝ)) = v (∫ x, V (g x) ∂(volume : Measure ℝ))

private theorem twoSetStep_comp_eq {X : Type*} {A₁ A₂ : Set X} (hdisj : Disjoint A₁ A₂)
    (F : ℝ → ℝ) (hF0 : F 0 = 0) (c₁ c₂ : ℝ) :
    (fun x ↦ F (twoSetStep A₁ A₂ c₁ c₂ x)) = twoSetStep A₁ A₂ (F c₁) (F c₂) := by
  ext x; by_cases hx₁ : x ∈ A₁
  · rw [twoSetStep_apply_of_mem_left hdisj _ _ hx₁,
      twoSetStep_apply_of_mem_left hdisj _ _ hx₁]
  · by_cases hx₂ : x ∈ A₂
    · rw [twoSetStep_apply_of_mem_right hdisj _ _ hx₂,
        twoSetStep_apply_of_mem_right hdisj _ _ hx₂]
    · rw [twoSetStep_apply_of_notMem _ _ hx₁ hx₂,
        twoSetStep_apply_of_notMem _ _ hx₁ hx₂, hF0]

private theorem twoSetStep_Icc_Ioc_mem_nonneg {k₁ k₂ c₁ c₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    twoSetStep (Icc (0 : ℝ) k₁) (Ioc k₁ (k₁ + k₂)) c₁ c₂ ∈
      NonnegFunctionClass (volume : Measure ℝ) := by
  refine ⟨((measurable_const.indicator measurableSet_Icc).add
      (measurable_const.indicator measurableSet_Ioc)).aemeasurable,
    Filter.Eventually.of_forall fun x ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ hc₁.le) x)
      (indicator_nonneg (fun _ _ ↦ hc₂) x), ?_⟩
  intro hae0
  have hint := integral_twoSetStep (ν := (volume : Measure ℝ))
    (A₁ := Icc 0 k₁) (A₂ := Ioc k₁ (k₁ + k₂))
    measurableSet_Icc measurableSet_Ioc (by simp) (by simp) c₁ c₂
  rw [integral_congr_ae hae0, integral_zero] at hint
  have h1 : (volume : Measure ℝ).real (Icc 0 k₁) = k₁ := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hk₁.le]
  have h2 : (volume : Measure ℝ).real (Ioc k₁ (k₁ + k₂)) = k₂ := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hk₂]
  rw [h1, h2] at hint
  nlinarith

/-- Testing Assumption 1 on the weighted two-set step function
$c_1 \mathbf{1}_{[0, k_1]} + c_2 \mathbf{1}_{(k_1, k_1 + k_2]}$ yields
$u(k_1 c_1 U(c_1) + k_2 c_2 U(c_2)) = v(k_1 V(c_1) + k_2 V(c_2))$. -/
theorem HolderFormAssumption.weighted_two_step_eq {u v U V : ℝ → ℝ}
    (hA : HolderFormAssumption u v U V) {k₁ k₂ c₁ c₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    u (k₁ * (c₁ * U c₁) + k₂ * (c₂ * U c₂)) = v (k₁ * V c₁ + k₂ * V c₂) := by
  let A₁ := Icc (0 : ℝ) k₁
  let A₂ := Ioc k₁ (k₁ + k₂)
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
  let g := twoSetStep A₁ A₂ c₁ c₂
  have hg_mem : g ∈ NonnegFunctionClass (volume : Measure ℝ) :=
    twoSetStep_Icc_Ioc_mem_nonneg hk₁ hk₂ hc₁ hc₂
  have hgu : (fun x ↦ g x * U (g x)) = twoSetStep A₁ A₂ (c₁ * U c₁) (c₂ * U c₂) :=
    twoSetStep_comp_eq hdisj (fun z ↦ z * U z) (by simp) c₁ c₂
  have hgV : (fun x ↦ V (g x)) = twoSetStep A₁ A₂ (V c₁) (V c₂) :=
    twoSetStep_comp_eq hdisj V hA.V_zero c₁ c₂
  have h1 := hA.self_integral_eq g hg_mem
    (hgu ▸ integrable_twoSetStep measurableSet_Icc measurableSet_Ioc (by simp) (by simp) _ _)
    (hgV ▸ integrable_twoSetStep measurableSet_Icc measurableSet_Ioc (by simp) (by simp) _ _)
  rw [hgu, hgV,
    integral_twoSetStep measurableSet_Icc measurableSet_Ioc (by simp) (by simp),
    integral_twoSetStep measurableSet_Icc measurableSet_Ioc (by simp) (by simp)] at h1
  have hr₁ : (volume : Measure ℝ).real A₁ = k₁ := by
    simp [A₁, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hk₁.le]
  have hr₂ : (volume : Measure ℝ).real A₂ = k₂ := by
    simp [A₂, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hk₂]
  rw [hr₁, hr₂] at h1
  simpa [mul_comm] using h1

/-- Constant step function $c \mathbf{1}_{[0, k]}$ ($c > 0, k > 0$) under Assumption 1
(Appendix E, lines 658–669): $u(k c U(c)) = v(k V(c))$. -/
theorem HolderFormAssumption.scale_step_eq {u v U V : ℝ → ℝ}
    (hA : HolderFormAssumption u v U V) {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    u (k * (c * U c)) = v (k * V c) := by
  have h := hA.weighted_two_step_eq hk le_rfl hc le_rfl
  simpa using h

/-- Sending $k \to 0^+$ in `scale_step_eq` gives $u(0) = v(0)$. -/
theorem HolderFormAssumption.zero_eq {u v U V : ℝ → ℝ}
    (hA : HolderFormAssumption u v U V) : u 0 = v 0 := by
  have hseq : ∀ n : ℕ,
      u ((1 / ((n : ℝ) + 1)) * (1 * U 1)) = v ((1 / ((n : ℝ) + 1)) * V 1) := fun n ↦
    hA.scale_step_eq (by positivity) one_pos
  have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs : Tendsto (fun n : ℕ ↦ u ((1 / ((n : ℝ) + 1)) * (1 * U 1))) atTop (𝓝 (u 0)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (1 * U 1)) atTop (𝓝 0) := by
      simpa [zero_mul] using h0.mul_const (1 * U 1)
    exact (hA.continuous_u.continuousAt (x := 0)).tendsto.comp h1
  have hrhs : Tendsto (fun n : ℕ ↦ v ((1 / ((n : ℝ) + 1)) * V 1)) atTop (𝓝 (v 0)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * V 1) atTop (𝓝 0) := by
      simpa [zero_mul] using h0.mul_const (V 1)
    exact (hA.continuous_v.continuousAt (x := 0)).tendsto.comp h1
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hseq n).symm)

/-- Unit-interval identity eq. (30) (`\label{eq:unit_int_func}`):
$u(c U(c)) = v(V(c))$ for all $c \ge 0$. -/
theorem HolderFormAssumption.unit_step_eq {u v U V : ℝ → ℝ}
    (hA : HolderFormAssumption u v U V) {c : ℝ} (hc : 0 ≤ c) :
    u (c * U c) = v (V c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_mul, hA.V_zero]; exact hA.zero_eq
  · simpa using hA.scale_step_eq one_pos hc_pos

/-- Two-step unit-interval convex-combination identity (Appendix E, line 691):
$u(t c_1 U(c_1) + (1 - t) c_2 U(c_2)) = v(t V(c_1) + (1 - t) V(c_2))$ for all $c_1, c_2 \ge 0$
and $t \in [0, 1]$. -/
theorem HolderFormAssumption.two_step_eq {u v U V : ℝ → ℝ}
    (hA : HolderFormAssumption u v U V) {c₁ c₂ t : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    u (t * (c₁ * U c₁) + (1 - t) * (c₂ * U c₂)) = v (t * V c₁ + (1 - t) * V c₂) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · simpa using hA.unit_step_eq hc₂
  · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · simpa using hA.unit_step_eq hc₁
    · rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
      · rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
        · simp [hA.V_zero, hA.zero_eq]
        · simpa [hA.V_zero] using hA.scale_step_eq (sub_pos.2 ht1_lt) hc₂_pos
      · exact hA.weighted_two_step_eq ht0_pos (sub_nonneg.2 ht1) hc₁_pos hc₂

/-- **Lemma 1 (`\label{lemma:relation_V_and_U}` & Appendix E eqs. (30)–(32))**:
Under Assumption 1 (`HolderFormAssumption u v U V`) with $V(c_0) \neq 0$ for some $c_0 > 0$,
there exists a positive constant $a > 0$ (hence $a \neq 0$) such that:
1. $z U(z) = a V(z)$ for all $z \ge 0$ (with $b = 0$ forced by $V(0) = 0$), and
2. $u(a y) = v(y)$ for every $y \in \mathbb{R}$ with $y \cdot V(c_0) \ge 0$ (in particular, for
   every $y = I \cdot V(c)$ with $c > 0$ and $I \ge 0$). -/
theorem lemma_relation_V_and_U {u v U V : ℝ → ℝ}
    (hA : HolderFormAssumption u v U V) {c₀ : ℝ} (hc₀ : 0 < c₀) (hVc₀ : V c₀ ≠ 0) :
    ∃ a > 0,
      (∀ z : ℝ, 0 ≤ z → z * U z = a * V z) ∧
      (∀ y : ℝ, 0 ≤ y * V c₀ → u (a * y) = v y) := by
  set a := (c₀ * U c₀) / V c₀
  have ha_pos : 0 < a := by
    dsimp [a]
    rcases lt_or_gt_of_ne hVc₀ with hneg | hpos
    · have hv_lt : v (V c₀) < v 0 := hA.strictMono_v hneg
      rw [← hA.unit_step_eq hc₀.le, ← hA.zero_eq] at hv_lt
      have hu_lt : c₀ * U c₀ < 0 := hA.strictMono_u.lt_iff_lt.1 hv_lt
      exact div_pos_of_neg_of_neg hu_lt hneg
    · have hv_lt : v 0 < v (V c₀) := hA.strictMono_v hpos
      rw [← hA.zero_eq, ← hA.unit_step_eq hc₀.le] at hv_lt
      have hu_lt : 0 < c₀ * U c₀ := hA.strictMono_u.lt_iff_lt.1 hv_lt
      exact div_pos hu_lt hpos
  have huv_sign : ∀ y : ℝ, 0 ≤ y * V c₀ → u (a * y) = v y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy_ne
    · rw [mul_zero]; exact hA.zero_eq
    · set k := y / V c₀
      have hk_pos : 0 < k := by
        dsimp [k]
        have hsq : 0 < V c₀ * V c₀ := mul_self_pos.2 hVc₀
        have hne : y * V c₀ ≠ 0 := mul_ne_zero hy_ne hVc₀
        have hpos : 0 < y * V c₀ := lt_of_le_of_ne hy hne.symm
        have hrew : y / V c₀ = (y * V c₀) / (V c₀ * V c₀) := by field_simp [hVc₀]
        rw [hrew]; exact div_pos hpos hsq
      have h1 := hA.scale_step_eq hk_pos hc₀
      have harg₁ : k * (c₀ * U c₀) = a * y := by dsimp [k, a]; field_simp [hVc₀]
      have harg₂ : k * V c₀ = y := by dsimp [k]; field_simp [hVc₀]
      rwa [harg₁, harg₂] at h1
  refine ⟨a, ha_pos, fun z hz ↦ ?_, huv_sign⟩
  set k₁ := |V z| / |V c₀| + 1
  have hk₁_pos : 0 < k₁ := by positivity
  have h1 := hA.weighted_two_step_eq hk₁_pos zero_le_one hc₀ hz
  have hsum_sign : 0 ≤ (k₁ * V c₀ + 1 * V z) * V c₀ := by
    have habs_ne : |V c₀| ≠ 0 := abs_ne_zero.2 hVc₀
    have hVsq : V c₀ * V c₀ = |V c₀| ^ 2 := by rw [sq_abs, sq]
    have h1' : k₁ * (V c₀ * V c₀) = |V z| * |V c₀| + |V c₀| ^ 2 := by
      dsimp [k₁]; rw [hVsq]; field_simp [habs_ne]
    have h2' : -(V z * V c₀) ≤ |V z| * |V c₀| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h3' : 0 ≤ |V c₀| ^ 2 := sq_nonneg _
    nlinarith
  have h2 := huv_sign (k₁ * V c₀ + 1 * V z) hsum_sign
  have hu_eq : u (k₁ * (c₀ * U c₀) + 1 * (z * U z)) = u (a * (k₁ * V c₀ + 1 * V z)) :=
    h1.trans h2.symm
  have hinj := hA.strictMono_u.injective hu_eq
  have hac : a * V c₀ = c₀ * U c₀ := div_mul_cancel₀ _ hVc₀
  have hlhs : a * (k₁ * V c₀ + 1 * V z) = k₁ * (c₀ * U c₀) + a * V z := by
    rw [mul_add, ← mul_assoc, mul_comm a k₁, mul_assoc, hac, one_mul]
  rw [hlhs, one_mul] at hinj
  exact add_left_cancel hinj

end Assumption1AndLemma1

/-! ### Section 5 & Appendix E: Lemma 2 (`\label{lemma:Kanamori}`) and Theorem 4 -/

section Lemma2AndTheorem4

/-- **Lemma 2 (`\label{lemma:Kanamori}`, Kanamori & Fujisawa [9])**:
Derived directly from properness of a composite scoring rule
`compositeScore (volume : Measure ℝ) U V T` on positive two-set step functions on
$[0, 1] \cup (1, 2]$ (with $V(0) = 0$): if $U, V$ are differentiable on $(0, \infty)$,
$T$ is Fréchet-differentiable with nonzero gradient at the achieved integral pairs, and
$U'(c_1) \neq 0, V'(c_1) \neq 0$ at some $c_1 > 0$, then there exists $m \neq 0$ such that
$$V'(z) = m z U'(z) \qquad \forall z > 0.$$ -/
theorem lemma_kanamori_euler_lagrange {U V : ℝ → ℝ} {T T₁ T₂ : ℝ → ℝ → ℝ}
    (hV0 : V 0 = 0)
    (hU_diff : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ U z)
    (hV_diff : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ V z)
    (hT_fderiv : ∀ x y : ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ T p.1 p.2)
      (T₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + T₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hT_grad : ∀ c₁ z : ℝ, 0 < c₁ → 0 < z →
      T₁ (c₁ * U c₁ + z * U z) (V c₁ + V z) ≠ 0 ∨
      T₂ (c₁ * U c₁ + z * U z) (V c₁ + V z) ≠ 0)
    (hproper : ∀ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ → 0 < c₂ → 0 < d₁ → 0 < d₂ →
      compositeScore (volume : Measure ℝ) U V T
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂)
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂) ≤
      compositeScore (volume : Measure ℝ) U V T
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂)
        (twoSetStep (Icc 0 1) (Ioc 1 2) d₁ d₂))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hUc₁ : deriv U c₁ ≠ 0) (hVc₁ : deriv V c₁ ≠ 0) :
    ∃ m ≠ 0, ∀ z : ℝ, 0 < z → deriv V z = m * (z * deriv U z) := by
  let A₁ := Icc (0 : ℝ) 1
  let A₂ := Ioc (1 : ℝ) 2
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
  have hr₁ : (volume : Measure ℝ).real A₁ = 1 := by simp [A₁, Measure.real, Real.volume_Icc]
  have hr₂ : (volume : Measure ℝ).real A₂ = 1 := by
    simp [A₂, Measure.real, Real.volume_Ioc]; norm_num
  have hscore_eval : ∀ a₁ a₂ b₁ b₂ : ℝ,
      compositeScore (volume : Measure ℝ) U V T
        (twoSetStep A₁ A₂ a₁ a₂) (twoSetStep A₁ A₂ b₁ b₂) =
        T (a₁ * U b₁ + a₂ * U b₂) (V b₁ + V b₂) := by
    intro a₁ a₂ b₁ b₂
    rw [compositeScore_def]
    have hgu : (fun x ↦ twoSetStep A₁ A₂ a₁ a₂ x * U (twoSetStep A₁ A₂ b₁ b₂ x)) =
        twoSetStep A₁ A₂ (a₁ * U b₁) (a₂ * U b₂) := by
      ext x; by_cases hx₁ : x ∈ A₁
      · rw [twoSetStep_apply_of_mem_left hdisj _ _ hx₁,
          twoSetStep_apply_of_mem_left hdisj _ _ hx₁,
          twoSetStep_apply_of_mem_left hdisj _ _ hx₁]
      · by_cases hx₂ : x ∈ A₂
        · rw [twoSetStep_apply_of_mem_right hdisj _ _ hx₂,
            twoSetStep_apply_of_mem_right hdisj _ _ hx₂,
            twoSetStep_apply_of_mem_right hdisj _ _ hx₂]
        · rw [twoSetStep_apply_of_notMem _ _ hx₁ hx₂, zero_mul,
            twoSetStep_apply_of_notMem _ _ hx₁ hx₂]
    have hgV : (fun x ↦ V (twoSetStep A₁ A₂ b₁ b₂ x)) = twoSetStep A₁ A₂ (V b₁) (V b₂) :=
      twoSetStep_comp_eq hdisj V hV0 b₁ b₂
    rw [hgu, hgV,
      integral_twoSetStep measurableSet_Icc measurableSet_Ioc (by simp) (by simp),
      integral_twoSetStep measurableSet_Icc measurableSet_Ioc (by simp) (by simp),
      hr₁, hr₂, mul_one, mul_one, mul_one, mul_one]
  set m := deriv V c₁ / (c₁ * deriv U c₁)
  have hm_ne : m ≠ 0 := div_ne_zero hVc₁ (mul_ne_zero hc₁.ne' hUc₁)
  refine ⟨m, hm_ne, fun z hz ↦ ?_⟩
  set xg := c₁ * U c₁ + z * U z
  set yg := V c₁ + V z
  -- First perturbation: vary the first component c₁ ↦ c₁ + ε
  have hmin₁ : IsLocalMin (fun ε : ℝ ↦ T (c₁ * U (c₁ + ε) + z * U z) (V (c₁ + ε) + V z)) 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨c₁, hc₁, fun ε hε ↦ ?_⟩
    have hc₁ε : 0 < c₁ + ε := by
      rw [Real.dist_eq, sub_zero] at hε; linarith [(abs_lt.1 hε).1]
    have hp := hproper c₁ z (c₁ + ε) z hc₁ hz hc₁ε hz
    rw [hscore_eval, hscore_eval] at hp
    simpa using hp
  have hderiv₁ : HasDerivAt (fun ε : ℝ ↦ T (c₁ * U (c₁ + ε) + z * U z) (V (c₁ + ε) + V z))
      (T₁ xg yg * (c₁ * deriv U c₁) + T₂ xg yg * deriv V c₁) 0 := by
    have hshift : HasDerivAt (fun ε : ℝ ↦ c₁ + ε) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add c₁
    have hα : HasDerivAt (fun ε : ℝ ↦ c₁ * U (c₁ + ε) + z * U z) (c₁ * deriv U c₁) 0 := by
      have hU' : HasDerivAt (fun ε : ℝ ↦ U (c₁ + ε)) (deriv U c₁ * 1) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using (hU_diff c₁ hc₁).hasDerivAt) hshift
      simpa using (hU'.const_mul c₁).add_const (z * U z)
    have hβ : HasDerivAt (fun ε : ℝ ↦ V (c₁ + ε) + V z) (deriv V c₁) 0 := by
      have hV' : HasDerivAt (fun ε : ℝ ↦ V (c₁ + ε)) (deriv V c₁ * 1) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using (hV_diff c₁ hc₁).hasDerivAt) hshift
      simpa using hV'.add_const (V z)
    have hT' : HasFDerivAt (fun p : ℝ × ℝ ↦ T p.1 p.2)
        (T₁ xg yg • ContinuousLinearMap.fst ℝ ℝ ℝ + T₂ xg yg • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((fun ε : ℝ ↦ (c₁ * U (c₁ + ε) + z * U z, V (c₁ + ε) + V z)) 0) := by
      simpa [xg, yg] using hT_fderiv xg yg
    have hcomp := (hT'.comp (0 : ℝ) (hα.hasFDerivAt.prodMk hβ.hasFDerivAt)).hasDerivAt
    simpa [Function.comp_def] using hcomp
  have hstat₁ : T₁ xg yg * (c₁ * deriv U c₁) + T₂ xg yg * deriv V c₁ = 0 :=
    hmin₁.hasDerivAt_eq_zero hderiv₁
  -- Second perturbation: vary the second component z ↦ z + ε
  have hmin₂ : IsLocalMin (fun ε : ℝ ↦ T (c₁ * U c₁ + z * U (z + ε)) (V c₁ + V (z + ε))) 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨z, hz, fun ε hε ↦ ?_⟩
    have hzε : 0 < z + ε := by
      rw [Real.dist_eq, sub_zero] at hε; linarith [(abs_lt.1 hε).1]
    have hp := hproper c₁ z c₁ (z + ε) hc₁ hz hc₁ hzε
    rw [hscore_eval, hscore_eval] at hp
    simpa using hp
  have hderiv₂ : HasDerivAt (fun ε : ℝ ↦ T (c₁ * U c₁ + z * U (z + ε)) (V c₁ + V (z + ε)))
      (T₁ xg yg * (z * deriv U z) + T₂ xg yg * deriv V z) 0 := by
    have hshift : HasDerivAt (fun ε : ℝ ↦ z + ε) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add z
    have hα : HasDerivAt (fun ε : ℝ ↦ c₁ * U c₁ + z * U (z + ε)) (z * deriv U z) 0 := by
      have hU' : HasDerivAt (fun ε : ℝ ↦ U (z + ε)) (deriv U z * 1) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using (hU_diff z hz).hasDerivAt) hshift
      simpa using (hU'.const_mul z).const_add (c₁ * U c₁)
    have hβ : HasDerivAt (fun ε : ℝ ↦ V c₁ + V (z + ε)) (deriv V z) 0 := by
      have hV' : HasDerivAt (fun ε : ℝ ↦ V (z + ε)) (deriv V z * 1) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using (hV_diff z hz).hasDerivAt) hshift
      simpa using hV'.const_add (V c₁)
    have hT' : HasFDerivAt (fun p : ℝ × ℝ ↦ T p.1 p.2)
        (T₁ xg yg • ContinuousLinearMap.fst ℝ ℝ ℝ + T₂ xg yg • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((fun ε : ℝ ↦ (c₁ * U c₁ + z * U (z + ε), V c₁ + V (z + ε))) 0) := by
      simpa [xg, yg] using hT_fderiv xg yg
    have hcomp := (hT'.comp (0 : ℝ) (hα.hasFDerivAt.prodMk hβ.hasFDerivAt)).hasDerivAt
    simpa [Function.comp_def] using hcomp
  have hstat₂ : T₁ xg yg * (z * deriv U z) + T₂ xg yg * deriv V z = 0 :=
    hmin₂.hasDerivAt_eq_zero hderiv₂
  -- Eliminate (T₁ xg yg, T₂ xg yg) ≠ (0, 0) from the 2×2 homogeneous linear system
  have hT₂_ne : T₂ xg yg ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hstat₁
    rcases mul_eq_zero.1 hstat₁ with hT₁0 | hU0
    · exact (hT_grad c₁ z hc₁ hz).elim (fun h ↦ h hT₁0) (fun h ↦ h h0)
    · exact mul_ne_zero hc₁.ne' hUc₁ hU0
  have hratio : T₁ xg yg = - m * T₂ xg yg := by
    dsimp [m]
    have hcU : c₁ * deriv U c₁ ≠ 0 := mul_ne_zero hc₁.ne' hUc₁
    field_simp [hcU]; linarith
  rw [hratio] at hstat₂
  have hfac : T₂ xg yg * (deriv V z - m * (z * deriv U z)) = 0 := by linarith
  have hzero := (mul_eq_zero.1 hfac).resolve_left hT₂_ne
  linarith

/-- Elementary ODE uniqueness on $(0, \infty)$: if $q : \mathbb{R} \to \mathbb{R}$ has derivative
$0$ at every $x > 0$, then $q(z) = q(1)$ for all $z > 0$. -/
theorem eq_at_one_of_hasDerivAt_zero_on_Ioi {q : ℝ → ℝ}
    (hq : ∀ x : ℝ, 0 < x → HasDerivAt q 0 x) {z : ℝ} (hz : 0 < z) :
    q z = q 1 := by
  have hcont : ContinuousOn q (Ioi 0) := fun x hx ↦
    (hq x hx).continuousAt.continuousWithinAt
  rcases lt_trichotomy z 1 with hlt | rfl | hgt
  · obtain ⟨c, ⟨_hc_gt, _hc_lt⟩, hslope⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) hlt
      (hcont.mono fun x hx ↦ lt_of_lt_of_le hz hx.1)
      (fun x hx ↦ hq x (lt_trans hz hx.1))
    have hsub : q 1 - q z = 0 := (div_eq_zero_iff.1 hslope.symm).resolve_right (by linarith)
    linarith
  · rfl
  · obtain ⟨c, ⟨_hc_gt, _hc_lt⟩, hslope⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) hgt
      (hcont.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
      (fun x hx ↦ hq x (lt_trans zero_lt_one hx.1))
    have hsub : q z - q 1 = 0 := (div_eq_zero_iff.1 hslope.symm).resolve_right (by linarith)
    linarith

/-- **Theorem 4 (`\label{thm:formula_V_and_U}`, core ODE derivation — deriving $a m \neq 1$ and
$\gamma = 1 / (a m - 1) > 0$ from Kanamori & Fujisawa Assumption 4.2(b))**:
From $z U(z) = a V(z)$ ($a \neq 0$), $V'(z) = m z U'(z)$ ($m \neq 0$), $U(1) \neq 0$, and the
existence of $\lim_{z \to 0^+} V'(z)$ (Appendix E, lines 751–752), both $a m \neq 1$ and
$\gamma = 1 / (a m - 1) > 0$ follow automatically, and $U(z) = c z^\gamma$,
$V(z) = (c / a) z^{1+\gamma}$ for all $z > 0$ with $c = U(1) \neq 0$. -/
theorem theorem_formula_V_and_U_of_euler_lagrange {U V : ℝ → ℝ} {a m : ℝ}
    (ha : a ≠ 0) (hm : m ≠ 0)
    (hzU : ∀ z : ℝ, 0 ≤ z → z * U z = a * V z)
    (hU_diff : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ U z)
    (hV_diff : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ V z)
    (hKanamori : ∀ z : ℝ, 0 < z → deriv V z = m * (z * deriv U z))
    (hU1 : U 1 ≠ 0)
    (hV'_lim : ∃ L : ℝ, Tendsto (deriv V) (𝓝[>] 0) (𝓝 L)) :
    let γ := 1 / (a * m - 1)
    let c := U 1
    0 < γ ∧ c ≠ 0 ∧
    (∀ z : ℝ, 0 < z → U z = c * z ^ γ) ∧
    (∀ z : ℝ, 0 < z → V z = (c / a) * z ^ (1 + γ)) := by
  dsimp only
  have hrel : ∀ z : ℝ, 0 < z → (a * m - 1) * (z * deriv U z) = U z := by
    intro z hz
    have hev : (fun w ↦ w * U w) =ᶠ[𝓝 z] fun w ↦ a * V w :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz) fun w hw ↦ hzU w (le_of_lt hw)
    have hd_lhs : HasDerivAt (fun w ↦ w * U w) (1 * U z + z * deriv U z) z :=
      (hasDerivAt_id z).mul (hU_diff z hz).hasDerivAt
    have hd_rhs : HasDerivAt (fun w ↦ a * V w) (a * deriv V z) z :=
      (hV_diff z hz).hasDerivAt.const_mul a
    have hderiv_eq : 1 * U z + z * deriv U z = a * deriv V z := by
      rw [← hd_lhs.deriv, hev.deriv_eq, hd_rhs.deriv]
    rw [one_mul, hKanamori z hz] at hderiv_eq; linarith
  have ham_ne : a * m - 1 ≠ 0 := by
    intro h0
    have h1 := hrel 1 zero_lt_one
    rw [h0, zero_mul] at h1
    exact hU1 h1.symm
  set γ := 1 / (a * m - 1)
  set c := U 1
  have hγ_ne : γ ≠ 0 := one_div_ne_zero ham_ne
  have hODE : ∀ z : ℝ, 0 < z → z * deriv U z = γ * U z := by
    intro z hz; dsimp [γ]
    rw [← hrel z hz, ← mul_assoc, one_div_mul_cancel ham_ne, one_mul]
  let q : ℝ → ℝ := fun z ↦ U z * z ^ (-γ)
  have hq_deriv : ∀ z : ℝ, 0 < z → HasDerivAt q 0 z := by
    intro z hz
    have hd := (hU_diff z hz).hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hz.ne'))
    have hval : deriv U z * z ^ (-γ) + U z * (-γ * z ^ (-γ - 1)) = 0 := by
      have hz_pow : z ^ (-γ) = z * z ^ (-γ - 1) := by
        have h1 : z * z ^ (-γ - 1) = z ^ (1 : ℝ) * z ^ (-γ - 1) := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hz]; ring_nf
      rw [hz_pow]
      have hlin : deriv U z * (z * z ^ (-γ - 1)) + U z * (-γ * z ^ (-γ - 1)) =
          (z * deriv U z - γ * U z) * z ^ (-γ - 1) := by ring
      rw [hlin, hODE z hz, sub_self, zero_mul]
    rwa [hval] at hd
  have hU_eq : ∀ z : ℝ, 0 < z → U z = c * z ^ γ := by
    intro z hz
    have hq_eq := eq_at_one_of_hasDerivAt_zero_on_Ioi hq_deriv hz
    dsimp [q] at hq_eq; rw [Real.one_rpow, mul_one] at hq_eq
    have hmul := congrArg (· * z ^ γ) hq_eq
    change (U z * z ^ (-γ)) * z ^ γ = c * z ^ γ at hmul
    rwa [mul_assoc, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  have hV_eq : ∀ z : ℝ, 0 < z → V z = (c / a) * z ^ (1 + γ) := by
    intro z hz
    have h1 := hzU z hz.le
    rw [hU_eq z hz] at h1
    have h2 : z * (c * z ^ γ) = c * z ^ (1 + γ) := by
      calc z * (c * z ^ γ) = c * (z ^ (1 : ℝ) * z ^ γ) := by rw [Real.rpow_one]; ring
        _ = c * z ^ (1 + γ) := by rw [← Real.rpow_add hz]
    rw [h2] at h1
    have h3 := congrArg (fun w ↦ w / a) h1.symm
    change (a * V z) / a = (c * z ^ (1 + γ)) / a at h3
    rw [mul_div_cancel_left₀ _ ha] at h3
    rw [h3, div_mul_eq_mul_div]
  -- Derive γ > 0 from the existence of lim_{z → 0⁺} V'(z)
  have hγ_pos : 0 < γ := by
    by_contra hle; push Not at hle
    have hγ_neg : γ < 0 := lt_of_le_of_ne hle hγ_ne
    have hnegγ_pos : 0 < -γ := neg_pos.2 hγ_neg
    have h1γ_ne : 1 + γ ≠ 0 := by
      dsimp [γ]
      have h1 : 1 + 1 / (a * m - 1) = (a * m) / (a * m - 1) := by field_simp [ham_ne]; ring
      rw [h1]; exact div_ne_zero (mul_ne_zero ha hm) ham_ne
    set k := (c / a) * (1 + γ)
    have hk_ne : k ≠ 0 := mul_ne_zero (div_ne_zero hU1 ha) h1γ_ne
    have hV'_eq : ∀ z : ℝ, 0 < z → deriv V z = k * z ^ γ := by
      intro z hz
      have hev : V =ᶠ[𝓝 z] fun w ↦ (c / a) * w ^ (1 + γ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz) fun w hw ↦ hV_eq w hw
      rw [hev.deriv_eq]
      have hd := (Real.hasDerivAt_rpow_const (p := 1 + γ) (Or.inl hz.ne')).const_mul (c / a)
      rw [hd.deriv, add_sub_cancel_left]; dsimp [k]; ring
    obtain ⟨L, hL⟩ := hV'_lim
    have hseq_pos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun _ ↦ by positivity
    have hseq_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hseq_pos)
    have hL_seq : Tendsto (fun n : ℕ ↦ |deriv V (1 / ((n : ℝ) + 1))|) atTop (𝓝 |L|) :=
      (continuous_abs.continuousAt.tendsto.comp (hL.comp hseq_tendsto))
    have hpow_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-γ)) atTop atTop :=
      (tendsto_rpow_atTop hnegγ_pos).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have habs_top : Tendsto (fun n : ℕ ↦ |deriv V (1 / ((n : ℝ) + 1))|) atTop atTop := by
      have hcongr : ∀ n : ℕ, |deriv V (1 / ((n : ℝ) + 1))| = |k| * ((n : ℝ) + 1) ^ (-γ) := by
        intro n
        rw [hV'_eq _ (hseq_pos n), abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hseq_pos n) γ),
          one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      exact (Tendsto.const_mul_atTop (abs_pos.2 hk_ne) hpow_top).congr fun n ↦ (hcongr n).symm
    have hlt_ev : ∀ᶠ n : ℕ in atTop, |L| + 1 < |deriv V (1 / ((n : ℝ) + 1))| :=
      habs_top.eventually (Filter.eventually_gt_atTop (|L| + 1))
    have hgt_ev : ∀ᶠ n : ℕ in atTop, |deriv V (1 / ((n : ℝ) + 1))| < |L| + 1 :=
      hL_seq.eventually (gt_mem_nhds (by linarith))
    obtain ⟨n, h1, h2⟩ := (hlt_ev.and hgt_ev).exists
    linarith
  exact ⟨hγ_pos, hU1, hU_eq, hV_eq⟩

/-- **Generalized Hölder–FDP composite score $S_{u, c, \eta, \gamma}(g, f)$ (eq. (11)
`\label{eq:H_FDP_score}`)**:
$$S_{u, c, \eta, \gamma}(g, f) =
\eta\left(\frac{u(c \langle g f^\gamma \rangle)}{u(c \langle f^{1+\gamma} \rangle)}\right)
u(c \langle f^{1+\gamma} \rangle).$$ -/
noncomputable def generalizedHolderScore {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (u : ℝ → ℝ) (c : ℝ) (η : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  η (u (c * crossPowerIntegral ν γ g f) / u (c * powerIntegral ν γ f)) *
    u (c * powerIntegral ν γ f)

/-- Substituting $U(z) = c z^\gamma$, $V(z) = (c/a) z^{1+\gamma}$, and $v(z) = u(a z)$ into
eq. (10) (`\label{eq:H_assump}`) yields eq. (11) (`\label{eq:H_FDP_score}`) (Appendix E, line
766). -/
theorem holderAssump_eq_generalizedHolderScore {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {u v : ℝ → ℝ} {a c γ : ℝ} (ha : a ≠ 0)
    (huv : ∀ z : ℝ, u (a * z) = v z) (η : ℝ → ℝ) (g f : X → ℝ) :
    η (u (c * crossPowerIntegral ν γ g f) / v ((c / a) * powerIntegral ν γ f)) *
        v ((c / a) * powerIntegral ν γ f) =
      generalizedHolderScore ν u c η γ g f := by
  dsimp [generalizedHolderScore]
  have harg : a * ((c / a) * powerIntegral ν γ f) = c * powerIntegral ν γ f := by
    rw [← mul_assoc, mul_div_cancel₀ _ ha]
  rw [← huv ((c / a) * powerIntegral ν γ f), harg]

/-- Setting $c = 1$ and replacing $u$ with $\xi$ in eq. (11) (`\label{eq:H_FDP_score}`) recovers
the $\xi$-Hölder score eq. (8) (`\label{eq:3HS}`) (Section 5, line 344). -/
theorem generalizedHolderScore_one_eq_xiHolderScore {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (ξ η : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) :
    generalizedHolderScore ν ξ 1 η γ g f = xiHolderScore ν η ξ γ g f := by
  simp [generalizedHolderScore, xiHolderScore_def]

/-- **Theorem 4 (`\label{thm:formula_V_and_U}`, end-to-end characterization)**:
Combining Assumption 1 (`HolderFormAssumption u v U V`), properness and regularity of the
composite scoring rule `compositeScore volume U V T` (Kanamori & Fujisawa Assumptions 4.1–4.2),
and $U(1) \neq 0$, there exist constants $a > 0$, $\gamma > 0$, and $c \neq 0$ such that
$U(z) = c z^\gamma$, $V(z) = (c / a) z^{1+\gamma}$ for all $z > 0$, and
$u(c I) = v((c / a) I)$ for all $I \ge 0$ (hence eq. (10) reduces to eq. (11)
`generalizedHolderScore`). -/
theorem theorem_formula_V_and_U {u v U V : ℝ → ℝ} {T T₁ T₂ : ℝ → ℝ → ℝ}
    (hA : HolderFormAssumption u v U V)
    (hU_diff : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ U z)
    (hV_diff : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ V z)
    (hT_fderiv : ∀ x y : ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ T p.1 p.2)
      (T₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + T₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hT_grad : ∀ c₁ z : ℝ, 0 < c₁ → 0 < z →
      T₁ (c₁ * U c₁ + z * U z) (V c₁ + V z) ≠ 0 ∨
      T₂ (c₁ * U c₁ + z * U z) (V c₁ + V z) ≠ 0)
    (hproper : ∀ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ → 0 < c₂ → 0 < d₁ → 0 < d₂ →
      compositeScore (volume : Measure ℝ) U V T
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂)
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂) ≤
      compositeScore (volume : Measure ℝ) U V T
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂)
        (twoSetStep (Icc 0 1) (Ioc 1 2) d₁ d₂))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hUc₁ : deriv U c₁ ≠ 0) (hVc₁ : deriv V c₁ ≠ 0)
    (hU1 : U 1 ≠ 0) (hV'_lim : ∃ L : ℝ, Tendsto (deriv V) (𝓝[>] 0) (𝓝 L)) :
    ∃ a > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ c ≠ (0 : ℝ),
      (∀ z : ℝ, 0 < z → U z = c * z ^ γ) ∧
      (∀ z : ℝ, 0 < z → V z = (c / a) * z ^ (1 + γ)) ∧
      (∀ I : ℝ, 0 ≤ I → u (c * I) = v ((c / a) * I)) := by
  have hV1_ne : V 1 ≠ 0 := by
    intro h0
    have h1 := hA.unit_step_eq zero_le_one
    rw [one_mul, h0, ← hA.zero_eq] at h1
    exact hU1 (hA.strictMono_u.injective h1)
  obtain ⟨a, ha_pos, hzU, huv_sign⟩ := lemma_relation_V_and_U hA one_pos hV1_ne
  obtain ⟨m, hm_ne, hKanamori⟩ :=
    lemma_kanamori_euler_lagrange hA.V_zero hU_diff hV_diff hT_fderiv hT_grad hproper
      hc₁ hUc₁ hVc₁
  obtain ⟨hγ_pos, hc_ne, hU_eq, hV_eq⟩ :=
    theorem_formula_V_and_U_of_euler_lagrange ha_pos.ne' hm_ne hzU hU_diff hV_diff hKanamori
      hU1 hV'_lim
  refine ⟨a, ha_pos, 1 / (a * m - 1), hγ_pos, U 1, hc_ne, hU_eq, hV_eq, fun I hI ↦ ?_⟩
  have hV1_val : V 1 = U 1 / a := by
    have h := hV_eq 1 zero_lt_one; rwa [Real.one_rpow, mul_one] at h
  have hsign : 0 ≤ ((U 1 / a) * I) * V 1 := by
    rw [hV1_val]
    have : U 1 / a * I * (U 1 / a) = (U 1 / a) ^ 2 * I := by ring
    rw [this]; exact mul_nonneg (sq_nonneg _) hI
  have h1 := huv_sign ((U 1 / a) * I) hsign
  have harg : a * ((U 1 / a) * I) = U 1 * I := by
    rw [← mul_assoc, mul_div_cancel₀ _ ha_pos.ne']
  rwa [harg] at h1

end Lemma2AndTheorem4

/-! ### Section 5 & Appendix F: Theorem 5.3 (`\label{thm:H_FDP_nonnegative}`) & Formalization
Note #2 -/

section Theorem5AndErratum2

variable {X : Type*} [MeasurableSpace X]

/-- Scaling invariance of `IsFDPDGenerator` under $z \mapsto c z$ for $c > 0$:
$\varphi_c(z) = \log u(c z)$ satisfies `IsFDPDGenerator` if and only if
$\varphi_1(z) = \log u(z)$ satisfies `IsFDPDGenerator`. -/
theorem isFDPDGenerator_log_comp_mul_iff {u : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    IsFDPDGenerator (fun z ↦ Real.log (u (c * z))) ↔
      IsFDPDGenerator (fun z ↦ Real.log (u z)) := by
  have hshift : ∀ t : ℝ, c * Real.exp t = Real.exp (t + Real.log c) := fun t ↦ by
    rw [Real.exp_add, Real.exp_log hc, mul_comm]
  constructor
  · intro h
    have hEq : (fun t ↦ Real.log (u (Real.exp t))) =
        fun t ↦ Real.log (u (c * Real.exp (t - Real.log c))) := by
      ext t; rw [hshift (t - Real.log c), sub_add_cancel]
    refine ⟨?_, ?_, ?_⟩
    · rw [hEq]; exact h.1.comp (continuous_id.sub continuous_const)
    · intro a b hab; rw [hEq]; dsimp only; exact h.2.1 (sub_lt_sub_right hab (Real.log c))
    · rw [hEq]
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have harg : a • x + b • y - Real.log c =
          a • (x - Real.log c) + b • (y - Real.log c) := by
        simp only [smul_eq_mul]
        calc a * x + b * y - Real.log c
            = a * x + b * y - (a + b) * Real.log c := by rw [hab, one_mul]
          _ = a * (x - Real.log c) + b * (y - Real.log c) := by ring
      dsimp only; rw [harg]; exact h.2.2.2 (mem_univ _) (mem_univ _) ha hb hab
  · intro h
    have hEq : (fun t ↦ Real.log (u (c * Real.exp t))) =
        fun t ↦ Real.log (u (Real.exp (t + Real.log c))) := by
      ext t; rw [hshift t]
    refine ⟨?_, ?_, ?_⟩
    · rw [hEq]; exact h.1.comp (continuous_id.add continuous_const)
    · intro a b hab; rw [hEq]; dsimp only; exact h.2.1 (add_lt_add_left hab (Real.log c))
    · rw [hEq]
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have harg : a • x + b • y + Real.log c =
          a • (x + Real.log c) + b • (y + Real.log c) := by
        simp only [smul_eq_mul]
        calc a * x + b * y + Real.log c
            = a * x + b * y + (a + b) * Real.log c := by rw [hab, one_mul]
          _ = a * (x + Real.log c) + b * (y + Real.log c) := by ring
      dsimp only; rw [harg]; exact h.2.2.2 (mem_univ _) (mem_univ _) ha hb hab

/-- **Theorem 5 (`\label{thm:H_FDP_nonnegative}`, sufficiency — properness)**:
If $c > 0$, `IsXiGenerator u`, and `IsHolderGenerator γ η` with $\gamma > 0$, then for all
$g, f \in \mathcal{F}_\gamma(\nu)$ with $\langle g f^\gamma \rangle > 0$,
$S_{u, c, \eta, \gamma}(g, g) \le S_{u, c, \eta, \gamma}(g, f)$. -/
theorem generalizedHolderScore_self_le (ν : Measure X) {u η : ℝ → ℝ} {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hu : IsXiGenerator u) (hη : IsHolderGenerator γ η)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    generalizedHolderScore ν u c η γ g g ≤ generalizedHolderScore ν u c η γ g f := by
  have huc : IsXiGenerator (fun z ↦ u (c * z)) :=
    ⟨fun z hz ↦ hu.1 _ (mul_nonneg hc.le hz),
     fun z hz ↦ hu.2.1 _ (mul_pos hc hz),
     (isFDPDGenerator_log_comp_mul_iff hc).2 hu.2.2⟩
  have hEq : generalizedHolderScore ν u c η γ = xiHolderScore ν η (fun z ↦ u (c * z)) γ := rfl
  rw [hEq, xiHolderScore_self ν hγ.le hη.1 hg.1.2.1 (huc.2.1 _ (powerIntegral_pos hg)).ne']
  have hnonneg := xiHolderDivergence_nonneg ν hγ hη huc hg hf hcross
  rw [xiHolderDivergence_def] at hnonneg; linarith

/-- **Theorem 5 (`\label{thm:H_FDP_nonnegative}`, sufficiency — strict properness on
$\mathcal{P}_\gamma$)**: Under the same hypotheses, for all $q, p \in \mathcal{P}_\gamma(\nu)$
with $\langle q p^\gamma \rangle > 0$,
$S_{u, c, \eta, \gamma}(q, p) = S_{u, c, \eta, \gamma}(q, q) \iff q =ᵐ[ν] p$. -/
theorem generalizedHolderScore_prob_eq_iff (ν : Measure X) {u η : ℝ → ℝ} {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hu : IsXiGenerator u) (hη : IsHolderGenerator γ η)
    {q p : X → ℝ} (hq : q ∈ PowerProbDistClass ν γ) (hp : p ∈ PowerProbDistClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ q p) :
    generalizedHolderScore ν u c η γ q p = generalizedHolderScore ν u c η γ q q ↔ q =ᵐ[ν] p := by
  have huc : IsXiGenerator (fun z ↦ u (c * z)) :=
    ⟨fun z hz ↦ hu.1 _ (mul_nonneg hc.le hz),
     fun z hz ↦ hu.2.1 _ (mul_pos hc hz),
     (isFDPDGenerator_log_comp_mul_iff hc).2 hu.2.2⟩
  have hEq : generalizedHolderScore ν u c η γ = xiHolderScore ν η (fun z ↦ u (c * z)) γ := rfl
  rw [hEq, ← sub_eq_zero, ← scoreDivergence_def,
    ← xiHolderDivergence_eq_scoreDivergence ν hγ.le hη.1 hq.1.1.2.1 p
      (huc.2.1 _ (powerIntegral_pos hq.1)).ne']
  exact xiHolderDivergence_prob_eq_zero_iff ν hγ hη huc hq hp hcross

/-- **Theorem 5 (`\label{thm:H_FDP_nonnegative}`, equivalence with FDPD for
$\eta(z) = -z^{1+\gamma}$)**:
When $\eta = \mathrm{psHolderEta}\ \gamma$, $c > 0$, and $u > 0$ on $(0, \infty)$,
$S_{u, c, \eta, \gamma}(g, g) \le S_{u, c, \eta, \gamma}(g, f)$ holds if and only if
$0 \le \mathrm{fdpDivergence}\ \nu\ (\mathrm{fun}\ z \mapsto \log u(c z))\ \gamma\ g\ f$. -/
theorem generalizedHolderScore_psEta_le_iff_fdpDivergence_nonneg (ν : Measure X)
    {u : ℝ → ℝ} {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hu_pos : ∀ z : ℝ, 0 < z → 0 < u z)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    generalizedHolderScore ν u c (psHolderEta γ) γ g g ≤
      generalizedHolderScore ν u c (psHolderEta γ) γ g f ↔
      0 ≤ fdpDivergence ν (fun z ↦ Real.log (u (c * z))) γ g f := by
  have hG : 0 < u (c * powerIntegral ν γ g) := hu_pos _ (mul_pos hc (powerIntegral_pos hg))
  have hC : 0 < u (c * crossPowerIntegral ν γ g f) := hu_pos _ (mul_pos hc hcross)
  have hF : 0 < u (c * powerIntegral ν γ f) := hu_pos _ (mul_pos hc (powerIntegral_pos hf))
  have hEq : generalizedHolderScore ν u c (psHolderEta γ) γ =
      xiHolderScore ν (psHolderEta γ) (fun z ↦ u (c * z)) γ := rfl
  rw [hEq, xiHolderScore_self ν hγ.le (isHolderGenerator_psHolderEta γ).1 hg.1.2.1 hG.ne',
    xiHolderScore_psEta_eq_neg_exp_neg_fdpScore_log ν (fun z ↦ u (c * z)) hγ hC hF,
    neg_le_neg_iff, ← Real.exp_log hG, Real.exp_le_exp,
    fdpDivergence_of_pos ν _ hγ, fdpScore_of_pos ν _ hγ]
  constructor <;> intro h
  · have hdiff : 0 ≤ Real.log (u (c * powerIntegral ν γ g)) -
        ((1 + γ) * Real.log (u (c * crossPowerIntegral ν γ g f)) -
          γ * Real.log (u (c * powerIntegral ν γ f))) := by linarith
    have hdiv := div_nonneg hdiff hγ.le
    have hident : (Real.log (u (c * powerIntegral ν γ g)) -
        ((1 + γ) * Real.log (u (c * crossPowerIntegral ν γ g f)) -
          γ * Real.log (u (c * powerIntegral ν γ f)))) / γ =
        1 / γ * Real.log (u (c * powerIntegral ν γ g)) -
          (1 + γ) / γ * Real.log (u (c * crossPowerIntegral ν γ g f)) +
          Real.log (u (c * powerIntegral ν γ f)) := by field_simp [hγ.ne']; ring
    rwa [hident] at hdiv
  · have hmul := mul_nonneg hγ.le h
    have hident : γ * (1 / γ * Real.log (u (c * powerIntegral ν γ g)) -
        (1 + γ) / γ * Real.log (u (c * crossPowerIntegral ν γ g f)) +
        Real.log (u (c * powerIntegral ν γ f))) =
        Real.log (u (c * powerIntegral ν γ g)) -
          ((1 + γ) * Real.log (u (c * crossPowerIntegral ν γ g f)) -
            γ * Real.log (u (c * powerIntegral ν γ f))) := by field_simp [hγ.ne']; ring
    rw [hident] at hmul; linarith

/-- **Counterexample for `README.md#formalization-notes` (Formalization Note #2 — Theorem 5.3
necessity for fixed
$\eta$)**:
Let $u(z) = \log(1 + z)$ for $z \ge 0$ (extended continuously and strictly monotonically to
$\mathbb{R}$ by $u(z) = z$ for $z < 0$), $c = 1 > 0$, and $\eta(z) = \gamma - (1 + \gamma) z$
(`dpdHolderEta γ`, an admissible Hölder generator for every $\gamma > 0$). Then on **every**
measure space $(X, \mathcal{B}, \nu)$:
1. $u$ is continuous and strictly increasing on $\mathbb{R}$ with $u([0, \infty)) \subseteq
   [0, \infty)$,
2. `generalizedHolderScore ν u 1 (dpdHolderEta γ) γ` is **strictly proper** on
   $(\mathcal{F}_\gamma(\nu), \mathcal{P}_\gamma(\nu))$ (Definition 1),
3. yet $\psi(z) = \log u(e^z) = \log \log(1 + e^z)$ is **not convex** on $\mathbb{R}$ (violating
   Theorem 5's necessity claim for fixed $\eta$; Appendix F line 777 erroneously deduces
   inequality (b) from $S(g, f) \ge S(g, g)$ for a single fixed $\eta$). -/
theorem bdpd_generalizedHolderScore_strictlyProper_not_logConvex (ν : Measure X)
    {γ : ℝ} (hγ : 0 < γ) :
    let u : ℝ → ℝ := fun z ↦ if 0 ≤ z then Real.log (1 + z) else z
    Continuous u ∧ StrictMono u ∧ (∀ z : ℝ, 0 ≤ z → 0 ≤ u z) ∧
    IsHolderGenerator γ (dpdHolderEta γ) ∧
    IsStrictlyProperScore ν (PowerIntegrableClass ν γ) (PowerProbDistClass ν γ)
      (generalizedHolderScore ν u 1 (dpdHolderEta γ) γ) ∧
    ¬ ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.log (u (Real.exp z))) := by
  dsimp only
  let u : ℝ → ℝ := fun z ↦ if 0 ≤ z then Real.log (1 + z) else z
  have hu_cont : Continuous u := by
    have hEq : u = fun z : ℝ ↦ if 0 ≤ z then Real.log (1 + max z 0) else z := by
      ext z; dsimp [u]; split_ifs with hz
      · rw [max_eq_left hz]
      · rfl
    rw [hEq]
    refine Continuous.if_le ?_ continuous_id continuous_const continuous_id fun z hz ↦ by
      simp [hz.symm]
    exact Continuous.log (continuous_const.add (continuous_id.max continuous_const)) fun z ↦ by
      linarith [le_max_right z (0 : ℝ)]
  have hu_mono : StrictMono u := by
    intro a b hab; dsimp [u]
    split_ifs with ha hb hb
    · exact Real.log_lt_log (by linarith) (by linarith)
    · linarith
    · have ha_neg : a < 0 := not_le.1 ha
      have hlog_nn : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
      linarith
    · exact hab
  have hu_nn : ∀ z : ℝ, 0 ≤ z → 0 ≤ u z := fun z hz ↦ by
    simp only [u, hz, ↓reduceIte]; exact Real.log_nonneg (by linarith)
  have hφ : IsFDPDGenerator (fun z : ℝ ↦ Real.log (1 + z)) := by
    simpa using isFDPDGenerator_bdpd (lam₁ := 1) (lam₂ := 1) zero_le_one one_pos
  have hφ0 : ∀ z : ℝ, 0 < z → Real.log (1 + (0 : ℝ)) < Real.log (1 + z) := fun z hz ↦
    Real.log_lt_log (by norm_num) (by linarith)
  have hscore_eq : ∀ g ∈ PowerIntegrableClass ν γ, ∀ f ∈ PowerIntegrableClass ν γ,
      generalizedHolderScore ν u 1 (dpdHolderEta γ) γ g f =
        fdpScore ν (fun z ↦ Real.log (1 + z)) γ g f := by
    intro g hg f hf
    have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
    have hC : 0 ≤ crossPowerIntegral ν γ g f := crossPowerIntegral_nonneg hg.1.2.1 hf.1.2.1
    have huF_pos : 0 < u (1 * powerIntegral ν γ f) := by
      simp only [u, one_mul, hF.le, ↓reduceIte]; exact Real.log_pos (by linarith)
    rw [generalizedHolderScore, dpdHolderEta_def, sub_mul, mul_assoc,
      div_mul_cancel₀ _ huF_pos.ne', fdpScore_of_pos ν _ hγ]
    simp only [u, one_mul, hF.le, hC, ↓reduceIte]
  have hproper : IsStrictlyProperScore ν (PowerIntegrableClass ν γ) (PowerProbDistClass ν γ)
      (generalizedHolderScore ν u 1 (dpdHolderEta γ) γ) := by
    refine ⟨fun g hg f hf ↦ ?_, fun q hq p hp ↦ ?_⟩
    · rw [hscore_eq g hg g hg, hscore_eq g hg f hf]
      have hnn := fdpDivergence_nonneg_of_lt_at_zero hφ hφ0 hγ hg hf
      rw [fdpDivergence_of_pos ν _ hγ] at hnn
      rw [fdpScore_of_pos ν _ hγ, fdpScore_of_pos ν _ hγ,
        crossPowerIntegral_self ν hγ.le hg.1.2.1]
      have hmul := mul_nonneg hγ.le hnn
      have hident : γ * (1 / γ * Real.log (1 + powerIntegral ν γ g) -
          (1 + γ) / γ * Real.log (1 + crossPowerIntegral ν γ g f) +
          Real.log (1 + powerIntegral ν γ f)) =
          Real.log (1 + powerIntegral ν γ g) -
            (1 + γ) * Real.log (1 + crossPowerIntegral ν γ g f) +
            γ * Real.log (1 + powerIntegral ν γ f) := by field_simp [hγ.ne']
      rw [hident] at hmul; linarith
    · rw [hscore_eq q hq.1 p hp.1, hscore_eq q hq.1 q hq.1,
        ← fdpDivergence_prob_eq_zero_iff_of_lt_at_zero hφ hφ0 hγ hq hp,
        fdpDivergence_of_pos ν _ hγ, fdpScore_of_pos ν _ hγ, fdpScore_of_pos ν _ hγ,
        crossPowerIntegral_self ν hγ.le hq.1.1.2.1]
      constructor <;> intro h
      · have hdiff : Real.log (1 + powerIntegral ν γ q) -
            (1 + γ) * Real.log (1 + crossPowerIntegral ν γ q p) +
            γ * Real.log (1 + powerIntegral ν γ p) = 0 := by linarith
        have hdiv := congrArg (· / γ) hdiff
        rw [zero_div] at hdiv
        have hident : (Real.log (1 + powerIntegral ν γ q) -
            (1 + γ) * Real.log (1 + crossPowerIntegral ν γ q p) +
            γ * Real.log (1 + powerIntegral ν γ p)) / γ =
            1 / γ * Real.log (1 + powerIntegral ν γ q) -
              (1 + γ) / γ * Real.log (1 + crossPowerIntegral ν γ q p) +
              Real.log (1 + powerIntegral ν γ p) := by field_simp [hγ.ne']
        rwa [hident] at hdiv
      · have hmul := congrArg (γ * ·) h
        rw [mul_zero] at hmul
        have hident : γ * (1 / γ * Real.log (1 + powerIntegral ν γ q) -
            (1 + γ) / γ * Real.log (1 + crossPowerIntegral ν γ q p) +
            Real.log (1 + powerIntegral ν γ p)) =
            Real.log (1 + powerIntegral ν γ q) -
              (1 + γ) * Real.log (1 + crossPowerIntegral ν γ q p) +
              γ * Real.log (1 + powerIntegral ν γ p) := by field_simp [hγ.ne']
        rw [hident] at hmul; linarith
  refine ⟨hu_cont, hu_mono, hu_nn, isHolderGenerator_dpdHolderEta hγ, hproper, ?_⟩
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (6 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have harg : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 6 = 3 := by norm_num
  rw [harg] at hmid
  simp only [(Real.exp_pos _).le, ↓reduceIte] at hmid
  have h0_pos : 0 < Real.log (1 + Real.exp 0) := Real.log_pos (by rw [Real.exp_zero]; norm_num)
  have h3_pos : 0 < Real.log (1 + Real.exp 3) := Real.log_pos (by linarith [Real.exp_pos 3])
  have h6_pos : 0 < Real.log (1 + Real.exp 6) := Real.log_pos (by linarith [Real.exp_pos 6])
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h0_lt : Real.log (1 + Real.exp 0) < 1 := by
    rw [Real.exp_zero, Real.log_lt_iff_lt_exp (by norm_num)]; linarith
  have h3_gt : (3 : ℝ) < Real.log (1 + Real.exp 3) := by
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 3])]; linarith
  have h6_lt : Real.log (1 + Real.exp 6) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by linarith [Real.exp_pos 6])]
    have h7 : Real.exp 7 = Real.exp 1 * Real.exp 6 := by
      rw [← Real.exp_add]; norm_num
    have h1_lt : (1 : ℝ) < Real.exp 6 := Real.one_lt_exp_iff.2 (by norm_num)
    rw [h7]; nlinarith
  have hprod_lt : Real.log (1 + Real.exp 0) * Real.log (1 + Real.exp 6) <
      (Real.log (1 + Real.exp 3)) ^ 2 := by nlinarith
  have hlog_lt := Real.log_lt_log (mul_pos h0_pos h6_pos) hprod_lt
  rw [Real.log_mul h0_pos.ne' h6_pos.ne', Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith

/-- **Sharp Repaired Theorem 5 (`\label{thm:H_FDP_nonnegative}`, repaired universal-$\eta$
characterization)**:
Let $\gamma > 0$, let $A_1, A_2 \subseteq X$ be two disjoint measurable sets of positive finite
measure, let $u : \mathbb{R} \to \mathbb{R}$ be continuous and strictly increasing (Assumption 1),
and let $c \neq 0$ (Theorem 4). Then the generalized Hölder–FDP composite scoring rule eq. (11)
`generalizedHolderScore ν u c η γ` is proper on $\mathcal{F}_\gamma(\nu)$ (for pairs with
$\langle g f^\gamma \rangle > 0$) **for every admissible Hölder generator $\eta$**
(`IsHolderGenerator γ η`) if and only if:
1. $c > 0$,
2. $u(0) \ge 0$ and $u(z) > 0$ for all $z > 0$ (so $u : [0, \infty) \to [0, \infty)$), and
3. `IsFDPDGenerator (fun z ↦ Real.log (u z))` (i.e. $\psi(z) = \log u(e^z)$ is continuous,
   strictly increasing, and convex on $\mathbb{R}$).
Moreover, when (1)–(3) hold, `generalizedHolderScore ν u c η γ` is strictly proper on
$\mathcal{P}_\gamma(\nu)$ for every admissible $\eta$ (`generalizedHolderScore_prob_eq_iff`). -/
theorem theorem_H_FDP_nonnegative_repaired (ν : Measure X) {u : ℝ → ℝ} {c γ : ℝ} (hγ : 0 < γ)
    {A₁ A₂ : Set X} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_pos : 0 < ν A₂) (hν₂_fin : ν A₂ ≠ ∞)
    (hu_cont : Continuous u) (hu_mono : StrictMono u) (hc_ne : c ≠ 0) :
    (∀ η : ℝ → ℝ, IsHolderGenerator γ η →
      ∀ g ∈ PowerIntegrableClass ν γ, ∀ f ∈ PowerIntegrableClass ν γ,
        0 < crossPowerIntegral ν γ g f →
        generalizedHolderScore ν u c η γ g g ≤ generalizedHolderScore ν u c η γ g f) ↔
      0 < c ∧ 0 ≤ u 0 ∧ (∀ z : ℝ, 0 < z → 0 < u z) ∧
        IsFDPDGenerator (fun z ↦ Real.log (u z)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
  constructor
  · intro hall
    -- Step 1: Show u (c * y) ≥ 0 for all y > 0 using quadratic perturbations η_M
    have huc_nn : ∀ y : ℝ, 0 < y → 0 ≤ u (c * y) := by
      intro y hy
      by_contra hlt; push Not at hlt
      obtain ⟨g, hg, f, hf, hG, hF, hC⟩ := exists_equal_norm_pair_with_cross
        hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_pos hν₂_fin hγ (half_pos hy) (half_lt_self hy)
      have hcy_ne : c * (y / 2) ≠ c * y := fun hEq ↦ by
        have := mul_left_cancel₀ hc_ne hEq; linarith
      have hu_ne : u (c * (y / 2)) ≠ u (c * y) := fun hEq ↦ hcy_ne (hu_mono.injective hEq)
      set z₀ := u (c * (y / 2)) / u (c * y)
      have hz₀_ne : z₀ ≠ 1 := by
        intro h1; exact hu_ne ((div_eq_one_iff_eq hlt.ne).1 h1)
      have hsq_pos : 0 < (z₀ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hz₀_ne)
      set M := max 0 (((-1 - (γ - (1 + γ) * z₀)) / (z₀ - 1) ^ 2) + 1)
      have hM_nn : 0 ≤ M := le_max_left _ _
      let ηM : ℝ → ℝ := fun z ↦ γ - (1 + γ) * z + M * (z - 1) ^ 2
      have hηM : IsHolderGenerator γ ηM := by
        refine ⟨by dsimp [ηM]; ring, fun z hz ↦ ?_⟩
        have hdpd := (isHolderGenerator_dpdHolderEta hγ).2 z hz
        rw [dpdHolderEta_def] at hdpd
        dsimp [ηM]; nlinarith [mul_nonneg hM_nn (sq_nonneg (z - 1))]
      have hle := hall ηM hηM g hg f hf (hC.symm ▸ half_pos hy)
      rw [generalizedHolderScore, generalizedHolderScore,
        crossPowerIntegral_self ν hγ.le hg.1.2.1, hG, hF, hC,
        div_self hlt.ne, hηM.1] at hle
      have hbig : (-1 - (γ - (1 + γ) * z₀)) / (z₀ - 1) ^ 2 < M :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hbig' : -1 < γ - (1 + γ) * z₀ + M * (z₀ - 1) ^ 2 := by
        have hmul := (div_lt_iff₀ hsq_pos).1 hbig; linarith
      have hηM_gt : -1 < ηM z₀ := hbig'
      have hmul_lt : ηM z₀ * u (c * y) < (-1) * u (c * y) :=
        mul_lt_mul_of_neg_right hηM_gt hlt
      exact not_lt_of_ge hle hmul_lt
    -- Step 2: Upgrade u (c * y) ≥ 0 to strict positivity u (c * y) > 0 for all y > 0
    have huc_pos : ∀ y : ℝ, 0 < y → 0 < u (c * y) := by
      intro y hy
      refine lt_of_le_of_ne (huc_nn y hy) fun h0 ↦ ?_
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have hlt := hu_mono (show c * (2 * y) < c * y by nlinarith)
        linarith [huc_nn (2 * y) (by linarith)]
      · have hlt := hu_mono (show c * (y / 2) < c * y by nlinarith)
        linarith [huc_nn (y / 2) (half_pos hy)]
    -- Step 3: Deduce c > 0 from η = dpdHolderEta γ
    have hc_pos : 0 < c := by
      by_contra hle; push Not at hle
      have hc_neg : c < 0 := lt_of_le_of_ne hle hc_ne
      obtain ⟨g, hg, f, hf, hG, hF, hC⟩ := exists_equal_norm_pair_with_cross
        hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_pos hν₂_fin hγ zero_lt_one one_lt_two
      have hle_dpd := hall (dpdHolderEta γ) (isHolderGenerator_dpdHolderEta hγ)
        g hg f hf (hC.symm ▸ zero_lt_one)
      have hu2_ne : u (c * 2) ≠ 0 := (huc_pos 2 zero_lt_two).ne'
      rw [generalizedHolderScore, generalizedHolderScore,
        crossPowerIntegral_self ν hγ.le hg.1.2.1, hG, hF, hC,
        div_self hu2_ne, (isHolderGenerator_dpdHolderEta hγ).1, dpdHolderEta_def,
        sub_mul, mul_assoc, div_mul_cancel₀ _ hu2_ne] at hle_dpd
      have hu_le : u (c * 1) ≤ u (c * 2) := by nlinarith
      have hu_lt : u (c * 2) < u (c * 1) := hu_mono (by nlinarith)
      linarith
    -- Step 4: Deduce u z > 0 for z > 0 and u 0 ≥ 0 by continuity
    have hu_pos : ∀ z : ℝ, 0 < z → 0 < u z := fun z hz ↦ by
      have h := huc_pos (z / c) (div_pos hz hc_pos)
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at h
    have hu_zero_nn : 0 ≤ u 0 := by
      have hseq : Tendsto (fun n : ℕ ↦ u (1 / ((n : ℝ) + 1))) atTop (𝓝 (u 0)) :=
        hu_cont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto' hseq fun n ↦ (hu_pos _ (by positivity)).le
    -- Step 5: Deduce IsFDPDGenerator (log ∘ u) from η = psHolderEta γ
    have hfdpd_nn : ∀ g ∈ PowerIntegrableClass ν γ, ∀ f ∈ PowerIntegrableClass ν γ,
        0 < crossPowerIntegral ν γ g f →
        0 ≤ fdpDivergence ν (fun z ↦ Real.log (u (c * z))) γ g f := fun g hg f hf hcross ↦
      (generalizedHolderScore_psEta_le_iff_fdpDivergence_nonneg ν hc_pos hγ hu_pos hg hf hcross).1
        (hall (psHolderEta γ) (isHolderGenerator_psHolderEta γ) g hg f hf hcross)
    have hψ_strictMono : StrictMono (fun z : ℝ ↦ Real.log (u (c * Real.exp z))) :=
      fun a b hab ↦ Real.log_lt_log (hu_pos _ (mul_pos hc_pos (Real.exp_pos a)))
        (hu_mono (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hab) hc_pos))
    set t := 1 / (1 + γ)
    have ht0 : 0 < t := div_pos one_pos h1γ
    have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one h1γ]; linarith
    have hψ_mid : ∀ z₁ z₂ : ℝ, Real.log (u (c * Real.exp (t * z₁ + (1 - t) * z₂))) ≤
        t * Real.log (u (c * Real.exp z₁)) + (1 - t) * Real.log (u (c * Real.exp z₂)) := by
      intro z₁ z₂
      set c₁ := (Real.exp z₁ / ν.real A₁) ^ (1 / (1 + γ))
      set d₁ := (Real.exp z₂ / ν.real A₁) ^ (1 / (1 + γ))
      have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos (Real.exp_pos z₁) hreal₁) _
      have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (div_pos (Real.exp_pos z₂) hreal₁) _
      set g := twoSetStep A₁ A₂ c₁ 0; set f := twoSetStep A₁ A₂ d₁ 0
      have hG_eq : powerIntegral ν γ g = Real.exp z₁ :=
        powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ (Real.exp_pos z₁)
      have hF_eq : powerIntegral ν γ f = Real.exp z₂ :=
        powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ (Real.exp_pos z₂)
      have hC_eq : crossPowerIntegral ν γ g f = Real.exp (t * z₁ + (1 - t) * z₂) := by
        rw [crossPowerIntegral_twoSetStep_right_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ
          (Real.exp_pos z₁) (Real.exp_pos z₂) 0, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 1; dsimp [t]; field_simp [h1γ.ne']; ring
      have hdiv_nn := hfdpd_nn g
        (twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hc₁_pos
          le_rfl)
        f (twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hd₁_pos
          le_rfl)
        (by rw [hC_eq]; exact Real.exp_pos _)
      rw [fdpDivergence_of_pos ν _ hγ, hG_eq, hF_eq, hC_eq] at hdiv_nn
      have h1mt : 1 - t = γ / (1 + γ) := by dsimp [t]; field_simp [h1γ.ne']; ring
      have hmul := mul_nonneg (div_nonneg hγ.le h1γ.le) hdiv_nn
      have hident : (γ / (1 + γ)) * ((1 / γ) * Real.log (u (c * Real.exp z₁)) -
          ((1 + γ) / γ) * Real.log (u (c * Real.exp (t * z₁ + (1 - t) * z₂))) +
          Real.log (u (c * Real.exp z₂))) =
          t * Real.log (u (c * Real.exp z₁)) + (1 - t) * Real.log (u (c * Real.exp z₂)) -
            Real.log (u (c * Real.exp (t * z₁ + (1 - t) * z₂))) := by
        rw [h1mt]; dsimp [t]; field_simp [hγ.ne', h1γ.ne']; ring
      rw [hident] at hmul; linarith
    have hψ_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.log (u (c * Real.exp z))) :=
      convexOn_univ_of_monotone_of_fixed_weight_le hψ_strictMono.monotone ht0 ht1 hψ_mid
    have hψ_cont : Continuous (fun z : ℝ ↦ Real.log (u (c * Real.exp z))) :=
      continuousOn_univ.1 (by simpa using hψ_conv.continuousOn_interior)
    have hgen_c : IsFDPDGenerator (fun z ↦ Real.log (u (c * z))) :=
      ⟨hψ_cont, hψ_strictMono, hψ_conv⟩
    exact ⟨hc_pos, hu_zero_nn, hu_pos, (isFDPDGenerator_log_comp_mul_iff hc_pos).1 hgen_c⟩
  · rintro ⟨hc_pos, hu0, hu_pos, hgen⟩ η hη g hg f hf hcross
    have hxi : IsXiGenerator u :=
      ⟨fun z hz ↦ by
        rcases eq_or_lt_of_le hz with rfl | hz_pos
        · exact hu0
        · exact (hu_pos z hz_pos).le, hu_pos, hgen⟩
    exact generalizedHolderScore_self_le ν hc_pos hγ hxi hη hg hf hcross

end Theorem5AndErratum2

/-! ### Joint Intended-Domain Non-Vacuity Witnesses on Lebesgue Measure (`volume : Measure ℝ`) -/

section NonVacuity

/-- The unit-interval uniform probability density $g_0 = \mathbf{1}_{[0, 1]}$ on $\mathbb{R}$. -/
noncomputable def unitIntervalDensity : ℝ → ℝ :=
  Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))

theorem unitIntervalDensity_nonneg (x : ℝ) : 0 ≤ unitIntervalDensity x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- For every $\gamma \ge 0$, `unitIntervalDensity` belongs to
`PowerProbDistClass (volume : Measure ℝ) γ` (and `PowerIntegrableClass (volume : Measure ℝ) γ`),
with `expectIntegral volume unitIntervalDensity = 1` and
`powerIntegral volume γ unitIntervalDensity = 1`. -/
theorem unitIntervalDensity_mem_powerProbDistClass {γ : ℝ} (hγ : 0 ≤ γ) :
    unitIntervalDensity ∈ PowerProbDistClass (volume : Measure ℝ) γ ∧
    expectIntegral (volume : Measure ℝ) unitIntervalDensity = 1 ∧
    powerIntegral (volume : Measure ℝ) γ unitIntervalDensity = 1 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hpow_eq : (fun x : ℝ ↦ (unitIntervalDensity x) ^ (1 + γ)) = unitIntervalDensity := by
    ext x; dsimp [unitIntervalDensity]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx]
    · simp [hx, Real.zero_rpow h1γ.ne']
  have hint : Integrable unitIntervalDensity (volume : Measure ℝ) :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  have hexp : expectIntegral (volume : Measure ℝ) unitIntervalDensity = 1 := by
    rw [expectIntegral_def]; dsimp [unitIntervalDensity]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      smul_eq_mul, mul_one]
  have hpow : powerIntegral (volume : Measure ℝ) γ unitIntervalDensity = 1 := by
    rw [powerIntegral_def, hpow_eq, ← expectIntegral_def, hexp]
  have hnot_zero : ¬ (unitIntervalDensity =ᵐ[volume] fun _ : ℝ ↦ (0 : ℝ)) := by
    intro hae0
    have h0 : expectIntegral (volume : Measure ℝ) unitIntervalDensity = 0 := by
      rw [expectIntegral_def, integral_congr_ae hae0, integral_zero]
    linarith
  have hmem_F : unitIntervalDensity ∈ PowerIntegrableClass (volume : Measure ℝ) γ :=
    ⟨⟨hint.aemeasurable, Filter.Eventually.of_forall unitIntervalDensity_nonneg, hnot_zero⟩,
     by rwa [hpow_eq]⟩
  exact ⟨⟨hmem_F, hexp⟩, hexp, hpow⟩

/-- Two disjoint positive-measure intervals $A_1 = [0, 1/2]$ and $A_2 = (1/2, 1]$ on
`volume : Measure ℝ`, witnessing joint non-vacuity of Theorems 1–7 and Corollaries 1–2 on
Lebesgue measure. -/
theorem volume_real_disjoint_half_intervals :
    MeasurableSet (Icc (0 : ℝ) (1 / 2)) ∧
    MeasurableSet (Ioc (1 / 2 : ℝ) 1) ∧
    Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) 1) ∧
    (volume : Measure ℝ) (Icc (0 : ℝ) (1 / 2)) ≠ 0 ∧
    (volume : Measure ℝ) (Icc (0 : ℝ) (1 / 2)) ≠ ⊤ ∧
    (volume : Measure ℝ) (Ioc (1 / 2 : ℝ) 1) ≠ 0 ∧
    (volume : Measure ℝ) (Ioc (1 / 2 : ℝ) 1) ≠ ⊤ := by
  refine ⟨measurableSet_Icc, measurableSet_Ioc,
    Set.disjoint_left.2 (fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1), ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Real.volume_Icc, Real.volume_Ioc]

/-- **Joint non-vacuity witness for Assumption 1, Lemma 1, Lemma 2, and Theorem 4**:
For any $\gamma > 0$, the power pair $U(z) = z^\gamma$, $V(z) = z^{1+\gamma}$ with
$u = v = \mathrm{id}$ and $T(x, y) = -(1 + \gamma) x + \gamma y$ (the DPD composite scoring rule)
jointly satisfies `HolderFormAssumption` and every hypothesis of `lemma_kanamori_euler_lagrange`
and `theorem_formula_V_and_U`. -/
theorem holderFormAssumption_witness_power {γ : ℝ} (hγ : 0 < γ) :
    HolderFormAssumption id id (fun z : ℝ ↦ z ^ γ) (fun z : ℝ ↦ z ^ (1 + γ)) ∧
    (∀ z : ℝ, 0 < z → DifferentiableAt ℝ (fun w : ℝ ↦ w ^ γ) z) ∧
    (∀ z : ℝ, 0 < z → DifferentiableAt ℝ (fun w : ℝ ↦ w ^ (1 + γ)) z) ∧
    (∀ x y : ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ -(1 + γ) * p.1 + γ * p.2)
      ((-(1 + γ)) • ContinuousLinearMap.fst ℝ ℝ ℝ + γ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) ∧
    (∀ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ → 0 < c₂ → 0 < d₁ → 0 < d₂ →
      compositeScore (volume : Measure ℝ) (fun z : ℝ ↦ z ^ γ) (fun z : ℝ ↦ z ^ (1 + γ))
        (fun x y ↦ -(1 + γ) * x + γ * y)
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂) (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂) ≤
      compositeScore (volume : Measure ℝ) (fun z : ℝ ↦ z ^ γ) (fun z : ℝ ↦ z ^ (1 + γ))
        (fun x y ↦ -(1 + γ) * x + γ * y)
        (twoSetStep (Icc 0 1) (Ioc 1 2) c₁ c₂) (twoSetStep (Icc 0 1) (Ioc 1 2) d₁ d₂)) ∧
    deriv (fun z : ℝ ↦ z ^ γ) 1 ≠ 0 ∧
    deriv (fun z : ℝ ↦ z ^ (1 + γ)) 1 ≠ 0 ∧
    (1 : ℝ) ^ γ ≠ 0 ∧
    Tendsto (deriv (fun z : ℝ ↦ z ^ (1 + γ))) (𝓝[>] 0) (𝓝 0) := by
  have h1γ : 0 < 1 + γ := by linarith
  refine ⟨⟨continuous_id, strictMono_id, continuous_id, strictMono_id,
      Real.zero_rpow h1γ.ne', fun g hg _ _ ↦ ?_⟩,
    fun z hz ↦ (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hz.ne')).differentiableAt,
    fun z hz ↦ (Real.hasDerivAt_rpow_const (p := 1 + γ) (Or.inl hz.ne')).differentiableAt,
    fun x y ↦ ?_, fun c₁ c₂ d₁ d₂ hc₁ hc₂ hd₁ hd₂ ↦ ?_, ?_, ?_, by simp, ?_⟩
  · dsimp only [id_eq]
    refine integral_congr_ae (hg.2.1.mono fun x hx ↦ ?_)
    dsimp only
    rcases eq_or_lt_of_le hx with hx0 | hx_pos
    · rw [← hx0, zero_mul, Real.zero_rpow h1γ.ne']
    · rw [Real.rpow_add hx_pos 1 γ, Real.rpow_one]
  · have hf₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x, y))).const_mul (-(1 + γ))
    have hf₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, y))).const_mul γ
    exact hf₁.add hf₂
  · have hA₁ : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
    have hA₂ : MeasurableSet (Ioc (1 : ℝ) 2) := measurableSet_Ioc
    have hdisj : Disjoint (Icc (0 : ℝ) 1) (Ioc (1 : ℝ) 2) :=
      Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
    have hν₁_pos : 0 < (volume : Measure ℝ) (Icc 0 1) := by simp [Real.volume_Icc]
    have hν₁_fin : (volume : Measure ℝ) (Icc 0 1) ≠ ∞ := by simp
    have hν₂_fin : (volume : Measure ℝ) (Ioc 1 2) ≠ ∞ := by simp
    let g := twoSetStep (Icc (0 : ℝ) 1) (Ioc (1 : ℝ) 2) c₁ c₂
    let f := twoSetStep (Icc (0 : ℝ) 1) (Ioc (1 : ℝ) 2) d₁ d₂
    have hg : g ∈ PowerIntegrableClass (volume : Measure ℝ) γ :=
      twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hc₁ hc₂.le
    have hf : f ∈ PowerIntegrableClass (volume : Measure ℝ) γ :=
      twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hd₁ hd₂.le
    have hscore_eq : ∀ h' : ℝ → ℝ, compositeScore (volume : Measure ℝ)
        (fun z : ℝ ↦ z ^ γ) (fun z : ℝ ↦ z ^ (1 + γ)) (fun x y ↦ -(1 + γ) * x + γ * y) g h' =
        fdpScore (volume : Measure ℝ) id γ g h' := fun h' ↦ by
      rw [compositeScore_def, fdpScore_of_pos _ _ hγ, crossPowerIntegral_def, powerIntegral_def]
      dsimp only [id_eq]; ring
    rw [hscore_eq g, hscore_eq f]
    have hnn := fdpDivergence_nonneg_of_lt_at_zero isFDPDGenerator_id (fun z hz ↦ hz) hγ hg hf
    rw [fdpDivergence_of_pos _ _ hγ] at hnn
    rw [fdpScore_of_pos _ _ hγ, fdpScore_of_pos _ _ hγ,
      crossPowerIntegral_self _ hγ.le hg.1.2.1]
    have hmul := mul_nonneg hγ.le hnn
    have hident : γ * (1 / γ * powerIntegral volume γ g -
        (1 + γ) / γ * crossPowerIntegral volume γ g f + powerIntegral volume γ f) =
        powerIntegral volume γ g - (1 + γ) * crossPowerIntegral volume γ g f +
          γ * powerIntegral volume γ f := by field_simp [hγ.ne']
    dsimp only [id_eq] at hmul ⊢; rw [hident] at hmul; linarith
  · rw [(Real.hasDerivAt_rpow_const (p := γ) (Or.inl one_ne_zero)).deriv, Real.one_rpow, mul_one]
    exact hγ.ne'
  · rw [(Real.hasDerivAt_rpow_const (p := 1 + γ) (Or.inl one_ne_zero)).deriv, Real.one_rpow,
      mul_one]
    exact h1γ.ne'
  · have hev : deriv (fun z : ℝ ↦ z ^ (1 + γ)) =ᶠ[𝓝[>] 0] fun z : ℝ ↦ (1 + γ) * z ^ γ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [(Real.hasDerivAt_rpow_const (p := 1 + γ) (Or.inl (Set.mem_Ioi.1 hz).ne')).deriv,
        add_sub_cancel_left]
    rw [tendsto_congr' hev]
    have h0 : Tendsto (fun z : ℝ ↦ z ^ γ) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.mono_left nhdsWithin_le_nhds
        |>.trans (by rw [Real.zero_rpow hγ.ne'])
    simpa using h0.const_mul (1 + γ)

end NonVacuity

end Papers.arxiv_2504_17008
