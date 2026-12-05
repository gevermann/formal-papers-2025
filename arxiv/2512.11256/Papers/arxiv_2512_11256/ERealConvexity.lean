module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Extended-Real Convexity, Indicators, Radial Unboundedness, and Minimizer Existence

Shared extended-real (`EReal`) analysis helpers for `arXiv:2512.11256v2`, formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.indicatorEReal`: extended-real indicator function $I_S(x)$, with
  lower semicontinuity (`indicatorEReal_lowerSemicontinuous`) and convexity
  (`indicatorEReal_convex`).
- `Papers.arxiv_2512_11256.IsRadiallyUnboundedEReal`,
  `Papers.arxiv_2512_11256.IsConvexEReal`,
  `Papers.arxiv_2512_11256.IsConvexEReal.map_sum_le`: radial unboundedness, extended-real
  convexity, and finite Jensen inequality.
- `Papers.arxiv_2512_11256.exists_isMinOn_of_lsc_radiallyUnbounded`: global minimizer existence
  for lower semicontinuous, radially unbounded, proper functions (`CLF.tex` lines 250–255).
- `Papers.arxiv_2512_11256.ereal_coe_mul_ne_bot`,
  `Papers.arxiv_2512_11256.ereal_coe_mul_add_coe`,
  `Papers.arxiv_2512_11256.ereal_add_coe_add_add_coe`,
  `Papers.arxiv_2512_11256.ereal_sum_coe`: extended-real coercion and arithmetic helpers.
-/

public section

namespace Papers.arxiv_2512_11256

/-! ### Extended-Real Set Indicator -/

/-- Extended-real indicator function $I_S(x)$ equal to `0` on `S` and `⊤` (`∞`) outside `S`. -/
@[expose] noncomputable def indicatorEReal {X : Type*} (S : Set X) (x : X) : EReal := by
  classical
  exact if x ∈ S then 0 else ⊤

@[simp]
theorem indicatorEReal_of_mem {X : Type*} {S : Set X} {x : X} (hx : x ∈ S) :
    indicatorEReal S x = 0 := by
  classical
  simp [indicatorEReal, hx]

@[simp]
theorem indicatorEReal_of_notMem {X : Type*} {S : Set X} {x : X} (hx : x ∉ S) :
    indicatorEReal S x = ⊤ := by
  classical
  simp [indicatorEReal, hx]

@[simp]
theorem indicatorEReal_nonneg {X : Type*} (S : Set X) (x : X) :
    0 ≤ indicatorEReal S x := by
  by_cases hx : x ∈ S <;> simp [hx]

@[simp]
theorem indicatorEReal_ne_bot {X : Type*} (S : Set X) (x : X) :
    indicatorEReal S x ≠ ⊥ := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- Lower semicontinuity of the extended-real indicator $I_S$ of a closed set `S`. -/
theorem indicatorEReal_lowerSemicontinuous {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) :
    LowerSemicontinuous (indicatorEReal S) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy0 : y < 0
  · have huniv : indicatorEReal S ⁻¹' Set.Ioi y = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le hy0 (indicatorEReal_nonneg S x)
    rw [huniv]
    exact isOpen_univ
  · have h0y : 0 ≤ y := not_lt.mp hy0
    by_cases hy_top : y = ⊤
    · subst hy_top
      have hempty : indicatorEReal S ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by
        ext x
        simp
      rw [hempty]
      exact isOpen_empty
    · have hcompl : indicatorEReal S ⁻¹' Set.Ioi y = Sᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff]
        by_cases hx : x ∈ S
        · simp [hx, not_lt.mpr h0y]
        · simp [hx, lt_top_iff_ne_top.mpr hy_top]
      rw [hcompl]
      exact hS.isOpen_compl

/-- Convexity of the extended-real indicator $I_S$ of a convex set `S`. -/
theorem indicatorEReal_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    indicatorEReal S (a • x + b • y) ≤
      (a : EReal) * indicatorEReal S x + (b : EReal) * indicatorEReal S y := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have hxy : a • x + b • y ∈ S := hS hx hy ha hb hab
      simp [hx, hy, hxy]
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        simp [hx]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        simp [hx, hy, EReal.coe_mul_top_of_pos hb_pos]
  · by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      by_cases hy : y ∈ S <;> simp [hy]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hy : y ∈ S
      · simp [hx, hy, EReal.coe_mul_top_of_pos ha_pos]
      · by_cases hb0 : b = 0
        · subst hb0
          simp [hx, hy, EReal.coe_mul_top_of_pos ha_pos]
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          simp [hx, hy, EReal.coe_mul_top_of_pos ha_pos, EReal.coe_mul_top_of_pos hb_pos]

/-! ### Radial Unboundedness, Extended-Real Convexity, and Minimizer Existence -/

/-- Radial unboundedness $M(x) \to \infty$ as $\|x\| \to \infty$. -/
def IsRadiallyUnboundedEReal {n_x : ℕ} (M : (Fin n_x → ℝ) → EReal) : Prop :=
  ∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ x, B < ‖x‖ → (R : EReal) < M x

/-- Definitional unfolding of `IsRadiallyUnboundedEReal`. -/
theorem isRadiallyUnboundedEReal_def {n_x : ℕ} (M : (Fin n_x → ℝ) → EReal) :
    IsRadiallyUnboundedEReal M =
      (∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ x, B < ‖x‖ → (R : EReal) < M x) := by
  unfold IsRadiallyUnboundedEReal
  rfl

/-- Extended-real convexity on a real vector space. -/
def IsConvexEReal {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : E → EReal) : Prop :=
  ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    M (a • x + b • y) ≤ (a : EReal) * M x + (b : EReal) * M y

/-- Definitional unfolding of `IsConvexEReal`. -/
theorem isConvexEReal_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : E → EReal) :
    IsConvexEReal M =
      (∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        M (a • x + b • y) ≤ (a : EReal) * M x + (b : EReal) * M y) := by
  unfold IsConvexEReal
  rfl

/-- Finite Jensen inequality for extended-real convex functions `IsConvexEReal`. -/
theorem IsConvexEReal.map_sum_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M : E → EReal} (hM : IsConvexEReal M)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1) :
    M (∑ a ∈ s, w a • p a) ≤ ∑ a ∈ s, (w a : EReal) * M (p a) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    by_cases hs0 : ∑ b ∈ s, w b = 0
    · have ha1 : w a = 1 := by linarith
      have hb0 : ∀ b ∈ s, w b = 0 := fun b hb ↦
        le_antisymm
          (hs0 ▸ Finset.single_le_sum (fun c hc ↦ hw c (Finset.mem_insert_of_mem hc)) hb)
          (hw b (Finset.mem_insert_of_mem hb))
      have hsum_zero : ∑ b ∈ s, w b • p b = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by simp [hb0 b hb]
      have hsum_er_zero : ∑ b ∈ s, (w b : EReal) * M (p b) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by simp [hb0 b hb]
      rw [Finset.sum_insert ha, ha1, one_smul, hsum_zero, add_zero, hsum_er_zero, add_zero]
      simp
    · have hs_pos : 0 < ∑ b ∈ s, w b :=
        lt_of_le_of_ne (Finset.sum_nonneg fun b hb ↦ hw b (Finset.mem_insert_of_mem hb))
          (Ne.symm hs0)
      let S := ∑ b ∈ s, w b
      have hdecomp :
          w a • p a + ∑ b ∈ s, w b • p b =
            w a • p a + S • ∑ b ∈ s, (w b / S) • p b := by
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hs0]
      rw [hdecomp]
      have hstep1 := hM (p a) (∑ b ∈ s, (w b / S) • p b) (w a) S
        (hw a (Finset.mem_insert_self a s)) (le_of_lt hs_pos) hsum
      have hsub_sum : ∑ b ∈ s, w b / S = 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_cancel₀ hs0]
      have hstep2 := ih (fun b ↦ w b / S)
        (fun b hb ↦ div_nonneg (hw b (Finset.mem_insert_of_mem hb)) (le_of_lt hs_pos)) hsub_sum
      have hmul_step2 :
          (S : EReal) * M (∑ b ∈ s, (w b / S) • p b) ≤
            ∑ b ∈ s, (w b : EReal) * M (p b) := by
        calc
          (S : EReal) * M (∑ b ∈ s, (w b / S) • p b)
            ≤ (S : EReal) * ∑ b ∈ s, ((w b / S : ℝ) : EReal) * M (p b) :=
              mul_le_mul_of_nonneg_left hstep2 (EReal.coe_nonneg.mpr (le_of_lt hs_pos))
          _ = ∑ b ∈ s, (w b : EReal) * M (p b) := by
              have hdist : ∀ y z : EReal,
                  (S : EReal) * (y + z) = (S : EReal) * y + (S : EReal) * z := fun y z ↦ by
                simpa [S] using EReal.left_distrib_of_nonneg_of_ne_top
                  (EReal.coe_nonneg.mpr (le_of_lt hs_pos)) (EReal.coe_ne_top (∑ b ∈ s, w b)) y z
              have hS_ne : S ≠ 0 := hs0
              clear hstep1 hstep2 hdecomp hsum hsub_sum ha ih hw hs_pos hs0
              clear_value S
              induction s using Finset.induction_on with
              | empty => simp
              | @insert c s' hc ihs =>
                rw [Finset.sum_insert hc, Finset.sum_insert hc, hdist, ihs]
                congr 1
                rw [← mul_assoc, ← EReal.coe_mul, mul_div_cancel₀ _ hS_ne]
      rw [Finset.sum_insert ha]
      exact hstep1.trans (add_le_add_right hmul_step2 _)

/-- Global minimizer existence for any lower semicontinuous, radially unbounded, proper function
$M : \mathbb{R}^{n_{\mathrm{x}}} \to \mathbb{R} \cup \{\pm\infty\}$ (`CLF.tex` lines 250–255). -/
theorem exists_isMinOn_of_lsc_radiallyUnbounded {n_x : ℕ}
    {M : (Fin n_x → ℝ) → EReal}
    (hlsc : LowerSemicontinuous M)
    (hrad : IsRadiallyUnboundedEReal M)
    (hproper : ∃ x₀, M x₀ ≠ ⊤) :
    ∃ x_min, ∀ x, M x_min ≤ M x := by
  obtain ⟨x₀, hx₀⟩ := hproper
  by_cases hx₀_bot : M x₀ = ⊥
  · refine ⟨x₀, fun x ↦ ?_⟩
    rw [hx₀_bot]
    exact bot_le
  · let R : ℝ := (M x₀).toReal + 1
    obtain ⟨B, _, hB⟩ := hrad R
    let K : Set (Fin n_x → ℝ) := Metric.closedBall 0 (max B ‖x₀‖)
    have hKne : K.Nonempty := ⟨x₀, Metric.mem_closedBall.mpr (by simp [dist_zero_right])⟩
    have hKcpt : IsCompact K := isCompact_closedBall 0 (max B ‖x₀‖)
    obtain ⟨x_min, _, hx_min⟩ :=
      LowerSemicontinuousOn.exists_isMinOn hKne hKcpt (hlsc.lowerSemicontinuousOn K)
    refine ⟨x_min, fun x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact hx_min hxK
    · have hnorm_gt : max B ‖x₀‖ < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
      have hBx : B < ‖x‖ := lt_of_le_of_lt (le_max_left B ‖x₀‖) hnorm_gt
      have hMx_gt : (R : EReal) < M x := hB x hBx
      have hx₀K : x₀ ∈ K := Metric.mem_closedBall.mpr (by simp [dist_zero_right])
      have hmin_le_x₀ : M x_min ≤ M x₀ := hx_min hx₀K
      have hx₀_lt_R : M x₀ < (R : EReal) := by
        have hcoe : M x₀ = ((M x₀).toReal : EReal) := (EReal.coe_toReal hx₀ hx₀_bot).symm
        rw [hcoe, EReal.coe_lt_coe_iff]
        linarith
      exact hmin_le_x₀.trans (le_of_lt (hx₀_lt_R.trans hMx_gt))

/-! ### Extended-Real Arithmetic and Coercion Helpers -/

theorem ereal_coe_mul_ne_bot {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊥) :
    (a : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | top => rcases eq_or_lt_of_le ha with rfl | hp <;> simp [EReal.coe_mul_top_of_pos, *]
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

theorem ereal_coe_mul_add_coe {a c : ℝ} (ha : 0 ≤ a) (x : EReal) (hx : x ≠ ⊥) :
    (a : EReal) * (x + (c : EReal)) = (a : EReal) * x + ((a * c : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | top =>
    rcases eq_or_lt_of_le ha with rfl | hp
    · simp
    · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c), EReal.coe_mul_top_of_pos hp,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r => simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring

theorem ereal_add_coe_add_add_coe {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) (r s : ℝ) :
    (u + (r : EReal)) + (v + (s : EReal)) = (u + v) + ((r + s : ℝ) : EReal) := by
  induction u using EReal.rec with
  | bot => exact absurd rfl hu
  | top => induction v using EReal.rec with
    | bot => exact absurd rfl hv
    | top => simp [EReal.top_add_of_ne_bot]
    | coe _ => simp only [← EReal.coe_add, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe _ => induction v using EReal.rec with
    | bot => exact absurd rfl hv
    | top => simp only [← EReal.coe_add, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe _ => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

theorem ereal_sum_coe {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ a ∈ s, (g a : EReal) = ((∑ a ∈ s, g a : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Papers.arxiv_2512_11256
