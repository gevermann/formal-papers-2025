module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, "On second-order
   Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems",
   arXiv:2503.00927, https://arxiv.org/abs/2503.00927. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00927.AbadieSecondOrderCQ

import PaperLib.Optimization.LinearProgramming.MotzkinAlternative
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# First-Order and Second-Order Necessary KKT Conditions (`arXiv:2503.00927`, Section 3.2)

Formalizes efficiency notions, first-order necessary optimality conditions, second-order KKT
multiplier definitions, and the second-order KKT necessary optimality theorem from Section 3.2
of N. V. Tuyen (*On second-order Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector
optimization problems*, `arXiv:2503.00927`):

- **Definition 3.5 (`main.tex:430-437`)**: Global and local efficient (`IsEfficient`,
  `IsLocalEfficient`) and weak efficient (`IsWeakEfficient`, `IsLocalWeakEfficient`) solutions
  to `(VOP)`.
- **Theorem 3.6 (`main.tex:440-446`)**: `not_exists_strictObj_dir_of_isLocalWeakEfficient` —
  first-order necessary optimality condition under `(ACQ)`, plus first-order KKT extraction
  `exists_firstOrderKKT_of_not_exists_strictObj_dir`.
- Critical direction set `criticalDirections` ($\mathcal{C}(\bar{x})$), directional critical
  cone `dirCriticalCone` ($\mathcal{C}(\bar{x}, u)$), active objective index set
  `dirObjActiveIndices` ($L(\bar{x}; u)$), and orthogonal complement `orthogonalComplement`.
- Weak and strong second-order KKT multiplier predicates `IsWeakSecondOrderKKT` and
  `IsStrongSecondOrderKKT`, with `sSup` / `sInf` reformulations (Remarks 3.8 and 3.10).
- **Theorem 3.7 (`main.tex:465-477`)**: `exists_weakSecondOrderKKT_of_isLocalWeakEfficient` —
  necessary second-order KKT optimality conditions for local weak efficient solutions under
  `(ASCQ)`.

## Source correspondence

- Section 3.2 (`main.tex:427-557`): Definition 3.5 (`main.tex:430-437`), Theorem 3.6
  (`main.tex:440-446`), Theorem 3.7 (`main.tex:465-477`), Remark 3.8 (`main.tex:548-554`).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise Matrix

namespace Papers.arxiv_2503_00927

private lemma sum_subtype_filter_eq {α M : Type*} [Fintype α]
    [AddCommMonoid M] (S : Finset α) (f : α → M) (hf : ∀ a ∉ S, f a = 0) :
    ∑ a : α, f a = ∑ a : {a : α // a ∈ S}, f a.1 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha ↦ hf a ha),
    ← Finset.sum_coe_sort S f]

private lemma mem_posTangentConeAt_iff_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x u : E} :
    u ∈ posTangentConeAt S x ↔
      ∃ (tSeq : ℕ → ℝ) (uSeq : ℕ → E),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto uSeq atTop (𝓝 u) ∧
        ∀ k, x + tSeq k • uSeq k ∈ S := by
  rw [← VariationalAnalysis.secondOrderTangentSet_zero_eq_posTangentConeAt,
    VariationalAnalysis.mem_secondOrderTangentSet_iff]
  constructor
  · rintro ⟨t, uSeq, ht_pos, ht0, hu, hS⟩
    refine ⟨fun k ↦ 1 / 2 * t k ^ 2, uSeq, fun k ↦ by positivity [ht_pos k], ?_, hu, fun k ↦ ?_⟩
    · simpa only [zero_pow two_ne_zero, mul_zero] using (ht0.pow 2).const_mul (1 / 2 : ℝ)
    · simpa only [smul_zero, add_zero] using hS k
  · rintro ⟨t, uSeq, ht_pos, ht0, hu, hS⟩
    refine ⟨fun k ↦ Real.sqrt (2 * t k), uSeq, fun k ↦ Real.sqrt_pos.2 (by positivity [ht_pos k]),
      ?_, hu, fun k ↦ ?_⟩
    · simpa only [mul_zero, Real.sqrt_zero] using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul ht0).sqrt
    · have hsq : 1 / 2 * Real.sqrt (2 * t k) ^ 2 = t k := by
        rw [Real.sq_sqrt (by positivity [ht_pos k])]
        ring
      simpa only [smul_zero, add_zero, hsq] using hS k

section EfficiencyAndFirstOrder

/-- **Definition 3.5 (`main.tex:430-437`, `(i)`)**: `xBar ∈ feasibleSet g` is an efficient
solution to `(VOP)` if no `x ∈ feasibleSet g` satisfies `f x ≤ f xBar` with `f x ≠ f xBar`. -/
@[expose, nolint defsWithUnderscore]
def IsEfficient {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ feasibleSet g ∧ ¬ ∃ x ∈ feasibleSet g, VecLtNe (f x) (f xBar)

/-- **Definition 3.5 (`main.tex:430-437`, `(i)`)**: `xBar ∈ feasibleSet g` is a weak efficient
solution to `(VOP)` if no `x ∈ feasibleSet g` satisfies `f x l < f xBar l` for all `l`. -/
@[expose, nolint defsWithUnderscore]
def IsWeakEfficient {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ feasibleSet g ∧ ¬ ∃ x ∈ feasibleSet g, VecStrictLt (f x) (f xBar)

/-- **Definition 3.5 (`main.tex:430-437`, `(ii)`)**: `xBar ∈ feasibleSet g` is a local
efficient solution to `(VOP)` if it is efficient in `U ∩ feasibleSet g` for some neighborhood
`U ∈ 𝓝 xBar`. -/
@[expose, nolint defsWithUnderscore]
def IsLocalEfficient {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ feasibleSet g ∧ ∃ U ∈ 𝓝 xBar, ¬ ∃ x ∈ U ∩ feasibleSet g, VecLtNe (f x) (f xBar)

/-- **Definition 3.5 (`main.tex:430-437`, `(ii)`)**: `xBar ∈ feasibleSet g` is a local weak
efficient solution to `(VOP)` if it is weak efficient in `U ∩ feasibleSet g` for some
neighborhood `U ∈ 𝓝 xBar`. -/
@[expose, nolint defsWithUnderscore]
def IsLocalWeakEfficient {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ feasibleSet g ∧ ∃ U ∈ 𝓝 xBar, ¬ ∃ x ∈ U ∩ feasibleSet g, VecStrictLt (f x) (f xBar)

lemma isLocalEfficient_of_isEfficient {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : IsEfficient f g xBar) : IsLocalEfficient f g xBar :=
  ⟨h.1, univ, univ_mem, fun ⟨x, hx, hlt⟩ ↦ h.2 ⟨x, hx.2, hlt⟩⟩

lemma isLocalWeakEfficient_of_isWeakEfficient {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : IsWeakEfficient f g xBar) :
    IsLocalWeakEfficient f g xBar :=
  ⟨h.1, univ, univ_mem, fun ⟨x, hx, hlt⟩ ↦ h.2 ⟨x, hx.2, hlt⟩⟩

lemma isLocalWeakEfficient_of_isLocalEfficient {n m p : ℕ} [Nonempty (Fin m)]
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : IsLocalEfficient f g xBar) :
    IsLocalWeakEfficient f g xBar := by
  refine ⟨h.1, h.2.choose, h.2.choose_spec.1, fun ⟨x, hx, hlt⟩ ↦ ?_⟩
  let l₀ : Fin m := Classical.arbitrary (Fin m)
  refine h.2.choose_spec.2 ⟨x, hx, ⟨fun l ↦ (hlt l).le, fun heq ↦ ?_⟩⟩
  exact (hlt l₀).ne (congrFun heq l₀)

/-- **Theorem 3.6 (`main.tex:440-446`)**: If `xBar` is a local weak efficient solution to
`(VOP)` and `(ACQ)` holds at `xBar`, then there is no `u : EuclideanSpace ℝ (Fin n)` satisfying
`⟪∇f_l(xBar), u⟫ < 0` for all `l` and `⟪∇g_i(xBar), u⟫ ≤ 0` for all `i ∈ I(xBar)`. -/
theorem not_exists_strictObj_dir_of_isLocalWeakEfficient {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hf : ∀ l, ContDiff ℝ 1 (fun x ↦ f x l)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : IsLocalWeakEfficient f g xBar) (hACQ : SatisfiesACQ g xBar) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0) ∧
      (∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0) := by
  rintro ⟨u, hfu, hgu⟩
  obtain ⟨U, hU, hno⟩ := hxBar.2
  have hu_tan : u ∈ posTangentConeAt (feasibleSet g) xBar := hACQ hgu
  rw [mem_posTangentConeAt_iff_seq] at hu_tan
  obtain ⟨tSeq, uSeq, ht_pos, ht_lim, hu_lim, hx_mem⟩ := hu_tan
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + tSeq k • uSeq k
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa only [xSeq, zero_smul, add_zero] using
      (tendsto_const_nhds (x := xBar)).add (ht_lim.smul hu_lim)
  have hev_f : ∀ l : Fin m, ∀ᶠ k in atTop, f (xSeq k) l < f xBar l := by
    intro l
    have hex_mvt : ∀ k : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        f (xSeq k) l - f xBar l =
          ⟪gradient (fun x ↦ f x l) (xBar + θ • (xSeq k - xBar)), xSeq k - xBar⟫_ℝ :=
      fun k ↦ exists_mvt_gradient_open (hf l) xBar (xSeq k)
    choose θSeq hθ_mem hθ_eq using hex_mvt
    let ptSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + θSeq k • (xSeq k - xBar)
    have hpt_lim : Tendsto ptSeq atTop (𝓝 xBar) := by
      have hdiff : Tendsto (fun k ↦ θSeq k • (xSeq k - xBar)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa [sub_self] using (hx_lim.sub (tendsto_const_nhds (x := xBar))).norm)
        rw [norm_smul, Real.norm_of_nonneg (hθ_mem k).1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem k).2.le
      simpa only [ptSeq, add_zero] using (tendsto_const_nhds (x := xBar)).add hdiff
    have hinn_lim : Tendsto (fun k ↦
        ⟪gradient (fun x ↦ f x l) (ptSeq k), uSeq k⟫_ℝ) atTop
        (𝓝 ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ) :=
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hf l).continuous_fderiv one_ne_zero)).continuousAt.tendsto.comp hpt_lim).inner
          (𝕜 := ℝ) hu_lim)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hinn_lim.eventually (Iio_mem_nhds (hfu l)))
    rw [eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    have hx_sub : xSeq k - xBar = tSeq k • uSeq k := by dsimp [xSeq]; abel
    have heq := hθ_eq k
    rw [hx_sub, inner_smul_right] at heq
    have hneg : tSeq k * ⟪gradient (fun x ↦ f x l) (ptSeq k), uSeq k⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (ht_pos k) (hN k hk)
    dsimp [ptSeq] at hneg
    rw [hx_sub, ← heq] at hneg
    linarith
  obtain ⟨k, hkU, hkf⟩ := ((hx_lim.eventually hU).and (eventually_all.2 hev_f)).exists
  exact hno ⟨xSeq k, ⟨hkU, hx_mem k⟩, hkf⟩

/-- First-order KKT multiplier extraction from the first-order no-descent condition (via Motzkin's
theorem of the alternative). -/
theorem exists_firstOrderKKT_of_not_exists_strictObj_dir {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar : EuclideanSpace ℝ (Fin n))
    (hno : ¬ ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0) ∧
      (∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0)) :
    ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ i ∉ activeIndices g xBar, μ i = 0) ∧
      ∑ l, lam l • gradient (fun x ↦ f x l) xBar +
        ∑ i, μ i • gradient (fun x ↦ g x i) xBar = 0 := by
  classical
  have hinfeas : ¬ ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ l : Fin m, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0) ∧
      (∀ i : {i : Fin p // i ∈ activeIndices g xBar},
        ⟪gradient (fun x ↦ g x i.1) xBar, u⟫_ℝ ≤ 0) := by
    rintro ⟨u, hfu, hgu⟩
    exact hno ⟨u, hfu, fun i hi ↦ hgu ⟨i, hi⟩⟩
  obtain ⟨lam, μ_act, hlam_nn, hlam_ne, hμ_nn, hsum⟩ :=
    LinearProgramming.exists_nonneg_dual_sum_of_not_exists_inner_lt_zero_and_le_zero hinfeas
  let μ : Fin p → ℝ := fun i ↦ if hi : i ∈ activeIndices g xBar then μ_act ⟨i, hi⟩ else 0
  have hμ_supp : ∀ i ∉ activeIndices g xBar, μ i = 0 :=
    fun i hi ↦ by dsimp [μ]; exact dite_eq_right fun h ↦ (hi h).elim
  refine ⟨lam, μ, hlam_nn, hlam_ne, fun i ↦ ?_, hμ_supp, ?_⟩
  · dsimp [μ]; split_ifs with hi
    · exact hμ_nn ⟨i, hi⟩
    · exact le_rfl
  · rw [sum_subtype_filter_eq (activeIndices g xBar)
      (fun i ↦ μ i • gradient (fun x ↦ g x i) xBar)
      (fun i hi ↦ by rw [hμ_supp i hi, zero_smul])]
    have heq : ∑ i : {i : Fin p // i ∈ activeIndices g xBar},
        μ i.1 • gradient (fun x ↦ g x i.1) xBar =
        ∑ i : {i : Fin p // i ∈ activeIndices g xBar},
          μ_act i • gradient (fun x ↦ g x i.1) xBar :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [μ, i.2, ↓reduceDIte]
    rw [heq]
    exact hsum

end EfficiencyAndFirstOrder

section CriticalConesAndMultipliers

/-- Critical direction set `𝒞(xBar)` of `(VOP)` at `xBar`: directions `u` with
`⟪∇f_l(xBar), u⟫ ≤ 0` for all `l`, `⟪∇f_l(xBar), u⟫ = 0` for at least one `l`, and
`⟪∇g_i(xBar), u⟫ ≤ 0` for all `i ∈ I(xBar)`. -/
@[expose, nolint defsWithUnderscore]
def criticalDirections {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | (∀ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ ≤ 0) ∧
       (∃ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0) ∧
       (∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0)}

lemma zero_mem_criticalDirections {n m p : ℕ} [Nonempty (Fin m)]
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ criticalDirections f g xBar := by
  refine ⟨fun _ ↦ by simp, ⟨Classical.arbitrary (Fin m), by simp⟩, fun _ _ ↦ by simp⟩

/-- Directional critical cone `𝒞(xBar, u) = {w | ∀ i ∈ I(xBar; u), ⟪∇g_i(xBar), w⟫ ≤ 0}`. -/
@[expose, nolint defsWithUnderscore]
def dirCriticalCone {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ i ∈ dirActiveIndices g xBar u, ⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ ≤ 0}

/-- Directionally active objective index set `L(xBar; u) = {l | ⟪∇f_l(xBar), u⟫ = 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def dirObjActiveIndices {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun l ↦ ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0

@[simp, grind =]
lemma mem_dirObjActiveIndices_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xBar u : EuclideanSpace ℝ (Fin n)} {l : Fin m} :
    l ∈ dirObjActiveIndices f xBar u ↔ ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0 := by
  simp [dirObjActiveIndices]

/-- Orthogonal hyperplane `u⊥ = {w | ⟪u, w⟫ = 0}`. -/
@[expose, nolint defsWithUnderscore]
def orthogonalComplement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) : Set H :=
  {w | ⟪u, w⟫_ℝ = 0}

@[simp, grind =]
lemma mem_orthogonalComplement_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} : w ∈ orthogonalComplement u ↔ ⟪u, w⟫_ℝ = 0 := Iff.rfl

/-- **Weak second-order KKT multipliers** (`Eq. (3.10)–(3.14)`, `main.tex:466-474`): `(lam, μ)`
with `lam ≥ 0`, `lam ≠ 0`, `μ ≥ 0`, stationarity, second-order `max` inner-product nonnegativity,
complementary slackness outside `L(xBar; uBar)` and `I(xBar; uBar)`, and nonnegativity of
`∑ lam_l ⟪∇f_l(xBar), w⟫` on `𝒞(xBar, uBar) ∩ uBar⊥`. -/
@[expose, nolint defsWithUnderscore]
def IsWeakSecondOrderKKT {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar uBar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : Prop :=
  (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
  (∑ l, lam l • gradient (fun x ↦ f x l) xBar +
    ∑ i, μ i • gradient (fun x ↦ g x i) xBar = 0) ∧
  (0 ≤ ∑ l, lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar +
    ∑ i, μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar) ∧
  (∀ l ∉ dirObjActiveIndices f xBar uBar, lam l = 0) ∧
  (∀ i ∉ dirActiveIndices g xBar uBar, μ i = 0) ∧
  (∀ w ∈ dirCriticalCone g xBar uBar ∩ orthogonalComplement uBar,
    0 ≤ ∑ l, lam l * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ)

/-- **Strong second-order KKT multipliers** (`Eq. (3.17)–(3.21)`, `main.tex:561-571`): `(lam, μ)`
with strictly positive `lam l > 0` for all `l`, `μ ≥ 0`, stationarity, strict second-order `min`
inner-product positivity, complementary slackness outside `I(xBar; uBar)`, and strict positivity
of `∑ lam_l ⟪∇f_l(xBar), w⟫` on `(𝒞(xBar, uBar) ∩ uBar⊥) \ {0}`. -/
@[expose, nolint defsWithUnderscore]
def IsStrongSecondOrderKKT {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) (xBar uBar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : Prop :=
  (∀ l, 0 < lam l) ∧ (∀ i, 0 ≤ μ i) ∧
  (∑ l, lam l • gradient (fun x ↦ f x l) xBar +
    ∑ i, μ i • gradient (fun x ↦ g x i) xBar = 0) ∧
  (0 < ∑ l, lam l * minSecondOrderInner (fun x ↦ f x l) xBar uBar +
    ∑ i, μ i * minSecondOrderInner (fun x ↦ g x i) xBar uBar) ∧
  (∀ i ∉ dirActiveIndices g xBar uBar, μ i = 0) ∧
  (∀ w ∈ (dirCriticalCone g xBar uBar ∩ orthogonalComplement uBar) \ {0},
    0 < ∑ l, lam l * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ)

/-- **Remark 3.8 (`main.tex:548-554`)**: The second-order inequality `Eq. (3.11)`
(`main.tex:468`) in `IsWeakSecondOrderKKT` is equivalently written in terms of `sSup` over the
limiting second-order subdifferentials `∂²f_l(xBar)(uBar)` and `∂²g_i(xBar)(uBar)`. -/
lemma weakSecondOrderKKT_secondOrderCond_iff_sSup {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar uBar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    (0 ≤ ∑ l, lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar +
      ∑ i, μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar) ↔
    (0 ≤ ∑ l, lam l * sSup {r : ℝ | ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff
          (fun x ↦ (f x l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) uBar,
          r = ⟪ξ, uBar⟫_ℝ} +
      ∑ i, μ i * sSup {r : ℝ | ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff
          (fun x ↦ (g x i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) uBar,
          r = ⟪ζ, uBar⟫_ℝ}) := by
  have heq_f (l : Fin m) :
      ((fun ξ ↦ ⟪ξ, uBar⟫_ℝ) '' VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (f x l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) uBar) =
      {r : ℝ | ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (f x l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) uBar,
        r = ⟪ξ, uBar⟫_ℝ} := by
    ext r; simp [eq_comm]
  have heq_g (i : Fin p) :
      ((fun ζ ↦ ⟪ζ, uBar⟫_ℝ) '' VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (g x i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) uBar) =
      {r : ℝ | ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (g x i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) uBar,
        r = ⟪ζ, uBar⟫_ℝ} := by
    ext r; simp [eq_comm]
  simp only [maxSecondOrderInner_def, heq_f, heq_g]

/-- **Remark 3.10 (`main.tex:653-659`)**: The second-order inequality `Eq. (3.18)`
(`main.tex:564`) in `IsStrongSecondOrderKKT` is equivalently written in terms of `sInf` over the
limiting second-order subdifferentials `∂²f_l(xBar)(uBar)` and `∂²g_i(xBar)(uBar)`. -/
lemma strongSecondOrderKKT_secondOrderCond_iff_sInf {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ)
    (xBar uBar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    (0 < ∑ l, lam l * minSecondOrderInner (fun x ↦ f x l) xBar uBar +
      ∑ i, μ i * minSecondOrderInner (fun x ↦ g x i) xBar uBar) ↔
    (0 < ∑ l, lam l * sInf {r : ℝ | ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff
          (fun x ↦ (f x l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) uBar,
          r = ⟪ξ, uBar⟫_ℝ} +
      ∑ i, μ i * sInf {r : ℝ | ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff
          (fun x ↦ (g x i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) uBar,
          r = ⟪ζ, uBar⟫_ℝ}) := by
  have heq_f (l : Fin m) :
      ((fun ξ ↦ ⟪ξ, uBar⟫_ℝ) '' VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (f x l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) uBar) =
      {r : ℝ | ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (f x l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) uBar,
        r = ⟪ξ, uBar⟫_ℝ} := by
    ext r; simp [eq_comm]
  have heq_g (i : Fin p) :
      ((fun ζ ↦ ⟪ζ, uBar⟫_ℝ) '' VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (g x i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) uBar) =
      {r : ℝ | ∃ ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff
        (fun x ↦ (g x i : EReal)) xBar (gradient (fun x ↦ g x i) xBar) uBar,
        r = ⟪ζ, uBar⟫_ℝ} := by
    ext r; simp [eq_comm]
  simp only [minSecondOrderInner_def, heq_f, heq_g]

end CriticalConesAndMultipliers

section SecondOrderNecessary

/-- **Theorem 3.7 (`main.tex:465-477`)**: Let `xBar` be a local weak efficient solution to `(VOP)`
with `C^{1,1}` objectives and constraints. Suppose `(ASCQ)` holds at `xBar` for every critical
direction `u ∈ 𝒞(xBar)`. Then for every `uBar ∈ 𝒞(xBar)`, there exists a pair of weak
second-order KKT multipliers `(lam, μ)` satisfying Eq. (3.10)–(3.14) (`main.tex:466-474`). -/
theorem exists_weakSecondOrderKKT_of_isLocalWeakEfficient {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hf : ∀ l, IsC11 (fun x ↦ f x l)) (hg : ∀ i, IsC11 (fun x ↦ g x i))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : IsLocalWeakEfficient f g xBar)
    (hASOCQ : ∀ u ∈ criticalDirections f g xBar, SatisfiesASOCQ g xBar u)
    {uBar : EuclideanSpace ℝ (Fin n)} (huBar : uBar ∈ criticalDirections f g xBar) :
    ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ), IsWeakSecondOrderKKT f g xBar uBar lam μ := by
  classical
  have hm_ne : Nonempty (Fin m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exfalso
      obtain ⟨U, hU, hno⟩ := hxBar.2
      exact hno ⟨xBar, ⟨mem_of_mem_nhds hU, hxBar.1⟩, fun l ↦ Fin.elim0 l⟩
    · exact ⟨⟨0, hm_pos⟩⟩
  have : Nonempty (Fin m) := hm_ne
  have hACQ : SatisfiesACQ g xBar :=
    (satisfiesASOCQ_zero_iff_satisfiesACQ hg xBar).1
      (hASOCQ 0 (zero_mem_criticalDirections f g xBar))
  have hfirst_no : ¬ ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0) ∧
      (∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0) :=
    not_exists_strictObj_dir_of_isLocalWeakEfficient (fun l ↦ (hf l).1) hxBar hACQ
  have hno_uv : ¬ ∃ (u v : EuclideanSpace ℝ (Fin n)),
      (∀ l, lexLT (F2 f xBar u v l) (0, 0)) ∧
      (∀ i ∈ activeIndices g xBar, lexLE (G2 g xBar u v i) (0, 0)) := by
    rintro ⟨u, v, hF2, hG2⟩
    have hvL2 : v ∈ L2 g xBar u := hG2
    have hfu_le : ∀ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ ≤ 0 :=
      fun l ↦ (lexLT_zero_iff.1 (hF2 l)).1
    have hgu_le : ∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0 :=
      fun i hi ↦ (lexLE_zero_iff.1 (hG2 i hi)).1
    have hex_f0 : ∃ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0 := by
      by_contra hnot
      push Not at hnot
      exact hfirst_no ⟨u, fun l ↦ lt_of_le_of_ne (hfu_le l) (hnot l), hgu_le⟩
    have hu_crit : u ∈ criticalDirections f g xBar := ⟨hfu_le, hex_f0, hgu_le⟩
    have hvT2 : v ∈ VariationalAnalysis.secondOrderTangentSet (feasibleSet g) xBar u :=
      hASOCQ u hu_crit hvL2
    rw [VariationalAnalysis.mem_secondOrderTangentSet_iff] at hvT2
    obtain ⟨tSeq, vSeq, ht_pos, ht_lim, hv_lim, hmem⟩ := hvT2
    let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      xBar + tSeq k • u + (tSeq k ^ 2 / 2) • vSeq k
    have hmem' (k : ℕ) : xSeq k ∈ feasibleSet g := by
      convert hmem k using 3
      ring
    have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
      have h1 := (ht_lim.smul_const u).add (((ht_lim.pow 2).div_const 2).smul hv_lim)
      simpa only [xSeq, zero_pow two_ne_zero, zero_smul, zero_div, add_zero, add_assoc] using
        (tendsto_const_nhds (x := xBar)).add h1
    have hev_f : ∀ l : Fin m, ∀ᶠ k in atTop, f (xSeq k) l < f xBar l := by
      intro l
      by_cases hfu0 : ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0
      · have hv_lt : ⟪gradient (fun x ↦ f x l) xBar, v⟫_ℝ +
            maxSecondOrderInner (fun x ↦ f x l) xBar u < 0 :=
          (lexLT_zero_iff.1 (hF2 l)).2 hfu0
        have hex_mvt2 : ∀ k : ℕ, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
            f (xSeq k) l - f (xBar + tSeq k • u) l =
              ⟪gradient (fun x ↦ f x l)
                  ((xBar + tSeq k • u) + γ • (xSeq k - (xBar + tSeq k • u))),
                xSeq k - (xBar + tSeq k • u)⟫_ℝ :=
          fun k ↦ exists_mvt_gradient_open (hf l).1 (xBar + tSeq k • u) (xSeq k)
        choose γSeq hγ_mem hγ_eq using hex_mvt2
        let γPt : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
          (xBar + tSeq k • u) + γSeq k • (xSeq k - (xBar + tSeq k • u))
        have hγPt_lim : Tendsto γPt atTop (𝓝 xBar) := by
          have h1 : Tendsto (fun k ↦ xBar + tSeq k • u) atTop (𝓝 xBar) := by
            simpa only [zero_smul, add_zero] using
              (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
          have hdiff : Tendsto (fun k ↦ γSeq k • (xSeq k - (xBar + tSeq k • u))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
              (by simpa [sub_self] using (hx_lim.sub h1).norm)
            rw [norm_smul, Real.norm_of_nonneg (hγ_mem k).1.le]
            exact mul_le_of_le_one_left (norm_nonneg _) (hγ_mem k).2.le
          simpa only [γPt, add_zero] using h1.add hdiff
        have hex_tay : ∀ k : ℕ, ∃ σ ∈ segment ℝ xBar (xBar + tSeq k • u),
            ∃ ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (f y l : EReal)) σ
              (gradient (fun x ↦ f x l) σ) u,
            f (xBar + tSeq k • u) l - f xBar l -
                tSeq k * ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ ≤
              (1 / 2 : ℝ) * tSeq k ^ 2 * ⟪ξ, u⟫_ℝ :=
          fun k ↦ exists_secondOrderTaylor_upper_step (hf l) xBar u (ht_pos k)
        choose σSeq hσ_mem ξSeq hξ_mem htay_ub using hex_tay
        have hσ_lim : Tendsto σSeq atTop (𝓝 xBar) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa [zero_mul] using ht_lim.mul_const ‖u‖)
          rcases hσ_mem k with ⟨a, b, ha, hb, hab, heq⟩
          have hsub : σSeq k - xBar = b • (tSeq k • u) := by
            have : a • xBar + b • (xBar + tSeq k • u) = (a + b) • xBar + b • (tSeq k • u) := by
              rw [smul_add, add_smul]; abel
            rw [hab, one_smul] at this
            rw [← heq, this, add_sub_cancel_left]
          have htk_pos := ht_pos k
          rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg htk_pos.le]
          have hb1 : b ≤ 1 := by linarith
          calc b * (tSeq k * ‖u‖) ≤ 1 * (tSeq k * ‖u‖) :=
                mul_le_mul_of_nonneg_right hb1 (by positivity)
            _ = tSeq k * ‖u‖ := one_mul _
        obtain ⟨U, hU, R, _, hbd⟩ := ((secondOrderSubdiff_properties (hf l) xBar).2.2 u).1
        let ε : ℝ := -(⟪gradient (fun x ↦ f x l) xBar, v⟫_ℝ +
            maxSecondOrderInner (fun x ↦ f x l) xBar u) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith [hv_lt]
        have hev_grad : ∀ᶠ k in atTop,
            ⟪gradient (fun x ↦ f x l) (γPt k), vSeq k⟫_ℝ <
              ⟪gradient (fun x ↦ f x l) xBar, v⟫_ℝ + ε :=
          (((hf l).2.continuous.continuousAt.tendsto.comp hγPt_lim).inner (𝕜 := ℝ)
            hv_lim).eventually (Iio_mem_nhds (by linarith))
        have hev_ξ : ∀ᶠ k in atTop,
            ⟪ξSeq k, u⟫_ℝ < maxSecondOrderInner (fun x ↦ f x l) xBar u + ε := by
          by_contra hnot
          rw [Filter.not_eventually] at hnot
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ_lim.eventually hU)
          have hfreq : ∃ᶠ k in atTop, N ≤ k ∧
              maxSecondOrderInner (fun x ↦ f x l) xBar u + ε ≤ ⟪ξSeq k, u⟫_ℝ := by
            rw [Filter.frequently_atTop] at hnot ⊢
            intro M
            obtain ⟨k, hkM, hk⟩ := hnot (max M N)
            exact ⟨k, (le_max_left M N).trans hkM, ⟨(le_max_right M N).trans hkM, not_lt.1 hk⟩⟩
          obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq
          have hφ_bd : ∀ k, ξSeq (φ k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
            fun k ↦ by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hbd (σSeq (φ k)) (hN (φ k) (hφ_prop k).1) (ξSeq (φ k)) (hξ_mem (φ k))
          obtain ⟨ξBar, _, ψ, hψ_mono, hξ_lim⟩ :=
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hφ_bd
          have hξBar_mem : ξBar ∈ VariationalAnalysis.innerSecondOrderSubdiff
              (fun y ↦ (f y l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) u :=
            ((secondOrderSubdiff_properties (hf l) xBar).2.2 u).2
              (fun k ↦ σSeq (φ (ψ k))) (fun k ↦ ξSeq (φ (ψ k))) ξBar
              (hσ_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hξ_lim
              (fun k ↦ hξ_mem (φ (ψ k)))
          have hlim_inn := hξ_lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))
          have hge_inn : maxSecondOrderInner (fun x ↦ f x l) xBar u + ε ≤ ⟪ξBar, u⟫_ℝ :=
            ge_of_tendsto' hlim_inn fun k ↦ (hφ_prop (ψ k)).2
          linarith [le_maxSecondOrderInner_of_mem (hf l) hξBar_mem]
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_grad.and hev_ξ)
        rw [eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        have ⟨hk1, hk2⟩ := hN k hk
        have hsub_t : xSeq k - (xBar + tSeq k • u) = (tSeq k ^ 2 / 2) • vSeq k := by
          dsimp [xSeq]; abel
        have hf1 : f (xSeq k) l - f (xBar + tSeq k • u) l =
            (1 / 2 : ℝ) * tSeq k ^ 2 * ⟪gradient (fun x ↦ f x l) (γPt k), vSeq k⟫_ℝ := by
          have heq := hγ_eq k
          rw [hsub_t, inner_smul_right] at heq
          dsimp [γPt]
          rw [hsub_t, heq]; ring
        have hf2 := htay_ub k
        rw [hfu0, mul_zero, sub_zero] at hf2
        have hsum_neg : ⟪gradient (fun x ↦ f x l) (γPt k), vSeq k⟫_ℝ + ⟪ξSeq k, u⟫_ℝ < 0 := by
          dsimp [ε] at hk1 hk2; linarith
        have hmul_neg : (1 / 2 : ℝ) * tSeq k ^ 2 *
            (⟪gradient (fun x ↦ f x l) (γPt k), vSeq k⟫_ℝ + ⟪ξSeq k, u⟫_ℝ) < 0 :=
          mul_neg_of_pos_of_neg (by positivity [ht_pos k]) hsum_neg
        linarith
      · have hfu_lt : ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0 :=
          lt_of_le_of_ne (hfu_le l) hfu0
        have hex_mvt : ∀ k : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
            f (xSeq k) l - f xBar l =
              ⟪gradient (fun x ↦ f x l) (xBar + θ • (xSeq k - xBar)), xSeq k - xBar⟫_ℝ :=
          fun k ↦ exists_mvt_gradient_open (hf l).1 xBar (xSeq k)
        choose θSeq hθ_mem hθ_eq using hex_mvt
        let ptSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + θSeq k • (xSeq k - xBar)
        have hpt_lim : Tendsto ptSeq atTop (𝓝 xBar) := by
          have hdiff : Tendsto (fun k ↦ θSeq k • (xSeq k - xBar)) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
              (by simpa [sub_self] using (hx_lim.sub (tendsto_const_nhds (x := xBar))).norm)
            rw [norm_smul, Real.norm_of_nonneg (hθ_mem k).1.le]
            exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem k).2.le
          simpa only [ptSeq, add_zero] using (tendsto_const_nhds (x := xBar)).add hdiff
        have hdir_lim : Tendsto (fun k ↦ u + (tSeq k / 2) • vSeq k) atTop (𝓝 u) := by
          have h0 := (ht_lim.div_const 2).smul hv_lim
          simpa only [zero_div, zero_smul, add_zero] using (tendsto_const_nhds (x := u)).add h0
        have hinn_lim : Tendsto (fun k ↦
            ⟪gradient (fun x ↦ f x l) (ptSeq k), u + (tSeq k / 2) • vSeq k⟫_ℝ) atTop
            (𝓝 ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ) :=
          (((hf l).2.continuous.continuousAt.tendsto.comp hpt_lim).inner (𝕜 := ℝ) hdir_lim)
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hinn_lim.eventually (Iio_mem_nhds hfu_lt))
        rw [eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        have hx_sub : xSeq k - xBar = tSeq k • (u + (tSeq k / 2) • vSeq k) := by
          have h1 : xSeq k - xBar = tSeq k • u + (tSeq k ^ 2 / 2) • vSeq k := by
            dsimp [xSeq]; abel
          have hsc : tSeq k ^ 2 / 2 = tSeq k * (tSeq k / 2) := by
            rw [sq, ← mul_div_assoc (tSeq k) (tSeq k) 2]
          rw [h1, smul_add (tSeq k) u ((tSeq k / 2) • vSeq k), smul_smul, hsc]
        have heq := hθ_eq k
        rw [hx_sub, inner_smul_right] at heq
        have hneg : tSeq k *
            ⟪gradient (fun x ↦ f x l) (ptSeq k), u + (tSeq k / 2) • vSeq k⟫_ℝ < 0 :=
          mul_neg_of_pos_of_neg (ht_pos k) (hN k hk)
        dsimp [ptSeq] at hneg
        rw [hx_sub, ← heq] at hneg
        linarith
    obtain ⟨U, hU, hno⟩ := hxBar.2
    obtain ⟨k, hkU, hkf⟩ := ((hx_lim.eventually hU).and (eventually_all.2 hev_f)).exists
    exact hno ⟨xSeq k, ⟨hkU, hmem' k⟩, hkf⟩
  have hL_ne : Nonempty {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar} := by
    obtain ⟨l₀, hl₀⟩ := huBar.2.1
    exact ⟨⟨l₀, mem_dirObjActiveIndices_iff.2 hl₀⟩⟩
  have : Nonempty {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar} := hL_ne
  have hno_v : ¬ ∃ v : EuclideanSpace ℝ (Fin n),
      (∀ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
        ⟪gradient (fun x ↦ f x l.1) xBar, v⟫_ℝ +
          maxSecondOrderInner (fun x ↦ f x l.1) xBar uBar < 0) ∧
      (∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar uBar},
        ⟪gradient (fun x ↦ g x i.1) xBar, v⟫_ℝ +
          maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar ≤ 0) := by
    rintro ⟨v, hfv, hgv⟩
    refine hno_uv ⟨uBar, v, fun l ↦ ?_, fun i hi ↦ ?_⟩
    · rw [F2_def, lexLT_zero_iff]
      refine ⟨huBar.1 l, fun h0 ↦ ?_⟩
      exact hfv ⟨l, mem_dirObjActiveIndices_iff.2 h0⟩
    · rw [G2_def, lexLE_zero_iff]
      refine ⟨huBar.2.2 i hi, fun h0 ↦ ?_⟩
      exact hgv ⟨i, mem_dirActiveIndices_iff.2 ⟨mem_activeIndices_iff.1 hi, h0⟩⟩
  have h_extract : ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      (∑ l, lam l • gradient (fun x ↦ f x l) xBar +
        ∑ i, μ i • gradient (fun x ↦ g x i) xBar = 0) ∧
      (0 ≤ ∑ l, lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar +
        ∑ i, μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar) ∧
      (∀ l ∉ dirObjActiveIndices f xBar uBar, lam l = 0) ∧
      (∀ i ∉ dirActiveIndices g xBar uBar, μ i = 0) := by
    by_cases hC_feas : ∃ v₀ : EuclideanSpace ℝ (Fin n),
        ∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar uBar},
          ⟪gradient (fun x ↦ g x i.1) xBar, v₀⟫_ℝ +
            maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar ≤ 0
    · obtain ⟨lam_L, μ_I, hlam_nn, hlam_ne, hμ_nn, hsum_grad, hsum_max⟩ :=
        LinearProgramming.exists_nonneg_dual_sum_of_not_exists_inner_add_lt_zero_and_le_zero
          hC_feas hno_v
      let lam : Fin m → ℝ := fun l ↦
        if hl : l ∈ dirObjActiveIndices f xBar uBar then lam_L ⟨l, hl⟩ else 0
      let μ : Fin p → ℝ := fun i ↦
        if hi : i ∈ dirActiveIndices g xBar uBar then μ_I ⟨i, hi⟩ else 0
      have hlam_supp : ∀ l ∉ dirObjActiveIndices f xBar uBar, lam l = 0 :=
        fun l hl ↦ by dsimp [lam]; exact dite_eq_right fun h ↦ (hl h).elim
      have hμ_supp : ∀ i ∉ dirActiveIndices g xBar uBar, μ i = 0 :=
        fun i hi ↦ by dsimp [μ]; exact dite_eq_right fun h ↦ (hi h).elim
      have hlam_nn' : ∀ l, 0 ≤ lam l := fun l ↦ by
        dsimp [lam]; split_ifs with hl
        · exact hlam_nn ⟨l, hl⟩
        · exact le_rfl
      have hμ_nn' : ∀ i, 0 ≤ μ i := fun i ↦ by
        dsimp [μ]; split_ifs with hi
        · exact hμ_nn ⟨i, hi⟩
        · exact le_rfl
      have hlam_ne' : lam ≠ 0 := by
        intro h0
        apply hlam_ne
        ext ⟨l, hl⟩
        have h := congrFun h0 l
        simp only [lam, hl, ↓reduceDIte] at h
        exact h
      have hsum_f_eq : ∑ l : Fin m, lam l • gradient (fun x ↦ f x l) xBar =
          ∑ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
            lam_L l • gradient (fun x ↦ f x l.1) xBar := by
        rw [sum_subtype_filter_eq (dirObjActiveIndices f xBar uBar)
          (fun l ↦ lam l • gradient (fun x ↦ f x l) xBar)
          (fun l hl ↦ by rw [hlam_supp l hl, zero_smul])]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [lam, l.2, ↓reduceDIte]
      have hsum_g_eq : ∑ i : Fin p, μ i • gradient (fun x ↦ g x i) xBar =
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar uBar},
            μ_I i • gradient (fun x ↦ g x i.1) xBar := by
        rw [sum_subtype_filter_eq (dirActiveIndices g xBar uBar)
          (fun i ↦ μ i • gradient (fun x ↦ g x i) xBar)
          (fun i hi ↦ by rw [hμ_supp i hi, zero_smul])]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [μ, i.2, ↓reduceDIte]
      have hmax_f_eq : ∑ l : Fin m, lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar =
          ∑ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
            lam_L l * maxSecondOrderInner (fun x ↦ f x l.1) xBar uBar := by
        rw [sum_subtype_filter_eq (dirObjActiveIndices f xBar uBar)
          (fun l ↦ lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar)
          (fun l hl ↦ by rw [hlam_supp l hl, zero_mul])]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [lam, l.2, ↓reduceDIte]
      have hmax_g_eq : ∑ i : Fin p, μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar =
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar uBar},
            μ_I i * maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar := by
        rw [sum_subtype_filter_eq (dirActiveIndices g xBar uBar)
          (fun i ↦ μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar)
          (fun i hi ↦ by rw [hμ_supp i hi, zero_mul])]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [μ, i.2, ↓reduceDIte]
      refine ⟨lam, μ, hlam_nn', hlam_ne', hμ_nn', ?_, ?_, hlam_supp, hμ_supp⟩
      · rw [hsum_f_eq, hsum_g_eq]; exact hsum_grad
      · rw [hmax_f_eq, hmax_g_eq]; exact hsum_max
    · have hhom_infeas : ¬ ∃ w : EuclideanSpace ℝ (Fin n),
          (∀ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
            ⟪gradient (fun x ↦ f x l.1) xBar, w⟫_ℝ < 0) ∧
          (∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar uBar},
            ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ ≤ 0) := by
        rintro ⟨w, hfw, hgw⟩
        let S_f := Finset.univ.filter fun l : Fin m ↦ l ∉ dirObjActiveIndices f xBar uBar
        let S_g := (activeIndices g xBar).filter fun i : Fin p ↦ i ∉ dirActiveIndices g xBar uBar
        have hpos_f : ∀ l ∈ S_f, 0 < -⟪gradient (fun x ↦ f x l) xBar, uBar⟫_ℝ := by
          intro l hl
          have hnot0 : ⟪gradient (fun x ↦ f x l) xBar, uBar⟫_ℝ ≠ 0 := by
            simpa [S_f] using hl
          linarith [lt_of_le_of_ne (huBar.1 l) hnot0]
        have hpos_g : ∀ i ∈ S_g, 0 < -⟪gradient (fun x ↦ g x i) xBar, uBar⟫_ℝ := by
          intro i hi
          simp only [S_g, Finset.mem_filter, mem_dirActiveIndices_iff, not_and] at hi
          have hnot0 : ⟪gradient (fun x ↦ g x i) xBar, uBar⟫_ℝ ≠ 0 :=
            hi.2 (mem_activeIndices_iff.1 hi.1)
          linarith [lt_of_le_of_ne (huBar.2.2 i hi.1) hnot0]
        let B : ℝ := 1 +
          (∑ l ∈ S_f, |⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ|) +
          (∑ i ∈ S_g, |⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ|)
        have hB : 0 < B := by
          have h1 : 0 ≤ ∑ l ∈ S_f, |⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h2 : 0 ≤ ∑ i ∈ S_g, |⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          dsimp [B]; linarith
        let T_pos : Finset ℝ := insert 1
          ((S_f.image fun l ↦ -⟪gradient (fun x ↦ f x l) xBar, uBar⟫_ℝ / (2 * B)) ∪
           (S_g.image fun i ↦ -⟪gradient (fun x ↦ g x i) xBar, uBar⟫_ℝ / (2 * B)))
        let δ : ℝ := T_pos.min' (Finset.insert_nonempty 1 _)
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_min'_iff]
          intro r hr
          rcases Finset.mem_insert.1 hr with rfl | hr
          · exact zero_lt_one
          · rcases Finset.mem_union.1 hr with hr | hr
            · rcases Finset.mem_image.1 hr with ⟨l, hl, rfl⟩
              exact div_pos (hpos_f l hl) (by positivity)
            · rcases Finset.mem_image.1 hr with ⟨i, hi, rfl⟩
              exact div_pos (hpos_g i hi) (by positivity)
        refine hfirst_no ⟨uBar + δ • w, fun l ↦ ?_, fun i hi ↦ ?_⟩
        · rw [inner_add_right, inner_smul_right]
          by_cases hl : l ∈ dirObjActiveIndices f xBar uBar
          · rw [mem_dirObjActiveIndices_iff.1 hl, zero_add]
            exact mul_neg_of_pos_of_neg hδ_pos (hfw ⟨l, hl⟩)
          · have hlS : l ∈ S_f := Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩
            have hle_B : |⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ| ≤ B := by
              have hle1 : |⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ| ≤
                  ∑ j ∈ S_f, |⟪gradient (fun x ↦ f x j) xBar, w⟫_ℝ| :=
                Finset.single_le_sum (f := fun j ↦ |⟪gradient (fun x ↦ f x j) xBar, w⟫_ℝ|)
                  (fun _ _ ↦ abs_nonneg _) hlS
              have hle2 : 0 ≤ ∑ j ∈ S_g, |⟪gradient (fun x ↦ g x j) xBar, w⟫_ℝ| :=
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
              dsimp [B]; linarith
            have hδ_le : δ ≤ -⟪gradient (fun x ↦ f x l) xBar, uBar⟫_ℝ / (2 * B) :=
              Finset.min'_le T_pos _ (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hlS)))
            have h1 : δ * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ ≤ δ * B :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle_B) hδ_pos.le
            have h2 : δ * (2 * B) ≤ -⟪gradient (fun x ↦ f x l) xBar, uBar⟫_ℝ :=
              (le_div_iff₀ (by positivity)).1 hδ_le
            have hpos := hpos_f l hlS
            linarith
        · rw [inner_add_right, inner_smul_right]
          by_cases hid : i ∈ dirActiveIndices g xBar uBar
          · rw [(mem_dirActiveIndices_iff.1 hid).2, zero_add]
            exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hgw ⟨i, hid⟩)
          · have hiS : i ∈ S_g := Finset.mem_filter.2 ⟨hi, hid⟩
            have hle_B : |⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ| ≤ B := by
              have hle1 : 0 ≤ ∑ j ∈ S_f, |⟪gradient (fun x ↦ f x j) xBar, w⟫_ℝ| :=
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
              have hle2 : |⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ| ≤
                  ∑ j ∈ S_g, |⟪gradient (fun x ↦ g x j) xBar, w⟫_ℝ| :=
                Finset.single_le_sum (f := fun j ↦ |⟪gradient (fun x ↦ g x j) xBar, w⟫_ℝ|)
                  (fun _ _ ↦ abs_nonneg _) hiS
              dsimp [B]; linarith
            have hδ_le : δ ≤ -⟪gradient (fun x ↦ g x i) xBar, uBar⟫_ℝ / (2 * B) :=
              Finset.min'_le T_pos _ (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiS)))
            have h1 : δ * ⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ ≤ δ * B :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle_B) hδ_pos.le
            have h2 : δ * (2 * B) ≤ -⟪gradient (fun x ↦ g x i) xBar, uBar⟫_ℝ :=
              (le_div_iff₀ (by positivity)).1 hδ_le
            have hpos := hpos_g i hiS
            linarith
      obtain ⟨lam_L, μ₁_I, hlam_nn, hlam_ne, hμ₁_nn, hsum_grad₁⟩ :=
        LinearProgramming.exists_nonneg_dual_sum_of_not_exists_inner_lt_zero_and_le_zero
          hhom_infeas
      let I_sub := {i : Fin p // i ∈ dirActiveIndices g xBar uBar}
      let D : Matrix I_sub (Fin n) ℝ :=
        Matrix.of fun i k ↦ (gradient (fun x ↦ g x i.1) xBar).ofLp k
      let d : I_sub → ℝ :=
        fun i ↦ -maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar
      have hD_infeas : ¬ ∃ x : Fin n → ℝ, D *ᵥ x ≤ d := by
        rintro ⟨x, hx⟩
        refine hC_feas ⟨WithLp.toLp 2 x, fun i ↦ ?_⟩
        have hi := hx i
        simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
        have hinn : ⟪gradient (fun x ↦ g x i.1) xBar, WithLp.toLp 2 x⟫_ℝ =
            ∑ k : Fin n, (gradient (fun x ↦ g x i.1) xBar).ofLp k * x k := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, mul_comm]
        linarith
      obtain ⟨ν_I, hν_nn, hDν, hνd⟩ :=
        not_not.mp ((D.exists_mulVec_le_iff_not_exists_dual d).not.mp hD_infeas)
      have hν_grad : ∑ i : I_sub, ν_I i • gradient (fun x ↦ g x i.1) xBar = 0 := by
        ext k
        have hk := congrFun hDν k
        simpa [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hk
      have hν_pos : 0 < ∑ i : I_sub, ν_I i * maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar := by
        simp only [dotProduct, d, mul_neg, Finset.sum_neg_distrib] at hνd
        linarith
      let S_ν : ℝ := ∑ i : I_sub, ν_I i * maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar
      let rhs₁ : ℝ :=
        (∑ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
          lam_L l * maxSecondOrderInner (fun x ↦ f x l.1) xBar uBar) +
        (∑ i : I_sub,
          μ₁_I i * maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar)
      let M : ℝ := max 0 (-rhs₁ / S_ν) + 1
      have hM_pos : 0 < M := by
        have : 0 ≤ max 0 (-rhs₁ / S_ν) := le_max_left _ _
        dsimp [M]; linarith
      let lam : Fin m → ℝ := fun l ↦
        if hl : l ∈ dirObjActiveIndices f xBar uBar then lam_L ⟨l, hl⟩ else 0
      let μ : Fin p → ℝ := fun i ↦
        if hi : i ∈ dirActiveIndices g xBar uBar then μ₁_I ⟨i, hi⟩ + M * ν_I ⟨i, hi⟩ else 0
      have hlam_supp : ∀ l ∉ dirObjActiveIndices f xBar uBar, lam l = 0 :=
        fun l hl ↦ by dsimp [lam]; exact dite_eq_right fun h ↦ (hl h).elim
      have hμ_supp : ∀ i ∉ dirActiveIndices g xBar uBar, μ i = 0 :=
        fun i hi ↦ by dsimp [μ]; exact dite_eq_right fun h ↦ (hi h).elim
      have hlam_nn' : ∀ l, 0 ≤ lam l := fun l ↦ by
        dsimp [lam]; split_ifs with hl
        · exact hlam_nn ⟨l, hl⟩
        · exact le_rfl
      have hμ_nn' : ∀ i, 0 ≤ μ i := fun i ↦ by
        dsimp [μ]; split_ifs with hi
        · exact add_nonneg (hμ₁_nn ⟨i, hi⟩) (mul_nonneg hM_pos.le (hν_nn ⟨i, hi⟩))
        · exact le_rfl
      have hlam_ne' : lam ≠ 0 := by
        intro h0
        apply hlam_ne
        ext ⟨l, hl⟩
        have h := congrFun h0 l
        simp only [lam, hl, ↓reduceDIte] at h
        exact h
      have hμ_val : ∀ i : I_sub, μ i.1 = μ₁_I i + M * ν_I i := fun i ↦ by
        dsimp [μ]
        exact dite_eq_left i.2
      have hsum_f_eq : ∑ l : Fin m, lam l • gradient (fun x ↦ f x l) xBar =
          ∑ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
            lam_L l • gradient (fun x ↦ f x l.1) xBar := by
        rw [sum_subtype_filter_eq (dirObjActiveIndices f xBar uBar)
          (fun l ↦ lam l • gradient (fun x ↦ f x l) xBar)
          (fun l hl ↦ by rw [hlam_supp l hl, zero_smul])]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [lam, l.2, ↓reduceDIte]
      have hsum_g_eq : ∑ i : Fin p, μ i • gradient (fun x ↦ g x i) xBar =
          (∑ i : I_sub, μ₁_I i • gradient (fun x ↦ g x i.1) xBar) +
            M • ∑ i : I_sub, ν_I i • gradient (fun x ↦ g x i.1) xBar := by
        rw [sum_subtype_filter_eq (dirActiveIndices g xBar uBar)
          (fun i ↦ μ i • gradient (fun x ↦ g x i) xBar)
          (fun i hi ↦ by rw [hμ_supp i hi, zero_smul])]
        simp_rw [hμ_val, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]; rfl
      have hmax_f_eq : ∑ l : Fin m, lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar =
          ∑ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
            lam_L l * maxSecondOrderInner (fun x ↦ f x l.1) xBar uBar := by
        rw [sum_subtype_filter_eq (dirObjActiveIndices f xBar uBar)
          (fun l ↦ lam l * maxSecondOrderInner (fun x ↦ f x l) xBar uBar)
          (fun l hl ↦ by rw [hlam_supp l hl, zero_mul])]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [lam, l.2, ↓reduceDIte]
      have hmax_g_eq : ∑ i : Fin p, μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar =
          (∑ i : I_sub, μ₁_I i * maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar) +
            M * S_ν := by
        rw [sum_subtype_filter_eq (dirActiveIndices g xBar uBar)
          (fun i ↦ μ i * maxSecondOrderInner (fun x ↦ g x i) xBar uBar)
          (fun i hi ↦ by rw [hμ_supp i hi, zero_mul])]
        simp_rw [hμ_val, add_mul, Finset.sum_add_distrib, S_ν, Finset.mul_sum, mul_assoc]; rfl
      refine ⟨lam, μ, hlam_nn', hlam_ne', hμ_nn', ?_, ?_, hlam_supp, hμ_supp⟩
      · rw [hsum_f_eq, hsum_g_eq, hν_grad, smul_zero, add_zero]
        exact hsum_grad₁
      · rw [hmax_f_eq, hmax_g_eq]
        have hM_ge : -rhs₁ / S_ν ≤ M := le_trans (le_max_right _ _) (by dsimp [M]; linarith)
        have hmul_ge : -rhs₁ ≤ M * S_ν := (div_le_iff₀ hν_pos).1 hM_ge
        have hsum_ge : -(∑ l : {l : Fin m // l ∈ dirObjActiveIndices f xBar uBar},
              lam_L l * maxSecondOrderInner (fun x ↦ f x l.1) xBar uBar +
            ∑ i : I_sub, μ₁_I i * maxSecondOrderInner (fun x ↦ g x i.1) xBar uBar) ≤ M * S_ν :=
          hmul_ge
        linarith
  obtain ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hstat, hmax_cond, hlam_supp, hμ_supp⟩ := h_extract
  refine ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hstat, hmax_cond, hlam_supp, hμ_supp, fun w hw ↦ ?_⟩
  have h0 : ⟪∑ l, lam l • gradient (fun x ↦ f x l) xBar +
      ∑ i, μ i • gradient (fun x ↦ g x i) xBar, w⟫_ℝ = 0 := by
    rw [hstat, inner_zero_left]
  simp only [inner_add_left, sum_inner, real_inner_smul_left] at h0
  have hμ_nonpos : ∑ i : Fin p, μ i * ⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : i ∈ dirActiveIndices g xBar uBar
    · exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hw.1 i hi)
    · rw [hμ_supp i hi, zero_mul]
  linarith

end SecondOrderNecessary

end Papers.arxiv_2503_00927
