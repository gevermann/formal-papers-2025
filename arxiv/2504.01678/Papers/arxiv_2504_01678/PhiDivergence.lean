module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01678.KernelDRO
public import TauCeti.Analysis.Convex.Conjugate

/-!
# $\phi$-Divergence Weight Uncertainty Sets, Perspective Closure, and Weak Duality

This module formalizes the $\phi$-divergence weight uncertainty model and dual perspective
foundations from Sections 2.1 and 2.2 of Fujiyama and Kanno (`arXiv:2504.01678`) under
standard Lean axioms:

- $\phi$-divergence generators `IsDivGenerator`, perspective function `phiPerspective`
  (defining $0\phi(a/0) := a \liminf_{t \to \infty} \phi(t)/t$ for $a > 0$), divergence vector
  `phiDivergenceVec`, and weight uncertainty set `weightUncertaintySet`, with convexity,
  compactness (`isCompact_weightUncertaintySet`), and the $\tau = 0$ singleton collapse
  (`weightUncertaintySet_zero_eq_singleton`).
- Perspective closure `conjugatePerspective` of $\phi^*$, monotonicity, joint convexity in
  `(\lambda, s)`, Section 2.2 Lagrangian `droLagrangian` with its supremum characterization
  (`iSup_droLagrangian_eq_droDualObj`, `iSup_droLagrangian_eq_droDualObj_of_pos`), dual
  objectives `droDualObj` and `droDualSlackObj`, and Section 2.2 weak duality
  (`sum_mul_le_droDualObj`, `sum_mul_le_droDualSlackObj`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open Filter Set BigOperators ProbabilityTheory

section ERealHelpers

/-- Order isomorphism `x ↦ (a : EReal) + x` on `EReal`. -/
def erealAddOrderIso (a : ℝ) : EReal ≃o EReal where
  toFun x := (a : EReal) + x
  invFun x := ((-a : ℝ) : EReal) + x
  left_inv x := by
    dsimp only; induction x using EReal.rec with
    | bot | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add, neg_add_cancel_left]
  right_inv x := by
    dsimp only; induction x using EReal.rec with
    | bot | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_left]
  map_rel_iff' {x y} := by
    induction x using EReal.rec with
    | bot => induction y using EReal.rec <;> simp
    | top => induction y using EReal.rec <;> simp
    | coe rx =>
        induction y using EReal.rec with
        | bot | top => simp
        | coe ry =>
            simp only [Equiv.coe_fn_mk, ← EReal.coe_add, EReal.coe_le_coe_iff,
              add_le_add_iff_left]

/-- Evaluation formula for `erealAddOrderIso`. -/
@[simp]
lemma erealAddOrderIso_apply (a : ℝ) (x : EReal) : erealAddOrderIso a x = (a : EReal) + x := by rfl

/-- Inverse evaluation formula for `erealAddOrderIso`. -/
@[simp]
lemma erealAddOrderIso_symm_apply (a : ℝ) (x : EReal) :
    (erealAddOrderIso a).symm x = ((-a : ℝ) : EReal) + x := by rfl

/-- Order isomorphism `x ↦ (c : EReal) * x` on `EReal` for `0 < c`. -/
def erealMulOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    dsimp only; induction x using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  right_inv x := by
    dsimp only; induction x using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  map_rel_iff' {x y} := by simpa using EReal.coe_mul_le_coe_mul_iff hc x y

/-- Evaluation formula for `erealMulOrderIso`. -/
@[simp]
lemma erealMulOrderIso_apply {c : ℝ} (hc : 0 < c) (x : EReal) :
    erealMulOrderIso hc x = (c : EReal) * x := by rfl

/-- Inverse evaluation formula for `erealMulOrderIso`. -/
@[simp]
lemma erealMulOrderIso_symm_apply {c : ℝ} (hc : 0 < c) (x : EReal) :
    (erealMulOrderIso hc).symm x = ((c⁻¹ : ℝ) : EReal) * x := by rfl

/-- Coercing a finite sum of reals to `EReal` commutes with `Finset.sum`. -/
lemma coe_sum_eq_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih, EReal.coe_add]

/-- A finite sum of `EReal` terms different from `⊥` is itself different from `⊥`. -/
lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact EReal.add_ne_bot_iff.mpr
        ⟨hf a (Finset.mem_cons_self a s), ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)⟩

/-- If all summands are not `⊥` and their finite sum is bounded above by a real `B`, then every
summand is a real coercion. -/
lemma eq_coe_of_sum_le_coe {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hf_bot : ∀ i, f i ≠ ⊥) {B : ℝ} (hsum : ∑ i, f i ≤ (B : EReal)) (i : ι) :
    ∃ r : ℝ, f i = (r : EReal) := by
  classical
  have hne_top : f i ≠ ⊤ := by
    intro htop
    have hsplit : ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
    rw [hsplit, htop, EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ f fun j _ ↦ hf_bot j)] at hsum
    exact not_lt_of_ge hsum (EReal.coe_lt_top B)
  exact ⟨(f i).toReal, (EReal.coe_toReal hne_top (hf_bot i)).symm⟩

private lemma coe_mul_ne_bot_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · exact fun hbot ↦ hx
      ((erealMulOrderIso hpos).injective (hbot.trans (EReal.coe_mul_bot_of_pos hpos).symm))

private lemma le_div_of_coe_mul_eq {c : ℝ} (hc : 0 < c) {x : EReal} {s : ℝ}
    (h : (c : EReal) * x = (s : EReal)) : x ≤ ((s / c : ℝ) : EReal) := by
  have hm := congrArg (fun z : EReal ↦ ((c⁻¹ : ℝ) : EReal) * z) h
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul, inv_mul_eq_div] at hm
  exact hm.le

/-- Interchange of a nonnegative weighted finite sum and pointwise `iSup` in `EReal`. -/
lemma sum_coe_mul_iSup_le_of_forall {ι α : Type*} [Fintype ι] [Nonempty α]
    {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (f : ι → α → EReal) (hf_bot : ∀ i a, f i a ≠ ⊥)
    {C : EReal} (hC : ∀ x : ι → α, (∑ i, (w₀ i : EReal) * f i (x i)) ≤ C) :
    ∑ i, (w₀ i : EReal) * (⨆ a, f i a) ≤ C := by
  classical
  have hind : ∀ s : Finset ι, ∀ y : ι → α, (∑ i ∈ s, (w₀ i : EReal) * (⨆ a, f i a)) +
      (∑ i ∈ Finset.univ \ s, (w₀ i : EReal) * f i (y i)) ≤ C := by
    intro s
    induction s using Finset.induction with
    | empty => intro y; simpa using hC y
    | @insert j s hj ih =>
        intro y
        set B : EReal := (∑ i ∈ s, (w₀ i : EReal) * (⨆ b, f i b)) +
          ∑ i ∈ Finset.univ \ insert j s, (w₀ i : EReal) * f i (y i)
        have hstep : ∀ a : α, (w₀ j : EReal) * f j a + B ≤ C := fun a ↦ by
          have hih := ih (Function.update y j a)
          have hmem : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          have hs_eq : (Finset.univ \ s).erase j = Finset.univ \ insert j s := by
            ext i; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
              Finset.mem_insert, true_and, not_or]
          have hsum_er :
              ∑ i ∈ Finset.univ \ insert j s, (w₀ i : EReal) * f i (Function.update y j a i) =
                ∑ i ∈ Finset.univ \ insert j s, (w₀ i : EReal) * f i (y i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne fun (h : i = j) ↦
                (Finset.mem_sdiff.mp hi).2 (h ▸ Finset.mem_insert_self j s)]
          rw [← Finset.add_sum_erase _ _ hmem, Function.update_self, hs_eq, hsum_er] at hih
          calc (w₀ j : EReal) * f j a + B
              = (∑ i ∈ s, (w₀ i : EReal) * (⨆ b, f i b)) + ((w₀ j : EReal) * f j a +
                  ∑ i ∈ Finset.univ \ insert j s, (w₀ i : EReal) * f i (y i)) := by
                dsimp [B]; ac_rfl
            _ ≤ C := hih
        have hsup_bot : ∀ i, ⨆ b, f i b ≠ ⊥ := fun i ↦ by
          obtain ⟨a₀⟩ := ‹Nonempty α›
          exact ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (hf_bot i a₀)) (le_iSup _ a₀))
        have hB_bot : B ≠ ⊥ := EReal.add_ne_bot_iff.mpr
          ⟨sum_ereal_ne_bot s _ fun i _ ↦ coe_mul_ne_bot_of_nonneg (hw₀ i) (hsup_bot i),
           sum_ereal_ne_bot _ _ fun i _ ↦ coe_mul_ne_bot_of_nonneg (hw₀ i) (hf_bot i (y i))⟩
        have hsup_le : (w₀ j : EReal) * (⨆ a, f j a) + B ≤ C := by
          rcases eq_or_ne B ⊤ with hBtop | hBtop
          · obtain ⟨a₀⟩ := ‹Nonempty α›
            have h1 := hstep a₀
            rw [hBtop, EReal.add_top_of_ne_bot
              (coe_mul_ne_bot_of_nonneg (hw₀ j) (hf_bot j a₀))] at h1
            rw [top_le_iff.mp h1]; exact le_top
          · obtain ⟨b, hb⟩ : ∃ b : ℝ, B = (b : EReal) :=
              ⟨B.toReal, (EReal.coe_toReal hBtop hB_bot).symm⟩
            have hmul : (w₀ j : EReal) * (⨆ a, f j a) = ⨆ a, (w₀ j : EReal) * f j a := by
              rcases eq_or_lt_of_le (hw₀ j) with h0 | hpos
              · obtain ⟨a₀⟩ := ‹Nonempty α›; simp [← h0]
              · exact (erealMulOrderIso hpos).map_iSup (f j)
            have hadd : (⨆ a, (w₀ j : EReal) * f j a) + (b : EReal) =
                ⨆ a, ((w₀ j : EReal) * f j a + (b : EReal)) := by
              have h := (erealAddOrderIso b).map_iSup (fun a ↦ (w₀ j : EReal) * f j a)
              simp only [erealAddOrderIso_apply] at h
              rw [add_comm _ (b : EReal), h]
              exact iSup_congr fun a ↦ add_comm _ _
            rw [hb, hmul, hadd]
            exact iSup_le fun a ↦ by simpa [hb] using hstep a
        rw [Finset.sum_insert hj]
        calc (w₀ j : EReal) * (⨆ a, f j a) + ∑ i ∈ s, (w₀ i : EReal) * (⨆ b, f i b) +
              ∑ i ∈ Finset.univ \ insert j s, (w₀ i : EReal) * f i (y i)
            = (w₀ j : EReal) * (⨆ a, f j a) + B := by dsimp [B]; ac_rfl
          _ ≤ C := hsup_le
  obtain ⟨a₀⟩ := ‹Nonempty α›
  simpa using hind Finset.univ (fun _ ↦ a₀)

end ERealHelpers

/-! ### Section 2.1: $\phi$-Divergence and Weight Uncertainty Set -/

section PhiDivergence

/-- A $\phi$-divergence generator (`2.tex:39-41`): `φ 1 = 0`, `φ t = ⊤` for `t < 0`,
`φ t ≠ ⊥` everywhere, and `φ` has a convex real epigraph. -/
def IsDivGenerator (φ : ℝ → EReal) : Prop :=
  φ 1 = 0 ∧ (∀ t < 0, φ t = ⊤) ∧ (∀ t, φ t ≠ ⊥) ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}

/-- Unfolding formula for `IsDivGenerator`. -/
lemma isDivGenerator_def (φ : ℝ → EReal) :
    IsDivGenerator φ = (φ 1 = 0 ∧ (∀ t < 0, φ t = ⊤) ∧ (∀ t, φ t ≠ ⊥) ∧
      Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) := by rfl

/-- Characterization of `IsDivGenerator`. -/
@[simp, grind =]
lemma isDivGenerator_iff {φ : ℝ → EReal} :
    IsDivGenerator φ ↔ φ 1 = 0 ∧ (∀ t < 0, φ t = ⊤) ∧ (∀ t, φ t ≠ ⊥) ∧
      Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := by exact Iff.rfl

/-- A $\phi$-divergence generator vanishes at `1`. -/
lemma IsDivGenerator.map_one {φ : ℝ → EReal} (hφ : IsDivGenerator φ) : φ 1 = 0 := hφ.1

/-- A $\phi$-divergence generator equals `⊤` on negative inputs. -/
lemma IsDivGenerator.eq_top_of_neg {φ : ℝ → EReal} (hφ : IsDivGenerator φ) {t : ℝ} (ht : t < 0) :
    φ t = ⊤ := hφ.2.1 t ht

/-- A $\phi$-divergence generator never takes the value `⊥`. -/
lemma IsDivGenerator.ne_bot {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (t : ℝ) : φ t ≠ ⊥ := hφ.2.2.1 t

/-- The real epigraph of a $\phi$-divergence generator is convex. -/
lemma IsDivGenerator.convex_epigraph {φ : ℝ → EReal} (hφ : IsDivGenerator φ) :
    Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := hφ.2.2.2

/-- When `IsDivGenerator φ` and `∀ t ≥ 0, φ t ≠ ⊤`, `t ↦ (φ t).toReal` is convex on
`Set.Ici 0`. -/
theorem IsDivGenerator.convexOn_toReal {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    (hφ_top : ∀ t ≥ 0, φ t ≠ ⊤) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ (φ t).toReal) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hep := hφ.convex_epigraph
    (show (x, (φ x).toReal) ∈ _ from (EReal.coe_toReal (hφ_top x hx) (hφ.ne_bot x)).symm.le)
    (show (y, (φ y).toReal) ∈ _ from (EReal.coe_toReal (hφ_top y hy) (hφ.ne_bot y)).symm.le)
    ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hep
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  rw [(EReal.coe_toReal (hφ_top _ hxy) (hφ.ne_bot _)).symm, EReal.coe_le_coe_iff] at hep
  simpa [smul_eq_mul] using hep

private lemma IsDivGenerator.phi_two_le_div {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {t : ℝ} (ht : 2 ≤ t) (hntop : φ t ≠ ⊤) :
    φ 2 ≤ (((φ t).toReal / (t - 1) : ℝ) : EReal) := by
  set r : ℝ := (φ t).toReal
  have ht1 : 0 < t - 1 := by linarith
  have hep := hφ.convex_epigraph (x := (1, 0)) (y := (t, r))
    (show (1, (0 : ℝ)) ∈ _ from hφ.map_one.le)
    (show (t, r) ∈ _ from (EReal.coe_toReal hntop (hφ.ne_bot t)).symm.le)
    (a := (t - 2) / (t - 1)) (b := 1 / (t - 1))
    (div_nonneg (by linarith) ht1.le) (div_nonneg zero_le_one ht1.le)
    (by field_simp [ht1.ne']; ring)
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hep
  rw [show (t - 2) / (t - 1) * 1 + 1 / (t - 1) * t = 2 by field_simp [ht1.ne']; ring,
    show (t - 2) / (t - 1) * 0 + 1 / (t - 1) * r = r / (t - 1) by ring] at hep
  exact hep

private lemma half_ereal_eq_coe : (1 / 2 : EReal) = ((1 / 2 : ℝ) : EReal) := by
  rw [EReal.coe_div]; norm_cast

/-- Nonnegativity of `liminf_{t → ∞} φ(t)/t` whenever `φ t ≥ 0` for `t ≥ 0`. -/
theorem liminf_phi_div_nonneg {φ : ℝ → EReal} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) :
    0 ≤ Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact EReal.div_nonneg (hφ_nn t (by linarith)) (EReal.coe_nonneg.mpr (by linarith))

/-- Recession bound `(1 / 2 : EReal) * φ 2 ≤ liminf_{t → ∞} φ(t)/t` for nonnegative
divergence generators. -/
theorem half_mul_phi_two_le_liminf_phi_div {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) :
    (1 / 2 : EReal) * φ 2 ≤ Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  rcases eq_or_ne (φ t) ⊤ with htop | hntop
  · rw [htop, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top t)]
    exact le_top
  · set r : ℝ := (φ t).toReal
    have hr : φ t = (r : EReal) := (EReal.coe_toReal hntop (hφ.ne_bot t)).symm
    have hr_nn : 0 ≤ r := by have h := hφ_nn t (by linarith); rwa [hr, EReal.coe_nonneg] at h
    rw [EReal.le_div_iff_mul_le (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top t), half_ereal_eq_coe]
    have hmul := mul_le_mul_of_nonneg_left (hφ.phi_two_le_div ht hntop)
      (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    refine (mul_le_mul_of_nonneg_right hmul (EReal.coe_nonneg.mpr ht_pos.le)).trans ?_
    rw [← EReal.coe_mul, ← EReal.coe_mul, hr, EReal.coe_le_coe_iff]
    have hfrac : t / (2 * (t - 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc (1 / 2) * (r / (t - 1)) * t = r * (t / (2 * (t - 1))) := by field_simp
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hfrac hr_nn
      _ = r := mul_one r

/-- Strict positivity of `liminf_{t → ∞} φ(t)/t` for nonnegative divergence generators
vanishing only at `1`. -/
theorem liminf_phi_div_pos {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) :
    0 < Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop := by
  have h2ne0 : φ 2 ≠ 0 := fun h2 ↦ absurd (hφ_eq 2 (by norm_num) h2) (by norm_num)
  have hpos : (0 : EReal) < (1 / 2 : EReal) * φ 2 := by
    rw [half_ereal_eq_coe]
    exact EReal.mul_pos (EReal.coe_pos.mpr (by norm_num))
      (lt_of_le_of_ne (hφ_nn 2 (by norm_num)) h2ne0.symm)
  exact lt_of_lt_of_le hpos (half_mul_phi_two_le_liminf_phi_div hφ hφ_nn)

private lemma liminf_phi_div_ne_bot {φ : ℝ → EReal} (hφ : IsDivGenerator φ) :
    Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop ≠ ⊥ := by
  set m : ℝ := if φ 2 = ⊤ then 0 else min 0 (φ 2).toReal
  have hm_le0 : m ≤ 0 := by dsimp [m]; split_ifs <;> simp
  have hge : (m : EReal) ≤ Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have ht1 : 0 < t - 1 := by linarith
    rcases eq_or_ne (φ t) ⊤ with htop | hntop
    · rw [htop, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top t)]
      exact le_top
    · have h2ntop : φ 2 ≠ ⊤ := fun h2 ↦ by
        have h := hφ.phi_two_le_div ht hntop
        rw [h2] at h; exact not_lt_of_ge h (EReal.coe_lt_top _)
      have hm_ler : m ≤ (φ 2).toReal := by dsimp [m]; simp [h2ntop]
      have hep := hφ.phi_two_le_div ht hntop
      rw [(EReal.coe_toReal h2ntop (hφ.ne_bot 2)).symm, EReal.coe_le_coe_iff,
        le_div_iff₀ ht1] at hep
      rw [EReal.le_div_iff_mul_le (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top t),
        ← EReal.coe_mul, (EReal.coe_toReal hntop (hφ.ne_bot t)).symm, EReal.coe_le_coe_iff]
      calc m * t ≤ m * (t - 1) := by nlinarith
        _ ≤ (φ 2).toReal * (t - 1) := mul_le_mul_of_nonneg_right hm_ler ht1.le
        _ ≤ (φ t).toReal := hep
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) hge)

/-- Perspective function `w₀ * φ(w / w₀)` for $\phi$-divergence (`2.tex:41`), with
`0`-reference extensions `0 * φ(0/0) = 0` and
`0 * φ(w/0) = w * liminf_{t → ∞} φ(t)/t` for `w > 0`. -/
def phiPerspective (φ : ℝ → EReal) (w w₀ : ℝ) : EReal :=
  if 0 < w₀ then (w₀ : EReal) * φ (w / w₀)
  else if w = 0 then 0
  else if 0 < w then (w : EReal) * Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop
  else ⊤

/-- Unfolding formula for `phiPerspective`. -/
lemma phiPerspective_def (φ : ℝ → EReal) :
    phiPerspective φ = fun (w w₀ : ℝ) ↦
      if 0 < w₀ then (w₀ : EReal) * φ (w / w₀)
      else if w = 0 then 0
      else if 0 < w then
        (w : EReal) * Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop
      else ⊤ := by rfl

/-- Pointwise evaluation of `phiPerspective`. -/
@[simp, grind =]
lemma phiPerspective_apply (φ : ℝ → EReal) (w w₀ : ℝ) :
    phiPerspective φ w w₀ =
      if 0 < w₀ then (w₀ : EReal) * φ (w / w₀)
      else if w = 0 then 0
      else if 0 < w then
        (w : EReal) * Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop
      else ⊤ := by rfl

/-- Evaluation of `phiPerspective` when `0 < w₀`. -/
lemma phiPerspective_of_pos (φ : ℝ → EReal) (w : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    phiPerspective φ w w₀ = (w₀ : EReal) * φ (w / w₀) := by simp [phiPerspective_apply, hw₀]

/-- Evaluation of `phiPerspective` at `w = 0, w₀ = 0`. -/
lemma phiPerspective_zero_zero (φ : ℝ → EReal) : phiPerspective φ 0 0 = 0 := by
  simp [phiPerspective_apply]

/-- When `0 < w` and `φ(t) / t` tends to `L` at `+∞`, `phiPerspective φ w 0 = w * L`. -/
theorem phiPerspective_zero_right_eq_of_tendsto {φ : ℝ → EReal} {w : ℝ} (hw : 0 < w)
    {L : EReal} (htend : Filter.Tendsto (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop (nhds L)) :
    phiPerspective φ w 0 = (w : EReal) * L := by
  simp only [phiPerspective_apply, lt_self_iff_false, ↓reduceIte, hw.ne', hw]
  rw [htend.liminf_eq]

/-- `phiPerspective φ w w₀ ≠ ⊥` whenever `IsDivGenerator φ` and `0 ≤ w₀`. -/
lemma phiPerspective_ne_bot {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (w : ℝ) {w₀ : ℝ}
    (hw₀ : 0 ≤ w₀) : phiPerspective φ w w₀ ≠ ⊥ := by
  rw [phiPerspective_apply]
  rcases eq_or_lt_of_le hw₀ with rfl | hpos
  · simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs with hw0 hwpos
    · exact EReal.zero_ne_bot
    · exact coe_mul_ne_bot_of_nonneg hwpos.le (liminf_phi_div_ne_bot hφ)
    · exact (bot_lt_top (α := EReal)).ne'
  · simp only [hpos, ↓reduceIte]
    exact coe_mul_ne_bot_of_nonneg hpos.le (hφ.ne_bot (w / w₀))

/-- Nonnegativity of `phiPerspective φ w w₀` on nonnegative inputs when `∀ t ≥ 0, 0 ≤ φ t`. -/
lemma phiPerspective_nonneg {φ : ℝ → EReal} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    {w w₀ : ℝ} (hw : 0 ≤ w) (hw₀ : 0 ≤ w₀) : 0 ≤ phiPerspective φ w w₀ := by
  rw [phiPerspective_apply]
  rcases eq_or_lt_of_le hw₀ with rfl | hpos
  · simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs with hw0 hwpos
    · exact le_rfl
    · exact mul_nonneg (EReal.coe_nonneg.mpr hwpos.le) (liminf_phi_div_nonneg hφ_nn)
    · exact le_top
  · simp only [hpos, ↓reduceIte]
    exact mul_nonneg (EReal.coe_nonneg.mpr hw₀) (hφ_nn _ (div_nonneg hw hw₀))

/-- $\phi$-divergence vector `I_φ(w, w₀) = ∑ i, phiPerspective φ (w i) (w₀ i)`
(`\eqref{phi-divergence}`). -/
def phiDivergenceVec {n : ℕ} (φ : ℝ → EReal) (w w₀ : Fin n → ℝ) : EReal :=
  ∑ i, phiPerspective φ (w i) (w₀ i)

/-- Unfolding formula for `phiDivergenceVec`. -/
lemma phiDivergenceVec_def {n : ℕ} (φ : ℝ → EReal) :
    phiDivergenceVec (n := n) φ = fun w w₀ ↦ ∑ i, phiPerspective φ (w i) (w₀ i) := by rfl

/-- Evaluation formula for `phiDivergenceVec`. -/
@[simp, grind =]
lemma phiDivergenceVec_apply {n : ℕ} (φ : ℝ → EReal) (w w₀ : Fin n → ℝ) :
    phiDivergenceVec φ w w₀ = ∑ i, phiPerspective φ (w i) (w₀ i) := by rfl

/-- Self-divergence `I_φ(w₀, w₀) = 0` when `φ 1 = 0` and `∀ i, 0 ≤ w₀ i`. -/
theorem phiDivergenceVec_self {n : ℕ} {φ : ℝ → EReal} (hφ1 : φ 1 = 0) {w₀ : Fin n → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) : phiDivergenceVec φ w₀ w₀ = 0 := by
  rw [phiDivergenceVec_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hw₀ i) with h0 | hpos
  · simp [← h0]
  · rw [phiPerspective_of_pos _ _ hpos, div_self hpos.ne', hφ1, mul_zero]

/-- Weight uncertainty set `W_φ^τ = {w | IsProbDist w ∧ I_φ(w, w₀) ≤ τ}`
(`\eqref{W_phi^tau}`). -/
def weightUncertaintySet {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) : Set (Fin n → ℝ) :=
  {w | IsProbDist w ∧ phiDivergenceVec φ w w₀ ≤ (τ : EReal)}

/-- Unfolding formula for `weightUncertaintySet`. -/
lemma weightUncertaintySet_def {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) :
    weightUncertaintySet φ w₀ τ = {w | IsProbDist w ∧ phiDivergenceVec φ w w₀ ≤ (τ : EReal)} := by
  rfl

/-- Membership characterization for `weightUncertaintySet`. -/
@[simp, grind =]
lemma mem_weightUncertaintySet_iff {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ)
    (w : Fin n → ℝ) :
    w ∈ weightUncertaintySet φ w₀ τ ↔ IsProbDist w ∧ phiDivergenceVec φ w w₀ ≤ (τ : EReal) := by
  exact Iff.rfl

/-- The nominal weights `w₀` belong to `weightUncertaintySet φ w₀ τ` for `0 ≤ τ`. -/
theorem mem_weightUncertaintySet_self {n : ℕ} {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    w₀ ∈ weightUncertaintySet φ w₀ τ := by
  rw [mem_weightUncertaintySet_iff]
  exact ⟨hw₀, by rw [phiDivergenceVec_self hφ1 hw₀.nonneg]; exact EReal.coe_nonneg.mpr hτ⟩

/-- Convexity of `weightUncertaintySet φ w₀ τ` when `IsDivGenerator φ` and `∀ i, 0 < w₀ i`. -/
theorem convex_weightUncertaintySet {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) (τ : ℝ) :
    Convex ℝ (weightUncertaintySet φ w₀ τ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_weightUncertaintySet_iff] at hw₁ hw₂ ⊢
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1.nonneg i)) (mul_nonneg hb (hw₂.1.nonneg i)),
    ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.1.sum_eq_one, hw₂.1.sum_eq_one, mul_one, hab]
  · choose r₁ hr₁ using fun i ↦
      eq_coe_of_sum_le_coe (fun j ↦ phiPerspective_ne_bot hφ (w₁ j) (hw₀_pos j).le) hw₁.2 i
    choose r₂ hr₂ using fun i ↦
      eq_coe_of_sum_le_coe (fun j ↦ phiPerspective_ne_bot hφ (w₂ j) (hw₀_pos j).le) hw₂.2 i
    have hsum_le : ∀ {w r : Fin n → ℝ}, (∀ i, phiPerspective φ (w i) (w₀ i) = (r i : EReal)) →
        phiDivergenceVec φ w w₀ ≤ (τ : EReal) → ∑ i, r i ≤ τ := fun hr hle ↦ by
      simp only [phiDivergenceVec_apply, hr, ← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff] at hle
      exact hle
    have hterm : ∀ i, phiPerspective φ ((a • w₁ + b • w₂) i) (w₀ i) ≤
        ((a * r₁ i + b * r₂ i : ℝ) : EReal) := fun i ↦ by
      have hp1 : φ (w₁ i / w₀ i) ≤ ((r₁ i / w₀ i : ℝ) : EReal) :=
        le_div_of_coe_mul_eq (hw₀_pos i)
          (by rw [← phiPerspective_of_pos _ _ (hw₀_pos i)]; exact hr₁ i)
      have hp2 : φ (w₂ i / w₀ i) ≤ ((r₂ i / w₀ i : ℝ) : EReal) :=
        le_div_of_coe_mul_eq (hw₀_pos i)
          (by rw [← phiPerspective_of_pos _ _ (hw₀_pos i)]; exact hr₂ i)
      have hep := hφ.convex_epigraph (x := (w₁ i / w₀ i, r₁ i / w₀ i))
        (y := (w₂ i / w₀ i, r₂ i / w₀ i)) hp1 hp2 ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hep
      rw [show a * (w₁ i / w₀ i) + b * (w₂ i / w₀ i) = (a • w₁ + b • w₂) i / w₀ i by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        show a * (r₁ i / w₀ i) + b * (r₂ i / w₀ i) = (a * r₁ i + b * r₂ i) / w₀ i by ring] at hep
      rw [phiPerspective_of_pos _ _ (hw₀_pos i)]
      have hmul := mul_le_mul_of_nonneg_left hep (EReal.coe_nonneg.mpr (hw₀_pos i).le)
      rwa [← EReal.coe_mul, mul_div_cancel₀ _ (hw₀_pos i).ne'] at hmul
    rw [phiDivergenceVec_apply]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff]
    calc ∑ i, (a * r₁ i + b * r₂ i) = a * ∑ i, r₁ i + b * ∑ i, r₂ i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * τ + b * τ := add_le_add (mul_le_mul_of_nonneg_left (hsum_le hr₁ hw₁.2) ha)
          (mul_le_mul_of_nonneg_left (hsum_le hr₂ hw₂.2) hb)
      _ = τ := by rw [← add_mul, hab, one_mul]

/-- The set `{w : Fin n → ℝ | IsProbDist w}` of probability distributions is compact. -/
theorem isCompact_probDistSet {n : ℕ} : IsCompact {w : Fin n → ℝ | IsProbDist w} := by
  have heq : {w : Fin n → ℝ | IsProbDist w} =
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
        (fun w : Fin n → ℝ ↦ ∑ i, w i) ⁻¹' {1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left, Set.mem_preimage, Set.mem_singleton_iff, isProbDist_iff]
    exact ⟨fun hw ↦ ⟨fun i ↦ ⟨hw.1 i, hw.2 ▸
      Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩, hw.2⟩,
      fun ⟨hIcc, hsum⟩ ↦ ⟨fun i ↦ (hIcc i).1, hsum⟩⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_singleton.preimage (by fun_prop))

/-- Compactness of `weightUncertaintySet φ w₀ τ` when `φ` is finite and lower semicontinuous
on `[0, ∞)` and `∀ i, 0 < w₀ i`. -/
theorem isCompact_weightUncertaintySet {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    (hφ_top : ∀ t ≥ 0, φ t ≠ ⊤)
    (hφ_lsc : LowerSemicontinuousOn (fun t ↦ (φ t).toReal) (Set.Ici 0))
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) (τ : ℝ) :
    IsCompact (weightUncertaintySet φ w₀ τ) := by
  let S : Set (Fin n → ℝ) := {w | IsProbDist w}
  let f : (Fin n → ℝ) → ℝ := fun w ↦ ∑ i, w₀ i * (φ (w i / w₀ i)).toReal
  have hf_lsc : LowerSemicontinuousOn f S := by
    refine lowerSemicontinuousOn_sum fun i _ ↦ ?_
    have hcomp := hφ_lsc.comp (by fun_prop : ContinuousOn (fun w : Fin n → ℝ ↦ w i / w₀ i) S)
      fun w hw ↦ div_nonneg (hw.nonneg i) (hw₀_pos i).le
    exact (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hcomp
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h (hw₀_pos i).le
  have heq : weightUncertaintySet φ w₀ τ = S ∩ f ⁻¹' Set.Iic τ := by
    ext w
    rw [mem_weightUncertaintySet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    refine and_congr_right fun hw ↦ ?_
    have hdiv : phiDivergenceVec φ w w₀ = (f w : EReal) := by
      rw [phiDivergenceVec_apply, coe_sum_eq_sum_coe]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoe : φ (w i / w₀ i) = ((φ (w i / w₀ i)).toReal : EReal) :=
        (EReal.coe_toReal (hφ_top _ (div_nonneg (hw.nonneg i) (hw₀_pos i).le))
          (hφ.ne_bot _)).symm
      conv_lhs => rw [phiPerspective_of_pos _ _ (hw₀_pos i), hcoe, ← EReal.coe_mul]
    rw [hdiv, EReal.coe_le_coe_iff]
  rw [heq]
  exact hf_lsc.isCompact_inter_preimage_Iic isCompact_probDistSet τ

/-- Compactness of `weightUncertaintySet φ w₀ τ` when `t ↦ (φ t).toReal` is continuous on
`Set.Ici 0`. -/
theorem isCompact_weightUncertaintySet_of_continuousOn {n : ℕ} {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) (hφ_top : ∀ t ≥ 0, φ t ≠ ⊤)
    (hφ_cont : ContinuousOn (fun t ↦ (φ t).toReal) (Set.Ici 0))
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) (τ : ℝ) :
    IsCompact (weightUncertaintySet φ w₀ τ) :=
  isCompact_weightUncertaintySet hφ hφ_top hφ_cont.lowerSemicontinuousOn hw₀_pos τ

/-- At `τ = 0`, `weightUncertaintySet φ w₀ 0` collapses to `{w₀}` under strict positivity of
`φ` away from `1` (`2.tex:73`). -/
theorem weightUncertaintySet_zero_eq_singleton {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) : weightUncertaintySet φ w₀ 0 = {w₀} := by
  ext w
  rw [mem_weightUncertaintySet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hle⟩
    rw [phiDivergenceVec_apply, EReal.coe_zero] at hle
    have hnn : ∀ i, 0 ≤ phiPerspective φ (w i) (w₀ i) := fun i ↦
      phiPerspective_nonneg hφ_nn (hw.nonneg i) (hw₀.nonneg i)
    have hle_w₀ : ∀ i, w i ≤ w₀ i := fun i ↦ by
      have hi : phiPerspective φ (w i) (w₀ i) = 0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hle) (hnn i)
      rcases eq_or_lt_of_le (hw₀.nonneg i) with h0 | hpos
      · rw [← h0] at hi ⊢
        rcases eq_or_lt_of_le (hw.nonneg i) with hw0 | hwpos
        · exact hw0.ge
        · have hmul_pos : 0 < phiPerspective φ (w i) 0 := by
            simp only [phiPerspective_apply, lt_self_iff_false, ↓reduceIte, hwpos.ne', hwpos]
            exact EReal.mul_pos (EReal.coe_pos.mpr hwpos) (liminf_phi_div_pos hφ hφ_nn hφ_eq)
          exact absurd hi hmul_pos.ne'
      · rw [phiPerspective_of_pos _ _ hpos] at hi
        have hφ0 : φ (w i / w₀ i) = 0 := by
          rcases eq_or_ne (φ (w i / w₀ i)) 0 with h | hne
          · exact h
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd (hφ_nn _ (div_nonneg (hw.nonneg i) hpos.le)) (not_le_of_gt hlt)
            · exact absurd hi (EReal.mul_pos (EReal.coe_pos.mpr hpos) hgt).ne'
        exact ((div_eq_one_iff_eq hpos.ne').mp
          (hφ_eq _ (div_nonneg (hw.nonneg i) hpos.le) hφ0)).le
    ext i
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle_w₀ j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_w₀ i) hne⟩
    linarith [hw.sum_eq_one, hw₀.sum_eq_one]
  · rintro rfl
    exact ⟨hw₀, by rw [phiDivergenceVec_self hφ.map_one hw₀.nonneg, EReal.coe_zero]⟩

end PhiDivergence

/-! ### Section 2.2: Perspective Closure of $\phi^*$ and Weak Duality -/

section DualPerspectiveAndWeakDuality

/-- Perspective closure `(lam * φ*)(s / lam)` of the 1D Fenchel conjugate over
`{t ≥ 0 | φ t ≠ ⊤}`. -/
def conjugatePerspective (φ : ℝ → EReal) (lam s : ℝ) : EReal :=
  ⨆ t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤}, ((t.1 * s : ℝ) : EReal) - (lam : EReal) * φ t.1

/-- Unfolding formula for `conjugatePerspective`. -/
lemma conjugatePerspective_def (φ : ℝ → EReal) :
    conjugatePerspective φ = fun (lam s : ℝ) ↦
      ⨆ t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤}, ((t.1 * s : ℝ) : EReal) - (lam : EReal) * φ t.1 := by
  rfl

/-- Evaluation formula for `conjugatePerspective`. -/
@[simp, grind =]
lemma conjugatePerspective_apply (φ : ℝ → EReal) (lam s : ℝ) :
    conjugatePerspective φ lam s =
      ⨆ t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤}, ((t.1 * s : ℝ) : EReal) - (lam : EReal) * φ t.1 := by
  rfl

/-- For `0 < lam` and `∀ t < 0, φ t = ⊤`, `conjugatePerspective` agrees with
`(lam : EReal) * TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ (s / lam)`. -/
theorem conjugatePerspective_of_pos {φ : ℝ → EReal} (hneg : ∀ t < 0, φ t = ⊤)
    {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    conjugatePerspective φ lam s =
      (lam : EReal) * TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ (s / lam) := by
  rw [conjugatePerspective_apply, TauCeti.fenchelConjugate_apply]
  simp_rw [← erealMulOrderIso_apply hlam]
  rw [(erealMulOrderIso hlam).map_iSup]
  simp_rw [erealMulOrderIso_apply]
  have hterm : ∀ u : ℝ, φ u ≠ ⊤ →
      ((u * s : ℝ) : EReal) - (lam : EReal) * φ u =
        (lam : EReal) * (((LinearMap.mul ℝ ℝ u (s / lam) : ℝ) : EReal) - φ u) := fun u hutop ↦ by
    simp only [LinearMap.mul_apply']
    rcases eq_or_ne (φ u) ⊥ with hbot | hnbot
    · rw [hbot, EReal.coe_mul_bot_of_pos hlam]
      simp only [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.coe_mul_top_of_pos hlam]
    · rw [(EReal.coe_toReal hutop hnbot).symm, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub,
        ← EReal.coe_mul]
      congr 1; field_simp [hlam.ne']
  refine le_antisymm (iSup_le fun t ↦ le_iSup_of_le t.1 (hterm t.1 t.2.2).le) (iSup_le fun u ↦ ?_)
  rcases lt_or_ge u 0 with hu | hu
  · rw [hneg u hu, EReal.sub_top, EReal.coe_mul_bot_of_pos hlam]; exact bot_le
  · rcases eq_or_ne (φ u) ⊤ with hutop | hutop
    · rw [hutop, EReal.sub_top, EReal.coe_mul_bot_of_pos hlam]; exact bot_le
    · exact le_iSup_of_le ⟨u, hu, hutop⟩ (hterm u hutop).ge

/-- At `lam = 0`, `conjugatePerspective φ 0 s = ⨆ t : {t ≥ 0 ∧ φ t ≠ ⊤}, (t * s : EReal)`. -/
theorem conjugatePerspective_zero (φ : ℝ → EReal) (s : ℝ) :
    conjugatePerspective φ 0 s =
      ⨆ t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤}, ((t.1 * s : ℝ) : EReal) := by
  simp [conjugatePerspective_apply]

/-- `conjugatePerspective φ lam` is monotone nondecreasing in `s`. -/
theorem monotone_conjugatePerspective (φ : ℝ → EReal) (lam : ℝ) :
    Monotone (conjugatePerspective φ lam) := fun _ _ hs ↦ by
  rw [conjugatePerspective_apply, conjugatePerspective_apply]
  exact iSup_mono fun t ↦
    EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hs t.2.1)) le_rfl

/-- `conjugatePerspective φ lam s ≠ ⊥` whenever `φ 1` is finite. -/
lemma conjugatePerspective_ne_bot {φ : ℝ → EReal} (h1_top : φ 1 ≠ ⊤) (h1_bot : φ 1 ≠ ⊥)
    (lam s : ℝ) : conjugatePerspective φ lam s ≠ ⊥ := by
  have hle : ((1 * s : ℝ) : EReal) - (lam : EReal) * φ 1 ≤ conjugatePerspective φ lam s :=
    le_iSup (fun t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} ↦ ((t.1 * s : ℝ) : EReal) - (lam : EReal) * φ t.1)
      ⟨1, zero_le_one, h1_top⟩
  rw [(EReal.coe_toReal h1_top h1_bot).symm, ← EReal.coe_mul, ← EReal.coe_sub] at hle
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)

/-- Joint convexity of the real epigraph of `(lam, s) ↦ conjugatePerspective φ lam s` whenever
`∀ t, φ t ≠ ⊥`. -/
theorem convex_epigraph_conjugatePerspective {φ : ℝ → EReal} (hbot : ∀ t, φ t ≠ ⊥) :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | conjugatePerspective φ p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨lam₁, s₁⟩, z₁⟩ h₁ ⟨⟨lam₂, s₂⟩, z₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at h₁ h₂ ⊢
  rw [conjugatePerspective_apply]
  refine iSup_le fun t ↦ ?_
  have hcoe : φ t.1 = ((φ t.1).toReal : EReal) := (EReal.coe_toReal t.2.2 (hbot t.1)).symm
  have hbound : ∀ {lam s z : ℝ},
      conjugatePerspective φ lam s ≤ (z : EReal) → t.1 * s - lam * (φ t.1).toReal ≤ z :=
    fun {lam s z} h ↦ by
      have hle := (le_iSup (fun u : {u : ℝ // 0 ≤ u ∧ φ u ≠ ⊤} ↦
        ((u.1 * s : ℝ) : EReal) - (lam : EReal) * φ u.1) t).trans h
      rwa [hcoe, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  rw [hcoe, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  calc t.1 * (a * s₁ + b * s₂) - (a * lam₁ + b * lam₂) * (φ t.1).toReal
      = a * (t.1 * s₁ - lam₁ * (φ t.1).toReal) + b * (t.1 * s₂ - lam₂ * (φ t.1).toReal) := by ring
    _ ≤ a * z₁ + b * z₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hbound h₁) ha)
          (mul_le_mul_of_nonneg_left (hbound h₂) hb)

/-- Section 2.2 Lagrangian `L(x; w, λ, η)` (`2.tex:86`):
`τ * lam + eta + ∑ i, (w i * (c i - eta) - lam * phiPerspective φ (w i) (w₀ i))`. -/
def droLagrangian {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c w : Fin n → ℝ)
    (lam eta : ℝ) : EReal :=
  ((τ * lam + eta : ℝ) : EReal) +
    ∑ i, (((w i * (c i - eta) : ℝ) : EReal) - (lam : EReal) * phiPerspective φ (w i) (w₀ i))

/-- Unfolding formula for `droLagrangian`. -/
lemma droLagrangian_def {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c : Fin n → ℝ) :
    droLagrangian φ w₀ τ c = fun w lam eta ↦ ((τ * lam + eta : ℝ) : EReal) +
      ∑ i, (((w i * (c i - eta) : ℝ) : EReal) -
        (lam : EReal) * phiPerspective φ (w i) (w₀ i)) := by rfl

/-- Evaluation formula for `droLagrangian`. -/
@[simp, grind =]
lemma droLagrangian_apply {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c w : Fin n → ℝ)
    (lam eta : ℝ) : droLagrangian φ w₀ τ c w lam eta = ((τ * lam + eta : ℝ) : EReal) +
      ∑ i, (((w i * (c i - eta) : ℝ) : EReal) -
        (lam : EReal) * phiPerspective φ (w i) (w₀ i)) := by rfl

/-- Single-stage dual objective
`τ * lam + eta + ∑ i, w₀ i * conjugatePerspective φ lam (c i - eta)`. -/
def droDualObj {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c : Fin n → ℝ)
    (lam eta : ℝ) : EReal :=
  ((τ * lam + eta : ℝ) : EReal) + ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta)

/-- Unfolding formula for `droDualObj`. -/
lemma droDualObj_def {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c : Fin n → ℝ) :
    droDualObj φ w₀ τ c = fun lam eta ↦ ((τ * lam + eta : ℝ) : EReal) +
      ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta) := by rfl

/-- Evaluation formula for `droDualObj`. -/
@[simp, grind =]
lemma droDualObj_apply {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) (c : Fin n → ℝ)
    (lam eta : ℝ) : droDualObj φ w₀ τ c lam eta = ((τ * lam + eta : ℝ) : EReal) +
      ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta) := by rfl

private lemma droDualObj_le_iSup_droLagrangian {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) (τ : ℝ) (c : Fin n → ℝ) (lam eta : ℝ) :
    droDualObj φ w₀ τ c lam eta ≤
      ⨆ w : {w : Fin n → ℝ // ∀ i, 0 ≤ w i}, droLagrangian φ w₀ τ c w.1 lam eta := by
  let α := {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤}
  let _ : Nonempty α := ⟨⟨1, zero_le_one, by rw [hφ.map_one]; exact EReal.zero_ne_top⟩⟩
  set Lsup : EReal :=
    ⨆ w : {w : Fin n → ℝ // ∀ i, 0 ≤ w i}, droLagrangian φ w₀ τ c w.1 lam eta
  have hsup : ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta) ≤
      (erealAddOrderIso (τ * lam + eta)).symm Lsup := by
    simp only [conjugatePerspective_apply]
    refine sum_coe_mul_iSup_le_of_forall (fun i ↦ (hw₀_pos i).le)
      (fun i (t : α) ↦ ((t.1 * (c i - eta) : ℝ) : EReal) - (lam : EReal) * φ t.1)
      (fun i t ↦ ?_) fun t ↦ ?_
    · rw [(EReal.coe_toReal t.2.2 (hφ.ne_bot t.1)).symm, ← EReal.coe_mul, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
    · let w : {w : Fin n → ℝ // ∀ i, 0 ≤ w i} :=
        ⟨fun i ↦ w₀ i * (t i).1, fun i ↦ mul_nonneg (hw₀_pos i).le (t i).2.1⟩
      refine (erealAddOrderIso (τ * lam + eta)).le_symm_apply.mpr
        ((le_of_eq ?_).trans (le_iSup _ w))
      rw [erealAddOrderIso_apply, droLagrangian_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoe : φ (t i).1 = ((φ (t i).1).toReal : EReal) :=
        (EReal.coe_toReal (t i).2.2 (hφ.ne_bot (t i).1)).symm
      rw [phiPerspective_of_pos _ _ (hw₀_pos i),
        mul_div_cancel_left₀ _ (hw₀_pos i).ne', hcoe]
      simp only [w, ← EReal.coe_mul, ← EReal.coe_sub]
      congr 1
      ring
  rw [droDualObj_apply]
  exact (erealAddOrderIso (τ * lam + eta)).le_symm_apply.mp hsup

/-- For `0 < lam`, the supremum of `droLagrangian` over nonnegative weights `w ≥ 0` equals
`droDualObj` (`2.tex:92-97`). -/
theorem iSup_droLagrangian_eq_droDualObj_of_pos {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) (τ : ℝ) (c : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) :
    (⨆ w : {w : Fin n → ℝ // ∀ i, 0 ≤ w i}, droLagrangian φ w₀ τ c w.1 lam eta) =
      droDualObj φ w₀ τ c lam eta := by
  refine le_antisymm (iSup_le fun w ↦ ?_)
    (droDualObj_le_iSup_droLagrangian hφ hw₀_pos τ c lam eta)
  rw [droLagrangian_apply, droDualObj_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [phiPerspective_of_pos _ _ (hw₀_pos i)]
  rcases eq_or_ne (φ (w.1 i / w₀ i)) ⊤ with htop | hntop
  · rw [htop, EReal.coe_mul_top_of_pos (hw₀_pos i), EReal.coe_mul_top_of_pos hlam, EReal.sub_top]
    exact bot_le
  · have hcoe : φ (w.1 i / w₀ i) = ((φ (w.1 i / w₀ i)).toReal : EReal) :=
      (EReal.coe_toReal hntop (hφ.ne_bot _)).symm
    let t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} :=
      ⟨w.1 i / w₀ i, div_nonneg (w.2 i) (hw₀_pos i).le, hntop⟩
    have hle := le_iSup (fun u : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} ↦
      ((u.1 * (c i - eta) : ℝ) : EReal) - (lam : EReal) * φ u.1) t
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (hw₀_pos i).le)
    rw [← conjugatePerspective_apply] at hmul
    refine le_trans (le_of_eq ?_) hmul
    rw [hcoe]
    simp only [t, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1
    field_simp [(hw₀_pos i).ne']

/-- For `0 ≤ lam` and finite `φ` on `[0, ∞)`, the supremum of `droLagrangian` over
nonnegative weights `w ≥ 0` equals `droDualObj` (`2.tex:92-97`). -/
theorem iSup_droLagrangian_eq_droDualObj {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    (hφ_top : ∀ t ≥ 0, φ t ≠ ⊤) {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i)
    (τ : ℝ) (c : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (eta : ℝ) :
    (⨆ w : {w : Fin n → ℝ // ∀ i, 0 ≤ w i}, droLagrangian φ w₀ τ c w.1 lam eta) =
      droDualObj φ w₀ τ c lam eta := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · refine le_antisymm (iSup_le fun w ↦ ?_)
      (droDualObj_le_iSup_droLagrangian hφ hw₀_pos τ c 0 eta)
    rw [droLagrangian_apply, droDualObj_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have ht_nn : 0 ≤ w.1 i / w₀ i := div_nonneg (w.2 i) (hw₀_pos i).le
    let t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} := ⟨w.1 i / w₀ i, ht_nn, hφ_top _ ht_nn⟩
    have hle := le_iSup (fun u : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} ↦
      ((u.1 * (c i - eta) : ℝ) : EReal) - ((0 : ℝ) : EReal) * φ u.1) t
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (hw₀_pos i).le)
    rw [← conjugatePerspective_apply] at hmul
    refine le_trans (le_of_eq ?_) hmul
    simp only [t, EReal.coe_zero, zero_mul, sub_zero, ← EReal.coe_mul]
    congr 1
    rw [← mul_assoc, mul_div_cancel₀ _ (hw₀_pos i).ne']
  · exact iSup_droLagrangian_eq_droDualObj_of_pos hφ hw₀_pos τ c hpos eta

/-- Epigraph slack dual objective
`τ * lam + eta + ∑ i, w₀ i * conjugatePerspective φ lam (ι i)`. -/
def droDualSlackObj {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ lam eta : ℝ)
    (ι : Fin n → ℝ) : EReal :=
  ((τ * lam + eta : ℝ) : EReal) + ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (ι i)

/-- Unfolding formula for `droDualSlackObj`. -/
lemma droDualSlackObj_def {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) :
    droDualSlackObj φ w₀ τ = fun lam eta ι ↦ ((τ * lam + eta : ℝ) : EReal) +
      ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (ι i) := by rfl

/-- Evaluation formula for `droDualSlackObj`. -/
@[simp, grind =]
lemma droDualSlackObj_apply {n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ lam eta : ℝ)
    (ι : Fin n → ℝ) : droDualSlackObj φ w₀ τ lam eta ι = ((τ * lam + eta : ℝ) : EReal) +
      ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (ι i) := by rfl

/-- Epigraph slack equivalence for `droDualObj` (`2.tex:127-145`). -/
theorem droDualObj_eq_iInf_droDualSlackObj {n : ℕ} (φ : ℝ → EReal) {w₀ : Fin n → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (τ : ℝ) (c : Fin n → ℝ) (lam eta : ℝ) :
    droDualObj φ w₀ τ c lam eta =
      ⨅ ι : {ι : Fin n → ℝ // ∀ i, c i - eta ≤ ι i}, droDualSlackObj φ w₀ τ lam eta ι.1 := by
  rw [droDualObj_apply, monotone_iInf_epigraph_slack (monotone_conjugatePerspective φ lam)
    (fun i ↦ EReal.coe_nonneg.mpr (hw₀ i)) (fun i ↦ c i - eta)]
  exact (erealAddOrderIso (τ * lam + eta)).map_iInf _

/-- `droDualSlackObj φ w₀ τ lam eta ι ≠ ⊥` when `φ 1` is finite and `∀ i, 0 ≤ w₀ i`. -/
lemma droDualSlackObj_ne_bot {n : ℕ} {φ : ℝ → EReal} (h1_top : φ 1 ≠ ⊤)
    (h1_bot : φ 1 ≠ ⊥) {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (τ lam eta : ℝ)
    (ι : Fin n → ℝ) : droDualSlackObj φ w₀ τ lam eta ι ≠ ⊥ := by
  rw [droDualSlackObj_apply]
  refine EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, sum_ereal_ne_bot Finset.univ _ fun i _ ↦ ?_⟩
  exact coe_mul_ne_bot_of_nonneg (hw₀ i) (conjugatePerspective_ne_bot h1_top h1_bot lam (ι i))

/-- Joint convexity of the real epigraph of `droDualSlackObj` when `φ 1 ≠ ⊤`, `∀ t, φ t ≠ ⊥`,
and `∀ i, 0 ≤ w₀ i`. -/
lemma convex_epigraph_droDualSlackObj {n : ℕ} {φ : ℝ → EReal} (h1_top : φ 1 ≠ ⊤)
    (hbot : ∀ t, φ t ≠ ⊥) {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (τ : ℝ) :
    Convex ℝ {p : (ℝ × ℝ × (Fin n → ℝ)) × ℝ |
      droDualSlackObj φ w₀ τ p.1.1 p.1.2.1 p.1.2.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨lam₁, eta₁, ι₁⟩, r₁⟩ h₁ ⟨⟨lam₂, eta₂, ι₂⟩, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, droDualSlackObj_apply] at h₁ h₂ ⊢
  have hsum_fin : ∀ {lam eta : ℝ} {ι : Fin n → ℝ} {r : ℝ},
      ((τ * lam + eta : ℝ) : EReal) + ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (ι i) ≤
        (r : EReal) →
      ∃ s : Fin n → ℝ, (∀ i, (w₀ i : EReal) * conjugatePerspective φ lam (ι i) = (s i : EReal)) ∧
        τ * lam + eta + ∑ i, s i ≤ r := by
    intro lam eta ι r hle
    have hle' : ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (ι i) ≤
        ((r - (τ * lam + eta) : ℝ) : EReal) := by
      have hadd := add_le_add (le_refl ((-(τ * lam + eta) : ℝ) : EReal)) hle
      rwa [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add,
        ← EReal.coe_add, add_comm, ← sub_eq_add_neg] at hadd
    choose s hs using fun i ↦ eq_coe_of_sum_le_coe
      (fun j ↦ coe_mul_ne_bot_of_nonneg (hw₀ j)
        (conjugatePerspective_ne_bot h1_top (hbot 1) lam (ι j))) hle' i
    refine ⟨s, hs, ?_⟩
    simp only [hs, ← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff] at hle'
    linarith
  obtain ⟨s₁, hs₁, hsum₁⟩ := hsum_fin h₁
  obtain ⟨s₂, hs₂, hsum₂⟩ := hsum_fin h₂
  have hterm : ∀ i, (w₀ i : EReal) *
      conjugatePerspective φ (a * lam₁ + b * lam₂) (a * ι₁ i + b * ι₂ i) ≤
      ((a * s₁ i + b * s₂ i : ℝ) : EReal) := fun i ↦ by
    rcases eq_or_lt_of_le (hw₀ i) with h0 | hpos
    · have hsi₁ : s₁ i = 0 := by simpa [← h0] using (hs₁ i).symm
      have hsi₂ : s₂ i = 0 := by simpa [← h0] using (hs₂ i).symm
      simp [← h0, hsi₁, hsi₂]
    · have hep := (convex_epigraph_conjugatePerspective hbot)
        (x := ((lam₁, ι₁ i), s₁ i / w₀ i)) (y := ((lam₂, ι₂ i), s₂ i / w₀ i))
        (le_div_of_coe_mul_eq hpos (hs₁ i)) (le_div_of_coe_mul_eq hpos (hs₂ i)) ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hep
      rw [show a * (s₁ i / w₀ i) + b * (s₂ i / w₀ i) = (a * s₁ i + b * s₂ i) / w₀ i by ring]
        at hep
      have hm := mul_le_mul_of_nonneg_left hep (EReal.coe_nonneg.mpr hpos.le)
      rwa [← EReal.coe_mul, mul_div_cancel₀ _ hpos.ne'] at hm
  have hsum_comb : ∑ i, (w₀ i : EReal) *
      conjugatePerspective φ (a * lam₁ + b * lam₂) ((a • ι₁ + b • ι₂) i) ≤
      ((∑ i, (a * s₁ i + b * s₂ i) : ℝ) : EReal) := by
    rw [coe_sum_eq_sum_coe]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hterm i
  refine (add_le_add le_rfl hsum_comb).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  calc τ * (a * lam₁ + b * lam₂) + (a * eta₁ + b * eta₂) + ∑ i, (a * s₁ i + b * s₂ i)
      = a * (τ * lam₁ + eta₁ + ∑ i, s₁ i) + b * (τ * lam₂ + eta₂ + ∑ i, s₂ i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ a * r₁ + b * r₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hsum₁ ha) (mul_le_mul_of_nonneg_left hsum₂ hb)

/-- Section 2.2 weak duality: for every `w ∈ weightUncertaintySet φ w₀ τ`, `0 ≤ lam`, and
`eta : ℝ`, `∑ i, w i * c i ≤ droDualObj φ w₀ τ c lam eta`. -/
theorem sum_mul_le_droDualObj {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} {w : Fin n → ℝ}
    (hw : w ∈ weightUncertaintySet φ w₀ τ) (c : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (eta : ℝ) : ((∑ i, w i * c i : ℝ) : EReal) ≤ droDualObj φ w₀ τ c lam eta := by
  rw [mem_weightUncertaintySet_iff] at hw
  choose r hr using fun i ↦
    eq_coe_of_sum_le_coe (fun j ↦ phiPerspective_ne_bot hφ (w j) (hw₀_pos j).le) hw.2 i
  have hsum_r : ∑ i, r i ≤ τ := by
    have h := hw.2
    simp only [phiDivergenceVec_apply, hr, ← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff] at h
    exact h
  have hterm : ∀ i, ((w i * (c i - eta) - lam * r i : ℝ) : EReal) ≤
      (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta) := fun i ↦ by
    have hpi : phiPerspective φ (w i) (w₀ i) ≠ ⊤ := by rw [hr i]; exact EReal.coe_ne_top _
    have hφ_top : φ (w i / w₀ i) ≠ ⊤ := fun htop ↦ by
      rw [phiPerspective_of_pos _ _ (hw₀_pos i), htop, EReal.coe_mul_top_of_pos (hw₀_pos i)] at hpi
      exact hpi rfl
    have hφ_coe : φ (w i / w₀ i) = ((φ (w i / w₀ i)).toReal : EReal) :=
      (EReal.coe_toReal hφ_top (hφ.ne_bot _)).symm
    have hr_eq : r i = w₀ i * (φ (w i / w₀ i)).toReal := by
      have h := hr i
      rw [phiPerspective_of_pos _ _ (hw₀_pos i), hφ_coe, ← EReal.coe_mul,
        EReal.coe_eq_coe_iff] at h
      exact h.symm
    have ht_mem : 0 ≤ w i / w₀ i ∧ φ (w i / w₀ i) ≠ ⊤ :=
      ⟨div_nonneg (hw.1.nonneg i) (hw₀_pos i).le, hφ_top⟩
    have hle := le_iSup (fun t : {t : ℝ // 0 ≤ t ∧ φ t ≠ ⊤} ↦
      ((t.1 * (c i - eta) : ℝ) : EReal) - (lam : EReal) * φ t.1) ⟨w i / w₀ i, ht_mem⟩
    rw [hφ_coe, ← EReal.coe_mul, ← EReal.coe_sub] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (hw₀_pos i).le)
    rw [← EReal.coe_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    congr 1; rw [hr_eq]; field_simp [(hw₀_pos i).ne']
  rw [droDualObj_apply]
  have hsum_le : ((∑ i, (w i * (c i - eta) - lam * r i) : ℝ) : EReal) ≤
      ∑ i, (w₀ i : EReal) * conjugatePerspective φ lam (c i - eta) := by
    rw [coe_sum_eq_sum_coe]; exact Finset.sum_le_sum fun i _ ↦ hterm i
  refine le_trans ?_ (add_le_add le_rfl hsum_le)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  calc ∑ i, w i * c i
      = eta * (∑ i, w i) + ∑ i, w i * (c i - eta) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    _ = (τ * lam + eta) + (∑ i, (w i * (c i - eta) - lam * r i)) - lam * (τ - ∑ i, r i) := by
        rw [hw.1.sum_eq_one]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    _ ≤ (τ * lam + eta) + ∑ i, (w i * (c i - eta) - lam * r i) := by
        linarith [mul_nonneg hlam (sub_nonneg.mpr hsum_r)]

/-- Weak duality for the epigraph slack objective `droDualSlackObj`. -/
theorem sum_mul_le_droDualSlackObj {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} {w : Fin n → ℝ}
    (hw : w ∈ weightUncertaintySet φ w₀ τ) (c : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (eta : ℝ) {ι : Fin n → ℝ} (hι : ∀ i, c i - eta ≤ ι i) :
    ((∑ i, w i * c i : ℝ) : EReal) ≤ droDualSlackObj φ w₀ τ lam eta ι := by
  refine (sum_mul_le_droDualObj hφ hw₀_pos hw c hlam eta).trans ?_
  rw [droDualObj_apply, droDualSlackObj_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (monotone_conjugatePerspective φ lam (hι i))
    (EReal.coe_nonneg.mpr (hw₀_pos i).le)

end DualPerspectiveAndWeakDuality

end Papers.arxiv_2504_01678

end

end
