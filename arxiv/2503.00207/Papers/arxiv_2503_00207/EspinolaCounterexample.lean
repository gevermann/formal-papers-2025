module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Adrian Petrușel,
   "Strict fixed point problem, stability results and retraction displacement condition for
   Picard operators", arXiv:2503.00207, https://arxiv.org/abs/2503.00207. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00207.EspinolaTheorem

/-!
# Counterexample to Theorem 3.8 Under $\varepsilon_0(X) \le 1$ with $x_n \in C$

This module constructs an explicit reflexive real Banach space `RenormedLpTwo` obtained by
renorming $\ell^2(\mathbb{N})$ with
$$\|x\|_c := \max\!\left(\frac{\sqrt{15}}{4}\|x\|_2,\; \|P(x)\|_2\right),$$
where $P(x) := x - x_0 e_0$ is the orthogonal projection onto $\{e_0\}^\perp$.

We prove:
- `RenormedLpTwo` is a reflexive real Banach space with
  `characteristicOfConvexity RenormedLpTwo ≤ 1 / 2` (in particular $\varepsilon_0(X) < 1$ and
  $\varepsilon_0(X) \le 1$).
- The closed unit ball $C := \overline{B}(0, 1) \subseteq \text{RenormedLpTwo}$ is nonempty,
  weakly compact, and convex.
- The two-point multivalued operator `espinolaCounterexampleMap`, given by
  $T(x) = \{P(x), P(x) + \phi(x)e_0\}$, takes nonempty compact values, maps $C$ into $C$, is
  non-expansive on all of `RenormedLpTwo`, and satisfies
  $\sup_{z \in T(x_n)} \|x_n - z\|_c \to 0$ along the sequence $x_n = e_{n+1} \in C$, yet
  $\mathrm{SFix}(T) = \emptyset$.

Together with `espinola_hosseini_nourouzi_strictFixedPoints_nonempty` (under
$\varepsilon_0(X) = 0$) in `Papers.arxiv_2503_00207.EspinolaTheorem`, this demonstrates that the
transcription of Theorem 3.8 (`main.tex` lines 552–558) fails even when $(x_n) \subset C$ and
$T(C) \subseteq C$ unless $\varepsilon_0(X) = 0$ (uniform convexity) or a stronger hypothesis holds.
-/

public section

namespace Papers.arxiv_2503_00207

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Renormed $\ell^2(\mathbb{N})$ with $\varepsilon_0(X) \le 1/2$ -/

section RenormedLpTwoSpace

/-- Underlying type of the renormed $\ell^2(\mathbb{N})$ Banach space with norm
$\|x\|_c = \max(\frac{\sqrt{15}}{4}\|x\|_2, \|x - x_0 e_0\|_2)$. -/
@[ext]
structure RenormedLpTwo where
  /-- The underlying vector in $\ell^2(\mathbb{N})$. -/
  toLp : lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def renormedCoeff : ℝ := Real.sqrt 15 / 4

private noncomputable def renormedDelta : ℝ := 1 / Real.sqrt 15

private lemma renormedCoeff_pos : 0 < renormedCoeff := by
  unfold renormedCoeff; positivity

private lemma renormedCoeff_sq : renormedCoeff ^ 2 = 15 / 16 := by
  unfold renormedCoeff
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma renormedCoeff_le_one : renormedCoeff ≤ 1 := by
  have hsq : renormedCoeff ^ 2 ≤ 1 ^ 2 := by rw [renormedCoeff_sq]; norm_num
  nlinarith [renormedCoeff_pos]

private lemma renormedDelta_pos : 0 < renormedDelta := by
  unfold renormedDelta; positivity

private lemma renormedCoeff_sq_mul_delta_sq_add_one :
    renormedCoeff ^ 2 * (renormedDelta ^ 2 + 1) = 1 := by
  rw [renormedCoeff_sq]
  unfold renormedDelta
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private noncomputable def eZero : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 0 (1 : ℝ)

private lemma norm_eZero : ‖eZero‖ = 1 := by
  unfold eZero
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  simp

private lemma eZero_apply_zero : eZero 0 = 1 := by
  unfold eZero
  simp

private noncomputable def tailProj (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  x - (x 0) • eZero

private lemma tailProj_zero : tailProj 0 = 0 := by
  simp [tailProj]

private lemma tailProj_add (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailProj (x + y) = tailProj x + tailProj y := by
  simp only [tailProj, lp.coeFn_add, Pi.add_apply, add_smul]
  abel

private lemma tailProj_neg (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailProj (-x) = -tailProj x := by
  simp only [tailProj, lp.coeFn_neg, Pi.neg_apply, neg_smul]
  abel

private lemma tailProj_sub (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailProj (x - y) = tailProj x - tailProj y := by
  rw [sub_eq_add_neg, tailProj_add, tailProj_neg, ← sub_eq_add_neg]

private lemma tailProj_smul (r : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailProj (r • x) = r • tailProj x := by
  simp only [tailProj, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_sub, smul_smul]

private lemma tailProj_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) : tailProj x 0 = 0 := by
  unfold tailProj
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eZero_apply_zero,
    mul_one, sub_self]

private lemma tailProj_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    tailProj x (k + 1) = x (k + 1) := by
  unfold tailProj
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp [eZero, lp.single_apply]

private lemma tailProj_tailProj (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailProj (tailProj x) = tailProj x := by
  calc tailProj (tailProj x) = tailProj x - (tailProj x 0) • eZero := rfl
    _ = tailProj x := by rw [tailProj_apply_zero, zero_smul, sub_zero]

private lemma tailProj_add_smul_eZero (x : lp (fun _ : ℕ ↦ ℝ) 2) (r : ℝ) :
    tailProj (tailProj x + r • eZero) = tailProj x := by
  rw [tailProj_add, tailProj_tailProj, tailProj_smul]
  have h0 : tailProj eZero = 0 := by simp [tailProj, eZero_apply_zero]
  rw [h0, smul_zero, add_zero]

private lemma inner_tailProj_eZero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪tailProj x, eZero⟫ = 0 := by
  unfold tailProj eZero
  rw [inner_sub_left, inner_smul_left, lp.inner_single_right, lp.inner_single_right]
  simp

private lemma norm_sq_eq_coord_sq_add_norm_tailProj_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖tailProj x‖ ^ 2 := by
  have hdecomp : x = tailProj x + (x 0) • eZero := by simp [tailProj]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, inner_smul_right, inner_tailProj_eZero, mul_zero, mul_zero, add_zero,
    norm_smul, norm_eZero, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_tailProj_le (x : lp (fun _ : ℕ ↦ ℝ) 2) : ‖tailProj x‖ ≤ ‖x‖ := by
  have hsq : ‖tailProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_sq_eq_coord_sq_add_norm_tailProj_sq x
    nlinarith [sq_nonneg (x 0)]
  nlinarith [norm_nonneg x, norm_nonneg (tailProj x)]

private noncomputable def renormedNormVal (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  max (renormedCoeff * ‖x‖) ‖tailProj x‖

private lemma renormedNormVal_nonneg (x : lp (fun _ : ℕ ↦ ℝ) 2) : 0 ≤ renormedNormVal x :=
  le_max_of_le_right (norm_nonneg _)

private lemma renormedNormVal_eq_zero_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    renormedNormVal x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : renormedCoeff * ‖x‖ ≤ 0 := h ▸ le_max_left _ _
    have hnorm : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right hle renormedCoeff_pos
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x))
  · rintro rfl
    simp [renormedNormVal, tailProj_zero]

private lemma renormedNormVal_add_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    renormedNormVal (x + y) ≤ renormedNormVal x + renormedNormVal y := by
  unfold renormedNormVal
  refine max_le ?_ ?_
  · calc renormedCoeff * ‖x + y‖
        ≤ renormedCoeff * (‖x‖ + ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le x y) renormedCoeff_pos.le
      _ = renormedCoeff * ‖x‖ + renormedCoeff * ‖y‖ := mul_add _ _ _
      _ ≤ max (renormedCoeff * ‖x‖) ‖tailProj x‖ + max (renormedCoeff * ‖y‖) ‖tailProj y‖ :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc ‖tailProj (x + y)‖ = ‖tailProj x + tailProj y‖ := by rw [tailProj_add]
      _ ≤ ‖tailProj x‖ + ‖tailProj y‖ := norm_add_le _ _
      _ ≤ max (renormedCoeff * ‖x‖) ‖tailProj x‖ + max (renormedCoeff * ‖y‖) ‖tailProj y‖ :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma renormedNormVal_neg (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    renormedNormVal (-x) = renormedNormVal x := by
  simp [renormedNormVal, tailProj_neg]

private lemma renormedNormVal_smul (r : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    renormedNormVal (r • x) = |r| * renormedNormVal x := by
  unfold renormedNormVal
  rw [norm_smul, tailProj_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc,
    mul_comm renormedCoeff |r|, mul_assoc, mul_max_of_nonneg _ _ (abs_nonneg r)]

noncomputable instance instNormedAddCommGroupRenormedLpTwo : NormedAddCommGroup RenormedLpTwo where
  add x y := ⟨x.toLp + y.toLp⟩
  add_assoc a b c := by ext1; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := by ext1; exact zero_add _
  add_zero a := by ext1; exact add_zero _
  nsmul n x := ⟨n • x.toLp⟩
  nsmul_zero x := by ext1; exact zero_nsmul _
  nsmul_succ n x := by ext1; exact succ_nsmul _ _
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  sub_eq_add_neg a b := by ext1; exact sub_eq_add_neg _ _
  zsmul z x := ⟨z • x.toLp⟩
  zsmul_zero' x := by ext1; exact zero_zsmul _
  zsmul_succ' n x := by
    ext1
    change ((n.succ : ℤ) • x.toLp) = (n : ℤ) • x.toLp + x.toLp
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext1
    change (Int.negSucc n • x.toLp) = -((n.succ : ℤ) • x.toLp)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel a := by ext1; exact neg_add_cancel _
  add_comm a b := by ext1; exact add_comm _ _
  norm x :=
    max (Real.sqrt 15 / 4 * ‖x.toLp‖) ‖x.toLp - (x.toLp 0) • lp.single 2 0 (1 : ℝ)‖
  dist x y :=
    max (Real.sqrt 15 / 4 * ‖x.toLp - y.toLp‖)
      ‖(x.toLp - y.toLp) - ((x.toLp - y.toLp) 0) • lp.single 2 0 (1 : ℝ)‖
  dist_self x := by
    change renormedNormVal (x.toLp - x.toLp) = 0
    simp [renormedNormVal_eq_zero_iff]
  dist_comm x y := by
    change renormedNormVal (x.toLp - y.toLp) = renormedNormVal (y.toLp - x.toLp)
    rw [← renormedNormVal_neg, neg_sub]
  dist_triangle x y z := by
    change renormedNormVal (x.toLp - z.toLp) ≤
      renormedNormVal (x.toLp - y.toLp) + renormedNormVal (y.toLp - z.toLp)
    have h : x.toLp - z.toLp = (x.toLp - y.toLp) + (y.toLp - z.toLp) := by abel
    rw [h]
    exact renormedNormVal_add_le _ _
  dist_eq x y := by
    change renormedNormVal (x.toLp - y.toLp) = renormedNormVal (-x.toLp + y.toLp)
    rw [← renormedNormVal_neg, neg_sub, sub_eq_add_neg, add_comm]
  eq_of_dist_eq_zero {x y} h := by
    change renormedNormVal (x.toLp - y.toLp) = 0 at h
    have h0 : x.toLp - y.toLp = 0 := (renormedNormVal_eq_zero_iff _).mp h
    ext1
    exact sub_eq_zero.mp h0

noncomputable instance instModuleRealRenormedLpTwo : Module ℝ RenormedLpTwo where
  smul r x := ⟨r • x.toLp⟩
  one_smul x := by ext1; exact one_smul ℝ _
  mul_smul r s x := by ext1; exact mul_smul r s _
  smul_zero r := by ext1; exact smul_zero r
  smul_add r x y := by ext1; exact smul_add r _ _
  add_smul r s x := by ext1; exact add_smul r s _
  zero_smul x := by ext1; exact zero_smul ℝ _

noncomputable instance instNormedSpaceRealRenormedLpTwo : NormedSpace ℝ RenormedLpTwo where
  norm_smul_le r x := by
    change renormedNormVal (r • x.toLp) ≤ ‖r‖ * renormedNormVal x.toLp
    rw [renormedNormVal_smul, Real.norm_eq_abs]

private lemma toLp_zero : (0 : RenormedLpTwo).toLp = 0 := rfl
private lemma toLp_add (x y : RenormedLpTwo) : (x + y).toLp = x.toLp + y.toLp := rfl
private lemma toLp_sub (x y : RenormedLpTwo) : (x - y).toLp = x.toLp - y.toLp := rfl
private lemma toLp_neg (x : RenormedLpTwo) : (-x).toLp = -x.toLp := rfl
private lemma toLp_smul (r : ℝ) (x : RenormedLpTwo) : (r • x).toLp = r • x.toLp := rfl

private lemma norm_renormedLpTwo_eq (x : RenormedLpTwo) :
    ‖x‖ = max (renormedCoeff * ‖x.toLp‖) ‖tailProj x.toLp‖ := rfl

private lemma renormedCoeff_mul_norm_toLp_le (x : RenormedLpTwo) :
    renormedCoeff * ‖x.toLp‖ ≤ ‖x‖ := le_max_left _ _

private lemma norm_tailProj_le_norm (x : RenormedLpTwo) :
    ‖tailProj x.toLp‖ ≤ ‖x‖ := le_max_right _ _

private lemma norm_le_norm_toLp (x : RenormedLpTwo) : ‖x‖ ≤ ‖x.toLp‖ := by
  rw [norm_renormedLpTwo_eq]
  exact max_le (mul_le_of_le_one_left (norm_nonneg _) renormedCoeff_le_one) (norm_tailProj_le _)

instance instCompleteSpaceRenormedLpTwo : CompleteSpace RenormedLpTwo := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlp_cauchy : CauchySeq (fun n ↦ (u n).toLp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (renormedCoeff * ε) (mul_pos renormedCoeff_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt := hN m hm k hk
    rw [dist_eq_norm] at hlt ⊢
    have hle : renormedCoeff * ‖(u m).toLp - (u k).toLp‖ ≤ ‖u m - u k‖ := by
      simpa only [toLp_sub] using renormedCoeff_mul_norm_toLp_le (u m - u k)
    exact lt_of_mul_lt_mul_left (hle.trans_lt hlt) renormedCoeff_pos.le
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hlp_cauchy
  refine ⟨⟨l⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [dist_eq_norm] at hlt ⊢
  have hle : ‖u n - ⟨l⟩‖ ≤ ‖(u n).toLp - l‖ := by
    simpa only [toLp_sub] using norm_le_norm_toLp (u n - ⟨l⟩)
  exact hle.trans_lt hlt

private noncomputable def renormedToLpCLE : RenormedLpTwo ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := RenormedLpTwo.toLp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (1 / renormedCoeff)
      fun x ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_div, inv_mul_eq_div, le_div_iff₀' renormedCoeff_pos]
        exact renormedCoeff_mul_norm_toLp_le x)
    (LinearMap.mkContinuous
      { toFun := RenormedLpTwo.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun x ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul]
        exact norm_le_norm_toLp ⟨x⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- The closed unit ball of `RenormedLpTwo` is weakly compact. -/
theorem isCompact_toWeakSpace_closedBall_renormedLpTwo :
    IsCompact (toWeakSpace ℝ RenormedLpTwo '' Metric.closedBall (0 : RenormedLpTwo) 1) := by
  have hsr : NormedSpace.IsSuperReflexive RenormedLpTwo :=
    (NormedSpace.isSuperReflexive_of_uniformConvexSpace
      (lp (fun _ : ℕ ↦ ℝ) 2)).of_continuousLinearEquiv renormedToLpCLE.symm
  exact TauCeti.isCompact_toWeakSpace_closedBall hsr.surjective_inclusionInDoubleDual 0 1

/-- The characteristic of convexity of `RenormedLpTwo` satisfies $\varepsilon_0 \le \frac{1}{2}$. -/
theorem characteristicOfConvexity_renormedLpTwo_le_half :
    characteristicOfConvexity RenormedLpTwo ≤ 1 / 2 := by
  refine characteristicOfConvexity_le_of_modulusOfConvexity_pos (by norm_num) fun ε hε ↦ ?_
  have hε_gt : 1 / 2 < ε := hε.1
  have hε_pos : 0 < ε := by linarith
  let γ : ℝ := min (ε ^ 2 / 16) ((ε ^ 2 - 1 / 4) / 24)
  have hγ_pos : 0 < γ := by
    refine lt_min (by positivity) ?_
    have : 1 / 4 < ε ^ 2 := by nlinarith
    linarith
  have hγ_le1 : γ ≤ ε ^ 2 / 16 := min_le_left _ _
  have hγ_le2 : γ ≤ (ε ^ 2 - 1 / 4) / 24 := min_le_right _ _
  have hcε_pos : 0 < renormedCoeff ^ 2 * ε ^ 2 / 4 := by
    have := renormedCoeff_pos; positivity
  let a : ℝ := min (1 - Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4)) (1 - Real.sqrt (1 - γ))
  have ha_pos : 0 < a := by
    refine lt_min ?_ ?_
    · have hlt : Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4) < 1 := by
        rw [Real.sqrt_lt' one_pos]; linarith
      linarith
    · have hlt : Real.sqrt (1 - γ) < 1 := by
        rw [Real.sqrt_lt' one_pos]; linarith
      linarith
  have ha_le : a ≤ TauCeti.modulusOfConvexity RenormedLpTwo ε := by
    rw [TauCeti.le_modulusOfConvexity_iff]
    refine ⟨?_, fun x y hx hy hxy ↦ ?_⟩
    · have hle := min_le_right (1 - Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4))
        (1 - Real.sqrt (1 - γ))
      linarith [Real.sqrt_nonneg (1 - γ)]
    have hnorm_half : ‖x + y‖ / 2 ≤ max (Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4))
        (Real.sqrt (1 - γ)) := by
      have hdiv : ‖x + y‖ / 2 = ‖((2 : ℝ)⁻¹) • (x + y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
          inv_mul_eq_div]
      rw [hdiv, norm_renormedLpTwo_eq]
      refine max_le ?_ ?_
      · refine le_max_of_le_left ?_
        have h1 : renormedCoeff * ‖x.toLp‖ ≤ 1 := (renormedCoeff_mul_norm_toLp_le x).trans hx
        have h2 : renormedCoeff * ‖y.toLp‖ ≤ 1 := (renormedCoeff_mul_norm_toLp_le y).trans hy
        have h3 : ε ≤ ‖x.toLp - y.toLp‖ := hxy.trans (norm_le_norm_toLp (x - y))
        have hpar : ‖x.toLp + y.toLp‖ ^ 2 + ‖x.toLp - y.toLp‖ ^ 2 =
            2 * (‖x.toLp‖ ^ 2 + ‖y.toLp‖ ^ 2) := parallelogram_law_with_norm ℝ x.toLp y.toLp
        have hhalf_norm : ‖(((2 : ℝ)⁻¹ : ℝ) • (x + y)).toLp‖ = ‖x.toLp + y.toLp‖ / 2 := by
          rw [toLp_smul, toLp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            inv_mul_eq_div]
        rw [hhalf_norm]
        refine Real.le_sqrt_of_sq_le ?_
        have hsq1 : renormedCoeff ^ 2 * ‖x.toLp‖ ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg renormedCoeff_pos.le (norm_nonneg x.toLp)]
        have hsq2 : renormedCoeff ^ 2 * ‖y.toLp‖ ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg renormedCoeff_pos.le (norm_nonneg y.toLp)]
        have hsq3 : renormedCoeff ^ 2 * ε ^ 2 ≤ renormedCoeff ^ 2 * ‖x.toLp - y.toLp‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg renormedCoeff)
        have hpar' : renormedCoeff ^ 2 * ‖x.toLp + y.toLp‖ ^ 2 +
            renormedCoeff ^ 2 * ‖x.toLp - y.toLp‖ ^ 2 =
            2 * (renormedCoeff ^ 2 * ‖x.toLp‖ ^ 2) + 2 * (renormedCoeff ^ 2 * ‖y.toLp‖ ^ 2) := by
          nlinarith [hpar]
        have hfinal : (renormedCoeff * (‖x.toLp + y.toLp‖ / 2)) ^ 2 =
            renormedCoeff ^ 2 * ‖x.toLp + y.toLp‖ ^ 2 / 4 := by ring
        rw [hfinal]
        linarith
      · refine le_max_of_le_right ?_
        have hpx : ‖tailProj x.toLp‖ ≤ 1 := (norm_tailProj_le_norm x).trans hx
        have hpy : ‖tailProj y.toLp‖ ≤ 1 := (norm_tailProj_le_norm y).trans hy
        have hhalf_proj : ‖tailProj (((2 : ℝ)⁻¹ : ℝ) • (x + y)).toLp‖ =
            ‖tailProj x.toLp + tailProj y.toLp‖ / 2 := by
          rw [toLp_smul, toLp_add, tailProj_smul, tailProj_add, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num), inv_mul_eq_div]
        rw [hhalf_proj]
        refine Real.le_sqrt_of_sq_le ?_
        by_contra hgt
        push Not at hgt
        have hpar : ‖tailProj x.toLp + tailProj y.toLp‖ ^ 2 +
            ‖tailProj x.toLp - tailProj y.toLp‖ ^ 2 =
            2 * (‖tailProj x.toLp‖ ^ 2 + ‖tailProj y.toLp‖ ^ 2) :=
          parallelogram_law_with_norm ℝ (tailProj x.toLp) (tailProj y.toLp)
        have hpx_sq : ‖tailProj x.toLp‖ ^ 2 ≤ 1 := by
          have h0 : 0 ≤ ‖tailProj x.toLp‖ := norm_nonneg _
          nlinarith only [hpx, h0]
        have hpy_sq : ‖tailProj y.toLp‖ ^ 2 ≤ 1 := by
          have h0 : 0 ≤ ‖tailProj y.toLp‖ := norm_nonneg _
          nlinarith only [hpy, h0]
        have hsum_gt : 4 * (1 - γ) < ‖tailProj x.toLp + tailProj y.toLp‖ ^ 2 := by
          linarith only [hgt]
        have hdiff_lt : ‖tailProj x.toLp - tailProj y.toLp‖ ^ 2 < 4 * γ := by
          linarith only [hpar, hpx_sq, hpy_sq, hsum_gt]
        have hpx_ge : 1 - 2 * γ ≤ ‖tailProj x.toLp‖ ^ 2 := by
          have hnn : 0 ≤ ‖tailProj x.toLp - tailProj y.toLp‖ ^ 2 := sq_nonneg _
          linarith only [hpar, hpy_sq, hsum_gt, hnn]
        have hpy_ge : 1 - 2 * γ ≤ ‖tailProj y.toLp‖ ^ 2 := by
          have hnn : 0 ≤ ‖tailProj x.toLp - tailProj y.toLp‖ ^ 2 := sq_nonneg _
          linarith only [hpar, hpx_sq, hsum_gt, hnn]
        have hx_lp : renormedCoeff ^ 2 * ‖x.toLp‖ ^ 2 ≤ 1 := by
          have h1 : renormedCoeff * ‖x.toLp‖ ≤ 1 := (renormedCoeff_mul_norm_toLp_le x).trans hx
          have h0 : 0 ≤ renormedCoeff * ‖x.toLp‖ :=
            mul_nonneg renormedCoeff_pos.le (norm_nonneg x.toLp)
          calc renormedCoeff ^ 2 * ‖x.toLp‖ ^ 2 = (renormedCoeff * ‖x.toLp‖) ^ 2 := by ring
            _ ≤ 1 := by nlinarith only [h1, h0]
        have hy_lp : renormedCoeff ^ 2 * ‖y.toLp‖ ^ 2 ≤ 1 := by
          have h2 : renormedCoeff * ‖y.toLp‖ ≤ 1 := (renormedCoeff_mul_norm_toLp_le y).trans hy
          have h0 : 0 ≤ renormedCoeff * ‖y.toLp‖ :=
            mul_nonneg renormedCoeff_pos.le (norm_nonneg y.toLp)
          calc renormedCoeff ^ 2 * ‖y.toLp‖ ^ 2 = (renormedCoeff * ‖y.toLp‖) ^ 2 := by ring
            _ ≤ 1 := by nlinarith only [h2, h0]
        rw [norm_sq_eq_coord_sq_add_norm_tailProj_sq, renormedCoeff_sq] at hx_lp hy_lp
        have hx0_sq : (x.toLp 0) ^ 2 ≤ 1 / 15 + 2 * γ := by linarith only [hx_lp, hpx_ge]
        have hy0_sq : (y.toLp 0) ^ 2 ≤ 1 / 15 + 2 * γ := by linarith only [hy_lp, hpy_ge]
        have h0_diff : ((x.toLp - y.toLp) 0) ^ 2 ≤ 4 / 15 + 8 * γ := by
          have hsub0 : (x.toLp - y.toLp) 0 = x.toLp 0 - y.toLp 0 := rfl
          rw [hsub0]
          nlinarith only [hx0_sq, hy0_sq, sq_nonneg (x.toLp 0 + y.toLp 0)]
        have hdiff_c : renormedCoeff ^ 2 * ‖(x - y).toLp‖ ^ 2 < ε ^ 2 := by
          rw [toLp_sub, norm_sq_eq_coord_sq_add_norm_tailProj_sq, tailProj_sub, renormedCoeff_sq]
          linarith only [h0_diff, hdiff_lt, hγ_le2, hγ_pos]
        have hdiff_p : ‖tailProj (x - y).toLp‖ ^ 2 < ε ^ 2 := by
          rw [toLp_sub, tailProj_sub]
          linarith only [hdiff_lt, hγ_le1, hγ_pos]
        have hlt_norm : ‖x - y‖ < ε := by
          rw [norm_renormedLpTwo_eq]
          refine max_lt ?_ ?_
          · refine lt_of_pow_lt_pow_left₀ 2 hε_pos.le ?_
            calc (renormedCoeff * ‖(x - y).toLp‖) ^ 2
                = renormedCoeff ^ 2 * ‖(x - y).toLp‖ ^ 2 := by ring
              _ < ε ^ 2 := hdiff_c
          · exact lt_of_pow_lt_pow_left₀ 2 hε_pos.le hdiff_p
        linarith only [hxy, hlt_norm]
    have ha_max : max (Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4)) (Real.sqrt (1 - γ)) ≤
        1 - a := by
      refine max_le ?_ ?_
      · linarith only [min_le_left (1 - Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4))
          (1 - Real.sqrt (1 - γ))]
      · linarith only [min_le_right (1 - Real.sqrt (1 - renormedCoeff ^ 2 * ε ^ 2 / 4))
          (1 - Real.sqrt (1 - γ))]
    linarith only [hnorm_half, ha_max]
  exact ha_pos.trans_le ha_le

end RenormedLpTwoSpace

/-! ### Counterexample 2: Non-Expansive Operator with $x_n \in C$ -/

section CharacteristicCounterexample

private noncomputable def espinolaTailWeight (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * |x (k + 1)|

private lemma summable_espinolaTailWeight (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * |x (k + 1)|) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖tailProj x‖) := by
    have h1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using (h1.mul_left (1 / 2 : ℝ)).mul_right ‖tailProj x‖
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ‖tailProj x (k + 1)‖ ≤ ‖tailProj x‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
  rwa [tailProj_apply_succ, Real.norm_eq_abs] at hle

private lemma espinolaTailWeight_nonneg (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ espinolaTailWeight x :=
  tsum_nonneg fun _ ↦ by positivity

private lemma espinolaTailWeight_le_norm_tailProj (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    espinolaTailWeight x ≤ ‖tailProj x‖ := by
  have hsum_half : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    have h1 := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ']
    rw [h2, tsum_mul_left, h1]
    norm_num
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖tailProj x‖) := by
    have h1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using (h1.mul_left (1 / 2 : ℝ)).mul_right ‖tailProj x‖
  calc espinolaTailWeight x
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ‖tailProj x‖ := by
        refine (summable_espinolaTailWeight x).tsum_le_tsum (fun k ↦ ?_) hgeom
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle : ‖tailProj x (k + 1)‖ ≤ ‖tailProj x‖ :=
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
        rwa [tailProj_apply_succ, Real.norm_eq_abs] at hle
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) * ‖tailProj x‖ := tsum_mul_right
    _ = ‖tailProj x‖ := by rw [hsum_half, one_mul]

private lemma abs_espinolaTailWeight_sub_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    |espinolaTailWeight x - espinolaTailWeight y| ≤ ‖tailProj (x - y)‖ := by
  have hsub : espinolaTailWeight x - espinolaTailWeight y =
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (|x (k + 1)| - |y (k + 1)|) := by
    unfold espinolaTailWeight
    rw [← (summable_espinolaTailWeight x).tsum_sub (summable_espinolaTailWeight y)]
    congr 1; ext k; ring
  have hdom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * |(x - y) (k + 1)|) :=
    summable_espinolaTailWeight (x - y)
  have hle_pt (k : ℕ) :
      ‖(1 / 2 : ℝ) ^ (k + 1) * (|x (k + 1)| - |y (k + 1)|)‖ ≤
        (1 / 2 : ℝ) ^ (k + 1) * |(x - y) (k + 1)| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (x (k + 1)) (y (k + 1)))
      (by positivity)
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(1 / 2 : ℝ) ^ (k + 1) * (|x (k + 1)| - |y (k + 1)|)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_pt hdom
  rw [hsub, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hle_pt hdom).trans (espinolaTailWeight_le_norm_tailProj (x - y)))

private noncomputable def espinolaPhi (x : RenormedLpTwo) : ℝ :=
  (renormedDelta / 2) * (max 0 (1 - ‖tailProj x.toLp‖) + espinolaTailWeight x.toLp)

private lemma espinolaPhi_pos (x : RenormedLpTwo) : 0 < espinolaPhi x := by
  unfold espinolaPhi
  refine mul_pos (half_pos renormedDelta_pos) ?_
  by_cases h0 : tailProj x.toLp = 0
  · rw [h0, norm_zero, sub_zero, max_eq_right zero_le_one]
    linarith [espinolaTailWeight_nonneg x.toLp]
  · have hex : ∃ k : ℕ, x.toLp (k + 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h0
      ext n
      cases n with
      | zero => exact tailProj_apply_zero x.toLp
      | succ k => rw [tailProj_apply_succ, hall k]; rfl
    obtain ⟨k, hk⟩ := hex
    have hterm_pos : 0 < (1 / 2 : ℝ) ^ (k + 1) * |x.toLp (k + 1)| :=
      mul_pos (by positivity) (abs_pos.mpr hk)
    have hw_pos : 0 < espinolaTailWeight x.toLp :=
      hterm_pos.trans_le ((summable_espinolaTailWeight x.toLp).le_tsum k fun _ _ ↦ by positivity)
    linarith [le_max_left (0 : ℝ) (1 - ‖tailProj x.toLp‖)]

private lemma espinolaPhi_le_delta_of_mem_closedBall {x : RenormedLpTwo}
    (hx : x ∈ Metric.closedBall (0 : RenormedLpTwo) 1) :
    espinolaPhi x ≤ renormedDelta := by
  have hpx : ‖tailProj x.toLp‖ ≤ 1 := by
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (norm_tailProj_le_norm x).trans hx1
  unfold espinolaPhi
  have hmax : max 0 (1 - ‖tailProj x.toLp‖) = 1 - ‖tailProj x.toLp‖ :=
    max_eq_right (sub_nonneg.mpr hpx)
  have hw := espinolaTailWeight_le_norm_tailProj x.toLp
  rw [hmax]
  nlinarith [renormedDelta_pos]

private lemma abs_espinolaPhi_sub_le (x y : RenormedLpTwo) :
    |espinolaPhi x - espinolaPhi y| ≤ renormedDelta * ‖tailProj (x.toLp - y.toLp)‖ := by
  unfold espinolaPhi
  set ax : ℝ := 1 - ‖tailProj x.toLp‖
  set ay : ℝ := 1 - ‖tailProj y.toLp‖
  have hfac : (renormedDelta / 2) * (max 0 ax + espinolaTailWeight x.toLp) -
      (renormedDelta / 2) * (max 0 ay + espinolaTailWeight y.toLp) =
      (renormedDelta / 2) * ((max 0 ax - max 0 ay) +
        (espinolaTailWeight x.toLp - espinolaTailWeight y.toLp)) := by ring
  rw [hfac, abs_mul, abs_of_pos (half_pos renormedDelta_pos)]
  have hlip : |max (0 : ℝ) ax - max 0 ay| ≤ |ax - ay| := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
      · linarith [le_max_left (0 : ℝ) ay, abs_nonneg (ax - ay)]
      · linarith [le_max_right (0 : ℝ) ay, le_abs_self (ax - ay)]
    · refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
      · linarith [le_max_left (0 : ℝ) ax, abs_nonneg (ax - ay)]
      · linarith [le_max_right (0 : ℝ) ax, neg_le_abs (ax - ay)]
  have h1 : |max (0 : ℝ) ax - max 0 ay| ≤ ‖tailProj (x.toLp - y.toLp)‖ := by
    have hsub : ax - ay = -(‖tailProj x.toLp‖ - ‖tailProj y.toLp‖) := by dsimp [ax, ay]; ring
    rw [hsub, abs_neg] at hlip
    rw [tailProj_sub]
    exact hlip.trans (abs_norm_sub_norm_le (tailProj x.toLp) (tailProj y.toLp))
  have h2 := abs_espinolaTailWeight_sub_le x.toLp y.toLp
  have htri := abs_add_le (max (0 : ℝ) ax - max 0 ay)
    (espinolaTailWeight x.toLp - espinolaTailWeight y.toLp)
  nlinarith [renormedDelta_pos]

/-- First non-expansive branch $f_1(x) = P(x)$ of the counterexample operator on
`RenormedLpTwo`. -/
noncomputable def espinolaBranchOne (x : RenormedLpTwo) : RenormedLpTwo :=
  ⟨tailProj x.toLp⟩

/-- Second non-expansive branch $f_2(x) = P(x) + \phi(x) e_0$ of the counterexample operator on
`RenormedLpTwo`. -/
noncomputable def espinolaBranchTwo (x : RenormedLpTwo) : RenormedLpTwo :=
  ⟨tailProj x.toLp + espinolaPhi x • eZero⟩

/-- Two-point non-expansive multivalued operator $T(x) = \{f_1(x), f_2(x)\}$ on `RenormedLpTwo`
with $T(C) \subseteq C$, $\sup_{z \in T(e_{n+1})} \|e_{n+1} - z\|_c \to 0$, and
$\mathrm{SFix}(T) = \emptyset$. -/
noncomputable def espinolaCounterexampleMap (x : RenormedLpTwo) : Set RenormedLpTwo :=
  {espinolaBranchOne x, espinolaBranchTwo x}

/-- Approximate endpoint sequence $x_n = e_{n+1}$ in the closed unit ball of `RenormedLpTwo`. -/
noncomputable def espinolaCounterexampleSeq (n : ℕ) : RenormedLpTwo :=
  ⟨lp.single 2 (n + 1) (1 : ℝ)⟩

private lemma espinolaBranchOne_nonexpansive (x y : RenormedLpTwo) :
    ‖espinolaBranchOne x - espinolaBranchOne y‖ ≤ ‖x - y‖ := by
  have hto : (espinolaBranchOne x - espinolaBranchOne y).toLp = tailProj (x.toLp - y.toLp) := by
    rw [toLp_sub]
    exact (tailProj_sub x.toLp y.toLp).symm
  rw [norm_renormedLpTwo_eq, hto, tailProj_tailProj]
  refine max_le ?_ (norm_tailProj_le_norm (x - y))
  exact (mul_le_of_le_one_left (norm_nonneg _) renormedCoeff_le_one).trans
    (norm_tailProj_le_norm (x - y))

private lemma espinolaBranchTwo_nonexpansive (x y : RenormedLpTwo) :
    ‖espinolaBranchTwo x - espinolaBranchTwo y‖ ≤ ‖x - y‖ := by
  have hto : (espinolaBranchTwo x - espinolaBranchTwo y).toLp =
      tailProj (x.toLp - y.toLp) + (espinolaPhi x - espinolaPhi y) • eZero := by
    rw [toLp_sub]
    change (tailProj x.toLp + espinolaPhi x • eZero) - (tailProj y.toLp + espinolaPhi y • eZero) = _
    rw [tailProj_sub, sub_smul]
    abel
  rw [norm_renormedLpTwo_eq, hto, tailProj_add_smul_eZero]
  refine max_le ?_ (norm_tailProj_le_norm (x - y))
  have hsq : (renormedCoeff * ‖tailProj (x.toLp - y.toLp) +
      (espinolaPhi x - espinolaPhi y) • eZero‖) ^ 2 ≤ ‖tailProj (x.toLp - y.toLp)‖ ^ 2 := by
    rw [mul_pow, norm_sq_eq_coord_sq_add_norm_tailProj_sq, tailProj_add_smul_eZero]
    have h0 : (tailProj (x.toLp - y.toLp) + (espinolaPhi x - espinolaPhi y) • eZero) 0 =
        espinolaPhi x - espinolaPhi y := by
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tailProj_apply_zero, eZero_apply_zero, mul_one, zero_add]
    rw [h0]
    have hphi_sq : (espinolaPhi x - espinolaPhi y) ^ 2 ≤
        renormedDelta ^ 2 * ‖tailProj (x.toLp - y.toLp)‖ ^ 2 := by
      have h := abs_espinolaPhi_sub_le x y
      rw [← sq_abs (espinolaPhi x - espinolaPhi y)]
      nlinarith [abs_nonneg (espinolaPhi x - espinolaPhi y),
        mul_nonneg renormedDelta_pos.le (norm_nonneg (tailProj (x.toLp - y.toLp)))]
    have h1 := renormedCoeff_sq_mul_delta_sq_add_one
    nlinarith [sq_nonneg renormedCoeff, sq_nonneg ‖tailProj (x.toLp - y.toLp)‖]
  have hle : renormedCoeff * ‖tailProj (x.toLp - y.toLp) +
      (espinolaPhi x - espinolaPhi y) • eZero‖ ≤ ‖tailProj (x.toLp - y.toLp)‖ := by
    nlinarith [mul_nonneg renormedCoeff_pos.le (norm_nonneg (tailProj (x.toLp - y.toLp) +
      (espinolaPhi x - espinolaPhi y) • eZero)), norm_nonneg (tailProj (x.toLp - y.toLp))]
  exact hle.trans (norm_tailProj_le_norm (x - y))

/-- Counterexample 2 to Theorem 3.8 (`main.tex` lines 552–558): on the reflexive Banach space
`RenormedLpTwo` with $\varepsilon_0(X) \le \frac{1}{2} < 1$, the closed unit ball
$C = \overline{B}(0, 1)$ is nonempty, weakly compact, and convex, the two-point compact-valued
operator `espinolaCounterexampleMap` maps $C$ into $C$ and is non-expansive on all of
`RenormedLpTwo`, and the sequence $x_n = e_{n+1} \in C$ satisfies
$\sup_{z \in T(x_n)} \|x_n - z\| \to 0$, yet $\mathrm{SFix}(T) = \emptyset$. -/
theorem espinola_hosseini_nourouzi_counterexample_characteristic_le_one :
    let C : Set RenormedLpTwo := Metric.closedBall 0 1
    let T : RenormedLpTwo → Set RenormedLpTwo := espinolaCounterexampleMap
    let x_seq : ℕ → RenormedLpTwo := espinolaCounterexampleSeq
    characteristicOfConvexity RenormedLpTwo ≤ 1 / 2 ∧
    C.Nonempty ∧ IsCompact (toWeakSpace ℝ RenormedLpTwo '' C) ∧ Convex ℝ C ∧
    Metric.IsCompactValued T ∧ IsNonemptyBoundedValued T ∧
    (∀ x ∈ C, T x ⊆ C) ∧
    (∀ x y : RenormedLpTwo, Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal ‖x - y‖) ∧
    (∀ x y : RenormedLpTwo, Metric.hausdorffDist (T x) (T y) ≤ ‖x - y‖) ∧
    (∀ n : ℕ, x_seq n ∈ C) ∧
    Filter.Tendsto (fun n ↦ sSup ((fun z ↦ ‖x_seq n - z‖) '' T (x_seq n)))
      Filter.atTop (nhds 0) ∧
    Function.strictMultivaluedFixedPoints T = ∅ := by
  dsimp only
  have hT_comp : Metric.IsCompactValued espinolaCounterexampleMap := fun x ↦ by
    unfold espinolaCounterexampleMap
    exact ⟨Set.insert_nonempty _ _, (isCompact_singleton.insert _)⟩
  have hT_bdd : IsNonemptyBoundedValued espinolaCounterexampleMap :=
    isNonemptyBoundedValued_iff.mpr fun x ↦ ⟨(hT_comp x).1, (hT_comp x).2.isBounded⟩
  have hnonexp_dist (x y : RenormedLpTwo) :
      Metric.hausdorffDist (espinolaCounterexampleMap x) (espinolaCounterexampleMap y) ≤
        ‖x - y‖ := by
    refine Metric.hausdorffDist_le_of_mem_dist (norm_nonneg (x - y)) (fun u hu ↦ ?_)
      (fun v hv ↦ ?_)
    · rcases hu with rfl | rfl
      · exact ⟨espinolaBranchOne y, by simp [espinolaCounterexampleMap], by
          rw [dist_eq_norm]; exact espinolaBranchOne_nonexpansive x y⟩
      · exact ⟨espinolaBranchTwo y, by simp [espinolaCounterexampleMap], by
          rw [dist_eq_norm]; exact espinolaBranchTwo_nonexpansive x y⟩
    · rcases hv with rfl | rfl
      · exact ⟨espinolaBranchOne x, by simp [espinolaCounterexampleMap], by
          rw [dist_eq_norm, norm_sub_rev]; exact espinolaBranchOne_nonexpansive x y⟩
      · exact ⟨espinolaBranchTwo x, by simp [espinolaCounterexampleMap], by
          rw [dist_eq_norm, norm_sub_rev]; exact espinolaBranchTwo_nonexpansive x y⟩
  have hnonexp_edist (x y : RenormedLpTwo) :
      Metric.hausdorffEDist (espinolaCounterexampleMap x) (espinolaCounterexampleMap y) ≤
        ENNReal.ofReal ‖x - y‖ := by
    rw [← ENNReal.ofReal_toReal (hT_bdd.hausdorffEDist_ne_top x y)]
    exact ENNReal.ofReal_le_ofReal (hnonexp_dist x y)
  have hseq_tail (n : ℕ) : tailProj (espinolaCounterexampleSeq n).toLp =
      (espinolaCounterexampleSeq n).toLp := by
    unfold tailProj espinolaCounterexampleSeq
    simp [lp.single_apply]
  have hseq_norm (n : ℕ) : ‖espinolaCounterexampleSeq n‖ = 1 := by
    rw [norm_renormedLpTwo_eq, hseq_tail]
    have hlp : ‖(espinolaCounterexampleSeq n).toLp‖ = 1 := by
      unfold espinolaCounterexampleSeq
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      simp
    rw [hlp, mul_one]
    exact max_eq_right renormedCoeff_le_one
  refine ⟨characteristicOfConvexity_renormedLpTwo_le_half,
    Metric.nonempty_closedBall.mpr zero_le_one,
    isCompact_toWeakSpace_closedBall_renormedLpTwo,
    convex_closedBall (0 : RenormedLpTwo) 1,
    hT_comp, hT_bdd, ?_, hnonexp_edist, hnonexp_dist, ?_, ?_, ?_⟩
  · intro x hx z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpx : ‖tailProj x.toLp‖ ≤ 1 := by
      have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      exact (norm_tailProj_le_norm x).trans hx1
    rcases hz with rfl | rfl
    · rw [norm_renormedLpTwo_eq]
      change max (renormedCoeff * ‖tailProj x.toLp‖) ‖tailProj (tailProj x.toLp)‖ ≤ 1
      rw [tailProj_tailProj]
      exact max_le ((mul_le_of_le_one_left (norm_nonneg _) renormedCoeff_le_one).trans hpx) hpx
    · rw [norm_renormedLpTwo_eq]
      change max (renormedCoeff * ‖tailProj x.toLp + espinolaPhi x • eZero‖)
        ‖tailProj (tailProj x.toLp + espinolaPhi x • eZero)‖ ≤ 1
      rw [tailProj_add_smul_eZero]
      refine max_le ?_ hpx
      have hphi_le : espinolaPhi x ≤ renormedDelta := espinolaPhi_le_delta_of_mem_closedBall hx
      have hsq : (renormedCoeff * ‖tailProj x.toLp + espinolaPhi x • eZero‖) ^ 2 ≤ 1 := by
        rw [mul_pow, norm_sq_eq_coord_sq_add_norm_tailProj_sq, tailProj_add_smul_eZero]
        have h0 : (tailProj x.toLp + espinolaPhi x • eZero) 0 = espinolaPhi x := by
          simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            tailProj_apply_zero, eZero_apply_zero, mul_one, zero_add]
        rw [h0]
        have h1 := renormedCoeff_sq_mul_delta_sq_add_one
        nlinarith [espinolaPhi_pos x, norm_nonneg (tailProj x.toLp), sq_nonneg renormedCoeff]
      nlinarith [mul_nonneg renormedCoeff_pos.le
        (norm_nonneg (tailProj x.toLp + espinolaPhi x • eZero))]
  · intro n
    rw [Metric.mem_closedBall, dist_zero_right, hseq_norm n]
  · have hsup_eq (n : ℕ) :
        sSup ((fun z ↦ ‖espinolaCounterexampleSeq n - z‖) ''
          espinolaCounterexampleMap (espinolaCounterexampleSeq n)) =
          renormedCoeff * ((renormedDelta / 2) * (1 / 2 : ℝ) ^ (n + 1)) := by
      have hb1 : espinolaBranchOne (espinolaCounterexampleSeq n) = espinolaCounterexampleSeq n := by
        ext1; exact hseq_tail n
      have hsub2 : espinolaCounterexampleSeq n - espinolaBranchTwo (espinolaCounterexampleSeq n) =
          ⟨-(espinolaPhi (espinolaCounterexampleSeq n) • eZero)⟩ := by
        ext1
        rw [toLp_sub]
        change (espinolaCounterexampleSeq n).toLp -
          (tailProj (espinolaCounterexampleSeq n).toLp +
            espinolaPhi (espinolaCounterexampleSeq n) • eZero) = _
        rw [hseq_tail n]
        abel_nf
      have hphi_n : espinolaPhi (espinolaCounterexampleSeq n) =
          (renormedDelta / 2) * (1 / 2 : ℝ) ^ (n + 1) := by
        unfold espinolaPhi
        have hlp : ‖tailProj (espinolaCounterexampleSeq n).toLp‖ = 1 := by
          rw [hseq_tail n]
          unfold espinolaCounterexampleSeq
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; simp
        rw [hlp, sub_self, max_self, zero_add]
        congr 1
        unfold espinolaTailWeight espinolaCounterexampleSeq
        rw [tsum_eq_single n]
        · simp [lp.single_apply]
        · intro k hk
          have hne : k + 1 ≠ n + 1 := Nat.succ_ne_succ_iff.mpr hk
          simp only [lp.single_apply, Pi.single_eq_of_ne hne, abs_zero, mul_zero]
      have hnorm2 : ‖espinolaCounterexampleSeq n -
          espinolaBranchTwo (espinolaCounterexampleSeq n)‖ =
          renormedCoeff * ((renormedDelta / 2) * (1 / 2 : ℝ) ^ (n + 1)) := by
        rw [hsub2, norm_renormedLpTwo_eq]
        change max (renormedCoeff * ‖-(espinolaPhi (espinolaCounterexampleSeq n) • eZero)‖)
          ‖tailProj (-(espinolaPhi (espinolaCounterexampleSeq n) • eZero))‖ = _
        have ht0 : tailProj (-(espinolaPhi (espinolaCounterexampleSeq n) • eZero)) = 0 := by
          rw [tailProj_neg, tailProj_smul]
          have : tailProj eZero = 0 := by simp [tailProj, eZero_apply_zero]
          rw [this, smul_zero, neg_zero]
        rw [ht0, norm_zero, norm_neg, norm_smul, norm_eZero, mul_one, Real.norm_eq_abs,
          abs_of_pos (espinolaPhi_pos _), hphi_n]
        exact max_eq_left (by have := renormedCoeff_pos; have := renormedDelta_pos; positivity)
      unfold espinolaCounterexampleMap
      rw [Set.image_pair, csSup_pair, hb1, sub_self, norm_zero, hnorm2, max_eq_right]
      have := renormedCoeff_pos; have := renormedDelta_pos; positivity
    simp_rw [hsup_eq]
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using (hpow.const_mul (renormedDelta / 2)).const_mul renormedCoeff
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [Function.mem_strictMultivaluedFixedPoints] at hx
    have h1 : espinolaBranchOne x ∈ ({x} : Set RenormedLpTwo) :=
      hx ▸ Set.mem_insert _ _
    have h2 : espinolaBranchTwo x ∈ ({x} : Set RenormedLpTwo) :=
      hx ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rw [Set.mem_singleton_iff] at h1 h2
    have heq : (espinolaBranchOne x).toLp 0 = (espinolaBranchTwo x).toLp 0 := by
      rw [h1, h2]
    change tailProj x.toLp 0 = (tailProj x.toLp + espinolaPhi x • eZero) 0 at heq
    simp only [tailProj_apply_zero, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, eZero_apply_zero, mul_one, zero_add] at heq
    exact ne_of_gt (espinolaPhi_pos x) heq.symm

end CharacteristicCounterexample

end Papers.arxiv_2503_00207
