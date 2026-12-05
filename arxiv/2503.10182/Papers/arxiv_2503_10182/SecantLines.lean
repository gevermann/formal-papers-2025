module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.Lines

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Secant Lines, Quadric Lines, and Exhaustive Line Classification under `VAL`

This module completes Section 4 ("The case of lines") of Shkolnikov–Petrov (`arXiv:2503.10182`):

- **Theorem 2** (`val_image_secant_line`): exact description of
  $\mathrm{VAL}(L)$ for any projective line $L \subset \mathbb{K}P^3$ intersecting $Q(\mathbb{K})$
  in two distinct points (`secantLineConePos`, `secantLineConeZero`, `tangentLineConePos`, or
  `tangentLineConeZero`).
- **Lines on the quadric** (`val_image_quadric_line`): exact description of $\mathrm{VAL}(L)$ for
  any projective line $L \subseteq Q(\mathbb{K})$ (`quadricLineCone`).
- **Exhaustive trichotomy and classification** (`projLine_quadric_trichotomy`,
  `val_image_projLine_classification`): every projective line in $\mathbb{K}P^3$ either lies in
  $Q(\mathbb{K})$ or meets $Q(\mathbb{K})$ in $1$ or $2$ points, so its `VAL` image realizes one of
  the five cone shapes.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped ComplexConjugate LinearAlgebra.Projectivization

public section

/-! ### Part 1: Complex Secant Lines and Sections -/

private theorem right_ne_zero_of_li {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0) : M₂ ≠ 0 := by
  simpa using smul_add_right_ne_zero_of_li hli 0

private theorem laurent_comb_ne_zero {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {c : K} (hc : c ≠ 0) : c • M₁ + c⁻¹ • M₂ ≠ 0 :=
  lin_comb_ne_zero hli (Or.inl hc)

private noncomputable def secantSqrt {A₀ B₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • A₀ + c₂ • B₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (x : QuadricC) (hx : x.1 ∈ spanLine2 A₀ B₀) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq
    (spanLineCoord hli hx 0 / spanLineCoord hli hx 1) (by norm_num : 0 < 2)).choose

private theorem secantSqrt_sq {A₀ B₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • A₀ + c₂ • B₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (x : QuadricC) (hx : x.1 ∈ spanLine2 A₀ B₀) :
    (secantSqrt hli x hx) ^ 2 = spanLineCoord hli hx 0 / spanLineCoord hli hx 1 :=
  (IsAlgClosed.exists_pow_nat_eq _ (by norm_num : 0 < 2)).choose_spec

private noncomputable def secantSection {A₀ B₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • A₀ + c₂ • B₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hA₀_det : A₀.det = 0) (hB₀_det : B₀.det = 0)
    (hdet_all : ∀ c : ℂ, c ≠ 0 → (c • A₀ + c⁻¹ • B₀).det = 0) :
    QuadricC → CircleBundle := fun x => by
  classical
  have hA₀_ne : A₀ ≠ 0 := left_ne_zero_of_li hli
  have hB₀_ne : B₀ ≠ 0 := right_ne_zero_of_li hli
  let p : QuadricC := ⟨Projectivization.mk ℂ A₀ hA₀_ne, (mem_quadric_mk_iff hA₀_ne).mpr hA₀_det⟩
  let q : QuadricC := ⟨Projectivization.mk ℂ B₀ hB₀_ne, (mem_quadric_mk_iff hB₀_ne).mpr hB₀_det⟩
  exact if h : x.1 ∈ spanLine2 A₀ B₀ ∧ x ≠ p ∧ x ≠ q then
    let sw := secantSqrt hli x h.1
    if hsw : sw ≠ 0 then
      circleBundleMk (sw • A₀ + sw⁻¹ • B₀) (laurent_comb_ne_zero hli hsw) (hdet_all sw hsw)
    else
      circleBundleMk A₀ hA₀_ne hA₀_det
  else
    circleBundleMk A₀ hA₀_ne hA₀_det

private theorem spanLine2_secant_section {A₀ B₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • A₀ + c₂ • B₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hA₀_det : A₀.det = 0) (hB₀_det : B₀.det = 0)
    (hdet_all : ∀ c : ℂ, c ≠ 0 → (c • A₀ + c⁻¹ • B₀).det = 0) :
    let hA₀_ne : A₀ ≠ 0 := left_ne_zero_of_li hli
    let hB₀_ne : B₀ ≠ 0 := right_ne_zero_of_li hli
    let p : QuadricC := ⟨Projectivization.mk ℂ A₀ hA₀_ne, (mem_quadric_mk_iff hA₀_ne).mpr hA₀_det⟩
    let q : QuadricC := ⟨Projectivization.mk ℂ B₀ hB₀_ne, (mem_quadric_mk_iff hB₀_ne).mpr hB₀_det⟩
    let l := spanLine2 A₀ B₀
    let σ := secantSection hli hA₀_det hB₀_det hdet_all
    IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p ≠ q ∧ p.1 ∈ l ∧ q.1 ∈ l ∧
      (∀ x : QuadricC, x.1 ∈ l → x ≠ p → x ≠ q → circleBundleProj (σ x) = x) ∧
      ∀ s : CircleBundle,
        (∃ x : QuadricC, x.1 ∈ l ∧ x ≠ p ∧ x ≠ q ∧ s = σ x) ↔
          ∃ (c : ℂ) (hc : c ≠ 0),
            s = circleBundleMk (c • A₀ + c⁻¹ • B₀)
              (laurent_comb_ne_zero hli hc) (hdet_all c hc) := by
  classical
  intro hA₀_ne hB₀_ne p q l σ
  have hpq : p ≠ q := by
    intro heq
    have hmk := congrArg Subtype.val heq
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨u, hu⟩
    rw [Units.smul_def] at hu
    exact u.ne_zero (hli (-1) (u : ℂ) (by rw [← hu, neg_one_smul, neg_add_cancel])).2
  have hdet_w : ∀ w : ℂ, (w • A₀ + B₀).det = 0 := fun w => by
    by_cases hw : w = 0
    · rw [hw, zero_smul, zero_add]; exact hB₀_det
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
      have hc0 : c ≠ 0 := fun h0 => hw (by rw [← hc, h0, zero_pow (by norm_num)])
      have heq : w • A₀ + B₀ = c • (c • A₀ + c⁻¹ • B₀) := by
        rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, ← sq, hc]
      rw [heq, Matrix.det_smul, Fintype.card_fin, hdet_all c hc0, mul_zero]
  have hsub : (l : Set CP3) ⊆ quadric ℂ :=
    (spanLine2_quadric_section hli hA₀_det hdet_w).2.1
  have hw_ne_of_ne_q : ∀ {x : QuadricC} (hx : x.1 ∈ l), x ≠ p → x ≠ q →
      spanLineCoord hli hx 0 / spanLineCoord hli hx 1 ≠ 0 := by
    intro x hx hnep hneq hw0
    have hparam := (spanLine_param_away_left hli hA₀_ne hx (fun h => hnep (Subtype.ext h))).2
    have hmk0 : Projectivization.mk ℂ
        ((spanLineCoord hli hx 0 / spanLineCoord hli hx 1) • A₀ + B₀)
        (smul_add_right_ne_zero_of_li hli _) = Projectivization.mk ℂ B₀ hB₀_ne := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul, hw0, zero_smul, zero_add]⟩
    exact hneq (Subtype.ext (hparam.symm.trans hmk0))
  have hsec : ∀ x : QuadricC, x.1 ∈ l → x ≠ p → x ≠ q → circleBundleProj (σ x) = x := by
    intro x hx hnep hneq
    dsimp only [σ, secantSection]
    split_ifs with h hsw
    · rw [circleBundleProj_mk]
      apply Subtype.ext
      dsimp only []
      have hparam :=
        (spanLine_param_away_left hli hA₀_ne h.1 (fun h1 => h.2.1 (Subtype.ext h1))).2
      refine Eq.trans ?_ hparam
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 _ (inv_ne_zero hsw), ?_⟩
      rw [Units.smul_def, Units.val_mk0, smul_add, smul_smul, ← secantSqrt_sq hli x h.1, sq,
        inv_mul_cancel_left₀ hsw]
    · have hsw_sq := secantSqrt_sq hli x h.1
      push Not at hsw
      rw [hsw, zero_pow (by norm_num)] at hsw_sq
      exact absurd hsw_sq.symm (hw_ne_of_ne_q h.1 h.2.1 h.2.2)
    · exact absurd ⟨hx, hnep, hneq⟩ h
  refine ⟨isProjLine_spanLine2 hli, hsub, hpq, spanLine2_mem_left hA₀_ne,
    spanLine2_mem_right hB₀_ne, hsec, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, hnep, hneq, rfl⟩
    dsimp only [σ, secantSection]
    split_ifs with h hsw
    · exact ⟨_, hsw, rfl⟩
    · have hsw_sq := secantSqrt_sq hli x h.1
      push Not at hsw
      rw [hsw, zero_pow (by norm_num)] at hsw_sq
      exact absurd hsw_sq.symm (hw_ne_of_ne_q h.1 h.2.1 h.2.2)
    · exact absurd ⟨hx, hnep, hneq⟩ h
  · rintro ⟨c, hc, rfl⟩
    have hne_c2 : c ^ 2 • A₀ + B₀ ≠ 0 := smul_add_right_ne_zero_of_li hli (c ^ 2)
    let x : QuadricC := ⟨Projectivization.mk ℂ (c ^ 2 • A₀ + B₀) hne_c2,
      (mem_quadric_mk_iff hne_c2).mpr (hdet_w (c ^ 2))⟩
    have hx_l : x.1 ∈ l := (mk_mem_spanLine2_iff hne_c2).mpr ⟨c ^ 2, 1, by simp⟩
    have hx_nep : x ≠ p := by
      intro heq
      have hmk := congrArg Subtype.val heq
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨u, hu⟩
      rw [Units.smul_def] at hu
      have h0 : (c ^ 2 - (u : ℂ)) • A₀ + (1 : ℂ) • B₀ = 0 := by
        rw [sub_smul, one_smul, ← sub_eq_zero.mpr hu.symm]; abel
      exact one_ne_zero (hli _ _ h0).2
    have hx_neq : x ≠ q := by
      intro heq
      have hmk := congrArg Subtype.val heq
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨u, hu⟩
      rw [Units.smul_def] at hu
      have h0 : (c ^ 2) • A₀ + ((1 : ℂ) - (u : ℂ)) • B₀ = 0 := by
        rw [sub_smul, one_smul, ← sub_eq_zero.mpr hu.symm]; abel
      exact (pow_ne_zero 2 hc) (hli _ _ h0).1
    refine ⟨x, hx_l, hx_nep, hx_neq, ?_⟩
    dsimp only [σ, secantSection]
    split_ifs with h hsw
    · have hparam :=
        (spanLine_param_away_left hli hA₀_ne h.1 (fun h1 => hx_nep (Subtype.ext h1))).2
      have hw_eq : spanLineCoord hli h.1 0 / spanLineCoord hli h.1 1 = c ^ 2 :=
        spanLine_param_unique hli hparam
      have hsw_sq : (secantSqrt hli x h.1) ^ 2 = c ^ 2 :=
        (secantSqrt_sq hli x h.1).trans hw_eq
      rw [circleBundleMk_eq_iff]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsw_sq with hpos | hneg
      · exact ⟨1, one_ne_zero, by rw [one_smul, hpos]⟩
      · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
        have hc_inv : (-c)⁻¹ = -c⁻¹ :=
          inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel₀ hc])
        have hmat : (-c) • A₀ + (-c)⁻¹ • B₀ = -(c • A₀ + c⁻¹ • B₀) := by
          ext i j
          simp only [hc_inv, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hneg, hmat, neg_one_smul, neg_neg]
    · have hsw_sq := secantSqrt_sq hli x h.1
      push Not at hsw
      rw [hsw, zero_pow (by norm_num)] at hsw_sq
      exact absurd hsw_sq.symm (hw_ne_of_ne_q h.1 h.2.1 h.2.2)
    · exact absurd ⟨hx_l, hx_nep, hx_neq⟩ h

private theorem spanLine2_secant_coamoeba {A₀ B₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • A₀ + c₂ • B₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hA₀_det : A₀.det = 0) (hB₀_det : B₀.det = 0)
    (hdet_one : ∀ c : ℂ, c ≠ 0 → (c • A₀ + c⁻¹ • B₀).det = 1) :
    let hA₀_ne : A₀ ≠ 0 := left_ne_zero_of_li hli
    let hB₀_ne : A₀ ≠ 0 → B₀ ≠ 0 := fun _ => right_ne_zero_of_li hli
    let p : QuadricC := ⟨Projectivization.mk ℂ A₀ hA₀_ne, (mem_quadric_mk_iff hA₀_ne).mpr hA₀_det⟩
    let q : QuadricC := ⟨Projectivization.mk ℂ B₀ (hB₀_ne hA₀_ne),
      (mem_quadric_mk_iff (hB₀_ne hA₀_ne)).mpr hB₀_det⟩
    let l := spanLine2 A₀ B₀
    IsProjLine ℂ l ∧ p ≠ q ∧ (l : Set CP3) ∩ quadric ℂ = {p.1, q.1} ∧
      ∀ u : PSU2,
        (∃ x : PSL2C, x.1 ∈ l ∧ u = coamoebaMap x) ↔
          ∃ (c : ℂ) (hc : c ≠ 0),
            u = coamoebaMap ⟨Projectivization.mk ℂ (c • A₀ + c⁻¹ • B₀)
              (ne_zero_of_det_one (hdet_one c hc)),
              (mem_psl2Set_mk_iff _).mpr (by rw [hdet_one c hc]; exact one_ne_zero)⟩ := by
  intro hA₀_ne hB₀_ne p q l
  have hpq : p ≠ q := by
    intro heq
    have hmk := congrArg Subtype.val heq
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨u, hu⟩
    rw [Units.smul_def] at hu
    exact u.ne_zero (hli (-1) (u : ℂ) (by rw [← hu, neg_one_smul, neg_add_cancel])).2
  have hw_det_ne : ∀ {w : ℂ}, w ≠ 0 → (w • A₀ + B₀).det ≠ 0 := by
    intro w hw
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
    have hc0 : c ≠ 0 := fun h0 => hw (by rw [← hc, h0, zero_pow (by norm_num)])
    have heq : w • A₀ + B₀ = c • (c • A₀ + c⁻¹ • B₀) := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, ← sq, hc]
    rw [heq, Matrix.det_smul, Fintype.card_fin, hdet_one c hc0, mul_one]
    exact pow_ne_zero 2 hc0
  have hinter : (l : Set CP3) ∩ quadric ℂ = {p.1, q.1} := by
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy_l, hy_q⟩
      by_cases hyp : y = p.1
      · exact Or.inl hyp
      · right
        have hparam := (spanLine_param_away_left hli hA₀_ne hy_l hyp).2
        set w := spanLineCoord hli hy_l 0 / spanLineCoord hli hy_l 1
        by_cases hw : w = 0
        · refine hparam.symm.trans ?_
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨1, by rw [one_smul, hw, zero_smul, zero_add]⟩
        · rw [← hparam, mem_quadric_mk_iff] at hy_q
          exact absurd hy_q (hw_det_ne hw)
    · rintro (rfl | rfl)
      · exact ⟨spanLine2_mem_left hA₀_ne, p.2⟩
      · exact ⟨spanLine2_mem_right (hB₀_ne hA₀_ne), q.2⟩
  refine ⟨isProjLine_spanLine2 hli, hpq, hinter, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx_l, rfl⟩
    have hx_nep : x.1 ≠ p.1 := fun heq =>
      ((mem_psl2Set_iff x.1).mp x.2) ((mem_quadric_iff x.1).mp (heq.symm ▸ p.2))
    have hx_neq : x.1 ≠ q.1 := fun heq =>
      ((mem_psl2Set_iff x.1).mp x.2) ((mem_quadric_iff x.1).mp (heq.symm ▸ q.2))
    have hparam := (spanLine_param_away_left hli hA₀_ne hx_l hx_nep).2
    set w := spanLineCoord hli hx_l 0 / spanLineCoord hli hx_l 1
    have hw : w ≠ 0 := by
      intro hw0
      apply hx_neq
      refine hparam.symm.trans ?_
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul, hw0, zero_smul, zero_add]⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
    have hc0 : c ≠ 0 := fun h0 => hw (by rw [← hc, h0, zero_pow (by norm_num)])
    refine ⟨c, hc0, ?_⟩
    congr 1
    apply Subtype.ext
    dsimp only []
    rw [← hparam, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 c hc0, ?_⟩
    rw [Units.smul_def, Units.val_mk0, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc0,
      one_smul, ← sq, hc]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨Projectivization.mk ℂ (c • A₀ + c⁻¹ • B₀) (ne_zero_of_det_one (hdet_one c hc)),
      (mem_psl2Set_mk_iff _).mpr (by rw [hdet_one c hc]; exact one_ne_zero)⟩,
      (mk_mem_spanLine2_iff _).mpr ⟨c, c⁻¹, rfl⟩, rfl⟩

/-! ### Part 2: Secant-Line Basis Normalization and Valuation Helpers -/

private theorem exists_secant_line_basis {K : Type*} [Field K] [IsAlgClosed K]
    {L : Projectivization.Subspace K (Mat2 K)} (hL : IsProjLine K L)
    {pK qK : ℙ K (Mat2 K)} (hpqK : pK ≠ qK)
    (hsec_eq : (L : Set (ℙ K (Mat2 K))) ∩ quadric K = {pK, qK}) :
    ∃ (A B : Mat2 K) (hA : A ≠ 0) (hB : B ≠ 0)
      (hdet_all : ∀ {z : K}, z ≠ 0 → (z • A + z⁻¹ • B).det = 1),
      A.det = 0 ∧ B.det = 0 ∧
      Projectivization.mk K A hA = pK ∧ Projectivization.mk K B hB = qK ∧
      (∀ u v : K, u • A + v • B = 0 → u = 0 ∧ v = 0) ∧
      (∀ x : ℙ K (Mat2 K), x ∈ L ↔
        x = pK ∨ x = qK ∨ ∃ (z : K) (hz : z ≠ 0),
          x = Projectivization.mk K (z • A + z⁻¹ • B)
            (ne_zero_of_det_one (hdet_all hz))) := by
  have hp_mem : pK ∈ (L : Set (ℙ K (Mat2 K))) ∩ quadric K := by rw [hsec_eq]; simp
  have hq_mem : qK ∈ (L : Set (ℙ K (Mat2 K))) ∩ quadric K := by rw [hsec_eq]; simp
  let A₁ : Mat2 K := pK.rep
  let B₁ : Mat2 K := qK.rep
  have hA₁_ne : A₁ ≠ 0 := pK.rep_ne_zero
  have hB₁_ne : B₁ ≠ 0 := qK.rep_ne_zero
  have hA₁_det : A₁.det = 0 := (mem_quadric_iff pK).mp hp_mem.2
  have hB₁_det : B₁.det = 0 := (mem_quadric_iff qK).mp hq_mem.2
  have hA₁_sub : A₁ ∈ L.submodule := by
    rw [Projectivization.Subspace.mem_submodule_iff L hA₁_ne, Projectivization.mk_rep]
    exact hp_mem.1
  have hB₁_sub : B₁ ∈ L.submodule := by
    rw [Projectivization.Subspace.mem_submodule_iff L hB₁_ne, Projectivization.mk_rep]
    exact hq_mem.1
  have hli₁ : ∀ u v : K, u • A₁ + v • B₁ = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hu : u = 0
    · rw [hu, zero_smul, zero_add] at huv
      exact ⟨hu, (smul_eq_zero.mp huv).resolve_right hB₁_ne⟩
    · exfalso
      have hv : v ≠ 0 := fun hv0 => by
        rw [hv0, zero_smul, add_zero] at huv
        exact hu ((smul_eq_zero.mp huv).resolve_right hA₁_ne)
      apply hpqK
      rw [← Projectivization.mk_rep pK, ← Projectivization.mk_rep qK, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-(u⁻¹ * v)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hu) hv)), ?_⟩
      have h1 : u • A₁ = (-v) • B₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left huv
      rw [Units.smul_def, Units.val_mk0]
      calc (-(u⁻¹ * v)) • B₁ = u⁻¹ • ((-v) • B₁) := by rw [smul_smul, mul_neg, neg_smul]
        _ = A₁ := by rw [← h1, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have hAB₁_ne : A₁ + B₁ ≠ 0 := by simpa using smul_add_right_ne_zero_of_li hli₁ 1
  have hAB₁_det_ne : (A₁ + B₁).det ≠ 0 := by
    intro hd0
    have hmem : Projectivization.mk K (A₁ + B₁) hAB₁_ne ∈
        (L : Set (ℙ K (Mat2 K))) ∩ quadric K :=
      ⟨(Projectivization.Subspace.mem_submodule_iff L hAB₁_ne).mp
        (L.submodule.add_mem hA₁_sub hB₁_sub), (mem_quadric_mk_iff hAB₁_ne).mpr hd0⟩
    rw [hsec_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with heqp | heqq
    · have hm := heqp.trans (Projectivization.mk_rep pK).symm
      rw [Projectivization.mk_eq_mk_iff] at hm
      rcases hm with ⟨u, hu⟩
      have hu' : (u : K) • A₁ = A₁ + B₁ := by rwa [Units.smul_def] at hu
      have h0 : ((1 : K) - (u : K)) • A₁ + (1 : K) • B₁ = 0 := by
        rw [sub_smul, one_smul, one_smul, ← sub_eq_zero.mpr hu'.symm]; abel
      exact one_ne_zero (hli₁ _ _ h0).2
    · have hm := heqq.trans (Projectivization.mk_rep qK).symm
      rw [Projectivization.mk_eq_mk_iff] at hm
      rcases hm with ⟨u, hu⟩
      have hu' : (u : K) • B₁ = A₁ + B₁ := by rwa [Units.smul_def] at hu
      have h0 : (1 : K) • A₁ + ((1 : K) - (u : K)) • B₁ = 0 := by
        rw [sub_smul, one_smul, one_smul, ← sub_eq_zero.mpr hu'.symm]; abel
      exact one_ne_zero (hli₁ _ _ h0).1
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (A₁ + B₁).det (by norm_num : 0 < 2)
  have hs₀_ne : s₀ ≠ 0 := fun h0 => hAB₁_det_ne (by rw [← hs₀, h0, zero_pow (by norm_num)])
  let A : Mat2 K := s₀⁻¹ • A₁
  let B : Mat2 K := s₀⁻¹ • B₁
  have hA_ne : A ≠ 0 := smul_ne_zero (inv_ne_zero hs₀_ne) hA₁_ne
  have hB_ne : B ≠ 0 := smul_ne_zero (inv_ne_zero hs₀_ne) hB₁_ne
  have hA_det : A.det = 0 := by rw [Matrix.det_smul, Fintype.card_fin, hA₁_det, mul_zero]
  have hB_det : B.det = 0 := by rw [Matrix.det_smul, Fintype.card_fin, hB₁_det, mul_zero]
  have hli : ∀ u v : K, u • A + v • B = 0 → u = 0 ∧ v = 0 := fun u v huv => by
    rw [smul_smul, smul_smul] at huv
    obtain ⟨hu, hv⟩ := hli₁ _ _ huv
    exact ⟨(mul_eq_zero.mp hu).resolve_right (inv_ne_zero hs₀_ne),
      (mul_eq_zero.mp hv).resolve_right (inv_ne_zero hs₀_ne)⟩
  have hdet_all : ∀ {z : K}, z ≠ 0 → (z • A + z⁻¹ • B).det = 1 := by
    intro z hz
    have hd1 : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 = 0 := by simpa [Matrix.det_fin_two] using hA₁_det
    have hd2 : B₁ 0 0 * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = 0 := by simpa [Matrix.det_fin_two] using hB₁_det
    have hd12 : (A₁ 0 0 + B₁ 0 0) * (A₁ 1 1 + B₁ 1 1) -
        (A₁ 0 1 + B₁ 0 1) * (A₁ 1 0 + B₁ 1 0) = s₀ ^ 2 := by
      simpa [Matrix.det_fin_two] using hs₀.symm
    have hbilin : (z * s₀⁻¹) * (z⁻¹ * s₀⁻¹) * s₀ ^ 2 = 1 := by
      field_simp [hz, hs₀_ne]
    simp only [A, B, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (z * s₀⁻¹) ^ 2 * hd1 + (z⁻¹ * s₀⁻¹) ^ 2 * hd2 +
      (z * s₀⁻¹) * (z⁻¹ * s₀⁻¹) * (hd12 - hd1 - hd2) + hbilin
  have hmkA : Projectivization.mk K A hA_ne = pK := by
    refine Eq.trans ?_ (Projectivization.mk_rep pK)
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 s₀⁻¹ (inv_ne_zero hs₀_ne), rfl⟩
  have hmkB : Projectivization.mk K B hB_ne = qK := by
    refine Eq.trans ?_ (Projectivization.mk_rep qK)
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 s₀⁻¹ (inv_ne_zero hs₀_ne), rfl⟩
  have hL_eq : L = spanLine2 A B :=
    spanLine2_eq_of_mem_of_isProjLine hL (L.submodule.smul_mem s₀⁻¹ hA₁_sub)
      (L.submodule.smul_mem s₀⁻¹ hB₁_sub) hli
  refine ⟨A, B, hA_ne, hB_ne, hdet_all, hA_det, hB_det, hmkA, hmkB, hli, fun x => ⟨?_, ?_⟩⟩
  · intro hxL
    rw [hL_eq] at hxL
    by_cases hxp : x = pK
    · exact Or.inl hxp
    · by_cases hxq : x = qK
      · exact Or.inr (Or.inl hxq)
      · right; right
        have hneA : x ≠ Projectivization.mk K A hA_ne := fun h => hxp (h.trans hmkA)
        have hparam := (spanLine_param_away_left hli hA_ne hxL hneA).2
        set w := spanLineCoord hli hxL 0 / spanLineCoord hli hxL 1
        have hw : w ≠ 0 := by
          intro hw0
          have hmk0 : Projectivization.mk K (w • A + B) (smul_add_right_ne_zero_of_li hli w) =
              Projectivization.mk K B hB_ne := by
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨1, by rw [one_smul, hw0, zero_smul, zero_add]⟩
          exact hxq ((hparam.symm.trans hmk0).trans hmkB)
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
        have hz0 : z ≠ 0 := fun h0 => hw (by rw [← hz, h0, zero_pow (by norm_num)])
        refine ⟨z, hz0, ?_⟩
        rw [← hparam, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 z hz0, ?_⟩
        rw [Units.smul_def, Units.val_mk0, smul_add]
        congr 1
        · rw [← mul_smul, ← sq, hz]
        · rw [← mul_smul, mul_inv_cancel₀ hz0, one_smul]
  · rintro (rfl | rfl | ⟨z, hz, rfl⟩)
    · exact hp_mem.1
    · exact hq_mem.1
    · rw [hL_eq, mk_mem_spanLine2_iff]
      exact ⟨z, z⁻¹, rfl⟩


private theorem exists_ne_pm_one_sub_inv_eq {μ : ℂ} (hμ : μ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ c - c⁻¹ = μ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((μ / 2) ^ 2 + 1) (by norm_num : 0 < 2)
  let c : ℂ := μ / 2 + s
  have hsq : c ^ 2 - μ * c - 1 = 0 := by
    have : s ^ 2 = (μ / 2) ^ 2 + 1 := hs
    dsimp [c]
    linear_combination this
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hsq; norm_num at hsq
  have hc1 : c ≠ 1 := by
    intro h1; rw [h1] at hsq; apply hμ; linear_combination -hsq
  have hcm1 : c ≠ -1 := by
    intro hm1; rw [hm1] at hsq; apply hμ; linear_combination hsq
  refine ⟨c, hc0, hc1, hcm1, ?_⟩
  field_simp [hc0]
  linear_combination hsq

private theorem topExp_and_lead_laurent {A B : Mat2 PuiseuxC}
    (hA : A ≠ 0) (hB : B ≠ 0)
    {z : PuiseuxC} (hz : z ≠ 0) :
    let α := matTopExp A
    let β := matTopExp B
    let γ₀ := (β - α) / 2
    (puiseuxTopExp z < γ₀ →
      z • A + z⁻¹ • B ≠ 0 ∧ matTopExp (z • A + z⁻¹ • B) = -puiseuxTopExp z + β ∧
        matLead (z • A + z⁻¹ • B) = (puiseuxLead z)⁻¹ • matLead B) ∧
    (γ₀ < puiseuxTopExp z →
      z • A + z⁻¹ • B ≠ 0 ∧ matTopExp (z • A + z⁻¹ • B) = puiseuxTopExp z + α ∧
        matLead (z • A + z⁻¹ • B) = puiseuxLead z • matLead A) := by
  intro α β γ₀
  have hzA : z • A ≠ 0 := smul_ne_zero hz hA
  have hzB : z⁻¹ • B ≠ 0 := smul_ne_zero (inv_ne_zero hz) hB
  have hexpA : matTopExp (z • A) = puiseuxTopExp z + α := matTopExp_smul hz hA
  have hexpB : matTopExp (z⁻¹ • B) = -puiseuxTopExp z + β := by
    rw [matTopExp_smul (inv_ne_zero hz) hB, puiseuxTopExp_inv hz]
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · have hcmp : matTopExp (z • A) < matTopExp (z⁻¹ • B) := by
      rw [hexpA, hexpB]; dsimp [γ₀] at hlt; linarith
    obtain ⟨hne, hexp, hlead⟩ := matTopExp_add_of_gt hzB (Or.inr hcmp)
    rw [add_comm] at hne hexp hlead
    rw [hexpB] at hexp
    rw [matLead_smul (inv_ne_zero hz) hB, puiseuxLead_inv hz] at hlead
    exact ⟨hne, hexp, hlead⟩
  · have hcmp : matTopExp (z⁻¹ • B) < matTopExp (z • A) := by
      rw [hexpA, hexpB]; dsimp [γ₀] at hgt; linarith
    obtain ⟨hne, hexp, hlead⟩ := matTopExp_add_of_gt hzA (Or.inr hcmp)
    rw [hexpA] at hexp
    rw [matLead_smul hz hA] at hlead
    exact ⟨hne, hexp, hlead⟩

/-! ### Part 3: Secant Lines Without Leading Cancellation -/

private theorem val_secant_indep_leads
    {L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)}
    {pK qK : KP3}
    {A B : Mat2 PuiseuxC} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdet_all : ∀ {z : PuiseuxC}, z ≠ 0 → (z • A + z⁻¹ • B).det = 1)
    (hA_det : A.det = 0) (hB_det : B.det = 0)
    (hmkA : Projectivization.mk PuiseuxC A hA = pK)
    (hmkB : Projectivization.mk PuiseuxC B hB = qK)
    (hparamL : ∀ x : KP3, x ∈ L ↔
      x = pK ∨ x = qK ∨ ∃ (z : PuiseuxC) (hz : z ≠ 0),
        x = Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
          (ne_zero_of_det_one (hdet_all hz)))
    (hli_lead : ∀ c₁ c₂ : ℂ, c₁ • matLead A + c₂ • matLead B = 0 → c₁ = 0 ∧ c₂ = 0) :
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p q : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p ≠ q ∧ p.1 ∈ l ∧ q.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → x ≠ q → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = secantLineConePos r hr l p q σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p q : QuadricC),
      IsProjLine ℂ l ∧ p ≠ q ∧ (l : Set CP3) ∩ quadric ℂ = {p.1, q.1} ∧
        VAL '' (L : Set KP3) = secantLineConeZero l p q) := by
  set α := matTopExp A
  set β := matTopExp B
  set γ₀ : ℚ := (β - α) / 2
  set r : ℚ := (α + β) / 2
  set A₀ := matLead A
  set B₀ := matLead B
  have hA₀_ne : A₀ ≠ 0 := matLead_ne_zero hA
  have hB₀_ne : B₀ ≠ 0 := matLead_ne_zero hB
  have hA₀_det : A₀.det = 0 := det_matLead_of_det_zero hA hA_det
  have hB₀_det : B₀.det = 0 := det_matLead_of_det_zero hB hB_det
  let p : QuadricC := ⟨Projectivization.mk ℂ A₀ hA₀_ne, (mem_quadric_mk_iff hA₀_ne).mpr hA₀_det⟩
  let q : QuadricC := ⟨Projectivization.mk ℂ B₀ hB₀_ne, (mem_quadric_mk_iff hB₀_ne).mpr hB₀_det⟩
  have hbreak : ∀ {z : PuiseuxC} (hz : z ≠ 0), puiseuxTopExp z = γ₀ →
      matTopExp (z • A + z⁻¹ • B) = r ∧
        matLead (z • A + z⁻¹ • B) = puiseuxLead z • A₀ + (puiseuxLead z)⁻¹ • B₀ := by
    intro z hz hγ
    have hzA : z • A ≠ 0 := smul_ne_zero hz hA
    have hzB : z⁻¹ • B ≠ 0 := smul_ne_zero (inv_ne_zero hz) hB
    have hexpA : matTopExp (z • A) = r := by
      rw [matTopExp_smul hz hA, hγ]; dsimp [γ₀, r]; ring
    have hexpB : matTopExp (z⁻¹ • B) = r := by
      rw [matTopExp_smul (inv_ne_zero hz) hB, puiseuxTopExp_inv hz, hγ]; dsimp [γ₀, r]; ring
    have hleadA : matLead (z • A) = puiseuxLead z • A₀ := matLead_smul hz hA
    have hleadB : matLead (z⁻¹ • B) = (puiseuxLead z)⁻¹ • B₀ := by
      rw [matLead_smul (inv_ne_zero hz) hB, puiseuxLead_inv hz]
    have hsum_ne : matLead (z • A) + matLead (z⁻¹ • B) ≠ 0 := by
      rw [hleadA, hleadB]; exact laurent_comb_ne_zero hli_lead (puiseuxLead_ne_zero hz)
    obtain ⟨_, hexp, hlead⟩ := matTopExp_add_of_eq hzA hzB hexpA hexpB hsum_ne
    rw [hleadA, hleadB] at hlead
    exact ⟨hexp, hlead⟩
  have hr_nonneg : 0 ≤ r := by
    have hz := puiseuxT_ne_zero γ₀
    obtain ⟨hexp, _⟩ := hbreak hz (puiseuxTopExp_puiseuxT γ₀)
    exact hexp ▸ matTopExp_nonneg_of_det_one (hdet_all hz)
  by_cases hr : 0 < r
  · left
    have hdet_c : ∀ c : ℂ, c ≠ 0 → (c • A₀ + c⁻¹ • B₀).det = 0 := fun c hc => by
      let z := monomPuiseux c γ₀
      have hz : z ≠ 0 := monomPuiseux_ne_zero hc γ₀
      obtain ⟨hexp, hlead⟩ := hbreak hz (puiseuxTopExp_monomPuiseux hc γ₀)
      rw [puiseuxLead_monomPuiseux] at hlead
      have hd := det_matLead_of_det_one_of_topExp_pos (hdet_all hz) (hexp ▸ hr)
      rwa [hlead] at hd
    obtain ⟨hl_line, hl_sub, hpq, hp_l, hq_l, hσ_sec, hσ_iff⟩ :=
      spanLine2_secant_section hli_lead hA₀_det hB₀_det hdet_c
    refine ⟨r, hr, spanLine2 A₀ B₀, p, q, secantSection hli_lead hA₀_det hB₀_det hdet_c,
      hl_line, hl_sub, hpq, hp_l, hq_l, hσ_sec, ?_⟩
    ext w
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      rcases (hparamL x).mp hxL with rfl | rfl | ⟨z, hz, rfl⟩
      · right; right; left; rw [← hmkA, VAL_mk_of_det_zero hA hA_det]
      · right; right; right; rw [← hmkB, VAL_mk_of_det_zero hB hB_det]
      · rcases lt_trichotomy (puiseuxTopExp z) γ₀ with hlt | heq | hgt
        · right; left
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).1 hlt
          have hq' : r < -puiseuxTopExp z + β := by dsimp [γ₀, r] at hlt ⊢; linarith
          have hpos' : 0 < -puiseuxTopExp z + β := lt_trans hr hq'
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (hexp ▸ hpos')]
          refine ⟨-puiseuxTopExp z + β, hq',
            circleBundleMk (matLead (z • A + z⁻¹ • B))
              (matLead_ne_zero (ne_zero_of_det_one (hdet_all hz)))
              (det_matLead_of_det_one_of_topExp_pos (hdet_all hz) (hexp ▸ hpos')),
            Or.inr ?_, ?_⟩
          · rw [circleBundleProj_mk]
            apply Subtype.ext; dsimp only []; rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 (puiseuxLead z)⁻¹ (inv_ne_zero (puiseuxLead_ne_zero hz)), hlead.symm⟩
          · congr 1; exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
        · left
          obtain ⟨hexp, hlead⟩ := hbreak hz heq
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (hexp ▸ hr)]
          set c := puiseuxLead z
          have hc : c ≠ 0 := puiseuxLead_ne_zero hz
          obtain ⟨x₀, hx₀_l, hx₀_p, hx₀_q, hx₀_σ⟩ := (hσ_iff
            (circleBundleMk (c • A₀ + c⁻¹ • B₀) (laurent_comb_ne_zero hli_lead hc)
              (hdet_c c hc))).mpr ⟨c, hc, rfl⟩
          refine ⟨x₀, hx₀_l, hx₀_p, hx₀_q, ?_⟩
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
          · rw [← hx₀_σ, circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
        · right; left
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).2 hgt
          have hq' : r < puiseuxTopExp z + α := by dsimp [γ₀, r] at hgt ⊢; linarith
          have hpos' : 0 < puiseuxTopExp z + α := lt_trans hr hq'
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (hexp ▸ hpos')]
          refine ⟨puiseuxTopExp z + α, hq',
            circleBundleMk (matLead (z • A + z⁻¹ • B))
              (matLead_ne_zero (ne_zero_of_det_one (hdet_all hz)))
              (det_matLead_of_det_one_of_topExp_pos (hdet_all hz) (hexp ▸ hpos')),
            Or.inl ?_, ?_⟩
          · rw [circleBundleProj_mk]
            apply Subtype.ext; dsimp only []; rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 (puiseuxLead z) (puiseuxLead_ne_zero hz), hlead.symm⟩
          · congr 1; exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
    · rintro (⟨x, hx_l, hx_p, hx_q, rfl⟩ | ⟨q', hq', s, hs_pq, rfl⟩ | rfl | rfl)
      · obtain ⟨c, hc, hσ_eq⟩ := (hσ_iff _).mp ⟨x, hx_l, hx_p, hx_q, rfl⟩
        let z := monomPuiseux c γ₀
        have hz : z ≠ 0 := monomPuiseux_ne_zero hc γ₀
        obtain ⟨hexp, hlead⟩ := hbreak hz (puiseuxTopExp_monomPuiseux hc γ₀)
        refine ⟨Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
          (ne_zero_of_det_one (hdet_all hz)),
          (hparamL _).mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)), ?_⟩
        rw [VAL_mk_of_det_one_pos (hdet_all hz) (hexp ▸ hr), hσ_eq]
        congr 1
        · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
        · rw [circleBundleMk_eq_iff]
          exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
      · rcases hs_pq with hsp | hsq
        · obtain ⟨c, hc, rfl⟩ := (circleBundleProj_eq_mk_iff hA₀_ne hA₀_det).mp hsp
          let z := monomPuiseux c (q' - α)
          have hz : z ≠ 0 := monomPuiseux_ne_zero hc (q' - α)
          have hgt : γ₀ < puiseuxTopExp z := by
            rw [puiseuxTopExp_monomPuiseux hc]; dsimp [γ₀, r] at hq' ⊢; linarith
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).2 hgt
          have hexp_eq : puiseuxTopExp z + α = q' := by rw [puiseuxTopExp_monomPuiseux hc]; ring
          have hpos' : 0 < q' := lt_trans hr hq'
          refine ⟨Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
            (ne_zero_of_det_one (hdet_all hz)),
            (hparamL _).mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)), ?_⟩
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (by rw [hexp, hexp_eq]; exact hpos')]
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) (hexp.trans hexp_eq))
          · rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
        · obtain ⟨c, hc, rfl⟩ := (circleBundleProj_eq_mk_iff hB₀_ne hB₀_det).mp hsq
          let z := monomPuiseux c⁻¹ (β - q')
          have hz : z ≠ 0 := monomPuiseux_ne_zero (inv_ne_zero hc) (β - q')
          have hlt : puiseuxTopExp z < γ₀ := by
            rw [puiseuxTopExp_monomPuiseux (inv_ne_zero hc)]; dsimp [γ₀, r] at hq' ⊢; linarith
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).1 hlt
          have hexp_eq : -puiseuxTopExp z + β = q' := by
            rw [puiseuxTopExp_monomPuiseux (inv_ne_zero hc)]; ring
          have hpos' : 0 < q' := lt_trans hr hq'
          refine ⟨Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
            (ne_zero_of_det_one (hdet_all hz)),
            (hparamL _).mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)), ?_⟩
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (by rw [hexp, hexp_eq]; exact hpos')]
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) (hexp.trans hexp_eq))
          · rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux, inv_inv]⟩
      · exact ⟨pK, (hparamL pK).mpr (Or.inl rfl),
          by rw [← hmkA, VAL_mk_of_det_zero hA hA_det]⟩
      · exact ⟨qK, (hparamL qK).mpr (Or.inr (Or.inl rfl)),
          by rw [← hmkB, VAL_mk_of_det_zero hB hB_det]⟩
  · right
    have hr0 : r = 0 := le_antisymm (le_of_not_gt hr) hr_nonneg
    have hdet_c : ∀ c : ℂ, c ≠ 0 → (c • A₀ + c⁻¹ • B₀).det = 1 := fun c hc => by
      let z := monomPuiseux c γ₀
      have hz : z ≠ 0 := monomPuiseux_ne_zero hc γ₀
      obtain ⟨hexp, hlead⟩ := hbreak hz (puiseuxTopExp_monomPuiseux hc γ₀)
      rw [puiseuxLead_monomPuiseux] at hlead
      have hd := det_matLead_of_det_one_of_topExp_zero (hdet_all hz) (hexp.trans hr0)
      rwa [hlead] at hd
    obtain ⟨hl_line, hpq, hl_inter, hcoam_iff⟩ :=
      spanLine2_secant_coamoeba hli_lead hA₀_det hB₀_det hdet_c
    refine ⟨spanLine2 A₀ B₀, p, q, hl_line, hpq, hl_inter, ?_⟩
    ext w
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      rcases (hparamL x).mp hxL with rfl | rfl | ⟨z, hz, rfl⟩
      · right; right; left; rw [← hmkA, VAL_mk_of_det_zero hA hA_det]
      · right; right; right; rw [← hmkB, VAL_mk_of_det_zero hB hB_det]
      · rcases lt_trichotomy (puiseuxTopExp z) γ₀ with hlt | heq | hgt
        · right; left
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).1 hlt
          have hpos' : 0 < -puiseuxTopExp z + β := by
            have : r < -puiseuxTopExp z + β := by dsimp [γ₀, r] at hlt ⊢; linarith
            exact hr0 ▸ this
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (hexp ▸ hpos')]
          refine ⟨-puiseuxTopExp z + β, hpos',
            circleBundleMk (matLead (z • A + z⁻¹ • B))
              (matLead_ne_zero (ne_zero_of_det_one (hdet_all hz)))
              (det_matLead_of_det_one_of_topExp_pos (hdet_all hz) (hexp ▸ hpos')),
            Or.inr ?_, ?_⟩
          · rw [circleBundleProj_mk]
            apply Subtype.ext; dsimp only []; rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 (puiseuxLead z)⁻¹ (inv_ne_zero (puiseuxLead_ne_zero hz)), hlead.symm⟩
          · congr 1; exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
        · left
          obtain ⟨hexp, hlead⟩ := hbreak hz heq
          rw [VAL_mk_of_det_one_zero (hdet_all hz) (hexp.trans hr0)]
          set c := puiseuxLead z
          have hc : c ≠ 0 := puiseuxLead_ne_zero hz
          obtain ⟨x₀, hx₀_l, hx₀_eq⟩ := (hcoam_iff _).mpr ⟨c, hc, rfl⟩
          refine ⟨x₀, hx₀_l, ?_⟩
          congr 1
          rw [← hx₀_eq]
          congr 1
          apply Subtype.ext
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨1, by rw [one_smul, hlead]⟩
        · right; left
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).2 hgt
          have hpos' : 0 < puiseuxTopExp z + α := by
            have : r < puiseuxTopExp z + α := by dsimp [γ₀, r] at hgt ⊢; linarith
            exact hr0 ▸ this
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (hexp ▸ hpos')]
          refine ⟨puiseuxTopExp z + α, hpos',
            circleBundleMk (matLead (z • A + z⁻¹ • B))
              (matLead_ne_zero (ne_zero_of_det_one (hdet_all hz)))
              (det_matLead_of_det_one_of_topExp_pos (hdet_all hz) (hexp ▸ hpos')),
            Or.inl ?_, ?_⟩
          · rw [circleBundleProj_mk]
            apply Subtype.ext; dsimp only []; rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 (puiseuxLead z) (puiseuxLead_ne_zero hz), hlead.symm⟩
          · congr 1; exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
    · rintro (⟨x, hx_l, rfl⟩ | ⟨q', hq', s, hs_pq, rfl⟩ | rfl | rfl)
      · obtain ⟨c, hc, hcoam_eq⟩ := (hcoam_iff _).mp ⟨x, hx_l, rfl⟩
        let z := monomPuiseux c γ₀
        have hz : z ≠ 0 := monomPuiseux_ne_zero hc γ₀
        obtain ⟨hexp, hlead⟩ := hbreak hz (puiseuxTopExp_monomPuiseux hc γ₀)
        refine ⟨Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
          (ne_zero_of_det_one (hdet_all hz)),
          (hparamL _).mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)), ?_⟩
        rw [VAL_mk_of_det_one_zero (hdet_all hz) (hexp.trans hr0), hcoam_eq]
        congr 2
        apply Subtype.ext
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨1, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
      · rcases hs_pq with hsp | hsq
        · obtain ⟨c, hc, rfl⟩ := (circleBundleProj_eq_mk_iff hA₀_ne hA₀_det).mp hsp
          let z := monomPuiseux c (q' - α)
          have hz : z ≠ 0 := monomPuiseux_ne_zero hc (q' - α)
          have hgt : γ₀ < puiseuxTopExp z := by
            rw [puiseuxTopExp_monomPuiseux hc]; dsimp [γ₀, r] at hr0 ⊢; linarith
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).2 hgt
          have hexp_eq : puiseuxTopExp z + α = q' := by rw [puiseuxTopExp_monomPuiseux hc]; ring
          refine ⟨Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
            (ne_zero_of_det_one (hdet_all hz)),
            (hparamL _).mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)), ?_⟩
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (by rw [hexp, hexp_eq]; exact hq')]
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) (hexp.trans hexp_eq))
          · rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
        · obtain ⟨c, hc, rfl⟩ := (circleBundleProj_eq_mk_iff hB₀_ne hB₀_det).mp hsq
          let z := monomPuiseux c⁻¹ (β - q')
          have hz : z ≠ 0 := monomPuiseux_ne_zero (inv_ne_zero hc) (β - q')
          have hlt : puiseuxTopExp z < γ₀ := by
            rw [puiseuxTopExp_monomPuiseux (inv_ne_zero hc)]; dsimp [γ₀, r] at hr0 ⊢; linarith
          obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA hB hz).1 hlt
          have hexp_eq : -puiseuxTopExp z + β = q' := by
            rw [puiseuxTopExp_monomPuiseux (inv_ne_zero hc)]; ring
          refine ⟨Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
            (ne_zero_of_det_one (hdet_all hz)),
            (hparamL _).mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)), ?_⟩
          rw [VAL_mk_of_det_one_pos (hdet_all hz) (by rw [hexp, hexp_eq]; exact hq')]
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) (hexp.trans hexp_eq))
          · rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux, inv_inv]⟩
      · exact ⟨pK, (hparamL pK).mpr (Or.inl rfl),
          by rw [← hmkA, VAL_mk_of_det_zero hA hA_det]⟩
      · exact ⟨qK, (hparamL qK).mpr (Or.inr (Or.inl rfl)),
          by rw [← hmkB, VAL_mk_of_det_zero hB hB_det]⟩

/-! ### Part 4: Secant Lines With Proportional Leading Terms and Theorem 2 -/

private theorem puiseuxTopExp_add_lt_of_cancel {x y : PuiseuxC} {m : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hmx : puiseuxTopExp x = m) (hmy : puiseuxTopExp y = m)
    (hcancel : puiseuxLead x + puiseuxLead y = 0) (hxy : x + y ≠ 0) :
    puiseuxTopExp (x + y) < m := by
  have hord_of : ∀ {z : PuiseuxC}, z ≠ 0 → puiseuxTopExp z = m →
      ((-m : ℚ) : WithTop ℚ) ≤ (z : HahnSeries ℚ ℂ).orderTop := by
    intro z hz hmz
    have hzc : (z : HahnSeries ℚ ℂ) ≠ 0 := by simpa [ZeroMemClass.coe_eq_zero] using hz
    have hlc : (z : HahnSeries ℚ ℂ).coeff (z : HahnSeries ℚ ℂ).order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hzc
    have h := HahnSeries.orderTop_le_of_coeff_ne_zero hlc
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hzc)
    have hcu : (z : HahnSeries ℚ ℂ).coeff u ≠ 0 := fun h0 =>
      HahnSeries.orderTop_ne_of_coeff_eq_zero h0 hu.symm
    have h1 : u = (z : HahnSeries ℚ ℂ).order :=
      le_antisymm (WithTop.coe_le_coe.mp (hu ▸ h)) (HahnSeries.order_le_of_coeff_ne_zero hcu)
    have hm_ord : (z : HahnSeries ℚ ℂ).order = -m := by rw [puiseuxTopExp_def] at hmz; linarith
    rw [← hu, h1, hm_ord]
  have hge : ((-m : ℚ) : WithTop ℚ) ≤ ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).orderTop := by
    rw [AddMemClass.coe_add]
    exact le_trans (le_min (hord_of hx hmx) (hord_of hy hmy))
      HahnSeries.min_orderTop_le_orderTop_add
  have hc0 : ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).coeff (-m) = 0 := by
    rw [AddMemClass.coe_add, HahnSeries.coeff_add, ← hmx, ← puiseuxLead_def, hmx,
      ← hmy, ← puiseuxLead_def, hcancel]
  have hlt : ((-m : ℚ) : WithTop ℚ) < ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).orderTop :=
    lt_of_le_of_ne hge (HahnSeries.orderTop_ne_of_coeff_eq_zero hc0).symm
  have hc_xy : ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).coeff
      ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (ZeroMemClass.coe_eq_zero.not.mpr hxy)
  have hle_ord := HahnSeries.orderTop_le_of_coeff_ne_zero hc_xy
  have hlt' : -m < ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).order :=
    WithTop.coe_lt_coe.mp (lt_of_lt_of_le hlt hle_ord)
  rw [puiseuxTopExp_def]; linarith

private theorem laurent_eq_sc_decomp {K : Type*} [Field K] [CharZero K]
    (A' B' : Mat2 K) (w : K) :
    w • A' + w⁻¹ • B' =
      (w - w⁻¹) • ((2 : K)⁻¹ • (A' - B')) +
        ((2 : K)⁻¹ * (w + w⁻¹)) • (A' + B') := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [h2]
  ring

private theorem near_one_sc_identities {K : Type*} [Field K] [CharZero K]
    {w : K} (hw : w ≠ 0) :
    let ε := w - 1
    w - w⁻¹ = ε * (2 + ε) * w⁻¹ ∧
      (2 : K)⁻¹ * (w + w⁻¹) = 1 + (2 : K)⁻¹ * ε ^ 2 * w⁻¹ := by
  intro ε
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · dsimp [ε]; field_simp [hw, h2]; ring
  · dsimp [ε]; field_simp [hw, h2]; ring

private theorem near_one_sc_valuation {w : PuiseuxC}
    (hw : w ≠ 0) (hw_exp : puiseuxTopExp w = 0) (hw_lead : puiseuxLead w = 1) :
    let c := (2 : PuiseuxC)⁻¹ * (w + w⁻¹)
    let s := w - w⁻¹
    c ≠ 0 ∧ puiseuxTopExp c = 0 ∧ puiseuxLead c = 1 ∧
      (w = 1 ∧ s = 0 ∨
        w ≠ 1 ∧ s ≠ 0 ∧ puiseuxTopExp s = puiseuxTopExp (w - 1) ∧
          puiseuxTopExp (w - 1) < 0 ∧ puiseuxLead s = 2 * puiseuxLead (w - 1)) := by
  intro c s
  have h1_lead : puiseuxLead (1 : PuiseuxC) = 1 := by
    rw [show (1 : PuiseuxC) = algebraMap ℂ PuiseuxC 1 by simp, puiseuxLead_algebraMap]
  have hm1_ne : (-1 : PuiseuxC) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_exp : puiseuxTopExp (-1 : PuiseuxC) = 0 := by
    rw [show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp, puiseuxTopExp_algebraMap]
  have hm1_lead : puiseuxLead (-1 : PuiseuxC) = -1 := by
    rw [show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp, puiseuxLead_algebraMap]
  have h2_ne : (2 : PuiseuxC) ≠ 0 := two_ne_zero
  have h2_map : (2 : PuiseuxC) = algebraMap ℂ PuiseuxC 2 :=
    (map_ofNat (algebraMap ℂ PuiseuxC) 2).symm
  have h2_exp : puiseuxTopExp (2 : PuiseuxC) = 0 := by
    rw [h2_map, puiseuxTopExp_algebraMap]
  have h2_lead : puiseuxLead (2 : PuiseuxC) = 2 := by
    rw [h2_map, puiseuxLead_algebraMap]
  obtain ⟨hs_id, hc_id⟩ := near_one_sc_identities hw
  by_cases hw1 : w = 1
  · have hs0 : s = 0 := by dsimp [s]; rw [hw1, inv_one, sub_self]
    have hc1 : c = 1 := by dsimp [c]; rw [hw1, inv_one]; norm_num
    exact ⟨hc1 ▸ one_ne_zero, hc1 ▸ puiseuxTopExp_one, hc1 ▸ h1_lead, Or.inl ⟨hw1, hs0⟩⟩
  · set ε := w - 1
    have hε_ne : ε ≠ 0 := sub_ne_zero.mpr hw1
    have hε_lt : puiseuxTopExp ε < 0 := by
      have hsub : ε = w + (-1 : PuiseuxC) := sub_eq_add_neg w 1
      rw [hsub]
      exact puiseuxTopExp_add_lt_of_cancel hw hm1_ne hw_exp hm1_exp
        (by rw [hw_lead, hm1_lead, add_neg_cancel]) (hsub ▸ hε_ne)
    have hterm_ne : (2 : PuiseuxC)⁻¹ * ε ^ 2 * w⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero h2_ne) (pow_ne_zero 2 hε_ne)) (inv_ne_zero hw)
    have hterm_lt :
        puiseuxTopExp ((2 : PuiseuxC)⁻¹ * ε ^ 2 * w⁻¹) < puiseuxTopExp (1 : PuiseuxC) := by
      rw [puiseuxTopExp_mul
          (mul_ne_zero (inv_ne_zero h2_ne) (pow_ne_zero 2 hε_ne)) (inv_ne_zero hw),
        puiseuxTopExp_mul (inv_ne_zero h2_ne) (pow_ne_zero 2 hε_ne),
        puiseuxTopExp_inv h2_ne, h2_exp, sq, puiseuxTopExp_mul hε_ne hε_ne,
        puiseuxTopExp_inv hw, hw_exp, puiseuxTopExp_one]
      linarith
    obtain ⟨hc_ne, hc_exp, hc_lead⟩ :=
      puiseuxTopExp_add_of_gt (x := (1 : PuiseuxC)) one_ne_zero (Or.inr hterm_lt)
    rw [puiseuxTopExp_one] at hc_exp
    rw [h1_lead] at hc_lead
    have hc_eq : c = 1 + (2 : PuiseuxC)⁻¹ * ε ^ 2 * w⁻¹ := hc_id
    obtain ⟨h2ε_ne, h2ε_exp, h2ε_lead⟩ :=
      puiseuxTopExp_add_of_gt h2_ne (Or.inr (h2_exp.symm ▸ hε_lt))
    rw [h2_exp] at h2ε_exp
    rw [h2_lead] at h2ε_lead
    have hs_eq : s = ε * (2 + ε) * w⁻¹ := hs_id
    have hs_ne : s ≠ 0 := by
      rw [hs_eq]; exact mul_ne_zero (mul_ne_zero hε_ne h2ε_ne) (inv_ne_zero hw)
    have hs_exp : puiseuxTopExp s = puiseuxTopExp ε := by
      rw [hs_eq, puiseuxTopExp_mul (mul_ne_zero hε_ne h2ε_ne) (inv_ne_zero hw),
        puiseuxTopExp_mul hε_ne h2ε_ne, h2ε_exp, puiseuxTopExp_inv hw, hw_exp]
      ring
    have hs_lead : puiseuxLead s = 2 * puiseuxLead ε := by
      rw [hs_eq, puiseuxLead_mul, puiseuxLead_mul, h2ε_lead, puiseuxLead_inv hw, hw_lead,
        inv_one, mul_one, mul_comm]
    exact ⟨hc_eq ▸ hc_ne, hc_eq ▸ hc_exp, hc_eq ▸ hc_lead,
      Or.inr ⟨hw1, hs_ne, hs_exp, hε_lt, hs_lead⟩⟩

private theorem laurent_nm_characterization
    {A' B' : Mat2 PuiseuxC} (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hdet' : ∀ {w : PuiseuxC}, w ≠ 0 → (w • A' + w⁻¹ • B').det = 1)
    {r : ℚ} (hexpA' : matTopExp A' = r) (hexpB' : matTopExp B' = r)
    (hleadB' : matLead B' = -matLead A')
    {N₀ M₀ : Mat2 PuiseuxC} (hN₀_def : N₀ = (2 : PuiseuxC)⁻¹ • (A' - B'))
    (hM₀_def : M₀ = A' + B')
    (hN₀_ne : N₀ ≠ 0) (hM₀_ne : M₀ ≠ 0)
    (hexpN₀ : matTopExp N₀ = r) (hleadN₀ : matLead N₀ = matLead A')
    {r₁ : ℚ} (hexpM₀ : matTopExp M₀ = r₁) (hr₁_lt : r₁ < r)
    (hli_NM : ∀ c₁ c₂ : ℂ, c₁ • matLead N₀ + c₂ • matLead M₀ = 0 → c₁ = 0 ∧ c₂ = 0) :
    let E₀ := matLead N₀
    let F₀ := matLead M₀
    (∀ {w : PuiseuxC} (hw : w ≠ 0),
      ∃ (w' : PuiseuxC) (hw' : w' ≠ 0),
        Projectivization.mk PuiseuxC (w • A' + w⁻¹ • B')
          (ne_zero_of_det_one (hdet' hw)) =
        Projectivization.mk PuiseuxC (w' • A' + (w')⁻¹ • B')
          (ne_zero_of_det_one (hdet' hw')) ∧
        ((r₁ < matTopExp (w' • A' + (w')⁻¹ • B') ∧
            ∃ μ : ℂ, μ ≠ 0 ∧ matLead (w' • A' + (w')⁻¹ • B') = μ • E₀) ∨
          (matTopExp (w' • A' + (w')⁻¹ • B') = r₁ ∧
            ∃ μ : ℂ, matLead (w' • A' + (w')⁻¹ • B') = μ • E₀ + F₀))) ∧
    (∀ μ : ℂ, ∃ (w : PuiseuxC) (_ : w ≠ 0),
      matTopExp (w • A' + w⁻¹ • B') = r₁ ∧
        matLead (w • A' + w⁻¹ • B') = μ • E₀ + F₀) ∧
    (∀ (q' : ℚ), r₁ < q' → ∀ {μ : ℂ}, μ ≠ 0 →
      ∃ (w : PuiseuxC) (_ : w ≠ 0),
        matTopExp (w • A' + w⁻¹ • B') = q' ∧
          matLead (w • A' + w⁻¹ • B') = μ • E₀) := by
  intro E₀ F₀
  have h2_ne : (2 : PuiseuxC) ≠ 0 := two_ne_zero
  have h2_exp : puiseuxTopExp (2 : PuiseuxC) = 0 := by
    rw [(map_ofNat (algebraMap ℂ PuiseuxC) 2).symm, puiseuxTopExp_algebraMap]
  have hdecomp : ∀ w : PuiseuxC,
      w • A' + w⁻¹ • B' = (w - w⁻¹) • N₀ + ((2 : PuiseuxC)⁻¹ * (w + w⁻¹)) • M₀ := fun w => by
    rw [hN₀_def, hM₀_def]; exact laurent_eq_sc_decomp A' B' w
  have hnear1 : ∀ {w : PuiseuxC} (hw : w ≠ 0),
      puiseuxTopExp w = 0 → puiseuxLead w = 1 →
        (r₁ < matTopExp (w • A' + w⁻¹ • B') ∧
            ∃ μ : ℂ, μ ≠ 0 ∧ matLead (w • A' + w⁻¹ • B') = μ • E₀) ∨
          (matTopExp (w • A' + w⁻¹ • B') = r₁ ∧
            ∃ μ : ℂ, matLead (w • A' + w⁻¹ • B') = μ • E₀ + F₀) := by
    intro w hw hw_exp hw_lead
    obtain ⟨hc_ne, hc_exp, hc_lead, hcases⟩ := near_one_sc_valuation hw hw_exp hw_lead
    have hsc := topExp_and_lead_sc hN₀_ne hM₀_ne hli_NM (s := w - w⁻¹)
      (c := (2 : PuiseuxC)⁻¹ * (w + w⁻¹)) hc_ne hc_exp hc_lead
    rw [hdecomp w]
    rcases hcases with ⟨_, hs0⟩ | ⟨_, hs_ne, _, _, _⟩
    · right
      obtain ⟨_, hexp, hlead⟩ := hsc.1 (Or.inl hs0)
      rw [hexpM₀] at hexp
      exact ⟨hexp, 0, hlead⟩
    · rcases lt_trichotomy (puiseuxTopExp (w - w⁻¹) + r) r₁ with hlt | heq | hgt
      · right
        obtain ⟨_, hexp, hlead⟩ := hsc.1 (Or.inr (hexpN₀.symm ▸ hexpM₀.symm ▸ hlt))
        rw [hexpM₀] at hexp
        exact ⟨hexp, 0, hlead⟩
      · right
        obtain ⟨_, hexp, hlead⟩ := hsc.2.1 hs_ne (hexpN₀.symm ▸ hexpM₀.symm ▸ heq)
        rw [hexpM₀] at hexp
        exact ⟨hexp, puiseuxLead (w - w⁻¹), hlead⟩
      · left
        obtain ⟨_, hexp, hlead⟩ := hsc.2.2 hs_ne (hexpN₀.symm ▸ hexpM₀.symm ▸ hgt)
        rw [hexpN₀] at hexp
        exact ⟨hexp ▸ hgt, puiseuxLead (w - w⁻¹), puiseuxLead_ne_zero hs_ne, hlead⟩
  have haway_pm1 : ∀ {w : PuiseuxC} (hw : w ≠ 0),
      puiseuxTopExp w = 0 → puiseuxLead w ≠ 1 → puiseuxLead w ≠ -1 →
        puiseuxLead w - (puiseuxLead w)⁻¹ ≠ 0 ∧
          matTopExp (w • A' + w⁻¹ • B') = r ∧
            matLead (w • A' + w⁻¹ • B') = (puiseuxLead w - (puiseuxLead w)⁻¹) • E₀ := by
    intro w hw hw_exp hw1 hwm1
    set w₀ := puiseuxLead w
    have hw₀_ne : w₀ ≠ 0 := puiseuxLead_ne_zero hw
    have hdiff_ne : w₀ - w₀⁻¹ ≠ 0 := by
      intro h0
      have hsq1 : w₀ ^ 2 = 1 := by
        have h1 : w₀ = w₀⁻¹ := sub_eq_zero.mp h0
        calc w₀ ^ 2 = w₀ * w₀ := sq w₀
          _ = w₀⁻¹ * w₀ := congrArg (· * w₀) h1
          _ = 1 := inv_mul_cancel₀ hw₀_ne
      exact (sq_eq_one_iff.mp hsq1).elim hw1 hwm1
    have hnw_ne : -w⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hw)
    have hnw_exp : puiseuxTopExp (-w⁻¹) = 0 := by
      rw [show -w⁻¹ = (-1 : PuiseuxC) * w⁻¹ by simp,
        puiseuxTopExp_mul (neg_ne_zero.mpr one_ne_zero) (inv_ne_zero hw),
        show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp,
        puiseuxTopExp_algebraMap, puiseuxTopExp_inv hw, hw_exp, neg_zero, add_zero]
    have hnw_lead : puiseuxLead (-w⁻¹) = -w₀⁻¹ := by
      rw [show -w⁻¹ = (-1 : PuiseuxC) * w⁻¹ by simp, puiseuxLead_mul,
        show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp,
        puiseuxLead_algebraMap, puiseuxLead_inv hw, neg_one_mul]
    obtain ⟨hs_ne, hs_exp, hs_lead⟩ := puiseuxTopExp_add_of_eq hw hnw_ne hw_exp hnw_exp
      (by rw [hnw_lead, ← sub_eq_add_neg]; exact hdiff_ne)
    rw [← sub_eq_add_neg] at hs_ne hs_exp hs_lead
    rw [hnw_lead, ← sub_eq_add_neg] at hs_lead
    have hsN_ne : (w - w⁻¹) • N₀ ≠ 0 := smul_ne_zero hs_ne hN₀_ne
    have hsN_exp : matTopExp ((w - w⁻¹) • N₀) = r := by
      rw [matTopExp_smul hs_ne hN₀_ne, hs_exp, hexpN₀, zero_add]
    have hsN_lead : matLead ((w - w⁻¹) • N₀) = (w₀ - w₀⁻¹) • E₀ := by
      rw [matLead_smul hs_ne hN₀_ne, hs_lead]
    set c := (2 : PuiseuxC)⁻¹ * (w + w⁻¹)
    have hcM_lt : c • M₀ = 0 ∨ matTopExp (c • M₀) < matTopExp ((w - w⁻¹) • N₀) := by
      by_cases hc0 : c = 0
      · exact Or.inl (by rw [hc0, zero_smul])
      · right
        have hw_sum_ne : w + w⁻¹ ≠ 0 := fun h0 => hc0 (by dsimp [c]; rw [h0, mul_zero])
        have hle0 : puiseuxTopExp (w + w⁻¹) ≤ 0 := by
          have := puiseuxTopExp_add_le hw_sum_ne hw (inv_ne_zero hw)
          rw [hw_exp, puiseuxTopExp_inv hw, hw_exp, neg_zero, max_self] at this
          exact this
        have hc_le0 : puiseuxTopExp c ≤ 0 := by
          dsimp [c]
          rw [puiseuxTopExp_mul (inv_ne_zero h2_ne) hw_sum_ne, puiseuxTopExp_inv h2_ne, h2_exp]
          linarith
        rw [matTopExp_smul hc0 hM₀_ne, hexpM₀, hsN_exp]
        linarith
    rw [hdecomp w]
    obtain ⟨_, hexp, hlead⟩ := matTopExp_add_of_gt hsN_ne hcM_lt
    rw [hsN_exp] at hexp
    rw [hsN_lead] at hlead
    exact ⟨hdiff_ne, hexp, hlead⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases lt_trichotomy (puiseuxTopExp w) 0 with hlt | heq0 | hgt
    · refine ⟨w, hw, rfl, Or.inl ?_⟩
      have hγ : (matTopExp B' - matTopExp A') / 2 = 0 := by rw [hexpA', hexpB', sub_self, zero_div]
      obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA' hB' hw).1 (hγ.symm ▸ hlt)
      rw [hexpB'] at hexp
      rw [hleadB', smul_neg, ← neg_smul, ← hleadN₀] at hlead
      exact ⟨by linarith, -(puiseuxLead w)⁻¹,
        neg_ne_zero.mpr (inv_ne_zero (puiseuxLead_ne_zero hw)), hlead⟩
    · by_cases hw1 : puiseuxLead w = 1
      · exact ⟨w, hw, rfl, hnear1 hw heq0 hw1⟩
      · by_cases hwm1 : puiseuxLead w = -1
        · have hmw_ne : -w ≠ 0 := neg_ne_zero.mpr hw
          have hmw_exp : puiseuxTopExp (-w) = 0 := by
            rw [show -w = (-1 : PuiseuxC) * w by simp,
              puiseuxTopExp_mul (neg_ne_zero.mpr one_ne_zero) hw,
              show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp,
              puiseuxTopExp_algebraMap, heq0, zero_add]
          have hmw_lead : puiseuxLead (-w) = 1 := by
            rw [show -w = (-1 : PuiseuxC) * w by simp, puiseuxLead_mul,
              show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp,
              puiseuxLead_algebraMap, hwm1, neg_mul_neg, one_mul]
          refine ⟨-w, hmw_ne, ?_, hnear1 hmw_ne hmw_exp hmw_lead⟩
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero), ?_⟩
          have hw_inv : (-w)⁻¹ = -w⁻¹ :=
            inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel₀ hw])
          have hmat : (-w) • A' + (-w)⁻¹ • B' = -(w • A' + w⁻¹ • B') := by
            rw [hw_inv, neg_smul, neg_smul]; abel
          rw [Units.smul_def, Units.val_mk0, hmat, neg_one_smul, neg_neg]
        · refine ⟨w, hw, rfl, Or.inl ?_⟩
          obtain ⟨hdiff_ne, hexp, hlead⟩ := haway_pm1 hw heq0 hw1 hwm1
          exact ⟨hexp ▸ hr₁_lt, puiseuxLead w - (puiseuxLead w)⁻¹, hdiff_ne, hlead⟩
    · refine ⟨w, hw, rfl, Or.inl ?_⟩
      have hγ : (matTopExp B' - matTopExp A') / 2 = 0 := by rw [hexpA', hexpB', sub_self, zero_div]
      obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA' hB' hw).2 (hγ.symm ▸ hgt)
      rw [hexpA'] at hexp
      rw [← hleadN₀] at hlead
      exact ⟨by linarith, puiseuxLead w, puiseuxLead_ne_zero hw, hlead⟩
  · intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have h1_lead : puiseuxLead (1 : PuiseuxC) = 1 := by
        rw [show (1 : PuiseuxC) = algebraMap ℂ PuiseuxC 1 by simp, puiseuxLead_algebraMap]
      obtain ⟨hc_ne, hc_exp, hc_lead, hcases⟩ :=
        near_one_sc_valuation (w := 1) one_ne_zero puiseuxTopExp_one h1_lead
      have hsc := topExp_and_lead_sc hN₀_ne hM₀_ne hli_NM (s := (1 : PuiseuxC) - 1⁻¹)
        (c := (2 : PuiseuxC)⁻¹ * (1 + 1⁻¹)) hc_ne hc_exp hc_lead
      obtain ⟨_, hexp, hlead⟩ := hsc.1 (Or.inl (by simp))
      rw [← hdecomp 1] at hexp hlead
      rw [hexpM₀] at hexp
      exact ⟨1, one_ne_zero, hexp, hlead⟩
    · have hμ2 : μ / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
      let ε := monomPuiseux (μ / 2) (r₁ - r)
      have hε_ne : ε ≠ 0 := monomPuiseux_ne_zero hμ2 (r₁ - r)
      have hε_exp : puiseuxTopExp ε = r₁ - r := puiseuxTopExp_monomPuiseux hμ2 (r₁ - r)
      have hε_lt : puiseuxTopExp ε < puiseuxTopExp (1 : PuiseuxC) := by
        rw [hε_exp, puiseuxTopExp_one]; linarith
      obtain ⟨hw_ne, hw_exp, hw_lead⟩ :=
        puiseuxTopExp_add_of_gt (x := (1 : PuiseuxC)) one_ne_zero (Or.inr hε_lt)
      rw [puiseuxTopExp_one] at hw_exp
      have h1_lead : puiseuxLead (1 : PuiseuxC) = 1 := by
        rw [show (1 : PuiseuxC) = algebraMap ℂ PuiseuxC 1 by simp, puiseuxLead_algebraMap]
      rw [h1_lead] at hw_lead
      let w := 1 + ε
      obtain ⟨hc_ne, hc_exp, hc_lead, hcases⟩ := near_one_sc_valuation hw_ne hw_exp hw_lead
      have hw_sub : w - 1 = ε := add_sub_cancel_left 1 ε
      have hw_ne1 : w ≠ 1 := fun h1 => hε_ne (by rw [← hw_sub, h1, sub_self])
      rcases hcases with ⟨h1, _⟩ | ⟨_, hs_ne, hs_exp, _, hs_lead⟩
      · exact absurd h1 hw_ne1
      · rw [hw_sub, hε_exp] at hs_exp
        rw [hw_sub, puiseuxLead_monomPuiseux, mul_div_cancel₀ _ two_ne_zero] at hs_lead
        have hsc := topExp_and_lead_sc hN₀_ne hM₀_ne hli_NM (s := w - w⁻¹)
          (c := (2 : PuiseuxC)⁻¹ * (w + w⁻¹)) hc_ne hc_exp hc_lead
        obtain ⟨_, hexp, hlead⟩ := hsc.2.1 hs_ne (by rw [hs_exp, hexpN₀, hexpM₀]; ring)
        rw [← hdecomp w] at hexp hlead
        rw [hexpM₀] at hexp
        rw [hs_lead] at hlead
        exact ⟨w, hw_ne, hexp, hlead⟩
  · intro q' hq' μ hμ
    rcases lt_trichotomy q' r with hlt | rfl | hgt
    · have hμ2 : μ / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
      let ε := monomPuiseux (μ / 2) (q' - r)
      have hε_ne : ε ≠ 0 := monomPuiseux_ne_zero hμ2 (q' - r)
      have hε_exp : puiseuxTopExp ε = q' - r := puiseuxTopExp_monomPuiseux hμ2 (q' - r)
      have hε_lt : puiseuxTopExp ε < puiseuxTopExp (1 : PuiseuxC) := by
        rw [hε_exp, puiseuxTopExp_one]; linarith
      obtain ⟨hw_ne, hw_exp, hw_lead⟩ :=
        puiseuxTopExp_add_of_gt (x := (1 : PuiseuxC)) one_ne_zero (Or.inr hε_lt)
      rw [puiseuxTopExp_one] at hw_exp
      have h1_lead : puiseuxLead (1 : PuiseuxC) = 1 := by
        rw [show (1 : PuiseuxC) = algebraMap ℂ PuiseuxC 1 by simp, puiseuxLead_algebraMap]
      rw [h1_lead] at hw_lead
      let w := 1 + ε
      obtain ⟨hc_ne, hc_exp, hc_lead, hcases⟩ := near_one_sc_valuation hw_ne hw_exp hw_lead
      have hw_sub : w - 1 = ε := add_sub_cancel_left 1 ε
      have hw_ne1 : w ≠ 1 := fun h1 => hε_ne (by rw [← hw_sub, h1, sub_self])
      rcases hcases with ⟨h1, _⟩ | ⟨_, hs_ne, hs_exp, _, hs_lead⟩
      · exact absurd h1 hw_ne1
      · rw [hw_sub, hε_exp] at hs_exp
        rw [hw_sub, puiseuxLead_monomPuiseux, mul_div_cancel₀ _ two_ne_zero] at hs_lead
        have hsc := topExp_and_lead_sc hN₀_ne hM₀_ne hli_NM (s := w - w⁻¹)
          (c := (2 : PuiseuxC)⁻¹ * (w + w⁻¹)) hc_ne hc_exp hc_lead
        obtain ⟨_, hexp, hlead⟩ := hsc.2.2 hs_ne (by rw [hs_exp, hexpN₀, hexpM₀]; linarith)
        rw [← hdecomp w] at hexp hlead
        rw [hs_exp, hexpN₀, sub_add_cancel] at hexp
        rw [hs_lead] at hlead
        exact ⟨w, hw_ne, hexp, hlead⟩
    · obtain ⟨w₀, hw₀_ne, hw₀_1, hw₀_m1, hw₀_eq⟩ := exists_ne_pm_one_sub_inv_eq hμ
      let w := monomPuiseux w₀ 0
      have hw_ne : w ≠ 0 := monomPuiseux_ne_zero hw₀_ne 0
      have hw_exp : puiseuxTopExp w = 0 := puiseuxTopExp_monomPuiseux hw₀_ne 0
      have hw_lead : puiseuxLead w = w₀ := puiseuxLead_monomPuiseux w₀ 0
      obtain ⟨_, hexp, hlead⟩ := haway_pm1 hw_ne hw_exp (by rwa [hw_lead]) (by rwa [hw_lead])
      rw [hw_lead, hw₀_eq] at hlead
      exact ⟨w, hw_ne, hexp, hlead⟩
    · let w := monomPuiseux μ (q' - r)
      have hw_ne : w ≠ 0 := monomPuiseux_ne_zero hμ (q' - r)
      have hγ : (matTopExp B' - matTopExp A') / 2 = 0 := by rw [hexpA', hexpB', sub_self, zero_div]
      have hw_gt : (matTopExp B' - matTopExp A') / 2 < puiseuxTopExp w := by
        rw [hγ, puiseuxTopExp_monomPuiseux hμ]; linarith
      obtain ⟨_, hexp, hlead⟩ := (topExp_and_lead_laurent hA' hB' hw_ne).2 hw_gt
      rw [puiseuxTopExp_monomPuiseux hμ, hexpA', sub_add_cancel] at hexp
      rw [puiseuxLead_monomPuiseux, ← hleadN₀] at hlead
      exact ⟨w, hw_ne, hexp, hlead⟩

private theorem val_secant_prop_leads
    {L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC)}
    {pK qK : KP3}
    {A B : Mat2 PuiseuxC} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdet_all : ∀ {z : PuiseuxC}, z ≠ 0 → (z • A + z⁻¹ • B).det = 1)
    (hA_det : A.det = 0) (hB_det : B.det = 0)
    (hmkA : Projectivization.mk PuiseuxC A hA = pK)
    (hmkB : Projectivization.mk PuiseuxC B hB = qK)
    (hparamL : ∀ x : KP3, x ∈ L ↔
      x = pK ∨ x = qK ∨ ∃ (z : PuiseuxC) (hz : z ≠ 0),
        x = Projectivization.mk PuiseuxC (z • A + z⁻¹ • B)
          (ne_zero_of_det_one (hdet_all hz)))
    {lam : ℂ} (hlam_eq : matLead B = lam • matLead A) :
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = tangentLineConePos r hr l p σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p : QuadricC),
      IsProjLine ℂ l ∧ (l : Set CP3) ∩ quadric ℂ = {p.1} ∧
        VAL '' (L : Set KP3) = tangentLineConeZero l p) := by
  have hlam_ne : lam ≠ 0 := fun h0 =>
    matLead_ne_zero hB (by rw [hlam_eq, h0, zero_smul])
  have hex_ij : ∃ i₀ j₀ : Fin 2, matLead A i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact matLead_ne_zero hA (Matrix.ext fun i j => h i j)
  rcases hex_ij with ⟨i₀, j₀, hij₀⟩
  have hB_ij_lead : matLead B i₀ j₀ ≠ 0 := by
    rw [hlam_eq, Matrix.smul_apply, smul_eq_mul]; exact mul_ne_zero hlam_ne hij₀
  obtain ⟨hA_ij, hA_ij_exp, hA_ij_lead⟩ := entry_topExp_and_lead_of_matLead_ne_zero hA hij₀
  obtain ⟨hB_ij, hB_ij_exp, hB_ij_lead'⟩ := entry_topExp_and_lead_of_matLead_ne_zero hB hB_ij_lead
  obtain ⟨zs, hzs_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-(B i₀ j₀ / A i₀ j₀)) (by norm_num : 0 < 2)
  have hquot_ne : -(B i₀ j₀ / A i₀ j₀) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hB_ij hA_ij)
  have hzs_ne : zs ≠ 0 := fun h0 => hquot_ne (by rw [← hzs_sq, h0, zero_pow (by norm_num)])
  set α := matTopExp A
  set β := matTopExp B
  set r : ℚ := (α + β) / 2
  have hzs_exp : puiseuxTopExp zs = (β - α) / 2 := by
    have h2 : 2 * puiseuxTopExp zs = β - α := by
      have hsq : zs * zs = -(B i₀ j₀ * (A i₀ j₀)⁻¹) := by
        rw [← sq, hzs_sq, div_eq_mul_inv]
      have he := congrArg puiseuxTopExp hsq
      rw [puiseuxTopExp_mul hzs_ne hzs_ne,
        show -(B i₀ j₀ * (A i₀ j₀)⁻¹) = (-1 : PuiseuxC) * (B i₀ j₀ * (A i₀ j₀)⁻¹) by simp,
        puiseuxTopExp_mul (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hB_ij (inv_ne_zero hA_ij)),
        show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp,
        puiseuxTopExp_algebraMap, puiseuxTopExp_mul hB_ij (inv_ne_zero hA_ij),
        puiseuxTopExp_inv hA_ij, hA_ij_exp, hB_ij_exp] at he
      linarith
    linarith
  have hzs_lead_sq : puiseuxLead zs ^ 2 = -lam := by
    have hsq : zs * zs = (-1 : PuiseuxC) * (B i₀ j₀ * (A i₀ j₀)⁻¹) := by
      rw [← sq, hzs_sq, div_eq_mul_inv, neg_one_mul]
    have hl := congrArg puiseuxLead hsq
    rw [puiseuxLead_mul, puiseuxLead_mul,
      show (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) by simp,
      puiseuxLead_algebraMap, puiseuxLead_mul, puiseuxLead_inv hA_ij,
      hA_ij_lead, hB_ij_lead', hlam_eq, Matrix.smul_apply, smul_eq_mul] at hl
    calc puiseuxLead zs ^ 2 = puiseuxLead zs * puiseuxLead zs := sq _
      _ = -1 * (lam * matLead A i₀ j₀ * (matLead A i₀ j₀)⁻¹) := hl
      _ = -lam := by rw [mul_assoc lam, mul_inv_cancel₀ hij₀, mul_one, neg_one_mul]
  set A' : Mat2 PuiseuxC := zs • A with hA'_def
  set B' : Mat2 PuiseuxC := zs⁻¹ • B with hB'_def
  have hA'_ne : A' ≠ 0 := smul_ne_zero hzs_ne hA
  have hB'_ne : B' ≠ 0 := smul_ne_zero (inv_ne_zero hzs_ne) hB
  have hexpA' : matTopExp A' = r := by
    rw [hA'_def, matTopExp_smul hzs_ne hA, hzs_exp]; dsimp [r]; ring
  have hexpB' : matTopExp B' = r := by
    rw [hB'_def, matTopExp_smul (inv_ne_zero hzs_ne) hB, puiseuxTopExp_inv hzs_ne, hzs_exp]
    dsimp [r]; ring
  have hleadA' : matLead A' = puiseuxLead zs • matLead A := matLead_smul hzs_ne hA
  have hleadB' : matLead B' = -matLead A' := by
    rw [hB'_def, matLead_smul (inv_ne_zero hzs_ne) hB, puiseuxLead_inv hzs_ne, hlam_eq,
      smul_smul, hleadA', ← neg_smul]
    congr 1
    have hczs : puiseuxLead zs ≠ 0 := puiseuxLead_ne_zero hzs_ne
    have hlam' : lam = -(puiseuxLead zs ^ 2) := by linear_combination hzs_lead_sq
    rw [hlam', sq]; field_simp [hczs]
  have hdet' : ∀ {w : PuiseuxC}, w ≠ 0 → (w • A' + w⁻¹ • B').det = 1 := fun {w} hw => by
    have heq : w • A' + w⁻¹ • B' = (w * zs) • A + (w * zs)⁻¹ • B := by
      rw [hA'_def, hB'_def, smul_smul, smul_smul, _root_.mul_inv_rev, mul_comm zs⁻¹ w⁻¹]
    rw [heq]; exact hdet_all (mul_ne_zero hw hzs_ne)
  set M₀ : Mat2 PuiseuxC := A' + B' with hM₀_def
  set N₀ : Mat2 PuiseuxC := (2 : PuiseuxC)⁻¹ • (A' - B') with hN₀_def
  have hM₀_det : M₀.det = 1 := by simpa [hM₀_def] using hdet' (w := 1) one_ne_zero
  have hM₀_ne : M₀ ≠ 0 := ne_zero_of_det_one hM₀_det
  set r₁ := matTopExp M₀
  have hr₁_nonneg : 0 ≤ r₁ := matTopExp_nonneg_of_det_one hM₀_det
  have hr₁_lt : r₁ < r := matTopExp_add_lt_of_cancel hA'_ne hB'_ne hexpA' hexpB'
    (by rw [hleadB', add_neg_cancel]) hM₀_ne
  have hM₀_ij : M₀ i₀ j₀ = 0 := by
    simp only [hM₀_def, hA'_def, hB'_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : zs ^ 2 * A i₀ j₀ = -B i₀ j₀ := by
      rw [hzs_sq, neg_mul, div_mul_cancel₀ _ hA_ij]
    field_simp [hzs_ne]; linear_combination h1
  obtain ⟨hdiff_ne, hdiff_exp, hdiff_lead⟩ := matTopExp_add_of_eq hA'_ne (neg_ne_zero.mpr hB'_ne)
    hexpA' (by rw [matTopExp_neg, hexpB'])
    (by rw [matLead_neg, hleadB', neg_neg, ← two_smul ℂ];
        exact smul_ne_zero two_ne_zero (matLead_ne_zero hA'_ne))
  rw [← sub_eq_add_neg] at hdiff_ne hdiff_exp hdiff_lead
  rw [matLead_neg, hleadB', neg_neg, ← two_smul ℂ] at hdiff_lead
  have h2_ne : (2 : PuiseuxC) ≠ 0 := two_ne_zero
  have hN₀_ne : N₀ ≠ 0 := smul_ne_zero (inv_ne_zero h2_ne) hdiff_ne
  have hexpN₀ : matTopExp N₀ = r := by
    rw [hN₀_def, matTopExp_smul (inv_ne_zero h2_ne) hdiff_ne, puiseuxTopExp_inv h2_ne,
      (map_ofNat (algebraMap ℂ PuiseuxC) 2).symm, puiseuxTopExp_algebraMap,
      neg_zero, zero_add, hdiff_exp]
  have hleadN₀ : matLead N₀ = matLead A' := by
    rw [hN₀_def, matLead_smul (inv_ne_zero h2_ne) hdiff_ne, puiseuxLead_inv h2_ne,
      (map_ofNat (algebraMap ℂ PuiseuxC) 2).symm, puiseuxLead_algebraMap,
      hdiff_lead, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hli_NM : ∀ c₁ c₂ : ℂ, c₁ • matLead N₀ + c₂ • matLead M₀ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have hM₀_lead_ij : matLead M₀ i₀ j₀ = 0 := by
      rw [matLead_apply, hM₀_ij, ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
    have hN₀_lead_ij : matLead N₀ i₀ j₀ ≠ 0 := by
      rw [hleadN₀, hleadA', Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero (puiseuxLead_ne_zero hzs_ne) hij₀
    have hij := congrFun (congrFun h0 i₀) j₀
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, hM₀_lead_ij,
      smul_eq_mul, mul_zero, add_zero] at hij
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hij).resolve_right hN₀_lead_ij
    rw [hc₁, zero_smul, zero_add] at h0
    exact ⟨hc₁, (smul_eq_zero.mp h0).resolve_right (matLead_ne_zero hM₀_ne)⟩
  obtain ⟨hchar_fwd, hchar_r₁, hchar_gt⟩ := laurent_nm_characterization hA'_ne hB'_ne hdet'
    hexpA' hexpB' hleadB' hN₀_def hM₀_def hN₀_ne hM₀_ne hexpN₀ hleadN₀ rfl hr₁_lt hli_NM
  set E₀ := matLead N₀
  set F₀ := matLead M₀
  have hE₀_ne : E₀ ≠ 0 := matLead_ne_zero hN₀_ne
  have hE₀_det : E₀.det = 0 := by
    rw [show E₀ = puiseuxLead zs • matLead A from hleadN₀.trans hleadA',
      Matrix.det_smul, Fintype.card_fin, det_matLead_of_det_zero hA hA_det, mul_zero]
  let p : QuadricC := ⟨Projectivization.mk ℂ E₀ hE₀_ne, (mem_quadric_mk_iff hE₀_ne).mpr hE₀_det⟩
  have hval_pK : VAL pK = .base p := by
    rw [← hmkA, VAL_mk_of_det_zero hA hA_det]
    congr 1; apply Subtype.ext; dsimp only []
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (puiseuxLead zs)⁻¹ (inv_ne_zero (puiseuxLead_ne_zero hzs_ne)),
      by rw [Units.smul_def, Units.val_mk0, show E₀ = puiseuxLead zs • matLead A from
        hleadN₀.trans hleadA', smul_smul, inv_mul_cancel₀ (puiseuxLead_ne_zero hzs_ne), one_smul]⟩
  have hval_qK : VAL qK = .base p := by
    rw [← hmkB, VAL_mk_of_det_zero hB hB_det]
    congr 1; apply Subtype.ext; dsimp only []
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (lam * (puiseuxLead zs)⁻¹)
      (mul_ne_zero hlam_ne (inv_ne_zero (puiseuxLead_ne_zero hzs_ne))), ?_⟩
    rw [Units.smul_def, Units.val_mk0,
      show E₀ = puiseuxLead zs • matLead A from hleadN₀.trans hleadA',
      smul_smul, mul_assoc, inv_mul_cancel₀ (puiseuxLead_ne_zero hzs_ne), mul_one, ← hlam_eq]
  have hparamL' : ∀ x : KP3, x ∈ L ↔
      x = pK ∨ x = qK ∨ ∃ (w : PuiseuxC) (hw : w ≠ 0),
        x = Projectivization.mk PuiseuxC (w • A' + w⁻¹ • B')
          (ne_zero_of_det_one (hdet' hw)) := by
    intro x; rw [hparamL x]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨z, hz, rfl⟩
      let w := z * zs⁻¹
      have hw : w ≠ 0 := mul_ne_zero hz (inv_ne_zero hzs_ne)
      refine ⟨w, hw, ?_⟩
      have heq : z • A + z⁻¹ • B = w • A' + w⁻¹ • B' := by
        dsimp [w]; rw [hA'_def, hB'_def, smul_smul, smul_smul, mul_assoc,
          inv_mul_cancel₀ hzs_ne, mul_one, _root_.mul_inv_rev, inv_inv, mul_comm zs z⁻¹,
          mul_assoc, mul_inv_cancel₀ hzs_ne, mul_one]
      rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by rw [one_smul, heq]⟩
    · rintro ⟨w, hw, rfl⟩
      let z := w * zs
      have hz : z ≠ 0 := mul_ne_zero hw hzs_ne
      refine ⟨z, hz, ?_⟩
      have heq : w • A' + w⁻¹ • B' = z • A + z⁻¹ • B := by
        dsimp [z]
        rw [hA'_def, hB'_def, smul_smul, smul_smul, _root_.mul_inv_rev, mul_comm zs⁻¹ w⁻¹]
      rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by rw [one_smul, heq]⟩
  by_cases hr₁ : 0 < r₁
  · left
    have hdet_μ : ∀ μ : ℂ, (μ • E₀ + F₀).det = 0 := fun μ => by
      obtain ⟨w, hw, hexp, hlead⟩ := hchar_r₁ μ
      have hd := det_matLead_of_det_one_of_topExp_pos (hdet' hw) (hexp ▸ hr₁)
      rwa [hlead] at hd
    obtain ⟨hl_line, hl_sub, hp_l, hσ_sec, hσ_iff⟩ :=
      spanLine2_quadric_section hli_NM hE₀_det hdet_μ
    refine ⟨r₁, hr₁, spanLine2 E₀ F₀, p, tangentSection hli_NM hE₀_det hdet_μ,
      hl_line, hl_sub, hp_l, hσ_sec, ?_⟩
    ext v; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      rcases (hparamL' x).mp hxL with rfl | rfl | ⟨w, hw, rfl⟩
      · exact Or.inr (Or.inr hval_pK)
      · exact Or.inr (Or.inr hval_qK)
      · obtain ⟨w', hw', hmk_eq, hcases⟩ := hchar_fwd hw
        rw [hmk_eq]
        rcases hcases with ⟨hgt, μ, hμ, hlead⟩ | ⟨hexp, μ, hlead⟩
        · right; left
          have hpos' : 0 < matTopExp (w' • A' + (w')⁻¹ • B') := lt_trans hr₁ hgt
          rw [VAL_mk_of_det_one_pos (hdet' hw') hpos']
          refine ⟨_, hgt, circleBundleMk (matLead (w' • A' + (w')⁻¹ • B'))
            (matLead_ne_zero (ne_zero_of_det_one (hdet' hw')))
            (det_matLead_of_det_one_of_topExp_pos (hdet' hw') hpos'), ?_, rfl⟩
          rw [circleBundleProj_mk]; apply Subtype.ext; dsimp only []
          rw [Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 μ hμ, hlead.symm⟩
        · left
          rw [VAL_mk_of_det_one_pos (hdet' hw') (hexp ▸ hr₁)]
          obtain ⟨x₀, hx₀_l, hx₀_ne, hx₀_σ⟩ := (hσ_iff (circleBundleMk (μ • E₀ + F₀)
            (smul_add_right_ne_zero_of_li hli_NM μ) (hdet_μ μ))).mpr ⟨μ, rfl⟩
          refine ⟨x₀, hx₀_l, hx₀_ne, ?_⟩
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
          · rw [← hx₀_σ, circleBundleMk_eq_iff]; exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
    · rintro (⟨x, hx_l, hx_ne, rfl⟩ | ⟨q', hq', s, hs_proj, rfl⟩ | rfl)
      · obtain ⟨μ, hσ_eq⟩ := (hσ_iff _).mp ⟨x, hx_l, hx_ne, rfl⟩
        obtain ⟨w, hw, hexp, hlead⟩ := hchar_r₁ μ
        refine ⟨_, (hparamL' _).mpr (Or.inr (Or.inr ⟨w, hw, rfl⟩)), ?_⟩
        rw [VAL_mk_of_det_one_pos (hdet' hw) (hexp ▸ hr₁), hσ_eq]
        congr 1
        · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
        · rw [circleBundleMk_eq_iff]; exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
      · obtain ⟨μ, hμ, rfl⟩ := (circleBundleProj_eq_mk_iff hE₀_ne hE₀_det).mp hs_proj
        obtain ⟨w, hw, hexp, hlead⟩ := hchar_gt q' hq' hμ
        have hpos' : 0 < q' := lt_trans hr₁ hq'
        refine ⟨_, (hparamL' _).mpr (Or.inr (Or.inr ⟨w, hw, rfl⟩)), ?_⟩
        rw [VAL_mk_of_det_one_pos (hdet' hw) (hexp ▸ hpos')]
        congr 1
        · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
        · rw [circleBundleMk_eq_iff]; exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
      · exact ⟨pK, (hparamL' pK).mpr (Or.inl rfl), hval_pK⟩
  · right
    have hr₁0 : r₁ = 0 := le_antisymm (le_of_not_gt hr₁) hr₁_nonneg
    have hdet_μ : ∀ μ : ℂ, (μ • E₀ + F₀).det = 1 := fun μ => by
      obtain ⟨w, hw, hexp, hlead⟩ := hchar_r₁ μ
      have hd := det_matLead_of_det_one_of_topExp_zero (hdet' hw) (hexp.trans hr₁0)
      rwa [hlead] at hd
    obtain ⟨hl_line, hl_inter, hcoam_iff⟩ :=
      spanLine2_tangent_coamoeba hli_NM hE₀_det hdet_μ
    refine ⟨spanLine2 E₀ F₀, p, hl_line, hl_inter, ?_⟩
    ext v; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      rcases (hparamL' x).mp hxL with rfl | rfl | ⟨w, hw, rfl⟩
      · exact Or.inr (Or.inr hval_pK)
      · exact Or.inr (Or.inr hval_qK)
      · obtain ⟨w', hw', hmk_eq, hcases⟩ := hchar_fwd hw
        rw [hmk_eq]
        rcases hcases with ⟨hgt, μ, hμ, hlead⟩ | ⟨hexp, μ, hlead⟩
        · right; left
          have hpos' : 0 < matTopExp (w' • A' + (w')⁻¹ • B') := hr₁0 ▸ hgt
          rw [VAL_mk_of_det_one_pos (hdet' hw') hpos']
          refine ⟨_, hpos', circleBundleMk (matLead (w' • A' + (w')⁻¹ • B'))
            (matLead_ne_zero (ne_zero_of_det_one (hdet' hw')))
            (det_matLead_of_det_one_of_topExp_pos (hdet' hw') hpos'), ?_, rfl⟩
          rw [circleBundleProj_mk]; apply Subtype.ext; dsimp only []
          rw [Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 μ hμ, hlead.symm⟩
        · left
          rw [VAL_mk_of_det_one_zero (hdet' hw') (hexp.trans hr₁0)]
          obtain ⟨x₀, hx₀_l, hx₀_eq⟩ := (hcoam_iff _).mpr ⟨μ, rfl⟩
          refine ⟨x₀, hx₀_l, ?_⟩
          congr 1; rw [← hx₀_eq]; congr 1; apply Subtype.ext
          rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by rw [one_smul, hlead]⟩
    · rintro (⟨x, hx_l, rfl⟩ | ⟨q', hq', s, hs_proj, rfl⟩ | rfl)
      · obtain ⟨μ, hcoam_eq⟩ := (hcoam_iff _).mp ⟨x, hx_l, rfl⟩
        obtain ⟨w, hw, hexp, hlead⟩ := hchar_r₁ μ
        refine ⟨_, (hparamL' _).mpr (Or.inr (Or.inr ⟨w, hw, rfl⟩)), ?_⟩
        rw [VAL_mk_of_det_one_zero (hdet' hw) (hexp.trans hr₁0), hcoam_eq]
        congr 2; apply Subtype.ext
        rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by rw [one_smul, hlead]⟩
      · obtain ⟨μ, hμ, rfl⟩ := (circleBundleProj_eq_mk_iff hE₀_ne hE₀_det).mp hs_proj
        obtain ⟨w, hw, hexp, hlead⟩ := hchar_gt q' (by change r₁ < q'; linarith) hμ
        refine ⟨_, (hparamL' _).mpr (Or.inr (Or.inr ⟨w, hw, rfl⟩)), ?_⟩
        rw [VAL_mk_of_det_one_pos (hdet' hw) (hexp ▸ hq')]
        congr 1
        · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
        · rw [circleBundleMk_eq_iff]; exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
      · exact ⟨pK, (hparamL' pK).mpr (Or.inl rfl), hval_pK⟩


/-- **Theorem 2**: Let $L \subset \mathbb{K}P^3$ be a projective line
intersecting $Q(\mathbb{K})$ in two distinct points. Then $\mathrm{VAL}(L)$ is of the form
`secantLineConePos`, `secantLineConeZero`, `tangentLineConePos`, or
`tangentLineConeZero`. -/
theorem val_image_secant_line (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC))
    (hL : IsProjLine PuiseuxC L)
    (hsec : ∃ pK qK : KP3, pK ≠ qK ∧ (L : Set KP3) ∩ quadric PuiseuxC = {pK, qK}) :
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p q : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p ≠ q ∧ p.1 ∈ l ∧ q.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → x ≠ q → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = secantLineConePos r hr l p q σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p q : QuadricC),
      IsProjLine ℂ l ∧ p ≠ q ∧ (l : Set CP3) ∩ quadric ℂ = {p.1, q.1} ∧
        VAL '' (L : Set KP3) = secantLineConeZero l p q) ∨
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = tangentLineConePos r hr l p σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p : QuadricC),
      IsProjLine ℂ l ∧ (l : Set CP3) ∩ quadric ℂ = {p.1} ∧
        VAL '' (L : Set KP3) = tangentLineConeZero l p) := by
  rcases hsec with ⟨pK, qK, hpqK, hsec_eq⟩
  obtain ⟨A, B, hA, hB, hdet_all, hA_det, hB_det, hmkA, hmkB, _, hparamL⟩ :=
    exists_secant_line_basis hL hpqK hsec_eq
  by_cases hprop : ∃ lam : ℂ, matLead B = lam • matLead A
  · rcases hprop with ⟨lam, hlam_eq⟩
    exact Or.inr (Or.inr
      (val_secant_prop_leads hA hB hdet_all hA_det hB_det hmkA hmkB hparamL hlam_eq))
  · push Not at hprop
    have hli_lead : ∀ c₁ c₂ : ℂ, c₁ • matLead A + c₂ • matLead B = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ h0
      by_cases hc₂ : c₂ = 0
      · rw [hc₂, zero_smul, add_zero] at h0
        exact ⟨(smul_eq_zero.mp h0).resolve_right (matLead_ne_zero hA), hc₂⟩
      · exfalso
        refine hprop (-(c₂⁻¹ * c₁)) ?_
        have h1 : c₂ • matLead B = (-c₁) • matLead A := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
        calc matLead B = c₂⁻¹ • (c₂ • matLead B) := by
              rw [smul_smul, inv_mul_cancel₀ hc₂, one_smul]
          _ = (-(c₂⁻¹ * c₁)) • matLead A := by rw [h1, smul_smul, mul_neg, neg_smul]
    rcases val_secant_indep_leads hA hB hdet_all hA_det hB_det hmkA hmkB hparamL hli_lead with
      hpos | hzero
    · exact Or.inl hpos
    · exact Or.inr (Or.inl hzero)

end

end Papers.arxiv_2503_10182
