module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.TightRelaxation

/-!
# Kim–Kojima, Anstreicher–Burer, and Multi-Product Pricing

This module formalizes:
- Proposition (`\label{pro:KimKojima}`, Theorem 3.1 in Kim–Kojima 2003, `main1.tex:421–428`):
  tightness of the basic diagonal-bounded Shor SDP relaxation for symmetric submodular `Q`
  with `c ≤ 0` across all dimensions `n`.
- Proposition (`\label{pro:BurerAnstreicher}`, Theorem 2 in Anstreicher–Burer 2010,
  `main1.tex:472–484`): tightness of the full RLT-strengthened SDP relaxation for `n = 2` and
  arbitrary symmetric `(Q, c)`.
- Example 1 in Section 1.1 (`main1.tex:193–226`): multi-product pricing with substitute
  products, marginal cost `m`, general-`n` SDP upper bound, and exact SDP representation for
  `n ≤ 3`.
- Section 5.2 (`\label{sec:pricing}`, `main1.tex:1610–1697`): the explicit `n = 3` mobile
  data bundle pricing instance, global profit maximization (`7249`), and exact SDP value
  (`-7249`).

## Main declarations

- `Papers.arxiv_2504_03996.kimKojimaSDPFeasible`: Feasible set of the Kim–Kojima SDP relaxation.
- `Papers.arxiv_2504_03996.kimKojimaSDPOptVal`: Optimal value of the Kim–Kojima SDP relaxation.
- `Papers.arxiv_2504_03996.kim_kojima_sdp_tight`: Proposition.
- `Papers.arxiv_2504_03996.fullRLTSDPOptVal`: Optimal value of the full RLT SDP relaxation.
- `Papers.arxiv_2504_03996.burer_anstreicher_sdp_tight_two`: Proposition.
- `Papers.arxiv_2504_03996.multiProductProfit`: Multi-product profit `(p - m)ᵀ (a - B p)`.
- `Papers.arxiv_2504_03996.multiProductPricing_with_cost_le_sdp`: General-`n` SDP upper bound.
- `Papers.arxiv_2504_03996.multiProductPricing_with_cost_sdp_exact_of_le_three`: Exact SDP
  representation of multi-product pricing with marginal cost `m` for `n ≤ 3`.
- `Papers.arxiv_2504_03996.pricingOpt_is_global_max`,
  `Papers.arxiv_2504_03996.pricing_sdp_exact_val`: Section 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section KimKojima

/-- Feasible set `{(x, X) : diag(X) ≤ e, [[1, xᵀ], [x, X]] ⪰ 0}` of the Kim–Kojima SDP
relaxation (Proposition `\label{pro:KimKojima}`, `main1.tex:421–428`). -/
def kimKojimaSDPFeasible (n : ℕ) : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | (∀ i, p.2 i i ≤ 1) ∧ (borderedMatrix p.1 p.2).PosSemidef}

/-- Optimal value of the Kim–Kojima SDP relaxation. -/
noncomputable def kimKojimaSDPOptVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (κ : ℝ) : ℝ :=
  sInf (sdpObj Q c κ '' kimKojimaSDPFeasible n)

private lemma isCompact_kimKojimaSDPFeasible (n : ℕ) : IsCompact (kimKojimaSDPFeasible n) := by
  have hx_bnd : ∀ p ∈ kimKojimaSDPFeasible n, ∀ i : Fin n, -1 ≤ p.1 i ∧ p.1 i ≤ 1 := by
    intro p hp i
    have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.2
    have hdiag := hschur.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at hdiag
    have hle := hp.1 i
    exact ⟨by nlinarith [sq_nonneg (p.1 i + 1)], by nlinarith [sq_nonneg (p.1 i - 1)]⟩
  have hsub : kimKojimaSDPFeasible n ⊆ Set.Icc (-1 : Fin n → ℝ) 1 ×ˢ
      Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    have hx := hx_bnd p hp
    have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.2
    have hsymX : p.2.IsSymm := isSymm_borderedMatrix_iff.mp hp.2.isHermitian
    have hdiag_bnd : ∀ i, 0 ≤ p.2 i i ∧ p.2 i i ≤ 1 := by
      intro i
      have h := hschur.diag_nonneg (i := i)
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
      exact ⟨by nlinarith [sq_nonneg (p.1 i)], hp.1 i⟩
    refine ⟨⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, fun i _ j _ ↦ ?_⟩
    rw [Set.mem_Icc]
    by_cases hij : i = j
    · subst hij
      exact ⟨by linarith [(hdiag_bnd i).1], (hdiag_bnd i).2⟩
    · have hquad2 : ∀ (a b : ℝ),
          0 ≤ a ^ 2 * p.2 i i + 2 * a * b * p.2 i j + b ^ 2 * p.2 j j := by
        intro a b
        let v : Fin n → ℝ := fun k ↦ if k = i then a else if k = j then b else 0
        have hq := hp.2.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ 0) v)
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fintype.univ_punit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
          borderedMatrix_apply₁₂, borderedMatrix_apply₂₂,
          mul_zero, zero_mul, zero_add] at hq
        have hsum_inner : ∀ k, (∑ l, p.2 k l * v l) = p.2 k i * a + p.2 k j * b := by
          intro k
          rw [Fintype.sum_eq_add i j hij]
          · simp [v, Ne.symm hij]
          · intro l ⟨hli, hlj⟩; simp [v, hli, hlj]
        simp_rw [hsum_inner] at hq
        rw [Fintype.sum_eq_add i j hij] at hq
        · have hsym : p.2 j i = p.2 i j := congrFun (congrFun hsymX i) j
          simp only [v, ite_true, hij, Ne.symm hij, ite_false] at hq
          rw [hsym] at hq
          nlinarith
        · intro k ⟨hki, hkj⟩; simp [v, hki, hkj]
      have h2x2 : 0 ≤ p.2 i i * p.2 j j - p.2 i j ^ 2 := by
        rcases eq_or_lt_of_le (hdiag_bnd j).1 with hj0 | hjpos
        · have hq := hquad2 (p.2 i j) (-(p.2 i i + 1))
          rw [← hj0] at hq ⊢
          ring_nf at hq
          nlinarith [sq_nonneg (p.2 i j), mul_nonneg (sq_nonneg (p.2 i j)) (hdiag_bnd i).1]
        · have hq := hquad2 (p.2 j j) (-p.2 i j)
          nlinarith
      have hsq1 : p.2 i j ^ 2 ≤ 1 := by nlinarith [(hdiag_bnd i).1, (hdiag_bnd i).2,
        (hdiag_bnd j).1, (hdiag_bnd j).2]
      exact ⟨by nlinarith, by nlinarith⟩
  refine (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_Icc)).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | ∀ i, p.2 i i ≤ 1} := by
    have heq : {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | ∀ i, p.2 i i ≤ 1} =
        ⋂ i, {p | p.2 i i ≤ 1} := by ext; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
      (borderedMatrix p.1 p.2).PosSemidef} := by
    have heq : {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
        (borderedMatrix p.1 p.2).PosSemidef} =
        {p | (borderedMatrix p.1 p.2).IsHermitian} ∩
          ⋂ z : Unit ⊕ Fin n → ℝ, {p | 0 ≤ star z ⬝ᵥ (borderedMatrix p.1 p.2 *ᵥ z)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff,
        Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_iInter fun z ↦ isClosed_le continuous_const ?_)
    · have hher : {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
          (borderedMatrix p.1 p.2).IsHermitian} =
          ⋂ a, ⋂ b, {p | borderedMatrix p.1 p.2 b a = borderedMatrix p.1 p.2 a b} := by
        ext p
        simp only [Set.mem_ofPred_eq, Matrix.IsHermitian, Set.mem_iInter]
        exact ⟨fun h a b ↦ congrFun (congrFun h a) b, fun h ↦ Matrix.ext fun a b ↦ h a b⟩
      rw [hher]
      refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq ?_ ?_
      all_goals
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;>
          simp only [borderedMatrix_apply₁₁, borderedMatrix_apply₁₂,
            borderedMatrix_apply₂₁, borderedMatrix_apply₂₂] <;>
          fun_prop
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fintype.univ_punit, Finset.sum_singleton, borderedMatrix_apply₁₁,
        borderedMatrix_apply₁₂, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂]
      fun_prop
  exact h1.inter h2

private lemma kimKojimaSDPOptVal_le_qsmbSDPOptVal {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    kimKojimaSDPOptVal Q c κ ≤ qsmbSDPOptVal Q c κ := by
  obtain ⟨p, hp⟩ := exists_isQSMBSDPOptimal Q c κ
  rw [hp.qsmbSDPOptVal_eq]
  have hx_box := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hp.1)
  refine csInf_le ((isCompact_kimKojimaSDPFeasible n).image (continuous_sdpObj Q c κ)).bddBelow
    ⟨p, ⟨fun i ↦ le_trans (hp.1.1 i i) (hx_box i).2, hp.1.2⟩, rfl⟩

private lemma posSemidef_of_borderedMatrix {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hpsd : (borderedMatrix x X).PosSemidef) : X.PosSemidef := by
  have hsubm : X = (borderedMatrix x X).submatrix Sum.inr Sum.inr := by
    ext i j; simp [Matrix.submatrix_apply]
  rw [hsubm]
  exact hpsd.submatrix Sum.inr

/-- **Proposition (`\label{pro:KimKojima}`, Theorem 3.1 in Kim–Kojima 2003,
`main1.tex:421–428`)**: When `Q` is symmetric submodular and `c ≤ 0`, the basic Shor SDP
relaxation requiring only diagonal bounds `diag(X) ≤ e` is tight for all dimensions `n`. -/
theorem kim_kojima_sdp_tight : ∀ (n : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ},
    Q.IsSymm → IsSubmodularMatrix Q → ∀ {c : Fin n → ℝ}, c ≤ 0 → ∀ (κ : ℝ),
      kimKojimaSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  intro n Q _ hsub c hc κ
  refine le_antisymm ?_ ?_
  · obtain ⟨xopt, hxopt⟩ := exists_isQSMBOptimal Q c κ
    have hx_mem := mem_unitBox_iff.mp hxopt.1
    calc kimKojimaSDPOptVal Q c κ
        ≤ sdpObj Q c κ (xopt, Matrix.vecMulVec xopt xopt) :=
          csInf_le ((isCompact_kimKojimaSDPFeasible n).image (continuous_sdpObj Q c κ)).bddBelow
            ⟨(xopt, Matrix.vecMulVec xopt xopt), ⟨fun i ↦ ?_, ?_⟩, rfl⟩
      _ = quadFun Q c κ xopt := sdpObj_vecMulVec Q c κ xopt
      _ = qsmbOptVal Q c κ := hxopt.qsmbOptVal_eq.symm
    · simp only [Matrix.vecMulVec_apply]
      nlinarith [(hx_mem i).1, (hx_mem i).2]
    · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, sub_self]
      exact Matrix.PosSemidef.zero
  · let p0 : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ := (0, 0)
    refine le_csInf ⟨sdpObj Q c κ p0, ⟨p0, ⟨fun _ ↦ zero_le_one, by
        rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, Matrix.vecMulVec_zero, sub_self]
        exact Matrix.PosSemidef.zero⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hX_psd : p.2.PosSemidef := posSemidef_of_borderedMatrix hp.2
    have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.2
    let xhat : Fin n → ℝ := fun i ↦ Real.sqrt (p.2 i i)
    have hxhat_mem : xhat ∈ unitBox n := by
      rw [mem_unitBox_iff]
      intro i
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [Real.sqrt_le_left zero_le_one, one_pow]
      exact hp.1 i
    have hx_le_xhat : ∀ i : Fin n, p.1 i ≤ xhat i := by
      intro i
      have hdiag := hschur.diag_nonneg (i := i)
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at hdiag
      calc p.1 i ≤ |p.1 i| := le_abs_self _
        _ = Real.sqrt (p.1 i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (p.2 i i) := Real.sqrt_le_sqrt (by simpa only [sq] using hdiag)
    have hXij_le : ∀ i j : Fin n, p.2 i j ≤ xhat i * xhat j := by
      intro i j
      have hsq : p.2 i j ^ 2 ≤ p.2 i i * p.2 j j := by
        have h1 := mulVec_entry_sq_le_diag_mul_quadForm hX_psd (Pi.single j 1) i
        have hcol : ∀ a : Fin n, (p.2 *ᵥ Pi.single j 1) a = p.2 a j := fun a ↦ by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
          have hs : (∑ k : Fin n, p.2 a k * (if k = j then (1 : ℝ) else 0)) =
              ∑ k : Fin n, if k = j then p.2 a j else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
          rw [hs, Finset.sum_ite_eq']; simp
        have hquad : Pi.single j (1 : ℝ) ⬝ᵥ (p.2 *ᵥ Pi.single j 1) = p.2 j j := by
          rw [single_dotProduct, one_mul, hcol]
        rw [hcol, hquad] at h1
        exact h1
      calc p.2 i j ≤ |p.2 i j| := le_abs_self _
        _ = Real.sqrt (p.2 i j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (p.2 i i * p.2 j j) := Real.sqrt_le_sqrt hsq
        _ = xhat i * xhat j := Real.sqrt_mul (hX_psd.diag_nonneg (i := i)) _
    have hobj_le : quadFun Q c κ xhat ≤ sdpObj Q c κ p := by
      simp only [quadFun_apply_sum, sdpObj_def, frobInner_eq_sum, dotProduct]
      have hlin : ∑ i : Fin n, c i * xhat i ≤ ∑ i : Fin n, c i * p.1 i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hx_le_xhat i) (hc i)
      have hquad : (∑ i : Fin n, ∑ j : Fin n, Q i j * xhat i * xhat j) ≤
          ∑ i : Fin n, ∑ j : Fin n, Q i j * p.2 i j := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          have hsq_eq : xhat i * xhat i = p.2 i i :=
            Real.mul_self_sqrt (hX_psd.diag_nonneg (i := i))
          have heq : Q i i * xhat i * xhat i = Q i i * p.2 i i := by
            rw [mul_assoc, hsq_eq]
          exact heq.le
        · have hmul_le : Q i j * (xhat i * xhat j) ≤ Q i j * p.2 i j :=
            mul_le_mul_of_nonpos_left (hXij_le i j) (hsub i j hij)
          rw [show Q i j * xhat i * xhat j = Q i j * (xhat i * xhat j) by ring]
          exact hmul_le
      linarith
    exact le_trans (qsmbOptVal_le_of_mem Q c κ hxhat_mem) hobj_le

/-- Unconditional tightness of the RLT-strengthened SDP relaxation for all dimensions `n` and all
symmetric submodular `Q` whenever `c ≤ 0`. -/
theorem qsmb_sdp_tight_of_nonpos_linear {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) {c : Fin n → ℝ} (hc : c ≤ 0) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ :=
  le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ)
    ((kim_kojima_sdp_tight n hQ hsub hc κ).symm.trans_le
      (kimKojimaSDPOptVal_le_qsmbSDPOptVal Q c κ))

end KimKojima

section BurerAnstreicher

/-- Optimal value of the full RLT-strengthened SDP relaxation (`\label{pro:BurerAnstreicher}`,
`main1.tex:472–484`). -/
noncomputable def fullRLTSDPOptVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (κ : ℝ) : ℝ :=
  sInf (sdpObj Q c κ '' FullRLTFeasible n)

theorem fullRLTSDPOptVal_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    fullRLTSDPOptVal Q c κ = sInf (sdpObj Q c κ '' FullRLTFeasible n) :=
  rfl

private def flipVec2 (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0, 1 - x 1]

private def flipMat2 (x : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X 0 0, x 0 - X 0 1; x 0 - X 0 1, 1 - 2 * x 1 + X 1 1]

private lemma flipVec2_mem_unitBox {x : Fin 2 → ℝ} (hx : x ∈ unitBox 2) :
    flipVec2 x ∈ unitBox 2 := by
  rw [mem_unitBox_iff] at hx ⊢
  rw [Fin.forall_fin_two]
  refine ⟨hx 0, ?_⟩
  simp only [flipVec2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> linarith [(hx 1).1, (hx 1).2]

private lemma flipVec2_flipVec2 (x : Fin 2 → ℝ) : flipVec2 (flipVec2 x) = x := by
  ext i
  fin_cases i <;> simp [flipVec2]

private lemma quadFun_flip2 {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (c : Fin 2 → ℝ) (κ : ℝ) (x : Fin 2 → ℝ) :
    quadFun !![Q 0 0, -Q 0 1; -Q 1 0, Q 1 1]
      ![c 0 + 2 * Q 0 1, -(c 1 + 2 * Q 1 1)] (κ + Q 1 1 + c 1) (flipVec2 x) =
      quadFun Q c κ x := by
  have hQ10 : Q 1 0 = Q 0 1 := (hQ.apply 1 0).symm
  simp only [quadFun_apply_sum, Fin.sum_univ_two, flipVec2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hQ10]
  ring

private lemma sdpObj_flip2 {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (c : Fin 2 → ℝ) (κ : ℝ) {x : Fin 2 → ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsSymm) :
    sdpObj !![Q 0 0, -Q 0 1; -Q 1 0, Q 1 1]
      ![c 0 + 2 * Q 0 1, -(c 1 + 2 * Q 1 1)] (κ + Q 1 1 + c 1) (flipVec2 x, flipMat2 x X) =
      sdpObj Q c κ (x, X) := by
  have hQ10 : Q 1 0 = Q 0 1 := (hQ.apply 1 0).symm
  have hX10 : X 1 0 = X 0 1 := (hX.apply 1 0).symm
  simp only [sdpObj_mk, frobInner_eq_sum, dotProduct, Fin.sum_univ_two, flipVec2, flipMat2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hQ10, hX10]
  ring

private lemma flipMat2_mem_qsmbSDPFeasible {x : Fin 2 → ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : (x, X) ∈ FullRLTFeasible 2) :
    (flipVec2 x, flipMat2 x X) ∈ qsmbSDPFeasible 2 := by
  rw [mem_fullRLTFeasible_iff] at hp
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hp.2.2.2.isHermitian
  have hX10 : X 1 0 = X 0 1 := (hX_symm.apply 1 0).symm
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [flipMat2, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        flipVec2]
    · exact hp.1 0 0
    · linarith [hp.2.1 0 1]
    · linarith [hp.2.2.1 0 1]
    · linarith [hp.1 1 1]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_borderedMatrix_iff.mpr ?_, fun z ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [flipMat2]
    · let w : Unit ⊕ Fin 2 → ℝ :=
        Sum.elim (fun _ ↦ z (Sum.inl ()) + z (Sum.inr 1)) ![z (Sum.inr 0), -z (Sum.inr 1)]
      have hquad : star z ⬝ᵥ (borderedMatrix (flipVec2 x) (flipMat2 x X) *ᵥ z) =
          star w ⬝ᵥ (borderedMatrix x X *ᵥ w) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fintype.univ_punit, Finset.sum_singleton, Fin.sum_univ_two,
          borderedMatrix_apply₁₁, borderedMatrix_apply₁₂, borderedMatrix_apply₂₁,
          borderedMatrix_apply₂₂, flipVec2, flipMat2, w, Sum.elim_inl, Sum.elim_inr,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hX10]
        ring
      rw [hquad]
      exact hp.2.2.2.dotProduct_mulVec_nonneg w

/-- **Proposition (`\label{pro:BurerAnstreicher}`, Theorem 2 in Anstreicher–Burer 2010,
`main1.tex:472–484`)**: For `n = 2` and an arbitrary symmetric matrix `Q` and vector `c`, the
full RLT-strengthened SDP relaxation is tight for QSMB. -/
theorem burer_anstreicher_sdp_tight_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (c : Fin 2 → ℝ) (κ : ℝ) :
    fullRLTSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  have hbdd : BddBelow (sdpObj Q c κ '' FullRLTFeasible 2) :=
    ((isCompact_qsmbSDPFeasible 2).image (continuous_sdpObj Q c κ)).bddBelow.mono
      (Set.image_mono (fullRLTFeasible_subset_qsmbSDPFeasible 2))
  have hne : (FullRLTFeasible 2).Nonempty :=
    ⟨(0, Matrix.vecMulVec 0 0),
      vecMulVec_mem_fullRLTFeasible (mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)⟩
  have hQ10 : Q 1 0 = Q 0 1 := (hQ.apply 1 0).symm
  refine le_antisymm ?_ ?_
  · obtain ⟨xopt, hxopt⟩ := exists_isQSMBOptimal Q c κ
    rw [hxopt.qsmbOptVal_eq, ← sdpObj_vecMulVec]
    exact csInf_le hbdd ⟨(xopt, Matrix.vecMulVec xopt xopt),
      vecMulVec_mem_fullRLTFeasible hxopt.1, rfl⟩
  · rcases le_or_gt (Q 0 1) 0 with hQ01 | hQ01
    · have hsub : IsSubmodularMatrix Q := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hQ01
        · dsimp; linarith
        · exact absurd rfl hij
      rw [← qsmb_sdp_tight_two hQ hsub c κ]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact csInf_le ((isCompact_qsmbSDPFeasible 2).image (continuous_sdpObj Q c κ)).bddBelow
        ⟨p, fullRLTFeasible_subset_qsmbSDPFeasible 2 hp, rfl⟩
    · let Q' : Matrix (Fin 2) (Fin 2) ℝ := !![Q 0 0, -Q 0 1; -Q 1 0, Q 1 1]
      let c' : Fin 2 → ℝ := ![c 0 + 2 * Q 0 1, -(c 1 + 2 * Q 1 1)]
      let κ' : ℝ := κ + Q 1 1 + c 1
      have hQ'_symm : Q'.IsSymm := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Q', hQ10]
      have hQ'_sub : IsSubmodularMatrix Q' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [Q']; linarith
        · simp [Q', hQ10]; linarith
        · exact absurd rfl hij
      have hopt_eq : qsmbOptVal Q c κ = qsmbOptVal Q' c' κ' := by
        have himg : quadFun Q c κ '' unitBox 2 = quadFun Q' c' κ' '' unitBox 2 := by
          ext v
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨flipVec2 x, flipVec2_mem_unitBox hx, quadFun_flip2 hQ c κ x⟩
          · rintro ⟨y, hy, rfl⟩
            refine ⟨flipVec2 y, flipVec2_mem_unitBox hy, ?_⟩
            simpa only [flipVec2_flipVec2] using (quadFun_flip2 hQ c κ (flipVec2 y)).symm
        exact congrArg sInf himg
      rw [hopt_eq, ← qsmb_sdp_tight_two hQ'_symm hQ'_sub c' κ']
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨⟨x, X⟩, hp, rfl⟩
      have hp' := mem_fullRLTFeasible_iff.mp hp
      have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hp'.2.2.2.isHermitian
      rw [← sdpObj_flip2 hQ c κ hX_symm]
      exact csInf_le ((isCompact_qsmbSDPFeasible 2).image (continuous_sdpObj Q' c' κ')).bddBelow
        ⟨(flipVec2 x, flipMat2 x X), flipMat2_mem_qsmbSDPFeasible hp, rfl⟩

end BurerAnstreicher

section ThreeExamples

/-- Profit `(p - m)ᵀ (a - B p)` in the multi-product pricing problem (`Example 1`, Section 1.1,
`main1.tex:193–226`) with marginal cost vector `m`, demand intercept `a`, and sensitivity
matrix `B`. -/
def multiProductProfit {n : ℕ} (m a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) : ℝ :=
  (p - m) ⬝ᵥ (a - B *ᵥ p)

theorem multiProductProfit_def {n : ℕ} (m a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) :
    multiProductProfit m a B p = (p - m) ⬝ᵥ (a - B *ᵥ p) :=
  rfl

private lemma isSymm_symmPart {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (B + Bᵀ)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma isSubmodularMatrix_symmPart {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_sub : IsSubmodularMatrix B) :
    IsSubmodularMatrix ((1 / 2 : ℝ) • (B + Bᵀ)) := by
  intro i j hij
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  linarith [hB_sub i j hij, hB_sub j i (Ne.symm hij)]

private lemma multiProductProfit_eq_neg_quadFun {n : ℕ} (m a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    multiProductProfit m a B p =
      -quadFun ((1 / 2 : ℝ) • (B + Bᵀ)) (-(a + Bᵀ *ᵥ m)) (m ⬝ᵥ a) p := by
  simp only [multiProductProfit, quadFun_apply_sum, dotProduct, Matrix.mulVec, Pi.sub_apply,
    Pi.neg_apply, Pi.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, p i * (B j i * p j)) =
      ∑ i : Fin n, ∑ j : Fin n, p i * (B i j * p j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_eq : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (B i j + B j i) * p i * p j) =
      ∑ i : Fin n, ∑ j : Fin n, p i * (B i j * p j) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * B i j * p i * p j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, p i * (B i j * p j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * B j i * p i * p j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, p i * (B i j * p j) := by
      rw [← hswap]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
    ring
  have hlin_eq : (∑ i : Fin n, -(a i + ∑ j : Fin n, B j i * m j) * p i) =
      -(∑ i : Fin n, p i * a i) - ∑ i : Fin n, ∑ j : Fin n, m i * B i j * p j := by
    have hlin1 : (∑ i : Fin n, -(a i + ∑ j : Fin n, B j i * m j) * p i) =
        -(∑ i : Fin n, p i * a i) - ∑ i : Fin n, ∑ j : Fin n, B j i * m j * p i := by
      simp only [neg_add_rev, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_mul]
      have hpa : (∑ i : Fin n, a i * p i) = ∑ i : Fin n, p i * a i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hpa]
      ring
    have hlin2 : (∑ i : Fin n, ∑ j : Fin n, B j i * m j * p i) =
        ∑ i : Fin n, ∑ j : Fin n, m i * B i j * p j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin1, hlin2]
  rw [hquad_eq, hlin_eq]
  ring

private lemma sSup_multiProductProfit_eq_neg_sInf {n : ℕ} {l u : Fin n → ℝ} (hlu : l ≤ u)
    (m a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    let Bsym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
    let c_eff : Fin n → ℝ := -(a + Bᵀ *ᵥ m)
    sSup (multiProductProfit m a B '' Set.Icc l u) =
      -sInf (quadFun Bsym c_eff (m ⬝ᵥ a) '' Set.Icc l u) := by
  intro Bsym c_eff
  have himg : multiProductProfit m a B '' Set.Icc l u =
      Neg.neg '' (quadFun Bsym c_eff (m ⬝ᵥ a) '' Set.Icc l u) := by
    ext v
    simp only [Set.mem_image, multiProductProfit_eq_neg_quadFun]
    exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨quadFun Bsym c_eff (m ⬝ᵥ a) p, ⟨p, hp, rfl⟩, hv⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hv⟩ ↦ ⟨p, hp, hv⟩⟩
  have hne_box : (Set.Icc l u).Nonempty := ⟨l, Set.left_mem_Icc.mpr hlu⟩
  have hne_im : (quadFun Bsym c_eff (m ⬝ᵥ a) '' Set.Icc l u).Nonempty := hne_box.image _
  have hbdd_lo : BddBelow (quadFun Bsym c_eff (m ⬝ᵥ a) '' Set.Icc l u) :=
    (isCompact_Icc.image (continuous_quadFun Bsym c_eff (m ⬝ᵥ a))).bddBelow
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne_im.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    linarith [csInf_le hbdd_lo hv]
  · rw [neg_le]
    refine le_csInf hne_im fun v hv ↦ ?_
    rw [neg_le]
    obtain ⟨M, hM⟩ := hbdd_lo
    exact le_csSup ⟨-M, by rintro _ ⟨w, hw, rfl⟩; exact neg_le_neg (hM hw)⟩ ⟨v, hv, rfl⟩

private lemma sInf_quadFun_Icc_eq_qsmbOptVal {n : ℕ} {l u : Fin n → ℝ} (hlu : l ≤ u)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    sInf (quadFun Q c κ '' Set.Icc l u) =
      qsmbOptVal (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) := by
  have himg : quadFun Q c κ '' Set.Icc l u =
      quadFun (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) '' unitBox n := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := exists_boxAffineMap_eq hy
      exact ⟨x, mem_unitBox_iff.mpr hx, (quadFun_comp_boxAffineMap l u Q c κ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨boxAffineMap l u x, boxAffineMap_mem_Icc hlu (mem_unitBox_iff.mp hx),
        quadFun_comp_boxAffineMap l u Q c κ x⟩
  rw [himg]
  rfl

/-- **Example 1 (`Section 1.1`, `main1.tex:193–226`, general-`n` SDP upper bound)**:
For all dimensions `n` and price boxes `[l, u]` (`l ≤ u`), the maximum multi-product profit
`sup { (p - m)ᵀ (a - B p) : p ∈ [l, u] }` is bounded above by the negative optimal value of
the box-normalized RLT-strengthened SDP relaxation. -/
theorem multiProductPricing_with_cost_le_sdp {n : ℕ} {l u : Fin n → ℝ} (hlu : l ≤ u)
    (m a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    let Bsym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
    let c_eff : Fin n → ℝ := -(a + Bᵀ *ᵥ m)
    sSup (multiProductProfit m a B '' Set.Icc l u) ≤
      -qsmbSDPOptVal (boxScaledMatrix l u Bsym) (boxScaledVec l u Bsym c_eff)
        (quadFun Bsym c_eff (m ⬝ᵥ a) l) := by
  intro Bsym c_eff
  rw [sSup_multiProductProfit_eq_neg_sInf hlu m a B,
    sInf_quadFun_Icc_eq_qsmbOptVal hlu Bsym c_eff (m ⬝ᵥ a)]
  exact neg_le_neg (qsmbSDPOptVal_le_qsmbOptVal _ _ _)

/-- **Example 1 (`Section 1.1`, `main1.tex:193–226`, exact SDP representation under
`QSMBSDPTightAt n`)**: When `IsSubmodularMatrix B` and `QSMBSDPTightAt n`, the maximum
multi-product profit with marginal cost `m` equals the negative SDP optimal value. -/
theorem multiProductPricing_with_cost_sdp_exact {n : ℕ} (htight : QSMBSDPTightAt n)
    {l u : Fin n → ℝ} (hlu : l ≤ u)
    (m a : Fin n → ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB_sub : IsSubmodularMatrix B) :
    let Bsym := (1 / 2 : ℝ) • (B + Bᵀ)
    let c_eff := -(a + Bᵀ *ᵥ m)
    sSup (multiProductProfit m a B '' Set.Icc l u) =
      -qsmbSDPOptVal (boxScaledMatrix l u Bsym) (boxScaledVec l u Bsym c_eff)
        (quadFun Bsym c_eff (m ⬝ᵥ a) l) := by
  intro Bsym c_eff
  rw [sSup_multiProductProfit_eq_neg_sInf hlu m a B,
    ← box_qsmb_sdp_tight_of_tightAt htight hlu (isSymm_symmPart B)
      (isSubmodularMatrix_symmPart hB_sub) c_eff (m ⬝ᵥ a)]

/-- **Example 1 (`Section 1.1`, `main1.tex:193–226`, unconditional exactness for `n ≤ 3`)**:
For `n ≤ 3` and any substitute-product demand sensitivity matrix `B` (`IsSubmodularMatrix B`),
the maximum multi-product profit `sup { (p - m)ᵀ (a - B p) : p ∈ [l, u] }` equals the negative
optimal value of the box-normalized RLT-strengthened SDP relaxation unconditionally via Theorem
1. -/
theorem multiProductPricing_with_cost_sdp_exact_of_le_three {n : ℕ} (hn : n ≤ 3)
    {l u : Fin n → ℝ} (hlu : l ≤ u)
    (m a : Fin n → ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB_sub : IsSubmodularMatrix B) :
    let Bsym := (1 / 2 : ℝ) • (B + Bᵀ)
    let c_eff := -(a + Bᵀ *ᵥ m)
    sSup (multiProductProfit m a B '' Set.Icc l u) =
      -qsmbSDPOptVal (boxScaledMatrix l u Bsym) (boxScaledVec l u Bsym c_eff)
        (quadFun Bsym c_eff (m ⬝ᵥ a) l) :=
  multiProductPricing_with_cost_sdp_exact (qsmb_sdp_tight_of_le_three hn) hlu m a hB_sub

/-- **Example 1 (Zero-cost multi-product pricing with substitutes and linear demand)**:
Specializing `multiProductPricing_with_cost_sdp_exact` to zero marginal cost `m = 0`, the
maximum revenue `sup { pᵀ (a - B p) : p ∈ [l, u] }` over a price box `[l, u]` (`l ≤ u`)
is given by the negative optimal value of an explicit RLT-strengthened SDP whenever
`QSMBSDPTightAt n` holds (in particular, unconditionally for `n ≤ 3`). -/
theorem multiProductPricing_sdp_exact {n : ℕ} (htight : QSMBSDPTightAt n)
    {l u : Fin n → ℝ} (hlu : l ≤ u)
    (a : Fin n → ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB_sub : IsSubmodularMatrix B) :
    let Bsym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
    sSup ((fun p : Fin n → ℝ ↦ p ⬝ᵥ (a - B *ᵥ p)) '' Set.Icc l u) =
      -qsmbSDPOptVal (boxScaledMatrix l u Bsym) (boxScaledVec l u Bsym (-a))
        (quadFun Bsym (-a) 0 l) := by
  intro Bsym
  have hfn : (fun p : Fin n → ℝ ↦ p ⬝ᵥ (a - B *ᵥ p)) = multiProductProfit 0 a B := by
    ext p
    simp [multiProductProfit]
  have hceff : -(a + Bᵀ *ᵥ (0 : Fin n → ℝ)) = -a := by simp
  have hm0 : (0 : Fin n → ℝ) ⬝ᵥ a = 0 := zero_dotProduct a
  dsimp only [Bsym]
  rw [hfn, multiProductPricing_with_cost_sdp_exact htight hlu 0 a hB_sub]
  simp only [hceff, hm0]

end ThreeExamples

section PricingInstance

/-- Demand intercept vector `a` for the Section 5.2 (`\label{sec:pricing}`,
`main1.tex:1615–1621`) mobile data bundle pricing instance (`n = 3`). -/
def pricingA : Fin 3 → ℝ := ![208, 220, 342]

/-- Demand sensitivity matrix `B` for the Section 5.2 (`\label{sec:pricing}`,
`main1.tex:1623–1628`) mobile data bundle pricing instance (`n = 3`). -/
noncomputable def pricingB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![25, -20, -1; -3, 4, -(1 / 4); -1, -(1 / 4), 8]

/-- Marginal cost vector `m` (`Table \ref{tab:P1}`, `main1.tex:1640–1644`). -/
def pricingM : Fin 3 → ℝ := ![3, 8, 14]

/-- Lower price bounds `l` (`Table \ref{tab:P1}`, `main1.tex:1640–1644`). -/
def pricingL : Fin 3 → ℝ := ![6, 14, 24]

/-- Upper price bounds `u` (`Table \ref{tab:P1}`, `main1.tex:1640–1644`). -/
def pricingU : Fin 3 → ℝ := ![10, 22, 36]

/-- Baseline prices (`Table \ref{tab:P1}`, `main1.tex:1640–1644`). -/
def pricingBaseline : Fin 3 → ℝ := ![8, 18, 32]

/-- Optimal prices `p*` (`main1.tex:1656–1661`). -/
def pricingOpt : Fin 3 → ℝ := ![10, 22, 30]

/-- `pricingB` has nonpositive off-diagonal entries (`IsSubmodularMatrix`). -/
theorem isSubmodularMatrix_pricingB : IsSubmodularMatrix pricingB := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | norm_num [pricingB]

/-- The symmetrized demand matrix `(B + Bᵀ) / 2` is indefinite (`main1.tex:1649–1650`),
certified at `v = (1, 2, 0)` where `vᵀ ((B + Bᵀ) / 2) v = -5 < 0`. -/
theorem not_posSemidef_pricingB_symm :
    ¬ ((1 / 2 : ℝ) • (pricingB + pricingBᵀ)).PosSemidef := by
  intro hpsd
  let v : Fin 3 → ℝ := ![1, 2, 0]
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (((1 / 2 : ℝ) • (pricingB + pricingBᵀ)) *ᵥ v) = -5 := by
    simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, pricingB]
    norm_num
  linarith

/-- Demands `d(p) = a - B p` are nonnegative on the entire admissible box `[pricingL, pricingU]`
(`main1.tex:1634`). -/
theorem pricingDemand_nonneg :
    ∀ p ∈ Set.Icc pricingL pricingU, ∀ i, 0 ≤ (pricingA - pricingB *ᵥ p) i := by
  intro p hp i
  have h0_lo : 6 ≤ p 0 := by simpa [pricingL] using hp.1 0
  have h0_hi : p 0 ≤ 10 := by simpa [pricingU] using hp.2 0
  have h1_lo : 14 ≤ p 1 := by simpa [pricingL] using hp.1 1
  have h1_hi : p 1 ≤ 22 := by simpa [pricingU] using hp.2 1
  have h2_lo : 24 ≤ p 2 := by simpa [pricingL] using hp.1 2
  have h2_hi : p 2 ≤ 36 := by simpa [pricingU] using hp.2 2
  fin_cases i <;>
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      pricingA, pricingB, Matrix.of_apply] <;>
    norm_num <;>
    linarith

/-- Baseline profit equals `5573` (thousand dollars, i.e., `$5.573M` per month,
`main1.tex:1650–1651`). -/
theorem pricingBaseline_profit :
    multiProductProfit pricingM pricingA pricingB pricingBaseline = 5573 := by
  simp only [multiProductProfit, dotProduct, Matrix.mulVec, Pi.sub_apply, Fin.sum_univ_three,
    pricingM, pricingA, pricingB, pricingBaseline]
  norm_num

/-- Optimal demand vector `d(p*) = (428, 169.5, 117.5)` (`main1.tex:1663–1668`). -/
theorem pricingOpt_demand :
    pricingA - pricingB *ᵥ pricingOpt = ![428, 339 / 2, 235 / 2] := by
  ext i
  fin_cases i <;>
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      pricingA, pricingB, pricingOpt] <;>
    norm_num

/-- Optimal profit at `pricingOpt` equals `7249` (thousand dollars, i.e., `$7.249M` per month,
`main1.tex:1670–1694`). -/
theorem pricingOpt_profit :
    multiProductProfit pricingM pricingA pricingB pricingOpt = 7249 := by
  simp only [multiProductProfit, dotProduct, Matrix.mulVec, Pi.sub_apply, Fin.sum_univ_three,
    pricingM, pricingA, pricingB, pricingOpt]
  norm_num

/-- `pricingOpt = (10, 22, 30)` is the global maximizer of profit over `[pricingL, pricingU]`
with profit `7249` (`Section 5.2`, `main1.tex:1652–1671`). -/
theorem pricingOpt_is_global_max :
    ∀ p ∈ Set.Icc pricingL pricingU,
      multiProductProfit pricingM pricingA pricingB p ≤ 7249 := by
  intro p hp
  have h0_hi : p 0 ≤ 10 := by simpa [pricingU] using hp.2 0
  have h1_lo : 14 ≤ p 1 := by simpa [pricingL] using hp.1 1
  have h1_hi : p 1 ≤ 22 := by simpa [pricingU] using hp.2 1
  have h2_lo : 24 ≤ p 2 := by simpa [pricingL] using hp.1 2
  let s0 : ℝ := 10 - p 0
  let s1 : ℝ := 22 - p 1
  let t2 : ℝ := p 2 - 30
  have hs0 : 0 ≤ s0 := by dsimp [s0]; linarith
  have hs1 : 0 ≤ s1 := by dsimp [s1]; linarith
  have hs1_le : s1 ≤ 8 := by dsimp [s1]; linarith
  have ht2_ge : -6 ≤ t2 := by dsimp [t2]; linarith
  have hprof : multiProductProfit pricingM pricingA pricingB p =
      7249 - (25 * s0 ^ 2 + 4 * s1 ^ 2 + 8 * t2 ^ 2 +
        s0 * (311 - 23 * s1 + 2 * t2) + s1 * (515 + t2) / 2) := by
    simp only [multiProductProfit, dotProduct, Matrix.mulVec, Pi.sub_apply, Fin.sum_univ_three,
      pricingM, pricingA, pricingB, s0, s1, t2]
    norm_num
    ring
  have hterm1 : 0 ≤ s0 * (311 - 23 * s1 + 2 * t2) := mul_nonneg hs0 (by linarith)
  have hterm2 : 0 ≤ s1 * (515 + t2) / 2 :=
    div_nonneg (mul_nonneg hs1 (by linarith)) (by norm_num)
  linarith [sq_nonneg s0, sq_nonneg s1, sq_nonneg t2]

/-- Exact SDP optimal value `-7249` and maximum profit `7249` for the Section 5.2
(`\label{sec:pricing}`, `main1.tex:1610–1697`) `n = 3` pricing instance via
`multiProductPricing_with_cost_sdp_exact_of_le_three`. -/
theorem pricing_sdp_exact_val :
    let Bsym : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (pricingB + pricingBᵀ)
    let c_eff : Fin 3 → ℝ := -(pricingA + pricingBᵀ *ᵥ pricingM)
    qsmbSDPOptVal (boxScaledMatrix pricingL pricingU Bsym)
      (boxScaledVec pricingL pricingU Bsym c_eff)
      (quadFun Bsym c_eff (pricingM ⬝ᵥ pricingA) pricingL) = -7249 ∧
    sSup (multiProductProfit pricingM pricingA pricingB '' Set.Icc pricingL pricingU) = 7249 := by
  intro Bsym c_eff
  have hlu : pricingL ≤ pricingU := by
    intro i
    fin_cases i <;> norm_num [pricingL, pricingU]
  have hopt_mem : pricingOpt ∈ Set.Icc pricingL pricingU := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> norm_num [pricingL, pricingU, pricingOpt]
  have hsup :
      sSup (multiProductProfit pricingM pricingA pricingB '' Set.Icc pricingL pricingU) = 7249 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨7249, ⟨pricingOpt, hopt_mem, pricingOpt_profit⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact pricingOpt_is_global_max p hp
    · refine le_csSup ⟨7249, ?_⟩ ⟨pricingOpt, hopt_mem, pricingOpt_profit⟩
      rintro _ ⟨p, hp, rfl⟩
      exact pricingOpt_is_global_max p hp
  have hexact := multiProductPricing_with_cost_sdp_exact_of_le_three (n := 3) (le_refl 3)
    hlu pricingM pricingA isSubmodularMatrix_pricingB
  dsimp only at hexact
  exact ⟨by linarith, hsup⟩

end PricingInstance

end Papers.arxiv_2504_03996
