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

public import Papers.arxiv_2504_03996.QSMBVerification

/-!
# Low-Dimensional and Convex Tightness Theorems for QSMB

This module establishes unsigned higher-rank tangent ray steps (`exists_rankTwo_ray_step_of_wH`),
full-rank dimension-counting tangent directions (`exists_fullRank_tangent`), and unconditional
SDP tightness for `n = 2` (`qsmb_sdp_tight_two`) and positive semidefinite `Q`
(`qsmb_sdp_tight_of_posSemidef`) for Burer, Natarajan, and Willemsen (`arXiv:2504.03996v3`).

## Main declarations

- `Papers.arxiv_2504_03996.qsmb_sdp_tight_two`: Unconditional tightness of the RLT-strengthened
  SDP relaxation for `n = 2` and all symmetric submodular `Q` and arbitrary `c ∈ ℝ²`.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_posSemidef`: Unconditional tightness for all
  dimensions `n` and arbitrary `c` when `Q` is positive semidefinite.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section QSMBLowDim

/-- Unsigned higher-rank ray-exit step along `(w, ΔY) = (U *ᵥ α, U * S_r * Uᵀ)` for any nonzero
tangent pair `(α, S_r)` preserving all active RLT constraints. -/
private lemma exists_rankTwo_ray_step_of_wH {n r : ℕ} (hr1 : 1 ≤ r)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} {c₀ : Fin n → ℝ} {κ₀ : ℝ}
    {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y))
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    {U : Matrix (Fin n) (Fin r) ℝ} (hUU : U * Uᵀ = Y)
    (hkerU : LinearMap.ker U.mulVecLin = ⊥)
    (hkerY : LinearMap.ker Y.mulVecLin = LinearMap.ker Uᵀ.mulVecLin)
    (hsurj : ∀ z : Fin r → ℝ, ∃ v : Fin n → ℝ, Uᵀ *ᵥ v = z)
    (α : Fin r → ℝ) (S_r : Matrix (Fin r) (Fin r) ℝ) (hSr_symm : S_r.IsSymm)
    (hne : α ≠ 0 ∨ S_r ≠ 0)
    (hact : ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
      x a * (U *ᵥ α) b + (U *ᵥ α) a * x b + (U * S_r * Uᵀ) a b - (U *ᵥ α) a = 0) :
    ∃ (x₁ : Fin n → ℝ) (Y₁ : Matrix (Fin n) (Fin n) ℝ),
      IsQSMBSDPOptimal Q₀ c₀ κ₀ (x₁, Matrix.vecMulVec x₁ x₁ + Y₁) ∧
      (∀ a b : Fin n, (Matrix.vecMulVec x x + Y) a b = x a →
        (Matrix.vecMulVec x₁ x₁ + Y₁) a b = x₁ a) ∧
      LinearMap.ker Y.mulVecLin ≤ LinearMap.ker Y₁.mulVecLin ∧
      (Y₁ = 0 ∨ (∃ j : Fin n, x₁ j = 0 ∨ x₁ j = 1) ∨
        (activeRLTSet x Y).card < (activeRLTSet x₁ Y₁).card ∨
        Module.finrank ℝ (LinearMap.ker Y.mulVecLin) <
          Module.finrank ℝ (LinearMap.ker Y₁.mulVecLin)) := by
  by_cases hα0 : α = 0
  · have hSr0 : S_r ≠ 0 := hne.resolve_left (not_not.mpr hα0)
    rcases exists_neg_quadForm_of_isSymm_ne_zero hSr_symm hSr0 with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact exists_rankTwo_ray_step_signed hr1 hopt hx hY hUU hkerU hkerY hsurj
        α S_r hSr_symm (Or.inr ⟨z, hz⟩) hact
    · have hneg_symm : (-S_r).IsSymm := by
        ext p q; simp [hSr_symm.apply p q]
      have hact_neg : ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
          x a * (U *ᵥ (-α)) b + (U *ᵥ (-α)) a * x b +
            (U * (-S_r) * Uᵀ) a b - (U *ᵥ (-α)) a = 0 := by
        intro a b hab
        have h1 := hact a b hab
        simp only [Matrix.mulVec_neg, Matrix.mul_neg, Matrix.neg_mul, Pi.neg_apply,
          Matrix.neg_apply]
        linarith
      exact exists_rankTwo_ray_step_signed hr1 hopt hx hY hUU hkerU hkerY hsurj
        (-α) (-S_r) hneg_symm (Or.inr ⟨z, hz⟩) hact_neg
  · exact exists_rankTwo_ray_step_signed hr1 hopt hx hY hUU hkerU hkerY hsurj
      α S_r hSr_symm (Or.inl hα0) hact

/-- When `rank(Y) = n` (`n ≥ 1`) and `0 < x j < 1`, dimension counting on active RLT constraints
yields a nontrivial tangent direction `(α, S_r)` preserving all active RLT equations. -/
private lemma exists_fullRank_tangent {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    (hrlt : RLTUpperBound x (Matrix.vecMulVec x x + Y))
    (hrank : Module.finrank ℝ (LinearMap.range Y.mulVecLin) = n) :
    let r : ℕ := Module.finrank ℝ (LinearMap.range Y.mulVecLin)
    ∀ (U : Matrix (Fin n) (Fin r) ℝ),
      ∃ (α : Fin r → ℝ) (S_r : Matrix (Fin r) (Fin r) ℝ),
        S_r.IsSymm ∧ (α ≠ 0 ∨ S_r ≠ 0) ∧
        ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
          x a * (U *ᵥ α) b + (U *ᵥ α) a * x b + (U * S_r * Uᵀ) a b - (U *ᵥ α) a = 0 := by
  intro r U
  have hkerY : LinearMap.ker Y.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have hsum := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at hsum
    omega
  have hcard_lt : (activeRLTSet x Y).card < r + r * (r + 1) / 2 := by
    rw [show r = n from hrank]
    exact activeRLT_card_lt_of_ker_eq_bot hn hx hY hrlt hkerY
  let UpperIdx := {pq : Fin r × Fin r // pq.1.1 ≤ pq.2.1}
  let Param := (Fin r → ℝ) × (UpperIdx → ℝ)
  let unpackS : (UpperIdx → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun s ↦
    Matrix.of fun p q ↦
      if h : p.1 ≤ q.1 then s ⟨(p, q), h⟩ else s ⟨(q, p), le_of_not_ge h⟩
  have hunpack_symm : ∀ s : UpperIdx → ℝ, (unpackS s).IsSymm := by
    intro s; ext p q
    simp only [Matrix.transpose_apply, unpackS, Matrix.of_apply]
    by_cases hpq : p.1 ≤ q.1
    · by_cases hqp : q.1 ≤ p.1
      · have heq : p = q := Fin.ext (le_antisymm hpq hqp)
        subst heq; simp
      · simp [hpq, hqp]
    · have hqp : q.1 ≤ p.1 := le_of_not_ge hpq
      simp [hpq, hqp]
  let L_act : Param →ₗ[ℝ] (activeRLTSet x Y → ℝ) :=
    { toFun := fun θ ab ↦
        x ab.1.1 * (U *ᵥ θ.1) ab.1.2 + (U *ᵥ θ.1) ab.1.1 * x ab.1.2 +
          (U * unpackS θ.2 * Uᵀ) ab.1.1 ab.1.2 - (U *ᵥ θ.1) ab.1.1
      map_add' := by
        rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
        ext ab
        dsimp only [Param]
        have hS_add : unpackS (s₁ + s₂) = unpackS s₁ + unpackS s₂ := by
          ext p q; simp only [unpackS, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
          split_ifs <;> rfl
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, hS_add,
          Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        ring
      map_smul' := by
        rintro c ⟨a, s⟩
        ext ab
        dsimp only [Param]
        have hS_smul : unpackS (c • s) = c • unpackS s := by
          ext p q; simp only [unpackS, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
            smul_eq_mul]
          split_ifs <;> rfl
        simp only [Pi.smul_apply, Prod.smul_mk, Matrix.mulVec_smul, hS_smul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hupper_card : Fintype.card UpperIdx = r * (r + 1) / 2 := by
    let upper := Finset.univ.filter fun pq : Fin r × Fin r ↦ pq.1.1 ≤ pq.2.1
    let lower := Finset.univ.filter fun pq : Fin r × Fin r ↦ pq.2.1 ≤ pq.1.1
    have hswap : lower.card = upper.card :=
      Finset.card_bij (fun pq _ ↦ (pq.2, pq.1))
        (fun pq hpq ↦ by
          simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
          exact hpq)
        (fun pq₁ _ pq₂ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
        (fun pq hpq ↦ ⟨(pq.2, pq.1), by
          simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
          exact hpq, rfl⟩)
    have hsum : upper.card + lower.card = r * r + r := by
      rw [← Finset.card_union_add_card_inter upper lower]
      have hunion : upper ∪ lower = Finset.univ := by
        ext ⟨p, q⟩
        simp only [upper, lower, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_total p.1 q.1)
      have hinter : upper ∩ lower = Finset.univ.image (fun p : Fin r ↦ (p, p)) := by
        ext ⟨p, q⟩
        simp only [upper, lower, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨p, Prod.ext rfl (Fin.ext (le_antisymm h1 h2))⟩
        · rintro ⟨i, hi⟩; rcases Prod.ext_iff.mp hi with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
      rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Finset.card_image_of_injective _ (fun i j h ↦ (Prod.ext_iff.mp h).1)]
      simp
    have hcard_eq : Fintype.card UpperIdx = upper.card := Fintype.card_subtype _
    have hmul : r * (r + 1) = r * r + r := by ring
    omega
  have hfin_lt : Module.finrank ℝ (activeRLTSet x Y → ℝ) < Module.finrank ℝ Param := by
    rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_pi, hupper_card]
    exact hcard_lt
  have hker_ne : LinearMap.ker L_act ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L_act := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨θ, hθ_mem, hθ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨θ.1, unpackS θ.2, hunpack_symm θ.2, ?_, fun a b hab ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    apply hθ_ne
    ext
    · exact congrFun hboth.1 _
    · rename_i idx
      have h0 := congrFun (congrFun hboth.2 idx.1.1) idx.1.2
      simp only [unpackS, Matrix.of_apply, Matrix.zero_apply] at h0
      rw [dite_eq_left idx.2] at h0
      exact h0
  · exact congrFun hθ_mem ⟨(a, b), hab⟩

/-- Unconditional tightness of the RLT-strengthened SDP relaxation for `n = 2`, all symmetric
submodular `2 × 2` matrices `Q`, and arbitrary `c ∈ ℝ²`. -/
theorem qsmb_sdp_tight_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (hsub : IsSubmodularMatrix Q) (c : Fin 2 → ℝ) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  by_contra hne_tight
  have hQ01_le : Q 0 1 ≤ 0 := hsub 0 1 (by decide)
  rcases eq_or_lt_of_le hQ01_le with hQ01_eq | hQ01_lt
  · apply hne_tight
    refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
    have hQ10_eq : Q 1 0 = 0 := (hQ.apply 1 0).symm.trans hQ01_eq
    let Q₀ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Q 0 0
    let c₀ : Fin 1 → ℝ := fun _ ↦ c 0
    let Q₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Q 1 1
    let c₁ : Fin 1 → ℝ := fun _ ↦ c 1
    obtain ⟨y₀, hy₀_opt⟩ := exists_isQSMBOptimal Q₀ c₀ κ
    obtain ⟨y₁, hy₁_opt⟩ := exists_isQSMBOptimal Q₁ c₁ 0
    have hy_mem : (![y₀ 0, y₁ 0] : Fin 2 → ℝ) ∈ unitBox 2 := by
      rw [mem_unitBox_iff]
      intro i
      fin_cases i
      · exact mem_unitBox_iff.mp hy₀_opt.1 0
      · exact mem_unitBox_iff.mp hy₁_opt.1 0
    have hquad_split : quadFun Q c κ ![y₀ 0, y₁ 0] =
        quadFun Q₀ c₀ κ y₀ + quadFun Q₁ c₁ 0 y₁ := by
      rw [quadFun_apply_sum, quadFun_apply_sum, quadFun_apply_sum]
      simp [Q₀, c₀, Q₁, c₁, Fin.sum_univ_two, hQ01_eq, hQ10_eq]
      ring
    refine le_csInf ((nonempty_qsmbSDPFeasible 2).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    let p₀ : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ :=
      (fun _ ↦ p.1 0, fun _ _ ↦ p.2 0 0)
    let p₁ : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ :=
      (fun _ ↦ p.1 1, fun _ _ ↦ p.2 1 1)
    have hp₀_feas : p₀ ∈ qsmbSDPFeasible 1 := by
      refine ⟨fun _ _ ↦ hp.1 0 0, ?_⟩
      have hsubm : borderedMatrix p₀.1 p₀.2 =
          (borderedMatrix p.1 p.2).submatrix
            (Sum.map id (fun _ : Fin 1 ↦ (0 : Fin 2)))
            (Sum.map id (fun _ : Fin 1 ↦ (0 : Fin 2))) := by
        ext a b
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k
        · rw [Matrix.submatrix_apply, Sum.map_inl, id, borderedMatrix_apply₁₁,
            borderedMatrix_apply₁₁]
        · rw [Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, id, borderedMatrix_apply₁₂,
            borderedMatrix_apply₁₂]
        · rw [Matrix.submatrix_apply, Sum.map_inr, Sum.map_inl, id, borderedMatrix_apply₂₁,
            borderedMatrix_apply₂₁]
        · rw [Matrix.submatrix_apply, Sum.map_inr, Sum.map_inr, borderedMatrix_apply₂₂,
            borderedMatrix_apply₂₂]
      rw [hsubm]; exact hp.2.submatrix _
    have hp₁_feas : p₁ ∈ qsmbSDPFeasible 1 := by
      refine ⟨fun _ _ ↦ hp.1 1 1, ?_⟩
      have hsubm : borderedMatrix p₁.1 p₁.2 =
          (borderedMatrix p.1 p.2).submatrix
            (Sum.map id (fun _ : Fin 1 ↦ (1 : Fin 2)))
            (Sum.map id (fun _ : Fin 1 ↦ (1 : Fin 2))) := by
        ext a b
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k
        · rw [Matrix.submatrix_apply, Sum.map_inl, id, borderedMatrix_apply₁₁,
            borderedMatrix_apply₁₁]
        · rw [Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, id, borderedMatrix_apply₁₂,
            borderedMatrix_apply₁₂]
        · rw [Matrix.submatrix_apply, Sum.map_inr, Sum.map_inl, id, borderedMatrix_apply₂₁,
            borderedMatrix_apply₂₁]
        · rw [Matrix.submatrix_apply, Sum.map_inr, Sum.map_inr, borderedMatrix_apply₂₂,
            borderedMatrix_apply₂₂]
      rw [hsubm]; exact hp.2.submatrix _
    have hle₀ : quadFun Q₀ c₀ κ y₀ ≤ sdpObj Q₀ c₀ κ p₀ := by
      rw [← hy₀_opt.qsmbOptVal_eq, ← qsmb_sdp_tight_one Q₀ c₀ κ]
      exact csInf_le
        ((isCompact_qsmbSDPFeasible 1).image (continuous_sdpObj Q₀ c₀ κ)).bddBelow
        ⟨p₀, hp₀_feas, rfl⟩
    have hle₁ : quadFun Q₁ c₁ 0 y₁ ≤ sdpObj Q₁ c₁ 0 p₁ := by
      rw [← hy₁_opt.qsmbOptVal_eq, ← qsmb_sdp_tight_one Q₁ c₁ 0]
      exact csInf_le
        ((isCompact_qsmbSDPFeasible 1).image (continuous_sdpObj Q₁ c₁ 0)).bddBelow
        ⟨p₁, hp₁_feas, rfl⟩
    have hsdp_split : sdpObj Q₀ c₀ κ p₀ + sdpObj Q₁ c₁ 0 p₁ = sdpObj Q c κ p := by
      rw [sdpObj_def, sdpObj_def, sdpObj_def,
        frobInner_eq_sum, frobInner_eq_sum, frobInner_eq_sum]
      simp [dotProduct, Q₀, c₀, Q₁, c₁, p₀, p₁, Fin.sum_univ_two, hQ01_eq, hQ10_eq]
      ring
    exact le_trans (qsmbOptVal_le_of_mem Q c κ hy_mem) (by linarith)
  have hno_bd : ∀ p ∈ optFace Q c κ, ∀ j : Fin 2, 0 < p.1 j ∧ p.1 j < 1 := by
    intro p hp j
    have hp_opt := mem_optFace_iff.mp hp
    have hx_box := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hp_opt.1) j
    refine ⟨lt_of_le_of_ne hx_box.1 fun hj0 ↦ ?_, lt_of_le_of_ne hx_box.2 fun hj1 ↦ ?_⟩
    · apply hne_tight
      refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
      rw [hp_opt.qsmbSDPOptVal_eq]
      let Qhat : Matrix (Fin 1) (Fin 1) ℝ := Q.submatrix j.succAbove j.succAbove
      let chat : Fin 1 → ℝ := fun a ↦ c (j.succAbove a)
      let phat := (fun a : Fin 1 ↦ p.1 (j.succAbove a), p.2.submatrix j.succAbove j.succAbove)
      have hphat_feas : phat ∈ qsmbSDPFeasible 1 := by
        refine ⟨fun a b ↦ hp_opt.1.1 (j.succAbove a) (j.succAbove b), ?_⟩
        have hsubm : borderedMatrix phat.1 phat.2 =
            (borderedMatrix p.1 p.2).submatrix
              (Sum.map id j.succAbove) (Sum.map id j.succAbove) := by
          ext a b
          rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k <;>
            simp [phat, Matrix.submatrix_apply]
        rw [hsubm]; exact hp_opt.1.2.submatrix (Sum.map id j.succAbove)
      obtain ⟨xhat, hxhat_opt⟩ := exists_isQSMBOptimal Qhat chat κ
      have hle1 : quadFun Qhat chat κ xhat ≤ sdpObj Qhat chat κ phat := by
        rw [← hxhat_opt.qsmbOptVal_eq, ← qsmb_sdp_tight_one Qhat chat κ]
        exact csInf_le
          ((isCompact_qsmbSDPFeasible 1).image (continuous_sdpObj Qhat chat κ)).bddBelow
          ⟨phat, hphat_feas, rfl⟩
      have hx_mem : Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat ∈ unitBox 2 := by
        rw [mem_unitBox_iff]
        intro i
        refine Fin.succAboveCases j ?_ ?_ i
        · simp [Fin.insertNth_apply_same]
        · intro a; simpa [Fin.insertNth_apply_succAbove] using mem_unitBox_iff.mp hxhat_opt.1 a
      have hobj_eq : sdpObj Q c κ p = sdpObj Qhat chat κ phat := by
        have hX_symm : p.2.IsSymm := isSymm_borderedMatrix_iff.mp hp_opt.1.2.isHermitian
        have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp_opt.1.2
        have hXjj : p.2 j j = 0 := by
          have hd := hschur.diag_nonneg (i := j)
          simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg, ← hj0] at hd
          linarith [hp_opt.1.1 j j]
        have hX_row : ∀ k : Fin 2, p.2 j k = 0 := by
          intro k
          by_cases hkj : k = j
          · subst hkj; exact hXjj
          · have hquad : ∀ t : ℝ, 0 ≤ (fun a ↦ if a = j then t else if a = k then 1 else 0) ⬝ᵥ
                ((p.2 - Matrix.vecMulVec p.1 p.1) *ᵥ
                  (fun a ↦ if a = j then t else if a = k then 1 else 0)) := fun t ↦ by
              simpa only [star_trivial] using
                hschur.dotProduct_mulVec_nonneg
                  (fun a ↦ if a = j then t else if a = k then 1 else 0)
            have hcalc : ∀ t : ℝ, (fun a ↦ if a = j then t else if a = k then 1 else 0) ⬝ᵥ
                ((p.2 - Matrix.vecMulVec p.1 p.1) *ᵥ
                  (fun a ↦ if a = j then t else if a = k then 1 else 0)) =
                2 * t * p.2 j k + (p.2 k k - p.1 k ^ 2) := by
              intro t
              simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply]
              rw [Fintype.sum_eq_add j k (Ne.symm hkj)]
              · have h1 : (∑ l, (p.2 j l - p.1 j * p.1 l) *
                    (if l = j then t else if l = k then 1 else 0)) =
                    (p.2 j j - p.1 j * p.1 j) * t + (p.2 j k - p.1 j * p.1 k) * 1 := by
                  rw [Fintype.sum_eq_add j k (Ne.symm hkj)]
                  · simp [hkj]
                  · intro l ⟨hlj, hlk⟩; simp [hlj, hlk]
                have h2 : (∑ l, (p.2 k l - p.1 k * p.1 l) *
                    (if l = j then t else if l = k then 1 else 0)) =
                    (p.2 k j - p.1 k * p.1 j) * t + (p.2 k k - p.1 k * p.1 k) * 1 := by
                  rw [Fintype.sum_eq_add j k (Ne.symm hkj)]
                  · simp [hkj]
                  · intro l ⟨hlj, hlk⟩; simp [hlj, hlk]
                rw [h1, h2, hX_symm.apply k j]
                simp only [ite_true, hkj, ite_false, ← hj0, hXjj]
                ring
              · intro a ⟨haj, hak⟩; simp [haj, hak]
            by_contra hne
            let t0 : ℝ := -(p.2 k k - p.1 k ^ 2 + 1) / (2 * p.2 j k)
            have h0 := hquad t0
            rw [hcalc t0] at h0
            have hmul : 2 * t0 * p.2 j k = -(p.2 k k - p.1 k ^ 2 + 1) := by
              dsimp [t0]; field_simp
            linarith
        simp only [sdpObj_def, frobInner_eq_sum, dotProduct, phat, Qhat, chat,
          Matrix.submatrix_apply]
        have hlin : (∑ i : Fin 2, c i * p.1 i) =
            ∑ a : Fin 1, c (j.succAbove a) * p.1 (j.succAbove a) := by
          rw [Fin.sum_univ_succAbove _ j]; simp [← hj0]
        have hquad : (∑ i : Fin 2, ∑ k : Fin 2, Q i k * p.2 i k) =
            ∑ a : Fin 1, ∑ b : Fin 1, Q (j.succAbove a) (j.succAbove b) *
              p.2 (j.succAbove a) (j.succAbove b) := by
          rw [Fin.sum_univ_succAbove _ j]
          simp only [hX_row, mul_zero, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fin.sum_univ_succAbove _ j]
          have hsym_mat : p.2ᵀ = p.2 := hX_symm
          have hcol : p.2 (j.succAbove a) j = 0 := by
            have h1 : p.2ᵀ (j.succAbove a) j = p.2 (j.succAbove a) j :=
              congrFun (congrFun hsym_mat (j.succAbove a)) j
            exact h1.symm.trans (hX_row (j.succAbove a))
          simp [hcol]
        rw [hlin, hquad]
      have hquad_ins : quadFun Q c κ (Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat) =
          quadFun Qhat chat κ xhat := by
        have hins0 : Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat j = 0 := by
          simp [Fin.insertNth_apply_same]
        have hins : ∀ a : Fin 1, Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat (j.succAbove a) = xhat a :=
          fun a ↦ by simp [Fin.insertNth_apply_succAbove]
        simp only [quadFun_apply_sum, Qhat, chat, Matrix.submatrix_apply]
        have hlin : (∑ i : Fin 2, c i * Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat i) =
            ∑ a : Fin 1, c (j.succAbove a) * xhat a := by
          rw [Fin.sum_univ_succAbove _ j]; simp [hins]
        have hquad : (∑ i : Fin 2, ∑ k : Fin 2,
            Q i k * Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat i *
              Fin.insertNth (α := fun _ ↦ ℝ) j 0 xhat k) =
            ∑ a : Fin 1, ∑ b : Fin 1, Q (j.succAbove a) (j.succAbove b) * xhat a * xhat b := by
          rw [Fin.sum_univ_succAbove _ j]
          simp only [hins0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fin.sum_univ_succAbove _ j]
          simp [hins]
        rw [hlin, hquad]
      rw [← hobj_eq, ← hquad_ins] at hle1
      exact le_trans (qsmbOptVal_le_of_mem Q c κ hx_mem) hle1
    · apply hne_tight
      refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
      rw [hp_opt.qsmbSDPOptVal_eq]
      let Qhat : Matrix (Fin 1) (Fin 1) ℝ := Q.submatrix j.succAbove j.succAbove
      let chat : Fin 1 → ℝ := fun a ↦ c (j.succAbove a) + 2 * Q (j.succAbove a) j
      let κhat : ℝ := κ + Q j j + c j
      let phat := (fun a : Fin 1 ↦ p.1 (j.succAbove a), p.2.submatrix j.succAbove j.succAbove)
      have hphat_feas : phat ∈ qsmbSDPFeasible 1 := by
        refine ⟨fun a b ↦ hp_opt.1.1 (j.succAbove a) (j.succAbove b), ?_⟩
        have hsubm : borderedMatrix phat.1 phat.2 =
            (borderedMatrix p.1 p.2).submatrix
              (Sum.map id j.succAbove) (Sum.map id j.succAbove) := by
          ext a b
          rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k <;>
            simp [phat, Matrix.submatrix_apply]
        rw [hsubm]; exact hp_opt.1.2.submatrix (Sum.map id j.succAbove)
      obtain ⟨xhat, hxhat_opt⟩ := exists_isQSMBOptimal Qhat chat κhat
      have hle1 : quadFun Qhat chat κhat xhat ≤ sdpObj Qhat chat κhat phat := by
        rw [← hxhat_opt.qsmbOptVal_eq, ← qsmb_sdp_tight_one Qhat chat κhat]
        exact csInf_le
          ((isCompact_qsmbSDPFeasible 1).image (continuous_sdpObj Qhat chat κhat)).bddBelow
          ⟨phat, hphat_feas, rfl⟩
      have hx_mem : Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat ∈ unitBox 2 := by
        rw [mem_unitBox_iff]
        intro i
        refine Fin.succAboveCases j ?_ ?_ i
        · simp [Fin.insertNth_apply_same]
        · intro a; simpa [Fin.insertNth_apply_succAbove] using mem_unitBox_iff.mp hxhat_opt.1 a
      have hobj_ge : sdpObj Qhat chat κhat phat ≤ sdpObj Q c κ p := by
        have hX_symm : p.2.IsSymm := isSymm_borderedMatrix_iff.mp hp_opt.1.2.isHermitian
        have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp_opt.1.2
        have hXjj : p.2 j j = 1 := by
          have hd := hschur.diag_nonneg (i := j)
          simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg, hj1] at hd
          linarith [hp_opt.1.1 j j]
        simp only [sdpObj_def, frobInner_eq_sum, dotProduct, phat, Qhat, chat, κhat,
          Matrix.submatrix_apply]
        have hlin : (∑ i : Fin 2, c i * p.1 i) =
            c j + ∑ a : Fin 1, c (j.succAbove a) * p.1 (j.succAbove a) := by
          rw [Fin.sum_univ_succAbove _ j]; simp [hj1]
        have hquad : (∑ i : Fin 2, ∑ k : Fin 2, Q i k * p.2 i k) =
            Q j j + (∑ a : Fin 1, 2 * Q (j.succAbove a) j * p.2 (j.succAbove a) j) +
              ∑ a : Fin 1, ∑ b : Fin 1, Q (j.succAbove a) (j.succAbove b) *
                p.2 (j.succAbove a) (j.succAbove b) := by
          rw [Fin.sum_univ_succAbove _ j]
          have hrow : (∑ k : Fin 2, Q j k * p.2 j k) =
              Q j j + ∑ b : Fin 1, Q (j.succAbove b) j * p.2 (j.succAbove b) j := by
            rw [Fin.sum_univ_succAbove _ j]
            simp only [hXjj, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hQ.apply (j.succAbove b) j, hX_symm.apply (j.succAbove b) j]
          have hrest : (∑ a : Fin 1, ∑ k : Fin 2, Q (j.succAbove a) k * p.2 (j.succAbove a) k) =
              (∑ a : Fin 1, Q (j.succAbove a) j * p.2 (j.succAbove a) j) +
                ∑ a : Fin 1, ∑ b : Fin 1, Q (j.succAbove a) (j.succAbove b) *
                  p.2 (j.succAbove a) (j.succAbove b) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Fin.sum_univ_succAbove _ j]
          rw [hrow, hrest]
          simp only [two_mul, add_mul, Finset.sum_add_distrib]
          ring
        rw [hlin, hquad]
        have hsub_sum : ∑ a : Fin 1, 2 * Q (j.succAbove a) j * p.1 (j.succAbove a) ≤
            ∑ a : Fin 1, 2 * Q (j.succAbove a) j * p.2 (j.succAbove a) j := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hq_nonpos : 2 * Q (j.succAbove a) j ≤ 0 := by
            linarith [hsub (j.succAbove a) j (Fin.succAbove_ne j a)]
          exact mul_le_mul_of_nonpos_left (hp_opt.1.1 (j.succAbove a) j) hq_nonpos
        simp only [add_mul, Finset.sum_add_distrib]
        linarith
      have hquad_ins : quadFun Q c κ (Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat) =
          quadFun Qhat chat κhat xhat := by
        have hins1 : Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat j = 1 := by
          simp [Fin.insertNth_apply_same]
        have hins : ∀ a : Fin 1, Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat (j.succAbove a) = xhat a :=
          fun a ↦ by simp [Fin.insertNth_apply_succAbove]
        simp only [quadFun_apply_sum, Qhat, chat, κhat, Matrix.submatrix_apply]
        have hlin : (∑ i : Fin 2, c i * Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat i) =
            c j + ∑ a : Fin 1, c (j.succAbove a) * xhat a := by
          rw [Fin.sum_univ_succAbove _ j]; simp [hins]
        have hquad : (∑ i : Fin 2, ∑ k : Fin 2,
            Q i k * Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat i *
              Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat k) =
            Q j j + (∑ a : Fin 1, 2 * Q (j.succAbove a) j * xhat a) +
              ∑ a : Fin 1, ∑ b : Fin 1, Q (j.succAbove a) (j.succAbove b) * xhat a * xhat b := by
          rw [Fin.sum_univ_succAbove _ j]
          simp only [hins1, mul_one]
          have hrow : (∑ k : Fin 2, Q j k * Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat k) =
              Q j j + ∑ b : Fin 1, Q (j.succAbove b) j * xhat b := by
            rw [Fin.sum_univ_succAbove _ j]
            simp only [hins1, mul_one, hins]
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hQ.apply (j.succAbove b) j]
          have hrest : (∑ a : Fin 1, ∑ k : Fin 2,
              Q (j.succAbove a) k * Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat (j.succAbove a) *
                Fin.insertNth (α := fun _ ↦ ℝ) j 1 xhat k) =
              (∑ a : Fin 1, Q (j.succAbove a) j * xhat a) +
                ∑ a : Fin 1, ∑ b : Fin 1, Q (j.succAbove a) (j.succAbove b) * xhat a * xhat b := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Fin.sum_univ_succAbove _ j]
            simp only [hins1, mul_one, hins]
          rw [hrow, hrest]
          simp only [two_mul, add_mul, Finset.sum_add_distrib]
          ring
        rw [hlin, hquad]
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      rw [← hquad_ins] at hle1
      exact le_trans (qsmbOptVal_le_of_mem Q c κ hx_mem) (le_trans hle1 hobj_ge)
  have hno_rank0 : ∀ p ∈ optFace Q c κ, p.2 - Matrix.vecMulVec p.1 p.1 ≠ 0 := by
    intro p hp hY0
    apply hne_tight
    refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
    have hp_opt := mem_optFace_iff.mp hp
    rw [hp_opt.qsmbSDPOptVal_eq]
    have hX : p.2 = Matrix.vecMulVec p.1 p.1 := sub_eq_zero.mp hY0
    have heq : sdpObj Q c κ p = quadFun Q c κ p.1 := by
      rw [← sdpObj_vecMulVec]; exact congrArg (sdpObj Q c κ) (Prod.ext rfl hX)
    rw [heq]
    exact qsmbOptVal_le_of_mem Q c κ (qsmbSDPFeasible_mem_unitBox hp_opt.1)
  let potential2 : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ → ℕ := fun p ↦
    let Y := p.2 - Matrix.vecMulVec p.1 p.1
    5 * Module.finrank ℝ (LinearMap.range Y.mulVecLin) + (4 - (activeRLTSet p.1 Y).card)
  have hex_k : ∃ k : ℕ, ∃ p ∈ optFace Q c κ, potential2 p = k := by
    obtain ⟨p₀, hp₀⟩ := nonempty_optFace Q c κ
    exact ⟨potential2 p₀, p₀, hp₀, rfl⟩
  classical
  let kmin := Nat.find hex_k
  obtain ⟨p, hp_face, hpot_eq⟩ := Nat.find_spec hex_k
  have hmin_pot : ∀ q ∈ optFace Q c κ, potential2 p ≤ potential2 q := by
    intro q hq
    rw [hpot_eq]
    exact Nat.find_min' hex_k ⟨q, hq, rfl⟩
  have hp_opt := mem_optFace_iff.mp hp_face
  have hx := hno_bd p hp_face
  let Y : Matrix (Fin 2) (Fin 2) ℝ := p.2 - Matrix.vecMulVec p.1 p.1
  have hY : Y.PosSemidef := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp_opt.1.2
  have hY0 : Y ≠ 0 := hno_rank0 p hp_face
  have hY_add : Matrix.vecMulVec p.1 p.1 + Y = p.2 := add_sub_cancel _ _
  have hp_decomp : (p.1, Matrix.vecMulVec p.1 p.1 + Y) = p := Prod.ext rfl hY_add
  have hopt_decomp : IsQSMBSDPOptimal Q c κ (p.1, Matrix.vecMulVec p.1 p.1 + Y) := by
    rwa [hp_decomp]
  let r := Module.finrank ℝ (LinearMap.range Y.mulVecLin)
  have hr_le2 : r ≤ 2 := by
    simpa [r] using Submodule.finrank_le (LinearMap.range Y.mulVecLin)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hbot : LinearMap.range Y.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hY0
    ext i j
    have hcol : Y *ᵥ Pi.single j 1 ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hcol
    have hi := congrFun hcol i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply] at hi
    have h1 : (∑ k : Fin 2, Y i k * (if k = j then (1 : ℝ) else 0)) =
        ∑ k : Fin 2, if k = j then Y i j else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
    rw [h1, Finset.sum_ite_eq'] at hi
    simpa using hi
  have hcard_le4 : ∀ (x' : Fin 2 → ℝ) (Y' : Matrix (Fin 2) (Fin 2) ℝ),
      (activeRLTSet x' Y').card ≤ 4 := fun x' Y' ↦
    le_trans (Finset.card_le_univ _) (by simp)
  rcases Nat.eq_or_lt_of_le hr_le2 with hr2 | hr1_lt
  · obtain ⟨U, hUU, hkerU, hkerY, hsurj⟩ := exists_psd_rank_factor hY
    obtain ⟨α, S_r, hSr_symm, hne, hact⟩ :=
      exists_fullRank_tangent (by omega : 1 ≤ 2) hx hY (by rw [hY_add]; exact hp_opt.1.1) hr2 U
    obtain ⟨x₁, Y₁, hopt₁, hact_pres, hker_le, hprog⟩ :=
      exists_rankTwo_ray_step_of_wH (by omega : 1 ≤ r) hopt_decomp hx hY hUU hkerU hkerY hsurj
        α S_r hSr_symm hne hact
    let q₁ := (x₁, Matrix.vecMulVec x₁ x₁ + Y₁)
    have hq₁_face : q₁ ∈ optFace Q c κ := mem_optFace_iff.mpr hopt₁
    have hY₁_sub : q₁.2 - Matrix.vecMulVec q₁.1 q₁.1 = Y₁ := by dsimp [q₁]; abel
    have hr₁_le2 : Module.finrank ℝ (LinearMap.range Y₁.mulVecLin) ≤ 2 := by
      simpa using Submodule.finrank_le (LinearMap.range Y₁.mulVecLin)
    rcases hprog with hY₁0 | hbd₁ | hact_grow | hker_grow
    · exact hno_rank0 q₁ hq₁_face (hY₁_sub.trans hY₁0)
    · obtain ⟨j, hj⟩ := hbd₁
      rcases hj with hj0 | hj1
      · linarith [(hno_bd q₁ hq₁_face j).1]
      · linarith [(hno_bd q₁ hq₁_face j).2]
    · have hpot_lt : potential2 q₁ < potential2 p := by
        have hq₁_pot : potential2 q₁ =
            5 * Module.finrank ℝ (LinearMap.range Y₁.mulVecLin) +
              (4 - (activeRLTSet x₁ Y₁).card) := by
          dsimp [potential2]; rw [hY₁_sub]
        have hp_pot : potential2 p = 10 + (4 - (activeRLTSet p.1 Y).card) := by
          change 5 * r + (4 - (activeRLTSet p.1 Y).card) = _
          omega
        rw [hq₁_pot, hp_pot]
        have hc1 : (activeRLTSet p.1 Y).card ≤ 4 := hcard_le4 p.1 Y
        have hc2 : (activeRLTSet x₁ Y₁).card ≤ 4 := hcard_le4 x₁ Y₁
        have hgrow' : (activeRLTSet p.1 Y).card < (activeRLTSet x₁ Y₁).card := hact_grow
        omega
      linarith [hmin_pot q₁ hq₁_face]
    · have hker_bot : LinearMap.ker Y.mulVecLin = ⊥ := by
        rw [← Submodule.finrank_eq_zero]
        have hsum := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
        rw [show Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 2 from hr2,
          Module.finrank_fin_fun] at hsum
        omega
      have hker_dim : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) = 0 :=
        Submodule.finrank_eq_zero.mpr hker_bot
      rw [hker_dim] at hker_grow
      have hsum₁ := LinearMap.finrank_range_add_finrank_ker Y₁.mulVecLin
      rw [Module.finrank_fin_fun] at hsum₁
      have hpot_lt : potential2 q₁ < potential2 p := by
        have hq₁_pot : potential2 q₁ =
            5 * Module.finrank ℝ (LinearMap.range Y₁.mulVecLin) +
              (4 - (activeRLTSet x₁ Y₁).card) := by
          dsimp [potential2]; rw [hY₁_sub]
        have hp_pot : potential2 p = 10 + (4 - (activeRLTSet p.1 Y).card) := by
          change 5 * r + (4 - (activeRLTSet p.1 Y).card) = _
          omega
        rw [hq₁_pot, hp_pot]
        have hc1 : (activeRLTSet p.1 Y).card ≤ 4 := hcard_le4 p.1 Y
        have hc2 : (activeRLTSet x₁ Y₁).card ≤ 4 := hcard_le4 x₁ Y₁
        omega
      linarith [hmin_pot q₁ hq₁_face]
  · have hr1 : r = 1 := by omega
    by_cases hneg : ∃ a b : Fin 2, Y a b < 0
    · obtain ⟨a, b, hab⟩ := hneg
      have hY_symm : Y.IsSymm := hY.isHermitian
      have hne_ab : a ≠ b := fun h ↦ by
        rw [h] at hab; linarith [hY.diag_nonneg (i := b)]
      have hY01_neg : Y 0 1 < 0 := by
        fin_cases a <;> fin_cases b
        · exact absurd rfl hne_ab
        · exact hab
        · simpa [hY_symm.apply 1 0] using hab
        · exact absurd rfl hne_ab
      have hY10_neg : Y 1 0 < 0 := by
        rw [← hY_symm.apply 1 0]; exact hY01_neg
      let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ Y i i
      have h01 : ¬ ((0 : Fin 2) = 1) := by decide
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      have hY₀_psd : Y₀.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext i j
          by_cases hij : i = j
          · simp [Y₀, hij]
          · simp [Y₀, hij, Ne.symm hij], fun v ↦ ?_⟩
        simp only [Y₀, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, star_trivial,
          Fin.sum_univ_two, ite_true, h01, h10, ite_false, zero_mul, add_zero, zero_add]
        nlinarith [hY.diag_nonneg (i := 0), hY.diag_nonneg (i := 1),
          sq_nonneg (v 0), sq_nonneg (v 1)]
      have hfeas₀ : (p.1, Matrix.vecMulVec p.1 p.1 + Y₀) ∈ qsmbSDPFeasible 2 := by
        refine ⟨fun i j ↦ ?_, ?_⟩
        · by_cases hij : i = j
          · rw [hij]
            have h1 := hp_opt.1.1 j j
            rw [← hY_add] at h1
            simpa [Y₀, Matrix.add_apply, Matrix.diagonal_apply] using h1
          · simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Y₀,
              Matrix.diagonal_apply_ne _ hij, add_zero]
            nlinarith [(hx i).1, (hx j).2]
        · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec]
          have heq : Matrix.vecMulVec p.1 p.1 + Y₀ - Matrix.vecMulVec p.1 p.1 = Y₀ := by abel
          rw [heq]; exact hY₀_psd
      have hobj_lt : sdpObj Q c κ (p.1, Matrix.vecMulVec p.1 p.1 + Y₀) < sdpObj Q c κ p := by
        have hdiff : sdpObj Q c κ (p.1, Matrix.vecMulVec p.1 p.1 + Y₀) - sdpObj Q c κ p =
            -2 * Q 0 1 * Y 0 1 := by
          simp only [sdpObj_def, frobInner_eq_sum, dotProduct, Matrix.add_apply,
            Y₀, Matrix.diagonal_apply, Fin.sum_univ_two, ite_true, h01, h10, ite_false]
          rw [← hY_add]
          simp only [Matrix.add_apply]
          have hQ10 : Q 1 0 = Q 0 1 := (hQ.apply 1 0).symm
          have hY10 : Y 1 0 = Y 0 1 := (hY_symm.apply 1 0).symm
          rw [hQ10, hY10]
          ring
        have hprod_pos : 0 < 2 * Q 0 1 * Y 0 1 :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos hQ01_lt) hY01_neg
        linarith
      linarith [hp_opt.2 _ hfeas₀]
    · push Not at hneg
      have hY_symm : Y.IsSymm := hY.isHermitian
      obtain ⟨k₀, hk₀⟩ := exists_diag_pos_of_posSemidef_ne_zero hY hY0
      let v : Fin 2 → ℝ := Y *ᵥ Pi.single k₀ 1
      have hv_entry : ∀ i : Fin 2, v i = Y i k₀ := fun i ↦ by
        simp only [v, Matrix.mulVec, dotProduct, Pi.single_apply]
        have h1 : (∑ j : Fin 2, Y i j * (if j = k₀ then (1 : ℝ) else 0)) =
            ∑ j : Fin 2, if j = k₀ then Y i k₀ else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases hjk : j = k₀ <;> simp [hjk]
        rw [h1, Finset.sum_ite_eq']; simp
      have hvk₀ : v k₀ = Y k₀ k₀ := hv_entry k₀
      have hv0 : v ≠ 0 := fun h0 ↦ by
        have := congrFun h0 k₀; rw [hvk₀, Pi.zero_apply] at this; linarith
      have hspan_eq : Submodule.span ℝ ({v} : Set (Fin 2 → ℝ)) = LinearMap.range Y.mulVecLin :=
        Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v _).mpr ⟨Pi.single k₀ 1, rfl⟩)
          (by rw [finrank_span_singleton hv0]; change 1 = r; rw [hr1])
      have hY_rank1 : ∀ i j : Fin 2, Y i j = (1 / Y k₀ k₀) * v i * v j := by
        intro i j
        have hcol_j : Y *ᵥ Pi.single j 1 ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [← hspan_eq, Submodule.mem_span_singleton] at hcol_j
        obtain ⟨c_j, hc_j⟩ := hcol_j
        have hcol_entry : ∀ a : Fin 2, (Y *ᵥ Pi.single j 1) a = Y a j := fun a ↦ by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
          have h1 : (∑ k : Fin 2, Y a k * (if k = j then (1 : ℝ) else 0)) =
              ∑ k : Fin 2, if k = j then Y a j else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
          rw [h1, Finset.sum_ite_eq']; simp
        have hcj_eq : ∀ a : Fin 2, c_j * v a = Y a j := fun a ↦ by
          have := congrFun hc_j a; simpa [hcol_entry a] using this
        have hk₀_eq : c_j * v k₀ = v j := by
          rw [hcj_eq k₀, hY_symm.apply j k₀, hv_entry j]
        have hc_val : c_j = v j / Y k₀ k₀ := by
          rw [hvk₀] at hk₀_eq; field_simp [hk₀.ne']; linarith
        rw [← hcj_eq i, hc_val]; ring
      let s_rt : ℝ := Real.sqrt (Y k₀ k₀)
      have hs_pos : 0 < s_rt := Real.sqrt_pos.mpr hk₀
      have hs_sq : s_rt * s_rt = Y k₀ k₀ := Real.mul_self_sqrt hk₀.le
      let u : Fin 2 → ℝ := fun i ↦ v i / s_rt
      have hu_nn : ∀ i : Fin 2, 0 ≤ u i := fun i ↦
        div_nonneg (by rw [hv_entry i]; exact hneg i k₀) hs_pos.le
      have huk₀ : 0 < u k₀ := div_pos (by linarith) hs_pos
      have hu0 : u ≠ 0 := fun h0 ↦ by
        have := congrFun h0 k₀; rw [Pi.zero_apply] at this; linarith
      have hY_uu : Y = Matrix.vecMulVec u u := by
        ext i j; simp only [Matrix.vecMulVec_apply, u]
        rw [hY_rank1 i j, ← hs_sq]; field_simp [hs_pos.ne']
      have hact_eq : ∀ {a b : Fin 2},
          (a, b) ∈ activeRLTSet p.1 Y → u a * u b = p.1 a * (1 - p.1 b) := by
        intro a b hab
        rw [mem_activeRLTSet_iff] at hab
        have h1 := hab
        simp only [hY_uu, Matrix.vecMulVec_apply] at h1
        linarith
      have hu_pos_of_act : ∀ {a b : Fin 2}, (a, b) ∈ activeRLTSet p.1 Y → 0 < u a ∧ 0 < u b := by
        intro a b hab
        have hprod : 0 < u a * u b := by
          rw [hact_eq hab]; exact mul_pos (hx a).1 (sub_pos.mpr (hx b).2)
        refine ⟨lt_of_le_of_ne (hu_nn a) fun ha0 ↦ ?_, lt_of_le_of_ne (hu_nn b) fun hb0 ↦ ?_⟩
        · rw [← ha0, zero_mul] at hprod; linarith
        · rw [← hb0, mul_zero] at hprod; linarith
      have hgamma_const : ∀ {a b c' d' : Fin 2},
          (a, b) ∈ activeRLTSet p.1 Y → (c', d') ∈ activeRLTSet p.1 Y →
          p.1 a / u a - (1 - p.1 b) / u b = p.1 c' / u c' - (1 - p.1 d') / u d' := by
        intro a b c' d' hab hcd
        obtain ⟨hua, hub⟩ := hu_pos_of_act hab
        obtain ⟨huc, hud⟩ := hu_pos_of_act hcd
        have hab_eq := hact_eq hab
        have hcd_eq := hact_eq hcd
        have had_le : u a * u d' ≤ p.1 a * (1 - p.1 d') := by
          have h := hopt_decomp.1.1 a d'
          simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_uu] at h; linarith
        have hcb_le : u c' * u b ≤ p.1 c' * (1 - p.1 b) := by
          have h := hopt_decomp.1.1 c' b
          simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_uu] at h; linarith
        have hprod_eq : (u a * u d') * (u c' * u b) =
            (p.1 a * (1 - p.1 d')) * (p.1 c' * (1 - p.1 b)) := by
          calc (u a * u d') * (u c' * u b) = (u a * u b) * (u c' * u d') := by ring
            _ = (p.1 a * (1 - p.1 b)) * (p.1 c' * (1 - p.1 d')) := by rw [hab_eq, hcd_eq]
            _ = (p.1 a * (1 - p.1 d')) * (p.1 c' * (1 - p.1 b)) := by ring
        have hucb_pos : 0 < u c' * u b := mul_pos huc hub
        have hxad_pos : 0 < p.1 a * (1 - p.1 d') := mul_pos (hx a).1 (sub_pos.mpr (hx d').2)
        have had_eq : u a * u d' = p.1 a * (1 - p.1 d') := by nlinarith
        have hcb_eq : u c' * u b = p.1 c' * (1 - p.1 b) := by nlinarith
        have h1 : p.1 a / u a = p.1 c' / u c' := by
          have hcross : p.1 a * u c' = p.1 c' * u a := by
            have h1d : 0 < 1 - p.1 d' := sub_pos.mpr (hx d').2
            nlinarith
          rw [div_eq_div_iff hua.ne' huc.ne']; exact hcross
        have h2 : (1 - p.1 b) / u b = (1 - p.1 d') / u d' := by
          have hcross : (1 - p.1 b) * u d' = (1 - p.1 d') * u b := by
            have hxa : 0 < p.1 a := (hx a).1
            nlinarith
          rw [div_eq_div_iff hub.ne' hud.ne']; exact hcross
        linarith
      let γ₀ : ℝ := if h : (activeRLTSet p.1 Y).Nonempty then
        p.1 h.choose.1 / u h.choose.1 - (1 - p.1 h.choose.2) / u h.choose.2 else 0
      let U1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
      have hUU1 : U1 * U1ᵀ = Y := by
        ext i j; simp [U1, hY_uu, Matrix.mul_apply, Matrix.vecMulVec_apply]
      have hkerU1 : LinearMap.ker U1.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro α hα
        have hk := congrFun hα k₀
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U1,
          Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hk
        ext z; fin_cases z
        exact (mul_eq_zero.mp hk).resolve_left huk₀.ne'
      have hsurj1 : ∀ z : Fin 1 → ℝ, ∃ w : Fin 2 → ℝ, U1ᵀ *ᵥ w = z := by
        intro z
        let uu : ℝ := u ⬝ᵥ u
        have huu_pos : 0 < uu := by
          have : 0 < u k₀ * u k₀ := mul_pos huk₀ huk₀
          have hle := Finset.single_le_sum (f := fun i : Fin 2 ↦ u i * u i)
            (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ k₀)
          dsimp [uu, dotProduct]; linarith
        refine ⟨(z 0 / uu) • u, ?_⟩
        ext q; fin_cases q
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U1, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul]
        have hfact : (∑ i : Fin 2, u i * (z 0 / uu * u i)) = (z 0 / uu) * uu := by
          dsimp [uu, dotProduct]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfact, div_mul_cancel₀ _ huu_pos.ne']
        rfl
      have hkerY1 : LinearMap.ker Y.mulVecLin = LinearMap.ker U1ᵀ.mulVecLin := by
        ext w
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        constructor
        · intro hw
          have h1 : w ⬝ᵥ ((U1 * U1ᵀ) *ᵥ w) = (w ᵥ* U1) ⬝ᵥ (U1ᵀ *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have h2 : w ᵥ* U1 = U1ᵀ *ᵥ w := (Matrix.mulVec_transpose U1 w).symm
          rw [h2] at h1
          have hdot : (U1ᵀ *ᵥ w) ⬝ᵥ (U1ᵀ *ᵥ w) = 0 := by
            rw [← h1, hUU1, hw, dotProduct_zero]
          ext q; fin_cases q
          have hsq := (Finset.sum_eq_zero_iff_of_nonneg
            fun q' _ ↦ mul_self_nonneg ((U1ᵀ *ᵥ w) q')).mp
            hdot 0 (Finset.mem_univ 0)
          exact mul_self_eq_zero.mp hsq
        · intro hw
          rw [← hUU1, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      let α1 : Fin 1 → ℝ := fun _ ↦ 1
      let S1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -γ₀
      have hS1_symm : S1.IsSymm := by ext p' q'; simp [S1]
      have hα1_ne : α1 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [α1] at this
      have hU1α : U1 *ᵥ α1 = u := by
        ext i; simp [U1, α1, Matrix.mulVec, dotProduct]
      have hU1S1 : U1 * S1 * U1ᵀ = (-γ₀) • Y := by
        ext i j
        simp [U1, S1, hY_uu, Matrix.mul_apply, Matrix.vecMulVec_apply]
        ring
      obtain ⟨x₁, Y₁, hopt₁, hact_pres, hker_le, hprog⟩ :=
        exists_rankTwo_ray_step_of_wH (by omega : 1 ≤ 1) hopt_decomp hx hY hUU1 hkerU1 hkerY1
          hsurj1 α1 S1 hS1_symm (Or.inl hα1_ne) (fun a b hab ↦ by
            rw [hU1α, hU1S1]
            obtain ⟨hua, hub⟩ := hu_pos_of_act hab
            have hgam : p.1 a / u a - (1 - p.1 b) / u b = γ₀ := by
              dsimp [γ₀]
              rw [dite_eq_left ⟨(a, b), hab⟩]
              exact hgamma_const hab
                (Exists.choose_spec (⟨(a, b), hab⟩ : (activeRLTSet p.1 Y).Nonempty))
            simp only [Matrix.smul_apply, smul_eq_mul, hY_uu, Matrix.vecMulVec_apply]
            have hnum : p.1 a * u b - (1 - p.1 b) * u a = γ₀ * (u a * u b) := by
              rw [← hgam]; field_simp [hua.ne', hub.ne']
            linarith)
      let q₁ := (x₁, Matrix.vecMulVec x₁ x₁ + Y₁)
      have hq₁_face : q₁ ∈ optFace Q c κ := mem_optFace_iff.mpr hopt₁
      have hY₁_sub : q₁.2 - Matrix.vecMulVec q₁.1 q₁.1 = Y₁ := by dsimp [q₁]; abel
      rcases hprog with hY₁0 | hbd₁ | hact_grow | hker_grow
      · exact hno_rank0 q₁ hq₁_face (hY₁_sub.trans hY₁0)
      · obtain ⟨j, hj⟩ := hbd₁
        rcases hj with hj0 | hj1
        · linarith [(hno_bd q₁ hq₁_face j).1]
        · linarith [(hno_bd q₁ hq₁_face j).2]
      · have hpot_lt : potential2 q₁ < potential2 p := by
          have hq₁_pot : potential2 q₁ =
              5 * Module.finrank ℝ (LinearMap.range Y₁.mulVecLin) +
                (4 - (activeRLTSet x₁ Y₁).card) := by
            dsimp [potential2]; rw [hY₁_sub]
          have hp_pot : potential2 p = 5 + (4 - (activeRLTSet p.1 Y).card) := by
            change 5 * r + (4 - (activeRLTSet p.1 Y).card) = _
            omega
          rw [hq₁_pot, hp_pot]
          have hr₁_le1 : Module.finrank ℝ (LinearMap.range Y₁.mulVecLin) ≤ 1 := by
            have hsum := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
            have hsum₁ := LinearMap.finrank_range_add_finrank_ker Y₁.mulVecLin
            have hker_mono := Submodule.finrank_mono hker_le
            rw [show Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 1 from hr1,
              Module.finrank_fin_fun] at hsum
            rw [Module.finrank_fin_fun] at hsum₁
            omega
          have hc1 : (activeRLTSet p.1 Y).card ≤ 4 := hcard_le4 p.1 Y
          have hc2 : (activeRLTSet x₁ Y₁).card ≤ 4 := hcard_le4 x₁ Y₁
          have hgrow' : (activeRLTSet p.1 Y).card < (activeRLTSet x₁ Y₁).card := hact_grow
          omega
        linarith [hmin_pot q₁ hq₁_face]
      · have hker_Y : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) = 1 := by
          have hsum := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
          rw [show Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 1 from hr1,
            Module.finrank_fin_fun] at hsum
          omega
        have hker_le2 : Module.finrank ℝ (LinearMap.ker Y₁.mulVecLin) ≤ 2 := by
          simpa using Submodule.finrank_le (LinearMap.ker Y₁.mulVecLin)
        have hker_eq2 : Module.finrank ℝ (LinearMap.ker Y₁.mulVecLin) = 2 := by omega
        have hrange_eq0 : Module.finrank ℝ (LinearMap.range Y₁.mulVecLin) = 0 := by
          have hsum := LinearMap.finrank_range_add_finrank_ker Y₁.mulVecLin
          rw [hker_eq2, Module.finrank_fin_fun] at hsum
          omega
        have hbot1 : LinearMap.range Y₁.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrange_eq0
        have hY₁0 : Y₁ = 0 := by
          ext i j
          have hcol : Y₁ *ᵥ Pi.single j 1 ∈ LinearMap.range Y₁.mulVecLin := ⟨Pi.single j 1, rfl⟩
          rw [hbot1, Submodule.mem_bot] at hcol
          have hi := congrFun hcol i
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply] at hi
          have h1 : (∑ k : Fin 2, Y₁ i k * (if k = j then (1 : ℝ) else 0)) =
              ∑ k : Fin 2, if k = j then Y₁ i j else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
          rw [h1, Finset.sum_ite_eq'] at hi
          simpa using hi
        exact hno_rank0 q₁ hq₁_face (hY₁_sub.trans hY₁0)

/-- When `Q` is positive semidefinite, the RLT-strengthened SDP relaxation is tight for all
dimensions `n`, all linear terms `c`, and all constants `κ`. -/
theorem qsmb_sdp_tight_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : Fin n → ℝ) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
  obtain ⟨p, hp⟩ := exists_isQSMBSDPOptimal Q c κ
  rw [hp.qsmbSDPOptVal_eq]
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.1.2
  have hobj_ge : quadFun Q c κ p.1 ≤ sdpObj Q c κ p := by
    have hdiff : sdpObj Q c κ p - quadFun Q c κ p.1 =
        frobInner Q (p.2 - Matrix.vecMulVec p.1 p.1) := by
      simp only [sdpObj_def, quadFun_apply_sum, frobInner_eq_sum, dotProduct, Matrix.sub_apply,
        Matrix.vecMulVec_apply, mul_sub, Finset.sum_sub_distrib, mul_assoc]
      ring
    obtain ⟨U, hUU, _, _, _⟩ := exists_psd_rank_factor hschur
    have hfrob_nn : 0 ≤ frobInner Q (p.2 - Matrix.vecMulVec p.1 p.1) := by
      rw [← hUU, frobInner_eq_sum]
      have hdecomp : (∑ i : Fin n, ∑ j : Fin n, Q i j * (U * Uᵀ) i j) =
          ∑ k : Fin (Module.finrank ℝ (LinearMap.range (p.2 - Matrix.vecMulVec p.1 p.1).mulVecLin)),
            (fun i ↦ U i k) ⬝ᵥ (Q *ᵥ fun i ↦ U i k) := by
        calc (∑ i : Fin n, ∑ j : Fin n, Q i j * (U * Uᵀ) i j)
            = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin _, Q i j * (U i k * U j k) := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ k : Fin _, ∑ j : Fin n, Q i j * (U i k * U j k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
          _ = ∑ k : Fin _, ∑ i : Fin n, ∑ j : Fin n, Q i j * (U i k * U j k) := by
              rw [Finset.sum_comm]
          _ = ∑ k : Fin _, (fun i ↦ U i k) ⬝ᵥ (Q *ᵥ fun i ↦ U i k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      rw [hdecomp]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (fun i ↦ U i k)
    linarith
  exact le_trans (qsmbOptVal_le_of_mem Q c κ (qsmbSDPFeasible_mem_unitBox hp.1)) hobj_ge

end QSMBLowDim

end Papers.arxiv_2504_03996
