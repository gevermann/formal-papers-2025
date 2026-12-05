module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14296.DiagonalEntangler

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Local Block-Product Twirls, Commutant Projection, and Perturbation Bounds

This module formalizes the single-block and product-block two-copy twirl superoperators, the
$O(m n^4 \varepsilon)$ general-observable and $O(m \varepsilon)$ factorized-observable local design
perturbation bounds (`main-ce-qaoa.tex:1568`), the projection of `haarProductBlockMeasure m n` onto
the local commutant basis `blockSwapBasis` ($\{I, \mathrm{SWAP}\}^m$, `main-ce-qaoa.tex:1596–1600`),
its self-adjointness and idempotence, and two-copy unitary conjugation helpers under standard Lean
axioms.

## Source correspondence
- `main-ce-qaoa.tex` lines 1568, 1595–1600.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open MeasureTheory ProbabilityTheory QuantumInformation
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups

/-! ### 1. Local block twirl operators, commutant projection, and perturbation bounds -/

section LocalBlockTwirlAndPerturbation

private def mulLRBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖A‖ * ‖B‖) fun X ↦ (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans_eq (by ring))

private lemma mul_integral_mul_block {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) (A B : Matrix ι ι ℂ) :
    A * (∫ x, f x ∂μ) * B = ∫ x, A * f x * B ∂μ := ((mulLRBlock A B).integral_comp_comm hf).symm

private def singleBlockTwoCopy {m n : ℕ} (b : Fin m)
    (A : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
  twoCopyBlockKronecker (Function.update (fun _ ↦ 1) b A)

private lemma singleBlockTwoCopy_unitary {m n : ℕ} (b : Fin m)
    (u : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.piKronecker (fun _ : Fin 2 ↦
      (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) =
      singleBlockTwoCopy b (Matrix.piKronecker fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [singleBlockUnitary_def, piKronecker_two_blockProductUnitary, singleBlockTwoCopy]
  congr 1; funext c; by_cases h : c = b <;> simp [h, Matrix.piKronecker_one]

private lemma norm_singleBlockTwoCopy_le {m n : ℕ} (b : Fin m)
    (A : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) : ‖singleBlockTwoCopy b A‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ)
      (singleBlockTwoCopy b A) w‖ ^ 2 ≤ (‖A‖ * ‖w‖) ^ 2 := by
    let R := {c : Fin m // c ≠ b}
    let e : (Fin 2 → Fin m → Fin n) ≃ (Fin 2 → Fin n) × (Fin 2 → R → Fin n) :=
      { toFun := fun σ ↦ (fun r ↦ σ r b, fun r c ↦ σ r c.1)
        invFun := fun p r c ↦ if h : c = b then p.1 r else p.2 r ⟨c, h⟩
        left_inv := fun σ ↦ funext fun r ↦ funext fun c ↦ by by_cases h : c = b <;> simp [h]
        right_inv := fun p ↦ Prod.ext (by ext r; simp) (by ext r ⟨c, hc⟩; simp [hc]) }
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp,
      ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    let wτ : EuclideanSpace ℂ (Fin 2 → Fin n) := WithLp.toLp 2 fun α ↦ w.ofLp (e.symm (α, τ))
    have hrow : ∀ α, (Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ)
        (singleBlockTwoCopy b A) w).ofLp (e.symm (α, τ)) =
        (Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ) A wτ).ofLp α := fun α ↦ by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single τ (fun τ' _ hne ↦ Finset.sum_eq_zero fun β _ ↦ ?_)
        (fun hτ ↦ (hτ (Finset.mem_univ _)).elim)]
      · refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hprod : singleBlockTwoCopy b A (e.symm (α, τ)) (e.symm (β, τ)) = A α β := by
          simp only [singleBlockTwoCopy, twoCopyBlockKronecker_apply, e, Equiv.coe_fn_symm_mk]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self]
          have hA_eq : A (fun r ↦ if h : b = b then α r else τ r ⟨b, h⟩)
              (fun r ↦ if h : b = b then β r else τ r ⟨b, h⟩) = A α β := by simp
          have hrest_eq : ∏ c ∈ Finset.univ.erase b, Function.update
              (fun _ : Fin m ↦ (1 : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ)) b A c
              (fun r ↦ if h : c = b then α r else τ r ⟨c, h⟩)
              (fun r ↦ if h : c = b then β r else τ r ⟨c, h⟩) = 1 :=
            Finset.prod_eq_one fun c hc ↦ by
              have hcb := (Finset.mem_erase.mp hc).1
              simp [hcb]
          rw [hA_eq, hrest_eq, mul_one]
        rw [hprod]
      · have h0 : ∃ c : R, ∃ r : Fin 2, τ r c ≠ τ' r c := by
          by_contra hall; push Not at hall
          exact hne (funext fun r ↦ funext fun c ↦ (hall c r).symm)
        obtain ⟨⟨c, hc⟩, r, hr⟩ := h0
        have hzero : singleBlockTwoCopy b A (e.symm (α, τ)) (e.symm (β, τ')) = 0 := by
          simp only [singleBlockTwoCopy, twoCopyBlockKronecker_apply, e, Equiv.coe_fn_symm_mk]
          refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
          have hne_row : (fun r ↦ if h : c = b then α r else τ r ⟨c, h⟩) ≠
              (fun r ↦ if h : c = b then β r else τ' r ⟨c, h⟩) := fun heq ↦
            hr (by simpa [hc] using congrFun heq r)
          rw [Function.update_of_ne hc, Matrix.one_apply_ne hne_row]
        rw [hzero, zero_mul]
    have hsq_sum : ∑ α : Fin 2 → Fin n, ‖(Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n)
        (𝕜 := ℂ) (singleBlockTwoCopy b A) w).ofLp (e.symm (α, τ))‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ) A wτ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hrow α]
    rw [hsq_sum]
    have hb := (Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ) A).le_opNorm wτ
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hb
    simpa only [EuclideanSpace.norm_sq_eq, mul_pow, Finset.mul_sum, wτ] using
      pow_le_pow_left₀ (norm_nonneg _) hb 2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ)
    (singleBlockTwoCopy b A) w), mul_nonneg (norm_nonneg A) (norm_nonneg w)]

private lemma norm_twoCopyBlockKronecker_le {m n : ℕ}
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    ‖twoCopyBlockKronecker A‖ ≤ ∏ b : Fin m, ‖A b‖ := by
  have hprefix : ∀ k ≤ m, ‖twoCopyBlockKronecker (fun c : Fin m ↦
      if c.val < k then A c else 1)‖ ≤ ∏ c : Fin m, if c.val < k then ‖A c‖ else 1 := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one]
      rw [show (fun _ : Fin m ↦ (1 : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ)) =
        fun _ ↦ 1 from rfl, twoCopyBlockKronecker_one]
      exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let b : Fin m := ⟨k, hk_lt⟩
      have hfac : twoCopyBlockKronecker (fun c : Fin m ↦ if c.val < k + 1 then A c else 1) =
          singleBlockTwoCopy b (A b) *
            twoCopyBlockKronecker (fun c : Fin m ↦ if c.val < k then A c else 1) := by
        rw [singleBlockTwoCopy, twoCopyBlockKronecker_mul]; congr 1; funext c
        by_cases hcb : c = b
        · subst hcb; simp [b]
        · have : c.val ≠ k := fun h ↦ hcb (Fin.ext h)
          simp [Function.update_of_ne hcb, show c.val < k + 1 ↔ c.val < k by omega]
      rw [hfac]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      have hprod : (∏ c : Fin m, if c.val < k + 1 then ‖A c‖ else 1) =
          ‖A b‖ * ∏ c : Fin m, if c.val < k then ‖A c‖ else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
          ← Finset.mul_prod_erase Finset.univ (fun c : Fin m ↦ if c.val < k then ‖A c‖ else 1)
            (Finset.mem_univ b)]
        simp only [b, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, one_mul]
        congr 1; exact Finset.prod_congr rfl fun (c : Fin m) hc ↦ by
          have hne : c.val ≠ k := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
          simp [show c.val < k + 1 ↔ c.val < k by omega]
      rw [hprod]
      exact mul_le_mul (norm_singleBlockTwoCopy_le b (A b)) (ih hk_lt.le)
        (norm_nonneg _) (norm_nonneg _)
  simpa using hprefix m le_rfl

private noncomputable def singleBlockTwirl {m n : ℕ} (b : Fin m)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
  ∫ u : Matrix.unitaryGroup (Fin n) ℂ,
    Matrix.piKronecker (fun _ : Fin 2 ↦
      (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * O *
    (Matrix.piKronecker (fun _ : Fin 2 ↦
      (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ ∂μ

private lemma integrable_singleBlockTwirl {m n : ℕ} (b : Fin m)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Integrable (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦
      Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * O *
      (Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ) μ :=
  ((Matrix.continuous_unitaryGroup_piKronecker_conj 2 O).comp
    (continuous_singleBlockUnitary b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma singleBlockTwirl_add {m n : ℕ} (b : Fin m)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ]
    (O₁ O₂ : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    singleBlockTwirl b μ (O₁ + O₂) = singleBlockTwirl b μ O₁ + singleBlockTwirl b μ O₂ := by
  rw [singleBlockTwirl, singleBlockTwirl, singleBlockTwirl,
    ← integral_add (integrable_singleBlockTwirl b μ O₁) (integrable_singleBlockTwirl b μ O₂)]
  congr 1; funext u; simp [Matrix.mul_add, Matrix.add_mul]

private lemma singleBlockTwirl_twoCopyBlockKronecker {m n : ℕ} (b : Fin m)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ]
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    singleBlockTwirl b μ (twoCopyBlockKronecker A) =
      twoCopyBlockKronecker (Function.update A b (Matrix.measureTensorTwirl μ 2 (A b))) := by
  rw [singleBlockTwirl]
  have hfun : (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦
      Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) *
      twoCopyBlockKronecker A *
      (Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ) =
      fun u : Matrix.unitaryGroup (Fin n) ℂ ↦ twoCopyBlockKronecker (Function.update A b
        (Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)) * A b *
          (Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)))ᴴ)) := by
    funext u; rw [singleBlockTwoCopy_unitary, singleBlockTwoCopy,
      twoCopyBlockKronecker_conjTranspose, twoCopyBlockKronecker_mul, twoCopyBlockKronecker_mul]
    congr 1; funext c; by_cases h : c = b <;> simp [h]
  rw [hfun]
  let φ : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ →L[ℝ]
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ twoCopyBlockKronecker (Function.update A b M)
        map_add' := fun M₁ M₂ ↦ by
          ext σ τ; simp only [twoCopyBlockKronecker_apply, Matrix.add_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          simp only [Function.update_self, Matrix.add_apply]
          have hrest : ∀ M, (∏ c ∈ Finset.univ.erase b, Function.update A b M c
              (fun r ↦ σ r c) (fun r ↦ τ r c)) =
              ∏ c ∈ Finset.univ.erase b, A c (fun r ↦ σ r c) (fun r ↦ τ r c) := fun M ↦
            Finset.prod_congr rfl fun c hc ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
          simp_rw [hrest, add_mul]
        map_smul' := fun r M ↦ by
          ext σ τ; simp only [twoCopyBlockKronecker_apply, Matrix.smul_apply, RingHom.id_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          simp only [Function.update_self, Matrix.smul_apply, Complex.real_smul]
          have hrest : ∀ N, (∏ c ∈ Finset.univ.erase b, Function.update A b N c
              (fun r ↦ σ r c) (fun r ↦ τ r c)) =
              ∏ c ∈ Finset.univ.erase b, A c (fun r ↦ σ r c) (fun r ↦ τ r c) := fun N ↦
            Finset.prod_congr rfl fun c hc ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
          simp_rw [hrest, mul_assoc] }
      (∏ c : Fin m, if c = b then 1 else ‖A c‖) fun M ↦ by
        have hfac : twoCopyBlockKronecker (Function.update A b M) =
            singleBlockTwoCopy b M *
              twoCopyBlockKronecker (fun c ↦ if c = b then 1 else A c) := by
          rw [singleBlockTwoCopy, twoCopyBlockKronecker_mul]; congr 1; funext c
          by_cases h : c = b <;> simp [h]
        change ‖twoCopyBlockKronecker (Function.update A b M)‖ ≤ _
        rw [hfac]; refine (Matrix.l2_opNorm_mul _ _).trans ?_
        have hrest : ‖twoCopyBlockKronecker (fun c ↦ if c = b then 1 else A c)‖ ≤
            ∏ c : Fin m, if c = b then 1 else ‖A c‖ := by
          refine (norm_twoCopyBlockKronecker_le _).trans
            (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_)
          intro c _; by_cases h : c = b
          · subst h; simp only [↓reduceIte]; exact Matrix.l2_opNorm_one_le
          · simp [h]
        rw [mul_comm (∏ c : Fin m, if c = b then 1 else ‖A c‖)]
        exact mul_le_mul (norm_singleBlockTwoCopy_le b M) hrest (norm_nonneg _) (norm_nonneg M)
  rw [Matrix.measureTensorTwirl_def]
  exact φ.integral_comp_comm
    (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ 2 (A b))

private lemma norm_singleBlockTwirl_le {m n : ℕ} (b : Fin m)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ‖singleBlockTwirl b μ O‖ ≤ ‖O‖ := by
  rw [singleBlockTwirl]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
      ‖Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * O *
      (Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ‖ ≤ ‖O‖ := fun u ↦ by
    set V := Matrix.piKronecker (fun _ : Fin 2 ↦
      (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ))
    have hV : ‖V‖ ≤ 1 := by
      have hV_mem : V ∈ Matrix.unitaryGroup (Fin 2 → Fin m → Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
        have hu := Matrix.mem_unitaryGroup_iff.mp (singleBlockUnitary b u).2
        convert Matrix.piKronecker_one using 2; funext _; exact hu
      have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
          Unitary.star_mul_self_of_mem hV_mem]; exact Matrix.l2_opNorm_one_le
      nlinarith [norm_nonneg V]
    have hVh : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg O)) hVh
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall hpt)).trans (by simp)

private lemma integral_matrix_apply_block {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) (i j : ι) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ := by
  let eval : Matrix ι ι ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j
  exact (eval.integral_comp_comm hf).symm

private lemma integrable_matrix_apply_block {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) (i j : ι) :
    Integrable (fun x ↦ f x i j) μ := by
  let eval : Matrix ι ι ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j
  exact eval.integrable_comp hf

private lemma singleBlockTwirl_entry {m n : ℕ} (b : Fin m)
    (ν : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure ν]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ)
    (σ τ : Fin 2 → Fin m → Fin n) :
    singleBlockTwirl b ν O σ τ =
      ∑ α₁ : Fin 2 → Fin n, ∑ α₂ : Fin 2 → Fin n,
        Matrix.measureTensorTwirl ν 2 (Matrix.single α₁ α₂ (1 : ℂ))
          (fun r ↦ σ r b) (fun r ↦ τ r b) *
          O (fun r c ↦ if c = b then α₁ r else σ r c)
            (fun r c ↦ if c = b then α₂ r else τ r c) := by
  have hint := integrable_singleBlockTwirl b ν O
  rw [singleBlockTwirl, integral_matrix_apply_block hint σ τ]
  have hpoint : ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
      (Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * O *
      (Matrix.piKronecker (fun _ : Fin 2 ↦
        (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ) σ τ =
      ∑ α₁ : Fin 2 → Fin n, ∑ α₂ : Fin 2 → Fin n,
        (Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)) *
          Matrix.single α₁ α₂ (1 : ℂ) *
          (Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)))ᴴ)
          (fun r ↦ σ r b) (fun r ↦ τ r b) *
          O (fun r c ↦ if c = b then α₁ r else σ r c)
            (fun r c ↦ if c = b then α₂ r else τ r c) := fun u ↦ by
    let U := Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ))
    have hprod_eq : ∀ {σ₀ ρ₀ : Fin 2 → Fin m → Fin n}
        (M : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ),
        (∏ c : Fin m, Function.update (fun _ ↦ (1 : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ)) b
          M c (fun r ↦ σ₀ r c) (fun r ↦ ρ₀ r c)) =
        if ∀ c ≠ b, (fun r ↦ σ₀ r c) = (fun r ↦ ρ₀ r c) then
          M (fun r ↦ σ₀ r b) (fun r ↦ ρ₀ r b) else 0 := fun {σ₀ ρ₀} M ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self]
      split_ifs with hrest
      · convert mul_one _ using 2; exact Finset.prod_eq_one fun c hc ↦ by
          have hcb := (Finset.mem_erase.mp hc).1
          rw [Function.update_of_ne hcb, hrest c hcb, Matrix.one_apply_eq]
      · push Not at hrest; obtain ⟨c, hc, hne⟩ := hrest
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩) (by
          rw [Function.update_of_ne hc, Matrix.one_apply_ne hne]), mul_zero]
    have hupd_ct : (fun c : Fin m ↦ (Function.update
        (fun _ : Fin m ↦ (1 : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ)) b U c)ᴴ) =
        Function.update (fun _ ↦ 1) b Uᴴ := funext fun c ↦ by
      by_cases hc : c = b <;> simp [hc]
    rw [singleBlockTwoCopy_unitary, Matrix.mul_apply, singleBlockTwoCopy,
      twoCopyBlockKronecker_conjTranspose, hupd_ct]
    simp_rw [Matrix.mul_apply, twoCopyBlockKronecker_apply, hprod_eq]
    let eL : (Fin 2 → Fin n) → (Fin 2 → Fin m → Fin n) := fun α r c ↦ if c = b then α r else σ r c
    let eR : (Fin 2 → Fin n) → (Fin 2 → Fin m → Fin n) := fun α r c ↦ if c = b then α r else τ r c
    have heL : ∀ ρ₂ : Fin 2 → Fin m → Fin n,
        (∀ c ≠ b, (fun r ↦ σ r c) = (fun r ↦ ρ₂ r c)) ↔ ∃ α₁, ρ₂ = eL α₁ := fun ρ₂ ↦
      ⟨fun h ↦ ⟨fun r ↦ ρ₂ r b, funext fun r ↦ funext fun c ↦ by
        by_cases hcb : c = b <;> [simp [eL, hcb]; simp [eL, hcb, congrFun (h c hcb) r]]⟩,
        fun ⟨α₁, h⟩ c hcb ↦ by subst h; funext r; simp [eL, hcb]⟩
    have heR : ∀ ρ₁ : Fin 2 → Fin m → Fin n,
        (∀ c ≠ b, (fun r ↦ ρ₁ r c) = (fun r ↦ τ r c)) ↔ ∃ α₂, ρ₁ = eR α₂ := fun ρ₁ ↦
      ⟨fun h ↦ ⟨fun r ↦ ρ₁ r b, funext fun r ↦ funext fun c ↦ by
        by_cases hcb : c = b <;> [simp [eR, hcb]; simp [eR, hcb, (congrFun (h c hcb) r).symm]]⟩,
        fun ⟨α₂, h⟩ c hcb ↦ by subst h; funext r; simp [eR, hcb]⟩
    have heL_inj : Function.Injective eL := fun α β h ↦ funext fun r ↦ by
      simpa [eL] using congrFun (congrFun h r) b
    have heR_inj : Function.Injective eR := fun α β h ↦ funext fun r ↦ by
      simpa [eR] using congrFun (congrFun h r) b
    have hsum_R : ∀ f : (Fin 2 → Fin m → Fin n) → ℂ,
        (∑ ρ₁ : Fin 2 → Fin m → Fin n,
          if ∀ c ≠ b, (fun r ↦ ρ₁ r c) = (fun r ↦ τ r c) then f ρ₁ else 0) =
        ∑ α₂ : Fin 2 → Fin n, f (eR α₂) := fun f ↦ by
      calc (∑ ρ₁ : Fin 2 → Fin m → Fin n,
              if ∀ c ≠ b, (fun r ↦ ρ₁ r c) = (fun r ↦ τ r c) then f ρ₁ else 0)
          = ∑ ρ₁ : Fin 2 → Fin m → Fin n,
              ∑ α₂ : Fin 2 → Fin n, if ρ₁ = eR α₂ then f (eR α₂) else 0 := by
            refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
            split_ifs with h
            · obtain ⟨α₂, rfl⟩ := (heR ρ₁).mp h
              symm
              rw [Finset.sum_eq_single α₂
                (fun β _ hne ↦ ite_eq_right_iff.mpr fun (heq : eR α₂ = eR β) ↦
                  False.elim (hne (heR_inj heq.symm)))
                (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
              simp
            · symm
              exact Finset.sum_eq_zero fun α₂ _ ↦
                ite_eq_right_iff.mpr fun heq ↦ False.elim (h ((heR ρ₁).mpr ⟨α₂, heq⟩))
        _ = ∑ α₂ : Fin 2 → Fin n, ∑ ρ₁ : Fin 2 → Fin m → Fin n,
              if ρ₁ = eR α₂ then f (eR α₂) else 0 := Finset.sum_comm
        _ = ∑ α₂ : Fin 2 → Fin n, f (eR α₂) := by
            refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
            simp
    have hsum_L : ∀ ρ₁ : Fin 2 → Fin m → Fin n,
        (∑ ρ₂ : Fin 2 → Fin m → Fin n,
          (if ∀ c ≠ b, (fun r ↦ σ r c) = (fun r ↦ ρ₂ r c) then
            U (fun r ↦ σ r b) (fun r ↦ ρ₂ r b) else 0) * O ρ₂ ρ₁) =
        ∑ α₁ : Fin 2 → Fin n, U (fun r ↦ σ r b) α₁ * O (eL α₁) ρ₁ := fun ρ₁ ↦ by
      calc (∑ ρ₂ : Fin 2 → Fin m → Fin n,
              (if ∀ c ≠ b, (fun r ↦ σ r c) = (fun r ↦ ρ₂ r c) then
                U (fun r ↦ σ r b) (fun r ↦ ρ₂ r b) else 0) * O ρ₂ ρ₁)
          = ∑ ρ₂ : Fin 2 → Fin m → Fin n,
              ∑ α₁ : Fin 2 → Fin n,
                if ρ₂ = eL α₁ then U (fun r ↦ σ r b) α₁ * O (eL α₁) ρ₁ else 0 := by
            refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
            split_ifs with h
            · obtain ⟨α₁, rfl⟩ := (heL ρ₂).mp h
              have heL_b : (fun r ↦ eL α₁ r b) = α₁ := funext fun r ↦ by simp [eL]
              rw [heL_b]
              symm
              rw [Finset.sum_eq_single α₁
                (fun β _ hne ↦ ite_eq_right_iff.mpr fun (heq : eL α₁ = eL β) ↦
                  False.elim (hne (heL_inj heq.symm)))
                (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
              simp
            · rw [zero_mul]
              symm
              exact Finset.sum_eq_zero fun α₁ _ ↦
                ite_eq_right_iff.mpr fun heq ↦ False.elim (h ((heL ρ₂).mpr ⟨α₁, heq⟩))
        _ = ∑ α₁ : Fin 2 → Fin n, ∑ ρ₂ : Fin 2 → Fin m → Fin n,
              if ρ₂ = eL α₁ then U (fun r ↦ σ r b) α₁ * O (eL α₁) ρ₁ else 0 := Finset.sum_comm
        _ = ∑ α₁ : Fin 2 → Fin n, U (fun r ↦ σ r b) α₁ * O (eL α₁) ρ₁ := by
            refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
            simp
    calc (∑ ρ₁ : Fin 2 → Fin m → Fin n, (∑ ρ₂ : Fin 2 → Fin m → Fin n,
          (if ∀ c ≠ b, (fun r ↦ σ r c) = (fun r ↦ ρ₂ r c) then
            U (fun r ↦ σ r b) (fun r ↦ ρ₂ r b) else 0) * O ρ₂ ρ₁) *
          (if ∀ c ≠ b, (fun r ↦ ρ₁ r c) = (fun r ↦ τ r c) then
            Uᴴ (fun r ↦ ρ₁ r b) (fun r ↦ τ r b) else 0))
        = ∑ α₂ : Fin 2 → Fin n, (∑ α₁ : Fin 2 → Fin n,
            U (fun r ↦ σ r b) α₁ * O (eL α₁) (eR α₂)) * Uᴴ α₂ (fun r ↦ τ r b) := by
          simp_rw [mul_ite, mul_zero]
          refine (hsum_R _).trans (Finset.sum_congr rfl fun α₂ _ ↦ ?_)
          have heR_b : (fun r ↦ eR α₂ r b) = α₂ := funext fun r ↦ by simp [eR]
          rw [heR_b, hsum_L]
      _ = ∑ α₁ : Fin 2 → Fin n, ∑ α₂ : Fin 2 → Fin n,
            (U * Matrix.single α₁ α₂ (1 : ℂ) * Uᴴ) (fun r ↦ σ r b) (fun r ↦ τ r b) *
              O (eL α₁) (eR α₂) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
          have hs : (U * Matrix.single α₁ α₂ (1 : ℂ) * Uᴴ) (fun r ↦ σ r b) (fun r ↦ τ r b) =
              U (fun r ↦ σ r b) α₁ * Uᴴ α₂ (fun r ↦ τ r b) := by
            simp only [Matrix.mul_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single α₂ (fun y _ hy ↦ by
              rw [Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm], zero_mul])
              (fun h ↦ (h (Finset.mem_univ _)).elim),
              Finset.sum_eq_single α₁ (fun x _ hx ↦ by simp [hx.symm])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
          rw [hs]; ring
  simp_rw [hpoint]
  have hintE : ∀ α₁ α₂ : Fin 2 → Fin n,
      Integrable (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦
        (Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)) *
          Matrix.single α₁ α₂ (1 : ℂ) *
          (Matrix.piKronecker (fun _ : Fin 2 ↦ (u : Matrix (Fin n) (Fin n) ℂ)))ᴴ)
          (fun r ↦ σ r b) (fun r ↦ τ r b) *
          O (fun r c ↦ if c = b then α₁ r else σ r c)
            (fun r c ↦ if c = b then α₂ r else τ r c)) ν := fun α₁ α₂ ↦
    (integrable_matrix_apply_block
      (Matrix.integrable_unitaryGroup_piKronecker_conj_measure ν 2 _)
      (fun r ↦ σ r b) (fun r ↦ τ r b)).mul_const _
  rw [integral_finsetSum _ fun α₁ _ ↦ integrable_finsetSum _ fun α₂ _ ↦ hintE α₁ α₂]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [integral_finsetSum _ fun α₂ _ ↦ hintE α₁ α₂]
  refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
  rw [integral_mul_const, Matrix.measureTensorTwirl_def,
    integral_matrix_apply_block
      (Matrix.integrable_unitaryGroup_piKronecker_conj_measure ν 2 (Matrix.single α₁ α₂ (1 : ℂ)))
      (fun r ↦ σ r b) (fun r ↦ τ r b)]

private lemma norm_singleBlockTwirl_sub_haar_le {m n : ℕ} (b : Fin m)
    {ε : ℝ} {μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)}
    (hμ : Matrix.IsApproxUnitaryDesign 2 ε μ)
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ‖singleBlockTwirl b μ O -
      singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) O‖ ≤
      (n : ℝ) ^ 4 * ε * ‖O‖ := by
  obtain ⟨hprob, hε_nn, hμ_bd⟩ := (Matrix.isApproxUnitaryDesign_def 2 ε μ).mp hμ
  let R := {c : Fin m // c ≠ b}
  let e : (Fin 2 → Fin m → Fin n) ≃ (Fin 2 → Fin n) × (Fin 2 → R → Fin n) :=
    { toFun := fun σ ↦ (fun r ↦ σ r b, fun r c ↦ σ r c.1)
      invFun := fun p r c ↦ if h : c = b then p.1 r else p.2 r ⟨c, h⟩
      left_inv := fun σ ↦ funext fun r ↦ funext fun c ↦ by by_cases h : c = b <;> simp [h]
      right_inv := fun p ↦ Prod.ext (by ext r; simp) (by ext r ⟨c, hc⟩; simp [hc]) }
  let Δα (α₁ α₂ : Fin 2 → Fin n) : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    Matrix.of fun σ τ ↦
      (Matrix.measureTensorTwirl μ 2 (Matrix.single α₁ α₂ (1 : ℂ)) -
        Matrix.haarTensorTwirl 2 (Matrix.single α₁ α₂ (1 : ℂ))) (fun r ↦ σ r b) (fun r ↦ τ r b) *
      O (fun r c ↦ if c = b then α₁ r else σ r c) (fun r c ↦ if c = b then α₂ r else τ r c)
  have hΔ_sum : singleBlockTwirl b μ O -
      singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) O =
      ∑ α₁ : Fin 2 → Fin n, ∑ α₂ : Fin 2 → Fin n, Δα α₁ α₂ := by
    ext σ τ; simp only [Matrix.sub_apply, Matrix.sum_apply, Δα, Matrix.of_apply,
      singleBlockTwirl_entry, Matrix.measureTensorTwirl_haarProb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ by ring
  have hΔα_le : ∀ α₁ α₂ : Fin 2 → Fin n, ‖Δα α₁ α₂‖ ≤ ε * ‖O‖ := fun α₁ α₂ ↦ by
    let D := Matrix.measureTensorTwirl μ 2 (Matrix.single α₁ α₂ (1 : ℂ)) -
      Matrix.haarTensorTwirl 2 (Matrix.single α₁ α₂ (1 : ℂ))
    have hD_le : ‖D‖ ≤ ε := by
      have hsingle : ‖Matrix.single α₁ α₂ (1 : ℂ)‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        have hrow : ∀ i : Fin 2 → Fin n,
            (Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ)
              (Matrix.single α₁ α₂ (1 : ℂ)) v).ofLp i = if i = α₁ then v.ofLp α₂ else 0 :=
          fun i ↦ by
            simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.single_apply]
            rw [Finset.sum_eq_single α₂ (fun j _ hj ↦ by simp [hj.symm])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            by_cases hi : i = α₁
            · subst hi; simp
            · simp [hi, Ne.symm hi]
        have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ)
            (Matrix.single α₁ α₂ (1 : ℂ)) v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
          have hite : ∀ x : Fin 2 → Fin n,
              ‖if x = α₁ then v.ofLp α₂ else 0‖ ^ 2 = if x = α₁ then ‖v.ofLp α₂‖ ^ 2 else 0 :=
            fun x ↦ by by_cases hx : x = α₁ <;> simp [hx]
          rw [EuclideanSpace.norm_sq_eq, one_mul, EuclideanSpace.norm_sq_eq]
          simp_rw [hrow, hite]
          rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
          exact Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖v.ofLp x‖) (Finset.mem_univ α₂)
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ)
          (Matrix.single α₁ α₂ (1 : ℂ)) v), norm_nonneg v]
      exact (hμ_bd _).trans (by simpa using mul_le_mul_of_nonneg_left hsingle hε_nn)
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε_nn (norm_nonneg O)) fun w ↦ ?_
    let wβ (β : Fin 2 → Fin n) : EuclideanSpace ℂ (Fin 2 → Fin m → Fin n) :=
      WithLp.toLp 2 fun τ ↦
        if (fun r ↦ τ r b) = α₂ then w.ofLp (e.symm (β, fun r c ↦ τ r c.1)) else 0
    let y (ρ : Fin 2 → R → Fin n) : EuclideanSpace ℂ (Fin 2 → Fin n) :=
      WithLp.toLp 2 fun β ↦
        (Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) O (wβ β)).ofLp
          (e.symm (α₁, ρ))
    have hwβ_sq : ∑ β : Fin 2 → Fin n, ‖wβ β‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single α₂ (fun γ _ hγ ↦ Finset.sum_eq_zero fun ρ _ ↦ by
          simp [wβ, e, hγ]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [wβ, e, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
      have harg : (fun r c ↦ if h : c = b then β r else
          if h' : c = b then α₂ r else ρ r ⟨c, h'⟩) =
          (fun r c ↦ if h : c = b then β r else ρ r ⟨c, h⟩) := by
        ext r c; by_cases h : c = b <;> simp [h]
      rw [harg]
    have hrow : ∀ α ρ,
        (Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) (Δα α₁ α₂) w).ofLp
          (e.symm (α, ρ)) = (Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ) D (y ρ)).ofLp α :=
      fun α ρ ↦ by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Δα, Matrix.of_apply,
          D, y, wβ]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum, ← e.symm.sum_comp, Fintype.sum_prod_type,
          Finset.sum_eq_single α₂ (fun γ _ hγ ↦ Finset.sum_eq_zero fun ρ' _ ↦ by
            simp [e, hγ]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        refine Finset.sum_congr rfl fun ρ' _ ↦ ?_
        have h1 : (fun r ↦ e.symm (α, ρ) r b) = α := by ext r; simp [e]
        have h2 : (fun r ↦ e.symm (β, ρ') r b) = β := by ext r; simp [e]
        have h3 : (fun r c ↦ if c = b then α₁ r else e.symm (α, ρ) r c) = e.symm (α₁, ρ) := by
          ext r c; by_cases h : c = b <;> simp [e, h]
        have h4 : (fun r c ↦ if c = b then α₂ r else e.symm (β, ρ') r c) = e.symm (α₂, ρ') := by
          ext r c; by_cases h : c = b <;> simp [e, h]
        have h5 : (fun r ↦ e.symm (α₂, ρ') r b) = α₂ := by ext r; simp [e]
        have h6 : (fun r (c : R) ↦ e.symm (α₂, ρ') r c.1) = ρ' := by
          ext r ⟨c, hc⟩; simp [e, hc]
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; ring
    have hy_sum : ∑ ρ : Fin 2 → R → Fin n, ‖y ρ‖ ^ 2 ≤ (‖O‖ * ‖w‖) ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
      calc ∑ β : Fin 2 → Fin n, ∑ ρ : Fin 2 → R → Fin n,
              ‖(Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) O (wβ β)).ofLp
                (e.symm (α₁, ρ))‖ ^ 2
          ≤ ∑ β : Fin 2 → Fin n,
              ‖Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) O (wβ β)‖ ^ 2 :=
            Finset.sum_le_sum fun β _ ↦ by
              rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_image
                (f := fun x ↦ ‖(Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ)
                  O (wβ β)).ofLp x‖ ^ 2)
                (g := fun ρ : Fin 2 → R → Fin n ↦ e.symm (α₁, ρ))
                (fun _ _ _ _ h ↦ congrArg Prod.snd (e.symm.injective h))]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ∑ β : Fin 2 → Fin n, (‖O‖ * ‖wβ β‖) ^ 2 := Finset.sum_le_sum fun β _ ↦ by
              have h := pow_le_pow_left₀ (norm_nonneg _)
                ((Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) O).le_opNorm
                  (wβ β)) 2
              rwa [Matrix.l2_opNorm_toEuclideanCLM] at h
        _ = (‖O‖ * ‖w‖) ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum, hwβ_sq]
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) (Δα α₁ α₂) w‖ ^ 2 ≤
        (ε * ‖O‖ * ‖w‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ ρ : Fin 2 → R → Fin n, ∑ α : Fin 2 → Fin n,
              ‖(Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ) (Δα α₁ α₂) w).ofLp
                (e.symm (α, ρ))‖ ^ 2
          = ∑ ρ : Fin 2 → R → Fin n,
              ‖Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ) D (y ρ)‖ ^ 2 :=
            Finset.sum_congr rfl fun ρ _ ↦ by
              rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hrow]
        _ ≤ ∑ ρ : Fin 2 → R → Fin n, (ε * ‖y ρ‖) ^ 2 := Finset.sum_le_sum fun ρ _ ↦ by
            have h := (Matrix.toEuclideanCLM (n := Fin 2 → Fin n) (𝕜 := ℂ) D).le_opNorm (y ρ)
            rw [Matrix.l2_opNorm_toEuclideanCLM] at h
            exact pow_le_pow_left₀ (norm_nonneg _)
              (h.trans (mul_le_mul_of_nonneg_right hD_le (norm_nonneg _))) 2
        _ = ε ^ 2 * ∑ ρ : Fin 2 → R → Fin n, ‖y ρ‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
        _ ≤ ε ^ 2 * (‖O‖ * ‖w‖) ^ 2 := mul_le_mul_of_nonneg_left hy_sum (sq_nonneg _)
        _ = (ε * ‖O‖ * ‖w‖) ^ 2 := by ring
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2 → Fin m → Fin n) (𝕜 := ℂ)
      (Δα α₁ α₂) w), mul_nonneg (mul_nonneg hε_nn (norm_nonneg O)) (norm_nonneg w)]
  rw [hΔ_sum]
  calc ‖∑ α₁ : Fin 2 → Fin n, ∑ α₂ : Fin 2 → Fin n, Δα α₁ α₂‖
      ≤ ∑ α₁ : Fin 2 → Fin n, ‖∑ α₂ : Fin 2 → Fin n, Δα α₁ α₂‖ := norm_sum_le _ _
    _ ≤ ∑ α₁ : Fin 2 → Fin n, ∑ α₂ : Fin 2 → Fin n, ε * ‖O‖ :=
        Finset.sum_le_sum fun α₁ _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun α₂ _ ↦ hΔα_le α₁ α₂)
    _ = (n : ℝ) ^ 4 * ε * ‖O‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Global single-layer local-design perturbation (`main-ce-qaoa.tex:1568`)**: if every block
measure $\nu_b$ is an $\varepsilon$-approximate unitary $2$-design on $U(n)$, then the product
twirl over `Fin m → Fin n` approximates the ideal local Haar product twirl within
$m n^4 \varepsilon$ in operator norm. -/
theorem norm_measureTensorTwirl_productBlockMeasure_sub_le {m n : ℕ}
    {ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)} {ε : ℝ}
    (hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε (ν b))
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ‖Matrix.measureTensorTwirl (productBlockMeasure ν) 2 O -
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O‖ ≤
      (m : ℝ) * (n : ℝ) ^ 4 * ε * ‖O‖ := by
  have : ∀ b, IsProbabilityMeasure (ν b) := fun b ↦
    ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).1
  let νH : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
    fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  have hprefix : ∀ k ≤ m,
      ‖Matrix.measureTensorTwirl (blockPrefixMeasure ν k) 2 O -
        Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 O‖ ≤
        (k : ℝ) * (n : ℝ) ^ 4 * ε * ‖O‖ := fun k hk ↦ by
    induction k with
    | zero => simp [blockPrefixMeasure_zero]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let b : Fin m := ⟨k, hk_lt⟩
      have h1 : Matrix.measureTensorTwirl (blockPrefixMeasure ν (k + 1)) 2 O =
          singleBlockTwirl b (ν b) (Matrix.measureTensorTwirl (blockPrefixMeasure ν k) 2 O) := by
        simp only [blockPrefixMeasure_succ, hk_lt, ↓reduceDIte]
        exact measureTensorTwirl_singleBlockUnitary_mul b (ν b) (blockPrefixMeasure ν k) O
      have h2 : Matrix.measureTensorTwirl (blockPrefixMeasure νH (k + 1)) 2 O =
          singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
            (Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 O) := by
        simp only [blockPrefixMeasure_succ, hk_lt, ↓reduceDIte]
        exact measureTensorTwirl_singleBlockUnitary_mul b _ (blockPrefixMeasure νH k) O
      rw [h1, h2]
      set A := Matrix.measureTensorTwirl (blockPrefixMeasure ν k) 2 O
      set B := Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 O
      have hsplit : singleBlockTwirl b (ν b) A -
          singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) B =
          singleBlockTwirl b (ν b) (A - B) +
          (singleBlockTwirl b (ν b) B -
            singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) B) := by
        have hs : singleBlockTwirl b (ν b) A =
            singleBlockTwirl b (ν b) (A - B) + singleBlockTwirl b (ν b) B := by
          rw [← singleBlockTwirl_add, sub_add_cancel]
        rw [hs]; abel
      have hB_norm : ‖B‖ ≤ ‖O‖ := norm_measureTensorTwirl_le (blockPrefixMeasure νH k) 2 O
      have hAB_norm := ih hk_lt.le
      have hdiff := norm_singleBlockTwirl_sub_haar_le b (hν b) B
      have hε_nn : 0 ≤ ε := ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).2.1
      rw [hsplit]
      calc ‖singleBlockTwirl b (ν b) (A - B) +
              (singleBlockTwirl b (ν b) B -
                singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) B)‖
          ≤ ‖singleBlockTwirl b (ν b) (A - B)‖ +
            ‖singleBlockTwirl b (ν b) B -
              singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) B‖ :=
            norm_add_le _ _
        _ ≤ ‖A - B‖ + (n : ℝ) ^ 4 * ε * ‖B‖ := add_le_add (norm_singleBlockTwirl_le b (ν b) _) hdiff
        _ ≤ (k : ℝ) * (n : ℝ) ^ 4 * ε * ‖O‖ + (n : ℝ) ^ 4 * ε * ‖O‖ :=
            add_le_add hAB_norm (mul_le_mul_of_nonneg_left hB_norm (by positivity))
        _ = ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 * ε * ‖O‖ := by push_cast; ring
  exact hprefix m le_rfl

lemma measureTensorTwirl_blockPrefixMeasure_twoCopyBlockKronecker {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (k : ℕ) (B : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    Matrix.measureTensorTwirl (blockPrefixMeasure ν k) 2 (twoCopyBlockKronecker B) =
      twoCopyBlockKronecker fun c ↦
        if c.val < k then Matrix.measureTensorTwirl (ν c) 2 (B c) else B c := by
  induction k with
  | zero => simp [blockPrefixMeasure_zero]
  | succ k ih =>
    rw [blockPrefixMeasure_succ]; split_ifs with hk
    · let b : Fin m := ⟨k, hk⟩
      rw [measureTensorTwirl_singleBlockUnitary_mul, ih]
      change singleBlockTwirl b (ν b) (twoCopyBlockKronecker _) = _
      rw [singleBlockTwirl_twoCopyBlockKronecker]
      congr 1; funext c; by_cases hcb : c = b
      · subst hcb; simp [b]
      · have hne : c.val ≠ k := fun h ↦ hcb (Fin.ext h)
        simp [Function.update_of_ne hcb, show (c.val < k + 1) ↔ (c.val < k) by omega]
    · rw [ih]; congr 1; funext c
      simp [show (c.val < k + 1) ↔ (c.val < k) by have := c.isLt; omega]

/-- Factorized `O(m ε)` single-layer perturbation bound (`main-ce-qaoa.tex:1568`) on product
observables `twoCopyBlockKronecker A` with `∀ b, ‖A b‖ ≤ 1`. -/
theorem norm_measureTensorTwirl_productBlockMeasure_twoCopyBlockKronecker_sub_le {m n : ℕ}
    {ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)} {ε : ℝ}
    (hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε (ν b))
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) (hA : ∀ b, ‖A b‖ ≤ 1) :
    ‖Matrix.measureTensorTwirl (productBlockMeasure ν) 2 (twoCopyBlockKronecker A) -
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (twoCopyBlockKronecker A)‖ ≤
      (m : ℝ) * ε := by
  have : ∀ b, IsProbabilityMeasure (ν b) := fun b ↦
    ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).1
  let H : ℕ → Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ := fun k c ↦
    if c.val < k then Matrix.measureTensorTwirl (ν c) 2 (A c) else Matrix.haarTensorTwirl 2 (A c)
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m),
      ‖twoCopyBlockKronecker (H k) - twoCopyBlockKronecker (H 0)‖ ≤ (k : ℝ) * ε := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let b : Fin m := ⟨k, hk_lt⟩
      obtain ⟨_, hε_nn, hνb⟩ := (Matrix.isApproxUnitaryDesign_def 2 ε (ν b)).mp (hν b)
      have hstep_eq : twoCopyBlockKronecker (H (k + 1)) - twoCopyBlockKronecker (H k) =
          twoCopyBlockKronecker (Function.update (H k) b
            (Matrix.measureTensorTwirl (ν b) 2 (A b) - Matrix.haarTensorTwirl 2 (A b))) := by
        ext σ τ; simp only [Matrix.sub_apply, twoCopyBlockKronecker_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self]
        have h1_b : H (k + 1) b = Matrix.measureTensorTwirl (ν b) 2 (A b) := by simp [H, b]
        have h0_b : H k b = Matrix.haarTensorTwirl 2 (A b) := by simp [H, b]
        have hrest_1 : ∏ c ∈ Finset.univ.erase b, H (k + 1) c (fun r ↦ σ r c) (fun r ↦ τ r c) =
            ∏ c ∈ Finset.univ.erase b, H k c (fun r ↦ σ r c) (fun r ↦ τ r c) :=
          Finset.prod_congr rfl fun c hc ↦ by
            have hne : c.val ≠ k := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
            simp [H, show c.val < k + 1 ↔ c.val < k by omega]
        have hrest_u : ∏ c ∈ Finset.univ.erase b, Function.update (H k) b
            (Matrix.measureTensorTwirl (ν b) 2 (A b) - Matrix.haarTensorTwirl 2 (A b)) c
            (fun r ↦ σ r c) (fun r ↦ τ r c) =
            ∏ c ∈ Finset.univ.erase b, H k c (fun r ↦ σ r c) (fun r ↦ τ r c) :=
          Finset.prod_congr rfl fun c hc ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
        rw [h1_b, h0_b, hrest_1, hrest_u, Matrix.sub_apply]; ring
      have hnorm_H : ∀ c : Fin m, ‖H k c‖ ≤ 1 := fun c ↦ by
        dsimp only [H]; split_ifs
        · exact (norm_measureTensorTwirl_le (ν c) 2 (A c)).trans (hA c)
        · rw [← Matrix.measureTensorTwirl_haarProb]
          exact (norm_measureTensorTwirl_le _ 2 (A c)).trans (hA c)
      have hstep_le : ‖twoCopyBlockKronecker (H (k + 1)) - twoCopyBlockKronecker (H k)‖ ≤ ε := by
        rw [hstep_eq]; refine (norm_twoCopyBlockKronecker_le _).trans ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self]
        have hprod_le : ∏ c ∈ Finset.univ.erase b, ‖Function.update (H k) b
            (Matrix.measureTensorTwirl (ν b) 2 (A b) - Matrix.haarTensorTwirl 2 (A b)) c‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun c hc ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]; exact hnorm_H c
        calc ‖Matrix.measureTensorTwirl (ν b) 2 (A b) - Matrix.haarTensorTwirl 2 (A b)‖ *
                ∏ c ∈ Finset.univ.erase b, ‖Function.update (H k) b
                  (Matrix.measureTensorTwirl (ν b) 2 (A b) -
                    Matrix.haarTensorTwirl 2 (A b)) c‖
            ≤ (ε * ‖A b‖) * 1 := mul_le_mul (hνb (A b)) hprod_le
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hε_nn (norm_nonneg _))
          _ ≤ ε := by rw [mul_one]; simpa using mul_le_mul_of_nonneg_left (hA b) hε_nn
      calc ‖twoCopyBlockKronecker (H (k + 1)) - twoCopyBlockKronecker (H 0)‖
          ≤ ‖twoCopyBlockKronecker (H (k + 1)) - twoCopyBlockKronecker (H k)‖ +
            ‖twoCopyBlockKronecker (H k) - twoCopyBlockKronecker (H 0)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε + (k : ℝ) * ε := add_le_add hstep_le (ih hk_lt.le)
        _ = ((k + 1 : ℕ) : ℝ) * ε := by push_cast; ring
  have hprod_eq := measureTensorTwirl_blockPrefixMeasure_twoCopyBlockKronecker ν m A
  have hhaar_eq := measureTensorTwirl_blockPrefixMeasure_twoCopyBlockKronecker
    (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) m A
  simp only [Matrix.measureTensorTwirl_haarProb] at hhaar_eq
  have hHm : (fun c : Fin m ↦ if c.val < m then Matrix.measureTensorTwirl (ν c) 2 (A c) else A c) =
      H m := funext fun c ↦ by simp [H, c.isLt]
  have hH0 : (fun c : Fin m ↦ if c.val < m then Matrix.haarTensorTwirl 2 (A c) else A c) =
      H 0 := funext fun c ↦ by simp [H, c.isLt]
  rw [productBlockMeasure_def, haarProductBlockMeasure_def, productBlockMeasure_def,
    hprod_eq, hhaar_eq, hHm, hH0]
  exact hprefix m le_rfl

private lemma single_eq_twoCopyBlockKronecker {m n : ℕ} (σ τ : Fin 2 → Fin m → Fin n) :
    Matrix.single σ τ (1 : ℂ) =
      twoCopyBlockKronecker (fun b ↦ Matrix.single (fun r ↦ σ r b) (fun r ↦ τ r b) 1) := by
  ext α β
  simp only [Matrix.single_apply, twoCopyBlockKronecker_apply]
  by_cases h : σ = α ∧ τ = β
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [show (if σ = α ∧ τ = β then (1 : ℂ) else 0) = 0 by simp [h]]; symm
    obtain ⟨b, hb⟩ : ∃ b : Fin m, ¬((fun r ↦ σ r b) = (fun r ↦ α r b) ∧
        (fun r ↦ τ r b) = (fun r ↦ β r b)) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun r ↦ funext fun b ↦ congrFun (hall b).1 r,
        funext fun r ↦ funext fun b ↦ congrFun (hall b).2 r⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

/-- **Local twirl to $\{I, \mathrm{SWAP}\}^m$ (`main-ce-qaoa.tex:1596–1600`)**: for every global
two-copy operator $O$, `Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O` lies in the
span of `{blockSwapBasis η | η : Fin m → Bool}`. -/
theorem exists_coeffs_measureTensorTwirl_haarProductBlockMeasure {m n : ℕ}
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ∃ c : (Fin m → Bool) → ℂ,
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O =
        ∑ η : Fin m → Bool, c η • blockSwapBasis η := by
  have hprod : ∀ B : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ,
      ∃ c : (Fin m → Bool) → ℂ,
        Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (twoCopyBlockKronecker B) =
          ∑ η : Fin m → Bool, c η • blockSwapBasis η := fun B ↦ by
    have hcomm : ∀ b : Fin m, ∃ α β : ℂ,
        Matrix.haarTensorTwirl 2 (B b) = α • 1 + β • Matrix.swapTensor (Fin n) := fun b ↦ by
      rw [← Matrix.commute_forall_unitaryGroup_two_iff]
      intro U
      have hU := Matrix.unitary_piKronecker_conj_haarTensorTwirl 2 (B b) U
      have hU' : (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
          Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
        rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
        have hu : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem U.2
        simp [hu]
      calc Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)) *
              Matrix.haarTensorTwirl 2 (B b)
          = (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)) *
              Matrix.haarTensorTwirl 2 (B b)) * 1 := (Matrix.mul_one _).symm
        _ = (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)) *
              Matrix.haarTensorTwirl 2 (B b) *
              (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)))ᴴ) *
              Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)) := by
            rw [← hU']; simp only [Matrix.mul_assoc]
        _ = Matrix.haarTensorTwirl 2 (B b) *
              Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin n) (Fin n) ℂ)) := by
            rw [hU]
    choose α β hαβ using hcomm
    refine ⟨fun η ↦ ∏ b : Fin m, if η b then β b else α b, ?_⟩
    rw [haarProductBlockMeasure_def, productBlockMeasure_def,
      measureTensorTwirl_blockPrefixMeasure_twoCopyBlockKronecker]
    ext σ τ
    simp only [Matrix.measureTensorTwirl_haarProb, twoCopyBlockKronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply, blockSwapBasis_apply, smul_eq_mul]
    have hfac : ∀ b : Fin m,
        (if b.val < m then Matrix.haarTensorTwirl 2 (B b) else B b)
          (fun r ↦ σ r b) (fun r ↦ τ r b) =
        ∑ x : Bool, (if x then β b else α b) *
          (if (if x then σ 0 b = τ 1 b ∧ σ 1 b = τ 0 b
               else σ 0 b = τ 0 b ∧ σ 1 b = τ 1 b) then (1 : ℂ) else 0) := fun b ↦ by
      rw [show (if b.val < m then Matrix.haarTensorTwirl 2 (B b) else B b) =
          Matrix.haarTensorTwirl 2 (B b) by simp [b.isLt],
        hαβ b, Fintype.sum_bool]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.swapTensor_apply,
        Matrix.one_apply, funext_iff, Fin.forall_fin_two, Bool.false_eq_true, ↓reduceIte,
        add_comm]
    simp_rw [hfac, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  have hO : O = ∑ p : (Fin 2 → Fin m → Fin n) × (Fin 2 → Fin m → Fin n),
      O p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    ext α β; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (α, β) (fun p _ hp ↦ by
      by_cases h1 : p.1 = α
      · by_cases h2 : p.2 = β
        · exact absurd (Prod.ext h1 h2) hp
        · simp [h1, h2]
      · simp [h1]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have htwirl_sum : ∀ s : Finset ((Fin 2 → Fin m → Fin n) × (Fin 2 → Fin m → Fin n)),
      ∀ f : (Fin 2 → Fin m → Fin n) × (Fin 2 → Fin m → Fin n) →
        Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ,
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (∑ p ∈ s, f p) =
        ∑ p ∈ s, Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (f p) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, measureTensorTwirl_add, ih, Finset.sum_insert ha]
  choose c_p hc_p using fun p : (Fin 2 → Fin m → Fin n) × (Fin 2 → Fin m → Fin n) ↦
    hprod (fun b ↦ Matrix.single (fun r ↦ p.1 r b) (fun r ↦ p.2 r b) 1)
  refine ⟨fun η ↦ ∑ p : (Fin 2 → Fin m → Fin n) × (Fin 2 → Fin m → Fin n),
      O p.1 p.2 * c_p p η, ?_⟩
  conv_lhs => rw [hO, htwirl_sum]
  simp_rw [measureTensorTwirl_smul, single_eq_twoCopyBlockKronecker, hc_p, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  simp_rw [Finset.sum_smul]

private lemma singleBlockUnitary_comm {m n : ℕ} {b₁ b₂ : Fin m} (hbb : b₁ ≠ b₂)
    (u₁ u₂ : Matrix.unitaryGroup (Fin n) ℂ) :
    singleBlockUnitary b₁ u₁ * singleBlockUnitary b₂ u₂ =
      singleBlockUnitary b₂ u₂ * singleBlockUnitary b₁ u₁ := by
  ext1; simp only [Submonoid.coe_mul, singleBlockUnitary_def, coe_blockProductUnitary,
    Matrix.piKronecker_mul]
  congr 1; funext c
  by_cases h1 : c = b₁ <;> by_cases h2 : c = b₂ <;> simp [h1, h2, hbb, hbb.symm]

private lemma singleBlockTwirl_comm {m n : ℕ} {b₁ b₂ : Fin m} (hbb : b₁ ≠ b₂)
    (μ₁ μ₂ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    singleBlockTwirl b₁ μ₁ (singleBlockTwirl b₂ μ₂ O) =
      singleBlockTwirl b₂ μ₂ (singleBlockTwirl b₁ μ₁ O) := by
  let φ₁ (u : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    Matrix.piKronecker fun _ : Fin 2 ↦
      (singleBlockUnitary b₁ u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
  let φ₂ (v : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    Matrix.piKronecker fun _ : Fin 2 ↦
      (singleBlockUnitary b₂ v : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
  have hL : singleBlockTwirl b₁ μ₁ (singleBlockTwirl b₂ μ₂ O) =
      ∫ u, ∫ v, (φ₁ u * φ₂ v) * O * (φ₁ u * φ₂ v)ᴴ ∂μ₂ ∂μ₁ := by
    rw [singleBlockTwirl]; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    change φ₁ u * singleBlockTwirl b₂ μ₂ O * (φ₁ u)ᴴ = _
    rw [singleBlockTwirl,
      mul_integral_mul_block (integrable_singleBlockTwirl b₂ μ₂ O) (φ₁ u) (φ₁ u)ᴴ]
    congr 1; funext v; dsimp only [φ₁, φ₂]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hR : singleBlockTwirl b₂ μ₂ (singleBlockTwirl b₁ μ₁ O) =
      ∫ v, ∫ u, (φ₁ u * φ₂ v) * O * (φ₁ u * φ₂ v)ᴴ ∂μ₁ ∂μ₂ := by
    rw [singleBlockTwirl]; refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change φ₂ v * singleBlockTwirl b₁ μ₁ O * (φ₂ v)ᴴ = _
    rw [singleBlockTwirl,
      mul_integral_mul_block (integrable_singleBlockTwirl b₁ μ₁ O) (φ₂ v) (φ₂ v)ᴴ]
    congr 1; funext u
    have hcomm : φ₂ v * φ₁ u = φ₁ u * φ₂ v := by
      simp only [φ₁, φ₂, Matrix.piKronecker_mul]
      have hs := congrArg Subtype.val (singleBlockUnitary_comm hbb u v)
      simp only [Submonoid.coe_mul] at hs; simp [hs]
    calc φ₂ v * (φ₁ u * O * (φ₁ u)ᴴ) * (φ₂ v)ᴴ
        = (φ₂ v * φ₁ u) * O * (φ₂ v * φ₁ u)ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (φ₁ u * φ₂ v) * O * (φ₁ u * φ₂ v)ᴴ := by rw [hcomm]
  have hint : Integrable (Function.uncurry fun u v ↦
      (φ₁ u * φ₂ v) * O * (φ₁ u * φ₂ v)ᴴ) (μ₁.prod μ₂) := by
    have hc : Continuous fun p : Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
        (φ₁ p.1 * φ₂ p.2) * O * (φ₁ p.1 * φ₂ p.2)ᴴ := by
      have h1 : Continuous φ₁ := continuous_matrix fun _ _ ↦ by
        simp only [φ₁, Matrix.piKronecker_apply]
        exact continuous_finsetProd _ fun _ _ ↦
          (continuous_singleBlockUnitary b₁).subtype_val.matrix_elem _ _
      have h2 : Continuous φ₂ := continuous_matrix fun _ _ ↦ by
        simp only [φ₂, Matrix.piKronecker_apply]
        exact continuous_finsetProd _ fun _ _ ↦
          (continuous_singleBlockUnitary b₂).subtype_val.matrix_elem _ _
      exact ((h1.comp continuous_fst).mul (h2.comp continuous_snd)).mul_const O |>.mul
        (((h1.comp continuous_fst).mul (h2.comp continuous_snd)).matrix_conjTranspose)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hL, hR, MeasureTheory.integral_integral_swap hint]

private lemma singleBlockTwirl_haar_idem {m n : ℕ} (b : Fin m)
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
        (singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) O) =
      singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) O := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  let φ (u : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    Matrix.piKronecker fun _ : Fin 2 ↦
      (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
  have hφ_mul : ∀ u v : Matrix.unitaryGroup (Fin n) ℂ, φ (u * v) = φ u * φ v := fun u v ↦ by
    simp only [φ, singleBlockUnitary_def, coe_blockProductUnitary]
    rw [Matrix.piKronecker_mul]; congr 1; funext _
    rw [Matrix.piKronecker_mul]; congr 1; funext c; by_cases hc : c = b <;> simp [hc]
  rw [singleBlockTwirl]
  have hinner : ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
      φ u * singleBlockTwirl b haar O * (φ u)ᴴ = singleBlockTwirl b haar O := fun u ↦ by
    rw [singleBlockTwirl,
      mul_integral_mul_block (integrable_singleBlockTwirl b haar O) (φ u) (φ u)ᴴ]
    have hshift : (fun v : Matrix.unitaryGroup (Fin n) ℂ ↦ φ u * (φ v * O * (φ v)ᴴ) * (φ u)ᴴ) =
        fun v ↦ φ (u * v) * O * (φ (u * v))ᴴ := funext fun v ↦ by
      simp only [hφ_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change (∫ v, φ u * (φ v * O * (φ v)ᴴ) * (φ u)ᴴ ∂haar) = _
    rw [hshift]
    exact Matrix.integral_unitaryGroup_mul_left (fun w ↦ φ w * O * (φ w)ᴴ) u
  change (∫ u, φ u * singleBlockTwirl b haar O * (φ u)ᴴ ∂haar) = _
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

private lemma trace_integral_block {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).trace = ∫ x, (f x).trace ∂μ := by
  let trCLM : Matrix ι ι ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous (Matrix.traceLinearMap ι ℂ ℂ) (Fintype.card ι)
      Matrix.norm_trace_le_card_mul_l2_opNorm
  exact (trCLM.integral_comp_comm hf).symm

private lemma conjTranspose_integral_block {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ)ᴴ = ∫ x, (f x)ᴴ ∂μ := by
  let ctCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    LinearMap.mkContinuous
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A ↦ by
          change (r • A)ᴴ = r • Aᴴ
          ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
      1 fun A ↦ by change ‖Aᴴ‖ ≤ 1 * ‖A‖; rw [one_mul, Matrix.l2_opNorm_conjTranspose]
  exact (ctCLM.integral_comp_comm hf).symm

private lemma trace_conjTranspose_singleBlockTwirl_mul {m n : ℕ} (b : Fin m)
    (X Y : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ((singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) X)ᴴ * Y).trace =
      (Xᴴ * singleBlockTwirl b (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) Y).trace := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  let φ : Matrix.unitaryGroup (Fin n) ℂ →
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    fun u ↦ Matrix.piKronecker fun _ : Fin 2 ↦
      (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
  have hct : (singleBlockTwirl b haar X)ᴴ = singleBlockTwirl b haar Xᴴ := by
    rw [singleBlockTwirl, conjTranspose_integral_block (integrable_singleBlockTwirl b haar X),
      singleBlockTwirl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    change (φ u * X * (φ u)ᴴ)ᴴ = φ u * Xᴴ * (φ u)ᴴ
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hint1 : Integrable (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦
      1 * (φ u * Xᴴ * (φ u)ᴴ) * Y) haar :=
    (mulLRBlock 1 Y).integrable_comp (integrable_singleBlockTwirl b haar Xᴴ)
  have hint2 : Integrable (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦
      Xᴴ * (φ u * Y * (φ u)ᴴ) * 1) haar :=
    (mulLRBlock Xᴴ 1).integrable_comp (integrable_singleBlockTwirl b haar Y)
  have hLHS : ((singleBlockTwirl b haar X)ᴴ * Y).trace =
      ∫ u, (φ u * Xᴴ * (φ u)ᴴ * Y).trace ∂haar := by
    rw [hct, ← Matrix.one_mul (singleBlockTwirl b haar Xᴴ), singleBlockTwirl,
      mul_integral_mul_block (integrable_singleBlockTwirl b haar Xᴴ) 1 Y,
      trace_integral_block hint1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [Matrix.one_mul]
  have hRHS : (Xᴴ * singleBlockTwirl b haar Y).trace =
      ∫ u, (Xᴴ * (φ u * Y * (φ u)ᴴ)).trace ∂haar := by
    rw [← Matrix.mul_one (Xᴴ * singleBlockTwirl b haar Y), singleBlockTwirl,
      mul_integral_mul_block (integrable_singleBlockTwirl b haar Y) Xᴴ 1,
      trace_integral_block hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [Matrix.mul_one]
  have hinv_fn : ∀ u : Matrix.unitaryGroup (Fin n) ℂ, φ u⁻¹ = (φ u)ᴴ := fun u ↦ by
    dsimp only [φ]
    rw [Matrix.piKronecker_conjTranspose]
    congr 1; funext _
    have hu : (u⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = (u : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
      Matrix.star_eq_conjTranspose (u : Matrix (Fin n) (Fin n) ℂ) ▸ rfl
    ext i j
    simp only [singleBlockUnitary_def, coe_blockProductUnitary, Matrix.piKronecker_apply,
      Matrix.conjTranspose_apply, star_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    by_cases hc : c = b
    · subst hc; simp [hu, Matrix.conjTranspose_apply]
    · simp [hc, Matrix.one_apply, eq_comm]
  have hinv_int : (∫ u, (Xᴴ * (φ u * Y * (φ u)ᴴ)).trace ∂haar) =
      ∫ u, (Xᴴ * (φ u⁻¹ * Y * (φ u⁻¹)ᴴ)).trace ∂haar :=
    (Matrix.integral_unitaryGroup_inv
      (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦ (Xᴴ * (φ u * Y * (φ u)ᴴ)).trace)).symm
  rw [hLHS, hRHS, hinv_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [hinv_fn u, Matrix.conjTranspose_conjTranspose]
  calc (φ u * Xᴴ * (φ u)ᴴ * Y).trace
      = ((φ u * Xᴴ * (φ u)ᴴ) * Y).trace := rfl
    _ = (Y * (φ u * Xᴴ * (φ u)ᴴ)).trace := Matrix.trace_mul_comm _ Y
    _ = ((Y * φ u) * (Xᴴ * (φ u)ᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * (φ u)ᴴ) * (Y * φ u)).trace := Matrix.trace_mul_comm _ _
    _ = (Xᴴ * ((φ u)ᴴ * Y * φ u)).trace := by simp only [Matrix.mul_assoc]

private lemma measureTensorTwirl_haarPrefix_idem {m n : ℕ} (k : ℕ)
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    let νH : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
      fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
    Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2
        (Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 O) =
      Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 O ∧
      ∀ b : Fin m, k ≤ b.val →
        Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 (singleBlockTwirl b (νH b) O) =
          singleBlockTwirl b (νH b) (Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 O) := by
  intro νH
  induction k generalizing O with
  | zero => simp [blockPrefixMeasure_zero]
  | succ k ih =>
    by_cases hk : k < m
    · let b₀ : Fin m := ⟨k, hk⟩
      have hstep : ∀ Z, Matrix.measureTensorTwirl (blockPrefixMeasure νH (k + 1)) 2 Z =
          singleBlockTwirl b₀ (νH b₀) (Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 Z) :=
        fun Z ↦ by
          simp only [blockPrefixMeasure_succ, hk, ↓reduceDIte]
          exact measureTensorTwirl_singleBlockUnitary_mul b₀ (νH b₀) (blockPrefixMeasure νH k) Z
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rw [hstep, hstep, (ih _).2 b₀ (le_refl _), (ih O).1, singleBlockTwirl_haar_idem]
      · have hne : b₀ ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [b₀] at hv; omega
        rw [hstep, hstep, (ih _).2 b (by omega), singleBlockTwirl_comm hne]
    · simp only [blockPrefixMeasure_succ, hk, ↓reduceDIte]
      exact ⟨(ih O).1, fun b hb ↦ (ih O).2 b (by omega)⟩

private lemma trace_conjTranspose_haarPrefix_mul {m n : ℕ} (k : ℕ)
    (X Y : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    let νH : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
      fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
    ((Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 X)ᴴ * Y).trace =
      (Xᴴ * Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 Y).trace := by
  intro νH
  induction k generalizing X Y with
  | zero => simp [blockPrefixMeasure_zero]
  | succ k ih =>
    by_cases hk : k < m
    · let b₀ : Fin m := ⟨k, hk⟩
      have hstep : ∀ Z, Matrix.measureTensorTwirl (blockPrefixMeasure νH (k + 1)) 2 Z =
          singleBlockTwirl b₀ (νH b₀) (Matrix.measureTensorTwirl (blockPrefixMeasure νH k) 2 Z) :=
        fun Z ↦ by
          simp only [blockPrefixMeasure_succ, hk, ↓reduceDIte]
          exact measureTensorTwirl_singleBlockUnitary_mul b₀ (νH b₀) (blockPrefixMeasure νH k) Z
      rw [hstep X, trace_conjTranspose_singleBlockTwirl_mul, ih,
        (measureTensorTwirl_haarPrefix_idem k Y).2 b₀ (le_refl _), hstep Y]
    · simp only [blockPrefixMeasure_succ, hk, ↓reduceDIte]; exact ih X Y

/-- `Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2` is idempotent. -/
theorem measureTensorTwirl_haarProductBlockMeasure_idem (m n : ℕ)
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2
        (Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O) =
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O :=
  (measureTensorTwirl_haarPrefix_idem (m := m) (n := n) m O).1

/-- Self-adjointness of `Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2` with respect
to `Tr(Xᴴ * Y)`. -/
theorem trace_conjTranspose_haarProductBlockMeasure_mul (m n : ℕ)
    (X Y : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ((Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 X)ᴴ * Y).trace =
      (Xᴴ * Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 Y).trace :=
  trace_conjTranspose_haarPrefix_mul (m := m) (n := n) m X Y

/-- Orthogonal Pythagorean decomposition across
`Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2`. -/
theorem frobeniusNorm_sq_eq_haarProductBlockMeasure_add_sub (m n : ℕ)
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    frobeniusNorm O ^ 2 =
      frobeniusNorm (Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O) ^ 2 +
        frobeniusNorm (O - Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 O) ^ 2 := by
  let Tw := Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2
  let P := Tw O
  let Q := O - P
  have horth : (Pᴴ * Q).trace = 0 := by
    rw [trace_conjTranspose_haarProductBlockMeasure_mul]
    have hTwQ : Tw Q = 0 := by
      dsimp only [Q, P, Tw]
      rw [measureTensorTwirl_sub, measureTensorTwirl_haarProductBlockMeasure_idem, sub_self]
    change (Oᴴ * Tw Q).trace = 0
    rw [hTwQ, Matrix.mul_zero, Matrix.trace_zero]
  have horth_re : (∑ i : Fin 2 → Fin m → Fin n, ∑ j : Fin 2 → Fin m → Fin n,
      (star (P i j) * Q i j + star (Q i j) * P i j)).re = 0 := by
    have hPQ : ∑ i, ∑ j, star (P i j) * Q i j = 0 := by
      rw [Finset.sum_comm]
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        using horth
    have hQP : ∑ i, ∑ j, star (Q i j) * P i j = 0 := by
      have h := congrArg star hPQ
      simp only [star_sum, star_mul', star_star, star_zero] at h
      simpa [mul_comm] using h
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
      hPQ, hQP, add_zero, Complex.zero_re]
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq,
    ← Finset.sum_add_distrib]
  have hsum_add : ∑ i : Fin 2 → Fin m → Fin n,
      ((∑ j : Fin 2 → Fin m → Fin n, ‖P i j‖ ^ 2) +
        (∑ j : Fin 2 → Fin m → Fin n, ‖Q i j‖ ^ 2)) =
      ∑ i, ∑ j, (‖P i j‖ ^ 2 + ‖Q i j‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  rw [hsum_add, ← sub_eq_zero]
  have hdiff : (∑ i : Fin 2 → Fin m → Fin n, ∑ j : Fin 2 → Fin m → Fin n, ‖O i j‖ ^ 2) -
      (∑ i : Fin 2 → Fin m → Fin n, ∑ j : Fin 2 → Fin m → Fin n, (‖P i j‖ ^ 2 + ‖Q i j‖ ^ 2)) =
      (∑ i : Fin 2 → Fin m → Fin n, ∑ j : Fin 2 → Fin m → Fin n,
        (star (P i j) * Q i j + star (Q i j) * P i j)).re := by
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hO : O i j = P i j + Q i j := by simp [Q]
    rw [hO, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    simp [Complex.add_re, Complex.mul_re, mul_comm]; ring
  rw [hdiff, horth_re]

end LocalBlockTwirlAndPerturbation

/-! ### 2. Shared two-copy unitary conjugation helpers -/

section TwoCopyAd

/-- Two-copy adjoint action $O \mapsto (U \otimes U) O (U \otimes U)^\dagger$. -/
def twoCopyAd {d : Type*} [Fintype d] (U : Matrix d d ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  Matrix.piKronecker (fun _ : Fin 2 ↦ U) * X *
    (Matrix.piKronecker (fun _ : Fin 2 ↦ U))ᴴ

lemma twoCopyAd_def {d : Type*} [Fintype d] (U : Matrix d d ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd U X = Matrix.piKronecker (fun _ : Fin 2 ↦ U) * X *
      (Matrix.piKronecker (fun _ : Fin 2 ↦ U))ᴴ := rfl

@[simp] lemma twoCopyAd_one {d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) : twoCopyAd (1 : Matrix d d ℂ) X = X := by
  simp [twoCopyAd_def]

lemma twoCopyAd_mul {d : Type*} [Fintype d] (U V : Matrix d d ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd (U * V) X = twoCopyAd U (twoCopyAd V X) := by
  have hpi : Matrix.piKronecker (fun _ : Fin 2 ↦ U * V) =
      Matrix.piKronecker (fun _ : Fin 2 ↦ U) * Matrix.piKronecker (fun _ : Fin 2 ↦ V) :=
    (Matrix.piKronecker_mul (fun _ : Fin 2 ↦ U) (fun _ : Fin 2 ↦ V)).symm
  rw [twoCopyAd_def, twoCopyAd_def, twoCopyAd_def, hpi, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma twoCopyAd_smul {d : Type*} [Fintype d] (U : Matrix d d ℂ) (c : ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd U (c • X) = c • twoCopyAd U X := by
  simp [twoCopyAd_def]

lemma twoCopyAd_add {d : Type*} [Fintype d] (U : Matrix d d ℂ)
    (X Y : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd U (X + Y) = twoCopyAd U X + twoCopyAd U Y := by
  simp [twoCopyAd_def, Matrix.mul_add, Matrix.add_mul]

lemma twoCopyAd_unit_smul {d : Type*} [Fintype d] {α : ℂ} (hα : α * star α = 1)
    (U : Matrix d d ℂ) (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd (α • U) X = twoCopyAd U X := by
  have hpi : Matrix.piKronecker (fun _ : Fin 2 ↦ α • U) =
      (α ^ 2) • Matrix.piKronecker (fun _ : Fin 2 ↦ U) := by
    ext σ τ; simp [Matrix.piKronecker_apply, Fin.prod_univ_two, sq]; ring
  rw [twoCopyAd_def, hpi, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  have hsc : α ^ 2 * star (α ^ 2) = 1 := by
    rw [star_pow, ← mul_pow, hα, one_pow]
  rw [mul_comm, hsc, one_smul, twoCopyAd_def]

theorem frobeniusNorm_twoCopyAd {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    frobeniusNorm (twoCopyAd U X) = frobeniusNorm X := by
  have hU2 : Matrix.piKronecker (fun _ : Fin 2 ↦ U) ∈ Matrix.unitaryGroup (Fin 2 → d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    simp [hUU]
  have hU2h : (Matrix.piKronecker (fun _ : Fin 2 ↦ U))ᴴ ∈ Matrix.unitaryGroup (Fin 2 → d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU2
  exact frobeniusNorm_unitary_conj hU2 hU2h X

theorem twoCopyAd_diag {d : Type*} [Fintype d] [DecidableEq d] (ω : d → ℝ) (θ : ℝ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) (σ τ : Fin 2 → d) :
    twoCopyAd (Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (θ : ℂ) * (ω k : ℂ))) X σ τ =
      Complex.exp (-Complex.I * (θ : ℂ) *
        ((ω (σ 0) + ω (σ 1) - ω (τ 0) - ω (τ 1) : ℝ) : ℂ)) * X σ τ := by
  let D : Matrix d d ℂ := Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (θ : ℂ) * (ω k : ℂ))
  have hpi : Matrix.piKronecker (fun _ : Fin 2 ↦ D) =
      Matrix.diagonal fun α : Fin 2 → d ↦
        Complex.exp (-Complex.I * (θ : ℂ) * ((ω (α 0) + ω (α 1) : ℝ) : ℂ)) := by
    ext α β
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.diagonal_apply, D]
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte, ← Complex.exp_add]; congr 1; push_cast; ring
    · have hne : ¬ (α 0 = β 0 ∧ α 1 = β 1) := fun ⟨h0, h1⟩ ↦
        hαβ (funext fun r ↦ by fin_cases r <;> assumption)
      by_cases h0 : α 0 = β 0
      · have h1 : α 1 ≠ β 1 := fun h1 ↦ hne ⟨h0, h1⟩
        simp [hαβ, h0, h1]
      · simp [hαβ, h0]
  rw [twoCopyAd_def, hpi, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  rw [mul_assoc, mul_comm (X σ τ), ← mul_assoc, ← Complex.exp_add, mul_assoc]
  congr 2; push_cast; ring

end TwoCopyAd

end Papers.arxiv_2511_14296
