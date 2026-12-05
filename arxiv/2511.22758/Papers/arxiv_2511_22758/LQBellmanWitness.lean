module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import Papers.arxiv_2511_22758.LQBellman

/-!
# Concrete Non-Degenerate Witnesses and Counterexamples for Theorem 2 Converse

Concrete `Fin 1 × Fin 1` witnesses jointly inhabiting the Theorem 2 converse theorems
(`Papers.«arxiv-2511.22758».LQBellman`) and two sharpness counterexamples clarifying the
deterministic/randomized open-loop vs. trajectory-level and `K.polar` distinctions
(`arXiv:2511.22758`, Sections 2 and 5, `25cdcArxiv.tex`).

## Main declarations

- `witness_lqBellman_fixedPoint_converse`: joint non-vacuous `Fin 1 × Fin 1` witness for
  `lqBellman_fixedPoint_converse` (`act t xs := -xs (Fin.last t)`, `mod = (1, 1, I₂)`, `γ = 2`),
  proving `lqGainBound` at `γ = 2`, failure at `γ = 1` and for `act ≡ 0`, non-pointedness of
  `K := lqDetCostToGoCone act`, and full verification of `hLin` for every `p ∈ K`.
- `witness_lqCostToGoCone_converse`: joint non-vacuous `Fin 1 × Fin 1` witness for
  `lqCostToGoCone_converse` with a genuinely randomized non-Dirac causal law
  `μ (t + 1) xs := diracTwoPointPMF 0 ((1 / 2) • xs (Fin.last (t + 1)))`, verifying `lqGainBound`
  at `γ = 2`, failure at `γ = 1`, non-pointedness of `lqCostToGoCone mod μ`, and exact
  trajectory-distribution fixed-point equality `0 = 0`.
- `counterexample_lq_multiModel_randomized_openLoop`: `Fin 1 × Fin 1` separation counterexample
  showing that under open-loop deterministic disturbances `w : ℕ → EuclideanSpace ℝ n`, a single
  randomized law `μ` can satisfy `lqGainBound` for two distinct models `mod₁ ≠ mod₂` at `γ = 2`
  while `⟪lqCostMatrix mod₁ 2, lqHistoryZ mod₂ μ w₀ 3⟫ = 2 > 0`, precluding a shared dual cone `K`
  containing both `lqModelBellmanPair modᵢ 2` and putting both moment pairs in `K.polar`.
- `counterexample_lq_converse_off_polar`: sharpness counterexample off `K.polar` for Theorem 2
  converse, constructing `mod = ((1 / 2) • I, 0, symmSingle (.inl 0) (.inl 0))` (`γ = 2`) and
  `act t _ := (2 ^ t) • e₁` with `lqBellmanRHS K Z 0 0 = 0 < ⊤ = ⨆ p ∈ K, ...` at `Z ∉ K.polar`.
-/

public section

namespace Papers.arxiv_2511_22758

open Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

section LQConverseWitness

private def e1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

@[simp] private lemma e1_apply (r : ℝ) (i : Fin 1) : (e1 r).ofLp i = r := rfl

private lemma e1_zero : e1 0 = 0 := by ext i; simp

private lemma pmfFinExpect_le {α : Type*} (p : { p : PMF α // p.support.Finite })
    {f g : α → ℝ} (h : ∀ a ∈ p.1.support, f a ≤ g a) :
    pmfFinExpect p f ≤ pmfFinExpect p g := by
  rw [pmfFinExpect_def, pmfFinExpect_def]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  exact smul_le_smul_of_nonneg_left (h a (p.2.mem_toFinset.mp ha)) ENNReal.toReal_nonneg

private lemma pmfFinExpect_diracTwoPointPMF {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (μ δ : E) (f : E → F) :
    pmfFinExpect (diracTwoPointPMF μ δ) f = (1 / 2 : ℝ) • (f (μ + δ) + f (μ - δ)) := by
  rw [← integral_toProbMeasure, toProbMeasure_diracTwoPointPMF, integral_diracTwoPoint]

private lemma pmfFinExpect_add_const {α : Type*} (p : { p : PMF α // p.support.Finite })
    (c : ℝ) (f : α → ℝ) : pmfFinExpect p (fun a ↦ f a + c) = pmfFinExpect p f + c := by
  rw [pmfFinExpect_add, pmfFinExpect_const]

private lemma pmfFinExpect_mul_left {α : Type*} (p : { p : PMF α // p.support.Finite })
    (c : ℝ) (f : α → ℝ) : pmfFinExpect p (fun a ↦ c * f a) = c * pmfFinExpect p f := by
  simp only [pmfFinExpect_def, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma iInf_pmfFinExpect_const_add {α : Type*} [Nonempty α] (c : ℝ) (g : α → ℝ) :
    (⨅ ν : { r : PMF α // r.support.Finite }, ((c + pmfFinExpect ν g : ℝ) : EReal)) =
      ⨅ v : α, ((c + g v : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun v ↦ iInf_le_of_le (pmfFinPure v) (by simp))
    (le_iInf fun ν ↦ ?_)
  by_cases hbot : (⨅ v : α, ((c + g v : ℝ) : EReal)) = ⊥
  · rw [hbot]; exact bot_le
  · have htop : (⨅ v : α, ((c + g v : ℝ) : EReal)) ≠ ⊤ := by
      let v₀ : α := Classical.arbitrary α
      exact (lt_of_le_of_lt (iInf_le _ v₀) (EReal.coe_lt_top _)).ne
    obtain ⟨L, hL⟩ : ∃ L : ℝ, (L : EReal) = ⨅ v : α, ((c + g v : ℝ) : EReal) := by
      cases hval : (⨅ v : α, ((c + g v : ℝ) : EReal)) with
      | bot => exact absurd hval hbot
      | top => exact absurd hval htop
      | coe r => exact ⟨r, rfl⟩
    rw [← hL, EReal.coe_le_coe_iff]
    have hv_le : ∀ v : α, L ≤ c + g v := fun v ↦
      EReal.coe_le_coe_iff.mp (hL.symm ▸ iInf_le _ v)
    calc L = pmfFinExpect ν (fun _ ↦ L) := (pmfFinExpect_const ν L).symm
      _ ≤ pmfFinExpect ν (fun v ↦ c + g v) := pmfFinExpect_le ν fun v _ ↦ hv_le v
      _ = c + pmfFinExpect ν g := by rw [pmfFinExpect_add, pmfFinExpect_const]

private lemma inner_S_outerSelf_fin1 (S : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1))
    (x u ζ : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
      S.toMatrix (.inl (.inl 0)) (.inl (.inl 0)) * x.ofLp 0 ^ 2 +
        2 * S.toMatrix (.inl (.inl 0)) (.inl (.inr 0)) * (x.ofLp 0 * u.ofLp 0) +
        S.toMatrix (.inl (.inr 0)) (.inl (.inr 0)) * u.ofLp 0 ^ 2 +
        2 * (S.toMatrix (.inl (.inl 0)) (.inr 0) * x.ofLp 0 +
          S.toMatrix (.inl (.inr 0)) (.inr 0) * u.ofLp 0) * ζ.ofLp 0 +
        S.toMatrix (.inr 0) (.inr 0) * ζ.ofLp 0 ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumTripleLp_apply_inl_inl,
    sumTripleLp_apply_inl_inr, sumTripleLp_apply_inr]
  have h1 : S.toMatrix (.inl (.inr 0)) (.inl (.inl 0)) =
      S.toMatrix (.inl (.inl 0)) (.inl (.inr 0)) := S.toMatrix_apply_comm _ _
  have h2 : S.toMatrix (.inr 0) (.inl (.inl 0)) =
      S.toMatrix (.inl (.inl 0)) (.inr 0) := S.toMatrix_apply_comm _ _
  have h3 : S.toMatrix (.inr 0) (.inl (.inr 0)) =
      S.toMatrix (.inl (.inr 0)) (.inr 0) := S.toMatrix_apply_comm _ _
  rw [h1, h2, h3]
  ring

private lemma inner_Q_outerSelf_fin1 (Q : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1))
    (x u : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      Q.toMatrix (.inl 0) (.inl 0) * x.ofLp 0 ^ 2 +
        2 * Q.toMatrix (.inl 0) (.inr 0) * (x.ofLp 0 * u.ofLp 0) +
        Q.toMatrix (.inr 0) (.inr 0) * u.ofLp 0 ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr]
  rw [Q.toMatrix_apply_comm (.inr 0) (.inl 0)]
  ring

private noncomputable def topLeftBlockFin1
    (S : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)) :
    Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ S.toMatrix (.inl a) (.inl b))
    (by ext a b; simp [S.toMatrix_apply_comm])

private lemma toMatrix_topLeftBlockFin1
    (S : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)) :
    (topLeftBlockFin1 S).toMatrix = Matrix.of fun a b ↦ S.toMatrix (.inl a) (.inl b) :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

private lemma inner_topLeftBlockFin1 (S : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1))
    (x u : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (topLeftBlockFin1 S) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u 0)) := by
  rw [inner_Q_outerSelf_fin1, inner_S_outerSelf_fin1, toMatrix_topLeftBlockFin1]
  simp only [Matrix.of_apply, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

private lemma iInf_quad_fin1_eq_bot_of_neg {c0 b a : ℝ} (ha : a < 0) :
    (⨅ v : EuclideanSpace ℝ (Fin 1), ((c0 + b * v.ofLp 0 + a * v.ofLp 0 ^ 2 : ℝ) : EReal)) =
      ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]; intro r
  let N : ℝ := |c0 - r| / (-a) + 1
  have hapos : 0 < -a := neg_pos.mpr ha
  have hN1 : 1 ≤ N := le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hapos.le)
  have hmul : |c0 - r| < (-a) * N := by
    calc |c0 - r| = (-a) * (|c0 - r| / (-a)) := (mul_div_cancel₀ _ hapos.ne').symm
      _ < (-a) * N := mul_lt_mul_of_pos_left (lt_add_one _) hapos
  have hmul2 : (-a) * N ≤ (-a) * N ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : N ≤ N ^ 2) hapos.le
  have hsum_neg : (c0 + b * N + a * N ^ 2) + (c0 + b * (-N) + a * (-N) ^ 2) < 2 * r := by
    linarith [le_abs_self (c0 - r)]
  by_cases h1 : c0 + b * N + a * N ^ 2 < r
  · exact lt_of_le_of_lt (iInf_le _ (e1 N)) (EReal.coe_lt_coe_iff.mpr (by simpa using h1))
  · exact lt_of_le_of_lt (iInf_le _ (e1 (-N)))
      (EReal.coe_lt_coe_iff.mpr (by simpa using (by linarith : c0 + b * (-N) + a * (-N) ^ 2 < r)))

private lemma iInf_lin_fin1_eq_bot {c0 b : ℝ} (hb : b ≠ 0) :
    (⨅ v : EuclideanSpace ℝ (Fin 1), ((c0 + b * v.ofLp 0 : ℝ) : EReal)) = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]; intro r
  refine lt_of_le_of_lt (iInf_le _ (e1 ((r - 1 - c0) / b))) (EReal.coe_lt_coe_iff.mpr ?_)
  simp only [e1_apply, mul_div_cancel₀ _ hb]
  linarith

private lemma iSup_lin_fin1_eq_top {c0 b : ℝ} (hb : b ≠ 0) :
    (⨆ ζ : EuclideanSpace ℝ (Fin 1), ((c0 + b * ζ.ofLp 0 : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]; intro r
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
    (le_iSup_of_le (e1 ((r + 1 - c0) / b)) le_rfl)
  simp only [e1_apply, mul_div_cancel₀ _ hb]
  linarith

private lemma pmfFinExpect_lqTrajPMF_zero_last {n m : Type*} [Fintype n] [Fintype m]
    (mod : LQModel n m) (μ : LQFinitelySupportedLaw n m) (w : ℕ → EuclideanSpace ℝ n)
    (f : EuclideanSpace ℝ n × EuclideanSpace ℝ m → ℝ) :
    pmfFinExpect (lqTrajPMF mod μ w 0) (fun τ ↦ f (τ (Fin.last 0))) =
      pmfFinExpect (μ 0 fun _ ↦ 0) (fun u₀ ↦ f (0, u₀)) := by
  rw [lqTrajPMF_zero, pmfFinExpect_map]

private lemma pmfFinExpect_lqTrajPMF_succ_last {n m : Type*} [Fintype n] [Fintype m]
    (mod : LQModel n m) (μ : LQFinitelySupportedLaw n m) (w : ℕ → EuclideanSpace ℝ n)
    (k : ℕ) (f : EuclideanSpace ℝ n × EuclideanSpace ℝ m → ℝ) :
    pmfFinExpect (lqTrajPMF mod μ w (k + 1)) (fun τ ↦ f (τ (Fin.last (k + 1)))) =
      pmfFinExpect (lqTrajPMF mod μ w k) (fun τ ↦
        let xNext := eucMulVec mod.A (τ (Fin.last k)).1 +
          eucMulVec mod.B (τ (Fin.last k)).2 + w k
        let xHist := Fin.snoc (fun i ↦ (τ i).1) xNext
        pmfFinExpect (μ (k + 1) xHist) (fun uNext ↦ f (xNext, uNext))) := by
  rw [lqTrajPMF_succ, pmfFinExpect_bind]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  dsimp only
  rw [pmfFinExpect_map]
  simp only [Fin.snoc_last]

/-- **Joint non-vacuous `Fin 1 × Fin 1` witness for `lqBellman_fixedPoint_converse`**:
on `mod = {A := 1, B := 1, M := symmSingle (.inl 0) (.inl 0) + symmSingle (.inr 0) (.inr 0)}`
at gain `γ = 2` with stabilizing feedback `act t xs := -(xs (Fin.last t))`, verifies `lqGainBound`
at `γ = 2`, failure at `γ = 1` and under `act ≡ 0`, non-pointedness of `K := lqDetCostToGoCone act`,
full `hLin` for every `p ∈ K`, and all conclusions of `lqBellman_fixedPoint_converse`. -/
theorem witness_lqBellman_fixedPoint_converse :
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let mod : LQModel (Fin 1) (Fin 1) :=
      { A := 1
        B := 1
        M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) +
          Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0) }
    let Mset : Set (LQModel (Fin 1) (Fin 1)) := {mod}
    let act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun t xs ↦ -(xs (Fin.last t))
    let K := lqDetCostToGoCone act
    (∀ mod' ∈ Mset, ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound mod' (fun k xs ↦ pmfFinPure (act k xs)) w 2 T) ∧
    (¬ lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs))
      (fun t ↦ if t = 0 then e₁ else 0) 1 2) ∧
    (¬ ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound mod (fun _ _ ↦ pmfFinPure 0) w 2 T) ∧
    (∃ p₀ ∈ K, -p₀ ∈ K ∧ p₀ ≠ 0) ∧
    (∀ p ∈ K,
      (∀ Z x u, WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈ K.polar →
        lqBellmanSingleBackup p Z x u ≠ ⊤) ∧
      ((∀ Z x u, lqBellmanSingleBackup p Z x u = ⊥) ∨
        ∃ p' : LQBellmanPair (Fin 1) (Fin 1),
          (∀ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ), x 0 = 0 →
            lqBellmanSingleBackup p (lqPolicyStateZ act x t) (x t)
              (act t fun k ↦ x k) ≠ ⊥) ∧
          ∀ Z x u,
            lqBellmanSingleBackup p Z x u ≠ ⊥ →
            lqBellmanSingleBackup p Z x u ≠ ⊤ →
            lqBellmanSingleBackup p Z x u =
              (inner ℝ p'.fst Z +
                inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal))) ∧
    (∀ mod' ∈ Mset, lqModelBellmanPair mod' 2 ∈ K) ∧
    (∀ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ), x 0 = 0 →
      WithLp.toLp 2 (lqPolicyStateZ act x t,
        Matrix.SymmFrobenius.outerSelf (sumPairLp (x t) (act t (fun k ↦ x k)))) ∈ K.polar) ∧
    (∀ Z x u, lqBellmanRHS (K : Set (LQBellmanPair (Fin 1) (Fin 1))) Z x u ≤
      ⨆ p ∈ (K : Set (LQBellmanPair (Fin 1) (Fin 1))),
        (inner ℝ p.fst Z +
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) ∧
    (∀ Z x u,
      WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈ K.polar →
        lqBellmanRHS (K : Set (LQBellmanPair (Fin 1) (Fin 1))) Z x u = 0 ∧
          (⨆ p ∈ (K : Set (LQBellmanPair (Fin 1) (Fin 1))),
            (inner ℝ p.fst Z +
              inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) = 0) := by
  let mod : LQModel (Fin 1) (Fin 1) :=
    { A := 1
      B := 1
      M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) +
        Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0) }
  let Mset : Set (LQModel (Fin 1) (Fin 1)) := {mod}
  let act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun t xs ↦ -(xs (Fin.last t))
  let K := lqDetCostToGoCone act
  have hM_inner : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
    intro x u
    simp only [mod, inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr,
      EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  have hact_expect : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (k : ℕ)
      (f : (Fin (k + 1) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ),
      pmfFinExpect (lqTrajPMF mod (fun j xs ↦ pmfFinPure (act j xs)) w k) f =
        f (fun i ↦ (if (i : ℕ) = 0 then 0 else w ((i : ℕ) - 1),
          if (i : ℕ) = 0 then 0 else -w ((i : ℕ) - 1))) := by
    intro w k
    induction k with
    | zero =>
      intro f
      rw [lqTrajPMF_zero, pmfFinExpect_map, pmfFinExpect_pmfFinPure]
      congr 1; ext i : 1; fin_cases i; simp [act]
    | succ s ih =>
      intro f
      rw [lqTrajPMF_succ, pmfFinExpect_bind, ih]
      simp only [pmfFinExpect_map, pmfFinExpect_pmfFinPure]
      congr 1; ext i : 1
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hAB : ∀ v : EuclideanSpace ℝ (Fin 1), eucMulVec mod.A v = v ∧ eucMulVec mod.B v = v :=
          fun v ↦ ⟨by ext i; simp [mod], by ext i; simp [mod]⟩
        have hsum : eucMulVec mod.A (if s = 0 then 0 else w (s - 1)) +
            eucMulVec mod.B (if s = 0 then 0 else -w (s - 1)) + w s = w s := by
          rw [(hAB _).1, (hAB _).2]
          by_cases hs : s = 0 <;> simp [hs]
        simp only [Fin.snoc_last, Fin.val_last]
        rw [hsum]
        have hu : act (s + 1) (Fin.snoc (fun i ↦
            if (i : ℕ) = 0 then 0 else w ((i : ℕ) - 1)) (w s)) = -w s := by simp [act]
        rw [hu]; simp
      · simp [Fin.snoc_castSucc]
  have hcost_act : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqAccumCost mod (fun k xs ↦ pmfFinPure (act k xs)) w T =
        ∑ t ∈ Finset.range T, (if t = 0 then (0 : ℝ) else 2 * ‖w (t - 1)‖ ^ 2) := by
    intro w T
    rw [lqAccumCost_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hact_expect w t, hM_inner]
    cases t with
    | zero => simp
    | succ k => simp [norm_neg]; ring
  have hμ : ∀ mod' ∈ Mset, ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound mod' (fun k xs ↦ pmfFinPure (act k xs)) w 2 T := by
    rintro _ rfl w T
    rw [lqGainBound_iff, hcost_act]
    cases T with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
        add_zero]
      have hsum_eq : ∑ k ∈ Finset.range n, 2 * ‖w k‖ ^ 2 = 2 * ∑ k ∈ Finset.range n, ‖w k‖ ^ 2 := by
        rw [Finset.mul_sum]
      rw [hsum_eq, Finset.sum_range_succ]
      have hpos : 0 ≤ ∑ k ∈ Finset.range n, ‖w k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hwn : 0 ≤ ‖w n‖ ^ 2 := sq_nonneg _
      nlinarith
  have hFailGamma : ¬ lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs))
      (fun t ↦ if t = 0 then e1 1 else 0) 1 2 := by
    rw [lqGainBound_iff, hcost_act]
    norm_num [Finset.sum_range_succ, EuclideanSpace.real_norm_sq_eq]
  have hFailZero : ¬ ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound mod (fun _ _ ↦ pmfFinPure 0) w 2 T := by
    intro h0
    let w₀ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then e1 1 else 0
    have h6 := (lqGainBound_iff mod (fun _ _ ↦ pmfFinPure 0) w₀ 2 6).mp (h0 w₀ 6)
    have hroll0 : ∀ (t : ℕ)
        (f : (Fin (t + 1) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ),
        pmfFinExpect (lqTrajPMF mod (fun _ _ ↦ pmfFinPure 0) w₀ t) f =
          f (fun i ↦ (if (i : ℕ) = 0 then 0 else e1 1, 0)) := by
      intro t
      induction t with
      | zero =>
        intro f
        rw [lqTrajPMF_zero, pmfFinExpect_map, pmfFinExpect_pmfFinPure]
        congr 1; ext i : 1; fin_cases i; simp
      | succ s ih =>
        intro f
        rw [lqTrajPMF_succ, pmfFinExpect_bind, ih]
        simp only [pmfFinExpect_map, pmfFinExpect_pmfFinPure]
        congr 1; ext i : 1
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hsum : eucMulVec mod.A (if s = 0 then 0 else e1 1) +
              eucMulVec mod.B 0 + w₀ s = e1 1 := by
            have hA : eucMulVec mod.A (e1 1) = e1 1 := by ext i; simp [mod]
            cases s with
            | zero => simp [mod, w₀]
            | succ k => simp [mod, w₀, hA]
          simp only [Fin.snoc_last, Fin.val_last]
          rw [hsum]; simp
        · simp [Fin.snoc_castSucc]
    rw [lqAccumCost_def] at h6
    have hterm : ∀ t : ℕ,
        pmfFinExpect (lqTrajPMF mod (fun _ _ ↦ pmfFinPure 0) w₀ t)
          (fun τ ↦ inner ℝ mod.M
            (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2))) =
          if t = 0 then (0 : ℝ) else 1 := by
      intro t
      rw [hroll0 t, hM_inner]
      cases t with
      | zero => simp
      | succ k => simp [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hterm] at h6
    norm_num [Finset.sum_range_succ, w₀, EuclideanSpace.real_norm_sq_eq] at h6
  let p₀ : LQBellmanPair (Fin 1) (Fin 1) :=
    WithLp.toLp 2 (0, Matrix.SymmFrobenius.outerSelf (sumPairLp (e1 1) (e1 1)))
  have hp₀_eq : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ p₀.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        (x.ofLp 0 + u.ofLp 0) ^ 2 := by
    intro x u
    rw [inner_Q_outerSelf_fin1]
    change (Matrix.SymmFrobenius.outerSelf (sumPairLp (e1 1) (e1 1))).toMatrix (.inl 0) (.inl 0) *
          x.ofLp 0 ^ 2 +
        2 * (Matrix.SymmFrobenius.outerSelf (sumPairLp (e1 1) (e1 1))).toMatrix (.inl 0) (.inr 0) *
          (x.ofLp 0 * u.ofLp 0) +
        (Matrix.SymmFrobenius.outerSelf (sumPairLp (e1 1) (e1 1))).toMatrix (.inr 0) (.inr 0) *
          u.ofLp 0 ^ 2 = (x.ofLp 0 + u.ofLp 0) ^ 2
    simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl,
      sumPairLp_apply_inr, e1_apply]
    ring
  have hp₀_mem : p₀ ∈ K := by
    rw [mem_lqDetCostToGoCone_iff, isLQDetCostToGoDual_iff]
    intro x t _
    have hfst : p₀.fst = 0 := rfl
    rw [hfst, inner_zero_left, zero_add, hp₀_eq]; simp [act]
  have hneg_p₀_mem : -p₀ ∈ K := by
    rw [mem_lqDetCostToGoCone_iff, isLQDetCostToGoDual_iff]
    intro x t _
    have hfst : (-p₀).fst = 0 := by simp [p₀]
    have hsnd : (-p₀).snd = -p₀.snd := rfl
    rw [hfst, hsnd, inner_zero_left, zero_add, inner_neg_left, hp₀_eq]; simp [act]
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun p : LQBellmanPair (Fin 1) (Fin 1) ↦
      p.snd.toMatrix (.inl 0) (.inl 0)) h0
    change (Matrix.SymmFrobenius.outerSelf (sumPairLp (e1 1) (e1 1))).toMatrix (.inl 0) (.inl 0) =
      0 at hval
    simp [Matrix.SymmFrobenius.toMatrix_outerSelf_apply] at hval
  have hpol_eq : ∀ Z x u,
      WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈ K.polar →
        x.ofLp 0 + u.ofLp 0 = 0 := by
    intro Z x u hpol
    have hle1 := ProperCone.mem_polar_iff.mp hpol p₀ hp₀_mem
    have hle2 := ProperCone.mem_polar_iff.mp hpol (-p₀) hneg_p₀_mem
    have hfst1 : p₀.fst = 0 := rfl
    have hfst2 : (-p₀).fst = 0 := by simp [p₀]
    have hsnd2 : (-p₀).snd = -p₀.snd := rfl
    rw [inner_lqBellmanPair_obs, hfst1, inner_zero_left, zero_add, hp₀_eq] at hle1
    rw [inner_lqBellmanPair_obs, hfst2, hsnd2, inner_zero_left, zero_add, inner_neg_left,
      hp₀_eq] at hle2
    exact sq_eq_zero_iff.mp (le_antisymm hle1 (neg_nonpos.mp hle2))
  have hLin : ∀ p ∈ K,
      (∀ Z x u, WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈ K.polar →
        lqBellmanSingleBackup p Z x u ≠ ⊤) ∧
      ((∀ Z x u, lqBellmanSingleBackup p Z x u = ⊥) ∨
        ∃ p' : LQBellmanPair (Fin 1) (Fin 1),
          (∀ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ), x 0 = 0 →
            lqBellmanSingleBackup p (lqPolicyStateZ act x t) (x t)
              (act t fun k ↦ x k) ≠ ⊥) ∧
          ∀ Z x u,
            lqBellmanSingleBackup p Z x u ≠ ⊥ →
            lqBellmanSingleBackup p Z x u ≠ ⊤ →
            lqBellmanSingleBackup p Z x u =
              (inner ℝ p'.fst Z +
                inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) := by
    intro p hp
    let S := p.fst
    let Q := p.snd
    let s_xx := S.toMatrix (.inl (.inl 0)) (.inl (.inl 0))
    let s_xu := S.toMatrix (.inl (.inl 0)) (.inl (.inr 0))
    let s_uu := S.toMatrix (.inl (.inr 0)) (.inl (.inr 0))
    let s_xζ := S.toMatrix (.inl (.inl 0)) (.inr 0)
    let s_uζ := S.toMatrix (.inl (.inr 0)) (.inr 0)
    let s_ζζ := S.toMatrix (.inr 0) (.inr 0)
    let q_xx := Q.toMatrix (.inl 0) (.inl 0)
    let q_xu := Q.toMatrix (.inl 0) (.inr 0)
    let q_uu := Q.toMatrix (.inr 0) (.inr 0)
    let c_Q := q_xx - 2 * q_xu + q_uu
    have hs1 : s_ζζ + c_Q ≤ 0 := by
      let x1 : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 1 then e1 1 else 0
      have hp1 := (mem_lqDetCostToGoCone_iff.mp hp) x1 1 rfl
      have hZ1 : lqPolicyStateZ act x1 1 =
          Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 (e1 1)) := by
        simp [x1, act]
      have hx1_1 : x1 1 = e1 1 := rfl
      have ha1_1 : act 1 (fun k ↦ x1 k) = e1 (-1) := by ext i; fin_cases i; simp [act, x1]
      rw [hZ1, hx1_1, ha1_1, inner_S_outerSelf_fin1, inner_Q_outerSelf_fin1] at hp1
      simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, e1_apply, one_pow, mul_one, mul_neg] at hp1
      linarith [show c_Q = q_xx - 2 * q_xu + q_uu from rfl]
    have hx2_cross : s_ζζ + c_Q = 0 → s_xζ = s_uζ := by
      intro hceq
      have hlin_s : ∀ s : ℝ,
          (s_ζζ + s_xx - 2 * s_xu + s_uu) + 2 * (s_xζ - s_uζ) * s ≤ 0 := by
        intro s
        let x2 : ℕ → EuclideanSpace ℝ (Fin 1) :=
          fun k ↦ if k = 1 then e1 1 else if k = 2 then e1 s else 0
        have hp2 := (mem_lqDetCostToGoCone_iff.mp hp) x2 2 rfl
        have hZ1 : lqPolicyStateZ act x2 1 =
            Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 (e1 1)) := by
          simp [x2, act]
        have hx1 : x2 1 = e1 1 := rfl
        have ha1 : act 1 (fun k ↦ x2 k) = e1 (-1) := by ext i; fin_cases i; simp [act, x2]
        have hx2 : x2 2 = e1 s := rfl
        have ha2 : act 2 (fun k ↦ x2 k) = e1 (-s) := by ext i; fin_cases i; simp [act, x2]
        have hZ2 : lqPolicyStateZ act x2 2 =
            Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 (e1 1)) +
              Matrix.SymmFrobenius.outerSelf (sumTripleLp (e1 1) (e1 (-1)) (e1 s)) := by
          rw [lqPolicyStateZ_succ, hZ1, hx1, ha1, hx2]
        rw [hZ2, inner_add_right, hx2, ha2, inner_S_outerSelf_fin1, inner_S_outerSelf_fin1,
          inner_Q_outerSelf_fin1] at hp2
        simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, zero_add, add_zero, e1_apply, one_pow, mul_one] at hp2
        dsimp only [s_xx, s_xu, s_uu, s_xζ, s_uζ, s_ζζ, q_xx, q_xu, q_uu, c_Q, S, Q] at hceq ⊢
        nlinarith [hceq, sq_nonneg s]
      by_contra hne
      have h2ne : 2 * (s_xζ - s_uζ) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
      have hbad := hlin_s ((1 - (s_ζζ + s_xx - 2 * s_xu + s_uu)) / (2 * (s_xζ - s_uζ)))
      rw [mul_div_cancel₀ _ h2ne] at hbad; linarith
    have hbackup_reduce : ∀ Z (x u : EuclideanSpace ℝ (Fin 1)),
        lqBellmanSingleBackup p Z x u = ⨆ ζ : EuclideanSpace ℝ (Fin 1),
          ⨅ v : EuclideanSpace ℝ (Fin 1),
            ((inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
              inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) : ℝ) : EReal) := by
      intro Z x u
      rw [lqBellmanSingleBackup_apply]
      refine iSup_congr fun ζ ↦ ?_
      have hrew := iInf_pmfFinExpect_const_add
        (inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)))
        (fun v ↦ inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))
      simpa only [S, Q] using hrew
    by_cases hquu_neg : q_uu < 0
    · have hbot_all : ∀ Z x u, lqBellmanSingleBackup p Z x u = ⊥ := by
        intro Z x u
        rw [hbackup_reduce, iSup_eq_bot]; intro ζ
        have hrew : (⨅ v : EuclideanSpace ℝ (Fin 1), ((inner ℝ S Z +
            inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) : ℝ) : EReal)) =
            ⨅ v : EuclideanSpace ℝ (Fin 1), (((inner ℝ S Z +
              inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
              q_xx * ζ.ofLp 0 ^ 2) + (2 * q_xu * ζ.ofLp 0) * v.ofLp 0 +
              q_uu * v.ofLp 0 ^ 2 : ℝ) : EReal) := by
          refine iInf_congr fun v ↦ congrArg Real.toEReal ?_
          rw [inner_Q_outerSelf_fin1]; dsimp only [q_xx, q_xu, q_uu]; ring
        rw [hrew, iInf_quad_fin1_eq_bot_of_neg hquu_neg]
      exact ⟨fun Z x u _ ↦ by rw [hbot_all]; exact bot_ne_top, Or.inl hbot_all⟩
    · have hquu_nonneg : 0 ≤ q_uu := not_lt.mp hquu_neg
      by_cases hdeg : q_uu = 0 ∧ q_xu ≠ 0
      · let p' : LQBellmanPair (Fin 1) (Fin 1) := WithLp.toLp 2 (S, topLeftBlockFin1 S)
        have hq_uu0 : Q.toMatrix (.inr 0) (.inr 0) = 0 := hdeg.1
        have heval_deg : ∀ Z x u, lqBellmanSingleBackup p Z x u =
            (inner ℝ p'.fst Z +
              inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal) := by
          intro Z x u
          rw [hbackup_reduce]
          refine le_antisymm (iSup_le fun ζ ↦ ?_) (le_iSup_of_le 0 (le_iInf fun v ↦ ?_))
          · by_cases hζ : ζ.ofLp 0 = 0
            · have hζ0 : ζ = 0 := by ext i; fin_cases i; exact hζ
              rw [hζ0]
              refine iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr ?_)
              have hp'f : p'.fst = S := rfl
              have hp's : p'.snd = topLeftBlockFin1 S := rfl
              rw [hp'f, hp's, inner_topLeftBlockFin1]
              simp only [inner_Q_outerSelf_fin1, WithLp.ofLp_zero, Pi.zero_apply, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, le_rfl]
            · have h2ne : 2 * q_xu * ζ.ofLp 0 ≠ 0 :=
                mul_ne_zero (mul_ne_zero two_ne_zero hdeg.2) hζ
              have hbot : (⨅ v : EuclideanSpace ℝ (Fin 1), ((inner ℝ S Z +
                  inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
                  inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) : ℝ) : EReal)) =
                  ⊥ := by
                have hrew : (⨅ v : EuclideanSpace ℝ (Fin 1), ((inner ℝ S Z +
                    inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
                    inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) : ℝ) : EReal)) =
                    ⨅ v : EuclideanSpace ℝ (Fin 1), (((inner ℝ S Z +
                      inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
                      q_xx * ζ.ofLp 0 ^ 2) + (2 * q_xu * ζ.ofLp 0) * v.ofLp 0 : ℝ) : EReal) := by
                  refine iInf_congr fun v ↦ congrArg Real.toEReal ?_
                  rw [inner_Q_outerSelf_fin1, hq_uu0]; dsimp only [q_xx, q_xu]; ring
                rw [hrew, iInf_lin_fin1_eq_bot h2ne]
              rw [hbot]; exact bot_le
          · have hp'f : p'.fst = S := rfl
            have hp's : p'.snd = topLeftBlockFin1 S := rfl
            rw [← EReal.coe_add]
            refine EReal.coe_le_coe_iff.mpr ?_
            rw [hp'f, hp's, inner_topLeftBlockFin1, inner_Q_outerSelf_fin1]
            simp [hq_uu0]
        refine ⟨fun Z x u _ ↦ by rw [heval_deg]; exact EReal.coe_ne_top _, Or.inr ⟨p',
          fun x t _ ↦ by rw [heval_deg]; exact EReal.coe_ne_bot _,
          fun Z x u _ _ ↦ heval_deg Z x u⟩⟩
      · have h_inner : q_uu = 0 → q_xu = 0 := fun h0 ↦ by_contra fun hne ↦ hdeg ⟨h0, hne⟩
        let d : ℝ := if q_uu = 0 then s_ζζ + q_xx else s_ζζ + q_xx - q_xu ^ 2 / q_uu
        have hd_le : d ≤ 0 := by
          dsimp [d]
          split_ifs with h0
          · have hq0 : q_xu = 0 := h_inner h0
            linarith [hs1, show c_Q = q_xx - 2 * q_xu + q_uu from rfl]
          · have hpos : 0 < q_uu := lt_of_le_of_ne hquu_nonneg (Ne.symm h0)
            have hsq : 0 ≤ (q_xu - q_uu) ^ 2 / q_uu := div_nonneg (sq_nonneg _) hpos.le
            have hid : q_xx - q_xu ^ 2 / q_uu = c_Q - (q_xu - q_uu) ^ 2 / q_uu := by
              dsimp [c_Q]; field_simp [hpos.ne']; ring
            linarith [hs1]
        have hstep_red : ∀ Z (x u : EuclideanSpace ℝ (Fin 1)),
            lqBellmanSingleBackup p Z x u = ⨆ ζ : EuclideanSpace ℝ (Fin 1),
              ((inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u 0)) +
                2 * (s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) * ζ.ofLp 0 + d * ζ.ofLp 0 ^ 2 : ℝ) :
                EReal) := by
          intro Z x u
          rw [hbackup_reduce]
          refine iSup_congr fun ζ ↦ ?_
          have hS_split :
              inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
                inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u 0)) +
                  2 * (s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) * ζ.ofLp 0 +
                  s_ζζ * ζ.ofLp 0 ^ 2 := by
            rw [inner_S_outerSelf_fin1, inner_S_outerSelf_fin1]
            simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, add_zero]
            dsimp only [s_xζ, s_uζ, s_ζζ]
          dsimp [d]
          split_ifs with h0
          · have hq0 : q_xu = 0 := h_inner h0
            have hquu0 : Q.toMatrix (.inr 0) (.inr 0) = 0 := h0
            have hqxu0 : Q.toMatrix (.inl 0) (.inr 0) = 0 := hq0
            refine le_antisymm (iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr ?_))
              (le_iInf fun v ↦ EReal.coe_le_coe_iff.mpr ?_)
            · rw [hS_split, inner_Q_outerSelf_fin1, hquu0, hqxu0]
              simp only [mul_zero, zero_mul, add_zero]
              dsimp only [s_xζ, s_uζ, s_ζζ, q_xx, Q]; ring_nf; rfl
            · rw [hS_split, inner_Q_outerSelf_fin1, hquu0, hqxu0]
              simp only [mul_zero, zero_mul, add_zero]
              dsimp only [s_xζ, s_uζ, s_ζζ, q_xx, Q]; ring_nf; rfl
          · have hpos : 0 < q_uu := lt_of_le_of_ne hquu_nonneg (Ne.symm h0)
            refine le_antisymm ?_ (le_iInf fun v ↦ EReal.coe_le_coe_iff.mpr ?_)
            · let v₀ : EuclideanSpace ℝ (Fin 1) := e1 (-q_xu * ζ.ofLp 0 / q_uu)
              refine iInf_le_of_le v₀ (EReal.coe_le_coe_iff.mpr ?_)
              rw [hS_split, inner_Q_outerSelf_fin1]
              simp only [v₀, e1_apply]
              dsimp only [q_xx, q_xu, q_uu, Q]
              exact le_of_eq (by field_simp [hpos.ne']; ring)
            · rw [hS_split, inner_Q_outerSelf_fin1]
              have hcomp :
                  (q_uu * v.ofLp 0 + q_xu * ζ.ofLp 0) ^ 2 / q_uu =
                    q_uu * v.ofLp 0 ^ 2 + 2 * q_xu * (ζ.ofLp 0 * v.ofLp 0) +
                      q_xu ^ 2 / q_uu * ζ.ofLp 0 ^ 2 := by
                field_simp [hpos.ne']; ring
              have hsq : 0 ≤ (q_uu * v.ofLp 0 + q_xu * ζ.ofLp 0) ^ 2 / q_uu :=
                div_nonneg (sq_nonneg _) hpos.le
              linarith [show q_xx = Q.toMatrix (.inl 0) (.inl 0) from rfl,
                show q_xu = Q.toMatrix (.inl 0) (.inr 0) from rfl,
                show q_uu = Q.toMatrix (.inr 0) (.inr 0) from rfl]
        by_cases hd_neg : d < 0
        · let Q_quad : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1) :=
            (-1 / d) • Matrix.SymmFrobenius.outerSelf (sumPairLp (e1 s_xζ) (e1 s_uζ))
          let p' : LQBellmanPair (Fin 1) (Fin 1) :=
            WithLp.toLp 2 (S, topLeftBlockFin1 S + Q_quad)
          have heval_neg : ∀ Z x u, lqBellmanSingleBackup p Z x u =
              (inner ℝ p'.fst Z +
                inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal) := by
            intro Z x u
            rw [hstep_red Z x u]
            have hQ_quad :
                inner ℝ Q_quad (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
                  -(s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) ^ 2 / d := by
              rw [inner_smul_left, RCLike.conj_to_real, inner_Q_outerSelf_fin1]
              simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl,
                sumPairLp_apply_inr, e1_apply]
              field_simp [hd_neg.ne]; ring
            have hp'_eq :
                inner ℝ p'.fst Z +
                  inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
                  inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u 0)) -
                    (s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) ^ 2 / d := by
              have hp'f : p'.fst = S := rfl
              have hp's : p'.snd = topLeftBlockFin1 S + Q_quad := rfl
              rw [hp'f, hp's, inner_add_left, inner_topLeftBlockFin1, hQ_quad]; ring
            rw [← EReal.coe_add, hp'_eq]
            refine le_antisymm (iSup_le fun ζ ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
            · have hpos : 0 < -d := neg_pos.mpr hd_neg
              have hcomp :
                  ((s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) + d * ζ.ofLp 0) ^ 2 / (-d) =
                    -((s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) ^ 2 / d) -
                      2 * (s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) * ζ.ofLp 0 - d * ζ.ofLp 0 ^ 2 := by
                field_simp [hpos.ne', hd_neg.ne]; ring
              have hsq : 0 ≤ ((s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) + d * ζ.ofLp 0) ^ 2 / (-d) :=
                div_nonneg (sq_nonneg _) hpos.le
              linarith
            · let ζ₀ : EuclideanSpace ℝ (Fin 1) :=
                e1 (-(s_xζ * x.ofLp 0 + s_uζ * u.ofLp 0) / d)
              refine le_iSup_of_le ζ₀ (EReal.coe_le_coe_iff.mpr ?_)
              simp only [ζ₀, e1_apply]
              field_simp [hd_neg.ne]; ring_nf; rfl
          refine ⟨fun Z x u _ ↦ by rw [heval_neg]; exact EReal.coe_ne_top _, Or.inr ⟨p',
            fun x t _ ↦ by rw [heval_neg]; exact EReal.coe_ne_bot _,
            fun Z x u _ _ ↦ heval_neg Z x u⟩⟩
        · have hd_zero : d = 0 := le_antisymm hd_le (not_lt.mp hd_neg)
          have hsc_zero : s_ζζ + c_Q = 0 := by
            dsimp [d] at hd_zero
            split_ifs at hd_zero with h0
            · have hq0 : q_xu = 0 := h_inner h0
              linarith [show c_Q = q_xx - 2 * q_xu + q_uu from rfl]
            · have hpos : 0 < q_uu := lt_of_le_of_ne hquu_nonneg (Ne.symm h0)
              have hsq : 0 ≤ (q_xu - q_uu) ^ 2 / q_uu := div_nonneg (sq_nonneg _) hpos.le
              have hid : q_xx - q_xu ^ 2 / q_uu = c_Q - (q_xu - q_uu) ^ 2 / q_uu := by
                dsimp [c_Q]; field_simp [hpos.ne']; ring
              linarith [hs1]
          have hsu_eq : s_xζ = s_uζ := hx2_cross hsc_zero
          let p' : LQBellmanPair (Fin 1) (Fin 1) := WithLp.toLp 2 (S, topLeftBlockFin1 S)
          have heval_zero_of : ∀ Z (x u : EuclideanSpace ℝ (Fin 1)),
              s_xζ * (x.ofLp 0 + u.ofLp 0) = 0 →
              lqBellmanSingleBackup p Z x u =
                (inner ℝ p'.fst Z +
                  inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal) := by
            intro Z x u h0
            rw [hstep_red Z x u, hd_zero, ← hsu_eq]
            have hlin0 : s_xζ * x.ofLp 0 + s_xζ * u.ofLp 0 = 0 := by linarith
            simp only [hlin0, mul_zero, zero_mul, add_zero]
            have hp'f : p'.fst = S := rfl
            have hp's : p'.snd = topLeftBlockFin1 S := rfl
            rw [← EReal.coe_add, hp'f, hp's, inner_topLeftBlockFin1]
            exact iSup_const
          refine ⟨fun Z x u hpol ↦ ?_, Or.inr ⟨p', fun x t _ ↦ ?_, fun Z x u _ hntop ↦ ?_⟩⟩
          · have hsum0 := hpol_eq Z x u hpol
            rw [heval_zero_of Z x u (by rw [hsum0, mul_zero])]
            exact EReal.coe_ne_top _
          · have hsum0 : (x t).ofLp 0 + (act t fun k ↦ x k).ofLp 0 = 0 := by simp [act]
            rw [heval_zero_of _ _ _ (by rw [hsum0, mul_zero])]
            exact EReal.coe_ne_bot _
          · by_cases hb0 : s_xζ * (x.ofLp 0 + u.ofLp 0) = 0
            · exact heval_zero_of Z x u hb0
            · exfalso; apply hntop
              have h2ne : 2 * (s_xζ * (x.ofLp 0 + u.ofLp 0)) ≠ 0 :=
                mul_ne_zero two_ne_zero hb0
              have hrew : lqBellmanSingleBackup p Z x u = ⨆ ζ : EuclideanSpace ℝ (Fin 1),
                  (((inner ℝ S Z +
                    inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u 0))) +
                    (2 * (s_xζ * (x.ofLp 0 + u.ofLp 0))) * ζ.ofLp 0 : ℝ) : EReal) := by
                rw [hstep_red Z x u, hd_zero, ← hsu_eq]
                refine iSup_congr fun ζ ↦ congrArg Real.toEReal (by ring)
              rw [hrew, iSup_lin_fin1_eq_top h2ne]
  obtain ⟨hMod, hPolar, hRHS, hPolEq⟩ := lqBellman_fixedPoint_converse hμ hLin
  exact ⟨hμ, hFailGamma, hFailZero, ⟨p₀, hp₀_mem, hneg_p₀_mem, hp₀_ne⟩, hLin,
    hMod, hPolar, hRHS, hPolEq⟩

private lemma fin1_norm_sq_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

private lemma stateMoment_fin1_nonneg (mod : LQModel (Fin 1) (Fin 1))
    (μ : LQFinitelySupportedLaw (Fin 1) (Fin 1)) (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    0 ≤ (lqStateMoment mod μ w t).toMatrix 0 0 := by
  rw [lqStateMoment_def, pmfFinExpect_def]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)

/-- **Joint non-vacuous `Fin 1 × Fin 1` witness for `lqCostToGoCone_converse`**:
uses `mod = {A := 0, B := 1, M := symmSingle (.inl 0) (.inl 0)}` (`γ = 2`) and the genuinely
randomized non-Dirac causal law `μ 0 _ = pmfFinPure 0`,
`μ (t + 1) xs = diracTwoPointPMF 0 ((1 / 2) • xs (Fin.last (t + 1)))`, verifying `lqGainBound`
at `γ = 2`, violation at `γ = 1`, non-pointedness of `K := lqCostToGoCone mod μ`, and all
conclusions of `lqCostToGoCone_converse`. -/
theorem witness_lqCostToGoCone_converse :
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let mod : LQModel (Fin 1) (Fin 1) :=
      { A := 0
        B := 1
        M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
    let μ : LQFinitelySupportedLaw (Fin 1) (Fin 1) := fun t xs ↦ match t with
      | 0 => pmfFinPure 0
      | k + 1 => diracTwoPointPMF 0 ((1 / 2 : ℝ) • xs (Fin.last (k + 1)))
    let K := lqCostToGoCone mod μ
    (¬ ∃ u : EuclideanSpace ℝ (Fin 1), (μ 1 fun _ ↦ e₁).1 = (pmfFinPure u).1) ∧
    (∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ), lqGainBound mod μ w 2 T) ∧
    (¬ lqGainBound mod μ (fun t ↦ if t = 0 then e₁ else 0) 1 3) ∧
    (∃ p₀ ∈ K, -p₀ ∈ K ∧ p₀ ≠ 0) ∧
    lqModelBellmanPair mod 2 ∈ K ∧
    (∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      WithLp.toLp 2 (lqHistoryZ mod μ w t, lqJointMoment mod μ w t) ∈ K.polar) ∧
    (∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      (⨆ p ∈ (K : Set (LQBellmanPair (Fin 1) (Fin 1))),
        lqRandTrajBackup mod p (lqTrajPMF mod μ w t)) = 0 ∧
      (⨆ p ∈ (K : Set (LQBellmanPair (Fin 1) (Fin 1))),
        ((inner ℝ p.fst (lqHistoryZ mod μ w t) +
          inner ℝ p.snd (lqJointMoment mod μ w t) : ℝ) : EReal)) = 0) := by
  let mod : LQModel (Fin 1) (Fin 1) :=
    { A := 0
      B := 1
      M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
  let μ : LQFinitelySupportedLaw (Fin 1) (Fin 1) := fun t xs ↦ match t with
    | 0 => pmfFinPure 0
    | k + 1 => diracTwoPointPMF 0 ((1 / 2 : ℝ) • xs (Fin.last (k + 1)))
  let K := lqCostToGoCone mod μ
  have hnon_det :
      ¬ ∃ u : EuclideanSpace ℝ (Fin 1), (μ 1 fun _ ↦ e1 1).1 = (pmfFinPure u).1 := by
    rintro ⟨u, hu⟩
    have hdirac : ∀ y : EuclideanSpace ℝ (Fin 1),
        (diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) ((1 / 2 : ℝ) • e1 1)).1 y =
          (pmfFinPure u).1 y := fun y ↦ congrFun (congrArg DFunLike.coe hu) y
    have eval_half : ∀ y : EuclideanSpace ℝ (Fin 1),
        (diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) ((1 / 2 : ℝ) • e1 1)).1 y =
          ∑' b : Bool, if y = cond b ((1 / 2 : ℝ) • e1 1) (-((1 / 2 : ℝ) • e1 1))
            then (2⁻¹ : ℝ≥0∞) else 0 := fun y ↦ by
      rw [diracTwoPointPMF_def, PMF.map_apply]
      refine tsum_congr fun b ↦ ?_
      cases b <;> simp [PMF.ofFintype_apply]
    have hpos_p :
        (diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) ((1 / 2 : ℝ) • e1 1)).1 (e1 (1 / 2)) =
          (2⁻¹ : ℝ≥0∞) := by
      rw [eval_half, tsum_fintype, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      have h1 : e1 (1 / 2) = (1 / 2 : ℝ) • e1 1 := by ext i; fin_cases i; norm_num
      have h2 : e1 (1 / 2) ≠ -((1 / 2 : ℝ) • e1 1) := by
        intro heq; have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
        norm_num at hv
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    have hpos_m :
        (diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) ((1 / 2 : ℝ) • e1 1)).1
          (e1 (-(1 / 2))) = (2⁻¹ : ℝ≥0∞) := by
      rw [eval_half, tsum_fintype, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      have h1 : e1 (-(1 / 2)) ≠ (1 / 2 : ℝ) • e1 1 := by
        intro heq; have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
        norm_num at hv
      have h2 : e1 (-(1 / 2)) = -((1 / 2 : ℝ) • e1 1) := by ext i; fin_cases i; norm_num
      rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    have hp := hdirac (e1 (1 / 2))
    have hm := hdirac (e1 (-(1 / 2)))
    rw [hpos_p, pmfFinPure_def, PMF.pure_apply] at hp
    rw [hpos_m, pmfFinPure_def, PMF.pure_apply] at hm
    have hu1 : e1 (1 / 2) = u := by
      by_contra hne; rw [ite_eq_right hne] at hp; norm_num at hp
    have hu2 : e1 (-(1 / 2)) = u := by
      by_contra hne; rw [ite_eq_right hne] at hm; norm_num at hm
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hu1.trans hu2.symm)
    norm_num at heq
  have hM_cost : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      inner ℝ mod.M (lqJointMoment mod μ w t) = (lqStateMoment mod μ w t).toMatrix 0 0 := by
    intro w t
    simp only [mod, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      toMatrix_lqJointMoment_inl_inl]
  have hs_exp : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      (lqStateMoment mod μ w t).toMatrix 0 0 =
        pmfFinExpect (lqTrajPMF mod μ w t) (fun τ ↦ (τ (Fin.last t)).1.ofLp 0 ^ 2) := by
    intro w t
    rw [lqStateMoment_def, pmfFinExpect_def, pmfFinExpect_def]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sq]
  have hs_rec : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      (lqStateMoment mod μ w (t + 1)).toMatrix 0 0 =
        (1 / 4 : ℝ) * (lqStateMoment mod μ w t).toMatrix 0 0 + ‖w t‖ ^ 2 := by
    intro w t
    cases t with
    | zero =>
      have hs0 : (lqStateMoment mod μ w 0).toMatrix 0 0 = 0 := by simp
      rw [hs0, mul_zero, zero_add, hs_exp,
        pmfFinExpect_lqTrajPMF_succ_last (f := fun p ↦ p.1.ofLp 0 ^ 2),
        lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure]; dsimp only; rw [pmfFinExpect_const]
      simp [mod, fin1_norm_sq_eq]
    | succ k =>
      rw [hs_exp, hs_exp, fin1_norm_sq_eq]
      have hstep : ∀ (g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ),
          pmfFinExpect (lqTrajPMF mod μ w (k + 1)) (fun τ ↦ g (τ (Fin.last (k + 1)))) =
            pmfFinExpect (lqTrajPMF mod μ w k) (fun τ ↦
              let xNext := eucMulVec mod.A (τ (Fin.last k)).1 +
                eucMulVec mod.B (τ (Fin.last k)).2 + w k
              (1 / 2 : ℝ) *
                (g (xNext, (1 / 2 : ℝ) • xNext) + g (xNext, -((1 / 2 : ℝ) • xNext)))) := by
        intro g
        rw [pmfFinExpect_lqTrajPMF_succ_last]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        congr 1
        have hmu : μ (k + 1) (Fin.snoc (fun i ↦ (τ i).1)
            (eucMulVec mod.A (τ (Fin.last k)).1 + eucMulVec mod.B (τ (Fin.last k)).2 + w k)) =
            diracTwoPointPMF 0 ((1 / 2 : ℝ) • (eucMulVec mod.A (τ (Fin.last k)).1 +
              eucMulVec mod.B (τ (Fin.last k)).2 + w k)) := by
          simp [μ, Fin.snoc_last]
        dsimp only
        rw [hmu, pmfFinExpect_diracTwoPointPMF]
        simp [smul_eq_mul]
      rw [pmfFinExpect_lqTrajPMF_succ_last (f := fun p ↦ p.1.ofLp 0 ^ 2)]
      have hnext_eq : ∀ τ : Fin (k + 2) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          pmfFinExpect (μ (k + 2) (Fin.snoc (fun i ↦ (τ i).1)
              (eucMulVec mod.A (τ (Fin.last (k + 1))).1 +
                eucMulVec mod.B (τ (Fin.last (k + 1))).2 + w (k + 1))))
              (fun _ ↦ (eucMulVec mod.A (τ (Fin.last (k + 1))).1 +
                eucMulVec mod.B (τ (Fin.last (k + 1))).2 + w (k + 1)).ofLp 0 ^ 2) =
            ((τ (Fin.last (k + 1))).2.ofLp 0 + (w (k + 1)).ofLp 0) ^ 2 := by
        intro τ; rw [pmfFinExpect_const]; simp [mod]
      simp_rw [hnext_eq]
      rw [hstep (fun p ↦ (p.2.ofLp 0 + (w (k + 1)).ofLp 0) ^ 2),
        hstep (fun p ↦ p.1.ofLp 0 ^ 2)]
      have hsimp : (fun τ : Fin (k + 1) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * ((((1 / 2 : ℝ) • (eucMulVec mod.A (τ (Fin.last k)).1 +
              eucMulVec mod.B (τ (Fin.last k)).2 + w k)).ofLp 0 + (w (k + 1)).ofLp 0) ^ 2 +
            ((-((1 / 2 : ℝ) • (eucMulVec mod.A (τ (Fin.last k)).1 +
              eucMulVec mod.B (τ (Fin.last k)).2 + w k))).ofLp 0 + (w (k + 1)).ofLp 0) ^ 2)) =
          fun τ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) *
              ((eucMulVec mod.A (τ (Fin.last k)).1 + eucMulVec mod.B (τ (Fin.last k)).2 +
                  w k).ofLp 0 ^ 2 +
                (eucMulVec mod.A (τ (Fin.last k)).1 + eucMulVec mod.B (τ (Fin.last k)).2 +
                  w k).ofLp 0 ^ 2)) +
            (w (k + 1)).ofLp 0 ^ 2 := by
        ext τ
        simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsimp, pmfFinExpect_add_const, pmfFinExpect_mul_left]
  have htele : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      (3 / 4 : ℝ) * lqAccumCost mod μ w T + (lqStateMoment mod μ w T).toMatrix 0 0 =
        ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 := by
    intro w T
    induction T with
    | zero => simp
    | succ s ih => rw [lqAccumCost_succ, hM_cost, hs_rec, Finset.sum_range_succ]; linarith
  have hμ : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ), lqGainBound mod μ w 2 T := by
    intro w T
    rw [lqGainBound_iff]
    have ht := htele w T
    have hnonneg := stateMoment_fin1_nonneg mod μ w T
    have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hFailGamma : ¬ lqGainBound mod μ (fun t ↦ if t = 0 then e1 1 else 0) 1 3 := by
    let w₀ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then e1 1 else 0
    rw [lqGainBound_iff]
    have hs0 : (lqStateMoment mod μ w₀ 0).toMatrix 0 0 = 0 := by simp
    have hs1 : (lqStateMoment mod μ w₀ 1).toMatrix 0 0 = 1 := by
      rw [hs_rec, hs0]; norm_num [w₀, EuclideanSpace.real_norm_sq_eq]
    have hs2 : (lqStateMoment mod μ w₀ 2).toMatrix 0 0 = 1 / 4 := by
      rw [hs_rec, hs1]; norm_num [w₀]
    have hs3 : (lqStateMoment mod μ w₀ 3).toMatrix 0 0 = 1 / 16 := by
      rw [hs_rec, hs2]; norm_num [w₀]
    have hw₀ : ∑ t ∈ Finset.range 3, ‖w₀ t‖ ^ 2 = 1 := by
      simp [w₀, Finset.sum_range_succ, EuclideanSpace.real_norm_sq_eq]
    have hcost3 : lqAccumCost mod μ w₀ 3 = 5 / 4 := by
      have ht3 := htele w₀ 3; rw [hs3, hw₀] at ht3; linarith
    rw [hcost3, hw₀]; norm_num
  let p₀ : LQBellmanPair (Fin 1) (Fin 1) :=
    WithLp.toLp 2 (0, Matrix.SymmFrobenius.symmSingle (.inl 0) (.inr 0))
  have hp₀_eq : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      inner ℝ p₀.snd (lqJointMoment mod μ w t) = 0 := by
    intro w t
    have hsnd : p₀.snd = Matrix.SymmFrobenius.symmSingle (.inl 0) (.inr 0) := rfl
    rw [hsnd, lqJointMoment_def, inner_pmfFinExpect_right]
    simp_rw [Matrix.SymmFrobenius.inner_symmSingle_left_of_ne
        (by decide : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ Sum.inr (0 : Fin 1)),
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr]
    cases t with
    | zero =>
      rw [lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure]; simp
    | succ k =>
      rw [pmfFinExpect_lqTrajPMF_succ_last (f := fun p ↦ 2 * (p.1.ofLp 0 * p.2.ofLp 0)),
        pmfFinExpect_def]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [smul_eq_mul, mul_eq_zero]; right
      have hmu : μ (k + 1) (Fin.snoc (fun i ↦ (τ i).1)
          (eucMulVec mod.A (τ (Fin.last k)).1 + eucMulVec mod.B (τ (Fin.last k)).2 + w k)) =
          diracTwoPointPMF 0 ((1 / 2 : ℝ) • (eucMulVec mod.A (τ (Fin.last k)).1 +
            eucMulVec mod.B (τ (Fin.last k)).2 + w k)) := by
        simp [μ, Fin.snoc_last]
      dsimp only
      rw [hmu, pmfFinExpect_diracTwoPointPMF]
      simp only [zero_add, zero_sub, WithLp.ofLp_neg, Pi.neg_apply, smul_eq_mul]
      ring
  have hp₀_mem : p₀ ∈ K := by
    rw [mem_lqCostToGoCone_iff, isLQCostToGoDual_iff]
    intro w t
    have hfst : p₀.fst = 0 := rfl
    rw [hfst, inner_zero_left, zero_add]
    exact (hp₀_eq w t).le
  have hneg_p₀_mem : -p₀ ∈ K := by
    rw [mem_lqCostToGoCone_iff, isLQCostToGoDual_iff]
    intro w t
    have hfst : (-p₀).fst = 0 := by simp [p₀]
    have hsnd : (-p₀).snd = -p₀.snd := by simp
    rw [hfst, hsnd, inner_zero_left, zero_add, inner_neg_left]
    exact (neg_eq_zero.mpr (hp₀_eq w t)).le
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun p : LQBellmanPair (Fin 1) (Fin 1) ↦
      p.snd.toMatrix (.inl 0) (.inr 0)) h0
    change (Matrix.SymmFrobenius.symmSingle (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))).toMatrix
      (.inl 0) (.inr 0) = 0 at hval
    simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left] at hval
  obtain ⟨hMod, hPolar, hBackup⟩ := lqCostToGoCone_converse hμ
  exact ⟨hnon_det, hμ, hFailGamma, ⟨p₀, hp₀_mem, hneg_p₀_mem, hp₀_ne⟩, hMod, hPolar, hBackup⟩

/-- **Multi-model open-loop randomized converse counterexample (`25cdcArxiv.tex`, Sec. 2/5,
`lines 138–148`, `277–309`)**: under open-loop deterministic disturbances `w : ℕ → ℝ^n`, a single
randomized causal law `μ` can satisfy `lqGainBound modᵢ μ w 2 T` for two distinct models
`mod₁ ≠ mod₂` at `γ = 2` while `⟪lqCostMatrix mod₁ 2, lqHistoryZ mod₂ μ w₀ 3⟫ = 2 > 0`, so no
dual cone `K` can simultaneously contain `lqModelBellmanPair mod₁ 2` and put
`(lqHistoryZ mod₂ μ w₀ 3, lqJointMoment mod₂ μ w₀ 3)` in `K.polar`. -/
theorem counterexample_lq_multiModel_randomized_openLoop :
    let mod₁ : LQModel (Fin 1) (Fin 1) :=
      { A := 0
        B := 1
        M := (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
    let mod₂ : LQModel (Fin 1) (Fin 1) :=
      { A := 0
        B := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        M := (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
    let μ : LQFinitelySupportedLaw (Fin 1) (Fin 1) := fun t xs ↦ match t with
      | 1 => diracTwoPointPMF 0 (xs (Fin.last 1))
      | _ => pmfFinPure 0
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let w₀ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then e₁ else 0
    mod₁ ≠ mod₂ ∧
    (∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ), lqGainBound mod₁ μ w 2 T) ∧
    (∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ), lqGainBound mod₂ μ w 2 T) ∧
    inner ℝ (lqCostMatrix mod₁ 2) (lqHistoryZ mod₂ μ w₀ 3) = 2 ∧
    ¬ ∃ K : ProperCone ℝ (LQBellmanPair (Fin 1) (Fin 1)),
      lqModelBellmanPair mod₁ 2 ∈ K ∧
        WithLp.toLp 2 (lqHistoryZ mod₂ μ w₀ 3, lqJointMoment mod₂ μ w₀ 3) ∈ K.polar := by
  let mod₁ : LQModel (Fin 1) (Fin 1) :=
    { A := 0
      B := 1
      M := (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
  let mod₂ : LQModel (Fin 1) (Fin 1) :=
    { A := 0
      B := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      M := (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
  let μ : LQFinitelySupportedLaw (Fin 1) (Fin 1) := fun t xs ↦ match t with
    | 1 => diracTwoPointPMF 0 (xs (Fin.last 1))
    | _ => pmfFinPure 0
  let w₀ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then e1 1 else 0
  have hmod_ne : mod₁ ≠ mod₂ := fun h ↦ by
    have hB := congrArg (fun mod : LQModel (Fin 1) (Fin 1) ↦ mod.B 0 0) h
    norm_num [mod₁, mod₂] at hB
  let mkMod : ℝ → ℝ → LQModel (Fin 1) (Fin 1) := fun b c ↦
    { A := 0
      B := b • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      M := c • Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
  have hstate_gen : ∀ (b : ℝ) (M : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1))
      (w : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      (lqStateMoment { A := 0, B := b • (1 : Matrix (Fin 1) (Fin 1) ℝ), M := M }
          μ w t).toMatrix 0 0 =
        match t with
        | 0 => 0
        | 1 => ‖w 0‖ ^ 2
        | 2 => b ^ 2 * ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2
        | k + 3 => ‖w (k + 2)‖ ^ 2 := by
    intro b M w t
    let m_mod : LQModel (Fin 1) (Fin 1) :=
      { A := 0, B := b • (1 : Matrix (Fin 1) (Fin 1) ℝ), M := M }
    have hs_step : ∀ (s : ℕ),
        (lqStateMoment m_mod μ w (s + 1)).toMatrix 0 0 =
          pmfFinExpect (lqTrajPMF m_mod μ w s) (fun τ ↦
            (b * (τ (Fin.last s)).2.ofLp 0 + (w s).ofLp 0) ^ 2) := by
      intro s
      rw [← toMatrix_lqStepMoment_inr_inr, lqStepMoment_eq_pmfFinExpect_prev, pmfFinExpect_def,
        pmfFinExpect_def]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumTripleLp_apply_inr]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hx : (eucMulVec m_mod.A (τ (Fin.last s)).1 +
          eucMulVec m_mod.B (τ (Fin.last s)).2 + w s).ofLp 0 =
          b * (τ (Fin.last s)).2.ofLp 0 + (w s).ofLp 0 := by
        simp [m_mod, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hx, sq]
    rcases t with _ | _ | _ | k
    · simp
    · rw [hs_step 0, lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure]; simp [fin1_norm_sq_eq]
    · rw [hs_step 1,
        pmfFinExpect_lqTrajPMF_succ_last (f := fun p ↦ (b * p.2.ofLp 0 + (w 1).ofLp 0) ^ 2),
        lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure]
      have hmu1 : μ 1 (Fin.snoc (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (eucMulVec m_mod.A 0 + eucMulVec m_mod.B 0 + w 0)) =
          diracTwoPointPMF 0 (eucMulVec m_mod.A 0 + eucMulVec m_mod.B 0 + w 0) := by
        simp only [μ, eucMulVec_zero, zero_add]
        exact congrArg (diracTwoPointPMF 0) (Fin.snoc_last _ _)
      dsimp only
      rw [hmu1, pmfFinExpect_diracTwoPointPMF]
      have hx1 : (eucMulVec m_mod.A 0 + eucMulVec m_mod.B 0 + w 0).ofLp 0 = (w 0).ofLp 0 := by
        simp
      simp only [smul_eq_mul, zero_add, zero_sub, WithLp.ofLp_neg, Pi.neg_apply, hx1,
        fin1_norm_sq_eq]
      ring
    · rw [hs_step (k + 2),
        pmfFinExpect_lqTrajPMF_succ_last (f := fun p ↦ (b * p.2.ofLp 0 + (w (k + 2)).ofLp 0) ^ 2)]
      have hmu2 : ∀ xh, μ (k + 2) xh = pmfFinPure 0 := fun _ ↦ rfl
      simp only [hmu2, pmfFinExpect_pmfFinPure, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
        zero_add, pmfFinExpect_const, fin1_norm_sq_eq]
  have hgain_gen : ∀ (b c : ℝ) (hc0 : 0 ≤ c) (hc4 : 2 * c ≤ 4) (hcb4 : c * b ^ 2 + c ≤ 4)
      (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound (mkMod b c) μ w 2 T := by
    intro b c hc0 hc4 hcb4 w T
    rw [lqGainBound_iff, lqAccumCost_eq_sum_inner_lqJointMoment]
    have hterm : ∀ t : ℕ, inner ℝ (mkMod b c).M (lqJointMoment (mkMod b c) μ w t) =
        c * (lqStateMoment (mkMod b c) μ w t).toMatrix 0 0 := fun t ↦ by
      simp only [mkMod, inner_smul_left, RCLike.conj_to_real,
        Matrix.SymmFrobenius.inner_symmSingle_self_left, toMatrix_lqJointMoment_inl_inl]
    simp_rw [hterm]
    dsimp only [mkMod]
    simp_rw [hstate_gen b (c • Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0)) w]
    rcases T with _ | _ | _ | k
    · simp
    · simp
    · norm_num [Finset.sum_range_succ]
      nlinarith [sq_nonneg (‖w 0‖), sq_nonneg (‖w 1‖)]
    · have hsum_lhs : ∀ n : ℕ,
          (∑ t ∈ Finset.range (n + 3), c * match t with
            | 0 => 0
            | 1 => ‖w 0‖ ^ 2
            | 2 => b ^ 2 * ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2
            | k + 3 => ‖w (k + 2)‖ ^ 2) =
            (c + c * b ^ 2) * ‖w 0‖ ^ 2 + c * ‖w 1‖ ^ 2 +
              ∑ j ∈ Finset.range n, c * ‖w (j + 2)‖ ^ 2 := by
        intro n
        induction n with
        | zero => simp [Finset.sum_range_succ]; ring
        | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
      have hsum_rhs : ∀ n : ℕ,
          4 * ∑ t ∈ Finset.range (n + 3), ‖w t‖ ^ 2 =
            4 * ‖w 0‖ ^ 2 + 4 * ‖w 1‖ ^ 2 +
              4 * ∑ j ∈ Finset.range (n + 1), ‖w (j + 2)‖ ^ 2 := by
        intro n
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hshift : ∑ x ∈ Finset.range (n + 1), ‖w (x + 1 + 1)‖ ^ 2 =
            ∑ j ∈ Finset.range (n + 1), ‖w (j + 2)‖ ^ 2 := rfl
        rw [hshift]; ring
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4, hsum_lhs k, hsum_rhs k]
      have htail : ∑ j ∈ Finset.range k, c * ‖w (j + 2)‖ ^ 2 ≤
          4 * ∑ j ∈ Finset.range (k + 1), ‖w (j + 2)‖ ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ Finset.range k, c * ‖w (j + 2)‖ ^ 2
            ≤ ∑ j ∈ Finset.range k, 4 * ‖w (j + 2)‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ ≤ ∑ j ∈ Finset.range (k + 1), 4 * ‖w (j + 2)‖ ^ 2 := by
              rw [Finset.sum_range_succ]
              linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (‖w (k + 2)‖))]
      have h0_le : (c + c * b ^ 2) * ‖w 0‖ ^ 2 ≤ 4 * ‖w 0‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h1_le : c * ‖w 1‖ ^ 2 ≤ 4 * ‖w 1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
  have hgain1 : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ), lqGainBound mod₁ μ w 2 T := by
    have h := hgain_gen 1 2 (by norm_num) (by norm_num) (by norm_num)
    simpa [mkMod, mod₁] using h
  have hgain2 : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ), lqGainBound mod₂ μ w 2 T := by
    have h := hgain_gen 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa [mkMod, mod₂] using h
  have hM₁_inner : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ mod₁.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = 2 * x.ofLp 0 ^ 2 := by
    intro x u
    simp only [mod₁, inner_smul_left, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl]
    ring
  have hpair_pos : inner ℝ (lqCostMatrix mod₁ 2) (lqHistoryZ mod₂ μ w₀ 3) = 2 := by
    rw [lqHistoryZ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      inner_add_right, inner_add_right]
    have hA1 : ∀ v, eucMulVec mod₁.A v = 0 := fun v ↦ by ext i; simp [mod₁]
    have hA2 : ∀ v, eucMulVec mod₂.A v = 0 := fun v ↦ by ext i; simp [mod₂]
    have hB1 : eucMulVec mod₁.B (e1 1) = e1 1 := by ext i; fin_cases i; simp [mod₁]
    have hB2 : eucMulVec mod₂.B (e1 1) = e1 2 := by
      ext i; fin_cases i
      simp [mod₂, Matrix.smul_mulVec, Matrix.one_mulVec]
    have ht0 : inner ℝ (lqCostMatrix mod₁ 2) (lqStepMoment mod₂ μ w₀ 0) = -4 := by
      rw [lqStepMoment_eq_pmfFinExpect_prev, inner_pmfFinExpect_right,
        lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure, inner_lqCostMatrix_outerSelf, hM₁_inner]
      norm_num [mod₁, mod₂, w₀, EuclideanSpace.real_norm_sq_eq]
    have ht1 : inner ℝ (lqCostMatrix mod₁ 2) (lqStepMoment mod₂ μ w₀ 1) = -2 := by
      rw [lqStepMoment_eq_pmfFinExpect_prev, inner_pmfFinExpect_right,
        lqTrajPMF_succ, pmfFinExpect_bind]
      simp only [pmfFinExpect_map, Fin.snoc_last]
      rw [lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure]
      have hmu1 : μ 1 (Fin.snoc (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (eucMulVec mod₂.A 0 + eucMulVec mod₂.B 0 + w₀ 0)) =
          diracTwoPointPMF 0 (eucMulVec mod₂.A 0 + eucMulVec mod₂.B 0 + w₀ 0) := by
        simp only [μ, eucMulVec_zero, zero_add]
        exact congrArg (diracTwoPointPMF 0) (Fin.snoc_last _ _)
      dsimp only
      rw [hmu1, pmfFinExpect_diracTwoPointPMF]
      have hx1 : eucMulVec mod₂.A 0 + eucMulVec mod₂.B 0 + w₀ 0 = e1 1 := by
        ext i; fin_cases i; simp [mod₂, w₀]
      have hw1 : w₀ 1 = 0 := rfl
      rw [hx1, hw1, hA2]
      simp only [inner_lqCostMatrix_outerSelf, hM₁_inner, smul_eq_mul, zero_add, zero_sub,
        hA1, add_zero, eucMulVec_neg, hB1, hB2]
      norm_num [EuclideanSpace.real_norm_sq_eq]
    have ht2 : inner ℝ (lqCostMatrix mod₁ 2) (lqStepMoment mod₂ μ w₀ 2) = 8 := by
      rw [lqStepMoment_eq_pmfFinExpect_prev, inner_pmfFinExpect_right,
        lqTrajPMF_succ, pmfFinExpect_bind]
      simp only [pmfFinExpect_map, Fin.snoc_last]
      have hmu2 : ∀ xh, μ 2 xh = pmfFinPure 0 := fun _ ↦ rfl
      simp_rw [hmu2, pmfFinExpect_pmfFinPure]
      rw [lqTrajPMF_succ, pmfFinExpect_bind]
      simp only [pmfFinExpect_map, Fin.snoc_last]
      rw [lqTrajPMF_zero, pmfFinExpect_map]
      have hmu0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := rfl
      rw [hmu0, pmfFinExpect_pmfFinPure]
      have hmu1 : μ 1 (Fin.snoc (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (eucMulVec mod₂.A 0 + eucMulVec mod₂.B 0 + w₀ 0)) =
          diracTwoPointPMF 0 (eucMulVec mod₂.A 0 + eucMulVec mod₂.B 0 + w₀ 0) := by
        simp only [μ, eucMulVec_zero, zero_add]
        exact congrArg (diracTwoPointPMF 0) (Fin.snoc_last _ _)
      dsimp only
      rw [hmu1, pmfFinExpect_diracTwoPointPMF]
      have hx1 : eucMulVec mod₂.A 0 + eucMulVec mod₂.B 0 + w₀ 0 = e1 1 := by
        ext i; fin_cases i; simp [mod₂, w₀]
      have hw1 : w₀ 1 = 0 := rfl
      have hw2 : w₀ 2 = 0 := rfl
      rw [hx1, hw1, hw2, hA2]
      simp only [inner_lqCostMatrix_outerSelf, hM₁_inner, smul_eq_mul, zero_add, zero_sub,
        hA1, eucMulVec_zero, eucMulVec_neg, add_zero, hB2]
      norm_num [EuclideanSpace.real_norm_sq_eq]
    rw [ht0, ht1, ht2]; norm_num
  refine ⟨hmod_ne, hgain1, hgain2, hpair_pos, ?_⟩
  rintro ⟨K, hmem, hpol⟩
  have hle := ProperCone.mem_polar_iff.mp hpol (lqModelBellmanPair mod₁ 2) hmem
  rw [WithLp.prod_inner_apply] at hle
  change inner ℝ (lqModelBellmanPair mod₁ 2).fst (lqHistoryZ mod₂ μ w₀ 3) +
    inner ℝ (lqModelBellmanPair mod₁ 2).snd (lqJointMoment mod₂ μ w₀ 3) ≤ 0 at hle
  rw [fst_lqModelBellmanPair, snd_lqModelBellmanPair, inner_zero_left, add_zero, hpair_pos] at hle
  linarith

private noncomputable def offPolarXRoll (w : ℕ → EuclideanSpace ℝ (Fin 1)) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 / 2 : ℝ) * offPolarXRoll w t + (w t).ofLp 0

/-- **Sharpness counterexample off `K.polar` in Theorem 2 converse (`\label{thm:LQ}`)**:
on a non-degenerate `Fin 1 × Fin 1` model `mod` (`A = (1 / 2) • I`, `B = 0`,
`M = symmSingle (.inl 0) (.inl 0)`) and causal policy `act t _ := (2 ^ t) • e₁` satisfying
`lqGainBound mod _ w 2 T` everywhere (and failing at `γ = 1`), the dual cone
`K := lqDetCostToGoCone act` satisfies `lqBellmanRHS K Z 0 0 = 0 < ⊤ = ⨆ p ∈ K, ...` at
`Z = outerSelf (sumTripleLp 0 e₁ 0) ∉ K.polar`. -/
theorem counterexample_lq_converse_off_polar :
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let mod : LQModel (Fin 1) (Fin 1) :=
      { A := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        B := 0
        M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
    let act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun t _ ↦ ((2 : ℝ) ^ t) • e₁
    let K := lqDetCostToGoCone act
    let Z : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
      Matrix.SymmFrobenius.outerSelf (sumTripleLp (0 : EuclideanSpace ℝ (Fin 1)) e₁ 0)
    mod.A ≠ 0 ∧ mod.M ≠ 0 ∧
    (∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs)) w 2 T) ∧
    (¬ lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs))
      (fun t ↦ if t = 0 then e₁ else 0) 1 4) ∧
    WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) 0)) ∉
      K.polar ∧
    lqBellmanRHS (K : Set (LQBellmanPair (Fin 1) (Fin 1))) Z 0 0 = 0 ∧
    lqBellmanRHS (K : Set (LQBellmanPair (Fin 1) (Fin 1))) Z 0 0 <
      ⨆ p ∈ (K : Set (LQBellmanPair (Fin 1) (Fin 1))),
        (inner ℝ p.fst Z +
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
            (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) 0)) : EReal) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := e1 1
  let mod : LQModel (Fin 1) (Fin 1) :=
    { A := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      B := 0
      M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) }
  let act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun t _ ↦ ((2 : ℝ) ^ t) • e₁
  let K := lqDetCostToGoCone act
  let Z : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
    Matrix.SymmFrobenius.outerSelf (sumTripleLp (0 : EuclideanSpace ℝ (Fin 1)) e₁ 0)
  have hA_ne : mod.A ≠ 0 := fun h ↦ by
    have hv := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) h
    norm_num [mod] at hv
  have hM_ne : mod.M ≠ 0 := Matrix.SymmFrobenius.symmSingle_ne_zero _ _
  have hx_exp : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (k : ℕ)
      (f : (Fin (k + 1) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ),
      pmfFinExpect (lqTrajPMF mod (fun j xs ↦ pmfFinPure (act j xs)) w k) f =
        f (fun i ↦ (e1 (offPolarXRoll w i), act i fun _ ↦ 0)) := by
    intro w k
    induction k with
    | zero =>
      intro f
      rw [lqTrajPMF_zero, pmfFinExpect_map, pmfFinExpect_pmfFinPure]
      congr 1; ext i : 1; fin_cases i; simp [offPolarXRoll, e1_zero, act]
    | succ s ih =>
      intro f
      rw [lqTrajPMF_succ, pmfFinExpect_bind, ih]
      simp only [pmfFinExpect_map, pmfFinExpect_pmfFinPure]
      congr 1; ext i : 1
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hAx : eucMulVec mod.A (e1 (offPolarXRoll w s)) +
            eucMulVec mod.B (act s fun _ ↦ 0) + w s = e1 (offPolarXRoll w (s + 1)) := by
          ext j; fin_cases j
          simp [mod, Matrix.smul_mulVec, Matrix.one_mulVec, offPolarXRoll]
        simp only [Fin.snoc_last, Fin.val_last]
        rw [hAx]
      · simp [Fin.snoc_castSucc]
  have hcost_eq : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqAccumCost mod (fun k xs ↦ pmfFinPure (act k xs)) w T =
        ∑ t ∈ Finset.range T, offPolarXRoll w t ^ 2 := by
    intro w T
    rw [lqAccumCost_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hx_exp w t]
    simp only [mod, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, e1_apply,
      Fin.val_last, sq]
  have hgain : ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs)) w 2 T := by
    intro w T
    rw [lqGainBound_iff, hcost_eq]
    have htele : ∀ n : ℕ,
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range n, offPolarXRoll w t ^ 2 + offPolarXRoll w n ^ 2 ≤
          2 * ∑ t ∈ Finset.range n, ‖w t‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp [offPolarXRoll]
      | succ s ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, fin1_norm_sq_eq]
        have hstep_sq : offPolarXRoll w (s + 1) ^ 2 ≤
            (1 / 2 : ℝ) * offPolarXRoll w s ^ 2 + 2 * (w s).ofLp 0 ^ 2 := by
          have hsub : 0 ≤ ((1 / 2 : ℝ) * offPolarXRoll w s - (w s).ofLp 0) ^ 2 := sq_nonneg _
          dsimp [offPolarXRoll]; linarith
        linarith
    have hT := htele T
    have hnonneg : 0 ≤ offPolarXRoll w T ^ 2 := sq_nonneg _
    nlinarith
  have hfail : ¬ lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs))
      (fun t ↦ if t = 0 then e₁ else 0) 1 4 := by
    rw [lqGainBound_iff, hcost_eq]
    have h0 : offPolarXRoll (fun t ↦ if t = 0 then e₁ else 0) 0 = 0 := rfl
    have h1 : offPolarXRoll (fun t ↦ if t = 0 then e₁ else 0) 1 = 1 := by
      simp [offPolarXRoll, e₁, e1_apply]
    have h2 : offPolarXRoll (fun t ↦ if t = 0 then e₁ else 0) 2 = 1 / 2 := by
      simp [offPolarXRoll, e₁, e1_apply]
    have h3 : offPolarXRoll (fun t ↦ if t = 0 then e₁ else 0) 3 = 1 / 4 := by
      simp [offPolarXRoll, e₁, e1_apply]; norm_num
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, e₁, fin1_norm_sq_eq]
  let p₁ : LQBellmanPair (Fin 1) (Fin 1) :=
    WithLp.toLp 2 (Matrix.SymmFrobenius.symmSingle (.inl (.inr 0)) (.inl (.inr 0)),
      -Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0))
  have hgeo_fn : ∀ m : ℕ, 3 * ∑ k ∈ Finset.range m, (4 : ℝ) ^ k = (4 : ℝ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hp₁_mem : p₁ ∈ K := by
    rw [mem_lqDetCostToGoCone_iff, isLQDetCostToGoDual_iff]
    intro x t _
    have hz : inner ℝ p₁.fst (lqPolicyStateZ act x t) =
        ∑ k ∈ Finset.range t, (4 : ℝ) ^ k := by
      have hfst : p₁.fst = Matrix.SymmFrobenius.symmSingle (.inl (.inr 0)) (.inl (.inr 0)) := rfl
      rw [hfst]
      induction t with
      | zero => simp
      | succ s ih =>
        rw [lqPolicyStateZ_succ, inner_add_right, ih, Finset.sum_range_succ,
          Matrix.SymmFrobenius.inner_symmSingle_self_left,
          Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumTripleLp_apply_inl_inr]
        simp only [act, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e₁, e1_apply, mul_one]
        have h4 : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (4 : ℝ) ^ s := by rw [← mul_pow]; norm_num
        rw [h4]
    have hq : inner ℝ p₁.snd (Matrix.SymmFrobenius.outerSelf
        (sumPairLp (x t) (act t fun k ↦ x k))) = -(4 : ℝ) ^ t := by
      have hsnd : p₁.snd = -Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0) := rfl
      rw [hsnd, inner_neg_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inr]
      simp only [act, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e₁, e1_apply, mul_one]
      have h4 : (2 : ℝ) ^ t * (2 : ℝ) ^ t = (4 : ℝ) ^ t := by rw [← mul_pow]; norm_num
      rw [h4]
    rw [hz, hq]
    linarith [hgeo_fn t, pow_pos (by norm_num : (0 : ℝ) < 4) t]
  have hp₁_val : inner ℝ p₁.fst Z + inner ℝ p₁.snd
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) 0)) = 1 := by
    have hfst : p₁.fst = Matrix.SymmFrobenius.symmSingle (.inl (.inr 0)) (.inl (.inr 0)) := rfl
    rw [hfst, Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [Z, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumTripleLp_apply_inl_inr, e₁]
  have hnotin : WithLp.toLp 2
      (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) 0)) ∉
      K.polar := by
    rw [ProperCone.mem_polar_iff]; push Not
    exact ⟨p₁, hp₁_mem, by rw [inner_lqBellmanPair_obs, hp₁_val]; norm_num⟩
  have hRHS_zero : lqBellmanRHS (K : Set (LQBellmanPair (Fin 1) (Fin 1))) Z 0 0 = 0 := by
    refine le_antisymm ?_ ?_
    · rw [lqBellmanRHS_apply]
      refine iSup₂_le fun p hp ↦ ?_
      let S := p.fst
      let Q := p.snd
      let s_uu := S.toMatrix (.inl (.inr 0)) (.inl (.inr 0))
      let s_uζ := S.toMatrix (.inl (.inr 0)) (.inr 0)
      let s_ζζ := S.toMatrix (.inr 0) (.inr 0)
      let q_xx := Q.toMatrix (.inl 0) (.inl 0)
      let q_xu := Q.toMatrix (.inl 0) (.inr 0)
      let q_uu := Q.toMatrix (.inr 0) (.inr 0)
      have hSZ : inner ℝ S Z = s_uu := by rw [inner_S_outerSelf_fin1]; simp [s_uu, e₁]
      have hquu_le : q_uu ≤ 0 := by
        have h0 := (mem_lqDetCostToGoCone_iff.mp hp) (fun _ ↦ 0) 0 rfl
        have hZ0 : lqPolicyStateZ act (fun _ ↦ 0) 0 = 0 := rfl
        rw [hZ0, inner_zero_right, zero_add, inner_Q_outerSelf_fin1] at h0
        simpa [act, e₁, q_uu] using h0
      have hbackup_red : lqBellmanSingleBackup p Z 0 0 = ⨆ ζ : EuclideanSpace ℝ (Fin 1),
          ⨅ v : EuclideanSpace ℝ (Fin 1),
            ((s_uu + (s_ζζ + q_xx) * ζ.ofLp 0 ^ 2 +
              2 * q_xu * (ζ.ofLp 0 * v.ofLp 0) + q_uu * v.ofLp 0 ^ 2 : ℝ) : EReal) := by
        rw [lqBellmanSingleBackup_apply]
        refine iSup_congr fun ζ ↦ ?_
        have hrew := iInf_pmfFinExpect_const_add
          (inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 ζ)))
          (fun v ↦ inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))
        have hS_eq : inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 ζ)) =
            s_uu + s_ζζ * ζ.ofLp 0 ^ 2 := by
          rw [hSZ, inner_S_outerSelf_fin1]; simp [s_ζζ]
        calc ⨅ ν : { r : PMF (EuclideanSpace ℝ (Fin 1)) // r.support.Finite },
              ((inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 ζ)) +
                pmfFinExpect ν (fun v ↦
                  inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal)
            = ⨅ v : EuclideanSpace ℝ (Fin 1),
                ((inner ℝ S Z + inner ℝ S (Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 0 ζ)) +
                  inner ℝ Q (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) : ℝ) : EReal) :=
              by simpa only [S, Q] using hrew
          _ = ⨅ v : EuclideanSpace ℝ (Fin 1),
                ((s_uu + (s_ζζ + q_xx) * ζ.ofLp 0 ^ 2 +
                  2 * q_xu * (ζ.ofLp 0 * v.ofLp 0) + q_uu * v.ofLp 0 ^ 2 : ℝ) : EReal) := by
              refine iInf_congr fun v ↦ congrArg Real.toEReal ?_
              rw [hS_eq, inner_Q_outerSelf_fin1]
              dsimp only [q_xx, q_xu, q_uu]; ring
      rw [hbackup_red]
      by_cases hquu_neg : q_uu < 0
      · refine iSup_le fun ζ ↦ ?_
        have hrew : (⨅ v : EuclideanSpace ℝ (Fin 1), ((s_uu +
            (s_ζζ + q_xx) * ζ.ofLp 0 ^ 2 + 2 * q_xu * (ζ.ofLp 0 * v.ofLp 0) +
            q_uu * v.ofLp 0 ^ 2 : ℝ) : EReal)) =
            ⨅ v : EuclideanSpace ℝ (Fin 1), (((s_uu +
              (s_ζζ + q_xx) * ζ.ofLp 0 ^ 2) + (2 * q_xu * ζ.ofLp 0) * v.ofLp 0 +
              q_uu * v.ofLp 0 ^ 2 : ℝ) : EReal) :=
          iInf_congr fun v ↦ congrArg Real.toEReal (by ring)
        rw [hrew, iInf_quad_fin1_eq_bot_of_neg hquu_neg]
        exact bot_le
      · have hquu_zero : q_uu = 0 := le_antisymm hquu_le (not_lt.mp hquu_neg)
        have hsuu_le : s_uu ≤ 0 := by
          have h1 := (mem_lqDetCostToGoCone_iff.mp hp) (fun _ ↦ 0) 1 rfl
          have hZ1 : lqPolicyStateZ act (fun _ ↦ 0) 1 = Z := by simp [act, e₁, Z]
          rw [hZ1] at h1
          change inner ℝ S Z + inner ℝ Q (Matrix.SymmFrobenius.outerSelf
            (sumPairLp 0 (act 1 fun _ ↦ 0))) ≤ 0 at h1
          rw [hSZ, inner_Q_outerSelf_fin1] at h1
          simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at h1
          have h2 : act 1 (fun _ ↦ 0) = e1 2 := by ext i; fin_cases i; norm_num [act, e₁]
          rw [h2, e1_apply] at h1
          have hquu0 : Q.toMatrix (.inr 0) (.inr 0) = 0 := hquu_zero
          rw [hquu0, zero_mul, add_zero] at h1
          linarith [h1]
        by_cases hqxu : q_xu = 0
        · have hquad : ∀ s : ℝ, s_uu + 2 * s_uζ * s + (s_ζζ + q_xx) * s ^ 2 ≤ 0 := by
            intro s
            let xs : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 1 then e1 s else 0
            have h1 := (mem_lqDetCostToGoCone_iff.mp hp) xs 1 rfl
            have hZ1 : lqPolicyStateZ act xs 1 =
                Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 e₁ (e1 s)) := by
              simp [xs, act, e₁]
            rw [hZ1, inner_S_outerSelf_fin1, inner_Q_outerSelf_fin1] at h1
            simp only [xs, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, e₁, e1_apply, act,
              WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pow_one, mul_one, mul_zero,
              add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
            dsimp only [s_uu, s_uζ, s_ζζ, q_xx, q_xu, q_uu, S, Q] at hquu_zero hqxu h1 ⊢
            rw [hquu_zero, hqxu] at h1
            linarith [h1]
          refine iSup_le fun ζ ↦ iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr ?_)
          have hp_ζ := hquad (ζ.ofLp 0)
          have hm_ζ := hquad (-(ζ.ofLp 0))
          simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          linarith
        · refine iSup_le fun ζ ↦ ?_
          by_cases hζ0 : ζ.ofLp 0 = 0
          · refine iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr ?_)
            simp only [hζ0, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, WithLp.ofLp_zero, Pi.zero_apply]
            exact hsuu_le
          · have h2ne : 2 * q_xu * ζ.ofLp 0 ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero hqxu) hζ0
            have hrew : (⨅ v : EuclideanSpace ℝ (Fin 1), ((s_uu +
                (s_ζζ + q_xx) * ζ.ofLp 0 ^ 2 + 2 * q_xu * (ζ.ofLp 0 * v.ofLp 0) +
                q_uu * v.ofLp 0 ^ 2 : ℝ) : EReal)) =
                ⨅ v : EuclideanSpace ℝ (Fin 1), (((s_uu +
                  (s_ζζ + q_xx) * ζ.ofLp 0 ^ 2) + (2 * q_xu * ζ.ofLp 0) * v.ofLp 0 : ℝ) :
                  EReal) :=
              iInf_congr fun v ↦ congrArg Real.toEReal (by rw [hquu_zero]; ring)
            rw [hrew, iInf_lin_fin1_eq_bot h2ne]
            exact bot_le
    · have h0_le : (0 : EReal) ≤
          lqBellmanSingleBackup (0 : LQBellmanPair (Fin 1) (Fin 1)) Z 0 0 := by
        rw [lqBellmanSingleBackup_apply]
        exact le_iSup_of_le (0 : EuclideanSpace ℝ (Fin 1)) (le_iInf fun _ ↦ by simp)
      rw [lqBellmanRHS_apply]
      exact h0_le.trans (le_iSup₂_of_le (0 : LQBellmanPair (Fin 1) (Fin 1)) K.zero_mem le_rfl)
  refine ⟨hA_ne, hM_ne, hgain, hfail, hnotin, hRHS_zero, ?_⟩
  change lqBellmanRHS (K : Set (LQBellmanPair (Fin 1) (Fin 1))) Z 0 0 < _
  rw [hRHS_zero]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr zero_lt_one) (le_iSup₂_of_le p₁ hp₁_mem ?_)
  rw [← EReal.coe_add]
  refine EReal.coe_le_coe_iff.mpr ?_
  change 1 ≤ inner ℝ p₁.fst Z + inner ℝ p₁.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 0))
  exact hp₁_val.ge

end LQConverseWitness

end Papers.arxiv_2511_22758
